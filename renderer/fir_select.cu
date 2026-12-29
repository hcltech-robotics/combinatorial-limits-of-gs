#include <cuda_runtime.h>
#include <cmath>
// Adaptive GPU decision experiment. One 32 to 1024-thread block per ray, no truncation.
// Uses a different estimate and shorter search than the CPU comparator.
struct Hit {int id;float a;double mu,sd;};
static_assert(sizeof(Hit)==24);

struct Vec{
 float x,y,z;
 __device__ inline Vec operator+(Vec c)const{return{x+c.x,y+c.y,z+c.z};}
 __device__ inline Vec operator-(Vec c)const{return{x-c.x,y-c.y,z-c.z};}
 __device__ inline Vec operator*(float a)const{return{x*a,y*a,z*a};}
 __device__ inline float dot(Vec c)const{return x*c.x+y*c.y+z*c.z;}
 __device__ inline float norm()const{return fmaxf(fabsf(x),fmaxf(fabsf(y),fabsf(z)));}
};
namespace {

// Fully corrective support-point search in linear RGB.
// Keep only an active simplex, so a rendered pixel uses at most four orders.
struct D {
    double x,y,z;
    __device__ D operator+(D b)const{return{x+b.x,y+b.y,z+b.z};}
    __device__ D operator-(D b)const{return{x-b.x,y-b.y,z-b.z};}
    __device__ D operator*(double t)const{return{x*t,y*t,z*t};}
    __device__ double dot(D b)const{return x*b.x+y*b.y+z*b.z;}
    __device__ D cross(D b)const{return{y*b.z-z*b.y,z*b.x-x*b.z,x*b.y-y*b.x};}
};
__device__ D wide(Vec x){return {x.x,x.y,x.z};}
struct State{
    Vec color[4],dir[4],result,residual;
    float weights[4];
    int take[4],size,done;
};
// Enumerate nonempty faces of a simplex, keeping the nearest feasible
// orthogonal projection. Any degeneracy is handled by a smaller face.
__device__ __noinline__ void project(State& s, Vec goal,int count){
    D v[4];for(int i=0;i<count;i++)v[i]=wide(s.color[i])-wide(goal);
    double best=1.e20;double weights[4]={};
    for(int mask=1;mask<(1<<count);mask++){
        int ids[4]={},n=0;
        for(int i=0;i<count;i++)if(mask&(1<<i))ids[n++]=i;
        D a=v[ids[0]],b=v[ids[1]]-a,c=v[ids[2]]-a,d=v[ids[3]]-a;
        double x=0,y=0,z=0;
        if(n==2){
            double denom=b.dot(b);if(!(denom>0))continue;
            x=-a.dot(b)/denom;
        }else if(n==3){
            D norm=b.cross(c);double sq=norm.dot(norm);if(!(sq>0))continue;
            x=-a.cross(c).dot(norm)/sq;y=-b.cross(a).dot(norm)/sq;
        }else if(n==4){
            double det=b.dot(c.cross(d));if(det==0)continue;
            x=-a.dot(c.cross(d))/det;y=-b.dot(a.cross(d))/det;z=-b.dot(c.cross(a))/det;
        }
        double w=1-x-y-z;
        if(!(x>=0&&y>=0&&z>=0&&w>=0))continue;
        D r=a+b*x+c*y+d*z;double e=r.dot(r);
        if(e<best){
            best=e;
            for(int i=0;i<4;i++)weights[i]=0;
            double co[4]={w,x,y,z};for(int i=0;i<n;i++)weights[ids[i]]=co[i];
        }
    }
    s.size=0;Vec out={};
    for(int i=0;i<count;i++)if(float(weights[i])>0){
        int j=s.size++;
        s.color[j]=s.color[i];s.dir[j]=s.dir[i];s.take[j]=i;
        s.weights[j]=float(weights[i]);out=out+s.color[j]*s.weights[j];
    }
    s.result=out;s.residual=goal-out;
    s.done=(s.size==4||s.residual.norm()<2.e-6f);
}
template<int cap> __global__ __launch_bounds__(cap) void batch(int x0,int y0,int W,int w,const int*offset,const Hit*hit,const Vec*rgb,
     Vec*frame,int order,const float2*node,Vec*target,int*mark,float*journal,unsigned char*log_order,float gate){
    const int p=blockIdx.x,k=threadIdx.x,n=offset[p+1]-offset[p];
    const int pixel=(p/w+y0)*W+p%w+x0;
    if(n<1||n>1024){
        if(cap==32&&k==0){mark[p]=n>1024?-1:0;target[p]=frame[pixel];}
        return;
    }
    if(n>cap||(cap!=32&&n<=cap/2))return;
    const Hit* h=hit+offset[p];
    union Reuse {
        struct {double mu[cap];float tau[cap],inv[cap],weight[cap];} density;
        float proj[cap];
    };
    __shared__ Reuse buf;
    auto mu=buf.density.mu;auto tau=buf.density.tau;
    auto inv=buf.density.inv;auto weight=buf.density.weight;
    auto score=buf.proj;
    __shared__ float a[cap];
    __shared__ int ix[cap],changed;
    __shared__ Vec c[cap],guess;
    __shared__ State work;
    __shared__ unsigned char perm[4][32];
    double center=0;float scale=0;
    if(k<n){
        auto g=h[k];mu[k]=center=g.mu;scale=float(g.sd);inv[k]=1.f/scale;
        a[k]=g.a;tau[k]=-log1pf(-g.a);c[k]=rgb[g.id];ix[k]=k;
    }
    __syncthreads();
    // E[exp(-D)] in the label's standard normal variable. The 16 nodes
    // are inverse-normal transforms of Gauss-Legendre nodes on (0,1).
    // Float32 CDF approximation with a six-sigma cut for this proposal only.
    if(k<n){
        float f=0,past=0,D[16]={};
        float reach=scale*node[15].x;
        for(int j=0;j<n;j++){
            float delta=float(center-mu[j]);
            float is=inv[j],opacity=tau[j];
            if((delta+reach)*is < -6.f)continue;
            if((delta-reach)*is > 6.f){past+=opacity;continue;}
            #pragma unroll
            for(int b=0;b<16;b++){
                float s=(delta+node[b].x*scale)*is;
                D[b]+=opacity*(.5f+.5f*erff(.7071067811865475f*s));
            }
        }
        #pragma unroll
        for(int b=0;b<16;b++)f+=node[b].y*__expf(-D[b]);
        weight[k]=(f*tau[k])*__expf(-past);
    }
    __syncthreads();
    if(k==0){
        Vec sum={};float mass=0,t=1;
        for(int j=0;j<n;j++){
            sum=sum+c[j]*weight[j];mass+=weight[j];t*=1.f-a[j];
        }
        target[p]=guess=sum*((1-t)/fmaxf(mass,1.e-20f));
        mark[p]=changed=(gate==-3.f||((frame[pixel]-guess).norm()>fabsf(gate)));
    }
    __syncthreads();
    if(!changed)return;
    // Only misses of the cheap gate continue. Blend search starts with the
    // complete traced order. Test one peak-depth order before extra supports.
    const float tol=(n<=32?.0080f:(n<=128?.0045f:.002f));
    if(k<n){
        int rank=0;
        for(int j=0;j<n;j++)rank+=mu[j]<center||(mu[j]==center&&j<k);
        ix[rank]=k;
    }
    __syncthreads();

    // Direction zero denotes a full single order, recorded explicitly for small rays.
    if(k==0){
        Vec init={},alt={};float t=1,u=1;
        for(int i=0;i<n;i++){
            init=init+c[i]*(t*a[i]);t*=1.f-a[i];
            int j=ix[i];alt=alt+c[j]*(u*a[j]);u*=1.f-a[j];
        }
        changed=(alt-guess).norm()<(init-guess).norm();
        if(changed)init=alt;
        work.color[0]=init;work.dir[0]={};work.residual=guess-init;
        work.size=1;work.weights[0]=1;work.result=init;work.done=(work.residual.norm()<.007f);
    }
    __syncthreads();
    if(cap==32&&k<n)perm[0][k]=changed?ix[k]:k;
    __syncthreads();
    if(gate<0.f&&gate!=-3.f){
        if(k==0){frame[pixel]=work.result;mark[p]=work.done?1:2;}
        return;
    }
    if(gate==-3.f&&k==0)work.done=0;
    __syncthreads();
    int iter=0;
    for(;iter<14&&!work.done;iter++){
        const int sz=work.size;
        if(k<n)score[k]=work.residual.dot(c[k]);
        __syncthreads();
        if(k<n){
            float val=score[k];int rank=0;
            for(int j=0;j<n;j++)rank+=int(score[j]>val||(score[j]==val&&j<k));
            ix[rank]=k;
        }
        __syncthreads();
        if(cap==32&&k<n)perm[sz][k]=ix[k];
        if(k==0){
            Vec v={};float t=1;
            for(int j=0;j<n;j++){int i=ix[j];v=v+c[i]*(t*a[i]);t*=1.f-a[i];}
            work.color[sz]=v;work.dir[sz]=work.residual;
            Vec old=work.result;
            project(work,guess,sz+1);
            if(work.residual.norm()<=tol)work.done=1;
            if((old-work.result).norm()<2.e-8f)work.done=1;
        }
        __syncthreads();
        if(cap==32&&k<n)for(int j=0;j<work.size;j++)perm[j][k]=perm[work.take[j]][k];
        __syncthreads();
    }
    if(k==0){
        frame[pixel]=work.result;mark[p]=work.size;
        float*record=journal+p*17;
        for(int j=0;j<work.size;j++){
            auto z=work.dir[j];record[j*4]=work.weights[j];
            record[j*4+1]=z.x;record[j*4+2]=z.y;record[j*4+3]=z.z;
        }
        record[16]=iter;
    }
    if(cap==32&&k<n&&log_order)for(int j=0;j<work.size;j++)log_order[p*128+j*32+k]=perm[j][k];
}
}
extern "C" int mixer(int x,int y,int W,int w,int n,const int*offset,const Hit*hit,
   const Vec*rgb,Vec*frame,int order,const float2*node,Vec*target,int*mark,float*journal,
   unsigned char*log_order,float gate,cudaStream_t stream){
    if(order!=16)return int(cudaErrorInvalidValue);
    #define LAUNCH(C) batch<C><<<n,C,0,stream>>>(x,y,W,w,offset,hit,rgb,frame,order,node,target,mark,journal,log_order,gate)
    LAUNCH(32);LAUNCH(64);LAUNCH(128);
    LAUNCH(256);LAUNCH(512);LAUNCH(1024);
    #undef LAUNCH
    return int(cudaGetLastError());
}
