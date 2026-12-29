#include "profile.hpp"
// Independent benchmark, no histogram estimates, repair candidates or RGB fitting.
// Direct Gauss--Legendre integration of exp(-D(z)) * j(z) on occupied panels.
// Local normal function table, with an optional direct libm path for checks.
namespace {
struct NormalPair{double cdf,pdf;};
constexpr double invrt=.39894228040143267793994606;
struct NormTable{
 NormalPair t[2305];
 NormTable(){for(int j=0;j<=2304;j++){double x=(j-1152)/128.;t[j]={cdf(x),invrt*exp(-.5*x*x)};}}
 template<bool libm> inline NormalPair eval(double x) const{
   if constexpr(libm)return {cdf(x),invrt*exp(-.5*x*x)};
   int j=clamp(int(x*128.+1152.5),0,2304);
   double u=(j-1152)*(1./128),h=x-u,v=u*u;
   auto z=t[j];double q1=-u,q2=v-1,q3=u*(3-v),q4=(v-6)*v+3,q5=u*((10-v)*v-15);
   double f=1+h*(q1+h*(.5*q2+h*((1./6)*q3+h*((1./24)*q4+h*((1./120)*q5)))));
   double g=1+h*(.5*q1+h*((1./6)*q2+h*((1./24)*q3+h*((1./120)*q4+h*((1./720)*q5)))));
   return {z.cdf+z.pdf*h*g,z.pdf*f};
 }
};
const NormTable table;
struct Component{double mu,inv,base,scale,rate,tau; Color c;};
struct Cut{double z;int index;bool operator<(const Cut&p)const{return z<p.z;}};
struct Scratch{
 vector<Component> comp;
 vector<Cut> cuts;
 vector<int> active;
 template<bool direct> Color ray(int n,const Hit*h,const float*rgb,int g,const double*nodes,const double*weights,double step,double*diag){
    comp.resize(n);cuts.clear();active.clear();
    double full=0;
    for(int i=0;i<n;i++){
      auto& a=h[i];double tau=-log1p(-double(a.a)),inv=1./a.s;
      double bottom=cdf(-a.mu*inv),norm=cdf((1000.-a.mu)*inv)-bottom;
      comp[i]={a.mu,inv,bottom,tau/norm,tau/norm*inv,tau,color(rgb,a.id)};full+=tau;
      double l=max(0.,a.mu-8.5*a.s),u=min(1000.,a.mu+8.5*a.s);
      if(!(l<u&&norm>0))return {NAN,NAN,NAN};
      cuts.push_back({l,i});cuts.push_back({u,~i});
    }
    sort(cuts.begin(),cuts.end());
    double start=0,done=0,mass=0;
    Color out={};
    for(auto& cut:cuts){
        double end=cut.z;
        if(!active.empty() && end>start){
          double inv=0;
          for(auto k:active)inv=max(inv,comp[k].inv);
          int m=max(1,int(ceil((end-start)*inv/step)));
          double half=(end-start)*.5/m;
          for(int panel=0;panel<m;panel++)for(int j=0;j<g;j++){
             double z=start+(2*panel+1+nodes[j])*half;
             double D=done,hazard=0;
             Color source={};
             for(auto k:active){
                auto& v=comp[k];
                auto pq=table.eval<direct>((z-v.mu)*v.inv);
                D+=v.scale*(pq.cdf-v.base);
                double r=v.rate*pq.pdf;
                source=source+v.c*r;hazard+=r;
             }
             double w=weights[j]*half*exp(-D);
             mass+=w*hazard;out=out+source*w;
          }
        }
        if(cut.index<0){
          int k=~cut.index;
          done+=comp[k].tau;
          if(done>32)break;
          auto it=find(active.begin(),active.end(),k);
          *it=active.back();active.pop_back();
        }else active.push_back(cut.index);
        start=end;
    }
    *diag=mass+expm1(-full);
    return out;
 }
};
}
extern "C" void integrate(int N,const int* ids,const int* start,const Hit* hits,const float*rgb,
    Color*out,double*diag,int order,const double*nodes,const double*weights,double step,int direct,int threads){
 #pragma omp parallel num_threads(threads)
 {
   Scratch s;
   #pragma omp for schedule(dynamic,16)
   for(int i=0;i<N;i++){
      int p=ids[i],n=start[p+1]-start[p];
      out[i]=direct?s.ray<true>(n,hits+start[p],rgb,order,nodes,weights,step,diag+i):
                     s.ray<false>(n,hits+start[p],rgb,order,nodes,weights,step,diag+i);
   }
 }
}
