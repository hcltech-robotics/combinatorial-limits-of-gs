#pragma once
__device__ __forceinline__ float tail8(float x){
    float t=fminf(fabsf(x),6.f)-3.f;
    float u=-0x1.3001580000000p-22f;
    u=fmaf(u,t,0x1.115b340000000p-21f);
    u=fmaf(u,t,0x1.7dc7ba0000000p-16f);
    u=fmaf(u,t,-0x1.5d1a9e0000000p-14f);
    u=fmaf(u,t,-0x1.7c2bd60000000p-11f);
    u=fmaf(u,t,0x1.4e94da0000000p-8f);
    u=fmaf(u,t,0x1.76ae380000000p-7f);
    u=fmaf(u,t,-0x1.6ff81e0000000p-3f);
    u=fmaf(u,t,0x1.c051cc0000000p-2f);
    u=u*u;u=u*u;u=u*u;
    return x<0?u:1.f-u;
}
