#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static const uint32_t RC32[12] = {
    0x00000001u,0x00008082u,0x0000808au,0x80008000u,
    0x0000808bu,0x80000001u,0x80008081u,0x00008009u,
    0x0000008au,0x00000088u,0x80008009u,0x8000000au
};
static inline uint32_t rotl32(uint32_t x, int n){ return (x<<n)|(x>>(32-n)); }
static inline void keccak_f800_6r(uint32_t a[25]){
    // Exact unrolled 6 rounds of Keccak-f[800] (w=32, rho mod 32)
    for(int r=0; r<6; r++){
        uint32_t c0=a[0]^a[5]^a[10]^a[15]^a[20];
        uint32_t c1=a[1]^a[6]^a[11]^a[16]^a[21];
        uint32_t c2=a[2]^a[7]^a[12]^a[17]^a[22];
        uint32_t c3=a[3]^a[8]^a[13]^a[18]^a[23];
        uint32_t c4=a[4]^a[9]^a[14]^a[19]^a[24];
        uint32_t d0=c4^rotl32(c1,1);
        uint32_t d1=c0^rotl32(c2,1);
        uint32_t d2=c1^rotl32(c3,1);
        uint32_t d3=c2^rotl32(c4,1);
        uint32_t d4=c3^rotl32(c0,1);
        uint32_t b[25];
        b[ 0]=a[ 0]^d0;             b[10]=rotl32(a[ 1]^d1, 1);  b[20]=rotl32(a[ 2]^d2,30); b[ 5]=rotl32(a[ 3]^d3,28); b[15]=rotl32(a[ 4]^d4,27);
        b[16]=rotl32(a[ 5]^d0, 4);  b[ 1]=rotl32(a[ 6]^d1,12);  b[11]=rotl32(a[ 7]^d2, 6); b[21]=rotl32(a[ 8]^d3,23); b[ 6]=rotl32(a[ 9]^d4,20);
        b[ 7]=rotl32(a[10]^d0, 3);  b[17]=rotl32(a[11]^d1,10);  b[ 2]=rotl32(a[12]^d2,11); b[12]=rotl32(a[13]^d3,25); b[22]=rotl32(a[14]^d4, 7);
        b[23]=rotl32(a[15]^d0, 9);  b[ 8]=rotl32(a[16]^d1,13);  b[18]=rotl32(a[17]^d2,15); b[ 3]=rotl32(a[18]^d3,21); b[13]=rotl32(a[19]^d4, 8);
        b[14]=rotl32(a[20]^d0,18);  b[24]=rotl32(a[21]^d1, 2);  b[ 9]=rotl32(a[22]^d2,29); b[19]=rotl32(a[23]^d3,24); b[ 4]=rotl32(a[24]^d4,14);
        for(int y=0; y<25; y+=5){
            uint32_t t0=b[y],t1=b[y+1],t2=b[y+2],t3=b[y+3],t4=b[y+4];
            a[y+0]=t0^((~t1)&t2); a[y+1]=t1^((~t2)&t3); a[y+2]=t2^((~t3)&t4); a[y+3]=t3^((~t4)&t0); a[y+4]=t4^((~t0)&t1);
        }
        a[0]^=RC32[r];
    }
}
static inline uint64_t splitmix(uint64_t &x){
    x+=0x9e3779b97f4a7c15ULL; uint64_t z=x;
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31);
}
static void run_test(const char *label, int D, const uint32_t base[25]){
    // First cross-check unrolled f800 against known sanity (just verify determinism & speed)
    uint32_t sum[25]={0};
    uint64_t M = 1ULL << D;
    double t0 = omp_get_wtime();
    // Chunk outer loop over 2^16 blocks of 2^(D-16) for great cache/load balance!
    uint64_t outer = 1ULL << (D - 16);
    #pragma omp parallel
    {
        uint32_t lsum[25]={0};
        #pragma omp for schedule(static)
        for(uint64_t hi=0; hi<outer; hi++){
            uint32_t b_hi = (uint32_t)(hi >> 16);          // bit 32 -> (4,9) z=0!
            uint32_t m_hi = (uint32_t)((hi & 0xFFFFULL) << 16);
            uint32_t st_base[25];
            for(int i=0;i<25;i++) st_base[i]=base[i];
            st_base[4] ^= b_hi;
            st_base[9] ^= b_hi;
            for(uint32_t lo=0; lo<65536u; lo++){
                uint32_t m = m_hi | lo;
                uint32_t a[25];
                for(int i=0;i<25;i++) a[i]=st_base[i];
                a[2] ^= m;
                a[7] ^= m;
                keccak_f800_6r(a);
                for(int i=0;i<25;i++) lsum[i] ^= a[i];
            }
        }
        #pragma omp critical
        for(int i=0;i<25;i++) sum[i] ^= lsum[i];
    }
    double dt = omp_get_wtime() - t0;
    int zb=0, zrate=0;
    for(int i=0;i<25;i++){
        int c = 32 - __builtin_popcount(sum[i]);
        zb += c;
        if(i<17) zrate += c;
    }
    printf("[%s] D=%d (2^%d = %llu evals) in %.2f s (%.1f M/s): zero = %d/800 (rate = %d/544)\n",
           label, D, D, (unsigned long long)M, dt, (double)M/dt/1e6, zb, zrate);
    fflush(stdout);
}
int main(){
    // First cross-check unrolled rho/pi indexing against reference formula!
    const int RHO_RAW[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
    uint64_t rng = 0x514c534e494353ULL;
    uint32_t base[25];
    for(int i=0;i<25;i++) base[i]=(uint32_t)splitmix(rng);
    // Rotated Row-0 tweak (rot=8 on f[800]):
    base[0] = 0xdeadbeefu;
    base[1] = rotl32(base[0], 8);
    // Self-check unrolled vs loop!
    uint32_t a1[25], a2[25];
    memcpy(a1, base, sizeof(base)); memcpy(a2, base, sizeof(base));
    keccak_f800_6r(a1);
    for(int r=0;r<6;r++){
        uint32_t c[5],d[5],b[25];
        for(int x=0;x<5;x++) c[x]=a2[x]^a2[x+5]^a2[x+10]^a2[x+15]^a2[x+20];
        for(int x=0;x<5;x++) d[x]=c[(x+4)%5]^rotl32(c[(x+1)%5],1);
        for(int i=0;i<25;i++) a2[i]^=d[i%5];
        for(int x=0;x<5;x++) for(int y=0;y<5;y++) b[y+5*((2*x+3*y)%5)]=rotl32(a2[x+5*y],RHO_RAW[x+5*y]%32);
        for(int y=0;y<5;y++){
            uint32_t t0=b[5*y],t1=b[5*y+1],t2=b[5*y+2],t3=b[5*y+3],t4=b[5*y+4];
            a2[5*y+0]=t0^((~t1)&t2); a2[5*y+1]=t1^((~t2)&t3); a2[5*y+2]=t2^((~t3)&t4); a2[5*y+3]=t3^((~t4)&t0); a2[5*y+4]=t4^((~t0)&t1);
        }
        a2[0]^=RC32[r];
    }
    for(int i=0;i<25;i++) assert(a1[i]==a2[i]);
    printf("Self-check PASS: unrolled keccak_f800_6r matches reference 100%%!\n");
    run_test("CTRL MiniSHAKE 6/12r 2-child 32B (rot=8)", 24, base);
    run_test("CTRL MiniSHAKE 6/12r 2-child 32B (rot=8)", 32, base);
    run_test("LIVE MiniSHAKE 6/12r 2-child 32B (rot=8)", 33, base);
    return 0;
}
