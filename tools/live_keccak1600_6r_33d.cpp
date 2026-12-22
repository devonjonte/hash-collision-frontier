#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static const uint64_t RC64[6] = {
    0x0000000000000001ULL,0x0000000000008082ULL,0x800000000000808aULL,
    0x8000000080008000ULL,0x000000000000808bULL,0x8000000080000001ULL
};
static inline uint64_t rotl64(uint64_t x, int n){ return (x<<n)|(x>>(64-n)); }
static inline void keccak_f1600_6r(uint64_t a[25]){
    for(int r=0; r<6; r++){
        uint64_t c0=a[0]^a[5]^a[10]^a[15]^a[20];
        uint64_t c1=a[1]^a[6]^a[11]^a[16]^a[21];
        uint64_t c2=a[2]^a[7]^a[12]^a[17]^a[22];
        uint64_t c3=a[3]^a[8]^a[13]^a[18]^a[23];
        uint64_t c4=a[4]^a[9]^a[14]^a[19]^a[24];
        uint64_t d0=c4^rotl64(c1,1);
        uint64_t d1=c0^rotl64(c2,1);
        uint64_t d2=c1^rotl64(c3,1);
        uint64_t d3=c2^rotl64(c4,1);
        uint64_t d4=c3^rotl64(c0,1);
        uint64_t b[25];
        b[ 0]=a[ 0]^d0;             b[10]=rotl64(a[ 1]^d1, 1);  b[20]=rotl64(a[ 2]^d2,62); b[ 5]=rotl64(a[ 3]^d3,28); b[15]=rotl64(a[ 4]^d4,27);
        b[16]=rotl64(a[ 5]^d0,36);  b[ 1]=rotl64(a[ 6]^d1,44);  b[11]=rotl64(a[ 7]^d2, 6); b[21]=rotl64(a[ 8]^d3,55); b[ 6]=rotl64(a[ 9]^d4,20);
        b[ 7]=rotl64(a[10]^d0, 3);  b[17]=rotl64(a[11]^d1,10);  b[ 2]=rotl64(a[12]^d2,43); b[12]=rotl64(a[13]^d3,25); b[22]=rotl64(a[14]^d4,39);
        b[23]=rotl64(a[15]^d0,41);  b[ 8]=rotl64(a[16]^d1,45);  b[18]=rotl64(a[17]^d2,15); b[ 3]=rotl64(a[18]^d3,21); b[13]=rotl64(a[19]^d4, 8);
        b[14]=rotl64(a[20]^d0,18);  b[24]=rotl64(a[21]^d1, 2);  b[ 9]=rotl64(a[22]^d2,61); b[19]=rotl64(a[23]^d3,56); b[ 4]=rotl64(a[24]^d4,14);
        for(int y=0; y<25; y+=5){
            uint64_t t0=b[y],t1=b[y+1],t2=b[y+2],t3=b[y+3],t4=b[y+4];
            a[y+0]=t0^((~t1)&t2); a[y+1]=t1^((~t2)&t3); a[y+2]=t2^((~t3)&t4); a[y+3]=t3^((~t4)&t0); a[y+4]=t4^((~t0)&t1);
        }
        a[0]^=RC64[r];
    }
}
static inline uint64_t splitmix(uint64_t &x){
    x+=0x9e3779b97f4a7c15ULL; uint64_t z=x;
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31);
}
static void run_test(const char *label, int D, const uint64_t base[25]){
    uint64_t sum[25]={0};
    uint64_t M = 1ULL << D;
    uint64_t outer = 1ULL << (D - 16);
    double t0 = omp_get_wtime();
    #pragma omp parallel
    {
        uint64_t lsum[25]={0};
        #pragma omp for schedule(static)
        for(uint64_t hi=0; hi<outer; hi++){
            uint64_t m_hi = hi << 16;
            uint64_t sb2 = base[2] ^ m_hi, sb7 = base[7] ^ m_hi;
            for(uint64_t lo=0; lo<65536ULL; lo++){
                uint64_t a[25];
                for(int i=0;i<25;i++) a[i]=base[i];
                a[2] = sb2 ^ lo;
                a[7] = sb7 ^ lo;
                keccak_f1600_6r(a);
                for(int i=0;i<25;i++) lsum[i] ^= a[i];
            }
        }
        #pragma omp critical
        for(int i=0;i<25;i++) sum[i] ^= lsum[i];
    }
    double dt = omp_get_wtime() - t0;
    int zb=0, zrate=0;
    for(int i=0;i<25;i++){
        int c = 64 - __builtin_popcountll(sum[i]);
        zb += c;
        if(i<17) zrate += c;
    }
    printf("[%s] D=%d (2^%d = %llu evals) in %.2f s (%.1f M/s): zero = %d/1600 (rate = %d/1088)\n",
           label, D, D, (unsigned long long)M, dt, (double)M/dt/1e6, zb, zrate);
    fflush(stdout);
}
int main(){
    const int RHO_RAW[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
    uint64_t rng = 0x545552424f534841ULL;
    uint64_t base[25];
    for(int i=0;i<25;i++) base[i]=splitmix(rng);
    // Rotated Row-0 tweak (rot=24 on f[1600]):
    base[0] = 0x0123456789abcdefULL & ((1ULL<<58)-1);
    base[1] = rotl64(base[0], 24);
    // Self-check unrolled vs loop!
    uint64_t a1[25], a2[25];
    memcpy(a1, base, sizeof(base)); memcpy(a2, base, sizeof(base));
    keccak_f1600_6r(a1);
    for(int r=0;r<6;r++){
        uint64_t c[5],d[5],b[25];
        for(int x=0;x<5;x++) c[x]=a2[x]^a2[x+5]^a2[x+10]^a2[x+15]^a2[x+20];
        for(int x=0;x<5;x++) d[x]=c[(x+4)%5]^rotl64(c[(x+1)%5],1);
        for(int i=0;i<25;i++) a2[i]^=d[i%5];
        for(int x=0;x<5;x++) for(int y=0;y<5;y++) b[y+5*((2*x+3*y)%5)]=rotl64(a2[x+5*y],RHO_RAW[x+5*y]);
        for(int y=0;y<5;y++){
            uint64_t t0=b[5*y],t1=b[5*y+1],t2=b[5*y+2],t3=b[5*y+3],t4=b[5*y+4];
            a2[5*y+0]=t0^((~t1)&t2); a2[5*y+1]=t1^((~t2)&t3); a2[5*y+2]=t2^((~t3)&t4); a2[5*y+3]=t3^((~t4)&t0); a2[5*y+4]=t4^((~t0)&t1);
        }
        a2[0]^=RC64[r];
    }
    for(int i=0;i<25;i++) assert(a1[i]==a2[i]);
    printf("Self-check PASS: unrolled keccak_f1600_6r matches reference 100%%!\n");
    run_test("CTRL f[1600] 6/12r 3-child 48B (rot=24)", 32, base);
    run_test("LIVE f[1600] 6/12r 3-child 48B (rot=24)", 33, base);
    return 0;
}
