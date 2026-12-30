// Enumerate complementary ternary rows modulo sign, matching absolute products.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <immintrin.h>
#include <omp.h>
using namespace std;

using Bits = unsigned;
using Block = __m256i;
struct alignas(32) Column {
    Block x;
};
struct Data {
    int q, m, id, w[4];
    Column v[24], u[24];
    bool read() {
        if (!(cin>>q>>id)) return false;
        assert(q>=2 && q<=12 && q%2==0);
        m=2*q;
        for (auto &a:w) cin>>a;
        for (Column *p:{v,u}) {
            alignas(32) signed char a[24][32]={};
            for (int i=0;i<m;i++) for (int j=0;j<m;j++) {
                int t;
                cin>>t;
                assert(-1<=t && t<=1);
                a[j][i]=t;
            }
            for (int j=0;j<m;j++) p[j].x=_mm256_load_si256((Block*)a[j]);
        }
        assert(cin.good());
        return true;
    }
};

// The first nonzero of each vector is positive. Use Gray code on the rest.
template<class F> void products(const Column *p, Bits set, F callback) {
    Block acc=_mm256_setzero_si256();
    Column delta[12];
    int n=0;
    for (;set;set&=set-1) {
        Block t=p[countr_zero(set)].x;
        acc=_mm256_add_epi8(acc,t);
        if (n) delta[n-1].x=_mm256_add_epi8(t,t);
        ++n;
    }
    int last=(1<<(n-1));
    callback(acc);
    for (int k=1;k<last;k++) {
        int j=countr_zero((Bits)k);
        if ((k>>(j+1))&1) acc=_mm256_add_epi8(acc,delta[j].x);
        else acc=_mm256_sub_epi8(acc,delta[j].x);
        callback(acc);
    }
}

constexpr int B=4096;
inline unsigned bucket(Block w) {
    auto lo=Bits(_mm256_movemask_epi8(_mm256_slli_epi16(w,6)));
    auto hi=Bits(_mm256_movemask_epi8(_mm256_slli_epi16(w,5)));
    return (lo*0x9e3779b9u+hi*0x6a09e667u)>>(32-12);
}

void count(const Data &z) {
    const int m=z.m, a=z.q-1;
    const Bits all=(1u<<m)-1;
    int nt=omp_get_max_threads();
    vector<vector<unsigned>> counts(nt,vector<unsigned>(all+1));
    vector<Bits> sets;
    for (Bits s=0;s<=all;++s) if (popcount(s)==a) sets.push_back(s);
    #pragma omp parallel
    {
        auto &f=counts[omp_get_thread_num()];
        Column left[1024];
        int head[B], link[1024];
        #pragma omp for schedule(dynamic,128)
        for (size_t r=0;r<sets.size();++r) {
            Bits s=sets[r];
            fill(head,head+B,-1);
            int n=0;
            products(z.v,s,[&](Block x) {
                unsigned b=bucket(_mm256_abs_epi8(x));
                left[n].x=x;
                link[n]=head[b];
                head[b]=n++;
            });
            products(z.u,s^all,[&](Block y) {
                Block absY=_mm256_abs_epi8(y);
                for (int i=head[bucket(absY)];i>=0;i=link[i]) {
                    Block x=left[i].x;
                    if (_mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_abs_epi8(x),absY))!=-1)
                        continue;
                    Bits mask=all & _mm256_movemask_epi8(_mm256_xor_si256(x,y));
                    Bits free=all & _mm256_movemask_epi8(_mm256_cmpeq_epi8(y,_mm256_setzero_si256()));
                    assert(!(mask&free) && free!=all);
                    for (Bits w=free;;w=(w-1)&free) {
                        ++f[mask|w];
                        ++f[all^(mask|w)];
                        if (!w) break;
                    }
                }
            });
        }
    }
    int best=-1, arg=-1;
    vector<int> hist(m+1);
    for (Bits s=0;s<=all/2;s++) {
        int t=0;
        for (auto &f:counts) {
            assert(f[s]==f[all^s]);
            t+=f[s];
        }
        assert(t<=m);
        hist[t]++;
        if (t>best) best=t,arg=s;
    }
    cout<<z.q<<","<<z.id;
    for (int a:z.w) cout<<","<<a;
    cout<<","<<best<<","<<arg<<","<<hist[m];
    for (int x:hist) cout<<","<<x;
    cout<<endl;
}

int main(int argc,char **argv) {
    Data z;
    while (z.read()) {
        if (argc>1 && z.id<stoi(argv[1])) continue;
        if (argc>2 && z.id>=stoi(argv[2])) break;
        count(z);
    }
}
