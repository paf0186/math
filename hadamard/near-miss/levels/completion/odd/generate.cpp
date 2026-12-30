// Generate the sign patterns for the order 36 example from the two arrays.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <immintrin.h>
#include <iostream>
#include <vector>

using namespace std;
using Bits = unsigned;
constexpr int m=18, M=1<<m, weight=12;
using Row = array<int,m>;
using Mat = array<Row,m>;
Mat U, V;
vector<Bits> by_syndrome[M];
Row sums[M];

Bits parity(const Row& r, int j) {
    Bits b=0;
    for (int i=0;i<m;i++) b|=Bits((r[i]>>j)&1)<<i;
    return b;
}

struct alignas(32) Block {
    __m256i x;
};
Block pack(const Row& r) {
    alignas(32) signed char v[32]={};
    for (int i=0;i<m;i++) v[i]=r[i];
    return {_mm256_load_si256((__m256i*)v)};
}

// Squared norm of the least absolute representatives modulo sixteen.
__m256i squares, eight;
int norm(__m256i v) {
    auto idx=_mm256_and_si256(v,_mm256_set1_epi8(15));
    auto t=_mm256_shuffle_epi8(squares,idx);
    auto s=_mm256_sad_epu8(t,_mm256_setzero_si256());
    auto u=_mm_add_epi64(_mm256_extracti128_si256(s,1),_mm256_extracti128_si256(s,0));
    return _mm_cvtsi128_si32(u)+_mm_extract_epi32(u,2);
}

void process(Bits x, Bits y, Bits z, Row r) {
    Bits a=x|y|z;
    for (int i=0;i<m;i++) r[i]+=4*sums[z][i];
    assert(!parity(r,0) && !parity(r,1) && !parity(r,2));
    if (!(popcount(parity(r,3))&1)) return;
    // Retain a subset of lifts. Completeness is checked on the output.
    assert(x|y);
    if ((z>>countr_zero(x|y))&1) return;
    Row e;
    for (int i=0;i<m;i++) e[i]=((x>>i)&1)+2*((y>>i)&1)+4*((z>>i)&1);

    // Start with all signs positive and traverse the remaining signs in
    // Gray code order. Byte arithmetic preserves the low four bits.
    Block delta[m];
    Bits one[m];
    int k=0;
    for (Bits s=a;s;s&=s-1) {
        int j=countr_zero(s);
        one[k]=1u<<j;
        Row offset;
        for (int i=0;i<m;i++) {
            int t=e[j]*V[j][i];
            r[i]-=t;
            offset[i]=2*t;
        }
        delta[k++]=pack(offset);
    }
    auto acc=pack(r).x;
    Bits b=0;
    for (int j=0;j<(1<<(k-1));j++) {
        if (j) {
            int h=countr_zero((Bits)j);
            b^=one[h];
            if (b&one[h]) acc=_mm256_add_epi8(acc,delta[h].x);
            else acc=_mm256_sub_epi8(acc,delta[h].x);
        }
        int n1=norm(acc), n2=norm(_mm256_add_epi8(acc,eight));
        if (min(n1,n2)>80) continue;
        Row w=e;
        if (n2<n1) w[0]+=8;
        cout<<a<<" "<<b;
        for (int v:w) cout<<" "<<v;
        cout<<"\n";
    }
}

int main() {
    ios::sync_with_stdio(false);
    int h;
    for (int i=0;i<6;i++) cin>>h;
    for (Mat* p:{&V,&U}) for (auto& r:*p) for (int& x:r) cin>>x;
    assert(cin.good());
    alignas(32) unsigned char table[32];
    for (int i=0;i<32;i++) {
        int x=min(i%16,16-i%16);
        table[i]=x*x;
    }
    squares=_mm256_load_si256((__m256i*)table);
    Row add;
    add.fill(8);
    eight=pack(add).x;

    // Solve U^T e = 0 modulo eight one binary digit at a time.
    for (Bits i=0;i<M;i++) {
        if (i) for (int j=0;j<m;j++)
            sums[i][j]=sums[i&(i-1)][j]+U[countr_zero(i)][j];
        by_syndrome[parity(sums[i],0)].push_back(i);
    }
    for (Bits x:by_syndrome[0]) {
        if (popcount(x)>weight) continue;
        for (Bits y:by_syndrome[parity(sums[x],1)]) {
            if (popcount(x|y)>weight) continue;
            Row r;
            for (int i=0;i<m;i++) r[i]=sums[x][i]+2*sums[y][i];
            for (Bits z:by_syndrome[parity(r,2)])
                if (popcount(x|y|z)<=weight) process(x,y,z,r);
        }
    }
}
