#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

using namespace std;
using Mask = uint32_t;
using Mat = vector<Mask>;
constexpr int N = 32;
inline Mask bit(int i) { return Mask(1) << i; }
inline Mask low(int n) { return ~Mask(0) >> (32-n); }
inline int sq(int x) { return x*x; }
inline int dot(Mask x, Mask y, int n) { return n - 2*popcount(x^y); }
inline int sign(Mask x, int j) { return (x & bit(j)) ? -1 : 1; }
inline int energy(const Mat &x) {
    int e = 0, n = x.size();
    for (int i=0;i<n;++i)
        for (int j=0;j<i;++j) e += 2*sq(dot(x[i],x[j],n));
    return e;
}
inline int dist(const Mat &x, const Mat &y) {
    assert(x.size()==y.size());
    int d=0;
    for (size_t i=0;i<x.size();++i) d+=popcount(x[i]^y[i]);
    return d;
}
inline Mat transpose(const Mat &x) {
    Mat y(x.size());
    for (size_t i=0;i<x.size();++i)
        for (Mask m=x[i];m;m&=m-1) y[countr_zero(m)] |= bit(i);
    return y;
}
inline string encode(const Mat &x) {
    ostringstream out;
    for (Mask r:x) out<<hex<<setfill('0')<<setw(x.size()/4)<<r;
    return out.str();
}
inline Mat decode(int n, const string &s) {
    assert(int(s.size())==n*n/4);
    Mat x;
    for (int i=0;i<n;++i) x.push_back(stoul(s.substr(i*(n/4),n/4),nullptr,16));
    return x;
}
inline void flip(Mat &x, Mask r, Mask c) {
    for (;r;r&=r-1) x[countr_zero(r)] ^= c;
}
struct Move {
    int change=0;
    Mask r=0,c=0;
    void offer(int delta,Mask rows,Mask cols) {
        if (delta<change) *this = {delta,rows,cols};
    }
    void apply(Mat &x) const {
        int before=energy(x);
        flip(x,r,c);
        assert(change<0 && energy(x)==before+change);
    }
};
inline Move single(const Mat &x) {
    int n=x.size();
    Move best;
    for (int i=0;i<n;++i) {
        int g[N]={};
        for (int j=0;j<n;++j) if (j!=i) g[j]=dot(x[i],x[j],n);
        for (int a=0;a<n;++a) {
            int d=n-1;
            for (int j=0;j<n;++j) d-=sign(x[i]^x[j],a)*g[j];
            best.offer(8*d,bit(i),bit(a));
        }
    }
    return best;
}
