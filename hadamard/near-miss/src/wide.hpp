#pragma once
#include "repair.hpp"

// Certify that no positive cut exists. For each positive edge ij, reserve
// enough negative weight on paths i,k,j to pay for it. A cut separating
// i and j cuts at least one edge of each such path.
inline bool covered(Cut &a) {
    for (int i=1;i<a.n;++i) for (int j=0;j<i;++j) if (a.w[i][j]>0) {
        int left=a.w[i][j];
        for (int k=0;left && k<a.n;++k) {
            if (k==i || k==j || a.w[i][k]>=0 || a.w[j][k]>=0) continue;
            int use=min({left,-a.w[i][k],-a.w[j][k]});
            a.w[k][i]=a.w[i][k]+=use;
            a.w[k][j]=a.w[j][k]+=use;
            left-=use;
        }
        if (left) return false;
    }
    return true;
}

// Exact fallback on the original graph. Fix vertex 0 outside R.
// The bound prices edges from each unassigned vertex to the prefix
// using the better side, then counts every remaining positive edge.
struct CutSearch {
    const Cut &a;
    int pos[N+1]={},to[2][N]={};
    Mask r=0;
    int value=0;
    explicit CutSearch(const Cut &cut):a(cut) {
        for (int i=a.n-1;i>=0;--i) {
            pos[i]=pos[i+1];
            for (int j=i+1;j<a.n;++j) pos[i]+=max(0,a.w[i][j]);
        }
    }
    bool visit(int i,int score,Mask mask) {
        if (i==a.n) {
            if (score<=0) return false;
            r=mask;
            value=score;
            return true;
        }
        int upper=score+pos[i];
        for (int j=i;j<a.n;++j) upper+=max(to[0][j],to[1][j]);
        if (upper<=0) return false;
        for (int side=0;side<=(i>0);++side) {
            for (int j=i+1;j<a.n;++j) to[side][j]+=a.w[i][j];
            if (visit(i+1,score+to[1-side][i],mask|(side?bit(i):0))) return true;
            for (int j=i+1;j<a.n;++j) to[side][j]-=a.w[i][j];
        }
        return false;
    }
};

inline Move wide(const Mat &x) {
    int n=x.size();
    if (n>=8 && matching(x) && matching(transpose(x))) return {};
    for (int t=0;t<(n<=20?1:2);++t) {
        Mat y=t?transpose(x):x;
        int max_size=n<=20?n/2:4;
        for (int k=1;k<=max_size;++k) {
            for (uint64_t u=(uint64_t(1)<<k)-1;u<(uint64_t(1)<<n);) {
                Mask c=u;
                if (k*2==n && (c&bit(n-1))) break;
                Cut a(y,c);
                if (!covered(a)) {
                    Cut original(y,c);
                    CutSearch solver(original);
                    if (solver.visit(0,0,0))
                        return {-8*solver.value,t?c:solver.r,t?solver.r:c};
                }
                uint64_t z=u&-u,v=u+z;
                u=v+(((u^v)>>2)/z);
            }
        }
    }
    return {};
}
