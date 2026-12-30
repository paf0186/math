#pragma once
#include "matrix.hpp"

// For a fixed column mask, a rectangle changes only row pairs crossing
// the row cut. Store minus the change divided by 8 as edge weights.
struct Cut {
    int w[N][N], degree[N];
    int n;
    Cut(const Mat &x,Mask c):n(x.size()) {
        fill(degree,degree+n,0);
        for (int i=0;i<n;++i) for (int j=0;j<i;++j) {
            int z=popcount(c)-2*popcount(c&(x[i]^x[j]));
            int v=z*(dot(x[i],x[j],n)-z);
            w[i][j]=w[j][i]=v;
            degree[i]+=v;
            degree[j]+=v;
        }
    }
    // A two-row cut counts an internal edge twice in the degree sum.
    int pair_score(int i,int j) const { return degree[i]+degree[j]-2*w[i][j]; }
};

inline Move small(const Mat &x,bool exchanges) {
    Move best;
    int n=x.size();
    for (int t=0;t<2;++t) {
        Mat y=t?transpose(x):x;
        auto offer=[&](int gain,Mask r,Mask c) {
            best.offer(-8*gain,t?c:r,t?r:c);
        };
        for (int a=0;a<n;++a) {
            Cut line(y,bit(a));
            for (int i=0;i<n;++i) for (int j=0;j<i;++j) {
                int pair=line.pair_score(i,j);
                if (!exchanges || ((y[i]^y[j])&bit(a)))
                    offer(pair,bit(i)|bit(j),bit(a));
                if (!exchanges) for (int k=0;k<j;++k) {
                    int gain=pair+line.degree[k]-2*(line.w[i][k]+line.w[j][k]);
                    offer(gain,bit(i)|bit(j)|bit(k),bit(a));
                }
            }
            if (!t && !exchanges) for (int b=0;b<a;++b) {
                Mask cols=bit(a)|bit(b);
                Cut two(y,cols);
                for (int i=0;i<n;++i) for (int j=0;j<i;++j)
                    offer(two.pair_score(i,j),bit(i)|bit(j),cols);
            }
        }
    }
    return best;
}

// All cuts up to complementation on each axis. Stop on first improvement.
inline Move unrestricted(const Mat &x) {
    int n=x.size();
    assert(n<=12);
    vector<int> value(bit(n-1));
    for (Mask c=1;c<bit(n-1);++c) {
        Cut cut(x,c);
        for (Mask r=1;r<bit(n-1);++r) {
            int i=countr_zero(r);
            Mask prev=r&(r-1);
            int v=value[prev]+cut.degree[i];
            for (Mask j=prev;j;j&=j-1) v-=2*cut.w[i][countr_zero(j)];
            if (v>0) return {-8*v,r,c};
            value[r]=v;
        }
    }
    return {};
}

struct Coloring {
    bool ok=true;
    vector<pair<Mask,Mask>> parts;
    explicit Coloring(const Mat &x) {
        int n=x.size();
        Mask left=low(n);
        while (left) {
            Mask queue=left&-left, a=queue, b=0;
            left^=queue;
            while (queue) {
                int i=countr_zero(queue);
                queue&=queue-1;
                for (int j=0;j<n;++j) if (i!=j && dot(x[i],x[j],n)) {
                    Mask &opp=(a&bit(i))?b:a;
                    if (left&bit(j)) {
                        queue|=bit(j);
                        opp|=bit(j);
                        left^=bit(j);
                    } else if (!(opp&bit(j))) {
                        ok=false;
                        return;
                    }
                }
            }
            if (!b) parts.emplace_back(a,b);
            else parts.insert(parts.begin(),{a,b});
        }
    }
};

// Section 5 of 2612.11583. With the row cut fixed, the column
// constraints reduce to equal or opposite signs on each nonzero edge.
inline bool solve_cols(const Mat &xt,Mask r,Mask &c) {
    int n=xt.size();
    Mask same[N]={},opp[N]={};
    for (int i=0;i<n;++i) for (int j=0;j<i;++j) {
        int g=dot(xt[i],xt[j],n), a=popcount(r)-2*popcount((xt[i]^xt[j])&r);
        if (!g && !a) continue;
        if (g && g!=2*a) return false;
        auto adj=g?opp:same;
        adj[i]|=bit(j); adj[j]|=bit(i);
    }
    Mask pos=0,neg=0;
    while ((pos|neg)!=low(n)) {
        Mask todo=bit(countr_zero(~(pos|neg)));
        pos|=todo;
        while (todo) {
            int i=countr_zero(todo);
            Mask p=(pos&bit(i))?same[i]:opp[i], q=(pos&bit(i))?opp[i]:same[i];
            if ((p&neg)||(q&pos)) return false;
            todo=(todo&(todo-1)) | ((p|q)&~(pos|neg));
            pos|=p; neg|=q;
        }
    }
    c=neg;
    return true;
}

inline Move direct(const Mat &x,bool &capped) {
    Coloring rows(x);
    if (!rows.ok) return {};
    Mat xt=transpose(x);
    Coloring cols(xt);
    if (!cols.ok) return {};
    bool t=rows.parts.size()>cols.parts.size();
    auto &parts=t?cols.parts:rows.parts;
    int count=parts.size();
    assert(count>0);
    for (Mask s=0;s<bit(count-1);++s) {
        if (s==65536) { capped=true; return {}; }
        Mask r=0,c=0;
        for (int j=0;j<count;++j)
            r|=(j && (s&bit(j-1)))?parts[j].first:parts[j].second;
        if (solve_cols(t?x:xt,r,c)) return {-energy(x),t?c:r,t?r:c};
    }
    return {};
}
inline bool matching(const Mat &x) {
    int n=x.size();
    for (int i=0;i<n;++i) {
        int degree=0;
        for (int j=0;j<n;++j) if (i!=j && dot(x[i],x[j],n)) {
            if (abs(dot(x[i],x[j],n))!=4 || ++degree>1) return false;
        }
    }
    return true;
}

enum Rule { Single, Exchange, Small, Rectangle };
struct Path {
    Mat y;
    int steps=0, e=0, first=0;
    bool capped=false;
    Path(const Mat &x,Rule rule):y(x) {
        while ((e=energy(y))) {
            Move m;
            if (rule==Rectangle) m=direct(y,capped);
            if (!m.change) m=single(y);
            if (!m.change && rule!=Single) m=small(y,rule==Exchange);
            if (!m.change && rule==Rectangle && y.size()<=12) m=unrestricted(y);
            if (!m.change) break;
            if (!steps) first=m.change;
            m.apply(y);
            ++steps;
        }
    }
};
