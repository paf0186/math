// Produce permutation witnesses for every admissible support prefix.
// The Lean checker does not depend on nauty or on canonical labelling.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include "nauty.h"

using Row = std::array<int,12>;
using Labels = std::array<int,24>;
using Id = std::pair<int,Labels>;

struct Search {
    int q, m;
    Row s{};
    std::map<Row,Id> seen[13];

    Row key(int k, Labels &lab) const {
        graph g[24], canon[24];
        int ptn[24], orbits[24], v=k+m;
        DEFAULTOPTIONS_GRAPH(options);
        options.getcanon=TRUE;
        options.defaultptn=FALSE;
        EMPTYGRAPH(g,1,v);
        for (int i=0;i<v;i++) lab[i]=i,ptn[i]=(i+1!=k && i+1!=v);
        for (int i=0;i<k;i++) for (int j=0;j<m;j++)
            if ((s[i]>>j)&1) ADDONEEDGE(g,i,k+j,1);
        statsblk stats;
        densenauty(g,lab.data(),ptn,orbits,&options,&stats,1,v,canon);
        assert(stats.errstatus==0);
        Row r{};
        for (int i=0;i<k;i++) for (int j=0;j<m;j++)
            r[i]|=((s[lab[i]]>>(lab[k+j]-k))&1)<<j;
        return r;
    }

    void permutation(int start, int count, const Labels &old, const Labels &now) const {
        Row p, inv;
        std::iota(p.begin(),p.end(),0);
        for (int i=start;i<start+count;i++) p[old[i]-start]=now[i]-start;
        for (int j=0;j<m;j++) inv[p[j]]=j;
        for (auto &v : {p,inv}) {
            unsigned long long a=0;
            for (int j=m-1;j>=0;j--) a=(a<<4)+v[j];
            std::cout<<" "<<a;
        }
    }

    void visit(int k, int number) {
        std::cout<<"v "<<q<<" "<<k<<" "<<number;
        for (int j=0;j<k;j++) std::cout<<" "<<s[j];
        std::cout<<"\n";
        if (k==m) return;
        for (unsigned a=0;a<(1u<<m);a++) {
            if (std::popcount(a)!=q-1) continue;
            bool ok=true;
            for (int j=0;j<k;j++)
                if (std::popcount(a&s[j])%2) ok=false;
            if (!ok) continue;
            s[k]=a;
            Labels lab{};
            Row r=key(k+1,lab);
            auto &next=seen[k+1];
            auto [it,fresh]=next.emplace(r,Id{next.size(),lab});
            const auto &[dst,old]=it->second;
            std::cout<<"e "<<q<<" "<<k<<" "<<number<<" "<<a<<" "<<dst;
            permutation(0,k+1,old,lab);
            permutation(k+1,m,old,lab);
            std::cout<<"\n";
            if (fresh) visit(k+1,dst);
        }
    }
};

int main() {
    assert(WORDSIZE>=24);
    nauty_check(WORDSIZE,1,24,NAUTYVERSIONID);
    for (int q : {3,4,6}) {
        Search s{};
        s.q=q;
        s.m=2*q;
        s.visit(0,0);
    }
}
