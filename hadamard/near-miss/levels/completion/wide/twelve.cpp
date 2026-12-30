// Orthogonal pairs of complementary weighing matrices of order twelve.
#include <array>
#include <vector>
#include <iostream>
#include <cassert>
#include <set>
#include <bit>
#include <algorithm>
#include "nauty.h"
using std::array, std::vector, std::cout, std::cerr, std::popcount;

constexpr int m=12, all=(1<<m)-1;
using Rows=array<int,m>;
Rows support;
std::set<Rows> seen[m+1];
vector<int> candidates;
long long pairs_found=0;

Rows key(int k) {
    graph g[24], canon[24];
    int lab[24], ptn[24], orbits[24], v=k+m;
    DEFAULTOPTIONS_GRAPH(options);
    options.getcanon=TRUE;
    options.defaultptn=FALSE;
    EMPTYGRAPH(g,1,v);
    for (int i=0;i<v;i++) lab[i]=i,ptn[i]=(i+1!=k && i+1!=v);
    for (int i=0;i<k;i++) for(int j=0;j<m;j++)
        if ((support[i]>>j)&1) ADDONEEDGE(g,i,k+j,1);
    statsblk stats;
    densenauty(g,lab,ptn,orbits,&options,&stats,1,v,canon);
    assert(stats.errstatus==0);
    Rows r={};
    for (int i=0;i<k;i++) for (int j=0;j<m;j++)
        r[i]|=((support[lab[i]]>>(lab[k+j]-k))&1)<<j;
    return r;
}

void signings(const Rows &s, Rows &negative, int k, int used, vector<Rows> &out) {
    if (k==m) {
        out.push_back(negative);
        return;
    }
    int choices=s[k]&used;
    if (choices) choices&=choices-1;
    for (int a=choices;;a=(a-1)&choices) {
        bool ok=true;
        for (int i=0;i<k;i++) {
            unsigned overlap=s[i]&s[k];
            if (2*popcount(overlap&(negative[i]^a))!=popcount(overlap)) {
                ok=false;
                break;
            }
        }
        if (ok) {
            negative[k]=a;
            signings(s,negative,k+1,used|s[k],out);
        }
        if (!a) break;
    }
}

void emit(const Rows &s, const Rows &x) {
    for (int i=0;i<m;i++) for (int j=0;j<m;j++)
        cout<<((s[i]>>j)&1 ? 1-2*((x[i]>>j)&1) : 0)<<(j+1==m?'\n':' ');
}

void visit(int k, int adj) {
    if (k==m) {
        Rows other, scratch;
        for (int i=0;i<m;i++) other[i]=support[i]^all;
        vector<Rows> u,v;
        signings(support,scratch,0,0,u);
        if (!u.empty()) signings(other,scratch,0,0,v);
        cerr<<"support "<<seen[m].size()<<" orientations "<<u.size()<<" "<<v.size()<<"\n";
        for (auto &a:u) for (auto &b:v) {
            cout<<"6 "<<pairs_found++<<" "<<seen[m].size()<<" 0 0 0\n";
            emit(other,b);
            emit(support,a);
        }
        return;
    }
    int full=0,needed=0;
    for (int j=0;j<m;j++) {
        int t=0;
        for (int i=0;i<k;i++) t+=(support[i]>>j)&1;
        if (t==5) full|=1<<j;
        if (t+m-k==5) needed|=1<<j;
    }
    for (int a:candidates) {
        if (a&full || (~a&needed) || (~a&(a>>1)&adj)) continue;
        bool ok=true;
        for (int i=0;i<k;i++) if (popcount(unsigned(a&support[i]))&1) {
            ok=false;
            break;
        }
        if (!ok) continue;
        support[k]=a;
        if (seen[k+1].insert(key(k+1)).second)
            visit(k+1,adj&~(a^(a>>1)));
    }
}

int main() {
    assert(WORDSIZE>=24);
    nauty_check(WORDSIZE,1,24,NAUTYVERSIONID);
    for (unsigned i=0;i<=all;i++) if (popcount(i)==5) candidates.push_back(i);
    visit(0,all>>1);
    cerr<<"prefixes";
    for (int i=1;i<=m;i++) cerr<<" "<<seen[i].size();
    cerr<<"\ninputs "<<pairs_found<<"\n";
}
