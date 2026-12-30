// Enumerate signed row and column permutation classes with prescribed row minority.
// The last majority row added has maximum incident cost in that prefix.
#define bit mask_bit
#include "../../src/matrix.hpp"
#undef bit
#include <map>
#include "nauty.h"

struct Search {
    int n, p, m, budget, bound[N+1]={}, cost[N+1]={};
    Mat x;
    struct Word { Mask a; int price; };
    vector<vector<Word>> pool;
    map<Mat,bool> seen[N+1];
    long long visits[N+1]={};
    Search(int n, int p, int limit):n(n),p(p),m(n-p),
        budget((limit/8-p*m)/4),pool(n+1) {
        assert(n>=8 && n<=20 && !(n%4) && p>=0 && 2*p<=n && limit/8>=p*m);
        for (int i=0;i<=n;++i) cost[i]=sq(n/2-i)/4;
        for (int i=n;i>=m;--i) bound[i]=budget;
        for (int i=m;i>=2;--i) bound[i-1]=bound[i]-(2*bound[i]+i-1)/i;
        for (Mask a=0;a<mask_bit(n-1);++a) {
            int w=popcount(a);
            if ((p || !(w%2)) && cost[w]<=budget) pool[1].push_back({a,cost[w]});
        }
    }

    // Two vertices per line, joined to each other. Colors distinguish axes.
    // A cross edge joins orientations whose signed entry is positive.
    Mat canonical(long long *group = nullptr) {
        int k=x.size(), v=2*(n+k), width=SETWORDSNEEDED(v);
        graph g[160], canonicalGraph[160];
        int lab[80],ptn[80],orbits[80];
        DEFAULTOPTIONS_GRAPH(options);
        options.getcanon=TRUE;
        options.defaultptn=FALSE;
        EMPTYGRAPH(g,width,v);
        for (int i=0;i<v;++i) {
            lab[i]=i;
            ptn[i]=(i!=2*k-1 && i!=v-1);
            if (!(i&1)) ADDONEEDGE(g,i,i+1,width);
        }
        for (int i=0;i<k;++i) for (int j=0;j<n;++j) {
            int t=(x[i]>>j)&1;
            ADDONEEDGE(g,2*i,2*(k+j)+t,width);
            ADDONEEDGE(g,2*i+1,2*(k+j)+1-t,width);
        }
        // A line's sum of squared dot products is an invariant of this
        // prefix. Use it to refine the initial vertex colors.
        Mask cols[20]={};
        int color[40]={};
        for (int i=0;i<k;++i) {
            for (int j=0;j<n;++j) cols[j]|=((x[i]>>j)&1)<<i;
            for (int j=0;j<i;++j) {
                int w=sq(dot(x[i],x[j],n));
                color[i]+=w;
                color[j]+=w;
            }
        }
        for (int i=0;i<n;++i) {
            color[k+i]+=100000;
            for (int j=0;j<i;++j) {
                int w=sq(dot(cols[i],cols[j],k));
                color[k+i]+=w;
                color[k+j]+=w;
            }
        }
        sort(lab,lab+v,[&](int a,int b) { return color[a/2]<color[b/2]; });
        for (int i=0;i<v;++i) ptn[i]=(i+1<v && color[lab[i]/2]==color[lab[i+1]/2]);
        statsblk stats;
        densenauty(g,lab,ptn,orbits,&options,&stats,width,v,canonicalGraph);
        assert(!stats.errstatus);
        if (group) {
            assert(stats.grpsize2==0 || stats.grpsize2==10);
            double size=stats.grpsize1*(stats.grpsize2 ? 1e10 : 1);
            assert(size>0 && size<1e13);
            *group=static_cast<long long>(size+0.5);
            assert(size-*group<0.01 && size-*group> -0.01);
        }
        // Keep the sign matrix in the induced order and orientations.
        // The key is an actual representative, so equality suffices for pruning.
        bool used[40]={};
        int r[20],c[20],nr=0,nc=0;
        for (int a=0;a<v;++a) {
            int b=lab[a];
            if (used[b/2]) continue;
            used[b/2]=true;
            if (b<2*k) r[nr++]=b;
            else c[nc++]=b-2*k;
        }
        assert(nr==k && nc==n);
        Mat key(k);
        for (int i=0;i<k;++i) for (int j=0;j<n;++j)
            key[i]|=(((x[r[i]/2]>>(c[j]/2))^r[i]^c[j])&1)<<j;
        return key;
    }

    void visit(int spent, Mask adj) {
        int k=x.size();
        ++visits[k];

        if (k==n) {
            int e=8*(p*m+4*spent);
            assert(energy(x)==e);
            cout<<n<<" "<<p<<" "<<e<<" "<<encode(x)<<"\n";
            return;
        }
        int deg[N]={};
        for (int i=0;i<k;++i) for (int j=0;j<i;++j) {
            int d=cost[popcount(x[i]^x[j])];
            deg[i]+=d;
            deg[j]+=d;
        }
        for (auto [a,u]:pool[k]) {
            if (spent+u>bound[k+1] || ((popcount(a)&1)!=(k>=m))) continue;
            if (~a & (a>>1) & adj) continue;
            int remain=(k<m?m:n)-k-1;
            if (spent+(remain+1)*u>budget) continue;
            // While adding minority rows, maximize over minority rows only.
            bool largest=true;
            for (int j=k<m?0:m;j<k;++j) {
                if (deg[j]+cost[popcount(x[j]^a)]>u) { largest=false; break; }
            }
            if (!largest) continue;
            x.push_back(a);
            bool fresh=seen[k+1].emplace(canonical(),true).second;
            x.pop_back();
            if (!fresh) continue;
            if (k+1<n) {
                auto &next=pool[k+1];
                next.clear();
                int left=budget-spent-u-max(remain-1,0)*u;
                for (auto [b,w]:pool[k]) {
                    if (w>left || (k+1>=m && !(popcount(b)&1))) continue;
                    int total=w+cost[popcount(a^b)];
                    if (total<=left) next.push_back({b,total});
                }
                if (next.empty()) continue;
            }
            x.push_back(a);
            visit(spent+u,adj & ~(a^(a>>1)));
            x.pop_back();
        }
    }
    void run() {
        x.push_back(0);
        visit(0,low(n-1));
        for (int i=1;i<=n;++i)
            cerr<<n<<","<<p<<","<<i<<","<<visits[i]<<","<<seen[i].size()<<"\n";
    }
};
#ifndef LEVELS_ORBIT_CHECK
int main(int argc,char **argv) {
    if (argc!=4) return 2;
    int n=stoi(argv[1]),p=stoi(argv[2]),e=stoi(argv[3]);
    nauty_check(WORDSIZE,SETWORDSNEEDED(4*n),4*n,NAUTYVERSIONID);
    Search(n,p,e).run();
}
#endif
