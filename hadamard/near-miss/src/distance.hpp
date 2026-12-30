#pragma once
#include "matrix.hpp"
#include <random>

struct Random {
    mt19937_64 engine;
    explicit Random(uint64_t seed):engine(seed) {}
    int draw(int n) {
        uint64_t t=-uint64_t(n)%n, r;
        do r=engine(); while (r<t);
        return r%n;
    }
    Mask subset(int n, int k) {
        Mask w=0;
        while (popcount(w)<k) w|=bit(draw(n));
        return w;
    }
};

// Minimum cost signed row matching. Hungarian algorithm with integer potentials.
inline Mat match(const Mat &x,const Mat &h) {
    int n=x.size(), cost[N+1][N+1];
    for (int i=1;i<=n;++i) for (int j=1;j<=n;++j) {
        int c=popcount(x[i-1]^h[j-1]);
        cost[i][j]=min(c,n-c);
    }
    int u[N+1]={}, v[N+1]={}, p[N+1]={}, via[N+1]={};
    for (int i=1;i<=n;++i) {
        int slack[N+1], b=0;
        fill(slack,slack+n+1,100000);
        bool used[N+1]={};
        p[0]=i;
        do {
            used[b]=true;
            int a=p[b],next=0,delta=100000;
            for (int j=1;j<=n;++j) if (!used[j]) {
                int c=cost[a][j]-u[a]-v[j];
                if (c<slack[j]) slack[j]=c, via[j]=b;
                if (slack[j]<delta) next=j,delta=slack[j];
            }
            for (int j=0;j<=n;++j) {
                if (used[j]) u[p[j]]+=delta,v[j]-=delta;
                else slack[j]-=delta;
            }
            b=next;
        } while (p[b]);
        do {
            p[b]=p[via[b]];
            b=via[b];
        } while (b);
    }
    Mat y(n);
    for (int j=1;j<=n;++j) {
        int i=p[j]-1;
        y[i]=h[j-1];
        if (popcount(x[i]^y[i])>n/2) y[i]^=low(n);
    }
    assert(dist(x,y)==-v[0]);
    return y;
}

struct Bounds {
    Mat x, witness;
    int n, e, lo=0, hi, energyLo=0, graphLo=0;
    long long probes=0;
    explicit Bounds(const Mat &m):x(m),n(m.size()),e(energy(m)),hi(n*n+1) {
        if (!e) offer(x);
        while (8*energyLo*(n+energyLo-2)<e) ++energyLo;
    }
    void offer(const Mat &y) {
        if (y.empty()) return;
        assert(energy(y)==0);
        int a=dist(x,y);
        if (a<hi) witness=y,hi=a;
    }
    void improve(const vector<Mat> &reps, Random &rng,int restarts) {
        if (2*hi<=n) return;
        Mat xt=transpose(x);
        for (int t=0;t<restarts;++t) {
            Mat h=reps[rng.draw(reps.size())];
            for (int i=n-1;i>0;--i) swap(h[i],h[rng.draw(i+1)]);
            Mask seed=rng.engine() & low(n);
            for (Mask &r:h) r^=seed;
            for (int j=0;j<8;++j) {
                int old=dist(x,h);
                h=transpose(match(xt,transpose(match(x,h))));
                offer(h);
                if (dist(x,h)>=old || 2*hi<=n) break;
            }
        }
    }
    // The target row weights have a common parity. Reserve the least
    // permitted edit count in each row, then pay residuals on disjoint pairs.
    static int graph(const Mat &x) {
        int n=x.size(),best=n*n;
        for (int parity=0;parity<2;++parity) {
            int sum=0, base[N];
            vector<array<int,3>> edges;
            for (int i=0;i<n;++i) {
                base[i]=(popcount(x[i])^parity)&1;
                sum+=base[i];
                for (int j=0;j<i;++j) {
                    int need=abs(dot(x[i],x[j],n))/2-base[i]-base[j];
                    if (need>0) edges.push_back({need,i,j});
                }
            }
            sort(edges.rbegin(),edges.rend());
            Mask used=0;
            for (auto [w,i,j]:edges) if (!(used & (bit(i)|bit(j)))) {
                used|=bit(i)|bit(j);
                sum+=w;
            }
            best=min(best,sum);
        }
        return best;
    }
    void initial() {
        assert(hi<=n*n);
        graphLo=max(graph(x),graph(transpose(x)));
        lo=max(energyLo,graphLo);
        if (2*hi<=n) lo=hi;
        advance();
    }
    void advance() {
        while (lo<hi && (8*lo*(n-lo)>e || (hi+lo<n) ||
                        ((lo^hi)&1))) ++lo;
        assert(lo<=hi && e>=8*hi*(n-hi) && e<=8*hi*(n+hi-2));
    }
    struct Stop {};
    struct Solver {
        Bounds &b;
        int n, parity=0;
        long long cap;
        Mat y;
        int cost[N][N]={};
        Solver(Bounds &b,long long limit):b(b),n(b.n),cap(limit),y(n) {
            for (int i=0;i<n;++i) for (int j=0;j<n;++j)
                if (i!=j) cost[i][j]=abs(dot(b.x[i],b.x[j],n))/2;
        }
        void charge() { if (++b.probes>cap) throw Stop{}; }
        // Assign target rows by increasing (number of edits, row index).
        // No target at distance <= budget is lost by this ordering.
        bool visit(Mask rem,int budget,int last,int index) {
            if (!rem) {
                b.offer(y);
                return true;
            }
            charge();
            int floor[N], sum=0, count=popcount(rem);
            for (Mask s=rem;s;s&=s-1) {
                int i=countr_zero(s), a=last+(i<index);
                for (Mask t=low(n)^rem;t;t&=t-1)
                    a=max(a,abs(dot(b.x[i],y[countr_zero(t)],n))/2);
                a+=((popcount(b.x[i])^parity^a)&1);
                floor[i]=a;
                if ((sum+=a)>budget) return false;
            }
            // Greedy disjoint residual pairs give a further safe prune.
            Mask used=0;
            int extra=0;
            for (Mask s=rem;s;s&=s-1) {
                int i=countr_zero(s);
                if (bit(i)&used) continue;
                int gain=0, partner=i;
                for (Mask t=(s&(s-1)) & ~used;t;t&=t-1) {
                    int j=countr_zero(t), a=cost[i][j]-floor[i]-floor[j];
                    if (a>gain) gain=a,partner=j;
                }
                used |= bit(partner);
                if (sum+(extra+=gain)>budget) return false;
            }
            for (int k=last;k<=min(n/2,budget/count);++k)
                for (Mask s=rem;s;s&=s-1) {
                    int i=countr_zero(s);
                    if (k<floor[i] || ((k^floor[i])&1) || sum+k-floor[i]>budget) continue;
                    if (k*count+popcount(rem & (bit(i)-1))>budget) continue;
                    uint64_t m=(uint64_t(1)<<k)-1;
                    do {
                        charge();
                        y[i]=b.x[i]^Mask(m);
                        Mask t=low(n)^rem;
                        while (t && dot(y[i],y[countr_zero(t)],n)==0) t&=t-1;
                        if (!t && visit(rem^bit(i),budget-k,k,i)) return true;
                        if (!k) break;
                        uint64_t z=m&-m, nxt=m+z;
                        m=nxt+(((m^nxt)>>2)/z);
                    } while (m<(uint64_t(1)<<n));
                }
            return false;
        }
        void solve() {
            // Each failed decision excludes the entire current radius.
            try {
                while (b.lo<b.hi) {
                    for (parity=0;parity<2;++parity)
                        if (visit(low(n),b.lo,0,-1)) {
                            assert(b.lo==b.hi);
                            return;
                        }
                    ++b.lo;
                    b.advance();
                }
            } catch (Stop &) {}
        }
    };
    void prove(long long cap) {
        initial();
        if (lo<hi) Solver(*this,cap).solve();
    }
};
