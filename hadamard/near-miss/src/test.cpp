// Independent labelled-space checks. No classification file is used here.
#include "distance.hpp"
#include "wide.hpp"

static vector<Mat> systems;

// Eliminate row signs by fixing the high bit, and permutations by sorting.
// Enumerate every orthogonal set of n such rows.
static void extend(Mat &rows,int n,Mask start) {
    if (int(rows.size())==n) {
        systems.push_back(rows);
        return;
    }
    for (Mask w=start;w<bit(n-1);++w) {
        bool ok=true;
        for (Mask v:rows) if (dot(w,v,n)) { ok=false; break; }
        if (ok) {
            rows.push_back(w);
            extend(rows,n,w+1);
            rows.pop_back();
        }
    }
}

// Subset DP for the best signed row assignment.
static int assignment(const Mat &x,const Mat &h) {
    int n=x.size(), dp[256]={};
    for (Mask s=1;s<bit(n);++s) {
        int i=popcount(s)-1;
        dp[s]=1000;
        for (Mask t=s;t;t&=t-1) {
            int j=countr_zero(t);
            int a=popcount(x[i]^h[j]);
            dp[s]=min(dp[s],dp[s^bit(j)]+min(a,n-a));
        }
    }
    return dp[low(n)];
}

static void moves(const Mat &x) {
    int n=x.size(), e=energy(x);
    int best=0,unit=0,swaps=0,shorts=0;
    for (Mask r=1;r<low(n);++r) for (Mask c=1;c<low(n);++c) {
        Mat y=x;
        flip(y,r,c);
        int z=energy(y)-e, a=popcount(r), b=popcount(c);
        best=min(best,z);
        if (a*b==1) unit=min(unit,z);
        if (a*b==2) {
            int count=0;
            for (int i=0;i<n;++i) if (r&bit(i)) count+=popcount(x[i]&c);
            if (count==1) swaps=min(swaps,z);
        }
        if (a*b==2 || a*b==3 || (a==2 && b==2)) shorts=min(shorts,z);
    }
    bool cap=false;
    assert(unit==single(x).change);
    assert(swaps==small(x,true).change);
    assert(shorts==small(x,false).change);
    assert((best<0)==(unrestricted(x).change<0));
    auto m2=wide(x);
    assert((best<0)==(m2.change<0));
    if (m2.change) { Mat y=x; m2.apply(y); }
    if (e) {
        auto m=direct(x,cap);
        assert(!cap && (best==-e)==(m.change<0));
        if (m.change) {
            Mat y=x;
            m.apply(y);
            assert(energy(y)==0);
        }
    }
}

int main() {
    Random rng(261204862);
    for (int n:{4,8}) {
        Mat rows;
        systems.clear();
        extend(rows,n,0);
        assert(systems.size()==(n==4?2U:480U));
        for (int t=0;t<128;++t) {
            Mat x(n);
            for (auto &r:x) r=rng.draw(bit(n));
            if (t<16) {
                x=systems[rng.draw(systems.size())];
                flip(x,rng.draw(low(n)-1)+1,rng.draw(low(n)-1)+1);
            }
            if (t<32) moves(x);
            int d=n*n;
            for (const auto &h:systems) {
                int a=assignment(x,h);
                assert(a==dist(x,match(x,h)));
                d=min(d,a);
            }
            Bounds b(x);
            b.offer(systems.front());
            b.prove(100000000);
            assert(b.lo==d && b.hi==d && energy(b.witness)==0 && dist(x,b.witness)==d);
        }
        cout<<"Passed order "<<n<<" using "<<systems.size()<<" orthogonal row sets\n";
    }
}
