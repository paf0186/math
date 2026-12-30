// Exact distance search from the near-miss study, on orbit representatives.
#include "../../src/distance.hpp"
#include "../../src/repair.hpp"
#include <map>

int minority(const Mat &x) {
    int a=0;
    for (Mask r:x) a+=popcount(r)&1;
    return min(a,int(x.size())-a);
}

// For a nonzero defect, test a nonsingular principal two by two minor
// and the vanishing of its Schur complement.
bool rankTwo(const Mat &x) {
    int n=x.size();
    auto g=[&](int i,int j) { return i==j ? 0 : dot(x[i],x[j],n); };
    for (int a=0;a<n;++a) for (int b=0;b<a;++b) if (g(a,b)) {
        for (int i=0;i<n;++i) for (int j=0;j<n;++j)
            if (g(a,b)*g(i,j)!=g(a,i)*g(b,j)+g(b,i)*g(a,j)) return false;
        return true;
    }
    return false;
}

struct Input { int n,p,e; string word; };

int main(int argc,char **argv) {
    if (argc!=2) return 2;
    long long limit=stoll(argv[1]);
    vector<Input> rows;
    map<int,vector<Mat>> bases;
    Input r;
    while (cin>>r.n>>r.p>>r.e>>r.word) {
        rows.push_back(r);
        if (!r.e) bases[r.n].push_back(decode(r.n,r.word));
    }
    assert(cin.eof());
    cout<<"n,E,row_minority,col_minority,rank_two,single_stall,lo,hi,X,H\n";
    for (auto &[n,p,e,word]:rows) {
        Mat x=decode(n,word), t=transpose(x);
        assert(energy(x)==e && energy(t)==e && minority(x)==p);
        int q=minority(t);
        assert(!bases[n].empty());
        Random rng(42);
        Bounds b(x);
        Path path(x,Single);
        if (!path.e) b.offer(path.y);
        b.improve(bases[n],rng,4);
        b.prove(limit);
        assert(energy(b.witness)==0 && dist(x,b.witness)==b.hi);
        bool rank=rankTwo(x);
        assert(rank==rankTwo(t));
        cout<<n<<","<<e<<","<<p<<","<<q<<","<<rank<<","<<(!path.steps && e>0)
            <<","<<b.lo<<","<<b.hi<<","<<word<<","<<encode(b.witness)<<"\n";
    }
}
