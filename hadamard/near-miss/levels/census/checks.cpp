// Check the transpose classes and compute the mass at distances zero to three.
#define LEVELS_ORBIT_CHECK
#include "enumerate.cpp"
#include <memory>

// At each edit recompute just the incident dot products.
void subsets(Mat &x, int last, int d, int e, int limit, map<pair<int,int>,long long> &counts) {
    int n=x.size();
    if (e<=limit) ++counts[{d,e}];
    if (d==3) return;
    for (int a=last+1;a<n*n;++a) {
        int i=a/n, c=a%n;
        int change=0;
        for (int j=0;j<n;++j) if (i!=j)
            change+=8*(1-dot(x[i],x[j],n)*sign(x[i]^x[j],c));
        x[i]^=mask_bit(c);
        subsets(x,a,d+1,e+change,limit,counts);
        x[i]^=mask_bit(c);
    }
}

int main() {
    int n,p,e;
    string line;
    unique_ptr<Search> s;
    while (cin>>n>>p>>e>>line) {
        if (!s || s->n!=n) {
            nauty_check(WORDSIZE,SETWORDSNEEDED(4*n),4*n,NAUTYVERSIONID);
            s=make_unique<Search>(n,0,32*(n-4));
        }
        Mat x=decode(n,line);
        s->x=x;
        long long group, transposed;
        Mat key=s->canonical(&group);
        s->x=transpose(x);
        Mat dual=s->canonical(&transposed);
        assert(transposed==group);
        s->x=key;
        assert(s->canonical()==key);
        cout<<n<<" "<<line<<" "<<group<<" "<<encode(key)<<" "<<encode(dual)<<"\n";
        if (e==0) {
            map<pair<int,int>,long long> counts;
            subsets(x,-1,0,0,32*(n-4),counts);
            for (auto [k,v]:counts)
                cerr<<n<<" "<<k.first<<" "<<k.second<<" "<<group<<" "<<v<<"\n";
        }
    }
    assert(cin.eof());
}
