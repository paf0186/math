// Read the single-entry stalls from census. Check distances and neighborhoods.
#include "distance.hpp"
#include "repair.hpp"
#include <fstream>
#include <map>
int main() {
    int n,e;
    string s;
    Random rng(1);
    map<int,Mat> rep;
    while (cin>>n>>e>>s) {
        Mat x=decode(n,s);
        assert(e && energy(x)==e && !single(x).change);
        bool match=matching(x) && matching(transpose(x));
        if (n==16 && !match) return 3;
        bool noRect=match || !unrestricted(x).change;
        Bounds b(x);
        if (!rep.count(n)) {
            ifstream in("data/had"+to_string(n)+".txt");
            rep[n].resize(n);
            for (auto &a:rep[n]) in>>hex>>a;
            assert(in && !energy(rep[n]));
        }
        b.improve({rep[n]},rng,2);
        b.prove(100000000);
        cout<<n<<","<<e<<","<<b.lo<<","<<b.hi<<","<<match<<","<<noRect
            <<","<<s<<","<<encode(b.witness)<<"\n";
    }
}
