// Continue hard cases with a higher per-instance budget. No random restarts.
#include "distance.hpp"
int main(int argc,char **argv) {
    if (argc!=2) return 2;
    long long cap=stoll(argv[1]);
    int n,id,lo,hi;
    string x,y;
    while (cin>>id>>n>>lo>>hi>>x>>y) {
        Bounds b(decode(n,x));
        b.offer(decode(n,y));
        b.prove(cap);
        assert(b.lo>=lo && b.hi<=hi);
        cout<<id<<" "<<b.lo<<" "<<b.hi<<" "<<b.probes<<" "<<encode(b.witness)<<endl;
    }
}
