// Enumerate representatives with possible multiplicity. All costs here are E/8.
#include "repair.hpp"
#include <map>
using namespace std;

struct Candidate { Mask word; int cost; };
struct Search {
    int n, budget;
    Mat x;
    vector<vector<Candidate>> pool;
    long long visits[N+1]={};
    map<int,long long> leaves,stalls;
    map<array<int,3>,long long> lowLevels;
    explicit Search(int n,int b):n(n),budget(b),x(n),pool(n+1) {}
    void run() {
        for (Mask a=0;a<bit(n-1);++a) {
            int u=sq(n/2-popcount(a));
            if (u<=budget) pool[1].push_back({a,u});
        }
        visit(1,0,0,low(n-1));
        for (auto [e,c]:leaves)
            cerr<<n<<","<<8*e<<","<<c<<","<<stalls[e]<<"\n";
        for (auto [key,count]:lowLevels) {
            auto [e,d,l]=key;
            cerr<<"path,"<<n<<","<<8*e<<","<<d<<","<<l<<","<<count<<"\n";
        }
        cerr<<"visits";
        for (int i=1;i<=n;++i) cerr<<" "<<visits[i];
        cerr<<"\n";
    }
    // adj has bit j set if columns j and j+1 still have equal prefixes.
    void visit(int k,int spent,int star,Mask adj) {
        ++visits[k];
        if (k==n) {
            assert(energy(x)==8*spent);
            ++leaves[spent];
            if (spent && !single(x).change) {
                ++stalls[spent];
                cout<<n<<" "<<8*spent<<" "<<encode(x)<<"\n";
            } else if (spent<=2*n) {
                Path p(x,Single);
                // At these levels every non-stalled leaf has a nearby
                // witness. The n-entry separation certifies optimality.
                assert(p.e==0 && 2*dist(x,p.y)<=n);
                ++lowLevels[{spent,dist(x,p.y),p.steps}];
            }
            return;
        }
        int left=n-k;
        for (auto [a,u]:pool[k]) {
            if ((~a & (a>>1) & adj) || spent+left*u>budget) continue;
            int s=star+sq(n/2-popcount(a));
            if (n*s>2*budget) continue; // the anchor minimizes incident cost
            x[k]=a;
            if (left>1) {
                auto &next=pool[k+1];
                next.clear();
                for (auto [b,v]:pool[k]) {
                    if (v<u || (v==u && b<a)) continue;
                    int w=v+sq(n/2-popcount(a^b));
                    if (spent+(left-1)*u+w<=budget) next.push_back({b,w});
                }
                if (next.empty()) continue;
            }
            visit(k+1,spent+u,s,adj & ~(a^(a>>1)));
        }
    }
};
int main(int argc,char **argv) {
    if (argc!=3) return 2;
    int n=stoi(argv[1]), e=stoi(argv[2]);
    assert(n>=4 && n<=16 && n%4==0 && e%8==0);
    Search(n,e/8).run();
}
