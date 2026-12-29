// All commuting order-q pairs for the requested (q,k), before choosing P.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;

using Mask = unsigned;
int q,k;
int weight(Mask x) { return __builtin_popcount(x); }
Mask rotate_bits(Mask x, int t) {
    return ((x>>t)|(x<<(q-t))) & ((1U<<q)-1);
}
bool even_shifts(Mask x) {
    for (int t=1;t<=q/2;t++)
        if (weight(x & rotate_bits(x,t))%2) return false;
    return true;
}
struct Word {
    Mask support, neg;
    string str() const {
        string s;
        for (int i=0;i<q;i++) s+=!(support>>i&1)?'.':(neg>>i&1)?'-':'+';
        return s;
    }
};
int dot(Word x,Word y,int t) {
    auto common=x.support & rotate_bits(y.support,t);
    return weight(common)-2*weight(common & (x.neg ^ rotate_bits(y.neg,t)));
}
bool valid(Word x,Word y) {
    for (int t=1;t<=q/2;t++)
        if (dot(x,x,t)+dot(y,y,t) || dot(x,y,t)!=dot(y,x,t)) return false;
    return true;
}
vector<Word> signs(Mask support,int sum) {
    vector<Word> w;
    for (Mask neg=support;;neg=(neg-1)&support) {
        if (weight(support)-2*weight(neg)==sum) w.push_back({support,neg});
        if (!neg) break;
    }
    return w;
}
int main(int argc,char **argv) {
    assert(argc==3);
    q=stoi(argv[1]); k=stoi(argv[2]);
    assert(3<=q && q<=19 && q%2 && k%2==0 && k>0 && k<2*q);
    vector<pair<int,int>> sums;
    for (int i=0;i<=q;i++) for (int j=0;j<=q;j++)
        if (i*i+j*j==k) sums.emplace_back(i,j);
    vector<Mask> possible;
    for (Mask e=0;e<1U<<q;e++)
        if (weight(e)%2==0 && even_shifts(e)) possible.push_back(e);
    uint64_t tested=0, found=0, masks=0;
    map<pair<Mask,Mask>,pair<string,string>> examples;
    for (Mask e:possible) {
        for (Mask a=0;a<1U<<q;a++) {
            Mask b=a^e;
            if (weight(a)+weight(b)!=k) continue;
            if (!e && !even_shifts(a)) continue;
            bool least=true;
            for (int t=1;t<q;t++)
                if (make_pair(rotate_bits(a,t),rotate_bits(b,t))<make_pair(a,b)) {
                    least=false; break;
                }
            if (!least) continue;
            masks++;
            for (auto [i,j]:sums) {
                if (i>weight(a) || j>weight(b) || (weight(a)-i)%2 || (weight(b)-j)%2)
                    continue;
                auto X=signs(a,i), Y=signs(b,j);
                for (auto x:X) for (auto y:Y) {
                    tested++;
                    if (valid(x,y)) {
                        found++;
                        examples.emplace(make_pair(a,b),make_pair(x.str(),y.str()));
                    }
                }
            }
        }
    }
    cout<<q<<" "<<k<<" "<<possible.size()<<" "<<masks<<" "<<tested<<" "<<found<<" "<<examples.size()<<"\n";
    for (const auto &it:examples) cout<<it.second.first<<" "<<it.second.second<<"\n";
}
