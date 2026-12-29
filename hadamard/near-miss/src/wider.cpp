// Extend the rectangle path when the short neighborhood stalls.
#include "wide.hpp"
int main() {
    int id,n,steps;
    string word;
    while (cin>>id>>n>>steps>>word) {
        Mat y=decode(n,word);
        while (energy(y) && n>12) {
            Move m=wide(y);
            if (!m.change) break;
            m.apply(y);
            Path p(y,Rectangle);
            assert(!p.capped);
            steps+=1+p.steps;
            y=p.y;
        }
        cout<<id<<" "<<energy(y)<<" "<<steps<<" "<<encode(y)<<endl;
    }
}
