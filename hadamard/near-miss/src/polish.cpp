// Lower the upper bounds for a few structured examples by signed assignment
// after random column mutations. The returned matrix is always verified.
#include "distance.hpp"
#include <fstream>

static void mutate(Mat &h,Random &rng) {
    int n=h.size(),i=rng.draw(n),j=rng.draw(n);
    if (i==j || rng.draw(3)==0)
        for (auto &r:h) r^=bit(i);
    else
        for (auto &r:h)
            if (sign(r,i)!=sign(r,j)) r^=bit(i)|bit(j);
}

int main(int argc,char **argv) {
    if (argc!=2) return 2;
    int repetitions=stoi(argv[1]);
    string input,initial;
    int n,id;
    while (cin>>id>>n>>input>>initial) {
        Random rng(1000000+id);
        Mat x=decode(n,input),y=decode(n,initial);
        Bounds b(x);
        b.offer(y);
        vector<Mat> library;
        ifstream f("data/had"+to_string(n)+".txt");
        string line;
        while (getline(f,line)) {
            istringstream in(line);
            Mat h(n);
            for (auto &r:h) in>>hex>>r;
            assert(in && !energy(h));
            library.push_back(h);
        }
        for (int trial=0;trial<repetitions;++trial) {
            Mat h=trial%3?library[rng.draw(library.size())]:b.witness;
            for (int k=0;k<(trial%3?n*3:trial%11);++k) mutate(h,rng);
            h=match(x,h);
            int best=dist(x,h);
            for (int i=0;i<2000;++i) {
                Mat cand=h;
                mutate(cand,rng);
                cand=match(x,cand);
                int d=dist(x,cand);
                // Stepwise cooling with exact integer acceptance probabilities.
                int r=(d-best)/2;
                int shift=min(30,max(0,r*(1+i/500)));
                if (!shift || !(rng.engine() & low(shift))) {
                    h=cand;
                    best=d;
                    if (d<b.hi) b.offer(h);
                }
            }
        }
        cout<<id<<" "<<b.hi<<" "<<encode(b.witness)<<endl;
    }
}
