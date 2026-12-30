#include "distance.hpp"
#include "repair.hpp"
#include <fstream>
#include <map>

static vector<Mat> library(int n) {
    ifstream file("data/had"+to_string(n)+".txt");
    vector<Mat> out;
    string line;
    while (getline(file,line)) {
        istringstream in(line);
        Mat h(n);
        for (auto &r:h) in>>hex>>r;
        assert(in && energy(h)==0);
        out.push_back(h);
    }
    assert(!out.empty());
    return out;
}
int main(int argc,char **argv) {
    if (argc!=2) return 2;
    int order=stoi(argv[1]);
    auto reps=library(order);
    string line;
    getline(cin,line);
    cout<<"id,n,group,trial,class,x,target,initial_e,initial_steps,e,lo,hi,energy_lo,graph_lo,probes,witness,matching";
    for (string s:{"single","exchange","small","rect"})
        cout<<","<<s<<"_e,"<<s<<"_steps,"<<s<<"_y";
    cout<<",capped\n";
    while (getline(cin,line)) {
        replace(line.begin(),line.end(),',',' ');
        string group,s,target;
        int id,n,trial,cls;
        istringstream in(line);
        in>>id>>n>>group>>trial>>cls>>s>>target;
        assert(in);
        if (n!=order) continue;
        Mat original=decode(n,s);
        Path initial(original,Single);
        Mat x=group=="start"?initial.y:original;
        if (group=="start") group="local";
        Random rng(2100000+id);
        Path single_path(x,Single), exchanges(x,Exchange), bounded(x,Small), rect(x,Rectangle);
        Bounds b(x);
        if (target!=".") b.offer(decode(n,target));
        for (auto p:{&single_path,&exchanges,&bounded,&rect}) if (!p->e) b.offer(p->y);
        b.improve(reps,rng,24);
        b.prove(n<=12 ? 1000000000LL : (n==16 ? 3000000 : 200000));
        cout<<id<<","<<n<<","<<group<<","<<trial<<","<<cls<<","<<encode(x)<<","<<target
            <<","<<energy(original)<<","<<(group=="local"?initial.steps:0)<<","<<b.e
            <<","<<b.lo<<","<<b.hi<<","<<b.energyLo<<","<<b.graphLo<<","<<b.probes
            <<","<<encode(b.witness)<<","<<(b.e && matching(x) && matching(transpose(x)));
        for (auto p:{&single_path,&exchanges,&bounded,&rect})
            cout<<","<<p->e<<","<<p->steps<<","<<encode(p->y);
        cout<<","<<rect.capped<<"\n";
    }
}
