// C++17. Check N by N signed bytes (+1,-1) or N text lines of signs (+,-).
// c++ -std=c++17 -O3 -march=native verify_hadamard.cpp -o verify_hadamard
// ./verify_hadamard 7924 H7924.txt
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
int main(int argc,char** argv) {
    if (argc!=3) {
        std::cerr << "Usage: verify_hadamard <order> <file>\n";
        return 2;
    }
    const std::size_t n=std::stoul(argv[1]);
    if (!n || (n&1)) return 2;
    std::ifstream input(argv[2],std::ios::binary);
    if(!input){std::cerr<<"Cannot open input.\n";return 2;}
    const std::size_t stride=(n+63)/64;
    std::vector<std::uint64_t> bits(n*stride,0);
    bool text = (input.peek() == '+' || input.peek() == '-');
    for(std::size_t i=0;i<n;i++){
      for(std::size_t j=0;j<n;j++){
        int b=input.get();
        if(b==(text ? '-' : 255)) bits[i*stride+j/64]|=std::uint64_t(1)<<(j%64);
        else if(b!=(text ? '+' : 1)) {
            std::cerr<<"Unexpected byte at row "<<i<<", column "<<j<<".\n";
            return 1;
        }
      }
      if(text){
          if (input.peek()=='\r') input.get();
          if (input.get()!='\n') {
              std::cerr << "Missing line break at row " << i << ".\n";
              return 1;
          }
      }
    }
    if(input.get()!=std::char_traits<char>::eof()||input.bad()){
        std::cerr<<"Wrong file length or input error.\n"; return 1;
    }
    std::uint64_t pairs=0;
    for(std::size_t i=0;i<n;i++) for(std::size_t j=0;j<i;j++){
        std::size_t dist=0;
        for(std::size_t k=0;k<stride;k++)
            dist+=__builtin_popcountll(bits[i*stride+k]^bits[j*stride+k]);
        if(2*dist!=n){
            std::cerr<<"Rows "<<i<<" and "<<j<<" have distance "<<dist<<".\n";
            return 1;
        }
        pairs++;
    }
    std::cout<<n<<" by "<<n<<", all "<<n*n<<" entries are signs.\n"
             <<"All "<<pairs<<" unordered row pairs have distance "<<n/2<<".\n";
}
