// Exhaustive search, using GCC or Clang on a 64-bit platform.
// g++ -O3 -march=native -std=c++17 arrays.cpp -o arrays
// ./arrays 21 79 105       (or split that interval into independent runs)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using Mask = unsigned __int128;
using U = unsigned long long;
int N,L;
Mask required;
U visits,solutions;

inline Mask bit(int i) { return Mask(1)<<i; }
inline int count(Mask m) { return __builtin_popcountll(U(m))+__builtin_popcountll(U(m>>64)); }
inline int top(Mask m) { // only called with nonzero input
    return (m>>64) ? 127-__builtin_clzll(U(m>>64)) : 63-__builtin_clzll(U(m));
}

// Bits in x and rev mark the chosen positions, from opposite ends.
// Bits in once and twice mean "at least" one and two unordered pairs.
struct State {
    Mask x,rev,once,twice;
    State insert(int i) const {
        Mask right = x>>i, left = rev>>(L-i);
        Mask add = right|left;
        return {x|bit(i),rev|bit(L-i),once|add,twice|(once&add)|(left&right)};
    }
};

void finish(Mask x) {
    // Independent direct definition at each surviving leaf.
    for (int d=1;d<L;++d) if (count(x&(x>>d))<2) return;
    for (int i=1;i<L;++i) if(x&bit(i)) {
        Mask y=x^bit(i);
        for (int d=1;d<=L;++d) if(!(y&(y>>d))) return;
    }
    ++solutions;
    std::printf("N=%d L=%d witness",N,L);
    for(int i=0;i<=L;i++) if(x&bit(i)) std::printf(" %d",i);
    std::puts("");
    std::fflush(stdout);
}

void search(State s,int start,int remaining) {
    ++visits;
    Mask unmet=required&~s.twice;
    if(!remaining) {
        if(!unmet) finish(s.x);
        return;
    }
    // Every future pair supplies at most one unit of missing multiplicity.
    if(count(unmet)+count(required&~s.once)>remaining*(2*N-remaining-1)/2) return;
    int last=L/2;
    if(unmet) last=std::min(last,L-top(unmet));
    // i is the first occupied layer among the undecided pairs {i,L-i}.
    // Once that layer is decided no later sensor can realize distance L-i.
    for(int i=start;i<=last;++i) {
        int j=L-i;
        if(j-i+1<remaining) break;
        State left=s.insert(i);
        if(i==j) {
            if(remaining==1 && !(required&~left.twice)) finish(left.x);
            return;
        }
        if(remaining>=2) {
            State both=left.insert(j);
            if(both.twice&bit(j)) search(both,i+1,remaining-2);
        }
        if(left.twice&bit(j)) search(left,i+1,remaining-1);
        // Until symmetry breaks, both single-side choices are reflections.
        if(s.x!=s.rev) {
            State right=s.insert(j);
            if(right.twice&bit(j)) search(right,i+1,remaining-1);
        }
    }
}

int main(int argc,char** argv) {
    if(argc!=4) return 2;
    N=std::atoi(argv[1]);
    int first=std::atoi(argv[2]),last=std::atoi(argv[3]);
    if(N<3 || first<N-1 || last>126 || first>last) return 2;
    for(L=first;L<=last;L++) {
        required=bit(L)-2; // distances 1 through L-1
        visits=solutions=0;
        Mask ends=1|bit(L);
        search({ends,ends,bit(L),0},1,N-2);
        std::printf("N=%d L=%d classes=%llu visited=%llu\n",N,L,solutions,visits);
        std::fflush(stdout);
    }
}
