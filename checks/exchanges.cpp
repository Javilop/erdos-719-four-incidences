// Supplementary tests of local implications. No external headers.
// Sets use one bit per point. Failure prints the masks of a witness.
#include <algorithm>
#include <bit>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <initializer_list>
#include <vector>
#include <utility>
using S = unsigned;
using Count = std::uint64_t;
using List = std::vector<S>;
using Pair = std::pair<S,S>;
constexpr S point(int i) {return 1u << i;}
int size(S a) {return std::popcount(a);}
bool meets(S a, S b) {return size(a & b) >= 3;}
bool hits(S a,const List& b) {
    for(S x : b) if(meets(a,x)) return true;
    return false;
}
List atoms(S a) {
    List r;
    for(;a;a &= a-1) r.push_back(a & -a);
    return r;
}
void require(bool ok, const char* message, std::initializer_list<S> witness={}) {
    if(ok) return;
    std::cerr << "rejected: " << message;
    for(S x : witness) std::cerr << " " << std::hex << x;
    std::cerr << "\n";
    std::exit(1);
}
constexpr S A=3, U=15, D=7, I=112, V=51, tip=64, L=112;
constexpr S lateralException=point(10)|point(7)|point(8)|point(9);
constexpr S R=A|point(10);

// In the ordinary test the root U=0123 has central pair 01, index 2,
// complement 3. Other rows have indices 4,5,6 and complements 7,8,9.
// In the auxiliary test V=0145, extra point 6.
struct Source {
    bool anchor, lateral;
    List rows, privateSets, connectors;
    std::vector<Pair> switches;
    explicit Source(int kind):anchor(kind==-2),lateral(kind==-1),rows{U} {
        if(anchor) {
            rows.push_back(V);
            for(S w:atoms(V)) privateSets.push_back((V^w)|tip);
            for(S j:atoms(V^A)) {
                S c=D|j;
                connectors.push_back(c);
                for(S p:privateSets) if(!meets(c,p)) switches.emplace_back(c,p);
            }
        } else {
            for(int j=0;j<3;j++) {
                S i=point(j+4), comp=point(j+7), next=point((j+1)%3+4);
                rows.push_back(A|i|comp);
                S p=lateral ? R|comp : point((kind>>j)&1)|i|comp|next;
                privateSets.push_back(p);
                connectors.push_back(D|i);
                connectors.push_back(A|i|next);
                switches.emplace_back(D|i,p);
            }
        }
        for(auto [c,p]:switches) require(!meets(c,p),"source",{c,p});
    }
    bool blocked(S z,S y,S h) const {
        for(auto [c,p]:switches) {
            if(!meets(c,z)&&!meets(c,y)&&!meets(c,h)&&
               !meets(p,z)&&!meets(p,y)&&!meets(p,h)) return false;
        }
        return true;
    }
    bool external(S w) const {
        return !hits(w,rows) && !hits(w,privateSets) && !hits(w,connectors);
    }
    bool separate(S c) const {
        // c is a live connector in a different component, with no row
        // contact in the source except possibly U.
        for(S m:rows) if(m!=U && meets(m,c)) return false;
        return !hits(c,connectors);
    }
};

struct Totals {
    Count joins=0, one=0, hit=0, two=0, stuck=0;
    void print(const char* label) const {
        std::cout << label << " "<< joins <<" "<< one <<" "<< hit
                  <<" "<< two <<" "<< stuck <<"\n";
    }
};
// One bridge, or one bridge plus a second switch. Relative to the
// source there are at most five further names: s,r,i,j,x.
// Use first-appearance order only on these new names.
void check(int kind,Totals& cnt) {
    Source src(kind);
    S start=point(src.anchor?7:(src.lateral?11:10));
    for(S b:atoms(D)) for(S s=point(4);s<=start;s<<=1) {
        S z=(U^b)|s;
        if(!src.separate(z)) continue;
        S next=std::max(start,s<<1);
        for(S a:atoms(U^b)) for(S r=point(4);r<=next;r<<=1) {
            if(s==r) continue;
            S w=(z^a)|r;
            if(!src.external(w)) continue;
            cnt.joins++;
            S nx=std::max(next,r<<1);
            // Section 9, or the one-neighbour exchange in Section 13.
            for(S q:atoms(w)) for(S x=1;x<=nx;x<<=1) {
                if(w&x) continue;
                S h=(w^q)|x;
                if(meets(z,h)||hits(h,src.rows)) continue;
                cnt.one++;
                if(!src.blocked(z,0,h)) continue;
                cnt.hit++;
                require(src.lateral && ((z&R)==R || (h&R)==R),
                        "one-end implication",{S(kind),z,w,h});
            }
            if(src.lateral && (z&R)==R) continue;
            // Sections 10--14. Try all compatible second switches,
            // even those that do not extend to an entire second component.
            for(S d:atoms(w^r)) for(S i=1;i<=nx;i<<=1) {
                if(i&w) continue;
                S y=(w^d)|i;
                if(!src.separate(y)||meets(y,U)||meets(y,z)) continue;
                S ni=std::max(nx,i<<1);
                for(S e:atoms(w^d)) for(S j=1;j<=ni;j<<=1) {
                    if((w|i)&j) continue;
                    S n=(y^e)|j;
                    if(!src.external(n)||meets(n,z)) continue;
                    S nj=std::max(ni,j<<1);
                    for(S f:atoms(n)) for(S x=1;x<=nj;x<<=1) {
                        if(x&n) continue;
                        S h=(n^f)|x;
                        if(meets(h,w)||meets(h,z)||meets(h,y)||hits(h,src.rows))
                            continue;
                        if(src.lateral&&((y&R)==R||(h&R)==R)) continue;
                        cnt.two++;
                        if(!src.blocked(z,y,h)) continue;
                        cnt.stuck++;
                        if(src.anchor) {
                            require(size(w&L)==1&&size(n&L)>=2&&(h&tip)&&
                                    (hits(z,src.privateSets)||(n&tip)),
                                    "anchor bound",{z,w,y,n,h});
                        } else {
                            require(src.lateral ? (n==lateralException && size(w&R)==1) : size(n&I)>=2,
                                    "ordinary bound",{S(kind),z,w,y,n,h});
                        }
                    }
                }
            }
        }
    }
}
// Classification at three or four S positions, with all possible
// private replacements (including tips outside all four rows).
void shapes(int count) {
    List rows;
    for(int i=0;i<4;i++) rows.push_back(A|point(2+i)|point(6+i));
    std::array<List,4> options;
    for(int i=0;i<count;i++) {
        for(S a:atoms(A|point(i+2))) for(S x=1;x<point(14);x<<=1) {
            if(rows[i]&x) continue;
            S p=(rows[i]^a)|x;
            bool ok=true;
            for(int j=0;j<4;j++) if(i!=j&&meets(rows[j],p)) ok=false;
            if(ok) options[i].push_back(p);
        }
    }
    Count lateral=0,cyclic=0;
    std::array<S,4> ps{};
    auto search=[&](auto&& self,int i)->void {
        if(i==count) {
            S shared=ps[0]&~rows[0],image=0;
            bool book=true,cycle=count==3;
            for(int j=0;j<count;j++) {
                S added=ps[j]&~rows[j];
                if((ps[j]&A)!=A || added!=shared) book=false;
                if((ps[j]&A)==A || (image&added)) cycle=false;
                image|=added;
            }
            cycle=cycle && image==(point(2)|point(3)|point(4));
            require(book||cycle,"shape",{ps[0],ps[1],ps[2],ps[3]});
            lateral+=book;cyclic+=cycle;
            return;
        }
        for(S p:options[i]) {
            bool ok=true;
            for(int j=0;j<i;j++) {
                S c=A|point(2+i)|point(2+j);
                if(!meets(c,p)&&!meets(c,ps[j])&&!meets(p,ps[j])) ok=false;
            }
            if(ok) {ps[i]=p;self(self,i+1);}
        }
    };
    search(search,0);
    std::cout<<"marked "<<count<<" "<<lateral<<" "<<cyclic<<"\n";
}
int main() {
    shapes(3);shapes(4);
    Totals lat,cyc,anc;
    check(-1,lat);
    for(int i=0;i<8;i++) check(i,cyc);
    check(-2,anc);
    lat.print("lateral");
    cyc.print("cycle");
    anc.print("anchor");
}
