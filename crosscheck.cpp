// Second exhaustive check. C++17. No libraries shared with the first check.
// Matrices are encoded by ROWS. The distinguished coordinate comes first.
#include <array>
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <stdexcept>
#include <set>
#include <vector>
using namespace std;
using List = vector<int>;
using Bits = unsigned;
using RowSet = uint16_t;
static RowSet allowed[16][65536];
static List eligible[16];
static array<vector<List>,5> spaces;
static int span_size[65536]; // used only for the subspaces in four coordinates
static long long number[9], tested[9][4], fits[9][4], zeroOnly[9][4];
static void demand(bool p){ if(!p) throw runtime_error("failed consistency check"); }

// Independently form M, row-reduce to compute its rank, and multiply rows
// to test M^4=0. Rank three implies that the nilpotency index is at most four.
static bool admissible(int a,int P,int r){
    int M[5]={2*r}, piv[5]={};
    for(int i=0;i<4;i++) M[i+1]=2*((P>>(4*i))&15)+((a>>i)&1);
    int rank=0;
    for(int x:M){
        for(int j=4;j>=0;j--) if(x&(1<<j)){
            if(!piv[j]){piv[j]=x; rank++; break;}
            x^=piv[j];
        }
    }
    if(rank!=3) return false;
    for(int x:M){
        for(int t=0;t<3 && x;t++){
            int v=0;
            for(int j=0;j<5;j++)if(x&(1<<j))v^=M[j];
            x=v;
        }
        if(x) return false;
    }
    return true;
}

static void make_tables(){
    set<List> level={{0}};
    for(int k=0;k<=4;k++){
        set<List> next;
        for(const auto& I:level){
            spaces[k].push_back(I);
            int m=0;
            for(int v:I)m|=1<<v;
            span_size[m]=k+1;
            for(int b=1;b<16;b++)if(!(m&(1<<b))){
                List J=I;
                for(int v:I)J.push_back(b^v);
                sort(J.begin(),J.end());
                next.insert(J);
            }
        }
        level=next;
    }
    long long n=0;
    for(int a=0;a<16;a++)for(int P=0;P<65536;P++){
        for(int r=0;r<16;r++)if(admissible(a,P,r)){
            allowed[a][P]|=RowSet(1<<r);
            n++;
        }
        if(allowed[a][P])eligible[a].push_back(P);
    }
    cout<<"Admissible matrices in block coordinates: "<<n<<endl;
    demand(eligible[0].size()==3990);
}

struct Block {
    int a,P;
    RowSet origin;
};
using Options=vector<Block>;
static bool possible(int a,int P,const List& R,int r){
    for(int s:R)if(!(allowed[a][P] & (1<<(r^s))))return false;
    return true;
}
// At depth i the value of f is fixed on the span of the first i basis
// matrices. Options keep all translations still consistent with those values.
// All 16 row values are allowed as increments, with no reduction modulo R.
static bool extend(const List& D,const List& R,const List& U,
                   const Options& choices,List& f){
    if(f.size()==D.size())return true;
    const int h=int(f.size());
    for(int r=0;r<16;r++){
        Options next;
        int cols=0;
        for(const Block& o:choices){
            RowSet good=0;
            for(int s=0;s<16;s++)if(o.origin & (1<<s)){
                int j=0;
                while(j<h&&possible(o.a,o.P^D[h+j],R,s^r^f[j]))j++;
                if(j==h)good|=RowSet(1<<s);
            }
            if(good){next.push_back({o.a,o.P,good});cols|=1<<o.a;}
        }
        bool complete=true;
        for(int a:U)if(!(cols&(1<<a)))complete=false;
        if(complete){
            for(int j=0;j<h;j++)f.push_back(f[j]^r);
            if(extend(D,R,U,next,f))return true;
            f.resize(h);
        }
    }
    return false;
}
static RowSet cosets(int a,int P,const List& R){
    RowSet m=0;
    for(int r=0;r<16;r++)if(possible(a,P,R,r))m|=RowSet(1<<r);
    return m;
}
static void inspect(int A, const List& D,int d){
    // A nonzero first-column label can occur only with a whole translate
    // of D. Use the least integer in each such translate.
    vector<pair<int,int>> translates;
    for(int a=1;a<16;a++)for(int P:eligible[a]){
        bool good=true;
        for(int B:D)if((P^B)<P||allowed[a][P^B]==0){good=false;break;}
        if(good)translates.emplace_back(a,P);
    }
    for(int t=0;t<=4;t++){
        int u=8-t-d;
        if(u<0||u>3)continue;
        for(const List& R:spaces[t]){
            bool ok=true;
            for(int B:D)if(!cosets(0,A^B,R)){ok=false;break;}
            if(!ok)continue;
            Options all={{0,A,cosets(0,A,R)}};
            int colset=1;
            for(auto [a,P]:translates){
                bool valid=true;
                for(int B:D)if(!cosets(a,P^B,R)){valid=false;break;}
                if(valid){
                    colset|=1<<a;
                    all.push_back({a,P,cosets(a,P,R)});
                }
            }
            for(const List& U:spaces[u]){
                bool valid=true;
                int mask=0;
                for(int a:U){mask|=1<<a; if(!(colset&(1<<a))) valid=false;}
                if(!valid)continue;
                demand(span_size[mask]==u+1);
                tested[d][u]++;
                List f={0};
                Options subset;
                for(auto o:all)if(mask&(1<<o.a))subset.push_back(o);
                if(extend(D,R,U,subset,f))fits[d][u]++;
                List g={0};
                if(extend(D,R,List{0},Options{all.front()},g))zeroOnly[d][u]++;
            }
        }
    }
}

// Alternative subspace enumeration. Extend the coordinate projection
// one pivot at a time, choosing the LOWEST nonzero bit as pivot.
// Each subsequent vector is zero at and before that pivot. No earlier
// vector can have a one in a later pivot column. This gives reduced form.
static void enumerate(int A,int d,const List& D,const List& generators){
    number[d]++;
    if(d>=4)inspect(A,D,d);
    if(d==8)return;
    for(int v:generators){
        int p=v&-v;
        List next;
        for(int w:generators)if((w&-w)>p && !(v & (w&-w))){
            bool keep=true;
            for(int b:D)if(!allowed[0][A^v^w^b]){keep=false;break;}
            if(keep)next.push_back(w);
        }
        List H=D;
        for(int b:D)H.push_back(v^b);
        enumerate(A,d+1,H,next);
    }
}

int main(){
    make_tables();
    // Different ordering of coordinates. For a chain i -> j use the
    // row-i column-j entry (one occurrence per successive pair).
    for(List chains:{List{2,0,3,1},List{1,3,0},List{2,3,-1,1,0}}){
        int A=0;
        for(size_t i=1;i<chains.size();i++)if(chains[i-1]>=0&&chains[i]>=0)
            A|=1<<(4*chains[i-1]+chains[i]);
        demand(allowed[0][A]!=0);
        List gens;
        for(int M:eligible[0])if(M!=A)gens.push_back(M^A);
        enumerate(A,0,List{0},gens);
        cout<<"Through anchor "<<A<<", cumulative projections:";
        for(auto v:number)cout<<" "<<v;
        cout<<endl;
    }
    long long left=0;
    for(int d=4;d<=8;d++)for(int u=0;u<=3;u++){
        cout<<"d="<<d<<" u="<<u<<" tuples="<<tested[d][u]
            <<" zero-only="<<zeroOnly[d][u]<<" full="<<fits[d][u]<<endl;
        left+=fits[d][u];
    }
    demand(left==0);
    cout<<"PASS: no common lift"<<endl;
}
