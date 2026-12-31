// Binary endomorphisms in dimension five. Bit i of column j is entry (i,j).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <set>
using std::array;
using std::vector;
using std::cout;
using Mask=uint16_t;
static void check(bool b){if(!b)throw std::logic_error("check failed");}
static int dot(int x,int y){
    int z=x&y; return (0x6996>>z)&1;
}
static int mul4(int P,int v){
    int w=0;
    for(int i=0;i<4;i++) if((v>>i)&1) w^=(P>>(4*i))&15;
    return w;
}
static int tr(int P){return ((P^(P>>5)^(P>>10)^(P>>15))&1);}
static Mask good[16][65536];
static vector<int> zeroOK;
static vector<vector<int>> spaces[5];
static int pop(int m){int n=0;while(m){n++;m&=m-1;}return n;}
static vector<int> elements(int m){
    vector<int> s;
    for(int i=0;i<16;i++)if((m>>i)&1)s.push_back(i);
    return s;
}
static void initialize(){
    for(int s=1;s<65536;s+=2){
        int n=pop(s);
        if(n&(n-1))continue;
        auto l=elements(s);
        bool closed=true;
        for(int a:l)for(int b:l) if(!((s>>(a^b))&1))closed=false;
        if(closed) spaces[pop(n-1)].push_back(l);
    }
    // Trace zero is necessary. The table records exactly the rows
    // for which there are four kernel elements and the fifth power
    // kills all five basis vectors.
    for(int P=0;P<65536;P++)if(!tr(P)){
        int out[16];
        for(int v=0;v<16;v++)out[v]=mul4(P,v);
        for(int r=0;r<16;r++){
            int tab[32];
            int k=0;
            for(int v=0;v<16;v++)tab[v]=out[v]+16*dot(r,v);
            for(int a=0;a<16;a++){
                k=0;
                for(int v=0;v<16;v++){
                    tab[v+16]=tab[v]^a;
                    k+=(tab[v]==0)+(tab[v+16]==0);
                }
                if(k!=4)continue;
                bool ok=true;
                for(int i=1;i<32;i*=2){
                    int t=tab[i];
                    for(int j=1;j<5;j++)t=tab[t];
                    if(t){ok=false;break;}
                }
                if(ok)good[a][P]|=Mask(1<<r);
            }
        }
        if(good[0][P])zeroOK.push_back(P);
    }
}
static long long countF[10];
static int anchor=0;
static bool ok0[65536];
static array<int,512> D;
static array<int,10> basis;
static vector<int> choices[10];
// One representative for each whole coset contained in the row mask.
static int filterR(int mask,const vector<int>& R){
    int ans=0;
    for(int i=0;i<16;i++)if((mask>>i)&1){
        bool ok=true;
        for(int v:R)if((v^i)<i||!((mask>>(v^i))&1)){ok=false;break;}
        if(ok)ans|=1<<i;
    }
    return ans;
}


struct Slice { int col,P; };
static vector<Slice> cand;
static long long tuples[9][4],local[9][4],shared[9][4];
// For each nonzero column choose one representative of each translate
// of D. A valid slice must admit some row at every projected matrix.
static void slices(int d){
    int forbid=0;
    for(int i=0;i<d;i++){
        int b=basis[i];
        while(b&(b-1))b&=b-1;
        forbid|=b;
    }
    cand.clear();
    int avail=65535^forbid;
    for(int p=avail;;p=(p-1)&avail){
        if(!tr(p))for(int a=1;a<16;a++){
            int i=0;
            while(i<(1<<d)&&good[a][p^D[i]])i++;
            if(i==(1<<d)) cand.push_back({a,p});
        }
        if(!p)break;
    }
}
struct Option {int a,p,r;};

static vector<Option> opts[9];
static int allowed[65536];
// A 16-bit mask represents a set of rows. shift[s] performs XOR by s.
static int slope[512],shift[16][65536];
static void initPerm(){
    for(int s=0;s<16;s++){
        shift[s][0]=0;
        for(int i=0;i<16;i++)for(int j=0;j<(1<<i);j++)
            shift[s][j+(1<<i)]=shift[s][j]|(1<<(s^i));
    }
}
// opts[k] keeps a column, an origin of its projected translate, and
// all possible row offsets for the values fixed on the first k generators.
// The SAME increment h is tried at every label.
static bool checkSlope(int d,int need,int shifts,int k){
    if(k==d)return true;
    for(int h=0;h<16;h++)if((shifts>>h)&1){
        for(int i=0;i<(1<<k);i++)slope[i+(1<<k)]=slope[i]^h;
        int mask=0;
        opts[k+1].clear();
        for(auto [a,p,r]:opts[k]){
            for(int i=(1<<k);i<(2<<k)&&r;i++)r&=shift[slope[i]][allowed[good[a][p^D[i]]]];
            if(r){
                mask|=(1<<a);
                opts[k+1].push_back({a,p,r});
            }
        }
        if(mask==need&&checkSlope(d,need,shifts,k+1))return true;
    }
    return false;
}
static void handle(int d){
    slices(d);
    for(int u=0;u<=3;u++){
        int t=8-u-d;
        if(t<0||t>4-u)continue;
        for(auto& R:spaces[t]){
            bool ok=true;
            for(int i=0;i<(1<<d);i++) if(!filterR(good[0][anchor^D[i]],R)){ok=false;break;}
            if(!ok)continue;
            int cs=1;
            vector<Slice> active={{0,anchor}};
            for(auto [a,p]:cand){
                int i=0;
                while(i<(1<<d)&&filterR(good[a][p^D[i]],R))i++;
                if(i==(1<<d)){cs|=1<<a;active.push_back({a,p});}
            }
            for(auto& U:spaces[u]){
                bool full=true;
                for(int a:U)if(!((cs>>a)&1))full=false;
                if(full){
                    tuples[d][u]++;
                    int need=0;
                    for(int a:U)need|=1<<a;
                    int shifts=filterR(65535,R);
                    // Populate every entry the recursion can read for this R.
                    for(auto [a,p]:active) for(int j=0;j<(1<<d);j++){
                        int m=good[a][p^D[j]];
                        allowed[m]=filterR(m,R);
                    }
                    opts[0]={{0,anchor,allowed[good[0][anchor]]}};
                    if(checkSlope(d,1,shifts,0))local[d][u]++;
                    for(auto [a,p]:active)if(a&&((need>>a)&1))
                        opts[0].push_back({a,p,allowed[good[a][p]]});
                    if(checkSlope(d,need,shifts,0))shared[d][u]++;
                }
            }
        }
    }
}
// Candidates are the least elements of valid D-cosets. Distinct increasing
// greedy extensions enumerate each linear subspace through the anchor once.
static void visit(int d){
    countF[d]++;
    if(d>=4)handle(d);
    if(d==8)return;
    auto& c=choices[d]; auto& q=choices[d+1];
    int size=1<<d;
    for(int i=0;i<(int)c.size();i++){
        int v=c[i];
        for(int j=0;j<size;j++)D[j+size]=D[j]^v;
        basis[d]=v;
        q.clear();
        for(int j=i+1;j<(int)c.size();j++){
            int w=c[j];
            if((w^v)<w)continue;
            bool valid=true;
            for(int k=size;k<2*size;k++)
                if(!ok0[D[k]^w]){valid=false;break;}
            if(valid)q.push_back(w);
        }
        visit(d+1);
    }
}
// Nicolas's seven-dimensional example. Conjugate to put the common
// kernel vector e1 last, then check all 128 choices in the table.
static void lower(){
    std::set<int> distinct;
    for(int b=0;b<128;b++){
        int P=0, r=0, index=1;
        for(int i=0;i<4;i++) for(int j=i+1;j<5;j++){
            int v=0;
            if(j==i+1)v=(i==0?(b&1):(i==1?1-(b&1):1));
            else v=(b>>(index++))&1;
            if(i==0) r|=v<<(j-1);
            else P|=v<<(4*(j-1)+i-1);
        }
        check(index==7 && (good[0][P]&(1<<r)));
        distinct.insert(16*P+r);
    }
    check(distinct.size()==128);
    cout<<"Lower bound: 128 distinct admissible matrices\n";
}
int main(){
    initialize();
    initPerm();
    lower();
    int total=0;
    for(int a=0;a<16;a++)for(int P=0;P<65536;P++){
        int m=good[a][P];
        total+=pop(m);
        int val=-1;
        for(int r=0;r<16;r++)if((m>>r)&1){
            if(val<0)val=dot(r,a);
            check(dot(r,a)==val);
        }
    }
    cout<<"Admissible matrices in block coordinates: "<<total<<"\n";
    cout<<"Zero-column projections: "<<zeroOK.size()<<"\n";
    check(total==214200 && zeroOK.size()==3990);
    // Column packing of J4, J3 + J1, J2 + J2.
    for(int A:{0x4210,0x0210,0x4010}){
        anchor=A;
        check(good[0][A]!=0);
        choices[0].clear();
        for(int v=0;v<65536;v++){
            ok0[v]=good[0][A^v]!=0;
            if(v&&ok0[v])choices[0].push_back(v);
        }
        visit(0);
        cout<<"Through anchor "<<A<<", cumulative projections:";
        for(int k=0;k<=8;k++)cout<<" "<<countF[k];
        cout<<std::endl;
    }
    long long n=0, one=0, all=0;
    for(int d=4;d<=8;d++)for(int u=0;u<=3;u++){
        cout<<"d="<<d<<" u="<<u<<" tuples="<<tuples[d][u]
            <<" zero-only="<<local[d][u]<<" full="<<shared[d][u]<<"\n";
        n+=tuples[d][u]; one+=local[d][u]; all+=shared[d][u];
    }
    cout<<"Totals: "<<n<<" "<<one<<" "<<all<<std::endl;
    check(n==1328 && one==592 && all==0);
    cout<<"PASS: no common lift\n";
}
