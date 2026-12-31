// Lossless chess table codec. Untrusted. No search or adjudication.
#include <assert.h>
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
typedef unsigned U;
typedef uint64_t H;
typedef __uint128_t B;
#define F(i,n) for(int i=0;i<(n);++i)
#define bit(i) (1u<<(i))
#define each(i,s) for(U _##i=(s),i;_##i && ((i=__builtin_ctz(_##i)),1);_##i&=_##i-1)
#define at(b,i) ((int)((b)>>(4*(i))&15))
#define kind(x) (((x)-1)%6+1)
U att[2][7][25],block[25][25];
int value[]={0,100,315,218,445,785,0};
typedef struct {B b;int m,score;} Move;
B start;
void init(){
 int ar[]={4,2,6,5,2,1,1,1,1,1,0,0,0,0,0,7,7,7,7,7,10,9,12,11,9};
 F(i,25)start|=(B)ar[i]<<(4*i);
 F(i,25)F(j,25)if(i!=j){
 int x=j%5-i%5,y=j/5-i/5,a=abs(x),d=abs(y),s=(!a||!d),t=a==d;
 F(w,2){int ok[]={0,a==1&&y==(w?-1:1),a*d==2,t,s,t||s,a<=1&&d<=1};
 for(int k=1;k<=6;k++)if(ok[k])att[w][k][i]|=bit(j);}
 if(s||t){int g=(x>0)-(x<0)+5*((y>0)-(y<0));for(int l=i+g;l!=j;l+=g)block[i][j]|=bit(l);}
 }}
static inline int hit(B b,int j,int w,U enemy,U occ){
 each(i,enemy)if((att[w][kind(at(b,i))][i]&bit(j))&&!(block[i][j]&occ))return 1;
 return 0;
}
static inline int generate(B b,int w,Move *l,int *chk,int one,int checking){
 U side[2]={};int king[2]={},n=0;
 F(i,25){int p=at(b,i);if(p){side[p>6]|=bit(i);if(p%6==0)king[p>6]=i;}}
 U us=side[w],them=side[!w],occ=us|them;
 *chk=hit(b,king[w],!w,them,occ);
 each(i,us){
 int p=at(b,i),k=kind(p);U targets=att[w][k][i]&~us;
 if(k==1)targets=(targets&them)|(bit(w?i-5:i+5)&~occ);
 each(j,targets){
 if(block[i][j]&occ)continue;
 U oc=(occ^bit(i))|bit(j);
 B base=b&~(((B)15<<(4*i))|((B)15<<(4*j)));
 if(hit(base,k==6?j:king[w],!w,them&~bit(j),oc))continue;
 if(one)return 1;
 int pr=k==1&&(j<5||j>=20);
 for(int r=pr?5:0;r>=(pr?2:0);r--){
 B c=base|((B)(pr?r+6*w:p)<<(4*j));
 int v=at(b,j)?value[kind(at(b,j))]:0;
 int h=hit(c,king[!w],w,(us^bit(i))|bit(j),oc);
 if(checking&&!h)continue;
 l[n++]=(Move){c,i*25+j+r*625,v+(pr?value[r]-100:0)+h*(w?120:650)+(k==1?20:0)-value[k]/15};
 }}}
 return n;
}
int gen(B b,int w,Move*l,int*h){return generate(b,w,l,h,0,0);}
typedef struct {B b:100;B best:12;B safe:5;B win:5;B mark:5;} E;
E *tt;
U N;
U hash(B b){H x=(H)b^((H)(b>>64)*0x9e3779b97f4a7c15ULL);x^=x>>29;x*=0xbf58476d1ce4e5b9ULL;return (x^(x>>32))&(N-1);}
E*get(B b){U i=hash(b);while(tt[i].b&&tt[i].b!=b)i=(i+1)&(N-1);return &tt[i];}
void sort(Move*l,int n){for(int i=1;i<n;i++){Move a=l[i];int j=i;while(j&&l[j-1].score<a.score){l[j]=l[j-1];j--;}l[j]=a;}}
U count,visits;
FILE *data;
void visit(B b,int d){
 E*e=get(b);
 if(e->mark>=d)return;
 Move l[128],r[128];int h,n=gen(b,1,l,&h);
 sort(l,n);
 int j=0;
 if(!e->mark){
  assert(visits<count);
  visits++;
  e->b=b;
  j=fgetc(data);assert(j>=0&&(n?j<n:j==0));
  e->best=n?l[j].m:0;
 }else if(n){while(j<n&&l[j].m!=e->best)j++;assert(j<n);}
 e->mark=d;
 if(!n||d<=2)return;
 int a=gen(l[j].b,0,r,&h);
 F(i,a)visit(r[i].b,d-1);
}
void exportrow(B b,int d){
 E*e=get(b);
 assert(e->b==b);
 if(e->mark>=d)return;
 if(!e->mark){int m=e->best;putchar(33+m%64);putchar(33+m/64);visits++;}
 e->mark=d;
 if(!e->best||d<=2)return;
 Move l[128],r[128];int h,n=gen(b,1,l,&h);
 F(i,n)if(l[i].m==e->best){
 int a=gen(l[i].b,0,r,&h);
 F(t,a)r[t].score=-(r[t].m%625*10+r[t].m/625);
 sort(r,a);F(t,a)exportrow(r[t].b,d-1);return;}
 abort();
}
int main(){
 init();data=stdin;U bits;int d;H hi,lo;
 assert(fscanf(data,"%u %u %d %lx %lx",&count,&bits,&d,&hi,&lo)==5);
 assert(fgetc(data)=='\n');B b=((B)hi<<64)|lo;
 assert(count>0 && count<=4000000 && d>1 && d<=14);N=8;while(N<count*2)N*=2;
 assert(count>0 && count<=4000000);tt=calloc(N,sizeof(E));assert(tt);
 visit(b,d);assert(visits==count);
 F(i,N)tt[i].mark=0;assert(fgetc(data)==EOF);
 visits=0;exportrow(b,d);assert(visits==count);
}
