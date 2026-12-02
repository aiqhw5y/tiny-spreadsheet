import{mkdirSync as mk,readdirSync as rd,readFileSync as rf,writeFileSync as wf}from'node:fs';
const{MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env;
const TK=/\s*(?:(\d+(?:\.\d+)?)|("[^"]*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const at=s=>[s.charCodeAt(0)-64,+s.slice(1)];
const E=c=>({e:c}),EV=E('#VALUE!'),ED=E('#DIV/0!'),EN=E('#N/A'),EM=E('#NUM!'),ER=E('#REF!'),EA=E('#NAME?'),EC=E('#CIRC!');
const Q=v=>v!==null&&typeof v=='object'&&typeof v.e=='string';
let PR;
function parse(s){
const ts=[];let m,i=0;
for(TK.lastIndex=0;(m=TK.exec(s));)ts.push(m);
const op=v=>ts[i]?.[5]===v;
const bin=(nx,os)=>()=>{let a=nx();while(ts[i]&&os.includes(ts[i][5]))a=['b',ts[i++][5],a,nx()];return a;};
const prim=()=>{
const t=ts[i++];
if(t[1])return +t[1];
if(t[2])return t[2].slice(1,-1);
if(t[3]){const[p,q=p]=t[3].replaceAll('$','').split(':').map(at),g=[Math.min(p[0],q[0]),Math.min(p[1],q[1]),Math.max(p[0],q[0]),Math.max(p[1],q[1])];PR.push(g);return['g',g,p===q];}
if(t[4]){
const w=t[4].toUpperCase(),ar=[];
if(!op('('))return w=='TRUE'?true:w=='FALSE'?false:EA;
for(i++;!op(')');op(',')&&i++)ar.push(cmp());
i++;
return['f',w,ar];
}
const e=cmp();i++;return e;
};
const un=()=>{if(op('-')||op('+'))return['n',ts[i++][5],un()];let a=prim();for(;op('%');i++)a=['n','%',a];return a;};
const cmp=bin(bin(bin(bin(bin(un,['^']),['*','/']),['+','-']),['&']),['=','<>','<','>','<=','>=']);
return cmp();
}
const NR=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const cnt=(a,lo,hi)=>a.length>=lo&&a.length<=hi;
const N=v=>typeof v=='number'?v:v===null?0:Q(v)?v:typeof v=='boolean'?+v:(m=>m?(m[2]?+m[1]/100:+m[1]):EV)(NR.exec(v));
const T=v=>typeof v=='string'?v:v===null?'':Q(v)?v:typeof v=='boolean'?(v?'TRUE':'FALSE'):String(Number(v.toPrecision(15)));
const B=v=>typeof v=='boolean'?v:Q(v)?v:v===null?!1:typeof v=='number'?v!==0:v.toUpperCase()=='TRUE'?true:v.toUpperCase()=='FALSE'?false:EV;
const f=x=>isFinite(x)?x:EM;
const R=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const ad=(v,o)=>v===null?(o===null?0:typeof o=='number'?0:typeof o=='string'?'':!1):v;
const D=(a,b)=>{a=ad(a,b);b=ad(b,a);const x=R(a),y=R(b);if(x!==y)return x<y?-1:1;if(x===1){a=a.toLowerCase();b=b.toLowerCase();}const u=x===1?a:Number(a),w=x===1?b:Number(b);return u<w?-1:u>w?1:0;};
const CP={'=':o=>o===0,'<>':o=>o!==0,'<':o=>o<0,'>':o=>o>0,'<=':o=>o<=0,'>=':o=>o>=0};
function W(text){
const C=[],Fs=[];
for(const line of text.split('\n')){
if(!line)continue;
const t=line.indexOf('\t'),ref=line.slice(0,t),s=line.slice(t+1),[c,r]=at(ref),x={c,r,ref};
if(s[0]=='='){PR=[];x.ast=parse(s.slice(1));x.refs=PR;Fs.push(x);}
else x.v=s[0]=="'"?s.slice(1):s=='TRUE'?true:s=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
C[r*32+c]=x;
}
for(const g of Fs){const out=new Set();for(const q of g.refs)for(const h of Fs)if(h.c>=q[0]&&h.c<=q[2]&&h.r>=q[1]&&h.r<=q[3])out.add(h);g.deps=[...out];}
const circ=new Set();
for(const g of Fs){const st=[g],sn=new Set();while(st.length){const w=st.pop();for(const u of w.deps)if(u===g){circ.add(g);st.length=0;break;}else if(!sn.has(u)){sn.add(u);st.push(u);}}}
const get=(c,r)=>{const x=C[r*32+c];if(!x)return null;if(x.v===undefined)x.v=circ.has(x)?EC:ev(x.ast)??0;return x.v;};
const rect=n=>Array.isArray(n)&&n[0]=='g'?n[1]:null;
const all=q=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(get(c,r));return o;};
const L=A=>{const o=[];for(const a of A){const q=rect(a);if(q)for(const v of all(q))o.push([v,1]);else o.push([ev(a),0]);}return o;};
const U=A=>{const o=[];for(const[v,isR]of L(A)){if(Q(v))return v;if(isR){if(typeof v=='number')o.push(v);}else{const w=N(v);if(Q(w))return w;o.push(w);}}return o;};
const agg=(A,g)=>{const xs=U(A);return Q(xs)?xs:g(xs);};
const look=(v,l,t)=>{let z=-1;for(let k=0;k<l.length;k++){const x=l[k];if(x===null||Q(x)||R(x)!==R(v))continue;const o=D(x,v);if(t===0){if(o===0)return k;}else if(t===1?o<=0:o>=0)z=k;else break;}return z;};
const wi=a=>{const x=N(ev(a));return Q(x)?x:Math.trunc(x);};
const side=(A,l)=>{if(!cnt(A,1,2))return EV;const t=T(ev(A[0]));if(Q(t))return t;const n=A.length===2?wi(A[1]):1;if(Q(n))return n;if(n<0)return EV;return l?t.slice(0,n):n===0?'':t.slice(-n);};
const part=(A,k)=>{if(!cnt(A,1,1))return EV;let n=N(ev(A[0]));if(Q(n))return n;n=Math.floor(n);if(n<61||n>2958465)return EM;const d=new Date((n-25569)*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][k];};
const F={
SUM(A){return agg(A,xs=>f(xs.reduce((a,b)=>a+b,0)));},
AVERAGE(A){return agg(A,xs=>xs.length?f(xs.reduce((a,b)=>a+b,0)/xs.length):ED);},
MIN(A){return agg(A,xs=>xs.length?Math.min(...xs):0);},
MAX(A){return agg(A,xs=>xs.length?Math.max(...xs):0);},
COUNT(A){let n=0;for(const[v,isR]of L(A)){if(isR){if(typeof v=='number')n++;}else if(typeof v=='number'||typeof v=='boolean'||(typeof v=='string'&&NR.test(v)))n++;}return n;},
IF(A){if(!cnt(A,2,3))return EV;const c=B(ev(A[0]));return Q(c)?c:c?ev(A[1]):A.length===3?ev(A[2]):false;},
VLOOKUP(A){
if(!cnt(A,3,4))return EV;
const v=ev(A[0]);if(Q(v))return v;if(v===null)return EN;
const q=rect(A[1]);if(!q)return EV;
const col=wi(A[2]);if(Q(col))return col;
const ap=A.length===4?B(ev(A[3])):true;if(Q(ap))return ap;
if(col<1)return EV;if(col>q[2]-q[0]+1)return ER;
const k=look(v,all([q[0],q[1],q[0],q[3]]),ap?1:0);
return k<0?EN:get(q[0]+col-1,q[1]+k);
},
INDEX(A){
if(!cnt(A,2,3))return EV;
const q=rect(A[0]);if(!q)return EV;
let row=wi(A[1]);if(Q(row))return row;let col=1;
if(A.length===3){col=wi(A[2]);if(Q(col))return col;}
else if(q[1]===q[3]&&q[2]>q[0]){col=row;row=1;}
return row<1||col<1?EV:row>q[3]-q[1]+1||col>q[2]-q[0]+1?ER:get(q[0]+col-1,q[1]+row-1);
},
MATCH(A){
if(!cnt(A,2,3))return EV;
const v=ev(A[0]);if(Q(v))return v;if(v===null)return EN;
const q=rect(A[1]);if(!q)return EV;
let t=1;
if(A.length===3){t=wi(A[2]);if(Q(t))return t;t=Math.sign(t);}
if(q[1]!==q[3]&&q[0]!==q[2])return EN;
const k=look(v,all(q),t);
return k<0?EN:k+1;
},
CONCAT(A){let s='';for(const[v]of L(A)){const t=T(v);if(Q(t))return t;s+=t;}return s;},
LEN(A){if(!cnt(A,1,1))return EV;const t=T(ev(A[0]));return Q(t)?t:t.length;},
DATE(A){
if(!cnt(A,3,3))return EV;
const p=[];
for(const a of A){const x=wi(a);if(Q(x))return x;p.push(x);}
if(p[0]<1900||p[0]>9999)return EM;
const s=Date.UTC(p[0],p[1]-1,p[2])/864e5+25569;
return s<61||s>2958465?EM:s;
},
};
F.LEFT=A=>side(A,1);
F.RIGHT=A=>side(A,0);
F.YEAR=A=>part(A,0);
F.MONTH=A=>part(A,1);
F.DAY=A=>part(A,2);
function ev(n){
if(!Array.isArray(n))return n;
const k=n[0];
if(k=='g')return n[2]?get(n[1][0],n[1][1]):EV;
if(k=='n'){const o=n[1];if(o=='+')return ev(n[2]);const x=N(ev(n[2]));return Q(x)?x:o=='%'?x/100:x===0?0:-x;}
if(k=='f'){const g=F[n[1]];return g?g(n[2]):EA;}
const a=ev(n[2]),b=ev(n[3]),op=n[1];
if(op=='&'){const s=T(a);if(Q(s))return s;const t=T(b);return Q(t)?t:s+t;}
const cp=CP[op];
if(cp){if(Q(a))return a;if(Q(b))return b;return cp(D(a,b));}
const x=N(a);if(Q(x))return x;
const y=N(b);if(Q(y))return y;
if(op=='+')return f(x+y);
if(op=='-')return f(x-y);
if(op=='*')return f(x*y);
if(op=='/')return y===0?ED:f(x/y);
if(x===0&&y===0)return EM;
if(x===0&&y<0)return ED;
const p=Math.pow(x,y);
return p!==p?EM:f(p);
}
const fmt=v=>Q(v)?v.e:typeof v=='string'?'"'+v+'"':typeof v=='boolean'?(v?'TRUE':'FALSE'):v===null?'0':String(v);
return Fs.map(x=>x.ref+'\t'+fmt(get(x.c,x.r))+'\n').join('');
}
for(const id of rd(I))mk(O+'/'+id,{recursive:!0}),wf(O+'/'+id+'/values.txt',W(rf(I+'/'+id+'/workbook.txt','utf8')));
