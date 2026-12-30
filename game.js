'use strict';
const {abs,sin,cos,atan2,PI,sqrt,hypot,min,max,exp,round,floor,random:rand}=Math,TAU=2*PI;
const cut=(v,a=0,b=1)=>max(a,min(b,v)),rn=()=>rand()*2-1,dist=(p,q)=>hypot(p.x-q.x,p.z-q.z),pos=(x,z,y=0)=>({x,y,z}),idx=s=>s>0?0:1;
const dt=1/120,g=14.6,R=.225,NET=2.37;
let settings={n:4,level:1,arena:0,long:false,mute:false,view:0}, outfit={skin:0,hair:0,tone:0,top:0,face:0,trim:0,num:7,acc:0};
let W,L,n,diff,players,me,server,b,drop,aim,spin=0,owner,hits,last,action,phase='menu',age,clock,turns,serveSide,score,sets,history,reason,winner,wonSet,wonGame,auto=false,plan,fx=[],trail=[],flash=0,elapsed=0,zoom=1;
let keys={},left=0,right=0,setkey=0,prep=false,tossForce=0,charge=0,hold=false,guard=false,setting=false,fixedAim=false,dirX=0,dirZ=0,rawAim=null,autoTarget=true;
function clearInput(){
 keys={};dirX=dirZ=left=right=setkey=tossForce=charge=0;prep=hold=guard=setting=false;if(me)me.wind=0;
}
function newMatch(sim=false){
 auto=sim;n=settings.n;diff=settings.level;W=[0,3.15,3.95,4.75,5.55][n];L=5.15+n*.79;
 score=[0,0];sets=[0,0];history=[];turns=[0,0];serveSide=1;players=[];elapsed=0;zoom=1;
 const spots=[[],[[0,.55]],[[-.46,.64],[.46,.53]],[[0,.72],[-.54,.34],[.54,.34]],[[-.45,.72],[.45,.72],[-.44,.315],[.44,.315]]][n];
 for(let s of [1,-1])spots.forEach(([x,z],i)=>{
   const ai=i+idx(s)*4;
   players.push({s,i,ai,name:['Bạn','Minh','Mia','Khoa','Finn','Sora','Rio','Luna'][ai],home:pos(s*x*W,s*z*L),stats:[0,0,0,0,0,0,0,0],
    kit:ai===0?{...outfit}:{hair:[0,2,3,1,5,6,0,3][ai],tone:[0,1,4,2,6,5,3,7][ai],skin:ai%4,face:ai%3,num:[7,11,15,4,19,5,9,3][ai],top:s===1?outfit.top:(outfit.top===1?0:1),trim:outfit.trim,acc:ai%3}});
 });
 me=players[0];setup();
}
function setup(){
 phase='serve';owner=hits=clock=age=0;plan=last=null;action='';reason='';fx=[];trail=[];wonGame=wonSet=false;
 for(let p of players)Object.assign(p,p.home,{vx:0,vz:0,vy:0,st:1,wind:0,dive:0,down:0,land:0,pose:0,motion:'',cd:0,dash:0,step:0,yaw:p.s>0?PI:0,goal:p.home});
 server=players[idx(serveSide)*n+turns[idx(serveSide)]];
 server.z=serveSide*(L+.75);server.x*=.6;
 aim=pos(.12*W,-.7*L);fixedAim=false;rawAim=null;autoTarget=true;
 b={...pos(0,0),vx:0,vy:0,vz:0,ax:0};attach();drop=pos(b.x,b.z);
 clearInput();if(typeof netClearRemote==='function')netClearRemote();sound('ready');
}
function attach(){Object.assign(b,pos(server.x-.59*server.s,server.z-.36*server.s,1.23+.06*sin(clock*4)+tossForce*.17))}
function act(p,m,t=.39){p.motion=m;p.pose=t}
function jump(p,str){
 p.wind=0;if(p.y>0||p.vy||p.down>0)return;
 let f=cut(str)*cut(p.st*2);p.vy=7.12+f*1.93;p.st=cut(p.st-.07-.31*f);p.vx*=.82;p.vz*=.82;if(p===me)sound('jump');
}
function dive(p,t){
 if(p.y||p.vy||p.down>0)return;
 let a=dist(p,t)>.05?atan2(t.x-p.x,t.z-p.z):p.s>0?PI:0,v=5.2+4.6*cut(2*p.st);
 p.vx=sin(a)*v;p.vz=cos(a)*v;p.yaw=a;p.down=p.st<.1?1.63:.96;p.dive=.5;p.st=cut(p.st-.5);act(p,'dig',.9)
}
function walk(p,dx,dz,fast,strafe){
 for(let f of ['pose','cd','dive','down','land','dash'])if(p[f]>0)p[f]-=dt;
 if(p.down>0){let f=exp(-dt*(p.dive>0?2.55:13));p.vx*=f;p.vz*=f}
 else{
 let d=hypot(dx,dz),air=p.y>0||p.vy>0;
 fast=fast&&d>.01&&!strafe&&p.st>.04&&!air;
 if(!air)p.st=cut(p.st+dt*(fast?-.32:d>.01?.138:.24));
 let speed=(fast?9.3:strafe?4.88:6)*(p.wind>.01?.72:1)/max(1,d),a=1-exp(-dt*(air?2.95:strafe?25:15));
 p.vx+=(dx*speed-p.vx)*a;p.vz+=(dz*speed-p.vz)*a;
 let f=p===me&&strafe&&!auto?aim:b,ang=strafe||air||d<.1||p.pose>0?atan2(f.x-p.x,f.z-p.z):atan2(dx,dz);
 if(phase==='serve'&&p===server)ang=p.s>0?PI:0;
 p.yaw+=atan2(sin(ang-p.yaw),cos(ang-p.yaw))*(1-exp(-17*dt));
 }
 p.x=cut(p.x+p.vx*dt,-W-4,W+4);p.z=p.s*cut(p.s*(p.z+p.vz*dt),.25,L+5);
 if(p===server&&phase==='serve'){p.z=p.s*cut(p.z*p.s,L+.38,L+3);p.x=cut(p.x,-W+.31,W-.31)}
 p.step+=hypot(p.vx,p.vz)*dt*3.82;
 if(p.y||p.vy){p.y+=p.vy*dt-9*dt*dt;p.vy-=18*dt;if(p.y<=0){p.y=p.vy=0;p.land=.205}}
}
function when(y){let q=b.vy*b.vy+2*g*(b.y-y);return q<0?-1:(b.vy+sqrt(q))/g}
function predict(t){return pos(b.x+t*(b.vx+.5*b.ax*t),b.z+t*b.vz,b.y+t*(b.vy-.5*g*t))}
function toss(){
 if(phase!=='serve'||server.y||server.vy)return;
 phase='toss';age=0;act(server,'toss');Object.assign(b,{vx:.34*server.s,vy:9.25+1.82*tossForce,vz:-server.s*(.31+.085*tossForce),ax:0});
 drop=predict(when(R));prep=hold=false;left=tossForce=0;sound('toss');
}
function strike(t,sec,bend){
 age=0;b.ax=bend/(1+.81*sec*sec);b.vx=(t.x-b.x)/sec;b.vz=(t.z-b.z)/sec;b.vy=(R-b.y)/sec+g*sec/2;drop=predict(sec);plan=null;
}
function finish(s,msg){
 if(phase==='point'||phase==='end')return;
 let i=idx(s);winner=s;reason=msg;phase='point';clock=0;score[i]++;
 if(last&&last.s===s){
  last.stats[0]++;if(action==='serve')last.stats[6]++;
  if(action==='spike'&&last.assist)last.assist.stats[5]++;
 }
 if(serveSide!==s){turns[i]=(turns[i]+1)%n;serveSide=s}
 wonSet=settings.long?score[i]>=14&&score[i]-score[1-i]>=2:score[i]>=5;
 if(wonSet){sets[i]++;history.push([...score]);wonGame=sets[i]>=(settings.long?2:1)}
 sound(s===1?'win':'lose');clearInput();
}
function physics(){
 let q=predict(dt),before=b.z;b.x=q.x;b.y=q.y;b.z=q.z;b.vx+=b.ax*dt;b.vy-=g*dt;age+=dt;spin+=dt*(3+hypot(b.vx,b.vz)*.72);
 if(phase==='live'){
  if(before*b.z<=0&&abs(b.vz)>.001){
    let x=b.x-b.vx*b.z/b.vz;
    if(abs(x)>W||abs(x)>W-R-.024&&b.y<NET+1.1){finish(-owner,'Chạm cọc biên');return}
  }
  if(abs(b.z)<R&&abs(b.x)<W+R&&before*b.vz<0&&b.y<NET+R){
   if(b.y<=NET){b.z=Math.sign(before)*(R+.001);b.vz*=-.26;b.vx*=.65;b.vy*=.53}
   else{
    let h=hypot(b.y-NET,b.z);if(h>R)return;
    let ny=(b.y-NET)/h,nz=b.z/h,k=min(0,b.vy*ny+b.vz*nz)*1.46;
    b.y=NET+ny*(R+.001);b.z=nz*(R+.001);b.vy=(b.vy-k*ny)*.9;b.vz=(b.vz-k*nz)*.9;
   }
   b.ax=0;drop=predict(max(0,when(R)));plan=null;sound('net');
  }
 }
 if(b.y<=R&&b.vy<0){
  if(phase==='live'||phase==='toss'){
   let margin=min(W-abs(b.x),L-abs(b.z)),side=b.z>0?1:-1;
   let miss=phase==='toss',out=margin<-.036;
   let team=miss?-serveSide:out?-owner:-side;
   finish(team,miss?'Lỗi phát bóng':out?action==='block'?'Chắn ra ngoài':'Bóng ngoài sân':margin<.085?'Bóng chạm vạch':action==='serve'&&team===owner?'Ace!':action==='block'?'Chắn bóng':action==='spike'?'Đập bóng':'Bóng chạm sân')
  }
  b.y=R;b.vy*=-.45;b.vz*=.61;b.vx*=.61;b.ax=0;
 }
}
function reachable(p,k){
 if(p.cd>0||p.down>0&&p.dive<=0)return false;
 let y=b.y-p.y,d=dist(p,b);
 if(k==='block')return p.y>0&&abs(p.z)<1.11&&abs(b.z)<.68&&b.y>NET-.12&&y>1.14&&y<2.32&&abs(b.x-p.x)<.7&&d<.98&&b.vz*p.s>0;
 if(b.z*p.s<-.04)return false;
 if(k==='dig')return p.dive>0&&hypot(b.x-p.x-1.1*sin(p.yaw),b.z-p.z-1.1*cos(p.yaw),y-.48)<.75;
 if(k==='spike')return p.y>0&&y>.89&&y<2.36&&d<.99;
 if(k==='set')return y>.62&&y<2.3&&d<.89;
 return p.y===0&&y>.23&&y<1.95&&d<(p===me&&!auto?1.07:.96)
}
function touch(p,k,target,power=0,bend=0,advance=0){
 let serve=phase==='toss',air=k==='spike',block=k==='block';
 if((serve?(p!==server||age<.14||block):phase!=='live'||age<.075&&!block)||!reachable(p,k))return false;
 if(block&&(last===p||owner===p.s))return false;
 if(!serve&&!block&&n>1&&last===p&&action!=='block'){finish(-p.s,'Chạm hai lần');return true}
 if(serve||owner!==p.s||block)hits=0;owner=p.s;
 if(!serve&&!block&&++hits>3){finish(-p.s,'Quá ba chạm');return true}
 let t={...target},len=dist(b,t),sec,curve=0,peak=abs(p.vy)<1.5;
 if(block){
   let off=b.x-p.x;t=pos(cut(t.x,-W,W)+off*2.9,-p.s*cut(abs(t.z)*.54,1.3,L-.32));sec=.57+.15*abs(off);
   if(abs(off)>.52){t.x+=off*4.8;t.z=p.s*2.36;sec=.9}
 }else if(air){
   let speed=13.3+5.45*(peak?1:power)+(hits===3?1.18:0)+(advance>0?1.44:0);
   sec=max(.36,len/speed)+(advance<0?(serve?.18:.38):0);curve=bend*(serve?5.4:8.1);
   if(t.z*p.s<0&&b.y>NET+.32){
     let f=b.z/(b.z-t.z),gap=NET+R+.09-b.y*(1-f)-R*f;
     if(f>.001&&f<.999&&gap>0)sec=max(sec,min(1.48,sqrt(2*gap/g/f/(1-f))))
   }
 }else if(serve){sec=max(1.41,len/11.45);curve=bend*4.2}
 else if(k==='set'){sec=len<1.6?1.53+power*.5:1.83-power*.615;if(t.z*p.s<0&&p.y&&abs(p.z)<3&&advance>0)sec=.95}
 else sec=(k==='dig'?1.29:1.63-.143*cut(hypot(p.vx,p.vz)/6))+(len>10?.16:0);
 sec=max(sec,dist(b,t)/(t.z*p.s<0?22.6:12));
 strike(t,sec,curve);
 p.assist=action==='set'&&last&&last!==p&&last.s===p.s?last:null;
 action=serve?'serve':k;last=p;p.cd=.24;phase='live';
 if(!serve){p.stats[{bump:3,set:4,spike:1,block:2,dig:7}[k]]++}
 if(k!=='dig')act(p,air?'spike':action);
 flash=.34;fx=[{...b,color:block?'#ffdf4d':air?'#45cfff':hits===2?'#fa54c2':'#54ffac',label:block?'CHẮN':hits>=2?'×'+hits:air&&peak?'ĐỈNH!':''}];trail=[];
 sound(air?'spike':action);return true
}


let serveGoal,jumpServe,called=false;
const human=p=>!auto&&(p===me||(typeof netIsHuman==='function'&&netIsHuman(p))),err=()=>[.58,.29,.13][diff];
function attack(s){
 let best,value=-1;
 for(let i=0;i<4+diff*2;i++){
 let t=pos(rn()*(W-.36),-s*(1.28+rand()*(L-1.71))),gap=min(...players.filter(p=>p.s!==s).map(p=>dist(p,t)))*(.46+diff*.25)+rand()*2.8;
 if(gap>value){best=t;value=gap}
 }
 best.x+=rn()*err()*1.7;best.z+=rn()*err()*1.7;return best
}
function closest(pool,fn){
 let best,cost=Infinity;
 for(let p of pool){let v=fn(p);if(v<cost){best=p;cost=v}}
 return best
}
function planTeam(){
 let s=drop.z>0?1:-1,count=s===owner?hits+1:1,ours=players.filter(p=>p.s===s),theirs=players.filter(p=>p.s!==s);
 let ht=count>=3?3.46:count===2?1.91:1.49,tm=when(ht),at=predict(tm>0?tm:max(0,when(R)));
 at.x+=rn()*err();at.z=s*max(.34,at.z*s+rn()*err());
 for(let p of players){
 p.delay=.095+.088*(2-diff)+rand()*.089;
 p.goal=pos(p.home.x+cut(.24*drop.x,-1.6,1.6),p.home.z);
 }
 let r=closest(ours.filter(p=>p!==last||n===1||action==='block'),p=>dist(p,at)+max(0,p.down)*5+(p.y?1.2:0)-(human(p)?.36:0));
 if((abs(drop.x)>W+.22||abs(drop.z)>L+.22)&&owner!==s&&diff>0)r=null;
 let early=count===2&&r&&!human(r)&&abs(at.z)<3&&theirs.every(p=>abs(p.z)>3||p.down>0)&&rand()<[0,.16,.47][diff];
 let smash=count>=3||early;
 let wall=smash&&abs(at.z)<4.85&&!(n===1&&!diff)?closest(theirs,p=>abs(p.x-at.x)+abs(p.z)):null;
 if(wall){
 let mark=cut(.78*at.x,-W+.26,W-.26);
 wall.goal=pos(mark,-.35*s);
 for(let p of theirs)if(p!==wall)p.goal=pos(cut(p.home.x*.78-.22*mark,-W+.46,W-.46),-s*max(.49*L,abs(p.home.z)));
 }
 let target,partner;
 if(r){
  r.goal=at;
  if(smash)target=attack(s);
  else{
   partner=closest(ours.filter(p=>p!==r||n===1),p=>abs(p.z-s*(count===1?2.7:1.4))+max(0,p.down)*4+rand()*1.85-(count===2&&human(p)&&p.z*p.s<L*.89?3.02:0));
   let x=cut(partner.x+rn()*.78,-W+.85,W-.85),z=count===1?2.45+rand()*.74:1.27+rand()*.81;
   if(n===1)x=cut(at.x*.74,-W+.9,W-.9);
   else if(human(partner)){x=cut(partner.x+partner.vx*.28,-W+.4,W-.4);z=cut(partner.z*partner.s-.75,1.35,L-.5)}
   target=pos(x,z*s);if(partner!==r)partner.goal=target;
  }
 }
 plan={r,wall,target,partner,at,smash,count,s};called=false;
}
function ai(p){
 let fast=false,goal=p.home,go=false,wall=false;
 if(phase==='serve'||phase==='toss'){
 if(p===server)goal=p;
 }else if(phase==='live'){
 if(!plan)planTeam();
 p.delay-=dt;goal=p.delay>0?p:p.goal;
 go=plan.r===p&&p.delay<=0;wall=plan.wall===p&&p.delay<=0;
 if(go){
  let tm=when(plan.smash?3.46:1.49);if(tm<0)tm=when(R);
  let d=dist(plan.at,p);
  fast=d>tm*5.1&&d>1.04&&p.st>.14;
  if(plan.smash&&tm<.418&&tm>.21&&d<1.62&&p.cd<=0)jump(p,.47+.135*diff);
  if(!plan.smash&&tm<.16&&tm>0&&d>1.07&&d<3.6&&p.down<=0&&p.st>.14)dive(p,drop);
 }
 if(wall){
  let t=when(3.46);
  if(t<.26&&t>.07&&abs(p.z)<1.06&&abs(p.x-p.goal.x)<1.3)jump(p,.64);
  if(p.y)act(p,'block',.32)
 }
 }
 walk(p,1.72*(goal.x-p.x),1.72*(goal.z-p.z),fast,!fast);
 if(phase==='serve'&&p===server&&clock>1.35){
  jumpServe=rand()<.28+diff*.22;serveGoal=pos(rn()*(W-.53),-p.s*L*(.43+rand()*.49));
  if(!auto&&p.s<0&&rand()<.35)serveGoal=pos(me.x+rn()*.96,cut(me.z,2,L-.58));
  toss();return
 }
 if(phase==='toss'&&p===server){
  if(jumpServe&&age>.52&&age<.56&&!p.y)jump(p,.6);
  if(age>(jumpServe?.91:1.21))touch(p,jumpServe?'spike':'bump',serveGoal,.74);
  return
 }
 if(phase!=='live')return;
 if(p.y&&p.motion==='block'&&p.pose>0&&p.s!==owner&&touch(p,'block',pos(-p.x,-p.s*L*.76)))return;
 if(!go||!plan||age<.19||b.vy>0||p.cd>0)return;
 let t=plan.target;
 if(p.dive>0)touch(p,'dig',t);
 else if(plan.smash){
  if(p.y&&b.y-p.y<=2.12)touch(p,'spike',t,.5+diff*.175,0,rand()<.12?-1:0);
  else if(!p.y&&b.y<=1.82)touch(p,'bump',t);
 }else if(plan.count===1&&b.y<=1.57)touch(p,'bump',t);
 else if(plan.count===2&&b.y<=2.02)touch(p,'set',t,.24)
}
function primary(on){
 if(typeof online!=='undefined'&&online.mode==='guest'){netAction(0,on);return}
 if(phase==='serve'&&me===server){
  if(on){prep=true;tossForce=0}
  else if(prep){prep=false;toss()}
 }else{hold=on;if(on){left=.38;charge=.02}}
}
function secondary(on){
 if(typeof online!=='undefined'&&online.mode==='guest'){netAction(3,on);return}
 guard=on;
 if(!on)return;
 if(me.y){right=.29;act(me,'block',.38)}
 else if(phase==='live')dive(me,drop);
}
function controls(){
 left-=dt;setkey-=dt;right-=dt;
 if(prep)tossForce=cut(tossForce+dt*1.27);
 if(me.wind>0)me.wind=cut(me.wind+dt*1.63);
 if(hold||setting)charge=cut(charge+dt*1.88);
 else if(left<=0&&setkey<=0)charge=0;
 if(guard&&me.y){right=.14;act(me,'block',.21)}
 let dx=(keys.KeyD||keys.ArrowRight?1:0)-(keys.KeyA||keys.ArrowLeft?1:0)+dirX;
 let dz=(keys.KeyS||keys.ArrowDown?1:0)-(keys.KeyW||keys.ArrowUp?1:0)+dirZ;
 walk(me,dx,dz,keys.KeyR||me.dash>0,keys.ShiftLeft||keys.ShiftRight);
 if(phase!=='toss'&&phase!=='live'||me.cd>0)return;
 let k=me.dive>0?'dig':right>0&&me.y?'block':setting||setkey>0?'set':hold||left>0?me.y?'spike':'bump':'';
 if(!k||k!=='block'&&last===me&&age<.5||k==='spike'&&hold&&me.vy>1.5&&b.vy>0)return;
 let t=aim;
 if(autoTarget&&k!=='spike'&&k!=='block'&&phase==='live'&&plan?.r===me&&plan.target)t=plan.target;
 if(touch(me,k,t,charge,Math.sign(dx),-Math.sign(dz))){
 left=setkey=right=charge=0;hold=setting=guard=false;
 }
}
function spacing(){
 if(n<2)return;
 // Teammates yield to the active receiver. Vertical separation lets a jumper clear a diver.
 for(let i=0;i<players.length;i++)for(let j=i+1;j<players.length&&players[j].s===players[i].s;j++){
  let p=players[i],q=players[j];
  if(abs(p.x-q.x)>.93||abs(p.z-q.z)>.93||abs(p.y-q.y)>.98||p.dive>0||q.dive>0)continue;
  let d=dist(p,q);
  if(d>.92)continue;
  let priority=v=>human(v)||v===server&&phase!=='live'?0:(v===plan?.r||v.y) ? .1 : 1;
  let a=priority(p),b=priority(q),m=a+b||1;
  let k=min(.14,.92-d),x=k*(d?(p.x-q.x)/d:1),z=k*(d?(p.z-q.z)/d:0);
  p.x+=x*a/m;p.z=p.s*max(.25,p.s*(p.z+z*a/m));
  q.x-=x*b/m;q.z=q.s*max(.25,q.s*(q.z-z*b/m));
 }
}
function tick(){
 if(phase==='end'||phase==='menu')return;
 elapsed+=dt;clock+=dt;flash-=dt;
 if(phase==='point'){
  physics();for(let p of players)walk(p,0,0,false,false);
  if(clock>(wonSet?2.7:1.72)){
    if(wonGame){phase='end';return}
    if(wonSet){score=[0,0];serveSide=history.length%2?-1:1}
    setup();
  }return
 }
 if(phase==='live'&&!plan)planTeam();
 if(!auto){controls();if(typeof netRemoteControls==='function')netRemoteControls()}
 for(let p of players)if(!human(p)&&phase!=='point')ai(p);
 spacing();
 if(phase==='serve'){
  attach();if(clock>15&&human(server))finish(-serveSide,'Hết giờ phát bóng');
 }else if(phase!=='point'){
  physics();if(trail.length===0||dist(trail.at(-1),b)+abs(b.y-trail.at(-1).y)>.073){trail.push({...b});if(trail.length>14)trail.shift()}
 }
}


const canvas=document.querySelector('canvas'),c=canvas.getContext('2d',{alpha:false}),ink='#111e3a',blue='#1677ff',gold='#ffcf21',white='#ffffff',pink='#ff6495',green='#47ecad';
let time=0,scale=1,scene='home',previous='home',mx=0,my=0,touchUI=false;
let storeKey='vc.local.2';
try{let saved=JSON.parse(localStorage.getItem(storeKey)||'{}');Object.assign(settings,saved.settings);Object.assign(outfit,saved.outfit)}catch{}
function save(){try{localStorage.setItem(storeKey,JSON.stringify({outfit,settings}))}catch{}}
function resize(){
 scale=cut(min(innerWidth/1280,innerHeight/720)*(devicePixelRatio||1),.85,1.75);
 canvas.width=round(1280*scale);canvas.height=round(720*scale);c.setTransform(scale,0,0,scale,0,0);c.lineJoin=c.lineCap='round'
}
resize();window.addEventListener('resize',resize);
function fill(f,k,w=1){if(f){c.fillStyle=f;c.fill()}if(k&&w>0){c.strokeStyle=k;c.lineWidth=w;c.stroke()}}
function rect(x,y,w,h,f,r=0,k,sw=1){c.beginPath();c.roundRect(x,y,w,h,r);fill(f,k,sw)}
function oval(x,y,rx,ry,f,k,w=1,a=0){c.beginPath();c.ellipse(x,y,abs(rx),abs(ry),a,0,TAU);fill(f,k,w)}
function poly(points,f,k,w=1){c.beginPath();for(let p of points)c.lineTo(...p);if(f)c.closePath();fill(f,k,w)}
function line(x,y,X,Y,k,w){poly([[x,y],[X,Y]],null,k,w)}
function grad(x,y,X,Y,...colors){let g=c.createLinearGradient(x,y,X,Y);colors.forEach((v,i)=>g.addColorStop(i/(colors.length-1),v));return g}
function txt(t,x,y,size,f=ink,align='center',weight=900,stroke,width=0,family='"Segoe UI",Arial,sans-serif'){
 c.font=weight+' '+size+'px '+family;c.textAlign=align;c.textBaseline='middle';
 if(stroke){c.strokeStyle=stroke;c.lineWidth=width;c.strokeText(t,x,y)}
 c.fillStyle=f;c.fillText(t,x,y)
}
function tint(f,v){
 let n=parseInt(f.slice(1),16);return 'rgb('+[n>>16,n>>8&255,n&255].map(k=>cut(k+v,0,255)).join(',')+')'
}
function orb(x,y,r,f,edge=ink,w=.018,ry=r){
 let shade=grad(x-r*.35,y-ry,x+r*.25,y+ry,tint(f,24),f,tint(f,-11));shade.addColorStop(.765,f);shade.addColorStop(.77,tint(f,-29));shade.addColorStop(.96,tint(f,-17));
 oval(x,y,r,ry,shade,edge,w)
}
function volley(x,y,r,angle=0){
 c.save();c.translate(x,y);c.rotate(angle);c.scale(r,r);
 oval(0,0,1,1,'#fffde8',ink,.075);c.save();c.clip();
 for(let i=0;i<3;i++){
  c.beginPath();c.moveTo(-.03,0);c.bezierCurveTo(-.12,-.4,.26,-.88,.71,-.76);c.bezierCurveTo(1,-.59,1.08,-.19,1.04,.08);c.bezierCurveTo(.9,-.45,.29,-.36,-.03,0);fill('#145bfa','#142c70',.016);
  c.beginPath();c.moveTo(-.03,0);c.bezierCurveTo(.19,-.23,.7,-.65,1.04,.01);c.lineTo(.82,.7);c.bezierCurveTo(.89,.26,.38,.12,-.03,0);fill('#ffd513','#142c70',.016);
  c.beginPath();c.moveTo(-.03,0);c.bezierCurveTo(.4,-.02,.65,.64,.3,1.01);fill(null,'#192e65',.017);c.rotate(TAU/3)
 }
 let glow=c.createRadialGradient(-.31,-.4,.08,-.17,-.23,1.32);
 glow.addColorStop(0,'#ffffff65');glow.addColorStop(.52,'#ffffff00');glow.addColorStop(.73,'#0b1a6510');glow.addColorStop(.74,'#05124742');glow.addColorStop(1,'#17287588');
 oval(0,0,1,1,glow);c.restore();oval(0,0,1,1,null,ink,.049);c.restore()
}
const skins=['#ffd6b2','#ffbf91','#e49970','#ac694c','#ffe2cd','#86503c'],hairs=['#5b302e','#25263b','#ffbe34','#ff79a4','#54d6b3','#9050c7','#e95930','#4476c8','#ebedf8','#9b603d','#69cfee','#822947'],tops=['#32b8ff','#ff6651','#23c99a','#8f67f1','#ffbe19','#ed5798','#31466b','#45c8d5'];
function face(kit,yaw,el,big,blink){
 let cs=cos(yaw),sn=sin(yaw),h=hairs[kit.tone],skin=skins[kit.skin],style=kit.hair,w=.019;
 let back=cs<0, bald=style===7;
 const part=(x,y,z)=>[x*cs+z*sn,y*cos(el)+(z*cs-x*sn)*sin(el)];
 if(style===3||style===5){for(let j of [-1,1]){
 let [x,y]=part((style===3?.393:.36)*j,style===3?.056:-.295,-.2);orb(x,y,.188,h,ink,w,style===3?.37:.18)
 }}
 if(style===4){let [x,y]=part(0,-.50,-.16);orb(x,y,.2,h,ink,w,.21)}
 for(let j of [-1,1]){let [x,y]=part(.399*j,.05,.025);orb(x,y,.087,skin,ink,.017,.091);oval(x,y+.007,.04,.029,tint(skin,-38))}
 orb(0,0,.433,skin,ink,.024,.39);
 c.save();oval(0,0,.431,.39,null);c.clip();
 if(!bald){
  c.beginPath();c.moveTo(-.52,-.65);c.lineTo(.52,-.65);
  for(let j=100;j>=-100;j-=4){let x=j*.00448;
   let z=sqrt(max(0,1-(x/.45)**2));
   let y=.067-(cs>.05?.244*cs*z:.33*cs*z)+sin(el)*.23*z;
   c.lineTo(x,y)
  }
  c.closePath();fill(h);
  if(back){oval(0,-.115,.46,.43,h);oval(.11,-.24,.42,.4,tint(h,8))}
 }
 if(cs>-.16){
 for(let j of [-1,1]){
  let angle=yaw+j*.365;if(cos(angle)<.07)continue;
  let x=.433*sin(angle),y=.044+.35*cos(angle)*sin(el),q=cos(angle)*.46+.6;
  oval(x+.014*j,y+.072,.06*q,.019,'#db64587d');
  if(blink||kit.face===2&&j===1){
   poly([[x-.047*q,y+.01],[x,y-.018],[x+.047*q,y+.008]],null,ink,.017)
  }else{
   oval(x,y,.041*q,.057,ink);oval(x-.012*q,y-.026,.015*q,.015,white);
   if(big)oval(x+.01,y+.029,.012,.007,'#755047')
  }
  let tilt=kit.face===1?-.018:kit.face===2?.002:.021;
  line(x-.055*q*j,y-.079+tilt,x+.049*q*j,y-.079-tilt,ink,.021)
 }
 if(cs>.12){
 let x=.442*sn,y=.126+.33*cs*sin(el);
 c.beginPath();c.moveTo(x-.043,y);c.quadraticCurveTo(x,y+(kit.face===0?.008:.055),x+.043,y-.004);fill(null,ink,.014)
 }
 }
 c.restore();
 if(!bald){
 let count=style===2?11:9;
 let tufts=[];
 for(let i=0;i<count;i++){
 let a=yaw+TAU*i/count+.12,front=cos(a),x=.344*sin(a),y=-.228+.284*front*sin(el)-.093*max(0,front)+.015*sin(9*i);
 if(style===1)y-=.056;
 if(style===6)y+=sin(i*7)*.055;
 tufts.push({x,y,front,i});
 }
 tufts.sort((a,b)=>a.front-b.front);
 for(let {x,y,front,i} of tufts){
 let r=style===2?.106:style===1?.118:.141;
 if(style===6)r=.156;
 if(style===1&&front>.5)continue;
 c.save();c.translate(x,y);c.rotate(.22*sin(i*3)+x*.95);
 orb(0,0,r,tintHex(h,round(8*sin(i*23))),ink,.016,r*(style===2?1:1.09));c.restore()
 }
 oval(0,-.283,.338,.167,tint(h,8));
 if(style!==1){
 for(let i=-2;i<=2;i++){
 let x=i*.135,y=-.282+abs(i)*.022+sin(i*4+sn*2)*.022;
 c.save();c.translate(x,y);c.rotate(-.3+sn*.52+x*.75);
 let d=style===2?.111:.157;
 c.beginPath();c.moveTo(-.107,0);c.quadraticCurveTo(-.08,d,.044,d);c.quadraticCurveTo(.151,.012,.06,-.087);c.quadraticCurveTo(-.104,-.143,-.107,0);fill(tint(h,i%2?13:6));
 c.beginPath();c.moveTo(-.097,.016);c.quadraticCurveTo(-.065,d,.044,d);c.quadraticCurveTo(.109,.09,.105,.021);fill(null,tint(h,-21),.008);
 if(i<1)oval(-.029,-.035,.04,.013,'#ffffff35',null,0,-.38);c.restore()
 }}
 oval(-.096,-.384,.086,.013,'#ffffff2d',null,0,-.13);
 }
 if(kit.acc===1||kit.acc===2){
 let f=kit.acc===1?'#ff4c40':white;
 c.beginPath();c.moveTo(-.418,-.17);c.quadraticCurveTo(0,-.088+sin(el)*.49,.418,-.17);c.lineTo(.43,-.095);c.quadraticCurveTo(0,-.011+sin(el)*.49,-.43,-.095);c.closePath();fill(f,ink,.013);
 if(cs<.15){let [x,y]=part(0,-.108,-.397);poly([[x,y],[x+.18,y+.18],[x+.06,y+.16],[x,y+.23],[x-.04,y]],f,ink,.012);orb(x,y,.06,f)}
 }
}
function tintHex(f,k){let v=parseInt(f.slice(1),16);return '#'+[v>>16,v>>8&255,v&255].map(a=>cut(a+k,0,255).toString(16).padStart(2,'0')).join('')}
function avatar(p,u,v,S,yaw,el=0,hero=false,headOnly=false){
 let kit=p.kit,skin=skins[kit.skin],jer=tops[kit.top],cs=cos(yaw),sn=sin(yaw),lean=p.down>0?cut(p.down*4)*cut((.98-p.down)*7):0,run=cut(hypot(p.vx,p.vz)/4),hop=p.y>0,walkCycle=sin(p.step)*run,m=p.pose>0?p.motion:'',crouch=(!hop?.1*abs(walkCycle)+.17*p.wind+.12*cut(p.land*6):0)+(m==='bump'?.12:0);
 let pitch=lean*1.38,tilt=(hero?-.245:run*.075*sn+(m==='spike'?.15:0)),a=cos(pitch),d=sin(pitch);
 let front=cs>=0,torso=.81-crouch-lean*.45;
 let project=(x,h,z=0)=>{
  let y=(h-.81)*a-z*d+torso,z2=z*a+(h-.81)*d;
  return [x*cs+z2*sn,-y*cos(el)+(z2*cs-x*sn)*sin(el),z2*cs-x*sn+y*sin(el)]
 };
 c.save();c.translate(u,v);c.scale(S,S);c.rotate(tilt);
 let list=[],put=(at,job,offset=0)=>list.push({z:at[2]+offset,job});
 let head=project(0,1.495+.016*sin(time*3+p.ai),.005);
 if(!headOnly){
 for(let j of [-1,1]){
 let step=j*walkCycle,fling=hero?(j<0?.01:.4):hop?.16:.04;
 let hip=project(j*.102,.7),knee=project(j*(hero?.19:.125),.445+fling+.078*abs(step),.055+.17*step+(hero&&j===1?.25:0)),foot=project(j*(hero?.297:.149),.103+crouch+fling+.15*max(0,step),-.063-.21*step-(hop?.2:0));
 put(hip,()=>{
 function pipe(A,B,col,w){line(A[0],A[1],B[0],B[1],ink,w+.032);line(A[0],A[1],B[0],B[1],col,w)}
 pipe(hip,knee,skin,.136);pipe(knee,foot,'#e9efff',.127);
 orb(knee[0],knee[1],.085,'#293652',ink,.013,.073);
 orb(foot[0],foot[1],.11,'#243451',ink,.017,.09);line(foot[0]-.069,foot[1]+.049,foot[0]+.069,foot[1]+.049,white,.018)
 },-.3)
 }
 let body=project(0,.85);
 put(body,()=>{
 c.save();c.translate(body[0],body[1]);c.rotate(sn*pitch*.77);c.scale(.8+.2*abs(cs),1-lean*.2);
 rect(-.228,.04,.456,.245,ink,.047);line(0,.285,0,.19,'#435173',.015);
 let shirt=grad(-.22,0,.22,0,tint(jer,-42),jer,tint(jer,25),jer,tint(jer,-25));
 rect(-.226,-.282,.452,.462,shirt,.058,ink,.021);
 for(let j of [-1,1]){line(j*.189,-.093,j*.189,.151,kit.trim===1?gold:white,.026);line(j*.166,-.22,j*.093,-.227,white,.022)}
 if(kit.trim===2)for(let j=-2;j<=2;j++)line(j*.065,-.16,j*.065,.145,'#ffffff40',.021);
 poly([[-.097,-.26],[0,-.176],[.097,-.26]],null,ink,.03);
 if(abs(cs)>.35){c.scale(abs(cs),1);txt(kit.num,.013*sn,-.005,.19,ink,'center',900,null,0,'Arial Black,Arial,sans-serif')}
 c.restore()
 },.12);
 for(let j of [-1,1]){
 let x=.355*j,h=.865+.097*j*walkCycle,z=-.205*walkCycle*j;
 if(hop){h=1.12+.21*j;z=.09;x=j*.48}
 if(m==='bump'||m==='serve'||m==='dig'){x=.123*j;h=m==='dig'?1.87:.99;z=m==='dig'?.11:.62}
 if(m==='toss'||m==='set'){x=.24*j;h=1.888;z=.396}
 if(m==='block'){x=.26*j;h=2.04;z=.295}
 if(m==='spike'&&j<0){x=-.354;h=1.32+.76*cut(p.pose*3.3);z=.49}
 if(hero){x=j===1?.535:-.438;h=j===1?1.08:1.99;z=j===1?.012:.31}
 let hand=project(x,h,z);
 put(hand,()=>{let [x,y]=hand;orb(x,y,.119,skin,ink,.018);oval(x-.036,y-.057,.039,.018,'#ffffff52',null,0,-.4)},hero||m==='spike'||m==='block'?.45:0)
 }
 }
 put(head,()=>{c.save();c.translate(head[0],head[1]);c.rotate(.095*sn+.049*sin(time*2)*(hero?1:0));face(kit,yaw,el-pitch*.3,S>75,(time+p.ai*.67)%4.42<.105);c.restore()},.05);
 list.sort((a,b)=>a.z-b.z).forEach(v=>v.job());c.restore();
}
function mannequin(kit){return {kit,ai:0,down:0,vx:0,vz:0,pose:0,y:0,step:0,wind:0,land:0}}


const arenas=['Nhà thi đấu','Bãi biển','Sân trường','Hoàng hôn','Sân thượng','Đêm neon'];
let cam=null;
function camera(dt){
 let mode=me.s<0?1:settings.view,far=mode===1,high=mode===2,close=mode===3;
 let x=far?0:cut(me.x*(close?.65:.4)+b.x*.225,-W,W);
 let z=far?L+11:high?L+6.6:max(L+3.92,me.z+(close?6.48:8.45),b.z+6.7);
 let y=far?10.9:high?14.9:close?5.58:7.6;
 let f=(high?972:far?965:close?778:842)*zoom;
 let top=atan2(y-max(2.6,b.y+.56),max(1,z-(b.y>2.6?b.z:-L))),low=atan2(y,z-max(me.z+.64,far?L+.51:-10));
 let a=(top+low)/2;
 f=min(f,288/Math.tan(max(.01,(low-top)/2)));
 let t=cam?1-exp(-dt*8):1;
 if(!cam)cam={x,y,z,a,f};
 for(let k of ['x','y','z','a','f'])cam[k]+=({x,y,z,a,f}[k]-cam[k])*t;
 cam.ca=cos(cam.a);cam.sa=sin(cam.a);
 if(rawAim&&!fixedAim){
  let r=(rawAim.y-360)/cam.f,d=cam.y/max(.05,cam.sa+r*cam.ca);
  aim=pos(cut(cam.x+(rawAim.x-640)*d/cam.f,-W-2,W+2),cut(cam.z-d*(cam.ca-r*cam.sa),-L-2,L+2));
 }
 if(autoTarget&&!fixedAim&&plan?.r===me&&plan.target)aim={...plan.target};
 if(autoTarget&&!fixedAim&&phase==='live'&&plan?.r!==me)aim=pos(0,-me.s*L*.68);
}
function P(x,y,z){
 let h=cam.y-y,d=cam.z-z,k=cam.f/max(.12,d*cam.ca+h*cam.sa);
 return [640+(x-cam.x)*k,360+(h*cam.ca-d*cam.sa)*k,k]
}
function floorBox(x,z,X,Z,f){poly([P(x,0,z),P(X,0,z),P(X,0,Z),P(x,0,Z)],f)}
function stroke3(x,y,z,X,Y,Z,f,w){let p=P(x,y,z),q=P(X,Y,Z);line(p[0],p[1],q[0],q[1],f,max(.55,w*(p[2]+q[2])*.5))}
function ring(x,z,r,f,w=.04,y=.01,beg=0,end=TAU){
 let arr=[];for(let i=0;i<=48;i++){let a=beg+(end-beg)*i/48;arr.push(P(x+r*cos(a),y,z+r*sin(a)))}
 poly(arr,null,f,max(1,w*P(x,y,z)[2]))
}
function shadow(x,z,r,color){
 let [u,v,s]=P(x,.015,z);oval(u,v,s*r,s*r*cut((cam.y*s)/cam.f,.17,.96),color)
}
function decor(){
 let a=settings.arena,sky=['#111c42','#5fd8ff','#77caff','#fc745e','#817ffb','#260f50'][a],night=!a||a===5;
 let Y=P(0,0,-L-6)[1],horizon=360-cam.f*cam.sa/cam.ca;
 rect(0,0,1280,720,grad(0,0,0,max(60,Y),sky,night?'#344a84':a===3?'#ffdf7e':'#ecfdff'));
 if(night){
 for(let j=0;j<12;j++){
 let y=Y-48-j*18;
 rect(0,y,1280,17,j%3?'#1c2445':'#313b5b');
 for(let i=0;i<87;i++){
 let x=i*15+(j%2)*6-(cam.x*17)%15,t=i*11+j*15+round(sin(j*i)*119);
 let col=['#405585','#47558a','#3b485d','#84587c','#314770','#446993','#415171','#7f7649'][abs(t)%8];
 rect(x,y+4,8,12,col,3);
 if(t%17===1)line(x+6,y+1,x+9,y+8,j%2?'#fe8ce9':'#58ffe5',2.6)
 }}
 for(let i=0;i<7;i++){
 let x=i*225-60-cam.x*22;rect(x,13,113,8,'#ffffff80',4);
 let g=c.createRadialGradient(x+56,24,0,x+56,24,116);g.addColorStop(0,'#c9eeff61');g.addColorStop(1,'#65bfff00');oval(x+56,24,116,116,g);
 }
 }else{
 oval(970-cam.x*22,Y-131,51,51,'#fff9c0');
 for(let i=0;i<6;i++){let x=i*293-140-cam.x*19,y=Y-135+sin(i*6.99)*43;for(let j=-2;j<=2;j++)oval(x+j*36,y-17*cos(j),45,23+9*cos(j),'#ffffffb0')}
 if(a===1||a===3){
 rect(0,Y-88,1280,118,grad(0,Y-88,0,Y,a===1?'#147fd0':'#bc6783','#5de8f0'));
 for(let i=0;i<50;i++){let x=(i*415+sin(time)*8)%1280;rect(x,Y-84+(i*23)%78,12+i%35,2,'#ffffff84')}
 for(let x of [101,1175]){
 let u=x-cam.x*24;line(u,Y,u-27,Y-152,'#915639',15);
 for(let j=-2;j<=2;j++){c.save();c.translate(u-28,Y-150);c.rotate(j*.78);oval(0,-46,16,69,'#25986c');c.restore()}
 }
 }else{
 for(let i=-2;i<21;i++){let x=i*81-cam.x*19,h=48+71*(.99+sin(i*13.764));rect(x,Y-h,79,h,a===2?'#aabdd6':'#5e6cad');for(let j=1;j<h/20;j++)for(let k=0;k<4;k++)rect(x+8+17*k,Y-j*20,10,11,(j+k)%5?'#384e8480':'#fff0a9')}
 if(a===2)for(let i=0;i<21;i++)oval(i*73-cam.x*12,Y-32,42,45+19*sin(i*5),'#47986e')
 }}
 let floor=['#1cb5c3','#f8d794','#51b899','#e89a75','#638cc9','#41347e'][a];
 rect(0,Y-1,1280,780,grad(0,Y,0,720,tint(floor,-27),floor,tint(floor,18)));
 for(let i=0;i<26;i++)stroke3(i-13,.01,-L-6,i-13,.01,cam.z-.1,'#ffffff0e',.019);
 let edge=night?(a===5?'#ae33e8':'#09796b'):a===1?'#1a91ba':'#344985';
 for(let i=-4;i<=4;i++){
 let x=i*4.8,z=-L-5.88;
 poly([P(x,0,z),P(x,1.1,z),P(x+4.8,1.1,z),P(x+4.8,0,z)],edge);
 let [u,v,k]=P(x+2.4,.55,z);
 if(i%2)txt('VOLLEY CLUB',u,v,k*.42,white,'center',900);
 else for(let j=-2;j<=2;j++)poly([[u+k*(j*.9-.27),v-k*.34],[u+k*(j*.9+.08),v],[u+k*(j*.9-.27),v+k*.34]],null,j%2?'#a2ffbc':'#ffffffaa',k*.2);
 }
}
function court(){
 decor();let a=settings.arena,tone=['#ffa237','#ffb544','#ef835d','#f87752','#51cdd0','#bc5dfb'][a];
 floorBox(-W,-L,W,L,grad(0,120,0,730,tint(tone,-8),tint(tone,18),tone));
 for(let i=0;i<16;i+=2)floorBox(-W,-L+i*L/8,W,-L+(i+1)*L/8,'#ffffff0b');
 for(let j of [-1,1]){
 floorBox(j*W-.043,-L,j*W+.043,L,white);
 floorBox(-W,j*L-.043,W,j*L+.043,white);
 floorBox(-W,j*.36*L-.031,W,j*.36*L+.031,white);
 for(let k=0;k<6;k++)for(let s of [-1,1])floorBox(s*(W+.15+k*.37),j*.36*L-.02,s*(W+.36+k*.37),j*.36*L+.02,white)
 }
 floorBox(-W,-.035,W,.035,white);
 if(phase==='serve'&&server===me){
 floorBox(-W,L+.1,W,L+3,'#ffffad36');for(let j of [-1,1])floorBox(j*W-.026,L,j*W+.026,L+3,white);floorBox(-W,L+2.95,W,L+3,white)
 }
 for(let p of players){
 shadow(p.x,p.z,.36,'#4f293d50');shadow(p.x,p.z,.255,'#35133936')
 if(p===me){
 ring(p.x,p.z,.695,ink,.147);ring(p.x,p.z,.695,'#24eaff',.092);
 ring(p.x,p.z,.84,'#121a4e77',.065);ring(p.x,p.z,.84,'#65ff9e',.055,.013,-PI/2,-PI/2+TAU*p.st)
 }else if(plan?.r===p&&p.s>0)ring(p.x,p.z,.52,'#eeff9d',.071)
 }
 if(phase==='live'||phase==='toss'){
 shadow(drop.x,drop.z,.52,'#ceff7040');ring(drop.x,drop.z,.57,ink,.089);ring(drop.x,drop.z,.57,'#8eff45',.06);ring(drop.x,drop.z,.29+.13*cos(time*9),white,.044)
 }
 if(phase!=='point'&&phase!=='end'){
 ring(aim.x,aim.z,.42,ink,.106);ring(aim.x,aim.z,.42,'#ff4e99',.073);ring(aim.x,aim.z,.16,white,.052);
 for(let j of [-1,1]){stroke3(aim.x+.36*j,.02,aim.z,aim.x+.58*j,.02,aim.z,pink,.065);stroke3(aim.x,.02,aim.z+.36*j,aim.x,.02,aim.z+.58*j,pink,.065)}
 }
 shadow(b.x,b.z,.231,'#211a4077');
}
function net(){
 let dark='#162035b5';
 for(let x=-W;x<W;x+=.18)stroke3(x,1.3,0,x,NET,0,dark,.012);
 for(let i=0;i<7;i++)stroke3(-W,NET-i*.179,0,W,NET-i*.179,0,dark,.012);
 stroke3(-W-.24,NET,0,W+.24,NET,0,white,.077);
 stroke3(-W-.24,1.3,0,W+.24,1.3,0,white,.036);
 for(let s of [-1,1]){
 let x=s*(W+.19);
 stroke3(x,0,0,x,NET+.13,0,'#1d4487',.213);stroke3(x,0,0,x,NET+.13,0,'#256bf7',.14);
 stroke3(x,NET-.29,0,x,NET+.14,0,white,.158);
 for(let i=0;i<8;i++)stroke3(W*s,NET+i*.124,0,W*s,NET+(i+1)*.124,0,i%2?white:'#ff304a',.04)
 }
}
function displayPlayer(p){
 let [u,v,s]=P(p.x,p.y,p.z),el=atan2(cam.y-p.y-1,cam.z-p.z),yaw=p.yaw-atan2(cam.x-p.x,cam.z-p.z);
 avatar(p,u,v,s*1.03,yaw,el);
}
function drawBall(){
 let [u,v,s]=P(b.x,b.y,b.z),r=s*R;
 if(phase==='live'||phase==='toss'){
 for(let i=1;i<trail.length;i++){
  let q=trail[i-1],t=trail[i],k=i/trail.length;
  c.globalAlpha=k*.64;poly([P(q.x,q.y,q.z),P(t.x,t.y,t.z)],null,fx[0]?.color||white,k*r*1.62)
 }c.globalAlpha=1;
 }
 if(phase==='serve'&&server===me){
 for(let t=.05;t<.69;t+=.05){let [x,y,k]=P(b.x+.34*me.s*t,b.y+(9.25+tossForce*1.82)*t-g*t*t/2,b.z-.31*me.s*t);oval(x,y,k*.035,k*.035,white)}
 }
 oval(u,v,r+2.1,r+2.1,white);volley(u,v,r,spin);
 if(flash>0&&fx.length){
 let q=fx[0],[x,y,k]=P(q.x,q.y,q.z),t=1-flash/.34;
 c.globalAlpha=1-t;oval(x,y,k*t*1.18,k*t*1.18,null,white,k*.04);
 for(let j=0;j<11;j++){let a=TAU*j/11,m=k*t*(j%2?1.34:1.58);line(x+.71*m*cos(a),y+.71*m*sin(a),x+m*cos(a),y+m*sin(a),white,k*.047)}
 c.globalAlpha=1;
 if(q.label){let sz=cut(k*.53,20,41);txt(q.label,u+r+sz*.83,v-r-sz*.42,sz,white,'center',900,ink,sz*.19)}
 }
}
function frameScene(delta){
 camera(delta);court();
 let sorted=[{z:0,draw:net},...players.map(p=>({z:p.z,draw:()=>displayPlayer(p)}))];
 sorted.sort((a,b)=>a.z-b.z).forEach(o=>o.draw());
 drawBall();
 for(let p of players)if(p!==me&&(p.s===me.s||p.online)&&phase!=='point'){
 let [x,y,s]=P(p.x,p.y+2.13,p.z);
 if(dist(p,me)<1.25||hypot(x-P(b.x,b.y,b.z)[0],y-P(b.x,b.y,b.z)[1])<56||y<105)continue;
 rect(x-39,y-11,78,22,'#ffffffdf',12);oval(x-28,y,10,10,green);txt(p.kit.num,x-28,y,11);txt(p.name+(p.online?'':' CPU'),x+9,y,11)
 }
}


let buttons=[],draft,undo=[],section=0,rotation=0,turning=false,dragHead=null,statsOpen=false;
function zone(x,y,w,h,fn,name){
 let over=mx>x&&mx<x+w&&my>y&&my<y+h;buttons.push({x,y,w,h,fn,name,over});return over
}
function icon(type,x,y,r,f){
 c.save();c.translate(x,y);c.scale(r,r);
 if(type==='play'){poly([[-.53,-.85],[.82,0],[-.53,.85]],f,f,.19)}
 if(type==='jersey'){poly([[-.35,-.78],[-.96,-.41],[-.68,.06],[-.51,-.05],[-.51,.79],[.51,.79],[.51,-.05],[.68,.06],[.96,-.41],[.35,-.78],[0,-.56]],null,f,.17)}
 if(type==='help'){oval(0,0,.88,.88,null,f,.15);txt('?',0,-.02,1.41,f)}
 if(type==='sound'){
 poly([[-.79,-.22],[-.47,-.22],[-.03,-.63],[-.03,.63],[-.47,.22],[-.79,.22]],f,f,.13);
 if(settings.mute){line(.32,-.22,.77,.22,f,.14);line(.32,.22,.77,-.22,f,.14)}
 else for(let j of [.46,.81]){c.beginPath();c.arc(-.06,0,j,-.72,.72);fill(null,f,.13)}
 }
 if(type==='screen')for(let i of [-1,1])for(let j of [-1,1])poly([[.33*i,.72*j],[.72*i,.72*j],[.72*i,.33*j]],null,f,.16);
 if(type==='pause')for(let j of [-1,1])line(.29*j,-.5,.29*j,.5,f,.28);
 c.restore()
}
function btn(x,y,w,h,t,fn,bg=white,fg=ink,sz=23,ico=''){
 let over=zone(x,y,w,h,fn,t||ico);
 y-=over?3:0;let r=min(21,h*.45);
 rect(x,y+5,w,h,ink,r,ink,3);rect(x,y,w,h,over? tint(bg,20):bg,r,ink,3);
 if(ico){icon(ico,x+(t?35:w/2),y+h/2,sz*.8,fg)}
 if(t)txt(t,x+w/2+(ico?16:0),y+h*.48,sz,fg);
}
function topButtons(){
 btn(1117,27,56,53,'',()=>{settings.mute=!settings.mute;save();sound('ui')},white,ink,27,'sound');
 if(document.fullscreenEnabled)btn(1191,27,56,53,'',()=>{(document.fullscreenElement?document.exitFullscreen():document.documentElement.requestFullscreen()).catch(()=>{})},white,ink,25,'screen')
}
let dots;
function backdrop(){
 rect(0,0,1280,720,grad(0,0,980,720,'#ffed61','#ffda16','#ffac19'));
 if(!dots){let t=document.createElement('canvas');t.width=t.height=18;let d=t.getContext('2d');d.fillStyle='#ffffff47';d.beginPath();d.arc(5,5,2.4,0,TAU);d.fill();dots=c.createPattern(t,'repeat')}
 poly([[0,0],[0,406],[405,0]],dots);
 c.beginPath();c.moveTo(1150,-40);c.bezierCurveTo(1240,292,979,608,385,734);c.lineTo(1300,760);c.lineTo(1300,-50);fill('#ff8b1a');
 c.beginPath();c.moveTo(1310,230);c.quadraticCurveTo(1040,655,410,750);c.lineTo(1310,769);fill('#1372ff',white,12);
 poly([[1280,330],[810,720],[1280,720]],dots);
 oval(912,347,298,298,'#ffb62880','#fff7b5',4);
 oval(912,347,313,313,null,'#fffff88c',2);
 c.save();c.translate(914,343);c.rotate(-.32);
 for(let i of [-1,1])for(let j=0;j<3;j++)rect(i<0?-399+j*24:259+j*18,41*i+j*32,152-j*35,11-j*3,'#fff6b9b3',8);
 c.restore()
}
function logo(){
 c.save();c.translate(338,220);c.rotate(-.07);c.transform(1,0,-.11,1,0,0);
 function word(t,x,y,sz,color){
 let family='"Arial Black","Segoe UI",sans-serif';c.letterSpacing='-5px';
 txt(t,x,y+10,sz,ink,'center',1000,ink,19,family);
 txt(t,x,y,sz,color,'center',1000,ink,18,family);txt(t,x,y,sz,color,'center',1000,color,3,family);c.letterSpacing='0px'
 }
 word('VOLLEY',0,-55,116,white);word('CLUB',-2,54,127,'#31baff');c.restore()
}
function home(){
 backdrop();logo();topButtons();
 let lift=sin(time*2.45)*12;
 oval(906,642,144+lift,18,'#0b236657');avatar(mannequin(outfit),979,578+lift,203,-.27,.025,true);
 volley(735,130+8*cos(time*2.45),83,time*.78);
 btn(114,388,453,88,'Vào sân',()=>scene='setup',blue,white,38,'play');
 btn(114,504,218,70,'Locker',openLocker,white,ink,26,'jersey');
 btn(349,504,218,70,'Cách chơi',()=>{previous=scene;scene='help'},white,ink,23,'help');
 btn(114,595,453,65,'Multiplayer',netOpen,'#142c59',white,27)
}
function panel(x,y,w,h){rect(x,y+8,w,h,ink,32);rect(x,y,w,h,'#f6faff',32,ink,4)}
function start(){if(online.mode==='guest'){netOpen();return}if(online.mode==='host'){netStart();return}save();scene='match';cam=null;statsOpen=false;newMatch()}
function choose(x,y,w,h,t,yes,fn){let over=zone(x,y,w,h,fn,t);
 rect(x,y,w,h,yes?blue:over?'#daecff':white,14,yes?ink:'#d2dbec',yes?2.6:2);txt(t,x+w/2,y+h*.47,22,yes?white:ink)
}
function setupScreen(){
 backdrop();panel(177,35,926,636);txt('Tùy chọn trận đấu',232,92,39,ink,'left');
 let row=(y,label,items,key,cols=items.length)=>{
 txt(label,232,y+23,22,ink,'left');items.forEach((v,i)=>{
  let w=611/cols;choose(443+(i%cols)*w,y+floor(i/cols)*62,w-10,51,v,
  key==='n'?settings.n===i+1:key==='long'?+settings.long===i:settings[key]===i,()=>{settings[key]=key==='n'?i+1:key==='long'?!!i:i;save()})})};
 row(159,'Đội hình',['1v1','2v2','3v3','4v4'],'n');
 row(236,'Độ khó NPC',['Dễ','Vừa','Khó'],'level');
 row(313,'Sân đấu',arenas,'arena',3);
 row(450,'Thể thức',['Nhanh · 5 điểm','3 hiệp · 14 điểm'],'long');
 txt(settings.long?'Thắng 2 hiệp. Từ 13 đều, cần dẫn 2 điểm.':'Ai đạt 5 điểm trước sẽ thắng trận.',442,529,17,'#49607a','left',700);
 btn(231,572,224,60,'Quay lại',()=>scene='home');btn(657,572,384,60,'Bắt đầu '+settings.n+'v'+settings.n,start,blue,white,27,'play')
}
function help(){
 backdrop();panel(124,34,1032,642);txt('Cách chơi',184,91,42,ink,'left');
 const rows=[
 ['W A S D','Di chuyển'],['Shift','Di chuyển ngang, hướng về đích'],['R / nhấn đúp','Chạy nước rút'],['Space','Giữ lấy đà, thả để nhảy'],['Rê chuột','Chọn đích đến của bóng'],['Chuột trái / J','Đỡ bóng hoặc đập khi trên không'],
 ['E','Giữ để chuyền hai'],['Chuột phải / K','Lao cứu bóng hoặc nhảy chắn'],['A / D khi đập','Tạo độ xoáy ngang'],['Q  /  M','Ngắm tự động / khóa đích'],['C  /  lăn chuột','Đổi góc nhìn / thu phóng'],['Tab  /  Esc','Thống kê / tạm dừng']];
 rows.forEach(([k,v],i)=>{let x=i<6?180:653,y=158+i%6*53;rect(x,y-19,144,39,'#dfebff',10);txt(k,x+72,y-1,17,blue);txt(v,x+159,y-1,17,ink,'left',700)});
 rect(178,471,924,88,'#ffec97',17);txt('Phát bóng',199,498,21,ink,'left');txt('Giữ chuột trái rồi thả để tung. Giữ lại khi bóng rơi xuống để đánh.',332,498,19,ink,'left',700);
 txt('Vòng hồng là đích ngắm. Chạy tới vòng xanh lá để đón bóng. Mỗi đội có tối đa ba chạm.',199,532,18,ink,'left',700);
 btn(469,584,342,57,'Đã hiểu',()=>scene=previous,blue,white)
}
function openLocker(){scene='locker';draft={...outfit};undo=[];section=0;turning=false;rotation=0}
function change(k,v){undo.push({...draft});draft[k]=v}
function locker(){
 rect(0,0,1280,720,'#eaf1ff');rect(0,0,184,720,blue);txt('Locker',92,60,36,white);
 let tabs=['Kiểu tóc','Khuôn mặt','Trang phục','Phụ kiện'];
 tabs.forEach((t,i)=>{let y=145+i*86;if(zone(12,y,160,66,()=>section=i,t)||section===i)rect(12,y,160,66,section===i?white:'#ffffff36',18);txt(t,92,y+31,21,section===i?blue:white)});
 if(turning)rotation+=.014;
 oval(442,548,176,25,'#b4c6df');oval(442,545,132,14,'#1c3258');
 avatar(mannequin(draft),442,544,214,rotation,.025);
 btn(243,37,182,50,turning?'Dừng xoay':'Tự xoay',()=>turning=!turning,white,blue,19);
 btn(448,37,182,50,'Xoay 45°',()=>rotation+=PI/4,white,blue,19);
 btn(225,603,139,52,'Hoàn tác',()=>{if(undo.length)draft=undo.pop()},white,ink,18);
 btn(379,603,139,52,'Ngẫu nhiên',()=>{undo.push({...draft});for(let [k,count]of Object.entries({hair:8,tone:12,skin:6,face:3,top:8,trim:3,acc:3}))draft[k]=floor(rand()*count)},white,ink,18);
 btn(533,603,139,52,'Đặt lại',()=>{undo.push({...draft});draft={...outfit}},white,ink,18);
 rect(702,30,541,534,gold,34,ink,3);txt(tabs[section],745,78,32,ink,'left');
 function samples(k,count,y,cols){
 for(let i=0;i<count;i++){
 let w=456/cols,x=744+i%cols*w,v=y+floor(i/cols)*117;
 let over=zone(x,v,w-10,104,()=>change(k,i),k+i);
 rect(x,v,w-10,104,over?'#dff1ff':white,17,draft[k]===i?blue:'#e2a528',draft[k]===i?5:2);
 avatar(mannequin({...draft,[k]:i}),x+w/2-5,v+199,96,0,0,false,true)
 }}
 function colors(k,data,y,cols){
 data.forEach((col,i)=>{
 let w=458/cols,x=746+i%cols*w,v=y+floor(i/cols)*72;
 let over=zone(x,v,w-16,57,()=>change(k,i),k+i);
 rect(x,v,w-16,57,col,14,draft[k]===i?blue:over?ink:white,5);
 if(draft[k]===i)poly([[x+19,v+28],[x+27,v+36],[x+43,v+18]],null,white,5)
 })}
 if(section===0){samples('hair',8,121,4);txt('Màu tóc',744,379,23,ink,'left');colors('tone',hairs,408,6)}
 if(section===1){samples('face',3,123,3);txt('Màu da',744,280,24,ink,'left');colors('skin',skins,318,3)}
 if(section===2){
 colors('top',tops,127,4);txt('Họa tiết',745,305,23,ink,'left');['Viền trắng','Viền vàng','Sọc dọc'].forEach((t,i)=>choose(744+i*154,338,143,55,t,draft.trim===i,()=>change('trim',i)));
 txt('Số áo',745,468,24,ink,'left');
 btn(899,441,59,53,'−',()=>change('num',(draft.num+97)%99+1));txt(draft.num,1018,468,32);btn(1082,441,60,53,'+',()=>change('num',draft.num%99+1))
 }
 if(section===3){samples('acc',3,125,3);['Không','Băng đỏ','Băng trắng'].forEach((t,i)=>txt(t,815+i*152,265,19))}
 btn(706,600,161,60,'Thoát',()=>scene='home','#ff644d',white);btn(883,600,354,60,'Lưu và thoát',()=>{outfit={...draft};save();scene='home'},gold)
}


let stick=null;
function pause(){if(online.mode){netRelease();return}clearInput();statsOpen=false;stick=null;scene='pause'}
function scoreLine(){
 rect(445,11,390,56,white,29,ink,3);
 for(let i of [0,1]){
  let x=i?730:450;
  rect(x,16,100,46,i?pink:green,23);txt(i?'Khách':'Chủ nhà',x+50,38,19);
  if(serveSide===(i?-1:1))volley(i?838:442,39,13,.25)
 }
 rect(550,12,180,77,white,21);txt(score[0]+'  –  '+score[1],640,37,31);
 let hi=min(3,history.length+1-(wonSet?1:0));
 txt('Hiệp '+hi+'   ·   '+(settings.long?sets[0]+' – '+sets[1]:'5 điểm'),640,71,16);
 if(settings.long&&min(...score)>=13&&!wonSet)txt(score[0]===score[1]?'HÒA ĐIỂM':'LỢI ĐIỂM',640,112,18,gold,'center',900,ink,5)
}
function banner(t,y,bg=ink,fg=white,w=460){rect(640-w/2,y-23,w,46,bg,20);txt(t,640,y-2,20,fg)}
function hud(){
 scoreLine();
 btn(1200,22,54,48,'',()=>online.mode?netOpen():pause(),white,ink,25,'pause');
 if(!touchUI){
 let labels=[['Di chuyển','WASD'],['Đỡ / đập','Trái'],['Chuyền hai','E'],['Cứu / chắn','Phải'],['Nhảy','Space'],['Chạy','R'],['Góc nhìn','C'],['Thống kê','Tab']];
 labels.forEach(([t,k],i)=>{let y=445+i*32;txt(t,1184,y,15,white,'right',800,ink,3.8);rect(1193,y-12,67,25,'#ffffffed',9);txt(k,1226,y,15)})
 }else{
 let sx=stick?.x??132,sy=stick?.y??570;
 oval(sx,sy,91,91,'#12214558',white,2);oval(sx+dirX*54,sy+dirZ*54,33,33,'#ffffffdc');
 for(let [x,y,r,label]of touchKeys){oval(x,y,r,'#132448b8',white,3);txt(label,x,y,20,white)}
 }
 if(phase==='serve'){
  if(server===me)banner((prep?'Thả để tung bóng':touchUI?'Giữ Đánh để tung bóng':'Giữ chuột trái để tung bóng')+'    ·    '+Math.ceil(15-clock)+'s',126,'#132142ed');
  else banner(server.name+' phát bóng',128,'#112647d9',white,274);
 }else if(phase==='toss'&&server===me){
  banner(touchUI?'Giữ Đánh khi bóng rơi':'Giữ chuột trái lần nữa để phát',124,'#112647df',white,405)
 }else if(phase==='point'){
 rect(0,0,1280,720,'#09132c26');
 txt(wonSet?'KẾT THÚC HIỆP':winner===1?'CHỦ NHÀ +1':'ĐỘI KHÁCH +1',640,277,55,winner===1?green:pink,'center',900,ink,10);
 banner(reason,343,white,ink,310)
 }else if(phase==='live'&&plan?.r===me){
 let label=plan.smash?'Nhảy và đập bóng':plan.count===2?'Chuyền hai':'Đến vòng xanh để đỡ bóng';
 banner(label,665,'#132344d9',white,348)
 }
 if(prep||hold||setting||me.wind>0){
 let k=prep?tossForce:me.wind>0?me.wind:charge;
 rect(515,695,250,13,ink,7);rect(518,698,244*k,7,k>.82?gold:green,4)
 }
 if(fixedAim)txt('Đã khóa đích',25,48,18,white,'left',800,ink,4);
 if(statsOpen||keys.Tab)statistics(false)
}
function statistics(ended){
 let w=920,H=290+players.length*36,x=180,y=(720-H)*.5;
 rect(0,0,1280,720,'#0f213699');panel(x,y,w,H);
 txt(ended?(sets[idx(me.s)]>sets[1-idx(me.s)]?'Chiến thắng!':'Đội đối phương thắng'):'Thống kê trận đấu',x+48,y+51,35,ink,'left');
 txt(history.concat(!ended&&!wonSet?[score]:[]).map(a=>a.join(' – ')).join('    /    '),1052,y+51,27,blue,'right');
 let labels=['Điểm','Đập','Chắn','Đỡ','Chuyền','Kiến tạo','Ace','Cứu'];
 labels.forEach((t,i)=>txt(t,430+i*84,y+112,16));
 players.forEach((p,j)=>{
 let v=y+150+j*36;rect(213,v-16,854,33,p.s===1?'#d6f9ed':'#ffe1ea',7);
 txt('#'+p.kit.num+'   '+p.name,233,v,18,ink,'left',p===me?900:700);
 p.stats.forEach((a,i)=>txt(a,430+i*84,v,18))
 });
 if(ended){btn(335,y+H-91,285,57,'Về menu',exitGame);btn(656,y+H-91,285,57,'Chơi lại',start,blue,white)}
 else txt('Thả Tab để trở về trận đấu',640,y+H-62,18)
}
function exitGame(){if(online.mode||online.peer)netLeave(false);clearInput();phase='menu';scene='home';save()}
function paused(){
 rect(0,0,1280,720,'#0d173b88');panel(420,88,440,538);
 txt('Tạm dừng',640,151,40);
 btn(473,207,334,60,'Tiếp tục',()=>scene='match',blue,white,26,'play');
 btn(473,288,334,57,'Cách chơi',()=>{previous='pause';scene='help'},white,ink,23,'help');
 btn(473,366,334,57,settings.mute?'Bật âm thanh':'Tắt âm thanh',()=>{settings.mute=!settings.mute;save()},white,ink,22,'sound');
 btn(473,444,334,57,'Chơi lại',start);btn(473,522,334,57,'Về menu',exitGame,'#ff705d',white)
}


let audio;
function enableAudio(){
 try{if(!audio)audio=new AudioContext();if(audio.state==='suspended')audio.resume()}catch{}
}
function sound(t){
 if(!audio||settings.mute||auto)return;
 function play(start,end,len,vol,type='sine',delay=0){
 let o=audio.createOscillator(),gain=audio.createGain(),now=audio.currentTime+delay;
 o.type=type;o.frequency.setValueAtTime(start,now);o.frequency.exponentialRampToValueAtTime(end,now+len);
 gain.gain.setValueAtTime(.0001,now);gain.gain.exponentialRampToValueAtTime(vol,now+.006);gain.gain.exponentialRampToValueAtTime(.0001,now+len);
 o.connect(gain);gain.connect(audio.destination);o.start(now);o.stop(now+len+.02)
 }
 if(t==='jump')play(230,501,.18,.045);
 else if(t==='ready')play(1240,1560,.24,.046);
 else if(t==='ui')play(568,914,.1,.077);
 else if(t==='win'||t==='lose')(t==='win'?[523,659,784]:[493,392,330]).forEach((v,i)=>play(v,v,.31,.084,'triangle',.095*i));
 else{
 let hard=t==='spike'||t==='block';
 play(hard?250:346,t==='net'?53:91,.20,hard?.33:.16,'triangle');
 play(hard?1250:600,120,.065,hard?.07:.045,'square')
 }
}
const touchKeys=[[1156,587,72,'Đánh'],[1005,616,53,'Nhảy'],[1040,485,52,'Chuyền'],[1181,428,55,'Cứu']];
const active=new Map();
function coords(e){
 let r=canvas.getBoundingClientRect();
 mx=(e.clientX-r.left)*1280/r.width;my=(e.clientY-r.top)*720/r.height
}
function useAim(){
 if(!fixedAim){rawAim={x:mx,y:my};autoTarget=false}
}
function gameButton(k,on){
 if(online.mode==='guest'){netAction(k,on);return}
 if(k===0)primary(on);
 else if(k===1){if(on&&!me.y&&me.down<=0)me.wind=.001;else if(!on&&me.wind>0)jump(me,me.wind)}
 else if(k===2){setting=on;if(on){setkey=.42;charge=.03}}
 else if(k===3)secondary(on)
}
canvas.oncontextmenu=e=>e.preventDefault();
canvas.onpointerdown=e=>{
 e.preventDefault();canvas.focus();enableAudio();coords(e);touchUI=e.pointerType==='touch';
 canvas.setPointerCapture(e.pointerId);
 for(let el of [...buttons].reverse())if(mx>el.x&&mx<el.x+el.w&&my>el.y&&my<el.y+el.h){
 sound('ui');el.fn();buttons=[];return
 }
 if(scene==='locker'&&mx>192&&mx<685){turning=false;dragHead=mx;return}
 if(scene!=='match')return;
 if(touchUI){
 let k=touchKeys.findIndex(([x,y,r])=>hypot(mx-x,my-y)<r+10);
 if(k!==-1){gameButton(k,true);active.set(e.pointerId,k)}
 else if(mx<450&&my>321){stick={id:e.pointerId,x:mx,y:my}}
 else useAim();
 }else{
 if(e.button===0)primary(true);
 if(e.button===2)secondary(true)
 }
};
canvas.onpointermove=e=>{
 coords(e);
 if(scene==='locker'&&dragHead!==null){rotation+=(mx-dragHead)*.013;dragHead=mx}
 if(scene!=='match')return;
 if(stick?.id===e.pointerId){
 let dx=mx-stick.x,dz=my-stick.y,f=max(54,hypot(dx,dz));dirX=dx/f;dirZ=dz/f;me.dash=f>100?.12:0;
 }else if(e.pointerType!=='touch'&&!buttons.some(q=>q.over))useAim()
};
function up(e){
 dragHead=null;if(scene!=='match')return;
 if(stick?.id===e.pointerId){stick=null;dirX=dirZ=0}
 if(active.has(e.pointerId)){gameButton(active.get(e.pointerId),false);active.delete(e.pointerId)}
 if(e.pointerType!=='touch'){if(!e.button)primary(false);if(e.button===2)secondary(false)}
}
canvas.onpointerup=up;canvas.onpointercancel=up;
canvas.addEventListener('wheel',e=>{if(scene==='match'){e.preventDefault();zoom=cut(zoom-.0006*e.deltaY,.68,1.34)}},{passive:false});
let recent='';
function key(e){
 let k=e.code,on=e.type==='keydown';
 if(online.panel&&!online.panel.hidden){if(k==='Escape'&&on){netHide();e.preventDefault()}return}if(e.metaKey||e.altKey||e.ctrlKey&&!['KeyW','KeyA','KeyS','KeyD','ControlLeft','ControlRight','Space','ShiftLeft','ShiftRight'].includes(k))return;
 if(scene==='match'||['Space','Tab','ArrowUp','ArrowDown'].includes(k))e.preventDefault();
 if(e.repeat)return;
 if(k==='Escape'&&on){
 if(scene==='match'){if(online.mode)netOpen();else pause()}else if(scene==='pause')scene='match';else if(scene==='help')scene=previous;else exitGame();return
 }
 if(scene!=='match'){
 if(on&&k==='Enter'){enableAudio();if(scene==='home')scene='setup';else if(scene==='setup'||scene==='end')start();else if(scene==='pause')scene='match';else if(scene==='help')scene=previous}
 return
 }
 keys[k]=on;
 let act=['KeyJ','Space','KeyE','KeyK'].indexOf(k);
 if(act>=0)gameButton(act,on);
 if(!on)return;
 if(k==='KeyC'){settings.view=(settings.view+1)%4;save()}
 if(k==='KeyQ'){rawAim=null;fixedAim=false;autoTarget=true;aim=pos(0,-me.s*L*.72)}
 if(k==='KeyM')fixedAim=!fixedAim;
 if(['KeyW','KeyS','KeyD','KeyA'].includes(k)){
  if(recent===k&&elapsed-me.lastPress<.25){me.dash=.69;if(online.mode==='guest')netAction(4,true)}
  recent=k;me.lastPress=elapsed
 }
}
window.addEventListener('keydown',key);window.addEventListener('keyup',key);
window.addEventListener('blur',()=>{if(scene==='match')pause()});
document.addEventListener('visibilitychange',()=>{if(document.hidden&&scene==='match')pause()});
let prev=performance.now(),carry=0;
function loop(now){
 let delta=cut((now-prev)/1000,0,.12);prev=now;time+=delta;buttons=[];
 if(scene==='home')home();else if(scene==='setup')setupScreen();else if(scene==='locker')locker();else if(scene==='help')help();else{
 if(scene==='match'){
 carry+=delta;
 while(carry>=dt){if(online.mode!=='guest')tick();carry-=dt}
 if(phase==='end')scene='end';
 }
 frameScene(delta);
 if(scene==='match')hud();else if(scene==='pause')paused();else statistics(true)
 }
 netFrame(now);canvas.style.cursor=buttons.some(b=>b.over)?'pointer':scene==='match'?'crosshair':scene==='locker'&&mx<680&&mx>190?'grab':'default';
 requestAnimationFrame(loop)
}
requestAnimationFrame(loop);


/* Volley Club Online - protocol v1. Host owns rules, NPCs and physics. */
const NET_VERSION=1, NET_PREFIX='volleyclub-v1-', NET_CDN='https://cdn.jsdelivr.net/npm/peerjs@1.5.5/dist/peerjs.min.js';
const online={mode:null,peer:null,conn:null,room:'',peers:new Map(),slot:0,started:false,panel:null,lastFrame:0,loading:false,status:'',seq:0,received:0};
let netLoader;
function netLoad(){
 if(window.Peer)return Promise.resolve(window.Peer);
 if(!netLoader)netLoader=new Promise((resolve,reject)=>{
  const s=document.createElement('script');s.src=NET_CDN;s.async=true;
  s.onload=()=>window.Peer?resolve(window.Peer):reject(Error('Không tải được PeerJS'));
  s.onerror=()=>{s.remove();reject(Error('Kiểm tra kết nối Internet rồi thử lại.'))};
  document.head.appendChild(s);
 }).catch(e=>{netLoader=null;throw e});
 return netLoader;
}
function netInput(){
 return {keys:{},left:0,right:0,setkey:0,prep:false,tossForce:0,charge:0,hold:false,guard:false,setting:false,fixedAim:false,dirX:0,dirZ:0,rawAim:null,autoTarget:true,aim:null,events:[],at:performance.now()};
}
function netClearRemote(){if(online.mode==='host')for(const r of online.peers.values())r.input=netInput()}
function netIsHuman(p){return online.mode==='host'&&[...online.peers.values()].some(r=>r.conn.open&&r.slot===p.ai)}
function netSafeSend(conn,msg){if(conn?.open)try{conn.send(msg)}catch{}}
const netCodes=['KeyW','KeyA','KeyS','KeyD','ArrowUp','ArrowLeft','ArrowDown','ArrowRight','KeyR','ShiftLeft','ShiftRight'];
function netReadInput(r,m){
 const state=r.input;state.at=performance.now();state.keys={};
 for(const k of netCodes)state.keys[k]=!!m.keys?.[k];
 state.dirX=cut(Number(m.dirX)||0,-1,1);state.dirZ=cut(Number(m.dirZ)||0,-1,1);
 state.autoTarget=!!m.autoTarget;
 if(m.aim&&Number.isFinite(m.aim.x)&&Number.isFinite(m.aim.z))state.aim=pos(cut(m.aim.x,-W-2,W+2),cut(m.aim.z,-L-2,L+2));
}
function netLocalInput(){return {keys,left,right,setkey,prep,tossForce,charge,hold,guard,setting,fixedAim,dirX,dirZ,rawAim,autoTarget,aim}}
function netPutInput(v){({keys,left,right,setkey,prep,tossForce,charge,hold,guard,setting,fixedAim,dirX,dirZ,rawAim,autoTarget,aim}=v)}
function netRemoteControls(){
 if(online.mode!=='host'||phase==='point'||phase==='end')return;
 const local=netLocalInput(),localMe=me;
 try{
  for(const r of online.peers.values()){
   if(!r.conn.open)continue;
   const p=players.find(p=>p.ai===r.slot);if(!p)continue;
   if(performance.now()-r.input.at>1600){r.input=netInput();p.wind=0}
   const state=r.input;me=p;netPutInput(state);
   aim=state.aim||pos(0,-p.s*L*.68);
   if(autoTarget)aim=plan?.r===p&&plan.target?{...plan.target}:pos(0,-p.s*L*.68);
   for(const [k,on] of state.events.splice(0)){
    if(phase==='point')break;
    if(k===4){if(on)p.dash=.69}else gameButton(k,on);
   }
   if(phase!=='point')controls();
   Object.assign(state,netLocalInput());
   if(phase==='point')break;
  }
 }finally{me=localMe;netPutInput(local)}
}
function netAction(k,on){
 if(online.mode!=='guest')return;
 netSafeSend(online.conn,{t:'action',k,on});
 // Visual charge indicator only. Host validates every contact.
 if(k===0){if(phase==='serve'&&server===me)prep=on;else hold=on}
 if(k===2)setting=on;if(k===3)guard=on;
}
function netRelease(){
 clearInput();stick=null;active.clear();
 if(online.mode==='guest')netSafeSend(online.conn,{t:'release'});
}
function netConfig(){return {n:settings.n,level:settings.level,arena:settings.arena,long:settings.long}}
function netLobby(){
 const roster=[{slot:0,name:online.savedName||'Chủ phòng'},...[...online.peers.values()].map(r=>({slot:r.slot,name:r.name}))];
 const msg={t:'lobby',config:netConfig(),roster,started:online.started};
 for(const r of online.peers.values())netSafeSend(r.conn,{...msg,slot:r.slot});
 online.roster=roster;netRender();
}
function netSnap(){
 const list=players.map(({assist,...p})=>p);
 return {t:'state',seq:++online.seq,config:netConfig(),players:list,server:server.ai,last:last?.ai??null,
  b,drop,spin,owner,hits,action,phase,age,clock,turns,serveSide,score,sets,history,reason,winner,wonSet,wonGame,fx,trail,flash,elapsed,
  plan:plan?{...plan,r:plan.r?.ai??null,partner:plan.partner?.ai??null,wall:plan.wall?.ai??null}:null};
}
function netApply(m){
 if(m.seq<=online.received||!Array.isArray(m.players)||!m.players.some(p=>p.ai===online.slot))return;
 online.received=m.seq;
 const first=!online.started||scene==='home'||scene==='setup'||!me||me.ai!==online.slot||m.elapsed<elapsed-.5;
 const oldPhase=phase,oldAction=action,oldLast=last?.ai,oldAge=age;
 Object.assign(settings,m.config);n=settings.n;diff=settings.level;W=[0,3.15,3.95,4.75,5.55][n];L=5.15+n*.79;
 // Preserve display names, local camera and input. No guest simulation.
 players=m.players;const by=id=>players.find(p=>p.ai===id)||null;
 me=by(online.slot);me.name='Bạn';server=by(m.server);last=by(m.last);
 ({b,drop,spin,owner,hits,action,phase,age,clock,turns,serveSide,score,sets,history,reason,winner,wonSet,wonGame,fx,trail,flash,elapsed}=m);
 plan=m.plan?{...m.plan,r:by(m.plan.r),partner:by(m.plan.partner),wall:by(m.plan.wall)}:null;
 auto=false;
 if(first){cam=null;zoom=1;clearInput();aim=pos(0,-me.s*L*.68);rawAim=null;autoTarget=true;fixedAim=false;statsOpen=false;netHide();canvas.focus()}
 if(!first){
  if(phase==='point'&&oldPhase!=='point'){sound(winner===me.s?'win':'lose');netRelease()}
  else if(phase==='serve'&&oldPhase!=='serve'){sound('ready');netRelease()}
  else if(phase==='live'&&(oldAction!==action||oldLast!==last?.ai||age<oldAge-.16))sound(action);
 }
 online.started=true;scene=phase==='end'?'end':'match';
}
function netStart(){
 if(online.mode!=='host')return;
 if(!online.peers.size){online.status='Cần ít nhất 1 người bạn vào phòng.';netRender();return}
 online.started=true;newMatch();me.online=true;me.name=online.savedName||'Chủ phòng';
 for(const r of online.peers.values()){
  const p=players.find(p=>p.ai===r.slot);
  if(p){p.online=true;p.name=r.name;Object.assign(p.kit,r.kit||{});p.kit.top=p.s===1?outfit.top:(outfit.top===1?0:1)}
 }
 scene='match';cam=null;statsOpen=false;carry=0;netHide();canvas.focus();
 const msg=netSnap();for(const r of online.peers.values())netSafeSend(r.conn,msg);
}
function netFrame(now){
 if(!online.mode||now-online.lastFrame<50)return;
 online.lastFrame=now;
 if(online.mode==='host'&&online.started&&players&&(scene==='match'||scene==='end')){
  const msg=netSnap();for(const r of online.peers.values())if((r.conn.bufferSize||0)<4)netSafeSend(r.conn,msg);
 }else if(online.mode==='guest'&&online.started&&scene==='match'){
  if(hold||setting)charge=cut(charge+.05*1.88);else charge=0;
  if(prep)tossForce=cut(tossForce+.05*1.27);else tossForce=0;
  if((online.conn?.bufferSize||0)<4)netSafeSend(online.conn,{t:'input',keys,dirX,dirZ,aim,autoTarget});
 }
}
function netRoomCode(){const a=new Uint32Array(2);crypto.getRandomValues(a);return Array.from(a,v=>v.toString(36).padStart(7,'0')).join('').slice(0,9).toUpperCase()}
function netName(s){return String(s||'Người chơi').trim().slice(0,14)||'Người chơi'}
function netKit(s){const result={};for(const [k,max] of Object.entries({skin:5,hair:6,tone:11,face:2,trim:2,num:99,acc:2}))if(Number.isInteger(s?.[k])&&s[k]>=0&&s[k]<=max)result[k]=s[k];return result}
function netFail(message){
 netLeave();online.status=message;netOpen();
}
async function netConnect(host,code,name){
 if(online.loading||online.mode)return;
 online.loading=true;online.status='Đang kết nối…';netRender();
 try{
  const Peer=await netLoad();if(!online.loading)return;
  online.room=host?netRoomCode():code;online.mode=host?'host':'guest';online.slot=0;online.received=0;online.started=false;
  const peer=online.peer=host?new Peer(NET_PREFIX+online.room):new Peer();
  const timeout=setTimeout(()=>{if(online.peer===peer&&online.loading)netFail('Kết nối quá lâu. Hãy thử lại.')},20000);
  peer.on('error',e=>{if(online.peer===peer){clearTimeout(timeout);if(online.loading||e.type==='peer-unavailable')netFail(e.type==='peer-unavailable'?'Không tìm thấy phòng. Kiểm tra mã và người tạo phòng.':'Lỗi kết nối: '+e.type);else{online.status='Mạng tín hiệu bị gián đoạn.';netRender()}}});
  peer.on('open',()=>{
   if(online.peer!==peer)return;
   if(host){clearTimeout(timeout);online.loading=false;online.status='Chia sẻ mã phòng cho bạn bè.';netLobby();return}
   const conn=online.conn=peer.connect(NET_PREFIX+code,{reliable:true,serialization:'json'});
   conn.on('open',()=>netSafeSend(conn,{t:'hello',v:NET_VERSION,name,kit:outfit}));
   conn.on('data',m=>{
    if(online.conn!==conn||!m||typeof m!=='object')return;
    if(m.t==='reject'){clearTimeout(timeout);netFail(m.message);return}
    if(m.t==='lobby'){
     clearTimeout(timeout);online.loading=false;online.slot=m.slot;online.roster=m.roster;Object.assign(settings,m.config);
     online.status=online.started?'Trận đang diễn ra.':'Đợi chủ phòng bắt đầu.';netRender();
    }else if(m.t==='state')netApply(m);
   });
   conn.on('close',()=>{if(online.conn===conn)netFail('Chủ phòng đã rời hoặc mất kết nối.')});
   conn.on('error',()=>{if(online.conn===conn)netFail('Không kết nối được với chủ phòng.')});
  });
  if(host)peer.on('connection',conn=>{
   let r=null;
   conn.on('data',m=>{
    if(!m||typeof m!=='object')return;
    if(!r&&m.t==='hello'){
     const reject=message=>{netSafeSend(conn,{t:'reject',message});setTimeout(()=>conn.close(),800)};
     if(m.v!==NET_VERSION)return reject('Hai người đang dùng phiên bản game khác nhau.');
     if(online.started)return reject('Trận đấu đang diễn ra. Hãy tạo phòng mới.');
     const slots=[4,1,5,2,6,3,7].filter(i=>i%4<settings.n&&!Array.from(online.peers.values()).some(r=>r.slot===i));
     if(!slots.length)return reject('Phòng đã đầy.');
     r={conn,slot:slots[0],name:netName(m.name),kit:netKit(m.kit),input:netInput()};online.peers.set(conn.peer,r);netLobby();
    }else if(r&&online.started){
     if(m.t==='input')netReadInput(r,m);
     if(m.t==='action'&&Number.isInteger(m.k)&&m.k>=0&&m.k<=4&&typeof m.on==='boolean'&&r.input.events.length<32){r.input.events.push([m.k,m.on]);r.input.at=performance.now()}
     if(m.t==='release'){r.input=netInput();const p=players.find(p=>p.ai===r.slot);if(p)p.wind=0}
    }
   });
   conn.on('close',()=>{if(!r||online.peers.get(conn.peer)!==r)return;online.peers.delete(conn.peer);if(online.started){const p=players.find(p=>p.ai===r.slot);if(p){p.online=false;p.name='NPC '+(p.i+1);p.wind=0}}netLobby()});
  });
 }catch(e){netFail(e.message||'Không thể tạo kết nối.')}
}
function netLeave(home=true){
 const peer=online.peer,conn=online.conn;online.peer=online.conn=null;online.mode=null;online.started=false;online.loading=false;online.roster=[];online.room='';online.status='';online.peers.clear();online.received=0;
 try{conn?.close();peer?.destroy()}catch{}
 netHide();if(home){clearInput();phase='menu';scene='home';canvas.focus()}
}
function netHide(){if(online.panel)online.panel.hidden=true}
function netOpen(){
 enableAudio();if(online.started)netRelease();
 if(!online.panel){
  const style=document.createElement('style');style.textContent=
   '#vc-online[hidden]{display:none!important}#vc-online{position:fixed;inset:0;z-index:1000;display:grid;place-items:center;background:#08152cbe;font:600 15px system-ui;color:#142044;touch-action:auto;user-select:text;padding:16px}#vc-online .box{background:#f7fbff;border:3px solid #17254d;box-shadow:0 9px #111d39;border-radius:24px;padding:22px;width:min(480px,100%);max-height:90vh;overflow:auto}#vc-online h2{margin:0 0 12px;font-size:25px}#vc-online p{margin:8px 0;line-height:1.5}#vc-online input,#vc-online select,#vc-online button{font:inherit;border:2px solid #c6d0e1;border-radius:10px;padding:10px;margin:4px 0;width:100%;color:inherit;background:white}#vc-online button{cursor:pointer;border-color:#142044;font-weight:800}#vc-online .blue{background:#1677ff;color:white}#vc-online small{display:block;color:#63728b}#vc-online .code{font:900 25px monospace;letter-spacing:3px;text-align:center;color:#1459b6}#vc-online .row{display:flex;gap:8px}';
  document.head.appendChild(style);online.panel=document.createElement('section');online.panel.id='vc-online';document.body.appendChild(online.panel);
  online.panel.addEventListener('keydown',e=>{if(e.key==='Escape'){netHide();e.preventDefault()}e.stopPropagation()});online.panel.addEventListener('keyup',e=>e.stopPropagation());
 }
 online.panel.hidden=false;netRender();
}
function netRender(){
 if(!online.panel||online.panel.hidden)return;
 const box=document.createElement('div');box.className='box';
 function node(tag,t,parent=box){const e=document.createElement(tag);if(t!=null)e.textContent=t;parent.appendChild(e);return e}
 function button(t,fn,primary=false,parent=box){let e=node('button',t,parent);if(primary)e.className='blue';e.onclick=fn;return e}
 node('h2','Multiplayer');
 if(online.status)node('p',online.status);
 if(online.loading){button('Hủy kết nối',()=>{netLeave();netOpen()});online.panel.replaceChildren(box);return}
 if(!online.mode){
  node('small','Tên trong phòng');let name=node('input');name.placeholder='Tên của bạn';name.maxLength=14;name.value=online.savedName||'Người chơi';
  node('small','Số người mỗi đội');let select=node('select');for(let i=1;i<=4;i++){let opt=node('option',i+' vs '+i,select);opt.value=i}select.value=settings.n;
  node('small','Sân đấu và độ khó dùng tùy chọn trận offline gần nhất.');
  button('Tạo phòng',()=>{online.savedName=netName(name.value);settings.n=+select.value;netConnect(true,'',name.value)},true);
  node('small','Hoặc nhập mã phòng đã nhận');let code=node('input');code.placeholder='MÃ PHÒNG';code.maxLength=9;code.autocapitalize='characters';
  button('Vào phòng',()=>{let value=code.value.trim().toUpperCase();if(!/^[A-Z0-9]{9}$/.test(value)){online.status='Mã phòng gồm 9 chữ và số.';netRender();return}online.savedName=name.value;netConnect(false,value,name.value)},true);
  button('Quay lại',netHide);
 }else{
  node('small','Mã phòng');let e=node('p',online.room);e.className='code';button('Sao chép mã',async()=>{try{await navigator.clipboard.writeText(online.room);online.status='Đã sao chép mã.';netRender()}catch{online.status='Hãy chọn và sao chép mã phía trên.';netRender()}});
  node('p',settings.n+'v'+settings.n+' · '+(online.roster?.length||1)+' / '+(settings.n*2)+' người');
  (online.roster||[]).forEach(r=>node('p',(r.slot===online.slot?'● ':'○ ')+r.name+' · '+(r.slot<4?'Chủ nhà':'Khách')));
  node('small','Vị trí còn trống do NPC điều khiển.');
  if(online.mode==='host'&&(!online.started||scene==='end'))button(online.started?'Chơi lại':'Bắt đầu trận',netStart,true);
  if(online.started)button('Tiếp tục xem trận',()=>{netHide();canvas.focus()});
  else if(online.mode==='guest')node('p','Chủ phòng sẽ bắt đầu trận đấu.');
  button('Rời phòng',()=>netLeave());
 }
 online.panel.replaceChildren(box);
}
