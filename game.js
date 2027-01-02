'use strict';
const {abs,sin,cos,atan2,PI,sqrt,hypot,min,max,exp,round,floor,random:rand}=Math,TAU=2*PI;
const cut=(v,a=0,b=1)=>max(a,min(b,v)),rn=()=>rand()*2-1,dist=(p,q)=>hypot(p.x-q.x,p.z-q.z),pos=(x,z,y=0)=>({x,y,z}),idx=s=>s>0?0:1;
const dt=1/120,g=16.8,R=.27,NET=2.37;
// Player kits are shared by Locker, CPU players and network snapshots.
const looks=[
 {skin:0,hair:0,tone:0,top:0,face:0,trim:0,num:7,acc:0},
 {skin:0,hair:1,tone:2,top:2,face:1,trim:0,num:9,acc:3},
 {skin:1,hair:2,tone:1,top:1,face:2,trim:1,num:1,acc:4}
];
let settings={n:4,level:1,arena:0,long:false,mute:false,view:0},outfit={...looks[0]};
let W,L,n,diff,players,me,server,b,drop,aim,owner,hits,last,action,phase='menu',age,clock,turns,serveSide,score,sets,history,reason,winner,wonSet,wonGame,auto=false,plan,fx=[],trail=[],flash=0,elapsed=0,zoom=1;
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
    kit:ai===0?{...outfit}:ai===1||ai===2?{...looks[ai]}:{...looks[[0,1,2,2,0,1,2,0][ai]],tone:[0,2,1,5,6,7,1,3][ai],skin:ai%4,top:s===1?outfit.top:(outfit.top===1?6:1),num:[7,9,1,4,19,5,11,3][ai]}});
 });
 me=players[0];setup();
}
function setup(){
 phase='serve';owner=hits=clock=age=0;plan=last=null;action='';reason='';fx=[];trail=[];wonGame=wonSet=false;
 for(let p of players)Object.assign(p,p.home,{vx:0,vz:0,vy:0,st:1,wind:0,load:0,preparing:0,exhausted:false,fall:0,lift:0,impact:null,duration:0,assist:null,dive:0,down:0,land:0,pose:0,motion:'',cd:0,dash:0,step:0,yaw:p.s>0?PI:0,goal:p.home});
 server=players[idx(serveSide)*n+turns[idx(serveSide)]];
 server.z=serveSide*(L+.75);server.x*=.6;
 aim=pos(.12*W,-.7*L);fixedAim=false;rawAim=null;autoTarget=true;
 b=BallPhysics.create();attach();drop=pos(b.x,b.z);
 clearInput();if(typeof netClearRemote==='function')netClearRemote();sound('ready');
}
function attach(){
 const h=server.preparing||0;
 Object.assign(b,pos(server.x-server.s*(.54-.16*h),server.z-server.s*(.407+.14*h),1.03-.24*h+.035*sin(clock*4)));
}
function collapse(p){
 if(p.exhausted)return;
 p.st=0;p.exhausted=true;p.fall=p.down>0?1:0;p.down=1;
 p.vx=p.vz=p.vy=p.wind=p.load=p.preparing=p.pose=p.dash=p.dive=0;
 plan=null;
 if(p===me&&!auto)sound('spent');
 if(phase==='serve'&&server===p)finish(-p.s,'Kiệt sức khi phát bóng');
}
function act(p,m,t=.39){p.motion=m;p.pose=t;p.duration=t}
function jump(p,str){
 p.wind=0;if(p.exhausted||p.y>0||p.vy||p.down>0||phase==='serve'&&server===p)return;
 let f=cut(str)*cut(p.st*2);p.lift=f;p.vy=6.88+f*2.55;p.st=cut(p.st-.12-.34*f);p.vx*=.82;p.vz*=.82;if(p===me)sound('jump');
}
function dive(p,t){
 if(p.exhausted||p.y||p.vy||p.down>0)return;
 let a=dist(p,t)>.05?atan2(t.x-p.x,t.z-p.z):p.s>0?PI:0,v=5.2+4.6*cut(2*p.st);
 p.vx=sin(a)*v;p.vz=cos(a)*v;p.yaw=a;p.down=.96;p.dive=.5;p.st=cut(p.st-.53);act(p,'dig',.9)
}
function walk(p,dx,dz,fast,strafe){
 if(!p.y&&!p.vy&&p.dive<=0&&p.st<=0)collapse(p);
 if(p.exhausted){p.fall=cut(p.fall+dt*4.8);return}
 for(let f of ['pose','cd','dive','down','land','dash'])if(p[f]>0)p[f]-=dt;
 if(p.down>0){let f=exp(-dt*(p.dive>0?2.55:13));p.vx*=f;p.vz*=f}
 else{
 let d=hypot(dx,dz),air=p.y>0||p.vy>0;
 fast=fast&&d>.01&&!strafe&&p.st>0&&!air;
 if(!air)p.st=cut(p.st+dt*(fast?-.38:d>.01?.088:.17));
 if(!air&&p.st<=0){collapse(p);return}
 let speed=(fast?9.3:strafe?4.88:6)*(p.wind>.01?.72:1)/max(1,d),a=1-exp(-dt*(air?2.95:strafe?25:15));
 p.vx+=(dx*speed-p.vx)*a;p.vz+=(dz*speed-p.vz)*a;
 let f=p===me&&strafe&&!auto?aim:b,ang=strafe||air||d<.1||p.pose>0?atan2(f.x-p.x,f.z-p.z):atan2(dx,dz);
 if(p.motion==='spike'&&p.pose>0)ang=p.follow;
 if((phase==='serve'||phase==='toss')&&p===server)ang=p.s>0?PI:0;
 p.yaw+=atan2(sin(ang-p.yaw),cos(ang-p.yaw))*(1-exp(-17*dt));
 }
 p.x=cut(p.x+p.vx*dt,-W-4,W+4);p.z=p.s*cut(p.s*(p.z+p.vz*dt),.25,L+5);
 if(p===server&&phase==='serve'){p.z=p.s*cut(p.z*p.s,L+.38,L+3);p.x=cut(p.x,-W+.31,W-.31)}
 p.step+=hypot(p.vx,p.vz)*dt*3.82;
 if(p.y||p.vy){p.y+=p.vy*dt-9*dt*dt;p.vy-=18*dt;if(p.y<=0){p.y=p.vy=0;p.land=.205;if(!p.st)collapse(p)}}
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
function reachable(p,k){
 if(p.exhausted||p.cd>0||p.down>0&&p.dive<=0)return false;
 let y=b.y-p.y,d=dist(p,b);
 if(k==='block')return p.y>0&&abs(p.z)<1.11&&abs(b.z)<.68&&b.y>NET-.12&&y>1.14&&y<2.32&&abs(b.x-p.x)<.7&&d<.98&&b.vz*p.s>0;
 if(b.z*p.s<-.04)return false;
 if(k==='dig')return p.dive>0&&hypot(b.x-p.x-1.1*sin(p.yaw),b.z-p.z-1.1*cos(p.yaw),y-.48)<.75;
 if(k==='spike')return p.y>0&&y>.89&&y<2.36&&d<.99;
 if(k==='set')return y>.62&&y<2.31&&d<.89;
 return p.y===0&&y>.23&&y<(d<.81?2.254:1.95)&&d<(human(p)?1.07:.96)
}
function touch(p,k,target,power=0,bend=0,advance=0){
 let serve=phase==='toss',air=k==='spike',block=k==='block';
 if((serve?(p!==server||age<.22||block||b.vy>0&&!air):phase!=='live'||age<.075&&!block)||!reachable(p,k))return false;
 if(block&&(last===p||owner===p.s))return false;
 if(!serve&&!block&&n>1&&last===p&&action!=='block'){finish(-p.s,'Chạm hai lần');return true}
 if(block&&!BallPhysics.block(b,p.s,b.x-p.x,p.vy))return false;
 if(serve||owner!==p.s||block)hits=0;owner=p.s;
 if(!serve&&!block&&++hits>3){finish(-p.s,'Quá ba chạm');return true}
 let t={...target},len=dist(b,t),sec,curve=0,peak=abs(p.vy)<1.9;
 power=cut(power);
 const timing=air?cut(1-abs(p.vy)/8):cut(1-abs(b.y-1.66)/1.55);
 const punch=cut(.15+.61*power+.24*timing);
 if(block){sec=0}else if(air){
   const speed=(serve?12.3:12.85)+8.65*punch+(hits===3?1.45:0)+(advance>0?1.18:0);
   sec=max(.32,len/speed)+(advance<0?(serve?.18:.38):0);curve=bend*(serve?7:10);
   if(t.z*p.s<0&&b.y>NET+.32){
     let f=b.z/(b.z-t.z),gap=NET+R+.09-b.y*(1-f)-R*f;
     if(f>.001&&f<.999&&gap>0)sec=max(sec,min(1.48,sqrt(2*gap/g/f/(1-f))))
   }
 }else if(serve){
   sec=max(1.06,len/(8.2+5.65*punch));curve=bend*5.1;
   const f=b.z/(b.z-t.z);
   if(f>0&&f<1)sec=max(sec,sqrt(2*max(0,NET+R+.16-b.y*(1-f)-R*f)/g/f/(1-f)));
 }
 else if(k==='set'){sec=len<1.6?1.28+power*.44:1.54-power*.49;if(t.z*p.s<0&&p.y&&abs(p.z)<3&&advance>0)sec=.95}
 else sec=(k==='dig'?1.19:1.38-.143*cut(hypot(p.vx,p.vz)/6))+(len>10?.16:0);
 if(!block)sec=max(sec,dist(b,t)/(t.z*p.s<0?24.3:12));
 // Record hand contact in the player's local frame for the follow-through.
 const dx=b.x-p.x,dz=b.z-p.z;
 p.impact={x:dx*cos(p.yaw)-dz*sin(p.yaw),y:b.y-p.y,z:dx*sin(p.yaw)+dz*cos(p.yaw)};
 if(block){age=0;targetDrop()}
 else strike(t,sec,curve,serve?(air?'jumpServe':'serve'):k,punch);
 BallEffects.emit(b,'hit',elapsed,air||block?1:serve?.82:.51);
 b.force=punch;b.speed=hypot(b.vx,b.vy,b.vz);p.load=0;
 if(air&&!block)p.st=cut(p.st-.075*punch);
 p.assist=action==='set'&&last&&last!==p&&last.s===p.s?last:null;
 action=serve?'serve':k;last=p;p.cd=.24;phase='live';
 if(!serve){p.stats[{bump:3,set:4,spike:1,block:2,dig:7}[k]]++}
 if(k!=='dig')act(p,air?'spike':action,air?.44:.36);
 if(air)p.follow=atan2(b.vx,b.vz);
 flash=.42;fx=[{x:b.x,y:b.y,z:b.z,color:block?'#feea5b':BallEffects.color(b),label:air||serve&&power>.72?'BAM!':block?'CHẮN':hits>=2?'×'+hits:'',hard:air||serve&&power>.72,combo:hits}];
 sound(air?'spike':action);return true
}

// Ball Animation | q rotates local points into world space, omega is in radians/s.
const BallAnimation=(()=>{
 const rest=()=>[.1227878,.3535534,.212632,.902859].map((v,_,a)=>v/hypot(...a));
 function product(a,b){
  let [x,y,z,w]=a,[u,v,r,t]=b;
  return [w*u+x*t+y*r-z*v,w*v+y*t+z*u-x*r,w*r+z*t+x*v-y*u,w*t-x*u-y*v-z*r]
 }
 function rotation(q,omega,seconds){
  const [x,y,z]=omega,rate=hypot(x,y,z);
  if(rate<1e-7)return q;
  const a=seconds*rate/2,f=sin(a)/rate;
  let p=product([f*x,f*y,f*z,cos(a)],q),s=1/hypot(...p);
  return p.map(v=>v*s)
 }
 function local(q,p){
  const [x,y,z,w]=q,[X,Y,Z]=p;
  let a=2*(z*Y-y*Z),b=2*(x*Z-z*X),d=2*(y*X-x*Y);
  return [X+w*a+z*b-y*d,Y+w*b+x*d-z*a,Z+w*d+y*a-x*b]
 }
 function blend(a,b,t){
  const sign=a.reduce((d,n,i)=>d+n*b[i],0)<0?-1:1;
  const q=a.map((n,i)=>n*(1-t)+b[i]*sign*t),h=hypot(...q);
  return q.map(n=>n/h)
 }
 function launch(kind,power,bend,vx,vz){
  let m=hypot(vx,vz),dx=m>.01?vx/m:0,dz=m>.01?vz/m:-1;
  const speed={toss:3.4+2.1*power,serve:7.4+6.8*power,jumpServe:13+10.9*power,
   spike:18.4+13*power,block:9+6*power,set:-2.6-2.8*power,dig:-6-3*power,bump:-3.8-3.3*power}[kind]??4;
  const turn=cut(bend/8,-1.35,1.35)*(kind==='spike'?21:17)*Math.sign(dz||-1);
  return [speed*dz+.12*dx,turn+.077*speed,-speed*dx+.12*dz]
 }
 function contact(ball,n,retention){
  const [x,y,z]=n,{vx,vy,vz}=ball;
  const a=ball.omega;
  const torque=[y*vz-z*vy,z*vx-x*vz,x*vy-y*vx];
  ball.omega=a.map((v,i)=>cut(retention*v+torque[i]*.53,-40,40))
 }
 return {rest,product,rotation,local,blend,launch,contact}
})();

// Ball Material | six interlocking groups of three curved panels.
// The seams are functions of a point on the unit sphere, never of screen UVs.
const BallMaterial=(()=>{
 function paint(out,i,x,y,z,L,H,facing,aa){
  // Continuous warp shared by all groups, including the eight junctions.
  const X=abs(x+.14*y*z),Y=abs(y+.14*z*x),Z=abs(z+.14*x*y);
  let major,across,along;
  if(X>=Y&&X>=Z){major=X;across=Z;along=Y}
  else if(Y>=Z){major=Y;across=X;along=Z}
  else{major=Z;across=Y;along=X}
  const edge=major-max(across,along);
  const div=across-.387*major-.092*along*along/major;
  const seam=min(edge*.71,abs(div)*.93);
  const yellow=cut(.5-div/aa);
  const groove=1-cut((seam-.004)/aa);
  const bevel=cut(1-abs(seam-.018)/.011);
  const shade=.77+.24*cut(.36+L*.77)+.035*bevel;
  const h2=H*H,h4=h2*h2,h8=h4*h4;
  const highlight=23*h8*h8*h8+8*h4*H;
  const k=shade*(1-groove*.48)*(1-.13*(1-facing)**4);
  out[i]=k*(14+241*yellow)+highlight;
  out[i+1]=k*(53+178*yellow)+highlight;
  out[i+2]=k*(226-205*yellow)+highlight*1.12;
  out[i+3]=255
 }
 return {paint}
})();

// Ball Model | analytic solid sphere using orthographic rays in a local
// tangent frame at its perspective-projected centre. No bitmap or UV assets.
const BallModel=(()=>{
 const buffers=new Map();
 const unit=v=>{let h=hypot(...v)||1;return v.map(x=>x/h)};
 const cross=([a,b,c],[d,e,f])=>[b*f-c*e,c*d-a*f,a*e-b*d];
 const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
 const light=unit([-.44,.86,.49]);
 function buffer(size){
  if(buffers.has(size))return buffers.get(size);
  const layer=document.createElement('canvas');layer.width=layer.height=size;
  const ctx=layer.getContext('2d'),im=ctx.createImageData(size,size);
  const pts=[];
  for(let j=0;j<size;j++)for(let i=0;i<size;i++){
   let x=(2*i+1)/size-1,y=1-(2*j+1)/size,r=1-x*x-y*y;
   if(r>0)pts.push((j*size+i)*4,x,y,sqrt(r))
  }
  let data={layer,ctx,im,points:new Float32Array(pts)};buffers.set(size,data);return data
 }
 function draw(cx,cy,r,q,eye=[0,0,1],target=c){
  if(!(r>0))return;
  const n=unit(eye),right=unit(cross(abs(n[1])>.9999?[0,0,-1]:[0,1,0],n)),up=cross(n,right);
  const a=BallAnimation.local(q,right),b=BallAnimation.local(q,up),d=BallAnimation.local(q,n);
  const half=unit(light.map((x,i)=>x+n[i]));
  const Lx=dot(right,light),Ly=dot(up,light),Lz=dot(n,light),Hx=dot(right,half),Hy=dot(up,half),Hz=dot(n,half);
  const size=r<12?48:r<21?72:r<36?112:r<72?192:r<112?256:336;
  const {points,layer,ctx,im}=buffer(size),out=im.data;
  const aa=1.72/size;
  for(let j=0;j<points.length;j+=4){
   const i=points[j],x=points[j+1],y=points[j+2],z=points[j+3];
   BallMaterial.paint(out,i,x*a[0]+y*b[0]+z*d[0],x*a[1]+y*b[1]+z*d[1],x*a[2]+y*b[2]+z*d[2],
    Lx*x+Ly*y+Lz*z,max(0,Hx*x+Hy*y+Hz*z),z,aa);
  }
  ctx.putImageData(im,0,0);
  target.save();target.imageSmoothingEnabled=true;target.imageSmoothingQuality='high';
  target.drawImage(layer,cx-r,cy-r,2*r,2*r);
  target.beginPath();target.arc(cx,cy,r,0,TAU);target.lineWidth=max(.9,r*.033);
  target.strokeStyle='#142049';target.stroke();target.restore()
 }
 function eyeAt(ball){return [cam.x*me.s-ball.x,cam.y-ball.y,cam.z*me.s-ball.z]}
 return {draw,eyeAt}
})();
function volley(x,y,r,angle=0){
 BallModel.draw(x,y,r,BallAnimation.rotation(BallAnimation.rest(),[.7,1,.17],angle))
}

// Ball Physics | one world-space integrator for play, prediction and the lab.
// Metres, seconds, rad/s. Orientation never resets on a strike or rebound.
const BallPhysics=(()=>{
 const spinLoss=.19,drag=.024,magnus=.0092;
 const create=(x=0,y=R,z=0)=>({x,y,z,vx:0,vy:0,vz:0,q:BallAnimation.rest(),omega:[0,0,0],
  kind:'held',force:0,speed:0,resting:false,events:[],serial:0});
 function speed(p){return hypot(p.vx,p.vy,p.vz)}
 function advance(p,h,rotate=true){
  const u=p.vx,v=p.vy,w=p.vz;
  const decay=exp(-spinLoss*h),M=magnus*(1+decay)*.5;
  const x=p.omega[0]*M,y=p.omega[1]*M,z=p.omega[2]*M;
  const U=u+.5*h*(y*w-z*v-drag*u);
  const V=v+.5*h*(z*u-x*w-drag*v-g);
  const T=w+.5*h*(x*v-y*u-drag*w);
  const ax=y*T-z*V-drag*U,ay=z*U-x*T-drag*V-g,az=x*V-y*U-drag*T;
  p.x+=h*(u+h*.5*ax);p.y+=h*(v+h*.5*ay);p.z+=h*(w+h*.5*az);
  p.vx+=h*ax;p.vy+=h*ay;p.vz+=h*az;
  if(rotate)p.q=BallAnimation.rotation(p.q,p.omega,(1-decay)/spinLoss);
  p.omega[0]*=decay;p.omega[1]*=decay;p.omega[2]*=decay
 }
 function copy(p){
  return {x:p.x,y:p.y,z:p.z,vx:p.vx,vy:p.vy,vz:p.vz,omega:p.omega.slice()}
 }
 function forecast(ball,t){
  let p=copy(ball);
  for(;t>dt;t-=dt)advance(p,dt,false);
  if(t>0)advance(p,t,false);
  return p
 }
 // The AI queries several heights many times per tick. Cache each descending
 // crossing for the current flight, invalidating on every impulse.
 const estimators=new WeakMap();
 function when(p,y){
  if(p.resting)return -1;
  let e=estimators.get(p);
  if(!e||e.serial!==p.serial){e={serial:p.serial,start:p.flight||0,times:new Map()};estimators.set(p,e)}
  let at=e.times.get(y);
  if(at!==undefined)return at<0?-1:at-(p.flight||0);
  let q=copy(p),t=0;
  while(t<4){
   let prev=q.y,vy=q.vy;
   advance(q,dt,false);
   if(prev>=y&&q.y<=y&&q.vy<0){
    // Locate the descending root inside the fixed step with the actual
    // acceleration from this integrator. A chord underestimates airtime.
    const a=(q.vy-vy)/dt;
    const speed=sqrt(max(0,vy*vy+2*a*(y-prev)));
    const sub=abs(a)>1e-7?(-speed-vy)/a:(y-prev)/vy;
    at=(p.flight||0)+t+cut(sub,0,dt);
    e.times.set(y,at);return at-(p.flight||0)
   }
   if(q.vy<0&&q.y<y)break;
   t+=dt
  }
  e.times.set(y,-1);return -1
 }
 function changed(p,kind){
  p.speed=speed(p);p.kind=kind;p.serial++;p.flight=0;p.resting=false
 }
 function launch(p,kind,vx,vy,vz,power=.5,bend=0){
  Object.assign(p,{vx,vy,vz,force:power,omega:BallAnimation.launch(kind,power,bend,vx,vz)});
  changed(p,kind)
 }
 function aimAt(p,t,sec,kind='spike',power=.7,bend=0){
  // Solve the initial impulse only. In flight there is no target attraction.
  const h=cut(sec,.16,3.9),Y=t.y>0?t.y:R;
  let vx=(t.x-p.x)/h,vy=(Y-p.y)/h+g*h*.5,vz=(t.z-p.z)/h;
  for(let i=0;i<7;i++){
   Object.assign(p,{vx,vy,vz,omega:BallAnimation.launch(kind,power,bend,vx,vz)});
   let q=forecast(p,h);
   const dx=t.x-q.x,dy=Y-q.y,dz=t.z-q.z;
   if(abs(dx)+abs(dy)+abs(dz)<.000006)break;
   vx+=dx/h;vy+=dy/h;vz+=dz/h
  }
  launch(p,kind,vx,vy,vz,power,bend)
 }
 function reflect(p,n,bounce,friction,velocity=[0,0,0]){
  const [x,y,z]=n,[X,Y,Z]=velocity;
  const u=p.vx-X,v=p.vy-Y,w=p.vz-Z;
  const d=u*x+v*y+w*z;
  if(d>=0)return false;
  const k=(friction+bounce)*d;
  p.vx=X+u*friction-k*x;p.vy=Y+v*friction-k*y;p.vz=Z+w*friction-k*z;
  return true
 }
 function block(p,side,offset,lift=0){
  // A tilted pair of palms moving with the jumper, in the incoming frame.
  const nx=cut(offset*.62,-.44,.44),ny=-.095+.026*cut(lift,-3,3);
  const n=[nx,ny,-side*sqrt(1-nx*nx-ny*ny)];
  const velocity=[0,cut(lift,-3,3)*.41,-side*.57];
  if(!reflect(p,n,.61,.69,velocity))return false;
  BallAnimation.contact(p,n,-.38);changed(p,'block');return true
 }
 function intersection(x,y,z,u,v,w,r){
  const A=u*u+v*v+w*w,B=x*u+y*v+z*w,C=x*x+y*y+z*z-r*r;
  if(A<1e-15||B>=0)return 2;
  if(C<=0)return 0;
  const D=B*B-A*C;if(D<0)return 2;
  return C/(-B+sqrt(D))
 }
 // Swept sphere vs floor, net fabric, rounded tape, antennae and body volumes.
 function sweep(p,q,world){
  const u=q.x-p.x,v=q.y-p.y,w=q.z-p.z;
  let t=2,kind='',normal=null,part=null;
  function hit(f,k,n,object=null){
   if(f>=0&&f<=1&&f<t){t=f;kind=k;normal=n;part=object}
  }
  if(v<0&&q.y<=R)hit(max(0,(R-p.y)/v),'ground',[0,1,0]);
  const width=world.width;
  if(width>0&&min(abs(p.z),abs(q.z))<=R+abs(w)+.14){
   for(const s of [-1,1]){
    const x=p.x-s*width;
    if(abs(x)<R+.1+abs(u)){
     let f=intersection(x,0,p.z,u,0,w,R+.024);
     if(f<=1&&p.y+v*f<NET+1.1){
      let X=x+f*u,Z=p.z+f*w,d=hypot(X,Z)||1;
      hit(f,'post',[X/d,0,Z/d])
     }
    }
   }
   if(abs(p.x)<width+abs(u)){
    if(p.z*w<0&&abs(w)>1e-8){
     let f=max(0,(abs(p.z)-R)/abs(w));
     if(f<=1&&p.y+v*f<=NET&&abs(p.x+f*u)<width)hit(f,'net',[0,0,Math.sign(p.z)])
    }
    let f=intersection(0,p.y-NET,p.z,0,v,w,R+.021);
    if(f<=1&&p.y+v*f>NET&&abs(p.x+f*u)<width){
     let Y=p.y+f*v-NET,Z=p.z+f*w,d=hypot(Y,Z)||1;
     hit(f,'tape',[0,Y/d,Z/d])
    }
   }
  }
  if(world.parts)for(let a of world.parts){
   const x=p.x-a.x,y=p.y-a.y,z=p.z-a.z,r=R+a.r;
   if(abs(x)>r+abs(u)||abs(y)>r+abs(v)||abs(z)>r+abs(w))continue;
   let f=intersection(x,y,z,u,v,w,r);
   if(f>1||f>=t)continue;
   let X=x+f*u,Y=y+f*v,Z=z+f*w,d=hypot(X,Y,Z)||1;
   hit(f,a.kind||'body',[X/d,Y/d,Z/d],a)
  }
  return normal?{t,kind,normal,part}:null
 }
 function step(p,h,world){
  if(p.resting)return;
  let left=h;
  for(let count=0;count<6&&left>1e-8;count++){
   const q=copy(p);advance(q,left,false);
   let event=sweep(p,q,world);
   let used=event?left*event.t:left;
   const z0=p.z;
   if(used>0){advance(p,used);p.flight=(p.flight||0)+used}
   if(z0*p.z<=0&&z0!==0&&p.y>NET+R&&world.width>0)world.onCross?.(p);
   if(!event)break;
   left-=used;
   const {kind,normal:n,part}=event;
   const incoming=speed(p);
   if(kind==='ground'){
    p.y=R;
    reflect(p,n,abs(p.vy)<1.25?.29:.54,.77);
    BallAnimation.contact(p,n,.48);changed(p,'bounce');
    if(p.vy<.48){p.vx=p.vz=p.vy=0;p.resting=true;p.omega=[0,0,0];p.speed=0}
   }else if(kind==='palm'){
    if(!block(p,part.side,p.x-part.x,part.lift||0))reflect(p,n,.54,.81);
   }else{
    const body=kind==='body';
    reflect(p,n,body?.52:kind==='net'?.28:.49,body?.82:kind==='net'?.56:.89);
    BallAnimation.contact(p,n,body?.58:.44);changed(p,kind);
   }
   world.onHit?.(kind,p,part,incoming);
   if(p.resting)break;
   // Separate by a sub-millimetre to keep a grazing contact from firing twice.
   if(kind!=='ground'){p.x+=n[0]*.00015;p.y+=n[1]*.00015;p.z+=n[2]*.00015}
   if(!used)left-=1e-6
  }
  p.y=max(R,p.y)
 }
 return {create,speed,advance,forecast,when,launch,aimAt,reflect,block,sweep,step}
})();

// Ball Effects | time-stamped in world coordinates, shared with spectators.
const BallEffects=(()=>{
 const colors={toss:'#62ff89',serve:'#80eeff',jumpServe:'#8defff',bump:'#ff4cc4',set:'#f84cc8',
  dig:'#ff64d0',spike:'#83ffab',body:'#84deff',block:'#fff09a',tape:'#eafaff',bounce:'#a0ffb0'};
 const color=p=>colors[p.kind]||'#8affac';
 function emit(p,kind,t,intensity=1){
  p.events=p.events.filter(e=>t-e.at<.48).slice(-5);
  p.events.push({x:p.x,y:p.y,z:p.z,at:t,kind,intensity:cut(intensity),color:color(p)})
 }
 function record(p,trail,t){
  while(trail.length&&t-trail[0].at>.31)trail.shift();
  if(!p.resting)trail.push({x:p.x,y:p.y,z:p.z,at:t,color:color(p),serial:p.serial,speed:BallPhysics.speed(p)});
  if(trail.length>39)trail.shift()
 }
 function ribbon(p,trail,t,project){
  // Let the tail from the previous flight decay without drawing a bridge
  // between the incoming and outgoing directions.
  const prior=trail.findLast(a=>a.serial!==p.serial&&a.at<=t);
  if(prior&&t-prior.at<.17){
   band(prior,trail,prior.at,project,prior.speed,prior.color,1-(t-prior.at)/.17)
  }
  band(p,trail,t,project,BallPhysics.speed(p),color(p),1)
 }
 function band(p,trail,t,project,speed,shade,fade){
  if(trail.length<2)return;
  const duration=.055+.198*cut(speed/15);
  const points=[];
  for(let a of trail){
   if(a.at>t||a.serial!==p.serial||t-a.at>duration)continue;
   points.push([...project(a.x,a.y,a.z),cut(1-(t-a.at)/duration)])
  }
  points.push([...project(p.x,p.y,p.z),1]);
  if(points.length<3)return;
  const first=points[0],last=points.at(-1);
  const span=hypot(last[0]-first[0],last[1]-first[1]);
  if(span<1)return;
  let l=[],r=[],dx=1,dy=0;
  for(let i=0;i<points.length;i++){
   const [x,y,k,f]=points[i],q=points[max(0,i-1)],n=points[min(i+1,points.length-1)];
   let a=n[0]-q[0],b=n[1]-q[1],len=hypot(a,b);
   if(len>.02){dx=-b/len;dy=a/len}
   let w=k*R*(.87+.28*cut(speed/10))*f**.66;
   l.push([x-dx*w,y-dy*w]);r.push([x+dx*w,y+dy*w])
  }
  const G=c.createLinearGradient(first[0],first[1],last[0],last[1]);
  G.addColorStop(0,shade+'00');G.addColorStop(.42,shade+'9c');G.addColorStop(1,shade+'fa');
  c.save();c.globalAlpha=cut((speed-1.2)/6)*.91*fade;poly(l.concat(r.reverse()),G);c.restore()
 }
 function bursts(p,t,project){
  for(let e of p.events){
   let floor=e.kind==='ground',pass=e.kind==='cross';
   const f=(t-e.at)/(floor?.38:pass?.155:.27);
   if(f<0||f>=1)continue;
   const [x,y,k]=project(e.x,floor?.015:e.y,e.z),r=k*R,hard=e.intensity;
   c.save();c.translate(x,y);c.globalAlpha=(1-f)**1.4*(pass?.48:.55+.45*hard);
   if(floor){
    const a=r*(1.1+f*2.48)*(.76+.24*hard);
    oval(0,0,a,a*.35,null,white,max(1.2,r*.113));
    oval(0,0,a*.69,a*.23,null,e.color,max(1,r*.08))
   }else if(!pass){
    const a=r*(.96+f*2.56);oval(0,0,a,a,null,white,max(1,r*.1));
   }
   for(let j=0;j<(pass?5:12);j++){
    let a=TAU*j/(pass?5:12)+.24,dx=cos(a),dy=sin(a);
    const length=r*(1.1+(pass?.93:1.15+hard*1.73)*f)*(1+.18*sin(j*31));
    const X=length*dx,Y=floor?length*dy*.24-r*.88*sin(f*PI):length*dy;
    if(j%3===0||pass)oval(X,Y,max(1,r*.12),max(1,r*.12),white);
    else line(X,Y,X+dx*r*.66,Y+dy*r*(floor?.26:.66),j%2?white:e.color,max(1.25,r*.085))
   }
   c.restore()
  }
 }
 function draw(p,trail,t,project,eye,options={}){
  let [x,y,k]=project(p.x,p.y,p.z);
  const r=k*R;
  ribbon(p,trail,t,project);bursts(p,t,project);
  if(options.hidden)return;
  const pulse=p.events.findLast(e=>e.kind==='hit'&&t>=e.at&&t-e.at<.2);
  const energy=pulse?pulse.intensity*cut(1-(t-pulse.at)/.2):0;
  if(energy>.1){
   let g=c.createRadialGradient(x,y,r*.85,x,y,r*2.15);
   g.addColorStop(0,'#ffffd7cf');g.addColorStop(1,'#fffeca00');
   c.save();c.globalAlpha=energy;oval(x,y,r*2.15,r*2.15,g);c.restore()
  }
  if(options.halo!==false)oval(x,y,r*1.16+.55,r*1.16+.55,color(p),'#17416d',max(.65,r*.033));
  BallModel.draw(x,y,r,p.q,eye)
 }
 return {color,emit,record,draw}
})();

// Adapter between the existing match/rules and the ball components.
function when(y){return BallPhysics.when(b,y)}
function predict(t){const p=BallPhysics.forecast(b,max(0,t));return pos(p.x,p.z,p.y)}
function targetDrop(){drop=predict(max(0,when(R)));plan=null}
function tossVelocity(p,force){
 const vy=9.93+2.64*force;
 return {vx:p.s*.085,vy:sqrt(vy*vy+2*g*(1.29-b.y))+.096,vz:-p.s*(.11+.072*force)}
}
function toss(force=tossForce){
 if(phase!=='serve'||server.exhausted||server.y||server.vy)return;
 const f=cut(force),v=tossVelocity(server,f);
 phase='toss';age=0;act(server,'toss',.32);
 // Release from the last held centre. No repositioning at the handoff.
 BallPhysics.launch(b,'toss',v.vx,v.vy,v.vz,f);
 server.preparing=0;targetDrop();prep=hold=false;left=tossForce=0;sound('toss');
}
function strike(t,sec,bend,kind='spike',power=.7){
 BallPhysics.aimAt(b,t,sec,kind,power,bend);
 age=0;targetDrop()
}
function playerVolumes(){
 let parts=[];
 for(let p of players){
  if(abs(p.x-b.x)>2.85||abs(p.z-b.z)>2.85||b.y>p.y+2.95)continue;
  const dx=sin(p.yaw),dz=cos(p.yaw);
  const add=(offset,y,forward,r)=>parts.push({x:p.x+dx*forward+dz*offset,
    y:p.y+y,z:p.z+dz*forward-dx*offset,r,player:p});
  if(p.down>0){
   add(0,.425,1.55,.36);add(0,.39,1,.23);add(0,.38,.56,.21);
   for(let j of [-1,1])add(j*.29,.24,1.98,.14);
  }else{
   const low=p.y?0:.19*max(p.wind,p.load,p.preparing);
   // The hitter tucks their chin during contact. The same pose is used
   // for the head volume and for the visible rig.
   let tuck=p.motion==='spike'?cut((p.pose-.235)/.105):0;
   add(0,1.56-low-.205*tuck,.045-.225*tuck,.387);add(0,.98-low,0,.223);add(0,.664-low,0,.223);
   for(let j of [-1,1]){
    add(j*.13,.325-low*.5,0,.093);add(j*.132,.102,.04,.087);
    let raised=p.pose>0&&p.motion==='block';
    add(j*(raised?.28:.405),raised?2.18:.77-low,raised?.425:.052,.139);
   }
  }
 }
 return parts
}
function landBall(){
 if(phase!=='live'&&phase!=='toss')return;
 const margin=min(W-abs(b.x),L-abs(b.z)),side=b.z>0?1:-1;
 const miss=phase==='toss',out=margin<-.036;
 const team=miss?-serveSide:out?-owner:-side;
 finish(team,miss?'Lỗi phát bóng':out?action==='block'?'Chắn ra ngoài':'Bóng ngoài sân':margin<.085?'Bóng chạm vạch':action==='serve'&&team===owner?'Ace!':action==='block'?'Chắn bóng':action==='spike'?'Đập bóng':'Bóng chạm sân')
}
function ballCollision(kind,ball,part,speed){
 if(speed>1.2)BallEffects.emit(ball,kind,elapsed,speed/15);
 if(kind==='ground'){landBall();return}
 if(phase==='point'||phase==='end')return;
 if(kind==='post'){finish(-owner,'Chạm cọc biên');return}
 if(kind==='body'){
  const p=part.player;
  if(phase==='toss'){finish(-serveSide,'Lỗi phát bóng');return}
  if(last!==p||age>.15){
   if(p===last&&action!=='block'&&n>1){finish(-p.s,'Chạm hai lần');return}
   hits=owner===p.s?hits+1:1;
   if(hits>3){finish(-p.s,'Quá ba chạm');return}
   owner=p.s;last=p;age=0;action='body';p.cd=.18;
   sound('bump')
  }
 }else sound('net');
 targetDrop()
}
function physics(){
 age+=dt;
 BallPhysics.step(b,dt,{width:W,parts:playerVolumes(),onHit:ballCollision,onCross:p=>{
   if(phase==='live'&&abs(p.x)>W)finish(-owner,'Chạm cọc biên');
   else BallEffects.emit(p,'cross',elapsed,.42)
 }});
 BallEffects.record(b,trail,elapsed)
}

function drawBall(){
 const state=online.mode==='guest'?BallView.sample():b;
 const t=state.renderTime??elapsed;
 let [u,v,s]=P(state.x,state.y,state.z),r=s*R;
 const moving=phase==='live'||phase==='toss';
 if(moving){
  let [x,y]=P(state.x,0,state.z);
  c.save();c.setLineDash([6,10]);line(x,y,u,v,'#09584886',3);line(x,y,u,v,'#8fff8e',1.8);c.restore();
  ring(state.x,state.z,.308,'#0e453a',.057);ring(state.x,state.z,.308,'#abff72',.033)
 }
 if(phase==='serve'&&server===me){
  const vel=tossVelocity(me,me.preparing);
  let sample={...b};
  BallPhysics.launch(sample,'toss',vel.vx,vel.vy,vel.vz,me.preparing);
  for(let t=.079;t<vel.vy/g;t+=.079){
   let a=BallPhysics.forecast(sample,t);
   let [x,y,k]=P(a.x,a.y,a.z);
   oval(x,y,k*.033,k*.033,'#ffffffe6',ink,.65)
  }
 }
 const off=moving&&(v<r+13||u<r||u>1280-r||v>720-r);
 if(flash>0&&fx.length&&fx[0].label){
  const e=fx[0],[x,y,k]=P(e.x,e.y,e.z),f=cut(1-flash/.42),sz=cut(k*.46,17,35)*(1+.11*sin(f*PI));
  const yText=y-sz*1.52-f*sz*.8;
  const side=abs(x-u)<sz*1.9+r&&abs(v-yText)<sz+r?(x<640?-1:1)*sz*2.15:0;
  c.save();c.globalAlpha=cut((1-f)*4);txt(e.label,x+side,yText,sz,e.hard?'#ffe737':white,'center',900,ink,sz*.14);
  if(e.hard&&e.combo>=2)txt('×'+e.combo,x+side+sz*1.77,yText,sz*.68,'#9affc9','center',900,ink,4);
  c.restore()
 }
 BallEffects.draw(state,trail,t,P,BallModel.eyeAt(state),{hidden:off});
 if(off){
  let x=cut(u,34,1246),y=cut(v,46,665);
  if(y<94&&abs(x-640)<175)x=x<640?454:826;
  let a=atan2(v-y,u-x);
  c.save();c.translate(x,y);c.rotate(a);poly([[31,0],[17,-9],[17,9]],white,ink,2);c.restore();
  oval(x,y,19,19,white,ink,2);BallModel.draw(x,y,15,state.q,BallModel.eyeAt(state))
 }
}
// Only the rendering interpolates. Rules and impacts stay authoritative on the host.
const BallView=(()=>{
 let from=null,arrival=0,span=.05;
 function receive(first){
  from=first||!b?null:sample();arrival=performance.now();
 }
 function sample(){
  if(!from||!from.q||!b.q||phase==='serve'||elapsed<(from.renderTime||0))return b;
  const f=cut((performance.now()-arrival)/(span*1000));
  if(f===1)return b;
  const q={...b,q:BallAnimation.blend(from.q,b.q,f),renderTime:elapsed-(1-f)*span};
  if(from.serial===b.serial){
   for(let k of ['x','y','z'])q[k]=from[k]+f*(b[k]-from[k])
  }else{
   const contact=b.events.findLast(e=>e.at>=elapsed-span&&e.kind!=='cross');
   if(contact){
    let t=cut((contact.at-elapsed+span)/span,.03,.97);
    for(let k of ['x','y','z'])q[k]=f<t?from[k]+(contact[k]-from[k])*f/t:contact[k]+(b[k]-contact[k])*(f-t)/(1-t)
   }
  }
  return q
 }
 return {receive,sample}
})();

// Isolated ball sandbox. Never changes the match, camera, kits or lobby.
const BallLab=(()=>{
 const cases=['Xoay tại chỗ','Tung bóng','Bay chậm','Bay nhanh','Xoáy ngang','Đập xuống sân','Chạm lưới','Chắn bóng'];
 const notes=['Nhấn Dừng để quan sát đường ghép.','Quan sát lúc bóng lên đến đỉnh.','Chuyền hai với độ xoáy nhẹ.','Nhảy phát với tốc độ cao.','Cùng một đích, bóng lượn sang bên.','Đập bóng từ trên cao xuống sân.','Bóng bật khỏi thân lưới.','Bóng bật lại khi gặp tay chắn.'];
 const angles=[1.32,.36,2.54,-1.28],len=6.85,width=3.36;
 let index=0,p,path=[],clock=0,carry=0,paused=false,slow=false,view=0,hands=[],contacts=[],airTime=0;
 function open(){scene='ballLab';view=0;slow=false;start(0)}
 function start(i=index){
  index=i;clock=carry=airTime=0;paused=false;contacts=[];path=[];hands=[];
  const shot=(x,y,z,X,Z,t,kind,force,bend=0)=>{
   p=BallPhysics.create(x,y,z);
   BallPhysics.aimAt(p,pos(X,Z),t,kind,force,bend);
   BallEffects.emit(p,'hit',0,force)
  };
  if(i===0){p=BallPhysics.create(0,2.4,2.1);p.omega=[.81,1.63,-.36]}
  if(i===1){p=BallPhysics.create(.08,1.03,4.3);BallPhysics.launch(p,'toss',.11,11.92,-.7,.74)}
  if(i===2)shot(.35,1.7,5.4,-.14,1.16,1.44,'set',.21);
  if(i===3)shot(-1.2,4.66,6.29,.75,-5.97,.61,'jumpServe',.98);
  if(i===4)shot(-1.54,4.21,6,1.35,-5.86,.99,'spike',.8,10);
  if(i===5)shot(-.4,4.45,1.67,-.23,-5.54,.355,'spike',1);
  if(i===6)shot(-.91,1.69,5.36,.65,-4.84,.54,'serve',.6);
  if(i===7){
   shot(-.28,4.12,3.72,-.28,-5.59,.53,'spike',.91);
   hands=[-1,1].map(j=>({x:.28*j,y:3.2,z:-.5,r:.156,kind:'palm',side:-1,lift:1.4}))
  }
 }
 function key(k){
  if(/^Digit[1-8]$/.test(k))start(+k.slice(-1)-1);
  if(k==='Space')paused=!paused;
  if(k==='KeyR')start();
  if(k==='KeyC')view=(view+1)%angles.length;
  if(k==='KeyS')slow=!slow;
  if(k==='Escape')scene='home'
 }
 function step(){
  clock+=dt;
  if(index===0){p.q=BallAnimation.rotation(p.q,p.omega,dt);return}
  BallPhysics.step(p,dt,{width,parts:hands,
   onCross:q=>BallEffects.emit(q,'cross',clock,.42),
   onHit:(kind,q,obj,v)=>{
    if(kind==='ground'&&!airTime)airTime=clock;
    if(v>1.5)BallEffects.emit(q,kind,clock,v/15);
    if(kind==='palm')hands=[];
    contacts.push({kind,clock,vy:q.vy,vz:q.vz});
   }
  });
  BallEffects.record(p,path,clock);
  if(clock>(airTime?airTime+1.06:4.2))start()
 }
 function stage(){
  const angle=angles[view],sn=sin(angle),cs=cos(angle),elev=view===2?.59:.352;
  const snp=sin(elev),csp=cos(elev);
  const project=(x,y,z)=>{
   const h=y-2.12,d=z*cs+x*sn;
   let k=1050/(24-d*csp-h*snp);
   return [612+(x*cs-z*sn)*k,334+(d*snp-h*csp)*k,k]
  };
  const eye=[sn*csp*24-p.x,2.12+snp*24-p.y,cs*csp*24-p.z];
  c.save();c.beginPath();c.roundRect(252,114,716,451,25);c.clip();
  rect(252,114,716,452,grad(0,114,0,564,'#13233d','#254a62'));
  oval(610,508,636,310,grad(0,205,0,544,'#16b5b2','#24e4ce'));
  let corners=[[width,-len],[width,len],[-width,len],[-width,-len]];
  poly(corners.map(([x,z])=>project(x,0,z)),grad(0,238,0,568,'#ff941e','#ffbd47'),white,2.5);
  const line3=(x,y,z,X,Y,Z,col,w)=>{
   let a=project(x,y,z),b=project(X,Y,Z);line(a[0],a[1],b[0],b[1],col,w)
  };
  for(let j of [-1,0,1])line3(-width,0,j*2.39,width,0,j*2.39,white,1.7);
  const [x,y,k]=project(p.x,0,p.z);
  oval(x,y,k*R*1.21,k*R*.5,'#30212a58');
  if(index===4){
   for(let i=0;i<=28;i++){
    let t=i/28,[X,Y]=project(-1.54+2.89*t,.02,6-11.86*t);
    oval(X,Y,1.8,1.55,'#fff7cd')
   }
  }
  function net(){
   for(let i=0;i<=32;i++)line3((i/16-1)*width,1.28,0,(i/16-1)*width,NET,0,'#182646c0',.84);
   for(let y=1.28;y<NET;y+=.175)line3(-width,y,0,width,y,0,'#182646bc',1);
   for(let j of [-1,1]){
    line3(j*width,0,0,j*width,NET+.12,0,'#1740a2',6);
    line3(j*width,NET,0,j*width,NET+.52,0,white,2.4)
   }
   line3(-width,NET,0,width,NET,0,white,3.3)
  }
  function blocker(){
   let [X,Y,K]=project(0,1.02,-.925);
   let man={...mannequin(looks[2]),y:1.02,vy:0,pose:.2,motion:'block',ai:10};
   avatar(man,X,Y,K,-angle,elev);
   const [a,d]=project(0,0,-.925);oval(a,d,15,6,'#59273745')
  }
  if(index===7&&cs>0)blocker();
  net();
  if(index===7&&cs<=0)blocker();
  BallEffects.draw(p,path,clock,project,eye);
  c.restore();
  return eye
 }
 function render(delta){
  if(!paused){
   carry+=delta*(slow?.25:1);
   while(carry>=dt){carry-=dt;step()}
  }
  rect(0,0,1280,720,'#0c1932');
  txt('Thử bóng 3D',32,53,37,white,'left');
  txt('VOLLEY CLUB',1238,52,21,'#68e6dc','right');
  for(let i=0;i<8;i++){
   const Y=114+57*i,sel=index===i;
   let hover=zone(24,Y,210,51,()=>start(i),cases[i]);
   rect(24,Y,210,51,sel?'#ffde43':hover?'#2d4868':'#1b3050',13);
   rect(34,Y+10,32,31,sel?'#11213b':'#314b70',8);
   txt(i+1,50,Y+25,16,sel?'#ffdf49':white);
   txt(cases[i],78,Y+25,17,sel?ink:white,'left',800)
  }
  const eye=stage();
  txt(cases[index],275,147,23,white,'left');
  txt('GÓC '+(view+1)+' / 4',946,147,14,'#8feee6','right');
  rect(986,114,269,451,'#192f50',24);
  txt('CẬN CẢNH',1120,148,15,'#98c5e1','center',800);
  oval(1120,276,105,105,'#102441','#446184',1.3);
  BallModel.draw(1120,276,89,p.q,eye);
  const speed=BallPhysics.speed(p);
  for(let [i,title,data] of [[0,'Vận tốc',(speed*3.6).toFixed(1)+' km/h'],[1,'Độ cao',p.y.toFixed(2)+' m'],[2,'Độ xoáy',(hypot(...p.omega)/TAU).toFixed(2)+' vòng/s']]){
   const Y=419+i*53;line(1007,Y-25,1232,Y-25,'#344a69',1);
   txt(title,1007,Y,15,'#b1cde2','left',700);txt(data,1232,Y,18,white,'right')
  }
  txt(notes[index],250,596,18,'#b4d8ed','left',700);
  if(paused)txt('ĐANG DỪNG',1240,595,15,'#ffde43','right');
  btn(24,627,207,57,'Về menu',()=>scene='home','#263c60',white,20);
  btn(251,627,175,57,paused?'Tiếp tục':'Dừng',()=>key('Space'),'#ffde43',ink,20);
  btn(444,627,155,57,'Phát lại',()=>start(),white,ink,19);
  btn(617,627,174,57,slow?'Tốc độ ×0,25':'Tốc độ ×1',()=>key('KeyS'),slow?'#80ffd7':white,ink,18);
  btn(810,627,159,57,'Góc nhìn',()=>key('KeyC'),white,ink,19);
  txt('1–8   /   Space   /   R   /   S   /   C',1120,656,15,'#9bbbd7')
 }
 return {open,render,key,start,step,state:()=>({index,p,path,clock,contacts,paused,view})}
})();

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
 let s=drop.z>0?1:-1,count=s===owner?hits+1:1,ours=players.filter(p=>p.s===s&&!p.exhausted),theirs=players.filter(p=>p.s!==s&&!p.exhausted);
 let ht=count>=3?3.46:count===2?1.91:1.49,tm=when(ht),at=predict(tm>0?tm:max(0,when(R)));
 at.x+=rn()*err();at.z=s*max(.34,at.z*s+rn()*err());
 for(let p of players){
 p.delay=.095+.088*(2-diff)+rand()*.089;
 p.goal=pos(p.home.x+cut(.24*drop.x,-1.6,1.6),p.home.z);
 }
 let r=closest(ours.filter(p=>p!==last||n===1||action==='block'),p=>dist(p,at)+max(0,p.down)*5+(p.y?1.2:0)-(human(p)?.36:0));
 if((abs(drop.x)>W+.22||abs(drop.z)>L+.22)&&owner!==s&&diff>0)r=null;
 let early=count===2&&r&&!human(r)&&abs(at.z)<3&&theirs.every(p=>abs(p.z)>3||p.down>0)&&rand()<[0,.16,.47][diff];
 let smash=count>=3||early||n>1&&ours.length<2;
 let wall=smash&&abs(at.z)<4.85&&!(n===1&&!diff)?closest(theirs,p=>abs(p.x-at.x)+abs(p.z)):null;
 if(wall){
 let mark=cut(.78*at.x,-W+.26,W-.26);
 wall.goal=pos(mark,-.35*s);
 for(let p of theirs)if(p!==wall)p.goal=pos(cut(p.home.x*.78-.22*mark,-W+.46,W-.46),-s*max(.49*L,abs(p.home.z)));
 }
 let target,partner;
 if(r){
  // Approach from behind so the contact is in front of the hitter.
  r.goal=smash&&!human(r)?pos(at.x,at.z+s*.65):at;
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
 if(p.exhausted){walk(p,0,0,false,false);return}
 p.load=p.preparing=p.wind=0;
 if(phase==='serve'&&p===server)p.preparing=.68*cut((clock-.65)/.7);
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
  if(plan.smash&&tm<.82&&tm>.418&&!p.y&&d<2.5)p.wind=cut((.82-tm)*1.8);
  else if(!p.y)p.wind=0;
  if(plan.smash&&p.y)p.load=cut(1-tm*1.9);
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
  toss(jumpServe?.73:.36);return
 }
 if(phase==='toss'&&p===server){
  if(!serveGoal)serveGoal=pos(0,-p.s*L*.7);
  const until=when(3.69);
  if(jumpServe&&!p.y&&until>0&&until<.91){
   p.wind=cut((.91-until)*1.48);
   if(until<.46)jump(p,.76);
  }
  p.load=cut(1-when(jumpServe?3.65:1.8)*1.86);
  if(b.vy<0&&(!jumpServe||until<.055))touch(p,jumpServe&&p.y?'spike':'bump',serveGoal,.55+.2*diff);
  return
 }
 if(phase!=='live')return;
 if(p.y&&p.motion==='block'&&p.pose>0&&p.s!==owner&&touch(p,'block',pos(-p.x,-p.s*L*.76)))return;
 if(!go||!plan||age<.19||b.vy>0||p.cd>0)return;
 let t=plan.target;
 if(p.dive>0)touch(p,'dig',t);
 else if(plan.smash){
  if(p.y&&b.y-p.y<=2.35)touch(p,'spike',t,.5+diff*.175,0,rand()<.12?-1:0);
  else if(!p.y&&b.y<=(dist(p,b)<.65?2.245:1.82))touch(p,'bump',t);
 }else if(plan.count===1&&b.y<=(dist(p,b)<.81?2.24:1.57))touch(p,'bump',t);
 else if(plan.count===2&&b.y<=2.245)touch(p,'set',t,.24)
}
function primary(on){
 if(me.exhausted)return;
 if(typeof online!=='undefined'&&online.mode==='guest'){netAction(0,on);return}
 if(phase==='serve'&&me===server){
  if(on){prep=true;tossForce=0}
  else if(prep){prep=false;toss()}
 }else{hold=on;if(on){left=.38;charge=.02}}
}
function secondary(on){
 if(me.exhausted)return;
 if(typeof online!=='undefined'&&online.mode==='guest'){netAction(3,on);return}
 guard=on;
 if(!on)return;
 if(me.y){right=.29;act(me,'block',.38)}
 else if(phase==='live')dive(me,drop);
}
function controls(){
 if(me.exhausted){walk(me,0,0,false,false);return}

 left-=dt;setkey-=dt;right-=dt;
 if(prep)tossForce=cut(tossForce+dt*1.27);
 if(me.wind>0)me.wind=cut(me.wind+dt*1.63);
 if(hold||setting)charge=cut(charge+dt*1.88);
 else if(left<=0&&setkey<=0)charge=0;
 me.preparing=prep?tossForce:0;
 me.load=hold||setting||left>0||setkey>0?charge:0;
 if(guard&&me.y){right=.14;act(me,'block',.21)}
 let dx=(keys.KeyD||keys.ArrowRight?1:0)-(keys.KeyA||keys.ArrowLeft?1:0)+dirX;
 let dz=(keys.KeyS||keys.ArrowDown?1:0)-(keys.KeyW||keys.ArrowUp?1:0)+dirZ;
 walk(me,dx,dz,keys.KeyR||me.dash>0,keys.ShiftLeft||keys.ShiftRight);
 if(phase!=='toss'&&phase!=='live'||me.cd>0)return;
 if(phase==='toss'&&me===server&&b.vy>0)return;
 let k=me.dive>0?'dig':right>0&&me.y?'block':setting||setkey>0?'set':hold||left>0?me.y?'spike':'bump':'';
 if(phase==='toss'&&me===server&&k==='spike'&&hold&&me.vy>1.6&&b.y-me.y>1.5)return;
 if(!k||k!=='block'&&last===me&&age<.5||k==='spike'&&hold&&me.vy>1.5&&b.vy>0)return;
 let t=aim;
 if(autoTarget&&k!=='spike'&&k!=='block'&&phase==='live'&&plan?.r===me&&plan.target)t=plan.target;
 if(touch(me,k,t,charge,Math.sign(dx),-me.s*Math.sign(dz))){
 left=setkey=right=charge=0;hold=setting=guard=false;
 }
}
function spacing(){
 if(n<2)return;
 // Teammates yield to the active receiver. Vertical separation lets a jumper clear a diver.
 for(let i=0;i<players.length;i++)for(let j=i+1;j<players.length&&players[j].s===players[i].s;j++){
  let p=players[i],q=players[j];
  if(p.exhausted||q.exhausted||abs(p.x-q.x)>.93||abs(p.z-q.z)>.93||abs(p.y-q.y)>.98||p.dive>0||q.dive>0)continue;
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
  physics()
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
const skins=['#ffddba','#f9c99c','#e49970','#ac694c','#ffe2cd','#86503c'],hairs=['#ff9607','#121020','#ffdf35','#ff79a4','#54d6b3','#9050c7','#e95930','#4476c8','#ebedf8','#9b603d','#69cfee','#822947'],tops=['#dad8d8','#f41518','#ff9908','#8f67f1','#ffbe19','#ed5798','#31466b','#45c8d5'];
function mannequin(kit){return {kit,ai:0,down:0,vx:0,vz:0,pose:0,y:0,step:0,wind:0,land:0}}

// Small offline 3D renderer. Draw jointed solids in an orthographic camera
// at each athlete's perspective scale. A depth buffer resolves overlaps.
const toon=(()=>{
 let im,rgba,depth,part,width,height;
 const cache=new Map(),scratch=new Float32Array(1800);
 let px,originX,originY,cs,sn,ce,se,ct,st,ground,lean,stretch,headY,headZ,look,lookSin,lookCos;
 const solids=[],colours=new Map();
 function start(s,yaw,pitch,tilt,base,bend,squash,neck,chin,lookUp){
  solids.length=0;
  px=min(320,Math.ceil(s*(s>135?1.34:s>85?1.43:1.48)));
  cs=cos(yaw);sn=sin(yaw);ce=cos(pitch);se=sin(pitch);
  ct=cos(tilt);st=sin(tilt);ground=base;lean=bend;stretch=squash;
  headY=neck;headZ=chin;look=lookUp;lookSin=sin(look);lookCos=cos(look);
 }
 function project(x,y,z,mode){
  if(mode===2){
   const Y=y;y=headY+y*lookCos-z*lookSin;z=headZ+Y*lookSin+z*lookCos;
  }else if(mode===1){
   z+=lean*max(0,y-.59);y-=stretch;
  }
  const v=ground+y*ct-z*st,w=y*st+z*ct,h=w*cs-x*sn;
  return [x*cs+w*sn,h*se-v*ce,v*se+h*ce]
 }
 const diff=(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]];
 function blob(x,y,z,w,h,d,color,id,mode=0){
  let a=project(x,y,z,mode);
  solids.push([a,diff(project(x+w,y,z,mode),a),diff(project(x,y+h,z,mode),a),diff(project(x,y,z+d,mode),a),color,id,-1,max(w,h,d)]);
 }
 function rod(A,B,r,t,color,id,mode=0,axial=false){
  let a=project(...A,mode),b=project(...B,mode),v=diff(b,a),len=hypot(...v)||1;
  let [x,y,z]=v.map(i=>i/len),q=hypot(x,z);
  let ux=q>1e-5?z/q:1,uz=q>1e-5?-x/q:0;
  const U=[ux*r,0,uz*r],V=[uz*y*r,(z*ux-x*uz)*r,-ux*y*r];
  solids.push([a,U,v,V,color,id,t/r,max(r,t),axial])
 }
 function geometry(n,m,ratio){
  const key=n+':'+m+':'+ratio;
  if(cache.has(key))return cache.get(key);
  const verts=[],faces=[];
  for(let i=0;i<=m;i++){
   const a=(i/m-.5)*PI,rad=ratio<0?cos(a):i?ratio:1,y=ratio<0?sin(a):i;
   for(let j=0;j<n;j++)verts.push(rad*cos(TAU*j/n),y,rad*sin(TAU*j/n))
  }
  for(let i=0;i<m;i++)for(let j=0;j<n;j++){
   let a=(i*n+j)*3,b=(i*n+(j+1)%n)*3,d=a+3*n,e=b+3*n;
   faces.push(a,b,d,d,b,e)
  }
  if(ratio>=0){
   const b=n*3;
   for(let j=1;j<n-1;j++)faces.push(0,j*3,(j+1)*3,b,b+(j+1)*3,b+j*3)
  }
  let geo=[new Float32Array(verts),new Uint16Array(faces)];cache.set(key,geo);return geo
 }
 function shades(color){
  if(colours.has(color))return colours.get(color);
  let k=parseInt(color.slice(1),16);
  let list=[.74,.87,1,1.05].map(m=>{
   let channel=x=>min(255,round(m*(x&255)));
   return (255<<24)|(channel(k)<<16)|(channel(k>>8)<<8)|channel(k>>16);
  });
  colours.set(color,list);return list
 }
 function triangle(i,j,k,inks,id){
  const a=scratch[i],b=scratch[i+1],c=scratch[i+2];
  const u=scratch[j]-a,v=scratch[j+1]-b,w=scratch[j+2]-c;
  const l=scratch[k]-a,m=scratch[k+1]-b,h=scratch[k+2]-c;
  const nz=u*m-v*l;
  if(abs(nz)<.0001)return;
  const nx=v*h-w*m,ny=w*l-u*h;
  const light=(-.37*nx-.78*ny+.50*nz)*Math.sign(nz)/sqrt(nx*nx+ny*ny+nz*nz);
  const color=inks[light<-.37?0:light<.03?1:light<.78?2:3];
  const x0=max(0,Math.ceil(a+min(0,u,l))),x1=min(width-1,floor(a+max(0,u,l)));
  const y0=max(0,Math.ceil(b+min(0,v,m))),y1=min(height-1,floor(b+max(0,v,m)));
  const f=m/nz,g=-v/nz,step=w*f+h*g;
  for(let y=y0;y<=y1;y++){
   let q=(x0-a)*f-(y-b)*l/nz,r=(x0-a)*g+(y-b)*u/nz,z=c+q*w+r*h;
   for(let x=x0,d=y*width+x0;x<=x1;x++,d++,q+=f,r+=g,z+=step){
    if(q>=-1e-5&&r>=-1e-5&&q+r<=1.00001&&z>depth[d]){
     depth[d]=z;rgba[d]=color;part[d]=id
    }
   }
  }
 }
 function render(u,v,s,frame){
  let x0=Infinity,y0=Infinity,x1=-Infinity,y1=-Infinity;
  for(const [a,U,V,T,col,id,r,R] of solids){
   let X=a[0]+(r<0?0:V[0]),Y=a[1]+(r<0?0:V[1]);
   x0=min(x0,a[0]-R,X-R);y0=min(y0,a[1]-R,Y-R);
   x1=max(x1,a[0]+R,X+R);y1=max(y1,a[1]+R,Y+R);
  }
  const pad=6+Math.ceil(.021*px);
  originX=pad-floor(x0*px);originY=pad-floor(y0*px);
  const w=pad+originX+Math.ceil(x1*px),h=pad+originY+Math.ceil(y1*px);
  const layer=frame.layer||(frame.layer=document.createElement('canvas'));
  if(layer.width<w||layer.height<h||!frame.ctx){layer.width=Math.ceil(w/32)*32;layer.height=Math.ceil(h/32)*32;frame.ctx=layer.getContext('2d')}
  const ctx=frame.ctx;
  if(!im||width<w||height<h){
   width=max(width||0,Math.ceil(w/64)*64);
   height=max(height||0,Math.ceil(h/64)*64);
   im=ctx.createImageData(width,height);rgba=new Uint32Array(im.data.buffer);
   depth=new Float32Array(width*height);part=new Uint8Array(width*height);
  }
  for(let y=0;y<h;y++){
   const i=y*width;
   depth.fill(-1e6,i,i+w);part.fill(0,i,i+w);rgba.fill(0,i,i+w);
  }
  for(const [A,U,V,T,col,id,r,R] of solids){
   const detail=px*R;
   const n=detail>53?22:detail>26?16:detail>11?10:detail>5?7:5;
   let [points,index]=geometry(n,r<0?Math.ceil(n*.57):1,r);
   for(let i=0;i<points.length;i+=3){
    const x=points[i],y=points[i+1],z=points[i+2];
    scratch[i]=originX+px*(A[0]+U[0]*x+V[0]*y+T[0]*z);
    scratch[i+1]=originY+px*(A[1]+U[1]*x+V[1]*y+T[1]*z);
    scratch[i+2]=px*(A[2]+U[2]*x+V[2]*y+T[2]*z)
   }
   const inks=shades(col);
   for(let i=0;i<index.length;i+=3)triangle(index[i],index[i+1],index[i+2],inks,id)
  }
  const radius=max(1,round(px*.012)),offset=width*radius,d=max(1,round(px*.007)),row=d*width;
  for(let y=radius;y<h-radius;y++){
   let j=y*width+radius;
   for(let x=radius;x<w-radius;x++,j++){
    const tag=part[j];
    if(!tag){
     if(part[j-radius]||part[j+radius]||part[j-offset]||part[j+offset])rgba[j]=0xff211518;
    }else if(tag!==31){
     if(!part[j-d]||!part[j+d]||!part[j-row]||!part[j+row]||
       tag!==part[j+d]&&tag!==30&&part[j+d]<30||tag!==part[j+row]&&tag!==30&&part[j+row]<30)rgba[j]=0xff211518
    }
   }
  }
  ctx.putImageData(im,0,0,0,0,w,h);
  Object.assign(frame,{originX,originY,w,h,px});let k=s/px;
  c.drawImage(layer,0,0,w,h,u-originX*k,v-originY*k,w*k,h*k)
 }
 return {start,blob,rod,render}
})();

const portraits=new Map();
function avatar(p,u,v,S,yaw,el=0,hero=false,headOnly=false){
 if(S<=0||u+S*2<0||u-S*2>1280||v+S*2<0||v-S*3>720)return;
 const kit=p.kit,skin=skins[kit.skin],hair=hairs[kit.tone],shirt=tops[kit.top];
 const black='#1a1421',navy='#182751',shorts=kit.acc===4?'#40b4f5':kit.acc===3?'#ff970d':'#242631';
 const speed=cut(hypot(p.vx,p.vz)/6),run=sin(p.step)*speed;
 let charge=max(p.wind,p.load||0,p.preparing||0);
 const jumpUp=p.y>0,air=jumpUp||hero;
 const motion=p.pose>0?p.motion:'',spike=motion==='spike'||hero;
 const flop=p.exhausted?p.fall:p.down>0?cut(min((.96-p.down)*6,p.down*4)):0;
 const swing=spike?hero?.48:cut(1-p.pose/.44):0;
 const pull=jumpUp&&!spike?max(p.load||0,p.vy>0?.45:0):0;
 const hit=p.impact,hand=hero?-1:hit&&spike?(hit.x<0?-1:1):p===server&&phase==='toss'?1:-1;
 const actTime=motion&&p.duration?p.duration-p.pose:0;
 const bend=.12*speed+.26*charge+(motion==='bump'?.35:0)+.22*sin(swing*PI)-.21*pull;
 const squash=(jumpUp?0:.19*charge+.035*abs(run)+.095*cut(p.land/.2))*(1-flop);
 const tuck=motion==='spike'?cut((p.pose-.235)/.105):0;
 const neck=1.56-.205*tuck-squash+.016*sin(time*3+p.ai*1.6)*(1-flop);
 const lift=.385*flop,chin=bend*.89-.225*tuck;
 const tilt=flop*1.53+(hero?-.22:air?-.15*pull:0);
 const lookUp=(jumpUp||motion==='toss'||p.preparing?-.26:0)-.14*charge+.16*flop;
 const playing=!!p.s,small=playing&&p!==me;
 const key=playing?p.ai:hero?'cover':S>160?'doll':u+'_'+v;
 let frame=portraits.get(key);
 if(!frame){frame={};portraits.set(key,frame)}
 const cacheKey=[...Object.values(kit),round(S/(small?8:3)),round(yaw*(small?12:36)),round(el*23),motion,round(actTime*28),round(swing*14),round(charge*16),round(flop*9),round(run*9),round(squash*80),round(pull*10),round(neck*45),p.exhausted,air,headOnly,phase==='serve'&&p===server,(time+.71*p.ai)%5.5>5.379].join('/');
 if(frame.layer&&(cacheKey===frame.cacheKey||small&&time-frame.at<.035&&frame.motion===motion&&abs(frame.flop-flop)<.1)){
  const {layer,originX,originY,w,h,px}=frame;
  let k=S/px;c.drawImage(layer,0,0,w,h,u-originX*k,v-originY*k,w*k,h*k);return
 }
 frame.cacheKey=cacheKey;frame.at=time;frame.motion=motion;frame.flop=flop;
 toon.start(S,yaw,el,tilt,lift,bend,squash,neck,chin,lookUp);
 const {blob,rod}=toon;
 if(!headOnly){
  // Two-link knees fold while charging and trail the hip during a jump.
  for(let side of [-1,1]){
   let stride=side*run,flex=air?(side===1?.92:.48):0;
   let hip=[side*.113,.521-squash,0];
   let foot=[side*(.133+.07*flex+.062*charge),.067+.13*max(0,-stride)+.19*flex,.32*stride-.35*flex-.035*charge];
   let knee=[side*(.143+.046*charge),.328-squash*.52+.071*flex+.062*max(0,-stride),.133*stride+.112*charge+.074*flex+.026];
   rod(hip,knee,.066,.052,skin,3+side);rod(knee,foot,.052,.045,skin,3+side);
   blob(...knee,.052,.054,.053,skin,3+side);
   blob(foot[0],foot[1],foot[2]+.038,.088,.069,.132,kit.acc===3?navy:kit.acc===4?'#b36c2f':'#858595',5);
   rod([side*.125,.46,0],[side*.108,.68,0],.125,.13,shorts,6,1);
  }
  rod([0,.652,0],[0,1.104,0],.226,.197,shirt,7,1);
  blob(0,1.095,0,.199,.083,.19,shirt,7,1);
  rod([0,1.09,0],[0,1.235,0],.076,.066,skin,8,1);
  if(kit.trim===2)for(let j of [-1,1])rod([j*.13,.673,.18],[j*.13,1.095,.148],.016,.013,white,30,1);
  // Numbers on the front and back follow the tilt of the jersey.
  let str=String(kit.num||1),size=str.length>1?.76:1;
  let seg=[[-1,2,1,2],[1,2,1,0],[1,0,1,-2],[1,-2,-1,-2],[-1,-2,-1,0],[-1,0,-1,2],[-1,0,1,0]];
  for(let side of [-1,1]){
   if(side===1&&kit.acc!==4&&kit.trim===0)continue;
   for(let i=0;i<str.length;i++){
    let num=Number(str[i]);
    const point=(x,y)=>{
     let X=(i-(str.length-1)*.5)*.133+.060*size*(x-(num===1?.68:0)),Y=.87+y*.05*size;
     return [side*X,Y,side*sqrt(max(.006,(.226-(Y-.652)*.064)**2-X**2))]
    };
    if(num===1){
     rod(point(-.43,1.6),point(1,2),.017*size,.017*size,gold,30,1);
     rod(point(.02,-2),point(1.96,-2),.017*size,.017*size,gold,30,1)
    }
    for(let bit of ['012345','12','01643','01623','5612','05623','056234','012','0123456','015623'][num]){
     let [x,y,X,Y]=seg[bit];rod(point(x,y),point(X,Y),.018*size,.018*size,kit.trim===1?gold:white,30,1)
    }
   }
  }
  const prep=p.preparing||0;
  for(let side of [-1,1]){
   let x=.405+charge*.07,y=.77+.081*side*run,z=.052-.37*side*run;
   if(flop){x=.292;y=1.98;z=.17}
   else if(motion==='block'||motion==='set'){x=.28;y=motion==='block'?2.18:1.923;z=.425}
   else if(motion==='bump'||motion==='dig'){x=.132;y=.95+(.37-p.pose)*.86;z=.65}
   else if(motion==='toss'){x=.28;y=side===1?1.77:.86;z=.418}
   else if(spike){
    if(side===hand){
     if(hero){x=.58;y=2.02;z=.36}
     else {
      const f=1-(1-swing)**2;
      x=.32+.19*f;y=2.13-1.25*f;z=.36+.44*sin(f*PI);
     }
    }
    else{x=.489;y=1.02+.146*sin(swing*PI);z=.16}
   }else if(air||p.load>.01){
    x=.47;
    if(side===hand){y=1.21+.68*charge;z=-.35*charge}
    else{y=.97+.53*charge;z=.4*charge}
   }else if(prep){x=.42-.19*prep;y=.86-.06*prep;z=.417}
   else if(phase==='serve'&&p===server&&side===1){x=.46;y=.82;z=.3}
   else if(charge){x=.445;y=.767+.19*charge;z=-.38*charge}
   if(hit&&!flop&&actTime<.17&&(['bump','set','serve'].includes(motion)||spike&&side===hand)){
    const k=1-cut(actTime/.17),spread=spike?0:.13;
    x+=(cut(side*hit.x+spread,-.52,.89)-x)*k;
    y+=(cut(hit.y-.16,.23,2.23)-y)*k;
    z+=(cut(hit.z,-.5,.9)-z)*k;
   }
   blob(x*side,y,z,.14,.143,.14,skin,side===1?10:11,1)
  }
 }
 // Face, ears and hair have independent 3D geometry in the head frame.
 const B=(x,y,z,w,h,d,col,id=12)=>blob(x,y,z,w,h,d,col,id,2);
 const T=(a,b,r,t,col,id=13)=>rod(a,b,r,t,col,id,2);
 B(0,0,0,.408,.379,.375,skin);
 for(let side of [-1,1])B(.392*side,-.094,.017,.076,.09,.072,skin);
 const crown=kit.hair,hat=kit.acc===4,band=kit.acc===3;
 B(0,.128,-.068,.443,.347,.406,hair,13);
 B(0,.054,-.182,.411,.336,.287,hair,13);
 const count=[10,13,9,12,8,8,12,10][crown];
 for(let i=0;i<count;i++){
  const a=i*TAU/count,x=cos(a),z=sin(a),f=.5+.5*sin(i*37.33+1);
  const spiky=crown===0||crown===1||crown===6||crown===7;
  if(spiky&&!hat){
   const length=crown===1?.61:crown===0?.51:.47;
   T([x*.302,.19,z*.276],[x*(length+.072*f)+z*.11,.191+f*.235+(crown===6?.11:0),z*length-x*.11],.159,.005,hair);
   T([x*.197,.31,z*.165],[x*.32+(crown===0?.018:.117),.475+f*(crown===0?.12:.148),z*.283],.139,.003,hair)
  }else if(!hat&&crown!==2){
   B(x*.332,.22+.05*f,z*.292,.153,.151+.042*f,.14,hair,13)
  }
  if(z<.34)T([x*.33,.152,z*.33],[x*.43,-.13-(z<0?.114:0),z*.393],.122,.006,hair);
 }
 if(crown===4||crown===5)for(let side of [-1,1]){
  B(side*.4,.195,-.25,.191,.183,.18,hair,13);
  if(crown===5)T([side*.36,.201,-.257],[side*.52,-.421,-.272],.17,.073,hair)
 }
 for(let i=-2;i<=2;i++){
  let x=i*.148,front=sqrt(max(0,.39**2-x*x));
  let low=band?.237:hat||crown===2?.033+.065*(i%2===0):crown===0?.02+.15*(i%2===0):.126;
  if(!band)T([x,.226,front*.826],[x*1.21+(i%2?.045:-.022),low,front+.014],crown===0?.083:.107,.003,hair)
 }
 if(hat){
  B(0,.297,0,.418,.262,.411,'#ffd048',14);
  T([0,.258,0],[0,.367,0],.438,.419,'#f42d20',15);
  B(0,.237,0,.564,.057,.553,'#ffbd36',14)
 }else if(kit.acc){
  const col=band?'#102e63':kit.acc===1?'#ef3040':white;
  T([0,.10,0],[0,.243,0],.456,.461,col,14);
  if(band){
   for(let i=0;i<5;i++){
    let x=(i-2)*.071,z=.471;
    T([x,.129,z+.013],[x,.223,z+.014],.042,.042,'#d5dbe7',30)
   }
   for(let i of [-1,1]){
    B(i*.129,.171,.53,.012,.012,.012,navy,31);
    T([-.309,.16,-.279],[-.386+.086*i,-.585+.121*i,-.277],.068,.045,navy,14)
   }
  }
 }
 if(cos(yaw)>-.54||abs(el)>.7){
  const Z=(x,y)=>.375*sqrt(max(0,1-(x/.408)**2-(y/.379)**2))+.008;
  function mark(x,y,X,Y,r,col=black,group=31){T([x,y,Z(x,y)],[X,Y,Z(X,Y)],r,r,col,group)}
  const shut=p.exhausted||(time+.71*p.ai)%5.5>5.379;
  for(let j of [-1,1]){
   const x=.151*j,y=-.049;
   if(kit.face===0||shut){
    mark(x-.052,y-.032,x,y+.018,.013);mark(x,y+.018,x+.048,y-.032,.013)
   }else if(kit.face===2){
    B(x,y,Z(x,y)-.014,.108,.111,.076,black,31);
    B(x,y,Z(x,y)+.001,.094,.097,.077,white,31);
    B(x,y,Z(x,y)+.064,.052,.056,.024,'#141016',31)
   }else{
    B(x,y,Z(x,y),.069,.083,.033,white,31);
    B(x-.01,y,Z(x,y)+.021,.045,.066,.027,'#165585',31);
    B(x-.01,y,Z(x,y)+.037,.029,.048,.02,navy,31);
    B(x-.024,y+.024,Z(x,y)+.055,.012,.014,.009,white,31)
   }
   if(kit.face!==2)mark(x-.053*j,.041,x+.08*j,.093,.012);
   if(band)for(let i=0;i<3;i++)mark(.228*j,-.12-i*.036,.3*j,-.094-i*.039,.006,black);
   else for(let i=0;i<3;i++)mark((.21+i*.028)*j,-.133,(.236+i*.028)*j,-.107,.007,'#e7997b')
  }
  mark(-.011,-.123,.011,-.13,.007);
  if(p.exhausted)mark(-.06,-.205,.06,-.205,.013);
  else{
   for(let i=0;i<12;i++){
    let a=i/6-1,b=a+1/6,x=.127*a,X=.127*b;
    let low=-.263+.083*a*a,low2=-.263+.083*b*b;
    mark(x,low,X,low2,.01);
    if(i>0&&i<11)mark(x,low+.005,x,-.19,.014,'#ffffff');
    mark(x,-.18,X,-.18,.008)
   }
  }
 }
 toon.render(u,v,S,frame)
}

const arenas=['Sân xanh','Bãi biển','Sân trường','Hoàng hôn','Sân thượng','Đêm neon','Nhà thi đấu'];
let cam=null;
function camera(dt){
 const side=me.s,mode=settings.view,far=mode===1,high=mode===2,close=mode===3;
 const serving=server===me&&(phase==='serve'||phase==='toss'||action==='serve'&&age<.22);
 const wide=serving&&mode===0;
 let x=far?0:cut(side*(me.x*(close?.65:.4)+b.x*.225),-W,W);
 let z=far?L+11:high?L+6.6:wide?L+10:max(L+3.92,side*me.z+(close?6.48:8.45),side*b.z+6.7);
 let y=wide?11.4:far?10.9:high?14.9:close?5.58:7.6;
 let f=(high?972:wide?924:far?965:close?778:842)*zoom;
 let top=atan2(y-max(2.6,b.y+.63),max(1,z-(b.y>2.6?side*b.z:-L))),low=atan2(y,z-max(side*me.z+.64,far?L+.51:-10));
 let a=(top+low)/2+(wide?.015:0);
 f=min(f,288/Math.tan(max(.01,(low-top)/2)));
 let t=cam?1-exp(-dt*8):1;
 if(!cam)cam={x,y,z,a,f};
 for(let k of ['x','y','z','a','f'])cam[k]+=({x,y,z,a,f}[k]-cam[k])*t;
 cam.ca=cos(cam.a);cam.sa=sin(cam.a);
 if(rawAim&&!fixedAim){
  let r=(rawAim.y-360)/cam.f,d=cam.y/max(.05,cam.sa+r*cam.ca);
  aim=pos(side*cut(cam.x+(rawAim.x-640)*d/cam.f,-W-2,W+2),side*cut(cam.z-d*(cam.ca-r*cam.sa),-L-2,L+2));
 }
 if(autoTarget&&!fixedAim&&plan?.r===me&&plan.target)aim={...plan.target};
 if(autoTarget&&!fixedAim&&phase==='live'&&plan?.r!==me)aim=pos(0,-me.s*L*.68);
}
function P(x,y,z){return V(me.s*x,y,me.s*z)}
function V(x,y,z){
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
 if(a===0){
  rect(0,0,1280,720,'#1c1e22');
  const h=V(0,0,-L-7)[1];
  oval(640-cam.x*16,h+344,1190,352,'#18e3d1');
  rect(0,h+80,1280,740,'#18e3d1');return
 }
 if(a===6){
  const h=V(0,0,-L-5)[1];
  rect(0,0,1280,720,grad(0,0,0,max(50,h),'#e3e0d9','#bdafa0'));
  rect(0,h,1280,720,'#d4a170');
  for(let i=0;i<22;i++){
   let z=-L-5+i*1.23;
   floorBox(-28,me.s*z,28,me.s*(z+1.23),i%2?'#dfa46e':'#dda775')
  }
  for(let j of [-1,1]){
   const x=j*(W+1.38),z=-L-4;
   poly([V(x,0,z),V(x+j*5.2,3.2,z),V(x+j*5.2,3.2,L+5),V(x,0,L+5)],'#373d44');
   for(let i=9;i>=0;i--){
   let x=(W+1.38+i*.52)*j,y=.32*i;
   poly([V(x,y,-L-4),V(x+j*.53,y,-L-4),V(x+j*.53,y,L+5),V(x,y,L+5)],'#6dc4a1','#39544d',1.4);
   poly([V(x,y,-L-4),V(x,y-.32,-L-4),V(x,y-.32,L+5),V(x,y,L+5)],'#31534c')
   }
  }
  for(let j of [-1,1]){
   let x=j*3.4;
   poly([V(x-.65,0,-L-5),V(x+.65,0,-L-5),V(x+.65,2.25,-L-5),V(x-.65,2.25,-L-5)],'#ae9c8c','#938877',1);
   poly([V(x-.56,.04,-L-5),V(x+.56,.04,-L-5),V(x+.56,2.14,-L-5),V(x-.56,2.14,-L-5)],'#c7b8a7');
   const [u,v,k]=V(x,.99,-L-5);rect(u-1,v-5,2,.25*k,'#847465')
  }
  line(0,h,1280,h,'#5d8b7a',4);
  return
 }
 let Y=V(0,0,-L-6)[1],horizon=360-cam.f*cam.sa/cam.ca;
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
 for(let i=0;i<26;i++)stroke3(me.s*(i-13),.01,me.s*(-L-6),me.s*(i-13),.01,me.s*(cam.z-.1),'#ffffff0e',.019);
 let edge=night?(a===5?'#ae33e8':'#09796b'):a===1?'#1a91ba':'#344985';
 for(let i=-4;i<=4;i++){
 let x=i*4.8,z=-L-5.88;
 poly([V(x,0,z),V(x,1.1,z),V(x+4.8,1.1,z),V(x+4.8,0,z)],edge);
 let [u,v,k]=V(x+2.4,.55,z);
 if(i%2)txt('VOLLEY CLUB',u,v,k*.42,white,'center',900);
 else for(let j=-2;j<=2;j++)poly([[u+k*(j*.9-.27),v-k*.34],[u+k*(j*.9+.08),v],[u+k*(j*.9-.27),v+k*.34]],null,j%2?'#a2ffbc':'#ffffffaa',k*.2);
 }
}
function court(){
 decor();let a=settings.arena,tone=['#ffa237','#ffb544','#ef835d','#f87752','#51cdd0','#bc5dfb','#e89c55'][a];
 floorBox(-W,-L,W,L,grad(0,120,0,730,tint(tone,-8),tint(tone,18),tone));
 for(let i=0;i<16;i+=2)floorBox(-W,-L+i*L/8,W,-L+(i+1)*L/8,'#ffffff0b');
 if(a===6)for(let j=0;j<60;j++){
  let x=-W+j*2*W/60;floorBox(x,-L,x+W/30,L,j%3===0?'#fff2b421':'#80240508');
  stroke3(x,.001,-L,x,.001,L,'#98623140',.011);
  for(let i=0;i<4;i++){
   let z=-L+(i+.24+sin(j*5.82)*.23)*.5*L;
   stroke3(x,.002,z,x+W/30,.002,z,'#76382240',.008)
  }
 }
 for(let j of [-1,1]){
 floorBox(j*W-.043,-L,j*W+.043,L,white);
 floorBox(-W,j*L-.043,W,j*L+.043,white);
 floorBox(-W,j*.36*L-.031,W,j*.36*L+.031,white);
 for(let k=0;k<6;k++)for(let s of [-1,1])floorBox(s*(W+.15+k*.37),j*.36*L-.02,s*(W+.36+k*.37),j*.36*L+.02,white)
 }
 floorBox(-W,-.035,W,.035,white);
 if(phase==='serve'&&server===me){
 for(let j of [-1,1])for(let i=0;i<7;i++)floorBox(j*W-.026,me.s*(L+i*.49),j*W+.026,me.s*(L+i*.49+.24),white)
 }
 for(let p of players){
 shadow(p.x,p.z,.36,'#4f293d50');shadow(p.x,p.z,.255,'#35133936')
 if(p===me){
 ring(p.x,p.z,.695,ink,.147);ring(p.x,p.z,.695,'#24eaff',.092);
 ring(p.x,p.z,.84,'#121a4e77',.065);ring(p.x,p.z,.84,p.st<.25?'#ff4633':'#65ff9e',.055,.013,-PI/2,-PI/2+TAU*p.st);
 const X=sin(p.yaw),Z=cos(p.yaw);
 poly([P(p.x+X,.024,p.z+Z),P(p.x+X*.68-.19*Z,.024,p.z+.68*Z+.19*X),P(p.x+X*.68+.19*Z,.024,p.z+.68*Z-.19*X)],white,ink,1.5)
 }else if(plan?.r===p&&p.s===me.s)ring(p.x,p.z,.52,'#eeff9d',.071)
 }
 if(phase==='live'||phase==='toss'){
 shadow(drop.x,drop.z,.52,'#ceff7040');ring(drop.x,drop.z,.57,ink,.089);ring(drop.x,drop.z,.57,'#8eff45',.06);ring(drop.x,drop.z,.29+.13*cos(time*9),white,.044)
 }
 if(phase!=='point'&&phase!=='end'){
 ring(aim.x,aim.z,.42,ink,.106);ring(aim.x,aim.z,.42,'#ff4e99',.073);ring(aim.x,aim.z,.16,white,.052);
 for(let j of [-1,1]){stroke3(aim.x+.36*j,.02,aim.z,aim.x+.58*j,.02,aim.z,pink,.065);stroke3(aim.x,.02,aim.z+.36*j,aim.x,.02,aim.z+.58*j,pink,.065)}
 }
 const visible=online.mode==='guest'?BallView.sample():b;
 const radius=R*(.96+cut(visible.y/6)*.54);
 shadow(visible.x,visible.z,radius*1.22,'#48201729');
 shadow(visible.x,visible.z,radius,visible.y<1?'#421a217d':'#48201745');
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
 const side=me.s;
 let [u,v,s]=P(p.x,p.y,p.z),el=atan2(cam.y-p.y-1,cam.z-side*p.z),yaw=p.yaw+(side<0?PI:0)-atan2(cam.x-side*p.x,cam.z-side*p.z);
 const power=max(p.wind,p.load,p.preparing);
 if(!p.exhausted&&power>.04){
  const [x,y,k]=P(p.x,p.y+.81,p.z);
  c.save();c.translate(x,y);
  const radius=k*(.62+.16*power+.027*cos(time*26));
  const aura=c.createRadialGradient(0,0,0,0,0,radius*1.25);
  aura.addColorStop(0,'#ffffff00');aura.addColorStop(.64,power>.8?'#ffed6385':'#65fcff77');aura.addColorStop(1,'#ffffff00');
  oval(0,0,radius*1.25,radius*1.25,aura);
  for(let i=0;i<11;i++){
   let a=i*TAU/11+.4*sin(i*14),f=(time*2.3+i*.337)%1;
   let X=cos(a)*k*(.27+.46*f),Y=(.62-f*1.65)*k;
   c.globalAlpha=sin(f*PI)*power;
   line(X,Y,X*.92,Y+k*(.09+.26*f),white,max(1.5,.032*k));
  }
  c.restore()
 }
 if(!p.exhausted&&(hypot(p.vx,p.vz)>4.8&&!p.y||p.land>0||p.vy>6)){
  for(let i=0;i<6;i++){
   let a=i*2.4,f=(i*.362+time*2.71)%1;
   let [x,y,k]=P(p.x+cos(a)*f*.51-p.vx*f*.076,.018+.21*f,p.z+sin(a)*f*.47-p.vz*f*.076);
   c.globalAlpha=(1-f)*.8;oval(x,y,k*(.046+f*.09),k*(.041+f*.075),'#fffffa')
  }c.globalAlpha=1
 }
 avatar(p,u,v,s*1.03,yaw,el);
 if(!p.exhausted&&power>.1){
  const [x,y,k]=P(p.x,p.y+.9,p.z);
  c.save();c.translate(x,y);c.rotate(time*5);
  for(let i=0;i<3;i++){
   c.beginPath();c.arc(0,0,k*.77,TAU*i/3,TAU*i/3+1.6*power);
   fill(null,power>.87?'#ffeb4a':white,.054*k)
  }
  c.restore()
 }
}
function frameScene(delta){
 camera(delta);court();
 let sorted=[{z:0,draw:net},...players.map(p=>({z:me.s*p.z,draw:()=>displayPlayer(p)}))];
 sorted.sort((a,b)=>a.z-b.z).forEach(o=>o.draw());
 drawBall();
 for(let p of players)if(p!==me&&(p.s===me.s||p.online)&&phase!=='point'){
 let [x,y,s]=P(p.x,p.y+(p.exhausted?.95:2.43),p.z);
 if(flash>0&&fx.length){
  let [a,d]=P(fx[0].x,fx[0].y,fx[0].z);
  if(abs(a-x)<115&&y<d+26&&y>d-116)continue
 }
 if(dist(p,me)<1.25||hypot(x-P(b.x,b.y,b.z)[0],y-P(b.x,b.y,b.z)[1])<64||y<84)continue;
 txt(p.exhausted?'Hết lực':p.name+(p.online?'':' · CPU'),x,y,14,p.exhausted?'#ffbe73':white,'center',800,ink,3.4)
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
 txt(t,x,y+10,sz,ink,'center',900,ink,19,family);
 txt(t,x,y,sz,color,'center',900,ink,18,family);txt(t,x,y,sz,color,'center',900,color,3,family);c.letterSpacing='0px'
 }
 word('VOLLEY',0,-55,116,white);word('CLUB',-2,54,127,'#31baff');c.restore()
}
function home(){
 backdrop();logo();topButtons();
 let lift=sin(time*2.45)*12;
 oval(906,642,144+lift,18,'#0b236657');avatar(mannequin(outfit),979,578+lift,203,-.27,.025,true);
 volley(735,130+8*cos(time*2.45),83,time*.78);
 btn(114,388,453,88,'Vào sân',()=>scene='setup',blue,white,38,'play');
 btn(114,504,218,70,'Nhân vật',openLocker,white,ink,26,'jersey');
 btn(349,504,218,70,'Cách chơi',()=>{previous=scene;scene='help'},white,ink,23,'help');
 btn(114,595,453,65,'Multiplayer',netOpen,'#142c59',white,27);btn(35,27,195,51,'Thử bóng 3D',BallLab.open,white,ink,21);txt('V4 · 3D',1227,683,15,white,'right',900,ink,3)
}
function panel(x,y,w,h){rect(x,y+8,w,h,ink,32);rect(x,y,w,h,'#f6faff',32,ink,4)}
function start(){if(online.mode==='guest'){netOpen();return}if(online.mode==='host'){netStart();return}save();scene='match';cam=null;statsOpen=false;newMatch()}
function choose(x,y,w,h,t,yes,fn){let over=zone(x,y,w,h,fn,t);
 rect(x,y,w,h,yes?blue:over?'#daecff':white,14,yes?ink:'#d2dbec',yes?2.6:2);txt(t,x+w/2,y+h*.47,t.length>10?17:21,yes?white:ink)
}
function setupScreen(){
 backdrop();panel(177,35,926,636);txt('Tùy chọn trận đấu',232,92,39,ink,'left');
 let row=(y,label,items,key,cols=items.length)=>{
 txt(label,232,y+23,22,ink,'left');items.forEach((v,i)=>{
  let w=611/cols;choose(443+(i%cols)*w,y+floor(i/cols)*62,w-10,51,v,
  key==='n'?settings.n===i+1:key==='long'?+settings.long===i:settings[key]===i,()=>{settings[key]=key==='n'?i+1:key==='long'?!!i:i;save()})})};
 row(159,'Đội hình',['1v1','2v2','3v3','4v4'],'n');
 row(236,'Độ khó NPC',['Dễ','Vừa','Khó'],'level');
 row(313,'Sân đấu',arenas,'arena',4);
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
 rect(178,471,924,88,'#ffec97',17);txt('Phát bóng',199,498,21,ink,'left');txt('Giữ trái rồi thả để tung. Giữ Space, thả gần đỉnh bóng và giữ trái để đập.',332,498,17,ink,'left',700);
 txt('Phát đứng bằng cách giữ trái lần nữa. Khi hết thể lực, bạn nằm tại chỗ đến hết pha bóng.',199,532,17,ink,'left',700);
 btn(469,584,342,57,'Đã hiểu',()=>scene=previous,blue,white)
}
function openLocker(){scene='locker';draft={...outfit};undo=[];section=4;turning=false;rotation=-.22}
function change(k,v){undo.push({...draft});draft[k]=v}
function locker(){
 rect(0,0,1280,720,'#eaf1ff');rect(0,0,184,720,blue);txt('Locker',92,60,36,white);
 let tabs=['Kiểu tóc','Khuôn mặt','Trang phục','Phụ kiện','Mẫu 3D'];
 tabs.forEach((t,i)=>{let y=145+i*86;if(zone(12,y,160,66,()=>section=i,t)||section===i)rect(12,y,160,66,section===i?white:'#ffffff36',18);txt(t,92,y+31,21,section===i?blue:white)});
 if(turning)rotation+=.014;
 oval(442,548,176,25,'#b4c6df');oval(442,545,132,14,'#1c3258');
 avatar(mannequin(draft),442,544,195,rotation,.025);
 btn(243,37,182,50,turning?'Dừng xoay':'Tự xoay',()=>turning=!turning,white,blue,19);
 btn(448,37,182,50,'Xoay 45°',()=>rotation+=PI/4,white,blue,19);
 btn(225,603,139,52,'Hoàn tác',()=>{if(undo.length)draft=undo.pop()},white,ink,18);
 btn(379,603,139,52,'Ngẫu nhiên',()=>{undo.push({...draft});for(let [k,count]of Object.entries({hair:8,tone:12,skin:6,face:3,top:8,trim:3,acc:5}))draft[k]=floor(rand()*count)},white,ink,18);
 btn(533,603,139,52,'Đặt lại',()=>{undo.push({...draft});draft={...outfit}},white,ink,18);
 rect(702,30,541,534,gold,34,ink,3);txt(tabs[section],745,78,32,ink,'left');
 function samples(k,count,y,cols){
 for(let i=0;i<count;i++){
 let w=456/cols,x=744+i%cols*w,v=y+floor(i/cols)*117;
 let over=zone(x,v,w-10,104,()=>change(k,i),k+i);
 rect(x,v,w-10,104,over?'#dff1ff':white,17,draft[k]===i?blue:'#e2a528',draft[k]===i?5:2);
 avatar(mannequin({...draft,[k]:i}),x+w/2-5,v+178,79,0,0,false,true)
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
 if(section===3){
  samples('acc',5,125,3);
  ['Không','Băng đỏ','Băng trắng','Băng xanh','Mũ rơm'].forEach((t,i)=>txt(t,817+i%3*152,404+floor(i/3)*48,17))
 }
 if(section===4){
  ['Tóc cam','Băng trán','Mũ rơm'].forEach((t,i)=>{
   let kit=looks[i],x=728+166*i;
   let picked=Object.keys(kit).every(k=>draft[k]===kit[k]);
   let hover=zone(x,139,155,308,()=>{undo.push({...draft});draft={...kit};rotation=-.19},t);
   rect(x,139,155,308,picked?'#dbf2ff':hover?'#fff5c6':white,20,picked?blue:ink,picked?5:2);
   avatar(mannequin(kit),x+77,393,103,-.18,.025);
   txt(t,x+77,419,20,picked?blue:ink)
  });
  txt('Chọn một mẫu rồi chỉnh tóc, áo hoặc phụ kiện.',972,502,18,ink,'center',700)
 }
 btn(706,600,161,60,'Thoát',()=>scene='home','#ff644d',white);btn(883,600,354,60,'Lưu và thoát',()=>{outfit={...draft};save();scene='home'},gold)
}

let stick=null;
function pause(){if(online.mode){netRelease();return}clearInput();statsOpen=false;stick=null;scene='pause'}
function scoreLine(){
 rect(488,11,304,49,'#111522',21,ink,2);
 for(let i of [0,1]){
  let x=i?706:490;
  rect(x,13,84,45,i?'#ff37b4':'#66fc95',19);txt(i?'Khách':'Chủ nhà',x+42,34,16);
  if(serveSide===(i?-1:1))volley(i?807:473,35,12,.25)
 }
 txt(score[0]+'  –  '+score[1],640,33,26,white);
 rect(552,64,176,24,'#111522',14);
 let hi=min(3,history.length+1-(wonSet?1:0));
 txt('Hiệp '+hi+'   ·   '+(settings.long?sets[0]+' – '+sets[1]:'5 điểm'),640,75,14,white);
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
 let meter=me.preparing||me.wind||me.load||0;
 if(phase!=='point'){
  rect(22,643,178,51,'#101e35dd',13);
  txt('THỂ LỰC',36,658,13,white,'left');txt(round(100*me.st)+'%',186,658,14,white,'right');
  rect(35,674,151,9,'#43546c',5);if(me.st>.002)rect(35,674,151*me.st,9,me.st>.25?green:'#ff653f',5);
 }
 if(me.exhausted&&phase!=='point'){
  banner('Hết lực · Chờ pha bóng tiếp theo',653,'#541f35ea',white,396)
 }else if(phase==='serve'){
  if(server===me)banner((me.preparing>0?'Thả để tung bóng':touchUI?'Giữ Đánh để tung bóng':'Giữ chuột trái để tung bóng')+'    ·    '+Math.ceil(15-clock)+'s',655,'#132142ed');
  else banner(server.name+' phát bóng',655,'#112647d9',white,274);
 }else if(phase==='toss'&&server===me){
  let tip=touchUI?'Giữ Đánh để phát':'Giữ chuột trái lần nữa để phát';
  if(!me.y&&me.wind>0)tip=when(3.7)>.57?'Giữ lấy đà…':when(3.7)>.18?'Thả nhảy ngay và giữ đánh!':'Giữ đánh để phát đứng';
  else if(!me.y&&b.vy>0)tip=touchUI?'Giữ Nhảy để lấy đà':'Giữ Space để nhảy phát';
  else if(me.y)tip=me.load?'Đang vung tay':'Giữ đánh để đập bóng';
  banner(tip,655,'#112647df',white,412)
 }else if(phase==='point'){
 rect(0,0,1280,720,'#09132c26');
 txt(wonSet?'KẾT THÚC HIỆP':winner===1?'CHỦ NHÀ +1':'ĐỘI KHÁCH +1',640,277,55,winner===1?green:pink,'center',900,ink,10);
 banner(reason,343,white,ink,310)
 }else if(phase==='live'&&plan?.r===me){
 let label=plan.smash?'Nhảy và đập bóng':plan.count===2?'Chuyền hai':'Đến vòng xanh để đỡ bóng';
 banner(label,665,'#132344d9',white,348)
 }
 if(meter>0&&!me.exhausted&&phase!=='point'){
 let k=meter;
 rect(515,695,250,13,ink,7);rect(518,698,244*k,7,k>.82?gold:green,4)
 }
 if(phase==='live'&&b.speed>0&&age<1.65){
  rect(22,28,135,41,'#142038de',16);txt(round(BallPhysics.speed(b)*3.6)+' km/h',89,48,20,white);
 }
 if(fixedAim)txt('Đã khóa đích',25,90,18,white,'left',800,ink,4);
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
 if(t==='spent')play(134,43,.32,.14,'triangle');
 else if(t==='toss')play(370,695,.14,.04);
 else if(t==='jump')play(230,501,.18,.045);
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
 if(!me||me.exhausted)return;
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
 if(scene==='ballLab'){if(on&&!e.repeat)BallLab.key(k);e.preventDefault();return}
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
 if(scene==='home')home();else if(scene==='ballLab')BallLab.render(delta);else if(scene==='setup')setupScreen();else if(scene==='locker')locker();else if(scene==='help')help();else{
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

/* Volley Club Online - protocol v4. Host owns rules, NPCs and physics. */
const NET_VERSION=4, NET_PREFIX='volleyclub-v4-', NET_CDN='https://cdn.jsdelivr.net/npm/peerjs@1.5.5/dist/peerjs.min.js';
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
  b,drop,owner,hits,action,phase,age,clock,turns,serveSide,score,sets,history,reason,winner,wonSet,wonGame,fx,trail,flash,elapsed,
  plan:plan?{...plan,r:plan.r?.ai??null,partner:plan.partner?.ai??null,wall:plan.wall?.ai??null}:null};
}
function netApply(m){
 if(m.seq<=online.received||!Array.isArray(m.players)||!m.players.some(p=>p.ai===online.slot))return;
 online.received=m.seq;
 const first=!online.started||scene==='home'||scene==='setup'||!me||me.ai!==online.slot||m.elapsed<elapsed-.5;
 BallView.receive(first);
 const oldPhase=phase,oldAction=action,oldLast=last?.ai,oldAge=age;
 Object.assign(settings,m.config);n=settings.n;diff=settings.level;W=[0,3.15,3.95,4.75,5.55][n];L=5.15+n*.79;
 // Preserve display names, local camera and input. No guest simulation.
 players=m.players;const by=id=>players.find(p=>p.ai===id)||null;
 me=by(online.slot);me.name='Bạn';server=by(m.server);last=by(m.last);
 ({b,drop,owner,hits,action,phase,age,clock,turns,serveSide,score,sets,history,reason,winner,wonSet,wonGame,fx,trail,flash,elapsed}=m);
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
  if(p){p.online=true;p.name=r.name;Object.assign(p.kit,r.kit||{});if(r.kit?.top==null)p.kit.top=p.s===1?outfit.top:(outfit.top===1?0:1)}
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
  let input=keys;
  if(me.s<0){
   input={...keys};
   for(const [a,b] of [['KeyA','KeyD'],['ArrowLeft','ArrowRight'],['KeyW','KeyS'],['ArrowUp','ArrowDown']]){
    input[a]=keys[b];input[b]=keys[a]
   }
  }
  if((online.conn?.bufferSize||0)<4)netSafeSend(online.conn,{t:'input',keys:input,dirX:me.s*dirX,dirZ:me.s*dirZ,aim,autoTarget});
 }
}
function netRoomCode(){const a=new Uint32Array(2);crypto.getRandomValues(a);return Array.from(a,v=>v.toString(36).padStart(7,'0')).join('').slice(0,9).toUpperCase()}
function netName(s){return String(s||'Người chơi').trim().slice(0,14)||'Người chơi'}
function netKit(s){const result={};for(const [k,max] of Object.entries({skin:5,hair:7,tone:11,face:2,trim:2,num:99,acc:4,top:7}))if(Number.isInteger(s?.[k])&&s[k]>=0&&s[k]<=max)result[k]=s[k];return result}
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


// VOLLEY CLUB V4.1 - Camera cố định và giảm tốc bóng

;(() => {
  if (BallPhysics.fixedCameraV4) return;
  BallPhysics.fixedCameraV4 = true;

  // CAMERA CỐ ĐỊNH
  const updateAim = camera;

  camera = function () {
    const [y, back] = [
      [11, 10],
      [12, 14],
      [16, 9],
      [8, 9]
    ][settings.view] || [11, 10];

    const z = L + back;

    const top = Math.atan2(y - 5, z + L);
    const bottom = Math.atan2(y, back - 2);

    const a = (top + bottom) / 2;
    const f = 288 * zoom / Math.tan((bottom - top) / 2);

    cam = {
      x: 0,
      y: y,
      z: z,
      a: a,
      f: f,
      ca: Math.cos(a),
      sa: Math.sin(a)
    };

    updateAim(0);
  };

  // ĐIỀU CHỈNH TỐC ĐỘ BÓNG
  const BALL_SPEED = 0.85;

  const rate = p =>
    p === b && p.kind !== 'toss'
      ? BALL_SPEED
      : 1;

  const {
    step,
    speed,
    forecast,
    when
  } = BallPhysics;

  BallPhysics.step = (p, h, world) =>
    step(p, h * rate(p), world);

  BallPhysics.speed = p =>
    speed(p) * rate(p);

  BallPhysics.forecast = (p, t) =>
    forecast(p, t * rate(p));

  BallPhysics.when = (p, height) => {
    const t = when(p, height);
    return t < 0 ? -1 : t / rate(p);
  };
})();


// VOLLEY CLUB V4.2
;(() => {
  if (BallPhysics.visualV42) return;
  BallPhysics.visualV42 = true;

  const HEIGHT = 0.92;
  const NOTE = "V4.8 · Chọn đội Multiplayer";
;(() => {
  // ===== SOFT BALL V4.3 =====

  // Đường chuyền mềm mại hơn
  const hit = strike;
  const extra = {
    bump: .055,
    set: .075,
    dig: .045
  };

  strike = (target, sec, bend, kind, power) => {
    return hit(
      target,
      sec + (extra[kind] || 0),
      bend,
      kind,
      power
    );
  };

  // ===== SMOOTH MOTION =====

  let lastBall, before, lastFloor = -1;

  const simulate = physics;
  const render = drawBall;

  physics = function () {
    lastBall = b;

    before = {
      x: b.x,
      y: b.y,
      z: b.z,
      q: b.q,
      serial: b.serial
    };

    simulate();
  };

  drawBall = function () {
    if (phase === 'serve' || elapsed < lastFloor)
      lastFloor = -1;

    const floor = b.events.findLast(
      e => e.kind === 'ground'
    );

    if (
      floor &&
      floor.at > lastFloor &&
      elapsed - floor.at < .12
    ) {
      lastFloor = floor.at;
      sound('ground', floor.intensity);
    }

    if (
      online.mode === 'guest' ||
      b !== lastBall ||
      !before ||
      before.serial !== b.serial ||
      b.resting ||
      phase === 'serve'
    ) {
      return render();
    }

    const real = b;
    const f = cut(carry / dt);

    const view = {
      ...real,
      renderTime: elapsed - (1 - f) * dt
    };

    for (const k of ['x', 'y', 'z']) {
      view[k] = before[k] +
        (real[k] - before[k]) * f;
    }

    view.q = BallAnimation.blend(
      before.q,
      real.q,
      f
    );

    b = view;

    try {
      return render();
    } finally {
      b = real;
    }
  };

  // ===== SOFT BALL TRAIL =====

  const draw = BallEffects.draw;

  BallEffects.draw = (
    p, path, t, project, eye, options
  ) => {
    c.save();
    c.lineCap = 'round';

    let prev;

    for (const a of path) {
      if (a.at > t || t - a.at > .22)
        continue;

      const [x, y, k] = project(
        a.x, a.y, a.z
      );

      const f = 1 - (t - a.at) / .22;
      const v = cut((a.speed - 1) / 9);

      if (
        prev &&
        prev.serial === a.serial &&
        v > 0
      ) {
        const w = k * R * Math.sqrt(f);

        c.globalAlpha = .09 * f * v;

        line(
          prev.x, prev.y,
          x, y,
          a.color,
          w * 2.1
        );

        c.globalAlpha = .34 * f * f * v;

        line(
          prev.x, prev.y,
          x, y,
          a.color,
          w * 1.35
        );
      }

      prev = {
        x, y,
        serial: a.serial
      };
    }

    c.restore();

    draw(p, [], t, project, eye, options);
  };

  // ===== SOFT COLLISION =====

  const collide = ballCollision;

  ballCollision = (kind, ball, part, speed) => {
    if (kind === 'ground') {
      ball.vy *= .86;
      ball.vx *= .94;
      ball.vz *= .94;
    } else if (kind === 'net') {
      ball.vz *= .8;
    }

    ball.speed = Math.hypot(
      ball.vx,
      ball.vy,
      ball.vz
    );

    return collide(kind, ball, part, speed);
  };

  // ===== NEW AUDIO ENGINE =====

  const bank = new Map();

  // Tần số, độ ngân, tiếng va chạm, âm lượng
  const tones = {
    toss:      [206, .038, .14, .19],
    bump:      [153, .064, .32, .55],
    set:       [224, .041, .21, .38],
    dig:       [134, .068, .35, .57],
    serve:     [162, .071, .46, .64],
    jumpServe: [144, .078, .62, .75],
    spike:     [126, .083, .78, .81],
    block:     [181, .057, .65, .66],
    ground:    [112, .086, .31, .62],
    net:       [88,  .046, .85, .29],
    jump:      [98,  .050, .68, .24],
    spent:     [85,  .077, .52, .27],
    ui:        [468, .024, .06, .12],
    ready:     [660, .058, 0,   .10],
    win:       [523, .082, 0,   .14],
    lose:      [392, .085, 0,   .12]
  };

  function sample(id) {
    if (bank.has(id))
      return bank.get(id);

    const [hz, decay, noise] = tones[id];

    const sr = audio.sampleRate;

    const buf = audio.createBuffer(
      1,
      Math.ceil(sr * (decay * 6 + .1)),
      sr
    );

    const data = buf.getChannelData(0);

    const d1 = Math.round(sr * .039);
    const d2 = Math.round(sr * .067);

    let low = 0;
    let mid = 0;

    for (let i = 0; i < data.length; i++) {
      const t = i / sr;
      const e = Math.exp(-t / decay);

      const phase = TAU * hz * (
        t + noise * .006 *
        (1 - Math.exp(-95 * t))
      );

      mid += .46 * (
        2 * Math.random() - 1 - mid
      );

      low += .08 * (mid - low);

      // Âm cộng hưởng bên trong bóng

      const body =
        .49 * Math.sin(phase) * e +
        .17 * Math.sin(phase * 2.09) * e * e +
        .28 * noise *
        Math.sin(phase * 3.71) * e ** 4;

      // Tiếng tay tiếp xúc bóng

      const slap =
        noise * (1.35 * mid - .58 * low) *
        (
          Math.exp(
            -t / (id === 'net' ? .065 : .023)
          ) +
          .33 * Math.exp(-t / .074)
        );

      // Âm vang nhẹ của sân thi đấu

      const hall =
        .14 * (data[i - d1] || 0) -
        .09 * (data[i - d2] || 0);

      const dry =
        body * (1 - noise * .69) + slap;

      data[i] =
        Math.tanh(
          dry * (1 - Math.exp(-2400 * t)) +
          hall
        ) *
        Math.min(1, (data.length - i) / 120);
    }

    bank.set(id, buf);

    return buf;
  }

  sound = function (id, strength = 1) {
    if (!audio || settings.mute || auto)
      return;

    if (id === 'body')
      id = 'bump';

    if (
      (id === 'spike' || id === 'serve') &&
      b?.kind === 'jumpServe'
    ) {
      id = 'jumpServe';
    }

    if (!tones[id]) return;

    const notes =
      id === 'win'
        ? [1, 1.25, 1.5]
        : id === 'lose'
          ? [1, .8]
          : [1];

    const force = [
      'spike',
      'serve',
      'jumpServe',
      'bump',
      'dig',
      'set'
    ].includes(id)
      ? .65 + .35 * (b?.force ?? .5)
      : 1;

    // Thay đổi nhẹ âm sắc mỗi lần chạm

    const pitch = tones[id][2]
      ? .96 + Math.random() * .08
      : 1;

    notes.forEach((n, i) => {
      const src = audio.createBufferSource();
      const gain = audio.createGain();

      src.buffer = sample(id);

      src.playbackRate.value = n * pitch;

      gain.gain.value =
        tones[id][3] * force * strength;

      src.connect(gain);
      gain.connect(audio.destination);

      src.start(audio.currentTime + i * .095);
    });
  };
})();

  // Giảm chiều cao nhân vật 8%, giữ nguyên vùng chạm bóng
  const oldAvatar = avatar;

  avatar = function (
    p, u, v, S, yaw, el = 0,
    hero = false, headOnly = false
  ) {
    if (headOnly) {
      return oldAvatar(p, u, v, S, yaw, el, hero, headOnly);
    }

    c.save();
    c.translate(0, v);
    c.scale(1, HEIGHT);
    c.translate(0, -v);

    try {
      return oldAvatar(p, u, v, S, yaw, el, hero, headOnly);
    } finally {
      c.restore();
    }
  };

  // Bỏ chữ BAM, giữ hiệu ứng đánh bóng
  const oldTxt = txt;

  txt = function (label, ...args) {
    if (
      /^BAM!?$/i.test(String(label).trim()) ||
      label === "V4 · 3D"
    ) return;

    return oldTxt(label, ...args);
  };

  // Bỏ mục Thử bóng 3D
  const oldBtn = btn;

  btn = function (x, y, w, h, label, fn, ...args) {
    if (
      label === "Thử bóng 3D" ||
      fn === BallLab.open
    ) return;

    return oldBtn(x, y, w, h, label, fn, ...args);
  };

  // Ghi chú cập nhật ở góc dưới bên phải
  function updateNote() {
    oldTxt(
      NOTE, 1264, 706, 11,
      white, "right", 700, ink, 2.5
    );
  }

  const oldHome = home;

  home = function () {
    oldHome();
    updateNote();
  };

  const oldHud = hud;

  hud = function () {
    oldHud();
    updateNote();
  };
})();


// ===== VOLLEY CLUB V4.4 =====

;(() => {
  if (BallPhysics.v44) return;
  BallPhysics.v44 = true;

  const version = 'V4.4 · Âm thanh sân đấu · Locker gọn';

  // ===== LOCKER =====

  locker = function () {
    rect(0, 0, 1280, 720, '#eaf1ff');

    txt('Locker', 52, 52, 40, ink, 'left');

    panel(42, 91, 614, 563);

    oval(348, 536, 174, 24, '#b4c6df');
    oval(348, 533, 132, 13, '#1c3258');

    avatar(
      mannequin(draft),
      348, 533, 203, rotation, .025
    );

    txt(
      'Kéo chuột để xoay',
      348, 594, 18, '#49607a'
    );

    panel(680, 91, 558, 563);

    txt('Mẫu 3D', 711, 138, 29, ink, 'left');

    looks.forEach((kit, i) => {
      const x = 708 + i * 170;

      const picked = Object.keys(kit).every(
        k => k === 'num' || draft[k] === kit[k]
      );

      const over = zone(
        x, 177, 158, 268,
        () => {
          const num = draft.num;
          draft = { ...kit, num };
          rotation = -.22;
        },
        'Mẫu ' + (i + 1)
      );

      rect(
        x, 177, 158, 268,
        picked ? '#dceeff' :
        over ? '#fff5c6' : white,
        20,
        picked ? blue : '#d2dbec',
        picked ? 4 : 2
      );

      avatar(
        mannequin({ ...kit, num: draft.num }),
        x + 79, 394, 95, -.18, .025
      );

      txt(
        'Mẫu ' + (i + 1),
        x + 79, 423, 19,
        picked ? blue : ink
      );
    });

    // Số áo

    txt('Số áo', 714, 486, 24, ink, 'left');

    const number = step => {
      draft.num = (
        (Math.round(draft.num || 7) - 1 + step + 99) % 99
      ) + 1;
    };

    btn(877, 463, 64, 51, '−', () => number(-1));

    rect(
      951, 463, 93, 51,
      '#eaf1ff', 12, '#d2dbec', 2
    );

    txt(draft.num, 998, 487, 30, ink);

    btn(1054, 463, 64, 51, '+', () => number(1));

    btn(
      708, 569, 152, 55,
      'Thoát',
      () => { scene = 'home'; },
      white, ink, 21
    );

    btn(
      875, 569, 333, 55,
      'Lưu và thoát',
      () => {
        outfit = { ...draft };
        save();
        scene = 'home';
      },
      blue, white, 23
    );

    txt(version, 1264, 706, 11, ink, 'right', 700);
  };

  // Kéo chuột xoay nhân vật

  const pointer = canvas.onpointerdown;

  canvas.onpointerdown = function (e) {
    if (scene === 'locker') {
      coords(e);

      if (
        mx > 42 && mx < 656 &&
        my > 91 && my < 566
      ) {
        e.preventDefault();
        canvas.focus();
        canvas.setPointerCapture(e.pointerId);
        dragHead = mx;
        return;
      }
    }

    return pointer.call(canvas, e);
  };

  // ===== REALISTIC VOLLEYBALL AUDIO =====

  const profiles = {
    toss:      [178, .028, .22, .23],
    bump:      [122, .043, .50, .84],
    set:       [194, .024, .32, .51],
    dig:       [112, .042, .53, .86],
    serve:     [138, .038, .81, .94],
    jumpServe: [115, .048, .96, 1],
    spike:     [106, .051, 1, 1],
    block:     [155, .031, .90, .89],
    ground:    [95,  .068, .44, .92],
    net:       [78,  .021, .78, .42],
    jump:      [92,  .030, .45, .40],
    spent:     [73,  .052, .32, .62]
  };

  const samples = new Map();
  const oldSound = sound;

  function foley(kind) {
    const variant = Math.floor(Math.random() * 3);
    const key = kind + ':' + variant;

    if (samples.has(key))
      return samples.get(key);

    const rate = audio.sampleRate;

    const isWhistle =
      kind === 'whistle' || kind === 'point';

    const [frequency, decay, hardness] =
      profiles[kind] || [120, .04, .5];

    const duration = isWhistle ? .39 : .34;

    const buffer = audio.createBuffer(
      1,
      Math.ceil(rate * duration),
      rate
    );

    const data = buffer.getChannelData(0);

    const f0 = frequency * (.94 + variant * .06);

    const netHit = kind === 'net';
    const shoe = kind === 'jump';

    const floorHit =
      kind === 'ground' || kind === 'spent';

    const modes = [1, 1.57, 2.39, 4.16];

    let low = 0;
    let mid = 0;
    let high = 0;
    let peak = 0;

    const a = 1 - Math.exp(-TAU * 170 / rate);
    const h = 1 - Math.exp(-TAU * 1100 / rate);
    const j = 1 - Math.exp(-TAU * 5600 / rate);

    for (let i = 0; i < data.length; i++) {
      const t = i / rate;
      const noise = Math.random() * 2 - 1;

      low += a * (noise - low);
      mid += h * (noise - mid);
      high += j * (noise - high);

      let dry = 0;

      // Còi trọng tài

      if (isWhistle) {
        const length =
          kind === 'whistle' ? .105 : .19;

        const env =
          cut(t / .009) *
          Math.exp(-Math.max(0, t - length) / .023);

        const chirp = TAU * (
          2470 * t +
          1.6 * Math.sin(TAU * 24 * t)
        );

        dry = env * (
          .49 * Math.sin(chirp) +
          .20 * Math.sin(
            TAU * 3220 * t +
            .9 * Math.sin(TAU * 25 * t)
          ) +
          .055 * (high - mid)
        );

      } else {
        const attack = 1 - Math.exp(-t / .00085);

        // Cộng hưởng bên trong quả bóng

        let body = 0;

        for (let m = 0; m < modes.length; m++) {
          const f = f0 * modes[m];

          const p = TAU * f * (
            t + .0013 * (1 - Math.exp(-100 * t))
          );

          body +=
            [.56, .24, .13, .07][m] *
            Math.sin(p) *
            Math.exp(
              -t / (decay / (1 + m * .68))
            );
        }

        // Tiếng bàn tay tiếp xúc bóng

        const slap =
          (high - mid) * 1.65 * hardness *
          Math.exp(
            -t / (netHit ? .036 : .008 + hardness * .009)
          );

        const leather =
          (mid - low) *
          Math.exp(-t / (netHit ? .059 : .025));

        dry = attack * (
          (netHit ? .09 : floorHit ? .85 : .68) * body +
          slap +
          leather * (netHit ? .85 : .45)
        );

        // Bóng chạm sàn

        if (floorHit) {
          dry +=
            .23 * attack *
            Math.sin(TAU * 360 * t) *
            Math.exp(-t / .009);
        }

        // Ma sát đế giày

        if (shoe) {
          const s = Math.max(0, t - .035);

          const env =
            Math.sin(Math.PI * cut(s / .13)) ** 2;

          dry += .15 * env * (
            Math.sin(TAU * (780 * s - 840 * s * s)) +
            .28 * Math.sin(TAU * 51 * s)
          );
        }
      }

      // Âm thanh phản xạ trong nhà thi đấu

      const hall =
        .17 * (data[i - Math.round(rate * .026)] || 0) +
        .10 * (data[i - Math.round(rate * .053)] || 0) -
        .055 * (data[i - Math.round(rate * .089)] || 0);

      const fade = Math.min(
        1, (data.length - i) / (rate * .025)
      );

      data[i] = Math.tanh(dry + hall) * fade;

      peak = Math.max(peak, Math.abs(data[i]));
    }

    if (peak > .001) {
      for (let i = 0; i < data.length; i++) {
        data[i] *= .83 / peak;
      }
    }

    samples.set(key, buffer);

    return buffer;
  }

  // ===== PLAY SOUND =====

  sound = function (kind, strength = 1) {
    if (!audio || settings.mute || auto)
      return;

    if (kind === 'ui')
      return oldSound(kind);

    if (kind === 'body')
      kind = 'bump';

    if (
      (kind === 'serve' || kind === 'spike') &&
      b?.kind === 'jumpServe'
    ) {
      kind = 'jumpServe';
    }

    if (kind === 'ready')
      kind = 'whistle';

    if (kind === 'win' || kind === 'lose')
      kind = 'point';

    if (
      !profiles[kind] &&
      kind !== 'whistle' &&
      kind !== 'point'
    ) {
      return oldSound(kind, strength);
    }

    const source = audio.createBufferSource();
    const gain = audio.createGain();

    source.buffer = foley(kind);

    source.playbackRate.value =
      .96 + Math.random() * .08;

    const ballHit = [
      'bump',
      'set',
      'dig',
      'serve',
      'jumpServe',
      'spike',
      'block'
    ].includes(kind);

    const force = ballHit
      ? .55 + .45 * cut(b?.force ?? .5)
      : 1;

    let volume =
      (profiles[kind]?.[3] ?? .24) *
      .68 * force;

    volume *= cut(strength, 0, 1);

    gain.gain.value = volume;

    source.connect(gain);

    // Âm thanh theo vị trí bóng

    if (
      b && me &&
      kind !== 'point' &&
      kind !== 'whistle' &&
      typeof audio.createStereoPanner === 'function'
    ) {
      const pan = audio.createStereoPanner();

      pan.pan.value = cut(
        (b.x - me.x) * me.s / 7,
        -.65,
        .65
      );

      gain.gain.value *=
        1 / (1 + .045 * dist(b, me));

      gain.connect(pan);
      pan.connect(audio.destination);

    } else {
      gain.connect(audio.destination);
    }

    source.start();
  };

})();


// ===== VOLLEY CLUB V4.5 =====
;(() => {
  if (BallPhysics.v45) return;
  BallPhysics.v45 = true;

  const version = 'V4.5 · Thêm 5 mẫu cầu thủ 3D';

  const designs = [
    {
      name: 'Đỏ xanh',
      hair: '#241c18',
      cut: 'slick',
      shirt: '#e32433',
      shorts: '#d92032',
      socks: '#176243',
      shoe: '#efeff2',
      collar: '#176243',
      number: '#ffdf48',
      skin: '#e4b28a',
      eye: '#553a29',
      beard: '',
      smile: .06,
      jaw: .310,
      eyes: .95,
      brow: .012,
      nose: .99
    },
    {
      name: 'Trắng lam',
      hair: '#493022',
      cut: 'swept',
      shirt: '#f7f7f3',
      stripe: '#5abce0',
      shorts: '#eceff2',
      socks: '#f6f7f8',
      shoe: '#272b37',
      collar: '#4eaace',
      number: '#18293c',
      skin: '#e3b28c',
      eye: '#584030',
      beard: '#825334',
      smile: .12,
      jaw: .322,
      eyes: .86,
      brow: .005,
      nose: 1.04
    },
    {
      name: 'Lam đậm',
      hair: '#30251f',
      cut: 'buzz',
      shirt: '#254db3',
      shorts: '#f4f5f8',
      socks: '#d83945',
      shoe: '#bd914d',
      collar: '#e6e9f2',
      number: '#ffffff',
      skin: '#bd855d',
      eye: '#463327',
      beard: '',
      smile: 1,
      jaw: .347,
      eyes: .83,
      brow: .017,
      nose: 1.14
    },
    {
      name: 'Vàng xanh',
      hair: '#33241d',
      cut: 'shortcurl',
      shirt: '#f8d837',
      shorts: '#2165b8',
      socks: '#f4f3eb',
      shoe: '#d6b23d',
      collar: '#22904e',
      number: '#176d48',
      skin: '#c68f65',
      eye: '#463126',
      beard: '#65432e',
      smile: .15,
      jaw: .292,
      eyes: .92,
      brow: .023,
      nose: .94
    },
    {
      name: 'Xanh đỏ',
      hair: '#3f2b22',
      cut: 'curls',
      shirt: '#223e79',
      stripe: '#bd3454',
      shorts: '#24376c',
      socks: '#273f78',
      shoe: '#3595c8',
      collar: '#e9b64b',
      number: '#ffdd66',
      skin: '#b87950',
      eye: '#503326',
      beard: '',
      smile: .38,
      jaw: .313,
      eyes: 1.28,
      brow: .004,
      nose: .9
    }
  ];

  const kits = [
    [1, 7, 1],
    [1, 10, 7],
    [2, 10, 6],
    [2, 10, 4],
    [3, 19, 6]
  ];

  const firstNew = looks.length;

  kits.forEach(([skin, num, top], i) => {
    looks.push({
      skin,
      num,
      top,
      hair: 3,
      tone: 1,
      face: 1,
      trim: 1,
      acc: 0,
      model: i + 1
    });
  });

  // ===== MULTIPLAYER =====

  if (typeof netKit === 'function') {
    const readKit = netKit;

    netKit = function (s) {
      const k = readKit(s);

      if (
        Number.isInteger(s?.model) &&
        s.model >= 1 &&
        s.model <= designs.length
      ) {
        k.model = s.model;
      }

      return k;
    };
  }

  // ===== MODEL ENGINE =====

  const originalAvatar = avatar;

  const B0 = toon.blob;
  const T0 = toon.rod;
  const R0 = toon.render;

  let active = null;

  const shade = (hex, f) => {
    const n = parseInt(hex.slice(1), 16);

    return '#' + [
      n >> 16,
      n >> 8 & 255,
      n & 255
    ].map(v =>
      Math.max(
        0,
        Math.min(255, Math.round(v * f))
      ).toString(16).padStart(2, '0')
    ).join('');
  };

  avatar = function (
    p, u, v, S, yaw,
    el = 0,
    hero = false,
    headOnly = false
  ) {
    const before = active;
    const d = designs[p.kit.model - 1];

    active = d ? { d, p, headOnly } : null;

    try {
      return originalAvatar(
        p, u, v, S, yaw,
        el, hero, headOnly
      );
    } finally {
      active = before;
    }
  };

  // ===== BODY / UNIFORM =====

  toon.blob = function (...a) {
    if (!active) return B0(...a);

    const d = active.d;

    if (a[8] === 2) return;

    if (a[7] === 5)
      a[6] = d.shoe;

    else if (a[7] === 7)
      a[6] = d.shirt;

    else if (a[6] === skins[active.p.kit.skin])
      a[6] = d.skin;

    return B0(...a);
  };

  toon.rod = function (
    A, B, r, t, col, id,
    mode = 0, axial = false
  ) {
    if (!active) {
      return T0(A, B, r, t, col, id, mode, axial);
    }

    const d = active.d;

    if (mode === 2) return;

    if (id === 6) {
      col = d.shorts;
    } else if (id === 7) {
      col = d.shirt;
    } else if (id === 30 && mode === 1) {
      col = d.number;

      const lift = q => [
        q[0],
        q[1],
        q[2] + Math.sign(q[2]) * .024
      ];

      A = lift(A);
      B = lift(B);

    } else if (col === skins[active.p.kit.skin]) {
      col = d.skin;
    }

    // Tất chân

    if (
      (id === 2 || id === 4) &&
      r === .052 &&
      t === .045
    ) {
      const joint = f =>
        A.map((n, i) => n + (B[i] - n) * f);

      T0(A, joint(.25), r, .050, d.skin, id, mode);

      T0(
        joint(.25), joint(.43),
        .052, .05, d.collar, id, mode
      );

      T0(
        joint(.43), B,
        .05, .046, d.socks, id, mode
      );

      return;
    }

    return T0(A, B, r, t, col, id, mode, axial);
  };

  // ===== 3D HEAD =====

  function head(d, p) {
    const skin = d.skin;
    const hair = d.hair;

    const dark = shade(skin, .67);
    const light = shade(skin, 1.07);

    const B = (x, y, z, w, h, depth, c, id = 12) =>
      B0(x, y, z, w, h, depth, c, id, 2);

    const T = (a, b, r, t, c, id = 31) =>
      T0(a, b, r, t, c, id, 2);

    // Đầu và hàm

    B(0, .004, 0, .408, .382, .354, skin);
    B(0, -.17, .045, d.jaw, .239, .302, skin);

    for (const side of [-1, 1]) {
      B(
        side * .395, -.083, .015,
        .071, .087, .066, skin
      );

      B(
        side * .425, -.083, .058,
        .032, .046, .015, dark, 31
      );
    }

    // ===== HAIR =====

    const buzz = d.cut === 'buzz';

    const curls =
      d.cut === 'curls' ||
      d.cut === 'shortcurl';

    const highHair = d.cut === 'curls';

    B(
      0, .145, -.16,
      .405, .25, .27, hair, 13
    );

    B(
      0,
      buzz ? .272 : curls ? .286 : .305,
      -.024,
      .399,
      buzz ? .120 : curls ? .143 : .176,
      .331,
      hair, 13
    );

    for (const s of [-1, 1]) {
      B(
        s * .341,
        buzz ? .149 : .14,
        -.065,
        .065,
        buzz ? .116 : .148,
        .214,
        shade(hair, buzz || curls ? 1.25 : 1.10),
        13
      );

      if (!buzz && !curls) {
        T(
          [s * .315, .289, .21],
          [s * .348, .08, .17],
          .071, .026, hair, 13
        );
      }
    }

    // Tóc xoăn

    if (curls) {
      for (let i = 0; i < 31; i++) {
        const a = i * 2.39996;
        const rad = Math.sqrt(i / 31);

        const x = .366 * rad * Math.cos(a);
        const z = .297 * rad * Math.sin(a);

        const y =
          .388 +
          (highHair ? .12 : .055) *
          (1 - rad * rad);

        const rr = highHair ? .090 : .071;

        const c =
          highHair && i % 3 !== 0
            ? shade('#a47743', .9 + .12 * Math.sin(i))
            : shade(hair, 1 + .10 * Math.sin(i));

        B(x, y, z, rr, rr * .88, rr, c, 13);

        B(
          x + .018,
          y + .035,
          z + .019,
          rr * .50,
          rr * .48,
          rr * .48,
          shade(c, 1.12),
          13
        );
      }

    } else if (buzz) {

      // Tóc cắt ngắn

      for (let i = 0; i < 18; i++) {
        const a = i * 2.39996;
        const r = Math.sqrt(i / 18);

        B(
          .338 * r * Math.cos(a),
          .328 + .060 * (1 - r * r),
          .27 * r * Math.sin(a),
          .065, .044, .064,
          shade(hair, 1.06 + .07 * Math.sin(i)),
          13
        );
      }

    } else {

      // Tóc vuốt và tóc rẽ ngôi

      for (let i = 0; i < 8; i++) {
        const x = -.31 + i * .08;
        const y = .295 + .050 * Math.cos(i * .43);

        const c = shade(
          hair, .98 + (i % 3) * .11
        );

        const q = d.cut === 'slick' ? .10 : -.12;

        B(
          x, y + .063, .09,
          .098, .099, .205, c, 13
        );

        T(
          [x, y - .025, .298],
          [x + q, y + .115, .044],
          .052, .032, shade(c, 1.10), 13
        );
      }
    }

    // ===== FACE =====

    const Z = (x, y) => Math.max(
      .354 * Math.sqrt(Math.max(
        0,
        1 - (x / .408) ** 2 -
        ((y - .004) / .382) ** 2
      )),
      .045 + .302 * Math.sqrt(Math.max(
        0,
        1 - (x / d.jaw) ** 2 -
        ((y + .17) / .239) ** 2
      ))
    );

    const mark = (
      x, y, X, Y, r, col, offset = .014
    ) => T(
      [x, y, Z(x, y) + offset],
      [X, Y, Z(X, Y) + offset],
      r, r, col
    );

    // Râu

    if (d.beard) {
      for (let i = 0; i < 13; i++) {
        const a = Math.PI * i / 12;

        const x =
          (d.cut === 'swept' ? .279 : .248) *
          Math.cos(a);

        const y =
          -.137 -
          (d.cut === 'swept' ? .172 : .187) *
          Math.sin(a);

        B(
          x, y, Z(x, y) - .017,
          .071, .057, .035,
          shade(d.beard, .94 + .08 * Math.sin(i)),
          12
        );
      }

      for (const s of [-1, 1]) {
        mark(
          s * .025, -.189,
          s * .107, -.174,
          .022, d.beard, .019
        );

        mark(
          s * .107, -.174,
          s * .148, -.22,
          .022, d.beard, .019
        );
      }
    }

    // Mắt và lông mày

    const shut =
      p.exhausted ||
      (time + .71 * p.ai) % 5.5 > 5.379;

    for (const s of [-1, 1]) {
      const x = s * .151;
      const y = -.024;
      const z = Z(x, y);

      const brow =
        d.cut === 'curls' ? .025 : .02;

      mark(
        x - s * .074, .065 - d.brow,
        x + s * .031, .074 + d.brow,
        brow, hair, .016
      );

      mark(
        x + s * .031, .074 + d.brow,
        x + s * .084, .058,
        brow * .83, hair, .016
      );

      if (shut) {
        mark(
          x - .065, y,
          x + .065, y,
          .012, shade(hair, .72)
        );
      } else {
        B(
          x, y, z + .008,
          .081, .050 * d.eyes, .027,
          dark, 31
        );

        B(
          x, y, z + .019,
          .075, .042 * d.eyes, .024,
          '#f9f2df', 31
        );

        B(
          x - s * .005, y, z + .038,
          .032, .035 * d.eyes, .020,
          d.eye, 31
        );

        B(
          x - s * .005, y, z + .053,
          .019, .024 * d.eyes, .013,
          '#201613', 31
        );

        B(
          x - .013, y + .012, z + .067,
          .008, .009, .005,
          '#ffffff', 31
        );

        mark(
          x - .067, y + .032 * d.eyes,
          x + .065, y + .032 * d.eyes,
          .007, hair, .030
        );
      }
    }

    // Mũi

    B(
      0, -.087, Z(0, -.087) - .021,
      .038 * d.nose, .085, .047,
      light, 31
    );

    B(
      0, -.145, Z(0, -.145) + .024,
      .051 * d.nose, .038, .052,
      skin, 31
    );

    for (const s of [-1, 1]) {
      B(
        s * .030 * d.nose,
        -.164,
        Z(s * .030, -.164) + .024,
        .012, .008, .016, dark, 31
      );
    }

    // Miệng và biểu cảm

    const smile = p.exhausted ? 0 : d.smile;
    const w = .087 + .048 * smile;
    const y = -.232;

    for (let i = 0; i < 8; i++) {
      const a = i / 4 - 1;
      const b = a + .25;

      const F = n => y + .044 * smile * n * n;

      mark(
        a * w, F(a),
        b * w, F(b),
        .016, shade(skin, .59), .021
      );

      if (smile > .5) {
        mark(
          a * w, F(a) - .009,
          b * w, F(b) - .009,
          .010, '#fff9ec', .032
        );
      }
    }

    B(
      0, y - .032,
      Z(0, y - .032) + .008,
      .061, .013, .017,
      shade(skin, .82), 31
    );
  }

  // ===== JERSEY DETAILS =====

  function jersey(d) {
    if (d.stripe) {
      for (const side of [-1, 1]) {
        const stripes =
          d.cut === 'swept'
          ? [-.115, 0, .115]
          : [-.105, .105];

        for (const center of stripes) {
          for (let i = -2; i <= 2; i++) {
            const x = center + i * .016;

            const surface = y =>
              side * Math.sqrt(Math.max(
                .001,
                (.226 - (y - .652) * .064) ** 2 - x * x
              ));

            T0(
              [x, .669, surface(.669) + side * .004],
              [x, 1.09, surface(1.09) + side * .004],
              .013, .013, d.stripe, 7, 1
            );
          }
        }
      }
    }

    // Viền cổ áo

    for (const s of [-1, 1]) {
      T0(
        [0, 1.075, s * .197],
        [.10, 1.141, s * .176],
        .016, .015, d.collar, 30, 1
      );

      T0(
        [0, 1.075, s * .197],
        [-.10, 1.141, s * .176],
        .016, .015, d.collar, 30, 1
      );
    }
  }

  toon.render = function (...args) {
    if (active) {
      if (!active.headOnly)
        jersey(active.d);

      head(active.d, active.p);
    }

    return R0(...args);
  };

  // ===== LOCKER 8 MẪU =====

  locker = function () {
    rect(0, 0, 1280, 720, '#eaf1ff');

    txt('Locker', 52, 48, 39, ink, 'left');

    panel(36, 86, 510, 575);

    oval(291, 545, 154, 21, '#b4c6df');
    oval(291, 542, 119, 12, '#1c3258');

    avatar(
      mannequin(draft),
      291, 541, 190, rotation, .025
    );

    txt(
      'Kéo chuột để xoay',
      291, 601, 17, '#49607a'
    );

    panel(563, 86, 678, 575);

    txt('Mẫu 3D', 590, 120, 26, ink, 'left');

    looks.forEach((kit, i) => {
      const x = 585 + (i % 4) * 159;
      const y = 149 + Math.floor(i / 4) * 185;

      const picked =
        Object.keys(kit).every(
          k => k === 'num' || draft[k] === kit[k]
        ) &&
        (draft.model || 0) === (kit.model || 0);

      const name =
        i < firstNew
          ? 'Mẫu ' + (i + 1)
          : designs[i - firstNew].name;

      const hot = zone(
        x, y, 147, 174,
        () => {
          draft = { ...kit, num: draft.num };
          rotation = -.22;
        },
        name
      );

      rect(
        x, y, 147, 174,
        picked ? '#dceeff' :
        hot ? '#fff5c6' : white,
        16,
        picked ? blue : '#d2dbec',
        picked ? 4 : 2
      );

      avatar(
        mannequin({ ...kit, num: draft.num }),
        x + 73.5, y + 143, 59, -.19, .025
      );

      txt(
        name,
        x + 73.5, y + 157, 16,
        picked ? blue : ink
      );
    });

    // Số áo

    txt('Số áo', 589, 548, 22, ink, 'left');

    const change = d => {
      draft.num = (
        (Math.round(draft.num || 7) - 1 + d + 99) % 99
      ) + 1;
    };

    btn(735, 524, 58, 47, '−', () => change(-1));

    rect(
      803, 524, 86, 47,
      '#eaf1ff', 12, '#d2dbec', 2
    );

    txt(draft.num, 846, 547, 29);

    btn(899, 524, 58, 47, '+', () => change(1));

    btn(
      588, 589, 180, 48,
      'Thoát',
      () => scene = 'home',
      white, ink, 20
    );

    btn(
      785, 589, 433, 48,
      'Lưu và thoát',
      () => {
        outfit = { ...draft };
        save();
        scene = 'home';
      },
      blue, white, 22
    );

    txt(version, 1264, 706, 11, ink, 'right', 700);
  };

  // ===== XOAY NHÂN VẬT TRONG LOCKER =====

  const pointer = canvas.onpointerdown;

  canvas.onpointerdown = function (e) {
    if (scene !== 'locker')
      return pointer.call(canvas, e);

    e.preventDefault();
    canvas.focus();
    enableAudio();
    coords(e);

    touchUI = e.pointerType === 'touch';

    canvas.setPointerCapture(e.pointerId);

    for (const el of [...buttons].reverse()) {
      if (
        mx > el.x &&
        mx < el.x + el.w &&
        my > el.y &&
        my < el.y + el.h
      ) {
        sound('ui');
        el.fn();
        buttons = [];
        return;
      }
    }

    if (
      mx > 36 && mx < 546 &&
      my > 86 && my < 565
    ) {
      turning = false;
      dragHead = mx;
    }
  };

})();


// ===== VOLLEY CLUB V4.7.1 =====

;(() => {
  if (BallPhysics.v471) return;
  BallPhysics.v471 = true;

  // Bỏ va chạm với đầu

  const getVolumes = playerVolumes;

  playerVolumes = function () {
    return getVolumes().filter(part =>
      part.r !== .387 &&
      part.r !== .36
    );
  };

  // Chỉ ẩn bảng thể lực

  const renderHud = hud;

  hud = function () {
    const drawRect = rect;
    const drawText = txt;

    rect = function (x, y, w, h, ...args) {
      if (
        (x === 22 && y === 643 && w === 178) ||
        (x === 35 && y === 674 && h === 9)
      ) return;

      return drawRect(x, y, w, h, ...args);
    };

    txt = function (label, x, y, ...args) {
      if (
        label === 'THỂ LỰC' ||
        (x === 186 && y === 658)
      ) return;

      return drawText(label, x, y, ...args);
    };

    try {
      return renderHud();
    } finally {
      rect = drawRect;
      txt = drawText;
    }
  };

})();


// ===== VOLLEY CLUB V4.8 =====
// MULTIPLAYER TEAM SELECTION

;(() => {
  if (BallPhysics.v48) return;
  BallPhysics.v48 = true;

  const TEAM_VERSION = 5;

  const sideOf = slot => slot < 4 ? 1 : -1;

  const teamName = s =>
    s === 1 ? 'Chủ nhà' : 'Khách';

  // ===== QUẢN LÝ ĐỘI HÌNH =====

  function roster() {
    return [
      {
        slot: online.slot,
        name: online.savedName || 'Chủ phòng',
        host: true
      },
      ...[...online.peers.values()].map(r => ({
        slot: r.slot,
        name: r.name,
        host: false
      }))
    ];
  }

  function freeSlot(s) {
    const used = new Set(
      roster().map(r => r.slot)
    );

    const start = s === 1 ? 0 : 4;

    for (let i = 0; i < settings.n; i++) {
      if (!used.has(start + i))
        return start + i;
    }

    return -1;
  }

  function joinSlot() {
    const list = roster();

    const a = list.filter(
      r => r.slot < 4
    ).length;

    const b = list.length - a;

    const preferred =
      a < b ? 1 :
      b < a ? -1 :
      -sideOf(online.slot);

    const first = freeSlot(preferred);

    return first >= 0
      ? first
      : freeSlot(-preferred);
  }

  // ===== CHỌN ĐỘI =====

  function selectSide(s, remote = null) {
    if (s !== 1 && s !== -1) return;
    if (online.mode !== 'host') return;

    const tell = msg => {
      if (remote) {
        netSafeSend(remote.conn, {
          t: 'notice',
          message: msg
        });
      } else {
        online.status = msg;
        netRender();
      }
    };

    if (online.started) {
      return tell(
        'Hãy đợi đến khi trận kết thúc.'
      );
    }

    const current = remote
      ? remote.slot
      : online.slot;

    if (sideOf(current) === s) return;

    const slot = freeSlot(s);

    if (slot < 0) {
      return tell(
        'Đội ' + teamName(s) + ' đã đầy.'
      );
    }

    if (remote) {
      remote.slot = slot;
      remote.input = netInput();
    } else {
      online.slot = slot;
    }

    online.status = 'Đã cập nhật đội hình.';

    netLobby();
  }

  // ===== ĐỒNG BỘ PHÒNG CHỜ =====

  netLobby = function () {
    const list = roster();

    online.roster = list;

    for (const r of online.peers.values()) {
      netSafeSend(r.conn, {
        t: 'lobby',
        config: netConfig(),
        roster: list,
        started: online.started,
        slot: r.slot
      });
    }

    netRender();
  };

  // ===== KẾT NỐI MULTIPLAYER =====

  netConnect = async function (host, code, name) {
    if (online.loading || online.mode) return;

    online.loading = true;
    online.status = 'Đang kết nối…';

    netRender();

    try {
      const Peer = await netLoad();

      if (!online.loading) return;

      online.room = host ? netRoomCode() : code;
      online.mode = host ? 'host' : 'guest';
      online.slot = 0;
      online.received = 0;
      online.started = false;
      online.roster = [];

      const peer = online.peer = host
        ? new Peer(NET_PREFIX + online.room)
        : new Peer();

      const timeout = setTimeout(() => {
        if (
          online.peer === peer &&
          online.loading
        ) {
          netFail('Kết nối quá lâu. Hãy thử lại.');
        }
      }, 20000);

      peer.on('error', e => {
        if (online.peer !== peer) return;

        clearTimeout(timeout);

        if (
          online.loading ||
          e.type === 'peer-unavailable'
        ) {
          netFail(
            e.type === 'peer-unavailable'
              ? 'Không tìm thấy phòng.'
              : 'Lỗi kết nối: ' + e.type
          );
        } else {
          online.status =
            'Mạng tín hiệu bị gián đoạn.';

          netRender();
        }
      });

      peer.on('open', () => {
        if (online.peer !== peer) return;

        if (host) {
          clearTimeout(timeout);

          online.loading = false;

          online.status =
            'Chia sẻ mã phòng cho bạn bè.';

          netLobby();
          return;
        }

        const conn = online.conn = peer.connect(
          NET_PREFIX + code,
          {
            reliable: true,
            serialization: 'json'
          }
        );

        conn.on('open', () => {
          netSafeSend(conn, {
            t: 'hello',
            v: TEAM_VERSION,
            name,
            kit: outfit
          });
        });

        conn.on('data', m => {
          if (
            online.conn !== conn ||
            !m ||
            typeof m !== 'object'
          ) return;

          if (m.t === 'reject') {
            clearTimeout(timeout);
            netFail(m.message);
            return;
          }

          if (m.t === 'notice') {
            online.status = m.message;
            netRender();
            return;
          }

          if (m.t === 'lobby') {
            clearTimeout(timeout);

            const backToLobby =
              online.started && !m.started;

            online.loading = false;
            online.slot = m.slot;
            online.roster = m.roster;

            Object.assign(settings, m.config);

            if (backToLobby) {
              online.started = false;
              phase = 'menu';
              scene = 'home';

              clearInput();
              netOpen();
            }

            online.status = m.started
              ? 'Trận đang diễn ra.'
              : 'Chọn đội và chờ chủ phòng bắt đầu.';

            netRender();

          } else if (m.t === 'state') {
            netApply(m);
          }
        });

        conn.on('close', () => {
          if (online.conn === conn) {
            netFail(
              'Chủ phòng đã rời hoặc mất kết nối.'
            );
          }
        });

        conn.on('error', () => {
          if (online.conn === conn) {
            netFail(
              'Không kết nối được với chủ phòng.'
            );
          }
        });
      });

      // ===== HOST NHẬN NGƯỜI CHƠI =====

      if (host) {
        peer.on('connection', conn => {
          if (online.peer !== peer) return;

          let r = null;

          conn.on('data', m => {
            if (
              online.peer !== peer ||
              !m ||
              typeof m !== 'object'
            ) return;

            if (!r && m.t === 'hello') {
              const reject = message => {
                netSafeSend(conn, {
                  t: 'reject',
                  message
                });

                setTimeout(
                  () => conn.close(),
                  800
                );
              };

              if (m.v !== TEAM_VERSION) {
                return reject(
                  'Hãy cập nhật cả hai máy lên V4.8.'
                );
              }

              if (online.started)
                return reject('Trận đang diễn ra.');

              const slot = joinSlot();

              if (slot < 0)
                return reject('Phòng đã đầy.');

              r = {
                conn,
                slot,
                name: netName(m.name),
                kit: netKit(m.kit),
                input: netInput()
              };

              online.peers.set(conn.peer, r);

              netLobby();
              return;
            }

            if (
              !r ||
              online.peers.get(conn.peer) !== r
            ) return;

            if (m.t === 'team') {
              selectSide(m.side, r);
              return;
            }

            if (!online.started) return;

            if (m.t === 'input')
              netReadInput(r, m);

            if (
              m.t === 'action' &&
              Number.isInteger(m.k) &&
              m.k >= 0 &&
              m.k <= 4 &&
              typeof m.on === 'boolean' &&
              r.input.events.length < 32
            ) {
              r.input.events.push([m.k, m.on]);
              r.input.at = performance.now();
            }

            if (m.t === 'release') {
              r.input = netInput();

              const p = players.find(
                p => p.ai === r.slot
              );

              if (p) p.wind = 0;
            }
          });

          conn.on('close', () => {
            if (
              !r ||
              online.peers.get(conn.peer) !== r
            ) return;

            online.peers.delete(conn.peer);

            if (online.started) {
              const p = players.find(
                p => p.ai === r.slot
              );

              if (p) {
                p.online = false;
                p.name = 'NPC ' + (p.i + 1);
                p.wind = 0;
              }
            }

            netLobby();
          });
        });
      }

    } catch (e) {
      netFail(
        e.message || 'Không thể tạo kết nối.'
      );
    }
  };

  // ===== BẮT ĐẦU TRẬN ĐÚNG ĐỘI =====

  netStart = function () {
    if (online.mode !== 'host') return;

    if (!online.peers.size) {
      online.status =
        'Cần ít nhất 1 người bạn vào phòng.';

      netRender();
      return;
    }

    online.started = true;

    newMatch();

    const first = me;

    const host = players.find(
      p => p.ai === online.slot
    ) || first;

    if (host !== first) {
      first.name = 'NPC ' + (first.i + 1);
      first.kit = { ...looks[0] };
      first.online = false;
    }

    me = host;
    me.kit = { ...outfit };
    me.online = true;
    me.name = online.savedName || 'Chủ phòng';

    for (const r of online.peers.values()) {
      const p = players.find(
        p => p.ai === r.slot
      );

      if (p) {
        p.online = true;
        p.name = r.name;

        Object.assign(p.kit, r.kit || {});
      }

      r.input = netInput();
    }

    clearInput();

    aim = pos(0, -me.s * L * .68);
    rawAim = null;
    autoTarget = true;
    fixedAim = false;

    scene = 'match';
    cam = null;
    statsOpen = false;
    carry = 0;

    netHide();
    canvas.focus();

    const msg = netSnap();

    for (const r of online.peers.values())
      netSafeSend(r.conn, msg);
  };

  // ===== ĐIỀU KHIỂN KHI ĐỔI ĐỘI =====

  const controlBefore = controls;

  controls = function () {
    if (
      online.mode !== 'host' ||
      me.ai !== online.slot ||
      me.s > 0
    ) {
      return controlBefore();
    }

    const saved = keys;
    const sx = dirX;
    const sz = dirZ;

    const flipped = { ...keys };

    for (const [a, b] of [
      ['KeyA', 'KeyD'],
      ['KeyW', 'KeyS'],
      ['ArrowLeft', 'ArrowRight'],
      ['ArrowUp', 'ArrowDown']
    ]) {
      flipped[a] = saved[b];
      flipped[b] = saved[a];
    }

    keys = flipped;
    dirX = -sx;
    dirZ = -sz;

    try {
      return controlBefore();
    } finally {
      if (keys === flipped) {
        keys = saved;
        dirX = sx;
        dirZ = sz;
      }
    }
  };

  const setupBefore = setup;

  setup = function () {
    const result = setupBefore();

    if (
      online.mode === 'host' &&
      me?.s < 0
    ) {
      aim = pos(0, -me.s * L * .68);
    }

    return result;
  };

  // ===== CHỌN LẠI ĐỘI SAU TRẬN =====

  const startBefore = start;

  start = function () {
    if (
      online.mode === 'host' &&
      scene === 'end'
    ) {
      return netOpen();
    }

    return startBefore();
  };

  function reopenLobby() {
    if (
      online.mode !== 'host' ||
      scene !== 'end'
    ) return;

    online.started = false;

    phase = 'menu';
    scene = 'home';

    clearInput();

    online.status =
      'Chọn lại đội cho trận tiếp theo.';

    netLobby();
    netOpen();
  }

  // ===== GIAO DIỆN PHÒNG CHỌN ĐỘI =====

  const renderBefore = netRender;

  netRender = function () {
    if (
      !online.panel ||
      online.panel.hidden
    ) return;

    if (
      !online.mode ||
      online.loading
    ) return renderBefore();

    const box = document.createElement('div');

    box.className = 'box';

    function node(tag, label, parent = box) {
      const e = document.createElement(tag);

      if (label != null)
        e.textContent = label;

      parent.appendChild(e);

      return e;
    }

    function btn(
      label,
      fn,
      parent = box,
      primary = false
    ) {
      const e = node(
        'button', label, parent
      );

      if (primary)
        e.className = 'blue';

      e.onclick = fn;

      return e;
    }

    node('h2', 'Multiplayer');

    if (online.status)
      node('p', online.status);

    node('small', 'Mã phòng');

    node('p', online.room).className = 'code';

    btn('Sao chép mã', async () => {
      try {
        await navigator.clipboard.writeText(
          online.room
        );

        online.status = 'Đã sao chép mã.';

      } catch {
        online.status =
          'Hãy sao chép mã ở phía trên.';
      }

      netRender();
    });

    const list = online.roster || [];

    const current = sideOf(online.slot);

    node(
      'p',
      settings.n + 'v' + settings.n +
      ' · ' + list.length +
      '/' + (settings.n * 2) + ' người'
    );

    const row = node('div');

    row.className = 'row';

    // Hai đội

    for (const s of [1, -1]) {
      const members = list.filter(
        r => sideOf(r.slot) === s
      );

      const team = node('div', null, row);

      Object.assign(team.style, {
        flex: '1',
        minWidth: '0',
        padding: '10px',

        border:
          '2px solid ' +
          (
            current === s
              ? '#1677ff'
              : '#d4dce8'
          ),

        borderRadius: '12px',

        background:
          s === 1
            ? '#d9f9e8'
            : '#ffe0ef'
      });

      node(
        'strong',
        teamName(s) +
        ' · ' + members.length +
        '/' + settings.n,
        team
      );

      for (let i = 0; i < settings.n; i++) {
        const slot =
          (s === 1 ? 0 : 4) + i;

        const r = members.find(
          x => x.slot === slot
        );

        node(
          'p',
          r
            ? (
                slot === online.slot
                  ? '● '
                  : ''
              ) +
              r.name +
              (r.host ? ' ♛' : '')
            : 'NPC ' + (i + 1),
          team
        );
      }

      if (!online.started) {
        const full =
          members.length >= settings.n;

        const choice = btn(
          current === s
            ? 'Đã chọn'
            : full
              ? 'Đội đã đầy'
              : 'Chọn đội',

          () => {
            if (online.mode === 'host') {
              selectSide(s);
            } else {
              netSafeSend(online.conn, {
                t: 'team',
                side: s
              });
            }
          },

          team,

          current === s
        );

        choice.disabled =
          current === s || full;

        choice.style.opacity =
          choice.disabled ? '.72' : '1';
      }
    }

    node(
      'small',
      'Vị trí còn trống do NPC điều khiển.'
    );

    if (
      online.mode === 'host' &&
      !online.started
    ) {
      const startButton = btn(
        'Bắt đầu trận',
        netStart,
        box,
        true
      );

      startButton.disabled =
        !online.peers.size;
    }

    if (
      online.mode === 'host' &&
      scene === 'end'
    ) {
      btn(
        'Chọn lại đội',
        reopenLobby,
        box,
        true
      );

      btn('Chơi lại', netStart);
    }

    if (online.started) {
      btn(
        'Tiếp tục xem trận',
        () => {
          netHide();
          canvas.focus();
        }
      );

    } else if (online.mode === 'guest') {
      node(
        'small',
        'Đợi chủ phòng bắt đầu trận đấu.'
      );
    }

    btn(
      'Rời phòng',
      () => netLeave()
    );

    online.panel.replaceChildren(box);
  };

})();


// ===== VOLLEY CLUB V4.9 =====

;(() => {
  if (BallPhysics.v49) return;
  BallPhysics.v49 = true;

  // ===== LUẬT PHÁT BÓNG 1 CHẠM =====

  function serveFlight() {
    return phase === 'live' &&
           action === 'serve' &&
           last;
  }

  const oldTouch = touch;

  touch = function (p, k, ...args) {
    if (
      serveFlight() &&
      p.s === last.s &&
      k !== 'block' &&
      age >= .075 &&
      reachable(p, k)
    ) {
      finish(
        -p.s,
        'Lỗi phát bóng: chỉ được 1 chạm'
      );

      return true;
    }

    return oldTouch(p, k, ...args);
  };

  // Tránh va chạm thừa khi bóng vừa rời tay

  const oldVolumes = playerVolumes;

  playerVolumes = function () {
    const parts = oldVolumes();

    if (serveFlight() && age < .15) {
      return parts.filter(
        part => part.player !== last
      );
    }

    return parts;
  };

  // Tính lỗi nếu bóng phát chạm lại người cùng đội

  const oldCollision = ballCollision;

  ballCollision = function (
    kind, ball, part, speed
  ) {
    if (
      kind === 'body' &&
      serveFlight() &&
      part?.player?.s === last.s &&
      (part.player !== last || age >= .15)
    ) {
      finish(
        -last.s,
        'Lỗi phát bóng: chỉ được 1 chạm'
      );

      return;
    }

    return oldCollision(
      kind, ball, part, speed
    );
  };

  // ===== SHIFT CHẠY NƯỚC RÚT =====

  const oldControls = controls;

  controls = function () {
    const saved = keys;

    const mapped = {
      ...saved,

      KeyR: !!(
        saved.ShiftLeft ||
        saved.ShiftRight
      ),

      ShiftLeft: !!saved.KeyR,

      ShiftRight: false
    };

    keys = mapped;

    try {
      return oldControls();
    } finally {
      if (keys === mapped)
        keys = saved;
    }
  };

  // ===== CẬP NHẬT HƯỚNG DẪN =====

  const oldText = txt;

  txt = function (label, x, y, ...args) {
    if (
      scene === 'match' &&
      label === 'R' &&
      x === 1226
    ) {
      label = 'Shift';
    }

    if (scene === 'help') {
      if (label === 'Shift' && x === 252)
        label = 'R';

      if (label === 'R / nhấn đúp')
        label = 'Shift / nhấn đúp';

      if (
        typeof label === 'string' &&
        label.startsWith(
          'Phát đứng bằng cách giữ trái lần nữa.'
        )
      ) {
        label =
          'Phát đứng: giữ trái lần nữa. ' +
          'Đội phát chỉ 1 chạm. ' +
          'Hết lực: nằm đến hết pha bóng.';
      }
    }

    return oldText(label, x, y, ...args);
  };

})();



// ===== VOLLEY CLUB V4.10 =====
;(() => {
  if (BallPhysics.v410) return;
  BallPhysics.v410 = true;

  const modelId = 6;
  const skin = '#f2be94';
  const hair = '#302822';
  const shorts = '#d52e36';
  const redDark = '#9e2630';
  const waist = '#356b93';

  looks.push({
    skin:1, num:7, top:1, hair:3,
    tone:1, face:1, trim:1, acc:0,
    model:modelId
  });

  const kitBefore = netKit;
  netKit = function (s) {
    const result = kitBefore(s);
    if (s?.model === modelId) result.model = modelId;
    return result;
  };

  const avatarBefore = avatar;
  const B0 = toon.blob, T0 = toon.rod, R0 = toon.render;
  let custom = null;

  avatar = function (p,u,v,S,yaw,el=0,hero=false,headOnly=false) {
    const prev = custom;
    custom = p.kit.model === modelId ? {p,headOnly} : null;
    try {
      return avatarBefore(p,u,v,S,yaw,el,hero,headOnly);
    } finally {
      custom = prev;
    }
  };

  toon.blob = function (...a) {
    if (!custom) return B0(...a);
    if (a[8] === 2) return;

    if (a[7] === 5) {
      const [x,y,z] = a;
      B0(x,y,z,.085,.055,.124,skin,5);
      for(let i=0;i<4;i++) {
        B0(x+(i-1.5)*.033,y-.009,z+.105,
          .023,.027,.035,skin,5);
      }
      return;
    }

    if (a[7] === 7 || a[6] === skins[custom.p.kit.skin])
      a[6] = skin;

    return B0(...a);
  };

  toon.rod = function (A,B,r,t,col,id,mode=0,axial=false) {
    if (!custom)
      return T0(A,B,r,t,col,id,mode,axial);

    if (mode === 2 || (id === 30 && mode === 1))
      return;

    if (id === 6) col = shorts;
    else if (id === 7 || col === skins[custom.p.kit.skin])
      col = skin;

    return T0(A,B,r,t,col,id,mode,axial);
  };

  // ===== ĐẦU VÀ KHUÔN MẶT 3D =====

  function head(p) {
    const B=(x,y,z,w,h,d,col,id=12)=>
      B0(x,y,z,w,h,d,col,id,2);

    const T=(a,b,r,t,col,id=31)=>
      T0(a,b,r,t,col,id,2);

    B(0,.006,0,.421,.389,.364,skin);
    B(0,-.157,.036,.352,.239,.312,skin);

    for(const s of [-1,1]) {
      B(s*.399,-.086,.013,.074,.088,.072,skin);
      B(s*.436,-.088,.059,.034,.044,.018,'#cf936d',31);
    }

    // Tóc đen rối.
    B(0,.146,-.125,.424,.304,.314,hair,13);
    B(0,.281,-.018,.411,.197,.344,hair,13);

    const shades=['#302822','#3d332b','#493c31','#392f27'];

    for(let i=0;i<13;i++) {
      const a=i*TAU/13;
      const c=shades[i%shades.length];

      T(
        [Math.cos(a)*.274,.25,Math.sin(a)*.244],
        [Math.cos(a)*.432,.22+.075*Math.sin(i*2.4),
         Math.sin(a)*.361],
        .081,.004,c,13
      );
    }

    for(let i=0;i<9;i++) {
      const x=-.317+i*.077;
      const y=.318+.050*Math.cos(i*.54);
      const z=.257-.063*(x/.35)**2;
      const endY=.159+.09*Math.sin(i*1.81);
      const c=shades[(i+1)%shades.length];

      T([x-.034,y,z-.12],
        [x+.05,endY,z+.105],
        .091,.002,c,13);

      T([x,y+.053,z-.16],
        [x+.064,y+.12,z-.21],
        .071,.003,c,13);
    }

    const Z=(x,y)=>Math.max(
      .364*Math.sqrt(Math.max(0,
        1-(x/.421)**2-((y-.006)/.389)**2)),
      .036+.312*Math.sqrt(Math.max(0,
        1-(x/.352)**2-((y+.157)/.239)**2))
    );

    const mark=(x,y,X,Y,r,col,o=.013)=>
      T([x,y,Z(x,y)+o],[X,Y,Z(X,Y)+o],r,r,col);

    const shut=p.exhausted||(time+.71*p.ai)%5.5>5.379;

    // Mắt, lông mày và hoạt ảnh chớp mắt.
    for(const s of [-1,1]) {
      const x=s*.151,y=-.025,z=Z(x,y);

      mark(x-s*.063,.067,x+s*.024,.092,.015,'#977154');
      mark(x+s*.024,.092,x+s*.077,.067,.012,'#977154');

      if (shut) {
        mark(x-.072,y,x+.072,y,.010,'#674735');
      } else {
        B(x,y,z+.007,.084,.042,.025,'#aa795d',31);
        B(x,y,z+.018,.079,.033,.023,'#fff7ed',31);
        B(x-s*.008,y,z+.037,.031,.034,.018,'#3a2925',31);
        B(x-s*.008,y,z+.051,.018,.022,.012,'#171515',31);
        B(x-.014,y+.011,z+.063,.008,.008,.005,'#ffffff',31);
        mark(x-.07,y+.026,x+.068,y+.026,.008,'#654435',.033);
      }
    }

    B(0,-.088,Z(0,-.088)-.017,
      .045,.081,.044,'#f5c9a0',31);

    B(0,-.143,Z(0,-.143)+.024,
      .053,.040,.048,skin,31);

    for(const s of [-1,1])
      B(s*.034,-.166,Z(s*.034,-.166)+.018,
        .012,.009,.016,'#b57655',31);

    B(0,-.217,Z(0,-.217)+.004,
      .074,.018,.019,'#cf896c',31);

    mark(-.075,-.226,0,-.230,.011,'#9a5c48',.021);
    mark(0,-.230,.075,-.226,.011,'#9a5c48',.021);

    B(0,-.247,Z(0,-.247)+.009,
      .059,.016,.017,'#e6a183',31);
  }

  // ===== QUẦN ĐỎ VÀ DÂY CHUYỀN =====

  function outfitDetails(p) {

    T0([0,.666,0],[0,.708,0],
      .245,.232,waist,30,1);

    for(const side of [-1,1]) {
      for(const leg of [-1,1]) {
        for(let row=0;row<3;row++) {
          for(let i=-1;i<=1;i++) {
            const y=.49+row*.058;
            const h=leg*(.123-(y-.46)*.077);
            const dx=i*.064+(row%2?.010:0);
            const x=h+dx;
            const z=side*Math.sqrt(Math.max(.001,.127**2-dx**2));

            B0(x,y,z+side*.003,
              .023,.013,.011,redDark,6,1);

            B0(x-.008,y+.003,z+side*.013,
              .007,.005,.005,'#ed7b74',31,1);
          }
        }
      }

      // Dây chuyền bạc.
      const chain=q=>{
        const x=.138*q;
        const y=.958+.178*q*q;
        const z=side*(.204-.042*q*q);
        return [x,y,z];
      };

      for(let i=0;i<16;i++) {
        T0(chain(i/8-1),chain((i+1)/8-1),
          .009,.009,i%2?'#c7cbd0':'#929ca8',31,1);
      }

      // Hiển thị số trên quần.
      const digits=String(p.kit.num||7);

      const seg=[
        [-1,2,1,2],[1,2,1,0],[1,0,1,-2],
        [1,-2,-1,-2],[-1,-2,-1,0],
        [-1,0,-1,2],[-1,0,1,0]
      ];

      const map=[
        '012345','12','01643','01623','5612',
        '05623','056234','012','0123456','015623'
      ];

      const center=.121*side;

      for(let k=0;k<digits.length;k++) {
        const x0=center+(k-(digits.length-1)/2)*.045;

        const point=(x,y)=>{
          const X=x0+x*.014;
          const dx=X-center;
          const Z=side*(Math.sqrt(
            Math.max(.002,.13**2-dx**2))+.027);
          return [X,.574+y*.021,Z];
        };

        for(const j of map[+digits[k]]||'') {
          const [a,b,c,d]=seg[j];

          T0(point(a,b),point(c,d),
            .008,.008,'#fff6de',31,1);
        }
      }
    }
  }

  toon.render = function (...args) {
    if (custom) {
      if (!custom.headOnly)
        outfitDetails(custom.p);

      head(custom.p);
    }

    return R0(...args);
  };

  // ===== MENU NHÂN VẬT =====

  const names = [
    'Mẫu 1','Mẫu 2','Mẫu 3',
    'Đỏ xanh','Trắng lam','Lam đậm',
    'Vàng xanh','Xanh đỏ','Quần đỏ'
  ];

  locker = function () {
    rect(0,0,1280,720,'#eaf1ff');
    txt('Nhân vật',52,48,39,ink,'left');

    panel(36,86,510,575);

    oval(291,545,154,21,'#b4c6df');
    oval(291,542,119,12,'#1c3258');

    avatar(mannequin(draft),
      291,541,190,rotation,.025);

    txt('Kéo chuột để xoay',
      291,601,17,'#49607a');

    panel(563,86,678,575);
    txt('Mẫu 3D',590,120,26,ink,'left');

    looks.forEach((kit,i)=>{
      const x=583+(i%5)*128;
      const y=149+Math.floor(i/5)*185;

      const picked=Object.keys(kit).every(k=>
        k==='num'||draft[k]===kit[k]
      )&&(draft.model||0)===(kit.model||0);

      const name=names[i]||'Mẫu '+(i+1);

      const hot=zone(x,y,118,174,()=>{
        draft={...kit,num:draft.num};
        rotation=-.22;
      },name);

      rect(x,y,118,174,
        picked?'#dceeff':hot?'#fff5c6':white,
        15,picked?blue:'#d2dbec',picked?4:2);

      avatar(mannequin({...kit,num:draft.num}),
        x+59,y+143,58,-.19,.025);

      txt(name,x+59,y+157,14,picked?blue:ink);
    });

    txt('Số áo',589,548,22,ink,'left');

    const change = d => {
      draft.num=((Math.round(
        draft.num||7)-1+d+99)%99)+1;
    };

    btn(735,524,58,47,'−',()=>change(-1));

    rect(803,524,86,47,
      '#eaf1ff',12,'#d2dbec',2);

    txt(draft.num,846,547,29);

    btn(899,524,58,47,'+',()=>change(1));

    btn(588,589,180,48,'Thoát',
      ()=>scene='home',white,ink,20);

    btn(785,589,433,48,'Lưu và thoát',()=>{
      outfit={...draft};
      save();
      scene='home';
    },blue,white,22);

    txt('V4.10 · Thêm mẫu quần đỏ',
      1264,706,11,ink,'right',700);
  };
})();



// ===== VOLLEY CLUB V4.11 =====
;(() => {
  if (BallPhysics.v411) return;
  BallPhysics.v411 = true;

  const FILE = './volleyball.mp3';
  const previousSound = sound;
  const previousEnableAudio = enableAudio;

  let bank = [];
  let loading = false;
  let lastSample = null;

  // Tách tiếng va chạm từ bản thu thực tế.
  function extract(buffer) {
    const sr = buffer.sampleRate;
    const step = Math.max(1, Math.round(sr * .01));
    const data = buffer.getChannelData(0);
    const level = [], bass = [];

    let lp = 0;
    const a = 1 - Math.exp(-2 * Math.PI * 750 / sr);

    for (let i = 0; i < data.length; i += step) {
      let e = 0, low = 0;
      const end = Math.min(i + step, data.length);

      for (let j = i; j < end; j++) {
        const x = data[j];
        lp += a * (x - lp);
        e += x*x;
        low += lp*lp;
      }

      level.push(Math.sqrt(e / (end - i)));
      bass.push(Math.sqrt(low / (end - i)));
    }

    const maxLevel = level.reduce(
      (m,x)=>Math.max(m,x),0
    );

    if (maxLevel < .001) return [];

    const candidates = [];

    for (let i = 3; i < level.length - 3; i++) {
      const history = level.slice(
        Math.max(0,i-26),i-2
      );

      history.sort((a,b)=>a-b);

      const noise = history[
        Math.floor(history.length*.5)
      ] || .001;

      const peak = Math.max(
        level[i],level[i+1],level[i+2]
      );

      const attack = peak / Math.max(
        .001,noise,level[i-3]*.7
      );

      const body = bass[i] / Math.max(.001,level[i]);

      if (
        peak < maxLevel*.055 ||
        attack < 1.7 ||
        body < .25
      ) continue;

      const score = peak *
        Math.min(attack,9) * (.5+body);

      candidates.push({i,score,peak,body});
    }

    const hits = [];

    for (const h of candidates.sort(
      (a,b)=>b.score-a.score
    )) {
      if (
        hits.every(x=>Math.abs(x.i-h.i)>25)
      ) hits.push(h);

      if (hits.length>=18) break;
    }

    if (!hits.length) return [];
    hits.sort((a,b)=>a.i-b.i);

    const result = [];

    for (let k=0;k<hits.length;k++) {
      const h=hits[k];
      let i=h.i;

      while(
        i>Math.max(0,h.i-4) &&
        level[i-1]>.24*h.peak
      ) i--;

      const start=Math.max(
        0,Math.round(i*step-sr*.012)
      );

      const next=k+1<hits.length
        ? hits[k+1].i*step-Math.round(sr*.035)
        : data.length;

      const end=Math.min(
        data.length,next,
        start+Math.round(sr*.32)
      );

      if(end-start<sr*.07) continue;

      const len=end-start;
      const sample=audio.createBuffer(1,len,sr);
      const samples=sample.getChannelData(0);

      let peak=0;

      for(let j=0;j<len;j++) {
        peak=Math.max(
          peak,Math.abs(data[start+j])
        );
      }

      if(peak<.001) continue;

      for(let j=0;j<len;j++) {
        const fade=Math.min(
          1,j/(sr*.006),
          (len-j-1)/(sr*.055)
        );

        samples[j]=data[start+j]*.82/peak*fade;
      }

      result.push({
        sample,
        weight:h.peak,
        body:h.body
      });
    }

    return result.sort((a,b)=>a.weight-b.weight);
  }

  async function loadSound() {
    if (!audio || loading || bank.length) return;

    loading = true;

    try {
      const response = await fetch(FILE);

      if (!response.ok)
        throw new Error('HTTP '+response.status);

      const buffer = await audio.decodeAudioData(
        await response.arrayBuffer()
      );

      bank = extract(buffer);

      if (!bank.length)
        throw new Error('No isolated impacts found');

      console.info(
        'Volley Club: loaded',
        bank.length,
        'real ball sounds'
      );

    } catch (error) {
      console.warn('Volley Club audio:',error);
    }
  }

  enableAudio = function (...args) {
    const result = previousEnableAudio(...args);

    if(audio) loadSound();

    return result;
  };

  // Âm lượng và tốc độ theo từng kỹ thuật.

  const profiles = {
    toss:      [.0,.50,.23,1.04],
    set:       [.0,.58,.42,1.02],
    bump:      [.0,.82,.64,1.00],
    dig:       [.2,.90,.67,.98],
    body:      [.0,.65,.43,.96],
    serve:     [.4,1.0,.78,1.00],
    jumpServe: [.55,1.0,.88,1.00],
    spike:     [.55,1.0,.95,1.00],
    block:     [.35,1.0,.73,.99],
    ground:    [.0,1.0,.65,.95]
  };

  sound = function (kind,strength=1) {
    if (!audio || settings.mute || auto) return;

    if (!bank.length)
      return previousSound(kind,strength);

    if (
      (kind==='serve'||kind==='spike') &&
      b?.kind==='jumpServe'
    ) kind='jumpServe';

    const profile=profiles[kind];

    if (!profile)
      return previousSound(kind,strength);

    const [lo,hi,vol,rate]=profile;

    let options=bank.slice(
      Math.floor(lo*(bank.length-1)),
      Math.max(1,Math.ceil(hi*bank.length))
    );

    if (kind==='ground') {
      options=[...options].sort(
        (a,b)=>b.body-a.body
      );

      options=options.slice(
        0,Math.max(1,Math.ceil(options.length*.55))
      );
    }

    const different=options.filter(
      x=>x!==lastSample
    );

    if(different.length) options=different;

    const chosen=options[
      Math.floor(Math.random()*options.length)
    ];

    if(!chosen)
      return previousSound(kind,strength);

    lastSample=chosen;

    const src=audio.createBufferSource();
    const gain=audio.createGain();

    src.buffer=chosen.sample;

    src.playbackRate.value=
      rate*(.98+Math.random()*.04);

    const force=Math.max(
      0,Math.min(1.15,Number(strength)||0)
    );

    gain.gain.value=vol*force*.75;

    src.connect(gain);
    gain.connect(audio.destination);
    src.start();
  };
})();


// ===== VOLLEY CLUB V4.13 • Dán cuối game.js V4.12 =====
;(() => {
  if (BallPhysics.v413) return;
  BallPhysics.v413 = true;
  const note = 'V4.13 · Shift −50% · Tên đội · Camera tự do · Ngắm phát bóng';

  // V4.9 đã chuyển Shift thành KeyR trước khi gọi walk.
  const walk0 = walk;
  walk = function (p,x,z,fast,strafe) {
    if (!auto && p === me && keys.KeyR && fast && !strafe &&
        !p.y && !p.vy && !p.exhausted && p.st > 0) {
      const k = .5 / max(1,hypot(x,z));
      x *= k; z *= k;
    }
    return walk0(p,x,z,fast,strafe);
  };

  // Tên đội thuộc về phòng. Chỉ chủ phòng được chỉnh.
  const defaults = ['Chủ nhà','Khách'];
  const clean = (s,i) => Array.from(String(s || '').normalize('NFC')
    .replace(/[\u0000-\u001f\u007f\u200b-\u200f\u202a-\u202e\u2066-\u2069]/g,'')
    .trim().replace(/\s+/g,' ')).slice(0,16).join('') || defaults[i];
  let teams = defaults.slice();
  let pending = null;
  const names = () => online.mode ? teams : defaults;
  // Object.assign(settings, config) nhận tên ở cả lobby và snapshot.
  Object.defineProperty(settings, 'vcTeams', {
    configurable:true, enumerable:false,
    get: () => teams.slice(),
    set: v => {
      if (online.mode === 'guest' && Array.isArray(v))
        teams = defaults.map((_,i) => clean(v[i],i));
    }
  });
  const config0 = netConfig, connect0 = netConnect;
  netConfig = () => ({...config0(),vcTeams:teams.slice()});
  netConnect = function (...args) {
    if (!online.mode && !online.loading) {
      teams = defaults.slice(); pending = null;
    }
    return connect0(...args);
  };
  function applyNames() {
    if (online.mode !== 'host' || online.started || !pending) return;
    teams = pending.map(clean);
    pending = null;
  }
  const start0 = netStart;
  netStart = function (...args) {
    applyNames();
    return start0(...args);
  };
  const render0 = netRender;
  netRender = function () {
    render0();
    const panel = online.panel;
    if (!panel || panel.hidden || !online.mode || online.loading) return;
    const heads = panel.querySelectorAll('.row strong');
    if (heads.length !== 2) return;
    const edit = online.mode === 'host' && !online.started;
    const row = heads[0].parentElement.parentElement;
    heads.forEach((title,i) => {
      const count = title.textContent.split(' · ').pop();
      title.textContent = teams[i] + ' · ' + count;
      title.style.overflowWrap = 'anywhere';
      if (!edit) return;
      const input = document.createElement('input');
      input.maxLength = 16;
      input.value = (pending || teams)[i];
      input.placeholder = defaults[i];
      input.setAttribute('aria-label','Tên đội ' + defaults[i]);
      input.style.boxSizing = 'border-box';
      input.oninput = () => {
        if (!pending) pending = teams.slice();
        pending[i] = input.value;
      };
      input.onkeydown = e => {
        if (e.key === 'Enter' && !e.isComposing) {
          e.preventDefault(); applyNames(); netLobby();
        }
      };
      title.after(input);
    });
    if (edit) {
      const saveNames = document.createElement('button');
      saveNames.textContent = 'Lưu tên hai đội';
      saveNames.onclick = () => {
        applyNames();
        online.status = 'Đã lưu tên đội.';
        netLobby();
      };
      row.after(saveNames);
    }
  };

  const score0 = scoreLine;
  function fit(label,x,y,maxWidth,fontSize,color,outline) {
    c.save();
    c.font = '900 '+fontSize+'px "Segoe UI",Arial,sans-serif';
    const ratio = min(1,maxWidth/max(1,c.measureText(label).width));
    c.translate(x,y);
    c.scale(ratio,1);
    txt0(label,0,0,fontSize,color,'center',900,outline,outline?8:0);
    c.restore();
  }
  scoreLine = function () {
    if (!online.mode) return score0();
    rect(367,11,546,49,'#111522',21,ink,2);
    names().forEach((label,i) => {
      const x = i ? 709 : 369;
      rect(x,13,202,45,i?'#ff77bb':'#66fc95',18);
      fit(label,x+101,35,186,18,ink);
      if (serveSide === (i ? -1 : 1)) volley(i?929:351,35,12,.25);
    });
    txt(score.join('  –  '),640,34,25,white);
    rect(552,64,176,24,'#111522',14);
    const setNo = min(3,history.length+1-(wonSet?1:0));
    txt('Hiệp '+setNo+'   ·   '+(settings.long?sets.join(' – '):'5 điểm'),640,75,14,white);
    if (settings.long && min(...score)>=13 && !wonSet)
      txt(score[0]===score[1]?'HÒA ĐIỂM':'LỢI ĐIỂM',640,112,18,gold,'center',900,ink,5);
  };

  // Camera xoay quanh sân, dịch ngang/dọc và thu phóng cục bộ.
  const orbit = {yaw:0, tilt:0, x:0, z:0};
  let drag = null;
  const activeMatch = () => scene === 'match' && (!online.panel || online.panel.hidden);
  function reset() {
    orbit.yaw = orbit.tilt = orbit.x = orbit.z = 0;
    drag = null;
    zoom = 1;
    rawAim = null;
  }
  const match0 = newMatch;
  newMatch = function (...args) { reset(); return match0(...args); };
  const apply0 = netApply;
  netApply = function (m) {
    const first = !online.started || scene === 'home' || scene === 'setup';
    const result = apply0(m);
    if (first && online.started) reset();
    return result;
  };
  window.addEventListener('keydown', e => {
    if (activeMatch() && !e.repeat && !e.ctrlKey && !e.metaKey &&
        (e.code === 'KeyV' || e.code === 'KeyC')) reset();
  });
  canvas.addEventListener('wheel', e => {
    if (!activeMatch()) return;
    e.preventDefault();
    e.stopImmediatePropagation();
    const units = e.deltaMode === 1 ? 18 : e.deltaMode === 2 ? 450 : 1;
    zoom = cut(zoom*exp(-e.deltaY*units*.0012),.55,2.3);
    rawAim = null;
  },{capture:true,passive:false});

  const down0 = canvas.onpointerdown, move0 = canvas.onpointermove;
  canvas.onpointerdown = function (e) {
    if (e.button !== 1 || !activeMatch()) return down0.call(this,e);
    e.preventDefault(); canvas.focus(); canvas.setPointerCapture(e.pointerId);
    coords(e); rawAim = null;
    drag = {id:e.pointerId,x:mx,y:my,pan:e.altKey};
  };
  canvas.onpointermove = function (e) {
    if (!drag || drag.id !== e.pointerId) return move0.call(this,e);
    if (!activeMatch() || !(e.buttons & 4)) { drag = null; return; }
    coords(e);
    const dx = mx-drag.x, dy = my-drag.y;
    drag.x = mx; drag.y = my;
    if (drag.pan) {
      const a = orbit.yaw, x = dx*.021/zoom, z = dy*.033/zoom;
      orbit.x = cut(orbit.x-x*cos(a)-z*sin(a),-W,W);
      orbit.z = cut(orbit.z+x*sin(a)-z*cos(a),-L,L);
    } else {
      orbit.yaw -= dx*.006;
      orbit.tilt = cut(orbit.tilt+dy*.004,-.85,1.05);
    }
  };
  for (const event of ['pointerup','pointercancel','lostpointercapture'])
    canvas.addEventListener(event, e => {
      if (drag?.id === e.pointerId) drag = null;
    });
  window.addEventListener('blur', () => {drag=null;});

  const camera0 = camera, V0 = V, decor0 = decor;
  let sn = 0, cs = 1, baseZ = 0;
  camera = function (delta) {
    const cursor = rawAim;
    rawAim = null;
    try { camera0(delta); } finally { rawAim = cursor; }
    const base = cam.a;
    const focusY = cam.y - cam.z*Math.tan(base);
    const distance = cam.z / cam.ca;
    cam.a = cut(base+orbit.tilt,.23,1.29);
    orbit.tilt = cam.a-base;
    cam.ca = cos(cam.a); cam.sa = sin(cam.a);
    sn = sin(orbit.yaw); cs = cos(orbit.yaw);
    baseZ = distance*cam.ca;
    cam.x = orbit.x+sn*baseZ;
    cam.z = orbit.z+cs*baseZ;
    cam.y = max(3.4,focusY+distance*cam.sa);
    if (cursor && !fixedAim && !autoTarget) {
      const h = (cursor.y-360)/cam.f;
      const d = cam.y/max(.001,cam.sa+h*cam.ca);
      const X = (cursor.x-640)*d/cam.f, Z = -d*(cam.ca-h*cam.sa);
      aim = pos(me.s*cut(cam.x+cs*X+sn*Z,-W-2,W+2),
                me.s*cut(cam.z-sn*X+cs*Z,-L-2,L+2));
    }
  };
  V = function (x,y,z) {
    const X = x-cam.x, Z = z-cam.z;
    const d = -sn*X-cs*Z, h = cam.y-y;
    const k = cam.f/max(.4,d*cam.ca+h*cam.sa);
    return [640+(cs*X-sn*Z)*k,360+(h*cam.ca-d*cam.sa)*k,k];
  };
  // Phông sân của V4 có các lớp 2D luôn hướng về camera.
  decor = function () {
    const actual = cam, project = V;
    cam = {...actual,x:orbit.x*cs-orbit.z*sn,z:baseZ};
    V = V0;
    try { decor0(); } finally { cam = actual; V = project; }
  };
  const avatar0 = avatar;
  avatar = function (p,u,v,s,yaw,el,...rest) {
    if (p.s && cam && (scene==='match' || scene==='end' || scene==='pause')) {
      const x = cam.x-me.s*p.x,z = cam.z-me.s*p.z;
      el = atan2(cam.y-p.y-1,hypot(x,z));
    }
    return avatar0(p,u,v,s,yaw,el,...rest);
  };

  // Chuyển WASD sang trục sân trước khi gửi tín hiệu qua mạng.
  function rotateInput(fn) {
    if (!orbit.yaw) return fn();
    const old = keys, ox = dirX, oz = dirZ;
    let x = ox + Number(!!(old.KeyD||old.ArrowRight))-Number(!!(old.KeyA||old.ArrowLeft));
    let z = oz + Number(!!(old.KeyS||old.ArrowDown))-Number(!!(old.KeyW||old.ArrowUp));
    const scale = max(1,hypot(x,z));
    const exact = v => abs(v)<1e-7 ? 0 : v/scale;
    dirX = exact(x*cs+z*sn);
    dirZ = exact(z*cs-x*sn);
    const mapped = {...old};
    for (const key of ['KeyW','KeyA','KeyS','KeyD','ArrowUp','ArrowDown','ArrowLeft','ArrowRight'])
      mapped[key] = false;
    keys = mapped;
    try { return fn(); } finally {
      if (keys === mapped) { keys = old; dirX = ox; dirZ = oz; }
    }
  }
  const controls0 = controls, send0 = netFrame;
  controls = function () {
    if (online.mode === 'host' && me.ai !== online.slot) return controls0();
    return rotateInput(controls0);
  };
  netFrame = function (now) {
    if (online.mode === 'guest' && online.started && scene === 'match')
      return rotateInput(() => send0(now));
    return send0(now);
  };

  // Giữ luật phát một chạm. Nhịp tung cao được căn theo clip.
  const velocity0 = tossVelocity;
  const manual = p => p === server && (human(p) || online.mode === 'guest' && p === me);
  tossVelocity = function (p,f) {
    if (!manual(p)) return velocity0(p,f);
    f = cut(f);
    return {vx:p.s*(.10+.09*f),vy:8.15+7.75*f,vz:-p.s*(.05+.018*f)};
  };
  const toss0 = toss;
  toss = function (force = tossForce) {
    if (phase === 'serve' && manual(server)) b.manualToss = true;
    return toss0(force);
  };
  const rate = p => p.manualToss && p.kind === 'toss' ? .86 : 1;
  const {step,when:when0,forecast,speed} = BallPhysics;
  BallPhysics.step = (p,h,world) => step(p,h*rate(p),world);
  BallPhysics.when = (p,y) => {
    const t = when0(p,y);
    return t < 0 ? t : t/rate(p);
  };
  BallPhysics.forecast = (p,t) => forecast(p,t*rate(p));
  BallPhysics.speed = p => speed(p)*rate(p);

  // Chỉ tính cú đánh khi bóng rơi tới tầm tay.
  const touch0 = touch;
  touch = function (p,k,t,power,bend,advance) {
    if (phase === 'toss' && p === server && b.manualToss) {
      if (b.vy >= 0 || (k !== 'bump' && k !== 'spike')) return false;
      const ideal = k === 'spike' ? 2.10 : 1.83;
      const timing = cut(1-abs(b.y-p.y-ideal)/1.4);
      power = cut((power || 0)*.75 + .25*timing);
    }
    return touch0(p,k,t,power,bend,advance);
  };
  const pinkToss = '#ff55c6';
  const record0 = BallEffects.record, effects0 = BallEffects.draw;
  BallEffects.record = function (p,path,t) {
    record0(p,path,t);
    if (p.kind==='toss' && path.length) path[path.length-1].color=pinkToss;
  };

  function cross(x,y,r,col) {
    for (const [color,width] of [[ink,5],[col,2.8]]) {
      line(x-r,y,x+r,y,color,width);
      line(x,y-r,x,y+r,color,width);
    }
  }
  // Tâm ngắm đi cùng bóng đã nội suy trên cả máy khách.
  BallEffects.draw = function (p,path,t,project,eye,options={}) {
    effects0(p,path,t,project,eye,options);
    if (options.hidden || (phase!=='toss' && phase!=='live')) return;
    const [x,y,k] = project(p.x,p.y,p.z);
    const r = k*R, high = phase==='toss', outer = max(13,r*(high?1.9:1.57));
    c.save();
    c.lineCap = 'round';
    if (high) oval(x,y,r*1.17,r*1.17,null,pinkToss,max(2,.16*r));
    const highlight = high && server===me && b.vy<0 && reachable(me,me.y?'spike':'bump');
    const color = highlight ? '#8dff72' : white;
    for (const [tint,w] of [['#0a1b4580',3.3],[color,1.75]]) {
      oval(x,y,outer,outer,null,tint,w);
      for (const [dx,dy] of [[1,0],[0,1],[-1,0],[0,-1]]) {
        const start = max(r*1.09,outer*.74);
        line(x+dx*start,y+dy*start,x+dx*(outer+2),y+dy*(outer+2),tint,w);
      }
    }
    c.restore();
  };

  function chargeColor(f) {
    return f < .52 ? '#ffe647' : f < .83 ? '#ff912e' : '#ff3847';
  }
  function preview() {
    const f = cut(me.preparing || 0), col = chargeColor(f);
    const v = tossVelocity(me,f);
    const q = BallPhysics.create(b.x,b.y,b.z);
    BallPhysics.launch(q,'toss',v.vx,v.vy,v.vz,f);
    let [X,Y] = P(q.x,q.y,q.z);
    let top = [X,Y], up = true;
    c.save();
    for(let i=0;i<280;i++) {
      BallPhysics.advance(q,dt,false);
      if(q.y<=R) break;
      const [x,y,k] = P(q.x,q.y,q.z);
      if(up && q.vy <= 0) {
        top = [x,y]; up = false;
      }
      if (hypot(x-X,y-Y)<cut(k*.19,10,18)) continue;
      const r = cut(k*.052,2.6,5);
      c.globalAlpha = up ? .98 : .52;
      oval(x,y,r,r,col,ink,1.25);
      X=x; Y=y;
    }
    c.globalAlpha=1;
    oval(top[0],top[1],5.8,5.8,white,ink,1.6);
    oval(top[0],top[1],3.3,3.3,col);
    c.restore();
  }
  // Vòng lực bên cạnh người phát.
  function powerRing() {
    const [x,y,k] = P(me.x,me.y+.80,me.z);
    const f = cut(phase==='serve'?me.preparing:max(me.wind,me.load));
    if (f<.001) return;
    const u = x+cut(k*.84,36,88), r = cut(k*.235,14,24);
    c.save();
    c.lineCap = 'round';
    oval(u,y,r,r,null,'#0c2037d9',8);
    if(f>0) {
      c.beginPath();
      c.arc(u,y,r,-PI/2,-PI/2+TAU*f);
      fill(null,chargeColor(f),5);
    }
    c.restore();
  }
  // Trong pha phát chỉ hiện dấu cộng, bỏ vòng hồng cũ dưới dấu cộng.
  const ring0 = ring, stroke0 = stroke3;
  const serving = () => me===server && (phase==='serve'||phase==='toss');
  ring = function (x,z,r,...rest) {
    if ((r===.42 || r===.16) && serving() && x===aim.x && z===aim.z) return;
    return ring0(x,z,r,...rest);
  };
  stroke3 = function (x,y,z,X,Y,Z,color,width) {
    if (color===pink && width===.065 && serving()) return;
    return stroke0(x,y,z,X,Y,Z,color,width);
  };
  const draw0 = drawBall;
  drawBall = function () {
    const serve = serving();
    if (serve && phase==='serve') {
      preview();
      BallEffects.draw(b,[],elapsed,P,BallModel.eyeAt(b));
    } else draw0();
    if (serve) {
      const [x,y] = P(aim.x,.02,aim.z);
      cross(x,y,10,aim.z*me.s<0 && abs(aim.x)<=W && abs(aim.z)<=L?'#91ff77':'#ff666c');
      powerRing();
    }
  };
  // Xếp nhân vật theo chiều sâu khi camera quay sang nửa sân kia.
  frameScene = function (delta) {
    camera(delta);
    court();
    const far=[],near=[];
    for (const p of players)
      (p.z*me.s*cam.z < 0 ? far : near).push(p);
    const depth = (a,b) => me.s*((a.x-b.x)*sn + (a.z-b.z)*cs);
    far.sort(depth).forEach(displayPlayer);
    net();
    near.sort(depth).forEach(displayPlayer);
    drawBall();
    const [bx,by] = P(b.x,b.y,b.z);
    for (const p of players) {
      if (p===me || (p.s!==me.s && !p.online) || phase==='point') continue;
      const [x,y] = P(p.x,p.y+(p.exhausted?.95:2.43),p.z);
      if (y<86 || dist(p,me)<1.25 || hypot(x-bx,y-by)<64) continue;
      if(flash>0 && fx.length) {
        const [u,v] = P(fx[0].x,fx[0].y,fx[0].z);
        if(abs(u-x)<115 && y<v+26 && y>v-116) continue;
      }
      txt(p.exhausted?'Hết lực':p.name+(p.online?'':' · CPU'),
        x,y,14,p.exhausted?'#ffbe73':white,'center',800,ink,3.4);
    }
  };
  const txt0 = txt, banner0 = banner;
  txt = function (s,x,y,...args) {
    if (x===1264 && y===706 && typeof s==='string' && s.startsWith('V4.')) s=note;
    if (online.mode && (s==='CHỦ NHÀ +1'||s==='ĐỘI KHÁCH +1'))
      return fit(names()[idx(winner)]+' +1',640,y,820,54,winner===1?green:pink,ink);
    if (scene==='help') {
      if(s==='Chạy nước rút') s='Chạy chậm / nhấn đúp để bứt tốc';
      if(s==='Đổi góc nhìn / thu phóng') s='Góc nhìn / thu phóng · V đặt lại';
      if(s==='C  /  lăn chuột') s='C / Lăn chuột';
      if(s==='R / nhấn đúp') s='Shift / 2 lần';
      if(y===532 && x===199) s='Kéo chuột giữa để xoay, thêm Alt để dịch camera. V đặt lại. Phát đứng bằng cách giữ trái lần nữa.';
    }
    if (scene==='match' && x===1184 && s==='Chạy') s='Chạy chậm';
    return txt0(s,x,y,...args);
  };
  banner = function (label,y,...rest) {
    if (y===655 && me===server && !me.exhausted && !touchUI) {
      if (phase==='serve') {
        label = (me.preparing>0?'Thả chuột trái để tung':'Giữ chuột trái để chọn độ cao')+
          '   ·   '+Math.ceil(15-clock)+'s';
        return banner0(label,y,'#112647ed',white,464);
      }
      if (phase==='toss') {
        const t = when(3.9);
        if (me.y>0 || me.vy>0) label = 'Giữ chuột trái để đập khi bóng vào tầm';
        else if (t>.65) label = me.wind?'Giữ lấy đà…':'Giữ Space để lấy đà';
        else if (t>.21) label = 'Thả Space rồi giữ chuột trái để đập!';
        else label = 'Giữ chuột trái để phát đứng';
        return banner0(label,y,'#112647ed',white,478);
      }
    }
    return banner0(label,y,...rest);
  };
})();


// VOLLEY CLUB V4.14 — Dán một lần vào cuối game.js V4.13
;(() => {
  if (BallPhysics.v414) return;
  BallPhysics.v414 = true;

  // Vị trí trong trận giữ nguyên. Chỉ dùng bản sao để vẽ khung hình.
  const tick0=tick, apply0=netApply, setup0=setup, scene0=frameScene;
  const previous=[], poses=[];
  let arrival=0, span=50;
  const fields=['x','y','z','vx','vz','step','wind','load','preparing'];
  const deltaAngle=(a,b)=>atan2(sin(b-a),cos(b-a));
  const ease=(h,k)=>1-exp(-k*h);
  const smooth=x=>{x=cut(x);return x*x*(3-2*x)};

  function reset() {
    previous.length=poses.length=0;
    portraits.clear();
    arrival=0; span=50;
  }
  setup=function(...args) {
    reset();
    return setup0(...args);
  };
  tick=function() {
    if (!auto && players && phase!=='end' && phase!=='menu') {
      for (const p of players) {
        const q=previous[p.ai] ||= {};
        for (const k of fields) q[k]=p[k];
        q.yaw=p.yaw;
      }
    }
    return tick0();
  };

  // Nhận ảnh chụp trạng thái từ chủ phòng và bỏ qua gói cũ.
  netApply=function(m) {
    const before=online.received, was=phase, t=performance.now(), old=players;
    const first=!online.started || scene==='home' || scene==='setup' ||
      !me || me.ai!==online.slot || m.elapsed<elapsed-.5;
    const result=apply0(m);
    if (before===online.received) return result;
    if (first || (phase==='serve' && was!=='serve') || t-arrival>220) {
      reset();
    } else {
      const f=cut((t-arrival)/span);
      for (const p of old) previous[p.ai]=sample(p,f);
      span=cut(.75*span+.25*(t-arrival),35,85);
    }
    arrival=t;
    return result;
  };

  function sample(p,f) {
    const id=p.ai, q={...p}, a=previous[id];
    const warp=a && (dist(p,a)>1.85 || abs(p.y-a.y)>1.7 || p.step<a.step-.01);
    if (a && !warp) {
      for (const k of fields) q[k]=a[k]+(p[k]-a[k])*f;
      q.yaw=a.yaw+deltaAngle(a.yaw,p.yaw)*f;
    }
    if (warp) poses[id]=null;
    return q;
  }
  function show(p,f,h) {
    const id=p.ai, q=sample(p,f), v=hypot(q.vx,q.vz);
    const state=poses[id] ||= {
      shown:q, phase:p.ai*1.71, yaw:q.yaw, speed:v,
      forward:1, lateral:0, foot:0, sink:0, lift:0
    };
    const last=state.shown;
    const contact=p.down>0 || p.exhausted || (p.pose>0 && p.impact && p.duration-p.pose<.17);
    state.yaw+=deltaAngle(state.yaw,q.yaw)*(contact?1:ease(h,25));
    state.speed+=(v-state.speed)*ease(h,v>state.speed?23:16);
    if (v<.02 && state.speed<.035) state.speed=0;
    if (v>.1) {
      const side=(q.vx*cos(state.yaw)-q.vz*sin(state.yaw))/v;
      const front=(q.vx*sin(state.yaw)+q.vz*cos(state.yaw))/v;
      state.forward+=(front-state.forward)*ease(h,21);
      state.lateral+=(side-state.lateral)*ease(h,21);
    }
    // Nhịp bước theo quãng đường, có giới hạn khi chạy nước rút.
    const distance=dist(q,last);
    if (!p.exhausted && p.down<=0 && q.y<.15 && last.y<.15)
      state.phase=(state.phase+min(distance*2.18,h*15.4))%TAU;
    state.shown=q;
    const out={...q,yaw:state.yaw,step:state.phase};
    const speed=cut(state.speed/6);
    state.foot=speed*(1-smooth(q.y/.52));
    state.lift=smooth(q.y/.55);
    const land=cut(1-p.land/.205);
    state.sink=.086*sin(PI*land)**2 + .033*state.foot*cos(state.phase)**2;
    return out;
  }

  frameScene=function(delta) {
    if (!players || !me || auto || scene!=='match') return scene0(delta);
    const h=cut(delta,0,.1);
    const f=online.mode==='guest'?cut((performance.now()-arrival)/span):cut(carry/dt);
    const original=players, local=me, srv=server, oldPlan=plan;
    const views=players.map(p=>show(p,f,h));
    const find=p=>p && views.find(q=>q.ai===p.ai);
    try {
      players=views; me=find(local); server=find(srv);
      if (plan) plan={...plan,r:find(plan.r),wall:find(plan.wall),partner:find(plan.partner)};
      return scene0(delta);
    } finally {
      players=original; me=local; server=srv; plan=oldPlan;
    }
  };

  // Khớp chân, vung tay và hạ trọng tâm khi chạm đất.
  const avatar0=avatar, start0=toon.start, rod0=toon.rod, blob0=toon.blob;
  let gait=null;
  function start(s,yaw,el,tilt,lift,bend,squash,neck,chin,look) {
    const d=gait, p=d.p;
    const oldStep=.035*abs(sin(p.step))*cut(hypot(p.vx,p.vz)/6);
    const oldLand=.095*cut(p.land/.2);
    const extra=d.s.sink-(p.y>0?0:oldStep+oldLand);
    const lean=.125*d.s.foot*d.s.forward-.12*cut(hypot(p.vx,p.vz)/6);
    return start0(s,yaw,el,tilt,lift,bend+lean,squash+extra,
      neck-extra,chin+lean*.89,look);
  }
  function leg(side) {
    const {p,s}=gait;
    const stride=side*sin(s.phase)*s.foot;
    const up=max(0,side*cos(s.phase))**1.65*s.foot;
    const flex=s.lift*(side===1?.92:.48);
    const charge=max(p.wind,p.load,p.preparing);
    const sink=s.sink+(p.y>0?0:.19*charge);
    const x=stride*s.lateral, z=stride*s.forward;
    return {
      hip:[side*.113,.521-sink,0],
      knee:[side*(.143+.046*charge)+.052*x,
        .328-.52*sink+.071*flex+.068*up,
        .125*z+.112*charge+.074*flex+.026+.053*up],
      foot:[side*(.133+.07*flex+.062*charge)+.105*x,
        .067+.146*up+.19*flex,.342*z-.35*flex-.035*charge]
    };
  }
  function rod(A,B,r,t,color,id,mode=0,axial=false) {
    if (!mode && (id===2 || id===4)) {
      const l=gait.legs[id];
      if (r===.066) {A=l.hip;B=l.knee}
      else if (r===.052) {A=l.knee;B=l.foot}
    }
    return rod0(A,B,r,t,color,id,mode,axial);
  }
  function blob(x,y,z,w,h,d,color,id,mode=0) {
    const {p,s,legs}=gait;
    if (!mode && (id===2 || id===4)) [x,y,z]=legs[id].knee;
    if (!mode && id===5) {
      [x,y,z]=legs[x<0?2:4].foot;
      z+=.038;
    }
    if ((id===10 || id===11) && p.pose<=0 && p.load<=.01 &&
        !p.preparing && !p.wind && !p.y && !(phase==='serve' && p===server)) {
      const side=id===10?1:-1, swing=side*sin(s.phase-.19)*s.foot;
      x=side*(.405+.026*s.foot)-.05*swing*s.lateral;
      y=.77+.105*s.foot+.072*swing*swing+.032*side*cos(s.phase)*s.foot;
      z=.052-.31*swing*s.forward;
    }
    return blob0(x,y,z,w,h,d,color,id,mode);
  }
  avatar=function(p,...args) {
    const s=p.s && poses[p.ai];
    if (!s || scene!=='match' || auto || p.down>0 || p.exhausted ||
        (s.speed<.035 && !p.land && !p.y && !s.foot))
      return avatar0(p,...args);
    const frame=portraits.get(p.ai);
    if (frame) {
      const interval=p===me?0:args[2]>58?.022:.032;
      if (time-frame.at>=interval-1e-5) {
        frame.at=-Infinity;
        frame.cacheKey=null;
      }
    }
    gait={s,p,legs:{}};
    gait.legs[2]=leg(-1); gait.legs[4]=leg(1);
    toon.start=start; toon.rod=rod; toon.blob=blob;
    try {return avatar0(p,...args)}
    finally {
      toon.start=start0; toon.rod=rod0; toon.blob=blob0; gait=null;
    }
  };
})();


// Volley Club V4.15 | Tùy chọn Multiplayer. Dán vào cuối game.js V4.14.
;(() => {
  if (BallPhysics.v415) return;
  BallPhysics.v415 = true;

  const offline = finish;
  finish = function (s, msg) {
    if (!online.mode) return offline(s, msg);
    if (online.mode !== 'host' || phase === 'point' || phase === 'end') return;

    const i = idx(s);
    winner = s;
    reason = msg;
    phase = 'point';
    clock = 0;
    score[i]++;

    if (last && last.s === s) {
      last.stats[0]++;
      if (action === 'serve') last.stats[6]++;
      if (action === 'spike' && last.assist) last.assist.stats[5]++;
    }
    if (serveSide !== s) {
      turns[i] = (turns[i] + 1) % n;
      serveSide = s;
    }

    wonSet = score[i] >= (bo3 ? 15 : 5);
    if (wonSet) {
      sets[i]++;
      history.push([...score]);
      wonGame = sets[i] >= (bo3 ? 2 : 1);
    }
    sound(s === me.s ? 'win' : 'lose');
    clearInput();
  };

  // Lựa chọn của phòng độc lập với cấu hình offline.
  const levels = ['Dễ','Vừa','Khó'];
  const formats = ['Nhanh · 5 điểm','BO3 · 15 điểm/set'];
  let bo3 = true, form = null, saved = null;
  const current = () => ({n:settings.n,level:settings.level,arena:settings.arena});
  const keep = () => { if (!saved) saved = {...current(),long:settings.long}; };

  Object.defineProperty(settings,'vcBO3',{
    configurable:true, enumerable:false,
    get:()=>bo3,
    set:value=>{
      if (online.mode==='guest' && typeof value==='boolean') bo3=value;
    }
  });
  const config = netConfig, connect = netConnect, leave = netLeave, save0 = save;
  netConfig = function () {
    const data=config();
    delete data.long;
    data.vcBO3=bo3;
    return data;
  };
  netConnect = function (...args) {
    keep();
    return connect(...args);
  };
  save = function () {
    if (!saved) return save0();
    const old=settings;
    try {
      settings={...old,...saved};
      return save0();
    } finally { settings=old; }
  };
  netLeave = function (...args) {
    if (saved) Object.assign(settings,saved);
    saved=null; form=null; bo3=true;
    return leave(...args);
  };

  // Người chơi đổi quy mô vẫn ở cùng một đội.
  function occupants() {
    return [online,...Array.from(online.peers.values())];
  }
  function minSize() {
    if (online.mode!=='host') return 1;
    const all=occupants(), home=all.filter(p=>p.slot<4).length;
    return max(1,home,all.length-home);
  }
  function pack(size) {
    const all=occupants();
    for (const base of [0,4]) {
      const team=all.filter(p=>p.slot>=base && p.slot<base+4);
      for (const p of team) {
        if (p.slot<base+size) continue;
        for (let i=base;i<base+size;i++) {
          if (!team.some(q=>q.slot===i)) {p.slot=i;break;}
        }
      }
    }
  }
  function editRoom(name) {
    if (online.loading || online.started || online.mode==='guest') return;
    const editing=online.mode==='host';
    form={...current(),editing,bo3:editing?bo3:true};
    if (!editing) online.savedName=netName(name);
    netHide();buttons=[];scene='setup';canvas.focus();
  }
  function back() {
    form=null; buttons=[];scene='home';netOpen();
  }
  function confirmRoom() {
    if (!form || form.n<minSize() || online.loading || online.started) return;
    const f=form;
    if (f.editing ? online.mode!=='host' : !!online.mode) return;
    keep();
    Object.assign(settings,{n:f.n,level:f.level,arena:f.arena});
    bo3=f.bo3;
    form=null;buttons=[];scene='home';
    if (f.editing) {
      pack(f.n);
      online.status='Đã cập nhật tùy chọn trận đấu.';
      online.panel.hidden=false; netLobby();
    } else {
      online.panel.hidden=false;
      netConnect(true,'',online.savedName);
    }
  }

  const setup0=setupScreen;
  setupScreen=function () {
    if (!form && online.mode && !online.loading) {
      if (online.mode==='host' && !online.started) editRoom();
      else { scene='home'; netOpen(); return; }
    }
    if (!form) return setup0();
    const f=form, least=minSize();
    f.n=max(least,f.n);
    backdrop();panel(177,35,926,636);
    txt('Tùy chọn trận đấu',232,92,39,ink,'left');
    txt('Multiplayer',1043,94,20,blue,'right');
    function row(y,label,items,key,cols=items.length) {
      txt(label,232,y+23,22,ink,'left');
      items.forEach((v,i)=>{
        const w=611/cols, x=443+(i%cols)*w, Y=y+floor(i/cols)*62;
        const value=key==='n'?i+1:key==='bo3'?!!i:i;
        if (key==='n' && value<least) {
          rect(x,Y,w-10,51,'#e7ebf2',14,'#d2dbec',2);
          txt(v,x+(w-10)/2,Y+24,21,'#758298');
        } else choose(x,Y,w-10,51,v,f[key]===value,()=>{f[key]=value});
      });
    }
    row(159,'Đội hình',['1v1','2v2','3v3','4v4'],'n');
    if (least>1) txt('Cần ít nhất '+least+' chỗ mỗi đội',443,222,14,'#536b85','left',700);
    row(236,'Độ khó NPC',levels,'level');
    row(313,'Sân đấu',arenas,'arena',4);
    row(450,'Thể thức',formats,'bo3');
    txt(f.bo3?'Thắng 2 set để thắng trận. Chạm 15 điểm là thắng set.':
      'Đội chạm 5 điểm trước thắng trận.',443,529,17,'#49607a','left',700);
    btn(231,572,224,60,'Quay lại',back);
    btn(657,572,384,60,f.editing?'Lưu tùy chọn':'Tạo phòng '+f.n+'v'+f.n,
      confirmRoom,blue,white,27,'play');
    txt('V4.15 · Multiplayer · Nhanh / BO3',1262,706,11,white,'right',700,ink,2.5);
  };
  window.addEventListener('keydown',e=>{
    if (!form || scene!=='setup' || !['Escape','Enter'].includes(e.code)) return;
    e.stopImmediatePropagation(); e.preventDefault();
    if (!e.repeat) (e.code==='Escape'?back:confirmRoom)();
  },true);

  const lobby = netRender;
  netRender = function () {
    lobby();
    const panel=online.panel;
    if (!panel || panel.hidden || online.loading) return;
    const box=panel.querySelector?.('.box');
    if (!box) return;
    const find=label=>Array.from(box.querySelectorAll('button')).find(b=>b.textContent===label);
    if (!online.mode) {
      const create=find('Tạo phòng'), select=box.querySelector('select');
      if (!create || !select) return;
      select.previousElementSibling?.remove();
      select.nextElementSibling?.remove();
      select.remove();
      const name=box.querySelector('input');
      create.onclick=()=>editRoom(name.value);
      return;
    }
    const title=box.querySelector('h2');
    if (!title) return;
    const info=document.createElement('p');
    info.textContent=settings.n+'v'+settings.n+' · NPC '+levels[settings.level]+
      ' · '+arenas[settings.arena]+' · '+formats[Number(bo3)];
    Object.assign(info.style,{color:'#254579',fontSize:'14px',lineHeight:'1.5'});
    title.after(info);
    if (online.mode==='host' && !online.started) {
      const options=document.createElement('button');
      options.textContent='Tùy chọn trận đấu';
      options.onclick=()=>editRoom();
      info.after(options);
    }
  };

  const board = scoreLine;
  scoreLine = function () {
    if (!online.mode) return board();
    const text = txt;
    txt = function (label, x, y, ...args) {
      if (x === 640 && y === 75) {
        if (!bo3) return text('Nhanh · 5 điểm',640,75,14,white);
        const set = history.length + (wonSet ? 0 : 1);
        rect(504,64,272,24,'#111522',12);
        return text('BO3   ·   Set ' + set + '   ·   ' +
          sets.join(' – ') + '   ·   15 điểm',640,75,14,white);
      }
      if (label === 'HÒA ĐIỂM' || label === 'LỢI ĐIỂM') return;
      return text(label,x,y,...args);
    };
    try { board(); } finally { txt = text; }
  };
})();


// Volley Club V4.16 • Dán một lần vào cuối game.js sau V4.15
;(() => {
  if (BallPhysics.v416) return;
  BallPhysics.v416 = true;
  const note='V4.16 · Tâm bóng rơi · Đội trưởng';

  // Giữ vệt bay và hiệu ứng va chạm. Vẽ bóng và tâm một lần.
  const beforeDraw=BallEffects.draw;
  BallEffects.draw=function(p,path,t,project,eye,options={}) {
    if (scene==='ballLab') return beforeDraw(p,path,t,project,eye,options);
    beforeDraw(p,path,t,project,eye,{...options,hidden:true});
    if (options.hidden) return;
    const [x,y,k]=project(p.x,p.y,p.z), r=k*R;
    if (!(r>0)) return;
    const falling=(phase==='toss'||phase==='live') && !p.resting && p.vy<0;
    c.save();
    try {
      const hit=p.events.findLast(e=>e.kind==='hit' && t>=e.at && t-e.at<.2);
      if (hit) {
        const glow=c.createRadialGradient(x,y,r*.85,x,y,r*2.15);
        glow.addColorStop(0,'#ffffd7cf');glow.addColorStop(1,'#fffeca00');
        c.save();c.globalAlpha=hit.intensity*cut(1-(t-hit.at)/.2);
        oval(x,y,r*2.15,r*2.15,glow);c.restore();
      }
      if (falling) {
        const a=max(20,r*1.97);
        const rim=cut(a*.072,1.9,4.6);
        c.lineCap='butt';
        // Vành hồng và bốn mảng xanh ôm bên ngoài bóng.
        const inner=r+max(3,r*.225), band=max(2.5,r*.32);
        oval(x,y,inner,inner,null,ink,band+2.7);
        oval(x,y,inner,inner,null,'#ff2da0',band);
        for(let j=0;j<4;j++){
          const ang=j*PI/2;
          for(const [color,w] of [[ink,band+2.4],['#57e9ff',band]]) {
            c.beginPath();c.arc(x,y,inner,ang+.27,ang+PI/2-.27);
            fill(null,color,w);
          }
        }
        // Vòng trắng có vạch dài và hai nấc ngắn ở mỗi bên.
        c.lineCap='round';
        c.translate(x,y);
        for (const [color,w] of [['#08122ec7',rim+2.2],[white,rim]]) {
          oval(0,0,a,a,null,color,w);
          for(const s of [-1,1]){
            line(0,s*a,0,s*a*.69,color,w);
            line(s*a,0,s*a*.65,0,color,w);
            for (const d of [.74,.88])
              line(s*a*d,-a*.075,s*a*d,a*.075,color,max(1.25,w*.7));
          }
        }
        c.translate(-x,-y);
      }
      BallModel.draw(x,y,r,p.q,eye);
    } finally {c.restore();}
  };

  // Mỗi đội có một hàng đợi riêng theo thứ tự người thật vào đội.
  const initial=['Chủ nhà','Khách'];
  const side=slot=>slot<4?0:1;
  const clean=value=>typeof value!=='string'?'':Array.from(
    value.slice(0,128).normalize('NFC')
      .replace(/[\u0000-\u001f\u007f\u200b-\u200f\u202a-\u202e\u2066-\u2069]/g,'')
      .trim().replace(/\s+/g,' ')
  ).slice(0,16).join('').trim();
  let queues=[[],[]], names=initial.slice(), draftName=null;
  const bound=new WeakSet();
  function reset() {
    queues=[[],[]]; names=initial.slice(); draftName=null;
  }
  const connect0=netConnect, leave0=netLeave;
  netConnect=function(...args) {
    if (!online.mode && !online.loading) reset();
    return connect0(...args);
  };
  netLeave=function(...args) {
    reset();
    return leave0(...args);
  };
  // Dữ liệu tên đội đi cùng thiết lập phòng và trạng thái trận đấu.
  const originalTeams=Object.getOwnPropertyDescriptor(settings,'vcTeams');
  Object.defineProperty(settings,'vcTeams',{
    configurable:true, enumerable:false,
    get:()=>names.slice(),
    set:values=>{
      if(online.mode!=='guest' || !Array.isArray(values))return;
      names=initial.map((d,i)=>clean(values[i])||d);
      originalTeams?.set?.call(settings,names);
    }
  });
  const config0=netConfig;
  netConfig=()=>({...config0(),vcTeams:names.slice()});

  function rename(player,team,value) {
    if (online.mode!=='host' || online.started) return;
    if (player!==online && (!player.conn.open || online.peers.get(player.conn.peer)!==player)) return;
    // Quyền được xét theo kết nối và đội thực tế, không dựa vào tên người chơi.
    if (team!==side(player.slot) || queues[team][0]!==player) return;
    const title=clean(value);
    if (!title || title===names[team]) return;
    names[team]=title;
    netLobby();
  }
  netLobby=function () {
    if (online.mode!=='host') return;
    const all=[online,...online.peers.values()];
    for (const i of [0,1]) {
      const members=all.filter(r=>side(r.slot)===i);
      queues[i]=queues[i].filter(r=>members.includes(r));
      for (const r of members) if(!queues[i].includes(r)) queues[i].push(r);
    }
    const list=all.map(r=>({
      slot:r.slot, host:r===online,
      name:r===online ? online.savedName||'Chủ phòng' : r.name,
      leader:queues[side(r.slot)][0]===r
    }));
    online.roster=list;
    for (const r of online.peers.values()) {
      if (!bound.has(r.conn) && typeof r.conn.on==='function') {
        bound.add(r.conn);
        r.conn.on('data',m=>{
          if (m?.t==='vcRename') rename(r,m.team,m.value);
        });
      }
      netSafeSend(r.conn,{t:'lobby',config:netConfig(),roster:list,
        started:online.started,slot:r.slot});
    }
    netRender();
  };

  const render0=netRender;
  netRender=function () {
    const old=document.activeElement;
    const focused=old?.className==='vc-captain-input';
    const cursor=focused?[old.selectionStart,old.selectionEnd]:null;
    render0();
    const panel=online.panel;
    if (!panel || panel.hidden || !online.mode || online.loading) return;
    const box=panel.querySelector('.box');
    if (!box) return;
    const heads=box.querySelectorAll('.row strong');
    if (heads.length!==2) return;
    for(const button of box.querySelectorAll('button'))
      if (button.textContent==='Lưu tên hai đội') button.remove();

    const roster=online.roster||[];
    const myTeam=side(online.slot);
    const canEdit=!online.started && roster.some(r=>r.slot===online.slot && r.leader);
    if (!canEdit || draftName?.team!==myTeam) draftName=null;
    heads.forEach((title,i)=>{
      const card=title.parentElement;
      for (const field of card.querySelectorAll('input')) field.remove();
      const rosterSide=roster.filter(r=>side(r.slot)===i);
      title.textContent=names[i]+' · '+rosterSide.length+'/'+settings.n;
      title.style.overflowWrap='anywhere';
      const rows=card.querySelectorAll('p');
      for (const r of rosterSide) {
        const row=rows[r.slot%4];
        if (!row) continue;
        row.style.overflowWrap='anywhere';
        row.textContent=(r.slot===online.slot?'● ':'')+r.name;
        if (r.host || r.leader) {
          const badge=document.createElement('small');
          badge.textContent=[r.leader?'★ Đội trưởng':'',r.host?'Chủ phòng':'']
            .filter(Boolean).join(' · ');
          Object.assign(badge.style,{fontSize:'12px',fontWeight:'800',color:i?'#8d1851':'#096045'});
          row.appendChild(badge);
        }
      }
      if (!canEdit || i!==myTeam) return;
      const field=document.createElement('input');
      field.className='vc-captain-input';
      field.maxLength=16;field.value=draftName?.value??names[i];
      field.setAttribute('aria-label','Tên đội của bạn');
      field.placeholder='Tên đội';
      Object.assign(field.style,{boxSizing:'border-box',minWidth:'0',fontSize:'15px'});
      const button=document.createElement('button');
      button.textContent='Đổi tên đội';
      button.className='blue';
      function refresh() {
        const value=clean(field.value);
        button.disabled=!value || value===names[i];
        button.style.opacity=button.disabled?'.55':'1';
      }
      field.oninput=()=>{draftName={team:i,value:field.value};refresh();};
      button.onclick=()=>{
        const value=clean(field.value);
        if (!value || value===names[i] || online.started || side(online.slot)!==i) return;
        draftName=null;
        if (online.mode==='host') rename(online,i,value);
        else if (online.mode==='guest') netSafeSend(online.conn,{t:'vcRename',team:i,value});
      };
      field.onkeydown=e=>{
        if(e.key==='Enter' && !e.isComposing){e.preventDefault();button.onclick();}
      };
      card.appendChild(field);card.appendChild(button);refresh();
      if (focused && draftName?.team===i) {
        field.focus({preventScroll:true});
        field.setSelectionRange?.(...cursor);
      }
    });
  };

  // Bảng điểm dùng cùng tên trên chủ phòng và máy khách.
  const board0=scoreLine, text0=txt;
  function label(s,x,y,size,width,color,edge) {
    c.save();
    c.font='900 '+size+'px "Segoe UI",Arial,sans-serif';
    c.textAlign='center'; c.textBaseline='middle';
    if (edge) { c.strokeStyle=ink; c.lineWidth=edge; c.strokeText(s,x,y,width); }
    c.fillStyle=color; c.fillText(s,x,y,width);
    c.restore();
  }
  scoreLine=function () {
    if (!online.mode) return board0();
    rect(367,11,546,49,'#111522',21,ink,2);
    names.forEach((s,i)=>{
      const x=i?709:369;
      rect(x,13,202,45,i?'#ff77bb':'#66fc95',18);
      label(s,x+101,35,18,186,ink);
      if (serveSide===(i?-1:1)) volley(i?929:351,35,12,.25);
    });
    txt(score.join('  –  '),640,34,25,white);
    const set=history.length+(wonSet?0:1);
    const bo3=settings.vcBO3!==false;
    const line=bo3?'BO3   ·   Set '+set+'   ·   '+sets.join(' – ')+'   ·   15 điểm':'Nhanh · 5 điểm';
    const w=bo3?272:176;
    rect(640-w/2,64,w,24,'#111522',12);
    txt(line,640,75,14,white);
  };
  txt=function (s,x,y,...args) {
    if(online.mode && y===277 && (s==='CHỦ NHÀ +1'||s==='ĐỘI KHÁCH +1'))
      return label(names[idx(winner)]+' +1',640,y,54,820,winner===1?green:pink,9);
    return text0(s,x,y,...args);
  };

  // Các bản cũ vẽ ghi chú bằng nhiều hàm riêng. Đổi đúng dòng ở góc phải.
  for (const key of ['fillText','strokeText']) {
    const drawText=c[key].bind(c);
    c[key]=function (s,x,y,...args) {
      if ((x===1264 || x===1262) && y===706 && typeof s==='string' && s.startsWith('V4.'))
        s=note;
      return drawText(s,x,y,...args);
    };
  }
})();


// Volley Club V4.17 • Dán một lần vào cuối game.js sau V4.16
;(() => {
  if (BallPhysics.v417) return;
  BallPhysics.v417 = true;

  // Tô riêng phần nhân vật, giữ nguyên nền sân và ảnh gốc trong bộ nhớ.
  const avatar0 = avatar;
  const tintLayer = document.createElement('canvas');
  tintLayer.width = tintLayer.height = 128;
  const brush = tintLayer.getContext('2d');
  const flashColor = '#ff1028';
  avatar = function (p,...args) {
    if (scene !== 'match' || !p.s || !(p.st <= .5) || auto ||
        phase === 'point' || phase === 'end') return avatar0(p,...args);

    // Nhịp lên và xuống mềm, một chu kỳ 0,7 giây. Hết nhịp trở lại màu gốc.
    const strength = .68 * (.5 + .5 * cos(TAU * time / .7));
    if (strength < .005) return avatar0(p,...args);
    const draw = c.drawImage;
    c.drawImage = function (image,...a) {
      if (image !== portraits.get(p.ai)?.layer || a.length !== 8)
        return draw.call(c,image,...a);
      const [sx,sy,w,h] = a;
      if (tintLayer.width < w) tintLayer.width = Math.ceil(w/64)*64;
      if (tintLayer.height < h) tintLayer.height = Math.ceil(h/64)*64;
      brush.clearRect(0,0,w,h);
      brush.drawImage(image,sx,sy,w,h,0,0,w,h);
      brush.save();
      brush.globalCompositeOperation = 'source-atop';
      brush.globalAlpha = strength;
      brush.fillStyle = flashColor;
      brush.fillRect(0,0,w,h);
      brush.restore();
      return draw.call(c,tintLayer,0,0,w,h,a[4],a[5],a[6],a[7]);
    };
    try { return avatar0(p,...args); }
    finally { c.drawImage = draw; }
  };

  // Chỉ thay vòng xanh ngay dưới bóng, giữ nguyên điểm rơi dự đoán.
  // So theo mã người chơi vì nhân vật hiển thị là bản nội suy.
  const ring0 = ring;
  ring = function (x,z,r,color,...args) {
    if (r !== .308 || phase !== 'live' || !me || last?.ai !== me.ai ||
        (color !== '#0e453a' && color !== '#abff72'))
      return ring0(x,z,r,color,...args);
    if (color === '#0e453a') return;
    const [u,v,k] = P(x,.01,z);
    const radius = cut(k*.51,12,46);
    const squash = cut(cam.y*k/cam.f,.39,.85);
    c.save();
    c.translate(u,v);
    c.scale(radius,radius*squash);
    c.lineCap = 'round';
    c.beginPath();
    c.moveTo(-.73,-.73); c.lineTo(.73,.73);
    c.moveTo(-.73,.73); c.lineTo(.73,-.73);
    for (const [paint,width] of [['#79143199',.83],[white,.70],['#ff2348',.43]]) {
      c.strokeStyle = paint;
      c.lineWidth = width;
      c.stroke();
    }
    c.restore();
  };

  // Cập nhật ghi chú ở góc dưới bên phải của các màn hình cũ.
  for (const key of ['fillText','strokeText']) {
    const previous = c[key].bind(c);
    c[key] = function (s,x,y,...args) {
      if ((x === 1262 || x === 1264) && y === 706 &&
          typeof s === 'string' && s.startsWith('V4.'))
        return previous('V4.17 · Nháy đỏ khi còn 50% lực · Dấu X chạm bóng',1260,y,...args);
      return previous(s,x,y,...args);
    };
  }
})();


// Volley Club V4.18 • Dán một lần vào cuối game.js sau V4.17
;(() => {
  if (BallPhysics.v418) return;
  BallPhysics.v418 = true;

  // V4.9 chuyển Shift trái/phải thành KeyR bên trong controls().
  // Giữ gia tốc, hao thể lực, hướng camera và giới hạn sân của walk().
  const walk0 = walk;
  const runRatio = (6 * 1.5) / 9.3;
  walk = function (p,x,z,fast,strafe) {
    if (auto || p !== me || !keys.KeyR || !fast || strafe ||
        p.y || p.vy || p.down > 0 || p.exhausted || p.st <= 0)
      return walk0(p,x,z,fast,strafe);

    const scale = runRatio / max(1,hypot(x,z));
    // Vô hiệu hệ số 0,5 của V4.13 chỉ trong bước chạy này.
    const pressed = keys.KeyR;
    keys.KeyR = false;
    try { return walk0(p,x*scale,z*scale,true,false); }
    finally { keys.KeyR = pressed; }
  };

  // Chỉ nâng đường chuyền E của người chơi trong pha bóng đang diễn ra.
  const touch0 = touch, strike0 = strike;
  let setter = null;
  touch = function (p,kind,...args) {
    if (kind !== 'set' || phase !== 'live' || !human(p))
      return touch0(p,kind,...args);
    const previous = setter;
    setter = p;
    try { return touch0(p,kind,...args); }
    finally { setter = previous; }
  };
  strike = function (target,seconds,bend,kind,power) {
    if (setter && kind === 'set') {
      const range = dist(b,target);
      // So với cú đỡ chuột trái tại cùng vị trí và cùng đích.
      const bump = max(1.38 + (range > 10 ? .16 : 0),
                       range / (target.z*setter.s < 0 ? 24.3 : 12));
      const loft = range < 1.6 ? power : 1-power;
      seconds = max(seconds,bump + .21 + .13*loft);
    }
    // Bộ tính vật lý gốc tìm vận tốc ban đầu để bóng vẫn tới đích đã chọn.
    return strike0(target,seconds,bend,kind,power);
  };

  const text0 = txt;
  txt = function (s,x,y,...args) {
    if (scene === 'match' && x === 1184) {
      if (s === 'Chạy') s = 'Chạy +50%';
      if (s === 'Chuyền hai') s = 'Chuyền cao';
    } else if (scene === 'help') {
      if (s === 'R / nhấn đúp') s = 'Shift / 2× WASD';
      if (s === 'Chạy nước rút') s = 'Giữ Shift để chạy nhanh hơn 50%';
      if (s === 'Giữ để chuyền hai') s = 'Chuyền cao hơn chuột trái';
    }
    return text0(s,x,y,...args);
  };

  for (const key of ['fillText','strokeText']) {
    const drawText = c[key].bind(c);
    c[key] = function (s,x,y,...args) {
      if ((x === 1262 || x === 1264) && y === 706 &&
          typeof s === 'string' && s.startsWith('V4.'))
        return drawText('V4.18 · Shift chạy nhanh hơn 50% · E chuyền cao',1260,y,...args);
      return drawText(s,x,y,...args);
    };
  }
})();


// Volley Club V4.19 • Dán một lần vào cuối game.js sau V4.18
;(() => {
  if (BallPhysics.v419) return;
  BallPhysics.v419 = true;

  function playCPU() {
    // Nếu phòng đang ẩn, cho người chơi tự rời phòng trước khi đấu với máy.
    if (online.mode || online.loading) {
      online.status = online.loading
        ? 'Hãy hủy kết nối trước khi đánh với máy.'
        : 'Chọn Rời phòng để chuyển sang đánh với máy.';
      netOpen();
      return;
    }
    scene = 'setup';
  }

  // Dùng lại khung nút, biểu tượng, vùng bấm và hiệu ứng rê chuột của menu.
  const drawButton = btn;
  btn = function (x,y,w,h,label,fn,...style) {
    if (scene === 'home' && label === 'Vào sân')
      return drawButton(x,y,w,h,'Multiplayer',netOpen,...style);

    if (scene === 'home' && label === 'Multiplayer') {
      drawButton(x,y,w,h,'Đánh với máy',playCPU,...style);
      const over = buttons[buttons.length-1].over;
      c.save();
      c.translate(x+w-26,y+h*.56-(over?3:0));
      c.beginPath();
      c.moveTo(0,-9);
      c.quadraticCurveTo(2,-2,9,0);
      c.quadraticCurveTo(2,2,0,9);
      c.quadraticCurveTo(-2,2,-9,0);
      c.quadraticCurveTo(-2,-2,0,-9);
      c.closePath();
      c.fillStyle = '#ffffff47';
      c.fill();
      c.restore();
      return;
    }
    return drawButton(x,y,w,h,label,fn,...style);
  };

  // Đặt dấu hỏi ở chính giữa biểu tượng Cách chơi.
  const icon0 = icon;
  icon = function (type,x,y,r,color) {
    if (scene !== 'home' || type !== 'help') return icon0(type,x,y,r,color);
    oval(x,y,r*.88,r*.88,null,color,r*.15);
    txt('?',x,y-1,r*1.41,color);
  };

  // Ghi chú ở góc dưới bên phải.
  for (const key of ['fillText','strokeText']) {
    const drawText = c[key].bind(c);
    c[key] = function (s,x,y,...args) {
      if ((x === 1262 || x === 1264) && y === 706 &&
          typeof s === 'string' && s.startsWith('V4.'))
        return drawText('V4.19 · Multiplayer · Đánh với máy',1260,y,...args);
      return drawText(s,x,y,...args);
    };
  }
})();


// Volley Club V4.20 • Dán một lần vào cuối game.js sau V4.19
;(() => {
  if (BallPhysics.v420) return;
  BallPhysics.v420 = true;

  // Cú tung có độ cao cố định. Phần xem trước dùng cùng vận tốc với bóng thật.
  const tossPower = .68;
  const velocity0 = tossVelocity;
  tossVelocity = function (p,f) {
    const local = p===server && (human(p) || (online.mode==='guest' && p===me));
    return velocity0(p,local ? tossPower : f);
  };

  // Chuột trái, J và nút Đánh trên màn hình cảm ứng dùng chung một lần bấm.
  const sendAction = netAction;
  netAction = function (k,on) {
    if (k!==0) return sendAction(k,on);
    if (on && online.mode==='guest' && !me?.exhausted)
      netSafeSend(online.conn,{t:'action',k:0,on:true});
  };
  primary = function (on) {
    if (!on || !me || me.exhausted) return;
    if (online.mode==='guest') return netAction(0,true);
    hold=prep=false;
    tossForce=0;
    if (!setting && setkey<=0) charge=0;
    if (phase==='serve') {
      if (server===me) toss(tossPower);
      return;
    }
    if (phase!=='live' && !(phase==='toss' && me===server)) return;
    // Trên không chỉ xét lần bấm ở bước vật lý kế tiếp. Đỡ dưới đất có dung sai ngắn.
    left=me.y>0 || me.vy>0 ? 1.5*dt : .13;
  };

  // Cú đập cắm chỉ xét khi người chơi thực sự với tới bóng trong pha đấu.
  // Góc ngắm và va chạm vẫn do mô phỏng gốc xử lý. Không thêm dấu căn thời điểm.
  function inTime(p) {
    const height=b.y-p.y;
    return phase==='live' && p.y>0 && abs(p.vy)<=3.1 &&
      b.vy<0 && b.y>=NET+R+.44 && height>=1.55 && height<=2.32;
  }
  const touch0=touch, strike0=strike;
  let hitter=null;
  touch=function (p,kind,target,power,bend,advance) {
    if (!human(p) || (kind!=='spike' && kind!=='bump'))
      return touch0(p,kind,target,power,bend,advance);
    const jumping=kind==='spike';
    const timed=jumping && inTime(p);
    const previous=hitter;
    hitter=timed ? p : null;
    const force=timed ? 1 : jumping ? .48 : .55;
    try { return touch0(p,kind,target,force,bend,advance); }
    finally { hitter=previous; }
  };
  strike=function (target,seconds,bend,kind,power) {
    if (hitter && kind==='spike') {
      const side=hitter.s;
      // Khi ngắm tự động, ưu tiên nửa sân đối thủ và bảo đảm đủ chiều sâu.
      if (autoTarget && !fixedAim) {
        const clearance=NET+R+.08;
        const depth=b.z*side*(clearance-R)/(b.y-clearance);
        const z=max(-side*target.z,min(L-.28,max(1.45,depth)));
        target=pos(target.x,-side*z);
      }
      // Đổi xung lực ở lần tiếp xúc duy nhất, không kéo bóng về đích giữa đường.
      const range=dist(b,target), fall=b.y-R;
      // Đường chéo dài cần rút ngắn thời gian bay để bóng rời tay hướng xuống
      // sau khi bộ tính vận tốc bù trọng lực và độ xoáy thuận.
      const bias=.65+.145*range;
      const maxTime=(sqrt(bias*bias+2*g*fall)-bias)/g;
      const flight=cut(hypot(range,fall)/31.5,.17,maxTime);
      return strike0(target,flight,bend,kind,1);
    }
    return strike0(target,seconds,bend,kind,power);
  };

  // Cập nhật hướng dẫn. Giữ lấy đà Space, chuyền cao E và tâm bóng rơi cũ.
  const banner0=banner, text0=txt;
  banner=function (label,y,...args) {
    if (y===655 && me===server && !me.exhausted &&
        (phase==='serve' || phase==='toss')) {
      const hit=touchUI?'Chạm nút Đánh':'Bấm chuột trái';
      const jumpKey=touchUI?'nút Nhảy':'Space';
      const message=phase==='serve'
        ? hit+' để tung bóng   ·   '+Math.ceil(15-clock)+'s'
        : hit+' để phát   ·   '+jumpKey+' để nhảy';
      rect(400,y-23,480,46,'#112647ed',20);
      return txt(message,640,y-2,20,white);
    }
    return banner0(label,y,...args);
  };
  txt=function (s,x,y,...args) {
    if (scene==='help') {
      if (x===332 && y===498)
        s='Bấm trái để tung bóng. Bấm lần nữa để phát đứng hoặc nhảy rồi bấm để phát.';
      if (x===199 && y===532) {
        s='Đập đúng nhịp để bóng cắm nhanh. Kéo chuột giữa để xoay, giữ thêm Alt để dịch, V để đặt lại.';
        x=200;
      }
      if (s==='Đỡ bóng hoặc đập khi trên không') s='Bấm để đỡ hoặc đập khi nhảy';
    }
    return text0(s,x,y,...args);
  };
  for (const key of ['fillText','strokeText']) {
    const drawText=c[key].bind(c);
    c[key]=function (s,x,y,...args) {
      if ((x===1262 || x===1264) && y===706 && typeof s==='string' && s.startsWith('V4.'))
        return drawText('V4.20 · Bấm để đánh · Đập cắm đúng nhịp',1260,y,...args);
      return drawText(s,x,y,...args);
    };
  }
})();


// VOLLEY CLUB V4.21
;(() => {
  if (BallPhysics.v421) return;
  BallPhysics.v421 = true;

  const send = netAction, toss0 = tossVelocity;
  const hit = touch, launch = strike;
  let power = null;

  netAction = (k,on) => {
    if (k !== 0) return send(k,on);
    if (online.mode === 'guest')
      netSafeSend(online.conn,{t:'action',k:0,on});
  };

  tossVelocity = (p,f) => p === server && human(p)
    ? {
        vx:p.s*(.1+.09*f),
        vy:8.15+7.75*f,
        vz:-p.s*(.05+.018*f)
      }
    : toss0(p,f);

  primary = on => {
    if (!me || me.exhausted) return;
    if (online.mode === 'guest') return netAction(0,on);

    if (phase === 'serve' && me === server) {
      if (on) {
        prep = true;
        tossForce = 0;
      } else if (prep) {
        toss(tossForce);
      }
      return;
    }

    if (phase !== 'live' &&
        !(phase === 'toss' && me === server)) return;

    if (on) {
      hold = true;
      left = charge = 0;
    } else if (hold) {
      hold = false;
      left = me.y || me.vy ? 1.5*dt : .13;
    }
  };

  touch = (p,k,...args) => {
    if (auto || p !== me ||
        (k !== 'spike' && k !== 'bump'))
      return hit(p,k,...args);

    if (hold) return false;

    power = cut(charge);
    try {
      return hit(p,k,...args);
    } finally {
      power = null;
    }
  };

  strike = (t,sec,bend,k,f) => {
    if (power !== null) {
      sec *= k === 'bump'
        ? .88+.22*power
        : 1.25-.25*power;
      f = .3+.7*power;
    }
    return launch(t,sec,bend,k,f);
  };

  for (const key of ['fillText','strokeText']) {
    const draw = c[key].bind(c);

    c[key] = (s,x,y,...args) => {
      if (y === 706 && (x === 1262 || x === 1264))
        return draw(
          'V4.21 · Giữ chuột trái lấy lực',
          1260,y,...args
        );

      if (scene === 'help' && y === 498 && x === 332)
        s = 'Giữ rồi thả để tung bóng. Giữ lần nữa và thả để phát.';

      if (s === 'Bấm để đỡ hoặc đập khi nhảy')
        s = 'Giữ lấy lực, thả để đánh';

      if (x === 640 && y === 653 &&
          me === server && !me?.exhausted) {
        if (phase === 'serve')
          s = 'Giữ rồi thả để tung bóng · ' +
              Math.ceil(15-clock)+'s';

        if (phase === 'toss')
          s = 'Giữ lấy lực, thả để phát';
      }

      return draw(s,x,y,...args);
    };
  }
})();


// Volley Club V4.22 · Dán một lần vào cuối game.js sau V4.21
;(() => {
  if (BallPhysics.v422) return;
  BallPhysics.v422 = true;
  const show = displayPlayer, reset = setup, tracks = [];
  setup = function (...args) {
    tracks.length = 0;
    return reset(...args);
  };

  // Bụi nằm trên sân tại điểm đạp chân, kể cả khi đổi hướng.
  function dust(q) {
    if (!q.clouds.length) return;
    c.save();
    for (let i=q.clouds.length-1; i>=0; i--) {
      const d=q.clouds[i], f=(time-d.at)/.37;
      if (f>=1) { q.clouds.splice(i,1); continue; }
      const [x,y,k]=P(d.x-d.dx*f,.05+.16*f,d.z-d.dz*f);
      const r=k*(.056+.067*sin(PI*f))*(1-.42*f);
      c.globalAlpha=.93*(1-f*f);
      for (let j=-1; j<=1; j++) {
        const a=j ? .81 : 1;
        oval(x+j*r*.83,y+(j ? .12 : -.38)*r,r*a,r*a*.94,'#fffefd');
      }
    }
    c.restore();
  }

  function move(p,free) {
    let q=tracks[p.ai];
    if (!q || time-q.at>.2 || dist(p,q)>1.65 || q.team!==p.s || q.kit!==p.kit.model ||
        (phase==='serve' && q.last!==phase))
      q=tracks[p.ai]={x:p.x,z:p.z,team:p.s,kit:p.kit.model,at:time,step:p.ai*1.71,
        speed:0,brake:0,dx:sin(p.yaw),dz:cos(p.yaw),clouds:[]};
    q.last=phase;
    const h=time-q.at, d=dist(p,q);
    if (h<=0) return q;
    const ground=!p.y && !p.vy && p.down<=0 && !p.exhausted;
    const speed=ground ? min(9.5,d/h) : 0;
    if (d>.0001 && speed>.45) {
      const k=1-exp(-h*26);
      q.dx+=((p.x-q.x)/d-q.dx)*k;
      q.dz+=((p.z-q.z)/d-q.dz)*k;
    }
    const prev=q.step, fast=cut((speed-6)/3);
    q.speed+=(speed-q.speed)*(1-exp(-h*(speed>q.speed?24:15)));
    q.brake+=(cut((q.speed-speed)/2.9)-q.brake)*(1-exp(-h*18));
    q.step+=min(d*2.67,h*(15.8+fast*3.3))*(ground?1:0);
    if (free && speed>3.1 && floor((prev+.96)/PI)!==floor((q.step+.96)/PI)) {
      const side=sin(q.step)>0 ? 1 : -1;
      q.clouds.push({x:p.x-.18*q.dx+.12*q.dz*side,z:p.z-.18*q.dz-.12*q.dx*side,
        dx:q.dx*.14,dz:q.dz*.14,at:time});
    }
    q.x=p.x; q.z=p.z; q.at=time;
    return q;
  }

  // Chỉ dựng dáng chạy trên bản sao hiển thị. Các ô 0–7 dành cho dáng gốc.
  displayPlayer = function (p) {
    if (auto || scene!=='match') return show(p);
    const free=!p.y && !p.vy && p.land<=0 && p.down<=0 && !p.exhausted && p.pose<=0 &&
      !p.wind && !p.load && !p.preparing && !(p===server && (phase==='serve'||phase==='toss'));
    const q=move(p,free);
    dust(q);
    if (!free || (q.speed<.06 && q.brake<.02 && hypot(p.vx,p.vz)<.1)) return show(p);

    const run=cut(q.speed/5.9), fast=cut((q.speed-6)/3), a=q.step;
    const f=q.dx*sin(p.yaw)+q.dz*cos(p.yaw);
    const l=q.dx*cos(p.yaw)-q.dz*sin(p.yaw);
    const angle=(.28*run+.09*fast+.34*q.brake)*f;
    const ct=cos(angle), st=sin(angle);
    const dip=.105*q.brake-run*(.012+.036*cos(a*2));
    const hy=(.521-dip)*ct, hz=(.521-dip)*st;
    const local=(x,y,z)=>[x,y*ct+z*st,z*ct-y*st];

    // Hai chân lệch nửa chu kỳ. Gót co lên sau, bàn chân trụ sát mặt sân.
    function leg(side) {
      const t=side*cos(a), swing=side*sin(a), up=max(0,t);
      const back=run*((.29+.047*fast)*swing-(.31+.025*fast)*up);
      const x=side*.133+back*l*.52;
      const y=.067+run*((.072+.024*fast)*cut(1+3.5*t)+(.17+.14*abs(f)+.031*fast)*up**1.65);
      const dy=hy-y;
      // Giới hạn tầm với để đầu gối không duỗi cứng hoặc gập ngược.
      const reach=sqrt(max(.018,(.47-.08*up)**2-dy*dy-(x-side*.113)**2));
      const dz=cut(back*f-hz*.42*(1-up),-reach,reach), z=hz+dz;
      const len=hypot(dy,dz);
      const bend=sqrt(max(0,.239**2-len*len/4))/max(.06,len);
      const blend=cut(run+q.brake*2);
      return {
        hip:local(.113*side,hy,hz),
        knee:local(side*.143+back*l*.25,
          .328+blend*((y+hy)*.5+dz*bend-.328),
          .026+blend*((z+hz)*.5+dy*bend-.026)),
        foot:local(x,y,z),
        shoe:local(x,y,z+.038)
      };
    }
    const legs={2:leg(-1),4:leg(1)};
    const view={...p,ai:p.ai+8,vx:0,vz:0,step:a};
    const cache=portraits.get(view.ai);
    if (cache && (p===me || time-cache.at>=.03)) {
      cache.at=-Infinity;
      cache.cacheKey=null;
    }
    const {start,rod,blob}=toon;
    toon.start=(s,yaw,el)=>{
      start(s,yaw,el,angle,0,0,dip,1.56-dip+.012*sin(time*3+p.ai*1.6),
        0,-angle*.48);
    };
    toon.rod=(A,B,r,t,col,id,mode,axis)=>{
      if (!mode && legs[id]) {
        const j=legs[id];
        if (r===.066) { A=j.hip; B=j.knee; }
        if (r===.052) { A=j.knee; B=j.foot; }
      }
      return rod(A,B,r,t,col,id,mode,axis);
    };
    toon.blob=(x,y,z,w,h,d,col,id,mode)=>{
      if (!mode && legs[id]) [x,y,z]=legs[id].knee;
      if (!mode && id===5) [x,y,z]=legs[x<0?2:4].shoe;
      if (mode===1 && (id===10 || id===11)) {
        const side=id===10?1:-1, arm=side*sin(a-.69)*run;
        x=side*(.405+.026*run)-.084*arm*l;
        y=.77+.094*run+.117*arm*arm;
        z=.052-(.39+.06*fast)*arm*f;
      }
      return blob(x,y,z,w,h,d,col,id,mode);
    };
    c.save();
    try {
      if (abs(l)>.01) {
        const [u,v]=P(p.x,0,p.z);
        const yaw=p.yaw+(me.s<0?PI:0)-atan2(cam.x-me.s*p.x,cam.z-me.s*p.z);
        c.translate(u,v);
        c.rotate(.21*run*l*cos(yaw));
        c.translate(-u,-v);
      }
      return show(view);
    } finally {
      c.restore();
      Object.assign(toon,{start,rod,blob});
    }
  };

  for (const key of ['fillText','strokeText']) {
    const draw=c[key].bind(c);
    c[key]=(s,x,y,...args)=>y===706 && (x===1262 || x===1264)
      ? draw('V4.22 · Dáng chạy và bụi chân',1260,y,...args)
      : draw(s,x,y,...args);
  }
})();


// Volley Club V4.23
;(() => {
  if (BallPhysics.v423) return;
  BallPhysics.v423 = true;

  const hit = touch;
  touch = (p, k, ...args) => {
    if (auto || p !== me || phase !== 'live' || k !== 'bump' || !hold)
      return hit(p, k, ...args);

    // Dùng lực đang tích. Nếu chưa chạm bóng thì tiếp tục giữ.
    hold = false;
    let ok = false;
    try {
      ok = hit(p, k, ...args);
      return ok;
    } finally {
      if (!ok) hold = true;
    }
  };

  for (const key of ['fillText', 'strokeText']) {
    const draw = c[key].bind(c);
    c[key] = (s, x, y, ...args) => {
      if (y === 706 && (x === 1262 || x === 1264))
        return draw('V4.23 · Giữ chuột trái tự đỡ bóng', 1260, y, ...args);
      if (s === 'Bấm để đỡ hoặc đập khi nhảy')
        s = 'Giữ để đỡ, thả khi nhảy để đập';
      return draw(s, x, y, ...args);
    };
  }
})();


// Volley Club V4.24
;(() => {
  if (BallPhysics.v424) return;
  BallPhysics.v424 = true;

  const hit = touch, parts = playerVolumes;

  touch = (p, k, ...args) => {
    if (!auto && p === me && phase === 'live' && k === 'bump') {
      if (p.wind > 0 || p.y > 0 || p.vy > 0)
        return false;

      const reach = 1.5 + Math.max(0, -b.vy) * dt;

      if (hold && (b.y - p.y > reach ||
          (owner === p.s && b.vy > 0)))
        return false;
    }

    return hit(p, k, ...args);
  };

  playerVolumes = () => parts().filter(part => {
    const p = part.player;
    if (!p || p.down > 0) return true;

    const jumping =
      p.wind > 0 || p.y > 0 || p.vy > 0;

    const follow =
      last === p && action === 'spike' && age < .15;

    if ((!jumping && !follow) || !human(p))
      return true;

    return p.pose > 0 &&
      p.motion === 'block' &&
      part.y > p.y + 2;
  });

  for (const key of ['fillText', 'strokeText']) {
    const draw = c[key].bind(c);

    c[key] = (s, x, y, ...args) =>
      y === 706 && (x === 1262 || x === 1264)
        ? draw('V4.24 · Chống dính bóng khi nhảy',
            1260, y, ...args)
        : draw(s, x, y, ...args);
  }
})();
