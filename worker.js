// PRIME — Cloudflare Worker (API: /api/rec/add, /api/rec/list, /api/rec/detail, /api/rec/analysis, /api/rec/delete, /api/start, /api/submit, /api/top, /api/ranks, /api/room/create, /api/room/join, /api/room/info, /api/room/submit, /api/room/hb, /api/room/start, /api/room/level, /api/rk/*)
// ※ 下の core ブロックは index.html の core ブロックと同一にすること(ルールを変えたら両方更新)。HTMLは別の場所(GitHub等)に置く構成。

// ===== core (shared by client and server: keep identical) =====
const mult=s=>s<=5?[1,10,50,100,150,200][s]:200+50*(s-5);
const DUR=47000,MINGAP=60,PLAY_GAP=60,SV=new Uint8Array(3201);SV[0]=SV[1]=1;
for(let i=2;i*i<=3200;i++)if(!SV[i])for(let j=i*i;j<=3200;j+=i)SV[j]=1;
const P=[];for(let i=2;i<=3200;i++)if(!SV[i])P.push(i);
const isP=n=>{if(n<2)return false;for(const p of P){if(p*p>n)break;if(n%p===0)return n===p}return true};
const LV_MAP=[1,3,6,8,10];
const LV_MAXN=[99,300,999,3000,9999,30000,99999,99999,99999,99999];
const LV_K=[[2,3],[2,4],[2,5],[3,6],[3,7],[4,8],[5,10],[5,11],[6,12],[7,14]];
function mulberry32(a){return()=>{a|=0;a=a+0x6D2B79F5|0;let t=Math.imul(a^a>>>15,1|a);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}
const sr=(seed,n,r)=>mulberry32((seed^Math.imul(n|0,0x9E3779B1)^Math.imul(r+1,0x85EBCA6B))>>>0);
function split(n,rnd){
 const f=[];let m=n;for(const p of P){if(p*p>m)break;if(m%p===0){let e=0;while(m%p===0){m/=p;e++}f.push([p,e])}}
 if(m>1)f.push([m,1]);
 let ds=[1];for(const [p,e] of f){const nd=[];for(const d of ds){let q=1;for(let i=0;i<=e;i++){nd.push(d*q);q*=p}}ds=nd}
 const d=ds.filter(a=>a>1&&a*a<=n).sort((x,y)=>x-y);
 const w=d.map(a=>0.4+a/Math.sqrt(n));let t=w.reduce((x,y)=>x+y),r=rnd()*t,i=0;
 while(i<d.length-1&&(r-=w[i])>0)i++;
 const a=d[i],b=n/a;return rnd()<.5?[a,b]:[b,a];
}
// LEVEL MAX(画面・サーバー共通): 329秒から開始。Bは99から47秒ごとに段階的に上げ、999で止める
const MAX_START=282000,MAX_STEP=47000,MAX_B=[99,127,157,199,251,313,401,499,613,751,907,999];
const maxB=t=>t<MAX_START?0:MAX_B[Math.min(MAX_B.length-1,Math.floor((t-MAX_START)/MAX_STEP))];
// 罠の素数の出現確率(LEVEL MAX中)。ハート数(黄色継続中は黄色ハートの数)で決まる
const trapRate=h=>h>=7?.30:h>=5?.20:h>=3?.10:.05;
function gen(L,rnd,last,mx,hp=0){
 const R=(a,b)=>a+Math.floor(rnd()*(b-a+1));
 // サバイバル5分経過後(LEVEL MAX): 999以下の素数だけを掛け合わせた数(最大9,999,999)。割り切れない大きな素因数を残さない
 if(mx){const PM=P.filter(p=>p<=mx),HI=P.filter(p=>p<=mx&&p>mx/2),SM=P.filter(p=>p<=13);for(let g=0;g<60;g++){let n=1;if(rnd()<trapRate(hp)){const sp=SM[Math.floor(rnd()*SM.length)];n=sp*HI[Math.floor(rnd()*HI.length)]}else{const k=2+Math.floor(rnd()*4);for(let i=0;i<k;i++){const p=PM[Math.floor(rnd()*PM.length)];if(n*p>9999999)break;n*=p}}if(n>=4&&n!==last)return n}return last===97?89:97}
 const PPR=[.15,.12,.10,.05,.03];  // レベル別の素数だけを出す確率(出題範囲ごと)
 for(let g=0;g<60;g++){
  // 出題ごとに出題範囲を選ぶ: 現在のレベル寄りだが、高レベルほど下位混在率を上げる（例3）
  // レベルが上がるほど「今のレベル」の重みを下げ、下位を混ぜやすくする
  const DEC=L<=2?.5:.35;const MIX={4:[.35,.25,.25,.15],5:[.35,.25,.15,.125,.125]}; // 今のレベル/1段下/…の出題比率(レベル4・5は指定値)
  const ws=[];let sum=0;for(let q=1;q<=L;q++){ws[q]=MIX[L]?MIX[L][L-q]:Math.pow(DEC,L-q);sum+=ws[q]}
  let t=rnd()*sum,Q=1;for(let q=L;q>=1;q--){if(t<ws[q]){Q=q;break}t-=ws[q]}
  const O=LV_MAP[Q-1],maxN=LV_MAXN[O-1],k0=LV_K[O-1][0],k1=LV_K[O-1][1],minN=Math.max(4,Math.floor(maxN/30));
  let n;
  if(rnd()<PPR[Q-1]){const lo=Math.max(2,Math.floor(maxN/10));do{n=R(lo,maxN)}while(!isP(n))}
  else{n=1;const k=R(k0,k1),m=Math.min(P.length,12+O*3);
   for(let i=0;i<k;i++){const p=P[Math.floor(rnd()*rnd()*m)];if(n*p>maxN)break;n*=p}}
  if(n>=minN&&n!==last)return n;
 }
 return last===97?89:97;
}
const PEN_RATE=0.33,CLEAN_BONUS=1.5,NOMISS_BONUS=1.5,PCAP=[100,300,900,1600,2900];
const pv=(p,L)=>Math.min(p,PCAP[L-1]);
const penOf=(n,L)=>{let m=n,c=0,s=0;for(const p of P){if(p*p>m)break;while(m%p===0){m/=p;c++;s+=pv(p,L)}}if(m>1){c++;s+=pv(m,L)}return Math.max(1,Math.round(s*mult(c-1)*PEN_RATE))};
const GAUGE_SEG=12,GAUGE_N=36,GAUGE_ADD=[1000,2000,3000]; // 時間加算ゲージ: 6分解ごとに区切り(+1秒/+2秒/+3秒の3段)。満タン(18分解)で空に戻る。ミスで空。上限なし
const gaugeFill=g=>{g.n++;if(g.n%GAUGE_SEG===0){const st=g.n/GAUGE_SEG;g.dur+=GAUGE_ADD[st-1];if(st>=GAUGE_ADD.length)g.n=0}return g};
const gaugeMiss=g=>{g.n=0;g.s=0;return g};
// 記録コードの分解: code = level + (ゲージON?20:0)
// 既存の記録(1〜5)はゲージOFF扱い。ゲージONの記録は 21〜25 で別のボードになる
// サバイバル: 51〜55 = レベル1〜5(ハート 5/4/3/2/1)。41 は旧サバイバル(ハート3)
const SURV_HP = [5, 4, 3, 2, 1];
const SURV_BONUS_TBL=[[10000,5],[50000,10],[100000,25],[500000,50],[1000000,75],[5000000,150],[10000000,300]]; // スコア以上 → 加算秒
const survBonus=sc=>{let b=0;for(const [s,t] of SURV_BONUS_TBL)if(sc>=s)b=t;return b};
const decodeCode = code => (code >= 50
  ? { level: code - 50, gauge: false, surv: true, hp: SURV_HP[code - 51] }
  : code >= 40
  ? { level: 1, gauge: false, surv: true, hp: 3 }
  : { level: code % 20, gauge: code >= 20, surv: false });
function replay(seed,level,ops,gauge=true){
 if(!Number.isInteger(level)||level<1||level>5||!Array.isArray(ops)||ops.length>3000)return null;
 const rnd=mulberry32(seed);const g={n:0,s:0,dur:DUR};let last=0,score=0,done=0,toks=[],prev=-1e9,lastT=0,cur=0,spl=0,cl=1,mi=0;
 const spawn=()=>{last=gen(level,rnd,last);toks=[{n:last,d:0}];cur=0;spl=0;cl=1};
 spawn();
 for(const o of ops){
  if(!Array.isArray(o))return null;const [idx,dir,t]=o;
  if(!Number.isInteger(idx)||!Number.isInteger(t)||t<0||t>=g.dur||t-prev<PLAY_GAP)return null;
  prev=lastT=t;const k=toks[idx];if(!k)return null;
  if(dir===1){if(isP(k.n)){score-=penOf(k.n,level);cl=0;mi++;gaugeMiss(g);continue}const [a,b]=split(k.n,sr(seed,k.n,done));toks.splice(idx,1,{n:a,d:k.d+1},{n:b,d:k.d+1});spl++;if(gauge)gaugeFill(g)}
  else if(dir===-1){if(!isP(k.n)){score-=penOf(k.n,level);cl=0;mi++;gaugeMiss(g);continue}cur+=pv(k.n,level);toks.splice(idx,1);if(gauge)gaugeFill(g);if(!toks.length){score+=Math.round(cur*mult(spl)*(cl?CLEAN_BONUS:1));done++;spawn()}}
  else return null;
 }
 // NO MISSクリア(ミス0でスコア>0): 合計スコアを1.5倍
 const perfect=mi===0&&score>0;
 if(perfect)score=Math.round(score*NOMISS_BONUS);
 return{score,done,lastT,perfect};
}
// サバイバル(HP mode)の判定。時間制限なし。ハート3個。ミス1回で0.25減少、0で終了。ゲージ段階で回復(1段=0.5, 2段=1, 3段=全回復)
function replaySurv(seed,ops,maxHp=3){
 if(!Array.isArray(ops)||ops.length>20000)return null;
 const SURV_HEAL=[1,2,3];
 const rnd=mulberry32(seed);const g={n:0};let hp=maxHp,last=0,score=0,done=0,toks=[],prev=-1e9,lastT=0,cur=0,spl=0,cl=1,mi=0;const heals=[0,0,0];let qS=0,endT=0;let IDLE=9400,SURV_K=10;let ms=new Set();let stock2=0,yel=false;const down=()=>{hp=Math.max(0,hp-1);if(hp<=0&&stock2>=2){const n=Math.floor(stock2/2);stock2=0;hp=n;yel=true}};
 const lvOf=()=>Math.min(5,1+Math.floor(lastT/47000));
 const spawn=()=>{last=gen(lvOf(),rnd,last,maxB(lastT),hp);toks=[{n:last,d:0}];cur=0;spl=0;cl=1;qS=lastT;IDLE=lvOf()<=2?4700:9400;ms=new Set()};
 const fill=()=>{g.n++;if(g.n%GAUGE_SEG===0){const sg=g.n/GAUGE_SEG;const h=sg>=3?maxHp:SURV_HEAL[sg-1];stock2+=yel?0:(sg>=3?2:Math.max(0,hp+h-maxHp));hp=hp>=maxHp?hp:Math.min(maxHp,hp+h);heals[sg-1]++;if(sg>=GAUGE_ADD.length)g.n=0}};
 spawn();
 for(const o of ops){
  if(!Array.isArray(o))return null;const [idx,dir,t]=o;
  if(!Number.isInteger(idx)||!Number.isInteger(t)||t<0||t-prev<PLAY_GAP)return null;
  prev=lastT=t;
  while(t-qS>=IDLE){qS+=IDLE;down();if(hp<=0){endT=qS;break}}
  if(hp<=0)break;
  const k=toks[idx];if(!k)return null;
  const L=lvOf();
  if(dir===1){
   if(isP(k.n)){score-=penOf(k.n,L);cl=0;mi++;if(!ms.has(k)){down();ms.add(k)}g.n=0}
   else{const [a,b]=split(k.n,sr(seed,k.n,done));toks.splice(idx,1,{n:a,d:k.d+1},{n:b,d:k.d+1});spl++;fill()}
  }else if(dir===-1){
   if(!isP(k.n)){score-=penOf(k.n,L);cl=0;mi++;if(!ms.has(k)){down();ms.add(k)}g.n=0}
   else{cur+=pv(k.n,L);toks.splice(idx,1);fill();if(!toks.length){score+=Math.round(cur*mult(spl)*(cl?CLEAN_BONUS:1));done++;spawn()}}
  }else return null;
  if(hp<=0){endT=t;break}
 }
 // 最後の操作の後に放置でハートが尽きた分も生存時間に含める
 if(!endT){while(hp>0){qS+=IDLE;down()}endT=qS}
 const sc=Math.max(0,score);
 return{score:sc,done,lastT,hp,heals,mi,total:endT+survBonus(sc)*1000};
}

// ---------- API ----------
const CORS = { 'Access-Control-Allow-Origin': '*', 'Access-Control-Allow-Methods': 'GET,POST,OPTIONS', 'Access-Control-Allow-Headers': 'Content-Type' };
const json = (o, status = 200, extra = {}) =>
  new Response(JSON.stringify(o), { status, headers: { 'Content-Type': 'application/json', ...CORS, ...extra } });

// バージョン: ルールやAPIを変えてデプロイするとき、index.html の VER と必ず同じ値に更新する(文字列の大小で新旧を比較するので、増える値にする)
const VER = '2026-12-25.11';
const cleanName = s => String(s ?? '').replace(/[\u0000-\u001f<>]/g, '').trim().slice(0, 12) || 'ANON';

// ===================== PRIME 認証API（ここから）=====================
// 5エンドポイント: register / login / sync / pull / delete（/api/auth/ 以下）
// D1 は既存と同じ env.DB。テーブルは users と auth_sessions。

const enc = new TextEncoder();

const toHex = (buf) =>
  [...new Uint8Array(buf)].map((b) => b.toString(16).padStart(2, '0')).join('');

const randHex = (bytes) => toHex(crypto.getRandomValues(new Uint8Array(bytes)));

async function sha256hex(s) {
  return toHex(await crypto.subtle.digest('SHA-256', enc.encode(s)));
}

// 定数時間比較（長さが同じ hex 文字列同士）
function safeEqual(a, b) {
  if (a.length !== b.length) return false;
  let d = 0;
  for (let i = 0; i < a.length; i++) d |= a.charCodeAt(i) ^ b.charCodeAt(i);
  return d === 0;
}

// ID正規化。登録・ログイン・重複判定のすべてでこの関数を通す。
// 'Yy' と 'yy'、全角と半角を同一IDとして扱う。
const normId = (id) =>
  String(id ?? '').normalize('NFKC').trim().slice(0, 16).toLowerCase();

const HASH_RE = /^[0-9a-f]{64}$/;
const MAX_DATA_BYTES = 100_000;

async function newSession(env, uid) {
  const token = randHex(32);
  await env.DB.prepare(
    'INSERT INTO auth_sessions (token_hash, uid, created_at) VALUES (?, ?, ?)'
  )
    .bind(await sha256hex(token), uid, Date.now())
    .run();
  return token;
}

async function uidFromToken(env, token) {
  if (typeof token !== 'string' || token.length < 32 || token.startsWith('local_')) return null;
  const row = await env.DB.prepare('SELECT uid FROM auth_sessions WHERE token_hash = ?')
    .bind(await sha256hex(token))
    .first();
  return row ? row.uid : null;
}

// ---------- register ----------
async function register(body, env) {
  const id = normId(body?.id);
  const h = String(body?.hash ?? '');
  if (id.length < 2 || !HASH_RE.test(h)) return [400, { error: 'bad_request' }];

  const salt = randHex(16);
  const stored = await sha256hex(salt + h);
  const now = Date.now();

  // 同じIDが既にあれば何も挿入されない（パスワードが同じでも違っても拒否）。
  // 同時に2件来ても PRIMARY KEY により片方だけが成功する。
  const r = await env.DB.prepare(
    `INSERT INTO users (id, salt, hash, data, created_at, updated_at)
     VALUES (?, ?, ?, NULL, ?, ?)
     ON CONFLICT(id) DO NOTHING`
  )
    .bind(id, salt, stored, now, now)
    .run();

  if (!r.meta.changes) return [409, { error: 'taken' }];

  const token = await newSession(env, id);
  return [200, { token, data: null }];
}

// ---------- login ----------
async function login(body, env) {
  const id = normId(body?.id);
  const h = String(body?.hash ?? '');
  if (id.length < 2 || !HASH_RE.test(h)) return [401, { error: 'auth' }];

  const row = await env.DB.prepare('SELECT salt, hash, data FROM users WHERE id = ?')
    .bind(id)
    .first();

  // ID未登録でもパスワード不一致でも同じ401（どちらかを漏らさない）
  if (!row) return [401, { error: 'auth' }];
  if (!safeEqual(await sha256hex(row.salt + h), row.hash)) return [401, { error: 'auth' }];

  const token = await newSession(env, id);
  return [200, { token, data: row.data ? JSON.parse(row.data) : null }];
}

// ---------- sync / pull / delete ----------
async function sync(body, env) {
  const uid = await uidFromToken(env, body?.token);
  if (!uid) return [401, { error: 'auth' }];

  const str = JSON.stringify(body?.data ?? null);
  if (enc.encode(str).length > MAX_DATA_BYTES) return [413, { error: 'too_large' }];

  await env.DB.prepare('UPDATE users SET data = ?, updated_at = ? WHERE id = ?')
    .bind(str, Date.now(), uid)
    .run();
  return [200, { ok: true }];
}

async function pull(body, env) {
  const uid = await uidFromToken(env, body?.token);
  if (!uid) return [401, { error: 'auth' }];

  const row = await env.DB.prepare('SELECT data FROM users WHERE id = ?').bind(uid).first();
  return [200, { data: row?.data ? JSON.parse(row.data) : null }];
}

async function remove(body, env) {
  const uid = await uidFromToken(env, body?.token);
  if (!uid) return [401, { error: 'auth' }];

  // 対戦中のまま退会して負けを回避できないよう、進行中の対戦は棄権扱いで確定してからランク情報を消す
  try {
    const { results } = await env.DB.prepare('SELECT * FROM rk_games WHERE finalized=0 AND (a=? OR b=?)').bind(uid, uid).all();
    for (const g of results) await rkFinalize(env, g, g.a === uid ? g.b : g.a, 'forfeit');
    await env.DB.batch([
      env.DB.prepare('DELETE FROM rk_users WHERE uid = ?').bind(uid),
      env.DB.prepare('DELETE FROM rk_queue WHERE uid = ?').bind(uid),
      env.DB.prepare('DELETE FROM rk_live WHERE uid = ?').bind(uid),
    ]);
  } catch (e) {}
  await env.DB.batch([
    env.DB.prepare('DELETE FROM auth_sessions WHERE uid = ?').bind(uid),
    env.DB.prepare('DELETE FROM play_records WHERE uid = ?').bind(uid),
    env.DB.prepare('DELETE FROM users WHERE id = ?').bind(uid),
  ]);
  return [200, { ok: true }];
}

const ROUTES = { register, login, sync, pull, delete: remove };

// path は 'register' / 'login' / ... （'/api/auth/' より後ろの部分）
async function handleAuth(path, body, env) {
  const fn = Object.hasOwn(ROUTES, path) ? ROUTES[path] : null;
  if (!fn) return [404, { error: 'not_found' }];
  if (!body || typeof body !== 'object') return [400, { error: 'bad_request' }];
  try {
    return await fn(body, env);
  } catch (e) {
    return [500, { error: 'server' }];
  }
}

// ===================== PRIME 認証API（ここまで）=====================
// ===================== プレイ記録 / 分析 API =====================
// ログインアカウント(uid)のみ保存する。ゲストの記録は端末内(クライアント側)のみ。
// クライアントは1問ごとの詳細を端末内で要約し、1プレイ分の summary(JSON・上限 REC_SUMMARY_BYTES)を送る。
// 分析(/api/rec/analysis)は、そのサマリーを集計して返す。
// テーブル(初回のみ実行):
//   CREATE TABLE IF NOT EXISTS play_records (uid TEXT NOT NULL, id TEXT NOT NULL, ts INTEGER NOT NULL,
//     level INTEGER NOT NULL, gauge INTEGER NOT NULL, score INTEGER NOT NULL, dur INTEGER NOT NULL,
//     summary TEXT NOT NULL, PRIMARY KEY (uid, id));
//   CREATE INDEX IF NOT EXISTS play_records_uid_ts ON play_records (uid, ts);
const REC_SUMMARY_BYTES = 6000;      // 1プレイのサマリー上限(バイト)
const REC_PER_MIN = 30;              // 1アカウントが1分間に送れる件数
const REC_ANALYSIS_N = 1000;         // 分析に使う直近プレイ数
const REC_LIST_MAX = 50;
const REC_DAY_MS = 24 * 3600 * 1000;
const REC_DIG = ['1', '2', '3', '4', '5'];                       // 桁(1桁〜5桁)
const REC_PROPS = ['prime', 'composite', 'twin', 'palin', 'mers', 'pow2', 'sq', 'cube', 'rep', 'even', 'odd'];
const REC_FACT = ['2', '3', '5', '7', '11', '13'];               // 分解で出てきた小さな素因数
const REC_UUID = /^[A-Za-z0-9-]{8,64}$/;

const recInt = (v, lo, hi) => { const n = Math.trunc(Number(v)); return Number.isFinite(n) && n >= lo && n <= hi ? n : null; };
const recIntOr0 = (v, hi) => recInt(v, 0, hi) ?? 0;
const recArr = (v, len, hi) => Array.from({ length: len }, (_, i) => recIntOr0(Array.isArray(v) ? v[i] : 0, hi));

// クライアントの summary を、既知のキーだけに絞って作り直す(余計なキーや不正な値は落とす)
function recSanitize(raw) {
  if (!raw || typeof raw !== 'object') return null;
  const out = {
    v: 1,
    shown: recIntOr0(raw.shown, 1e5), solved: recIntOr0(raw.solved, 1e5), misses: recIntOr0(raw.misses, 1e5),
    maxCombo: recIntOr0(raw.maxCombo, 1e5), bestSingle: recIntOr0(raw.bestSingle, 1e8),
    streakMax: recIntOr0(raw.streakMax, 1e5), solveMs: recIntOr0(raw.solveMs, 1e10),
    ext: { count: recIntOr0(raw.ext?.count, 1e4), tiers: recArr(raw.ext?.tiers, 3, 1e4) },
    digits: {}, props: {}, factors: {},
    missBy: { first: recArr(raw.missBy?.first, 10, 1e5), last: recArr(raw.missBy?.last, 10, 1e5) },
    missN: Array.isArray(raw.missN) ? raw.missN.slice(0, 60).filter((x) => Array.isArray(x) && Number.isInteger(x[0]) && x[0] >= 0 && x[0] <= 1e7 && Number.isInteger(x[1]) && x[1] >= 0 && x[1] <= 1e5).map((x) => [x[0], x[1]]) : [],
    missT: recArr(raw.missT, 12, 1e5),
  };
  for (const k of REC_DIG) {
    const s = raw.digits?.[k] || {};
    out.digits[k] = { shown: recIntOr0(s.shown, 1e5), solved: recIntOr0(s.solved, 1e5), missed: recIntOr0(s.missed, 1e5), ms: recIntOr0(s.ms, 1e10) };
  }
  for (const k of REC_PROPS) {
    const s = raw.props?.[k] || {};
    out.props[k] = { shown: recIntOr0(s.shown, 1e5), solved: recIntOr0(s.solved, 1e5), missed: recIntOr0(s.missed, 1e5) };
  }
  for (const k of REC_FACT) {
    const s = raw.factors?.[k] || {};
    out.factors[k] = { shown: recIntOr0(s.shown, 1e5), solved: recIntOr0(s.solved, 1e5), missed: recIntOr0(s.missed, 1e5) };
  }
  const str = JSON.stringify(out);
  return enc.encode(str).length <= REC_SUMMARY_BYTES ? out : null;
}

// 分析で使う割合(分母0は null)
const recRate = (a, b) => (b > 0 ? Math.round((a / b) * 1000) / 10 : null);
const recAcc = (acc, s) => {
  for (const k of ['shown', 'solved', 'missed']) acc[k] = (acc[k] || 0) + (s[k] || 0);
  return acc;
};

// ---- 記録の追加 ----
async function recAdd(body, env, uid) {
  const id = String(body?.play?.id ?? '');
  const lvRaw = recInt(body?.play?.level, 1, 15);
  const level = lvRaw !== null && (lvRaw <= 5 || lvRaw >= 11) ? lvRaw : null; // 1〜5: 通常 / 11〜15: サバイバル(ハート表示)
  const gauge = recInt(body?.play?.gauge, 0, 1);
  const score = recInt(body?.play?.score, 0, 5e6);
  const dur = recInt(body?.play?.dur, 0, 600000);
  if (!REC_UUID.test(id) || level === null || gauge === null || score === null || dur === null) return [400, { error: 'bad_request' }];

  const summary = recSanitize(body?.play?.summary);
  if (!summary) return [400, { error: 'bad_summary' }];

  // 件数制限(連打・自動送信のやりすぎ対策)
  const recent = await env.DB.prepare('SELECT COUNT(*) AS c FROM play_records WHERE uid=? AND ts>?').bind(uid, Date.now() - 60000).first();
  if (recent.c >= REC_PER_MIN) return [429, { error: 'rate' }];

  // 端末の時刻は信用しすぎない: 未来・7日より前は受付時刻にする
  const now = Date.now();
  const given = recInt(body?.play?.playedAt, 0, 8.64e15);
  const ts = given && given <= now + 60000 && given >= now - 7 * REC_DAY_MS ? given : now;

  const r = await env.DB.prepare('INSERT OR IGNORE INTO play_records (uid,id,ts,level,gauge,score,dur,summary) VALUES (?,?,?,?,?,?,?,?)')
    .bind(uid, id, ts, level, gauge, score, dur, JSON.stringify(summary)).run();
  return [200, { ok: true, duplicate: r.meta.changes === 0 }];
}

// ---- 記録の一覧(新しい順) ----
async function recList(body, env, uid) {
  const limit = recInt(body?.limit, 1, REC_LIST_MAX) ?? 20;
  const before = recInt(body?.before, 0, 8.64e15) ?? Number.MAX_SAFE_INTEGER;
  const { results } = await env.DB.prepare(
    'SELECT id,ts,level,gauge,score,dur,summary FROM play_records WHERE uid=? AND ts<? ORDER BY ts DESC LIMIT ?'
  ).bind(uid, before, limit).all();
  const plays = results.map((r) => {
    const s = JSON.parse(r.summary);
    return { id: r.id, ts: r.ts, level: r.level, gauge: r.gauge, score: r.score, dur: r.dur,
      shown: s.shown, solved: s.solved, misses: s.misses, maxCombo: s.maxCombo, bestSingle: s.bestSingle, ext: s.ext?.count ?? 0 };
  });
  return [200, { plays, next: plays.length === limit ? plays[plays.length - 1].ts : null }];
}

// ---- 1プレイの詳細(サマリーそのまま) ----
async function recDetail(body, env, uid) {
  const id = String(body?.id ?? '');
  if (!REC_UUID.test(id)) return [400, { error: 'bad_request' }];
  const r = await env.DB.prepare('SELECT id,ts,level,gauge,score,dur,summary FROM play_records WHERE uid=? AND id=?').bind(uid, id).first();
  if (!r) return [404, { error: 'not_found' }];
  return [200, { id: r.id, ts: r.ts, level: r.level, gauge: r.gauge, score: r.score, dur: r.dur, summary: JSON.parse(r.summary) }];
}

// ---- 削除(1件 / 全件) ----
async function recDelete(body, env, uid) {
  if (body?.all === true) {
    await env.DB.prepare('DELETE FROM play_records WHERE uid=?').bind(uid).run();
    return [200, { ok: true }];
  }
  const id = String(body?.id ?? '');
  if (!REC_UUID.test(id)) return [400, { error: 'bad_request' }];
  await env.DB.prepare('DELETE FROM play_records WHERE uid=? AND id=?').bind(uid, id).run();
  return [200, { ok: true }];
}

// ---- 分析: 直近 REC_ANALYSIS_N 件のサマリーを集計 ----
async function recAnalysis(env, uid) {
  const { results } = await env.DB.prepare(
    'SELECT ts,level,gauge,score,dur,summary FROM play_records WHERE uid=? ORDER BY ts DESC LIMIT ?'
  ).bind(uid, REC_ANALYSIS_N).all();
  const rows = results.slice().reverse(); // 古い順に

  const ov = { plays: rows.length, totalMs: 0, totalScore: 0, bestScore: 0, shown: 0, solved: 0, misses: 0, maxCombo: 0, noMissPlays: 0, extTotal: 0, solveMs: 0, bestSingle: 0 };
  const byLevel = [1, 2, 3, 4, 5].map((level) => ({ level, plays: 0, best: 0, sumScore: 0, shown: 0, solved: 0, misses: 0, noMiss: 0 }));
  const bySurv = [1, 2, 3, 4, 5].map((level) => ({ level, plays: 0, best: 0, sumScore: 0, shown: 0, solved: 0, misses: 0, noMiss: 0 }));
  const gauge = { on: { plays: 0, sumScore: 0, shown: 0, solved: 0, misses: 0, noMiss: 0, ext: 0 }, off: { plays: 0, sumScore: 0, shown: 0, solved: 0, misses: 0, noMiss: 0, ext: 0 } };
  const trendMap = new Map(), heatCount = Array.from({ length: 7 }, () => Array(24).fill(0)), heatSum = Array.from({ length: 7 }, () => Array(24).fill(0));
  const digits = Object.fromEntries(REC_DIG.map((k) => [k, { shown: 0, solved: 0, missed: 0, ms: 0 }]));
  const props = Object.fromEntries(REC_PROPS.map((k) => [k, { shown: 0, solved: 0, missed: 0 }]));
  const factors = Object.fromEntries(REC_FACT.map((k) => [k, { shown: 0, solved: 0, missed: 0 }]));
  const missFirst = Array(10).fill(0), missLast = Array(10).fill(0);
  const missN = new Map(), missT = Array(12).fill(0);
  const extTiers = [0, 0, 0], scoreHist = Array(10).fill(0), comboHist = Array(8).fill(0);
  const growth = [];
  let streakMax = 0, cumBest = 0;

  for (const r of rows) {
    const s = recSanitize(JSON.parse(r.summary)); // 保存時に検証済みだが、念のため通す
    if (!s) continue;
    const lv = r.level > 10 ? bySurv[r.level - 11] : byLevel[r.level - 1];
    const g = r.gauge ? gauge.on : gauge.off;
    const noMiss = s.misses === 0 ? 1 : 0;

    ov.totalMs += r.dur; ov.totalScore += r.score; ov.bestScore = Math.max(ov.bestScore, r.score);
    ov.shown += s.shown; ov.solved += s.solved; ov.misses += s.misses; ov.maxCombo = Math.max(ov.maxCombo, s.maxCombo);
    ov.noMissPlays += noMiss; ov.extTotal += s.ext.count; ov.solveMs += s.solveMs; ov.bestSingle = Math.max(ov.bestSingle, s.bestSingle);

    lv.plays++; lv.best = Math.max(lv.best, r.score); lv.sumScore += r.score;
    lv.shown += s.shown; lv.solved += s.solved; lv.misses += s.misses; lv.noMiss += noMiss;

    g.plays++; g.sumScore += r.score; g.shown += s.shown; g.solved += s.solved; g.misses += s.misses; g.noMiss += noMiss; g.ext += s.ext.count;

    const d = new Date(r.ts + 9 * 3600 * 1000); // 日本時間
    const day = d.toISOString().slice(0, 10);
    const t = trendMap.get(day) || { day, plays: 0, sumScore: 0, shown: 0, solved: 0, misses: 0 };
    t.plays++; t.sumScore += r.score; t.shown += s.shown; t.solved += s.solved; t.misses += s.misses;
    trendMap.set(day, t);
    heatCount[d.getUTCDay()][d.getUTCHours()]++; heatSum[d.getUTCDay()][d.getUTCHours()] += r.score;

    for (const k of REC_DIG) recAcc(digits[k], { shown: s.digits[k].shown, solved: s.digits[k].solved, missed: s.digits[k].missed }), digits[k].ms += s.digits[k].ms;
    for (const k of REC_PROPS) recAcc(props[k], s.props[k]);
    for (const k of REC_FACT) recAcc(factors[k], s.factors[k]);
    for (let i = 0; i < 10; i++) { missFirst[i] += s.missBy.first[i]; missLast[i] += s.missBy.last[i]; }
    for (const [n, c] of s.missN) missN.set(n, (missN.get(n) || 0) + c);
    for (let i = 0; i < 12; i++) missT[i] += s.missT[i] || 0;
    for (let i = 0; i < 3; i++) extTiers[i] += s.ext.tiers[i];
    scoreHist[Math.min(9, Math.floor(r.score / 10000))]++;
    comboHist[Math.min(7, Math.floor(s.maxCombo / 5))]++;
    streakMax = Math.max(streakMax, s.streakMax);
    cumBest = Math.max(cumBest, r.score);
    growth.push({ ts: r.ts, cumPlays: growth.length + 1, bestSoFar: cumBest });
  }

  const acc = (a) => recRate(a.solved, a.shown);
  const avg = (sum, n) => (n > 0 ? Math.round(sum / n) : null);
  const trend = [...trendMap.values()].map((t) => ({ day: t.day, plays: t.plays, avgScore: avg(t.sumScore, t.plays), accuracy: recRate(t.solved, t.shown) }));
  const heat = heatCount.map((row, dow) => row.map((n, h) => ({ n, avg: n ? Math.round(heatSum[dow][h] / n) : null })));
  const gStat = (x) => ({ plays: x.plays, avgScore: avg(x.sumScore, x.plays), accuracy: recRate(x.solved, x.shown), noMissRate: recRate(x.noMiss, x.plays), extPerPlay: x.plays ? Math.round((x.ext / x.plays) * 10) / 10 : null });

  return [200, {
    overview: {
      plays: ov.plays, totalMs: ov.totalMs, totalScore: ov.totalScore, avgScore: avg(ov.totalScore, ov.plays), bestScore: ov.bestScore, bestSingle: ov.bestSingle,
      shown: ov.shown, solved: ov.solved, misses: ov.misses, accuracy: recRate(ov.solved, ov.shown),
      avgSolveMs: avg(ov.solveMs, ov.solved), maxCombo: ov.maxCombo, maxNoMissRun: streakMax,
      noMissRate: recRate(ov.noMissPlays, ov.plays), extTotal: ov.extTotal,
    },
    bySurv: bySurv.map((l) => ({ level: l.level, plays: l.plays, best: l.best, avgScore: avg(l.sumScore, l.plays), accuracy: recRate(l.solved, l.shown), noMissRate: recRate(l.noMiss, l.plays) })),
    byLevel: byLevel.map((l) => ({ level: l.level, plays: l.plays, best: l.best, avgScore: avg(l.sumScore, l.plays), accuracy: recRate(l.solved, l.shown), noMissRate: recRate(l.noMiss, l.plays) })),
    gauge: { on: gStat(gauge.on), off: gStat(gauge.off) },
    trend,
    heat,
    digits: REC_DIG.map((k) => ({ digit: Number(k), shown: digits[k].shown, solved: digits[k].solved, missed: digits[k].missed, accuracy: acc(digits[k]), avgSolveMs: avg(digits[k].ms, digits[k].solved) })),
    props: REC_PROPS.map((k) => ({ name: k, shown: props[k].shown, solved: props[k].solved, missed: props[k].missed, accuracy: acc(props[k]) })),
    factors: REC_FACT.map((k) => ({ factor: Number(k), shown: factors[k].shown, solved: factors[k].solved, missed: factors[k].missed, accuracy: acc(factors[k]) })),
    missBy: { first: missFirst, last: missLast },
    missTop: [...missN].sort((a, b) => b[1] - a[1]).slice(0, 10).map(([n, c]) => ({ n, c })),
    missTime: missT,
    extension: { total: ov.extTotal, perPlay: ov.plays ? Math.round((ov.extTotal / ov.plays) * 10) / 10 : null, tiers: extTiers },
    scoreHist: scoreHist.map((n, i) => ({ from: i * 10000, to: i === 9 ? null : (i + 1) * 10000 - 1, count: n })),
    comboHist: comboHist.map((n, i) => ({ from: i * 5, to: i === 7 ? null : i * 5 + 4, count: n })),
    growth,
  }];
}

// ===================== RANKED BATTLE(ランクマッチ) 共通処理 =====================
// ランク: 0 EUCLID / 1 FERMAT / 2 EULER / 3 GAUSS / 4 RIEMANN。降格なし。閾値を超えたら繰り越して昇格。
// ランク情報はログインアカウント(uid)に紐づく。ラウンドの進行・採点・切断判定はすべてサーバーが決める。
const RK_TH = [500, 1000, 5000, 10000];
const RK_BASE = 47;
const RK_LEAD = 7000;          // 対戦成立 → 1ラウンド目のカウントダウン開始まで(対戦前の画面を約7秒表示)
const RK_GAP = 9000;           // ラウンド決着 → 次ラウンドのカウントダウン開始まで(提出後〜結果画面表示の約1.5秒を含めて、結果画面を約7秒見せる)
const RK_GRACE = 20000;        // プレイ時間(47秒)後、結果提出を待つ猶予。超えたらそのラウンドは未提出(DNF)
const RK_SEEDLEAD = 4000;      // seedはラウンド開始のこの時間前まで教えない(先読み・事前計算の防止)
const RK_STALE = 10000;        // 生存信号が途絶えて切断とみなすまでの時間
const RK_SUSPECT = 5000;       // 相手のP2P切断を検知したクライアントからの申告時の閾値
const RK_ABORT = 30000;        // 片方が一度も現れないまま経過したら無効試合(ポイント変動なし)
const RK_Q_STALE = 6000;       // 待機の生存信号(1秒おきに送る)がこれ以上途絶えたら待機をやめたものとみなす
const RK_WAIT_ANY = 20000;     // これ以上待つと、ランクが違う相手とも対戦する
const RK_WAIT_REPEAT = 45000;  // これ以上待つと、直近に対戦した相手(または上限回数に達した相手)とも対戦する(ただしポイント変動なし)
const RK_REPEAT_GAP = 15 * 60 * 1000; // 同じ相手との再戦は、他に相手がいる限りこの時間あける
const RK_PAIR_MAX = 3, RK_PAIR_WINDOW = 24 * 3600 * 1000; // 同じ2人の対戦でポイントが動くのは24時間に3回まで(馴れ合い・ポイント稼ぎ対策)
const RK_ACTIVE = 10 * 60 * 1000;
const RK_PLAYOFF = 2800;       // クライアントの READY後 3-2-1-START(0.7秒×4)。実際のプレイ開始 = ラウンド開始時刻 + これ
const RK_SAMEIP_UNRATED = false; // true にすると、同じIPの2人の対戦はポイント変動なし(自作自演対策)。家族・同じWi-Fiの人同士もレート対象外になる
const RK_MIN_AGE = 5 * 60 * 1000; // 作成から5分未満のアカウントが絡む対戦はポイント変動なし(使い捨てアカウント対策)
// 操作ログの人間らしさチェック(Bot・自動操作対策)。しきい値を超えたラウンドは0点+rk_roundsにflagを記録
const RK_BOT = { MIN_N: 30, MEAN_MIN: 70, SD_MIN: 6, FLOOR_MAX: 0.6 };
const rkMult = s => (s >= 2 ? 1 + 0.5 * (s - 1) : 1); // 2連勝で×1.5、3連勝で×2 …
async function rkPlayer(env, uid) {
  const r = await env.DB.prepare('SELECT grade,pts,streak FROM rk_users WHERE uid=?').bind(uid).first();
  return r ? { grade: r.grade, pts: r.pts, streak: r.streak } : { grade: 0, pts: 0, streak: 0 };
}
// winner: 勝者のuid / null(引き分け・無効試合)。finalized のUPDATEで一度だけ実行される
// ポイント反映(両者のrk_users+da/db)は1つのbatch(=トランザクション)でまとめて書く
async function rkFinalize(env, g, winner, reason) {
  const lock = await env.DB.prepare('UPDATE rk_games SET finalized=1, winner=?, reason=? WHERE id=? AND finalized=0').bind(winner, reason, g.id).run();
  if (!lock.meta.changes) return;
  const delta = { [g.a]: 0, [g.b]: 0 }, stmts = [];
  if (winner !== null && reason !== 'abort' && g.rated === 1) {
    for (const uid of [g.a, g.b]) {
      let { grade, pts, streak } = await rkPlayer(env, uid);
      if (uid === winner) { streak += 1; delta[uid] = Math.round(RK_BASE * rkMult(streak)); }
      else { streak = 0; delta[uid] = -RK_BASE; }
      pts += delta[uid];
      while (grade < 4 && pts >= RK_TH[grade]) { pts -= RK_TH[grade]; grade++; }
      if (grade < 4 && pts < 0) pts = 0; // RIEMANN以外は0未満にしない。RIEMANNはレート制(マイナス可)
      stmts.push(env.DB.prepare(
        'INSERT INTO rk_users (uid,grade,pts,streak) VALUES (?,?,?,?) ON CONFLICT(uid) DO UPDATE SET grade=excluded.grade, pts=excluded.pts, streak=excluded.streak'
      ).bind(uid, grade, pts, streak));
    }
  }
  stmts.push(env.DB.prepare('UPDATE rk_games SET da=?, db=? WHERE id=?').bind(delta[g.a], delta[g.b], g.id));
  await env.DB.batch(stmts);
}
// 操作ログの統計から自動操作を検出する。異常なら理由の文字列、問題なければ null。(replay が通った ops だけを渡す)
function rkAnalyze(ops) {
  if (ops.length < RK_BOT.MIN_N) return null;
  const g = [];
  for (let i = 1; i < ops.length; i++) g.push(ops[i][2] - ops[i - 1][2]);
  const mean = g.reduce((x, y) => x + y, 0) / g.length;
  const sd = Math.sqrt(g.reduce((x, y) => x + (y - mean) ** 2, 0) / g.length);
  const floor = g.filter(x => x <= PLAY_GAP + 6).length / g.length;
  if (mean < RK_BOT.MEAN_MIN) return 'fast';       // 人間には不可能な平均速度
  if (sd < RK_BOT.SD_MIN) return 'uniform';        // 間隔が機械的に一定
  if (floor > RK_BOT.FLOOR_MAX) return 'floor';    // 最小間隔(60ms)に張り付いた操作が大半
  return null;
}
// ログインIDに紐づく表示名。登録名(users.data.name)がIDと大文字小文字・全角半角しか違わない場合のみ採用。それ以外はID(他人の名前の騙りを防ぐ)
async function rkDisplay(env, uid) {
  try {
    const r = await env.DB.prepare("SELECT json_extract(data,'$.name') AS n FROM users WHERE id=?").bind(uid).first();
    if (r && r.n) { const n = cleanName(r.n); if (normId(n) === uid) return n; }
  } catch (e) {}
  return cleanName(uid);
}
// 表示用: アカウントに同期済みの最高到達(CPU47=towerBest / NO MISS=nmBest)
async function rkTitles(env, uid) {
  try {
    const r = await env.DB.prepare("SELECT json_extract(data,'$.nmBest') AS nm, json_extract(data,'$.towerBest') AS tw FROM users WHERE id=?").bind(uid).first();
    return { nm: Math.min(26, (r && r.nm) | 0), tw: Math.min(47, (r && r.tw) | 0) };
  } catch (e) { return { nm: 0, tw: 0 }; }
}
// ラウンドの進行表をサーバー時刻だけから導く(両者提出 or 期限切れで決着 → 次ラウンドは決着+RK_GAP後に開始)
function rkTimeline(g, runs, now) {
  const starts = [g.created + RK_LEAD], rounds = [];
  let cur = null;
  for (let i = 0; i < 3; i++) {
    const ra = runs.find(x => x.round === i && x.uid === g.a), rb = runs.find(x => x.round === i && x.uid === g.b);
    const deadline = starts[i] + RK_PLAYOFF + DUR + 3600000 + RK_GRACE;
    let done = null;
    if (ra && rb) done = Math.max(ra.ts, rb.ts);
    else if (now > deadline) done = deadline;
    let a = ra ? ra.score : null, b = rb ? rb.score : null;
    if (done !== null) { if (a === null) a = -1; if (b === null) b = -1; } // 未提出は -1(DNF) = 提出した側が必ず勝つ
    const win = done === null ? null : a > b ? 'a' : b > a ? 'b' : 'd';
    rounds.push({ a, b, done, win });
    if (done === null) { cur = i; break; }
    if (i < 2) starts.push(done + RK_GAP);
  }
  return { starts, rounds, cur };
}
async function rkEval(env, g, now, suspect) {
  const { results } = await env.DB.prepare('SELECT round,uid,score,ts FROM rk_rounds WHERE game=?').bind(g.id).all();
  const tl = rkTimeline(g, results, now);
  if (!g.finalized) {
    const wa = tl.rounds.filter(r => r.win === 'a').length, wb = tl.rounds.filter(r => r.win === 'b').length;
    let fin = null;
    if (wa >= 2) fin = [g.a, 'normal'];
    else if (wb >= 2) fin = [g.b, 'normal'];
    else if (tl.cur === null) fin = [null, 'normal'];
    if (!fin) { // 切断の判定: 生存信号(state取得のたびに更新)が途切れた側が負け
      const th = suspect ? RK_SUSPECT : RK_STALE;
      const gone = s => s !== null && now - s > th;
      const never = s => s === null && now - g.created > RK_ABORT;
      if (never(g.seen_a) || never(g.seen_b)) fin = [null, 'abort'];
      else if (gone(g.seen_a) && gone(g.seen_b)) fin = [null, 'abort'];
      else if (gone(g.seen_a)) fin = [g.b, 'dc'];
      else if (gone(g.seen_b)) fin = [g.a, 'dc'];
    }
    if (fin) { await rkFinalize(env, g, fin[0], fin[1]); g = await env.DB.prepare('SELECT * FROM rk_games WHERE id=?').bind(g.id).first(); }
  }
  return { g, tl };
}

export default {
  async fetch(req, env) {
    const url = new URL(req.url);
    if (!url.pathname.startsWith('/api/')) return new Response("PRIME API is running", { headers: { "Content-Type": "text/plain; charset=utf-8", ...CORS } });
    if (req.method === 'OPTIONS') return new Response(null, { status: 204, headers: CORS }); // 別サイト(GitHub Pages等)からの利用用

    // ---- 認証API ----
    if (url.pathname.startsWith('/api/auth/') && req.method === 'POST') {
      const body = await req.json().catch(() => null);
      const [status, obj] = await handleAuth(url.pathname.slice('/api/auth/'.length), body, env);
      return json(obj, status);
    }

    try {
      // ---- バージョン確認(クライアントが古いHTMLかどうかの判定用) ----
      if (url.pathname === '/api/ver' && req.method === 'GET') return json({ ver: VER }, 200, { 'Cache-Control': 'no-store' });

      // ---- ゲーム開始: セッションとseedを発行 ----
      // 記録コード = level + (フィーバー?10:0) + (ゲージON?20:0)。gauge===1 のときだけゲージONとして保存する(指定なしは既存の記録と同じくOFF扱い)
      if (url.pathname === '/api/start' && req.method === 'POST') {
        const { level, gauge, survival } = await req.json();
        if (!Number.isInteger(level) || level < 1 || level > 5) return json({ error: 'level' }, 400);
        const code = survival === 1 ? 50 + level : level + (gauge === 1 ? 20 : 0);
        const id = crypto.randomUUID();
        const seed = crypto.getRandomValues(new Uint32Array(1))[0];
        await env.DB.prepare('INSERT INTO sessions (id,level,seed,created) VALUES (?,?,?,?)')
          .bind(id, code, seed, Date.now()).run();
        return json({ id, seed });
      }

      // ---- スコア送信: 操作ログ(ミス含む)をサーバーで再生して検証・採点 ----
      if (url.pathname === '/api/submit' && req.method === 'POST') {
        const { id, name, ops } = await req.json();
        const s = await env.DB.prepare('SELECT level,seed,created,used FROM sessions WHERE id=?').bind(String(id)).first();
        if (!s || s.used) return json({ error: 'session' }, 400);

        const { level: lv, gauge, surv, hp } = decodeCode(s.level);
        const r = surv ? replaySurv(s.seed >>> 0, ops, hp) : replay(s.seed >>> 0, lv, ops, gauge);
        if (!r || (!surv && r.score <= 0)) return json({ error: 'invalid' }, 400);
        const now = Date.now();
        if (r.lastT > now - s.created + 1000) return json({ error: 'time' }, 400); // 実時間より先の操作は不正
        if (now - s.created > (surv ? 2 * 60 * 60 * 1000 : 15 * 60 * 1000)) return json({ error: 'expired' }, 400);

        // 二重送信防止(原子的に使用済みにする)
        const u = await env.DB.prepare('UPDATE sessions SET used=1 WHERE id=? AND used=0').bind(String(id)).run();
        if (!u.meta.changes) return json({ error: 'session' }, 400);

        // scores.level には記録コード(1〜35)を保存する。ゲージON/OFFのボードは自動的に分かれる
        // サバイバルは生存時間(ms・スコアボーナス込み)で順位付け、それ以外はスコア
        const val = surv ? r.total : r.score;
        const ins = await env.DB.prepare('INSERT INTO scores (sid,level,name,score,ts) VALUES (?,?,?,?,?)')
          .bind(String(id), s.level, cleanName(name), val, now).run();
        const rk = await env.DB.prepare('SELECT COUNT(*) AS c FROM scores WHERE level=? AND score>?')
          .bind(s.level, val).first();
        return json({ id: ins.meta.last_row_id, rank: rk.c + 1, score: r.score, value: val });
      }

      // ---- WORLD TOP 100 ----
      // g=off は既存の記録(コード 1〜5 = ゲージOFF)、それ以外はゲージONの記録(コード 21〜25)を返す
      if (url.pathname === '/api/top' && req.method === 'GET') {
        let code;
        if (url.searchParams.get('mode') === 'surv') {
          const level = parseInt(url.searchParams.get('level'), 10);
          if (!(level >= 1 && level <= 5)) return json({ error: 'level' }, 400);
          code = 50 + level; // サバイバル(レベル別・生存時間順)
        } else {
          const level = parseInt(url.searchParams.get('level'), 10);
          if (!(level >= 1 && level <= 5)) return json({ error: 'level' }, 400);
          code = level + (url.searchParams.get('g') === 'off' ? 0 : 20);
        }
        const { results } = await env.DB.prepare(
          'SELECT id,name,score,ts FROM scores WHERE level=? ORDER BY score DESC, ts ASC LIMIT 100'
        ).bind(code).all();
        return json(results, 200, { 'Cache-Control': 'public, max-age=10' });
      }

      // ---- 全プレイヤーのランク表(NO MISS / CPU47 の最高到達) ----
      // ランキング表示で、他プレイヤーの下線・ランク文字に使う。users.data に同期済みの nmBest / towerBest を返す
      if (url.pathname === '/api/ranks' && req.method === 'GET') {
        const { results } = await env.DB.prepare(
          "SELECT id, json_extract(data,'$.nmBest') AS nm, json_extract(data,'$.towerBest') AS tw FROM users WHERE data IS NOT NULL AND (json_extract(data,'$.nmBest')>0 OR json_extract(data,'$.towerBest')>0) LIMIT 2000"
        ).all();
        const m = {};
        for (const r of results) m[r.id] = { nm: Math.min(26, r.nm | 0), tw: Math.min(47, r.tw | 0) };
        return json(m, 200, { 'Cache-Control': 'public, max-age=30' });
      }


      // ================= FRIENDS: 同じ数字で対戦(部屋) =================
      // 部屋 = レベル + 「ラウンド」。ホストがSTARTするたびに新しいseedのラウンドが始まり、全員が同じ数字で一斉にプレイする。
      // 1ラウンドにつき1人1回(開始から60秒以内なら遅れて参加も可)。
      // 結果一覧は「1人につきベストスコア」。WORLD TOP 100 には載らない。
      const ROOM_TTL = 24 * 3600 * 1000, ROOM_MAX = 50;
      const okCode = c => /^\d{4}$/.test(c), okCid = c => /^[0-9a-f]{8,64}$/i.test(c);

      // ---- 部屋を作る ----
      if (url.pathname === '/api/room/create' && req.method === 'POST') {
        const { level, cid } = await req.json();
        if (!Number.isInteger(level) || level < 1 || level > 5 || !okCid(String(cid ?? ''))) return json({ error: 'level' }, 400);
        const now = Date.now();
        try { await env.DB.prepare('DELETE FROM room_presence WHERE room IN (SELECT code FROM rooms WHERE created<?)').bind(now - ROOM_TTL).run(); } catch (e) {}
        await env.DB.prepare('DELETE FROM room_runs WHERE room IN (SELECT code FROM rooms WHERE created<?)').bind(now - ROOM_TTL).run();
        await env.DB.prepare('DELETE FROM rooms WHERE created<?').bind(now - ROOM_TTL).run();
        const seed = crypto.getRandomValues(new Uint32Array(1))[0];
        for (let i = 0; i < 30; i++) {
          const code = String(crypto.getRandomValues(new Uint32Array(1))[0] % 10000).padStart(4, '0');
          const r = await env.DB.prepare('INSERT OR IGNORE INTO rooms (code,level,seed,created,host,started) VALUES (?,?,?,?,?,0)')
            .bind(code, 50 + level, seed, now, String(cid)).run();
          if (r.meta.changes) return json({ code, level });
        }
        return json({ error: 'busy' }, 503);
      }

      // ---- 在室ハートビート: クライアントが数秒おきに送る。直近10秒以内に届いた端末を「入室中」とみなす ----
      if (url.pathname === '/api/room/hb' && req.method === 'POST') {
        const { code, cid } = await req.json();
        const c = String(code ?? ''), d = String(cid ?? '');
        if (!okCode(c) || !okCid(d)) return json({ error: 'bad' }, 400);
        try {
          await env.DB.prepare('INSERT INTO room_presence (room,cid,seen) VALUES (?,?,?) ON CONFLICT(room,cid) DO UPDATE SET seen=excluded.seen')
            .bind(c, d, Date.now()).run();
        } catch (e) { return json({ ok: false }); }
        return json({ ok: true });
      }

      // ---- ホストがスタート: 新ラウンド(新seed)を5秒後に開始。何度でも押せる ----
      if (url.pathname === '/api/room/start' && req.method === 'POST') {
        const { code, cid } = await req.json();
        const c = String(code ?? ''), d = String(cid ?? '');
        if (!okCode(c) || !okCid(d)) return json({ error: 'bad' }, 400);
        const at = Date.now() + 5000, seed = crypto.getRandomValues(new Uint32Array(1))[0];
        const u = await env.DB.prepare('UPDATE rooms SET started=?,seed=? WHERE code=? AND host=?').bind(at, seed, c, d).run();
        if (!u.meta.changes) return json({ error: 'start' }, 409);
        return json({ startAt: at, now: Date.now() });
      }

      // ---- 参加してプレイ開始: 1回分の挑戦権(セッション)を発行する ----
      if (url.pathname === '/api/room/join' && req.method === 'POST') {
        const { code, cid, name } = await req.json();
        const c = String(code ?? ''), d = String(cid ?? '');
        if (!okCode(c) || !okCid(d)) return json({ error: 'bad' }, 400);
        const now = Date.now();
        const rm = await env.DB.prepare('SELECT level,seed,created,started FROM rooms WHERE code=?').bind(c).first();
        if (!rm || now - rm.created > ROOM_TTL) return json({ error: 'room' }, 404);
        if (!rm.started || now > rm.started + 60000) return json({ error: 'wait' }, 425); // 開始前、または今ラウンドの参加受付(開始から60秒)が終了
        const st = await env.DB.prepare('SELECT COUNT(DISTINCT cid) AS people, SUM(cid=?) AS mine FROM room_runs WHERE room=?').bind(d, c).first();
        if (!st.mine && st.people >= ROOM_MAX) return json({ error: 'full' }, 403);
        const sid = crypto.randomUUID();
        // 1ラウンドにつき1人1回。存在チェックと挿入を1文で行い、二重参加を防ぐ
        const ins = await env.DB.prepare(
          'INSERT INTO room_runs (sid,room,cid,name,seed,round,created,used) SELECT ?,?,?,?,?,?,?,0 WHERE NOT EXISTS (SELECT 1 FROM room_runs WHERE room=? AND cid=? AND round=?)'
        ).bind(sid, c, d, cleanName(name), rm.seed >>> 0, rm.started, now, c, d, rm.started).run();
        if (!ins.meta.changes) return json({ error: 'played' }, 409);
        return json({ id: sid, level: rm.level >= 50 ? rm.level - 50 : rm.level, seed: rm.seed >>> 0 });
      }

      // ---- 部屋の状況(結果一覧 = 1人1行のベスト)。cid は他人に見せない ----
      if (url.pathname === '/api/room/info' && req.method === 'GET') {
        const c = url.searchParams.get('code') || '', d = url.searchParams.get('cid') || '';
        if (!okCode(c)) return json({ error: 'bad' }, 400);
        const rm = await env.DB.prepare('SELECT level,created,host,started FROM rooms WHERE code=?').bind(c).first();
        if (!rm || Date.now() - rm.created > ROOM_TTL) return json({ error: 'room' }, 404);
        const { results } = await env.DB.prepare(
          'SELECT name,score,ts,cid,n FROM (SELECT name,score,ts,cid,ROW_NUMBER() OVER (PARTITION BY cid ORDER BY score DESC, ts ASC) AS rn, COUNT(*) OVER (PARTITION BY cid) AS n FROM room_runs WHERE room=? AND used=1) WHERE rn=1 ORDER BY score DESC, ts ASC LIMIT 50'
        ).bind(c).all();
        const joined = await env.DB.prepare('SELECT COUNT(DISTINCT cid) AS c FROM room_runs WHERE room=?').bind(c).first();
        const inround = okCid(d) && rm.started ? await env.DB.prepare('SELECT 1 AS x FROM room_runs WHERE room=? AND cid=? AND round=?').bind(c, d, rm.started).first() : null;
        let here = null; // テーブルが無い場合でも他の機能を止めない
        try { here = (await env.DB.prepare('SELECT COUNT(*) AS c FROM room_presence WHERE room=? AND seen>?').bind(c, Date.now() - 10000).first()).c; } catch (e) {}
        return json({
          here, ver: VER, level: rm.level >= 50 ? rm.level - 50 : rm.level, now: Date.now(), startAt: rm.started || 0, host: okCid(d) && rm.host === d, inRound: !!inround, joined: joined.c,
          list: results.map(x => ({ n: x.name, s: x.score, t: x.ts, me: x.cid === d, k: x.n }))
        }, 200, { 'Cache-Control': 'no-store' });
      }

      // ---- 部屋のスコア送信: 操作ログを再生して検証・採点(WORLD には載せない) ----
      if (url.pathname === '/api/room/submit' && req.method === 'POST') {
        const { id, name, ops } = await req.json();
        const p = await env.DB.prepare(
          'SELECT p.room AS room,p.created AS created,p.used AS used,p.seed AS seed,r.level AS level FROM room_runs p JOIN rooms r ON r.code=p.room WHERE p.sid=?'
        ).bind(String(id)).first();
        if (!p || p.used) return json({ error: 'session' }, 400);
        const { level: rlv, surv, hp } = decodeCode(p.level);
        const r = surv ? replaySurv(p.seed >>> 0, ops, hp) : replay(p.seed >>> 0, rlv, ops);
        if (!r) return json({ error: 'invalid' }, 400);
        const now = Date.now();
        if (r.lastT > now - p.created + 1000) return json({ error: 'time' }, 400);
        if (now - p.created > (surv ? 2 * 60 * 60 * 1000 : 15 * 60 * 1000)) return json({ error: 'expired' }, 400);
        const score = surv ? r.total : Math.max(0, r.score);
        const u = await env.DB.prepare('UPDATE room_runs SET used=1,name=?,score=?,done=?,ts=? WHERE sid=? AND used=0')
          .bind(cleanName(name), score, r.done, now, String(id)).run();
        if (!u.meta.changes) return json({ error: 'session' }, 400);
        const rk = await env.DB.prepare('SELECT COUNT(*) AS c FROM (SELECT cid, MAX(score) AS m FROM room_runs WHERE room=? AND used=1 GROUP BY cid) WHERE m>?').bind(p.room, score).first();
        const tt = await env.DB.prepare('SELECT COUNT(DISTINCT cid) AS c FROM room_runs WHERE room=? AND used=1').bind(p.room).first();
        return json({ rank: rk.c + 1, total: tt.c, score });
      }

      // ---- 部屋の難易度変更: ホストのみ。ラウンド進行中(開始〜参加受付+プレイ時間)は 409 ----
      if (url.pathname === '/api/room/level' && req.method === 'POST') {
        const { code, cid, level } = await req.json();
        const c = String(code ?? ''), d = String(cid ?? '');
        if (!okCode(c) || !okCid(d) || !Number.isInteger(level) || level < 1 || level > 5) return json({ error: 'bad' }, 400);
        const rm = await env.DB.prepare('SELECT started FROM rooms WHERE code=? AND host=?').bind(c, d).first();
        if (!rm) return json({ error: 'host' }, 403);
        if (rm.started && Date.now() < rm.started + 60000 + DUR) return json({ error: 'round' }, 409);
        await env.DB.prepare('UPDATE rooms SET level=? WHERE code=? AND host=?').bind(50 + level, c, d).run();
        return json({ ok: true, level });
      }

      // ================= RANKED BATTLE(ランクマッチ) =================
      // すべてPOST+ログイントークン(body)。ランクはアカウント(uid)に紐づく。
      const rkAuth = async (b) => uidFromToken(env, b?.token);
      const rkGame = async (id) => (/^[0-9a-f-]{36}$/i.test(String(id ?? '')) ? env.DB.prepare('SELECT * FROM rk_games WHERE id=?').bind(String(id)).first() : null);

      // ---- 自分のランク・ポイント ----
      if (url.pathname === '/api/rk/me' && req.method === 'POST') {
        const uid = await rkAuth(await req.json().catch(() => null));
        if (!uid) return json({ error: 'auth' }, 401);
        const p = await rkPlayer(env, uid);
        return json({ name: await rkDisplay(env, uid), grade: p.grade, pts: p.pts, streak: p.streak, th: p.grade < 4 ? RK_TH[p.grade] : null }, 200, { 'Cache-Control': 'no-store' });
      }

      // ---- マッチング待機(1秒おきに呼ぶ): 対戦相手はサーバーだけが決める ----
      // クライアントが相手のIDやチケットを持ち込んで対戦を作ることはできない。
      // 呼ぶたびに待機の生存信号を更新し、相手が見つかれば対戦を作って { game } を返す。見つからなければ { game: null }
      if (url.pathname === '/api/rk/queue' && req.method === 'POST') {
        const b = await req.json().catch(() => null), uid = await rkAuth(b);
        if (!uid) return json({ error: 'auth' }, 401);
        const now = Date.now();
        // 1) 進行中の対戦があれば、新しく作らずそこへ復帰(二重対戦の防止)。放置された対戦はここで判定して片付ける
        const act = await env.DB.prepare('SELECT * FROM rk_games WHERE finalized=0 AND created>? AND (a=? OR b=?) ORDER BY created DESC LIMIT 1').bind(now - RK_ACTIVE, uid, uid).first();
        if (act) {
          const ev = await rkEval(env, act, now, false);
          if (!ev.g.finalized) { await env.DB.prepare('DELETE FROM rk_queue WHERE uid=?').bind(uid).run(); return json({ game: ev.g.id }); }
        }
        // 2) 他の人に見つけてもらって対戦が作られていれば、それを受け取る
        let q = await env.DB.prepare('SELECT * FROM rk_queue WHERE uid=?').bind(uid).first();
        if (q && q.game) { await env.DB.prepare('DELETE FROM rk_queue WHERE uid=?').bind(uid).run(); return json({ game: q.game }); }
        // 3) 待機の登録・更新(ランクとIPはサーバーが決める)
        const ip = (await sha256hex('rk-ip:' + (req.headers.get('CF-Connecting-IP') || ''))).slice(0, 16);
        let since = now, grade = 0;
        if (q && now - q.seen <= RK_Q_STALE) { since = q.since; grade = q.grade; await env.DB.prepare('UPDATE rk_queue SET seen=?, ip=? WHERE uid=? AND game IS NULL').bind(now, ip, uid).run(); }
        else { grade = (await rkPlayer(env, uid)).grade; await env.DB.prepare('INSERT OR REPLACE INTO rk_queue (uid,name,grade,ip,since,seen,game) VALUES (?,?,?,?,?,?,NULL)').bind(uid, await rkDisplay(env, uid), grade, ip, now, now).run(); }
        // 4) 相手を探す。同時に2人が互いを見つけて二重に作らないよう、IDが小さい側だけが対戦を作る(もう一方は次の呼び出しで受け取る)
        const waiting = (await env.DB.prepare('SELECT COUNT(*) AS c FROM rk_queue WHERE game IS NULL AND seen>?').bind(now - RK_Q_STALE).first()).c;
        const { results: cands } = await env.DB.prepare('SELECT * FROM rk_queue WHERE uid>? AND game IS NULL AND seen>? ORDER BY since ASC LIMIT 30').bind(uid, now - RK_Q_STALE).all();
        if (!cands.length) return json({ game: null, waiting });
        const { results: hist } = await env.DB.prepare("SELECT a,b,created FROM rk_games WHERE created>? AND (a=? OR b=?) AND (reason IS NULL OR reason!='abort')").bind(now - RK_PAIR_WINDOW, uid, uid).all();
        for (const c of cands) {
          const waited = now - Math.min(since, c.since);
          const sameIp = !!(c.ip && c.ip === ip);
          let rated = 1;
          if (sameIp && RK_SAMEIP_UNRATED) rated = 0;
          try {
            const ages = await env.DB.prepare('SELECT created_at FROM users WHERE id IN (?,?)').bind(uid, c.uid).all();
            if (ages.results.some(u => now - u.created_at < RK_MIN_AGE)) rated = 0;
          } catch (e) {}
          const levels = [1, 3, 5];
          for (let i = 2; i > 0; i--) { const j = crypto.getRandomValues(new Uint32Array(1))[0] % (i + 1); [levels[i], levels[j]] = [levels[j], levels[i]]; }
          const seeds = [0, 1, 2].map(() => crypto.getRandomValues(new Uint32Array(1))[0]);
          const id = crypto.randomUUID();
          await env.DB.prepare('INSERT INTO rk_games (id,a,b,na,nb,levels,seeds,created,finalized,rated) VALUES (?,?,?,?,?,?,?,?,0,?)')
            .bind(id, uid, c.uid, await rkDisplay(env, uid), c.name, JSON.stringify(levels), JSON.stringify(seeds), now, rated).run();
          // 相手と自分の待機を「この対戦に割り当て済み」にする。どちらかが他の人に先に取られていたら取り消す
          const c1 = await env.DB.prepare('UPDATE rk_queue SET game=? WHERE uid=? AND game IS NULL').bind(id, c.uid).run();
          if (!c1.meta.changes) { await env.DB.prepare('DELETE FROM rk_games WHERE id=?').bind(id).run(); continue; }
          const c2 = await env.DB.prepare('UPDATE rk_queue SET game=? WHERE uid=? AND game IS NULL').bind(id, uid).run();
          if (!c2.meta.changes) {
            await env.DB.batch([env.DB.prepare('UPDATE rk_queue SET game=NULL WHERE uid=? AND game=?').bind(c.uid, id), env.DB.prepare('DELETE FROM rk_games WHERE id=?').bind(id)]);
            return json({ game: null, waiting });
          }
          await env.DB.prepare('DELETE FROM rk_queue WHERE uid=?').bind(uid).run();
          return json({ game: id });
        }
        return json({ game: null, waiting });
      }

      // ---- マッチング待機のキャンセル。すでに相手が割り当てられていて、1ラウンド目の開始前なら、その対戦は無効(ポイント変動なし) ----
      if (url.pathname === '/api/rk/dequeue' && req.method === 'POST') {
        const b = await req.json().catch(() => null), uid = await rkAuth(b);
        if (!uid) return json({ error: 'auth' }, 401);
        const q = await env.DB.prepare('SELECT game FROM rk_queue WHERE uid=?').bind(uid).first();
        await env.DB.prepare('DELETE FROM rk_queue WHERE uid=?').bind(uid).run();
        if (q && q.game) {
          const g = await rkGame(q.game);
          if (g && !g.finalized && Date.now() < g.created + RK_LEAD) await rkFinalize(env, g, null, 'abort');
        }
        return json({ ok: true });
      }

      // ---- 対戦状況(生存信号を兼ねる)。クライアントは1〜2秒おきに呼ぶ。ラウンドの開始時刻・勝敗・切断判定はここで確定する ----
      if (url.pathname === '/api/rk/state' && req.method === 'POST') {
        const b = await req.json().catch(() => null), uid = await rkAuth(b);
        if (!uid) return json({ error: 'auth' }, 401);
        let g = await rkGame(b.game);
        if (!g || (uid !== g.a && uid !== g.b)) return json({ error: 'game' }, 404);
        const now = Date.now(), side = uid === g.a ? 'a' : 'b', other = side === 'a' ? 'b' : 'a';
        if (!g.finalized && (g['seen_' + side] == null || now - g['seen_' + side] >= 1000)) { // 書き込みは1秒に1回まで(高頻度ポーリングでもD1の書き込みを抑える)
          await env.DB.prepare(side === 'a' ? 'UPDATE rk_games SET seen_a=? WHERE id=?' : 'UPDATE rk_games SET seen_b=? WHERE id=?').bind(now, g.id).run();
          g['seen_' + side] = now;
        }
        const ev = await rkEval(env, g, now, !!b.dc);
        g = ev.g;
        const tl = ev.tl, levels = JSON.parse(g.levels), seeds = JSON.parse(g.seeds);
        const rounds = [0, 1, 2].map(i => {
          const r = tl.rounds[i];
          if (!r) return { level: levels[i], me: null, opp: null, win: null };
          const mine = r[side], theirs = r[other];
          if (r.done === null) return { level: levels[i], me: mine, opp: null, win: null }; // 進行中: 相手のスコアは決着まで見せない
          return { level: levels[i], me: mine, opp: theirs, win: r.win === 'd' ? 'd' : r.win === side ? 'me' : 'opp' };
        });
        const wins = { me: rounds.filter(r => r.win === 'me').length, opp: rounds.filter(r => r.win === 'opp').length };
        const cur = g.finalized ? null : tl.cur;
        const played = cur !== null && tl.rounds[cur] ? tl.rounds[cur][side] !== null : false;
        const seed = cur !== null && !played && now >= tl.starts[cur] - RK_SEEDLEAD ? (seeds[cur] >>> 0) : null;
        const me = await rkPlayer(env, uid), op = await rkPlayer(env, g[other]);
        const tm = await rkTitles(env, uid), to = await rkTitles(env, g[other]);
        // 相手のプレイ中スコア(表示専用・自己申告。勝敗の判定には一切使わない)。P2Pが切れているときの中継
        let live = null;
        if (cur !== null && !g.finalized) {
          try {
            const lv = await env.DB.prepare('SELECT round,score,ts FROM rk_live WHERE game=? AND uid=?').bind(g.id, g[other]).first();
            if (lv && lv.round === cur && now - lv.ts < 5000) live = { r: lv.round, s: lv.score };
          } catch (e) {}
        }
        return json({
          now, side, cur, live, startAt: cur !== null ? tl.starts[cur] : null, seed, played, levels, rounds, wins,
          final: g.finalized ? (g.winner === null ? 'draw' : g.winner === uid ? 'win' : 'lose') : null,
          reason: g.finalized ? g.reason : null, rated: g.rated === 1,
          delta: g.finalized ? (side === 'a' ? g.da : g.db) : null,
          me: { grade: me.grade, pts: me.pts, streak: me.streak, name: side === 'a' ? g.na : g.nb, nm: tm.nm, tw: tm.tw },
          opp: { grade: op.grade, name: side === 'a' ? g.nb : g.na, nm: to.nm, tw: to.tw },
        }, 200, { 'Cache-Control': 'no-store' });
      }

      // ---- ラウンドの提出: サーバーが操作ログを再生して採点。時刻の整合も検証する ----
      if (url.pathname === '/api/rk/round' && req.method === 'POST') {
        const b = await req.json().catch(() => null), uid = await rkAuth(b);
        if (!uid) return json({ error: 'auth' }, 401);
        let g = await rkGame(b.game);
        if (!g || (uid !== g.a && uid !== g.b)) return json({ error: 'game' }, 404);
        const now = Date.now(), round = b.round;
        if (!Number.isInteger(round) || round < 0 || round > 2) return json({ error: 'round' }, 400);
        const ev = await rkEval(env, g, now, false);
        g = ev.g;
        if (g.finalized || ev.tl.cur !== round) return json({ error: 'round' }, 409);
        const ps = ev.tl.starts[round] + RK_PLAYOFF;                               // 実際のプレイ開始(カウントダウン後)
        if (now < ps + DUR - 1500) return json({ error: 'early' }, 400);          // 47秒プレイしきる前の提出は不正
        if (now > ps + DUR + 3600000 + RK_GRACE) return json({ error: 'late' }, 400);       // 期限後は未提出(DNF)扱い
        const r = replay(JSON.parse(g.seeds)[round] >>> 0, JSON.parse(g.levels)[round], b.ops);
        if (!r) return json({ error: 'invalid' }, 400);
        if (r.lastT > now - ps + 1000) return json({ error: 'time' }, 400);      // 実時間より先の操作は不正
        const flag = rkAnalyze(b.ops);                                              // 自動操作の疑い → 0点にして理由を記録(クライアントには通常の応答を返す)
        const score = flag ? 0 : Math.max(0, r.score);
        try { await env.DB.prepare('INSERT INTO rk_rounds (game,round,uid,score,ts,flag) VALUES (?,?,?,?,?,?)').bind(g.id, round, uid, score, now, flag).run(); }
        catch (e) { return json({ error: 'played' }, 409); }
        return json({ round, score });
      }

      // ---- プレイ中スコアの中継(P2Pが切れているときだけクライアントが使う。表示専用)。サーバー側でも0.7秒に1回までに制限 ----
      if (url.pathname === '/api/rk/live' && req.method === 'POST') {
        const b = await req.json().catch(() => null), uid = await rkAuth(b);
        if (!uid) return json({ error: 'auth' }, 401);
        const g = await rkGame(b.game);
        if (!g || (uid !== g.a && uid !== g.b)) return json({ error: 'game' }, 404);
        if (g.finalized || !Number.isInteger(b.round) || b.round < 0 || b.round > 2) return json({ ok: false });
        const sc = Math.max(0, Math.min(1e7, Math.trunc(Number(b.score)) || 0)), now = Date.now();
        await env.DB.prepare(
          'INSERT INTO rk_live (game,uid,round,score,ts) VALUES (?,?,?,?,?) ON CONFLICT(game,uid) DO UPDATE SET round=excluded.round, score=excluded.score, ts=excluded.ts WHERE excluded.ts - rk_live.ts >= 700'
        ).bind(g.id, uid, b.round, sc, now).run();
        return json({ ok: true });
      }

      // ---- 離脱: 自分が棄権する(相手を負けにする報告はできない。相手の切断はサーバーの生存信号で判定) ----
      if (url.pathname === '/api/rk/forfeit' && req.method === 'POST') {
        const b = await req.json().catch(() => null), uid = await rkAuth(b);
        if (!uid) return json({ error: 'auth' }, 401);
        const g = await rkGame(b.game);
        if (!g || (uid !== g.a && uid !== g.b)) return json({ error: 'game' }, 404);
        if (!g.finalized) await rkFinalize(env, g, uid === g.a ? g.b : g.a, 'forfeit');
        return json({ ok: true });
      }

      // ---- プレイ記録(ログイン必須。ゲストは端末内のみ) ----
      if (url.pathname.startsWith('/api/rec/') && req.method === 'POST') {
        const b = await req.json().catch(() => null);
        const uid = await uidFromToken(env, b?.token);
        if (!uid) return json({ error: 'auth' }, 401, { 'Cache-Control': 'no-store' });
        const op = url.pathname.slice('/api/rec/'.length);
        const fn = { add: recAdd, list: recList, detail: recDetail, delete: recDelete }[op];
        if (op === 'analysis') { const [st, obj] = await recAnalysis(env, uid); return json(obj, st, { 'Cache-Control': 'no-store' }); }
        if (!fn) return json({ error: 'not found' }, 404);
        const [st, obj] = await fn(b, env, uid);
        return json(obj, st, { 'Cache-Control': 'no-store' });
      }

      return json({ error: 'not found' }, 404);
    } catch (e) {
      console.error('API error', url.pathname, e && e.stack ? e.stack : String(e)); // Cloudflare の Logs / wrangler tail で原因を確認できる
      return json({ error: 'server' }, 500);
    }
  }
};
