import OMAReductions.R_oeis_a225552_R1
open Bool renaming false_eq_true → j0,or_eq_true → j1
open False renaming elim → j2
open Int renaming toNat_of_nonneg → ja
open List renaming getElem_mem → jb
open Nat renaming add_mul → jh,and_le_left → ji,and_lt_two_pow → jj,and_two_pow_sub_one_of_lt_two_pow → jk,div_eq_of_lt → jl,div_lt_iff_lt_mul → jm,le_refl → jn,le_trans → jp,lt_of_le_of_lt → ju,lt_of_lt_of_le → jx,lt_pow_two_of_testBit → jy,mod_eq_of_lt → jH,mul_add → jJ,mul_assoc → jT,mul_le_mul_left → k0,mul_one → k1,mul_succ → k2,one_lt_two_pow → k6,one_mul → ka,or_lt_two_pow → kb,pow_le_pow_right → kc,pow_pos → ke,shiftRight_eq_div_pow → kg,testBit_and → kh,testBit_lt_two_pow → ki,testBit_one_eq_true_iff_self_eq_zero → kj,testBit_or → kl,testBit_shiftLeft → km,testBit_two_pow_sub_one → kn,xor_lt_two_pow → ko
open Or renaming inl → kr,inr → ks
open Prod renaming ext → kt,fst → ku,snd → kv
open Nat renaming shiftLeft_eq → jqa, mul_comm → jqc
open Bool renaming and_eq_true → jqb
open List renaming range → jqd
namespace Bn.DE
def AQ {α:Type}(x:Nat)(f:Nat→ α):α:=
 match x with
 | 0=>f 0
 | n+1=>f (n+1)
def Bd {a:Type}(x:Nat)(f:Nat→ a):AQ x f=f x:=by
 cases x <;> rfl
def AN:Nat:=8
def EH:Nat:=7
def bad:Nat:=(1<<< EH)- 1
def Er (guard _low a b:Nat):Nat:=
 AQ a fun a=>AQ b fun b=>
 AQ (((((a+guard)- b) &&& guard) >>> EH)*bad) fun takeB=>
 a ^^^ ((a ^^^ b) &&& takeB)
def shift (a:Bool)(bits x:Nat):Nat:=
 if a then x >>> bits else x<<< bits
def zp4 (b a x:Nat):Nat:=
 AQ (a*bad) fun m=>
 (x &&& m) ||| (b ^^^ m)
def smPick (guard low best reach moved:Nat):Nat:=
 AQ (best+guard-(moved &&& low)) fun d=>
 best-(d &&& (((d>>>7) &&& reach)*127))
def rays (a:Bool)(guard b:Nat):Nat→Nat→Nat→Nat→Nat
 | 0,_,_,val=>val
 | fuel+1,step,reach,val=>
 AQ val fun val=>AQ reach fun reach=>
 rays a guard b fuel (step+step) (reach &&& shift a step reach)
  (smPick guard b val reach (shift a step val))
def MH (c:Bool)(guard d e b a v:Nat):Nat:=
 zp4 d a (shift c b (rays c guard d e b a v))
def grid (guard d steps j g h f i e king:Nat):Nat:=
 AQ guard fun guard=>AQ d fun d=>
 AQ g fun g=>AQ h fun h=>
 AQ f fun f=>AQ i fun i=>
 AQ e fun e=>AQ king fun king=>
 let a:=Er guard d king (MH false guard d steps AN g e)
 let b:=Er guard d a    (MH true  guard d steps AN h e)
 let c:=Er guard d b    (MH false guard d steps j f e)
 Er guard d c (MH true guard d steps j i e)
def A9 (bits a:Nat):Nat:=
 ((1<<<(bits*a))- 1) / ((1<<< bits)- 1)
def DZ (guard a b:Nat):Nat:=
 ((((a+guard)- b) &&& guard) >>> EH)
def FJ (guard _low a b:Nat):Nat:=
 AQ a fun a=>AQ b fun b=>
 AQ (DZ guard a b*bad) fun takeA=>
 b ^^^ ((a ^^^ b) &&& takeA)
def EO (a:Int)(x:Nat):Nat:=
 if a<0 then x >>> (-a).toNat else x<<< a.toNat
def xZ (R rep x:Nat):Nat:=
 AQ x fun x=>
 let vO:=R*AN
 let a:=((1<<< vO)- 1)*rep
 (jqd R).foldl (fun acc (i:Nat)=>
 acc ||| ((((x >>> (i*vO)) &&& a)<<<((R-1-i)*vO)))) 0
def yP (R a x:Nat):Nat:=
 AQ x fun x=>
 let rep:=A9 (R*AN) R
 let b:=((1<<< AN)- 1)*rep*a
 (jqd R).foldl (fun acc (i:Nat)=>
 acc ||| ((((x >>> (i*AN)) &&& b)<<<((R-1-i)*AN)))) 0
private def zmSel (R i:Nat):Int×Nat:=
 let d:Int:=Int.ofNat i-Int.ofNat (R-1)
 let dx:=(-d).toNat
 let dy:=d.toNat
 let a:=((1<<< AN)-1)*A9 ((R+1)*AN) (R-(dx+dy))
 (d*((R-1)*AN:Nat),a<<<((dx*R+dy)*AN))
def z0w (R rep x:Nat):Nat:=
 AQ x fun x=>(jqd (2*R-1)).foldl (fun acc i=>
 let m:=zmSel R i
 acc|||EO m.1 (x&&&(m.2*rep))) 0
set_option maxHeartbeats 0 in
private def zmBank:List (Int×Nat):=eval% (jqd 41).map (zmSel 21)
private def zmOk:zmBank=(jqd 41).map (zmSel 21):=by decide+kernel
private def zm21 (rep x:Nat):Nat:=
 AQ x fun x=>zmBank.foldl (fun a m=>a|||EO m.1 (x&&&(m.2*rep))) 0
private def zmEq (rep x:Nat):zm21 rep x=z0w 21 rep x:=by
 simp only [zm21,z0w,Bd,zmOk,List.foldl_map]
def orient (R rep:Nat)(sw fx fy:Bool)(x:Nat):Nat:=
 let a:=if sw then z0w R rep x else x
 let b:=if fx then xZ R rep a else a
 if fy then yP R rep b else b
end Bn.DE
namespace Bn.Aw
open Bn.DE
private def D7 (d tail:Nat):Nat:=d+256*tail
def orFast (R rep:Nat)(sw fx fy:Bool)(x:Nat):Nat:=
 if R=21 then
 let a:=if sw then zm21 rep x else x
 let b:=if fx then xZ R rep a else a
 if fy then yP R rep b else b
 else orient R rep sw fx fy x
def orEq (R rep:Nat)(sw fx fy:Bool)(x:Nat):orFast R rep sw fx fy x=orient R rep sw fx fy x:=by
 by_cases h:R=21
 ·subst R;simp only [orFast,if_true,if_pos (rfl:(21:Nat)=21),orient,zmEq]
 ·simp only [orFast,if_neg h]
def Bk:List Nat→Nat
 | []=>0
 | x::xs=>D7 x (Bk xs)
private def ones:Nat→Nat
 | 0=>0
 | n+1=>D7 1 (ones n)
private def zp9:Nat→Nat
 | 0=>0
 | n+1=>D7 128 (zp9 n)
private def Jt (d tail:Nat)(h:d<256):
 D7 d tail % 256=d∧D7 d tail / 256=tail:=by
 simp [D7,Nat.add_mul_mod_self_left,jH h,
 Nat.add_mul_div_left _ _ (by decide:0<(256:Nat)),jl h]
private def kJ {x y a b:Nat}(e:x<256)(f:y<256):
 D7 x a &&& D7 y b=D7 (x &&& y) (a &&& b):=by
 have c:=Nat.and_mod_two_pow (a:=D7 x a) (b:=D7 y b) (n:=8)
 have d:=Nat.and_div_two_pow (a:=D7 x a) (b:=D7 y b) (n:=8)
 change (_ &&& _) % 256=_ at c
 change (_ &&& _) / 256=_ at d
 simp only [show 2^8=(256:Nat) by decide,(Jt _ _ e).1,
 (Jt _ _ f).1] at c
 simp only [show 2^8=(256:Nat) by decide,(Jt _ _ e).2,
 (Jt _ _ f).2] at d
 have g:=Nat.div_add_mod (D7 x a &&& D7 y b) 256
 unfold D7 at*
 omega
private def lX {x y a b:Nat}(e:x<256)(f:y<256):
 D7 x a ^^^ D7 y b=D7 (x ^^^ y) (a ^^^ b):=by
 have c:=Nat.xor_mod_two_pow (a:=D7 x a) (b:=D7 y b) (n:=8)
 have d:=Nat.xor_div_two_pow (a:=D7 x a) (b:=D7 y b) (n:=8)
 simp only [show 2^8=(256:Nat) by decide,(Jt _ _ e).1,
 (Jt _ _ f).1] at c
 simp only [show 2^8=(256:Nat) by decide,(Jt _ _ e).2,
 (Jt _ _ f).2] at d
 have g:=Nat.div_add_mod (D7 x a ^^^ D7 y b) 256
 unfold D7 at*
 omega
private def N7:∀ b:List Nat,
  (∀ x ∈ b,x<128)→Bk b≤zp9 b.length
 | [],_=>by decide
 | y::ys,h=>by
  have a:=h y (by simp)
  have c:=N7 ys (fun x hx=>h x (by simp [hx]))
  simp only [Bk,List.length_cons,zp9,D7]
  omega
private def qC (n:Nat):zp9 n % 128=0:=by
 cases n <;> simp [zp9,D7] <;> omega
private def dK (n:Nat):zp9 n=128*ones n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [zp9,ones,D7,ih];omega
private def nW (n:Nat):2^(8*n)=255*ones n+1:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
 rw [show 8*(n+1)=8*n+8 by omega,Nat.pow_add,ih]
 simp only [ones,D7,show (2:Nat)^8=256 by decide]
 omega
def Qr (n:Nat):A9 8 n=ones n:=by
 unfold A9
 simp only [jqa,ka,show (2:Nat)^8-1=255 by decide,nW]
 omega
private def XH (n:Nat):A9 8 n*128=zp9 n:=by
 rw [Qr,dK,jqc]
private def flag (x y:Nat):Nat:=if y≤x then 1 else 0
private def lN {x y:Nat}(e:x<128)(f:y<128):
  ((x+128-y) &&& 128) / 128=flag x y:=by
 have h:=Nat.and_div_two_pow (a:=x+128-y) (b:=128) (n:=7)
 rw [show (2:Nat)^7=128 by decide] at h
 rw [h]
 by_cases c:y≤x
 ·have d:(x+128-y)/128=1:=by omega
  simp [flag,c,d]
 ·have d:(x+128-y)/128=0:=by omega
  simp [flag,c,d]
private def e9 {x y a b n:Nat}(d:x<128)(e:y<128)
  (g:b≤zp9 n):
  DZ (zp9 (n+1)) (D7 x a) (D7 y b)=
   D7 (flag x y) (DZ (zp9 n) a b):=by
 have c:D7 x a+D7 128 (zp9 n)- D7 y b=
   D7 (x+128-y) (a+zp9 n-b):=by
  unfold D7
  omega
 unfold DZ
 rw [show zp9 (n+1)=D7 128 (zp9 n) by rfl,c,
  kJ (by omega) (by decide:(128:Nat)<256)]
 simp only [EH,kg,show (2:Nat)^7=128 by decide]
 let z:=(a+zp9 n-b) &&& zp9 n
 have i:z % 128=0:=by
  dsimp [z]
  have h:=Nat.and_mod_two_pow (a:=a+zp9 n-b) (b:=zp9 n) (n:=7)
  simpa only [show (2:Nat)^7=128 by decide,qC,Nat.and_zero] using h
 change D7 ((x+128-y) &&& 128) z /128=D7 (flag x y) (z/128)
 have f:=lN d e
 unfold D7 at*
 omega
private def kO (a b:List Nat)(h:a.length=b.length)
  (f:∀ x ∈ a,x<128)(g:∀ y ∈ b,y<128):
  DZ (zp9 a.length) (Bk a) (Bk b)=
   Bk (List.zipWith flag a b):=by
 induction a generalizing b with
 | nil=>
  cases b with
  | nil=>decide
  | cons y ys=>simp at h
 | cons x xs ih=>
  cases b with
  | nil=>simp at h
  | cons y ys=>
   have c:xs.length=ys.length:=by simpa using h
   have i:=f x (by simp)
   have j:=g y (by simp)
   have e:∀ v ∈ xs,v<128:=fun v hv=>f v (by simp [hv])
   have d:∀ v ∈ ys,v<128:=fun v hv=>g v (by simp [hv])
   simp only [List.length_cons,Bk,List.zipWith_cons_cons]
   have k:Bk ys≤zp9 xs.length:=by
    rw [c]
    exact N7 ys d
   rw [e9 i j k,ih ys c e d]
def ZB (a b:List Nat)(h:a.length=b.length)
 (c:∀ x ∈ a,x<128)(d:∀ y ∈ b,y<128):
 DZ (A9 8 a.length*128) (Bk a) (Bk b)=
  Bk (List.zipWith (fun x y=>if y≤x then 1 else 0) a b):=by
 rw [XH]
 exact kO a b h c d
private def pick (mask a b:Nat):Nat:=a ^^^ ((a ^^^ b) &&& mask)
private def tW (x a c:Nat):
 D7 x a*c=D7 (x*c) (a*c):=by
 simp only [D7,jh,jT]
private def eD {x y m a b tail:Nat}(e:x<128)(f:y<128)
  (hm:m<128):
  pick (D7 m tail) (D7 x a) (D7 y b)=
   D7 (pick m x y) (pick tail a b):=by
 unfold pick
 have c:x ^^^ y<256:=by
  exact ko (by omega:x<2^8) (by omega:y<2^8)
 have d:(x ^^^ y) &&& m<256:=jj _ (by omega:m<2^8)
 rw [lX (x:=x) (y:=y) (by omega) (by omega),
   kJ c (by omega),lX (by omega) d]
private def qM (x y:Nat):pick 0 x y=x:=by simp [pick]
private def eJ {x y:Nat}(c:x<128)(d:y<128):pick 127 x y=y:=by
 have a:x ^^^ y<2^7:=ko c d
 have b:(x ^^^ y) &&& 127=x ^^^ y:=
 jk a
 unfold pick
 rw [b,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
private def X9 (g lo a b:Nat):
 Er g lo a b=pick (DZ g a b*127) a b:=by
 simp only [Er,Bd,DZ,pick]
 rfl
private def X8 (g lo a b:Nat):
 FJ g lo a b=pick (DZ g a b*127) b a:=by
 simp only [FJ,Bd,pick]
 rw [Nat.xor_comm b a]
 rfl
private def p8 (a b:List Nat)(h:a.length=b.length)
  (m:∀ x ∈ a,x<128)(n:∀ y ∈ b,y<128):
  Er (zp9 a.length) 0 (Bk a) (Bk b)=Bk (List.zipWith min a b)∧
  FJ (zp9 a.length) 0 (Bk a) (Bk b)=Bk (List.zipWith max a b):=by
 induction a generalizing b with
 | nil=>
  cases b with
  | nil=>decide
  | cons y ys=>simp at h
 | cons x xs ih=>
  cases b with
  | nil=>simp at h
  | cons y ys=>
   have c:xs.length=ys.length:=by simpa using h
   have d:=m x (by simp)
   have e:=n y (by simp)
   have l:∀ v ∈ xs,v<128:=fun v hv=>m v (by simp [hv])
   have f:∀ v ∈ ys,v<128:=fun v hv=>n v (by simp [hv])
   have p:Bk ys≤zp9 xs.length:=by
    rw [c]
    exact N7 ys f
   obtain ⟨g,i⟩:=ih ys c l f
   have hf:flag x y*127<128:=by unfold flag;split <;> decide
   simp only [List.length_cons,Bk,List.zipWith_cons_cons,X9,X8] at*
   rw [e9 d e p,tW,eD d e hf,eD e d hf,g,i]
   by_cases j:y≤x
   ·simp [flag,j,eJ d e,eJ e d,Nat.min_eq_right,Nat.max_eq_left]
   ·have k:x≤y:=by omega
    simp [flag,j,qM,Nat.min_eq_left k,Nat.max_eq_right k]
def W2 (lo:Nat)(a b:List Nat)(h:a.length=b.length)
 (c:∀ x ∈ a,x<128)(d:∀ y ∈ b,y<128):
 Er (A9 8 a.length*128) lo (Bk a) (Bk b)=
  Bk (List.zipWith min a b)∧
 FJ (A9 8 a.length*128) lo (Bk a) (Bk b)=
  Bk (List.zipWith max a b):=by
 rw [XH]
 have e:=p8 a b h c d
 simpa only [X9,X8] using e
private def geom (base:Nat):Nat→Nat
 | 0=>0
 | k+1=>1+base*geom base k
private def nP (base n:Nat)(a:1<base):
  base^n=(base-1)*geom base n+1:=by
 induction n with
 | zero=>simp [geom]
 | succ n ih=>
  calc
   _=((base-1)*geom base n+1)*base:=by rw [Nat.pow_succ,ih]
   _=(base-1)*(base*geom base n)+base:=by
    simp only [jh,ka]
    ac_rfl
   _=(base-1)*geom base (n+1)+1:=by
    simp only [geom,jJ,k1]
    omega
private def tK (base x y:Nat):
 geom base (x+y)=geom base x+base^x*geom base y:=by
 induction x with
 | zero=>simp [geom]
 | succ x ih=>
 rw [show x+1+y=x+y+1 by omega]
 simp only [geom,ih,Nat.pow_succ,jJ]
 ac_rfl
private def tL (base a copies:Nat):
 geom base (a*copies)=geom base a*geom (base^a) copies:=by
 induction copies with
 | zero=>simp [geom]
 | succ i ih=>
 rw [show a*(i+1)=a+a*i by rw [k2,Nat.add_comm],tK,ih]
 simp only [geom,jJ,k1]
 ac_rfl
private def N9 (width n:Nat)(b:0< width):
  A9 width n=geom (2^width) n:=by
 have a:1<(2:Nat)^width:=by
  cases width with
  | zero=>omega
  | succ w=>
   rw [Nat.pow_succ]
   have:0<(2:Nat)^w:=ke (by decide)
   omega
 simp only [A9,jqa,ka,Nat.pow_mul,nP _ _ a,
  Nat.add_sub_cancel]
 exact Nat.mul_div_cancel_left _ (by omega)
def JR (width a b:Nat)(c:0< width)
 (d:0<a):
 A9 width a*A9 (width*a) b=
  A9 width (a*b):=by
 rw [N9 width a c,
  N9 (width*a) b (Nat.mul_pos c d),
  N9 width (a*b) c,Nat.pow_mul,tL]
def NZ (n:Nat):
 A9 8 n=Bk (List.replicate n 1):=by
 rw [Qr]
 induction n with
 | zero=>rfl
 | succ n ih=>rw [ones,List.replicate_succ,Bk,ih]
end Bn.Aw
namespace Bn.AY
open Bn.DE
structure Square where
 x:Nat
 y:Nat
 deriving BEq,DecidableEq,Repr
def ix (n:Nat)(p:Square):Nat:=n*p.x+p.y
def bit (n:Nat)(p:Square):Nat:=1<<<(AN*ix n p)
def z01 (n:Nat):Nat:=A9 AN (n*n)
def Yt (n:Nat)(p:Square):Bool:=p.x<n && p.y<n
def sep (p q:Square):Bool:=
 max (p.x-q.x) (q.x-p.x) > 1 || max (p.y-q.y) (q.y-p.y) > 1
def zp1 (n:Nat)(p:Square):List Square:=
 let a:List (Int×Int):=[(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]
 a.filterMap fun (dx,dy)=>
 let x:=(p.x:Int)+dx
 let y:=(p.y:Int)+dy
 if 0≤x && 0≤y && x<(n:Int) && y<(n:Int) then
  some ⟨x.toNat,y.toNat⟩ else none
def FQ (n y lo hi:Nat):Nat:=
 (A9 (n*AN) (hi-lo))<<<((n*lo+y)*AN)
def FU (n x lo hi:Nat):Nat:=
 (A9 AN (hi-lo))<<<((n*x+lo)*AN)
def attack (n:Nat)(w b:Square):Nat:=
 let a:=if w.y==b.y && w.x<b.x then w.x+1 else 0
 let c:=if w.y==b.y && b.x< w.x then w.x else n
 let d:=if w.x==b.x && w.y<b.y then w.y+1 else 0
 let e:=if w.x==b.x && b.y< w.y then w.y else n
 FQ n b.y a b.x ||| FQ n b.y (b.x+1) c |||
 FU n b.x d b.y ||| FU n b.x (b.y+1) e
def FZ (n:Nat)(w b:Square):Nat:=
 z01 n ^^^ (bit n w ||| bit n b)
def pI (n:Nat)(w b:Square):Nat:=
 if Yt n w && Yt n b && sep w b then
 FZ n w b &&& (z01 n ^^^ attack n w b)
 else 0
abbrev KJ:=Square→Square→Nat
def DG:Nat:=123
def black (n:Nat)(d:KJ)(w b:Square):Nat:=
 AQ (z01 n) fun all=>
 AQ (all*bad) fun low=>
 AQ (all<<< EH) fun guard=>
 let e:=(zp1 n b).foldl (fun (scores,offered,zAm) u=>
 if sep w u then
  AQ (all ^^^ attack n w u) fun allowed=>
  AQ (d w u &&& (allowed*bad)) fun child=>
  (FJ guard low scores child,offered ||| allowed,zAm ||| bit n u)
 else (scores,offered,zAm)) (0,0,0)
 let (prices,offered,captures):=e
 let a:=(all ^^^ offered) &&& (all ^^^ attack n w b)
 let c:=a ||| captures ||| (bit n w) ||| (bit n b)
 AQ c fun c=>
 (prices &&& (low ^^^ (c*bad))) ||| (c*DG)
def zpb (b:Bool)(a edge mask:Nat):Nat:=
 mask &&& shift b a mask &&& edge
def white (n:Nat)(d:KJ)(w b:Square):Nat:=
 AQ (z01 n) fun all=>
 AQ (all*bad) fun low=>
 AQ (all<<< EH) fun guard=>
 if !(Yt n w && Yt n b && sep w b) then all*DG else
 AQ (black n d w b) fun post=>
 AQ ((zp1 n w).foldl (fun zp8 u=>
 if sep u b then Er guard low zp8 (black n d u b) else zp8) (all*bad)) fun king=>
 AQ (FZ n w b) fun z6=>
 let f:=zpb false AN (all ^^^ FQ n 0 0 n) z6
 let g:=zpb true AN (all ^^^ FQ n (n-1) 0 n) z6
 let e:=zpb false (AN*n) (all ^^^ FU n 0 0 n) z6
 let h:=zpb true (AN*n) (all ^^^ FU n (n-1) 0 n) z6
 AQ (grid guard low (Nat.log2 n+1) (AN*n) f g e h post king) fun q=>
 let a:=DZ guard q (all*118) ||| (all ^^^ pI n w b)
 AQ a fun a=>
 AQ (low ^^^ (a*bad)) fun live=>
 let c:=(q &&& live)+all
 (c &&& live) ||| (a*DG)
def lookup (n:Nat)(a:List (Square×Square×Nat)):KJ:=
 fun w b=>match a.find? (fun (u,v,_)=>w==u && b==v) with
 | none=>z01 n*DG
 | some (_,_,v)=>v
end Bn.AY
namespace Bn.Aw
open Bn.DE
def AH (a i:Nat):Nat:=(a / 2^(8*i)) % 256
def Ao (n a:Nat):Prop:=
 a<2^(8*n)∧∀ i,i<n→AH a i<128
def Aa (n a:Nat):Prop:=
 a<2^(8*n)∧∀ i,i<n→AH a i≤1
def EK (a b i:Nat):AH (a &&& b) i=AH a i &&& AH b i:=by
 simp only [AH,Nat.and_div_two_pow,show (256:Nat)=2^8 by decide,Nat.and_mod_two_pow]
def GC (a b i:Nat):AH (a ||| b) i=AH a i ||| AH b i:=by
 simp only [AH,Nat.or_div_two_pow,show (256:Nat)=2^8 by decide,Nat.or_mod_two_pow]
def IE (a b i:Nat):AH (a ^^^ b) i=AH a i ^^^ AH b i:=by
 simp only [AH,Nat.xor_div_two_pow,show (256:Nat)=2^8 by decide,Nat.xor_mod_two_pow]
def Gd (a s i:Nat):
 AH (a >>> (8*s)) i=AH a (i+s):=by
 rw [AH,AH,kg,Nat.div_div_eq_div_mul,← Nat.pow_add,← jJ,Nat.add_comm s i]
def Kp (a s i:Nat)(h:s≤ i):
 AH (a<<<(8*s)) i=AH a (i-s):=by
 have e:8*i=8*s+8*(i-s):=by omega
 simp only [AH,← kg,e,Nat.shiftRight_add,Nat.shiftLeft_shiftRight]
private def zpc:Nat→Nat→List Nat
 | 0,_=> []
 | n+1,p=>p % 256::zpc n (p/256)
private def Ew (n p:Nat):(zpc n p).length=n:=by
 induction n generalizing p with
 | zero=>rfl
 | succ n ih=>simp [zpc,ih]
private def K7 (n p i:Nat)(hi:i<n):
 (zpc n p)[i]'(by simpa [Ew] using hi)=AH p i:=by
 induction n generalizing p i with
 | zero=>omega
 | succ n ih=>
 cases i with
 | zero=>simp [zpc,AH]
 | succ i=>
  rw [show (zpc (n+1) p)[i+1]'(by simpa [Ew] using hi)=
  (zpc n (p/256))[i]'(by simp [Ew];omega) by rfl,
  ih (p/256) i (by omega)]
  simpa [kg] using Gd p 1 i
private def Mj (n p:Nat)(h:p<2^(8*n)):
  Bk (zpc n p)=p:=by
 induction n generalizing p with
 | zero=>
  simp at h
  have:p=0:=by omega
  simp [zpc,Bk,this]
 | succ n ih=>
  have a:p/256<2^(8*n):=by
   apply (jm (by decide:0<(256:Nat))).mpr
   rw [show 256=2^8 by decide,← Nat.pow_add]
   omega
  change p%256+256*Bk (zpc n (p/256))=p
  rw [ih _ a]
  simpa [Nat.add_comm] using Nat.div_add_mod p 256
private def OT (l:List Nat)(h:∀ x ∈ l,x<256):
 Bk l<2^(8*l.length):=by
 induction l with
 | nil=>decide
 | cons x xs ih=>
 have b:=h x (by simp)
 have a:=ih (fun y hy=>h y (by simp [hy]))
 change x+256*Bk xs<2^(8*(xs.length+1))
 rw [show 8*(xs.length+1)=8*xs.length+8 by omega,Nat.pow_add,show (2:Nat)^8=256 by decide]
 omega
private def Qj (l:List Nat)(h:∀ x ∈ l,x<256)(i:Nat)(hi:i<l.length):
  AH (Bk l) i=l[i]:=by
 induction l generalizing i with
 | nil=>simp at hi
 | cons x xs ih=>
  have a:=h x (by simp)
  have b:∀ y ∈ xs,y<256:=fun y hy=>h y (by simp [hy])
  cases i with
  | zero=>
   simp only [AH,Nat.mul_zero,Nat.pow_zero,Nat.div_one,List.getElem_cons_zero]
   change (x+256*Bk xs)%256=x
   simp [Nat.add_mul_mod_self_left,jH a]
  | succ i=>
   have c:(x+256*Bk xs)/256=Bk xs:=by
    rw [Nat.add_mul_div_left _ _ (by decide:0<(256:Nat)),jl a,Nat.zero_add]
   rw [← Gd _ 1 i,kg]
   change AH ((x+256*Bk xs)/256) i=xs[i]'(by simpa using hi)
   rw [c]
   exact ih b i (by simpa using hi)
private def K6 {n p cap:Nat}
 (h:∀ i,i<n→AH p i< cap):∀ x ∈ zpc n p,x< cap:=by
 intro x b
 obtain ⟨i,hi,e⟩:=List.mem_iff_getElem.mp b
 have a:i<n:=by simpa [Ew] using hi
 rw [K7 n p i a] at e
 exact e ▸ h i a
private def Za {xs:List Nat}(h:∀ x ∈ xs,x<128):
 Ao xs.length (Bk xs):=
 ⟨OT xs (fun x hx=>by have:=h x hx;omega),
 fun i hi=>by
  rw [Qj xs (fun x hx=>by have:=h x hx;omega) i hi]
  exact h _ (jb hi)⟩
def DY (n:Nat):Nat:=A9 8 n*127
def Bj (n:Nat):Nat:=A9 8 n*128
private def l8 (xs:List Nat)(k:Nat):
 Bk xs*k=Bk (xs.map (fun x=>x*k)):=by
 induction xs with
 | nil=>simp [Bk]
 | cons x xs ih=>
 change (x+256*Bk xs)*k=x*k+256*Bk (List.map (fun x=>x*k) xs)
 rw [jh,jT,ih]
private def tO (n:Nat):DY n=Bk (List.replicate n 127):=by
 rw [DY,NZ,l8]
 simp
private def qG (n:Nat):DY n<2^(8*n):=by
 rw [tO]
 have a:∀ v ∈ List.replicate n (127:Nat),v<256:=by
  intro v b
  have c:=List.eq_of_mem_replicate b
  omega
 simpa using OT _ a
def Zb {n i:Nat}(hi:i<n):AH (DY n) i=127:=by
 rw [tO,Qj _ (by simp) i (by simpa using hi)]
 simp
def Bc {n a i:Nat}(b:Aa n a)(hi:i<n):
  a.testBit (8*i)=true↔AH a i=1:=by
 have eq:(AH a i).testBit 0=a.testBit (8*i):=by
  simp only [AH,show (256:Nat)=2^8 by decide,Nat.testBit_mod_two_pow]
  simp only [show 0<(8:Nat) by decide,decide_true,Bool.true_and,Nat.testBit_div_two_pow,Nat.zero_add]
 rw [← eq,Nat.testBit_zero,decide_eq_true_eq]
 have h:=b.2 i hi
 omega
private def lO {n g:Nat}(a:Aa n g):
  (g*127<2^(8*n))∧∀ i,i<n→AH (g*127) i=AH g i*127:=by
 have b:g*127=Bk ((zpc n g).map (fun x=>x*127)):=by
  calc
   _=Bk (zpc n g)*127:=congrArg (·*127) (Mj n g a.1).symm
   _=_:=l8 _ _
 have h:∀ x ∈ (zpc n g).map (fun x=>x*127),x<256:=by
  intro x c
  obtain ⟨v,d,rfl⟩:=List.mem_map.mp c
  have e:=K6 (n:=n) (p:=g) (cap:=2)
   (fun i hi=>by have:=a.2 i hi;omega) v d
  omega
 constructor
 ·rw [b]
  simpa [Ew] using OT _ h
 ·intro i hi
  rw [b,Qj _ h i (by simpa [Ew] using hi),
   List.getElem_map,K7 n g i hi]
def Nq {n g a:Nat}(b:Aa n g)
  (c:∀ i,i<n→AH g i=1→AH a i<128):
  Ao n (zp4 (DY n) g a)∧
  ∀ i,i<n→AH (zp4 (DY n) g a) i=
   if AH g i=1 then AH a i else 127:=by
 obtain ⟨hm,e⟩:=lO b
 have f:zp4 (DY n) g a<2^(8*n):=by
  simp only [zp4,Bd,bad,EH,show ((1:Nat)<<<7)- 1=127 by decide]
  exact kb (jj _ hm) (ko (qG n) hm)
 have eq:∀ i,i<n→AH (zp4 (DY n) g a) i=
   if AH g i=1 then AH a i else 127:=by
  intro i hi
  simp only [zp4,Bd,bad,EH,show ((1:Nat)<<<7)- 1=127 by decide]
  rw [GC,EK,IE,Zb hi,e i hi]
  by_cases d:AH g i=1
  ·have h:AH a i &&& 127=AH a i:=
    jk (n:=7) (c i hi d)
   simp [d,h]
  ·have j:AH g i=0:=by have:=b.2 i hi;omega
   simp [j]
 exact ⟨⟨f,fun i hi=>by
  rw [eq i hi]
  split
  ·exact c i hi (by assumption)
  ·decide⟩,eq⟩
def Gh {n a b:Nat}(f:Ao n a)(l:Ao n b):
  Ao n (Er (Bj n) (DY n) a b)∧
  ∀ i,i<n→AH (Er (Bj n) (DY n) a b) i=min (AH a i) (AH b i):=by
 let xs:=zpc n a
 let c:=zpc n b
 let d:=List.zipWith min xs c
 have g:xs.length=n:=Ew _ _
 have m:c.length=n:=Ew _ _
 have j:d.length=n:=by simp [d,g,m]
 have q:Bk xs=a:=Mj n a f.1
 have r:Bk c=b:=Mj n b l.1
 have k:=(W2 (DY n) xs c (g.trans m.symm)
  (K6 f.2) (K6 l.2)).1
 rw [g,q,r] at k
 change Er (Bj n) (DY n) a b=Bk d at k
 have p:∀ z ∈ d,z<128:=by
  intro z s
  obtain ⟨i,hi,e⟩:=List.mem_iff_getElem.mp s
  have h:i<n:=by simpa [j] using hi
  rw [← e]
  simp only [d,List.getElem_zipWith,xs,c,K7 n a i h,K7 n b i h]
  exact ju (Nat.min_le_left _ _) (f.2 i h)
 rw [k]
 refine ⟨by simpa [j] using Za p,?_⟩
 intro i hi
 rw [Qj _ (fun x hx=>by have:=p x hx;omega) i (by simpa [j] using hi)]
 simp only [d,List.getElem_zipWith,xs,c,K7 n a i hi,K7 n b i hi]
def Jg {n a b:Nat}(c:Aa n a)(d:Aa n b):
 Aa n (a ^^^ b):=by
 refine ⟨ko c.1 d.1,?_⟩
 intro i hi
 rw [IE]
 have h:AH a i ^^^ AH b i<2^1:=
 ko (by have:=c.2 i hi;omega) (by have:=d.2 i hi;omega)
 omega
def Db {n a b:Nat}(c:Aa n a)(d:Aa n b):
 Aa n (a ||| b):=by
 refine ⟨kb c.1 d.1,?_⟩
 intro i hi
 rw [GC]
 have h:AH a i ||| AH b i<2^1:=
 kb (by have:=c.2 i hi;omega) (by have:=d.2 i hi;omega)
 omega
def DH (R:Nat):Aa (R*R) (Bn.AY.z01 R):=by
 change Aa (R*R) (A9 8 (R*R))
 rw [NZ]
 have h:∀ x ∈ List.replicate (R*R) (1:Nat),x<256:=by
  intro x a
  have:=List.eq_of_mem_replicate a
  omega
 refine ⟨by simpa using OT _ h,?_⟩
 intro i hi
 rw [Qj _ h i (by simpa using hi),List.getElem_replicate] <;> exact jn _
private def nV (j i:Nat):AH (2^(8*j)) i=if j=i then 1 else 0:=by
 unfold AH
 by_cases h:j=i
 ·subst j
  rw [if_pos rfl,Nat.div_self (ke (by decide)),jH (by decide)]
 ·rw [if_neg h]
  by_cases b:j< i
  ·rw [jl (Nat.pow_lt_pow_right (by decide) (by omega)),Nat.zero_mod]
  ·have e:8*j=8*i+8*(j-i):=by omega
   rw [e,Nat.pow_add,Nat.mul_div_cancel_left _ (ke (by decide))]
   have a:8*(j-i)=8+8*(j-i-1):=by omega
   rw [a,Nat.pow_add,show (2:Nat)^8=256 by decide,Nat.mul_mod_right]
def GO (R:Nat)(w:Bn.AY.Square)(b:w.x<R)(c:w.y<R):
  Aa (R*R) (Bn.AY.bit R w):=by
 have a:Bn.AY.ix R w<R*R:=by
  have h:=k0 R (show w.x+1≤R by omega)
  rw [k2] at h
  unfold Bn.AY.ix
  omega
 change Aa (R*R) (1<<<(8*Bn.AY.ix R w))
 rw [jqa,ka]
 refine ⟨Nat.pow_lt_pow_right (by decide) (by omega),?_⟩
 intro i _
 rw [nV]
 split <;> decide
def NC (R:Nat)(w b:Bn.AY.Square)
 (a:w.x<R)(c:w.y<R)(d:b.x<R)(e:b.y<R):
 Aa (R*R) (Bn.AY.FZ R w b):=
 Jg (DH R) (Db (GO R w a c) (GO R b d e))
def Dt {n a b:Nat}(h:Ao n a)(j:Ao n b):
  Aa n (DZ (Bj n) a b)∧
  ∀ i,i<n→AH (DZ (Bj n) a b) i=if AH b i≤AH a i then 1 else 0:=by
 let xs:=zpc n a
 let d:=zpc n b
 let c:=List.zipWith (fun x y=>if y≤x then 1 else 0) xs d
 have f:xs.length=n:=Ew _ _
 have k:d.length=n:=Ew _ _
 have l:c.length=n:=by simp [c,f,k]
 have g:=ZB xs d (f.trans k.symm) (K6 h.2) (K6 j.2)
 rw [show Bk xs=a from Mj n a h.1,show Bk d=b from Mj n b j.1,f] at g
 change DZ (Bj n) a b=Bk c at g
 have m:∀ z ∈ c,z<256:=by
  intro z p
  obtain ⟨i,hi,e⟩:=List.mem_iff_getElem.mp p
  rw [← e]
  simp only [c,List.getElem_zipWith]
  split <;> decide
 rw [g]
 have eq:∀ i,i<n→AH (Bk c) i=if AH b i≤AH a i then 1 else 0:=by
  intro i hi
  rw [Qj _ m i (by simpa [l] using hi)]
  simp only [c,List.getElem_zipWith,xs,d,K7 n a i hi,K7 n b i hi]
 refine ⟨⟨by simpa [l] using OT _ m,?_⟩,eq⟩
 intro i hi
 rw [eq i hi]
 split <;> decide
end Bn.Aw
namespace Bn.AY
open Bn.DE
structure Frame where
 fx:Bool
 fy:Bool
 sw:Bool
def z0g (n:Nat)(fx fy:Bool)(p:Square):Square:=
 ⟨if fx then n-1-p.x else p.x,if fy then n-1-p.y else p.y⟩
def zp0 (n:Nat)(b:Square):Frame:=
 let fx:=decide (b.x > (n-1)/2)
 let fy:=decide (b.y > (n-1)/2)
 let q:=z0g n fx fy b
 ⟨fx,fy,decide (q.x<q.y)⟩
def AO (n:Nat)(f:Frame)(p:Square):Square:=
 let q:=z0g n f.fx f.fy p
 if f.sw then ⟨q.y,q.x⟩ else q
def B6 (n cap b q:Nat):Nat:=
 let top:=cap+1
 if q==0 then 0 else if q==n-1 then 2*top else
 let delta:=(q:Int)- (b:Int)
 (max (-(cap:Int)) (min cap delta)+top).toNat
def slice (a lo b:Nat):Nat:=
 (a >>> (AN*lo)) &&& ((1<<<(AN*b))-1)
def AG (n c:Nat)(b p:Square):Square:=
 ⟨B6 n c b.x p.x,B6 n c b.y p.y⟩
def BT (c:Nat)(b w:Square):Bool:=
 max (max (b.x-w.x) (w.x-b.x)) (max (b.y-w.y) (w.y-b.y))< c
def G9 (R lo hi:Nat):Nat:=
 A9 AN (R*(hi-lo))<<<(AN*R*lo)
def KV (R lo hi:Nat):Nat:=
 ((A9 AN (hi-lo)<<<(AN*lo))*A9 (AN*R) R)
def WS (R:Nat)(first:Bool)(i:Nat):Nat:=
 if first then G9 R i (i+1) else KV R i (i+1)
def z02 (n c:Nat)(b:Square):Nat:=
 let R:=2*c+3
 let a:=G9 R (B6 n c b.x 1) (B6 n c b.x (n-2)+1)
 let d:=KV R (B6 n c b.y 1) (B6 n c b.y (n-2)+1)
 (a ||| G9 R 0 1 ||| G9 R (R-1) R) &&&
 (d ||| KV R 0 1 ||| KV R (R-1) R)
def spRise (guard best reach incoming:Nat):Nat:=
 AQ (incoming+guard-best) fun d=>
 best+(d &&& (((d>>>7) &&& reach)*127))
def Ip (n c a b rep:Nat)(first:Bool)(child:Nat):Nat:=
 if a=b then child else
 let R:=2*c+3
 let up:=decide (a<b)
 let g:=if first then G9 R else KV R
 let f:=g 0 1 ||| g (R-1) R
 let e:=if up then g 1 2 else g (R-2) (R-1)
 let d:=if up then g 2 (R-1) else g 1 (R-2)
 let vO:=AN*(if first then R else 1)
 AQ child fun child=>
 AQ ((child &&& ((f ||| e)*rep*bad)) |||
 ((shift (!up) vO child) &&& (d*rep*bad))) fun zpe=>
 let h:=if up then decide (a+c+1<n-1) else decide (c+2≤a)
 if h then
 let tail:=WS R first (if up then R-2 else 1)*rep
 let all:=z01 R*rep
 spRise (all<<< EH) zpe tail child
 else zpe
def IG (n c rep:Nat)(b u:Square)(child:Nat):Nat:=
 Ip n c b.x u.x rep true (Ip n c b.y u.y rep false child)
def B3 (n:Nat)(b:Square):Nat:=
 let x:=min b.x (n-1-b.x)
 let y:=min b.y (n-1-b.y)
 8*min x y / 3+max x y
private def append (vO:Nat)(f:Square→Nat):List Square→Nat
 | []=>0
 | w::ws=>AQ (f w) fun a=>
 a ||| (append vO f ws<<< vO)
def BG (c p:Nat):Nat:=p+1-c
def FL (n c p:Nat):Nat:=min n (p+c)
private def J4 (width:Nat):List Nat→List Nat
 | a::b::more=>(a ||| (b<<< width))::J4 width more
 | tail=>tail
private def M9:Nat→Nat→List Nat→Nat
 | _,_,[]=>0
 | _,_,[a]=>a
 | 0,_,_=>0
 | fuel+1,width,a=>M9 fuel (width+width) (J4 width a)
def Fw (width:Nat)(a:List Nat):Nat:=
 M9 a.length width a
def Dv (width:Nat):List Nat→Nat
 | []=>0
 | a::more=>a ||| (Dv width more<<< width)
private def Qg (width:Nat):
 (a:List Nat)→(J4 width a).length≤a.length
 | []=>by simp [J4]
 | [_]=>by simp [J4]
 | x::y::tail=>by
  simp only [J4,List.length_cons]
  have:=Qg width tail
  omega
private def PO (width:Nat):
 (a:List Nat)→Dv (width+width) (J4 width a)=Dv width a
 | []=>by rfl
 | [x]=>by simp [J4,Dv]
 | x::y::tail=>by
  simp only [Dv,J4,PO width tail,
  Nat.shiftLeft_or_distrib,Nat.shiftLeft_add,Nat.or_assoc]
private def W8 (b width:Nat)(a:List Nat)(h:a.length≤b):
 M9 b width a=Dv width a:=by
 induction b generalizing a width with
 | zero=>cases a <;> simp_all [M9,Dv]
 | succ b ih=>
 cases a with
 | nil=>rfl
 | cons x rest=>
  cases rest with
  | nil=>simp [M9,Dv]
  | cons y tail=>
  simp only [M9]
  rw [ih (width+width) (J4 width (x::y::tail)),PO]
  simp only [J4,List.length_cons] at*
  have:=Qg width tail
  omega
def Eo (width:Nat)(a:List Nat):
 Fw width a=Dv width a:=by
 exact W8 a.length width a (jn _)
def BU (width:Nat)(f:Square→Nat)(vN:List Square):Nat:=
 Fw width (vN.map f)
structure vh where
 R:Nat
 all:Nat
 room:Nat
 y8:Nat
 keep:Nat
 yW:List (Int×Nat)
 zj:Nat
 negY:Nat
 zX:Nat
 zW:Nat
def jA (vO a x0 y0 rows all:Nat)(vN:List Square)
 (b:List (Int×Nat)→Nat):
 List (Int×Int)→List (Int×Nat)→Nat
 | [],acc=>b acc
 | (dx,dy)::more,acc=>
 let take:=fun w=>
  let u:=(w.x:Int)+dx
  let v:=(w.y:Int)+dy
  if decide ((x0:Int)≤ u∧u<x0+rows∧(y0:Int)≤v∧v<y0+a)
  then all else 0
 AQ (BU vO take vN) fun inside=>
  jA vO a x0 y0 rows all vN b more
  ((-((a:Int)*dx+dy)*vO,inside)::acc)
def aY (n c vO rows f x0 y0:Nat)(b:Square)
 (vN:List Square)(g rep room:Nat)(i:vh→Nat):Nat:=
 let R:=2*c+3
 let j:=AG n c b b
 let h:=fun w=>FZ R (AG n c b w) j
 let d:=fun w=>if sep w b then g else 0
 let e:List (Int×Int):=[(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]
 AQ (g*rep) fun all=>
 AQ (room*rep) fun everyRoom=>
 AQ (BU vO d vN*bad) fun y8=>
 AQ (BU vO (fun w=>
 d w &&& h w &&& (g ^^^ attack R (AG n c b w) j) &&& room) vN) fun keep=>
 let a:=fun (rev:Bool) (bits edge:Nat)=>
 BU vO (fun w=>zpb rev bits (g ^^^ edge) (h w)) vN
 AQ (a false AN (FQ R 0 0 R)) fun zj=>
 AQ (a true AN (FQ R (R-1) 0 R)) fun negY=>
 AQ (a false (AN*R) (FU R 0 0 R)) fun zX=>
 AQ (a true (AN*R) (FU R (R-1) 0 R)) fun zW=>
 jA vO f x0 y0 rows g vN (fun steps=>
 i ⟨R,all,everyRoom,y8,keep,steps,zj,negY,zX,zW⟩) e []
def En (g:vh)(a:Nat):Nat:=
 AQ (g.all*bad) fun low=>
 AQ (g.all<<< EH) fun head=>
 AQ ((a &&& g.y8) ||| (low ^^^ g.y8)) fun a=>
 AQ (g.yW.foldl (fun best (shift,inside)=>
 AQ best fun v=>smPick head low v inside (EO shift a)) low) fun king=>
 AQ (grid head low (Nat.log2 g.R+1) (AN*g.R) g.zj g.negY g.zX g.zW a king) fun q=>
 AQ (DZ head q (g.all*118) ||| (g.all ^^^ g.keep)) fun reject=>
 AQ ((g.all ^^^ reject)*bad) fun live=>
 let b:=(((q &&& live)+g.all) &&& live) ||| (reject*DG)
 FJ head low b (g.room*5) &&& (g.room*bad)
structure vT where
 u:Square
 legal:Nat
 delta:Int
 inputs:List (Option (Square×Square))
 sw:Bool
 fx:Bool
 fy:Bool
structure x7 where
 R:Nat
 vO:Nat
 rep:Nat
 all:Nat
 reject:Nat
 mate:Nat
 x5:Nat
 xB:List vT
def YU (n c vO h room:Nat)(b:Square)(vN:List Square)
 (e:List vT→Nat→Nat→Nat):
 List Square→List vT→Nat→Nat→Nat
 | [],acc,offered,captures=>e acc offered captures
 | u::more,acc,offered,captures=>
 let R:=2*c+3
 let i:=AG n c b u
 let a:=fun w=>
  if BT c b w && sep w u then
  room &&& (h ^^^ attack R (AG n c b w) i)
  else 0
 let d:=fun w=>if BT c b w && sep w u then bit R i else 0
 let f:=zp0 n u
 let v:=AO n f u
 let inputs:=vN.map fun w=>
  if BT c b w && sep w u then some (AO n f w,v) else none
 AQ (BU vO a vN) fun legal=>
 AQ (offered ||| legal) fun offered=>
 AQ (captures ||| BU vO d vN) fun captures=>
 let g:=⟨u,legal,(B3 n u:Int)-B3 n b,inputs,f.sw,f.fx,f.fy⟩
 YU n c vO h room b vN e more (g::acc) offered captures
def aV (n c vO d rep room:Nat)(b:Square)
 (vN:List Square)(e:x7→Nat):Nat:=
 let R:=2*c+3
 let f:=AG n c b b
 let a:=fun w=>
 if BT c b w then bit R (AG n c b w) ||| bit R f ||| (d ^^^ room)
 else d
 AQ (rep*d) fun all=>
 AQ (BU vO a vN) fun initialBad=>
 AQ (BU vO (fun w=>attack R (AG n c b w) f) vN) fun check=>
 YU n c vO d room b vN (fun xB offered captures=>
 AQ (initialBad ||| captures) fun invalid=>
 AQ (all ^^^ offered) fun yD=>
 AQ (invalid ||| (yD &&& (all ^^^ check))) fun reject=>
 AQ (yD &&& check &&& (all ^^^ invalid)) fun mate=>
 e ⟨R,vO,rep,all,reject,mate,max 4 (48-B3 n b),xB⟩)
 (zp1 n b) [] 0 0
def kM (n c:Nat)(b:Square)(g:x7)(f:KJ):Nat:=
 AQ (z01 g.R*DG) fun missing=>
 AQ (g.all*bad) fun low=>
 AQ (g.all<<< EH) fun head=>
 AQ (g.xB.foldl (fun best r=>
 let d:=r.inputs.map fun key=>
  match key with
  | none=>missing
  | some (w,b)=>f w b
 AQ (Fw g.vO d) fun rnK=>
 AQ (orient g.R g.rep r.sw r.fx r.fy rnK) fun incoming=>
 let a:=incoming ||| (DZ head 0 incoming*DG)
 AQ (IG n c g.rep b r.u a &&& (r.legal*bad)) fun next=>
 let e:=if r.delta<0 then next-r.legal*r.delta.natAbs
    else next+r.legal*r.delta.natAbs
 FJ head low best e) 0) fun best=>
 (best &&& (low ^^^ (g.reject*bad))) ||| (g.reject*DG) ||| (g.mate*g.x5)
def aW (n c:Nat)(b:Square)(a:List Square)
 (e:(KJ→Nat)→Nat):Nat:=
 let R:=2*c+3
 let vO:=AN*R*R
 let x0:=BG c b.x
 let y0:=BG c b.y
 let rows:=FL n c b.x-x0
 let d:=FL n c b.y-y0
 let vN:=(jqd rows).flatMap fun i=>
 (jqd d).map fun j=>(⟨x0+i,y0+j⟩:Square)
 AQ (A9 vO vN.length) fun rep=>
 AQ (z01 R) fun x8=>
 AQ (z02 n c b) fun room=>
 aY n c vO rows d x0 y0 b vN x8 rep room fun white=>
 aV n c vO x8 rep room b vN fun black=>
 e fun ranks=>
 AQ (kM n c b black ranks) fun post=>
 AQ (En white post) fun out=>
 BU vO (fun w=>(out >>> (((w.x-x0)*d+(w.y-y0))*vO)) &&& ((1<<< vO)-1)) a
inductive zS where
 | empty
 | node (key value:Nat) (left right:zS)
private def pW (n:Nat)(w b:Square):Nat:=
 (((b.x*n+b.y)*n+w.x)*n+w.y)
def WQ (n:Nat)(s:Square):Prop:=s.x<n∧s.y<n
def W6 (a key:Nat):zS→Nat
 | .empty=>a
 | .node q value left right=>
 if key<q then W6 a key left
 else if q<key then W6 a key right
 else value
def Xj:Nat→List (Nat×Nat)→zS
 | 0,_=> .empty
 | fuel+1,data=>
 let m:=data.length / 2
 match data.drop m with
 | []=> .empty
 | (key,value)::right=> .node key value (Xj fuel (data.take m)) (Xj fuel right)
def X4 (n c:Nat)(d:List (Square×Square×Nat)):KJ:=
 let a:=d.map fun (w,b,value)=>(pW n w b,value)
 let t:=Xj a.length a
 fun w b=>W6 (z01 (2*c+3)*DG) (pW n w b) t
def b9 (n c:Nat)(d:List (Square×Square×Nat))
 (b:Square)(a:List Square):Nat:=
 aW n c b a (fun upd=>upd (X4 n c d))
def F3 (c:Nat)(w b:Square):Nat:=
 let Q:=c+1
 let R:=2*Q+1
 let all:=z01 R
 if !(b.y==0 && decide (b.x≤ w.x∧2≤ w.y)) then all*DG else
 let g:=w.x-b.x
 let h:=w.y-2
 let y:=KV R (Q+1) (Q+2)
 let far:=fun d=>G9 R (Q+d+2) R ||| G9 R (R-1) R
 let f:=48+max 1 (max (g+g%2) (2*h))
 let i:=49+max 1 (max (g+(g+1)%2) (1+2*h))
 let a:=y &&& far (max g h)
 let e:=if g=0 then 0 else y ||| far (max g (h+1))
 let encode:=fun m v=>m*min DG v ||| ((all ^^^ m)*DG)
 Er (all<<< EH) (all*bad) (encode a f) (encode e i)
def z0i (n c:Nat)(g:List (Square×Square×Nat))
 (b:Square)(d:List Square)(a:Nat):Bool:=
 let R:=2*c+3
 let vO:=R*R*AN
 AQ (z01 R*A9 vO d.length) fun lo=>
 AQ (lo<<< EH) fun head=>
 AQ (b9 n c g b d) fun out=>
 AQ (BU vO (fun w=>F3 c w b) d) fun terminals=>
 let h:=out ||| (DZ head 0 out*DG)
 let zp8:=Er head (lo*bad) h terminals
 let e:=DZ head (118*lo) a &&& DZ head a lo
 let f:=DZ head a zp8
 e &&& f==e
end Bn.AY
namespace Bn.Aw
open Bn.DE Bn.AY
def Bv (p g:Nat)(d:Int):Nat:=
 if d<0 then p-g*d.natAbs else p+g*d.natAbs
private def U6 (x i:Nat):AH x (i+1)=AH (x/256) i:=by
 simpa [kg] using (Gd x 1 i).symm
private def dY {n x:Nat}(h:x<2^(8*(n+1))):x/256<2^(8*n):=by
 rw [show 8*(n+1)=8*n+8 by omega,Nat.pow_add] at h
 exact (jm (by decide:0<(256:Nat))).mpr h
def L6 {n p g:Nat}(d:Int)
  (hp:p<2^(8*n))(a:g<2^(8*n))
  (h:∀ i,i<n→(d<0→AH g i*d.natAbs≤AH p i)∧
   Bv (AH p i) (AH g i) d<128):
  (d<0→ g*d.natAbs≤p)∧Ao n (Bv p g d)∧
  ∀ i,i<n→AH (Bv p g d) i=Bv (AH p i) (AH g i) d:=by
 induction n generalizing p g with
 | zero=>
  simp at hp a
  simp [show p=0 by omega,show g=0 by omega,Bv,Ao]
 | succ n ih=>
  have b:=h 0 (by omega)
  simp only [AH,Nat.mul_zero,Nat.pow_zero,Nat.div_one] at b
  obtain ⟨k,c,e⟩:=ih (dY hp) (dY a)
   (fun i hi=>by simpa only [U6] using h (i+1) (by omega))
  have l:g*d.natAbs=g%256*d.natAbs+256*(g/256*d.natAbs):=by
   rw [← jT,← jh,Nat.mod_add_div]
  have m:=Nat.mod_add_div p 256
  have q:Bv p g d=Bv (p%256) (g%256) d+
    256*Bv (p/256) (g/256) d:=by
   unfold Bv
   split <;> omega
  have f:Bv p g d<2^(8*(n+1)):=by
   rw [show 8*(n+1)=8*n+8 by omega,Nat.pow_add,show (2:Nat)^8=256 by decide]
   have:=c.1
   omega
  have hf:∀ i,i<n+1→AH (Bv p g d) i=
    Bv (AH p i) (AH g i) d:=by
   intro i hi
   cases i with
   | zero=>simp only [AH,Nat.mul_zero,Nat.pow_zero,Nat.div_one];omega
   | succ i=>
    have j:Bv p g d / 256=Bv (p/256) (g/256) d:=by omega
    rw [U6,U6,U6,j,e i (by omega)]
  exact ⟨by intro;omega,⟨f,fun i hi=>by rw [hf i hi];exact (h i hi).2⟩,hf⟩
def BW {n g k:Nat}(a:Aa n g)(c:k<128):
  Ao n (g*k)∧∀ i,i<n→AH (g*k) i=AH g i*k:=by
 have h:∀ i,i<n→AH g i*k<128:=by
  intro i hi
  have b:=Nat.mul_le_mul_right k (a.2 i hi)
  rw [ka] at b
  exact ju b c
 have hn:¬ (k:Int)<0:=by omega
 have d:=L6 (p:=0) (k:Int) (ke (by decide)) a.1
  (fun i hi=>by simpa [Bv,AH,hn] using h i hi)
 simpa [Bv,AH,hn] using d
def E4 (x:Nat):Prop:=(5≤x∧x≤118)∨x=123
def SN (n g raw:Nat)(d:Int):Prop:=
 Aa n g∧-4≤d∧d≤4∧(∀ i,i<n→AH g i=1→E4 (AH raw i))∧Ao n raw
def K3 (raw g:Nat)(d:Int):Nat:=Bv (raw &&& (g*bad)) g d
def Qt {n g raw:Nat}{d:Int}(h:SN n g raw d):
  Ao n (K3 raw g d)∧
  ∀ i,i<n→
   (AH g i=0→AH (K3 raw g d) i=0)∧
   (AH g i=1→
    (AH (K3 raw g d) i:Int)=AH raw i+d∧
    0<AH (K3 raw g d) i∧
    (AH raw i=123→118<AH (K3 raw g d) i)):=by
 obtain ⟨b,l,m,hp,_⟩:=h
 obtain ⟨hm,f⟩:=BW b (show bad<128 by decide)
 let p:=raw &&& (g*bad)
 have eq:∀ i,i<n→AH p i=if AH g i=1 then AH raw i else 0:=by
  intro i hi
  rw [show AH p i=_ from EK _ _ _,f i hi]
  by_cases a:AH g i=1
  ·rw [if_pos a,a,ka]
   have:=hp i hi a
   unfold E4 at this
   exact jk (n:=7) (by omega)
  ·simp [show AH g i=0 by have:=b.2 i hi;omega]
 have j:∀ i,i<n→(d<0→AH g i*d.natAbs≤AH p i)∧
   Bv (AH p i) (AH g i) d<128:=by
  intro i hi
  rw [eq i hi]
  by_cases a:AH g i=1
  ·have:=hp i hi a
   unfold E4 at this
   simp only [a,if_true,Bv,ka]
   split <;> omega
  ·simp [show AH g i=0 by have:=b.2 i hi;omega,Bv]
 obtain ⟨_,k,e⟩:=L6 d (jj raw hm.1) b.1 j
 refine ⟨k,?_⟩
 intro i hi
 change (AH g i=0→AH (Bv p g d) i=0)∧_
 unfold K3
 rw [e i hi,eq i hi]
 constructor
 ·intro c
  simp [c,Bv]
 ·intro c
  have:=hp i hi c
  unfold E4 at this
  simp only [c,if_true,Bv,ka]
  split <;> omega
def U9 {n a b:Nat}(c:Ao n a)(d:Ao n b):
  Ao n (FJ (Bj n) (DY n) a b)∧
  ∀ i,i<n→AH (FJ (Bj n) (DY n) a b) i=max (AH a i) (AH b i):=by
 obtain ⟨f,g⟩:=Gh c d
 have eq:FJ (Bj n) (DY n) a b=
   b ^^^ (a ^^^ Er (Bj n) (DY n) a b):=by
  simp only [FJ,Er,Bd,DZ,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
 rw [eq]
 have e:∀ i,i<n→AH (b ^^^ (a ^^^ Er (Bj n) (DY n) a b)) i=
   max (AH a i) (AH b i):=by
  intro i hi
  rw [IE,IE,g i hi]
  rcases Nat.le_total (AH a i) (AH b i) with h|h
  ·simp [Nat.min_eq_left h,Nat.max_eq_right h]
  ·rw [Nat.min_eq_right h,Nat.max_eq_left h,Nat.xor_comm (AH a i) (AH b i),
    ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
 refine ⟨⟨ko d.1 (ko c.1 f.1),?_⟩,e⟩
 intro i hi
 rw [e i hi]
 have:=c.2 i hi
 have:=d.2 i hi
 omega
def Bp (m:Nat):
  Aa m (A9 8 m)∧∀ i,i< m→AH (A9 8 m) i=1:=by
 have a:Ao m 0:=⟨ke (by decide),by simp [AH]⟩
 have h:DZ (Bj m) 0 0=A9 8 m:=by
  simp [DZ,Bj,EH]
  rw [show (128:Nat)=2^7 by decide,←jqa,Nat.shiftLeft_shiftRight]
 simpa [h] using Dt a a
private def smExt {n a b:Nat} (p:a<2^(8*n))(q:b<2^(8*n))
 (h:∀ i,i<n→AH a i=AH b i):a=b:=by
 have e:zpc n a=zpc n b:=by
  apply List.ext_getElem
  ·rw [Ew,Ew]
  intro i hi _
  have t:i<n:=by simpa only [Ew] using hi
  rw [K7 n a i t,K7 n b i t,h i t]
 exact (Mj n a p).symm.trans ((congrArg Bk e).trans (Mj n b q))
private def smShift {n r:Nat} (h:Aa n r)(d:Nat):
 ((d &&& Bj n)>>>7) &&& r=(d>>>7) &&& r:=by
 have e:A9 8 n &&& r=r:=by
  apply smExt (ju Nat.and_le_right h.1) h.1
  intro i hi
  rw [EK,(Bp n).2 i hi]
  have t:=h.2 i hi
  rcases (show AH r i=0∨AH r i=1 by omega) with t'|t' <;> rw [t'] <;> decide
 have g:Bj n=A9 8 n<<<7:=by rw [jqa];rfl
 rw [g,kg,Nat.and_div_two_pow,←kg,←kg,Nat.shiftLeft_shiftRight,Nat.and_assoc,e]
private def smDigits {n x y:Nat} (a:Ao n x)(b:Ao n y):
 y≤x+Bj n∧∀ i,i<n→AH (x+Bj n-y) i=AH x i+128-AH y i:=by
 induction n generalizing x y with
 | zero=>
  have t:=b.1
  simp only [Nat.mul_zero,Nat.pow_zero] at t
  exact ⟨by omega,fun i hi=>by omega⟩
 | succ n ih=>
  have f:=a.2 0 (by omega)
  have g:=b.2 0 (by omega)
  simp only [AH,Nat.mul_zero,Nat.pow_zero,Nat.div_one] at f g
  have ha:Ao n (x/256):=⟨dY a.1,fun i hi=>by
   rw [←U6];exact a.2 _ (by omega)⟩
  have hb:Ao n (y/256):=⟨dY b.1,fun i hi=>by
   rw [←U6];exact b.2 _ (by omega)⟩
  obtain ⟨p,q⟩:=ih ha hb
  have e:Bj (n+1)=128+256*Bj n:=by simp only [Bj,XH,zp9,D7]
  have j:=Nat.mod_add_div x 256
  have k:=Nat.mod_add_div y 256
  have v:x+Bj (n+1)-y=x%256+128-y%256+256*(x/256+Bj n-y/256):=by omega
  refine ⟨by omega,?_⟩
  intro i hi
  cases i with
  | zero=>simp only [AH,Nat.mul_zero,Nat.pow_zero,Nat.div_one];omega
  | succ i=>
   have l:(x+Bj (n+1)-y)/256=x/256+Bj n-y/256:=by omega
   rw [U6,U6,U6,l,q i (by omega)]
private def smLo {x y:Nat} (a:x<128)(b:y≤x):
 (x+128-y) &&& 127=x-y:=by
 have h:((x+128-y) &&& 127)<128:=ju Nat.and_le_right (by decide)
 have e:=Nat.and_mod_two_pow (a:=x+128-y) (b:=127) (n:=7)
 rw [show (2:Nat)^7=128 by decide,jH h,jH (by decide:127<128),
  show (x+128-y)%128=x-y by omega] at e
 exact e.trans (jk (n:=7) (by omega))
def N6 {m g p:Nat}(a:Aa m g)(hp:Ao m p):
  Ao m (p &&& (g*bad))∧
  ∀ i,i< m→AH (p &&& (g*bad)) i=if AH g i=1 then AH p i else 0:=by
 obtain ⟨_,b⟩:=BW a (show bad<128 by decide)
 refine ⟨⟨ju ji hp.1,?_⟩,?_⟩
 ·intro i hi
  rw [EK]
  exact ju ji (hp.2 i hi)
 ·intro i hi
  rw [EK,b i hi]
  by_cases h:AH g i=1
  ·rw [if_pos h,h,ka]
   exact jk (n:=7) (hp.2 i hi)
  ·simp [show AH g i=0 by have:=a.2 i hi;omega]
private def spEq {n x r y:Nat}(a:Ao n x)(m:Aa n r)(b:Ao n y):
 spRise (Bj n) y r x=FJ (Bj n) (DY n) y (x &&& (r*bad)):=by
 let f:=DZ (Bj n) x y &&& r
 let u:=(x+Bj n-y) &&& (f*127)
 let t:=FJ (Bj n) (DY n) y (x &&& (r*bad))
 have l:Aa n f:=by
  refine ⟨ju Nat.and_le_right m.1,?_⟩
  intro i hi
  dsimp only [f]
  rw [EK]
  exact jp Nat.and_le_right (m.2 i hi)
 obtain ⟨o,z⟩:=lO l
 obtain ⟨p,j⟩:=N6 m a
 obtain ⟨q,k⟩:=U9 b p
 have row (i:Nat)(hi:i<n):AH u i=AH t i-AH y i:=by
  dsimp only [u,t]
  rw [EK,(smDigits a b).2 i hi,z i hi,k i hi,j i hi]
  dsimp only [f]
  rw [EK (DZ (Bj n) x y) r i,(Dt a b).2 i hi]
  by_cases d:AH r i=1
  ·rw [if_pos d,d]
   by_cases v:AH y i≤AH x i
   ·rw [if_pos v,Nat.max_eq_right v,show ((1:Nat) &&& 1)*127=127 by decide]
    exact smLo (a.2 i hi) v
   ·simp [v,Nat.max_eq_left (show AH x i≤AH y i by omega)]
  ·simp [show AH r i=0 by have:=m.2 i hi;omega]
 have hu:u<2^(8*n):=ju Nat.and_le_right o
 have add (i:Nat)(hi:i<n):AH y i+AH u i=AH t i:=by
  have le:AH y i≤AH t i:=by
   dsimp only [t]
   rw [k i hi];exact Nat.le_max_left _ _
  rw [row i hi,Nat.add_sub_of_le le]
 have H:Ao n (y+u)∧∀ i,i<n→AH (y+u) i=AH y i+AH u i:=by
  have v:=L6 1 b.1 hu (fun i hi=>by
   have d:AH y i+AH u i<128:=by rw [add i hi];exact q.2 i hi
   simpa [Bv] using d)
  simpa [Bv] using v.2
 have eq:y+u=t:=smExt H.1.1 q.1 (fun i hi=>(H.2 i hi).trans (add i hi))
 simp only [spRise,Bd]
 rw [←smShift m]
 exact eq
private def spDelta {n g x:Nat}{d:Int}(s:SN n g x d):
 Ao n (Bv x g d)∧Bv x g d &&& (g*bad)=K3 x g d:=by
 obtain ⟨a,l,m,f,b⟩:=s
 obtain ⟨_,v,e⟩:=L6 d b.1 a.1 (fun i hi=>by
  by_cases h:AH g i=1
  ·have D:=f i hi h
   unfold E4 at D
   simp only [h,Bv,ka]
   split <;> omega
  ·have D:=b.2 i hi
   simp [show AH g i=0 by have:=a.2 i hi;omega,Bv,D])
 obtain ⟨w,j⟩:=N6 a v
 obtain ⟨q,k⟩:=Qt (show SN n g x d from ⟨a,l,m,f,b⟩)
 refine ⟨v,smExt w.1 q.1 ?_⟩
 intro i hi
 rw [j i hi,e i hi]
 by_cases h:AH g i=1
 ·have D:=((k i hi).2 h).1
  rw [if_pos h,h]
  unfold Bv
  split <;> omega
 ·have H:AH g i=0:=by have:=a.2 i hi;omega
  rw [if_neg h,(k i hi).1 H]
private def spFold {m:Nat}(f:vT→Nat)(rs:List vT)
 (h:∀ r∈rs,SN m r.legal (f r) r.delta)(a:Nat)(ha:Ao m a):
 rs.foldl (fun u r=>spRise (Bj m) u r.legal (Bv (f r) r.legal r.delta)) a=
 rs.foldl (fun u r=>FJ (Bj m) (DY m) u (K3 (f r) r.legal r.delta)) a:=by
 induction rs generalizing a with
 | nil=>rfl
 | cons r rs ih=>
  obtain ⟨p,q⟩:=List.forall_mem_cons.mp h
  obtain ⟨b,j⟩:=spDelta p
  rw [List.foldl_cons,List.foldl_cons,spEq b p.1 ha,j]
  exact ih q _ (U9 ha (Qt p).1).1
def VG {e:Type}{n:Nat}(zp8:e→Nat)(d:List e)
 (g:∀ r ∈ d,Ao n (zp8 r))(b:Nat)(f:Ao n b):
 let c:=d.foldl (fun a r=>FJ (Bj n) (DY n) a (zp8 r)) b
 Ao n c∧∀ i,i<n→ ∀ t,
  (AH c i≤t↔AH b i≤t∧∀ r ∈ d,AH (zp8 r) i≤t):=by
 induction d generalizing b with
 | nil=>simp [f]
 | cons r d ih=>
 obtain ⟨hr,h⟩:=List.forall_mem_cons.mp g
 obtain ⟨j,k⟩:=U9 f hr
 obtain ⟨hf,hm⟩:=ih h _ j
 refine ⟨hf,?_⟩
 intro i hi t
 rw [List.foldl_cons,hm i hi t,k i hi,Nat.max_le,List.forall_mem_cons,and_assoc]
end Bn.Aw
namespace Bn.AY
def YV (n:Nat)(b u:Square)
  (d:b.x≤ u.x+1∧u.x≤b.x+1)(e:b.y≤ u.y+1∧u.y≤b.y+1):
  -4≤(B3 n u:Int)- B3 n b∧(B3 n u:Int)- B3 n b≤4:=by
 have near (a b:Nat) (hab:a≤b+1∧b≤a+1):
   min a (n-1-a)≤ min b (n-1-b)+1∧min b (n-1-b)≤ min a (n-1-a)+1:=by omega
 have c (x y u v:Nat) (h:x≤u+1∧u≤x+1) (h':y≤v+1∧v≤y+1):
   -4≤((8*min u v/3+max u v:Nat):Int)- (8*min x y/3+max x y:Nat)∧
   ((8*min u v/3+max u v:Nat):Int)- (8*min x y/3+max x y:Nat)≤4:=by
  have f:min x y≤ min u v+1∧min u v≤ min x y+1:=by omega
  have g:max x y≤ max u v+1∧max u v≤ max x y+1:=by omega
  omega
 exact c _ _ _ _ (near _ _ d) (near _ _ e)
end Bn.AY
namespace Bn.Aw
open Bn.DE Bn.AY
def Fn (n c:Nat)(b:Square)(g:x7)(d:vT→Nat):Nat:=
 AQ (g.all*bad) fun low=>
 AQ (g.all<<< EH) fun head=>
 AQ (g.xB.foldl (fun best r=>
 AQ (d r) fun rnK=>
 AQ (orFast g.R g.rep r.sw r.fx r.fy rnK) fun incoming=>
 let a:=incoming ||| (DZ head 0 incoming*DG)
 AQ best fun y=>
 spRise head y r.legal (Bv (IG n c g.rep b r.u a) r.legal r.delta)) 0) fun best=>
 (best &&& (low ^^^ (g.reject*bad))) ||| (g.reject*DG) ||| (g.mate*g.x5)
def J9 (n c:Nat)(b:Square)(g:x7)(d:vT→Nat)(r:vT):Nat:=
 let rnK:=d r
 let a:=orient g.R g.rep r.sw r.fx r.fy rnK
 let fixed:=a ||| (DZ (g.all<<< EH) 0 a*DG)
 IG n c g.rep b r.u fixed
private def Md (m a reject mate x5:Nat):Nat:=
 (a &&& (DY m ^^^ (reject*bad))) ||| (reject*DG) ||| (mate*x5)
private def WT {m a reject mate x5:Nat}
  (b:Ao m a)(hr:Aa m reject)(hm:Aa m mate)(hp:x5<128):
  Ao m (Md m a reject mate x5)∧
  ∀ i,i< m→ ∀ t,t≤118→AH (Md m a reject mate x5) i≤t→
   AH reject i=0∧(AH mate i=1→x5≤t)∧AH a i≤t:=by
 obtain ⟨e,j⟩:=BW hr (show DG<128 by decide)
 obtain ⟨f,k⟩:=BW hm hp
 obtain ⟨_,l⟩:=BW hr (show bad<128 by decide)
 unfold Md
 constructor
 ·refine ⟨kb (kb
   (ju ji b.1) e.1) f.1,?_⟩
  intro i hi
  rw [GC,GC,EK]
  exact kb (n:=7) (kb
   (ju ji (b.2 i hi)) (e.2 i hi)) (f.2 i hi)
 ·intro i hi t p h
  rw [GC,GC,EK,IE,Zb hi,j i hi,k i hi,l i hi] at h
  have c:AH reject i*DG≤t:=
   jp Nat.right_le_or (jp Nat.left_le_or h)
  have d:AH mate i*x5≤t:=jp Nat.right_le_or h
  unfold DG at c
  have g:AH reject i=0:=by omega
  refine ⟨g,fun he=>by simpa [he] using d,?_⟩
  have he:AH a i &&& 127=AH a i:=
   jk (n:=7) (b.2 i hi)
  simp only [g,Nat.zero_mul,Nat.xor_zero,he,Nat.or_zero] at h
  exact jp Nat.left_le_or h
def Ql {m n c:Nat}{b:Square}{g:x7}{d:vT→Nat}
  (hall:g.all=A9 8 m)(hr:Aa m g.reject)
  (hm:Aa m g.mate)(hp:g.x5<128)
  (u:∀ r ∈ g.xB,SN m r.legal (J9 n c b g d r) r.delta):
  Ao m (Fn n c b g d)∧
  ∀ i,i< m→ ∀ t,t≤118→AH (Fn n c b g d) i≤t→
   AH g.reject i=0∧(AH g.mate i=1→ g.x5≤t)∧
   ∀ r ∈ g.xB,AH r.legal i=1→
    let v:=AH (J9 n c b g d r) i
    5≤v∧v≤118∧0<(v:Int)+r.delta∧(v:Int)+r.delta≤t:=by
 let zp8:=fun r:vT=>K3 (J9 n c b g d r) r.legal r.delta
 let e:=g.xB.foldl (fun a r=>FJ (Bj m) (DY m) a (zp8 r)) 0
 have A:g.all<<< EH=Bj m:=by rw [hall,jqa];rfl
 have B:g.all*bad=DY m:=by rw [hall];rfl
 have p:Fn n c b g d=Md m e g.reject g.mate g.x5:=by
  let y:=g.xB.foldl (fun v r=>spRise (Bj m) v r.legal
    (Bv (J9 n c b g d r) r.legal r.delta)) 0
  have eq:y=e:=spFold (J9 n c b g d) g.xB u 0 ⟨ke (by decide),by simp [AH]⟩
  rw [←eq]
  simp only [Fn,orEq,Bd,Md,y,J9,A,B]
 obtain ⟨C,D⟩:=VG (n:=m) zp8 g.xB
  (fun r hrs=>(Qt (u r hrs)).1) 0
  ⟨ke (by decide),by simp [AH]⟩
 rw [p]
 obtain ⟨E,f⟩:=WT C hr hm hp
 refine ⟨E,?_⟩
 intro i hi t F h
 obtain ⟨G,j,k⟩:=f i hi t F h
 refine ⟨G,j,?_⟩
 intro r hrs w
 have q:=((D i hi t).mp k).2 r hrs
 have x:=u r hrs
 have l:=x.2.2.2.1 i hi w
 obtain ⟨y,z,s⟩:=((Qt x).2 i hi).2 w
 dsimp only [zp8] at q
 unfold E4 at l
 dsimp only
 omega
end Bn.Aw
namespace Bn.DE
private def rep (vO:Nat):Nat→Nat
 | 0=>0
 | n+1=>(rep vO n<<< vO) ||| 1
private def lK (vO n:Nat)(a:0<vO):
 rep vO (n+1)=2^vO*rep vO n+1:=by
 rw [rep,jqa,jqc (rep vO n)]
 exact (Nat.two_pow_add_eq_or_of_lt (k6 (by omega)) _).symm
private def v9 (vO n:Nat)(a:0<vO):
 rep vO n*(2^vO-1)+1=(2^vO)^n:=by
 induction n with
 | zero=>simp [rep]
 | succ n ih=>
 rw [lK vO n a,Nat.pow_succ',← ih,jJ,k1]
 simp only [jh,ka,jT]
 rw [Nat.add_assoc,Nat.sub_add_cancel Nat.one_le_two_pow]
private def Pw (vO n:Nat)(a:0<vO):
 A9 vO n=rep vO n:=by
 unfold A9
 simp only [jqa,ka,Nat.pow_mul]
 have b:=v9 vO n a
 have h:(2^vO)^n-1=rep vO n*(2^vO-1):=by omega
 rw [h,Nat.mul_div_cancel]
 exact Nat.sub_pos_of_lt (k6 (by omega))
private def v8 (vO n j:Nat):
  (rep vO n).testBit j=true↔∃ k,k<n∧j=k*vO:=by
 induction n generalizing j with
 | zero=>simp [rep]
 | succ n ih=>
  rw [rep,kl,j1,km,jqb]
  simp only [decide_eq_true_eq,kj,ih]
  constructor
  ·rintro (⟨hj,k,hk,he⟩ | hz)
   ·refine ⟨k+1,by omega,?_⟩
    rw [jh,ka]
    omega
   ·exact ⟨0,by omega,by simpa using hz⟩
  ·rintro ⟨k,hk,he⟩
   cases k with
   | zero=>exact ks (by simpa using he)
   | succ k=>
    rw [Nat.succ_mul] at he
    exact kr ⟨by omega,k,by omega,by omega⟩
def Eb {vO n j:Nat}(a:0<vO):
 (A9 vO n).testBit j=true↔∃ k,k<n∧j=k*vO:=by
 rw [Pw vO n a]
 exact v8 vO n j
def Br {vO n a j:Nat}(b:0<vO):
  ((A9 vO n)<<< a).testBit j=true↔
   ∃ k,k<n∧j=a+k*vO:=by
 rw [km,jqb,decide_eq_true_eq,Eb b]
 constructor
 ·rintro ⟨h,k,hk,he⟩
  exact ⟨k,hk,by omega⟩
 ·rintro ⟨k,hk,he⟩
  exact ⟨by omega,k,hk,by omega⟩
def J6 {vO a word j:Nat}
  (e:0<vO)(g:word<2^vO):
  (word*A9 vO a).testBit j=true↔
   ∃ k,k< a∧∃ t,t<vO∧j=k*vO+t∧word.testBit t=true:=by
 induction a generalizing j with
 | zero=>
  simp [A9]
 | succ k ih=>
  have b:A9 vO (k+1)=2^vO*A9 vO k+1:=by
   rw [Pw _ _ e,lK _ _ e,← Pw _ _ e]
  have c:word*A9 vO (k+1)=
    ((word*A9 vO k)<<< vO) ||| word:=by
   rw [← Nat.shiftLeft_add_eq_or_of_lt g,jqa,b,jJ,k1]
   ac_rfl
  rw [c,kl,j1,km,jqb,decide_eq_true_eq,ih]
  constructor
  ·rintro (⟨hj,r,hr,t,ht,he,hv⟩ | zBC)
   ·refine ⟨r+1,by omega,t,ht,?_,hv⟩
    rw [jh,ka]
    omega
   ·have f:j<vO:=by
     by_cases hj:j<vO
     ·exact hj
     apply j2
     have d:word<2^j:=
      jx g (kc (by decide) (by omega))
     rw [ki d] at zBC
     contradiction
    exact ⟨0,by omega,j,f,by simp,zBC⟩
  ·rintro ⟨r,hr,t,ht,he,hv⟩
   cases r with
   | zero=>
    have hj:j=t:=by simpa using he
    exact ks (by simpa [hj] using hv)
   | succ r=>
    rw [Nat.succ_mul] at he
    exact kr ⟨by omega,r,by omega,t,ht,by omega,hv⟩
end Bn.DE
namespace Bn.Aw
open Bn.DE Bn.AY
def Q6 (m a:Nat):Prop:=
 Ao m a∧∀ i,i< m→E4 (AH a i)
def EI (m a:Nat):Prop:=
 Ao m a∧∀ i,i< m→AH a i=0∨E4 (AH a i)
def Nu {m b:Nat}(c:EI m b):
  let fixed:=b ||| (DZ (Bj m) 0 b*DG)
  Q6 m fixed∧
  ∀ i,i< m→AH fixed i=if AH b i=0 then 123 else AH b i:=by
 obtain ⟨d,e⟩:=Dt (a:=0) ⟨ke (by decide),by simp [AH]⟩ c.1
 obtain ⟨f,hm⟩:=BW d (show DG<128 by decide)
 let fixed:=b ||| (DZ (Bj m) 0 b*DG)
 have eq:∀ i,i< m→AH fixed i=if AH b i=0 then 123 else AH b i:=by
  intro i hi
  rw [show AH fixed i=_ from GC _ _ _,hm i hi,e i hi]
  by_cases h:AH b i=0
  ·simp [h,DG]
  ·simp [show AH 0 i=0 by simp [AH],h]
 have hr:∀ i,i< m→E4 (AH fixed i):=by
  intro i hi
  have:=c.2 i hi
  rw [eq i hi]
  split
  ·exact ks rfl
  ·exact this.resolve_left (by assumption)
 refine ⟨⟨⟨kb c.1.1 f.1,?_⟩,hr⟩,eq⟩
 intro i hi
 change AH fixed i<128
 have:=hr i hi
 unfold E4 at this
 omega
def JK {n x:Nat}
  (h:∀ j,x.testBit j=true→ ∃ i,i<n∧j=8*i):Aa n x:=by
 constructor
 ·apply jy
  intro j a
  cases hx:x.testBit j with
  | false=>rfl
  | true=>obtain ⟨i,hi,e⟩:=h j hx;omega
 ·intro i _
  suffices AH x i<2^1 by omega
  apply jy
  intro j a
  simp only [AH,show (256:Nat)=2^8 by decide,Nat.testBit_mod_two_pow,
   Nat.testBit_div_two_pow]
  by_cases b:j<8
  ·cases hx:x.testBit (j+8*i) with
   | false=>simp
   | true=>obtain ⟨k,_,e⟩:=h _ hx;omega
  ·simp [b]
private def ZP {n x j:Nat}(h:Aa n x)
  (b:x.testBit j=true):∃ i,i<n∧j=8*i:=by
 have g:j<8*n:=by
  by_cases c:j<8*n
  ·exact c
  ·have d:=jx h.1 (kc (by decide) (show 8*n≤j by omega))
   rw [ki d] at b
   contradiction
 have hi:j/8<n:=by omega
 have e:(AH x (j/8)).testBit (j%8)=true:=by
  simp only [AH,show (256:Nat)=2^8 by decide,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
   Nat.mod_add_div,b,Bool.and_true,decide_eq_true_eq]
  omega
 have a:=h.2 _ hi
 refine ⟨_,hi,?_⟩
 by_cases k:j%8=0
 ·omega
 ·have f:AH x (j/8)<2^(j%8):=
   jx (show AH x (j/8)<2^1 by omega)
    (kc (by decide) (by omega))
  rw [ki f] at e
  contradiction
private def PX {R k i m:Nat}(a:k< m)(hi:i<R):R*k+i<R*m:=by
 have h:=k0 R (show k+1≤ m from a)
 rw [k2] at h
 omega
def Jm {n x:Nat}(m:Nat)(hn:0<n)(h:Aa n x):
  let out:=x*A9 (8*n) m
  Aa (n*m) out∧∀ k i,k< m→i<n→AH out (n*k+i)=AH x i:=by
 let out:=x*A9 (8*n) m
 have f:0<8*n:=by omega
 have b:Aa (n*m) out:=by
  apply JK
  intro j g
  obtain ⟨k,hk,t,_,rfl,c⟩:=(J6 f h.1).mp g
  obtain ⟨i,hi,rfl⟩:=ZP h c
  exact ⟨n*k+i,PX hk hi,by rw [jqc k (8*n),jT,jJ]⟩
 refine ⟨b,?_⟩
 intro k i hk hi
 have d:out.testBit (8*(n*k+i))=true↔x.testBit (8*i)=true:=by
  unfold out
  rw [J6 f h.1]
  constructor
  ·rintro ⟨q,hq,t,c,eq,hbit⟩
   rw [jJ,jqc q (8*n),← jT] at eq
   have hm:=congrArg (fun v=>v % (8*n)) eq
   simp only [Nat.mul_add_mod,jH c,jH (show 8*i<8*n by omega)] at hm
   simpa only [hm] using hbit
  ·intro e
   exact ⟨k,hk,8*i,by omega,by rw [jJ,jqc k (8*n),←jT],e⟩
 rw [Bc b (PX hk hi),Bc h hi] at d
 change AH out (n*k+i)=AH x i
 have:=b.2 _ (PX hk hi)
 have:=h.2 _ hi
 by_cases a:AH x i=1
 ·exact (d.mpr a).trans a.symm
 ·have hn:=mt d.mp a
  omega
private def VB (R lo hi:Nat)(c:lo≤hi)(d:hi≤R):
  let x:=A9 8 (hi-lo)<<<(8*lo)
  Aa R x∧∀ i,i<R→(AH x i=1↔lo≤ i∧i<hi):=by
 have a:Aa R (A9 8 (hi-lo)<<<(8*lo)):=by
  apply JK
  intro j b
  obtain ⟨k,hk,e⟩:=(Br (by decide:0<8)).mp b
  exact ⟨lo+k,by omega,by omega⟩
 refine ⟨a,?_⟩
 intro i h
 rw [← Bc a h,Br (by decide:0<8)]
 constructor
 ·rintro ⟨k,hk,e⟩;omega
 ·intro hx;exact ⟨i-lo,by omega,by omega⟩
def site (first:Bool)(R i j:Nat):Nat:=if first then R*i+j else R*j+i
def stripe (first:Bool)(R lo hi:Nat):Nat:=
 if first then G9 R lo hi else KV R lo hi
def JY (first:Bool)(R x:Nat)(P:Nat→Prop):Prop:=
 Aa (R*R) x∧∀ i j,i<R→j<R→(AH x (site first R i j)=1↔P i)
def WG {R i j:Nat}(f:Bool)(hi:i<R)(a:j<R):site f R i j<R*R:=by
 cases f
 ·exact PX a hi
 ·exact PX hi a
def IQ {R lo hi:Nat}(f:Bool)(m:0<R)(k:lo≤hi)(l:hi≤R):
  JY f R (stripe f R lo hi) (fun i=>lo≤ i∧i<hi):=by
 cases f with
 | false=>
  obtain ⟨n,p⟩:=VB R lo hi k l
  obtain ⟨q,e⟩:=Jm R m n
  refine ⟨q,?_⟩
  intro i j hi r
  exact (iff_of_eq (congrArg (·=1) (e j i r hi))).trans (p i hi)
 | true=>
  have hm:=VB (R*R) (R*lo) (R*hi)
   (k0 _ k) (k0 _ l)
  rw [← Nat.mul_sub,← jT] at hm
  refine ⟨hm.1,?_⟩
  intro i j c b
  change AH (A9 8 (R*(hi-lo))<<<(8*R*lo)) (R*i+j)=1↔lo≤ i∧i<hi
  rw [hm.2 _ (PX c b)]
  have d (a:Nat):R*i+j<R*a↔i<a:=by
   constructor
   ·intro h
    by_cases g:i<a
    ·exact g
    ·have:=k0 R (show a≤ i by omega)
     omega
   ·intro h
    exact PX h b
  have:=d lo
  have:=d hi
  omega
def Om {f:Bool}{R x y:Nat}{P Q:Nat→Prop}
 (a:JY f R x P)(b:JY f R y Q):
 JY f R (x ||| y) (fun i=>P i∨Q i):=by
 have e:=Db a.1 b.1
 refine ⟨e,?_⟩
 intro i j hi c
 have d:=WG f hi c
 rw [← Bc e d,kl,j1,Bc a.1 d,
 Bc b.1 d,a.2 i j hi c,b.2 i j hi c]
def pos (f:Bool)(R k i j:Nat):Nat:=R*R*k+site f R i j
def KD {R k i j m:Nat}(f:Bool)(a:k< m)(hi:i<R)(b:j<R):
 pos f R k i j<R*R*m:=PX a (WG f hi b)
def W7 {f:Bool}{R g:Nat}{P:Nat→Prop} [DecidablePred P]
  (m raw:Nat) (hR:0<R) (hg:JY f R g P):
  let a:=raw &&& (g*A9 (8*(R*R)) m*bad)
  Ao (R*R*m) a∧
  ∀ k i j,k< m→i<R→j<R→AH a (pos f R k i j)=
   if P i then AH raw (pos f R k i j) &&& 127 else 0:=by
 obtain ⟨q,r⟩:=Jm m (Nat.mul_pos hR hR) hg.1
 obtain ⟨h,d⟩:=BW q (show bad<128 by decide)
 refine ⟨⟨jj raw h.1,?_⟩,?_⟩
 ·intro i hi
  rw [EK]
  exact jj _ (n:=7) (h.2 i hi)
 ·intro k i j l hi e
  have p:=hg.2 i j hi e
  have b:=WG f hi e
  rw [EK,d _ (KD f l hi e),pos,r k _ l b]
  by_cases c:P i
  ·rw [if_pos c,p.mpr c,ka];rfl
  ·have s:AH g (site f R i j)=0:=by
    have:=mt p.mp c
    have:=hg.1.2 _ b
    omega
   simp [c,s]
def lD {m x y:Nat}(a:Ao m x)(b:Ao m y):
 Ao m (x ||| y):=by
 refine ⟨kb a.1 b.1,?_⟩
 intro i hi
 rw [GC]
 exact kb (n:=7) (a.2 i hi) (b.2 i hi)
def zpa (R:Nat)(up:Bool)(i:Nat):Bool:=
 if up then decide (2≤ i∧i<R-1) else decide (1≤ i∧i<R-2)
def I8 (R:Nat)(up:Bool)(i:Nat):Nat:=
 if zpa R up i then (if up then i-1 else i+1) else i
private def stay (f up:Bool)(R:Nat):Nat:=
 stripe f R 0 1 ||| stripe f R (R-1) R |||
 (if up then stripe f R 1 2 else stripe f R (R-2) (R-1))
private def Zi (f up:Bool)(R:Nat):Nat:=
 if up then stripe f R 2 (R-1) else stripe f R 1 (R-2)
private def l7 (f up:Bool){R:Nat}(h:3≤R):
  JY f R (Zi f up R) (fun i=>zpa R up i=true):=by
 cases up
 ·simpa [Zi,zpa] using IQ (R:=R) (lo:=1) (hi:=R-2) f
   (by omega) (by omega) (by omega)
 ·simpa [Zi,zpa] using IQ (R:=R) (lo:=2) (hi:=R-1) f
   (by omega) (by omega) (by omega)
private def qX (f up:Bool){R:Nat}(h:3≤R):
  JY f R (stay f up R) (fun i=>zpa R up i=false):=by
 have hm:=Om
  (IQ (R:=R) (lo:=0) (hi:=1) f (by omega) (by omega) (by omega))
  (IQ (R:=R) (lo:=R-1) (hi:=R) f (by omega) (by omega) (by omega))
 cases up
 ·obtain ⟨a,b⟩:=Om hm
   (IQ (R:=R) (lo:=R-2) (hi:=R-1) f (by omega) (by omega) (by omega))
  refine ⟨a,?_⟩
  intro i j hi c
  simp only [stay,j0,if_false,b i j hi c,zpa,decide_eq_false_iff_not]
  omega
 ·obtain ⟨a,b⟩:=Om hm
   (IQ (R:=R) (lo:=1) (hi:=2) f (by omega) (by omega) (by omega))
  refine ⟨a,?_⟩
  intro i j hi c
  simp only [stay,if_true,b i j hi c,zpa,decide_eq_false_iff_not]
  omega
private def ZO {R i:Nat}(up:Bool)(h:i<R):I8 R up i<R:=by
 cases up <;> simp [I8,zpa] <;> split <;> omega
private def lC (f:Bool)(R k i j:Nat):
 pos f R k (i+1) j=pos f R k i j+(if f then R else 1):=by
 cases f <;> simp [pos,site,k2] <;> omega
private def qI (f up:Bool)(R k i j raw:Nat)(h:zpa R up i=true):
  AH (shift (!up) (8*(if f then R else 1)) raw) (pos f R k i j)=
   AH raw (pos f R k (I8 R up i) j):=by
 rw [I8,if_pos h]
 cases up with
 | false=>
  exact (Gd _ _ _).trans (congrArg (AH raw) (lC f R k i j).symm)
 | true=>
  have a:1≤ i:=by simp [zpa] at h;omega
  have b:=lC f R k (i-1) j
  rw [Nat.sub_add_cancel a] at b
  change AH (raw<<<(8*(if f then R else 1))) (pos f R k i j)=AH raw (pos f R k (i-1) j)
  rw [Kp _ _ _ (by omega),b,Nat.add_sub_cancel]
private def zpe (f up:Bool)(R m raw:Nat):Nat:=
 let rep:=A9 (8*(R*R)) m
 (raw &&& (stay f up R*rep*bad)) |||
 (shift (!up) (8*(if f then R else 1)) raw &&& (Zi f up R*rep*bad))
private def d7 (f up:Bool){R m raw:Nat}
  (c:3≤R)(e:Ao (R*R*m) raw):
  Ao (R*R*m) (zpe f up R m raw)∧∀ k i j,k< m→i<R→j<R→
   AH (zpe f up R m raw) (pos f R k i j)=AH raw (pos f R k (I8 R up i) j):=by
 obtain ⟨g,l⟩:=W7 m raw (by omega:0<R) (qX f up c)
 obtain ⟨hm,p⟩:=W7 m (shift (!up) (8*(if f then R else 1)) raw) (by omega:0<R)
  (l7 f up c)
 refine ⟨lD g hm,?_⟩
 intro k i j a hi b
 rw [zpe,GC,l k i j a hi b,p k i j a hi b]
 have d:AH raw (pos f R k (I8 R up i) j) &&& 127=AH raw (pos f R k (I8 R up i) j):=
  jk (n:=7) (e.2 _ (KD f a (ZO up hi) b))
 cases h:zpa R up i with
 | false=>simpa [I8,h] using d
 | true=>simp only [qI f up R k i j raw h,d];simp
private def extra (n c a:Nat)(up:Bool):Bool:=
 if up then decide (a+c+1<n-1) else decide (c+2≤a)
private def LJ (R:Nat)(up:Bool):Nat:=if up then R-2 else 1
def KE (n c a b i:Nat)(d:Nat→Nat):Nat:=
 if a=b then d i else
 let R:=2*c+3
 let up:=decide (a<b)
 let v:=d (I8 R up i)
 if extra n c a up then max v (if i=LJ R up then d i else 0) else v
private def q5 (f:Bool){R t:Nat}(a:t<R):
 JY f R (WS R f t) (fun i=>i=t):=by
 obtain ⟨b,c⟩:=IQ (R:=R) (lo:=t) (hi:=t+1) f (by omega) (by omega) a
 have d:WS R f t=stripe f R t (t+1):=rfl
 rw [d]
 refine ⟨b,?_⟩
 intro i j hi e
 rw [c i j hi e]
 omega
def VJ (R m:Nat)(a:0<R):
 z01 R*A9 (8*(R*R)) m=A9 8 (R*R*m):=
 JR 8 (R*R) m (by decide) (Nat.mul_pos a a)
private def vE (n c a b m raw:Nat)(f:Bool)(h:a≠b):
  let R:=2*c+3
  let up:=decide (a<b)
  let rep:=A9 (8*(R*R)) m
  let p:=zpe f up R m raw
  Ip n c a b rep f raw=
   if extra n c a up then spRise (Bj (R*R*m)) p
    (WS R f (LJ R up)*rep) raw else p:=by
 have d:(z01 (2*c+3)*A9 (8*((2*c+3)*(2*c+3))) m)<<< EH=
   Bj ((2*c+3)*(2*c+3)*m):=by
  rw [VJ _ _ (by omega),jqa];rfl
 have e:z01 (2*c+3)*A9 (8*((2*c+3)*(2*c+3))) m*bad=
   DY ((2*c+3)*(2*c+3)*m):=by
  rw [VJ _ _ (by omega)];rfl
 cases f <;> simp only [Ip,if_neg h,Bd,d,e,zpe,stay,Zi,
  stripe,extra,LJ] <;> rfl
def nZ (n c a b m raw:Nat)(f:Bool)
  (p:Ao ((2*c+3)*(2*c+3)*m) raw):
  let R:=2*c+3
  let g:=Ip n c a b (A9 (8*(R*R)) m) f raw
  Ao (R*R*m) g∧∀ k i j,k< m→i<R→j<R→
   AH g (pos f R k i j)=
    KE n c a b i (fun q=>AH raw (pos f R k q j)):=by
 by_cases l:a=b
 ·simpa only [Ip,if_pos l,KE,eq_self_iff_true,implies_true,and_true] using p
 let R:=2*c+3
 let up:=decide (a<b)
 have t:3≤R:=by unfold R;omega
 obtain ⟨r,s⟩:=d7 f up t p
 have u:LJ R up<R:=by unfold LJ;split <;> omega
 obtain ⟨v,w⟩:=W7 m raw (by omega:0<R) (q5 f u)
 obtain ⟨x,y⟩:=U9 r v
 dsimp only
 rw [vE n c a b m raw f l]
 have mt:Aa (R*R*m) (WS R f (LJ R up)*A9 (8*(R*R)) m):=
  (Jm m (Nat.mul_pos (by omega:0<R) (by omega:0<R)) (q5 f u).1).1
 by_cases h:extra n c a up=true
 ·rw [if_pos h,spEq p mt r]
  refine ⟨x,?_⟩
  intro k i j d hi e
  rw [y _ (KD f d hi e),s k i j d hi e,w k i j d hi e]
  have eq:AH raw (pos f R k i j) &&& 127=AH raw (pos f R k i j):=
   jk (n:=7) (p.2 _ (KD f d hi e))
  rw [eq,KE,if_neg l,if_pos h]
 ·rw [if_neg h]
  refine ⟨r,?_⟩
  intro k i j d hi e
  rw [s k i j d hi e,KE,if_neg l,if_neg h]
private def qV {R m i:Nat}(f:Bool)(a:0<R)(hi:i<R*R*m):
 ∃ k x y,k< m∧x<R∧y<R∧i=pos f R k x y:=by
 let t:=i%(R*R)
 have hr:=Nat.mul_pos a a
 have b:i/(R*R)< m:=(jm hr).mpr (by rw [jqc];exact hi)
 have e:t<R*R:=Nat.mod_lt i hr
 have c:=(jm a).mpr e
 have d:=Nat.mod_lt t a
 have eq:i=R*R*(i/(R*R))+(R*(t/R)+t%R):=by rw [Nat.div_add_mod t];exact (Nat.div_add_mod _ _).symm
 cases f
 ·exact ⟨_,_,_,b,d,c,eq⟩
 ·exact ⟨_,_,_,b,c,d,eq⟩
private def Zu {n c a b i:Nat}{d:Nat→Nat}
  (hi:i<2*c+3)(h:∀ q,q<2*c+3→E4 (d q)):
  E4 (KE n c a b i d):=by
 have g:=h i hi
 have e:=h _ (ZO (decide (a<b)) hi)
 unfold KE
 by_cases f:a=b
 ·rw [if_pos f];exact g
 rw [if_neg f]
 dsimp only
 split
 ·split
  ·unfold E4 at*
   omega
  ·simpa using e
 ·exact e
private def uO (n c a b q:Nat)(g:q<n)
  (k:a≤b+1∧b≤a+1)(f:a≠b):
  let up:=decide (a<b)
  let i:=B6 n c a q
  let j:=B6 n c b q
  j=I8 (2*c+3) up i∨
   (extra n c a up=true∧i=LJ (2*c+3) up∧j=i):=by
 by_cases d:q=0
 ·simp [d,B6,I8,zpa]
 by_cases e:q=n-1
 ·have hn:n-1≠0:=by omega
  by_cases h:a<b <;> simp [B6,e,hn,I8,zpa,h] <;> omega
 by_cases h:a<b
 ·simp only [B6,beq_iff_eq,d,e,if_false,if_true,I8,zpa,h,extra,LJ,
   decide_true,decide_eq_true_eq]
  split <;> omega
 ·simp only [B6,beq_iff_eq,d,e,if_false,I8,zpa,h,extra,LJ,
   decide_false,decide_eq_true_eq,j0]
  split <;> omega
private def UR (n c a b q:Nat)(e:q<n)
  (f:a≤b+1∧b≤a+1)(get:Nat→Nat):
  get (B6 n c b q)≤KE n c a b (B6 n c a q) get:=by
 by_cases d:a=b
 ·simp [KE,d]
 rw [KE,if_neg d]
 dsimp only
 obtain hp | ⟨hx,ht,hp⟩:=uO n c a b q e f d
 ·rw [hp]
  split
  ·exact Nat.le_max_left _ _
  ·exact jn _
 ·rw [if_pos hx,if_pos ht,hp]
  exact Nat.le_max_right _ _
private def KZ (n c a q:Nat):B6 n c a q<2*c+3:=by
 simp only [B6,beq_iff_eq]
 split
 ·omega
 ·split <;> omega
def j3 (n c a b m raw:Nat)(f:Bool)
  (p:a≤b+1∧b≤a+1)(e:Q6 ((2*c+3)*(2*c+3)*m) raw):
  let R:=2*c+3
  let d:=Ip n c a b (A9 (8*(R*R)) m) f raw
  Q6 (R*R*m) d∧∀ k q j,k< m→q<n→j<R→
   AH raw (pos f R k (B6 n c b q) j)≤AH d (pos f R k (B6 n c a q) j):=by
 obtain ⟨r,g⟩:=nZ n c a b m raw f e.1
 refine ⟨⟨r,?_⟩,?_⟩
 ·intro i hi
  obtain ⟨k,x,y,hk,h,l,rfl⟩:=qV f (by omega:0<2*c+3) hi
  rw [g k x y hk h l]
  exact Zu h (fun q hq=>e.2 _ (KD f hk hq l))
 ·intro k q j hk hq s
  rw [g _ _ _ hk (KZ _ _ _ _) s]
  exact UR n c a b q hq p (fun z=>AH raw (pos f (2*c+3) k z j))
def Dw (n c k:Nat)(b q:Square):Nat:=
 (2*c+3)*(2*c+3)*k+ix (2*c+3) (AG n c b q)
def MA {m k:Nat}(n c:Nat)(b q:Square)(a:k< m):
 Dw n c k b q<(2*c+3)*(2*c+3)*m:=
 KD true a (KZ n c b.x q.x) (KZ n c b.y q.y)
def qO (n c m raw:Nat)(b u:Square)
  (g:b.x≤u.x+1∧u.x≤b.x+1)(h:b.y≤u.y+1∧u.y≤b.y+1)
  (i:Q6 ((2*c+3)*(2*c+3)*m) raw):
  let R:=2*c+3
  let a:=IG n c (A9 (8*(R*R)) m) b u raw
  Q6 (R*R*m) a∧∀ k (q:Square),k< m→q.x<n→q.y<n→
   AH raw (Dw n c k u q)≤AH a (Dw n c k b q):=by
 obtain ⟨j,l⟩:=j3 n c b.y u.y m raw false h i
 obtain ⟨p,r⟩:=j3 n c b.x u.x m _ true g j
 refine ⟨p,?_⟩
 intro k q f d e
 exact jp (l k q.y _ f e (KZ n c u.x q.x))
  (r k q.x _ f d (KZ n c b.y q.y))
def Ie (g:x7)(a:vT→Nat)(r:vT):Nat:=
 orient g.R g.rep r.sw r.fx r.fy (a r)
def SO (n c m:Nat)(b:Square)(g:x7)(a:vT→Nat)(r:vT):Prop:=
 let width:=(2*c+3)*(2*c+3)*m
 Aa width r.legal∧
 (b.x≤ r.u.x+1∧r.u.x≤b.x+1)∧(b.y≤ r.u.y+1∧r.u.y≤b.y+1)∧
 r.delta=(B3 n r.u:Int)-B3 n b∧
 EI width (Ie g a r)
def PS {n c m:Nat}{b:Square}{g:x7}{a:vT→Nat}
  {r:vT}(hall:g.all=A9 8 ((2*c+3)*(2*c+3)*m))
  (e:g.rep=A9 (8*((2*c+3)*(2*c+3))) m)
  (hr:SO n c m b g a r):
  SN ((2*c+3)*(2*c+3)*m) r.legal (J9 n c b g a r) r.delta∧
  ∀ k (q:Square),k< m→q.x<n→q.y<n→
   let p:=AH (J9 n c b g a r) (Dw n c k b q)
   let v:=AH (Ie g a r) (Dw n c k r.u q)
   p≤118→5≤v∧v≤p:=by
 obtain ⟨B,t,w,C,z⟩:=hr
 obtain ⟨D,E⟩:=Nu z
 obtain ⟨hf,j⟩:=qO n c m _ b r.u t w D
 let R:=2*c+3
 let fixed:=Ie g a r |||
  (DZ (Bj (R*R*m)) 0 (Ie g a r)*DG)
 have F:g.all<<< EH=Bj (R*R*m):=by rw [hall,jqa];rfl
 have eq:J9 n c b g a r=
   IG n c (A9 (8*(R*R)) m) b r.u fixed:=by
  simp only [J9,e,F,fixed,Ie]
  rfl
 have f:=YV n b r.u t w
 rw [eq,C]
 refine ⟨⟨B,f.1,f.2,fun i hi _=>hf.2 i hi,hf.1⟩,?_⟩
 intro k q A l s
 dsimp only
 intro hp
 have d:=MA n c r.u q A
 have h:=j k q A l s
 rw [E _ d] at h
 have G:=z.2 _ d
 unfold E4 at G
 dsimp only [fixed,R] at hp ⊢
 split at h <;> omega
def XI {n c m:Nat}{b:Square}{g:x7}{a:vT→Nat}
 (hall:g.all=A9 8 ((2*c+3)*(2*c+3)*m))
 (e:g.rep=A9 (8*((2*c+3)*(2*c+3))) m)
 (hr:Aa ((2*c+3)*(2*c+3)*m) g.reject)
 (hm:Aa ((2*c+3)*(2*c+3)*m) g.mate)(hp:g.x5<128)
 (z:∀ r ∈ g.xB,SO n c m b g a r):
 Ao ((2*c+3)*(2*c+3)*m) (Fn n c b g a)∧
 ∀ k (q:Square) t,k< m→q.x<n→q.y<n→t≤118→
  let i:=Dw n c k b q
  AH (Fn n c b g a) i≤t→
  AH g.reject i=0∧(AH g.mate i=1→ g.x5≤t)∧
  ∀ r ∈ g.xB,AH r.legal i=1→
  let v:=AH (Ie g a r) (Dw n c k r.u q)
  5≤v∧v≤118∧B3 n r.u+v≤B3 n b+t:=by
 have h:=fun r hrs=>PS hall e (z r hrs)
 obtain ⟨B,C⟩:=Ql hall hr hm hp (fun r hrs=>(h r hrs).1)
 refine ⟨B,?_⟩
 intro k q t A j l D
 dsimp only
 intro p
 obtain ⟨E,s,d⟩:=C _ (MA n c b q A) t D p
 refine ⟨E,s,?_⟩
 intro r hrs F
 obtain ⟨_,f,_,w⟩:=d r hrs F
 obtain ⟨G,H⟩:=(h r hrs).2 k q A j l f
 rw [(z r hrs).2.2.2.1] at w
 omega
private def tD (xs:List Nat)(f:Nat→Nat)(v j:Nat):
 (xs.foldl (fun a i=>a ||| f i) v).testBit j=true↔
  v.testBit j=true∨∃ i ∈ xs,(f i).testBit j=true:=by
 induction xs generalizing v with
 | nil=>simp
 | cons x xs ih=>
 rw [List.foldl_cons,ih,kl,j1,or_assoc]
 simp
def Zp (n j:Nat)(f:Nat→Nat):
 ((jqd n).foldl (fun a i=>a ||| f i) 0).testBit j=true↔
  ∃ i,i<n∧(f i).testBit j=true:=by
 simp [tD]
def XR {w p:Nat}(m j:Nat)(b:0< w)(hp:w≤p):
  (((1<<< w)-1)*A9 p m).testBit j=true↔
   ∃ k,k< m∧∃ t,t< w∧j=k*p+t:=by
 have a:(1<<< w)-1<2^p:=by
  rw [jqa,ka]
  have:=kc (by decide:0<(2:Nat)) hp
  have:=ke (n:=w) (by decide:0<(2:Nat))
  omega
 rw [J6 (by omega) a]
 simp only [jqa,ka,kn,decide_eq_true_eq]
 constructor
 ·rintro ⟨k,hk,t,_,he,h⟩;exact ⟨k,hk,t,h,he⟩
 ·rintro ⟨k,hk,t,h,he⟩;exact ⟨k,hk,t,by omega,he,h⟩
private def X5 {n m k i:Nat}(a:k< m)(hi:i<n):k*n+i<n*m:=by
 have h:=Nat.mul_le_mul_right n (show k+1≤ m from a)
 rw [Nat.succ_mul,jqc m n] at h
 omega
private def kZ {n p q i j:Nat}(hi:i<n)(b:j<n)(h:p*n+i=q*n+j):
 p=q∧i=j:=by
 rw [jqc p n,jqc q n] at h
 have c:=congrArg (fun a=>a/n) h
 have hm:=congrArg (fun a=>a%n) h
 simp only [Nat.mul_add_div (show n>0 by omega),jl hi,jl b,
 Nat.add_zero] at c
 simp only [Nat.mul_add_mod,jH hi,jH b] at hm
 exact ⟨c,hm⟩
def Mc {a b i j:Nat}
 (h:∀ t,t<8→a.testBit (8*i+t)=b.testBit (8*j+t)):AH a i=AH b j:=by
 apply Nat.eq_of_testBit_eq
 intro t
 simp only [AH,show (256:Nat)=2^8 by decide,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
 by_cases c:t<8
 ·rw [Nat.add_comm t (8*i),Nat.add_comm t (8*j),h t c]
 ·simp [c]
def zp2 (w R m raw:Nat):Nat:=
 let lo:=((1<<< w)-1)*A9 (w*R) m
 (jqd R).foldl (fun a i=>
 a ||| (((raw >>> (i*w)) &&& lo)<<<((R-1-i)*w))) 0
def zpd (w R k i t:Nat):Nat:=k*(w*R)+(i*w+t)
private def uZ {w R m k i t:Nat}(a:k< m)(hi:i<R)(b:t< w):
 zpd w R k i t< w*R*m:=X5 a (X5 hi b)
private def kF {w R k d i b t t':Nat}
 (hi:i<R)(c:b<R)(f:t< w)(a:t'< w)
 (h:zpd w R k i t=zpd w R d b t'):k=d∧i=b∧t=t':=by
 obtain ⟨e,eq⟩:=kZ (X5 hi f) (X5 c a) h
 exact ⟨e,kZ f a eq⟩
private def YG {w R:Nat}(m raw j:Nat)(a:0< w)(b:0<R):
  (zp2 w R m raw).testBit j=true↔
  ∃ k i t,k< m∧i<R∧t< w∧j=zpd w R k i t∧
   raw.testBit (zpd w R k (R-1-i) t)=true:=by
 have hp:w≤ w*R:=by simpa using k0 w b
 rw [zp2,Zp]
 simp only [km,kh,Nat.testBit_shiftRight,jqb,
  decide_eq_true_eq,XR m _ a hp]
 constructor
 ·rintro ⟨i,hi,hle,hb,k,hk,t,ht,he⟩
  refine ⟨k,R-1-i,t,hk,by omega,ht,by unfold zpd;omega,?_⟩
  rw [show R-1-(R-1-i)=i by omega,zpd]
  rw [show i*w+(j-(R-1-i)*w)=k*(w*R)+(i*w+t) by omega] at hb
  exact hb
 ·rintro ⟨k,i,t,hk,hi,ht,rfl,hb⟩
  refine ⟨R-1-i,by omega,?_⟩
  rw [show R-1-(R-1-i)=i by omega]
  unfold zpd at*
  exact ⟨by omega,by rwa [show (R-1-i)*w+(k*(w*R)+(i*w+t)-i*w)=k*(w*R)+((R-1-i)*w+t) by omega],
   k,hk,t,ht,by omega⟩
private def qH {w R m k i t:Nat}(raw:Nat)
  (b:k< m)(hi:i<R)(a:t< w):
  (zp2 w R m raw).testBit (zpd w R k i t)=raw.testBit (zpd w R k (R-1-i) t):=by
 apply Bool.eq_iff_iff.mpr
 rw [YG _ _ _ (by omega) (by omega)]
 constructor
 ·rintro ⟨x,y,z,_,hy,hz,he,h⟩
  obtain ⟨rfl,rfl,rfl⟩:=kF hi hy a hz he
  exact h
 ·intro h;exact ⟨k,i,t,b,hi,a,rfl,h⟩
private def Yz (u R k i j t:Nat):
 8*zpd u R k i j+t=zpd (8*u) R k i (8*j+t):=by
 simp only [zpd,jJ]
 ac_rfl
def Nr {u R:Nat}(m raw:Nat)(b:0< u)(a:0<R):
  zp2 (8*u) R m raw<2^(8*(u*R*m))∧∀ k i j,k< m→i<R→j< u→
   AH (zp2 (8*u) R m raw) (zpd u R k i j)=
    AH raw (zpd u R k (R-1-i) j):=by
 constructor
 ·rw [← jT,← jT]
  apply jy
  intro j hj
  cases h:(zp2 (8*u) R m raw).testBit j with
  | false=>rfl
  | true=>
   obtain ⟨k,i,t,hk,hi,ht,rfl,_⟩:=(YG _ _ _ (by omega) a).mp h
   exact j2 (Nat.not_le_of_lt (uZ hk hi ht) hj)
 ·intro k i j hk hi hj
  apply Mc
  intro t ht
  rw [Yz,Yz]
  exact qH _ hk hi (by omega)
def kS {R:Nat}(m raw:Nat)(b:0<R):
  let a:=xZ R (A9 (8*(R*R)) m) raw
  a<2^(8*(R*R*m))∧∀ k x y,k< m→x<R→y<R→
   AH a (pos true R k x y)=AH raw (pos true R k (R-1-x) y):=by
 have c:xZ R (A9 (8*(R*R)) m) raw=zp2 (8*R) R m raw:=by
  simp only [xZ,Bd,zp2,AN,jqc R 8,← jT 8 R R]
 rw [c]
 obtain ⟨d,e⟩:=Nr m raw b b
 refine ⟨d,?_⟩
 intro k x y f g h
 simpa [zpd,pos,site,jqc k (R*R),jqc x R,jqc (R-1-x) R] using
  e k x y f g h
def kT {R:Nat}(m raw:Nat)(b:0<R):
  let a:=yP R (A9 (8*(R*R)) m) raw
  a<2^(8*(R*R*m))∧∀ k x y,k< m→x<R→y<R→
   AH a (pos true R k x y)=AH raw (pos true R k x (R-1-y)):=by
 have d:yP R (A9 (8*(R*R)) m) raw=zp2 (8*1) R (R*m) raw:=by
  simp only [yP,Bd,zp2,AN,jqc R 8,← jT 8 R R,
   k1,jT ((1<<<8)-1),JR (8*R) R m (by omega) b]
 rw [d]
 obtain ⟨c,f⟩:=Nr (R*m) raw (by decide:0<1) b
 rw [ka,← jT R R m] at c
 refine ⟨c,?_⟩
 intro k x y g h j
 have e (i:Nat):zpd 1 R (k*R+x) i 0=pos true R k x i:=by
  simp only [zpd,pos,site,if_true,ka,jh,k1,Nat.add_zero]
  ac_rfl
 rw [← e,← e]
 exact f _ y 0 (X5 g h) j (by decide)
private def JG (R k x y t:Nat):Nat:=8*pos true R k x y+t
private def dO {R k x y t m:Nat}(a:k< m)(b:x<R)(c:y<R)(d:t<8):
 JG R k x y t<8*(R*R*m):=by
 have:=KD true a b c
 unfold JG
 omega
private def n5 {R k x y t e a y' t':Nat}(h:x<R)(i:y<R)(n:t<8)
 (f:a<R)(g:y'<R)(j:t'<8)
 (l:JG R k x y t=JG R e a y' t'):
 k=e∧x=a∧y=y'∧t=t':=by
 unfold JG at l
 have eq:pos true R k x y=pos true R e a y':=by omega
 have m:t=t':=by omega
 simp only [pos,site,if_true,jqc (R*R) k,jqc (R*R) e,
 jqc R x,jqc R a] at eq
 obtain ⟨b,c,d⟩:=kF h f i g eq
 exact ⟨b,c,d,m⟩
private def Z9 (R k x y t:Nat):
 JG R k x y t=k*(8*(R*R))+JG R 0 x y t:=by
 simp only [JG,pos,Nat.mul_zero,Nat.zero_add,jJ]
 ac_rfl
private def diag_pos (R x y s t:Nat):
 JG R 0 (x+s) (y+s) t=(x*R+y)*8+(s*((R+1)*8)+t):=by
 simp only [JG,pos,site,if_true,Nat.mul_zero,Nat.zero_add,jJ,jh,ka]
 ac_rfl
private def OF (R x y:Nat):Nat:=
 (((1<<<8)-1)*A9 ((R+1)*8) (R-(x+y)))<<<((x*R+y)*8)
private def Ph (R x y j:Nat):
  (OF R x y).testBit j=true↔
   ∃ s t,s<R-(x+y)∧t<8∧j=JG R 0 (x+s) (y+s) t:=by
 rw [OF,km,jqb,decide_eq_true_eq,
  XR _ _ (by decide) (by omega)]
 constructor
 ·rintro ⟨h,s,hs,t,ht,he⟩
  exact ⟨s,t,hs,ht,by rw [diag_pos];omega⟩
 ·rintro ⟨s,t,hs,ht,he⟩
  rw [diag_pos] at he
  exact ⟨by omega,s,hs,t,ht,by omega⟩
private def V5 {R:Nat}(m x y j:Nat)(b:0<R):
  (OF R x y*A9 (8*(R*R)) m).testBit j=true↔
   ∃ k s t,k< m∧s<R-(x+y)∧t<8∧j=JG R k (x+s) (y+s) t:=by
 have a (s t:Nat) (hs:s<R-(x+y)) (ht:t<8):
   JG R 0 (x+s) (y+s) t<8*(R*R):=by
  simpa using dO (R:=R) (x:=x+s) (y:=y+s) (by decide:0<1) (by omega) (by omega) ht
 have c:OF R x y<2^(8*(R*R)):=by
  apply jy
  intro i hi
  cases h:(OF R x y).testBit i with
  | false=>rfl
  | true=>
   obtain ⟨s,t,hs,ht,rfl⟩:=(Ph _ _ _ _).mp h
   exact j2 (Nat.not_le_of_lt (a _ _ hs ht) hi)
 rw [J6 (Nat.mul_pos (by decide) (Nat.mul_pos b b)) c]
 constructor
 ·rintro ⟨k,hk,i,_,e,h⟩
  obtain ⟨s,t,hs,ht,rfl⟩:=(Ph _ _ _ _).mp h
  exact ⟨k,s,t,hk,hs,ht,e.trans (Z9 _ _ _ _ _).symm⟩
 ·rintro ⟨k,s,t,hk,hs,ht,rfl⟩
  exact ⟨k,hk,_,a _ _ hs ht,Z9 _ _ _ _ _,
   (Ph _ _ _ _).mpr ⟨s,t,hs,ht,rfl⟩⟩
def Ny (d:Int)(a j:Nat):
  (EO d a).testBit j=true↔∃ i:Nat,(j:Int)=i+d∧a.testBit i=true:=by
 unfold EO
 split
 ·rw [Nat.testBit_shiftRight]
  exact ⟨fun h=>⟨(-d).toNat+j,by omega,h⟩,by
   rintro ⟨i,he,h⟩
   rw [show (-d).toNat+j=i by omega]
   exact h⟩
 ·rw [km,jqb,decide_eq_true_eq]
  constructor
  ·rintro ⟨hle,h⟩;exact ⟨j-d.toNat,by omega,h⟩
  ·rintro ⟨i,he,h⟩
   rw [show j-d.toNat=i by omega]
   exact ⟨by omega,h⟩
private def R6 {R:Nat}(k x y t:Nat)(a:0<R):
  (JG R k y x t:Int)=JG R k x y t+((y:Int)-x)*((R-1)*8:Nat):=by
 have hm (i:Nat):i*((R-1)*8)+8*i=8*(R*i):=by
  rw [← jT,Nat.mul_sub,k1,jqc i R]
  have b:=Nat.mul_le_mul_right i a
  rw [ka] at b
  omega
 rw [Int.sub_mul,← Int.natCast_mul,← Int.natCast_mul]
 simp only [JG,pos,site,if_true,jJ]
 have:=hm x
 have:=hm y
 omega
private def Tv {R:Nat}(m raw j:Nat)(a:0<R):
  (z0w R (A9 (8*(R*R)) m) raw).testBit j=true↔
  ∃ k x y t,k< m∧x<R∧y<R∧t<8∧j=JG R k x y t∧
   raw.testBit (JG R k y x t)=true:=by
 simp only [z0w,zmSel,Bd]
 rw [Zp]
 constructor
 ·rintro ⟨i,hi,h⟩
  let d:=(i:Int)-((R-1:Nat):Int)
  let dx:=(-d).toNat
  let dy:=d.toNat
  change (EO (d*((R-1)*8:Nat))
   (raw &&& (OF R dx dy*A9 (8*(R*R)) m))).testBit j=true at h
  rw [Ny] at h
  obtain ⟨u,f,c⟩:=h
  rw [kh,jqb,V5 m dx dy u a] at c
  obtain ⟨hval,k,s,t,hk,g,ht,rfl⟩:=c
  refine ⟨k,dy+s,dx+s,t,hk,by omega,by omega,ht,?_,hval⟩
  have b:=R6 k (dx+s) (dy+s) t a
  rw [show ((dy+s:Nat):Int)-(dx+s:Nat)=d by unfold dx dy;omega] at b
  omega
 ·rintro ⟨k,x,y,t,hk,hx,hy,ht,rfl,hval⟩
  let i:=R-1+x-y
  refine ⟨i,by unfold i;omega,?_⟩
  let d:=(i:Int)-((R-1:Nat):Int)
  have e:d=(x:Int)-y:=by unfold d i;omega
  change (EO (d*((R-1)*8:Nat))
   (raw &&& (OF R (-d).toNat d.toNat*A9 (8*(R*R)) m))).testBit _=true
  rw [Ny]
  refine ⟨JG R k y x t,by rw [e];exact R6 k y x t a,?_⟩
  rw [kh,jqb,V5 _ _ _ _ a]
  refine ⟨hval,k,min x y,t,hk,by omega,ht,?_⟩
  rw [show (-d).toNat+min x y=y by omega,show d.toNat+min x y=x by omega]
def Yp {R:Nat}(m raw:Nat)(b:0<R):
  let a:=z0w R (A9 (8*(R*R)) m) raw
  a<2^(8*(R*R*m))∧∀ k x y,k< m→x<R→y<R→
   AH a (pos true R k x y)=AH raw (pos true R k y x):=by
 constructor
 ·apply jy
  intro i hi
  cases h:(z0w R (A9 (8*(R*R)) m) raw).testBit i with
  | false=>rfl
  | true=>
   obtain ⟨k,x,y,t,hk,hx,hy,ht,rfl,_⟩:=(Tv _ _ _ b).mp h
   exact j2 (Nat.not_le_of_lt (dO hk hx hy ht) hi)
 ·intro k x y hk hx hy
  apply Mc
  intro t ht
  apply Bool.eq_iff_iff.mpr
  rw [Tv _ _ _ b]
  constructor
  ·rintro ⟨k',x',y',t',_,hx',hy',ht',he,h⟩
   obtain ⟨rfl,rfl,rfl,rfl⟩:=n5 hx hy ht hx' hy' ht' he
   exact h
  ·intro h;exact ⟨k,x,y,t,hk,hx,hy,ht,rfl,h⟩
private def Zz {R m word:Nat}(a:0<R)
  (b:word<2^(8*(R*R*m)))
  (d:∀ k x y,k< m→x<R→y<R→
   AH word (pos true R k x y)=0∨E4 (AH word (pos true R k x y))):
  EI (R*R*m) word:=by
 have c:∀ i,i<R*R*m→AH word i=0∨E4 (AH word i):=by
  intro i hi
  let t:=i%(R*R)
  have hr:=Nat.mul_pos a a
  have e:i/(R*R)< m:=(jm hr).mpr (by rw [jqc];exact hi)
  have f:t<R*R:=Nat.mod_lt i hr
  have g:=(jm a).mpr f
  have h:=Nat.mod_lt t a
  have j:pos true R (i/(R*R)) (t/R) (t%R)=i:=by
   change R*R*(i/(R*R))+(R*(t/R)+t%R)=i
   rw [Nat.div_add_mod t];exact Nat.div_add_mod _ _
  simpa only [j] using d _ _ _ e g h
 refine ⟨⟨b,?_⟩,c⟩
 intro i hi
 have:=c i hi
 unfold E4 at this
 omega
private def JQ {R i:Nat}(a:Bool)(hi:i<R):
 (if a then R-1-i else i)<R:=by split <;> omega
def XG {R m raw:Nat}(f:Frame)(b:0<R)
  (c:EI (R*R*m) raw):
  let a:=orient R (A9 (8*(R*R)) m) f.sw f.fx f.fy raw
  EI (R*R*m) a∧∀ k x y,k< m→x<R→y<R→
   let u:=AO R f ⟨x,y⟩
   AH a (pos true R k x y)=AH raw (pos true R k u.x u.y):=by
 let rep:=A9 (8*(R*R)) m
 let p:=if f.sw then z0w R rep raw else raw
 let q:=if f.fx then xZ R rep p else p
 let s:=if f.fy then yP R rep q else q
 have d:p<2^(8*(R*R*m))∧∀ k x y,k< m→x<R→y<R→
   AH p (pos true R k x y)=
    AH raw (if f.sw then pos true R k y x else pos true R k x y):=by
  by_cases h:f.sw=true
  ·simpa only [p,h,if_true,rep] using Yp m raw b
  ·simp only [p,h,j0,if_false,implies_true,and_true];exact c.1.1
 have e:q<2^(8*(R*R*m))∧∀ k x y,k< m→x<R→y<R→
   AH q (pos true R k x y)=AH p (pos true R k (if f.fx then R-1-x else x) y):=by
  by_cases h:f.fx=true
  ·simpa only [q,h,if_true,rep] using kS m p b
  ·simp only [q,h,j0,if_false,implies_true,and_true];exact d.1
 have g:s<2^(8*(R*R*m))∧∀ k x y,k< m→x<R→y<R→
   AH s (pos true R k x y)=AH q (pos true R k x (if f.fy then R-1-y else y)):=by
  by_cases h:f.fy=true
  ·simpa only [s,h,if_true,rep] using kT m q b
  ·simp only [s,h,j0,if_false,implies_true,and_true];exact e.1
 have eq (k x y:Nat) (hk:k< m) (hx:x<R) (hy:y<R):
   AH s (pos true R k x y)=
    AH raw (if f.sw then
     pos true R k (if f.fy then R-1-y else y) (if f.fx then R-1-x else x)
     else pos true R k (if f.fx then R-1-x else x) (if f.fy then R-1-y else y)):=by
  rw [g.2 k x y hk hx hy,e.2 _ _ _ hk hx (JQ f.fy hy),
   d.2 _ _ _ hk (JQ f.fx hx) (JQ f.fy hy)]
 change EI (R*R*m) s∧∀ k x y,k< m→x<R→y<R→
   let u:=AO R f ⟨x,y⟩
   AH s (pos true R k x y)=AH raw (pos true R k u.x u.y)
 refine ⟨Zz b g.1 ?_,?_⟩
 ·intro k x y hk hx hy
  rw [eq k x y hk hx hy]
  apply c.2
  split
  ·exact KD true hk (JQ f.fy hy) (JQ f.fx hx)
  ·exact KD true hk (JQ f.fx hx) (JQ f.fy hy)
 ·intro k x y hk hx hy
  by_cases h:f.sw=true <;> simpa [AO,z0g,h] using eq k x y hk hx hy
end Bn.Aw
namespace Bn.DE
def G7 (b:Bool)(a i j:Nat):Prop:=
 if b then j=i+a else a≤ i∧j=i-a
def SZ (c:Bool){a b i j k:Nat}
 (h:G7 c a i j)(g:G7 c b j k):
 G7 c (a+b) i k:=by
 cases c <;> simp [G7] at* <;> omega
def VR (b:Bool)(a g i:Nat):
 (shift b a g).testBit i=true↔
  ∃ j,G7 b a i j∧g.testBit j=true:=by
 cases b <;> simp [shift,G7,km,Nat.testBit_shiftRight,Nat.add_comm] <;> (
 constructor
 ·rintro ⟨h,e⟩
  exact ⟨_,⟨h,rfl⟩,e⟩
 ·rintro ⟨j,⟨h,rfl⟩,e⟩
  exact ⟨h,e⟩)
def Wv (e:Bool)(d edge room i:Nat):
 (Bn.AY.zpb e d edge room).testBit i=true↔
  (room.testBit i=true∧edge.testBit i=true)∧
  ∃ j,G7 e d i j∧room.testBit j=true:=by
 rw [Bn.AY.zpb,kh,kh]
 simp only [jqb,VR]
 exact ⟨fun ⟨⟨a,b⟩,c⟩=>⟨⟨a,c⟩,b⟩,fun ⟨⟨a,b⟩,c⟩=>⟨⟨a,c⟩,b⟩⟩
end Bn.DE
namespace Bn.Aw
open Bn.DE
def DU (n:Nat)(c:Bool)(b a:Nat):Prop:=
 ∀ i,i<n→ a.testBit (8*i)=true→ ∃ j,j<n∧G7 c b i j
def Gi (c:Bool)(b a i j:Nat):Prop:=
 a.testBit (8*i)=true∧G7 c b i j
def Walk (e:Nat→Nat→Prop):Nat→Nat→Nat→Prop
 | 0,i,j=>i=j
 | k+1,i,j=> ∃ u,e i u∧Walk e k u j
private def ZT (a:Bool){s i j k:Nat}
 (h:G7 a s i j)(g:G7 a s i k):j=k:=by
 cases a <;> simp [G7] at* <;> omega
private def lU {e:Nat→Nat→Prop}{m n i j k:Nat}
  (h:Walk e m i j)(a:Walk e n j k):Walk e (m+n) i k:=by
 induction m generalizing i with
 | zero=>
  have d:i=j:=h
  subst i
  simpa using a
 | succ m ih=>
  obtain ⟨u,b,c⟩:=h
  rw [show m+1+n=m+n+1 by omega]
  exact ⟨u,b,ih c⟩
def PL (b:Bool)(s a i j:Nat)(h:G7 b s i j):
  AH (shift b (8*s) a) i=AH a j:=by
 cases b with
 | false=>
  have c:s≤ i∧j=i-s:=h
  rcases c with ⟨hi,rfl⟩
  exact Kp a s i hi
 | true=>
  have c:j=i+s:=h
  subst j
  exact Gd a s i
private def qU (a:Bool){s i j:Nat}(h:G7 a s i j):
 G7 a (8*s) (8*i) (8*j):=by
 cases a <;> simp [G7] at* <;> omega
private def W3 (a:Bool){s i k:Nat}
  (h:G7 a (8*s) (8*i) k):∃ j,k=8*j∧G7 a s i j:=by
 cases a with
 | false=>
  have b:8*s≤8*i∧k=8*i-8*s:=h
  exact ⟨i-s,by omega,by simp [G7];omega⟩
 | true=>
  have b:k=8*i+8*s:=h
  exact ⟨i+s,by omega,by simp [G7]⟩
private def XP (b:Bool){s a i j:Nat}(h:G7 b s i j):
  (shift b (8*s) a).testBit (8*i)=true↔a.testBit (8*j)=true:=by
 rw [VR]
 have c:=qU b h
 constructor
 ·rintro ⟨u,hu,hb⟩
  have d:=ZT b hu c
  simpa [d] using hb
 ·intro hb
  exact ⟨_,c,hb⟩
private def kR {n room j:Nat}(a:room<2^(8*n))
  (h:room.testBit (8*j)=true):j<n:=by
 by_cases b:j<n
 ·exact b
 ·have c:room<2^(8*j):=
   jx a (kc (by decide) (by omega))
  rw [ki c] at h
  contradiction
private def OL {n a b:Nat}(c:Aa n a):
 Aa n (a &&& b):=by
 refine ⟨ju ji c.1,?_⟩
 intro i hi
 rw [EK]
 exact jp ji (c.2 i hi)
def Te {n room edge:Nat}(a:Bool)(s:Nat)
  (b:Aa n room):
  Aa n (Bn.AY.zpb a (8*s) edge room)∧
  DU n a s (Bn.AY.zpb a (8*s) edge room):=by
 constructor
 ·exact OL (OL b)
 ·intro i hi c
  obtain ⟨_,k,d,e⟩:=(Wv a (8*s) edge room (8*i)).mp c
  obtain ⟨j,rfl,f⟩:=W3 a d
  exact ⟨j,kR b.1 e,f⟩
private def Wn {n a s i:Nat}(b:Bool)
 (e:DU n b s a)(hi:i<n)
 (h:(a &&& shift b (8*s) a).testBit (8*i)=true):
 ∃ j k,k<n∧Gi b s a i j∧Gi b s a j k:=by
 rw [kh,jqb] at h
 obtain ⟨j,g,f⟩:=e i hi h.1
 have c:=(XP b f).mp h.2
 obtain ⟨k,l,d⟩:=e j g c
 exact ⟨j,k,l,⟨h.1,f⟩,⟨c,d⟩⟩
private def ZI {n a s:Nat}(b:Bool)
 (e:DU n b s a):
 DU n b (s+s) (a &&& shift b (8*s) a):=by
 intro i hi h
 obtain ⟨j,k,f,c,d⟩:=Wn b e hi h
 exact ⟨k,f,SZ b c.2 d.2⟩
private def jP {n a s k i j:Nat}(b:Bool)
 (f:DU n b s a)(hi:i<n)
 (h:Walk (Gi b (s+s) (a &&& shift b (8*s) a)) k i j):
 Walk (Gi b s a) (2*k) i j:=by
 induction k generalizing i with
 | zero=>exact h
 | succ k ih=>
 obtain ⟨u,e,g⟩:=h
 obtain ⟨m,v,l,c,d⟩:=Wn b f hi e.1
 have p:=ZT b (SZ b c.2 d.2) e.2
 subst v
 rw [show 2*(k+1)=2*k+1+1 by omega]
 exact ⟨m,c,⟨u,d,ih l g⟩⟩
private def Ra {n b s c:Nat}(d:Bool)
  (k:Aa n b)(m:DU n d s b)(q:Ao n c):
  Ao n (zp4 (DY n) b (shift d (8*s) c))∧
  ∀ i p,i<n→p<127→AH (zp4 (DY n) b (shift d (8*s) c)) i≤p→
   ∃ j,j<n∧Gi d s b i j∧AH c j≤p:=by
 obtain ⟨f,g⟩:=Nq k (a:=shift d (8*s) c)
  (fun i hi on=>by
   obtain ⟨j,hj,hop⟩:=m i hi ((Bc k hi).2 on)
   rw [PL d s c i j hop]
   exact q.2 j hj)
 refine ⟨f,?_⟩
 intro i p hi hp h
 rw [g i hi] at h
 by_cases l:AH b i=1
 ·have e:=(Bc k hi).2 l
  obtain ⟨j,hj,hop⟩:=m i hi e
  rw [if_pos l,PL d s c i j hop] at h
  exact ⟨j,hj,⟨e,hop⟩,h⟩
 ·rw [if_neg l] at h
  omega
private def smEq {n x r y:Nat} (a:Ao n x)(m:Aa n r)
 (c:∀ i,i<n→AH r i=1→AH y i<128):
 smPick (Bj n) (DY n) x r y=Er (Bj n) (DY n) x (zp4 (DY n) r y):=by
 let w:=y &&& DY n
 let f:=DZ (Bj n) x w &&& r
 let u:=(x+Bj n-w) &&& (f*127)
 let t:=Er (Bj n) (DY n) x (zp4 (DY n) r y)
 have b:Ao n w:=by
  refine ⟨ju Nat.and_le_right (qG n),?_⟩
  intro i hi
  dsimp only [w]
  rw [EK,Zb hi]
  exact ju Nat.and_le_right (by decide)
 have l:Aa n f:=by
  refine ⟨ju Nat.and_le_right m.1,?_⟩
  intro i hi
  dsimp only [f]
  rw [EK]
  exact jp Nat.and_le_right (m.2 i hi)
 obtain ⟨o,z⟩:=lO l
 obtain ⟨p,j⟩:=Nq m c
 obtain ⟨q,k⟩:=Gh a p
 have row (i:Nat) (hi:i<n):AH u i=AH x i-AH t i:=by
  dsimp only [u,t]
  rw [EK,(smDigits a b).2 i hi,z i hi,k i hi,j i hi]
  dsimp only [f]
  rw [EK (DZ (Bj n) x w) r i,(Dt a b).2 i hi]
  have h:=a.2 i hi
  by_cases d:AH r i=1
  ·have e:AH w i=AH y i:=by
    dsimp only [w]
    rw [EK,Zb hi]
    exact jk (n:=7) (c i hi d)
   rw [if_pos d,d,e]
   by_cases v:AH y i≤AH x i
   ·rw [if_pos v,Nat.min_eq_right v,show ((1:Nat) &&& 1)*127=127 by decide]
    exact smLo h v
   ·simp [v,Nat.min_eq_left (show AH x i≤AH y i by omega)]
  ·have e:AH r i=0:=by have:=m.2 i hi;omega
   simp [e,Nat.min_eq_left (show AH x i≤127 by omega)]
 have hu:u<2^(8*n):=ju Nat.and_le_right o
 have H:Ao n (x-u)∧∀ i,i<n→AH (x-u) i=AH x i-AH u i:=by
  have v:=L6 (-1) a.1 hu (fun i hi=>by
   have := a.2 i hi
   simp [Bv,row i hi] <;> omega)
  simpa [Bv] using v.2
 have eq:x-u=t:=by
  apply smExt H.1.1 q.1
  intro i hi
  rw [H.2 i hi,row i hi]
  have le:AH t i≤AH x i:=by
   dsimp only [t]
   rw [k i hi];exact Nat.min_le_left _ _
  exact Nat.sub_sub_self le
 simp only [smPick,Bd]
 rw [←smShift m]
 exact eq
def OW (n fuel s a d:Nat)(c:Bool)
  (z:Aa n a)(t:DU n c s a)(v:Ao n d):
  Ao n (rays c (Bj n) (DY n) fuel (8*s) a d)∧
  ∀ i p,i<n→p<127→AH (rays c (Bj n) (DY n) fuel (8*s) a d) i≤p→
   ∃ k,k<2^fuel∧∃ j,j<n∧Walk (Gi c s a) k i j∧AH d j≤p:=by
 induction fuel generalizing s a d with
 | zero=>
  refine ⟨v,?_⟩
  intro i p hi _ h
  exact ⟨0,by decide,i,hi,rfl,h⟩
 | succ fuel ih=>
  let e:=a &&& shift c (8*s) a
  let b:=zp4 (DY n) a (shift c (8*s) d)
  let update:=Er (Bj n) (DY n) d b
  obtain ⟨B,f⟩:=Ra c z t v
  obtain ⟨l,m⟩:=Gh v B
  have g:rays c (Bj n) (DY n) (fuel+1) (8*s) a d=
    rays c (Bj n) (DY n) fuel (8*(s+s)) e update:=by
   have c0:=smEq (y:=shift c (8*s) d) v z (fun i hi on=>by
    obtain ⟨j,hj,hop⟩:=t i hi ((Bc z hi).2 on)
    rw [PL c s d i j hop]
    exact v.2 j hj)
   simp only [rays,Bd,jJ,e,update,b,c0]
  rw [g]
  have q:=ih (s+s) e update (OL z) (ZI c t) l
  refine ⟨q.1,?_⟩
  intro i p hi hp h
  obtain ⟨k,F,j,w,r,x⟩:=q.2 i p hi hp h
  have A:=jP c t hi r
  have C:min (AH d j) (AH b j)≤p:=by simpa [update,b,m j w] using x
  have G:2^(fuel+1)=(2:Nat)^fuel+2^fuel:=by rw [Nat.pow_succ];omega
  by_cases D:AH d j≤p
  ·exact ⟨2*k,by omega,j,w,A,D⟩
  ·have y:AH b j≤p:=by omega
   obtain ⟨u,x,E,zK⟩:=f j p w hp y
   exact ⟨2*k+1,by omega,u,x,lU A (show Walk (Gi c s a) 1 j u from
    ⟨u,E,rfl⟩),zK⟩
def GD (n b s a d:Nat)(c:Bool)
 (l:Aa n a)(m:DU n c s a)(q:Ao n d)
 (i p:Nat)(hi:i<n)(hp:p<127)
 (h:AH (MH c (Bj n) (DY n) b (8*s) a d) i≤p):
 ∃ k,0<k∧k≤2^b∧∃ j,j<n∧Walk (Gi c s a) k i j∧AH d j≤p:=by
 obtain ⟨hr,zK⟩:=OW n b s a d c l m q
 obtain ⟨_,e⟩:=Ra c l m hr
 obtain ⟨u,r,t,v⟩:=e i p hi hp h
 obtain ⟨k,x,j,w,f,g⟩:=zK u p r hp v
 exact ⟨k+1,by omega,by omega,j,w,⟨u,t,f⟩,g⟩
def GA (n c s a d:Nat)(b:Bool)
 (e:Aa n a)(f:DU n b s a)(g:Ao n d):
 Ao n (MH b (Bj n) (DY n) c (8*s) a d):=
 (Ra b e f (OW n c s a d b e f g).1).1
def Jp (n s a b i p:Nat)(c:Bool):Prop:=
 ∃ k,0<k∧∃ j,j<n∧Walk (Gi c s a) k i j∧AH b j≤p
def Wz (n g vO a b c d e king i p:Nat)
  (B:Aa n a)(v:DU n false 1 a)
  (C:Aa n b)(w:DU n true 1 b)
  (D:Aa n c)(x:DU n false vO c)
  (E:Aa n d)(y:DU n true vO d)
  (l:Ao n e)(A:Ao n king)
  (hi:i<n)(hp:p<127)
  (h:AH (grid (Bj n) (DY n) g (8*vO) a b c d e king) i≤p):
  AH king i≤p∨
   Jp n 1 a e i p false∨
   Jp n 1 b e i p true∨
   Jp n vO c e i p false∨
   Jp n vO d e i p true:=by
 let f:=fun rev s reach=>MH rev (Bj n) (DY n) g (8*s) reach e
 let z:=Er (Bj n) (DY n)
 obtain ⟨F,G⟩:=Gh A (GA n g 1 a e false B v l)
 obtain ⟨H,J⟩:=Gh F (GA n g 1 b e true C w l)
 obtain ⟨K,L⟩:=Gh H (GA n g vO c e false D x l)
 obtain ⟨_,M⟩:=Gh K (GA n g vO d e true E y l)
 simp only [grid,Bd] at h
 change AH (z (z (z (z king (f false 1 a)) (f true 1 b)) (f false vO c)) (f true vO d)) i≤p at h
 rw [M i hi,L i hi,J i hi,G i hi] at h
 simp only [k1] at h
 have q:AH king i≤p∨AH (f false 1 a) i≤p∨AH (f true 1 b) i≤p∨
   AH (f false vO c) i≤p∨AH (f true vO d) i≤p:=by dsimp [f];omega
 rcases q with h0 | h1 | h2 | h3 | h4
 ·exact kr h0
 ·obtain ⟨k,r,_,j,t,u,m⟩:=GD n g 1 a e false B v l i p hi hp h1
  exact ks (kr ⟨k,r,j,t,u,m⟩)
 ·obtain ⟨k,r,_,j,t,u,m⟩:=GD n g 1 b e true C w l i p hi hp h2
  exact ks (ks (kr ⟨k,r,j,t,u,m⟩))
 ·obtain ⟨k,r,_,j,t,u,m⟩:=GD n g vO c e false D x l i p hi hp h3
  exact ks (ks (ks (kr ⟨k,r,j,t,u,m⟩)))
 ·obtain ⟨k,r,_,j,t,u,m⟩:=GD n g vO d e true E y l i p hi hp h4
  exact ks (ks (ks (ks ⟨k,r,j,t,u,m⟩)))
end Bn.Aw
namespace Bn.Aw
open Bn.DE Bn.AY
def BK {m k count i:Nat}(a:k< count)(hi:i< m):
 m*k+i< m*count:=by
 have b:=k0 m (show k+1≤ count from a)
 rw [k2] at b
 omega
def F6 {m a j:Nat}(b:j< m*a):
  ∃ k i,k< a∧i< m∧j=m*k+i:=by
 have hm:0< m:=by
  by_cases c:m=0
  ·simp [c] at b
  ·omega
 exact ⟨j/m,j%m,(jm hm).mpr (by rw [jqc];exact b),
  Nat.mod_lt _ hm,(Nat.div_add_mod j m).symm⟩
private def Xt (x:Nat){i m:Nat}(hi:i< m):
 AH (x<<<(8*m)) i=0:=by
 have e:8*m=8*i+(8+8*(m-i-1)):=by omega
 rw [AH,jqa,e,Nat.pow_add,jqc (2^(8*i)),←jT,
 Nat.mul_div_cancel _ (ke (by decide)),Nat.add_comm 8,Nat.pow_add,←jT]
 exact Nat.mul_mod_left _ _
private def Y0 {m:Nat}{xs:List Nat}(h:∀ x ∈ xs,x<2^(8*m)):
  Dv (8*m) xs<2^(8*(m*xs.length))∧
  ∀ k i,(hk:k<xs.length)→i< m→AH (Dv (8*m) xs) (m*k+i)=AH xs[k] i:=by
 induction xs with
 | nil=>simp [Dv]
 | cons x xs ih=>
  obtain ⟨b,a⟩:=List.forall_mem_cons.mp h
  obtain ⟨d,e⟩:=ih a
  simp only [Dv,List.length_cons]
  constructor
  ·apply kb
   ·rw [k2,jJ]
    exact jx b (kc (by decide) (by omega))
   ·rw [k2,jJ,Nat.pow_add,jqa]
    exact Nat.mul_lt_mul_of_pos_right d (ke (by decide))
  ·intro k i hk hi
   rw [GC]
   cases k with
   | zero=>simp [Xt _ hi]
   | succ k=>
    have c:m≤ m*(k+1)+i:=by rw [k2];omega
    have f:AH x (m*(k+1)+i)=0:=by
     rw [AH,jl (jx b
      (kc (by decide) (k0 8 c)))]
    rw [f,Nat.zero_or,Kp _ _ _ c,
     show m*(k+1)+i-m=m*k+i by rw [k2];omega]
    exact e k i (by omega) hi
def JN {m:Nat}{xs:List Nat}(h:∀ x ∈ xs,x<2^(8*m)):
 Fw (8*m) xs<2^(8*(m*xs.length))∧
 ∀ k i,(hk:k<xs.length)→i< m→AH (Fw (8*m) xs) (m*k+i)=AH xs[k] i:=by
 rw [Eo]
 exact Y0 h
def DQ {m:Nat}{f:Square→Nat}{vN:List Square}
  (h:∀ w ∈ vN,Aa m (f w)):
  Aa (m*vN.length) (BU (8*m) f vN)∧
  ∀ k i,(hk:k<vN.length)→i< m→
   AH (BU (8*m) f vN) (m*k+i)=AH (f vN[k]) i:=by
 have hf:∀ x ∈ vN.map f,x<2^(8*m):=by
  intro x a
  obtain ⟨w,b,rfl⟩:=List.mem_map.mp a
  exact (h w b).1
 obtain ⟨c,d⟩:=JN hf
 have eq (k i:Nat) (hk:k<vN.length) (hi:i< m):
   AH (BU (8*m) f vN) (m*k+i)=AH (f vN[k]) i:=by
  rw [BU,d k i (by simpa using hk) hi,List.getElem_map]
 refine ⟨⟨by simpa [BU] using c,?_⟩,eq⟩
 intro j e
 obtain ⟨k,i,hk,hi,rfl⟩:=F6 e
 rw [eq k i hk hi]
 exact (h _ (jb hk)).2 i hi
def Ea {m a:Nat}(h:Aa m a)(b:Nat):Aa m (a &&& b):=by
 refine ⟨ju ji h.1,?_⟩
 intro i hi
 rw [EK]
 exact jp ji (h.2 i hi)
def Ak (n c b p:Nat):B6 n c b p<2*c+3:=by
 unfold B6
 dsimp only
 split
 ·omega
 ·split <;> omega
def GW (n c:Nat)(b:Square):Aa ((2*c+3)*(2*c+3)) (z02 n c b):=by
 let R:=2*c+3
 have a (lo hi:Nat) (hl:lo≤R) (hh:hi≤R):Aa (R*R) (G9 R lo hi):=by
  apply JK
  intro j e
  obtain ⟨k,g,f⟩:=(Br (by decide:0<AN)).mp e
  have d:=k0 R (show lo+(hi-lo)≤R by omega)
  rw [jJ] at d
  exact ⟨R*lo+k,by omega,by rw [f,jJ 8 (R*lo) k,jT,jqc k];rfl⟩
 exact Ea (Db (Db
  (a _ _ (Nat.le_of_lt (Ak n c b.x 1)) (Ak n c b.x (n-2)))
  (a 0 1 (by omega) (by omega))) (a (R-1) R (by omega) (by omega))) _
def Yo {m s:Nat}{f:Square→Nat}{vN:List Square}{a:Bool}
 (h:∀ w ∈ vN,Aa m (f w)∧DU m a s (f w)):
 Aa (m*vN.length) (BU (8*m) f vN)∧
 DU (m*vN.length) a s (BU (8*m) f vN):=by
 obtain ⟨d,e⟩:=DQ (fun w hw=>(h w hw).1)
 refine ⟨d,?_⟩
 intro j g b
 obtain ⟨k,i,c,hi,rfl⟩:=F6 g
 obtain ⟨hf,l⟩:=h _ (jb c)
 rw [Bc d (BK c hi),e k i c hi,←Bc hf hi] at b
 obtain ⟨t,n,p⟩:=l i hi b
 exact ⟨m*k+t,BK c n,by cases a <;> simp [G7] at p ⊢ <;> omega⟩
def dH {m s k i j t:Nat}{f:Square→Nat}{vN:List Square}{a:Bool}
 (h:∀ w ∈ vN,Aa m (f w)∧DU m a s (f w))
 (g:k<vN.length)(hi:i< m)
 (e:Walk (Gi a s (BU (8*m) f vN)) t (m*k+i) j):
 ∃ v,v< m∧j=m*k+v∧Walk (Gi a s (f vN[k])) t i v:=by
 obtain ⟨p,q⟩:=DQ (fun w e=>(h w e).1)
 obtain ⟨hf,x⟩:=h _ (jb g)
 induction t generalizing i with
 | zero=>exact ⟨i,hi,(show m*k+i=j from e).symm,rfl⟩
 | succ t ih=>
 obtain ⟨u,⟨b,l⟩,c⟩:=e
 rw [Bc p (BK g hi),q k i g hi,←Bc hf hi] at b
 obtain ⟨r,hr,n⟩:=x i hi b
 have A:u=m*k+r:=by cases a <;> simp [G7] at l n <;> omega
 subst u
 obtain ⟨v,y,z,d⟩:=ih hr c
 exact ⟨v,y,z,r,⟨b,n⟩,d⟩
def R9 (R:Nat)(a:KJ):Prop:=
 ∀ w b,EI (R*R) (a w b)
def jY {R:Nat}(f:Frame){s:Square}(a:s.x<R)(b:s.y<R):
 (AO R f s).x<R∧(AO R f s).y<R:=by
 by_cases h:f.sw=true <;> simp [AO,z0g,h] <;> constructor <;> split <;> omega
private def e4 (n c a q:Nat)(f:Bool)
  (hn:2≤n)(b:a<n)(d:q<n):
  B6 n c (if f then n-1-a else a) (if f then n-1-q else q)=
   if f then 2*c+3-1-B6 n c a q else B6 n c a q:=by
 cases f
 ·rfl
 ·simp only [if_true,B6,beq_iff_eq]
  split
  ·split
   ·omega
   ·split <;> omega
  ·split
   ·split
    ·omega
    ·split <;> omega
   ·split
    ·omega
    ·split <;> omega
def LY (n c:Nat)(f:Frame)(u q:Square)
 (hn:2≤n)(g:u.x<n)(i:u.y<n)(d:q.x<n)(e:q.y<n):
 AO (2*c+3) f (AG n c u q)=
  AG n c (AO n f u) (AO n f q):=by
 have a:=e4 n c u.x q.x f.fx hn g d
 have b:=e4 n c u.y q.y f.fy hn i e
 by_cases h:f.sw=true <;> simp [AO,z0g,AG,h,a,b]
def Yr {m f g a b c d e king:Nat}
 (p:Aa m a)(i:DU m false 1 a)
 (q:Aa m b)(j:DU m true 1 b)
 (r:Aa m c)(k:DU m false f c)
 (s:Aa m d)(l:DU m true f d)
 (h:Ao m e)(n:Ao m king):
 Ao m (grid (Bj m) (DY m) g (8*f) a b c d e king):=by
 have t:=(Gh n (GA m g 1 a e false p i h)).1
 have u:=(Gh t (GA m g 1 b e true q j h)).1
 have v:=(Gh u (GA m g f c e false r k h)).1
 simp only [grid,Bd]
 exact (Gh v (GA m g f d e true s l h)).1
private def kd {m a b:Nat}(c:Ao m a)(d:Ao m b):
 Ao m (a ||| b):=by
 refine ⟨kb c.1 d.1,?_⟩
 intro i hi
 rw [GC]
 exact kb (n:=7) (c.2 i hi) (d.2 i hi)
def Od (m room keep q b:Nat):Nat:=
 let all:=A9 8 m
 let reject:=DZ (Bj m) q (all*118) ||| (all ^^^ keep)
 let a:=(all ^^^ reject)*bad
 let c:=(((q &&& a)+all) &&& a) ||| (reject*DG)
 FJ (Bj m) (DY m) c (room*b) &&& (room*bad)
private def kB {m keep q:Nat}
  (d:Aa m keep)(f:Ao m q):
  let all:=A9 8 m
  let reject:=DZ (Bj m) q (all*118) ||| (all ^^^ keep)
  Aa m reject∧∀ i,i< m→
   AH reject i=if AH keep i=1∧AH q i<118 then 0 else 1:=by
 obtain ⟨e,g⟩:=Bp m
 obtain ⟨h,j⟩:=BW e (show 118<128 by decide)
 obtain ⟨k,l⟩:=Dt f h
 refine ⟨Db k (Jg e d),?_⟩
 intro i hi
 rw [GC,IE,l i hi,j i hi,g i hi,ka]
 by_cases c:AH keep i=1
 ·by_cases a:118≤AH q i
  ·simp [c,a,show ¬ AH q i<118 by omega]
  ·simp [c,a,show AH q i<118 by omega]
 ·have b:AH keep i=0:=by have:=d.2 i hi;omega
  simp [b]
  split <;> decide
def YB {m room keep q a:Nat}
  (hr:Aa m room)(u:Aa m keep)(j:Ao m q)(hf:a<128):
  Ao m (Od m room keep q a)∧
  ∀ i,i< m→AH (Od m room keep q a) i=
   if AH room i=1 then
    max (if AH keep i=1∧AH q i<118 then AH q i+1 else 123) a
   else 0:=by
 let all:=A9 8 m
 let reject:=DZ (Bj m) q (all*118) ||| (all ^^^ keep)
 let live:=all ^^^ reject
 let raw:=q &&& (live*bad)
 obtain ⟨l,d⟩:=Bp m
 obtain ⟨n,p⟩:=kB u j
 have s:Aa m live:=Jg l n
 have e (i:Nat) (hi:i< m):AH live i=
   if AH keep i=1∧AH q i<118 then 1 else 0:=by
  unfold live reject all
  rw [IE,p i hi,d i hi]
  split <;> decide
 obtain ⟨v,t⟩:=N6 s j
 have b (i:Nat) (hi:i< m):AH raw i+AH all i<128:=by
  unfold raw all
  rw [d i hi,t i hi,e i hi]
  split
  ·simp only [if_true];omega
  ·simp
 have c:Ao m (raw+all)∧∀ i,i< m→
   AH (raw+all) i=AH raw i+AH all i:=by
  have f:=L6 1 v.1 l.1 (fun i hi=>by
   simpa [Bv] using b i hi)
  simpa [Bv,raw,all] using f
 obtain ⟨w,x⟩:=N6 s c.1
 obtain ⟨y,z⟩:=BW n (show DG<128 by decide)
 obtain ⟨A,B⟩:=BW hr hf
 obtain ⟨C,D⟩:=U9 (kd w y) A
 obtain ⟨E,F⟩:=N6 hr C
 refine ⟨E,?_⟩
 intro i hi
 rw [show AH (Od m room keep q a) i=_ from F i hi,
  D i hi,GC,x i hi,c.2 i hi,z i hi,B i hi,e i hi,p i hi]
 have g:AH all i=1:=d i hi
 have h:AH raw i=if AH live i=1 then AH q i else 0:=t i hi
 rw [g,h,e i hi]
 by_cases r:AH room i=1
 ·by_cases k:AH keep i=1∧AH q i<118 <;> simp [r,k,DG]
 ·simp [r]
def Dx (g:vh)(c:Nat):Nat:=
 let a:=g.all*bad
 let b:=g.all<<< EH
 let vN:=(c &&& g.y8) ||| (a ^^^ g.y8)
 let king:=g.yW.foldl (fun best (shift,inside)=>
 AQ best fun v=>smPick b a v inside (EO shift vN)) a
 grid b a (Nat.log2 g.R+1) (AN*g.R) g.zj g.negY g.zX g.zW vN king
def Ov {m a:Nat}{g:vh}
  (hall:g.all=A9 8 m)(hr:Aa m g.room)(b:Aa m g.keep)
  (c:Ao m (Dx g a)):
  Ao m (En g a)∧
  ∀ i,i< m→AH (En g a) i=
   if AH g.room i=1 then
    max (if AH g.keep i=1∧AH (Dx g a) i<118 then
     AH (Dx g a) i+1 else 123) 5
   else 0:=by
 have e:En g a=Od m g.room g.keep (Dx g a) 5:=by
  simp only [En,Bd,Od,Dx,hall,jqa]
  rfl
 rw [e]
 exact YB hr b c (by decide)
def O8 {m a:Nat}{g:vh}
  (hall:g.all=A9 8 m)(hr:Aa m g.room)(c:Aa m g.keep)
  (d:Ao m (Dx g a)):
  ∀ i,i< m→
   (AH (En g a) i=0∨E4 (AH (En g a) i))∧
   (∀ t,t≤118→AH g.room i=1→AH (En g a) i≤t→
    AH g.keep i=1∧AH (Dx g a) i+1≤t∧5≤t):=by
 intro i hi
 rw [(Ov hall hr c d).2 i hi]
 unfold E4
 constructor
 ·split <;> try omega
  split <;> omega
 ·intro t e b h
  rw [if_pos b] at h
  split at h <;> omega
def PN {d:Int}{i j:Nat}(p:Nat)
  (h:(8:Int)*j+d=8*i):AH (EO d p) i=AH p j:=by
 unfold EO
 by_cases a:d<0
 ·rw [if_pos a,show (-d).toNat=8*(j-i) by omega,Gd]
  rw [show i+(j-i)=j by omega]
 ·rw [if_neg a,show d.toNat=8*(i-j) by omega,Kp _ _ _ (by omega)]
  rw [show i-(i-j)=j by omega]
def Xg (r:Int×Nat)(i j:Nat):Prop:=
 AH r.2 i=1∧(8:Int)*j+r.1=8*i
def RB (m:Nat)(r:Int×Nat):Prop:=
 Aa m r.2∧∀ i,i< m→AH r.2 i=1→ ∃ j,j< m∧(8:Int)*j+r.1=8*i
def QY (m a:Nat)(steps:List (Int×Nat)):Nat:=
 steps.foldl (fun best r=>
 AQ best fun v=>smPick (Bj m) (DY m) v r.2 (EO r.1 a)) (DY m)
def TJ {m b:Nat}{steps:List (Int×Nat)}
  (k:Ao m b)(l:∀ r ∈ steps,RB m r):
  Ao m (QY m b steps)∧
  ∀ i p,i< m→p<127→AH (QY m b steps) i≤p→
   ∃ j,j< m∧AH b j≤p∧∃ r ∈ steps,Xg r i j:=by
 let c:=fun zp8=>Ao m zp8∧
  ∀ i p,i< m→p<127→AH zp8 i≤p→
   ∃ j,j< m∧AH b j≤p∧∃ r ∈ steps,Xg r i j
 change c (QY m b steps)
 unfold QY
 apply List.foldlRecOn (motive:=c)
 ·refine ⟨(BW (Bp m).1 (show 127<128 by decide)).1,?_⟩
  intro i p hi hp h
  rw [Zb hi] at h
  omega
 ·intro d g r hr
  obtain ⟨n,e⟩:=l r hr
  have ok:∀ i,i< m→AH r.2 i=1→AH (EO r.1 b) i<128:=by
   intro i hi hi'
   obtain ⟨j,hj,hs⟩:=e i hi hi'
   rw [PN b hs]
   exact k.2 j hj
  obtain ⟨f,q⟩:=Nq n ok
  rw [Bd,smEq g.1 n ok]
  obtain ⟨hm,s⟩:=Gh g.1 f
  refine ⟨hm,?_⟩
  intro i p hi hp h
  rw [s i hi,q i hi] at h
  by_cases t:AH d i≤p
  ·exact g.2 _ _ hi hp t
  by_cases hi':AH r.2 i=1
  ·obtain ⟨j,hj,hs⟩:=e i hi hi'
   rw [if_pos hi',PN b hs] at h
   exact ⟨j,hj,by omega,r,hr,hi',hs⟩
  ·rw [if_neg hi'] at h
   omega
structure z9 (m live:Nat)(g:vh):Prop where
 hall:g.all=A9 8 m
 mask:g.y8=live*bad
 alive:Aa m live
 room:Aa m g.room
 keep:Aa m g.keep
 steps:∀ r ∈ g.yW,RB m r
 y0:Aa m g.zj∧DU m false 1 g.zj
 y1:Aa m g.negY∧DU m true 1 g.negY
 x0:Aa m g.zX∧DU m false g.R g.zX
 x1:Aa m g.zW∧DU m true g.R g.zW
private def Ut {m a:Nat}{g:vh}(h:z9 m a g)
 (b:Nat):
 let vN:=zp4 (DY m) a b
 Dx g b=
  grid (Bj m) (DY m) (Nat.log2 g.R+1) (8*g.R)
  g.zj g.negY g.zX g.zW vN (QY m vN g.yW):=by
 simp only [Dx,QY,zp4,Bd,h.hall,h.mask,jqa]
 rfl
def Me {m b a:Nat}{g:vh}
  (h:z9 m b g)(d:Ao m a):
  Ao m (Dx g a):=by
 have c:=(Nq h.alive (fun i hi _=>d.2 i hi)).1
 rw [Ut h a]
 exact Yr h.y0.1 h.y0.2 h.y1.1 h.y1.2 h.x0.1 h.x0.2 h.x1.1 h.x1.2 c
  (TJ c h.steps).1
def LQ (a:Bool)(s zpb i j:Nat):Prop:=
 ∃ k,0<k∧Walk (Gi a s zpb) k i j
inductive xg (g:vh)(i j:Nat):Prop where
 | king (r:Int×Nat):r ∈ g.yW→Xg r i j→xg g i j
 | y0:LQ false 1 g.zj i j→xg g i j
 | y1:LQ true 1 g.negY i j→xg g i j
 | x0:LQ false g.R g.zX i j→xg g i j
 | x1:LQ true g.R g.zW i j→xg g i j
def Ve {m b a i t:Nat}{g:vh}
  (h:z9 m b g)(q:Ao m a)(hi:i< m)
  (v:t≤118)(hr:AH g.room i=1)(w:AH (En g a) i≤t):
  AH g.keep i=1∧5≤t∧
   ∃ j,j< m∧AH b j=1∧AH a j+1≤t∧xg g i j:=by
 have x:=Me h q
 obtain ⟨y,A,hf⟩:=(O8 h.hall h.room h.keep x i hi).2 t v hr w
 refine ⟨y,hf,?_⟩
 let vN:=zp4 (DY m) b a
 obtain ⟨u,z⟩:=Nq h.alive (fun j hj _=>q.2 j hj)
 obtain ⟨e,f⟩:=TJ u h.steps
 have c (j:Nat) (hj:j< m) (hl:AH vN j≤t-1) (hm:xg g i j):
   ∃ j,j< m∧AH b j=1∧AH a j+1≤t∧xg g i j:=by
  unfold vN at hl
  rw [z j hj] at hl
  split at hl
  ·exact ⟨j,hj,by assumption,by omega,hm⟩
  ·omega
 have take (rev:Bool) (s zpb:Nat) (lift:∀ j,LQ rev s zpb i j→xg g i j)
   (ha:Jp m s zpb vN i (t-1) rev):
   ∃ j,j< m∧AH b j=1∧AH a j+1≤t∧xg g i j:=by
  obtain ⟨k,n,j,hj,l,hl⟩:=ha
  exact c j hj hl (lift j ⟨k,n,l⟩)
 have d:AH (Dx g a) i≤t-1:=by omega
 rw [Ut h a] at d
 rcases Wz m _ _ _ _ _ _ _ _ i (t-1) h.y0.1 h.y0.2 h.y1.1 h.y1.2
  h.x0.1 h.x0.2 h.x1.1 h.x1.2 u e hi (by omega) d with h0|h1|h2|h3|h4
 ·obtain ⟨j,hj,hl,r,p,hm⟩:=f i _ hi (by omega:t-1<127) h0
  exact c j hj hl (.king r p hm)
 ·exact take _ _ _ (fun _=> .y0) h1
 ·exact take _ _ _ (fun _=> .y1) h2
 ·exact take _ _ _ (fun _=> .x0) h3
 ·exact take _ _ _ (fun _=> .x1) h4
def D6 (rows a x0 y0:Nat):List Square:=
 (jqd rows).flatMap fun i=>
 (jqd a).map fun j=>(⟨x0+i,y0+j⟩:Square)
private def YS (rows a x0 y0:Nat):
 D6 (rows+1) a x0 y0=D6 rows a x0 y0++
  (jqd a).map (fun j=>(⟨x0+rows,y0+j⟩:Square)):=by
 simp [D6,List.range_succ,List.flatMap_append]
def DS (rows a x0 y0:Nat):
 (D6 rows a x0 y0).length=a*rows:=by
 induction rows with
 | zero=>simp [D6]
 | succ r ih=>simp [YS,ih,k2]
def JX {rows a x y:Nat}(x0 y0:Nat)(c:x< rows)(b:y< a):
 (D6 rows a x0 y0)[a*x+y]'(by rw [DS];exact BK c b)=
  (⟨x0+x,y0+y⟩:Square):=by
 induction rows with
 | zero=>omega
 | succ r ih=>
 simp only [YS]
 by_cases h:x< r
 ·rw [List.getElem_append_left (by rw [DS];exact BK h b)]
  exact ih h
 ·have d:x=r:=by omega
  subst x
  rw [List.getElem_append_right (by rw [DS];omega),List.getElem_map,
  List.getElem_range]
  simp only [DS,Nat.add_sub_cancel_left]
def R4 (m rows a x0 y0:Nat)(d:Int×Int)(w:Square):Nat:=
 let u:=(w.x:Int)+d.1
 let v:=(w.y:Int)+d.2
 if decide ((x0:Int)≤ u∧u<x0+rows∧(y0:Int)≤v∧v<y0+a)
 then A9 8 m else 0
def JT (m rows a x0 y0:Nat)(d:Int×Int):Int×Nat:=
 (-((a:Int)*d.1+d.2)*((8*m:Nat):Int),
 BU (8*m) (R4 m rows a x0 y0 d) (D6 rows a x0 y0))
def M6 (m:Nat):Aa m 0:=⟨ke (by decide),by simp [AH]⟩
private def j8 (m rows a x0 y0:Nat)(d:Int×Int)(w:Square):
 Aa m (R4 m rows a x0 y0 d w):=by
 unfold R4
 dsimp only
 split
 ·exact (Bp m).1
 ·exact M6 _
private def Y7 (m a x y i u v:Nat)(dx dy:Int)
  (c:(u:Int)=x+dx)(d:(v:Int)=y+dy):
  (8:Int)*((m*(a*u+v)+i:Nat):Int)+
   -((a:Int)*dx+dy)*((8*m:Nat):Int)=8*((m*(a*x+y)+i:Nat):Int):=by
 have e:((a*u+v:Nat):Int)=((a*x+y:Nat):Int)+((a:Int)*dx+dy):=by
  simp only [Int.natCast_add,Int.natCast_mul,c,d,Int.mul_add]
  omega
 rw [Int.natCast_add (m*(a*u+v)) i,Int.natCast_mul m (a*u+v),e,
  Int.mul_add (m:Int) _ _,Int.natCast_add (m*(a*x+y)) i,
  Int.natCast_mul m (a*x+y),Int.neg_mul,Int.natCast_mul 8 m]
 have b (z:Int):z*((8:Nat):Int)*m=8*((m:Int)*z):=by
  change z*8*m=8*((m:Int)*z)
  ac_rfl
 rw [←Int.mul_assoc ((a:Int)*dx+dy) ((8:Nat):Int) _,b]
 omega
def Pa {m rows cols x0 y0 k i:Nat}{d:Int×Int}
  (f:k<(D6 rows cols x0 y0).length)(hi:i< m)
  (a:AH (JT m rows cols x0 y0 d).2 (m*k+i)=1):
  ∃ l,∃ hl:l<(D6 rows cols x0 y0).length,
   (8:Int)*((m*l+i:Nat):Int)+(JT m rows cols x0 y0 d).1=8*((m*k+i:Nat):Int)∧
   ((D6 rows cols x0 y0)[l].x:Int)=(D6 rows cols x0 y0)[k].x+d.1∧
   ((D6 rows cols x0 y0)[l].y:Int)=(D6 rows cols x0 y0)[k].y+d.2:=by
 have g:=(DQ (vN:=D6 rows cols x0 y0)
  (fun w _=>j8 m rows cols x0 y0 d w)).2 k i f hi
 change AH (JT m rows cols x0 y0 d).2 _=_ at g
 rw [g] at a
 have b:=f
 rw [DS] at b
 obtain ⟨x,y,j,n,rfl⟩:=F6 b
 rw [JX x0 y0 j n] at a
 unfold R4 at a
 dsimp only at a
 split at a
 ·rename_i h
  have r:=of_decide_eq_true h
  let u:=((x:Int)+d.1).toNat
  let v:=((y:Int)+d.2).toNat
  have p:u< rows:=by dsimp [u];omega
  have q:v< cols:=by dsimp [v];omega
  have c:(u:Int)=x+d.1:=by dsimp [u];omega
  have e:(v:Int)=y+d.2:=by dsimp [v];omega
  refine ⟨cols*u+v,by rw [DS];exact BK p q,
   Y7 _ _ _ _ _ _ _ _ _ c e,?_⟩
  rw [JX x0 y0 p q,JX x0 y0 j n]
  dsimp only
  omega
 ·simp [AH] at a
def Xd (m rows a x0 y0:Nat)(d:Int×Int):
 RB (m*(D6 rows a x0 y0).length) (JT m rows a x0 y0 d):=by
 refine ⟨(DQ (fun w _=>j8 m rows a x0 y0 d w)).1,?_⟩
 intro j c b
 obtain ⟨k,i,e,hi,rfl⟩:=F6 c
 obtain ⟨l,f,g,_⟩:=Pa e hi b
 exact ⟨_,BK f hi,g⟩
def LI (R:Nat)(b w:Square):Nat:=if sep w b then z01 R else 0
def Qv (n c:Nat)(b w:Square):Nat:=
 FZ (2*c+3) (AG n c b w) (AG n c b b)
def Tk (n c:Nat)(b w:Square):Nat:=
 let R:=2*c+3
 LI R b w &&& Qv n c b w &&&
 (z01 R ^^^ attack R (AG n c b w) (AG n c b b)) &&& z02 n c b
def K4 (n c:Nat)(b:Square)(a:Bool)(s edge:Nat)(w:Square):Nat:=
 zpb a (8*s) (z01 (2*c+3) ^^^ edge) (Qv n c b w)
def Mx (n c:Nat)(b:Square)(vN:List Square)
 (steps:List (Int×Nat)):vh:=
 let R:=2*c+3
 let vO:=8*(R*R)
 let rep:=A9 vO vN.length
 let rays:=fun rev s e=>BU vO (K4 n c b rev s e) vN
 ⟨R,z01 R*rep,z02 n c b*rep,BU vO (LI R b) vN*bad,
 BU vO (Tk n c b) vN,steps,
 rays false 1 (FQ R 0 0 R),rays true 1 (FQ R (R-1) 0 R),
 rays false R (FU R 0 0 R),rays true R (FU R (R-1) 0 R)⟩
def Gp:List (Int×Int):=
 [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]
def d9 (n c:Nat)(b w:Square):
 Aa ((2*c+3)*(2*c+3)) (Qv n c b w):=
 NC _ _ _ (Ak n c b.x w.x) (Ak n c b.y w.y)
 (Ak n c b.x b.x) (Ak n c b.y b.y)
def Tj (n c:Nat)(b:Square)(a:Bool)(s e:Nat)(w:Square):
 Aa ((2*c+3)*(2*c+3)) (K4 n c b a s e w)∧
 DU ((2*c+3)*(2*c+3)) a s (K4 n c b a s e w):=
 Te a s (d9 n c b w)
def Oa (R:Nat)(b w:Square):Aa (R*R) (LI R b w):=by
 unfold LI
 split
 ·exact DH _
 ·exact M6 _
def VQ (n c:Nat)(b w:Square):
 Aa ((2*c+3)*(2*c+3)) (Tk n c b w):=
 Ea (Ea (Ea (Oa _ _ _) _) _) _
def Xb (n c:Nat)(b:Square)(vN:List Square)
 (steps:List (Int×Nat))
 (d:∀ r ∈ steps,RB ((2*c+3)*(2*c+3)*vN.length) r):
 let R:=2*c+3
 z9 (R*R*vN.length) (BU (8*(R*R)) (LI R b) vN)
  (Mx n c b vN steps):=by
 let R:=2*c+3
 have hm:0<R*R:=Nat.mul_pos (by omega) (by omega)
 have a (rev:Bool) (s e:Nat):=
 Yo (vN:=vN) (fun w _=>Tj n c b rev s e w)
 exact ⟨JR 8 (R*R) vN.length (by decide) hm,rfl,
 (DQ (fun w _=>Oa R b w)).1,
 (Jm vN.length hm (GW n c b)).1,
 (DQ (fun w _=>VQ n c b w)).1,d,
 a false 1 (FQ R 0 0 R),a true 1 (FQ R (R-1) 0 R),
 a false R (FU R 0 0 R),a true R (FU R (R-1) 0 R)⟩
structure z11 (n c:Nat)(b:Square)(vN:List Square)(g:x7):Prop where
 hR:g.R=2*c+3
 hs:g.vO=8*((2*c+3)*(2*c+3))
 hp:g.rep=A9 (8*((2*c+3)*(2*c+3))) vN.length
 hall:g.all=A9 8 ((2*c+3)*(2*c+3)*vN.length)
 hr:Aa ((2*c+3)*(2*c+3)*vN.length) g.reject
 hm:Aa ((2*c+3)*(2*c+3)*vN.length) g.mate
 zK:g.x5<128
 hreply:∀ r ∈ g.xB,r.inputs.length=vN.length∧
 Aa ((2*c+3)*(2*c+3)*vN.length) r.legal∧
 (b.x≤ r.u.x+1∧r.u.x≤b.x+1)∧(b.y≤ r.u.y+1∧r.u.y≤b.y+1)∧
 r.delta=(B3 n r.u:Int)-B3 n b
def Lc (n c:Nat)(b u w:Square):Nat:=
 let R:=2*c+3
 if BT c b w && sep w u then
 z02 n c b &&& (z01 R ^^^ attack R (AG n c b w) (AG n c b u))
 else 0
def Gz (n c:Nat)(b u w:Square):Nat:=
 if BT c b w && sep w u then bit (2*c+3) (AG n c b u) else 0
def Lg (n c:Nat)(b:Square)(vN:List Square)(u:Square):vT:=
 let f:=zp0 n u
 let inputs:=vN.map fun w=>
 if BT c b w && sep w u then some (AO n f w,AO n f u) else none
 ⟨u,BU (8*((2*c+3)*(2*c+3))) (Lc n c b u) vN,
 (B3 n u:Int)-B3 n b,inputs,f.sw,f.fx,f.fy⟩
def RP (n c:Nat)(b w:Square):Nat:=
 let R:=2*c+3
 if BT c b w then bit R (AG n c b w) ||| bit R (AG n c b b) |||
 (z01 R ^^^ z02 n c b) else z01 R
def OM (n c:Nat)(b w:Square):Nat:=
 attack (2*c+3) (AG n c b w) (AG n c b b)
def Je (f:Square→Nat)(us:List Square):Nat:=
 us.foldl (fun acc u=>acc ||| f u) 0
def DB (n c:Nat)(b:Square)(vN:List Square):x7:=
 let R:=2*c+3
 let vO:=8*(R*R)
 let rep:=A9 vO vN.length
 let all:=rep*z01 R
 let us:=zp1 n b
 let e:=Je (fun u=>(Lg n c b vN u).legal) us
 let d:=Je (fun u=>BU vO (Gz n c b u) vN) us
 let a:=BU vO (RP n c b) vN ||| d
 let f:=all ^^^ e
 let check:=BU vO (OM n c b) vN
 ⟨R,vO,rep,all,a ||| (f &&& (all ^^^ check)),
 f &&& check &&& (all ^^^ a),max 4 (48-B3 n b),
 (us.map (Lg n c b vN)).reverse⟩
def KX (n c:Nat)(b u w:Square):
 Aa ((2*c+3)*(2*c+3)) (Lc n c b u w):=by
 unfold Lc
 dsimp only
 split
 ·exact Ea (GW n c b) _
 ·exact M6 _
private def RI (n c:Nat)(b u:Square):
 Aa ((2*c+3)*(2*c+3)) (bit (2*c+3) (AG n c b u)):=
 GO _ _ (Ak n c b.x u.x) (Ak n c b.y u.y)
def Ld (n c:Nat)(b u w:Square):
 Aa ((2*c+3)*(2*c+3)) (Gz n c b u w):=by
 unfold Gz
 split
 ·exact RI _ _ _ _
 ·exact M6 _
def TA (n c:Nat)(b w:Square):
  Aa ((2*c+3)*(2*c+3)) (RP n c b w):=by
 unfold RP
 dsimp only
 split
 ·exact Db (Db (RI _ _ _ _) (RI _ _ _ _))
   (Jg (DH _) (GW n c b))
 ·exact DH _
def Kk {m:Nat}{f:Square→Nat}{us:List Square}
  (h:∀ u ∈ us,Aa m (f u)):
  Aa m (Je f us)∧
  ∀ i,i< m→(AH (Je f us) i=1↔∃ u ∈ us,AH (f u) i=1):=by
 have c (acc:Nat) (ha:Aa m acc):
   let b:=us.foldl (fun a u=>a ||| f u) acc
   Aa m b∧∀ i,i< m→
    (AH b i=1↔AH acc i=1∨∃ u ∈ us,AH (f u) i=1):=by
  induction us generalizing acc with
  | nil=>simp [ha]
  | cons u us ih=>
   obtain ⟨d,g⟩:=List.forall_mem_cons.mp h
   have e:=Db ha d
   obtain ⟨j,k⟩:=ih g _ e
   refine ⟨j,?_⟩
   intro i hi
   rw [List.foldl_cons,k i hi,←Bc e hi,kl,j1,Bc ha hi,
    Bc d hi]
   simp [or_assoc]
 simpa [Je,show ∀ i,AH 0 i=0 by simp [AH]] using c 0 (M6 m)
private def kL {n:Nat}{b u:Square}(h:u ∈ zp1 n b):
 (b.x≤u.x+1∧u.x≤b.x+1)∧(b.y≤u.y+1∧u.y≤b.y+1):=by
 obtain ⟨x,y⟩:=u
 obtain ⟨⟨dx,dy⟩,a,c⟩:=List.mem_filterMap.mp h
 simp only [Option.ite_none_right_eq_some,jqb,decide_eq_true_eq,
 Option.some.injEq,Square.mk.injEq] at c
 simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at a
 dsimp only
 simp only [or_false] at a
 rcases a with h|h|h|h|h|h|h|h <;> omega
def ON (n c:Nat)(b:Square)(vN:List Square)(u:Square):
 Aa ((2*c+3)*(2*c+3)*vN.length) (Lg n c b vN u).legal:=
 (DQ (vN:=vN) (fun w _=>KX n c b u w)).1
def Jx {n c:Nat}{b:Square}{vN:List Square}{r:vT}:
 r ∈ (DB n c b vN).xB↔
  ∃ u ∈ zp1 n b,Lg n c b vN u=r:=
 List.mem_reverse.trans List.mem_map
def I9 (n c:Nat)(b:Square)(vN:List Square):
  z11 n c b vN (DB n c b vN):=by
 let R:=2*c+3
 let m:=R*R
 let all:=A9 (8*m) vN.length*z01 R
 have e:all=A9 8 (m*vN.length):=by
  unfold all
  rw [jqc]
  exact JR 8 m vN.length (by decide) (Nat.mul_pos (by omega) (by omega))
 have f:Aa (m*vN.length) all:=by rw [e];exact (Bp _).1
 have a:=(Kk (us:=zp1 n b) (fun u _=>ON n c b vN u)).1
 have cap:=(Kk (us:=zp1 n b) (fun u _=>
  (DQ (vN:=vN) (fun w _=>Ld n c b u w)).1)).1
 have inv:=Db (DQ (vN:=vN) (fun w _=>TA n c b w)).1 cap
 have d:=Jg f a
 refine ⟨rfl,rfl,rfl,e,Db inv (Ea d _),
  Ea (Ea d _) _,?_,?_⟩
 ·change max 4 (48-B3 n b)<128
  omega
 ·intro r hr
  obtain ⟨u,g,rfl⟩:=Jx.mp hr
  obtain ⟨h,i⟩:=kL g
  exact ⟨List.length_map _,ON _ _ _ _ _,h,i,rfl⟩
def KY {n c k:Nat}{b s:Square}{vN:List Square}
  (e:k<vN.length)(f:s.x<2*c+3)(g:s.y<2*c+3)
  (h:AH (DB n c b vN).reject
   ((2*c+3)*(2*c+3)*k+ix (2*c+3) s)=0):
  (z02 n c b).testBit (8*ix (2*c+3) s)=true∧s≠AG n c b vN[k]:=by
 let R:=2*c+3
 let i:=ix R s
 have hi:i<R*R:=BK f g
 have d:AH (BU (8*(R*R)) (RP n c b) vN) (R*R*k+i)≤0:=by
  rw [←h]
  simp only [DB,GC]
  exact jp Nat.left_le_or Nat.left_le_or
 have j:=(DQ (vN:=vN) (fun w _=>TA n c b w)).2 k i e hi
 rw [j] at d
 have a:(RP n c b vN[k]).testBit (8*i)≠true:=by
  rw [ne_eq,Bc (TA n c b vN[k]) hi]
  omega
 have hall:(z01 R).testBit (8*i)=true:=
  (Eb (by decide:0<AN)).mpr ⟨i,hi,jqc _ _⟩
 unfold RP at a
 dsimp only at a
 split at a
 ·rw [kl,kl,Nat.testBit_xor,hall] at a
  constructor
  ·change (z02 n c b).testBit (8*i)=true
   cases hbit:(z02 n c b).testBit (8*i) with
   | false=>simp [hbit] at a
   | true=>rfl
  ·intro eq
   have l:(bit R (AG n c b vN[k])).testBit (8*i)=true:=by
    rw [←eq]
    simp [i,bit,AN,km]
   exact a ((j1 _ _).mpr (.inl ((j1 _ _).mpr (.inl l))))
 ·exact j2 (a hall)
def JE (n c:Nat)(b:Square)(vN:List Square)(d:KJ)
 (a:vT→Nat):Prop:=
 let M:=(2*c+3)*(2*c+3)
 ∀ u ∈ zp1 n b,
 let f:=zp0 n u
 let raw:=a (Lg n c b vN u)
 EI (M*vN.length) raw∧∀ k,(hk:k<vN.length)→ ∀ j,j<M→
  let q:=AH raw (M*k+j)
  let p:=AH (d (AO n f vN[k]) (AO n f u)) j
  5≤q→q≤118→5≤p∧p≤q
def Lx (n c:Nat)(b:Square)(vN:List Square){d:KJ}{a:vT→Nat}
 (e:JE n c b vN d a):
 let g:=DB n c b vN
 ∀ r ∈ g.xB,SO n c vN.length b g a r:=by
 have h:=I9 n c b vN
 dsimp only
 intro r hr
 obtain ⟨m,f,i,j,k⟩:=h.hreply r hr
 refine ⟨f,i,j,k,?_⟩
 obtain ⟨u,l,rfl⟩:=Jx.mp hr
 exact (XG (zp0 n u) (show 0<2*c+3 by omega) (e u l).1).1
def Lh (n c:Nat)(b:Square)(vN:List Square){f:KJ}{a:vT→Nat}
  (j:JE n c b vN f a):
  let R:=2*c+3
  let g:=DB n c b vN
  let e:=Fn n c b g a
  Ao (R*R*vN.length) e∧
  ∀ i,i<R*R*vN.length→ ∀ t,t≤118→AH e i≤t→
   AH g.reject i=0∧(AH g.mate i=1→ g.x5≤t):=by
 have h:=I9 n c b vN
 have d:=Lx n c b vN j
 obtain ⟨k,l⟩:=Ql h.hall h.hr h.hm h.zK
  (fun r hr=>(PS h.hall h.hp (d r hr)).1)
 refine ⟨k,?_⟩
 intro i hi t m hp
 obtain ⟨p,hm,_⟩:=l i hi t m hp
 exact ⟨p,hm⟩
private def bY {n:Nat}{b u:Square}(h:u ∈ zp1 n b):
 u.x<n∧u.y<n:=by
 obtain ⟨x,y⟩:=u
 obtain ⟨⟨dx,dy⟩,_,a⟩:=List.mem_filterMap.mp h
 simp only [Option.ite_none_right_eq_some,jqb,decide_eq_true_eq,
 Option.some.injEq,Square.mk.injEq] at a
 dsimp only
 omega
def TB {n c k t:Nat}{b q u:Square}{vN:List Square}{C:KJ}{a:vT→Nat}
  (B:JE n c b vN C a)(hn:2≤n)(z:k<vN.length)
  (l:q.x<n)(m:q.y<n)(F:t≤118)
  (e:AH (Fn n c b (DB n c b vN) a)
   (Dw n c k b q)≤t)
  (A:u ∈ zp1 n b)
  (G:(Lc n c b u vN[k]).testBit (8*ix (2*c+3) (AG n c b q))=true):
  let f:=zp0 n u
  let v:=AO n f u
  let p:=AH (C (AO n f vN[k]) v)
   (ix (2*c+3) (AG n c v (AO n f q)))
  5≤p∧p≤118∧B3 n u+p≤B3 n b+t:=by
 let R:=2*c+3
 let g:=DB n c b vN
 let r:=Lg n c b vN u
 let i:=ix R (AG n c b q)
 have hi:i<R*R:=BK (Ak n c b.x q.x) (Ak n c b.y q.y)
 have h:=I9 n c b vN
 have hr:r ∈ g.xB:=Jx.mpr ⟨u,A,rfl⟩
 have H:=(DQ (vN:=vN) (fun w _=>KX n c b u w)).2 k i z hi
 have J:AH r.legal (R*R*k+i)=1:=
  H.trans ((Bc (KX n c b u vN[k]) hi).mp G)
 have j:=Lx n c b vN B
 have K:=(XI h.hall h.hp h.hr h.hm h.zK j).2
  k q t z l m F e
 have d:=K.2.2 r hr J
 obtain ⟨L,M⟩:=bY A
 let s:=AG n c u q
 let f:=zp0 n u
 have D:s.x<R:=Ak n c u.x q.x
 have E:s.y<R:=Ak n c u.y q.y
 have N:=(XG f (show 0<R by unfold R;omega) (B u A).1).2 k s.x s.y z D E
 obtain ⟨O,P⟩:=jY f D E
 have hp:AH (Ie g a r) (Dw n c k r.u q)=
   AH (a r) (R*R*k+ix R (AO R f s)):=N
 dsimp only at d
 rw [hp] at d
 obtain ⟨lo,le⟩:=(B u A).2 k z _ (BK O P) d.1 d.2.1
 dsimp only [s,R] at lo le d
 rw [LY n c f u q hn L M l m] at lo le d
 exact ⟨lo,jp le d.2.1,jp (Nat.add_le_add_left le _) d.2.2⟩
def Gq (n:Nat):Nat:=(1<<< n)-1
def W9 (w r m x:Nat):Nat:=
 AQ x fun x=>
 AQ (Gq w*A9 (w*r) m) fun low=>
 (jqd r).foldl (fun a i=>a ||| (((x >>> (i*w)) &&& low)<<<((r-1-i)*w))) 0
private def szM (w r i:Nat):Int×Nat:=
 let d:Int:=(i:Int)- (↑(r-1:Nat))
 let dx:=(-d).toNat
 let dy:=d.toNat
 let a:=Gq w*A9 ((r+1)*w) (r-(dx+dy))
 (d*((r-1)*w:Nat),a<<<((dx*r+dy)*w))
def MZ (w r x:Nat):Nat:=
 AQ x fun x=>(jqd (2*r-1)).foldl (fun a i=>
 let m:=szM w r i
 a|||EO m.1 (x&&&m.2)) 0
set_option maxHeartbeats 0 in
private def MZb:List (Int×Nat):=eval% (jqd 33).map (szM 3528 17)
set_option maxHeartbeats 0 in
private def MZok:MZb=(jqd 33).map (szM 3528 17):=by decide+kernel
private def MZf (x:Nat):Nat:=
 AQ x fun x=>MZb.foldl (fun a m=>a|||EO m.1 (x&&&m.2)) 0
private def MZe (x:Nat):MZf x=MZ 3528 17 x:=by
 simp only [MZf,MZ,Bd,MZok,List.foldl_map]
def OU (sw fx fy:Bool)(raw:Nat):Nat:=
 let a:=if sw then MZf raw else raw
 let b:=if fx then W9 (3528*17) 17 1 a else a
 if fy then W9 3528 17 17 b else b
def Qk (b u:Square)(x:Nat):Nat:=
 let dx:=(u.x:Int)-b.x
 let dy:=(u.y:Int)-b.y
 let c:=dx*17+dy
 let all:=Gq (3528*289)
 let a:=Gq 3528*A9 (3528*17) 17
 let d:=if dy=0 then all else all ^^^ (if dy<0 then a<<<(3528*16) else a)
 EO (c*3528) x &&& d
def BL (x y j:Nat):=441*(17*x+y)+j
private def Oc (a t:Nat):
  (MZ 3528 17 a).testBit t=true↔
   ∃ x y s,x<17∧y<17∧s<3528∧t=(x*17+y)*3528+s∧
    a.testBit ((y*17+x)*3528+s)=true:=by
 simp only [MZ,szM,Bd,Gq]
 rw [Zp]
 simp only [Ny,kh,km,jqb,decide_eq_true_eq,
  XR _ _ (by decide:0<3528) (by decide:3528≤(17+1)*3528)]
 constructor
 ·rintro ⟨i,hi,u,he,h,hle,k,hk,s,hs,eu⟩
  let d:Int:=(i:Int)-16
  refine ⟨d.toNat+k,(-d).toNat+k,s,by unfold d;omega,by unfold d;omega,hs,
   by unfold d;omega,?_⟩
  rwa [show u=(((-d).toNat+k)*17+(d.toNat+k))*3528+s by unfold d;omega] at h
 ·rintro ⟨x,y,s,hx,hy,hs,rfl,h⟩
  refine ⟨16+x-y,by omega,(y*17+x)*3528+s,by omega,h,by omega,
   min x y,by omega,s,hs,by omega⟩
def Xz {raw:Nat}(f:Frame)(h:raw<2^(3528*289)):
  let v:=OU f.sw f.fx f.fy raw
  v<2^(3528*289)∧∀ x y j,x<17→y<17→j<441→
   let p:=AO 17 f ⟨x,y⟩
   AH v (BL x y j)=AH raw (BL p.x p.y j):=by
 let a:=if f.sw then MZ 3528 17 raw else raw
 let b:=if f.fx then zp2 (8*(441*17)) 17 1 a else a
 let c:=if f.fy then zp2 (8*441) 17 17 b else b
 have i:a<2^(3528*289)∧∀ x y j,x<17→y<17→j<441→
   AH a (BL x y j)=AH raw
    (if f.sw then BL y x j else BL x y j):=by
  unfold a;split
  ·constructor
   ·apply jy
    intro t l
    apply Bool.eq_false_iff.mpr
    rw [Ne,Oc]
    rintro ⟨x,y,s,hx,hy,hs,he,_⟩;omega
   ·intro x y j hx hy hj
    apply Mc
    intro t l
    apply Bool.eq_iff_iff.mpr
    rw [Oc]
    unfold BL
    constructor
    ·rintro ⟨u,v,s,hu,hv,hs,he,hb⟩
     rwa [show (v*17+u)*3528+s=8*(441*(17*y+x)+j)+t by omega] at hb
    ·intro m
     exact ⟨x,y,8*j+t,hx,hy,by omega,by omega,by rwa [show (y*17+x)*3528+(8*j+t)=
      8*(441*(17*y+x)+j)+t by omega]⟩
  ·exact ⟨h,fun _ _ _ _ _ _=>rfl⟩
 have hb:b<2^(3528*289)∧∀ x y j,x<17→y<17→j<441→
   AH b (BL x y j)=AH a
    (BL (if f.fx then 16-x else x) y j):=by
  unfold b;split
  ·obtain ⟨d,g⟩:=Nr 1 a (by decide:0<441*17) (by decide:0<17)
   rw [show 8*(441*17*17*1)=3528*289 by decide] at d
   refine ⟨d,?_⟩
   intro x y j hx hy hj
   have he:=g 0 x (441*y+j) (by decide) hx (by omega)
   have e (p:Nat):zpd (441*17) 17 0 p (441*y+j)=BL p y j:=by
    unfold zpd BL;omega
   rwa [e,e] at he
  ·exact ⟨i.1,fun _ _ _ _ _ _=>rfl⟩
 have k:c<2^(3528*289)∧∀ x y j,x<17→y<17→j<441→
   AH c (BL x y j)=AH b
    (BL x (if f.fy then 16-y else y) j):=by
  unfold c;split
  ·obtain ⟨d,g⟩:=Nr 17 b (by decide:0<441) (by decide:0<17)
   rw [show 8*(441*17*17)=3528*289 by decide] at d
   refine ⟨d,?_⟩
   intro x y j hx hy hj
   have he:=g x y j hx hy hj
   have e (p:Nat):zpd 441 17 x p j=BL x p j:=by
    unfold zpd BL;omega
   rwa [e,e] at he
  ·exact ⟨hb.1,fun _ _ _ _ _ _=>rfl⟩
 have eq:OU f.sw f.fx f.fy raw=c:=by
  simp only [OU,MZe,W9,Gq,Bd,c,b,a,zp2]
 rw [eq]
 refine ⟨k.1,?_⟩
 intro x y j hx hy hj
 rw [k.2 x y j hx hy hj,hb.2 _ _ _ hx (by split <;> omega) hj,
  i.2 _ _ _ (by split <;> omega) (by split <;> omega) hj]
 simp only [AO,z0g]
 split <;> rfl
private def nO (i j:Nat)(hi:i<17):
 ((Gq 3528*A9 (3528*17) 17)<<<(3528*i)).testBit j=true↔
  ∃ x s,x<17∧s<3528∧j=3528*(17*x+i)+s:=by
 rw [km,jqb,decide_eq_true_eq,Gq,
 XR _ _ (by decide) (by decide)]
 constructor
 ·rintro ⟨_,x,hx,s,hs,h⟩;exact ⟨x,s,hx,hs,by omega⟩
 ·rintro ⟨x,s,hx,hs,h⟩;exact ⟨by omega,x,hx,s,hs,by omega⟩
private def V8 {x y j t i:Nat}(a:x<17)(b:y<17)
 (c:j<441)(d:t<8)(hi:i<17):
 ((Gq 3528*A9 (3528*17) 17)<<<(3528*i)).testBit
  (8*BL x y j+t)=decide (y=i):=by
 apply Bool.eq_iff_iff.mpr
 rw [nO _ _ hi,decide_eq_true_eq]
 unfold BL
 constructor
 ·rintro ⟨p,s,hp,hs,e⟩;omega
 ·intro e;exact ⟨x,8*j+t,a,by omega,by omega⟩
def IL (b w:Square):
 BT 9 b w=true↔b.x≤ w.x+8∧w.x≤b.x+8∧b.y≤ w.y+8∧w.y≤b.y+8:=by
 rw [BT,decide_eq_true_eq]
 omega
private def aD {n a i:Nat}(b:a<2^n)(hi:n≤ i):
 a.testBit i≠true:=by
 rw [ki (jx b (kc (by decide) hi))]
 decide
def Ym (b u w:Square){a j:Nat}
  (z:b.y≤u.y+1∧u.y≤b.y+1)(r:BT 9 b w=true)
  (s:a<2^(3528*289))(g:j<441):
  AH (Qk b u a) (BL (w.x+8-b.x) (w.y+8-b.y) j)=
   if BT 9 u w then AH a (BL (w.x+8-u.x) (w.y+8-u.y) j) else 0:=by
 let x:=w.x+8-b.x
 let y:=w.y+8-b.y
 simp only [IL] at r ⊢
 have l:x<17:=by unfold x;omega
 have c:y<17:=by unfold y;omega
 have d (p:Prop) [Decidable p] (i:Nat):
   (if p then AH a i else 0)=AH (if p then a else 0) i:=by split <;> simp [AH]
 rw [d]
 apply Mc
 intro t m
 let k:=8*BL x y j+t
 have hi:k<3528*289:=by unfold k BL;omega
 have n:(Gq (3528*289)).testBit k=true:=by
  simp only [Gq,jqa,ka,kn,
   decide_eq_true_eq,hi]
 have q:=V8 l c g m (by decide:0<17)
 rw [Nat.mul_zero,Nat.shiftLeft_zero] at q
 have v:=V8 l c g m (by decide:16<17)
 rw [Qk,kh]
 have f:(if (u.y:Int)-b.y=0 then Gq (3528*289) else
   Gq (3528*289) ^^^ (if (u.y:Int)-b.y<0 then
    (Gq 3528*A9 (3528*17) 17)<<<(3528*16) else
    Gq 3528*A9 (3528*17) 17)).testBit k=
    decide (u.y≤ w.y+8∧w.y≤u.y+8):=by
  dsimp only [k] at*
  split
  ·rw [n,eq_comm,decide_eq_true_eq];unfold y at*;omega
  rw [Nat.testBit_xor,n]
  split
  ·rw [v];by_cases e:y=16
   ·simp [e,show ¬(u.y≤ w.y+8∧w.y≤u.y+8) by unfold y at*;omega]
   ·simp [e,show u.y≤ w.y+8∧w.y≤u.y+8 by unfold y at*;omega]
  ·rw [q];by_cases e:y=0
   ·simp [e,show ¬(u.y≤ w.y+8∧w.y≤u.y+8) by unfold y at*;omega]
   ·simp [e,show u.y≤ w.y+8∧w.y≤u.y+8 by unfold y at*;omega]
 rw [f]
 apply Bool.eq_iff_iff.mpr
 rw [jqb,decide_eq_true_eq,Ny]
 dsimp only [k,x,y,BL]
 split
 ·constructor
  ·rintro ⟨⟨i,he,hh⟩,_⟩
   rwa [show i=8*(441*(17*(w.x+8-u.x)+(w.y+8-u.y))+j)+t by omega] at hh
  ·intro h;refine ⟨⟨_,?_,h⟩,by omega⟩;omega
 ·simp only [Nat.zero_testBit,j0,iff_false]
  rintro ⟨⟨i,he,hh⟩,c⟩
  exact aD s (by omega) hh
def Lz (n c:Nat)(b w:Square)(i:Nat)(u:Square)(j:Nat):Prop:=
 let R:=2*c+3
 (j=i∧∃ d ∈ Gp,(u.x:Int)=w.x+d.1∧(u.y:Int)=w.y+d.2)∨
 (u=w∧
 (LQ false 1 (K4 n c b false 1 (FQ R 0 0 R) w) i j∨
  LQ true 1 (K4 n c b true 1 (FQ R (R-1) 0 R) w) i j∨
  LQ false R (K4 n c b false R (FU R 0 0 R) w) i j∨
  LQ true R (K4 n c b true R (FU R (R-1) 0 R) w) i j))
def Xc {n c rows a x0 y0 k i t:Nat}{b:Square}
  {steps:List (Int×Nat)}
  (u:∀ r ∈ steps,∃ d ∈ Gp,r=JT ((2*c+3)*(2*c+3)) rows a x0 y0 d)
  (j:k<(D6 rows a x0 y0).length)(hi:i<(2*c+3)*(2*c+3))
  (h:xg (Mx n c b (D6 rows a x0 y0) steps)
   ((2*c+3)*(2*c+3)*k+i) t):
  let vN:=D6 rows a x0 y0
  let m:=(2*c+3)*(2*c+3)
  ∃ l v,∃ hl:l<vN.length,v< m∧t=m*l+v∧Lz n c b vN[k] i vN[l] v:=by
 let vN:=D6 rows a x0 y0
 let R:=2*c+3
 let m:=R*R
 have rook (rev:Bool) (s e:Nat)
   (f:∀ v,LQ rev s (K4 n c b rev s e vN[k]) i v→
    Lz n c b vN[k] i vN[k] v)
   (hw:LQ rev s (BU (8*m) (K4 n c b rev s e) vN) (m*k+i) t):
   ∃ l v,∃ hl:l<vN.length,v< m∧t=m*l+v∧Lz n c b vN[k] i vN[l] v:=by
  obtain ⟨p,hp,g⟩:=hw
  obtain ⟨v,x,y,q⟩:=dH (fun w _=>Tj n c b rev s e w) j hi g
  exact ⟨k,v,j,x,y,f v ⟨p,hp,q⟩⟩
 cases h with
 | king r hr hm=>
  obtain ⟨d,z,rfl⟩:=u r hr
  obtain ⟨l,hl,e,A,B⟩:=Pa j hi hm.1
  have C:t=m*l+i:=by
   have D:=hm.2
   change t=(2*c+3)*(2*c+3)*l+i
   omega
  exact ⟨l,i,hl,hi,C,.inl ⟨rfl,d,z,A,B⟩⟩
 | y0 hw=>exact rook false 1 (FQ R 0 0 R) (fun _ h=> .inr ⟨rfl,.inl h⟩) hw
 | y1 hw=>exact rook true 1 (FQ R (R-1) 0 R) (fun _ h=> .inr ⟨rfl,.inr (.inl h)⟩) hw
 | x0 hw=>exact rook false R (FU R 0 0 R) (fun _ h=> .inr ⟨rfl,.inr (.inr (.inl h))⟩) hw
 | x1 hw=>
  exact rook true R (FU R (R-1) 0 R)
   (fun _ h=> .inr ⟨rfl,.inr (.inr (.inr h))⟩) hw
def O7 (n c:Nat)(b:Square)(vN:List Square)(g:vh):Prop:=
 let m:=(2*c+3)*(2*c+3)
 ∀ post,Ao (m*vN.length) post→
 EI (m*vN.length) (En g post)∧
 ∀ k i t,(hk:k<vN.length)→i< m→t≤118→
  (z02 n c b).testBit (8*i)=true→
  AH (En g post) (m*k+i)≤t→
  ∃ l v,∃ hl:l<vN.length,v< m∧sep vN[l] b=true∧
  AH post (m*l+v)+1≤t∧Lz n c b vN[k] i vN[l] v
end Bn.Aw
namespace OMA.Bq
open OMA.S_oeis_a225552
def Clear (a:ℤ→Prop)(lo hi:ℤ):Prop:=
 lo<hi∧∀ z,lo<z→z<hi→ ¬ a z
private def Wf (c:ℤ→Prop)(a b:ℤ):
  Clear c a b↔∃ k:ℕ,1≤k∧b=a+k∧
   ∀ j:ℕ,1≤j→j<k→ ¬ c (a+j):=by
 constructor
 ·rintro ⟨h,hc⟩
  refine ⟨(b-a).toNat,by omega,by omega,?_⟩
  intro j f d
  exact hc _ (by omega) (by omega)
 ·rintro ⟨k,hk,rfl,hc⟩
  refine ⟨by omega,?_⟩
  intro z g i
  have e:z=a+((z-a).toNat:ℤ):=by omega
  rw [e]
  exact hc _ (by omega) (by omega)
private def Wd (c:ℤ→Prop)(a b:ℤ):
  Clear c b a↔∃ k:ℕ,1≤k∧b=a-k∧
   ∀ j:ℕ,1≤j→j<k→ ¬ c (a-j):=by
 constructor
 ·rintro ⟨h,hc⟩
  refine ⟨(a-b).toNat,by omega,by omega,?_⟩
  intro j f d
  exact hc _ (by omega) (by omega)
 ·rintro ⟨k,hk,rfl,hc⟩
  refine ⟨by omega,?_⟩
  intro z g i
  have e:z=a-((a-z).toNat:ℤ):=by omega
  rw [e]
  exact hc _ (by omega) (by omega)
def Ek (a:ℤ×ℤ→Prop)(q s:ℤ×ℤ):Prop:=
 (q.2=s.2∧(Clear (fun x=>a (x,q.2)) q.1 s.1∨
 Clear (fun x=>a (x,q.2)) s.1 q.1))∨
 (q.1=s.1∧(Clear (fun y=>a (q.1,y)) q.2 s.2∨
 Clear (fun y=>a (q.1,y)) s.2 q.2))
def Dh (e:ℤ×ℤ→Prop)(q s:ℤ×ℤ):
  Slide e q s↔Ek e q s:=by
 constructor
 ·rintro ⟨d,hd,k,hk,heq,y6⟩
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with (rfl | rfl | rfl | rfl)
  ·have h:s.2=q.2:=by simpa using congrArg kv heq
   have hs:s.1=q.1+(k:ℤ):=by simpa using congrArg ku heq
   refine kr ⟨h.symm,kr ((Wf _ _ _).mpr ⟨k,hk,hs,?_⟩)⟩
   intro j b a
   simpa using y6 j b a
  ·have h:s.2=q.2:=by simpa using congrArg kv heq
   have hs:s.1=q.1-(k:ℤ):=by simpa [sub_eq_add_neg] using congrArg ku heq
   refine kr ⟨h.symm,ks ((Wd _ _ _).mpr ⟨k,hk,hs,?_⟩)⟩
   intro j b a
   simpa [sub_eq_add_neg] using y6 j b a
  ·have h:s.1=q.1:=by simpa using congrArg ku heq
   have hs:s.2=q.2+(k:ℤ):=by simpa using congrArg kv heq
   refine ks ⟨h.symm,kr ((Wf _ _ _).mpr ⟨k,hk,hs,?_⟩)⟩
   intro j b a
   simpa using y6 j b a
  ·have h:s.1=q.1:=by simpa using congrArg ku heq
   have hs:s.2=q.2-(k:ℤ):=by simpa [sub_eq_add_neg] using congrArg kv heq
   refine ks ⟨h.symm,ks ((Wd _ _ _).mpr ⟨k,hk,hs,?_⟩)⟩
   intro j b a
   simpa [sub_eq_add_neg] using y6 j b a
 ·intro h
  rcases h with ⟨hy,hp | hn⟩ | ⟨hx,hp | hn⟩
  ·obtain ⟨k,hk,hs,c⟩:=(Wf _ _ _).mp hp
   refine ⟨(1,0),by simp [dirs],k,hk,?_,?_⟩
   ·exact kt (by simpa using hs) (by simpa using hy.symm)
   ·intro j b a
    simpa using c j b a
  ·obtain ⟨k,hk,hs,c⟩:=(Wd _ _ _).mp hn
   refine ⟨(-1,0),by simp [dirs],k,hk,?_,?_⟩
   ·exact kt (by simpa [sub_eq_add_neg] using hs) (by simpa using hy.symm)
   ·intro j b a
    simpa [sub_eq_add_neg] using c j b a
  ·obtain ⟨k,hk,hs,c⟩:=(Wf _ _ _).mp hp
   refine ⟨(0,1),by simp [dirs],k,hk,?_,?_⟩
   ·exact kt (by simpa using hx.symm) (by simpa using hs)
   ·intro j b a
    simpa using c j b a
  ·obtain ⟨k,hk,hs,c⟩:=(Wd _ _ _).mp hn
   refine ⟨(0,-1),by simp [dirs],k,hk,?_,?_⟩
   ·exact kt (by simpa using hx.symm) (by simpa [sub_eq_add_neg] using hs)
   ·intro j b a
    simpa [sub_eq_add_neg] using c j b a
def Ol (a q b:ℤ×ℤ):
 Attacked a q b↔Ek (fun s=>s=a) q b:=
 by
 unfold Attacked Reach
 exact Dh _ _ _
private def QF (w:ℤ×ℤ)(a lo hi:ℤ):
  Clear (fun x=>(x,a)=w) lo hi↔
   lo<hi∧¬ (w.2=a∧lo< w.1∧w.1<hi):=by
 constructor
 ·rintro ⟨h,hc⟩
  refine ⟨h,?_⟩
  rintro ⟨he,hl,hh⟩
  exact hc w.1 hl hh (kt rfl he.symm)
 ·rintro ⟨h,hc⟩
  refine ⟨h,fun x hl hh he=>hc ⟨?_,?_,?_⟩⟩
  ·exact (congrArg kv he).symm
  ·simpa only [← congrArg ku he] using hl
  ·simpa only [← congrArg ku he] using hh
private def Sh (w:ℤ×ℤ)(a lo hi:ℤ):
  Clear (fun y=>(a,y)=w) lo hi↔
   lo<hi∧¬ (w.1=a∧lo< w.2∧w.2<hi):=by
 constructor
 ·rintro ⟨h,hc⟩
  refine ⟨h,?_⟩
  rintro ⟨he,hl,hh⟩
  exact hc w.2 hl hh (kt he.symm rfl)
 ·rintro ⟨h,hc⟩
  refine ⟨h,fun y hl hh he=>hc ⟨?_,?_,?_⟩⟩
  ·exact (congrArg ku he).symm
  ·simpa only [← congrArg kv he] using hl
  ·simpa only [← congrArg kv he] using hh
def Rays (n:ℕ)(w b q:ℕ×ℕ):Prop:=
 let a:=if w.2=b.2∧w.1<b.1 then w.1+1 else 0
 let c:=if w.2=b.2∧b.1< w.1 then w.1 else n
 let d:=if w.1=b.1∧w.2<b.2 then w.2+1 else 0
 let e:=if w.1=b.1∧b.2< w.2 then w.2 else n
 (q.2=b.2∧((a≤q.1∧q.1<b.1)∨(b.1<q.1∧q.1<c)))∨
 (q.1=b.1∧((d≤q.2∧q.2<b.2)∨(b.2<q.2∧q.2<e)))
private def Lk (n:ℕ)(b c d:ℕ)(a:Prop) [Decidable a]
  (hr:d<n) (hne:a→d≠b):
  ((if a∧b<c then b+1 else 0)≤d∧d<c)∨
   (c<d∧d<(if a∧c< b then b else n))↔
  (d<c∧¬ (a∧d< b∧b<c))∨
   (c<d∧¬ (a∧c< b∧b<d)):=by
 by_cases e:a
 ·have f:=hne e
  by_cases h:b<c <;> by_cases h':c< b <;>
   simp [e,h,h'] <;> omega
 ·simp [e,hr]
def Xi (n:ℕ)(w b q:ℕ×ℕ)
  (d:q.1<n)(e:q.2<n)(c:q≠w):
  Rays n w b q↔
   Attacked ((w.1:ℤ),(w.2:ℤ)) ((q.1:ℤ),(q.2:ℤ)) ((b.1:ℤ),(b.2:ℤ)):=by
 unfold Rays
 rw [Ol]
 unfold Ek
 simp only [QF,Sh,Int.ofNat_lt,Int.ofNat_inj]
 apply or_congr
 ·constructor
  ·rintro ⟨h,hcases⟩
   refine ⟨h,?_⟩
   have a (hs:w.2=b.2):q.1≠w.1:=
    fun he=>c (kt he (h.trans hs.symm))
   simpa [h] using (Lk n w.1 b.1 q.1 (w.2=b.2) d a).mp hcases
  ·rintro ⟨h,hcases⟩
   refine ⟨h,(Lk n w.1 b.1 q.1 (w.2=b.2) d ?_).mpr ?_⟩
   ·intro hs he
    exact c (kt he (h.trans hs.symm))
   ·simpa [h] using hcases
 ·constructor
  ·rintro ⟨h,hcases⟩
   refine ⟨h,?_⟩
   have a (hs:w.1=b.1):q.2≠w.2:=
    fun he=>c (kt (h.trans hs.symm) he)
   simpa [h] using (Lk n w.2 b.2 q.2 (w.1=b.1) e a).mp hcases
  ·rintro ⟨h,hcases⟩
   refine ⟨h,(Lk n w.2 b.2 q.2 (w.1=b.1) e ?_).mpr ?_⟩
   ·intro hs he
    exact c (kt (h.trans hs.symm) he)
   ·simpa [h] using hcases
def DA (w q b:ℤ×ℤ):
 Attacked w q b↔
 (q.2=b.2∧
  ((q.1<b.1∧¬ (w.2=q.2∧q.1< w.1∧w.1<b.1))∨
  (b.1<q.1∧¬ (w.2=q.2∧b.1< w.1∧w.1<q.1))))∨
 (q.1=b.1∧
  ((q.2<b.2∧¬ (w.1=q.1∧q.2< w.2∧w.2<b.2))∨
  (b.2<q.2∧¬ (w.1=q.1∧b.2< w.2∧w.2<q.2)))):=by
 rw [Ol]
 simp only [Ek,QF,Sh]
abbrev Point:=ℤ×ℤ
structure z06 (n:ℕ) where
 move:Point→Point
 inv:∀ p,move (move p)=p
 board:∀ p,OnBoard n (move p)↔OnBoard n p
 king:∀ a b,KAdj (move a) (move b)↔KAdj a b
 rays:∀ (blk:Point→Prop) (a b:Point),
 Ek blk (move a) (move b)↔Ek (fun p=>blk (move p)) a b
namespace z06
def inj {n:ℕ}(f:z06 n){x y:Point}:
  f.move x=f.move y↔x=y:=by
 constructor
 ·intro h
  have a:=congrArg f.move h
  simpa only [f.inv] using a
 ·exact congrArg f.move
def ne {n:ℕ}(f:z06 n){x y:Point}:
 f.move x≠f.move y↔x≠y:=not_congr f.inj
def rook {n:ℕ}(f:z06 n)(c:Point→Prop)(a b:Point):
 Reach c (f.move a) (f.move b)↔Reach (fun p=>c (f.move p)) a b:=by
 unfold Reach
 rw [Dh,Dh]
 exact f.rays c a b
def check {n:ℕ}(f:z06 n)(w q b:Point):
 Attacked (f.move w) (f.move q) (f.move b)↔Attacked w q b:=by
 unfold Attacked
 rw [f.rook]
 simp only [f.inj]
def white {n:ℕ}(f:z06 n)(w q b a q':Point):
 WMove n (f.move w) (f.move q) (f.move b) (f.move a) (f.move q')↔
  WMove n w q b a q':=by
 unfold WMove
 rw [f.rook]
 simp only [f.inj,f.ne,f.board,f.king]
def black {n:ℕ}(f:z06 n)(w q b b':Point):
 BMove n (f.move w) (f.move q) (f.move b) (f.move b')↔
  BMove n w q b b':=by
 unfold BMove
 simp only [f.inj,f.ne,f.board,f.king,f.check]
private def pZ {n:ℕ}(f:z06 n)(k:ℕ)(w q b:Point):
  Win n k w q b→Win n k (f.move w) (f.move q) (f.move b):=by
 induction k generalizing w q b with
 | zero=>exact j2
 | succ k ih=>
  rintro ⟨w',q',hm,hns,hall⟩
  refine ⟨f.move w',f.move q',(f.white _ _ _ _ _).mpr hm,?_,?_⟩
  ·rcases hns with h | ⟨b',h⟩
   ·exact kr ((f.check _ _ _).mpr h)
   ·exact ks ⟨f.move b',(f.black _ _ _ _).mpr h⟩
  ·intro b' c
   have a:BMove n w' q' b (f.move b'):=
    (f.black _ _ _ _).mp (by simpa only [f.inv] using c)
   obtain ⟨d,e⟩:=hall _ a
   refine ⟨?_,?_⟩
   ·intro h
    exact d (by rw [h,f.inv])
   ·simpa only [f.inv] using ih w' q' (f.move b') e
def win {n:ℕ}(f:z06 n)(k:ℕ)(w q b:Point):
 Win n k (f.move w) (f.move q) (f.move b)↔Win n k w q b:=
 ⟨fun h=>by simpa only [f.inv] using f.pZ k _ _ _ h,f.pZ k _ _ _⟩
end z06
def swap (p:Point):Point:=(p.2,p.1)
def xZ (m:ℤ)(p:Point):Point:=(m-p.1,p.2)
def Nz (n:ℕ):z06 n where
 move:=swap
 inv:=fun _=>rfl
 board:=by intro p;simp [OnBoard,swap];tauto
 king:=by
  rintro ⟨ax,ay⟩ ⟨bx,byy⟩
  simp [KAdj,swap,Prod.mk.injEq]
  tauto
 rays:=by intro blk a b;unfold Ek swap;tauto
private def ZE (c:ℤ→Prop)(m a b:ℤ):
  Clear c (m-b) (m-a)↔Clear (fun z=>c (m-z)) a b:=by
 constructor
 ·rintro ⟨h,hc⟩
  exact ⟨by omega,fun z hl hr=>hc _ (by omega) (by omega)⟩
 ·rintro ⟨h,hc⟩
  refine ⟨by omega,fun z hl hr=> ?_⟩
  have d:=hc (m-z) (by omega) (by omega)
  simpa only [show m-(m-z)=z by omega] using d
private def qA (m:ℤ)(c:Point→Prop)(a b:Point):
 Ek c (xZ m a) (xZ m b)↔
  Ek (fun p=>c (xZ m p)) a b:=by
 have h:m-a.1=m-b.1↔a.1=b.1:=by omega
 unfold Ek xZ
 rw [ZE,ZE,h]
 tauto
def OJ (n:ℕ):z06 n where
 move:=xZ ((n:ℤ)-1)
 inv:=by intro p;apply kt <;> simp [xZ]
 board:=by
  intro p
  unfold OnBoard xZ
  dsimp
  omega
 king:=by
  intro a b
  have h:((n:ℤ)-1-a.1)-((n:ℤ)-1-b.1)=b.1-a.1:=by omega
  have d:((n:ℤ)-1-a.1=(n:ℤ)-1-b.1)↔a.1=b.1:=by omega
  have hn:xZ ((n:ℤ)-1) a≠xZ ((n:ℤ)-1) b↔a≠b:=by
   constructor
   ·intro c e
    exact c (congrArg _ e)
   ·intro c e
    apply c
    exact kt (d.mp (congrArg ku e)) (by simpa [xZ] using congrArg (fun p:Point=>p.2) e)
  unfold KAdj
  rw [hn]
  simp only [xZ,h,abs_sub_comm b.1 a.1]
 rays:=qA _
def qg (n k:ℕ)(w q b:Point):
 Win n k (swap (xZ ((n:ℤ)-1) (swap w)))
  (swap (xZ ((n:ℤ)-1) (swap q))) (swap (xZ ((n:ℤ)-1) (swap b)))↔
  Win n k w q b:=
 ((Nz n).win _ _ _ _).trans
 (((OJ n).win _ _ _ _).trans ((Nz n).win _ _ _ _))
end OMA.Bq
namespace Bn.D9
def clip (c u:Int):Int:=max (-c) (min c u)
def Oz (c u:Int)(a:-c≤ u)(b:u≤ c):
 clip c u=u:=by
 simp [clip,Int.min_eq_right b,Int.max_eq_right a]
def Iv (c u:Int)(b:0≤ c)(a:c≤ u):
 clip c u=c:=by
 simp [clip,Int.min_eq_left a,Int.max_eq_right (by omega:-c≤ c)]
def Ju (c u:Int)(b:0≤ c)(a:u≤ -c):
 clip c u=-c:=by
 simp [clip,Int.min_eq_right (by omega:u≤ c),Int.max_eq_left a]
def qw (c u:Int)(a:0≤ c):
  clip c (-u)=-clip c u:=by
 by_cases h:c≤ u
 ·rw [Iv c u a h,Ju c (-u) a (by omega)]
 ·by_cases b:u≤ -c
  ·rw [Ju c u a b,Iv c (-u) a (by omega)]
   omega
  ·rw [Oz c u (by omega) (by omega),
     Oz c (-u) (by omega) (by omega)]
def encode (c n b p:Int):Int:=
 if p=0 then -(c+1) else if p=n-1 then c+1 else clip c (p-b)
def jV (c n b d p:Int)(h:p=0∨p=n-1):
 encode c n (b+d) p=encode c n b p:=by
 rcases h with rfl | rfl <;> simp [encode]
def ZJ (c n b p:Int)(a:0≤ c)(hn:2≤n):
  encode c n (n-1-b) (n-1-p)=-encode c n b p:=by
 by_cases d:p=0
 ·subst p
  have h:n-1≠0:=by omega
  simp [encode,h]
 ·by_cases e:p=n-1
  ·subst p
   have h:n-1≠0:=by omega
   simp [encode,h]
  ·have f:n-1-p≠0:=by omega
   have g:n-1-p≠n-1:=by omega
   simpa [encode,d,e,f,g,show n-1-p-(n-1-b)=-(p-b) by omega] using
    qw c (p-b) a
def Ho (c u:Int)(a:0≤ c):-c≤ clip c u∧clip c u≤ c:=by
 by_cases h:c≤ u
 ·rw [Iv c u a h];omega
 ·by_cases b:u≤ -c
  ·rw [Ju c u a b];omega
  ·rw [Oz c u (by omega) (by omega)];omega
private def XU (c u v:Int)(lo:-c<v)(hi:v< c):
  (clip c u<v↔u<v)∧(v< clip c u↔v< u):=by
 have a:0≤ c:=by omega
 by_cases h:c≤ u
 ·rw [Iv c u a h];omega
 ·by_cases b:u≤ -c
  ·rw [Ju c u a b];omega
  ·rw [Oz c u (by omega) (by omega)];omega
def F5 (c n b p q:Int)(e:0≤ c)(hn:2≤n)
  (hp:0≤p∧p<n)(g:0≤q∧q<n)
  (a:q=0∨q=n-1∨(-c<q-b∧q-b< c)):
  (encode c n b p<encode c n b q↔p<q)∧
  (encode c n b q<encode c n b p↔q<p):=by
 have i:=Ho c (p-b) e
 have j:=Ho c (q-b) e
 by_cases d:p=0 <;> by_cases hpN:p=n-1 <;>
  by_cases hq0:q=0 <;> by_cases hqN:q=n-1 <;>
  simp only [encode,d,hpN,hq0,hqN,if_true,if_false] <;>
  try omega
 rcases a with h|h|⟨l,u⟩
 ·exact (hq0 h).elim
 ·exact (hqN h).elim
 ·rw [Oz c (q-b) (by omega) (by omega)]
  obtain ⟨f,hr⟩:=XU c (p-b) (q-b) l u
  rw [f,hr]
  omega
def J7 (c n b p q:Int)(d:0≤ c)(hn:2≤n)
  (hp:0≤p∧p<n)(e:0≤q∧q<n)
  (a:q=0∨q=n-1∨(-c<q-b∧q-b< c)):
  encode c n b p=encode c n b q↔p=q:=by
 obtain ⟨f,hr⟩:=F5 c n b p q d hn hp e a
 constructor
 ·intro g
  have h:p<q∨p=q∨q<p:=by omega
  rcases h with h|h|h
  ·have hh:=f.mpr h
   omega
  ·exact h
  ·have hh:=hr.mpr h
   omega
 ·rintro rfl
  rfl
def Ja (c n b d source dest:Int):Prop:=
 if source=-(c+1)∨source=c+1 then dest=source else
 dest=clip c (source-d)∨
 (dest=source∧
  ((source=c∧d=1∧b+c+1<n-1)∨
  (source=-c∧d=-1∧c+2≤b)))
def Vm (c n b d p:Int)(k:1≤ c)(_hn:2≤n)
  (hp:0≤p∧p<n)(l:-1≤d)(m:d≤1):
  Ja c n b d (encode c n b p) (encode c n (b+d) p):=by
 by_cases f:p=0
 ·simp [Ja,encode,f]
 ·by_cases g:p=n-1
  ·subst p
   have a:n-1≠0:=by omega
   simp [Ja,encode,a]
  ·have q:=Ho c (p-b) (by omega)
   have h:¬ (clip c (p-b)=-(c+1)∨clip c (p-b)=c+1):=by omega
   simp only [Ja,encode,f,g,if_false,h,
    show p-(b+d)=p-b-d by omega]
   by_cases i:p-b > c
   ·rw [Iv c (p-b) (by omega) (by omega),
      Iv c (p-b-d) (by omega) (by omega)]
    by_cases e:d=1
    ·exact ks ⟨rfl,kr ⟨rfl,e,by omega⟩⟩
    ·exact kr (Iv c (c-d) (by omega) (by omega)).symm
   ·by_cases j:p-b< -c
    ·rw [Ju c (p-b) (by omega) (by omega),
       Ju c (p-b-d) (by omega) (by omega)]
     by_cases e:d=-1
     ·exact ks ⟨rfl,ks ⟨rfl,e,by omega⟩⟩
     ·exact kr (Ju c (-c-d) (by omega) (by omega)).symm
    ·rw [Oz c (p-b) (by omega) (by omega)]
     exact kr rfl
def Qa (c n b p:Int)(f:1≤ c)(hn:2≤n):
  encode c n b p=-(c+1)↔p=0:=by
 have g:=Ho c (p-b) (by omega)
 by_cases a:p=0
 ·simp [encode,a]
 ·by_cases e:p=n-1
  ·have d:c+1≠-(c+1):=by omega
   rw [encode,if_neg a,if_pos e]
   exact iff_of_false d a
  ·have d:clip c (p-b)≠-(c+1):=by omega
   rw [encode,if_neg a,if_neg e]
   exact iff_of_false d a
def R7 (c n b p:Int)(g:1≤ c)(hn:2≤n):
  encode c n b p=c+1↔p=n-1:=by
 have h:=Ho c (p-b) (by omega)
 by_cases e:p=0
 ·have d:-(c+1)≠c+1:=by omega
  rw [encode,if_pos e]
  exact iff_of_false d (by omega)
 ·by_cases f:p=n-1
  ·have a:n-1≠0:=by omega
   simp [encode,f,a]
  ·have d:clip c (p-b)≠c+1:=by omega
   simp [encode,e,f,d]
private def Rg (c n b p:Int)(a:1≤ c)
  (d:0≤b∧b<n)(hp:0<p∧p<n-1):
  let r:=clip c (p-b)
  (0<b+r∧b+r<n-1)∧clip c r=r:=by
 dsimp only
 by_cases hi:p-b > c
 ·rw [Iv c (p-b) (by omega) (by omega),Iv c c (by omega) (by omega)]
  omega
 ·by_cases lo:p-b< -c
  ·rw [Ju c (p-b) (by omega) (by omega),Ju c (-c) (by omega) (by omega)]
   omega
  ·rw [Oz c (p-b) (by omega) (by omega)]
   exact ⟨by omega,Oz _ _ (by omega) (by omega)⟩
def Kd (c n b d source dest:Int)
  (q:1≤ c)(hn:2≤n)(s:0≤b∧b<n)
  (t:-1≤d)(u:d≤1)
  (v:∃ p:Int,(0≤p∧p<n)∧encode c n b p=source):
  Ja c n b d source dest↔
   ∃ p:Int,(0≤p∧p<n)∧encode c n b p=source∧
    encode c n (b+d) p=dest:=by
 constructor
 ·intro h
  obtain ⟨p,hp,j⟩:=v
  by_cases hm:source=-(c+1)∨source=c+1
  ·have k:dest=source:=by simpa only [Ja,if_pos hm] using h
   have i:p=0∨p=n-1:=by
    rcases hm with h0|h1
    ·exact kr ((Qa c n b p q hn).mp (j.trans h0))
    ·exact ks ((R7 c n b p q hn).mp (j.trans h1))
   exact ⟨p,hp,j,(jV c n b d p i).trans (j.trans k.symm)⟩
  ·have h0:p≠0:=fun h0=>hm (kr (j.symm.trans ((Qa c n b p q hn).mpr h0)))
   have r:p≠n-1:=fun r=>hm (ks (j.symm.trans ((R7 c n b p q hn).mpr r)))
   have e:source=clip c (p-b):=by simpa [encode,h0,r] using j.symm
   have w:dest=clip c (source-d)∨(dest=source∧
     ((source=c∧d=1∧b+c+1<n-1)∨(source=-c∧d=-1∧c+2≤b))):=
    by simpa only [Ja,if_neg hm] using h
   rcases w with hMain | ⟨zAz,hHigh | hLow⟩
   ·have hr:=Rg c n b p q s (by omega)
    rw [← e] at hr
    have f:b+source≠0:=by omega
    have a:b+source≠n-1:=by omega
    refine ⟨b+source,by omega,?_,?_⟩
    ·simpa [encode,f,a,show b+source-b=source by omega] using hr.2
    ·simpa [encode,f,a,show b+source-(b+d)=source-d by omega] using hMain.symm
   ·obtain ⟨g,l,m⟩:=hHigh
    have f:b+c+1≠0:=by omega
    have a:b+c+1≠n-1:=by omega
    refine ⟨b+c+1,by omega,?_,?_⟩
    ·simp [encode,f,a,g,show b+c+1-b=c+1 by omega,
        Iv c (c+1) (by omega) (by omega)]
    ·simp [encode,f,a,l,zAz,g,show b+c+1-(b+1)=c by omega,
        Iv c c (by omega) (by omega)]
   ·obtain ⟨g,l,m⟩:=hLow
    have a:1≠n-1:=by omega
    refine ⟨1,by omega,?_,?_⟩
    ·simp [encode,a,g,Ju c (1-b) (by omega) (by omega)]
    ·rw [zAz,g,l]
     simp only [encode,show (1:Int)≠0 by decide,a,if_false]
     exact Ju c _ (by omega) (by omega)
 ·rintro ⟨p,hp,h₀,h₁⟩
  rw [←h₀,←h₁]
  exact Vm c n b d p q hn hp t u
end Bn.D9
namespace OMA.Bq
open OMA.S_oeis_a225552
open Bn.D9
def Ac (c n:ℤ)(z00 p:Point):Point:=
 (encode c n z00.1 p.1,encode c n z00.2 p.2)
def D8 (c n b q:ℤ):Prop:=
 q=0∨q=n-1∨(-c<q-b∧q-b< c)
def Ur (c n:ℤ)(z00 w q b:Point)
  (J:1≤ c)(hn:2≤n)
  (i:0≤ w.1∧w.1<n)(j:0≤ w.2∧w.2<n)
  (g:0≤q.1∧q.1<n)(h:0≤q.2∧q.2<n)
  (k:0≤b.1∧b.1<n)(l:0≤b.2∧b.2<n)
  (e:D8 c n z00.1 w.1)(f:D8 c n z00.2 w.2)
  (a:D8 c n z00.1 b.1)(d:D8 c n z00.2 b.2):
  Attacked (Ac c n z00 w) (Ac c n z00 q) (Ac c n z00 b)
   ↔Attacked w q b:=by
 rw [DA,DA]
 obtain ⟨m,p⟩:=F5 c n z00.1 q.1 b.1 (by omega) hn g k a
 obtain ⟨r,s⟩:=F5 c n z00.2 q.2 b.2 (by omega) hn h l d
 obtain ⟨t,u⟩:=F5 c n z00.1 q.1 w.1 (by omega) hn g i e
 obtain ⟨v,x⟩:=F5 c n z00.2 q.2 w.2 (by omega) hn h j f
 obtain ⟨y,z⟩:=F5 c n z00.1 w.1 b.1 (by omega) hn i k a
 obtain ⟨A,B⟩:=F5 c n z00.2 w.2 b.2 (by omega) hn j l d
 have E:=J7 c n z00.1 q.1 b.1 (by omega) hn g k a
 have F:=J7 c n z00.2 q.2 b.2 (by omega) hn h l d
 have G:=J7 c n z00.1 q.1 w.1 (by omega) hn g i e
 have H:=J7 c n z00.2 q.2 w.2 (by omega) hn h j f
 have C:encode c n z00.1 w.1=encode c n z00.1 q.1↔w.1=q.1:=by
  exact eq_comm.trans (G.trans eq_comm)
 have D:encode c n z00.2 w.2=encode c n z00.2 q.2↔w.2=q.2:=by
  exact eq_comm.trans (H.trans eq_comm)
 simp only [Ac,m,p,r,s,t,u,v,x,y,z,A,B,
  E,F,C,D]
end OMA.Bq
namespace OMA.Bq
open OMA.S_oeis_a225552 Bn.D9
private def N4 (n p:ℤ):Prop:=0≤p∧p<n
def Sm (c n a p q:ℤ)(g:0≤ c)(hn:2≤n)
 (hp:N4 n p)(e:N4 n q)(f:p≤q):
 encode c n a p≤encode c n a q:=by
 obtain ⟨h,i⟩:=hp
 obtain ⟨j,k⟩:=e
 by_cases b:p=0 <;> by_cases hpN:p=n-1 <;>
 by_cases d:q=0 <;> by_cases hqN:q=n-1 <;>
 simp [encode,b,hpN,d,hqN,clip] <;> omega
def Da (c n a d:ℤ):Prop:=
 d=-(c+1)∨d=c+1∨
 (clip c (1-a)≤d∧d≤ clip c (n-2-a))
def El (c n a d:ℤ)(h:0≤ c)(hn:3≤n):
  Da c n a d↔∃ p,N4 n p∧encode c n a p=d:=by
 constructor
 ·rintro (rfl | rfl | ⟨hlo,hhi⟩)
  ·exact ⟨0,⟨by omega,by omega⟩,by simp [encode]⟩
  ·refine ⟨n-1,⟨by omega,by omega⟩,?_⟩
   simp [encode,show n-1≠0 by omega]
  ·let p:=max 1 (min (n-2) (a+d))
   have b:p≠0:=by dsimp [p];omega
   have e:p≠n-1:=by dsimp [p];omega
   refine ⟨p,⟨by dsimp [p];omega,by dsimp [p];omega⟩,?_⟩
   simp only [encode,b,e,if_false]
   unfold p
   unfold clip at hlo hhi ⊢
   omega
 ·rintro ⟨p,⟨hp0,hpn⟩,rfl⟩
  by_cases f:p=0
  ·left
   simp [encode,f]
  ·by_cases g:p=n-1
   ·right
    left
    simp [encode,g,show n-1≠0 by omega]
   ·right
    right
    simp only [encode,f,g,if_false,clip]
    constructor <;> omega
def LD {c n a p q:ℤ}
  (m:0≤ c)(hn:2≤n)(hp:N4 n p)(r:N4 n q)
  {b d:ℤ→Prop}
  (f:∀ z,b z→D8 c n a z)
  (e:∀ z,b z→ d (encode c n a z))
  (t:Clear d (encode c n a p) (encode c n a q)):
  Clear b p q:=by
 have s:p<q:=by
  by_contra h
  have hm:=Sm c n a q p m hn r hp (by omega)
  have w:=t.1
  omega
 refine ⟨s,?_⟩
 intro z g i j
 have u:N4 n z:=⟨by have:=hp.1;omega,by have:=r.2;omega⟩
 have v:=f z j
 have k:=(F5 c n a p z m hn hp u v).1.mpr g
 have l:=(F5 c n a q z m hn r u v).2.mpr i
 exact t.2 _ k l (e z j)
private def Rz {c n:ℤ}{a w b:Point}{p q y:ℤ}
  (f:0≤ c)(hn:2≤n)(hp:N4 n p)(g:N4 n q)
  (h:D8 c n a.1 w.1)(i:D8 c n a.1 b.1)
  (hr:Clear (fun x=>
   (x,encode c n a.2 y)=Ac c n a w∨
   (x,encode c n a.2 y)=Ac c n a b)
   (encode c n a.1 p) (encode c n a.1 q)):
  Clear (fun x=>(x,y)=w∨(x,y)=b) p q:=by
 apply LD f hn hp g _ _ hr
 ·intro z d
  rcases d with he | he
  ·have e:z=w.1:=congrArg ku he
   simpa only [e] using h
  ·have e:z=b.1:=congrArg ku he
   simpa only [e] using i
 ·intro z d
  rcases d with he | he
  ·exact kr (congrArg (Ac c n a) he)
  ·exact ks (congrArg (Ac c n a) he)
private def Ro {c n:ℤ}{a w b:Point}{p q x:ℤ}
  (f:0≤ c)(hn:2≤n)(hp:N4 n p)(g:N4 n q)
  (h:D8 c n a.2 w.2)(i:D8 c n a.2 b.2)
  (hr:Clear (fun y=>
   (encode c n a.1 x,y)=Ac c n a w∨
   (encode c n a.1 x,y)=Ac c n a b)
   (encode c n a.2 p) (encode c n a.2 q)):
  Clear (fun y=>(x,y)=w∨(x,y)=b) p q:=by
 apply LD f hn hp g _ _ hr
 ·intro z d
  rcases d with he | he
  ·have e:z=w.2:=congrArg kv he
   simpa only [e] using h
  ·have e:z=b.2:=congrArg kv he
   simpa only [e] using i
 ·intro z d
  rcases d with he | he
  ·exact kr (congrArg (Ac c n a) he)
  ·exact ks (congrArg (Ac c n a) he)
def UU (n:ℕ)(c:ℤ)(a w q b s:Point)
  (g:0≤ c)(hn:3≤n)(u:OnBoard n q)
  (i:D8 c n a.1 w.1)(j:D8 c n a.2 w.2)
  (k:D8 c n a.1 b.1)(l:D8 c n a.2 b.2)
  (C:Da c n a.1 s.1)(D:Da c n a.2 s.2)
  (sw:s≠Ac c n a w)(B:s≠Ac c n a b)
  (hr:Ek (fun v=>v=Ac c n a w∨v=Ac c n a b)
   (Ac c n a q) s):
  ∃ t,WMove n w q b w t∧Ac c n a t=s:=by
 have m:3≤(n:ℤ):=by omega
 have z:N4 n q.1:=⟨u.1,u.2.1⟩
 have A:N4 n q.2:=⟨u.2.2.1,u.2.2.2⟩
 rcases hr with ⟨hrow,y6⟩ | ⟨hfile,y6⟩
 ·obtain ⟨x,d,p⟩:=(El c n a.1 s.1 g m).mp C
  let t:Point:=(x,q.2)
  have f:Ac c n a t=s:=kt p hrow
  refine ⟨t,ks ⟨rfl,⟨d.1,d.2,A.1,A.2⟩,?_,?_,?_⟩,f⟩
  ·intro h
   exact sw (f.symm.trans (congrArg (Ac c n a) h))
  ·intro h
   exact B (f.symm.trans (congrArg (Ac c n a) h))
  ·apply (Dh _ _ _).mpr
   refine kr ⟨rfl,?_⟩
   dsimp [Ac] at y6
   rw [← p] at y6
   rcases y6 with h | h
   ·exact kr (Rz g (by omega) z d i k h)
   ·exact ks (Rz g (by omega) d z i k h)
 ·obtain ⟨y,e,r⟩:=(El c n a.2 s.2 g m).mp D
  let t:Point:=(q.1,y)
  have f:Ac c n a t=s:=kt hfile r
  refine ⟨t,ks ⟨rfl,⟨z.1,z.2,e.1,e.2⟩,?_,?_,?_⟩,f⟩
  ·intro h
   exact sw (f.symm.trans (congrArg (Ac c n a) h))
  ·intro h
   exact B (f.symm.trans (congrArg (Ac c n a) h))
  ·apply (Dh _ _ _).mpr
   refine ks ⟨rfl,?_⟩
   dsimp [Ac] at y6
   rw [← r] at y6
   rcases y6 with h | h
   ·exact kr (Ro g (by omega) A e j l h)
   ·exact ks (Ro g (by omega) e A j l h)
end OMA.Bq
namespace Bn.AY
open Bn.DE
open OMA.Bq OMA.S_oeis_a225552
private def YJ {n u a v b:Nat}(hn:0<n)
 (d:a<n)(e:b<n)(h:n*u+a=n*v+b):u=v∧a=b:=by
 have hm:=congrArg (fun t=>t % n) h
 have c:a=b:=by simpa [Nat.add_mod,jH d,jH e] using hm
 have f:n*u=n*v:=by omega
 exact ⟨Nat.eq_of_mul_eq_mul_left hn f,c⟩
private def jB {n y lo hi:Nat}(q:Square)
  (a:y<n)(b:q.y<n):
  (FQ n y lo hi).testBit (AN*ix n q)=true↔
   q.y=y∧lo≤q.x∧q.x<hi:=by
 unfold FQ
 rw [Br (by unfold AN;omega:0<n*AN)]
 have c:0<AN:=by decide
 have hn:0<n:=by omega
 constructor
 ·rintro ⟨k,hk,he⟩
  have d:(n*q.x+q.y)*AN=(n*(lo+k)+y)*AN:=by
   calc
    _=(n*lo+y)*AN+k*(n*AN):=by
     simpa [ix,jqc AN] using he
    _=_:=by
     simp only [jJ,jh]
     ac_rfl
  have h:=Nat.eq_of_mul_eq_mul_right c d
  obtain ⟨h1,h2⟩:=YJ hn b a h
  exact ⟨h2,by omega,by omega⟩
 ·rintro ⟨h1,h2,h3⟩
  refine ⟨q.x-lo,by omega,?_⟩
  have e:q.x=lo+(q.x-lo):=by omega
  calc
   AN*ix n q=(n*q.x+q.y)*AN:=by simp [ix,jqc]
   _=(n*(lo+(q.x-lo))+y)*AN:=by rw [←e,h1]
   _=_:=by
    simp only [jJ,jh]
    ac_rfl
private def jC {n x lo hi:Nat}(q:Square)
  (d:hi≤n)(a:q.y<n):
  (FU n x lo hi).testBit (AN*ix n q)=true↔
   q.x=x∧lo≤q.y∧q.y<hi:=by
 unfold FU
 rw [Br (by decide:0<AN)]
 have b:0<AN:=by decide
 have hn:0<n:=by omega
 constructor
 ·rintro ⟨k,hk,he⟩
  have h:(n*q.x+q.y)*AN=(n*x+(lo+k))*AN:=by
   simpa [ix,jqc AN,jh,Nat.add_assoc] using he
  obtain ⟨h1,h2⟩:=YJ hn a (by omega) (Nat.eq_of_mul_eq_mul_right b h)
  exact ⟨h1,by omega,by omega⟩
 ·rintro ⟨h1,h2,h3⟩
  refine ⟨q.y-lo,by omega,?_⟩
  have c:q.y=lo+(q.y-lo):=by omega
  calc
   AN*ix n q=(n*q.x+q.y)*AN:=by simp [ix,jqc]
   _=(n*x+(lo+(q.y-lo)))*AN:=by rw [←c,h1]
   _=_:=by simp [jh,Nat.add_assoc]
def Z6 {n:Nat}(w b q:Square)
  (g:w.x<n)(i:w.y<n)(c:b.y<n)
  (d:q.x<n)(a:q.y<n)(e:q≠w):
  (attack n w b).testBit (AN*ix n q)=true↔
   OMA.S_oeis_a225552.Attacked
    ((w.x:Int),(w.y:Int)) ((q.x:Int),(q.y:Int)) ((b.x:Int),(b.y:Int)):=by
 have f:(if w.x==b.x && b.y< w.y then w.y else n)≤n:=by split <;> omega
 rw [← Xi n (w.x,w.y) (b.x,b.y) (q.x,q.y) d a]
 ·unfold attack Rays
  dsimp only
  simp only [kl,j1]
  rw [jB q c a,jB q c a,
   jC q (by omega) a,jC q f a]
  simp only [jqb,beq_iff_eq,decide_eq_true_eq]
  tauto
 ·intro h
  apply e
  cases q;cases w
  cases h
  rfl
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.D9 OMA.Bq OMA.S_oeis_a225552
private def D4 (p:Square):ℤ×ℤ:=(p.x,p.y)
def DJ (n c b p:Nat)(hn:2≤n):
  (B6 n c b p:ℤ)=encode c n b p+(c:ℤ)+1:=by
 by_cases d:p=0
 ·subst p
  simp [B6,encode]
 ·by_cases a:p=n-1
  ·simp [B6,encode,a]
   omega
  ·have hp:(p:ℤ)≠(n:ℤ)-1:=by omega
   simp only [B6,encode,beq_iff_eq,d,a,hp,if_false,Nat.cast_eq_zero,clip]
   have e:=Ho (c:ℤ) ((p:ℤ)-(b:ℤ)) (by omega)
   unfold clip at e
   omega
def E0 (n c b p:Nat):B6 n c b p<2*c+3:=by
 by_cases a:p=0
 ·simp [B6,a]
 ·by_cases d:p=n-1
  ·have hh:n-1≠0:=by omega
   simp [B6,d,hh]
   omega
  ·simp only [B6,beq_iff_eq,a,d,if_false]
   have hh:=Ho (c:ℤ) ((p:ℤ)-(b:ℤ)) (by omega)
   unfold clip at hh
   omega
private def Sj (n c:Nat)(b p:Square)(hn:2≤n):
  D4 (AG n c b p)=
   ((Ac c n (D4 b) (D4 p)).1+((c:ℤ)+1),
    (Ac c n (D4 b) (D4 p)).2+((c:ℤ)+1)):=by
 apply kt
 ·change (B6 n c b.x p.x:ℤ)=encode c n b.x p.x+((c:ℤ)+1)
  rw [DJ n c b.x p.x hn]
  omega
 ·change (B6 n c b.y p.y:ℤ)=encode c n b.y p.y+((c:ℤ)+1)
  rw [DJ n c b.y p.y hn]
  omega
private def Vd (w q u:ℤ×ℤ)(t:ℤ):
 Attacked (w.1+t,w.2+t) (q.1+t,q.2+t) (u.1+t,u.2+t)↔Attacked w q u:=by
 rw [DA,DA]
 dsimp only
 omega
def OD {n c:Nat}(z00 w q u:Square)
  (B:1≤ c)(hn:2≤n)
  (h:w.x<n)(i:w.y<n)(j:q.x<n)(k:q.y<n)
  (l:u.x<n)(m:u.y<n)(f:q≠w)
  (a:D8 c n z00.x w.x)(b:D8 c n z00.y w.y)
  (d:D8 c n z00.x u.x)(e:D8 c n z00.y u.y):
  (attack (2*c+3) (AG n c z00 w) (AG n c z00 u)).testBit
   (AN*ix (2*c+3) (AG n c z00 q))=true↔
   Attacked (D4 w) (D4 q) (D4 u):=by
 have p:(AG n c z00 q).x<2*c+3:=E0 n c z00.x q.x
 have r:(AG n c z00 q).y<2*c+3:=E0 n c z00.y q.y
 have t:(AG n c z00 w).x<2*c+3:=E0 n c z00.x w.x
 have v:(AG n c z00 w).y<2*c+3:=E0 n c z00.y w.y
 have uy:(AG n c z00 u).y<2*c+3:=E0 n c z00.y u.y
 have ne:AG n c z00 q≠AG n c z00 w:=by
  intro g
  apply f
  have z:(B6 n c z00.x q.x:ℤ)=B6 n c z00.x w.x:=
   congrArg (fun s:Square=>(s.x:ℤ)) g
  have A:(B6 n c z00.y q.y:ℤ)=B6 n c z00.y w.y:=
   congrArg (fun s:Square=>(s.y:ℤ)) g
  rw [DJ n c z00.x q.x hn,DJ n c z00.x w.x hn] at z
  rw [DJ n c z00.y q.y hn,DJ n c z00.y w.y hn] at A
  have C:=(J7 c n z00.x q.x w.x (by omega) (by omega)
   (by constructor <;> omega) (by constructor <;> omega) a).mp (by omega)
  have D:=(J7 c n z00.y q.y w.y (by omega) (by omega)
   (by constructor <;> omega) (by constructor <;> omega) b).mp (by omega)
  cases q
  cases w
  simp_all
 rw [Z6 _ _ _ t v uy p r ne]
 change Attacked (D4 (AG n c z00 w)) (D4 (AG n c z00 q))
  (D4 (AG n c z00 u))↔Attacked (D4 w) (D4 q) (D4 u)
 rw [Sj n c z00 w hn,Sj n c z00 q hn,
  Sj n c z00 u hn,Vd]
 exact Ur c n (D4 z00) (D4 w) (D4 q) (D4 u)
  (by omega) (by omega)
  (by dsimp [D4];omega) (by dsimp [D4];omega)
  (by dsimp [D4];omega) (by dsimp [D4];omega)
  (by dsimp [D4];omega) (by dsimp [D4];omega)
  a b d e
private def ZF (n c:Nat)(b q:Square):
 (z01 (2*c+3)).testBit (AN*ix (2*c+3) (AG n c b q))=
  true:=by
 let R:=2*c+3
 let p:=AG n c b q
 have a:p.x<R:=E0 n c b.x q.x
 have d:p.y<R:=E0 n c b.y q.y
 change (z01 R).testBit (AN*ix R p)=true
 unfold z01
 apply (Eb (by decide:0<AN)).mpr
 refine ⟨ix R p,?_,jqc _ _⟩
 have h:=k0 R (show p.x+1≤R by omega)
 rw [k2] at h
 unfold ix
 omega
private def jf (c:Nat)(b w:Square)(h:BT c b w=true):
 - (c:ℤ)<(w.x:ℤ)-b.x∧(w.x:ℤ)-b.x< c∧
 - (c:ℤ)<(w.y:ℤ)-b.y∧(w.y:ℤ)-b.y< c:=by
 have a:max (max (b.x-w.x) (w.x-b.x)) (max (b.y-w.y) (w.y-b.y))< c:=
 of_decide_eq_true h
 have d:=lt_of_le_of_lt (le_max_left (max (b.x-w.x) (w.x-b.x)) _) a
 have e:=lt_of_le_of_lt (le_max_right (max (b.x-w.x) (w.x-b.x)) _) a
 have f:=lt_of_le_of_lt (le_max_left (b.x-w.x) _) d
 have g:=lt_of_le_of_lt (le_max_right (b.x-w.x) _) d
 have i:=lt_of_le_of_lt (le_max_left (b.y-w.y) _) e
 have j:=lt_of_le_of_lt (le_max_right (b.y-w.y) _) e
 omega
def Wi {n c:Nat}(b w q u:Square)
  (E:2≤ c)(hn:2≤n)
  (g:w.x<n)(i:w.y<n)(j:q.x<n)(k:q.y<n)
  (l:u.x<n)(m:u.y<n)(p:q≠w)
  (C:BT c b w=true)(a:KAdj (D4 b) (D4 u))
  (d:D4 u≠D4 w)(e:¬ KAdj (D4 u) (D4 w)):
  ((z01 (2*c+3)) ^^^ attack (2*c+3) (AG n c b w) (AG n c b u)).testBit
   (AN*ix (2*c+3) (AG n c b q))=true↔
   BMove n (D4 w) (D4 q) (D4 b) (D4 u):=by
 obtain ⟨r,s,t,v⟩:=jf c b w C
 have dx:=abs_le.mp a.2.1
 have dy:=abs_le.mp a.2.2
 dsimp [D4] at dx dy
 have z:D8 c n b.x u.x:=ks (ks ⟨by omega,by omega⟩)
 have A:D8 c n b.y u.y:=ks (ks ⟨by omega,by omega⟩)
 have B:=OD b w q u (by omega) hn g i j k l m p
  (ks (ks ⟨r,s⟩)) (ks (ks ⟨t,v⟩)) z A
 rw [Nat.testBit_xor,ZF]
 have D:
   (attack (2*c+3) (AG n c b w) (AG n c b u)).testBit
    (AN*ix (2*c+3) (AG n c b q))=false↔
    ¬ Attacked (D4 w) (D4 q) (D4 u):=by
  cases h:(attack (2*c+3) (AG n c b w) (AG n c b u)).testBit
   (AN*ix (2*c+3) (AG n c b q)) <;>
   simp [h] at B ⊢ <;> tauto
 have f:∀ x:Bool,(true ^^ x)=true↔x=false:=by decide
 rw [f,D]
 constructor
 ·intro h
  exact ⟨by dsimp [OnBoard,D4];omega,a,d,e,ks h⟩
 ·rintro ⟨_,_,_,_,h | h⟩
  ·rw [h,DA]
   simp
  ·exact h
private def j6 (w u:Square):
 sep w u=true↔D4 u≠D4 w∧¬ KAdj (D4 u) (D4 w):=by
 cases w
 cases u
 simp [sep,D4,KAdj,abs_le]
 omega
def Wg {n c:Nat}(b w q u:Square)
  (m:2≤ c)(hn:2≤n)
  (e:w.x<n)(f:w.y<n)(g:q.x<n)(h:q.y<n)
  (i:u.x<n)(j:u.y<n)(k:q≠w)
  (l:BT c b w=true)(a:KAdj (D4 b) (D4 u))
  (p:(z02 n c b).testBit (AN*ix (2*c+3) (AG n c b q))=true):
  ((if BT c b w && sep w u then
    z02 n c b &&& ((z01 (2*c+3)) ^^^ attack (2*c+3) (AG n c b w)
     (AG n c b u))
   else 0).testBit (AN*ix (2*c+3) (AG n c b q)))=true↔
   BMove n (D4 w) (D4 q) (D4 b) (D4 u):=by
 cases hs:sep w u
 ·constructor
  ·simp [l]
  ·intro hr
   have d:=(j6 w u).mpr ⟨hr.2.2.1,hr.2.2.2.1⟩
   simp [hs] at d
 ·have ⟨hd,ha⟩:=(j6 w u).mp hs
  simp only [l,Bool.and_self,if_true,kh,p,Bool.true_and]
  exact Wi b w q u m hn e f g h i j k l a hd ha
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.D9 OMA.Bq
private def kN (lo span j:Nat):
  ((A9 AN span)<<<(AN*lo)).testBit (AN*j)=true↔
   lo≤j∧j<lo+span:=by
 rw [Br (by decide:0<AN)]
 unfold AN
 constructor
 ·rintro ⟨t,h,eq⟩
  omega
 ·intro h
  exact ⟨j-lo,by omega,by omega⟩
private def ZL (R x y:Nat)(a:y<R):
 (R*x+y)/R=x:=by
 rw [Nat.mul_add_div (by omega),jl a,Nat.add_zero]
def Rh (R lo hi x y:Nat)(b:lo≤hi)(c:y<R):
 (G9 R lo hi).testBit (AN*ix R ⟨x,y⟩)=true↔lo≤x∧x<hi:=by
 unfold G9 ix
 rw [jT AN R lo,kN]
 dsimp only
 have a:0<R:=by omega
 have d:R*lo+R*(hi-lo)=R*hi:=by rw [← jJ,Nat.add_sub_cancel' b]
 rw [d,jqc R lo,jqc R hi,← Nat.le_div_iff_mul_le a,
 ← jm a,ZL R x y c]
private def XL (vO a:Nat):
 A9 vO a<2^(vO*a):=by
 simp only [A9,jqa,ka]
 have hp:0<(2:Nat)^(vO*a):=ke (by decide)
 exact ju (Nat.div_le_self _ _) (by omega)
private def Vr (R lo hi:Nat)(a:lo≤hi)(b:hi≤R):
 (A9 AN (hi-lo)<<<(AN*lo))<2^(AN*R):=by
 rw [jqa]
 calc
 _<2^(AN*(hi-lo))*2^(AN*lo):=
  Nat.mul_lt_mul_of_pos_right (XL _ _) (ke (by decide))
 _=2^(AN*hi):=by rw [← Nat.pow_add,← jJ,Nat.sub_add_cancel a]
 _≤ _:=kc (by decide) (k0 _ b)
def RJ (R lo hi x y:Nat)(j:lo≤hi)(k:hi≤R)(l:x<R)(m:y<R):
  (KV R lo hi).testBit (AN*ix R ⟨x,y⟩)=true↔lo≤y∧y<hi:=by
 let width:=AN*R
 let a:=A9 AN (hi-lo)<<<(AN*lo)
 have d:0< width:=by unfold width AN;omega
 have hp:a<2^width:=Vr R lo hi j k
 have c:AN*y< width:=
  Nat.mul_lt_mul_of_pos_left m (by decide)
 have e:AN*ix R ⟨x,y⟩=width*x+AN*y:=by
  simp [ix,width,jJ,jT]
 have n:(AN*ix R ⟨x,y⟩)/width=x:=by
  rw [e,Nat.mul_add_div d,jl c,Nat.add_zero]
 have b:a.testBit (AN*y)=true↔lo≤y∧y<hi:=by
  dsimp [a]
  rw [kN,Nat.add_sub_cancel' j]
 change (a*A9 width R).testBit _=true↔_
 rw [J6 d hp,← b]
 constructor
 ·rintro ⟨r,hr,t,ht,he',hbit⟩
  have f:(AN*ix R ⟨x,y⟩)/width=r:=by
   rw [he',jqc r width,Nat.mul_add_div d,jl ht,Nat.add_zero]
  have g:r=x:=f.symm.trans n
  have i:t=AN*y:=by rw [g,jqc x width,e] at he';omega
  simpa only [i] using hbit
 ·intro h
  exact ⟨x,l,AN*y,c,by rw [e,jqc x width],h⟩
private def MU (n c a p:Nat)(hn:2≤n)(hp:0<p)(b:p<n-1):
 (B6 n c a p:ℤ)=clip c ((p:ℤ)-a)+(c:ℤ)+1:=by
 rw [DJ n c a p hn]
 simp [encode,show p≠0 by omega,show (p:ℤ)≠(n:ℤ)-1 by omega]
private def QK (n c a:Nat)(hn:3≤n):
 B6 n c a 1≤B6 n c a (n-2):=by
 have b:=MU n c a 1 (by omega) (by omega) (by omega)
 have d:=MU n c a (n-2) (by omega) (by omega) (by omega)
 unfold clip at b d
 omega
private def QD (n c a i:Nat)(hn:3≤n):
 (i=0∨i=2*c+2∨(B6 n c a 1≤ i∧i≤B6 n c a (n-2)))↔
  Da c n a ((i:ℤ)-((c:ℤ)+1)):=by
 have b:=MU n c a 1 (by omega) (by omega) (by omega)
 have d:=MU n c a (n-2) (by omega) (by omega) (by omega)
 simp only [Nat.cast_one] at b
 rw [show ((n-2:Nat):ℤ)=(n:ℤ)-2 by omega] at d
 unfold Da
 omega
def DM (c:Nat)(p:Square):OMA.Bq.Point:=
 ((p.x:ℤ)-((c:ℤ)+1),(p.y:ℤ)-((c:ℤ)+1))
def KW (n c:Nat)(a s:Square)(hn:3≤n)
 (d:s.x<2*c+3)(b:s.y<2*c+3):
 (z02 n c a).testBit (AN*ix (2*c+3) s)=true↔
  Da c n a.x (DM c s).1∧
  Da c n a.y (DM c s).2:=by
 obtain ⟨x,y⟩:=s
 let R:=2*c+3
 have f:B6 n c a.x 1≤B6 n c a.x (n-2):=QK n c a.x hn
 have g:B6 n c a.y 1≤B6 n c a.y (n-2):=QK n c a.y hn
 have e:B6 n c a.y (n-2)+1≤R:=E0 n c a.y (n-2)
 simp only [z02,kh,kl,jqb,j1]
 rw [Rh _ _ _ _ _ (by omega:B6 n c a.x 1≤B6 n c a.x (n-2)+1) b,
 Rh _ _ _ _ _ (by decide:0≤1) b,
 Rh _ _ _ _ _ (by omega:R-1≤R) b,
 RJ _ _ _ _ _ (by omega:B6 n c a.y 1≤B6 n c a.y (n-2)+1) e d b,
 RJ _ _ _ _ _ (by decide:0≤1) (by omega:1≤R) d b,
 RJ _ _ _ _ _ (by omega:R-1≤R) (jn R) d b]
 change
 (((B6 n c a.x 1≤x∧x<B6 n c a.x (n-2)+1)∨(0≤x∧x<1))∨
  (R-1≤x∧x<R))∧
 (((B6 n c a.y 1≤y∧y<B6 n c a.y (n-2)+1)∨(0≤y∧y<1))∨
  (R-1≤y∧y<R))↔
  Da c n a.x ((x:ℤ)-((c:ℤ)+1))∧
  Da c n a.y ((y:ℤ)-((c:ℤ)+1))
 rw [← QD n c a.x x hn,← QD n c a.y y hn]
 dsimp [R] at*
 omega
def P8 (n c:Nat)(a q:Square)(hn:3≤n)
  (b:q.x<n)(d:q.y<n):
  (z02 n c a).testBit (AN*ix (2*c+3) (AG n c a q))=true:=by
 apply (KW n c a _ hn (E0 n c a.x q.x) (E0 n c a.y q.y)).mpr
 change Da c n a.x ((B6 n c a.x q.x:ℤ)-((c:ℤ)+1))∧
  Da c n a.y ((B6 n c a.y q.y:ℤ)-((c:ℤ)+1))
 constructor
 ·apply (El c n a.x _ (by omega) (by omega)).mpr
  refine ⟨q.x,⟨by omega,by omega⟩,?_⟩
  have h:=DJ n c a.x q.x (by omega)
  omega
 ·apply (El c n a.y _ (by omega) (by omega)).mpr
  refine ⟨q.y,⟨by omega,by omega⟩,?_⟩
  have h:=DJ n c a.y q.y (by omega)
  omega
def Nw (n c:Nat)(a s:Square)(w q b:Point)
  (hn:3≤n)(j:OMA.S_oeis_a225552.OnBoard n q)
  (k:s.x<2*c+3)(l:s.y<2*c+3)
  (hf:(z02 n c a).testBit (AN*ix (2*c+3) s)=true)
  (d:D8 c n a.x w.1)(e:D8 c n a.y w.2)
  (f:D8 c n a.x b.1)(g:D8 c n a.y b.2)
  (sw:DM c s≠Ac c n (a.x,a.y) w)
  (m:DM c s≠Ac c n (a.x,a.y) b)
  (hr:Ek (fun v=>v=Ac c n (a.x,a.y) w∨v=Ac c n (a.x,a.y) b)
   (Ac c n (a.x,a.y) q) (DM c s)):
  ∃ t,OMA.S_oeis_a225552.WMove n w q b w t∧
   Ac c n (a.x,a.y) t=DM c s:=by
 obtain ⟨h,i⟩:=(KW n c a s hn k l).mp hf
 exact UU n c (a.x,a.y) w q b (DM c s) (by omega) hn j
  d e f g h i sw m hr
def RK {n c:Nat}(b w q u:Square)
 (k:2≤ c)(hn:3≤n)
 (f:w.x<n)(g:w.y<n)(d:q.x<n)(e:q.y<n)
 (h:u.x<n)(i:u.y<n)(j:q≠w)
 (l:BT c b w=true)
 (a:OMA.S_oeis_a225552.KAdj ((b.x:ℤ),b.y) ((u.x:ℤ),u.y)):
 ((if BT c b w && sep w u then
  z02 n c b &&& ((z01 (2*c+3)) ^^^ attack (2*c+3) (AG n c b w)
   (AG n c b u))
  else 0).testBit (AN*ix (2*c+3) (AG n c b q)))=true↔
  OMA.S_oeis_a225552.BMove n ((w.x:ℤ),w.y) ((q.x:ℤ),q.y) ((b.x:ℤ),b.y) ((u.x:ℤ),u.y):=
 Wg b w q u k (by omega) f g d e h i j l a
 (P8 n c b q hn d e)
private def Bz (p:Square):Point:=(p.x,p.y)
private def EZ (d:ℤ)(p:Point):Point:=(p.1+d,p.2+d)
private def Kw (n c:Nat)(a p:Square)(hn:2≤n):
  Bz (AG n c a p)=
   EZ ((c:ℤ)+1) (Ac c n (Bz a) (Bz p)):=by
 apply kt
 ·change (B6 n c a.x p.x:ℤ)=encode c n a.x p.x+((c:ℤ)+1)
  rw [DJ n c a.x p.x hn]
  omega
 ·change (B6 n c a.y p.y:ℤ)=encode c n a.y p.y+((c:ℤ)+1)
  rw [DJ n c a.y p.y hn]
  omega
private def Zk (c:Nat)(p:Square):
 Bz p=EZ ((c:ℤ)+1) (DM c p):=by
 apply kt <;> dsimp [Bz,EZ,DM] <;> omega
private def MS {f g:ℤ→Prop}{d p q:ℤ}
 (map:∀ x,f x→ g (x+d))(h:Clear g (p+d) (q+d)):Clear f p q:=
 ⟨by have:=h.1;omega,fun x hl hu hf=>h.2 _ (by omega) (by omega) (map x hf)⟩
private def jI (d:ℤ)(w q b s:Point)
  (h:Ek (fun v=>v=EZ d w∨v=EZ d b)
   (EZ d q) (EZ d s)):
  Ek (fun v=>v=w∨v=b) q s:=by
 obtain h | h:=h
 ·have hr:q.2=s.2:=by
   have h₁:=h.1
   dsimp [EZ] at h₁
   omega
  refine kr ⟨hr,?_⟩
  have map (x:ℤ) (hx:(x,q.2)=w∨(x,q.2)=b):
    (x+d,q.2+d)=EZ d w∨(x+d,q.2+d)=EZ d b:=by
   rcases hx with he | he
   ·exact kr (congrArg (EZ d) he)
   ·exact ks (congrArg (EZ d) he)
  exact h.2.elim (fun hh=>kr (MS map hh))
   (fun hh=>ks (MS map hh))
 ·have hr:q.1=s.1:=by
   have h₁:=h.1
   dsimp [EZ] at h₁
   omega
  refine ks ⟨hr,?_⟩
  have map (y:ℤ) (hy:(q.1,y)=w∨(q.1,y)=b):
    (q.1+d,y+d)=EZ d w∨(q.1+d,y+d)=EZ d b:=by
   rcases hy with he | he
   ·exact kr (congrArg (EZ d) he)
   ·exact ks (congrArg (EZ d) he)
  exact h.2.elim (fun hh=>kr (MS map hh))
   (fun hh=>ks (MS map hh))
private def Qe {p q:Square}(h:Bz p=Bz q):p=q:=by
 cases p
 cases q
 simpa [Bz] using h
def Nv (n c:Nat)(a w q b s:Square)
  (hn:3≤n)(p:q.x<n)(r:q.y<n)
  (u:s.x<2*c+3)(z:s.y<2*c+3)
  (hf:(z02 n c a).testBit (AN*ix (2*c+3) s)=true)
  (h:D8 c n a.x w.x)(i:D8 c n a.y w.y)
  (j:D8 c n a.x b.x)(k:D8 c n a.y b.y)
  (sw:s≠AG n c a w)(A:s≠AG n c a b)
  (hr:Ek (fun v=>v=Bz (AG n c a w)∨v=Bz (AG n c a b))
   (Bz (AG n c a q)) (Bz s)):
  ∃ t,OMA.S_oeis_a225552.WMove n (Bz w) (Bz q) (Bz b) (Bz w) t∧
   Ac c n (Bz a) t=DM c s:=by
 have d:2≤n:=by omega
 have f:=Kw n c a w d
 have l:=Kw n c a q d
 have g:=Kw n c a b d
 have e:=Zk c s
 rw [f,l,g,e] at hr
 have B:DM c s≠Ac c n (Bz a) (Bz w):=by
  intro m
  exact sw (Qe (e.trans ((congrArg (EZ ((c:ℤ)+1)) m).trans f.symm)))
 have C:DM c s≠Ac c n (Bz a) (Bz b):=by
  intro m
  exact A (Qe (e.trans ((congrArg (EZ ((c:ℤ)+1)) m).trans g.symm)))
 exact Nw n c a s (Bz w) (Bz q) (Bz b)
  hn (by dsimp [Bz,OMA.S_oeis_a225552.OnBoard];omega) u z hf
  h i j k B C (jI _ _ _ _ _ hr)
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw Bn.D9 OMA.Bq OMA.S_oeis_a225552
def O6 (R:Nat)(a:Bool):Nat:=if a then R else 1
def Y1 (R:Nat)(a b:Bool):Nat:=
 let v:=if b then R-1 else 0
 if a then FU R v 0 R else FQ R v 0 R
def jq (R:Nat)(w b:Square)(a c:Bool):Nat:=
 zpb c (8*O6 R a) (z01 R ^^^ Y1 R a c) (FZ R w b)
def A8 (p:Square):Int×Int:=(p.x,p.y)
private def ME (a b:Bool):Int×Int:=
 let d:Int:=if b then 1 else -1
 if a then (d,0) else (0,d)
private def Qm (q d:Int×Int)(k:Nat):Int×Int:=
 (q.1+k*d.1,q.2+k*d.2)
private def lJ {R:Nat}{q:Square}(a:q.x<R)(b:q.y<R):
 ix R q<R*R:=by
 have h:=k0 R (show q.x+1≤R by omega)
 rw [k2] at h
 unfold ix
 omega
private def XK {R m:Nat}{q:Square}(a:q.x<R)(b:q.y<R)
 (h:(z01 R ^^^ m).testBit (8*ix R q)=true):
 m.testBit (8*ix R q)≠true:=by
 have c:(z01 R).testBit (8*ix R q)=true:=
 (Eb (by decide:0<AN)).mpr
  ⟨ix R q,lJ a b,jqc AN _⟩
 intro hm
 rw [Nat.testBit_xor,c,hm] at h
 contradiction
private def u6 {R:Nat}{w b q:Square}(c:q.x<R)(d:q.y<R)
  (h:(FZ R w b).testBit (8*ix R q)=true):
  ¬ (A8 q=A8 w∨A8 q=A8 b):=by
 have a (p:Square) (hp:A8 q=A8 p):
   (bit R p).testBit (8*ix R q)=true:=by
  have f:q=p:=by cases q;cases p;simpa [A8,Int.ofNat_inj] using hp
  subst p
  simp [bit,AN,km]
 intro e
 apply XK c d h
 rw [kl,j1]
 exact e.imp (a w) (a b)
private def Zq {R:Nat}{q:Square}(a b:Bool)
  (c:q.x<R)(d:q.y<R)
  (h:(z01 R ^^^ Y1 R a b).testBit (8*ix R q)=true):
  (if a then q.x else q.y)≠(if b then R-1 else 0):=by
 intro e
 apply XK c d h
 unfold Y1
 rw [←e]
 cases a
 ·change (FQ R q.y 0 R).testBit (AN*ix R q)=true
  unfold FQ
  rw [Br (by unfold AN;omega:0<R*AN)]
  refine ⟨q.x,by omega,?_⟩
  simp only [ix,Nat.mul_zero,Nat.zero_add,jh,jqc AN]
  ac_rfl
 ·change (FU R q.x 0 R).testBit (AN*ix R q)=true
  unfold FU
  rw [Br (by decide:0<AN)]
  exact ⟨q.y,by omega,by simp [ix,jh,jqc AN]⟩
private def tw {R j:Nat}{q:Square}(a b:Bool)
  (d:q.x<R)(e:q.y<R)
  (f:(if a then q.x else q.y)≠(if b then R-1 else 0))
  (g:G7 b (O6 R a) (ix R q) j):
  ∃ s:Square,s.x<R∧s.y<R∧ix R s=j∧
   A8 s=Qm (A8 q) (ME a b) 1:=by
 cases a <;> cases b <;> simp [G7,O6,ix] at f g
 ·refine ⟨⟨q.x,q.y-1⟩,d,by dsimp;omega,?_,?_⟩
  ·dsimp [ix];omega
  ·simp [A8,Qm,ME];omega
 ·refine ⟨⟨q.x,q.y+1⟩,d,by dsimp;omega,?_,?_⟩
  ·dsimp [ix];omega
  ·simp [A8,Qm,ME]
 ·have c:=k0 R (show 1≤q.x by omega)
  rw [k1] at c
  refine ⟨⟨q.x-1,q.y⟩,by dsimp;omega,e,?_,?_⟩
  ·dsimp [ix];rw [Nat.mul_sub,k1];omega
  ·simp [A8,Qm,ME];omega
 ·refine ⟨⟨q.x+1,q.y⟩,by dsimp;omega,e,?_,?_⟩
  ·dsimp [ix];rw [k2];omega
  ·simp [A8,Qm,ME]
private def u7 {R j:Nat}{w b q:Square}(a c:Bool)
  (d:q.x<R)(e:q.y<R)
  (h:Gi c (O6 R a) (jq R w b a c) (ix R q) j):
  ∃ s:Square,s.x<R∧s.y<R∧ix R s=j∧
   A8 s=Qm (A8 q) (ME a c) 1∧
   ¬ (A8 s=A8 w∨A8 s=A8 b):=by
 obtain ⟨⟨_,l⟩,t,m,f⟩:=(Wv _ _ _ _ _).mp h.1
 have n:t=8*j:=by
  have p:=h.2
  cases c <;> simp [G7] at p m <;> omega
 obtain ⟨s,g,i,k,r⟩:=tw a c d e (Zq a c d e l) h.2
 rw [n,←k] at f
 exact ⟨s,g,i,k,r,u6 g i f⟩
private def u9 {R k j:Nat}{w b q:Square}(a c:Bool)
  (d:q.x<R)(f:q.y<R)
  (h:Walk (Gi c (O6 R a) (jq R w b a c)) k (ix R q) j):
  ∃ s:Square,s.x<R∧s.y<R∧ix R s=j∧
   A8 s=Qm (A8 q) (ME a c) k∧
   ∀ i,1≤ i→i≤k→
    ¬ (Qm (A8 q) (ME a c) i=A8 w∨
      Qm (A8 q) (ME a c) i=A8 b):=by
 induction k generalizing q with
 | zero=>
  exact ⟨q,d,f,h,by simp [Qm],fun i _ _=>by omega⟩
 | succ k ih=>
  obtain ⟨m,e,t⟩:=h
  obtain ⟨u,ux,uy,rfl,g,l⟩:=u7 a c d f e
  obtain ⟨s,n,p,r,v,z⟩:=ih ux uy t
  have eq (i:Nat):Qm (A8 q) (ME a c) (i+1)=
    Qm (A8 u) (ME a c) i:=by
   rw [g]
   simp [Qm,add_mul,add_assoc,add_comm]
  refine ⟨s,n,p,r,v.trans (eq k).symm,?_⟩
  rintro (_|i) hi hk
  ·omega
  cases i with
  | zero=>simpa only [g] using l
  | succ i=>
   rw [eq]
   exact z _ (by omega) (by omega)
def Km {R k j:Nat}{w b q:Square}(a c:Bool)
 (l:q.x<R)(m:q.y<R)(e:0<k)
 (h:Walk (Gi c (O6 R a) (jq R w b a c)) k (ix R q) j):
 ∃ s:Square,s.x<R∧s.y<R∧ix R s=j∧s≠w∧s≠b∧
  Ek (fun v=>v=A8 w∨v=A8 b) (A8 q) (A8 s):=by
 obtain ⟨s,n,p,r,f,g⟩:=u9 a c l m h
 have d:=g k e (jn _)
 rw [←f] at d
 refine ⟨s,n,p,r,fun h'=>d (.inl (congrArg A8 h')),
 fun h'=>d (.inr (congrArg A8 h')),?_⟩
 apply (Dh _ _ _).mp
 refine ⟨ME a c,?_,k,e,f,fun i hi hi'=>g i hi (Nat.le_of_lt hi')⟩
 cases a <;> cases c <;> simp [ME,dirs]
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.Bq OMA.S_oeis_a225552
private def Qb (x y:Int):
 (x,y) ∈ [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]↔
  (x≠0∨y≠0)∧ |x|≤1∧ |y|≤1:=by
 simp [abs_le]
 omega
def Jq (n:Nat)(w u:Square):
  u ∈ zp1 n w↔OnBoard n (A8 u)∧KAdj (A8 w) (A8 u):=by
 obtain ⟨x,y⟩:=u
 unfold zp1
 rw [List.mem_filterMap]
 constructor
 ·rintro ⟨⟨dx,dy⟩,hd,hu⟩
  rw [Qb] at hd
  simp only [Option.ite_none_right_eq_some,jqb,decide_eq_true_eq,
   Option.some.injEq,Square.mk.injEq] at hu
  simp only [A8,OnBoard,KAdj,ne_eq,Prod.mk.injEq,abs_le] at*
  omega
 ·intro h
  refine ⟨((x:Int)-w.x,(y:Int)-w.y),?_,?_⟩
  ·rw [Qb]
   simp only [A8,OnBoard,KAdj,ne_eq,Prod.mk.injEq,abs_le] at*
   omega
  ·simp only [Option.ite_none_right_eq_some,jqb,decide_eq_true_eq,
    Option.some.injEq,Square.mk.injEq]
   simp only [A8,OnBoard] at h
   omega
def XO (u b:Square):
 sep u b=true↔A8 u≠A8 b∧¬ KAdj (A8 u) (A8 b):=by
 simp only [sep,j1,decide_eq_true_eq,A8,KAdj,ne_eq,Prod.mk.injEq,abs_le]
 omega
def Z4 {n:Nat}{b:Square}{v:Point}
  (a:OnBoard n v)(d:KAdj (A8 b) v):
  ∃ u ∈ zp1 n b,A8 u=v:=by
 let u:Square:=⟨v.1.toNat,v.2.toNat⟩
 have c:A8 u=v:=by
  exact kt (ja a.1) (ja a.2.2.1)
 exact ⟨u,(Jq n b u).mpr (c.symm ▸ And.intro a d),c⟩
def ZV {n c:Nat}{w q b u:Square}(a:u ∈ zp1 n w)
 (d:sep u b=true)(e:AG n c b q≠AG n c b u):
 WMove n (A8 w) (A8 q) (A8 b) (A8 u) (A8 q):=by
 obtain ⟨f,g⟩:=(Jq n w u).mp a
 obtain ⟨h,hn⟩:=(XO u b).mp d
 refine .inl ⟨rfl,f,g,?_,h,hn⟩
 intro i
 have eq:u=q:=by cases u;cases q;simpa [A8] using i
 exact e (congrArg (AG n c b) eq.symm)
def EU (n c:Nat)(b q:Square)(hn:2≤n):
 Ac c n (A8 b) (A8 q)=DM c (AG n c b q):=by
 simp only [A8,AG,Ac,DM,Prod.mk.injEq,
 DJ n c b.x q.x hn,DJ n c b.y q.y hn]
 omega
def B8 (n c:Nat)(b:Square):List Square:=
 D6 (FL n c b.x-BG c b.x) (FL n c b.y-BG c b.y)
 (BG c b.x) (BG c b.y)
def F9 {n c:Nat}{b w:Square}(h:w ∈ B8 n c b):
  w.x<n∧w.y<n∧BT c b w=true:=by
 obtain ⟨x,f,d⟩:=List.mem_flatMap.mp h
 obtain ⟨y,g,rfl⟩:=List.mem_map.mp d
 have a (p i:Nat) (hi:i ∈ jqd (FL n c p-BG c p)):
   BG c p+i<n∧BG c p+i<p+c:=by
  rw [List.mem_range] at hi
  have e:BG c p+i<FL n c p:=by omega
  exact ⟨jx e (Nat.min_le_left _ _),jx e (Nat.min_le_right _ _)⟩
 obtain ⟨x1,j⟩:=a b.x x f
 obtain ⟨y1,k⟩:=a b.y y g
 refine ⟨x1,y1,?_⟩
 unfold BT
 apply decide_eq_true
 simp only [max_lt_iff,BG] at*
 omega
private def Zw {n:Nat}{w u:Square}{d:Int×Int}
 (a:d ∈ Gp)(b:(u.x:Int)=w.x+d.1)(c:(u.y:Int)=w.y+d.2)
 (ux:u.x<n)(uy:u.y<n):u ∈ zp1 n w:=by
 apply List.mem_filterMap.mpr
 refine ⟨d,a,?_⟩
 simp only [Option.ite_none_right_eq_some,jqb,decide_eq_true_eq,
 ←b,←c,Int.toNat_natCast]
 exact ⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩,trivial⟩
def aR {n c j:Nat}{b w q u:Square}
  (hn:3≤n)(m:q.x<n)(p:q.y<n)(r:BT c b w=true)
  (ux:u.x<n)(uy:u.y<n)(A:sep u b=true)
  (l:∀ s:Square,s.x<2*c+3→s.y<2*c+3→ix (2*c+3) s=j→
   (z02 n c b).testBit (8*j)=true∧s≠AG n c b u)
  (g:Lz n c b w (ix (2*c+3) (AG n c b q)) u j):
  ∃ s:Square,s.x<2*c+3∧s.y<2*c+3∧ix (2*c+3) s=j∧
   ∃ t,WMove n (A8 w) (A8 q) (A8 b) (A8 u) t∧
    Ac c n (A8 b) t=DM c s:=by
 let R:=2*c+3
 let v:=AG n c b q
 have a:v.x<R:=Ak n c b.x q.x
 have f:v.y<R:=Ak n c b.y q.y
 rcases g with ⟨eq,d,hd,hx,hy⟩|⟨rfl,h⟩
 ·exact ⟨v,a,f,eq.symm,A8 q,ZV (Zw hd hx hy ux uy) A
   (l v a f eq.symm).2,EU n c b q (by omega)⟩
 ·suffices haxis:∃ s:Square,s.x<R∧s.y<R∧ix R s=j∧
    s≠AG n c b u∧s≠AG n c b b∧
    Ek (fun z=>z=A8 (AG n c b u)∨z=A8 (AG n c b b))
     (A8 v) (A8 s) by
   obtain ⟨s,i,k,rfl,sw,B,hr⟩:=haxis
   simp only [BT,decide_eq_true_eq,max_lt_iff] at r
   exact ⟨s,i,k,rfl,Nv n c b u q b s hn m p i k
    (l s i k rfl).1
    (.inr (.inr ⟨by omega,by omega⟩)) (.inr (.inr ⟨by omega,by omega⟩))
    (.inr (.inr ⟨by omega,by omega⟩)) (.inr (.inr ⟨by omega,by omega⟩)) sw B hr⟩
  rcases h with ⟨_,hk,e⟩|⟨_,hk,e⟩|⟨_,hk,e⟩|⟨_,hk,e⟩
  ·exact Km false false a f hk e
  ·exact Km false true a f hk e
  ·exact Km true false a f hk e
  ·exact Km true true a f hk e
def aZ (n c:Nat)(b:Square)(a:Nat):Prop:=
 let R:=2*c+3
 let vN:=B8 n c b
 ∀ l,(hl:l<vN.length)→sep vN[l] b=true→ ∀ s:Square,s.x<R→s.y<R→
 AH a (R*R*l+ix R s)<118→
 (z02 n c b).testBit (8*ix R s)=true∧s≠AG n c b vN[l]
end Bn.AY
namespace Bn.Aw
open Bn.DE Bn.AY
def PW (a lo b:Nat):slice a lo b<2^(8*b):=by
 unfold slice
 apply ju Nat.and_le_right
 rw [jqa,ka,AN]
 exact Nat.sub_lt (by exact ke (by decide)) (by decide)
def Ku {b j:Nat}(a lo:Nat)(c:j< b):
 AH (slice a lo b) j=AH a (lo+j):=by
 apply Mc
 intro t d
 simp only [slice,AN,kh,Nat.testBit_shiftRight,
 jqa,ka,kn]
 rw [show 8*lo+(8*j+t)=8*(lo+j)+t by omega,decide_eq_true (show 8*j+t<8*b by omega),
 Bool.and_true]
def jO (rows c a b raw:Nat):Nat:=
 AQ raw fun x=>
 if c=17 then slice x (BL a b 0) (441*(c*rows))
 else Fw (8*(441*c)) ((jqd rows).map (fun i=>
 slice x (BL (a+i) b 0) (441*c)))
private def Wj (rows c a b raw:Nat):
  let d:=jO rows c a b raw
  d<2^(8*(441*(c*rows)))∧∀ x y j,x< rows→y< c→j<441→
   AH d (441*(c*x+y)+j)=AH raw (BL (a+x) (b+y) j):=by
 simp only [jO,Bd]
 split
 ·subst c
  refine ⟨PW _ _ _,?_⟩
  intro x y j g e f
  rw [Ku _ _ (BK (BK g e) f)]
  have he:BL a b 0+(441*(17*x+y)+j)=BL (a+x) (b+y) j:=by
   unfold BL;omega
  rw [he]
 ·let l:=(jqd rows).map (fun i=>slice raw (BL (a+i) b 0) (441*c))
  have k:∀ p ∈ l,p<2^(8*(441*c)):=by
   intro p hp;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hp
   exact PW _ _ _
  obtain ⟨h,m⟩:=JN k
  have n:l.length=rows:=by simp [l]
  rw [n,jT 441 c rows] at h
  refine ⟨h,?_⟩
  intro x y j g e f
  have he:=m x (441*y+j) (by omega) (BK e f)
  simp only [l,List.getElem_map,List.getElem_range,Ku _ _ (BK e f)] at he
  rw [jJ,← jT 441 c x,Nat.add_assoc,he]
  congr 1
  unfold BL
  omega
def Fv (n:Nat)(b:Square)(raw:Nat):Nat:=
 let x0:=BG 9 b.x
 let y0:=BG 9 b.y
 jO (FL n 9 b.x-x0) (FL n 9 b.y-y0) (x0+8-b.x) (y0+8-b.y) raw
def Nj (n:Nat)(b:Square)(raw:Nat):
 let a:=Fv n b raw
 let vN:=B8 n 9 b
 a<2^(8*(441*vN.length))∧∀ k,(hk:k<vN.length)→ ∀ j,j<441→
  AH a (441*k+j)=AH raw (BL (vN[k].x+8-b.x) (vN[k].y+8-b.y) j):=by
 simp only [Fv,B8]
 refine ⟨by rw [DS];exact (Wj _ _ _ _ _).1,?_⟩
 intro k hk j f
 have c:=hk
 rw [DS] at c
 obtain ⟨x,y,d,e,rfl⟩:=F6 c
 rw [(Wj _ _ _ _ _).2 _ _ _ d e f,JX _ _ d e]
 congr 2 <;> dsimp only [BG] <;> omega
def WO (a:KJ)(v:Square)(raw:Nat):Prop:=
 raw<2^(3528*289)∧∀ z j,j<441→AH (a z v) j=
 if BT 9 v z then AH raw (BL (z.x+8-v.x) (z.y+8-v.y) j) else 0
private def Zl {w u n:Nat}(f:Bool)(a:w<n)(b:u<n)
 (h:w≤u+8∧u≤ w+8):(if f then 16-(w+8-u) else w+8-u)=
  (if f then n-1-w else w)+8-(if f then n-1-u else u):=by split <;> omega
private def nT {n:Nat}{u w:Square}(f:Frame)
 (a:w.x<n∧w.y<n)(b:u.x<n∧u.y<n)(h:BT 9 u w=true):
 let z:=AO n f w
 let v:=AO n f u
 AO 17 f ⟨w.x+8-u.x,w.y+8-u.y⟩=⟨z.x+8-v.x,z.y+8-v.y⟩:=by
 rw [IL] at h
 have c:=Zl f.fx a.1 b.1 (by omega)
 have d:=Zl f.fy a.2 b.2 (by omega)
 simp only [AO,z0g,show 17-1=16 by decide,c,d]
 split <;> rfl
private def nS {n:Nat}{u w:Square}(f:Frame)
 (a:w.x<n∧w.y<n)(b:u.x<n∧u.y<n):
 BT 9 (AO n f u) (AO n f w)=true↔BT 9 u w=true:=by
 simp only [IL,AO,z0g]
 split <;> simp only <;> split <;> split <;> omega
def Y6 (n:Nat)(b:Square)(pages:Square→Nat)(r:vT):Nat:=
 Fv n b (Qk b r.u (OU r.sw r.fx r.fy (pages r.u)))
def jv {n:Nat}{b:Square}{a:KJ}{pages:Square→Nat}
  (l:R9 21 a)
  (hp:∀ u ∈ zp1 n b,WO a (AO n (zp0 n u) u) (pages u)):
  JE n 9 b (B8 n 9 b) a (Y6 n b pages):=by
 intro u m
 have hr:=hp u m
 let vN:=B8 n 9 b
 let f:=zp0 n u
 let v:=AO n f u
 let raw:=OU f.sw f.fx f.fy (pages u)
 let c:=Fv n b (Qk b u raw)
 obtain ⟨hn,_,_,s⟩:=(Jq _ _ _).mp m
 simp only [OMA.S_oeis_a225552.OnBoard,A8,abs_le] at hn s
 have d:u.x<n∧u.y<n:=by omega
 obtain ⟨t,w⟩:=Nj n b (Qk b u raw)
 have g (k:Nat) (hk:k<vN.length) (j:Nat) (hj:j<441):
   AH c (441*k+j)=AH (a (AO n f vN[k]) v) j:=by
  obtain ⟨p,q,z⟩:=F9 (jb hk)
  have r:=Xz (raw:=pages u) f hr.1
  rw [w _ hk _ hj,Ym b u vN[k] (by omega) z r.1 hj,hr.2 _ _ hj,
   Bool.eq_iff_iff.mpr (nS f ⟨p,q⟩ d)]
  split
  ·next h=>
   have eq:=nT f ⟨p,q⟩ d h
   rw [IL] at h
   have e:=r.2 (vN[k].x+8-u.x) (vN[k].y+8-u.y) j (by omega) (by omega) hj
   simpa only [eq] using e
  ·rfl
 refine ⟨?_,?_⟩
 case refine_2=>
  intro k hk j hj
  dsimp only
  intro lo _
  have h:=g k hk j hj
  exact ⟨jp lo h.le,h.symm.le⟩
 change EI (441*vN.length) c
 refine ⟨⟨t,?_⟩,?_⟩
 ·intro i hi
  obtain ⟨k,j,hk,hj,rfl⟩:=F6 hi
  rw [g _ hk _ hj]
  exact (l _ _).1.2 j hj
 ·intro i hi
  obtain ⟨k,j,hk,hj,rfl⟩:=F6 hi
  rw [g _ hk _ hj]
  exact (l _ _).2 j hj
private def e7 {R y lo hi:Nat}(a:y<R)(c:hi≤R):
 Aa (R*R) (FQ R y lo hi):=by
 apply JK
 intro j b
 obtain ⟨k,d,e⟩:=(Br (by unfold AN;omega:0<R*AN)).mp b
 refine ⟨R*(lo+k)+y,BK (show lo+k<R by omega) a,?_⟩
 rw [e]
 change (R*lo+y)*8+k*(R*8)=8*(R*(lo+k)+y)
 rw [jJ R lo k,jh,jJ 8 _ y,jJ 8 (R*lo) (R*k)]
 ac_rfl
private def eO {R x lo hi:Nat}(a:x<R)(c:hi≤R):
 Aa (R*R) (FU R x lo hi):=by
 apply JK
 intro j b
 obtain ⟨k,d,e⟩:=(Br (by decide:0<AN)).mp b
 refine ⟨R*x+(lo+k),BK a (show lo+k<R by omega),?_⟩
 rw [e]
 change (R*x+lo)*8+k*8=8*(R*x+(lo+k))
 rw [←jh,Nat.add_assoc,jqc]
def V9 (n c:Nat)(b w:Square):
  Aa ((2*c+3)*(2*c+3)) (OM n c b w):=by
 let R:=2*c+3
 let p:=AG n c b w
 let u:=AG n c b b
 have ux:u.x<R:=Ak n c b.x b.x
 have uy:u.y<R:=Ak n c b.y b.y
 have a:p.x<R:=Ak n c b.x w.x
 have d:p.y<R:=Ak n c b.y w.y
 change Aa (R*R) (attack R p u)
 unfold attack
 dsimp only
 exact Db (Db (Db (e7 uy (by omega))
   (e7 uy (by split <;> omega))) (eO ux (by omega)))
  (eO ux (by split <;> omega))
def Pt {n c k:Nat}{b s:Square}{vN:List Square}
  (d:k<vN.length)(g:s.x<2*c+3)(j:s.y<2*c+3)
  (h:AH (DB n c b vN).reject
   ((2*c+3)*(2*c+3)*k+ix (2*c+3) s)=0):
  ∀ u ∈ zp1 n b,(Gz n c b u vN[k]).testBit (8*ix (2*c+3) s)=false:=by
 let R:=2*c+3
 let i:=ix R s
 let cap:=fun u=>BU (8*(R*R)) (Gz n c b u) vN
 have hi:i<R*R:=BK g j
 have e:AH (Je cap (zp1 n b)) (R*R*k+i)≤0:=by
  rw [←h]
  simp only [DB,GC]
  exact jp Nat.right_le_or Nat.left_le_or
 intro u l
 by_cases a:(Gz n c b u vN[k]).testBit (8*i)=true
 ·rw [Bc (Ld n c b u vN[k]) hi] at a
  have eq:=(DQ (vN:=vN) (fun w _=>Ld n c b u w)).2 k i d hi
  have m:=(Kk (us:=zp1 n b) (f:=cap) (fun v _=>
   (DQ (vN:=vN) (fun w _=>Ld n c b v w)).1)).2
    _ (BK d hi)
  exact j2 ((by omega:AH (Je cap (zp1 n b)) (R*R*k+i)≠1)
   (m.mpr ⟨u,l,eq.trans a⟩))
 ·exact Bool.eq_false_iff.mpr a
def RQ {n c k:Nat}{b s:Square}{vN:List Square}
  (l:k<vN.length)(A:s.x<2*c+3)(B:s.y<2*c+3)
  (h:AH (DB n c b vN).reject
   ((2*c+3)*(2*c+3)*k+ix (2*c+3) s)=0)
  (none:∀ u ∈ zp1 n b,(Lc n c b u vN[k]).testBit (8*ix (2*c+3) s)=false):
  (OM n c b vN[k]).testBit (8*ix (2*c+3) s)=true∧
  AH (DB n c b vN).mate ((2*c+3)*(2*c+3)*k+ix (2*c+3) s)=1:=by
 let R:=2*c+3
 let i:=ix R s
 let j:=R*R*k+i
 let m:=R*R*vN.length
 let all:=A9 (8*(R*R)) vN.length*z01 R
 let a:=Je (fun u=>(Lg n c b vN u).legal) (zp1 n b)
 let check:=BU (8*(R*R)) (OM n c b) vN
 let d:=BU (8*(R*R)) (RP n c b) vN |||
  Je (fun u=>BU (8*(R*R)) (Gz n c b u) vN) (zp1 n b)
 have hi:i<R*R:=BK A B
 have f:j< m:=BK l hi
 have r:AH all j=1:=by
  have e:all=A9 8 m:=(I9 n c b vN).hall
  rw [e]
  exact (Bp m).2 j f
 have t:AH a j=0:=by
  obtain ⟨C,D⟩:=Kk (us:=zp1 n b) (fun u _=>ON n c b vN u)
  have p:AH a j≤1:=C.2 j f
  by_cases E:AH a j=1
  ·obtain ⟨u,F,G⟩:=(D j f).mp E
   have eq:=(DQ (vN:=vN) (fun w _=>KX n c b u w)).2 k i l hi
   have q:=(Bc (KX n c b u vN[k]) hi).mpr (eq.symm.trans G)
   rw [none u F] at q
   contradiction
  ·omega
 have v:=DQ (vN:=vN) (fun w _=>V9 n c b w)
 have H:AH check j≤1:=v.1.2 j f
 change AH (d ||| ((all ^^^ a) &&& (all ^^^ check))) j=0 at h
 rw [GC,EK,IE,IE,r,t] at h
 have z:AH d j=0:=Nat.eq_zero_of_le_zero (jp Nat.left_le_or (Nat.le_of_eq h))
 have g:AH check j=1:=by
  by_cases g:AH check j=0
  ·rw [g,z] at h
   contradiction
  ·omega
 constructor
 ·exact (Bc (V9 n c b vN[k]) hi).mpr ((v.2 k i l hi).symm.trans g)
 ·change AH ((all ^^^ a) &&& check &&& (all ^^^ d)) j=1
  rw [EK,EK,IE,IE,r,t,z,g]
  rfl
end Bn.Aw
namespace Bn.AY
open Bn.DE Bn.Aw OMA.Bq OMA.S_oeis_a225552
def z0c (n c:Nat)(a:KJ)(w q b:Square):Nat:=
 let f:=zp0 n b
 let v:=AO n f b
 AH (a (AO n f w) v)
 (ix (2*c+3) (AG n c v (AO n f q)))
private def Qn {a b:Square}(h:A8 a=A8 b):a=b:=by
 cases a
 cases b
 simpa [A8] using h
private def jS {n c:Nat}{b w q u:Square}
 (hn:3≤n)(d:2≤ c)(e:w.x<n)(f:w.y<n)
 (g:q.x<n)(h:q.y<n)(a:q≠w)(i:BT c b w=true)
 (j:u ∈ zp1 n b):
 (Lc n c b u w).testBit (8*ix (2*c+3) (AG n c b q))=true↔
  BMove n (A8 w) (A8 q) (A8 b) (A8 u):=by
 obtain ⟨k,l⟩:=(Jq n b u).mp j
 simp only [OnBoard,A8] at k
 exact RK b w q u d hn e f g h (by omega) (by omega) a i l
private def ZG {n c:Nat}{b w q u:Square}
  (d:BT c b w=true)(hm:BMove n (A8 w) (A8 q) (A8 b) (A8 u))
  (h:(Gz n c b u w).testBit (8*ix (2*c+3) (AG n c b q))=false):
  A8 u≠A8 q:=by
 intro e
 have f:=(XO u w).mpr ⟨hm.2.2.1,hm.2.2.2.1⟩
 have a:sep w u=true:=by
  simpa only [sep,Nat.max_comm] using f
 have g:=Qn e
 rw [Gz,d,a,Bool.and_self,if_pos rfl,g] at h
 simp [bit,AN,km] at h
def Oj {n:Nat}{w q b u:Point}
  (e:OnBoard n w)(f:OnBoard n q)(a:q≠w)
  (h:BMove n w q b u)(c:u≠q):Start n w q u:=by
 have g:¬ KAdj w u:=by
  intro d
  apply h.2.2.2.1
  exact ⟨h.2.2.1,by rw [abs_sub_comm];exact d.2.1,by rw [abs_sub_comm];exact d.2.2⟩
 exact ⟨e,f,h.1,Ne.symm a,Ne.symm c,Ne.symm h.2.2.1,g,h.2.2.2.2.resolve_left c⟩
def WV {n c k t:Nat}{b q:Square}{vN:List Square}{H:KJ}{d:vT→Nat}
  (hn:3≤n)(P:2≤ c)(J:JE n c b vN H d)
  (l:k<vN.length)(K:vN[k].x<n)(L:vN[k].y<n)
  (m:BT c b vN[k]=true)
  (Q:b.x<n)(r:b.y<n)(v:q.x<n)(A:q.y<n)
  (M:t≤118)
  (f:AH (Fn n c b (DB n c b vN) d)
   (Dw n c k b q)≤t):
  let w:=vN[k]
  let reply:=BMove n (A8 w) (A8 q) (A8 b)
  ((Attacked (A8 w) (A8 q) (A8 b)∧48≤B3 n b+t)∨∃ z,reply z)∧
  ∀ z,reply z→z≠A8 q∧Start n (A8 w) (A8 q) z∧
   ∃ u ∈ zp1 n b,A8 u=z∧
    let p:=z0c n c H w q u
    5≤p∧p≤118∧B3 n u+p≤B3 n b+t:=by
 let w:=vN[k]
 let s:=AG n c b q
 have B:s.x<2*c+3:=E0 n c b.x q.x
 have C:s.y<2*c+3:=E0 n c b.y q.y
 obtain ⟨D,E⟩:=(Lh n c b vN J).2
  _ (MA n c b q l) t M f
 have R:=(KY l B C D).2
 have j:q≠w:=fun he=>R (congrArg (AG n c b) he)
 have N (u:Square) (hu:u ∈ zp1 n b):=
  jS (b:=b) hn P K L v A j m hu
 let reply:=BMove n (A8 w) (A8 q) (A8 b)
 constructor
 ·by_cases O:∃ z,reply z
  ·exact ks O
  have a (u:Square) (hu:u ∈ zp1 n b):
    (Lc n c b u w).testBit (8*ix (2*c+3) s)=false:=
   Bool.eq_false_iff.mpr (fun h=>O ⟨_,(N u hu).mp h⟩)
  obtain ⟨g,hm⟩:=RQ l B C D a
  have zK:max 4 (48-B3 n b)≤t:=E hm
  have F:=m
  simp only [BT,decide_eq_true_eq,max_lt_iff] at F
  refine kr ⟨?_,by omega⟩
  exact (OD b vN[k] q b (by omega:1≤ c) (by omega:2≤n)
   K L v A Q r j
   (.inr (.inr ⟨by omega,by omega⟩)) (.inr (.inr ⟨by omega,by omega⟩))
   (.inr (.inr ⟨by omega,by omega⟩)) (.inr (.inr ⟨by omega,by omega⟩))).mp g
 ·intro z hm
  obtain ⟨u,hu,rfl⟩:=Z4 hm.1 hm.2.1
  have i:=ZG m hm (Pt l B C D u hu)
  have G:=Oj (w:=A8 vN[k]) (by simp only [OnBoard,A8];omega)
   (by simp only [OnBoard,A8];omega) (fun e=>j (Qn e)) hm i
  exact ⟨i,G,u,hu,rfl,TB J (by omega) l v A M f hu
   ((N u hu).mpr hm)⟩
end Bn.AY
namespace OMA.BH
open OMA.S_oeis_a225552 OMA.Bq
abbrev Point:=ℤ×ℤ
def Far (d:ℤ)(p q:Point):Prop:=
 d≤p.1-q.1∨d≤q.1-p.1∨d≤p.2-q.2∨d≤q.2-p.2
private def SY {p q:Point}(h:KAdj p q):
 -1≤p.1-q.1∧p.1-q.1≤1∧-1≤p.2-q.2∧p.2-q.2≤1:=by
 obtain ⟨_,c,f⟩:=h
 obtain ⟨a,b⟩:=abs_le.mp c
 obtain ⟨d,e⟩:=abs_le.mp f
 exact ⟨a,b,d,e⟩
private def P7 {d:ℤ}{a b:Point}(h:Far d a b):Far d b a:=by
 unfold Far at*
 omega
private def Et {d:ℤ}{a b u:Point}(h:Far d a b)
 (c:KAdj b u):Far (d-1) a u:=by
 have e:=SY c
 unfold Far at*
 omega
private def tA {d:ℤ}{a b:Point}(c:0<d)(h:Far d a b):a≠b:=by
 intro e
 subst b
 unfold Far at h
 omega
private def J8 {d:ℤ}{a b:Point}(c:2≤d)(h:Far d a b):
 ¬ KAdj a b:=by
 intro e
 have:=SY e
 unfold Far at h
 omega
private def Jh (n:ℕ)(x:ℤ)(hn:2≤n)
 (a:0≤x∧x<n):
 ∃ y:ℤ,(0≤y∧y<n)∧y≠x∧ |x-y|≤1:=by
 by_cases h:x+1<n
 ·exact ⟨x+1,⟨by omega,h⟩,by omega,abs_le.mpr ⟨by omega,by omega⟩⟩
 ·exact ⟨x-1,⟨by omega,by omega⟩,by omega,abs_le.mpr ⟨by omega,by omega⟩⟩
private def ND (n:ℕ)(x rook:ℤ)(hn:2≤n)
  (a:0≤x∧x<n):
  ∃ y:ℤ,(0≤y∧y<n)∧y≠rook∧ |x-y|≤1:=by
 by_cases h:x=rook
 ·subst rook
  exact Jh n x hn a
 ·exact ⟨x,a,h,by simp⟩
def MG (n:ℕ)(w q b:Point)(hn:2≤n)
  (d:OnBoard n b)(v:Far 3 w b)(z:Far 2 q b):
  ∃ u,BMove n w q b u∧u≠q:=by
 have i:∃ u:Point,OnBoard n u∧KAdj b u∧u.1≠q.1∧u.2≠q.2:=by
  by_cases B:2≤q.1-b.1∨2≤b.1-q.1
  ·obtain ⟨x,hx,f,a⟩:=Jh n b.1 hn ⟨d.1,d.2.1⟩
   obtain ⟨y,hy,g,c⟩:=ND n b.2 q.2 hn ⟨d.2.2.1,d.2.2.2⟩
   have j:x≠q.1:=by
    obtain ⟨l,r⟩:=abs_le.mp a
    omega
   refine ⟨(x,y),⟨hx.1,hx.2,hy.1,hy.2⟩,⟨?_,a,c⟩,j,g⟩
   intro k
   exact f (congrArg (fun p:Point=>p.1) k).symm
  ·obtain ⟨x,hx,f,a⟩:=ND n b.1 q.1 hn ⟨d.1,d.2.1⟩
   obtain ⟨y,hy,g,c⟩:=Jh n b.2 hn ⟨d.2.2.1,d.2.2.2⟩
   have m:y≠q.2:=by
    obtain ⟨l,r⟩:=abs_le.mp c
    unfold Far at z
    omega
   refine ⟨(x,y),⟨hx.1,hx.2,hy.1,hy.2⟩,⟨?_,a,c⟩,f,m⟩
   intro k
   exact g (congrArg (fun p:Point=>p.2) k).symm
 obtain ⟨u,A,t,hx,hy⟩:=i
 have h:Far 2 u w:=P7 (Et v t)
 have s:u≠q:=by intro e;exact hx (congrArg ku e)
 refine ⟨u,⟨A,t,tA (by decide) h,J8 (by decide) h,ks ?_⟩,s⟩
 rw [DA]
 simp [Ne.symm hx,Ne.symm hy]
def Xm {n:ℕ}{w q b:Point}(h:Start n w q b):
  (q.1≠w.1∧q.1≠b.1)∨(q.2≠w.2∧q.2≠b.2):=by
 obtain ⟨_,_,_,d,c,_,_,g⟩:=h
 by_cases i:q.1=w.1
 ·have j:q.2≠w.2:=fun h=>d (kt i h).symm
  refine ks ⟨j,?_⟩
  intro e
  have k:q.1≠b.1:=fun h=>c (kt h e)
  apply g
  rw [DA]
  exact kr ⟨e,by omega⟩
 ·by_cases a:q.1=b.1
  ·have f:q.2≠b.2:=fun h=>c (kt a h)
   refine ks ⟨?_,f⟩
   intro j
   apply g
   rw [DA]
   exact ks ⟨a,by omega⟩
  ·exact kr ⟨i,a⟩
def OI (n:ℕ)(b:ℤ):ℤ:=
 if 2*b≤(n:ℤ)-1 then (n:ℤ)-1 else 0
def OnEdge (n:ℕ)(q:Point):Prop:=
 q.1=0∨q.1=(n:ℤ)-1∨q.2=0∨q.2=(n:ℤ)-1
private def Nl {n:ℕ}{b:ℤ}
 (hn:2≤n)(_hb:0≤b∧b<n):
 (0≤OI n b∧OI n b<n)∧
 (OI n b=0∨OI n b=(n:ℤ)-1)∧
 (((n/2:ℕ):ℤ)≤OI n b-b∨((n/2:ℕ):ℤ)≤b-OI n b):=by
 unfold OI
 split <;> omega
private def Tf {n:ℕ}{w q b:Point}{y:ℤ}
  (d:OnBoard n q)(e:0≤y∧y<n)(hm:q.2≠y)
  (f:q.1≠w.1)(g:q.1≠b.1):
  WMove n w q b w (q.1,y):=by
 refine ks ⟨rfl,⟨d.1,d.2.1,e.1,e.2⟩,?_,?_,?_⟩
 ·intro c
  exact f (by have hh:=congrArg (fun p:Point=>p.1) c;exact hh)
 ·intro c
  exact g (by have hh:=congrArg (fun p:Point=>p.1) c;exact hh)
 ·apply (Dh _ _ _).mpr
  refine ks ⟨rfl,?_⟩
  have a:∀ t:ℤ,¬ ((q.1,t)=w∨(q.1,t)=b):=by
   rintro t (c | c)
   ·exact f (by have hh:=congrArg (fun p:Point=>p.1) c;exact hh)
   ·exact g (by have hh:=congrArg (fun p:Point=>p.1) c;exact hh)
  by_cases h:q.2<y
  ·exact kr ⟨h,fun t _ _=>a t⟩
  ·exact ks ⟨by omega,fun t _ _=>a t⟩
private def OZ {n:ℕ}{w q b:Point}{x:ℤ}
  (d:OnBoard n q)(e:0≤x∧x<n)(hm:q.1≠x)
  (f:q.2≠w.2)(g:q.2≠b.2):
  WMove n w q b w (x,q.2):=by
 refine ks ⟨rfl,⟨e.1,e.2,d.2.2.1,d.2.2.2⟩,?_,?_,?_⟩
 ·intro c
  exact f (by have hh:=congrArg (fun p:Point=>p.2) c;exact hh)
 ·intro c
  exact g (by have hh:=congrArg (fun p:Point=>p.2) c;exact hh)
 ·apply (Dh _ _ _).mpr
  refine kr ⟨rfl,?_⟩
  have a:∀ t:ℤ,¬ ((t,q.2)=w∨(t,q.2)=b):=by
   rintro t (c | c)
   ·exact f (by have hh:=congrArg (fun p:Point=>p.2) c;exact hh)
   ·exact g (by have hh:=congrArg (fun p:Point=>p.2) c;exact hh)
  by_cases h:q.1<x
  ·exact kr ⟨h,fun t _ _=>a t⟩
  ·exact ks ⟨by omega,fun t _ _=>a t⟩
def Zv (n:ℕ)(w q b:Point)(hn:4≤n)
  (h:Start n w q b)(l:Far 3 w b)
  (m:q.1≠OI n b.1)(p:q.2≠OI n b.2):
  ∃ r,WMove n w q b w r∧OnEdge n r∧Far (n/2:ℕ) r b∧
   (∃ u,BMove n w r b u)∧
   (∀ u,BMove n w r b u→u≠r∧Start n w r u∧Far (((n/2:ℕ):ℤ)-1) r u):=by
 have axis:=Xm h
 obtain ⟨s,f,g,_,_,_,_,_⟩:=h
 obtain ⟨r,mv,ho,hedge,zAE⟩:
   ∃ r,WMove n w q b w r∧OnBoard n r∧OnEdge n r∧Far (n/2:ℕ) r b:=by
  rcases axis with ⟨hw',hb'⟩ | ⟨hw',hb'⟩
  ·obtain ⟨a,c,d⟩:=Nl (by omega:2≤n) ⟨g.2.2.1,g.2.2.2⟩
   refine ⟨(q.1,OI n b.2),Tf f a p hw' hb',
    ⟨f.1,f.2.1,a.1,a.2⟩,?_,?_⟩
   ·exact ks (ks c)
   ·exact ks (ks d)
  ·obtain ⟨a,c,d⟩:=Nl (by omega:2≤n) ⟨g.1,g.2.1⟩
   refine ⟨(OI n b.1,q.2),OZ f a m hw' hb',
    ⟨a.1,a.2,f.2.2.1,f.2.2.2⟩,?_,?_⟩
   ·rcases c with hl | hr
    ·exact kr hl
    ·exact ks (kr hr)
   ·rcases d with hl | hr
    ·exact kr hl
    ·exact ks (kr hr)
 have hf:Far 2 r b:=by unfold Far at*;omega
 obtain ⟨u,v,_⟩:=MG n w r b (by omega) g l hf
 refine ⟨r,mv,hedge,zAE,⟨u,v⟩,?_⟩
 intro t i
 have st:=i.2.1
 have j:t≠r:=by
  intro e
  subst t
  exact J8 (by decide:(2:ℤ)≤2) (P7 hf) st
 have k:Far 2 w t:=Et l st
 have x:w≠r:=by
  rcases mv with ⟨_,_,adj,_,_,_⟩ | ⟨_,_,ne,_,_⟩
  ·exact j2 (adj.1 rfl)
  ·exact Ne.symm ne
 refine ⟨j,⟨s,ho,i.1,x,Ne.symm j,Ne.symm i.2.2.1,J8 (by decide) k,?_⟩,
  Et zAE st⟩
 exact i.2.2.2.2.resolve_left j
def safe_park (n:ℕ)(w q b:Point)(hn:4≤n)
 (h:Start n w q b)(c:Far 3 w b)(d:KAdj b q):
 ∃ r,WMove n w q b w r∧OnEdge n r∧Far (n/2:ℕ) r b∧
  (∃ u,BMove n w r b u)∧
  (∀ u,BMove n w r b u→u≠r∧Start n w r u∧Far (((n/2:ℕ):ℤ)-1) r u):=by
 have near:=SY d
 have a:=h.2.2.1
 have e:=(Nl (by omega:2≤n) ⟨a.1,a.2.1⟩).2.2
 have f:=(Nl (by omega:2≤n) ⟨a.2.2.1,a.2.2.2⟩).2.2
 exact Zv n w q b hn h c (by omega) (by omega)
def z0j (n:ℕ)(w q b u:Point)(hn:2≤n)
  (start:Start n w q b)(a:KAdj w u)(j:OnBoard n u)
  (d:u≠q)(l:Far 4 w b)(k:Far 2 q b):
  WMove n w q b u q∧(∃ t,BMove n u q b t)∧
   ∀ t,BMove n u q b t→t≠q∧Start n u q t:=by
 obtain ⟨_,f,g,_,_,_,_,_⟩:=start
 have i:Far 3 u b:=P7 (Et (P7 l) a)
 obtain ⟨t,m,_⟩:=MG n u q b hn g i k
 refine ⟨kr ⟨rfl,j,a,d,tA (by decide) i,J8 (by decide) i⟩,
  ⟨t,m⟩,?_⟩
 intro v h
 have c:v≠q:=by
  intro e
  subst v
  exact J8 (by decide:(2:ℤ)≤2) (P7 k) h.2.1
 have hf:Far 2 u v:=Et i h.2.1
 exact ⟨c,j,f,h.1,d,Ne.symm c,Ne.symm h.2.2.1,
  J8 (by decide) hf,h.2.2.2.2.resolve_left c⟩
def z0d (w u b t:Point)(h:Far 7 w b)
  (a:u=w∨KAdj w u)(c:KAdj b t):Far 5 u t:=by
 rcases a with rfl | a
 ·have hf:=Et h c
  unfold Far at*
  omega
 ·exact Et (P7 (Et (P7 h) a)) c
def Ud {n:ℕ}{w q b:Point}
  (h:Start n w q b)(d:KAdj b q):
  q.1≠b.1∧q.2≠b.2:=by
 have hf:=SY d
 have c:=h.2.2.2.2.2.2.2
 have hn:=h.2.2.2.2.1
 rw [DA] at c
 constructor
 ·intro a
  have hy:q.2≠b.2:=fun hy=>hn (kt a hy)
  apply c
  refine ks ⟨a,?_⟩
  by_cases eq:q.2<b.2
  ·exact kr ⟨eq,by omega⟩
  ·exact ks ⟨by omega,by omega⟩
 ·intro hy
  have a:q.1≠b.1:=fun a=>hn (kt a hy)
  apply c
  refine kr ⟨hy,?_⟩
  by_cases eq:q.1<b.1
  ·exact kr ⟨eq,by omega⟩
  ·exact ks ⟨by omega,by omega⟩
def z0h (n:ℕ)(k:ℤ)(w q b:Point)
  (L:12≤k)(hn:2*k+1≤n∧(n:ℤ)≤2*k+2)(z:w.1≤k∧w.2≤k)
  (h:Start n w q b)(A:Far 3 w b)(B:KAdj b q):
  ∃ r,WMove n w q b w r∧
   (r.1=(n:ℤ)-1∨r.2=(n:ℤ)-1∨
    (r.1=0∧k+7≤ r.2)∨(r.2=0∧k+7≤ r.1))∧
   Far ((n:ℤ)-1-k-7) r b∧
   (∃ t,BMove n w r b t)∧
   ∀ t,BMove n w r b t→t≠r∧Start n w r t∧
    Far ((n:ℤ)-1-k-8) r t:=by
 have m:=Ud h B
 have N:=SY B
 obtain ⟨g,a,i,p,_,_,_,_⟩:=h
 have E:=z.1
 have F:=z.2
 let M:ℤ:=(n:ℤ)-1
 have hm:0≤M∧M<n:=by dsimp [M];omega
 have C:(2:ℤ)≤M-k-7:=by dsimp [M];omega
 obtain ⟨r,zQ,hrOn,zBM,zAE⟩:
   ∃ r,WMove n w q b w r∧OnBoard n r∧
    (r.1=M∨r.2=M∨(r.1=0∧k+7≤ r.2)∨(r.2=0∧k+7≤ r.1))∧
    Far (M-k-7) r b:=by
  by_cases hx:q.2≠w.2∧b.1≤k+7
  ·have c:q.1≠M:=by dsimp [M];omega
   refine ⟨(M,q.2),OZ a hm c hx.1 m.2,
    ⟨hm.1,hm.2,a.2.2.1,a.2.2.2⟩,kr rfl,?_⟩
   exact kr (by dsimp;omega)
  ·by_cases D:q.1≠w.1∧b.2≤k+7
   ·have c:q.2≠M:=by dsimp [M];omega
    refine ⟨(q.1,M),Tf a hm c D.1 m.1,
     ⟨a.1,a.2.1,hm.1,hm.2⟩,ks (kr rfl),?_⟩
    exact ks (ks (kr (by dsimp;omega)))
   ·have s:q.1≠w.1:=by
     intro e
     have l:b.1≤k+7:=by omega
     have d:q.2≠w.2:=fun ez=>p (kt e ez).symm
     exact hx ⟨d,l⟩
    have u:q.2≠w.2:=by
     intro e
     have l:b.2≤k+7:=by omega
     exact D ⟨s,l⟩
    have G:k+8≤b.1:=by omega
    have H:k+8≤b.2:=by omega
    have hf:k+7≤q.2:=by omega
    have v:q.1≠0:=by omega
    refine ⟨(0,q.2),OZ a ⟨by omega,by omega⟩ v u m.2,
     ⟨by omega,by omega,a.2.2.1,a.2.2.2⟩,
     ks (ks (kr ⟨rfl,hf⟩)),?_⟩
    refine ks (kr ?_)
    dsimp [M]
    omega
 have hf:Far 2 r b:=by unfold Far at*;omega
 obtain ⟨t,J,_⟩:=MG n w r b (by omega) i A hf
 refine ⟨r,zQ,zBM,zAE,⟨t,J⟩,?_⟩
 intro x hx
 have f:x≠r:=by
  intro e
  subst x
  exact J8 (by decide:(2:ℤ)≤2) (P7 hf) hx.2.1
 have y:w≠r:=by
  rcases zQ with ⟨_,_,adj,_,_,_⟩ | ⟨_,_,ne,_,_⟩
  ·exact j2 (adj.1 rfl)
  ·exact Ne.symm ne
 have K:=Et A hx.2.1
 have j:=Et zAE hx.2.1
 rw [show M-k-7-1=(n:ℤ)-1-k-8 by dsimp [M];omega] at j
 exact ⟨f,⟨g,hrOn,hx.1,y,Ne.symm f,Ne.symm hx.2.2.1,
  J8 (by decide) K,hx.2.2.2.2.resolve_left f⟩,j⟩
end OMA.BH
namespace OMA.Bq
open OMA.S_oeis_a225552
def z06.start {n:ℕ}(f:z06 n)(w q b:Point):
 Start n (f.move w) (f.move q) (f.move b)↔Start n w q b:=by
 unfold Start
 simp only [f.board,f.ne,f.king,f.check]
def yP (m:ℤ)(p:Point):Point:=(p.1,m-p.2)
def start_flipY (n:ℕ)(w q b:Point):
  Start n (yP ((n:ℤ)-1) w) (yP ((n:ℤ)-1) q)
   (yP ((n:ℤ)-1) b)↔Start n w q b:=by
 exact ((Nz n).start _ _ _).trans
  (((OJ n).start _ _ _).trans ((Nz n).start _ _ _))
def z0m (n k:ℕ)(w q b:Point):
 Win n k (yP ((n:ℤ)-1) w) (yP ((n:ℤ)-1) q)
  (yP ((n:ℤ)-1) b)↔Win n k w q b:=
 qg n k w q b
def z0o (n T:ℕ)(w q b:Point)
  (start:Start n w q b)(f:∃ k,Win n k w q b)
  (d:∀ a r z:Point,Start n a r z→
   a.1≤a.2→a.2≤((n:ℤ)-1)/2→
   (∃ k,Win n k a r z)→Win n T a r z):
  Win n T w q b:=by
 let m:=(n:ℤ)-1
 have c (a r z:Point) (hz:Start n a r z)
   (ax:a.1≤ m/2) (ay:a.2≤ m/2) (hk:∃ k,Win n k a r z):
   Win n T a r z:=by
  by_cases h:a.1≤a.2
  ·exact d a r z hz h ay hk
  ·apply ((Nz n).win T a r z).mp
   apply d _ _ _ (((Nz n).start a r z).mpr hz)
   ·change a.2≤a.1
    omega
   ·exact ax
   ·obtain ⟨k,hk⟩:=hk
    exact ⟨k,((Nz n).win k a r z).mpr hk⟩
 have e (a r z:Point) (hz:Start n a r z)
   (ax:a.1≤ m/2) (hk:∃ k,Win n k a r z):
   Win n T a r z:=by
  by_cases h:a.2≤ m/2
  ·exact c a r z hz ax h hk
  ·apply (z0m n T a r z).mp
   apply c _ _ _ ((start_flipY n a r z).mpr hz) ax
   ·change m-a.2≤ m/2
    omega
   ·obtain ⟨k,hk⟩:=hk
    exact ⟨k,(z0m n k a r z).mpr hk⟩
 by_cases h:w.1≤ m/2
 ·exact e w q b start h f
 ·apply ((OJ n).win T w q b).mp
  apply e _ _ _ (((OJ n).start w q b).mpr start)
  ·change m-w.1≤ m/2
   omega
  ·obtain ⟨k,hk⟩:=f
   exact ⟨k,((OJ n).win k w q b).mpr hk⟩
end OMA.Bq
namespace Bn.AY
open Bn.Aw OMA.Bq OMA.S_oeis_a225552
private def spin (n:Nat)(f:Frame)(p:Point):Point:=
 let a:=if f.fx then xZ ((n:Int)-1) p else p
 let d:=if f.fy then yP ((n:Int)-1) a else a
 if f.sw then swap d else d
private def lR (n:Nat)(f:Frame)(P:Point→Point→Point→Prop)
 (a:∀ w q b,P (swap w) (swap q) (swap b)↔P w q b)
 (c:∀ w q b,P (xZ ((n:Int)-1) w) (xZ ((n:Int)-1) q)
  (xZ ((n:Int)-1) b)↔P w q b)
 (d:∀ w q b,P (yP ((n:Int)-1) w) (yP ((n:Int)-1) q)
  (yP ((n:Int)-1) b)↔P w q b)
 (w q b:Point):P (spin n f w) (spin n f q) (spin n f b)↔P w q b:=by
 obtain ⟨fx,fy,sw⟩:=f
 cases fx <;> cases fy <;> cases sw <;> simp [spin,a,c,d]
private def Zr (n:Nat)(f:Frame)(p:Square)(h:OnBoard n (A8 p)):
 A8 (AO n f p)=spin n f (A8 p):=by
 simp only [OnBoard,A8] at h
 obtain ⟨fx,fy,sw⟩:=f
 cases fx <;> cases fy <;> cases sw <;>
 simp [spin,AO,z0g,A8,swap,xZ,yP] <;> omega
def Rr {n:Nat}(f:Frame){w q b:Square}
 (a:OnBoard n (A8 w))(c:OnBoard n (A8 q))(d:OnBoard n (A8 b)):
 let u:=fun p=>A8 (AO n f p)
 (Start n (u w) (u q) (u b)↔Start n (A8 w) (A8 q) (A8 b))∧
 ∀ t,Win n t (u w) (u q) (u b)↔Win n t (A8 w) (A8 q) (A8 b):=by
 simp only [Zr n f w a,Zr n f q c,Zr n f b d]
 exact ⟨lR n f (Start n) (Nz n).start (OJ n).start (start_flipY n) _ _ _,
 fun t=>lR n f (Win n t) ((Nz n).win t) ((OJ n).win t)
  (z0m n t) _ _ _⟩
def FI (n:Nat)(b:Square):Prop:=b.y≤b.x∧b.x≤(n-1)/2
def I7 (n:Nat)(b:Square):FI n (AO n (zp0 n b) b):=by
 have hm (a:Nat):(if decide (a>(n-1)/2) then n-1-a else a)≤(n-1)/2:=by
  simp only [decide_eq_true_eq];split <;> omega
 let f:=zp0 n b
 let q:=z0g n f.fx f.fy b
 have c:q.x≤(n-1)/2:=hm b.x
 have d:q.y≤(n-1)/2:=hm b.y
 change FI n (if decide (q.x<q.y) then ⟨q.y,q.x⟩ else q)
 simp only [decide_eq_true_eq]
 split <;> simp only [FI] <;> omega
def M5 (n:Nat)(f:Frame)(b:Square)(c:OnBoard n (A8 b)):
  B3 n (AO n f b)=B3 n b:=by
 have a (v:Bool) (i:Nat) (hi:i<n):
   min (if v then n-1-i else i) (n-1-(if v then n-1-i else i))=min i (n-1-i):=by
  split <;> omega
 simp only [OnBoard,A8] at c
 have d:=a f.fx b.x (by omega)
 have e:=a f.fy b.y (by omega)
 by_cases h:f.sw=true <;> simp [B3,AO,z0g,h,d,e,Nat.min_comm,Nat.max_comm]
def Fe {n:Nat}{b:Square}(hn:1≤n)(h:FI n b):
 B3 n b=8*b.y/3+b.x:=by
 unfold FI at h
 unfold B3
 dsimp only
 rw [Nat.min_eq_left (show b.x≤n-1-b.x by omega),Nat.min_eq_left (show b.y≤n-1-b.y by omega),
 Nat.min_eq_right h.1,Nat.max_eq_left h.1]
def Yc {n:Nat}{b:Square}(hn:1≤n)(h:FI n b)(p:Nat):
 let e:=(b.y:Int)
 let d:=(b.x:Int)-e
 (8*e+3*(e+d))/3+((p:Int)-48)=(B3 n b:Int)+p-48:=by
 rw [Fe hn h]
 dsimp only
 omega
def z0e (n c:Nat)(a:KJ)(w q b:Square):Nat:=
 AH (a w b) (ix (2*c+3) (AG n c b q))
def WX (n c:Nat)(a:KJ)(w q b:Square):
 let f:=zp0 n b
 z0c n c a w q b=z0e n c a
  (AO n f w) (AO n f q) (AO n f b):=rfl
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.Bq OMA.S_oeis_a225552
def NV (n c:Nat)(b:Square){g:KJ}{a:vT→Nat}
  (h:JE n c b (B8 n c b) g a):
  let vN:=B8 n c b
  let post:=Fn n c b (DB n c b vN) a
  Ao ((2*c+3)*(2*c+3)*vN.length) post∧aZ n c b post:=by
 obtain ⟨i,j⟩:=Lh n c b (B8 n c b) h
 refine ⟨i,?_⟩
 intro l d _ s e f hp
 exact KY d e f
  (j _ (BK d (BK e f)) 117 (by decide) (Nat.le_of_lt_succ hp)).1
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552
end Bn.AY
namespace Bn.Aw
open Bn.DE Bn.AY
def YO (R lo:Nat):Nat:=G9 R lo R ||| G9 R (R-1) R
private def j9 {R:Nat}(a:0<R)(lo:Nat):
  JY true R (G9 R lo R) (fun x=>lo≤x):=by
 by_cases h:lo≤R
 ·obtain ⟨b,c⟩:=IQ true a h (jn R)
  exact ⟨b,fun x y hx hy=>(c x y hx hy).trans (and_iff_left hx)⟩
 ·have d:G9 R lo R=0:=by simp [G9,show R-lo=0 by omega,A9]
  rw [d]
  refine ⟨M6 _,?_⟩
  intro i j hi _
  simp [AH,show ¬ lo≤ i by omega]
def q8 {R:Nat}(a:0<R)(lo:Nat):
 JY true R (YO R lo) (fun x=>lo≤x∨x=R-1):=by
 obtain ⟨b,c⟩:=Om (j9 a lo) (j9 a (R-1))
 refine ⟨b,?_⟩
 intro x y d e
 exact (c x y d e).trans (by omega)
def Lr (m mask a:Nat):Nat:=
 mask*min DG a ||| ((A9 8 m ^^^ mask)*DG)
private def S5 {m mask:Nat}(b:Aa m mask)(a:Nat):
  Ao m (Lr m mask a)∧
  ∀ i t,i< m→t≤118→AH (Lr m mask a) i≤t→
   AH mask i=1∧a≤t:=by
 obtain ⟨f,g⟩:=Bp m
 obtain ⟨j,k⟩:=BW b (show min DG a<128 by unfold DG;omega)
 obtain ⟨hr,l⟩:=BW (Jg f b) (show DG<128 by decide)
 refine ⟨lD j hr,?_⟩
 intro i t hi n c
 rw [Lr,GC,k i hi,l i hi,IE,g i hi] at c
 by_cases h:AH mask i=1
 ·have d:=jp Nat.left_le_or c
  rw [h,ka,DG] at d
  omega
 ·have e:=jp Nat.right_le_or c
  simp [show AH mask i=0 by have:=b.2 i hi;omega,DG] at e
  omega
def O4 (c:Nat)(w b s:Square)(p:Nat):Prop:=
 let g:=w.x-b.x
 let h:=w.y-2
 let far:=fun d=>c+1+d+2≤ s.x∨s.x=2*c+2
 b.y=0∧b.x≤ w.x∧2≤ w.y∧
 (((s.y=c+2∧far (max g h))∧48+max 1 (max (g+g%2) (2*h))≤p)∨
  ((0<g∧(s.y=c+2∨far (max g (h+1))))∧49+max 1 (max (g+(g+1)%2) (1+2*h))≤p))
def OH (c:Nat)(w b:Square):
  let R:=2*c+3
  Ao (R*R) (F3 c w b)∧
  ∀ (s:Square) p,s.x<R→s.y<R→p≤118→
   AH (F3 c w b) (ix R s)≤p→O4 c w b s p:=by
 let R:=2*c+3
 let Q:=c+1
 let g:=w.x-b.x
 let h:=w.y-2
 let y:=KV R (Q+1) (Q+2)
 let far:=fun d=>YO R (Q+d+2)
 let m0:=y &&& far (max g h)
 let m1:=if g=0 then 0 else y ||| far (max g (h+1))
 let t:=48+max 1 (max (g+g%2) (2*h))
 let z:=49+max 1 (max (g+(g+1)%2) (1+2*h))
 have hr:0<R:=by omega
 have l:JY false R y (fun i=>Q+1≤ i∧i<Q+2):=
  IQ false hr (by omega:Q+1≤Q+2) (by omega:Q+2≤R)
 have hf (d:Nat):JY true R (far d) (fun x=>Q+d+2≤x∨x=R-1):=
  q8 hr _
 have u:Aa (R*R) m0:=Ea l.1 _
 have v:Aa (R*R) m1:=by
  unfold m1
  split
  ·exact M6 _
  ·exact Db l.1 (hf _).1
 obtain ⟨A,B⟩:=S5 u t
 obtain ⟨C,D⟩:=S5 v z
 have E:2*(c+1)+1=R:=by omega
 unfold F3
 simp only [E,jqa]
 split
 ·obtain ⟨n,q⟩:=BW (DH R) (show DG<128 by decide)
  refine ⟨n,?_⟩
  intro s p a e hp m
  have hi:ix R s<R*R:=BK a e
  have r:AH (z01 R) (ix R s)=1:=(Bp (R*R)).2 _ hi
  have hh:AH (z01 R*DG) (ix R s)=123:=
   (q (ix R s) hi).trans (by rw [r] <;> rfl)
  change AH (z01 R*DG) (ix R s)≤p at m
  rw [hh] at m
  omega
 ·rename_i valid
  simp only [Bool.not_eq_true',jqb,beq_iff_eq,decide_eq_true_eq,
   Bool.not_eq_false] at valid
  obtain ⟨n,q⟩:=Gh A C
  refine ⟨n,?_⟩
  intro s p a e hp m
  let i:=ix R s
  have hi:i<R*R:=BK a e
  have hh:=jp (Nat.le_of_eq (q i hi).symm) m
  have f:y.testBit (8*i)=true↔s.y=Q+1:=by
   rw [Bc l.1 hi]
   exact (l.2 s.y s.x e a).trans (by omega)
  have j (d:Nat):(far d).testBit (8*i)=true↔Q+d+2≤ s.x∨s.x=R-1:=by
   rw [Bc (hf d).1 hi]
   exact (hf d).2 s.x s.y a e
  refine ⟨valid.1,valid.2.1,valid.2.2,?_⟩
  by_cases k:AH (Lr (R*R) m0 t) i≤p
  ·obtain ⟨on,lo⟩:=B _ _ hi hp k
   rw [←Bc u hi,show m0=y &&& far (max g h) from rfl,
    kh,jqb,f,j] at on
   exact .inl ⟨on,lo⟩
  ·obtain ⟨on,lo⟩:=D i p hi hp (by omega)
   have F:0<g:=by
    by_cases G:g=0
    ·simp [m1,G,AH] at on
    ·omega
   rw [←Bc v hi,show m1=y ||| far (max g (h+1)) from if_neg (by omega),
    kl,j1,f,j] at on
   exact .inr ⟨⟨F,on⟩,lo⟩
end Bn.Aw
namespace Bn.AY
open Bn.DE Bn.Aw
def jr {m:Nat}{f:Square→Nat}{vN:List Square}
  (h:∀ w ∈ vN,Ao m (f w)):
  Ao (m*vN.length) (BU (8*m) f vN)∧
  ∀ k i,(hk:k<vN.length)→i< m→
   AH (BU (8*m) f vN) (m*k+i)=AH (f vN[k]) i:=by
 have hf:∀ x ∈ vN.map f,x<2^(8*m):=by
  intro x a
  obtain ⟨w,b,rfl⟩:=List.mem_map.mp a
  exact (h w b).1
 obtain ⟨c,d⟩:=JN hf
 have eq (k i:Nat) (hk:k<vN.length) (hi:i< m):
   AH (BU (8*m) f vN) (m*k+i)=AH (f vN[k]) i:=by
  rw [BU,d k i (by simpa using hk) hi,List.getElem_map]
 refine ⟨⟨by simpa [BU] using c,?_⟩,eq⟩
 intro j e
 obtain ⟨k,i,hk,hi,rfl⟩:=F6 e
 rw [eq k i hk hi]
 exact (h _ (jb hk)).2 i hi
def UC (m a f d:Nat):Bool:=
 let lo:=A9 8 m
 let c:=Bj m
 let g:=f ||| (DZ c 0 f*DG)
 let zp8:=Er c (DY m) g d
 let b:=DZ c (lo*118) a &&& DZ c a lo
 let e:=DZ c a zp8
 b &&& e==b
def Zy {m a c b j:Nat}(g:Ao m a)
  (n:EI m c)(p:Ao m b)
  (h:UC m a c b=true)
  (d:j< m)(q:1≤AH a j)(r:AH a j≤118):
  (0<AH c j∧AH c j≤AH a j)∨AH b j≤AH a j:=by
 obtain ⟨hr,s⟩:=Nu n
 obtain ⟨t,u⟩:=Gh hr.1 p
 obtain ⟨k,l⟩:=Bp m
 have w:Ao m (A9 8 m):=⟨k.1,fun i hi=>by rw [l i hi];decide⟩
 obtain ⟨x,y⟩:=BW k (show 118<128 by decide)
 have le:=(Dt x g).2 j d
 have z:=(Dt g w).2 j d
 have A:=(Dt g t).2 j d
 unfold UC at h
 have e:=congrArg (fun v=>AH v j) (beq_iff_eq.mp h)
 simp only [EK,le,z,A,l j d,y j d,ka,q,r,if_true] at e
 rw [u j d,s j d] at e
 by_cases f:min (if AH c j=0 then 123 else AH c j) (AH b j)≤AH a j
 ·split at f <;> omega
 ·rw [if_neg f] at e
  exact j2 ((by decide:¬ ((1 &&& 1 &&& 0:Nat)=1 &&& 1)) e)
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552
def lY (n c:Nat)(a:List (Square×Square×Nat))(w q b:Square)(p:Nat):Prop:=
 ∃ (origins:List Square) (assigned k:Nat),∃ hk:k<origins.length,
 origins[k]=w∧w ∈ B8 n c b∧
 Ao ((2*c+3)*(2*c+3)*origins.length) assigned∧
 AH assigned (Dw n c k b q)=p∧
 z0i n c a b origins assigned=true
end Bn.AY
namespace OMA.zO
open OMA.S_oeis_a225552
structure Position where
 whiteKing:ℤ×ℤ
 rook:ℤ×ℤ
 blackKing:ℤ×ℤ
def wins (n:ℕ)(p:Position)(a:ℕ):Prop:=
 Win n a p.whiteKing p.rook p.blackKing
def qo {n:ℕ}{p:Position}{u v:ℕ}
 (c:u≤v):wins n p u→wins n p v:=by
 rcases p with ⟨w,q,b⟩
 change Win n u w q b→Win n v w q b
 induction u generalizing v w q b with
 | zero=>exact j2
 | succ u ih=>
 cases v with
 | zero=>omega
 | succ v=>
  intro ⟨w',q',hm,hns,hrep⟩
  refine ⟨w',q',hm,hns,fun b' hb=> ?_⟩
  obtain ⟨a,d⟩:=hrep b' hb
  exact ⟨a,ih (by omega) w' q' b' d⟩
end OMA.zO
namespace OMA.zAO
open OMA.S_oeis_a225552 OMA.Bq
private def vF (x y z:ℤ)(h:y<z)(a:ℤ×ℤ→Prop)
 (b:∀ j,y<j→j<z→ ¬ a (x,j)):Reach a (x,y) (x,z):=
 (Dh _ _ _).mpr (ks ⟨rfl,kr ⟨h,b⟩⟩)
private def j4 (x y z:ℤ)(h:z<y)(a:ℤ×ℤ→Prop)
 (b:∀ j,z<j→j<y→ ¬ a (x,j)):Reach a (x,y) (x,z):=
 (Dh _ _ _).mpr (ks ⟨rfl,ks ⟨h,b⟩⟩)
private def UA (x z y:ℤ)(h:x≠z)(a:ℤ×ℤ→Prop)
 (b:∀ j,¬ a (j,y)):Reach a (x,y) (z,y):=by
 apply (Dh _ _ _).mpr
 refine kr ⟨rfl,?_⟩
 by_cases c:x<z
 ·exact kr ⟨c,fun j _ _=>b j⟩
 ·exact ks ⟨by omega,fun j _ _=>b j⟩
private def jo {n:ℕ}{w H r b:ℤ}{s:ℤ×ℤ}
  (z:2≤H)(hr:b+2≤ r)
  (h:BMove n (w,H) (r,1) (b,0) s):
  s.2=0∧(s.1=b-1∨s.1=b+1)∧0≤ s.1:=by
 obtain ⟨⟨f,_,A,_⟩,⟨hn,a,c⟩,_,_,g⟩:=h
 change |b-s.1|≤1 at a
 change |0-s.2|≤1 at c
 obtain ⟨i,k⟩:=abs_le.mp a
 obtain ⟨l,m⟩:=abs_le.mp c
 have p:s.1-b≤1:=by omega
 have q:b-s.1≤1:=by omega
 have B:s.2≤1:=by omega
 have d:s.1≠r:=by omega
 have e:s.2=0:=by
  by_contra he
  have t:s.2=1:=by omega
  obtain ⟨x,y⟩:=s
  change y=1 at t
  subst y
  rcases g with hcap | hsafe
  ·exact d (congrArg ku hcap)
  ·apply hsafe
   apply UA r x 1 (Ne.symm d)
   intro j u
   have C:(1:ℤ)=H:=congrArg kv u
   omega
 have v:s.1≠b:=by
  intro he
  apply hn
  exact kt he.symm e.symm
 exact ⟨e,by omega,f⟩
private def XJ {n:ℕ}{w H r b:ℤ}
  (i:2≤H)(j:0≤b)(hr:b+2≤ r)(d:r<n)
  (hn:1≤n):∃ s,BMove n (w,H) (r,1) (b,0) s:=by
 let x:=if b=0 then b+1 else b-1
 have a:x=b+1∨x=b-1:=by dsimp [x];split <;> simp
 have f:0≤x:=by dsimp [x];split <;> omega
 have c:x<n:=by rcases a with h | h <;> omega
 have g:x≠r:=by rcases a with h | h <;> omega
 refine ⟨(x,0),⟨f,c,by omega,by omega⟩,?_,?_,?_,ks ?_⟩
 ·refine ⟨?_,?_,by simp⟩
  ·intro e
   have k:b=x:=congrArg ku e
   rcases a with h | h <;> omega
  ·rcases a with h | h <;> simp [h,abs_of_nonneg,abs_of_nonpos]
 ·intro e
  have:(0:ℤ)=H:=congrArg kv e
  omega
 ·rintro ⟨_,_,he⟩
  change |0-H|≤1 at he
  rw [abs_of_nonpos (by omega)] at he
  omega
 ·rw [DA]
  simp [Ne.symm g]
private def OO {n:ℕ}{w H c a r b:ℤ}
  (d:0≤ c∧c<n)(e:2≤a∧a<n)
  (f:KAdj (w,H) (c,a)):WMove n (w,H) (r,1) (b,0) (c,a) (r,1):=by
 refine kr ⟨rfl,⟨d.1,d.2,by omega,e.2⟩,f,?_,?_,?_⟩
 ·intro h;have:a=1:=congrArg kv h;omega
 ·intro h;have:a=0:=congrArg kv h;omega
 ·rintro ⟨_,_,h⟩
  change |a-0|≤1 at h
  rw [abs_of_nonneg (by omega)] at h
  omega
private def j5 {n:ℕ}{w H r a b:ℤ}
  (hr:a≠r)(c:0≤ a∧a<n)(e:2≤H)(hn:1<n):
  WMove n (w,H) (r,1) (b,0) (w,H) (a,1):=by
 refine ks ⟨rfl,⟨c.1,c.2,by omega,by omega⟩,?_,?_,?_⟩
 ·intro h;have:(1:ℤ)=H:=congrArg kv h;omega
 ·intro h;have:(1:ℤ)=0:=congrArg kv h;omega
 ·apply UA r a 1 (Ne.symm hr)
  intro j d
  rcases d with h | h
  ·have:(1:ℤ)=H:=congrArg kv h;omega
  ·have:(1:ℤ)=0:=congrArg kv h;omega
private def jD {n k:ℕ}{w r:ℤ}
  (z:0≤ w)(hr:w+2≤ r)(c:r<n):
  Win n (k+1) (w,2) (r,1) (w,0):=by
 refine ⟨(w,2),(r,0),ks ⟨rfl,⟨by omega,c,by omega,by omega⟩,?_,?_,?_⟩,
  kr ?_,?_⟩
 ·intro e
  have:(0:ℤ)=2:=congrArg kv e
  omega
 ·intro e
  have:r=w:=congrArg ku e
  omega
 ·exact j4 r 1 0 (by omega) _ (by intro j h1 h2;omega)
 ·apply UA r w 0 (by omega)
  intro j e
  have:(0:ℤ)=2:=congrArg kv e
  omega
 ·intro s i
  exfalso
  obtain ⟨⟨_,_,A,_⟩,⟨ne,f,g⟩,_,l,m⟩:=i
  change |w-s.1|≤1 at f
  change |0-s.2|≤1 at g
  obtain ⟨p,q⟩:=abs_le.mp f
  obtain ⟨t,u⟩:=abs_le.mp g
  have b:w-s.1≤1:=by omega
  have a:s.1-w≤1:=by omega
  have d:s.2=0∨s.2=1:=by omega
  obtain ⟨x,y⟩:=s
  rcases d with h | h
  ·change y=0 at h
   subst y
   rcases m with e | e
   ·have B:x=r:=congrArg ku e
    change x-w≤1 at a
    omega
   ·apply e
    apply UA r x 0
    ·change x-w≤1 at a
     omega
    ·intro j v
     have:(0:ℤ)=2:=congrArg kv v
     omega
  ·change y=1 at h
   subst y
   apply l
   refine ⟨by simp,?_,by simp⟩
   change |x-w|≤1
   change w-x≤1 at b
   change x-w≤1 at a
   exact abs_le.mpr ⟨by omega,by omega⟩
private def Yy {x y:ℤ}(a:x-1≤y)(b:y≤x+1): |x-y|≤1:=
 abs_le.mpr ⟨by omega,by omega⟩
private def UF {n k:ℕ}{w H b h g a:ℤ}{q:ℤ×ℤ}
  (hm:WMove n (w,H) q (b,0) (h,g) (a,1))
  (i:0≤b)(c:2≤g)(d:b+2≤ a)(f:a<n)
  (next:∀ u:ℤ,0≤ u→(u=b-1∨u=b+1)→Win n k (h,g) (a,1) (u,0)):
  Win n (k+1) (w,H) q (b,0):=by
 refine ⟨(h,g),(a,1),hm,ks (XJ c i d f (by omega)),?_⟩
 intro s j
 obtain ⟨l,dx,m⟩:=jo c d j
 refine ⟨?_,?_⟩
 ·intro e
  have:s.2=1:=congrArg kv e
  omega
 ·have p:s=(s.1,0):=kt rfl l
  exact p ▸ next s.1 m dx
private def z0k (w b:ℤ):ℤ:=
 if w=b then w+1 else if w=b+1 then w else w-1
private def z0u {w b h M K u:ℤ}(_hb:0≤b)(d:b≤w)
 (e:0≤h)(f:w≤M)(g:b+h≤M)(hp:w+(w-b)%2≤K+1)(i:b+2*h≤K+1)
 (j:¬(h=0∧w=b))(c:u=b-1∨u=b+1):
 let v:=z0k w b
 let a:=max 0 (h-1)
 u≤v∧u+a≤M∧v+(v-u)%2≤K∧u+2*a≤K:=by
 dsimp [z0k]
 split <;> (try split) <;> rcases c with c|c <;> omega
private def OV (n k:ℕ)(M:ℤ):
  ∀ w b h r:ℤ,0≤b→b≤ w→0≤h→w≤M→b+h≤M→
   M+2≤ r→ r<n→M+3<n→h+2<n→
   0<k→w+(w-b)%2≤k→b+2*h≤k→
   Win n k (w,h+2) (r,1) (b,0):=by
 induction k with
 | zero=>intros;omega
 | succ k ih=>
  intro w b h r hb hw hh hM hMb hr hrn hMn hn _ hp hq
  by_cases done:h=0∧w=b
  ·obtain ⟨rfl,rfl⟩:=done
   exact jD hb (by omega) hrn
  let v:=z0k w b
  let a:=max 0 (h-1)
  have vw:0≤v∧v≤M∧w-1≤v∧v≤w+1:=by
   dsimp [v,z0k];split <;> (try split) <;> omega
  have ay:0≤a∧a+2<n∧h-1≤a∧a≤h:=by dsimp [a];omega
  have kk:0<k:=by omega
  have go {t:ℤ}(ht:M+2≤t)(htn:t<n)
    (mv:WMove n (w,h+2) (r,1) (b,0) (v,a+2) (t,1)):
    Win n (k+1) (w,h+2) (r,1) (b,0):=by
   apply UF mv hb (by omega) (by omega) htn
   intro u hu du
   obtain ⟨f,g,p,q⟩:=z0u (K:=(k:Int)) hb hw hh hM hMb hp hq done du
   exact ih v u a t hu f ay.1 vw.2.1 g ht htn hMn ay.2.1 kk p q
  by_cases wait:h=0∧w=b+1
  ·let t:=if r=M+2 then M+3 else M+2
   have rt:M+2≤t∧t<n∧t≠r:=by dsimp [t];split <;> omega
   apply go rt.1 rt.2.1
   have ev:v=w:=by
    have e:w≠b:=by have:=wait.2;omega
    simp only [v,z0k,if_neg e,if_pos wait.2]
   have ea:a=0:=by simp [a,wait.1]
   rw [ev,ea,wait.1]
   exact j5 rt.2.2 ⟨by omega,rt.2.1⟩ (by decide) (by omega)
  ·apply go hr hrn
   refine OO ⟨vw.1,lt_of_le_of_lt vw.2.1 (by omega)⟩ ⟨by omega,ay.2.1⟩
    ⟨?_,Yy vw.2.2.1 vw.2.2.2,Yy (by omega) (by omega)⟩
   intro e
   have x:w=v:=congrArg ku e
   have y:h+2=a+2:=congrArg kv e
   have h0:h=0:=by dsimp [a] at y;omega
   apply wait ⟨h0,?_⟩
   by_contra h1
   have h2:w≠b:=fun eq=>done ⟨h0,eq⟩
   simp only [v,z0k,if_neg h2,if_neg h1] at x
   omega
def jg (n:ℕ)(b g h r:ℤ)
  (f:0≤b)(j:0≤g)(i:0≤h)(hn:h+2<n)
  (hr:b+max g h+2≤ r)(e:r<n)(d:b+max g h+3<n):
  Win n (b+max 1 (max (g+g%2) (2*h))).toNat (b+g,h+2) (r,1) (b,0):=by
 have a:g≤ max g h:=le_max_left _ _
 have c:h≤ max g h:=le_max_right _ _
 have v:1≤ max 1 (max (g+g%2) (2*h)):=le_max_left _ _
 have p:g+g%2≤ max 1 (max (g+g%2) (2*h)):=
  le_trans (le_max_left _ _) (le_max_right _ _)
 have q:2*h≤ max 1 (max (g+g%2) (2*h)):=
  le_trans (le_max_right _ _) (le_max_right _ _)
 apply OV n _ (b+max g h) (b+g) b h r f (by omega) i
  (by omega) (by omega) hr e d hn
 ·omega
 ·omega
 ·omega
private def qQ {n:ℕ}{w H b a d:ℤ}
  (f:2≤H)(hn:1<n)(hr:0≤ a∧a<n)(g:w< a)(i:b< a)
  (k:d≠1):WMove n (w,H) (a,d) (b,0) (w,H) (a,1):=by
 refine ks ⟨rfl,⟨hr.1,hr.2,by omega,by omega⟩,?_,?_,?_⟩
 ·intro e;have:(1:ℤ)=H:=congrArg kv e;omega
 ·intro e;have:(1:ℤ)=0:=congrArg kv e;omega
 ·have c (j:ℤ):¬ ((a,j)=(w,H)∨(a,j)=(b,0)):=by
   rintro (e | e)
   ·have:a=w:=congrArg ku e;omega
   ·have:a=b:=congrArg ku e;omega
  by_cases h:d<1
  ·exact vF a d 1 h _ (fun j _ _=>c j)
  ·exact j4 a d 1 (by omega) _ (fun j _ _=>c j)
def jt (n:ℕ)(b g h:ℤ)(q:ℤ×ℤ)
  (k:0≤b)(x:0<g)(l:0≤h)(m:h+2<n)(i:OnBoard n q)
  (d:b+max g (h+1)+3<n)
  (e:q.2=1∨b+max g (h+1)+2≤q.1):
  Win n (1+b+max 1 (max (g+(g+1)%2) (1+2*h))).toNat
   (b+g,h+2) q (b,0):=by
 let w:=b+g
 let M:=b+max g (h+1)
 let t:=max 1 (max (g+(g+1)%2) (1+2*h))
 have p:w≤M:=by dsimp [M,w];exact Int.add_le_add_left (le_max_left _ _) _
 have y:b+h+1≤M:=by
  have a:h+1≤ max g (h+1):=le_max_right _ _
  dsimp [M];omega
 have z:1≤t:=le_max_left _ _
 have A:g+(g+1)%2≤t:=le_trans (le_max_left _ _) (le_max_right _ _)
 have B:1+2*h≤t:=le_trans (le_max_right _ _) (le_max_right _ _)
 obtain ⟨rx,f⟩:=q
 change f=1∨M+2≤ rx at e
 change Win n (1+b+t).toNat (w,h+2) (rx,f) (b,0)
 have c:(1+b+t).toNat=(b+t).toNat+1:=by omega
 rw [c]
 obtain ⟨r,hr,hrn,hm⟩:∃ r:ℤ,M+2≤ r∧r<n∧
   WMove n (w,h+2) (rx,f) (b,0) (w,h+2) (r,1):=by
  by_cases j:f=1
  ·subst f
   let r:=if rx=M+2 then M+3 else M+2
   have hr:M+2≤ r∧r<n:=by dsimp [r];split <;> omega
   have s:r≠rx:=by dsimp [r];split <;> omega
   exact ⟨r,hr.1,hr.2,j5 s ⟨by omega,hr.2⟩ (by omega) (by omega)⟩
  ·have hr:M+2≤ rx:=e.resolve_left j
   exact ⟨rx,hr,i.2.1,qQ (by omega) (by omega) ⟨i.1,i.2.1⟩
    (by omega) (by omega) j⟩
 apply UF hm k (by omega) (by omega) hrn
 intro u v C
 exact OV n _ M w u h r v (by omega) l p (by omega) hr hrn d m
  (by omega) (by omega) (by omega)
end OMA.zAO
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552 OMA.zAO
def UG {n a b:Nat}{w q z:Int×Int}(h:a≤b)
 (c:Win n a w q z):Win n b w q z:=
 OMA.zO.qo (p:=⟨w,q,z⟩) h c
private def z0s {n c y:Nat}(a:2≤ c)
 (h:B6 n c 0 y=c+2):y=1:=by
 simp only [B6,beq_iff_eq] at h
 split at h
 ·omega
 split at h <;> omega
private def ZH {n c x r d:Nat}(hr:x+d+3<n)
 (h:c+1+d+2≤B6 n c x r∨B6 n c x r=2*c+2):x+d+2≤ r:=by
 simp only [B6,beq_iff_eq] at h
 split at h
 ·omega
 split at h <;> omega
private theorem btAxes {n c x i j:Nat}(r:c≤9)(s:x≤ i)(m:2≤ j)
 (u:i-x< c)(v:j-0< c)(hn:25≤ n):
 let g:=i-x
 let h:=j-2
 g≤8∧h≤6∧(x:Int)+g=i∧(h:Int)+2=j∧(h:Int)+2< n:=by
 dsimp only
 omega
private theorem btRoom {n x g h:Nat} (hn:25≤ n)(l:x≤(n-1)/2)(a:g≤8)(b:h≤8):
 x+max g h+3< n∧(x:Int)+max (g:Int) (h:Int)+3< n:=by omega
private theorem btFar {x g h u:Nat} (a:x+max g h+2≤ u):
 (x:Int)+max (g:Int) (h:Int)+2≤ u:=by omega
private theorem btPay0 {g h p:Nat} (x:Nat)(a:48+max 1 (max (g+g%2) (2*h))≤ p):
 ((x:Int)+max 1 (max ((g:Int)+(g:Int)%2) (2*(h:Int)))).toNat≤ x+p-48:=by omega
private theorem btPay1 {g h p:Nat} (x:Nat)(a:49+max 1 (max (g+(g+1)%2) (1+2*h))≤ p):
 (1+(x:Int)+max 1 (max ((g:Int)+((g:Int)+1)%2) (1+2*(h:Int)))).toNat≤ x+p-48:=by omega
def bT {n c p:Nat}{w q b:Square}(hn:25≤ n)(e:2≤ c)(r:c≤9)
  (hf:FI n b)(k:BT c b w=true)(f:OnBoard n (A8 q))
  (a:O4 c w b (AG n c b q) p):
  Win n (B3 n b+p-48) (A8 w) (A8 q) (A8 b):=by
 obtain ⟨d,s,t,a⟩:=a
 rw [Fe (jp (by decide) hn) hf,d,Nat.mul_zero,Nat.zero_div,Nat.zero_add]
 have l:=hf.2
 simp only [BT,decide_eq_true_eq,max_lt_iff,d] at k
 simp only [AG,d] at a
 let g:=w.x-b.x
 let h:=w.y-2
 obtain ⟨u,v,X,Y,N⟩:=btAxes r s t k.1.2 k.2.2 hn
 have i:((b.x:Int)+g,(h:Int)+2)=A8 w:=kt X Y
 have j:((b.x:Int),0)=A8 b:=kt rfl (by simp [A8,d])
 have m:(q.x:Int)<n:=f.2.1
 rcases a with ⟨⟨ey,ex⟩,hp⟩ | ⟨⟨pos,hp⟩,zp8⟩
 ·obtain ⟨c0,room⟩:=btRoom (g:=g) (h:=h) hn l u (jp v (by decide))
  have far:=btFar (ZH c0 ex)
  have eq:((q.x:Int),1)=A8 q:=kt rfl (by simp [A8,z0s e ey])
  have res:=jg n b.x g h q.x (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
   (Int.ofNat_nonneg _) N far m room
  rw [i,j,eq] at res
  exact UG (btPay0 _ hp) res
 ·obtain ⟨c1,room⟩:=btRoom (g:=g) (h:=h+1) hn l u (jp (Nat.succ_le_succ v) (by decide))
  rw [Nat.cast_add,Nat.cast_one] at room
  have yQ:(A8 q).2=1∨(b.x:Int)+max (g:Int) ((h:Int)+1)+2≤(A8 q).1:=by
   rcases hp with ey | ex
   ·exact .inl (by simp [A8,z0s e ey])
   ·have far:=btFar (ZH c1 ex)
    exact ks (by simpa only [A8,Nat.cast_add,Nat.cast_one] using far)
  have res:=jt n b.x g h (A8 q) (Int.ofNat_nonneg _) (by exact_mod_cast pos)
   (Int.ofNat_nonneg _) N f room yQ
  rw [i,j] at res
  exact UG (btPay1 _ zp8) res
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552
end Bn.AY
namespace OMA.B7
def depth (e:Int):=if e<12 then e else 12+e % 3
def zp5 (b g:Int):=min b (max 14 (20-g))
def margin (b g:Int):=min g (max 7 (20-b))
def clock (n:Int):=2*n-3+(n+1) / 2-n / 6
def z03 (e b g r s:Int):=
 clock (2*(e+b+g)+r+1)- s-(8*e+3*(e+b)) / 3
structure Cut (e b g E B J:Int):Prop where
 de:0≤E∧E≤e∧E % 3=e % 3∧(E=e∨12≤E)
 db:0≤B∧B≤b∧(B=b∨14≤B)
 dg:0≤J∧J≤g∧(J=g∨7≤J)
 small:E≤14
 tail:B+J≤21
 long:B=b∧J=g∨20≤B+J
 zR:12≤E+B+J∧E+B+J≤35
def trim {e b g:Int}(a:0≤e)(c:0≤b)(d:0≤g)
 (f:12≤e+b+g):
 Cut e b g (depth e) (zp5 b g) (margin (zp5 b g) g):=by
 unfold depth zp5 margin
 split <;> constructor <;> omega
variable {e b g E B J r:Int}
def Cut.key (h:Cut e b g E B J){a c m:Int}
 (ha:a≤10)(hc:c≤12)(hm:m≤7):
 min E c=min e c∧min (E+B) c=min (e+b) c∧
 min (B+J) m=min (b+g) m∧min J m=min g m∧min B a=min b a∧
 E % 3=e % 3:=by
 obtain ⟨h₁,h₂,h₃,-,-,-,-⟩:=h
 omega
def Cut.pay (h:Cut e b g E B J)(r s S:Int)
 (dt:s-S≤(e-E)+2*((b-B)+(g-J))):
 z03 E B J r S≤ z03 e b g r s:=by
 obtain ⟨h₁,h₂,h₃,-,-,-,-⟩:=h
 unfold z03 clock
 omega
structure zBP (L δ p d t skip:Int):Prop where
 off:-1≤ δ∧δ≤2
 king:-d≤p∧p≤d
 DX0:-t≤L+δ-p∧L+δ-p≤t
 ahead:p=d→t≤L+δ-p+skip
 behind:p=-d→t≤p-(L+δ)+skip
structure Chase (e b g r d t st ch j δ η p q:Int):Prop where
 side:0≤ r∧r≤1
 contact:5≤d∧d≤6
 zE:0≤ st∧st≤2∧0≤ ch∧ch≤2
 detour:0≤j∧j≤1∧(st=0∨j=0)
 centers:δ≤ r+1∧η≤ r+1
 turns:1≤t∧t+d≤b+g+r+4
 delay:0<j→0< ch→7≤t
 second:2≤ st+ch→e+r-2≤t+st
 third:3≤ st+ch→2*e+b+g+2*r-3≤t+st
 fourth:4≤ st+ch→3*e+2*(b+g)+3*r-4≤t+st
 nearAxis:zBP (b+g) δ p d t (ch+j)
 farAxis:zBP g η q d t (ch+j)
 critical:p=d∨p=-d∨q=d∨q=-d
variable {d t st ch j δ η p q:Int}
def Chase.cut (w:Chase e b g r d t st ch j δ η p q)
  (h:Cut e b g E B J):
  Chase E B J r d (t-((b-B)+(g-J))) st ch j δ η p q:=by
 obtain ⟨⟨hE,leE,-,-⟩,⟨hB,leB,zAX⟩,⟨hJ,leJ,zAY⟩,h₁,-,h₂,-⟩:=h
 obtain ⟨hr,C,hp,y,D,H,i,k,l,hf,m,z,A⟩:=w
 refine ⟨hr,C,hp,y,D,?_,?_,?_,?_,?_,?_,?_,A⟩
 all_goals
  obtain ⟨hjn,hj1,-⟩:=y
  clear A
  have K:=m.DX0
  have s:=m.off
  have u:=m.king
  have v:b+g-7≤t:=by omega
  have n:B+J=b+g∨13≤t-((b-B)+(g-J)):=by omega
  clear h₂
 ·clear i k l hf zAX zAY;omega
 ·intro a c;specialize i a c;clear k l hf zAX zAY;omega
 ·intro a;specialize k a;clear i l hf zAX zAY;omega
 ·intro a;specialize l a;clear i k hf zAX zAY;omega
 ·intro a;specialize hf a;clear i k l zAX zAY;omega
 ·clear i k l hf zAX zAY
  obtain ⟨-,-,-,ha,hz⟩:=m
  refine ⟨s,u,?_,?_,?_⟩
  ·omega
  ·intro a;specialize ha a;omega
  ·intro a;specialize hz a;omega
 ·clear i k l hf
  obtain ⟨x,F,z,ha,hz⟩:=z
  refine ⟨x,F,?_,?_,?_⟩
  ·by_cases f:B=b
   ·omega
   ·have G:q<d:=by
     apply Int.lt_of_not_ge;intro ng
     specialize ha (by omega)
     omega
    omega
  ·intro a;specialize ha a;omega
  ·intro a;specialize hz a;omega
def Dl (r L p:Int):=min p (2*L+r-p)
def vP (e b g r p q:Int):=
 min (e+Dl r (b+g) p) (e+b+Dl r g q)
def vV (e b g r p q:Int):=
 max (e+Dl r (b+g) p) (e+b+Dl r g q)
def T8 {L l p r:Int}(hr:0≤ r)(hp:-6≤p∧p≤6)
 (a:0≤l)(b:l≤L)(h:l=L∨7≤l):
 -6≤Dl r L p∧Dl r L p≤6∧
 Dl r l p=Dl r L p:=by
 unfold Dl
 omega
def Cut.stage (h:Cut e b g E B J)(hr:0≤ r)
  (hp:-6≤p∧p≤6)(hq:-6≤q∧q≤6):
  vP E B J r p q=vP e b g r p q-(e-E)∧
  vV E B J r p q=vV e b g r p q-(e-E)- (b-B)∧
  (vV e b g r p q=vP e b g r p q+1→B=b):=by
 obtain ⟨-,⟨b₀,b₁,b₂⟩,⟨g₀,g₁,g₂⟩,-,-,_,-⟩:=h
 obtain ⟨d,f,a⟩:=T8 (l:=B+J) (L:=b+g) hr hp
  (by omega) (by omega) (by omega)
 obtain ⟨i,j,c⟩:=T8 hr hq g₀ g₁ g₂
 unfold vP vV
 rw [a,c]
 omega
end OMA.B7
namespace OMA.B7
def q6 {n:Nat}(hn:24<n):
 clock n=((2*n-3+(n+1)/2-n/6:Nat):Int):=by
 unfold clock
 omega
def Xy {n:Nat}(hn:24<n):
 12≤((n-1)/2:Nat)∧((n-1)%2:Nat)≤1∧
 (n:Int)=2*(((n-1)/2:Nat):Int)+(((n-1)%2:Nat):Int)+1:=by
 omega
end OMA.B7
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552 OMA.B7
def B4 (p:Int×Int):Square:=⟨p.1.toNat,p.2.toNat⟩
def Dj {n:Nat}{p:Int×Int}(hp:OnBoard n p):
 A8 (B4 p)=p:=kt (by simp [A8,B4,ja hp.1])
  (by simp [A8,B4,ja hp.2.2.1])
def z07 (n s:Nat)(b:Square):Int:=
 let u:=AO n (zp0 n b) b
 z03 u.y ((u.x:Int)-u.y) ((((n-1)/2:Nat):Int)-u.x) ((n-1)%2:Nat) s
def z0v {n s p:Nat}{b:Square}(hn:25≤n)
 (a:OnBoard n (A8 b))(hp:(p:Int)-48≤ z07 n s b):
 B3 n b+p-48≤2*n-3+(n+1)/2-n/6-s:=by
 let u:=AO n (zp0 n b) b
 have hf:=I7 n b
 have e:=Yc (by omega) hf p
 dsimp only at e
 unfold z07 z03 at hp
 dsimp only at hp
 rw [show 2*((u.y:Int)+((u.x:Int)-u.y)+((((n-1)/2:Nat):Int)-u.x))+
  ((n-1)%2:Nat)+1=(n:Int) by omega,q6 hn] at hp
 rw [← M5 n (zp0 n b) b a]
 omega
end Bn.AY
namespace Bn.D9
open OMA.Bq
def BZ (c n b:ℤ):ℤ×ℤ:=
 (min (c+2) b,min (c+2) (n-1-b))
def Fd {c n b n' b':ℤ}(a:BZ c n b=BZ c n' b')
  (source:ℤ):
  Da c n b source↔Da c n' b' source:=by
 have d:=congrArg ku a
 have hr:=congrArg kv a
 dsimp [BZ] at d hr
 have e:clip c (1-b)=clip c (1-b'):=by
  unfold clip
  omega
 have f:clip c (n-2-b)=clip c (n'-2-b'):=by
  unfold clip
  omega
 simp only [Da,e,f]
def Uv {c n b n' b':ℤ}(d:BZ c n b=BZ c n' b')
 (a source dest:ℤ):
 Ja c n b a source dest↔Ja c n' b' a source dest:=by
 have e:=congrArg ku d
 have hr:=congrArg kv d
 dsimp [BZ] at e hr
 have f:(c+2≤b)↔(c+2≤b'):=by omega
 have g:(b+c+1<n-1)↔(b'+c+1<n'-1):=by omega
 simp only [Ja,f,g]
def NG {c n b n' b':ℤ}(k:BZ c n b=BZ c n' b')
  (g:1≤ c)(hn:3≤n)(l:3≤n')
  (m:0≤b∧b<n)(f:0≤b'∧b'<n')
  (d source dest:ℤ)(i:-1≤ d)(j:d≤1):
  (∃ p:ℤ,(0≤p∧p<n)∧encode c n b p=source∧
    encode c n (b+d) p=dest)↔
  (∃ p:ℤ,(0≤p∧p<n')∧encode c n' b' p=source∧
    encode c n' (b'+d) p=dest):=by
 have z02:(∃ p:ℤ,(0≤p∧p<n)∧encode c n b p=source)↔
   (∃ p:ℤ,(0≤p∧p<n')∧encode c n' b' p=source):=
  (El c n b source (by omega) hn).symm.trans
   ((Fd k source).trans (El c n' b' source (by omega) l))
 constructor
 ·intro h
  have hh:=h
  obtain ⟨p,hp,e,_⟩:=hh
  have a:∃ p:ℤ,(0≤p∧p<n)∧encode c n b p=source:=
   ⟨p,hp,e⟩
  have zAM:=(Kd c n b d source dest g (by omega) m i j a).mpr h
  exact (Kd c n' b' d source dest g (by omega) f i j
   (z02.mp a)).mp ((Uv k d source dest).mp zAM)
 ·intro h
  have hh:=h
  obtain ⟨p,hp,e,_⟩:=hh
  have a:∃ p:ℤ,(0≤p∧p<n')∧encode c n' b' p=source:=
   ⟨p,hp,e⟩
  have zAM:=(Kd c n' b' d source dest g (by omega) f i j a).mpr h
  exact (Kd c n b d source dest g (by omega) m i j
   (z02.mpr a)).mp ((Uv k d source dest).mpr zAM)
def Ih {c n b n' b' e:ℤ}(f:BZ c n b=BZ c n' b')
 (a:-(c+2)<e)(d:e< c+2):
 ((0≤b+e∧b+e<n)↔(0≤b'+e∧b'+e<n'))∧
  encode c n b (b+e)=encode c n' b' (b'+e):=by
 have g:=congrArg ku f
 have hr:=congrArg kv f
 dsimp [BZ] at g hr
 have h:(b+e=0)↔(b'+e=0):=by omega
 have i:(b+e=n-1)↔(b'+e=n'-1):=by omega
 refine ⟨by omega,?_⟩
 simp only [encode,h,i,show b+e-b=e by omega,show b'+e-b'=e by omega]
def GZ {c n b n' b':ℤ}
 (hf:c+2≤n-1-b)(a:c+2≤n'-1-b')
 (d:min (c+2) b=min (c+2) b'):
 BZ c n b=BZ c n' b':=by
 unfold BZ
 rw [d,min_eq_left hf,min_eq_left a]
open OMA.S_oeis_a225552 in
def Pd (c:ℤ)(n:ℕ)(z00 shift source dest:Point):Prop:=
 ∃ p:Point,OnBoard n p∧Ac c n z00 p=source∧
 Ac c n (z00.1+shift.1,z00.2+shift.2) p=dest
private def Sz (c:ℤ)(n:ℕ)(a d u v:Point):
  Pd c n a d u v↔
   (∃ p:ℤ,(0≤p∧p<n)∧encode c n a.1 p=u.1∧
    encode c n (a.1+d.1) p=v.1)∧
   (∃ p:ℤ,(0≤p∧p<n)∧encode c n a.2 p=u.2∧
    encode c n (a.2+d.2) p=v.2):=by
 constructor
 ·rintro ⟨p,h,h₀,h₁⟩
  exact ⟨⟨p.1,⟨h.1,h.2.1⟩,congrArg ku h₀,congrArg ku h₁⟩,
   ⟨p.2,⟨h.2.2.1,h.2.2.2⟩,congrArg kv h₀,congrArg kv h₁⟩⟩
 ·rintro ⟨⟨x,hx,hxu,hxv⟩,⟨y,hy,hyu,hyv⟩⟩
  exact ⟨(x,y),⟨hx.1,hx.2,hy.1,hy.2⟩,kt hxu hyu,kt hxv hyv⟩
open OMA.S_oeis_a225552 in
def PV {c:ℤ}{n n':ℕ}{a g:Point}
  (j:BZ c n a.1=BZ c n' g.1)
  (k:BZ c n a.2=BZ c n' g.2)
  (i:1≤ c)(hn:3≤n)(l:3≤n')
  (h:OnBoard n a)(b:OnBoard n' g)
  (d u v:Point)(e:-1≤d.1∧d.1≤1)(f:-1≤d.2∧d.2≤1):
  Pd c n a d u v↔Pd c n' g d u v:=by
 rw [Sz,Sz]
 exact and_congr
  (NG j i (by omega) (by omega) ⟨h.1,h.2.1⟩ ⟨b.1,b.2.1⟩
   d.1 u.1 v.1 e.1 e.2)
  (NG k i (by omega) (by omega) ⟨h.2.2.1,h.2.2.2⟩ ⟨b.2.2.1,b.2.2.2⟩
   d.2 u.2 v.2 f.1 f.2)
end Bn.D9
namespace OMA.Bq
open OMA.S_oeis_a225552 Bn.D9
def AS (a d:Point):Point:=(a.1+d.1,a.2+d.2)
def Bl (c:ℤ)(d:Point):Prop:=
 -c<d.1∧d.1< c∧-c<d.2∧d.2< c
private def Rd (c:ℤ)(n:ℕ)(a d:Point)
 (h:Bl c d):
 D8 c n a.1 (AS a d).1∧
  D8 c n a.2 (AS a d).2:=by
 unfold Bl at h
 unfold D8 AS
 exact ⟨ks (ks ⟨by omega,by omega⟩),
 ks (ks ⟨by omega,by omega⟩)⟩
def Ej {c:ℤ}{n n':ℕ}{a b d:Point}
  (i:BZ c n a.1=BZ c n' b.1)
  (j:BZ c n a.2=BZ c n' b.2)(h:Bl c d):
  (OnBoard n (AS a d)↔OnBoard n' (AS b d))∧
  Ac c n a (AS a d)=Ac c n' b (AS b d):=by
 unfold Bl at h
 obtain ⟨f,l⟩:=Ih (e:=d.1) i (by omega) (by omega)
 obtain ⟨g,m⟩:=Ih (e:=d.2) j (by omega) (by omega)
 refine ⟨?_,kt l m⟩
 constructor <;> intro k
 ·have x:=f.mp ⟨k.1,k.2.1⟩
  have y:=g.mp ⟨k.2.2.1,k.2.2.2⟩
  exact ⟨x.1,x.2,y.1,y.2⟩
 ·have x:=f.mpr ⟨k.1,k.2.1⟩
  have y:=g.mpr ⟨k.2.2.1,k.2.2.2⟩
  exact ⟨x.1,x.2,y.1,y.2⟩
def Mv {c:ℤ}{n:ℕ}{a d q:Point}
  (l:1≤ c)(hn:2≤n)(f:Bl c d)
  (b:OnBoard n q)(e:OnBoard n (AS a d)):
  Ac c n a q=Ac c n a (AS a d)↔q=AS a d:=by
 obtain ⟨g,i⟩:=Rd c n a d f
 have j:=J7 c n a.1 q.1 (AS a d).1 (by omega) (by omega)
  ⟨b.1,b.2.1⟩ ⟨e.1,e.2.1⟩ g
 have k:=J7 c n a.2 q.2 (AS a d).2 (by omega) (by omega)
  ⟨b.2.2.1,b.2.2.2⟩ ⟨e.2.2.1,e.2.2.2⟩ i
 exact ⟨fun h=>kt (j.mp (congrArg ku h)) (k.mp (congrArg kv h)),
  congrArg (Ac c n a)⟩
def Mt {c:ℤ}{n:ℕ}{a w z q:Point}
  (f:1≤ c)(hn:2≤n)(g:Bl c w)(h:Bl c z)
  (b:OnBoard n (AS a w))(d:OnBoard n q)
  (e:OnBoard n (AS a z)):
  Attacked (Ac c n a (AS a w)) (Ac c n a q)
   (Ac c n a (AS a z))↔
  Attacked (AS a w) q (AS a z):=by
 obtain ⟨i,j⟩:=Rd c n a w g
 obtain ⟨k,l⟩:=Rd c n a z h
 exact Ur c n a _ _ _ f (by omega)
  ⟨b.1,b.2.1⟩ ⟨b.2.2.1,b.2.2.2⟩ ⟨d.1,d.2.1⟩ ⟨d.2.2.1,d.2.2.2⟩
  ⟨e.1,e.2.1⟩ ⟨e.2.2.1,e.2.2.2⟩ i j k l
private def RD (a u v:Point):AS a u=AS a v↔u=v:=by
 constructor
 ·intro h
  have b:=congrArg ku h
  have c:=congrArg kv h
  dsimp [AS] at b c
  exact kt (by omega) (by omega)
 ·exact congrArg (AS a)
private def Nd (a u v:Point):KAdj (AS a u) (AS a v)↔KAdj u v:=by
 unfold KAdj Ne
 rw [not_congr (RD a u v)]
 have b:(AS a u).1-(AS a v).1=u.1-v.1:=by unfold AS;dsimp;omega
 have c:(AS a u).2-(AS a v).2=u.2-v.2:=by unfold AS;dsimp;omega
 rw [b,c]
def JH {c:ℤ}{n n':ℕ}{a b w t q j:Point}
  (y:1≤ c)(hn:2≤n)(k:2≤n')
  (B:BZ c n a.1=BZ c n' b.1)
  (C:BZ c n a.2=BZ c n' b.2)
  (D:OnBoard n q)(l:OnBoard n' j)
  (f:Ac c n a q=Ac c n' b j)
  (z:Bl c w)(m:Bl c t)(p:OnBoard n (AS a w)):
  BMove n (AS a w) q a (AS a t)↔
   BMove n' (AS b w) j b (AS b t):=by
 obtain ⟨d,i⟩:=Ej B C z
 obtain ⟨r,s⟩:=Ej B C m
 have A (x:Point):AS x (0,0)=x:=
  kt (by simp [AS]) (by simp [AS])
 have H:KAdj a (AS a t)↔KAdj b (AS b t):=by
  have E:=Nd a (0,0) t
  have u:=Nd b (0,0) t
  rw [A] at E u
  exact E.trans u.symm
 have F:OnBoard n (AS a t)→OnBoard n' (AS b t)→
   ((AS a t=q↔AS b t=j)∧
   (Attacked (AS a w) q (AS a t)↔
    Attacked (AS b w) j (AS b t))):=by
  intro v g
  have e:=(Mv y hn m D v).symm.trans
   ((show Ac c n a q=Ac c n a (AS a t)↔
    Ac c n' b j=Ac c n' b (AS b t) by rw [f,s]).trans
    (Mv y k m l g))
  have G:=Mt y hn z m p D v
  have J:=Mt y k z m (d.mp p) l g
  rw [i,f,s] at G
  exact ⟨eq_comm.trans (e.trans eq_comm),G.symm.trans J⟩
 unfold BMove Ne
 rw [H,not_congr (RD a t w),not_congr (RD b t w),
  not_congr (Nd a t w),not_congr (Nd b t w)]
 constructor
 ·rintro ⟨h,adj,ne,nadj,out⟩
  have h':=r.mp h
  obtain ⟨eq,ch⟩:=F h h'
  exact ⟨h',adj,ne,nadj,out.imp eq.mp (not_congr ch).mp⟩
 ·rintro ⟨h,adj,ne,nadj,out⟩
  have h':=r.mpr h
  obtain ⟨eq,ch⟩:=F h' h
  exact ⟨h',adj,ne,nadj,out.imp eq.mpr (not_congr ch).mpr⟩
def Nh {c:ℤ}{n n':ℕ}{a b w t source dest:Point}
  (e:1≤ c)(hn:3≤n)(f:3≤n')
  (g:BZ c n a.1=BZ c n' b.1)
  (h:BZ c n a.2=BZ c n' b.2)
  (l:OnBoard n a)(i:OnBoard n' b)
  (j:Bl c w)(k:Bl c t)(d:OnBoard n (AS a w))
  (m:-1≤t.1∧t.1≤1)(p:-1≤t.2∧t.2≤1):
  (∃ q,OnBoard n q∧Ac c n a q=source∧
   Ac c n (AS a t) q=dest∧BMove n (AS a w) q a (AS a t))↔
  (∃ q,OnBoard n' q∧Ac c n' b q=source∧
   Ac c n' (AS b t) q=dest∧BMove n' (AS b w) q b (AS b t)):=by
 have hf:=PV g h e hn f l i t source dest m p
 constructor
 ·rintro ⟨q,hqo,hqs,hqd,move⟩
  obtain ⟨q',ho,hs,hd⟩:=hf.mp ⟨q,hqo,hqs,hqd⟩
  have mov:=JH e (by omega) (by omega) g h hqo ho
   (hqs.trans hs.symm) j k d
  exact ⟨q',ho,hs,hd,mov.mp move⟩
 ·rintro ⟨q',ho,hs,hd,move⟩
  obtain ⟨q,hqo,hqs,hqd⟩:=hf.mpr ⟨q',ho,hs,hd⟩
  have mov:=JH e (by omega) (by omega) g h hqo ho
   (hqs.trans hs.symm) j k d
  exact ⟨q,hqo,hqs,hqd,mov.mpr move⟩
end OMA.Bq
namespace Bn.AY
open Bn.DE Bn.Aw Bn.D9 OMA.Bq OMA.S_oeis_a225552
def Ga {n:Nat}{w:Square}(h:OnBoard n (A8 w)):
 w.x<n∧w.y<n:=by
 simp only [OnBoard,A8] at h
 omega
def WE {c:Nat}{s z:Square}(h:DM c s=DM c z):s=z:=by
 cases s;cases z
 simp only [DM,Prod.mk.injEq,Square.mk.injEq] at*
 omega
def VF {n m c:Nat}{a A:Point}{q:Square}
  (hn:3≤n)(hm:3≤ m)(j:1≤ c)
  (b:BZ c n a.1=BZ c m A.1)
  (d:BZ c n a.2=BZ c m A.2)
  (e:OnBoard n a)(f:OnBoard m A)(g:OnBoard n (A8 q)):
  ∃ Q:Square,OnBoard m (A8 Q)∧
   Ac c n a (A8 q)=Ac c m A (A8 Q):=by
 let s:=Ac c n a (A8 q)
 have h:=PV b d (by omega) hn hm e f (0,0) s s
  ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
 obtain ⟨r,hr,i,_⟩:=h.mp ⟨A8 q,g,rfl,by simp [s]⟩
 exact ⟨B4 r,by rwa [Dj hr],by rw [Dj hr];exact i.symm⟩
private def pN {c:Nat}{a v:Point}(b:2≤ c)(h:KAdj a v):
 ∃ i,v=AS a i∧Bl c i∧
  (-1≤ i.1∧i.1≤1)∧(-1≤ i.2∧i.2≤1):=by
 have d:=abs_le.mp h.2.1
 have e:=abs_le.mp h.2.2
 refine ⟨(v.1-a.1,v.2-a.2),kt ?_ ?_,?_⟩ <;>
 simp only [AS,Bl] <;> omega
private def jE {n m c:Nat}{a A d q Q:Point}
 (hn:3≤n)(hm:3≤ m)(w:2≤ c)
 (i:BZ c n a.1=BZ c m A.1)
 (j:BZ c n a.2=BZ c m A.2)
 (x:OnBoard n a)(y:OnBoard m A)(f:Bl c d)
 (k:OnBoard n (AS a d))(l:OnBoard n q)(p:OnBoard m Q)
 (eq:Ac c n a q=Ac c m A Q):
 Attacked (AS a d) q a↔Attacked (AS A d) Q A:=by
 have g:Bl c (0,0):=by simp only [Bl];omega
 have b (t:Point):AS t (0,0)=t:=by simp [AS]
 obtain ⟨r,s⟩:=Ej i j f
 have u:=(Ej i j g).2
 have h:=Mt (z:=(0,0)) (by omega) (by omega) f g k l (by rwa [b])
 have v:=Mt (z:=(0,0)) (by omega) (by omega) f g (r.mp k) p (by rwa [b])
 rw [s,eq,u] at h
 have e:=h.symm.trans v
 rwa [b,b] at e
def WA {n m c k t:Nat}{b B u r s:Square}{d:Point}
  {vN:List Square}{Q:KJ}{a:vT→Nat}
  (hn:3≤n)(hm:3≤ m)(A:2≤ c)
  (g:BZ c n (A8 b).1=BZ c m (A8 B).1)
  (j:BZ c n (A8 b).2=BZ c m (A8 B).2)
  (K:OnBoard n (A8 b))(D:OnBoard m (A8 B))
  (S:OnBoard n (A8 u))(hr:OnBoard n (A8 r))(ne:A8 r≠A8 u)
  (T:k<vN.length)(U:BT c B vN[k]=true)
  (E:A8 u=AS (A8 b) d)(F:A8 vN[k]=AS (A8 B) d)
  (G:Bl c d)(L:Ac c n (A8 b) (A8 r)=DM c s)
  (V:JE m c B vN Q a)(W:t≤118)
  (paid:AH (Fn m c B (DB m c B vN) a)
   ((2*c+3)*(2*c+3)*k+ix (2*c+3) s)≤t):
  ((Attacked (A8 u) (A8 r) (A8 b)∧48≤B3 m B+t)∨
   ∃ v,BMove n (A8 u) (A8 r) (A8 b) v)∧
  ∀ v,BMove n (A8 u) (A8 r) (A8 b) v→
   v≠A8 r∧Start n (A8 u) (A8 r) v∧
   ∃ (i:Point) (C R:Square),
    (-1≤ i.1∧i.1≤1)∧(-1≤ i.2∧i.2≤1)∧
    v=AS (A8 b) i∧A8 C=AS (A8 B) i∧
    Start m (A8 vN[k]) (A8 R) (A8 C)∧
    Ac c n v (A8 r)=Ac c m (A8 C) (A8 R)∧
    let p:=z0c m c Q vN[k] R C
    5≤p∧p≤118∧B3 m C+p≤B3 m B+t:=by
 have H:OnBoard n (AS (A8 b) d):=E ▸ S
 have X:OnBoard m (A8 vN[k]):=by rw [F];exact (Ej g j G).1.mp H
 obtain ⟨ux,uy⟩:=Ga X
 obtain ⟨Y,M⟩:=Ga D
 have f:=fun (R:Square) (hR:OnBoard m (A8 R))
  (eq:Ac c n (A8 b) (A8 r)=Ac c m (A8 B) (A8 R))=>
  WV hm A V T ux uy U Y M (Ga hR).1 (Ga hR).2 W
   (by
    rw [EU m c B R (by omega),L] at eq
    unfold Dw
    rw [← WE eq]
    exact paid)
 constructor
 ·obtain ⟨R,hR,eq⟩:=VF hn hm (by omega) g j K D hr
  rcases (f R hR eq).1 with ⟨hit,clock⟩ | ⟨v,hv'⟩
  ·rw [F] at hit
   rw [E]
   exact .inl ⟨(jE hn hm A g j K D G H hr hR eq).mpr hit,clock⟩
  ·obtain ⟨i,rfl,hi,_⟩:=pN A hv'.2.1
   rw [F] at hv'
   rw [E]
   exact .inr ⟨_,(JH (by omega) (by omega) (by omega)
    g j hr hR eq G hi H).mpr hv'⟩
 intro v move
 obtain ⟨i,rfl,hi,l,q⟩:=pN A move.2.1
 have h:=Nh (source:=DM c s)
  (dest:=Ac c n (AS (A8 b) i) (A8 r))
  (by omega) hn hm g j K D G hi H l q
 obtain ⟨x,N,Z,e,O⟩:=h.mp ⟨_,hr,L,rfl,by rwa [← E]⟩
 let R:=B4 x
 have J:A8 R=x:=Dj N
 have hR:OnBoard m (A8 R):=by rwa [J]
 have eq:Ac c n (A8 b) (A8 r)=Ac c m (A8 B) (A8 R):=by
  rw [J,Z,L]
 rw [← J,← F] at O
 obtain ⟨w,start,C,_,P,pay⟩:=(f R hR eq).2 _ O
 have y:AS (A8 b) i≠A8 r:=by
  intro z
  have et:=(Ej g j hi).2
  apply w
  symm
  exact (Mv (by omega) (by omega) hi hR O.1).mp (by rw [← eq,← z,et])
 refine ⟨y,Oj S hr ne move y,i,C,R,l,q,rfl,P,?_,?_,pay⟩
 ·rwa [P]
 ·rw [P,J,e]
end Bn.AY
namespace Bn.DX
structure Same (k x e K X E:Int):Prop where
 zAG:min 13 x=min 13 X
 zAF:min 13 e=min 13 E
 zBU:min 8 (k-x)=min 8 (K-X)
 zBT:min 8 (k-e)=min 8 (K-E)
 axis:min 12 (x-e)=min 12 (X-E)
 residue:e % 3=E % 3
def key (c g t k p x e:Int):=
 (p,min (c+2) x,min (c+2) e,min g (k-x),min g (k-e),min t (x-e),e%3)
def zp8 (x e:Int):=8*e/3+x
private def QG {x y u v a b:Int}
 (h:min a x=min a y)(c:u-x=v-y)(d:b≤a+(u-x)):min b u=min b v:=by
 omega
private def kq {c g t k p x e K X E i j:Int}
 (a:c≤10)(b:g≤7)(d:t≤10)(s:Same k x e K X E)
 (hi:-1≤ i∧i≤1)(f:-1≤j∧j≤1):
 key c g t k p (x+i) (e+j)=key c g t K p (X+i) (E+j):=by
 simp only [key,Prod.mk.injEq]
 refine ⟨trivial,?_,?_,?_,?_,?_,?_⟩
 ·exact QG s.zAG (by omega) (by omega)
 ·exact QG s.zAF (by omega) (by omega)
 ·exact QG s.zBU (by omega) (by omega)
 ·exact QG s.zBT (by omega) (by omega)
 ·exact QG s.axis (by omega) (by omega)
 ·rw [Int.add_emod,Int.add_emod E,s.residue]
def uj {c g t k p x e K X E:Int}
 (a:c≤10)(b:g≤7)(d:t≤10)(s:Same k x e K X E):
 key c g t k p x e=key c g t K p X E:=by
 simpa only [Int.add_zero] using
 kq (p:=p) (i:=0) (j:=0) a b d s ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
def fold (k p x i:Int):=if x+i > k then 2*k+p-(x+i) else x+i
private def tB {k p x K X i:Int}(m:min 8 (k-x)=min 8 (K-X))
 (l:x≤k)(r:X≤K)(hi:-1≤ i∧i≤1)(hp:0≤p∧p≤1):
 (x+i > k↔X+i > K)∧fold k p x i-x=fold K p X i-X∧
 -1≤fold k p x i-x∧fold k p x i-x≤1:=by
 unfold fold
 split <;> split <;> omega
private def vH {x e X E a b A B:Int}(m:min 12 (x-e)=min 12 (X-E))
 (l:e≤x)(r:E≤X)(u:a-x=A-X)(v:b-e=B-E)
 (c:-1≤a-x∧a-x≤1)(d:-1≤b-e∧b-e≤1):
 (a<b↔A<B)∧max a b-x=max A B-X∧min a b-e=min A B-E∧
  (-1≤ max a b-x∧max a b-x≤1)∧(-1≤ min a b-e∧min a b-e≤1):=by
 omega
def edge (c g t k p x e i j:Int):=
 let u:=fold k p x i
 let v:=fold k p e j
 let z:=max u v
 let y:=min u v
 if 0≤x+i∧0≤e+j then
 some (decide (x+i > k),decide (e+j > k),decide (u<v),
  zp8 z y-zp8 x e,key c g t k p z y)
 else none
def qz {c g t k p x e K X E i j:Int}
  (u:c≤10)(v:g≤7)(w:t≤10)(s:Same k x e K X E)
  (d:e≤x)(n:x≤k)(f:E≤X)(r:X≤K)
  (hi:-1≤ i∧i≤1)(A:-1≤j∧j≤1)(hp:0≤p∧p≤1):
  edge c g t k p x e i j=edge c g t K p X E i j:=by
 have B:(0≤x+i∧0≤e+j)↔(0≤X+i∧0≤E+j):=by
  have h:=s.zAG
  have C:=s.zAF
  omega
 obtain ⟨fx,D,F⟩:=tB s.zBU n r hi hp
 obtain ⟨fy,G,H⟩:=tB s.zBT (Int.le_trans d n) (Int.le_trans f r) A hp
 obtain ⟨sw,dx,de,J,L⟩:=vH s.axis d f D G F H
 let z:=max (fold k p x i) (fold k p e j)
 let y:=min (fold k p x i) (fold k p e j)
 let Z:=max (fold K p X i) (fold K p E j)
 let Y:=min (fold K p X i) (fold K p E j)
 change z-x=Z-X at dx
 change y-e=Y-E at de
 have l:key c g t k p z y=key c g t K p Z Y:=by
  have h:=kq (p:=p) u v w s J L
  rw [show x+(z-x)=z by omega,show e+(y-e)=y by omega,
    show X+(z-x)=Z by omega,show E+(y-e)=Y by omega] at h
  exact h
 have m:zp8 z y-zp8 x e=zp8 Z Y-zp8 X E:=by
  have h:=s.residue
  have q:∀ a b:Int,a-b=e-E→8*a/3=8*b/3+8*(e/3-E/3):=by
   intro a b C
   rw [show 8*a=8*b+8*(e/3-E/3)*3 by omega,Int.add_mul_ediv_right _ _ (by decide)]
  unfold zp8
  rw [q y Y (by omega),q e E rfl]
  omega
 unfold z y Z Y at m l
 simp only [edge,B,fx,fy,sw,m,l]
end Bn.DX
namespace Bn.AY
open Bn.D9 Bn.DX OMA.Bq OMA.S_oeis_a225552
abbrev GI:=Int×Int×Int×Int×Int×Int×Int
def Dp (n:Nat)(b:Square):GI:=
 key 9 7 10 ((n-1)/2:Nat) ((n-1)%2:Nat) b.x b.y
def L9 (n:Nat)(b:Square)(i:Point):=
 edge 9 7 10 ((n-1)/2:Nat) ((n-1)%2:Nat) b.x b.y i.1 i.2
def rnK (n:Nat)(b:Square):=AO n (zp0 n b) b
private def dV {n:Nat}{b:Square}(hn:1≤n)(hf:FI n b):
 zp8 b.x b.y=(B3 n b:Int):=by
 rw [Fe hn hf]
 unfold zp8
 omega
private def dW {n x y:Nat}{d:Int}(b:y<n)(a:(y:Int)=x+d):
 decide ((x:Int)+d > ((n-1)/2:Nat))=decide (y > (n-1)/2)∧
  fold ((n-1)/2:Nat) ((n-1)%2:Nat) x d=
  ((if decide (y > (n-1)/2) then n-1-y else y:Nat):Int):=by
 rw [← a]
 unfold fold
 simp only [decide_eq_true_eq,decide_eq_decide]
 constructor
 ·omega
 ·split <;> split <;> omega
def WU {n:Nat}{b v:Square}{i:Point}(hn:1≤n)(hf:FI n b)
  (c:OnBoard n (A8 v))(d:A8 v=AS (A8 b) i):
  let f:=zp0 n v
  L9 n b i=some (f.fx,f.fy,f.sw,(B3 n v:Int)-B3 n b,
   Dp n (rnK n v)):=by
 have e:(v.x:Int)=b.x+i.1:=congrArg ku d
 have g:(v.y:Int)=b.y+i.2:=congrArg kv d
 obtain ⟨h,j⟩:=Ga c
 obtain ⟨fx,dx⟩:=dW h e
 obtain ⟨fy,dy⟩:=dW j g
 have a:=dV hn (I7 n v)
 rw [M5 n _ v c] at a
 let z:=z0g n (zp0 n v).fx (zp0 n v).fy v
 have k:max (z.x:Int) z.y=(rnK n v).x:=by
  change _=((if decide (z.x<z.y) then (⟨z.y,z.x⟩:Square) else z).x:Int)
  simp only [decide_eq_true_eq]
  split <;> (try dsimp) <;> omega
 have l:min (z.x:Int) z.y=(rnK n v).y:=by
  change _=((if decide (z.x<z.y) then (⟨z.y,z.x⟩:Square) else z).y:Int)
  simp only [decide_eq_true_eq]
  split <;> (try dsimp) <;> omega
 have sw:decide ((z.x:Int)<z.y)=(zp0 n v).sw:=by
  change _=decide (z.x<z.y)
  simp
 change zp8 (rnK n v).x (rnK n v).y=_ at a
 dsimp only [L9,edge]
 rw [if_pos (by omega),fx,fy,dx,dy,dV hn hf]
 change some ((zp0 n v).fx,(zp0 n v).fy,decide ((z.x:Int)<z.y),
  zp8 (max (z.x:Int) z.y) (min (z.x:Int) z.y)- (B3 n b:Int),
  key 9 7 10 ((n-1)/2:Nat) ((n-1)%2:Nat) (max (z.x:Int) z.y) (min (z.x:Int) z.y))=_
 rw [k,l,sw,a]
 rfl
structure Shadow (n m:Nat)(b B:Square):Prop where
 hn:25≤n
 hm:25≤ m
 hf:FI n b
 hF:FI m B
 clock:B3 m B≤B3 n b
 here:Dp n b=Dp m B
 next:∀ i:Point,-1≤ i.1∧i.1≤1→ -1≤ i.2∧i.2≤1→
 L9 n b i=L9 m B i
variable {n m l:Nat} {b B a:Square}
def Shadow.axes (h:Shadow n m b B):
 BZ 9 n (A8 b).1=BZ 9 m (A8 B).1∧
 BZ 9 n (A8 b).2=BZ 9 m (A8 B).2:=by
 have a:=h.here
 simp only [Dp,key,Prod.mk.injEq] at a
 obtain ⟨hn,hm,⟨_,_⟩,⟨_,_⟩,_⟩:=h
 simp only [A8]
 exact ⟨GZ (by omega) (by omega) a.2.1,
 GZ (by omega) (by omega) a.2.2.1⟩
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.Bq OMA.S_oeis_a225552
abbrev Plane:=GI→Point→Nat
def DX0 (w b:Square):Point:=((w.x:Int)-b.x,(w.y:Int)-b.y)
def PX0 (A:Plane)(n:Nat):KJ:=
 fun w b=>if BT 9 b w then A (Dp n b) (DX0 w b) else 0
def kC (A:Plane)(m:Nat)(B:Square):Prop:=
 ∃ table:List (Square×Square×Nat),
 (∀ row ∈ table,EI (21*21) row.2.2)∧
 (∀ W Q,OnBoard m (A8 W)→OnBoard m (A8 Q)→BT 9 B W=true→
  let p:=z0e m 9 (PX0 A m) W Q B
  5≤p→p≤118→lY m 9 table W Q B p)∧
 (∀ U R V,Start m (A8 U) (A8 R) (A8 V)→
  let p:=z0c m 9 (X4 m 9 table) U R V
  5≤p→p≤118→ z0c m 9 (PX0 A m) U R V=p)
def U5 (A:Plane)(m:Nat)(B:Square):Prop:=
 let s:=B8 m 9 B
 let a:=PX0 A m
 ∃ g fetch,O7 m 9 B s g∧JE m 9 B s a fetch∧
 ∀ W Q,OnBoard m (A8 W)→OnBoard m (A8 Q)→BT 9 B W=true→
  let p:=z0e m 9 a W Q B
  let b:=En g (Fn m 9 B (DB m 9 B s) fetch)
  5≤p→p≤118→ ∃ k,∃ hk:k< s.length,s[k]=W∧
  ((0<AH b (Dw m 9 k B Q)∧AH b (Dw m 9 k B Q)≤p)∨
  O4 9 W B (AG m 9 B Q) p)
end Bn.AY
namespace Bn.Aw
open Bn.DE Bn.AY
structure zp3 (s:List Square)(a:Nat)(f:Square→Nat):Prop where
 lim:∀ w ∈ s,f w<2^3528
 eq:a=BU 3528 f s
namespace zp3
variable {s:List Square} {a b:Nat} {f g:Square→Nat}
private def cons (w:Square)(s:List Square)(f:Square→Nat):
 BU 3528 f (w::s)=f w ||| BU 3528 f s<<<3528:=by
 simp [BU,Eo,Dv]
private def cons' (w:Square)(s:List Square)(h:f w<2^3528):
 BU 3528 f (w::s)=2^3528*BU 3528 f s+f w:=by
 rw [cons,Nat.or_comm,←Nat.shiftLeft_add_eq_or_of_lt h,jqa,jqc]
def rep (s:List Square){x:Nat}(h:x<2^3528):
  zp3 s (x*A9 3528 s.length) (fun _=>x):=by
 refine ⟨fun _ _=>h,?_⟩
 induction s with
 | nil=>simp [BU,Eo,Dv,A9]
 | cons w s ih=>
  have e:A9 3528 (s.length+1)=2^3528*A9 3528 s.length+1:=by
   rw [Nat.two_pow_add_eq_or_of_lt (by exact k6 (by decide):1<2^3528)]
   apply Nat.eq_of_testBit_eq
   intro i
   apply Bool.eq_iff_iff.mpr
   rw [jqc,←jqa,kl,j1,Eb (by decide),
    Br (by decide),kj]
   constructor
   ·rintro ⟨k,hk,rfl⟩
    cases k with
    | zero=>exact ks (by simp)
    | succ k=>exact kr ⟨k,by omega,by omega⟩
   ·rintro (⟨k,hk,he⟩|rfl)
    ·exact ⟨k+1,by omega,by omega⟩
    ·exact ⟨0,by omega,by simp⟩
  rw [List.length_cons,e,jJ,k1,Nat.mul_left_comm x,ih,cons' w s (f:=fun _=>x) h]
def add (p:zp3 s a f)(q:zp3 s b g)(h:∀ w ∈ s,f w+g w<2^3528):
 zp3 s (a+b) (fun w=>f w+g w):=by
 refine ⟨h,?_⟩
 rw [p.eq,q.eq]
 clear p q
 induction s with
 | nil=>simp [BU,Eo,Dv]
 | cons w s ih=>
 obtain ⟨c,d⟩:=List.forall_mem_cons.mp h
 rw [cons' w s (f:=f) (by omega),cons' w s (f:=g) (by omega),
  cons' w s (f:=fun w=>f w+g w) c,←ih d,jJ]
 rw [Nat.add_add_add_comm]
def scale (p:zp3 s a f)(k:Nat)(h:∀ w ∈ s,f w*k<2^3528):
 zp3 s (a*k) (fun w=>f w*k):=by
 refine ⟨h,?_⟩
 obtain ⟨hp,rfl⟩:=p
 induction s with
 | nil=>simp [BU,Eo,Dv]
 | cons w s ih=>
 obtain ⟨b,c⟩:=List.forall_mem_cons.mp h
 obtain ⟨d,hr⟩:=List.forall_mem_cons.mp hp
 rw [cons' w s d,cons' w s (f:=fun w=>f w*k) b,jh,jT,ih c hr]
def Q8 (p:zp3 s a f)(k t:Nat)(e:t<3528):
 a.testBit (3528*k+t)=if h:k< s.length then (f s[k]).testBit t else false:=by
 obtain ⟨hp,rfl⟩:=p
 induction s generalizing k with
 | nil=>simp [BU,Eo,Dv]
 | cons w s ih=>
 rw [cons,kl,km]
 cases k with
 | zero=>simp [show ¬t≥3528 by omega]
 | succ k=>
  obtain ⟨b,c⟩:=List.forall_mem_cons.mp hp
  have d:=jx b (kc (by decide) (show 3528≤3528*(k+1)+t by omega))
  rw [ki d,show 3528*(k+1)+t-3528=3528*k+t by omega,ih k c]
  simp [show 3528*(k+1)+t ≥ 3528 by omega]
def Zj (hp:∀ w ∈ s,f w<2^3528)
 (b:∀ k t,t<3528→a.testBit (3528*k+t)=
  if h:k< s.length then (f s[k]).testBit t else false):zp3 s a f:=by
 refine ⟨hp,?_⟩
 apply Nat.eq_of_testBit_eq
 intro i
 have p:zp3 s (BU 3528 f s) f:=⟨hp,rfl⟩
 rw [←Nat.div_add_mod i 3528,b _ _ (by omega),p.Q8 _ _ (by omega)]
def zR (p:zp3 s a f)(q:zp3 s b g):
 zp3 s (a &&& b) (fun w=>f w &&& g w):=by
 apply Zj (fun w hw=>jj _ (q.lim w hw))
 intro k t c
 rw [kh,p.Q8 _ _ c,q.Q8 _ _ c]
 split <;> simp
def bor (p:zp3 s a f)(q:zp3 s b g):
 zp3 s (a ||| b) (fun w=>f w ||| g w):=by
 apply Zj (fun w hw=>kb (p.lim w hw) (q.lim w hw))
 intro k t c
 rw [kl,p.Q8 _ _ c,q.Q8 _ _ c]
 split <;> simp
def bxor (p:zp3 s a f)(q:zp3 s b g):
 zp3 s (a ^^^ b) (fun w=>f w ^^^ g w):=by
 apply Zj (fun w hw=>ko (p.lim w hw) (q.lim w hw))
 intro k t c
 rw [Nat.testBit_xor,p.Q8 _ _ c,q.Q8 _ _ c]
 split <;> simp
def guard (p:zp3 s a f):zp3 s ((a >>> 3527) &&& A9 3528 s.length)
  (fun w=>(f w >>> 3527) &&& 1):=by
 have b:1<2^3528:=k6 (by decide)
 have q:zp3 s (A9 3528 s.length) (fun _=>1):=by simpa using rep s b
 apply Zj (fun _ _=>jj _ b)
 intro k t c
 rw [kh,q.Q8 _ _ c]
 by_cases d:t=0
 ·subst t
  rw [Nat.testBit_shiftRight,show 3527+(3528*k+0)=3528*k+3527 by omega,p.Q8 _ _ (by decide)]
  split <;> simp
 ·have e:(1:Nat).testBit t=false:=Bool.eq_false_iff.mpr (mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp d)
  split <;> simp only [kh,e,Bool.and_false]
end zp3
end Bn.Aw
namespace Bn.Aw
open Bn.DE Bn.AY
def Np (a rep b lo hi:Nat):Nat:=
 AQ (b+((a &&& lo)<<<1)) fun r=>
 AQ ((r >>> 3527) &&& rep) fun bitset=>
 ((r ^^^ ((bitset<<<3527)-bitset)) &&& lo) ||| ((b+(a &&& hi)) &&& hi)
def LR (a rep b:Nat)(u:Square):Nat:=
 Np a rep b (FQ 21 u.y 0 u.x*rep) (FQ 21 u.y (u.x+1) 21*rep) |||
 Np a rep b (FU 21 u.x 0 u.y*rep) (FU 21 u.x (u.y+1) 21*rep)
private def p9 (t x:Nat):
  2^t &&& x=(if x.testBit t then 2^t else 0):=by
 apply Nat.eq_of_testBit_eq
 intro i
 by_cases h:t=i
 ·subst i
  cases he:x.testBit t <;> simp [he]
 ·cases he:x.testBit t <;> simp [h]
private def RW {t:Nat}(b:t≤3527):
  let p:=2^3527-1+2^t
  (p >>> 3527) &&& 1=1∧∀ i,i<3527→(p.testBit i=true↔i<t):=by
 have a:2^t-1<2^3527:=jx (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  (kc (by decide) b)
 have c:2^3527-1+2^t=2^3527*1 ||| (2^t-1):=by
  rw [← Nat.two_pow_add_eq_or_of_lt a,k1]
  have:=Nat.two_pow_pos t
  omega
 dsimp only
 rw [c,k1]
 constructor
 ·rw [Nat.shiftRight_or_distrib,kg,Nat.div_self (Nat.two_pow_pos _),
   kg,jl a,Nat.or_zero,Nat.and_self]
 ·intro i hi
  simp [kn,show 3527≠i by omega]
private def kW {t i:Nat}(c:t+1≤3527)(hi:i<3527)(a b:Nat):
 (Np (2^t) 1 (2^3527-1) a b).testBit i=true↔
  (a.testBit i=true∧(a.testBit t=true→t< i))∨
  (b.testBit i=true∧(b.testBit t=true→i<t)):=by
 simp only [Np,Bd,p9,kl,j1,kh,
 jqb]
 apply or_congr
 ·cases h:a.testBit t with
 | false=>
  have d:2^3527-1<2^3527:=Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  simp [kg,jl d,kn,hi]
 | true=>
  simp only [if_true,jqa (2^t),←Nat.pow_add,(RW c).1,
  Nat.testBit_xor,jqa 1,ka,kn,hi,
  decide_true,Bool.xor_true,Bool.not_eq_true',←Bool.not_eq_true,
  (RW c).2 i hi]
  by_cases e:a.testBit i=true <;> simp [e] <;> omega
 ·cases h:b.testBit t with
 | false=>simp [kn,hi]
 | true=>
  simp [(RW (show t≤3527 by omega)).2 i hi,and_comm]
def WL (y lo hi i:Nat):(FQ 21 y lo hi).testBit i=true↔
 ∃ k,lo≤k∧k<hi∧i=168*k+8*y:=by
 rw [FQ,Br (by decide:0<21*AN)]
 unfold AN
 constructor
 ·rintro ⟨k,h,e⟩;exact ⟨lo+k,by omega,by omega,by omega⟩
 ·rintro ⟨k,h,g,e⟩;exact ⟨k-lo,by omega,by omega⟩
def WM (x lo hi i:Nat):(FU 21 x lo hi).testBit i=true↔
 ∃ k,lo≤k∧k<hi∧i=168*x+8*k:=by
 rw [FU,Br (by decide:0<AN)]
 unfold AN
 constructor
 ·rintro ⟨k,h,e⟩;exact ⟨lo+k,by omega,by omega,by omega⟩
 ·rintro ⟨k,h,g,e⟩;exact ⟨k-lo,by omega,by omega⟩
def U4 {y:Nat}(a:y<21)(lo hi i:Nat):
 (FQ 21 y lo hi).testBit i=true↔
 i%8=0∧i/8%21=y∧lo≤ i/168∧i/168<hi:=by
 rw [WL]
 constructor
 ·rintro ⟨k,h,g,e⟩;omega
 ·intro h;exact ⟨i/168,by omega,by omega,by omega⟩
def Mz {hi:Nat}(a:hi≤21)(x lo i:Nat):
 (FU 21 x lo hi).testBit i=true↔
 i%8=0∧i/168=x∧lo≤ i/8%21∧i/8%21<hi:=by
 rw [WM]
 constructor
 ·rintro ⟨k,h,g,e⟩;omega
 ·intro h;exact ⟨i/8%21,by omega,by omega,by omega⟩
private def VA {t:Nat}(c:t+1≤3527)(i a b:Nat)
 (d:a.testBit i=true→i<3527)(e:b.testBit i=true→i<3527):
 (Np (2^t) 1 (2^3527-1) a b).testBit i=true↔
  (a.testBit i=true∧(a.testBit t=true→t< i))∨
  (b.testBit i=true∧(b.testBit t=true→i<t)):=by
 by_cases hi:i<3527
 ·exact kW c hi _ _
 ·simp [Np,Bd,Bool.eq_false_iff.mpr (mt d hi),Bool.eq_false_iff.mpr (mt e hi)]
set_option maxHeartbeats 1200000 in
def kG {w b:Square}(p:w.x<21)(q:w.y<21)(m:b.x<21)(a:b.y<21):
  LR (bit 21 w) 1 (2^3527-1) b=attack 21 w b:=by
 let t:=168*w.x+8*w.y
 have n:bit 21 w=2^t:=by
  rw [bit,jqa,ka,show AN*ix 21 w=t by
   dsimp [AN,ix,t];omega]
 have f:t+1≤3527:=by unfold t;omega
 apply Nat.eq_of_testBit_eq
 intro i
 have c (lo hi:Nat) (hh:hi≤21):
   (FQ 21 b.y lo hi).testBit i=true→i<3527:=by
  rw [WL];rintro ⟨k,h,h',e⟩;omega
 have d (lo hi:Nat) (hh:hi≤21):
   (FU 21 b.x lo hi).testBit i=true→i<3527:=by
  rw [WM];rintro ⟨k,h,h',e⟩;omega
 have g:t/168=w.x:=by unfold t;omega
 have j:t/8%21=w.y:=by unfold t;omega
 have l:t%8=0:=by unfold t;omega
 apply Bool.eq_iff_iff.mpr
 simp only [LR,n,k1,attack,kl,j1,
  VA f i _ _ (c _ _ (Nat.le_of_lt m)) (c _ _ (jn 21)),
  VA f i _ _ (d _ _ (Nat.le_of_lt a)) (d _ _ (jn 21))]
 conv=>rhs;rw [or_assoc]
 apply or_congr
 ·simp only [U4 a,g,j,l,jqb,beq_iff_eq,decide_eq_true_eq]
  dsimp [t]
  split <;> split <;> simp only [true_and,imp_iff_not_or] <;> omega
 ·have hh:(if w.x=b.x∧b.y< w.y then w.y else 21)≤21:=by split <;> omega
  simp only [Mz hh,Mz (Nat.le_of_lt a),Mz (jn 21),g,j,l,
   jqb,beq_iff_eq,decide_eq_true_eq]
  dsimp [t]
  split <;> split <;> simp only [true_and,imp_iff_not_or] <;> omega
def O1 {y h:Nat}(a:y<21)(b:h≤21)(l:Nat):
 FQ 21 y l h<2^3528:=by
 apply jy
 intro i hi
 apply Bool.eq_false_iff.mpr
 rw [Ne,WL]
 rintro ⟨k,_,hk,e⟩
 omega
def O2 {x h:Nat}(a:x<21)(b:h≤21)(l:Nat):
 FU 21 x l h<2^3528:=by
 apply jy
 intro i hi
 apply Bool.eq_false_iff.mpr
 rw [Ne,WM]
 rintro ⟨k,_,hk,e⟩
 omega
namespace zp3
variable {s:List Square} {a:Nat} {f g:Square→Nat}
def congr (p:zp3 s a f)(b:∀ w ∈ s,f w=g w):zp3 s a g:=by
 refine ⟨fun w h=>b w h ▸ p.lim w h,?_⟩
 rw [p.eq,BU,BU,List.map_congr_left b]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def half (p:zp3 s a f)(hf:∀ w ∈ s,f w≤2^3526)
  {lo hi:Nat}(d:lo<2^3528)(g:hi<2^3528):
  let r:=A9 3528 s.length
  zp3 s (Np a r ((r<<<3527)-r) (lo*r) (hi*r))
   (fun w=>Np (f w) 1 (2^3527-1) lo hi):=by
 have t:=Nat.two_pow_pos 3526
 have u:2^3527=2^3526*2:=Nat.pow_succ 2 3526
 have v:2^3528=2^3527*2:=Nat.pow_succ 2 3527
 have i:=rep s (show 2^3527-1<2^3528 by omega)
 have left:=p.zR (rep s d)
 have right:=p.zR (rep s g)
 have b (w:Square) (hw:w ∈ s):f w &&& lo≤2^3526:=
  jp ji (hf w hw)
 have c (w:Square) (hw:w ∈ s):f w &&& hi≤2^3526:=
  jp ji (hf w hw)
 have k:=left.scale 2 (fun w hw=>by have:=b w hw;omega)
 have j:=i.add k (fun w hw=>by have:=b w hw;omega)
 have l:=i.add right (fun w hw=>by have:=c w hw;omega)
 have m:=j.guard
 have n:=m.scale (2^3527-1) (by
  intro w _
  have h:((2^3527-1+(f w &&& lo)*2) >>> 3527) &&& 1≤1:=Nat.and_le_right
  exact ju (Nat.mul_le_mul_right _ h) (by rw [ka];omega))
 have e:=((j.bxor n).zR (rep s d)).bor (l.zR (rep s g))
 have q (x:Nat):(x<<<3527)-x=x*(2^3527-1):=by
  rw [jqa,Nat.mul_sub,k1]
 simp only [Np,Bd,q,jqa _ 1,Nat.pow_one,
  jqc (A9 3528 s.length) (2^3527-1)]
 exact e
def n3 {c:Square→Square}{b:Square}
  (p:zp3 s a (fun w=>bit 21 (c w)))
  (f:∀ w ∈ s,(c w).x<21∧(c w).y<21)
  (e:b.x<21)(d:b.y<21):
  let r:=A9 3528 s.length
  zp3 s (LR a r ((r<<<3527)-r) b) (fun w=>attack 21 (c w) b):=by
 have h (w:Square) (hw:w ∈ s):bit 21 (c w)≤2^3526:=by
  obtain ⟨hx,hy⟩:=f w hw
  rw [bit,jqa,ka]
  apply kc (by decide)
  dsimp [AN,ix]
  omega
 have g:=p.half h (O1 d (Nat.le_of_lt e) 0) (O1 d (jn 21) (b.x+1))
 have i:=p.half h (O2 e (Nat.le_of_lt d) 0) (O2 e (jn 21) (b.y+1))
 apply (g.bor i).congr
 intro w hw
 obtain ⟨hx,hy⟩:=f w hw
 simpa only [LR,k1] using kG hx hy e d
end zp3
end Bn.Aw
namespace Bn.Aw
open Bn.DE Bn.AY
def pieces (b a c bits:Nat):Nat:=
 if b≤8 then
 1 ||| (A9 (c+bits) (a-1)<<<(c+(11-b)*bits))
 else A9 (c+bits) a<<<(2*bits)
def NA {step c:Nat}(f:0< step)(d:c<2^step)(a b i:Nat):
  ((A9 step b<<< a)*c).testBit i=true↔
   ∃ k,k< b∧∃ t,c.testBit t=true∧i=a+k*step+t:=by
 have e:(A9 step b<<< a)*c=((c*A9 step b)<<< a):=by
  rw [jqa,jqa];ac_rfl
 rw [e,km,jqb,decide_eq_true_eq,J6 f d]
 constructor
 ·rintro ⟨h,k,hk,t,_,he,ht⟩
  exact ⟨k,hk,t,ht,by omega⟩
 ·rintro ⟨k,hk,t,ht,he⟩
  have g:t< step:=by
   by_cases h:t< step
   ·exact h
   rw [ki (jx d (kc (by decide)
    (show step≤t by omega)))] at ht
   contradiction
  exact ⟨by omega,k,hk,t,g,by omega,ht⟩
def Dr (n b:Nat):Nat:=FL n 9 b-BG 9 b
def Zn {n b c bits d:Nat}(p:b+10≤n)(q:0< c)
  (l:d<2^c)(i:Nat):
  (pieces b (Dr n b) c bits*d).testBit i=true↔
   ∃ k,k<Dr n b∧∃ t,d.testBit t=true∧
    i=k*c+B6 n 9 b (BG 9 b+k)*bits+t:=by
 have hm:d<2^(c+bits):=
  jx l (kc (by decide) (by omega))
 have r:Dr n b=b+9-BG 9 b:=by unfold Dr FL;omega
 unfold pieces
 split
 ·rename_i h
  have g:BG 9 b=0:=by unfold BG;omega
  have f (k:Nat) (hk:k<Dr n b-1):
    B6 n 9 b (BG 9 b+(k+1))=k+(11-b):=by
   simp only [B6,g,beq_iff_eq];split
   ·omega
   ·split <;> omega
  have m:1<2^(c+(11-b)*bits):=k6 (by omega)
  have j:d<2^(c+(11-b)*bits):=
   jx l (kc (by decide) (by omega))
  have e (a:Nat):(1 ||| a<<<(c+(11-b)*bits))*d=
    d ||| ((a<<<(c+(11-b)*bits))*d):=by
   rw [Nat.or_comm,←Nat.shiftLeft_add_eq_or_of_lt m,jh,ka,
    Nat.or_comm d,show (a<<<(c+(11-b)*bits))*d=(a*d)<<<(c+(11-b)*bits)
     by rw [jqa,jqa];ac_rfl,Nat.shiftLeft_add_eq_or_of_lt j]
  rw [e,kl,j1,NA (by omega) hm]
  constructor
  ·rintro (hit|⟨k,hk,t,hit,rfl⟩)
   ·exact ⟨0,by omega,i,hit,by simp [B6,g]⟩
   ·refine ⟨k+1,by omega,t,hit,?_⟩
    rw [f k hk,jJ,jh,jh,ka]
    ac_rfl
  ·rintro ⟨k,hk,t,hit,rfl⟩
   cases k with
   | zero=>exact kr (by simpa [B6,g] using hit)
   | succ k=>
    refine ks ⟨k,by omega,t,hit,?_⟩
    rw [f k (by omega),jJ,Nat.succ_mul,jh]
    ac_rfl
 ·rename_i h
  have f (k:Nat) (hk:k<Dr n b):
    B6 n 9 b (BG 9 b+k)=k+2:=by
   unfold BG at*
   simp only [B6,beq_iff_eq];split
   ·omega
   ·split <;> omega
  rw [NA (by omega) hm]
  apply exists_congr
  intro k
  by_cases hk:k<Dr n b
  ·simp only [f k hk,jh,jJ]
   rw [Nat.add_comm (2*bits),Nat.add_assoc]
  ·simp [hk]
def je {n b:Nat}(a:b+10≤n)(i:Nat):
 (pieces b (Dr n b) 3528 8).testBit i=true↔
  ∃ k,k<Dr n b∧i=k*3528+B6 n 9 b (BG 9 b+k)*8:=by
 simpa [kj] using
 Zn (bits:=8) a (show 0<3528 by decide)
  (show 1<2^3528 from k6 (by decide)) i
def H7 (n:Nat)(b:Square):Nat:=
 pieces b.x (Dr n b.x) (3528*Dr n b.y) 168*pieces b.y (Dr n b.y) 3528 8
def ZU {n:Nat}{b:Square}(g:b.x+10≤n)(a:b.y+10≤n)(i:Nat):
  (H7 n b).testBit i=true↔
   ∃ k,k<(B8 n 9 b).length∧∃ hk:k<(B8 n 9 b).length,
   i=3528*k+8*ix 21 (AG n 9 b (B8 n 9 b)[k]):=by
 let c:=Dr n b.y
 let r:=Dr n b.x
 let s:=B8 n 9 b
 have l:0< c:=by unfold c Dr FL BG;omega
 have h:pieces b.y c 3528 8<2^(3528*c):=by
  apply jy
  intro j m
  apply Bool.eq_false_iff.mpr
  rw [Ne,je a]
  rintro ⟨k,hk,he⟩
  have p:B6 n 9 b.y (BG 9 b.y+k)<21:=Ak n 9 _ _
  change k< c at hk
  omega
 have f:s.length=c*r:=DS _ _ _ _
 unfold H7
 rw [Zn g (by omega) h]
 constructor
 ·rintro ⟨x,hx,t,hit,rfl⟩
  obtain ⟨y,d,rfl⟩:=(je a t).mp hit
  have hp:c*x+y< s.length:=f.symm ▸ BK hx d
  refine ⟨_,hp,hp,?_⟩
  have e:(B8 n 9 b)[c*x+y]'hp=⟨BG 9 b.x+x,BG 9 b.y+y⟩:=
   JX (BG 9 b.x) (BG 9 b.y) hx d
  rw [e]
  simp only [ix,AG]
  rw [show x*(3528*c)=3528*(c*x) by ac_rfl]
  omega
 ·rintro ⟨k,hk,_,rfl⟩
  change k< s.length at hk
  rw [f] at hk
  obtain ⟨x,y,hx,d,rfl⟩:=F6 hk
  refine ⟨x,hx,y*3528+B6 n 9 b.y (BG 9 b.y+y)*8,(je a _).mpr ⟨y,d,rfl⟩,?_⟩
  have hp:c*x+y< s.length:=f.symm ▸ BK hx d
  have e:(B8 n 9 b)[c*x+y]'hp=⟨BG 9 b.x+x,BG 9 b.y+y⟩:=
   JX (BG 9 b.x) (BG 9 b.y) hx d
  rw [e]
  simp only [ix,AG]
  rw [show x*(3528*c)=3528*(c*x) by ac_rfl]
  omega
def pQ {n:Nat}(b w:Square):
 8*ix 21 (AG n 9 b w)<3528:=by
 have a:B6 n 9 b.x w.x<21:=Ak n 9 _ _
 have c:B6 n 9 b.y w.y<21:=Ak n 9 _ _
 dsimp [ix,AG]
 omega
def N8 {n:Nat}{b:Square}(c:b.x+10≤n)(a:b.y+10≤n):
  zp3 (B8 n 9 b) (H7 n b) (fun w=>bit 21 (AG n 9 b w)):=by
 apply zp3.Zj
 ·intro w _
  exact (GO 21 _ (Ak n 9 b.x w.x) (Ak n 9 b.y w.y)).1
 intro k t d
 apply Bool.eq_iff_iff.mpr
 rw [ZU c a]
 split
 ·rename_i hk
  rw [bit,jqa,ka,Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  ·rintro ⟨j,hj,_,he⟩
   have:=pQ (n:=n) b (B8 n 9 b)[j]
   have e:j=k:=by omega
   subst j
   unfold AN
   omega
  ·intro h
   exact ⟨k,hk,hk,by rw [←h];rfl⟩
 ·rename_i hk
  constructor
  ·rintro ⟨j,hj,_,he⟩
   have:=pQ (n:=n) b (B8 n 9 b)[j]
   omega
  ·simp
def Q5 (a:Bool)(d e:Nat):Prop:=
 e<2^3528∧∀ t,t<3528→e.testBit t=true→if a then t+d<3528 else d≤t
def zp3.route {s:List Square}{a d e:Nat}{rev:Bool}{f:Square→Nat}
  (p:zp3 s a f)(h:Q5 rev d e):
  zp3 s (zpb rev d (e*A9 3528 s.length) a) (fun w=>zpb rev d e (f w)):=by
 apply zp3.Zj (fun _ _=>jj _ h.1)
 intro k t b
 have q:=zp3.rep s h.1
 simp only [zpb,kh,p.Q8 _ _ b,q.Q8 _ _ b]
 split
 ·by_cases c:e.testBit t=true
  ·have g:=h.2 t b c
   cases rev with
   | false=>
    change d≤t at g
    simp only [shift,j0,if_false,km]
    rw [show 3528*k+t-d=3528*k+(t-d) by omega,p.Q8 _ _ (by omega)]
    simp [show 3528*k+t≥d by omega, *]
   | true=>
    change t+d<3528 at g
    simp only [shift,if_true,Nat.testBit_shiftRight]
    rw [show d+(3528*k+t)=3528*k+(d+t) by omega,p.Q8 _ _ (by omega)]
    simp [*]
  ·simp [Bool.eq_false_iff.mpr c]
 ·simp
private def jU (t:Nat)(a:t<3528):
 (z01 21).testBit t=true↔t%8=0:=by
 unfold z01 AN
 rw [Eb (by decide)]
 constructor
 ·rintro ⟨k,h,h'⟩;omega
 ·intro h;exact ⟨t/8,by omega,by omega⟩
private def Wq {e t:Nat}(a:t<3528)
 (b:e.testBit t=true→t%8=0)
 (h:(z01 21 ^^^ e).testBit t=true):t%8=0∧e.testBit t≠true:=by
 rw [Nat.testBit_xor] at h
 have c:=jU t a
 cases hh:e.testBit t <;> cases hl:(z01 21).testBit t <;> simp_all
def nF:Q5 false 8 (z01 21 ^^^ FQ 21 0 0 21):=by
 refine ⟨ko (DH 21).1 (O1 (by decide) (by decide) _),?_⟩
 intro t a h
 have e:=U4 (show 0<21 by decide) 0 21 t
 obtain ⟨hm,b⟩:=Wq a (fun hh=>(e.mp hh).1) h
 change 8≤t
 by_contra h;exact b (e.mpr (by omega))
def nC:Q5 true 8 (z01 21 ^^^ FQ 21 20 0 21):=by
 refine ⟨ko (DH 21).1 (O1 (by decide) (by decide) _),?_⟩
 intro t a h
 have e:=U4 (show 20<21 by decide) 0 21 t
 obtain ⟨hm,b⟩:=Wq a (fun hh=>(e.mp hh).1) h
 change t+8<3528
 by_contra h;exact b (e.mpr (by omega))
def nD:Q5 false 168 (z01 21 ^^^ FU 21 0 0 21):=by
 refine ⟨ko (DH 21).1 (O2 (by decide) (by decide) _),?_⟩
 intro t a h
 have e:=Mz (jn 21) 0 0 t
 obtain ⟨hm,b⟩:=Wq a (fun hh=>(e.mp hh).1) h
 change 168≤t
 by_contra h;exact b (e.mpr (by omega))
def n9:Q5 true 168 (z01 21 ^^^ FU 21 20 0 21):=by
 refine ⟨ko (DH 21).1 (O2 (by decide) (by decide) _),?_⟩
 intro t a h
 have e:=Mz (jn 21) 20 0 t
 obtain ⟨hm,b⟩:=Wq a (fun hh=>(e.mp hh).1) h
 change t+168<3528
 by_contra h;exact b (e.mpr (by omega))
def TN (n:Nat)(b:Square):Nat:=
 let r:=A9 3528 (B8 n 9 b).length
 z01 21*r ^^^ (H7 n b ||| (bit 21 (AG n 9 b b)*r))
def TP {n:Nat}{b:Square}(c:b.x+10≤n)(a:b.y+10≤n):
 zp3 (B8 n 9 b) (TN n b) (Qv n 9 b):=
 (zp3.rep _ (DH 21).1).bxor ((N8 c a).bor
 (zp3.rep _ (GO 21 (AG n 9 b b) (Ak n 9 b.x b.x)
  (Ak n 9 b.y b.y)).1))
def MY {n d e:Nat}{b:Square}{a:Bool}
 (f:b.x+10≤n)(c:b.y+10≤n)(h:Q5 a (8*d) (z01 21 ^^^ e)):
 zpb a (8*d) ((z01 21 ^^^ e)*A9 3528 (B8 n 9 b).length) (TN n b)=
  BU 3528 (K4 n 9 b a d e) (B8 n 9 b):=
 ((TP f c).route h).eq
def Gt (a x y rows width:Nat):Nat:=
 (A9 (3528*a) rows*A9 3528 width)<<<(3528*(a*x+y))
def zp7 (a x0 y0 rep:Nat)(u:Square):Nat:=
 rep ^^^ Gt a (u.x-1-x0) (u.y-1-y0) (u.x+2-(u.x-1)) (u.y+2-(u.y-1))
def jw {a width:Nat}(d:0< a)(f:width≤ a)
  (x y rows i:Nat):(Gt a x y rows width).testBit i=true↔
  ∃ u,u< rows∧∃ v,v< width∧i=3528*(a*(x+u)+(y+v)):=by
 have b:A9 3528 width<2^(3528*a):=by
  apply jy
  intro j g
  apply Bool.eq_false_iff.mpr
  rw [Ne,Eb (by decide)]
  rintro ⟨k,hk,e⟩
  omega
 have c:Gt a x y rows width=
   (A9 (3528*a) rows<<<(3528*(a*x+y)))*A9 3528 width:=by
  rw [Gt,jqa,jqa]
  ac_rfl
 rw [c,NA (by omega) b]
 constructor
 ·rintro ⟨u,hu,t,ht,e⟩
  obtain ⟨v,hv,rfl⟩:=(Eb (by decide)).mp ht
  refine ⟨u,hu,v,hv,?_⟩
  rw [jJ a x u,show u*(3528*a)=3528*(a*u) by ac_rfl] at*
  omega
 ·rintro ⟨u,hu,v,hv,e⟩
  refine ⟨u,hu,v*3528,(Eb (by decide)).mpr ⟨v,hv,rfl⟩,?_⟩
  rw [jJ a x u] at e
  rw [show u*(3528*a)=3528*(a*u) by ac_rfl]
  omega
def Qo (x y rows width:Nat)(w:Square):Nat:=
 if x≤ w.x∧w.x<x+rows∧y≤ w.y∧w.y<y+width then 1 else 0
def WB {x y R C rows width:Nat}(b:0<C)(g:x+rows≤R)
  (l:y+width≤C)(x0 y0:Nat):
  zp3 (D6 R C x0 y0) (Gt C x y rows width)
   (Qo (x0+x) (y0+y) rows width):=by
 apply zp3.Zj
 ·intro w _
  unfold Qo
  split
  ·exact k6 (by decide)
  ·exact Nat.two_pow_pos _
 intro k t m
 apply Bool.eq_iff_iff.mpr
 rw [jw b (by omega)]
 split
 ·rename_i hk
  have c:=hk
  rw [DS] at c
  obtain ⟨i,j,hi,d,rfl⟩:=F6 c
  rw [JX _ _ hi d]
  simp only [Qo]
  have a (u v:Nat) (hu:u< rows) (hv:v< width)
    (he:3528*(C*i+j)+t=3528*(C*(x+u)+(y+v))):
    t=0∧i=x+u∧j=y+v:=by
   have h:C*i+j=C*(x+u)+(y+v):=by omega
   have e:=congrArg (fun z=>z%C) h
   simp only [Nat.mul_add_mod,jH d,jH (show y+v<C by omega)] at e
   have f:C*i=C*(x+u):=by omega
   exact ⟨by omega,Nat.eq_of_mul_eq_mul_left b f,e⟩
  split
  ·rw [kj]
   constructor
   ·rintro ⟨u,hu,v,hv,he⟩;exact (a u v hu hv he).1
   ·intro he
    exact ⟨i-x,by omega,j-y,by omega,by rw [show x+(i-x)=i by omega,show y+(j-y)=j by omega];omega⟩
  ·constructor
   ·rintro ⟨u,hu,v,hv,he⟩
    obtain ⟨_,rfl,rfl⟩:=a u v hu hv he
    omega
   ·simp
 ·rename_i hk
  rw [DS] at hk
  constructor
  ·rintro ⟨u,hu,v,hv,he⟩
   have:=BK (show x+u<R by omega) (show y+v<C by omega)
   omega
  ·simp
def qP (s:List Square):
 zp3 s (A9 3528 s.length) (fun _=>1):=by
 simpa using zp3.rep s (show 1<2^3528 from k6 (by decide))
def V6 {n:Nat}{b:Square}(e:b.x+10≤n)(a:b.y+10≤n)
  {u:Square}(c:b.x≤ u.x+1∧u.x≤b.x+1)(d:b.y≤ u.y+1∧u.y≤b.y+1):
  let s:=B8 n 9 b
  zp3 s (zp7 (Dr n b.y) (BG 9 b.x) (BG 9 b.y)
   (A9 3528 s.length) u) (fun w=>if sep w u then 1 else 0):=by
 have h (b u:Nat) (hb:b+10≤n) (hu:b≤ u+1∧u≤b+1):
   0<Dr n b∧BG 9 b≤ u-1∧u-1-BG 9 b+(u+2-(u-1))≤Dr n b:=by
  unfold Dr FL BG
  omega
 obtain ⟨_,g,c⟩:=h b.x u.x e c
 obtain ⟨f,i,d⟩:=h b.y u.y a d
 have p:=WB f c d (BG 9 b.x) (BG 9 b.y)
 apply ((qP _).bxor p).congr
 intro w _
 simp only [Qo,sep,j1,decide_eq_true_eq]
 split <;> split <;> first | rfl | omega
def zp3.mask {s:List Square}{x:Nat}{p:Square→Prop} [DecidablePred p]
 (h:zp3 s x (fun w=>if p w then 1 else 0)) {v:Nat} (hv:v<2^3528):
 zp3 s (x*v) (fun w=>if p w then v else 0):=by
 apply (h.scale v (by intro w _;split <;> simp [hv,Nat.two_pow_pos])).congr
 intro w _
 split <;> simp
def RU (rows a:Nat)(b:List (Int×Nat)→Nat):
 List (Int×Int)→List (Int×Nat)→Nat
 | [],acc=>b acc
 | (dx,dy)::more,acc=>
 AQ (Gt a (-dx).toNat (-dy).toNat
  (rows-dx.natAbs) (a-dy.natAbs)*z01 21) fun inside=>
 RU rows a b more ((-((a:Int)*dx+dy)*3528,inside)::acc)
private def uq {r c:Nat}(hr:0< r)(d:0< c)(x0 y0:Nat)
  {dx dy:Int}(b:(dx,dy) ∈ Gp):
  Gt c (-dx).toNat (-dy).toNat (r-dx.natAbs) (c-dy.natAbs)*z01 21=
   BU 3528 (R4 441 r c x0 y0 (dx,dy)) (D6 r c x0 y0):=by
 have h:-1≤dx∧dx≤1∧-1≤dy∧dy≤1:=by
  simp only [Gp,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at b
  rcases b with h|h|h|h|h|h|h|h <;> omega
 have e:(-dx).toNat+(r-dx.natAbs)≤ r:=by omega
 have f:(-dy).toNat+(c-dy.natAbs)≤ c:=by omega
 have a:=WB d e f x0 y0
 have g:=a.scale (z01 21) (by
  intro w _
  unfold Qo
  split
  ·rw [ka]
   exact (DH 21).1
  ·rw [Nat.zero_mul];exact Nat.two_pow_pos _)
 apply (g.congr _).eq
 intro w k
 obtain ⟨i,hi,h⟩:=List.mem_flatMap.mp k
 obtain ⟨j,l,rfl⟩:=List.mem_map.mp h
 rw [List.mem_range] at hi l
 simp only [Qo,R4,decide_eq_true_eq]
 split <;> split
 ·rw [ka];rfl
 ·omega
 ·omega
 ·rw [Nat.zero_mul]
def ZQ {r c:Nat}(hr:0< r)(f:0< c)(x0 y0:Nat)
 (e:List (Int×Nat)→Nat)(a:List (Int×Int))
 (g:∀ d ∈ a,d ∈ Gp)(b:List (Int×Nat)):
 RU r c e a b=
  e ((a.map (JT 441 r c x0 y0)).reverse++b):=by
 induction a generalizing b with
 | nil=>rfl
 | cons d tail ih=>
 obtain ⟨dx,dy⟩:=d
 obtain ⟨h,i⟩:=List.forall_mem_cons.mp g
 simp only [RU,Bd,uq hr f x0 y0 h,ih i,List.map_cons,
  List.reverse_cons,List.append_assoc,List.singleton_append]
 rfl
def RV (n:Nat)(b:Square):Nat:=
 zp7 (Dr n b.y) (BG 9 b.x) (BG 9 b.y)
 (A9 3528 (B8 n 9 b).length) b*z01 21
def QW {n:Nat}{b:Square}(c:b.x+10≤n)(a:b.y+10≤n):
 zp3 (B8 n 9 b) (RV n b) (LI 21 b):=
 (V6 c a (u:=b) (by omega) (by omega)).mask (DH 21).1
def M8 {n:Nat}{b:Square}(c:b.x+10≤n)(a:b.y+10≤n)(u:Square):
 let r:=A9 3528 (B8 n 9 b).length
 zp3 (B8 n 9 b) (LR (H7 n b) r ((r<<<3527)-r) (AG n 9 b u))
  (fun w=>attack 21 (AG n 9 b w) (AG n 9 b u)):=
 (N8 c a).n3 (b:=AG n 9 b u)
  (fun w _=>⟨Ak n 9 b.x w.x,Ak n 9 b.y w.y⟩)
  (Ak n 9 b.x u.x) (Ak n 9 b.y u.y)
def X0 {n:Nat}{b:Square}(c:b.x+10≤n)(a:b.y+10≤n):
 let r:=A9 3528 (B8 n 9 b).length
 let check:=LR (H7 n b) r ((r<<<3527)-r) (AG n 9 b b)
 RV n b &&& TN n b &&& (z01 21*r ^^^ check) &&& (z02 n 9 b*r)=
  BU 3528 (Tk n 9 b) (B8 n 9 b):=
 ((((QW c a).zR (TP c a)).zR
  ((zp3.rep _ (DH 21).1).bxor (M8 c a b))).zR
  (zp3.rep _ (GW n 9 b).1)).eq
def lW (n rows a x0 y0:Nat)(b:Square):
  let vN:=D6 rows a x0 y0
  let steps:=(Gp.map (JT 441 rows a x0 y0)).reverse
  O7 n 9 b vN (Mx n 9 b vN steps):=by
 let c:=9
 let R:=2*c+3
 let m:=R*R
 let vN:=D6 rows a x0 y0
 let steps:=(Gp.map (JT m rows a x0 y0)).reverse
 have p:∀ r ∈ steps,∃ d ∈ Gp,r=JT m rows a x0 y0 d:=by
  intro r hr
  obtain ⟨d,z,rfl⟩:=List.mem_map.mp (List.mem_reverse.mp hr)
  exact ⟨d,z,rfl⟩
 have f:=Xb n c b vN steps (by
  intro r hr
  obtain ⟨d,_,rfl⟩:=p r hr
  exact Xd _ _ _ _ _ d)
 change O7 n c b vN (Mx n c b vN steps)
 intro q hp
 have s:=Me f hp
 refine ⟨⟨(Ov f.hall f.room f.keep s).1,
  fun i hi=>(O8 f.hall f.room f.keep s i hi).1⟩,?_⟩
 intro k i t g hi A hf B
 have hr:AH (Mx n c b vN steps).room (m*k+i)=1:=by
  have hm:0< m:=Nat.mul_pos (by omega) (by omega)
  have u:=GW n c b
  exact ((Jm vN.length hm u).2 k i g hi).trans
   ((Bc u hi).mp hf)
 obtain ⟨_,_,j,_,e,C,D⟩:=Ve f hp (BK g hi) A hr B
 obtain ⟨l,v,x,y,rfl,h⟩:=Xc p g hi D
 refine ⟨l,v,x,y,?_,C,h⟩
 have E:=(DQ (fun w _=>Oa R b w)).2 l v x y
 rw [E,LI] at e
 split at e
 ·assumption
 ·simp [AH] at e
def Nm (n:Nat)(b:Square)(rep a all c:Nat)
 (d:List vT→Nat→Nat→Nat):
 List Square→List vT→Nat→Nat→Nat
 | [],acc,offered,captures=>d acc offered captures
 | u::more,acc,offered,captures=>
 let f:=zp0 n u
 let e:=AG n 9 b u
 let v:=AO n f u
 let inputs:=(B8 n 9 b).map fun w=>
  if BT 9 b w && sep w u then some (AO n f w,v) else none
 AQ (zp7 (Dr n b.y) (BG 9 b.x) (BG 9 b.y) rep u) fun far=>
 AQ (far*z02 n 9 b &&& (all ^^^ LR c rep a e)) fun legal=>
 AQ (offered ||| legal) fun offered=>
 AQ (captures ||| (far*bit 21 e)) fun captures=>
 let g:=⟨u,legal,(B3 n u:Int)-B3 n b,inputs,f.sw,f.fx,f.fy⟩
 Nm n b rep a all c d more (g::acc) offered captures
private def bU {n:Nat}{b u:Square}(d:b.x+10≤n)(a:b.y+10≤n)
  (g:u ∈ zp1 n b):
  let s:=B8 n 9 b
  let r:=A9 3528 s.length
  let mask:=zp7 (Dr n b.y) (BG 9 b.x) (BG 9 b.y) r u
  let e:=AG n 9 b u
  mask*z02 n 9 b &&& (z01 21*r ^^^ LR (H7 n b) r ((r<<<3527)-r) e)=
   BU 3528 (Lc n 9 b u) s∧
  mask*bit 21 e=BU 3528 (Gz n 9 b u) s:=by
 have i:=((Jq n b u).mp g).2
 simp only [A8,OMA.S_oeis_a225552.KAdj,abs_le] at i
 have f:=V6 d a (u:=u) (by omega) (by omega)
 have h:=(f.mask (GW n 9 b).1).zR
  ((zp3.rep _ (DH 21).1).bxor (M8 d a u))
 have j:=f.mask (GO 21 (AG n 9 b u) (Ak n 9 b.x u.x)
  (Ak n 9 b.y u.y)).1
 constructor
 ·apply (h.congr _).eq
  intro w c
  cases he:sep w u <;> simp [Lc,(F9 c).2.2,he]
 ·apply (j.congr _).eq
  intro w c
  simp [Gz,(F9 c).2.2]
def Xp {n:Nat}{b:Square}(f:b.x+10≤n)(e:b.y+10≤n)
 (d:List vT→Nat→Nat→Nat)(us:List Square)
 (g:∀ u ∈ us,u ∈ zp1 n b)(c:List vT)(off cap:Nat):
 let s:=B8 n 9 b
 let r:=A9 3528 s.length
 Nm n b r ((r<<<3527)-r) (z01 21*r) (H7 n b) d us c off cap=
  d ((us.map (Lg n 9 b s)).reverse++c)
  (us.foldl (fun a u=>a ||| (Lg n 9 b s u).legal) off)
  (us.foldl (fun a u=>a ||| BU 3528 (Gz n 9 b u) s) cap):=by
 induction us generalizing c off cap with
 | nil=>rfl
 | cons u us ih=>
 obtain ⟨h,i⟩:=List.forall_mem_cons.mp g
 obtain ⟨j,k⟩:=bU f e h
 simp only [Nm,Bd,j,k,ih i,List.map_cons,
  List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons]
 rfl
def kV {n:Nat}{b:Square}(c:b.x+10≤n)(a:b.y+10≤n):
  let s:=B8 n 9 b
  let r:=A9 3528 s.length
  (H7 n b ||| (bit 21 (AG n 9 b b)*r)) ||| (z01 21*r ^^^ z02 n 9 b*r)=
   BU 3528 (RP n 9 b) s:=by
 have h:=((N8 c a).bor
  (zp3.rep _ (GO 21 (AG n 9 b b) (Ak n 9 b.x b.x)
   (Ak n 9 b.y b.y)).1)).bor
  ((zp3.rep _ (DH 21).1).bxor (zp3.rep _ (GW n 9 b).1))
 apply (h.congr _).eq
 intro w d
 simp [RP,(F9 d).2.2]
def Vz (n:Nat)(b:Square)(e:vh→x7→Nat):Nat:=
 let rows:=Dr n b.x
 let d:=Dr n b.y
 let a:=z01 21
 let f:=AG n 9 b b
 AQ (A9 3528 (d*rows)) fun rep=>
 AQ ((rep<<<3527)-rep) fun fence=>
 AQ (a*rep) fun all=>
 AQ (z02 n 9 b*rep) fun room=>
 AQ (H7 n b) fun marks=>
 AQ (LR marks rep fence f) fun check=>
 AQ (marks ||| (bit 21 f*rep)) fun kings=>
 AQ (all ^^^ kings) fun free=>
 AQ (zp7 d (BG 9 b.x) (BG 9 b.y) rep b*a) fun valid=>
 AQ (valid &&& free &&& (all ^^^ check) &&& room) fun keep=>
 let c:=fun rev bits edge=>zpb rev bits ((a ^^^ edge)*rep) free
 AQ (c false 8 (FQ 21 0 0 21)) fun zj=>
 AQ (c true 8 (FQ 21 20 0 21)) fun negY=>
 AQ (c false 168 (FU 21 0 0 21)) fun zX=>
 AQ (c true 168 (FU 21 20 0 21)) fun zW=>
 RU rows d (fun steps=>
 let white:=(⟨21,all,room,valid*bad,keep,steps,zj,negY,zX,zW⟩:vh)
 Nm n b rep fence all marks (fun xB offered captures=>
  AQ ((kings ||| (all ^^^ room)) ||| captures) fun invalid=>
  AQ (all ^^^ offered) fun yD=>
  AQ (invalid ||| (yD &&& (all ^^^ check))) fun reject=>
  AQ (yD &&& check &&& (all ^^^ invalid)) fun mate=>
  e white ⟨21,3528,rep,all,reject,mate,max 4 (48-B3 n b),xB⟩)
  (zp1 n b) [] 0 0) Gp []
set_option maxHeartbeats 1500000 in
def W0 {n:Nat}{b:Square}(c:b.x+10≤n)(a:b.y+10≤n):
 let s:=B8 n 9 b
 ∃ w,O7 n 9 b s w∧∀ use,Vz n b use=use w (DB n 9 b s):=by
 refine ⟨_,lW n (Dr n b.x) (Dr n b.y) (BG 9 b.x) (BG 9 b.y) b,?_⟩
 intro use
 have hr:0<Dr n b.x:=by unfold Dr FL BG;omega
 have m:0<Dr n b.y:=by unfold Dr FL BG;omega
 have p:(B8 n 9 b).length=Dr n b.y*Dr n b.x:=DS _ _ _ _
 have f:=X0 c a
 have g:=(QW c a).eq
 have i:=MY c a (d:=1) nF
 have j:=MY c a (d:=1) nC
 have k:=MY c a (d:=21) nD
 have l:=MY c a (d:=21) n9
 dsimp only [RV,TN] at f g i j k l
 simp only [Vz,Bd,←p]
 rw [ZQ hr m (BG 9 b.x) (BG 9 b.y) _ _ (fun _ h=>h)]
 simp only [f]
 simp only [g,i,j,k,l]
 have e (use:List vT→Nat→Nat→Nat):=
 Xp c a use (zp1 n b) (fun _ h=>h) [] 0 0
 simp only [e,kV c a,(M8 c a b).eq]
 simp only [DB,List.append_nil,Je,
 jqc (A9 3528 (B8 n 9 b).length) (z01 21)]
 rfl
end Bn.Aw
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552
def k5 {n c:Nat}{b w:Square}(a:WQ n w)
  (hr:BT c b w=true):w ∈ B8 n c b:=by
 simp only [BT,decide_eq_true_eq,max_lt_iff] at hr
 unfold WQ at a
 refine List.mem_flatMap.mpr ⟨w.x-BG c b.x,List.mem_range.mpr ?_,
  List.mem_map.mpr ⟨w.y-BG c b.y,List.mem_range.mpr ?_,?_⟩⟩
 ·unfold FL BG;omega
 ·unfold FL BG;omega
 ·unfold BG
  rw [Nat.add_sub_of_le (show b.x+1-c≤ w.x by omega),
   Nat.add_sub_of_le (show b.y+1-c≤ w.y by omega)]
def KG (n:Nat)(b:Square):Nat:=
 if b.y=0 then BU 3528 (fun w=>F3 9 w b) (B8 n 9 b) else
 z01 21*DG*A9 3528 (Dr n b.y*Dr n b.x)
end Bn.AY
namespace Bn.Aw
open Bn.DE Bn.AY
abbrev Uq:=List (Nat×Nat)
def VO (r bits f a:Nat):Uq:=
 let d:=if a=0 then r-1 else if a=1 then r else 1
 let b:Uq:=
 if a=0 then (jqd (2*r-1)).map fun i=>
  (((i+1-r)*r+min i (r-1)),min (i+1) (2*r-1-i))
 else (jqd r).map fun i=>(if a=1 then i else r*i,r)
 let g:Uq×Uq:=([],b)
 let c:=([16,8,4,2,1]:List Nat).foldl (fun pair k=>
 let mask:=pair.2.foldl (fun x j=>
  x ||| (A9 (bits*d) (j.2-k)<<<(bits*j.1))) 0
 let next:=pair.2.flatMap fun j=>
  let z:=j.2-k
  if z=0 then [j] else
  [(j.1,z),(j.1+d*z,k-z),(j.1+d*k,z)]
 let e:=A9 (bits*r*r) f
 let h:=mask*((1<<< bits)-1)*e
 ((bits*d*k,h)::pair.1,next)) g
 c.1.reverse
def Y5 (s:Uq)(x:Nat):Nat:=
 s.foldl (fun v j=>
 let a:=(v ^^^ (v >>> j.1)) &&& j.2
 v ^^^ a ^^^ (a<<< j.1)) x
def Xo (k:Nat):Uq:=
 VO 17 3528 1 k++VO 21 8 289 k
def bZ (s x y:Uq)(f:vT)(a:Nat):Nat:=
 let z:=if f.sw then Y5 s a else a
 let z:=if f.fx then Y5 x z else z
 if f.fy then Y5 y z else z
structure yT where
 fixed:Nat
 moved:Nat
 tail:Nat
def UE (first up:Bool):yT:=
 let c:=if first then G9 21 else KV 21
 let d:=c 0 1 ||| c 20 21
 let a:=if up then c 1 2 else c 19 20
 let b:=if up then c 2 20 else c 1 19
 let tail:=if up then c 19 20 else c 1 2
 let zp5:=A9 3528 289*bad
 ⟨(d ||| a)*zp5,b*zp5,tail*zp5⟩
structure BulkKit where
 tr:Uq
 fx:Uq
 fy:Uq
 ux:yT
 dx:yT
 uy:yT
 dy:yT
 rim:Nat
def Ou:BulkKit:=
 ⟨Xo 0,Xo 1,Xo 2,
 UE true true,UE true false,UE false true,UE false false,
 Gt 17 1 1 15 15*z01 21⟩
def Vw (n:Nat)(b:Square)(x:Nat):Nat:=
 let rows:=Dr n b.x
 let a:=Dr n b.y
 let raw:=if a=17 then x else Dv (3528*17)
  ((jqd rows).map fun i=>slice x (441*a*i) (441*a))
 raw<<<(3528*(17*(8-b.x)+(8-b.y)))
def Y8 (x:Nat):Nat:=
 x ||| (DZ (Bj (441*289)) 0 x*DG)
def tJ {α:Type}(n:Nat)(b:Square)(l:vh→x7→ α):α:=
 let rows:=Dr n b.x
 let e:=Dr n b.y
 let rep:=A9 3528 (e*rows)
 let k:=(rep<<<3527)-rep
 let c:=z01 21
 let all:=c*rep
 let h:=H7 n b
 let room:=z02 n 9 b
 let m:=AG n 9 b b
 let rays:=LR h rep k
 let far:=zp7 e (BG 9 b.x) (BG 9 b.y) rep
 let check:=rays m
 let i:=all ^^^ (h ||| (bit 21 m*rep))
 let j:=far b*c
 let keep:=j &&& i &&& (all ^^^ check) &&& (room*rep)
 let d:=fun rev bits edge=>zpb rev bits ((c ^^^ edge)*rep) i
 let steps:=Gp.map fun (dx,dy)=>
  (-((e:Int)*dx+dy)*3528,
   Gt e (-dx).toNat (-dy).toNat (rows-dx.natAbs) (e-dy.natAbs)*c)
 let white:vh:=
  ⟨21,all,room*rep,j*bad,keep,steps.reverse,
   d false 8 (FQ 21 0 0 21),d true 8 (FQ 21 20 0 21),
   d false 168 (FU 21 0 0 21),d true 168 (FU 21 20 0 21)⟩
 let (xB,offered,invalid):=(zp1 n b).foldl (fun a u=>
  let f:=zp0 n u
  let p:=AG n 9 b u
  let g:=far u
  let legal:=g*room &&& (all ^^^ rays p)
  let r:vT:=⟨u,legal,(B3 n u:Int)-B3 n b,[],f.sw,f.fx,f.fy⟩
  (r::a.1,a.2.1 ||| legal,a.2.2 ||| (g*bit 21 p)))
  (([],0,all ^^^ (i &&& (room*rep))):List vT×Nat×Nat)
 let q:=all ^^^ offered
 let reject:=invalid ||| (q &&& (all ^^^ check))
 let mate:=q &&& check &&& (all ^^^ invalid)
 l white ⟨21,3528,rep,all,reject,mate,max 4 (48-B3 n b),xB⟩
def Yv (x a:Nat):Nat:=
 x &&& (((x &&& a) >>> 7)*bad)
def j7 (u v:yT)(n a b bits c e:Nat):Nat→Nat:=
 if a=b then id else
 let up:=decide (a<b)
 let z:=if up then u else v
 let tail:=(z.tail &&& e)<<<7
 let d:=if up then decide (a+10<n-1) else decide (11≤a)
 fun raw=>
  let p:=(raw &&& z.fixed) ||| (shift (!up) bits raw &&& z.moved)
  if d then p+Yv (raw+c-p) tail else p
def qW (n:Nat)(b:Square)(e a g:Nat)(r:vT):
 (Square→Nat)→Nat→Nat:=
 let legal:=g &&& r.legal
 let f:=if r.delta<0 then a-legal*r.delta.natAbs else a+legal*r.delta.natAbs
 let tag:=legal<<<7
 let y:=j7 Ou.uy Ou.dy n b.y r.u.y 8 a e
 let x:=j7 Ou.ux Ou.dx n b.x r.u.x 168 a e
 let d:=(((r.u.x:Int)-b.x)*17+((r.u.y:Int)-b.y))*3528
 fun get best=>
 let raw:=get r.u
 let z:=bZ Ou.tr Ou.fx Ou.fy r (if raw=0 then Y8 0 else raw)
 let c:=Fv n b (EO d z)
 best+Yv (x (y c)+f-best) tag
def k7 (c d:Nat)(e:Int)(zpb:Nat)(b a:Nat):Nat:=
 let w:=if e<0 then a >>> (-e).toNat else (a<<< e.toNat) &&& d
 b-Yv (b+c-w) zpb
def Yw (c e:Nat)(g:Int)(b:Nat):Nat→Nat→Nat:=
 let f:=([1,2,4,8,16]:List Nat).foldl (fun s d=>
 let t:=g*d
 ((t,s.2<<<7)::s.1,s.2 &&& EO t s.2)) (([],b):List (Int×Nat)×Nat)
 let steps:=f.1.reverse
 let zpb:=b<<<7
 fun best post=>
 let a:=steps.foldl (fun v r=>k7 c e r.1 r.2 v v) post
 k7 c e g zpb best a
def uW (n:Nat)(b:Square):Nat×(Nat→(Square→Nat)→Nat):=
 tJ n b fun w g=>
 let e:=Fv n b Ou.rim
 let i:=e &&& w.keep
 let a:=w.all
 let c:=a<<<7
 let j:=a*bad
 let t:=e &&& w.y8 &&& (a ^^^ g.reject)
 let y:=(a ^^^ t)*DG
 let mate:=g.mate &&& t
 let xB:=g.xB.map (qW n b a c t)
 let u:=w.yW.map (fun (s,d)=>(s,d<<<7))
 let rays:=[Yw c j 8 w.zj,Yw c j (-8) w.negY,
     Yw c j 168 w.zX,Yw c j (-168) w.zW]
 let x:=KG n b-a
 let k:=a*246
 let l:=Y8 0 ^^^ Vw n b (a*DG)
 (Vw n b i,fun h get=>
  let q:=xB.foldl (fun v f=>f get v) (y ||| (mate*max 4 (48-h)))
  let king:=u.foldl (fun v r=>k7 c j r.1 r.2 v q) x
  let raw:=rays.foldl (fun v f=>f v q) king+a
  let zp8:=raw+Yv (a*(128+max 5 (49-h))- raw) c
  let m:=i &&& ((k-zp8) >>> 7)
  let p:=(zp8 &&& (m*bad)) ||| ((a ^^^ m)*DG)
  l ||| Vw n b p)
end Bn.Aw
namespace Bn.AY
open Bn.DE Bn.Aw
def Fo:List (Nat×Square):=
 (jqd 15).flatMap fun e=>(jqd 13).flatMap fun d=>
 let x:=e+d
 let k:=max 12 x
 (jqd (max 12 (x+8)+1-k)).map fun i=>(k+i,⟨x,e⟩)
abbrev KS:=Nat×Square
def z00 (n:Nat)(b:Square):Nat×Square:=
 let a:=b.x==(n-1)/2
 let e:=if b.y<11 then b.y else 11+(b.y-11)%3
 let E:=if a && b.x==b.y && e==11 then 12 else e
 let X:=if b.x<11 then b.x else max (if a then 12 else 11) (E+min 2 (b.x-b.y))
 let K:=if a then X else max 12 (X+1)
 let P:=if a then (n-1)%2 else 0
 (2*K+P+1,⟨X,E⟩)
def Eh (key:GI):Nat:=
 let (p,x,e,g,h,a,r):=key
 (((((p.toNat*12+x.toNat)*12+e.toNat)*8+g.toNat)*8+h.toNat)*4+min 3 a.toNat)*3+r.toNat
def LZ:Array (Nat×Square)×Array Nat×Nat:=Id.run do
 let mut ids:Array Nat:=Array.replicate 221184 0
 let mut jobs:Array (Nat×Square):=#[]
 let mut words:=0
 for n in [25:73] do
  for x in [0:(n-1)/2+1] do
   for e in [0:x+1] do
    let b:Square:=⟨x,e⟩
    let idx:=Eh (Dp n b)
    if ids.getD idx 1==0 then
     words:=words ||| ((jobs.size+1)<<<(10*idx))
     ids:=ids.set! idx (jobs.size+1)
     jobs:=jobs.push (n,b)
 return (jobs,ids,words)
abbrev pJ:=Square×List Nat
abbrev WR:=Nat×Square×List pJ
def pG:Array WR×List Nat:=Id.run do
 let (jobs,ids,_):=LZ
 let zBS:=fun n b=>ids.getD (Eh (Dp n b)) 0-1
 let mut aliases:Array (List KS):=Array.replicate jobs.size []
 for (k,b) in Fo do
  for n in [2*k+1,2*k+2] do
   let i:=zBS n b
   aliases:=aliases.set! i ((n,b)::aliases.getD i [])
 let mut nodes:Array WR:=#[]
 for (n,b) in jobs do
  let i:=nodes.size
  let es:=(zp1 n b).map fun u=>
   (u,((aliases.getD i []).map fun (m,v)=>
    zBS m (rnK m ⟨u.x+v.x-b.x,u.y+v.y-b.y⟩)).eraseDups)
  nodes:=nodes.push (n,b,es)
 let weight:=fun i=>let (n,b):=jobs.getD i (0,⟨0,0⟩);B3 n b
 return (nodes,(jqd jobs.size).mergeSort fun i j=>weight i≤ weight j)
def pD (pages:Array Nat)(c:List pJ)(u:Square):Nat:=
 let b:=c.lookup u |>.getD []
 let a:=A9 8 (441*289)
 match b with
 | []=>0
 | j::js=>js.foldl (fun v i=>FJ (a<<<7) (a*bad) v (pages.getD i 0))
  (pages.getD j 0)
abbrev pL:=Nat×(Array Nat→Nat)
def pH (c:Array WR)(p:Nat):Array pL:=
 let e:=c.toList.filterMap fun (n,b,_)=>if n%2=p then some (z00 n b) else none
 let g:=e.eraseDups.map fun (n,b)=>
  let (s,f):=uW n b
  let t:=if b.y !=0 then 47 else max 5 (49-b.x)
  ((n,b),if p=1 || b.y==(n-1)/2 then Y8 (s*t) else 0,f)
 c.map fun (n,b,es)=>
 if n%2!=p then (0,fun _=>0) else
 let a:=z00 n b
 let d:=(g.lookup a).getD (0,fun _ _=>0)
 let h:=es.map fun (u,js)=>((⟨u.x+a.2.x-b.x,u.y+a.2.y-b.y⟩:Square),js)
 (d.1,fun pages=>d.2 (B3 n b) (pD pages h))
def nJ (k:Nat)(b:Square)(a c:Nat):Nat:=
 let u:=A9 8 (441*289)
 let g:=u<<<7
 if b.y=k then
 a-75*(DZ g a (u*123) &&& DZ g (u*118) c)
 else if k-b.y=7∧k-b.x≤3∧11≤b.x then
 a-3*DZ g (u*118) a
 else a
def p7 (nodes:Array WR)(slots:Array pL)(odd:Array Nat):Array Nat:=Id.run do
 let ids:=LZ.2.1
 let mut vs:=odd
 for i in [0:nodes.size] do
  let (n,b,_):=nodes.getD i (0,⟨0,0⟩,[])
  if n%2=0 then
   let j:=ids.getD (Eh (Dp (n-1) b)) 0-1
   vs:=vs.set! i (nJ ((n-1)/2) b (vs.getD j 0) (slots.getD i (0,fun _=>0)).1)
 return vs
def uY (a:Array WR)(order:List Nat)(p:Nat):=
 order.filter fun i=>(a.getD i (0,⟨0,0⟩,[])).1%2=p
def l9 (w:Nat)(xs:Array Nat):Array (Array Nat):=
 (Array.range ((xs.size+w-1)/w)).map fun b=>
 (Array.range (min w (xs.size-w*b))).map fun j=>xs.getD (w*b+j) 0
def n6 (w:Nat)(pages:Array (Array Nat))(j:Nat):Nat:=
 (pages.getD (j/w) #[]).getD (j%w) 0
def wkSeed (nodes:Array WR)(slots:Array pL):Array Nat:=Id.run do
 let u:=A9 8 (441*289)
 let r:=A9 8 441
 let mut rows:Array Nat:=#[]
 let mut bits:=0x9d2709b2388d2307d01e789d2709b23c8e2348c1f4099e2759c66d8f2398d6317d426799d6719b63d8e6358c5f5099e6759c66d8f6398d6317d5c80a9e6759c66c8f6398d630822047d1cc721906303e789d6719b63c8e6358c608811f5731c86418c0f9e6759c66d8f6398d631822047d5cc721906303e7c9e6759c66d9023d8e6358c608811f5731c86418c119f2799d671912408f6398d609815cd725916343dcc72190631545414c079e2749c23c8e234731c86418c5515053036789d2709b23c8e2348c208811f4731c86418c551505304a799d6719b63d8e6358c5f5731c86418c5515053042449023c82204731c96418c5515053032789d2708f2388d208811cd72591635555454d0f9e2759c66d8f2398d631822047d5cd72591635555454d129f2799d6719b6408f6398d631822047d5cd72591635555454d149e6759c66d8f6398d631826057d5cd72591635555454d129f2799d6719b6449023d8e6358c609815f5735c96458d55551534567c9e6769ca6e912408f63a8da32826057d9ce72992639565494e15a027d9ea769ca6e916418fa3a8da3282a067d9ce72992639565494e169d2709b2388d2307d17c521445010c421040e9e2749c26c8f2388d2307d1f0721b86d17c5e14c5214450110431084105e789d6719b63c8e6358c5f57c1c86e1b45f57853149515414410d42505179e2759c66d912408f2398d631822047d5f0731c86e1b46418c5f5785515053149515414410d42505209e6759c66d8f6398d6317d5f0721b86d17d5e14d5254550511435094145e799d6719b63d8e6358c5f57c5c96e5b55f57953549515414450d42505179f2799d6719b6408f6398d631811f57c1c86e1b46317d5e15053549515414511143509414767c9e6759c66d9023d8e6358c6047d5f1725b96d58c5f5795414d52545505144450d425051d9f2799d6719b6449023d8e6358c608811f57c5cc725b96d5906317d5e5545414d52545505144450d4250522ae2b4ac2acaa2809f6799d6719b668922459063d8ea358c62d8a20c826057d5f17b1d0735ca6e9b56c1946458d5f5795d158555515354a515414f538461154450d42505400d8350d0330c83cbe2f4bc2ecba2e4b82c0af2b8ad6b1ab6a8a92a0a2284a027e9ea769ca6e9a2649824c9224690a3e8ea368ca2e8a2248420d82a067d9f27b5e8751d1739ca6e9b66c5ac661956498e5f97a5d57057158559525394a519424f9384d12047118459124390a419003f0f8380dc360d5344cd320c4300a027098250902308864be2f4bc2ecba2e4b82c0af2b9ad6b1ab6a9a92a0a2284a067e9ea769ca6e9a6649824c9264690a3e8ee368ca2e8a6248420d82a067d9f27b5e8751d1739cb6edb66c5ac661956498e5f97a5d57057159559525394b519424f9394d12047119459124390a419013f0f8380dc364d5344cd324c4300a027098250902308864
 for _ in [0:34] do
  let count:=bits%256
  bits:=bits>>>8
  let mut z:=4*u
  for _ in [0:count] do
   let w:=(bits>>>2)%256
   let j:=18+17*(w/15)+w%15
   z:=z-((r*(1+bits%4))<<<(3528*j))
   bits:=bits>>>10
  rows:=rows.push z
 let mut keys:=0x208207e081f81f80a82082081f81f8157e080a1e07a07e07e07e07e055f82046081f2872a07a081f8207e081f8157e08118207d581f82079f81f85728728a81e82081f82081f82055f82046081f5607e081e7e07e15d57e081e7e07e15ca1ca28581e8207e07e081f55f8207d18207d581f82079f81f85755f82079f81f85746081e7e07e15c918728529f75f81f81151f81f80f7e07e04607e081e7e07e15d57e081e7e07e15d182079f81f85756079f81f85704818728528a4547e07e080f7e07e081181f82079f81f85755f82079f81f85746081e7e07e15d581e7e07e15d569f81f8570831ca14a28639f81f82075181f82079f81f85755f82079f81f85746081e7e07e15d581e7e07e15d569f81f85739b81f8570031c424a1892892d339f75f81d7e07e15d151f81e7e07e15cf7e079f81f85746079f81f85755a7e07e15ce6e07e15ce71981738e81731058d498
 let mut bank:=slots.map ku
 for i in [0:nodes.size] do
  let (n,b,_):=nodes.getD i (0,⟨0,0⟩,[])
  if n%2==1 && b.y !=0 then
   let v:=bank.getD i 0
   let ok:=(u-((v>>>6) &&& u))*bad
   bank:=bank.set! i (v+((rows.getD (keys%64) 0) &&& ok))
   keys:=keys>>>6
 return bank
def YM (p:Nat)(prior:Array Nat):Array Nat:=Id.run do
 let (nodes,order):=pG
 let slots:=pH nodes p
 let ids:=uY nodes order p
 let mut pages:=if p=1 then wkSeed nodes slots else p7 nodes slots prior
 let deadlines:=if p=1 then 0x4215855b0855ad5ee30842ae6b67bd3a15735cd9af70855ce73e935b37286e138b9af7526c5b23bdda327be8c66e9174215a35b1dc5b06d68d6364be46328c2ad7736f8c6d56b65c84616ab9ae9af91746d57360f9af928c6367ba14e6df1b3df08d21c8c6cf84a55a4b928f23493e33956938f39794e33ac79594633b565c94693b5652e4a5394ed2e7252a5ed3e4e54bda73ece52e4a92bda92eee5595eb4e4e5d96a5595e72e663da5ad795399b76b66ce9c8c1dc759d66d3918d794bce9c8debc6d29c839dc75dd66d7918db95b3a55e3ddc7c9f87564e9d392972598de3497256e5aeca578e6438fcb6f2652bc8ca1c8e215972528cdb2b4f8c63b8e9baada4f9183f8fbb5f5a758ce326c8b6136bed2ec23c7d1b27469d8cb90a3a93eca748d25daca92ace749d2126bd8c else 0x39b16ca0d745f2882316b68e7ca8073db47ba74a440e6cdcf9ca948480d682337bdd3956917c640751cfa4eb09826d75292ac273035d1a4ab084670036327c2d090292742567d2807b9f3b4612a440e93e5383e72a4812939d57c27503e0eac1f4ad6407ba8f85275ac40e7025483df49dab2801f57c2b4b401473ab59da00739f58da1003a53846f00566f8caef03df39ddb004e6f03e709cdd0056127d9ef039c0741d4759ed051c0752956c4118028e536007b9805b94d5340f7340d839a07398063180735805b96d5b40e6b00c6a58e039a06396f534096b80e681906394e001cd035c963c0e6b00b829c04b180735805bd6d001cd6810b7000b4a008721a86000b524097212d00129025695a520429c0025204ad4c528005240a62d8002d405b40052c0002c000000000000
 for t in [0:31] do
  let mut m:=deadlines
  for i in ids do
   if t < m % 32 then
    let v:=(slots.getD i (0,fun _=>0)).2 pages
    pages:=pages.set! i v
   m:=m>>>5
 return pages
set_option maxHeartbeats 0 in
def VL:Array Nat:=eval%
 (let u:=LZ.2.2; (Array.range (u.log2/10240+1)).map fun j=>(u>>>(10240*j))&&&Gq 10240)
set_option maxHeartbeats 0 in
def lG:Array Nat:=eval% YM 1 #[]
set_option maxHeartbeats 0 in
def VN:Array (Array Nat):=
 eval% l9 32 (YM 0 lG)
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552
def Yn (n:Nat)(b:Square):
  KG n b=BU 3528 (fun w=>F3 9 w b) (B8 n 9 b):=by
 unfold KG
 split
 ·rfl
 ·rename_i h
  have a:z01 21*DG<2^3528:=
   (BW (DH 21) (show DG<128 by decide)).1.1
  have e:(B8 n 9 b).length=Dr n b.y*Dr n b.x:=DS _ _ _ _
  rw [← e]
  apply ((zp3.rep _ a).congr _).eq
  intro w _
  rw [F3,show (b.y==0)=false by simp [h]]
  rfl
def jG {n raw:Nat}{b:Square}{c:KJ}
  (hr:R9 21 c)(h:WO c b raw):
  let s:=B8 n 9 b
  let a:=Fv n b raw
  Ao (441*s.length) a∧
   ∀ k,(hk:k< s.length)→ ∀ q,AH a (Dw n 9 k b q)=z0e n 9 c s[k] q b:=by
 let s:=B8 n 9 b
 obtain ⟨e,f⟩:=Nj n b raw
 have d (k j:Nat) (hk:k< s.length) (hj:j<441):
   AH (Fv n b raw) (441*k+j)=AH (c s[k] b) j:=by
  have g:=(F9 (jb hk)).2.2
  rw [f _ hk _ hj,h.2 _ j hj,if_pos g]
 refine ⟨⟨e,?_⟩,?_⟩
 ·intro i hi
  obtain ⟨k,j,hk,hj,rfl⟩:=F6 hi
  rw [d k _ hk hj]
  exact (hr _ _).1.2 _ hj
 ·intro k hk q
  exact d _ _ hk (BK (Ak n 9 b.x q.x) (Ak n 9 b.y q.y))
def lA {n raw c:Nat}{b:Square}{a:KJ}
 (hr:R9 21 a)(h:WO a b raw)
 (m:EI (441*(B8 n 9 b).length) c)
 (i:UC (441*(B8 n 9 b).length) (Fv n b raw) c (KG n b)=true)
 (W Q:Square)(q:OnBoard n (A8 W))(f:BT 9 b W=true):
 let s:=B8 n 9 b
 let p:=z0e n 9 a W Q b
 5≤p→p≤118→ ∃ k,∃ hk:k< s.length,s[k]=W∧
  ((0<AH c (Dw n 9 k b Q)∧AH c (Dw n 9 k b Q)≤p)∨
  O4 9 W b (AG n 9 b Q) p):=by
 have g:WQ n W:=by simp only [OnBoard,A8] at q;unfold WQ;omega
 obtain ⟨k,hk,rfl⟩:=List.mem_iff_getElem.mp (k5 g f)
 obtain ⟨r,t⟩:=jG hr h
 obtain ⟨u,v⟩:=jr (vN:=B8 n 9 b) (fun w _=>(OH 9 w b).1)
 have j:=Ak n 9 b.x Q.x
 have l:=Ak n 9 b.y Q.y
 have hi:ix 21 (AG n 9 b Q)<441:=BK j l
 rw [Yn] at i
 have d:=Zy r m u i (BK hk hi)
 rw [show 441*k+ix 21 (AG n 9 b Q)=Dw n 9 k b Q by rfl,t k hk Q] at d
 intro _ p lo e
 refine ⟨k,hk,rfl,?_⟩
 rcases d (by exact jp (by decide) lo) e with hop | term
 ·exact .inl hop
 ·exact .inr ((OH 9 _ b).2 _ _ j l e ((v _ _ hk hi).symm.le.trans term))
end Bn.AY
namespace Bn.Aw
open Bn.DE Bn.AY
def e6 (m a raw:Nat)(z03:Int):Bool:=
 let b:=A9 8 m
 let top:=min 118 (z03+48).toNat
 (a &&& DZ (Bj m) raw (b*5) &&&
 DZ (Bj m) (b*top) raw)==a
def ZK {m a raw i:Nat}{z03:Int}
  (hr:Ao m raw)(g:e6 m a raw z03=true)
  (hi:i< m)(b:AH a i=1):
  5≤AH raw i∧AH raw i≤118∧(AH raw i:Int)-48≤ z03:=by
 let top:=min 118 (z03+48).toNat
 obtain ⟨f,h⟩:=Bp m
 obtain ⟨j,k⟩:=BW f (by decide:5<128)
 obtain ⟨l,n⟩:=BW f (show top<128 by unfold top;omega)
 have lo:=(Dt hr j).2 _ hi
 have up:=(Dt l hr).2 _ hi
 have e:=congrArg (fun v=>AH v i) (beq_iff_eq.mp g)
 change AH (a &&& DZ (Bj m) raw (A9 8 m*5) &&&
  DZ (Bj m) (A9 8 m*top) raw) i=AH a i at e
 rw [EK,EK,b,lo,up,k i hi,n i hi,h i hi,ka,ka] at e
 by_cases c:5≤AH raw i
 ·by_cases d:AH raw i≤top
  ·refine ⟨c,?_,?_⟩ <;> unfold top at d <;> omega
  ·simp [c,d] at e
 ·simp [c] at e
def z09 (m a:Nat):Bool:=
 let u:=A9 8 m
 let g:=Bj m
 let z:=DZ g 0 a
 let f:=DZ g a (u*5) &&& DZ g (u*118) a
 let s:=DZ g a (u*123) &&& DZ g (u*123) a
 (a &&& DY m==a) && (z ||| f ||| s==u)
private def tj (x:Nat)
  (h:((if x≤0 then 1 else 0) |||
   ((if 5≤x then 1 else 0) &&& (if x≤118 then 1 else 0)) |||
   ((if 123≤x then 1 else 0) &&& (if x≤123 then 1 else 0)):Nat)=1):
  x=0∨E4 x:=by
 by_cases a:x=0
 ·exact .inl a
 by_cases b:x=123
 ·exact .inr (.inr b)
 have l:((if 123≤x then 1 else 0) &&& (if x≤123 then 1 else 0):Nat)=0:=by
  split <;> split <;> first | rfl | omega
 rw [l,if_neg (show ¬ x≤0 by omega)] at h
 refine .inr (.inl ?_)
 split at h <;> split at h <;> first | exact ⟨by omega,by omega⟩ | contradiction
def z0a {m word:Nat}(h:z09 m word=true):
  EI m word:=by
 simp only [z09,jqb,beq_iff_eq] at h
 obtain ⟨f,g⟩:=h
 obtain ⟨c,j⟩:=Bp m
 have a:Ao m word:=by
  rw [←f]
  have b:Ao m (DY m):=
   (BW c (show 127<128 by decide)).1
  exact ⟨ju Nat.and_le_right b.1,
   fun i hi=>by rw [EK];exact ju Nat.and_le_right (b.2 i hi)⟩
 refine ⟨a,?_⟩
 intro i hi
 have k:Ao m 0:=⟨ke (by decide),by simp [AH]⟩
 obtain ⟨l,n⟩:=BW c (show 5<128 by decide)
 obtain ⟨p,q⟩:=BW c (show 118<128 by decide)
 obtain ⟨d,r⟩:=BW c (show 123<128 by decide)
 have e:=congrArg (fun x=>AH x i) g
 simp only [GC,EK,(Dt k a).2 i hi,
  (Dt a l).2 i hi,(Dt p a).2 i hi,
  (Dt a d).2 i hi,(Dt d a).2 i hi,
  n i hi,q i hi,r i hi,j i hi,ka,show AH 0 i=0 by simp [AH]] at e
 exact tj _ e
end Bn.Aw
namespace Bn.AY
open Bn.DE Bn.Aw OMA.Bq OMA.S_oeis_a225552
abbrev Ds:=GI→Nat
def E3 (x:Nat):=AQ x fun t=>
 if z09 (441*289) t then t else 0
def LH (x:Nat):EI (441*289) (E3 x):=by
 simp only [E3,Bd]
 split
 ·exact z0a (by assumption)
 ·exact ⟨⟨ke (by decide),by simp [AH]⟩,by simp [AH]⟩
def Dd (P:Ds):Plane:=fun key d=>
 if max d.1.natAbs d.2.natAbs<9 then
 slice (E3 (P key)) (BL (d.1+8).toNat (d.2+8).toNat 0) 441
 else 0
def VK (P:Ds)(n:Nat)(v w:Square):
  PX0 (Dd P) n w v=
   if BT 9 v w then
    slice (E3 (P (Dp n v))) (BL (w.x+8-v.x) (w.y+8-v.y) 0) 441
   else 0:=by
 rw [PX0];split
 ·next h=>
  rw [IL] at h
  have a:max (DX0 w v).1.natAbs (DX0 w v).2.natAbs<9:=by
   dsimp only [DX0]
   omega
  simp only [Dd,DX0,
   show ((w.x:Int)-v.x+8).toNat=w.x+8-v.x by omega,
   show ((w.y:Int)-v.y+8).toNat=w.y+8-v.y by omega]
  exact if_pos a
 ·rfl
def J5 (P:Ds)(n:Nat)(v:Square):
 WO (PX0 (Dd P) n) v (E3 (P (Dp n v))):=by
 have h:=(LH (P (Dp n v))).1.1
 rw [show 8*(441*289)=3528*289 by decide] at h
 refine ⟨h,?_⟩
 intro z j a
 rw [VK]
 split
 ·rw [Ku _ _ a];simp [BL]
 ·simp [AH]
def TW (P:Ds)(n:Nat):R9 21 (PX0 (Dd P) n):=by
 intro w v
 have h:=LH (P (Dp n v))
 have e:=(J5 P n v).2 w
 have b:PX0 (Dd P) n w v<2^(8*(21*21)):=by
  rw [VK]
  split
  ·exact PW _ _ _
  ·exact ke (by decide)
 have a (hr:BT 9 v w=true) (j:Nat) (hj:j<441):
   BL (w.x+8-v.x) (w.y+8-v.y) j<441*289:=by
  rw [IL] at hr
  unfold BL
  omega
 refine ⟨⟨b,?_⟩,?_⟩
 ·intro j hj
  rw [e j hj]
  split
  ·exact h.1.2 _ (a (by assumption) j hj)
  ·decide
 ·intro j hj
  rw [e j hj]
  split
  ·exact h.2 _ (a (by assumption) j hj)
  ·exact kr rfl
end Bn.AY
namespace OMA.B7
open OMA.S_oeis_a225552 OMA.Bq
def RH (w q b:Point):Bool:=
 decide (
 (q.2=b.2∧
  ((q.1<b.1∧¬ (w.2=q.2∧q.1< w.1∧w.1<b.1))∨
  (b.1<q.1∧¬ (w.2=q.2∧b.1< w.1∧w.1<q.1))))∨
 (q.1=b.1∧
  ((q.2<b.2∧¬ (w.1=q.1∧q.2< w.2∧w.2<b.2))∨
  (b.2<q.2∧¬ (w.1=q.1∧b.2< w.2∧w.2<q.2)))))
def QJ {w q b:Point}:RH w q b=true↔Attacked w q b:=by
 rw [DA]
 simp only [RH,decide_eq_true_eq]
def JZ (w q b:Point):Bool:=
 decide (q≠w∧q≠b) && !RH w q b
def Py {c:ℤ}{n:ℕ}{a w q:Point}
 (f:1≤ c)(hn:2≤n)(near:Bl c w)
 (start:Start n (AS a w) q a):
 JZ (Ac c n a (AS a w))
  (Ac c n a q) (Ac c n a a)=true:=by
 have eq:AS a (0,0)=a:=kt (by simp [AS]) (by simp [AS])
 have b:Bl c (0,0):=by unfold Bl;dsimp;omega
 obtain ⟨i,g,p,k,l,_,_,check⟩:=start
 have d:OnBoard n (AS a (0,0)):=by rwa [eq]
 have m:=Mv f hn near g i
 have j:=Mv f hn b g d
 have ch:=Mt f hn near b i g d
 rw [eq] at j ch
 unfold JZ
 rw [jqb,decide_eq_true_eq]
 refine ⟨⟨fun e=>k (m.mp e).symm,fun e=>l (j.mp e)⟩,?_⟩
 cases h:RH (Ac c n a (AS a w)) (Ac c n a q)
  (Ac c n a a)
 ·rfl
 ·exact j2 (check (ch.mp (QJ.mp h)))
end OMA.B7
namespace OMA.BH
open OMA.S_oeis_a225552 OMA.Bq
def Xn (n:ℕ)(w q b:Point)
  (j:OnBoard n b)(u:b.1+1<n)(v:b.2+1<n)
  (i:w.1+2≤b.1)(g:w.2+2≤b.2)
  (hr:Far 2 q b):
  ∃ t,BMove n w q b t∧t≠q:=by
 have d (a c:ℤ) (ha:a=0∨a=1) (hc:c=0∨c=1)
   (hnz:a=1∨c=1) (qa:b.1+a≠q.1) (qc:b.2+c≠q.2):
   BMove n w q b (b.1+a,b.2+c)∧(b.1+a,b.2+c)≠q:=by
  have x:0≤a:=by omega
  have y:a≤1:=by omega
  have z:0≤ c:=by omega
  have A:c≤1:=by omega
  have f:OnBoard n (b.1+a,b.2+c):=
   ⟨by have:=j.1;omega,by omega,by have:=j.2.2.1;omega,by omega⟩
  have s:KAdj b (b.1+a,b.2+c):=by
   refine ⟨?_,abs_le.mpr ⟨by dsimp;omega,by dsimp;omega⟩,
    abs_le.mpr ⟨by dsimp;omega,by dsimp;omega⟩⟩
   intro e
   have h1:=congrArg ku e
   have h2:=congrArg kv e
   dsimp at h1 h2
   omega
  have k:(b.1+a,b.2+c).2-w.2 ≥ 2:=by dsimp;omega
  have sep:(b.1+a,b.2+c).1-w.1 ≥ 2:=by dsimp;omega
  have m:(b.1+a,b.2+c)≠w:=by
   intro e
   have h1:=congrArg ku e
   change b.1+a=w.1 at h1
   omega
  have p:¬ KAdj (b.1+a,b.2+c) w:=by
   intro e
   have h2:=(abs_le.mp e.2.2).2
   omega
  have r:(b.1+a,b.2+c)≠q:=by
   intro e
   exact qa (congrArg ku e)
  refine ⟨⟨f,s,m,p,ks ?_⟩,r⟩
  rw [DA]
  rintro (⟨h,_⟩ | ⟨h,_⟩)
  ·exact qc h.symm
  ·exact qa h.symm
 by_cases l:2≤q.1-b.1∨2≤b.1-q.1
 ·have qa:b.1+1≠q.1:=by omega
  by_cases h:b.2=q.2
  ·exact ⟨_,d 1 1 (ks rfl) (ks rfl) (kr rfl) qa (by omega)⟩
  ·exact ⟨_,d 1 0 (ks rfl) (kr rfl) (kr rfl) qa (by simpa using h)⟩
 ·have qc:b.2+1≠q.2:=by unfold Far at hr;omega
  by_cases h:b.1=q.1
  ·exact ⟨_,d 1 1 (ks rfl) (ks rfl) (ks rfl) (by omega) qc⟩
  ·exact ⟨_,d 0 1 (kr rfl) (ks rfl) (ks rfl) (by simpa using h) qc⟩
def UK (n:ℕ)(w q b u:Point)
  (start:Start n w q b)(d:KAdj w u)(p:OnBoard n u)
  (f:u≠q)(hf:Far 2 q b)
  (s:b.1+1<n)(x:b.2+1<n)
  (j:u.1+2≤b.1)(k:u.2+2≤b.2):
  WMove n w q b u q∧(∃ t,BMove n u q b t)∧
   ∀ t,BMove n u q b t→t≠q∧Start n u q t:=by
 obtain ⟨_,y,z,_,_,_,_,_⟩:=start
 obtain ⟨t,A,_⟩:=Xn n u q b z s x j k hf
 have l:u≠b:=by
  intro e
  subst b
  omega
 have m:¬ KAdj u b:=by
  intro B
  have h:=(abs_le.mp B.2.1).1
  omega
 refine ⟨kr ⟨rfl,p,d,f,l,m⟩,⟨t,A⟩,?_⟩
 intro v c
 have a:v≠q:=by
  intro e
  subst v
  have h1:=abs_le.mp c.2.1.2.1
  have h2:=abs_le.mp c.2.1.2.2
  unfold Far at hf
  omega
 have g:¬ KAdj u v:=by
  intro i
  have r:=i.2
  have h1:=abs_sub_comm u.1 v.1
  have h2:=abs_sub_comm u.2 v.2
  exact c.2.2.2.1 ⟨Ne.symm i.1,by rw [← h1];exact r.1,
   by rw [← h2];exact r.2⟩
 exact ⟨a,p,y,c.1,f,Ne.symm a,Ne.symm c.2.2.1,g,
  c.2.2.2.2.resolve_left a⟩
end OMA.BH
namespace OMA.BH
open OMA.S_oeis_a225552
private def Ot {u v:Point}(h:u≠v)
 (a:-1≤u.1-v.1∧u.1-v.1≤1)(b:-1≤u.2-v.2∧u.2-v.2≤1):
 KAdj u v:=⟨h,abs_le.mpr a,abs_le.mpr b⟩
def UO (n:ℕ)(k:ℤ)(w q:Point)
  (x:k<n)(A:0≤ w.1∧w.1≤ w.2∧w.2≤k):
  (k-1≤ w.1∧k-1≤ w.2)∨
  ∃ z,OnBoard n z∧(z.1≤k∧z.2≤k)∧z.1≤z.2∧KAdj w z∧z≠q∧
   (min z.1 z.2=w.1+1∨
    (w.1=w.2∧z=(w.1,w.1+1)∧q=(w.1+1,w.1+1))):=by
 by_cases e:k-1≤ w.1
 ·exact kr ⟨e,by omega⟩
 right
 let y:=min k (w.2+1)
 let v:Point:=(w.1+1,y)
 have r:w.1+1≤y:=by dsimp [y];omega
 have B:w.2≤y∧y≤ w.2+1:=by dsimp [y];omega
 have j:y≤k:=min_le_left _ _
 have f:v≠q→OnBoard n v∧(v.1≤k∧v.2≤k)∧v.1≤v.2∧KAdj w v∧v≠q∧
   min v.1 v.2=w.1+1:=by
  intro l
  have t:w≠v:=by
   intro eq
   have h:=congrArg ku eq
   dsimp [v] at h
   omega
  refine ⟨⟨by dsimp [v];omega,by dsimp [v];omega,by dsimp [v];omega,by dsimp [v];omega⟩,
   ⟨by dsimp [v];omega,j⟩,r,Ot t ⟨by dsimp [v];omega,by dsimp [v];omega⟩
    ⟨by dsimp [v];omega,by dsimp [v];omega⟩,l,?_⟩
  exact min_eq_left r
 by_cases a:v=q
 ·by_cases diagonal:w.1=w.2
  ·have g:y=w.1+1:=by dsimp [y];omega
   let z:Point:=(w.1,w.1+1)
   have c:w≠z:=by
    intro eq
    have h:=congrArg kv eq
    dsimp [z] at h
    omega
   have d:z≠q:=by
    intro eq
    have h:=congrArg ku (eq.trans a.symm)
    dsimp [z,v] at h
    omega
   refine ⟨z,⟨by dsimp [z];omega,by dsimp [z];omega,by dsimp [z];omega,by dsimp [z];omega⟩,
    ⟨by dsimp [z];omega,by dsimp [z];omega⟩,by dsimp [z];omega,
    Ot c ⟨by dsimp [z];omega,by dsimp [z];omega⟩
     ⟨by dsimp [z];omega,by dsimp [z];omega⟩,
    d,ks ⟨diagonal,rfl,?_⟩⟩
   exact a.symm.trans (kt rfl g)
  ·let zY:=if w.2<k then w.2 else k-1
   let z:Point:=(w.1+1,zY)
   have m:w.2-1≤zY∧zY≤ w.2:=by dsimp [zY];split <;> omega
   have zp5:w.1+1≤zY:=by dsimp [zY];split <;> omega
   have gap:zY<y:=by dsimp [zY,y];split <;> omega
   have c:w≠z:=by
    intro eq
    have h:=congrArg ku eq
    dsimp [z] at h
    omega
   have d:z≠q:=by
    intro eq
    have h:=congrArg kv (eq.trans a.symm)
    change zY=y at h
    omega
   refine ⟨z,⟨by dsimp [z];omega,by dsimp [z];omega,by dsimp [z];omega,by dsimp [z];omega⟩,
    ⟨by dsimp [z];omega,by dsimp [z];omega⟩,by dsimp [z];omega,
    Ot c ⟨by dsimp [z];omega,by dsimp [z];omega⟩
     ⟨by dsimp [z];omega,by dsimp [z];omega⟩,
    d,kr (min_eq_left zp5)⟩
 ·obtain ⟨b,h,p,s,u,i⟩:=f a
  exact ⟨v,b,h,p,s,u,kr i⟩
def Xl (n:ℕ)(w q b z:Point)(hn:2≤n)
  (h:Start n w q b)(e:KAdj w z)(f:OnBoard n z)(g:z≠q)
  (hr:Far 2 q b)
  (guard:Far 4 w b∨(w.1+3≤b.1∧w.2+3≤b.2∧b.1+1<n∧b.2+1<n)):
  WMove n w q b z q∧(∃ t,BMove n z q b t)∧
   ∀ t,BMove n z q b t→t≠q∧Start n z q t:=by
 rcases guard with hf | ⟨a,b',c,d⟩
 ·exact z0j n w q b z hn h e f g hf hr
 ·have i:=(abs_le.mp e.2.1).1
  have j:=(abs_le.mp e.2.2).1
  exact UK n w q b z h e f g hr c d (by omega) (by omega)
def V7 {q b:Point}(hn:q≠b):
  Far 2 q b∨KAdj b q:=by
 by_cases hf:Far 2 q b
 ·exact kr hf
 ·right
  unfold Far at hf
  exact ⟨Ne.symm hn,abs_le.mpr ⟨by omega,by omega⟩,abs_le.mpr ⟨by omega,by omega⟩⟩
inductive z0b:ℕ→Point→Point→Prop
 | nil (b:Point):z0b 0 b b
 | snoc {s b x y}:z0b s b x→KAdj x y→z0b (s+1) b y
def z0b.far {s:ℕ}{b y:Point}(run:z0b s b y)
 (r:Point)(D:ℤ)(h:Far D r b):Far (D-(s:ℤ)) r y:=by
 induction run with
 | nil b=>simpa using h
 | @snoc s b x y run step ih=>
 have a:=abs_le.mp step.2.1
 have c:=abs_le.mp step.2.2
 specialize ih h
 unfold Far at ih ⊢
 omega
def JO {s:ℕ}{b y r:Point}{D:ℤ}
 (run:z0b s b y)(h:Far D r b)(a:KAdj y r):
 D-1≤(s:ℤ):=by
 have hf:=run.far r D h
 have c:=abs_le.mp a.2.1
 have d:=abs_le.mp a.2.2
 unfold Far at hf
 omega
def Rq (n:ℕ)(k u z:ℤ)(b:k<n)
  (c:0≤u)(a:u+1<k):
  KAdj (u,u+1) (u+1,u+2)∧OnBoard n (u+1,u+2)∧(u+1,u+2)≠(z,z):=by
 have ne:(u,u+1)≠(u+1,u+2):=by
  intro h
  have e:=congrArg ku h
  dsimp at e
  omega
 refine ⟨Ot ne ⟨by dsimp;omega,by dsimp;omega⟩
  ⟨by dsimp;omega,by dsimp;omega⟩,⟨by dsimp;omega,by dsimp;omega,
   by dsimp;omega,by dsimp;omega⟩,?_⟩
 intro h
 have x:=congrArg ku h
 have y:=congrArg kv h
 dsimp at x y
 omega
def BJ (n:ℕ)(b:Point):ℤ:=
 min (min b.1 ((n:ℤ)-1-b.1)) (min b.2 ((n:ℤ)-1-b.2))
def UL {n:ℕ}{k:ℤ}{w b:Point}
 (a:2*k≤(n:ℤ)-1)(c:w.1≤k)(d:w.2≤k)
 (h:¬ Far 7 w b):
 min w.1 w.2≤BJ n b+6:=by
 unfold Far at h
 unfold BJ
 omega
def k9 {n:ℕ}{b q:Point}
 (h:OnEdge n q)(t:KAdj b q):BJ n b≤1:=by
 have a:=abs_le.mp t.2.1
 have c:=abs_le.mp t.2.2
 unfold OnEdge at h
 unfold BJ
 omega
def n8 {n:ℕ}{a b:Point}(t:KAdj a b):
 BJ n b≤BJ n a+1:=by
 have c:=abs_le.mp t.2.1
 have d:=abs_le.mp t.2.2
 unfold BJ
 omega
def z0b.depth {n s:ℕ}{a b:Point}(h:z0b s a b):
 BJ n b≤BJ n a+(s:ℤ):=by
 induction h with
 | nil=>omega
 | snoc run step ih=>
 have:=n8 (n:=n) step
 omega
def JJ {n s:ℕ}{a b q:Point}
 (edge:OnEdge n q)(c:KAdj a q)(run:z0b s a b):
 BJ n b≤1+(s:ℤ):=by
 have:=run.depth (n:=n)
 have:=k9 edge c
 omega
def XV {n T:ℕ}{z8 Exit:ℕ→Point→Point→Point→Prop}
  (a:∀ s w q b,z8 s w q b→Exit s w q b→Win n (T-s) w q b)
  (trans:∀ s w q b,z8 s w q b→ ¬ Exit s w q b→
   s<T∧∃ u r,WMove n w q b u r∧(∃ t,BMove n u r b t)∧
   ∀ t,BMove n u r b t→t≠r∧z8 (s+1) u r t):
  ∀ s w q b,z8 s w q b→Win n (T-s) w q b:=by
 suffices h:∀ k s w q b,k=T-s→z8 s w q b→Win n k w q b by
  exact fun s w q b hs=>h _ _ _ _ _ rfl hs
 intro k
 induction k with
 | zero=>
  intro s w q b e c
  by_cases d:Exit s w q b
  ·exact e ▸ a s w q b c d
  ·have hs:=(trans s w q b c d).1
   omega
 | succ k ih=>
  intro s w q b e c
  by_cases d:Exit s w q b
  ·exact e ▸ a s w q b c d
  ·obtain ⟨hs,u,r,hm,hr,i⟩:=trans s w q b c d
   refine ⟨u,r,hm,ks hr,?_⟩
   intro t j
   obtain ⟨f,g⟩:=i _ j
   exact ⟨f,ih _ _ _ _ (by omega) g⟩
def GR (k:ℤ)(w b:Point):Prop:=
 w.1≤b.1∧w.2≤b.2∧b.1≤k-6∧b.2≤k-6∧
 (Far 4 w b∨(b.1=w.1+3∧b.2=w.2+3))
def WX0 (k:ℤ)(w b:Point):Prop:=
 Far 7 w b∨GR k w b
def PI {n:ℕ}{k:ℤ}{w b:Point}(a:k<n)
  (h:WX0 k w b):
  Far 4 w b∨(w.1+3≤b.1∧w.2+3≤b.2∧b.1+1<n∧b.2+1<n):=by
 rcases h with h | ⟨_,_,hb,hc,h⟩
 ·left
  unfold Far at*
  omega
 ·rcases h with h | ⟨hx,hy⟩
  ·exact kr h
  ·exact ks ⟨by omega,by omega,by omega,by omega⟩
def Ws {k:ℤ}{w b:Point}
 (h:GR k w b):min w.1 w.2≤k-6:=by
 unfold GR at h
 omega
abbrev vP (w:Point):ℤ:=min w.1 w.2
abbrev vV (w:Point):ℤ:=max w.1 w.2
abbrev Jj (n:ℕ)(k:ℤ):ℤ:=(n:ℤ)-1-k
def FK (n a:ℕ):ℤ:=if n % 6=0∧a=0 then 7 else 0
def Ed (n:ℕ)(k:ℤ)(a b:ℕ):ℤ:=
 Jj n k-if b=0 then FK n a else 0
def RA (k:ℤ)(a b extra:ℕ)(w q u:Point):Prop:=
 (extra=0∧vP u=vP w+1∧(a=1→vV u=vP u+1∧u.1=w.1+1∧u.2=w.2+1))∨
 (extra=1∧a=0∧b=0∧w.1=w.2∧w.1+1<k∧q=(w.1+1,w.1+1)∧
 (u=(w.1,w.1+1)∨u=(w.1+1,w.1)))
def GS (n:ℕ)(k:ℤ)(r:Point):Prop:=
 r.1=(n:ℤ)-1∨r.2=(n:ℤ)-1∨
 (r.1=0∧k+7≤ r.2)∨(r.2=0∧k+7≤ r.1)
structure xQ (n:ℕ)(k:ℤ)(l p:ℕ)(r b:Point):Prop where
 edge:OnEdge n r
 far:Far (Ed n k l p) r b
 upper:p=0→n%6=0→GS n k r
inductive SX0 (n:ℕ)(k:ℤ)(w₀:Point):
 ℕ→ ℕ→ ℕ→Point→Point→Point→Prop
 | nil {q b:Point} (h:Start n w₀ q b) (hw:w₀.1≤k∧w₀.2≤k):
  SX0 n k w₀ 0 0 0 w₀ q b
 | king {s l p extra:ℕ} {w q b u t:Point}:
  SX0 n k w₀ s l p w q b→ WX0 k w b→RA k l p extra w q u→
  (u.1≤k∧u.2≤k)→WMove n w q b u q→BMove n u q b t→t≠q→
  SX0 n k w₀ (s+1) (l+extra) p u q t
 | yQ {s l p:ℕ} {w q b r t:Point}:
  SX0 n k w₀ s l p w q b→ WX0 k w b→KAdj b q→
  xQ n k l p r b→WMove n w q b w r→
  BMove n w r b t→t≠r→SX0 n k w₀ (s+1) l (p+1) w r t
def SX0.summary {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
  (h:SX0 n k w₀ s l p w q b):
  (s:ℤ)+vP w₀=vP w+(l:ℤ)+(p:ℤ)∧l≤1∧l+p≤ s∧
   0≤vP w₀∧vV w≤k∧
   (l=1→vV w=vP w+1)∧(0<p→OnEdge n q):=by
 induction h with
 | nil h hw=>
  have e:=h.1.1
  have f:=h.1.2.2.1
  exact ⟨by simp,by decide,by decide,by unfold vP;omega,
   by unfold vV;omega,by omega,by omega⟩
 | @king s l p extra w q b u t prev go ha hb wm br nc ih=>
  obtain ⟨a,c,d,start,_,_,edge⟩:=ih
  rcases ha with ⟨rfl,adv,shape⟩ | ⟨rfl,rfl,_,diag,_,_,step⟩
  ·exact ⟨by omega,by omega,by omega,start,by unfold vV;omega,by simpa using fun h=>(shape h).1,edge⟩
  ·rcases step with rfl | rfl
   all_goals
    dsimp only [vP,vV] at*
    exact ⟨by omega,by omega,by omega,start,by omega,by omega,edge⟩
 | @yQ s l p w q b r t prev go vW out wm br nc ih=>
  obtain ⟨a,c,d,start,hw,shape,_⟩:=ih
  exact ⟨by omega,c,by omega,start,hw,shape,fun _=>out.edge⟩
def SX0.clock {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
  (h:SX0 n k w₀ s l p w q b):
  (s:ℤ)≤vP w+(l:ℤ)+(p:ℤ)∧(s:ℤ)+vP w₀≤k+(p:ℤ):=by
 obtain ⟨c,f,_,start,upper,a,_⟩:=h.summary
 have d:vP w≤vV w:=by unfold vP vV;omega
 refine ⟨by omega,?_⟩
 by_cases e:l=1
 ·have g:=a e
  omega
 ·omega
def SX0.xO {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
  (h:SX0 n k w₀ s l p w q b)(hp:0<p):
  ∃ (i:ℕ) (u r c:Point),i< s∧SX0 n k w₀ i l (p-1) u r c∧
   WX0 k u c∧KAdj c r∧xQ n k l (p-1) q c∧
   z0b (s-i) c b∧(l=1→w.1=u.1+(s-i-1:ℕ)∧w.2=u.2+(s-i-1:ℕ)):=by
 induction h with
 | nil _ _=>omega
 | @king s l p extra w q b u t prev go ha hb wm br nc ih=>
  have g:extra=0:=by rcases ha with ha | ha <;> omega
  subst extra
  obtain ⟨i,v,r,c,hi,a,e,th,far,d,shift⟩:=ih hp
  refine ⟨i,v,r,c,by omega,by simpa using a,e,th,by simpa using far,?_,?_⟩
  ·rw [show s+1-i=s-i+1 by omega]
   exact z0b.snoc d br.2.1
  ·intro j
   have eq:=shift (by omega:l=1)
   rcases ha with h | h
   ·have f:=(h.2.2 (by omega:l=1)).2
    omega
   ·omega
 | @yQ s l p w q b r t prev go th out wm br nc ih=>
  exact ⟨s,w,q,b,by omega,by simpa using prev,go,th,by simpa using out,
   by simpa using z0b.snoc (z0b.nil b) br.2.1,by omega⟩
def SX0.X7 {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
  (h:SX0 n k w₀ s l p w q b)(hl:l=1)(hp:p=0):
  ∃ z:ℤ,q=(z,z)∧1≤z∧z≤vP w+1∧z<k:=by
 induction h with
 | nil _ _=>omega
 | @king s l p extra w q b u t prev go ha hb wm br nc ih=>
  rcases ha with ⟨rfl,adv,shape⟩ | ⟨rfl,rfl,_,diag,before,rook,step⟩
  ·obtain ⟨z,eq,lo,hi,a⟩:=ih (by omega) hp
   exact ⟨z,eq,lo,by omega,a⟩
  ·obtain ⟨d,_,c,e,_,_,_⟩:=prev.summary
   rcases step with rfl | rfl
   all_goals
    dsimp only [vP] at*
    exact ⟨w.1+1,rook,by omega,by omega,before⟩
 | yQ _ _ _ _ _ _ _ _=>omega
def SX0.tP {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b u:Point}
  (h:SX0 n k w₀ s l p w q b)(hl:l=0)(hk:k<(n:ℤ)-1)
  (diag:w.1=w.2)(before:w.1+1<k)(rook:q=(w.1+1,w.1+1))
  (step:u=(w.1,w.1+1)∨u=(w.1+1,w.1)):
  RA k l p 1 w q u:=by
 obtain ⟨e,_,c,f,_,_,a⟩:=h.summary
 have hp:p=0:=by
  by_contra hn
  have d:=a (by omega:0<p)
  rw [rook] at d
  unfold OnEdge at d
  dsimp only [ku,kv] at d
  have lo:0≤vP w:=by omega
  unfold vP at lo
  omega
 exact ks ⟨rfl,hl,hp,diag,before,rook,step⟩
private def XS (n l:ℕ):FK n l=0∨FK n l=7:=by
 unfold FK
 split <;> simp
def SX0.Jr {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
 (h:SX0 n k w₀ s l p w q b)(hsize:25≤n)
 (zp0:2*k+1≤n∧(n:ℤ)≤2*k+2):p≤2:=by
 by_contra hp
 have K:3≤p:=by omega
 obtain ⟨i,u,C,D,hi,f,_,d,_,_,_⟩:=h.xO (by omega)
 obtain ⟨j,v,E,F,L,g,_,e,r,t,_⟩:=f.xO (by omega)
 obtain ⟨m,z,G,H,hm,x,_,_,y,A,_⟩:=g.xO (by omega)
 have c:=JO t r.far d
 have a:=JO A y.far e
 have used:=x.summary.2.2.1
 have B:=h.clock.2
 have J:=h.summary.2.2.2.1
 have pos:p-1-1≠0:=by omega
 unfold Ed at c a
 rw [if_neg pos] at c
 unfold FK at a
 unfold Jj at c a
 split at a <;> (try split at a) <;> omega
def SX0.YW {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
 (h:SX0 n k w₀ s l p w q b)(hp:2≤p):
 BJ n b≤(s:ℤ)-Jj n k+FK n l+2:=by
 obtain ⟨i,u,r,c,hi,g,_,a,_,d,_⟩:=h.xO (by omega)
 obtain ⟨j,v,t,x,y,_,_,_,e,f,_⟩:=g.xO (by omega)
 have z:=JJ (g.summary.2.2.2.2.2.2 (by omega)) a d
 have gap:=JO f e.far a
 have m:=XS n l
 unfold Ed at gap
 split at gap <;> omega
def SX0.k4 {n:ℕ}{k:ℤ}{w₀:Point}{s l:ℕ}{w q b:Point}
 (h:SX0 n k w₀ s l 1 w q b)(hn:n%6=0):GS n k q:=by
 obtain ⟨_,_,_,_,_,_,_,_,a,_,_⟩:=h.xO (by decide)
 exact a.upper (by decide) hn
def SX0.aF {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
 (h:SX0 n k w₀ s l p w q b)(hsize:25≤n)
 (zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)
 (hp:2≤p)(hcontact:vP w≤BJ n b+6):
 n=30∧l=0∧p=2∧BJ n b≤vP w+2-Jj n k+9:=by
 have c:=h.clock.1
 have depth:=h.YW hp
 have a:=h.Jr hsize zp0
 have d:=h.summary.2.1
 unfold FK at depth
 unfold Jj at depth ⊢
 split at depth <;> omega
def SX0.l5 {n s l p:ℕ}{k:ℤ}{w₀ w q b:Point}
  (h:SX0 n k w₀ s l p w q b)(nsize:2≤n)
  (hboard:k<(n:ℤ)-1)(ordered:w.1≤ w.2)
  (start:Start n w q b)(cont:WX0 k w b)
  (safe:Far 2 q b):
  (k-1≤ w.1∧k-1≤ w.2)∨
   ∃ u extra,u.1≤ u.2∧WMove n w q b u q∧(∃ t,BMove n u q b t)∧
    ∀ t,BMove n u q b t→t≠q∧Start n u q t∧
     SX0 n k w₀ (s+1) (l+extra) p u q t:=by
 obtain ⟨_,F,_,_,f,g,edge⟩:=h.summary
 by_cases d:k-1≤ w.1
 ·exact kr ⟨d,by omega⟩
 right
 have a (u:Point) (extra:ℕ) (ord:u.1≤ u.2)
   (hu:OnBoard n u) (small:u.1≤k∧u.2≤k)
   (move:KAdj w u) (nq:u≠q) (adv:RA k l p extra w q u):
   ∃ u extra,u.1≤ u.2∧WMove n w q b u q∧(∃ t,BMove n u q b t)∧
    ∀ t,BMove n u q b t→t≠q∧Start n u q t∧
     SX0 n k w₀ (s+1) (l+extra) p u q t:=by
  obtain ⟨j,i,all⟩:=Xl n w q b u nsize start move hu nq safe
   (PI (by omega:k<n) cont)
  refine ⟨u,extra,ord,j,i,?_⟩
  intro t B
  obtain ⟨C,G⟩:=all t B
  exact ⟨C,G,SX0.king h cont adv small j B C⟩
 have c:=start.1.1
 have upper:w.2≤k:=by unfold vV at f;omega
 by_cases D:l=1
 ·have H:=g D
  have m:w.2=w.1+1:=by unfold vP vV at H;omega
  let u:Point:=(w.1+1,w.1+2)
  have r:w.1+1<k:=by omega
  obtain ⟨E,board,_⟩:=Rq n k w.1 0 (by omega) c r
  have x:KAdj w u:=by
   have e:(w.1,w.1+1)=w:=kt rfl m.symm
   rw [e] at E
   exact E
  have nq:u≠q:=by
   by_cases o:p=0
   ·obtain ⟨z,eq,_⟩:=h.X7 D o
    obtain ⟨_,_,e⟩:=Rq n k w.1 z (by omega) c r
    rw [eq]
    exact e
   ·intro e
    have y:=edge (by omega:0<p)
    rw [←e] at y
    unfold OnEdge u at y
    dsimp at y
    omega
  apply a u 0 (by unfold u;dsimp;omega) board
   ⟨by unfold u;dsimp;omega,by unfold u;dsimp;omega⟩ x nq
  left
  exact ⟨rfl,by unfold vP u;dsimp;omega,
   fun _=>⟨by unfold vV vP u;dsimp;omega,rfl,by unfold u;dsimp;omega⟩⟩
 ·have A:l=0:=by omega
  rcases UO n k w q (by omega) ⟨c,ordered,upper⟩ with end' | hh
  ·exact j2 (d end'.1)
  ·obtain ⟨u,hu,small,ord,j,nq,v⟩:=hh
   rcases v with rise | ⟨diag,step,qr⟩
   ·apply a u 0 ord hu small j nq
    left
    exact ⟨rfl,by unfold vP;omega,by omega⟩
   ·exact a u 1 ord hu small j nq
     (h.tP A hboard diag (by omega) qr (kr step))
end OMA.BH
namespace OMA.BH
open OMA.S_oeis_a225552 OMA.Bq
def SX0.ZW {n:ℕ}{k:ℤ}{w₀:Point}{s:ℕ}{w q b:Point}
  (h:SX0 n k w₀ s 1 0 w q b)(vW:KAdj b q)
  (go:WX0 k w b):
  ∃ z:ℤ,q=(z,z)∧1≤z∧z<k∧z≤vP w-5∧b.1≤k∧b.2≤k∧Far 7 w b:=by
 obtain ⟨z,hr,d,f,e⟩:=h.X7 rfl rfl
 obtain ⟨x0,x1⟩:=abs_le.mp vW.2.1
 obtain ⟨y0,y1⟩:=abs_le.mp vW.2.2
 rw [hr] at x0 x1 y0 y1
 dsimp at x0 x1 y0 y1
 obtain ⟨_,_,_,_,upper,a,_⟩:=h.summary
 have c:=a rfl
 have far:Far 7 w b:=by
  rcases go with hf | ⟨hx,hy,_,_,hf⟩
  ·exact hf
  ·unfold Far at hf
   unfold vP at f
   omega
 refine ⟨z,hr,d,e,?_,?_,?_,far⟩
 all_goals
  unfold Far at far
  unfold vP vV at*
  omega
private def qL {n:ℕ}{w q b r:Point}
  (move:WMove n w q b w r):r.1=q.1∨r.2=q.2:=by
 rcases move with h | h
 ·exact j2 (h.2.2.1.1 rfl)
 ·rcases (Dh _ _ _).mp h.2.2.2.2 with ⟨e,_⟩ | ⟨e,_⟩
  ·exact ks e.symm
  ·exact kr e.symm
private def Yq {n:ℕ}{k:ℤ}{r:Point}
 (h:GS n k r):OnEdge n r:=by
 unfold GS at h
 unfold OnEdge
 omega
def SX0.qN {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
  (tr:SX0 n k w₀ s l p w q b)(hsize:25≤n)
  (zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)
  (start:Start n w q b)(go:WX0 k w b)(vW:KAdj b q):
  ∃ r,xQ n k l p r b∧WMove n w q b w r∧
   (∃ t,BMove n w r b t)∧
   ∀ t,BMove n w r b t→
    t≠r∧Start n w r t∧SX0 n k w₀ (s+1) l (p+1) w r t:=by
 obtain ⟨_,x,_,_,g,_,_⟩:=tr.summary
 have y:w.1≤k∧w.2≤k:=by unfold vV at g;omega
 have sep:Far 3 w b:=by
  have geom:=PI (by omega:k<n) go
  unfold Far at*
  omega
 have f:((n/2:ℕ):ℤ)=Jj n k:=by unfold Jj;omega
 by_cases first:p=0∧n%6=0
 ·obtain ⟨r,move,c,h,some,all⟩:=z0h n k w q b
   (by omega) zp0 y start sep vW
  change GS n k r at c
  have far:Far (Ed n k l p) r b:=by
   by_cases v:l=0
   ·simpa [Ed,Jj,FK,first.1,first.2,v] using h
   ·have m:l=1:=by omega
    have i:=first.1
    obtain ⟨z,hr,A,B,_,C,D,_⟩:=
     (i ▸ m ▸ tr).ZW vW go
    have axis:=qL move
    rw [hr] at axis
    dsimp at axis
    have up:r.1=(n:ℤ)-1∨r.2=(n:ℤ)-1:=by
     unfold GS at c
     omega
    simp only [Ed,FK,v]
    unfold Jj Far
    omega
  let d:xQ n k l p r b:=⟨Yq c,far,fun _ _=>c⟩
  refine ⟨r,d,move,some,?_⟩
  intro t a
  obtain ⟨j,e,_⟩:=all t a
  exact ⟨j,e,tr.yQ go vW d move a j⟩
 ·obtain ⟨r,move,edge,u,some,all⟩:=safe_park n w q b (by omega) start sep vW
  have eq:Ed n k l p=Jj n k:=by
   by_cases hp:p=0
   ·have hn:n%6≠0:=fun hz=>first ⟨hp,hz⟩
    simp [Ed,FK,hp,hn]
   ·simp [Ed,hp]
  let d:xQ n k l p r b:=
   ⟨edge,by rw [eq,←f];exact u,fun hp hn=>(first ⟨hp,hn⟩).elim⟩
  refine ⟨r,d,move,some,?_⟩
  intro t a
  obtain ⟨j,e,_⟩:=all t a
  exact ⟨j,e,tr.yQ go vW d move a j⟩
end OMA.BH
namespace OMA.BH
open OMA.S_oeis_a225552
def Q7 (k:ℤ)(w b:Point):Prop:=
 (k-1≤ w.1∧k-1≤ w.2)∨¬ WX0 k w b
def z0r {k:ℤ}{w b:Point}(h:Q7 k w b):
  (¬ WX0 k w b∧¬ Far 7 w b)∨
   (k-1≤ w.1∧k-1≤ w.2∧Far 7 w b):=by
 by_cases far:Far 7 w b
 ·right
  rcases h with h | h
  ·exact ⟨h.1,h.2,far⟩
  ·exact j2 (h (kr far))
 ·left
  refine ⟨?_,far⟩
  rcases h with h | h
  ·rintro (g | g)
   ·exact far g
   ·have a:=Ws g
    omega
  ·exact h
def z0y {n T:ℕ}{k:ℤ}{a d b₀:Point}
  (hn:25≤n)(zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)
  (C:k+2<T)(A:a.1≤k∧a.2≤k)
  (x:a.1≤ a.2)(c:Start n a d b₀)
  (e:∀ s l p w q b,SX0 n k a s l p w q b→
   Start n w q b→w.1≤ w.2→Q7 k w b→Win n (T-s) w q b):
  Win n T a d b₀:=by
 let z8 (s:ℕ) (w q b:Point):=
  ∃ l p,SX0 n k a s l p w q b∧Start n w q b∧w.1≤ w.2
 have j:∀ s w q b,z8 s w q b→Q7 k w b→Win n (T-s) w q b:=by
  rintro s w q b ⟨l,p,trace,start,ordered⟩ ex
  exact e s l p w q b trace start ordered ex
 have trans:∀ s w q b,z8 s w q b→ ¬ Q7 k w b→
   s<T∧∃ u r,WMove n w q b u r∧(∃ t,BMove n u r b t)∧
    ∀ t,BMove n u r b t→t≠r∧z8 (s+1) u r t:=by
  rintro s w q b ⟨l,p,trace,start,ordered⟩ ne
  have g:WX0 k w b:=by
   by_contra h
   exact ne (ks h)
  have lim:=trace.Jr hn zp0
  have z:=trace.clock.2
  have D:=trace.summary.2.2.2.1
  refine ⟨by omega,?_⟩
  rcases V7 start.2.2.2.2.1 with safe | vW
  ·rcases trace.l5 (by omega) (by omega) ordered start g safe with hh | hh
   ·exact j2 (ne (kr hh))
   ·obtain ⟨u,extra,m,mv,reply,all⟩:=hh
    refine ⟨u,q,mv,reply,?_⟩
    intro t ht
    obtain ⟨nt,B,f⟩:=all t ht
    exact ⟨nt,l+extra,p,f,B,m⟩
  ·obtain ⟨r,_,mv,reply,all⟩:=trace.qN hn zp0 start g vW
   refine ⟨w,r,mv,reply,?_⟩
   intro t ht
   obtain ⟨nt,y,i⟩:=all t ht
   exact ⟨nt,l,p+1,i,y,ordered⟩
 have v:z8 0 a d b₀:=⟨0,0,SX0.nil c A,c,x⟩
 simpa using XV (z8:=z8) (Exit:=fun _ w _ b=>Q7 k w b)
  j trans 0 a d b₀ v
private def z0b.P5 {s:ℕ}{a b:Point}
 (h:z0b s a b):
 |b.1-a.1|≤(s:ℤ)∧ |b.2-a.2|≤(s:ℤ):=by
 induction h with
 | nil=>simp
 | snoc run step ih=>
 obtain ⟨x,y⟩:=ih
 have x0:=abs_le.mp x
 have y0:=abs_le.mp y
 have dx:=abs_le.mp step.2.1
 have dy:=abs_le.mp step.2.2
 exact ⟨abs_le.mpr ⟨by omega,by omega⟩,abs_le.mpr ⟨by omega,by omega⟩⟩
private def T7 {n:ℕ}{w q b u:Point}
  (h:WMove n w q b u q):KAdj w u:=by
 rcases h with ⟨_,_,adj,_,_,_⟩ | ⟨_,_,_,_,sl⟩
 ·exact adj
 ·unfold Reach at sl
  rw [OMA.Bq.Dh] at sl
  rcases sl with ⟨_,hc⟩ | ⟨_,hc⟩ <;>
   exact hc.elim (fun a=>j2 (lt_irrefl _ a.1))
    (fun a=>j2 (lt_irrefl _ a.1))
def SX0.dG {n s l p:ℕ}{k:ℤ}{w₀ w q b:Point}
  (h:SX0 n k w₀ s l p w q b)(used:0< s)(small:¬ Far 5 w b):
  b.1≤k-5∧b.2≤k-5:=by
 cases h with
 | nil=>omega
 | @king s l p extra w q b u t prev go ha hb wm br nc=>
  rcases go with wide | cone
  ·exact j2 (small
    (z0d _ _ _ _ wide (ks (T7 wm)) br.2.1))
  ·have dx:=abs_le.mp br.2.1.2.1
   have dy:=abs_le.mp br.2.1.2.2
   unfold GR at cone
   omega
 | @yQ s l p w q b r t prev go vW out wm br nc=>
  rcases go with wide | cone
  ·exact j2 (small (z0d _ _ _ _ wide (kr rfl) br.2.1))
  ·have dx:=abs_le.mp br.2.1.2.1
   have dy:=abs_le.mp br.2.1.2.2
   unfold GR at cone
   omega
def SX0.Xr {n s:ℕ}{k:ℤ}{w₀ w q b:Point}
  (h:SX0 n k w₀ s 1 1 w q b):
  w.1-b.1≥3∧w.2-b.2≥3∧b.1≤k-4∧b.2≤k-4∧Far 6 w b:=by
 obtain ⟨i,u,r,c,A,g,B,y,_,run,shift⟩:=h.xO (by decide)
 obtain ⟨z,C,F,d,_⟩:=g.X7 (by decide) (by decide)
 have a:=g.summary.2.2.2.2.2.1 (by decide)
 have v:=h.summary.2.2.2.2.1
 have j:=h.summary.2.2.2.2.2.1 (by decide)
 have l:=abs_le.mp y.2.1
 have m:=abs_le.mp y.2.2
 rw [C] at l m
 dsimp at l m
 have x:Far 7 u c:=by
  rcases B with h | h
  ·exact h
  ·obtain ⟨G,H,_,_,t⟩:=h
   rcases t with t | t
   ·unfold Far at t
    unfold vP at d
    omega
   ·unfold vP at d
    omega
 have f:7≤ u.1-c.1∨7≤ u.2-c.2:=by
  unfold Far at x
  unfold vP at d
  omega
 have p:z≤vP u-5:=by
  unfold vP vV at a
  unfold vP
  omega
 have ⟨sx,sy⟩:=shift (by decide)
 have D:=abs_le.mp run.P5.1
 have E:=abs_le.mp run.P5.2
 unfold vV at v
 unfold vV vP at j
 unfold vP at p
 have J:(s-i-1:ℕ)+1=s-i:=by omega
 have e:((s-i-1:ℕ):ℤ)+1=((s-i:ℕ):ℤ):=by omega
 refine ⟨by omega,by omega,by omega,by omega,?_⟩
 unfold Far
 omega
def SX0.contact_roles {n s l p:ℕ}{k:ℤ}{w₀ w q b:Point}
  (h:SX0 n k w₀ s l p w q b)(hn:25≤n)
  (zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)(close:¬ Far 7 w b):
  ((s:ℤ)≤vP w)∨
  ((s:ℤ)≤vP w+1∧OnEdge n q∧(n%6=0→GS n k q)∧
   (Far 5 w b∨(b.1≤k-5∧b.2≤k-5)))∨
  ((s:ℤ)≤vP w+1∧vV w=vP w+1∧
   (∃ z:ℤ,q=(z,z)∧1≤z∧z≤vP w+1∧z<k)∧
   (Far 5 w b∨(b.1≤k-5∧b.2≤k-5)))∨
  ((s:ℤ)≤vP w+2∧vV w=vP w+1∧OnEdge n q∧
   w.1-b.1≥3∧w.2-b.2≥3∧b.1≤k-4∧b.2≤k-4∧Far 6 w b)∨
  ((s:ℤ)≤vP w+2∧n=30∧OnEdge n q∧
   BJ n b≤vP w+2-Jj n k+9∧
   (Far 5 w b∨(b.1≤k-5∧b.2≤k-5))):=by
 obtain ⟨_,m,f,_,_,a,edge⟩:=h.summary
 have i:=h.clock.1
 have g:=h.Jr hn zp0
 have zpb:0< s→Far 5 w b∨(b.1≤k-5∧b.2≤k-5):=by
  intro r
  by_cases e:Far 5 w b
  ·exact kr e
  ·exact ks (h.dG r e)
 by_cases t:p=0
 ·by_cases y:l=0
  ·exact kr (by omega)
  ·have d:l=1:=by omega
   exact ks (ks (kr
    ⟨by omega,a d,h.X7 d t,zpb (by omega)⟩))
 ·by_cases j:p=1
  ·by_cases A:l=0
   ·have u:SX0 n k w₀ s l 1 w q b:=by simpa only [j] using h
    exact ks (kr
     ⟨by omega,edge (by omega),u.k4,zpb (by omega)⟩)
   ·have d:l=1:=by omega
    have v:SX0 n k w₀ s 1 1 w q b:=by simpa only [d,j] using h
    exact ks (ks (ks (kr
     ⟨by omega,a d,edge (by omega),v.Xr⟩)))
  ·have c:=UL
     (show 2*k≤(n:ℤ)-1 by have:=zp0.1;omega)
     (show w.1≤k by have hh:=h.summary.2.2.2.2.1;unfold vV at hh;omega)
     (show w.2≤k by have hh:=h.summary.2.2.2.2.1;unfold vV at hh;omega) close
   obtain ⟨board,x,B,depth⟩:=h.aF hn zp0 (by omega) c
   exact ks (ks (ks (ks
    ⟨by omega,board,edge (by omega),depth,zpb (by omega)⟩)))
end OMA.BH
namespace OMA.BH
def EY (d:ℤ):ℤ:=if 0<d then 1 else if d<0 then -1 else 0
def XF (d δ M:ℤ)(a:-1≤ δ∧δ≤1)
 (hm:1≤M)(h: |d|≤M):
 |d-EY d+δ|≤M:=by
 obtain ⟨lo,hi⟩:=abs_le.mp h
 apply abs_le.mpr
 unfold EY
 split
 ·omega
 ·split <;> omega
inductive xP:ℕ→ ℤ→ ℤ→Prop
 | nil (d:ℤ):xP 0 d d
 | move {p d e f}:xP p d e→
  |f|≤ max 2 |e|→xP p d f
 | yQ {p d e f}:xP p d e→
  |f|≤ |e|+1→xP (p+1) d f
def xP.cap {p:ℕ}{d e:ℤ}(h:xP p d e)
 (hd: |d|≤2): |e|≤2+(p:ℤ):=by
 induction h with
 | nil=>omega
 | move h le ih=>omega
 | yQ h le ih=>omega
end OMA.BH
namespace OMA.BH
open OMA.S_oeis_a225552
def B9 (a b:ℤ):ℤ:=a+EY (b-a)
def DK (n:ℕ)(a b:ℤ):ℤ:=
 if a≠b then a else if a+1<n then a+1 else a-1
def Gw (w b:Point):Point:=
 (B9 w.1 b.1,B9 w.2 b.2)
private def Rk {n:ℕ}{a b:ℤ}(c:0≤a∧a<n)(d:0≤b∧b<n):
 (0≤B9 a b∧B9 a b<n)∧
 (-1≤a-B9 a b∧a-B9 a b≤1)∧
 (B9 a b=a↔a=b):=by
 unfold B9 EY
 split
 ·omega
 ·split <;> omega
private def Rj {n:ℕ}{a b:ℤ}(hn:2≤n)
  (c:0≤a∧a<n):
  (0≤DK n a b∧DK n a b<n)∧
  (-1≤a-DK n a b∧a-DK n a b≤1)∧
  DK n a b≠B9 a b:=by
 unfold DK B9 EY
 split
 ·split
  ·omega
  ·split <;> omega
 ·split <;> split <;> try split
  all_goals omega
def La {n:ℕ}{a b c:ℤ}(h: |b-a|≤1)
 (d:-1≤ c-b∧c-b≤1): |c-DK n a b|≤2:=by
 obtain ⟨lo,hi⟩:=abs_le.mp h
 apply abs_le.mpr
 unfold DK
 split
 ·omega
 ·split <;> omega
def K8 {n:ℕ}{a b:ℤ}(c:0≤a∧a<n)
 (d:0≤b∧b<n)
 (e:B9 a b=0∨B9 a b=(n:ℤ)-1): |b-a|≤1:=by
 apply abs_le.mpr
 unfold B9 EY at e
 split at e
 ·omega
 ·split at e <;> omega
def Oe {n:ℕ}{w b q:Point}
 (a:OnBoard n w)(c:OnBoard n b)
 (d:Gw w b=q)(edge:OnEdge n q):
 |b.1-w.1|≤1∨ |b.2-w.2|≤1:=by
 have e:=congrArg ku d
 have f:=congrArg kv d
 change B9 w.1 b.1=q.1 at e
 change B9 w.2 b.2=q.2 at f
 rcases edge with h | h | h | h
 ·exact kr (K8 ⟨a.1,a.2.1⟩ ⟨c.1,c.2.1⟩ (kr (e.trans h)))
 ·exact kr (K8 ⟨a.1,a.2.1⟩ ⟨c.1,c.2.1⟩ (ks (e.trans h)))
 ·exact ks (K8 ⟨a.2.2.1,a.2.2.2⟩ ⟨c.2.2.1,c.2.2.2⟩ (kr (f.trans h)))
 ·exact ks (K8 ⟨a.2.2.1,a.2.2.2⟩ ⟨c.2.2.1,c.2.2.2⟩ (ks (f.trans h)))
def jK {n:ℕ}{w q b:Point}(hn:2≤n)
  (m:OnBoard n w)(p:OnBoard n b)(hf:Far 7 w b):
  ∃ u,OnBoard n u∧KAdj w u∧u≠q∧
   (u=Gw w b∨(Gw w b=q∧
    ((|b.2-w.2|≤|b.1-w.1|∧u=(B9 w.1 b.1,DK n w.2 b.2))∨
     (|b.1-w.1|≤|b.2-w.2|∧u=(DK n w.1 b.1,B9 w.2 b.2))))):=by
 have B:0≤ w.1∧w.1<n:=⟨m.1,m.2.1⟩
 have C:0≤ w.2∧w.2<n:=⟨m.2.2.1,m.2.2.2⟩
 obtain ⟨x,g,i⟩:=Rk B ⟨p.1,p.2.1⟩
 obtain ⟨y,j,k⟩:=Rk C ⟨p.2.2.1,p.2.2.2⟩
 obtain ⟨D,c,s⟩:=Rj hn B (b:=b.1)
 obtain ⟨E,d,t⟩:=Rj hn C (b:=b.2)
 have sep:w≠b:=by
  intro e
  subst b
  unfold Far at hf
  omega
 have f:w≠Gw w b:=by
  intro e
  have F:w.1=B9 w.1 b.1:=congrArg ku e
  have G:w.2=B9 w.2 b.2:=congrArg kv e
  exact sep (kt (i.mp F.symm) (k.mp G.symm))
 by_cases a:Gw w b=q
 ·by_cases v: |b.2-w.2|≤|b.1-w.1|
  ·have H:w.1≠b.1:=by
    intro h
    have z: |b.1-w.1|=0:=by rw [h,sub_self,abs_zero]
    rw [z] at v
    obtain ⟨l,r⟩:=abs_le.mp v
    exact sep (kt h (by omega))
   let u:=(B9 w.1 b.1,DK n w.2 b.2)
   refine ⟨u,⟨x.1,x.2,E.1,E.2⟩,⟨?_,abs_le.mpr g,abs_le.mpr d⟩,?_,
    ks ⟨a,kr ⟨v,rfl⟩⟩⟩
   ·intro e
    exact H (i.mp (congrArg ku e).symm)
   ·intro e
    exact t (congrArg kv (e.trans a.symm))
  ·have A: |b.1-w.1|≤|b.2-w.2|:=by omega
   have J:w.2≠b.2:=by
    intro h
    have z: |b.2-w.2|=0:=by rw [h,sub_self,abs_zero]
    rw [z] at A
    obtain ⟨l,r⟩:=abs_le.mp A
    exact sep (kt (by omega) h)
   let u:=(DK n w.1 b.1,B9 w.2 b.2)
   refine ⟨u,⟨D.1,D.2,y.1,y.2⟩,⟨?_,abs_le.mpr c,abs_le.mpr j⟩,?_,
    ks ⟨a,ks ⟨A,rfl⟩⟩⟩
   ·intro e
    exact J (k.mp (congrArg kv e).symm)
   ·intro e
    exact s (congrArg ku (e.trans a.symm))
 ·exact ⟨_,⟨x.1,x.2,y.1,y.2⟩,⟨f,abs_le.mpr g,abs_le.mpr j⟩,a,kr rfl⟩
def z5 (n:ℕ)(w q b u:Point):Prop:=
 Gw w b=q∧
 ((|b.2-w.2|≤|b.1-w.1|∧u=(B9 w.1 b.1,DK n w.2 b.2))∨
  (|b.1-w.1|≤|b.2-w.2|∧u=(DK n w.1 b.1,B9 w.2 b.2)))
def y3 (n:ℕ)(w q b u:Point)(extra:ℕ):Prop:=
 (u=Gw w b∧extra=0)∨
 (z5 n w q b u∧
  ((OnEdge n q∧extra=0)∨(¬OnEdge n q∧extra=1)))
inductive CX0 (n:ℕ)(w₀ q₀ b₀:Point):ℕ→ ℕ→ ℕ→Point→Point→Point→Prop
 | nil:Start n w₀ q₀ b₀→ CX0 n w₀ q₀ b₀ 0 0 0 w₀ q₀ b₀
 | king {s p j extra:ℕ} {w q b u t:Point}:
  CX0 n w₀ q₀ b₀ s p j w q b→Far 7 w b→y3 n w q b u extra→
  WMove n w q b u q→BMove n u q b t→t≠q→
  CX0 n w₀ q₀ b₀ (s+1) p (j+extra) u q t
 | yQ {s p j:ℕ} {w q b r t:Point}:
  CX0 n w₀ q₀ b₀ s p j w q b→Far 7 w b→KAdj b q→
  OnEdge n r→Far (n/2:ℕ) r b→WMove n w q b w r→
  BMove n w r b t→t≠r→
  CX0 n w₀ q₀ b₀ (s+1) (p+1) j w r t
def CX0.play {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b)(hn:4≤n)
  (start:Start n w q b)(active:Far 7 w b):
  ∃ u r p' j',WMove n w q b u r∧(∃ t,BMove n u r b t)∧
   ∀ t,BMove n u r b t→t≠r∧Start n u r t∧
    CX0 n w₀ q₀ b₀ (s+1) p' j' u r t∧Far 5 u t:=by
 have m:Far 4 w b:=by unfold Far at*;omega
 have v:Far 3 w b:=by unfold Far at*;omega
 rcases V7 start.2.2.2.2.1 with safe | vW
 ·obtain ⟨u,on,c,i,d⟩:=jK (q:=q) (by omega) start.1 start.2.2.1 active
  obtain ⟨extra,e⟩:∃ extra,y3 n w q b u extra:=by
   rcases d with k | k
   ·exact ⟨0,kr ⟨k,rfl⟩⟩
   ·by_cases l:OnEdge n q
    ·exact ⟨0,ks ⟨k,kr ⟨l,rfl⟩⟩⟩
    ·exact ⟨1,ks ⟨k,ks ⟨l,rfl⟩⟩⟩
  obtain ⟨mv,reply,all⟩:=z0j n w q b u (by omega) start c on i m safe
  refine ⟨u,q,p,j+extra,mv,reply,?_⟩
  intro t a
  obtain ⟨f,st⟩:=all t a
  exact ⟨f,st,CX0.king h active e mv a f,
   z0d w u b t active (ks c) a.2.1⟩
 ·obtain ⟨r,mv,on,g,reply,all⟩:=safe_park n w q b hn start v vW
  refine ⟨w,r,p+1,j,mv,reply,?_⟩
  intro t a
  obtain ⟨f,st,_⟩:=all t a
  exact ⟨f,st,CX0.yQ h active vW on g mv a f,
   z0d w w b t active (kr rfl) a.2.1⟩
private def nL {n:ℕ}{w q b u:Point}(c:WMove n w q b u q):KAdj w u:=by
 rcases c with ⟨_,_,adj,_,_,_⟩ | ⟨_,_,_,_,sl⟩
 ·exact adj
 ·unfold Reach at sl
  rw [OMA.Bq.Dh] at sl
  rcases sl with ⟨_,hc⟩ | ⟨_,hc⟩ <;>
   exact hc.elim (fun a=>j2 (lt_irrefl _ a.1))
    (fun a=>j2 (lt_irrefl _ a.1))
def CX0.kP {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b)(used:0< s):Far 5 w b:=by
 cases h with
 | nil=>omega
 | king tr wide choice mv rep nc=>
  exact z0d _ _ _ _ wide (ks (nL mv)) rep.2.1
 | yQ tr wide vW on far mv rep nc=>
  exact z0d _ _ _ _ wide (kr rfl) rep.2.1
private def GK (r w b:ℤ):Prop:=
 (3≤b-w→ r≤B9 w b)∧(3≤ w-b→B9 w b≤ r)
private def SK (r w b:ℤ):Prop:=
 (3≤b-w→ r≤ w)∧(3≤ w-b→w≤ r)
private def lT (a b:ℤ):-1≤B9 a b-a∧B9 a b-a≤1:=by
 unfold B9 EY
 split
 ·omega
 ·split <;> omega
def KM {a b c M:ℤ}
  (d:-1≤ c-b∧c-b≤1)(m:1≤M)(h: |b-a|≤M):
  |c-B9 a b|≤M:=by
 have eq:c-B9 a b=(b-a)-EY (b-a)+(c-b):=by
  unfold B9
  omega
 rw [eq]
 exact XF (b-a) (c-b) M d m h
private def PY {a b c:ℤ}(d:-1≤ c-b∧c-b≤1):
 (3≤ c-B9 a b→3≤b-a)∧(3≤B9 a b-c→3≤a-b):=by
 unfold B9 EY
 split
 ·omega
 ·split <;> omega
private def TY {r a b:ℤ}(h:SK r a b):GK r a b:=by
 unfold SK at h
 unfold GK B9 EY
 split
 ·omega
 ·split <;> omega
private def YN {r a b c:ℤ}(h:GK r a b)
 (d:-1≤ c-b∧c-b≤1):SK r (B9 a b) c:=
 ⟨fun f=>h.1 ((PY d).1 f),fun f=>h.2 ((PY d).2 f)⟩
private def V0 {n:ℕ}{a b c:ℤ}(d:-1≤ c-b∧c-b≤1):
  GK (B9 a b) (DK n a b) c:=by
 by_cases h:a=b
 ·have q: |c-DK n a b|≤2:=
   La (by rw [h,sub_self,abs_zero];decide) d
  have bounds:=abs_le.mp q
  unfold GK
  omega
 ·simp only [GK,DK,if_pos h]
  constructor
  ·intro e
   have p:0<b-a:=by omega
   have q:0< c-a:=by omega
   simp only [B9,EY,if_pos p,if_pos q,le_refl]
  ·intro e
   have g:¬0<b-a:=by omega
   have i:b-a<0:=by omega
   have j:¬0< c-a:=by omega
   have f:c-a<0:=by omega
   simp only [B9,EY,if_neg g,if_pos i,if_neg j,if_pos f,le_refl]
private def QX {a b c:ℤ}(h:7≤b-a∨7≤a-b)
 (d:-1≤ c-b∧c-b≤1):
 GK (B9 a b) (B9 a b) c∧
  B9 (B9 a b) c≠B9 a b:=by
 have e:=lT a b
 refine ⟨TY ⟨fun _=>le_rfl,fun _=>le_rfl⟩,?_⟩
 unfold B9 EY
 split
 ·omega
 ·split <;> omega
private def Wr {w b:Point}(h:Far 7 w b):
  7≤|b.1-w.1|∨7≤|b.2-w.2|:=by
 by_cases a:7≤|b.1-w.1|
 ·exact kr a
 ·right
  by_contra hy
  have c:=abs_le.mp (show |b.1-w.1|≤6 by omega)
  have d:=abs_le.mp (show |b.2-w.2|≤6 by omega)
  unfold Far at h
  omega
private def N5 {a b:ℤ}(h:7≤|b-a|):7≤b-a∨7≤a-b:=by
 by_cases pos:0≤b-a
 ·left
  rwa [abs_of_nonneg pos] at h
 ·right
  have c:b-a<0:=by omega
  rw [abs_of_neg c] at h
  omega
private def Rw {r a b:ℤ}(h:SK r a b)(hr:7≤|b-a|):
 B9 a b≠r:=by
 have c:=N5 hr
 unfold SK at h
 unfold B9 EY
 split
 ·omega
 ·split <;> omega
def Yx (n:ℕ)(w b u:Point):Prop:=
 (|b.2-w.2|≤|b.1-w.1|∧u=(B9 w.1 b.1,DK n w.2 b.2))∨
 (|b.1-w.1|≤|b.2-w.2|∧u=(DK n w.1 b.1,B9 w.2 b.2))
def ML (q w b:Point):Prop:=
 GK q.1 w.1 b.1∧GK q.2 w.2 b.2∧
 (Far 7 w b→Gw w b≠q)
def Vh {n:ℕ}{w q b u t:Point}
  (h:Far 7 w b)(eq:Gw w b=q)
  (f:Yx n w b u)(d:KAdj b t):ML q u t:=by
 have dx:=abs_le.mp d.2.1
 have dy:=abs_le.mp d.2.2
 have a:-1≤t.1-b.1∧t.1-b.1≤1:=by omega
 have c:-1≤t.2-b.2∧t.2-b.2≤1:=by omega
 have far:=Wr h
 subst q
 rcases f with ⟨big,rfl⟩ | ⟨big,rfl⟩
 ·have keep:=QX (N5 (show 7≤|b.1-w.1| by omega)) a
  refine ⟨keep.1,V0 c,fun _ e=>keep.2 ?_⟩
  exact congrArg ku e
 ·have keep:=QX (N5 (show 7≤|b.2-w.2| by omega)) c
  refine ⟨V0 a,keep.1,fun _ e=>keep.2 ?_⟩
  exact congrArg kv e
def RG {q w b t:Point}
 (h:ML q w b)(d:KAdj b t):
 ML q (Gw w b) t:=by
 have dx:=abs_le.mp d.2.1
 have dy:=abs_le.mp d.2.2
 have a:-1≤t.1-b.1∧t.1-b.1≤1:=by omega
 have c:-1≤t.2-b.2∧t.2-b.2≤1:=by omega
 have x:=YN h.1 a
 have y:=YN h.2.1 c
 refine ⟨TY x,TY y,?_⟩
 intro f eq
 rcases Wr f with f | f
 ·exact Rw x f (congrArg ku eq)
 ·exact Rw y f (congrArg kv eq)
def CX0.Jv {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b):
  j≤1∧p+j≤ s∧(0<p→OnEdge n q)∧(p=0→0<j→ML q w b):=by
 induction h with
 | nil _=>exact ⟨by decide,by decide,by omega,by omega⟩
 | @king s p j extra w q b u t tr active choice mv rep nc ih=>
  obtain ⟨d,spent,edge,a⟩:=ih
  rcases choice with ⟨rfl,rfl⟩ | ⟨⟨eq,shape⟩,⟨he,rfl⟩ | ⟨he,rfl⟩⟩
  ·exact ⟨by omega,by omega,edge,fun hp hpos=>
    RG (a hp (by omega)) rep.2.1⟩
  ·refine ⟨by omega,by omega,edge,?_⟩
   intro hp hpos
   exact j2 ((a hp (by omega)).2.2 active eq)
  ·have hp:p=0:=by by_contra hz;exact he (edge (by omega))
   have c:j=0:=by by_contra hz;exact (a hp (by omega)).2.2 active eq
   exact ⟨by omega,by omega,edge,fun _ _=>Vh active eq shape rep.2.1⟩
 | yQ tr active vW edge distance mv rep nc ih=>
  exact ⟨ih.1,by have:=ih.2.1;omega,fun _=>edge,by omega⟩
def CX0.X6 {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b):OnBoard n w∧OnBoard n b:=by
 induction h with
 | nil st=>exact ⟨st.1,st.2.2.1⟩
 | king tr active choice mv rep nc ih=>
  refine ⟨?_,rep.1⟩
  rcases mv with h | h
  ·exact h.2.1
  ·simpa only [h.1] using ih.1
 | yQ tr active vW edge distance mv rep nc ih=>
  exact ⟨ih.1,rep.1⟩
private def Xf (edge:Prop)(p j:ℕ)(a b:ℤ):Prop:=
 |b-a|≤2+(p:ℤ)∧(¬edge→j=0→ |b-a|≤1)
private def dL (s p j:ℕ)(c a b:ℤ):Prop:=
 (2≤b-a∧(s:ℤ)-p-j≤a-c)∨(2≤a-b∧(s:ℤ)-p-j≤c-a)
def vQ (edge:Prop)(s p j:ℕ)(c a b:ℤ):Prop:=
 |a-c|≤(s:ℤ)-p∧(Xf edge p j a b∨dL s p j c a b)
private def Z8 (edge:Prop)(a b:ℤ):vQ edge 0 0 0 a a b:=by
 refine ⟨by simp,?_⟩
 by_cases small: |b-a|≤1
 ·exact kr ⟨by omega,fun _ _=>small⟩
 ·right
  unfold dL
  by_cases c:0≤b-a
  ·rw [abs_of_nonneg c] at small
   omega
  ·rw [abs_of_neg (show b-a<0 by omega)] at small
   omega
private def Oo {k l:Prop}{s p j S P J:ℕ}
  {g a b u c δ:ℤ}(h:vQ k s p j g a b)
  (q:δ≤1)(king:-δ≤ u-a∧u-a≤δ)(n:-1≤ c-b∧c-b≤1)
  (r:(S:ℤ)-P=(s:ℤ)-p+δ)
  (near:Xf k p j a b→Xf l P J u c)
  (m:2≤b-a→(S:ℤ)-P-J≤(s:ℤ)-p-j+(u-a))
  (i:2≤a-b→(S:ℤ)-P-J≤(s:ℤ)-p-j+(a-u)):
  vQ l S P J g u c:=by
 have d:=abs_le.mp h.1
 refine ⟨abs_le.mpr ⟨by omega,by omega⟩,?_⟩
 rcases h.2 with small | large
 ·exact kr (near small)
 ·by_cases f: |c-u|≤1
  ·exact kr ⟨by omega,fun _ _=>f⟩
  ·right
   rcases large with ⟨positive,pay⟩ | ⟨negative,pay⟩
   ·have e:0≤ c-u:=by omega
    rw [abs_of_nonneg e] at f
    exact kr ⟨by omega,by have:=m positive;omega⟩
   ·have e:0≤ u-c:=by omega
    have a: |c-u|=u-c:=by simpa [abs_sub_comm] using abs_of_nonneg e
    rw [a] at f
    exact ks ⟨by omega,by have:=i negative;omega⟩
private def L8 {e:Prop}{s p j extra:ℕ}{f a b c:ℤ}
  (h:vQ e s p j f a b)(d:-1≤ c-b∧c-b≤1):
  vQ e (s+1) p (j+extra) f (B9 a b) c:=by
 refine Oo h (δ:=1) (by decide) ?_ d (by omega) ?_ ?_ ?_
 ·unfold B9 EY
  split
  ·omega
  ·split <;> omega
 ·intro hn
  exact ⟨KM d (by omega) hn.1,fun he h0=>
   KM d (by decide) (hn.2 he (by omega))⟩
 ·intro g
  unfold B9 EY
  rw [if_pos (show 0<b-a by omega)]
  omega
 ·intro g
  unfold B9 EY
  rw [if_neg (show ¬0<b-a by omega),if_pos (show b-a<0 by omega)]
  omega
private def P6 (n:ℕ)(a b:ℤ):
 -1≤DK n a b-a∧DK n a b-a≤1:=by
 unfold DK
 split
 ·omega
 ·split <;> omega
private def dM {n s p j:ℕ}{e:Prop}{f a b c:ℤ}
  (h:vQ e s p j f a b)(edge:e)(small: |b-a|≤1)
  (d:-1≤ c-b∧c-b≤1):
  vQ e (s+1) p (j+0) f (DK n a b) c:=by
 have m:=La (n:=n) small d
 have lo:=abs_le.mp small
 exact Oo h (δ:=1) (by decide) (P6 n a b) d (by omega)
  (fun _=>⟨by omega,fun absurd _=>(absurd edge).elim⟩)
  (fun _=>by omega) (fun _=>by omega)
private def Z7 {n s:ℕ}{e:Prop}{f a b c:ℤ}
  (h:vQ e s 0 0 f a b)(edge:¬e)
  (d:-1≤ c-b∧c-b≤1):
  vQ e (s+1) 0 (0+1) f (DK n a b) c:=by
 refine Oo h (δ:=1) (by decide) (P6 n a b) d (by omega) ?_ ?_ ?_
 ·intro small
  have m:=La (n:=n) (small.2 edge rfl) d
  exact ⟨by omega,by omega⟩
 ·intro g
  rw [DK,if_pos (show a≠b by omega)]
  omega
 ·intro g
  rw [DK,if_pos (show a≠b by omega)]
  omega
private def dN {s p j:ℕ}{e f:Prop}{g a b c:ℤ}
  (h:vQ e s p j g a b)(edge:f)
  (d:-1≤ c-b∧c-b≤1):
  vQ f (s+1) (p+1) j g a c:=by
 refine Oo h (δ:=0) (by decide) (by omega) d (by omega) ?_
  (fun _=>by omega) (fun _=>by omega)
 intro small
 have lo:=abs_le.mp small.1
 exact ⟨abs_le.mpr ⟨by omega,by omega⟩,fun absurd _=>(absurd edge).elim⟩
def CX0.axis_accounts {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b):
  vQ (OnEdge n q) s p j w₀.1 w.1 b.1∧
   vQ (OnEdge n q) s p j w₀.2 w.2 b.2:=by
 induction h with
 | nil _=>exact ⟨Z8 _ _ _,Z8 _ _ _⟩
 | @king s p j extra w q b u t tr active choice mv rep nc ih=>
  obtain ⟨l,r⟩:=ih
  have xx:=abs_le.mp rep.2.1.2.1
  have yy:=abs_le.mp rep.2.1.2.2
  have dx:-1≤t.1-b.1∧t.1-b.1≤1:=by omega
  have dy:-1≤t.2-b.2∧t.2-b.2≤1:=by omega
  rcases choice with ⟨rfl,rfl⟩ | ⟨⟨ob,geo⟩,⟨edge,rfl⟩ | ⟨inner,rfl⟩⟩
  ·exact ⟨L8 l dx,L8 r dy⟩
  ·have board:=tr.X6
   have c:=Oe board.1 board.2 ob edge
   rcases geo with ⟨bound,rfl⟩ | ⟨bound,rfl⟩
   ·exact ⟨L8 l dx,dM r edge (by omega) dy⟩
   ·exact ⟨dM l edge (by omega) dx,L8 r dy⟩
  ·obtain ⟨_,_,d,a⟩:=tr.Jv
   have hp:p=0:=by by_contra h;exact inner (d (by omega))
   have e:j=0:=by by_contra h;exact (a hp (by omega)).2.2 active ob
   subst p
   subst j
   rcases geo with ⟨_,rfl⟩ | ⟨_,rfl⟩
   ·exact ⟨L8 l dx,Z7 r inner dy⟩
   ·exact ⟨Z7 l inner dx,L8 r dy⟩
 | @yQ s p j w q b r t tr active vW edge distance mv rep nc ih=>
  have xx:=abs_le.mp rep.2.1.2.1
  have yy:=abs_le.mp rep.2.1.2.2
  exact ⟨dN ih.1 edge (by omega),dN ih.2 edge (by omega)⟩
def vQ.DX0 {e:Prop}{s p j:ℕ}{a₀ a b:ℤ}
 (h:vQ e s p j a₀ a b): |a-a₀|≤(s:ℤ)-p:=h.1
def vQ.critical {e:Prop}{s p j:ℕ}{a₀ a b:ℤ}
  (h:vQ e s p j a₀ a b)(few:p≤2)(critical:5≤|b-a|):
  (0<b-a∧(s:ℤ)-p-j≤a-a₀)∨(0<a-b∧(s:ℤ)-p-j≤a₀-a):=by
 rcases h.2 with small | (⟨pos,pay⟩ | ⟨neg,pay⟩)
 ·have:=small.1
  omega
 ·exact kr ⟨by omega,pay⟩
 ·exact ks ⟨by omega,pay⟩
private def z0l' (a b:ℤ):-1≤B9 a b-a∧B9 a b-a≤1:=by
 unfold B9 EY
 split
 ·omega
 ·split <;> omega
def y3.YP {n extra:ℕ}{w q b u:Point}
  (choice:y3 n w q b u extra):
  (-1≤ u.1-w.1∧u.1-w.1≤1)∧(-1≤ u.2-w.2∧u.2-w.2≤1):=by
 rcases choice with ⟨rfl,_⟩ | ⟨⟨_,choice⟩,_⟩
 ·exact ⟨z0l' _ _,z0l' _ _⟩
 ·rcases choice with ⟨_,rfl⟩ | ⟨_,rfl⟩
  ·exact ⟨z0l' _ _,P6 _ _ _⟩
  ·exact ⟨P6 _ _ _,z0l' _ _⟩
private def Jk {e:Prop}{s p j:ℕ}{d a b u c:ℤ}
  (h:vQ e s p j d a b)(g:p≤2)(spent:p+j≤ s)
  (f:7≤b-a∨7≤a-b)(l:-1≤ u-a∧u-a≤1)
  (i:-1≤ c-b∧c-b≤1)(k:-5≤ c-u∧c-u≤5):
  (c-u=5∧d+1≤ u)∨(u-c=5∧u+1≤d):=by
 have critical:5≤|b-a|:=by
  rcases f with h | h
  ·rw [abs_of_nonneg (show 0≤b-a by omega)]
   omega
  ·rw [abs_of_neg (show b-a<0 by omega)]
   omega
 rcases h.critical g critical with ⟨pos,pay⟩ | ⟨neg,pay⟩
 ·exact kr ⟨by omega,by omega⟩
 ·exact ks ⟨by omega,by omega⟩
def CX0.contact_five_progress {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b)(used:0< s)(few:p≤2)(close:¬ Far 6 w b):
  ((b.1-w.1=5∧w₀.1+1≤ w.1)∨(w.1-b.1=5∧w.1+1≤ w₀.1))∨
   ((b.2-w.2=5∧w₀.2+1≤ w.2)∨(w.2-b.2=5∧w.2+1≤ w₀.2)):=by
 cases h with
 | nil=>omega
 | @king s p j extra w q b u t tr wide choice mv rep nc=>
  obtain ⟨c,d⟩:=tr.axis_accounts
  obtain ⟨dx,dy⟩:=choice.YP
  have bx:=abs_le.mp rep.2.1.2.1
  have byy:=abs_le.mp rep.2.1.2.2
  have spent:=tr.Jv.2.1
  unfold Far at close
  rcases wide with a | a | a | a
  ·exact kr (Jk c few spent (ks a) dx (by omega) (by omega))
  ·exact kr (Jk c few spent (kr a) dx (by omega) (by omega))
  ·exact ks (Jk d few spent (ks a) dy (by omega) (by omega))
  ·exact ks (Jk d few spent (kr a) dy (by omega) (by omega))
 | yQ tr wide vW edge far mv rep nc=>
  have bx:=abs_le.mp rep.2.1.2.1
  have byy:=abs_le.mp rep.2.1.2.2
  unfold Far at wide close
  omega
def CX0.Kj {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
 (h:CX0 n w₀ q₀ b₀ s p j w q b)(hp:0<p):OnEdge n q:=by
 induction h with
 | nil=>omega
 | king trace ok move wm br nc ih=>exact ih hp
 | yQ trace ok thr on far wm br nc ih=>exact on
def CX0.xO {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b)(hp:0<p):
  ∃ (i j₀:ℕ) (u r c:Point),i< s∧
   CX0 n w₀ q₀ b₀ i (p-1) j₀ u r c∧KAdj c r∧
   Far (n/2:ℕ) q c∧z0b (s-i) c b:=by
 induction h with
 | nil=>omega
 | @king s p j extra w q b u t trace ok choice wm br nc ih=>
  obtain ⟨i,j₀,v,r,c,d,a,vW,far,run⟩:=ih hp
  refine ⟨i,j₀,v,r,c,by omega,a,vW,far,?_⟩
  rw [show s+1-i=s-i+1 by omega]
  exact z0b.snoc run br.2.1
 | @yQ s p j w q b r t trace ok vW edge far wm br nc ih=>
  exact ⟨s,j,w,q,b,by omega,by simpa using trace,vW,far,
   by simpa using z0b.snoc (z0b.nil b) br.2.1⟩
def CX0.S6 {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
 (h:CX0 n w₀ q₀ b₀ s p j w q b)(hp:2≤p):
 n/2≤ s∧BJ n b≤(s:ℤ)-((n/2:ℕ):ℤ)+2:=by
 obtain ⟨i,t,u,r,c,hi,l,a,_,e⟩:=h.xO (by omega)
 obtain ⟨k,v,x,z,d,A,y,m,f,g⟩:=l.xO (by omega)
 have B:=JO g f a
 have eq:=JJ (l.Kj (by omega)) a e
 exact ⟨by omega,by omega⟩
def CX0.k3 {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
 (h:CX0 n w₀ q₀ b₀ s p j w q b)(clock:(s:ℤ)+3≤((n/2:ℕ):ℤ)):
 p≤1:=by
 by_contra hh
 have a:=(h.S6 (by omega)).1
 omega
end OMA.BH
namespace OMA.BH
def NR {n k a w b d e t p j:ℤ}
 (zp0:2*k+1≤n)
 (start:k-1≤a∧a≤k+1)
 (depth:e≤b∧e≤n-1-b)
 (c:(w-b=d∧t-p-j≤a-w)∨(b-w=d∧t-p-j≤ w-a)):
 t+d+e≤n-1-k+1+p+j:=by
 rcases c with h | h <;> omega
def z0t {n:ℕ}{k:ℤ}{a w b:Point}
  {d t p j:ℤ}(zp0:2*k+1≤n)
  (start:k-1≤ a.1∧a.1≤k+1∧k-1≤ a.2∧a.2≤k+1)
  (c:
   ((w.1-b.1=d∧t-p-j≤ a.1-w.1)∨(b.1-w.1=d∧t-p-j≤ w.1-a.1))∨
   ((w.2-b.2=d∧t-p-j≤ a.2-w.2)∨(b.2-w.2=d∧t-p-j≤ w.2-a.2))):
  t+d+BJ n b≤(n:ℤ)-1-k+1+p+j:=by
 have e:BJ n b≤b.1∧BJ n b≤(n:ℤ)-1-b.1:=by
  unfold BJ
  omega
 have f:BJ n b≤b.2∧BJ n b≤(n:ℤ)-1-b.2:=by
  unfold BJ
  omega
 rcases c with x | y
 ·exact NR zp0 ⟨start.1,start.2.1⟩ e x
 ·exact NR zp0 ⟨start.2.2.1,start.2.2.2⟩ f y
end OMA.BH
namespace OMA.BH
open OMA.S_oeis_a225552
def Gv (w b:Point):ℤ:=
 max |b.1-w.1| |b.2-w.2|
def G8 (d:ℤ)(w b:Point):Far d w b↔d≤Gv w b:=by
 unfold Far Gv
 by_cases a:0≤b.1-w.1 <;> by_cases hy:0≤b.2-w.2
 all_goals
 first | rw [abs_of_nonneg a] | rw [abs_of_neg (lt_of_not_ge a)]
 first | rw [abs_of_nonneg hy] | rw [abs_of_neg (lt_of_not_ge hy)]
 omega
private def QN {E:Prop}{s p j:ℕ}{a w b d:ℤ}
  (axis:vQ E s p j a w b)(c:p≤2)
  (f:5≤d)(e: |b-w|=d):
  (w-b=d∧(s:ℤ)-p-j≤ a-w)∨(b-w=d∧(s:ℤ)-p-j≤ w-a):=by
 rcases axis.critical c (by omega:5≤|b-w|) with ⟨pos,h⟩ | ⟨neg,h⟩
 ·rw [abs_of_pos pos] at e
  exact ks ⟨e,h⟩
 ·rw [abs_of_neg (by omega:b-w<0)] at e
  exact kr ⟨by omega,h⟩
def CX0.contact_clock {n s p j:ℕ}{k:ℤ}{w₀ q₀ b₀ w q b:Point}
 (h:CX0 n w₀ q₀ b₀ s p j w q b)(zp0:2*k+1≤n)
 (central:k-1≤ w₀.1∧w₀.1≤k+1∧k-1≤ w₀.2∧w₀.2≤k+1)
 (few:p≤2)(gap:Far 5 w b):
 (s:ℤ)+Gv w b+BJ n b≤(n:ℤ)-1-k+1+p+j:=by
 have a:=(G8 5 w b).mp gap
 have c:=h.axis_accounts
 apply z0t zp0 central
 by_cases d: |b.2-w.2|≤|b.1-w.1|
 ·exact kr (QN c.1 few a (by unfold Gv;omega))
 ·exact ks (QN c.2 few a (by unfold Gv;omega))
def CX0.YI {n s p j:ℕ}{k:ℤ}{w₀ q₀ b₀ w q b:Point}
 (h:CX0 n w₀ q₀ b₀ s p j w q b)
 (zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)
 (central:k-1≤ w₀.1∧w₀.1≤k+1∧k-1≤ w₀.2∧w₀.2≤k+1):
 p≤2:=by
 induction h with
 | nil=>omega
 | king tr wide choice mv rep nc ih=>exact ih
 | @yQ s p j w q b r t tr wide th on far mv rep nc ih=>
 have e:=tr.contact_clock zp0.1 central ih (by unfold Far at*;omega)
 have f:=tr.Jv.1
 have c:=(G8 7 w b).mp wide
 have board:=tr.X6.2
 have depth:0≤BJ n b:=by unfold BJ OnBoard at*;omega
 have a:(s:ℤ)+3≤((n/2:ℕ):ℤ):=by omega
 have d:=tr.k3 a
 omega
def z0x {n T:ℕ}{k:ℤ}{a c b₀:Point}
  (hn:25≤n)(zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)
  (central:k-1≤ a.1∧a.1≤k+1∧k-1≤ a.2∧a.2≤k+1)
  (start:Start n a c b₀)(D:(n:ℤ)-1-k≤T)
  (d:∀ s p j w q b,CX0 n a c b₀ s p j w q b→
   Start n w q b→ ¬ Far 7 w b→Win n (T-s) w q b):
  Win n T a c b₀:=by
 let z8 (s:ℕ) (w q b:Point):=
  ∃ p j,CX0 n a c b₀ s p j w q b∧Start n w q b
 have i:∀ s w q b,z8 s w q b→ ¬ Far 7 w b→Win n (T-s) w q b:=by
  rintro s w q b ⟨p,j,h,start⟩ active
  exact d s p j w q b h start active
 have l:∀ s w q b,z8 s w q b→ ¬ (¬ Far 7 w b)→
   s<T∧∃ u r,WMove n w q b u r∧(∃ t,BMove n u r b t)∧
    ∀ t,BMove n u r b t→t≠r∧z8 (s+1) u r t:=by
  rintro s w q b ⟨p,j,h,start⟩ active
  have e:Far 7 w b:=Classical.byContradiction active
  have x:=h.YI zp0 central
  have E:=h.Jv.1
  have F:=(G8 7 w b).mp e
  have v:=h.contact_clock zp0.1 central x (by unfold Far at*;omega)
  have board:=start.2.2.1
  have G:0≤BJ n b:=by unfold BJ OnBoard at*;omega
  obtain ⟨u,r,y,z,move,f,all⟩:=h.play (by omega) start e
  refine ⟨by omega,u,r,move,f,?_⟩
  intro A hr
  obtain ⟨B,C,g,_⟩:=all A hr
  exact ⟨B,y,z,g,C⟩
 have m:z8 0 a c b₀:=⟨0,0,CX0.nil start,start⟩
 simpa using XV (z8:=z8) (Exit:=fun _ w _ b=> ¬ Far 7 w b)
  i l 0 a c b₀ m
def z0z {n T:ℕ}{k:ℤ}{c g b₀:Point}
 (hn:25≤n)(zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)
 (B:n+1≤T)(x:c.1≤k∧c.2≤k)(m:c.1≤ c.2)
 (e:Start n c g b₀)
 (y:∀ s l p w q b,SX0 n k c s l p w q b→
  Start n w q b→ ¬ WX0 k w b→Win n (T-s) w q b)
 (z:∀ s₀ l p₀ u r a,SX0 n k c s₀ l p₀ u r a→
  k-1≤ u.1→k-1≤ u.2→Far 7 u a→
  ∀ s p j w q b,CX0 n u r a s p j w q b→
  Start n w q b→ ¬ Far 7 w b→Win n (T-(s₀+s)) w q b):
 Win n T c g b₀:=by
 apply z0y hn zp0 (by omega) x m e
 intro s₀ l p₀ u r a d start t h
 rcases z0r h with ⟨stop,_⟩ | ⟨cx,cy,far⟩
 ·exact y s₀ l p₀ u r a d start stop
 have v:=d.clock.2
 have first:=d.summary.2.2.2.1
 have upper:=d.summary.2.2.2.2.1
 have C:=d.Jr hn zp0
 have ux:u.1≤k:=by unfold vV at upper;omega
 have uy:u.2≤k:=by unfold vV at upper;omega
 apply z0x hn zp0 ⟨cx,by omega,cy,by omega⟩ start (by omega)
 intro s p j w q b i A f
 have paid:=z s₀ l p₀ u r a d cx cy far s p j w q b i A f
 simpa [Nat.sub_sub] using paid
abbrev z08 (n:ℕ):ℕ:=2*n-3+(n+1)/2-n/6
def z0n
  (e:∀ n:ℕ,25≤n→ ∀ a s l p w q b,
   SX0 n (((n-1)/2:ℕ):ℤ) a s l p w q b→
   Start n w q b→ ¬ WX0 (((n-1)/2:ℕ):ℤ) w b→
   Win n (z08 n-s) w q b)
  (f:∀ n:ℕ,25≤n→ ∀ a s₀ l p₀ u r b₀,
   SX0 n (((n-1)/2:ℕ):ℤ) a s₀ l p₀ u r b₀→
   (((n-1)/2:ℕ):ℤ)-1≤ u.1→(((n-1)/2:ℕ):ℤ)-1≤ u.2→Far 7 u b₀→
   ∀ s p j w q b,CX0 n u r b₀ s p j w q b→
   Start n w q b→ ¬ Far 7 w b→Win n (z08 n-(s₀+s)) w q b):
  ∀ n:ℕ,24<n→ ∀ w q b,Start n w q b→
   (∃ k,Win n k w q b)→Win n (z08 n) w q b:=by
 intro n hn w q b g h
 apply OMA.Bq.z0o n _ w q b g h
 intro a r z c order half _
 have d:2*(((n-1)/2:ℕ):ℤ)+1≤n∧
   (n:ℤ)≤2*(((n-1)/2:ℕ):ℤ)+2:=by omega
 have cap:a.1≤(((n-1)/2:ℕ):ℤ)∧a.2≤(((n-1)/2:ℕ):ℤ):=by omega
 have i:n+1≤ z08 n:=by unfold z08;omega
 exact z0z (by omega) d i cap order c
  (e n (by omega) a) (f n (by omega) a)
end OMA.BH
namespace Bn.AY
open Bn.D9 OMA.Bq OMA.S_oeis_a225552
def RZ {a:Type}(A:GI→ a)(n:Nat)(b:Square)(i:Point):=
 (L9 n b i).map fun (fx,fy,sw,p,k)=>(fx,fy,sw,p,A k)
structure xG (A D:Plane)(n m:Nat)(b B:Square):Prop where
 hn:25≤n
 hm:25≤ m
 hf:FI n b
 hF:FI m B
 clock:B3 m B≤B3 n b
 axes:BZ 9 n (A8 b).1=BZ 9 m (A8 B).1∧
 BZ 9 n (A8 b).2=BZ 9 m (A8 B).2
 here:A (Dp n b)=D (Dp m B)
 next:∀ i:Point,-1≤ i.1∧i.1≤1→ -1≤ i.2∧i.2≤1→
 RZ A n b i=RZ D m B i
def y9 (A:Plane)(n:Nat)(b:Square):Prop:=
 ∃ m B D,xG A D n m b B∧U5 D m B
def z04 (A:Plane):Prop:=∀ n b,25≤n→FI n b→y9 A n b
variable {n m:Nat} {b B:Square} {A D:Plane}
def xG.tZ (A:Plane)(r:GI→GI)
  (hn:25≤n)(hm:25≤ m)(hf:FI n b)(hF:FI m B)
  (clock:B3 m B≤B3 n b)
  (hx:min 11 b.x=min 11 B.x)(hy:min 11 b.y=min 11 B.y)
  (here:Dp n b=r (Dp m B))
  (next:∀ i:Point,-1≤ i.1∧i.1≤1→ -1≤ i.2∧i.2≤1→
   L9 n b i=RZ r m B i):
  xG A (A ∘ r) n m b B:=by
 refine ⟨hn,hm,hf,hF,clock,?_,congrArg A here,?_⟩
 ·unfold FI at hf hF
  simp only [A8]
  exact ⟨GZ (by omega) (by omega) (by omega),
   GZ (by omega) (by omega) (by omega)⟩
 ·intro i x y
  unfold RZ
  rw [next i x y]
  unfold RZ
  cases L9 m B i <;> rfl
def xG.child (h:xG A D n m b B){v V:Square}{i:Point}
  (hv:OnBoard n (A8 v))(hV:OnBoard m (A8 V))
  (ex:-1≤ i.1∧i.1≤1)(ey:-1≤ i.2∧i.2≤1)
  (ev:A8 v=AS (A8 b) i)(eV:A8 V=AS (A8 B) i):
  zp0 n v=zp0 m V∧(B3 n v:Int)-B3 n b=(B3 m V:Int)-B3 m B∧
   A (Dp n (rnK n v))=D (Dp m (rnK m V)):=by
 have e:=h.next i ex ey
 simp only [RZ,WU (jp (by decide) h.hn) h.hf hv ev,
  WU (jp (by decide) h.hm) h.hF hV eV,Option.map_some,
  Option.some.injEq,Prod.mk.injEq] at e
 refine ⟨?_,e.2.2.2⟩
 exact show (⟨(zp0 n v).fx,(zp0 n v).fy,(zp0 n v).sw⟩:Frame)=zp0 m V by
  rw [e.1,e.2.1,e.2.2.1]
def y9.extend (h:y9 A m B)(s:Shadow n m b B):y9 A n b:=by
 obtain ⟨l,a,P,t,c⟩:=h
 refine ⟨l,a,P,⟨s.hn,t.hm,s.hf,t.hF,jp t.clock s.clock,
 ⟨s.axes.1.trans t.axes.1,s.axes.2.trans t.axes.2⟩,(congrArg A s.here).trans t.here,?_⟩,c⟩
 intro i x y
 rw [←t.next i x y]
 simp only [RZ,s.next i x y]
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw Bn.D9 OMA.Bq OMA.S_oeis_a225552
def e8 {n:Nat}{b:Square}(hn:25≤n)(hf:FI n b):OnBoard n (A8 b):=by
 unfold FI at hf
 simp only [OnBoard,A8]
 omega
def Pk (w b:Square):A8 w=AS (A8 b) (DX0 w b):=by
 simp [A8,DX0,AS]
def Kz {w b:Square}:
 BT 9 b w=true↔Bl 9 (DX0 w b):=by
 simp only [BT,decide_eq_true_eq,max_lt_iff,Bl,DX0]
 omega
private def lB {A D:Plane}{n m:Nat}{u v U V:Square}
 (a:A (Dp n v)=D (Dp m V))(h:DX0 u v=DX0 U V):
 PX0 A n u v=PX0 D m U V:=by
 have b:BT 9 v u=BT 9 V U:=Bool.eq_iff_iff.mpr (by rw [Kz,Kz,h])
 simp only [PX0,b,a,h]
private def Ya {b B u v U V:Square}{i d:Point}
 (a:A8 u=AS (A8 b) d)(c:A8 U=AS (A8 B) d)
 (e:A8 v=AS (A8 b) i)(f:A8 V=AS (A8 B) i):
 DX0 u v=DX0 U V:=by
 simp only [A8,AS,Prod.mk.injEq,DX0] at*
 omega
private def jZ (f:Frame){n m:Nat}{u v U V:Square}
 (a:OnBoard n (A8 u))(b:OnBoard n (A8 v))
 (c:OnBoard m (A8 U))(d:OnBoard m (A8 V))
 (e:DX0 u v=DX0 U V):
 DX0 (AO n f u) (AO n f v)=
  DX0 (AO m f U) (AO m f V):=by
 simp only [OnBoard,A8,Prod.mk.injEq,DX0] at*
 obtain ⟨fx,fy,sw⟩:=f
 cases sw <;> cases fx <;> cases fy <;>
 simp [AO,z0g] <;> omega
def xG.lZ {A D:Plane}{n m:Nat}{b B u v U V r R:Square}{i d:Point}
  (s:xG A D n m b B)
  (hs:Start n (A8 u) (A8 r) (A8 v))
  (hS:Start m (A8 U) (A8 R) (A8 V))
  (ix':-1≤ i.1∧i.1≤1)(iy':-1≤ i.2∧i.2≤1)
  (eu:A8 u=AS (A8 b) d)(eU:A8 U=AS (A8 B) d)
  (ev:A8 v=AS (A8 b) i)(eV:A8 V=AS (A8 B) i)
  (code:Ac 9 n (A8 v) (A8 r)=Ac 9 m (A8 V) (A8 R)):
  (B3 n v:Int)-B3 n b=(B3 m V:Int)-B3 m B∧
  z0c n 9 (PX0 A n) u r v=z0c m 9 (PX0 D m) U R V:=by
 have hn:2≤n:=jp (by decide) s.hn
 have hm:2≤ m:=jp (by decide) s.hm
 obtain ⟨f,hp,c⟩:=s.child hs.2.2.1 hS.2.2.1 ix' iy' ev eV
 have gap:=jZ (zp0 n v) hs.1 hs.2.2.1 hS.1 hS.2.2.1
  (Ya eu eU ev eV)
 unfold rnK at c
 rw [f] at c gap
 have a:=lB c gap
 change Ac (9:Nat) n _ _=Ac (9:Nat) m _ _ at code
 rw [EU n 9 v r hn,EU m 9 V R hm] at code
 obtain ⟨e,g⟩:=Ga hs.2.2.1
 obtain ⟨h,j⟩:=Ga hS.2.2.1
 obtain ⟨k,l⟩:=Ga hs.2.1
 obtain ⟨p,q⟩:=Ga hS.2.1
 refine ⟨hp,?_⟩
 simp only [z0c,f,a,← LY n 9 (zp0 m V) v r hn e g k l,
  ← LY m 9 (zp0 m V) V R hm h j p q,WE code]
def xG.source {A D:Plane}{n m:Nat}{b B w q:Square}(s:xG A D n m b B)
  (hs:Start n (A8 w) (A8 q) (A8 b))
  (lo:5≤z0e n 9 (PX0 A n) w q b):
  ∃ W Q,OnBoard m (A8 W)∧OnBoard m (A8 Q)∧BT 9 B W=true∧
   A8 W=AS (A8 B) (DX0 w b)∧
   AG n 9 b q=AG m 9 B Q∧
   z0e n 9 (PX0 A n) w q b=z0e m 9 (PX0 D m) W Q B:=by
 have f:BT 9 b w=true:=by
  by_contra no
  simp [z0e,PX0,no,AH] at lo
 have j:=Pk w b
 obtain ⟨g,i⟩:=s.axes
 have h:=(Ej g i (Kz.mp f)).1.mp (by rw [← j];exact hs.1)
 let W:=B4 (AS (A8 B) (DX0 w b))
 have d:A8 W=AS (A8 B) (DX0 w b):=Dj h
 have e:DX0 w b=DX0 W B:=by
  simp only [A8,AS,DX0,Prod.mk.injEq] at d ⊢
  omega
 have hn:3≤n:=jp (by decide) s.hn
 have hm:3≤ m:=jp (by decide) s.hm
 obtain ⟨Q,k,eq⟩:=VF (c:=9) hn hm (by decide) g i hs.2.2.1 (e8 s.hm s.hF) hs.2.1
 rw [EU n 9 b q (by omega),EU m 9 B Q (by omega)] at eq
 have a:=WE eq
 refine ⟨W,Q,by rwa [d],k,?_,d,a,?_⟩
 ·rw [Kz,←e];exact Kz.mp f
 ·rw [z0e,z0e,lB s.here e,a]
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw Bn.D9 OMA.Bq OMA.S_oeis_a225552
def P9 {n m c:Nat}{b B s:Square}
 (hn:3≤n)(hm:3≤ m)
 (e:BZ c n (A8 b).1=BZ c m (A8 B).1)
 (f:BZ c n (A8 b).2=BZ c m (A8 B).2)
 (a:s.x<2*c+3)(d:s.y<2*c+3):
 (z02 n c b).testBit (8*ix (2*c+3) s)=true↔
 (z02 m c B).testBit (8*ix (2*c+3) s)=true:=
 (KW n c b s hn a d).trans ((and_congr (Fd e _)
 (Fd f _)).trans (KW m c B s hm a d).symm)
private def ZR {n m c:Nat}{b B w W:Square}{d:Point}
  (hn:3≤n)(hm:3≤ m)
  (a:BZ c n (A8 b).1=BZ c m (A8 B).1)
  (f:BZ c n (A8 b).2=BZ c m (A8 B).2)
  (g:Bl c d)(h:A8 w=AS (A8 b) d)
  (i:A8 W=AS (A8 B) d):
  AG n c b w=AG m c B W:=by
 have e:=(Ej a f g).2
 rw [←h,←i,EU n c b w (by omega),EU m c B W (by omega)] at e
 have inj (p q:Square) (eq:DM c p=DM c q):p=q:=by
  cases p;cases q
  simp only [DM,Prod.mk.injEq,Square.mk.injEq] at*
  omega
 exact inj _ _ e
private def tM {R:Nat}{s t:Square}(a:s.y<R)(b:t.y<R)
  (e:ix R s=ix R t):s=t:=by
 have d (p:Square) (h:p.y<R):ix R p/R=p.x:=by
  rw [ix,Nat.mul_add_div (by omega),jl h,Nat.add_zero]
 have c:=(d s a).symm.trans ((congrArg (fun i=>i/R) e).trans (d t b))
 cases s;cases t
 simp only [ix,Square.mk.injEq] at*
 rw [c] at e
 omega
private def ZS {c:Nat}{B W:Square}{d:Point}
 (hr:BT c B W=true)(a:A8 W=AS (A8 B) d):
 Bl c d:=by
 simp only [BT,decide_eq_true_eq,max_lt_iff,A8,AS,Prod.mk.injEq] at*
 unfold Bl
 omega
def Um {n m c:Nat}{b B w W q U s:Square}{v:Point}
  (hn:3≤n)(hm:3≤ m)(hc:1≤ c)
  (j:BZ c n (A8 b).1=BZ c m (A8 B).1)
  (k:BZ c n (A8 b).2=BZ c m (A8 B).2)
  (M:W ∈ B8 m c B)(N:U ∈ B8 m c B)
  (J:A8 w=AS (A8 b) v)(C:A8 W=AS (A8 B) v)
  (K:OnBoard n (A8 q))
  (O:s.x<2*c+3)(D:s.y<2*c+3)(P:sep U B=true)
  (hf:(z02 m c B).testBit (8*ix (2*c+3) s)=true)
  (E:s≠AG m c B U)
  (F:Lz m c B W (ix (2*c+3) (AG n c b q)) U (ix (2*c+3) s)):
  ∃ (u r:Square) (d:Point),WMove n (A8 w) (A8 q) (A8 b) (A8 u) (A8 r)∧
   A8 u=AS (A8 b) d∧A8 U=AS (A8 B) d∧
   Bl c d∧Ac c n (A8 b) (A8 r)=DM c s:=by
 let R:=2*c+3
 let d:Point:=((U.x:Int)-B.x,(U.y:Int)-B.y)
 have l:A8 U=AS (A8 B) d:=by simp [A8,d,AS]
 obtain ⟨ux,uy,hr⟩:=F9 N
 have G:=ZS hr l
 have Q:OnBoard m (AS (A8 B) d):=by
  rw [←l]
  simp only [OnBoard,A8];omega
 have g:=(Ej j k G).1.mpr Q
 let u:=B4 (AS (A8 b) d)
 have A:A8 u=AS (A8 b) d:=Dj g
 rw [←A] at g
 have L:=ZS (F9 M).2.2 C
 have S:=ZR hn hm j k L J C
 have T:=ZR hn hm j k G A l
 have V:AG n c b b=AG m c B B:=
  ZR (d:=(0,0)) hn hm j k (by unfold Bl;dsimp;omega)
   (by simp [AS]) (by simp [AS])
 have eq:=And.intro J (And.intro C (And.intro A l))
 simp only [A8,AS,Prod.mk.injEq] at eq
 have X:BT c b w=true:=by
  simp only [BT,decide_eq_true_eq,max_lt_iff];unfold Bl at L;omega
 have H:sep u b=true:=by
  simp only [sep,j1,decide_eq_true_eq] at P ⊢
  omega
 have p:Lz n c b w (ix R (AG n c b q)) u (ix R s):=by
  rcases F with ⟨e,t,ht,tx,ty⟩|⟨h,zAg⟩
  ·exact .inl ⟨e,t,ht,by omega,by omega⟩
  ·refine .inr ⟨?_,?_⟩
   ·rw [h] at eq
    have Y:u.x=w.x∧u.y=w.y:=by omega
    exact (show ∀ a z:Square,a.x=z.x∧a.y=z.y→a=z by
     rintro ⟨a,b⟩ ⟨z,t⟩ hh;simp only [Square.mk.injEq];exact hh) _ _ Y
   ·simp only [K4,Qv,S,V]
    exact zAg
 have i (z:Square) (_:z.x<R) (zy:z.y<R) (e:ix R z=ix R s):
   (z02 n c b).testBit (8*ix R s)=true∧z≠AG n c b u:=by
  rw [tM zy D e,T]
  exact ⟨(P9 hn hm j k O D).mpr hf,E⟩
 simp only [OnBoard,A8] at g K
 obtain ⟨t,_,ty,Z,r,zQ,ec⟩:=
  aR hn (by omega) (by omega) X (by omega) (by omega) H i p
 rw [tM ty D Z] at ec
 have f:OnBoard n r:=by
  rcases zQ with ⟨e,_⟩|⟨_,f,_⟩
  ·rw [e];exact K
  ·exact f
 exact ⟨u,B4 r,d,by rwa [Dj f],A,l,G,by rwa [Dj f]⟩
end Bn.AY
namespace Bn.AY
open Bn.Aw Bn.D9 OMA.Bq
def Yl {c:Nat}{b B w W:Square}{d:Point}
 (a:A8 w=AS (A8 b) d)(e:A8 W=AS (A8 B) d)
 (h:BT c B W=true):BT c b w=true:=by
 simp only [BT,decide_eq_true_eq,max_lt_iff,A8,AS,Prod.mk.injEq] at*
 omega
def Vv {n m c p:Nat}{b B w W s:Square}{d:Point}
 (_hx:BZ c n (A8 b).1=BZ c m (A8 B).1)
 (e:BZ c n (A8 b).2=BZ c m (A8 B).2)
 (f:A8 w=AS (A8 b) d)(g:A8 W=AS (A8 B) d)
 (h:O4 c W B s p):O4 c w b s p:=by
 obtain ⟨i,j,k,a⟩:=h
 have y:=congrArg ku e
 simp only [BZ,A8,AS,Prod.mk.injEq] at f g y
 refine ⟨by omega,by omega,by omega,?_⟩
 dsimp only
 rw [show w.y=W.y by omega,show w.x-b.x=W.x-B.x by omega]
 exact a
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.Bq OMA.S_oeis_a225552
private def tQ {n:Nat}{w q b u r:Point}(a:Start n w q b)
 (hm:WMove n w q b u r):OnBoard n u∧OnBoard n r∧r≠u:=by
 rcases hm with ⟨rfl,h,_,ne,_⟩|⟨rfl,h,ne,_⟩
 ·exact ⟨h,a.2.1,Ne.symm ne⟩
 ·exact ⟨a.1,h,ne⟩
private def pC {a b x y p q:Nat}
 (d:(a:Int)-b=(x:Int)-y)(h:x+q≤y+(p-1))(hp:5≤p):
 a+q<b+p:=by omega
private def nU {n:Nat}{w q b:Square}{A:Plane}
  (hn:25≤n)(hf:FI n b)(atlas:z04 A)
  (H:Start n (A8 w) (A8 q) (A8 b)):
  let p:=z0e n 9 (PX0 A n) w q b
  5≤p→p≤118→
  (∀ u r v:Square,Start n (A8 u) (A8 r) (A8 v)→
   let a:=z0c n 9 (PX0 A n) u r v
   5≤a→a≤118→B3 n v+a<B3 n b+p→
   Win n (B3 n v+a-48) (A8 u) (A8 r) (A8 v))→
  Win n (B3 n b+p-48) (A8 w) (A8 q) (A8 b):=by
 intro p lo hi ih
 obtain ⟨m,B,D,h,g,T,hg,c,check⟩:=atlas n b hn hf
 obtain ⟨W,Q,hW,hQ,hw,U,eq,ep⟩:=h.source H lo
 have C:=check W Q hW hQ hw
 dsimp only at C
 rw [←ep] at C
 obtain ⟨k,hk,rfl,z⟩:=C lo hi
 have X:=jb hk
 rw [Dw,←eq] at z
 have sx:(AG n 9 b q).x<2*9+3:=Ak _ _ _ _
 have sy:(AG n 9 b q).y<2*9+3:=Ak _ _ _ _
 obtain ⟨J,S⟩:=h.axes
 have Y:=Pk w b
 rcases z with ⟨_,paid⟩ | term
 ·have f:3≤n:=by omega
  have hm:3≤ m:=jp (by decide) h.hm
  obtain ⟨qx,qy⟩:=Ga H.2.1
  have L:=(P9 f hm J S sx sy).mp
   (P8 n 9 b q f qx qy)
  obtain ⟨K,Z⟩:=NV m 9 B c
  obtain ⟨l,j,hl,hj,sep,M,hop⟩:=
   (hg _ K).2 k _ p hk (BK sx sy) hi L paid
  obtain ⟨x,y,ax,ay,rfl⟩:=F6 hj
  obtain ⟨N,nw⟩:=Z _ hl sep ⟨x,y⟩ ax ay (Nat.lt_of_succ_le (jp M hi))
  have lu:=jb hl
  obtain ⟨u,r,d,O,eu,eU,hd,er⟩:=Um (s:=⟨x,y⟩) f hm (by decide) J S X lu
   Y U H.2.1 ax ay sep N nw hop
  obtain ⟨hu,hr,ne⟩:=tQ H O
  obtain ⟨ns,E⟩:=WA (t:=p-1) f hm (by decide) J S H.2.2.1
   (e8 h.hm h.hF) hu hr ne hl (F9 lu).2.2 eu eU hd er c
   (by omega) (Nat.le_sub_one_of_lt M)
  have play (x:Point) (hmv:BMove n (A8 u) (A8 r) (A8 b) x):
    x≠A8 r∧48<B3 n b+p∧Win n (B3 n b+p-49) (A8 u) (A8 r) x:=by
   obtain ⟨P,start,i,V,R,ix',iy',ex,eV,F,code,low,high,le⟩:=E x hmv
   let v:=B4 x
   have K:A8 v=x:=Dj hmv.1
   have sv:Start n (A8 u) (A8 r) (A8 v):=by rwa [K]
   obtain ⟨delta,G⟩:=h.lZ sv F ix' iy' eu eU (K.trans ex) eV
    (by rwa [K])
   have e:=G
   have drop:B3 n v+z0c m 9 (PX0 D m) (B8 m 9 B)[l] R V<B3 n b+p:=
    pC delta le lo
   have win:=ih u r v sv (by rwa [e]) (by rwa [e]) (by rwa [e])
   rw [K,e] at win
   refine ⟨P,?_,UG (by omega) win⟩
   by_contra bad
   rw [show B3 n v+z0c m 9 (PX0 D m) (B8 m 9 B)[l] R V-48=0
    by omega] at win
   exact win
  have pos:48<B3 n b+p:=by
   rcases ns with ⟨_,enough⟩ | ⟨x,J⟩
   ·have:=h.clock
    omega
   ·exact (play x J).2.1
  rw [show B3 n b+p-48=B3 n b+p-49+1 by omega]
  exact ⟨_,_,O,ns.imp_left And.left,fun x hm=>⟨(play x hm).1,(play x hm).2.2⟩⟩
 ·exact bT hn (by decide) (by decide) hf (Yl Y U hw) H.2.1
   (Vv J S Y U term)
def z04.win {A:Plane}(atlas:z04 A){n:Nat}(hn:25≤n)
  {w q b:Square}(hs:Start n (A8 w) (A8 q) (A8 b)):
  let p:=z0c n 9 (PX0 A n) w q b
  5≤p→p≤118→Win n (B3 n b+p-48) (A8 w) (A8 q) (A8 b):=by
 have c (t:Nat) (w q b:Square) (s:Start n (A8 w) (A8 q) (A8 b)):
   let p:=z0c n 9 (PX0 A n) w q b
   5≤p→p≤118→B3 n b+p≤t→
   Win n (B3 n b+p-48) (A8 w) (A8 q) (A8 b):=by
  induction t generalizing w q b with
  | zero=>intro p lo hi h;omega
  | succ t ih=>
   intro p lo hi e
   obtain ⟨f,i⟩:=Rr (zp0 n b) s.1 s.2.1 s.2.2.1
   have j:=M5 n (zp0 n b) b s.2.2.1
   apply (i _).mp
   rw [← j]
   apply nU hn (I7 n b) atlas (f.mpr s) lo hi
   intro a r u k v g d l
   change B3 n u+v<B3 n (AO n (zp0 n b) b)+p at l
   exact ih a r u k g d (by omega)
 exact fun lo hi=>c _ w q b hs lo hi (jn _)
def z04.remainder {A:Plane}(atlas:z04 A){n s:Nat}
  (hn:25≤n){w q b:Point}(hs:Start n w q b):
  let p:=z0c n 9 (PX0 A n) (B4 w) (B4 q) (B4 b)
  5≤p→p≤118→(p:Int)-48≤ z07 n s (B4 b)→
  Win n (2*n-3+(n+1)/2-n/6-s) w q b:=by
 intro p lo hi pay
 have a:Start n (A8 (B4 w)) (A8 (B4 q)) (A8 (B4 b)):=by
  rwa [Dj hs.1,Dj hs.2.1,Dj hs.2.2.1]
 have win:=UG (z0v hn a.2.2.1 pay) (atlas.win hn a lo hi)
 rwa [Dj hs.1,Dj hs.2.1,Dj hs.2.2.1] at win
end Bn.AY
namespace Bn.AY
open OMA.S_oeis_a225552 OMA.BH
def F7 (A:Plane)(n s:ℕ)(w q b:Point):Prop:=
 let p:=z0c n 9 (PX0 A n) (B4 w) (B4 q) (B4 b)
 5≤p∧p≤118∧(p:Int)-48≤ z07 n s (B4 b)
def z04.R8 {A:Plane}(atlas:z04 A)
 {n s:ℕ}{w q b:Point}(hn:25≤n)(hs:Start n w q b)
 (hi:F7 A n s w q b):Win n (z08 n-s) w q b:=
 atlas.remainder hn hs hi.1 hi.2.1 hi.2.2
def WC {A:Plane}(atlas:z04 A)
  (d:∀ n:ℕ,25≤n→ ∀ a s l p w q b,
   SX0 n (((n-1)/2:ℕ):ℤ) a s l p w q b→
   Start n w q b→ ¬ WX0 (((n-1)/2:ℕ):ℤ) w b→
   F7 A n s w q b)
  (c:∀ n:ℕ,25≤n→ ∀ a s₀ l p₀ u r b₀,
   SX0 n (((n-1)/2:ℕ):ℤ) a s₀ l p₀ u r b₀→
   (((n-1)/2:ℕ):ℤ)-1≤ u.1→(((n-1)/2:ℕ):ℤ)-1≤ u.2→Far 7 u b₀→
   ∀ s p j w q b,CX0 n u r b₀ s p j w q b→
   Start n w q b→ ¬ Far 7 w b→F7 A n (s₀+s) w q b):
  ∀ n:ℕ,24<n→ ∀ w q b,Start n w q b→
   ∀ k,Win n k w q b→Win n (2*n-3+(n+1)/2-n/6) w q b:=by
 intro n hn w q b f k g
 refine z0n ?_ ?_ n hn w q b f ⟨k,g⟩
 ·intro n hn a s l p w q b h f e
  exact atlas.R8 hn f (d n hn a s l p w q b h f e)
 ·intro n hn a s₀ l p₀ u r b₀ h i m far s p j w q b t f e
  exact atlas.R8 hn f
   (c n hn a s₀ l p₀ u r b₀ h i m far s p j w q b t f e)
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw Bn.D9 Bn.DX
open OMA.B7 OMA.S_oeis_a225552 OMA.BH OMA.Bq
def E9 (A:Plane)(e b g r p q a z:Int):Nat:=
 AH (A (key 9 7 10 (e+b+g) r (e+b) e) (p,q))
 (21*(a+10).toNat+(z+10).toNat)
def yF {A:Plane}{n:Nat}{W Q B:Square}
 (hn:2≤n)(a:BT 9 B W=true):
 E9 A (B.y:Int) ((B.x:Int)-B.y) ((((n-1)/2:ℕ):Int)-B.x) ((n-1)%2:ℕ)
  ((W.x:Int)-B.x) ((W.y:Int)-B.y)
  (encode 9 n B.x Q.x) (encode 9 n B.y Q.y)=
  z0e n 9 (PX0 A n) W Q B:=by
 have k:(B.x:Int)+((((n-1)/2:ℕ):Int)-B.x)=(((n-1)/2:ℕ):Int):=by omega
 have x:(B.y:Int)+((B.x:Int)-B.y)=B.x:=by omega
 have b:=DJ n 9 B.x Q.x hn
 have c:=DJ n 9 B.y Q.y hn
 change (B6 n 9 B.x Q.x:ℤ)=encode 9 n B.x Q.x+9+1 at b
 change (B6 n 9 B.y Q.y:ℤ)=encode 9 n B.y Q.y+9+1 at c
 have d:(encode 9 n B.x Q.x+10).toNat=B6 n 9 B.x Q.x:=by omega
 have e:(encode 9 n B.y Q.y+10).toNat=B6 n 9 B.y Q.y:=by omega
 simp only [E9,x,k,d,e,z0e,PX0,a,if_true,Dp,
 DX0,AG,ix] <;> rfl
def OE {n:Nat}{w b:Int×Int}
 (d:OnBoard n w)(e:OnBoard n b)(near:¬ Far 7 w b)(f:Frame):
 BT 9 (AO n f (B4 b)) (AO n f (B4 w))=true:=by
 rw [Kz]
 rw [←Dj d,←Dj e] at near
 have a:=d
 have c:=e
 rw [←Dj d] at a
 rw [←Dj e] at c
 unfold Far at near
 simp only [OnBoard,A8] at a c near
 obtain ⟨fx,fy,sw⟩:=f
 cases fx <;> cases fy <;> cases sw <;>
 simp [Bl,DX0,AO,z0g] <;> omega
def KO {A:Plane}{n s:ℕ}{w q b:Int×Int}
 (hn:2≤n)
 (h:let B:=rnK n (B4 b)
   let W:=AO n (zp0 n (B4 b)) (B4 w)
   let Q:=AO n (zp0 n (B4 b)) (B4 q)
   let e:Int:=B.y
   let x:Int:=B.x
   let g:=(((n-1)/2:ℕ):Int)-x
   let r:Int:=((n-1)%2:ℕ)
   let p:=E9 A e (x-e) g r ((W.x:Int)-x) ((W.y:Int)-e)
    (encode 9 n B.x Q.x) (encode 9 n B.y Q.y)
   BT 9 B W=true∧5≤p∧p≤118∧(p:Int)-48≤ z03 e (x-e) g r s):
 F7 A n s w q b:=by
 let B:=rnK n (B4 b)
 let W:=AO n (zp0 n (B4 b)) (B4 w)
 let Q:=AO n (zp0 n (B4 b)) (B4 q)
 obtain ⟨a,lo,hi,pay⟩:=h
 have eq:=yF (A:=A) (W:=W) (Q:=Q) (B:=B) hn a
 change F7 A n s w q b
 unfold F7
 rw [WX]
 dsimp only
 change 5≤z0e n 9 (PX0 A n) W Q B∧
 z0e n 9 (PX0 A n) W Q B≤118∧
 (z0e n 9 (PX0 A n) W Q B:Int)-48≤ z07 n s (B4 b)
 rw [←eq]
 exact ⟨lo,hi,pay⟩
end Bn.AY
namespace OMA.B7
open Bn.D9 Bn.AY OMA.Bq
def Dk (e b g r p q a z:Int):Prop:=
 let B:Point:=(e+b,e)
 let n:=2*(e+b+g)+r+1
 let W:=AS B (p,q)
 (0≤W.1∧W.1<n)∧(0≤W.2∧W.2<n)∧
 Da 9 n B.1 a∧Da 9 n B.2 z∧
 JZ (Ac 9 n B W) (a,z) (Ac 9 n B B)=true
private theorem rim9 {e b g r:Int}(hk:12≤ e+b+g)(hr:0≤ r)(hb:0≤ b)(hg:0≤ g):
 (9:Int)+2≤2*(e+b+g)+r+1-1-(e+b)∧
 (9:Int)+2≤2*(e+b+g)+r+1-1-e:=by omega
def Cut.nI {e b g E B J r:Int}(h:Cut e b g E B J)
 (hk:12≤e+b+g)(hr:0≤ r):
 BZ 9 (2*(e+b+g)+r+1) (e+b)=BZ 9 (2*(E+B+J)+r+1) (E+B)∧
 BZ 9 (2*(e+b+g)+r+1) e=BZ 9 (2*(E+B+J)+r+1) E:=by
 obtain ⟨i,j,-,-,-,-⟩:=h.key (a:=10) (c:=11) (m:=7) (by decide) (by decide) (by decide)
 have d:=rim9 hk hr (le_trans h.db.1 h.db.2.1) (le_trans h.dg.1 h.dg.2.1)
 have f:=rim9 h.zR.1 hr h.db.1 h.dg.1
 exact ⟨GZ d.1 f.1 ((min_comm _ _).trans (j.symm.trans (min_comm _ _))),
  GZ d.2 f.2 ((min_comm _ _).trans (i.symm.trans (min_comm _ _)))⟩
def Cut.YC {e b g E B J r p q a z:Int}(h:Cut e b g E B J)
 (hk:12≤e+b+g)(hr:0≤ r)(hp:-6≤p∧p≤6)(hq:-6≤q∧q≤6):
 Dk e b g r p q a z↔Dk E B J r p q a z:=by
 obtain ⟨d,f⟩:=h.nI hk hr
 obtain ⟨i,l⟩:=Ih (e:=p) d (by omega) (by omega)
 obtain ⟨j,m⟩:=Ih (e:=q) f (by omega) (by omega)
 obtain ⟨_,k⟩:=Ih (e:=0) d (by omega) (by omega)
 obtain ⟨_,c⟩:=Ih (e:=0) f (by omega) (by omega)
 simp only [Int.add_zero] at k c
 unfold Dk
 dsimp only [AS,Ac]
 rw [i,j,Fd d a,Fd f z,l,m,k,c]
def Cut.yF {e b g E B J r p q a z:Int}{A:Plane}(h:Cut e b g E B J):
  E9 A e b g r p q a z=E9 A E B J r p q a z:=by
 obtain ⟨d,f,i,j,k,l⟩:=h.key (a:=10) (c:=11) (m:=7)
  (by decide) (by decide) (by decide)
 have K:Bn.DX.key 9 7 10 (e+b+g) r (e+b) e=Bn.DX.key 9 7 10 (E+B+J) r (E+B) E:=by
  unfold Bn.DX.key
  simp only [show e+b+g-(e+b)=g by omega,show E+B+J-(E+B)=J by omega,
   show e+b+g-e=b+g by omega,show E+B+J-E=B+J by omega,
   show e+b-e=b by omega,show E+B-E=B by omega]
  have n:min 11 (e+b)=min 11 (E+B):=
   (Int.min_comm _ _).trans (f.symm.trans (Int.min_comm _ _))
  have s:min 11 e=min 11 E:=
   (Int.min_comm _ _).trans (d.symm.trans (Int.min_comm _ _))
  have t:min 7 g=min 7 J:=
   (Int.min_comm _ _).trans (j.symm.trans (Int.min_comm _ _))
  have u:min 7 (b+g)=min 7 (B+J):=
   (Int.min_comm _ _).trans (i.symm.trans (Int.min_comm _ _))
  have v:min 10 b=min 10 B:=
   (Int.min_comm _ _).trans (k.symm.trans (Int.min_comm _ _))
  show (r,min 11 (e+b),min 11 e,min 7 g,min 7 (b+g),min 10 b,e%3)=
   (r,min 11 (E+B),min 11 E,min 7 J,min 7 (B+J),min 10 B,E%3)
  rw [n,s,t,u,v,l]
 unfold E9
 rw [K]
end OMA.B7
namespace Bn.Aw
open Bn.AY Bn.DE Bn.D9
open OMA.S_oeis_a225552 OMA.Bq OMA.B7
def GF (n:Nat)(b w:Square):Nat:=
 z02 n 9 b &&& FZ 21 (AG n 9 b w) (AG n 9 b b) &&&
 (z01 21 ^^^ OM n 9 b w)
def TV (n:Nat)(b w:Square):
 Aa 441 (GF n b w):=
 Ea (Ea (GW n 9 b) _) _
private def YH {q s:Square}(a:q.y<21)(b:s.y<21)(h:q≠s):
  (bit 21 s).testBit (8*ix 21 q)=false:=by
 have ne:8*ix 21 s≠8*ix 21 q:=by
  intro eq
  apply h
  have c:q.x=s.x∧q.y=s.y:=by unfold ix at eq;omega
  cases q;cases s;simp_all
 unfold bit
 rw [show AN=8 by decide,jqa,ka,
  Nat.testBit_two_pow,decide_eq_false_iff_not]
 exact ne
def TU {n:Nat}{b w q:Square}
  (hn:3≤n)(f:q.x<21)(a:q.y<21)
  (fx:Da 9 n b.x (DM 9 q).1)
  (fy:Da 9 n b.y (DM 9 q).2)
  (g:q≠AG n 9 b w)(l:q≠AG n 9 b b)
  (m:¬ Attacked (A8 (AG n 9 b w)) (A8 q) (A8 (AG n 9 b b))):
  AH (GF n b w) (ix 21 q)=1:=by
 have j:ix 21 q<441:=BK f a
 have i:=Ak n 9 b.y w.y
 have p:=Ak n 9 b.x w.x
 have k:=Ak n 9 b.y b.y
 have c:(z01 21).testBit (8*ix 21 q)=true:=
  (Eb (by decide:0<AN)).mpr ⟨ix 21 q,j,jqc AN _⟩
 have d:=YH a i g
 have e:=YH a k l
 have hall:(OM n 9 b w).testBit (8*ix 21 q)=false:=by
  change (attack 21 (AG n 9 b w) (AG n 9 b b)).testBit (8*ix 21 q)=false
  cases h:(attack 21 (AG n 9 b w) (AG n 9 b b)).testBit (8*ix 21 q)
  ·rfl
  ·exact j2 (m ((Z6 _ _ _ p i k f a g).mp h))
 have hf:=(KW n 9 b q hn f a).mpr ⟨fx,fy⟩
 change (z02 n 9 b).testBit (8*ix 21 q)=true at hf
 rw [←Bc (TV n b w) j]
 simp only [GF,FZ,kh,Nat.testBit_xor,kl]
 rw [hf,c,d,e,hall]
 rfl
def Zm (P:Ds)(k:GI)(d:Int×Int):
  Ao 441 (Dd P k d):=by
 unfold Dd
 split
 ·rename_i near
  refine ⟨PW _ _ _,?_⟩
  intro i hi
  rw [Ku _ _ hi]
  apply (LH (P k)).1.2
  have b:(d.1+8).toNat<17:=by
   have a:d.1.natAbs<9:=ju (Nat.le_max_left _ _) near
   omega
  have c:(d.2+8).toNat<17:=by
   have a:d.2.natAbs<9:=ju (Nat.le_max_right _ _) near
   omega
  unfold BL
  omega
 ·exact ⟨ke (by decide),by simp [AH]⟩
end Bn.Aw
namespace OMA.B7
def x6 (e b g:Int):Prop:=
 0≤e∧0≤b∧0≤g∧e≤14∧
 b≤ max 14 (20-g)∧g≤ max 7 (20-b)∧12≤e+b+g
def x6.bounds {e b g:Int}(h:x6 e b g):
 b+g≤21∧e+b+g≤35:=by
 unfold x6 at h
 omega
def x6.fixed {e b g:Int}(h:x6 e b g):
 depth e=e∧zp5 b g=b∧margin (zp5 b g) g=g:=by
 unfold x6 at h
 unfold depth zp5 margin
 split <;> omega
def z0q {e b g:Int}(a:0≤e)(c:0≤b)
 (d:0≤g)(f:12≤e+b+g):
 x6 (depth e) (zp5 b g) (margin (zp5 b g) g):=by
 have h:=trim a c d f
 have E:=h.de
 have B:=h.db
 have J:=h.dg
 have i:=h.zR
 have j:=h.small
 unfold x6
 exact ⟨E.1,B.1,J.1,j,by unfold zp5 margin;omega,
 by unfold margin;omega,i.1⟩
def E5:List (Nat×Nat×Nat):=
 (jqd 15).flatMap fun e=>(jqd 22).flatMap fun b=>
 ((jqd (22-b)).filter fun g=>
  decide (b≤ max 14 (20-g)∧g≤ max 7 (20-b)∧12≤e+b+g)).map
  fun g=>(e,b,g)
def LV {e b g:Int}(h:x6 e b g):
 (e.toNat,b.toNat,g.toNat) ∈ E5:=by
 have f:=h.bounds
 have i:=h.1
 have j:=h.2.1
 have k:=h.2.2.1
 have a:e.toNat<15:=by have ee:=h.2.2.2.1;omega
 have c:b.toNat<22:=by omega
 have d:g.toNat<22-b.toNat:=by omega
 unfold E5
 refine List.mem_flatMap.mpr ⟨e.toNat,List.mem_range.mpr a,?_⟩
 refine List.mem_flatMap.mpr ⟨b.toNat,List.mem_range.mpr c,?_⟩
 apply List.mem_map.mpr
 refine ⟨g.toNat,List.mem_filter.mpr ⟨List.mem_range.mpr d,?_⟩,rfl⟩
 simp only [decide_eq_true_eq]
 have l:=h.2.2.2.2.1
 have m:=h.2.2.2.2.2.1
 have n:=h.2.2.2.2.2.2
 omega
def Ec:List (Int×Int):=
 (jqd 13).flatMap fun (p:Nat)=>
 ((jqd 13).filter fun (q:Nat)=>
  decide (2≤ max ((p:Int)-6).natAbs ((q:Int)-6).natAbs)).map
  fun (q:Nat)=>((p:Int)-6,(q:Int)-6)
def Lq {p q:Int}
 (hp:-6≤p∧p≤6)(e:-6≤q∧q≤6)
 (d:2≤ max p.natAbs q.natAbs):(p,q) ∈ Ec:=by
 let a:=(p+6).toNat
 let b:=(q+6).toNat
 have c:(a:Int)-6=p:=by dsimp [a];omega
 have eq:(b:Int)-6=q:=by dsimp [b];omega
 unfold Ec
 refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by dsimp [a];omega),?_⟩
 apply List.mem_map.mpr
 refine ⟨b,List.mem_filter.mpr ⟨List.mem_range.mpr (by dsimp [b];omega),?_⟩,
 kt c eq⟩
 simp only [decide_eq_true_eq,c,eq]
 exact d
end OMA.B7
namespace OMA.B7
open Bn.AY Bn.Aw Bn.D9
open OMA.S_oeis_a225552 OMA.Bq
private def Yb (w z b:Point):
 Attacked (w.1+10,w.2+10) (z.1+10,z.2+10) (b.1+10,b.2+10)↔Attacked w z b:=by
 rw [DA,DA]
 dsimp only
 omega
private def QS (n:Nat)(b w:Square)(hn:2≤n):
  let z:=Ac 9 n (A8 b) (A8 w)
  A8 (AG n 9 b w)=(z.1+10,z.2+10):=by
 dsimp [A8,Ac,AG]
 apply kt
 ·have a:=DJ n 9 b.x w.x hn
  change (B6 n 9 b.x w.x:Int)=encode 9 n b.x w.x+9+1 at a
  omega
 ·have c:=DJ n 9 b.y w.y hn
  change (B6 n 9 b.y w.y:Int)=encode 9 n b.y w.y+9+1 at c
  omega
def Jb (e b g r:Int):Nat:=(2*(e+b+g)+r+1).toNat
def Gm (e b:Int):Square:=⟨(e+b).toNat,e.toNat⟩
def Jw (e b p q:Int):Square:=⟨(e+b+p).toNat,(e+q).toNat⟩
def Dm (a z:Int):Square:=⟨(a+10).toNat,(z+10).toNat⟩
def Ml {e b g r p q a z:Int}
  (A:0≤e)(C:0≤b)(D:12≤e+b+g)(hr:0≤ r)
  (E:-10≤a∧a≤10)(F:-10≤z∧z≤10)
  (legal:Dk e b g r p q a z):
  AH (GF (Jb e b g r) (Gm e b) (Jw e b p q))
   (ix 21 (Dm a z))=1:=by
 let n:=Jb e b g r
 let B:=Gm e b
 let W:=Jw e b p q
 let Q:=Dm a z
 have k:(n:Int)=2*(e+b+g)+r+1:=by dsimp [n,Jb];omega
 have hn:3≤n:=by omega
 have l:A8 B=(e+b,e):=by dsimp [B,Gm,A8];apply kt <;> omega
 obtain ⟨hx,hy,fx,fy,legal⟩:=legal
 have m:0≤e+b+p:=hx.1
 have s:0≤e+q:=hy.1
 have t:A8 W=AS (e+b,e) (p,q):=by
  dsimp [W,Jw,A8,AS]
  apply kt <;> omega
 have eq:A8 Q=(a+10,z+10):=by
  dsimp [Q,Dm,A8];apply kt <;> omega
 have i:DM 9 Q=(a,z):=by
  dsimp [Q,Dm,DM];apply kt <;> omega
 have u:(B.x:Int)=e+b:=congrArg ku l
 have v:(B.y:Int)=e:=congrArg kv l
 have d:=QS n B W (by omega)
 have f:=QS n B B (by omega)
 rw [l,t,k] at d
 rw [l,k] at f
 let w:=Ac 9 (2*(e+b+g)+r+1) (e+b,e) (AS (e+b,e) (p,q))
 let bc:=Ac 9 (2*(e+b+g)+r+1) (e+b,e) (e+b,e)
 change JZ w (a,z) bc=true at legal
 simp only [JZ,jqb,decide_eq_true_eq] at legal
 refine TU hn (by dsimp [Q,Dm];omega) (by dsimp [Q,Dm];omega)
  (by rw [i,k,u];exact fx) (by rw [i,k,v];exact fy) ?_ ?_ ?_
 ·intro h
  apply legal.1.1
  have h':=congrArg A8 h
  rw [eq,d] at h'
  change (a+10,z+10)=(w.1+10,w.2+10) at h'
  apply kt
  ·have hx:=congrArg ku h';dsimp at hx;omega
  ·have hy:=congrArg kv h';dsimp at hy;omega
 ·intro h
  apply legal.1.2
  have h':=congrArg A8 h
  rw [eq,f] at h'
  change (a+10,z+10)=(bc.1+10,bc.2+10) at h'
  apply kt
  ·have hx:=congrArg ku h';dsimp at hx;omega
  ·have hy:=congrArg kv h';dsimp at hy;omega
 ·intro j
  rw [d,eq,f] at j
  have c:Attacked w (a,z) bc:=(Yb _ _ _).mp j
  have flag:=QJ.mpr c
  simp [flag] at legal
end OMA.B7
namespace OMA.B7
def z0f (g p q d:Int):Prop:=
 6≤g∧p≤0∧q≤0∧(4≤d∨(p=-3∧q=-3))
variable {e b g E B J r d t st ch j δ η p q f:Int} {z00:Prop}
def Cut.forward (h:Cut e b g E B J):
 z0f J p q d↔z0f g p q d:=by
 have c:=h.dg
 have a:6≤J↔6≤g:=by omega
 unfold z0f
 rw [a]
def Wt {k u y x w:Int}(a:u≤k)
 (hf:(y≤k∧x=y∧w=u-y)∨(k<y∧w=y-u)):
 (x≤k-6∧w≤0↔y≤k-6∧u≤y)∧
 (x≤k-6→w≤0→w=u-y):=by
 omega
end OMA.B7
namespace OMA.B7
open Bn.D9
variable {e b g E B J r d p q u z k:Int}
def zp6 (e b g r:Int):Prop:=
 b+g≤2∧(2*(e+b+g)+r+1) % 6=0
def Cut.central (h:Cut e b g E B J):
 zp6 E B J r↔zp6 e b g r:=by
 have a:=h.de
 have c:=h.db
 have d:=h.dg
 have f:=h.long
 unfold zp6
 omega
def Cut.bF (h:Cut e b g E B J)(hc:zp6 e b g r):
 B=b∧J=g∧(E+B+J)=e+b+g-(e-E):=by
 have a:=h.long
 have c:=h.db
 have d:=h.dg
 unfold zp6 at hc
 omega
def Cut.late (h:Cut e b g E B J):
 (5≤d∨5≤J)↔(5≤d∨5≤g):=by
 have a:=h.dg
 omega
def SM (k m a:Int):Prop:=
 a=10∨a=9∨(a≠-10∧k+7≤ m+a)
def qE {m:Int}(a:12≤k)(b:k+7≤z):
 SM k m (encode 9 (2*k+r+1) m z):=by
 unfold SM encode clip
 repeat' first | split | omega
end OMA.B7
namespace OMA.B7
inductive yI
 | all
 | anchored
 | upper
 | diagonal
 deriving DecidableEq
structure vY where
 xW:yI
 spent:Int
def Fp (e b g r p q d:Int):Nat→Prop
 | 0=> ¬ z0f g p q d∧d≤6
 | 1=> ¬ z0f g p q d∧d≤6∧(5≤d∨5≤g)
 | 2=> ¬ z0f g p q d∧d≤6∧(5≤d∨5≤g)∧
  vV e b g r q p=vP e b g r q p+1
 | 3=> ¬ z0f g p q d∧d≤6∧(5≤d∨5≤g)∧
  0< r∧e≤vP e b g r q p+2-(e+b+g+r)+9
 | 4=> ¬ z0f g p q d∧d≤6∧5≤d∧
  vV e b g r q p=vP e b g r q p+1∧
  3≤p∧3≤q∧4≤g
 | _=>False
def Bm (e b g r p q:Int)(i:Nat):vY:=
 let u:=vP e b g r q p
 match i with
 | 0=>⟨.all,u⟩
 | 1=>⟨if b+g≤2∧(2*(e+b+g)+r+1) % 6=0 then .upper else .anchored,u+1⟩
 | 2=>⟨if b+g≤2∧(2*(e+b+g)+r+1) % 6=0 then .diagonal else .all,u+1⟩
 | _=>⟨.anchored,u+2⟩
def FH (e b g r p q d:Int)(i:Nat):Bool:=
 let c:=!(decide (6≤g∧p≤0∧q≤0∧(4≤d∨(p=-3∧q=-3)))) && decide (d≤6)
 let a:=c && decide (5≤d∨5≤g)
 let f:=decide (vV e b g r q p=vP e b g r q p+1)
 match i with
 | 0=>c
 | 1=>a
 | 2=>a && f
 | 3=>a && decide (0< r∧e≤vP e b g r q p+2-(e+b+g+r)+9)
 | 4=>c && f && decide (5≤d∧3≤p∧3≤q∧4≤g)
 | _=>false
def Nc (e b g r p q d:Int)(i:Nat):
 FH e b g r p q d i=true↔Fp e b g r p q d i:=by
 match i with
 | 0=>simp [FH,Fp,z0f] <;> omega
 | 1=>simp [FH,Fp,z0f] <;> omega
 | 2=>simp [FH,Fp,z0f,and_assoc] <;> omega
 | 3=>simp [FH,Fp,z0f,and_assoc] <;> omega
 | 4=>simp [FH,Fp,z0f] <;> omega
 | i+5=>simp [FH,Fp]
def Mw (e b g r p q d:Int):List vY:=
 (jqd 5).filterMap fun i=>
 if FH e b g r p q d i then some (Bm e b g r p q i) else none
def Uk {e b g r p q d:Int}{i:Nat}
 (h:Fp e b g r p q d i)(a:i<5):
 Bm e b g r p q i ∈ Mw e b g r p q d:=by
 unfold Mw
 refine List.mem_filterMap.mpr ⟨i,List.mem_range.mpr a,?_⟩
 simp [(Nc e b g r p q d i).mpr h]
def EW (r L p d s ch j:Int):Prop:=
 ∃ δ:Int,-1≤ δ∧δ≤ r+1∧
 -(s-ch)≤L+δ-p∧L+δ-p≤ s-ch∧
 (p=d→s≤L+δ-p+ch+j)
def LW (r L p:Int):Int:=
 max 0 (max (p-L-r-1) (L-p-1))
def Ow {r L p d s ch j:Int}
  (hr:0≤ r)(c:0≤j):
  EW r L p d s ch j↔
   LW r L p+ch≤ s∧(p=d→s≤L+r+1-d+ch+j):=by
 unfold EW LW
 constructor
 ·rintro ⟨δ,hl,hh,lo,hi,adv⟩
  exact ⟨by omega,fun e=>by have h:=adv e;omega⟩
 ·rintro ⟨lo,hi⟩
  let v:=min (r+1) (s-ch-L+p)
  have a:-1≤v∧v≤ r+1∧-(s-ch)≤L+v-p∧L+v-p≤ s-ch:=by
   dsimp [v]
   omega
  refine ⟨v,a.1,a.2.1,a.2.2.1,a.2.2.2,?_⟩
  intro e
  have b:=hi e
  dsimp [v]
  omega
def QE (r x g p q ch j:Int):Int:=
 max (max (LW r g p) (LW r x q)+ch)
 (if 0<j∧0< ch then 7 else 1)
def K9 (r x g p q d ch j:Int):Int:=
 let top:=x+r+4-d
 min (if p=d then g+r+1-d+ch+j else top)
 (min top (if q=d then x+r+1-d+ch+j else top))
def Fh (e k r st ch:Int):Int:=
 1+(st+ch-1)*(k+r-1)+e-2-(if 0< r∧0< st then 7 else 0)
def jM {e b g r d p q s st ch j:Int}
  (hr:0≤ r)(u:0≤j)(w:1≤ s)
  (c:EW r g p d s ch j)
  (a:EW r (b+g) q d s ch j)
  (cap:s≤b+g+r+4-d)
  (f:0<j→0< ch→7≤ s)
  (v:2≤ st+ch→Fh e (e+b+g) r st ch≤e+b+g+st+s):
  let top:=K9 r (b+g) g p q d ch j
  s≤top∧QE r (b+g) g p q ch j≤top∧
   (2≤ st+ch→Fh e (e+b+g) r st ch≤e+b+g+st+top)∧
   z03 e b g r (e+b+g+st+top)≤ z03 e b g r (e+b+g+st+s):=by
 obtain ⟨k,l⟩:=(Ow hr u).mp c
 obtain ⟨m,n⟩:=(Ow hr u).mp a
 have late:s≤K9 r (b+g) g p q d ch j:=by
  unfold K9
  dsimp
  by_cases i:p=d <;> by_cases e₂:q=d <;> simp [i,e₂] at*
  all_goals omega
 have t:QE r (b+g) g p q ch j≤ s:=by
  unfold QE
  split
  ·have h:=f (by omega) (by omega)
   omega
  ·omega
 dsimp
 refine ⟨late,by omega,fun hp=> ?_,?_⟩
 ·have:=v hp
  omega
 ·unfold z03
  omega
def Ox (e b g r p q d:Int)(st ch j:Nat):Option vY:=
 let top:=K9 r (b+g) g p q d ch j
 let s:=e+b+g+st+top
 if QE r (b+g) g p q ch j≤top∧
  (st+ch<2∨Fh e (e+b+g) r st ch≤ s) then
 some ⟨if st+ch=0 then .all else .anchored,s⟩
 else none
def JI (e b g r p q d:Int):List vY:=
 if 5≤d∧d≤6∧p≠-d∧q≠-d∧(d≠5∨(p=d∧d≤g+r)∨(q=d∧d≤b+g+r)) then
 (jqd 3).flatMap fun st=>(jqd 3).flatMap fun ch=>
 (jqd (if st=0 then 2 else 1)).filterMap fun j=>Ox e b g r p q d st ch j
 else []
def SD {e b g r p q d t:Int}{st ch j:Nat}
  (hr:0≤ r)(s:5≤d∧d≤6)
  (forward:p≠-d∧q≠-d)
  (zo:d=5→(p=d∧d≤g+r)∨(q=d∧d≤b+g+r))
  (counts:st≤2∧ch≤2∧j≤1∧(st=0∨j=0))
  (u:1≤t)(cap:t≤b+g+r+4-d)
  (a:EW r g p d t ch j)
  (c:EW r (b+g) q d t ch j)
  (i:0<j→0< ch→7≤t)
  (v:2≤ st+ch→Fh e (e+b+g) r st ch≤e+b+g+st+t):
  ∃ vq ∈ JI e b g r p q d,
   vq.xW=(if st+ch=0 then .all else .anchored)∧
   z03 e b g r vq.spent≤ z03 e b g r (e+b+g+st+t):=by
 let top:=K9 r (b+g) g p q d ch j
 have l:=jM (st:=(st:Int)) (ch:=(ch:Int)) (j:=(j:Int))
  hr (by omega) u a c cap (by intro x y;exact i (by omega) (by omega))
  (by intro h;exact v (by omega))
 have m:QE r (b+g) g p q ch j≤top:=l.2.1
 have f:z03 e b g r (e+b+g+st+top)≤ z03 e b g r (e+b+g+st+t):=l.2.2.2
 have hf:d≠5∨(p=d∧d≤g+r)∨(q=d∧d≤b+g+r):=by
  by_cases h:d=5
  ·exact ks (zo h)
  ·exact kr h
 have n:st+ch<2∨Fh e (e+b+g) r st ch≤e+b+g+st+top:=by
  by_cases small:st+ch<2
  ·exact kr small
  ·exact ks (l.2.2.1 (by omega))
 let k:vY:=⟨if st+ch=0 then .all else .anchored,e+b+g+st+top⟩
 refine ⟨k,?_,rfl,f⟩
 rw [JI,if_pos (And.intro s.1 (And.intro s.2 (And.intro forward.1 (And.intro forward.2 hf))))]
 apply List.mem_flatMap.mpr
 refine ⟨st,List.mem_range.mpr (by omega),?_⟩
 apply List.mem_flatMap.mpr
 refine ⟨ch,List.mem_range.mpr (by omega),?_⟩
 apply List.mem_filterMap.mpr
 refine ⟨j,List.mem_range.mpr (by split <;> omega),?_⟩
 simpa only [Ox,top,if_pos (And.intro m n),k]
def DN (a:Bool)(r L t:Int):Int:=
 max (-9) (min 9 (if a then L+r+t else L-t))
def Fk (r L w:Int):Int:=
 if L< w then w-L-r else L-w
def NU (k r L w:Int)(hr:0≤ r)(a:r≤1):
 k-min (k-L+w) (2*k+r-(k-L+w))=Fk r L w:=by
 unfold Fk
 split <;> omega
def RM (r g X p q:Int)
 (hr:0≤ r)(b:0≤g)(a:g≤X)(c:X≤2)
 (hp:-7≤p∧p≤7)(d:-7≤q∧q≤7):
 max (Fk r g p) (Fk r X q)- 1≤11:=by
 unfold Fk
 split <;> split <;> omega
def KT (a:Bool)(r L t:Int)
 (hr:0≤ r)(c:0≤L)(b:L≤2)(d:11≤t):
 DN a r L t=DN a r L 11:=by
 cases a <;> simp [DN] <;> omega
def S9 (fx fy:Bool)(r g X k c a b:Int)
  (hr:0≤ r)(e:0≤g)(f:g≤X)(i:X≤2)
  (j:12≤k)(d:c≤11):
  (∃ t:Int,1≤t∧c≤t∧t≤k-1∧
   DN fx r g t=a∧DN fy r X t=b)↔
  (∃ t:Int,1≤t∧c≤t∧t≤11∧
   DN fx r g t=a∧DN fy r X t=b):=by
 constructor
 ·rintro ⟨t,ht,hl,j,ax,ay⟩
  by_cases h:t≤11
  ·exact ⟨t,ht,hl,h,ax,ay⟩
  ·exact ⟨11,by omega,d,by omega,
    (KT fx r g t hr e (by omega) (by omega)).symm.trans ax,
    (KT fy r X t hr (by omega) i (by omega)).symm.trans ay⟩
 ·rintro ⟨t,ht,hl,hh,ax,ay⟩
  exact ⟨t,ht,hl,by omega,ax,ay⟩
end OMA.B7
namespace OMA.B7
open Bn.D9
def D3 (a:Bool)(c:Int):Int:=if a then -c else c
def Lb (a:Bool)(r L b:Int):Prop:=
 SM 0 (if a then r+L else -L) (D3 a b)
def Ln (k r L z:Int)(flag:Bool)(hn:2≤2*k+r+1):
  D3 flag
   (encode 9 (2*k+r+1) (k-L) (if flag then 2*k+r-z else z))=
  encode 9 (2*k+r+1) (if flag then k+r+L else k-L) z:=by
 cases flag
 ·rfl
 ·simp only [D3,if_true]
  have eq:=ZJ 9 (2*k+r+1) (k+r+L) z (by decide) hn
  rw [show 2*k+r+1-1-(k+r+L)=k-L by omega,
   show 2*k+r+1-1-z=2*k+r-z by omega] at eq
  omega
def ZM (k r L z:Int)(f:Bool)
  (a:12≤k)(hn:2≤2*k+r+1)(b:k+7≤z):
  Lb f r L (encode 9 (2*k+r+1) (k-L) (if f then 2*k+r-z else z)):=by
 unfold Lb
 rw [Ln k r L z f hn]
 have hi:=qE
  (r:=r) (m:=if f then k+r+L else k-L) a b
 unfold SM at hi ⊢
 cases f <;> simp at* <;> omega
def IZ (r g x p q:Int):Int:=
 max (Fk r g p) (Fk r x q)-1
def HW (fx fy:Bool)(r g x p q a b:Int):Bool:=
 (jqd 11).any fun i=>
 let t:Int:=(i:Int)+1
 decide (IZ r g x p q≤t∧
  DN fx r g t=a∧DN fy r x t=b)
def LO {r g x k p q a b:Int}{fx fy:Bool}
 (hr:0≤ r)(e:0≤g)(d:g≤x)(f:x≤2)(h:12≤k)
 (hp:-7≤p∧p≤7)(j:-7≤q∧q≤7)
 (c:∃ t:Int,1≤t∧IZ r g x p q≤t∧t≤k-1∧
  DN fx r g t=a∧DN fy r x t=b):
 HW fx fy r g x p q a b=true:=by
 have lo:IZ r g x p q≤11:=RM r g x p q hr e d f hp j
 obtain ⟨t,u,l,v,m,n⟩:=(S9 fx fy r g x k
 (IZ r g x p q) a b hr e d f h lo).mp c
 unfold HW
 apply List.any_eq_true.mpr
 let i:=(t-1).toNat
 have hi:i<11:=by unfold i;omega
 have s:(i:Int)+1=t:=by unfold i;omega
 exact ⟨i,List.mem_range.mpr hi,by simp [s,l,m,n]⟩
end OMA.B7
namespace OMA.B7
open Bn.AY
def D5 (_e b g r p q a z:Int)(c:yI):Prop:=
 let fx:=decide (g<p)
 let fy:=decide (b+g<q)
 match c with
 | .all=>True
 | .anchored=> |a|=10∨ |z|=10
 | .upper=>
  D3 fx a=10∨D3 fy z=10∨
  (D3 fx a=-10∧Lb fy r (b+g) z)∨
  (D3 fy z=-10∧Lb fx r g a)
 | .diagonal=>HW fx fy r g (b+g) p q a z=true
def Cut.YA {e b g E B J r p q d:Int}(h:Cut e b g E B J)
  (hr:0≤ r)(hp:-6≤p∧p≤6)(hq:-6≤q∧q≤6)
  {i:Nat}(old:Fp e b g r p q d i):
  Fp E B J r p q d i:=by
 have n:=h.stage hr hq hp
 have f:vV e b g r q p=vP e b g r q p+1→
   vV E B J r q p=vP E B J r q p+1:=by
  intro z
  have eq:=n.2.2 z
  omega
 have j:¬ z0f g p q d→ ¬ z0f J p q d:=
  fun a b=>a (h.forward.mp b)
 have c:(5≤d∨5≤g)→5≤d∨5≤J:=h.late.mpr
 match i with
 | 0=>exact ⟨j old.1,old.2⟩
 | 1=>exact ⟨j old.1,old.2.1,c old.2.2⟩
 | 2=>exact ⟨j old.1,old.2.1,c old.2.2.1,f old.2.2.2⟩
 | 3=>
  obtain ⟨k,l,s,t,lim⟩:=old
  have de:=h.de
  have db:=h.db
  have dg:=h.dg
  exact ⟨j k,l,c s,t,by omega⟩
 | 4=>
  obtain ⟨k,l,m,u,hp,hq,v⟩:=old
  have w:=h.dg
  exact ⟨j k,l,m,f u,hp,hq,by omega⟩
 | i+5=>exact j2 old
def Cut.Tx {e b g E B J r p q:Int}(h:Cut e b g E B J)
  (hr:0≤ r)(hp:-6≤p∧p≤6)(hq:-6≤q∧q≤6)(i:Nat):
  let u:=Bm e b g r p q i
  let v:=Bm E B J r p q i
  v.xW=u.xW∧v.spent=u.spent-(e-E):=by
 have c:=(h.stage hr hq hp).1
 have a:=h.central (r:=r)
 unfold zp6 at a
 dsimp only
 match i with
 | 0=>exact ⟨rfl,c⟩
 | 1=>
  refine ⟨?_,?_⟩
  ·simp only [Bm,a]
  ·change vP E B J r q p+1=vP e b g r q p+1-(e-E)
   omega
 | 2=>
  refine ⟨?_,?_⟩
  ·simp only [Bm,a]
  ·change vP E B J r q p+1=vP e b g r q p+1-(e-E)
   omega
 | i+3=>
  refine ⟨rfl,?_⟩
  change vP E B J r q p+2=vP e b g r q p+2-(e-E)
  omega
def Cut.Tw {e b g E B J r p q a z:Int}
  (h:Cut e b g E B J)(hr:0≤ r)(hp:-6≤p∧p≤6)(hq:-6≤q∧q≤6)
  (i:Nat)(orig:D5 e b g r p q a z (Bm e b g r p q i).xW):
  D5 E B J r p q a z (Bm E B J r p q i).xW:=by
 rw [(h.Tx hr hp hq i).1]
 by_cases c:zp6 e b g r
 ·obtain ⟨d,f,_⟩:=h.bF c
  simpa only [d,f,D5] using orig
 ·unfold zp6 at c
  match i with
  | 0=>trivial
  | 1=>
   simpa only [Bm,if_neg c,D5] using orig
  | 2=>simp only [Bm,if_neg c,D5]
  | i+3=>
   simpa only [Bm,D5] using orig
def y4 (A:Plane):Prop:=
 ∀ e b g r p q a z:Int,
 0≤e→0≤b→0≤g→(e.toNat,b.toNat,g.toNat) ∈ E5→0≤ r→ r≤1→
 (p,q) ∈ Ec→Dk e b g r p q a z→
 ∀ vq ∈ Mw e b g r p q (max |p| |q|),
  D5 e b g r p q a z vq.xW→
  let v:=E9 A e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r vq.spent
def UH {A:Plane}(scan:y4 A)
  {e b g r p q a z s:Int}{i:Nat}(hi:i<5)
  (n:0≤e)(t:0≤b)(u:0≤g)(l:12≤e+b+g)
  (hr:0≤ r)(m:r≤1)(hp:-6≤p∧p≤6)(j:-6≤q∧q≤6)
  (x:2≤ max p.natAbs q.natAbs)
  (legal:Dk e b g r p q a z)
  (zpb:Fp e b g r p q (max |p| |q|) i)
  (y:D5 e b g r p q a z (Bm e b g r p q i).xW)
  (k:s≤(Bm e b g r p q i).spent):
  let v:=E9 A e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r s:=by
 let E:=depth e
 let B:=zp5 b g
 let J:=margin B g
 have h:Cut e b g E B J:=trim n t u l
 let w:=Bm E B J r p q i
 have f:=LV (z0q n t u l)
 have d:=Uk (h.YA hr hp j zpb) hi
 have c:=scan E B J r p q a z h.de.1 h.db.1 h.dg.1 f hr m
  (Lq hp j x) ((h.YC l hr hp j).mp legal)
  w d (h.Tw hr hp j i y)
 have eq:=(h.yF (r:=r) (p:=p) (q:=q) (a:=a) (z:=z) (A:=A))
 dsimp only at c ⊢
 rw [eq]
 have shift:=(h.Tx hr hp j i).2
 have pay:=h.pay r s w.spent (by
  change s-(Bm E B J r p q i).spent≤_
  have C:=h.db.2.1
  have D:=h.dg.2.1
  omega)
 exact ⟨c.1,c.2.1,Int.le_trans c.2.2 pay⟩
end OMA.B7
namespace OMA.B7
open Bn.AY Bn.DE Bn.Aw
private def Gk (_e b g r p q:Int)(i:Nat):Square:=
 let t:=(i:Int)+1
 Dm (DN (decide (g<p)) r g t)
 (DN (decide (b+g<q)) r (b+g) t)
private def Lv (e b g r p q:Int)(i:Nat):
 (Gk e b g r p q i).x<21∧(Gk e b g r p q i).y<21:=by
 dsimp only [Gk,Dm,DN]
 omega
private def KR (e b g r p q:Int)(i a:Nat):Nat:=
 if IZ r g (b+g) p q≤(i:Int)+1
 then bit 21 (Gk e b g r p q i) ||| a else a
def GJ (e b g r p q:Int):Nat:=
 (jqd 11).foldr (KR e b g r p q) 0
def Pq (e b g r p q:Int):
 Aa 441 (GJ e b g r p q):=by
 unfold GJ
 generalize jqd 11=is
 induction is with
 | nil=>exact ⟨ke (by decide),by simp [AH]⟩
 | cons i is ih=>
 simp only [List.foldr_cons,KR]
 split
 ·obtain ⟨a,c⟩:=Lv e b g r p q i
  exact Db (GO 21 _ a c) ih
 ·exact ih
def QV {e b g r p q a z:Int}
  (d:D5 e b g r p q a z .diagonal):
  AH (GJ e b g r p q) (ix 21 (Dm a z))=1:=by
 change HW _ _ _ _ _ _ _ a z=true at d
 unfold HW at d
 obtain ⟨i,f,t⟩:=List.any_eq_true.mp d
 simp only [decide_eq_true_eq] at t
 obtain ⟨h,j,k⟩:=t
 have l:Gk e b g r p q i=Dm a z:=by
  simp only [Gk,j,k]
 obtain ⟨m,n⟩:=Lv e b g r p q i
 rw [←l]
 have c:ix 21 (Gk e b g r p q i)<441:=BK m n
 apply (Bc (Pq e b g r p q) c).mp
 unfold GJ
 generalize jqd 11=is at f ⊢
 induction is with
 | nil=>cases f
 | cons u is ih=>
  simp only [List.foldr_cons,KR]
  rcases List.mem_cons.mp f with rfl|mem
  ·rw [if_pos h,kl,j1]
   apply kr
   simp [bit,AN,km]
  ·split
   ·rw [kl,j1]
    exact ks (ih mem)
   ·exact ih mem
private def MJ (f:Bool):Nat:=if f then 0 else 20
private def QZ (f:Bool):Nat:=MJ (!f)
private def Kt (f:Bool)(r L:Int):Nat×Nat:=
 let t:=min 9 (max (-9) (7-(if f then r+L else -L)))
 if f then (0,(11-t).toNat) else ((t+10).toNat,21)
private def TI (f:Bool)(r L:Int):(Kt f r L).2≤21:=by
 cases f <;> simp [Kt];omega
private def Lj {f:Bool}{r L z:Int}(a:-10≤z∧z≤10)
 (on:Lb f r L z):
 (Kt f r L).1≤(z+10).toNat∧(z+10).toNat<(Kt f r L).2:=by
 cases f <;> simp [Kt,Lb,SM,D3] at on ⊢ <;> omega
private def VY {f:Bool}{z:Int}(on:D3 f z=10):
 (z+10).toNat=MJ f:=by
 cases f <;> simp [D3,MJ] at on ⊢ <;> omega
private def VE {f:Bool}{z:Int}(on:D3 f z=-10):
 (z+10).toNat=QZ f:=by
 cases f <;> simp [D3,QZ,MJ] at on ⊢ <;> omega
private def kQ {y lo hi:Nat}(a:y<21)(e:hi≤21):
 Aa 441 (FQ 21 y lo hi):=by
 apply JK
 intro j b
 obtain ⟨i,c,d⟩:=(Br (by decide:0<21*AN)).mp b
 exact ⟨21*(lo+i)+y,BK (show lo+i<21 by omega) a,by rw [d];simp only [AN];omega⟩
private def lH {x lo hi:Nat}(a:x<21)(e:hi≤21):
 Aa 441 (FU 21 x lo hi):=by
 apply JK
 intro j b
 obtain ⟨i,c,d⟩:=(Br (by decide:0<AN)).mp b
 exact ⟨21*x+(lo+i),BK a (show lo+i<21 by omega),by rw [d];simp only [AN];omega⟩
private def pO {x y lo hi:Nat}(a:lo≤x)(b:x<hi):
 (FQ 21 y lo hi).testBit (8*ix 21 ⟨x,y⟩)=true:=
 (Br (by decide:0<21*AN)).mpr ⟨x-lo,by omega,by simp only [AN,ix];omega⟩
private def pU {x y lo hi:Nat}(a:lo≤y)(b:y<hi):
 (FU 21 x lo hi).testBit (8*ix 21 ⟨x,y⟩)=true:=
 (Br (by decide:0<AN)).mpr ⟨y-lo,by omega,by simp only [AN,ix];omega⟩
def Iz (_e b g r p q:Int):Nat:=
 let f:=decide (g<p)
 let h:=decide (b+g<q)
 let a:=Kt f r g
 let c:=Kt h r (b+g)
 FU 21 (MJ f) 0 21 ||| FQ 21 (MJ h) 0 21 |||
 FU 21 (QZ f) c.1 c.2 ||| FQ 21 (QZ h) a.1 a.2
private def Kh (f:Bool):MJ f<21∧QZ f<21:=by
 cases f <;> decide
def SH (e b g r p q:Int):
  Aa 441 (Iz e b g r p q):=by
 dsimp [Iz]
 exact Db (Db (Db (lH (Kh _).1 (by decide))
  (kQ (Kh _).1 (by decide))) (lH (Kh _).2 (TI _ _ _)))
  (kQ (Kh _).2 (TI _ _ _))
def T9 {e b g r p q a z:Int}
  (f:-10≤a∧a≤10)(h:-10≤z∧z≤10)
  (c:D5 e b g r p q a z .upper):
  AH (Iz e b g r p q) (ix 21 (Dm a z))=1:=by
 let u:=(a+10).toNat
 let v:=(z+10).toNat
 let fx:=decide (g<p)
 let fy:=decide (b+g<q)
 have i:u<21:=by unfold u;omega
 have j:v<21:=by unfold v;omega
 have d:ix 21 (Dm a z)<441:=BK i j
 apply (Bc (SH e b g r p q) d).mp
 simp only [Iz,kl,j1]
 change D3 fx a=10∨D3 fy z=10∨
  (D3 fx a=-10∧Lb fy r (b+g) z)∨
  (D3 fy z=-10∧Lb fx r g a) at c
 rcases c with ux | uy | ⟨lx,ry⟩ | ⟨ly,rx⟩
 ·apply kr;apply kr;apply kr
  rw [←VY ux]
  exact pU (Nat.zero_le v) j
 ·apply kr;apply kr;apply ks
  rw [←VY uy]
  exact pO (Nat.zero_le u) i
 ·apply kr;apply ks
  rw [←VE lx]
  exact pU (Lj h ry).1 (Lj h ry).2
 ·apply ks
  rw [←VE ly]
  exact pO (Lj f rx).1 (Lj f rx).2
private def h2A:Nat:=
 FU 21 0 0 21 ||| FU 21 20 0 21 ||| FQ 21 0 0 21 ||| FQ 21 20 0 21
private def Z1:Nat:=eval% h2A
private def Xh:Z1=h2A:=by decide+kernel
private def h2z {s:Square}(a:s.x<21)(b:s.y<21)
 (c:s.x=0∨s.x=20∨s.y=0∨s.y=20):AH h2A (ix 21 s)=1:=by
 have d:Aa 441 h2A:=by
  unfold h2A
  exact Db (Db (Db (lH (by decide:0<21) (by decide:21≤21))
   (lH (by decide:20<21) (by decide:21≤21)))
   (kQ (by decide:0<21) (by decide:21≤21)))
   (kQ (by decide:20<21) (by decide:21≤21))
 apply (Bc d (BK a b)).mp
 rcases s with ⟨x,y⟩
 simp only [h2A,kl,j1]
 rcases c with hx'|hx'|hy'|hy'
 ·change x=0 at hx'
  subst x
  exact kr (kr (kr (pU (Nat.zero_le y) b)))
 ·change x=20 at hx'
  subst x
  exact kr (kr (ks (pU (Nat.zero_le y) b)))
 ·change y=0 at hy'
  subst y
  exact kr (ks (pO (Nat.zero_le x) a))
 ·change y=20 at hy'
  subst y
  exact ks (pO (Nat.zero_le x) a)
def Ob (e b g r p q:Int):yI→Nat
 | .all=>z01 21
 | .anchored=>Z1
 | .upper=>Iz e b g r p q
 | .diagonal=>GJ e b g r p q
def WH {e b g r p q a z:Int}{c:yI}
  (j:-10≤a∧a≤10)(k:-10≤z∧z≤10)
  (d:D5 e b g r p q a z c):
  AH (Ob e b g r p q c) (ix 21 (Dm a z))=1:=by
 let s:=Dm a z
 have h:s.x<21:=by dsimp [s,Dm];omega
 have i:s.y<21:=by dsimp [s,Dm];omega
 have l:(s.x:Int)-10=a:=by dsimp [s,Dm];omega
 have m:(s.y:Int)-10=z:=by dsimp [s,Dm];omega
 cases c
 ·exact (Bp 441).2 _ (BK h i)
 ·rw [Ob,Xh]
  apply h2z h i
  simp only [D5] at d
  by_cases f:0≤a <;> by_cases hzy:0≤z <;>
   simp [abs_of_nonneg,abs_of_neg,f,hzy,lt_of_not_ge] at d <;> omega
 ·exact T9 j k d
 ·exact QV d
end OMA.B7
namespace OMA.BH
open OMA.B7 OMA.S_oeis_a225552
def Az (k r:ℤ)(a:Bool)(x:ℤ):ℤ:=
 if a then 2*k+r-x else x
def Ls {k r a:ℤ}(f:Bool)(hr:0≤ r)
 (b:k-1≤a∧a≤k+1):
 k-1≤Az k r f a∧Az k r f a≤k+r+1:=by
 cases f <;> simp [Az] <;> omega
def Kr (k r w b:ℤ)(f:Bool):
  |Az k r f w-Az k r f b|=|b-w|:=by
 cases f
 ·simpa [Az] using (abs_sub_comm w b)
 ·simp only [Az,if_true]
  rw [show 2*k+r-w-(2*k+r-b)=b-w by omega]
def GQ {k r b:ℤ}{f:Bool}(hr:0≤ r)
 (a:Az k r f b≤k):
 min b (2*k+r-b)=Az k r f b:=by
 cases f <;> simp [Az] at* <;> omega
private def vQ.Yd {E:Prop}{s ch j:ℕ}
 {a₀ w b k r:ℤ}(h:vQ E s ch j a₀ w b)(f:Bool)
 (few:ch≤2)
 (critical:5≤|Az k r f w-Az k r f b|):
 let U:=Az k r f w
 let V:=Az k r f b
 let A:=Az k r f a₀
 (0<U-V∧(s:ℤ)-ch-j≤A-U)∨(U-V<0∧(s:ℤ)-ch-j≤U-A):=by
 rw [Kr] at critical
 rcases h.critical few critical with pos | neg
 all_goals
 cases f <;> simp [Az] <;> omega
def vQ.YF {E:Prop}{s ch j:ℕ}
  {a₀ w b k r d:ℤ}(h:vQ E s ch j a₀ w b)(f:Bool)
  (hr:0≤ r)(center:k-1≤a₀∧a₀≤k+1)
  (lower:Az k r f b≤k)
  (few:ch≤2)(skip:j≤1)(large:5≤d):
  let L:=k-Az k r f b
  let p:=Az k r f w-Az k r f b
  EW r L p d s ch j∧p≠-d:=by
 let U:=Az k r f w
 let V:=Az k r f b
 let A:=Az k r f a₀
 let L:=k-V
 let p:=U-V
 have c:=Ls f hr center
 have e:k-1≤A∧A≤k+r+1:=c
 have g:V≤k:=lower
 obtain ⟨lo,hi⟩:=abs_le.mp h.DX0
 have move:-(s-(ch:ℤ))≤A-U∧A-U≤ s-(ch:ℤ):=by
  cases f <;> simp [A,U,Az] <;> omega
 have a:∀ big:5≤|p|,
   (0<p∧(s:ℤ)-ch-j≤A-U)∨(p<0∧(s:ℤ)-ch-j≤U-A):=
  fun big=>h.Yd f few big
 have delta:L+(A-k)-p=A-U:=by dsimp [L,p];omega
 change EW r L p d s ch j∧p≠-d
 refine ⟨⟨A-k,by omega,by omega,by rw [delta];exact move.1,
  by rw [delta];exact move.2,?_⟩,?_⟩
 ·intro eq
  have big:5≤|p|:=by rw [eq,abs_of_nonneg (by omega:0≤d)];exact large
  have hw:=a big
  rw [delta]
  omega
 ·intro eq
  have big:5≤|p|:=by
   rw [eq,abs_of_neg (by omega:-d<0)]
   omega
  have hw:=a big
  dsimp only [p] at*
  omega
def Oy {a w b k r:ℤ}(f:Bool)
 (hr:0≤ r)(c:k-1≤a∧a≤k+1)
 (forward:Az k r f w-Az k r f b≠-5)
 (d:(b-w=5∧a+1≤ w)∨(w-b=5∧w+1≤a)):
 Az k r f w-Az k r f b=5∧
  5≤k-Az k r f b+r:=by
 have bounds:=Ls f hr c
 cases f <;> simp [Az] at* <;> omega
structure vZ (r L₁ L₂ p q d:ℤ)(s ch j:ℕ):Prop where
 distance:5≤d∧d≤6
 used:0< s
 counts:ch≤2∧j≤1
 first:EW r L₁ p d s ch j
 second:EW r L₂ q d s ch j
 forward:p≠-d∧q≠-d
 zo:d=5→(p=d∧d≤L₁+r)∨(q=d∧d≤L₂+r)
 cap:(s:ℤ)≤ max L₁ L₂+r+4-d
def vZ.swap {r L₁ L₂ p q d:ℤ}{s ch j:ℕ}
 (h:vZ r L₁ L₂ p q d s ch j):
 vZ r L₂ L₁ q p d s ch j:=
 ⟨h.distance,h.used,h.counts,h.second,h.first,
 ⟨h.forward.2,h.forward.1⟩,fun hd=>(h.zo hd).symm,
 by simpa only [max_comm] using h.cap⟩
private def ZD {n s ch j:ℕ}{c e d w q b:Point}
 (h:CX0 n c e d s ch j w q b)
 (a:Far 7 c d)(contact:¬ Far 7 w b):0< s:=by
 cases h
 ·exact (contact a).elim
 ·omega
 ·omega
def CX0.jR {n s ch j:ℕ}{k r:ℤ}
  {w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s ch j w q b)
  (initial:Far 7 w₀ b₀)(contact:¬ Far 7 w b)
  (hr:0≤ r∧r≤1)(side:(n:ℤ)=2*k+r+1)
  (center:k-1≤ w₀.1∧w₀.1≤k+1∧k-1≤ w₀.2∧w₀.2≤k+1)
  (fx fy:Bool)
  (lx:Az k r fx b.1≤k)(ly:Az k r fy b.2≤k):
  vZ r (k-Az k r fx b.1) (k-Az k r fy b.2)
   (Az k r fx w.1-Az k r fx b.1)
   (Az k r fy w.2-Az k r fy b.2)
   (Gv w b) s ch j:=by
 have zp0:2*k+1≤n∧(n:ℤ)≤2*k+2:=by omega
 have used:=ZD h initial contact
 have c:=h.YI zp0 center
 have d:=h.Jv.1
 have a:=h.kP used
 have g:=(G8 5 w b).mp a
 have l:Gv w b≤6:=by
  by_contra ht
  exact contact ((G8 7 w b).mpr (by omega))
 obtain ⟨m,p⟩:=h.axis_accounts
 have x:=m.YF fx hr.1 ⟨center.1,center.2.1⟩ lx c d g
 have y:=p.YF fy hr.1 ⟨center.2.2.1,center.2.2.2⟩ ly c d g
 have e:=h.contact_clock zp0.1 center c a
 have depth:BJ n b=
   min (Az k r fx b.1) (Az k r fy b.2):=by
  unfold BJ
  rw [show (n:ℤ)-1-b.1=2*k+r-b.1 by omega,show (n:ℤ)-1-b.2=2*k+r-b.2 by omega,
   GQ hr.1 lx,GQ hr.1 ly]
 rw [depth] at e
 refine ⟨⟨g,l⟩,used,⟨c,d⟩,x.1,y.1,⟨x.2,y.2⟩,?_,by omega⟩
 intro f
 have ht:¬ Far 6 w b:=by
  intro i
  have:=(G8 6 w b).mp i
  omega
 rcases h.contact_five_progress used c ht with L | R
 ·have fwd:=x.2
  rw [f] at fwd
  have res:=Oy fx hr.1 ⟨center.1,center.2.1⟩ fwd L
  exact kr ⟨res.1.trans f.symm,by simpa only [f] using res.2⟩
 ·have fwd:=y.2
  rw [f] at fwd
  have res:=Oy fy hr.1 ⟨center.2.2.1,center.2.2.2⟩ fwd R
  exact ks ⟨res.1.trans f.symm,by simpa only [f] using res.2⟩
end OMA.BH
namespace OMA.B7
def Cut.Vg
  {e b g E B J r d t ch j δ η p q:Int}
  (h:Cut e b g E B J)
  (hr:0≤ r∧r≤1)(hd:5≤d∧d≤6)
  (hj:0≤j∧j≤1)
  (_hch:0≤ ch∧ch≤2)
  (hdc:-1≤ δ∧δ≤ r+1)(hec:-1≤ η∧η≤ r+1)
  (hp:-d≤p∧p≤d)(hq:-d≤q∧q≤d)
  (hbehind:q≠-d)
  (pn:-(t-ch)≤b+g+δ-p∧b+g+δ-p≤t-ch)
  (qn:-(t-ch)≤g+η-q∧g+η-q≤t-ch)
  (qa:q=d→t≤g+η-q+ch+j)
  (gap:d=5→(p=d∧d≤b+g+r)∨(q=d∧d≤g+r)):
  let T:=t-((b-B)+(g-J))
  (-(T-ch)≤B+J+δ-p∧B+J+δ-p≤T-ch)∧
  (-(T-ch)≤J+η-q∧J+η-q≤T-ch)∧
  (d=5→(p=d∧d≤B+J+r)∨(q=d∧d≤J+r)):=by
 have s:=h.db
 have u:=h.dg
 have v:=h.long
 have l:b+g-7≤t-ch:=by omega
 have c:B≠b→q≠d:=by
  intro w m
  have i:=qa m
  omega
 dsimp
 refine ⟨by omega,?_,?_⟩
 ·by_cases eq:B=b
  ·omega
  ·have x:=c eq
   have k:-d+1≤q:=by omega
   have f:q≤d-1:=by omega
   omega
 ·intro n
  obtain a | a:=gap n
  ·exact kr ⟨a.1,by omega⟩
  ·exact ks ⟨a.1,by omega⟩
end OMA.B7
namespace OMA.B7
open OMA.BH
private def Cut.WZ {e b g E B J r t:Int}{st ch:Nat}
  (h:Cut e b g E B J)(hr:0≤ r∧r≤1)
  (s₂:st≤2)(c₂:ch≤2)(many:2≤ st+ch)
  (change:(b-B)+(g-J)=0∨13≤t-((b-B)+(g-J)))
  (old:Fh e (e+b+g) r st ch≤e+b+g+st+t):
  Fh E (E+B+J) r st ch≤E+B+J+st+t-((b-B)+(g-J)):=by
 let loss:ℤ:=if 0< r∧0<(st:ℤ) then 7 else 0
 have a:0≤loss:=by unfold loss;split <;> omega
 have f:=h.de.2.1
 have i:=h.db.2.1
 have j:=h.dg.2.1
 have small:=h.small
 change 1+((st:ℤ)+ch-1)*(e+b+g+r-1)+e-2-loss≤e+b+g+st+t at old
 change 1+((st:ℤ)+ch-1)*(E+B+J+r-1)+E-2-loss≤E+B+J+st+t-((b-B)+(g-J))
 by_cases d:st+ch=2
 ·have m:(st:ℤ)+ch-1=1:=by omega
  simp only [m,Int.one_mul] at old ⊢
  omega
 ·by_cases c:st+ch=3
  ·have m:(st:ℤ)+ch-1=2:=by omega
   rw [m] at old ⊢
   omega
  ·have m:(st:ℤ)+ch-1=3:=by omega
   rw [m] at old ⊢
   omega
def Cut.jN {e b g E B J r p q d:Int}{s st ch j:Nat}
  (cut:Cut e b g E B J)(hr:0≤ r∧r≤1)
  (trace:vZ r g (b+g) p q d s ch j)
  (hp:-d≤p∧p≤d)(hq:-d≤q∧q≤d)
  (st₂:st≤2)(zAH:st=0∨j=0)
  (wait:0<j→0< ch→7≤ s)
  (yZ:2≤ st+ch→Fh e (e+b+g) r st ch≤e+b+g+st+s):
  ∃ vq ∈ JI E B J r p q d,
   vq.xW=(if st+ch=0 then .all else .anchored)∧
   z03 E B J r vq.spent≤ z03 e b g r (e+b+g+st+s):=by
 obtain ⟨δ,u,v,H,K,A⟩:=trace.first
 obtain ⟨P,w,x,L,M,N⟩:=trace.second
 have Q:=trace.distance
 have f:=trace.counts
 have C:=trace.forward
 have Y:=trace.used
 have D:=trace.zo
 obtain ⟨k,y,F⟩:=cut.Vg hr Q
  (by omega:0≤(j:ℤ)∧(j:ℤ)≤1) (by omega:0≤(ch:ℤ)∧(ch:ℤ)≤2)
  ⟨w,x⟩ ⟨u,v⟩ hq hp C.1 ⟨L,M⟩ ⟨H,K⟩ A
  (fun h=>(D h).symm)
 let T:=(s:ℤ)-((b-B)+(g-J))
 have a:EW r J p d T ch j:=by
  refine ⟨δ,u,v,y.1,y.2,?_⟩
  intro R
  have a:=A R
  have Z:=cut.db.2.1
  dsimp [T]
  omega
 have c:EW r (B+J) q d T ch j:=by
  refine ⟨P,w,x,k.1,k.2,?_⟩
  intro S
  have b:=N S
  dsimp [T]
  omega
 have l:(b-B)+(g-J)=0∨13≤T:=by
  rcases cut.long with ⟨eqB,eqJ⟩ | zR
  ·exact kr (by omega)
  ·exact ks (by
    have i:=k.2
    change B+J+P-q≤T-ch at i
    omega)
 have G:1≤T:=by rcases l with t | t <;> dsimp [T] at* <;> omega
 have m:0<j→0< ch→7≤T:=by
  intro U V
  have old:=wait U V
  rcases l with t | t <;> dsimp [T] at* <;> omega
 have cap:T≤B+J+r+4-d:=by
  have old:=trace.cap
  have hb:=cut.db.1
  have W:=cut.db.2.1
  dsimp [T]
  omega
 have X:∀ q:2≤ st+ch,Fh E (E+B+J) r st ch≤E+B+J+st+T:=by
  intro z
  have paid:=cut.WZ hr st₂ f.1 z l (yZ z)
  dsimp [T]
  omega
 obtain ⟨vq,O,n,paid⟩:=SD
  hr.1 Q C (fun h=>(F h).symm) ⟨st₂,f.1,f.2,zAH⟩
  G cap a c m X
 refine ⟨vq,O,n,paid.trans ?_⟩
 apply cut.pay
 dsimp [T]
 omega
end OMA.B7
namespace OMA.B7
open Bn.AY OMA.BH
def Ly (A:Plane):Prop:=
 ∀ e b g r p q a z:Int,
 0≤e→0≤b→0≤g→(e.toNat,b.toNat,g.toNat) ∈ E5→0≤ r→ r≤1→
 (p,q) ∈ Ec→Dk e b g r p q a z→
 ∀ vq ∈ JI e b g r p q (max |p| |q|),
  D5 e b g r p q a z vq.xW→
  let v:=E9 A e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r vq.spent
def Se {A:Plane}(scan:Ly A)
  {e b g r p q a z elapsed:Int}{s st ch j:Nat}
  (x:0≤e)(y:0≤b)(C:0≤g)(t:12≤e+b+g)
  (hr:0≤ r∧r≤1)
  (f:vZ r g (b+g) p q (max |p| |q|) s ch j)
  (i:st≤2)(u:st=0∨j=0)
  (n:0<j→0< ch→7≤ s)
  (H:2≤ st+ch→Fh e (e+b+g) r st ch≤e+b+g+st+s)
  (anchored:0< st+ch→ |a|=10∨ |z|=10)
  (legal:Dk e b g r p q a z)
  (clock:elapsed≤e+b+g+st+s):
  let v:=E9 A e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r elapsed:=by
 let E:=depth e
 let B:=zp5 b g
 let J:=margin B g
 have cut:Cut e b g E B J:=trim x y C t
 have K:=f.distance
 have k:=(abs_le.mp (le_max_left |p| |q|))
 have l:=(abs_le.mp (le_max_right |p| |q|))
 have hp:-6≤p∧p≤6:=by omega
 have D:-6≤q∧q≤6:=by omega
 have size:2≤ max p.natAbs q.natAbs:=by
  rw [←Int.natCast_natAbs p,←Int.natCast_natAbs q] at K
  omega
 obtain ⟨F,w,xW,paid⟩:=cut.jN hr f k l i u n H
 have d:D5 E B J r p q a z F.xW:=by
  by_cases G:st+ch=0
  ·simp [xW,G,D5]
  ·simp only [xW,if_neg G,D5]
   exact anchored (by omega)
 have m:=LV (z0q x y C t)
 have c:=scan E B J r p q a z cut.de.1 cut.db.1 cut.dg.1 m hr.1 hr.2
  (Lq hp D size) ((cut.YC t hr.1 hp D).mp legal)
  F w d
 have h:z03 e b g r (e+b+g+st+s)≤ z03 e b g r elapsed:=by
  unfold z03
  omega
 dsimp only at c ⊢
 rw [cut.yF]
 exact ⟨c.1,c.2.1,c.2.2.trans (paid.trans h)⟩
end OMA.B7
namespace OMA.B7
private def Jy (m:yI):List vY→Option Int
 | []=>none
 | t::ts=>
 let tail:=Jy m ts
 if t.xW=m then some (max t.spent (tail.getD t.spent)) else tail
private def W5 {t:vY}{b:List vY}(h:t ∈ b):
 ∃ s,Jy t.xW b=some s∧t.spent≤ s:=by
 induction b with
 | nil=>cases h
 | cons u b ih=>
 rcases List.mem_cons.mp h with eq | tail
 ·subst u
  exact ⟨max t.spent ((Jy t.xW b).getD t.spent),by simp [Jy],by omega⟩
 ·obtain ⟨s,eq,le⟩:=ih tail
  by_cases a:u.xW=t.xW
  ·exact ⟨max u.spent s,by simp [Jy,a,eq],by omega⟩
  ·exact ⟨s,by simp [Jy,a,eq],le⟩
private inductive Ticket4
 | box : Option Int→Option Int→Option Int→Option Int→Ticket4
private def tickAdd (a:Option Int)(s:Int):Option Int:=some (max s (a.getD s))
private def tickFold : List vY→Ticket4
 | []=>.box none none none none
 | t::ts=>
  match tickFold ts,t.xW with
  | .box a b c d,.all=>.box (tickAdd a t.spent) b c d
  | .box a b c d,.anchored=>.box a (tickAdd b t.spent) c d
  | .box a b c d,.upper=>.box a b (tickAdd c t.spent) d
  | .box a b c d,.diagonal=>.box a b c (tickAdd d t.spent)
private def tickAt : Ticket4→yI→Option Int
 | .box a _ _ _,.all=>a
 | .box _ b _ _,.anchored=>b
 | .box _ _ c _,.upper=>c
 | .box _ _ _ d,.diagonal=>d
private def tickExact (ts:List vY)(m:yI):tickAt (tickFold ts) m=Jy m ts:=by
 induction ts with
 | nil=>cases m <;> rfl
 | cons t ts ih=>
  cases h:tickFold ts <;> cases k:t.xW <;> cases m <;>
   simp_all [tickFold,tickAt,tickAdd,Jy]
def MW (e:List vY):List vY:=
 match tickFold e with
 | .box a b c d=>
  ([.all,.anchored,.upper,.diagonal]:List yI).filterMap fun m=>
  (tickAt (.box a b c d) m).map fun s=>⟨m,s⟩
def UN {e b g r:Int}{t:vY}{ts:List vY}
 (h:t∈ts):
 ∃ u∈MW ts,u.xW=t.xW∧z03 e b g r u.spent≤z03 e b g r t.spent:=by
 obtain ⟨s,f,i⟩:=W5 h
 let u:vY:=⟨t.xW,s⟩
 unfold MW
 cases hh:tickFold ts with
 | box a b c d=>
  have eq:tickAt (.box a b c d) t.xW=Jy t.xW ts:=by
   simpa only [hh] using tickExact ts t.xW
  refine ⟨u,List.mem_filterMap.mpr ⟨t.xW,?_,by simp [eq,f,u]⟩,rfl,?_⟩
  ·cases t.xW <;> simp
  ·unfold z03
   dsimp only [u]
   omega
end OMA.B7
namespace OMA.B7
open Bn.D9 Bn.DX Bn.AY Bn.Aw Bn.DE
open OMA.Bq
def F8 (e b g r p q:Int):List vY:=
 Mw e b g r p q (max |p| |q|)++JI e b g r p q (max |p| |q|)
def LX (a:Nat)(e b g r p q:Int):Bool:=
 if 0≤e+b+p∧e+b+p<2*(e+b+g)+r+1∧0≤e+q∧e+q<2*(e+b+g)+r+1 then
  match MW (F8 e b g r p q) with
  | []=>true
  | t::ts=>
   (AQ a fun word=>
   AQ (GF (Jb e b g r) (Gm e b) (Jw e b p q)) fun legal=>
    if (t::ts).all (fun z=>
    e6 441 (legal &&& Ob e b g r p q z.xW) word (z03 e b g r z.spent))
    then 1 else 0)==1
 else true
def Rm (P:Ds)(e b g r p q:Int):Bool:=
 LX (Dd P (key 9 7 10 (e+b+g) r (e+b) e) (p,q)) e b g r p q
def Nk (a:Nat)(p q:Int):Nat:=
 if max p.natAbs q.natAbs<9 then
 slice a (BL (p+8).toNat (q+8).toNat 0) 441
 else 0
def Kq {n b z:Int}(h:Da 9 n b z):
  -10≤z∧z≤10:=by
 rcases h with e|e|⟨lo,hi⟩
 ·omega
 ·omega
 ·have a:=Ho 9 (1-b) (by decide)
  have c:=Ho 9 (n-2-b) (by decide)
  omega
def SF {P:Ds}{e b g r p q a z:Int}{t:vY}
  (w:0≤e)(x:0≤b)(y:12≤e+b+g)(hr:0≤ r)
  (c:Rm P e b g r p q=true)
  (legal:Dk e b g r p q a z)
  (A:t ∈ F8 e b g r p q)
  (B:D5 e b g r p q a z t.xW):
  let v:=E9 (Dd P) e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r t.spent:=by
 have k:=legal.1
 have l:=legal.2.1
 have m:=Kq legal.2.2.1
 have n:=Kq legal.2.2.2.1
 obtain ⟨u,j,C,paid⟩:=UN (e:=e) (b:=b) (g:=g) (r:=r) A
 simp only [Rm,LX] at c
 rw [if_pos ⟨k.1,k.2,l.1,l.2⟩] at c
 obtain ⟨D,E,hm⟩:=List.exists_cons_of_ne_nil
  (show MW (F8 e b g r p q)≠[] from fun h=>by simpa [h] using j)
 rw [hm] at j
 rw [hm] at c
 dsimp only at c
 rw [Bd,Bd,beq_iff_eq] at c
 split at c
 ·next ok=>
  have h:=List.all_eq_true.mp ok u j
  rw [C] at h
  have f:=Zm P (key 9 7 10 (e+b+g) r (e+b) e) (p,q)
  have s:=Ml w x y hr m n legal
  have i:=WH m n B
  simp only [ix,Dm] at s i
  have d:=ZK f h
   (BK (show (a+10).toNat<21 by omega) (show (z+10).toNat<21 by omega))
   (by rw [EK,s,i];decide)
  exact ⟨d.1,d.2.1,Int.le_trans d.2.2 paid⟩
 ·contradiction
end OMA.B7
namespace Bn.Aw
open Bn.AY Bn.DE
def Mh (m a raw b:Nat):Nat:=
 let guard:=Bj m
 let c:=A9 8 m*5
 let paid:=DZ guard raw c &&& DZ guard b raw
 a ^^^ (a &&& paid)
def QO {m d raw a i:Nat}
 (hr:Ao m raw)(h:Ao m a)(hi:i< m)
 (c:AH d i=1)(b:AH (Mh m d raw a) i=0):
 5≤AH raw i∧AH raw i≤AH a i:=by
 obtain ⟨j,k⟩:=Bp m
 obtain ⟨l,n⟩:=BW j (by decide:5<128)
 have f:=(Dt hr l).2 i hi
 have g:=(Dt h hr).2 i hi
 simp only [Mh,IE,EK,c,f,g,n i hi,k i hi,ka] at b
 by_cases e:5≤AH raw i <;> by_cases upper:AH raw i≤AH a i <;>
 simp [e,upper] at b ⊢
def Tn (n:Nat)(b:Square):
 (B8 n 9 b).length=Dr n b.y*Dr n b.x:=
 DS _ _ _ _
def Fj (n:Nat)(b:Square):Nat:=
 let r:=A9 3528 (Dr n b.y*Dr n b.x)
 let check:=LR (H7 n b) r ((r<<<3527)-r) (AG n 9 b b)
 RV n b &&& TN n b &&& (z01 21*r ^^^ check) &&& (z02 n 9 b*r)
def SG {n:Nat}{b w:Square}{j k:Nat}
  (d:b.x+10≤n)(c:b.y+10≤n)
  (e:k<(B8 n 9 b).length)(hi:j<441)(g:(B8 n 9 b)[k]=w)
  (far:sep w b=true)(a:AH (GF n b w) j=1):
  AH (Fj n b) (441*k+j)=1:=by
 rw [Fj,←Tn n b,X0 d c]
 have eq:=(DQ (f:=Tk n 9 b) (fun z _=>VQ n 9 b z)).2 k j e hi
 rw [eq,g]
 have all:=(Bp 441).2 j hi
 change AH (z01 21) j=1 at all
 simp only [Tk,LI,far,if_true,Qv,GF,OM,EK,IE] at a ⊢
 rw [all]
 rw [all] at a
 have i:=(NC 21 (AG n 9 b w) (AG n 9 b b)
  (Ak n 9 b.x w.x) (Ak n 9 b.y w.y)
  (Ak n 9 b.x b.x) (Ak n 9 b.y b.y)).2 j hi
 have h:1 &&& AH (FZ 21 (AG n 9 b w) (AG n 9 b b)) j=
   AH (FZ 21 (AG n 9 b w) (AG n 9 b b)) j:=by
  rcases show AH (FZ 21 (AG n 9 b w) (AG n 9 b b)) j=0∨
    AH (FZ 21 (AG n 9 b w) (AG n 9 b b)) j=1 by omega with h|h
  ·rw [h];decide
  ·rw [h];decide
 rw [h]
 rw [Nat.and_assoc,Nat.and_comm (AH (z02 n 9 b) j)] at a
 exact a
end Bn.Aw
namespace OMA.B7
open Bn.AY Bn.Aw Bn.DE Bn.D9 OMA.Bq
def OQ {p q:Int}(h:(p,q)∈Ec):
 (-6≤p∧p≤6)∧(-6≤q∧q≤6)∧2≤ max p.natAbs q.natAbs:=by
 unfold Ec at h
 obtain ⟨i,b,a⟩:=List.mem_flatMap.mp h
 obtain ⟨j,c,eq⟩:=List.mem_map.mp a
 obtain ⟨hj,gap⟩:=List.mem_filter.mp c
 have hi:=List.mem_range.mp b
 have hj:=List.mem_range.mp hj
 simp only [decide_eq_true_eq] at gap
 have d:=Prod.mk.inj eq
 obtain ⟨hp,e⟩:=d
 rw [←hp,←e]
 exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,gap⟩
def Gb (e b g r p q:Int):Nat:=
 let n:=Jb e b g r
 let B:=Gm e b
 let W:=Jw e b p q
 Dr n B.y*(W.x-BG 9 B.x)+(W.y-BG 9 B.y)
def XC {e b g r p q a z:Int}
  (w:0≤e)(A:0≤b)(Q:0≤g)(C:12≤e+b+g)(hr:0≤ r)
  (m:(p,q)∈Ec)(legal:Dk e b g r p q a z)
  (D:-10≤a∧a≤10)(E:-10≤z∧z≤10):
  let n:=Jb e b g r
  let B:=Gm e b
  let i:=ix 21 (Dm a z)
  let k:=Gb e b g r p q
  k<(B8 n 9 B).length∧
   AH (Fj n B) (441*k+i)=1∧
   (∀ v,AH (Fv n B v) (441*k+i)=
    AH v (BL (p+8).toNat (q+8).toNat i)):=by
 let n:=Jb e b g r
 let B:=Gm e b
 let W:=Jw e b p q
 let i:=ix 21 (Dm a z)
 have R:(n:Int)=2*(e+b+g)+r+1:=by dsimp [n,Jb];omega
 have S:(B.x:Int)=e+b:=by dsimp [B,Gm];omega
 have F:(B.y:Int)=e:=by dsimp [B,Gm];omega
 have s:B.x+10≤n:=by omega
 have t:B.y+10≤n:=by omega
 have T:0≤e+b+p:=legal.1.1
 have U:0≤e+q:=legal.2.1.1
 have V:(W.x:Int)=e+b+p:=by dsimp [W,Jw];omega
 have X:(W.y:Int)=e+q:=by dsimp [W,Jw];omega
 have G:W.x<n:=by have h:=legal.1.2;change e+b+p<2*(e+b+g)+r+1 at h;omega
 have H:W.y<n:=by have h:=legal.2.1.2;change e+q<2*(e+b+g)+r+1 at h;omega
 obtain ⟨hp,Y,far⟩:=OQ m
 have J:BT 9 B W=true:=by rw [IL];omega
 have f:sep W B=true:=by
  simp only [sep,j1,decide_eq_true_eq]
  omega
 let x:=W.x-BG 9 B.x
 let y:=W.y-BG 9 B.y
 have K:BG 9 B.x≤W.x:=by unfold BG;omega
 have L:BG 9 B.y≤W.y:=by unfold BG;omega
 have j:x<Dr n B.x:=by dsimp [x,Dr,BG,FL];omega
 have l:y<Dr n B.y:=by dsimp [y,Dr,BG,FL];omega
 let k:=Gb e b g r p q
 have c:k<(B8 n 9 B).length:=by
  rw [B8,DS]
  exact BK j l
 have u:(B8 n 9 B)[k]=W:=by
  have h:=JX (BG 9 B.x) (BG 9 B.y) j l
  change (B8 n 9 B)[k]=_ at h
  rw [h]
  have M:BG 9 B.x+x=W.x:=by dsimp [x];omega
  have N:BG 9 B.y+y=W.y:=by dsimp [y];omega
  rw [M,N]
 have hi:i<441:=BK (show (a+10).toNat<21 by omega) (show (z+10).toNat<21 by omega)
 have d:=Ml w A C hr D E legal
 refine ⟨c,SG s t c hi u f d,?_⟩
 intro v
 change AH (Fv n B v) (441*k+i)=AH v (BL (p+8).toNat (q+8).toNat i)
 rw [(Nj n B v).2 k c i hi,u]
 have O:W.x+8-B.x=(p+8).toNat:=by omega
 have P:W.y+8-B.y=(q+8).toNat:=by omega
 rw [O,P]
end OMA.B7
namespace Bn.Aw
open Bn.AY Bn.DE
def Oq {m raw:Nat}(h:Ao m raw)(i:Nat):
  AH raw i<128:=by
 by_cases hi:i< m
 ·exact h.2 i hi
 ·unfold AH
  rw [jl (jx h.1
   (kc (by decide) (by omega))),Nat.zero_mod]
  decide
def Uz {n:Nat}{b:Square}{raw:Nat}
 (h:∀ i,AH raw i<128):
 Ao (441*(B8 n 9 b).length) (Fv n b raw):=by
 have hp:=Nj n b raw
 refine ⟨by simpa [jT] using hp.1,?_⟩
 intro i hi
 obtain ⟨k,j,a,c,rfl⟩:=F6 hi
 rw [hp.2 k a j c]
 exact h _
end Bn.Aw
namespace OMA.B7
open Bn.Aw Bn.DE Bn.AY
def WK {e b g r p q d:Int}{t:vY}
  (c:t∈Mw e b g r p q d):
  ¬z0f g p q d∧d≤6∧t.spent≤vP e b g r q p+2:=by
 obtain ⟨i,_,h⟩:=List.mem_filterMap.mp c
 split at h
 ·next good=>
  have a:=(Nc e b g r p q d i).mp good
  have eq:=Option.some.inj h
  subst t
  match i with
  | 0=>exact ⟨a.1,a.2,by simp [Bm]⟩
  | 1=>exact ⟨a.1,a.2.1,by simp [Bm]⟩
  | 2=>exact ⟨a.1,a.2.1,by simp [Bm]⟩
  | 3=>exact ⟨a.1,a.2.1,Int.le_refl _⟩
  | 4=>exact ⟨a.1,a.2.1,Int.le_refl _⟩
  | i+5=>exact j2 a
 ·contradiction
def VZ (b:Bool):Nat:=
 let a:=Gt 17 2 2 13 13 ^^^ Gt 17 7 7 3 3
 if b then
 a ^^^ (Gt 17 2 2 3 7 ||| Gt 17 5 2 4 3 ||| Gt 17 5 5 1 1)
 else a
def Ez (g:Int):Nat:=VZ (decide (6≤g))*z01 21
private abbrev h2H (a:Bool)(i j:Nat):Prop:=
 let p:Int:=(i:Int)-8
 let q:Int:=(j:Int)-8
 let d:Int:=max |p| |q|
 2≤d∧d≤6∧¬ (a=true∧p≤0∧q≤0∧(4≤d∨p=-3∧q=-3))
private def Ri (a:Bool)(i j:Nat):Nat:=
 if h2H a i j then z01 21 else 0
private def h2J (a:Bool)(w:Square):Nat:=
 let c:=Qo 2 2 13 13 w ^^^ Qo 7 7 3 3 w
 if a then c ^^^ (Qo 2 2 3 7 w ||| Qo 5 2 4 3 w ||| Qo 5 5 1 1 w) else c
private def h2a (x y a b:Nat)(h:x+a≤17)(k:y+b≤17):
 zp3 (D6 17 17 0 0) (Gt 17 x y a b) (Qo x y a b):=by
 simpa only [Nat.zero_add] using WB (by decide:0<17) h k 0 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private def WJ (a:Bool):
 ((jqd 17).all fun i=>(jqd 17).all fun j=>
   h2J a ⟨i,j⟩==(if h2H a i j then 1 else 0))=true:=by
 cases a <;> decide+kernel
private def h2I (a:Bool):
 zp3 (D6 17 17 0 0) (VZ a*z01 21) (fun w=>Ri a w.x w.y):=by
 have c:=(h2a 2 2 13 13 (by decide) (by decide)).bxor (h2a 7 7 3 3 (by decide) (by decide))
 have p:zp3 (D6 17 17 0 0) (VZ a) (h2J a):=by
  cases a
  ·exact c
  ·exact c.bxor (((h2a 2 2 3 7 (by decide) (by decide)).bor
    (h2a 5 2 4 3 (by decide) (by decide))).bor (h2a 5 5 1 1 (by decide) (by decide)))
 have h:zp3 (D6 17 17 0 0) (VZ a) (fun w=>if h2H a w.x w.y then 1 else 0):=by
  apply p.congr
  intro w b
  obtain ⟨i,hi,hm⟩:=List.mem_flatMap.mp b
  obtain ⟨j,d,rfl⟩:=List.mem_map.mp hm
  simpa only [Nat.zero_add] using beq_iff_eq.mp
   (List.all_eq_true.mp (List.all_eq_true.mp (WJ a) i hi) j d)
 exact zp3.mask h (DH 21).1
def Uh (g:Int){i j l:Nat}(hi:i<17)(a:j<17)(b:l<441):
 AH (Ez g) (BL i j l)=AH (Ri (decide (6≤g)) i j) l:=by
 let d:=decide (6≤g)
 have h (w:Square) (_:w∈D6 17 17 0 0):Aa 441 (Ri d w.x w.y):=by
  unfold Ri
  split
  ·exact DH 21
  ·exact M6 441
 have eq:=(DQ h).2 (17*i+j) l (by rw [DS];exact BK hi a) b
 rw [JX 0 0 hi a] at eq
 rw [show Ez g=BU 3528 (fun w=>Ri d w.x w.y) (D6 17 17 0 0) from (h2I d).eq]
 simpa only [BL,Nat.zero_add] using eq
def WI {g p q:Int}{j:Nat}(hp:-6≤p∧p≤6)(l:-6≤q∧q≤6)
  (c:2≤ max |p| |q|)(d:max |p| |q|≤6)(a:¬z0f g p q (max |p| |q|))
  (b:j<441):
  AH (Ez g) (BL (p+8).toNat (q+8).toNat j)=1:=by
 let x:=(p+8).toNat
 let y:=(q+8).toNat
 have e:x<17:=by dsimp [x];omega
 have f:y<17:=by dsimp [y];omega
 have h:(x:Int)-8=p:=by dsimp [x];omega
 have i:(y:Int)-8=q:=by dsimp [y];omega
 have eq:=Uh g e f b
 have st:¬ (decide (6≤g)=true∧p≤0∧q≤0∧(4≤ max |p| |q|∨p=-3∧q=-3)):=by
  simpa only [z0f,decide_eq_true_eq] using a
 have k:2≤ max |p| |q|∧max |p| |q|≤6∧
  ¬ (decide (6≤g)=true∧p≤0∧q≤0∧(4≤ max |p| |q|∨p=-3∧q=-3)):=⟨c,d,st⟩
 simpa only [Ri,h2H,h,i,if_pos k,z01,show AN=8 by decide,
  show 21*21=441 by decide,(Bp 441).2 j b] using eq
private def Ru {m:Nat}{xs:List Nat}
 (h:∀ x∈xs,Ao m x):
 Ao (m*xs.length) (Fw (8*m) xs)∧
 ∀ k i,(hk:k<xs.length)→i< m→
  AH (Fw (8*m) xs) (m*k+i)=AH xs[k] i:=by
 obtain ⟨a,b⟩:=JN (fun x hx=>(h x hx).1)
 refine ⟨⟨a,?_⟩,b⟩
 intro j c
 obtain ⟨k,i,hk,hi,rfl⟩:=F6 c
 rw [b k i hk hi]
 exact (h _ (jb hk)).2 i hi
private def M4 (m:Nat)(top:Nat→Nat):Nat:=
 AQ (A9 8 m) fun unit=>
 Fw (8*m) ((jqd 17).map fun i=>unit*top i)
private def QC {m:Nat}{top:Nat→Nat}(h:∀ i,top i<128):
  Ao (m*17) (M4 m top)∧
  ∀ i j,i<17→j< m→AH (M4 m top) (m*i+j)=top i:=by
 have f (x:Nat) (mem:x∈(jqd 17).map (fun i=>A9 8 m*top i)):
   Ao m x:=by
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
  exact (BW (Bp m).1 (h i)).1
 obtain ⟨c,a⟩:=Ru f
 refine ⟨by simpa only [M4,Bd,List.length_map,List.length_range] using c,?_⟩
 intro i j hi b
 simp only [M4,Bd]
 rw [a i j (by simpa only [List.length_map,List.length_range] using hi) b,
  List.getElem_map,List.getElem_range,
  (BW (Bp m).1 (h i)).2 j b,
  (Bp m).2 j b,ka]
private def OY (a:Nat):Nat:=
 AQ a fun a=>Fw (8*7497) (List.replicate 17 a)
private def Y4 {row:Nat}(h:Ao 7497 row):
  Ao (7497*17) (OY row)∧
  ∀ i j,i<17→j<7497→AH (OY row) (7497*i+j)=AH row j:=by
 have hf:∀ x∈List.replicate 17 row,Ao 7497 x:=by
  intro x hm
  have eq:x=row:=List.eq_of_mem_replicate hm
  rwa [eq]
 have ⟨hp,he⟩:=Ru hf
 refine ⟨by simpa only [OY,Bd,List.length_replicate] using hp,?_⟩
 intro i j hi a
 simp only [OY,Bd]
 rw [he i j (by simpa only [List.length_replicate] using hi) a,List.getElem_replicate]
def Fz (N a z:Int):Nat:=min 118 (a-min z (N-z)).toNat
def Q0 (e b g r:Int):Nat:=
 let N:=2*(e+b+g)+r
 let a:=z03 e b g r 2+48
 let x:=M4 7497 fun i=>Fz N a (e+b+(i:Int)-8)
 let y:=OY (M4 441 fun i=>Fz N a (e+(i:Int)-8))
 FJ (Bj (441*289)) (DY (441*289)) x y
private theorem capPair (a u v:Int):
 max (min 118 (a-u).toNat) (min 118 (a-v).toNat)=min 118 (a-min v u).toNat:=by
 rcases le_total u v with h|h
 ·rw [min_eq_right h,max_eq_left (min_le_min_left _ (show (a-v).toNat≤(a-u).toNat by omega))]
 ·rw [min_eq_left h,max_eq_right (min_le_min_left _ (show (a-u).toNat≤(a-v).toNat by omega))]
private theorem capAxis (e g r p:Int):
 min (e+p) (2*(e+g)+r-(e+p))=e+Dl r g p:=by unfold Dl;omega
private theorem capMove (e b g r d:Int):
 z03 e b g r 2+48-d=z03 e b g r (d+2)+48:=by unfold z03;omega
private def Y9 (e b g r p q:Int):
 let N:=2*(e+b+g)+r
 let a:=z03 e b g r 2+48
 max (Fz N a (e+b+p)) (Fz N a (e+q))=
  min 118 ((z03 e b g r (vP e b g r q p+2)+48).toNat):=by
 dsimp only
 unfold Fz vP
 rw [capPair,capAxis (e+b) g r p,add_assoc e b g,capAxis e (b+g) r q,capMove]
def Nb (e b g r:Int):
 Ao (441*289) (Q0 e b g r)∧
 ∀ i j l,i<17→j<17→l<441→
  AH (Q0 e b g r) (BL i j l)=
  min 118 ((z03 e b g r (vP e b g r ((j:Int)-8) ((i:Int)-8)+2)+48).toNat):=by
 let N:=2*(e+b+g)+r
 let a:=z03 e b g r 2+48
 let x:=fun i:Nat=>Fz N a (e+b+(i:Int)-8)
 let y:=fun i:Nat=>Fz N a (e+(i:Int)-8)
 have d:=QC (m:=7497) (top:=x) (by intro i;unfold x Fz;omega)
 have f:=QC (m:=441) (top:=y) (by intro i;unfold y Fz;omega)
 have c:=Y4 f.1
 have H:=U9 (n:=441*289) d.1 c.1
 refine ⟨H.1,?_⟩
 intro i j l hi h k
 have t:BL i j l<441*289:=by unfold BL;omega
 have m:441*j+l<7497:=by omega
 have p:=d.2 i (441*j+l) hi m
 have q:=c.2 i (441*j+l) hi m
 have s:=f.2 j l h k
 change AH (FJ (Bj (441*289)) (DY (441*289)) _ _) (BL i j l)=_
 rw [H.2 _ t]
 rw [show BL i j l=7497*i+(441*j+l) by unfold BL;omega,p,q,s]
 simpa only [x,y,show e+b+(i:Int)-8=e+b+((i:Int)-8) by omega,
 show e+(j:Int)-8=e+((j:Int)-8) by omega] using
 Y9 e b g r ((i:Int)-8) ((j:Int)-8)
end OMA.B7
namespace OMA.B7
def Dz (b g r d:Int)(a:Bool):Int×Int×Int×Int:=
 if a then
 if d=6∨d≤g+r then (d,d+1,1-d,d+1)
 else if d≤b+g+r then (d,d+1,d,d+1) else (0,0,0,0)
 else
 if d=6∨d≤b+g+r then (1-d,d,d,d+1) else (0,0,0,0)
def Fy (box:Int×Int×Int×Int)(p q:Int):Prop:=
 box.1≤p∧p<box.2.1∧box.2.2.1≤q∧q<box.2.2.2
private def h2G {b g r p q d:Int}
 (e:5≤d)(f:d≤6)(h:p≠-d)(i:q≠-d)
 (j:-d≤p∧p≤d)(k:-d≤q∧q≤d)(c:p=d∨q=d)
 (zpb:d≠5∨(p=d∧d≤g+r)∨(q=d∧d≤b+g+r)):
 Fy (Dz b g r d (decide (p=d))) p q:=by
 by_cases a:p=d
 ·rw [decide_eq_true a]
  unfold Dz Fy
  simp only [if_true]
  split <;> try (dsimp only;omega)
  split <;> dsimp only <;> omega
 ·rw [decide_eq_false a]
  unfold Dz Fy
  simp only [j0,if_false]
  split <;> dsimp only <;> omega
private def Vf {b g r p q:Int}
  (e:5≤ max |p| |q|)(f:max |p| |q|≤6)
  (h:p≠-(max |p| |q|))(i:q≠-(max |p| |q|))
  (zpb:let d:=max |p| |q|;d≠5∨(p=d∧d≤g+r)∨(q=d∧d≤b+g+r)):
  let d:=max |p| |q|
  (d=5∨d=6)∧(p=d∨q=d)∧Fy (Dz b g r d (decide (p=d))) p q:=by
 let d:=max |p| |q|
 have j:5≤d:=e
 have k:d≤6:=f
 change p≠-d at h
 change q≠-d at i
 change d≠5∨(p=d∧d≤g+r)∨(q=d∧d≤b+g+r) at zpb
 have l:-d≤p∧p≤d:=abs_le.mp (le_max_left _ _)
 have m:-d≤q∧q≤d:=abs_le.mp (le_max_right _ _)
 have a:p=d∨q=d:=by
  have c: |p|=d∨ |q|=d:=by unfold d;omega
  rcases c with x | y
  ·left;by_cases s:0≤p
   ·rw [abs_of_nonneg s] at x;exact x
   ·rw [abs_of_neg (by omega:p<0)] at x;omega
  ·right;by_cases s:0≤q
   ·rw [abs_of_nonneg s] at y;exact y
   ·rw [abs_of_neg (by omega:q<0)] at y;omega
 change (d=5∨d=6)∧(p=d∨q=d)∧Fy (Dz b g r d (decide (p=d))) p q
 exact ⟨by omega,a,h2G j k h i l m a zpb⟩
private def Vi {e b g r t:Int}{st ch j:Nat}
  (i:0≤e)(k:12≤e+b+g)(hr:0≤ r∧r≤1)
  (l:st≤2)(m:ch≤2)(n:j≤1)(a:st=0∨j=0)
  (cap:t≤e+b+g-e+r-1)
  (c:st+ch<2∨Fh e (e+b+g) r st ch≤e+b+g+st+t):
  st+ch+j≤3:=by
 by_contra! no
 have d:st=2:=by omega
 have f:ch=2:=by omega
 subst st
 subst ch
 rcases c with h | pay
 ·omega
 ·unfold Fh at pay
  change 1+3*(e+b+g+r-1)+e-2-(if 0< r∧0<(2:Int) then 7 else 0)≤e+b+g+2+t at pay
  by_cases pos:0< r
  ·rw [if_pos ⟨pos,by decide⟩] at pay
   omega
  ·rw [if_neg (fun h=>pos h.1)] at pay
   omega
def Bw (e b g r d:Int)(a:Bool):Int:=
 e+b+g+(if a then g else b+g)+r+4-d
private def h2F {base a r d s:Int}{st ch j:Nat}
 (b:st+ch+j≤3)(lim:s≤a+r+1-d+ch+j):
 base+st+s≤base+a+r+4-d:=by omega
def Vq {e b g r p q:Int}{t:vY}
  (z:0≤e)(A:12≤e+b+g)(hr:0≤ r∧r≤1)
  (h:t∈JI e b g r p q (max |p| |q|)):
  let d:=max |p| |q|
  let f:=decide (p=d)
  (d=5∨d=6)∧Fy (Dz b g r d f) p q∧
   t.spent≤Bw e b g r d f:=by
 let d:=max |p| |q|
 unfold JI at h
 split at h
 case isFalse=>simp at h
 rename_i geo
 obtain ⟨st,k,hm⟩:=List.mem_flatMap.mp h
 obtain ⟨ch,l,hm⟩:=List.mem_flatMap.mp hm
 obtain ⟨j,m,hm⟩:=List.mem_filterMap.mp hm
 have B:=List.mem_range.mp k
 have C:=List.mem_range.mp l
 have D:=List.mem_range.mp m
 have bounds:j≤1∧(st=0∨j=0):=by split at D <;> omega
 change Ox e b g r p q d st ch j=some t at hm
 let s:=K9 r (b+g) g p q d ch j
 unfold Ox at hm
 dsimp only at hm
 split at hm
 ·rename_i yes
  simp only [Option.some.injEq] at hm
  subst t
  obtain ⟨n,u,E,F,forward⟩:=geo
  have v:=yes.2
  obtain ⟨G,c,w⟩:=Vf n u E F forward
  have lim:s≤b+g+r+4-d:=(min_le_right _ _).trans (min_le_left _ _)
  have cap:s≤e+b+g-e+r-1:=lim.trans (by omega)
  have a:=Vi z A hr (by omega:st≤2) (by omega:ch≤2)
   bounds.1 bounds.2 cap v
  refine ⟨G,w,?_⟩
  change e+b+g+st+s≤Bw e b g r d (decide (p=d))
  by_cases i:p=d
  ·have x:s≤g+r+1-d+ch+j:=by
    dsimp only [s,K9]
    rw [if_pos i]
    exact min_le_left _ _
   simpa only [Bw,decide_eq_true i,if_true] using h2F (base:=e+b+g) a x
  ·have y:=c.resolve_left i
   have x:s≤b+g+r+1-d+ch+j:=by
    dsimp only [s,K9]
    rw [if_pos y]
    exact (min_le_right _ _).trans (min_le_right _ _)
   simpa only [Bw,decide_eq_false i,j0,if_false] using
    h2F (base:=e+b+g) a x
 ·contradiction
end OMA.B7
namespace OMA.B7
open Bn.AY Bn.DE Bn.Aw
def Ep (v:Int×Int×Int×Int):Prop:=
 -8≤v.1∧v.1≤v.2.1∧v.2.1≤9∧-8≤v.2.2.1∧
 v.2.2.1≤v.2.2.2∧v.2.2.2≤9
def K5 (v:Int×Int×Int×Int):Nat:=
 Gt 17 (v.1+8).toNat (v.2.2.1+8).toNat
 (v.2.1-v.1).toNat (v.2.2.2-v.2.2.1).toNat*z01 21
private def UZ {v:Int×Int×Int×Int}(h:Ep v):
  let x:=(v.1+8).toNat
  let y:=(v.2.2.1+8).toNat
  let a:=(v.2.1-v.1).toNat
  let b:=(v.2.2.2-v.2.2.1).toNat
  zp3 (D6 17 17 0 0) (K5 v)
   (fun w=>if x≤ w.x∧w.x<x+a∧y≤ w.y∧w.y<y+b then z01 21 else 0):=by
 unfold Ep at h
 dsimp only
 have c:=WB (R:=17) (C:=17) (x:=(v.1+8).toNat) (y:=(v.2.2.1+8).toNat)
  (rows:=(v.2.1-v.1).toNat) (width:=(v.2.2.2-v.2.2.1).toNat)
  (by decide) (by omega) (by omega) 0 0
 simp only [Nat.zero_add] at c
 exact c.mask (DH 21).1
def Tm {v:Int×Int×Int×Int}(h:Ep v):
  Aa (441*289) (K5 v)∧
  ∀ (p q:Int) (i:Nat),-8≤p∧p≤8→ -8≤q∧q≤8→i<441→
   AH (K5 v) (441*(17*(p+8).toNat+(q+8).toNat)+i)=
    if v.1≤p∧p<v.2.1∧v.2.2.1≤q∧q<v.2.2.2 then 1 else 0:=by
 have b:=UZ h
 unfold Ep at h
 have a:=DQ (m:=441) (vN:=D6 17 17 0 0)
  (f:=fun w=>if (v.1+8).toNat≤w.x∧w.x<(v.1+8).toNat+(v.2.1-v.1).toNat∧
   (v.2.2.1+8).toNat≤w.y∧w.y<(v.2.2.1+8).toNat+(v.2.2.2-v.2.2.1).toNat then z01 21 else 0) (by
  intro w _
  split
  ·exact DH 21
  ·exact ⟨ke (by decide),fun _ _=>by simp [AH]⟩)
 refine ⟨by rw [b.eq];simpa only [DS] using a.1,?_⟩
 intro p q i hp d hi
 have x:(p+8).toNat<17:=by omega
 have y:(q+8).toNat<17:=by omega
 have c:17*(p+8).toNat+(q+8).toNat<(D6 17 17 0 0).length:=by
  rw [DS];exact BK x y
 rw [b.eq,a.2 _ _ c hi,JX 0 0 x y]
 simp only [Nat.zero_add]
 have eq:(v.1+8).toNat≤(p+8).toNat∧(p+8).toNat<(v.1+8).toNat+(v.2.1-v.1).toNat∧
   (v.2.2.1+8).toNat≤(q+8).toNat∧(q+8).toNat<(v.2.2.1+8).toNat+(v.2.2.2-v.2.2.1).toNat
    ↔v.1≤p∧p<v.2.1∧v.2.2.1≤q∧q<v.2.2.2:=by omega
 simp only [eq]
 split
 ·exact (Bp 441).2 _ hi
 ·simp [AH]
def WD {v:Int×Int×Int×Int}(h:Ep v)
 {p q:Int}(a:Fy v p q){i:Nat}(hi:i<441):
 AH (K5 v) (441*(17*(p+8).toNat+(q+8).toNat)+i)=1:=by
 have c:=h
 unfold Ep at c
 have b:=a
 unfold Fy at b
 rw [(Tm h).2 p q i (by omega) (by omega) hi,if_pos b]
def QI {b g r d:Int}{f:Bool}(h:d=5∨d=6):
 Ep (Dz b g r d f):=by
 rcases h with rfl|rfl <;> cases f <;> by_cases near:5≤b+g+r <;> by_cases far:5≤g+r <;>
 simp [Dz,Ep,near,far]
def Ee (b g r d:Int)(f:Bool):Nat:=
 K5 (Dz b g r d f)
def UJ {e b g r p q:Int}{t:vY}
 (c:0≤e)(j:12≤e+b+g)(hr:0≤ r∧r≤1)(h:t∈JI e b g r p q (max |p| |q|)){i:Nat}(hi:i<441):
 let d:=max |p| |q|
 let f:=decide (p=d)
 (d=5∨d=6)∧
  AH (Ee b g r d f) (441*(17*(p+8).toNat+(q+8).toNat)+i)=1∧
  t.spent≤Bw e b g r d f:=by
 obtain ⟨distance,box,a⟩:=Vq c j hr h
 exact ⟨distance,WD (QI distance) box hi,a⟩
end OMA.B7
namespace OMA.B7
open Bn.AY Bn.Aw Bn.DE Bn.DX
private def h2M (u raw:Nat)(f:(Nat→Nat→Nat)→Nat):Nat:=
 AQ (u*128) fun guard=>AQ (DZ guard raw (u*5)) fun lo=>
 f fun need lim=>need^^^(need&&&(lo&&&DZ guard lim raw))
private def niRaw (e b g r:Int)(a:Nat):Nat:=
 AQ (A9 8 (441*289)) fun u=>h2M u a fun pay=>
 pay (Ez g) (Q0 e b g r) |||
 ([(5,false),(5,true),(6,false),(6,true)]:List (Int×Bool)).foldr
 (fun v acc=>pay (Ee b g r v.1 v.2)
  (u*min 118 (z03 e b g r (Bw e b g r v.1 v.2)+48).toNat)|||acc) 0
def Ni (e b g r:Int)(a:Nat):Nat:=
 let n:=Jb e b g r
 let B:=Gm e b
 Fj n B &&& Fv n B (niRaw e b g r a)
end OMA.B7
namespace Bn.AY
open Bn.DX
private def YQ {k p x e K X E:Int}
 (h:key 10 7 10 (k+1) p (x+1) (e+1)=key 10 7 10 (K+1) p (X+1) (E+1)):
 key 9 7 10 k p x e=key 9 7 10 K p X E:=by
 have a (u v:Int):u+1-(v+1)=u-v:=by omega
 have b {u v:Int}(c:min (10+2) (u+1)=min (10+2) (v+1)):
  min (9+2) u=min (9+2) v:=by clear h;omega
 have d {u v:Int}(c:(u+1)%3=(v+1)%3):u%3=v%3:=by clear h;omega
 simp only [key,Prod.mk.injEq,a] at h ⊢
 obtain ⟨t,q,r,k,j,l,m⟩:=h
 exact ⟨t,b q,b r,k,j,l,d m⟩
private def XQ {k p x e i j:Int}(l:0≤e)(c:e≤x)
  (hi:-1≤ i)(m:-1≤j):
  let u:=fold k p x i
  let v:=fold k p e j
  let z:=max u v
  let y:=min u v
  edge 10 7 10 (k+1) p (x+1) (e+1) i j=
   some (decide (x+i > k),decide (e+j > k),decide (u<v),
    zp8 (z+1) (y+1)-zp8 (x+1) (e+1),key 10 7 10 (k+1) p (z+1) (y+1)):=by
 have f (a b:Int):fold (k+1) p (a+1) b=fold k p a b+1:=by
  unfold fold
  split <;> split <;> omega
 have g (a b:Int):a+1+b > k+1↔a+b > k:=by omega
 have t (a b:Int):a+1<b+1↔a<b:=by omega
 have d (a b:Int):min (a+1) (b+1)=min a b+1:=by omega
 have h (a b:Int):max (a+1) (b+1)=max a b+1:=by omega
 simp only [edge,if_pos (show 0≤x+1+i∧0≤e+1+j by omega),f,g,t,d,h]
private def jz {x e z y X E Z Y:Int}
  (h:zp8 (z+1) (y+1)- zp8 (x+1) (e+1)=zp8 (Z+1) (Y+1)- zp8 (X+1) (E+1))
  (c:(e+1)%3=(E+1)%3)(f:(y+1)%3=(Y+1)%3):
  zp8 z y-zp8 x e=zp8 Z Y-zp8 X E:=by
 have delta (a b:Int) (ha:(a+1)%3=(b+1)%3):
   8*(a+1)/3-8*a/3=8*(b+1)/3-8*b/3:=by
  let d:=8*((a+1)/3-(b+1)/3)
  rw [show 8*(a+1)=8*(b+1)+d*3 by omega,show 8*a=8*b+d*3 by omega,
   Int.add_mul_ediv_right _ _ (by decide),Int.add_mul_ediv_right _ _ (by decide)]
  omega
 have s:=delta e E c
 have t:=delta y Y f
 unfold zp8 at h ⊢
 omega
private def q7 {k p x e K X E i j:Int}
  (s:Same (k+1) (x+1) (e+1) (K+1) (X+1) (E+1))
  (m:0≤e)(d:e≤x)(r:x≤k)(n:0≤E)(f:E≤X)(v:X≤K)
  (hi:-1≤ i∧i≤1)(l:-1≤j∧j≤1)(hp:0≤p∧p≤1):
  edge 9 7 10 k p x e i j=edge 9 7 10 K p X E i j:=by
 have h:=qz (c:=10) (g:=7) (t:=10) (by decide) (by decide) (by decide)
  s (by omega) (by omega) (by omega) (by omega) hi l hp
 rw [XQ m d hi.1 l.1,XQ n f hi.1 l.1] at h
 have eq:(0≤x+i∧0≤e+j)↔(0≤X+i∧0≤E+j):=by
  have w:=s.zAG
  have y:=s.zAF
  omega
 obtain ⟨fx,h⟩:=Prod.mk.inj (Option.some.inj h)
 obtain ⟨fy,h⟩:=Prod.mk.inj h
 obtain ⟨sw,h⟩:=Prod.mk.inj h
 obtain ⟨b,a⟩:=Prod.mk.inj h
 have q:=congrArg (fun u:GI=>u.2.2.2.2.2.2) a
 simp only [edge,eq,fx,fy,sw,jz b s.residue q,YQ a]
def Tight (m:Nat)(B:Square):Prop:=
 25≤ m∧FI m B∧B.y≤14∧B.x≤B.y+12∧(m-1)/2≤ max 12 (B.x+8)
private theorem shapeX {e E x:Nat}(u:E≤ e)(v:e≤ x)(t:min 12 e=min 12 E):
 let X:=E+min 12 (x-e)
 E≤ X∧X≤ x∧X≤ E+12∧min 12 x=min 12 X∧min 12 (x-e)=X-E:=by
 dsimp only
 omega
private theorem shapeK {x X k:Nat}(d:12≤ k)(u:x≤ k)(v:min 12 x=min 12 X):
 let K:=max 12 (X+min 8 (k-x))
 X≤ K∧12≤ K∧K≤ max 12 (X+8)∧min 8 (k-x)=min 8 (K-X):=by
 dsimp only
 omega
private theorem shapeSame {k K x X e E:Nat}
 (a:e≤ x)(b:x≤ k)(c:E≤ X)(d:X≤ K)
 (u:min 12 x=min 12 X)(v:min 12 e=min 12 E)
 (f:min 8 (k-x)=min 8 (K-X))(g:min 12 (x-e)=X-E)(l:e%3=E%3):
 Same ((k:Int)+1) ((x:Int)+1) ((e:Int)+1) ((K:Int)+1) ((X:Int)+1) ((E:Int)+1):=by
 have bump {i j:Nat}(h:min 12 i=min 12 j):min 13 ((i:Int)+1)=min 13 ((j:Int)+1):=by
  clear u v f g l;omega
 refine ⟨bump u,bump v,?_,?_,?_,?_⟩
 ·clear u v g l;omega
 ·clear u v l;omega
 ·clear u v f l;omega
 ·clear u v f g;omega
private theorem shapeSize {K p:Nat}(v:12≤ K)(h:p≤1):
 let m:=2*K+p+1
 25≤ m∧(m-1)/2=K∧(m-1)%2=p:=by dsimp only;omega
def kA {n:Nat}{b:Square}(hn:25≤ n)(hf:FI n b):
  ∃ m B,Tight m B∧Shadow n m b B:=by
 let k:=(n-1)/2
 let p:=(n-1)%2
 let E:=min b.y (12+b.y%3)
 let X:=E+min 12 (b.x-b.y)
 let K:=max 12 (X+min 8 (k-b.x))
 let B:Square:=⟨X,E⟩
 let m:=2*K+p+1
 have g:=hf.1
 have l:b.x≤k:=hf.2
 have d:E≤b.y∧E≤14∧min 12 b.y=min 12 E∧b.y%3=E%3:=by unfold E;omega
 obtain ⟨leX,xle,cap,eq,diff⟩:=shapeX d.1 g d.2.2.1
 have a:E≤ X∧X≤ b.x∧X≤ E+12∧min 12 b.x=min 12 X:=⟨leX,xle,cap,eq⟩
 have h:X≤ K∧12≤ K∧K≤ max 12 (X+8)∧min 8 (k-b.x)=min 8 (K-X):=
  shapeK (show 12≤ k by unfold k;clear a d eq diff;omega) l eq
 have hp0:p≤1:=Nat.le_of_lt_succ (Nat.mod_lt _ (by decide:0<2))
 have hp:0≤(p:Int)∧(p:Int)≤1:=⟨Int.ofNat_nonneg _,by exact_mod_cast hp0⟩
 have sizes:25≤ m∧(m-1)/2=K∧(m-1)%2=p:=shapeSize h.2.1 hp0
 obtain ⟨hm,c,e⟩:=sizes
 have hF:FI m B:=⟨a.1,by change X≤(m-1)/2;rw [c];exact h.1⟩
 have f:=shapeSame g l a.1 h.1 eq d.2.2.1 h.2.2.2 diff d.2.2.2
 refine ⟨m,B,⟨hm,hF,d.2.1,a.2.2.1,by rw [c];exact h.2.2.1⟩,hn,hm,hf,hF,?_,?_,?_⟩
 ·rw [Fe (jp (by decide) hn) hf,Fe (jp (by decide) hm) hF]
  exact Nat.add_le_add (Nat.div_le_div_right (k0 8 d.1)) a.2.1
 ·simp only [Dp,c,e,B]
  exact YQ (uj (by decide) (by decide) (by decide) f)
 ·intro i hi j
  simp only [L9,c,e,B]
  exact q7 f (Int.ofNat_nonneg _) (by exact_mod_cast g) (by exact_mod_cast l)
   (Int.ofNat_nonneg _) (by exact_mod_cast a.1) (by exact_mod_cast h.1) hi j hp
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552
end Bn.AY
namespace Bn.AY
def R5 (m:Nat)(B:Square):
  ((m-1)/2,B) ∈ Fo↔Tight m B:=by
 constructor
 ·intro h
  obtain ⟨e,he,r⟩:=List.mem_flatMap.mp h
  obtain ⟨d,a,s⟩:=List.mem_flatMap.mp r
  obtain ⟨i,hi,eq⟩:=List.mem_map.mp s
  simp only [Prod.mk.injEq] at eq
  rw [←eq.2]
  simp only [List.mem_range] at he a hi
  simp only [Tight,FI]
  omega
 ·rintro ⟨hm,⟨he,hx⟩,hy,hg,hk⟩
  refine List.mem_flatMap.mpr ⟨B.y,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨B.x-B.y,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [Nat.add_sub_of_le he]
  refine List.mem_map.mpr ⟨(m-1)/2-max 12 B.x,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.add_sub_of_le (show max 12 B.x≤(m-1)/2 by omega)]
def zL (A:Plane)(p:Nat)(rows:List (Nat×Square)):Prop:=
 ∀ u ∈ rows,kC A (2*u.1+p+1) u.2
def zL.append {A:Plane}{p:Nat}{a b:List (Nat×Square)}
 (x:zL A p a)(y:zL A p b):zL A p (a++b):=
 fun u h=>(List.mem_append.mp h).elim (x u) (y u)
def y5 (A:Plane)(p:Nat)(rows:List (Nat×Square)):Prop:=
 ∀ u ∈ rows,y9 A (2*u.1+p+1) u.2
def y5.append {A:Plane}{p:Nat}{a b:List (Nat×Square)}
 (x:y5 A p a)(y:y5 A p b):y5 A p (a++b):=
 fun u h=>(List.mem_append.mp h).elim (x u) (y u)
def z0p {A:Plane}(c:y5 A 0 Fo)
 (d:y5 A 1 Fo):z04 A:=by
 intro n b hn hf
 obtain ⟨m,B,h,s⟩:=kA hn hf
 apply y9.extend _ s
 have a:=(R5 m B).mpr h
 have hm:=h.1
 rcases show m=2*((m-1)/2)+0+1∨m=2*((m-1)/2)+1+1 by omega with e|e
 ·exact e.symm ▸ c _ a
 ·exact e.symm ▸ d _ a
def MQ (n:Nat)(b:Square):=71*(32*b.y+b.x)+n
def RY (jobs:List KS):Nat:=
 jobs.foldr (fun j t=>
 if j.1<71∧j.2.x<32∧j.2.y<16 then (1<<< MQ j.1 j.2) ||| t else t) 0
def Mb (rows:List (Nat×Square)):Nat:=
 rows.foldr (fun u t=>(3<<< MQ (2*u.1+1) u.2) ||| t) 0
def z05 (A:Plane)(mask:Nat):Prop:=
 ∀ n b,n<71→b.x<32→b.y<16→mask.testBit (MQ n b)=true→y9 A n b
variable {A:Plane} {x y:Nat}
def z05.merge (a:z05 A x)(b:z05 A y):z05 A (x ||| y):=by
 intro n u hn c d h
 rw [kl,j1] at h
 exact h.elim (a _ _ hn c d) (b _ _ hn c d)
def jW {jobs:List KS}
  (h:∀ j ∈ jobs,y9 A j.1 j.2):z05 A (RY jobs):=by
 induction jobs with
 | nil=>intro n b _ _ _ bad;simp [RY] at bad
 | cons j js ih=>
  have tail:=ih (fun i hi=>h i (List.mem_cons_of_mem _ hi))
  change z05 A (if j.1<71∧j.2.x<32∧j.2.y<16 then
   (1<<< MQ j.1 j.2) ||| RY js else RY js)
  split
  ·apply z05.merge _ tail
   intro n b hn d e a
   rw [km,jqb,decide_eq_true_eq,
    kj] at a
   unfold MQ at a
   have c:b=j.2:=by
    change (⟨b.x,b.y⟩:Square)=j.2
    rw [show b.x=j.2.x by omega,show b.y=j.2.y by omega]
   rw [show n=j.1 by omega,c]
   exact h _ List.mem_cons_self
  ·exact tail
private def qu (p k:Nat)(b:Square)(hp:p≤1)
 (rows:List (Nat×Square))(h:(k,b) ∈ rows):
 (Mb rows).testBit (MQ (2*k+p+1) b)=true:=by
 induction rows with
 | nil=>cases h
 | cons u us ih=>
 change ((3<<< MQ (2*u.1+1) u.2) ||| Mb us).testBit _=_
 rw [kl,j1]
 rcases List.mem_cons.mp h with e | e
 ·subst u
  left
  simp only [km,jqb,decide_eq_true_eq,MQ]
  rw [show 71*(32*b.y+b.x)+(2*k+p+1)-(71*(32*b.y+b.x)+(2*k+1))=p by omega]
  refine ⟨by omega,?_⟩
  rcases show p=0∨p=1 by omega with rfl|rfl <;> decide
 ·exact ks (ih e)
def z05.rows (h:z05 A x)
 (cover:Mb Fo &&& x=Mb Fo)(p:Nat)(hp:p≤1):
 y5 A p Fo:=by
 rintro ⟨k,b⟩ row
 have t:=(R5 (2*k+p+1) b).mp (by rw [show (2*k+p+1-1)/2=k by omega];exact row)
 simp only [Tight,FI] at t
 have a:=qu p k b hp Fo row
 rw [←cover,kh,jqb] at a
 exact h (2*k+p+1) b (by omega) (by omega) (by omega) a.2
def z05.atlas (h:z05 A x)
 (cover:Mb Fo &&& x=Mb Fo):z04 A:=
 z0p (h.rows cover 0 (by decide)) (h.rows cover 1 (by decide))
end Bn.AY
namespace Bn.AY
open Bn.DX
def LG (K near a:Int):Int:=if near<11 then near else K-a
def Y3 (k p x e K X E:Int)(u:GI):GI:=
 key 9 7 10 k p (x+LG K u.2.1 u.2.2.2.1-X) (e+LG K u.2.2.1 u.2.2.2.2.1-E)
private def Zt {k p x e K P X E z y Z Y:Int}(b:K≤16)
  (c:z-x=Z-X)(dy:y-e=Y-E):
  key 9 7 10 k p z y=Y3 k p x e K X E (key 9 7 10 K P Z Y):=by
 have inv (a:Int):LG K (min (9+2) a) (min 7 (K-a))=a:=by
  unfold LG;split <;> omega
 change _=key 9 7 10 k p (x+LG K (min (9+2) Z) (min 7 (K-Z))-X)
  (e+LG K (min (9+2) Y) (min 7 (K-Y))-E)
 rw [inv,inv,show x+Z-X=z by omega,show e+Y-E=y by omega]
private def YL {k p x K P X i:Int}(a:x≤k)(b:X≤K)
 (hp:0≤p∧p≤1)(hm:x=k↔X=K)(c:x=k→p=P)(hi:-1≤ i∧i≤1):
 (x+i > k↔X+i > K)∧fold k p x i-x=fold K P X i-X∧
 (-1≤fold k p x i-x∧fold k p x i-x≤1)∧fold k p x i≤k:=by
 unfold fold
 split <;> split <;> omega
private def lQ {x e X E a b A B:Int}
 (m:min 2 (x-e)=min 2 (X-E))(l:e≤x)(r:E≤X)
 (u:a-x=A-X)(v:b-e=B-E)
 (c:-1≤a-x∧a-x≤1)(d:-1≤b-e∧b-e≤1):
 (a<b↔A<B)∧max a b-x=max A B-X∧min a b-e=min A B-E∧-1≤ min a b-e:=by
 omega
private def lP {k x e X E z y Z Y:Int}
  (c:z-x=Z-X)(dy:y-e=Y-E)(d:-1≤y-e)(f:y≤k)
  (hr:e%3=E%3∨(e=14∧E=12∧e=k)):
  zp8 z y-zp8 x e=zp8 Z Y-zp8 X E:=by
 unfold zp8
 rcases hr with h | h
 ·have q:∀ a b:Int,a-b=e-E→8*a/3=8*b/3+8*(e/3-E/3):=by
   intro a b h'
   rw [show 8*a=8*b+8*(e/3-E/3)*3 by omega,Int.add_mul_ediv_right _ _ (by decide)]
  rw [q y Y (by omega),q e E rfl]
  omega
 ·rcases show y=13∨y=14 by omega with h'|h' <;> omega
structure yA (k p x e K P X E:Int):Prop where
 order:e≤x∧x≤k∧E≤X∧X≤K
 small:K≤16
 parity:0≤p∧p≤1
 zAG:min 11 x=min 11 X
 zAF:min 11 e=min 11 E
 axis:min 2 (x-e)=min 2 (X-E)
 center:x=k↔X=K
 play:x=k→p=P
 residue:e%3=E%3∨(e=14∧E=12∧e=k)
def yA.uh {k p x e K P X E i j:Int}
  (s:yA k p x e K P X E)
  (hi:-1≤ i∧i≤1)(hj:-1≤j∧j≤1):
  edge 9 7 10 k p x e i j=(edge 9 7 10 K P X E i j).map
   (fun (fx,fy,sw,v,q)=>(fx,fy,sw,v,Y3 k p x e K X E q)):=by
 obtain ⟨⟨f,g,h,l⟩,m,hp,C,ne,n,b,a,c⟩:=s
 have r:(0≤x+i∧0≤e+j)↔0≤X+i∧0≤E+j:=by omega
 obtain ⟨fx,t,u,_⟩:=YL g l hp b a hi
 obtain ⟨fy,w,y,z⟩:=YL (Int.le_trans f g) (Int.le_trans h l)
  hp (by omega) (P:=P) (fun eq=>a (by omega)) hj
 obtain ⟨sw,dx,de,d⟩:=lQ n f h t w u y
 have A:=lP dx de d (Int.le_trans (min_le_right _ _) z) c
 have B:=Zt (k:=k) (p:=p) (P:=P) m dx de
 simp only [edge,r,fx,fy,sw,A,B]
 split <;> rfl
def ZA (n m:Nat)(b B:Square):GI→GI:=
 Y3 ((n-1)/2:Nat) ((n-1)%2:Nat) b.x b.y ((m-1)/2:Nat) B.x B.y
def Zo (A:Plane)(n:Nat)(b:Square):Plane:=
 A ∘ ZA n (z00 n b).1 b (z00 n b).2
private def uL {k x y:Nat}(a:12≤k)(b:y≤14):
  let e:=if y<11 then y else 11+(y-11)%3
  let E:=if (x==k) && x==y && e==11 then 12 else e
  (E=y∧y≤13)∨(y=14∧((E=11∧(x≠k∨x≠y))∨(E=12∧y=k))):=by
 have eq:(if y<11 then y else 11+(y-11)%3)=if y=14 then 11 else y:=by
  split <;> split <;> omega
 rw [eq]
 simp only [jqb,beq_iff_eq]
 split <;> split <;> omega
private def q9 {k x y E:Nat}(a:12≤k)(b:y≤14)(d:y≤x)
 (c:(E=y∧y≤13)∨(y=14∧((E=11∧(x≠k∨x≠y))∨(E=12∧y=k)))):
 let X:=if x<11 then x else max (if x==k then 12 else 11) (E+min 2 (x-y))
 E≤X∧X≤x∧X≤15∧min 11 x=min 11 X∧min 2 (x-y)=min 2 (X-E)∧
  (x=k→12≤X):=by
 simp only [beq_iff_eq]
 split
 ·omega
 split <;> omega
private def jF {n:Nat}{b:Square}(h:Tight n b):
  let m:=(z00 n b).1
  let B:=(z00 n b).2
  25≤ m∧m≤33∧B3 m B≤B3 n b∧
  yA ((n-1)/2:Nat) ((n-1)%2:Nat) b.x b.y ((m-1)/2:Nat) ((m-1)%2:Nat) B.x B.y:=by
 let k:=(n-1)/2
 let p:=(n-1)%2
 let a:=b.x==k
 let e:=if b.y<11 then b.y else 11+(b.y-11)%3
 let E:=if a && b.x==b.y && e==11 then 12 else e
 let X:=if b.x<11 then b.x else max (if a then 12 else 11) (E+min 2 (b.x-b.y))
 let K:=if a then X else max 12 (X+1)
 let P:=if a then p else 0
 let m:=2*K+P+1
 let B:Square:=⟨X,E⟩
 change 25≤ m∧m≤33∧B3 m B≤B3 n b∧
  yA k p b.x b.y ((m-1)/2:Nat) ((m-1)%2:Nat) X E
 obtain ⟨hn,hf,d,_⟩:=h
 have f:12≤k:=by omega
 have c:=hf.1
 have u:b.x≤k:=hf.2
 have i:=uL (x:=b.x) f d
 have j:(E=b.y∧b.y≤13)∨(b.y=14∧((E=11∧(b.x≠k∨b.x≠b.y))∨(E=12∧b.y=k))):=i
 obtain ⟨g,l,ux,q,r,s⟩:=q9 f d c j
 have t:X≤b.x:=l
 have v:X≤K∧12≤K∧K≤16∧2*K+P≤32∧(b.x=k↔X=K)∧(b.x=k→p=P)∧P≤1:=by
  change X≤15 at ux
  change b.x=k→12≤X at s
  simp only [K,P,a,beq_iff_eq]
  split <;> omega
 have hm:25≤ m:=by omega
 have hF:FI m B:=⟨g,by change X≤ _;omega⟩
 refine ⟨hm,by omega,?_,?_⟩
 ·rw [Fe (jp (by decide) hn) hf,Fe (jp (by decide) hm) hF]
  exact Nat.add_le_add (Nat.div_le_div_right (k0 8 (show E≤b.y by omega))) t
 ·change min 11 b.x=min 11 X at q
  change min 2 (b.x-b.y)=min 2 (X-E) at r
  change E≤X at g
  constructor <;> omega
def aE (A:Plane){n:Nat}{b:Square}(h:Tight n b):
 xG A (Zo A n b) n (z00 n b).1 b (z00 n b).2:=by
 obtain ⟨hm,_,zp8,a⟩:=jF h
 have c:=a.order
 apply xG.tZ A _ h.1 hm h.2.1 _ zp8
 ·have:=a.zAG;omega
 ·have:=a.zAF;omega
 ·exact Zt a.small (by omega) (by omega)
 ·exact fun _ i j=>a.uh i j
 ·unfold FI;omega
def nQ {A:Plane}{n:Nat}{b:Square}(h:Tight n b)
 (a:U5 (Zo A n b) (z00 n b).1 (z00 n b).2):
 y9 A n b:=
 ⟨_,_,_,aE A h,a⟩
end Bn.AY
namespace Bn.AY
def Qw (P:Ds)(n:Nat)(b:Square):Ds:=
 P ∘ ZA n (z00 n b).1 b (z00 n b).2
def routed (m:Nat)(B:Square)(j:KS):Bool:=
 let n:=j.1
 let b:=j.2
 decide (25≤n∧(b.y≤b.x∧b.x≤(n-1)/2)∧b.y≤14∧
 b.x≤b.y+12∧(n-1)/2≤ max 12 (b.x+8)∧z00 n b=(m,B))
def lM {P:Ds}{m:Nat}{B:Square}{jobs:List KS}
 (h:jobs.all (routed m B)=true)
 (pay:∀ j ∈ jobs,U5 (Dd (Qw P j.1 j.2)) m B):
 z05 (Dd P) (RY jobs):=by
 apply jW
 intro j a
 have b:=List.all_eq_true.mp h j a
 simp only [routed,decide_eq_true_eq] at b
 obtain ⟨hn,hf,c,d,e,eq⟩:=b
 apply nQ ⟨hn,hf,c,d,e⟩
 rw [eq]
 exact pay _ a
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw
def YD (x:Nat):Nat:=
 AQ (E3 x) fun y=>y ||| (DZ (Bj (441*289)) 0 y*DG)
def TK (datum:Nat→Nat)(b:List Nat):Nat:=
 match b with
 | [i]=>datum i
 | _=>b.foldl (fun a i=>
  FJ (Bj (441*289)) (DY (441*289)) a (YD (datum i))) 0
def Yh {datum:Nat→Nat}{b:List Nat}{i k:Nat}
  (hi:i ∈ b)(f:k<441*289):
  let q:=AH (E3 (TK datum b)) k
  let p:=AH (E3 (datum i)) k
  5≤q→q≤118→5≤p∧p≤q:=by
 dsimp only [TK]
 split
 ·rename_i j
  have h:i=j:=by simpa using hi
  subst i
  exact fun h _=>⟨h,jn _⟩
 simp only [YD,Bd]
 let zp8:=fun j=>let word:=E3 (datum j)
  word ||| (DZ (Bj (441*289)) 0 word*DG)
 have d:=VG (n:=441*289) zp8 b
  (fun j _=>(Nu (LH (datum j))).1.1) 0
  ⟨by exact Nat.two_pow_pos _,by simp [AH]⟩
 let raw:=b.foldl (fun a j=>FJ (Bj (441*289)) (DY (441*289)) a (zp8 j)) 0
 change 5≤AH (E3 raw) k→AH (E3 raw) k≤118→ _
 have e:5≤AH (E3 raw) k→E3 raw=raw:=by
  simp only [E3,Bd]
  split <;> simp [AH]
 intro l
 rw [e l]
 intro t
 have u:AH (zp8 i) k≤AH raw k:=
  ((d.2 k f (AH raw k)).mp (jn _)).2 i hi
 obtain ⟨m,g⟩:=Nu (LH (datum i))
 have r:E4 (AH (zp8 i) k):=m.2 k f
 unfold E4 at r
 have c:AH (E3 (datum i)) k≠0:=by
  intro s
  have h:AH (zp8 i) k=123:=(g _ f).trans (if_pos s)
  omega
 have eq:AH (zp8 i) k=AH (E3 (datum i)) k:=(g _ f).trans (if_neg c)
 omega
def qZ (tag:Ds)(datum:Nat→Nat)(jobs:List KS):Ds:=
 fun key=>TK datum ((jobs.map fun j=>Qw tag j.1 j.2 key).eraseDups)
def aO (n:Nat)(b:Square)(w:vh)(g:x7)
 (a source:Nat)(Q:Ds):Bool:=
 let c:=fun u=>E3 (Q (Dp n (rnK n u)))
 AQ (Fv n b (E3 source)) fun assigned=>
 AQ (Fn n 9 b g (Y6 n b c)) fun post=>
 AQ (En w post) fun out=>
 UC (441*(Dr n b.y*Dr n b.x)) assigned out a
private def swK (datum:Nat→Nat)(b:List Nat):Nat:=
 match b with
 | [i]=>datum i
 | _=>E3 (b.foldl (fun a i=>
  FJ (Bj (441*289)) (DY (441*289)) a (Y8 (datum i))) 0)
private def swK_eq {datum:Nat→Nat}(ok:∀ i,E3 (datum i)=datum i)(b:List Nat):
 swK datum b=E3 (TK datum b):=by
 cases b with
 | nil=>rfl
 | cons i is=>
  cases is with
  | nil=>exact (ok i).symm
  | cons j js=>simp only [swK,TK,YD,Y8,Bd,ok]
private def swO (n:Nat)(b:Square)(w:vh)(g:x7)
 (a i:Nat)(tag:Ds)(datum:Nat→Nat)(jobs:List KS):Bool:=
 let c:=fun u=>swK datum ((jobs.map fun j=>
  Qw tag j.1 j.2 (Dp n (rnK n u))).eraseDups)
 AQ (Fv n b (datum i)) fun assigned=>
 AQ (Fn n 9 b g (Y6 n b c)) fun post=>
 AQ (En w post) fun out=>
 UC (441*(Dr n b.y*Dr n b.x)) assigned out a
private def swO_eq {datum:Nat→Nat}(ok:∀ i,E3 (datum i)=datum i)
 (n:Nat)(b:Square)(w:vh)(g:x7)(a i:Nat)(tag:Ds)(jobs:List KS):
 swO n b w g a i tag datum jobs=aO n b w g a (datum i) (qZ tag datum jobs):=by
 simp only [swO,aO,qZ,swK_eq ok,ok]
private def syDir (rep:Nat)(first up:Bool):yT:=
 let g:=if first then G9 21 else KV 21
 let f:=g 0 1 ||| g 20 21
 let e:=if up then g 1 2 else g 19 20
 let d:=if up then g 2 20 else g 1 19
 let tail:=WS 21 first (if up then 19 else 1)*rep
 ⟨(f ||| e)*rep*bad,d*rep*bad,tail⟩
private def syLoad (m:yT)(k:yT→Nat):Nat:=
 AQ m.fixed fun a=>AQ m.moved fun b=>AQ m.tail fun c=>k ⟨a,b,c⟩
private def syMoves:List vT→(List (vT×Nat×Nat)→Nat)→Nat
 | [],k=>k []
 | r::rs,k=>
  AQ (r.legal) fun f=>AQ (r.legal*r.delta.natAbs) fun t=>
  syMoves rs fun q=>k ((r,f,t)::q)
private def syMovesEq (rs:List vT)(k:List (vT×Nat×Nat)→Nat):
 syMoves rs k=k (rs.map fun r=>(r,r.legal,r.legal*r.delta.natAbs)):=by
 induction rs generalizing k with
 | nil=>rfl
 | cons r rs ih=>simp only [syMoves,Bd,ih,List.map_cons]
structure sy4 where
 xu:yT
 xd:yT
 yu:yT
 yd:yT
 guard:Nat
 head:Nat
 low:Nat
 active:Nat
 deny:Nat
 mate:Nat
 moves:List (vT×Nat×Nat)
private def syPure (g:x7):sy4:=
 ⟨syDir g.rep true true,syDir g.rep true false,
  syDir g.rep false true,syDir g.rep false false,
  (z01 21*g.rep)<<< EH,g.all<<< EH,g.all*bad,
  (g.all*bad) ^^^ (g.reject*bad),g.reject*DG,g.mate*g.x5,
  g.xB.map fun r=>(r,r.legal,r.legal*r.delta.natAbs)⟩
private def syForce (g:x7)(k:sy4→Nat):Nat:=
 syLoad (syDir g.rep true true) fun xu=>
 syLoad (syDir g.rep true false) fun xd=>
 syLoad (syDir g.rep false true) fun yu=>
 syLoad (syDir g.rep false false) fun yd=>
 AQ ((z01 21*g.rep)<<< EH) fun guard=>
 AQ (g.all<<< EH) fun head=>AQ (g.all*bad) fun low=>
 AQ (low ^^^ (g.reject*bad)) fun active=>
 AQ (g.reject*DG) fun deny=>AQ (g.mate*g.x5) fun mate=>
 syMoves g.xB fun moves=>k ⟨xu,xd,yu,yd,guard,head,low,active,deny,mate,moves⟩
private def syForceEq (g:x7)(k:sy4→Nat):syForce g k=k (syPure g):=by
 simp only [syForce,syLoad,Bd,syMovesEq,syPure] <;> rfl
private def syGet (v:sy4)(first up:Bool):yT:=
 if first then (if up then v.xu else v.xd) else (if up then v.yu else v.yd)
private def syGetEq (g:x7)(first up:Bool):
 syGet (syPure g) first up=syDir g.rep first up:=by
 cases first <;> cases up <;> rfl
private def syIp (n a b:Nat)(first:Bool)(v:sy4)(child:Nat):Nat:=
 if a=b then child else
 let up:=decide (a<b)
 let y:=syGet v first up
 let bits:=AN*(if first then 21 else 1)
 AQ child fun x=>
 AQ ((x &&& y.fixed) ||| (shift (!up) bits x &&& y.moved)) fun p=>
 let h:=if up then decide (a+9+1<n-1) else decide (9+2≤a)
 if h then spRise v.guard p y.tail x else p
private def syIpEq (n a b:Nat)(first:Bool)(g:x7)(child:Nat):
 syIp n a b first (syPure g) child=Ip n 9 a b g.rep first child:=by
 simp only [syIp,Ip,syGetEq,syDir] <;> rfl
private def syFn (n:Nat)(b:Square)(g:x7)(d:vT→Nat)(v:sy4):Nat:=
 AQ (v.moves.foldl (fun best z=>
 let r:=z.1
 AQ (d r) fun rnK=>
 AQ (orFast g.R g.rep r.sw r.fx r.fy rnK) fun incoming=>
 let a:=incoming ||| (DZ v.head 0 incoming*DG)
 let y:=syIp n b.y r.u.y false v a
 let t:=syIp n b.x r.u.x true v y
 AQ best fun k=>spRise v.head k z.2.1 (if r.delta<0 then t-z.2.2 else t+z.2.2)) 0) fun best=>
 (best &&& v.active) ||| v.deny ||| v.mate
private def syFnEq (n:Nat)(b:Square)(g:x7)(d:vT→Nat):
 syFn n b g d (syPure g)=Fn n 9 b g d:=by
 simp only [syFn,syIpEq,Fn,IG,Bd,Bv] <;> simp only [syPure,List.foldl_map] <;> rfl
private def syO (v:sy4)(n:Nat)(b:Square)(w:vh)(g:x7)
 (a i:Nat)(tag:Ds)(datum:Nat→Nat)(jobs:List KS):Bool:=
 let c:=fun u=>swK datum ((jobs.map fun j=>
  Qw tag j.1 j.2 (Dp n (rnK n u))).eraseDups)
 AQ (Fv n b (datum i)) fun assigned=>
 AQ (syFn n b g (Y6 n b c) v) fun post=>
 AQ (En w post) fun out=>
 UC (441*(Dr n b.y*Dr n b.x)) assigned out a
private def syOE (n:Nat)(b:Square)(w:vh)(g:x7)(a i:Nat)(tag:Ds)
 (datum:Nat→Nat)(jobs:List KS):
 syO (syPure g) n b w g a i tag datum jobs=swO n b w g a i tag datum jobs:=by
 simp only [syO,swO,syFnEq]
def Pz (tag:Ds)(datum:Nat→Nat)(m:Nat)(B:Square)
 (jobs:List KS):Bool:=
 let source:=fun j:KS=>Qw tag j.1 j.2 (Dp m B)
 jobs.isEmpty || jobs.all (routed m B) && decide (B.x+10≤ m∧B.y+10≤ m) &&
 (Vz m B (fun w g=>
  AQ (KG m B) fun terms=>
  syForce g fun kit=>
  if (jobs.map source).eraseDups.all (fun i=>
  syO kit m B w g terms i tag datum
   (jobs.filter fun j=>source j==i)) then 1 else 0)==1)
def aP {n:Nat}{b:Square}{w:vh}{P Q:Ds}
  (r:O7 n 9 b (B8 n 9 b) w)
  (z:∀ key i,i<441*289→
   let q:=AH (E3 (Q key)) i
   let p:=AH (E3 (P key)) i
   5≤q→q≤118→5≤p∧p≤q)
  (f:aO n b w (DB n 9 b (B8 n 9 b))
   (KG n b) (P (Dp n b)) Q=true):U5 (Dd P) n b:=by
 let c:=fun u=>E3 (Q (Dp n (rnK n u)))
 have s:=jv (n:=n) (b:=b) (pages:=c)
  (TW Q n) (fun _ _=>J5 Q n _)
 have hf:JE n 9 b (B8 n 9 b) (PX0 (Dd P) n)
   (Y6 n b c):=by
  intro u t
  refine ⟨(s u t).1,?_⟩
  intro k A j g
  dsimp only
  intro lo hi
  obtain ⟨l,e⟩:=(s u t).2 k A j g lo hi
  let v:=AO n (zp0 n u) u
  let a:=AO n (zp0 n u) (B8 n 9 b)[k]
  have eq:=(J5 Q n v).2 a j g
  rw [eq] at l e
  rw [(J5 P n v).2 a j g]
  split
  ·next h=>
   have E:=(IL v a).mp h
   have d:BL (a.x+8-v.x) (a.y+8-v.y) j<441*289:=by
    unfold BL
    omega
   simp only [h,if_true] at l e
   obtain ⟨p,q⟩:=z _ _ d l (jp e hi)
   exact ⟨p,jp q e⟩
  ·next h=>simp [h] at l
 have B:(B8 n 9 b).length=Dr n b.y*Dr n b.x:=DS _ _ _ _
 simp only [aO,Bd] at f
 rw [←B] at f
 have C:=(r _ (NV n 9 b hf).1).1
 refine ⟨w,_,r,hf,?_⟩
 intro W R D _ m
 exact lA (TW P n) (J5 P n b) C f W R D m
def Ue {tag:Ds}{datum:Nat→Nat}
  {m:Nat}{B:Square}{jobs:List KS}
  (ok:∀ i,E3 (datum i)=datum i)
  (c:Pz tag datum m B jobs=true):
  z05 (Dd (datum ∘ tag)) (RY jobs):=by
 by_cases l:jobs=[]
 · subst jobs
   exact jW (jobs:=[]) (by simp)
 have hn:jobs.isEmpty=false:=by cases jobs <;> simp_all
 simp only [Pz,hn,Bool.false_or,jqb,decide_eq_true_eq,beq_iff_eq] at c
 obtain ⟨⟨a,e,b⟩,h⟩:=c
 apply lM a
 intro j d
 obtain ⟨w,f,k⟩:=W0 e b
 rw [k,Bd,syForceEq] at h
 split at h
 ·next good=>
  have g:=List.all_eq_true.mp good (Qw tag j.1 j.2 (Dp m B))
   (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨j,d,rfl⟩))
  rw [syOE,swO_eq ok] at g
  refine aP f ?_ g
  intro key i hi
  apply Yh (datum:=datum) (i:=Qw tag j.1 j.2 key) _ hi
  exact List.mem_eraseDups.mpr
   (List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨d,beq_self_eq_true _⟩,rfl⟩)
 ·contradiction
end Bn.AY
namespace Bn.AY
def Q9 (q:GI):Nat:=
 let (_,x,e,g,h,a,r):=q
 Eh (if g=7 then (0,x,e,g,h,a,r) else q)
def Z5 (a:Array Nat)(pages:Array (Array Nat))(tag:Nat):Nat:=
 let i:=((a.getD (tag/1024) 0)>>>(10*(tag%1024)))&&&1023
 if i=0 then 0 else n6 32 pages (i-1)
def Iw (s:Nat):KS:=(s%71,⟨(s/71)%32,s/(71*32)⟩)
def Xv (width:Nat):Array (Nat×List Nat):=
 let rows:=Fo.flatMap fun (k,b)=>
 ([2*k+1,2*k+2]:List Nat).map fun n=>
  let (m,B):=z00 n b
  (MQ m B,Q9 (Dp n b),MQ n b)
 let order:=rows.mergeSort fun a b=>a.1<b.1 || (a.1==b.1 && a.2.1≤b.2.1)
 let c:=order.splitBy fun a b=>a.1==b.1
 (c.flatMap fun us=>
 let d:=us.splitBy fun a b=>a.2.1==b.2.1
 let key:=(us.headD (0,0,0)).1
 (jqd ((d.length+width-1)/width)).map fun i=>
  (key,((d.drop (i*width)).take width).flatMap fun xs=>xs.map (·.2.2))).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def jd:Array (Nat×List Nat):=eval% Xv 4
def packet (i:Nat):=jd.getD i (25,[])
def YK (datum:Nat→Nat)(i:Nat):Bool:=
 let (m,B):=Iw (packet i).1
 Pz Q9 datum m B ((packet i).2.map Iw)
def Lm:Nat→Nat→Nat
 | 0,i=>RY ((packet i).2.map Iw)
 | d+1,i=>Lm d (2*i) ||| Lm d (2*i+1)
def O5 (datum:Nat→Nat)(d i:Nat):Prop:=
 z05 (Dd (datum ∘ Q9)) (Lm d i)
private def swNode (d i:Nat):Prop:=
 ∀ j,j<32*2^d→Bn.Aw.z09 (441*289) (n6 32 VN (i+j))=true
private def swJoin {d i:Nat}
 (a:swNode d i)(b:swNode d (i+32*2^d)):swNode (d+1) i:=by
 intro j h
 rw [Nat.pow_succ] at h
 by_cases e:j<32*2^d
 ·exact a j e
 ·have w:=b (j-32*2^d) (by omega)
  rwa [show i+32*2^d+(j-32*2^d)=i+j by omega] at w
private def swLeaf {i:Nat}
 (h:(jqd 32).all (fun j=>Bn.Aw.z09 (441*289) (n6 32 VN (i+j)))=true):
 swNode 0 i:=by
 intro j e
 exact List.all_eq_true.mp h j (List.mem_range.mpr e)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem swPass:swNode 5 0:=by
 iterate 5 all_goals apply swJoin
 all_goals (apply swLeaf; decide+kernel)
private def swOK (tag:Nat):E3 (Z5 VL VN tag)=Z5 VL VN tag:=by
 let i:=((VL.getD (tag/1024) 0)>>>(10*(tag%1024)))&&&1023
 have hi:i<1024:=jj _ (by decide:1023<2^10)
 change E3 (if i=0 then 0 else n6 32 VN (i-1))=(if i=0 then 0 else n6 32 VN (i-1))
 by_cases e:i=0
 ·simp only [if_pos e,E3,Bn.DE.Bd,ite_self]
 ·have h:=swPass (i-1) (show i-1<1024 by omega)
  rw [Nat.zero_add] at h
  simp only [if_neg e,E3,Bn.DE.Bd,h,if_true]
def v7 {i:Nat}(h:YK (Z5 VL VN) i=true):
  O5 (Z5 VL VN) 0 i:=by
 unfold YK at h
 unfold O5
 rw [Lm]
 exact Ue (m:=(Iw (packet i).1).1)
  (B:=(Iw (packet i).1).2) (jobs:=((packet i).2.map Iw)) swOK h
def Nt {datum:Nat→Nat}{d i:Nat}(a:O5 datum d (2*i))
 (b:O5 datum d (2*i+1)):O5 datum (d+1) i:=
 z05.merge a b
private def T0 (i:Nat):List KS:=
 let a:=Fo.drop (512*i)
 if i=2 then a else a.take 512
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def T1:Array Nat:=eval% (Array.range 19).map fun i=>
 if i<16 then Lm 5 i else Mb (T0 (i-16))
private def T2 (i:Nat):Nat:=T1.getD i 0
private def T3:Nat→Nat→Nat
 | 0,i=>T2 i
 | d+1,i=>T3 d (2*i)|||T3 d (2*i+1)
private def T4 {d i:Nat}
 (a:Lm (d+5) (2*i)=T3 d (2*i))(b:Lm (d+5) (2*i+1)=T3 d (2*i+1)):
 Lm (d+6) i=T3 (d+1) i:=congrArg₂ Nat.lor a b
private def T5 (a b:List KS):Mb (a++b)=Mb a|||Mb b:=by
 induction a with
 |nil=>simp [Mb]
 |cons x xs ih=>
  simp only [Mb,List.cons_append,List.foldr_cons] at *
  rw [ih,Nat.or_assoc]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
def SJ:Mb Fo &&& Lm 9 0=Mb Fo:=by
 have l:Lm 9 0=T3 4 0:=by
  apply T4 <;> apply T4 <;> apply T4 <;> apply T4 <;> decide+kernel
 have g:Fo=T0 0++T0 1++T0 2:=by
  change Fo=Fo.take 512++(Fo.drop 512).take 512++Fo.drop 1024
  have e:(Fo.drop 512).drop 512=Fo.drop 1024:=List.drop_drop
  rw [List.append_assoc,←e,List.take_append_drop,List.take_append_drop]
 have a:Mb (T0 0)=T2 16:=by decide+kernel
 have b:Mb (T0 1)=T2 17:=by decide+kernel
 have c:Mb (T0 2)=T2 18:=by decide+kernel
 rw [l,g,T5,T5,a,b,c] <;> decide+kernel
def qK {datum:Nat→Nat}(h:O5 datum 9 0):
 z04 (Dd (datum ∘ Q9)):=z05.atlas h SJ
def Uw:Ds:=Z5 VL VN ∘ Q9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
mutual
 theorem h2b:O5 (Z5 VL VN) 7 0:=by
  iterate 7 all_goals apply Nt
  all_goals (apply v7; decide+kernel)
 theorem h2c:O5 (Z5 VL VN) 7 1:=by
  iterate 7 all_goals apply Nt
  all_goals (apply v7; decide+kernel)
 theorem h2d:O5 (Z5 VL VN) 7 2:=by
  iterate 7 all_goals apply Nt
  all_goals (apply v7; decide+kernel)
 theorem h2e:O5 (Z5 VL VN) 7 3:=by
  iterate 7 all_goals apply Nt
  all_goals (apply v7; decide+kernel)
end
def bR:z04 (Dd Uw):=qK (Nt (Nt h2b h2c) (Nt h2d h2e))
end Bn.AY
namespace OMA.B7
open Bn.DX Bn.AY Bn.Aw
def JM (e b g:Int):Int×Int×Int:=
 let E:=if e<11 then e else 12+e%3
 let fixed:=b<3∨e+b<11
 let a:=if fixed then b else max 3 (11-E)
 let c:=min 7 g
 let L:=max (min 7 (b+g)) (12-E)
 let B:=if fixed then a else max a (L-c)
 let J:=if g<7 then g else max 7 (L-B)
 (E,B,J)
structure vX (e b g E B J:Int):Prop where
 scan:x6 E B J
 near:min 11 E=min 11 e
 far:min 11 (E+B)=min 11 (e+b)
 gap:min 7 J=min 7 g
 depth:min 7 (B+J)=min 7 (b+g)
 angle:min 3 B=min 3 b
 residue:E%3=e%3
 zAB:J≤g
 z7:B+J≤b+g
private theorem opSmall {e E b:Int}(k:0≤ e)(l:0≤ b)(m:0≤ E)
 (h:min 11 E=min 11 e):
 let a:=if b<3∨e+b<11 then b else max 3 (11-E)
 0≤ a∧a≤ b∧a≤11∧min 3 a=min 3 b∧min 11 (E+a)=min 11 (e+b)∧
  ((b<3∨e+b<11)→a=b):=by
 dsimp only
 split <;> omega
private theorem opMid {e b g E L a:Int}(m:0≤ g)(ub:L≤12)(la:L≤ b+g)
 (i:0≤ a∧a≤ b∧a≤11∧min 3 a=min 3 b∧min 11 (E+a)=min 11 (e+b)∧
  ((b<3∨e+b<11)→a=b)):
 let B:=if b<3∨e+b<11 then a else max a (L-min 7 g)
 0≤ B∧B≤12∧min 3 B=min 3 b∧min 11 (E+B)=min 11 (e+b)∧
  L≤ B+g∧B+min 7 g≤ b+g:=by
 obtain ⟨na,ab,ma,sm,cut,eq⟩:=i
 dsimp only
 split
 ·next f=>
  have t:=eq f
  exact ⟨na,le_trans ma (by decide),sm,cut,by rw [t];exact la,
   by rw [t];exact Int.add_le_add_left (min_le_right _ _) _⟩
 ·clear eq
  omega
private theorem opHigh {g b L B:Int}(m:0≤ g)(ub:L≤12)(la:L≤ b+g)
 (lo:L≤ B+g)(hi:B+min 7 g≤ b+g):
 let J:=if g<7 then g else max 7 (L-B)
 0≤ J∧J≤ g∧min 7 J=min 7 g∧J≤ max 7 (20-B)∧L≤ B+J∧B+J≤ b+g:=by
 dsimp only
 split <;> omega
def OP {e b g:Int}(k:0≤ e)(l:0≤ b)(m:0≤ g)
  (n:12≤e+b+g):
  let (E,B,J):=JM e b g
  vX e b g E B J:=by
 unfold JM
 dsimp only
 let E:=if e<11 then e else 12+e%3
 let fixed:=b<3∨e+b<11
 let a:=if fixed then b else max 3 (11-E)
 let f:=min 7 g
 let L:=max (min 7 (b+g)) (12-E)
 let B:=if fixed then a else max a (L-f)
 let J:=if g<7 then g else max 7 (L-B)
 change vX e b g E B J
 have c:0≤E∧E≤14∧min 11 E=min 11 e∧E%3=e%3∧12≤E+b+g:=by
  dsimp only [E]
  split <;> omega
 have lo:0≤L∧L≤12∧L≤b+g∧min 7 (b+g)≤L∧12-E≤L:=by
  dsimp only [L]
  omega
 have i:=opSmall k l c.1 c.2.2.1
 obtain ⟨nB,tB,sm,far,lg,up⟩:=opMid m lo.2.1 lo.2.2.1 i
 obtain ⟨nJ,bJ,gap,bd,sum,down⟩:=opHigh m lo.2.1 lo.2.2.1 lg up
 have size:12≤ E+B+J:=by
  have u:12-E≤ B+J:=le_trans lo.2.2.2.2 sum
  rw [add_assoc,add_comm E]
  exact sub_le_iff_le_add.mp u
 have deep:min 7 (B+J)=min 7 (b+g):=by
  have u:min 7 (b+g)≤ B+J:=le_trans lo.2.2.2.1 sum
  exact le_antisymm (min_le_min_left _ down) (le_min (min_le_left _ _) u)
 exact ⟨⟨c.1,nB,nJ,c.2.1,le_trans (le_trans tB (by decide: (12:Int)≤14))
   (le_max_left _ _),bd,size⟩,c.2.2.1,far,gap,deep,sm,c.2.2.2.1,bJ,down⟩
def vX.Wh {e b g E B J r:Int}
  (h:vX e b g E B J):
  Eh (key 9 7 10 (e+b+g) r (e+b) e)=
   Eh (key 9 7 10 (E+B+J) r (E+B) E):=by
 unfold Eh key
 have a:min 3 (min 10 b).toNat=min 3 (min 10 B).toNat:=by
  have:=h.angle
  omega
 simp only [show e+b+g-(e+b)=g by omega,show e+b+g-e=b+g by omega,
  show E+B+J-(E+B)=J by omega,show E+B+J-E=B+J by omega,
  show e+b-e=b by omega,show E+B-E=B by omega,
  show (9:Int)+2=11 by decide,h.near,h.far,h.gap,h.depth,h.residue,a]
def vX.qd {e b g E B J:Int}(h:vX e b g E B J):
  Ez J=Ez g:=by
 have flag:decide (6≤J)=decide (6≤g):=by
  simp only [decide_eq_decide]
  have:=h.gap
  omega
 unfold Ez
 rw [flag]
def vX.n7 {e b g E B J r d:Int}{f:Bool}
 (h:vX e b g E B J)(hr:0≤ r)(hd:d=5∨d=6):
 Dz B J r d f=Dz b g r d f:=by
 have a:(d≤J+r)↔d≤g+r:=by have:=h.gap;omega
 have z:(d≤B+J+r)↔d≤b+g+r:=by have:=h.depth;omega
 simp only [Dz,a,z]
end OMA.B7
namespace OMA.B7
private def Ij (delta X r:Int):Int:=
 3*delta-8*delta/3+2*r-(2*(X+delta)+r+1)/6
private def KI (X g r p q:Int):Int:=
 min (Dl r X q) (X-g+Dl r g p)
private def Uj {X Y g J r p q:Int}
  (c:Y≤X)(d:J≤g):
  KI X g r p q-KI Y J r p q≤2*(X-Y)+(g-J):=by
 have a:Dl r X q-Dl r Y q≤2*(X-Y):=by
  unfold Dl
  omega
 have b:(X-g+Dl r g p)-(Y-J+Dl r J p)≤X-Y+(g-J):=by
  unfold Dl
  omega
 unfold KI
 omega
private def Mr {δ X Y r:Int}(a:Y≤X):
 Ij δ Y r-Ij δ X r≤X-Y:=by
 unfold Ij
 omega
private def PZ (e b g r p q:Int)(hr:0≤ r)(a:r≤1):
  z03 e b g r (vP e b g r q p+2)=
   4*(b+g)+g+Ij (e%3) (b+g) r-KI (b+g) g r p q-2:=by
 have f:vP e b g r q p=e+KI (b+g) g r p q:=by
  unfold vP KI
  rw [show b+g-g=b by omega]
  omega
 rw [f]
 unfold z03 clock Ij
 omega
private def OC (e b g r d:Int)(f:Bool)(hr:0≤ r)(a:r≤1):
 z03 e b g r (Bw e b g r d f)=
  3*(b+g)+g+Ij (e%3) (b+g) r-(if f then g else b+g)-r-4+d:=by
 unfold z03 clock Ij Bw
 cases f <;> simp only [j0,if_false,if_true] <;> omega
def vX.lV {e b g E B J r p q:Int}(h:vX e b g E B J)
 (hr:0≤ r)(rr:r≤1):
 z03 E B J r (vP E B J r q p+2)+(b+g-(B+J))≤z03 e b g r (vP e b g r q p+2):=by
 rw [PZ _ _ _ _ _ _ hr rr,PZ _ _ _ _ _ _ hr rr,h.residue]
 have a:=Uj (r:=r) (p:=p) (q:=q) h.z7 h.zAB
 have z:=Mr (r:=r) (δ:=e%3) h.z7
 have x:=h.z7
 have j:=h.zAB
 omega
def vX.jL {e b g E B J r d:Int}(h:vX e b g E B J)
 (hr:0≤ r)(rr:r≤1)(f:Bool):
 z03 E B J r (Bw E B J r d f)+(b+g-(B+J))≤
  z03 e b g r (Bw e b g r d f):=by
 rw [OC _ _ _ _ _ _ hr rr,OC _ _ _ _ _ _ hr rr,h.residue]
 have z:=Mr (r:=r) (δ:=e%3) h.z7
 have a:=h.zAB
 have c:=h.z7
 cases f <;> simp only [j0,if_false,if_true] <;> omega
end OMA.B7
namespace OMA.B7
open Bn.D9 Bn.DX Bn.AY Bn.Aw
def vX.vI {e b g E B J r:Int}(h:vX e b g E B J)
  (tag:GI→Nat)
  (share:∀ s x y v X a z:Int,
   tag (s,x,y,v,X,a,z)=
    Eh (if v=7 then (0,x,y,v,X,a,z) else (s,x,y,v,X,a,z))):
  tag (key 9 7 10 (e+b+g) r (e+b) e)=
   tag (key 9 7 10 (E+B+J) r (E+B) E):=by
 simp only [key,show e+b+g-(e+b)=g by omega,show e+b+g-e=b+g by omega,
  show E+B+J-(E+B)=J by omega,show E+B+J-E=B+J by omega,
  show e+b-e=b by omega,show E+B-E=B by omega,share,h.gap]
 split
 ·next hh=>
  have eq:=h.Wh (r:=0)
  simpa only [key,show e+b+g-(e+b)=g by omega,show e+b+g-e=b+g by omega,
   show E+B+J-(E+B)=J by omega,show E+B+J-E=B+J by omega,
   show e+b-e=b by omega,show E+B-E=B by omega,h.gap] using eq
 ·next hh=>
  have eq:=h.Wh (r:=r)
  simpa only [key,show e+b+g-(e+b)=g by omega,show e+b+g-e=b+g by omega,
   show E+B+J-(E+B)=J by omega,show E+B+J-E=B+J by omega,
   show e+b-e=b by omega,show E+B-E=B by omega,h.gap] using eq
def vX.legal {e b g E B J r p q a z:Int}(h:vX e b g E B J)
  (_he:0≤e)(hb:0≤b)(hg:0≤g)(hk:12≤e+b+g)
  (hr:0≤ r)(hp:-6≤p∧p≤6)(hq:-6≤q∧q≤6):
  Dk e b g r p q a z↔Dk E B J r p q a z:=by
 obtain ⟨t,u,v,_,_,_,w⟩:=h.scan
 have x:=rim9 hk hr hb hg
 have y:=rim9 w hr u v
 have f:=GZ x.1 y.1 h.far.symm
 have i:=GZ x.2 y.2 h.near.symm
 obtain ⟨j,m⟩:=Ih (e:=p) f (by omega) (by omega)
 obtain ⟨k,s⟩:=Ih (e:=q) i (by omega) (by omega)
 obtain ⟨_,l⟩:=Ih (e:=0) f (by omega) (by omega)
 obtain ⟨_,d⟩:=Ih (e:=0) i (by omega) (by omega)
 simp only [Int.add_zero] at l d
 unfold Dk
 dsimp only [OMA.Bq.AS,OMA.Bq.Ac]
 rw [j,k,Fd f a,Fd i z,m,s,l,d]
end OMA.B7
namespace OMA.B7
open Bn.DE Bn.Aw Bn.AY Bn.DX
private def niPair {x y:Nat} (h:1 &&& (x ||| y)=0):
 1 &&& x=0∧1 &&& y=0:=by
 have e:(1:Nat) &&& (x ||| y)=(1 &&& x) ||| (1 &&& y):=by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [kh,kl]
  cases (1:Nat).testBit k <;> simp
 rw [e,Nat.or_eq_zero_iff] at h
 exact h
private def niBit (x:Nat)(h:1 &&& (1 ^^^ (1 &&& x))=0):
 1 ^^^ (1 &&& x)=0:=by
 have u:1 &&& x≤1:=ji
 rcases (show 1 &&& x=0∨1 &&& x=1 by omega) with e|e
 ·rw [e] at h
  exact j2 ((by decide:(1:Nat) &&& (1 ^^^ 0)≠0) h)
 ·rw [e] <;> decide
private def niMh {m d raw a i:Nat}(c:AH d i=1)
 (h:1 &&& AH (Mh m d raw a) i=0):AH (Mh m d raw a) i=0:=by
 rw [Mh,IE,EK,c] at h ⊢
 exact niBit _ h
private def l6 {c:Type}{xs:List c}{f:c→Nat}{i:Nat}
 (eq:1 &&& AH (xs.foldr (fun a x=>f a ||| x) 0) i=0){a:c}(h:a∈xs):
 1 &&& AH (f a) i=0:=by
 induction xs with
 | nil=>cases h
 | cons b bs ih=>
  simp only [List.foldr_cons,GC] at eq
  have E:=niPair eq
  rcases List.mem_cons.mp h with rfl|tail
  ·exact E.1
  ·exact ih E.2 tail
def vX.paid {P:Ds}{e b g E B J r p q a z:Int}{t:vY}
  (h:vX e b g E B J)
  (he:0≤e)(hb:0≤b)(hg:0≤g)(hk:12≤e+b+g)(hr:0≤ r)(rr:r≤1)
  (ha:-10≤a∧a≤10)(hz:-10≤z∧z≤10)
  (off:(p,q)∈Ec)(legal:Dk e b g r p q a z)
  (vq:t∈F8 e b g r p q)
  (shared:P (key 9 7 10 (e+b+g) r (e+b) e)=P (key 9 7 10 (E+B+J) r (E+B) E))
  (good:AH (Ni E B J r (E3 (P (key 9 7 10 (E+B+J) r (E+B) E))))
   (441*Gb E B J r p q+ix 21 (Dm a z))=0):
  let v:=E9 (Dd P) e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r t.spent:=by
 let n:=Jb E B J r
 let C:=Gm E B
 let j:=Gb E B J r p q
 let i:=ix 21 (Dm a z)
 let size:=441*289
 let k:=E3 (P (key 9 7 10 (E+B+J) r (E+B) E))
 let idx:=BL (p+8).toNat (q+8).toNat i
 obtain ⟨U,V,W,_,_,_,kp⟩:=h.scan
 obtain ⟨hp,T,X⟩:=OQ off
 have s:=(h.legal he hb hg hk hr hp T).mp legal
 obtain ⟨S,H,m⟩:=XC U V W kp hr off s ha hz
 have K:i<441:=BK (show (a+10).toNat<21 by omega) (show (z+10).toNat<21 by omega)
 have u:idx< size:=by dsimp only [idx,size,BL];omega
 have L:Ao size k:=(LH (P (key 9 7 10 (E+B+J) r (E+B) E))).1
 have A:E9 (Dd P) e b g r p q a z=AH k idx:=by
  have hn:max p.natAbs q.natAbs<9:=by omega
  unfold E9 Dd
  rw [if_pos hn,shared]
  change AH (slice k (BL (p+8).toNat (q+8).toNat 0) 441) i=AH k idx
  simpa only [idx,BL,Nat.add_zero] using Ku k (BL (p+8).toNat (q+8).toNat 0) K
 change AH (Fj n C &&& Fv n C (niRaw E B J r k)) (441*j+i)=0 at good
 rw [EK,H,m] at good
 change 1 &&& AH (niRaw E B J r k) idx=0 at good
 simp only [niRaw,h2M,Bd,GC] at good
 have both:=niPair good
 rw [F8,List.mem_append] at vq
 rcases vq with walk|chase
 ·have w:=WK walk
  have gap:2≤ max |p| |q|:=by
   by_contra! small
   have Z:=abs_lt.mp (lt_of_le_of_lt (le_max_left |p| |q|) small)
   have aq:=abs_lt.mp (lt_of_le_of_lt (le_max_right |p| |q|) small)
   omega
  have M:=WI hp T gap w.2.1 w.1 K
  have F:AH (Ez J) idx=1:=by rw [h.qd];exact M
  have pay:=QO L (Nb E B J r).1 u F
   (niMh F (by simpa only [Mh,Bj] using both.1))
  dsimp only [idx] at pay
  have G:=(Nb E B J r).2 (p+8).toNat (q+8).toNat i (by omega) (by omega) K
  rw [G,show (((p+8).toNat:Nat):Int)-8=p by omega,
   show (((q+8).toNat:Nat):Int)-8=q by omega] at pay
  change 5≤AH k idx∧AH k idx≤ min 118
   (z03 E B J r (vP E B J r q p+2)+48).toNat at pay
  have N:(AH k idx:Int)-48≤ z03 E B J r (vP E B J r q p+2):=by omega
  rw [A]
  have c:=h.lV (p:=p) (q:=q) hr rr
  have x:=h.z7
  have ht:=w.2.2
  unfold z03 at *
  exact ⟨pay.1,by omega,by omega⟩
 ·let d:=max |p| |q|
  let f:=decide (p=d)
  obtain ⟨l,O,Q⟩:=UJ he hk ⟨hr,rr⟩ chase K
  let alternatives:List (Int×Bool):=[(5,false),(5,true),(6,false),(6,true)]
  let D:=fun v:Int×Bool=>
   Mh size (Ee B J r v.1 v.2) k (A9 8 size*
     min 118 (z03 E B J r (Bw E B J r v.1 v.2)+48).toNat)
  have Y:(d,f)∈alternatives:=by
   change d=5∨d=6 at l
   rcases l with hd|hd <;> cases h:f <;> simp [alternatives,hd]
  have eq:=l6 (xs:=alternatives) (f:=D) (i:=idx)
   (by simpa only [D,Mh,Bj] using both.2) Y
  have F:AH (Ee B J r d f) idx=1:=by
   rw [Ee,h.n7 hr l]
   exact O
  let cap:=min 118 (z03 E B J r (Bw E B J r d f)+48).toNat
  obtain ⟨y,R⟩:=BW (Bp size).1
   (show cap<128 by unfold cap;omega)
  have pay:=QO L y u F (niMh F eq)
  rw [R _ u,(Bp size).2 _ u,ka] at pay
  rw [A]
  change 5≤AH k idx∧AH k idx≤ cap at pay
  change t.spent≤Bw e b g r d f at Q
  have N:(AH k idx:Int)-48≤ z03 E B J r (Bw E B J r d f):=by unfold cap at pay;omega
  have c:=h.jL (d:=d) hr rr f
  have x:=h.z7
  unfold cap at pay
  unfold z03 at *
  exact ⟨pay.1,by omega,by omega⟩
end OMA.B7
namespace OMA.B7
open Bn.AY Bn.DX Bn.DE Bn.Aw
abbrev ED:=Nat×Nat×Nat
abbrev IU:=ED×List ED
private def Xx (p:Int×Int×Int):ED:=
 (p.1.toNat,p.2.1.toNat,p.2.2.toNat)
private def Xq (p:ED):Int×Int×Int:=
 (p.1,p.2.1,p.2.2)
def Rb (p:ED):ED:=
 Xx (JM p.1 p.2.1 p.2.2)
private def GU (p:ED):Nat:=
 (p.1*22+p.2.1)*22+p.2.2
private def Yf:List IU:=
 let c:=E5.map (fun q=>(Rb q,q))
 let d:=c.mergeSort (fun a b=>decide (GU a.1≤GU b.1))
 (d.splitBy (fun a b=>a.1==b.1)).filterMap fun rows=>
 rows.head?.map (fun h=>(h.1,rows.map kv))
private def jc (s:IU):Nat:=
 GU s.1 ||| (s.2.length<<<13) |||
 (s.2.foldr (fun q tail=>GU q ||| (tail<<<13)) 0<<<25)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def TD:Array Nat:=eval% (Yf.toArray.map jc)
private def Wk (u:Nat):ED:=
 (u/484,(u/22)%22,u%22)
def Zd (i:Nat):IU:=
 let w:=TD.getD i 0
 (Wk (w &&& 8191),(jqd ((w >>> 13) &&& 4095)).map
 (fun j=>Wk ((w >>> (25+13*j)) &&& 8191)))
private def kf (a:Nat)(e b g r p q:Int):Bool:=
 let d:=max |p| |q|
 let f:=decide (p=d)
 let k:=Dz b g r d f
 AQ (GF (Jb e b g r) (Gm e b) (Jw e b p q)) fun w=>
 (if 6≤g∧p≤0∧q≤0∧(4≤d∨p=-3∧q=-3) then true
  else e6 441 w a (z03 e b g r (vP e b g r q p+2)+2)) &&
 (if (d=5∨d=6)∧k.1≤p∧p<k.2.1∧k.2.2.1≤q∧q<k.2.2.2
  then e6 441 w a (z03 e b g r (Bw e b g r d f)+2) else true)
private def kp {w i:Nat}{e b g E B J r p q:Int}{t:vY}
 (h:vX e b g E B J)(F:0≤e)(G:12≤e+b+g)(hr:0≤r)(s:r≤1)
 (y:B+J+2≤b+g)(A:Ao 441 w)(hi:i<441)
 (C:AH (GF (Jb E B J r) (Gm E B) (Jw E B p q)) i=1)
 (k:t∈F8 e b g r p q)(x:kf w E B J r p q=true):
 5≤AH w i∧AH w i≤118∧(AH w i:Int)-48≤z03 e b g r t.spent:=by
 simp only [kf,Bd,jqb] at x
 rw [F8,List.mem_append] at k
 let d:=max |p| |q|
 rcases k with a|a
 ·have D:=WK a
  have eq:=h.gap
  have m:¬(6≤J∧p≤0∧q≤0∧(4≤d∨p=-3∧q=-3)):=by
   intro z
   exact D.1 ⟨by omega,z.2⟩
  have pass:=x.1
  rw [if_neg m] at pass
  obtain ⟨l,u,v⟩:=ZK A pass hi C
  have c:=h.lV (p:=p) (q:=q) hr s
  have z:=D.2.2
  unfold z03 at *
  exact ⟨l,u,by omega⟩
 ·have n:=Vq F G ⟨hr,s⟩ a
  let f:=decide (p=d)
  have j:=n.2.1
  rw [←h.n7 hr n.1] at j
  unfold Fy at j
  have pass:=x.2
  rw [if_pos (And.intro n.1 j)] at pass
  obtain ⟨l,u,v⟩:=ZK A pass hi C
  have c:=h.jL (d:=d) hr s f
  have z:=n.2.2
  dsimp only [d,f] at c z
  unfold z03 at *
  exact ⟨l,u,by omega⟩
def Wb (P:Ds)(s:IU)(r:Nat):Bool:=
 let (E,B,J):=s.1
 (AQ (E3 (P (key 9 7 10 ((E:Int)+B+J) r ((E:Int)+B) E))) fun page=>
 AQ (Ni E B J r page) fun zAu=>
 if zAu==0 || Ec.all (fun (p,q)=>
  if slice zAu (441*Gb E B J r p q) 441==0 then true
  else (AQ (Nk page p q) fun row=>
  let xs:=if decide (2<s.2.length) && kf row E B J r p q then
   s.2.filter fun v=>decide (v.2.1+v.2.2<B+J+2) else s.2
  if xs.all (fun (e,b,g)=>LX row e b g r p q) then 1 else 0)==1)
 then 1 else 0)==1
def KQ (P:Ds)(s:IU):Bool:=
 s.2.isEmpty || ((s.2.all fun q=>Rb q==s.1) &&
 (jqd 2).all (Wb P s))
private def XE {e b g:Int}
 (f:0≤e)(h:0≤b)(i:0≤g)(j:12≤e+b+g):
 Xq (Xx (JM e b g))=JM e b g:=by
 have s:=OP f h i j
 generalize zAk:JM e b g=C at s ⊢
 obtain ⟨E,B,J⟩:=C
 obtain ⟨a,c,d,_,_,_,_⟩:=s.scan
 simp [Xq,Xx,ja a,ja c,ja d]
private def bD {e b g:Nat}(h:(e,b,g)∈E5):
 12≤e+b+g:=by
 unfold E5 at h
 obtain ⟨u,_,c⟩:=List.mem_flatMap.mp h
 obtain ⟨v,_,hr⟩:=List.mem_flatMap.mp c
 obtain ⟨w,hm,eq⟩:=List.mem_map.mp hr
 have a:=(List.mem_filter.mp hm).2
 simp only [decide_eq_true_eq] at a
 cases eq
 exact a.2.2
def Oi (P:Ds):Prop:=
 ∀ {e b g E B J:Int},vX e b g E B J→ ∀ r:Int,
 P (key 9 7 10 (e+b+g) r (e+b) e)=P (key 9 7 10 (E+B+J) r (E+B) E)
def Yj {tag:GI→Nat}{c:Nat→Nat}
 (f:∀ s x e g X a d:Int,
  tag (s,x,e,g,X,a,d)=
  Eh (if g=7 then (0,x,e,g,X,a,d) else (s,x,e,g,X,a,d))):
 Oi (c ∘ tag):=by
 intro e b g E B J h r
 exact congrArg c (h.vI tag f (r:=r))
def Vk {P:Ds}(s:Oi P)
  {G:IU}(K:KQ P G=true)
  {e b g r p q a z:Int}
  (w:0≤e)(y:0≤b)(C:0≤g)
  (d:(e.toNat,b.toNat,g.toNat) ∈ G.2)
  (u:(e.toNat,b.toNat,g.toNat) ∈ E5)
  (hr:0≤ r)(O:r≤1)(off:(p,q)∈Ec)
  (legal:Dk e b g r p q a z)
  {t:vY}(L:t∈F8 e b g r p q)
  (T:D5 e b g r p q a z t.xW):
  let v:=E9 (Dd P) e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r t.spent:=by
 let E:Int:=G.1.1
 let B:Int:=G.1.2.1
 let J:Int:=G.1.2.2
 let l:=E3 (P (key 9 7 10 (E+B+J) r (E+B) E))
 let bad:=Ni E B J r l
 let j:=441*Gb E B J r p q
 let i:=ix 21 (Dm a z)
 have Q:=Kq legal.2.2.1
 have R:=Kq legal.2.2.2.1
 have hi:i<441:=BK (show (a+10).toNat<21 by omega) (show (z+10).toNat<21 by omega)
 have D:12≤e+b+g:=by have:=bD u;omega
 have hp:G.2.isEmpty=false:=by
  cases h:G.2 <;> simp_all
 simp only [KQ,hp,Bool.false_or,jqb] at K
 have f:=beq_iff_eq.mp (List.all_eq_true.mp K.1 _ d)
 simp only [Rb,ja w,ja y,ja C] at f
 have U:JM e b g=(E,B,J):=
  (XE w y C D).symm.trans (congrArg Xq f)
 have c:=OP w y C D
 rw [U] at c
 have angle:=s c r
 have A:=List.all_eq_true.mp K.2 r.toNat (List.mem_range.mpr (by omega))
 simp only [Wb,ja hr,Bd,beq_iff_eq] at A
 have pay (zC:AH bad (j+i)=0):=
  c.paid w y C D hr O Q R off legal L angle zC
 split at A
 ·next zAW=>
  rw [j1,beq_iff_eq] at zAW
  rcases zAW with none | rest
  ·apply pay
   change bad=0 at none
   simp only [none,AH,Nat.zero_div,Nat.zero_mod]
  ·have n:=List.all_eq_true.mp rest (p,q) off
   dsimp only at n
   split at n
   ·next clear=>
    apply pay
    have eq:slice bad j 441=0:=clear
    have zC:=Ku bad j hi
    rw [eq] at zC
    simpa only [AH,Nat.zero_div,Nat.zero_mod] using zC.symm
   ·simp only [beq_iff_eq] at n
    have k:Nk l p q=
      Dd P (key 9 7 10 (e+b+g) r (e+b) e) (p,q):=by
     simp only [Nk,Dd,angle,l]
    have F {xs:List ED}
      (pass:xs.all (fun (e,b,g)=>LX (Nk l p q) e b g r p q)=true)
      (m:(e.toNat,b.toNat,g.toNat)∈xs):=
     SF (P:=P) w y D hr (by
      simpa only [Rm,←k,ja w,ja y,ja C]
       using List.all_eq_true.mp pass _ m) legal L T
    split at n
    ·next fast=>
     split at n
     ·next enough=>
      by_cases H:B+J+2≤b+g
      ·obtain ⟨V,W,_,_,_,_,M⟩:=c.scan
       obtain ⟨X,Y,_⟩:=OQ off
       have N:=Ml V W M hr Q R ((c.legal w y C D hr X Y).mp legal)
       have S:=Zm P (key 9 7 10 (e+b+g) r (e+b) e) (p,q)
       rw [←k] at S
       simpa only [k,E9,i,ix,Dm] using
        kp c w D hr O H S hi N L (by simp only [jqb] at fast; exact fast.2)
      ·apply F enough
       refine List.mem_filter.mpr ⟨d,?_⟩
       simp only [decide_eq_true_eq]
       have x:(b.toNat:ℤ)+g.toNat<(G.1.2.1:ℤ)+G.1.2.2+2:=by
        rw [ja y,ja C]
        exact lt_of_not_ge H
       exact_mod_cast x
     ·contradiction
    ·split at n
     ·exact F (by assumption) d
     ·contradiction
 ·contradiction
def KB:Nat→Nat→List IU
 | 0,i=>(jqd 4).map (fun j=>Zd (4*i+j))
 | d+1,i=>KB d (2*i)++KB d (2*i+1)
def IT (P:Ds)(d i:Nat):Prop:=
 (KB d i).all (KQ P)=true
def JL {P:Ds}{d i:Nat}(a:IT P d (2*i))
 (b:IT P d (2*i+1)):IT P (d+1) i:=by
 unfold IT at a b ⊢
 simp only [KB,List.all_append,a,b,Bool.and_self]
private def M7:List ED:=(KB 7 0).flatMap kv
private def O9 (rows:List ED):Nat:=
 rows.foldr (fun row hit=>(1<<< GU row) ||| hit) 0
private def Sd {rows:List ED}{i:Nat}:
 (O9 rows).testBit i=true↔∃ row∈rows,GU row=i:=by
 induction rows with
 | nil=>simp [O9]
 | cons row rows ih=>
 change ((1<<< GU row) ||| O9 rows).testBit i=true↔_
 rw [kl,j1,ih]
 simp only [jqa,ka,Nat.testBit_two_pow,decide_eq_true_eq]
 constructor
 ·rintro (here | ⟨q,qm,qc⟩)
  ·exact ⟨row,List.mem_cons_self,here⟩
  ·exact ⟨q,List.mem_cons_of_mem _ qm,qc⟩
 ·rintro ⟨q,qm,qc⟩
  rcases List.mem_cons.mp qm with rfl | tail
  ·exact kr qc
  ·exact ks ⟨q,tail,qc⟩
private def h2q (a b:List ED):O9 (a++b)=O9 a|||O9 b:=by
 induction a with
 | nil=>simp [O9]
 | cons q a ih=>
  change ((1<<<GU q)|||O9 (a++b))=(((1<<<GU q)|||O9 a)|||O9 b)
  rw [ih,Nat.or_assoc]
private def h2v (d i:Nat):Nat:=O9 ((KB d i).flatMap kv)
private def h2u (i:Nat):List ED:=
 (List.range' i 5).flatMap fun e=>(jqd 22).flatMap fun b=>
 ((jqd (22-b)).filter fun g=>
  decide (b≤ max 14 (20-g)∧g≤ max 7 (20-b)∧12≤e+b+g)).map
  fun g=>(e,b,g)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def h2r:Array Nat:=eval%
 ((jqd 8).map (h2v 4)++
  [O9 (h2u 0),O9 (h2u 5),O9 (h2u 10)]).toArray
private def h2y (i:Nat):Nat:=h2r.getD i 0
private def h2x:Nat→Nat→Nat
 | 0,i=>h2y i
 | d+1,i=>h2x d (2*i)|||h2x d (2*i+1)
private def h2t (d i:Nat)
 (a:h2v (d+4) (2*i)=h2x d (2*i))
 (b:h2v (d+4) (2*i+1)=h2x d (2*i+1)):
 h2v (d+5) i=h2x (d+1) i:=by
 change O9 ((KB (d+4) (2*i)++KB (d+4) (2*i+1)).flatMap kv)=_
 rw [List.flatMap_append,h2q]
 change h2v (d+4) (2*i)|||h2v (d+4) (2*i+1)=
  h2x d (2*i)|||h2x d (2*i+1)
 rw [a,b]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2f:h2v 4 0=h2y 0:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2g:h2v 4 1=h2y 1:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2i:h2v 4 2=h2y 2:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2j:h2v 4 3=h2y 3:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2k:h2v 4 4=h2y 4:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2l:h2v 4 5=h2y 5:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2m:h2v 4 6=h2y 6:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2n:h2v 4 7=h2y 7:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2o:O9 (h2u 0)=h2y 8:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2p:O9 (h2u 5)=h2y 9:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2h:O9 (h2u 10)=h2y 10:=by decide+kernel
private def h2w:E5=h2u 0++h2u 5++h2u 10:=by
 unfold E5 h2u
 rw [show jqd 15=List.range' 0 5++List.range' 5 5++List.range' 10 5 from by decide]
 simp only [List.flatMap_append]
private def h2s:h2x 3 0=(h2y 8|||h2y 9)|||h2y 10:=by
 decide+kernel
def Ze:O9 M7=O9 E5:=by
 have l:=h2t 2 0
  (h2t 1 0 (h2t 0 0 h2f h2g) (h2t 0 1 h2i h2j))
  (h2t 1 1 (h2t 0 2 h2k h2l) (h2t 0 3 h2m h2n))
 have r:O9 E5=(h2y 8|||h2y 9)|||h2y 10:=by
  rw [h2w,h2q,h2q,h2o,h2p,h2h]
 exact l.trans (h2s.trans r.symm)
private def Yk {d i:Nat}{q:ED}
 (b:q∈(KB d i).flatMap kv):q.2.1<22∧q.2.2<22:=by
 induction d generalizing i with
 | zero=>
  rw [KB] at b
  obtain ⟨a,e,c⟩:=List.mem_flatMap.mp b
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp e
  unfold Zd at c
  dsimp only at c
  obtain ⟨u,_,rfl⟩:=List.mem_map.mp c
  exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
 | succ d ih=>
  simp only [KB,List.flatMap_append,List.mem_append] at b
  exact b.elim (ih (i:=2*i)) (ih (i:=2*i+1))
private def ZC {a b:ED}
  (c:a.2.1<22∧a.2.2<22)(d:b.2.1<22∧b.2.2<22)
  (eq:GU a=GU b):a=b:=by
 obtain ⟨e,w,g⟩:=a
 obtain ⟨E,W,G⟩:=b
 dsimp only [GU] at eq c d
 have u:=congrArg (fun x:Nat=>x%22) eq
 have f:g=G:=by
  simpa only [Nat.mul_add_mod_self_right,jH c.2,jH d.2] using u
 have m:e*22+w=E*22+W:=by omega
 have v:=congrArg (fun x:Nat=>x%22) m
 have h:w=W:=by
  simpa only [Nat.mul_add_mod_self_right,jH c.1,jH d.1] using v
 have i:e=E:=by omega
 rw [i,h,f]
private def Xk {a:ED}(h:a∈E5):
 a.2.1<22∧a.2.2<22:=by
 unfold E5 at h
 obtain ⟨e,_,hm⟩:=List.mem_flatMap.mp h
 obtain ⟨b,c,hr⟩:=List.mem_flatMap.mp hm
 obtain ⟨g,d,rfl⟩:=List.mem_map.mp hr
 have u:=List.mem_range.mp c
 have v:=List.mem_range.mp (List.mem_filter.mp d).1
 change b<22∧g<22
 exact ⟨u,by omega⟩
def Xw {q:ED}(a:q∈E5):
 q∈M7:=by
 have c:=Sd.mpr ⟨q,a,rfl⟩
 rw [←Ze] at c
 obtain ⟨b,e,f⟩:=Sd.mp c
 have h:=Yk (d:=7) (i:=0) e
 rwa [ZC h (Xk a) f] at e
def XD {P:Ds}(c:Oi P)
 (j:IT P 7 0):y4 (Dd P)∧Ly (Dd P):=by
 have pay {e b g r p q a z:Int} (he:0≤e) (hb:0≤b) (hg:0≤g)
  (domain:(e.toNat,b.toNat,g.toNat)∈E5)
  (hr:0≤ r) (rr:r≤1) (off:(p,q)∈Ec)
  (legal:Dk e b g r p q a z) {t:vY}
  (vq:t∈F8 e b g r p q) (xT:D5 e b g r p q a z t.xW):=
 show let v:=E9 (Dd P) e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r t.spent from by
  have h:(e.toNat,b.toNat,g.toNat)∈ (KB 7 0).flatMap kv:=
  Xw domain
  obtain ⟨G,f,i⟩:=List.mem_flatMap.mp h
  have d:=List.all_eq_true.mp j G f
  exact Vk c d he hb hg i domain hr rr off legal vq xT
 constructor <;> intro e b g r p q a z he hb hg dom hr rr off legal t vq xT
 ·exact pay he hb hg dom hr rr off legal (List.mem_append.mpr (.inl vq)) xT
 ·exact pay he hb hg dom hr rr off legal (List.mem_append.mpr (.inr vq)) xT
end OMA.B7
namespace OMA.B7
open Bn.AY OMA.S_oeis_a225552
private def wkProof {P:Ds}{s:IU}
 (a:(s.2.isEmpty || s.2.all (fun q=>Rb q==s.1))=true)
 (b:(s.2.isEmpty || Wb P s 0)=true)
 (c:(s.2.isEmpty || Wb P s 1)=true):KQ P s=true:=by
 cases h:s.2.isEmpty
 ·simp only [h,Bool.false_or] at a b c
  unfold KQ
  rw [h]
  change (false || (s.2.all (fun q=>Rb q==s.1) &&
   (Wb P s 0 && (Wb P s 1 && true))))=true
  simp [a,b,c]
 ·simp [KQ,h]
private def wkFour {P:Ds}{i:Nat}
 (a:KQ P (Zd (4*i))=true)(b:KQ P (Zd (4*i+1))=true)
 (c:KQ P (Zd (4*i+2))=true)(d:KQ P (Zd (4*i+3))=true):IT P 0 i:=by
 have e:KB 0 i=[Zd (4*i),Zd (4*i+1),Zd (4*i+2),Zd (4*i+3)]:=rfl
 unfold IT
 rw [e]
 simp [a,b,c,d]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti0:IT Uw 4 0:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti1:IT Uw 4 1:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti2:IT Uw 4 2:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti3:IT Uw 4 3:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti4:IT Uw 4 4:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti5:IT Uw 4 5:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti6:IT Uw 4 6:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti7:IT Uw 4 7:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
def Vt:IT Uw 7 0:=JL (JL (JL ti0 ti1) (JL ti2 ti3)) (JL (JL ti4 ti5) (JL ti6 ti7))
end OMA.B7
namespace OMA.B7
def MO (k r u a:Int):Prop:=
 u≤k∧(a=u∨a=2*k+r-u)
def U3 {k r u m p:Int}(hr:0≤ r)
 (h:MO k r u (m+p)):
 m+Dl r (k-m) p=u:=by
 unfold MO at h
 unfold Dl
 omega
end OMA.B7
namespace OMA.B7
open OMA.BH
def vk (k r w b f p:Int):Prop:=
 (b≤k∧f=b∧p=w-b)∨
 (k<b∧f=2*k+r-b∧p=b-w)
def vk.gap {k r w b f p:Int}(h:vk k r w b f p):
 |p|=|b-w|:=by
 rcases h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
 ·exact abs_sub_comm _ _
 ·rfl
def vk.forward {k r w b f p:Int}(h:vk k r w b f p)
 (hw:w≤k):
 (f≤k-6∧p≤0↔b≤k-6∧w≤b)∧
  (f≤k-6→p≤0→p=w-b):=by
 apply Wt hw
 rcases h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,_,h₃⟩
 ·exact kr ⟨h₁,h₂,h₃⟩
 ·exact ks ⟨h₁,h₃⟩
def RO {k r x e p q:Int}{w b:Point}
  (order:e≤x)(m:w.1≤k)(n:w.2≤k)
  (f:vk k r w.1 b.1 x p)
  (i:vk k r w.2 b.2 e q):
  GR k w b↔z0f (k-x) p q (max |p| |q|):=by
 have c:=f.forward m
 have d:=i.forward n
 have a:Gv w b=max |p| |q|:=by
  unfold Gv
  rw [f.gap,i.gap]
 unfold GR z0f
 rw [G8 4 w b,a]
 constructor
 ·rintro ⟨wx,wy,bx,byy,near⟩
  obtain ⟨s,hp⟩:=c.1.mpr ⟨bx,wx⟩
  obtain ⟨_,hq⟩:=d.1.mpr ⟨byy,wy⟩
  refine ⟨by omega,hp,hq,?_⟩
  rcases near with h | ⟨h₁,h₂⟩
  ·exact kr h
  ·rw [c.2 s hp,d.2 (by omega) hq]
   exact ks ⟨by omega,by omega⟩
 ·rintro ⟨g,hp,hq,near⟩
  have hf:x≤k-6:=by omega
  have j:e≤k-6:=by omega
  obtain ⟨bx,wx⟩:=c.1.mp ⟨hf,hp⟩
  obtain ⟨byy,wy⟩:=d.1.mp ⟨j,hq⟩
  refine ⟨wx,wy,bx,byy,?_⟩
  rcases near with h | ⟨ap,aq⟩
  ·exact kr h
  ·have l:=c.2 hf hp
   have t:=d.2 j hq
   exact ks ⟨by omega,by omega⟩
end OMA.B7
namespace OMA.B7
open OMA.S_oeis_a225552 OMA.Bq OMA.BH Bn.AY
open Bn.DE Bn.Aw Bn.D9
def Bh (n:Nat)(b p:OMA.Bq.Point):OMA.Bq.Point:=
 if (zp0 n (B4 b)).sw then swap p else p
def B5 (n:Nat)(flag:Bool)(z:Int):Int:=
 if flag then (n:Int)-1-z else z
private def U7 (f:Frame):Bool:=if f.sw then f.fy else f.fx
private def U8 (f:Frame):Bool:=if f.sw then f.fx else f.fy
private def nY {n:Nat}(f:Frame){p:OMA.Bq.Point}(h:OnBoard n p):
 let u:=if f.sw then swap p else p
 A8 (AO n f (B4 p))=
 (B5 n (U7 f) u.1,B5 n (U8 f) u.2):=by
 obtain ⟨x,y⟩:=p
 have a:=ja h.1
 have b:=ja h.2.2.1
 simp only [OnBoard,ku,kv] at h
 obtain ⟨fx,fy,sw⟩:=f
 cases fx <;> cases fy <;> cases sw <;> apply kt
 all_goals simp [B5,U7,U8,swap,AO,z0g,B4,A8,a,b] <;> omega
private def jX {n:Nat}{b:OMA.Bq.Point}(h:OnBoard n b):
  let k:Int:=((n-1)/2:Nat)
  let f:=zp0 n (B4 b)
  let v:=Bh n b b
  U7 f=decide (k<v.1)∧U8 f=decide (k<v.2):=by
 have c:(zp0 n (B4 b)).fx=decide ((((n-1)/2:Nat):Int)<b.1):=by
  change decide ((n-1)/2<b.1.toNat)=_
  simp only [decide_eq_decide]
  have h:=h.1
  omega
 have a:(zp0 n (B4 b)).fy=decide ((((n-1)/2:Nat):Int)<b.2):=by
  change decide ((n-1)/2<b.2.toNat)=_
  simp only [decide_eq_decide]
  have h:=h.2.2.1
  omega
 dsimp only
 cases hs:(zp0 n (B4 b)).sw <;>
  simp [U7,U8,Bh,swap,hs,c,a]
def DO {n:Nat}{b p:OMA.Bq.Point}(c:OnBoard n b)(hp:OnBoard n p):
 let k:Int:=((n-1)/2:Nat)
 let w:=Bh n b p
 let v:=Bh n b b
 A8 (AO n (zp0 n (B4 b)) (B4 p))=
  (B5 n (decide (k<v.1)) w.1,
  B5 n (decide (k<v.2)) w.2):=by
 have a:=nY (zp0 n (B4 b)) hp
 obtain ⟨d,e⟩:=jX c
 simpa only [Bh,d,e] using a
def Qd (n:Nat)(w b:OMA.Bq.Point):
 Gv (Bh n b w) (Bh n b b)=Gv w b:=by
 unfold Bh
 split <;> simp [Gv,swap,max_comm]
def TQ (n:Nat)(k:Int)(w b:OMA.Bq.Point):
 GR k (Bh n b w) (Bh n b b)↔GR k w b:=by
 unfold Bh
 split <;> simp [GR,Far,swap] <;> omega
def NW {n:Nat}{k r w b:Int}(a:(n:Int)=2*k+r+1):
 let f:=decide (k<b)
 let x:=B5 n f b
 vk k r w b x (B5 n f w-x):=by
 by_cases h:k<b <;> simp [vk,B5,h] <;> omega
def NY {n:Nat}{k r w:Int}(a:(n:Int)=2*k+r+1)
 (b:w≤k)(f:Bool):MO k r w (B5 n f w):=by
 cases f <;> simp [MO,B5,b] <;> omega
def Ka {n:Nat}{k r b:Int}
 (c:(n:Int)=2*k+r+1)(hr:0≤ r)(d:r≤1):
 B5 n (decide (k<b)) b=min b ((n:Int)-1-b):=by
 by_cases a:k<b <;> simp [B5,a] <;> omega
def OX {n:Nat}(f:Bool)(w b:Int):
  |B5 n f w-B5 n f b|=|b-w|:=by
 cases f
 ·exact abs_sub_comm _ _
 ·change |((n:Int)-1-w)-((n:Int)-1-b)|=_
  congr 1
  omega
def NX {n:Nat}{k w b:Int}(c:(n:Int)=2*k+2)
 (d:w≤k):
 decide (k<B5 n (decide (k<b)) w)=decide (k<b):=by
 by_cases a:k<b <;> simp [B5,a] <;> omega
def Dq {n:Nat}(hn:2≤n)(flag:Bool)(b z:Int)
 (on:z=0∨z=(n:Int)-1):
 |encode 9 n b (B5 n flag z)|=10:=by
 have ne:(n:Int)-1≠0:=by omega
 rcases on with rfl | rfl <;> cases flag <;> simp [B5,encode,ne]
def Ll {n:Nat}{w q b:OMA.Bq.Point}(hn:25≤n)
  (j:Start n w q b)(near:¬Far 7 w b):
  let k:Int:=((n-1)/2:Nat)
  let r:Int:=((n-1)%2:Nat)
  let f:=zp0 n (B4 b)
  let B:=rnK n (B4 b)
  let W:=AO n f (B4 w)
  let Q:=AO n f (B4 q)
  let d:=DX0 W B
  let i:=Ac 9 n (A8 B) (A8 Q)
  Dk B.y ((B.x:Int)-B.y) (k-B.x) r d.1 d.2 i.1 i.2:=by
 let k:Int:=((n-1)/2:Nat)
 let r:Int:=((n-1)%2:Nat)
 let f:=zp0 n (B4 b)
 let B:=rnK n (B4 b)
 let W:=AO n f (B4 w)
 let Q:=AO n f (B4 q)
 let d:=DX0 W B
 have e:Start n (A8 (B4 w)) (A8 (B4 q)) (A8 (B4 b)):=by
  rwa [Dj j.1,Dj j.2.1,Dj j.2.2.1]
 have l:=(Rr f e.1 e.2.1 e.2.2.1).1.mpr e
 have a:Start n (A8 W) (A8 Q) (A8 B):=l
 have hp:=OE j.1 j.2.2.1 near f
 have h:Bl 9 d:=Kz.mp hp
 have g:=Pk W B
 have m:=a
 rw [g] at m
 have rook:=Py (c:=9) (by decide) (by omega) h m
 rw [←g] at rook
 have p:=(Xy (show 24<n by omega)).2.2
 change Dk (B.y:Int) ((B.x:Int)-B.y) (k-B.x) r d.1 d.2 _ _
 unfold Dk
 dsimp only
 rw [show (B.y:Int)+((B.x:Int)-B.y)=B.x by omega,
   show 2*((B.x:Int)+(k-B.x))+r+1=n by dsimp only [k,r];omega]
 have s:AS ((B.x:Int),(B.y:Int)) (d.1,d.2)=A8 W:=by
  simpa only [A8,Prod.mk.eta] using g.symm
 rw [s]
 refine ⟨⟨a.1.1,a.1.2.1⟩,⟨a.1.2.2.1,a.1.2.2.2⟩,?_,?_,rook⟩
 ·apply (El 9 n B.x _ (by decide) (by omega)).mpr
  exact ⟨Q.x,⟨a.2.1.1,a.2.1.2.1⟩,rfl⟩
 ·apply (El 9 n B.y _ (by decide) (by omega)).mpr
  exact ⟨Q.y,⟨a.2.1.2.2.1,a.2.1.2.2.2⟩,rfl⟩
private def XM {n:Nat}{k r L z:Int}(c:(n:Int)=2*k+r+1)
  (hr:0≤ r)(d:1≤z)(e:z<k)(f:Bool):
  encode 9 n (k-L) (B5 n f z)=DN f r L (k-z):=by
 cases f
 ·have a:z≠0:=by omega
  have b:z≠(n:Int)-1:=by omega
  change encode 9 n (k-L) z=clip 9 (L-(k-z))
  simp only [encode,a,b,if_false]
  rw [show z-(k-L)=L-(k-z) by omega]
 ·have a:(n:Int)-1-z≠0:=by omega
  have b:(n:Int)-1-z≠(n:Int)-1:=by omega
  change encode 9 n (k-L) ((n:Int)-1-z)=clip 9 (L+r+(k-z))
  simp only [encode,a,b,if_false]
  rw [show (n:Int)-1-z-(k-L)=L+r+(k-z) by omega]
private def Tz {n:Nat}{k r L z a:Int}(b:(n:Int)=2*k+r+1)
  (hn:2≤n)(e:12≤k)(f:Bool)
  (c:a=encode 9 n (k-L) (B5 n f z)):
  (z=(n:Int)-1→D3 f a=10)∧
  (z=0→D3 f a=-10)∧(k+7≤z→Lb f r L a):=by
 have d:2≤2*k+r+1:=by omega
 have raw:D3 f a=encode 9 n (if f then k+r+L else k-L) z:=by
  simpa only [c,B5,b,show 2*k+r+1-1-z=2*k+r-z by omega]
   using Ln k r L z f d
 have ne:(n:Int)-1≠0:=by omega
 refine ⟨fun h=>by simp [raw,h,encode,ne],
  fun h=>by simp [raw,h,encode],?_⟩
 intro h
 simpa only [c,B5,b,show 2*k+r+1-1-z=2*k+r-z by omega]
  using ZM k r L z f e d h
def UQ {n s K zE:Nat}{V w rook black:OMA.Bq.Point}
  (hn:25≤n)(u:SX0 n (((n-1)/2:Nat):Int) V s K zE w rook black)
  (st:Start n w rook black)(v:¬ WX0 (((n-1)/2:Nat):Int) w black):
  let k:Int:=((n-1)/2:Nat)
  let r:Int:=((n-1)%2:Nat)
  let F:=zp0 n (B4 black)
  let B:=rnK n (B4 black)
  let W:=AO n F (B4 w)
  let R:=AO n F (B4 rook)
  let e:Int:=B.y
  let b:=(B.x:Int)-e
  let g:=k-B.x
  let p:=(W.x:Int)-B.x
  let q:=(W.y:Int)-B.y
  let a:=encode 9 n B.x R.x
  let z:=encode 9 n B.y R.y
  ∃ i:Nat,i<5∧Fp e b g r p q (max |p| |q|) i∧
   D5 e b g r p q a z (Bm e b g r p q i).xW∧
   (s:Int)≤(Bm e b g r p q i).spent:=by
 let k:Int:=((n-1)/2:Nat)
 let r:Int:=((n-1)%2:Nat)
 let F:=zp0 n (B4 black)
 let B:=rnK n (B4 black)
 let W:=AO n F (B4 w)
 let R:=AO n F (B4 rook)
 let e:Int:=B.y
 let x:Int:=B.x
 let b:=x-e
 let g:=k-x
 let p:=(W.x:Int)-x
 let q:=(W.y:Int)-e
 let a:=encode 9 n x R.x
 let z:=encode 9 n e R.y
 let d:=max |p| |q|
 let f:=Bh n black w
 let c:=Bh n black black
 let R₀:=Bh n black rook
 let fx:=decide (k<c.1)
 let fy:=decide (k<c.2)
 change ∃ i:Nat,i<5∧Fp e b g r p q d i∧
  D5 e b g r p q a z (Bm e b g r p q i).xW∧
  (s:Int)≤(Bm e b g r p q i).spent
 have ⟨hkn,hrn,side⟩:=Xy (show 24<n by omega)
 have hk:12≤k:=by dsimp only [k];omega
 have H:r≤1:=by dsimp only [r];omega
 change (n:Int)=2*k+r+1 at side
 have hr:0≤ r:=by dsimp only [r];omega
 have X:(W.x:Int)=B5 n fx f.1:=
  congrArg ku (DO st.2.2.1 st.1)
 have Y:(W.y:Int)=B5 n fy f.2:=
  congrArg kv (DO st.2.2.1 st.1)
 have bx:x=B5 n fx c.1:=
  congrArg ku (DO st.2.2.1 st.2.2.1)
 have Z:e=B5 n fy c.2:=
  congrArg kv (DO st.2.2.1 st.2.2.1)
 have rx:(R.x:Int)=B5 n fx R₀.1:=
  congrArg ku (DO st.2.2.1 st.2.1)
 have ry:(R.y:Int)=B5 n fy R₀.2:=
  congrArg kv (DO st.2.2.1 st.2.1)
 have zBV:x+p=B5 n fx f.1:=by dsimp only [p];omega
 have zBW:e+q=B5 n fy f.2:=by dsimp only [q];omega
 have ab:a=encode 9 n (k-g) (B5 n fx R₀.1):=by
  unfold a
  rw [rx,show k-g=x by dsimp only [g];omega]
 have zb:z=encode 9 n (k-(b+g)) (B5 n fy R₀.2):=by
  unfold z
  rw [ry,show k-(b+g)=e by dsimp only [b,g];omega]
 have ba:vk k r f.1 c.1 x p:=by
  have h:=NW (w:=f.1) (b:=c.1) side
  dsimp only at h
  simpa only [p,bx,X,fx] using h
 have bb:vk k r f.2 c.2 e q:=by
  have h:=NW (w:=f.2) (b:=c.2) side
  dsimp only at h
  simpa only [q,Z,Y,fy] using h
 have hw:=u.summary.2.2.2.2.1
 have U:f.1≤k∧f.2≤k:=by
  dsimp only [f,Bh]
  unfold OMA.BH.vV at hw
  split <;> (try simp only [swap]) <;> omega
 have zAv:=U3 hr (m:=x) (p:=p) (by
  rw [zBV]
  exact NY side U.1 fx)
 have zAw:=U3 hr (m:=e) (p:=q) (by
  rw [zBW]
  exact NY side U.2 fy)
 have J:e+b+g=k:=by dsimp only [b,g];omega
 have ef:b+g=k-e:=by dsimp only [b,g];omega
 have lo:vP e b g r q p=OMA.BH.vP w:=by
  unfold vP OMA.BH.vP
  rw [ef,show e+b=x by dsimp only [b];omega,show g=k-x from rfl,zAw,zAv]
  dsimp only [f,Bh]
  split <;> simp [swap,min_comm]
 have hi:vV e b g r q p=OMA.BH.vV w:=by
  unfold vV OMA.BH.vV
  rw [ef,show e+b=x by dsimp only [b];omega,show g=k-x from rfl,zAw,zAv]
  dsimp only [f,Bh]
  split <;> simp [swap,max_comm]
 have order:e≤x:=by
  have h:B.y≤B.x:=(I7 n (B4 black)).1
  dsimp only [e,x]
  omega
 have zAy:Gv w black=d:=by
  rw [←Qd n w black]
  unfold Gv d
  rw [←ba.gap,←bb.gap]
 have L:d≤6:=by
  have nc:¬ Far 7 w black:=fun a=>v (kr a)
  rw [G8,zAy] at nc
  omega
 have z4:¬ z0f g p q d:=by
  intro h
  apply v
  apply ks
  apply (TQ n k w black).mp
  exact (RO order U.1 U.2 ba bb).mpr h
 have T:2*k+1≤n∧(n:Int)≤2*k+2:=by omega
 have depth:BJ n black=e:=by
  have ex:=Ka (b:=c.1) side hr H
  have ey:=Ka (b:=c.2) side hr H
  rw [←bx] at ex
  rw [←Z] at ey
  unfold BJ
  change min (min black.1 ((n:Int)-1-black.1)) (min black.2 ((n:Int)-1-black.2))=e
  have eq:=congrArg₂ min ex ey
  rw [min_eq_right order] at eq
  rw [eq]
  dsimp only [c,Bh]
  split <;> simp [swap,min_comm]
 have tail (h:Far 5 w black∨(black.1≤k-5∧black.2≤k-5)):5≤d∨5≤g:=by
  rcases h with h | h
  ·exact kr (zAy ▸ (G8 5 w black).mp h)
  ·have xs:c.1≤k-5:=by
    dsimp only [c,Bh]
    split <;> (try simp only [swap]) <;> omega
   exact ks (by
    change 5≤k-x
    rw [bx]
    simp [fx,B5,show ¬k<c.1 by omega]
    omega)
 have anchored (h:OnEdge n rook): |a|=10∨ |z|=10:=by
  have hh:OnEdge n R₀:=by
   dsimp only [R₀,Bh]
   split <;> simp [OnEdge,swap] at* <;> omega
  unfold OnEdge at hh
  rw [ab,zb]
  rcases hh with h | h | h | h
  ·exact kr (Dq (by omega) fx _ _ (kr h))
  ·exact kr (Dq (by omega) fx _ _ (ks h))
  ·exact ks (Dq (by omega) fy _ _ (kr h))
  ·exact ks (Dq (by omega) fy _ _ (ks h))
 have zB (cen:zp6 e b g r):n%6=0∧r=1:=by
  unfold zp6 at cen
  rw [J,←side] at cen
  omega
 have A (ev:r=1):decide (g<p)=fx∧decide (b+g<q)=fy:=by
  have zAh:(n:Int)=2*k+2:=by omega
  have tx:=NX (b:=c.1) zAh U.1
  have ty:=NX (b:=c.2) zAh U.2
  change decide (k<B5 n fx f.1)=fx at tx
  change decide (k<B5 n fy f.2)=fy at ty
  rw [←zBV] at tx
  rw [←zBW] at ty
  have px:decide (g<p)=decide (k<x+p):=by
   simp only [decide_eq_decide]
   dsimp only [g]
   omega
  have qy:decide (b+g<q)=decide (k<e+q):=by
   simp only [decide_eq_decide]
   rw [ef]
   omega
  exact ⟨px.trans tx,qy.trans ty⟩
 have zAS (h:OMA.BH.vV w=OMA.BH.vP w+1):
   vV e b g r q p=vP e b g r q p+1:=by rw [hi,lo,h]
 have t (hh:GS n k rook) (ev:r=1):
   D5 e b g r p q a z .upper:=by
  have j:GS n k R₀:=by
   dsimp only [R₀,Bh]
   split <;> simp [GS,swap] at* <;> omega
  obtain ⟨C,D⟩:=A ev
  simp only [D5,C,D]
  obtain ⟨xt,xl,xh⟩:=Tz side (by omega) hk fx ab
  obtain ⟨yt,yl,yh⟩:=Tz side (by omega) hk fy zb
  rcases j with h|h|⟨X,Y⟩|⟨Y,X⟩
  ·exact kr (xt h)
  ·exact ks (kr (yt h))
  ·exact ks (ks (kr ⟨xl X,yh Y⟩))
  ·exact ks (ks (ks ⟨yl Y,xh X⟩))
 have diag (cen:zp6 e b g r)
   (h:∃ l:Int,rook=(l,l)∧1≤l∧l≤OMA.BH.vP w+1∧l<k):
   D5 e b g r p q a z .diagonal:=by
  obtain ⟨l,hl,h1,hlow,E⟩:=h
  have j:R₀=(l,l):=by dsimp only [R₀,Bh];split <;> simp [swap,hl]
  obtain ⟨C,D⟩:=A (zB cen).2
  have hG:0≤g:=by
   have bound:B.x≤(n-1)/2:=(I7 n (B4 black)).2
   change 0≤(((n-1)/2:Nat):Int)-B.x
   omega
  have hGX:g≤b+g:=by dsimp only [b];omega
  have hX:=cen.1
  have d₁: |p|≤6:=by unfold d at L;omega
  have d₂: |q|≤6:=by unfold d at L;omega
  have c₁:=abs_le.mp d₁
  have c₂:=abs_le.mp d₂
  have aa:DN fx r g (k-l)=a:=by
   rw [ab,j,XM side hr h1 E]
  have zz:DN fy r (b+g) (k-l)=z:=by
   rw [zb,j,XM side hr h1 E]
  have dl:IZ r g (b+g) p q=k-OMA.BH.vP w-1:=by
   unfold IZ
   rw [←NU k r g p hr H,←NU k r (b+g) q hr H,
    ←lo]
   unfold vP Dl
   dsimp only [b,g]
   omega
  simp only [D5,C,D]
  exact LO hr hG hGX hX hk
   ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
   ⟨k-l,by omega,by rw [dl];omega,by omega,aa,zz⟩
 have pay (i:Nat):(Bm e b g r p q i).spent=
   OMA.BH.vP w+(if i=0 then 0 else if i≤2 then 1 else 2):=by
  match i with
  | 0=>simpa [Bm] using lo
  | 1=>simp [Bm,lo]
  | 2=>simp [Bm,lo]
  | i+3=>simp [Bm,lo,show ¬ i+3≤2 by omega]
 have M:¬Far 7 w black:=fun h=>v (kr h)
 rcases u.contact_roles hn T M with h|h|h|h|h
 ·exact ⟨0,by decide,⟨z4,L⟩,trivial,by rw [pay];simpa using h⟩
 ·obtain ⟨N,edge,up,late⟩:=h
  refine ⟨1,by decide,⟨z4,L,tail late⟩,?_,by rw [pay];simpa using N⟩
  change D5 e b g r p q a z
   (if b+g≤2∧(2*(e+b+g)+r+1)%6=0 then .upper else .anchored)
  by_cases cen:zp6 e b g r
  ·have test:=cen
   unfold zp6 at test
   rw [if_pos test]
   exact t (up (zB cen).1) (zB cen).2
  ·unfold zp6 at cen
   rw [if_neg cen]
   exact anchored edge
 ·obtain ⟨N,K,S,late⟩:=h
  refine ⟨2,by decide,⟨z4,L,tail late,zAS K⟩,?_,by rw [pay];simpa using N⟩
  change D5 e b g r p q a z
   (if b+g≤2∧(2*(e+b+g)+r+1)%6=0 then .diagonal else .all)
  by_cases cen:zp6 e b g r
  ·have test:=cen
   unfold zp6 at test
   rw [if_pos test]
   exact diag cen S
  ·unfold zp6 at cen
   rw [if_neg cen]
   trivial
 ·obtain ⟨N,l,edge,px,qy,bx',by',far⟩:=h
  have G:3≤p∧3≤q∧4≤g:=by
   have BX:c.1≤k-4:=by
    dsimp only [c,Bh]
    split <;> (try simp only [swap]) <;> omega
   have BY:c.2≤k-4:=by
    dsimp only [c,Bh]
    split <;> (try simp only [swap]) <;> omega
   have P:x=c.1∧p=f.1-c.1:=by
    rcases ba with h | h
    ·exact h.2
    ·omega
   have Q:q=f.2-c.2:=by
    rcases bb with h | h
    ·exact h.2.2
    ·omega
   have O:3≤f.1-c.1∧3≤f.2-c.2:=by
    dsimp only [f,c,Bh]
    cases h:(zp0 n (B4 black)).sw <;> simp [swap] <;> omega
   exact ⟨by omega,by omega,by dsimp only [g];omega⟩
  have fd:5≤d:=by have h:=(G8 6 _ _).mp far;omega
  exact ⟨4,by decide,⟨z4,L,fd,zAS l,G⟩,
   anchored edge,by rw [pay];simpa using N⟩
 ·obtain ⟨N,board,edge,bd,late⟩:=h
  have re:0< r:=by omega
  have yZ:e≤vP e b g r q p+2-(e+b+g+r)+9:=by
   rw [lo,J,←depth]
   unfold Jj at bd
   omega
  exact ⟨3,by decide,⟨z4,L,tail late,re,yZ⟩,
   anchored edge,by rw [pay];simpa using N⟩
private def Sb {n:Nat}{w black:OMA.Bq.Point}
 (hw:OnBoard n w)(hb:OnBoard n black):
 let F:=zp0 n (B4 black)
 let B:=rnK n (B4 black)
 let W:=AO n F (B4 w)
 let p:=(W.x:Int)-B.x
 let q:=(W.y:Int)-B.y
 max |p| |q|=Gv w black:=by
 let b:=Bh n black w
 let a:=Bh n black black
 let k:Int:=((n-1)/2:Nat)
 let fx:=decide (k<a.1)
 let fy:=decide (k<a.2)
 have hw:=DO hb hw
 have hb:=DO hb hb
 dsimp only [rnK,A8] at hb hw
 dsimp only [rnK]
 rw [show (((AO n (zp0 n (B4 black))) (B4 w)).x:Int)=
 B5 n fx b.1 from congrArg ku hw,
 show (((AO n (zp0 n (B4 black))) (B4 w)).y:Int)=
 B5 n fy b.2 from congrArg kv hw,
 show (((AO n (zp0 n (B4 black))) (B4 black)).x:Int)=
 B5 n fx a.1 from congrArg ku hb,
 show (((AO n (zp0 n (B4 black))) (B4 black)).y:Int)=
 B5 n fy a.2 from congrArg kv hb,
 OX fx b.1 a.1,OX fy b.2 a.2,
 ←Qd n w black]
 rfl
def Pv {n:Nat}{w rook black:OMA.Bq.Point}
  (st:Start n w rook black)(a:¬Far 7 w black):
  let F:=zp0 n (B4 black)
  let B:=rnK n (B4 black)
  let W:=AO n F (B4 w)
  let p:=(W.x:Int)-B.x
  let q:=(W.y:Int)-B.y
  (-6≤p∧p≤6)∧(-6≤q∧q≤6)∧2≤ max p.natAbs q.natAbs:=by
 let F:=zp0 n (B4 black)
 let B:=rnK n (B4 black)
 let W:=AO n F (B4 w)
 let p:=(W.x:Int)-B.x
 let q:=(W.y:Int)-B.y
 change (-6≤p∧p≤6)∧(-6≤q∧q≤6)∧2≤ max p.natAbs q.natAbs
 have eq:max |p| |q|=Gv w black:=Sb st.1 st.2.2.1
 have top:max |p| |q|≤6:=by rw [G8,←eq] at a;omega
 have lo:2≤ max |p| |q|:=by
  rw [eq]
  by_contra bad
  apply st.2.2.2.2.2.2.1
  refine ⟨st.2.2.2.2.2.1,?_,?_⟩ <;> rw [abs_sub_comm] <;> unfold Gv at bad <;> omega
 have b: |p|≤6:=by omega
 have c: |q|≤6:=by omega
 have d (m:Int):(m.natAbs:Int)=|m|:=by
  by_cases h:0≤ m
  ·rw [Int.natAbs_of_nonneg h,abs_of_nonneg h]
  ·have e:m≤0:=by omega
   rw [Int.ofNat_natAbs_of_nonpos e,abs_of_nonpos e]
 refine ⟨abs_le.mp b,abs_le.mp c,?_⟩
 rw [←d p,←d q] at lo
 omega
def y4.contact {A:Plane}(scan:y4 A)
 {n s lag zE:Nat}{w₀ w rook black:OMA.Bq.Point}
 (hn:25≤n)(tr:SX0 n (((n-1)/2:Nat):Int) w₀ s lag zE w rook black)
 (st:Start n w rook black)(stop:¬WX0 (((n-1)/2:Nat):Int) w black):
 F7 A n s w rook black:=by
 let k:Int:=((n-1)/2:Nat)
 let r:Int:=((n-1)%2:Nat)
 let F:=zp0 n (B4 black)
 let B:=rnK n (B4 black)
 let W:=AO n F (B4 w)
 let R:=AO n F (B4 rook)
 let e:Int:=B.y
 let b:=(B.x:Int)-e
 let g:=k-B.x
 let p:=(W.x:Int)-B.x
 let q:=(W.y:Int)-e
 let a:=encode 9 n B.x R.x
 let z:=encode 9 n B.y R.y
 have c:¬Far 7 w black:=fun h=>stop (kr h)
 have f:BT 9 B W=true:=OE st.1 st.2.2.1 c F
 obtain ⟨hp,j,l⟩:=Pv st c
 obtain ⟨i,hi,zpb,m,d⟩:=UQ hn tr st stop
 have legal:Dk e b g r p q a z:=Ll hn st c
 have hf:=I7 n (B4 black)
 have G:B.y≤B.x∧B.x≤(n-1)/2:=hf
 have H:=Xy (show 24<n by omega)
 have t:0≤e:=by dsimp only [e];omega
 have u:0≤b:=by dsimp only [b,e];omega
 have v:0≤g:=by dsimp only [g,k];omega
 have C:12≤e+b+g:=by dsimp only [b,g,k];omega
 have hr:0≤ r:=by dsimp only [r];omega
 have D:r≤1:=by dsimp only [r];omega
 have E:=UH scan hi t u v C hr D hp j l legal zpb m d
 apply KO (by omega)
 exact ⟨f,E⟩
private def Iq {n:Nat}{k r:Int}
 (a:(n:Int)=2*k+r+1)(flag:Bool)(z:Int):
 B5 n flag z=Az k r flag z:=by
 cases flag <;> simp [B5,Az]
 omega
def S8 {n s ch j:Nat}
  {u A l w q b:OMA.BH.Point}
  (h:CX0 n u A l s ch j w q b)(first:Far 7 u l)
  (z:Start n w q b)(C:¬Far 7 w b)
  (g:let k:Int:=((n-1)/2:Nat)
   k-1≤u.1∧u.1≤k+1∧k-1≤u.2∧u.2≤k+1):
  let k:Int:=((n-1)/2:Nat)
  let r:Int:=((n-1)%2:Nat)
  let B:=rnK n (B4 b)
  let W:=AO n (zp0 n (B4 b)) (B4 w)
  let dx:=(W.x:Int)-B.x
  let dy:=(W.y:Int)-B.y
  vZ r (k-B.x) (k-B.y) dx dy (max |dx| |dy|) s ch j∧
   BJ n b=B.y:=by
 let k:Int:=((n-1)/2:Nat)
 let r:Int:=((n-1)%2:Nat)
 let f:=zp0 n (B4 b)
 let B:=rnK n (B4 b)
 let W:=AO n f (B4 w)
 let fx:=decide (k<b.1)
 let fy:=decide (k<b.2)
 let bx:=Az k r fx b.1
 let byy:=Az k r fy b.2
 let wx:=Az k r fx w.1
 let wy:=Az k r fy w.2
 have hn:1≤n:=by have hh:=z.1.1;have hl:=z.1.2.1;omega
 have a:(n:Int)=2*k+r+1:=by dsimp [k,r];omega
 have hr:0≤ r∧r≤1:=by dsimp [r];omega
 have F:bx≤k:=by
  dsimp only [bx,fx,Az]
  by_cases K:k<b.1 <;> simp [K] <;> omega
 have G:byy≤k:=by
  dsimp only [byy,fy,Az]
  by_cases L:k<b.2 <;> simp [L] <;> omega
 have c:=h.jR first C hr a g fx fy F G
 have D: |wx-bx|=|b.1-w.1|:=Kr k r w.1 b.1 fx
 have E: |wy-byy|=|b.2-w.2|:=Kr k r w.2 b.2 fy
 have gap:Gv w b=max |wx-bx| |wy-byy|:=by rw [D,E];rfl
 rw [gap] at c
 have depth:BJ n b=min bx byy:=by
  unfold BJ
  rw [show (n:Int)-1-b.1=2*k+r-b.1 by omega,show (n:Int)-1-b.2=2*k+r-b.2 by omega,
   GQ hr.1 F,GQ hr.1 G]
 have H:=DO z.2.2.1 z.2.2.1
 have J:=DO z.2.2.1 z.1
 have i:=(I7 n (B4 b)).1
 change B.y≤B.x at i
 cases order:(zp0 n (B4 b)).sw
 ·have d:((B.x:Int),(B.y:Int))=(bx,byy):=by
   simpa only [B,rnK,bx,byy,fx,fy,k,A8,Bh,order,j0,if_false,Iq a] using H
  have e:((W.x:Int),(W.y:Int))=(wx,wy):=by
   simpa only [W,f,wx,wy,fx,fy,k,A8,Bh,order,j0,if_false,Iq a] using J
  have m:(B.x:Int)=bx:=congrArg ku d
  have p:(B.y:Int)=byy:=congrArg kv d
  have t:(W.x:Int)=wx:=congrArg ku e
  have v:(W.y:Int)=wy:=congrArg kv e
  dsimp only
  change vZ r (k-B.x) (k-B.y) ((W.x:Int)-B.x) ((W.y:Int)-B.y)
   (max |(W.x:Int)-B.x| |(W.y:Int)-B.y|) s ch j∧BJ n b=B.y
  rw [m,p,t,v,depth]
  exact ⟨c,by omega⟩
 ·have d:((B.x:Int),(B.y:Int))=(byy,bx):=by
   simpa only [B,rnK,bx,byy,fx,fy,k,A8,Bh,order,if_true,swap,Iq a] using H
  have e:((W.x:Int),(W.y:Int))=(wy,wx):=by
   simpa only [A8,Bh,order,if_true,swap,Iq a] using J
  have m:(B.x:Int)=byy:=congrArg ku d
  have p:(B.y:Int)=bx:=congrArg kv d
  have t:(W.x:Int)=wy:=congrArg ku e
  have v:(W.y:Int)=wx:=congrArg kv e
  dsimp only
  change vZ r (k-B.x) (k-B.y) ((W.x:Int)-B.x) ((W.y:Int)-B.y)
   (max |(W.x:Int)-B.x| |(W.y:Int)-B.y|) s ch j∧BJ n b=B.y
  rw [m,p,t,v,depth,max_comm]
  exact ⟨c.swap,by omega⟩
def Qc {n:Nat}{q b:OMA.BH.Point}
  (hn:2≤n)(d:OnBoard n b)(f:OnBoard n q)(edge:OnEdge n q):
  let B:=rnK n (B4 b)
  let Q:=AO n (zp0 n (B4 b)) (B4 q)
  |encode 9 n B.x Q.x|=10∨ |encode 9 n B.y Q.y|=10:=by
 let k:Int:=((n-1)/2:Nat)
 let v:=Bh n b b
 let a:=Bh n b q
 let B:=rnK n (B4 b)
 let Q:=AO n (zp0 n (B4 b)) (B4 q)
 have H:OnEdge n a:=by
  unfold a Bh
  split
  ·unfold OnEdge swap at*
   rcases edge with e | e | e | e
   ·exact ks (ks (kr e))
   ·exact ks (ks (ks e))
   ·exact kr e
   ·exact ks (kr e)
  ·exact edge
 have c:=DO d f
 have g:(Q.x:Int)=B5 n (decide (k<v.1)) a.1:=congrArg ku c
 have h:(Q.y:Int)=B5 n (decide (k<v.2)) a.2:=congrArg kv c
 dsimp only
 change |encode 9 n B.x Q.x|=10∨ |encode 9 n B.y Q.y|=10
 rw [g,h]
 rcases H with on | on | on | on
 ·exact kr (Dq hn _ _ _ (kr on))
 ·exact kr (Dq hn _ _ _ (ks on))
 ·exact ks (Dq hn _ _ _ (kr on))
 ·exact ks (Dq hn _ _ _ (ks on))
end OMA.B7
namespace OMA.BH
open OMA.S_oeis_a225552
private def L7 (n:ℕ)(a b:ℤ):
  |DK n a b-B9 a b|≤1:=by
 apply abs_le.mpr
 unfold DK B9 EY
 split
 ·split
  ·omega
  ·split <;> omega
 ·split <;> split <;> try split
  all_goals omega
def z5.qJ {n:ℕ}{w q b u:Point}
  (h:z5 n w q b u): |u.1-q.1|≤1∧ |u.2-q.2|≤1:=by
 obtain ⟨eq,a⟩:=h
 cases a with
 | inl s=>
  rw [←eq,s.2]
  exact ⟨by simp [Gw],L7 _ _ _⟩
 | inr s=>
  rw [←eq,s.2]
  exact ⟨L7 _ _ _,by simp [Gw]⟩
def CX0.XT {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b)(initial:OnEdge n q₀):
  OnEdge n q∧j=0:=by
 induction h with
 | nil=>exact ⟨initial,rfl⟩
 | king tr active choice mv rep nc ih=>
  rcases choice with ⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨notEdge,_⟩⟩
  ·exact ⟨ih.1,by omega⟩
  ·exact ⟨ih.1,by omega⟩
  ·exact (notEdge ih.1).elim
 | yQ tr active vW edge far mv rep nc ih=>
  exact ⟨edge,ih.2⟩
private def CX0.SI {n s p j:ℕ}
  {w₀ q₀ b₀ w q b:Point}(h:CX0 n w₀ q₀ b₀ s p j w q b)
  (none:p=0)(detour:0<j):
  |w.1-q.1|≤(s:ℤ)∧ |w.2-q.2|≤(s:ℤ):=by
 induction h with
 | nil=>omega
 | @king s p j ex w q b u t tr active choice mv rep nc ih=>
  by_cases c:ex=0
  ·obtain ⟨f,g⟩:=ih none (by omega)
   obtain ⟨ux,uy⟩:=choice.YP
   have a:=abs_le.mp f
   have b':=abs_le.mp g
   exact ⟨abs_le.mpr ⟨by omega,by omega⟩,abs_le.mpr ⟨by omega,by omega⟩⟩
  ·have e:z5 n w q b u:=by
    rcases choice with ⟨_,zero⟩ | ⟨d,_⟩
    ·exact (c zero).elim
    ·exact d
   obtain ⟨f,g⟩:=e.qJ
   exact ⟨by omega,by omega⟩
 | yQ tr active vW edge far mv rep nc ih=>omega
def CX0.Wm {n s p j:ℕ}
  {w₀ q₀ b₀ w q b:Point}(h:CX0 n w₀ q₀ b₀ s p j w q b)
  (detour:0<j)(zAq:0<p):7≤ s:=by
 induction h with
 | nil=>omega
 | @king s p j ex w q b u t tr active choice mv rep nc ih=>
  have c:ex=0:=by
   have edge:=tr.Kj zAq
   rcases choice with ⟨_,zero⟩ | ⟨_,⟨_,zero⟩ | ⟨neg,_⟩⟩
   ·exact zero
   ·exact zero
   ·exact (neg edge).elim
  have prev:=ih (by omega) zAq
  omega
 | @yQ s p j w q b r t tr active vW edge far mv rep nc ih=>
  by_cases a:0<p
  ·have prev:=ih detour a
   omega
  ·obtain ⟨x,y⟩:=tr.SI (by omega) detour
   have d:=abs_le.mp x
   have e:=abs_le.mp y
   have f:=abs_le.mp vW.2.1
   have g:=abs_le.mp vW.2.2
   unfold Far at active
   omega
def z0b.append {s t:ℕ}{a b c:Point}(x:z0b s a b)
 (y:z0b t b c):z0b (s+t) a c:=by
 induction y with
 | nil=>simpa using x
 | snoc run step ih=>simpa [Nat.add_assoc] using z0b.snoc (ih x) step
def CX0.dQ {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
 (h:CX0 n w₀ q₀ b₀ s p j w q b):z0b s b₀ b:=by
 induction h with
 | nil=>exact z0b.nil _
 | king tr wide choice wm rep nc ih=>exact z0b.snoc ih rep.2.1
 | yQ tr wide vW on far wm rep nc ih=>exact z0b.snoc ih rep.2.1
def CX0.VT {n s j:ℕ}{w₀ q₀ b₀ w q b:Point}
 (h:CX0 n w₀ q₀ b₀ s 0 j w q b):q=q₀:=by
 generalize hp:(0:ℕ)=p at h
 induction h with
 | nil=>rfl
 | king tr wide choice wm rep nc ih=>exact ih hp
 | yQ tr wide vW on far wm rep nc ih=>omega
def CX0.k8 {n s p j u:ℕ}{w₀ q₀ b₀ w q b c:Point}{D:ℤ}
  (h:CX0 n w₀ q₀ b₀ s p j w q b)(fromPark:z0b u c b₀)
  (initial:Far D q₀ c)(vW:KAdj b q):
  D-1+(p:ℤ)*(((n/2:ℕ):ℤ)-1)≤(u:ℤ)+s:=by
 induction p using Nat.strong_induction_on generalizing s j w q b with
 | h p ih=>
  by_cases hp:p=0
  ·subst p
   have k:=h.VT
   rw [k] at vW
   have pay:=JO (fromPark.append h.dQ) initial vW
   simpa using pay
  ·obtain ⟨i,e,a,r,b',t,tr,l,d,tail⟩:=h.xO (by omega)
   have f:=ih (p-1) (by omega) tr l
   have m:=JO tail d vW
   have g:(p:ℤ)-1=((p-1:ℕ):ℤ):=by omega
   have eq:(p:ℤ)*(((n/2:ℕ):ℤ)-1)=
     ((p-1:ℕ):ℤ)*(((n/2:ℕ):ℤ)-1)+(((n/2:ℕ):ℤ)-1):=by
    conv_lhs=>rw [show (p:ℤ)=((p-1:ℕ):ℤ)+1 by omega,Int.add_mul,Int.one_mul]
   rw [eq]
   omega
private def SX0.XB {n s l p:ℕ}{k:ℤ}{w₀ w q b:Point}
  (h:SX0 n k w₀ s l p w q b)(hn:25≤n)
  (zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)(hp:0<p):
  ∃ (i:ℕ) (u r c:Point),i< s∧
   SX0 n k w₀ i l (p-1) u r c∧WX0 k u c∧KAdj c r∧
   xQ n k l (p-1) q c∧z0b (s-i) c b∧
   ((p-1:ℕ):ℤ)*(Jj n k-1)≤(i:ℤ)+FK n l:=by
 obtain ⟨i,u,r,c,hi,d,m,g,e,run,_⟩:=h.xO hp
 refine ⟨i,u,r,c,hi,d,m,g,e,run,?_⟩
 have t:=h.Jr hn zp0
 by_cases x:p=1
 ·subst p
  unfold FK
  split <;> simp <;> omega
 ·obtain ⟨j,v,y,z,A,_,_,_,a,f,_⟩:=d.xO (by omega)
  have gap:=JO f a.far g
  have eq:p=2:=by omega
  subst p
  simp [Ed] at gap ⊢
  omega
def Sl {n h l d m a j:ℕ}{k:ℤ}
  {y p s t w q b:Point}
  (stage:SX0 n k y h l d p s t)
  (f:CX0 n p s t m a j w q b)
  (hn:25≤n)(zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)
  (H:a≤2)(D:2≤d+a):
  BJ n b+(((d+a-1:ℕ):ℤ))*(Jj n k-1)
   ≤(h:ℤ)+m+1+(if d=0 then 0 else FK n l):=by
 have half:((n/2:ℕ):ℤ)=Jj n k:=by unfold Jj;omega
 by_cases J:d=0
 ·subst d
  have h2:a=2:=by omega
  have z:=(f.S6 (by omega)).2
  rw [half] at z
  subst a
  simp
  omega
 obtain ⟨i,u,r,c,hi,tr,M,K,A,run,B⟩:=stage.XB hn zp0 (by omega)
 have C:=stage.Jr hn zp0
 by_cases N:a=0
 ·have h2:d=2:=by omega
  subst d
  subst a
  have z00:=tr.summary.2.2.2.2.2.2 (by decide)
  have x:=JJ z00 K (run.append f.dQ)
  simp at B ⊢
  omega
 ·obtain ⟨v,O,P,r',Q,R,g,E,F,tail⟩:=f.xO (by omega)
  have e:=g.k8 run A.far E
  have edge:OnEdge n r':=by
   by_cases S:a=1
   ·have L:a-1=0:=by omega
    rw [L] at g
    rw [g.VT]
    exact A.edge
   ·exact g.Kj (by omega)
  have depth:=JJ edge E tail
  rw [half] at e
  simp only [if_neg J]
  unfold Ed at e
  by_cases T:d=1
  ·have G:FK n l=0∨FK n l=7:=by unfold FK;split <;> simp
   have eq:d-1=0:=by omega
   rw [eq] at e
   simp at e
   rcases (show a=1∨a=2 by omega) with rfl | rfl <;> subst d <;> simp at* <;> omega
  ·have eq:d=2:=by omega
   subst d
   simp at e B
   rcases (show a=1∨a=2 by omega) with rfl | rfl <;> simp at* <;> omega
end OMA.BH
namespace OMA.B7
open OMA.S_oeis_a225552 OMA.BH Bn.AY
open Bn.Aw Bn.D9 Bn.DX
private def Pe {n h l st s ch j:Nat}{k e b g r:Int}
  {x u a c w q v:OMA.BH.Point}
  (stage:SX0 n k x h l st u a c)
  (f:CX0 n u a c s ch j w q v)
  (hn:25≤n)(A:(n:Int)=2*k+r+1)(hr:0≤ r∧r≤1)
  (depth:BJ n v=e)(geom:k=e+b+g)
  (y:ch≤2)(i:2≤ st+ch):
  Fh e (e+b+g) r st ch≤e+b+g+st+s:=by
 have zp0:2*k+1≤n∧(n:Int)≤2*k+2:=by omega
 have paid:=Sl stage f hn zp0 y i
 have C:Jj n k=k+r:=by unfold Jj;omega
 have m:(((st+ch-1:Nat):Nat):Int)=(st:Int)+ch-1:=by omega
 rw [depth,C,m,geom] at paid
 have p:=stage.clock.2
 have t:=stage.summary.2.2.2.1
 have B:(if st=0 then 0 else FK n l)≤
   (if 0< r∧0<(st:Int) then 7 else 0):=by
  by_cases d:st=0
  ·simp [d]
  ·rw [if_neg d]
   unfold FK
   split
   ·rename_i exc
    have z:0< r∧0<(st:Int):=⟨by have hlo:=exc.1;omega,by omega⟩
    rw [if_pos z]
   ·split <;> omega
 unfold Fh
 omega
def Wa {A:Plane}(scan:Ly A)
  (n:Nat)(hn:25≤n)(K:OMA.BH.Point)(i l st:Nat)
  (u G m:OMA.BH.Point)
  (stage:SX0 n (((n-1)/2:Nat):Int) K i l st u G m)
  (R:(((n-1)/2:Nat):Int)-1≤ u.1)
  (S:(((n-1)/2:Nat):Int)-1≤ u.2)(first:Far 7 u m)
  (s ch j:Nat)(w q v:OMA.BH.Point)
  (d:CX0 n u G m s ch j w q v)
  (J:Start n w q v)(t:¬Far 7 w v):
  F7 A n (i+s) w q v:=by
 let k:Int:=((n-1)/2:Nat)
 let r:Int:=((n-1)%2:Nat)
 let f:=zp0 n (B4 v)
 let B:=rnK n (B4 v)
 let W:=AO n f (B4 w)
 let Q:=AO n f (B4 q)
 let e:Int:=B.y
 let b:Int:=(B.x:Int)-B.y
 let g:Int:=k-B.x
 let p:Int:=(W.x:Int)-B.x
 let y:Int:=(W.y:Int)-B.y
 let a:Int:=encode 9 n B.x Q.x
 let z:Int:=encode 9 n B.y Q.y
 have L:(n:Int)=2*k+r+1:=by dsimp [k,r];omega
 have hr:0≤ r∧r≤1:=by dsimp [r];omega
 have E:2*k+1≤n∧(n:Int)≤2*k+2:=by omega
 have C:FI n B:=I7 n (B4 v)
 have T:0≤e:=by dsimp [e];omega
 have U:0≤b:=by have h:=C.1;dsimp [b];omega
 have V:0≤g:=by have h:=C.2;dsimp [g,k];omega
 have geom:k=e+b+g:=by dsimp [e,b,g];omega
 have X:12≤e+b+g:=by rw [←geom];dsimp [k];omega
 have upper:=stage.summary.2.2.2.2.1
 change OMA.BH.vV u≤k at upper
 unfold OMA.BH.vV at upper
 have F:k-1≤u.1∧u.1≤k+1∧k-1≤u.2∧u.2≤k+1:=by exact ⟨R,by omega,S,by omega⟩
 obtain ⟨clock,depth⟩:=S8 d first J t F
 have Y:k-(B.y:Int)=b+g:=by dsimp [b,g];omega
 change vZ r g (k-(B.y:Int)) p y (max |p| |y|) s ch j at clock
 rw [Y] at clock
 have H:=stage.Jr hn E
 have c:=stage.summary.2.2.2.2.2.2
 have O:st=0∨j=0:=by
  by_cases M:st=0
  ·exact kr M
  ·exact ks (d.XT (c (by omega))).2
 have anchored:0< st+ch→ |a|=10∨ |z|=10:=by
  intro paid
  have on:OnEdge n q:=by
   by_cases P:0< ch
   ·exact d.Kj P
   ·exact (d.XT (c (by omega))).1
  exact Qc (by omega) J.2.2.1 J.2.1 on
 have N:=d.Wm
 have Z:=Pe stage d hn L hr depth geom clock.counts.1
 have legal:Dk e b g r p y a z:=Ll hn J t
 have D:((i+s:Nat):Int)≤e+b+g+st+s:=by
  have cap:=stage.clock.2
  have ok:=stage.summary.2.2.2.1
  change (i:Int)+OMA.BH.vP K≤k+st at cap
  omega
 obtain ⟨lo,hi,paid⟩:=Se scan T U V X hr clock H O N Z anchored legal D
 exact KO (by omega)
  ⟨OE J.1 J.2.2.1 t f,lo,hi,paid⟩
end OMA.B7
namespace OMA.B7
open Bn.AY OMA.S_oeis_a225552
def jQ {P:Ds}(e:z04 (Dd P))
  (c:Oi P)(d:IT P 7 0):
  ∀ n:ℕ,24<n→ ∀ w q b,Start n w q b→
   ∀ k,Win n k w q b→Win n (2*n-3+(n+1)/2-n/6) w q b:=by
 obtain ⟨g,f⟩:=XD c d
 apply WC e
 ·intro n hn a s l p w q b tr i h
  exact g.contact hn tr i h
 ·exact Wa f
end OMA.B7
namespace OMA.B7
open Bn.AY OMA.S_oeis_a225552
theorem z10:
 ∀ n:ℕ,24<n→ ∀ w q b,Start n w q b→
  ∀ k,Win n k w q b→Win n (2*n-3+(n+1)/2-n/6) w q b:=
 jQ bR (Yj (tag:=Q9) (by intros;rfl)) Vt
end OMA.B7

theorem OMA.solution : OMA.R_oeis_a225552_R1.H2 := by
  exact OMA.B7.z10
