import OMAStatements.S_mo_314229
-- Credit: @xiaopengu114-lang
-- MO 314229, tiling squares with oblongs, asked by Bernardo Recamán Santos.
-- Statement by @max-otc. Some footprint lemmas adapt the Apache-2.0
-- R1.H1 proof by RGerhardt-Pressmind, open-math-agents PR 174452.
-- We construct a dyadic scale, fill the two ends with sparse extra tiles,
-- and absorb the middle by switches with pairwise disjoint inventories.
noncomputable section
abbrev mlL:=@mul_le_mul_of_nonneg_left
abbrev mlR:=@mul_le_mul_of_nonneg_right
abbrev mtL:=@mul_lt_mul_of_pos_left
abbrev mtR:=@mul_lt_mul_of_pos_right
abbrev leR:=@le_of_mul_le_mul_right
abbrev leL:=@le_of_mul_le_mul_left
abbrev ltL:=@lt_of_mul_lt_mul_left
abbrev mll:=@mul_le_mul
abbrev mnn:=@mul_nonneg
abbrev mps:=@mul_pos
abbrev plL:=@pow_le_pow_left₀
abbrev plR:=@pow_le_pow_right₀
abbrev pnn:=@pow_nonneg
abbrev snn:=@sq_nonneg
abbrev ltr:=@le_trans
abbrev tlt:=@lt_of_lt_of_le
abbrev ltt:=@lt_of_le_of_lt
abbrev cgA:=@congrArg
abbrev nmL:=@Nat.mul_le_mul_left
abbrev nmR:=@Nat.mul_le_mul_right
abbrev nml:=@Nat.mul_le_mul
abbrev npR:=@Nat.pow_le_pow_right
abbrev npL:=@Nat.pow_le_pow_left
abbrev ntR:=@Nat.mul_lt_mul_of_pos_right
abbrev ntL:=@Nat.mul_lt_mul_of_pos_left
abbrev ngL:=@Nat.gcd_dvd_left
abbrev ngR:=@Nat.gcd_dvd_right
abbrev ndc:=@Nat.div_mul_cancel
abbrev inn:=@Int.natCast_nonneg
abbrev itn:=@Int.toNat_of_nonneg
abbrev ied:=@Int.emod_add_mul_ediv
abbrev ielt:=@Int.emod_lt_of_pos
abbrev ien:=@Int.emod_nonneg
abbrev mBU:=@Finset.mem_biUnion
abbrev mIm:=@Finset.mem_image
abbrev mRg:=@Finset.mem_range
abbrev mFi:=@Finset.mem_filter
abbrev mSi:=@Finset.mem_sigma
abbrev mPr:=@Finset.mem_product
abbrev mIc:=@Finset.mem_Icc
abbrev mUn:=@Finset.mem_union
abbrev mIn:=@Finset.mem_insert
abbrev mSn:=@Finset.mem_singleton
abbrev mSd:=@Finset.mem_sdiff
abbrev dsL:=@Finset.disjoint_left
abbrev dsRin:=@Finset.inr_mem_disjSum
abbrev dsLin:=@Finset.inl_mem_disjSum
abbrev mInM:=@Finset.mem_insert_of_mem
abbrev mInS:=@Finset.mem_insert_self
abbrev cPr:=@Finset.card_product
abbrev cRg:=@Finset.card_range
abbrev cBu:=@Finset.card_biUnion_le
abbrev cLc:=@Finset.card_le_card
abbrev cIm:=@Finset.card_image_le
abbrev sRg:=@Finset.sum_range_succ
abbrev sAdd:=@Finset.sum_add_distrib
abbrev sSub:=@Finset.sum_sub_distrib
abbrev sCg:=@Finset.sum_congr
abbrev sLe:=@Finset.sum_le_sum
abbrev sCt:=@Finset.sum_const
abbrev nEm:=@Finset.not_nonempty_iff_eq_empty
abbrev mFs:=@List.mem_toFinset
abbrev lmM:=@List.mem_map
abbrev Fs:=Finset
abbrev Ns:=Finset ℕ
abbrev Zs:=Finset ℤ

-- An oblong uses the integer cells of its half-open footprint.
namespace Ob
def wd(k:ℕ) (b:Bool):ℕ:=if b then k else k+1
def ht(k:ℕ) (b:Bool):ℕ:=if b then k+1 else k
def TilesAt(s:ℕ) (A:Ns):Prop:=
 0< s∧∃(x y:ℕ->ℕ) (r:ℕ->Bool),
  (∀k∈A,x k+wd k (r k)<=s∧y k+ht k (r k)<=s)∧
  (∀i< s,∀j< s,∃! k,k∈A∧x k<=i∧i< x k+wd k (r k)∧
    y k<=j∧j< y k+ht k (r k))
def cells(x y:ℕ->ℕ) (r:ℕ->Bool) (k:ℕ):Fs (ℕ×ℕ):=
 Finset.Ico (x k) (x k+wd k (r k))×ˢFinset.Ico (y k) (y k+ht k (r k))
lemma mem_cells{x y:ℕ->ℕ} {r:ℕ->Bool} {i j k:ℕ}:
  (i,j)∈cells x y r k↔x k<=i∧i< x k+wd k (r k)∧y k<=j∧j< y k+ht k (r k):=by
 simp[cells,and_assoc]
lemma area_cells(x y:ℕ->ℕ) (r:ℕ->Bool) (k:ℕ):
  (cells x y r k).card=k*(k+1):=by
 cases h:r k<;>simp[cells,wd,ht,h,Nat.mul_comm]
structure Block where
 k:ℕ
 r:Bool
 x:ℕ
 y:ℕ
 d:ℕ
 u:ℕ
 v:ℕ
 deriving Inhabited
def key(t:ℕ) (a:Block):=a.k+a.d*t
def left(t:ℕ) (a:Block):=a.x+a.u*t
def low(t:ℕ) (a:Block):=a.y+a.v*t
abbrev Ahead(a b:Block):Prop:=
 a.k< b.k∧a.d<=b.d∧
 ((a.x+wd a.k a.r<=b.x∧a.u+a.d<=b.u)∨
  (b.x+wd b.k b.r<=a.x∧b.u+b.d<=a.u)∨
  (a.y+ht a.k a.r<=b.y∧a.v+a.d<=b.v)∨
  (b.y+ht b.k b.r<=a.y∧b.v+b.d<=a.v))
def c0(l:List Block):ℕ:=(l.map fun a=>a.k*(a.k+1)).sum
def c1(l:List Block):ℕ:=(l.map fun a=>(2*a.k+1)*a.d).sum
def c2(l:List Block):ℕ:=(l.map fun a=>a.d*a.d).sum
lemma volume(l:List Block) (t:ℕ):
  ((l.map (key t)).map fun k=>k*(k+1)).sum=c0 l+c1 l*t+c2 l*t*t:=by
 induction l with
 | nil=>simp[c0,c1,c2]
 | cons a l ih=>
  simp only[List.map_cons,List.sum_cons,ih]
  simp only[c0,c1,c2,List.map_cons,List.sum_cons,key]
  ring
lemma sep_cases{l:List Block} {a b:Block} (h:l.Pairwise Ahead)
  (ha:a∈l) (hb:b∈l) (ne:a≠b):Ahead a b∨Ahead b a:=by
 induction l with
 | nil=>simp at ha
 | cons c l ih=>
  obtain⟨hl,hr⟩:=List.pairwise_cons.mp h
  rcases List.mem_cons.mp ha with rfl | hx
  ·exact .inl (hl b ((List.mem_cons.mp hb).resolve_left (Ne.symm ne)))
  rcases List.mem_cons.mp hb with rfl | hy
  ·exact .inr (hl a hx)
  ·exact ih hr hx hy
lemma along{a b c u v w:ℕ} (x:a+b<=c) (y:u+v<=w) (t:ℕ):
  (a+u*t)+(b+v*t)<=c+w*t:=by
 have z:=nmR t y
 rw[Nat.add_mul] at z
 omega
lemma wstep(a:Block) (t:ℕ):wd (key t a) a.r=wd a.k a.r+a.d*t:=by
 cases a.r<;>simp[key,wd]
 omega
lemma hstep(a:Block) (t:ℕ):ht (key t a) a.r=ht a.k a.r+a.d*t:=by
 cases a.r<;>simp[key,ht]
 omega
end Ob

-- Signed corner sums certify a grid partition by telescoping.
namespace Pt
def Cell(n p q:ℤ):Prop:=0<=p∧p< n∧0<=q∧q< n
def raw(n p q:ℤ):ℤ:=
 if (p+q)%2=0 then p+n*q else n*n+n*p+n-1-q
def slot(n p q:ℤ):ℤ:=raw n p q/2
def label(n a d p q:ℤ):=a+d*slot n p q
lemma odd_mul(n t:ℤ) (hn:n%2=1):
  n*t=2*((n/2)*t)+t:=by
 have he:n=2*(n/2)+1:=by omega
 calc
  n*t=(2*(n/2)+1)*t:=cgA (·*t) he
  _=_:=by ring
lemma slot_double(n p q:ℤ) (hn:n%2=1):
  2*slot n p q=raw n p q:=by
 have:=odd_mul n p hn
 have:=odd_mul n q hn
 have:=odd_mul n n hn
 unfold slot raw
 split<;>omega
private lemma row_bounds{n p q:ℤ} (hn:0< n) (hc:Cell n p q):
  0<=p+n*q∧p+n*q< n*n:=by
 obtain⟨hp,hpn,hq,hqn⟩:=hc
 have h:=mlL (show q+1<=n by omega) hn.le
 rw[mul_add,mul_one] at h
 have h':=mnn hn.le hq
 omega
private lemma raw_bounds{n p q:ℤ} (hn:0< n) (hc:Cell n p q):
  (if (p+q)%2=0 then 0 else n*n)<=raw n p q∧
  raw n p q<(if (p+q)%2=0 then n*n else 2*(n*n)):=by
 have r:=row_bounds hn hc
 have c:=row_bounds (p:=n-1-q) (q:=p) hn (by unfold Cell at*;omega)
 unfold raw
 split<;>omega
lemma slot_bounds{n p q:ℤ} (hn:0< n) (hc:Cell n p q):
  0<=slot n p q∧slot n p q< n*n:=by
 have h:=raw_bounds hn hc
 have:0< n*n:=mps hn hn
 unfold slot
 split at h<;>omega
private lemma row_inj{n p q x y:ℤ} (hn:0< n)
  (hc:Cell n p q) (hk:Cell n x y)
  (e:p+n*q=x+n*y):p=x∧q=y:=by
 unfold Cell at*
 have qr:q<=y:=by
  by_contra hb
  have h:=mlL (show y+1<=q by omega) hn.le
  rw[mul_add,mul_one] at h
  omega
 have ql:y<=q:=by
  by_contra hb
  have h:=mlL (show q+1<=y by omega) hn.le
  rw[mul_add,mul_one] at h
  omega
 have hq:q=y:=by omega
 subst y
 omega
lemma slot_inj{n p q x y:ℤ} (hn:0< n) (ho:n%2=1)
  (hc:Cell n p q) (hk:Cell n x y)
  (e:slot n p q=slot n x y):p=x∧q=y:=by
 have he:raw n p q=raw n x y:=by
  rw[←slot_double _ _ _ ho,←slot_double n x y ho,e]
 have h:=raw_bounds hn hc
 have k:=raw_bounds hn hk
 by_cases hp:(p+q)%2=0
 ·have hx:(x+y)%2=0:=by split at h<;>split at k<;>omega
  apply row_inj hn hc hk
  simpa[raw,hp,hx] using he
 ·have hx:(x+y)%2≠0:=by split at h<;>split at k<;>omega
  simp only[raw,if_neg hp,if_neg hx] at he
  unfold Cell at hc hk
  have hh:=row_inj (p:=n-1-q) (q:=p) (x:=n-1-y) (y:=x) hn
   (by unfold Cell;omega) (by unfold Cell;omega) (by omega)
  omega
private lemma unrow{n u:ℤ} (hn:0< n) (hu:0<=u) (hu':u< n*n):
  ∃p q,Cell n p q∧p+n*q=u:=by
 exact⟨u%n,u/n,⟨ien _ hn.ne',ielt _ hn,
  Int.ediv_nonneg hu hn.le,Int.ediv_lt_of_lt_mul hn hu'⟩,ied u n⟩
lemma slot_surj{n k:ℤ} (hn:0< n) (ho:n%2=1)
  (hk:0<=k) (hk':k< n*n):
  ∃p q,Cell n p q∧slot n p q=k:=by
 by_cases h:2*k< n*n
 ·obtain⟨p,q,hc,he⟩:=unrow hn (by omega) h
  have hq:=odd_mul n q ho
  have ep:(p+q)%2=0:=by omega
  exact⟨p,q,hc,by simp only[slot,raw,if_pos ep];omega⟩
 ·obtain⟨x,p,hc,he⟩:=unrow (u:=2*k-n*n) hn (by omega) (by omega)
  have hp:=odd_mul n p ho
  have hz:=odd_mul n n ho
  have ep:(p+(n-1-x))%2≠0:=by omega
  refine⟨p,n-1-x,?_,?_⟩
  ·unfold Cell at*
   omega
  ·simp only[slot,raw,if_neg ep]
   omega
lemma progression{n a d:ℤ} (hn:0< n) (ho:n%2=1) (hd:0< d):
  (∀p q,Cell n p q->∃k,0<=k∧k< n*n∧label n a d p q=a+d*k)∧
  (∀k,0<=k->k< n*n->
   ∃! c:ℤ×ℤ,Cell n c.1 c.2∧label n a d c.1 c.2=a+d*k):=by
 constructor
 ·intro p q hc
  exact⟨slot n p q,(slot_bounds hn hc).1,(slot_bounds hn hc).2,rfl⟩
 ·intro k hk hk'
  obtain⟨p,q,hc,he⟩:=slot_surj hn ho hk hk'
  refine⟨(p,q),⟨hc,by simp[label,he]⟩,?_⟩
  rintro⟨x,y⟩ ⟨hx,hy⟩
  have eq:slot n x y=k:=mul_left_cancel₀ hd.ne' (add_left_cancel (a:=a) hy)
  obtain⟨rfl,rfl⟩:=slot_inj hn ho hx hc (eq.trans he.symm)
  rfl
end Pt
namespace Pt
open Finset
structure Rect where
 l:ℤ
 r:ℤ
 b:ℤ
 t:ℤ
abbrev Test:=ℤ->ℤ->ℤ
abbrev Grid:=ℕ->ℕ->ℤ
def mass(F:Test) (z:Rect):=F z.l z.b-F z.r z.b-F z.l z.t+F z.r z.t
def core(x y:Grid) (p q:ℕ):Rect:=
 if (p+q)%2=0 then
  ⟨x p (q+1),x (p+1) q,y p q,y (p+1) (q+1)⟩
 else
  ⟨x p q,x (p+1) (q+1),y (p+1) q,y p (q+1)⟩
def hEdge(x y:Grid) (F:Test) (p q:ℕ):=
 if (p+q)%2=0 then -F (x (p+1) q) (y p q)
 else F (x p q) (y (p+1) q)
def vEdge(x y:Grid) (F:Test) (p q:ℕ):=
 if (p+q)%2=0 then F (x p (q+1)) (y p q)
 else -F (x p q) (y p (q+1))
lemma one_core(x y:Grid) (F:Test) (p q:ℕ):
  mass F (core x y p q)=
   (hEdge x y F p q-hEdge x y F p (q+1))+
   (vEdge x y F p q-vEdge x y F (p+1) q):=by
 unfold hEdge vEdge core
 by_cases h:(p+q)%2=0
 ·rw[if_pos h,if_pos h,if_neg (by omega),if_pos h,if_neg (by omega)]
  unfold mass
  dsimp
  ring
 ·rw[if_neg h,if_neg h,if_pos (by omega),if_neg h,if_pos (by omega)]
  unfold mass
  dsimp
  ring
lemma core_corners(x y:Grid) (F:Test) (n:ℕ):
  (∑p∈range n,∑q∈range n,mass F (core x y p q))=
   (∑p∈range n,hEdge x y F p 0)-(∑p∈range n,hEdge x y F p n)+
   ((∑q∈range n,vEdge x y F 0 q)-(∑q∈range n,vEdge x y F n q)):=by
 simp only[one_core,sAdd]
 rw[sum_comm (f:=fun p q=>vEdge x y F p q-vEdge x y F (p+1) q)]
 have hv(q:ℕ):(∑p∈range n,(vEdge x y F p q-vEdge x y F (p+1) q))=
   vEdge x y F 0 q-vEdge x y F n q:=
  sum_range_sub' (fun p=>vEdge x y F p q) n
 have hh(p:ℕ):(∑q∈range n,(hEdge x y F p q-hEdge x y F p (q+1)))=
   hEdge x y F p 0-hEdge x y F p n:=
  sum_range_sub' (hEdge x y F p) n
 simp only[hh,hv]
 rw[sSub,sSub]
private lemma alternate(u:ℕ->ℤ) (t:ℕ):
  (∑p∈range (2*t+1),u p)=
  (∑i∈range (t+1),u (2*i))+(∑i∈range t,u (2*i+1)):=by
 induction t with
 | zero=>simp
 | succ t ih=>
  rw[show 2*(t+1)+1=2*t+1+1+1 by omega,sRg,sRg,ih,
   sRg (fun i=>u (2*i)) (t+1),sRg (fun i=>u (2*i+1)) t,
   show 2*(t+1)=2*t+1+1 by omega]
  ring
private lemma split_line(t:ℕ) (g h:ℕ->ℤ) {u:ℕ->ℤ}
  (he:∀i≤ t,u (2*i)=g i) (ho:∀i< t,u (2*i+1)=h i):
  (∑p∈range (2*t+1),u p)=
  (∑i∈range (t+1),g i)+(∑i∈range t,h i):=by
 rw[alternate]
 exact congrArg₂ (·+·)
  (sCg rfl (fun i hi=>he i (Nat.le_of_lt_succ (mRg.mp hi))))
  (sCg rfl (fun i hi=>ho i (mRg.mp hi)))
def start(L:ℤ) (f:ℕ->ℤ):ℕ->ℤ
 | 0=>L
 | i+1=>f i
def stop(t:ℕ) (R:ℤ) (f:ℕ->ℤ) (i:ℕ):=
 if i<=t then f i else R
private lemma front(t:ℕ) (F:Test) (U V:ℕ->ℤ) (C:ℤ):
  (∑i∈range (t+1),mass F ⟨U i,U (i+1),C,V i⟩)+
  ((∑i∈range (t+1),-F (U (i+1)) (V i))+
   (∑i∈range t,F (U (i+1)) (V (i+1))))=
  F (U 0) C-F (U (t+1)) C-F (U 0) (V 0):=by
 have a:=sum_range_sub' (fun i=>F (U i) C) (t+1)
 have b:=sum_range_succ' (fun i=>F (U i) (V i)) t
 simp only[mass,sSub,sAdd,sum_neg_distrib] at*
 omega
private lemma back(t:ℕ) (F:Test) (U V:ℕ->ℤ) (C:ℤ):
  (∑i∈range (t+1),mass F ⟨U i,U (i+1),V i,C⟩) -
  ((∑i∈range (t+1),F (U i) (V i))+
   (∑i∈range t,-F (U (i+1)) (V i)))=
  F (U (t+1)) C-F (U 0) C-F (U (t+1)) (V t):=by
 have a:=sum_range_sub' (fun i=>F (U i) C) (t+1)
 have b:=sRg (fun i=>F (U (i+1)) (V i)) t
 simp only[mass,sSub,sAdd,sum_neg_distrib] at*
 omega
def botU(x:Grid) (o:Rect):=start o.l (fun i=>x (2*i+1) 0)
def topU(x:Grid) (o:Rect) (t:ℕ):=stop t o.r (fun i=>x (2*i) (2*t+1))
def leftU(y:Grid) (o:Rect) (t:ℕ):=stop t o.t (fun i=>y 0 (2*i))
def rightU(y:Grid) (o:Rect) (t:ℕ):=start o.b (fun i=>y (2*t+1) (2*i+1))
def botBar(x y:Grid) (o:Rect) (i:ℕ):Rect:=
 ⟨botU x o i,botU x o (i+1),o.b,y (2*i) 0⟩
def topBar(x y:Grid) (o:Rect) (t i:ℕ):Rect:=
 ⟨topU x o t i,topU x o t (i+1),y (2*i+1) (2*t+1),o.t⟩
def leftBar(x y:Grid) (o:Rect) (t i:ℕ):Rect:=
 ⟨o.l,x 0 (2*i+1),leftU y o t i,leftU y o t (i+1)⟩
def rightBar(x y:Grid) (o:Rect) (t i:ℕ):Rect:=
 ⟨x (2*t+1) (2*i),o.r,rightU y o t i,rightU y o t (i+1)⟩
lemma bot_corners(x y:Grid) (o:Rect) (F:Test) (t:ℕ):
  (∑i∈range (t+1),mass F (botBar x y o i))+
  (∑p∈range (2*t+1),hEdge x y F p 0)=
  F o.l o.b-F (x (2*t+1) 0) o.b-F o.l (y 0 0):=by
 let U:=botU x o
 let V:=fun i=>y (2*i) 0
 have eq:=split_line t (u:=fun p=>hEdge x y F p 0)
  (fun i=>-F (U (i+1)) (V i)) (fun i=>F (U (i+1)) (V (i+1)))
  (by intro i hi;rw[hEdge,if_pos (by omega)];rfl)
  (by intro i hi;rw[hEdge,if_neg (by omega),show 2*i+1+1=2*(i+1) by omega];rfl)
 rw[eq]
 exact front t F U V o.b
lemma top_corners(x y:Grid) (o:Rect) (F:Test) (t:ℕ):
  (∑i∈range (t+1),mass F (topBar x y o t i)) -
  (∑p∈range (2*t+1),hEdge x y F p (2*t+1))=
  F o.r o.t-F (x 0 (2*t+1)) o.t-F o.r (y (2*t+1) (2*t+1)):=by
 let U:=topU x o t
 let V:=fun i=>y (2*i+1) (2*t+1)
 have eq:=split_line t (u:=fun p=>hEdge x y F p (2*t+1))
  (fun i=>F (U i) (V i)) (fun i=>-F (U (i+1)) (V i))
  (by intro i hi;rw[hEdge,if_neg (by omega)];simp[U,V,topU,stop,hi])
  (by intro i hi;rw[hEdge,if_pos (by omega),show 2*i+1+1=2*(i+1) by omega];simp only[U,V,topU,stop,if_pos (show i+1<=t by omega)])
 rw[eq]
 have h:=back t F U V o.t
 rw[show U (t+1)=o.r by simp[U,topU,stop],
   show U 0=x 0 (2*t+1) by simp[U,topU,stop]] at h
 exact h
private def swapTest(F:Test):Test:=fun u v=>-F v u
private lemma swap_mass(F:Test) (u v s t:ℤ):
  mass (swapTest F) ⟨s,t,v,u⟩=mass F ⟨u,v,s,t⟩:=by
 simp only[mass,swapTest]
 ring
lemma left_corners(x y:Grid) (o:Rect) (F:Test) (t:ℕ):
  (∑i∈range (t+1),mass F (leftBar x y o t i))+
  (∑q∈range (2*t+1),vEdge x y F 0 q)=
  F o.l (y 0 0)-F o.l o.t+F (x 0 (2*t+1)) o.t:=by
 let U:=leftU y o t
 let V:=fun i=>x 0 (2*i+1)
 have eq:=split_line t (u:=fun q=>vEdge x y F 0 q)
  (fun i=>F (V i) (U i)) (fun i=>-F (V i) (U (i+1)))
  (by intro i hi;rw[vEdge,if_pos (by omega)];simp[U,V,leftU,stop,hi])
  (by intro i hi;rw[vEdge,if_neg (by omega),show 2*i+1+1=2*(i+1) by omega];simp only[U,V,leftU,stop,if_pos (show i+1<=t by omega)])
 rw[eq]
 have h:=back t (swapTest F) U V o.l
 rw[show U (t+1)=o.t by simp[U,leftU,stop],
   show U 0=y 0 0 by simp[U,leftU,stop]] at h
 simp only[swap_mass] at h
 simp only[leftBar,U,V,swapTest,sum_neg_distrib] at*
 omega
lemma right_corners(x y:Grid) (o:Rect) (F:Test) (t:ℕ):
  (∑i∈range (t+1),mass F (rightBar x y o t i)) -
  (∑q∈range (2*t+1),vEdge x y F (2*t+1) q)=
  F (x (2*t+1) 0) o.b-F o.r o.b+F o.r (y (2*t+1) (2*t+1)):=by
 let U:=rightU y o t
 let V:=fun i=>x (2*t+1) (2*i)
 have eq:=split_line t (u:=fun q=>vEdge x y F (2*t+1) q)
  (fun i=>-F (V i) (U (i+1))) (fun i=>F (V (i+1)) (U (i+1)))
  (by intro i hi;rw[vEdge,if_neg (by omega)];rfl)
  (by intro i hi;rw[vEdge,if_pos (by omega),show 2*i+1+1=2*(i+1) by omega];rfl)
 rw[eq]
 have h:=front t (swapTest F) U V o.r
 rw[show U (t+1)=y (2*t+1) (2*t+1) by rfl,show U 0=o.b by rfl] at h
 simp only[swap_mass] at h
 simp only[rightBar,U,V,swapTest,sum_neg_distrib,mul_zero] at*
 omega
lemma corners(x y:Grid) (o:Rect) (F:Test) (t:ℕ):
  (∑p∈range (2*t+1),∑q∈range (2*t+1),mass F (core x y p q))+
  (∑i∈range (t+1),mass F (botBar x y o i))+
  (∑i∈range (t+1),mass F (topBar x y o t i))+
  (∑i∈range (t+1),mass F (leftBar x y o t i))+
  (∑i∈range (t+1),mass F (rightBar x y o t i))=mass F o:=by
 rw[core_corners]
 have h1:=bot_corners x y o F t
 have h2:=top_corners x y o F t
 have h3:=left_corners x y o F t
 have h4:=right_corners x y o F t
 conv_rhs=>unfold mass
 omega
end Pt
namespace Pt
open Finset
abbrev Index:=(ℕ×ℕ)⊕ℕ⊕ℕ⊕ℕ⊕ℕ
def indices(t:ℕ):Fs Index:=
 let row:=range (t+1)
 (range (2*t+1)×ˢrange (2*t+1)).disjSum
  (row.disjSum (row.disjSum (row.disjSum row)))
def part(x y:Grid) (o:Rect) (t:ℕ):Index->Rect
 | .inl c=>core x y c.1 c.2
 | .inr (.inl i)=>botBar x y o i
 | .inr (.inr (.inl i))=>topBar x y o t i
 | .inr (.inr (.inr (.inl i)))=>leftBar x y o t i
 | .inr (.inr (.inr (.inr i)))=>rightBar x y o t i
lemma corner_test(x y:Grid) (o:Rect) (t:ℕ) (F:Test):
  (∑i∈indices t,mass F (part x y o t i))=mass F o:=by
 simp only[indices,sum_disjSum,sum_product,part]
 linear_combination corners x y o F t
def Rect.Proper(r:Rect):Prop:=r.l< r.r∧r.b< r.t
abbrev Rect.Hit(r:Rect) (u v:ℤ):=r.l<=u∧u< r.r∧r.b<=v∧v< r.t
def Rect.Inside(r o:Rect):Prop:=
 o.l<=r.l∧r.r<=o.r∧o.b<=r.b∧r.t<=o.t
def prefixTest(u v:ℤ):Test:=fun x y=>if x<=u∧y<=v then 1 else 0
lemma prefix_mass(r:Rect) (hr:r.Proper) (u v:ℤ):
  mass (prefixTest u v) r=if r.Hit u v then 1 else 0:=by
 unfold Rect.Proper at hr
 unfold mass prefixTest Rect.Hit
 split_ifs<;>omega
def Tiling{ι:Type} (s:Fs ι) (z:ι->Rect) (o:Rect):Prop:=
 (∀i∈s,(z i).Proper∧(z i).Inside o)∧
 (∀u v,o.Hit u v->∃! i,i∈s∧(z i).Hit u v)
lemma byCuts{ι:Type} (s:Fs ι) (z:ι->Rect) (o:Rect)
  (ho:o.Proper) (hp:∀i∈s,(z i).Proper)
  (he:∀F:Test,(∑i∈s,mass F (z i))=mass F o):
  Tiling s z o:=by
 classical
 have count(u v:ℤ):
   (s.filter fun i=>(z i).Hit u v).card=if o.Hit u v then 1 else 0:=by
  have h:(∑i∈s,if (z i).Hit u v then(1:ℤ) else 0)=
    if o.Hit u v then 1 else 0:=by
   calc
    _=∑i∈s,mass (prefixTest u v) (z i):=
     sCg rfl fun i hi=>(prefix_mass _ (hp i hi) u v).symm
    _=_:=(he (prefixTest u v)).trans (prefix_mass _ ho u v)
  rw[sum_boole] at h
  split_ifs at*<;>omega
 constructor
 ·intro i hi
  have inside(u v:ℤ) (hit:(z i).Hit u v):o.Hit u v:=by
   have pos:=card_pos.mpr (show(s.filter fun j=>(z j).Hit u v).Nonempty
    from⟨i,mFi.mpr ⟨hi,hit⟩⟩)
   rw[count] at pos
   split at pos
   ·assumption
   ·omega
  have h:=hp i hi
  refine⟨h,?_⟩
  unfold Rect.Proper at h
  have hl:=inside (z i).l (z i).b (by unfold Rect.Hit;omega)
  have hr:=inside ((z i).r-1) ((z i).t-1) (by unfold Rect.Hit;omega)
  unfold Rect.Hit at hl hr
  unfold Rect.Inside
  omega
 ·intro u v ho'
  have h:=count u v
  rw[if_pos ho',card_eq_one_iff_existsUnique] at h
  simpa only[mFi] using h
lemma patch_tiling(x y:Grid) (o:Rect) (t:ℕ) (ho:o.Proper)
  (hp:∀i∈indices t,(part x y o t i).Proper):
  Tiling (indices t) (part x y o t) o:=
 byCuts _ _ _ ho hp (corner_test x y o t)
end Pt
namespace Mo
open Finset Ob Pt
def frame(w h:ℕ):Rect:=⟨0,w,0,h⟩
def shape(k:ℕ) (z:Rect):Prop:=
 ∃b:Bool,z.r-z.l=(wd k b:ℤ)∧z.t-z.b=(ht k b:ℤ)
def Pck(A:Ns) (o:Rect):Prop:=
 ∃z:ℕ->Rect,Tiling A z o∧∀k∈A,shape k (z k)
variable{A:Ns} {o:Rect}
lemma Pck.square{s:ℕ} (h:Pck A (frame s s)) (hs:0< s):
  TilesAt s A:=by
 classical
 obtain⟨z,⟨bound,hit⟩,sh⟩:=h
 let r:=fun k=>if hk:k∈A then Classical.choose (sh k hk) else false
 have rules(k:ℕ) (hk:k∈A):
   (z k).l=((z k).l.toNat:ℤ)∧(z k).b=((z k).b.toNat:ℤ)∧
   (z k).r=(z k).l+(wd k (r k):ℤ)∧
   (z k).t=(z k).b+(ht k (r k):ℤ)∧
   (z k).r<=s∧(z k).t<=s:=by
  have e:=(bound k hk).2
  simp only[Rect.Inside,frame] at e
  have u:=Classical.choose_spec (sh k hk)
  simp only[r,dif_pos hk]
  omega
 refine⟨hs,fun k=>(z k).l.toNat,fun k=>(z k).b.toNat,r,?_,?_⟩
 ·intro k hk
  have:=rules k hk
  dsimp only
  omega
 ·intro i hi j hj
  obtain⟨k,⟨hk,ha⟩,hu⟩:=hit (i:ℤ) (j:ℤ) (by simp[Rect.Hit,frame,hi,hj])
  have:=rules k hk
  unfold Rect.Hit at ha
  dsimp only
  refine⟨k,⟨hk,by omega⟩,?_⟩
  rintro m ⟨hm,e⟩
  have:=rules m hm
  apply hu m
  exact⟨hm,by unfold Rect.Hit;omega⟩
lemma glue{ι:Type} {s:Fs ι} {c:ι->Rect} {G:ι->Ns}
  (parts:Tiling s c o) (packed:∀i∈s,Pck (G i) (c i))
  (disj:(s:Set ι).PairwiseDisjoint G):Pck (s.biUnion G) o:=by
 classical
 let v:=fun i=>if hi:i∈s then Classical.choose (packed i hi)
          else fun _=>o
 have spec(i) (hi:i∈s):
   Tiling (G i) (v i) (c i)∧∀k∈G i,shape k (v i k):=by
  simp only[v,dif_pos hi]
  exact Classical.choose_spec (packed i hi)
 have unique(i) (hi:i∈s) (j) (hj:j∈s) (k)
   (ki:k∈G i) (kj:k∈G j):i=j:=by
  by_contra h
  exact dsL.mp (disj hi hj h) ki kj
 let z:=fun k=>if hk:k∈s.biUnion G then
   v (Classical.choose (mBU.mp hk)) k else o
 have owner(i) (hi:i∈s) (k) (hk:k∈G i):z k=v i k:=by
  have h:=mBU.mpr (show ∃j∈s,k∈G j from⟨i,hi,hk⟩)
  have t:=Classical.choose_spec (mBU.mp h)
  simp only[z,dif_pos h,unique _ t.1 i hi k t.2 hk]
 refine⟨z,⟨?_,?_⟩,?_⟩
 ·intro k hk
  obtain⟨i,hi,ki⟩:=mBU.mp hk
  rw[owner i hi k ki]
  have H:=(spec i hi).1.1 k ki
  have J:=(parts.1 i hi).2
  refine⟨H.1,?_⟩
  unfold Rect.Inside at*
  omega
 ·intro x y xy
  obtain⟨i,⟨hi,hxy⟩,u⟩:=parts.2 x y xy
  obtain⟨k,⟨ki,kxy⟩,uk⟩:=(spec i hi).1.2 x y hxy
  refine⟨k,⟨mBU.mpr ⟨i,hi,ki⟩,by rw[owner i hi k ki];exact kxy⟩,?_⟩
  rintro m ⟨hm,mt⟩
  obtain⟨j,hj,mj⟩:=mBU.mp hm
  rw[owner j hj m mj] at mt
  have sub:=((spec j hj).1.1 m mj).2
  have q:(c j).Hit x y:=by
   unfold Rect.Hit at*
   unfold Rect.Inside at sub
   omega
  have e:=u j ⟨hj,q⟩
  subst j
  exact uk m ⟨mj,mt⟩
 ·intro k hk
  obtain⟨i,hi,ki⟩:=mBU.mp hk
  rw[owner i hi k ki]
  exact(spec i hi).2 k ki
def shift(x y:ℤ) (z:Rect):Rect:=⟨x+z.l,x+z.r,y+z.b,y+z.t⟩
def turn(z:Rect):Rect:=⟨z.b,z.t,z.l,z.r⟩
lemma shiftTiling{ι:Type} {s:Fs ι} {c:ι->Rect}
  (h:Tiling s c o) (x y:ℤ):
  Tiling s (fun k=>shift x y (c k)) (shift x y o):=by
 constructor
 ·intro i hi
  have a:=h.1 i hi
  simp only[Rect.Proper,Rect.Inside,shift] at*
  omega
 ·intro u v hv
  have a:∀z,(shift x y z).Hit u v↔z.Hit (u-x) (v-y):=by
   intro z
   simp only[Rect.Hit,shift]
   omega
  simp only[a]
  exact h.2 _ _ ((a o).mp hv)
lemma turnTiling{ι:Type} {s:Fs ι} {c:ι->Rect} (h:Tiling s c o):
  Tiling s (fun k=>turn (c k)) (turn o):=by
 constructor
 ·intro i hi
  have a:=h.1 i hi
  simp only[Rect.Proper,Rect.Inside,turn] at*
  omega
 ·intro u v hv
  have a:∀z,(turn z).Hit u v↔z.Hit v u:=by
   intro z
   simp only[Rect.Hit,turn]
   omega
  simp only[a]
  exact h.2 _ _ ((a o).mp hv)
lemma Pck.move(h:Pck A o) (x y:ℤ):Pck A (shift x y o):=by
 obtain⟨z,hz,sh⟩:=h
 refine⟨_,shiftTiling hz x y,?_⟩
 intro i hi
 obtain⟨b,bw,bh⟩:=sh i hi
 exact⟨b,by simp only[shift];omega⟩
lemma Pck.transpose(h:Pck A o):Pck A (turn o):=by
 obtain⟨z,hz,sh⟩:=h
 refine⟨_,turnTiling hz,?_⟩
 intro i hi
 obtain⟨b,bw,bh⟩:=sh i hi
 exact⟨!b,by cases b<;>simp[wd,ht,turn] at*<;>omega⟩
end Mo
namespace Asm
open Finset Ob
abbrev Lbl:=Ns
abbrev Family:=Fs Lbl
def vol(k:ℕ):=k*(k+1)
def area(s:Lbl):=∑k∈s,vol k
def tiles(s:Lbl):=∃l:ℕ,TilesAt l s
def Part(R:Lbl->Prop) (s:Lbl) (P:Family):Prop:=
 (∀A∈P,A.Nonempty∧R A)∧
 P.biUnion id=s∧
 (P:Set Lbl).PairwiseDisjoint id
def Can(c:ℕ) (s:Lbl):Prop:=
 ∃P:Family,c<=P.card∧Part tiles s P
variable{R:Lbl->Prop} {s t:Lbl} {P Q:Family}
lemma Part.sub(p:Part R s P) {A:Lbl} (ha:A∈P):A⊆s:=by
 intro x hx
 rw[←p.2.1]
 exact mBU.mpr ⟨A,ha,hx⟩
lemma Part.exactly(p:Part R s P) (x:ℕ) (hx:x∈s):
  ∃! A,A∈P∧x∈A:=by
 rw[←p.2.1] at hx
 obtain⟨A,hA,hx⟩:=mBU.mp hx
 refine⟨A,⟨hA,hx⟩,?_⟩
 rintro B ⟨hB,hbx⟩
 exact pairwiseDisjoint_iff.mp p.2.2 hB hA ⟨x,mem_inter.mpr ⟨hbx,hx⟩⟩
lemma Part.sep(p:Part R s P) (q:Part R t Q) (d:Disjoint s t):
  Disjoint P Q:=by
 apply dsL.mpr
 intro A hp hq
 obtain⟨x,hx⟩:=(p.1 _ hp).1
 exact dsL.mp d (p.sub hp hx) (q.sub hq hx)
lemma Part.join(p:Part R s P) (q:Part R t Q) (d:Disjoint s t):
  Part R (s∪t) (P∪Q):=by
 refine⟨?_,?_,?_⟩
 ·intro A ha
  exact(mUn.mp ha).elim (p.1 A) (q.1 A)
 ·ext x
  rw[mBU,mUn,←p.2.1,←q.2.1,mBU,mBU]
  simp only[mUn]
  constructor
  ·rintro⟨a,ha,h⟩
   rcases ha with ha|ha
   ·exact .inl ⟨a,ha,h⟩
   ·exact .inr ⟨a,ha,h⟩
  ·rintro(⟨a,ha,h⟩|⟨a,ha,h⟩)
   ·exact⟨a,.inl ha,h⟩
   ·exact⟨a,.inr ha,h⟩
 ·apply pairwiseDisjoint_iff.mpr
  rintro A hA B hB ⟨x,hx⟩
  obtain⟨ha,hb⟩:=mem_inter.mp hx
  rcases mUn.mp hA with hp|hq<;>rcases mUn.mp hB with hp'|hq'
  ·exact pairwiseDisjoint_iff.mp p.2.2 hp hp' ⟨x,hx⟩
  ·exact(dsL.mp d (p.sub hp ha) (q.sub hq' hb)).elim
  ·exact(dsL.mp d (p.sub hp' hb) (q.sub hq ha)).elim
  ·exact pairwiseDisjoint_iff.mp q.2.2 hq hq' ⟨x,hx⟩
lemma emptyPart(R:Lbl->Prop):Part R ∅ ∅:=by
 simp[Part]
lemma unitPart(hs:s.Nonempty) (hr:R s):Part R s {s}:=by
 simp[Part,hs,hr]
lemma Can.join{c d:ℕ} (p:Can c s) (q:Can d t) (e:Disjoint s t):
  Can (c+d) (s∪t):=by
 obtain⟨P,hP,hp⟩:=p
 obtain⟨Q,hQ,hq⟩:=q
 refine⟨P∪Q,?_,hp.join hq e⟩
 rw[card_union_of_disjoint (hp.sep hq e)]
 exact Nat.add_le_add hP hQ
lemma many{ι:Type*} (I:Fs ι) (f:ι->Lbl)
  (d:(I:Set ι).PairwiseDisjoint f) (p:∀i∈I,Can 0 (f i)):
  Can 0 (I.biUnion f):=by
 classical
 induction I using Finset.induction_on with
 | empty=>exact⟨∅,Nat.zero_le _,by simpa using emptyPart tiles⟩
 | @insert i I hi ih=>
  have di:∀j∈I,Disjoint (f i) (f j):=by
   intro j hj
   exact d (mInS _ _) (mInM hj) (by rintro rfl;exact hi hj)
  have d':(I:Set ι).PairwiseDisjoint f:=by
   intro j hj k hk ne
   exact d (mInM hj) (mInM hk) ne
  rw[biUnion_insert]
  exact(p i (mInS _ _)).join
   (ih d' (fun j hj=>p j (mInM hj)))
   ((disjoint_biUnion_right _ _ _).mpr di)
lemma vol_mod(k:ℕ):
  vol k%4=if k%4=0∨k%4=3 then 0 else 2:=by
 unfold vol
 rw[Nat.mul_mod,Nat.add_mod k 1]
 have bound:=Nat.mod_lt k (by decide:0<4)
 interval_cases k%4<;>decide
lemma area_union(d:Disjoint s t):area (s∪t)=area s+area t:=
 sum_union d
lemma area_insert{k:ℕ} (e:k∉s):area (insert k s)=vol k+area s:=
 sum_insert e
lemma area_even(s:Lbl):area s%2=0:=by
 induction s using Finset.induction_on with
 | empty=>simp[area]
 | @insert k s hk ih=>
  rw[area_insert hk]
  have e:=vol_mod k
  split at e<;>omega
lemma area_eq_square{L:ℕ} (h:TilesAt L s):area s=L*L:=by
 obtain⟨_,x,y,r,bd,unique⟩:=h
 let board:=Finset.range L×ˢFinset.range L
 have bound(k) (hk:k∈s) {i j:ℕ} (m:(i,j)∈cells x y r k):i< L∧j< L:=by
  have:=mem_cells.mp m
  have:=bd k hk
  omega
 have dis:(s:Set ℕ).PairwiseDisjoint (cells x y r):=by
  intro k hk l hl ne
  apply dsL.mpr
  rintro⟨i,j⟩ hu hv
  obtain⟨hi,hj⟩:=bound k hk hu
  exact ne ((unique i hi j hj).unique ⟨hk,mem_cells.mp hu⟩ ⟨hl,mem_cells.mp hv⟩)
 have all:s.biUnion (cells x y r)=board:=by
  ext⟨i,j⟩
  constructor
  ·intro hv
   obtain⟨k,hk,hm⟩:=mBU.mp hv
   simpa[board] using bound k hk hm
  ·intro hv
   have ij:i< L∧j< L:=by simpa[board] using hv
   obtain⟨k,⟨hk,hm⟩,_⟩:=unique i ij.1 j ij.2
   exact mBU.mpr ⟨k,hk,mem_cells.mpr hm⟩
 have n:=cgA Finset.card all
 rw[card_biUnion dis] at n
 simpa[board,cPr,area_cells,area,vol] using n
lemma tiles_four(p:tiles s):4∣area s:=by
 obtain⟨L,hL⟩:=p
 have a:=area_even s
 rw[area_eq_square hL,Nat.mul_mod] at a
 have e:L%2=0:=by
  have d:L%2=0∨L%2=1:=by omega
  rcases d with h|h
  ·exact h
  ·rw[h] at a
   contradiction
 obtain⟨k,hk⟩:=Nat.dvd_of_mod_eq_zero e
 rw[area_eq_square hL,hk]
 exact⟨k*k,by ring⟩
lemma Can.four{c:ℕ} (p:Can c s):4∣area s:=by
 obtain⟨P,_,p⟩:=p
 rw[←p.2.1]
 unfold area
 rw[sum_biUnion p.2.2]
 have aux:∀T:Family,(∀A∈T,tiles A)->4∣∑A∈T,area A:=by
  intro T
  induction T using Finset.induction_on with
  | empty=>simp
  | @insert x T hx ih=>
   intro a
   rw[sum_insert hx]
   have l:=tiles_four (a x (mInS _ _))
   have r:=ih (fun i hi=>a i (mInM hi))
   omega
 exact aux P (fun i hi=>(p.1 i hi).2)
lemma prefix_area(N:ℕ):3*area (Icc 1 N)=N*(N+1)*(N+2):=by
 unfold area vol
 induction N with
 | zero=>simp
 | succ N ih=>
  rw[sum_Icc_succ_top (by omega:1<=N+1),Nat.mul_add,ih]
  ring
lemma prefix_four(N:ℕ):4∣area (Icc 1 N)↔N%4≠1:=by
 have h:N*(N+1)*(N+2)%4=(if N%4=1 then 2 else 0):=by
  rw[Nat.mul_mod,Nat.mul_mod N,Nat.add_mod N 1,Nat.add_mod N 2]
  have bound:=Nat.mod_lt N (by decide:0<4)
  interval_cases N%4<;>decide
 rw[←prefix_area] at h
 split at h<;>omega
end Asm
namespace Sy
open Asm Finset Mo Pt
def ink(o:Rect):Test->ℤ:=fun F=>mass F o
def Draw(S:Lbl) (f:Test->ℤ):Prop:=
 ∃z:ℕ->Rect,(∀k∈S,(z k).Proper∧shape k (z k))∧
  ∀u v:ℤ,(∑k∈S,ink (z k) (prefixTest u v))=f (prefixTest u v)
variable{S T:Lbl} {o:Rect} {f g:Test->ℤ}
lemma Draw.place(h:Pck S o) (ho:o.Proper):Draw S (ink o):=by
 obtain⟨z,⟨inside,tiles⟩,sh⟩:=h
 refine⟨z,fun k hk=>⟨(inside k hk).1,sh k hk⟩,?_⟩
 intro u v
 simp only[ink,prefix_mass _ ho]
 by_cases a:o.Hit u v
 ·obtain⟨k,⟨hk,hv⟩,uniq⟩:=tiles u v a
  rw[if_pos a,sum_eq_single_of_mem k hk]
  ·exact(prefix_mass _ (inside k hk).1 u v).trans (if_pos hv)
  ·intro j hj ne
   rw[prefix_mass _ (inside j hj).1,if_neg]
   exact fun h=>ne (uniq j ⟨hj,h⟩)
 ·rw[if_neg a]
  apply sum_eq_zero
  intro k hk
  obtain⟨p,b⟩:=inside k hk
  rw[prefix_mass _ p,if_neg]
  unfold Rect.Inside at b
  unfold Rect.Hit at a ⊢
  omega
lemma Draw.add(h:Draw S f) (j:Draw T g) (d:Disjoint S T):
  Draw (S∪T) (f+g):=by
 obtain⟨x,hx,ex⟩:=h
 obtain⟨y,hy,ey⟩:=j
 let z:=fun i=>if i∈S then x i else y i
 have hl(i) (hi:i∈S):z i=x i:=if_pos hi
 have hr(i) (hi:i∈T):z i=y i:=
  if_neg (fun hs=>dsL.mp d hs hi)
 refine⟨z,?_,?_⟩
 ·intro k hk
  rcases mUn.mp hk with h|h
  ·rw[hl k h];exact hx k h
  ·rw[hr k h];exact hy k h
 ·intro u v
  rw[sum_union d,Pi.add_apply,←ex u v,←ey u v]
  congr 1
  ·exact sCg rfl fun i hi=>by rw[hl i hi]
  ·exact sCg rfl fun i hi=>by rw[hr i hi]
lemma Draw.pack(h:Draw S (ink o)) (ho:o.Proper):Pck S o:=by
 obtain⟨z,p,he⟩:=h
 refine⟨z,⟨?_,?_⟩,fun k hk=>(p k hk).2⟩
 ·have count (u v:ℤ):
    (S.filter fun i=>(z i).Hit u v).card=if o.Hit u v then 1 else 0:=by
   have h:(∑i∈S,if (z i).Hit u v then(1:ℤ) else 0)=
     if o.Hit u v then 1 else 0:=by
    calc
     _=∑i∈S,mass (prefixTest u v) (z i):=
      sCg rfl fun i hi=>(prefix_mass _ (p i hi).1 u v).symm
     _=_:=(he u v).trans (prefix_mass _ ho u v)
   rw[sum_boole] at h
   split_ifs at*<;>omega
  intro i hi
  have inside(u v:ℤ) (hit:(z i).Hit u v):o.Hit u v:=by
   have pos:=card_pos.mpr (show(S.filter fun j=>(z j).Hit u v).Nonempty
    from⟨i,mFi.mpr ⟨hi,hit⟩⟩)
   rw[count] at pos
   split at pos
   ·assumption
   ·omega
  have hp:=(p i hi).1
  refine⟨hp,?_⟩
  unfold Rect.Proper at hp
  have hl:=inside (z i).l (z i).b (by unfold Rect.Hit;omega)
  have hr:=inside ((z i).r-1) ((z i).t-1) (by unfold Rect.Hit;omega)
  unfold Rect.Hit at hl hr
  unfold Rect.Inside
  omega
 ·intro u v huv
  have h:(∑i∈S,if (z i).Hit u v then(1:ℤ) else 0)=1:=by
   calc
    _=∑i∈S,mass (prefixTest u v) (z i):=
     sCg rfl fun i hi=>(prefix_mass _ (p i hi).1 u v).symm
    _=_:=(he u v).trans ((prefix_mass _ ho u v).trans (if_pos huv))
  rw[sum_boole] at h
  have one:(S.filter fun i=>(z i).Hit u v).card=1:=by omega
  simpa only[mFi] using card_eq_one_iff_existsUnique.mp one
lemma Draw.finish{x:ℤ} (h:Draw S (ink ⟨0,x,0,x⟩)) (hx:0< x):
  Can 0 S:=by
 have q:Pck S (frame x.toNat x.toNat):=by
  simp only[frame,itn hx.le]
  exact h.pack ⟨hx,hx⟩
 have t:=q.square (by omega)
 obtain⟨z,hit,_⟩:=q
 obtain⟨k,⟨hk,_⟩,_⟩:=hit.2 0 0 (by simp only[Rect.Hit,frame];omega)
 exact⟨{S},Nat.zero_le _,unitPart ⟨k,hk⟩ ⟨_,t⟩⟩
end Sy
namespace Sy
open Asm Finset
inductive Alloc{α:Type} (F:α->Lbl->Prop):Multiset α->Lbl->Prop
 | empty:Alloc F 0 ∅
 | add {a:α} {l:Multiset α} {X Y:Lbl}:
   F a X->Alloc F l Y->Disjoint X Y->Alloc F (a::ₘ l) (X∪Y)
namespace Alloc
variable{α:Type} {F:α->Lbl->Prop} {a:α} {l t:Multiset α}
  {S X Y:Lbl}
lemma pull(h:Alloc F l S) (ha:a∈l):
  ∃m U V,l=a::ₘ m∧F a U∧Alloc F m V∧Disjoint U V∧S=U∪V:=by
 induction h with
 | empty=>simp at ha
 | @add b m T R hab hm d ih=>
  rcases Multiset.mem_cons.mp ha with e|h
  ·subst b
   exact⟨m,T,R,rfl,hab,hm,d,rfl⟩
  obtain⟨n,U,V,rfl,hu,hv,uv,rfl⟩:=ih h
  have⟨tu,tv⟩:=disjoint_union_right.mp d
  refine⟨b::ₘ n,U,T∪V,Multiset.cons_swap _ _ _,hu,.add hab hv tv,
   disjoint_union_right.mpr ⟨tu.symm,uv⟩,?_⟩
  exact union_left_comm _ _ _
lemma first(h:Alloc F (a::ₘ l) S):
  ∃U V,F a U∧Alloc F l V∧Disjoint U V∧S=U∪V:=by
 obtain⟨m,U,V,eq,u,v,d,e⟩:=h.pull (Multiset.mem_cons_self a l)
 have e':l=m:=Multiset.cons_inj_right _ |>.mp eq
 subst m
 exact⟨U,V,u,v,d,e⟩
lemma nil(h:Alloc F 0 S):S=∅:=by
 generalize he:(0:Multiset α)=m at h
 cases h with
 | empty=>rfl
 | @add b t U V _ _ _=>exact(Multiset.cons_ne_zero he.symm).elim
lemma one(h:Alloc F ({a}:Multiset α) S):F a S:=by
 have hf:Alloc F (a::ₘ 0) S:=h
 obtain⟨U,V,u,v,_,rfl⟩:=hf.first
 rwa [v.nil,union_empty]
lemma split(h:Alloc F (l+t) S):
  ∃U V,Alloc F l U∧Alloc F t V∧Disjoint U V∧S=U∪V:=by
 induction l using Multiset.induction_on generalizing S with
 | empty=>
  rw[zero_add] at h
  exact⟨∅,S,.empty,h,disjoint_empty_left _,(empty_union _).symm⟩
 | cons a l ih=>
  rw[Multiset.cons_add] at h
  obtain⟨U,V,u,v,d,rfl⟩:=h.first
  obtain⟨X,Y,hx,hy,dxy,rfl⟩:=ih v
  have⟨ux,uy⟩:=disjoint_union_right.mp d
  exact⟨U∪X,Y,.add u hx ux,hy,disjoint_union_left.mpr ⟨uy,dxy⟩,(union_assoc _ _ _).symm⟩
lemma from_set{ι:Type} (I:Fs ι) (z:ι->α) (G:ι->Lbl)
  (each:∀i∈I,F (z i) (G i)) (sep:(I:Set ι).PairwiseDisjoint G):
  Alloc F (I.val.map z) (I.biUnion G):=by
 classical
 induction I using Finset.induction_on with
 | empty=>simpa using(Alloc.empty (F:=F))
 | @insert a I ha ih=>
  rw[Finset.insert_val_of_notMem ha,Multiset.map_cons,biUnion_insert]
  refine Alloc.add (each _ (mInS _ _)) (ih
   (fun i hi=>each _ (mInM hi)) ?_) ?_
  ·intro i hi j hj ne
   exact sep (mInM hi) (mInM hj) ne
  ·apply dsL.mpr
   intro k hk hm
   obtain⟨j,hj,kj⟩:=mBU.mp hm
   have ne:a≠j:=fun e=>ha (e ▸ hj)
   exact dsL.mp (sep (mInS _ _) (mInM hj) ne) hk kj
end Alloc
end Sy

-- Coarse D by D+1 cuts. Later each cell receives a separate sheet.
namespace Gd
open Finset Pt
def D:ℕ->ℤ
 | 0=>1
 | n+1=>4*D n+2
lemma formula(n:ℕ):3*D n+2=5*(4:ℤ)^n:=by
 induction n with
 | zero=>norm_num[D]
 | succ n ih=>
  rw[D,pow_succ]
  linear_combination 4*ih
lemma positive(n:ℕ):0< D n:=by
 induction n with
 | zero=>decide
 | succ n ih=>rw[D];omega
lemma D_bounds(n:ℕ):(4:ℤ)^n<=D n∧D n+1<=2*(4:ℤ)^n:=by
 have a:=formula n
 have b:=positive n
 omega
abbrev Tag:=ℕ×ℕ
def next:Tag ↪ Tag:=
 ⟨fun u=>(u.1+1,u.2),by
  rintro⟨a,b⟩ ⟨c,d⟩ h
  simpa using h⟩
def sites:ℕ->Fs Tag
 | 0=>{(0,0),(0,1)}
 | n+1=>insert (0,0) (insert (0,1) (insert (0,2) ((sites n).map next)))
@[simp] lemma next_apply(u:Tag):next u=(u.1+1,u.2):=rfl
@[simp] lemma next_ne(n k:ℕ):(0,k)∉(sites n).map next:=by
 simp[mem_map]
lemma card(n:ℕ):(sites n).card=3*n+2:=by
 induction n with
 | zero=>simp[sites]
 | succ n ih=>
  rw[sites]
  rw[card_insert_of_notMem (by simp only[mIn,Prod.mk.injEq,next_ne];decide),
    card_insert_of_notMem (by simp only[mIn,Prod.mk.injEq,next_ne];decide),
    card_insert_of_notMem (next_ne n 2),card_map,ih]
  omega
lemma member(n j k:ℕ):
  (j,k)∈sites n↔(j< n∧k<3)∨(j=n∧k<2):=by
 induction n generalizing j with
 | zero=>
  simp[sites]
  omega
 | succ n ih=>
  rw[sites]
  cases j with
  | zero=>
   simp only[mIn,Prod.mk.injEq,next_ne,true_and,or_false]
   omega
  | succ j=>
   have h:(j+1,k)∈(sites n).map next↔(j,k)∈sites n:=by
    constructor
    ·intro hv
     obtain⟨⟨a,b⟩,hu,e⟩:=mem_map.mp hv
     simp at e
     simpa[e.1,e.2] using hu
    ·exact fun hu=>mem_map.mpr ⟨(j,k),hu,rfl⟩
   simp only[mIn,h,ih,Prod.mk.injEq]
   omega
def base:ℕ->ℕ->ℤ
 | 0,_=>1
 | n+1,k=>2*D n+if k<2 then 1 else 2
def side(n:ℕ) (i:Tag):ℤ:=2^i.1*base (n-i.1) i.2
lemma ordinary(n j k:ℕ) (h:j< n):
  3*side n (j,k)=2^j*(10*(4:ℤ)^(n-j-1)+if k<2 then -1 else 2):=by
 let m:=n-j-1
 have a:n-j=m+1:=by dsimp[m];omega
 have b:=formula m
 change 3*((2:ℤ)^j*base (n-j) k)=2^j*(10*4^m+if k<2 then -1 else 2)
 rw[a,base]
 split<;>linear_combination 2*(2:ℤ)^j*b
@[simp] lemma terminal(n k:ℕ):side n (n,k)=2^n:=by
 simp[side,base]
lemma base_bounds(m k:ℕ):
  (2:ℤ)^m<=base m k∧(4:ℤ)^m<=2*base m k∧base m k<=(4:ℤ)^m:=by
 cases m with
 | zero=>norm_num[base]
 | succ m=>
  have w:=D_bounds m
  have h:(2:ℤ)^m<=4^m:=plL (by decide) (by decide) _
  rw[base,pow_succ,pow_succ]
  split<;>omega
lemma bounds{n:ℕ} {i:Tag} (hi:i∈sites n):
  (2:ℤ)^n<=side n i∧side n i<=D n∧
  (4:ℤ)^n<=2*(2:ℤ)^i.1*side n i∧2^i.1*side n i<=(4:ℤ)^n:=by
 rcases i with⟨j,k⟩
 have h:=(member _ _ _).mp hi
 have e:j+(n-j)=n:=by omega
 have a:=base_bounds (n-j) k
 have l:=mlL a.1 (show 0<=(2:ℤ)^j by positivity)
 rw[←pow_add,e] at l
 have u:=mlL a.2.2 (show 0<=(4:ℤ)^j by positivity)
 have v:=mlL a.2.1 (show 0<=(4:ℤ)^j by positivity)
 rw[←pow_add,e] at u v
 have f:(4:ℤ)^j=2^j*2^j:=by rw[←mul_pow];norm_num
 rw[f] at u v
 have hj:(1:ℤ)<=2^j:=by
  have:0<(2:ℤ)^j:=by positivity
  omega
 have w:=mlR hj (show 0<=(2:ℤ)^j*base (n-j) k by
  have:=show 0<(2:ℤ)^n by positivity
  omega)
 have o:=D_bounds n
 simp only[side]
 refine⟨l,?_,?_,?_⟩<;>linarith only[u,v,w,o.1]
lemma side_pos{n:ℕ} {i:Tag} (hi:i∈sites n):0< side n i:=
 tlt (by positivity) (bounds hi).1
end Gd
namespace Gd
open Finset Pt
def outer(n:ℕ) (R T:ℤ):Rect:=⟨R-T*D n,R,0,T*(D n+1)⟩
def band(n:ℕ) (R T:ℤ) (k:ℕ):Rect:=
 let p:=outer (n+1) R T
 let q:=outer n R (2*T)
 let m:=R-T*(2*D n+1)
 if k=0 then⟨p.l,m,q.t,p.t⟩
 else if k=1 then⟨m,p.r,q.t,p.t⟩
 else⟨p.l,q.l,0,q.t⟩
def part(R:ℤ):ℕ->ℤ->Tag->Rect
 | 0,T,(_,k)=>if k=0 then⟨R-T,R,0,T⟩ else⟨R-T,R,T,T*(D 0+1)⟩
 | n+1,T,(0,k)=>band n R T k
 | n+1,T,(j+1,k)=>part R n (2*T) (j,k)
lemma sum_mass(n:ℕ) (R T:ℤ) (F:Test):
  (∑i∈sites n,mass F (part R n T i))=mass F (outer n R T):=by
 induction n generalizing T with
 | zero=>
  simp[sites,part,outer,mass,D]
  ring
 | succ n ih=>
  rw[sites,
    sum_insert (by simp only[mIn,Prod.mk.injEq,next_ne];decide),
    sum_insert (by simp only[mIn,Prod.mk.injEq,next_ne];decide),
    sum_insert (next_ne n 2),sum_map]
  have lift(i:Tag):part R (n+1) T (next i)=part R n (2*T) i:=by
   rcases i with⟨a,b⟩
   rfl
  simp only[lift,ih]
  simp[part,band,mass,outer]
  ring
lemma shape(n:ℕ) (R T:ℤ) (i:Tag) (hi:i∈sites n):
  (part R n T i).r-(part R n T i).l=T*side n i∧
  (part R n T i).t-(part R n T i).b=T*side n i:=by
 induction n generalizing T i with
 | zero=>
  rcases i with⟨j,k⟩
  cases j with
  | zero=>
   by_cases a:k=0<;>simp[part,side,D,base,a]
   all_goals ring
  | succ j=>simp[sites] at hi
 | succ n ih=>
  rcases i with⟨j,k⟩
  cases j with
  | zero=>
   by_cases a:k=0
   ·constructor<;>simp[part,band,outer,side,base,D,a]<;>ring
   by_cases b:k=1
   ·constructor<;>simp[part,band,outer,side,base,D,b]
    all_goals ring
   have c:¬k<2:=by omega
   constructor<;>simp[part,band,outer,side,base,D,a,b,c]<;>ring
  | succ j=>
   have e:T*side (n+1) (j+1,k)=2*T*side n (j,k):=by
    simp[side,pow_succ]
    ring
   rw[part,e]
   apply ih (2*T) (j,k)
   rw[member] at hi ⊢
   omega
def cell(n:ℕ):=part (D n) n 1
def board(n:ℕ):Rect:=⟨0,D n,0,D n+1⟩
lemma corners(n:ℕ) (F:Test):
  (∑i∈sites n,mass F (cell n i))=mass F (board n):=by
 simpa only[cell,outer,one_mul,sub_self,board] using sum_mass n (D n) 1 F
lemma cellsquare(n:ℕ) (i:Tag) (hi:i∈sites n):
  (cell n i).r-(cell n i).l=side n i∧
  (cell n i).t-(cell n i).b=side n i:=by
 simpa only[cell,one_mul] using shape n (D n) 1 i hi
end Gd
namespace Gd
open Pt Finset
def pBox(A B:ℤ):Rect:=⟨0,A,0,B⟩
structure Cuts{ι:Type} (s:Fs ι) (z:ι->Rect) (d:ι->ℤ)
  (A B:ℤ):Prop where
 width:0< A
 height:0< B
 square:∀i∈s,0< d i∧(z i).r-(z i).l=d i∧(z i).t-(z i).b=d i
 sum:∀F:Test,(∑i∈s,mass F (z i))=mass F (pBox A B)
lemma mixed(n:ℕ):Cuts (sites n) (cell n) (side n) (D n) (D n+1):=by
 have h:=positive n
 exact⟨h,by omega,fun i hi=>⟨side_pos hi,cellsquare n i hi⟩,corners n⟩
lemma single{A:ℤ} (ha:0< A):
  Cuts ({(0,0)}:Fs Tag) (fun _=>pBox A A) (fun _=>A) A A:=by
 refine⟨ha,ha,?_,?_⟩
 ·intro i hi
  simp[pBox,ha]
 ·simp
def place(S:ℤ) (p:Rect) (d:ℤ) (q:Rect):Rect:=
 ⟨S*p.l+d*q.l,S*p.l+d*q.r,S*p.b+d*q.b,S*p.b+d*q.t⟩
variable{ι:Type} {s:Fs ι} {z:ι->Rect} {d:ι->ℤ} {A B S:ℤ}
lemma Cuts.tiles(c:Cuts s z d A B):Tiling s z (pBox A B):=by
 refine byCuts _ _ _ ⟨c.width,c.height⟩ ?_ c.sum
 intro i hi
 have h:=c.square i hi
 unfold Rect.Proper
 omega
lemma Cuts.bounds(c:Cuts s z d A B) (i:ι) (hi:i∈s):
  0< d i∧d i<=A∧d i<=B:=by
 have h:=c.square i hi
 have a:=(c.tiles.1 i hi).2
 simp only[Rect.Inside,pBox] at a
 omega
variable{κ:ι->Type} {t:∀i,Fs (κ i)} {q:∀i,κ i->Rect}
 {u:∀i,κ i->ℤ}
def insertAt(S:ℤ) (z:ι->Rect) (d:ι->ℤ) (q:∀i,κ i->Rect)
  (x:Σ i,κ i):=place S (z x.1) (d x.1) (q x.1 x.2)
def productSide(d:ι->ℤ) (u:∀i,κ i->ℤ) (x:Σ i,κ i):=
 d x.1*u x.1 x.2
lemma Cuts.compose(c:Cuts s z d A B) (hs:0< S)
  (inner:∀i∈s,Cuts (t i) (q i) (u i) S S):
  Cuts (s.sigma t) (insertAt S z d q) (productSide d u) (A*S) (B*S):=by
 refine⟨mps c.width hs,mps c.height hs,?_,?_⟩
 ·rintro⟨i,j⟩ hij
  obtain⟨hi,hj⟩:=mSi.mp hij
  obtain⟨hp,hx,hy⟩:=(inner i hi).square j hj
  simp only[insertAt,place,productSide]
  refine⟨mps (c.square i hi).1 hp,?_,?_⟩
  ·rw[←hx]
   ring
  ·rw[←hy]
   ring
 ·intro F
  rw[sum_sigma]
  let G:Test:=fun a b=>F (S*a) (S*b)
  calc
   _=∑i∈s,mass G (z i):=by
    apply sCg rfl
    intro i hi
    let H:Test:=fun a b=>F (S*(z i).l+d i*a) (S*(z i).b+d i*b)
    change (∑j∈t i,mass H (q i j))=_
    rw[(inner i hi).sum]
    obtain⟨_,hx,hy⟩:=c.square i hi
    have e:S*(z i).l+d i*S=S*(z i).r:=by rw[←hx];ring
    have f:S*(z i).b+d i*S=S*(z i).t:=by rw[←hy];ring
    simp only[G,H,mass,pBox,mul_zero,add_zero,e,f]
   _=mass F (pBox (A*S) (B*S)):=by
    rw[c.sum]
    simp only[mass,pBox,G,mul_zero,mul_comm S A,mul_comm S B]
end Gd
namespace Gd
open Finset Pt
inductive Leg
| odd | plain | plus | long
deriving DecidableEq
namespace Leg
def rank:Leg->ℕ
 | odd=>0
 | plain=>1
 | plus=>2
 | long=>3
def extra:Leg->ℤ
 | odd=>1
 | plus=>2
 | _=>0
def carry:Leg->ℤ
 | long=>1
 | _=>0
def size(x:Leg) (d:ℤ):=d+x.carry
def bias(x:Leg) (r:ℤ):=x.extra-r
def len(x:Leg) (d h r:ℤ):=x.size d*h+x.bias r
lemma unroll(x:Leg) (d h r:ℤ):
  x.len d h r=d*h-r+x.carry*h+x.extra:=by
 unfold len size bias
 ring
lemma scale(x:Leg) (d:ℤ):d<=x.size d∧x.size d<=d+1:=by
 cases x<;>simp[size,carry]
lemma even{x:Leg} {d h r:ℤ} (hx:x≠odd) (hh:h%2=0) (hr:r%2=0):
  x.len d h r%2=0:=by
 have e:(x.size d*h)%2=0:=by rw[Int.mul_emod,hh];simp
 unfold len bias
 cases x<;>simp only[extra] at*<;>first | contradiction | omega
lemma lower(x:Leg) {d h r:ℤ} (hr:r<=d):
  x.size d*(h-1)<=x.len d h r:=by
 have e:0<=x.extra:=by cases x<;>decide
 have f:=x.scale d
 unfold len bias
 rw[mul_sub,mul_one]
 omega
lemma error(x:Leg) {d h r:ℤ} (hd:0< d) (lo:0<=r) (hi:r<=d):
  |d*x.len d h r-x.size d*(d*h-r)|<=2*d:=by
 rw[abs_le]
 cases x<;>simp only[len,size,bias,carry,extra]<;>constructor<;>linarith
def Normal(x y:Leg):=x.rank<=y.rank∧y≠odd
lemma orient(x y:Leg) (e:x≠odd∨y≠odd):
  if x.rank<=y.rank then Normal x y else Normal y x:=by
 cases x<;>cases y<;>simp[Normal,rank] at*
lemma order{x y:Leg} (ok:Normal x y) (d:ℤ):
  x.size d=y.size d∨(x.size d=d∧y.size d=d+1):=by
 cases x<;>cases y<;>simp[Normal,rank,size,carry] at*
lemma gap{x y:Leg} (ok:Normal x y) {d h r:ℤ}
  (lo:2<=r) (hi:2*r<=d):
  |x.size d*y.len d h r-y.size d*x.len d h r|<=2*x.size d:=by
 rw[abs_le]
 simp only[len,bias]
 have e:0<=x.extra∧x.extra<=2:=by cases x<;>decide
 have f:0<=y.extra∧y.extra<=2:=by cases y<;>decide
 rcases order ok d with a|⟨a,b⟩
 ·rw[←a]
  have p:0<=x.size d:=by have:=x.scale d;omega
  have s:=mlL (show -(2:ℤ)<=y.extra-x.extra by omega) p
  have t:=mlL (show y.extra-x.extra<=2 by omega) p
  constructor<;>linarith only[s,t]
 ·rw[a,b]
  have z:y.extra=0:=by
   cases y<;>simp[size,carry,extra] at*
  rw[z]
  have s:=mlL e.1 (show 0<=d+1 by omega)
  have t:=mlL e.2 (show 0<=d+1 by omega)
  constructor<;>linarith only[s,t,lo,hi]
end Leg
def zones(A B:ℤ) (n:ℕ):Fs Tag:=
 if A=B then{(0,0)} else sites n
def coarse(A B:ℤ) (n:ℕ):Tag->Rect:=
 if A=B then fun _=>pBox A A else cell n
def length(A B:ℤ) (n:ℕ):Tag->ℤ:=
 if A=B then fun _=>A else side n
lemma lay{x y:Leg} (ok:Leg.Normal x y) (n:ℕ):
  let A:=x.size (D n)
  let B:=y.size (D n)
  Cuts (zones A B n) (coarse A B n) (length A B n) A B:=by
 dsimp only
 rcases Leg.order ok (D n) with e|⟨a,b⟩
 ·rw[←e]
  simp only[zones,coarse,length,if_true]
  exact single (tlt (positive n) (x.scale _).1)
 ·rw[a,b]
  simp only[zones,coarse,length,if_neg (show D n≠D n+1 by omega)]
  exact mixed n
lemma levels{x y:Leg} (ok:Leg.Normal x y) (n:ℕ):
  let A:=x.size (D n)
  let B:=y.size (D n)
  (zones A B n).card<=3*n+2∧
  ∀i∈zones A B n,(2:ℤ)^n<=length A B n i∧length A B n i<=D n+1∧
   (4:ℤ)^n<=2*(2:ℤ)^i.1*length A B n i∧
   2^i.1*length A B n i<=2*(4:ℤ)^n:=by
 dsimp only
 rcases Leg.order ok (D n) with e|⟨a,b⟩
 ·rw[←e]
  simp only[zones,length,if_true,card_singleton,mSn]
  refine⟨by omega,?_⟩
  rintro i rfl
  simp only[pow_zero,one_mul,mul_one]
  have p:(2:ℤ)^n<=4^n:=plL (by decide) (by decide) _
  have q:=D_bounds n
  have r:=x.scale (D n)
  omega
 ·rw[a,b]
  simp only[zones,length,if_neg (show D n≠D n+1 by omega),card]
  refine⟨le_rfl,?_⟩
  intro i hi
  have p:=bounds hi
  have q:=D_bounds n
  omega
end Gd
namespace Gd
open Finset Pt
structure Edge where
 p:ℕ
 i:ℕ
 c:ℕ
 deriving DecidableEq
namespace Edge
variable(x:Edge)
def Valid:=1<=x.p∧x.p<=8∧x.i<=256∧x.c<=256
def len(d h r:ℤ):=(x.p:ℤ)*(1024*(d*h-r))+(x.i:ℤ)*h+x.c
def count:=1024*x.p
def kind(j:ℕ):Leg:=
 if j< x.i then .long
 else if 2*(j-x.i)+2<=x.c then .plus
 else if 2*(j-x.i)+1=x.c then .odd
 else .plain
def cut(d h r:ℤ) (j:ℕ):=
 (j:ℤ)*(d*h-r)+((min j x.i:ℕ):ℤ)*h+((min (2*(j-x.i)) x.c:ℕ):ℤ)
lemma parity(j:ℕ) (even:x.c%2=0):x.kind j≠.odd:=by
 unfold kind
 split_ifs<;>first | contradiction | decide | omega
lemma start(d h r:ℤ):x.cut d h r 0=0:=by simp[cut]
lemma finish{x:Edge} (v:x.Valid) (d h r:ℤ):
  x.cut d h r x.count=x.len d h r:=by
 unfold Valid at v
 have a:x.i<=x.count:=by unfold count;omega
 have b:x.c<=2*(x.count-x.i):=by unfold count;omega
 unfold cut len
 rw[min_eq_right a,min_eq_right b]
 unfold count
 push_cast
 ring
lemma step(d h r:ℤ) (j:ℕ):
  x.cut d h r (j+1)-x.cut d h r j=(x.kind j).len d h r:=by
 rw[Leg.unroll]
 unfold cut kind
 rw[Nat.cast_add,Nat.cast_one]
 split_ifs
 ·have a:((min (j+1) x.i:ℕ):ℤ)=(min j x.i:ℕ)+1:=by omega
  have b:min (2*(j+1-x.i)) x.c=min (2*(j-x.i)) x.c:=by omega
  simp only[Leg.extra,Leg.carry,a,b]
  ring
 ·have a:min (j+1) x.i=min j x.i:=by omega
  have b:((min (2*(j+1-x.i)) x.c:ℕ):ℤ)=(min (2*(j-x.i)) x.c:ℕ)+2:=by omega
  simp only[Leg.extra,Leg.carry,a,b]
  ring
 ·have a:min (j+1) x.i=min j x.i:=by omega
  have b:((min (2*(j+1-x.i)) x.c:ℕ):ℤ)=(min (2*(j-x.i)) x.c:ℕ)+1:=by omega
  simp only[Leg.extra,Leg.carry,a,b]
  ring
 ·have a:min (j+1) x.i=min j x.i:=by omega
  have b:min (2*(j+1-x.i)) x.c=min (2*(j-x.i)) x.c:=by omega
  simp only[Leg.extra,Leg.carry,a,b]
  ring
end Edge
structure Slab where
 x:Edge
 y:Edge
 deriving DecidableEq
abbrev UnitId:=ℕ×ℕ
namespace Slab
variable(w:Slab)
def Valid:=w.x.Valid∧w.y.Valid∧(w.x.c%2=0∨w.y.c%2=0)
def cells:Fs UnitId:=range w.x.count×ˢrange w.y.count
def frame(d h r:ℤ):=pBox (w.x.len d h r) (w.y.len d h r)
def region(d h r:ℤ) (i:UnitId):Rect:=
 ⟨w.x.cut d h r i.1,w.x.cut d h r (i.1+1),
  w.y.cut d h r i.2,w.y.cut d h r (i.2+1)⟩
def straight(i:UnitId):=(w.x.kind i.1).rank<=(w.y.kind i.2).rank
instance (i:UnitId):Decidable (w.straight i):=by unfold straight;infer_instance
def first(i:UnitId):=if w.straight i then w.x.kind i.1 else w.y.kind i.2
def second(i:UnitId):=if w.straight i then w.y.kind i.2 else w.x.kind i.1
lemma normal{w:Slab} (v:w.Valid) (i:UnitId):Leg.Normal (w.first i) (w.second i):=by
 have e:w.x.kind i.1≠.odd∨w.y.kind i.2≠.odd:=
  v.2.2.imp (w.x.parity i.1) (w.y.parity i.2)
 have h:=Leg.orient _ _ e
 by_cases a:w.straight i
 ·simp only[first,second,if_pos a]
  unfold straight at a
  simpa only[if_pos a] using h
 ·simp only[first,second,if_neg a]
  unfold straight at a
  simpa only[if_neg a] using h
lemma card:w.cells.card=w.x.count*w.y.count:=by
 simp only[cells,cPr,cRg]
lemma bound{w:Slab} (v:w.Valid):w.cells.card<=8192*8192:=by
 rw[card]
 obtain⟨x,y,_⟩:=v
 unfold Edge.Valid at x y
 unfold Edge.count
 exact nml (by omega) (by omega)
end Slab
end Gd
namespace Sy
open Asm Finset Mo Pt
open Gd (Slab Edge pBox)
structure Env where
 d:ℤ
 h:ℕ
 r:ℤ
 hp:0< h
 top:0<1024*(d*h-r)
def Env.U(E:Env):=1024*(E.d*E.h-E.r)
lemma Env.pos(E:Env):0< E.U:=E.top
abbrev Obj:=Slab⊕ℕ
def Filled(E:Env):Obj->Lbl->Prop
 | .inl w,S=>Pck S (w.frame E.d E.h E.r)
 | .inr k,S=>S={k}
def items(M:Multiset Slab):Multiset Obj:=M.map Sum.inl
def input(k:ℕ):Multiset Obj:={Sum.inr k}
def Scene(E:Env) (m:Multiset Obj) (f:Test->ℤ):Prop:=
 ∀⦃S:Lbl⦄,Alloc (Filled E) m S->Draw S f
def Done(E:Env) (m:Multiset Obj):Prop:=
 ∀⦃S:Lbl⦄,Alloc (Filled E) m S->Can 0 S
def Cell(E:Env) (m:Multiset Obj) (x y:ℤ):Prop:=
 0< x∧0< y∧∀⦃S:Lbl⦄,Alloc (Filled E) m S->Pck S (pBox x y)
variable{E:Env} {m n:Multiset Obj} {f g:Test->ℤ} {x y:ℤ}
@[simp] lemma items_add(M N:Multiset Slab):items (M+N)=items M+items N:=
 Multiset.map_add _ _ _
lemma Done.add(p:Done E m) (q:Done E n):Done E (m+n):=by
 intro S a
 obtain⟨X,Y,hx,hy,d,rfl⟩:=a.split
 exact(p hx).join (q hy) d
lemma Done.zero(E:Env):Done E 0:=by
 intro S a
 rw[a.nil]
 exact⟨∅,Nat.zero_le _,emptyPart _⟩
lemma Scene.add(p:Scene E m f) (q:Scene E n g):Scene E (m+n) (f+g):=by
 intro S a
 obtain⟨X,Y,hx,hy,d,rfl⟩:=a.split
 exact(p hx).add (q hy) d
lemma Scene.ident(p:Scene E m f) (e:∀F,f F=g F):Scene E m g:=
 fun _ a=>(funext e:f=g) ▸ p a
lemma Scene.square(p:Scene E m (ink (pBox x x))) (hx:0< x):Done E m:=
 fun _ a=>(p a).finish hx
lemma Cell.transpose(p:Cell E m x y):Cell E m y x:=
 ⟨p.2.1,p.1,fun _ a=>(p.2.2 a).transpose⟩
lemma Cell.put(p:Cell E m x y) (a b c d:ℤ)
  (hx:a+x=b) (hy:c+y=d):Scene E m (ink ⟨a,b,c,d⟩):=by
 intro S s
 have q:=(p.2.2 s).move a c
 simp only[shift,pBox,add_zero,hx,hy] at q
 have:=p.1
 have:=p.2.1
 exact .place q (by unfold Rect.Proper;dsimp;omega)
lemma Cell.square(p:Cell E m x x):Done E m:=
 (p.put 0 x 0 x (zero_add _) (zero_add _)).square p.1
lemma Cell.slab(E:Env) (w:Slab) (x y:ℤ) (hx:0< x) (hy:0< y)
  (lx:w.x.len E.d E.h E.r=x) (ly:w.y.len E.d E.h E.r=y):
  Cell E (items {w}) x y:=by
 refine⟨hx,hy,?_⟩
 intro S a
 have h:Alloc (Filled E) ({Sum.inl w}:Multiset Obj) S:=a
 have hp:Pck S (w.frame E.d E.h E.r):=h.one
 rwa [Slab.frame,lx,ly] at hp
lemma Scene.center(E:Env) (k:ℕ) (o:Rect) (p:o.Proper) (sh:shape k o):
  Scene E (input k) (ink o):=by
 intro S a
 have h:S={k}:=a.one
 subst S
 exact⟨fun _=>o,by simp[p,sh],fun u v=>by simp⟩
end Sy

-- Two cuts of the same frame allow one small tile to be inserted.
namespace Sw
variable{G:Type*} [AddCommGroup G]
def Fit(h x:ℕ):Prop:=∃i c:ℕ,i<=4∧c<=108∧x=i*h+c
def Legal(x y z:ℕ):Prop:=z%2=0∨(x%2=0∧y%2=0)
structure Rules(h:ℕ) (D:ℕ->ℕ->G):Prop where
 swap:∀x y,D x y=D y x
 split:∀x y z,Fit h x->Fit h y->Fit h (x+y)->Fit h z->
  Legal x y z->D (x+y) z=D x z+D y z
 sq:∀x,Fit h x->x%2=0->D x x=0
variable{h:ℕ} {D:ℕ->ℕ->G}
lemma fitsSmall(h c:ℕ) (hc:c<=108):Fit h c:=
 ⟨0,c,by decide,hc,by simp⟩
lemma fitsMult(h i:ℕ) (hi:i<=4):Fit h (i*h):=
 ⟨i,0,hi,by decide,rfl⟩
lemma orderTwo(r:Rules h D):D 2 1+D 2 1=0:=by
 have e:=r.split 1 1 2 (fitsSmall h _ (by decide)) (fitsSmall h _ (by decide))
  (fitsSmall h _ (by decide)) (fitsSmall h _ (by decide)) (.inl rfl)
 rw[r.swap 1 2,r.sq 2 (fitsSmall h _ (by decide)) rfl] at e
 exact e.symm
lemma fourToZero(r:Rules h D) (hh:h%2=0):D (4*h) 1=0:=by
 have fh:Fit h h:=⟨1,0,by decide,by decide,by simp⟩
 have ft:=fitsSmall h 2 (by decide)
 have fo:=fitsSmall h 1 (by decide)
 have fp:Fit h (h+2):=⟨1,2,by decide,by decide,by simp⟩
 have hp:(h+2)%2=0:=by omega
 have e:D h 2+D h 2=0:=by
  have l:=r.split h 2 (h+2) fh ft fp fp (.inl hp)
  have m:=r.split h 2 h fh ft fp fh (.inl hh)
  have n:=r.split h 2 2 fh ft fp ft (.inl rfl)
  rw[r.sq (h+2) fp hp,r.swap h (h+2),r.swap 2 (h+2),m,n,
   r.sq h fh hh,r.sq 2 ft rfl,r.swap 2 h,zero_add,add_zero] at l
  exact l.symm
 have two:D (2*h) 1=D h 2:=by
  rw[two_mul,r.swap h 2,r.split h h 1 fh fh (by simpa[two_mul] using fitsMult h 2 (by decide))
   fo (.inr ⟨hh,hh⟩),r.split 1 1 h fo fo ft fh (.inl hh),r.swap 1 h]
 have f2:=fitsMult h 2 (by decide)
 have h2:2*h%2=0:=by omega
 have h4:2*h+2*h=4*h:=by omega
 rw[←h4,r.split (2*h) (2*h) 1 f2 f2 (h4.symm ▸ fitsMult h 4 (by decide)) fo
  (.inr ⟨h2,h2⟩),two]
 exact e
lemma centralEven(r:Rules h D) (hh:h%2=0) (d:ℕ) (hd:d<=54):
  D (4*h+2*d) 1=if d%2=0 then 0 else D 2 1:=by
 induction d with
 | zero=>simpa using fourToZero r hh
 | succ d ih=>
  have h1:Fit h (4*h+2*d):=⟨4,2*d,by decide,by omega,rfl⟩
  have hs:Fit h (4*h+2*d+2):=⟨4,2*d+2,by decide,by omega,by omega⟩
  rw[show 4*h+2*(d+1)=4*h+2*d+2 by omega,
    r.split _ 2 1 h1 (fitsSmall h _ (by decide)) hs (fitsSmall h _ (by decide))
     (.inr ⟨by omega,rfl⟩),ih (by omega)]
  by_cases p:d%2=0
  ·rw[if_pos p,if_neg (show(d+1)%2≠0 by omega),zero_add]
  ·rw[if_neg p,if_pos (show(d+1)%2=0 by omega),orderTwo r]
lemma obstruction(r:Rules h D) (hh:h%2=0) (u v:ℕ)
  (lo:4*h<=u) (hi:u<=4*h+108) (hv:v<=4*h+108)
  (hu:u%2=0) (adj:u+1=v∨v+1=u) (lv:4*h<=v):
  D u v=if u%4=0 then 0 else D 2 1:=by
 let d:=(u-4*h)/2
 have hd:u=4*h+2*d:=by unfold d;omega
 have hb:d<=54:=by omega
 have eq:D u 1=if u%4=0 then 0 else D 2 1:=by
  rw[hd,centralEven r hh d hb,if_congr (show d%2=0↔(4*h+2*d)%4=0 by omega) rfl rfl]
 have fu:Fit h u:=⟨4,u-4*h,by decide,by omega,by omega⟩
 have fv:Fit h v:=⟨4,v-4*h,by decide,by omega,by omega⟩
 have f1:=fitsSmall h 1 (by decide)
 rw[←eq]
 rcases adj with ha | ha
 ·rw[←ha,r.swap u (u+1),r.split _ _ _ fu f1 (ha.symm ▸ fv) fu (.inl hu),
    r.sq _ fu hu,zero_add,r.swap 1 u]
 ·have e:=r.split v 1 u fv f1 (ha.symm ▸ fu) fu (.inl hu)
  rw[ha,r.sq _ fu hu,r.swap v u,r.swap 1 u] at e
  have twice:D u 1+D u 1=0:=by
   rw[eq]
   split
   ·exact zero_add _
   ·exact orderTwo r
  exact add_right_cancel (e.symm.trans twice.symm)
def evenSide(k:ℕ):=k+k%2
def oddSide(k:ℕ):=k+1-k%2
def item(D:ℕ->ℕ->G) (k:ℕ):=D (evenSide k) (oddSide k)
lemma reduce(r:Rules h D) (hh:h%2=0) (k:ℕ)
  (lo:4*h<=k) (hi:k<=4*h+107):
  item D k=if k%4=0∨k%4=3 then 0 else D 2 1:=by
 unfold item evenSide oddSide
 rw[obstruction r hh _ _ (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega)]
 exact if_congr (by omega) rfl rfl
lemma single(r:Rules h D) (k:ℕ) (hk:k%4=0∨k%4=3)
  (base:h=2*(k/8)):item D k=0:=by
 rw[reduce r (by omega) k (by omega) (by omega),if_pos hk]
lemma double(r:Rules h D) (k l:ℕ)
  (hk:k%4=1∨k%4=2) (hl:l%4=1∨l%4=2) (lt:k< l) (gap:l<=k+100)
  (base:h=2*(k/8)):item D k+item D l=0:=by
 rw[reduce r (by omega) k (by omega) (by omega),reduce r (by omega) l (by omega) (by omega),
  if_neg (show ¬(k%4=0∨k%4=3) by omega),if_neg (show ¬(l%4=0∨l%4=3) by omega)]
 exact orderTwo r
end Sw
namespace Sw
abbrev Counts:=(ℕ×ℕ)->ℤ
def rect(x y:ℕ):Counts:=fun p=>if p=(min x y,max x y) then 1 else 0
lemma flipR(x y:ℕ):rect x y=rect y x:=by
 unfold rect
 rw[min_comm x y,max_comm x y]
def diff(x y:ℕ):Counts:=rect x y-rect x 0-rect 0 y+rect 0 0
lemma diff_swap(x y:ℕ):diff x y=diff y x:=by
 unfold diff
 rw[flipR y x,flipR y 0,flipR 0 x]
 abel
def rowA(x y z:ℕ):Counts:=rect x 0+rect y 0+rect 0 z+rect (x+y) z
def rowB(x y z:ℕ):Counts:=rect 0 0+rect (x+y) 0+rect x z+rect y z
def plains(x:ℕ):Counts:=rect 0 0+rect 0 0+rect x x+rect x x
def cutSquare(x:ℕ):Counts:=rect 0 0+rect x 0+rect 0 x+rect x x
inductive Ledger(h:ℕ):Counts->Counts->Prop where
 | empty:Ledger h 0 0
 | addRows (x y z:ℕ) (hx:Fit h x) (hy:Fit h y) (hs:Fit h (x+y))
    (hz:Fit h z) (e:Legal x y z):Ledger h (rowA x y z) (rowB x y z)
 | square (x:ℕ) (hx:Fit h x) (e:x%2=0):Ledger h (plains x) (cutSquare x)
 | combine {a b c d:Counts}:Ledger h a b->Ledger h c d->Ledger h (a+c) (b+d)
 | reverse {a b:Counts}:Ledger h a b->Ledger h b a
def generated(h:ℕ):AddSubgroup Counts where
 carrier:={z:Counts | ∃a b,Ledger h a b∧a-b=z}
 add_mem':=by
  rintro _ _ ⟨a,b,hab,rfl⟩ ⟨c,d,hcd,rfl⟩
  exact⟨a+c,b+d,hab.combine hcd,by abel⟩
 zero_mem':=⟨0,0,.empty,sub_self _⟩
 neg_mem':=by
  rintro _ ⟨a,b,h,rfl⟩
  exact⟨b,a,h.reverse,by abel⟩
lemma row_mem(h x y z:ℕ) (hx:Fit h x) (hy:Fit h y)
  (hs:Fit h (x+y)) (hz:Fit h z) (e:Legal x y z):
  diff (x+y) z-(diff x z+diff y z)∈generated h:=by
 refine⟨_,_,.addRows x y z hx hy hs hz e,?_⟩
 unfold rowA rowB diff
 abel
lemma square_mem(h x:ℕ) (hx:Fit h x) (e:x%2=0):diff x x∈generated h:=by
 refine⟨_,_,.square x hx e,?_⟩
 unfold plains cutSquare diff
 abel
def deltaQ(h:ℕ) (x y:ℕ):Counts ⧸ generated h:=
 (QuotientAddGroup.mk' (generated h)) (diff x y)
lemma rulesQ(h:ℕ):Rules h (deltaQ h) where
 swap x y:=by unfold deltaQ;rw[diff_swap x y]
 split x y z hx hy hs hz e:=by
  unfold deltaQ
  apply sub_eq_zero.mp
  rw[←map_add,←map_sub]
  exact(QuotientAddGroup.eq_zero_iff _).mpr (row_mem h x y z hx hy hs hz e)
 sq x hx e:=(QuotientAddGroup.eq_zero_iff _).mpr (square_mem h x hx e)
def arms(k:ℕ):Counts:=
 let u:=evenSide k
 let v:=oddSide k
 rect u 0+rect 0 v+rect u 0+rect 0 v
def grid(k:ℕ):Counts:=
 let u:=evenSide k
 let v:=oddSide k
 rect 0 0+rect 0 v+rect u 0+rect u v
lemma central_diff(k:ℕ):grid k-arms k=item diff k:=by
 unfold grid arms item diff
 dsimp only
 abel
lemma one_oblong(k:ℕ) (hk:k%4=0∨k%4=3):
  ∃a b,Ledger (2*(k/8)) a b∧a+arms k=b+grid k:=by
 let h:=2*(k/8)
 have e:item diff k∈generated h:=by
  apply(QuotientAddGroup.eq_zero_iff _).mp
  exact single (rulesQ h) k hk rfl
 obtain⟨a,b,hab,he⟩:=e
 refine⟨a,b,hab,?_⟩
 rw[←central_diff] at he
 calc
  _=b+((a-b)+arms k):=by abel
  _=_:=by rw[he];abel
lemma two_oblongs(k l:ℕ) (hk:k%4=1∨k%4=2) (hl:l%4=1∨l%4=2)
  (lt:k< l) (gap:l<=k+100):
  ∃a b,Ledger (2*(k/8)) a b∧a+arms k+arms l=b+grid k+grid l:=by
 let h:=2*(k/8)
 have e:item diff k+item diff l∈generated h:=by
  apply(QuotientAddGroup.eq_zero_iff _).mp
  change QuotientAddGroup.mk' (generated h) (item diff k+item diff l)=0
  rw[map_add]
  exact double (rulesQ h) k l hk hl lt gap rfl
 obtain⟨a,b,hab,he⟩:=e
 refine⟨a,b,hab,?_⟩
 rw[←central_diff,←central_diff] at he
 calc
  _=b+((a-b)+arms k+arms l):=by abel
  _=_:=by rw[he];abel
end Sw
namespace Sy
open Sw
open Gd (Slab Edge)
abbrev Slot:=ℕ×ℕ
abbrev Slots:=Multiset Slot
def s (x y:ℕ):Slots:={(min x y,max x y)}
def codes(A:Slots):Counts:=fun p=>(A.count p:ℤ)
def edge(x:ℕ):Edge:=⟨1,x/512,x%512⟩
def slab(p:Slot):Slab:=⟨edge p.1,edge p.2⟩
def build(A:Slots):Multiset Slab:=A.map slab
def Good(M:Multiset Slab):Prop:=∀w∈M,w.Valid
def offset (h x:ℕ):ℤ:=((x/512:ℕ):ℤ)*h+(x%512:ℕ)
abbrev Small(x:ℕ):=Fit 512 x
lemma code_inj:Function.Injective codes:=by
 intro A B e
 apply Multiset.ext.mpr
 intro p
 have h:(A.count p:ℤ)=B.count p:=congrFun e p
 omega
@[simp] lemma codes_zero:codes 0=0:=by ext;simp[codes]
@[simp] lemma codes_add(A B:Slots):codes (A+B)=codes A+codes B:=by
 funext p
 simp[codes,Multiset.count_add]
@[simp] lemma codes_s(x y:ℕ):codes (s x y)=rect x y:=by
 funext p
 simp[s,rect,codes,Multiset.count_singleton]
@[simp] lemma build_zero:build 0=0:=Multiset.map_zero _
@[simp] lemma build_add(A B:Slots):build (A+B)=build A+build B:=
 Multiset.map_add _ _ _
@[simp] lemma good_zero:Good 0:=by simp[Good]
@[simp] lemma good_add(A B:Multiset Slab):Good (A+B)↔Good A∧Good B:=by
 simp[Good,or_imp,forall_and]
@[simp] lemma good_one(w:Slab):Good {w}↔w.Valid:=by simp[Good]
lemma Small.bounds{x:ℕ} (h:Small x):x/512<=4∧x%512<=108:=by
 obtain⟨i,c,hi,hc,e⟩:=h
 omega
lemma Small.zero:Small 0:=fitsSmall _ _ (by decide)
lemma good_s{x y:ℕ} (hx:Small x) (hy:Small y) (he:x%2=0∨y%2=0):
  Good (build (s x y)):=by
 have a:=Small.bounds hx
 have b:=Small.bounds hy
 simp only[build,s,Multiset.map_singleton,good_one,Slab.Valid,Edge.Valid,slab,edge]
 rcases le_total x y with h|h
 ·rw[min_eq_left h,max_eq_right h];omega
 ·rw[min_eq_right h,max_eq_left h];omega
lemma offset_nonneg(h x:ℕ):0<=offset h x:=by
 unfold offset
 exact add_nonneg (mnn (by omega) (by omega)) (by omega)
@[simp] lemma offset_zero(h:ℕ):offset h 0=0:=by simp[offset]
lemma offset_add(h:ℕ) {x y:ℕ} (a:Small x) (b:Small y):
  offset h (x+y)=offset h x+offset h y:=by
 have:=Small.bounds a
 have:=Small.bounds b
 have e:(x+y)/512=x/512+y/512:=by omega
 have g:(x+y)%512=x%512+y%512:=by omega
 unfold offset
 rw[e,g]
 push_cast
 ring
lemma offset_center(h x:ℕ) (hx:x<=108):
  offset h (2048+x)=(4:ℤ)*h+x:=by
 have a:(2048+x)/512=4:=by omega
 have b:(2048+x)%512=x:=by omega
 simp only[offset,a,b,Nat.cast_ofNat]
end Sy
namespace Sy
open Asm Mo Pt
open Gd (Slab Edge pBox)
def atoms(A:Slots):=items (build A)
@[simp] lemma atoms_add(A B:Slots):atoms (A+B)=atoms A+atoms B:=by
 simp only[atoms,build_add,items_add]
def strut(E:Env) (x:ℕ):=E.U+offset E.h x
def beam(E:Env) (x:ℕ):=2*E.U+offset E.h x
lemma strut_pos(E:Env) (x:ℕ):0< strut E x:=
 add_pos_of_pos_of_nonneg E.pos (offset_nonneg _ _)
lemma beam_pos(E:Env) (x:ℕ):0< beam E x:=
 add_pos_of_pos_of_nonneg (by have:=E.pos;omega) (offset_nonneg _ _)
lemma component(E:Env) (x y:ℕ):
  Cell E (atoms (s x y)) (strut E x) (strut E y):=by
 have all(i j:ℕ):
   Cell E (items {slab (i,j)}) (strut E i) (strut E j):=by
  apply Cell.slab _ _ _ _ (strut_pos _ _) (strut_pos _ _)
  all_goals simp only[slab,edge,Edge.len,strut,offset,Env.U,Nat.cast_one,one_mul];ring
 simp only[atoms,build,s,Multiset.map_singleton]
 rcases le_total x y with h|h
 ·rw[min_eq_left h,max_eq_right h]
  exact all x y
 ·rw[min_eq_right h,max_eq_left h]
  exact(all y x).transpose
def bit(x y:ℕ):=(x+y)%2
def right(x y:ℕ):Slab:=
 ⟨⟨6,y/512,y%512+bit x y⟩,⟨2,y/512,y%512⟩⟩
def upper(x y:ℕ):Slab:=
 ⟨⟨8,x/512+y/512,x%512+y%512+bit x y⟩,⟨6,x/512,x%512+bit x y⟩⟩
def pad(x y:ℕ):Multiset Slab:={right x y}+{upper x y}
lemma good_pad{x y:ℕ} (hx:Small x) (hy:Small y) (par:x%2=0∨y%2=0):
  Good (pad x y):=by
 have:=Small.bounds hx
 have:=Small.bounds hy
 simp only[pad,good_add,good_one,Slab.Valid,Edge.Valid,right,upper,bit]
 omega
def side(E:Env) (x y:ℕ):=8*E.U+offset E.h x+offset E.h y+(bit x y:ℤ)
def trim(E:Env) (x b:ℕ):=6*E.U+offset E.h x+(b:ℤ)
lemma trim_pos(E:Env) (x b:ℕ):0< trim E x b:=by
 have:=E.pos
 have:=offset_nonneg E.h x
 unfold trim
 omega
lemma side_pos(E:Env) (x y:ℕ):0< side E x y:=by
 have:=E.pos
 have:=offset_nonneg E.h x
 have:=offset_nonneg E.h y
 unfold side
 omega
lemma right_cell(E:Env) (x y:ℕ):
  Cell E (items {right x y}) (trim E y (bit x y)) (beam E y):=by
 apply Cell.slab _ _ _ _ (trim_pos _ _ _) (beam_pos _ _)
 all_goals
  simp only[right,Edge.len,trim,beam,Env.U,offset]
  push_cast
  ring
lemma upper_cell(E:Env) (x y:ℕ):
  Cell E (items {upper x y}) (side E x y) (trim E x (bit x y)):=by
 apply Cell.slab _ _ _ _ (side_pos _ _ _) (trim_pos _ _ _)
 all_goals
  simp only[upper,Edge.len,side,trim,Env.U,offset]
  push_cast
  ring
lemma Scene.padOut{E:Env} {m:Multiset Obj} {x y:ℕ}
  (p:Scene E m (ink (pBox (beam E x) (beam E y)))):
  Done E (m+items (pad x y)):=by
 have a:=(right_cell E x y).put (beam E x) (side E x y) 0 (beam E y)
  (by unfold beam trim side;ring) (zero_add _)
 have b:=(upper_cell E x y).put 0 (side E x y) (beam E y) (side E x y)
  (zero_add _) (by unfold beam trim side;ring)
 rw[pad,items_add]
 apply Scene.square _ (side_pos E x y)
 apply(p.add (a.add b)).ident
 intro F
 simp only[Pi.add_apply,ink,mass,pBox]
 ring
end Sy
namespace Sy
open Pt Sw
open Gd (Slab pBox)
def rows(a b c d y:ℕ):=s a 0+s b 0+s c y+s d y
def cross(x y:ℕ):=rows 0 x 0 x y
lemma rows_scene(E:Env) (a b c d x y:ℕ)
  (ab:offset E.h a+offset E.h b=offset E.h x)
  (cd:offset E.h c+offset E.h d=offset E.h x):
  Scene E (atoms (rows a b c d y)) (ink (pBox (beam E x) (beam E y))):=by
 have one:=(component E a 0).put 0 (strut E a) 0 E.U
  (zero_add _) (by simp[strut])
 have two:=(component E b 0).put (strut E a) (beam E x) 0 E.U
  (by unfold strut beam;omega) (by simp[strut])
 have three:=(component E c y).put 0 (strut E c) E.U (beam E y)
  (zero_add _) (by unfold strut beam;omega)
 have four:=(component E d y).put (strut E c) (beam E x) E.U (beam E y)
  (by unfold strut beam;omega) (by unfold strut beam;omega)
 simp only[rows,atoms_add]
 apply(((one.add two).add three).add four).ident
 intro F
 simp only[Pi.add_apply,ink,pBox,mass]
 ring
lemma cross_scene(E:Env) (x y:ℕ):
  Scene E (atoms (cross x y)) (ink (pBox (beam E x) (beam E y))):=
 rows_scene E 0 x 0 x x y (by simp) (by simp)
lemma good_cross{x y:ℕ} (hx:Small x) (hy:Small y) (he:x%2=0∨y%2=0):
  Good (build (cross x y)):=by
 have q:=Small.zero
 simp only[cross,rows,build_add,good_add]
 exact⟨⟨⟨good_s q q (.inl rfl),good_s hx q (.inr rfl)⟩,
  good_s q hy (.inl rfl)⟩,good_s hx hy he⟩
def Realizable(a b:Counts):Prop:=
 ∃A B:Slots,∃G:Multiset Slab,
  codes A=a∧codes B=b∧Good (build A)∧Good (build B)∧Good G∧
  ∀E:Env,Done E (atoms A+items G)∧Done E (atoms B+items G)
lemma row_real{x y z:ℕ} (hx:Small x) (hy:Small y) (hs:Small (x+y))
  (hz:Small z) (e:Legal x y z):Realizable (rowA x y z) (rowB x y z):=by
 have h:=Small.zero
 have xs:x%2=0∨z%2=0:=by unfold Legal at e;omega
 have ys:y%2=0∨z%2=0:=by unfold Legal at e;omega
 have zs:(x+y)%2=0∨z%2=0:=by omega
 refine⟨rows x y 0 (x+y) z,rows 0 (x+y) x y z,pad (x+y) z,
  by simp[rows,rowA],by simp[rows,rowB],?_,?_,good_pad hs hz zs,?_⟩
 ·simp only[rows,build_add,good_add]
  exact⟨⟨⟨good_s hx h (.inr rfl),good_s hy h (.inr rfl)⟩,
   good_s h hz (.inl rfl)⟩,good_s hs hz zs⟩
 ·simp only[rows,build_add,good_add]
  exact⟨⟨⟨good_s h h (.inr rfl),good_s hs h (.inr rfl)⟩,
   good_s hx hz xs⟩,good_s hy hz ys⟩
 ·intro E
  have a:=(offset_add E.h hx hy).symm
  exact⟨(rows_scene E x y 0 (x+y) (x+y) z a (by simp)).padOut,
   (rows_scene E 0 (x+y) x y (x+y) z (by simp) a).padOut⟩
lemma square_real{x:ℕ} (hx:Small x) (e:x%2=0):
  Realizable (plains x) (cutSquare x):=by
 refine⟨s 0 0+s 0 0+s x x+s x x,cross x x,0,
  by simp[plains],by simp[cross,rows,cutSquare],?_,good_cross hx hx (.inl e),
  good_zero,?_⟩
 ·simp only[build_add,good_add]
  have j:=good_s Small.zero Small.zero (.inl rfl)
  have k:=good_s hx hx (.inl e)
  exact⟨⟨⟨j,j⟩,k⟩,k⟩
 ·intro E
  have t:items 0=0:=Multiset.map_zero _
  rw[t,add_zero,add_zero]
  have a:=(component E 0 0).square
  have b:=(component E x x).square
  constructor
  ·simp only[atoms_add]
   exact((a.add a).add b).add b
  ·exact(cross_scene E x x).square (beam_pos _ _)
lemma realizable{a b:Counts} (L:Ledger 512 a b):Realizable a b:=by
 induction L with
 | empty=>
  refine⟨0,0,0,codes_zero,codes_zero,by simp,by simp,good_zero,?_⟩
  intro E
  simpa only[atoms,build_zero,items,Multiset.map_zero,zero_add] using
   And.intro (Done.zero E) (Done.zero E)
 | addRows x y z hx hy hs hz e=>exact row_real hx hy hs hz e
 | square x hx e=>exact square_real hx e
 | combine l r p q=>
  obtain⟨A,B,G,rfl,rfl,a,b,g,k⟩:=p
  obtain⟨C,D,H,rfl,rfl,c,d,h,t⟩:=q
  refine⟨A+C,B+D,G+H,codes_add _ _,codes_add _ _,by simp[a,c],
   by simp[b,d],by simp[g,h],?_⟩
  intro E
  simp only[atoms_add,items_add]
  constructor
  ·rw[add_add_add_comm]
   exact(k E).1.add (t E).1
  ·rw[add_add_add_comm]
   exact(k E).2.add (t E).2
 | reverse _ p=>
  obtain⟨A,B,G,rfl,rfl,a,b,g,k⟩:=p
  exact⟨B,A,G,rfl,rfl,b,a,g,fun E=>(k E).symm⟩
end Sy
namespace Sy
open Pt Sw Mo Ob
open Gd (pBox)
def ringSlots(x y:ℕ):=s x 0+s 0 y+s x 0+s 0 y
def chip(h i:ℕ):=4*h+i
def u(i:ℕ):=evenSide (2048+i)
def v(i:ℕ):=oddSide (2048+i)
lemma u_small{i:ℕ} (hi:i<=107):Small (u i):=by
 exact⟨4,i+(2048+i)%2,by decide,by omega,by unfold u evenSide;omega⟩
lemma v_small{i:ℕ} (hi:i<=107):Small (v i):=by
 exact⟨4,i+1-(2048+i)%2,by decide,by omega,by unfold v oddSide;omega⟩
lemma u_even(i:ℕ):u i%2=0:=by unfold u evenSide;omega
lemma arms_good{i:ℕ} (hi:i<=107):Good (build (ringSlots (u i) (v i))):=by
 have a:=good_s (u_small hi) Small.zero (.inr rfl)
 have b:=good_s Small.zero (v_small hi) (.inl rfl)
 simp only[ringSlots,build_add,good_add]
 exact⟨⟨⟨a,b⟩,a⟩,b⟩
lemma center_scene(E:Env) {i:ℕ} (hi:i<=107):
  Scene E (input (chip E.h i))
   (ink ⟨E.U,strut E (u i),E.U,strut E (v i)⟩):=by
 have a:offset E.h (u i)=4*(E.h:ℤ)+((i+(2048+i)%2:ℕ):ℤ):=by
  have e:u i=2048+(i+(2048+i)%2):=by unfold u evenSide;omega
  rw[e,offset_center _ _ (by omega)]
 have b:offset E.h (v i)=4*(E.h:ℤ)+((i+1-(2048+i)%2:ℕ):ℤ):=by
  have e:v i=2048+(i+1-(2048+i)%2):=by unfold v oddSide;omega
  rw[e,offset_center _ _ (by omega)]
 have:=E.hp
 apply Scene.center
 ·simp only[strut,Rect.Proper,a,b]
  omega
 ·by_cases h:(2048+i)%2=0
  ·exact⟨true,by simp only[strut,a,b,wd,ht,chip,if_true];omega⟩
  ·exact⟨false,by simp[strut,a,b,wd,ht,chip];omega⟩
lemma arms_scene(E:Env) {i:ℕ} (hi:i<=107):
  Scene E (atoms (ringSlots (u i) (v i))+input (chip E.h i))
   (ink (pBox (beam E (u i)) (beam E (v i)))):=by
 have a:=(component E (u i) 0).put 0 (strut E (u i)) 0 E.U
  (zero_add _) (by simp[strut])
 have b:=(component E 0 (v i)).put (strut E (u i)) (beam E (u i)) 0 (strut E (v i))
  (by simp only[strut,beam,offset_zero];omega) (zero_add _)
 have c:=(component E (u i) 0).put E.U (beam E (u i)) (strut E (v i)) (beam E (v i))
  (by unfold strut beam;omega) (by simp only[strut,beam,offset_zero];omega)
 have d:=(component E 0 (v i)).put 0 E.U E.U (beam E (v i))
  (by simp[strut]) (by unfold strut beam;omega)
 simp only[ringSlots,atoms_add]
 apply((((a.add b).add c).add d).add (center_scene E hi)).ident
 intro F
 simp only[Pi.add_apply,ink,mass,pBox]
 ring
end Sy

-- Pair the leftover labels with area 2 mod 4. Sparsity bounds each gap.
namespace Asm
open Finset
def Half(k:ℕ):=k%4=1∨k%4=2
def Light(k:ℕ):=k%4=0∨k%4=3
def Alw(A:Lbl):Prop:=
 (∃k,Light k∧A={k})∨
 ∃k l,Half k∧Half l∧k< l∧l<=k+100∧A={k,l}
def Close(s:Lbl):Prop:=
 ∀k∈s,∀l∈s,k< l->Half k->Half l->
 (∀i∈s,k< i->i< l->¬ Half i)->l<=k+100
def Sparse(s:Lbl):Prop:=
 ∀k∈s,∀l∈s,k+100< l->(Icc k (k+100) \ s).card<=19
lemma Sparse.close{s:Lbl} (sp:Sparse s):Close s:=by
 intro k hk l hl lt hn _ between
 by_contra! h
 let f:=fun i:ℕ=>k+4*i
 have inj:Function.Injective f:=by
  intro i j he
  dsimp[f] at he
  omega
 have sub:(Icc 1 20).image f⊆Icc k (k+100) \ s:=by
  intro w hw
  obtain⟨i,hi,rfl⟩:=mIm.mp hw
  obtain⟨lo,up⟩:=mIc.mp hi
  dsimp[f]
  refine mSd.mpr ⟨mIc.mpr ⟨by omega,by omega⟩,?_⟩
  intro bad
  apply between _ bad (by omega) (by omega)
  unfold Half at*
  omega
 have e:=(cLc sub).trans (sp k hk l hl h)
 rw[card_image_of_injective _ inj,Nat.card_Icc] at e
 omega
lemma light_vol{k:ℕ} (h:Light k):vol k%4=0:=by
 unfold Light at h
 rw[vol_mod,if_pos h]
lemma half_vol{k:ℕ} (h:Half k):vol k%4=2:=by
 unfold Half at h
 rw[vol_mod,if_neg (by omega:¬ (k%4=0∨k%4=3))]
lemma close_erase{s:Lbl} (c:Close s) {x:ℕ} (lx:Light x):
  Close (s.erase x):=by
 intro k hk l hl lt ak al middle
 apply c k (mem_erase.mp hk).2 l (mem_erase.mp hl).2 lt ak al
 intro i hi h1 h2 h3
 have ne:i≠x:=by unfold Half at h3;unfold Light at lx;omega
 exact middle i (mem_erase.mpr ⟨ne,hi⟩) h1 h2 h3
lemma close_min{s:Lbl} (c:Close s) {x:ℕ} (m:∀i∈s,x<=i):
  Close (s.erase x):=by
 intro k hk l hl lt ak al middle
 apply c k (mem_erase.mp hk).2 l (mem_erase.mp hl).2 lt ak al
 intro i hi h1 h2
 have:=m k (mem_erase.mp hk).2
 exact middle i (mem_erase.mpr ⟨by omega,hi⟩) h1 h2
lemma eraseArea{s:Lbl} {x:ℕ} (hx:x∈s):
  area s=vol x+area (s.erase x):=by
 simpa only[insert_erase hx] using
  (area_insert (s:=s.erase x) (k:=x) (notMem_erase x s))
lemma grouped(s:Lbl) (c:Close s) (a:4∣area s):
  ∃P:Family,Part Alw s P:=by
 induction s using Finset.strongInductionOn with
 | _ s ih=>
  by_cases lg:∃x∈s,Light x
  ·obtain⟨x,hx,lx⟩:=lg
   have ea:=eraseArea hx
   have ev:=light_vol lx
   obtain⟨P,p⟩:=ih (s.erase x) (erase_ssubset hx) (close_erase c lx) (by omega)
   have good:Alw {x}:=.inl ⟨x,lx,rfl⟩
   have n:=(unitPart (singleton_nonempty x) good).join p
    (disjoint_singleton_left.mpr (notMem_erase x s))
   exact⟨_,by simpa only[singleton_union,insert_erase hx] using n⟩
  have onlyHalf:∀x∈s,Half x:=by
   intro x hx
   have hn:¬ Light x:=fun he=>lg ⟨x,hx,he⟩
   unfold Light at hn
   unfold Half
   omega
  rcases eq_empty_or_nonempty s with hs|hs
  ·subst s
   exact⟨∅,emptyPart _⟩
  let x:=s.min' hs
  have hx:x∈s:=min'_mem _ _
  have low:∀i∈s,x<=i:=fun i hi=>min'_le _ i hi
  let t:=s.erase x
  have dx:=eraseArea hx
  have vx:=half_vol (onlyHalf x hx)
  have nt:t.Nonempty:=by
   rcases Finset.eq_empty_or_nonempty t with e|ne
   ·change area s=vol x+area t at dx
    rw[e,show area ∅=0 by simp[area]] at dx
    omega
   exact ne
  let y:=t.min' nt
  have hy:y∈t:=min'_mem _ _
  have hys:y∈s:=(mem_erase.mp hy).2
  have ne:y≠x:=(mem_erase.mp hy).1
  have ly:∀i∈t,y<=i:=fun i hi=>min'_le _ i hi
  have lt:=lt_of_le_of_ne (low y hys) (Ne.symm ne)
  have gap:y<=x+100:=by
   apply c x hx y hys lt (onlyHalf x hx) (onlyHalf y hys)
   intro i hi e f _
   exact(Nat.not_lt_of_ge (ly i (mem_erase.mpr ⟨Ne.symm e.ne,hi⟩))) f
  have sub:t.erase y ⊂ s:=lt_trans (erase_ssubset hy) (erase_ssubset hx)
  have dy:=eraseArea hy
  have vy:=half_vol (onlyHalf y hys)
  have rest:4∣area (t.erase y):=by
   change area s=vol x+area t at dx
   omega
  obtain⟨P,p⟩:=ih (t.erase y) sub (close_min (close_min c low) ly) rest
  have good:Alw {x,y}:=.inr ⟨x,y,onlyHalf x hx,onlyHalf y hys,lt,gap,rfl⟩
  have d:Disjoint ({x,y}:Lbl) (t.erase y):=by
   apply disjoint_insert_left.mpr
   exact⟨fun e=>notMem_erase x s (mem_erase.mp e).2,
       disjoint_singleton_left.mpr (notMem_erase y t)⟩
  have n:=(unitPart (insert_nonempty _ _) good).join p d
  have eq:({x,y}:Lbl)∪t.erase y=s:=by
   rw[insert_union,singleton_union,insert_erase hy]
   exact insert_erase hx
  rw[eq] at n
  exact⟨_,n⟩
lemma sparse_groups(s:Lbl) (sp:Sparse s) (a:4∣area s):
  ∃P:Family,Part Alw s P:=grouped s sp.close a
end Asm
namespace Sy
open Asm Sw
open Gd (Slab)
def Coupled(a b:Counts) (I:Env->Multiset Obj):Prop:=
 ∃A B:Slots,∃G:Multiset Slab,
  codes A=a∧codes B=b∧Good (build A)∧Good (build B)∧Good G∧
  ∀E:Env,Done E (atoms A+items G+I E)∧Done E (atoms B+items G)
def Universal(I:Env->Multiset Obj):Prop:=
 ∃M:Multiset Slab,Good M∧
  ∀E:Env,Done E (items M)∧Done E (items M+I E)
def bring(i:ℕ) (E:Env):=input (chip E.h i)
variable{a b c d:Counts} {I J:Env->Multiset Obj}
lemma of_ledger(h:Ledger 512 a b):Coupled a b (fun _=>0):=by
 obtain⟨A,B,G,rfl,rfl,x,y,z,k⟩:=realizable h
 exact⟨A,B,G,rfl,rfl,x,y,z,fun E=>by simpa only[add_zero] using k E⟩
lemma of_center{i:ℕ} (hi:i<=107):
  Coupled (arms (2048+i)) (grid (2048+i)) (bring i):=by
 have e:(u i)%2=0∨(v i)%2=0:=.inl (u_even i)
 have p:=u_small hi
 have q:=v_small hi
 refine⟨ringSlots (u i) (v i),cross (u i) (v i),pad (u i) (v i),
  by simp[ringSlots,arms,u,v],?_,arms_good hi,good_cross p q e,good_pad p q e,?_⟩
 ·simp only[cross,rows,codes_add,codes_s,grid,u,v]
  abel
 ·intro E
  refine⟨?_,(cross_scene E _ _).padOut⟩
  rw[add_right_comm]
  exact(arms_scene E hi).padOut
lemma Coupled.add(h:Coupled a b I) (g:Coupled c d J):
  Coupled (a+c) (b+d) (fun E=>I E+J E):=by
 obtain⟨A,B,G,rfl,rfl,a,b,g₁,k⟩:=h
 obtain⟨C,D,H,rfl,rfl,c,d,h,t⟩:=g
 refine⟨A+C,B+D,G+H,codes_add _ _,codes_add _ _,by simp[a,c],
  by simp[b,d],by simp[g₁,h],?_⟩
 intro E
 simp only[atoms_add,items_add]
 constructor
 ·rw[add_add_add_comm (atoms A),add_add_add_comm]
  exact(k E).1.add (t E).1
 ·rw[add_add_add_comm]
  exact(k E).2.add (t E).2
lemma Coupled.matching(p:Coupled a b I) (eq:a=b):Universal I:=by
 obtain⟨A,B,G,rfl,rfl,ha,_,hg,k⟩:=p
 have e:=code_inj eq
 subst B
 refine⟨build A+G,by simp[ha,hg],?_⟩
 intro E
 rw[items_add]
 exact(k E).symm
lemma single_inventory{i:ℕ} (hi:i<8) (li:Light i):Universal (bring i):=by
 obtain⟨a,b,ledger,eq⟩:=one_oblong (2048+i) (by unfold Light at li;omega)
 rw[show 2*((2048+i)/8)=512 by omega] at ledger
 have p:=((of_ledger ledger).add (of_center (i:=i) (by omega))).matching eq
 simpa only[zero_add] using p
lemma pair_inventory{i j:ℕ} (hi:i<8) (pi:Half i) (pj:Half j)
  (lt:i< j) (gap:j<=i+100):
  Universal (fun E=>bring i E+bring j E):=by
 obtain⟨a,b,ledger,eq⟩:=two_oblongs (2048+i) (2048+j)
  (by unfold Half at pi;omega) (by unfold Half at pj;omega) (by omega) (by omega)
 rw[show 2*((2048+i)/8)=512 by omega] at ledger
 have p:=(((of_ledger ledger).add (of_center (i:=i) (by omega))).add
  (of_center (i:=j) (by omega))).matching eq
 simpa only[zero_add] using p
end Sy
namespace Sy
open Asm Finset Mo
open Gd (Slab)
abbrev Kind:=ℕ×ℕ
def Admissible(p:Kind):Prop:=
 p.1<8∧((Light p.1∧p.2=p.1)∨
  (Half p.1∧Half p.2∧p.1< p.2∧p.2<=p.1+100))
def kinds:Fs Kind:=by
 classical
 exact(range 8×ˢrange 108).filter Admissible
@[simp] lemma mem_kinds{p:Kind}:p∈kinds↔Admissible p:=by
 classical
 simp only[kinds,mFi,mPr,mRg]
 refine⟨And.right,fun h=>⟨⟨h.1,?_⟩,h⟩⟩
 rcases h with⟨hi,⟨_,e⟩|⟨_,_,_,e⟩⟩<;>omega
def demand(p:Kind) (E:Env):Multiset Obj:=
 if p.1=p.2 then bring p.1 E else bring p.1 E+bring p.2 E
def target(p:Kind) (h:ℕ):Lbl:={chip h p.1,chip h p.2}
lemma family{p:Kind} (hp:p∈kinds):Universal (demand p):=by
 obtain⟨hi,h⟩:=mem_kinds.mp hp
 rcases h with⟨light,e⟩|⟨a,b,c,d⟩
 ·have t:demand p=bring p.1:=by funext E;exact if_pos e.symm
  rw[t];exact single_inventory hi light
 ·have t:demand p=(fun E=>bring p.1 E+bring p.2 E):=by
   funext E;exact if_neg (ne_of_lt c)
  rw[t];exact pair_inventory hi a b c d
lemma owner{a b:ℕ} {A:Lbl} (sub:A⊆Ioc a b)
  (ok:Alw A):
  ∃p∈kinds,∃t∈Icc (a/8) (b/8),target p (2*t)=A:=by
 rcases ok with⟨k,h,rfl⟩|⟨k,l,x,y,lt,le,rfl⟩
 ·have hr:=mem_Ioc.mp (sub (mem_singleton_self k))
  have e:chip (2*(k/8)) (k%8)=k:=by unfold chip;omega
  unfold Light at h
  refine⟨(k%8,k%8),mem_kinds.mpr ?_,k/8,mIc.mpr (by omega),?_⟩
  ·exact⟨by dsimp;omega,.inl ⟨by unfold Light;dsimp;omega,rfl⟩⟩
  ·simp[target,e]
 ·have hr:=mem_Ioc.mp (sub (mInS k {l}))
  have e:chip (2*(k/8)) (k%8)=k:=by unfold chip;omega
  have f:chip (2*(k/8)) (l-8*(k/8))=l:=by unfold chip;omega
  unfold Half at x y
  refine⟨(k%8,l-8*(k/8)),mem_kinds.mpr ?_,k/8,mIc.mpr (by omega),?_⟩
  ·refine⟨?_,.inr ⟨?_,?_,?_,?_⟩⟩<;>simp only[Half]<;>omega
  ·simp only[target,e,f]
lemma Alloc.append{α:Type} {F:α->Lbl->Prop} {m n:Multiset α}
  {X Y:Lbl} (h:Alloc F m X) (q:Alloc F n Y) (d:Disjoint X Y):
  Alloc F (m+n) (X∪Y):=by
 induction h with
 | empty=>simpa using q
 | @add b l U V u v e ih=>
  obtain⟨du,dv⟩:=disjoint_union_left.mp d
  rw[Multiset.cons_add,union_assoc]
  exact .add u (ih dv) (disjoint_union_right.mpr ⟨e,du⟩)
lemma bring_alloc(E:Env) (i:ℕ):Alloc (Filled E) (bring i E) {chip E.h i}:=by
 have h:Filled E (Sum.inr (chip E.h i)) {chip E.h i}:=rfl
 have e:=Alloc.add h Alloc.empty (disjoint_empty_right _)
 rw[union_empty] at e
 exact e
lemma demand_alloc(E:Env) (p:Kind):
  Alloc (Filled E) (demand p E) (target p E.h):=by
 unfold demand target
 split
 next e=>simpa only[e,insert_eq_of_mem (mem_singleton_self _)] using bring_alloc E p.2
 next e=>
  have d:Disjoint ({chip E.h p.1}:Lbl) {chip E.h p.2}:=by
   simp[chip,e]
  simpa only[singleton_union] using(bring_alloc E p.1).append (bring_alloc E p.2) d
def Accepted(p:Kind) (h:ℕ) (H:Lbl):Prop:=
 Can 0 H∧(Disjoint H (target p h)->Can 0 (H∪target p h))
lemma accepted{p:Kind} {E:Env} {M:Multiset Slab} {H:Lbl}
  (ready:Done E (items M)∧Done E (items M+demand p E))
  (fill:Alloc (Filled E) (items M) H):Accepted p E.h H:=
 ⟨ready.1 fill,fun d=>ready.2 (fill.append (demand_alloc E p) d)⟩
end Sy
namespace Sy
open Asm Finset Mo
open Gd (Slab)
lemma enumerate(M:Multiset Slab):
  ∃I:Ns,∃w:ℕ->Slab,I.val.map w=M:=by
 induction M using Multiset.induction_on with
 | empty=>
  exact⟨∅,fun _=>right 0 0,Multiset.map_zero _⟩
 | cons a M ih=>
  obtain⟨I,w,rfl⟩:=ih
  let n:=I.sup id+1
  have fresh:n∉I:=by
   intro h
   have t:n<=I.sup id:=Finset.le_sup (f:=id) h
   exact Nat.not_succ_le_self _ t
  let v:=fun i=>if i=n then a else w i
  refine⟨insert n I,v,?_⟩
  have e:I.val.map v=I.val.map w:=by
   apply Multiset.map_congr rfl
   intro i hi
   exact if_neg (show i≠n from fun e=>fresh (e ▸ hi))
  rw[insert_val_of_notMem fresh,Multiset.map_cons,e]
  simp[v]
structure Inventory(p:Kind) (I:Ns) (w:ℕ->Slab):Prop where
 valid:∀j∈I,(w j).Valid
 ready:∀E:Env,Done E (items (I.val.map w))∧
  Done E (items (I.val.map w)+demand p E)
lemma inventory{p:Kind} (hp:p∈kinds):
  ∃I w,Inventory p I w:=by
 obtain⟨M,h,k⟩:=family hp
 obtain⟨I,w,rfl⟩:=enumerate M
 refine⟨I,w,?_,k⟩
 intro j hj
 exact h (w j) (Multiset.mem_map.mpr ⟨j,hj,rfl⟩)
lemma fixed:
  ∃I:Kind->Ns,∃w:Kind->ℕ->Slab,∃B:ℕ,
   ∀p∈kinds,Inventory p (I p) (w p)∧(I p).card<=B:=by
 classical
 have h(p:Kind):∃I w,p∈kinds->Inventory p I w:=by
  by_cases hp:p∈kinds
  ·obtain⟨I,w,g⟩:=inventory hp
   exact⟨I,w,fun _=>g⟩
  ·exact⟨∅,fun _=>right 0 0,fun r=>(hp r).elim⟩
 choose I w v using h
 exact⟨I,w,kinds.sup (fun i=>(I i).card),fun p hp=>
  ⟨v p hp,le_sup (f:=fun i=>(I i).card) hp⟩⟩
lemma Inventory.apply{p:Kind} {I:Ns} {w:ℕ->Slab} (a:Inventory p I w)
  (E:Env) (G:ℕ->Lbl) (sep:(I:Set ℕ).PairwiseDisjoint G)
  (packed:∀j∈I,Pck (G j) ((w j).frame E.d E.h E.r)):
  Accepted p E.h (I.biUnion G):=by
 apply accepted (a.ready E)
 unfold items
 rw[Multiset.map_map]
 exact Alloc.from_set I _ G packed sep
end Sy

-- Select offsets in integer progressions and count the excluded values.
namespace Pe
open Finset
open scoped Classical
lemma countGaps(S:Zs) (a w:ℤ) (ha:0< a) (hw:0<=w)
  (gap:∀i∈S,∀j∈S,a*(i-j)<=w):
  a*(S.card:ℤ)<=a+w:=by
 by_cases ne:S.Nonempty
 ·let i:=S.min' ne
  let j:=S.max' ne
  have hi:i∈S:=S.min'_mem ne
  have hj:j∈S:=S.max'_mem ne
  have ij:i<=j:=S.min'_le _ hj
  have sub:S⊆Icc i j:=fun z hz=>mIc.mpr ⟨S.min'_le z hz,S.le_max' z hz⟩
  have c:=cLc sub
  rw[Int.card_Icc] at c
  have c':(S.card:ℤ)<=j+1-i:=by omega
  have b:=mlL c' ha.le
  linarith[gap j hj i hi]
 ·rw[nEm.mp ne]
  simp only[card_empty,Nat.cast_zero,mul_zero]
  omega
lemma weightedUnion{ι β:Type} [DecidableEq β]
  (S:Fs ι) (f:ι->Fs β) (a b:ℤ) (ha:0<=a)
  (cap:∀i∈S,a*((f i).card:ℤ)<=b):
  a*((S.biUnion f).card:ℤ)<=(S.card:ℤ)*b:=by
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert i S hi ih=>
  rw[biUnion_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  have c:(((f i∪S.biUnion f).card:ℕ):ℤ)<=
    ((f i).card:ℤ)+((S.biUnion f).card:ℤ):=by
   exact_mod_cast card_union_le (f i) (S.biUnion f)
  have ci:=cap i (mInS _ _)
  have cs:=ih (fun j hj=>cap j (mInM hj))
  linarith[mlL c ha]
def mark(D x h r:ℤ):ℤ:=x*(D*h-r)
def Hit(D F x y h j r s:ℤ):Prop:=
 -F*D<=mark D x h r-mark D y j s∧
  mark D x h r-mark D y j s<=F*D
structure Obs where
 x:ℤ
 y:ℤ
 dom:Zs
 old:ℤ->ℤ
def Bounded(D L C:ℤ) (o:Obs):Prop:=
 L<=o.x∧o.x<=C*D∧L<=o.y∧
  ∀j∈o.dom,0<=o.old j∧o.old j<=D
def forbidden(D F h:ℤ) (R:Zs) (o:Obs):Zs:=
 o.dom.biUnion fun j=>R.filter fun r=>Hit D F o.x o.y h j r (o.old j)
lemma mem_forbidden{D F h r:ℤ} {R:Zs} {o:Obs}:
  r∈forbidden D F h R o↔
   r∈R∧∃j∈o.dom,Hit D F o.x o.y h j r (o.old j):=by
 simp only[forbidden,mBU,mFi]
 constructor
 ·rintro⟨j,hj,hr,hp⟩
  exact⟨hr,j,hj,hp⟩
 ·rintro⟨hr,j,hj,hp⟩
  exact⟨j,hj,hr,hp⟩
lemma fixedSite(D F x y h j s:ℤ) (R:Zs)
  (hD:0< D) (hF:0<=F) (hx:0< x):
  x*((R.filter fun r=>Hit D F x y h j r s).card:ℤ)<=x+2*F*D:=by
 apply countGaps _ _ _ hx (mnn (by omega) hD.le)
 intro r hr t ht
 have ce:=(mFi.mp hr).2.1
 have de:=(mFi.mp ht).2.2
 unfold mark at ce de
 linarith
lemma oldSpan{D F x y h j k r t s u:ℤ}
  (hx:0< x) (hy:0< y)
  (hr:0<=r) (ht:t<=D) (hs:s<=D) (hu:0<=u)
  (a:Hit D F x y h j r s) (b:Hit D F x y h k t u):
  (y*D)*(j-k)<=(x+y+2*F)*D:=by
 have ce:=a.1
 have de:=b.2
 unfold mark at ce de
 have x1:=mlL (show t-r<=D by omega) hx.le
 have y1:=mlL (show s-u<=D by omega) hy.le
 linarith
lemma pairCountRaw(D F h:ℤ) (R:Zs) (o:Obs)
  (hD:0< D) (hF:0<=F) (hx:0< o.x) (hy:0< o.y)
  (hr:∀r∈R,0<=r∧r<=D)
  (hs:∀j∈o.dom,0<=o.old j∧o.old j<=D):
  o.y*(o.x*((forbidden D F h R o).card:ℤ))<=
   (o.x+2*o.y+2*F)*(o.x+2*F*D):=by
 let f:=fun j=>R.filter fun r=>Hit D F o.x o.y h j r (o.old j)
 let T:=o.dom.filter fun j=>(f j).Nonempty
 have eq:forbidden D F h R o=T.biUnion f:=by
  ext r
  constructor
  ·intro h1
   obtain⟨j,hj,hf⟩:=mBU.mp h1
   exact mBU.mpr ⟨j,mFi.mpr ⟨hj,⟨r,hf⟩⟩,hf⟩
  ·intro h1
   obtain⟨j,hj,hf⟩:=mBU.mp h1
   exact mBU.mpr ⟨j,(mFi.mp hj).1,hf⟩
 have short:o.y*(T.card:ℤ)<=o.x+2*o.y+2*F:=by
  have lengths:o.y*D*(T.card:ℤ)<=o.y*D+(o.x+o.y+2*F)*D:=by
   apply countGaps _ _ _ (mps hy hD) (mnn (by omega) hD.le)
   intro j hj k hk
   obtain⟨jo,r,rf⟩:=mFi.mp hj
   obtain⟨ko,t,tf⟩:=mFi.mp hk
   obtain⟨rr,a⟩:=mFi.mp rf
   obtain⟨tr,b⟩:=mFi.mp tf
   exact oldSpan hx hy (hr r rr).1 (hr t tr).2 (hs j jo).2 (hs k ko).1 a b
  apply Int.le_of_mul_le_mul_left _ hD
  linarith
 have one:o.x*((T.biUnion f).card:ℤ)<=
   (T.card:ℤ)*(o.x+2*F*D):=
  weightedUnion T f _ _ hx.le (fun j _=>fixedSite D F o.x o.y h j (o.old j) R hD hF hx)
 rw[eq]
 have pos:0<=o.x+2*F*D:=
  add_nonneg hx.le (mnn (by omega) hD.le)
 linarith[mlL one hy.le,mlR short pos]
lemma pairCount(D F h L C:ℤ) (R:Zs) (o:Obs)
  (hD:0< D) (hF:0<=F) (hL:0< L)
  (hr:∀r∈R,0<=r∧r<=D) (ho:Bounded D L C o):
  L*((forbidden D F h R o).card:ℤ)<=(3+2*F)*(C+2*F)*D:=by
 obtain⟨xl,xu,yl,hs⟩:=ho
 have hx:0< o.x:=hL.trans_le xl
 have hy:0< o.y:=hL.trans_le yl
 have pxy:=mps hx hy
 have a:L*(o.x+2*o.y+2*F)<=(3+2*F)*(o.x*o.y):=by
  have xy:L<=o.x*o.y:=
   xl.trans (by simpa using mlL (show 1<=o.y by omega) hx.le)
  linarith[mlR xl hy.le,mlL yl hx.le,
   mlL xy hF]
 have b:o.x+2*F*D<=(C+2*F)*D:=by linarith
 have ab:=mll a b (add_nonneg hx.le (mnn (by omega) hD.le))
  (mnn (by omega) pxy.le)
 have both:=mlL (pairCountRaw D F h R o hD hF hx hy hr hs) hL.le
 apply Int.le_of_mul_le_mul_left _ pxy
 linarith
def banned{ι:Type} (D F h:ℤ) (R:Zs)
  (I:Fs ι) (o:ι->Obs):Zs:=I.biUnion (fun i=>forbidden D F h R (o i))
def pick(R B:Zs):ℤ:=
 if ok:(R \ B).Nonempty then(R \ B).min' ok else 0
lemma pick_spec(R B:Zs) (hc:B.card< R.card):
  pick R B∈R∧pick R B∉B∧∀r∈R,r∉B->pick R B<=r:=by
 obtain⟨r,hr,br⟩:=exists_mem_notMem_of_card_lt_card hc
 have ok:(R \ B).Nonempty:=⟨r,mSd.mpr ⟨hr,br⟩⟩
 rw[pick,dif_pos ok]
 obtain⟨a,b⟩:=mSd.mp ((R \ B).min'_mem ok)
 exact⟨a,b,fun t ht hb=>(R \ B).min'_le t (mSd.mpr ⟨ht,hb⟩)⟩
lemma available{ι:Type} (D F h L C:ℤ) (R:Zs) (I:Fs ι) (o:ι->Obs)
  (hD:0< D) (hF:0<=F) (hL:0< L)
  (hr:∀r∈R,0<=r∧r<=D) (ho:∀i∈I,Bounded D L C (o i))
  (room:(I.card:ℤ)*((3+2*F)*(C+2*F)*D)< L*(R.card:ℤ)):
  let r:=pick R (banned D F h R I o)
  r∈R∧∀i∈I,∀j∈(o i).dom,
   ¬Hit D F (o i).x (o i).y h j r ((o i).old j):=by
 let B:=banned D F h R I o
 have c:L*(B.card:ℤ)<=(I.card:ℤ)*((3+2*F)*(C+2*F)*D):=
  weightedUnion I _ _ _ hL.le fun i hi=>pairCount D F h L C R (o i) hD hF hL hr (ho i hi)
 have z:B.card< R.card:=by
  by_contra hn
  have h1:(R.card:ℤ)<=(B.card:ℤ):=by omega
  exact(c.trans_lt room).not_ge (mlL h1 hL.le)
 obtain⟨r,b,_⟩:=pick_spec R B z
 exact⟨r,fun i hi j hj ij=>
  b (mBU.mpr ⟨i,hi,mem_forbidden.mpr ⟨r,j,hj,ij⟩⟩)⟩
lemma hitShift{D F x y h j r s t u:ℤ} (step:x*t=y*u):
  Hit D F x y (h+t) (j+u) r s↔Hit D F x y h j r s:=by
 have e:mark D x (h+t) r-mark D y (j+u) s=mark D x h r-mark D y j s:=by
  unfold mark
  linear_combination D*step
 unfold Hit
 rw[e]
lemma hitBand{D F x y h j r s:ℤ}
  (hD:0< D) (hx:0< x) (hy:0< y)
  (hr:0<=r∧r<=D) (hs:0<=s∧s<=D) (a:Hit D F x y h j r s):
  -(x+y+F)<=x*h-y*j∧x*h-y*j<=x+y+F:=by
 rcases a with⟨b,c⟩
 unfold mark at b c
 have u:=mlL hr.2 hx.le
 have v:=mlL hs.2 hy.le
 have q:=mnn hx.le hr.1
 have w:=mnn hy.le hs.1
 constructor<;>apply Int.le_of_mul_le_mul_left _ hD<;>linarith
lemma sameSlope{D F x h j r s:ℤ}
  (hD:0< D) (hF:0<=F) (hx:2*F< x) (hj:h< j)
  (hr:0<=r) (hs:2*s<=D):¬ Hit D F x x h j r s:=by
 intro hit
 have hx0:0<=x:=by omega
 have c:=hit.1
 unfold mark at c
 have u:=mlL (show h+1<=j by omega) (mnn hx0 hD.le)
 have v:=mlL hs hx0
 have k:=mtR hx hD
 linarith[mnn hx0 hr]
end Pe
namespace Pe
open Finset
open scoped Classical
def Clear(C:Zs) (a b:ℤ):Prop:=
 ∀z∈C,(z< a∧z< b)∨(a< z∧b< z)
lemma Clear.symm{C:Zs} {a b:ℤ} (c:Clear C a b):Clear C b a:=
 fun z hz=>by rcases c z hz with h | h<;>omega
lemma Clear.mono{C B:Zs} {a b:ℤ} (c:Clear C a b) (sub:B⊆C):
  Clear B a b:=fun z hz=>c z (sub hz)
def Stable(P:ℤ) (C S:Zs) (f:ℤ->ℤ):Prop:=
 ∀a∈S,∀b,P∣b-a->Clear C a b->b∈S∧f a=f b
lemma Stable.multiply{P:ℤ} {C S:Zs} {f:ℤ->ℤ}
  (st:Stable P C S f) (Q:ℤ):Stable (P*Q) C S f:=
 fun a ha b hb hc=>st a ha b (dvd_trans (dvd_mul_right _ _) hb) hc
def Near(x y F h e:ℤ):Prop:=
 -(x+y+F)<=x*h-y*e∧x*h-y*e<=x+y+F
def zone(x y F e:ℤ):Zs:=
 let G:=x+y+F
 (Icc (min 0 (y*e-G)) (max 0 (y*e+G))).filter fun h=>Near x y F h e
lemma mem_zone{x y F e h:ℤ} (hx:0< x):
  h∈zone x y F e↔Near x y F h e:=by
 simp only[zone,mFi,mIc]
 refine⟨fun a=>a.2,fun n=>⟨?_,n⟩⟩
 unfold Near at n
 by_cases hz:0<=h
 ·have k:h<=x*h:=by simpa using mlR (show 1<=x by omega) hz
  omega
 ·have k:x*h<=h:=by simpa using mul_le_mul_of_nonpos_right (show 1<=x by omega) (le_of_not_ge hz)
  omega
lemma zoneCount(x y F e:ℤ) (hx:0< x) (hy:0< y) (hF:0<=F):
  ((zone x y F e).card:ℤ)<=3*x+2*y+2*F:=by
 have c:x*((zone x y F e).card:ℤ)<=x+2*(x+y+F):=by
  apply countGaps _ _ _ hx (by omega)
  intro i hi j hj
  have a:=((mem_zone hx).mp hi).2
  have b:=((mem_zone hx).mp hj).1
  linarith
 have k:=mlR (show 1<=x by omega)
  (inn (zone x y F e).card)
 linarith
def pull(F:ℤ) (o:Obs) (E:Zs):Zs:=
 E.biUnion (zone o.x o.y F)
lemma pullCount{D C F:ℤ} {o:Obs} (E:Zs)
  (hx:0< o.x) (hy:0< o.y) (hF:0<=F)
  (ux:o.x<=C*D) (uy:o.y<=C*D):
  ((pull F o E).card:ℤ)<=(E.card:ℤ)*(5*C*D+2*F):=by
 have h:=weightedUnion E (zone o.x o.y F) 1 (5*C*D+2*F) (by decide) (by
  intro e _
  linarith[zoneCount o.x o.y F e hx hy hF])
 simpa[pull] using h
lemma pivot{x y F e:ℤ} (hx:0< x) (hy:0< y) (hF:0<=F):
  let t:=y*e/x
  t∈zone x y F e∧x*t<=y*e∧y*e< x*t+x:=by
 have a:=ien (y*e) hx.ne'
 have b:=ielt (y*e) hx
 have c:=ied (y*e) x
 dsimp
 rw[mem_zone hx]
 unfold Near
 omega
private lemma leftOf{x y F h j e t:ℤ} (hx:0< x) (hy:0< y)
  (pt:x*t<=y*e) (a:h< t) (n:Near x y F h j) (q:¬Near x y F h e):
  j< e:=by
 unfold Near at n q
 have b:=mtL a hx
 by_contra! no
 have u:=mlL no hy.le
 omega
private lemma rightOf{x y F h j e t:ℤ} (hx:0< x) (hy:0< y)
  (pt:y*e< x*t+x) (a:t< h) (n:Near x y F h j) (q:¬Near x y F h e):
  e< j:=by
 unfold Near at n q
 have b:x*t+x<=x*h:=by
  simpa[mul_add] using mlL (show t+1<=h by omega) hx.le
 by_contra! no
 have u:=mlL no hy.le
 omega
lemma clearPull{F h h' j j':ℤ} {o:Obs} {E:Zs}
  (hx:0< o.x) (hy:0< o.y) (hF:0<=F)
  (c:Clear (pull F o E) h h')
  (n:Near o.x o.y F h j) (n':Near o.x o.y F h' j'):
  Clear E j j':=by
 intro e he
 have z:∀a,Near o.x o.y F a e->a∈pull F o E:=
  fun a ha=>mBU.mpr ⟨e,he,(mem_zone hx).mpr ha⟩
 have q:¬Near o.x o.y F h e:=by
  intro a
  have b:=c h (z h a)
  omega
 have q':¬Near o.x o.y F h' e:=by
  intro a
  have b:=c h' (z h' a)
  omega
 obtain⟨t0,t1,t2⟩:=pivot (e:=e) hx hy hF
 rcases c _ (mBU.mpr ⟨e,he,t0⟩) with left | right
 ·exact Or.inl ⟨rightOf hx hy t2 left.1 n q,rightOf hx hy t2 left.2 n' q'⟩
 ·exact Or.inr ⟨leftOf hx hy t1 right.1 n q,leftOf hx hy t1 right.2 n' q'⟩
lemma matchedShift{x y P Q a b:ℤ}
  (q:y∣Q) (d:P*Q∣b-a):
  ∃u,P∣u∧x*(b-a)=y*u:=by
 obtain⟨w,hw⟩:=d
 obtain⟨v,hv⟩:=q
 refine⟨P*(x*v*w),dvd_mul_right _ _,?_⟩
 rw[hw,hv]
 ring
lemma shiftForbidden{D F h h' r P Q:ℤ} {R E:Zs} {o:Obs}
  (hD:0< D) (hF:0<=F) (hx:0< o.x) (hy:0< o.y)
  (hr:∀t∈R,0<=t∧t<=D)
  (hs:∀j∈o.dom,0<=o.old j∧o.old j<=D)
  (st:Stable P E o.dom o.old) (q:o.y∣Q) (d:P*Q∣h'-h)
  (c:Clear (pull F o E) h h') (bad:r∈forbidden D F h R o):
  r∈forbidden D F h' R o:=by
 obtain⟨rr,j,hj,a⟩:=mem_forbidden.mp bad
 obtain⟨u,du,t⟩:=matchedShift (x:=o.x) q d
 have b:Hit D F o.x o.y h' (j+u) r (o.old j):=by
  have hh:=(hitShift (D:=D) (F:=F) (h:=h) (j:=j)
   (r:=r) (s:=o.old j) t).mpr a
  rwa [show h+(h'-h)=h' by omega] at hh
 have w:=clearPull hx hy hF c (hitBand hD hx hy (hr r rr) (hs j hj) a)
  (hitBand hD hx hy (hr r rr) (hs j hj) b)
 obtain⟨domain,value⟩:=st j hj (j+u) (by rwa [show j+u-j=u by omega]) w
 rw[value] at b
 exact mem_forbidden.mpr ⟨rr,j+u,domain,b⟩
def cuts{ι:Type} (F:ℤ) (I:Fs ι) (o:ι->Obs)
  (E:ι->Zs):Zs:=
 I.biUnion fun i=>pull F (o i) (E i)
def chooseAt{ι:Type} (D F:ℤ) (R:Zs)
  (I:Fs ι) (o:ι->Obs) (h:ℤ):ℤ:=
 pick R (banned D F h R I o)
lemma bannedShift{ι:Type} {D F h h' P Q:ℤ} {R:Zs} {I:Fs ι}
  {o:ι->Obs} {E:ι->Zs}
  (hD:0< D) (hF:0<=F) (hr:∀t∈R,0<=t∧t<=D)
  (hs:∀i∈I,0<(o i).x∧0<(o i).y∧(o i).y∣Q∧
   Stable P (E i) (o i).dom (o i).old∧∀j∈(o i).dom,0<=(o i).old j∧(o i).old j<=D)
  (d:P*Q∣h'-h) (c:Clear (cuts F I o E) h h'):
  banned D F h R I o=banned D F h' R I o:=by
 have transfer:∀a b,P*Q∣b-a->Clear (cuts F I o E) a b->
   banned D F a R I o⊆banned D F b R I o:=by
  intro a b ab cl r bad
  obtain⟨i,hi,hit⟩:=mBU.mp bad
  obtain⟨hx,hy,q,st,s⟩:=hs i hi
  have localClear:Clear (pull F (o i) (E i)) a b:=
   cl.mono fun _ hz=>mBU.mpr ⟨i,hi,hz⟩
  exact mBU.mpr ⟨i,hi,shiftForbidden hD hF hx hy hr s st q ab localClear hit⟩
 apply Finset.Subset.antisymm (transfer _ _ d c)
 refine transfer _ _ ?_ c.symm
 obtain⟨t,ht⟩:=d
 exact⟨-t,by linarith⟩
lemma periodicChoice{ι:Type} {D F P Q:ℤ} {R:Zs} {I:Fs ι}
  {o:ι->Obs} {E:ι->Zs} (l u:ℤ)
  (hD:0< D) (hF:0<=F) (hr:∀t∈R,0<=t∧t<=D)
  (hs:∀i∈I,0<(o i).x∧0<(o i).y∧(o i).y∣Q∧
   Stable P (E i) (o i).dom (o i).old∧∀j∈(o i).dom,0<=(o i).old j∧(o i).old j<=D):
  Stable (P*Q) (insert l (insert u (cuts F I o E))) (Icc l u) (chooseAt D F R I o):=by
 intro a ha b d c
 obtain⟨al,au⟩:=mIc.mp ha
 have cl:=c l (mInS _ _)
 have cu:=c u (mInM (mInS _ _))
 have sub:cuts F I o E⊆insert l (insert u (cuts F I o E)):=
  fun z hz=>mInM (mInM hz)
 refine⟨mIc.mpr (by omega),?_⟩
 unfold chooseAt
 rw[bannedShift hD hF hr hs d (c.mono sub)]
lemma cutsCount{ι:Type} {D C F M:ℤ} {I:Fs ι} {o:ι->Obs}
  {E:ι->Zs} (l u:ℤ)
  (hF:0<=F) (hM:0<=5*C*D+2*F)
  (hs:∀i∈I,0<(o i).x∧0<(o i).y∧(o i).x<=C*D∧(o i).y<=C*D∧
   ((E i).card:ℤ)<=M):
  ((insert l (insert u (cuts F I o E))).card:ℤ)<=
   2+(I.card:ℤ)*(M*(5*C*D+2*F)):=by
 have cnt:=weightedUnion I (fun i=>pull F (o i) (E i)) 1 (M*(5*C*D+2*F)) (by decide) (by
  intro i hi
  obtain⟨hx,hy,ux,uy,me⟩:=hs i hi
  rw[one_mul]
  exact(pullCount (E i) hx hy hF ux uy).trans (mlR me hM))
 change 1*((cuts F I o E).card:ℤ)<=_ at cnt
 have a:=card_insert_le u (cuts F I o E)
 have b:=card_insert_le l (insert u (cuts F I o E))
 omega
end Pe
namespace Pe
open Finset
open scoped Classical
abbrev Win:=ℤ×ℤ
def sites(w:Win):Zs:=Icc w.1 w.2
structure Layer where
 win:Win
 shift:ℤ->ℤ
 events:Zs
structure Par where
 D:ℤ
 F:ℤ
 L:ℤ
 C:ℤ
 X:Zs
 R:Zs
 K:ℕ
namespace Par
variable(p:Par)
def pairs:ℤ:=(p.K:ℤ)*((p.X.card:ℤ)*p.X.card)
def cost:ℤ:=(3+2*p.F)*(p.C+2*p.F)*p.D
def factor:ℤ:=5*p.C*p.D+2*p.F
def growth:ℤ:=2+p.pairs*p.factor
def modulus:ℤ:=∏x∈p.X,x
structure Valid:Prop where
 d:0< p.D
 f:0<=p.F
 l:0< p.L
 c:0< p.C
 slope:∀x∈p.X,p.L<=x∧x<=p.C*p.D
 range:∀r∈p.R,0<=r∧r<=p.D
 room:p.pairs*p.cost< p.L*(p.R.card:ℤ)
lemma pairs_nonneg:0<=p.pairs:=
 mnn (inn _) (mnn (inn _) (inn _))
lemma cost_nonneg(hp:p.Valid):0<=p.cost:=by
 have hf:=hp.f
 have hc:=hp.c
 exact mnn (mnn (by omega) (by omega)) hp.d.le
lemma factor_nonneg(hp:p.Valid):0<=p.factor:=
 add_nonneg (mnn (mnn (by decide) hp.c.le) hp.d.le)
  (mnn (by decide) hp.f)
lemma growth_ge(hp:p.Valid):2<=p.growth:=by
 have a:=mnn p.pairs_nonneg (p.factor_nonneg hp)
 unfold growth
 omega
lemma modulus_pos(hp:p.Valid):0< p.modulus:=
 Finset.prod_pos fun i hi=>hp.l.trans_le (hp.slope i hi).1
lemma dvd_modulus{y:ℤ} (hy:y∈p.X):y∣p.modulus:=
 Finset.dvd_prod_of_mem (fun i:ℤ=>i) hy
structure Good(P M:ℤ) (a:Layer):Prop where
 inR:∀h∈sites a.win,a.shift h∈p.R
 periodic:Stable P a.events (sites a.win) a.shift
 count:(a.events.card:ℤ)<=M
def Separate(a b:Layer):Prop:=
 ∀h∈sites a.win,∀j∈sites b.win,∀x∈p.X,∀y∈p.X,
  ¬ Hit p.D p.F x y h j (a.shift h) (b.shift j)
abbrev Key:=Layer×ℤ×ℤ
def keys(S:List Layer):Fs Key:=
 S.toFinset×ˢ(p.X×ˢp.X)
def obs(i:Key):Obs:=⟨i.2.1,i.2.2,sites i.1.win,i.1.shift⟩
def keyCuts(i:Key):Zs:=i.1.events
lemma keyCount{S:List Layer} (len:S.length<=p.K):
  ((p.keys S).card:ℤ)<=p.pairs:=by
 have q:(S.toFinset.card:ℤ)<=(p.K:ℤ):=by exact_mod_cast S.toFinset_card_le.trans len
 rw[keys,cPr,cPr,Nat.cast_mul,Nat.cast_mul]
 exact mlR q (mnn (inn _) (inn _))
lemma keySpec{S:List Layer} {i:Key}:
  i∈p.keys S↔i.1∈S∧i.2.1∈p.X∧i.2.2∈p.X:=by
 simp only[keys,mPr,mFs]
lemma extend(hp:p.Valid) (w:Win) (S:List Layer) (P M:ℤ)
  (len:S.length<=p.K) (m:1<=M) (g:∀a∈S,p.Good P M a):
  ∃a,a.win=w∧p.Good (P*p.modulus) (M*p.growth) a∧
   ∀b∈S,p.Separate a b:=by
 let I:=p.keys S
 let E:=insert w.1 (insert w.2 (cuts p.F I obs keyCuts))
 let a:Layer:=⟨w,chooseAt p.D p.F p.R I obs,E⟩
 have each:∀i∈I,Bounded p.D p.L p.C (obs i)∧
   (obs i).y<=p.C*p.D∧(obs i).y∣p.modulus∧
   Stable P (keyCuts i) (obs i).dom (obs i).old∧((keyCuts i).card:ℤ)<=M:=by
  intro i hi
  obtain⟨ib,ix,iy⟩:=(p.keySpec).mp hi
  have b:=g i.1 ib
  exact⟨⟨(hp.slope _ ix).1,(hp.slope _ ix).2,(hp.slope _ iy).1,
       fun h hh=>hp.range _ (b.inR h hh)⟩,
      (hp.slope _ iy).2,p.dvd_modulus iy,b.periodic,b.count⟩
 have room:(I.card:ℤ)*p.cost< p.L*(p.R.card:ℤ):=
  (mlR (p.keyCount len) (p.cost_nonneg hp)).trans_lt hp.room
 have goodAt:∀h,a.shift h∈p.R∧∀i∈I,∀j∈(obs i).dom,
   ¬ Hit p.D p.F (obs i).x (obs i).y h j (a.shift h) ((obs i).old j):=
  fun h=>available p.D p.F h p.L p.C p.R I obs hp.d hp.f hp.l hp.range
   (fun i hi=>(each i hi).1) room
 refine⟨a,rfl,⟨fun h _=>(goodAt h).1,?_,?_⟩,?_⟩
 ·exact periodicChoice (P:=P) (Q:=p.modulus) (E:=keyCuts)
   w.1 w.2 hp.d hp.f hp.range (by
    intro i hi
    obtain⟨⟨hx,_,hy,s⟩,_,q,t,_⟩:=each i hi
    exact⟨hp.l.trans_le hx,hp.l.trans_le hy,q,t,s⟩)
 ·have c:(E.card:ℤ)<=2+(I.card:ℤ)*(M*p.factor):=
   cutsCount (D:=p.D) (C:=p.C) (M:=M) (I:=I) (o:=obs) (E:=keyCuts)
    w.1 w.2 hp.f (p.factor_nonneg hp) (by
     intro i hi
     obtain⟨⟨hx,ux,hy,_⟩,uy,_,_,e⟩:=each i hi
     exact⟨hp.l.trans_le hx,hp.l.trans_le hy,ux,uy,e⟩)
  have le:=mlR (p.keyCount len)
   (mnn (show 0<=M by omega) (p.factor_nonneg hp))
  change (E.card:ℤ)<=M*p.growth
  change (I.card:ℤ)*(M*p.factor)<=_ at le
  unfold growth
  linarith
 ·intro b hb h _ j hj x hx y hy
  have i:(b,x,y)∈I:=p.keySpec.mpr ⟨hb,hx,hy⟩
  exact(goodAt h).2 _ i j hj
end Par
end Pe
namespace Pe
open Finset
open scoped Classical
structure AP(d:ℤ) (A:Zs):Prop where
 residue:∀a∈A,∀b∈A,d∣b-a
 solid:∀a∈A,∀b∈A,∀t,a<=t->t<=b->d∣t-a->t∈A
def thresholds(E:Zs):Zs:=E∪E.image (fun e=>e+1)
def passed(E:Zs) (a:ℤ):Zs:=(thresholds E).filter fun e=>e<=a
def tag(E:Zs) (P a:ℤ):ℕ×ℤ:=((passed E a).card,a%P)
def part(A E:Zs) (P:ℤ) (k:ℕ×ℤ):Zs:=
 A.filter fun a=>tag E P a=k
def segments(A E:Zs) (P:ℤ):Fs (Zs):=
 (A.image (tag E P)).image (part A E P)
structure Restricted(w:Win) (E A:Zs) (P:ℤ):Prop where
 inside:A⊆sites w
 active:∀a∈A,∀b∈sites w,P∣b-a->Clear E a b->b∈A
lemma thresholdCount(E:Zs):(thresholds E).card<=2*E.card:=by
 have a:=card_union_le E (E.image fun e=>e+1)
 have b:(E.image fun e=>e+1).card<=E.card:=cIm
 unfold thresholds
 omega
lemma passedMono{E:Zs} {a b:ℤ} (h:a<=b):passed E a⊆passed E b:=by
 intro z hz
 obtain⟨t,s⟩:=mFi.mp hz
 exact mFi.mpr ⟨t,s.trans h⟩
lemma passedEq{E:Zs} {P a b:ℤ} (t:tag E P a=tag E P b):
  passed E a=passed E b:=by
 have e:(passed E a).card=(passed E b).card:=cgA Prod.fst t
 rcases le_total a b with l | l
 ·exact eq_of_subset_of_card_le (passedMono l) e.ge
 ·exact(eq_of_subset_of_card_le (passedMono l) e.le).symm
lemma sameTag{E:Zs} {P a b:ℤ} (t:tag E P a=tag E P b):
  P∣b-a∧(a=b∨Clear E a b):=by
 have m:b%P=a%P:=cgA Prod.snd t.symm
 refine⟨Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp m),?_⟩
 by_cases e:a=b
 ·exact Or.inl e
 right
 have sides(z:ℤ) (hz:z∈thresholds E):z<=a↔z<=b:=by
  have s:z∈passed E a↔z∈passed E b:=by rw[passedEq t]
  simpa[passed,hz] using s
 intro z hz
 have l:=sides z (mUn.mpr (Or.inl hz))
 have u:=sides (z+1) (mUn.mpr (Or.inr (mIm.mpr ⟨z,hz,rfl⟩)))
 omega
lemma tagBetween{E:Zs} {P a b z:ℤ}
  (t:tag E P a=tag E P b) (az:a<=z) (zb:z<=b) (d:P∣z-a):
  tag E P z=tag E P a:=by
 have p:passed E z=passed E a:=by
  apply Finset.Subset.antisymm _ (passedMono az)
  rw[passedEq t]
  exact passedMono zb
 have q:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp d)
 unfold tag
 rw[p,q]
lemma segmentCount(A E:Zs) {P:ℤ} (hp:0< P):
  (segments A E P).card<=(2*E.card+1)*P.toNat:=by
 have sub:A.image (tag E P)⊆range (2*E.card+1)×ˢIco 0 P:=by
  intro k hk
  obtain⟨a,_,rfl⟩:=mIm.mp hk
  have q:(passed E a).card<=2*E.card:=
   (cLc (filter_subset _ _)).trans (thresholdCount E)
  exact mPr.mpr ⟨mRg.mpr (Nat.lt_succ_of_le q),
   mem_Ico.mpr ⟨ien _ hp.ne',ielt _ hp⟩⟩
 refine cIm.trans ((cLc sub).trans ?_)
 rw[cPr,cRg,Int.card_Ico,sub_zero]
lemma partAP{w:Win} {A E:Zs} {P:ℤ}
  (on:Restricted w E A P) (k:ℕ×ℤ):AP P (part A E P k):=by
 constructor
 ·intro a ha b hb
  exact(sameTag ((mFi.mp ha).2.trans (mFi.mp hb).2.symm)).1
 ·intro a ha b hb z az zb d
  obtain⟨aa,ta⟩:=mFi.mp ha
  obtain⟨ab,tb⟩:=mFi.mp hb
  have tz:=tagBetween (ta.trans tb.symm) az zb d
  have wz:z∈sites w:=
   mIc.mpr ⟨(mIc.mp (on.inside aa)).1.trans az,zb.trans (mIc.mp (on.inside ab)).2⟩
  refine mFi.mpr ⟨?_,tz.trans ta⟩
  rcases(sameTag tz.symm).2 with eq | cl
  ·rwa [←eq]
  ·exact on.active a aa z wz d cl
lemma segmentsAP{w:Win} {A E:Zs} {P:ℤ}
  (on:Restricted w E A P):∀V∈segments A E P,AP P V:=by
 intro V hv
 obtain⟨k,_,rfl⟩:=mIm.mp hv
 exact partAP on k
lemma segmentsCover(A E:Zs) (P:ℤ):
  (segments A E P).biUnion id=A:=by
 ext a
 constructor
 ·intro ha
  obtain⟨V,hv,mem⟩:=mBU.mp ha
  obtain⟨k,_,rfl⟩:=mIm.mp hv
  exact(mFi.mp mem).1
 ·intro ha
  exact mBU.mpr ⟨part A E P (tag E P a),
   mIm.mpr ⟨tag E P a,mIm.mpr ⟨a,ha,rfl⟩,rfl⟩,
   mFi.mpr ⟨ha,rfl⟩⟩
lemma segmentsDisjoint(A E:Zs) (P:ℤ):
  ∀V∈segments A E P,∀W∈segments A E P,V≠W->Disjoint V W:=by
 intro V hv W hw ne
 obtain⟨j,_,rfl⟩:=mIm.mp hv
 obtain⟨k,_,rfl⟩:=mIm.mp hw
 apply dsL.mpr
 intro a h1 h2
 have e:j=k:=(mFi.mp h1).2.symm.trans (mFi.mp h2).2
 exact ne (cgA _ e)
def Advances(P d:ℤ) (A:Zs) (f:ℤ->ℤ):Prop:=
 ∀a∈A,∀b∈A,∀t:ℤ,b-a=P*t->f b-f a=d*t
lemma imageAP{P d:ℤ} {A:Zs} {f:ℤ->ℤ}
  (hp:0< P) (hd:0< d) (ap:AP P A) (inc:Advances P d A f):
  AP d (A.image f):=by
 constructor
 ·intro u hu v hv
  obtain⟨a,ha,rfl⟩:=mIm.mp hu
  obtain⟨b,hb,rfl⟩:=mIm.mp hv
  obtain⟨t,ht⟩:=ap.residue a ha b hb
  exact⟨t,inc a ha b hb t ht⟩
 ·intro u hu v hv z uz zv dz
  obtain⟨a,ha,rfl⟩:=mIm.mp hu
  obtain⟨b,hb,rfl⟩:=mIm.mp hv
  obtain⟨t,ht⟩:=ap.residue a ha b hb
  obtain⟨r,hr⟩:=dz
  have h1:=inc a ha b hb t ht
  have r0:0<=r:=Int.le_of_mul_le_mul_left (by linarith) hd
  have rt:r<=t:=Int.le_of_mul_le_mul_left (by linarith) hd
  have core:a+P*r∈A:=by
   apply ap.solid a ha b hb
   ·linarith[mnn hp.le r0]
   ·linarith[mlL rt hp.le]
   ·exact⟨r,by ring⟩
  exact mIm.mpr ⟨a+P*r,core,by linarith[inc a ha _ core r (by ring)]⟩
end Pe
namespace Pe
open Finset
open scoped Classical
def ends(A:Zs):Zs:=
 if h:A.Nonempty then{A.min' h,A.max' h} else ∅
def edgeSet(F:Fs (Zs)):Zs:=F.biUnion ends
lemma endsCount(A:Zs):(ends A).card<=2:=by
 unfold ends
 split
 ·apply ltr (card_insert_le _ _)
  simp
 ·simp
lemma edgeCount(F:Fs (Zs)):(edgeSet F).card<=2*F.card:=by
 calc
  (edgeSet F).card<=∑A∈F,(ends A).card:=cBu
  _<=∑_A∈F,(2:ℕ):=sLe fun A _=>endsCount A
  _=_:=by rw[sCt,smul_eq_mul,mul_comm]
lemma AP.transport{A:Zs} {d P a b:ℤ} (ap:AP d A)
  (hd:d∣P) (ha:a∈A) (delta:P∣b-a) (cl:Clear (ends A) a b):
  b∈A:=by
 have ne:A.Nonempty:=⟨a,ha⟩
 rw[ends,dif_pos ne] at cl
 have l:=A.min'_le _ ha
 have u:=A.le_max' _ ha
 have c:=cl _ (mInS _ _)
 have e:=cl _ (mInM (mem_singleton_self _))
 have m:=A.min'_mem ne
 have n:=A.max'_mem ne
 apply ap.solid _ m _ n b (by omega) (by omega)
 rw[show b-A.min' ne=(b-a)+(a-A.min' ne) by ring]
 obtain⟨r,hr⟩:=dvd_trans hd delta
 obtain⟨s,hs⟩:=ap.residue _ m a ha
 exact⟨r+s,by rw[hr,hs,mul_add]⟩
lemma complementRestricted(w:Win) {F:Fs (Zs)} {P:ℤ}
  (hs:∀A∈F,∃d:ℤ,d∣P∧AP d A):
  Restricted w (edgeSet F) (sites w \ F.biUnion id) P:=by
 refine⟨sdiff_subset,?_⟩
 intro a ha b hb delta cl
 refine mSd.mpr ⟨hb,?_⟩
 intro bad
 obtain⟨A,aa,ab⟩:=mBU.mp bad
 obtain⟨d,dv,ap⟩:=hs A aa
 have c:Clear (ends A) b a:=cl.symm.mono fun _ hz=>mBU.mpr ⟨A,aa,hz⟩
 have rev:P∣a-b:=by
  obtain⟨k,ek⟩:=delta
  exact⟨-k,by linarith⟩
 exact(mSd.mp ha).2 (mBU.mpr ⟨A,aa,ap.transport dv ab rev c⟩)
structure DisjointCover(P:ℤ) (S:Zs) (F:Fs (Zs)):Prop where
 exactUnion:F.biUnion id=S
 progressions:∀V∈F,AP P V
 disjoint:∀V∈F,∀W∈F,V≠W->Disjoint V W
lemma complementAP(w:Win) {F:Fs (Zs)} {P:ℤ} (hp:0< P)
  (hs:∀A∈F,∃d:ℤ,d∣P∧AP d A):
  ∃T,DisjointCover P (sites w \ F.biUnion id) T∧
   T.card<=(4*F.card+1)*P.toNat:=by
 let A:=sites w \ F.biUnion id
 have r:=complementRestricted w hs
 refine⟨segments A (edgeSet F) P,
  ⟨segmentsCover _ _ _,segmentsAP r,segmentsDisjoint _ _ _⟩,?_⟩
 refine(segmentCount _ _ hp).trans (nmR _ ?_)
 have a:=edgeCount F
 omega
end Pe
namespace Pe
open Finset
open scoped Classical
structure Ruler where
 q:ℤ
 d:ℤ
 a:ℤ
 bias:ℤ->ℤ
 extra:ℤ->ℤ
 slope:ℤ
namespace Ruler
variable(v:Ruler)
def eval(h r:ℤ):ℤ:=v.q*((v.a*h+v.bias r)/(v.q*v.d))+v.extra r
def Good(S:ℤ):Prop:=
 0< v.q∧v.q∣2∧0< v.d∧v.a*S=v.slope*v.d
lemma shift{S:ℤ} (ok:v.Good S) (h r t:ℤ):
  v.eval (h+2*S*t) r=v.eval h r+2*v.slope*t:=by
 obtain⟨q,⟨n,hn⟩,d,e⟩:=ok
 have add:v.a*(h+2*S*t)+v.bias r=
   (v.a*h+v.bias r)+(n*v.slope*t)*(v.q*v.d):=by
  linear_combination 2*t*e+v.slope*t*v.d*hn
 unfold eval
 rw[add,Int.add_mul_ediv_right _ _ (mps q d).ne']
 linear_combination -v.slope*t*hn
end Ruler
structure Cell where
 left:Ruler
 right:Ruler
 bottom:Ruler
 top:Ruler
 u:ℤ
namespace Cell
variable(c:Cell)
def width(h r:ℤ):ℤ:=c.right.eval h r-c.left.eval h r
def height(h r:ℤ):ℤ:=c.top.eval h r-c.bottom.eval h r
structure Good(S:ℤ):Prop where
 a:c.left.Good S
 b:c.right.Good S
 d:c.bottom.Good S
 e:c.top.Good S
 wx:c.right.slope-c.left.slope=c.u
 hy:c.top.slope-c.bottom.slope=c.u
 positive:0< c.u
lemma shift{S:ℤ} (ok:c.Good S) (h r t:ℤ):
  c.width (h+2*S*t) r=c.width h r+2*c.u*t∧
  c.height (h+2*S*t) r=c.height h r+2*c.u*t:=by
 unfold width height
 rw[c.right.shift ok.b,c.left.shift ok.a,c.top.shift ok.e,c.bottom.shift ok.d]
 constructor
 ·linear_combination 2*t*ok.wx
 ·linear_combination 2*t*ok.hy
end Cell
end Pe
namespace Pe
open Finset
lemma Hit.reverse{D F x y h j r s:ℤ} (bad:Hit D F x y h j r s):
  Hit D F y x j h s r:=by
 obtain⟨a,b⟩:=bad
 unfold Hit
 constructor<;>linarith
lemma geometricGap{lo hi x y F n:ℤ}
  (hn:0< n) (hl:2*n<=lo) (hw:n*hi<=(n+1)*lo)
  (hy:0< y) (hf:2*F< y) (sep:(n+4)*y<=n*x):
  2*y*hi+2*F<(2*lo-1)*x:=by
 have a:=mlR sep (show 0<=2*lo-1 by omega)
 have b:=mlR hw hy.le
 have c:=mtL hf hn
 have d:=mlR (show 2*n+4<=6*lo by omega) hy.le
 by_contra! no
 linarith[mlL no hn.le]
lemma differentSlopes{D F x y h j r s lo hi:ℤ}
  (hD:0< D) (hx:0< x) (hy:0< y) (hr:2*r<=D) (hs:0<=s)
  (hl:lo<=h) (hu:j<=hi) (g:2*y*hi+2*F<(2*lo-1)*x):
  ¬Hit D F x y h j r s:=by
 intro bad
 have a:=bad.2
 unfold mark at a
 have b:=mlL hr hx.le
 have c:=mnn hy.le hs
 have d:=mlL hl (mnn hx.le hD.le)
 have e:=mlL hu (mnn hy.le hD.le)
 linarith[mtR g hD]
lemma withinLayer{D F n lo hi h j r s x y:ℤ} {Y:Zs}
  (hD:0< D) (hF:0<=F) (hn:0< n) (hl:2*n<=lo) (hw:n*hi<=(n+1)*lo)
  (size:∀u∈Y,2*F< u)
  (sep:∀u∈Y,∀v∈Y,v< u->(n+4)*v<=n*u)
  (hh:h∈Icc lo hi) (hj:j∈Icc lo hi) (hx:x∈Y) (hy:y∈Y)
  (hr:0<=r∧2*r<=D) (hs:0<=s∧2*s<=D)
  (ne:x≠y∨h≠j):
  ¬Hit D F x y h j r s:=by
 obtain⟨lh,uh⟩:=mIc.mp hh
 obtain⟨lj,uj⟩:=mIc.mp hj
 have fx:=size x hx
 have fy:=size y hy
 have xp:0< x:=by omega
 have yp:0< y:=by omega
 intro bad
 rcases lt_trichotomy x y with l | eq | l
 ·exact differentSlopes hD yp xp hs.2 hr.1 lj uh
   (geometricGap hn hl hw xp fx (sep _ hy _ hx l)) bad.reverse
 ·subst y
  rcases lt_trichotomy h j with e | e | e
  ·exact sameSlope hD hF fx e hr.1 hs.2 bad
  ·omega
  ·exact sameSlope hD hF fx e hs.1 hr.2 bad.reverse
 ·exact differentSlopes hD xp yp hr.2 hs.1 lh uj
   (geometricGap hn hl hw yp fy (sep _ hx _ hy l)) bad
def Accurate(D m E x h r z:ℤ):Prop:=
 -(m*E)*D<=m*z*D-2*mark D x h r∧m*z*D-2*mark D x h r<=m*E*D
lemma namesDistinct{D F m E x y h j r s z z':ℤ}
  (hD:0< D) (large:m*E<=F)
  (a:Accurate D m E x h r z) (b:Accurate D m E y j s z')
  (ok:¬Hit D F x y h j r s):z≠z':=by
 intro eq
 subst z'
 apply ok
 rcases a with⟨a1,a2⟩
 rcases b with⟨b1,b2⟩
 have bound:=mlR large hD.le
 unfold Hit
 constructor<;>linarith
def options(D:ℤ):Zs:=
 (Icc (D/16+1) (D/8)).image (fun k=>2*k)
lemma options_spec{D r:ℤ} (hr:r∈options D):
  2∣r∧D<8*r∧4*r<=D:=by
 obtain⟨k,hk,rfl⟩:=mIm.mp hr
 have h:=mIc.mp hk
 exact⟨⟨k,rfl⟩,by omega⟩
lemma options_size{D:ℤ} (hD:32<=D):D<=32*((options D).card:ℤ):=by
 have inj:Function.Injective (fun k:ℤ=>2*k):=by
  intro a b h
  dsimp at h
  omega
 rw[options,card_image_of_injective _ inj,Int.card_Icc]
 omega
lemma roomForOptions(p:Par) (hd:32<=p.D) (hl:0< p.L)
  (hr:p.R=options p.D)
  (hlg:32*p.pairs*(3+2*p.F)*(p.C+2*p.F)< p.L):
  p.pairs*p.cost< p.L*(p.R.card:ℤ):=by
 rw[hr]
 unfold Par.cost
 linarith[mtR hlg (show 0< p.D by omega),
  mlL (options_size hd) hl.le]
end Pe
namespace Pe
open Finset
namespace Par
variable(p:Par) {ι:Type}
lemma Separate.reverse{a b:Layer} (h:p.Separate a b):p.Separate b a:=by
 intro i hi j hj x hx y hy hit
 exact h j hj i hi y hy x hx hit.reverse
lemma indexed(hp:p.Valid) (I:Fs ι) (w:ι->Win) (len:I.card<=p.K):
  ∃a:ι->Layer,
   (∀i∈I,(a i).win=w i∧p.Good (p.modulus^I.card) (p.growth^I.card) (a i))∧
   (∀i∈I,∀j∈I,i≠j->p.Separate (a i) (a j)):=by
 classical
 induction I using Finset.induction_on with
 | empty=>exact⟨fun i=>⟨w i,0,∅⟩,by simp,by simp⟩
 | @insert i I hi ih=>
  rw[card_insert_of_notMem hi] at len ⊢
  obtain⟨a,ha,sep⟩:=ih (by omega)
  let S:=I.toList.map a
  have mem(j:ι) (hj:j∈I):a j∈S:=
   lmM.mpr ⟨j,mem_toList.mpr hj,rfl⟩
  have le:S.length<=p.K:=by
   rw[show S=I.toList.map a from rfl,List.length_map,length_toList]
   omega
  have ge:=p.growth_ge hp
  have count:1<=p.growth^I.card:=one_le_pow₀ (by omega)
  have all:∀v∈S,p.Good (p.modulus^I.card) (p.growth^I.card) v:=by
   intro v hv
   obtain⟨j,hj,rfl⟩:=lmM.mp hv
   exact(ha j (mem_toList.mp hj)).2
  obtain⟨b,win,hb,se⟩:=p.extend hp (w i) S _ _ le count all
  have ne(j:ι) (hj:j∈I):j≠i:=fun e=>hi (e ▸ hj)
  refine⟨fun j=>if j=i then b else a j,?_,?_⟩
  ·intro j hj
   rw[pow_succ,pow_succ]
   rcases mIn.mp hj with rfl | hj
   ·simp only[if_true]
    exact⟨win,hb⟩
   ·simp only[if_neg (ne _ hj)]
    obtain⟨e,v⟩:=ha j hj
    have c:=mlL (show 1<=p.growth by omega)
     (show 0<=p.growth^I.card by omega)
    exact⟨e,v.inR,v.periodic.multiply _,v.count.trans (by simpa using c)⟩
  ·intro j hj k hk diff
   rcases mIn.mp hj with hj | hj<;>rcases mIn.mp hk with hk | hk
   ·exact(diff (hj.trans hk.symm)).elim
   ·subst j
    simp only[if_true,if_neg (ne _ hk)]
    exact se _ (mem k hk)
   ·subst k
    simp only[if_true,if_neg (ne _ hj)]
    exact Separate.reverse p (se _ (mem j hj))
   ·simp only[if_neg (ne _ hj),if_neg (ne _ hk)]
    exact sep j hj k hk diff
end Par
end Pe
namespace Pe
open Finset
def integers(A:Ns):Zs:=A.image (fun k:ℕ=>(k:ℤ))
def labels(B:Zs) (g:ℤ->Ns):Zs:=
 B.biUnion fun i=>integers (g i)
def Covers(Q:ℤ) (M:ℕ) (T:Zs):Prop:=
 ∃F:Fs (Zs),F.biUnion id=T∧F.card<=M∧
  ∀V∈F,∃d:ℤ,d∣Q∧AP d V
variable{Q:ℤ} {M N:ℕ}
lemma Covers.empty:Covers Q M ∅:=
 ⟨∅,by simp,by simp,by simp⟩
lemma Covers.mono{T:Zs} (e:Covers Q M T) (le:M<=N):Covers Q N T:=by
 obtain⟨F,h,c,v⟩:=e
 exact⟨F,h,c.trans le,v⟩
lemma Covers.sum{ι:Type} (I:Fs ι) (g:ι->Zs)
  (parts:∀i∈I,Covers Q M (g i)):
  Covers Q (I.card*M) (I.biUnion g):=by
 classical
 let f:=fun i=>if hi:i∈I then(parts i hi).choose else ∅
 have good(i) (hi:i∈I):(f i).biUnion id=g i∧(f i).card<=M∧
   ∀V∈f i,∃d:ℤ,d∣Q∧AP d V:=by
  simp only[f,dif_pos hi]
  exact(parts i hi).choose_spec
 refine⟨I.biUnion f,?_,?_,?_⟩
 ·ext x
  constructor
  ·intro hx
   obtain⟨V,hv,xv⟩:=mBU.mp hx
   obtain⟨i,hi,vi⟩:=mBU.mp hv
   exact mBU.mpr ⟨i,hi,by rw[←(good i hi).1];exact mBU.mpr ⟨V,vi,xv⟩⟩
  ·intro hx
   obtain⟨i,hi,xi⟩:=mBU.mp hx
   rw[←(good i hi).1] at xi
   obtain⟨V,hv,xv⟩:=mBU.mp xi
   exact mBU.mpr ⟨V,mBU.mpr ⟨i,hi,hv⟩,xv⟩
 ·calc
   _<=∑i∈I,(f i).card:=cBu
   _<=∑_i∈I,M:=sLe fun i hi=>(good i hi).2.1
   _=_:=by simp
 ·intro V hv
  obtain⟨i,hi,vi⟩:=mBU.mp hv
  exact(good i hi).2.2 _ vi
lemma Covers.complement{T:Zs} (c:Covers Q M T) (hq:0< Q) (w:Win):
  ∃F,DisjointCover Q (sites w \ T) F∧F.card<=(4*M+1)*Q.toNat:=by
 obtain⟨G,hG,s,v⟩:=c
 obtain⟨F,e,b⟩:=complementAP w hq v
 rw[hG] at e
 exact⟨F,e,b.trans (nmR _ (by omega))⟩
lemma joinBlocks(S:Fs (Zs))
  (apart:∀B∈S,∀T∈S,B≠T->Disjoint B T)
  (want:ℤ->Ns->Prop)
  (localData:∀B∈S,∃f:ℤ->Ns,
   (∀i∈B,want i (f i))∧Covers Q M (labels B f)):
  ∃f:ℤ->Ns,(∀i∈S.biUnion id,want i (f i))∧
   Covers Q (S.card*M) (labels (S.biUnion id) f):=by
 classical
 let g:=fun B=>if hb:B∈S then(localData B hb).choose else fun _=>∅
 have good(B) (hb:B∈S):(∀i∈B,want i (g B i))∧
   Covers Q M (labels B (g B)):=by
  simp only[g,dif_pos hb]
  exact(localData B hb).choose_spec
 let f:=fun i=>S.biUnion fun B=>if i∈B then g B i else ∅
 have atBlock(B) (hb:B∈S) (i) (hi:i∈B):f i=g B i:=by
  ext x
  constructor
  ·intro hx
   obtain⟨T,ht,xt⟩:=mBU.mp hx
   by_cases it:i∈T
   ·have eq:B=T:=by
     by_contra n
     exact dsL.mp (apart _ hb _ ht n) hi it
    subst T
    simpa only[if_pos hi] using xt
   ·simp[it] at xt
  ·intro hx
   exact mBU.mpr ⟨B,hb,by simpa only[if_pos hi] using hx⟩
 refine⟨f,?_,?_⟩
 ·intro i hi
  obtain⟨B,hb,ib⟩:=mBU.mp hi
  rw[atBlock B hb i ib]
  exact(good B hb).1 i ib
 ·have eq:labels (S.biUnion id) f=S.biUnion (fun B=>labels B (g B)):=by
   ext x
   constructor
   ·intro hx
    obtain⟨i,hi,xi⟩:=mBU.mp hx
    obtain⟨B,hb,ib⟩:=mBU.mp hi
    rw[atBlock B hb i ib] at xi
    exact mBU.mpr ⟨B,hb,mBU.mpr ⟨i,ib,xi⟩⟩
   ·intro hx
    obtain⟨B,hb,xb⟩:=mBU.mp hx
    obtain⟨i,ib,xi⟩:=mBU.mp xb
    exact mBU.mpr ⟨i,mBU.mpr ⟨B,hb,ib⟩,by rw[atBlock B hb i ib];exact xi⟩
  rw[eq]
  exact Covers.sum _ _ (fun B hb=>(good B hb).2)
end Pe
namespace Gd
open Finset Pt
def X(L w a:ℤ):=(w*a+L/2)/L
def Y(L M w v b:ℤ):=
 if b=M then v
 else if M*w< L*v then 2*((w*b+(2*L-1))/(2*L))
 else 2*((w*b)/(2*L))
def rounded(L M w v:ℤ) (z:Rect):Rect:=
 ⟨X L w z.l,X L w z.r,Y L M w v z.b,Y L M w v z.t⟩
structure Win(L M w v:ℤ):Prop where
 x:0< L
 y:0< M
 width:0< w
 height:0< v
 even:v%2=0
 gap:|L*v-M*w|<=2*L
def dx(z:Rect):=z.r-z.l
def dy(z:Rect):=z.t-z.b
structure Tight(L w a T:ℤ) (z:Rect):Prop where
 x:T< dx z
 y:T< dy z
 gap:|dx z-dy z|<=2
 even:dy z%2=0
 horizontal:|L*dx z-a*w|< L
 vertical:|L*dy z-a*w|<=2*L
namespace Win
variable{L M w v a T:ℤ}
lemma boundX(h:Win L M w v) (i:ℤ):
  L/2-L< L*X L w i-w*i∧L*X L w i-w*i<=L/2:=by
 have e:=ied (w*i+L/2) L
 have a:=ien (w*i+L/2) h.x.ne'
 have b:=ielt (w*i+L/2) h.x
 unfold X
 omega
lemma boundY(h:Win L M w v) (i:ℤ):
  (if M*w< L*v then 0 else -2*L)<=L*Y L M w v i-w*i∧
  L*Y L M w v i-w*i<=(if M*w< L*v then 2*L else 0):=by
 have hp:0<2*L:=by have:=h.x;omega
 unfold Y
 by_cases e:i=M
 ·rw[if_pos e,e,mul_comm w M]
  have g:=abs_le.mp h.gap
  split<;>omega
 rw[if_neg e]
 by_cases d:M*w< L*v
 ·simp only[if_pos d]
  have r:=ien (w*i+(2*L-1)) hp.ne'
  have s:=ielt (w*i+(2*L-1)) hp
  have u:=ied (w*i+(2*L-1)) (2*L)
  constructor<;>linarith only[r,s,u]
 ·simp only[if_neg d]
  have r:=ien (w*i) hp.ne'
  have s:=ielt (w*i) hp
  have u:=ied (w*i) (2*L)
  constructor<;>linarith only[r,s,u]
lemma parity(h:Win L M w v) (i:ℤ):Y L M w v i%2=0:=by
 have e:=h.even
 unfold Y
 split_ifs<;>omega
lemma ends(h:Win L M w v):rounded L M w v (pBox L M)=pBox w v:=by
 have a:=h.x
 have b:=h.y
 have p:(L/2)/L=0:=Int.ediv_eq_zero_of_lt (by omega) (by omega)
 have q:(2*L-1)/(2*L)=0:=Int.ediv_eq_zero_of_lt (by omega) (by omega)
 have r:X L w L=w:=by
  unfold X
  rw[add_comm,Int.add_mul_ediv_right _ _ a.ne',p,zero_add]
 simp only[rounded,pBox,r]
 simp[X,Y,b.ne,p,q]
lemma resize(h:Win L M w v) (z:Rect) (e:dx z=a) (f:dy z=a)
  (big:L*(T+3)<=a*w):Tight L w a T (rounded L M w v z):=by
 let u:=dx (rounded L M w v z)
 let t:=dy (rounded L M w v z)
 have ex:-L< L*u-a*w∧L*u-a*w< L:=by
  dsimp only[u,dx,rounded]
  rw[←e]
  unfold dx
  have s:=h.boundX z.l
  have q:=h.boundX z.r
  constructor<;>linarith only[s.1,s.2,q.1,q.2]
 have ey:-(2*L)<=L*t-a*w∧L*t-a*w<=2*L:=by
  dsimp only[t,dy,rounded]
  rw[←f]
  unfold dy
  have s:=h.boundY z.b
  have q:=h.boundY z.t
  by_cases b:M*w< L*v
  ·simp only[if_pos b] at s q
   constructor<;>linarith only[s.1,s.2,q.1,q.2]
  ·simp only[if_neg b] at s q
   constructor<;>linarith only[s.1,s.2,q.1,q.2]
 have hp:=h.x
 refine⟨?_,?_,?_,?_,abs_lt.mpr ex,abs_le.mpr ey⟩
 ·change T< u
  by_contra ne
  have b:=mlL (le_of_not_gt ne) hp.le
  linarith only[hp,ex.1,b,big]
 ·change T< t
  by_contra ne
  have b:=mlL (le_of_not_gt ne) hp.le
  linarith only[hp,ey.1,b,big]
 ·change |u-t|<=2
  rw[abs_le]
  constructor
  ·by_contra ne
   have b:=mlL (show u-t<=-3 by omega) hp.le
   linarith only[ex.1,ey.2,b]
  ·by_contra ne
   have b:=mlL (show 3<=u-t by omega) hp.le
   linarith only[ex.2,ey.1,b]
 ·dsimp only[dy,rounded]
  have e₁:=h.parity z.b
  have e₂:=h.parity z.t
  omega
lemma partition(h:Win L M w v) {ι:Type} {s:Fs ι} {z:ι->Rect} {d:ι->ℤ}
  (c:Cuts s z d L M) (ht:0<=T) (big:∀i∈s,L*(T+3)<=d i*w):
  Tiling s (fun i=>rounded L M w v (z i)) (pBox w v)∧
   ∀i∈s,Tight L w (d i) T (rounded L M w v (z i)):=by
 have size(i:ι) (hi:i∈s):=h.resize (z i) (c.square i hi).2.1
  (c.square i hi).2.2 (big i hi)
 refine⟨byCuts _ _ _ ⟨h.width,h.height⟩ ?_ ?_,size⟩
 ·intro i hi
  have a:=(size i hi).x
  have b:=(size i hi).y
  unfold dx at a
  unfold dy at b
  unfold Rect.Proper
  omega
 ·intro F
  rw[←h.ends]
  exact c.sum (fun x y=>F (X L w x) (Y L M w v y))
end Win
end Gd
namespace Gd
open Pt
def ruleX(A S:ℤ) (b:ℤ->ℤ) (i:ℤ):Pe.Ruler:=
 ⟨1,A*S,A*i,fun r=>b r*i+(A*S)/2,fun _=>0,i⟩
def ruleY(A B S:ℤ) (b c:ℤ->ℤ) (i:ℤ):Pe.Ruler:=
 if i=B*S then⟨1,1,B,fun _=>0,c,i⟩
 else⟨2,A*S,A*i,fun r=>b r*i+if B*b r< A*c r then 2*(A*S)-1 else 0,
  fun _=>0,i⟩
def ruler(A B S:ℤ) (b c:ℤ->ℤ) (z:Rect) (a:ℤ):Pe.Cell:=
 ⟨ruleX A S b z.l,ruleX A S b z.r,ruleY A B S b c z.b,ruleY A B S b c z.t,a⟩
variable{A B S a:ℤ} {z:Rect} (b c:ℤ->ℤ)
lemma ruleX_good(ha:0< A) (hs:0< S) (i:ℤ):
  (ruleX A S b i).Good S:=by
 refine⟨zero_lt_one,one_dvd _,mps ha hs,?_⟩
 simp only[ruleX]
 ring
lemma ruleY_good(B:ℤ) (ha:0< A) (hs:0< S) (i:ℤ):
  (ruleY A B S b c i).Good S:=by
 unfold ruleY
 split
 ·rename_i e
  refine⟨zero_lt_one,one_dvd _,zero_lt_one,?_⟩
  simp[e]
 ·refine⟨show(0:ℤ)<2 by decide,dvd_refl _,mps ha hs,?_⟩
  dsimp
  ring
lemma ruleY_slope(A B S i:ℤ):(ruleY A B S b c i).slope=i:=by
 unfold ruleY
 split<;>rfl
lemma ruler_good(B:ℤ) (ha:0< A) (hs:0< S)
  (p:0< a) (e:dx z=a) (f:dy z=a):
  (ruler A B S b c z a).Good S:=by
 refine⟨ruleX_good b ha hs _,ruleX_good b ha hs _,
  ruleY_good b c B ha hs _,ruleY_good b c B ha hs _,e,?_,p⟩
 simp only[ruler,ruleY_slope]
 exact f
lemma ruleX_eval(A S h r i:ℤ):
  (ruleX A S b i).eval h r=X (A*S) (A*h+b r) i:=by
 have e:A*i*h+(b r*i+A*S/2)=(A*h+b r)*i+A*S/2:=by ring
 simp only[Pe.Ruler.eval,ruleX,X,one_mul,add_zero,e]
lemma ruleY_eval(A B:ℤ) (hs:0< S) (h r i:ℤ):
  (ruleY A B S b c i).eval h r=Y (A*S) (B*S) (A*h+b r) (B*h+c r) i:=by
 have sign:B*S*(A*h+b r)< A*S*(B*h+c r)↔B*b r< A*c r:=by
  constructor
  ·intro e
   by_contra ne
   have g:=mlL (le_of_not_gt ne) hs.le
   linarith only[g,e]
  ·intro e
   have g:=mtL e hs
   linarith only[g]
 unfold ruleY Y
 simp only[sign]
 by_cases u:i=B*S
 ·simp[u,Pe.Ruler.eval]
 simp only[if_neg u,Pe.Ruler.eval,add_zero]
 by_cases g:B*b r< A*c r
 ·have e:A*i*h+(b r*i+(2*(A*S)-1))=(A*h+b r)*i+(2*(A*S)-1):=by ring
  simp only[if_pos g,e]
 ·have e:A*i*h+b r*i=(A*h+b r)*i:=by ring
  simp only[if_neg g,add_zero,e]
def patch(A B S:ℤ) (b c:ℤ->ℤ) (z:Rect) (h r:ℤ):=
 rounded (A*S) (B*S) (A*h+b r) (B*h+c r) z
lemma ruler_eval(A B:ℤ) (hs:0< S) (a h r:ℤ) (z:Rect):
  (ruler A B S b c z a).width h r=dx (patch A B S b c z h r)∧
  (ruler A B S b c z a).height h r=dy (patch A B S b c z h r):=by
 simp only[Pe.Cell.width,Pe.Cell.height,ruler,patch,dx,dy,rounded,
  ruleX_eval,ruleY_eval b c A B hs,and_self]
lemma periodic(B:ℤ) (ha:0< A) (hs:0< S)
  (p:0< a) (e:dx z=a) (f:dy z=a) (h r t:ℤ):
  dx (patch A B S b c z (h+2*S*t) r)=dx (patch A B S b c z h r)+2*a*t∧
  dy (patch A B S b c z (h+2*S*t) r)=dy (patch A B S b c z h r)+2*a*t:=by
 have g:=ruler_good b c B ha hs p e f
 have u:=(ruler A B S b c z a).shift g h r t
 have x:=ruler_eval b c A B hs a h r z
 have y:=ruler_eval b c A B hs a (h+2*S*t) r z
 rw[x.1,x.2,y.1,y.2] at u
 exact u
end Gd
namespace Gd
open Finset Pt
structure Setup(d S h r T:ℤ):Prop where
 denom:0< S
 threshold:0<=T
 lower:2<=r
 upper:2*r<=d
 evenH:h%2=0
 evenR:r%2=0
 large:S*(T+3)<=h-1
structure Entry(d S h r T a:ℤ) (z:Rect):Prop where
 x:T< dx z
 y:T< dy z
 gap:|dx z-dy z|<=2
 even:dy z%2=0
 near:|(S*d)*dx z-a*(d*h-r)|<4*(S*d)
def piece(x y:Leg) (d S:ℤ) (z:Rect) (h r:ℤ):=
 patch (x.size d) (y.size d) S x.bias y.bias z h r
variable{d S h r T:ℤ} {x y:Leg} {ι:Type} {s:Fs ι}
  {z:ι->Rect} {a:ι->ℤ}
namespace Setup
lemma pos(g:Setup d S h r T):0< d:=by
 have:=g.lower
 have:=g.upper
 omega
lemma shift(g:Setup d S h r T) (t:ℤ) (ht:0<=t):Setup d S (h+2*S*t) r T:=by
 refine⟨g.denom,g.threshold,g.lower,g.upper,?_,g.evenR,?_⟩
 ·rw[mul_assoc]
  have:=g.evenH
  omega
 ·have e:=g.large
  have p:=g.denom
  have q:0<=2*S*t:=by positivity
  omega
lemma length_pos(g:Setup d S h r T) (x:Leg):0< x.len d h r:=by
 have b:0< x.size d:=tlt g.pos (x.scale _).1
 have e:r<=d:=by have:=g.upper;have:=g.lower;omega
 have u:0< T+3:=by have:=g.threshold;omega
 have v:=tlt (mps g.denom u) g.large
 exact tlt (mps b v) (x.lower e)
lemma window(g:Setup d S h r T) (ok:Leg.Normal x y):
  Win (x.size d*S) (y.size d*S) (x.len d h r) (y.len d h r):=by
 have p:=g.denom
 have q:=g.pos
 refine⟨mps (tlt q (x.scale _).1) p,
  mps (tlt q (y.scale _).1) p,
  g.length_pos x,g.length_pos y,Leg.even ok.2 g.evenH g.evenR,?_⟩
 have e:=abs_le.mp (Leg.gap (h:=h) ok g.lower g.upper)
 have l:=mlL e.1 p.le
 have u:=mlL e.2 p.le
 rw[abs_le]
 constructor<;>linarith only[l,u]
lemma big(g:Setup d S h r T) (x:Leg) {u:ℤ} (hu:0< u):
  x.size d*S*(T+3)<=u*x.len d h r:=by
 have p:=tlt g.pos (x.scale _).1
 have e:r<=d:=by have:=g.upper;have:=g.lower;omega
 have w:=g.length_pos x
 calc
  _=x.size d*(S*(T+3)):=mul_assoc _ _ _
  _<=x.size d*(h-1):=mlL g.large p.le
  _<=x.len d h r:=x.lower e
  _<=_:=by
   have v:=mlR (show(1:ℤ)<=u by omega) w.le
   simpa using v
lemma ready(g:Setup d S h r T) {u:ℤ} {q:Rect} (x:Leg) (hu:0< u) (hi:u<=x.size d*S)
  (t:Tight (x.size d*S) (x.len d h r) u T q):Entry d S h r T u q:=by
 refine⟨t.x,t.y,t.gap,t.even,?_⟩
 have p:=g.pos
 have v:=tlt p (x.scale _).1
 have b:r<=d:=by have:=g.upper;have:=g.lower;omega
 have l:0<=r:=by have:=g.lower;omega
 have f:=abs_le.mp (x.error (h:=h) p l b)
 have e:=abs_lt.mp t.horizontal
 have a₁:=mtL e.1 p
 have a₂:=mtL e.2 p
 have b₁:=mlL f.1 hu.le
 have b₂:=mlL f.2 hu.le
 have c:=mlL hi p.le
 have w:=mps p (mps v g.denom)
 rw[abs_lt]
 constructor
 ·by_contra ne
  have j:=mlL (le_of_not_gt ne) v.le
  linarith only[j,c,w,a₁,b₁]
 ·by_contra ne
  have j:=mlL (le_of_not_gt ne) v.le
  linarith only[j,c,w,a₂,b₂]
lemma panel(g:Setup d S h r T) (ok:Leg.Normal x y) (c:Cuts s z a (x.size d*S) (y.size d*S)):
  Tiling s (fun i=>piece x y d S (z i) h r) (pBox (x.len d h r) (y.len d h r))∧
  ∀i∈s,Entry d S h r T (a i) (piece x y d S (z i) h r):=by
 have p:=(g.window ok).partition c g.threshold (fun i hi=>g.big x (c.square i hi).1)
 refine⟨p.1,?_⟩
 intro i hi
 have w:=c.bounds i hi
 exact g.ready x w.1 w.2.1 (p.2 i hi)
end Setup
end Gd

-- Template certificates. All finite checks use kernel reduction.
namespace Ch
open Ob
abbrev Palette(p:ℕ):Prop:=p=48∨p=62
abbrev Rate(p e:ℕ):Prop:=
 0< e∧e<=32∧3*e<2*p∧(p=62->e≠31)
def span(p:ℕ):=if p=48 then 18 else 19
def step(d:ℕ):=if d=1 then 1 else 2
structure Ray where
 start:ℕ
 pieces:List Block
abbrev Nice(s p d:ℕ) (a:Block):Prop:=
 0< a.k∧
 a.x+wd a.k a.r<=s+d∧a.u+a.d<=p∧
 a.y+ht a.k a.r<=s∧a.v+a.d<=p∧
 Rate p a.d∧a.d*s< a.k*p+2*p∧a.k*p< a.d*s+2*p
abbrev Good(p d r:ℕ) (b:Ray):Prop:=
 0< b.start∧b.start<2000∧b.start%p=r∧
 b.pieces.length=span p∧(∀a∈b.pieces,Nice b.start p d a)∧
 b.pieces.Pairwise Ahead∧
 c0 b.pieces=b.start*(b.start+d)∧
 c1 b.pieces=(2*b.start+d)*p∧c2 b.pieces=p*p
def Rays(p d n:ℕ):Prop:=
 ∀i< n,∃b,Good p d (step d*i) b
structure Sq where
 x:ℕ
 y:ℕ
 a:ℕ
 deriving Inhabited
structure Chart where
 w:ℕ
 h:ℕ
 parts:List Sq
def sides(c:Chart):List ℕ:=c.w::c.h::c.parts.map Sq.a
abbrev apart(a b:ℕ):Prop:=1024*Nat.gcd a b< max a b
abbrev within(w h:ℕ) (s:Sq):Prop:=0< s.a∧s.x+s.a<=w∧s.y+s.a<=h
abbrev sep(s t:Sq):Prop:=
 s.x+s.a<=t.x∨t.x+t.a<=s.x∨s.y+s.a<=t.y∨t.y+t.a<=s.y
abbrev Sound(L:ℕ) (c:Chart):Prop:=
 2048< L∧L<33554432∧0< c.w∧0< c.h∧c.w+c.h=L∧
 c.parts.length=32∧
 (∀a∈sides c,Nat.gcd a L=1)∧
 (sides c).Pairwise apart∧
 (∀s∈c.parts,within c.w c.h s)∧c.parts.Pairwise sep∧
 (c.parts.map fun s=>s.a*s.a).sum=c.w*c.h
def Ready(ls:List ℕ):Prop:=∀L∈ls,∃c,Sound L c
end Ch

-- Two base-10^7 digits give width and height. From the lowest left corner,
-- a trit selects a horizontal gap, a vertical gap or an explicit 7-digit side.
-- Toggle the four vertices and repeat. Sound checks the resulting geometry.
namespace Ch
def flip(k:ℕ):List ℕ->List ℕ
 | []=>[k]
 | z::l=>if k=z then l else if k< z then k::z::l else z::flip k l
def radix:ℕ:=10000000
def placeChart:ℕ->ℕ->List ℕ->List Sq
 | n+1,m,p::l=>
  let u:=m/3
  let a:=if m%3=0 then l.headD p-p else if m%3=1 then
   ((l.find? (fun z=>z%radix==p%radix)).getD p-p)/radix else u%radix
  ⟨p%radix,p/radix,a⟩::placeChart n (if m%3=2 then u/radix else u)
   (flip (p+a+radix*a) (flip (p+radix*a) (flip (p+a) l)))
 | _,_,_=>[]
def recChart(t:ℕ):Chart:=
 let w:=t%radix
 let h:=t/radix%radix
 ⟨w,h,placeChart 32 (t/radix/radix) [0,w,h*radix,h*radix+w]⟩
def chartSide(t:ℕ):=t%radix+t/radix%radix
abbrev CheckChart(xs:List ℕ):Prop:=∀x∈xs,Sound (chartSide x) (recChart x)
lemma glueChart{xs ys:List ℕ} (h:CheckChart xs) (g:CheckChart ys):
  CheckChart (xs++ys):=by
 intro x hx
 rcases List.mem_append.mp hx with m|m
 ·exact h x m
 ·exact g x m
def tab0:List ℕ:=[400101224588572327775168796157099586412130729276762745431490014892776471726841833712548113114922708661021623729,
6870354632845719934080038330563352545240832052269051921097687110139883504057571325272998284149103509494421553679,
68956728058686075852290427719486168025376589829964163776649894473272782788224127728208244731927044,
688490313006073180502589047300699831251300258752134811118925926207997952182434970796182918910202251801318,
714557882009071050114260127981900557452245634849301812139058098960406554537104684893203059412203371854512,
77198248412078199983903870090669942405820293153327766507112057878272104369362185295512440302319353,
77197569640124097870334666448207318438820492789043771285166410624255534832439157715610402172596870,
6903256920070118919759473912116308154737703099678401719400162246932378637308786418004086393142767509736303012369]
set_option maxRecDepth 4096 in
lemma okTab0:CheckChart tab0:=by decide+kernel
def tab1:List ℕ:=[4749632370991561632461415269741843788139103809779383129038628908290109446666935270721032813838884176743413013512710128,
76270135276875304757544180542308564830233734714505146449517385903572625668692210270512898862766013,
762650060427075678836458419307119969911271610349341613279241428187702081581762546772164030617394542350685,
77197550836550588100093708924374894494144351364980998202878120072499773178680190369117774862350357,
687456503031499438190350832738912116119720446627797945387215281331193591768862762970174331414478062857085,
77197648547757317551448754875965915468583401229663207223389170367067544313472245716415672812768602,
77197539106310138725711557030657595853356966737061909254718140403682883009309185727519239422512645,
77109380142867967733848949083617517655326665833720700729101468187144638082105299255017772182934661]
set_option maxRecDepth 4096 in
lemma okTab1:CheckChart tab1:=by decide+kernel
def tab2:List ℕ:=[6952744225992580846096271322066547544071210074053960012419923674396308361094113276254238925254132017797423108909,
77197632530866308581891855484746091450408451655578805875805589724295763938946218915018704983075103,
6925128995503963417355631709383561704910236786076453822713378620833451135946505318275936325213343114738383765339,
69302039514756054561143606574026708250992929289818179701696233359382265135523237945217029893596122,
69067206952491469744459326432020312874301903552794656798515930324196406612396267025416766013673048,
76274426709330674863969526848844356889704448497273330339503395224535581821318516853422831083189113,
77207938464074366587364734077215632974777044338822239522581374833426722538708220299523973783164501,
714860983961999556461081018059268847728254600172200157309297631364340535204305188830281344724294303175751]
set_option maxRecDepth 4096 in
lemma okTab2:CheckChart tab2:=by decide+kernel
def tab3:List ℕ:=[6873494582797646474132805341547330987074199030494509357357171834827502236465963334361243292406921119515993672608,
6866023140960497987608053684123505785627537969599919047539810674136861115023087762001810949339454420822153669666,
988021985360461681586026997337947690026107423804924707858561645651716575811884634655706420270772120736733896674,
893589325638552357196190524908128201915174460373085669490731026539192320365628101145261163274515221888293855260,
762967867371185251802304890221652097951817087454653603885031348422401423095080441410395179421591253939456,
254282647294905160539640673891287856320163198278167052759843422863972033931485465103516664125343943573437,
714553020088575823961981435916178937260361473911674332613032649156672944872906835938313058624193893848504,
687273092156663105472648078499927680873053666576133274585991686690910764950433276734408888522540694081240]
set_option maxRecDepth 4096 in
lemma okTab3:CheckChart tab3:=by decide+kernel
def tab4:List ℕ:=[6958686473127900168201667872639003624518116812485896271291946415975322844341888252016225765321868422416394213802,
771171836396950324218557846669664749448579449738585344964340827294327555658428019303344547522776594211312,
711764169192486840676976190810241433286636327225690520072724163074376491630526776250347631528861343617463,
255276888889023136373607550605592823492589154459533903430185420647532716832155944605276734620733604618111,
762764142284729965398358490547901486685392659648406196294459523060441072020830559922459507825850064169003,
76276539508169217097456173864029600047905620651854243228704577424344753725537448475324804454355144,
77198008102192284058741588270808474330908933323122257093529360323318033780275476226524218754436234,
687145287140923493934970456512438580233915410038244063340105579409267411597840278114392422725132684442855]
set_option maxRecDepth 4096 in
lemma okTab4:CheckChart tab4:=by decide+kernel
def tab5:List ℕ:=[772009014934912610877483702954133986882180447888273794066306828227070286975995524422291699825540674484264,
2354016893879511976074627656986597867229805289765134903261020063702223315057247013467966266354002621680534912224,
771979548910708640213081357847653490162673118182212675880848479224157343643055812458310531122290475061344,
76356352061392560182122623978066368157527676887330318589595398242543350490820389951323937025297435,
77110519177799495679715954962777969722908452942246370969119405772195151998086534533030569544793589,
501081908354272234461285624616952186099976621663429995514430250920706538369631668729886920473922827152905344943,
77207895921077472802208495705432440139536845684001439910718806348523755745083468636229369075139464,
762931355451456146468951372990109509427001677855381013832407632639445989138157452672437249928480165229707]
set_option maxRecDepth 4096 in
lemma okTab5:CheckChart tab5:=by decide+kernel
def tab6:List ℕ:=[77116426957469083825476980090098366813461361258285083610792662172131128547198391541928292545486175,
76397001831358691630403571500812966726632420998521195240629335486463265693784362196829469135385220,
688775830616568012656929465270695487796341432796937341002130726121105340902729961755435826429920675367216,
688849645614510571037236979875595769447905007967503349000038877796673574644729607479500652831856635269458,
257037730345583720120099298792158308466124653398728915703926238818443747591442021792485432327355695844664,
257359585311576197190742875969367702625870637358215157038237622632533215944757323162814674246855415440132,
7626853454161781375153257948646230210473664397729466985723616534076438803684531467775722071348280143002765860887,
49908649024756652070705208517968607694888798819646629543430086136460382436116509769003780828656647083715500136]
set_option maxRecDepth 4096 in
lemma okTab6:CheckChart tab6:=by decide+kernel
def tab7:List ℕ:=[3952143838398389645935102466745308572620445479444760003171246476439713207707981649532599822950647729345543789,
762980116161711022428026479588731961470242423839959940686634076989488724910825310078342215035922196741088,
771980671255308599319478333003098059561427920794740854628995333199560532183274831665336296036032156756234,
714553365877573042612452754005957088939198523217030535435972327229921842059943581333884142246818905878571,
7146531051617471211771765325743044018219809706697873078060930975303104425417931061425578710353603344739046137847,
771351275797818564736219264118981934007640771596799523835652907488675505469744650549318358737512506986513,
765407181695372780360493620582352987631908465608077865000589220725747116351841390981628154339047666893733,
48501141127074653228145388007842836432423502314643464243596561265669058439234916651461651629591097858422]
set_option maxRecDepth 4096 in
lemma okTab7:CheckChart tab7:=by decide+kernel
def tab8:List ℕ:=[7635190186830616872315806928204408127264236663303984960916095555763344978604076095265708409375179346317586315441,
771976767021708442371315107039133554822239898482367323354372725490205699790638290824495981538419237136216,
648569962146468958631423891708283462761391139097305377303915860623537517793006246772232751764825938840287137835,
66190484521173325485005419840944617943203129104956511294634721344340340776052301502773939939047367185303,
76305719365356755534736085127346404375742155674279680991474119976770341094169042595348690596549344,
46538930801765148934425046880878299733352741977428839652276875491342880416609355739706163642169487218409,
60997429755844597507866981980795101286814014221182340914142589766835425916192846200710527439800107471201,
77107704089586201958259321444095334977471560706723205835339925841699122337025828766141139967443073]
set_option maxRecDepth 4096 in
lemma okTab8:CheckChart tab8:=by decide+kernel
def tab9:List ℕ:=[6871365024520356511221010704047676696864849529195224215585875687945462254635099033355971892664827253466786234005,
711806437030775862632550473749998200508090304089971330359249828212023398120152867180618430152111086478025,
763204751763123935276986959355527055305250060864194867896799960610061809117493973234827303340614507663083,
245857023432827860562970226048673149805429848635894052489245534904359442507807974204531092938862917851768,
2453210742435615429692372444681398071666925238362626356716763133319995980034801732582417657493021435504738214920,
765406623416563488905993889615149571207082038932374872882571246242753205129719016656555643150112046774747,
7625873932073229512820673957932929949467991708309321192454079790572397634152658185432024240574169652353496566668,
712138876638115297790578643783465612886669052088848812331788709124890070576738680380557509150570646843863]
set_option maxRecDepth 4096 in
lemma okTab9:CheckChart tab9:=by decide+kernel
def tab10:List ℕ:=[60710486052696745414101787172723482086430506801959075234998470040818082981419685579114355952118926976761,
772079868250359577770263554249513504971669521580894377168052329638488513929833272054575670842820348006499,
254306482466230514586541063999760408513354982337748840017528055792354649584821649892979337654619176834806,
712073216763980425084110906398956753103978047507853144292322914907807054071367731789472749253098967032075,
771974614637570652974585820773282319004374345045584118037842972766076927643456577932988645453695366990451,
772091585907808167999101532510840002727951991486920264334259341362147141480456905328522435552979157094022,
1444925291744428126358406823046242625965221549006379448296975437820766138950506616245536283555788038316258577528,
771041640592290884960656662809808544903197490455327765979207593556533539770424055270597712746617907773533]
set_option maxRecDepth 4096 in
lemma okTab10:CheckChart tab10:=by decide+kernel
def tab11:List ℕ:=[7627099344633844884661242733292032202226183735975807787455680561593118817190309780464289071722320145244147939949,
231491053624698865357939458085126636189756875647212841744402715688828873403176182321497535531773189313661,
77207895115668618665178652554788299064564842953527299013721495752915970543432993071355570936936406,
23485283788751952968348136188117667930685177206339988920546565451330935049707071159879282792148395555352439784428547259,
6874706104104869520105452782939010421907358046283692025730532262192189462174562599944241011721945745260108142743,
93164418916476056910819063708807619952392316025682141615277670656161304195060355144856163948457077858464,
77207959391052525731257984707953592983955491693659565377232374145876767011735427976943882208454191,
711836022644199240366641938155956050326364760469614668821574373232497380067137880829476897045536538295124]
set_option maxRecDepth 4096 in
lemma okTab11:CheckChart tab11:=by decide+kernel
def tab12:List ℕ:=[771039788502702791521691431871562656654773661507415045608279113200490766725314860922732567545633498426748,
77209159047217635714936799465673251799762053571869176177973914144482858632563618647056003157449338,
692391233153111173228733742785153806753114924373642819892496160313143854759057559547533430856861967483263,
77209159817267096909808092784253381102078388241626708708676288184313258790999547440556559677570032,
714569976300456141668324244517152993133133117621883811910897075770016911921216167685064337857806597470168,
77198111578466759197818352268922188880874126561028798635880147410327118753478530539756486707708013,
6876539664603942813376917751090632465756392868884672823673648400210451299983109410568706138517638857505297608028,
762799122604283727771154207361877043979113904374857930034728935563884601862078364066501004147595388691615]
set_option maxRecDepth 4096 in
lemma okTab12:CheckChart tab12:=by decide+kernel
def tab13:List ℕ:=[772009694073345353035457088330315422131120297211531419215888161724296987200268102472491135646880078798780,
2105890042842100745733930703594359218687755413491776642533816164068091138747970831255483993650933947888948710045,
6898861937898972577914507655254496308418862429976227048448076848599378110516568356609352373644630042960359222168,
771979070307693525745825936953252195785158415495158401210866410855658793876894228933855524649965008646713,
4611597110408728683617544944096745008049693177538765468932650071486218782098662079151351294102583530727837403239947398,
77112302356187765203608302258967410897576199289449088045568639258873967816414793667048459568887845,
6895056230825246548258439445858921290606821664298202271137317629572463621378325777429083850578966358659147875537,
7027568069360183197982937155332854639565703133797374684359792356409193048185301166025411651558241738700109967447]
set_option maxRecDepth 4096 in
lemma okTab13:CheckChart tab13:=by decide+kernel
def data:=(((tab0++(tab1++tab2))++((tab3++tab4)++(tab5++tab6)))++((tab7++(tab8++tab9))++((tab10++tab11)++(tab12++tab13))))
lemma all_sound:CheckChart data:=(glueChart (glueChart (glueChart okTab0 (glueChart okTab1 okTab2)) (glueChart (glueChart okTab3 okTab4) (glueChart okTab5 okTab6))) (glueChart (glueChart okTab7 (glueChart okTab8 okTab9)) (glueChart (glueChart okTab10 okTab11) (glueChart okTab12 okTab13))))
def totals:=data.map chartSide
set_option maxRecDepth 12000 in
lemma totalsLen:totals.length=112:=by decide+kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma coprime:totals.Pairwise (fun a b=>Nat.gcd a b=1):=by decide+kernel
lemma ready:Ready totals:=by
 intro L h
 obtain⟨x,hx,rfl⟩:=lmM.mp h
 exact⟨recChart x,all_sound x hx⟩
lemma inventory:
  ∃(L:Fin 112->ℕ) (c:Fin 112->Chart),
   (∀i,Sound (L i) (c i))∧∀i j,i≠j->Nat.gcd (L i) (L j)=1:=by
 let ix:=fun i:Fin 112=>i.cast totalsLen.symm
 let L:=fun i=>totals.get (ix i)
 have a(i):∃c,Sound (L i) c:=
  ready _ (List.mem_iff_get.mpr ⟨ix i,rfl⟩)
 refine⟨L,fun i=>Classical.choose (a i),fun i=>Classical.choose_spec (a i),?_⟩
 intro i j ne
 have H:=List.pairwise_iff_get.mp coprime
 rcases ne.lt_or_gt with lt|gt
 ·exact H (ix i) (ix j) lt
 ·rw[Nat.gcd_comm]
  exact H (ix j) (ix i) gt
end Ch
namespace Ch
open Ob
-- Rays use base 2^17 for a slope and two position increments. Each
-- base-96 digit specifies rotation and offsets from the scaled guide.
private def guides:List ℕ:=
[694689566602824510184706330684306798631007645396035143215945155868627165888613717026847104,
755931489019010294330619172191612877554127230544038056052808832331984656607848555868269696,
42803616463958180908492645077590550511131326768488906837067632584249971135088100545409391744,
47607765016632575911970963459410631539992818781243158960790197463831632200613525323285330016,
42804042637441198363131051328711319314531166824320901805150992491901518662188696557034957536,
57055913038096947777004785830178211049683545075001947684932793761675503254729056040215806785,
694263392302815658311506967072650971078155047547702389077897256901645672675555943196470368,
910559404139676612692611568567995543756210171298660209866094075654737068604862059402939264,
694263392289905151334822036452549088091471153285000319555792682968342045955452512527258720,
22428756971876573374475630759390214288981755273624731974060337274677668244900074271579106144,
57055912802731520731841504197187636582420640189036040120122726911921978644470905936563057280,
725507828166601289974953482870533035613113152731300227384628316923953529545508847398080736,
9494427115087718942399620061454065705787163259785064144342048387441150098541173395128970667031651,
8013992893588291011281907473214786431392794310331950900311686543830638089366453624002297832168704,
8014059096598219852518586002752849840125739888137706673808976641368002220163757205583197989020480,
8013993458889161695272210497999798991863954563829943589894412850560634226859801139076690663091489,
129263202945433619054883740964383015976181733947522024217640701717886226021136655588568538051073,
8139213568466456097276430656636786944189179792634627664699915998290609128456470734810777884201985,
5672588309444921322305473086781616226872628464283136155123601049880512717564175723937377321857632,
145397539386867323851319291896273661676056255942471852130314220558948350485643671038734425473728,
8014059096819919178936962246472184212713967651854281193029579777579886617196746009270136214675040,
8139149402077983093714548914192325092629544555034021182818035451097648200544001422689635951374913,
8139149402497603724481680703542030939395917142544941766279429378630213713502276298858543005776480,
129196999295623829106114407547697918728757106386144655077610355119522873771370943425542900372417,
57570733649676486656339598777967471535761149330525389973294186317756351338542745353486049035776,
9615202121339143306083392531133566847929325743706662565415249118003474745265291394959769161884480]
private def readBlock(p d s g a:ℕ):Block:=
 let e:=g%32+1
 let u:=g/32%64
 let v:=g/2048%64
 ⟨s*e/p+a/2%3-1,a%2==1,(s+d)*u/p+a/6%4-1,s*v/p+a/24%4-1,e,u,v⟩
private def unroll(p d s:ℕ):ℕ->ℕ->ℕ->List Block
| 0,_,_=>[]
| n+1,g,a=>readBlock p d s g a::unroll p d s n (g/131072) (a/96)
private def twin(b:Block):Block:=
 ⟨33*b.d-b.k-1,b.r,33*b.v-b.y,33*b.u-b.x,b.d,b.v,b.u⟩
private def flipStep(b:Block):List Block->List Block
| []=>[twin b]
| c::l=>if b.d=c.d then c::twin b::l else twin b::c::l
private def readRay(p d i:ℕ) (l:List ℕ):Ray:=
 let j:=(p-d)/step d-i
 let a:=l[min i j]?.getD 0
 let s:=16*p+step d*min i j
 let t:=unroll p d s (span p) (guides[a%26]?.getD 0) (a/26)
 ⟨16*p+step d*i,if i<=j then t else t.foldr flipStep []⟩
private abbrev audit(p d n:ℕ) (l:List ℕ):=
 ∀i∈List.range n,Good p d (step d*i) (readRay p d i l)
private lemma checked(p d n:ℕ) (l:List ℕ) (h:audit p d n l):Rays p d n:=
 fun i hi=>⟨_,h i (List.mem_range.mpr hi)⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma bank48D0:Rays 48 0 24:=
 checked 48 0 24 [4856543614655813557731535499208788018,
5114303771584183261948477333595129995,
5632179770583857770368495673283079805,
5114275447425036140522331547797762313,
4202021067961257595738297066115662975,
5109582199215566685530243720227473355,
5109581755435470186921743858421925121,
4202021071464132047680256456647246037,
5109581896406668052728001142905542421,
4591677573244209558442288663727901089,
4330631994164892987287023355270023336,
5109905303601727841738991388621387485,
5109327145854153465973060657293555487] (by decide+kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma bank48D1:Rays 48 1 48:=
 checked 48 1 48 [1212786123077215996919790443064346432,
4974272852376871021587262414666639526,
7320472523315952231298831127063098651,
4461791390785914050916512670852912846,
4460438930407290255863663993382532039,
5889031690617494977027442437819719173,
4330546872768652643219234896175127832,
8106908979781312957736163487412468213,
7320627597214207517266609820427670468,
4460414411940441736822323889539273317,
7319457218519633152692053203145718724,
4200413601008337644394084011928305358,
4460524564704529876124636366633570512,
5150493537019791405177272218994725826,
4454702570534509115014928518855883233,
4209871425005429396206542338987064374,
4238637927921191065694875080323319616,
4492912072606621736128679564973942950,
7358430827137208485151220727694706020,
4492913137369966089856754793116611518,
7317835871627606052468402404198587487,
4979671241888249129924243673187807990,
7320543365789747583409955936147865308,
4460442453617295776859935850459153165] (by decide+kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma bank48D2:Rays 48 2 24:=
 checked 48 2 24 [4979671974321376952206881323663875099,
4982715591250531598218434781244440968,
4982716195795477748345377702944326809,
8099802246773706818696972204233012661,
7317765699380980313354559913798874037,
7320471495610514180640579668744032634,
4501033880244811503597902094008156764,
4460100081277097281135450765287014094,
4460118321618298402094128022319160625,
7320867533444103973843844522582799640,
4501030693038000066022867547377373115,
4203363410476753521378127677861775201] (by decide+kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma bank62D0:Rays 62 0 31:=
 checked 62 0 31 [113437228930631131264867231228930227266,
415732888377392376330068858959473770381,
689523324938412332656008461875985959070,
412974939582078349314660093180047717306,
415700079202808751065424912796189915087,
979962815472049861213749398741332718522,
690157903131871792443653715129954419383,
415732549052611140998722032747164171575,
493636886263695779722839324382953539876,
979962871849033366788671876752473857750,
703420237278346063887140511493028792138,
418817836058281651294164918403671595454,
690157509113892948625561491563076561101,
415732155037659083381092522322060650985,
702703460861105611522110001343547816691,
418819189105885820463421240981822374842] (by decide+kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma bank62D1:Rays 62 1 62:=
 checked 62 1 62 [191245672879395615589670329125495697135,
705629693214887636597440850431214960682,
977105474911220345123950671867149743034,
191245588136629003664145076836784514564,
700554778431987323169669546445180902446,
415694903321764090112134825887466079501,
702512669524422783913707145826994638823,
702665236241530180695055447337350990951,
705623001934476277650955912148264373990,
428210693382800918658656392924448168515,
494447376035369103187614918179128799852,
428332058924805769355137734178771645711,
700562840340691309187482978802260453222,
481168719676148114042138622885689739441,
702510890238429379852023934747653189189,
428332453563690307286481864073182406149,
490777882914955275760219164572751105775,
481357994533953416550622724021453490175,
705628439156900246866130096311326578723,
702665476905060957785900493465400742873,
456258721875107671429947154343243174059,
428210355744832366576326965373367423193,
428332044096484586094898848414859912591,
705653104087177143639562625913229821382,
706443185228268597416463384618545012462,
429116825688080990698448441266545131590,
415703046482281233345439875046273796479,
144486997398887550354177998502719963206,
706401240752365234792596299228039202350,
428178896360314714990524597311406038717,
415180745438651470500905110039847323466] (by decide+kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma bank62D2:Rays 62 2 31:=
 checked 62 2 31 [403230051550909952941515906312305730125,
777613488106346350745900222909862186321,
702765601840156900015329358609529631674,
777583721059056678295153139658884119752,
478340672898414250599770398811447952841,
703415068030532946282329055173776674751,
702765686162819648913221557650437799223,
431287111698921107935733202269849625880,
702770707003926150863671409829788306949,
478309549062316483391874330302534316752,
702505478438229838399581970809122334019,
431287086189852511116466049557352454023,
702765292144840805094003966340346598377,
428202475877629957755641720017931294945,
432069147194306460561525537704192649834,
705623241392935284185597779880981867622] (by decide+kernel)
end Ch
namespace Ch
open Ob
structure Tag where
 a:ℕ
 p:ℕ
 e:ℕ
 deriving DecidableEq
def Tag.num(t:Tag):ℕ:=t.a*t.e
def Tag.den(t:Tag) (L:ℕ):ℕ:=L*t.p
def Live(c:Chart) (t:Tag):Prop:=
 t.a∈sides c∧Palette t.p∧Rate t.p t.e
def K:ℕ:=2147483648
variable{L M p q e f a b:ℕ} {c d:Chart} {u v:Tag}
lemma sideRange(hc:Sound L c) (ha:a∈sides c):0< a∧a< L:=by
 obtain⟨_,_,hw,hh,sum,_,_,_,inside,_⟩:=hc
 rcases List.mem_cons.mp ha with rfl|ha
 ·omega
 rcases List.mem_cons.mp ha with rfl|ha
 ·omega
 obtain⟨s,hs,rfl⟩:=lmM.mp ha
 have t:=inside s hs
 omega
lemma sideApart(hc:Sound L c) (ha:a∈sides c) (hb:b∈sides c)
  (hne:a≠b):apart a b:=by
 obtain⟨i,rfl⟩:=List.mem_iff_get.mp ha
 obtain⟨j,rfl⟩:=List.mem_iff_get.mp hb
 have pair:=List.pairwise_iff_get.mp hc.2.2.2.2.2.2.2.1
 rcases lt_trichotomy i j with H|H|H
 ·exact pair _ _ H
 ·exact False.elim (hne (by rw[H]))
 ·unfold apart
  rw[max_comm,Nat.gcd_comm]
  exact pair _ _ H
lemma tagBounds(hc:Sound L c) (h:Live c u):
  0< u.num∧u.num< u.den L∧u.den L<=K:=by
 obtain⟨ha,hp,he⟩:=h
 have apos:=sideRange hc ha
 have epos:=he.1
 have ep:u.e< u.p:=by omega
 unfold Tag.num Tag.den
 refine⟨Nat.mul_pos apos.1 epos,?_,?_⟩
 ·exact tlt (ntR apos.2 epos) (nmL L ep.le)
 ·have hl:=hc.2.1
  unfold K
  rcases hp with hp|hp<;>rw[hp]<;>omega
lemma distinctRates(hp:Palette p) (hq:Palette q)
  (he:Rate p e) (hf:Rate q f) (E:e*q=f*p):p=q∧e=f:=by
 rcases hp with rfl|rfl<;>rcases hq with rfl|rfl<;>omega
private lemma slopeSmall(he:Rate p e) (hq:Palette q):
  0< e*q∧e*q<=2048∧2∣e*q:=by
 rcases hq with rfl|rfl<;>omega
private lemma boundRel{r s:ℕ}
  (ha:0< a) (_hb:0< b) (hr:0< r) (hs:0< s)
  (hr':r<=1024) (hs':s<=1024)
  (h:a*r=b*s):max a b<=1024*Nat.gcd a b:=by
 let g:=Nat.gcd a b
 have hg:0< g:=Nat.gcd_pos_of_pos_left _ ha
 have eq:(a/g)*r=(b/g)*s:=by
  apply Nat.eq_of_mul_eq_mul_left hg
  rw[←Nat.mul_assoc,←Nat.mul_assoc g (b/g),Nat.mul_div_cancel' (ngL a b),
   Nat.mul_div_cancel' (ngR a b)]
  exact h
 have x:=Nat.coprime_div_gcd_div_gcd hg
 have ax:=x.dvd_of_dvd_mul_left (show a/g∣(b/g)*s from
  ⟨r,eq.symm⟩)
 have by':=x.symm.dvd_of_dvd_mul_left (show b/g∣(a/g)*r from⟨s,eq⟩)
 have a':=nmR g ((Nat.le_of_dvd hs ax).trans hs')
 have b':=nmR g ((Nat.le_of_dvd hr by').trans hr')
 rw[ndc (ngL a b)] at a'
 rw[ndc (ngR a b)] at b'
 exact max_le a' b'
lemma separate(hc:Sound L c) (hu:Live c u) (hv:Live c v)
  (eq:u.num*v.den L=v.num*u.den L):u=v:=by
 obtain⟨u,p,e⟩:=u
 obtain⟨v,q,f⟩:=v
 obtain⟨ha,hp,he⟩:=hu
 obtain⟨hb,hq,hf⟩:=hv
 dsimp only[Tag.num,Tag.den] at eq
 dsimp only at ha hp he hb hq hf
 have E:u*(e*q)=v*(f*p):=by
  apply Nat.eq_of_mul_eq_mul_left (show 0< L from lt_trans (by decide) hc.1)
  calc
   _=u*e*(L*q):=by ring
   _=_:=eq
   _=_:=by ring
 have ha':=(sideRange hc ha).1
 have hb':=(sideRange hc hb).1
 have h:u=v:=by
  by_contra ne
  obtain⟨e1,e2,r,er⟩:=slopeSmall he hq
  obtain⟨f1,f2,s,fs⟩:=slopeSmall hf hp
  rw[er,fs] at E
  have w:u*r=v*s:=by
   apply Nat.eq_of_mul_eq_mul_left (show 0<2 by decide)
   calc
    _=u*(2*r):=by ring
    _=_:=E
    _=_:=by ring
  exact(Nat.not_le_of_lt (sideApart hc ha hb ne))
   (boundRel ha' hb' (by omega) (by omega) (by omega) (by omega) w)
 subst v
 obtain⟨rfl,rfl⟩:=distinctRates hp hq he hf (Nat.eq_of_mul_eq_mul_left ha' E)
 rfl
lemma between(hc:Sound L c) (hu:Live c u) (hv:Live d v)
  (cop:Nat.gcd L M=1):u.num*v.den M≠v.num*u.den L:=by
 rintro eq
 have aL:=hc.2.2.2.2.2.2.1 u.a hu.1
 have HA:L.Coprime u.a:=(show u.a.Coprime L from aL).symm
 have HM:L.Coprime M:=cop
 have p:L∣(u.e*v.p)*(u.a*M):=by
  refine⟨v.num*u.p,?_⟩
  calc
   _=u.num*v.den M:=by unfold Tag.num Tag.den;ring
   _=_:=eq
   _=_:=by unfold Tag.den;ring
 have j:=(HA.mul_right HM).dvd_of_dvd_mul_right p
 have⟨pos,bnd,_⟩:=slopeSmall hu.2.2 hv.2.1
 exact Nat.not_le_of_lt hc.1 ((Nat.le_of_dvd pos j).trans bnd)
def Near(w k:ℕ) (u:Tag) (L:ℕ):Prop:=
 k*u.den L< w*u.num+8*u.den L∧w*u.num< k*u.den L+8*u.den L
private lemma closeSide{w k i j r s:ℕ} (hr:0< r) (hs:0< s)
  (br:r<=K) (bs:s<=K) (big:16*K*K<=w)
  (ha:k*r< w*i+8*r) (hb:w*j< k*s+8*s):j*r<=i*s:=by
 by_contra h
 have h1:i*s+1<=j*r:=by omega
 have h2:=nmL w h1
 have h3:=ntR ha hs
 have h4:=ntR hb hr
 have h5:16*r*s<=w:=
  (nml (nmL 16 br) bs).trans big
 nlinarith only[h2,h3,h4,h5]
lemma near_eq{w k:ℕ} (hc:Sound L c) (hd:Sound M d)
  (hu:Live c u) (hv:Live d v) (big:16*K*K<=w)
  (a:Near w k u L) (b:Near w k v M):
  u.num*v.den M=v.num*u.den L:=by
 obtain⟨eu,du,ku⟩:=tagBounds hc hu
 obtain⟨ev,dv,kv⟩:=tagBounds hd hv
 exact le_antisymm
  (closeSide (ev.trans dv) (eu.trans du) kv ku big b.1 a.2)
  (closeSide (eu.trans du) (ev.trans dv) ku kv big a.1 b.2)
end Ch
namespace Mo
open Finset Pt
structure Box where
 x:ℕ
 y:ℕ
 w:ℕ
 h:ℕ
def Box.rect(a:Box):Rect:=⟨a.x,(a.x:ℤ)+a.w,a.y,(a.y:ℤ)+a.h⟩
def Box.nodes(a:Box):=
 Ico a.x (a.x+a.w)×ˢIco a.y (a.y+a.h)
lemma Box.size(a:Box):a.nodes.card=a.w*a.h:=by
 simp[nodes]
lemma Box.mem(a:Box) (i j:ℕ):
  (i,j)∈a.nodes↔a.x<=i∧i< a.x+a.w∧a.y<=j∧j< a.y+a.h:=by
 simp[nodes,and_assoc]
def delta(F:Test) (z:ℕ×ℕ):=
 F z.1 z.2-F ((z.1:ℤ)+1) z.2-F z.1 ((z.2:ℤ)+1)+F ((z.1:ℤ)+1) ((z.2:ℤ)+1)
lemma telescope(f:ℕ->ℤ) (a n:ℕ):
  (∑i∈Ico a (a+n),(f i-f (i+1)))=f a-f (a+n):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[←Nat.add_assoc,sum_Ico_succ_top (Nat.le_add_right a n),ih]
  omega
lemma Box.boundary(F:Test) (a:Box):
  ∑z∈a.nodes,delta F z=mass F a.rect:=by
 unfold nodes
 rw[sum_product]
 let m:=fun i:ℕ=>F i a.y-F i ((a.y:ℤ)+a.h)
 calc
  _=∑i∈Ico a.x (a.x+a.w),(m i-m (i+1)):=by
   apply sCg rfl
   intro i _
   let f:=fun j:ℕ=>F i j-F ((i:ℤ)+1) j
   calc
    _=∑j∈Ico a.y (a.y+a.h),(f j-f (j+1)):=by
     apply sCg rfl
     intro j _
     simp only[delta,f,Nat.cast_add,Nat.cast_one]
     omega
    _=_:=by
     rw[telescope]
     simp only[f,m,Nat.cast_add,Nat.cast_one]
     omega
  _=_:=by
   rw[telescope]
   simp only[m,mass,rect,Nat.cast_add]
   omega
abbrev Box.Fits(w h:ℕ) (a:Box):=a.x+a.w<=w∧a.y+a.h<=h
abbrev Box.Separate(a b:Box):=a.x+a.w<=b.x∨b.x+b.w<=a.x∨
  a.y+a.h<=b.y∨b.y+b.h<=a.y
lemma mass_of_area{ι:Type} {w h:ℕ} (s:Fs ι) (a:ι->Box)
  (fits:∀i∈s,(a i).Fits w h)
  (apart:∀i∈s,∀j∈s,i≠j->(a i).Separate (a j))
  (area:∑i∈s,(a i).w*(a i).h=w*h) (F:Test):
  (∑i∈s,mass F (a i).rect)=mass F (frame w h):=by
 classical
 let z:Box:=⟨0,0,w,h⟩
 have disj:(s:Set ι).PairwiseDisjoint (fun i=>(a i).nodes):=by
  intro i hi j hj ne
  apply dsL.mpr
  rintro⟨x,y⟩ u v
  have hx:=(Box.mem _ _ _).mp u
  have hy:=(Box.mem _ _ _).mp v
  have hz:=apart i hi j hj ne
  omega
 have sub:s.biUnion (fun i=>(a i).nodes)⊆z.nodes:=by
  rintro⟨x,y⟩ hxy
  obtain⟨i,hi,hni⟩:=mBU.mp hxy
  have hx:=(Box.mem _ _ _).mp hni
  have hf:=fits i hi
  dsimp only[z]
  rw[Box.mem]
  dsimp only
  omega
 have eq:=eq_of_subset_of_card_le sub (by
  rw[card_biUnion disj]
  simp only[Box.size,z,area,le_refl])
 calc
  _=∑v∈s.biUnion (fun i=>(a i).nodes),delta F v:=by
   rw[sum_biUnion disj]
   exact sCg rfl fun i _=>(Box.boundary F (a i)).symm
  _=_:=by
   rw[eq,Box.boundary]
   simp[frame,z,Box.rect]
end Mo
namespace Ch
open Mo Pt Finset
deriving instance DecidableEq for Sq
def asBox(s:Sq):Box:=⟨s.x,s.y,s.a,s.a⟩
abbrev Cell:=Bool⊕Sq⊕Sq
def units(c:Chart):Fs Cell:=
 univ.disjSum (c.parts.toFinset.disjSum c.parts.toFinset)
def edge(c:Chart):Cell->ℕ
 | .inl false=>c.w
 | .inl true=>c.h
 | .inr (.inl s)=>s.a
 | .inr (.inr s)=>s.a
def pal:Cell->ℕ
 | .inl _=>48
 | .inr (.inl _)=>48
 | .inr (.inr _)=>62
def region(c:Chart):Cell->Rect
 | .inl false=>frame c.w c.w
 | .inl true=>shift c.w 0 (frame c.h c.h)
 | .inr (.inl s)=>shift 0 c.w (asBox s).rect
 | .inr (.inr s)=>shift c.w c.h (turn (asBox s).rect)
variable{c:Chart} {L:ℕ} {i j:Cell}
lemma pal_ok(i:Cell):Palette (pal i):=by
 rcases i with _|(_|_)<;>simp[pal,Palette]
lemma listed(hi:i∈units c):edge c i∈sides c:=by
 rcases i with(_|_)|(s|s)
 ·simp[edge,sides]
 ·simp[edge,sides]
 ·simp only[units,dsRin,dsLin,mFs] at hi
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (lmM.mpr ⟨s,hi,rfl⟩))
 ·simp only[units,dsRin,mFs] at hi
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (lmM.mpr ⟨s,hi,rfl⟩))
private lemma pair{α:Type} {f:α->α->Prop} {a b:α}
  {l:List α} (hl:l.Pairwise f) (ha:a∈l) (hb:b∈l) (ne:a≠b):
  f a b∨f b a:=by
 obtain⟨i,rfl⟩:=List.mem_iff_get.mp ha
 obtain⟨j,rfl⟩:=List.mem_iff_get.mp hb
 have p:=List.pairwise_iff_get.mp hl
 rcases lt_trichotomy i j with h|h|h
 ·exact .inl (p i j h)
 ·exact False.elim (ne (by rw[h]))
 ·exact .inr (p j i h)
private lemma neApart{a b:ℕ} (v:apart a b):a≠b:=by
 rintro rfl
 simp[apart] at v
 omega
private lemma diff(hc:Sound L c):(sides c).Nodup:=
 List.Pairwise.imp (fun h=>neApart h) hc.2.2.2.2.2.2.2.1
private lemma lab(hc:Sound L c):c.parts.Pairwise (fun a b=>a.a≠b.a):=by
 have h:=(List.nodup_cons.mp (List.nodup_cons.mp (diff hc)).2).2
 rw[List.Nodup,List.pairwise_map] at h
 exact h
private lemma nd(hc:Sound L c):c.parts.Nodup:=by
 apply(lab hc).imp
 intro a b ne e
 exact ne (cgA Sq.a e)
lemma cell_unique(hc:Sound L c) (hi:i∈units c) (hj:j∈units c)
  (side:edge c i=edge c j) (code:pal i=pal j):i=j:=by
 have w:=(List.nodup_cons.mp (diff hc)).1
 have h:=(List.nodup_cons.mp (List.nodup_cons.mp (diff hc)).2).1
 have wh:c.w≠c.h:=fun e=>w (List.mem_cons.mpr (Or.inl e))
 have noW(s) (hs:s∈c.parts):c.w≠s.a:=fun e=>
  w (List.mem_cons_of_mem _ (lmM.mpr ⟨s,hs,e.symm⟩))
 have noH(s) (hs:s∈c.parts):c.h≠s.a:=fun e=>
  h (lmM.mpr ⟨s,hs,e.symm⟩)
 have one(s t) (hs:s∈c.parts) (ht:t∈c.parts) (e:s.a=t.a):s=t:=by
  by_contra ne
  rcases pair (lab hc) hs ht ne with f|f
  ·exact f e
  ·exact f e.symm
 rcases i with(_|_)|(s|s)<;>rcases j with(_|_)|(t|t)<;>
  simp only[units,edge,pal,dsRin,dsLin,mFs] at*<;>
  first | rfl | contradiction | exact False.elim (wh side) | exact False.elim (wh side.symm) | exact False.elim (noW _ hj side) | exact False.elim (noW _ hi side.symm) | exact False.elim (noH _ hj side) | exact False.elim (noH _ hi side.symm) | rw[one _ _ hi hj side]
lemma tile_count(hc:Sound L c):(∑i∈units c,span (pal i))=1220:=by
 simp[units,sum_disjSum,pal,span,List.toFinset_card_of_nodup (nd hc),hc.2.2.2.2.2.1]
lemma box_mass(hc:Sound L c) (F:Test):
  ∑s∈c.parts.toFinset,mass F (asBox s).rect=mass F (frame c.w c.h):=by
 have hn:=nd hc
 obtain⟨_,_,_,_,_,_,_,_,inside,dis,area⟩:=hc
 apply mass_of_area _ asBox _ _ _ F
 ·intro s hs
  exact(inside s (mFs.mp hs)).2
 ·intro s hs t ht ne
  rcases pair dis (mFs.mp hs) (mFs.mp ht) ne with f|f
  ·exact f
  ·simp only[Box.Separate,asBox]
   omega
 ·dsimp only[asBox]
  rw[List.sum_toFinset _ hn]
  exact area
lemma chart_mass(hc:Sound L c) (F:Test):
  ∑i∈units c,mass F (region c i)=mass F (frame L L):=by
 have a:∑s∈c.parts.toFinset,mass F (shift 0 c.w (asBox s).rect)=
   mass F (shift 0 c.w (frame c.w c.h)):=
  box_mass hc (fun x y=>F (0+x) (c.w+y))
 have b:∑s∈c.parts.toFinset,mass F (shift c.w c.h (turn (asBox s).rect))=
   mass F (shift c.w c.h (turn (frame c.w c.h))):=by
  have f:∀r,mass F (shift c.w c.h (turn r))=
    mass (fun x y=>F (c.w+y) (c.h+x)) r:=by
   intro r
   simp only[shift,turn,mass]
   omega
  simp only[f]
  exact box_mass hc _
 rw[←hc.2.2.2.2.1]
 simp only[units,sum_disjSum,Fintype.sum_bool,region,a,b]
 simp only[frame,mass,shift,turn,Nat.cast_add,
  add_zero,zero_add,add_comm (c.h:ℤ) (c.w:ℤ)]
 omega
lemma geometry(hc:Sound L c) (hi:i∈units c):
  let r:=region c i
  let a:=(edge c i:ℤ)
  0< a∧0<=r.l∧0<=r.b∧r.r<=L∧r.t<=L∧
  r.r-r.l=a∧r.t-r.b=a:=by
 have e:=hc.2.2.2.2.1
 have h:=(sideRange hc (listed hi)).1
 have ok:=hc.2.2.2.2.2.2.2.2.1
 rcases i with(_|_)|(s|s)<;>
  simp only[units,dsLin,dsRin,mFs,
   edge,region,frame,shift,turn,Box.rect,asBox] at*
 ·omega
 ·omega
 ·have:=ok s hi
  omega
 ·have:=ok s hi
  omega
end Ch
namespace Ch
open Ob Mo Pt Finset
lemma tables{p d r:ℕ} (hp:Palette p) (hd:d<=2)
  (hr:r< p) (par:d=1∨r%2=0):∃b,Good p d r b:=by
 have h:Rays p d (p/step d):=by
  rcases hp with rfl|rfl<;>interval_cases d
  ·exact bank48D0
  ·exact bank48D1
  ·exact bank48D2
  ·exact bank62D0
  ·exact bank62D1
  ·exact bank62D2
 by_cases e:d=1
 ·simpa only[step,if_pos e,one_mul] using h r (by simp[step,e,hr])
 have x:r/2< p/step d:=by
  simp only[step,if_neg e]
  omega
 rw[←show step d*(r/2)=r from by simp only[step,if_neg e];omega]
 exact h _ x
def stock(b:Ray) (t:ℕ):=(b.pieces.map (key t)).toFinset
def Close(p:ℕ) (s:ℤ) (k:ℕ):Prop:=
 0< k∧∃e,Rate p e∧|(k:ℤ)*p-s*e|<2*(p:ℤ)
lemma raw{p d r:ℕ} {b:Ray} (g:Good p d r b) (t:ℕ):
  (stock b t).card=span p∧
  Pck (stock b t) (frame (b.start+p*t+d) (b.start+p*t))∧
  ∀k∈stock b t,Close p (b.start+p*t:ℕ) k:=by
 classical
 obtain⟨hs,_,_,hlen,hfit,hpair,e0,e1,e2⟩:=g
 let l:=b.pieces
 let A:=(l.map (key t)).toFinset
 have nd:(l.map (key t)).Nodup:=by
  rw[List.Nodup,List.pairwise_map]
  apply hpair.imp
  intro a b hab
  have z:=nmR t hab.2.1
  have hlt:=hab.1
  change key t a≠key t b
  unfold key
  omega
 have member:∀k∈A,∃a∈l,key t a=k:=by
  intro k hk
  exact lmM.mp (mFs.mp hk)
 let get:=fun k=>if z:k∈A then Classical.choose (member k z) else default
 have data(k) (hk:k∈A):get k∈l∧key t (get k)=k:=by
  simp only[get,dif_pos hk]
  exact Classical.choose_spec (member k hk)
 let B:ℕ->Box:=fun k=>⟨left t (get k),low t (get k),wd k (get k).r,ht k (get k).r⟩
 have fit(k) (hk:k∈A):(B k).Fits (b.start+p*t+d) (b.start+p*t):=by
  obtain⟨ha,he⟩:=data k hk
  obtain⟨_,hx,hu,hy,hv,_⟩:=hfit _ ha
  dsimp only[Box.Fits,B,left,low]
  rw[show wd k (get k).r=_ from(cgA (fun z=>wd z (get k).r) he.symm).trans
    (wstep (get k) t),
    show ht k (get k).r=_ from(cgA (fun z=>ht z (get k).r) he.symm).trans
    (hstep (get k) t)]
  have:=along hx hu t
  exact⟨by omega,along hy hv t⟩
 have disj:∀i∈A,∀j∈A,i≠j->(B i).Separate (B j):=by
  intro i hi j hj ne
  obtain⟨ha,hki⟩:=data i hi
  obtain⟨hb,hkj⟩:=data j hj
  have hne:get i≠get j:=fun e=>ne (hki.symm.trans ((cgA (key t) e).trans hkj))
  have wi:=(cgA (fun z=>wd z (get i).r) hki.symm).trans (wstep (get i) t)
  have wj:=(cgA (fun z=>wd z (get j).r) hkj.symm).trans (wstep (get j) t)
  have hi':=(cgA (fun z=>ht z (get i).r) hki.symm).trans (hstep (get i) t)
  have hj':=(cgA (fun z=>ht z (get j).r) hkj.symm).trans (hstep (get j) t)
  simp only[Box.Separate,B,left,low,wi,wj,hi',hj']
  rcases sep_cases hpair ha hb hne with h | h
  ·rcases h.2.2 with z | z | z | z
   ·exact .inl (along z.1 z.2 t)
   ·exact .inr (.inl (along z.1 z.2 t))
   ·exact .inr (.inr (.inl (along z.1 z.2 t)))
   ·exact .inr (.inr (.inr (along z.1 z.2 t)))
  ·rcases h.2.2 with z | z | z | z
   ·exact .inr (.inl (along z.1 z.2 t))
   ·exact .inl (along z.1 z.2 t)
   ·exact .inr (.inr (.inr (along z.1 z.2 t)))
   ·exact .inr (.inr (.inl (along z.1 z.2 t)))
 have vol:∑k∈A,(B k).w*(B k).h=(b.start+p*t+d)*(b.start+p*t):=by
  have h(k):(B k).w*(B k).h=k*(k+1):=by
   dsimp only[B]
   cases e:(get k).r<;>simp[wd,ht,Nat.mul_comm]
  simp_rw [h]
  dsimp only[A]
  rw[List.sum_toFinset _ nd,volume]
  dsimp only[l]
  rw[e0,e1,e2]
  ring
 have ck(k) (hk:k∈A):Close p (b.start+p*t:ℕ) k:=by
  obtain⟨a,ha,rfl⟩:=member k hk
  obtain⟨pos,_,_,_,_,rate,h1,h2⟩:=hfit a ha
  refine⟨Nat.add_pos_left pos _,a.d,rate,?_⟩
  have ae:|(a.k:ℤ)*p-(b.start:ℤ)*a.d|<2*(p:ℤ):=by
   rw[Nat.mul_comm a.d b.start] at h1 h2
   rw[abs_lt]
   constructor<;>omega
  rw[show(key t a:ℤ)*p-((b.start+p*t:ℕ):ℤ)*a.d=(a.k:ℤ)*p-(b.start:ℤ)*a.d by
   unfold key;push_cast;ring]
  exact ae
 refine⟨(List.toFinset_card_of_nodup nd).trans (by simp[hlen,l]),?_,ck⟩
 refine⟨fun k=>(B k).rect,?_,?_⟩
 ·apply byCuts A _ _ _ _ (mass_of_area A B fit disj vol)
  ·simp only[frame,Rect.Proper];omega
  ·intro k hk
   have pos:=(ck k hk).1
   simp only[Rect.Proper,Box.rect,B]
   cases e:(get k).r<;>simp[wd,ht]<;>omega
 ·intro k _
  exact⟨(get k).r,by dsimp only[Box.rect,B];omega⟩
lemma initialise{p d s:ℕ} (hp:Palette p) (hs:2000<=s)
  (hd:d<=2) (par:d=1∨s%2=0):
  ∃b t,Good p d (s%p) b∧b.start+p*t=s:=by
 have ph:0< p:=by omega
 have ep:d=1∨(s%p)%2=0:=by
  rcases hp with rfl|rfl<;>omega
 obtain⟨b,hb⟩:=tables hp hd (Nat.mod_lt s ph) ep
 have low:=hb.2.1
 have rem:=hb.2.2.1
 have H:b.start/p<=s/p:=Nat.div_le_div_right (by omega)
 refine⟨b,s/p-b.start/p,hb,?_⟩
 have u:=Nat.mod_add_div s p
 have v:=Nat.mod_add_div b.start p
 rw[rem] at v
 rw[Nat.mul_sub]
 omega
lemma place{p s d:ℕ} (hp:Palette p) (hs:2000<=s)
  (hd:d<=2) (par:d=1∨s%2=0):
  ∃A:Ns,A.card=span p∧Pck A (frame (s+d) s)∧∀k∈A,Close p s k:=by
 obtain⟨b,t,h,eq⟩:=initialise hp hs hd par
 have a:=raw h t
 rw[eq] at a
 exact⟨_,a⟩
lemma pairPlace{p:ℕ} {x y:ℤ} (hp:Palette p) (hx:2000<=x) (hy:2000<=y)
  (hd:|x-y|<=2) (par:x%2=0∨y%2=0):
  ∃A:Ns,A.card=span p∧Pck A ⟨0,x,0,y⟩∧
    ∀k∈A,Close p (min x y) k:=by
 rw[abs_le] at hd
 rcases le_total y x with h|h
 ·obtain⟨A,ha,hp',cq⟩:=place (s:=y.toNat) (d:=(x-y).toNat) hp
   (by omega) (by omega) (by omega)
  rw[show frame (y.toNat+(x-y).toNat) y.toNat=⟨0,x,0,y⟩ by
   simp only[frame];congr 1<;>omega] at hp'
  rw[show min x y=(y.toNat:ℤ) by omega]
  exact⟨A,ha,hp',cq⟩
 ·obtain⟨A,ha,hp',cq⟩:=place (s:=x.toNat) (d:=(y-x).toNat) hp
   (by omega) (by omega) (by omega)
  have e:=hp'.transpose
  rw[show turn (frame (x.toNat+(y-x).toNat) x.toNat)=⟨0,x,0,y⟩ by
   simp only[frame,turn];congr 1<;>omega] at e
  rw[show min x y=(x.toNat:ℤ) by omega]
  exact⟨A,ha,e,cq⟩
end Ch
namespace Ch
open Mo Pt
def cutX(L w z:ℤ):ℤ:=(w*z)/L
def cutY(L w h z:ℤ):ℤ:=
 if z=L then h else if w< h then 2*((w*z+(2*L-1))/(2*L)) else 2*((w*z)/(2*L))
def zoom(L w h:ℤ) (r:Rect):Rect:=
 ⟨cutX L w r.l,cutX L w r.r,cutY L w h r.b,cutY L w h r.t⟩
abbrev wide(K:ℤ):ℤ:=16*K*K+1
structure Target(L w h:ℤ):Prop where
 side:2048< L
 small:L<33554432
 width:wide K< w
 height:wide K< h
 gap:|w-h|<=2
 even:h%2=0
abbrev xlen(r:Rect):ℤ:=r.r-r.l
abbrev ylen(r:Rect):ℤ:=r.t-r.b
structure SmallCell(L w a:ℤ) (r:Rect):Prop where
 x:2000<=xlen r
 y:2000<=ylen r
 gap:|xlen r-ylen r|<=2
 even:ylen r%2=0
 near:|L*min (xlen r) (ylen r)-a*w|<=2*L
namespace Target
variable{L w h:ℤ}
lemma pos(t:Target L w h):0< L:=lt_trans (by decide) t.side
lemma lower(t:Target L w h):2002*L<=w:=by
 have s:=t.small
 have e:=t.width
 unfold wide K at e
 omega
lemma boundX(t:Target L w h) (z:ℤ):-L< L*cutX L w z-w*z∧L*cutX L w z-w*z<=0:=by
 have a:=ien (w*z) t.pos.ne'
 have b:=ielt (w*z) t.pos
 have e:=ied (w*z) L
 unfold cutX
 omega
lemma boundY(t:Target L w h) (z:ℤ):
  (if w< h then 0 else -2*L)<=L*cutY L w h z-w*z∧
  L*cutY L w h z-w*z<=(if w< h then 2*L else 0):=by
 have hp:0<2*L:=by have:=t.pos;omega
 unfold cutY
 by_cases e:z=L
 ·rw[if_pos e,e]
  have g:=abs_le.mp t.gap
  have a:=mlL g.1 t.pos.le
  have b:=mlL g.2 t.pos.le
  by_cases d:w< h
  ·simp only[if_pos d]
   have c:=mlL d.le t.pos.le
   constructor<;>linarith only[a,b,c]
  ·simp only[if_neg d]
   have c:=mlL (le_of_not_gt d) t.pos.le
   constructor<;>linarith only[a,b,c]
 rw[if_neg e]
 by_cases d:w< h
 ·simp only[if_pos d]
  have a:=ien (w*z+(2*L-1)) hp.ne'
  have b:=ielt (w*z+(2*L-1)) hp
  have g:=ied (w*z+(2*L-1)) (2*L)
  constructor<;>linarith only[a,b,g]
 ·simp only[if_neg d]
  have a:=ien (w*z) hp.ne'
  have b:=ielt (w*z) hp
  have g:=ied (w*z) (2*L)
  constructor<;>linarith only[a,b,g]
lemma parity(t:Target L w h) (z:ℤ):cutY L w h z%2=0:=by
 have:=t.even
 unfold cutY
 split_ifs<;>omega
lemma ends(t:Target L w h):zoom L w h ⟨0,L,0,L⟩=⟨0,w,0,h⟩:=by
 have hp:=t.pos
 have e:cutY L w h 0=0:=by
  have s:(2*L-1)/(2*L)=0:=Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp[cutY,hp.ne,s]
 have g:cutX L w L=w:=by
  have q:=t.boundX L
  by_contra ne
  rcases lt_or_gt_of_ne ne with v|v
  ·have a:=mlL (show cutX L w L+1<=w by omega) hp.le
   linarith only[a,q.1]
  ·have a:=mtL v hp
   linarith only[a,q.2]
 simp only[zoom,e,g]
 simp[cutX,cutY]
lemma resize(t:Target L w h) (r:Rect) (a:ℤ) (ha:0< a)
  (e:r.r-r.l=a) (f:r.t-r.b=a):SmallCell L w a (zoom L w h r):=by
 let u:=xlen (zoom L w h r)
 let v:=ylen (zoom L w h r)
 have ex:-L< L*u-a*w∧L*u-a*w< L:=by
  dsimp only[u,xlen,zoom]
  rw[←e]
  have s:=t.boundX r.l
  have q:=t.boundX r.r
  constructor<;>linarith only[s.1,s.2,q.1,q.2]
 have ey:-(2*L)<=L*v-a*w∧L*v-a*w<=2*L:=by
  dsimp only[v,ylen,zoom]
  rw[←f]
  have s:=t.boundY r.b
  have q:=t.boundY r.t
  by_cases b:w< h
  ·simp only[if_pos b] at s q
   constructor<;>linarith only[s.1,s.2,q.1,q.2]
  ·simp only[if_neg b] at s q
   constructor<;>linarith only[s.1,s.2,q.1,q.2]
 have hp:=t.pos
 have hbig:=t.lower
 have ew:w<=a*w:=by
  have h:=mlR (show(1:ℤ)<=a by omega) (show 0<=w by omega)
  simpa using h
 refine⟨?_,?_,?_,?_,?_⟩
 ·change 2000<=u
  by_contra q
  have b:=mtL (lt_of_not_ge q) hp
  linarith only[hp,ew,hbig,ex.1,b]
 ·change 2000<=v
  by_contra q
  have b:=mtL (lt_of_not_ge q) hp
  linarith only[ew,hbig,ey.1,b]
 ·change |u-v|<=2
  rw[abs_le]
  constructor
  ·by_contra ne
   have b:=mlL (show u-v<=-3 by omega) hp.le
   linarith only[ex.1,ey.2,b]
  ·by_contra ne
   have b:=mlL (show 3<=u-v by omega) hp.le
   linarith only[ex.2,ey.1,b]
 ·dsimp only[ylen,zoom]
  have:=t.parity r.b
  have:=t.parity r.t
  omega
 ·change |L*min u v-a*w|<=2*L
  rw[abs_le]
  rcases le_total u v with h|h
  ·rw[min_eq_left h]
   omega
  ·rw[min_eq_right h]
   omega
end Target
end Ch
namespace Ch
open Mo Ob Pt
variable{L p a e k:ℕ} {w s t D:ℤ} {u:Tag}
def SmallError(w:ℤ) (k:ℕ) (t:Tag) (L:ℕ):Prop:=
 |(k:ℤ)*t.den L-w*t.num|<4*(t.den L:ℤ)
lemma SmallError.toNear(hw:0<=w) (h:SmallError w k u L):Near w.toNat k u L:=by
 unfold SmallError at h
 unfold Near
 have:=abs_lt.mp h
 have e:((w.toNat:ℤ)*(u.num:ℤ))=w*u.num:=by rw[itn hw]
 have n:((k*u.den L:ℕ):ℤ)=(k:ℤ)*u.den L:=by simp
 have n':((w.toNat*u.num:ℕ):ℤ)=w*u.num:=by push_cast;exact e
 omega
lemma step_error(hL:0< L) (_hp:Palette p) (he:Rate p e)
  (hs:|(L:ℤ)*s-(a:ℤ)*w|<=2*(L:ℤ)) (hk:|(k:ℤ)*p-s*e|<2*(p:ℤ)):
  SmallError w k ⟨a,p,e⟩ L:=by
 have gL:(0:ℤ)< L:=by omega
 have ge:(0:ℤ)< e:=by omega
 have gp:(e:ℤ)< p:=by omega
 have H:=mtL gp gL
 have u:=abs_le.mp hs
 have v:=abs_lt.mp hk
 have a1:=mlR u.1 ge.le
 have a2:=mlR u.2 ge.le
 have b1:=mtL v.1 gL
 have b2:=mtL v.2 gL
 simp only[SmallError,Tag.den,Tag.num,Nat.cast_mul,abs_lt]
 constructor<;>linarith only[H,a1,a2,b1,b2]
lemma SmallError.ideal(pos:0< u.num) (lt:u.num< u.den L) (hd:0< D)
  (hw:|D*w-t|<4*D) (h:SmallError w k u L):
  |((u.den L:ℤ)*D)*k-(u.num:ℤ)*t|<8*((u.den L:ℤ)*D):=by
 have h1:(0:ℤ)< u.num:=by omega
 have g:=mtR (show(u.num:ℤ)< u.den L by omega) hd
 have ha:=abs_lt.mp hw
 have hb:=abs_lt.mp h
 have a1:=mtR ha.1 h1
 have a2:=mtR ha.2 h1
 have b1:=mtL hb.1 hd
 have b2:=mtL hb.2 hd
 rw[abs_lt]
 constructor<;>linarith only[g,a1,a2,b1,b2]
def Prepared(w:ℤ) (L a p:ℕ) (A:Ns):Prop:=
 ∀k∈A,0< k∧∃e,Rate p e∧SmallError w k ⟨a,p,e⟩ L
lemma singleCell(hL:0< L) (hp:Palette p) {r:Rect}
  (ok:SmallCell L w a r):
  ∃A:Ns,A.card=span p∧Pck A r∧Prepared w L a p A:=by
 obtain⟨A,ha,pa,eq⟩:=pairPlace hp ok.x ok.y ok.gap (.inr ok.even)
 have m:=pa.move r.l r.b
 rw[show shift r.l r.b ⟨0,xlen r,0,ylen r⟩=r by
  cases r;simp[shift,xlen,ylen]] at m
 refine⟨A,ha,m,?_⟩
 intro k hk
 obtain⟨pos,e,he,g⟩:=eq k hk
 exact⟨pos,e,he,step_error hL hp he ok.near g⟩
end Ch
namespace Ch
open Pt Mo Finset
variable{c:Chart} {L:ℕ} {w h:ℤ} {G:Cell->Ns}
def piece(c:Chart) (L:ℕ) (w h:ℤ) (i:Cell):=
 zoom L w h (region c i)
def GoodFill(c:Chart) (L:ℕ) (w h:ℤ) (G:Cell->Ns):Prop:=
 ∀i∈units c,(G i).card=span (pal i)∧Pck (G i) (piece c L w h i)∧
   Prepared w L (edge c i) (pal i) (G i)
def Complete(c:Chart) (L:ℕ) (w h:ℤ) (A:Ns):Prop:=
 A.card=1220∧Pck A ⟨0,w,0,h⟩∧
  ∀k∈A,0< k∧∃u,Live c u∧SmallError w k u L
lemma piece_size(hc:Sound L c) (ht:Target L w h) {i:Cell} (hi:i∈units c):
  SmallCell L w (edge c i) (piece c L w h i):=by
 obtain⟨a,_,_,_,_,e,f⟩:=geometry hc hi
 exact ht.resize _ _ a e f
lemma partition(hc:Sound L c) (ht:Target L w h):
  Tiling (units c) (piece c L w h) ⟨0,w,0,h⟩:=by
 apply byCuts
 ·have x:=ht.width
  have y:=ht.height
  unfold wide K at x y
  simp only[Rect.Proper]
  omega
 ·intro i hi
  have a:=(piece_size hc ht hi).x
  have b:=(piece_size hc ht hi).y
  unfold xlen at a
  unfold ylen at b
  unfold Rect.Proper
  omega
 ·intro F
  rw[←ht.ends]
  exact chart_mass hc (fun x y=>F (cutX L w x) (cutY L w h y))
lemma available(hc:Sound L c) (ht:Target L w h):∃G,GoodFill c L w h G:=by
 classical
 have existsA(i:Cell) (hi:i∈units c):=
  singleCell (show 0< L by have:=hc.1;omega) (pal_ok i) (piece_size hc ht hi)
 let G:=fun i=>if hi:i∈units c then Classical.choose (existsA i hi) else ∅
 refine⟨G,?_⟩
 intro i hi
 simp only[G,dif_pos hi]
 exact Classical.choose_spec (existsA i hi)
lemma no_collision(hc:Sound L c) (ht:Target L w h) (hg:GoodFill c L w h G):
  (units c:Set Cell).PairwiseDisjoint G:=by
 have big:16*K*K<=w.toNat:=by
  have:=ht.width
  unfold wide K at this
  unfold K
  omega
 have ww:0<=w:=by have:=ht.width;unfold wide K at this;omega
 intro i hi j hj ne
 apply dsL.mpr
 intro k ki kj
 obtain⟨_,e,he,ce⟩:=(hg i hi).2.2 k ki
 obtain⟨_,f,hf,cf⟩:=(hg j hj).2.2 k kj
 have li:Live c ⟨edge c i,pal i,e⟩:=⟨listed hi,pal_ok i,he⟩
 have lj:Live c ⟨edge c j,pal j,f⟩:=⟨listed hj,pal_ok j,hf⟩
 have eq:=separate hc li lj (near_eq hc hc li lj big (ce.toNear ww) (cf.toNear ww))
 exact ne (cell_unique hc hi hj (cgA Tag.a eq) (cgA Tag.p eq))
lemma assembled(hc:Sound L c) (ht:Target L w h) (hg:GoodFill c L w h G):
  Complete c L w h ((units c).biUnion G):=by
 have sep:=no_collision hc ht hg
 refine⟨?_,glue (partition hc ht) (fun i hi=>(hg i hi).2.1) sep,?_⟩
 ·rw[card_biUnion sep,←tile_count hc]
  exact sCg rfl fun i hi=>(hg i hi).1
 ·intro k hk
  obtain⟨i,hi,hk⟩:=mBU.mp hk
  obtain⟨pos,e,he,close⟩:=(hg i hi).2.2 k hk
  exact⟨pos,⟨edge c i,pal i,e⟩,⟨listed hi,pal_ok i,he⟩,close⟩
lemma realise(hc:Sound L c) (ht:Target L w h):
  ∃A,Complete c L w h A:=by
 obtain⟨G,hg⟩:=available hc ht
 exact⟨_,assembled hc ht hg⟩
end Ch
namespace St
structure Rate where
 p:ℤ
 q:ℤ
 deriving DecidableEq
abbrev Rates:=Fs Rate
def Rate.OK(K:ℤ) (c:Rate):Prop:=1<=c.p∧c.p< c.q∧c.q<=K
structure Tpl(K L:ℤ) (C:ℕ->St.Rates):Prop where
 valid:∀i<112,∀c∈C i,c.OK K
 apart:∀i<112,∀j<112,i≠j->
  ∀c∈C i,∀d∈C j,c.p*d.q≠d.p*c.q
 fill:∀i<112,∀w h t D:ℤ,
  L< w->L< h->|w-h|<=2->(w%2=0∨h%2=0)->
  0< t->0< D->|D*w-t|<4*D->|D*h-t|<4*D->
  ∃A:Ns,Mo.Pck A ⟨0,w,0,h⟩∧
   ∀k∈A,0< k∧∃c∈C i,|(c.q*D)*(k:ℤ)-c.p*t|<8*(c.q*D)
end St
namespace Ch
open Mo Finset
def Tag.rate(u:Tag) (L:ℕ):St.Rate:=⟨u.num,u.den L⟩
def tags(c:Chart):Fs Tag:=
 (sides c).toFinset.biUnion fun a=>
  ({48,62}:Ns).biUnion fun p=>
   ((range 33).filter fun e=>Rate p e).image (fun e=>⟨a,p,e⟩)
def slopes(L:ℕ) (c:Chart):Fs St.Rate:=
 (tags c).image (fun u=>u.rate L)
variable{c d:Chart} {L M:ℕ} {w h t D:ℤ} {r s:St.Rate}
lemma tag_mem(u:Tag):u∈tags c↔Live c u:=by
 constructor
 ·intro hu
  obtain⟨a,ha,hu⟩:=mBU.mp hu
  obtain⟨p,hp,hu⟩:=mBU.mp hu
  obtain⟨e,he,rfl⟩:=mIm.mp hu
  exact⟨mFs.mp ha,by simpa[Palette] using hp,(mFi.mp he).2⟩
 ·rintro⟨ha,hp,he⟩
  exact mBU.mpr ⟨u.a,mFs.mpr ha,mBU.mpr
   ⟨u.p,by simpa[Palette] using hp,mIm.mpr
    ⟨u.e,mFi.mpr ⟨mRg.mpr (by omega),he⟩,rfl⟩⟩⟩
lemma rate_ok(hc:Sound L c) (hr:r∈slopes L c):r.OK K:=by
 obtain⟨u,hu,rfl⟩:=mIm.mp hr
 have⟨a,b,f⟩:=tagBounds hc ((tag_mem _).mp hu)
 unfold St.Rate.OK
 dsimp only[Tag.rate]
 omega
lemma apart_rate(hc:Sound L c) (cop:Nat.gcd L M=1)
  (hr:r∈slopes L c) (hs:s∈slopes M d):r.p*s.q≠s.p*r.q:=by
 obtain⟨u,hu,rfl⟩:=mIm.mp hr
 obtain⟨v,hv,rfl⟩:=mIm.mp hs
 dsimp only[Tag.rate]
 exact_mod_cast between hc ((tag_mem _).mp hu) ((tag_mem _).mp hv) cop
def Approx(L:ℕ) (c:Chart) (t D:ℤ) (A:Ns):Prop:=
 ∀k∈A,0< k∧∃r∈slopes L c,|(r.q*D)*(k:ℤ)-r.p*t|<8*(r.q*D)
lemma scaled(hc:Sound L c) (ht:Target L w h)
  (hd:0< D) (hw:|D*w-t|<4*D):
  ∃A:Ns,A.card=1220∧Pck A ⟨0,w,0,h⟩∧Approx L c t D A:=by
 obtain⟨A,num,cov,bound⟩:=realise hc ht
 refine⟨A,num,cov,?_⟩
 intro k hk
 obtain⟨pos,u,hu,h⟩:=bound k hk
 obtain⟨p,q,_⟩:=tagBounds hc hu
 exact⟨pos,u.rate L,mIm.mpr ⟨u,(tag_mem _).mpr hu,rfl⟩,h.ideal p q hd hw⟩
lemma tile(hc:Sound L c) (hw:wide K< w) (hh:wide K< h)
  (gap:|w-h|<=2) (ev:w%2=0∨h%2=0) (hd:0< D)
  (x:|D*w-t|<4*D) (y:|D*h-t|<4*D):
  ∃A:Ns,A.card=1220∧Pck A ⟨0,w,0,h⟩∧Approx L c t D A:=by
 have a:(2048:ℤ)< L:=by exact_mod_cast hc.1
 have b:(L:ℤ)<33554432:=by exact_mod_cast hc.2.1
 rcases ev with e|e
 ·have g:|h-w|<=2:=by rw[abs_sub_comm];exact gap
  obtain⟨A,size,fill,bound⟩:=scaled hc (show Target (L:ℤ) h w from
   ⟨a,b,hh,hw,g,e⟩) hd y
  exact⟨A,size,fill.transpose,bound⟩
 ·exact scaled hc ⟨a,b,hw,hh,gap,e⟩ hd x
lemma compact:∃C,St.Tpl (2^31) (16*(2^31)*(2^31)+1) C:=by
 obtain⟨L,c,hc,cop⟩:=inventory
 let ix:ℕ->Fin 112:=fun i=>⟨i%112,Nat.mod_lt _ (by decide)⟩
 let C:=fun i=>slopes (L (ix i)) (c (ix i))
 change ∃C,St.Tpl K (wide K) C
 refine⟨C,⟨?_,?_,?_⟩⟩
 ·intro i _ r hr
  exact rate_ok (hc (ix i)) hr
 ·intro i hi j hj ne r hr s hs
  have h:ix i≠ix j:=by
   intro eq
   have f:=cgA Fin.val eq
   dsimp only[ix] at f
   rw[Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at f
   exact ne f
  exact apart_rate (hc (ix i)) (cop _ _ h) hr hs
 ·intro i _ w h t D hw hh g ev _ hd x y
  obtain⟨A,_,fill,bound⟩:=tile (hc (ix i)) hw hh g ev hd x y
  exact⟨A,fill,bound⟩
end Ch
namespace Ch
open Mo Finset
structure AT where
 k:ℕ
 jump:ℕ
 rate:St.Rate
 deriving DecidableEq
def AT.roll(z:AT) (n:ℕ):=z.k+z.jump*n
def Vpth(P:ℕ) (C:Fs St.Rate) (t D:ℤ) (z:AT):Prop:=
 0< z.k∧0< z.jump∧z.rate∈C∧
 (z.jump:ℤ)*z.rate.q=P*z.rate.p∧
 |(z.rate.q*D)*(z.k:ℤ)-z.rate.p*t|<8*(z.rate.q*D)
structure Paths(P:ℕ) (C:ℕ->Fs St.Rate):Prop where
 positive:0< P
 even:P%2=0
 templates:St.Tpl (2^31) (16*(2^31)*(2^31)+1) C
 series:∀i<112,∀w h t D:ℤ,
  16*(2^31)*(2^31)+1< w->16*(2^31)*(2^31)+1< h->
  |w-h|<=2->h%2=0->0< D->|D*w-t|<4*D->
  ∃A:Fs AT,A.card<=1220∧
   (∀z∈A,Vpth P (C i) t D z)∧
   ∀n:ℕ,Pck (A.image fun z=>z.roll n) ⟨0,w+P*n,0,h+P*n⟩
end Ch
namespace Gd
open Pt Finset Mo
open Ch (AT Vpth Paths)
open St (Rate)
def period(S:ℤ) (P:ℕ):=2*S.toNat*P
def ratio(S a:ℤ) (u:Rate):Rate:=⟨a*u.p,S*u.q⟩
def stretch(S a:ℤ) (z:AT):AT:=
 ⟨z.k,z.jump*(2*a.toNat),ratio S a z.rate⟩
def future(P:ℕ) (h:ℤ) (m:ℕ):=h+(P:ℤ)*m
def rolls(A:Fs AT) (m:ℕ):Ns:=
 A.image fun u=>u.roll m
def Distinct{ι:Type} (s:Fs ι) (rates:ι->St.Rates):Prop:=
 ∀i∈s,∀j∈s,i≠j->∀u∈rates i,∀v∈rates j,u.p*v.q≠v.p*u.q
abbrev wide:=16*(2:ℤ)^31*(2:ℤ)^31+1
variable{P m:ℕ} {S a d h r t:ℤ} {u:AT} {R:St.Rates}
  {x y:Leg} {C:ℕ->St.Rates} {i:ℕ}
lemma period_pos(hs:0< S) (hp:0< P):0< period S P:=by
 have:0< S.toNat:=by omega
 unfold period
 positivity
lemma future_eq(hs:0< S) (P m:ℕ) (h:ℤ):
  future (period S P) h m=h+2*S*((P:ℤ)*m):=by
 unfold future period
 push_cast
 rw[itn hs.le]
 ring
lemma period_shift(g:Setup d S h r wide) (P m:ℕ):
  Setup d S (future (period S P) h m) r wide:=by
 rw[future_eq g.denom]
 exact g.shift _ (by positivity)
lemma stretch_valid(hs:0< S) (ha:0< a)
  (v:Vpth P R (a*t) (S*d) u):
  Vpth (period S P) (R.image (ratio S a)) t d (stretch S a u):=by
 obtain⟨k,j,e,b,c⟩:=v
 have pa:0< a.toNat:=by omega
 refine⟨k,mps j (by positivity),mIm.mpr ⟨_,e,rfl⟩,?_,?_⟩
 ·simp only[stretch,period,ratio,Nat.cast_mul,itn hs.le,
   itn ha.le]
  push_cast
  linear_combination 2*a*S*b
 ·simp only[stretch,ratio,abs_lt]
  have f:=abs_lt.mp c
  constructor<;>linarith only[f.1,f.2]
lemma stretch_rolls(S a:ℤ) (A:Fs AT) (m:ℕ):
  rolls (A.image (stretch S a)) m=rolls A (2*a.toNat*m):=by
 unfold rolls
 rw[image_image]
 apply image_congr
 intro z hz
 simp only[Function.comp_apply,stretch,AT.roll,mul_assoc]
lemma advance_error(z:AT) (m:ℕ)
  (v:Vpth P R (d*h-r) d z):
  |(z.rate.q*d)*(z.roll m:ℤ)-z.rate.p*(d*future P h m-r)|<8*(z.rate.q*d):=by
 obtain⟨_,_,_,e,f⟩:=v
 have eq:(z.rate.q*d)*(z.roll m:ℤ)-z.rate.p*(d*future P h m-r)=
   (z.rate.q*d)*(z.k:ℤ)-z.rate.p*(d*h-r):=by
  unfold AT.roll future
  push_cast
  linear_combination d*(m:ℤ)*e
 rwa [eq]
lemma packed_move{A:Ns} {z:Rect} {u v:ℤ}
  (p:Pck A (pBox u v)) (e:dx z=u) (f:dy z=v):Pck A z:=by
 have g:=p.move z.l z.b
 rw[←e,←f] at g
 have q:shift z.l z.b (pBox (dx z) (dy z))=z:=by
  cases z
  simp[shift,pBox,dx,dy]
 rwa [q] at g
lemma table(g:Setup d S h r wide) (paths:Paths P C) (hi:i<112)
  {z:Rect} (w:Entry d S h r wide a (piece x y d S z h r))
  (p:0< a) (e:dx z=a) (f:dy z=a):
  ∃A:Fs AT,A.card<=1220∧
   (∀u∈A,Vpth (period S P) ((C i).image (ratio S a)) (d*h-r) d u)∧
   ∀m:ℕ,Pck (rolls A m) (piece x y d S z (future (period S P) h m) r):=by
 obtain⟨A,size,ok,cover⟩:=paths.series i hi _ _ _ _ w.x w.y w.gap w.even
  (mps g.denom g.pos) w.near
 refine⟨A.image (stretch S a),cIm.trans size,?_,?_⟩
 ·intro u hu
  obtain⟨v,hv,rfl⟩:=mIm.mp hu
  exact stretch_valid g.denom p (ok v hv)
 ·intro m
  rw[stretch_rolls,future_eq g.denom]
  have q:=cover (2*a.toNat*m)
  apply packed_move q
  all_goals
   have ha:=tlt g.pos (x.scale _).1
   have mv:=periodic x.bias y.bias (y.size d) ha g.denom p e f h r ((P:ℤ)*m)
   push_cast
   rw[itn p.le]
   unfold piece
  ·rw[mv.1]
   ring
  ·rw[mv.2]
   ring
end Gd
namespace Gd
open Pt Finset Mo
open Ch (AT Vpth)
open St (Rate)
def Qlf(P:ℕ) (R:St.Rates) (d h r Q:ℤ) (u:AT):Prop:=
 Vpth P R (d*h-r) d u∧0< u.rate.q∧u.rate.q<=Q
structure Series(P:ℕ) (R:St.Rates) (d h r Q:ℤ)
  (A:Fs AT) (O:ℤ->Rect):Prop where
 valid:∀u∈A,Qlf P R d h r Q u
 packed:∀m:ℕ,Pck (rolls A m) (O (future P h m))
variable{P:ℕ} {d h r Q S T:ℤ} {R R':St.Rates}
 {u v:AT} {ι:Type} {s:Fs ι} {rates:ι->St.Rates}
 {A:ι->Fs AT} {z:ι->ℤ->Rect} {O:ℤ->Rect}
lemma Qlf.mono(a:Qlf P R d h r Q u) (sub:R⊆R'):
  Qlf P R' d h r Q u:=
 ⟨⟨a.1.1,a.1.2.1,sub a.1.2.2.1,a.1.2.2.2⟩,a.2⟩
lemma Qlf.rate(a:Qlf P R d h r Q u):u.rate∈R:=a.1.2.2.1
lemma Qlf.separate(g:Setup d S h r T) (large:16*Q*Q<=h-1)
  (a:Qlf P R d h r Q u) (b:Qlf P R' d h r Q v)
  (ne:u.rate.p*v.rate.q≠v.rate.p*u.rate.q) (m:ℕ):u.roll m≠v.roll m:=by
 have p:=g.pos
 have ux:=a.2.1
 have vy:=b.2.1
 have qa:=a.2.2
 have qb:=b.2.2
 have upper:16*d*u.rate.q*v.rate.q<=d*future P h m-r:=by
  have w:0<=Q:=by omega
  have e:=mll qa qb vy.le w
  have f:=g.upper
  have l:=g.lower
  have t:=mlL e (show 0<=16*d by omega)
  have k:=mlL large p.le
  have inc:0<=d*P*m:=by positivity
  unfold future
  linarith only[l,f,t,k,inc]
 have pos:0<=d*future P h m-r:=ltr (by positivity) upper
 intro eq
 have s₁:=abs_lt.mp (advance_error u m a.1)
 have s₂:=abs_lt.mp (advance_error v m b.1)
 rw[eq] at s₁
 have a₁:=mtR s₁.1 vy
 have a₂:=mtR s₁.2 vy
 have b₁:=mtR s₂.1 ux
 have b₂:=mtR s₂.2 ux
 rcases lt_or_gt_of_ne ne with lo|hi
 ·have e:=mlR (show u.rate.p*v.rate.q+1<=v.rate.p*u.rate.q by omega) pos
  linarith only[upper,e,a₂,b₁]
 ·have e:=mlR (show v.rate.p*u.rate.q+1<=u.rate.p*v.rate.q by omega) pos
  linarith only[upper,e,a₁,b₂]
lemma avoid(g:Setup d S h r T) (large:16*Q*Q<=h-1) (apart:Distinct s rates)
  (parts:∀i∈s,Series P (rates i) d h r Q (A i) (z i)) (m:ℕ):
  (s:Set ι).PairwiseDisjoint (fun i=>rolls (A i) m):=by
 intro i hi j hj ne
 apply dsL.mpr
 intro k ki kj
 obtain⟨u,hu,rfl⟩:=mIm.mp ki
 obtain⟨v,hv,eq⟩:=mIm.mp kj
 have a:=(parts i hi).valid u hu
 have b:=(parts j hj).valid v hv
 exact a.separate g large b (apart i hi j hj ne u.rate a.rate v.rate b.rate) m eq.symm
lemma rolls_union(s:Fs ι) (A:ι->Fs AT) (m:ℕ):
  rolls (s.biUnion A) m=s.biUnion (fun i=>rolls (A i) m):=by
 ext k
 constructor
 ·intro hk
  obtain⟨t,ht,rfl⟩:=mIm.mp hk
  obtain⟨i,hi,hu⟩:=mBU.mp ht
  exact mBU.mpr ⟨i,hi,mIm.mpr ⟨t,hu,rfl⟩⟩
 ·intro hk
  obtain⟨i,hi,hk⟩:=mBU.mp hk
  obtain⟨t,ht,rfl⟩:=mIm.mp hk
  exact mIm.mpr ⟨t,mBU.mpr ⟨i,hi,ht⟩,rfl⟩
lemma combine(g:Setup d S h r T) (large:16*Q*Q<=h-1) (apart:Distinct s rates)
  (parts:∀i∈s,Series P (rates i) d h r Q (A i) (z i))
  (tiles:∀m:ℕ,Tiling s (fun i=>z i (future P h m)) (O (future P h m))):
  Series P (s.biUnion rates) d h r Q (s.biUnion A) O:=by
 constructor
 ·intro u hu
  obtain⟨i,hi,hu⟩:=mBU.mp hu
  exact((parts i hi).valid u hu).mono (fun _ e=>mBU.mpr ⟨i,hi,e⟩)
 ·intro m
  rw[rolls_union]
  exact glue (tiles m) (fun i hi=>(parts i hi).packed m) (avoid g large apart parts m)
lemma union_bound{N:ℕ} (b:∀i∈s,(A i).card<=N):
  (s.biUnion A).card<=s.card*N:=by
 calc
  _<=∑i∈s,(A i).card:=cBu
  _<=∑_i∈s,N:=sLe b
  _=_:=by simp
end Gd
namespace Pe
open Finset
open St (Rate)
open Ch (AT)
def integerRate(P:ℕ) (a:Rate):ℤ:=(P:ℤ)*a.p/a.q
def jumps(P:ℕ) (R:St.Rates):Zs:=
 (R.filter (fun a=>0< a.q∧integerRate P a*a.q=(P:ℤ)*a.p)).image (integerRate P)
variable{P:ℕ} {R:St.Rates} {a b:Rate} {x y d h r Q M:ℤ}
lemma jumps_size(P:ℕ) (R:St.Rates):(jumps P R).card<=R.card:=
 cIm.trans (card_filter_le _ _)
lemma jump_of_member{z:AT} (q:Gd.Qlf P R d h r Q z):
  (z.jump:ℤ)∈jumps P R:=by
 have e:=q.1.2.2.2.1
 have value:integerRate P z.rate=(z.jump:ℤ):=
  Int.ediv_eq_of_eq_mul_left q.2.1.ne' e.symm
 exact mIm.mpr ⟨z.rate,mFi.mpr ⟨q.rate,q.2.1,by rw[value,e]⟩,value⟩
lemma jump_witness(hx:x∈jumps P R):
  ∃a∈R,0< a.q∧x*a.q=(P:ℤ)*a.p:=by
 obtain⟨a,ha,rfl⟩:=mIm.mp hx
 exact⟨a,mFi.mp ha⟩
lemma jump_bounds{n:ℕ}
  (bounds:∀a∈R,0< a.q∧(2:ℤ)^n*a.q<=(P:ℤ)*a.p∧a.p<=2*d*a.q)
  (hx:x∈jumps P R):(2:ℤ)^n<=x∧x<=(P:ℤ)*(2*d):=by
 obtain⟨a,ha,qa,eq⟩:=jump_witness hx
 obtain⟨_,lo,hi⟩:=bounds a ha
 constructor
 ·exact leR (lo.trans_eq eq.symm) qa
 ·apply leR _ qa
  rw[eq,mul_assoc]
  exact mlL hi (inn _)
lemma jump_gap(pos:0< P)
  (sep:∀a∈R,∀b∈R,a.p*b.q< b.p*a.q->
   a.p*b.q< M*(b.p*a.q-a.p*b.q))
  (hx:x∈jumps P R) (hy:y∈jumps P R) (lt:y< x):
  (4*M+4)*y<=(4*M)*x:=by
 obtain⟨a,ha,qa,ea⟩:=jump_witness hx
 obtain⟨b,hb,qb,eb⟩:=jump_witness hy
 have pp:0<(P:ℤ):=by exact_mod_cast pos
 have qq:=mps qa qb
 have ox:x*(a.q*b.q)=(P:ℤ)*(a.p*b.q):=by linear_combination b.q*ea
 have oy:y*(a.q*b.q)=(P:ℤ)*(b.p*a.q):=by linear_combination a.q*eb
 have old:=mtR lt qq
 rw[ox,oy] at old
 have g:=mtL (sep b hb a ha (ltL old pp.le)) pp
 have f:y*(a.q*b.q)< M*(x*(a.q*b.q)-y*(a.q*b.q)):=by
  rw[ox,oy]
  linarith only[g]
 apply leR _ qq
 linarith only[f]
lemma jump_accurate{t j:ℤ} {z:AT} (pos:0< P)
  (q:Gd.Qlf P R d (2*t) r Q z) (k:ℕ)
  (move:2*j=Gd.future P (2*t) k):
  Accurate (2*d) P 8 z.jump j r (z.roll k):=by
 have h:=Gd.advance_error z k q.1
 rw[←move,abs_lt] at h
 have pp:0<(P:ℤ):=by exact_mod_cast pos
 have lo:=mtL h.1 pp
 have hi:=mtL h.2 pp
 have shift:=cgA (fun e:ℤ=>e*(d*(2*j)-r)) q.1.2.2.2.1
 unfold Accurate mark
 constructor<;>apply leR _ q.2.1<;>linarith only[lo,hi,shift]
end Pe
namespace Pe
open Finset
open Ch (AT)
open Gd (future rolls)
variable{P:ℕ} {T c t:ℤ} {A:Fs AT} {B X:Zs}
def countSteps(T c t b:ℤ):ℕ:=(c*((b-t)/T)).toNat
lemma enumerate(hp:0< T) (hc:0< c) (rel:2*T=(P:ℤ)*c)
  (ap:AP T B) (ht:t∈B) (first:∀b∈B,t<=b) (b:ℤ) (hb:b∈B):
  2*b=future P (2*t) (countSteps T c t b)∧
   (countSteps T c t b:ℤ)*T=c*(b-t):=by
 obtain⟨j,hj⟩:=ap.residue t ht b hb
 have nn:0<=j:=by
  by_contra! neg
  linarith only[first b hb,hj,mul_neg_of_pos_of_neg hp neg]
 have k:(countSteps T c t b:ℤ)=c*j:=by
  have e:(b-t)/T=j:=
   Int.ediv_eq_of_eq_mul_left hp.ne' (by rw[hj,mul_comm])
  rw[countSteps,e,itn (mnn hc.le nn)]
 unfold future
 rw[k]
 constructor
 ·linear_combination 2*hj+j*rel
 ·linear_combination -c*hj
lemma roll_progress{k:ℤ->ℕ} (hp:0< T)
  (shift:∀b∈B,(k b:ℤ)*T=c*(b-t)) (u:AT):
  Advances T (c*(u.jump:ℤ)) B (fun b=>(u.roll (k b):ℤ)):=by
 intro a ha b hb j move
 have e:(k b:ℤ)-k a=c*j:=by
  apply mul_right_cancel₀ hp.ne'
  linear_combination shift b hb-shift a ha+c*move
 simp only[AT.roll,Nat.cast_add,Nat.cast_mul]
 linear_combination (u.jump:ℤ)*e
lemma blockCover{k:ℤ->ℕ} (hp:0< T) (hc:0< c) (ap:AP T B)
  (shift:∀b∈B,(k b:ℤ)*T=c*(b-t))
  (slopes:∀u∈A,0< u.jump∧(u.jump:ℤ)∈X):
  Covers (c*(∏x∈X,x)) A.card (labels B (fun b=>rolls A (k b))):=by
 let F:=fun u:AT=>B.image fun b=>(u.roll (k b):ℤ)
 refine⟨A.image F,?_,cIm,?_⟩
 ·ext z
  constructor
  ·intro hz
   obtain⟨V,hv,zv⟩:=mBU.mp hz
   obtain⟨u,hu,rfl⟩:=mIm.mp hv
   obtain⟨b,hb,rfl⟩:=mIm.mp zv
   exact mBU.mpr ⟨b,hb,mIm.mpr
    ⟨_,mIm.mpr ⟨u,hu,rfl⟩,rfl⟩⟩
  ·intro hz
   obtain⟨b,hb,zb⟩:=mBU.mp hz
   obtain⟨i,hi,rfl⟩:=mIm.mp zb
   obtain⟨u,hu,rfl⟩:=mIm.mp hi
   exact mBU.mpr ⟨_,mIm.mpr ⟨u,hu,rfl⟩,mIm.mpr ⟨b,hb,rfl⟩⟩
 ·intro V hv
  obtain⟨u,hu,rfl⟩:=mIm.mp hv
  obtain⟨pos,mem⟩:=slopes u hu
  have dv:(u.jump:ℤ)∣∏x∈X,x:=dvd_prod_of_mem (fun x:ℤ=>x) mem
  exact⟨c*(u.jump:ℤ),mul_dvd_mul_left _ dv,
   imageAP hp (mps hc (by omega)) ap (roll_progress hp shift u)⟩
end Pe
namespace Pe
open Finset
open St (Rate)
open Ch (AT)
open Gd (future rolls Qlf)
abbrev Realization:=ℤ->ℤ->Ns->Prop
def Plan(P M:ℕ) (d Q:ℤ) (R:St.Rates) (G:Realization)
  (w:Win) (bank:Zs):Prop:=
 ∀t∈sites w,∀r∈bank,∃A:Fs AT,A.card<=M∧
  (∀u∈A,Qlf P R d (2*t) r Q u)∧
  ∀k:ℕ,G (future P (2*t) k) r (rolls A k)
def Works(P:ℕ) (d:ℤ) (R:St.Rates) (G:Realization) (t r:ℤ)
  (A:Ns):Prop:=
 G (2*t) r A∧∀z∈A,∃x∈jumps P R,Accurate (2*d) P 8 x t r z
variable{P M:ℕ} {d Q c T:ℤ} {X bank B:Zs} {w:Win}
 {R:St.Rates} {G:Realization} {r:ℤ->ℤ}
lemma onSegment(pos:0< P) (hp:0< T) (hc:0< c) (rel:2*T=(P:ℤ)*c)
  (plan:Plan P M d Q R G w bank) (sub:jumps P R⊆X)
  (ap:AP T B) (sitesB:B⊆sites w) (inside:∀i∈B,r i∈bank)
  (fixed:∀i∈B,∀j∈B,r i=r j):
  ∃f:ℤ->Ns,(∀i∈B,Works P d R G i (r i) (f i))∧
   Covers (c*(∏x∈X,x)) M (labels B f):=by
 by_cases e:B.Nonempty
 ·let t:=B.min' e
  have ht:t∈B:=B.min'_mem e
  obtain⟨A,size,valid,make⟩:=plan t (sitesB ht) _ (inside _ ht)
  let k:=countSteps T c t
  have step(i:ℤ) (hi:i∈B):=enumerate hp hc rel ap ht (fun j hj=>B.min'_le j hj) i hi
  refine⟨fun i=>rolls A (k i),?_,?_⟩
  ·intro i hi
   rw[←fixed t ht i hi]
   have mv:2*i=future P (2*t) (k i):=(step i hi).1
   refine⟨by rw[mv];exact make _,?_⟩
   intro z hz
   obtain⟨u,hu,rfl⟩:=mIm.mp hz
   exact⟨_,jump_of_member (valid u hu),jump_accurate pos (valid u hu) (k i) mv⟩
  ·have move:∀i∈B,(k i:ℤ)*T=c*(i-t):=fun i hi=>(step i hi).2
   exact(blockCover hp hc ap move (fun u hu=>
    ⟨(valid u hu).1.2.1,sub (jump_of_member (valid u hu))⟩)).mono size
 ·rw[nEm.mp e]
  exact⟨fun _=>∅,by simp,by simpa[labels] using
   (Covers.empty (Q:=c*(∏x∈X,x)) (M:=M))⟩
lemma segmentShift{E:Zs} (s:Stable T E (sites w) r)
  (mem:B∈segments (sites w) E T):
  B⊆sites w∧∀i∈B,∀j∈B,r i=r j:=by
 obtain⟨k,_,rfl⟩:=mIm.mp mem
 refine⟨filter_subset _ _,?_⟩
 intro i hi j hj
 obtain⟨ai,ei⟩:=mFi.mp hi
 obtain⟨_,ej⟩:=mFi.mp hj
 obtain⟨dv,h⟩:=sameTag (ei.trans ej.symm)
 rcases h with rfl | clear
 ·rfl
 ·exact(s i ai j dv clear).2
def layerCost(J K:ℤ) (P M:ℕ):=((2*K.toNat+1)*(J*(P:ℤ)).toNat)*M
lemma realizeLayer{J K:ℤ} {a:Layer} {p:Par}
  (good:p.Good J K a) (jp:0< J) (pos:0< P)
  (plan:Plan P M d Q R G a.win p.R) (sub:jumps P R⊆p.X):
  ∃f:ℤ->Ns,(∀i∈sites a.win,Works P d R G i (a.shift i) (f i))∧
   Covers (2*J*p.modulus) (layerCost J K P M) (labels (sites a.win) f):=by
 let S:=segments (sites a.win) a.events (J*(P:ℤ))
 have hT:0< J*(P:ℤ):=mps jp (by omega)
 have hC:0<2*J:=by omega
 have on:Restricted a.win a.events (sites a.win) (J*(P:ℤ)):=
  ⟨Subset.rfl,fun _ _ _ h _ _=>h⟩
 have each(B) (hb:B∈S):∃f:ℤ->Ns,
   (∀i∈B,Works P d R G i (a.shift i) (f i))∧
   Covers (2*J*p.modulus) M (labels B f):=by
  obtain⟨b,v⟩:=segmentShift (good.periodic.multiply (P:ℤ)) hb
  exact onSegment pos hT hC (by ring) plan sub (segmentsAP on _ hb) b
   (fun i hi=>good.inR i (b hi)) v
 obtain⟨f,full,parts⟩:=joinBlocks S (segmentsDisjoint _ _ _) _ each
 have union:S.biUnion id=sites a.win:=segmentsCover _ _ _
 rw[union] at full parts
 have count:S.card<=(2*K.toNat+1)*(J*(P:ℤ)).toNat:=
  (segmentCount _ _ hT).trans (nmR _ (by have:=good.count;omega))
 exact⟨f,full,parts.mono (nmR M count)⟩
end Pe
namespace Pe
open Finset
open St (Rate)
variable{ι:Type}
def pooled(I:Fs ι) (w:ι->Win) (g:ι->ℤ->Ns):=
 I.biUnion fun i=>labels (sites (w i)) (g i)
def Unique(I:Fs ι) (w:ι->Win) (g:ι->ℤ->Ns):Prop:=
 ∀i∈I,∀t∈sites (w i),∀j∈I,∀u∈sites (w j),
  (i≠j∨t≠u)->Disjoint (g i t) (g j u)
def Narrow(n:ℤ) (w:Win):=2*n<=w.1∧n*w.2<=(n+1)*w.1
namespace Par
variable(p:Par) {I:Fs ι} {w:ι->Win} {P M:ℕ}
 {d Q:ℤ} {R:ι->St.Rates} {G:ι->Realization}
def step(k:ℕ):=2*(p.modulus^k)*p.modulus
def total(k P M:ℕ):=k*layerCost (p.modulus^k) (p.growth^k) P M
lemma step_pos(hp:p.Valid) (k:ℕ):0< p.step k:=
 mps (mps (by decide) (pow_pos (p.modulus_pos hp) _)) (p.modulus_pos hp)
lemma process(hp:p.Valid) (pos:0< P) (size:I.card<=p.K)
  (sub:∀i∈I,jumps P (R i)⊆p.X)
  (offers:∀i∈I,Plan P M d Q (R i) (G i) (w i) p.R):
  ∃(a:ι->Layer) (g:ι->ℤ->Ns),
   (∀i∈I,(a i).win=w i∧∀t∈sites (w i),
    (a i).shift t∈p.R∧Works P d (R i) (G i) t ((a i).shift t) (g i t))∧
   (∀i∈I,∀j∈I,i≠j->p.Separate (a i) (a j))∧
   Covers (p.step I.card) (p.total I.card P M) (pooled I w g):=by
 classical
 obtain⟨a,ha,sep⟩:=p.indexed hp I w size
 have single(i) (hi:i∈I):
   ∃f:ℤ->Ns,(∀t∈sites (w i),Works P d (R i) (G i) t ((a i).shift t) (f t))∧
    Covers (p.step I.card) (layerCost (p.modulus^I.card) (p.growth^I.card) P M)
     (labels (sites (w i)) f):=by
  obtain⟨e,h⟩:=ha i hi
  rw[←e]
  exact realizeLayer h (pow_pos (p.modulus_pos hp) _) pos (by rw[e];exact offers i hi)
   (sub i hi)
 let g:=fun i=>if hi:i∈I then(single i hi).choose else fun _=>∅
 have spec(i) (hi:i∈I):
   (∀t∈sites (w i),Works P d (R i) (G i) t ((a i).shift t) (g i t))∧
   Covers (p.step I.card) (layerCost (p.modulus^I.card) (p.growth^I.card) P M)
    (labels (sites (w i)) (g i)):=by
  simp only[g,dif_pos hi]
  exact(single i hi).choose_spec
 refine⟨a,g,?_,sep,Covers.sum I _ (fun i hi=>(spec i hi).2)⟩
 intro i hi
 obtain⟨e,h⟩:=ha i hi
 exact⟨e,fun t ht=>⟨h.inR t (by rwa [e]),(spec i hi).1 t ht⟩⟩
lemma unique(hp:p.Valid) (width:p.D=2*d) (scale:(P:ℤ)*8<=p.F)
  (large:2*p.F< p.L) (range:∀r∈p.R,2*r<=p.D)
  (n:ℤ) (positive:0< n) (narrow:∀i∈I,Narrow n (w i))
  (sub:∀i∈I,jumps P (R i)⊆p.X)
  (spacing:∀i∈I,∀x∈jumps P (R i),∀y∈jumps P (R i),y< x->(n+4)*y<=n*x)
  {a:ι->Layer} {g:ι->ℤ->Ns}
  (actual:∀i∈I,(a i).win=w i∧∀t∈sites (w i),
   (a i).shift t∈p.R∧Works P d (R i) (G i) t ((a i).shift t) (g i t))
  (sep:∀i∈I,∀j∈I,i≠j->p.Separate (a i) (a j)):
  Unique I w g:=by
 intro i hi t ht j hj u hu diff
 apply dsL.mpr
 intro z zt zu
 obtain⟨rt,_,good⟩:=(actual _ hi).2 t ht
 obtain⟨ru,_,more⟩:=(actual _ hj).2 u hu
 obtain⟨x,hx,xt⟩:=good z zt
 obtain⟨y,hy,yu⟩:=more z zu
 have free:¬ Hit p.D p.F x y t u ((a i).shift t) ((a j).shift u):=by
  by_cases same:i=j
  ·subst j
   obtain⟨lo,short⟩:=narrow i hi
   exact withinLayer hp.d hp.f positive lo short
    (fun z hz=>large.trans_le (hp.slope _ (sub _ hi hz)).1) (spacing i hi)
    ht hu hx hy ⟨(hp.range _ rt).1,range _ rt⟩ ⟨(hp.range _ ru).1,range _ ru⟩
    (Or.inr (diff.resolve_left (by simp)))
  ·exact sep i hi j hj same t (by rwa [(actual _ hi).1]) u (by rwa [(actual _ hj).1])
    x (sub i hi hx) y (sub j hj hy)
 rw[←width] at xt yu
 exact namesDistinct hp.d scale xt yu free rfl
end Par
end Pe
namespace Sy.Band
open Finset Pe
def start(A n j:ℕ):=A+j*(A/n)
def window(A B n j:ℕ):Win:=
 ⟨(min B (start A n j):ℕ),(min B (start A n (j+1)):ℕ)⟩
variable{A B n j t L:ℕ}
lemma low(A n j:ℕ):A<=start A n j:=Nat.le_add_right _ _
lemma tight(hn:2*n<=A) (hb:2*n<=B) (j:ℕ):
  Narrow n (window A B n j):=by
 have base:=low A n j
 have h1:2*n<=min B (start A n j):=by omega
 have h2:n*min B (start A n (j+1))<=(n+1)*min B (start A n j):=by
  by_cases le:B<=start A n j
  ·rw[min_eq_left le]
   exact nml (by omega) (min_le_left _ _)
  rw[min_eq_right (by omega:start A n j<=B)]
  have step:start A n (j+1)=start A n j+A/n:=by unfold start;ring
  calc
   _<=n*start A n (j+1):=nmL _ (min_le_right _ _)
   _=n*start A n j+n*(A/n):=by rw[step,Nat.mul_add]
   _<=n*start A n j+start A n j:=Nat.add_le_add_left (by
    rw[mul_comm]
    exact(Nat.div_mul_le_self A n).trans base) _
   _=_:=by ring
 unfold window Narrow
 constructor
 ·dsimp only;exact_mod_cast h1
 ·dsimp only;exact_mod_cast h2
lemma cover_one(pn:0< n) (na:n<=A) (ta:A<=t) (tb:t<=B) (hi:t<2*A):
  ∃j∈range (2*n),(t:ℤ)∈sites (window A B n j):=by
 let q:=A/n
 have pq:0< q:=Nat.div_pos na pn
 have bound:A<2*n*q:=by
  have h:A<(q+1)*n:=(Nat.div_lt_iff_lt_mul pn).mp (Nat.lt_succ_self q)
  have h':=nmR n (show q+1<=2*q by omega)
  rw[show 2*n*q=2*q*n by ring]
  omega
 let i:=(t-A)/q
 have ip:i<2*n:=(Nat.div_lt_iff_lt_mul pq).mpr (by omega)
 have ist:start A n i<=t:=by
  have hh:i*q<=t-A:=Nat.div_mul_le_self _ _
  change A+i*q<=t
  omega
 have iet:t<=start A n (i+1):=by
  have hh:t-A<(i+1)*q:=(Nat.div_lt_iff_lt_mul pq).mp (Nat.lt_succ_self i)
  change t<=A+(i+1)*q
  omega
 refine⟨i,mRg.mpr ip,mIc.mpr ?_⟩
 simp only[window]
 omega
lemma dyadic(lo:A<=t) (hi:t< A*2^L):
  ∃d∈range L,A*2^d<=t∧t<2*(A*2^d):=by
 induction L with
 | zero=>simp at hi;omega
 | succ L ih=>
  rcases lt_or_ge t (A*2^L) with low|high
  ·obtain⟨d,hd,a,b⟩:=ih low
   exact⟨d,mRg.mpr (Nat.lt_succ_of_lt (mRg.mp hd)),a,b⟩
  ·refine⟨L,mRg.mpr (Nat.lt_succ_self _),high,?_⟩
   rw[pow_succ,←mul_assoc] at hi
   omega
lemma cover(pn:0< n) (na:n<=A) (ta:A<=t) (tb:t<=B)
  (hi:B< A*2^L):
  ∃d∈range L,∃j∈range (2*n),(t:ℤ)∈sites (window (A*2^d) B n j):=by
 obtain⟨d,hd,lo,h⟩:=dyadic ta (ltt tb hi)
 exact⟨d,hd,cover_one pn (na.trans (Nat.le_mul_of_pos_right _ (by positivity))) lo tb h⟩
end Sy.Band
namespace Sy
open Finset Asm Pe
abbrev LId:=Kind×ℕ×ℕ
def level(J:ℕ):=Nat.log 2 J+1
def layers(J n:ℕ):Fs LId:=
 kinds×ˢ(range (6*level J)×ˢrange (2*n))
def band(a b n:ℕ) (i:LId):Win:=
 Band.window (a/8*2^i.2.1) (b/8) n i.2.2
lemma layer_size(J n:ℕ):
  (layers J n).card=(kinds.card*12*n)*level J:=by
 simp only[layers,cPr,cRg]
 ring
lemma scale{a J:ℕ} (da:8∣a) (ha:8<=a):
  (a*J^6)/8< a/8*2^(6*level J):=by
 have pos:0< a/8:=by omega
 have p:J<2^level J:=Nat.lt_pow_succ_log_self (b:=2) (by decide) J
 have q:J^6<(2^level J)^6:=Nat.pow_lt_pow_left p (by decide)
 have e:(a*J^6)/8=a/8*J^6:=by
  have eq:a*J^6=8*(a/8*J^6):=by
   rw[←mul_assoc,Nat.mul_div_cancel' da]
  rw[eq,Nat.mul_div_cancel_left _ (by decide)]
 rw[e,mul_comm 6 (level J),pow_mul]
 exact ntL q pos
structure Bands(a b:ℕ) (η:ℤ) (I:Fs LId) (w:LId->Win):Prop where
 valid:∀i∈I,i.1∈kinds
 slim:∀i∈I,Narrow η (w i)
 range:∀i∈I,∀t∈sites (w i),(a:ℤ)<=8*t∧8*t<=b
 hit:∀A⊆Ioc a b,Alw A->
  ∃i∈I,∃t∈sites (w i),target i.1 (2*t.toNat)=A
lemma bands{a J n:ℕ} (da:8∣a) (hn:0< n) (ha:16*n<=a)
  (hj:1<=J):
  Bands a (a*J^6) n (layers J n) (band a (a*J^6) n):=by
 let b:=a*J^6
 have ab:a<=b:=Nat.le_mul_of_pos_right _ (by positivity)
 have bA:a/8<=b/8:=by omega
 have na:2*n<=a/8:=by omega
 have lo(i:LId):a/8<=a/8*2^i.2.1:=
  Nat.le_mul_of_pos_right _ (by positivity)
 refine⟨fun i hi=>(mPr.mp hi).1,?_,?_,?_⟩
 ·intro i _
  exact Band.tight (na.trans (lo i)) (na.trans bA) _
 ·intro i _ t ht
  have e:=Nat.mul_div_cancel' da
  have u:=(lo i).trans (Band.low _ n i.2.2)
  have r:=mIc.mp ht
  change ((min (b/8) (Band.start _ n i.2.2):ℕ):ℤ)<=t∧
   t<=((min (b/8) (Band.start _ n (i.2.2+1)):ℕ):ℤ) at r
  change (a:ℤ)<=8*t∧8*t<=b
  omega
 ·intro A sub ok
  obtain⟨p,hp,t,ht,rfl⟩:=owner sub ok
  obtain⟨lt,ut⟩:=mIc.mp ht
  obtain⟨d,hd,j,hj,h⟩:=Band.cover hn (by omega) lt ut
   (scale da (J:=J) (by omega))
  exact⟨(p,d,j),mPr.mpr ⟨hp,mPr.mpr ⟨hd,hj⟩⟩,t,h,by simp⟩
end Sy
namespace Pe
open Finset
open St (Rate)
variable{κ ι:Type}
def allJumps(P:ℕ) (T:Fs κ) (R:κ->St.Rates):Zs:=
 T.biUnion fun j=>jumps P (R j)
def config(P n k:ℕ) (d:ℤ) (T:Fs κ) (R:κ->St.Rates):Par:=
 ⟨2*d,(P:ℤ)*8,2^n,P,allJumps P T R,options (2*d),k⟩
structure Geometry(P n:ℕ) (d H:ℤ) (T:Fs κ) (R:κ->St.Rates):Prop where
 period:0< P
 gap:0< H
 extent:∀j∈T,∀a∈R j,0< a.q∧(2:ℤ)^n*a.q<=(P:ℤ)*a.p∧a.p<=2*d*a.q
 separate:∀j∈T,∀a∈R j,∀b∈R j,a.p*b.q< b.p*a.q->
  a.p*b.q< H*(b.p*a.q-a.p*b.q)
structure Room(p:Par):Prop where
 bank:32<=p.D
 large:2*p.F< p.L
 enough:32*p.pairs*(3+2*p.F)*(p.C+2*p.F)< p.L
def Arrangement(I:Fs ι) (w:ι->Win) (P:ℕ) (d:ℤ)
  (R:ι->St.Rates) (G:ι->Realization)
  (r:ι->ℤ->ℤ) (g:ι->ℤ->Ns):Prop:=
 (∀i∈I,∀t∈sites (w i),r i t∈options (2*d)∧
  Works P d (R i) (G i) t (r i t) (g i t))∧Unique I w g
variable{P n k M:ℕ} {d H Q:ℤ} {T:Fs κ} {R:κ->St.Rates}
 {I:Fs ι} {w:ι->Win} {G:κ->Realization}
lemma allJumps_size(P:ℕ) (b:∀j∈T,(R j).card<=M):
  (allJumps P T R).card<=T.card*M:=by
 unfold allJumps
 calc
  _<=∑j∈T,(jumps P (R j)).card:=cBu
  _<=∑_j∈T,M:=sLe fun j hj=>(jumps_size _ _).trans (b j hj)
  _=_:=by simp
lemma Geometry.bounds(h:Geometry P n d H T R):
  ∀x∈allJumps P T R,(2:ℤ)^n<=x∧x<=(P:ℤ)*(2*d):=by
 intro x hx
 obtain⟨j,hj,hx⟩:=mBU.mp hx
 exact jump_bounds (h.extent _ hj) hx
lemma Geometry.valid(h:Geometry P n d H T R) (fit:Room (config P n k d T R)):
  (config P n k d T R).Valid:=by
 let p:=config P n k d T R
 have size:32<=p.D:=fit.bank
 have l:0< p.L:=pow_pos (by decide:(0:ℤ)<2) _
 have pp:=h.period
 refine⟨by change 0< p.D;omega,by change 0<=(P:ℤ)*8;omega,l,
  by change 0<(P:ℤ);omega,h.bounds,?_,roomForOptions p size l rfl fit.enough⟩
 intro r hr
 have z:=options_spec hr
 change 32<=2*d at size
 change 0<=r∧r<=2*d
 omega
lemma Geometry.assemble(h:Geometry P n d H T R) (fit:Room (config P n k d T R))
  (kind:ι->κ) (mem:∀i∈I,kind i∈T) (size:I.card<=k)
  (narrow:∀i∈I,Narrow (4*H) (w i))
  (plans:∀i∈I,Plan P M d Q (R (kind i)) (G (kind i)) (w i) (options (2*d))):
  let p:=config P n k d T R
  ∃r g,Arrangement I w P d (fun i=>R (kind i)) (fun i=>G (kind i)) r g∧
   Covers (p.step I.card) (p.total I.card P M) (pooled I w g):=by
 let p:=config P n k d T R
 have hp:=h.valid fit
 have sub(i) (hi:i∈I):jumps P (R (kind i))⊆p.X:=
  fun x hx=>mBU.mpr ⟨kind i,mem i hi,hx⟩
 obtain⟨a,g,actual,sep,cover⟩:=p.process hp h.period size sub plans
 have bank:∀r∈p.R,2*r<=p.D:=by
  intro r hr
  have e:=options_spec hr
  have b:32<=2*d:=fit.bank
  change 2*r<=2*d
  omega
 have apart:Unique I w g:=p.unique hp rfl le_rfl fit.large bank (4*H)
  (by have:=h.gap;omega) narrow sub
  (fun i hi _ hx _ hy lt=>jump_gap h.period (h.separate _ (mem i hi)) hx hy lt)
  actual sep
 exact⟨fun i=>(a i).shift,g,⟨fun i hi=>(actual i hi).2,apart⟩,cover⟩
end Pe

-- A finite count modulo N supplies shifts that avoid label collisions.
namespace Chs
open Finset
abbrev Tuple(N t:ℕ):=Fin t->ZMod N
abbrev Tri(N:ℕ):=Tuple N 3
variable{N:ℕ}
lemma tupleCard(N t:ℕ) [NeZero N]:
  Fintype.card (Tuple N t)=N^t:=by
 rw[Fintype.card_fun,Fintype.card_fin,ZMod.card]
def dot(u v:Tri N):ZMod N:=∑i,u i*v i
def scale(r:ZMod N) (u:Tri N):Tri N:=fun i=>r*u i
def content(u:Tri N):ℕ:=
 ((N.gcd (u 0).val).gcd (u 1).val).gcd (u 2).val
def kernel[NeZero N] (u:Tri N):Fs (Tri N):=univ.filter fun v=>dot u v=0
def group(N d:ℕ) [NeZero N]:Fs (Tri N):=
 univ.filter fun u=>content u=d
lemma content_dvd(u:Tri N):content u∣N:=by
 unfold content
 exact dvd_trans (ngL _ _)
  (dvd_trans (ngL _ _) (ngL _ _))
lemma content_pos[NeZero N] (u:Tri N):0< content u:=
 Nat.pos_of_dvd_of_pos (content_dvd u) (NeZero.pos N)
lemma content_each(u:Tri N) (i:Fin 3):content u∣(u i).val:=by
 unfold content
 fin_cases i
 ·exact dvd_trans (ngL _ _)
   (dvd_trans (ngL _ _) (ngR _ _))
 ·exact dvd_trans (ngL _ _) (ngR _ _)
 ·exact ngR _ _
lemma bezout(N a b:ℕ):
  ∃r s:ZMod N,((a.gcd b:ℕ):ZMod N)=a*r+b*s:=by
 refine⟨↑(a.gcdA b),↑(a.gcdB b),?_⟩
 have h:=cgA (fun z:ℤ=>(z:ZMod N)) (Nat.gcd_eq_gcd_ab a b)
 simpa only[Int.cast_add,Int.cast_mul,Int.cast_natCast] using h
lemma content_in_image[NeZero N] (u:Tri N):∃v:Tri N,dot u v=(content u:ZMod N):=by
 obtain⟨a,b,h1⟩:=bezout N N (u 0).val
 obtain⟨c,d,h2⟩:=bezout N (N.gcd (u 0).val) (u 1).val
 obtain⟨e,f,h3⟩:=bezout N ((N.gcd (u 0).val).gcd (u 1).val) (u 2).val
 refine⟨(fun i=>if i=0 then b*c*e else if i=1 then d*e else f),?_⟩
 unfold content
 rw[h3,h2,h1]
 simp[dot,Fin.sum_univ_succ]
 ring
lemma dot_add_scale(u v w:Tri N) (r:ZMod N):
  dot u (v+scale r w)=dot u v+r*dot u w:=by
 unfold dot
 rw[mul_sum,←sAdd]
 apply sCg rfl
 intro i _
 simp only[Pi.add_apply,scale]
 ring
lemma kernel_count[NeZero N] (u:Tri N):
  (kernel u).card<=N^2*content u:=by
 let g:=content u
 let m:=N/g
 have gp:0< g:=content_pos u
 have mg:m*g=N:=ndc (content_dvd u)
 have mp:0< m:=Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (content_dvd u)) gp
 obtain⟨w,hw⟩:=content_in_image u
 let f:Fin m×↥(kernel u)->Tri N:=
  fun z=>z.2.val+scale (z.1.val:ZMod N) w
 have readout:∀z:Fin m×↥(kernel u),(dot u (f z)).val=z.1.val*g:=by
  intro z
  have lt:z.1.val*g< N:=(ntR z.1.isLt gp).trans_eq mg
  have h0:dot u z.2.val=0:=(mFi.mp z.2.property).2
  have h:dot u (f z)=((z.1.val*g:ℕ):ZMod N):=by
   dsimp only[f]
   rw[dot_add_scale,h0,hw,zero_add,Nat.cast_mul]
  rw[h,ZMod.val_natCast_of_lt lt]
 have inj:Function.Injective f:=by
  rintro⟨i,v⟩ ⟨j,z⟩ eq
  have e:i.val*g=j.val*g:=by
   calc
    i.val*g=(dot u (f (i,v))).val:=(readout (i,v)).symm
    _=(dot u (f (j,z))).val:=by rw[eq]
    _=j.val*g:=readout (j,z)
  have ij:i=j:=Fin.ext (mul_right_cancel₀ gp.ne' e)
  subst j
  have vz:v=z:=Subtype.ext (add_right_cancel
   (show v.val+scale (i.val:ZMod N) w=z.val+scale (i.val:ZMod N) w from eq))
  rw[vz]
 have c:=Fintype.card_le_of_injective f inj
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,tupleCard] at c
 apply Nat.le_of_mul_le_mul_left _ mp
 calc
  m*(kernel u).card<=N^3:=c
  _=N^2*(m*g):=by rw[mg];ring
  _=m*(N^2*content u):=by change N^2*(m*g)=m*(N^2*g);ring
lemma group_count(N d:ℕ) [NeZero N]:
  d^3*(group N d).card<=N^3:=by
 by_cases h:(group N d).Nonempty
 ·obtain⟨u,hu⟩:=h
  have dd:d∣N:=by rw[←(mFi.mp hu).2];exact content_dvd u
  have divs(x:↥(group N d)) (i:Fin 3):d∣(x.val i).val:=by
   have e:content x.val=d:=(mFi.mp x.property).2
   have c:=content_each x.val i
   rwa [e] at c
  have lt(x:↥(group N d)) (i:Fin 3):(x.val i).val/d< N/d:=by
   by_contra! no
   have c:=nmR d no
   rw[ndc dd,ndc (divs x i)] at c
   exact(ZMod.val_lt (x.val i)).not_ge c
  let f:↥(group N d)->Fin 3->Fin (N/d):=
   fun x i=>⟨(x.val i).val/d,lt x i⟩
  have inj:Function.Injective f:=by
   intro x y h
   apply Subtype.ext
   funext i
   have a:(x.val i).val/d=(y.val i).val/d:=cgA Fin.val (congrFun h i)
   have e:(x.val i).val=(y.val i).val:=by
    simpa only[ndc (divs x i),ndc (divs y i)] using
     cgA (fun j=>j*d) a
   exact(ZMod.natCast_zmod_val (x.val i)).symm.trans
    ((cgA (fun j:ℕ=>(j:ZMod N)) e).trans (ZMod.natCast_zmod_val _))
  have c:=Fintype.card_le_of_injective f inj
  rw[Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at c
  calc
   d^3*(group N d).card<=d^3*(N/d)^3:=nmL _ c
   _=N^3:=by rw[←mul_pow,Nat.mul_div_cancel' dd]
 ·rw[nEm.mp h]
  simp
end Chs
namespace Chs
open Finset
def share(i:ℕ):ℚ:=1/((i:ℚ)+2)-1/((i:ℚ)+3)
lemma shareSum(n:ℕ):
  ∑i∈range n,share i=1/2-1/((n:ℚ)+2):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sRg,ih]
  unfold share
  push_cast
  ring
lemma shareBound(n:ℕ):∑i∈range n,share i<=1/2:=by
 rw[shareSum]
 have a:0<=(n:ℚ):=Nat.cast_nonneg _
 exact sub_le_self _ (div_nonneg (by norm_num) (by linarith))
lemma shareMajor(i:ℕ):1/((i:ℚ)+3)^2<=share i:=by
 have a:0<=(i:ℚ):=Nat.cast_nonneg _
 have b:0<(i:ℚ)+2:=by linarith
 have c:0<(i:ℚ)+3:=by linarith
 unfold share
 field_simp
 linarith
lemma weightBound(N i:ℕ) [NeZero N]:
  ((group N (i+3)).card:ℚ)*((i:ℚ)+3)<=(N:ℚ)^3*share i:=by
 have raw:((i:ℚ)+3)^3*((group N (i+3)).card:ℚ)<=(N:ℚ)^3:=by
  exact_mod_cast group_count N (i+3)
 have hp:0<(i:ℚ)+3:=by linarith[Nat.cast_nonneg (α:=ℚ) i]
 calc
  _<=(N:ℚ)^3*(1/((i:ℚ)+3)^2):=by
   rw[←mul_div_assoc,mul_one,le_div_iff₀ (pow_pos hp 2)]
   linarith
  _<=_:=mlL (shareMajor i) (pnn (Nat.cast_nonneg N) 3)
variable{N:ℕ} [NeZero N]
def weight(u:Tri N) (i:ℕ):ℚ:=
 if content u=i+3 then(i:ℚ)+3 else 0
lemma pointwiseContent(odd:Odd N) (u:Tri N):
  (content u:ℚ)<=1+∑i∈range N,weight u i:=by
 have nn(i:ℕ) (_:i∈range N):0<=weight u i:=by
  unfold weight
  split
  ·linarith[Nat.cast_nonneg (α:=ℚ) i]
  ·exact le_rfl
 by_cases one:content u=1
 ·rw[one,Nat.cast_one]
  exact le_add_of_nonneg_right (sum_nonneg nn)
 have dv:=content_dvd u
 have pos:=content_pos u
 have le:=Nat.le_of_dvd (NeZero.pos N) dv
 have two:content u≠2:=by
  intro h
  rw[h] at dv
  have h2:=Nat.dvd_iff_mod_eq_zero.mp dv
  have h1:=Nat.odd_iff.mp odd
  omega
 let j:=content u-3
 have eq:content u=j+3:=by unfold j;omega
 have mem:j∈range N:=mRg.mpr (by omega)
 have x:=single_le_sum nn mem
 have y:weight u j=(content u:ℚ):=by
  unfold weight
  rw[if_pos eq]
  exact_mod_cast eq.symm
 rw[y] at x
 linarith
lemma weightSum(N i:ℕ) [NeZero N]:
  ∑u:Tri N,weight u i=((group N (i+3)).card:ℚ)*((i:ℚ)+3):=by
 unfold weight group
 rw[←sum_filter,sCt,nsmul_eq_mul]
lemma sumContent(odd:Odd N):
  ∑u:Tri N,(content u:ℚ)<=3/2*(N:ℚ)^3:=by
 have np:=pnn (Nat.cast_nonneg (α:=ℚ) N) 3
 calc
  _<=∑u:Tri N,(1+∑i∈range N,weight u i):=
   sLe fun u _=>pointwiseContent odd u
  _=(N:ℚ)^3+∑i∈range N,∑u:Tri N,weight u i:=by
   rw[sAdd,sCt,nsmul_eq_mul,mul_one,card_univ,tupleCard,Nat.cast_pow,sum_comm]
  _<=(N:ℚ)^3+∑i∈range N,(N:ℚ)^3*share i:=by
   apply add_le_add_right
   apply sLe
   intro i _
   rw[weightSum]
   exact weightBound N i
  _<=3/2*(N:ℚ)^3:=by
   rw[←mul_sum]
   linarith[mlL (shareBound N) np]
lemma dotProductBound(odd:Odd N):
  ∑u:Tri N,∑v:Tri N,(if dot u v=0 then(1:ℚ) else 0)
   <=3/2*(N:ℚ)^5:=by
 calc
  _<=∑u:Tri N,(N:ℚ)^2*(content u:ℚ):=by
   apply sLe
   intro u _
   rw[sum_boole]
   change ((kernel u).card:ℚ)<=_
   exact_mod_cast kernel_count u
  _<=_:=by
   rw[←mul_sum]
   linarith[mlL (sumContent odd) (snn (N:ℚ))]
end Chs
namespace Chs
open Finset
variable{N:ℕ}
def sq{t:ℕ} (x:Tuple N t):ZMod N:=∑i,(x i)^2
def delta(x y:ZMod N):ℚ:=if x=y then 1 else 0
lemma sqAppend{t u:ℕ} (x:Tuple N t) (y:Tuple N u):
  sq (Fin.append x y)=sq x+sq y:=by
 unfold sq
 rw[Fin.sum_univ_add]
 simp only[Fin.append_left,Fin.append_right]
lemma twoUnit(odd:Odd N):∃r:ZMod N,2*r=1:=by
 obtain⟨r,s,e⟩:=bezout N 2 N
 have co:Nat.gcd 2 N=1:=Nat.coprime_two_left.mpr odd
 rw[co] at e
 exact⟨r,by simpa using e.symm⟩
def transform(r:ZMod N) (e:2*r=1):
  (Tri N×Tri N)≃(Tri N×Tri N) where
 toFun z:=(z.1+z.2,z.1-z.2)
 invFun z:=(scale r (z.1+z.2),scale r (z.1-z.2))
 left_inv:=by
  rintro⟨x,y⟩
  apply Prod.ext
  ·funext i
   change r*((x i+y i)+(x i-y i))=x i
   linear_combination (x i)*e
  ·funext i
   change r*((x i+y i)-(x i-y i))=y i
   linear_combination (y i)*e
 right_inv:=by
  rintro⟨x,y⟩
  apply Prod.ext
  ·funext i
   change r*(x i+y i)+r*(x i-y i)=x i
   linear_combination (x i)*e
  ·funext i
   change r*(x i+y i)-r*(x i-y i)=y i
   linear_combination (y i)*e
lemma sqDifference(x y:Tri N):dot (x+y) (x-y)=sq x-sq y:=by
 unfold dot sq
 rw[←sSub]
 apply sCg rfl
 intro i _
 simp only[Pi.add_apply,Pi.sub_apply]
 ring
variable[NeZero N]
def sols(t:ℕ) (z:ZMod N):Fs (Tuple N t):=
 univ.filter fun x=>sq x=z
def ways(t:ℕ) (z:ZMod N):ℚ:=∑x:Tuple N t,delta (sq x) z
lemma ways_card(t:ℕ) (z:ZMod N):ways t z=((sols t z).card:ℚ):=by
 unfold ways delta sols
 rw[sum_boole]
lemma sumDelta(a:ZMod N) (f:ZMod N->ℚ):
  ∑z,delta a z*f z=f a:=by
 simp[delta,ite_mul]
lemma totalWays(N t:ℕ) [NeZero N]:
  ∑z:ZMod N,ways t z=(N:ℚ)^t:=by
 unfold ways
 rw[sum_comm]
 simp[delta]
lemma splitWays(t u:ℕ) (z:ZMod N):
  ways (t+u) z=∑x:Tuple N t,ways u (z-sq x):=by
 unfold ways
 rw[←Equiv.sum_comp (Fin.appendEquiv (α:=ZMod N) t u),Fintype.sum_prod_type]
 apply sCg rfl
 intro x _
 apply sCg rfl
 intro y _
 change delta (sq (Fin.append x y)) z=_
 rw[sqAppend,add_comm]
 unfold delta
 simp only[eq_sub_iff_add_eq]
lemma convolution(t u:ℕ) (z:ZMod N):
  ways (t+u) z=∑a:ZMod N,ways t a*ways u (z-a):=by
 rw[splitWays]
 simp only[show ∀a:ZMod N,ways t a=∑x:Tuple N t,delta (sq x) a from fun _=>rfl,
  sum_mul]
 rw[sum_comm]
 exact sCg rfl fun x _=>(sumDelta (sq x) (fun a=>ways u (z-a))).symm
lemma collisionIdentity(N t:ℕ) [NeZero N]:
  ∑z:ZMod N,(ways t z)^2=
   ∑x:Tuple N t,∑y:Tuple N t,delta (sq x) (sq y):=by
 simp only[ways,pow_two,sum_mul,mul_sum]
 rw[sum_comm]
 apply sCg rfl
 intro x _
 rw[sum_comm]
 apply sCg rfl
 intro y _
 exact sumDelta (sq y) (fun z=>delta (sq x) z)
lemma energy(odd:Odd N):∑z:ZMod N,(ways 3 z)^2<=3/2*(N:ℚ)^5:=by
 obtain⟨r,e⟩:=twoUnit odd
 let f:=fun z:Tri N×Tri N=>delta (sq z.1) (sq z.2)
 let g:=fun z:Tri N×Tri N=>delta (dot z.1 z.2) 0
 have eq:∑z,f z=∑z,g z:=by
  apply Fintype.sum_equiv (transform r e)
  rintro⟨x,y⟩
  change delta (sq x) (sq y)=delta (dot (x+y) (x-y)) 0
  simp[sqDifference,delta,sub_eq_zero]
 rw[Fintype.sum_prod_type,Fintype.sum_prod_type g] at eq
 rw[collisionIdentity]
 exact eq.le.trans (dotProductBound odd)
end Chs
namespace Chs
open Finset
variable{N:ℕ} [NeZero N]
lemma reflect(z:ZMod N) (f:ZMod N->ℚ):
  ∑a:ZMod N,f (z-a)=∑a:ZMod N,f a:=
 Equiv.sum_comp (Equiv.subLeft z) f
lemma six(odd:Odd N) (z:ZMod N):
  (N:ℚ)^5/2<=ways 6 z∧ways 6 z<=3*(N:ℚ)^5/2:=by
 have q:=energy odd
 have eq:ways 6 z=∑a:ZMod N,ways 3 a*ways 3 (z-a):=convolution 3 3 z
 have rn:∑a:ZMod N,ways 3 (z-a)=(N:ℚ)^3:=
  (reflect z (ways 3)).trans (totalWays N 3)
 have rq:∑a:ZMod N,(ways 3 (z-a))^2=∑a:ZMod N,(ways 3 a)^2:=
  reflect z (fun a=>(ways 3 a)^2)
 have lower:0<=∑a:ZMod N,((ways 3 a)^2+(ways 3 (z-a))^2+
   2*(ways 3 a*ways 3 (z-a))-4*(N:ℚ)^2*(ways 3 a+ways 3 (z-a))+4*(N:ℚ)^4):=by
  apply sum_nonneg
  intro a _
  linarith[snn (ways 3 a+ways 3 (z-a)-2*(N:ℚ)^2)]
 have upper:0<=∑a:ZMod N,((ways 3 a)^2+(ways 3 (z-a))^2 -
   2*(ways 3 a*ways 3 (z-a))):=by
  apply sum_nonneg
  intro a _
  linarith[snn (ways 3 a-ways 3 (z-a))]
 rw[sAdd,sSub,sAdd,sAdd,←mul_sum,←mul_sum,
   sAdd,sCt,nsmul_eq_mul,card_univ,ZMod.card,rq,totalWays,rn,←eq] at lower
 rw[sSub,sAdd,←mul_sum,rq,←eq] at upper
 constructor<;>linarith
lemma many(odd:Odd N) (t:ℕ) (ht:6<=t) (z:ZMod N):
  (N:ℚ)^(t-1)/2<=ways t z∧ways t z<=3*(N:ℚ)^(t-1)/2:=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le ht
 rw[Nat.add_comm 6,splitWays,show k+6-1=k+5 by omega,pow_add]
 have lo:=sLe (s:=(univ:Fs (Tuple N k)))
  (fun x _=>(six odd (z-sq x)).1)
 have hi:=sLe (s:=(univ:Fs (Tuple N k)))
  (fun x _=>(six odd (z-sq x)).2)
 rw[sCt,nsmul_eq_mul,card_univ,tupleCard,Nat.cast_pow] at lo hi
 constructor<;>linarith
lemma orderedCount(odd:Odd N) (t:ℕ) (ht:6<=t) (z:ZMod N):
  N^(t-1)<=2*(sols t z).card∧2*(sols t z).card<=3*N^(t-1):=by
 obtain⟨a,b⟩:=many odd t ht z
 rw[ways_card] at a b
 constructor
 ·exact_mod_cast (show(N:ℚ)^(t-1)<=2*((sols t z).card:ℚ) by linarith)
 ·exact_mod_cast (show 2*((sols t z).card:ℚ)<=3*(N:ℚ)^(t-1) by linarith)
lemma solvable(odd:Odd N) (t:ℕ) (ht:6<=t) (z:ZMod N):
  (sols t z).Nonempty:=by
 have h:=(orderedCount odd t ht z).1
 have p:=pow_pos (NeZero.pos N) (t-1)
 exact card_pos.mp (by omega)
end Chs
namespace Chs
open Finset
variable{N r t:ℕ}
def reindex(N:ℕ) {n:ℕ} (σ:Equiv.Perm (Fin n)):Tuple N n≃Tuple N n where
 toFun x:=fun i=>x (σ i)
 invFun y:=fun i=>y (σ.symm i)
 left_inv x:=by funext i;simp
 right_inv y:=by funext i;simp
lemma sqReindex{n:ℕ} (σ:Equiv.Perm (Fin n)) (x:Tuple N n):
  sq (reindex N σ x)=sq x:=
 Equiv.sum_comp σ (fun i=>(x i)^2)
def view(r t:ℕ) (σ:Equiv.Perm (Fin (r+t))) (x:Tuple N (r+t)):Tuple N r:=
 fun i=>x (σ (Fin.castAdd t i))
lemma viewRestore(σ:Equiv.Perm (Fin (r+t))) (x:Tuple N r) (y:Tuple N t):
  view r t σ (reindex N σ.symm (Fin.append x y))=x:=by
 funext i
 simp[view,reindex,Fin.append_left]
variable[NeZero N]
def event(r t:ℕ) (z:ZMod N) (σ:Equiv.Perm (Fin (r+t))) (B:Fs (Tuple N r)):
  Fs (Tuple N (r+t)):=(sols (r+t) z).filter fun v=>view r t σ v∈B
lemma eventMass(z:ZMod N) (σ:Equiv.Perm (Fin (r+t))) (B:Fs (Tuple N r)):
  ((event r t z σ B).card:ℚ)=∑x∈B,ways t (z-sq x):=by
 unfold event sols
 rw[filter_filter,←sum_boole]
 let e:=(Fin.appendEquiv (α:=ZMod N) r t).trans (reindex N σ.symm)
 rw[←Equiv.sum_comp e,Fintype.sum_prod_type]
 conv_rhs=>
  rw[show B=univ.filter (fun x=>x∈B) by ext;simp,sum_filter]
 apply sCg rfl
 intro x _
 change (∑y:Tuple N t,
  if sq (reindex N σ.symm (Fin.append x y))=z∧
   view r t σ (reindex N σ.symm (Fin.append x y))∈B then(1:ℚ) else 0)=
    if x∈B then ways t (z-sq x) else 0
 simp only[sqReindex,sqAppend,viewRestore]
 by_cases h:x∈B
 ·simp only[h,and_true,if_true,ways,delta,eq_sub_iff_add_eq,add_comm (sq x)]
 ·simp[h]
lemma eventUpper(odd:Odd N) (ht:6<=t) (z:ZMod N)
  (σ:Equiv.Perm (Fin (r+t))) (B:Fs (Tuple N r)):
  2*(event r t z σ B).card<=B.card*(3*N^(t-1)):=by
 have h:=sLe (s:=B) (fun x _=>(many odd t ht (z-sq x)).2)
 rw[←eventMass z σ B,sCt,nsmul_eq_mul] at h
 exact_mod_cast (show 2*((event r t z σ B).card:ℚ)<=
  (B.card:ℚ)*(3*(N:ℚ)^(t-1)) by linarith)
lemma comparison(odd:Odd N) (ht:6<=t) (z:ZMod N)
  (σ:Equiv.Perm (Fin (r+t))) (B:Fs (Tuple N r)):
  N^r*(event r t z σ B).card<=3*B.card*(sols (r+t) z).card:=by
 have lo:=(orderedCount odd (r+t) (by omega) z).1
 rw[show r+t-1=r+(t-1) by omega,pow_add] at lo
 have hi:=eventUpper odd ht z σ B
 apply Nat.le_of_mul_le_mul_left _ (by decide:0<2)
 calc
  _=N^r*(2*(event r t z σ B).card):=by ring
  _<=N^r*(B.card*(3*N^(t-1))):=nmL _ hi
  _=3*B.card*(N^r*N^(t-1)):=by ring
  _<=3*B.card*(2*(sols (r+t) z).card):=nmL _ lo
  _=_:=by ring
lemma twoCoordinates(t:ℕ) (i j:Fin (2+t)) (ne:i≠j):
  ∃σ:Equiv.Perm (Fin (2+t)),
   σ (Fin.castAdd t (0:Fin 2))=i∧σ (Fin.castAdd t (1:Fin 2))=j:=by
 let a:=Fin.castAdd t (0:Fin 2)
 let b:=Fin.castAdd t (1:Fin 2)
 have ab:a≠b:=by
  intro h
  have eq:(0:ℕ)=1:=cgA Fin.val h
  omega
 let s:=Equiv.swap a i
 have si:s a=i:=Equiv.swap_apply_left _ _
 have neq:a≠s.symm j:=by
  intro h
  exact ne (si.symm.trans ((cgA s h).trans (s.apply_symm_apply _)))
 let τ:=Equiv.swap b (s.symm j)
 have ia:τ a=a:=Equiv.swap_apply_of_ne_of_ne ab neq
 have ib:τ b=s.symm j:=Equiv.swap_apply_left _ _
 exact⟨τ.trans s,(cgA s ia).trans si,(cgA s ib).trans (s.apply_symm_apply _)⟩
lemma oneCoordinate(t:ℕ) (i:Fin (1+t)):
  ∃σ:Equiv.Perm (Fin (1+t)),σ (Fin.castAdd t (0:Fin 1))=i:=
 ⟨Equiv.swap _ i,Equiv.swap_apply_left _ _⟩
end Chs
namespace Chs
open Finset
variable{N s:ℕ}
def singleTuples(B:Fs (ZMod N)):Fs (Tuple N 1):=
 B.image (fun a=>fun _=>a)
def pairTuples(B:Fs (ZMod N×ZMod N)):Fs (Tuple N 2):=
 B.image (fun p=>fun i=>if i=0 then p.1 else p.2)
lemma single_ok(B:Fs (ZMod N)) (x:Tuple N 1):
  x∈singleTuples B↔x 0∈B:=by
 constructor
 ·intro h
  obtain⟨a,ha,rfl⟩:=mIm.mp h
  exact ha
 ·intro h
  exact mIm.mpr ⟨x 0,h,by funext i;fin_cases i;rfl⟩
lemma pair_ok(B:Fs (ZMod N×ZMod N)) (x:Tuple N 2):
  x∈pairTuples B↔(x 0,x 1)∈B:=by
 constructor
 ·intro h
  obtain⟨⟨a,b⟩,ha,rfl⟩:=mIm.mp h
  exact ha
 ·intro h
  exact mIm.mpr ⟨(x 0,x 1),h,by funext i;fin_cases i<;>rfl⟩
variable[NeZero N]
def bad1(z:ZMod N) (i:Fin s) (B:Fs (ZMod N)):Fs (Tuple N s):=
 (sols s z).filter fun x=>x i∈B
def twoBad(z:ZMod N) (i j:Fin s) (B:Fs (ZMod N×ZMod N)):Fs (Tuple N s):=
 (sols s z).filter fun x=>(x i,x j)∈B
lemma oneBound(odd:Odd N) (size:7<=s) (z:ZMod N) (i:Fin s)
  (B:Fs (ZMod N)):
  N*(bad1 z i B).card<=3*B.card*(sols s z).card:=by
 obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 1<=s by omega)
 obtain⟨σ,p⟩:=oneCoordinate t i
 have e:bad1 z i B=event 1 t z σ (singleTuples B):=by
  ext x
  simp only[bad1,event,mFi,single_ok,view,p]
 have c:=comparison odd (show 6<=t by omega) z σ (singleTuples B)
 rw[←e,pow_one] at c
 exact c.trans (nmR _ (nmL _ cIm))
lemma twoBound(odd:Odd N) (size:8<=s) (z:ZMod N) (i j:Fin s) (ne:i≠j)
  (B:Fs (ZMod N×ZMod N)):
  N^2*(twoBad z i j B).card<=3*B.card*(sols s z).card:=by
 obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 2<=s by omega)
 obtain⟨σ,p,q⟩:=twoCoordinates t i j ne
 have e:twoBad z i j B=event 2 t z σ (pairTuples B):=by
  ext x
  simp only[twoBad,event,mFi,pair_ok,view,p,q]
 have c:=comparison odd (show 6<=t by omega) z σ (pairTuples B)
 rw[←e] at c
 exact c.trans (nmR _ (nmL _ cIm))
def row(B:Fs (ZMod N×ZMod N)) (y:ZMod N):Fs (ZMod N):=
 univ.filter fun x=>(x,y)∈B
lemma rowCount(B:Fs (ZMod N×ZMod N)) (w:ℕ)
  (small:∀y,(row B y).card<=w):B.card<=N*w:=by
 calc
  B.card=(univ.filter fun p=>p∈B).card:=by simp
  _=∑y,(row B y).card:=by
   rw[card_filter,Fintype.sum_prod_type_right]
   simp only[row,card_filter]
  _<=∑_y:ZMod N,w:=sLe fun y _=>small y
  _=N*w:=by rw[sCt,card_univ,ZMod.card,smul_eq_mul]
lemma twoByRows(odd:Odd N) (size:8<=s) (z:ZMod N) (i j:Fin s) (ne:i≠j)
  (B:Fs (ZMod N×ZMod N)) (w:ℕ) (small:∀y,(row B y).card<=w):
  N*(twoBad z i j B).card<=3*w*(sols s z).card:=by
 have c:=twoBound odd size z i j ne B
 apply Nat.le_of_mul_le_mul_left _ (NeZero.pos N)
 calc
  _=N^2*(twoBad z i j B).card:=by ring
  _<=_:=c
  _<=3*(N*w)*(sols s z).card:=
   nmR _ (nmL _ (rowCount B w small))
  _=_:=by ring
lemma avoidBatch{ι:Type} (odd:Odd N) (size:6<=s) (z:ZMod N)
  (I:Fs ι) (bad:ι->Fs (Tuple N s)) (w:ι->ℕ)
  (bound:∀i∈I,N*(bad i).card<=3*w i*(sols s z).card)
  (small:3*∑i∈I,w i< N):
  ∃x∈sols s z,∀i∈I,x∉bad i:=by
 have pos:=card_pos.mpr (solvable odd s size z)
 have c:N*(I.biUnion bad).card< N*(sols s z).card:=by
  calc
   _<=N*∑i∈I,(bad i).card:=nmL _ cBu
   _=∑i∈I,N*(bad i).card:=mul_sum _ _ _
   _<=∑i∈I,3*w i*(sols s z).card:=sLe bound
   _=(3*∑i∈I,w i)*(sols s z).card:=by rw[←sum_mul,←mul_sum]
   _<_:=ntR small pos
 have k:(I.biUnion bad).card<(sols s z).card:=by
  by_contra! no
  exact c.not_ge (nmL _ no)
 obtain⟨x,hx,out⟩:=exists_mem_notMem_of_card_lt_card k
 exact⟨x,hx,fun i hi e=>out (mBU.mpr ⟨i,hi,e⟩)⟩
end Chs
namespace Chs
open Finset
def bucket(n b x:ℤ):ℤ:=(Int.gcd n b:ℤ)*x/n
lemma bucketBounds{n b x:ℤ} (hn:0< n) (hx:0<=x) (lt:x< n):
  0<=bucket n b x∧bucket n b x<(Int.gcd n b:ℤ):=by
 have h:0<(Int.gcd n b:ℤ):=by exact_mod_cast Int.gcd_pos_of_ne_zero_left b hn.ne'
 exact⟨Int.ediv_nonneg (mnn h.le hx) hn.le,
  (Int.ediv_lt_iff_lt_mul hn).mpr (mtL lt h)⟩
lemma bucketRead{n b x u:ℤ} (hn:0< n) (hx:0<=x) (lt:x< n)
  (lin:∃k,u=b*x+n*k):
  (u+bucket n b x)%(Int.gcd n b:ℤ)=bucket n b x:=by
 obtain⟨k,h⟩:=lin
 obtain⟨a,ha⟩:=Int.gcd_dvd_left n b
 obtain⟨c,hc⟩:=Int.gcd_dvd_right n b
 have mul:u=(Int.gcd n b:ℤ)*(c*x+a*k):=by
  linear_combination h+x*hc+k*ha
 obtain⟨a1,a2⟩:=bucketBounds (b:=b) hn hx lt
 rw[mul,add_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt a1 a2]
lemma bucketUnique{n b x y u v:ℤ} (hn:0< n)
  (hx:0<=x) (lx:x< n) (hy:0<=y) (ly:y< n)
  (ax:∃k,u=b*x+n*k) (ay:∃k,v=b*y+n*k)
  (e:u+bucket n b x=v+bucket n b y):x=y:=by
 have buckets:bucket n b x=bucket n b y:=by
  rw[←bucketRead hn hx lx ax,e,bucketRead hn hy ly ay]
 have same:u=v:=by omega
 obtain⟨i,hi⟩:=ax
 obtain⟨j,hj⟩:=ay
 have dv:n∣b*(x-y):=⟨j-i,by linarith⟩
 have red:n∣(Int.gcd n b:ℤ)*(x-y):=Int.dvd_gcd_mul_iff_dvd_mul.mpr dv
 obtain⟨t,ht⟩:=red
 have diff:(Int.gcd n b:ℤ)*x=(Int.gcd n b:ℤ)*y+n*t:=by linarith
 unfold bucket at buckets
 rw[diff,Int.add_mul_ediv_left _ _ hn.ne'] at buckets
 have tz:t=0:=by omega
 have gp:0<(Int.gcd n b:ℤ):=by exact_mod_cast Int.gcd_pos_of_ne_zero_left b hn.ne'
 apply mul_left_cancel₀ gp.ne'
 rw[diff,tz,mul_zero,add_zero]
variable{N:ℕ} [NeZero N]
lemma window(b:ℤ) (D:ℕ) (S:Fs (ZMod N)) (f:ZMod N->ℤ)
  (lin:∀x∈S,∃k:ℤ,f x=b*(x.val:ℤ)+(N:ℤ)*k)
  (range:∀x∈S,∀y∈S,f x-f y<=(D:ℤ)):
  S.card<=D+Int.gcd (N:ℤ) b:=by
 have hn:0<(N:ℤ):=by exact_mod_cast NeZero.pos N
 have lt(x:ZMod N):(x.val:ℤ)< N:=by exact_mod_cast ZMod.val_lt x
 let c:=fun x:ZMod N=>f x+bucket N b x.val
 have inj:Set.InjOn c (↑S:Set (ZMod N)):=by
  intro x hx y hy h
  have k:=bucketUnique hn (inn _) (lt x) (inn _) (lt y)
   (lin x hx) (lin y hy) h
  have v:x.val=y.val:=by omega
  exact(ZMod.natCast_zmod_val x).symm.trans
   ((cgA (fun j:ℕ=>(j:ZMod N)) v).trans (ZMod.natCast_zmod_val _))
 let A:=S.image c
 have count:A.card=S.card:=card_image_of_injOn inj
 rw[←count]
 by_cases ne:A.Nonempty
 ·have bd:A.max' ne-A.min' ne<(D:ℤ)+(Int.gcd (N:ℤ) b:ℤ):=by
   obtain⟨x,hx,a⟩:=mIm.mp (A.max'_mem ne)
   obtain⟨y,hy,d⟩:=mIm.mp (A.min'_mem ne)
   have v:=range x hx y hy
   have q:=(bucketBounds (b:=b) hn (inn _) (lt x)).2
   have r:=(bucketBounds (b:=b) hn (inn _) (lt y)).1
   change c x=A.max' ne at a
   change c y=A.min' ne at d
   dsimp only[c] at a d
   omega
  have sub:A⊆Icc (A.min' ne) (A.max' ne):=
   fun x hx=>mIc.mpr ⟨A.min'_le _ hx,A.le_max' _ hx⟩
  have c0:=cLc sub
  rw[Int.card_Icc] at c0
  omega
 ·rw[nEm.mp ne]
  simp
end Chs

-- A tridiagonal recurrence controls the thickness of a strip.
namespace St
open Finset
abbrev Vec:=ℕ->ℤ
def d:ℕ->ℤ
 | 0=>0
 | 1=>1
 | i+2=>15*d (i+1)-d i
def V(m:ℕ):=d (m+1)
lemma dUp(i:ℕ):0<=d i∧d i< d (i+1)∧14*d i< d (i+1):=by
 induction i with
 | zero=>decide
 | succ i ih=>
   rw[show i.succ+1=i+2 by omega,d]
   omega
lemma V_pos(m:ℕ):0< V m:=by
 have:=dUp m
 unfold V
 omega
lemma d_parity:∀i:ℕ,d i%2=if i%3=0 then 0 else 1
 | 0=>by decide
 | 1=>by decide
 | 2=>by decide
 | i+3=>by
  have h:=d_parity i
  have he:d (i+3)=15*(15*d (i+1)-d i)-d (i+1):=by
   rw[show i+3=i+1+2 by omega,d,d]
  rw[he]
  split_ifs at*<;>omega
lemma V_odd(m:ℕ) (h:(m+1)%3≠0):V m%2=1:=by
 rw[V,d_parity,if_neg h]
lemma determinant(i:ℕ):d (i+1)^2-d i*d (i+2)=1:=by
 induction i with
 | zero=>decide
 | succ i ih=>
  have e:=show d (i+2)=15*d (i+1)-d i by rw[d]
  have e':=show d (i+3)=15*d (i+2)-d (i+1) by
   rw[show i+3=i+1+2 by omega,d]
  change d (i+2)^2-d (i+1)*d (i+3)=1
  rw[e',e]
  rw[e] at ih
  linear_combination ih
def base:Vec:=fun i=>d (i+1)
def f(m i:ℕ):ℤ:=
 13+(if i=0 then 1 else 0)+(if i+1< m then 0 else 1)
def Δ(m:ℕ) (x:Vec):Vec
 | 0=>0
 | i+1=>if i+1< m then x (i+1)-x i else 0
@[simp] lemma first_diff(m:ℕ) (x:Vec):Δ m x 0=0:=by rw[Δ]
@[simp] lemma last_diff(m:ℕ) (x:Vec):Δ m x m=0:=by
 cases m with
 | zero=>rw[Δ]
 | succ m=>simp[Δ]
def L(m:ℕ) (x:Vec) (i:ℕ):ℤ:=f m i*x i+Δ m x i-Δ m x (i+1)
lemma tri(m:ℕ) (x:Vec) (i:ℕ) (hi:i< m):
  L m x i=15*x i-(if i=0 then 0 else x (i-1)) -
   (if i+1< m then x (i+1) else 0):=by
 cases i with
 | zero=>
  by_cases h:1< m<;>simp[L,f,Δ,h]
  ring
 | succ i=>
  by_cases h:i+1+1< m<;>simp[L,f,Δ,hi,h]<;>ring
lemma L_linear(m:ℕ) (x y:Vec) (u v:ℤ) (i:ℕ) (hi:i< m):
  L m (fun j=>u*x j+v*y j) i=u*L m x i+v*L m y i:=by
 rw[tri _ _ _ hi,tri _ _ _ hi,tri _ _ _ hi]
 split_ifs<;>ring
lemma L_base(m i:ℕ) (hi:i< m):
  L m base i=if i+1< m then 0 else V m:=by
 have h0:(if i=0 then 0 else base (i-1))=d i:=by
  cases i<;>simp[base,d]
 rw[tri m _ _ hi,h0]
 have h:=show 15*base i-d i=d (i+2) by rw[d];rfl
 rw[h]
 split
 ·simp[base]
 ·rw[show m=i+1 by omega,V,sub_zero]
def B(m:ℕ) (x:Vec) (i:ℕ):=L m x i/V m
def F(m:ℕ) (x:Vec) (i:ℕ):=8*f m i-B m x i
def Z(m:ℕ) (x:Vec) (i:ℕ):=8*V m-x i
def G(m:ℕ) (x:Vec) (i:ℕ):=|Δ m x (i+1)|
def Integrable(m:ℕ) (x:Vec):=∀i< m,B m x i*V m=L m x i
def Alw(m:ℕ) (v:Vec):Prop:=
 ∀i< m,if i%2=0 then 1<=v i∧v i<=3 else 5<=v i∧v i<=6
def X(m:ℕ) (R:ℤ) (v:Vec):Vec:=
 fun i=>(R*base i)%V m+v i*V m
def lift(m:ℕ) (R:ℤ) (v:Vec):Vec:=
 fun i=>v i-(R*base i)/V m
lemma X_lift(m:ℕ) (R:ℤ) (v:Vec) (i:ℕ):
  X m R v i=R*base i+V m*lift m R v i:=by
 unfold X lift
 linear_combination ied (R*base i) (V m)
lemma intX(m:ℕ) (R:ℤ) (v:Vec):
  Integrable m (X m R v):=by
 intro i hi
 let c:=lift m R v
 have hfun:X m R v=fun j=>R*base j+V m*c j:=funext (X_lift m R v)
 have h:∃b:ℤ,L m (X m R v) i=b*V m:=by
  rw[hfun,L_linear _ _ _ _ _ _ hi,L_base _ _ hi]
  split
  ·exact⟨L m c i,by ring⟩
  ·exact⟨R+L m c i,by ring⟩
 obtain⟨b,hb⟩:=h
 unfold B
 rw[Int.ediv_eq_of_eq_mul_left (V_pos m).ne' hb,hb]
end St
namespace St
def Band(m:ℕ) (x:Vec):Prop:=
 ∀i< m,if i%2=0 then V m<=x i∧x i<4*V m
  else 5*V m<=x i∧x i<7*V m
structure Valid(m:ℕ) (x:Vec):Prop where
 hm:2<=m
 integer:Integrable m x
 band:Band m x
lemma X_band{m:ℕ} {v:Vec} (R:ℤ) (hv:Alw m v):Band m (X m R v):=by
 intro i hi
 have hp:=V_pos m
 have h0:=ien (R*base i) hp.ne'
 have h1:=ielt (R*base i) hp
 have h:=hv i hi
 unfold X
 split_ifs at h ⊢<;>
  have hl:=mlR h.1 hp.le<;>
  have hu:=mlR h.2 hp.le<;>
  omega
lemma X_valid{m:ℕ} {v:Vec} (hm:2<=m) (R:ℤ) (hv:Alw m v):
  Valid m (X m R v):=
 ⟨hm,intX _ _ _,X_band _ hv⟩
namespace Valid
variable{m:ℕ} {x:Vec}
lemma lengths(h:Valid m x) (i:ℕ) (hi:i< m):
  (V m<=x i∧x i<=7*V m)∧(V m<=Z m x i∧Z m x i<=7*V m):=by
 have hp:=V_pos m
 have hx:=h.band i hi
 unfold Z
 split at hx<;>omega
lemma gap(h:Valid m x) (i:ℕ) (hi:i+1< m):
  V m<=G m x i∧G m x i<=6*V m:=by
 have hp:=V_pos m
 have ha:=h.band i (by omega)
 have hb:=h.band (i+1) hi
 rw[G,Δ,if_pos hi]
 by_cases he:i%2=0
 ·rw[if_pos he] at ha
  rw[if_neg (show(i+1)%2≠0 by omega)] at hb
  rw[abs_of_nonneg (by omega)]
  omega
 ·rw[if_neg he] at ha
  rw[if_pos (show(i+1)%2=0 by omega)] at hb
  rw[abs_of_neg (by omega)]
  omega
lemma copies(h:Valid m x) (i:ℕ) (hi:i< m):
  (1<=F m x i∧F m x i<=112)∧(1<=B m x i∧B m x i<=112):=by
 have hm:=h.hm
 have hp:=V_pos m
 have hx:=(h.lengths i hi).1
 have hprev:=(h.lengths (i-1) (by omega)).1
 have hb:=h.integer i hi
 rw[tri _ _ _ hi] at hb
 have hnext:i+1< m->V m<=x (i+1)∧x (i+1)<=7*V m:=
  fun hn=>(h.lengths (i+1) hn).1
 have hbound:V m<=B m x i*V m∧B m x i*V m<=105*V m:=by
  by_cases hn:i+1< m
  ·have:=hnext hn
   split_ifs at hb<;>omega
  ·split_ifs at hb<;>omega
 have blo:1<=B m x i:=
  leR (by rw[one_mul];exact hbound.1) hp
 have bhi:=leR hbound.2 hp
 have interior(h0:i≠0) (hn:i+1< m):B m x i<=103:=by
  rw[if_neg h0,if_pos hn] at hb
  have:=hnext hn
  apply leR _ hp
  omega
 unfold F f
 by_cases h0:i=0
 ·split_ifs<;>omega
 ·by_cases hn:i+1< m
  ·have:=interior h0 hn
   split_ifs;omega
  ·split_ifs;omega
end Valid
end St
namespace St
open Finset
lemma by_parts(m:ℕ) (x y:Vec):
  (∑i∈range m,x i*L m y i)=
  ∑i∈range m,(f m i*x i*y i+Δ m x (i+1)*Δ m y (i+1)):=by
 have eq(i:ℕ):
   x i*L m y i=
   (f m i*x i*y i+Δ m x (i+1)*Δ m y (i+1))+
   (x i*Δ m y i-x (i+1)*Δ m y (i+1)):=by
  unfold L
  rw[show Δ m x (i+1)=(if i+1< m then x (i+1)-x i else 0) by rw[Δ],
    show Δ m y (i+1)=(if i+1< m then y (i+1)-y i else 0) by rw[Δ]]
  split<;>ring
 simp only[eq]
 rw[sAdd,sum_range_sub' (fun i=>x i*Δ m y i)]
 simp
lemma symmetric(m:ℕ) (x y:Vec):
  (∑i∈range m,x i*L m y i)=∑i∈range m,y i*L m x i:=by
 rw[by_parts,by_parts]
 apply sCg rfl
 intro i hi
 ring
def leftH(m:ℕ) (x:Vec) (j:ℕ):=∑i∈range j,F m x i*x i
def rightH(m:ℕ) (x:Vec) (j:ℕ):=∑i∈range j,B m x i*Z m x i
def T (m:ℕ) (x:Vec):=rightH m x m
lemma left_step(m:ℕ) (x:Vec) (i:ℕ):
  leftH m x (i+1)=leftH m x i+F m x i*x i:=by
 rw[leftH,leftH,sRg]
lemma right_step(m:ℕ) (x:Vec) (i:ℕ):
  rightH m x (i+1)=rightH m x i+B m x i*Z m x i:=by
 rw[rightH,rightH,sRg]
namespace Integrable
variable{m:ℕ} {x:Vec}
lemma step_diff(h:Integrable m x) (i:ℕ) (hi:i< m):
  F m x i*x i-B m x i*Z m x i=8*(Δ m x (i+1)-Δ m x i):=by
 have e:=h i hi
 unfold L at e
 unfold F Z
 linear_combination -8*e
lemma level(h:Integrable m x) (j:ℕ) (hj:j<=m):
  leftH m x j-rightH m x j=8*Δ m x j:=by
 induction j with
 | zero=>simp[leftH,rightH]
 | succ j ih=>
  rw[left_step,right_step]
  have h0:=ih (by omega)
  have h1:=h.step_diff j (by omega)
  omega
lemma equal_height(h:Integrable m x):leftH m x m=T m x:=by
 have e:=h.level m (le_refl m)
 rw[last_diff] at e
 unfold T
 omega
lemma base_dot(h:Integrable m x) (hm:0< m):
  (∑i∈range m,B m x i*base i)=x (m-1):=by
 apply mul_right_cancel₀ (V_pos m).ne'
 calc
  _=∑i∈range m,base i*L m x i:=by
   rw[sum_mul]
   apply sCg rfl
   intro i hi
   rw[←h i (mRg.mp hi)]
   ring
  _=∑i∈range m,x i*L m base i:=symmetric m base x
  _=x (m-1)*V m:=by
   rw[sum_eq_single (m-1)]
   ·rw[L_base _ _ (by omega),if_neg (by omega)]
   ·intro i hi hn
    have hi':=mRg.mp hi
    rw[L_base _ _ hi',if_pos (by omega),mul_zero]
   ·intro h'
    rw[mRg] at h'
    omega
lemma linear_height(h:Integrable m x):
  T m x=8*(∑i∈range m,f m i*x i)-∑i∈range m,B m x i*x i:=by
 rw[←h.equal_height,leftH,mul_sum,←sSub]
 apply sCg rfl
 intro i hi
 unfold F
 ring
lemma quadratic_height(h:Integrable m x):
  T m x*V m=8*V m*(∑i∈range m,f m i*x i) -
   ∑i∈range m,x i*L m x i:=by
 rw[h.linear_height,sub_mul,sum_mul]
 have h2:(∑i∈range m,B m x i*x i*V m)=∑i∈range m,x i*L m x i:=by
  apply sCg rfl
  intro i hi
  rw[←h i (mRg.mp hi)]
  ring
 rw[h2]
 ring
lemma energy(h:Integrable m x):
  T m x*V m=(∑i∈range m,f m i*x i*(8*V m-x i)) -
   ∑i∈range m,(Δ m x (i+1))^2:=by
 rw[h.quadratic_height,by_parts,sAdd,mul_sum,←sub_sub,←sSub]
 congr 1
 ·apply sCg rfl
  intro i hi
  ring
 ·simp only[pow_two]
lemma energy_edges(h:Integrable m x) (hm:0< m):
  T m x*V m=(∑i∈range m,f m i*x i*(8*V m-x i)) -
   ∑i∈range (m-1),(x (i+1)-x i)^2:=by
 rw[h.energy]
 congr 1
 have hh:=sRg (fun i=>(Δ m x (i+1))^2) (m-1)
 rw[show m-1+1=m by omega,last_diff] at hh
 rw[hh,zero_pow (by decide:2≠0),add_zero]
 apply sCg rfl
 intro i hi
 have hi':=mRg.mp hi
 rw[Δ,if_pos (by omega)]
end Integrable
lemma height_multiple{m:ℕ} (hm:0< m) (R:ℤ) (v:Vec):
  ∃k:ℤ,T m (X m R v)=-d m*R^2+V m*k:=by
 let x:=X m R v
 let c:=lift m R v
 have h:Integrable m x:=intX _ _ _
 have h1:(∑i∈range m,B m x i*x i)=
   R*x (m-1)+V m*(∑i∈range m,B m x i*c i):=by
  rw[←h.base_dot hm,mul_sum,mul_sum,←sAdd]
  apply sCg rfl
  intro i hi
  have e:x i=R*base i+V m*c i:=X_lift m R v i
  linear_combination B m x i*e
 have h2:x (m-1)=R*d m+V m*c (m-1):=by
  have e:x (m-1)=R*base (m-1)+V m*c (m-1):=X_lift m R v _
  rw[base,show m-1+1=m by omega] at e
  exact e
 have hb:T m x=8*V m*(∑i∈range m,B m x i) -
   ∑i∈range m,B m x i*x i:=by
  rw[T,rightH,mul_sum,←sSub]
  apply sCg rfl
  intro i hi
  unfold Z
  ring
 refine⟨8*(∑i∈range m,B m x i)-R*c (m-1)-
  (∑i∈range m,B m x i*c i),?_⟩
 rw[hb,h1,h2]
 ring
lemma residue{m:ℕ} (hm:0< m) (R:ℤ) (v:Vec):
  T m (X m R v)%V m=(-d m*R^2)%V m:=by
 obtain⟨k,hk⟩:=height_multiple hm R v
 rw[hk,Int.add_mul_emod_self_left]
end St
namespace St
open Finset
open Pt (Rect Test mass Tiling byCuts)
structure Stack where
 x:ℤ
 y:ℤ
 side:ℤ
 count:ℤ
def Stack.whole(s:Stack):Rect:=⟨s.x,s.x+s.side,s.y,s.y+s.count*s.side⟩
def Stack.cell(s:Stack) (k:ℕ):Rect:=
 ⟨s.x,s.x+s.side,s.y+(k:ℤ)*s.side,s.y+((k+1:ℕ):ℤ)*s.side⟩
def Stack.OK(m:ℕ) (s:Stack):Prop:=
 V m<=s.side∧s.side<=7*V m∧1<=s.count∧s.count<=112
lemma Stack.square(s:Stack) (k:ℕ):
  (s.cell k).r-(s.cell k).l=s.side∧(s.cell k).t-(s.cell k).b=s.side:=by
 unfold Stack.cell
 dsimp
 constructor<;>ring
lemma Stack.corners(s:Stack) (h:0<=s.count) (φ:Test):
  (∑k∈range s.count.toNat,mass φ (s.cell k))=mass φ s.whole:=by
 let u:=fun k:ℕ=>φ s.x (s.y+(k:ℤ)*s.side) -
  φ (s.x+s.side) (s.y+(k:ℤ)*s.side)
 have he(k:ℕ):mass φ (s.cell k)=u k-u (k+1):=by
  simp only[mass,Stack.cell,u]
  ring
 simp only[he]
 rw[sum_range_sub' u]
 simp only[u,mass,Stack.whole,itn h,Int.natCast_zero,zero_mul,add_zero]
 ring
def leftStack(m:ℕ) (x:Vec) (i:ℕ):Stack:=
 ⟨0,leftH m x i,x i,F m x i⟩
def rightStack(m:ℕ) (x:Vec) (i:ℕ):Stack:=
 ⟨x i,rightH m x i,Z m x i,B m x i⟩
def gapStack(m:ℕ) (x:Vec) (i:ℕ):Stack:=
 ⟨min (x i) (x (i+1)),min (leftH m x (i+1)) (rightH m x (i+1)),G m x i,8⟩
def outline(m:ℕ) (x:Vec):Rect:=⟨0,8*V m,0,T m x⟩
abbrev Pos:=ℕ⊕ℕ⊕ℕ
def locs(m:ℕ):Fs Pos:=
 (range m).disjSum ((range m).disjSum (range (m-1)))
def pStk(m:ℕ) (x:Vec):Pos->Stack
 | .inl i=>leftStack m x i
 | .inr (.inl i)=>rightStack m x i
 | .inr (.inr i)=>gapStack m x i
abbrev Id:=Σ _:Pos,ℕ
def cells(m:ℕ) (x:Vec):Fs Id:=
 (locs m).sigma fun p=>range (pStk m x p).count.toNat
def located(m:ℕ) (x:Vec) (c:Id):=(pStk m x c.1).cell c.2
def boundary(m:ℕ) (x:Vec) (φ:Test) (j:ℕ):=
 φ 0 (leftH m x j)-φ (x j) (leftH m x j)+
 φ (x j) (rightH m x j)-φ (8*V m) (rightH m x j)
namespace Valid
variable{m:ℕ} {x:Vec}
lemma positive(h:Valid m x):0< T m x:=by
 unfold T rightH
 apply sum_pos
 ·intro i hi
  have hp:=(h.copies i (mRg.mp hi)).2.1
  have hz:=(h.lengths i (mRg.mp hi)).2.1
  have:=V_pos m
  exact mps (by omega) (by omega)
 ·have:=h.hm
  exact⟨0,mRg.mpr (by omega)⟩
lemma position(h:Valid m x) (p:Pos) (hp:p∈locs m):Stack.OK m (pStk m x p):=by
 rcases p with i | i | i
 ·simp only[locs,dsLin,mRg] at hp
  exact⟨(h.lengths _ hp).1.1,(h.lengths _ hp).1.2,(h.copies _ hp).1⟩
 ·simp only[locs,dsRin,dsLin,mRg] at hp
  exact⟨(h.lengths _ hp).2.1,(h.lengths _ hp).2.2,(h.copies _ hp).2⟩
 ·simp only[locs,dsRin,mRg] at hp
  have hg:=h.gap i (by omega)
  have:=V_pos m
  change V m<=G m x i∧G m x i<=7*V m∧1<=(8:ℤ)∧(8:ℤ)<=112
  omega
lemma gap_mass(h:Valid m x) (φ:Test) (i:ℕ) (hi:i< m):
  mass φ (gapStack m x i).whole=
   φ (x i) (rightH m x (i+1))-φ (x (i+1)) (rightH m x (i+1)) -
   φ (x i) (leftH m x (i+1))+φ (x (i+1)) (leftH m x (i+1)):=by
 have e:=h.integer.level (i+1) (by omega)
 by_cases hn:i+1< m
 ·rw[Δ,if_pos hn] at e
  by_cases hx:x i<=x (i+1)
  ·have hy:rightH m x (i+1)<=leftH m x (i+1):=by omega
   have hg:G m x i=x (i+1)-x i:=by
    rw[G,Δ,if_pos hn,abs_of_nonneg (by omega)]
   simp only[mass,Stack.whole,gapStack,min_eq_left hx,min_eq_right hy,hg,
    show x i+(x (i+1)-x i)=x (i+1) by omega,
    show rightH m x (i+1)+8*(x (i+1)-x i)=leftH m x (i+1) by omega]
  ·have hy:leftH m x (i+1)<=rightH m x (i+1):=by omega
   have hg:G m x i=x i-x (i+1):=by
    rw[G,Δ,if_pos hn,abs_of_neg (by omega)];omega
   simp only[mass,Stack.whole,gapStack,min_eq_right (le_of_not_ge hx),min_eq_left hy,hg,
    show x (i+1)+(x i-x (i+1))=x i by omega,
    show leftH m x (i+1)+8*(x i-x (i+1))=rightH m x (i+1) by omega]
   ring
 ·rw[Δ,if_neg hn] at e
  have hy:leftH m x (i+1)=rightH m x (i+1):=by omega
  have hg:G m x i=0:=by rw[G,Δ,if_neg hn,abs_zero]
  simp only[mass,Stack.whole,gapStack,hg,hy,add_zero,mul_zero]
  ring
lemma step_mass(h:Valid m x) (φ:Test) (i:ℕ) (hi:i< m):
  mass φ (leftStack m x i).whole+mass φ (rightStack m x i).whole+
   mass φ (gapStack m x i).whole=
   boundary m x φ i-boundary m x φ (i+1):=by
 have hl:(leftStack m x i).whole=⟨0,x i,leftH m x i,leftH m x (i+1)⟩:=by
  simp[leftStack,Stack.whole,left_step]
 have hr:(rightStack m x i).whole=
   ⟨x i,8*V m,rightH m x i,rightH m x (i+1)⟩:=by
  simp[rightStack,Stack.whole,right_step,Z]
 rw[hl,hr,h.gap_mass φ i hi]
 simp only[mass,boundary]
 ring
lemma stack_mass(h:Valid m x) (φ:Test):
  (∑p∈locs m,mass φ (pStk m x p).whole)=mass φ (outline m x):=by
 have hm:=h.hm
 have e:(∑i∈range m,mass φ (gapStack m x i).whole)=
   ∑i∈range (m-1),mass φ (gapStack m x i).whole:=by
  have hlast:=sRg (fun i=>mass φ (gapStack m x i).whole) (m-1)
  rw[show m-1+1=m by omega,h.gap_mass φ (m-1) (by omega),
   show m-1+1=m by omega,h.integer.equal_height] at hlast
  unfold T at hlast
  linear_combination hlast
 simp only[locs,sum_disjSum,pStk]
 rw[←e,←add_assoc,←sAdd,←sAdd]
 rw[sCg rfl (fun i hi=>h.step_mass φ i (mRg.mp hi)),
  sum_range_sub' (boundary m x φ) m]
 have l0:leftH m x 0=0:=by simp[leftH]
 have r0:rightH m x 0=0:=by simp[rightH]
 simp only[boundary,l0,r0,h.integer.equal_height,mass,outline,T]
 ring
lemma tile_mass(h:Valid m x) (φ:Test):
  (∑c∈cells m x,mass φ (located m x c))=mass φ (outline m x):=by
 rw[cells,sum_sigma,←h.stack_mass φ]
 apply sCg rfl
 intro p hp
 have hc:=(h.position p hp).2.2.1
 exact Stack.corners _ (by omega) _
lemma tiling(h:Valid m x):Tiling (cells m x) (located m x) (outline m x):=by
 apply byCuts _ _ _ _ _ h.tile_mass
 ·have ht:=h.positive
  have hv:=V_pos m
  simp only[Rect.Proper,outline]
  omega
 ·intro c hc
  have hp:=(mSi.mp hc).1
  have hl:=(h.position c.1 hp).1
  have hv:=V_pos m
  have hs:=Stack.square (pStk m x c.1) c.2
  unfold Rect.Proper located
  omega
end Valid
end St
namespace Chs
open St
lemma recurrence(i:ℕ):d (i+2)=15*d (i+1)-d i:=by rw[d]
lemma d_mono{a b:ℕ} (ab:a<=b):d a<=d b:=by
 induction b,ab using Nat.le_induction with
 | base=>exact le_rfl
 | succ b _ ih=>exact ih.trans (dUp b).2.1.le
lemma d_step{a:ℕ} (ha:0< a):d (a+1)<=15*d a:=by
 cases a with
 | zero=>omega
 | succ i=>
  change d (i+2)<=15*d (i+1)
  rw[recurrence]
  exact sub_le_self _ (dUp i).1
lemma d_shift{a:ℕ} (ha:0< a) (k:ℕ):d (a+k)<=15^k*d a:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  calc
   d (a+k+1)<=15*d (a+k):=d_step (by omega)
   _<=15*(15^k*d a):=mlL ih (by decide)
   _=15^(k+1)*d a:=by ring
lemma d_add(a:ℕ):∀b:ℕ,d (a+b+1)=d (a+1)*d (b+1)-d a*d b
 | 0=>by simp[d]
 | 1=>by
  change d (a+2)=d (a+1)*d 2-d a*d 1
  rw[recurrence a,show d 2=15 by decide,show d 1=1 by decide]
  ring
 | b+2=>by
  have f:=d_add a (b+1)
  have g:=d_add a b
  rw[show a+(b+2)+1=(a+b+1)+2 by omega,recurrence (a+b+1)]
  rw[show b+2+1=(b+1)+2 by omega,recurrence (b+1)]
  linear_combination 15*f-g+d a*(recurrence b)
lemma lower_product(a b:ℕ):d a*d b<=d (a+b):=by
 cases a with
 | zero=>simpa[d] using(dUp b).1
 | succ i=>
  rw[show i.succ+b=i+b+1 by omega,d_add]
  have a:=mlL (dUp b).2.2.le (dUp (i+1)).1
  have c:=mlR (dUp i).2.1.le (dUp b).1
  linarith[mnn (dUp (i+1)).1 (dUp b).1]
lemma upper_product(a b:ℕ) (ha:0< a) (hb:0< b):d (a+b)<=15*d a*d b:=by
 obtain⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne'
 rw[show i.succ+b=i+b+1 by omega,d_add]
 have q:=mlL (d_step hb) (dUp (i+1)).1
 linarith[mnn (dUp i).1 (dUp b).1]
lemma d_sq_bound{i m:ℕ} (hi:2*i<=m+1+1):d i^2<=15*V m:=by
 calc
  d i^2=d i*d i:=by ring
  _<=d (i+i):=lower_product i i
  _<=d (m+1+1):=d_mono (by omega)
  _<=15*V m:=d_step (by omega)
lemma cube_le{i b:ℕ} (hi:3*i<=b):d i^3<=d b:=by
 calc
  d i^3=d i*d i*d i:=by ring
  _<=d (i+i)*d i:=mlR (lower_product i i) (dUp i).1
  _<=d (i+i+i):=lower_product (i+i) i
  _<=d b:=d_mono (by omega)
lemma d_short{i m:ℕ} (hi:3*i<=m+1+6):d i^3<=15^6*V m:=
 (cube_le hi).trans (d_shift (a:=m+1) (by omega) 6)
lemma d_middle{i m:ℕ} (hi:3*i<=2*(m+1)+6):d i^3<=15^7*(V m)^2:=by
 calc
  d i^3<=d ((m+1+(m+1))+6):=cube_le (by omega)
  _<=15^6*d (m+1+(m+1)):=d_shift (by omega) 6
  _<=15^6*(15*V m*V m):=
   mlL (upper_product (m+1) (m+1) (by omega) (by omega)) (by decide)
  _=15^7*(V m)^2:=by ring
def Cong(n x y:ℤ):Prop:=∃k:ℤ,x=y+n*k
lemma Cong.sub{n x y a b:ℤ} (h:Cong n x y) (g:Cong n a b):
  Cong n (x-a) (y-b):=by
 obtain⟨s,hs⟩:=h
 obtain⟨t,ht⟩:=g
 exact⟨s-t,by linear_combination hs-ht⟩
lemma Cong.neg{n x y:ℤ} (h:Cong n x y):Cong n (-x) (-y):=by
 obtain⟨s,hs⟩:=h
 exact⟨-s,by linarith⟩
lemma Cong.mul{n x y:ℤ} (h:Cong n x y) (k:ℤ):Cong n (k*x) (k*y):=by
 obtain⟨s,hs⟩:=h
 exact⟨k*s,by linear_combination k*hs⟩
lemma unitLaw(m:ℕ):Cong (V m) (d m*d m) 1:=by
 cases m with
 | zero=>exact⟨-1,by decide⟩
 | succ i=>
  refine⟨d i,?_⟩
  change d (i+1)*d (i+1)=1+d (i+2)*d i
  linear_combination determinant i
lemma reversal(m:ℕ):∀i:ℕ,i<=m+1->
  Cong (V m) (d m*d i) (d (m+1-i))
 | 0,_=>⟨-1,by simp[V,d]⟩
 | 1,_=>⟨0,by simp[d]⟩
 | i+2,hi=>by
  obtain⟨a,ha⟩:=reversal m i (by omega)
  obtain⟨b,hb⟩:=reversal m (i+1) (by omega)
  let j:=m+1-(i+2)
  have e:d (m+1-i)=15*d (m+1-(i+1))-d (m+1-(i+2)):=by
   rw[show m+1-i=j+2 by unfold j;omega,show m+1-(i+1)=j+1 by unfold j;omega]
   exact recurrence j
  refine⟨15*b-a,?_⟩
  rw[recurrence i]
  linear_combination 15*hb-ha-e
lemma gc_le{n b c u:ℤ} (hn:0< n) (rev:Cong n (u*b) c):
  Int.gcd n b<=Int.gcd n c:=by
 have pos:=Int.gcd_pos_of_ne_zero_left c hn.ne'
 have dn:=Int.gcd_dvd_left n b
 obtain⟨r,hr⟩:=dn
 obtain⟨s,hs⟩:=Int.gcd_dvd_right n b
 obtain⟨t,ht⟩:=rev
 have div:(Int.gcd n b:ℤ)∣c:=
  ⟨u*s-r*t,by linear_combination -ht+u*hs-t*hr⟩
 exact Nat.le_of_dvd (by omega) (Int.dvd_gcd (Int.gcd_dvd_left _ _) div)
lemma gc_eq{n b c u:ℤ} (hn:0< n) (unit:Cong n (u*u) 1)
  (rev:Cong n (u*b) c):Int.gcd n b=Int.gcd n c:=by
 obtain⟨a,ha⟩:=unit
 obtain⟨r,hr⟩:=rev
 have back:Cong n (u*c) b:=⟨a*b-u*r,by linear_combination b*ha-u*hr⟩
 exact Nat.le_antisymm (gc_le (u:=u) hn ⟨r,hr⟩) (gc_le hn back)
end Chs
namespace Chs
open St
def gc(n b:ℤ):ℤ:=Int.gcd n b
lemma gc_nn(n b:ℤ):0<=gc n b:=inn _
lemma gcd_abs{n b c:ℤ} (div:gc n b∣c) (nz:c≠0):
  gc n b<=|c|:=by
 have dv:Int.gcd n b∣c.natAbs:=by
  have h:=Int.natAbs_dvd_natAbs.mpr div
  simpa[gc] using h
 have kup:=Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dv
 have q:gc n b<=(c.natAbs:ℤ):=by unfold gc;exact_mod_cast kup
 simpa using q
lemma gc_abs{n b:ℤ} (nz:b≠0):gc n b<=|b|:=
 gcd_abs (Int.gcd_dvd_right n b) nz
lemma Cong.divides{n b c k:ℤ} (h:Cong n (k*b) c):gc n b∣c:=by
 obtain⟨r,hr⟩:=Int.gcd_dvd_left n b
 obtain⟨s,hs⟩:=Int.gcd_dvd_right n b
 obtain⟨t,ht⟩:=h
 unfold gc
 exact⟨k*s-r*t,by linear_combination -ht+k*hs-t*hr⟩
lemma gc_product{n a b:ℤ} (hn:0< n):
  gc n (a*b)<=gc n a*gc n b:=by
 have p:=Int.gcd_pos_of_ne_zero_left a hn.ne'
 have q:=Int.gcd_pos_of_ne_zero_left b hn.ne'
 have dv:=Int.gcd_mul_right_dvd_mul_gcd n a b
 unfold gc
 exact_mod_cast Nat.le_of_dvd (Nat.mul_pos p q) dv
lemma midpoint{m:ℕ} (even:m%2=0) {e:ℤ} (sign:e=1∨e=-1):
  gc (V m) (d m+e)^2<=60*V m:=by
 let j:=m/2
 have ar:m+1-(j+1)=j:=by unfold j;omega
 obtain⟨t,ht⟩:=reversal m (j+1) (by unfold j;omega)
 rw[ar] at ht
 have rev:Cong (V m) (d (j+1)*(d m+e)) (d j+e*d (j+1)):=
  ⟨t,by linear_combination ht⟩
 have s:=dUp j
 have q:d j+e*d (j+1)≠0∧|d j+e*d (j+1)|<=2*d (j+1):=by
  rcases sign with h | h<;>subst e<;>simp only[one_mul,neg_mul,abs_le]<;>omega
 have le:=(gcd_abs rev.divides q.1).trans q.2
 have sq:=plL (gc_nn _ _) le 2
 have k:=d_sq_bound (i:=j+1) (m:=m) (by unfold j;omega)
 linarith
def envelope(A:ℤ):ℤ:=A^2+A^4+A^2*60^3
lemma sixth_from_cube{n u A:ℤ} (hn:0< n) (hu:0<=u)
  (h:u^3<=A*n^2):u^6<=A^2*n^5:=by
 calc
  _=(u^3)^2:=by ring
  _<=(A*n^2)^2:=plL (pnn hu 3) h 2
  _=A^2*n^4:=by ring
  _<=A^2*n^5:=mlL
   (plR (by omega:1<=n) (by decide:4<=5)) (snn _)
lemma amplify{n b A:ℤ} (hn:0< n) (h:gc n b^3<=A*n^2):
  gc n b^6<=envelope A*n^5:=by
 apply(sixth_from_cube hn (gc_nn _ _) h).trans
 apply mlR _ (pnn hn.le _)
 unfold envelope
 linarith[snn A,snn (A^2)]
lemma mixedUnequal{n u b f g A:ℤ} (hn:0< n) (unit:Cong n (u*u) 1)
  (mix:Cong n b (f+u*g)) (ne:f^2≠g^2)
  (hf:|f|^3<=A*n) (hg:|g|^3<=A*n):
  gc n b^6<=envelope A*n^5:=by
 obtain⟨q,hq⟩:=unit
 obtain⟨r,hr⟩:=mix
 have h:Cong n ((f-u*g)*b) (f^2-g^2):=by
  refine⟨(f-u*g)*r-q*g^2,?_⟩
  linear_combination (f-u*g)*hr-g^2*hq
 have le:=gcd_abs h.divides (sub_ne_zero.mpr ne)
 have cub:gc n b^3<=A^2*n^2:=by
  rcases le_total (f^2) (g^2) with hle | hle
  ·have q1:gc n b<=g^2:=by
    rw[abs_of_nonpos (sub_nonpos.mpr hle)] at le
    linarith[snn f]
   calc
    _<=(g^2)^3:=plL (gc_nn _ _) q1 3
    _=(|g|^3)^2:=by rw[show(|g|^3)^2=(|g|^2)^3 by ring,sq_abs]
    _<=(A*n)^2:=plL (pnn (abs_nonneg g) _) hg 2
    _=_:=by ring
  ·have q1:gc n b<=f^2:=by
    rw[abs_of_nonneg (sub_nonneg.mpr hle)] at le
    linarith[snn g]
   calc
    _<=(f^2)^3:=plL (gc_nn _ _) q1 3
    _=(|f|^3)^2:=by rw[show(|f|^3)^2=(|f|^2)^3 by ring,sq_abs]
    _<=(A*n)^2:=plL (pnn (abs_nonneg f) _) hf 2
    _=_:=by ring
 apply(sixth_from_cube hn (gc_nn _ _) cub).trans
 apply mlR _ (pnn hn.le _)
 unfold envelope
 linarith[snn A]
lemma mixedEqual{n u b f g A:ℤ} (hn:0< n)
  (units:∀e:ℤ,e=1∨e=-1->gc n (u+e)^2<=60*n)
  (mix:Cong n b (f+u*g)) (eq:f^2=g^2) (nz:g≠0)
  (hg:|g|^3<=A*n):gc n b^6<=envelope A*n^5:=by
 have h:∃e:ℤ,(e=1∨e=-1)∧f=e*g:=by
  have e:(f-g)*(f+g)=0:=by linarith
  rcases mul_eq_zero.mp e with c | c
  ·exact⟨1,Or.inl rfl,by linarith⟩
  ·exact⟨-1,Or.inr rfl,by linarith⟩
 obtain⟨e,es,ef⟩:=h
 obtain⟨k,hk⟩:=mix
 have c:Cong n (1*b) ((u+e)*g):=⟨k,by linarith⟩
 have le:gc n b<=gc n (u+e)*|g|:=by
  have up:gc n b<=gc n ((u+e)*g):=by
   unfold gc
   exact_mod_cast gc_le hn c
  exact up.trans ((gc_product hn).trans (mlL (gc_abs nz) (gc_nn _ _)))
 have e1:=plL (snn _) (units e es) 3
 have e2:=plL (pnn (abs_nonneg g) _) hg 2
 calc
  _<=(gc n (u+e)*|g|)^6:=plL (gc_nn _ _) le _
  _=(gc n (u+e)^2)^3*(|g|^3)^2:=by ring
  _<=(60*n)^3*(A*n)^2:=mll e1 e2 (snn _)
   (pnn (mnn (by decide) hn.le) _)
  _=(A^2*60^3)*n^5:=by ring
  _<=_:=by
   apply mlR _ (pnn hn.le _)
   unfold envelope
   linarith[snn A,snn (A^2)]
lemma mixed{m:ℕ} {b f g A:ℤ} (even:m%2=0)
  (mix:Cong (V m) b (f+d m*g)) (nz:g≠0)
  (hf:|f|^3<=A*V m) (hg:|g|^3<=A*V m):
  gc (V m) b^6<=envelope A*V m^5:=by
 by_cases e:f^2=g^2
 ·exact mixedEqual (V_pos m) (fun _ v=>midpoint even v) mix e nz hg
 ·exact mixedUnequal (V_pos m) (unitLaw m) mix e hf hg
end Chs
namespace Chs
open St
structure Site where
 peak:ℕ
 gap:Bool
 plus:Bool
 deriving DecidableEq
def turnFrame(m:ℕ) (x:Vec):Vec:=fun i=>x (m+1-i)
def Frame(m:ℕ) (x:Vec):Prop:=
 ∀i,1<=i->i<=m->V m<=x i∧x i<=7*V m
lemma Frame.turn{m:ℕ} {x:Vec} (f:Frame m x):Frame m (turnFrame m x):=
 fun i hi he=>f _ (by omega) (by omega)
namespace Site
variable(p:Site)
def Valid(m:ℕ):Prop:=1<=p.peak∧p.peak<=m∧(p.gap=true->2<=p.peak)
def turn(m:ℕ):Site:=
 if p.gap then⟨m+2-p.peak,true,!p.plus⟩ else⟨m+1-p.peak,false,p.plus⟩
def amp:ℤ:=d p.peak-if p.gap then d (p.peak-1) else 0
def coeff:ℤ:=if p.plus then p.amp else -p.amp
def side(m:ℕ) (x:Vec) (plus:Bool) (i:ℕ):ℤ:=
 if plus then x i else 8*V m-x i
def len(m:ℕ) (x:Vec):ℤ:=
 side m x p.plus p.peak-if p.gap then side m x p.plus (p.peak-1) else 0
lemma sideBounds{m:ℕ} {x:Vec} (fr:Frame m x) (s:Bool) {i:ℕ}
  (lo:1<=i) (hi:i<=m):V m<=side m x s i∧side m x s i<=7*V m:=by
 have b:=fr i lo hi
 unfold side
 split<;>omega
lemma reverseGap(m i:ℕ) (hi:1<=i) (he:i<=m):
  Cong (V m) (d m*(d i-d (i-1))) (-(d (m+2-i)-d (m+2-i-1))):=by
 have a:=reversal m i (by omega)
 have b:=reversal m (i-1) (by omega)
 rw[show m+1-i=m+2-i-1 by omega] at a
 rw[show m+1-(i-1)=m+2-i by omega] at b
 rw[mul_sub,neg_sub]
 exact a.sub b
variable{p} {m:ℕ}
lemma Valid.turnValid(a:p.Valid m):(p.turn m).Valid m:=by
 rcases p with⟨i,g,s⟩
 cases g<;>simp[Valid,turn] at a ⊢<;>omega
lemma Valid.involution(a:p.Valid m):(p.turn m).turn m=p:=by
 rcases p with⟨i,g,s⟩
 cases g<;>simp[Valid,turn] at a ⊢<;>omega
lemma Valid.turnPeak(a:p.Valid m):
  m+1<=p.peak+(p.turn m).peak∧p.peak+(p.turn m).peak<=m+2:=by
 rcases p with⟨i,g,s⟩
 cases g<;>simp[Valid,turn] at a ⊢<;>omega
lemma Valid.turnCoeff(a:p.Valid m):
  Cong (V m) (d m*p.coeff) (p.turn m).coeff:=by
 have gap:=reverseGap m p.peak a.1 a.2.1
 have main:=reversal m p.peak (by have:=a.2.1;omega)
 rcases p with⟨i,g,s⟩
 cases g<;>cases s<;>simp only[turn,coeff,amp,Bool.not_true,Bool.not_false,
  Bool.false_eq_true,if_false,if_true,sub_zero,mul_neg]
 ·exact main.neg
 ·exact main
 ·simpa only[neg_neg] using gap.neg
 ·exact gap
lemma Valid.turnGC(a:p.Valid m):gc (V m) p.coeff=gc (V m) (p.turn m).coeff:=by
 unfold gc
 rw[gc_eq (V_pos m) (unitLaw m) a.turnCoeff]
lemma Valid.turnLen(a:p.Valid m) (x:Vec):
  (p.turn m).len m (turnFrame m x)=p.len m x:=by
 rcases p with⟨i,g,s⟩
 have im:i<=m:=a.2.1
 have ip:1<=i:=a.1
 have f:m+1-(m+1-i)=i:=by omega
 have j:m+1-(m+2-i)=i-1:=by omega
 have k:m+1-(m+2-i-1)=i:=by omega
 cases g<;>cases s<;>simp[turn,len,side,turnFrame,f,j,k]
lemma Valid.aLim(a:p.Valid m):
  0< p.amp∧p.amp<=d p.peak∧13*d (p.peak-1)< p.amp∧13*d p.peak<14*p.amp:=by
 have s:=dUp (p.peak-1)
 rw[show p.peak-1+1=p.peak by have:=a.1;omega] at s
 unfold amp
 split<;>omega
lemma Valid.absolute(a:p.Valid m):|p.coeff|=p.amp:=by
 have h:=a.aLim.1.le
 unfold coeff
 split<;>simp[abs_of_nonneg h]
lemma Valid.nonzero(a:p.Valid m):p.coeff≠0:=by
 have h:=a.absolute
 have y:=a.aLim.1
 intro e
 rw[e,abs_zero] at h
 omega
lemma Valid.gcBoundSide(a:p.Valid m):gc (V m) p.coeff<=d p.peak:=
 (gc_abs a.nonzero).trans (a.absolute.le.trans a.aLim.2.1)
lemma Valid.single(a:p.Valid m):gc (V m) p.coeff^2<=15*V m:=by
 by_cases lo:2*p.peak<=m+1+1
 ·exact(plL (gc_nn _ _) a.gcBoundSide 2).trans (d_sq_bound lo)
 ·rw[a.turnGC]
  have h:=a.turnPeak.2
  exact(plL (gc_nn _ _) a.turnValid.gcBoundSide 2).trans
   (d_sq_bound (by omega))
lemma Valid.turnDistinct{q:Site} (a:p.Valid m) (b:q.Valid m) (ne:p≠q):
  p.turn m≠q.turn m:=by
 intro same
 apply ne
 exact a.involution.symm.trans ((cgA (fun k:Site=>k.turn m) same).trans b.involution)
end Site
end Chs
namespace Chs.Site
open St
variable{m:ℕ} {x:Vec} {p q:Site} {c e:ℤ}
def Fits(m:ℕ) (x:Vec) (p:Site):Prop:=
 V m<=p.len m x∧p.len m x<=7*V m
lemma Fits.turnFits(f:Fits m x p) (v:p.Valid m):
  Fits m (turnFrame m x) (p.turn m):=by
 unfold Fits
 rw[v.turnLen]
 exact f
lemma sameSign(a:p.Valid m) (b:q.Valid m) (cp:0< c) (ep:0< e)
  (eq:c*p.coeff=e*q.coeff):
  p.plus=q.plus∧c*p.amp=e*q.amp:=by
 have pos:=mps cp a.aLim.1
 have pos':=mps ep b.aLim.1
 unfold coeff at eq
 cases f:p.plus<;>cases g:q.plus<;>
  simp[f,g] at eq ⊢<;>linarith
lemma separatedPeaks(a:p.Valid m) (b:q.Valid m) (cp:0< c) (ep:0< e)
  (pa:Fits m x p) (pb:Fits m x q) (lt:p.peak< q.peak)
  (amp:c*p.amp=e*q.amp):V m<3*(c*p.len m x-e*q.len m x):=by
 have da:=a.aLim.2.1
 have db:=b.aLim.2.2.1
 have dn:=d_mono (show p.peak<=q.peak-1 by omega)
 have gap:13*p.amp< q.amp:=by omega
 have order:13*e< c:=by
  by_contra! no
  have low:=mlR no a.aLim.1.le
  linarith[mtL gap ep]
 have h:=V_pos m
 linarith[mlL pa.1 cp.le,
  mlL pb.2 ep.le,
  mtR order h,
  mlR (show 1<=e by omega) h.le]
lemma samePeakGap(a:p.Valid m) (b:q.Valid m) (fr:Frame m x)
  (cp:0< c) (ep:0< e) (pb:Fits m x q)
  (peak:p.peak=q.peak) (sign:p.plus=q.plus)
  (pg:p.gap=false) (qg:q.gap=true) (ampEq:c*p.amp=e*q.amp):
  V m<3*(c*p.len m x-e*q.len m x):=by
 have pa:p.amp=d q.peak:=by simp[amp,pg,peak]
 have h:=b.aLim.2.2.2
 have ord:13*e<14*c:=by
  by_contra! no
  have ge:=mlR no a.aLim.1.le
  rw[←pa] at h
  linarith[mtL h ep]
 have l:V m<=p.len m x-q.len m x:=by
  have q1:=b.2.2 qg
  have q2:=b.2.1
  have len0:=(sideBounds fr q.plus (i:=q.peak-1) (by omega) (by omega)).1
  simp only[len,pg,qg,sign,peak,Bool.false_eq_true,if_false,if_true]
  linarith
 have vp:=V_pos m
 have vq:=vp.trans_le pb.1
 linarith[mlL l cp.le,
  mlL pb.2 cp.le,mtR ord vq,
  mlR (show 1<=c by omega) vp.le]
lemma noncancellation(a:p.Valid m) (b:q.Valid m) (fr:Frame m x)
  (ne:p≠q) (cp:0< c) (ep:0< e)
  (pa:Fits m x p) (pb:Fits m x q)
  (close:3*|c*p.len m x-e*q.len m x|<=V m):
  c*p.coeff-e*q.coeff≠0:=by
 intro zero
 obtain⟨sign,amps⟩:=sameSign a b cp ep (sub_eq_zero.mp zero)
 have lo:3*(c*p.len m x-e*q.len m x)<=V m:=by
  linarith[le_abs_self (c*p.len m x-e*q.len m x)]
 have hi:3*(e*q.len m x-c*p.len m x)<=V m:=by
  linarith[neg_le_abs (c*p.len m x-e*q.len m x)]
 rcases lt_trichotomy p.peak q.peak with lt | eq | gt
 ·exact lo.not_gt (separatedPeaks a b cp ep pa pb lt amps)
 ·have diff:p.gap≠q.gap:=by
   intro h
   apply ne
   rcases p with⟨i,g,s⟩
   rcases q with⟨j,f,t⟩
   change i=j at eq
   change g=f at h
   change s=t at sign
   rw[eq,h,sign]
  cases pg:p.gap
  ·have qg:q.gap=true:=by cases h:q.gap<;>simp_all
   exact lo.not_gt (samePeakGap a b fr cp ep pb eq sign pg qg amps)
  ·have qg:q.gap=false:=by cases h:q.gap<;>simp_all
   exact hi.not_gt (samePeakGap b a fr ep cp pa eq.symm sign.symm qg pg amps.symm)
 ·exact hi.not_gt (separatedPeaks b a ep cp pb pa gt amps.symm)
end Chs.Site
namespace Chs
open St
def limit(M:ℤ):ℤ:=(2*M)^3*15^7
namespace Site
variable{m:ℕ} {p q:Site} {M c e:ℤ} {x:Vec}
lemma smallTerm(a:p.Valid m) (cp:0< c) (cu:c<=M)
  (lo:3*p.peak<=m+1+6):
  |c*p.coeff|^3<=limit M*V m:=by
 have h:=cp.trans_le cu
 have k:=a.aLim
 have y:|c*p.coeff|<=2*M*d p.peak:=by
  rw[abs_mul,abs_of_pos cp,a.absolute]
  exact mll (by omega) k.2.1 k.1.le (by omega)
 calc
  _<=(2*M*d p.peak)^3:=plL (abs_nonneg _) y 3
  _=(2*M)^3*d p.peak^3:=by ring
  _<=(2*M)^3*(15^6*V m):=mlL (d_short lo) (pnn (by omega) _)
  _<=limit M*V m:=by
   unfold limit
   linarith[mnn (pnn (show 0<=2*M by omega) 3) (V_pos m).le]
lemma closeMiddle(a:p.Valid m) (b:q.Valid m) (fr:Frame m x)
  (ne:p≠q) (cp:0< c) (ep:0< e) (cu:c<=M) (eu:e<=M)
  (pa:Fits m x p) (pb:Fits m x q)
  (close:3*|c*p.len m x-e*q.len m x|<=V m)
  (l:3*p.peak<=2*(m+1)+6) (j:3*q.peak<=2*(m+1)+6):
  gc (V m) (c*p.coeff-e*q.coeff)^6<=envelope (limit M)*V m^5:=by
 have bound:=gc_abs (n:=V m) (noncancellation a b fr ne cp ep pa pb close)
 let i:=max p.peak q.peak
 have hi:3*i<=2*(m+1)+6:=by unfold i;omega
 have hu:p.amp<=d i:=a.aLim.2.1.trans (d_mono (le_max_left _ _))
 have hv:q.amp<=d i:=b.aLim.2.1.trans (d_mono (le_max_right _ _))
 have mp:=cp.trans_le cu
 have g1:c*p.amp<=M*d i:=mll cu hu a.aLim.1.le mp.le
 have g2:e*q.amp<=M*d i:=mll eu hv b.aLim.1.le mp.le
 have both:|c*p.coeff-e*q.coeff|<=|c*p.coeff|+|e*q.coeff|:=by
  have h1:=le_abs_self (c*p.coeff)
  have h2:=neg_le_abs (c*p.coeff)
  have h3:=le_abs_self (e*q.coeff)
  have h4:=neg_le_abs (e*q.coeff)
  rw[abs_le]
  omega
 rw[abs_mul,abs_mul,abs_of_pos cp,abs_of_pos ep,a.absolute,b.absolute] at both
 have k:gc (V m) (c*p.coeff-e*q.coeff)<=2*M*d i:=by linarith
 apply amplify (V_pos m)
 calc
  _<=(2*M*d i)^3:=plL (gc_nn _ _) k 3
  _=(2*M)^3*d i^3:=by ring
  _<=(2*M)^3*(15^7*V m^2):=mlL (d_middle hi) (pnn (by omega) _)
  _=_:=by unfold limit;ring
lemma oppositeEnds(a:p.Valid m) (b:q.Valid m) (even:m%2=0)
  (cp:0< c) (ep:0< e) (cu:c<=M) (eu:e<=M)
  (l:3*p.peak<=m+1+6) (j:3*(q.turn m).peak<=m+1+6):
  gc (V m) (c*p.coeff-e*q.coeff)^6<=envelope (limit M)*V m^5:=by
 have turn:=b.turnValid.turnCoeff
 rw[b.involution] at turn
 obtain⟨k,hk⟩:=turn
 have comb:Cong (V m) (c*p.coeff-e*q.coeff) (c*p.coeff+d m*(-(e*(q.turn m).coeff))):=
  ⟨e*k,by linear_combination e*hk⟩
 have nz:=neg_ne_zero.mpr (mul_ne_zero ep.ne' b.turnValid.nonzero)
 exact mixed even comb nz (smallTerm a cp cu l)
  (by rw[abs_neg];exact smallTerm b.turnValid ep eu j)
lemma pair(a:p.Valid m) (b:q.Valid m) (fr:Frame m x) (even:m%2=0)
  (ne:p≠q) (cp:0< c) (ep:0< e) (cu:c<=M) (eu:e<=M)
  (pa:Fits m x p) (pb:Fits m x q)
  (close:3*|c*p.len m x-e*q.len m x|<=V m):
  gc (V m) (c*p.coeff-e*q.coeff)^6<=envelope (limit M)*V m^5:=by
 by_cases dir:3*p.peak<=2*(m+1)+6∧3*q.peak<=2*(m+1)+6
 ·exact closeMiddle a b fr ne cp ep cu eu pa pb close dir.1 dir.2
 by_cases rev:3*(p.turn m).peak<=2*(m+1)+6∧3*(q.turn m).peak<=2*(m+1)+6
 ·obtain⟨i,hi⟩:=a.turnCoeff
  obtain⟨j,hj⟩:=b.turnCoeff
  have cong:Cong (V m) (d m*(c*p.coeff-e*q.coeff))
    (c*(p.turn m).coeff-e*(q.turn m).coeff):=
   ⟨c*i-e*j,by linear_combination c*hi-e*hj⟩
  have eq:gc (V m) (c*p.coeff-e*q.coeff)=gc (V m) (c*(p.turn m).coeff-e*(q.turn m).coeff):=by
   unfold gc
   rw[gc_eq (V_pos m) (unitLaw m) cong]
  rw[eq]
  exact closeMiddle a.turnValid b.turnValid fr.turn (a.turnDistinct b ne) cp ep cu eu
   (pa.turnFits a) (pb.turnFits b) (by rwa [a.turnLen,b.turnLen]) rev.1 rev.2
 have h:=a.turnPeak
 have g:=b.turnPeak
 by_cases small:3*p.peak<=m+1+6∧3*(q.turn m).peak<=m+1+6
 ·exact oppositeEnds a b even cp ep cu eu small.1 small.2
 ·have turn:gc (V m) (c*p.coeff-e*q.coeff)=gc (V m) (e*q.coeff-c*p.coeff):=by
   unfold gc
   rw[gc_eq (u:=-1) (V_pos m) (b:=c*p.coeff-e*q.coeff) (c:=e*q.coeff-c*p.coeff)
    ⟨0,by ring⟩ ⟨0,by ring⟩]
  rw[turn]
  exact oppositeEnds b a even ep cp eu cu (by omega) (by omega)
end Site
end Chs
namespace St
open Finset
lemma sum_f{m:ℕ} (hm:0< m):
  (∑i∈range m,f m i)=13*(m:ℤ)+2:=by
 have hl:(∑i∈range m,if i=0 then(1:ℤ) else 0)=1:=by
  simp[hm]
 have hr:(∑i∈range m,if i+1< m then(0:ℤ) else 1)=1:=by
  rw[sum_eq_single (m-1)]
  ·rw[if_neg (by omega)]
  ·intro i hi hn
   have:=mRg.mp hi
   rw[if_pos (by omega)]
  ·intro h'
   rw[mRg] at h'
   omega
 simp only[f,sAdd,hl,hr,sCt,cRg,nsmul_eq_mul]
 ring
lemma positions_card{m:ℕ} (hm:0< m):
  (locs m).card=3*m-1:=by
 simp only[locs,card_disjSum,cRg]
 omega
lemma Valid.cells_card{m:ℕ} {x:Vec} (h:Valid m x):
  (cells m x).card=8*(14*m+1):=by
 have hm:=h.hm
 have ha:(∑i∈range m,((F m x i).toNat:ℤ))+
      (∑i∈range m,((B m x i).toNat:ℤ))=8*(13*(m:ℤ)+2):=by
  rw[←sAdd,←sum_f (show 0< m by omega),mul_sum]
  apply sCg rfl
  intro i hi
  obtain⟨⟨hf,_⟩,hb,_⟩:=h.copies i (mRg.mp hi)
  rw[itn (show 0<=F m x i by omega),
    itn (show 0<=B m x i by omega),F]
  omega
 simp only[cells,card_sigma,locs,sum_disjSum,pStk,cRg,
  leftStack,rightStack,gapStack]
 simp only[sCt,cRg,smul_eq_mul]
 apply Int.ofNat_inj.mp
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sum,
  Nat.cast_ofNat,Int.natCast_sub (show 1<=m by omega)]
 rw[itn (show(0:ℤ)<=8 by decide),Int.natCast_one]
 omega
def IsStrip(m:ℕ) (x:Vec):Prop:=
 0< T m x∧leftH m x m=rightH m x m∧
 (locs m).card=3*m-1∧(cells m x).card=8*(14*m+1)∧
 (∀p∈locs m,Stack.OK m (pStk m x p))∧
 (∀c∈cells m x,(located m x c).r-(located m x c).l=(pStk m x c.1).side∧
  (located m x c).t-(located m x c).b=(pStk m x c.1).side)∧
 Pt.Tiling (cells m x) (located m x) (outline m x)∧
 T m x*V m=8*V m*(∑i∈range m,f m i*x i)-(∑i∈range m,x i*L m x i)∧
 T m x*V m=(∑i∈range m,f m i*x i*(8*V m-x i)) -
  ∑i∈range (m-1),(x (i+1)-x i)^2
lemma Valid.isStrip{m:ℕ} {x:Vec} (h:Valid m x):IsStrip m x:=by
 have hm:0< m:=tlt (by decide:0<2) h.hm
 exact⟨h.positive,h.integer.equal_height,positions_card hm,h.cells_card,h.position,
  (fun c _=>Stack.square _ _),h.tiling,h.integer.quadratic_height,
  h.integer.energy_edges hm⟩
end St
namespace St
open Finset
def low:Vec:=fun i=>if i%2=0 then 1 else 6
def high:Vec:=fun i=>if i%2=0 then 3 else 5
lemma low_ok(m:ℕ):Alw m low:=by
 intro i hi
 unfold low
 split<;>omega
lemma high_ok(m:ℕ):Alw m high:=by
 intro i hi
 unfold high
 split<;>omega
lemma low_bounds(m:ℕ) (R:ℤ) (i:ℕ):
  if i%2=0 then V m<=X m R low i∧X m R low i<2*V m
  else 6*V m<=X m R low i∧X m R low i<7*V m:=by
 have hp:=V_pos m
 have h0:=ien (R*base i) hp.ne'
 have h1:=ielt (R*base i) hp
 unfold X low
 split<;>omega
lemma high_bounds(m:ℕ) (R:ℤ) (i:ℕ):
  if i%2=0 then 3*V m<=X m R high i∧X m R high i<4*V m
  else 5*V m<=X m R high i∧X m R high i<6*V m:=by
 have hp:=V_pos m
 have h0:=ien (R*base i) hp.ne'
 have h1:=ielt (R*base i) hp
 unfold X high
 split<;>omega
lemma low_product(m:ℕ) (R:ℤ) (i:ℕ):
  X m R low i*(8*V m-X m R low i)<=12*V m^2:=by
 have h:=low_bounds m R i
 have hv:=V_pos m
 let x:=X m R low i
 change x*(8*V m-x)<=_
 change (if i%2=0 then V m<=x∧x<2*V m else 6*V m<=x∧x<7*V m) at h
 split at h
 ·have h0:0<=2*V m-x:=by omega
  have h1:0<=6*V m-x:=by omega
  linarith only[mnn h0 h1]
 ·have h0:0<=x-2*V m:=by omega
  have h1:0<=x-6*V m:=by omega
  linarith only[mnn h0 h1]
lemma low_gap(m:ℕ) (R:ℤ) (i:ℕ):
  16*V m^2<=(X m R low (i+1)-X m R low i)^2:=by
 have h1:=low_bounds m R i
 have h2:=low_bounds m R (i+1)
 have hp:=V_pos m
 have he:4*V m<=|X m R low (i+1)-X m R low i|:=by
  rw[le_abs]
  split_ifs at h1 h2<;>omega
 have h:=mul_self_le_mul_self (by omega:0<=4*V m) he
 rw[←sq |X m R low (i+1)-X m R low i|,sq_abs] at h
 linarith only[h]
lemma high_gap(m:ℕ) (R:ℤ) (i:ℕ):
  (X m R high (i+1)-X m R high i)^2<=9*V m^2:=by
 have h1:=high_bounds m R i
 have h2:=high_bounds m R (i+1)
 have hp:=V_pos m
 have he:|X m R high (i+1)-X m R high i|<=3*V m:=by
  rw[abs_le]
  split_ifs at h1 h2<;>omega
 have h:=mul_self_le_mul_self (abs_nonneg _) he
 rw[←sq,sq_abs] at h
 linarith only[h]
lemma f_ge(m i:ℕ):13<=f m i:=by
 unfold f
 split_ifs<;>omega
lemma high_pair(m:ℕ) (R:ℤ) (i:ℕ):
  351*V m^2<=
   f m (2*i)*X m R high (2*i)*(8*V m-X m R high (2*i))+
   f m (2*i+1)*X m R high (2*i+1)*(8*V m-X m R high (2*i+1)):=by
 have hx:=high_bounds m R (2*i)
 have hy:=high_bounds m R (2*i+1)
 rw[if_pos (by omega)] at hx
 rw[if_neg (by omega)] at hy
 have hp:=V_pos m
 have h1:15*V m^2<=X m R high (2*i)*(8*V m-X m R high (2*i)):=by
  have h0:0<=X m R high (2*i)-3*V m:=by omega
  have h1:0<=5*V m-X m R high (2*i):=by omega
  linarith only[mnn h0 h1]
 have h2:12*V m^2<=X m R high (2*i+1)*(8*V m-X m R high (2*i+1)):=by
  have h0:0<=X m R high (2*i+1)-2*V m:=by omega
  have h1:0<=6*V m-X m R high (2*i+1):=by omega
  linarith only[mnn h0 h1]
 have u:=mll (f_ge m (2*i)) h1 (by positivity) (by have:=f_ge m (2*i);omega)
 have v:=mll (f_ge m (2*i+1)) h2 (by positivity) (by have:=f_ge m (2*i+1);omega)
 linarith only[u,v]
lemma pair_sum(q:ℕ) (u:ℕ->ℤ):
  (∑i∈range (2*q),u i)=∑j∈range q,(u (2*j)+u (2*j+1)):=by
 induction q with
 | zero=>simp
 | succ q ih=>
  rw[show 2*(q+1)=2*q+1+1 by omega,sRg,sRg,ih,
   sRg _ q]
  ring
lemma low_upper{m:ℕ} (hm:2<=m) (R:ℤ):
  T m (X m R low)<=(140*(m:ℤ)+40)*V m:=by
 have hp:=V_pos m
 have hpos:0< m:=by omega
 have h1:(∑i∈range m,f m i*X m R low i*(8*V m-X m R low i))<=
   (13*(m:ℤ)+2)*(12*V m^2):=by
  rw[←sum_f hpos,sum_mul]
  apply sLe
  intro i hi
  rw[mul_assoc]
  exact mlL (low_product m R i) (by have:=f_ge m i;omega)
 have h2:(((m:ℤ)-1)*(16*V m^2))<=
   ∑i∈range (m-1),(X m R low (i+1)-X m R low i)^2:=by
  have h:=sLe (s:=range (m-1)) (fun i _=>low_gap m R i)
  simpa only[sCt,cRg,nsmul_eq_mul,Int.natCast_sub (show 1<=m by omega),
   Int.natCast_one] using h
 have e:=(X_valid hm R (low_ok m)).integer.energy_edges hpos
 apply leR _ hp
 linarith only[h1,h2,e]
lemma high_lower{m:ℕ} (hm:2<=m) (he:m%2=0) (R:ℤ):
  333*(m:ℤ)*V m<=2*T m (X m R high):=by
 have hp:=V_pos m
 have hpos:0< m:=by omega
 have h1:((m/2:ℕ):ℤ)*(351*V m^2)<=
   (∑i∈range m,f m i*X m R high i*(8*V m-X m R high i)):=by
  have h:=sLe (s:=range (m/2)) (fun i _=>high_pair m R i)
  have e:=pair_sum (m/2) (fun i=>f m i*X m R high i*(8*V m-X m R high i))
  rw[show 2*(m/2)=m by omega] at e
  rw[e]
  simpa only[sCt,cRg,nsmul_eq_mul] using h
 have h2:(∑i∈range (m-1),(X m R high (i+1)-X m R high i)^2)<=
   ((m:ℤ)-1)*(9*V m^2):=by
  have h:=sLe (s:=range (m-1)) (fun i _=>high_gap m R i)
  simpa only[sCt,cRg,nsmul_eq_mul,Int.natCast_sub (show 1<=m by omega),
   Int.natCast_one] using h
 have e:=(X_valid hm R (high_ok m)).integer.energy_edges hpos
 have ev:=cgA (fun w:ℤ=>w*(351*V m^2))
  (show 2*((m/2:ℕ):ℤ)=(m:ℤ) by omega)
 apply leR _ hp
 linarith only[h1,h2,e,ev,snn (V m)]
end St
namespace St
open Finset
def pool:ℕ:=500000000
def reserve:ℕ:=4*pool+1
def loc(j:ℕ):=4*j+2
def coeff(m:ℕ) (R:ℤ) (j:ℕ):ℤ×ℤ:=
 let i:=loc j
 let x:=X m R low
 (8*f m i-2*B m x i-15,2*B m x (i+1)-8*f m (i+1)-15)
structure Small(u v:ℤ):Prop where
 u1:1<=u
 u2:u<=112
 v1:1<=v
 v2:v<=112
 odd:u%2=1
lemma coeff_bounds{m:ℕ} (hm:reserve<=m) (R:ℤ) (j:ℕ) (hj:j< pool):
  Small (coeff m R j).1 (coeff m R j).2:=by
 let i:=loc j
 let x:=X m R low
 have hi:2<=i∧i+2< m∧i%2=0:=by
  unfold reserve at hm
  unfold i loc
  omega
 have hp:=V_pos m
 have hx:=X_valid (m:=m) (by omega) R (low_ok m)
 have b1:=(hx.copies i (by omega)).2
 have b2:=(hx.copies (i+1) (by omega)).2
 have b3:B m x i<=30:=by
  have h1:=low_bounds m R i
  rw[if_pos hi.2.2] at h1
  have h2:=(hx.lengths (i-1) (by omega)).1
  have h3:=(hx.lengths (i+1) (by omega)).1
  have e:=hx.integer i (by omega)
  rw[tri _ _ _ (by omega),if_neg (by omega),if_pos (by omega)] at e
  apply leR _ hp
  unfold x
  omega
 have b4:76<=B m x (i+1):=by
  have h1:=low_bounds m R (i+1)
  rw[if_neg (by omega)] at h1
  have h2:=(hx.lengths i (by omega)).1
  have h3:=(hx.lengths (i+1+1) (by omega)).1
  have e:=hx.integer (i+1) (by omega)
  rw[tri _ _ _ (by omega),if_neg (by omega),show i+1-1=i by omega,
   if_pos (by omega)] at e
  apply leR _ hp
  unfold x
  omega
 have hf:f m i=13∧f m (i+1)=13:=by
  simp only[f,if_neg (show i≠0 by omega),if_neg (show i+1≠0 by omega),
   if_pos (show i+1< m by omega),if_pos (show i+1+1< m by omega)]
  decide
 change Small (8*f m i-2*B m x i-15) (2*B m x (i+1)-8*f m (i+1)-15)
 change 1<=B m x i∧B m x i<=112 at b1
 change 1<=B m x (i+1)∧B m x (i+1)<=112 at b2
 constructor<;>omega
private lemma choose_fiber(s:Ns) (t:Fs (ℤ×ℤ)) (g:ℕ->ℤ×ℤ)
  (hf:∀j∈s,g j∈t) (hc:t.card*32000< s.card):
  ∃(u v:ℤ) (S:Ns),32000< S.card∧∀j∈S,j∈s∧g j=(u,v):=by
 obtain⟨⟨u,v⟩,_,hh⟩:=exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hc
 exact⟨u,v,s.filter (fun j=>g j=(u,v)),hh,fun j hj=>mFi.mp hj⟩
lemma plentiful{m:ℕ} (hm:reserve<=m) (R:ℤ):
  ∃(u v:ℤ) (S:Ns),Small u v∧32000<=S.card∧
   ∀j∈S,j< pool∧coeff m R j=(u,v):=by
 let pBox:=Icc (1:ℤ) 112×ˢIcc (1:ℤ) 112
 have hb:pBox.card=112*112:=by
  unfold pBox
  rw[cPr,Int.card_Icc]
  decide
 have ph:∃(u v:ℤ) (S:Ns),32000< S.card∧
   ∀j∈S,j∈range pool∧coeff m R j=(u,v):=by
  apply choose_fiber (range pool) pBox (coeff m R)
  ·intro j hj
   have h:=coeff_bounds hm R j (mRg.mp hj)
   simp only[pBox,mPr,mIc]
   exact⟨⟨h.u1,h.u2⟩,⟨h.v1,h.v2⟩⟩
  ·rw[hb,cRg,pool]
   decide
 obtain⟨u,v,S,hh,mem⟩:=ph
 obtain⟨j,hj⟩:=card_pos.mp (show 0< S.card by omega)
 have hs:=coeff_bounds hm R j (mRg.mp (mem j hj).1)
 rw[(mem j hj).2] at hs
 exact⟨u,v,S,hs,hh.le,fun k hk=>⟨mRg.mp (mem k hk).1,(mem k hk).2⟩⟩
lemma Small.represent{u v n:ℤ} (h:Small u v) (hn:30000<=n) (hn':n<=31000):
  ∃x y z:ℕ,x+y+z<=32000∧n=(x:ℤ)*u+(y:ℤ)*v+(z:ℤ)*(u+v-2):=by
 obtain⟨u1,u2,v1,v2,hu⟩:=h
 let b:ℤ:=if n%2=0 then 0 else 1
 let p:=n+b*u
 let y:=(p/2)%u
 let z:=u-y
 let w:=u+v-2
 let x:=2*((p/2)/u)-b-w+y
 have hp:p%2=0:=by
  unfold p b
  split<;>simp<;>omega
 have hy:0<=y:=ien _ (by omega)
 have hy':y< u:=ielt _ (by omega)
 have hz:0<=z:=by unfold z;omega
 have hw:0<=w∧w<=222:=by unfold w;omega
 have hdiv:=ied (p/2) u
 have he:2*(y+u*((p/2)/u))=n+b*u:=by
  change 2*((p/2)%u+u*((p/2)/u))=p
  omega
 have eq:n=x*u+y*v+z*(u+v-2):=by
  unfold x z w
  linear_combination -he
 have hx0:=mnn hy (show 0<=v by omega)
 have hx1:=mnn hz hw.1
 have hx2:=mlL (show v<=222 by omega) hy
 have hx3:=mlL hw.2 hz
 have hyz:y+z=u:=by unfold z;ring
 have hx:0<=x:=by
  apply nonneg_of_mul_nonneg_left _ (show 0< u by omega)
  unfold w at hx3
  omega
 have hx':=mlL u1 hx
 rw[mul_one] at hx'
 unfold w at hx1
 refine⟨x.toNat,y.toNat,z.toNat,by omega,?_⟩
 rw[itn hx,itn hy,itn hz]
 exact eq
end St
namespace St
open Finset
def H(m:ℕ) (R:ℤ) (v:Vec):=T m (X m R v)
lemma cross{m:ℕ} {x y:Vec} (hx:Integrable m x) (hy:Integrable m y):
  (∑i∈range m,B m x i*y i)=∑i∈range m,B m y i*x i:=by
 apply mul_right_cancel₀ (V_pos m).ne'
 rw[sum_mul,sum_mul]
 calc
  _=∑i∈range m,y i*L m x i:=by
   apply sCg rfl
   intro i hi
   rw[←hx i (mRg.mp hi)]
   ring
  _=∑i∈range m,x i*L m y i:=symmetric m y x
  _=_:=by
   apply sCg rfl
   intro i hi
   rw[←hy i (mRg.mp hi)]
   ring
lemma variation{m:ℕ} {x y:Vec} (hx:Integrable m x) (hy:Integrable m y):
  T m y-T m x=∑i∈range m,(8*f m i-B m x i-B m y i)*(y i-x i):=by
 calc
  _=((∑i∈range m,F m y i*y i)-∑i∈range m,F m x i*x i)+
    ((∑i∈range m,B m y i*x i)-∑i∈range m,B m x i*y i):=by
   rw[cross hx hy,sub_self,add_zero,←hx.equal_height,←hy.equal_height]
   rfl
  _=_:=by
   rw[←sSub,←sSub,←sAdd]
   apply sCg rfl
   intro i hi
   unfold F
   ring
lemma H_ext{m:ℕ} {v w:Vec} (R:ℤ) (e:∀i< m,v i=w i):
  H m R w=H m R v:=by
 have h:=variation (intX m R v) (intX m R w)
 rw[sum_eq_zero (fun i hi=>by
  simp only[X,e i (mRg.mp hi),sub_self,mul_zero])] at h
 exact sub_eq_zero.mp h
lemma B_local{m i:ℕ} (hi:i< m) {v w:Vec} (R:ℤ)
  (h:∀j,i-1<=j->j<=i+1->w j=v j):
  B m (X m R w) i=B m (X m R v) i:=by
 rw[B,B,tri _ _ _ hi,tri _ _ _ hi]
 simp only[X,h i (by omega) (by omega),h (i-1) (by omega) (by omega),
  h (i+1) (by omega) (by omega)]
structure Change(v w:Vec) (i:ℕ) (u:ℤ):Prop where
 same:∀j,j≠i->w j=v j
 at_i:w i=v i+u
namespace Change
variable{m i:ℕ} {v w:Vec} {u:ℤ}
lemma x_same(c:Change v w i u) (m:ℕ) (R:ℤ) (j:ℕ) (h:j≠i):X m R w j=X m R v j:=by
 simp only[X,c.same j h]
lemma x_step(c:Change v w i u) (m:ℕ) (R:ℤ):X m R w i=X m R v i+u*V m:=by
 simp only[X,c.at_i]
 ring
lemma B_step(c:Change v w i u) (R:ℤ) (hi:i< m):
  B m (X m R w) i=B m (X m R v) i+15*u:=by
 apply mul_right_cancel₀ (V_pos m).ne'
 rw[add_mul,intX _ _ _ _ hi,intX _ _ _ _ hi,
  tri _ _ _ hi,tri _ _ _ hi,c.x_step,c.x_same m R (i+1) (by omega)]
 by_cases h:i=0
 ·rw[if_pos h,if_pos h]
  ring
 ·rw[if_neg h,if_neg h,c.x_same m R (i-1) (by omega)]
  ring
lemma B_neighbor(c:Change v w i u) (R:ℤ) (hi:i+1< m):
  B m (X m R w) (i+1)=B m (X m R v) (i+1)-u:=by
 apply mul_right_cancel₀ (V_pos m).ne'
 rw[sub_mul,intX _ _ _ _ hi,intX _ _ _ _ hi,
  tri _ _ _ hi,tri _ _ _ hi,if_neg (show i+1≠0 by omega),if_neg (show i+1≠0 by omega),
  show i+1-1=i by omega,c.x_step,c.x_same m R (i+1) (by omega),
  c.x_same m R (i+1+1) (by omega)]
 ring
lemma height(c:Change v w i u) (R:ℤ) (hi:i< m):
  H m R w=H m R v+(8*f m i-2*B m (X m R v) i-15*u)*u*V m:=by
 have h:=variation (intX m R v) (intX m R w)
 rw[sum_eq_single i] at h
 ·rw[c.B_step R hi,c.x_step] at h
  unfold H
  linear_combination h
 ·intro j hj hj'
  rw[c.x_same m R j hj',sub_self,mul_zero]
 ·intro h'
  exact(h' (mRg.mpr hi)).elim
lemma bound(c:Change v w i u) (R:ℤ) (hm:2<=m) (hi:i< m) (hv:Alw m v) (hw:Alw m w):
  |H m R w-H m R v|<=1000*V m:=by
 have h1:=hv i hi
 have h2:=hw i hi
 have h3:=c.at_i
 have hu:|u|<=2:=by rw[abs_le];split_ifs at h1 h2<;>omega
 have hf:13<=f m i∧f m i<=15:=by unfold f;split_ifs<;>omega
 have hb:=((X_valid hm R hv).copies i hi).2
 have ht:|8*f m i-2*B m (X m R v) i-15*u|<=400:=by
  rw[abs_le] at hu ⊢
  omega
 rw[c.height R hi,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos (V_pos m)]
 apply mlR _ (V_pos m).le
 exact ltr (mll ht hu (abs_nonneg _) (by decide:(0:ℤ)<=400)) (by decide)
end Change
def cursor(k:ℕ):Vec:=fun i=>if i< k then low i else high i
lemma cursor_ok(m k:ℕ):Alw m (cursor k):=by
 intro i hi
 by_cases h:i< k
 ·simpa only[cursor,if_pos h] using low_ok m i hi
 ·simpa only[cursor,if_neg h] using high_ok m i hi
lemma cursor_step{m:ℕ} (R:ℤ) (hm:2<=m) (k:ℕ) (hk:k< m):
  |H m R (cursor (k+1))-H m R (cursor k)|<=1000*V m:=by
 have c:Change (cursor k) (cursor (k+1)) k (low k-high k):=by
  constructor
  ·intro i hi
   unfold cursor
   split_ifs<;>omega
  ·simp[cursor]
 exact c.bound R hm hk (cursor_ok m _) (cursor_ok m _)
lemma cursor_end(m:ℕ) (R:ℤ):H m R (cursor m)=H m R low:=
 H_ext R (by intro i hi;simp only[cursor,if_pos hi])
lemma cursor_lower{m:ℕ} (R:ℤ) (hm:2<=m) (k:ℕ) (hk:k<=m):
  H m R high<=H m R (cursor k)+1000*(k:ℤ)*V m:=by
 induction k with
 | zero=>
  have h0:cursor 0=high:=by funext i;simp[cursor]
  simp[h0]
 | succ k ih=>
  have hc:=abs_le.mp (cursor_step R hm k (by omega))
  push_cast
  linarith only[hc.1,ih (by omega)]
end St
namespace St
open Finset
def Ready(v:Vec) (j:ℕ):Prop:=
 ∀i,loc j-1<=i->i<=loc j+2->v i=low i
def bump(v:Vec) (i:ℕ) (u:ℤ):Vec:=fun j=>if j=i then v j+u else v j
lemma bump_change(v:Vec) (i:ℕ) (u:ℤ):Change v (bump v i u) i u:=by
 constructor
 ·intro j hj
  simp[bump,hj]
 ·simp[bump]
lemma bump_ok{m i:ℕ} {v:Vec} {u:ℤ} (hv:Alw m v)
  (h:if i%2=0 then 1<=v i+u∧v i+u<=3 else 5<=v i+u∧v i+u<=6):
  Alw m (bump v i u):=by
 intro j hj
 by_cases he:j=i
 ·subst j
  simpa[bump] using h
 ·simpa only[bump,if_neg he] using hv j hj
lemma Ready.preserve{v:Vec} {j k i:ℕ} (hj:Ready v j)
  (hjk:j≠k) (hi:i=loc k∨i=loc k+1) (u:ℤ):
  Ready (bump v i u) j:=by
 intro p hp hq
 have e:p≠i:=by
  unfold loc at hp hq hi
  omega
 simp only[bump,if_neg e,hj p hp hq]
lemma pair_step{m j:ℕ} {R u w t:ℤ} {v:Vec}
  (hm:reserve<=m) (hj:j< pool) (hv:Alw m v)
  (hr:Ready v j) (hc:coeff m R j=(u,w))
  (ht:t=u∨t=w∨t=u+w-2):
  ∃v':Vec,Alw m v'∧H m R v'=H m R v+t*V m∧
   ∀k,k≠j->Ready v k->Ready v' k:=by
 let i:=loc j
 have hi:2<=i∧i+2< m∧i%2=0:=by
  unfold reserve at hm
  unfold i loc
  omega
 have h0:v i=1:=by
  have:=hr i (by unfold i;omega) (by unfold i;omega)
  simpa only[low,if_pos hi.2.2] using this
 have h1:v (i+1)=6:=by
  have:=hr (i+1) (by unfold i;omega) (by unfold i;omega)
  simpa only[low,if_neg (show(i+1)%2≠0 by omega)] using this
 have he0:B m (X m R v) i=B m (X m R low) i:=by
  apply B_local (by omega)
  intro p hp hq
  apply hr p<;>unfold i at*<;>omega
 have he1:B m (X m R v) (i+1)=B m (X m R low) (i+1):=by
  apply B_local (by omega)
  intro p hp hq
  apply hr p<;>unfold i at*<;>omega
 have ueq:8*f m i-2*B m (X m R v) i-15=u:=by
  rw[he0]
  exact cgA Prod.fst hc
 have weq:2*B m (X m R v) (i+1)-8*f m (i+1)-15=w:=by
  rw[he1]
  exact cgA Prod.snd hc
 have c1:=bump_change v i 1
 have c2:=bump_change v (i+1) (-1)
 have c3:=bump_change (bump v i 1) (i+1) (-1)
 have o1:Alw m (bump v i 1):=by
  apply bump_ok hv
  rw[if_pos hi.2.2]
  omega
 have o2:Alw m (bump v (i+1) (-1)):=by
  apply bump_ok hv
  rw[if_neg (by omega)]
  omega
 have o3:Alw m (bump (bump v i 1) (i+1) (-1)):=by
  apply bump_ok o1
  rw[if_neg (by omega),c1.same (i+1) (by omega)]
  omega
 have H1:H m R (bump v i 1)=H m R v+u*V m:=by
  rw[c1.height R (by omega),←ueq]
  ring
 have H2:H m R (bump v (i+1) (-1))=H m R v+w*V m:=by
  rw[c2.height R (by omega),←weq]
  ring
 have H3:H m R (bump (bump v i 1) (i+1) (-1))=H m R v+(u+w-2)*V m:=by
  rw[c3.height R (by omega),c1.B_neighbor R (by omega),H1,←weq]
  ring
 rcases ht with rfl | rfl | rfl
 ·exact⟨_,o1,H1,fun k hk e=>e.preserve hk (Or.inl rfl) _⟩
 ·exact⟨_,o2,H2,fun k hk e=>e.preserve hk (Or.inr rfl) _⟩
 ·exact⟨_,o3,H3,fun k hk e=>
   (e.preserve hk (Or.inl rfl) 1).preserve hk (Or.inr rfl) (-1)⟩
lemma add_list{m:ℕ} {R u w:ℤ} (hm:reserve<=m)
  (L:List ℤ) (hl:∀t∈L,t=u∨t=w∨t=u+w-2)
  (v:Vec) (hv:Alw m v) (S:Ns) (hs:L.length<=S.card)
  (hf:∀j∈S,j< pool∧coeff m R j=(u,w)∧Ready v j):
  ∃v':Vec,Alw m v'∧H m R v'=H m R v+L.sum*V m:=by
 induction L generalizing v S with
 | nil=>exact⟨v,hv,by simp⟩
 | cons t L ih=>
  rw[List.length_cons] at hs
  obtain⟨j,hj⟩:=card_pos.mp (show 0< S.card by omega)
  obtain⟨hj',hc,hr⟩:=hf j hj
  obtain⟨w',hw',he,hfree⟩:=pair_step hm hj' hv hr hc (hl t (by simp))
  have hs':L.length<=(S.erase j).card:=by
   rw[card_erase_of_mem hj]
   omega
  have hf'(k) (hk:k∈S.erase j):k< pool∧coeff m R k=(u,w)∧Ready w' k:=by
   obtain⟨hne,hk'⟩:=mem_erase.mp hk
   obtain⟨a,b,c⟩:=hf k hk'
   exact⟨a,b,hfree k hne c⟩
  obtain⟨v',hv',hv'e⟩:=ih (fun s h=>hl s (by simp[h])) w' hw' (S.erase j) hs' hf'
  exact⟨v',hv',by rw[hv'e,he,List.sum_cons];ring⟩
lemma correct{m:ℕ} {n R:ℤ} (hm:reserve<=m) (hn:30000<=n) (hn':n<=31000)
  (k:ℕ) (hk:reserve<=k):
  ∃v:Vec,Alw m v∧H m R v=H m R (cursor k)+n*V m:=by
 obtain⟨u,w,S,hc,hsize,hf⟩:=plentiful hm R
 obtain⟨x,y,z,hnum,hsum⟩:=hc.represent hn hn'
 let L:=List.replicate x u++List.replicate y w++List.replicate z (u+w-2)
 have hl:∀t∈L,t=u∨t=w∨t=u+w-2:=by
  intro t ht
  simp only[L,List.mem_append,List.mem_replicate] at ht
  tauto
 have hlen:L.length<=S.card:=by
  simp only[L,List.length_append,List.length_replicate]
  omega
 have hfree(j) (hj:j∈S):j< pool∧coeff m R j=(u,w)∧Ready (cursor k) j:=by
  obtain⟨a,b⟩:=hf j hj
  refine⟨a,b,?_⟩
  intro i hi hi'
  unfold cursor
  rw[if_pos (show i< k by unfold loc at hi';unfold reserve at hk;omega)]
 have he:L.sum=n:=by
  simp only[L,List.sum_append,List.sum_replicate,nsmul_eq_mul]
  exact hsum.symm
 have h:=add_list hm L hl (cursor k) (cursor_ok m k) S hlen hfree
 rw[he] at h
 exact h
end St
namespace St
def threshold:ℕ:=10000000000000
lemma reserve_large{m:ℕ} (hm:threshold<=m):
  reserve<=m∧2<=m∧1000*(reserve:ℤ)<=(m:ℤ)∧30040<=4*(m:ℤ):=by
 unfold threshold at hm
 have h:reserve=2000000001:=by decide
 rw[h]
 omega
private lemma crossing(k n:ℕ) (f:ℕ->ℤ) (z:ℤ)
  (hk:z< f k) (hn:f (k+n)<=z):
  ∃i,k<=i∧i< k+n∧z< f i∧f (i+1)<=z:=by
 induction n with
 | zero=>rw[Nat.add_zero] at hn;omega
 | succ n ih=>
  by_cases h:f (k+n)<=z
  ·obtain⟨i,hi,hj,a,b⟩:=ih h
   exact⟨i,hi,by omega,a,b⟩
  ·exact⟨k+n,by omega,by omega,by omega,hn⟩
lemma mod_difference(u v M:ℤ) (h:u%M=v%M):
  u-v=(u/M-v/M)*M:=by
 have ha:=ied u M
 have hb:=ied v M
 rw[h] at ha
 linear_combination hb-ha
lemma single{m:ℕ} (hm:threshold<=m) (he:m%2=0)
  (R A:ℤ) (ha:144*(m:ℤ)*V m<=A) (hb:A<=161*(m:ℤ)*V m)
  (hr:A%V m=(-d m*R^2)%V m):
  ∃v:Vec,Alw m v∧H m R v=A:=by
 obtain⟨hrm,hm2,hres,hroom⟩:=reserve_large hm
 have hp:=V_pos m
 have hmv:=mps (show(0:ℤ)< m by omega) hp
 have h0:A-30000*V m< H m R (cursor reserve):=by
  have h1:=cursor_lower R hm2 reserve hrm
  have h2:=high_lower hm2 he R
  change 333*(m:ℤ)*V m<=2*H m R high at h2
  have h3:=mlR hres hp.le
  linarith only[h1,h2,h3,hb,hp,hmv]
 have h1:H m R (cursor (reserve+(m-reserve)))<=A-30000*V m:=by
  rw[show reserve+(m-reserve)=m by omega,cursor_end]
  have h2:=low_upper hm2 R
  have h3:=mlR hroom hp.le
  unfold H
  linarith only[h2,h3,ha]
 obtain⟨i,hi,hj,hk,hl⟩:=crossing reserve (m-reserve) (fun j=>H m R (cursor j))
  (A-30000*V m) h0 h1
 have hd:=abs_le.mp (cursor_step R hm2 i (by omega))
 let z:=H m R (cursor (i+1))
 have heq:A%V m=z%V m:=hr.trans (residue (by omega) R (cursor (i+1))).symm
 let c:=A/V m-z/V m
 have ec:A-z=c*V m:=mod_difference A z _ heq
 have hc1:30000<=c:=by
  apply leR _ hp
  change z<=_ at hl
  omega
 have hc2:c<=31000:=by
  apply leR _ hp
  unfold z at ec
  omega
 obtain⟨v,hv,expr⟩:=correct (R:=R) hrm hc1 hc2 (i+1) (by omega)
 unfold z at ec
 exact⟨v,hv,by omega⟩
end St
namespace St
open Finset
private lemma excess_count{s:ℕ} {r:ℤ} (hr:0<=r) (hr':r< s):
  (∑i∈range s,if (i:ℤ)< r then(1:ℤ) else 0)=r:=by
 rw[sum_boole]
 have h:(range s).filter (fun i:ℕ=>(i:ℤ)< r)=range r.toNat:=by
  ext i
  simp only[mFi,mRg]
  omega
 rw[h,cRg,itn hr]
lemma allocate{m s:ℕ} (hm:2<=m) (hs:1<=s) (R:Vec) (A:ℤ)
  (ha:145*(s:ℤ)*m*V m<=A) (hb:A<=160*(s:ℤ)*m*V m)
  (hr:A%V m=(-d m*(∑i∈range s,R i^2))%V m):
  ∃W:Vec,(∑i∈range s,W i)=A∧
   ∀i< s,144*(m:ℤ)*V m<=W i∧W i<=161*(m:ℤ)*V m∧
    W i%V m=(-d m*R i^2)%V m:=by
 let a:=fun i=>-d m*R i^2
 let e:=fun i=>a i%V m
 let B:=∑i∈range s,e i
 let J:=-d m*(∑i∈range s,R i^2)
 let z:=A/V m-J/V m+(∑i∈range s,a i/V m)
 have hv:=V_pos m
 have hs':(0:ℤ)< s:=by omega
 have e0(i:ℕ):0<=e i:=ien _ hv.ne'
 have e1(i:ℕ):e i< V m:=ielt _ hv
 have hb0:0<=B:=sum_nonneg fun i _=>e0 i
 have hb1:B<=(s:ℤ)*V m:=by
  have h:=sLe (s:=range s) (fun i _=>(e1 i).le)
  simpa only[sCt,cRg,nsmul_eq_mul] using h
 have eS:B+V m*(∑i∈range s,a i/V m)=J:=by
  unfold B J
  rw[mul_sum,←sAdd,mul_sum]
  apply sCg rfl
  intro i hi
  exact ied (a i) _
 have eq:A=B+z*V m:=by
  have eD:=mod_difference A J (V m) hr
  unfold z
  linear_combination eD-eS
 have zl:(145*(m:ℤ)-1)*s<=z:=by
  apply leR _ hv
  linarith only[eq,ha,hb1]
 have zu:z<=160*(m:ℤ)*s:=by
  apply leR _ hv
  linarith only[eq,hb,hb0]
 let b:=z/(s:ℤ)
 let r:=z%(s:ℤ)
 have er:r+(s:ℤ)*b=z:=ied z s
 have rr:0<=r:=ien z hs'.ne'
 have rr':r< s:=ielt z hs'
 have bl:145*(m:ℤ)-1<=b:=by
  by_contra h
  have hh:=mlR (show b+1<=145*(m:ℤ)-1 by omega) hs'.le
  linarith only[hh,rr',er,zl]
 have bu:b<=160*(m:ℤ):=by
  apply leR _ hs'
  linarith only[rr,er,zu]
 let extra:=fun i:ℕ=>if (i:ℤ)< r then(1:ℤ) else 0
 let W:=fun i=>e i+V m*(b+extra i)
 refine⟨W,?_,?_⟩
 ·have hex:(∑i∈range s,extra i)=r:=excess_count rr rr'
  unfold W
  rw[sAdd,←mul_sum,sAdd,sCt,cRg,nsmul_eq_mul,hex]
  change B+V m*((s:ℤ)*b+r)=A
  rw[add_comm ((s:ℤ)*b),er,mul_comm (V m),eq]
 ·intro i hi
  have ef:0<=extra i∧extra i<=1:=by unfold extra;split<;>omega
  have le:=mlL (show 144*(m:ℤ)<=b+extra i by omega) hv.le
  have ge:=mlL (show b+extra i+1<=161*(m:ℤ) by omega) hv.le
  refine⟨?_,?_,?_⟩
  ·unfold W
   linarith only[le,e0 i]
  ·unfold W
   linarith only[ge,e1 i]
  ·unfold W e a
   rw[Int.add_mul_emod_self_left,Int.emod_emod]
lemma tune{m s:ℕ} (hm:threshold<=m) (he:m%2=0) (hs:1<=s)
  (R:Vec) (A:ℤ)
  (ha:145*(s:ℤ)*m*V m<=A) (hb:A<=160*(s:ℤ)*m*V m)
  (hr:A%V m=(-d m*(∑i∈range s,R i^2))%V m):
  ∃v:ℕ->Vec,(∀j< s,Alw m (v j))∧
   (∑j∈range s,H m (R j) (v j))=A:=by
 obtain⟨W,hw,hf⟩:=allocate (reserve_large hm).2.1 hs R A ha hb hr
 have sol(j) (hj:j< s):∃v,Alw m v∧H m (R j) v=W j:=by
  obtain⟨hl,hu,hr⟩:=hf j hj
  exact single hm he (R j) _ hl hu hr
 let v:=fun j=>if h:j< s then Classical.choose (sol j h) else low
 have hv(j) (hj:j< s):Alw m (v j)∧H m (R j) (v j)=W j:=by
  simp only[v,dif_pos hj]
  exact Classical.choose_spec (sol j hj)
 exact⟨v,fun j hj=>(hv j hj).1,
  (sCg rfl (fun j hj=>(hv j (mRg.mp hj)).2)).trans hw⟩
end St
namespace St
open Finset
open Pt (Rect Test mass Tiling byCuts)
abbrev CId:=Σ _:ℕ,Id
def floorH(m:ℕ) (R:Vec) (v:ℕ->Vec) (j:ℕ):=
 ∑i∈range j,H m (R i) (v i)
def cSet(m s:ℕ) (R:Vec) (v:ℕ->Vec):Fs CId:=
 (range s).sigma (fun j=>cells m (X m (R j) (v j)))
def translate(r:Rect) (z:ℤ):Rect:=⟨r.l,r.r,z+r.b,z+r.t⟩
def cBox(m:ℕ) (R:Vec) (v:ℕ->Vec) (c:CId):=
 translate (located m (X m (R c.1) (v c.1)) c.2) (floorH m R v c.1)
lemma column_mass{m s:ℕ} {R:Vec} {v:ℕ->Vec} {A:ℤ}
  (h:∀j< s,Valid m (X m (R j) (v j)))
  (ht:(∑i∈range s,H m (R i) (v i))=A) (φ:Test):
  (∑c∈cSet m s R v,mass φ (cBox m R v c))=mass φ ⟨0,8*V m,0,A⟩:=by
 let b:=fun i=>φ 0 (floorH m R v i)-φ (8*V m) (floorH m R v i)
 have hs(j:ℕ) (hj:j∈range s):
   (∑c∈cells m (X m (R j) (v j)),mass φ (cBox m R v ⟨j,c⟩))=
   b j-b (j+1):=by
  let ψ:Test:=fun u w=>φ u (floorH m R v j+w)
  have hc:=(h j (mRg.mp hj)).tile_mass ψ
  have en:floorH m R v (j+1)=
    floorH m R v j+T m (X m (R j) (v j)):=sRg _ _
  change (∑c∈cells m (X m (R j) (v j)),mass ψ (located m (X m (R j) (v j)) c))=_
  rw[hc]
  simp only[b,en,mass,outline,ψ,add_zero]
  ring
 have hz:floorH m R v 0=0:=by simp[floorH]
 have hf:floorH m R v s=A:=ht
 rw[cSet,sum_sigma,sCg rfl hs,sum_range_sub' b]
 simp only[b,hz,hf,mass]
 ring
lemma column_card{m s:ℕ} {R:Vec} {v:ℕ->Vec}
  (h:∀j< s,Valid m (X m (R j) (v j))):
  (cSet m s R v).card=s*(8*(14*m+1)):=by
 rw[cSet,card_sigma]
 have he:=sum_const_nat (s:=range s) (f:=fun i=>(cells m (X m (R i) (v i))).card)
  (m:=8*(14*m+1)) (fun i hi=>(h i (mRg.mp hi)).cells_card)
 rw[cRg] at he
 exact he
lemma column_tiling{m s:ℕ} {R:Vec} {v:ℕ->Vec} {A:ℤ}
  (ha:0< A) (h:∀j< s,Valid m (X m (R j) (v j)))
  (ht:(∑i∈range s,H m (R i) (v i))=A):
  Tiling (cSet m s R v) (cBox m R v) ⟨0,8*V m,0,A⟩:=by
 apply byCuts _ _ _ _ _ (column_mass h ht)
 ·exact⟨mps (by decide) (V_pos m),ha⟩
 ·intro c hc
  obtain⟨hj,hc'⟩:=mSi.mp hc
  have hp:=((h c.1 (mRg.mp hj)).tiling.1 _ hc').1
  simp only[cBox,translate,Rect.Proper] at*
  omega
lemma column{m s:ℕ} (hm:10000000000000<=m) (he:m%2=0) (hs:1<=s)
  (R:Vec) (A:ℤ)
  (ha:145*(s:ℤ)*m*V m<=A) (hb:A<=160*(s:ℤ)*m*V m)
  (hr:A%V m=(-d m*(∑i∈range s,R i^2))%V m):
  ∃v:ℕ->Vec,
   (∀j< s,Alw m (v j)∧IsStrip m (X m (R j) (v j)))∧
   (∑j∈range s,H m (R j) (v j))=A∧
   (cSet m s R v).card=s*(8*(14*m+1))∧
   Tiling (cSet m s R v) (cBox m R v) ⟨0,8*V m,0,A⟩:=by
 obtain⟨v,hv,ht⟩:=tune hm he hs R A ha hb hr
 have h(j) (hj:j< s):Valid m (X m (R j) (v j)):=
  X_valid (by omega) (R j) (hv j hj)
 have hA:0< A:=by
  have hv':=V_pos m
  have hm':0< m:=by omega
  have hs':0< s:=by omega
  exact tlt (by positivity) ha
 exact⟨v,fun j hj=>⟨hv j hj,(h j hj).isStrip⟩,ht,column_card h,column_tiling hA h ht⟩
end St
namespace Chs
open Finset St
def modulus(m:ℕ):ℕ:=(V m).toNat
lemma modulus_cast(m:ℕ):(modulus m:ℤ)=V m:=
 itn (V_pos m).le
instance nonzero_modulus(m:ℕ):NeZero (modulus m):=
 ⟨by have:=modulus_cast m;have:=V_pos m;omega⟩
lemma odd_modulus{m:ℕ} (h:(m+1)%3≠0):Odd (modulus m):=by
 rw[Nat.odd_iff]
 have s:=modulus_cast m
 have t:=V_odd m h
 omega
def residues{N s:ℕ} (x:Tuple N s):Vec:=
 fun i=>if hi:i< s then((x ⟨i,hi⟩).val:ℤ) else 0
lemma residues_sum{N s:ℕ} [NeZero N] (x:Tuple N s):
  ((∑i∈range s,(residues x i)^2:ℤ):ZMod N)=sq x:=by
 rw[Int.cast_sum,←Fin.sum_univ_eq_sum_range]
 unfold sq
 apply sCg rfl
 intro i _
 simp[residues,i.isLt]
def target(m:ℕ) (A:ℤ):ZMod (modulus m):=-(d m:ZMod (modulus m))*A
lemma coefficientUnit(m:ℕ):
  (d m:ZMod (modulus m))*(d m:ZMod (modulus m))=1:=by
 obtain⟨a,h⟩:=unitLaw m
 have h0:(V m:ZMod (modulus m))=0:=by
  rw[←modulus_cast m,Int.cast_natCast,ZMod.natCast_self]
 have e:=cgA (fun v:ℤ=>(v:ZMod (modulus m))) h
 simpa only[Int.cast_mul,Int.cast_add,Int.cast_one,h0,zero_mul,add_zero] using e
lemma columnCongruence{m s:ℕ} {A:ℤ} {x:Tuple (modulus m) s}
  (mem:x∈sols s (target m A)):
  A%V m=(-d m*(∑i∈range s,(residues x i)^2))%V m:=by
 have he:sq x=target m A:=(mFi.mp mem).2
 have e:(A:ZMod (modulus m))=
   ((-d m*(∑i∈range s,(residues x i)^2):ℤ):ZMod (modulus m)):=by
  rw[Int.cast_mul,Int.cast_neg,residues_sum x,he,target]
  linear_combination -(A:ZMod (modulus m))*coefficientUnit m
 have q:=(ZMod.intCast_eq_intCast_iff' _ _ _).mp e
 rwa [modulus_cast] at q
end Chs
namespace Chs
open Finset St
def siteOf:Pos->Site
 | .inl i=>⟨i+1,false,true⟩
 | .inr (.inl i)=>⟨i+1,false,false⟩
 | .inr (.inr i)=>⟨i+2,true,decide (i%2=0)⟩
def frame(x:Vec):Vec:=fun i=>x (i-1)
def sideAt(m:ℕ) (R:ℤ) (v:Vec) (p:Pos):ℤ:=
 (pStk m (X m R v) p).side
def coefAt(p:Pos):=(siteOf p).coeff
variable{m:ℕ} {p q:Pos} {x v:Vec}
lemma siteValid(hp:p∈locs m):(siteOf p).Valid m:=by
 rcases p with i | i | i<;>simp[locs,siteOf,Site.Valid] at hp ⊢<;>omega
lemma siteInj:Function.Injective siteOf:=by
 intro p q e
 rcases p with i | i | i<;>rcases q with j | j | j<;>simp[siteOf] at e ⊢<;>first | exact e | exact e.1
lemma framed(ok:St.Valid m x):Frame m (frame x):=by
 intro i hi he
 exact(ok.lengths (i-1) (by omega)).1
lemma siteMatches(ok:St.Valid m x) (hp:p∈locs m):
  (siteOf p).len m (frame x)=(pStk m x p).side:=by
 rcases p with i | i | i
 ·simp[siteOf,Site.len,Site.side,frame,pStk,leftStack]
 ·simp[siteOf,Site.len,Site.side,frame,pStk,rightStack,Z]
 ·simp only[locs,dsRin,mRg] at hp
  have hi:i+1< m:=by omega
  have hp:=V_pos m
  have ha:=ok.band i (by omega)
  have hb:=ok.band (i+1) hi
  change (Site.mk (i+2) true (decide (i%2=0))).len m (frame x)=G m x i
  rw[G,Δ,if_pos hi]
  by_cases he:i%2=0
  ·rw[if_pos he] at ha
   rw[if_neg (show(i+1)%2≠0 by omega)] at hb
   rw[abs_of_nonneg (by omega)]
   simp[Site.len,Site.side,frame,he]
  ·rw[if_neg he] at ha
   rw[if_pos (show(i+1)%2=0 by omega)] at hb
   rw[abs_of_neg (by omega)]
   simp[Site.len,Site.side,frame,he]
lemma siteFits(ok:St.Valid m x) (hp:p∈locs m):
  Site.Fits m (frame x) (siteOf p):=by
 have bd:=ok.position _ hp
 unfold Site.Fits
 rw[siteMatches ok hp]
 exact⟨bd.1,bd.2.1⟩
lemma mainCong(m:ℕ) (R:ℤ) (v:Vec) (i:ℕ):
  Cong (V m) (X m R v i) (d (i+1)*R):=by
 exact⟨lift m R v i,by rw[X_lift,base,mul_comm R]⟩
lemma congruent(size:2<=m) (R:ℤ) (hv:Alw m v) (hp:p∈locs m):
  Cong (V m) (sideAt m R v p) (coefAt p*R):=by
 unfold sideAt coefAt
 rw[←siteMatches (X_valid size R hv) hp]
 rcases p with i | i | i
 ·simpa[siteOf,Site.len,Site.side,frame,Site.coeff,Site.amp] using mainCong m R v i
 ·obtain⟨a,ha⟩:=mainCong m R v i
  refine⟨8-a,?_⟩
  simp[siteOf,Site.len,Site.side,frame,Site.coeff,Site.amp]
  linarith
 ·obtain⟨a,ha⟩:=mainCong m R v i
  obtain⟨b,hb⟩:=mainCong m R v (i+1)
  by_cases he:i%2=0
  ·refine⟨b-a,?_⟩
   simp[siteOf,Site.len,Site.side,frame,Site.coeff,Site.amp,he]
   linarith
  ·refine⟨a-b,?_⟩
   simp[siteOf,Site.len,Site.side,frame,Site.coeff,Site.amp,he]
   linarith
lemma singlePhysical(hp:p∈locs m):gc (V m) (coefAt p)^2<=15*V m:=
 (siteValid hp).single
lemma pairPhysical{M c e:ℤ}
  (size:2<=m) (even:m%2=0) (R:ℤ) (hv:Alw m v)
  (hp:p∈locs m) (hq:q∈locs m) (ne:p≠q)
  (cp:0< c) (ep:0< e) (cu:c<=M) (eu:e<=M)
  (close:3*|c*sideAt m R v p-e*sideAt m R v q|<=V m):
  gc (V m) (c*coefAt p-e*coefAt q)^6<=envelope (limit M)*V m^5:=by
 have ok:=X_valid size R hv
 exact Site.pair (siteValid hp) (siteValid hq) (framed ok) even (siteInj.ne ne)
  cp ep cu eu (siteFits ok hp) (siteFits ok hq)
  (by rw[siteMatches ok hp,siteMatches ok hq];exact close)
end Chs
namespace Chs
open Finset St
def Spread(P:ℤ->Prop) (D:ℕ):Prop:=
 ∀a b,P a->P b->a-b<=(D:ℤ)
lemma Spread.translate{P:ℤ->Prop} {D:ℕ} (h:Spread P D) (k:ℤ):
  Spread (fun z=>P (z-k)) D:=by
 intro a b ha hb
 have:=h _ _ ha hb
 omega
lemma existsWindow{m:ℕ} (b:ℤ) {P:ℤ->Prop} {D:ℕ} (h:Spread P D)
  (S:Fs (ZMod (modulus m)))
  (witness:∀x∈S,∃z,P z∧Cong (V m) z (b*(x.val:ℤ))):
  S.card<=D+Int.gcd (V m) b:=by
 classical
 let f:=fun x:ZMod (modulus m)=>
  if hx:x∈S then(witness x hx).choose else 0
 have hw(x) (hx:x∈S):P (f x)∧Cong (V m) (f x) (b*(x.val:ℤ)):=by
  simp only[f,dif_pos hx]
  exact(witness x hx).choose_spec
 have c:=window b D S f (fun x hx=>by rw[modulus_cast];exact(hw x hx).2)
  (fun x hx y hy=>h _ _ (hw x hx).1 (hw y hy).1)
 rwa [modulus_cast] at c
lemma gcScalar{m:ℕ} {p:Pos} {c M:ℤ} (hp:p∈locs m)
  (cp:0< c) (cu:c<=M):
  gc (V m) (c*coefAt p)^2<=M^2*(15*V m):=by
 have up:=gc_abs (n:=V m) cp.ne'
 rw[abs_of_pos cp] at up
 have mp:=cp.trans_le cu
 calc
  _<=(M*gc (V m) (coefAt p))^2:=plL (gc_nn _ _)
   ((gc_product (V_pos m)).trans (mlR (up.trans cu) (gc_nn _ _))) 2
  _=M^2*gc (V m) (coefAt p)^2:=by ring
  _<=_:=mlL (singlePhysical hp) (snn M)
structure Caps(m:ℕ) (M:ℤ) (g h:ℕ):Prop where
 scalar:M^2*(15*V m)<=(g:ℤ)^2
 pair:envelope (limit M)*V m^5<=(h:ℤ)^6
lemma gcCap{n b:ℤ} {g k:ℕ} (hk:k≠0) (q:gc n b^k<=(g:ℤ)^k):
  Int.gcd n b<=g:=by
 by_contra! no
 have lt:(g:ℤ)< gc n b:=by unfold gc;exact_mod_cast no
 exact q.not_gt (pow_lt_pow_left₀ lt (inn _) hk)
end Chs
namespace Chs
open Finset St
open scoped Classical
noncomputable section
abbrev Res(m:ℕ):=ZMod (modulus m)
def near(m:ℕ) (p:Pos) (c:ℤ) (P:ℤ->Prop):Fs (Res m):=
 univ.filter fun r=>∃v,Alw m v∧P (c*sideAt m r.val v p)
def same(m:ℕ) (p q:Pos) (c e:ℤ) (P:ℤ->Prop):Fs (Res m):=
 univ.filter fun r=>∃v,Alw m v∧P (c*sideAt m r.val v p-e*sideAt m r.val v q)
def cross(m:ℕ) (p q:Pos) (c e:ℤ) (P:ℤ->Prop):Fs (Res m×Res m):=
 univ.filter fun r=>∃v u,Alw m v∧Alw m u∧
  P (c*sideAt m r.1.val v p-e*sideAt m r.2.val u q)
variable{m s D g h:ℕ} {M c e:ℤ} {p q:Pos} {P:ℤ->Prop}
lemma nearCount(size:2<=m) (cap:Caps m M g h) (hp:p∈locs m)
  (cp:0< c) (cu:c<=M) (sp:Spread P D):
  (near m p c P).card<=D+g:=by
 have small:=gcCap (by decide:2≠0) ((gcScalar hp cp cu).trans cap.scalar)
 refine ltr (existsWindow (c*coefAt p) sp _ ?_) (Nat.add_le_add_left small D)
 intro x hx
 obtain⟨v,hv,a⟩:=(mFi.mp hx).2
 exact⟨_,a,by rw[mul_assoc];exact(congruent size _ hv hp).mul c⟩
lemma sameCount(size:2<=m) (even:m%2=0) (cap:Caps m M g h)
  (hp:p∈locs m) (hq:q∈locs m) (ne:p≠q)
  (cp:0< c) (ep:0< e) (cu:c<=M) (eu:e<=M)
  (sp:Spread P D) (cl:∀a,P a->3*|a|<=V m):
  (same m p q c e P).card<=D+h:=by
 by_cases non:(same m p q c e P).Nonempty
 ·obtain⟨r,hr⟩:=non
  obtain⟨v,hv,a⟩:=(mFi.mp hr).2
  have bound:=pairPhysical size even r.val hv hp hq ne cp ep cu eu (cl _ a)
  have small:=gcCap (by decide:6≠0) (bound.trans cap.pair)
  refine ltr (existsWindow (c*coefAt p-e*coefAt q) sp _ ?_) (Nat.add_le_add_left small D)
  intro x hx
  obtain⟨u,hu,b⟩:=(mFi.mp hx).2
  refine⟨_,b,?_⟩
  rw[sub_mul,mul_assoc,mul_assoc]
  exact((congruent size _ hu hp).mul c).sub ((congruent size _ hu hq).mul e)
 ·simp[nEm.mp non]
lemma crossCount(size:2<=m) (cap:Caps m M g h)
  (hp:p∈locs m) (hq:q∈locs m) (e:ℤ)
  (cp:0< c) (cu:c<=M) (sp:Spread P D) (r:Res m):
  (row (cross m p q c e P) r).card<=D+g:=by
 have small:=gcCap (by decide:2≠0) ((gcScalar hp cp cu).trans cap.scalar)
 let k:=e*(coefAt q*(r.val:ℤ))
 refine ltr (existsWindow (c*coefAt p) (sp.translate k) _ ?_) (Nat.add_le_add_left small D)
 intro x hx
 obtain⟨v,u,hv,hu,a⟩:=(mFi.mp (mFi.mp hx).2).2
 let t:=c*sideAt m x.val v p-e*sideAt m r.val u q
 have b:P t:=a
 have d:=((congruent size x.val hv hp).mul c).sub ((congruent size r.val hu hq).mul e)
 obtain⟨j,hj⟩:=d
 refine⟨t+k,by simpa only[add_sub_cancel_right] using b,j,?_⟩
 unfold t k
 linarith
end
end Chs
namespace St
open Finset
open Pt (Rect Test mass Tiling byCuts)
def near(D g z:ℤ):=g*((2*z+g*D)/(2*g*D))
lemma near_error{D g:ℤ} (hD:0< D) (hg:0< g) (z:ℤ):
  -(g*D)<2*(D*near D g z-z)∧2*(D*near D g z-z)<=g*D:=by
 have hp:0<2*g*D:=by positivity
 have hb:=ien (2*z+g*D) hp.ne'
 have hc:=ielt (2*z+g*D) hp
 have he:=ied (2*z+g*D) (2*g*D)
 unfold near
 constructor<;>linarith only[he,hb,hc]
lemma near_div(D g z:ℤ):g∣near D g z:=⟨_,rfl⟩
lemma near_exact{D g t z:ℤ} (hD:0< D) (hg:0< g) (ht:g∣t)
  (hz:|2*(D*t-z)|< g*D):near D g z=t:=by
 have he:=near_error hD hg z
 have hh:=abs_lt.mp hz
 obtain⟨j,hj⟩:=dvd_sub (near_div D g z) ht
 have hp:=mps hg hD
 have hlo:-1< j:=by
  apply lt_of_mul_lt_mul_right _ hp.le
  have hc:=cgA (fun u=>D*u) hj
  linarith only[hc,he.1,hh.2]
 have hhi:j<1:=by
  apply lt_of_mul_lt_mul_right _ hp.le
  have hc:=cgA (fun u=>D*u) hj
  linarith only[hc,he.2,hh.1]
 rw[show j=0 by omega,mul_zero] at hj
 omega
lemma near_length{D g:ℤ} (hD:0< D) (hg:0< g) (w l x y:ℤ)
  (he:y-x=l):
  |D*(near D g (w*y)-near D g (w*x))-w*l|< g*D:=by
 have h1:=near_error hD hg (w*x)
 have h2:=near_error hD hg (w*y)
 rw[←he,abs_lt]
 constructor<;>linarith only[h1.1,h1.2,h2.1,h2.2]
def target(D w H:ℤ):=(2*(D*H)+w)/(2*w)
lemma target_error{D w H:ℤ} (hw:0< w):
  |2*(D*H-w*target D w H)|<=w:=by
 have he:=near_error hw (by decide:(0:ℤ)<1) (D*H)
 simp only[near,one_mul,mul_one] at he
 unfold target
 rw[abs_le]
 omega
def gx(w:ℤ):=if w%2=0 then(2:ℤ) else 1
def gy(w:ℤ):=3-gx w
lemma mesh(w:ℤ):
  1<=gx w∧gx w<=2∧1<=gy w∧gy w<=2∧gx w+gy w=3∧(gx w=2∨gy w=2):=by
 unfold gy gx
 split<;>omega
structure Target(D w H:ℤ):Prop where
 width:0< w
 smaller:w< D
 height:0< H
 even:w%2=0∨H%2=0
def rounded(D w:ℤ) (r:Rect):Rect:=
 ⟨near D (gx w) (w*r.l),near D (gx w) (w*r.r),
  near D (gy w) (w*r.b),near D (gy w) (w*r.t)⟩
def NearSquare(D w L l:ℤ) (r:Rect):Prop:=
 L< r.r-r.l∧L< r.t-r.b∧|(r.r-r.l)-(r.t-r.b)|<=2∧
 ((r.r-r.l)%2=0∨(r.t-r.b)%2=0)∧
 |D*(r.r-r.l)-w*l|<2*D∧|D*(r.t-r.b)-w*l|<2*D
namespace Target
variable{D w H:ℤ}
lemma den(h:Target D w H):0< D:=lt_trans h.width h.smaller
lemma endpoints(h:Target D w H):
  rounded D w ⟨0,D,0,target D w H⟩=⟨0,w,0,H⟩:=by
 obtain⟨h1,h2,h3,h4,_,_⟩:=mesh w
 have hx:gx w∣w:=by
  unfold gx
  split
  ·omega
  ·exact one_dvd _
 have hy:gy w∣H:=by
  have he:=h.even
  unfold gy gx
  split
  ·exact one_dvd _
  ·change 2∣H
   omega
 have x0:near D (gx w) (w*0)=0:=by
  apply near_exact h.den (by omega) (dvd_zero _)
  simp only[mul_zero,sub_zero,abs_zero]
  exact mps (by omega) h.den
 have y0:near D (gy w) (w*0)=0:=by
  apply near_exact h.den (by omega) (dvd_zero _)
  simp only[mul_zero,sub_zero,abs_zero]
  exact mps (by omega) h.den
 have xe:near D (gx w) (w*D)=w:=by
  apply near_exact h.den (by omega) hx
  rw[mul_comm D w,sub_self,mul_zero,abs_zero]
  exact mps (by omega) h.den
 have ye:near D (gy w) (w*target D w H)=H:=by
  apply near_exact h.den (by omega) hy
  have hl:=mlR h3 h.den.le
  rw[one_mul] at hl
  exact ltt (target_error h.width) (tlt h.smaller hl)
 simp only[rounded,x0,y0,xe,ye]
lemma square(h:Target D w H) {L l:ℤ} (r:Rect)
  (hx:r.r-r.l=l) (hy:r.t-r.b=l) (hb:D*(L+2)<=w*l):
  NearSquare D w L l (rounded D w r):=by
 obtain⟨h1,h2,h3,h4,h5,h6⟩:=mesh w
 have hd:=h.den
 let u:=near D (gx w) (w*r.r)-near D (gx w) (w*r.l)
 let v:=near D (gy w) (w*r.t)-near D (gy w) (w*r.b)
 have eu:|D*u-w*l|< gx w*D:=near_length hd (by omega) w _ _ _ hx
 have ev:|D*v-w*l|< gy w*D:=near_length hd (by omega) w _ _ _ hy
 have hu:=tlt eu (mlR h2 hd.le)
 have hv:=tlt ev (mlR h4 hd.le)
 have ue:gx w∣u:=dvd_sub (near_div _ _ _) (near_div _ _ _)
 have ve:gy w∣v:=dvd_sub (near_div _ _ _) (near_div _ _ _)
 change L< u∧L< v∧|u-v|<=2∧(u%2=0∨v%2=0)∧
   |D*u-w*l|<2*D∧|D*v-w*l|<2*D
 refine⟨?_,?_,?_,?_,hu,hv⟩
 ·apply ltL _ hd.le
  linarith only[(abs_lt.mp hu).1,hb]
 ·apply ltL _ hd.le
  linarith only[(abs_lt.mp hv).1,hb]
 ·obtain⟨ul,ur⟩:=abs_lt.mp eu
  obtain⟨vl,vr⟩:=abs_lt.mp ev
  have he:=cgA (·*D) h5
  have lo:-3< u-v:=by
   apply ltL _ hd.le
   linarith only[he,ul,vr]
  have hi:u-v<3:=by
   apply ltL _ hd.le
   linarith only[he,ur,vl]
  rw[abs_le]
  omega
 ·rcases h6 with h6 | h6
  ·rw[h6] at ue
   omega
  ·rw[h6] at ve
   omega
lemma transfer(h:Target D w H) {ι:Type} (s:Fs ι) (r:ι->Rect) (l:ι->ℤ)
  {L:ℤ} (hL:0<=L)
  (hc:∀φ:Test,(∑i∈s,mass φ (r i))=mass φ ⟨0,D,0,target D w H⟩)
  (hr:∀i∈s,(r i).r-(r i).l=l i∧(r i).t-(r i).b=l i∧
   D*(L+2)<=w*l i):
  Tiling s (fun i=>rounded D w (r i)) ⟨0,w,0,H⟩∧
   ∀i∈s,NearSquare D w L (l i) (rounded D w (r i)):=by
 have he(i) (hi:i∈s):NearSquare D w L (l i) (rounded D w (r i)):=
  h.square _ (hr i hi).1 (hr i hi).2.1 (hr i hi).2.2
 refine⟨?_,he⟩
 apply byCuts _ _ _ ⟨h.width,h.height⟩
 ·intro i hi
  have hu:=(he i hi).1
  have hv:=(he i hi).2.1
  unfold Rect.Proper
  omega
 ·intro φ
  rw[←h.endpoints]
  exact hc (fun x y=>φ (near D (gx w) (w*x)) (near D (gy w) (w*y)))
end Target
end St
namespace St
open Finset
open Pt (Rect Tiling)
def lenAt(m:ℕ) (R:Vec) (v:ℕ->Vec) (c:CId):=
 (pStk m (X m (R c.1) (v c.1)) c.2.1).side
def scaledRect(m:ℕ) (w:ℤ) (R:Vec) (v:ℕ->Vec) (c:CId):=
 rounded (8*V m) w (cBox m R v c)
def origin(c:CId):ℕ×Pos:=(c.1,c.2.1)
def copy(c:CId):ℕ:=c.2.2
lemma origin_inj{c c':CId} (h1:origin c=origin c') (h2:copy c=copy c'):
  c=c':=by
 rcases c with⟨j,p,k⟩
 rcases c' with⟨j',p',k'⟩
 simp only[origin,Prod.mk.injEq] at h1
 change k=k' at h2
 obtain⟨rfl,rfl⟩:=h1
 rw[h2]
lemma raw_square{m s:ℕ} {R:Vec} {v:ℕ->Vec}
  (h:∀j< s,Valid m (X m (R j) (v j)))
  (c:CId) (hc:c∈cSet m s R v):
  let r:=cBox m R v c
  let l:=lenAt m R v c
  r.r-r.l=l∧r.t-r.b=l∧V m<=l∧l<=7*V m∧copy c<112:=by
 obtain⟨hj,hc'⟩:=mSi.mp hc
 obtain⟨hp,hk⟩:=mSi.mp hc'
 let st:=pStk m (X m (R c.1) (v c.1)) c.2.1
 have hb:Stack.OK m st:=(h c.1 (mRg.mp hj)).position _ hp
 have he:=st.square c.2.2
 have hk':c.2.2< st.count.toNat:=mRg.mp hk
 change (st.cell c.2.2).r-(st.cell c.2.2).l=st.side∧
  (floorH m R v c.1+(st.cell c.2.2).t)-(floorH m R v c.1+(st.cell c.2.2).b)=
   st.side∧V m<=st.side∧st.side<=7*V m∧c.2.2<112
 unfold Stack.OK at hb
 omega
lemma scaled_column{m s:ℕ} (hm:10000000000000<=m) (he:m%2=0) (hs:1<=s)
  (R:Vec) {w h L:ℤ} (hL:0<=L) (hw:8*(L+2)<=w) (hD:w<8*V m)
  (hh:0< h) (hp:w%2=0∨h%2=0)
  (ha:145*(s:ℤ)*m*V m<=target (8*V m) w h)
  (hb:target (8*V m) w h<=160*(s:ℤ)*m*V m)
  (hr:target (8*V m) w h%V m=(-d m*(∑i∈range s,R i^2))%V m):
  ∃v:ℕ->Vec,(∀j< s,Alw m (v j))∧
   (cSet m s R v).card=s*(8*(14*m+1))∧
   Tiling (cSet m s R v) (scaledRect m w R v) ⟨0,w,0,h⟩∧
   ∀c∈cSet m s R v,V m<=lenAt m R v c∧
    lenAt m R v c<=7*V m∧copy c<112∧
    NearSquare (8*V m) w L (lenAt m R v c) (scaledRect m w R v c):=by
 obtain⟨v,hv,ht,hc,_⟩:=column hm he hs R _ ha hb hr
 have hvalid(j) (hj:j< s):Valid m (X m (R j) (v j)):=
  X_valid (by omega) _ (hv j hj).1
 have htar:Target (8*V m) w h:=⟨by omega,hD,hh,hp⟩
 have hsize(c) (hmem:c∈cSet m s R v):
   (cBox m R v c).r-(cBox m R v c).l=lenAt m R v c∧
   (cBox m R v c).t-(cBox m R v c).b=lenAt m R v c∧
   8*V m*(L+2)<=w*lenAt m R v c:=by
  obtain⟨h1,h2,h3,_,_⟩:=raw_square hvalid c hmem
  refine⟨h1,h2,?_⟩
  have hs:=mll hw h3 (V_pos m).le htar.width.le
  linarith only[hs]
 obtain⟨hboard,hnear⟩:=htar.transfer _ _ _ hL (column_mass hvalid ht) hsize
 refine⟨v,fun j hj=>(hv j hj).1,hc,hboard,?_⟩
 intro c hmem
 obtain⟨_,_,h3,h4,h5⟩:=raw_square hvalid c hmem
 exact⟨h3,h4,h5,hnear c hmem⟩
end St
namespace St
open Finset
def shifts(i:ℕ):Zs:=if i%2=0 then{1,2,3} else{5,6}
def rawWidth(m:ℕ) (R:ℤ) (i:ℕ) (u:ℤ):=(R*base i)%V m+u*V m
def options(m:ℕ) (R:ℤ):Pos->Zs
 | .inl i=>(shifts i).image (rawWidth m R i)
 | .inr (.inl i)=>(shifts i).image (fun u=>8*V m-rawWidth m R i u)
 | .inr (.inr i)=>(shifts i×ˢshifts (i+1)).image
   (fun z=>|rawWidth m R (i+1) z.2-rawWidth m R i z.1|)
lemma shift_card(i:ℕ):(shifts i).card<=3:=by
 unfold shifts
 split<;>decide
lemma Alw.mem{m:ℕ} {v:Vec} (h:Alw m v) (i:ℕ) (hi:i< m):
  v i∈shifts i:=by
 have hv:=h i hi
 unfold shifts
 split_ifs at hv ⊢<;>simp only[mIn,mSn]<;>omega
lemma options_card(m:ℕ) (R:ℤ) (p:Pos):(options m R p).card<=9:=by
 rcases p with i | i | i
 ·rw[options]
  exact ltr cIm (ltr (shift_card i) (by decide))
 ·rw[options]
  exact ltr cIm (ltr (shift_card i) (by decide))
 ·rw[options]
  apply ltr cIm
  rw[cPr]
  exact nml (shift_card i) (shift_card (i+1))
lemma option_actual{m:ℕ} {v:Vec} (hv:Alw m v) (R:ℤ)
  (p:Pos) (hp:p∈locs m):
  (pStk m (X m R v) p).side∈options m R p:=by
 rcases p with i | i | i
 ·simp only[locs,dsLin,mRg] at hp
  rw[options]
  exact mIm.mpr ⟨v i,hv.mem i hp,rfl⟩
 ·simp only[locs,dsRin,dsLin,mRg] at hp
  rw[options]
  exact mIm.mpr ⟨v i,hv.mem i hp,rfl⟩
 ·simp only[locs,dsRin,mRg] at hp
  rw[options]
  refine mIm.mpr ⟨(v i,v (i+1)),mPr.mpr
   ⟨hv.mem i (by omega),hv.mem (i+1) (by omega)⟩,?_⟩
  simp only[pStk,gapStack,G,Δ,if_pos (show i+1< m by omega)]
  rfl
abbrev OptionId:=Σ _:ℕ×Pos,ℤ
def alternatives(m s:ℕ) (R:Vec):Fs OptionId:=
 (range s×ˢlocs m).sigma (fun p=>options m (R p.1) p.2)
lemma table_size{m:ℕ} (hm:0< m) (s:ℕ) (R:Vec):
  (alternatives m s R).card<=27*s*m:=by
 rw[alternatives,card_sigma]
 have h:=sLe (s:=range s×ˢlocs m)
  (fun p _=>options_card m (R p.1) p.2)
 rw[sCt,cPr,cRg,positions_card hm,smul_eq_mul] at h
 apply ltr h
 calc
  _<=s*(3*m)*9:=nmR _ (nmL _ (Nat.sub_le _ _))
  _=_:=by ring
lemma table_member{m s:ℕ} {R:Vec} {v:ℕ->Vec}
  (h:∀j< s,Alw m (v j)) (c:CId) (hc:c∈cSet m s R v):
  (⟨origin c,lenAt m R v c⟩:OptionId)∈alternatives m s R:=by
 obtain⟨hj,hc'⟩:=mSi.mp hc
 have hp:=(mSi.mp hc').1
 exact mSi.mpr ⟨mPr.mpr ⟨hj,hp⟩,option_actual
  (h c.1 (mRg.mp hj)) (R c.1) c.2.1 hp⟩
end St
namespace St
open Finset
structure Mark where
 a:ℤ
 b:ℤ
 deriving DecidableEq
def mark(m:ℕ) (w l:ℤ) (c:Rate):Mark:=
 ⟨c.p*w*l,c.q*(8*V m)⟩
def Approx(M:Mark) (z:ℤ):=0< M.b∧|M.b*z-M.a|<8*M.b
def Apart(M N:Mark):=200*M.b*N.b< |M.a*N.b-N.a*M.b|
def Same(M N:Mark):=M.a*N.b=N.a*M.b
private lemma errors{M N:Mark} {z t:ℤ} (hz:Approx M z) (ht:Approx N t):
  |M.b*N.b*(z-t)-(M.a*N.b-N.a*M.b)|<16*(M.b*N.b):=by
 obtain⟨hl,hu⟩:=abs_lt.mp hz.2
 obtain⟨kl,ku⟩:=abs_lt.mp ht.2
 rw[abs_lt]
 constructor
 ·linarith only[mtR hl ht.1,mtR ku hz.1]
 ·linarith only[mtR hu ht.1,mtR kl hz.1]
lemma actual_far{M N:Mark} {z t:ℤ} (hz:Approx M z) (ht:Approx N t)
  (h:Apart M N):184< |z-t|:=by
 have he:=abs_lt.mp (errors hz ht)
 have hp:=mps hz.1 ht.1
 by_contra hf
 obtain⟨hl,hu⟩:=abs_le.mp (not_lt.mp hf)
 unfold Apart at h
 rcases lt_abs.mp h with h | h
 ·linarith only[h,he.1,mlL hu hp.le]
 ·linarith only[h,he.2,mlL hl hp.le]
lemma actual_close{M N:Mark} {z t:ℤ} (hz:Approx M z) (ht:Approx N t)
  (h:Same M N):|z-t|<16:=by
 have he:=errors hz ht
 have hp:=mps hz.1 ht.1
 rw[show M.a*N.b=N.a*M.b from h,sub_self,sub_zero,abs_mul,abs_of_pos hp,
  mul_comm (16:ℤ)] at he
 exact ltL he hp.le
lemma mark_bounds{K w l z:ℤ} {c:Rate} {m:ℕ} (hw:0< w)
  (hc:c.OK K) (hl:V m<=l) (hu:l<=7*V m) (hz:0< z)
  (ha:Approx (mark m w l c) z):
  w<8*K*(z+8)∧8*(z-8)<7*w:=by
 obtain⟨p,pq,q⟩:=hc
 have hv:=V_pos m
 have hq:0< c.q:=by omega
 have he:=ha.2
 simp only[mark] at he
 obtain⟨he1,he2⟩:=abs_lt.mp he
 constructor
 ·have hx:1*w*V m<=c.p*w*l:=mll
   (mlR p hw.le) hl hv.le
   (mnn (by omega) hw.le)
  have hk:=mlR q (show 0<=(z+8)*V m from
   mnn (by omega) hv.le)
  apply lt_of_mul_lt_mul_right _ hv.le
  linarith only[he1,hx,hk]
 ·have hx:c.p*w*l<=c.q*w*(7*V m):=mll
   (mlR pq.le hw.le) hu (by omega)
   (mnn hq.le hw.le)
  apply lt_of_mul_lt_mul_right _ (mps hq hv).le
  linarith only[he2,hx]
lemma same_position_apart{K w l:ℤ} {m:ℕ} {c c':Rate}
  (hw:1600*K*K< w) (hl:V m<=l) (hc:c.OK K) (hc':c'.OK K)
  (hne:c.p*c'.q≠c'.p*c.q):Apart (mark m w l c) (mark m w l c'):=by
 obtain⟨h1,h2,h3⟩:=hc
 obtain⟨h4,h5,h6⟩:=hc'
 have hv:=V_pos m
 have hw':0< w:=ltt (by nlinarith[snn K]) hw
 have hprod:c.q*c'.q<=K*K:=mll h3 h6 (by omega) (by omega)
 have hl':1600*(c.q*c'.q)*V m< w*l:=by
  have h:=mtR hw hv
  have h':=mlR hprod hv.le
  linarith only[h,h',mlL hl hw'.le]
 have habs:1<=|c.p*c'.q-c'.p*c.q|:=by rw[le_abs];omega
 have hwv:0< w*l*(8*V m):=mps (mps hw' (by omega)) (by omega)
 have he:=mlR habs hwv.le
 simp only[Apart,mark]
 rw[show c.p*w*l*(c'.q*(8*V m))-c'.p*w*l*(c.q*(8*V m))=
   (c.p*c'.q-c'.p*c.q)*(w*l*(8*V m)) by ring,
  abs_mul,abs_of_pos hwv]
 linarith only[he,mtR hl' (show 0<8*V m by omega)]
end St
namespace St
open Finset
def palSet(C:ℕ->St.Rates):=(range 112).biUnion C
def wholeTable(m s:ℕ) (R:Vec) (w:ℤ) (C:ℕ->St.Rates):=
 (alternatives m s R×ˢpalSet C).image (fun a=>mark m w a.1.2 a.2)
def selected(m s:ℕ) (R:Vec) (v:ℕ->Vec) (w:ℤ) (C:ℕ->St.Rates):=
 (cSet m s R v).biUnion
  (fun c=>(C (copy c)).image (mark m w (lenAt m R v c)))
def valueAt(m:ℕ) (R:Vec) (v:ℕ->Vec) (p:ℕ×Pos):=
 (pStk m (X m (R p.1) (v p.1)) p.2).side
def Guarded(m s:ℕ) (R:Vec) (w:ℤ) (C:ℕ->St.Rates):Prop:=
 ∀v:ℕ->Vec,(∀j< s,Alw m (v j))->
  ∀p∈range s×ˢlocs m,∀q∈range s×ˢlocs m,p≠q->
  ∀a∈palSet C,∀b∈palSet C,
   Apart (mark m w (valueAt m R v p) a) (mark m w (valueAt m R v q) b)
lemma whole_size{m:ℕ} (hm:0< m) (s:ℕ) (R:Vec) (w:ℤ) (C:ℕ->St.Rates):
  (wholeTable m s R w C).card<=27*s*m*(palSet C).card:=by
 unfold wholeTable
 apply ltr cIm
 rw[cPr]
 exact nmR _ (table_size hm s R)
lemma origin_mem{m s:ℕ} {R:Vec} {v:ℕ->Vec}
  {c:CId} (hc:c∈cSet m s R v):
  origin c∈range s×ˢlocs m:=by
 obtain⟨hj,hc'⟩:=mSi.mp hc
 exact mPr.mpr ⟨hj,(mSi.mp hc').1⟩
lemma palette_mem{C:ℕ->St.Rates} {i:ℕ} {a:Rate}
  (hi:i<112) (ha:a∈C i):a∈palSet C:=
 mBU.mpr ⟨i,mRg.mpr hi,ha⟩
lemma selected_subset{m s:ℕ} {R:Vec} {v:ℕ->Vec} (w:ℤ) (C:ℕ->St.Rates)
  (hm:2<=m) (hv:∀j< s,Alw m (v j)):
  selected m s R v w C⊆wholeTable m s R w C:=by
 intro μ hμ
 obtain⟨c,hc,hμ'⟩:=mBU.mp hμ
 obtain⟨a,ha,rfl⟩:=mIm.mp hμ'
 have h(j:ℕ) (hj:j< s):=X_valid hm (R j) (hv j hj)
 have hi:=(raw_square h c hc).2.2.2.2
 exact mIm.mpr ⟨(⟨origin c,lenAt m R v c⟩,a),
  mPr.mpr ⟨table_member hv c hc,palette_mem hi ha⟩,rfl⟩
lemma Guarded.different{m s:ℕ} {R:Vec} {v:ℕ->Vec} {w K L:ℤ}
  {C:ℕ->St.Rates} (hg:Guarded m s R w C) (hm:2<=m)
  (ht:Tpl K L C) (hw:1600*K*K< w) (hv:∀j< s,Alw m (v j))
  {c c':CId} (hc:c∈cSet m s R v) (hc':c'∈cSet m s R v)
  (hne:c≠c') {a b:Rate} (ha:a∈C (copy c)) (hb:b∈C (copy c')):
  Apart (mark m w (lenAt m R v c) a) (mark m w (lenAt m R v c') b):=by
 have h(j:ℕ) (hj:j< s):=X_valid hm (R j) (hv j hj)
 obtain⟨_,_,hl,_,hi⟩:=raw_square h c hc
 have hi':=(raw_square h c' hc').2.2.2.2
 by_cases he:origin c=origin c'
 ·have hl':lenAt m R v c=lenAt m R v c':=cgA (valueAt m R v) he
  have hi'':copy c≠copy c':=fun h=>hne (origin_inj he h)
  rw[←hl']
  exact same_position_apart hw hl (ht.valid _ hi _ ha) (ht.valid _ hi' _ hb)
   (ht.apart _ hi _ hi' hi'' _ ha _ hb)
 ·exact hg v hv _ (origin_mem hc) _ (origin_mem hc') he
   _ (palette_mem hi ha) _ (palette_mem hi' hb)
lemma Guarded.separation{m s:ℕ} {R:Vec} {v:ℕ->Vec} {w K L:ℤ}
  {C:ℕ->St.Rates} (hg:Guarded m s R w C) (hm:2<=m)
  (ht:Tpl K L C) (hw:1600*K*K< w) (hv:∀j< s,Alw m (v j)):
  ∀M∈selected m s R v w C,∀N∈selected m s R v w C,Same M N∨Apart M N:=by
 intro M hM N hN
 obtain⟨c,hc,hm'⟩:=mBU.mp hM
 obtain⟨c',hc',hn'⟩:=mBU.mp hN
 obtain⟨a,ha,rfl⟩:=mIm.mp hm'
 obtain⟨b,hb,rfl⟩:=mIm.mp hn'
 by_cases he:c=c'
 ·subst c'
  have h(j:ℕ) (hj:j< s):=X_valid hm (R j) (hv j hj)
  obtain⟨_,_,hl,_,hi⟩:=raw_square h c hc
  by_cases eq:a.p*b.q=b.p*a.q
  ·left
   simp only[Same,mark]
   linear_combination (w*lenAt m R v c*(8*V m))*eq
  ·exact Or.inr (same_position_apart hw hl (ht.valid _ hi _ ha)
    (ht.valid _ hi _ hb) eq)
 ·exact Or.inr (hg.different hm ht hw hv hc hc' he ha hb)
structure Signature(A:Ns) (M:Fs Mark):Prop where
 described:∀i∈A,0< i∧∃μ∈M,Approx μ (i:ℤ)
 separated:∀μ∈M,∀ν∈M,Same μ ν∨Apart μ ν
lemma Signature.distances{A:Ns} {M:Fs Mark} (h:Signature A M):
  ∀i∈A,∀j∈A,|(i:ℤ)-j|<16∨184< |(i:ℤ)-j|:=by
 intro i hi j hj
 obtain⟨_,μ,hμ,ei⟩:=h.described i hi
 obtain⟨_,ν,hν,ej⟩:=h.described j hj
 rcases h.separated μ hμ ν hν with hs | hs
 ·exact Or.inl (actual_close ei ej hs)
 ·exact Or.inr (actual_far ei ej hs)
lemma Signature.thin{A:Ns} {M:Fs Mark} (h:Signature A M) (a:ℕ):
  (A∩Icc a (a+100)).card<=16:=by
 let W:=A∩Icc a (a+100)
 change W.card<=16
 by_cases he:W.Nonempty
 ·let b:=W.min' he
  have hb:b∈W:=min'_mem W he
  have sub:W⊆Icc b (b+15):=by
   intro i hi
   obtain⟨hi',hi''⟩:=mem_inter.mp hi
   obtain⟨hb',hb''⟩:=mem_inter.mp hb
   have h1:=mIc.mp hi''
   have h2:=mIc.mp hb''
   have h3:b<=i:=min'_le W _ hi
   have h4:=h.distances i hi' b hb'
   rw[abs_of_nonneg (by omega:0<=(i:ℤ)-b)] at h4
   exact mIc.mpr ⟨h3,by omega⟩
  have hh:=cLc sub
  rw[Nat.card_Icc] at hh
  omega
 ·rw[nEm.mp he,card_empty]
  omega
end St
namespace Chs
open Finset St
structure Width(m:ℕ) (K w:ℤ) (D:ℕ):Prop where
 pos:0< w
 large:4800*K^2<=w
 wide:3200*K^2*V m<=(D:ℤ)*w
def clash(m:ℕ) (K w z:ℤ):Prop:=|z| *w<=200*K^2*(8*V m)
def hits(m:ℕ) (w:ℤ) (c:Rate) (μ:Mark) (l:ℤ):Prop:=
 ¬ Apart (mark m w l c) μ
variable{m D:ℕ} {K L w l t:ℤ} {a b:Rate} {μ:Mark} {C:ℕ->St.Rates}
lemma paletteOK(ht:Tpl K L C) (ha:a∈palSet C):a.OK K:=by
 obtain⟨i,hi,ha⟩:=mBU.mp ha
 exact ht.valid i (mRg.mp hi) _ ha
lemma productOK(ha:a.OK K) (hb:b.OK K):0< a.p*b.q∧a.p*b.q<=K^2:=by
 obtain⟨p,pq,q⟩:=ha
 obtain⟨r,rs,s⟩:=hb
 exact⟨mps (by omega) (by omega),by rw[pow_two];exact mll (by omega) s (by omega) (by omega)⟩
lemma clashOfNear(hw:0< w) (ha:a.OK K) (hb:b.OK K)
  (near:¬ Apart (mark m w l a) (mark m w t b)):
  clash m K w (a.p*b.q*l-b.p*a.q*t):=by
 obtain⟨h1,h2,h3⟩:=ha
 obtain⟨h4,h5,h6⟩:=hb
 have hv:=V_pos m
 have hv':0<8*V m:=by omega
 have hprod:a.q*b.q<=K*K:=mll h3 h6 (by omega) (by omega)
 simp only[Apart,mark,not_lt] at near
 rw[show a.p*w*l*(b.q*(8*V m))-b.p*w*t*(a.q*(8*V m))=
   (a.p*b.q*l-b.p*a.q*t)*(w*(8*V m)) by ring,
   abs_mul,abs_of_pos (mps hw hv')] at near
 unfold clash
 apply leR _ hv'
 linarith only[near,mlR hprod (snn (8*V m))]
lemma Width.spread(hw:Width m K w D):Spread (clash m K w) D:=by
 intro x y hx hy
 unfold clash at hx hy
 apply leR _ hw.pos
 linarith only[hx,hy,hw.wide,
  mlR (le_abs_self x) hw.pos.le,
  mlR (neg_le_abs y) hw.pos.le]
lemma Width.close(hw:Width m K w D) (z:ℤ) (hz:clash m K w z):
  3*|z|<=V m:=by
 unfold clash at hz
 apply leR _ hw.pos
 linarith only[hz,mlR hw.large (V_pos m).le]
lemma Width.oldSpread(hw:Width m K w D) (ha:a.OK K) (hμ:0< μ.b):
  Spread (hits m w a μ) D:=by
 intro x y hx hy
 obtain⟨pa,pq,qa⟩:=ha
 simp only[hits,Apart,mark,not_lt] at hx hy
 have x1:=(abs_le.mp hx).2
 have y1:=(abs_le.mp hy).1
 have kp:1<=K:=by omega
 have le:a.q<=K^2:=by
  rw[pow_two]
  exact qa.trans (by simpa only[one_mul] using mlR kp (by omega:0<=K))
 have q:=mlR le (mps (V_pos m) hμ).le
 have d:=mlR hw.wide hμ.le
 have u:=mlR pa
  (mnn (mnn (inn D) hw.pos.le) hμ.le)
 have hp:0< a.p*w*μ.b:=mps (mps (by omega) hw.pos) hμ
 apply leR _ hp
 linarith only[x1,y1,q,d,u]
end Chs
namespace Chs
open St
def overhead(K:ℤ):ℤ:=1+15*K^4+envelope (limit (K^2))
structure Room(m:ℕ) (K w B:ℤ):Prop where
 scale:1<=B
 width:3200*K^2*B<=w
 modulus:overhead K*B^6<=V m
variable{m:ℕ} {K w B:ℤ}
lemma overheadBounds(K:ℤ):
  1<=overhead K∧15*K^4<=overhead K∧envelope (limit (K^2))<=overhead K:=by
 have e:0<=envelope (limit (K^2)):=by
  unfold envelope
  exact add_nonneg (add_nonneg (snn _) (by positivity)) (by positivity)
 have k:0<=K^4:=by positivity
 unfold overhead
 constructor
 ·linarith
 constructor<;>linarith
lemma Room.minor(h:Room m K w B):
  B<=V m∧15*K^4*B^2<=V m∧envelope (limit (K^2))*B^6<=V m:=by
 have u:=overheadBounds K
 have b:0< B:=by have:=h.scale;omega
 have z:=pnn b.le 6
 refine⟨?_,?_,(mlR u.2.2 z).trans h.modulus⟩
 ·have y:=plR h.scale (by decide:1<=6)
  rw[pow_one] at y
  exact y.trans ((le_mul_of_one_le_left z u.1).trans h.modulus)
 ·exact(mll u.2.1 (plR h.scale (by decide:2<=6))
   (snn B) (by have:=u.1;omega)).trans h.modulus
lemma chooseBand{N B:ℤ} (hb:1<=B) (hm:B<=N):
  ∃D:ℕ,N<=(D:ℤ)*B∧(D:ℤ)*B<=2*N:=by
 have bp:0< B:=by omega
 have q:=Int.ediv_nonneg (show 0<=N by omega) bp.le
 have r:=ien N bp.ne'
 have t:=ielt N bp
 have e:=ied N B
 refine⟨(N/B+1).toNat,?_⟩
 rw[itn (by omega)]
 constructor<;>linarith
lemma Room.caps(h:Room m K w B) {D:ℕ} (low:V m<=(D:ℤ)*B):
  Caps m (K^2) D D:=by
 have bp:0< B:=by have:=h.scale;omega
 have p:=V_pos m
 constructor
 ·apply leR _ (pow_pos bp 2)
  calc
   _=(15*K^4*B^2)*V m:=by ring
   _<=V m*V m:=mlR h.minor.2.1 p.le
   _=V m^2:=by ring
   _<=((D:ℤ)*B)^2:=plL p.le low 2
   _=_:=by ring
 ·apply leR _ (pow_pos bp 6)
  calc
   _=(envelope (limit (K^2))*B^6)*V m^5:=by ring
   _<=V m*V m^5:=mlR h.minor.2.2 (pnn p.le _)
   _=V m^6:=by ring
   _<=((D:ℤ)*B)^6:=plL p.le low 6
   _=_:=by ring
lemma Room.band(h:Room m K w B) {D:ℕ} (low:V m<=(D:ℤ)*B)
  (hw:0< w) (hk:4800*K*K<=w):Width m K w D:=by
 refine⟨hw,by linarith,?_⟩
 have a:=mlL low (show 0<=3200*K^2 by positivity)
 have b:=mlL h.width (inn D)
 linarith only[a,b]
lemma unionSmall{t D:ℕ} (lt:18*(t:ℤ)< B)
  (hi:(D:ℤ)*B<=2*V m):3*(D+D+D)*t< modulus m:=by
 have p:=V_pos m
 have b:0< B:=by omega
 have a:=mlL hi (inn t)
 have e:=mtR lt p
 have h:(3:ℤ)*((D:ℤ)+D+D)*t<(modulus m:ℤ):=by
  rw[modulus_cast]
  apply lt_of_mul_lt_mul_right _ b.le
  linarith only[a,e]
 exact_mod_cast h
end Chs
namespace Chs
open Finset St
def extend(i:ℕ) (a b:ℤ):Vec:=fun j=>
 if j=i then a else if j=i+1 then b else if j%2=0 then 1 else 5
lemma extendAllowed{i:ℕ} {a b:ℤ} (ha:a∈shifts i) (hb:b∈shifts (i+1))
  (m:ℕ):Alw m (extend i a b):=by
 intro j _
 unfold shifts at ha hb
 unfold extend
 split_ifs at ha hb ⊢<;>simp only[mIn,mSn] at ha hb<;>omega
lemma actualOption{m:ℕ} {p:Pos} {R l:ℤ}
  (hp:p∈locs m) (hl:l∈options m R p):
  ∃v,Alw m v∧sideAt m R v p=l:=by
 have seed(i:ℕ):∃b,b∈shifts (i+1):=by
  unfold shifts
  split
  ·exact⟨1,by simp⟩
  ·exact⟨5,by simp⟩
 rcases p with i | i | i
 ·rw[options] at hl
  obtain⟨a,ha,rfl⟩:=mIm.mp hl
  obtain⟨b,hb⟩:=seed i
  exact⟨extend i a b,extendAllowed ha hb _,by simp[sideAt,pStk,leftStack,X,extend,rawWidth]⟩
 ·rw[options] at hl
  obtain⟨a,ha,rfl⟩:=mIm.mp hl
  obtain⟨b,hb⟩:=seed i
  exact⟨extend i a b,extendAllowed ha hb _,by simp[sideAt,pStk,rightStack,Z,X,extend,rawWidth]⟩
 ·rw[options] at hl
  obtain⟨⟨a,b⟩,hab,rfl⟩:=mIm.mp hl
  obtain⟨ha,hb⟩:=mPr.mp hab
  simp only[locs,dsRin,mRg] at hp
  have hi:i+1< m:=by omega
  exact⟨extend i a b,extendAllowed ha hb _,
   by simp[sideAt,pStk,gapStack,G,Δ,hi,X,extend,rawWidth]⟩
abbrev Slot(s:ℕ):=Fin s×Pos×Rate
def slots(m s:ℕ) (C:ℕ->St.Rates):Fs (Slot s):=
 univ×ˢlocs m×ˢpalSet C
def slotCap(m s:ℕ) (C:ℕ->St.Rates):=3*s*m*(palSet C).card
lemma slotsCard{m:ℕ} (hm:0< m) (s:ℕ) (C:ℕ->St.Rates):
  (slots m s C).card<=slotCap m s C:=by
 rw[slots,cPr,cPr,card_univ,Fintype.card_fin,positions_card hm]
 refine(nmL s (nmR _ (Nat.sub_le (3*m) 1))).trans ?_
 unfold slotCap
 exact le_of_eq (by ring)
lemma slotsMem{m s:ℕ} {C:ℕ->St.Rates} {a:Slot s}:
  a∈slots m s C↔a.2.1∈locs m∧a.2.2∈palSet C:=by
 simp only[slots,mPr,mem_univ,true_and]
lemma realizeWhole{m s:ℕ} {C:ℕ->St.Rates} {w:ℤ} {μ:Mark}
  {x:Tuple (modulus m) s} (hμ:μ∈wholeTable m s (residues x) w C):
  ∃a∈slots m s C,∃v,Alw m v∧
   μ=mark m w (sideAt m (x a.1).val v a.2.1) a.2.2:=by
 obtain⟨⟨⟨⟨i,p⟩,l⟩,c⟩,h,rfl⟩:=mIm.mp hμ
 obtain⟨ho,hc⟩:=mPr.mp h
 obtain⟨hi,hl⟩:=mSi.mp ho
 obtain⟨hi,hp⟩:=mPr.mp hi
 have ih:i< s:=mRg.mp hi
 obtain⟨v,hv,he⟩:=actualOption hp hl
 refine⟨(⟨i,ih⟩,p,c),slotsMem.mpr ⟨hp,hc⟩,v,hv,?_⟩
 dsimp only at he ⊢
 simp only[residues,dif_pos ih] at he
 rw[he]
end Chs
namespace Chs
open Finset St
noncomputable section
variable{m s D g h:ℕ} {K L w:ℤ} {C:ℕ->St.Rates}
 {z:Res m} {a b:Slot s} {μ:Mark}
def oldEvent(z:Res m) (w:ℤ) (a:Slot s) (μ:Mark):Fs (Tuple (modulus m) s):=
 bad1 z a.1 (near m a.2.1 1 (hits m w a.2.2 μ))
def leftFactor(a b:Slot s):=a.2.2.p*b.2.2.q
def newEvent(z:Res m) (K w:ℤ) (a b:Slot s):Fs (Tuple (modulus m) s):=
 if a.1=b.1 then
  if a.2.1=b.2.1 then ∅ else
   bad1 z a.1 (same m a.2.1 b.2.1 (leftFactor a b) (leftFactor b a) (clash m K w))
 else
  twoBad z a.1 b.1 (cross m a.2.1 b.2.1 (leftFactor a b) (leftFactor b a) (clash m K w))
structure Setting(m s:ℕ) (K L w:ℤ) (C:ℕ->St.Rates) (D g h:ℕ):Prop where
 size:2<=m
 even:m%2=0
 odd:(m+1)%3≠0
 many:8<=s
 temps:Tpl K L C
 cap:Caps m (K^2) g h
 wide:Width m K w D
lemma Setting.old(H:Setting m s K L w C D g h) (z:Res m)
  (ha:a∈slots m s C) (hp:0< μ.b):
  modulus m*(oldEvent z w a μ).card<=3*(D+g+h)*(sols s z).card:=by
 obtain⟨p,rate⟩:=slotsMem.mp ha
 have r:=paletteOK H.temps rate
 have k:1<=K^2:=by
  have q:=(productOK r r).1
  have d:=(productOK r r).2
  omega
 have e:=nearCount H.size H.cap p (by decide:(0:ℤ)<1) k (H.wide.oldSpread r hp)
 have c:=oneBound (odd_modulus H.odd) (by have:=H.many;omega:7<=s) z a.1
  (near m a.2.1 1 (hits m w a.2.2 μ))
 exact c.trans (nmR _ (nmL _ (by omega)))
lemma Setting.new(H:Setting m s K L w C D g h) (z:Res m)
  (ha:a∈slots m s C) (hb:b∈slots m s C):
  modulus m*(newEvent z K w a b).card<=3*(D+g+h)*(sols s z).card:=by
 obtain⟨p,rate⟩:=slotsMem.mp ha
 obtain⟨q,rate'⟩:=slotsMem.mp hb
 have r:=paletteOK H.temps rate
 have u:=paletteOK H.temps rate'
 have f:0< leftFactor a b∧leftFactor a b<=K^2:=productOK r u
 have j:0< leftFactor b a∧leftFactor b a<=K^2:=productOK u r
 unfold newEvent
 split
 ·split
  ·simp
  ·rename_i ne
   have e:=sameCount H.size H.even H.cap p q ne f.1 j.1 f.2 j.2 H.wide.spread H.wide.close
   refine(oneBound (odd_modulus H.odd) (by have:=H.many;omega:7<=s) z a.1 _).trans ?_
   exact nmR _ (nmL _ (by omega))
 ·rename_i ne
  refine twoByRows (odd_modulus H.odd) H.many z a.1 b.1 ne _ _ ?_
  intro y
  exact(crossCount H.size H.cap p q (leftFactor b a) f.1 f.2 H.wide.spread y).trans (by omega)
abbrev TestId(s:ℕ):=(Slot s×Mark)⊕(Slot s×Slot s)
def tests(m s:ℕ) (C:ℕ->St.Rates) (old:Fs Mark):Fs (TestId s):=
 (slots m s C×ˢold).disjSum (slots m s C×ˢslots m s C)
def bad(z:Res m) (K w:ℤ):TestId s->Fs (Tuple (modulus m) s)
 | .inl (a,μ)=>oldEvent z w a μ
 | .inr (a,b)=>newEvent z K w a b
lemma Setting.bound(H:Setting m s K L w C D g h) (z:Res m)
  {old:Fs Mark} (pos:∀μ∈old,0< μ.b):
  ∀i∈tests m s C old,modulus m*(bad z K w i).card<=
   3*(D+g+h)*(sols s z).card:=by
 intro i hi
 rcases i with⟨a,μ⟩ | ⟨a,b⟩
 ·simp only[tests,dsLin,mPr] at hi
  exact H.old z hi.1 (pos μ hi.2)
 ·simp only[tests,dsRin,mPr] at hi
  exact H.new z hi.1 hi.2
lemma countTests(hm:0< m) (s:ℕ) (C:ℕ->St.Rates) {old:Fs Mark}
  {budget:ℕ} (le:old.card<=budget):
  (tests m s C old).card<=slotCap m s C*(budget+slotCap m s C):=by
 rw[tests,card_disjSum,cPr,cPr,←Nat.left_distrib]
 have e:=slotsCard hm s C
 exact nml e (Nat.add_le_add le e)
end
end Chs
namespace Chs
open Finset St
open scoped Classical
noncomputable section
variable{m s:ℕ} {K L w:ℤ} {C:ℕ->St.Rates}
 {z:Res m} {x:Tuple (modulus m) s} {old:Fs Mark}
lemma oldApart(hx:x∈sols s z)
  (out:∀i∈tests m s C old,x∉bad z K w i):
  ∀μ∈wholeTable m s (residues x) w C,∀ν∈old,Apart μ ν:=by
 intro μ hμ ν hν
 obtain⟨a,ha,v,hv,rfl⟩:=realizeWhole hμ
 by_contra clash
 have j:(Sum.inl (a,ν):TestId s)∈tests m s C old:=
  dsLin.mpr (mPr.mpr ⟨ha,hν⟩)
 apply out _ j
 change x∈oldEvent z w a ν
 unfold oldEvent bad1 near
 refine mFi.mpr ⟨hx,mFi.mpr ⟨mem_univ _,v,hv,?_⟩⟩
 rw[one_mul]
 exact clash
lemma pairApart(ht:Tpl K L C) (hw:0< w) (hx:x∈sols s z)
  (out:∀i∈tests m s C old,x∉bad z K w i)
  (v:ℕ->Vec) (hv:∀j< s,Alw m (v j))
  (i j:Fin s) {p q:Pos} (hp:p∈locs m) (hq:q∈locs m)
  (ne:i=j->p≠q) {a b:Rate} (ha:a∈palSet C) (hb:b∈palSet C):
  Apart (mark m w (sideAt m (x i).val (v i) p) a)
   (mark m w (sideAt m (x j).val (v j) q) b):=by
 by_contra hit
 have hc:=clashOfNear hw (paletteOK ht ha) (paletteOK ht hb) hit
 have htst:(Sum.inr ((i,p,a),(j,q,b)):TestId s)∈tests m s C old:=
  dsRin.mpr (mPr.mpr
   ⟨slotsMem.mpr ⟨hp,ha⟩,slotsMem.mpr ⟨hq,hb⟩⟩)
 apply out _ htst
 change x∈newEvent z K w (i,p,a) (j,q,b)
 by_cases e:i=j
 ·subst j
  simp only[newEvent,if_neg (ne rfl),bad1,same]
  exact mFi.mpr ⟨hx,mFi.mpr ⟨mem_univ _,v i,hv _ i.isLt,hc⟩⟩
 ·simp only[newEvent,if_neg e,twoBad,cross]
  exact mFi.mpr ⟨hx,mFi.mpr
   ⟨mem_univ _,v i,v j,hv _ i.isLt,hv _ j.isLt,hc⟩⟩
lemma guarded(ht:Tpl K L C) (hw:0< w) (hx:x∈sols s z)
  (out:∀i∈tests m s C old,x∉bad z K w i):
  Guarded m s (residues x) w C:=by
 rintro v hv ⟨i,p⟩ hip ⟨j,q⟩ hjq ne a ha b hb
 obtain⟨hi,hp⟩:=mPr.mp hip
 obtain⟨hj,hq⟩:=mPr.mp hjq
 have ii:i< s:=mRg.mp hi
 have jj:j< s:=mRg.mp hj
 have diff:(⟨i,ii⟩:Fin s)=⟨j,jj⟩->p≠q:=by
  intro e f
  have h:i=j:=cgA Fin.val e
  exact ne (Prod.ext h f)
 have c:=pairApart ht hw hx out v hv ⟨i,ii⟩ ⟨j,jj⟩ hp hq diff ha hb
 simpa only[valueAt,residues,dif_pos ii,dif_pos jj,sideAt] using c
lemma Setting.choose{D g h:ℕ} (H:Setting m s K L w C D g h)
  {budget:ℕ} (le:old.card<=budget) (pos:∀μ∈old,0< μ.b)
  (small:3*(D+g+h)*slotCap m s C*(budget+slotCap m s C)< modulus m)
  (A:ℤ):
  ∃R:Vec,A%V m=(-d m*(∑i∈range s,(R i)^2))%V m∧
   Guarded m s R w C∧∀μ∈wholeTable m s R w C,∀ν∈old,Apart μ ν:=by
 have card:=countTests (show 0< m by have:=H.size;omega) s C le
 have total:3*(∑_i∈tests m s C old,(D+g+h))< modulus m:=by
  rw[sCt,smul_eq_mul]
  have t:=nmL (3*(D+g+h)) card
  linarith only[t,small]
 obtain⟨y,hy,out⟩:=avoidBatch (odd_modulus H.odd) (by have:=H.many;omega:6<=s)
  (target m A) (tests m s C old) (bad (target m A) K w) (fun _=>D+g+h)
  (H.bound _ pos) total
 exact⟨residues y,columnCongruence hy,guarded H.temps H.wide.pos hy out,oldApart hy out⟩
end
end Chs
namespace St
open Finset
open Pt (Rect)
open Mo (Pck shift glue)
lemma Tpl.at_cell{K L:ℤ} {C:ℕ->St.Rates} (ht:Tpl K L C)
  {m i:ℕ} {w l:ℤ} {r:Rect} (hw:0< w) (hl:V m<=l) (hi:i<112)
  (hr:NearSquare (8*V m) w L l r):
  ∃A:Ns,Pck A r∧
   ∀k∈A,0< k∧∃c∈C i,Approx (mark m w l c) (k:ℤ):=by
 obtain⟨h1,h2,h3,h4,h5,h6⟩:=hr
 have hp:=V_pos m
 have hD:0<8*V m:=by omega
 obtain⟨A,ha,hc⟩:=ht.fill i hi _ _ (w*l) (8*V m) h1 h2 h3 h4
  (mps hw (by omega)) hD (by omega) (by omega)
 refine⟨A,?_,?_⟩
 ·have h:=ha.move r.l r.b
  have he:shift r.l r.b ⟨0,r.r-r.l,0,r.t-r.b⟩=r:=by
   cases r
   simp[shift]
  rw[he] at h
  exact h
 ·intro k hk
  obtain⟨hk',c,hc',he⟩:=hc k hk
  have hq:0< c.q:=by
   obtain⟨a,b,_⟩:=ht.valid i hi c hc'
   omega
  refine⟨hk',c,hc',mps hq hD,?_⟩
  simpa only[mark,mul_assoc] using he
def Covered(A:Ns) (M:Fs Mark) (K w:ℤ):Prop:=
 Signature A M∧∀k∈A,w<8*K*((k:ℤ)+8)∧8*((k:ℤ)-8)<7*w
lemma packed_column{m s:ℕ} (hm:10000000000000<=m) (he:m%2=0)
  (hs:1<=s) (R:Vec) {K L w h:ℤ} {C:ℕ->St.Rates}
  (ht:Tpl K L C) (hL:0<=L) (hw:8*(L+2)<=w)
  (hw':1600*K*K< w) (hD:w<8*V m) (hh:0< h) (hp:w%2=0∨h%2=0)
  (ha:145*(s:ℤ)*m*V m<=target (8*V m) w h)
  (hb:target (8*V m) w h<=160*(s:ℤ)*m*V m)
  (hr:target (8*V m) w h%V m=(-d m*(∑i∈range s,R i^2))%V m)
  (hg:Guarded m s R w C):
  ∃(A:Ns) (M:Fs Mark),Pck A ⟨0,w,0,h⟩∧
   M⊆wholeTable m s R w C∧Covered A M K w∧
   ∀a:ℕ,(A∩Icc a (a+100)).card<=16:=by
 classical
 obtain⟨v,hv,_,hb0,hnear⟩:=scaled_column hm he hs R hL hw hD hh hp ha hb hr
 let I:=cSet m s R v
 let f:=scaledRect m w R v
 let l:=lenAt m R v
 have hpos:0< w:=by omega
 have per(c:CId) (hc:c∈I):
   ∃A:Ns,Pck A (f c)∧
   ∀k∈A,0< k∧∃a∈C (copy c),Approx (mark m w (l c) a) (k:ℤ):=by
  obtain⟨hl,_,hi,hr⟩:=hnear c hc
  exact ht.at_cell hpos hl hi hr
 let G:=fun c=>if hc:c∈I then Classical.choose (per c hc) else ∅
 have spec(c) (hc:c∈I):Pck (G c) (f c)∧
   ∀k∈G c,0< k∧∃a∈C (copy c),Approx (mark m w (l c) a) (k:ℤ):=by
  simp only[G,dif_pos hc]
  exact Classical.choose_spec (per c hc)
 have hm2:2<=m:=by omega
 have disj:(I:Set CId).PairwiseDisjoint G:=by
  intro i hi j hj hij
  apply dsL.mpr
  intro k hki hkj
  obtain⟨_,a,ha,ea⟩:=(spec i hi).2 k hki
  obtain⟨_,b,hb,eb⟩:=(spec j hj).2 k hkj
  have hsep:=hg.different hm2 ht hw' hv hi hj hij ha hb
  have hgap:=actual_far ea eb hsep
  rw[sub_self,abs_zero] at hgap
  omega
 let A:=I.biUnion G
 let M:=selected m s R v w C
 have sig:Signature A M:=by
  refine⟨?_,hg.separation hm2 ht hw' hv⟩
  intro k hk
  obtain⟨c,hc,hk'⟩:=mBU.mp hk
  obtain⟨hk'',a,ha,ea⟩:=(spec c hc).2 k hk'
  exact⟨hk'',mark m w (l c) a,mBU.mpr
   ⟨c,hc,mIm.mpr ⟨a,ha,rfl⟩⟩,ea⟩
 refine⟨A,M,glue hb0 (fun i hi=>(spec i hi).1) disj,
  selected_subset w C hm2 hv,⟨sig,?_⟩,sig.thin⟩
 intro k hk
 obtain⟨c,hc,hk'⟩:=mBU.mp hk
 obtain⟨hk'',a,ha,ea⟩:=(spec c hc).2 k hk'
 obtain⟨hl,hu,hi,_⟩:=hnear c hc
 exact mark_bounds hpos (ht.valid _ hi a ha) hl hu (by omega) ea
lemma combine{ι:Type} {s:Fs ι} {A:ι->Ns} {M:ι->Fs Mark}
  (hs:∀i∈s,Signature (A i) (M i))
  (hf:∀i∈s,∀j∈s,i≠j->∀μ∈M i,∀ν∈M j,Apart μ ν):
  (s:Set ι).PairwiseDisjoint A∧Signature (s.biUnion A) (s.biUnion M):=by
 classical
 constructor
 ·intro i hi j hj hne
  apply dsL.mpr
  intro k ha hb
  obtain⟨_,μ,hμ,ea⟩:=(hs i hi).described k ha
  obtain⟨_,ν,hν,eb⟩:=(hs j hj).described k hb
  have hh:=actual_far ea eb (hf i hi j hj hne μ hμ ν hν)
  rw[sub_self,abs_zero] at hh
  omega
 ·constructor
  ·intro k hk
   obtain⟨i,hi,hk'⟩:=mBU.mp hk
   obtain⟨hpos,μ,hμ,hx⟩:=(hs i hi).described k hk'
   exact⟨hpos,μ,mBU.mpr ⟨i,hi,hμ⟩,hx⟩
  ·intro μ hμ ν hν
   obtain⟨i,hi,hμ'⟩:=mBU.mp hμ
   obtain⟨j,hj,hν'⟩:=mBU.mp hν
   by_cases h:i=j
   ·subst j
    exact(hs i hi).separated μ hμ' ν hν'
   ·exact Or.inr (hf i hi j hj h μ hμ' ν hν')
end St
namespace St
open Finset
structure Job where
 w:ℤ
 h:ℤ
 s:ℕ
structure Job.Ready(j:Job) (m:ℕ) (K L:ℤ):Prop where
 many:8<=j.s
 large:8*(L+2)<=j.w
 wide:4800*K*K<=j.w
 widthPos:0< j.w
 small:j.w<8*V m
 pos:0< j.h
 even:j.w%2=0∨j.h%2=0
 lower:145*(j.s:ℤ)*m*V m<=target (8*V m) j.w j.h
 upper:target (8*V m) j.w j.h<=160*(j.s:ℤ)*m*V m
structure Job.Selected(j:Job) (m:ℕ) (C:ℕ->St.Rates)
  (old:Fs Mark) (R:Vec):Prop where
 residue:target (8*V m) j.w j.h%V m=
  (-d m*(∑i∈range j.s,R i^2))%V m
 guarded:Guarded m j.s R j.w C
 away:∀μ∈wholeTable m j.s R j.w C,∀ν∈old,Apart μ ν
def Job.Solved(j:Job) (K:ℤ) (A:Ns) (M:Fs Mark):Prop:=
 Mo.Pck A ⟨0,j.w,0,j.h⟩∧Covered A M K j.w
def Job.cost(j:Job) (m:ℕ) (C:ℕ->St.Rates):ℕ:=
 27*j.s*m*(palSet C).card
structure Batch{ι:Type} (I:Fs ι) (jobs:ι->Job) (K:ℤ)
  (A:ι->Ns) (M:ι->Fs Mark):Prop where
 solved:∀i∈I,(jobs i).Solved K (A i) (M i)
 separated:∀i∈I,∀j∈I,i≠j->∀μ∈M i,∀ν∈M j,Apart μ ν
end St
namespace St
open Finset
lemma Apart.symm{μ ν:Mark} (h:Apart μ ν):Apart ν μ:=by
 unfold Apart at*
 rw[abs_sub_comm]
 linarith only[h]
lemma whole_positive{K L w:ℤ} {C:ℕ->St.Rates} {m s:ℕ} {R:Vec}
  (ht:Tpl K L C) {μ:Mark} (hμ:μ∈wholeTable m s R w C):0< μ.b:=by
 obtain⟨⟨j,c⟩,hc,rfl⟩:=mIm.mp hμ
 obtain⟨i,hi,hi'⟩:=mBU.mp (mPr.mp hc).2
 obtain⟨a,b,_⟩:=ht.valid i (mRg.mp hi) c hi'
 exact mps (show 0< c.q by omega) (mps (by decide) (V_pos m))
lemma Job.solve{m:ℕ} {K L:ℤ} {C:ℕ->St.Rates} {old:Fs Mark}
  {R:Vec} {j:Job} (hm:10000000000000<=m) (he:m%2=0)
  (ht:Tpl K L C) (hL:0<=L) (hj:j.Ready m K L) (hr:j.Selected m C old R):
  ∃(A:Ns) (M:Fs Mark),j.Solved K A M∧
   M.card<=j.cost m C∧(∀μ∈M,0< μ.b)∧∀μ∈M,∀ν∈old,Apart μ ν:=by
 have hs:=hj.many
 have hw:1600*K*K< j.w:=by linarith only[hj.wide,hj.widthPos]
 obtain⟨A,M,ha,hsu,hc,_⟩:=packed_column hm he (s:=j.s) (by omega) R ht hL
  hj.large hw hj.small hj.pos hj.even hj.lower hj.upper hr.residue hr.guarded
 refine⟨A,M,⟨ha,hc⟩,ltr (cLc hsu) (whole_size (by omega) _ _ _ _),
  fun _ hμ=>whole_positive ht (hsu hμ),fun μ hμ=>hr.away μ (hsu hμ)⟩
variable{ι κ:Type} {I:Fs ι} {jobs:ι->Job} {K L:ℤ}
 {A:ι->Ns} {M:ι->Fs Mark}
lemma Batch.combine(h:Batch I jobs K A M):
  (I:Set ι).PairwiseDisjoint A∧Signature (I.biUnion A) (I.biUnion M):=
 St.combine (fun i hi=>(h.solved i hi).2.1) h.separated
lemma Batch.reindex(h:Batch I jobs K A M)
  {S:Fs κ} (f:κ->ι) (hf:∀u∈S,f u∈I)
  (hinj:Set.InjOn f (S:Set κ)):
  Batch S (fun i=>jobs (f i)) K (fun i=>A (f i)) (fun i=>M (f i)):=
 ⟨fun _ hu=>h.solved _ (hf _ hu),
  fun _ hu _ hv hne=>h.separated _ (hf _ hu) _ (hf _ hv)
   (fun e=>hne (hinj hu hv e))⟩
lemma greedy{m budget:ℕ} {C:ℕ->St.Rates} (hm:10000000000000<=m)
  (he:m%2=0) (ht:Tpl K L C) (hL:0<=L)
  (hready:∀i∈I,(jobs i).Ready m K L)
  (hcost:(∑i∈I,(jobs i).cost m C)<=budget)
  (hselect:∀i∈I,∀old:Fs Mark,old.card<=budget->
   (∀ν∈old,0< ν.b)->∃R,(jobs i).Selected m C old R):
  ∃(A:ι->Ns) (M:ι->Fs Mark),Batch I jobs K A M∧
   ∀i∈I,(M i).card<=(jobs i).cost m C∧∀ν∈M i,0< ν.b:=by
 classical
 induction I using Finset.induction_on with
 | empty=>exact⟨fun _=>∅,fun _=>∅,⟨by simp,by simp⟩,by simp⟩
 | @insert i I hi ih=>
  have hb:(∑j∈I,(jobs j).cost m C)<=budget:=by
   rw[sum_insert hi] at hcost
   omega
  obtain⟨A,M,hbatch,hmt⟩:=ih (fun j hj=>hready j (mInM hj)) hb
   (fun j hj=>hselect j (mInM hj))
  have hold:(I.biUnion M).card<=budget:=
   ltr cBu (ltr (sLe (fun j hj=>(hmt j hj).1)) hb)
  have hpos(ν:Mark) (hν:ν∈I.biUnion M):0< ν.b:=by
   obtain⟨j,hj,hν'⟩:=mBU.mp hν
   exact(hmt j hj).2 ν hν'
  obtain⟨R,hR⟩:=hselect i (mInS _ _) _ hold hpos
  obtain⟨B,N,hnew,hcnt,hNp,haway⟩:=Job.solve hm he ht hL
   (hready i (mInS _ _)) hR
  have ne(j) (hj:j∈I):j≠i:=by rintro rfl;exact hi hj
  refine⟨fun j=>if j=i then B else A j,fun j=>if j=i then N else M j,
   ⟨?_,?_⟩,?_⟩
  ·intro j hj
   rcases mIn.mp hj with rfl | hj
   ·simpa only[if_true] using hnew
   ·simp only[if_neg (ne _ hj)]
    exact hbatch.solved j hj
  ·intro j hj k hk hjk μ hμ ν hν
   rcases mIn.mp hj with hj | hj<;>rcases mIn.mp hk with hk | hk
   ·exact(hjk (hj.trans hk.symm)).elim
   ·subst j
    simp only[if_true] at hμ
    simp only[if_neg (ne _ hk)] at hν
    exact haway μ hμ ν (mBU.mpr ⟨k,hk,hν⟩)
   ·subst k
    simp only[if_neg (ne _ hj)] at hμ
    simp only[if_true] at hν
    exact(haway ν hν μ (mBU.mpr ⟨j,hj,hμ⟩)).symm
   ·simp only[if_neg (ne _ hj)] at hμ
    simp only[if_neg (ne _ hk)] at hν
    exact hbatch.separated _ hj _ hk hjk μ hμ ν hν
  ·intro j hj
   rcases mIn.mp hj with rfl | hj
   ·simp only[if_true]
    exact⟨hcnt,hNp⟩
   ·simp only[if_neg (ne _ hj)]
    exact hmt j hj
end St

-- Assemble strips, then sheets, with disjoint inventories.
namespace Chs
open Finset St
def checks(m s:ℕ) (C:ℕ->St.Rates) (budget:ℕ):ℕ:=
 slotCap m s C*(budget+slotCap m s C)
def Enough(m:ℕ) (K:ℤ) (C:ℕ->St.Rates) (budget:ℕ) (j:Job):Prop:=
 ∃B:ℤ,18*(checks m j.s C budget:ℤ)< B∧Room m K j.w B
variable{m budget:ℕ} {K L:ℤ} {C:ℕ->St.Rates}
lemma selectJob(hm:2<=m) (he:m%2=0) (ht:(m+1)%3≠0)
  (temp:Tpl K L C) {j:Job} (ready:j.Ready m K L)
  (enough:Enough m K C budget j)
  (old:Fs Mark) (le:old.card<=budget) (pos:∀μ∈old,0< μ.b):
  ∃R,j.Selected m C old R:=by
 obtain⟨B,lt,room⟩:=enough
 obtain⟨D,lo,hi⟩:=chooseBand room.scale room.minor.1
 have setting:Setting m j.s K L j.w C D D D:=
  ⟨hm,he,ht,ready.many,temp,room.caps lo,room.band lo ready.widthPos ready.wide⟩
 have small:3*(D+D+D)*slotCap m j.s C*(budget+slotCap m j.s C)< modulus m:=by
  rw[Nat.mul_assoc (3*(D+D+D))]
  exact unionSmall lt hi
 obtain⟨R,r,g,a⟩:=setting.choose le pos small (St.target (8*V m) j.w j.h)
 exact⟨R,r,g,a⟩
end Chs
namespace Chs
open Finset St
private lemma countExists:∃s:ℕ,s=1024:=⟨1024,rfl⟩
def strips:ℕ:=Classical.choose countExists
lemma strips_eq:strips=1024:=Classical.choose_spec countExists
def panels(m:ℕ):ℕ:=19*strips*m
def span(m:ℕ):ℤ:=(panels m:ℤ)*(8*V m)
structure Mini where
 R:Vec
 v:ℕ->Vec
instance:Inhabited Mini:=⟨⟨0,0⟩⟩
def code(m:ℕ) (l:ℤ) (a:Rate):Mark:=mark m (8*V m) l a
namespace Mini
variable(y:Mini)
def squares(m:ℕ):=cSet m strips y.R y.v
def rect(m:ℕ):=cBox m y.R y.v
def side(m:ℕ):=lenAt m y.R y.v
def labels(m:ℕ) (C:ℕ->St.Rates):=selected m strips y.R y.v (8*V m) C
structure Good(m:ℕ) (C:ℕ->St.Rates):Prop where
 size:2<=m
 shifts:∀j< strips,Alw m (y.v j)
 height:(∑i∈range strips,H m (y.R i) (y.v i))=span m
 guard:Guarded m strips y.R (8*V m) C
variable{m:ℕ} {y} {C:ℕ->St.Rates}
lemma Good.valid(h:y.Good m C):
  ∀j< strips,St.Valid m (X m (y.R j) (y.v j)):=
 fun j hj=>X_valid h.size _ (h.shifts j hj)
lemma Good.cover(h:y.Good m C) (φ:Pt.Test):
  (∑i∈y.squares m,Pt.mass φ (y.rect m i))=
   Pt.mass φ ⟨0,8*V m,0,span m⟩:=column_mass h.valid h.height φ
lemma Good.bounds(h:y.Good m C) {i:CId} (hi:i∈y.squares m):
  (y.rect m i).r-(y.rect m i).l=y.side m i∧
  (y.rect m i).t-(y.rect m i).b=y.side m i∧
  V m<=y.side m i∧y.side m i<=7*V m∧copy i<112:=
 raw_square h.valid i hi
lemma Good.card(h:y.Good m C):
  (y.squares m).card=strips*(8*(14*m+1)):=column_card h.valid
lemma Good.subset(h:y.Good m C):
  y.labels m C⊆wholeTable m strips y.R (8*V m) C:=
 selected_subset _ _ h.size h.shifts
lemma Good.cost(h:y.Good m C):
  (y.labels m C).card<=27*strips*m*(palSet C).card:=
 (cLc h.subset).trans (whole_size (by have:=h.size;omega) _ _ _ _)
lemma label{i:CId} (hi:i∈y.squares m) {a:Rate} (ha:a∈C (copy i)):
  code m (y.side m i) a∈y.labels m C:=
 mBU.mpr ⟨i,hi,mIm.mpr ⟨a,ha,rfl⟩⟩
lemma Good.different{K L:ℤ} (h:y.Good m C) (temp:Tpl K L C)
  (wide:1600*K*K<8*V m) {i j:CId} (hi:i∈y.squares m)
  (hj:j∈y.squares m) (ne:i≠j) {a b:Rate}
  (ha:a∈C (copy i)) (hb:b∈C (copy j)):
  Apart (code m (y.side m i) a) (code m (y.side m j) b):=
 h.guard.different h.size temp wide h.shifts hi hj ne ha hb
end Mini
structure Seeds(m:ℕ) (K L:ℤ) (C:ℕ->St.Rates) (budget:ℕ):Prop where
 size:10000000000000<=m
 even:m%2=0
 odd:(m+1)%3≠0
 temp:Tpl K L C
 wide:4800*K*K<=8*V m
 space:∃B:ℤ,18*(checks m strips C budget:ℤ)< B∧Room m K (8*V m) B
variable{m budget:ℕ} {K L:ℤ} {C:ℕ->St.Rates}
lemma Seeds.wide'(h:Seeds m K L C budget):1600*K*K<8*V m:=by
 linarith only[h.wide,V_pos m]
lemma Seeds.pick(h:Seeds m K L C budget) (old:Fs Mark)
  (le:old.card<=budget) (pos:∀μ∈old,0< μ.b):
  ∃y:Mini,y.Good m C∧∀μ∈y.labels m C,∀ν∈old,Apart μ ν:=by
 obtain⟨B,lt,room⟩:=h.space
 obtain⟨D,lo,hi⟩:=chooseBand room.scale room.minor.1
 have size:2<=m:=by have:=h.size;omega
 have setting:Setting m strips K L (8*V m) C D D D:=
  ⟨size,h.even,h.odd,by rw[strips_eq];decide,h.temp,room.caps lo,
   room.band lo (by have:=V_pos m;omega) h.wide⟩
 have small:3*(D+D+D)*slotCap m strips C*(budget+slotCap m strips C)< modulus m:=by
  rw[Nat.mul_assoc (3*(D+D+D))]
  exact unionSmall lt hi
 obtain⟨R,r,g,a⟩:=setting.choose le pos small (span m)
 have base:span m=152*(strips:ℤ)*m*V m:=by
  unfold span panels
  push_cast
  ring
 have nn:0<=(strips:ℤ)*m*V m:=
  mnn (mnn (inn _) (inn _)) (V_pos m).le
 obtain⟨v,hv,ht,_,_⟩:=St.column h.size h.even (by rw[strips_eq];decide:1<=strips)
  R (span m) (by linarith only[base,nn]) (by linarith only[base,nn]) r
 have good:(Mini.mk R v).Good m C:=⟨size,fun i hi=>(hv i hi).1,ht,g⟩
 exact⟨⟨R,v⟩,good,fun μ hμ=>a μ (good.subset hμ)⟩
end Chs
namespace Chs
open Finset St
structure Ratio where
 p:ℤ
 q:ℤ
 deriving DecidableEq
def Ratio.pos(r:Ratio):Prop:=0< r.p∧0< r.q
instance (r:Ratio):Decidable r.pos:=by unfold Ratio.pos;infer_instance
abbrev Quad:=ℤ×ℤ×ℤ×ℤ
def ratioAt(x:Quad):ℕ->Ratio
 | 0=>⟨x.1,x.2.2.1⟩
 | t+1=>⟨x.1*4^t+x.2.1,x.2.2.1*4^t+x.2.2.2⟩
def coefBox(H:ℕ):Zs:=Icc (-(H:ℤ)) H
def quads(H:ℕ):Fs Quad:=coefBox H×ˢcoefBox H×ˢcoefBox H×ˢcoefBox H
def cutoff(m H:ℕ):=2*m+2*H^2+H
def ratios(m H:ℕ):Fs Ratio:=
 (((range (cutoff m H+1))×ˢquads H).image fun z=>ratioAt z.2 z.1).filter Ratio.pos
def coverCost(m H:ℕ):=(cutoff m H+1)*(2*H+1)^4
def Route(H:ℕ) (u v:ℤ):Prop:=
 0< u∧0< v∧∃A B C D:ℤ,∃t:ℕ,
  1<=A∧A<=H∧|B|<=H∧1<=C∧C<=H∧|D|<=H∧
  0< C*4^t+D∧u*(C*4^t+D)=v*(A*4^t+B)
lemma Route.swap{H:ℕ} {u v:ℤ} (h:Route H u v):Route H v u:=by
 obtain⟨hu,hv,A,B,C,D,t,a,b,c,d,e,f,q,eq⟩:=h
 have p:=mps hu q
 rw[eq] at p
 exact⟨hv,hu,C,D,A,B,t,d,e,f,a,b,c,pos_of_mul_pos_right p hv.le,eq.symm⟩
lemma cover_size(m H:ℕ):(ratios m H).card<=coverCost m H:=by
 have h:(coefBox H).card=2*H+1:=by
  rw[coefBox,Int.card_Icc]
  omega
 unfold ratios
 refine(card_filter_le _ _).trans (cIm.trans ?_)
 rw[cPr,cRg,quads,cPr,cPr,cPr,h]
 unfold coverCost
 exact le_of_eq (by ring)
lemma cover_read{m H j:ℕ} (x:Quad) (hx:x∈quads H) (hj:j<=cutoff m H)
  (hp:(ratioAt x j).pos):ratioAt x j∈ratios m H:=
 mFi.mpr ⟨mIm.mpr ⟨(j,x),mPr.mpr
  ⟨mRg.mpr (by omega),hx⟩,rfl⟩,hp⟩
lemma modulus_upper(m:ℕ):V m<=(4:ℤ)^(2*m):=by
 have x:=d_shift (a:=1) (by omega) m
 rw[show 1+m=m+1 by omega,show d 1=1 by decide,mul_one] at x
 rw[pow_mul]
 exact x.trans (plL (by decide) (by decide) m)
lemma exp_floor(k:ℕ):(k:ℤ)+1<=(4:ℤ)^k:=by
 induction k with
 | zero=>norm_num
 | succ k ih=>rw[pow_succ];omega
lemma tail_floor{m H t:ℕ} (ht:cutoff m H<=t):
  2*(H:ℤ)^2*V m+H<=(4:ℤ)^t:=by
 have a:2*(H:ℤ)^2+H<=(4:ℤ)^(2*H^2+H):=by
  have b:=exp_floor (2*H^2+H)
  push_cast at b
  omega
 have p:1<=V m:=by have:=V_pos m;omega
 have b:=mll (modulus_upper m) a (by positivity) (by positivity)
 have c:=mlL p (inn H)
 have e:=plR (show(1:ℤ)<=4 by decide) ht
 rw[cutoff,show 2*m+2*H^2+H=2*m+(2*H^2+H) by omega,pow_add] at e
 linarith only[b,c,e]
end Chs
namespace Chs
open Finset St
variable{m H t:ℕ} {u v A B C D:ℤ}
lemma detBound(a:1<=A) (b:A<=H) (c:|B|<=H)
  (d:1<=C) (e:C<=H) (f:|D|<=H):
  |B*C-A*D|<=2*(H:ℤ)^2:=by
 have t:|B*C|<=(H:ℤ)*H:=by
  rw[abs_mul,abs_of_nonneg (by omega:0<=C)]
  exact mll c e (by omega) (by omega)
 have s:|A*D|<=(H:ℤ)*H:=by
  rw[abs_mul,abs_of_nonneg (by omega:0<=A)]
  exact mll b f (abs_nonneg _) (by omega)
 rw[abs_le] at s t ⊢
 constructor<;>linarith
lemma tailBound(a:1<=A) (b:A<=H) (c:|B|<=H)
  (d:1<=C) (e:C<=H) (f:|D|<=H)
  (hv:0< v) (q:0< C*4^t+D) (eq:u*(C*4^t+D)=v*(A*4^t+B))
  (ht:cutoff m H<=t):V m*|u*C-v*A|<=v*C:=by
 have l:V m*|B*C-A*D|<=C*4^t+D:=by
  have h:=mlL (detBound a b c d e f) (V_pos m).le
  have r:=mlR d (show 0<=(4:ℤ)^t by positivity)
  linarith only[h,r,tail_floor ht,(abs_le.mp f).1]
 have le:V m*|B*C-A*D|<=C*(C*4^t+D):=
  l.trans (le_mul_of_one_le_left q.le d)
 have x:|u*C-v*A| *(C*4^t+D)=v*|B*C-A*D|:=by
  have z:(u*C-v*A)*(C*4^t+D)=v*(B*C-A*D):=by linear_combination C*eq
  simpa only[abs_mul,abs_of_pos q,abs_of_pos hv] using cgA (fun i:ℤ=>|i|) z
 apply leR _ q
 rw[mul_assoc,x]
 linarith only[mlL le hv.le]
lemma Route.center(r:Route H u v) (m:ℕ):
  ∃x∈ratios m H,V m*|u*x.q-v*x.p|<=v*x.q:=by
 obtain⟨hu,hv,A,B,C,D,t,a,b,c,d,e,f,q,eq⟩:=r
 have pBox:(A,B,C,D)∈quads H:=by
  simp only[quads,mPr,coefBox,mIc]
  rw[abs_le] at c f
  omega
 by_cases hm:t< cutoff m H
 ·have p:=mps hu q
  rw[eq] at p
  have hp:0< A*4^t+B:=pos_of_mul_pos_right p hv.le
  have mem:=cover_read (m:=m) (j:=t+1) _ pBox hm ⟨hp,q⟩
  refine⟨_,mem,?_⟩
  simp only[ratioAt,eq,sub_self,abs_zero,mul_zero]
  exact(mps hv q).le
 ·exact⟨_,cover_read (m:=m) (j:=0) _ pBox (by omega) ⟨by exact tlt (by decide) a,
   by exact tlt (by decide) d⟩,
   tailBound a b c d e f hv q eq (by omega)⟩
end Chs
namespace Chs
open Finset St
def scaled(r:Ratio) (μ:Mark):Mark:=⟨r.p*μ.a,r.q*μ.b⟩
def MarkRange(m:ℕ) (μ:Mark):Prop:=
 0< μ.b∧0< μ.a∧μ.a<=7*V m*μ.b
def Clear(m H:ℕ) (x y:Mark):Prop:=
 ∀r∈ratios m H,Apart x (scaled r y)
def Gap(u v:ℤ) (x y:Mark):Prop:=
 193*v*x.b*y.b< |v*x.a*y.b-u*y.a*x.b|
variable{m H:ℕ} {x y:Mark} {r:Ratio} {u v:ℤ}
lemma code_range{l K:ℤ} {a:Rate} (lo:V m<=l) (hi:l<=7*V m) (ok:a.OK K):
  MarkRange m (code m l a):=by
 obtain⟨p,pq,_⟩:=ok
 have vp:=V_pos m
 have w:0<8*V m:=by omega
 have lp:0< l:=by omega
 simp only[MarkRange,code,mark]
 refine⟨mps (by omega) w,mps (mps (by omega) w) lp,?_⟩
 have h:=mll (mlR pq.le w.le) hi lp.le
  (mnn (by omega) w.le)
 linarith only[h]
lemma Mini.Good.range{f:Mini} {C:ℕ->St.Rates} {K L:ℤ}
  (h:f.Good m C) (temp:Tpl K L C) (hx:x∈f.labels m C):MarkRange m x:=by
 obtain⟨i,hi,hx'⟩:=mBU.mp hx
 obtain⟨a,ha,rfl⟩:=mIm.mp hx'
 obtain⟨_,_,lo,up,cp⟩:=h.bounds hi
 exact code_range lo up (temp.valid _ cp _ ha)
lemma errorBound(vy:MarkRange m y) (bx:0< x.b)
  (near:V m*|u*r.q-v*r.p|<=v*r.q):
  |(u*r.q-v*r.p)*y.a*x.b|<=7*v*r.q*x.b*y.b:=by
 rw[abs_mul,abs_mul,abs_of_pos vy.2.1,abs_of_pos bx]
 have a:=mlL vy.2.2 (abs_nonneg (u*r.q-v*r.p))
 have d:=mlR near vy.1.le
 linarith only[mlR a bx.le,mlR d bx.le]
lemma gapOfNear(bx:0< x.b) (vy:MarkRange m y)
  (hp:r.pos) (hv:0< v) (near:V m*|u*r.q-v*r.p|<=v*r.q)
  (far:Apart x (scaled r y)):Gap u v x y:=by
 have err:=errorBound vy bx near
 unfold Apart at far
 have h:=mtL far hv
 simp only[scaled] at h
 have id:v*(x.a*(r.q*y.b)-r.p*y.a*x.b)=
   r.q*(v*x.a*y.b-u*y.a*x.b)+(u*r.q-v*r.p)*y.a*x.b:=by ring
 have tri:v*|x.a*(r.q*y.b)-r.p*y.a*x.b|<=
   r.q*|v*x.a*y.b-u*y.a*x.b|+|(u*r.q-v*r.p)*y.a*x.b|:=by
  have h1:=le_abs_self (v*x.a*y.b-u*y.a*x.b)
  have h2:=neg_le_abs (v*x.a*y.b-u*y.a*x.b)
  rw[show v*|x.a*(r.q*y.b)-r.p*y.a*x.b|=
   |v*(x.a*(r.q*y.b)-r.p*y.a*x.b)| by rw[abs_mul,abs_of_pos hv],id,abs_le]
  constructor<;>linarith only[mlL h1 hp.2.le,
   mlL h2 hp.2.le,le_abs_self ((u*r.q-v*r.p)*y.a*x.b),
   neg_le_abs ((u*r.q-v*r.p)*y.a*x.b)]
 unfold Gap
 apply ltL _ hp.2.le
 linarith only[err,h,tri]
lemma Clear.gap(h:Clear m H x y) (bx:0< x.b) (vy:MarkRange m y)
  (route:Route H u v):Gap u v x y:=by
 obtain⟨r,hr,near⟩:=route.center m
 exact gapOfNear bx vy (mFi.mp hr).2 route.2.1 near (h r hr)
end Chs
namespace Chs
open Finset St
def Relative(m:ℕ) (u v:ℤ) (x y:Mark):Prop:=
 min (v*x.a*y.b) (u*y.a*x.b)<7*V m*|v*x.a*y.b-u*y.a*x.b|
def Separated(m H:ℕ) (x y:Mark):Prop:=
 ∀u v:ℤ,Route H u v->Relative m u v x y
variable{m H:ℕ} {u v:ℤ} {x y:Mark}
lemma Relative.symm(h:Relative m u v x y):Relative m v u y x:=by
 unfold Relative at h ⊢
 rw[min_comm,abs_sub_comm]
 exact h
lemma Separated.symm(h:Separated m H x y):Separated m H y x:=
 fun u v e=>(h v u e.swap).symm
lemma Gap.relative(h:Gap u v x y) (hx:MarkRange m x) (hy:MarkRange m y)
  (hv:0< v):Relative m u v x y:=by
 have a:=mlR (mlL hx.2.2 hv.le) hy.1.le
 have g:v*x.b*y.b< |v*x.a*y.b-u*y.a*x.b|:=by
  unfold Gap at h
  linarith only[h,mps (mps hv hx.1) hy.1]
 have p:0<7*V m:=by have:=V_pos m;omega
 exact ltt (min_le_left _ _) (by
  linarith only[a,mtL g p])
lemma Clear.separated(h:Clear m H x y) (hx:MarkRange m x) (hy:MarkRange m y):
  Separated m H x y:=fun _ _ r=>(h.gap hx.1 hy r).relative hx hy r.2.1
lemma separatedEqual(h:Apart x y) (hx:MarkRange m x) (hy:MarkRange m y)
  (hv:0< v):Relative m v v x y:=by
 have gap:Gap v v x y:=by
  unfold Gap
  rw[show v*x.a*y.b-v*y.a*x.b=v*(x.a*y.b-y.a*x.b) by ring,abs_mul,abs_of_pos hv]
  unfold Apart at h
  linarith only[mtL h hv,mps (mps hv hx.1) hy.1]
 exact gap.relative hx hy hv
end Chs
namespace Chs
open Finset
def lCap:ℕ:=2^64*10*4^64
structure Shape(n j:ℕ) (u:ℤ):Prop where
 depth:j<=n
 pos:0< u
 low:(4:ℤ)^n<=2*2^j*u
 high:2^j*u<=2*(4:ℤ)^n
 form:∃A B:ℤ,1<=A∧A<=10∧|B|<=4∧6*u=2^j*(A*4^(n-j)+B)
variable{n i j k l:ℕ} {u v A B:ℤ}
lemma singleShape(lo:Gd.D n<=A) (up:A<=Gd.D n+1):Shape n 0 A:=by
 have bounds:=Gd.D_bounds n
 have f:=Gd.formula n
 have p:=Gd.positive n
 refine⟨by omega,by omega,by simp;omega,by simpa using up.trans bounds.2,?_⟩
 rcases(show A=Gd.D n∨A=Gd.D n+1 by omega) with a | a
 ·refine⟨10,-4,by decide,by decide,by decide,?_⟩
  simp only[pow_zero,one_mul,Nat.sub_zero]
  linarith
 ·refine⟨10,2,by decide,by decide,by decide,?_⟩
  simp only[pow_zero,one_mul,Nat.sub_zero]
  linarith
lemma zoneShape(lo:Gd.D n<=A) (up:A<=Gd.D n+1)
  {p:Gd.Tag} (hp:p∈Gd.zones A B n):
  p.2<3∧Shape n p.1 (Gd.length A B n p):=by
 by_cases e:A=B
 ·simp only[Gd.zones,if_pos e,mSn] at hp
  subst p
  simp only[Gd.length,if_pos e]
  exact⟨by decide,singleShape lo up⟩
 ·simp only[Gd.zones,if_neg e] at hp
  simp only[Gd.length,if_neg e]
  rcases p with⟨j,k⟩
  have t:=(Gd.member _ _ _).mp hp
  have d:=Gd.bounds hp
  have r:=d.2.2.2
  have pos:0<(4:ℤ)^n:=by positivity
  refine⟨by dsimp;omega,by dsimp;omega,Gd.side_pos hp,d.2.2.1,by linarith only[r,pos],?_⟩
  dsimp only
  by_cases h:j< n
  ·refine⟨5,(if k<2 then -2 else 4),by decide,by decide,by split<;>decide,?_⟩
   have g:=Gd.ordinary n j k h
   rw[show n-j=n-j-1+1 by omega,pow_succ]
   split_ifs at g ⊢<;>linear_combination 2*g
  ·have h':j=n:=by omega
   subst j
   refine⟨6,0,by decide,by decide,by decide,?_⟩
   rw[Gd.terminal,Nat.sub_self,pow_zero]
   ring
lemma Shape.raise(h:Shape n j u) (hl:l<=j) (hk:j<=k)
  (he:k<=n) (diff:k<=l+64):
  ∃a b:ℤ,1<=a∧a<=lCap∧|b|<=lCap∧
   6*u=2^l*(a*4^(n-k)+b):=by
 obtain⟨A,B,a,b,c,f⟩:=h.form
 have s:(2:ℤ)^(j-l)<=2^64:=plR (by decide) (by omega)
 have t:(4:ℤ)^(k-j)<=4^64:=plR (by decide) (by omega)
 have p:0<(2:ℤ)^(j-l):=by positivity
 have q:0<(4:ℤ)^(k-j):=by positivity
 have bound:(lCap:ℤ)=2^64*10*4^64:=by unfold lCap;push_cast
 refine⟨2^(j-l)*A*4^(k-j),2^(j-l)*B,?_,?_,?_,?_⟩
 ·have g:=mps (mps p (show 0< A by omega)) q
  omega
 ·rw[bound]
  exact mll (mll s b (by omega) (by positivity)) t q.le (by positivity)
 ·rw[bound,abs_mul,abs_of_pos p]
  exact(mll s c (abs_nonneg B) (by positivity)).trans (by norm_num)
 ·have l1:(2:ℤ)^j=2^l*2^(j-l):=by rw[←pow_add,show l+(j-l)=j by omega]
  have l2:(4:ℤ)^(n-j)=4^(k-j)*4^(n-k):=by
   rw[←pow_add,show k-j+(n-k)=n-j by omega]
  rw[f,l1,l2]
  ring
lemma Shape.route(f:Shape n i u) (g:Shape n j v)
  (a:i<=j+64) (b:j<=i+64):Route lCap u v:=by
 let l:=min i j
 let k:=max i j
 have ne:k<=n:=max_le f.depth g.depth
 have d:k<=l+64:=by unfold k l;omega
 obtain⟨A,B,ha,hb,hc,hx⟩:=f.raise (show l<=i from min_le_left _ _) (le_max_left _ _) ne d
 obtain⟨C,D,hd,he,hf,hy⟩:=g.raise (show l<=j from min_le_right _ _) (le_max_right _ _) ne d
 refine⟨f.pos,g.pos,A,B,C,D,n-k,ha,hb,hc,hd,he,hf,?_,?_⟩
 ·have p:0<6*v:=mps (by decide) g.pos
  rw[hy] at p
  exact pos_of_mul_pos_right p (by positivity)
 ·apply mul_left_cancel₀ (show(2:ℤ)^l≠0 by positivity)
  linear_combination v*hx-u*hy
end Chs
namespace Chs
open St
variable{m n i j:ℕ} {u v K l r:ℤ} {a b:Rate} {x y:Mark}
lemma Shape.order(f:Shape n i u) (g:Shape n j v) (hK:K<=2^31)
  (far:i+64< j):14*K*v<=u:=by
 have p:(2:ℤ)^(i+64)<=2^j:=plR (by decide) far.le
 rw[pow_add] at p
 have s:(2:ℤ)^64*v<=4*u:=by
  apply leL _ (show 0<(2:ℤ)^i by positivity)
  linarith only[mlR p g.pos.le,f.low,g.high]
 have t:56*K<=2^64:=by norm_num at hK ⊢;omega
 linarith only[s,mlR t g.pos.le]
lemma code_lower(lo:V m<=l) (ha:a.OK K):
  V m*(code m l a).b<=K*(code m l a).a:=by
 obtain⟨p,pq,q⟩:=ha
 have w:0<8*V m:=by have:=V_pos m;omega
 have h:=mll lo q (by omega:0<=a.q) ((V_pos m).le.trans lo)
 have t:=mlR p
  (mnn ((V_pos m).le.trans lo) (show 0<=K by omega))
 simp only[code,mark]
 linarith only[mlR h w.le,mlR t w.le]
lemma dominant(hx:MarkRange m x) (hy:MarkRange m y)
  (yl:V m*y.b<=K*y.a) (hv:0< v) (le:14*K*v<=u):
  Relative m u v x y:=by
 have e:2*(v*x.a*y.b)<=u*y.a*x.b:=by
  have q:=mlR (mlL hx.2.2 hv.le) hy.1.le
  have t:=mlR (mlL yl hv.le) hx.1.le
  have d:=mlR (mlR le hy.2.1.le) hx.1.le
  linarith only[q,t,d]
 have p:=mps (mps hv hx.2.1) hy.1
 have z:1<7*V m:=by have:=V_pos m;omega
 have k:=mtR z p
 have f:v*x.a*y.b<=|v*x.a*y.b-u*y.a*x.b|:=
  ltr (by linarith only[e]) (neg_le_abs _)
 exact ltt (min_le_left _ _) (tlt (by simpa using k)
  (mlL f (by omega)))
def Wide(m:ℕ) (a b:ℤ):Prop:=min a b<7*V m*|a-b|
lemma wide_scale{s:ℤ} (hs:0< s):
  Wide m (s*u) (s*v)↔Wide m u v:=by
 have scaled:min (s*u) (s*v)=s*min u v:=by
  rcases le_total u v with h | h
  ·rw[min_eq_left (mlL h hs.le),min_eq_left h]
  ·rw[min_eq_right (mlL h hs.le),min_eq_right h]
 unfold Wide
 rw[scaled,←mul_sub,abs_mul,abs_of_pos hs,show 7*V m*(s*|u-v|)=s*(7*V m*|u-v|) by ring]
 exact⟨fun h=>ltL h hs.le,fun h=>mtL h hs⟩
lemma Relative.raw(h:Relative m u v (code m l a) (code m r b))
  {S:ℤ} (hs:0< S):
  Wide m (v*l*a.p*(S*b.q)) (u*r*b.p*(S*a.q)):=by
 have p:0<(8*V m)^2:=pow_pos (by have:=V_pos m;omega) _
 have f:Wide m ((8*V m)^2*(v*l*a.p*b.q)) ((8*V m)^2*(u*r*b.p*a.q)):=by
  change Wide m (v*(code m l a).a*(code m r b).b)
   (u*(code m r b).a*(code m l a).b) at h
  simp only[code,mark] at h
  convert h using 1<;>ring
 have g:=(wide_scale hs).mpr ((wide_scale p).mp f)
 convert g using 1<;>ring
lemma Wide.ne(h:Wide m u v) (p:0< u):u≠v:=by
 rintro rfl
 unfold Wide at h
 simp only[min_self,sub_self,abs_zero,mul_zero] at h
 omega
end Chs
namespace Chs
open St
lemma V_lower(m:ℕ):(2:ℤ)^m<=V m:=by
 induction m with
 | zero=>decide
 | succ m ih=>
  have d:=(dUp (m+1)).2.2
  have p:=V_pos m
  rw[pow_succ]
  unfold V at*
  omega
lemma pow_square(t:ℕ) (ht:4<=t):t^2<=2^t:=by
 induction t,ht using Nat.le_induction with
 | base=>decide
 | succ k hk ih=>
  rw[pow_succ (2:ℕ) k]
  nlinarith
end Chs
namespace Chs
open Finset St
variable{ι:Type} {m H budget:ℕ} {I:Fs ι} {K L:ℤ} {C:ℕ->St.Rates}
 {f:ι->Mini}
structure Stock(m H:ℕ) (C:ℕ->St.Rates) (I:Fs ι) (f:ι->Mini):Prop where
 good:∀i∈I,(f i).Good m C
 sep:∀i∈I,∀j∈I,i≠j->
  ∀x∈(f i).labels m C,∀y∈(f j).labels m C,Separated m H x y
def reserve(m H:ℕ) (C:ℕ->St.Rates) (I:Fs ι) (f:ι->Mini):Fs Mark:=
 I.biUnion fun i=>(ratios m H×ˢ(f i).labels m C).image fun p=>scaled p.1 p.2
def stockCost(m H:ℕ) (C:ℕ->St.Rates) (n:ℕ):=
 n*(coverCost m H*(27*strips*m*(palSet C).card))
lemma Stock.size(h:Stock m H C I f):
  (reserve m H C I f).card<=stockCost m H C I.card:=by
 unfold reserve
 refine cBu.trans ?_
 calc
  _<=∑_i∈I,(coverCost m H*(27*strips*m*(palSet C).card)):=by
   apply sLe
   intro i hi
   refine cIm.trans ?_
   rw[cPr]
   exact nml (cover_size m H) (h.good i hi).cost
  _=_:=by rw[sCt,smul_eq_mul];rfl
lemma Stock.pos(h:Stock m H C I f) (ht:Tpl K L C):
  ∀y∈reserve m H C I f,0< y.b:=by
 intro y hy
 obtain⟨i,hi,z⟩:=mBU.mp hy
 obtain⟨⟨r,x⟩,p,rfl⟩:=mIm.mp z
 obtain⟨hr,hx⟩:=mPr.mp p
 exact mps (mFi.mp hr).2.2 ((h.good i hi).range ht hx).1
lemma reserve_mem{i:ι} (hi:i∈I) {x:Mark} (hx:x∈(f i).labels m C)
  {r:Ratio} (hr:r∈ratios m H):scaled r x∈reserve m H C I f:=
 mBU.mpr ⟨i,hi,mIm.mpr ⟨(r,x),mPr.mpr ⟨hr,hx⟩,rfl⟩⟩
lemma Seeds.stock(h:Seeds m K L C budget)
  (cost:stockCost m H C I.card<=budget):∃f,Stock m H C I f:=by
 classical
 induction I using Finset.induction_on with
 | empty=>exact⟨fun _=>default,⟨by simp,by simp⟩⟩
 | @insert i I hi ih=>
  have le:stockCost m H C I.card<=budget:=by
   refine ltr ?_ cost
   unfold stockCost
   rw[card_insert_of_notMem hi]
   exact nmR _ (by omega)
  obtain⟨f,hf⟩:=ih le
  obtain⟨z,hz,out⟩:=h.pick _ (hf.size.trans le) (hf.pos h.temp)
  have sep(j:ι) (hj:j∈I) (x:Mark) (hx:x∈z.labels m C)
    (y:Mark) (hy:y∈(f j).labels m C):Separated m H x y:=by
   have free:Clear m H x y:=fun r hr=>out x hx _ (reserve_mem hj hy hr)
   exact free.separated (hz.range h.temp hx) ((hf.good j hj).range h.temp hy)
  have ne(j:ι) (hj:j∈I):j≠i:=fun e=>hi (e ▸ hj)
  refine⟨fun j=>if j=i then z else f j,⟨?_,?_⟩⟩
  ·intro j hj
   rcases mIn.mp hj with rfl | hj
   ·simpa only[if_true] using hz
   ·simp only[if_neg (ne _ hj)]
    exact hf.good j hj
  ·intro j hj k hk diff x hx y hy
   rcases mIn.mp hj with hj | hj<;>rcases mIn.mp hk with hk | hk
   ·exact(diff (hj.trans hk.symm)).elim
   ·subst j
    simp only[if_true] at hx
    simp only[if_neg (ne _ hk)] at hy
    exact sep k hk x hx y hy
   ·subst k
    simp only[if_neg (ne _ hj)] at hx
    simp only[if_true] at hy
    exact(sep j hj y hy x hx).symm
   ·simp only[if_neg (ne _ hj)] at hx
    simp only[if_neg (ne _ hk)] at hy
    exact hf.sep j hj k hk diff x hx y hy
end Chs
namespace Chs
open Finset St
def reserveBudget(m H n:ℕ) (C:ℕ->St.Rates):=
 stockCost m H C (n*panels m)
def budgetFactor(H n:ℕ) (C:ℕ->St.Rates):=
 n*(19*strips)*((3+2*H^2+H)*(2*H+1)^4)*(27*strips*(palSet C).card)
def testFactor(H n:ℕ) (C:ℕ->St.Rates):=
 let p:=3*strips*(palSet C).card
 p*(budgetFactor H n C+p)
def roomFactor(H n:ℕ) (C:ℕ->St.Rates):ℤ:=18*(testFactor H n C:ℤ)+1
variable{m:ℕ}
lemma cover_linear(hm:1<=m) (H:ℕ):
  coverCost m H<=((3+2*H^2+H)*(2*H+1)^4)*m:=by
 have h:=nmL (2*H^2+H+1) hm
 have q:cutoff m H+1<=(3+2*H^2+H)*m:=by
  unfold cutoff
  linarith only[h]
 calc
  _<=(3+2*H^2+H)*m*(2*H+1)^4:=nmR _ q
  _=_:=by ring
lemma budget_cube(hm:1<=m) (H n:ℕ) (C:ℕ->St.Rates):
  reserveBudget m H n C<=budgetFactor H n C*m^3:=by
 unfold reserveBudget stockCost
 refine(nmL _ (nmR _ (cover_linear hm H))).trans ?_
 unfold panels budgetFactor
 exact le_of_eq (by ring)
lemma test_fourth(hm:1<=m) (H n:ℕ) (C:ℕ->St.Rates):
  checks m strips C (reserveBudget m H n C)<=testFactor H n C*m^4:=by
 let p:=3*strips*(palSet C).card
 have a:slotCap m strips C=p*m:=by unfold slotCap p;ring
 have b:slotCap m strips C<=p*m^3:=by
  rw[a]
  apply nmL
  simpa only[pow_one] using plR hm (show 1<=3 by decide)
 unfold checks
 refine(nmL _ (Nat.add_le_add (budget_cube hm H n C) b)).trans ?_
 rw[a]
 change p*m*(budgetFactor H n C*m^3+p*m^3)<=p*(budgetFactor H n C+p)*m^4
 exact le_of_eq (by ring)
lemma enoughChecks(hm:1<=m) (H n:ℕ) (C:ℕ->St.Rates):
  18*(checks m strips C (reserveBudget m H n C):ℤ)< roomFactor H n C*(m:ℤ)^4:=by
 have c:(checks m strips C (reserveBudget m H n C):ℤ)<=(testFactor H n C:ℤ)*(m:ℤ)^4:=by
  exact_mod_cast test_fourth hm H n C
 have p:0<(m:ℤ)^4:=pow_pos (by omega) _
 unfold roomFactor
 linarith only[c,p]
end Chs
namespace Chs
open Finset St
open Pt (Rect Test mass)
abbrev Sheet:=ℕ->Mini
abbrev SheetId:=Σ _:ℕ,CId
def sheet(m:ℕ) (f:Sheet):Fs SheetId:=
 (range (panels m)).sigma fun i=>(f i).squares m
def shiftRight(r:Rect) (d:ℤ):Rect:=⟨d+r.l,d+r.r,r.b,r.t⟩
def sBox(m:ℕ) (f:Sheet) (i:SheetId):Rect:=
 shiftRight ((f i.1).rect m i.2) ((i.1:ℤ)*(8*V m))
def sLen(m:ℕ) (f:Sheet) (i:SheetId):ℤ:=(f i.1).side m i.2
def sIdx(i:SheetId):ℕ:=copy i.2
def Whole(m:ℕ) (C:ℕ->St.Rates) (f:Sheet):Prop:=
 ∀i< panels m,(f i).Good m C
variable{m:ℕ} {C:ℕ->St.Rates} {f:Sheet}
lemma Whole.cover(h:Whole m C f) (φ:Test):
  (∑i∈sheet m f,mass φ (sBox m f i))=mass φ ⟨0,span m,0,span m⟩:=by
 let b:=fun i:ℕ=>φ ((i:ℤ)*(8*V m)) 0-φ ((i:ℤ)*(8*V m)) (span m)
 have step(j:ℕ) (hj:j∈range (panels m)):
   (∑i∈(f j).squares m,mass φ (sBox m f ⟨j,i⟩))=b j-b (j+1):=by
  let ψ:Test:=fun x y=>φ ((j:ℤ)*(8*V m)+x) y
  have c:=(h j (mRg.mp hj)).cover ψ
  change (∑i∈(f j).squares m,mass ψ ((f j).rect m i))=_
  rw[c]
  have next:(((j+1:ℕ):ℤ)*(8*V m))=(j:ℤ)*(8*V m)+8*V m:=by push_cast;ring
  simp only[mass,b,ψ,add_zero,next]
  ring
 rw[sheet,sum_sigma,sCg rfl step,sum_range_sub' b]
 simp only[mass,b,Int.natCast_zero,zero_mul,span]
 ring
lemma Whole.raw(h:Whole m C f) {i:SheetId} (hi:i∈sheet m f):
  V m<=sLen m f i∧sLen m f i<=7*V m∧sIdx i<112∧
  (sBox m f i).r-(sBox m f i).l=sLen m f i∧
  (sBox m f i).t-(sBox m f i).b=sLen m f i:=by
 obtain⟨hp,hc⟩:=mSi.mp hi
 obtain⟨w,t,a,b,k⟩:=(h i.1 (mRg.mp hp)).bounds hc
 refine⟨a,b,k,?_,t⟩
 simp only[sBox,shiftRight,sLen]
 linarith
lemma Whole.square(h:Whole m C f) (i:SheetId) (hi:i∈sheet m f):
  0< sLen m f i∧
  (sBox m f i).r-(sBox m f i).l=sLen m f i∧
  (sBox m f i).t-(sBox m f i).b=sLen m f i:=
 ⟨(V_pos m).trans_le (h.raw hi).1,(h.raw hi).2.2.2⟩
lemma Whole.card(h:Whole m C f):
  (sheet m f).card=panels m*(strips*(8*(14*m+1))):=by
 rw[sheet,card_sigma]
 have e:=sum_const_nat (s:=range (panels m)) (f:=fun j=>((f j).squares m).card)
  (m:=strips*(8*(14*m+1))) (fun j hj=>(h j (mRg.mp hj)).card)
 rwa [cRg] at e
end Chs
namespace Chs
open Finset St
variable{ι:Type} {m H budget:ℕ} {I:Fs ι} {K L:ℤ} {C:ℕ->St.Rates}
 {f:ι->Sheet} {i j:ι} {p q:SheetId} {a b:Rate} {u v:ℤ}
def Catalog(m H:ℕ) (C:ℕ->St.Rates) (I:Fs ι) (f:ι->Sheet):Prop:=
 Stock m H C (I×ˢrange (panels m)) (fun z=>f z.1 z.2)
lemma Seeds.catalog(h:Seeds m K L C budget)
  (cost:stockCost m H C (I.card*panels m)<=budget):
  ∃f,Catalog m H C I f:=by
 have c:stockCost m H C (I×ˢrange (panels m)).card<=budget:=by
  rwa [cPr,cRg]
 obtain⟨y,hy⟩:=h.stock c
 exact⟨fun i j=>y (i,j),hy⟩
lemma Catalog.whole(h:Catalog m H C I f) (hi:i∈I):Whole m C (f i):=
 fun k hk=>Stock.good h (i,k) (mPr.mpr ⟨hi,mRg.mpr hk⟩)
lemma Whole.markRange(temp:Tpl K L C) {g:Sheet} (w:Whole m C g)
  (hp:p∈sheet m g) (ha:a∈C (sIdx p)):
  MarkRange m (code m (sLen m g p) a):=by
 obtain⟨lo,up,cp,_⟩:=w.raw hp
 exact code_range lo up (temp.valid _ cp _ ha)
lemma Whole.apart(temp:Tpl K L C) (wide:1600*K*K<8*V m)
  {g:Sheet} (w:Whole m C g) (hp:p∈sheet m g) (hq:q∈sheet m g)
  (ha:a∈C (sIdx p)) (hb:b∈C (sIdx q))
  (lane:p.1=q.1) (diff:p=q->a.p*b.q≠b.p*a.q):
  Apart (code m (sLen m g p) a) (code m (sLen m g q) b):=by
 rcases p with⟨r,p⟩
 rcases q with⟨t,q⟩
 change r=t at lane
 subst t
 by_cases eq:p=q
 ·subst q
  obtain⟨lo,_,cp,_⟩:=w.raw hp
  exact same_position_apart wide lo (temp.valid _ cp _ ha) (temp.valid _ cp _ hb) (diff rfl)
 ·obtain⟨hr,hp⟩:=mSi.mp hp
  exact(w r (mRg.mp hr)).different temp wide hp (mSi.mp hq).2 eq ha hb
lemma Catalog.relative(h:Catalog m H C I f) (temp:Tpl K L C)
  (wide:1600*K*K<8*V m) (hi:i∈I) (hj:j∈I)
  (hp:p∈sheet m (f i)) (hq:q∈sheet m (f j))
  (ha:a∈C (sIdx p)) (hb:b∈C (sIdx q))
  (route:Route H u v) (common:i=j->u=v)
  (diff:i=j->p=q->a.p*b.q≠b.p*a.q):
  Relative m u v (code m (sLen m (f i) p) a) (code m (sLen m (f j) q) b):=by
 by_cases lane:(i,p.1)=(j,q.1)
 ·obtain⟨rfl,laneEq⟩:=Prod.mk.inj lane
  have eq:=common rfl
  subst u
  have w:=h.whole hi
  exact separatedEqual (w.apart temp wide hp hq ha hb laneEq (diff rfl))
   (w.markRange temp hp ha) (w.markRange temp hq hb) route.2.1
 ·obtain⟨ip,cp⟩:=mSi.mp hp
  obtain⟨jq,cq⟩:=mSi.mp hq
  have xp:=Mini.label (y:=f i p.1) (i:=p.2) cp ha
  have xq:=Mini.label (y:=f j q.1) (i:=q.2) cq hb
  exact Stock.sep h _ (mPr.mpr ⟨hi,ip⟩) _ (mPr.mpr ⟨hj,jq⟩)
   lane _ xp _ xq u v route
end Chs
namespace Chs
open Finset St
def growthCost(K b:ℤ):=4800*K^2+3200*K^2*b+overhead K*b^6
lemma growthBounds{m:ℕ} {K b:ℤ}
  (hm:1<=m) (hb:1<=b) (h:growthCost K b*(m:ℤ)^24<=V m):
  4800*K*K<=8*V m∧Room m K (8*V m) (b*(m:ℤ)^4):=by
 have p:1<=(m:ℤ):=by omega
 have u:1<=(m:ℤ)^4:=one_le_pow₀ p
 have q:1<=(m:ℤ)^24:=one_le_pow₀ p
 have t:(m:ℤ)^4<=(m:ℤ)^24:=plR p (by decide)
 have g:=(overheadBounds K).1
 have first:0<=4800*K^2:=by positivity
 have second:0<=3200*K^2*b:=by positivity
 have third:0<=overhead K*b^6:=by positivity
 have n:=(V_pos m).le
 have x:=mlL q first
 have y:=mlL t second
 have z:=mnn third (show 0<=(m:ℤ)^24 by omega)
 have r:=mnn second (show 0<=(m:ℤ)^4 by omega)
 unfold growthCost at h
 refine⟨?_,one_le_mul_of_one_le_of_one_le hb u,?_,?_⟩
 ·linarith only[h,n,x,y,z,r]
 ·linarith only[h,n,x,y,z,first]
 ·linarith only[h,x,y,r,first]
variable{ι:Type} {K L:ℤ} {C:ℕ->St.Rates}
end Chs
namespace Chs
open Finset St
variable{ι:Type} {I:Fs ι}
def keys(I:Fs ι):=I×ˢrange 128×ˢrange 3
def key(t:ι) (p:Gd.Tag):=(t,p.1%128,p.2)
def book(f:ι×ℕ×ℕ->Sheet) (t:ι) (p:Gd.Tag):=f (key t p)
variable{m n:ℕ} {K L S A B A' B':ℤ} {C:ℕ->St.Rates}
 {f:ι×ℕ×ℕ->Sheet} {t t':ι} {p q:Gd.Tag}
 {i j:SheetId} {a b:Rate}
set_option maxRecDepth 4096 in
lemma key_mem(ht:t∈I) (p:Gd.Tag) (hp:p.2<3):key t p∈keys I:=
 by
  simp only[keys,key,mPr,mRg]
  exact⟨ht,Nat.mod_lt _ (by decide),hp⟩
lemma key_local(d:p.1<=q.1+64) (e:q.1<=p.1+64)
  (same:key t p=key t' q):t=t'∧p=q:=by
 obtain⟨h,k⟩:=Prod.mk.inj same
 obtain⟨s,u⟩:=Prod.mk.inj k
 exact⟨h,Prod.ext (by omega) u⟩
lemma Catalog.bookWhole(h:Catalog m lCap C (keys I) f)
  (ht:t∈I) (hp:p∈Gd.zones A B n)
  (dim:Gd.D n<=A∧A<=Gd.D n+1):Whole m C (book f t p):=
 h.whole (key_mem ht p (zoneShape dim.1 dim.2 hp).1)
lemma Catalog.grid(h:Catalog m lCap C (keys I) f)
  (temp:Tpl K L C) (hK:K<=2^31) (wide:1600*K*K<8*V m)
  (ht:t∈I) (ht':t'∈I)
  (dim:Gd.D n<=A∧A<=Gd.D n+1) (dim':Gd.D n<=A'∧A'<=Gd.D n+1)
  (cons:t=t'->A=A'∧B=B')
  (hp:p∈Gd.zones A B n) (hq:q∈Gd.zones A' B' n)
  (hi:i∈sheet m (book f t p)) (hj:j∈sheet m (book f t' q))
  (ha:a∈C (sIdx i)) (hb:b∈C (sIdx j))
  (diff:t=t'->p=q->i=j->a.p*b.q≠b.p*a.q):
  Relative m (Gd.length A' B' n q) (Gd.length A B n p)
   (code m (sLen m (book f t p) i) a) (code m (sLen m (book f t' q) j) b):=by
 obtain⟨pi,pu⟩:=zoneShape dim.1 dim.2 hp
 obtain⟨qi,qu⟩:=zoneShape dim'.1 dim'.2 hq
 have left:=h.bookWhole ht hp dim
 have right:=h.bookWhole ht' hq dim'
 have x:=left.markRange temp hi ha
 have y:=right.markRange temp hj hb
 have x0:=code_lower (left.raw hi).1 (temp.valid _ (left.raw hi).2.2.1 _ ha)
 have y0:=code_lower (right.raw hj).1 (temp.valid _ (right.raw hj).2.2.1 _ hb)
 by_cases d:p.1<=q.1+64
 ·by_cases e:q.1<=p.1+64
  ·refine h.relative temp wide (key_mem ht p pi) (key_mem ht' q qi) hi hj ha hb
    (qu.route pu e d) ?_ ?_
   ·intro eq
    obtain⟨r,s⟩:=key_local d e eq
    rw[(cons r).1,(cons r).2,s]
   ·intro eq
    obtain⟨r,s⟩:=key_local d e eq
    exact diff r s
  ·exact(dominant y x x0 qu.pos (pu.order qu hK (by omega))).symm
 ·exact dominant x y y0 pu.pos (qu.order pu hK (by omega))
lemma Catalog.cross(h:Catalog m lCap C (keys I) f)
  (temp:Tpl K L C) (hK:K<=2^31) (wide:1600*K*K<8*V m) (hs:0< S)
  (ht:t∈I) (ht':t'∈I)
  (dim:Gd.D n<=A∧A<=Gd.D n+1) (dim':Gd.D n<=A'∧A'<=Gd.D n+1)
  (cons:t=t'->A=A'∧B=B')
  (hp:p∈Gd.zones A B n) (hq:q∈Gd.zones A' B' n)
  (hi:i∈sheet m (book f t p)) (hj:j∈sheet m (book f t' q))
  (ha:a∈C (sIdx i)) (hb:b∈C (sIdx j))
  (diff:t=t'->p=q->i=j->a.p*b.q≠b.p*a.q):
  Gd.length A B n p*sLen m (book f t p) i*a.p*(S*b.q)≠
   Gd.length A' B' n q*sLen m (book f t' q) j*b.p*(S*a.q):=by
 have gap:=h.grid temp hK wide ht ht' dim dim' cons hp hq hi hj ha hb diff
 have left:=h.bookWhole ht hp dim
 have right:=h.bookWhole ht' hq dim'
 have q:=temp.valid _ (right.raw hj).2.2.1 _ hb
 have p:=temp.valid _ (left.raw hi).2.2.1 _ ha
 have x:=(zoneShape dim.1 dim.2 hp).2.pos
 have y:=(left.square i hi).1
 unfold Rate.OK at p q
 exact(gap.raw hs).ne (mps (mps (mps x y) (by omega)) (mps hs (by omega)))
end Chs
namespace Chs
open Finset St
def sample(t:ℕ):ℕ:=6*2^t
lemma sample_upper(t:ℕ):sample t<=2^(t+3):=by
 rw[pow_add]
 unfold sample
 omega
lemma sample_large{A:ℤ} {N t:ℕ} (ht:A.toNat+N+100<=t):
  N<=sample t∧(sample t)%2=0∧(sample t+1)%3≠0∧
  A*(sample t:ℤ)^24<=V (sample t):=by
 have h:=pow_square t (by omega)
 have power:25*t+72<=sample t:=by
  unfold sample
  have t100:100<=t:=by omega
  nlinarith
 have a:A<=(2:ℤ)^t:=by
  have p:t<=2^t:=by nlinarith
  exact ltr (show A<=(t:ℤ) by omega) (by exact_mod_cast p)
 have b:(sample t:ℤ)<=(2:ℤ)^(t+3):=by exact_mod_cast sample_upper t
 refine⟨by omega,by unfold sample;omega,by unfold sample;omega,?_⟩
 calc
  _<=(2:ℤ)^t*((2:ℤ)^(t+3))^24:=mll a
   (plL (inn _) b 24) (by positivity) (by positivity)
  _=(2:ℤ)^(25*t+72):=by rw[←pow_mul,←pow_add,show t+(t+3)*24=25*t+72 by omega]
  _<=(2:ℤ)^(sample t):=plR (by decide) power
  _<=V (sample t):=V_lower _
def exponent(K:ℤ) (C:ℕ->St.Rates) (H n N:ℕ):ℕ:=
 (growthCost K (roomFactor H n C)).toNat+(N+10000000000000)+100
lemma fixedBooks{ι:Type} {K L:ℤ} {C:ℕ->St.Rates} (temp:Tpl K L C)
  (I:Fs ι) {N t:ℕ} (ht:exponent K C lCap (keys I).card N<=t):
  N<=sample t∧sample t<=2^(t+3)∧V (sample t)<=4^(2*sample t)∧
  1600*K*K<8*V (sample t)∧
  ∃f:ι×ℕ×ℕ->Sheet,Catalog (sample t) lCap C (keys I) f:=by
 let H:=lCap
 let n:=(keys I).card
 have bp:1<=roomFactor H n C:=by unfold roomFactor;omega
 obtain⟨hm,he,ho,g⟩:=sample_large (A:=growthCost K (roomFactor H n C))
  (N:=N+10000000000000) ht
 obtain⟨wide,room⟩:=growthBounds (by omega) bp g
 have h:Seeds (sample t) K L C (reserveBudget (sample t) H n C):=
  ⟨by omega,he,ho,temp,wide,_,enoughChecks (by omega) H n C,room⟩
 exact⟨by omega,sample_upper _,modulus_upper _,h.wide',h.catalog (le_refl _)⟩
end Chs
namespace Gd
open Finset Pt Mo
open Ch (AT)
open St (Rate)
variable{d h r S T Q:ℤ} {P:ℕ}
lemma Edge.pos(g:Setup d S h r T) {x:Edge} (v:x.Valid):0< x.len d h r:=by
 have w:0< d*h-r:=by
  have e:=g.length_pos .plain
  rw[Leg.unroll] at e
  simpa[Leg.extra,Leg.carry] using e
 have a:0< x.p:=v.1
 have b:0< h:=by
  have hp:=g.denom
  have t:=g.threshold
  have s:=g.large
  have z:0< S*(T+3):=by positivity
  omega
 unfold Edge.len
 positivity
def unitBox(x y:Leg) (d r h:ℤ):=pBox (x.len d h r) (y.len d h r)
namespace Slab
variable{w:Slab}
lemma corners(v:w.Valid) (d h r:ℤ) (F:Test):
  (∑i∈w.cells,mass F (w.region d h r i))=mass F (w.frame d h r):=by
 let vX(i j:ℕ):=F (w.x.cut d h r i) (w.y.cut d h r j)
 let stripe(i:ℕ):=vX i 0-vX i w.y.count
 have step(i j:ℕ):
   mass F (w.region d h r (i,j))=
    (vX i j-vX (i+1) j)-(vX i (j+1)-vX (i+1) (j+1)):=by
  simp only[vX,region,mass]
  ring
 have run(i:ℕ):(∑j∈range w.y.count,mass F (w.region d h r (i,j)))=
   stripe i-stripe (i+1):=by
  simp only[step]
  rw[sum_range_sub' (fun j=>vX i j-vX (i+1) j)]
  unfold stripe
  ring
 rw[cells,sum_product]
 simp only[run]
 rw[sum_range_sub' stripe]
 simp only[stripe,vX,Edge.start,Edge.finish v.1,Edge.finish v.2.1,frame,pBox,mass]
 ring
lemma partition(v:w.Valid) (g:Setup d S h r T):
  Tiling w.cells (w.region d h r) (w.frame d h r):=by
 refine byCuts _ _ _ ⟨Edge.pos g v.1,Edge.pos g v.2.1⟩ ?_ (corners v d h r)
 intro i hi
 have e:=w.x.step d h r i.1
 have f:=w.y.step d h r i.2
 have a:=g.length_pos (w.x.kind i.1)
 have b:=g.length_pos (w.y.kind i.2)
 simp only[region,Rect.Proper]
 omega
lemma orient{i:UnitId} {A:Ns}
  (u:Pck A (unitBox (w.first i) (w.second i) d r h)):
  Pck A (w.region d h r i):=by
 have a:=w.x.step d h r i.1
 have b:=w.y.step d h r i.2
 by_cases e:w.straight i
 ·simp only[first,second,if_pos e,unitBox] at u
  exact packed_move u a b
 ·simp only[first,second,if_neg e,unitBox] at u
  exact packed_move u.transpose a b
lemma gather{A:UnitId->Fs AT} {R:UnitId->St.Rates}
  (v:w.Valid) (g:Setup d S h r wide) (large:16*Q*Q<=h-1)
  (apart:Distinct w.cells R)
  (parts:∀i∈w.cells,Series (period S P) (R i) d h r Q (A i)
   (unitBox (w.first i) (w.second i) d r)):
  Series (period S P) (w.cells.biUnion R) d h r Q (w.cells.biUnion A)
   (fun j=>w.frame d j r):=by
 apply combine (z:=fun i j=>w.region d j r i) g large apart
 ·intro i hi
  exact⟨(parts i hi).valid,fun m=>orient ((parts i hi).packed m)⟩
 ·intro m
  exact partition v (period_shift g P m)
end Slab
end Gd
namespace Gd
open Pt Finset
open Ch (AT Vpth Paths)
open St (Rate)
def roof(S:ℤ):=S*(2:ℤ)^31
def palSet(C:ℕ->St.Rates):=(range 112).biUnion C
variable{ι:Type} {S d h r:ℤ} {P:ℕ} {x y:Leg}
 {C:ℕ->St.Rates} {s:Fs ι} {z:ι->Rect} {a:ι->ℤ} {copy:ι->ℕ}
def localRates(S:ℤ) (C:ℕ->St.Rates) (a:ι->ℤ) (copy:ι->ℕ) (i:ι):=
 (C (copy i)).image (ratio S (a i))
lemma rates_count(S:ℤ) (C:ℕ->St.Rates) (a:ι->ℤ)
  (bound:∀i∈s,copy i<112):
  (s.biUnion (localRates S C a copy)).card<=s.card*(palSet C).card:=by
 have one(i:ι) (hi:i∈s):
   (localRates S C a copy i).card<=(palSet C).card:=by
  unfold localRates
  apply cIm.trans
  apply cLc
  exact fun _ hu=>mBU.mpr ⟨copy i,mRg.mpr (bound i hi),hu⟩
 calc
  _<=∑i∈s,(localRates S C a copy i).card:=cBu
  _<=∑_i∈s,(palSet C).card:=sLe one
  _=_:=by simp
lemma cellSeries(g:Setup d S h r wide) (paths:Paths P C) (ok:Leg.Normal x y)
  (c:Cuts s z a (x.size d*S) (y.size d*S)) (i:ι) (hi:i∈s) (hc:copy i<112):
  ∃A:Fs AT,A.card<=1220∧
   Series (period S P) (localRates S C a copy i) d h r (roof S) A
    (fun j=>piece x y d S (z i) j r):=by
 have w:=(g.panel ok c).2 i hi
 obtain⟨p,e,f⟩:=c.square i hi
 obtain⟨A,num,valid,cov⟩:=table g paths hc w p e f
 refine⟨A,num,?_,cov⟩
 intro u hu
 have b:=valid u hu
 refine⟨b,?_⟩
 obtain⟨v,hv,eq⟩:=mIm.mp b.2.2.1
 have q:=paths.templates.valid _ hc _ hv
 have pos:0< v.q:=by unfold St.Rate.OK at q;omega
 rw[←eq]
 exact⟨mps g.denom pos,mlL q.2.2 g.denom.le⟩
lemma unitSeries(g:Setup d S h r wide) (paths:Paths P C) (ok:Leg.Normal x y)
  (c:Cuts s z a (x.size d*S) (y.size d*S)) (bound:∀i∈s,copy i<112)
  (large:16*roof S*roof S<=h-1)
  (apart:Distinct s (localRates S C a copy)):
  ∃A:Fs AT,A.card<=s.card*1220∧
   Series (period S P) (s.biUnion (localRates S C a copy)) d h r (roof S) A
    (unitBox x y d r):=by
 classical
 have one(i:ι) (hi:i∈s):=cellSeries g paths ok c i hi (bound i hi)
 let F:=fun i=>if hi:i∈s then Classical.choose (one i hi) else ∅
 have data(i:ι) (hi:i∈s):(F i).card<=1220∧
   Series (period S P) (localRates S C a copy i) d h r (roof S) (F i)
    (fun j=>piece x y d S (z i) j r):=by
  simp only[F,dif_pos hi]
  exact Classical.choose_spec (one i hi)
 refine⟨s.biUnion F,union_bound (fun i hi=>(data i hi).1),?_⟩
 apply combine (z:=fun i j=>piece x y d S (z i) j r) g large apart
  (fun i hi=>(data i hi).2)
 intro m
 exact((period_shift g P m).panel ok c).1
structure Scale(n:ℕ) (S:ℤ) (v:Rate):Prop where
 positive:0< v.q
 ceiling:v.q<=roof S
 lower:(2:ℤ)^n<=v.p
 upper:v.p<=(D n+1)*v.q
lemma localScale(paths:Paths P C) (hs:0< S) (n:ℕ)
  (a:ι->ℤ) (s:Fs ι) (bound:∀i∈s,copy i<112)
  (size:∀i∈s,(2:ℤ)^n<=a i∧a i<=(D n+1)*S)
  {v:Rate} (hv:v∈s.biUnion (localRates S C a copy)):Scale n S v:=by
 obtain⟨i,hi,hv⟩:=mBU.mp hv
 obtain⟨u,hu,rfl⟩:=mIm.mp hv
 have q:=paths.templates.valid _ (bound i hi) _ hu
 have p:0< u.q:=by unfold St.Rate.OK at q;omega
 have e:=size i hi
 have b:=tlt (show 0<(2:ℤ)^n by positivity) e.1
 refine⟨mps hs p,mlL q.2.2 hs.le,?_,?_⟩
 ·have t:=mlL q.1 b.le
  simp only[ratio]
  rw[mul_one] at t
  exact e.1.trans t
 ·change a i*u.p<=(D n+1)*(S*u.q)
  rw[←mul_assoc]
  exact mll e.2 q.2.1.le (by have:=q.1;omega) (b.le.trans e.2)
end Gd
namespace Gd
open Finset Pt
open Chs (Sheet SheetId sheet sBox sLen sIdx Whole span panels strips)
open St (Rate)
open Ch (AT Paths)
abbrev Site:=Σ _:Tag,SheetId
def sheetSize(m:ℕ):=panels m*(strips*(8*(14*m+1)))
def capacity(n m:ℕ):=(3*n+2)*sheetSize m
structure Layout where
 x:Leg
 y:Leg
 book:Tag->Sheet
namespace Layout
variable(l:Layout)
def A(n:ℕ):=l.x.size (D n)
def B(n:ℕ):=l.y.size (D n)
def wall(n:ℕ):=zones (l.A n) (l.B n) n
def coarseLength(n:ℕ):=length (l.A n) (l.B n) n
def cells(n m:ℕ):Fs Site:=
 (l.wall n).sigma fun p=>sheet m (l.book p)
def pos(n m:ℕ):Site->Rect:=
 insertAt (span m) (coarse (l.A n) (l.B n) n) (l.coarseLength n)
  (fun p=>sBox m (l.book p))
def side(n m:ℕ):Site->ℤ:=
 productSide (l.coarseLength n) (fun p=>sLen m (l.book p))
def copy(i:Site):=sIdx i.2
def localTable(n m:ℕ) (C:ℕ->St.Rates):=
 localRates (span m) C (l.side n m) copy
def rates(n m:ℕ) (C:ℕ->St.Rates):=
 (l.cells n m).biUnion (l.localTable n m C)
structure Prepared(n m:ℕ) (C:ℕ->St.Rates):Prop where
 normal:Leg.Normal l.x l.y
 sheets:∀p∈l.wall n,Whole m C (l.book p)
namespace Prepared
variable{l} {m n P:ℕ} {C:ℕ->St.Rates} {h r:ℤ}
lemma cuts(ok:l.Prepared n m C) (hs:0< span m):
  Cuts (l.cells n m) (l.pos n m) (l.side n m) (l.A n*span m) (l.B n*span m):=by
 refine Cuts.compose (lay ok.normal n) hs ?_
 intro p hp
 have f:=ok.sheets p hp
 exact⟨hs,hs,f.square,f.cover⟩
lemma slots(ok:l.Prepared n m C):(l.cells n m).card<=capacity n m:=by
 rw[cells,card_sigma]
 have a:∀p∈l.wall n,(sheet m (l.book p)).card=sheetSize m:=
  fun p hp=>(ok.sheets p hp).card
 rw[sum_const_nat a]
 exact nmR _ (levels ok.normal n).1
lemma copybound(ok:l.Prepared n m C) (i:Site) (hi:i∈l.cells n m):copy i<112:=by
 obtain⟨hp,hj⟩:=mSi.mp hi
 exact((ok.sheets _ hp).raw hj).2.2.1
lemma marks(ok:l.Prepared n m C):(l.rates n m C).card<=capacity n m*(palSet C).card:=by
 exact(rates_count (span m) C (l.side n m) ok.copybound).trans
  (nmR _ ok.slots)
lemma sizes(ok:l.Prepared n m C) (hs:0< span m) (i:Site) (hi:i∈l.cells n m):
  (2:ℤ)^n<=l.side n m i∧l.side n m i<=(D n+1)*span m:=by
 obtain⟨hp,hj⟩:=mSi.mp hi
 have a:=(levels ok.normal n).2 i.1 hp
 have p:=((ok.sheets _ hp).square i.2 hj).1
 have b:=(ok.cuts hs).bounds i hi
 have c:=l.x.scale (D n)
 refine⟨?_,b.2.1.trans (mlR c.2 hs.le)⟩
 have q:=tlt (show 0<(2:ℤ)^n by positivity) a.1
 have f:=mlL
  (show 1<=sLen m (l.book i.1) i.2 by omega) q.le
 rw[mul_one] at f
 exact a.1.trans f
lemma scale(ok:l.Prepared n m C) (paths:Paths P C) (hs:0< span m) {v:Rate}
  (hv:v∈l.rates n m C):Scale n (span m) v:=
 localScale paths hs n _ _ ok.copybound (ok.sizes hs) hv
lemma realise(ok:l.Prepared n m C) (paths:Paths P C) (g:Setup (D n) (span m) h r wide)
  (large:16*roof (span m)*roof (span m)<=h-1)
  (apart:Distinct (l.cells n m) (l.localTable n m C)):
  ∃F:Fs AT,F.card<=capacity n m*1220∧
   Series (period (span m) P) (l.rates n m C) (D n) h r (roof (span m)) F
    (unitBox l.x l.y (D n) r):=by
 obtain⟨F,num,data⟩:=
  unitSeries g paths ok.normal (ok.cuts g.denom) ok.copybound large apart
 exact⟨F,num.trans (nmR 1220 ok.slots),data⟩
end Prepared
end Layout
end Gd
namespace Gd
open Finset
open Chs (Sheet span)
open St (Rate)
open Ch (AT Paths)
abbrev Key(ι:Type):=Σ _:ι,UnitId
abbrev Atlas(ι:Type):=Key ι->Tag->Sheet
variable{ι:Type}
def aSet(I:Fs ι) (U:ι->Slab):Fs (Key ι):=
 I.sigma fun i=>(U i).cells
def layout(U:ι->Slab) (G:Atlas ι) (j:Key ι):Layout:=
 ⟨(U j.1).first j.2,(U j.1).second j.2,G j⟩
def slopes(U:ι->Slab) (G:Atlas ι) (n m:ℕ) (C:ℕ->St.Rates) (i:ι):=
 (U i).cells.biUnion fun t=>(layout U G ⟨i,t⟩).rates n m C
def sCap(n m:ℕ):=(8192*8192)*capacity n m
structure Batch(I:Fs ι) (U:ι->Slab) (G:Atlas ι) (n m:ℕ)
  (C:ℕ->St.Rates):Prop where
 valid:∀i∈I,(U i).Valid
 prepared:∀j∈aSet I U,(layout U G j).Prepared n m C
 fine:∀j∈aSet I U,Distinct ((layout U G j).cells n m)
  ((layout U G j).localTable n m C)
 units:Distinct (aSet I U) (fun j=>(layout U G j).rates n m C)
structure Certified(I:Fs ι) (U:ι->Slab) (G:Atlas ι) (n m P:ℕ)
  (C:ℕ->St.Rates) (h r:ℤ) (A:ι->Fs AT):Prop where
 size:∀i∈I,(A i).card<=sCap n m*1220
 plans:∀i∈I,Series (period (span m) P) (slopes U G n m C i)
  (D n) h r (roof (span m)) (A i) (fun j=>(U i).frame (D n) j r)
 disjoint:∀t:ℕ,(I:Set ι).PairwiseDisjoint (fun i=>rolls (A i) t)
variable{I:Fs ι} {U:ι->Slab} {G:Atlas ι} {n m P:ℕ}
  {C:ℕ->St.Rates} {h r:ℤ}
namespace Batch
lemma distinct(b:Batch I U G n m C):Distinct I (slopes U G n m C):=by
 intro i hi j hj ne u hu v hv
 obtain⟨s,hs,hu⟩:=mBU.mp hu
 obtain⟨t,ht,hv⟩:=mBU.mp hv
 apply b.units ⟨i,s⟩ (mSi.mpr ⟨hi,hs⟩) ⟨j,t⟩ (mSi.mpr ⟨hj,ht⟩) _ u hu v hv
 exact fun e=>ne (cgA Sigma.fst e)
lemma cell_distinct(b:Batch I U G n m C) (i:ι) (hi:i∈I):
  Distinct (U i).cells (fun t=>(layout U G ⟨i,t⟩).rates n m C):=by
 intro s hs t ht ne u hu v hv
 apply b.units ⟨i,s⟩ (mSi.mpr ⟨hi,hs⟩) ⟨i,t⟩ (mSi.mpr ⟨hi,ht⟩) _ u hu v hv
 exact fun e=>ne (cgA (fun j:Key ι=>j.2) e)
lemma marks(b:Batch I U G n m C) (i:ι) (hi:i∈I):
  (slopes U G n m C i).card<=sCap n m*(palSet C).card:=by
 unfold slopes
 calc
  _<=∑t∈(U i).cells,((layout U G ⟨i,t⟩).rates n m C).card:=cBu
  _<=∑_t∈(U i).cells,capacity n m*(palSet C).card:=
   sLe (fun t ht=>(b.prepared ⟨i,t⟩ (mSi.mpr ⟨hi,ht⟩)).marks)
  _=(U i).cells.card*(capacity n m*(palSet C).card):=by simp
  _<=_:=by
   rw[sCap,mul_assoc]
   exact nmR _ (Slab.bound (b.valid i hi))
lemma scale(b:Batch I U G n m C) (paths:Paths P C) (hs:0< span m) {i:ι} (hi:i∈I)
  {v:Rate} (hv:v∈slopes U G n m C i):Scale n (span m) v:=by
 obtain⟨t,ht,hv⟩:=mBU.mp hv
 exact(b.prepared ⟨i,t⟩ (mSi.mpr ⟨hi,ht⟩)).scale paths hs hv
lemma slab(b:Batch I U G n m C) (paths:Paths P C) (g:Setup (D n) (span m) h r wide)
  (large:16*roof (span m)*roof (span m)<=h-1) (i:ι) (hi:i∈I):
  ∃A:Fs AT,A.card<=sCap n m*1220∧
   Series (period (span m) P) (slopes U G n m C i) (D n) h r (roof (span m)) A
    (fun j=>(U i).frame (D n) j r):=by
 classical
 have one(t:UnitId) (ht:t∈(U i).cells):=
  (b.prepared ⟨i,t⟩ (mSi.mpr ⟨hi,ht⟩)).realise paths g large
   (b.fine ⟨i,t⟩ (mSi.mpr ⟨hi,ht⟩))
 let F:=fun t=>if ht:t∈(U i).cells then Classical.choose (one t ht) else ∅
 have spec(t:UnitId) (ht:t∈(U i).cells):(F t).card<=capacity n m*1220∧
   Series (period (span m) P) ((layout U G ⟨i,t⟩).rates n m C) (D n) h r (roof (span m))
    (F t) (unitBox ((U i).first t) ((U i).second t) (D n) r):=by
  simp only[F,dif_pos ht]
  exact Classical.choose_spec (one t ht)
 refine⟨(U i).cells.biUnion F,?_,Slab.gather (b.valid i hi) g large (b.cell_distinct i hi)
  (fun t ht=>(spec t ht).2)⟩
 apply(union_bound (fun t ht=>(spec t ht).1)).trans
 rw[sCap,mul_assoc]
 exact nmR _ (Slab.bound (b.valid i hi))
lemma realise(b:Batch I U G n m C) (paths:Paths P C) (g:Setup (D n) (span m) h r wide)
  (large:16*roof (span m)*roof (span m)<=h-1):
  ∃A,Certified I U G n m P C h r A:=by
 classical
 let A:=fun i=>if hi:i∈I then Classical.choose (b.slab paths g large i hi) else ∅
 have spec(i:ι) (hi:i∈I):(A i).card<=sCap n m*1220∧
   Series (period (span m) P) (slopes U G n m C i) (D n) h r (roof (span m))
    (A i) (fun j=>(U i).frame (D n) j r):=by
  simp only[A,dif_pos hi]
  exact Classical.choose_spec (b.slab paths g large i hi)
 exact⟨A,fun i hi=>(spec i hi).1,fun i hi=>(spec i hi).2,
  avoid (z:=fun i j=>(U i).frame (D n) j r) g large b.distinct
   (fun i hi=>(spec i hi).2)⟩
end Batch
end Gd
namespace Gd
open Finset Mo
open Chs (span)
open St (Rate)
open Ch (AT)
variable{ι:Type} {n m P:ℕ} {h r:ℤ}
 {I:Fs ι} {U:ι->Slab} {G:Atlas ι} {C:ℕ->St.Rates}
 {A:ι->Fs AT}
lemma Certified.family(c:Certified I U G n m P C h r A):
  ∃B:Fs AT,B.card<=I.card*(sCap n m*1220)∧
   (∀u∈B,Qlf (period (span m) P) (I.biUnion (slopes U G n m C))
    (D n) h r (roof (span m)) u)∧
   ∀k:ℕ,∃V:ι->Ns,rolls B k=I.biUnion V∧
    (I:Set ι).PairwiseDisjoint V∧
    ∀i∈I,Pck (V i) ((U i).frame (D n) (future (period (span m) P) h k) r):=by
 refine⟨I.biUnion A,union_bound c.size,?_,?_⟩
 ·intro u hu
  obtain⟨i,hi,hu⟩:=mBU.mp hu
  exact((c.plans i hi).valid u hu).mono (fun _ h=>mBU.mpr ⟨i,hi,h⟩)
 ·intro k
  exact⟨fun i=>rolls (A i) k,rolls_union _ _ _,c.disjoint k,
   fun i hi=>(c.plans i hi).packed k⟩
lemma Batch.family(b:Batch I U G n m C) (paths:Ch.Paths P C)
  (g:Setup (D n) (span m) h r wide) (large:16*roof (span m)*roof (span m)<=h-1):
  ∃B:Fs AT,B.card<=I.card*(sCap n m*1220)∧
   (∀u∈B,Qlf (period (span m) P) (I.biUnion (slopes U G n m C))
    (D n) h r (roof (span m)) u)∧
   ∀k:ℕ,∃V:ι->Ns,rolls B k=I.biUnion V∧
    (I:Set ι).PairwiseDisjoint V∧
    ∀i∈I,Pck (V i) ((U i).frame (D n) (future (period (span m) P) h k) r):=by
 obtain⟨_,c⟩:=b.realise paths g large
 exact c.family
end Gd
namespace Gd
open Finset
open St (Rate V V_pos)
open Ch (Paths)
open Chs (Sheet span sIdx sheet sLen keys book Catalog lCap)
abbrev Books(ι:Type):=Key ι×ℕ×ℕ->Sheet
variable{ι:Type} {I:Fs ι} {U:ι->Slab} {m P:ℕ}
  {C:ℕ->St.Rates} {f:Books ι}
structure Lib(I:Fs ι) (U:ι->Slab) (m:ℕ) (C:ℕ->St.Rates)
  (f:Books ι):Prop where
 valid:∀i∈I,(U i).Valid
 enough:1600*(2:ℤ)^31*(2:ℤ)^31<8*V m
 positive:0< span m
 catalog:Catalog m lCap C (keys (aSet I U)) f
namespace Lib
lemma ready(lib:Lib I U m C f) (n:ℕ) (j:Key ι) (hj:j∈aSet I U):
  (layout U (book f) j).Prepared n m C:=by
 have ok:=lib.valid j.1 (mSi.mp hj).1
 refine⟨Slab.normal ok j.2,?_⟩
 intro p hp
 exact lib.catalog.bookWhole hj hp ((layout U (book f) j).x.scale (D n))
lemma cross(lib:Lib I U m C f) (paths:Paths P C) (n:ℕ)
  {j k:Key ι} (hj:j∈aSet I U) (hk:k∈aSet I U)
  {p q:Site} (hp:p∈(layout U (book f) j).cells n m)
  (hq:q∈(layout U (book f) k).cells n m) (ne:j=k->p=q->False)
  {a b:Rate} (ha:a∈(layout U (book f) j).localTable n m C p)
  (hb:b∈(layout U (book f) k).localTable n m C q):
  a.p*b.q≠b.p*a.q:=by
 rcases p with⟨p,i⟩
 rcases q with⟨q,l⟩
 obtain⟨hp,hi⟩:=mSi.mp hp
 obtain⟨hq,hl⟩:=mSi.mp hq
 obtain⟨u,hu,rfl⟩:=mIm.mp ha
 obtain⟨v,hv,rfl⟩:=mIm.mp hb
 let L:=layout U (book f) j
 let R:=layout U (book f) k
 have con:j=k->L.A n=R.A n∧L.B n=R.B n:=by
  intro e
  simp only[L,R,e,and_self]
 apply lib.catalog.cross (A:=L.A n) (B:=L.B n) (A':=R.A n) (B':=R.B n)
  (n:=n) (a:=u) (b:=v) paths.templates le_rfl lib.enough lib.positive
  hj hk (L.x.scale (D n)) (R.x.scale (D n)) con hp hq hi hl hu hv
 intro jk pq il
 change p=q at pq
 change i=l at il
 exact False.elim (ne jk (by rw[pq,il]))
lemma batch(lib:Lib I U m C f) (paths:Paths P C) (n:ℕ):Batch I U (book f) n m C:=by
 refine⟨lib.valid,lib.ready n,?_,?_⟩
 ·intro j hj p hp q hq ne a ha b hb
  exact lib.cross paths n hj hj hp hq (fun _ e=>ne e) ha hb
 ·intro j hj k hk ne a ha b hb
  obtain⟨p,hp,ha⟩:=mBU.mp ha
  obtain⟨q,hq,hb⟩:=mBU.mp hb
  exact lib.cross paths n hj hk hp hq (fun e _=>ne e) ha hb
end Lib
lemma span_pos{m:ℕ} (hm:0< m):0< span m:=by
 unfold span Chs.panels
 rw[Chs.strips_eq]
 have:=V_pos m
 positivity
end Gd
namespace Gd
open Finset
open St (Rate V)
open Ch (Paths)
open Chs (span book Wide)
variable{ι:Type} {I:Fs ι} {U:ι->Slab} {m P n:ℕ}
  {C:ℕ->St.Rates} {f:Books ι}
lemma source{G:Atlas ι} {u:Rate} (hu:u∈I.biUnion (slopes U G n m C)):
  ∃j∈aSet I U,∃p∈(layout U G j).cells n m,
   u∈(layout U G j).localTable n m C p:=by
 obtain⟨i,hi,hu⟩:=mBU.mp hu
 obtain⟨t,ht,hu⟩:=mBU.mp hu
 exact⟨⟨i,t⟩,mSi.mpr ⟨hi,ht⟩,mBU.mp hu⟩
lemma ratio_eq{a b:Rate} (S z:ℤ) (e:a.p*b.q=b.p*a.q):
  (ratio S z a).p*(ratio S z b).q=(ratio S z b).p*(ratio S z a).q:=by
 simp only[ratio]
 linear_combination z*S*e
namespace Lib
lemma gap(lib:Lib I U m C f) (paths:Paths P C) (n:ℕ)
  {a b:Rate} (ha:a∈I.biUnion (slopes U (book f) n m C))
  (hb:b∈I.biUnion (slopes U (book f) n m C)) (ne:a.p*b.q≠b.p*a.q):
  Wide m (a.p*b.q) (b.p*a.q):=by
 obtain⟨j,hj,⟨p,i⟩,hp,ha⟩:=source ha
 obtain⟨k,hk,⟨q,l⟩,hq,hb⟩:=source hb
 obtain⟨hp,hi⟩:=mSi.mp hp
 obtain⟨hq,hl⟩:=mSi.mp hq
 obtain⟨u,hu,rfl⟩:=mIm.mp ha
 obtain⟨v,hv,rfl⟩:=mIm.mp hb
 let L:=layout U (book f) j
 let R:=layout U (book f) k
 have con:j=k->L.A n=R.A n∧L.B n=R.B n:=by
  intro e
  simp only[L,R,e,and_self]
 have diff:j=k->p=q->i=l->u.p*v.q≠v.p*u.q:=by
  rintro rfl rfl rfl eq
  exact ne (ratio_eq _ _ eq)
 have rel:=lib.catalog.grid (A:=L.A n) (B:=L.B n) (A':=R.A n) (B':=R.B n)
  (n:=n) (a:=u) (b:=v) paths.templates le_rfl lib.enough
  hj hk (L.x.scale (D n)) (R.x.scale (D n)) con hp hq hi hl hu hv diff
 exact rel.raw lib.positive
lemma spacing(lib:Lib I U m C f) (paths:Paths P C) (n:ℕ):
  ∀u∈I.biUnion (slopes U (book f) n m C),∀v∈I.biUnion (slopes U (book f) n m C),
   u.p*v.q< v.p*u.q->u.p*v.q<7*V m*(v.p*u.q-u.p*v.q):=by
 intro u hu v hv h
 have g:=lib.gap paths n hu hv h.ne
 unfold Wide at g
 rw[min_eq_left h.le,abs_of_neg (sub_neg.mpr h),neg_sub] at g
 exact g
lemma numerator(lib:Lib I U m C f) (paths:Paths P C) (n:ℕ) {u:Rate}
  (hu:u∈I.biUnion (slopes U (book f) n m C)):
  (2:ℤ)^n*V m<=u.p:=by
 obtain⟨j,hj,⟨p,i⟩,hp,ha⟩:=source hu
 have l:=lib.ready n j hj
 have cp:=l.copybound _ hp
 obtain⟨hp,hi⟩:=mSi.mp hp
 obtain⟨a,hv,rfl⟩:=mIm.mp ha
 have e:=paths.templates.valid _ cp _ hv
 have u₁:=(levels l.normal n).2 p hp
 have u₂:=(l.sheets _ hp).raw hi
 have size:=mll u₁.1 u₂.1 (St.V_pos _).le
  (ltr (show 0<=(2:ℤ)^n by positivity) u₁.1)
 have q:=mlL e.1
  (ltr (mnn (show 0<=(2:ℤ)^n by positivity) (St.V_pos _).le) size)
 rw[mul_one] at q
 exact size.trans q
lemma extent(lib:Lib I U m C f) (paths:Paths P C) (n:ℕ):
  ∀u∈I.biUnion (slopes U (book f) n m C),0< u.q∧
   (2:ℤ)^n*u.q<=(period (span m) P:ℤ)*u.p∧u.p<=2*D n*u.q:=by
 intro u hu
 have num:=lib.numerator paths n hu
 obtain⟨i,hi,hu⟩:=mBU.mp hu
 have b:=(lib.batch paths n).scale paths lib.positive hi hu
 refine⟨b.positive,?_,b.upper.trans ?_⟩
 ·have e:=lib.enough
  have k:(2:ℤ)^31<=V m:=by norm_num at e ⊢;omega
  have hs:=lib.positive
  have hp:span m<=(period (span m) P:ℤ):=by
   unfold period
   push_cast
   rw[itn hs.le]
   have a:(1:ℤ)<=P:=by have:=paths.positive;omega
   have f:=mlL a (show 0<=2*span m by omega)
   linarith only[hs,f]
  have q:u.q<=span m*V m:=
   b.ceiling.trans (mlL k hs.le)
  calc
   _<=(2:ℤ)^n*(span m*V m):=mlL q (by positivity)
   _=span m*(2^n*V m):=by ring
   _<=_:=mll hp num
    (mnn (by positivity) (St.V_pos _).le) (hs.le.trans hp)
 ·exact mlR (by have:=Gd.positive n;omega) b.positive.le
end Lib
end Gd
namespace Pe
open Finset
open St (Rate V)
open Gd (Books Slab Lib aSet period slopes D)
open Chs (keys span sample book lCap)
variable{κ α:Type} {T:Fs κ} {J:κ->Fs α} {U:κ->α->Slab}
 {C:ℕ->St.Rates} {P n m:ℕ} {F:κ->Books α}
def need(C:ℕ->St.Rates) (J:κ->Fs α) (U:κ->α->Slab)
  (N:ℕ) (j:κ):=
 Chs.exponent (2^31) C lCap (keys (aSet (J j) (U j))).card (N+1)
def librarySize(T:Fs κ) (C:ℕ->St.Rates) (J:κ->Fs α)
  (U:κ->α->Slab) (N:ℕ):=
 sample (T.sup (need C J U N)+N+100)
structure Libs(T:Fs κ) (J:κ->Fs α) (U:κ->α->Slab)
  (m:ℕ) (C:ℕ->St.Rates) (F:κ->Books α):Prop where
 positive:0< span m
 each:∀j∈T,Lib (J j) (U j) m C (F j)
lemma commonLibrary(paths:Ch.Paths P C)
  (valid:∀j∈T,∀i∈J j,(U j i).Valid) (N:ℕ):
  let m:=librarySize T C J U N
  N<=m∧∃F,Libs T J U m C F:=by
 classical
 let t:=T.sup (need C J U N)+N+100
 have big:N+1<=sample t:=by
  have power:=Chs.pow_square t (by unfold t;omega)
  have tn:N+100<=t:=by unfold t;omega
  unfold sample
  nlinarith
 have pos:=Gd.span_pos (m:=sample t) (by omega)
 have one(j) (hj:j∈T):∃f,Lib (J j) (U j) (sample t) C f:=by
  have r:=le_sup (f:=need C J U N) hj
  have le:need C J U N j<=t:=by unfold t;omega
  obtain⟨_,_,_,wide,f,cat⟩:=Chs.fixedBooks paths.templates (aSet (J j) (U j))
   (N:=N+1) (t:=t) le
  exact⟨f,valid j hj,wide,pos,cat⟩
 let f:=fun j=>if hj:j∈T then(one j hj).choose else default
 refine⟨show N<=sample t by omega,f,pos,?_⟩
 intro j hj
 simp only[f,dif_pos hj]
 exact(one j hj).choose_spec
def rateTable(J:κ->Fs α) (U:κ->α->Slab) (F:κ->Books α)
  (n m:ℕ) (C:ℕ->St.Rates) (j:κ):=
 (J j).biUnion (slopes (U j) (book (F j)) n m C)
lemma Libs.geometry(lib:Libs T J U m C F) (paths:Ch.Paths P C) (n:ℕ):
  Geometry (period (span m) P) n (D n) (7*V m) T (rateTable J U F n m C):=
 ⟨Gd.period_pos lib.positive paths.positive,mps (by decide) (St.V_pos _),
  fun j hj=>(lib.each j hj).extent paths n,fun j hj=>(lib.each j hj).spacing paths n⟩
lemma Libs.card(lib:Libs T J U m C F) (paths:Ch.Paths P C)
  (n:ℕ) (j) (hj:j∈T):
  (rateTable J U F n m C j).card<=
   (J j).card*(Gd.sCap n m*(Gd.palSet C).card):=by
 have b:=(lib.each j hj).batch paths n
 unfold rateTable
 calc
  _<=∑i∈J j,(slopes (U j) (book (F j)) n m C i).card:=cBu
  _<=∑_i∈J j,(Gd.sCap n m*(Gd.palSet C).card):=sLe b.marks
  _=_:=by simp
end Pe
namespace Pe
open Finset
open St (Rate V)
open Gd (Books Slab period roof D)
open Chs (span)
variable{κ α ι:Type}
def slabs(n:ℕ) (J:Fs α) (U:α->Slab):Realization:=fun h r A=>
 ∃V:α->Ns,A=J.biUnion V∧(J:Set α).PairwiseDisjoint V∧
  ∀i∈J,Mo.Pck (V i) ((U i).frame (D n) h r)
def rowFactor(m cap:ℕ):=cap*(8192*8192)*Gd.sheetSize m*1220
def slopeFactor(m cap:ℕ) (T:Fs κ) (C:ℕ->St.Rates):=
 T.card*cap*(8192*8192)*Gd.sheetSize m*(Gd.palSet C).card
def policy(P n m k:ℕ) (T:Fs κ) (J:κ->Fs α)
  (U:κ->α->Slab) (F:κ->Books α) (C:ℕ->St.Rates):=
 config (period (span m) P) n k (D n) T (rateTable J U F n m C)
variable{T:Fs κ} {J:κ->Fs α} {U:κ->α->Slab}
 {C:ℕ->St.Rates} {P n m k cap:ℕ} {F:κ->Books α}
 {I:Fs ι} {w:ι->Win}
lemma Libs.slopeCount(lib:Libs T J U m C F) (paths:Ch.Paths P C)
  (size:∀j∈T,(J j).card<=cap) (n k:ℕ):
  (policy P n m k T J U F C).X.card<=slopeFactor m cap T C*(3*n+2):=by
 have b(j) (hj:j∈T):(rateTable J U F n m C j).card<=
   cap*(Gd.sCap n m*(Gd.palSet C).card):=
  (lib.card paths n j hj).trans (nmR _ (size _ hj))
 refine(allJumps_size (period (span m) P) b).trans ?_
 unfold Gd.sCap Gd.capacity slopeFactor
 exact le_of_eq (by ring)
lemma Libs.plan(lib:Libs T J U m C F) (paths:Ch.Paths P C)
  {j:κ} (hj:j∈T) (size:(J j).card<=cap)
  (bank:32<=2*D n) (W:Win)
  (large:∀t∈sites W,span m*(Gd.wide+3)<=2*t-1∧
   16*roof (span m)*roof (span m)<=2*t-1):
  Plan (period (span m) P) (rowFactor m cap*(3*n+2)) (D n) (roof (span m))
   (rateTable J U F n m C j) (slabs n (J j) (U j)) W (options (2*D n)):=by
 intro t ht r hr
 obtain⟨dv,lo,hi⟩:=options_spec hr
 have setup:Gd.Setup (D n) (span m) (2*t) r Gd.wide:=
  ⟨lib.positive,by decide,by omega,by omega,by omega,Int.dvd_iff_emod_eq_zero.mp dv,(large _ ht).1⟩
 obtain⟨A,b,z,g⟩:=((lib.each j hj).batch paths n).family paths setup (large _ ht).2
 refine⟨A,b.trans ?_,z,g⟩
 refine(nmR _ size).trans ?_
 unfold Gd.sCap Gd.capacity rowFactor
 exact le_of_eq (by ring)
lemma Libs.schedule(lib:Libs T J U m C F) (paths:Ch.Paths P C)
  (size:∀j∈T,(J j).card<=cap) (kind:ι->κ)
  (mem:∀i∈I,kind i∈T) (len:I.card<=k)
  (narrow:∀i∈I,Narrow (28*V m) (w i))
  (large:∀i∈I,∀t∈sites (w i),span m*(Gd.wide+3)<=2*t-1∧
   16*roof (span m)*roof (span m)<=2*t-1)
  (fit:Room (policy P n m k T J U F C)):
  let p:=policy P n m k T J U F C
  let P':=period (span m) P
  ∃(r:ι->ℤ->ℤ) (g:ι->ℤ->Ns),
   (∀i∈I,∀t∈sites (w i),r i t∈options (2*D n)∧
    slabs n (J (kind i)) (U (kind i)) (2*t) (r i t) (g i t)∧
    ∀z∈g i t,∃x∈p.X,Accurate (2*D n) P' 8 x t (r i t) z)∧
   Unique I w g∧Covers (p.step I.card)
    (p.total I.card P' (rowFactor m cap*(3*n+2))) (pooled I w g):=by
 have h:=lib.geometry paths n
 have width:∀i∈I,Narrow (4*(7*V m)) (w i):=by
  rw[show 4*(7*V m)=28*V m by ring]
  exact narrow
 have plans(i) (hi:i∈I):=lib.plan paths (mem i hi) (size _ (mem i hi))
  (n:=n) fit.bank (w i) (large i hi)
 obtain⟨r,g,⟨all,uniq⟩,cover⟩:=h.assemble fit kind mem len width
  (G:=fun j=>slabs n (J j) (U j)) plans
 refine⟨r,g,?_,uniq,cover⟩
 intro i hi t ht
 obtain⟨hr,made,accurate⟩:=all i hi t ht
 refine⟨hr,made,?_⟩
 intro z hz
 obtain⟨x,hx,e⟩:=accurate z hz
 exact⟨x,mBU.mpr ⟨_,mem _ hi,hx⟩,e⟩
end Pe
namespace Pe
open Finset
open Gd (Slab D)
variable{ι κ α:Type}
def poolNat(I:Fs ι) (w:ι->Win) (g:ι->ℤ->Ns):=
 I.biUnion fun i=>(sites (w i)).biUnion (g i)
def rest(b N:ℕ) (I:Fs ι) (w:ι->Win) (g:ι->ℤ->Ns):=
 Icc ((b:ℤ)+1) (N:ℤ) \ pooled I w g
structure Routed(n b N:ℕ) (I:Fs ι) (w:ι->Win) (kind:ι->κ)
  (J:κ->Fs α) (U:κ->α->Slab)
  (r:ι->ℤ->ℤ) (g:ι->ℤ->Ns):Prop where
 legal:∀i∈I,∀t∈sites (w i),r i t∈options (2*D n)
 covered:∀i∈I,∀t∈sites (w i),
  slabs n (J (kind i)) (U (kind i)) (2*t) (r i t) (g i t)
 within:∀i∈I,∀t∈sites (w i),g i t⊆Icc (b+1) N
 unique:Unique I w g
variable{n b N:ℕ} {I:Fs ι} {w:ι->Win} {kind:ι->κ}
 {J:κ->Fs α} {U:κ->α->Slab} {r:ι->ℤ->ℤ} {g:ι->ℤ->Ns}
lemma pool_cast(k:ℕ):(k:ℤ)∈pooled I w g↔k∈poolNat I w g:=by
 simp only[pooled,poolNat,labels,integers,mBU,mIm,Int.ofNat_inj]
 simp
lemma rest_bounds{z:ℤ} (hz:z∈rest b N I w g):(b:ℤ)< z∧z<=N:=by
 have a:=mIc.mp (mSd.mp hz).1
 omega
lemma rest_cast(b N:ℕ) (I:Fs ι) (w:ι->Win) (g:ι->ℤ->Ns):
  (rest b N I w g).image Int.toNat=Icc (b+1) N \ poolNat I w g:=by
 ext k
 constructor
 ·intro hk
  obtain⟨z,hz,rfl⟩:=mIm.mp hk
  have q:=rest_bounds hz
  have outside:=(mSd.mp hz).2
  refine mSd.mpr ⟨mIc.mpr (by omega),?_⟩
  intro used
  have c:=(pool_cast _).mpr used
  rw[itn (by omega)] at c
  exact outside c
 ·intro hk
  obtain⟨h,free⟩:=mSd.mp hk
  have a:=mIc.mp h
  exact mIm.mpr ⟨k,mSd.mpr
   ⟨mIc.mpr (by omega),fun x=>free ((pool_cast _).mp x)⟩,by simp⟩
lemma Routed.subset(h:Routed n b N I w kind J U r g):poolNat I w g⊆Icc (b+1) N:=by
 intro k hk
 obtain⟨i,hi,x⟩:=mBU.mp hk
 obtain⟨t,ht,z⟩:=mBU.mp x
 exact h.within i hi t ht z
end Pe

-- Use the selected inventory once. Switch off all the unused choices.
namespace Sy
open Finset Asm Pe
open Gd (Slab D)
abbrev Occ:=LId×ℤ
def occs(I:Fs LId) (w:LId->Win):Fs Occ:=
 (I×ˢI.biUnion (fun i=>sites (w i))).filter fun x=>x.2∈sites (w x.1)
def want(x:Occ):=target x.1.1 (2*x.2.toNat)
def held(g:LId->ℤ->Lbl) (x:Occ):=g x.1 x.2
variable{a b N n:ℕ} {η:ℤ} {I:Fs LId} {w:LId->Win}
  {J:Kind->Ns} {U:Kind->ℕ->Slab} {r:LId->ℤ->ℤ}
  {g:LId->ℤ->Lbl}
lemma mem_occs{x:Occ}:x∈occs I w↔x.1∈I∧x.2∈sites (w x.1):=by
 simp only[occs,mFi,mPr]
 exact⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,mBU.mpr ⟨_,h.1,h.2⟩⟩,h.2⟩⟩
lemma held_total:(occs I w).biUnion (held g)=poolNat I w g:=by
 ext k
 constructor
 ·intro h
  obtain⟨⟨i,t⟩,hx,hk⟩:=mBU.mp h
  obtain⟨hi,ht⟩:=mem_occs.mp hx
  exact mBU.mpr ⟨i,hi,mBU.mpr ⟨t,ht,hk⟩⟩
 ·intro h
  obtain⟨i,hi,hk⟩:=mBU.mp h
  obtain⟨t,ht,hk⟩:=mBU.mp hk
  exact mBU.mpr ⟨(i,t),mem_occs.mpr ⟨hi,ht⟩,hk⟩
lemma held_pair(unique:Unique I w g):
  (occs I w:Set Occ).PairwiseDisjoint (held g):=by
 rintro⟨i,t⟩ hx ⟨j,u⟩ hy ne
 obtain⟨hi,ht⟩:=mem_occs.mp hx
 obtain⟨hj,hu⟩:=mem_occs.mp hy
 apply unique i hi t ht j hj u hu
 by_cases e:i=j
 ·exact .inr fun f=>ne (Prod.ext e f)
 ·exact .inl e
lemma env_possible{t r:ℤ} (ht:0< t) (hr:r∈options (2*D n)):
  0<1024*(D n*((2*t.toNat:ℕ):ℤ)-r):=by
 have bound:=(options_spec hr).2.2
 have dn:0< D n:=tlt (by positivity) (Gd.D_bounds n).1
 have p:D n<=D n*((2*t.toNat:ℕ):ℤ):=
  le_mul_of_one_le_right dn.le (by omega)
 omega
lemma realize(ready:∀p∈kinds,Inventory p (J p) (U p))
  (ha:0< a) (bands:Bands a b η I w)
  (flow:Routed n b N I w Prod.fst J U r g):
  ∀x∈occs I w,Accepted x.1.1 (2*x.2.toNat) (held g x):=by
 rintro⟨i,t⟩ hx
 obtain⟨hi,ht⟩:=mem_occs.mp hx
 have tv:=(bands.range i hi t ht).1
 have tp:0< t:=by omega
 have ep:=flow.legal i hi t ht
 let E:Env:=⟨D n,2*t.toNat,r i t,by omega,env_possible tp ep⟩
 obtain⟨G,eq,d,packed⟩:=flow.covered i hi t ht
 change Accepted i.1 E.h (g i t)
 rw[eq]
 apply(ready _ (bands.valid i hi)).apply E G d
 have e:(E.h:ℤ)=2*t:=by dsimp[E];omega
 rw[e]
 exact packed
end Sy
namespace Dsp
open Finset Asm
variable{ι:Type} {S:Lbl} {P:Family}
  {T H:ι->Lbl} {I:Fs ι}
lemma select[Inhabited ι] (p:Part Alw S P)
  (hit:∀A⊆S,Alw A->∃i∈I,T i=A):
  ∃J⊆I,(∀i∈J,T i⊆S)∧(J:Set ι).PairwiseDisjoint T∧J.biUnion T=S:=by
 classical
 have choice(A:Lbl):∃i,A∈P->i∈I∧T i=A:=by
  by_cases ha:A∈P
  ·obtain⟨i,h,e⟩:=hit _ (p.sub ha) (p.1 _ ha).2
   exact⟨i,fun _=>⟨h,e⟩⟩
  ·exact⟨default,fun h=>(ha h).elim⟩
 choose f hf using choice
 refine⟨P.image f,?_,?_,?_,?_⟩
 ·intro i hi
  obtain⟨A,hA,rfl⟩:=mIm.mp hi
  exact(hf A hA).1
 ·intro i hi
  obtain⟨A,hA,rfl⟩:=mIm.mp hi
  rw[(hf A hA).2]
  exact p.sub hA
 ·intro i hi j hj ne
  obtain⟨A,hA,rfl⟩:=mIm.mp hi
  obtain⟨B,hB,rfl⟩:=mIm.mp hj
  change Disjoint (T (f A)) (T (f B))
  rw[(hf A hA).2,(hf B hB).2]
  exact p.2.2 hA hB (fun e=>ne (cgA f e))
 ·ext k
  constructor
  ·intro h
   obtain⟨i,hi,hk⟩:=mBU.mp h
   obtain⟨A,hA,rfl⟩:=mIm.mp hi
   rw[(hf A hA).2] at hk
   exact p.sub hA hk
  ·intro h
   obtain⟨A,⟨hA,hk⟩,_⟩:=p.exactly k h
   exact mBU.mpr ⟨f A,mem_image_of_mem f hA,by rwa [(hf A hA).2]⟩
def Ready(T H:Lbl):Prop:=Can 0 H∧(Disjoint H T->Can 0 (H∪T))
structure Store(I:Fs ι) (T H:ι->Lbl) (S:Lbl):Prop where
 prepared:∀i∈I,Ready (T i) (H i)
 apart:(I:Set ι).PairwiseDisjoint H
 reserved:Disjoint (I.biUnion H) S
 hit:∀A⊆S,Alw A->∃i∈I,T i=A
lemma Store.off(g:Store I T H S):Can 0 (I.biUnion H):=
 many I H g.apart (fun i hi=>(g.prepared i hi).1)
lemma Store.activate[Inhabited ι] (g:Store I T H S) (p:Part Alw S P):
  Can 0 (I.biUnion H∪S):=by
 classical
 obtain⟨J,sub,ins,sep,eq⟩:=select p g.hit
 let F:=fun i=>if i∈J then H i∪T i else H i
 have fmem(k:ℕ) (i:ι):k∈F i↔k∈H i∨(i∈J∧k∈T i):=by
  by_cases h:i∈J<;>simp[F,h]
 have dis(i) (hi:i∈I) (j) (hj:j∈J):Disjoint (H i) (T j):=
  dsL.mpr fun _ a b=>
   dsL.mp g.reserved (mBU.mpr ⟨i,hi,a⟩) (ins j hj b)
 have each(i) (hi:i∈I):Can 0 (F i):=by
  unfold F
  split
  next h=>exact(g.prepared i hi).2 (dis i hi i h)
  next=>exact(g.prepared i hi).1
 have pair:(I:Set ι).PairwiseDisjoint F:=by
  intro i hi j hj ne
  apply dsL.mpr
  intro k hk hl
  rcases(fmem k i).mp hk with a|⟨u,a⟩<;>rcases(fmem k j).mp hl with b|⟨v,b⟩
  ·exact dsL.mp (g.apart hi hj ne) a b
  ·exact dsL.mp (dis i hi j v) a b
  ·exact dsL.mp (dis j hj i u) b a
  ·exact dsL.mp (sep u v ne) a b
 have cover:I.biUnion F=I.biUnion H∪S:=by
  ext k
  rw[mUn,←eq]
  constructor
  ·intro h
   obtain⟨i,hi,hk⟩:=mBU.mp h
   rcases(fmem k i).mp hk with a|⟨b,a⟩
   ·exact .inl (mBU.mpr ⟨i,hi,a⟩)
   ·exact .inr (mBU.mpr ⟨i,b,a⟩)
  ·rintro(h|h)
   ·obtain⟨i,hi,a⟩:=mBU.mp h
    exact mBU.mpr ⟨i,hi,(fmem k i).mpr (.inl a)⟩
   ·obtain⟨i,hi,a⟩:=mBU.mp h
    exact mBU.mpr ⟨i,sub hi,(fmem k i).mpr (.inr ⟨hi,a⟩)⟩
 rw[←cover]
 exact many I F pair each
lemma Store.finish[Inhabited ι] {N c:ℕ} {B:Lbl}
  (g:Store I T H S) (p:Can c B) (sp:Sparse S)
  (d:Disjoint B (I.biUnion H∪S)) (e:B∪(I.biUnion H∪S)=Icc 1 N)
  (h:N%4≠1):Can c (Icc 1 N):=by
 have total:=(prefix_four N).mpr h
 rw[←e,area_union d,area_union g.reserved] at total
 have vp:=p.four
 have vr:=g.off.four
 obtain⟨P,part⟩:=sparse_groups S sp (by omega)
 rw[←e]
 exact p.join (g.activate part) d
end Dsp
namespace Dsp
open Asm Finset
def Restores(a b N:ℕ) (A:Lbl):Prop:=
 ∀{c:ℕ} {B:Lbl},
  Can c (Icc 1 a∪(Icc (b+1) N \ A)∪B)->
  B⊆Ioc a b->Sparse (Ioc a b \ B)->
  N%4≠1->Can c (Icc 1 N)
variable{ι:Type} [Inhabited ι] {a b N:ℕ} {I:Fs ι} {T H:ι->Lbl}
lemma Store.recover(ab:a<=b) (bn:b<=N)
  (pack:∀i∈I,Ready (T i) (H i))
  (apart:(I:Set ι).PairwiseDisjoint H)
  (high:I.biUnion H⊆Icc (b+1) N)
  (find:∀A⊆Ioc a b,Alw A->∃i∈I,T i=A):
  Restores a b N (I.biUnion H):=by
 intro c B base sub sp ok
 let D:=I.biUnion H
 have hr(k) (hk:k∈D):b+1<=k∧k<=N:=mIc.mp (high hk)
 have mid(k) (hk:k∈B):a< k∧k<=b:=mem_Ioc.mp (sub hk)
 have store:Store I T H (Ioc a b \ B):=by
  refine⟨pack,apart,?_,fun A h u=>find A (h.trans sdiff_subset) u⟩
  apply dsL.mpr
  intro k hk hl
  have:=hr k hk
  have:=mem_Ioc.mp (mSd.mp hl).1
  omega
 apply store.finish base sp _ _ ok
 ·apply dsL.mpr
  intro k hk h
  simp only[mUn,mIc,mem_Ioc,mSd] at hk h
  rcases h with hd|⟨hm,hf⟩
  ·have:=hr k hd
   rcases hk with(hk|hk)|hk
   ·omega
   ·exact hk.2 hd
   ·have:=mid k hk
    omega
  ·rcases hk with(hk|hk)|hk
   ·omega
   ·omega
   ·exact hf hk
 ·ext k
  have ex:k∈D->b+1<=k∧k<=N:=hr k
  have ey:k∈B->a< k∧k<=b:=mid k
  change k∈Icc 1 a∪(Icc (b+1) N \ D)∪B∪(D∪(Ioc a b \ B))↔_
  by_cases hd:k∈D<;>by_cases hb:k∈B
  ·have:=ex hd
   have:=ey hb
   omega
  ·have:=ex hd
   simp[hd,hb]
   omega
  ·have:=ey hb
   simp[hd,hb]
   omega
  ·simp[hd,hb]
   omega
end Dsp
namespace Sy
open Finset Asm Pe Dsp
open Gd (Slab)
lemma recover{a b n K N:ℕ} {I:Fs LId} {w:LId->Win}
  {J:Kind->Ns} {U:Kind->ℕ->Slab} {r:LId->ℤ->ℤ}
  {g:LId->ℤ->Lbl} {η:ℤ}
  (ha:0< a) (ab:a<=b) (bn:b<=N) (kn:K<=N)
  (ready:∀p∈kinds,Inventory p (J p) (U p))
  (bands:Bands a b η I w) (flow:Routed n b K I w Prod.fst J U r g):
  Restores a b N (poolNat I w g):=by
 rw[←held_total]
 apply Store.recover (T:=want) ab bn _ (held_pair flow.unique)
 ·rw[held_total]
  intro x hx
  have:=mIc.mp (flow.subset hx)
  exact mIc.mpr (by omega)
 ·intro A h q
  obtain⟨i,hi,t,ht,e⟩:=bands.hit A h q
  exact⟨(i,t),mem_occs.mpr ⟨hi,ht⟩,e⟩
 ·intro i hi
  exact realize ready ha bands flow i hi
end Sy

-- Scale estimates. J is large, a lies between two consecutive powers of 2.
namespace St.Growth
lemma square_two(n:ℕ) (hn:4<=n):n^2<=2^n:=by
 induction n,hn using Nat.le_induction with
 | base=>decide
 | succ n hn ih=>
  rw[pow_succ 2]
  nlinarith
lemma linear_two(d:ℕ) (hd:0< d):
  ∃N:ℕ,∀n≥ N,n<=2^(n/d):=by
 refine⟨(2*d+4)*d,?_⟩
 intro n hn
 have hq:2*d+4<=n/d:=(Nat.le_div_iff_mul_le hd).mpr hn
 have ht(u:ℕ) (hu:2*d+4<=u):d+d*u<=u^2:=by nlinarith
 have hm:=Nat.mod_lt n hd
 have he:=Nat.mod_add_div n d
 exact ltr (by have:=ht _ hq;omega) (square_two (n/d) (by omega))
lemma polynomial_two(p d:ℕ) (hd:0< d):
  ∃N:ℕ,∀n≥ N,n^p<=2^(n/d):=by
 induction p generalizing d with
 | zero=>
  refine⟨0,fun n _=>?_⟩
  rw[pow_zero]
  have:0<(2:ℕ)^(n/d):=by positivity
  omega
 | succ p ih=>
  obtain⟨N,hN⟩:=ih (2*d) (by omega)
  obtain⟨M,hM⟩:=linear_two (2*d) (by omega)
  refine⟨max N M,?_⟩
  intro n hn
  rw[pow_succ]
  apply ltr (nml (hN n (by omega)) (hM n (by omega)))
  rw[←pow_add]
  apply npR (by decide)
  apply(Nat.le_div_iff_mul_le hd).mpr
  have:=Nat.div_mul_le_self n (2*d)
  linarith only[this]
def q(J:ℕ):=2^(J/40)
def rank(J:ℕ):=(q J)^4
def depth(J:ℕ):=6*J
structure Stage(J a:ℕ):Prop where
 large:10000000000000<=J
 enough:J^100<=q J
 lower:2^(J-1)<=a
 upper:a<=2^J
 multiple:8∣a
lemma modulus_exp(m:ℕ):(8:ℤ)^m<=V m:=by
 induction m with
 | zero=>decide
 | succ m ih=>
  have h:14*V m< V (m+1):=(dUp (m+1)).2.2
  have hp:=V_pos m
  rw[pow_succ]
  omega
namespace Stage
variable{J a:ℕ}
lemma jp(h:Stage J a):0< J:=by have:=h.large;omega
lemma power(h:Stage J a) {p:ℕ} (hp:p<=100):J^p<=q J:=
 ltr (npR h.jp hp) h.enough
lemma jq(h:Stage J a):J<=q J:=by simpa using h.power (p:=1) (by decide)
lemma qp(h:Stage J a):0< q J:=h.jp.trans_le h.jq
lemma to_a(h:Stage J a) {p:ℕ} (hp:p<=39):q J^p<=a:=by
 apply ltr (npR h.qp hp)
 apply ltr _ h.lower
 rw[q,←pow_mul]
 exact npR (by decide) (by have:=h.large;omega)
lemma qa(h:Stage J a):q J<=a:=by simpa using h.to_a (p:=1) (by decide)
lemma ja(h:Stage J a):J<=a:=h.jq.trans h.qa
lemma ap(h:Stage J a):0< a:=h.jp.trans_le h.ja
lemma depth_size(h:Stage J a):10000000000000<=depth J:=by
 have:=h.large
 unfold depth
 omega
lemma modulus(h:Stage J a):(a:ℤ)^18<=V (depth J):=by
 apply ltr _ (modulus_exp _)
 have hu:(a:ℤ)<=(2:ℤ)^J:=by exact_mod_cast h.upper
 apply ltr (plL (by omega) hu 18)
 change ((2:ℤ)^J)^18<=((2:ℤ)^3)^(6*J)
 rw[←pow_mul,←pow_mul,show J*18=3*(6*J) by omega]
lemma big_V(h:Stage J a):(a:ℤ)^2<=V (depth J):=
 ltr (plR (by have:=h.ap;omega) (by decide)) h.modulus
lemma budget(h:Stage J a) {B c:ℤ} (hc:c<=(J:ℤ)) (hb:0<=B) (hu:B<=(a:ℤ)^2):
  c*B^6<=V (depth J):=by
 have ha:1<=(a:ℤ):=by have:=h.ap;omega
 calc
  _<=(a:ℤ)*((a:ℤ)^2)^6:=
   mll (hc.trans (by exact_mod_cast h.ja)) (plL hb hu 6)
    (by positivity) (by omega)
  _=(a:ℤ)^13:=by ring
  _<=V (depth J):=ltr (plR ha (by decide)) h.modulus
end Stage
end St.Growth
namespace Gd
open St.Growth (Stage)
def depth(J:ℕ):=20*(Nat.log 2 J+1)
lemma depth_lower(J:ℕ):(J:ℤ)^20<=2^depth J:=by
 have p:(J:ℤ)<=(2:ℤ)^(Nat.log 2 J+1):=by
  exact_mod_cast (Nat.lt_pow_succ_log_self (b:=2) (by decide) J).le
 rw[depth,mul_comm,pow_mul]
 exact plL (by omega) p _
variable{J a:ℕ}
lemma depth_upper(g:Stage J a):D (depth J)+1<=(J:ℤ)^41:=by
 have p:(2:ℤ)^Nat.log 2 J<=J:=by exact_mod_cast Nat.pow_log_le_self 2 g.jp.ne'
 have q:(2:ℤ)^(Nat.log 2 J+1)<=2*J:=by rw[pow_succ];omega
 have a₁:=plL (pnn (by decide) _) q 40
 have e:(4:ℤ)^(depth J)=((2:ℤ)^(Nat.log 2 J+1))^40:=by
  change ((2:ℤ)^2)^(depth J)=_
  rw[←pow_mul,←pow_mul,show 2*depth J=(Nat.log 2 J+1)*40 by unfold depth;omega]
 have a₂:=(D_bounds (depth J)).2
 have a₃:(2:ℤ)^41<=J:=by
  exact_mod_cast (show(2:ℕ)^41<=10000000000000 by decide).trans g.large
 have a₄:=mlR a₃ (pnn (inn J) 40)
 rw[e] at a₂
 rw[mul_pow] at a₁
 have t:=mlL a₁ (show(0:ℤ)<=2 by decide)
 rw[←mul_assoc,←pow_succ'] at t
 rw[←pow_succ' (J:ℤ) 40] at a₄
 exact a₂.trans (t.trans a₄)
lemma depth_growth(g:Stage J a):
  32*(J:ℤ)^7<=2^depth J∧2*((D (depth J)+1)*(a*J^6:ℕ))+8<=(a*J^48:ℕ):=by
 have j:(32:ℤ)<=J:=by have:=g.large;omega
 have h:(1:ℤ)<=J:=by omega
 have p:=depth_lower J
 have w:=depth_upper g
 have pa:(1:ℤ)<=a:=by have:=g.ap;omega
 constructor
 ·have t:=mlR j (pnn (inn J) 7)
  rw[mul_comm (J:ℤ) ((J:ℤ)^7),←pow_succ] at t
  exact t.trans ((plR h (show 8<=20 by decide)).trans p)
 ·have a₁:=mlR w
   (mnn (inn a) (pnn (inn J) 6))
  have z:(1:ℤ)<=(J:ℤ)^47:=one_le_pow₀ h
  have a₂:(J:ℤ)^41*((a:ℤ)*(J:ℤ)^6)=(a:ℤ)*(J:ℤ)^47:=by
   rw[mul_left_comm,←pow_add]
  have a₃:(1:ℤ)<=(a:ℤ)*(J:ℤ)^47:=by
   have e:=mll pa z (by decide) (inn a)
   simpa using e
  have a₄:=mlL j
   (mnn (inn a) (pnn (inn J) 47))
  rw[a₂] at a₁
  rw[mul_assoc (a:ℤ) ((J:ℤ)^47) (J:ℤ),←pow_succ,show(47:ℕ)+1=48 by decide] at a₄
  push_cast
  omega
end Gd
namespace Gd
open Finset
open Chs (span)
open St (Rate)
open Ch (Paths AT)
open St.Growth (Stage)
variable{J a N m P:ℕ} {S h r t Q:ℤ} {ι:Type} {I:Fs ι} {U:ι->Slab}
  {G:Atlas ι} {C:ℕ->St.Rates} {A:ι->Fs AT}
lemma inputs(g:Stage J a) (hs:0< S) (fit:roof S<=(J:ℤ))
  (lo:(a:ℤ)<=16*t):
  S*(wide+3)<=2*t-1∧16*roof S*roof S<=2*t-1:=by
 have j:(10000000000000:ℤ)<=J:=by exact_mod_cast g.large
 have q:0<=roof S:=mnn hs.le (pnn (by decide) _)
 have qj:=mll fit fit q (inn J)
 have h:(J:ℤ)^3<=a:=by exact_mod_cast (g.power (p:=3) (by decide)).trans g.qa
 have e₀:1<=(J:ℤ):=by omega
 have e₁:=mlR j (pnn (inn J) 2)
 have e₂:(1:ℤ)<=(J:ℤ)^2:=one_le_pow₀ e₀
 have e₃:(10000000000000:ℤ)*roof S<=(J:ℤ)^2:=by
  rw[pow_two]
  exact mll j fit q (inn J)
 have e₄:S*(wide+3)<=10000000000000*roof S:=by
  unfold wide roof
  norm_num
  omega
 constructor<;>linarith only[e₁,e₂,e₃,e₄,h,qj,lo]
lemma low_allowance(g:Stage J a) (fit:Q<=(J:ℤ)) (lo:(a:ℤ)<=8*h):
  Q*((a*J^6:ℕ)+8)<(2:ℤ)^depth J*(h-1):=by
 have a₁:=g.large
 have a₂:=g.ja
 have j:(1:ℤ)<=J:=by omega
 have a₃:9<=(a:ℤ):=by omega
 have j₆:(1:ℤ)<=(J:ℤ)^6:=one_le_pow₀ j
 have aj:=mll a₃ j₆ (by decide) (inn a)
 have p:0<=h-1:=by omega
 have e₁:=mlR fit (show 0<=(a:ℤ)*(J:ℤ)^6+8 by omega)
 have e₂:=mtL (show(a:ℤ)*(J:ℤ)^6+8<2*((a:ℤ)*(J:ℤ)^6) by omega)
  (show(0:ℤ)< J by omega)
 have e₃:=mlL (show 2*(a:ℤ)<=32*(h-1) by omega)
  (pnn (inn J) 7)
 have e₄:=mlR (depth_growth g).1 p
 push_cast
 linarith only[e₁,e₂,e₃,e₄]
lemma high_allowance(g:Stage J a) (hi:h<=(a*J^6:ℕ)) (hn:a*J^48<=N):
  2*((D (depth J)+1)*h)+8<=(N:ℤ):=by
 have w:=positive (depth J)
 have b:=mlL hi (show 0<=D (depth J)+1 by omega)
 have y:=(depth_growth g).2
 omega
end Gd
namespace Gd
open Finset
open St.Growth (Stage)
variable{J a N P k:ℕ} {t r x d L:ℤ}
namespace Accurate
lemma sandwich(hd:0< d) (hp:0< P) (ht:1<=2*t) (hr:0<=r∧r<=d)
  (hl:0<=L) (hx:L<=x∧x<=(P:ℤ)*(2*d))
  (e:Pe.Accurate (2*d) P 8 x t r k):
  L*(2*t-1)<=(P:ℤ)*((k:ℤ)+8)∧(k:ℤ)<=2*d*(2*t)+8:=by
 have pp:(0:ℤ)< P:=by exact_mod_cast hp
 have pt:0<=2*t:=by omega
 have px:=hl.trans hx.1
 unfold Pe.Accurate Pe.mark at e
 constructor
 ·have a:=mlR hx.1 (mnn hd.le (sub_nonneg.mpr ht))
  have b:=mlL hr.2 px
  apply leL _ hd
  linarith only[e.1,a,b]
 ·have a:=mlR hx.2 (mnn hd.le pt)
  have b:=mnn hr.1 px
  apply leL _ (mps pp hd)
  linarith only[e.2,a,b]
lemma range(g:Stage J a) (hp:0< P) (fit:(P:ℤ)<=J)
  (lo:(a:ℤ)<=16*t) (hi:2*t<=(a*J^6:ℕ)) (hn:a*J^48<=N)
  (hr:0<=r∧r<=D (depth J))
  (hx:(2:ℤ)^depth J<=x∧x<=(P:ℤ)*(2*D (depth J)))
  (e:Pe.Accurate (2*D (depth J)) P 8 x t r k):
  k∈Icc (a*J^6+1) N:=by
 have ht:1<=2*t:=by have:=g.ap;omega
 have b:=sandwich (positive _) hp ht hr (pnn (by decide) _) hx e
 have u:=high_allowance g hi hn
 have v:=low_allowance (h:=2*t) g fit (by omega)
 rw[mIc]
 constructor
 ·by_contra ne
  have y:=mlL (show(k:ℤ)+8<=(a*J^6:ℕ)+8 by omega)
   (inn P)
  exact(not_lt_of_ge (b.1.trans y)) v
 ·linarith only[u,b.2,ht]
end Accurate
end Gd
namespace Pe
open Finset
open Gd (period roof depth D Books Slab)
open Chs (span)
open St (Rate V)
open St.Growth (Stage q)
variable{ι κ α:Type}
def Solved(s a N:ℕ) (I:Fs ι) (w:ι->Win) (kind:ι->κ)
  (J:κ->Fs α) (U:κ->α->Slab):Prop:=
 ∃(r:ι->ℤ->ℤ) (g:ι->ℤ->Ns),
  Routed (depth s) (a*s^6) N I w kind J U r g∧
  ∃(Q:ℤ) (F:Fs (Zs)),0< Q∧
   DisjointCover Q (rest (a*s^6) N I w g) F∧Q.toNat<=q s∧F.card<=q s
variable{T:Fs κ} {J:κ->Fs α} {U:κ->α->Slab}
 {C:ℕ->St.Rates} {P m cap s a N:ℕ} {F:κ->Books α}
 {I:Fs ι} {w:ι->Win}
lemma Libs.finish(lib:Libs T J U m C F) (paths:Ch.Paths P C)
  (size:∀j∈T,(J j).card<=cap)
  (stage:Stage s a) (hn:a*s^48<=N)
  (width:roof (span m)<=(s:ℤ)) (periodLe:period (span m) P<=s)
  (kind:ι->κ) (mem:∀i∈I,kind i∈T)
  (narrow:∀i∈I,Narrow (28*V m) (w i))
  (range:∀i∈I,∀t∈sites (w i),(a:ℤ)<=16*t∧2*t<=(a*s^6:ℕ))
  (fit:Room (policy P (depth s) m I.card T J U F C))
  (small:
   let p:=policy P (depth s) m I.card T J U F C
   let M:=rowFactor m cap*(3*depth s+2)
   p.Valid->(p.step I.card).toNat<=q s∧
    (4*p.total I.card (period (span m) P) M+1)*(p.step I.card).toNat<=q s):
  Solved s a N I w kind J U:=by
 let p:=policy P (depth s) m I.card T J U F C
 have h:=lib.geometry paths (depth s)
 have hp:p.Valid:=h.valid fit
 have pos:=p.step_pos hp I.card
 have large(i) (hi:i∈I) (t) (ht:t∈sites (w i)):=
  Gd.inputs stage lib.positive width (range i hi t ht).1
 obtain⟨r,g,actual,uniq,cover⟩:=lib.schedule paths size kind mem le_rfl narrow large fit
 obtain⟨L,ap,bound⟩:=cover.complement pos (((a*s^6:ℕ):ℤ)+1,(N:ℤ))
 obtain⟨q1,q2⟩:=small hp
 refine⟨r,g,⟨fun i hi t ht=>(actual i hi t ht).1,
  fun i hi t ht=>(actual i hi t ht).2.1,?_,uniq⟩,
  p.step I.card,L,pos,ap,q1,bound.trans q2⟩
 intro i hi t ht z hz
 obtain⟨hr,_,names⟩:=actual i hi t ht
 obtain⟨x,hx,e⟩:=names z hz
 obtain⟨lo,up⟩:=range i hi t ht
 have d:=Gd.positive (depth s)
 have r0:=options_spec hr
 exact Gd.Accurate.range stage h.period (by exact_mod_cast periodLe)
  lo up hn (by omega) (h.bounds _ hx) e
end Pe
namespace St.PB
open Growth (q)
open Pe (Par)
def level(J:ℕ):=Nat.log 2 J+1
def rounds(J:ℕ):=20*level J
def cap(J:ℕ):ℕ:=2^(64*level J^9)
structure Regime(J:ℕ):Prop where
 pos:0< J
 large:25600<=level J
 poly:level J^10<=2^(level J/2)
structure Fits(J P:ℕ) (p:Par):Prop where
 regime:Regime J
 period:P<=level J
 D:p.D=2*Gd.D (rounds J)
 F:p.F=(P:ℤ)*8
 L:p.L=(2:ℤ)^rounds J
 C:p.C=(P:ℤ)
 layers:p.K<=level J^4
 slopes:p.X.card<=level J^4
lemma level_eventually(R:ℕ):
  ∃S:ℕ,∀J≥ S,R<=level J∧Regime J:=by
 obtain⟨T,hT⟩:=Growth.polynomial_two 10 2 (by decide)
 refine⟨2^(R+T+25600),?_⟩
 intro J hj
 have hl:R+T+25600<=Nat.log 2 J:=Nat.le_log_of_pow_le (by decide) hj
 have hp:0<(2:ℕ)^(R+T+25600):=by positivity
 exact⟨by unfold level;omega,⟨hp.trans_le hj,by unfold level;omega,
  hT _ (by unfold level;omega)⟩⟩
namespace Regime
variable{J:ℕ}
lemma lp(h:Regime J):0< level J:=by have:=h.large;omega
lemma pow_level(h:Regime J):level J<=2^level J:=by
 have h1:level J<=level J^2:=by simpa using npR h.lp (by decide:1<=2)
 exact h1.trans (Growth.square_two _ (by have:=h.large;omega))
lemma bound(h:Regime J) {c:ℕ} (hc:62*c<=level J):
  c*(3*rounds J+2)<=level J^4:=by
 have h1:3*rounds J+2<=62*level J:=by unfold rounds;have:=h.lp;omega
 calc
  _<=c*(62*level J):=nmL _ h1
  _=(62*c)*level J:=by ring
  _<=level J*level J:=nmR _ hc
  _=level J^2:=by ring
  _<=level J^4:=npR h.lp (by decide)
lemma layer(h:Regime J) {c:ℕ} (hc:c<=level J):
  c*level J<=level J^4:=by
 calc
  _<=level J*level J:=nmR _ hc
  _=level J^2:=by ring
  _<=level J^4:=npR h.lp (by decide)
lemma le_cap(h:Regime J):level J^4<=cap J:=by
 apply ltr (npL h.pow_level 4)
 rw[←pow_mul,cap]
 apply npR (by decide)
 have hu:level J<=level J^9:=by
  simpa using npR h.lp (by decide:1<=9)
 omega
lemma cap_big(h:Regime J):5<=cap J:=by
 have hu:level J<=level J^4:=by
  simpa using npR h.lp (by decide:1<=4)
 exact ltr (by have:=h.large;omega) (ltr hu h.le_cap)
lemma cap_small(h:Regime J):cap J^10<=q J:=by
 have hl:2^(level J/2)<=J:=by
  apply ltr _ (Nat.pow_log_le_self 2 h.pos.ne')
  exact npR (by decide) (by unfold level;omega)
 rw[cap,←pow_mul,q]
 apply npR (by decide)
 apply(Nat.le_div_iff_mul_le (by decide:0<40)).mpr
 calc
  _=25600*level J^9:=by ring
  _<=level J*level J^9:=nmR _ h.large
  _=level J^10:=by ring
  _<=J:=h.poly.trans hl
end Regime
lemma prepare(P k₀ k₁ k₂:ℕ):
  ∃R:ℕ,∀J≥ R,
   (∀p:Par,p.D=2*Gd.D (rounds J)->
    p.F=(P:ℤ)*8->p.L=(2:ℤ)^rounds J->p.C=(P:ℤ)->
    p.K<=k₀*level J->p.X.card<=k₁*(3*rounds J+2)->Fits J P p)∧
   (∀M:ℕ,M<=k₂*(3*rounds J+2)->M<=level J^4):=by
 obtain⟨R,hR⟩:=level_eventually (P+k₀+62*k₁+62*k₂)
 refine⟨R,?_⟩
 intro J hj
 obtain⟨hl,h⟩:=hR J hj
 refine⟨?_,fun _ hm=>hm.trans (h.bound (by omega:62*k₂<=level J))⟩
 intro p hd hf hL hc hk hx
 exact⟨h,by omega,hd,hf,hL,hc,hk.trans (h.layer (by omega)),
  hx.trans (h.bound (by omega))⟩
end St.PB
namespace St.PB.Fits
open Pe (Par)
variable{J P:ℕ} {p:Par}
lemma level_large(h:Fits J P p):25600<=(level J:ℤ):=by exact_mod_cast h.regime.large
lemma level_pow(h:Fits J P p):(level J:ℤ)<=(2:ℤ)^level J:=by exact_mod_cast h.regime.pow_level
lemma pair_bound(h:Fits J P p):p.pairs<=(level J:ℤ)^12:=by
 have hk:(p.K:ℤ)<=(level J:ℤ)^4:=by exact_mod_cast h.layers
 have hx:(p.X.card:ℤ)<=(level J:ℤ)^4:=by exact_mod_cast h.slopes
 calc
  _<=(level J:ℤ)^4*((level J:ℤ)^4*(level J:ℤ)^4):=
   mll hk (mll hx hx (by positivity) (by positivity))
    (by positivity) (by positivity)
  _=_:=by ring
lemma level_less(h:Fits J P p):(level J:ℤ)^15< p.L:=by
 apply ltt (plL (by positivity) h.level_pow 15)
 rw[←pow_mul,h.L]
 exact pow_lt_pow_right₀ (by decide) (by unfold rounds;have:=h.regime.lp;omega)
lemma separation(h:Fits J P p):2*p.F< p.L:=by
 have hl:=h.level_large
 have hp:=h.period
 have h1:2*p.F<=16*(level J:ℤ):=by rw[h.F];omega
 have hv:16*(level J:ℤ)<=(level J:ℤ)^2:=by nlinarith
 exact ltt (h1.trans (hv.trans
  (plR (by omega) (by decide:2<=15)))) h.level_less
lemma room(h:Fits J P p):32*p.pairs*(3+2*p.F)*(p.C+2*p.F)< p.L:=by
 have hl:=h.level_large
 have hp:=h.period
 have hf:0<=p.F∧p.F<=8*(level J:ℤ):=by rw[h.F];omega
 have hc:0<=p.C∧p.C<=(level J:ℤ):=by rw[h.C];omega
 have h1:3+2*p.F<=19*(level J:ℤ):=by omega
 have h2:p.C+2*p.F<=17*(level J:ℤ):=by omega
 calc
  _<=32*(level J:ℤ)^12*(19*(level J:ℤ))*(17*(level J:ℤ)):=
   mll (mll (mlL h.pair_bound (by decide))
    h1 (by omega) (by positivity)) h2 (by omega) (by positivity)
  _=10336*(level J:ℤ)^14:=by ring
  _<=(level J:ℤ)*(level J:ℤ)^14:=
   mlR (by omega) (by positivity)
  _=(level J:ℤ)^15:=by ring
  _< p.L:=h.level_less
lemma D_lower(h:Fits J P p):32<=p.D:=by
 have h1:(4:ℤ)^2<=(4:ℤ)^rounds J:=
  plR (by decide) (by unfold rounds;have:=h.regime.lp;omega)
 have h2:=(Gd.D_bounds (rounds J)).1
 rw[h.D]
 linarith only[h1,h2]
lemma D_upper(h:Fits J P p):p.D<=(2:ℤ)^(41*level J):=by
 have h1:=(Gd.D_bounds (rounds J)).2
 rw[h.D]
 calc
  _<=(2:ℤ)^2*((2:ℤ)^2)^rounds J:=by
   change _<=(4:ℤ)*4^rounds J
   linarith only[h1]
  _=(2:ℤ)^(2+2*rounds J):=by rw[←pow_mul,pow_add]
  _<=(2:ℤ)^(41*level J):=plR (by decide)
   (by unfold rounds;have:=h.regime.large;omega)
lemma slope_bound(h:Fits J P p):p.C*p.D<=(2:ℤ)^(42*level J):=by
 have hc:p.C<=(level J:ℤ):=by rw[h.C];exact_mod_cast h.period
 have hd:0<=p.D:=by have:=h.D_lower;omega
 calc
  _<=(2:ℤ)^level J*2^(41*level J):=
   mll (hc.trans h.level_pow) h.D_upper hd (by positivity)
  _=_:=by rw[←pow_add,show level J+41*level J=42*level J by omega]
lemma factor_bound(h:Fits J P p):p.factor<=(2:ℤ)^(43*level J):=by
 have hc:0<=p.C:=by rw[h.C];omega
 have hf:p.F=8*p.C:=by rw[h.C,h.F,mul_comm]
 have hd:=mlL h.D_lower hc
 have hl:6<=(2:ℤ)^level J:=ltr (by have:=h.level_large;omega) h.level_pow
 calc
  p.factor<=6*(p.C*p.D):=by unfold Par.factor;linarith only[hd,hf,hc]
  _<=6*(2:ℤ)^(42*level J):=mlL h.slope_bound (by decide)
  _<=(2:ℤ)^level J*2^(42*level J):=mlR hl (by positivity)
  _=_:=by rw[←pow_add,show level J+42*level J=43*level J by omega]
end St.PB.Fits
namespace St.PB
open Finset
open Pe (Par)
lemma cap_pow{J t:ℕ} {z:ℤ} (ht:t<=level J^4)
  (hz:0<=z) (hu:z<=(2:ℤ)^(64*level J^5)):
  z^t<=(cap J:ℤ):=by
 apply ltr (plL hz hu t)
 rw[←pow_mul]
 simp only[cap,Nat.cast_pow,Nat.cast_ofNat]
 apply plR (by decide)
 calc
  _<=64*level J^5*level J^4:=nmL _ ht
  _=_:=by ring
namespace Fits
variable{J P:ℕ} {p:Par}
lemma modulus_bound(h:Fits J P p) (hp:p.Valid):p.modulus<=(2:ℤ)^(64*level J^5):=by
 calc
  p.modulus<=∏_∈p.X,(2:ℤ)^(42*level J):=
   prod_le_prod (fun x hx=>ltr hp.l.le (hp.slope x hx).1)
    (fun x hx=>ltr (hp.slope x hx).2 h.slope_bound)
  _=(2:ℤ)^(42*level J*p.X.card):=by rw[prod_const,←pow_mul]
  _<=(2:ℤ)^(64*level J^5):=by
   apply plR (by decide)
   calc
    _<=42*level J*level J^4:=nmL _ h.slopes
    _=42*level J^5:=by ring
    _<=_:=nmR _ (by decide)
lemma growth_bound(h:Fits J P p) (hp:p.Valid):p.growth<=(2:ℤ)^(64*level J^5):=by
 have hf:=p.factor_nonneg hp
 have hu:p.pairs<=(2:ℤ)^(12*level J):=by
  rw[mul_comm 12 (level J),pow_mul]
  exact ltr h.pair_bound (plL (by positivity) h.level_pow _)
 have he:2<=(2:ℤ)^(55*level J):=by
  have hx:1<=55*level J:=by have:=h.regime.lp;omega
  simpa using plR (by decide:(1:ℤ)<=2) hx
 calc
  p.growth<=2+(2:ℤ)^(12*level J)*2^(43*level J):=
   add_le_add (le_refl _) (mll hu h.factor_bound hf (by positivity))
  _=2+(2:ℤ)^(55*level J):=by
   rw[←pow_add,show 12*level J+43*level J=55*level J by omega]
  _<=(2:ℤ)^(55*level J)*2:=by omega
  _=(2:ℤ)^(55*level J+1):=(pow_succ _ _).symm
  _<=_:=by
   have hx:level J<=level J^5:=by
    simpa using npR h.regime.lp (by decide:1<=5)
   exact plR (by decide) (by have:=h.regime.lp;omega)
set_option maxHeartbeats 800000 in
lemma powers(h:Fits J P p) (hp:p.Valid) {t:ℕ} (ht:t<=p.K):
  p.modulus^t<=(cap J:ℤ)∧p.growth^t<=(cap J:ℤ)∧p.modulus<=(cap J:ℤ):=by
 have ht':=ht.trans h.layers
 have hm:=(p.modulus_pos hp).le
 have hg:0<=p.growth:=by have:=p.growth_ge hp;omega
 have h1:1<=level J^4:=by
  have hu:=h.regime.lp
  have:0< level J^4:=by positivity
  omega
 exact⟨cap_pow ht' hm (h.modulus_bound hp),cap_pow ht' hg (h.growth_bound hp),
  by simpa only[pow_one] using cap_pow h1 hm (h.modulus_bound hp)⟩
end Fits
end St.PB
namespace St.PB
open Growth (q)
open Pe (Par layerCost)
lemma cost_bound{H P M t:ℕ} {x y z:ℤ} (h:5<=H)
  (hp:P<=H) (hm:M<=H) (ht:t<=H) (hx:x<=H) (hy:y<=H)
  (hz:z<=H) (hn:0<=z):
  let Q:=2*x*z
  Q.toNat<=H^3∧(4*(t*layerCost x y P M)+1)*Q.toNat<=H^10:=by
 have hh:0< H:=by omega
 have hq:(2*x*z).toNat<=H^3:=by
  have he:2*x*z<=(H:ℤ)^3:=by
   calc
    _<=2*(H:ℤ)*H:=mll (mlL hx (by decide))
     hz hn (by positivity)
    _<=(H:ℤ)*H*H:=mlR
     (mlR (by omega) (by positivity)) (by positivity)
    _=_:=by ring
  have he':2*x*z<=((H^3:ℕ):ℤ):=by push_cast;exact he
  omega
 have hP:x*(P:ℤ)<=(H:ℤ)*H:=mll hx (by exact_mod_cast hp)
  (by positivity) (by positivity)
 have h1:(x*(P:ℤ)).toNat<=H*H:=by
  have hP':x*(P:ℤ)<=((H*H:ℕ):ℤ):=by push_cast;exact hP
  omega
 have h2:2*y.toNat+1<=3*H:=by omega
 have h3:layerCost x y P M<=H^5:=by
  calc
   _<=3*H*(H*H)*H:=nml (nml h2 h1) hm
   _=3*H^4:=by ring
   _<=H*H^4:=nmR _ (by omega)
   _=_:=by ring
 have h4:4*(t*layerCost x y P M)+1<=H^7:=by
  have hv:0< H^6:=by positivity
  calc
   _<=4*(H*H^5)+1:=
    Nat.add_le_add_right (nmL _ (nml ht h3)) _
   _=4*H^6+1:=by ring
   _<=5*H^6:=by omega
   _<=H*H^6:=nmR _ h
   _=_:=by ring
 exact⟨hq,ltr (nml h4 hq) (le_of_eq (by ring))⟩
lemma Fits.total{J P t M:ℕ} {p:Par}
  (h:Fits J P p) (hp:p.Valid) (ht:t<=p.K) (hm:M<=level J^4):
  let Q:=2*(p.modulus^t)*p.modulus
  Q.toNat<=q J∧
   (4*(t*layerCost (p.modulus^t) (p.growth^t) P M)+1)*Q.toNat<=q J:=by
 obtain⟨hx,hy,hz⟩:=h.powers hp ht
 have hl:level J<=level J^4:=by
  simpa using npR h.regime.lp (by decide:1<=4)
 have hb:=h.regime.le_cap
 obtain⟨hu,hv⟩:=cost_bound h.regime.cap_big (h.period.trans (hl.trans hb))
  (hm.trans hb) (ht.trans (h.layers.trans hb)) hx hy hz (p.modulus_pos hp).le
 have hn:0< cap J:=by have:=h.regime.cap_big;omega
 have he:cap J^3<=q J:=
  ltr (npR hn (by decide:3<=10)) h.regime.cap_small
 exact⟨hu.trans he,hv.trans h.regime.cap_small⟩
lemma bounds(P k₀ k₁ k₂:ℕ):
  ∃R:ℕ,∀J≥ R,∀p:Par,
   p.D=2*Gd.D (rounds J)->p.F=(P:ℤ)*8->
   p.L=(2:ℤ)^rounds J->p.C=(P:ℤ)->
   p.K<=k₀*level J->p.X.card<=k₁*(3*rounds J+2)->
   32*p.pairs*(3+2*p.F)*(p.C+2*p.F)< p.L∧2*p.F< p.L∧32<=p.D∧
   (p.Valid->∀t≤ p.K,∀M≤ k₂*(3*rounds J+2),
    let Q:=2*(p.modulus^t)*p.modulus
    Q.toNat<=q J∧
    (4*(t*layerCost (p.modulus^t) (p.growth^t) P M)+1)*Q.toNat<=q J):=by
 obtain⟨R,hR⟩:=prepare P k₀ k₁ k₂
 refine⟨R,?_⟩
 intro J hj p hd hf hl hc hk hs
 obtain⟨h,m⟩:=hR J hj
 have f:=h p hd hf hl hc hk hs
 exact⟨f.room,f.separation,f.D_lower,fun hp _ ht _ hm=>f.total hp ht (m _ hm)⟩
end St.PB
namespace Pe
open Finset
open Gd (period roof depth D Books Slab)
open Chs (span)
open St (Rate V)
open St.Growth (Stage)
open St.PB (level)
variable{κ α:Type} {T:Fs κ} {J:κ->Fs α} {U:κ->α->Slab}
 {C:ℕ->St.Rates} {P m:ℕ} {F:κ->Books α}
lemma Libs.upper(ι:Type) (lib:Libs T J U m C F)
  (paths:Ch.Paths P C) (k₀:ℕ):
  ∃R:ℕ,∀s≥ R,∀a N:ℕ,Stage s a->a*s^48<=N->
   ∀(I:Fs ι) (w:ι->Win) (kind:ι->κ),
   (∀i∈I,kind i∈T)->I.card<=k₀*level s->
   (∀i∈I,Narrow (28*V m) (w i))->
   (∀i∈I,∀t∈sites (w i),(a:ℤ)<=16*t∧2*t<=(a*s^6:ℕ))->
   Solved s a N I w kind J U:=by
 let cap:=T.sup fun j=>(J j).card
 have size(j) (hj:j∈T):(J j).card<=cap:=le_sup (f:=fun j=>(J j).card) hj
 let P':=period (span m) P
 obtain⟨R,hR⟩:=St.PB.bounds P' k₀ (slopeFactor m cap T C) (rowFactor m cap)
 refine⟨R+P'+(roof (span m)).toNat,?_⟩
 intro s hs a N stage hn I w kind mem length narrow range
 let p:=policy P (depth s) m I.card T J U F C
 have bound:=lib.slopeCount paths size (depth s) I.card
 obtain⟨room,large,bank,small⟩:=hR s (by omega) p rfl rfl rfl rfl length bound
 have width:roof (span m)<=(s:ℤ):=by omega
 have periodLe:P'<=s:=by omega
 exact lib.finish paths size stage hn width periodLe kind mem narrow range
  ⟨bank,large,room⟩ (fun hp=>small hp I.card le_rfl _ le_rfl)
lemma automatic(ι:Type) (paths:Ch.Paths P C)
  (valid:∀j∈T,∀i∈J j,(U j i).Valid):
  ∃m:ℕ,0< m∧∀k₀:ℕ,
   ∃R:ℕ,∀s≥ R,∀a N:ℕ,Stage s a->a*s^48<=N->
   ∀(I:Fs ι) (w:ι->Win) (kind:ι->κ),
   (∀i∈I,kind i∈T)->I.card<=k₀*level s->
   (∀i∈I,Narrow (28*V m) (w i))->
   (∀i∈I,∀t∈sites (w i),(a:ℤ)<=16*t∧2*t<=(a*s^6:ℕ))->
   Solved s a N I w kind J U:=by
 obtain⟨hm,F,lib⟩:=commonLibrary paths valid 1
 exact⟨_,hm,fun k₀=>Libs.upper ι lib paths k₀⟩
end Pe
namespace Ch
open Pt Mo Finset Ob
variable{L B P:ℕ} {w h u:ℤ} {c:Chart}
lemma advanceX(D w t x:ℤ) (hD:0< D):
  cutX D (w+D*t) x=cutX D w x+t*x:=by
 unfold cutX
 rw[show(w+D*t)*x=w*x+(t*x)*D by ring,Int.add_mul_ediv_right _ _ hD.ne']
lemma advanceY(D w h t y:ℤ) (hD:0< D) (ev:2∣t):
  cutY D (w+D*t) (h+D*t) y=cutY D w h y+t*y:=by
 obtain⟨q,rfl⟩:=ev
 have nz:2*D≠0:=by omega
 by_cases e:y=D
 ·subst y
  simp only[cutY,if_true]
  ring
 simp only[cutY,if_neg e,add_lt_add_iff_right]
 by_cases g:w< h
 ·simp only[if_pos g]
  rw[show(w+D*(2*q))*y+(2*D-1)=w*y+(2*D-1)+(q*y)*(2*D) by ring,
   Int.add_mul_ediv_right _ _ nz]
  ring
 ·simp only[if_neg g]
  rw[show(w+D*(2*q))*y=w*y+(q*y)*(2*D) by ring,
   Int.add_mul_ediv_right _ _ nz]
  ring
lemma stride(hc:Sound L c) {i:Cell} (hi:i∈units c)
  (even:B%2=0) (step:P=L*B) (n:ℕ) (w h:ℤ):
  let a:=edge c i
  let r:=piece c L w h i
  let r':=piece c L (w+P*n) (h+P*n) i
  xlen r'=xlen r+(a:ℤ)*B*n∧ylen r'=ylen r+(a:ℤ)*B*n:=by
 obtain⟨_,_,_,_,_,e,f⟩:=geometry hc hi
 have hL:0<(L:ℤ):=by have:=hc.1;omega
 have j:(2:ℤ)∣(B:ℤ)*n:=dvd_mul_of_dvd_left (by omega) _
 dsimp only[piece,xlen,ylen,zoom]
 rw[show(P:ℤ)*n=L*((B:ℤ)*n) by rw[step];push_cast;ring,
   advanceX _ _ _ _ hL,advanceX _ _ _ _ hL,
   advanceY _ _ _ _ _ hL j,advanceY _ _ _ _ _ hL j]
 constructor
 ·rw[←e]
  ring
 ·rw[←f]
  ring
lemma later(ht:Target L w h) (e:P%2=0) (n:ℕ):
  Target L (w+P*n) (h+P*n):=by
 have p:=ht.width
 have q:=ht.height
 have f:=ht.gap
 have a:=ht.even
 have j:(2:ℤ)∣(P:ℤ)*n:=dvd_mul_of_dvd_left (by omega) _
 have b:0<=(P:ℤ)*n:=by positivity
 refine⟨ht.side,ht.small,by omega,by omega,?_,by omega⟩
 rwa [add_sub_add_right_eq_sub]
lemma origin{r:Rect} {x y:ℤ} {A:Ns} (p:Pck A ⟨0,x,0,y⟩)
  (e:xlen r=x) (f:ylen r=y):Pck A r:=by
 have m:=p.move r.l r.b
 rw[show shift r.l r.b ⟨0,x,0,y⟩=r by
  rw[←e,←f];cases r;simp[shift,xlen,ylen]] at m
 exact m
end Ch
namespace Ch
open Ob Mo Pt Finset
def traceRay(L a p t j:ℕ) (v:Block):AT:=
 ⟨key t v,v.d*j,(Tag.mk a p v.d).rate L⟩
def traces(b:Ray) (L a p t j:ℕ):Fs AT:=
 (b.pieces.map (traceRay L a p t j)).toFinset
def rolled(T:Fs AT) (n:ℕ):=T.image (fun z=>z.roll n)
variable{c:Chart} {L a p r d t j P B:ℕ} {u D w h:ℤ} {b:Ray} {R:Rect}
lemma trace_stock(b:Ray) (L a p t j n:ℕ):
  rolled (traces b L a p t j) n=stock b (t+j*n):=by
 ext k
 constructor
 ·intro hk
  obtain⟨z,hz,rfl⟩:=mIm.mp hk
  obtain⟨v,hv,rfl⟩:=lmM.mp (mFs.mp hz)
  apply mFs.mpr
  exact lmM.mpr ⟨v,hv,by simp only[traceRay,AT.roll,key];ring⟩
 ·intro hk
  obtain⟨v,hv,rfl⟩:=lmM.mp (mFs.mp hk)
  exact mIm.mpr ⟨traceRay L a p t j v,
   mFs.mpr (lmM.mpr ⟨v,hv,rfl⟩),
   by dsimp only[traceRay,AT.roll,key];ring⟩
lemma tight{v:Block} (hv:v∈b.pieces) (g:Good p d r b) (t:ℕ):
  0< key t v∧Rate p v.d∧
  |(key t v:ℤ)*p-((b.start+p*t:ℕ):ℤ)*v.d|<2*(p:ℤ):=by
 obtain⟨pos,_,_,_,_,rate,h1,h2⟩:=g.2.2.2.2.1 v hv
 refine⟨Nat.add_pos_left pos _,rate,?_⟩
 rw[show(key t v:ℤ)*p-((b.start+p*t:ℕ):ℤ)*v.d=(v.k:ℤ)*p-(b.start:ℤ)*v.d
   by unfold key;push_cast;ring]
 rw[Nat.mul_comm v.d b.start] at h1 h2
 rw[abs_lt]
 constructor<;>omega
def Minor(R:Rect):=min (xlen R) (ylen R)
def Major(R:Rect):=max (xlen R) (ylen R)
lemma assign(hc:Sound L c) (hp:Palette p) (ok:SmallCell L w a R)
  (g:Good p d r b) (sm:Minor R=((b.start+p*t:ℕ):ℤ))
  (lg:Major R=Minor R+d):
  (stock b t).card=span p∧Pck (stock b t) R∧Prepared w L a p (stock b t):=by
 obtain⟨size,hpck,_⟩:=raw g t
 have mid:=ok.near
 change |(L:ℤ)*Minor R-a*w|<=2*L at mid
 rw[sm] at mid
 refine⟨size,?_,?_⟩
 ·unfold Minor at sm lg
  unfold Major at lg
  rcases le_total (xlen R) (ylen R) with le|le
  ·exact origin (x:=((b.start+p*t:ℕ):ℤ)) (y:=((b.start+p*t+d:ℕ):ℤ)) hpck.transpose (by push_cast at*;omega) (by push_cast at*;omega)
  ·exact origin hpck (by push_cast at*;omega) (by push_cast at*;omega)
 ·intro k hk
  obtain⟨v,hv,rfl⟩:=lmM.mp (mFs.mp hk)
  obtain⟨pos,rate,bnd⟩:=tight hv g t
  exact⟨pos,_,rate,step_error (by have:=hc.1;omega) hp rate mid bnd⟩
lemma initialRow(hp:Palette p) (ok:SmallCell L w a R):
  ∃d r b t,Good p d r b∧Minor R=((b.start+p*t:ℕ):ℤ)∧Major R=Minor R+d:=by
 have x:=ok.x
 have y:=ok.y
 have h:=abs_le.mp ok.gap
 have f:=ok.even
 let s:=(Minor R).toNat
 let d:=(Major R-Minor R).toNat
 have q:2000<=s∧d<=2∧(d=1∨s%2=0)∧
   Minor R=(s:ℤ)∧Major R=Minor R+d:=by
  dsimp only[d,s,Major,Minor]
  omega
 obtain⟨b,t,g,e⟩:=initialise hp q.1 q.2.1 q.2.2.1
 exact⟨d,s%p,b,t,g,by rw[e];exact q.2.2.2.1,q.2.2.2.2⟩
lemma paths_good(hc:Sound L c) (hp:Palette p) (ha:a∈sides c)
  (ok:SmallCell L w a R) (g:Good p d r b)
  (sm:Minor R=((b.start+p*t:ℕ):ℤ))
  (hj:p*j=a*B) (st:P=L*B) (pos:0< P) (hD:0< D)
  (hw:|D*w-u|<4*D):
  ∀z∈traces b L a p t j,Vpth P (slopes L c) u D z:=by
 intro z hz
 obtain⟨v,hv,rfl⟩:=lmM.mp (mFs.mp hz)
 obtain⟨pk,rate,bnd⟩:=tight hv g t
 have live:Live c ⟨a,p,v.d⟩:=⟨ha,hp,rate⟩
 obtain⟨hnum,lt,_⟩:=tagBounds hc live
 have mid:=ok.near
 change |(L:ℤ)*Minor R-a*w|<=2*L at mid
 rw[sm] at mid
 have err:=step_error (by have:=hc.1;omega) hp rate mid bnd
 have jb:0< j:=by
  have ap:=(sideRange hc ha).1
  have bpos:0< B:=Nat.pos_of_ne_zero fun e=>by simp[e] at st;omega
  have q:=Nat.mul_pos ap bpos
  by_contra ne
  rw[show j=0 by omega,Nat.mul_zero] at hj
  omega
 refine⟨pk,Nat.mul_pos rate.1 jb,?_,?_,err.ideal hnum lt hD hw⟩
 ·exact mIm.mpr ⟨⟨a,p,v.d⟩,(tag_mem _).mpr live,rfl⟩
 ·dsimp only[traceRay,Tag.rate,Tag.num,Tag.den]
  have q:v.d*j*(L*p)=P*(a*v.d):=by
   calc
    _=L*v.d*(p*j):=by ring
    _=_:=by rw[hj,st];ring
  exact_mod_cast q
end Ch
namespace Ch
open Ob Mo Pt Finset
variable{L P:ℕ} {w h D t:ℤ} {c:Chart}
def Multiple(P L:ℕ):Prop:=∃B,P=L*B∧B%2=0∧48∣B∧62∣B
def Recurring(c:Chart) (L P:ℕ) (w h t D:ℤ)
  (i:Cell) (A:Fs AT):Prop:=
 A.card<=span (pal i)∧(∀z∈A,Vpth P (slopes L c) t D z)∧
 ∀n:ℕ,(rolled A n).card=span (pal i)∧
  Pck (rolled A n) (piece c L (w+P*n) (h+P*n) i)∧
  Prepared (w+P*n) L (edge c i) (pal i) (rolled A n)
lemma repeatCell(hc:Sound L c) (ht:Target L w h)
  (pos:0< P) (ev:P%2=0) (factor:Multiple P L)
  (hd:0< D) (hw:|D*w-t|<4*D) (i:Cell) (hi:i∈units c):
  ∃A,Recurring c L P w h t D i A:=by
 obtain⟨B,eq,even,x,y⟩:=factor
 have hp:=pal_ok i
 have pd:pal i∣B:=by
  rcases hp with e|e<;>rw[e]<;>assumption
 obtain⟨j,hj⟩:=dvd_mul_of_dvd_right pd (edge c i)
 have ok:=piece_size hc ht hi
 obtain⟨d,r,b,T,g,sm,lg⟩:=initialRow hp ok
 refine⟨traces b L (edge c i) (pal i) T j,?_,?_,?_⟩
 ·apply(List.toFinset_card_le (b.pieces.map (traceRay L (edge c i) (pal i) T j))).trans
  rw[List.length_map]
  exact g.2.2.2.1.le
 ·exact paths_good hc hp (listed hi) ok g sm hj.symm eq pos hd hw
 intro n
 rw[trace_stock]
 apply assign hc hp (piece_size hc (later ht ev n) hi) g
 ·have u:=stride hc hi even eq n w h
  have val:((b.start+pal i*(T+j*n):ℕ):ℤ)=
    ((b.start+pal i*T:ℕ):ℤ)+(edge c i:ℤ)*B*n:=by
   rw[show b.start+pal i*(T+j*n)=b.start+pal i*T+edge c i*B*n by rw[hj];ring]
   simp only[Nat.cast_add,Nat.cast_mul]
  rw[val,←sm]
  unfold Minor
  rw[u.1,u.2]
  omega
 ·have u:=stride hc hi even eq n w h
  unfold Minor Major at lg ⊢
  rw[u.1,u.2]
  omega
lemma union_motion(s:Fs Cell) (A:Cell->Fs AT) (n:ℕ):
  rolled (s.biUnion A) n=s.biUnion (fun i=>rolled (A i) n):=by
 ext k
 constructor
 ·intro hk
  obtain⟨z,hz,rfl⟩:=mIm.mp hk
  obtain⟨i,hi,hz⟩:=mBU.mp hz
  exact mBU.mpr ⟨i,hi,mIm.mpr ⟨z,hz,rfl⟩⟩
 ·intro hk
  obtain⟨i,hi,hk⟩:=mBU.mp hk
  obtain⟨z,hz,rfl⟩:=mIm.mp hk
  exact mIm.mpr ⟨z,mBU.mpr ⟨i,hi,hz⟩,rfl⟩
lemma series(hc:Sound L c) (ht:Target L w h)
  (pos:0< P) (ev:P%2=0) (factor:Multiple P L)
  (hd:0< D) (hw:|D*w-t|<4*D):
  ∃A:Fs AT,A.card<=1220∧
   (∀z∈A,Vpth P (slopes L c) t D z)∧
   ∀n:ℕ,Pck (rolled A n) ⟨0,w+P*n,0,h+P*n⟩:=by
 classical
 have hs:=repeatCell hc ht pos ev factor hd hw
 let X:=fun i=>if hi:i∈units c then Classical.choose (hs i hi) else ∅
 have recurs(i) (hi:i∈units c):Recurring c L P w h t D i (X i):=by
  simp only[X,dif_pos hi]
  exact Classical.choose_spec (hs i hi)
 refine⟨(units c).biUnion X,?_,?_,?_⟩
 ·rw[←tile_count hc]
  exact cBu.trans (sLe (fun i hi=>(recurs i hi).1))
 ·intro z hz
  obtain⟨i,hi,hz⟩:=mBU.mp hz
  exact(recurs i hi).2.1 z hz
 ·intro n
  have G:GoodFill c L (w+P*n) (h+P*n) (fun i=>rolled (X i) n):=
   fun i hi=>(recurs i hi).2.2 n
  rw[union_motion]
  exact(assembled hc (later ht ev n) G).2.1
end Ch
namespace Ch
open Finset
private lemma common(s:Ns) (p:∀a∈s,0< a):
  ∃G:ℕ,0< G∧∀a∈s,a∣G:=by
 induction s using Finset.induction_on with
 | empty=>exact⟨1,by decide,by simp⟩
 | @insert a s _ ih=>
  obtain⟨G,g,d⟩:=ih (fun x hx=>p _ (mInM hx))
  refine⟨a*G,Nat.mul_pos (p _ (mInS _ _)) g,?_⟩
  intro x hx
  rcases mIn.mp hx with rfl|hx
  ·exact dvd_mul_right _ _
  ·exact dvd_mul_of_dvd_right (d x hx) _
lemma universal:∃(P:ℕ) (C:ℕ->Fs St.Rate),Paths P C:=by
 obtain⟨L,c,hc,cop⟩:=inventory
 have pos:∀a∈univ.image L,0< a:=by
  intro a ha
  obtain⟨i,_,rfl⟩:=mIm.mp ha
  have e:=(hc i).1
  omega
 obtain⟨G,hG,hdiv⟩:=common _ pos
 let P:=G*2*48*62
 have pp:0< P:=by unfold P;omega
 have even:P%2=0:=by unfold P;omega
 have mul(i:Fin 112):Multiple P (L i):=by
  have a:=hdiv (L i) (mIm.mpr ⟨i,mem_univ _,rfl⟩)
  obtain⟨z,hz⟩:=a
  refine⟨z*2*48*62,?_,by omega,by omega,by omega⟩
  unfold P
  rw[hz]
  ring
 let ix:=fun i:ℕ=>(⟨i%112,Nat.mod_lt _ (by decide)⟩:Fin 112)
 let C:=fun i=>slopes (L (ix i)) (c (ix i))
 refine⟨P,C,pp,even,?_,?_⟩
 ·change St.Tpl K (wide K) C
  refine⟨?_,?_,?_⟩
  ·intro i _ r hr
   exact rate_ok (hc (ix i)) hr
  ·intro i hi j hj ne r hr s hs
   have h:ix i≠ix j:=by
    intro eq
    have f:=cgA Fin.val eq
    dsimp only[ix] at f
    rw[Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at f
    exact ne f
   exact apart_rate (hc (ix i)) (cop _ _ h) hr hs
  ·intro i _ w h t D hw hh g ev _ hd x y
   obtain⟨A,_,fill,bound⟩:=tile (hc (ix i)) hw hh g ev hd x y
   exact⟨A,fill,bound⟩
 ·intro i _ w h t D hw hh gap ev hd x
  have sm:2048<(L (ix i):ℤ):=by exact_mod_cast (hc (ix i)).1
  have lg:(L (ix i):ℤ)<33554432:=by exact_mod_cast (hc (ix i)).2.1
  exact series (hc (ix i)) ⟨sm,lg,hw,hh,gap,ev⟩ pp even (mul _) hd x
end Ch
namespace Sy
open Finset Asm Pe
open Gd (Slab)
open St (V)
open St.Growth (Stage)
lemma narrow_bands(m:ℕ) {J a:ℕ} (h:Stage J a)
  (big:16*(28*V m).toNat<=J):
  ∃(I:Fs LId) (w:LId->Win),
   Bands a (a*J^6) (28*V m) I w∧
   I.card<=(kinds.card*12*(28*V m).toNat)*St.PB.level J:=by
 let n:=(28*V m).toNat
 have pos:=St.V_pos m
 have hn:0< n:=by unfold n;omega
 have e:(n:ℤ)=28*V m:=by unfold n;omega
 refine⟨layers J n,band a (a*J^6) n,?_,(layer_size J n).le⟩
 rw[←e]
 exact bands h.multiple hn (big.trans h.ja) h.jp
lemma Bands.room{a b:ℕ} {η:ℤ} {I:Fs LId} {w:LId->Win}
  (h:Bands a b η I w):
  ∀i∈I,∀t∈sites (w i),(a:ℤ)<=16*t∧2*t<=b:=by
 intro i hi t ht
 have:=h.range i hi t ht
 omega
lemma system{J:Kind->Ns} {U:Kind->ℕ->Slab}
  (ready:∀p∈kinds,Inventory p (J p) (U p)):
  ∃R:ℕ,∀s≥ R,∀a N:ℕ,Stage s a->a*s^48<=N->
   ∃(η:ℤ) (I:Fs LId) (w:LId->Win),
    Bands a (a*s^6) η I w∧Solved s a N I w Prod.fst J U:=by
 obtain⟨P,C,paths⟩:=Ch.universal
 have good:∀p∈kinds,∀i∈J p,(U p i).Valid:=fun p hp=>(ready p hp).valid
 obtain⟨m,_,auto⟩:=automatic LId paths good
 obtain⟨R,run⟩:=auto (kinds.card*12*(28*V m).toNat)
 refine⟨R+16*(28*V m).toNat,?_⟩
 intro s hs a N stage big
 obtain⟨I,w,H,e⟩:=narrow_bands m stage (by omega)
 exact⟨_,I,w,H,run s (by omega) a N stage big I w Prod.fst H.valid e H.slim H.room⟩
end Sy
namespace St
open Finset
def Supply(m:ℕ) (K L:ℤ) (C:ℕ->St.Rates) (budget:ℕ)
  (wmin:ℤ) (smax:ℕ):Prop:=
 ∀j:Job,j.Ready m K L->wmin<=j.w->j.s<=smax->
  ∀old:Fs Mark,old.card<=budget->(∀ν∈old,0< ν.b)->
   ∃R,j.Selected m C old R
def capacity(count m smax:ℕ) (C:ℕ->St.Rates):=
 count*(27*smax*m*(palSet C).card)
def WidthBand(K:ℤ) (lo hi:ℕ) (w:ℤ):Prop:=
 8*K*((lo:ℤ)+8)<=w∧w<=(hi:ℤ)
def Aux(lo hi:ℕ) (A:Ns):Prop:=
 (∀k∈A,lo< k∧k< hi)∧∀u:ℕ,(A∩Icc u (u+100)).card<=16
variable{ι:Type} {I:Fs ι} {jobs:ι->Job} {K L:ℤ}
 {A:ι->Ns} {M:ι->Fs Mark} {lo hi:ℕ}
lemma Batch.aux(h:Batch I jobs K A M) (hK:2<=K)
  (hband:∀i∈I,WidthBand K lo hi (jobs i).w):Aux lo hi (I.biUnion A):=by
 refine⟨?_,h.combine.2.thin⟩
 intro k hk
 obtain⟨i,hi',ha⟩:=mBU.mp hk
 obtain⟨hl,hu⟩:=hband i hi'
 obtain⟨h1,h2⟩:=(h.solved i hi').2.2 k ha
 have hw:64<=(jobs i).w:=by
  have ht:=mll (show(8:ℤ)<=8*K by omega)
   (show(8:ℤ)<=(lo:ℤ)+8 by omega) (by decide) (by omega)
  omega
 have h3:=ltL (ltt hl h1) (by omega:0<=8*K)
 omega
lemma dispatch{m budget smax count:ℕ} {wmin:ℤ} {C:ℕ->St.Rates}
  (hm:10000000000000<=m) (he:m%2=0) (ht:Tpl K L C) (hL:0<=L)
  (hs:Supply m K L C budget wmin smax)
  (hcount:I.card<=count) (hc:capacity count m smax C<=budget)
  (hjob:∀i∈I,(jobs i).Ready m K L∧wmin<=(jobs i).w∧(jobs i).s<=smax):
  ∃(A:ι->Ns) (M:ι->Fs Mark),Batch I jobs K A M:=by
 have hcost:(∑i∈I,(jobs i).cost m C)<=budget:=by
  apply ltr _ hc
  calc
   _<=∑_∈I,27*smax*m*(palSet C).card:=by
    apply sLe
    intro i hi
    exact nmR _ (nmR _
     (nmL _ (hjob i hi).2.2))
   _<=capacity count m smax C:=by
    rw[sCt,smul_eq_mul]
    exact nmR _ hcount
 obtain⟨A,M,h,_⟩:=greedy hm he ht hL (fun i hi=>(hjob i hi).1) hcost
  (fun i hi=>hs _ (hjob i hi).1 (hjob i hi).2.1 (hjob i hi).2.2)
 exact⟨A,M,h⟩
end St
namespace Chs
open Finset St
variable{m budget smax:ℕ} {K L wmin:ℤ} {C:ℕ->St.Rates}
lemma checks_mono{s:ℕ} (le:s<=smax) (m:ℕ) (C:ℕ->St.Rates) (budget:ℕ):
  checks m s C budget<=checks m smax C budget:=by
 have v:slotCap m s C<=slotCap m smax C:=
  nmR _ (nmR m (nmL 3 le))
 exact nml v (Nat.add_le_add_left v budget)
lemma supply(hm:2<=m) (he:m%2=0) (ht:(m+1)%3≠0) (temp:Tpl K L C)
  (B:ℤ) (count:18*(checks m smax C budget:ℤ)< B)
  (width:3200*K^2*B<=wmin) (modulus:overhead K*B^6<=V m):
  Supply m K L C budget wmin smax:=by
 intro j ready w s
 have more:(checks m j.s C budget:ℤ)<=(checks m smax C budget:ℤ):=by
  exact_mod_cast checks_mono s m C budget
 have enough:Enough m K C budget j:=
  ⟨B,by omega,by omega,width.trans w,modulus⟩
 exact selectJob hm he ht temp ready enough
end Chs
namespace St
structure Limits(m:ℕ) (K L:ℤ) (lo hi:ℕ) (wmin:ℤ):Prop where
 large:8*(L+2)<=wmin
 wide:4800*K*K<=wmin
 positive:0< wmin
 lower:8*K*((lo:ℤ)+8)<=wmin
 upper:(hi:ℤ)<8*V m
structure Aspect(j:Job) (m:ℕ):Prop where
 many:8<=j.s
 lower:145*(j.s:ℤ)*m*V m<=target (8*V m) j.w j.h
 upper:target (8*V m) j.w j.h<=160*(j.s:ℤ)*m*V m
lemma Limits.accept{m lo hi:ℕ} {K L wmin:ℤ} {j:Job}
  (hl:Limits m K L lo hi wmin) (ha:wmin<=j.w) (hb:j.w<=(hi:ℤ))
  (hp:0< j.h) (he:j.w%2=0∨j.h%2=0) (hs:Aspect j m):
  j.Ready m K L∧WidthBand K lo hi j.w:=
 ⟨⟨hs.many,hl.large.trans ha,hl.wide.trans ha,hl.positive.trans_le ha,
  ltt hb hl.upper,hp,he,hs.lower,hs.upper⟩,hl.lower.trans ha,hb⟩
lemma aspect_of_bounds{m s:ℕ} {w h:ℤ}
  (hm:0< m) (hs:8<=s) (hw:0< w)
  (ha:146*(s:ℤ)*m*w<=8*h) (hb:8*h<=159*(s:ℤ)*m*w):
  Aspect ⟨w,h,s⟩ m:=by
 have hv:=V_pos m
 have hp:0<(s:ℤ)*m*V m:=mps (mps (by omega) (by omega)) hv
 have hw':=mlR (show 1<=(s:ℤ)*m*V m by omega) hw.le
 obtain⟨hl,hu⟩:=abs_le.mp (target_error (D:=8*V m) (H:=h) hw)
 refine⟨hs,?_,?_⟩
 ·dsimp only
  apply leR _ hw
  linarith only[hu,hw,hw',mlR ha hv.le]
 ·dsimp only
  apply leR _ hw
  linarith only[hl,hw,hw',mlR hb hv.le]
end St

-- Group the unused high labels in arithmetic progressions and fill their borders.
namespace Pt
def N(m:ℤ):=4*m+1
def A(m d:ℤ):=2*m*d
def B(m d:ℤ):=(2*m+1)*d
def X4(m a d p q:ℤ):ℤ:=
 2*A m d*p*q+B m d*(p-1-q)*(p-1+q)+4*(a+1)*p+2*N m*B m d*(p+q-1)
def Y4(m a d p q:ℤ):ℤ:=
 A m d*(q-p)*(q+p)+2*B m d*(q*(p-1))+4*a*q+2*N m*B m d*(q-p)
def X(m a d p q:ℤ):=X4 m a d p q/4
def Y(m a d p q:ℤ):=Y4 m a d p q/4
lemma N_odd(m:ℤ):N m%2=1:=by unfold N;omega
lemma X_exact(m a d p q:ℤ) (h:(p+q)%2≠0):
  4*X m a d p q=X4 m a d p q:=by
 obtain⟨u,hu⟩:∃u:ℤ,p-1-q=2*u:=⟨(p-1-q)/2,by omega⟩
 obtain⟨v,hv⟩:∃v:ℤ,p-1+q=2*v:=⟨(p-1+q)/2,by omega⟩
 have f:X4 m a d p q=
   4*(m*d*p*q+B m d*u*v+(a+1)*p+N m*B m d*v):=by
  unfold X4 A
  rw[hu,hv,show p+q-1=2*v by omega]
  ring
 unfold X
 omega
private lemma even_product(u v:ℤ) (h:(u+v)%2≠0):
  ∃w:ℤ,u*v=2*w:=by
 by_cases he:u%2=0
 ·obtain⟨x,hx⟩:∃x:ℤ,u=2*x:=⟨u/2,by omega⟩
  exact⟨x*v,by rw[hx];ring⟩
 ·obtain⟨x,hx⟩:∃x:ℤ,v=2*x:=⟨v/2,by omega⟩
  exact⟨u*x,by rw[hx];ring⟩
lemma Y_exact(m a d p q:ℤ) (h:(p+q)%2=0):
  4*Y m a d p q=Y4 m a d p q:=by
 obtain⟨u,hu⟩:∃u:ℤ,q-p=2*u:=⟨(q-p)/2,by omega⟩
 obtain⟨v,hv⟩:=even_product q (p-1) (by omega)
 have f:Y4 m a d p q=
   4*(m*d*u*(q+p)+B m d*v+a*q+N m*B m d*u):=by
  unfold Y4 A
  rw[hu,hv]
  ring
 unfold Y
 omega
lemma core_even(m a d p q:ℤ) (h:(p+q)%2=0):
  X m a d (p+1) q-X m a d p (q+1)=label (N m) a d p q+1∧
  Y m a d (p+1) (q+1)-Y m a d p q=label (N m) a d p q:=by
 have hs:=slot_double (N m) p q (N_odd m)
 simp only[raw,if_pos h] at hs
 have hx:4*(X m a d (p+1) q-X m a d p (q+1))=
   4*(a+1)+2*d*(p+N m*q):=by
  rw[mul_sub,X_exact _ _ _ _ _ (by omega),X_exact _ _ _ _ _ (by omega)]
  unfold X4 N A B
  ring
 have hy:4*(Y m a d (p+1) (q+1)-Y m a d p q)=
   4*a+2*d*(p+N m*q):=by
  rw[mul_sub,Y_exact _ _ _ _ _ (by omega),Y_exact _ _ _ _ _ h]
  unfold Y4 N A B
  ring
 rw[←hs] at hx hy
 unfold label
 constructor<;>linarith only[hx,hy]
lemma core_odd(m a d p q:ℤ) (h:(p+q)%2≠0):
  X m a d (p+1) (q+1)-X m a d p q=label (N m) a d p q+1∧
  Y m a d p (q+1)-Y m a d (p+1) q=label (N m) a d p q:=by
 have hs:=slot_double (N m) p q (N_odd m)
 simp only[raw,if_neg h] at hs
 have hx:4*(X m a d (p+1) (q+1)-X m a d p q)=
   4*(a+1)+2*d*(N m*N m+N m*p+N m-1-q):=by
  rw[mul_sub,X_exact _ _ _ _ _ (by omega),X_exact _ _ _ _ _ h]
  unfold X4 N A B
  ring
 have hy:4*(Y m a d p (q+1)-Y m a d (p+1) q)=
   4*a+2*d*(N m*N m+N m*p+N m-1-q):=by
  rw[mul_sub,Y_exact _ _ _ _ _ (by omega),Y_exact _ _ _ _ _ (by omega)]
  unfold Y4 N A B
  ring
 rw[←hs] at hx hy
 unfold label
 constructor<;>linarith only[hx,hy]
lemma bottom_X(m a d i:ℤ):
  X m a d (2*i+1) 0%2=(a+1)%2:=by
 have hn:=N_odd m
 obtain⟨t,ht⟩:=even_product i (i+N m) (by omega)
 have e:4*X m a d (2*i+1) 0=
   4*(2*((a+1)*i+B m d*t)+(a+1)):=by
  rw[X_exact _ _ _ _ _ (by omega)]
  unfold X4
  linear_combination 4*B m d*ht
 omega
lemma right_X(m a d i:ℤ):
  X m a d (N m) (2*i)%2=(a+1)%2:=by
 have hn:=N_odd m
 obtain⟨t,ht⟩:=even_product i (N m-i) (by omega)
 have e:4*(X m a d (N m) (2*i)-X m a d (N m) 0)=
   8*(m*d*N m*i+B m d*t):=by
  rw[mul_sub,X_exact _ _ _ _ _ (by omega),X_exact _ _ _ _ _ (by omega)]
  unfold X4 A
  linear_combination 4*B m d*ht
 have hb:=bottom_X m a d (2*m)
 rw[show 2*(2*m)+1=N m by unfold N;ring] at hb
 omega
lemma left_Y(m a d i:ℤ):
  Y m a d 0 (2*i)%2=0:=by
 have e:4*Y m a d 0 (2*i)=8*(m*d*i*i+a*i+2*m*B m d*i):=by
  rw[Y_exact _ _ _ _ _ (by omega)]
  unfold Y4 A N
  ring
 omega
lemma top_Y(m a d i:ℤ):
  Y m a d (2*i+1) (N m)%2=a%2:=by
 have hn:=N_odd m
 have e:4*Y m a d (2*i+1) (N m)=
   4*(2*(m*d*(2*m-i)*(2*m+i+1)+2*m*a+m*B m d*N m)+a):=by
  rw[Y_exact _ _ _ _ _ (by omega)]
  unfold Y4 A N
  ring
 omega
lemma nw_X(m a d:ℤ):
  X m a d 0 (N m)%2=0:=by
 have hn:=N_odd m
 have e:4*X m a d 0 (N m)=8*(2*m*m*B m d):=by
  rw[X_exact _ _ _ _ _ (by omega)]
  unfold X4 N
  ring
 omega
end Pt
namespace Pt
def scale(m d:ℤ):=d*N m*N m*N m
lemma N_pos{m:ℤ} (hm:0<=m):0< N m:=by unfold N;omega
lemma scale_big{m d:ℤ} (hm:0<=m) (hd:0< d):N m<=scale m d:=by
 have hn:=N_pos hm
 have hu:=mlR (show 1<=d by omega) hn.le
 rw[one_mul] at hu
 have hv:=mlR (show 1<=N m by omega) (mnn hd.le hn.le)
 have hw:=mlR (show 1<=N m by omega)
  (mnn (mnn hd.le hn.le) hn.le)
 unfold scale
 rw[one_mul,mul_comm (N m)] at hv hw
 omega
private lemma triple{m d u v w:ℤ} (hm:0<=m)
  (hu:|u|<=d*N m) (hv:|v|<=2*N m) (hw:|w|<=2*N m):
  |u*v*w|<=4*scale m d:=by
 have hn:=N_pos hm
 rw[abs_mul,abs_mul]
 have hu':=ltr (abs_nonneg u) hu
 calc
  _<=d*N m*(2*N m)*(2*N m):=
   mll (mll hu hv (abs_nonneg _) hu') hw (abs_nonneg _)
    (mnn hu' (by omega))
  _=_:=by unfold scale;ring
private lemma coefficients{m d:ℤ} (hm:0<=m) (hd:0< d):
  |A m d|<=d*N m∧|B m d|<=d*N m:=by
 have h1:=mlL (show 2*m<=N m by unfold N;omega) hd.le
 have h2:=mlL (show 2*m+1<=N m by unfold N;omega) hd.le
 unfold A B
 rw[abs_of_nonneg (mnn (by omega) hd.le),
   abs_of_nonneg (mnn (by omega) hd.le)]
 constructor<;>linarith
lemma X_close{m a d p q:ℤ} (hm:0<=m) (hd:0< d)
  (hp:0<=p) (hp':p<=N m) (hq:0<=q) (hq':q<=N m)
  (h:(p+q)%2≠0):|X m a d p q-p*a|<=6*scale m d:=by
 have hn:=N_pos hm
 have hs:=scale_big hm hd
 obtain⟨ha,hb⟩:=coefficients hm hd
 have h1:=abs_le.mp (triple (v:=p) (w:=q) hm ha
  (abs_le.mpr (by omega)) (abs_le.mpr (by omega)))
 have h2:=abs_le.mp (triple (v:=p-1-q) (w:=p-1+q) hm hb
  (abs_le.mpr (by omega)) (abs_le.mpr (by omega)))
 have h3:=abs_le.mp (triple (v:=N m) (w:=p+q-1) hm hb
  (abs_le.mpr (by omega)) (abs_le.mpr (by omega)))
 have e:=X_exact m a d p q h
 unfold X4 at e
 rw[abs_le]
 constructor<;>linarith only[e,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,hp,hp',hs]
lemma Y_close{m a d p q:ℤ} (hm:0<=m) (hd:0< d)
  (hp:0<=p) (hp':p<=N m) (hq:0<=q) (hq':q<=N m)
  (h:(p+q)%2=0):|Y m a d p q-q*a|<=6*scale m d:=by
 have hn:=N_pos hm
 have hs:=scale_big hm hd
 obtain⟨ha,hb⟩:=coefficients hm hd
 have h1:=abs_le.mp (triple (v:=q-p) (w:=q+p) hm ha
  (abs_le.mpr (by omega)) (abs_le.mpr (by omega)))
 have h2:=abs_le.mp (triple (v:=q) (w:=p-1) hm hb
  (abs_le.mpr (by omega)) (abs_le.mpr (by omega)))
 have h3:=abs_le.mp (triple (v:=N m) (w:=q-p) hm hb
  (abs_le.mpr (by omega)) (abs_le.mpr (by omega)))
 have e:=Y_exact m a d p q h
 unfold Y4 at e
 rw[abs_le]
 constructor<;>linarith only[e,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,hs,hn]
end Pt
namespace Pt
def XG(m:ℕ) (a d:ℤ):Grid:=fun p q=>X m a d p q
def YG(m:ℕ) (a d:ℤ):Grid:=fun p q=>Y m a d p q
def side(m:ℕ) (a M:ℤ):=N m*a+2*M+(N m*a)%2
def board(m:ℕ) (a M:ℤ):Rect:=
 let L:=-M+(a+1)%2
 let B₀:=-M+a%2
 ⟨L,L+side m a M,B₀,B₀+side m a M⟩
structure Good(m:ℕ) (a d M:ℤ):Prop where
 hd:0< d
 big:24*scale m d+8<=M
 even:M%2=0
 ha:10*M<=a
def Thick(M w:ℤ):=M<=2*w∧2*w<=3*M
def Long(a h:ℤ):=a<=2*h∧h<=3*a
def Bar(a M w h:ℤ):=Thick M w∧Long a h∧(w%2=0∨h%2=0)
def Rect.width(r:Rect):=r.r-r.l
def Rect.height(r:Rect):=r.t-r.b
lemma cast_order(m:ℕ):((2*(2*m)+1:ℕ):ℤ)=N m:=by
 unfold N
 push_cast
 ring
lemma order_pos(m:ℕ):0< N m:=N_pos (inn m)
namespace Good
variable{m:ℕ} {a d M:ℤ}
lemma M_pos(g:Good m a d M):0< M:=by
 have h1:=scale_big (inn m) g.hd
 have h2:=order_pos m
 have h3:=g.big
 omega
lemma a_pos(g:Good m a d M):0< a:=by
 have:=g.M_pos
 have:=g.ha
 omega
lemma side_pos(g:Good m a d M):0< side m a M:=by
 have hn:=mps (order_pos m) g.a_pos
 have:=g.M_pos
 unfold side
 omega
lemma frame(g:Good m a d M):(board m a M).Proper∧(board m a M).width=side m a M∧
  (board m a M).height=side m a M∧side m a M%2=0:=by
 have hp:=g.side_pos
 simp only[board,Rect.Proper,Rect.width,Rect.height]
 unfold side at*
 omega
lemma frame_mod(g:Good m a d M):
  (board m a M).l%2=(a+1)%2∧(board m a M).r%2=(a+1)%2∧
  (board m a M).b%2=a%2∧(board m a M).t%2=a%2:=by
 have:=g.even
 simp only[board,side]
 omega
lemma frame_offsets:
  (-(M)<=(board m a M).l∧(board m a M).l<=-M+1)∧
  (-(M)<=(board m a M).b∧(board m a M).b<=-M+1)∧
  (N m*a+M<=(board m a M).r∧(board m a M).r<=N m*a+M+2)∧
  (N m*a+M<=(board m a M).t∧(board m a M).t<=N m*a+M+2):=by
 simp only[board,side]
 omega
lemma x_bound(g:Good m a d M) (p q:ℕ) (hp:p<=2*(2*m)+1) (hq:q<=2*(2*m)+1)
  (ho:(p+q)%2≠0):|XG m a d p q-(p:ℤ)*a|<=6*scale m d:=by
 apply X_close (inn m) g.hd (by omega) _ (by omega)
 all_goals have hN:=cast_order m;omega
lemma y_bound(g:Good m a d M) (p q:ℕ) (hp:p<=2*(2*m)+1) (hq:q<=2*(2*m)+1)
  (he:(p+q)%2=0):|YG m a d p q-(q:ℤ)*a|<=6*scale m d:=by
 apply Y_close (inn m) g.hd (by omega) _ (by omega)
 all_goals have hN:=cast_order m;omega
lemma near_thick(g:Good m a d M) {u x:ℤ} (hu:-M<=u∧u<=-M+1)
  (hx:|x|<=6*scale m d):Thick M (x-u):=by
 have:=g.big
 rw[abs_le] at hx
 unfold Thick
 omega
lemma far_thick(g:Good m a d M) {v x:ℤ} (hv:N m*a+M<=v∧v<=N m*a+M+2)
  (hx:|x-N m*a|<=6*scale m d):Thick M (v-x):=by
 have:=g.big
 rw[abs_le] at hx
 unfold Thick
 omega
lemma near_long(g:Good m a d M) {u x:ℤ} (hu:-M<=u∧u<=-M+1)
  (hx:|x-a|<=6*scale m d):Long a (x-u):=by
 have:=g.big
 have:=g.ha
 rw[abs_le] at hx
 unfold Long
 omega
lemma far_long(g:Good m a d M) {v x:ℤ} (hv:N m*a+M<=v∧v<=N m*a+M+2)
  (hx:|x-(N m-1)*a|<=6*scale m d):Long a (v-x):=by
 have:=g.big
 have:=g.ha
 rw[abs_le,sub_mul,one_mul] at hx
 unfold Long
 omega
lemma mid_long(g:Good m a d M) {u v:ℤ} {p q:ℕ} (eq:q=p+2)
  (hu:|u-(p:ℤ)*a|<=6*scale m d)
  (hv:|v-(q:ℤ)*a|<=6*scale m d):Long a (v-u):=by
 have:=g.big
 have:=g.ha
 rw[abs_le] at hu hv
 rw[eq] at hv
 push_cast at hv
 rw[add_mul] at hv
 unfold Long
 omega
lemma bar_pos(g:Good m a d M) {w h:ℤ} (hb:Bar a M w h):0< w∧0< h:=by
 have:=g.M_pos
 have:=g.a_pos
 unfold Bar Thick Long at hb
 omega
end Good
lemma XG_bottom(m:ℕ) (a d:ℤ) (i:ℕ):
  XG m a d (2*i+1) 0%2=(a+1)%2:=by
 unfold XG
 push_cast
 exact bottom_X m a d i
lemma XG_right(m:ℕ) (a d:ℤ) (i:ℕ):
  XG m a d (2*(2*m)+1) (2*i)%2=(a+1)%2:=by
 unfold XG
 rw[cast_order]
 push_cast
 exact right_X m a d i
lemma YG_left(m:ℕ) (a d:ℤ) (i:ℕ):
  YG m a d 0 (2*i)%2=0:=by
 unfold YG
 push_cast
 exact left_Y m a d i
lemma YG_top(m:ℕ) (a d:ℤ) (i:ℕ):
  YG m a d (2*i+1) (2*(2*m)+1)%2=a%2:=by
 unfold YG
 rw[cast_order]
 push_cast
 exact top_Y m a d i
lemma XG_nw(m:ℕ) (a d:ℤ):XG m a d 0 (2*(2*m)+1)%2=0:=by
 unfold XG
 rw[cast_order]
 exact nw_X m a d
end Pt
namespace Pt
private lemma cast_pre(m:ℕ):((2*(2*m):ℕ):ℤ)=N m-1:=by
 have:=cast_order m
 omega
namespace Good
variable{m:ℕ} {a d M:ℤ}
lemma bottom(g:Good m a d M) (i:ℕ) (hi:i<=2*m):
  let z:=botBar (XG m a d) (YG m a d) (board m a M) i
  Bar a M z.height z.width:=by
 obtain⟨hL,hB,_,_⟩:=frame_offsets (m:=m) (a:=a) (M:=M)
 have he(j:ℕ):botU (XG m a d) (board m a M) j%2=(a+1)%2:=by
  cases j with
  | zero=>exact g.frame_mod.1
  | succ j=>exact XG_bottom m a d j
 have hy:=g.y_bound (2*i) 0 (by omega) (by omega) (by omega)
 have hx:=g.x_bound (2*i+1) 0 (by omega) (by omega) (by omega)
 simp only[Int.natCast_zero,zero_mul,sub_zero] at hy
 simp only[botBar,Rect.height,Rect.width]
 refine⟨g.near_thick hB hy,?_,Or.inr ?_⟩
 ·cases i with
  | zero=>
    apply g.near_long hL
    simpa[botU,start] using hx
  | succ i=>
    have hx':=g.x_bound (2*i+1) 0 (by omega) (by omega) (by omega)
    exact g.mid_long (p:=2*i+1) (q:=2*(i+1)+1) (by omega) hx' hx
 ·have:=he i
  have:=he (i+1)
  omega
lemma top(g:Good m a d M) (i:ℕ) (hi:i<=2*m):
  let z:=topBar (XG m a d) (YG m a d) (board m a M) (2*m) i
  Bar a M z.height z.width:=by
 obtain⟨_,_,hR,hT⟩:=frame_offsets (m:=m) (a:=a) (M:=M)
 have hy:=g.y_bound (2*i+1) (2*(2*m)+1) (by omega) (by omega) (by omega)
 rw[cast_order] at hy
 have hx:=g.x_bound (2*i) (2*(2*m)+1) (by omega) (by omega) (by omega)
 simp only[topBar,Rect.height,Rect.width]
 refine⟨g.far_thick hT hy,?_,Or.inl ?_⟩
 ·by_cases h:i=2*m
  ·subst i
   rw[cast_pre] at hx
   simpa only[topU,stop,if_pos (le_refl (2*m)),
    if_neg (show ¬ 2*m+1<=2*m by omega)] using g.far_long hR hx
  ·have hi':i+1<=2*m:=by omega
   have hx':=g.x_bound (2*(i+1)) (2*(2*m)+1) (by omega) (by omega) (by omega)
   simp only[topU,stop,if_pos hi,if_pos hi']
   exact g.mid_long (p:=2*i) (q:=2*(i+1)) (by omega) hx hx'
 ·have:=g.frame_mod.2.2.2
  have:=YG_top m a d i
  omega
lemma left(g:Good m a d M) (i:ℕ) (hi:i<=2*m):
  let z:=leftBar (XG m a d) (YG m a d) (board m a M) (2*m) i
  Bar a M z.width z.height:=by
 obtain⟨hL,_,_,hT⟩:=frame_offsets (m:=m) (a:=a) (M:=M)
 have hx:=g.x_bound 0 (2*i+1) (by omega) (by omega) (by omega)
 have hy:=g.y_bound 0 (2*i) (by omega) (by omega) (by omega)
 simp only[Int.natCast_zero,zero_mul,sub_zero] at hx
 simp only[leftBar,Rect.height,Rect.width]
 refine⟨g.near_thick hL hx,?_⟩
 by_cases h:i=2*m
 ·subst i
  rw[cast_pre] at hy
  simp only[leftU,stop,if_pos (le_refl (2*m)),
   if_neg (show ¬ 2*m+1<=2*m by omega)]
  refine⟨g.far_long hT hy,?_⟩
  have:=YG_left m a d (2*m)
  have:=XG_nw m a d
  have:=g.frame_mod
  omega
 ·have hi':i+1<=2*m:=by omega
  have hy':=g.y_bound 0 (2*(i+1)) (by omega) (by omega) (by omega)
  simp only[leftU,stop,if_pos hi,if_pos hi']
  refine⟨g.mid_long (p:=2*i) (q:=2*(i+1)) (by omega) hy hy',Or.inr ?_⟩
  have:=YG_left m a d i
  have:=YG_left m a d (i+1)
  omega
lemma right(g:Good m a d M) (i:ℕ) (hi:i<=2*m):
  let z:=rightBar (XG m a d) (YG m a d) (board m a M) (2*m) i
  Bar a M z.width z.height:=by
 obtain⟨_,hB,hR,_⟩:=frame_offsets (m:=m) (a:=a) (M:=M)
 have hx:=g.x_bound (2*(2*m)+1) (2*i) (by omega) (by omega) (by omega)
 rw[cast_order] at hx
 have hy:=g.y_bound (2*(2*m)+1) (2*i+1) (by omega) (by omega) (by omega)
 simp only[rightBar,Rect.height,Rect.width]
 refine⟨g.far_thick hR hx,?_,Or.inl ?_⟩
 ·cases i with
  | zero=>
    apply g.near_long hB
    simpa[rightU,start] using hy
  | succ i=>
    have hy':=g.y_bound (2*(2*m)+1) (2*i+1) (by omega) (by omega) (by omega)
    exact g.mid_long (p:=2*i+1) (q:=2*(i+1)+1) (by omega) hy' hy
 ·have:=g.frame_mod.2.1
  have:=XG_right m a d i
  omega
end Good
end Pt
namespace Pt
open Finset
def GridSet(n:ℕ):=range n×ˢrange n
def Placed(m:ℕ) (a d M:ℤ):=
 part (XG m a d) (YG m a d) (board m a M) (2*m)
def Tile(r:Rect) (z:ℤ):=r.width=z+1∧r.height=z
def Border(a M:ℤ) (r:Rect):=
 Bar a M r.width r.height∨Bar a M r.height r.width
lemma grid_cell(m:ℕ) (c:ℕ×ℕ):
  c∈GridSet (2*(2*m)+1)↔Cell (N m) c.1 c.2:=by
 simp only[GridSet,mPr,mRg,Cell]
 rw[←cast_order]
 omega
lemma core_shape(m:ℕ) (a d M:ℤ) (c:ℕ×ℕ):
  Tile (Placed m a d M (.inl c)) (label (N m) a d c.1 c.2):=by
 by_cases h:(c.1+c.2)%2=0
 ·simp only[Tile,Placed,part,core,if_pos h,Rect.width,Rect.height,XG,YG]
  push_cast
  exact core_even _ _ _ _ _ (by omega)
 ·simp only[Tile,Placed,part,core,if_neg h,Rect.width,Rect.height,XG,YG]
  push_cast
  exact core_odd _ _ _ _ _ (by omega)
lemma main_mem(m:ℕ) (c:ℕ×ℕ):
  Sum.inl c∈indices (2*m)↔c∈GridSet (2*(2*m)+1):=by
 simp only[indices,GridSet,dsLin]
namespace Good
variable{m:ℕ} {a d M:ℤ}
lemma main_shape(g:Good m a d M) (c:ℕ×ℕ) (hc:c∈GridSet (2*(2*m)+1)):
  ∃k:ℤ,0<=k∧k< N m*N m∧Tile (Placed m a d M (.inl c)) (a+d*k):=by
 have h:=(grid_cell m c).mp hc
 obtain⟨k,hk,hk',eq⟩:=(progression (a:=a) (order_pos m) (N_odd m) g.hd).1 _ _ h
 exact⟨k,hk,hk',eq ▸ core_shape m a d M c⟩
lemma border(g:Good m a d M) (j:ℕ⊕ℕ⊕ℕ⊕ℕ) (hj:Sum.inr j∈indices (2*m)):
  Border a M (Placed m a d M (.inr j)):=by
 rcases j with i | i | i | i
 ·simp only[indices,dsRin,dsLin,mRg,Nat.lt_succ_iff] at hj
  exact Or.inr (g.bottom i hj)
 ·simp only[indices,dsRin,dsLin,mRg,Nat.lt_succ_iff] at hj
  exact Or.inr (g.top i hj)
 ·simp only[indices,dsRin,dsLin,mRg,Nat.lt_succ_iff] at hj
  exact Or.inl (g.left i hj)
 ·simp only[indices,dsRin,mRg,Nat.lt_succ_iff] at hj
  exact Or.inl (g.right i hj)
lemma proper(g:Good m a d M) (i:Index) (hi:i∈indices (2*m)):(Placed m a d M i).Proper:=by
 have ha:=g.a_pos
 cases i with
 | inl c=>
  obtain⟨k,hk,_,ht⟩:=g.main_shape c ((main_mem m c).mp hi)
  have hdk:=mnn g.hd.le hk
  unfold Tile Rect.width Rect.height at ht
  unfold Rect.Proper
  omega
 | inr j=>
  have hp:0<(Placed m a d M (.inr j)).width∧
    0<(Placed m a d M (.inr j)).height:=by
   rcases g.border j hi with h | h
   ·exact g.bar_pos h
   ·exact(g.bar_pos h).symm
  unfold Rect.width Rect.height at hp
  unfold Rect.Proper
  omega
lemma tiling(g:Good m a d M):
  Tiling (indices (2*m)) (Placed m a d M) (board m a M):=
 patch_tiling _ _ _ _ g.frame.1 g.proper
private lemma not_border_tile(g:Good m a d M) {r:Rect} {k:ℤ} (hb:Border a M r) (hk:0<=k):
  ¬ Tile r (a+d*k):=by
 have:=g.M_pos
 have:=g.ha
 have:=mnn g.hd.le hk
 unfold Border Bar Thick at hb
 unfold Tile
 omega
lemma main_unique(g:Good m a d M) (k:ℤ) (hk:0<=k) (hk':k< N m*N m):
  ∃! i,i∈indices (2*m)∧Tile (Placed m a d M i) (a+d*k):=by
 obtain⟨⟨p,q⟩,⟨hcell,he⟩,hu⟩:=
  (progression (a:=a) (order_pos m) (N_odd m) g.hd).2 k hk hk'
 change Cell (N m) p q at hcell
 change label (N m) a d p q=a+d*k at he
 have hp:(p.toNat:ℤ)=p:=itn hcell.1
 have hq:(q.toNat:ℤ)=q:=itn hcell.2.2.1
 refine⟨.inl (p.toNat,q.toNat),⟨?_,?_⟩,?_⟩
 ·rw[main_mem,grid_cell]
  simpa only[hp,hq] using hcell
 ·have h:=core_shape m a d M (p.toNat,q.toNat)
  simpa only[hp,hq,he] using h
 ·rintro(c | j) ⟨hi,ht⟩
  ·have h:=(grid_cell m c).mp ((main_mem m c).mp hi)
   have e:=(core_shape m a d M c).2.symm.trans ht.2
   have u:=hu ((c.1:ℤ),(c.2:ℤ)) ⟨h,e⟩
   have u1:(c.1:ℤ)=p:=cgA Prod.fst u
   have u2:(c.2:ℤ)=q:=cgA Prod.snd u
   have eq:c=(p.toNat,q.toNat):=Prod.ext (by dsimp;omega) (by dsimp;omega)
   rw[eq]
  ·exact False.elim (g.not_border_tile (g.border j hi) hk ht)
end Good
end Pt
namespace St
open Finset
open Pt (Rect Tiling)
open Mo (Pck shape shift frame glue)
open Asm (Can tiles Lbl)
lemma one_oblong{k:ℕ} {r:Rect} (hp:r.Proper) (hs:shape k r):
  Pck {k} r:=by
 refine⟨fun _=>r,⟨fun _ _=>⟨hp,by simp[Rect.Inside]⟩,?_⟩,?_⟩
 ·intro u v h
  exact⟨k,⟨mem_singleton_self _,h⟩,fun _ hj=>mSn.mp hj.1⟩
 ·intro j hj
  rw[mSn.mp hj]
  exact hs
lemma fit{A:Lbl} {r:Rect} (hp:Pck A ⟨0,r.width,0,r.height⟩):
  Pck A r:=by
 have he:shift r.l r.b ⟨0,r.width,0,r.height⟩=r:=by
  cases r
  simp[shift,Rect.width,Rect.height]
 exact he ▸ hp.move r.l r.b
lemma square_tiles{A:Lbl} {o:Rect} (ho:o.Proper) (he:o.height=o.width)
  (hp:Pck A o):tiles A:=by
 have hw:0< o.width:=sub_pos.mpr ho.1
 have hs:shift (-o.l) (-o.b) o=frame o.width.toNat o.width.toNat:=by
  unfold Rect.height Rect.width at he hw
  simp only[shift,frame,Rect.width,Rect.mk.injEq]
  omega
 have h:=hp.move (-o.l) (-o.b)
 rw[hs] at h
 exact⟨_,h.square (by omega)⟩
variable{ι κ:Type}
lemma manyBoards{I:Fs ι} {f:ι->Lbl}
  (d:(I:Set ι).PairwiseDisjoint f) (p:∀i∈I,tiles (f i)):
  Can I.card (I.biUnion f):=by
 classical
 have ne(i) (hi:i∈I):(f i).Nonempty:=by
  obtain⟨_,hL,x,y,r,_,u⟩:=p i hi
  obtain⟨k,⟨hk,_⟩,_⟩:=u 0 hL 0 hL
  exact⟨k,hk⟩
 have inj:Set.InjOn f (I:Set ι):=by
  intro i hi j hj e
  obtain⟨k,hk⟩:=ne i hi
  by_contra h
  exact dsL.mp (d hi hj h) hk (e ▸ hk)
 refine⟨I.image f,le_of_eq (card_image_iff.mpr inj).symm,?_,?_,?_⟩
 ·intro A hA
  obtain⟨i,hi,rfl⟩:=mIm.mp hA
  exact⟨ne i hi,p i hi⟩
 ·ext k
  simp
 ·intro A hA B hB hne
  obtain⟨i,hi,rfl⟩:=mIm.mp hA
  obtain⟨j,hj,rfl⟩:=mIm.mp hB
  exact d hi hj (fun he=>hne (cgA f he))
lemma two_pack{I:Fs ι} {S:Fs κ} {f:ι->Lbl} {g:κ->Lbl}
  {r:ι⊕κ->Rect} {o:Rect} (hp:Tiling (I.disjSum S) r o)
  (hf:∀i∈I,Pck (f i) (r (.inl i))) (hg:∀j∈S,Pck (g j) (r (.inr j)))
  (df:(I:Set ι).PairwiseDisjoint f) (dg:(S:Set κ).PairwiseDisjoint g)
  (d:Disjoint (I.biUnion f) (S.biUnion g)):Pck (I.biUnion f∪S.biUnion g) o:=by
 classical
 let a:=Sum.elim f g
 have h(i) (hi:i∈I.disjSum S):Pck (a i) (r i):=by
  cases i with
  | inl i=>exact hf i (dsLin.mp hi)
  | inr j=>exact hg j (dsRin.mp hi)
 have sep:((I.disjSum S):Set (ι⊕κ)).PairwiseDisjoint a:=by
  rintro(i | j) hi (k | l) hj hne
  ·exact df (dsLin.mp hi) (dsLin.mp hj)
    (fun e=>hne (cgA Sum.inl e))
  ·exact dsL.mpr fun _ hu hv=>dsL.mp d
    (mBU.mpr ⟨i,dsLin.mp hi,hu⟩)
    (mBU.mpr ⟨l,dsRin.mp hj,hv⟩)
  ·exact dsL.mpr fun _ hu hv=>dsL.mp d
    (mBU.mpr ⟨k,dsLin.mp hj,hv⟩)
    (mBU.mpr ⟨j,dsRin.mp hi,hu⟩)
  ·exact dg (dsRin.mp hi) (dsRin.mp hj)
    (fun e=>hne (cgA Sum.inr e))
 have he:(I.disjSum S).biUnion a=I.biUnion f∪S.biUnion g:=by
  ext k
  rw[mUn,mBU,mBU,mBU]
  constructor
  ·rintro⟨i | j,hi,ha⟩
   ·exact .inl ⟨i,dsLin.mp hi,ha⟩
   ·exact .inr ⟨j,dsRin.mp hi,ha⟩
  ·rintro(⟨i,hi,ha⟩ | ⟨j,hj,ha⟩)
   ·exact⟨.inl i,dsLin.mpr hi,ha⟩
   ·exact⟨.inr j,dsRin.mpr hj,ha⟩
 rw[←he]
 exact glue hp h sep
end St
namespace St
open Finset
open Pt (Rect Test mass Tiling byCuts)
open Mo (Pck glue)
open Asm (Lbl)
def cut(n:ℕ) (W:ℤ) (i:ℕ):=near (n:ℤ) 2 (W*(i:ℤ))
def cutWidth(n:ℕ) (W:ℤ) (i:ℕ):=cut n W (i+1)-cut n W i
def cutRect(n:ℕ) (W H:ℤ) (i:ℕ):Rect:=⟨cut n W i,cut n W (i+1),0,H⟩
lemma cut_ends{n:ℕ} {W:ℤ} (hn:0< n) (he:W%2=0):
  cut n W 0=0∧cut n W n=W:=by
 have hp:0<(n:ℤ):=by omega
 unfold cut
 constructor
 ·apply near_exact hp (by decide) (dvd_zero _)
  simp
  omega
 ·apply near_exact hp (by decide) (by omega)
  rw[mul_comm W (n:ℤ),sub_self,mul_zero,abs_zero]
  omega
lemma cut_even(n:ℕ) (W:ℤ) (i:ℕ):cutWidth n W i%2=0:=by
 have h:(2:ℤ)∣cutWidth n W i:=dvd_sub (near_div _ _ _) (near_div _ _ _)
 omega
lemma cut_error{n:ℕ} (hn:0< n) (W:ℤ) (i:ℕ):
  |(n:ℤ)*cutWidth n W i-W|<2*n:=by
 have h:=near_length (D:=(n:ℤ)) (g:=2) (by omega) (by decide) W 1
  (i:ℤ) ((i+1:ℕ):ℤ) (by omega)
 rwa [mul_one] at h
lemma cut_tiling{n:ℕ} {W H:ℤ} (hn:0< n) (hw:0< W) (hh:0< H) (he:W%2=0)
  (hp:∀i∈range n,0< cutWidth n W i):
  Tiling (range n) (cutRect n W H) ⟨0,W,0,H⟩:=by
 apply byCuts _ _ _ ⟨hw,hh⟩
 ·intro i hi
  exact⟨sub_pos.mp (hp i hi),hh⟩
 ·intro φ
  let f:=fun i=>φ (cut n W i) 0-φ (cut n W i) H
  have h(i):mass φ (cutRect n W H i)=f i-f (i+1):=by
   simp only[mass,cutRect,f]
   ring
  simp only[h]
  rw[sum_range_sub' f]
  obtain⟨ha,hb⟩:=cut_ends hn he
  simp only[f,ha,hb,mass]
  ring
lemma parallel{n:ℕ} {r:Rect} {A:ℕ->Lbl}
  (hn:0< n) (hr:r.Proper) (he:r.width%2=0)
  (hp:∀i∈range n,0< cutWidth n r.width i)
  (ha:∀i∈range n,Pck (A i) ⟨0,cutWidth n r.width i,0,r.height⟩)
  (hd:((range n):Set ℕ).PairwiseDisjoint A):Pck ((range n).biUnion A) r:=by
 apply fit
 apply glue (cut_tiling hn (sub_pos.mpr hr.1) (sub_pos.mpr hr.2) he hp) _ hd
 intro i hi
 apply fit
 simpa only[cutRect,Rect.width,Rect.height,sub_zero,cutWidth] using ha i hi
lemma group_product{ι κ:Type} {I:Fs ι} {S:Fs κ}
  {A:ι×κ->Lbl} (pd:((I×ˢS:Fs (ι×κ)):Set (ι×κ)).PairwiseDisjoint A):
  let B:=fun i=>S.biUnion (fun j=>A (i,j))
  (I×ˢS).biUnion A=I.biUnion B∧(I:Set ι).PairwiseDisjoint B∧
   ∀i∈I,(S:Set κ).PairwiseDisjoint (fun j=>A (i,j)):=by
 classical
 refine⟨?_,?_,?_⟩
 ·ext k
  rw[mBU,mBU]
  constructor
  ·rintro⟨⟨i,j⟩,hij,hk⟩
   exact⟨i,(mPr.mp hij).1,mBU.mpr ⟨j,(mPr.mp hij).2,hk⟩⟩
  ·rintro⟨i,hi,hz⟩
   obtain⟨j,hj,hk⟩:=mBU.mp hz
   exact⟨(i,j),mPr.mpr ⟨hi,hj⟩,hk⟩
 ·intro i hi j hj ne
  apply dsL.mpr
  intro k hk hk'
  obtain⟨u,hu,h1⟩:=mBU.mp hk
  obtain⟨v,hv,h2⟩:=mBU.mp hk'
  have hn:(i,u)≠(j,v):=fun h=>ne (cgA Prod.fst h)
  exact dsL.mp (pd (mPr.mpr ⟨hi,hu⟩)
   (mPr.mpr ⟨hj,hv⟩) hn) h1 h2
 ·intro i hi j hj k hk ne
  have hn:(i,j)≠(i,k):=fun h=>ne (cgA Prod.snd h)
  exact pd (mPr.mpr ⟨hi,hj⟩) (mPr.mpr ⟨hi,hk⟩) hn
end St
namespace St.Low
open Finset
open Pt (Rect Test mass Tiling byCuts)
open Mo (Pck shape)
open Asm (tiles Lbl)
def u(k:ℕ):ℤ:=if k%2=0 then k else(k:ℤ)+1
def v(k:ℕ):ℤ:=if k%2=0 then(k:ℤ)+1 else k
lemma sides(k:ℕ):
  (k:ℤ)<=u k∧u k<=(k:ℤ)+1∧(k:ℤ)<=v k∧v k<=(k:ℤ)+1∧u k%2=0:=by
 unfold u v
 split<;>omega
def center(A:ℤ) (k:ℕ):Rect:=⟨A,A+u k,A,A+v k⟩
def arm(A:ℤ) (k:ℕ):ℕ->Rect
 | 0=>⟨0,A+u k,0,A⟩
 | 1=>⟨A+u k,2*A+u k,0,A+v k⟩
 | 2=>⟨A,2*A+u k,A+v k,2*A+u k⟩
 | _=>⟨0,A,A,2*A+u k⟩
def wind(A:ℤ) (k:ℕ):Unit⊕ℕ->Rect:=
 Sum.elim (fun _=>center A k) (arm A k)
def plate(A:ℤ) (k:ℕ):Rect:=⟨0,2*A+u k,0,2*A+u k⟩
lemma arm_spec{A:ℤ} {k i:ℕ} (hA:2<=A) (he:A%2=0) (hi:i∈range 4):
  let r:=arm A k i
  r.Proper∧r.width%2=0∧A<=r.width∧r.width<=A+k+1∧
   A-1<=r.height∧r.height<=A+k+1:=by
 have:=sides k
 have hii:=mRg.mp hi
 interval_cases i<;>simp only[arm,Rect.Proper,Rect.width,Rect.height]<;>omega
lemma center_spec(A:ℤ) {k:ℕ} (hk:0< k):
  (center A k).Proper∧Pck {k} (center A k):=by
 have h:=sides k
 have hp:(center A k).Proper:=by simp only[center,Rect.Proper];omega
 refine⟨hp,one_oblong hp ?_⟩
 by_cases he:k%2=0
 ·exact⟨true,by simp[center,u,v,he,Ob.wd,Ob.ht]⟩
 ·exact⟨false,by simp[center,u,v,he,Ob.wd,Ob.ht]⟩
lemma plate_spec{A:ℤ} (k:ℕ) (hA:2<=A):(plate A k).Proper:=by
 have:=sides k
 simp only[plate,Rect.Proper]
 omega
lemma tiling{A:ℤ} {k:ℕ} (hA:2<=A) (he:A%2=0) (hk:0< k):
  Tiling (({()}:Fs Unit).disjSum (range 4)) (wind A k) (plate A k):=by
 apply byCuts _ _ _ (plate_spec k hA)
 ·rintro(c | i) hi
  ·exact(center_spec A hk).1
  ·exact(arm_spec (k:=k) hA he (dsRin.mp hi)).1
 ·intro φ
  rw[sum_disjSum,sum_singleton,sRg,sRg,sRg,
   sRg,sum_range_zero]
  norm_num[wind,center,arm,plate,mass]
  ring
lemma mosaic{A:ℤ} {k:ℕ} {B:ℕ->Lbl}
  (hA:2<=A) (he:A%2=0) (hk:0< k)
  (hp:∀i∈range 4,Pck (B i) (arm A k i))
  (hd:((range 4):Set ℕ).PairwiseDisjoint B)
  (hoff:Disjoint {k} ((range 4).biUnion B)):
  tiles ({k}∪(range 4).biUnion B):=by
 apply square_tiles (plate_spec k hA) rfl
 have hd':(({()}:Fs Unit):Set Unit).PairwiseDisjoint (fun _=>({k}:Lbl)):=
  fun _ _ _ _ ne=>(ne (Subsingleton.elim _ _)).elim
 have h:=two_pack (f:=fun _=>({k}:Lbl)) (g:=B) (tiling hA he hk)
  (fun _ _=>(center_spec A hk).2) hp hd' hd (by simpa using hoff)
 simpa using h
end St.Low
namespace St.Low
open Finset
open Pt (Rect)
def pieces(m:ℕ):=19*1024*m
def entries(m:ℕ):=range 4×ˢrange (pieces m)
def request(A:ℤ) (m k:ℕ) (e:ℕ×ℕ):Job:=
 let r:=arm A k e.1
 ⟨cutWidth (pieces m) r.width e.2,r.height,1024⟩
structure Room(a m hi:ℕ) (A wmin:ℤ):Prop where
 even:A%2=0
 ample:1000*((pieces m:ℤ)+a+1)<=A
 minWidth:2*(pieces m:ℤ)*wmin<=A
 maxWidth:2*A<=(pieces m:ℤ)*hi
lemma pieces_pos{m:ℕ} (hm:0< m):0< pieces m:=by
 unfold pieces
 omega
variable{a m lo hi:ℕ} {K L A wmin:ℤ}
lemma Room.size(h:Room a m hi A wmin):2<=A:=by
 have:=h.ample
 omega
lemma Room.widths(h:Room a m hi A wmin) (hm:0< m) {W H:ℤ} (hW:A<=W∧W<=A+a+1)
  (hH:A-1<=H∧H<=A+a+1) (i:ℕ):
  let w:=cutWidth (pieces m) W i
  wmin<=w∧w<=(hi:ℤ)∧146*(1024:ℤ)*m*w<=8*H∧8*H<=159*(1024:ℤ)*m*w:=by
 have hn:0<(pieces m:ℤ):=by exact_mod_cast pieces_pos hm
 let w:=cutWidth (pieces m) W i
 have he:|(pieces m:ℤ)*w-W|<2*pieces m:=cut_error (pieces_pos hm) W i
 obtain⟨hl,hu⟩:=abs_lt.mp he
 have ha:=h.ample
 have h1:=h.minWidth
 have h2:=h.maxWidth
 have h1':2*((pieces m:ℤ)*wmin)<=A:=by rwa [←mul_assoc]
 have x:wmin<=w:=leL (by omega) hn
 have y:w<=(hi:ℤ):=leL (by omega) hn
 have h3:146*((pieces m:ℤ)*w)<=152*H:=by omega
 have h4:152*H<=159*((pieces m:ℤ)*w):=by omega
 unfold pieces at h3 h4
 push_cast at h3 h4
 refine⟨x,y,?_,?_⟩
 ·change 146*(1024:ℤ)*m*w<=8*H
  linarith only[h3]
 ·change 8*H<=159*(1024:ℤ)*m*w
  linarith only[h4]
lemma Room.check(h:Room a m hi A wmin) (hm:0< m) (hl:Limits m K L lo hi wmin)
  {k:ℕ} (hk:k<=a) {e:ℕ×ℕ} (he:e∈entries m):
  (request A m k e).Ready m K L∧wmin<=(request A m k e).w∧
   WidthBand K lo hi (request A m k e).w:=by
 let r:=arm A k e.1
 obtain⟨hr,_,h1,h2,h3,h4⟩:=arm_spec (k:=k) h.size h.even (mPr.mp he).1
 have hW:A<=r.width∧r.width<=A+a+1:=⟨h1,by unfold r;omega⟩
 have hH:A-1<=r.height∧r.height<=A+a+1:=⟨h3,by unfold r;omega⟩
 obtain⟨hw,hw',ha,hb⟩:=h.widths hm hW hH e.2
 have hs:Aspect (request A m k e) m:=aspect_of_bounds (s:=1024) hm (by decide)
  (hl.positive.trans_le hw) ha hb
 have htest:=hl.accept (j:=request A m k e) hw hw' (sub_pos.mpr hr.2) (Or.inl (cut_even _ _ _)) hs
 exact⟨htest.1,hw,htest.2⟩
end St.Low
namespace St
open Finset
open Asm (Can tiles Lbl)
abbrev Slot(ι κ:Type):=Σ _:ι,κ
lemma family{ι κ:Type} {I:Fs ι} {S:ι->Fs κ}
  {f:ι->Lbl} {jobs:Slot ι κ->Job}
  {A:Slot ι κ->Lbl} {M:Slot ι κ->Fs Mark}
  {K:ℤ} {lo hi:ℕ} (hK:2<=K)
  (central:(I:Set ι).PairwiseDisjoint f)
  (outside:∀i∈I,∀k∈f i,k<=lo∨hi<=k)
  (widths:∀t∈I.sigma S,WidthBand K lo hi (jobs t).w)
  (batch:Batch (I.sigma S) jobs K A M)
  (compose:∀i∈I,∀(B:κ->Lbl) (N:κ->Fs Mark),
   Batch (S i) (fun j=>jobs ⟨i,j⟩) K B N->
   Disjoint (f i) ((S i).biUnion B)->tiles (f i∪(S i).biUnion B)):
  ∃H:Lbl,Can I.card (I.biUnion f∪H)∧Aux lo hi H:=by
 classical
 let g:=fun i=>(S i).biUnion (fun j=>A ⟨i,j⟩)
 let T:=(I.sigma S).biUnion A
 have haux:Aux lo hi T:=batch.aux hK widths
 have sep(i) (hi':i∈I) (j) (hj:j∈I):Disjoint (f i) (g j):=by
  apply dsL.mpr
  intro k hk hk'
  obtain⟨u,hu,ha⟩:=mBU.mp hk'
  have hh:=haux.1 k (mBU.mpr ⟨⟨j,u⟩,mSi.mpr ⟨hj,hu⟩,ha⟩)
  have:=outside i hi' k hk
  omega
 have pd:(I:Set ι).PairwiseDisjoint (fun i=>f i∪g i):=by
  intro i hi' j hj ne
  apply dsL.mpr
  intro k hx hy
  rcases mUn.mp hx with hx | hx<;>rcases mUn.mp hy with hy | hy
  ·exact dsL.mp (central hi' hj ne) hx hy
  ·exact dsL.mp (sep i hi' j hj) hx hy
  ·exact dsL.mp (sep j hj i hi') hy hx
  ·obtain⟨u,hu,ha⟩:=mBU.mp hx
   obtain⟨v,hv,hb⟩:=mBU.mp hy
   have hn:(⟨i,u⟩:Slot ι κ)≠⟨j,v⟩:=fun h=>ne (cgA Sigma.fst h)
   exact dsL.mp (batch.combine.1 (mSi.mpr ⟨hi',hu⟩)
    (mSi.mpr ⟨hj,hv⟩) hn) ha hb
 have htile(i) (hi':i∈I):tiles (f i∪g i):=by
  have hb:=batch.reindex (S:=S i) (fun j=>⟨i,j⟩)
   (fun _ hj=>mSi.mpr ⟨hi',hj⟩)
   (by intro u _ v _ h;simpa using h)
  exact compose i hi' _ _ hb (sep i hi' i hi')
 refine⟨T,?_,haux⟩
 have he:I.biUnion (fun i=>f i∪g i)=I.biUnion f∪T:=by
  ext k
  rw[mUn,mBU,mBU,mBU]
  constructor
  ·rintro⟨i,hi',hk⟩
   rcases mUn.mp hk with hh | hh
   ·exact .inl ⟨i,hi',hh⟩
   ·obtain⟨u,hu,ha⟩:=mBU.mp hh
    exact .inr ⟨⟨i,u⟩,mSi.mpr ⟨hi',hu⟩,ha⟩
  ·rintro(⟨i,hi',hk⟩ | ⟨⟨i,j⟩,hij,hk⟩)
   ·exact⟨i,hi',mUn.mpr (.inl hk)⟩
   ·exact⟨i,(mSi.mp hij).1,mUn.mpr (.inr
     (mBU.mpr ⟨j,(mSi.mp hij).2,hk⟩))⟩
 rw[←he]
 exact manyBoards pd htile
end St
namespace St
open Finset
open Asm (Can Lbl tiles)
namespace Low
lemma Room.plate_tiles{a m lo hi k:ℕ} {K L A wmin:ℤ}
  (h:Room a m hi A wmin) (hm:0< m) (hl:Limits m K L lo hi wmin)
  (hk:k∈Icc 1 a) (B:ℕ×ℕ->Lbl) (N:ℕ×ℕ->Fs Mark)
  (hb:Batch (entries m) (request A m k) K B N)
  (hoff:Disjoint {k} ((entries m).biUnion B)):
  tiles ({k}∪(entries m).biUnion B):=by
 obtain⟨h1,h2⟩:=mIc.mp hk
 obtain⟨hu,hd,hrow⟩:=group_product (I:=range 4) (S:=range (pieces m)) hb.combine.1
 unfold entries at hoff ⊢
 rw[hu] at hoff ⊢
 apply mosaic h.size h.even h1 _ hd hoff
 intro i hi'
 obtain⟨hr,he,_⟩:=arm_spec (k:=k) h.size h.even hi'
 apply parallel (pieces_pos hm) hr he _ _ (hrow i hi')
 ·intro j hj
  exact(h.check hm hl h2 (e:=(i,j)) (mPr.mpr ⟨hi',hj⟩)).1.widthPos
 ·intro j hj
  exact(hb.solved (i,j) (mPr.mpr ⟨hi',hj⟩)).1
def count(a m:ℕ):=a*(4*pieces m)
lemma count_eq(a m:ℕ):((Icc 1 a).sigma (fun _=>entries m)).card=count a m:=by
 rw[card_sigma,sCt,smul_eq_mul,Nat.card_Icc]
 simp[count,entries]
end Low
lemma low_interval{a m lo hi budget:ℕ} {K L A wmin:ℤ} {C:ℕ->St.Rates}
  (hm:10000000000000<=m) (he:m%2=0) (ht:Tpl K L C) (hL:0<=L) (hK:2<=K)
  (ha:a<=lo) (hl:Limits m K L lo hi wmin) (h:Low.Room a m hi A wmin)
  (hs:Supply m K L C budget wmin 1024)
  (hc:capacity (Low.count a m) m 1024 C<=budget):
  ∃H:Lbl,Can a (Icc 1 a∪H)∧Aux lo hi H:=by
 classical
 let I:=Icc 1 a
 let S:=fun _:ℕ=>Low.entries m
 let jobs:Slot ℕ (ℕ×ℕ)->Job:=fun t=>Low.request A m t.1 t.2
 let f:=fun k:ℕ=>({k}:Lbl)
 have htgt(t) (hmem:t∈I.sigma S):
   (jobs t).Ready m K L∧wmin<=(jobs t).w∧WidthBand K lo hi (jobs t).w:=
  h.check (by omega) hl (mIc.mp (mSi.mp hmem).1).2 (mSi.mp hmem).2
 have hj(t) (hmem:t∈I.sigma S):
   (jobs t).Ready m K L∧wmin<=(jobs t).w∧(jobs t).s<=1024:=
  ⟨(htgt t hmem).1,(htgt t hmem).2.1,le_rfl⟩
 obtain⟨B,N,hb⟩:=dispatch hm he ht hL hs (Low.count_eq a m).le hc hj
 have disj:(I:Set ℕ).PairwiseDisjoint f:=by
  intro i _ j _ ne
  exact dsL.mpr fun _ hx hy=>ne ((mSn.mp hx).symm.trans
   (mSn.mp hy))
 have off(i) (hi':i∈I) (k) (hk:k∈f i):k<=lo∨hi<=k:=by
  have:=(mIc.mp hi').2
  rw[mSn.mp hk]
  exact .inl (ltr this ha)
 have result:=family (jobs:=jobs) hK disj off (fun t hu=>(htgt t hu).2.2) hb
  (fun _ hk=>h.plate_tiles (by omega) hl hk)
 have hU:I.biUnion f=I:=by ext k;simp[f]
 have hn:I.card=a:=by simp[I]
 rw[hU,hn] at result
 exact result
end St
namespace St
open Finset
open Asm (Lbl)
def AP(a d len:ℕ):Lbl:=(range len).image (fun j=>a+d*j)
lemma mem_AP{a d len k:ℕ}:k∈AP a d len↔∃j< len,a+d*j=k:=by
 simp only[AP,mIm,mRg]
lemma AP_card{d:ℕ} (hd:0< d) (a len:ℕ):(AP a d len).card=len:=by
 unfold AP
 rw[card_image_iff.mpr,cRg]
 intro i _ j _ h
 exact mul_left_cancel₀ hd.ne' (Nat.add_left_cancel h)
structure Runs{ι:Type} (I:Fs ι) (a d len:ι->ℕ) (E:Lbl) (D:ℕ):Prop where
 cover:I.biUnion (fun i=>AP (a i) (d i) (len i))=E
 disjoint:(I:Set ι).PairwiseDisjoint (fun i=>AP (a i) (d i) (len i))
 step:∀i∈I,0< d i∧d i<=D
lemma Runs.size{ι:Type} {I:Fs ι} {a d len:ι->ℕ} {E:Lbl} {D:ℕ}
  (h:Runs I a d len E D):(∑i∈I,len i)=E.card:=by
 rw[←h.cover,card_biUnion h.disjoint]
 exact sCg rfl (fun i hi=>(AP_card (h.step i hi).1 (a i) (len i)).symm)
namespace Outer
def order(r:ℕ):=2*(2*r)+1
def cells(r:ℕ):=order r*order r
def weight(r:ℕ):=2*(order r+1)
lemma cells_pos(r:ℕ):0< cells r:=by
 have h:0< order r:=by unfold order;omega
 exact Nat.mul_pos h h
structure Chunk where
 first:ℕ
 step:ℕ
 rank:ℕ
def Chunk.labels(q:Chunk):=AP q.first q.step (cells q.rank)
abbrev Tag:=ℕ⊕ℕ
def tags(r len:ℕ):Fs Tag:=
 (range (len/cells r)).disjSum (range (len%cells r))
def rank(r:ℕ):Tag->ℕ
 | .inl _=>r
 | .inr _=>0
def start(r len:ℕ):Tag->ℕ
 | .inl i=>cells r*i
 | .inr j=>cells r*(len/cells r)+j
def indices(r len:ℕ) (e:Tag):=
 Ico (start r len e) (start r len e+cells (rank r e))
def block(r a d len:ℕ) (e:Tag):Chunk:=
 ⟨a+d*start r len e,d,rank r e⟩
lemma mem_block{r a d len k:ℕ} {e:Tag}:
  k∈(block r a d len e).labels↔∃j∈indices r len e,a+d*j=k:=by
 simp only[block,Chunk.labels,mem_AP,indices,mem_Ico]
 constructor
 ·rintro⟨j,hj,hk⟩
  exact⟨start r len e+j,by omega,by rw[Nat.mul_add,←Nat.add_assoc];exact hk⟩
 ·rintro⟨j,hj,hk⟩
  refine⟨j-start r len e,by omega,?_⟩
  rw[Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le hj.1]
  exact hk
lemma indices_union(r len:ℕ):(tags r len).biUnion (indices r len)=range len:=by
 have hc:=cells_pos r
 have he:=Nat.mod_add_div len (cells r)
 ext j
 rw[mBU,mRg]
 constructor
 ·rintro⟨i | i,hi,hj⟩
  ·have hi':=mRg.mp (dsLin.mp hi)
   have hup:=nmL (cells r) hi'
   rw[Nat.mul_succ] at hup
   simp only[indices,mem_Ico,start,rank] at hj
   omega
  ·have hi':=mRg.mp (dsRin.mp hi)
   simp only[indices,mem_Ico,start,rank,show cells 0=1 by decide] at hj
   omega
 ·intro hj
  by_cases h:j< cells r*(len/cells r)
  ·have hq:j/cells r< len/cells r:=(Nat.div_lt_iff_lt_mul hc).mpr
    (by rw[mul_comm];exact h)
   refine⟨.inl (j/cells r),dsLin.mpr (mRg.mpr hq),?_⟩
   have hu:=Nat.mod_add_div j (cells r)
   have hv:=Nat.mod_lt j hc
   simp only[indices,mem_Ico,start,rank]
   omega
  ·refine⟨.inr (j-cells r*(len/cells r)),dsRin.mpr
    (mRg.mpr (by omega)),?_⟩
   simp only[indices,mem_Ico,start,rank,show cells 0=1 by decide]
   omega
lemma indices_disjoint(r len:ℕ):
  ((tags r len):Set Tag).PairwiseDisjoint (indices r len):=by
 have hsplit(i) (hi:i< len/cells r):cells r*i+cells r<=cells r*(len/cells r):=by
  rw[←Nat.mul_succ]
  exact nmL _ hi
 rintro(i | i) hi (j | j) hj ne<;>apply dsL.mpr<;>intro k hk hk'<;>
  simp only[indices,mem_Ico,start,rank,show cells 0=1 by decide] at hk hk'
 ·have hn:i≠j:=fun h=>ne (cgA Sum.inl h)
  rcases lt_or_gt_of_ne hn with he | he
  ·have h:=nmL (cells r) he
   rw[Nat.mul_succ] at h
   omega
  ·have h:=nmL (cells r) he
   rw[Nat.mul_succ] at h
   omega
 ·have:=hsplit i (mRg.mp (dsLin.mp hi))
  omega
 ·have:=hsplit j (mRg.mp (dsLin.mp hj))
  omega
 ·have hn:i≠j:=fun h=>ne (cgA Sum.inr h)
  omega
lemma block_union(r a d len:ℕ):
  (tags r len).biUnion (fun e=>(block r a d len e).labels)=AP a d len:=by
 ext k
 rw[mBU,mem_AP]
 constructor
 ·rintro⟨e,he,hk⟩
  obtain⟨j,hj,equ⟩:=mem_block.mp hk
  refine⟨j,mRg.mp ?_,equ⟩
  rw[←indices_union r len]
  exact mBU.mpr ⟨e,he,hj⟩
 ·rintro⟨j,hj,equ⟩
  have hj':=mRg.mpr hj
  rw[←indices_union r len] at hj'
  obtain⟨e,he,he'⟩:=mBU.mp hj'
  exact⟨e,he,mem_block.mpr ⟨j,he',equ⟩⟩
lemma block_disjoint{d:ℕ} (hd:0< d) (r a len:ℕ):
  ((tags r len):Set Tag).PairwiseDisjoint (fun e=>(block r a d len e).labels):=by
 intro i hi j hj hn
 apply dsL.mpr
 intro k hk hk'
 obtain⟨u,hu,h1⟩:=mem_block.mp hk
 obtain⟨v,hv,h2⟩:=mem_block.mp hk'
 have eq:u=v:=mul_left_cancel₀ hd.ne' (Nat.add_left_cancel (h1.trans h2.symm))
 exact dsL.mp (indices_disjoint r len hi hj hn) hu (eq.symm ▸ hv)
lemma block_weight(r len:ℕ):
  (∑e∈tags r len,weight (rank r e))=(len/cells r)*weight r+(len%cells r)*4:=by
 simp only[tags,sum_disjSum,rank,sCt,cRg]
 rfl
end Outer
end St
namespace St.Outer
open Pt (Rect Bar Border Thick Long)
open Mo (Pck)
def strips(m:ℕ) (w h:ℤ):=
 (near (152*(m:ℤ)*V m) 1 (target (8*V m) w h)).toNat
def request(m:ℕ) (r:Rect):Job:=
 let w:=min r.width r.height
 let h:=max r.width r.height
 ⟨w,h,strips m w h⟩
lemma turn_back{r:Rect} {m:ℕ} {K:ℤ} {A:Ns} {N:Fs Mark}
  (hs:(request m r).Solved K A N):Pck A r:=by
 apply fit
 have hp:=hs.1
 by_cases h:r.width<=r.height
 ·simpa only[request,min_eq_left h,max_eq_right h] using hp
 ·have hh:=(lt_of_not_ge h).le
  simpa only[request,min_eq_right hh,max_eq_left hh,Mo.turn] using hp.transpose
lemma tall{m smax:ℕ} {w h:ℤ} (hm:0< m) (hw:0< w)
  (ha:300*(m:ℤ)*w<=h) (hb:h<=(m:ℤ)*w*smax):
  Aspect ⟨w,h,strips m w h⟩ m∧strips m w h<=smax:=by
 let T:=target (8*V m) w h
 let s:=near (152*(m:ℤ)*V m) 1 T
 have hV:=V_pos m
 have hv:0<(m:ℤ)*V m:=mps (by omega) hV
 have hwv:=mlR (show 1<=(m:ℤ)*V m by omega) hw.le
 have he:|2*(8*V m*h-w*T)|<=w:=target_error hw
 obtain⟨hl,hu⟩:=abs_le.mp he
 have hlo:2300*(m:ℤ)*V m<=T:=by
  apply leR _ hw
  linarith only[hu,hw,hwv,mlR ha hV.le]
 have hup:T<=(8*(smax:ℤ)+1)*m*V m:=by
  apply leR _ hw
  linarith only[hl,hw,hwv,mlR hb hV.le]
 have hp:0<152*(m:ℤ)*V m:=by linarith only[hv]
 have herr:-(1*(152*(m:ℤ)*V m))<2*(152*(m:ℤ)*V m*s-T)∧
   2*(152*(m:ℤ)*V m*s-T)<=1*(152*(m:ℤ)*V m):=
  near_error hp (by decide) T
 have hs:12<=s:=by
  apply leR _ hv
  linarith only[hlo,herr.1,hv]
 have hs':s<=(smax:ℤ):=by
  apply leR _ hv
  linarith only[hlo,hup,herr.2,hv]
 have hsv:=mlR hs hv.le
 change Aspect ⟨w,h,s.toNat⟩ m∧s.toNat<=smax
 refine⟨⟨by dsimp;omega,?_,?_⟩,by omega⟩
 ·change 145*(s.toNat:ℤ)*m*V m<=T
  rw[itn (by omega:0<=s)]
  linarith only[hsv,herr.2,hv]
 ·change T<=160*(s.toNat:ℤ)*m*V m
  rw[itn (by omega:0<=s)]
  linarith only[hsv,herr.1,hv]
structure Room(b N m hi smax:ℕ) (M wmin:ℤ):Prop where
 even:M%2=0
 positive:0< M
 minWidth:2*wmin<=M
 maxWidth:3*M<=2*(hi:ℤ)
 minHeight:900*(m:ℤ)*M<=b
 maxHeight:6*(N:ℤ)<=(m:ℤ)*M*smax
lemma Room.orientation{b N m hi smax:ℕ} {M wmin a:ℤ} {r:Rect}
  (h:Room b N m hi smax M wmin) (ha:10*M<=a) (hb:Border a M r):
  Bar a M (min r.width r.height) (max r.width r.height):=by
 have hp:=h.positive
 rcases hb with hb|hb
 ·have hw:r.width<=r.height:=by unfold Bar Thick Long at hb;omega
  rwa [min_eq_left hw,max_eq_right hw]
 ·have hw:r.height<=r.width:=by unfold Bar Thick Long at hb;omega
  rwa [min_eq_right hw,max_eq_left hw]
lemma Room.check{b N m lo hi smax:ℕ} {K L M wmin a:ℤ} {r:Rect}
  (h:Room b N m hi smax M wmin) (hm:0< m) (hl:Limits m K L lo hi wmin)
  (ha:10*M<=a) (ha':(b:ℤ)<=a) (ha'':a<=(N:ℤ)) (hr:Border a M r):
  (request m r).Ready m K L∧wmin<=(request m r).w∧(request m r).s<=smax∧
   WidthBand K lo hi (request m r).w:=by
 let w:=min r.width r.height
 let u:=max r.width r.height
 have ht:Bar a M w u:=h.orientation ha hr
 obtain⟨⟨hw1,hw2⟩,⟨hu1,hu2⟩,he⟩:=ht
 have h1:=h.minWidth
 have h2:=h.maxWidth
 have h3:=h.positive
 have hm':0<=(m:ℤ):=by omega
 have hsm:0<=(m:ℤ)*smax:=mnn hm' (by omega)
 have hlo:300*(m:ℤ)*w<=u:=by
  linarith only[mlL hw2 hm',h.minHeight,ha',hu1]
 have hup:u<=(m:ℤ)*w*smax:=by
  linarith only[mlL hw1 hsm,h.maxHeight,ha'',hu2]
 obtain⟨hs,hs'⟩:=tall hm (by omega:0< w) hlo hup
 have ha1:wmin<=w:=by omega
 have ha2:w<=(hi:ℤ):=by omega
 have ha3:0< u:=by omega
 obtain⟨hd,hb⟩:=hl.accept (j:=request m r) ha1 ha2 ha3 he hs
 exact⟨hd,ha1,hs',hb⟩
end St.Outer
namespace St.Outer
open Finset
open Asm (tiles Lbl)
open Mo (Pck shape)
open Pt (Rect Good GridSet Tile Placed Border)
abbrev SideId:=ℕ⊕ℕ⊕ℕ⊕ℕ
def bars(r:ℕ):Fs SideId:=
 let row:=range (2*r+1)
 row.disjSum (row.disjSum (row.disjSum row))
lemma bars_card(r:ℕ):(bars r).card=weight r:=by
 simp only[bars,card_disjSum,cRg,weight,order]
 omega
def Chunk.OK(q:Chunk) (M:ℤ):=Good q.rank (q.first:ℤ) (q.step:ℤ) M
def Chunk.grid(q:Chunk):=GridSet (order q.rank)
def Chunk.part(q:Chunk) (M:ℤ):=Placed q.rank (q.first:ℤ) (q.step:ℤ) M
def Chunk.label(q:Chunk) (M:ℤ) (c:ℕ×ℕ):=
 (q.part M (.inl c)).height.toNat
def Chunk.jobs(q:Chunk) (M:ℤ) (m:ℕ) (e:SideId):=
 request m (q.part M (.inr e))
variable{q:Chunk} {M:ℤ}
lemma Chunk.OK.border(g:q.OK M) (e:SideId) (he:e∈bars q.rank):
  Border (q.first:ℤ) M (q.part M (.inr e)):=
 Good.border g e (dsRin.mpr he)
lemma Chunk.OK.repr(g:q.OK M) {c:ℕ×ℕ} (hc:c∈q.grid):
  ∃k:ℤ,0<=k∧k< Pt.N q.rank*Pt.N q.rank∧
   Tile (q.part M (.inl c)) ((q.first:ℤ)+q.step*k)∧
   (q.label M c:ℤ)=(q.first:ℤ)+q.step*k:=by
 obtain⟨k,hk,hk',ht⟩:=Good.main_shape g c hc
 have hp:0<=(q.first:ℤ)+q.step*k:=
  add_nonneg (by omega) (mnn (by omega) hk)
 refine⟨k,hk,hk',ht,?_⟩
 change (((Placed q.rank q.first q.step M (.inl c)).height.toNat):ℤ)=_
 rw[ht.2,itn hp]
lemma Chunk.OK.injective(g:q.OK M):Set.InjOn (q.label M) (q.grid:Set (ℕ×ℕ)):=by
 intro c hc c' hc' he
 obtain⟨k,hk,hk',ht,hz⟩:=g.repr hc
 obtain⟨_,_,_,ht',hz'⟩:=g.repr hc'
 rw[←hz',←he,hz] at ht'
 have hu:=Good.main_unique g k hk hk'
 exact Sum.inl.inj (hu.unique
  ⟨(Pt.main_mem q.rank c).mpr hc,ht⟩
  ⟨(Pt.main_mem q.rank c').mpr hc',ht'⟩)
lemma Chunk.OK.central(g:q.OK M):
  q.grid.biUnion (fun c=>{q.label M c})=q.labels:=by
 have hr:q.grid.image (q.label M)⊆q.labels:=by
  intro z hz
  obtain⟨c,hc,rfl⟩:=mIm.mp hz
  obtain⟨k,hk,hk',_,he⟩:=g.repr hc
  apply mem_AP.mpr
  refine⟨k.toNat,?_,?_⟩
  ·have hc':(cells q.rank:ℤ)=Pt.N q.rank*Pt.N q.rank:=by
    simp only[cells,order,Nat.cast_mul,Pt.cast_order]
   omega
  ·have h:((q.first+q.step*k.toNat:ℕ):ℤ)=(q.label M c:ℤ):=by
    push_cast
    rw[itn hk,he]
   omega
 have eq:=eq_of_subset_of_card_le hr (by
  rw[card_image_iff.mpr g.injective,Chunk.grid,GridSet,cPr,cRg]
  unfold Chunk.labels AP
  exact ltr cIm (le_of_eq (cRg _)))
 rw[←eq]
 ext k
 simp[eq_comm]
lemma Chunk.OK.oblong(g:q.OK M) (c:ℕ×ℕ) (hc:c∈q.grid):
  Pck {q.label M c} (q.part M (.inl c)):=by
 obtain⟨_,_,_,ht,he⟩:=g.repr hc
 apply one_oblong (Good.proper g _ ((Pt.main_mem q.rank c).mpr hc))
 refine⟨false,?_,?_⟩
 ·simp only[Ob.wd,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_one,he]
  exact ht.1
 ·simp only[Ob.ht,Bool.false_eq_true,if_false,he]
  exact ht.2
lemma Chunk.OK.mosaic(g:q.OK M) {m:ℕ} {K:ℤ} (B:SideId->Lbl) (N:SideId->Fs Mark)
  (hb:Batch (bars q.rank) (q.jobs M m) K B N)
  (hoff:Disjoint q.labels ((bars q.rank).biUnion B)):
  tiles (q.labels∪(bars q.rank).biUnion B):=by
 obtain⟨ho,hw,hh,_⟩:=Good.frame g
 apply square_tiles ho (hh.trans hw.symm)
 rw[←g.central] at hoff ⊢
 have hd:(q.grid:Set (ℕ×ℕ)).PairwiseDisjoint
   (fun c=>({q.label M c}:Lbl)):=by
  intro i hi j hj hn
  exact dsL.mpr fun _ hx hy=>
   hn (g.injective hi hj ((mSn.mp hx).symm.trans (mSn.mp hy)))
 exact two_pack (I:=q.grid) (S:=bars q.rank) (r:=q.part M) (Good.tiling g)
  g.oblong (fun e he=>turn_back (hb.solved e he)) hd hb.combine.1 hoff
end St.Outer
namespace St.Outer
open Finset
open Asm (Lbl)
variable{ι:Type}
def splitSet(I:Fs ι) (r:ℕ) (len:ι->ℕ):Fs (Slot ι Tag):=
 I.sigma (fun i=>tags r (len i))
def splitAt(r:ℕ) (a d len:ι->ℕ) (t:Slot ι Tag):Chunk:=
 block r (a t.1) (d t.1) (len t.1) t.2
def count(r N b:ℕ):=N/cells r*weight r+b*cells r*4
variable{I:Fs ι} {a d len:ι->ℕ} {E:Lbl} {D:ℕ}
lemma split_cover(h:Runs I a d len E D) (r:ℕ):
  (splitSet I r len).biUnion (fun t=>(splitAt r a d len t).labels)=E:=by
 rw[←h.cover]
 ext k
 rw[mBU,mBU]
 constructor
 ·rintro⟨⟨i,e⟩,hi,hk⟩
  have h':=mSi.mp hi
  refine⟨i,h'.1,?_⟩
  rw[←block_union r]
  exact mBU.mpr ⟨e,h'.2,hk⟩
 ·rintro⟨i,hi,hk⟩
  rw[←block_union r] at hk
  obtain⟨e,he,hk⟩:=mBU.mp hk
  exact⟨⟨i,e⟩,mSi.mpr ⟨hi,he⟩,hk⟩
lemma split_disjoint(h:Runs I a d len E D) (r:ℕ):
  ((splitSet I r len):Set (Slot ι Tag)).PairwiseDisjoint
   (fun t=>(splitAt r a d len t).labels):=by
 rintro⟨i,e⟩ hi ⟨j,f⟩ hj ne
 obtain⟨hi',he⟩:=mSi.mp hi
 obtain⟨hj',hf⟩:=mSi.mp hj
 by_cases eq:i=j
 ·subst j
  have hn:e≠f:=by rintro rfl;exact ne rfl
  exact block_disjoint (h.step i hi').1 r (a i) (len i) he hf hn
 ·apply dsL.mpr
  intro k hk hk'
  refine dsL.mp (h.disjoint hi' hj' eq) (show k∈AP (a i) (d i) (len i) from ?_) ?_
  ·rw[←block_union r]
   exact mBU.mpr ⟨e,he,hk⟩
  ·change k∈AP (a j) (d j) (len j)
   rw[←block_union r]
   exact mBU.mpr ⟨f,hf,hk'⟩
lemma split_data(h:Runs I a d len E D) {r:ℕ} {t:Slot ι Tag} (ht:t∈splitSet I r len):
  let q:=splitAt r a d len t
  q.first∈E∧0< q.step∧q.step<=D∧q.rank<=r:=by
 have hf:(splitAt r a d len t).first∈E:=by
  rw[←split_cover h r]
  refine mBU.mpr ⟨t,ht,mem_AP.mpr ⟨0,cells_pos _,?_⟩⟩
  simp
 have hr:rank r t.2<=r:=by cases t.2<;>simp[rank]
 have hs:=h.step _ (mSi.mp ht).1
 exact⟨hf,hs.1,hs.2,hr⟩
lemma split_count(h:Runs I a d len E D) {N b:ℕ} (hN:E.card<=N) (hb:I.card<=b) (r:ℕ):
  (∑t∈splitSet I r len,weight (splitAt r a d len t).rank)<=count r N b:=by
 have hdiv:(∑i∈I,len i/cells r)<=N/cells r:=by
  apply(Nat.le_div_iff_mul_le (cells_pos r)).mpr
  rw[sum_mul]
  rw[←h.size] at hN
  exact ltr (sLe fun i _=>Nat.div_mul_le_self (len i) (cells r)) hN
 have hmod:(∑i∈I,len i%cells r)<=b*cells r:=by
  calc
   _<=∑_∈I,cells r:=sLe fun i _=>(Nat.mod_lt (len i) (cells_pos r)).le
   _<=b*cells r:=by rw[sCt,smul_eq_mul];exact nmR _ hb
 rw[splitSet,sum_sigma]
 simp only[splitAt,block,block_weight,sAdd,←sum_mul]
 exact Nat.add_le_add (nmR _ hdiv) (nmR _ hmod)
end St.Outer
namespace St
open Finset
open Asm (Can Lbl)
namespace Outer
lemma Room.certify{b N m hi smax D r:ℕ} {M wmin:ℤ} {q:Chunk}
  (h:Room b N m hi smax M wmin) (hm:0< m)
  (hM:24*((D:ℤ)*order r*order r*order r)+8<=M)
  (hf:b<=q.first) (hs:0< q.step) (hd:q.step<=D) (hr:q.rank<=r):
  q.OK M:=by
 have ho:order q.rank<=order r:=by unfold order;omega
 have hs':q.step*order q.rank*order q.rank*order q.rank<=D*order r*order r*order r:=
  nml (nml (nml hd ho) ho) ho
 have hs'':Pt.scale q.rank q.step<=(D:ℤ)*order r*order r*order r:=by
  have he:Pt.N q.rank=(order q.rank:ℤ):=(Pt.cast_order _).symm
  rw[Pt.scale,he]
  exact_mod_cast hs'
 have hp:=h.positive
 have ha:=h.minHeight
 have hmul:=mlR (show(1:ℤ)<=m by omega) hp.le
 refine⟨by omega,by omega,h.even,?_⟩
 have hb:10*M<=(b:ℤ):=by linarith only[ha,hmul,hp]
 omega
end Outer
open Outer
lemma outer_counted{ι:Type} {I:Fs ι} {a d len:ι->ℕ} {E:Lbl}
  {b N r D num m lo hi smax budget:ℕ} {K L M wmin:ℤ} {C:ℕ->St.Rates}
  (hm:10000000000000<=m) (he:m%2=0) (ht:Tpl K L C) (hL:0<=L) (hK:2<=K)
  (hhi:hi<=b) (hl:Limits m K L lo hi wmin) (h:Outer.Room b N m hi smax M wmin)
  (hs:Supply m K L C budget wmin smax)
  (hc:capacity (Outer.count r N num) m smax C<=budget)
  (hM:24*((D:ℤ)*order r*order r*order r)+8<=M)
  (runs:Runs I a d len E D) (hI:I.card<=num) (hE:E⊆Icc (b+1) N):
  ∃H:Lbl,Can (splitSet I r len).card (E∪H)∧Aux lo hi H:=by
 classical
 let T:=splitSet I r len
 let q:=splitAt r a d len
 let S:=fun t=>bars (q t).rank
 let jobs:Slot (Slot ι Tag) SideId->Job:=fun t=>(q t.1).jobs M m t.2
 have hN:E.card<=N:=by
  have hv:=cLc hE
  rw[Nat.card_Icc] at hv
  omega
 have cnt:(T.sigma S).card<=Outer.count r N num:=by
  simp only[S,card_sigma,bars_card]
  exact split_count runs hN hI r
 have info(t) (ht':t∈T):(q t).OK M∧b<=(q t).first∧(q t).first<=N:=by
  obtain⟨hf,hp,hd,hr⟩:=split_data runs ht'
  obtain⟨ha,hb⟩:=mIc.mp (hE hf)
  exact⟨h.certify (by omega) hM (Nat.le_of_succ_le ha) hp hd hr,
   Nat.le_of_succ_le ha,hb⟩
 have hj(t) (ht':t∈T.sigma S):
   (jobs t).Ready m K L∧wmin<=(jobs t).w∧(jobs t).s<=smax∧
    WidthBand K lo hi (jobs t).w:=by
  obtain⟨hi',he'⟩:=mSi.mp ht'
  obtain⟨g,ha,hb⟩:=info t.1 hi'
  exact h.check (by omega) hl (Pt.Good.ha g)
   (by exact_mod_cast ha) (by exact_mod_cast hb) (g.border t.2 he')
 obtain⟨A,P,batch⟩:=dispatch (jobs:=jobs) hm he ht hL hs cnt hc
  (fun t hu=>⟨(hj t hu).1,(hj t hu).2.1,(hj t hu).2.2.1⟩)
 have off(i) (hi':i∈T) (k) (hk:k∈(q i).labels):k<=lo∨hi<=k:=by
  have hk':k∈E:=by
   rw[←split_cover runs r]
   exact mBU.mpr ⟨i,hi',hk⟩
  have:=(mIc.mp (hE hk')).1
  omega
 have result:=family (jobs:=jobs) hK (split_disjoint runs r) off
  (fun t hu=>(hj t hu).2.2.2) batch (fun i hi'=>(info i hi').1.mosaic)
 rw[split_cover runs r] at result
 exact result
lemma outer_interval{ι:Type} {I:Fs ι} {a d len:ι->ℕ} {E:Lbl}
  {b N r D num m lo hi smax budget:ℕ} {K L M wmin:ℤ} {C:ℕ->St.Rates}
  (hm:10000000000000<=m) (he:m%2=0) (ht:Tpl K L C) (hL:0<=L) (hK:2<=K)
  (hhi:hi<=b) (hl:Limits m K L lo hi wmin) (h:Outer.Room b N m hi smax M wmin)
  (hs:Supply m K L C budget wmin smax)
  (hc:capacity (Outer.count r N num) m smax C<=budget)
  (hM:24*((D:ℤ)*order r*order r*order r)+8<=M)
  (runs:Runs I a d len E D) (hI:I.card<=num) (hE:E⊆Icc (b+1) N):
  ∃H:Lbl,Can 0 (E∪H)∧Aux lo hi H:=by
 obtain⟨H,⟨P,_,hp⟩,ha⟩:=outer_counted hm he ht hL hK hhi hl h hs hc hM runs hI hE
 exact⟨H,⟨P,Nat.zero_le _,hp⟩,ha⟩
end St
namespace St.Growth
open Finset
def slotCoeff(C:ℕ->St.Rates):=3*1024*6*(palSet C).card
def budgetCoeff(C:ℕ->St.Rates):=
 4*(19*1024*6)*(27*1024*6*(palSet C).card)
def score(C:ℕ->St.Rates):=
 18*slotCoeff C*(budgetCoeff C+slotCoeff C)+1
def widthCoeff(K:ℤ) (C:ℕ->St.Rates):=3200*K^2*(score C:ℤ)
def lowB(J a:ℕ) (C:ℕ->St.Rates):=score C*a*J^3
def lowW(J a:ℕ) (K:ℤ) (C:ℕ->St.Rates):=3200*K^2*(lowB J a C:ℤ)
def lowBudget(J a:ℕ) (C:ℕ->St.Rates):=
 capacity (Low.count a (depth J)) (depth J) 1024 C
def maxStrips(J:ℕ):=J^90
def outerW(J a:ℕ):=(a:ℤ)*(J:ℤ)^2
def outerCount(J N:ℕ):=Outer.count (rank J) N (q J)
def outerBudget(J N:ℕ) (C:ℕ->St.Rates):=
 capacity (outerCount J N) (depth J) (maxStrips J) C
structure Fixed(J:ℕ) (K L:ℤ) (C:ℕ->St.Rates):Prop where
 k:2<=K
 l:0<=L
 overhead:Chs.overhead K<=J
 large:8*(L+2)<=J
 wide:4800*K*K<=J
 spread:2*(19*1024*6)*widthCoeff K C<=J
 scoreBound:score C<=J
 colors:162*(palSet C).card<=J
lemma fixed_eventually{K L:ℤ} (C:ℕ->St.Rates) (hK:2<=K) (hL:0<=L):
  ∃R:ℕ,∀J≥ R,Fixed J K L C:=by
 let R:=(Chs.overhead K).toNat+(8*(L+2)).toNat+(4800*K*K).toNat+
  (2*(19*1024*6)*widthCoeff K C).toNat+score C+162*(palSet C).card
 refine⟨R,?_⟩
 intro J hj
 unfold R at hj
 exact⟨hK,hL,by omega,by omega,by omega,by omega,by omega,by omega⟩
lemma stages{K L:ℤ} (C:ℕ->St.Rates) (hK:2<=K) (hL:0<=L):
  ∃R:ℕ,∀J≥ R,∀a:ℕ,8∣a->2^(J-1)<=a->a<=2^J->
   Stage J a∧Fixed J K L C:=by
 obtain⟨R,hR⟩:=fixed_eventually C hK hL
 obtain⟨S,hS⟩:=polynomial_two 100 40 (by decide)
 refine⟨R+S+10000000000000,?_⟩
 intro J hj a he ha hb
 exact⟨⟨by omega,hS J (by omega),ha,hb,he⟩,hR J (by omega)⟩
lemma depth_even(J:ℕ):depth J%2=0:=by unfold depth;omega
lemma depth_coprime(J:ℕ):(depth J+1)%3≠0:=by unfold depth;omega
namespace Stage
variable{J a:ℕ} {K L:ℤ} {C:ℕ->St.Rates}
lemma power_a(h:Stage J a) {p:ℕ} (hp:p<=100):J^p<=a:=(h.power hp).trans h.qa
lemma power_mul(h:Stage J a) {p:ℕ} (hp:p<=100):(a:ℤ)*(J:ℤ)^p<=V (depth J):=by
 have hu:(J:ℤ)^p<=a:=by exact_mod_cast h.power_a hp
 exact ltr (mlL hu (inn a))
  (by simpa only[sq] using h.big_V)
lemma even(h:Stage J a) (p:ℕ):((a:ℤ)*(J:ℤ)^p)%2=0:=by
 obtain⟨x,hx⟩:=h.multiple
 rw[hx]
 push_cast
 rw[mul_assoc]
 omega
lemma low_checks(h:Stage J a) (C:ℕ->St.Rates):
  18*Chs.checks (depth J) 1024 C (lowBudget J a C)< lowB J a C:=by
 have hs:Chs.slotCap (depth J) 1024 C=slotCoeff C*J:=by
  unfold Chs.slotCap depth slotCoeff
  ring
 have hb:lowBudget J a C=budgetCoeff C*a*J^2:=by
  unfold lowBudget capacity Low.count Low.pieces depth budgetCoeff
  ring
 have ha:=h.ap
 have hj:=h.jp
 have hj':J<=a*J^2:=by
  have h':=nmR (J^2) (show 1<=a by omega)
  nlinarith
 rw[Chs.checks,hs,hb]
 calc
  _<=18*(slotCoeff C*J*(budgetCoeff C*a*J^2+slotCoeff C*(a*J^2))):=
   nmL _ (nmL _
    (Nat.add_le_add_left (nmL _ hj') _))
  _=18*slotCoeff C*(budgetCoeff C+slotCoeff C)*a*J^3:=by ring
  _< lowB J a C:=ntR
   (ntR (Nat.lt_succ_self _) ha) (by positivity)
lemma low_score(h:Stage J a) (f:Fixed J K L C):lowB J a C<=a^2:=by
 calc
  lowB J a C=a*(score C*J^3):=by unfold lowB;ring
  _<=a*(J*J^3):=nmL _ (nmR _ f.scoreBound)
  _=a*J^4:=by ring
  _<=a^2:=by rw[sq];exact nmL _ (h.power_a (by decide))
lemma low_supply(h:Stage J a) (f:Fixed J K L C) (ht:Tpl K L C):
  Supply (depth J) K L C (lowBudget J a C) (lowW J a K C) 1024:=
 Chs.supply (by have:=h.depth_size;omega) (depth_even J) (depth_coprime J) ht
  (lowB J a C) (by exact_mod_cast h.low_checks C) le_rfl
  (h.budget f.overhead (inn _) (by exact_mod_cast h.low_score f))
end Stage
end St.Growth
namespace St.Growth.Stage
open Finset
variable{J a N:ℕ} {K L:ℤ} {C:ℕ->St.Rates}
lemma lower_pow(h:Stage J a) {p:ℕ} (hp:1<=p):(J:ℤ)<=(J:ℤ)^p:=by
 have hu:J<=J^p:=by simpa using npR h.jp hp
 exact_mod_cast hu
lemma times(h:Stage J a) (p:ℕ):(a:ℤ)<=(a:ℤ)*(J:ℤ)^p:=by
 have hj:=h.jp
 have hv:0<(J:ℤ)^p:=by positivity
 simpa using mlL (by omega:1<=(J:ℤ)^p) (inn a)
lemma low_room(h:Stage J a) (f:Fixed J K L C):
  Low.Room a (depth J) (a*J^4) ((a:ℤ)*J^5) (lowW J a K C):=by
 have hp:(Low.pieces (depth J):ℤ)=116736*J:=by
  unfold Low.pieces depth
  push_cast
  ring
 have hj:=h.large
 have ha:=h.ja
 refine⟨h.even 5,?_,?_,?_⟩
 ·rw[hp]
  have hk:=h.lower_pow (p:=5) (by decide)
  have hu:=mlL (by omega:(116738000:ℤ)<=(J:ℤ)^5)
   (inn a)
  omega
 ·rw[hp]
  have hu:=mlR f.spread
   (show 0<=(a:ℤ)*(J:ℤ)^4 by positivity)
  unfold lowW lowB
  push_cast
  unfold widthCoeff at hu
  linarith only[hu]
 ·rw[hp]
  push_cast
  linarith only[show 0<=(a:ℤ)*(J:ℤ)^5 by positivity]
lemma outer_room(h:Stage J a) (hN:N<=a*J^91):
  Outer.Room (a*J^6) N (depth J) (2*a*J^3) (maxStrips J) ((a:ℤ)*J^3) (outerW J a):=by
 have hj:=h.large
 have ha:=h.ap
 have hu:=h.lower_pow (p:=2) (by decide)
 refine⟨h.even 3,by positivity,?_,?_,?_,?_⟩
 ·unfold outerW
  linarith only[mlL (by omega:2<=(J:ℤ))
   (show 0<=(a:ℤ)*(J:ℤ)^2 by positivity)]
 ·push_cast
  linarith only[show 0<=(a:ℤ)*(J:ℤ)^3 by positivity]
 ·unfold depth
  push_cast
  linarith only[mlL (by omega:5400<=(J:ℤ)^2)
   (show 0<=(a:ℤ)*(J:ℤ)^4 by positivity)]
 ·have hb:N<=a*J^94:=ltr hN
   (nmL _ (npR h.jp (by decide)))
  have hb':(N:ℤ)<=(a:ℤ)*(J:ℤ)^94:=by exact_mod_cast hb
  unfold depth maxStrips
  push_cast
  linarith only[hb']
lemma low_limits(h:Stage J a) (f:Fixed J K L C):
  Limits (depth J) K L (3*a*J^3) (a*J^4) (lowW J a K C):=by
 have hk:=f.k
 have hs:1<=(score C:ℤ):=by unfold score;omega
 have hc:88*K<=widthCoeff K C:=by
  have hx:=mlL hs (show 0<=3200*K^2 by positivity)
  unfold widthCoeff
  nlinarith
 have ha:=h.ap
 have ht:=h.times 3
 have hm:=mlR hc (show 0<=(a:ℤ)*(J:ℤ)^3 by positivity)
 have hbase:1<=(a:ℤ)*(J:ℤ)^3:=by omega
 have hb:88*K*((a:ℤ)*(J:ℤ)^3)<=lowW J a K C:=by
  unfold lowW lowB
  push_cast
  unfold widthCoeff at hm
  linarith only[hm]
 have hx:(a:ℤ)<=lowW J a K C:=by
  have he:=mlR (show 1<=88*K by omega)
   (show 0<=(a:ℤ)*(J:ℤ)^3 by positivity)
  rw[one_mul] at he
  exact ltr ht (ltr he hb)
 have hj:=h.ja
 have hl:=f.large
 have hw:=f.wide
 refine⟨by omega,by omega,by omega,?_,?_⟩
 ·push_cast
  linarith only[hb,mlL hbase (show 0<=K by omega)]
 ·push_cast
  have:=h.power_mul (p:=4) (by decide)
  have:=V_pos (depth J)
  omega
lemma outer_limits(h:Stage J a) (f:Fixed J K L C):
  Limits (depth J) K L a (2*a*J^3) (outerW J a):=by
 have hk:=f.k
 have hw:=f.wide
 have hl:=f.large
 have ha:=h.ap
 have hj:=h.ja
 have hx:(a:ℤ)<=outerW J a:=h.times 2
 refine⟨by omega,by omega,by omega,?_,?_⟩
 ·have hb:72*K<=(J:ℤ)^2:=ltr (by nlinarith) (h.lower_pow (by decide))
  have hc:=mlL hb (inn a)
  have hd:=mlL (by omega:1<=(a:ℤ)) (show 0<=K by omega)
  unfold outerW
  linarith only[hc,hd]
 ·push_cast
  linarith only[h.power_mul (p:=3) (by decide),V_pos (depth J)]
lemma low_cut(h:Stage J a):a<=3*a*J^3:=by
 have ht:a<=a*J^3:=by exact_mod_cast h.times 3
 rw[mul_assoc]
 omega
lemma outer_cut(h:Stage J a):2*a*J^3<=a*J^6:=by
 have ht:2<=J^3:=by
  have hj:J<=J^3:=by simpa using npR h.jp (show 1<=3 by decide)
  have:=h.large
  omega
 calc
  _=a*J^3*2:=by ring
  _<=a*J^3*J^3:=nmL _ ht
  _=a*J^6:=by ring
end St.Growth.Stage
namespace St.Growth.Stage
open Finset
open Outer (weight order)
variable{J a N:ℕ} {K L:ℤ} {C:ℕ->St.Rates}
lemma qbig(h:Stage J a):3008<=q J:=by have:=h.large;have:=h.jq;omega
lemma j91(h:Stage J a):2*J^91<=q J:=by
 have hj:2<=J:=by have:=h.large;omega
 calc
  _<=J*J^91:=nmR _ hj
  _=J^92:=by ring
  _<=q J:=h.power (by decide)
lemma order_large(h:Stage J a):8*q J^3*J^91<=order (rank J):=by
 have hm:=nmL (4*q J^3) h.j91
 unfold order rank
 linarith only[hm]
lemma order_small(h:Stage J a):order (rank J)<=5*q J^4:=by
 have hq:=h.qp
 have hv:0< q J^4:=by positivity
 unfold order rank
 omega
lemma bulk(h:Stage J a) (hN:N<=a*J^91):
  2*(N/Outer.cells (rank J)*weight (rank J)*q J^3)<=a:=by
 let n:=order (rank J)
 have hn:0< n:=by unfold n order;omega
 have hw:weight (rank J)<=4*n:=by change 2*(n+1)<=4*n;omega
 have hc:2*weight (rank J)*q J^3*J^91<=Outer.cells (rank J):=by
  calc
   _<=2*(4*n)*q J^3*J^91:=nmR _
    (nmR _ (nmL _ hw))
   _=n*(8*q J^3*J^91):=by ring
   _<=n*n:=nmL n h.order_large
 have hj:=h.jp
 apply leR _ (by positivity:0< J^91)
 calc
  _=N/Outer.cells (rank J)*(2*weight (rank J)*q J^3*J^91):=by ring
  _<=N/Outer.cells (rank J)*Outer.cells (rank J):=nmL _ hc
  _<=N:=Nat.div_mul_le_self _ _
  _<=a*J^91:=hN
lemma tails(h:Stage J a):2*(q J*Outer.cells (rank J)*4*q J^3)<=a:=by
 have hc:Outer.cells (rank J)<=5*q J^4*(5*q J^4):=
  nml h.order_small h.order_small
 calc
  _<=2*(q J*(5*q J^4*(5*q J^4))*4*q J^3):=nmL _
   (nmR _ (nmR _ (nmL _ hc)))
  _=200*q J^12:=by ring
  _<=q J*q J^12:=nmR _ (by have:=h.qbig;omega)
  _=q J^13:=by ring
  _<=a:=h.to_a (by decide)
lemma jobs(h:Stage J a) (hN:N<=a*J^91):outerCount J N*q J^3<=a:=by
 rw[outerCount,Outer.count,Nat.add_mul]
 have:=h.bulk hN
 have:=h.tails
 omega
lemma frame(h:Stage J a) {D:ℕ} (hd:D<=q J):
  24*((D:ℤ)*order (rank J)*order (rank J)*order (rank J))+8<=(a:ℤ)*(J:ℤ)^3:=by
 have hu:=nml (nml (nml hd h.order_small)
  h.order_small) h.order_small
 have hq:=h.qp
 have hj:=h.jp
 have hp:0< q J^13:=by positivity
 have hb:24*(D*order (rank J)*order (rank J)*order (rank J))+8<=a*J^3:=by
  calc
   _<=24*(q J*(5*q J^4)*(5*q J^4)*(5*q J^4))+8:=
    Nat.add_le_add_right (nmL _ hu) _
   _=3000*q J^13+8:=by ring
   _<=3008*q J^13:=by omega
   _<=q J*q J^13:=nmR _ h.qbig
   _=q J^14:=by ring
   _<=a:=h.to_a (by decide)
   _<=a*J^3:=by
    have ht:0< J^3:=by positivity
    simpa using nmL a (show 1<=J^3 by omega)
 exact_mod_cast hb
lemma table(h:Stage J a) (f:Fixed J K L C):27*maxStrips J*depth J*(palSet C).card<=q J:=by
 calc
  _=J^91*(162*(palSet C).card):=by unfold maxStrips depth;ring
  _<=J^91*J:=nmL _ f.colors
  _=J^92:=by ring
  _<=q J:=h.power (by decide)
lemma outer_checks(h:Stage J a) (f:Fixed J K L C) (hN:N<=a*J^91):
  18*Chs.checks (depth J) (maxStrips J) C (outerBudget J N C)< a:=by
 have hv:Chs.slotCap (depth J) (maxStrips J) C<=q J:=
  ltr (nmR _ (nmR _
   (nmR _ (show 3<=27 by decide)))) (h.table f)
 have hb:outerBudget J N C<=outerCount J N*q J:=
  nmL _ (h.table f)
 have he:(outerCount J N+1)*q J^3<=2*a:=by
  rw[Nat.add_mul,one_mul]
  have:=h.jobs hN
  have:=h.to_a (p:=3) (by decide)
  omega
 calc
  _<=18*(q J*(outerCount J N*q J+q J)):=
   nmL _ (nml hv (Nat.add_le_add hb hv))
  _=18*(outerCount J N+1)*q J^2:=by ring
  _< a:=by
   apply lt_of_mul_lt_mul_right _ (Nat.zero_le (q J))
   calc
    _=18*((outerCount J N+1)*q J^3):=by ring
    _<=18*(2*a):=nmL _ he
    _=a*36:=by ring
    _< a*q J:=ntL (by have:=h.qbig;omega) h.ap
lemma outer_supply(h:Stage J a) (f:Fixed J K L C) (ht:Tpl K L C) (hN:N<=a*J^91):
  Supply (depth J) K L C (outerBudget J N C) (outerW J a) (maxStrips J):=by
 have hw:3200*K^2<=(J:ℤ)^2:=by
  have hj:1<=(J:ℤ):=by have:=h.jp;omega
  nlinarith[snn K,f.wide]
 have ha:1<=(a:ℤ):=by have:=h.ap;omega
 apply Chs.supply (by have:=h.depth_size;omega)
  (depth_even J) (depth_coprime J) ht (a:ℤ)
 ·exact_mod_cast h.outer_checks f hN
 ·rw[mul_comm]
  exact mlL hw (by omega)
 ·exact h.budget f.overhead (by omega) (by nlinarith)
end St.Growth.Stage
namespace St
open Finset
lemma progression_nat{P:ℤ} {V:Zs} (hp:0< P)
  (h:Pe.AP P V) (hn:∀z∈V,0<=z):
  ∃a len:ℕ,V.image Int.toNat=AP a P.toNat len:=by
 by_cases hv:V.Nonempty
 ·let l:=V.min' hv
  let u:=V.max' hv
  have hl:l∈V:=min'_mem _ _
  have hu:u∈V:=max'_mem _ _
  have h0:=hn l hl
  have hb(z) (hz:z∈V):l<=z∧z<=u:=⟨min'_le V _ hz,le_max' V _ hz⟩
  obtain⟨n,he⟩:=h.residue l hl u hu
  have hn':0<=n:=by
   have hw:=(hb l hl).2
   by_contra hh
   have:=mul_neg_of_pos_of_neg hp (lt_of_not_ge hh)
   omega
  refine⟨l.toNat,n.toNat+1,?_⟩
  ext k
  rw[mIm,mem_AP]
  constructor
  ·rintro⟨x,hx,rfl⟩
   obtain⟨z,hz⟩:=h.residue l hl x hx
   have hb':=hb x hx
   have hz0:0<=z:=by
    by_contra hh
    have:=mul_neg_of_pos_of_neg hp (lt_of_not_ge hh)
    omega
   have hz':z<=n:=leL (by omega) hp
   have hx':((l.toNat+P.toNat*z.toNat:ℕ):ℤ)=x:=by
    push_cast
    rw[itn h0,itn hp.le,itn hz0]
    omega
   exact⟨z.toNat,by omega,by omega⟩
  ·rintro⟨j,hj,rfl⟩
   have hm:=mlL (by omega:(j:ℤ)<=n) hp.le
   have hq:=mnn hp.le (inn j)
   have hx:l+P*j∈V:=h.solid l hl u hu _ (by omega) (by omega) ⟨j,by ring⟩
   have hx':((l.toNat+P.toNat*j:ℕ):ℤ)=l+P*j:=by
    push_cast
    rw[itn h0,itn hp.le]
   exact⟨_,hx,by omega⟩
 ·exact⟨0,0,by simp[nEm.mp hv,AP]⟩
lemma runs_of_cover{P:ℤ} {S:Zs} {F:Fs (Zs)}
  (hp:0< P) (h:Pe.DisjointCover P S F) (hn:∀z∈S,0<=z):
  ∃a len:Zs->ℕ,Runs F a (fun _=>P.toNat) len (S.image Int.toNat) P.toNat:=by
 classical
 have hsub(V) (hv:V∈F) (z) (hz:z∈V):z∈S:=by
  rw[←h.exactUnion]
  exact mBU.mpr ⟨V,hv,hz⟩
 have hex(V:Zs):
   ∃a len:ℕ,V∈F->V.image Int.toNat=AP a P.toNat len:=by
  by_cases hv:V∈F
  ·obtain⟨a,len,he⟩:=progression_nat hp (h.progressions V hv)
    (fun z hz=>hn z (hsub V hv z hz))
   exact⟨a,len,fun _=>he⟩
  ·exact⟨0,0,by simp[hv]⟩
 choose a len hs using hex
 refine⟨a,len,⟨?_,?_,fun _ _=>⟨by omega,le_rfl⟩⟩⟩
 ·ext k
  rw[mBU,mIm]
  constructor
  ·rintro⟨V,hv,hk⟩
   rw[←hs V hv] at hk
   obtain⟨z,hz,hk⟩:=mIm.mp hk
   exact⟨z,hsub V hv z hz,hk⟩
  ·rintro⟨z,hz,hk⟩
   rw[←h.exactUnion] at hz
   obtain⟨V,hv,hz⟩:=mBU.mp hz
   exact⟨V,hv,(hs V hv) ▸ mIm.mpr ⟨z,hz,hk⟩⟩
 ·intro U hu V hv ne
  change Disjoint (AP (a U) P.toNat (len U)) (AP (a V) P.toNat (len V))
  rw[←hs U hu,←hs V hv]
  apply dsL.mpr
  intro k hk hk'
  obtain⟨x,hx,hx'⟩:=mIm.mp hk
  obtain⟨y,hy,hy'⟩:=mIm.mp hk'
  have h1:=hn x (hsub U hu x hx)
  have h2:=hn y (hsub V hv y hy)
  have eq:x=y:=by omega
  exact dsL.mp (h.disjoint U hu V hv ne) hx (eq.symm ▸ hy)
end St

-- Join the low and high constructions with sparse auxiliary labels.
namespace St
open Finset
open Asm (Can Lbl)
open Growth (Stage Fixed q depth rank)
structure Ends(J a N:ℕ):Prop where
 stage:Stage J a
 low:∃H:Lbl,Can a (Icc 1 a∪H)∧Aux (3*a*J^3) (a*J^4) H
 outer:∀{ι:Type} {I:Fs ι} {x d len:ι->ℕ} {E:Lbl} {D:ℕ},
  Runs I x d len E D->D<=q J->I.card<=q J->E⊆Icc (a*J^6+1) N->
   ∃H:Lbl,Can 0 (E∪H)∧Aux a (2*a*J^3) H
lemma Ends.periodic{J a N:ℕ} (h:Ends J a N)
  {P:ℤ} {S:Zs} {F:Fs (Zs)}
  (hp:0< P) (hcov:Pe.DisjointCover P S F) (hd:P.toNat<=q J)
  (hf:F.card<=q J) (hs:∀z∈S,((a*J^6:ℕ):ℤ)< z∧z<=(N:ℤ)):
  ∃H:Lbl,Can 0 (S.image Int.toNat∪H)∧Aux a (2*a*J^3) H:=by
 obtain⟨x,len,runs⟩:=runs_of_cover hp hcov (fun z hz=>by have:=hs z hz;omega)
 apply h.outer runs hd hf
 intro k hk
 obtain⟨z,hz,rfl⟩:=mIm.mp hk
 have:=hs z hz
 exact mIc.mpr (by omega)
lemma build_ends{J a N:ℕ} {K L:ℤ} {C:ℕ->St.Rates}
  (ht:Tpl K L C) (h:Stage J a) (f:Fixed J K L C) (hN:N<=a*J^91):
  Ends J a N:=by
 refine⟨h,?_,?_⟩
 ·exact low_interval h.depth_size (Growth.depth_even J) ht f.l f.k h.low_cut
   (h.low_limits f) (h.low_room f) (h.low_supply f ht) le_rfl
 ·intro ι I x d len E D runs hd hi hs
  exact outer_interval (r:=rank J) (num:=q J) h.depth_size (Growth.depth_even J)
   ht f.l f.k h.outer_cut (h.outer_limits f) (h.outer_room hN)
   (h.outer_supply f ht hN) le_rfl (h.frame hd) runs hi hs
lemma ends:
  ∃R:ℕ,∀J≥ R,∀a N:ℕ,8∣a->2^(J-1)<=a->a<=2^J->
   N<=a*J^91->Ends J a N:=by
 obtain⟨C,ht⟩:=Ch.compact
 obtain⟨R,hR⟩:=Growth.stages C (by decide:(2:ℤ)<=2^31)
  (by decide:(0:ℤ)<=16*(2^31)*(2^31)+1)
 refine⟨R,?_⟩
 intro J hj a N he ha hb hc
 obtain⟨h,f⟩:=hR J hj a he ha hb
 exact build_ends ht h f hc
end St
namespace St
open Finset
open Asm (Can Lbl Sparse)
open Growth (q)
lemma Aux.sparse{a b:ℕ} {A:Lbl} (h:Aux a b A):
  Sparse (Ioc a b \ A):=by
 intro k hk l hl hkl
 have h1:=(mem_Ioc.mp (mSd.mp hk).1).1
 have h2:=(mem_Ioc.mp (mSd.mp hl).1).2
 have sub:Icc k (k+100) \ (Ioc a b \ A)⊆A∩Icc k (k+100):=by
  intro i hi
  obtain⟨ht,hn⟩:=mSd.mp hi
  have hv:=mIc.mp ht
  have hm:i∈Ioc a b:=mem_Ioc.mpr (by omega)
  exact mem_inter.mpr ⟨by by_contra he;exact hn (mSd.mpr ⟨hm,he⟩),ht⟩
 exact ltr (cLc sub) (ltr (h.2 k) (by decide))
lemma Aux.join{lo hi t u v:ℕ} {A B:Lbl}
  (ha:Aux t u A) (hb:Aux lo v B) (hl:lo<=t) (hu:u<=hi)
  (hv:v<=hi) (hg:v+100<=t):Disjoint A B∧Aux lo hi (A∪B):=by
 refine⟨?_,?_,?_⟩
 ·apply dsL.mpr
  intro k hk hk'
  have:=ha.1 k hk
  have:=hb.1 k hk'
  omega
 ·intro k hk
  rcases mUn.mp hk with hk | hk
  ·have:=ha.1 k hk
   omega
  ·have:=hb.1 k hk
   omega
 ·intro x
  by_cases hx:x+100<=t
  ·apply ltr _ (hb.2 x)
   apply cLc
   intro k hk
   obtain⟨hk,hk'⟩:=mem_inter.mp hk
   have:=mIc.mp hk'
   rcases mUn.mp hk with hk | hk
   ·have:=ha.1 k hk
    omega
   ·exact mem_inter.mpr ⟨hk,hk'⟩
  ·apply ltr _ (ha.2 x)
   apply cLc
   intro k hk
   obtain⟨hk,hk'⟩:=mem_inter.mp hk
   have:=mIc.mp hk'
   rcases mUn.mp hk with hk | hk
   ·exact mem_inter.mpr ⟨hk,hk'⟩
   ·have:=hb.1 k hk
    omega
namespace Ends
variable{J a N:ℕ}
lemma join(h:Ends J a N) {E:Lbl} (hE:E⊆Icc (a*J^6+1) N)
  (p:∃H:Lbl,Can 0 (E∪H)∧Aux a (2*a*J^3) H):
  ∃B:Lbl,Can a (Icc 1 a∪E∪B)∧Aux a (a*J^6) B∧
   Sparse (Ioc a (a*J^6) \ B):=by
 obtain⟨A,pA,ha⟩:=h.low
 obtain⟨B,pB,hb⟩:=p
 have ht:=h.stage.low_cut
 have hu:a*J^4<=a*J^6:=nmL _ (npR h.stage.jp (by decide))
 have hv:=h.stage.outer_cut
 have hw:a<=a*J^6:=by exact_mod_cast h.stage.times 6
 have hg:2*a*J^3+100<=3*a*J^3:=by
  have h1:=h.stage.large
  have h2:=h.stage.ja
  have h3:a<=a*J^3:=by exact_mod_cast h.stage.times 3
  rw[mul_assoc,mul_assoc]
  omega
 obtain⟨d,haux⟩:=ha.join hb ht hu hv hg
 have sep:Disjoint (Icc 1 a∪A) (E∪B):=by
  apply dsL.mpr
  intro k hk hk'
  rcases mUn.mp hk with hk|hk<;>rcases mUn.mp hk' with hk'|hk'
  ·have:=mIc.mp hk
   have:=mIc.mp (hE hk')
   omega
  ·have:=mIc.mp hk
   have:=hb.1 k hk'
   omega
  ·have:=ha.1 k hk
   have:=mIc.mp (hE hk')
   omega
  ·exact dsL.mp d hk hk'
 have he:(Icc 1 a∪A)∪(E∪B)=Icc 1 a∪E∪(A∪B):=by
  rw[union_assoc,union_assoc,union_left_comm A E B]
 have hj:=pA.join pB sep
 rw[he] at hj
 exact⟨A∪B,hj,haux,haux.sparse⟩
lemma full_periodic(h:Ends J a N) {P:ℤ} {S:Zs} {F:Fs (Zs)}
  (hp:0< P) (hcov:Pe.DisjointCover P S F) (hd:P.toNat<=q J)
  (hf:F.card<=q J) (hs:∀z∈S,((a*J^6:ℕ):ℤ)< z∧z<=(N:ℤ)):
  ∃B:Lbl,Can a (Icc 1 a∪S.image Int.toNat∪B)∧Aux a (a*J^6) B∧
   Sparse (Ioc a (a*J^6) \ B):=by
 apply h.join _ (h.periodic hp hcov hd hf hs)
 intro k hk
 obtain⟨z,hz,rfl⟩:=mIm.mp hk
 have:=hs z hz
 exact mIc.mpr (by omega)
end Ends
end St

-- Take a=2^j and N=a*j^48. The first a labels give at least a boards.
namespace Oblong25
open Asm Finset Pe Sy
open Gd (Slab)
open St (Ends)
lemma combine{a s N:ℕ} {J:Kind->Ns} {U:Kind->ℕ->Slab}
  {I:Fs LId} {w:LId->Win} {η:ℤ}
  (inventory:∀p∈kinds,Inventory p (J p) (U p))
  (size:a*s^48<=N) (ends:Ends s a N)
  (B:Bands a (a*s^6) η I w) (solution:Solved s a N I w Prod.fst J U)
  (residue:N%4≠1):Can a (Icc 1 N):=by
 have hs:=ends.stage.jp
 have ab:a<=a*s^6:=Nat.le_mul_of_pos_right _ (by positivity)
 have bn:a*s^6<=N:=
  ltr (nmL _ (npR hs (by decide:6<=48))) size
 obtain⟨r,g,flow,Q,F,pos,cover,step,count⟩:=solution
 obtain⟨X,ready,aux,sparse⟩:=ends.full_periodic pos cover step count
  (fun _ hz=>rest_bounds hz)
 rw[rest_cast] at ready
 have sub:X⊆Ioc a (a*s^6):=by
  intro k hk
  have:=aux.1 k hk
  exact mem_Ioc.mpr (by omega)
 exact recover ends.stage.ap ab bn le_rfl inventory B flow ready sub sparse residue
lemma capacity:
  ∃R:ℕ,∀s≥ R,∀a N:ℕ,Ends s a N->a*s^48<=N->
   N%4≠1->Can a (Icc 1 N):=by
 obtain⟨J,U,_,tables⟩:=Sy.fixed
 have ready:∀p∈kinds,Inventory p (J p) (U p):=fun p hp=>(tables p hp).1
 obtain⟨R,run⟩:=Sy.system ready
 refine⟨R,?_⟩
 intro s hs a N ends big ok
 obtain⟨η,I,w,B,route⟩:=run s hs a N ends.stage big
 exact combine ready big ends B route ok
lemma affirmative:
  ∃N:ℕ,∃P:Fs (Ns),2<=P.card∧
   (∀A∈P,A⊆Icc 1 N∧tiles A)∧
   (∀k∈Icc 1 N,∃! A,A∈P∧k∈A):=by
 obtain⟨r,run⟩:=capacity
 obtain⟨s,hs⟩:=St.ends
 let j:=r+s+3
 have j3:3<=j:=by unfold j;omega
 have d:8∣(2:ℕ)^j:=pow_dvd_pow 2 j3
 have b:=hs j (by unfold j;omega) _ (2^j*j^48) d
  (npR (by decide) (by omega)) le_rfl
  (nmL _ (npR (by omega) (by decide)))
 have v:4∣2^j*j^48:=dvd_mul_of_dvd_left (dvd_trans (by decide) d) _
 obtain⟨P,h,t⟩:=run j (by unfold j;omega) _ _ b le_rfl
  (by rw[Nat.mod_eq_zero_of_dvd v];decide)
 exact⟨_,P,(ltr (by omega:2<=j) b.stage.ja).trans h,
  fun A ha=>⟨t.sub ha,(t.1 A ha).2⟩,t.exactly⟩
end Oblong25
end
theorem OMA.solution : type_of% @OMA.S_mo_314229.main := by
  exact Oblong25.affirmative
