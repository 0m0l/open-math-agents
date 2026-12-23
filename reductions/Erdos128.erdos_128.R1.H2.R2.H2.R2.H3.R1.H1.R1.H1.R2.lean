import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1
import Mathlib

/-!
# Pair-covering five-colourings force density above 2/19

This reduction proves that *any* properly five-coloured graph in which two
colour classes cover at least half the vertices admits a sparse floor-half
when 19e ≤ 2n². No triangle, minimum-degree or equitable-colouring condition
is needed for that theorem. The exact rational certificate distributes
whole-class plus single-pivot profiles across the five possible heavy-pair
chambers, with affine nonnegative weights. In each chamber the ten pair
inclusions are at most 19/100 of the total policy weight. The actual vertex
set is obtained from the merged, zero-loss fractional rounding lemma.

The two remaining hypotheses ask for the original parent on the genuinely
smaller density window 2n² < 19e and 9e ≤ n², separated by whether an
independent set reaches one third of the vertex set. This does not resolve the
whole parent or the unrestricted Erdős problem.

Credit: @bigdegenenergy for the merged pair-covering parent #287762, the
earlier 51/500 bound on a heavy-edge descendant, and the fractional rounding
lemma of #260573. This new 19/100 certificate and formalization are by
@damred. No claim of priority for the general sparse-half problem.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H1_R2
open Finset SimpleGraph
namespace FiveColourArithmetic
open Finset
theorem controls {I:Type} [Fintype I] (x:I→ℚ)(h:I→I→ℚ)(hx:∀i,0≤x i)
  (hb:∀i j,h i j+h j i≤0) : (∑i,∑j,x i*x j*h i j)≤0:=by
  have v: (∑i,∑j,x i*x j*h j i)=∑i,∑j,x i*x j*h i j:=by
    rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  have e: (∑i,∑j,x i*x j*(h i j+h j i)) =
    (∑i,∑j,x i*x j*h i j)+(∑i,∑j,x i*x j*h j i):=by simp_rw[mul_add,sum_add_distrib]
  have z:(∑i,∑j,x i*x j*(h i j+h j i))≤0:=by
    apply sum_nonpos;intro i _;apply sum_nonpos;intro j _;exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hx i) (hx j)) (hb i j)
  rw[e,v]at z;linarith
end FiveColourArithmetic

namespace HvyMixture
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (fractional_sparse_half_half)
theorem sparse {T C V:Type}[Fintype T][Fintype V][DecidableEq V]
 (G:SimpleGraph V)[DecidableRel G.Adj](color:V→C)(proper:∀u v,G.Adj u v→color u≠color v)
 (w:T→ℚ)(x:T→C→ℚ)(nw:∀t,0≤w t)(nonzero:0<∑t,w t)
 (box:∀t c,0≤x t c ∧ x t c≤1)
 (mass:∀t,0<w t→(Fintype.card V:ℚ)/2≤∑v,x t (color v))
 (pairs:∀i j,i≠j→(100/19:ℚ)*(∑t,w t*(x t i*x t j))≤∑t,w t)
 (size:19*G.edgeSet.ncard≤2*Fintype.card V^2):
 ∃ S:Set V,2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤Fintype.card V^2:=by
 classical
 let q (t:T):ℚ:=∑u:V,∑v:V,if G.Adj u v then x t (color u)*x t (color v) else 0
 let W:=∑t,w t
 have census : (∑u:V,∑v:V,if G.Adj u v then (1:ℚ) else 0)=2*(G.edgeSet.ncard:ℚ):=by
   have per (u:V):(∑v:V,if G.Adj u v then (1:ℚ) else 0)=(G.degree u:ℚ):=by
     rw[←sum_filter];simp only[sum_const,nsmul_eq_mul,mul_one]
     rw[←SimpleGraph.neighborFinset_eq_filter,SimpleGraph.card_neighborFinset_eq_degree]
   simp_rw[per];rw[←Nat.cast_sum,←G.coe_edgeFinset,Set.ncard_coe_finset]
   exact_mod_cast G.sum_degrees_eq_twice_card_edges
 have swap:(∑t,w t*q t)=
    ∑u:V,∑v:V,∑t,if G.Adj u v then w t*(x t (color u)*x t (color v))else 0:=by
   have a (t:T)(u v:V):w t*(if G.Adj u v then x t (color u)*x t (color v) else 0)=
       (if G.Adj u v then w t*(x t (color u)*x t (color v)) else 0):=by by_cases h:G.Adj u v <;> simp[h]
   simp only[q,mul_sum];simp_rw[a];rw[sum_comm];apply sum_congr rfl;intro u _;rw[sum_comm]
 have low : (100/19:ℚ)*(∑t,w t*q t)≤W*(2*(G.edgeSet.ncard:ℚ)):=by
   rw[swap,←census,mul_sum,mul_sum];apply sum_le_sum;intro u _
   rw[mul_sum,mul_sum];apply sum_le_sum;intro v _
   by_cases e:G.Adj u v
   · simpa only[e,if_true,mul_one,W] using pairs (color u) (color v) (proper u v e)
   · simp[e]
 have qsize : 19*(G.edgeSet.ncard:ℚ)≤2*(Fintype.card V:ℚ)^2:=by exact_mod_cast size
 have hsum : (∑t,w t*(25*q t))≤∑t,w t*(Fintype.card V:ℚ)^2:=by
   rw[←sum_mul]
   have num:(∑t,w t*(25*q t))=25*(∑t,w t*q t):=by
     rw[mul_sum];apply sum_congr rfl;intro t _;ring
   rw[num];have hW:0≤W:=nonzero.le
   nlinarith only[low,mul_nonneg hW (sub_nonneg.mpr qsize)]
 have alive:∃t,0<w t:=by by_contra! h;simp_rw[show ∀ t,w t=0 from fun t=>le_antisymm (h t) (nw t)]at nonzero;simp at nonzero
 by_contra neg
 obtain ⟨t,ht⟩:=alive
 have fail (i:T)(good:0<w i):(Fintype.card V:ℚ)^2<25*q i:=by
   apply lt_of_not_ge;intro budget
   exact neg (fractional_sparse_half_half G (fun v=>x i (color v)) (fun v=>box i (color v)) (mass i good) budget)
 have strict : (∑i,w i*(Fintype.card V:ℚ)^2)<∑i,w i*(25*q i):=by
   apply sum_lt_sum
   · intro i _;by_cases z:w i=0
     · simp[z]
     · exact mul_le_mul_of_nonneg_left (fail i (lt_of_le_of_ne (nw i) (Ne.symm z))).le (nw i)
   · exact ⟨t,mem_univ _,mul_lt_mul_of_pos_left (fail t ht) ht⟩
 exact (not_lt_of_ge hsum) strict
end HvyMixture

namespace HvyParts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem pol_kernel {C:Type} (A:Finset C)(k:C)(p:C→ℚ)
 (lo:0≤1/2-∑j∈A,p j)(up:1/2-∑j∈A,p j≤p k):p k*((1/2-∑j∈A,p j)/p k)=1/2-∑j∈A,p j:=by
 by_cases z:p k=0
 · have :1/2-∑j∈A,p j=0:=le_antisymm (up.trans z.le) lo
   rw[z,this];simp
 · field_simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem pol_box :
 let pol_profile {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(i:C):ℚ:=
  if i∈A then 1 else if i=k then (1/2-∑j∈A,p j)/p k else 0
 ∀ {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)
  (lo:0≤1/2-∑j∈A,p j)(up:1/2-∑j∈A,p j≤p k)(i:C), 0≤pol_profile A k p i ∧ pol_profile A k p i≤1:=by
 intro pol_profile
 have aux {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)
  (lo:0≤1/2-∑j∈A,p j)(up:1/2-∑j∈A,p j≤p k)(i:C) : 0≤pol_profile A k p i ∧ pol_profile A k p i≤1 := by
  unfold pol_profile;split_ifs
  · norm_num
  · refine ⟨div_nonneg lo (lo.trans up),?_⟩
    by_cases z:p k=0
    · simp[z]
    · exact (div_le_one (lt_of_le_of_ne (lo.trans up) (Ne.symm z))).mpr up
  · norm_num
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem pol_mass :
 let pol_profile {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(i:C):ℚ:=
  if i∈A then 1 else if i=k then (1/2-∑j∈A,p j)/p k else 0
 ∀ {C:Type} [Fintype C] [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(hk:k∉A)
  (lo:0≤1/2-∑j∈A,p j)(up:1/2-∑j∈A,p j≤p k), ∑i,p i*pol_profile A k p i=1/2:=by
 intro pol_profile
 have aux {C:Type} [Fintype C] [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(hk:k∉A)
  (lo:0≤1/2-∑j∈A,p j)(up:1/2-∑j∈A,p j≤p k) : ∑i,p i*pol_profile A k p i=1/2 := by
  have term (i:C):p i*pol_profile A k p i=(if i∈A then p i else 0)+(if i=k then 1/2-∑j∈A,p j else 0):=by
    by_cases a:i∈A
    · have h:i≠k:=fun e=>hk (e▸a)
      simp[pol_profile,a,h]
    · by_cases eq:i=k
      · subst i;simpa[pol_profile,hk] using pol_kernel A k p lo up
      · simp[pol_profile,a,eq]
  simp_rw[term];rw[sum_add_distrib,←sum_filter];simp
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem pol_joint :
 let pol_profile {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(i:C):ℚ:=
  if i∈A then 1 else if i=k then (1/2-∑j∈A,p j)/p k else 0
 ∀ {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(hk:k∉A)
  (lo:0≤1/2-∑j∈A,p j)(up:1/2-∑j∈A,p j≤p k)(i j:C)(ij:i≠j), p k*(pol_profile A k p i*pol_profile A k p j)=
     (if i∈A ∧ j∈A then p k else if (i∈A ∧ j=k)∨(j∈A ∧ i=k) then 1/2-∑l∈A,p l else 0):=by
 intro pol_profile
 have aux {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(hk:k∉A)
  (lo:0≤1/2-∑j∈A,p j)(up:1/2-∑j∈A,p j≤p k)(i j:C)(ij:i≠j) : p k*(pol_profile A k p i*pol_profile A k p j)=
     (if i∈A ∧ j∈A then p k else if (i∈A ∧ j=k)∨(j∈A ∧ i=k) then 1/2-∑l∈A,p l else 0) := by
  have cc:=pol_kernel A k p lo up
  by_cases a:i∈A <;> by_cases b:j∈A <;> by_cases x:i=k <;> by_cases y:j=k <;> simp_all [pol_profile]
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem bilin {I U:Type}[Fintype I][Fintype U](a:I→ℚ) (M N:I→U→ℚ):
 (∑u,(∑i,a i*M i u)*(∑j,a j*N j u))=∑i,∑j,a i*a j*(∑u,M i u*N j u):=by
 have ass (u:U) (i j:I):(a i*M i u)*(a j*N j u)=a i*a j*(M i u*N j u):=by ring
 simp_rw[sum_mul,mul_sum,ass];rw[sum_comm];apply sum_congr rfl;intro i _;rw[sum_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem rem_lin :
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 ∀ {I C:Type}[Fintype I](a:I→ℚ) (ha:∑i,a i=1) (V:I→C→ℚ) (A:Finset C), rem A (fun c=>∑j,a j*V j c)=∑j,a j*rem A (V j):=by
 intro rem
 have aux {I C:Type}[Fintype I](a:I→ℚ) (ha:∑i,a i=1) (V:I→C→ℚ) (A:Finset C) : rem A (fun c=>∑j,a j*V j c)=∑j,a j*rem A (V j) := by
  simp only[rem,mul_sub,sum_sub_distrib];rw[←sum_mul,ha,one_mul];congr 1
  simp only[mul_sum];rw[sum_comm]
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem interp :
 let pol_profile {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(i:C):ℚ:=
  if i∈A then 1 else if i=k then (1/2-∑j∈A,p j)/p k else 0
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→(100/19:ℚ)*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 let ec {C:Type}[DecidableEq C](A:Finset C) (k:C) (p:C→ℚ) (c d:C):ℚ:=
  if c∈A ∧ d∈A then p k else if (c∈A ∧ d=k)∨(d∈A ∧ c=k) then rem A p else 0
 ∀ {I U C:Type}[Fintype I][Fintype U][Fintype C][DecidableEq C]
  (a:I→ℚ) (ha:∀i,0≤a i) (one:∑i,a i=1) (V:I→C→ℚ) (vnon:∀i c,0≤V i c)
  (A:U→Finset C) (k:U→C) (away:∀u,k u∉A u) (R:I→U→ℚ) (rnon:∀i u,0≤R i u)
  (bot:∀u j,0≤rem (A u) (V j)) (top:∀u j,rem (A u) (V j)≤V j (k u))
  (diag:∀i,0<∑u,R i u*V i (k u))
  (bound:∀i j c d,c≠d→
   (100/19:ℚ)*((∑u,R i u*ec (A u) (k u) (V j) c d)+(∑u,R j u*ec (A u) (k u) (V i) c d))
   ≤(∑u,R i u*V j (k u))+(∑u,R j u*V i (k u))), Admits (fun c=>∑j,a j*V j c):=by
 intro pol_profile Good Admits rem ec
 have aux {I U C:Type}[Fintype I][Fintype U][Fintype C][DecidableEq C]
  (a:I→ℚ) (ha:∀i,0≤a i) (one:∑i,a i=1) (V:I→C→ℚ) (vnon:∀i c,0≤V i c)
  (A:U→Finset C) (k:U→C) (away:∀u,k u∉A u) (R:I→U→ℚ) (rnon:∀i u,0≤R i u)
  (bot:∀u j,0≤rem (A u) (V j)) (top:∀u j,rem (A u) (V j)≤V j (k u))
  (diag:∀i,0<∑u,R i u*V i (k u))
  (bound:∀i j c d,c≠d→
   (100/19:ℚ)*((∑u,R i u*ec (A u) (k u) (V j) c d)+(∑u,R j u*ec (A u) (k u) (V i) c d))
   ≤(∑u,R i u*V j (k u))+(∑u,R j u*V i (k u))) : Admits (fun c=>∑j,a j*V j c) := by
  let p (c:C):ℚ:=∑j,a j*V j c
  let r (u:U):ℚ:=∑j,a j*R j u
  let w (u:U):ℚ:=r u*p (k u)
  let x (u:U):C→ℚ:=pol_profile (A u) (k u) p
  have nonp(c:C):0≤p c:=sum_nonneg fun i _=>mul_nonneg (ha i) (vnon i c)
  have nonr(u:U):0≤r u:=sum_nonneg fun i _=>mul_nonneg (ha i) (rnon i u)
  have L(u:U):rem (A u) p=∑j,a j*rem (A u) (V j):=rem_lin a one V (A u)
  have lo(u:U):0≤rem (A u) p:=by rw[L];exact sum_nonneg fun i _=>mul_nonneg (ha i) (bot u i)
  have up(u:U):rem (A u) p≤p (k u):=by rw[L];exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (top u i) (ha i)
  have W:(∑u,w u)=∑i,∑j,a i*a j*(∑u,R i u*V j (k u)):=bilin a R (fun j u=>V j (k u))
  have part:∃i,0<a i:=by by_contra! h;simp_rw[show ∀i,a i=0 from fun i=>le_antisymm (h i) (ha i)]at one;simp at one
  obtain ⟨t,ht⟩:=part
  have nn(i j:I):0≤a i*a j*(∑u,R i u*V j (k u)):=mul_nonneg (mul_nonneg (ha i) (ha j)) (sum_nonneg fun u _=>mul_nonneg (rnon i u) (vnon j (k u)))
  refine ⟨U,(inferInstance : Fintype U),w,x,?_⟩
  change Good p w x
  refine ⟨(fun u=>mul_nonneg (nonr u) (nonp (k u))),?_,?_,?_,?_⟩
  · rw[W];apply sum_pos' (fun i _=>sum_nonneg (fun j _=>nn i j))
    exact ⟨t,mem_univ _,sum_pos' (fun j _=>nn t j) ⟨t,mem_univ _,mul_pos (mul_pos ht ht) (diag t)⟩⟩
  · intro u c;exact pol_box (A u) (k u) p (lo u) (up u) c
  · intro u _;exact (pol_mass (A u) (k u) p (away u) (lo u) (up u)).ge
  · intro c d hcd
    have eclin(u:U):ec (A u) (k u) p c d=∑j,a j*ec (A u) (k u) (V j) c d:=by
      unfold ec;split_ifs
      · rfl
      · exact L u
      · simp
    have e(u:U):w u*(x u c*x u d)=r u*(∑j,a j*ec (A u) (k u) (V j) c d):=by
      rw[←eclin];unfold w;rw[mul_assoc]
      congr 1;exact pol_joint (A u) (k u) p (away u) (lo u) (up u) c d hcd
    let P (i j:I):ℚ:=∑u,R i u*ec (A u) (k u) (V j) c d
    let D (i j:I):ℚ:=∑u,R i u*V j (k u)
    have fl:(∑u,w u*(x u c*x u d))=∑i,∑j,a i*a j*P i j:=by
      simp_rw[e];exact bilin a R (fun j u=>ec (A u) (k u) (V j) c d)
    have ctrl:=FiveColourArithmetic.controls a (fun i j=>(100/19:ℚ)*P i j-D i j) ha (fun i j=>by
      have b:(100/19:ℚ)*(P i j+P j i)≤D i j+D j i:=bound i j c d hcd;linarith only[b])
    have dist(i j:I):a i*a j*((100/19:ℚ)*P i j-D i j)=(100/19:ℚ)*(a i*a j*P i j)-a i*a j*D i j:=by ring
    simp_rw[dist,sum_sub_distrib,←mul_sum]at ctrl;rw[fl,W]
    exact sub_nonpos.mp ctrl
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem fixed :
 let pol_profile {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(i:C):ℚ:=
  if i∈A then 1 else if i=k then (1/2-∑j∈A,p j)/p k else 0
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→(100/19:ℚ)*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 let ec {C:Type}[DecidableEq C](A:Finset C) (k:C) (p:C→ℚ) (c d:C):ℚ:=
  if c∈A ∧ d∈A then p k else if (c∈A ∧ d=k)∨(d∈A ∧ c=k) then rem A p else 0
 ∀ {U C:Type}[Fintype U][Fintype C][DecidableEq C]
  (p:C→ℚ)(pn:∀c,0≤p c)(A:U→Finset C)(k:U→C)(away:∀u,k u∉A u)
  (r:U→ℚ)(rn:∀u,0≤r u)(lo:∀u,0≤rem (A u) p)(up:∀u,rem (A u) p≤p (k u))
  (pos:0<∑u,r u*p (k u))(pc:∀c d,c≠d→(100/19:ℚ)*(∑u,r u*ec (A u) (k u) p c d)≤∑u,r u*p (k u)), Admits p:=by
 intro pol_profile Good Admits rem ec
 have aux {U C:Type}[Fintype U][Fintype C][DecidableEq C]
  (p:C→ℚ)(pn:∀c,0≤p c)(A:U→Finset C)(k:U→C)(away:∀u,k u∉A u)
  (r:U→ℚ)(rn:∀u,0≤r u)(lo:∀u,0≤rem (A u) p)(up:∀u,rem (A u) p≤p (k u))
  (pos:0<∑u,r u*p (k u))(pc:∀c d,c≠d→(100/19:ℚ)*(∑u,r u*ec (A u) (k u) p c d)≤∑u,r u*p (k u)) : Admits p := by
  let w (u:U):ℚ:=r u*p (k u)
  let x (u:U):C→ℚ:=pol_profile (A u) (k u) p
  refine ⟨U,(inferInstance:Fintype U),w,x,?_⟩
  refine ⟨(fun u=>mul_nonneg (rn u) (pn (k u))),pos,(fun u c=>pol_box (A u) (k u) p (lo u) (up u) c),
    (fun u _=>(pol_mass (A u) (k u) p (away u) (lo u) (up u)).ge),?_⟩
  intro c d hcd
  have h(u:U):w u*(x u c*x u d)=r u*ec (A u) (k u) p c d:=by
    unfold w;rw[mul_assoc];congr 1;exact pol_joint (A u) (k u) p (away u) (lo u) (up u) c d hcd
  simp_rw[h];exact pc c d hcd
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem large :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→(100/19:ℚ)*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 ∀ {C:Type}[Fintype C][DecidableEq C](p:C→ℚ)(k:C)(big:1/2≤p k), Admits p:=by
 intro Good Admits
 have aux {C:Type}[Fintype C][DecidableEq C](p:C→ℚ)(k:C)(big:1/2≤p k) : Admits p := by
  let x (_:Unit)(c:C):ℚ:=if c=k then 1 else 0
  refine ⟨Unit,(inferInstance:Fintype Unit),(fun _=>1),x,?_⟩
  refine ⟨(fun _=>by norm_num),(by norm_num),(fun _ c=>by dsimp[x];split_ifs <;> norm_num),?_,?_⟩
  · intro _ _;simpa[x,mul_ite]using big
  · intro c d ne;by_cases a:c=k <;> by_cases b:d=k <;> simp_all[x]
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem perm :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→(100/19:ℚ)*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 ∀ {C:Type}[Fintype C](p:C→ℚ)(s:Equiv.Perm C)(h:Admits (p ∘ s)), Admits p:=by
 intro Good Admits
 have aux {C:Type}[Fintype C](p:C→ℚ)(s:Equiv.Perm C)(h:Admits (p ∘ s)) : Admits p := by
  obtain ⟨T,ft,w,x,nt,np,box,mass,pair⟩:=h
  let _ : Fintype T := ft
  let y(t:T)(c:C):ℚ:=x t (s.symm c)
  refine ⟨T,ft,w,y,nt,np,fun t c=>box t (s.symm c),?_,fun c d cd=>pair (s.symm c) (s.symm d) (fun e=>cd (s.symm.injective e))⟩
  intro t wt
  have tr:(∑c,p c*y t c)=∑c,p (s c)*x t c:=by
    rw[←Equiv.sum_comp s (fun c=>p c*y t c)];simp[y]
  rw[tr];exact mass t wt
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem chartStar1 :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→(100/19:ℚ)*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 let ec {C:Type}[DecidableEq C](A:Finset C) (k:C) (p:C→ℚ) (c d:C):ℚ:=
  if c∈A ∧ d∈A then p k else if (c∈A ∧ d=k)∨(d∈A ∧ c=k) then rem A p else 0
 ∀ (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 1) (_ntri:p 1+p 2≤1/2) (_light:p 0+p 2≤1/2), Admits p:=by
 intro Good Admits rem ec
 have aux (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 1) (_ntri:p 1+p 2≤1/2) (_light:p 0+p 2≤1/2) : Admits p := by
  let V : (Fin 5)→(Fin 5)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/6) | 3 => (1/6) | _ => (1/6)) | 1 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/4) | 3 => (1/8) | _ => (1/8)) | 2 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/4) | 3 => (1/4) | _ => 0) | 3 => (fun i => match i.val with | 0 => (1/3) | 1 => (1/6) | 2 => (1/6) | 3 => (1/6) | _ => (1/6)) | _ => (fun i => match i.val with | 0 => (1/2) | 1 => (1/2) | 2 => 0 | 3 => 0 | _ => 0))
  let A : (Fin 27)→Finset (Fin 5) := (fun i => match i.val with | 0 => {0} | 1 => {1} | 2 => {0,2} | 3 => {0,2} | 4 => {0,2} | 5 => {1,2} | 6 => {1,2} | 7 => {1,2} | 8 => {0,3} | 9 => {0,3} | 10 => {0,3} | 11 => {1,3} | 12 => {1,3} | 13 => {1,3} | 14 => {2,3} | 15 => {2,3} | 16 => {0,4} | 17 => {0,4} | 18 => {0,4} | 19 => {1,4} | 20 => {1,4} | 21 => {2,4} | 22 => {2,4} | 23 => {3,4} | 24 => {3,4} | 25 => {2,3,4} | _ => {2,3,4})
  let k : (Fin 27)→(Fin 5) := (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 0 | 6 => 3 | 7 => 4 | 8 => 1 | 9 => 2 | 10 => 4 | 11 => 0 | 12 => 2 | 13 => 4 | 14 => 0 | 15 => 1 | 16 => 1 | 17 => 2 | 18 => 3 | 19 => 2 | 20 => 3 | 21 => 0 | 22 => 1 | 23 => 0 | 24 => 1 | 25 => 0 | _ => 1)
  let R : (Fin 5)→(Fin 27)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => 0 | 1 => 321973 | 2 => 50014 | 3 => 89278 | 4 => 156956 | 5 => 33822 | 6 => 168454 | 7 => 105763 | 8 => 61108 | 9 => 216404 | 10 => 156012 | 11 => 0 | 12 => 82353 | 13 => 152717 | 14 => 0 | 15 => 72842 | 16 => 29130 | 17 => 247257 | 18 => 122560 | 19 => 106049 | 20 => 239683 | 21 => 0 | 22 => 52996 | 23 => 0 | 24 => 27463 | 25 => 89407 | _ => 32253) | 1 => (fun i => match i.val with | 0 => 91334 | 1 => 279582 | 2 => 27711 | 3 => 216221 | 4 => 0 | 5 => 0 | 6 => 112147 | 7 => 163300 | 8 => 0 | 9 => 243297 | 10 => 21403 | 11 => 0 | 12 => 167177 | 13 => 185073 | 14 => 11886 | 15 => 83711 | 16 => 18164 | 17 => 194385 | 18 => 240113 | 19 => 104780 | 20 => 156857 | 21 => 33993 | 22 => 128880 | 23 => 0 | 24 => 0 | 25 => 67542 | _ => 0) | 2 => (fun i => match i.val with | 0 => 12587 | 1 => 281702 | 2 => 18367 | 3 => 338030 | 4 => 0 | 5 => 0 | 6 => 56111 | 7 => 0 | 8 => 0 | 9 => 98724 | 10 => 0 | 11 => 0 | 12 => 313996 | 13 => 0 | 14 => 16381 | 15 => 131267 | 16 => 85709 | 17 => 17960 | 18 => 271799 | 19 => 249169 | 20 => 45120 | 21 => 0 | 22 => 0 | 23 => 0 | 24 => 0 | 25 => 63079 | _ => 0) | 3 => (fun i => match i.val with | 0 => 0 | 1 => 272967 | 2 => 35129 | 3 => 137914 | 4 => 307796 | 5 => 0 | 6 => 74574 | 7 => 170803 | 8 => 35816 | 9 => 332264 | 10 => 124307 | 11 => 24064 | 12 => 0 | 13 => 18184 | 14 => 0 | 15 => 132413 | 16 => 2483 | 17 => 193050 | 18 => 115221 | 19 => 0 | 20 => 240969 | 21 => 44833 | 22 => 84508 | 23 => 53546 | 24 => 30081 | 25 => 86836 | _ => 0) | _ => (fun i => match i.val with | 0 => 0 | 1 => 321717 | 2 => 189999 | 3 => 0 | 4 => 0 | 5 => 28199 | 6 => 0 | 7 => 0 | 8 => 165857 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 0 | 16 => 99735 | 17 => 0 | 18 => 0 | 19 => 0 | 20 => 0 | 21 => 0 | 22 => 11432 | 23 => 24142 | 24 => 158919 | 25 => 0 | _ => 0))
  let coords (p:(Fin 5)→ℚ):(Fin 5)→ℚ:=(fun i => match i.val with | 0 => (-6)*p 0+(6)*p 1+(-6)*p 2+(6)*p 3+(6)*p 4 | 1 => (8)*p 2+(-8)*p 3 | 2 => (4)*p 3+(-4)*p 4 | 3 => (6)*p 0+(-6)*p 1 | _ => (1)*p 0+(1)*p 1+(-1)*p 2+(-1)*p 3+(-1)*p 4)
  have cert : (∀i c,0≤V i c) ∧ (∀u,k u∉A u) ∧ (∀i u,0≤R i u) ∧
   (∀u j,0≤rem (A u) (V j)) ∧ (∀u j,rem (A u) (V j)≤V j (k u)) ∧ (∀i,0<∑u,R i u*V i (k u)) ∧
   (∀i j c d,c≠d→(100/19:ℚ)*((∑u,R i u*ec (A u) (k u) (V j) c d)+(∑u,R j u*ec (A u) (k u) (V i) c d))
   ≤(∑u,R i u*V j (k u))+(∑u,R j u*V i (k u))) := by
   dsimp only [V,A,k,R,rem,ec]
   decide +kernel
  have ha(i:(Fin 5)):0≤coords p i:=by fin_cases i <;> norm_num [coords] <;> linarith
  have one:∑i,coords p i=1:=by norm_num [coords,Fin.sum_univ_five];linarith
  have comp:(fun c=>∑j,coords p j*V j c)=p:=by
    funext c;fin_cases c
    · change (∑j,coords p j*V j 0)=p 0;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 1)=p 1;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 2)=p 2;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 3)=p 3;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 4)=p 4;norm_num [coords,V,Fin.sum_univ_five];linarith
  obtain ⟨vn,away,rn,bot,top,diag,bound⟩:=cert
  have ans:=interp (coords p) ha one V vn A k away R rn bot top diag bound
  rwa[comp]at ans
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem chartStar2 :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→(100/19:ℚ)*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 let ec {C:Type}[DecidableEq C](A:Finset C) (k:C) (p:C→ℚ) (c d:C):ℚ:=
  if c∈A ∧ d∈A then p k else if (c∈A ∧ d=k)∨(d∈A ∧ c=k) then rem A p else 0
 ∀ (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 2) (_ntri:p 1+p 2≤1/2) (_light:p 0+p 3≤1/2), Admits p:=by
 intro Good Admits rem ec
 have aux (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 2) (_ntri:p 1+p 2≤1/2) (_light:p 0+p 3≤1/2) : Admits p := by
  let V : (Fin 5)→(Fin 5)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/4) | 3 => (1/8) | _ => (1/8)) | 1 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/4) | 3 => (1/4) | _ => 0) | 2 => (fun i => match i.val with | 0 => (1/3) | 1 => (1/6) | 2 => (1/6) | 3 => (1/6) | _ => (1/6)) | 3 => (fun i => match i.val with | 0 => (1/2) | 1 => (1/4) | 2 => (1/4) | 3 => 0 | _ => 0) | _ => (fun i => match i.val with | 0 => (1/2) | 1 => (1/2) | 2 => 0 | 3 => 0 | _ => 0))
  let A : (Fin 26)→Finset (Fin 5) := (fun i => match i.val with | 0 => {0} | 1 => {0} | 2 => {1} | 3 => {2} | 4 => {1,2} | 5 => {1,2} | 6 => {1,2} | 7 => {0,3} | 8 => {0,3} | 9 => {0,3} | 10 => {1,3} | 11 => {1,3} | 12 => {2,3} | 13 => {2,3} | 14 => {0,4} | 15 => {0,4} | 16 => {0,4} | 17 => {1,4} | 18 => {1,4} | 19 => {2,4} | 20 => {2,4} | 21 => {3,4} | 22 => {1,3,4} | 23 => {1,3,4} | 24 => {2,3,4} | _ => {2,3,4})
  let k : (Fin 26)→(Fin 5) := (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 3 | 6 => 4 | 7 => 1 | 8 => 2 | 9 => 4 | 10 => 0 | 11 => 2 | 12 => 0 | 13 => 1 | 14 => 1 | 15 => 2 | 16 => 3 | 17 => 0 | 18 => 2 | 19 => 0 | 20 => 1 | 21 => 0 | 22 => 0 | 23 => 2 | 24 => 0 | _ => 1)
  let R : (Fin 5)→(Fin 26)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => 2201 | 1 => 21932 | 2 => 219494 | 3 => 198251 | 4 => 106964 | 5 => 60791 | 6 => 34890 | 7 => 134216 | 8 => 142769 | 9 => 335 | 10 => 24385 | 11 => 91288 | 12 => 30460 | 13 => 103530 | 14 => 158006 | 15 => 146401 | 16 => 150846 | 17 => 0 | 18 => 88845 | 19 => 0 | 20 => 133396 | 21 => 0 | 22 => 142712 | 23 => 2741 | 24 => 128980 | _ => 0) | 1 => (fun i => match i.val with | 0 => 8942 | 1 => 0 | 2 => 274626 | 3 => 258024 | 4 => 0 | 5 => 139160 | 6 => 0 | 7 => 97025 | 8 => 148803 | 9 => 0 | 10 => 0 | 11 => 225192 | 12 => 0 | 13 => 196614 | 14 => 96430 | 15 => 121974 | 16 => 37252 | 17 => 0 | 18 => 0 | 19 => 0 | 20 => 118446 | 21 => 67712 | 22 => 93804 | 23 => 33055 | 24 => 82942 | _ => 0) | 2 => (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 145477 | 3 => 158070 | 4 => 163559 | 5 => 0 | 6 => 0 | 7 => 215998 | 8 => 234163 | 9 => 79348 | 10 => 36617 | 11 => 21354 | 12 => 0 | 13 => 88486 | 14 => 140505 | 15 => 144579 | 16 => 67150 | 17 => 78868 | 18 => 64704 | 19 => 90299 | 20 => 55774 | 21 => 0 | 22 => 115319 | 23 => 42602 | 24 => 104996 | _ => 58930) | 3 => (fun i => match i.val with | 0 => 7826 | 1 => 0 | 2 => 310497 | 3 => 310227 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 37201 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 66127 | 14 => 25217 | 15 => 18035 | 16 => 0 | 17 => 0 | 18 => 0 | 19 => 42743 | 20 => 138663 | 21 => 95401 | 22 => 69501 | 23 => 0 | 24 => 25098 | _ => 0) | _ => (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 571080 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 90864 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 55205 | 14 => 97557 | 15 => 0 | 16 => 0 | 17 => 13294 | 18 => 0 | 19 => 0 | 20 => 0 | 21 => 37206 | 22 => 101095 | 23 => 0 | 24 => 0 | _ => 33699))
  let coords (p:(Fin 5)→ℚ):(Fin 5)→ℚ:=(fun i => match i.val with | 0 => (-4)*p 0+(4)*p 1+(4)*p 2+(-4)*p 3+(4)*p 4 | 1 => (4)*p 3+(-4)*p 4 | 2 => (3)*p 0+(-3)*p 1+(-3)*p 2+(3)*p 3+(3)*p 4 | 3 => (2)*p 0+(-2)*p 1+(2)*p 2+(-2)*p 3+(-2)*p 4 | _ => (2)*p 1+(-2)*p 2)
  have cert : (∀i c,0≤V i c) ∧ (∀u,k u∉A u) ∧ (∀i u,0≤R i u) ∧
   (∀u j,0≤rem (A u) (V j)) ∧ (∀u j,rem (A u) (V j)≤V j (k u)) ∧ (∀i,0<∑u,R i u*V i (k u)) ∧
   (∀i j c d,c≠d→(100/19:ℚ)*((∑u,R i u*ec (A u) (k u) (V j) c d)+(∑u,R j u*ec (A u) (k u) (V i) c d))
   ≤(∑u,R i u*V j (k u))+(∑u,R j u*V i (k u))) := by
   dsimp only [V,A,k,R,rem,ec]
   decide +kernel
  have ha(i:(Fin 5)):0≤coords p i:=by fin_cases i <;> norm_num [coords] <;> linarith
  have one:∑i,coords p i=1:=by norm_num [coords,Fin.sum_univ_five];linarith
  have comp:(fun c=>∑j,coords p j*V j c)=p:=by
    funext c;fin_cases c
    · change (∑j,coords p j*V j 0)=p 0;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 1)=p 1;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 2)=p 2;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 3)=p 3;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 4)=p 4;norm_num [coords,V,Fin.sum_univ_five];linarith
  obtain ⟨vn,away,rn,bot,top,diag,bound⟩:=cert
  have ans:=interp (coords p) ha one V vn A k away R rn bot top diag bound
  rwa[comp]at ans
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem chartStar3 :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→(100/19:ℚ)*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 let ec {C:Type}[DecidableEq C](A:Finset C) (k:C) (p:C→ℚ) (c d:C):ℚ:=
  if c∈A ∧ d∈A then p k else if (c∈A ∧ d=k)∨(d∈A ∧ c=k) then rem A p else 0
 ∀ (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 3) (_ntri:p 1+p 2≤1/2) (_light:p 0+p 4≤1/2), Admits p:=by
 intro Good Admits rem ec
 have aux (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 3) (_ntri:p 1+p 2≤1/2) (_light:p 0+p 4≤1/2) : Admits p := by
  let V : (Fin 5)→(Fin 5)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/4) | 3 => (1/4) | _ => 0) | 1 => (fun i => match i.val with | 0 => (1/3) | 1 => (1/6) | 2 => (1/6) | 3 => (1/6) | _ => (1/6)) | 2 => (fun i => match i.val with | 0 => (1/2) | 1 => (1/6) | 2 => (1/6) | 3 => (1/6) | _ => 0) | 3 => (fun i => match i.val with | 0 => (1/2) | 1 => (1/4) | 2 => (1/4) | 3 => 0 | _ => 0) | _ => (fun i => match i.val with | 0 => (1/2) | 1 => (1/2) | 2 => 0 | 3 => 0 | _ => 0))
  let A : (Fin 22)→Finset (Fin 5) := (fun i => match i.val with | 0 => {0} | 1 => {0} | 2 => {0} | 3 => {1} | 4 => {2} | 5 => {1,2} | 6 => {1,2} | 7 => {3} | 8 => {1,3} | 9 => {1,3} | 10 => {2,3} | 11 => {2,3} | 12 => {0,4} | 13 => {0,4} | 14 => {2,4} | 15 => {1,2,4} | 16 => {1,2,4} | 17 => {3,4} | 18 => {1,3,4} | 19 => {1,3,4} | 20 => {2,3,4} | _ => {2,3,4})
  let k : (Fin 22)→(Fin 5) := (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 3 | 7 => 0 | 8 => 0 | 9 => 2 | 10 => 0 | 11 => 1 | 12 => 1 | 13 => 2 | 14 => 0 | 15 => 0 | 16 => 3 | 17 => 0 | 18 => 0 | 19 => 2 | 20 => 0 | _ => 1)
  let R : (Fin 5)→(Fin 22)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => 846 | 1 => 0 | 2 => 176264 | 3 => 166178 | 4 => 212974 | 5 => 0 | 6 => 282499 | 7 => 203734 | 8 => 0 | 9 => 140643 | 10 => 0 | 11 => 150611 | 12 => 212974 | 13 => 167024 | 14 => 0 | 15 => 38348 | 16 => 55397 | 17 => 0 | 18 => 68821 | 19 => 4458 | 20 => 61066 | _ => 58163) | 1 => (fun i => match i.val with | 0 => 0 | 1 => 1948 | 2 => 73819 | 3 => 247182 | 4 => 203236 | 5 => 57288 | 6 => 22737 | 7 => 220768 | 8 => 0 | 9 => 79328 | 10 => 43945 | 11 => 65658 | 12 => 225121 | 13 => 161343 | 14 => 43945 | 15 => 143848 | 16 => 0 | 17 => 10696 | 18 => 126081 | 19 => 11793 | 20 => 82136 | _ => 0) | 2 => (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 189999 | 4 => 189999 | 5 => 0 | 6 => 0 | 7 => 240650 | 8 => 0 | 9 => 50732 | 10 => 0 | 11 => 66242 | 12 => 205699 | 13 => 112340 | 14 => 0 | 15 => 150838 | 16 => 0 | 17 => 5188 | 18 => 39161 | 19 => 0 | 20 => 39161 | _ => 0) | 3 => (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 273135 | 4 => 230813 | 5 => 101312 | 6 => 0 | 7 => 36961 | 8 => 0 | 9 => 0 | 10 => 20214 | 11 => 0 | 12 => 0 | 13 => 0 | 14 => 64431 | 15 => 83136 | 16 => 0 | 17 => 40704 | 18 => 106863 | 19 => 0 | 20 => 42432 | _ => 0) | _ => (fun i => match i.val with | 0 => 185343 | 1 => 0 | 2 => 0 | 3 => 450665 | 4 => 0 | 5 => 53836 | 6 => 0 | 7 => 6101 | 8 => 857 | 9 => 0 | 10 => 0 | 11 => 47379 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 87929 | 16 => 0 | 17 => 87929 | 18 => 79962 | 19 => 0 | 20 => 0 | _ => 0))
  let coords (p:(Fin 5)→ℚ):(Fin 5)→ℚ:=(fun i => match i.val with | 0 => (-2)*p 0+(2)*p 1+(2)*p 2+(2)*p 3+(-2)*p 4 | 1 => (6)*p 4 | 2 => (3)*p 0+(-3)*p 1+(-3)*p 2+(3)*p 3+(-3)*p 4 | 3 => (4)*p 2+(-4)*p 3 | _ => (2)*p 1+(-2)*p 2)
  have cert : (∀i c,0≤V i c) ∧ (∀u,k u∉A u) ∧ (∀i u,0≤R i u) ∧
   (∀u j,0≤rem (A u) (V j)) ∧ (∀u j,rem (A u) (V j)≤V j (k u)) ∧ (∀i,0<∑u,R i u*V i (k u)) ∧
   (∀i j c d,c≠d→(100/19:ℚ)*((∑u,R i u*ec (A u) (k u) (V j) c d)+(∑u,R j u*ec (A u) (k u) (V i) c d))
   ≤(∑u,R i u*V j (k u))+(∑u,R j u*V i (k u))) := by
   dsimp only [V,A,k,R,rem,ec]
   decide +kernel
  have ha(i:(Fin 5)):0≤coords p i:=by fin_cases i <;> norm_num [coords] <;> linarith
  have one:∑i,coords p i=1:=by norm_num [coords,Fin.sum_univ_five];linarith
  have comp:(fun c=>∑j,coords p j*V j c)=p:=by
    funext c;fin_cases c
    · change (∑j,coords p j*V j 0)=p 0;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 1)=p 1;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 2)=p 2;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 3)=p 3;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 4)=p 4;norm_num [coords,V,Fin.sum_univ_five];linarith
  obtain ⟨vn,away,rn,bot,top,diag,bound⟩:=cert
  have ans:=interp (coords p) ha one V vn A k away R rn bot top diag bound
  rwa[comp]at ans
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem chartStar4 :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→(100/19:ℚ)*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 let ec {C:Type}[DecidableEq C](A:Finset C) (k:C) (p:C→ℚ) (c d:C):ℚ:=
  if c∈A ∧ d∈A then p k else if (c∈A ∧ d=k)∨(d∈A ∧ c=k) then rem A p else 0
 ∀ (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 4) (_ntri:p 1+p 2≤1/2), Admits p:=by
 intro Good Admits rem ec
 have aux (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 4) (_ntri:p 1+p 2≤1/2) : Admits p := by
  let V : (Fin 5)→(Fin 5)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => (1/3) | 1 => (1/6) | 2 => (1/6) | 3 => (1/6) | _ => (1/6)) | 1 => (fun i => match i.val with | 0 => (1/2) | 1 => (1/8) | 2 => (1/8) | 3 => (1/8) | _ => (1/8)) | 2 => (fun i => match i.val with | 0 => (1/2) | 1 => (1/6) | 2 => (1/6) | 3 => (1/6) | _ => 0) | 3 => (fun i => match i.val with | 0 => (1/2) | 1 => (1/4) | 2 => (1/4) | 3 => 0 | _ => 0) | _ => (fun i => match i.val with | 0 => (1/2) | 1 => (1/2) | 2 => 0 | 3 => 0 | _ => 0))
  let A : (Fin 14)→Finset (Fin 5) := (fun i => match i.val with | 0 => {0} | 1 => {0} | 2 => {0} | 3 => {0} | 4 => {1} | 5 => {2} | 6 => {3} | 7 => {1,2,3} | 8 => {1,2,3} | 9 => {4} | 10 => {1,2,4} | 11 => {1,2,4} | 12 => {1,3,4} | _ => {2,3,4})
  let k : (Fin 14)→(Fin 5) := (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 4 | 9 => 0 | 10 => 0 | 11 => 3 | 12 => 0 | _ => 1)
  let R : (Fin 5)→(Fin 14)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => 408964 | 1 => 260328 | 2 => 644684 | 3 => 712696 | 4 => 935512 | 5 => 1009832 | 6 => 817652 | 7 => 625472 | 8 => 106112 | 9 => 783644 | 10 => 349492 | 11 => 90156 | 12 => 349492 | _ => 34864) | 1 => (fun i => match i.val with | 0 => 306723 | 1 => 195246 | 2 => 483513 | 3 => 534522 | 4 => 701634 | 5 => 757374 | 6 => 613239 | 7 => 469104 | 8 => 79584 | 9 => 587733 | 10 => 262119 | 11 => 67617 | 12 => 262119 | _ => 26148) | 2 => (fun i => match i.val with | 0 => 408964 | 1 => 260328 | 2 => 644684 | 3 => 712696 | 4 => 935512 | 5 => 1009832 | 6 => 817652 | 7 => 625472 | 8 => 106112 | 9 => 783644 | 10 => 349492 | 11 => 90156 | 12 => 349492 | _ => 34864) | 3 => (fun i => match i.val with | 0 => 613446 | 1 => 390492 | 2 => 967026 | 3 => 1069044 | 4 => 1403268 | 5 => 1514748 | 6 => 1226478 | 7 => 938208 | 8 => 159168 | 9 => 1175466 | 10 => 524238 | 11 => 135234 | 12 => 524238 | _ => 52296) | _ => (fun i => match i.val with | 0 => 1226892 | 1 => 780984 | 2 => 1934052 | 3 => 2138088 | 4 => 2806536 | 5 => 3029496 | 6 => 2452956 | 7 => 1876416 | 8 => 318336 | 9 => 2350932 | 10 => 1048476 | 11 => 270468 | 12 => 1048476 | _ => 104592))
  let coords (p:(Fin 5)→ℚ):(Fin 5)→ℚ:=(fun i => match i.val with | 0 => (-3)*p 0+(3)*p 1+(3)*p 2+(3)*p 3+(3)*p 4 | 1 => (4)*p 0+(-4)*p 1+(-4)*p 2+(-4)*p 3+(4)*p 4 | 2 => (6)*p 3+(-6)*p 4 | 3 => (4)*p 2+(-4)*p 3 | _ => (2)*p 1+(-2)*p 2)
  have cert : (∀i c,0≤V i c) ∧ (∀u,k u∉A u) ∧ (∀i u,0≤R i u) ∧
   (∀u j,0≤rem (A u) (V j)) ∧ (∀u j,rem (A u) (V j)≤V j (k u)) ∧ (∀i,0<∑u,R i u*V i (k u)) ∧
   (∀i j c d,c≠d→(100/19:ℚ)*((∑u,R i u*ec (A u) (k u) (V j) c d)+(∑u,R j u*ec (A u) (k u) (V i) c d))
   ≤(∑u,R i u*V j (k u))+(∑u,R j u*V i (k u))) := by
   dsimp only [V,A,k,R,rem,ec]
   decide +kernel
  have ha(i:(Fin 5)):0≤coords p i:=by fin_cases i <;> norm_num [coords] <;> linarith
  have one:∑i,coords p i=1:=by norm_num [coords,Fin.sum_univ_five];linarith
  have comp:(fun c=>∑j,coords p j*V j c)=p:=by
    funext c;fin_cases c
    · change (∑j,coords p j*V j 0)=p 0;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 1)=p 1;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 2)=p 2;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 3)=p 3;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 4)=p 4;norm_num [coords,V,Fin.sum_univ_five];linarith
  obtain ⟨vn,away,rn,bot,top,diag,bound⟩:=cert
  have ans:=interp (coords p) ha one V vn A k away R rn bot top diag bound
  rwa[comp]at ans
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem chartTriangle :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→(100/19:ℚ)*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 let ec {C:Type}[DecidableEq C](A:Finset C) (k:C) (p:C→ℚ) (c d:C):ℚ:=
  if c∈A ∧ d∈A then p k else if (c∈A ∧ d=k)∨(d∈A ∧ c=k) then rem A p else 0
 ∀ (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_tri:1/2≤p 1+p 2), Admits p:=by
 intro Good Admits rem ec
 have aux (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_tri:1/2≤p 1+p 2) : Admits p := by
  let V : (Fin 5)→(Fin 5)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/4) | 3 => (1/8) | _ => (1/8)) | 1 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/4) | 3 => (1/4) | _ => 0) | 2 => (fun i => match i.val with | 0 => (1/3) | 1 => (1/3) | 2 => (1/3) | 3 => 0 | _ => 0) | 3 => (fun i => match i.val with | 0 => (1/2) | 1 => (1/4) | 2 => (1/4) | 3 => 0 | _ => 0) | _ => (fun i => match i.val with | 0 => (1/2) | 1 => (1/2) | 2 => 0 | 3 => 0 | _ => 0))
  let A : (Fin 21)→Finset (Fin 5) := (fun i => match i.val with | 0 => {0} | 1 => {0} | 2 => {1} | 3 => {1} | 4 => {2} | 5 => {0,3} | 6 => {0,3} | 7 => {1,3} | 8 => {1,3} | 9 => {2,3} | 10 => {2,3} | 11 => {0,4} | 12 => {0,4} | 13 => {1,4} | 14 => {2,4} | 15 => {2,4} | 16 => {0,3,4} | 17 => {0,3,4} | 18 => {1,3,4} | 19 => {2,3,4} | _ => {2,3,4})
  let k : (Fin 21)→(Fin 5) := (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 2 | 4 => 0 | 5 => 1 | 6 => 2 | 7 => 0 | 8 => 2 | 9 => 0 | 10 => 1 | 11 => 1 | 12 => 2 | 13 => 2 | 14 => 0 | 15 => 1 | 16 => 1 | 17 => 2 | 18 => 0 | 19 => 0 | _ => 1)
  let R : (Fin 5)→(Fin 21)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => 0 | 1 => 66401 | 2 => 268906 | 3 => 92901 | 4 => 222756 | 5 => 128572 | 6 => 18624 | 7 => 0 | 8 => 161938 | 9 => 45997 | 10 => 157547 | 11 => 93612 | 12 => 36104 | 13 => 179327 | 14 => 80957 | 15 => 75382 | 16 => 150139 | 17 => 59665 | 18 => 75000 | 19 => 8445 | _ => 77727) | 1 => (fun i => match i.val with | 0 => 0 | 1 => 78120 | 2 => 296924 | 3 => 75821 | 4 => 174309 | 5 => 149773 | 6 => 29132 | 7 => 0 | 8 => 181185 | 9 => 45997 | 10 => 249799 | 11 => 51336 | 12 => 0 | 13 => 176712 | 14 => 127570 | 15 => 65436 | 16 => 127102 | 17 => 73990 | 18 => 86514 | 19 => 10281 | _ => 0) | 2 => (fun i => match i.val with | 0 => 0 | 1 => 123460 | 2 => 161022 | 3 => 182477 | 4 => 299510 | 5 => 98948 | 6 => 18786 | 7 => 0 | 8 => 83614 | 9 => 0 | 10 => 0 | 11 => 156208 | 12 => 0 | 13 => 109883 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => 72069 | 18 => 0 | 19 => 0 | _ => 194022) | 3 => (fun i => match i.val with | 0 => 142536 | 1 => 13601 | 2 => 230526 | 3 => 0 | 4 => 233906 | 5 => 0 | 6 => 101656 | 7 => 64042 | 8 => 0 | 9 => 0 | 10 => 786 | 11 => 0 | 12 => 4745 | 13 => 0 | 14 => 146092 | 15 => 7547 | 16 => 128870 | 17 => 0 | 18 => 85431 | 19 => 0 | _ => 80267) | _ => (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 716312 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 104158 | 11 => 0 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 85841 | 16 => 50005 | 17 => 0 | 18 => 43684 | 19 => 0 | _ => 0))
  let coords (p:(Fin 5)→ℚ):(Fin 5)→ℚ:=(fun i => match i.val with | 0 => (8)*p 4 | 1 => (4)*p 3+(-4)*p 4 | 2 => (-3)*p 0+(3)*p 1+(3)*p 2+(-3)*p 3+(-3)*p 4 | 3 => (4)*p 0+(-4)*p 1 | _ => (2)*p 1+(-2)*p 2)
  have cert : (∀i c,0≤V i c) ∧ (∀u,k u∉A u) ∧ (∀i u,0≤R i u) ∧
   (∀u j,0≤rem (A u) (V j)) ∧ (∀u j,rem (A u) (V j)≤V j (k u)) ∧ (∀i,0<∑u,R i u*V i (k u)) ∧
   (∀i j c d,c≠d→(100/19:ℚ)*((∑u,R i u*ec (A u) (k u) (V j) c d)+(∑u,R j u*ec (A u) (k u) (V i) c d))
   ≤(∑u,R i u*V j (k u))+(∑u,R j u*V i (k u))) := by
   dsimp only [V,A,k,R,rem,ec]
   decide +kernel
  have ha(i:(Fin 5)):0≤coords p i:=by fin_cases i <;> norm_num [coords] <;> linarith
  have one:∑i,coords p i=1:=by norm_num [coords,Fin.sum_univ_five];linarith
  have comp:(fun c=>∑j,coords p j*V j c)=p:=by
    funext c;fin_cases c
    · change (∑j,coords p j*V j 0)=p 0;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 1)=p 1;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 2)=p 2;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 3)=p 3;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 4)=p 4;norm_num [coords,V,Fin.sum_univ_five];linarith
  obtain ⟨vn,away,rn,bot,top,diag,bound⟩:=cert
  have ans:=interp (coords p) ha one V vn A k away R rn bot top diag bound
  rwa[comp]at ans
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem unsort :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→(100/19:ℚ)*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let SortedCover:Prop:=∀p:(Fin 5)→ℚ,(∀c,0≤p c)→(∑c,p c)=1→Antitone p→(∃i j:(Fin 5),i≠j ∧ 1/2≤p i+p j)→Admits p
 ∀ (cv:SortedCover)(p:(Fin 5)→ℚ)(pn:∀c,0≤p c)(one:∑c,p c=1)(pair:∃i j:(Fin 5),i≠j ∧ 1/2≤p i+p j), Admits p:=by
 intro Good Admits SortedCover
 have aux (cv:SortedCover)(p:(Fin 5)→ℚ)(pn:∀c,0≤p c)(one:∑c,p c=1)(pair:∃i j:(Fin 5),i≠j ∧ 1/2≤p i+p j) : Admits p := by
  let s:=Tuple.sort (fun i=> -(p i))
  have D:Antitone (p ∘ s):=by
    intro i j h
    have L:-(p (s i))≤ -(p (s j)):=Tuple.monotone_sort (fun k=> -(p k)) h
    exact neg_le_neg_iff.mp L
  have T:(∑c,p (s c))=1:=(Equiv.sum_comp s p).trans one
  obtain ⟨i,j,ne,h⟩:=pair
  have w:∃i j:(Fin 5),i≠j ∧ 1/2≤(p ∘ s) i+(p ∘ s) j:=by
    refine ⟨s.symm i,s.symm j,fun h0=>ne (s.symm.injective h0),?_⟩
    simpa using h
  exact perm p s (cv (p ∘ s) (fun c=>pn (s c)) T D w)
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem groups {V:Type}[Fintype V][DecidableEq V](c:V→(Fin 5))(x:(Fin 5)→ℚ):
 (∑v,x (c v))=∑i,x i*(#((univ:Finset V).filter (fun v=>c v=i)):ℚ):=by
 rw[←sum_fiberwise_of_maps_to (g:=c) (t:=(univ:Finset (Fin 5))) (fun _ _=>mem_univ _)]
 apply sum_congr rfl;intro i _
 have :(∑v∈(univ:Finset V).filter (fun v=>c v=i),x (c v))=∑_v∈(univ:Finset V).filter (fun v=>c v=i),x i:=
   sum_congr rfl fun v hv=>by rw[(mem_filter.mp hv).2]
 rw[this,sum_const,nsmul_eq_mul,mul_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem realise :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→(100/19:ℚ)*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let SortedCover:Prop:=∀p:(Fin 5)→ℚ,(∀c,0≤p c)→(∑c,p c)=1→Antitone p→(∃i j:(Fin 5),i≠j ∧ 1/2≤p i+p j)→Admits p
 let Actual {T V:Type}[Fintype T][Fintype V](color:V→(Fin 5))(w:T→ℚ)(x:T→(Fin 5)→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → (Fintype.card V:ℚ)/2≤∑v,x t (color v)) ∧ (∀c d,c≠d→(100/19:ℚ)*(∑t,w t*(x t c*x t d))≤∑t,w t)
 ∀ {V:Type}[Fintype V][DecidableEq V](color:V→(Fin 5))(pair:(∃i j:(Fin 5),i≠j ∧ Fintype.card V≤2*(#((univ:Finset V).filter (fun v=>color v=i))+#((univ:Finset V).filter (fun v=>color v=j)))))(cv:SortedCover), ∃ (T:Type)(f:Fintype T)(w:T→ℚ)(x:T→(Fin 5)→ℚ),@Actual T V f _ color w x:=by
 intro Good Admits SortedCover Actual
 have aux {V:Type}[Fintype V][DecidableEq V](color:V→(Fin 5))(pair:(∃i j:(Fin 5),i≠j ∧ Fintype.card V≤2*(#((univ:Finset V).filter (fun v=>color v=i))+#((univ:Finset V).filter (fun v=>color v=j)))))(cv:SortedCover) : ∃ (T:Type)(f:Fintype T)(w:T→ℚ)(x:T→(Fin 5)→ℚ),@Actual T V f _ color w x := by
  by_cases zero:Fintype.card V=0
  · refine ⟨Unit,(inferInstance:Fintype Unit),(fun _=>1),(fun _ _=>0),?_⟩
    simp[Actual,zero]
  let N:ℚ:=Fintype.card V
  have hN:0<N:=by dsimp[N];exact_mod_cast Nat.pos_of_ne_zero zero
  let f (i:(Fin 5)):ℚ:=#((univ:Finset V).filter (fun v=>color v=i))
  let p(i:(Fin 5)):ℚ:=f i/N
  have ft:(∑i,f i)=N:=by
    have z:=groups color (fun _=>1)
    simp only[sum_const,card_univ,nsmul_eq_mul,mul_one,one_mul]at z
    exact z.symm
  have tot:(∑i,p i)=1:=by simp only[p,←sum_div,ft,div_self hN.ne']
  have pn(i:(Fin 5)):0≤p i:=div_nonneg (by dsimp[f];positivity) hN.le
  have pheavy:∃i j:(Fin 5),i≠j ∧ 1/2≤p i+p j:=by
    obtain ⟨i,j,hij,H⟩:=pair
    have h:(N:ℚ)≤2*(f i+f j):=by dsimp[N,f];exact_mod_cast H
    refine ⟨i,j,hij,?_⟩
    dsimp[p];rw[←add_div];apply (le_div_iff₀ hN).mpr
    linarith only[h]
  obtain ⟨T,ftype,w,x,nt,np,box,mass,edge⟩:=unsort cv p pn tot pheavy
  let _ :Fintype T:=ftype
  refine ⟨T,ftype,w,x,nt,np,box,?_,edge⟩
  intro t ht
  have eq:N*(∑i,p i*x t i)=∑v,x t (color v):=by
    rw[groups color (x t),mul_sum];apply sum_congr rfl;intro i _
    change N*(f i/N*x t i)=x t i*f i;field_simp
  rw[←eq]
  change N/2≤N*(∑i,p i*x t i)
  nlinarith only[mul_nonneg hN.le (sub_nonneg.mpr (mass t ht))]
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem sorted :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→(100/19:ℚ)*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let SortedCover:Prop:=∀p:(Fin 5)→ℚ,(∀c,0≤p c)→(∑c,p c)=1→Antitone p→(∃i j:(Fin 5),i≠j ∧ 1/2≤p i+p j)→Admits p
 SortedCover:=by
 intro Good Admits SortedCover
 have aux  : SortedCover := by
  intro p pn hp ant heavy
  have tot:p 0+p 1+p 2+p 3+p 4=1:=by simpa only[Fin.sum_univ_five]using hp
  have d1:p 1≤p 0:=ant (by decide : (0:(Fin 5))≤1)
  have d2:p 2≤p 1:=ant (by decide : (1:(Fin 5))≤2)
  have d3:p 3≤p 2:=ant (by decide : (2:(Fin 5))≤3)
  have d4:p 4≤p 3:=ant (by decide : (3:(Fin 5))≤4)
  by_cases h:1/2≤p 0
  · exact large p 0 h
  have cap:p 0≤1/2:=(lt_of_not_ge h).le
  have initial:1/2≤p 0+p 1:=by
    obtain ⟨i,j,ij,h⟩:=heavy
    by_cases zj : j = 0
    · subst j
      have pi : p i ≤ p 1 := ant (by omega : (1 : Fin 5) ≤ i)
      linarith only [h, pi]
    · have pj : p j ≤ p 1 := ant (by omega : (1 : Fin 5) ≤ j)
      exact h.trans (add_le_add (ant (Fin.zero_le i)) pj)
  by_cases tri:1/2≤p 1+p 2
  · exact chartTriangle p tot cap d1 d2 d3 d4 (pn 4) tri
  have light:p 1+p 2≤1/2:=(lt_of_not_ge tri).le
  by_cases s4:1/2≤p 0+p 4
  · exact chartStar4 p tot cap d1 d2 d3 d4 (pn 4) s4 light
  by_cases s3:1/2≤p 0+p 3
  · exact chartStar3 p tot cap d1 d2 d3 d4 (pn 4) s3 light (lt_of_not_ge s4).le
  by_cases s2:1/2≤p 0+p 2
  · exact chartStar2 p tot cap d1 d2 d3 d4 (pn 4) s2 light (lt_of_not_ge s3).le
  exact chartStar1 p tot cap d1 d2 d3 d4 (pn 4) initial light (lt_of_not_ge s2).le
 exact @aux

end HvyParts
theorem heavy_density {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (color:V→Fin 5)(proper:∀u v,G.Adj u v→color u≠color v)(pair:(∃i j:Fin 5,i≠j ∧ Fintype.card V≤2*(#((univ:Finset V).filter (fun v=>color v=i))+#((univ:Finset V).filter (fun v=>color v=j)))))(size:19*G.edgeSet.ncard≤2*Fintype.card V^2):
 ∃S:Set V,2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤Fintype.card V^2:=by
 obtain ⟨T,ft,w,x,nt,np,box,mass,edge⟩:=HvyParts.realise color pair HvyParts.sorted
 let _ :Fintype T:=ft
 exact HvyMixture.sparse G color proper w x nt np box mass edge size

/-- Residual upper density and every independent set smaller than a third. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    16 ≤ Fintype.card V →
    2 * Fintype.card V ^ 2 < 19 * G.edgeSet.ncard →
    9 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * Fintype.card V) →
    G.Colorable 5 →
    (∃ (c : G.Coloring (Fin 5)) (i0 j0 : Fin 5), i0 ≠ j0 ∧
      Fintype.card V ≤
        2 * ((Finset.univ.filter (fun v => c v = i0)).card +
             (Finset.univ.filter (fun v => c v = j0)).card)) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard ∧
      (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).Colorable 3) →
    (∀ u w : V, u ≠ w → ¬ G.Adj u w →
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      let n := Fintype.card V
      let A := G.neighborSet u \ G.neighborSet w
      let B := G.neighborSet w \ G.neighborSet u
      let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
      23 * (G.neighborSet u ∪ G.neighborSet w).ncard < 14 * n ∧
      1000 * (G.neighborSet u ∩ G.neighborSet w).ncard < 175 * n ∧
      ¬ (G.induce R).Colorable 2 ∧
      n ^ 2 < 50 * (G.induce (A ∪ B)).edgeSet.ncard ∧
      225 * (G.induce (A ∪ B)).edgeSet.ncard < 7 * n ^ 2 ∧
      n ^ 2 < 250 * (G.induce R).edgeSet.ncard) →
    (¬ ∃ I : Set V, G.IsIndepSet I ∧ Fintype.card V ≤ 3 * I.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- Residual upper density with an independent set reaching a third. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    16 ≤ Fintype.card V →
    2 * Fintype.card V ^ 2 < 19 * G.edgeSet.ncard →
    9 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * Fintype.card V) →
    G.Colorable 5 →
    (∃ (c : G.Coloring (Fin 5)) (i0 j0 : Fin 5), i0 ≠ j0 ∧
      Fintype.card V ≤
        2 * ((Finset.univ.filter (fun v => c v = i0)).card +
             (Finset.univ.filter (fun v => c v = j0)).card)) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard ∧
      (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).Colorable 3) →
    (∀ u w : V, u ≠ w → ¬ G.Adj u w →
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      let n := Fintype.card V
      let A := G.neighborSet u \ G.neighborSet w
      let B := G.neighborSet w \ G.neighborSet u
      let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
      23 * (G.neighborSet u ∪ G.neighborSet w).ncard < 14 * n ∧
      1000 * (G.neighborSet u ∩ G.neighborSet w).ncard < 175 * n ∧
      ¬ (G.induce R).Colorable 2 ∧
      n ^ 2 < 50 * (G.induce (A ∪ B)).edgeSet.ncard ∧
      225 * (G.induce (A ∪ B)).edgeSet.ncard < 7 * n ^ 2 ∧
      n ^ 2 < 250 * (G.induce R).edgeSet.ncard) →
    (∃ I : Set V, G.IsIndepSet I ∧ Fintype.card V ≤ 3 * I.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- Dispatch the entire complementary lower band using the quantified five-colour theorem. -/
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1.H1 := by
 intro hsml hlarge V _ G htf hcard holds hu hm hi hc hpair hnot4 hno hmin hw hall
 classical
 by_cases low : 19 * G.edgeSet.ncard ≤ 2 * Fintype.card V ^ 2
 · obtain ⟨c,i,j,ne,h⟩:=hpair
   apply heavy_density G (fun v=>c v) (fun _ _ h=>c.valid h) _ low
   exact ⟨i,j,ne,h⟩
 · by_cases big : ∃ I : Set V, G.IsIndepSet I ∧ Fintype.card V ≤ 3 * I.ncard
   · exact hlarge V G htf hcard (by omega) hu hm hi hc hpair hnot4 hno hmin hw hall big
   · exact hsml V G htf hcard (by omega) hu hm hi hc hpair hnot4 hno hmin hw hall big
end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H1_R2
