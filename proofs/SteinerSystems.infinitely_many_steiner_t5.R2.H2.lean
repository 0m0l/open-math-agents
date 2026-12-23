import OMAReductions.R_SteinerSystems_infinitely_many_steiner_t5_R2
import Mathlib
-- Problem: Steiner systems: infinitely many with t = 5, step R2.H2
-- The same statement and proof as step R3.H2 of Erdos722.erdos_722, filed by the same author.
-- Credit: @gearashi
-- Source: https://github.com/methuku-git-hub/ordinary-designs-lean/tree/5cfa8c31c6c37b527ba1541de214ee1827c43cb7/OrdinaryDesigns
/-!
# The pruning law: surviving tiles with ports and correcting blocks

This is a port, in one file, of a part of the public Lean development ordinary-designs-lean by Abhishek Methuku with
OpenAI Codex (source above, Apache License 2.0), namely of what its modules ProjectionLaw, SubsetTheorem,
ThinTests, SparseDetection and ThirdSample need.
The development formalizes Hitting times for designs in random hypergraphs by Dong Yeap Kang, Hyunwoo Lee and Abhishek
Methuku.

Changes: the original is written for Lean 4.35.0, and some proofs were adapted to Lean 4.33.1 and the Mathlib version used
here. The modules are joined, declarations that are not needed, comments and optional blanks are removed,
and most names are shortened, to stay below the size limit.
The sections at the end are new. They bring the theorem to the wording of the step, in which every notion is written out.

Outline.
* The first premise gives surviving tiles with typical pattern counts and star closure. An averaged projection built from
  random anchors and signed decompositions then gives short representatives and many detecting blocks for every function
  that is orthogonal to all divisible sets (sections on anchors, probes and test tables).
* A bounded number of members per tile are set aside as ports, such that every member of the complement off a small family
  lies in many blocks with ports as other members (sections on menus).
* The lists are compared with independent choices of blocks. After whole tiles are discarded, the sampled blocks still
  detect all representatives in proportion to their weight (sections on arrivals, trimming and sparse detection).
* A lopsided local lemma selects from the sampled blocks a packing that detects every representative (section on thin
  tests). A Fourier sum over representatives, controlled by a cluster expansion, shows that subfamilies of this packing
  correct every divisible set to one that is divisible on each tile (sections on polymers and the subset theorem).
-/
section
section
namespace ő
open Finset
noncomputable section
abbrev Œ (n r:ℕ) := {U:Finset (Fin n) // U.card=r}
abbrev Ő (n r:ℕ) := Finset (Œ n r)
variable {n k t h:ℕ}
def d (k t:ℕ) := k-t
def b (k t:ℕ) := k.choose t
def N (n t:ℕ) := n.choose t
def B (n k t:ℕ) := (n-t).choose (d k t)
def L (k t j:ℕ) := (k-j).choose (t-j)
def degree (G:Ő n k) (U:Finset (Fin n)):ℕ :=
 (G.filter fun T=>U⊆T.val).card
def delta (j:ℕ) (G:Ő n k):ℕ :=
 (univ:Ő n j).sup fun U=>degree G U.val
def covered (t:ℕ) (G:Ő n k):Ő n t :=
 univ.filter fun e=>0<degree G e.val
def ų (t:ℕ) (P:Ő n k):Prop := delta t P≤1
def Admissible (n k t v:ℕ):Prop :=
 ∀j:ℕ,j<t→L k t j∣v*(n-j).choose (t-j)
end
end ő
end
end
section
section
namespace ő
open Finset
variable {n k t v j h:ℕ}
theorem degree_mono {D G:Ő n k} (sub:D⊆G) (U:Finset (Fin n)):
 degree D U≤degree G U :=
 card_le_card (filter_subset_filter _ sub)
theorem Ť (D:Ő n k) (e:Œ n j):
 degree D e.val≤delta j D :=
 le_sup (f := fun U:Œ n j=>degree D U.val) (mem_univ e)
theorem cG (c l:ℕ) (hl:0<l):c≤(c+l).choose l := by
 induction c with
 | zero=>exact Nat.zero_le _
 | succ c ih=>
   rw [Nat.succ_add,Nat.choose_succ_left _ _ hl]
   have pos := Nat.choose_pos (show l-1≤c+l by omega)
   omega
end ő
end
end
section
section
namespace ő
open Finset
variable {n k t j v:ℕ}
theorem cE {D G:Ő n k} (disj:Disjoint D G) (U:Finset (Fin n)):
 degree (D∪G) U=degree D U+degree G U := by
 unfold degree
 rw [filter_union,card_union_of_disjoint (disj.mono (filter_subset _ _) (filter_subset _ _))]
theorem aS (U:Œ n j) (V:Finset (Fin n)) (hj:j≤t)
 (sub:U.val⊆V):
 ((univ:Ő n t).filter fun e=>U.val⊆e.val∧e.val⊆V).card=
   (V.card-j).choose (t-j) := by
 have hv:(V \ U.val).card=V.card-j := by
  rw [card_sdiff_of_subset sub,U.property]
 rw [←hv,←card_powersetCard]
 apply card_bij (fun e _=>e.val \ U.val)
 ·intro e he
  obtain ⟨_,h1,h2⟩ := mem_filter.mp he
  refine mem_powersetCard.mpr ⟨?_,?_⟩
  ·exact fun _ h=>mem_sdiff.mpr ⟨h2 (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  ·rw [card_sdiff_of_subset h1,e.property,U.property]
 ·intro e he f hf eq
  apply Subtype.ext
  rw [←sdiff_union_of_subset (mem_filter.mp he).2.1,
      ←sdiff_union_of_subset (mem_filter.mp hf).2.1,eq]
 ·intro W hw
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hw
  have dj:Disjoint W U.val := disjoint_left.mpr fun _ h=>(mem_sdiff.mp (hsub h)).2
  have c:(W∪U.val).card=t := by
   rw [card_union_of_disjoint dj,hcard,U.property,Nat.sub_add_cancel hj]
  refine ⟨⟨W∪U.val,c⟩,mem_filter.mpr ⟨mem_univ _,subset_union_right,
   union_subset (hsub.trans sdiff_subset) sub⟩,?_⟩
  change (W∪U.val) \ U.val=W
  ext x
  simp only [mem_sdiff,mem_union]
  exact ⟨fun h=>h.1.resolve_right h.2,fun h=>⟨Or.inl h,disjoint_left.mp dj h⟩⟩
theorem an (U:Œ n j) (hj:j≤k):
 degree (univ:Ő n k) U.val=(n-j).choose (k-j) := by
 simpa [degree] using aS (t := k) U univ hj (subset_univ _)
theorem aG (n t:ℕ):Fintype.card (Œ n t)=N n t := by
 simp [N]
theorem dN (D:Ő n k) (U:Œ n j) (hj:j≤t):
 ∑e:Œ n t with U.val⊆e.val,degree D e.val=
  degree D U.val*L k t j := by
 simp only [degree,card_filter (fun T:Œ n k=>_)]
 rw [sum_comm]
 have inner (T:Œ n k):
  (∑e:Œ n t with U.val⊆e.val,if e.val⊆T.val then 1 else 0)=
    (if U.val⊆T.val then 1 else 0)*L k t j := by
  rw [←card_filter,filter_filter]
  by_cases hu:U.val⊆T.val
  ·rw [if_pos hu,one_mul,aS U T.val hj hu,T.property,L]
  ·rw [if_neg hu,zero_mul,card_eq_zero]
   exact eq_empty_of_forall_notMem fun e he=>hu
    ((mem_filter.mp he).2.1.trans (mem_filter.mp he).2.2)
 rw [sum_mul]
 exact sum_congr rfl fun T _=>inner T
theorem eC (D:Ő n k) (U:Œ n j) (hj:j≤t):
 degree (covered t D) U.val≤degree D U.val*L k t j := by
 rw [←dN D U hj]
 let A := (univ:Ő n t).filter fun e=>U.val⊆e.val
 have sub:((covered t D).filter fun e=>U.val⊆e.val)⊆A :=
  filter_subset_filter _ (subset_univ _)
 unfold degree
 apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>Nat.zero_le _)
 rw [←sum_const_nat (m := 1) (f := fun _=>1) (s := (covered t D).filter
  fun e=>U.val⊆e.val) (fun _ _=>rfl) |>.trans (Nat.mul_one _)]
 exact sum_le_sum fun _ h=>(mem_filter.mp (mem_filter.mp h).1).2
end ő
end
end
section
section
namespace ő
open Finset
noncomputable section
open scoped Classical
variable {n k t h m v J K κ:ℕ}
abbrev Candidate (k:ℕ) (e:Œ n t) := {T:Œ n k // e.val⊆T.val}
abbrev Lists (n k t m:ℕ) := (e:Œ n t)→Fin m→Candidate k e
def seen (x:Lists n k t m):Ő n k :=
 univ.biUnion fun e=>univ.image fun r=>(x e r).val
end
end ő
end
end
section
section
namespace ő
open Finset
noncomputable section
variable {n k t j v m J K:ℕ}
def ź (k:ℕ) (g:Œ n t→ℕ):Prop :=
 ∀j<t,∀U:Œ n j,L k t j∣∑e:Œ n t with U.val⊆e.val,g e
end
end ő
end
end
section
section
namespace ő
open Finset
noncomputable section
variable {n k t v j r J K:ℕ}
theorem gd (U:Œ n j) (hj:j≤k):
 degree (univ:Ő n k) U.val≤n^(k-j) := by
 rw [an U hj]
 exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
def bS (k:ℕ) (G:Ő n t):Ő n k :=
 G.biUnion fun e=>univ.filter fun T=>e.val⊆T.val
end
end ő
end
end
section
section
namespace ő.ŕ
open Finset
open scoped Classical
noncomputable section
variable {n k t κ M G:ℕ}
def aj (t κ M:ℕ) (p:Ő n k→Prop):Prop :=
 ∀m,n≤2^(κ*m)→
  n^M*(univ.filter fun x:Lists n k t m=>¬p (seen x)).card≤
    Fintype.card (Lists n k t m)
theorem aj.mono {P Q:Ő n k→Prop} (ok:aj t κ M P)
 (f:∀X,P X→Q X):aj t κ M Q := by
 intro m size
 refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (ok m size)
 intro x hx
 exact mem_filter.mpr ⟨mem_univ _,fun h=>(mem_filter.mp hx).2 (f _ h)⟩
def Fill (g:Œ n t→ℕ) (F X:Ő n k):Prop :=
 ∃P:Ő n k,Disjoint P F∧P⊆X∧∀e,degree P e.val=g e
end
end ő.ŕ
end
end
section
section
namespace ő.Request
open Finset
open scoped Classical
noncomputable section
variable {n k t A R:ℕ} {V W:Ő n t} {Q F:Ő n k}
theorem iC (hk:t<k) (hn:2*k≤n) (e:Œ n t):
 degree (univ:Ő n (k-1)) e.val*n≤B n k t*(2*k) := by
 rw [an e (by omega)]
 let r := k-1-t
 have eq:B n k t=(n-t).choose (r+1) := by
  unfold B d r
  rw [show k-t=k-1-t+1 by omega]
 rw [eq]
 change (n-t).choose r*n≤_
 calc
  _≤(n-t).choose r*(2*(n-t-r)) := Nat.mul_le_mul_left _ (by unfold r;omega)
  _=2*((n-t).choose (r+1)*(r+1)) := by rw [Nat.choose_succ_right_eq];ring
  _=(n-t).choose (r+1)*(2*(r+1)) := by ring
  _≤_ := Nat.mul_le_mul_left _ (by unfold r;omega)
end
end ő.Request
end
end
section
section
namespace ő.ϥ
open Finset
open scoped Classical
noncomputable section
variable {n k t:ℕ}
def root (ht:t≤k) (T:Œ n k):Œ n t :=
 let s := exists_subset_card_eq (s := T.val) (n := t) (T.property.symm▸ht)
 ⟨s.choose,s.choose_spec.2⟩
theorem mC (ht:t≤k) (T:Œ n k):(root ht T).val⊆T.val :=
 (exists_subset_card_eq (s := T.val) (n := t) (T.property.symm▸ht)).choose_spec.1
def mr (ht:t≤k) (e:Œ n t):Candidate k e ≃ Fin (B n k t) :=
 Fintype.equivFinOfCardEq (by
  unfold Candidate
  rw [Fintype.card_subtype]
  exact an e ht)
end
end ő.ϥ
end
end
section
section
namespace ő.Extension
open Finset Request
open scoped Classical
noncomputable section
variable {n k t A r C:ℕ} {P V W:Ő n t} {F Q:Ő n k} {e:Œ n t}
def nw (P:Ő n t) (e:Œ n t) (B:Œ n k) :=
 e.val⊆B.val∧∀f:Œ n t,f.val⊆B.val→f=e∨f∈P
def options (P:Ő n t) (F:Ő n k) (e:Œ n t) :=
 univ.filter fun B:Candidate k e=>B.val∉F∧nw P e B.val
def ϵ (C:ℕ) (P:Ő n t) (F:Ő n k) (e:Œ n t) :=
 n^d k t≤C*(options P F e).card
end
end ő.Extension
end
end
section
section
namespace ő.ŕ
open Finset Extension
open scoped Classical
noncomputable section
variable {n k t J C:ℕ} {P R W:Ő n t} {F X Q:Ő n k} {g:Œ n t→ℕ}
def Ŷ (W:Ő n t) (e:Œ n t) := if e∈W then 1 else 0
end
end ő.ŕ
end
end
section
section
namespace ő
open Finset
noncomputable section
open scoped Classical
variable {n k t h v u:ℕ} {p:ℝ}
def atom (p:ℝ) (M j:ℕ) := p^j*(1-p)^(M-j)
def bin (p:ℝ) (M j:ℕ) := atom p M j*(M.choose j:ℝ)
end
end ő
end
end
section
section
namespace ő
open Finset
noncomputable section
open scoped Classical
variable {α:Type} {A:Finset α} {p:ℝ} {f g:Finset α→Prop}
def pr (A:Finset α) (p:ℝ) (f:Finset α→Prop):ℝ :=
 ∑D∈A.powerset,if f D then atom p A.card D.card else 0
@[simp] theorem nN (p:ℝ) (f:Finset α→Prop):
 pr ∅ p f=if f ∅ then 1 else 0 := by simp [pr,atom]
theorem ϖ [DecidableEq α] {a:α} (ha:a∉A) (p:ℝ) (f:Finset α→Prop):
 pr (insert a A) p f=(1-p)*pr A p f+p*pr A p (fun D=>f (insert a D)) := by
 simp only [pr,sum_powerset_insert ha,card_insert_of_notMem ha,mul_sum]
 congr 1
 ·apply sum_congr rfl
  intro D hD
  have le := card_le_card (mem_powerset.mp hD)
  split
  ·rw [atom,atom,show A.card+1-D.card=A.card-D.card+1 by omega,pow_succ]
   ring
  ·simp
 ·apply sum_congr rfl
  intro D hD
  have na:a∉D := fun h=>ha (mem_powerset.mp hD h)
  split
  ·rw [atom,atom,card_insert_of_notMem na,pow_succ,Nat.add_sub_add_right]
   ring
  ·simp
theorem Ź (hp:0≤p) (hp':p≤1) (le:∀D⊆A,f D→ g D):
 pr A p f≤pr A p g := by
 apply sum_le_sum
 intro D hD
 have hw:0≤atom p A.card D.card :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)
 by_cases h:f D
 ·simp [h,le _ (mem_powerset.mp hD) h]
 ·simp only [if_neg h]
  split<;>first | assumption | exact le_rfl
theorem ic (eq:∀D⊆A,f D↔g D):pr A p f=pr A p g := by
 apply sum_congr rfl
 intro D hd
 simp only [eq D (mem_powerset.mp hd)]
@[simp] theorem gl (A:Finset α) (p:ℝ):pr A p (fun _=>True)=1 := by
  classical
  induction A using Finset.induction_on with
  | empty=>simp
  | @insert a A ha ih=>rw [ϖ ha];simpa only [ih] using
     (show (1-p)*1+p*1=(1:ℝ) by ring)
@[simp] theorem iS (A:Finset α) (p:ℝ):pr A p (fun _=>False)=0 := by
  simp [pr]
theorem a9 (hp:0≤p) (hp':p≤1) (A:Finset α) (f:Finset α→Prop):
 0≤pr A p f := (iS A p).symm.le.trans (Ź hp hp' (fun _ _ h=>h.elim))
theorem bT (A:Finset α) (p:ℝ) (f g:Finset α→Prop):
 pr A p f=pr A p (fun D=>f D∧g D)+pr A p (fun D=>f D∧¬g D) := by
 unfold pr
 rw [←sum_add_distrib]
 apply sum_congr rfl
 intro D _
 by_cases h:g D<;>simp [h]
theorem fj (A:Finset α) (p:ℝ) (f:Finset α→Prop):
 pr A p (fun D=>¬f D)=1-pr A p f := by
 have e := bT A p (fun _=>True) f
 simp only [true_and,gl] at e
 exact eq_sub_of_add_eq' e.symm
theorem Ϲ {ι:Type} (hp:0≤p) (hp':p≤1) (s:Finset ι)
 (g:ι→Finset α→Prop) (cover:∀D⊆A,f D→∃i∈s,g i D):
 pr A p f≤∑i∈s,pr A p (g i) := by
 unfold pr
 rw [sum_comm (s := s)]
 apply sum_le_sum
 intro D hD
 have hw:0≤atom p A.card D.card :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)
 have nn (i:ι) (_:i∈s):0≤ if g i D then atom p A.card D.card else 0 := by
  split<;>first | assumption | exact le_rfl
 split
 next h=>
  obtain ⟨i,hi,yes⟩ := cover D (mem_powerset.mp hD) h
  exact (if_pos yes).symm.le.trans (single_le_sum nn hi)
 next=>exact sum_nonneg nn
theorem au [DecidableEq α] (A:Finset α) (p:ℝ) (f g:Finset α→Prop)
 (sep:∀a∈A,(∀D,f (insert a D)↔f D)∨(∀D,g (insert a D)↔g D)):
 pr A p (fun D=>f D∧g D)=pr A p f*pr A p g := by
 induction A using Finset.induction_on generalizing f g with
 | empty=>by_cases hf:f ∅ <;>simp [hf]
 | @insert a A ha ih=>
   have rest := fun b (hb:b∈A)=>sep b (mem_insert_of_mem hb)
   have h1 := ih f g rest
   have h2 := ih (fun D=>f (insert a D)) (fun D=>g (insert a D)) (by
    intro b hb
    rcases rest b hb with h | h
    ·exact Or.inl fun D=>by rw [insert_comm];exact h _
    ·exact Or.inr fun D=>by rw [insert_comm];exact h _)
   rw [ϖ ha,ϖ ha p f,ϖ ha p g,h1,h2]
   rcases sep a (mem_insert_self _ _) with h | h
   ·rw [show (fun D=>f (insert a D))=f from funext fun D=>propext (h D)]
    ring
   ·rw [show (fun D=>g (insert a D))=g from funext fun D=>propext (h D)]
    ring
theorem lJ [DecidableEq α] (hp:0≤p) (hp':p≤1) (A:Finset α)
 (hf:Monotone f) (hg:Monotone g):
 pr A p f*pr A p g≤pr A p (fun D=>f D∧g D) := by
 induction A using Finset.induction_on generalizing f g with
 | empty=>by_cases h:f ∅ <;>simp [h]
 | @insert a A ha ih=>
   let F := fun D=>f (insert a D)
   let G := fun D=>g (insert a D)
   have h1 := ih hf hg
   have h2 := ih (f := F) (g := G) (fun _ _ h=>hf (insert_subset_insert a h))
    (fun _ _ h=>hg (insert_subset_insert a h))
   have hF:pr A p f≤pr A p F := Ź hp hp' fun D _=>hf (subset_insert _ D)
   have hG:pr A p g≤pr A p G := Ź hp hp' fun D _=>hg (subset_insert _ D)
   rw [ϖ ha,ϖ ha p g,ϖ ha]
   apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left h2 hp))
   have nn := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
    (mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hG))
   unfold F G at*
   linarith only [nn]
end
end ő
end
end
section
section
namespace ő.bY
open Finset Real
open scoped Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p β:ℝ}
def avoid (P:ι→Finset α→Prop) (S:Finset ι) (D:Finset α) :=
 ∀i∈S,¬P i D
def Step (A:Finset α) (p β:ℝ) (P:ι→Finset α→Prop)
    (S:Finset ι) (i:ι) :=
 pr A p (avoid P S)≤exp β*pr A p (avoid P (insert i S))
theorem iT (i:ι)
 (small:pr A p (fun D=>P i D∧avoid P S D)≤
   (1-exp (-β))*pr A p (avoid P S)):
 Step A p β P S i := by
 have eq := bT A p (avoid P S) (P i)
 have a:(fun D=>avoid P S D∧P i D)=(fun D=>P i D∧avoid P S D) :=
  funext fun _=>propext and_comm
 have b:(fun D=>avoid P S D∧¬P i D)=avoid P (insert i S) :=
  funext fun _=>by simp [avoid,and_comm]
 rw [a,b] at eq
 unfold Step
 apply (mul_le_mul_iff_right₀ (exp_pos (-β))).mp
 rw [←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul]
 linarith only [eq,small]
end
end ő.bY
end
end
section
section
namespace ő.bY
open Finset Real
open scoped Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p β:ℝ}
variable {R:ι→Finset α} {u₀:ℝ}
theorem jg (p:0≤β) (b:β≤1):β/2≤1-exp (-β) := by
 have h := mul_le_mul_of_nonneg_right (add_one_le_exp β) (exp_pos (-β)).le
 rw [←exp_add,add_neg_cancel,exp_zero] at h
 have cmp := mul_le_mul_of_nonneg_left (sub_nonneg.mpr b) p
 apply (mul_le_mul_iff_right₀ (show 0<β+1 by positivity)).mp
 linarith only [h,cmp]
end
end ő.bY
end
end
section
section
namespace ő.ϊ
open Finset bY Real
open scoped Classical
noncomputable section
variable {α ι:Type} [DecidableEq α] {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p:ℝ} {f g:Finset α→Prop}
def Up (a:α) (f:Finset α→Prop) := ∀D,f D→f (insert a D)
def Down (a:α) (f:Finset α→Prop) := ∀D,f (insert a D)→f D
def de (A:Finset α) (f g:Finset α→Prop) :=
 ∀a∈A,(Down a f∨Down a g)∧(Up a f∨Up a g)
theorem clamp {a b:α} (h:(Down b f∨Down b g)∧(Up b f∨Up b g)):
 let F := fun D=>f (insert a D)
 let G := fun D=>g (insert a D)
 (Down b F∨Down b G)∧(Up b F∨Up b G) := by
 have one {f:Finset α→Prop} (d:Down b f):Down b (fun D=>f (insert a D)) := by
  intro D;simpa only [insert_comm b a] using d (insert a D)
 have two {f:Finset α→Prop} (d:Up b f):Up b (fun D=>f (insert a D)) := by
  intro D;simpa only [insert_comm b a] using d (insert a D)
 exact ⟨h.1.imp one one,h.2.imp two two⟩
theorem sign {a:α} (hp:0≤p) (hp':p≤1)
 (d:(Down a f∨Down a g)∧(Up a f∨Up a g)):
 (pr A p (fun D=>f (insert a D))-pr A p f)*
 (pr A p (fun D=>g (insert a D))-pr A p g)≤0 := by
 have one {f:Finset α→Prop} (h:Down a f):
  pr A p (fun D=>f (insert a D))-pr A p f≤0 :=
  sub_nonpos.mpr (Ź hp hp' fun D _=>h D)
 have two {f:Finset α→Prop} (h:Up a f):
  0≤pr A p (fun D=>f (insert a D))-pr A p f :=
  sub_nonneg.mpr (Ź hp hp' fun D _=>h D)
 rcases d with ⟨q|q,r|r⟩
 ·rw [le_antisymm (one q) (two r),zero_mul]
 ·exact mul_nonpos_of_nonpos_of_nonneg (one q) (two r)
 ·exact mul_nonpos_of_nonneg_of_nonpos (two r) (one q)
 rw [le_antisymm (one q) (two r),mul_zero]
theorem opposite (hp:0≤p) (hp':p≤1) (a:de A f g):
 pr A p (fun D=>f D∧g D)≤pr A p f*pr A p g := by
 induction A using Finset.induction_on generalizing f g with
 | empty=>by_cases h:f ∅ <;>simp [h]
 | @insert x A no ih=>
   have b:de A f g := fun i m=>a i (mem_insert_of_mem m)
   have c:de A (fun D=>f (insert x D)) (fun D=>g (insert x D)) :=
    fun i m=>clamp (b i m)
   rw [ϖ no,ϖ no p f,ϖ no p g]
   apply (add_le_add (mul_le_mul_of_nonneg_left (ih b) (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left (ih c) hp)).trans
   have e := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp (sub_nonneg.mpr hp'))
    (sign (A := A) hp hp' (a x (mem_insert_self _ _)))
   linarith only [e]
def fy (f:Finset α→Prop) (X Y:Finset α) :=
 (∀a∉X,Down a f)∧(∀a∉Y,Up a f)
theorem gZ {X Y:Finset α} {R B:ι→Finset α} (pf:fy f X Y)
 (cz:∀i∈I,fy (P i) (R i) (B i))
 (s:S⊆I) (free:∀i∈S,Disjoint X (B i)∧Disjoint Y (R i)):
 de A f (avoid P S) := by
 intro a _
 constructor
 ·by_cases h:a∈X
  ·exact Or.inr fun D g i m v=>
    g i m ((cz i (s m)).2 a (disjoint_left.mp (free i m).1 h) D v)
  exact Or.inl (pf.1 a h)
 by_cases h:a∈Y
 ·exact Or.inr fun D g i m v=>
   g i m ((cz i (s m)).1 a (disjoint_left.mp (free i m).2 h) D v)
 exact Or.inl (pf.2 a h)
end
end ő.ϊ
end
end
section
section
namespace ő.ϊ
open Finset bY Real
open scoped Classical
noncomputable section
variable {α ι:Type} [DecidableEq α] {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p:ℝ} {f g:Finset α→Prop}
variable {R B:ι→Finset α} {b:ι→ℝ} {u v:ℝ}
omit [DecidableEq α] in
theorem add (sub:S⊆T)
 (step:∀U,U⊂T→∀i∈T,i∉U→Step A p (b i) P U i):
 pr A p (avoid P S)≤exp (∑i∈T \ S,b i)*pr A p (avoid P T) := by
 induction T using Finset.strongInductionOn with
 | _ T ih=>
   by_cases eq:S=T
   ·subst T;simp
   obtain ⟨i,hi,out⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
   have lt := erase_ssubset hi
   have inc := subset_erase.mpr ⟨sub,out⟩
   have pay := ih _ lt inc fun U m j h n=>
    step U (ssubset_trans m lt) j (mem_of_mem_erase h) n
   have one := step _ lt i hi (notMem_erase _ _)
   rw [Step,insert_erase hi] at one
   apply pay.trans
   apply (mul_le_mul_of_nonneg_left one (exp_pos _).le).trans_eq
   have eq:T \ S=insert i (T.erase i \ S) := by
    ext x
    by_cases h:x=i
    ·simp [h,hi,out]
    simp [h]
   rw [←mul_assoc,←exp_add,eq,sum_insert (by simp),add_comm]
theorem coordinate (I:Finset ι) (R:ι→Finset α) (X:Finset α)
 (pos:∀i∈I,0≤b i)
 (Š:∀x,∑i∈I with x∈R i,b i≤u):
 ∑i∈I with ¬Disjoint X (R i),b i≤u*X.card := by
 calc
  _≤∑i∈I,∑x∈X with x∈R i,b i := by
   rw [sum_filter]
   apply sum_le_sum
   intro i hi
   split
   next h=>
    obtain ⟨x,m,r⟩ := not_disjoint_iff.mp h
    exact single_le_sum (fun _ _=>pos i hi) (mem_filter.mpr ⟨m,r⟩)
   exact sum_nonneg fun _ _=>pos _ hi
  _≤_ := by
   simp_rw [sum_filter]
   rw [sum_comm]
   have c := sum_le_sum (s := X) fun x _=>Š x
   simpa only [sum_filter,sum_const,nsmul_eq_mul,mul_comm u] using c
structure aI (I:Finset ι) (P:ι→Finset α→Prop) (R B:ι→Finset α)
 (b:ι→ℝ) (u v:ℝ):Prop where
 pos:∀i∈I,0≤b i
 cz:∀i∈I,fy (P i) (R i) (B i)
 yes:∀x,∑i∈I with x∈R i,b i≤u
 no:∀x,∑i∈I with x∈B i,b i≤v
theorem aI.test (d:aI I P R B b u v) (hp:0≤p) (hp':p≤1) (s:S⊆I)
 (step:∀U,U⊂S→∀i∈S,i∉U→Step A p (b i) P U i)
 {X Y:Finset α} (pol:fy f X Y):
 pr A p (fun D=>f D∧avoid P S D)≤
  pr A p f*exp (v*X.card+u*Y.card)*pr A p (avoid P S) := by
 let T := S.filter fun i=>Disjoint X (B i)∧Disjoint Y (R i)
 let N := I.filter fun i=>¬Disjoint X (B i)
 let J := I.filter fun i=>¬Disjoint Y (R i)
 have inc:S \ T⊆N∪J := by
  intro i hi
  obtain ⟨m,no⟩ := mem_sdiff.mp hi
  by_cases h:Disjoint X (B i)
  ·exact mem_union_right _ (mem_filter.mpr ⟨s m,fun a=>no (mem_filter.mpr ⟨m,h,a⟩)⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨s m,h⟩)
 have ub:N∪J⊆I := union_subset (filter_subset _ _) (filter_subset _ _)
 have pay:∑i∈S \ T,b i≤v*X.card+u*Y.card := by
  apply (sum_le_sum_of_subset_of_nonneg inc (fun i m _=>d.pos i (ub m))).trans
  apply le_trans _ (add_le_add (coordinate I B X d.pos d.no) (coordinate I R Y d.pos d.yes))
  have z:0≤∑i∈N∩J,b i :=
   sum_nonneg fun i h=>d.pos i (mem_filter.mp (mem_inter.mp h).1).1
  exact (le_add_of_nonneg_right z).trans_eq sum_union_inter
 have sub:T⊆S := filter_subset _ _
 have e := gZ (A := A) pol d.cz (sub.trans s) (fun _ h=>(mem_filter.mp h).2)
 apply (Ź hp hp' (g := fun D=>f D∧avoid P T D)
  (fun _ _ h=>⟨h.1,fun i m=>h.2 _ (sub m)⟩)).trans
 apply (opposite hp hp' e).trans
 rw [mul_assoc]
 exact mul_le_mul_of_nonneg_left ((add sub step).trans
  (mul_le_mul_of_nonneg_right (exp_le_exp.mpr pay) (a9 hp hp' _ _)))
  (a9 hp hp' _ _)
end
end ő.ϊ
end
end
section
section
namespace ő.ϊ
open Finset bY Real
open scoped Classical
noncomputable section
variable {α ι:Type} [DecidableEq α] {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p:ℝ} {f g:Finset α→Prop}
variable {R B:ι→Finset α} {b:ι→ℝ} {u v:ℝ}
def ϴ (A:Finset α) (p:ℝ) (I:Finset ι)
    (P:ι→Finset α→Prop) (R B:ι→Finset α) (b:ι→ℝ) (u v:ℝ) :=
 ∀i∈I,b i≤1∧
  2*pr A p (P i)*exp (v*(R i).card+u*(B i).card)≤b i
theorem aI.step (d:aI I P R B b u v) (hp:0≤p) (hp':p≤1)
 (Ş:ϴ A p I P R B b u v) (s:S⊆I)
 (i:ι) (m:i∈I) (_out:i∉S):Step A p (b i) P S i := by
 induction S using Finset.strongInductionOn generalizing i with
 | _ S ih=>
   apply iT
   apply (d.test hp hp' s _ (d.cz _ m)).trans
   ·apply mul_le_mul_of_nonneg_right _ (a9 hp hp' _ _)
    apply le_trans _ (jg (d.pos _ m) (Ş i m).1)
    linarith only [(Ş i m).2]
   exact fun U h j hj nj=>ih U h ((Finset.ssubset_iff_subset_ne.mp h).1.trans s)
    _ (s hj) nj
theorem aI.positive (d:aI I P R B b u v) (hp:0≤p) (hp':p≤1)
 (Ş:ϴ A p I P R B b u v):0<pr A p (avoid P I) := by
 have cmp := add (empty_subset I) (fun _ h i m out=>
  d.step hp hp' Ş (Finset.ssubset_iff_subset_ne.mp h).1 i m out)
 have a:avoid P ∅ =fun _=>True := funext fun _=>by simp [avoid]
 rw [a,gl] at cmp
 exact pos_of_mul_pos_right (zero_lt_one.trans_le cmp) (exp_pos _).le
theorem aI.nB (d:aI I P R B b u v) (hp:0≤p) (hp':p≤1)
 (Ş:ϴ A p I P R B b u v):∃D⊆A,avoid P I D := by
 by_contra! no
 have z:pr A p (avoid P I)=0 := sum_eq_zero fun D h=>
  if_neg (no D (mem_powerset.mp h))
 exact (d.positive hp hp' Ş).ne' z
end
end ő.ϊ
end
end
section
section
namespace ő.ť
open Finset
open scoped Classical
noncomputable section
variable {n k t j D A:ℕ} {G:Ő n t} {F:Ő n k}
variable {X:Finset (Finset (Fin n))} {V S:Finset (Fin n)}
def Ű (G:Ő n t) (F:Ő n k) :=
 univ.filter fun T:Œ n k=>T∉F∧∀e:Œ n t,e.val⊆T.val→e∈G
end
end ő.ť
end
end
section
section
namespace ő.Ŗ
open Finset
open scoped Classical
noncomputable section
variable {n k t h C:ℕ} {e f r:Œ n t} {E:Ő n t}
 {G X:Ő n k} {R:Œ n t→Ő n k}
def star (X:Ő n k) (e:Œ n t) := X.filter fun T=>e.val⊆T.val
def ϫ (G:Ő n k) (e r:Œ n t) := (star G e).filter fun T=>r.val⊆T.val
def ϻ (C t:ℕ) (X:Ő n k) :=
 ∀e r:Œ n t,e≠r→(ϫ X e r).card≤C
theorem fw (G:Ő n k):(covered t G).card≤G.card*b k t := by
 let z:Œ n 0 := ⟨∅,rfl⟩
 simpa [z,degree,L,b] using eC (t := t) G z (Nat.zero_le _)
end
end ő.Ŗ
end
end
section
section
namespace ő.ũ
open Finset ť
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Ő n t} {F:Ő n k} {w:Œ n k→ℝ}
open Real
variable {s:ℕ} {X:Ő n k} {E:Ő n t} {e:Œ n t}
theorem ř:e∈covered t X↔∃T∈X,e.val⊆T.val := by
 rw [covered,mem_filter,and_iff_right (mem_univ _),degree,card_pos]
 exact ⟨fun ⟨T,h⟩=>⟨T,(mem_filter.mp h).1,(mem_filter.mp h).2⟩,
  fun ⟨T,h,u⟩=>⟨T,mem_filter.mpr ⟨h,u⟩⟩⟩
theorem aK {Y:Ő n k} (h:X⊆Y):covered t X⊆covered t Y := by
 intro f hf
 obtain ⟨T,hT,hf⟩ := ř.mp hf
 exact ř.mpr ⟨T,h hT,hf⟩
end
end ő.ũ
end
end
section
section
namespace ő.ũ
open Finset ť
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Ő n t} {F:Ő n k} {w:Œ n k→ℝ}
open Real
theorem gV (l:ℕ):((2^l:ℕ):ℝ)≤exp l := by
 have le:(2:ℝ)≤exp 1 := by linarith [Real.add_one_le_exp 1]
 have eq := exp_nat_mul 1 l
 rw [mul_one] at eq
 rw [eq,Nat.cast_pow,Nat.cast_ofNat]
 exact pow_le_pow_left₀ (by norm_num) le _
end
end ő.ũ
end
end
section
section
namespace ő.ũ
open Finset ť
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Ő n t} {F:Ő n k} {w:Œ n k→ℝ}
open Real
variable {κ M s:ℕ} {a:ℝ}
theorem lm (pn:0<n) (sz:n≤2^(κ*m)):
 log n≤(κ:ℝ)*m := by
 apply (log_le_iff_le_exp (Nat.cast_pos.mpr pn)).mpr
 rw [←Nat.cast_mul]
 exact (Nat.cast_le.mpr sz).trans (gV _)
end
end ő.ũ
end
end
section
section
namespace ő
open Finset
noncomputable section
variable {n k t h v:ℕ}
def cO (M v:ℕ) (p:ℝ) := ∑j∈range v,bin p M j
end
end ő
end
end
section
section
namespace ő
open Finset Real
open scoped Classical
noncomputable section
variable {α:Type} {p:ℝ} {M h v:ℕ}
theorem lP (A:Finset α) (p:ℝ) (q:α→Prop) [DecidablePred q]
 (f:Finset α→Prop):
 pr A p (fun D=>f (D.filter q))=pr (A.filter q) p f := by
 classical
 induction A using Finset.induction_on generalizing f with
 | empty=>simp
 | @insert a A ha ih=>
   rw [ϖ ha,filter_insert]
   by_cases h:q a
   ·rw [if_pos h,ϖ (show a∉A.filter q from fun h=>ha (mem_filter.mp h).1)]
    simp only [filter_insert,h,ite_true,ih]
    rw [ih (fun D=>f (insert a D))]
   ·simp only [filter_insert,h,ite_false,ih]
    ring
theorem nk (A:Finset α) (p:ℝ) (v:ℕ):
 pr A p (fun D=>D.card<v)=cO A.card v p := by
 unfold cO
 have eqP:pr A p (fun D=>D.card<v)=
  ∑D∈A.powerset,if D.card<v then atom p A.card D.card else 0 := by
  apply sum_congr rfl
  intro D _
  by_cases h:D.card<v<;>simp [h]
 rw [eqP,sum_powerset_apply_card (x := A) (fun i=>if i<v then atom p A.card i else 0)]
 have eq (j:ℕ):A.card.choose j•(if j<v then atom p A.card j else 0)=
  if j<v then bin p A.card j else 0 := by
  split<;>simp [bin,nsmul_eq_mul,mul_comm]
 simp_rw [eq]
 rw [←sum_filter]
 apply sum_subset
 ·exact fun _ h=>mem_range.mpr (mem_filter.mp h).2
 ·intro j hj hn
  have h:A.card<j := by
   have h':¬j<A.card+1 := fun lt=>
    hn (mem_filter.mpr ⟨mem_range.mpr lt,mem_range.mp hj⟩)
   omega
  simp [bin,Nat.choose_eq_zero_of_lt h]
theorem mL (A:Finset α) (p:ℝ) (q:α→Prop) [DecidablePred q] (v:ℕ):
 pr A p (fun D=>(D.filter q).card<v)=cO (A.filter q).card v p := by
 rw [lP A p q (fun D=>D.card<v),nk]
theorem nl (A:Finset α) (p:ℝ) (q:α→Prop) [DecidablePred q]:
 pr A p (fun D=>(D.filter q).card=0)=(1-p)^(A.filter q).card := by
 simpa [cO,bin,atom,Nat.lt_one_iff] using mL A p q 1
end
end ő
end
end
section
section
namespace ő
open Finset
noncomputable section
variable {n k t v:ℕ} {p δ:ℝ} {A:Ő n k} {s:Ő n t}
def aX (A:Ő n k) (e f:Œ n t) :=
 (A.filter fun T=>e.val⊆T.val∧f.val⊆T.val).card
end
end ő
end
end
section
section
namespace ő
open Filter Topology Real Asymptotics
noncomputable section
variable {k t:ℕ}
def dn (t n:ℕ) := log (N n t)
theorem gG (ht:1≤t):Tendsto (fun n=>N n t) atTop atTop := by
 refine tendsto_atTop.2 fun b=>eventually_atTop.mpr ⟨b+t,?_⟩
 exact fun n hn=>(cG b t ht).trans (Nat.choose_le_choose _ hn)
theorem d7 (ht:1≤t):Tendsto (dn t) atTop atTop :=
 tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (gG ht))
theorem gh (hk:t<k) (ht:1≤t) (j:ℕ):
 Tendsto (fun n=>dn t n^j/(B n k t:ℝ)) atTop (𝓝 0) := by
 have upper:Tendsto (fun n:ℕ=>((t:ℝ)*log n)^j/((n:ℝ)-k)) atTop (𝓝 0) := by
  have lim := ((tendsto_pow_log_div_mul_add_atTop 1 (-(k:ℝ)) j one_ne_zero).comp
   (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((t:ℝ)^j)
  simpa only [Function.comp_def,one_mul,←sub_eq_add_neg,mul_pow,mul_div_assoc,mul_zero] using lim
 refine squeeze_zero' ?_ ?_ upper
 ·filter_upwards [(d7 ht).eventually (eventually_ge_atTop 0)] with n hn
  exact div_nonneg (pow_nonneg hn _) (Nat.cast_nonneg _)
 filter_upwards [eventually_gt_atTop k,(gG ht).eventually (eventually_ge_atTop 1),
  (d7 ht).eventually (eventually_ge_atTop 0)] with n hn hN hl
 have np:0<(n:ℝ)-k := sub_pos.mpr (Nat.cast_lt.mpr hn)
 have b:(n:ℝ)-k≤B n k t := by
  rw [←Nat.cast_sub hn.le,Nat.cast_le]
  unfold B d
  exact (cG (n-k) (k-t) (by omega)).trans (Nat.choose_le_choose _ (by omega))
 have logle:dn t n≤(t:ℝ)*log n := by
  rw [←log_pow]
  apply Real.log_le_log (Nat.cast_pos.mpr hN)
  rw [←Nat.cast_pow,Nat.cast_le]
  exact Nat.choose_le_pow n t
 exact (div_le_div_of_nonneg_left (pow_nonneg hl j) np b).trans
  (div_le_div_of_nonneg_right (pow_le_pow_left₀ hl logle _) np.le)
theorem ir (j:ℕ):
 Tendsto (fun r:ℕ=>(r.choose j:ℝ)/(r:ℝ)^j) atTop (𝓝 (1/(j.factorial:ℝ))) := by
 have nz: ∀ᶠ r:ℕ in atTop,(r:ℝ)^j/(j.factorial:ℝ)≠0 := by
  filter_upwards [eventually_gt_atTop 0] with r hr
  positivity
 have eq := (isEquivalent_iff_tendsto_one nz).mp (isEquivalent_choose j)
 apply (eq.div_const (j.factorial:ℝ)).congr'
 filter_upwards [eventually_gt_atTop 0] with r hr
 simp only [Pi.div_apply]
 have pos:(0:ℝ)<j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
 field_simp
end
end ő
end
end
section
section
namespace ő
open Finset Real Filter Topology
noncomputable section
variable {n k t h v:ℕ} {p M:ℝ}
theorem dW (A:Ő n k) {e f:Œ n t} (hne:e≠f)
 (hk:t<k) (hn:k≤n):
 (n-t)*aX A e f≤B n k t*d k t := by
 have ns:¬f.val⊆e.val := fun h=>hne (Subtype.ext (eq_of_subset_of_card_le
  h (by rw [e.property,f.property])).symm)
 obtain ⟨x,hx,hxe⟩ := not_subset.mp ns
 let U:Œ n (t+1) := ⟨insert x e.val,by rw [card_insert_of_notMem hxe,e.property]⟩
 have sub:aX A e f≤degree (univ:Ő n k) U.val := by
  apply card_le_card
  intro T hT
  obtain ⟨_,he,hf⟩ := mem_filter.mp hT
  exact mem_filter.mpr ⟨mem_univ _,insert_subset (hf hx) he⟩
 rw [an U hk] at sub
 apply (Nat.mul_le_mul_left _ sub).trans
 have eq := Nat.add_one_mul_choose_eq (n-(t+1)) (k-(t+1))
 rw [show n-(t+1)+1=n-t by omega,show k-(t+1)+1=k-t by omega] at eq
 exact eq.le
end
end ő
end
end
section
section
namespace ő.cI
open Finset ť ũ ŕ Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Ő n t} {F:Ő n k} {w:Œ n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Ő n t} {Q:Ő n k} {v:Œ n t}
def fN (U:Œ n (k-1)) (t:ℕ) := U.val.powersetCard (t-1)
def extras (V:Ő n t) (U:Œ n (k-1)) :=
 (fN U t).biUnion fun S=>(V.filter fun e=>S⊆e.val).image fun e=>U.val∪e.val
theorem ia (V:Ő n t) (U:Œ n (k-1)):
 (extras V U).card≤2^k*delta (t-1) V := by
 apply card_biUnion_le.trans
 have one (S) (h:S∈fN U t):
  ((V.filter fun e=>S⊆e.val).image fun e=>U.val∪e.val).card≤delta (t-1) V :=
  card_image_le.trans (Ť V (⟨S,(mem_powersetCard.mp h).2⟩:Œ n (t-1)))
 apply (sum_le_sum one).trans
 rw [sum_const,Nat.nsmul_eq_mul,fN,card_powersetCard,U.property]
 exact Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans
  (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
theorem kc (k:ℕ) (out:v∉V):
 degree (bS k V) v.val≤
  degree (univ:Ő n (k-1)) v.val*(2^k*delta (t-1) V) := by
 let D := (univ:Ő n (k-1)).filter fun U=>v.val⊆U.val
 have b:degree (bS k V) v.val≤(D.biUnion (extras V)).card := by
  apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ h=>Subtype.ext h)
  intro T ht
  obtain ⟨hT,hv⟩ := mem_filter.mp ht
  obtain ⟨e,he,hh⟩ := mem_biUnion.mp hT
  have et := (mem_filter.mp hh).2
  have ne:¬e.val⊆v.val := fun sub=>out ((Subtype.ext
   (eq_of_subset_of_card_le sub (by rw [v.property,e.property])):e=v)▸he)
  obtain ⟨i,hi,ni⟩ := not_subset.mp ne
  let U:Œ n (k-1) := ⟨T.val.erase i,by rw [card_erase_of_mem (et hi),T.property]⟩
  have du:U∈D := mem_filter.mpr ⟨mem_univ _,subset_erase.mpr ⟨hv,ni⟩⟩
  have hp:e.val.erase i∈fN U t :=
   mem_powersetCard.mpr ⟨erase_subset_erase i et,by rw [card_erase_of_mem hi,e.property]⟩
  refine mem_biUnion.mpr ⟨U,du,mem_biUnion.mpr ⟨_,hp,mem_image.mpr
   ⟨e,mem_filter.mpr ⟨he,erase_subset _ _⟩,?_⟩⟩⟩
  apply Subset.antisymm (union_subset (erase_subset _ _) et)
  intro j hj
  by_cases ji:j=i
  ·exact mem_union_right _ (ji.symm▸hi)
  exact mem_union_left _ (mem_erase.mpr ⟨ji,hj⟩)
 apply b.trans
 apply card_biUnion_le.trans
 apply (sum_le_sum fun U _=>ia V U).trans
 rw [sum_const,Nat.nsmul_eq_mul]
 exact le_rfl
end
end ő.cI
end
end
section
section
namespace ő.ž
open Finset Real
open scoped Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p β:ℝ}
def mean (A:Finset α) (p:ℝ) (f:Finset α→ℝ) :=
 ∑D∈A.powerset,atom p A.card D.card*f D
variable {f g:Finset α→ℝ}
theorem linear (A:Finset α) (p c:ℝ) (f:Finset α→ℝ):
 mean A p (fun D=>c*f D)=c*mean A p f := by
 simp only [mean,mul_sum]
 exact sum_congr rfl fun _ _=>mul_left_comm _ _ _
theorem indicator (A:Finset α) (p:ℝ) (f:Finset α→Prop) [DecidablePred f]:
 mean A p (fun D=>if f D then 1 else 0)=pr A p f := by
 unfold mean pr
 exact sum_congr rfl fun D _=>by by_cases h:f D<;>simp [h]
theorem constant (A:Finset α) (p c:ℝ):mean A p (fun _=>c)=c := by
 have one:mean A p (fun _=>1)=1 := by simpa using indicator A p (fun _=>True)
 simpa [one] using linear A p c (fun _=>1)
theorem mono (hp:0≤p) (hp':p≤1) (le:∀D⊆A,f D≤g D):
 mean A p f≤ mean A p g := by
 exact sum_le_sum fun D h=>mul_le_mul_of_nonneg_left (le D (mem_powerset.mp h))
  (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))
theorem plus (A:Finset α) (p:ℝ) (f g:Finset α→ℝ):
 mean A p (fun D=>f D+g D)=mean A p f+mean A p g := by
 simp only [mean,mul_add,sum_add_distrib]
theorem bD (A:Finset α) (p:ℝ) (S:Finset ι) (f:ι→Finset α→ℝ):
 mean A p (fun D=>∑i∈S,f i D)=∑i∈S,mean A p (f i) := by
 unfold mean
 simp only [mul_sum]
 rw [sum_comm]
theorem bh {x:α} (hx:x∉A) (p:ℝ) (f:Finset α→ℝ):
 mean (insert x A) p f=(1-p)*mean A p f+p*mean A p (fun D=>f (insert x D)) := by
 simp only [mean,sum_powerset_insert hx,card_insert_of_notMem hx,mul_sum]
 congr 1
 ·apply sum_congr rfl
  intro D hD
  have le := card_le_card (mem_powerset.mp hD)
  rw [atom,atom,show A.card+1-D.card=A.card-D.card+1 by omega,pow_succ]
  ring
 apply sum_congr rfl
 intro D hD
 have out:x∉D := fun h=>hx (mem_powerset.mp hD h)
 rw [card_insert_of_notMem out,atom,atom,Nat.add_sub_add_right,pow_succ]
 ring
end
end ő.ž
end
end
section
section
namespace ő.ž
open Finset Real
open scoped Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p β:ℝ}
variable {f:Finset α→ℝ} {c:α→ℝ}
theorem mo {d y x:ℝ} (hp:0≤p) (close: |y-x| ≤d) (le:d≤1):
 (1-p)*exp x+p*exp y≤exp ((1-p)*x+p*y+p*d^2) := by
 have t := (abs_le.mp (abs_exp_sub_one_sub_id_le (close.trans le))).2
 have sq:(y-x)^2≤d^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) close 2
 have h:1-p+p*exp (y-x)≤exp (p*(y-x+d^2)) := by
  apply le_trans _ (add_one_le_exp _)
  have q:exp (y-x)≤(y-x+d^2)+1 := by linarith only [t,sq]
  linarith only [mul_le_mul_of_nonneg_left q hp]
 have z := mul_le_mul_of_nonneg_right h (exp_pos x).le
 rw [add_mul,mul_assoc,←exp_add,sub_add_cancel,←exp_add] at z
 exact z.trans_eq (congrArg exp (by ring))
def dh (A:Finset α) (c:α→ℝ) (f:Finset α→ℝ) :=
 ∀x∈A,∀D,|f (insert x D)-f D| ≤c x
theorem g3 {g:Finset α→ℝ} {d:ℝ}
 (hp:0≤p) (hp':p≤1) (close:∀D,|g D-f D| ≤d):
 |mean A p g-mean A p f| ≤d := by
 have upper:mean A p g≤ mean A p (fun D=>f D+d) :=
  mono hp hp' fun D _=>by linarith [(abs_le.mp (close D)).2]
 have lower:mean A p f≤ mean A p (fun D=>g D+d) :=
  mono hp hp' fun D _=>by linarith [(abs_le.mp (close D)).1]
 rw [plus,constant] at upper lower
 exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem bounded (hp:0≤p) (hp':p≤1)
 (close:dh A c f) (small:∀x∈A,c x≤1):
 mean A p (fun D=>exp (f D))≤exp (mean A p f+∑x∈A,p*(c x)^2) := by
 induction A using Finset.induction_on generalizing f with
 | empty=>simp [mean,atom]
 | @insert x A hx ih=>
   let g := fun D=>f (insert x D)
   have size := fun y (hy:y∈A)=>small y (mem_insert_of_mem hy)
   have rest:dh A c f := fun y hy=>close y (mem_insert_of_mem hy)
   have other:dh A c g := by
    intro y hy D
    unfold g
    rw [insert_comm]
    exact rest y hy _
   have lo := ih rest size
   have hi := ih other size
   have pay := mo hp (g3 (A := A) hp hp'
    (close x (mem_insert_self _ _))) (small x (mem_insert_self _ _))
   rw [bh hx,bh hx,sum_insert hx,add_comm (p*c x^2)]
   apply (add_le_add (mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left hi hp)).trans
   rw [exp_add,exp_add (mean A p g),←mul_assoc,←mul_assoc,←add_mul]
   apply (mul_le_mul_of_nonneg_right pay (exp_pos _).le).trans_eq
   rw [←exp_add]
   congr 1;ring
end
end ő.ž
end
end
section
section
namespace ő.ž
open Finset Real
open scoped Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p β:ℝ}
variable {f:Finset α→ℝ} {c:α→ℝ}
variable {V:Finset α} {d a z:ℝ}
def ao (V:Finset α) (d:ℝ) (f:Finset α→ℝ) :=
 ∀x D,|f (insert x D)-f D| ≤ if x∈V then d else 0
theorem moment (hp:0≤p) (hp':p≤1) (sub:V⊆A)
 (h:ao V d f) (scale: |a| *d≤1):
 mean A p (fun D=>exp (a*f D))≤
  exp (a*mean A p f+V.card*(p*(|a| *d)^2)) := by
 let c := fun x=>if x∈V then |a| *d else 0
 have le:dh A c (fun D=>a*f D) := by
  intro x _ D
  rw [←mul_sub,abs_mul]
  apply (mul_le_mul_of_nonneg_left (h x D) (abs_nonneg a)).trans_eq
  unfold c
  split<;>simp
 have short:∀x∈A,c x≤1 := fun x _=>by unfold c;split<;>simp [scale]
 have eq:∑x∈A,p*c x^2=V.card*(p*(|a| *d)^2) := by
  have point (x):p*c x^2=if x∈V then p*(|a| *d)^2 else 0 := by
   unfold c;split<;>simp
  simp only [point,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,
   nsmul_eq_mul]
 exact (bounded hp hp' le short).trans_eq (by rw [linear,eq])
theorem h4 (hp:0≤p) (hp':p≤1) (sub:V⊆A)
 (h:ao V d f) (scale: |a| *d≤1) (z:ℝ):
 pr A p (fun D=>z≤a*(f D-mean A p f))≤
  exp (V.card*(p*(|a| *d)^2)-z) := by
 let P := fun D=>z≤a*(f D-mean A p f)
 let c := a*mean A p f+z
 have high:exp c*pr A p P≤ mean A p (fun D=>exp (a*f D)) := by
  rw [←indicator,←linear]
  apply mono hp hp'
  intro D _
  split
  ·rename_i hd
   unfold P at hd
   rw [mul_one]
   exact exp_le_exp.mpr (by unfold c;linarith only [hd])
  rw [mul_zero];exact (exp_pos _).le
 apply (mul_le_mul_iff_right₀ (exp_pos c)).mp
 apply (high.trans (moment hp hp' sub h scale)).trans_eq
 rw [←exp_add]
 congr 1;unfold c;ring
theorem lr (hp:0≤p) (hp':p≤1) (sub:V⊆A)
 (h:ao V d f) (pa:0≤a) (scale:a*d≤1) (z:ℝ):
 pr A p (fun D=>z≤ |f D-mean A p f|)≤
  2*exp (V.card*(p*(a*d)^2)-a*z) := by
 let P := fun (b:Bool) D=>a*z≤(if b then a else -a)*(f D-mean A p f)
 have each (b) (_:b∈univ):
  pr A p (P b)≤exp (V.card*(p*(a*d)^2)-a*z) := by
  have eq: |if b then a else -a| =a := by cases b<;>simp [abs_of_nonneg pa]
  have t := h4 (a := if b then a else -a) hp hp' sub h (by rw [eq];exact scale) (a*z)
  rw [eq] at t
  exact t
 apply (Ϲ hp hp' univ P ?_).trans
 ·apply (sum_le_sum each).trans_eq
  simp
 intro D _ e
 by_cases neg:0≤f D-mean A p f
 ·rw [abs_of_nonneg neg] at e
  exact ⟨true,mem_univ _,mul_le_mul_of_nonneg_left e pa⟩
 rw [abs_of_neg (lt_of_not_ge neg)] at e
 exact ⟨false,mem_univ _,by simpa only [P,Bool.false_eq_true,ite_false,neg_mul,mul_neg] using mul_le_mul_of_nonneg_left e pa⟩
end
end ő.ž
end
end
section
section
namespace ő.eo
open Finset cI Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Œ n k}
 {G W:Ő n t} {F X:Ő n k} {v f:Œ n t} {i j:ι}
 {D ε θ δ p:ℝ}
theorem present (p:ℝ) (hi:i∈E):pr E p (fun A=>i∈A)=p := by
 have no:pr (E.erase i) p (fun A=>i∈A)=0 :=
  (ic (g := fun _=>False) (fun A h=>iff_false_intro
    (fun ha=>notMem_erase i E (h ha)))).trans (iS _ _)
 rw [←insert_erase hi,ϖ (notMem_erase _ _),no]
 simp
theorem ca (p:ℝ) (sub:A⊆E):
 pr E p (fun S=>Disjoint A S)=(1-p)^A.card := by
 induction A using Finset.induction_on with
 | empty=>simp
 | @insert i A hi ih=>
   obtain ⟨mem,sub⟩ := insert_subset_iff.mp sub
   have one:pr E p (fun S=>i∉S)=1-p :=
    (fj E p (fun S=>i∈S)).trans (by rw [present p mem])
   simp only [disjoint_insert_left,card_insert_of_notMem hi,pow_succ']
   rw [au E p (fun S=>i∉S) (fun S=>Disjoint A S) ?_,one,ih sub]
   intro x _
   by_cases h:x=i
   ·exact Or.inr fun D=>by simp [h,disjoint_insert_right,hi]
   exact Or.inl fun D=>by simp [Ne.symm h]
end
end ő.eo
end
end
section
section
namespace ő.ϊ
open Finset bY Real
open scoped Classical
noncomputable section
variable {α ι:Type} [dα:DecidableEq α] {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p:ℝ} {f g:Finset α→Prop}
variable {V H:Finset α} {z:ℝ}
theorem ce (p:ℝ) (sub:H⊆A):
 pr A p (fun S=>H⊆S)=p^H.card := by
 induction H using Finset.induction_on with
 | empty=>simp
 | @insert i H hi ih=>
   obtain ⟨mem,sub⟩ := insert_subset_iff.mp sub
   simp only [insert_subset_iff,card_insert_of_notMem hi,pow_succ']
   rw [au A p (fun S=>i∈S) (fun S=>H⊆S) ?_,eo.present p mem,ih sub]
   intro x _
   by_cases h:x=i
   ·subst x
    exact Or.inr fun D=>⟨fun s j m=>(mem_insert.mp (s m)).resolve_left
     (fun eq=>hi (eq▸m)),fun s=>s.trans (subset_insert _ _)⟩
   exact Or.inl fun D=>by simp [Ne.symm h]
theorem average (p:ℝ) (sub:V⊆A):
 ž.mean A p (fun D=>((V∩D).card:ℝ))=V.card*p := by
 let f (i:α) (D:Finset α):ℝ := if i∈D then 1 else 0
 have eq (D:Finset α):((V∩D).card:ℝ)=∑i∈V,f i D := by
  simp [f]
 simp_rw [eq]
 rw [ž.bD]
 have one (i:α) (m:i∈V):ž.mean A p (f i)=p :=
  (ž.indicator A p (fun D=>i∈D)).trans (eo.present p (sub m))
 rw [sum_congr rfl one,sum_const,nsmul_eq_mul]
theorem cw {β:Type} (V:Finset β):ž.ao V 1 (fun D=>((V∩D).card:ℝ)) := by
 intro x D
 have a:V∩insert x D=if x∈V then insert x (V∩D) else V∩D := by
  ext y
  by_cases hx:x∈V<;>by_cases e:y=x<;>simp [hx,e]
 dsimp only
 rw [a]
 split
 ·by_cases m:x∈V∩D
  ·simp [insert_eq_of_mem m]
  simp [card_insert_of_notMem m]
 simp
theorem lN (hp:0≤p) (hp':p≤1) (sub:V⊆A)
 (h:2*z≤V.card*p):
 pr A p (fun D=>((V∩D).card:ℝ)<z)≤exp (-(V.card*p)/16) := by
 have one:ž.ao V 1 (fun D=>((V∩D).card:ℝ)) := by
  rw [show dα=
   (fun a b=>Classical.propDecidable (a=b)) from Subsingleton.elim _ _]
  exact cw V
 have b := ž.h4 hp hp' sub one (a := -(1/4:ℝ)) (by norm_num) (V.card*p/8)
 rw [average p sub] at b
 refine (Ź hp hp' ?_).trans (b.trans_eq ?_)
 ·intro D _ m
  linarith
 congr 1
 norm_num
 ring
theorem fv (hp:0≤p) (hp':p≤1) (sub:V⊆A)
 (forced:H⊆A) (h:2*z≤V.card*p):
 pr A p (fun D=>H⊆D∧((V∩D).card:ℝ)<z)≤
  p^H.card*exp (-(V.card*p)/16) := by
 have opp:de A (fun D=>H⊆D) (fun D=>((V∩D).card:ℝ)<z) := by
  intro i _
  refine ⟨Or.inr ?_,Or.inl fun D s=>s.trans (subset_insert _ _)⟩
  intro D m
  exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card
   (inter_subset_inter (Subset.refl _) (subset_insert _ _)))) m
 apply (opposite hp hp' opp).trans
 rw [ce p forced]
 exact mul_le_mul_of_nonneg_left (lN hp hp' sub h) (pow_nonneg hp _)
end
end ő.ϊ
end
end
section
section
namespace ő.Ŗ
open Finset
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} [Fintype α] {d:ℕ}
def bit (p:Prop):ℝ := if p then 1 else 0
theorem Ϗ (p:Prop):0≤bit p := by unfold bit;split<;>simp
@[simp] theorem ύ {p:Prop} (hp:p):bit p=1 := if_pos hp
@[simp] theorem ϟ {p:Prop} (hp:¬p):bit p=0 := if_neg hp
theorem ϐ {p q:Prop} (h:p→q):bit p≤bit q := by
 by_cases hp:p
 ·rw [ύ hp,ύ (h hp)]
 rw [ϟ hp];exact Ϗ _
def ϩ (P:α→Prop) := 𝔼 x,bit (P x)
theorem jY (P:α→Prop) [DecidablePred P]:
 ϩ P=((univ.filter P).card:ℝ)/Fintype.card α := by
 rw [ϩ,Fintype.expect_eq_sum_div_card,card_filter,Nat.cast_sum]
 congr 1
 apply sum_congr rfl
 intro i _
 by_cases h:P i<;>simp [h]
theorem lM [Nonempty α] (P:α→Prop):ϩ P≤1 :=
 expect_le univ_nonempty (fun _ _=>by unfold bit;split<;>simp)
theorem ſ {s:Finset β} {P:β→Prop} {q:Prop} (h:q→∃j∈s,P j):
 bit q≤∑j∈s,bit (P j) := by
 by_cases b:q
 ·obtain ⟨j,hj,v⟩ := h b
  exact (ϐ (fun _=>v)).trans (single_le_sum (fun _ _=>Ϗ _) hj)
 rw [ϟ b]
 exact sum_nonneg fun _ _=>Ϗ _
namespace nC
end nC
end
end ő.Ŗ
end
end
section
section
namespace ő.Pattern
open Finset Real Ŗ Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
def aQ (I:Finset ι) (V:ι→Finset α) (x:α) := I.filter fun i=>x∈V i
def count (I:Finset ι) (P:ι→Finset α→Prop) (X:Finset α) :=
 ∑i∈I,bit (P i X)
def d1 (I:Finset ι) (V:ι→Finset α) (P:ι→Finset α→Prop) :=
 ∀i∈I,∀x∉V i,∀X,P i (insert x X)↔P i X
theorem count_eq (I:Finset ι) (P:ι→Finset α→Prop) (X:Finset α):
 count I P X=((I.filter fun i=>P i X).card:ℝ) := by
 rw [count]
 simp [bit]
theorem kS (A:Finset α) (p:ℝ) (h:∀i∈I,s≤pr A p (P i)):
 I.card*s≤ž.mean A p (count I P) := by
 unfold count
 rw [ž.bD]
 have eq (i):ž.mean A p (fun X=>bit (P i X))=pr A p (P i) := ž.indicator _ _ _
 simpa only [eq,sum_const,nsmul_eq_mul] using! sum_le_sum h
theorem cW (I:Finset ι) (f:ι→Prop) [DecidablePred f]:
 ∑i∈I,bit (f i)=((I.filter f).card:ℝ) := by
 rw [card_filter,Nat.cast_sum]
 exact sum_congr rfl fun i _=>by by_cases h:f i<;>simp [bit,h]
theorem lf (A:Finset α) (small:∀i∈I,((V i).card:ℝ)≤C):
 ∑x∈A,((aQ I V x).card:ℝ)≤I.card*C := by
 have eq (x):((aQ I V x).card:ℝ)=∑i∈I,bit (x∈V i) := by
  exact (cW I (fun i=>x∈V i)).symm
 simp_rw [eq]
 rw [sum_comm]
 apply le_trans _ ((sum_le_sum small).trans_eq (by rw [sum_const,nsmul_eq_mul]))
 apply sum_le_sum
 intro i _
 rw [cW A (fun x=>x∈V i)]
 exact Nat.cast_le.mpr (card_le_card fun _ m=>(mem_filter.mp m).2)
theorem change (h:d1 I V P) (ap:0≤a) (A:Finset α):
 ž.dh A (fun x=>a*(aQ I V x).card) (fun X=> -a*count I P X) := by
 intro x _ D
 dsimp only
 rw [←mul_sub,abs_mul,abs_neg,abs_of_nonneg ap]
 apply mul_le_mul_of_nonneg_left _ ap
 rw [count,count,←sum_sub_distrib]
 apply (abs_sum_le_sum_abs _ _).trans
 have eq:((aQ I V x).card:ℝ)=∑i∈I,bit (x∈V i) := (cW I (fun i=>x∈V i)).symm
 rw [eq]
 apply sum_le_sum
 intro i m
 by_cases z:x∈V i
 ·rw [ύ z]
  by_cases a:P i (insert x D)<;>by_cases b:P i D<;>simp [bit,a,b]
 simp [h i m x z D,z]
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Ŗ Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {u:ℝ}
theorem l4 (hp:0≤p) (up:0≤u) (cp:0≤C)
 (small:∀i∈I,p*((V i).card:ℝ)≤C)
 (ap:0≤a) (limit:∀x∈A,a*(aQ I V x).card≤C*u):
 ∑x∈A,p*(a*(aQ I V x).card)^2≤C*u*a*(I.card*C) := by
 have total:p*∑x∈A,((aQ I V x).card:ℝ)≤I.card*C := by
  rcases hp.eq_or_lt with h|h
  ·rw [←h,zero_mul];positivity
  apply (mul_le_mul_of_nonneg_left (lf A (C := C/p)
   (fun i m=>(le_div_iff₀' h).mpr (small i m))) h.le).trans_eq
  field_simp
 apply le_trans _ (mul_le_mul_of_nonneg_left total (show 0≤C*u*a by positivity))
 rw [mul_sum,mul_sum]
 apply sum_le_sum
 intro x h
 rw [sq,mul_left_comm (C*u*a) p,mul_assoc (C*u)]
 exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (limit x h) (by positivity)) hp
theorem cX (hp:0≤p) (hp':p≤1) (up:0<u) (cp:0≤C)
 (one:C*u≤1) (budget:2*C^2*u≤δ)
 (ne:I.Nonempty) (use:d1 I V P)
 (small:∀i∈I,p*((V i).card:ℝ)≤C)
 (rare:∀x∈A,n*((aQ I V x).card:ℝ)≤C*I.card)
 (low:∀i∈I,s≤pr A p (P i)):
 pr A p (fun X=>count I P X<(s-δ)*I.card)≤exp (-(u*δ/2*n)) := by
 let a := u*n/I.card
 have ap:0≤a := by unfold a;positivity
 have num:0<(I.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
 have eq:a*I.card=u*n := div_mul_cancel₀ _ num.ne'
 have lim (x) (m:x∈A):a*(aQ I V x).card≤C*u := by
  apply (mul_le_mul_iff_left₀ num).mp
  calc
   _=a*I.card*(aQ I V x).card := by ring
   _≤_ := by rw [eq];linarith [mul_le_mul_of_nonneg_left (rare x m) up.le]
 have z := ž.bounded hp hp' (change use ap A) (fun x m=>(lim x m).trans one)
 let E := fun X=>count I P X<(s-δ)*I.card
 let r := -a*((s-δ)*I.card)
 have le:exp r*pr A p E≤ž.mean A p (fun X=>exp (-a*count I P X)) := by
  rw [←ž.indicator,←ž.linear]
  apply ž.mono hp hp'
  intro X _
  split
  next b=>
   rw [mul_one]
   exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt b) (neg_nonpos.mpr ap))
  rw [mul_zero];exact (exp_pos _).le
 apply (mul_le_mul_iff_right₀ (exp_pos r)).mp
 apply (le.trans z).trans
 rw [←exp_add,exp_le_exp,ž.linear]
 have upper := l4 hp up.le cp small ap lim
 have v := mul_le_mul_of_nonpos_left (kS A p low) (neg_nonpos.mpr ap)
 apply (add_le_add v upper).trans
 unfold r
 calc
  _= -a*((s-δ)*I.card)+(C^2*u-δ)*(a*I.card) := by ring
  _≤_ := by rw [eq];linarith [mul_le_mul_of_nonneg_right budget (show 0≤u*n by positivity)]
theorem tail (hp:0≤p) (hp':p≤1) (up:0<u) (cp:0≤C)
 (one:C*u≤1) (budget:2*C^2*u≤δ)
 (ne:I.Nonempty) (use:d1 I V P)
 (small:∀i∈I,((V i).card:ℝ)≤C)
 (rare:∀x∈A,n*((aQ I V x).card:ℝ)≤C*I.card)
 (low:∀i∈I,s≤pr A p (P i)):
 pr A p (fun X=>count I P X<(s-δ)*I.card)≤exp (-(u*δ/2*n)) := by
 apply cX hp hp' up cp one budget ne use _ rare low
 exact fun i m=>(mul_le_of_le_one_left (Nat.cast_nonneg _) hp').trans (small _ m)
theorem constants (cp:0<C) (dp:0<δ):
 ∃u:ℝ,0<u∧C*u≤1∧2*C^2*u≤δ := by
 exact ⟨min (1/C) (δ/(2*C^2)),by positivity,
  (le_div_iff₀' cp).mp (min_le_left _ _),
  (le_div_iff₀' (by positivity)).mp (min_le_right _ _)⟩
end
end ő.Pattern
end
end
section
section
namespace ő.cI
open Finset ť ũ ŕ Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Ő n t} {F:Ő n k} {w:Œ n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Ő n t} {Q:Ő n k} {v:Œ n t}
variable {U:Ő n t} {X Z:Ő n k} {Y:ℕ}
theorem k1 (h:Q⊆Ű G F):covered t Q⊆G := by
 intro e he
 obtain ⟨T,hT,s⟩ := ř.mp he
 exact (mem_filter.mp (h hT)).2.2 _ s
end
end ő.cI
end
end
section
section
namespace ő.Ř
open Finset ť ŕ
open scoped Classical
noncomputable section
variable {n k t:ℕ} {A V W P J:Ő n t} {Q X F:Ő n k}
 {tiles:Finset (Ő n t)}
def ϛ (k:ℕ) (tiles:Finset (Ő n t)) (W:Ő n t):Prop :=
 ∀T∈tiles,ź k (Ŷ (W∩T))
def dx (tiles:Finset (Ő n t)) (A:Ő n t) (Q:Ő n k):Prop :=
 ∀V⊆A,covered t Q⊆V→ź k (Ŷ V)→
  ∃S⊆Q,ϛ k tiles (V \ covered t S)
theorem mm (h:Fill (Ŷ J) F X):ź k (Ŷ J) := by
 obtain ⟨D,_,_,eq⟩ := h
 intro j hj U
 simp_rw [←eq]
 rw [dN D U hj.le]
 exact Nat.dvd_mul_left _ _
end
end ő.Ř
end
end
section
section
namespace ő.Ř
open Finset ť ŕ
open scoped Classical
noncomputable section
variable {n k t D:ℕ} {G V W R P:Ő n t} {X Y F:Ő n k}
 {g:Œ n t→ℕ}
theorem ka (S:Finset (Fin n)) (R:Ő n t):
 (univ.filter fun x:Fin n=>x∉S∧insert x S∈R.image Subtype.val).card≤
   delta (t-1) R := by
 by_cases eq:S.card=t-1
 ·let s:Œ n (t-1) := ⟨S,eq⟩
  refine le_trans ?_ (Ť R s)
  let E := R.filter fun e=>S⊆e.val
  refine le_trans ?_ (card_image_le (s := E) (f := Subtype.val))
  apply card_le_card_of_injOn (fun x=>insert x S)
  ·intro x hx
   obtain ⟨e,he,h⟩ := mem_image.mp (mem_filter.mp hx).2.2
   exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,h.symm▸subset_insert _ _⟩,h⟩
  intro x hx y _ h
  change insert x S=insert y S at h
  exact (mem_insert.mp (show x∈insert y S by rw [←h];exact mem_insert_self _ _)).resolve_right
   (mem_filter.mp hx).2.1
 have zero:(univ.filter fun x:Fin n=>x∉S∧insert x S∈R.image Subtype.val)= ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨_,no,h⟩ := mem_filter.mp hx
  obtain ⟨e,_,h⟩ := mem_image.mp h
  have size := congrArg card h
  rw [e.property,card_insert_of_notMem no] at size
  omega
 rw [zero]
 exact Nat.zero_le _
end
end ő.Ř
end
end
section
section
namespace ő.Ϫ
open Finset ť ŕ
open scoped Classical
noncomputable section
variable {n t k A:ℕ} {G:Ő n t} {Q B:Ő n k}
 {M H:Finset (Finset (Fin n))} {U S:Finset (Fin n)}
def ef (H:Finset (Finset (Fin n))) (U:Finset (Fin n)) :=
 ∀S∈H,¬S⊆U
end
end ő.Ϫ
end
end
section
section
namespace ő.Ϫ
open Finset ť ŕ
open scoped Classical
noncomputable section
variable {n t k r l D:ℕ} {G:Ő n t} {S U:Finset (Fin n)}
 {e:Œ n t} {u:Œ n r}
theorem dvd_iff:ź k (Ŷ G)↔
 ∀j<t,∀U:Œ n j,L k t j∣degree G U.val := by
 have eq (j) (U:Œ n j):
  (∑e:Œ n t with U.val⊆e.val,Ŷ G e)=degree G U.val := by
  simp only [Ŷ,←card_filter,filter_filter,degree]
  congr 1
  ext e
  simp [and_comm]
 simp only [ź,eq]
end
end ő.Ϫ
end
end
section
section
namespace ő.Ř
open Finset ť ŕ Ϫ Extension
open scoped Classical
noncomputable section
variable {n k t D C κ p:ℕ} {G R:Ő n t} {M:Finset (Finset (Fin n))}
 {F X:Ő n k}
def cK (s:ℕ) (M:Finset (Finset (Fin n))):Ő n s :=
 univ.filter fun e=>e.val∈M
def Ϸ (D t:ℕ) (M:Finset (Finset (Fin n))):Prop :=
 (∀S∈M,S.Nonempty∧S.card<t)∧
   ∀s,1≤ s→s<t→D*delta (s-1) (cK s M)≤n
end
end ő.Ř
end
end
section
section
namespace ő.Ž
open Finset ϥ
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Ő n k}
open ŕ Ř Extension ť Ϫ
variable {κ M D C:ℕ} {F X Y Q:Ő n k} {G V A B:Ő n t}
 {tiles:Finset (Ő n t)}
def gT (D C:ℕ) (G:Ő n t) (F:Ő n k)
    (tiles:Finset (Ő n t)) (A:Ő n t) (Y:Ő n k) :=
 ∃V⊆A,∃Ŭ:Finset (Ő n t),
  (∀T∈tiles,T∉Ŭ→Disjoint V T)∧ϛ k Ŭ V∧
  ∃P Z:Ő n t,∃M:Finset (Finset (Fin n)),
   Ϸ D t M∧D*delta (t-1) Z≤n∧
   (∀e∈G \ V,ef M e.val→e∉Z→ϵ C P F e)∧
   ∃Q⊆Y,P⊆V∧Disjoint P (covered t Q)∧
    Q⊆Ű V F∧ų t Q∧dx Ŭ V Q
def fD (D C κ M:ℕ) (G:Ő n t) (F:Ő n k)
    (tiles:Finset (Ő n t)) (A:Ő n t) :=
 aj t κ M (gT D C G F tiles A)
end
end ő.Ž
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
abbrev Word (n t M:ℕ) := Œ n t→ZMod M
def pair (f:Word n t M) (V:Ő n t) := ∑e∈V,f e
def Valid (k:ℕ) (tiles:Finset (Ő n t)) (A:Ő n t) (f:Word n t M) :=
 (∀e∉A,f e=0)∧∀W⊆A,ϛ k tiles W→pair f W=0
def code (M k:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (A:Ő n t) :=
 univ.filter (Valid (M := M) k tiles A)
omit [NeZero M] in
theorem valid_zero:Valid k tiles A (0:Word n t M) :=
 ⟨fun _ _=>rfl,fun _ _ _=>by simp [pair]⟩
omit [NeZero M] in
theorem pair_add (f g:Word n t M) (V:Ő n t):
 pair (f+g) V=pair f V+pair g V := by simp [pair,sum_add_distrib]
omit [NeZero M] in
theorem Valid.add {f g:Word n t M} (a:Valid k tiles A f) (b:Valid k tiles A g):
 Valid k tiles A (f+g) := by
 refine ⟨fun e h=>by simp [a.1 e h,b.1 e h],?_⟩
 intro W s d
 rw [pair_add,a.2 _ s d,b.2 _ s d,zero_add]
omit [NeZero M] in
theorem Valid.neg {f:Word n t M} (a:Valid k tiles A f):Valid k tiles A (-f) := by
 refine ⟨fun e h=>by simp [a.1 e h],?_⟩
 intro W s d
 have b := a.2 _ s d
 simp [pair] at b ⊢
 exact b
theorem ţ {f:Word n t M}:f∈code M k tiles A↔Valid k tiles A f := by
 simp [code]
def modulus (k:ℕ) := (2^k).factorial
instance modulus_ne (k:ℕ):NeZero (modulus k) := ⟨(Nat.factorial_pos _).ne'⟩
def Base (k t M:ℕ) := ∀j<t,L k t j∣M
theorem base (ht:t≤k):Base k t (modulus k) := by
 intro j hj
 exact Nat.dvd_factorial (Nat.choose_pos (by omega:t-j≤k-j))
  ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le k j)))
def star (M k:ℕ) (V:Ő n t) (S:Œ n j):Word n t M :=
 fun e=>if e∈V∧S.val⊆e.val then ((M/L k t j:ℕ):ZMod M) else 0
theorem star_zero (b:Base k t M) (lt:j<t) (S:Œ n j):
 pair (star M k V S) W=0↔L k t j∣degree (W∩V) S.val := by
 have l := b j lt
 have qp:0<M/L k t j := Nat.div_pos
  (Nat.le_of_dvd (NeZero.pos M) l) (Nat.pos_of_dvd_of_pos l (NeZero.pos M))
 have eq:pair (star M k V S) W=
  ((degree (W∩V) S.val*(M/L k t j):ℕ):ZMod M) := by
  simp only [pair,star,←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_mul,degree]
  congr 3
  ext e
  simp [and_assoc]
 rw [eq,ZMod.natCast_eq_zero_iff]
 conv_lhs=>lhs;rw [←Nat.mul_div_cancel' l]
 exact Nat.mul_dvd_mul_iff_right qp
theorem k0 (b:Base k t M) {T:Ő n t} (mem:T∈tiles)
 (lt:j<t) (S:Œ n j):star M k (T∩A) S∈code M k tiles A := by
 refine ţ.mpr ⟨fun e h=>by simp [star,h],?_⟩
 intro W sub d
 rw [star_zero b lt,←inter_assoc,inter_eq_left.mpr (inter_subset_left.trans sub)]
 exact Ϫ.dvd_iff.mp (d T mem) _ lt S
theorem gH (b:Base k t M) (sub:V⊆A):
 ϛ k tiles V↔∀f∈code M k tiles A,pair f V=0 := by
 refine ⟨fun h f hf=>(ţ.mp hf).2 V sub h,?_⟩
 intro h T mem
 rw [Ϫ.dvd_iff]
 intro j lt S
 have z := h _ (k0 b mem lt S)
 rwa [star_zero b lt,←inter_assoc,inter_eq_left.mpr (inter_subset_left.trans sub)] at z
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
theorem encoding {α:Type} (M:ℕ) [NeZero M] (S:Finset α):
 ∃(c:α→ZMod M→ℕ) (b:ℕ),(∀e,c e 0=0)∧
  (∀f:α→ZMod M,∑e∈S,c e (f e)<b)∧
  ∀f g:α→ZMod M,(∑e∈S,c e (f e))=(∑e∈S,c e (g e))→
   ∀e∈S,f e=g e := by
 induction S using Finset.induction_on with
 | empty=>exact ⟨fun _ _=>0,1,fun _=>rfl,by simp,by simp⟩
 | @insert x S no ih=>
   obtain ⟨c,b,zero,lt,inj⟩ := ih
   let d (e:α) (v:ZMod M) := if e=x then v.val*b else c e v
   let z (f:α→ZMod M) := ∑e∈S,c e (f e)
   have eq (f:α→ZMod M):
    ∑e∈insert x S,d e (f e)=(f x).val*b+z f := by
    rw [sum_insert no,show d x (f x)=(f x).val*b by simp [d]]
    exact congrArg (_+ ·) (sum_congr rfl fun e he=>if_neg
     (show e≠x from fun a=>no (a▸he)))
   have less (f:α→ZMod M):(f x).val*b+z f<((f x).val+1)*b := by
    rw [Nat.add_mul,one_mul]
    exact Nat.add_lt_add_left (lt f) _
   refine ⟨d,M*b,by intro e;simp [d,zero],?_,?_⟩
   ·intro f
    rw [eq]
    exact (less f).trans_le (Nat.mul_le_mul_right _ (ZMod.val_lt _))
   intro f g h
   rw [eq,eq] at h
   have ne (u v:α→ZMod M) (a:(u x).val<(v x).val):
    (u x).val*b+z u<(v x).val*b+z v :=
    (less u).trans_le ((Nat.mul_le_mul_right b a).trans (Nat.le_add_right _ _))
   have v:(f x).val=(g x).val := le_antisymm
    (le_of_not_gt fun a=>(ne g f a).ne h.symm)
    (le_of_not_gt fun a=>(ne f g a).ne h)
   rw [v] at h
   intro e he
   rcases mem_insert.mp he with rfl|a
   ·exact ZMod.val_injective M v
   exact inj f g (Nat.add_left_cancel h) e a
def digits (n t M:ℕ) [NeZero M] := (encoding M (α := Œ n t) univ).choose
def h3 (n t M:ℕ) [NeZero M] := (encoding M (α := Œ n t) univ).choose_spec.choose
def fM (f:Word n t M) := ∑e,digits n t M e (f e)
theorem dE (e:Œ n t):digits n t M e 0=0 :=
 (encoding M (α := Œ n t) univ).choose_spec.choose_spec.1 e
theorem lU (f:Word n t M):fM f<h3 n t M :=
 (encoding M (α := Œ n t) univ).choose_spec.choose_spec.2.1 f
theorem nv {f g:Word n t M} (h:fM f=fM g):f=g := by
 funext e
 exact (encoding M (α := Œ n t) univ).choose_spec.choose_spec.2.2 f g h e (mem_univ _)
def supp (f:Word n t M) := univ.filter fun e=>f e≠0
def wt (f:Word n t M) := (supp f).card
def score (f:Word n t M) := wt f*h3 n t M+fM f
theorem dM {f g:Word n t M} (h:wt f<wt g):score f<score g := by
 have a := Nat.mul_le_mul_right (h3 n t M) (Nat.succ_le_of_lt h)
 rw [Nat.succ_mul] at a
 unfold score
 exact (Nat.add_lt_add_left (lU f) _).trans_le (a.trans (Nat.le_add_right _ _))
theorem l5 {f g:Word n t M} (h:score f=score g):f=g := by
 have e:wt f=wt g := le_antisymm
  (le_of_not_gt fun a=>(dM a).ne h.symm)
  (le_of_not_gt fun a=>(dM a).ne h)
 rw [score,score,e] at h
 exact nv (Nat.add_left_cancel h)
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
omit [NeZero M] in
@[simp] theorem mem_supp {e:Œ n t}:e∈supp f↔f e≠0 := by simp [supp]
omit [NeZero M] in
theorem bw:supp (f+g)⊆supp f∪supp g := by
 intro e he
 simp only [mem_union,mem_supp] at*
 by_contra! no
 simp [no] at he
omit [NeZero M] in
theorem ck (h:Disjoint (supp f) (supp g)):
 wt (f+g)=wt f+wt g := by
 have eq:supp (f+g)=supp f∪supp g := by
  refine Subset.antisymm bw ?_
  intro e he
  rcases mem_union.mp he with a|a
  ·have z:g e=0 := by simpa using disjoint_left.mp h a
   simpa [z] using a
  have z:f e=0 := by simpa using disjoint_right.mp h a
  simpa [z] using a
 rw [wt,eq,card_union_of_disjoint h];rfl
theorem b7 (h:Disjoint (supp f) (supp g)):
 score (f+g)=score f+score g := by
 have eq:fM (f+g)=fM f+fM g := by
  unfold fM
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases a:f e=0
  ·simp [a,dE]
  have z:g e=0 := by simpa using disjoint_left.mp h (mem_supp.mpr a)
  simp [z,dE]
 rw [score,score,score,ck h,eq,Nat.add_mul]
 omega
theorem f8 (f g:Word n t M):
 score (f+g)≤ score f+score g := by
 by_cases a:Disjoint (supp f) (supp g)
 ·exact (b7 a).le
 have count := card_union_add_card_inter (supp f) (supp g)
 have pos:0<(supp f∩supp g).card :=
  card_pos.mpr (nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr a))
 have lt:wt (f+g)<wt f+wt g :=
  (card_le_card bw).trans_lt (by unfold wt;omega)
 have b := Nat.mul_le_mul_right (h3 n t M) (Nat.succ_le_of_lt lt)
 rw [Nat.succ_mul,Nat.add_mul] at b
 have c := lU (f+g)
 unfold score
 omega
def aE (K:Finset (Word n t M)) (f:Word n t M) :=
 ∀g∈K,score f≤ score (f+g)
variable {K:Finset (Word n t M)}
theorem aE.iw (a:aE K (f+g)) (d:Disjoint (supp f) (supp g)):
 aE K f := by
 intro u hu
 have b := a _ hu
 rw [b7 d,add_right_comm f g u] at b
 exact Nat.le_of_add_le_add_right (b.trans (f8 _ _))
@[simp] theorem k7:score (0:Word n t M)=0 := by
  simp [score,wt,supp,fM,dE]
theorem gt:aE K (0:Word n t M) := by
 intro g _
 rw [k7]
 exact Nat.zero_le _
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
def phase (x:ZMod M):ℂ := Complex.exp (2*π*Complex.I*x.val/M)
omit [NeZero M] in
@[simp] theorem fB:phase (0:ZMod M)=1 := by simp [phase]
theorem gP {x:ZMod M}:phase x=1↔x=0 := by
 rw [phase,Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne M),
  ←ZMod.natCast_eq_zero_iff,ZMod.natCast_val,ZMod.cast_id]
theorem cR (x y:ZMod M):phase (x+y)=phase x*phase y := by
 unfold phase
 rw [←Complex.exp_add,←add_div,←mul_add,←Nat.cast_add]
 rcases lt_or_ge (x.val+y.val) M with h | h
 ·rw [ZMod.val_add_of_lt h]
 rw [ZMod.val_add_val_of_le h,Nat.cast_add,mul_add,add_div,Complex.exp_add,
  Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := M) (NeZero.ne M) |>.mpr (dvd_refl _),
  mul_one]
omit [NeZero M] in
@[simp] theorem fl (x:ZMod M): ‖phase x‖ =1 := by
  have eq:(2*π*Complex.I*x.val/M:ℂ)=
   ((2*π*x.val/M:ℝ):ℂ)*Complex.I := by push_cast;ring
  rw [phase,eq,Complex.norm_exp_ofReal_mul_I]
theorem l0 {α:Type} (S:Finset α) (f:α→ZMod M):
 phase (∑i∈S,f i)=∏i∈S,phase (f i) := by
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert a s h ih=>rw [sum_insert h,prod_insert h,cR,ih]
def factor (x:ZMod M):ℂ := (1+phase x)/2
omit [NeZero M] in
@[simp] theorem i8:factor (0:ZMod M)=1 := by
  rw [factor,fB];norm_num
theorem lV {x:ZMod M} (hx:x≠0): ‖factor x‖ <1 := by
 have a:0< ‖1-phase x‖^2 := pow_pos (norm_pos_iff.mpr
  (sub_ne_zero.mpr (Ne.symm (mt gP.mp hx)))) 2
 have b: ‖1+phase x‖^2+ ‖1-phase x‖^2=4 := by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub,
   ←Complex.sq_norm (phase x),fl]
  simp only [Complex.normSq_one]
  ring
 rw [factor,norm_div,Complex.norm_ofNat]
 nlinarith
theorem contraction (M:ℕ) [NeZero M]:
 ∃r:ℝ,0<r∧r<1∧∀x:ZMod M,x≠0→ ‖factor x‖ ≤r := by
 let f (x:ZMod M) := if x=0 then (1:ℝ)/2 else ‖factor x‖
 obtain ⟨y,_,hy⟩ := exists_max_image univ f univ_nonempty
 refine ⟨f y,lt_of_lt_of_le ?_ (hy 0 (mem_univ _)),?_,?_⟩
 ·norm_num [f]
 ·by_cases h:y=0
  ·norm_num [f,h]
  simpa [f,h] using lV h
 intro x hx
 simpa only [f,if_neg hx] using hy x (mem_univ _)
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
theorem shift (f:Word n t M) (hf:f∈code M k tiles A)
 (g:Word n t M→ℂ):
 ∑u∈code M k tiles A,g (u+f)=∑u∈code M k tiles A,g u := by
 have p := ţ.mp hf
 apply sum_bij (fun u _=>u+f)
 ·exact fun u h=>ţ.mpr ((ţ.mp h).add p)
 ·exact fun _ _ _ _ e=>add_right_cancel e
 ·intro v h
  exact ⟨v+ -f,ţ.mpr ((ţ.mp h).add p.neg),neg_add_cancel_right _ _⟩
 exact fun _ _=>rfl
theorem orthogonal (b:Base k t M) (sub:V⊆A):
 (∑f∈code M k tiles A,phase (-pair f V))=
   if ϛ k tiles V then ((code M k tiles A).card:ℂ) else 0 := by
 split
 next h=>
  have e (f) (hf:f∈code M k tiles A):phase (-pair f V)=1 := by
   rw [(gH b sub).mp h _ hf,neg_zero,fB]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,mul_one]
 next h=>
  obtain ⟨v,hv,ne⟩ := not_forall₂.mp ((gH b sub).not.mp h)
  let z := ∑u∈code M k tiles A,phase (-pair u V)
  have eq:z*phase (-pair v V)=z := by
   unfold z
   rw [sum_mul]
   apply Eq.trans _ (shift v hv fun u=>phase (-pair u V))
   exact sum_congr rfl fun u _=>by rw [pair_add,neg_add,cR]
  have a:phase (-pair v V)≠1 := mt gP.mp (neg_ne_zero.mpr ne)
  exact (mul_eq_zero.mp (show z*(phase (-pair v V)-1)=0 by
   rw [mul_sub,eq,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr a)
omit [NeZero M] in
theorem trace_sum (pack:ų t Q) (f:Word n t M):
 pair f (covered t Q)=∑B∈Q,pair f (covered t {B}) := by
 have eq:covered t Q=Q.biUnion fun B=>covered t {B} := by
  ext e
  simp [ũ.ř]
 unfold pair
 rw [eq]
 apply sum_biUnion
 intro B hb C hc ne
 refine disjoint_left.mpr ?_
 intro e eb ec
 have b:e.val⊆B.val := by simpa [ũ.ř] using eb
 have c:e.val⊆C.val := by simpa [ũ.ř] using ec
 exact ne (card_le_one.mp ((Ť Q e).trans pack)
  _ (mem_filter.mpr ⟨hb,b⟩) _ (mem_filter.mpr ⟨hc,c⟩))
omit [NeZero M] in
theorem lO (f:Word n t M) (s:W⊆V):
 pair f (V \ W)=pair f V-pair f W :=
 eq_sub_of_add_eq (sum_sdiff s)
theorem trace_sub {S:Ő n k} (h:S⊆Q):
 covered t S⊆covered t Q := by
 intro e he
 obtain ⟨T,a,b⟩ := ũ.ř.mp he
 exact ũ.ř.mpr ⟨T,h a,b⟩
theorem mq {S:Ő n k} (h:S⊆Q) (pack:ų t Q):
 ų t S := by
 apply Finset.sup_le
 exact fun e _=>(degree_mono h _).trans ((Ť Q e).trans pack)
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
def coeff (V:Ő n t) (Q:Ő n k) (f:Word n t M):ℂ :=
 phase (-pair f V)*∏B∈Q,factor (pair f (covered t {B}))
omit [NeZero M] in
theorem coeff_zero:coeff V Q (0:Word n t M)=1 := by simp [coeff,pair]
theorem expansion (pack:ų t Q) (h:covered t Q⊆V) (f:Word n t M):
 coeff V Q f*2^Q.card=
  ∑S∈Q.powerset,phase (-pair f (V \ covered t S)) := by
 unfold coeff
 have two:(2:ℂ)^Q.card=∏_∈Q,(2:ℂ) := by rw [prod_const]
 rw [two,mul_assoc,←prod_mul_distrib]
 have e (x:ZMod M):factor x*2=1+phase x :=
  div_mul_cancel₀ _ (by norm_num)
 simp_rw [e]
 rw [prod_one_add,mul_sum]
 apply sum_congr rfl
 intro S hs
 have a := mem_powerset.mp hs
 rw [lO _ ((trace_sub a).trans h),trace_sum (mq a pack),
  sub_eq_add_neg,neg_add,neg_neg,cR,l0]
theorem inversion (b:Base k t M) (pack:ų t Q)
 (h:covered t Q⊆V) (sub:V⊆A) (tiles:Finset (Ő n t)):
 (∑f∈code M k tiles A,coeff V Q f)*2^Q.card=
   ((Q.powerset.filter fun S=>ϛ k tiles (V \ covered t S)).card:ℂ)*
     (code M k tiles A).card := by
 rw [sum_mul]
 simp_rw [expansion pack h]
 rw [sum_comm]
 have e (S:Ő n k) (_:S∈Q.powerset) :=
  orthogonal (tiles := tiles) b (sdiff_subset.trans sub:V \ covered t S⊆A)
 rw [sum_congr rfl e,←sum_filter,sum_const,nsmul_eq_mul]
theorem hX (b:Base k t M) (pack:ų t Q)
 (h:covered t Q⊆V) (sub:V⊆A)
 (nonzero:(∑f∈code M k tiles A,coeff V Q f)≠0):
 ∃S⊆Q,ϛ k tiles (V \ covered t S) := by
 have eq := inversion b pack h sub tiles
 have ne := (mul_ne_zero nonzero (pow_ne_zero Q.card (by norm_num:(2:ℂ)≠0)))
 rw [eq] at ne
 have p := left_ne_zero_of_mul ne
 obtain ⟨S,hs⟩ := card_pos.mp (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp p))
 exact ⟨S,mem_powerset.mp (mem_filter.mp hs).1,(mem_filter.mp hs).2⟩
theorem h5 (b:Base k t M) (pack:ų t Q)
 (nonzero:∀V⊆A,covered t Q⊆V→ź k (Ŷ V)→
   (∑f∈code M k tiles A,coeff V Q f)≠0):dx tiles A Q :=
 fun V sub h div=>hX b pack h sub (nonzero V sub h div)
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
def ś (M k:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (A:Ő n t) :=
 (code M k tiles A).filter fun f=>
   ∀W⊆A,ź k (Ŷ W)→pair f W=0
theorem b6:(0:Word n t M)∈ś M k tiles A :=
 mem_filter.mpr ⟨ţ.mpr valid_zero,fun _ _ _=>by simp [pair]⟩
theorem aH (a:f∈ś M k tiles A) (b:g∈ś M k tiles A):
 f+g∈ś M k tiles A := by
 obtain ⟨p,h⟩ := mem_filter.mp a
 obtain ⟨q,i⟩ := mem_filter.mp b
 refine mem_filter.mpr ⟨ţ.mpr ((ţ.mp p).add (ţ.mp q)),?_⟩
 intro W s d
 rw [pair_add,h W s d,i W s d,zero_add]
theorem aO (a:f∈ś M k tiles A):
 -f∈ś M k tiles A := by
 obtain ⟨p,h⟩ := mem_filter.mp a
 refine mem_filter.mpr ⟨ţ.mpr (ţ.mp p).neg,?_⟩
 intro W s d
 simpa [pair] using h W s d
theorem cx (B:Œ n k):ź k (Ŷ (covered t {B})) := by
 refine mm (F := ∅) (X := {B}) ⟨{B},by simp,Subset.refl _,?_⟩
 intro e
 by_cases h:e.val⊆B.val<;>simp [Ŷ,ũ.ř,degree,filter_singleton,h]
theorem io (s:V⊆A) (div:ź k (Ŷ V)) (sub:covered t Q⊆A)
 (a:g∈ś M k tiles A) (f:Word n t M):
 coeff V Q (f+g)=coeff V Q f := by
 have h := (mem_filter.mp a).2
 rw [coeff,coeff,pair_add,h _ s div,add_zero]
 congr 1
 apply prod_congr rfl
 intro B hb
 rw [pair_add,h _ ((trace_sub (singleton_subset_iff.mpr hb)).trans sub) (cx B),add_zero]
def reps (M k:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (A:Ő n t) :=
 (code M k tiles A).filter (aE (ś M k tiles A))
theorem decompose (a:f∈code M k tiles A):
 ∃u∈reps M k tiles A,∃g∈ś M k tiles A,u+g=f := by
 obtain ⟨g,hg,min⟩ := exists_min_image (ś M k tiles A) (fun g=>score (f+g))
  ⟨_,b6⟩
 refine ⟨f+g,mem_filter.mpr ⟨ţ.mpr ((ţ.mp a).add
  (ţ.mp (mem_filter.mp hg).1)),?_⟩,-g,aO hg,add_neg_cancel_right _ _⟩
 intro u hu
 rw [add_assoc]
 exact min _ (aH hg hu)
theorem unique (a:f∈reps M k tiles A) (b:g∈reps M k tiles A)
 (h:u∈ś M k tiles A) (e:f+u=g):f=g := by
 apply l5
 have x := (mem_filter.mp a).2 _ h
 have y := (mem_filter.mp b).2 _ (aO h)
 rw [e] at x
 rw [←e,add_neg_cancel_right,e] at y
 exact le_antisymm x y
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
theorem nc (M:ℕ) [NeZero M] (tiles:Finset (Ő n t))
 (sub:V⊆A) (div:ź k (Ŷ V)) (h:covered t Q⊆A):
 ∑f∈code M k tiles A,coeff V Q f=
  ((ś M k tiles A).card:ℂ)*∑f∈reps M k tiles A,coeff V Q f := by
 let K := ś M k tiles A
 let R := reps M k tiles A
 have eq:∑x∈K ×ˢ R,coeff V Q x.2=∑f∈code M k tiles A,coeff V Q f := by
  apply sum_bij (fun x _=>x.2+x.1)
  ·intro x hx
   obtain ⟨a,b⟩ := mem_product.mp hx
   exact ţ.mpr ((ţ.mp (mem_filter.mp b).1).add
    (ţ.mp (mem_filter.mp a).1))
  ·rintro ⟨u,f⟩ hx ⟨v,g⟩ hy eq
   obtain ⟨a,b⟩ := mem_product.mp hx
   obtain ⟨c,d⟩ := mem_product.mp hy
   change f+u=g+v at eq
   have t:f=g := unique b d (aH a (aO c))
    (by rw [←add_assoc,eq,add_neg_cancel_right])
   subst g
   exact Prod.ext (add_left_cancel eq) rfl
  ·intro f hf
   obtain ⟨g,a,u,b,c⟩ := decompose hf
   exact ⟨(u,g),mem_product.mpr ⟨b,a⟩,c⟩
  exact fun x hx=>(io sub div h (mem_product.mp hx).1 _).symm
 rw [←eq,sum_product]
 simp only [sum_const,nsmul_eq_mul,K,R]
theorem jC (b:Base k t M) (pack:ų t Q)
 (nonzero:∀V⊆A,covered t Q⊆V→ź k (Ŷ V)→
   (∑f∈reps M k tiles A,coeff V Q f)≠0):dx tiles A Q := by
 refine h5 b pack (fun V s h dvd=>?_)
 rw [nc M _ s dvd (h.trans s)]
 exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨_,b6⟩).ne')
  (nonzero V s h dvd)
def Ś (Q:Ő n k) (f:Word n t M) :=
 Q.filter fun B=>pair f (covered t {B})≠0
omit [NeZero M] in
theorem decay {r:ℝ} (hr:∀x:ZMod M,x≠0→ ‖factor x‖ ≤r)
 (V:Ő n t) (Q:Ő n k) (f:Word n t M):
 ‖coeff V Q f‖ ≤r^(Ś Q f).card := by
 have eq:(∏B∈Q,factor (pair f (covered t {B})))=
  ∏B∈Ś Q f,factor (pair f (covered t {B})) := by
  symm
  apply prod_subset (filter_subset _ _)
  intro B hb no
  have e:pair f (covered t {B})=0 := by simpa [Ś,hb] using no
  rw [e,i8]
 rw [coeff,norm_mul,fl,one_mul,eq,norm_prod]
 have pow:r^(Ś Q f).card=∏_∈Ś Q f,r := (prod_const _).symm
 rw [pow]
 exact prod_le_prod (fun _ _=>norm_nonneg _) (fun _ h=>hr _ (mem_filter.mp h).2)
theorem coeff_add (V:Ő n t)
 (sep:Disjoint (Ś Q f) (Ś Q g)):
 coeff V Q (f+g)=coeff V Q f*coeff V Q g := by
 rw [coeff,coeff,coeff,pair_add,neg_add,cR,mul_mul_mul_comm,
  ←prod_mul_distrib]
 congr 1
 apply prod_congr rfl
 intro B hb
 rw [pair_add]
 by_cases a:pair f (covered t {B})=0
 ·simp [a]
 have z := disjoint_left.mp sep (mem_filter.mpr ⟨hb,a⟩)
 have b:pair g (covered t {B})=0 := by simpa [Ś,hb] using z
 simp [b]
end
end ő.œ
end
end
section
section
namespace ő.ş
open Finset Real
open scoped Classical
noncomputable section
variable {α β:Type} [DecidableEq α] [DecidableEq β]
structure Model (α β:Type) [DecidableEq α] where
 parts:Finset β
 ϣ:β→Finset α
 ban:β→Finset α
 ne:∀p∈parts,(ϣ p).Nonempty
 self:∀p∈parts,ϣ p⊆ban p
 symm:∀p∈parts,∀q∈parts,Disjoint (ϣ p) (ban q)→Disjoint (ϣ q) (ban p)
namespace Model
variable (D:Model α β) {U V:Finset β} {I J:Finset α} {p q:β}
def ů (I:Finset α) :=
 D.parts.powerset.filter fun U=>∀p∈U,D.ϣ p⊆I∧
  ∀q∈U,p≠q→Disjoint (D.ϣ p) (D.ban q)
def bu (U:Finset β) := U.biUnion D.ban
def Z (w:β→ℂ) (I:Finset α) := ∑U∈D.ů I,∏p∈U,w p
variable {D}
theorem mem:U∈D.ů I↔U⊆D.parts∧∀p∈U,D.ϣ p⊆I∧
 ∀q∈U,p≠q→Disjoint (D.ϣ p) (D.ban q) := by simp [ů]
@[simp] theorem empty_mem: ∅ ∈D.ů I := by simp [mem]
theorem fJ:{p}∈D.ů I↔p∈D.parts∧D.ϣ p⊆I := by simp [mem]
theorem down (a:U∈D.ů I) (s:V⊆U):V∈D.ů I := by
 obtain ⟨h,f⟩ := mem.mp a
 exact mem.mpr ⟨s.trans h,fun p hp=>⟨(f p (s hp)).1,
  fun q hq=>(f p (s hp)).2 q (s hq)⟩⟩
theorem Ż (a:U∈D.ů I) (hp:p∈U) (hq:q∈U) (ne:p≠q):
 Disjoint (D.ϣ p) (D.ϣ q) :=
 (((mem.mp a).2 p hp).2 q hq ne).mono_right (D.self q ((mem.mp a).1 hq))
theorem extract (a:V∈D.ů I) (s:U⊆V):
 V \ U∈D.ů (I \ D.bu U) := by
 obtain ⟨h,f⟩ := mem.mp a
 refine mem.mpr ⟨sdiff_subset.trans h,?_⟩
 intro p hp
 obtain ⟨m,no⟩ := mem_sdiff.mp hp
 refine ⟨fun x hx=>mem_sdiff.mpr ⟨(f p m).1 hx,?_⟩,
  fun q hq=>(f p m).2 q (mem_sdiff.mp hq).1⟩
 intro Ϟ
 obtain ⟨q,hq,b⟩ := mem_biUnion.mp Ϟ
 exact disjoint_left.mp ((f p m).2 q (s hq) (fun e=>no (e.symm▸hq))) hx b
theorem ar (a:V∈D.ů (I \ D.bu U)) (hv:p∈V) (hu:q∈U):
 Disjoint (D.ϣ p) (D.ban q) := by
 apply disjoint_left.mpr
 exact fun _ h b=>(mem_sdiff.mp (((mem.mp a).2 _ hv).1 h)).2
  (mem_biUnion.mpr ⟨q,hu,b⟩)
theorem bV (a:V∈D.ů (I \ D.bu U)):Disjoint U V := by
 apply disjoint_left.mpr
 intro p hp hv
 have inD := (mem.mp a).1 hv
 obtain ⟨x,h⟩ := D.ne p inD
 exact disjoint_left.mp (ar a hv hp) h (D.self p inD h)
theorem join (a:U∈D.ů I) (b:V∈D.ů (I \ D.bu U)):
 U∪V∈D.ů I := by
 obtain ⟨u,f⟩ := mem.mp a
 obtain ⟨v,g⟩ := mem.mp b
 refine mem.mpr ⟨union_subset u v,?_⟩
 intro p hp
 rcases mem_union.mp hp with x|x
 ·refine ⟨(f _ x).1,?_⟩
  intro q hq ne
  rcases mem_union.mp hq with y|y
  ·exact (f _ x).2 q y ne
  exact D.symm q (v y) p (u x) (ar b y x)
 refine ⟨(g _ x).1.trans sdiff_subset,?_⟩
 intro q hq ne
 rcases mem_union.mp hq with y|y
 ·exact ar b x y
 exact (g _ x).2 q y ne
end Model
end
end ő.ş
end
end
section
section
namespace ő.ş
open Finset Real
open scoped Classical
noncomputable section
variable {α β:Type} [DecidableEq α] [DecidableEq β]
namespace Model
variable {D:Model α β} {U V:Finset β} {I J:Finset α} {p q:β}
theorem fixed (w:β→ℂ) (a:U∈D.ů I):
 (∑V∈D.ů I with U⊆V,∏p∈V,w p)=
   (∏p∈U,w p)*D.Z w (I \ D.bu U) := by
 rw [Z,mul_sum]
 symm
 apply sum_bij (fun V _=>U∪V)
 ·exact fun _ b=>mem_filter.mpr ⟨join a b,subset_union_left⟩
 ·intro V hV W hW eq
  have b := congrArg (· \ U) eq
  simpa only [union_sdiff_cancel_left (bV hV),union_sdiff_cancel_left (bV hW)]
   using b
 ·intro V hV
  obtain ⟨b,s⟩ := mem_filter.mp hV
  exact ⟨V \ U,extract b s,union_sdiff_of_subset s⟩
 exact fun V b=>(prod_union (bV b)).symm
def be (D:Model α β) (I:Finset α) (i:α) :=
 D.parts.filter fun p=>D.ϣ p⊆I∧i∈D.ϣ p
theorem erase_eq (D:Model α β) (I:Finset α) (i:α):
 D.ů (I.erase i)=
  (D.ů I).filter fun U=>¬∃p∈D.be I i,p∈U := by
 ext U
 rw [mem_filter,mem,mem]
 constructor
 ·rintro ⟨a,b⟩
  refine ⟨⟨a,fun p h=>⟨(b _ h).1.trans (erase_subset _ _),(b _ h).2⟩⟩,?_⟩
  rintro ⟨p,h,m⟩
  exact notMem_erase _ _ ((b p m).1 (mem_filter.mp h).2.2)
 rintro ⟨⟨a,b⟩,no⟩
 refine ⟨a,fun p h=>⟨subset_erase.mpr ⟨(b p h).1,?_⟩,(b p h).2⟩⟩
 intro e
 exact no ⟨p,mem_filter.mpr ⟨a h,(b p h).1,e⟩,h⟩
theorem recurse (D:Model α β) (w:β→ℂ) (I:Finset α) (i:α):
 D.Z w I=D.Z w (I.erase i)+∑p∈D.be I i,w p*D.Z w (I \ D.ban p) := by
 have single (p) (h:p∈D.be I i):
  w p*D.Z w (I \ D.ban p)=∑V∈D.ů I with p∈V,∏q∈V,w q := by
  obtain ⟨hp,a,_⟩ := mem_filter.mp h
  simpa [bu] using (fixed w ((fJ (D := D) (I := I) (p := p)).mpr ⟨hp,a⟩)).symm
 rw [sum_congr rfl single,Z,Z,erase_eq,sum_filter]
 simp_rw [sum_filter]
 rw [sum_comm (s := D.be I i),←sum_add_distrib]
 apply sum_congr rfl
 intro U hu
 by_cases h:∃p∈D.be I i,p∈U
 ·obtain ⟨p,hp,m⟩ := h
  have diff (q) (hq:q∈D.be I i) (ne:q≠p):q∉U := fun b=>
   disjoint_left.mp (Ż hu b m ne) (mem_filter.mp hq).2.2 (mem_filter.mp hp).2.2
  rw [sum_eq_single_of_mem p hp (fun q hq ne=>if_neg (diff q hq ne)),
   if_pos m,if_neg (not_not.mpr ⟨p,hp,m⟩),zero_add]
 rw [if_pos h,sum_eq_zero (fun p hp=>if_neg (fun m=>h ⟨p,hp,m⟩)),add_zero]
@[simp] theorem nO (D:Model α β) (w:β→ℂ):D.Z w ∅ =1 := by
  have eq:D.ů ∅ ={∅} := by
   ext U
   rw [mem_singleton]
   refine ⟨fun h=>?_,fun e=>e▸empty_mem⟩
   apply eq_empty_of_forall_notMem
   intro p hp
   obtain ⟨x,hx⟩ := D.ne p ((mem.mp h).1 hp)
   exact notMem_empty _ (((mem.mp h).2 _ hp).1 hx)
  simp [Z,eq]
end Model
end
end ő.ş
end
end
section
section
namespace ő.ş
open Finset Real
open scoped Classical
noncomputable section
variable {α β:Type} [DecidableEq α] [DecidableEq β]
namespace Model
variable {D:Model α β} {U V:Finset β} {I J:Finset α} {p q:β}
variable {w:β→ℂ} {c:ℝ}
def aZ (D:Model α β) (w:β→ℂ) (c:ℝ) :=
 ∀i:α,c*(∑p∈D.parts with i∈D.ϣ p,‖w p‖ *c^(D.ban p).card)≤c-1
def m2 (D:Model α β) (w:β→ℂ) (c:ℝ) (I:Finset α) :=
 D.Z w I≠0∧∀J,‖D.Z w (I \ J)‖ ≤c^J.card* ‖D.Z w I‖
theorem kX (hc:1≤c) (a:D.aZ w c)
 {i:α} (small:D.m2 w c (I.erase i)):
 ‖D.Z w (I.erase i)‖ ≤c* ‖D.Z w I‖ := by
 have cp:0≤c := zero_le_one.trans hc
 let q := ‖D.Z w (I.erase i)‖
 let f (p:β) := ‖w p‖ *c^(D.ban p).card
 have sum:c*(∑p∈D.be I i,f p)≤c-1 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ cp) (a i)
  exact sum_le_sum_of_subset_of_nonneg
   (fun p h=>mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩)
   (by intros;unfold f;positivity)
 have step (p:β) (h:p∈D.be I i):
  ‖w p*D.Z w (I \ D.ban p)‖ ≤f p*q := by
  have b := D.self p (mem_filter.mp h).1 (mem_filter.mp h).2.2
  have e:I \ D.ban p=(I.erase i) \ D.ban p := by
   ext x
   by_cases eq:x=i
   ·simp [eq,b]
   simp [eq]
  rw [norm_mul,e,show f p= ‖w p‖ *c^(D.ban p).card from rfl,mul_assoc]
  exact mul_le_mul_of_nonneg_left (small.2 _) (norm_nonneg _)
 have bound := (norm_sum_le _ _).trans (sum_le_sum step)
 rw [←sum_mul] at bound
 have diff:D.Z w I-D.Z w (I.erase i)=
  ∑p∈D.be I i,w p*D.Z w (I \ D.ban p) := by
  rw [recurse D w I i,add_sub_cancel_left]
 rw [←diff,norm_sub_rev] at bound
 have e := (norm_sub_norm_le (D.Z w (I.erase i)) (D.Z w I)).trans bound
 have h:c*(q- ‖D.Z w I‖)≤(c-1)*q := (mul_le_mul_of_nonneg_left e cp).trans
  (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right sum (norm_nonneg _))
 change q≤c*_
 linarith
theorem mZ (hc:1≤c) (a:D.aZ w c) (I:Finset α):D.m2 w c I := by
 induction I using Finset.strongInductionOn with
 | _ I ih=>
   have one (i) (h:i∈I) := kX hc a (ih _ (erase_ssubset h))
   constructor
   ·rcases eq_empty_or_nonempty I with rfl|⟨i,h⟩
    ·simp
    have b := one i h
    intro z
    rw [z,norm_zero,mul_zero] at b
    exact (norm_pos_iff.mpr (ih _ (erase_ssubset h)).1).not_ge b
   intro J
   rcases eq_empty_or_nonempty (I∩J) with e|⟨i,b⟩
   ·rw [sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr e)]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hc)
   obtain ⟨hi,hj⟩ := mem_inter.mp b
   have eq:I \ J=(I.erase i) \ (J.erase i) := by
    ext x
    by_cases h:x=i
    ·simp [h,hj]
    simp [h]
   rw [eq]
   apply ((ih _ (erase_ssubset hi)).2 (J.erase i)).trans
   have cp := zero_le_one.trans hc
   apply (mul_le_mul_of_nonneg_left (one _ hi)
    (pow_nonneg cp (J.erase i).card)).trans
   rw [←mul_assoc,←pow_succ,card_erase_add_one hj]
end Model
end
end ő.ş
end
end
section
section
namespace ő.ş
open Finset Real
open scoped Classical
noncomputable section
variable {α β:Type} [DecidableEq α] [DecidableEq β]
variable {U V:Finset β} {p:β} {P:Finset β→Prop}
def indicator (P:Finset β→Prop) (U:Finset β):ℂ := if P U then 1 else 0
def mu (P:Finset β→Prop) (U:Finset β):ℂ :=
 ∑V∈U.powerset,(-1:ℂ)^(U.card-V.card)*indicator P V
omit [DecidableEq β] in
@[simp] theorem mE (P:Finset β→Prop):mu P ∅ =indicator P ∅ := by simp [mu]
theorem gK (P:Finset β→Prop) (no:p∉U):
 mu P (insert p U)=mu (fun V=>P (insert p V)) U-mu P U := by
 unfold mu
 rw [sum_powerset_insert no,←sum_add_distrib,←sum_sub_distrib]
 apply sum_congr rfl
 intro V hV
 have s := mem_powerset.mp hV
 have no':p∉V := fun a=>no (s a)
 have e:U.card+1-V.card=U.card-V.card+1 := by
  have := card_le_card s
  omega
 rw [card_insert_of_notMem no,card_insert_of_notMem no',Nat.add_sub_add_right,e,pow_succ]
 unfold indicator
 ring
theorem invert (P:Finset β→Prop) (U:Finset β):
 ∑V∈U.powerset,mu P V=indicator P U := by
 induction U using Finset.induction_on generalizing P with
 | empty=>simp
 | @insert p U no ih=>
   rw [sum_powerset_insert no]
   have eq (S) (h:S∈U.powerset) := gK P (p := p)
    (show p∉S from fun a=>no (mem_powerset.mp h a))
   rw [sum_congr rfl eq,sum_sub_distrib,add_sub_cancel,ih]
   rfl
omit [DecidableEq β] in
theorem mG (P:Finset β→Prop) (U:Finset β): ‖mu P U‖ ≤2^U.card := by
 unfold mu
 apply (norm_sum_le _ _).trans
 calc
  _≤∑_∈U.powerset,(1:ℝ) := by
   apply sum_le_sum
   intro V _
   simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,indicator]
   split<;>simp
  _=_ := by simp
theorem nt (hered:∀S⊆U,∀T⊆S,P S→P T)
 (ne:mu P U≠0) (hp:p∈U):
 ∃V⊆U.erase p,P V∧¬P (insert p V) := by
 by_contra! no
 have eq:mu (fun V=>P (insert p V)) (U.erase p)=mu P (U.erase p) := by
  apply sum_congr rfl
  intro V hV
  have h := mem_powerset.mp hV
  have s:insert p V⊆U := insert_subset hp (h.trans (erase_subset _ _))
  have iff:P (insert p V)↔P V :=
   ⟨hered _ s V (subset_insert _ _),no V h⟩
  simp [indicator,iff]
 have a := gK P (notMem_erase p U)
 rw [insert_erase hp,eq,sub_self] at a
 exact ne a
end
end ő.ş
end
end
section
section
namespace ő.ş
open Finset Real
open scoped Classical
noncomputable section
variable {α β:Type} [DecidableEq α] [DecidableEq β]
namespace Model
variable {D:Model α β} {U V:Finset β} {I J:Finset α} {p q:β}
def restricted (D:Model α β) (w:β→ℂ) (P:Finset β→Prop) (I:Finset α) :=
 ∑U∈D.ů I with P U,∏p∈U,w p
theorem expand (D:Model α β) (w:β→ℂ) (P:Finset β→Prop) (I:Finset α):
 D.restricted w P I=∑U∈D.ů I,mu P U*(∏p∈U,w p)*
  D.Z w (I \ D.bu U) := by
 let a := fun U V:Finset β=>if U⊆V then mu P U*(∏p∈V,w p) else 0
 calc
  _=∑V∈D.ů I,∑U∈D.ů I,a U V := by
   rw [restricted,sum_filter]
   apply sum_congr rfl
   intro V hv
   have eq:((D.ů I).filter fun U=>U⊆V)=V.powerset := by
    ext U
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right,fun s=>⟨down hv s,s⟩⟩
   unfold a
   rw [←sum_filter,eq,←sum_mul,invert]
   simp [indicator]
  _=_ := by
   rw [sum_comm]
   apply sum_congr rfl
   intro U hu
   unfold a
   rw [←sum_filter,←mul_sum,fixed w hu,mul_assoc]
def am (D:Model α β) (P:Finset β→Prop) (I:Finset α) :=
 (D.ů I).filter fun U=>U≠ ∅ ∧mu P U≠0
theorem difference (D:Model α β) (w:β→ℂ) {P:Finset β→Prop} (e:P ∅)
 (I:Finset α):
 D.restricted w P I-D.Z w I=
  ∑U∈D.am P I,mu P U*(∏p∈U,w p)*D.Z w (I \ D.bu U) := by
 have eq:D.am P I⊆(D.ů I).erase ∅ :=
  fun _ h=>mem_erase.mpr ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).1⟩
 rw [expand,←add_sum_erase _ _ empty_mem]
 simp only [mE,indicator,e,ite_true,prod_empty,one_mul,bu,biUnion_empty,
  sdiff_empty,add_sub_cancel_left]
 symm
 apply sum_subset eq
 intro U hu no
 have z:mu P U=0 := by
  by_contra ne
  exact no (mem_filter.mpr ⟨(mem_erase.mp hu).2,(mem_erase.mp hu).1,ne⟩)
 rw [z,zero_mul,zero_mul]
theorem i0 {w:β→ℂ} {c:ℝ} {P:Finset β→Prop}
 (hc:1≤c) (light:D.aZ w c) (e:P ∅)
 (small:∑U∈D.am P I,
   (2:ℝ)^U.card*(∏p∈U,‖w p‖)*c^(D.bu U).card<1):
 D.restricted w P I≠0 := by
 obtain ⟨ne,ratio⟩ := mZ hc light I
 have cp := zero_le_one.trans hc
 have each (U) (_:U∈D.am P I):
  ‖mu P U*(∏p∈U,w p)*D.Z w (I \ D.bu U)‖ ≤
   (2:ℝ)^U.card*(∏p∈U,‖w p‖)*c^(D.bu U).card* ‖D.Z w I‖ := by
  rw [norm_mul,norm_mul,norm_prod,mul_assoc _ (c^_)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mG _ _)
   (prod_nonneg fun _ _=>norm_nonneg _)) (ratio _)
   (norm_nonneg _) (mul_nonneg (by positivity) (prod_nonneg fun _ _=>norm_nonneg _))
 have h := (norm_sum_le _ _).trans (sum_le_sum each)
 rw [←sum_mul,←difference D w e I] at h
 have a := h.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr ne) small)
 intro Ϟ
 rw [Ϟ,zero_sub,norm_neg] at a
 exact a.false
end Model
end
end ő.ş
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
def Ż (tiles:Finset (Ő n t)) (Q:Ő n k) (A B:Ő n t) :=
 Disjoint A B∧
  (∀T∈tiles,Disjoint A T∨Disjoint B T)∧
  ∀T∈Q,Disjoint A (covered t {T})∨Disjoint B (covered t {T})
variable {B C U:Ő n t}
theorem Ż.symm (a:Ż tiles Q A B):Ż tiles Q B A :=
 ⟨a.1.symm,fun T h=>(a.2.1 T h).symm,fun T h=>(a.2.2 T h).symm⟩
theorem Ż.mono (a:Ż tiles Q A B) (b:U⊆A) (c:C⊆B):
 Ż tiles Q U C :=
 ⟨a.1.mono b c,fun T h=>(a.2.1 T h).imp (fun d=>d.mono_left b) (fun d=>d.mono_left c),
   fun T h=>(a.2.2 T h).imp (fun d=>d.mono_left b) (fun d=>d.mono_left c)⟩
theorem Ż.union (a:Ż tiles Q A B) (b:Ż tiles Q A C):
 Ż tiles Q A (B∪C) := by
 refine ⟨disjoint_union_right.mpr ⟨a.1,b.1⟩,?_,?_⟩
 ·intro T h
  exact or_iff_not_imp_left.mpr fun e=>disjoint_union_left.mpr
   ⟨(a.2.1 T h).resolve_left e,(b.2.1 T h).resolve_left e⟩
 intro T h
 exact or_iff_not_imp_left.mpr fun e=>disjoint_union_left.mpr
  ⟨(a.2.2 T h).resolve_left e,(b.2.2 T h).resolve_left e⟩
theorem jH:Ż tiles Q A ∅ :=
 ⟨disjoint_empty_right _,fun _ _=>Or.inr (disjoint_empty_left _),
  fun _ _=>Or.inr (disjoint_empty_left _)⟩
def expand (tiles:Finset (Ő n t)) (A:Ő n t) :=
 A∪(tiles.filter fun T=>¬Disjoint A T).biUnion id
def bR (tiles:Finset (Ő n t)) (Q:Ő n k) (A:Ő n t) :=
 expand tiles A∪expand (Q.image fun T=>covered t {T}) A
theorem ai:Disjoint A (expand tiles B)↔
 Disjoint A B∧∀T∈tiles,Disjoint A T∨Disjoint B T := by
 rw [expand,disjoint_union_right]
 refine and_congr_right fun _=>?_
 constructor
 ·intro d T h
  exact or_iff_not_imp_right.mpr fun b=>d.mono_right
   (fun _ hx=>mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨h,b⟩,hx⟩)
 intro h
 apply disjoint_left.mpr
 intro x ax bx
 obtain ⟨T,ht,b⟩ := mem_biUnion.mp bx
 obtain ⟨m,d⟩ := mem_filter.mp ht
 exact disjoint_left.mp ((h _ m).resolve_right d) ax b
theorem cd:Ż tiles Q A B↔Disjoint A (bR tiles Q B) := by
 rw [bR,disjoint_union_right,ai,ai]
 simp only [Ż,forall_mem_image]
 exact ⟨fun h=>⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h=>⟨h.1.1,h.1.2,h.2.2⟩⟩
def Ÿ (tiles:Finset (Ő n t)) (Q:Ő n k) (A:Ő n t) :=
 A.Nonempty∧∀B C,B∪C=A→Ż tiles Q B C→B= ∅ ∨C= ∅
theorem Ÿ.left (h:Ÿ tiles Q A) (s:A⊆B∪C)
 (sep:Ż tiles Q B C) (hit:¬Disjoint A B):A⊆B := by
 have e:(A∩B)∪(A∩C)=A := by rw [←inter_union_distrib_left,inter_eq_left.mpr s]
 have z := (h.2 _ _ e (sep.mono inter_subset_right inter_subset_right)).resolve_left
  (mt disjoint_iff_inter_eq_empty.mpr hit)
 rw [z,union_empty] at e
 exact inter_eq_left.mp e
omit [NeZero M] in
theorem aa (a:Disjoint (supp f) A):pair f A=0 := by
 apply sum_eq_zero
 exact fun e h=>by simpa using disjoint_right.mp a h
theorem Ż.coeff (V:Ő n t) (a:Ż tiles Q (supp f) (supp g)):
 œ.coeff V Q (f+g)=œ.coeff V Q f*œ.coeff V Q g := by
 apply coeff_add
 apply disjoint_left.mpr
 intro T h i
 exact ((a.2.2 T (mem_filter.mp h).1).elim
  (fun d=>(mem_filter.mp h).2 (aa d)) (fun d=>(mem_filter.mp i).2 (aa d)))
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
def Ŕ (tiles:Finset (Ő n t)) :=
 ∀B∈tiles,∀C∈tiles,B≠C→Disjoint B C
variable {B C:Ő n t}
theorem nJ (sep:Ŕ tiles) (B:Ő n t) (h:C∈tiles):
 C⊆expand tiles B∨Disjoint (expand tiles B) C := by
 by_cases d:Disjoint B C
 ·right
  apply Disjoint.symm
  rw [ai]
  refine ⟨d.symm,fun T m=>or_iff_not_imp_right.mpr fun a=>
   sep _ h _ m (fun e=>a (e▸d))⟩
 exact Or.inl fun x hx=>mem_union_right _ (mem_biUnion.mpr
  ⟨C,mem_filter.mpr ⟨h,d⟩,hx⟩)
theorem eZ (sep:Ŕ tiles)
 (h:ϛ k tiles V) (B:Ő n t):
 ϛ k tiles (V∩expand tiles B) := by
 intro T m
 rw [inter_assoc]
 rcases nJ sep B m with a|a
 ·rw [inter_eq_right.mpr a]
  exact h T m
 rw [disjoint_iff_inter_eq_empty.mp a,inter_empty]
 intro j _ U
 simp [Ŷ]
omit [NeZero M] in
theorem bC (d:Disjoint (supp f) (supp g)):
 supp (f+g)=supp f∪supp g :=
 eq_of_subset_of_card_le bw (by
  rw [card_union_of_disjoint d]
  exact (ck d).symm.le)
omit [NeZero M] in
theorem Valid.left (sep:Ŕ tiles)
 (a:Valid k tiles A (f+g)) (h:Ż tiles Q (supp f) (supp g)):
 Valid k tiles A f := by
 constructor
 ·intro e out
  by_contra z
  have m:e∈supp (f+g) := (bC h.1).symm▸mem_union_left _ (mem_supp.mpr z)
  exact mem_supp.mp m (a.1 e out)
 intro W sub d
 have b := a.2 _ (inter_subset_left.trans sub) (eZ sep d (supp f))
 have z:Disjoint (supp g) (expand tiles (supp f)) :=
  ai.mpr ⟨h.symm.1,h.symm.2.1⟩
 rw [pair_add,aa (z.mono_right inter_subset_right),add_zero] at b
 refine Eq.trans (Eq.symm ?_) b
 apply sum_subset inter_subset_left
 intro e he no
 exact by_contra fun ne=>no (mem_inter.mpr ⟨he,mem_union_left _ (mem_supp.mpr ne)⟩)
theorem e3 (sep:Ŕ tiles) (a:f+g∈reps M k tiles A)
 (h:Ż tiles Q (supp f) (supp g)):f∈reps M k tiles A := by
 obtain ⟨val,b⟩ := mem_filter.mp a
 exact mem_filter.mpr ⟨ţ.mpr ((ţ.mp val).left sep h),b.iw h.1⟩
def Ŵ (f:Word n t M) (B:Ő n t):Word n t M := fun e=>if e∈B then f e else 0
omit [NeZero M] in
theorem e7 (s:B⊆supp f):supp (Ŵ f B)=B := by
 ext e
 by_cases a:e∈B
 ·simp [Ŵ,a,mem_supp.mp (s a)]
 simp [Ŵ,a]
omit [NeZero M] in
theorem nr (eq:B∪C=supp f) (d:Disjoint B C):Ŵ f B+Ŵ f C=f := by
 funext e
 by_cases a:e∈B
 ·simp [Ŵ,a,disjoint_left.mp d a]
 by_cases b:e∈C
 ·simp [Ŵ,a,b]
 have z:f e=0 := by
  by_contra h
  exact (mem_union.mp (eq.symm▸mem_supp.mpr h)).elim a b
 simp [Ŵ,z]
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
def model (M:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (A:Ő n t)
    (Q:Ő n k):Model (Œ n t) (Word n t M) where
 parts := (reps M k tiles A).filter fun f=>Ÿ tiles Q (supp f)
 ϣ := supp
 ban f := bR tiles Q (supp f)
 ne := fun _ h=>(mem_filter.mp h).2.1
 self := fun _ _=>subset_union_left.trans subset_union_left
 symm := fun _ _ _ _ d=>cd.mp (cd.mpr d).symm
def Ŧ (M:ℕ) [NeZero M] (tiles:Finset (Ő n t))
    (A:Ő n t) (Q:Ő n k) := (model M tiles A Q).ů A
def total (U:Finset (Word n t M)):Word n t M := ∑f∈U,f
omit [NeZero M] in
@[simp] theorem c0:total (∅ :Finset (Word n t M))=0 := by simp [total]
theorem Ϙ (h:f∈reps M k tiles A):supp f⊆A := by
 intro e he
 exact by_contra fun z=>mem_supp.mp he ((ţ.mp (mem_filter.mp h).1).1 e z)
theorem Ϻ:U∈Ŧ M tiles A Q↔
 (∀f∈U,f∈reps M k tiles A∧Ÿ tiles Q (supp f))∧
   ∀f∈U,∀g∈U,f≠g→Ż tiles Q (supp f) (supp g) := by
 rw [Ŧ,Model.mem]
 constructor
 ·exact fun ⟨s,h⟩=>⟨fun f hf=>mem_filter.mp (s hf),
   fun f hf g hg ne=>cd.mpr ((h f hf).2 g hg ne)⟩
 rintro ⟨h,a⟩
 exact ⟨fun _ m=>mem_filter.mpr (h _ m),fun f hf=>⟨Ϙ (h _ hf).1,
  fun g hg ne=>cd.mp (a f hf g hg ne)⟩⟩
theorem ώ (h:U∈Ŧ M tiles A Q) (s:S⊆U):
 S∈Ŧ M tiles A Q := Model.down h s
theorem Ϣ (h:U∈Ŧ M tiles A Q) (a:f∈U):
 f∈reps M k tiles A∧Ÿ tiles Q (supp f) := (Ϻ.mp h).1 f a
theorem d5 (h:U∈Ŧ M tiles A Q)
 (sep:∀g∈U,Ż tiles Q (supp f) (supp g)):
 Ż tiles Q (supp f) (supp (total U)) := by
 induction U using Finset.induction_on with
 | empty=>simpa [supp] using (jH (A := supp f) (tiles := tiles) (Q := Q))
 | @insert g U no ih=>
   have sub := subset_insert g U
   have hs := ih (ώ h sub) (fun _ m=>sep _ (sub m))
   rw [total,sum_insert no]
   exact ((sep g (mem_insert_self _ _)).union hs).mono (Subset.refl _) bw
theorem aR (h:insert f U∈Ŧ M tiles A Q) (no:f∉U):
 Ż tiles Q (supp f) (supp (total U)) := by
 have sub := subset_insert f U
 apply d5 (ώ h sub)
 intro g m
 exact (Ϻ.mp h).2 f (mem_insert_self _ _) g (sub m) (fun e=>no (e.symm▸m))
theorem ϗ (h:U∈Ŧ M tiles A Q):supp (total U)=U.biUnion supp := by
 induction U using Finset.induction_on with
 | empty=>simp [supp]
 | @insert g U no ih=>
   have a := aR h no
   rw [show total (insert g U)=g+total U from sum_insert no,
    bC a.1,biUnion_insert,ih (ώ h (subset_insert _ _))]
theorem az (h:U∈Ŧ M tiles A Q) (m:f∈U):
 supp f⊆supp (total U) := by
 rw [ϗ h]
 exact fun _ a=>mem_biUnion.mpr ⟨_,m,a⟩
theorem product (h:U∈Ŧ M tiles A Q) (V:Ő n t):
 coeff V Q (total U)=∏f∈U,coeff V Q f := by
 induction U using Finset.induction_on with
 | empty=>simp [coeff_zero]
 | @insert f U no ih=>
   rw [show total (insert f U)=f+total U from sum_insert no,
    (aR h no).coeff,prod_insert no,ih (ώ h (subset_insert _ _))]
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
theorem nK (a:U∈Ŧ M tiles A Q) (b:S∈Ŧ M tiles A Q)
 (sep:Ż tiles Q (supp (total U)) (supp (total S))):
 U∪S∈Ŧ M tiles A Q∧total (U∪S)=total U+total S := by
 have h (f) (m:f∈U) (g) (i:g∈S) :=
  sep.mono (az a m) (az b i)
 have dis:Disjoint U S := by
  apply disjoint_left.mpr
  intro f l r
  obtain ⟨e,p⟩ := (Ϣ a l).2.1
  exact disjoint_left.mp (h f l f r).1 p p
 refine ⟨Ϻ.mpr ⟨?_,?_⟩,sum_union dis⟩
 ·intro f hf
  exact (mem_union.mp hf).elim (Ϣ a) (Ϣ b)
 intro f hf g hg ne
 rcases mem_union.mp hf with l|l<;>rcases mem_union.mp hg with r|r
 ·exact (Ϻ.mp a).2 f l g r ne
 ·exact h f l g r
 ·exact (h g r f l).symm
 exact (Ϻ.mp b).2 f l g r ne
theorem a1 (sep:Ŕ tiles) (Q:Ő n k)
 (a:f∈reps M k tiles A):
 ∃U∈Ŧ M tiles A Q,total U=f := by
 generalize eq:supp f=B
 induction B using Finset.strongInductionOn generalizing f with
 | _ B ih=>
   rcases eq_empty_or_nonempty B with rfl|ne
   ·refine ⟨∅,Model.empty_mem,?_⟩
    rw [c0]
    funext e
    exact Eq.symm (by_contra fun h=>notMem_empty e (eq▸mem_supp.mpr h))
   by_cases linked:Ÿ tiles Q B
   ·refine ⟨{f},Model.fJ.mpr
     ⟨mem_filter.mpr ⟨a,by rwa [eq]⟩,Ϙ a⟩,by simp [total]⟩
   have cuttable:¬∀C D,C∪D=B→Ż tiles Q C D→C= ∅ ∨D= ∅ :=
    fun h=>linked ⟨ne,h⟩
   push Not at cuttable
   obtain ⟨C,D,h,d,cne,dne⟩ := cuttable
   rw [←h] at ih eq
   have l:supp (Ŵ f C)=C := e7 (by rw [eq];exact subset_union_left)
   have r:supp (Ŵ f D)=D := e7 (by rw [eq];exact subset_union_right)
   have add := nr eq.symm d.1
   have apart':Ż tiles Q (supp (Ŵ f C)) (supp (Ŵ f D)) := by rwa [l,r]
   have lc:C⊂C∪D := by
    obtain ⟨e,m⟩ := dne
    exact ⟨subset_union_left,fun s=>disjoint_right.mp d.1 m (s (mem_union_right _ m))⟩
   have rd:D⊂C∪D := by
    obtain ⟨e,m⟩ := cne
    exact ⟨subset_union_right,fun s=>disjoint_left.mp d.1 m (s (mem_union_left _ m))⟩
   obtain ⟨U,u,eu⟩ := ih _ lc (e3 sep (by rwa [add]) apart') l
   obtain ⟨S,s,es⟩ := ih _ rd (e3 sep (by rwa [add_comm,add]) apart'.symm) r
   obtain ⟨p,q⟩ := nK u s (by rwa [eu,es])
   exact ⟨_,p,by rw [q,eu,es,add]⟩
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
theorem c3 (a:U∈Ŧ M tiles A Q) (h:f∈U):
 Ż tiles Q (supp f) (supp (total (U.erase f)))∧f+total (U.erase f)=total U := by
 have e:insert f (U.erase f)∈Ŧ M tiles A Q := by rwa [insert_erase h]
 exact ⟨aR e (notMem_erase _ _),add_sum_erase U (fun g=>g) h⟩
theorem i1 (a:U∈Ŧ M tiles A Q) (h:f∈U)
 {e:Œ n t} (m:e∈supp f):total U e=f e := by
 obtain ⟨sep,eq⟩ := c3 a h
 have z:total (U.erase f) e=0 := by simpa using disjoint_left.mp sep.1 m
 rw [←eq,Pi.add_apply,z,add_zero]
theorem gL (a:U∈Ŧ M tiles A Q) (h:f∈U)
 (b:S∈Ŧ M tiles A Q) (r:g∈S)
 (eq:total U=total S) (hit:¬Disjoint (supp f) (supp g)):
 supp f⊆supp g := by
 obtain ⟨sep,add⟩ := c3 b r
 refine (Ϣ a h).2.left ?_ sep hit
 rw [←bC sep.1,add,←eq]
 exact az a h
theorem c5 (a:U∈Ŧ M tiles A Q) (b:S∈Ŧ M tiles A Q)
 (eq:total U=total S):U⊆S := by
 intro f hf
 obtain ⟨e,h⟩ := (Ϣ a hf).2.1
 have m := az a hf h
 rw [eq,ϗ b] at m
 obtain ⟨g,hg,v⟩ := mem_biUnion.mp m
 have hit:¬Disjoint (supp f) (supp g) := fun d=>disjoint_left.mp d h v
 have i := gL a hf b hg eq hit
 have j := gL b hg a hf eq.symm (fun d=>hit d.symm)
 have p:f=g := by
  funext x
  by_cases u:x∈supp f
  ·rw [←i1 a hf u,←i1 b hg (i u),eq]
  have z:f x=0 := by simpa using u
  have r:g x=0 := by simpa using (show x∉supp g from fun t=>u (j t))
  exact z.trans r.symm
 exact p.symm▸hg
theorem hR (h:U∈Ŧ M tiles A Q):Valid k tiles A (total U) := by
 induction U using Finset.induction_on with
 | empty=>rw [c0];exact valid_zero
 | @insert f U no ih=>
   rw [show total (insert f U)=f+total U from sum_insert no]
   have a := (Ϣ h (mem_insert_self _ _)).1
   exact (ţ.mp (mem_filter.mp a).1).add (ih (ώ h (subset_insert _ _)))
def aW (M k:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (A:Ő n t)
    (U:Finset (Word n t M)) := aE (ś M k tiles A) (total U)
theorem g0:aW M k tiles A ∅ := by
 rw [aW,c0]
 exact gt
theorem jc (sep:Ŕ tiles) (M:ℕ) [NeZero M]
 (A V:Ő n t) (Q:Ő n k):
 ∑f∈reps M k tiles A,coeff V Q f=
  (model M tiles A Q).restricted (coeff V Q) (aW M k tiles A) A := by
 symm
 apply sum_bij (fun U _=>total U)
 ·intro U hU
  obtain ⟨a,b⟩ := mem_filter.mp hU
  exact mem_filter.mpr ⟨ţ.mpr (hR a),b⟩
 ·intro U hU S hS eq
  have a := (mem_filter.mp hU).1
  have b := (mem_filter.mp hS).1
  exact Subset.antisymm (c5 a b eq) (c5 b a eq.symm)
 ·intro f hf
  obtain ⟨U,h,e⟩ := a1 sep Q hf
  exact ⟨U,mem_filter.mpr ⟨h,by rw [aW,e];exact (mem_filter.mp hf).2⟩,e⟩
 exact fun _ h=>(product (mem_filter.mp h).1 V).symm
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
theorem cross (a:U∈Ŧ M tiles A Q) (b:S⊆U):
 Ż tiles Q (supp (total S)) (supp (total (U \ S))) := by
 apply d5 (ώ a sdiff_subset)
 intro g hg
 apply Ż.symm
 apply d5 (ώ a b)
 intro f hf
 obtain ⟨m,no⟩ := mem_sdiff.mp hg
 exact (Ϻ.mp a).2 g m f (b hf) (fun e=>no (e.symm▸hf))
theorem iN (a:U∈Ŧ M tiles A Q) (b:S⊆U)
 (ok:aW M k tiles A U):aW M k tiles A S := by
 have eq:total S+total (U \ S)=total U := by
  unfold total
  rw [←sum_union sdiff_disjoint.symm,union_sdiff_of_subset b]
 unfold aW at ok
 rw [←eq] at ok
 exact ok.iw (cross a b).1
def Š (Q:Ő n k) (r:ℝ) (f:Word n t M) := r^(Ś Q f).card
def gQ (M:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (A:Ő n t)
    (Q:Ő n k) (r c:ℝ) :=
 ∀i,c*(∑f∈(model M tiles A Q).parts with i∈supp f,
  Š Q r f*c^(bR tiles Q (supp f)).card)≤c-1
def ej (M:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (A:Ő n t)
    (Q:Ő n k) (r c:ℝ) :=
 ∑U∈(model M tiles A Q).am (aW M k tiles A) A,
  (2:ℝ)^U.card*(∏f∈U,Š Q r f)*c^((model M tiles A Q).bu U).card<1
theorem lg {r c:ℝ} (b:Base k t M)
 (hr:∀x:ZMod M,x≠0→ ‖factor x‖ ≤r) (hc:1≤c)
 (sep:Ŕ tiles) (pack:ų t Q)
 (site:gQ M tiles A Q r c) (corr:ej M tiles A Q r c):
 dx tiles A Q := by
 refine jC b pack ?_
 intro V _ _ _
 rw [jc sep]
 have cp:0≤c := zero_le_one.trans hc
 refine Model.i0 hc ?_ g0 ?_
 ·intro e
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) cp) (site e)
  exact fun f _=>mul_le_mul_of_nonneg_right (decay hr V Q f) (pow_nonneg cp _)
 refine lt_of_le_of_lt (sum_le_sum ?_) corr
 intro U _
 apply mul_le_mul_of_nonneg_right _ (pow_nonneg cp _)
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 exact prod_le_prod (fun _ _=>norm_nonneg _) (fun f _=>decay hr V Q f)
end
end ő.œ
end
end
section
section
namespace ő.ş
open Finset Real
open scoped Classical
noncomputable section
variable {α β:Type} [DecidableEq α] [DecidableEq β]
omit [DecidableEq β] in
theorem cu {U:Finset α} {B:Finset β} {a:α→ℝ} {b:β→ℝ}
 (nb:∀x∈B,0≤b x) (read:β→α)
 (cover:∀u∈U,∃x∈B,read x=u∧a u≤b x):
 ∑u∈U,a u≤∑x∈B,b x := by
 calc
  _≤∑u∈U,∑x∈B with read x=u,b x := by
   apply sum_le_sum
   intro u hu
   obtain ⟨x,m,e,c⟩ := cover _ hu
   exact c.trans (single_le_sum (fun y h=>nb y (mem_filter.mp h).1)
    (mem_filter.mpr ⟨m,e⟩))
  _≤_ := by
   simp_rw [sum_filter]
   rw [sum_comm]
   apply sum_le_sum
   intro x h
   by_cases e:read x∈U
   ·simp [e]
   simp [e,nb x h]
omit [DecidableEq α] in
theorem bZ (B:Finset α) (a:α→ℝ) (pos:∀p,0≤a p):
 (∑U∈B.powerset,∏p∈U,a p)≤exp (∑p∈B,a p) := by
 rw [←prod_one_add,exp_sum]
 exact prod_le_prod (fun p _=>add_nonneg zero_le_one (pos _))
  (fun p _=>by rw [add_comm];exact add_one_le_exp _)
def bc (B:Finset β) (s:β→Finset α) (J:Finset α) :=
 B.filter fun p=>¬Disjoint (s p) J
omit [DecidableEq β] in
theorem lq {B:Finset β} {s:β→Finset α} {w:β→ℝ} {δ:ℝ}
 (pos:∀p,0≤w p)
 (one:∀i,∑p∈B with i∈s p,w p≤δ) (J:Finset α):
 ∑U∈(bc B s J).powerset,∏p∈U,w p≤exp (J.card*δ) := by
 refine (bZ _ _ pos).trans (exp_le_exp.mpr ?_)
 calc
  _≤∑p∈bc B s J,∑i∈J with i∈s p,w p := by
   apply sum_le_sum
   intro p h
   obtain ⟨i,a,b⟩ := not_disjoint_iff.mp (mem_filter.mp h).2
   exact single_le_sum (fun _ _=>pos p) (mem_filter.mpr ⟨b,a⟩)
  _≤_ := by
   simp_rw [sum_filter (s := J)]
   rw [sum_comm,←nsmul_eq_mul,←sum_const]
   apply sum_le_sum
   intro i hi
   rw [←sum_filter]
   apply le_trans _ (one i)
   exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
    (fun p _ _=>pos p)
end
end ő.ş
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
variable {T:Ő n t}
def ϔ (M k:ℕ) [NeZero M] (T:Ő n t) :=
 (code M k {T} T).filter fun f=>f≠0
theorem gJ (sep:Ŕ tiles) (val:Valid k tiles A f)
 (sub:T⊆A) (m:T∈tiles) (hit:¬Disjoint (supp f) T):
 Ŵ f T∈ϔ M k T := by
 refine mem_filter.mpr ⟨ţ.mpr ⟨fun e h=>by simp [Ŵ,h],?_⟩,?_⟩
 ·intro W h ok
  have eq:pair (Ŵ f T) W=pair f W :=
   sum_congr rfl fun e he=>by simp [Ŵ,h he]
  rw [eq]
  apply val.2 W (h.trans sub)
  intro B hb
  by_cases e:T=B
  ·rw [←e]
   exact ok _ (mem_singleton_self _)
  rw [disjoint_iff_inter_eq_empty.mp ((sep T m B hb e).mono_left h)]
  intro j _ X
  simp [Ŷ]
 obtain ⟨x,a,b⟩ := not_disjoint_iff.mp hit
 intro zero
 have z := congrFun zero x
 exact mem_supp.mp a (by simpa [Ŵ,b] using z)
omit [NeZero M] in
theorem bz (f:Word n t M) (T:Ő n t):
 supp (Ŵ f T)=supp f∩T := by
 ext e
 by_cases a:e∈T<;>simp [Ŵ,a]
omit [NeZero M] in
theorem fq (sep:Ŕ tiles) (m:T∈tiles) (A:Ő n t):
 Ż tiles (∅ :Ő n k) (A∩T) (A \ T) := by
 refine ⟨sdiff_disjoint.symm.mono_left inter_subset_right,?_,by simp⟩
 intro C h
 by_cases e:T=C
 ·exact Or.inr (e▸sdiff_disjoint)
 exact Or.inl ((sep T m C h e).mono_left inter_subset_right)
theorem peel (sep:Ŕ tiles) (sub:T⊆A) (m:T∈tiles)
 (a:f∈(model M tiles A Q).parts) (hit:¬Disjoint (supp f) T):
 ∃U∈Ŧ M tiles A Q,f=Ŵ f T+total U∧
  Ŵ f T∈ϔ M k T∧
  Disjoint (supp (Ŵ f T)) (supp (total U))∧
  ∀g∈U,wt g<wt f∧¬Disjoint (supp g) (bR tiles Q T) := by
 obtain ⟨r,conn⟩ := mem_filter.mp a
 let V := supp f \ T
 have cv:supp (Ŵ f V)=V := e7 sdiff_subset
 have ct := bz f T
 have sum:Ŵ f T+Ŵ f V=f := by
  funext e
  by_cases z:f e=0
  ·simp [Ŵ,z]
  by_cases h:e∈T<;>simp [Ŵ,V,h,z]
 have ap:Ż tiles (∅ :Ő n k) (supp (Ŵ f T)) (supp (Ŵ f V)) := by
  rw [ct,cv]
  exact fq sep m _
 have v:Ŵ f V∈reps M k tiles A := e3 sep (by rwa [add_comm,sum]) ap.symm
 obtain ⟨U,b,e⟩ := a1 sep Q v
 have eq:supp (total U)=V := e▸cv
 have eq':f=Ŵ f T+total U := by rw [e,sum]
 have l := gJ sep (ţ.mp (mem_filter.mp r).1) sub m hit
 refine ⟨U,b,eq',l,by rw [e];exact ap.1,?_⟩
 intro g hg
 have sg := az b hg
 rw [eq] at sg
 have strict:V⊂supp f := by
  obtain ⟨x,p,q⟩ := not_disjoint_iff.mp hit
  exact ⟨sdiff_subset,fun s=>(mem_sdiff.mp (s p)).2 q⟩
 refine ⟨(card_le_card sg).trans_lt (card_lt_card strict),?_⟩
 intro no
 have one := (cd.mpr no).mono (Subset.refl _) (ct.le.trans inter_subset_right)
 obtain ⟨two,add⟩ := c3 b hg
 have combo := one.union two
 have all:supp g∪(supp (Ŵ f T)∪supp (total (U.erase g)))=supp f := by
  rw [union_left_comm,←bC two.1,add,e,←bC ap.1,sum]
 have z := (conn.2 _ _ all combo).resolve_left (Ϣ b hg).2.1.ne_empty
 obtain ⟨x,p,q⟩ := not_disjoint_iff.mp hit
 have y:x∈supp (Ŵ f T) := ct.symm▸mem_inter.mpr ⟨p,q⟩
 exact notMem_empty _ (z▸mem_union_left (supp (total (U.erase g))) y)
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {δ l:ℝ}
def ŷ (l:ℝ) (f:Word n t M) := 2*exp (-(l*wt f))
omit [NeZero M] in
theorem bU (l:ℝ) (f:Word n t M):0≤ŷ l f := by
 unfold ŷ
 positivity
theorem ϡ (h:U∈Ŧ M tiles A Q):
 wt (total U)=∑f∈U,wt f := by
 induction U using Finset.induction_on with
 | empty=>simp [wt,supp]
 | @insert f U no ih=>
   rw [show total (insert f U)=f+total U from sum_insert no,
    ck (aR h no).1,sum_insert no,ih (ώ h (subset_insert _ _))]
theorem iX (l:ℝ) (h:U∈Ŧ M tiles A Q):
 ∏f∈U,ŷ l f=2^U.card*exp (-(l*wt (total U))) := by
 simp only [ŷ,prod_mul_distrib,prod_const,←exp_sum,sum_neg_distrib,
  ←mul_sum,ϡ h,Nat.cast_sum]
theorem lE (l:ℝ) (h:U∈Ŧ M tiles A Q)
 (d:Disjoint (supp g) (supp (total U))):
 ŷ l (g+total U)≤ŷ l g*∏f∈U,ŷ l f := by
 rw [iX l h,ŷ,ŷ,ck d,Nat.cast_add,mul_add,neg_add,exp_add,←mul_assoc,←mul_assoc]
 apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
 exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
def d3 (M k:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (Q:Ő n k)
    (l δ:ℝ) := ∀T∈tiles,
 (∑f∈ϔ M k T,ŷ l f)*exp ((bR tiles Q T).card*δ)≤δ
def dK (M:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (A:Ő n t)
    (Q:Ő n k) (l δ:ℝ) := ∀e,∑f∈(model M tiles A Q).parts
      with e∈supp f,ŷ l f≤δ
theorem aL (sep:Ŕ tiles) (sub:∀T∈tiles,T⊆A)
 (cover:∀e∈A,∃T∈tiles,e∈T) (dp:0≤δ)
 (loc:d3 M k tiles Q l δ):dK M tiles A Q l δ := by
 let D := model M tiles A Q
 let P (r:ℕ) := D.parts.filter fun f=>wt f<r
 have bound (r:ℕ) (e:Œ n t):∑f∈P r with e∈supp f,ŷ l f≤δ := by
  induction r generalizing e with
  | zero=>simpa [P] using dp
  | succ r ih=>
    by_cases h:e∈A
    ·obtain ⟨T,m,hit⟩ := cover e h
     let B := bc (P r) supp (bR tiles Q T)
     let X := ϔ M k T ×ˢ B.powerset
     let w (z:Word n t M×Finset (Word n t M)) :=
      ŷ l z.1*∏g∈z.2,ŷ l g
     have enc (f) (hf:f∈(P (r+1)).filter fun f=>e∈supp f):
      ∃z∈X,z.1+total z.2=f∧ŷ l f≤w z := by
      obtain ⟨hf,i⟩ := mem_filter.mp hf
      obtain ⟨a,b⟩ := mem_filter.mp hf
      obtain ⟨U,u,eq,v,d,c⟩ := peel sep (sub _ m) m a (fun z=>disjoint_left.mp z i hit)
      have inc:U⊆B := by
       intro g hg
       exact mem_filter.mpr ⟨mem_filter.mpr ⟨(Model.mem.mp u).1 hg,
        (c g hg).1.trans_le (Nat.le_of_lt_succ b)⟩,(c g hg).2⟩
      refine ⟨(Ŵ f T,U),mem_product.mpr ⟨v,mem_powerset.mpr inc⟩,eq.symm,?_⟩
      exact (congrArg (ŷ l) eq).le.trans (lE l u d)
     have pos (x) (_:x∈X):0≤w x :=
      mul_nonneg (bU _ _) (prod_nonneg fun _ _=>bU _ _)
     apply (cu pos (fun z=>z.1+total z.2) enc).trans
     unfold X w
     rw [sum_product]
     simp only [←mul_sum,←sum_mul]
     apply le_trans _ (loc T m)
     apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _=>bU _ _)
     exact lq (bU _) ih _
    have z:(P (r+1)).filter (fun f=>e∈supp f)= ∅ := by
     apply eq_empty_of_forall_notMem
     intro f hf
     obtain ⟨m,i⟩ := mem_filter.mp hf
     exact h (Ϙ (mem_filter.mp (mem_filter.mp m).1).1 i)
    rwa [z,sum_empty]
 intro e
 have eq:P (A.card+1)=D.parts := filter_eq_self.mpr fun f hf=>
  Nat.lt_succ_of_le (card_le_card (Ϙ (mem_filter.mp hf).1))
 simpa only [eq] using bound (A.card+1) e
end
end ő.œ
end
end
section
section
namespace ő.ş
open Finset Real
open scoped Classical
noncomputable section
variable {α β:Type} [DecidableEq α] [DecidableEq β]
variable {γ:Type} [DecidableEq γ]
omit [DecidableEq α] in
theorem e2 (B:Finset α) (v:α→ℝ)
 (pos:∀p,0≤v p) (small:exp (∑p∈B,v p)<2):
 (∑S∈B.powerset with S.Nonempty,∏p∈S,v p)<1 := by
 have a := (bZ B v pos).trans_lt small
 have eq:(B.powerset.filter fun S=>S.Nonempty)=B.powerset.erase ∅ := by
  ext S
  simp only [mem_filter,mem_erase,nonempty_iff_ne_empty,and_comm]
 rw [eq]
 rw [←add_sum_erase _ _ (mem_powerset.mpr (empty_subset _)),prod_empty] at a
 linarith
omit [DecidableEq α] in
theorem indexed {B:Finset β} {s:β→Finset γ} {w:β→ℝ} {δ:ℝ}
 (pos:∀p,0≤w p)
 (one:∀i,∑p∈B with i∈s p,w p≤δ)
 {J:Finset α} (roots:Finset α→Finset γ) {v:α→ℝ}
 (vp:∀i,0≤v i) (small:exp (∑i∈J,v i)<2)
 {X:Finset (Finset β)} {a:Finset β→ℝ}
 (enc:∀U∈X,∃S∈J.powerset,S.Nonempty∧U⊆bc B s (roots S)∧
   a U≤((∏i∈S,v i)*exp (-((roots S).card*δ)))*∏p∈U,w p):
 ∑U∈X,a U<1 := by
 let L := J.powerset.filter fun S=>S.Nonempty
 let Y (S) := (bc B s (roots S)).powerset
 let d (S:Finset α) := (∏i∈S,v i)*exp (-((roots S).card*δ))
 have nn (S):0≤d S := mul_nonneg (prod_nonneg fun _ _=>vp _) (exp_pos _).le
 let b (S:Finset α) (U:Finset β) :=
  if U∈Y S then d S*∏p∈U,w p else 0
 have bn (S U):0≤b S U := by
  unfold b
  split
  ·exact mul_nonneg (nn S) (prod_nonneg fun _ _=>pos _)
  exact le_rfl
 have step (U) (h:U∈X):a U≤∑S∈L,b S U := by
  obtain ⟨S,m,p,sub,e⟩ := enc _ h
  apply le_trans _ (single_le_sum (fun i _=>bn i U) (mem_filter.mpr ⟨m,p⟩:S∈L))
  simpa only [b,if_pos (show U∈Y S from mem_powerset.mpr sub)] using e
 apply lt_of_le_of_lt (sum_le_sum step)
 rw [sum_comm]
 refine lt_of_le_of_lt (sum_le_sum ?_) (e2 J v vp small)
 intro S _
 have cnt:∑U∈X,b S U≤d S*∑U∈Y S,∏p∈U,w p := by
  unfold b
  rw [←sum_filter,mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h=>(mem_filter.mp h).2)
   (fun U _ _=>mul_nonneg (nn S) (prod_nonneg fun _ _=>pos _))
 apply cnt.trans
 apply (mul_le_mul_of_nonneg_left (lq pos one (roots S)) (nn S)).trans
 unfold d
 rw [mul_assoc,←exp_add,neg_add_cancel,exp_zero,mul_one]
end
end ő.ş
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
def dA (M:ℕ) [NeZero M] (tiles:Finset (Ő n t))
    (A:Ő n t) (Q:Ő n k) (r c l:ℝ) :=
 ∀f∈(model M tiles A Q).parts,Š Q r f*c^(bR tiles Q (supp f)).card≤
  exp (-(l*wt f))*exp (-(l*wt f))
theorem kB (hc:1≤c) (lp:0≤l) (d:c*δ≤c-1)
 (small:dK M tiles A Q l δ) (dec:dA M tiles A Q r c l):
 gQ M tiles A Q r c := by
 intro e
 refine le_trans (mul_le_mul_of_nonneg_left (le_trans (sum_le_sum ?_) (small e))
  (zero_le_one.trans hc)) d
 intro f h
 apply (dec _ (mem_filter.mp h).1).trans
 have le:exp (-(l*wt f))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
 exact mul_le_mul_of_nonneg_right (le.trans (by norm_num:(1:ℝ)≤2)) (exp_pos _).le
theorem kZ (hc:1≤c) (rp:0≤r)
 (dec:dA M tiles A Q r c l) (a:U∈Ŧ M tiles A Q):
 (2:ℝ)^U.card*(∏f∈U,Š Q r f)*c^((model M tiles A Q).bu U).card≤
   exp (-(l*wt (total U)))*∏f∈U,ŷ l f := by
 have cp := zero_le_one.trans hc
 have z:((model M tiles A Q).bu U).card≤∑f∈U,(bR tiles Q (supp f)).card :=
  card_biUnion_le
 have Ş (f:Word n t M):0≤Š Q r f := pow_nonneg rp _
 have le := pow_le_pow_right₀ hc z
 rw [←prod_pow_eq_pow_sum] at le
 apply (mul_le_mul_of_nonneg_left le (mul_nonneg (by positivity)
  (prod_nonneg fun _ _=>Ş _))).trans
 rw [mul_assoc,←prod_mul_distrib]
 apply (mul_le_mul_of_nonneg_left (prod_le_prod
  (fun f _=>mul_nonneg (Ş f) (pow_nonneg cp _))
  (fun f h=>dec _ ((Model.mem.mp a).1 h))) (by positivity)).trans
 rw [iX _ a,prod_mul_distrib,←exp_sum,sum_neg_distrib,←mul_sum,←Nat.cast_sum,
  ←ϡ a]
 exact le_of_eq (by ring)
theorem ff {ι:Type} {I:Finset ι} (roots:Finset ι→Ő n t)
 (bG:ι→ℝ) (small:exp (∑i∈I,exp (-bG i))<2)
 (hc:1≤c) (rp:0≤r)
 (mass:dK M tiles A Q l δ) (dec:dA M tiles A Q r c l)
 (enc:∀U∈(model M tiles A Q).am (aW M k tiles A) A,
   ∃S⊆I,S.Nonempty∧
    (∀f∈U,¬Disjoint (supp f) (roots S))∧
    (∑i∈S,bG i)+(roots S).card*δ≤l*wt (total U)):
 ej M tiles A Q r c := by
 apply indexed (bU _) mass roots (fun _=>(exp_pos _).le) small
 intro U h
 obtain ⟨S,m,ne,hit,b⟩ := enc U h
 have a:U∈Ŧ M tiles A Q := (mem_filter.mp h).1
 refine ⟨S,mem_powerset.mpr m,ne,fun f hf=>
  mem_filter.mpr ⟨(Model.mem.mp a).1 hf,hit f hf⟩,?_⟩
 refine (kZ hc rp dec a).trans (mul_le_mul_of_nonneg_right ?_
  (prod_nonneg fun _ _=>bU _ _))
 rw [←exp_sum,←exp_add,exp_le_exp,sum_neg_distrib]
 linarith
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {ι:Type} {I:Finset ι} {ŵ:ι→Ő n t} {scale:ι→ℝ} {L:ℝ}
def ey (M k:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (A:Ő n t)
    (I:Finset ι) (ŵ:ι→Ő n t) (scale:ι→ℝ) (L:ℝ) :=
 ∀g∈ś M k tiles A,∃R⊆I,∃z:ι→Word n t M,
  (∑i∈R,z i)=g∧(∑i∈R,scale i)≤L*wt g∧
    ∀i∈R,z i∈ś M k tiles A∧supp (z i)⊆ŵ i
def bE (I:Finset ι) (ŵ:ι→Ő n t) (scale:ι→ℝ)
    (L:ℝ) (W B:Ő n t) :=
 ∀i∈I,ŵ i⊆B∨4*L*((ŵ i∩(W∪B)).card:ℝ)≤ scale i
theorem fs (R:Finset ι) (z:ι→Word n t M)
 (a:∀i∈R,z i∈ś M k tiles A):
 ∑i∈R,z i∈ś M k tiles A := by
 induction R using Finset.induction_on with
 | empty=>rw [sum_empty];exact b6
 | @insert i R no ih=>
   rw [sum_insert no]
   exact aH (a _ (mem_insert_self _ _)) (ih (fun j h=>a _ (mem_insert_of_mem h)))
omit [NeZero M] in
theorem mK (R:Finset ι) (z:ι→Word n t M) (W:Ő n t)
 (sub:∀i∈R,supp (z i)⊆ŵ i):
 (supp (∑i∈R,z i)∩W).card≤∑i∈R,(ŵ i∩W).card := by
 apply le_trans _ (card_biUnion_le (s := R) (t := fun i=>ŵ i∩W))
 apply card_le_card
 intro e he
 obtain ⟨a,b⟩ := mem_inter.mp he
 by_contra no
 apply mem_supp.mp a
 rw [Finset.sum_apply]
 apply sum_eq_zero
 intro i hi
 exact by_contra fun h=>no (mem_biUnion.mpr
  ⟨i,hi,mem_inter.mpr ⟨sub i hi (mem_supp.mpr h),b⟩⟩)
theorem k8 (lp:0<L) (sp:∀i∈I,0≤ scale i)
 (short:ey M k tiles A I ŵ scale L)
 (light:bE I ŵ scale L W B)
 (a:g∈ś M k tiles A):
 ∃u∈ś M k tiles A,(∀e∉B,u e=g e)∧
  4*(supp u∩(W∪B)).card≤wt g := by
 obtain ⟨R,m,z,eq,b,d⟩ := short _ a
 let S := R.filter fun i=>¬ŵ i⊆B
 have s:S⊆R := filter_subset _ _
 refine ⟨_,fs S z (fun i h=>(d i (s h)).1),?_,?_⟩
 ·intro e out
  rw [←eq,Finset.sum_apply,Finset.sum_apply]
  apply sum_subset s
  intro i h no
  have sub:ŵ i⊆B := by_contra fun n=>no (mem_filter.mpr ⟨h,n⟩)
  exact by_contra fun ne=>out (sub ((d i h).2 (mem_supp.mpr ne)))
 have bound := (sum_le_sum (s := S) fun i h=>
  (light i (m (s h))).resolve_left (mem_filter.mp h).2).trans
  ((sum_le_sum_of_subset_of_nonneg s (fun i h _=>sp i (m h))).trans b)
 rw [←mul_sum,←Nat.cast_sum] at bound
 have c := mK (ŵ := ŵ) S z (W∪B) (fun i h=>(d i (s h)).2)
 apply (Nat.mul_le_mul_left 4 c).trans
 apply (Nat.cast_le (α := ℝ)).mp
 rw [Nat.cast_mul,Nat.cast_ofNat]
 apply (mul_le_mul_iff_right₀ lp).mp
 rwa [←mul_assoc,mul_comm L]
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {ι:Type} {I:Finset ι} {ŵ:ι→Ő n t} {scale:ι→ℝ} {L:ℝ}
theorem jE (s:supp f⊆W) (light:4*(supp g∩W).card≤wt g):
 score f≤ score (f+g) := by
 by_cases zero:g=0
 ·simp [zero]
 have gp:0<wt g := by
  apply card_pos.mpr
  obtain ⟨x,hx⟩ := Function.ne_iff.mp zero
  exact ⟨x,mem_supp.mpr hx⟩
 have ei:(supp f∩supp g).card≤(supp g∩W).card :=
  card_le_card fun _ e=>mem_inter.mpr ⟨(mem_inter.mp e).2,s (mem_inter.mp e).1⟩
 have sub:(supp f∪supp g) \ (supp f∩supp g)⊆supp (f+g) := by
  intro e he
  obtain ⟨a,no⟩ := mem_sdiff.mp he
  rcases mem_union.mp a with b|b
  ·have z:g e=0 := by simpa using (show e∉supp g from fun p=>no (mem_inter.mpr ⟨b,p⟩))
   simpa [z] using b
  have z:f e=0 := by simpa using (show e∉supp f from fun p=>no (mem_inter.mpr ⟨p,b⟩))
  simpa [z] using b
 have c := card_le_card sub
 rw [card_sdiff_of_subset (inter_subset_left.trans subset_union_left)] at c
 have a := card_union_add_card_inter (supp f) (supp g)
 apply (dM ?_).le
 unfold wt at*
 omega
theorem ja (lp:0<L) (sp:∀i∈I,0≤ scale i)
 (short:ey M k tiles A I ŵ scale L)
 (light:bE I ŵ scale L W B)
 (s:supp f⊆W) (Ϟ:¬aE (ś M k tiles A) f):
 ∃g∈ś M k tiles A,supp g⊆B∧score (f+g)<score f := by
 unfold aE at Ϟ
 push Not at Ϟ
 obtain ⟨g,m,better⟩ := Ϟ
 let E := (ś M k tiles A).filter fun v=>∀e∉B,v e=g e
 have h:g∈E := mem_filter.mpr ⟨m,fun _ _=>rfl⟩
 obtain ⟨v,mv,min⟩ := exists_min_image E wt ⟨_,h⟩
 obtain ⟨a,eq⟩ := mem_filter.mp mv
 obtain ⟨u,b,e,c⟩ := k8 lp sp short light a
 have ext (x) (out:x∉B):u x=g x := (e _ out).trans (eq x out)
 have l := c.trans (min u (mem_filter.mpr ⟨b,ext⟩))
 have sub:supp (g+ -u)⊆B := by
  intro x hx
  by_contra out
  exact mem_supp.mp hx (by simp [ext x out])
 refine ⟨g+ -u,aH m (aO b),sub,?_⟩
 have step := jE (bw.trans (union_subset_union s sub)) l
 rw [add_assoc,neg_add_cancel_right] at step
 exact step.trans_lt better
theorem kU (lp:0<L) (sp:∀i∈I,0≤ scale i)
 (short:ey M k tiles A I ŵ scale L)
 (a:U∈(model M tiles A Q).am (aW M k tiles A) A)
 (light:bE I ŵ scale L (supp (total U)) B)
 (hf:f∈U):¬Disjoint (supp f) B := by
 obtain ⟨ok,_,ne⟩ := mem_filter.mp a
 have m:U∈Ŧ M tiles A Q := ok
 obtain ⟨S,sub,good,Ϟ⟩ := nt
  (fun V v _ i=>iN (ώ m v) i) ne hf
 have no:f∉S := fun h=>notMem_erase _ _ (sub h)
 have inc:insert f S⊆U := insert_subset hf (sub.trans (erase_subset _ _))
 have inside:supp (total (insert f S))⊆supp (total U) := by
  rw [ϗ (ώ m inc),ϗ m]
  exact biUnion_subset_biUnion_of_subset_left supp inc
 obtain ⟨g,hg,contained,imp⟩ := ja lp sp short light inside Ϟ
 have d := (aR (ώ m inc) no).1
 intro cJ
 have dis := (disjoint_union_right.mpr ⟨d,cJ.mono_right contained⟩).mono_right
  (bw (f := total S) (g := g))
 rw [show total (insert f S)=f+total S from sum_insert no,add_assoc,b7 dis,b7 d] at imp
 exact (Nat.lt_of_add_lt_add_left imp).not_ge (good g hg)
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {ι:Type} {I:Finset ι} {ŵ:ι→Ő n t} {scale:ι→ℝ} {L:ℝ}
variable {C₀ b:ℝ}
def Closure (A:Ő n t) (I:Finset ι) (ŵ:ι→Ő n t)
    (scale:ι→ℝ) (L C₀:ℝ) :=
 ∀W⊆A,∃R⊆I,(∑i∈R,scale i)≤C₀*W.card∧
  bE I ŵ scale L W (R.biUnion ŵ)
theorem m5 (lp:0<L)
 (short:ey M k tiles A I ŵ scale L)
 (close:Closure A I ŵ scale L C₀) (count:∀i∈I,(ŵ i).card≤2*scale i)
 (dp:0≤δ) (d:2*δ≤b) (budget:2*b*C₀≤l)
 (small:exp (∑i∈I,exp (-(b*scale i)))<2)
 (hc:1≤c) (rp:0≤r)
 (mass:dK M tiles A Q l δ) (dec:dA M tiles A Q r c l):
 ej M tiles A Q r c := by
 have sp (i) (h:i∈I):0≤ scale i := by
  linarith [count i h,Nat.cast_nonneg (α := ℝ) (ŵ i).card]
 refine ff (fun R=>R.biUnion ŵ) (fun i=>b*scale i)
  small hc rp mass dec ?_
 intro U h
 have a:U∈Ŧ M tiles A Q := (mem_filter.mp h).1
 have s:supp (total U)⊆A := by
  rw [ϗ a]
  intro e he
  obtain ⟨f,hf,m⟩ := mem_biUnion.mp he
  exact Ϙ (Ϣ a hf).1 m
 obtain ⟨R,sub,Ş,light⟩ := close _ s
 have hit:∀f∈U,¬Disjoint (supp f) (R.biUnion ŵ) :=
  fun _ m=>kU lp sp short h light m
 obtain ⟨f,hf⟩ := nonempty_iff_ne_empty.mpr (mem_filter.mp h).2.1
 refine ⟨R,sub,nonempty_iff_ne_empty.mpr (fun z=>hit _ hf (by rw [z];simp)),hit,?_⟩
 have root:((R.biUnion ŵ).card:ℝ)≤2*(∑i∈R,scale i) := by
  have a := Nat.cast_le (α := ℝ) |>.mpr
   (card_biUnion_le (s := R) (t := ŵ))
  rw [Nat.cast_sum] at a
  rw [mul_sum]
  exact a.trans (sum_le_sum fun i hi=>count i (sub hi))
 rw [←mul_sum]
 have bp:0≤b := by linarith
 let z := ∑i∈R,scale i
 have zp:0≤z := sum_nonneg fun i hi=>sp _ (sub hi)
 change b*z+_≤_
 calc
  _≤b*z+2*z*δ := add_le_add_right (mul_le_mul_of_nonneg_right root dp) _
  _=(b+2*δ)*z := by ring
  _≤(2*b)*(C₀*wt (total U)) := mul_le_mul (by linarith) Ş zp (by positivity)
  _≤_ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg _)
theorem gD (base:Base k t M) (sep:Ŕ tiles)
 (sub:∀T∈tiles,T⊆A) (cover:∀e∈A,∃T∈tiles,e∈T)
 (pack:ų t Q) (lp:0<L)
 (short:ey M k tiles A I ŵ scale L)
 (close:Closure A I ŵ scale L C₀) (count:∀i∈I,(ŵ i).card≤2*scale i)
 (dp:0≤δ) (d:2*δ≤b) (budget:2*b*C₀≤l)
 (small:exp (∑i∈I,exp (-(b*scale i)))<2)
 (hc:1≤c) (rp:0≤r) (pos:0≤l)
 (hr:∀x:ZMod M,x≠0→ ‖factor x‖ ≤r)
 (gap:c*δ≤c-1) (loc:d3 M k tiles Q l δ)
 (dec:dA M tiles A Q r c l):dx tiles A Q := by
 have mass := aL sep sub cover dp loc
 exact lg base hr hc sep pack (kB hc pos gap mass dec)
  (m5 lp short close count dp d budget small hc rp mass dec)
end
end ő.œ
end
end
section
section
namespace ő.ŗ
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {X U:Finset (Fin n)}
 {v:Œ n t→ℤ} {z:Œ n k→ℤ} {x:Fin n}
def moment (v:Œ n t→ℤ) (S:Finset (Fin n)) :=
 ∑e:Œ n t with S⊆e.val,v e
def shadow (t:ℕ) (z:Œ n k→ℤ) (e:Œ n t) := moment z e.val
def Integral (k:ℕ) (v:Œ n t→ℤ) :=
 ∀S:Finset (Fin n),S.card<t→(L k t S.card:ℤ)∣moment v S
def On (X U:Finset (Fin n)) (j:ℕ) (v:Œ n t→ℤ) :=
 ∀e,v e≠0→e.val⊆X∧(e.val∩U).card<j
theorem fR (v w:Œ n k→ℤ):
 shadow t (v+w)=shadow t v+shadow t w := by
 funext
 simp [shadow,moment,sum_add_distrib]
theorem eO (e:Œ n t) (v:Œ n t→ℤ):moment v e.val=v e := by
 have eq:((univ:Ő n t).filter fun f=>e.val⊆f.val)={e} := by
  ext f
  simp only [mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨fun s=>Subtype.ext (eq_of_subset_of_card_le s
   (f.property.trans e.property.symm).le).symm,fun a=>a▸Subset.refl _⟩
 rw [moment,eq,sum_singleton]
theorem dS (S:Finset (Fin n)) (le:S.card≤t) (z:Œ n k→ℤ):
 moment (shadow t z) S=(L k t S.card:ℤ)*moment z S := by
 change (∑e:Œ n t with S⊆e.val,∑B:Œ n k with e.val⊆B.val,z B)=_
 simp only [sum_filter (s := (univ:Ő n k))]
 unfold moment
 rw [sum_comm,sum_filter,mul_sum]
 apply sum_congr rfl
 intro B _
 by_cases h:S⊆B.val
 ·rw [if_pos h,←sum_filter,filter_filter,sum_const,nsmul_eq_mul,
   aS (⟨S,rfl⟩:Œ n S.card) _ le h,B.property]
  rfl
 rw [if_neg h,mul_zero]
 exact sum_eq_zero fun e he=>if_neg fun a=>h ((mem_filter.mp he).2.trans a)
theorem bH (t:ℕ) (z:Œ n k→ℤ):Integral k (shadow t z) := by
 intro S le
 rw [dS S le.le]
 exact dvd_mul_right _ _
theorem Integral.sub {w:Œ n t→ℤ} (a:Integral k v) (b:Integral k w):
 Integral k (v-w) := by
 intro S hs
 simp only [moment,Pi.sub_apply,sum_sub_distrib]
 exact dvd_sub (a S hs) (b S hs)
theorem On.shadow (h:On X U j z) (t:ℕ):On X U j (ŗ.shadow t z) := by
 intro e ne
 unfold ŗ.shadow moment at ne
 obtain ⟨B,b,g⟩ := exists_ne_zero_of_sum_ne_zero ne
 have s := (mem_filter.mp b).2
 exact ⟨s.trans (h B g).1,(card_le_card (inter_subset_inter s (Subset.refl _))).trans_lt (h B g).2⟩
theorem On.combine {w:Œ n t→ℤ} (a:On X U j v) (b:On X U j w)
 {f:Œ n t→ℤ} (h:∀e,v e=0→w e=0→f e=0):On X U j f := by
 intro e ne
 by_cases u:v e=0
 ·exact b e (fun d=>ne (h e u d))
 exact a e u
theorem On.add {w:Œ n t→ℤ} (a:On X U j v) (b:On X U j w):
 On X U j (v+w) := a.combine b (fun e s t=>by simp [s,t])
theorem On.sub {w:Œ n t→ℤ} (a:On X U j v) (b:On X U j w):
 On X U j (v-w) := a.combine b (fun e s t=>by simp [s,t])
theorem On.enlarge {Y:Finset (Fin n)} (a:On X U j v) (s:X⊆Y):On Y U j v :=
 fun e h=>⟨(a e h).1.trans s,(a e h).2⟩
end
end ő.ŗ
end
end
section
section
namespace ő.ŗ
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {X U:Finset (Fin n)}
 {v:Œ n t→ℤ} {z:Œ n k→ℤ} {x:Fin n}
def inverse (X:Finset (Fin n)) (v:Œ n t→ℤ) (B:Œ n k):ℤ :=
 ∑S∈X.powerset,if B.val⊆X \ S then
  (-1:ℤ)^S.card*(moment v S/(L k t S.card:ℤ)) else 0
theorem cM (v:Œ n t→ℤ) {S:Finset (Fin n)} (lt:t<S.card):
 moment v S=0 := by
 apply sum_eq_zero
 intro e he
 exact False.elim (lt.not_ge ((card_le_card (mem_filter.mp he).2).trans_eq e.property))
theorem factor (hk:t≤k) (v:Œ n t→ℤ) (div:Integral k v)
 (S:Finset (Fin n)):
 ((k-S.card).choose (k-t):ℤ)*(moment v S/(L k t S.card:ℤ))=moment v S := by
 by_cases h:S.card≤t
 ·have eq:(k-S.card).choose (k-t)=L k t S.card := by
   rw [L,←Nat.choose_symm (show t-S.card≤k-S.card by omega)]
   rw [show k-S.card-(t-S.card)=k-t by omega]
  rw [eq]
  by_cases a:S.card<t
  ·exact Int.mul_ediv_cancel' (div _ a)
  simp [L,show S.card=t by omega]
 simp [cM v (lt_of_not_ge h)]
theorem column (hk:t≤k) (size:X.card=k+t) (div:Integral k v)
 (e:Œ n t) (S:Finset (Fin n)) (s:S∈X.powerset):
 (∑B:Œ n k with e.val⊆B.val,if B.val⊆X \ S then
   (-1:ℤ)^S.card*(moment v S/(L k t S.card:ℤ)) else 0)=
   if e.val⊆X \ S then (-1:ℤ)^S.card*moment v S else 0 := by
 by_cases inc:e.val⊆X \ S
 ·rw [if_pos inc,←sum_filter,filter_filter,sum_const,nsmul_eq_mul,aS e _ hk inc,
   card_sdiff_of_subset (mem_powerset.mp s),size,
   show k+t-S.card-t=k-S.card by omega,mul_left_comm,factor hk v div]
 rw [if_neg inc]
 exact sum_eq_zero fun B hb=>if_neg fun c=>inc ((mem_filter.mp hb).2.trans c)
theorem alternating (e:Œ n t) (inside:e.val⊆X) (f:Œ n t) (a:f.val⊆X):
 (∑S∈X.powerset,if e.val⊆X \ S then
   (-1:ℤ)^S.card*(if S⊆f.val then v f else 0) else 0)=
   if f=e then v f else 0 := by
 have eq:((X.powerset.filter fun S=>e.val⊆X \ S).filter fun S=>S⊆f.val)
  =(f.val \ e.val).powerset := by
  ext S
  simp only [mem_filter,mem_powerset,subset_sdiff,inside,true_and]
  exact ⟨fun h=>⟨h.2,h.1.2.symm⟩,fun h=>⟨⟨h.1.trans a,h.2.symm⟩,h.1⟩⟩
 have empty:f.val \ e.val= ∅ ↔f=e := by
  rw [sdiff_eq_empty_iff_subset]
  exact ⟨fun h=>Subtype.ext (eq_of_subset_of_card_le h
   (e.property.trans f.property.symm).le),fun h=>h▸Subset.refl _⟩
 rw [←sum_filter]
 simp only [mul_ite,mul_zero]
 rw [←sum_filter,eq,←sum_mul,sum_powerset_neg_one_pow_card]
 simp [empty]
theorem base (hk:t≤k) (size:X.card=k+t) (support:On X U j v)
 (div:Integral k v):shadow t (inverse (k := k) X v)=v := by
 funext e
 unfold shadow moment inverse
 rw [sum_comm,sum_congr rfl (column hk size div e)]
 by_cases inside:e.val⊆X
 case neg=>
  have a:v e=0 := by_contra fun ne=>inside (support e ne).1
  rw [a]
  exact sum_eq_zero fun S _=>if_neg fun h=>inside (h.trans sdiff_subset)
 have inner (S:Finset (Fin n)):
  (if e.val⊆X \ S then (-1:ℤ)^S.card*moment v S else 0)=
    ∑f:Œ n t,if e.val⊆X \ S then
     (-1:ℤ)^S.card*(if S⊆f.val then v f else 0) else 0 := by
  by_cases s:e.val⊆X \ S
  ·simp only [if_pos s,moment,sum_filter,mul_sum]
  simp [s]
 simp_rw [inner]
 rw [sum_comm]
 have row (f:Œ n t) (_:f∈univ):
  (∑S∈X.powerset,if e.val⊆X \ S then
    (-1:ℤ)^S.card*(if S⊆f.val then v f else 0) else 0)=
    if f=e then v f else 0 := by
  by_cases a:v f=0
  ·simp [a]
  exact alternating e inside f (support f a).1
 rw [sum_congr rfl row]
 simp
end
end ő.ŗ
end
end
section
section
namespace ő.ŗ
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {X U:Finset (Fin n)}
 {v:Œ n t→ℤ} {z:Œ n k→ℤ} {x:Fin n}
def adjoin (e:Œ n t) (h:x∉e.val):Œ n (t+1) :=
 ⟨insert x e.val,by rw [card_insert_of_notMem h,e.property]⟩
def remove (f:Œ n (t+1)) (h:x∈f.val):Œ n t :=
 ⟨f.val.erase x,by rw [card_erase_of_mem h,f.property,Nat.add_sub_cancel]⟩
theorem dR (f:Œ n (t+1)) (h:x∈f.val):
 adjoin (remove f h) (show x∉(remove f h).val from notMem_erase _ _)=f :=
 Subtype.ext (insert_erase h)
theorem g7 (e:Œ n t) (h:x∉e.val):
 remove (adjoin e h) (show x∈(adjoin e h).val from mem_insert_self _ _)=e :=
 Subtype.ext (erase_insert h)
def link (x:Fin n) (v:Œ n (t+1)→ℤ) (e:Œ n t) :=
 if h:x∉e.val then v (adjoin e h) else 0
def lift (x:Fin n) (v:Œ n t→ℤ) (f:Œ n (t+1)) :=
 if h:x∈f.val then v (remove f h) else 0
theorem gR (h:On (X.erase x) U j v):link x (lift x v)=v := by
 funext e
 by_cases a:x∉e.val
 ·have i:x∈(adjoin e a).val := mem_insert_self _ _
  rw [link,dif_pos a,lift,dif_pos i,g7]
 rw [link,dif_neg a]
 exact (show v e=0 from by_contra fun ne=>a fun b=>
  notMem_erase x X ((h e ne).1 b)).symm
theorem cZ (v:Œ n (t+1)→ℤ) (a:x∉U):
 moment (link x v) U=moment v (insert x U) := by
 let Y := (univ:Ő n t).filter fun e=>U⊆e.val∧x∉e.val
 let Z := (univ:Ő n (t+1)).filter fun f=>insert x U⊆f.val
 have carry (e) (he:e∈Y):adjoin e (mem_filter.mp he).2.2∈Z := by
  exact mem_filter.mpr ⟨mem_univ _,insert_subset_insert x (mem_filter.mp he).2.1⟩
 have first:moment (link x v) U=∑e∈Y,link x v e := by
  unfold moment
  symm
  apply sum_subset
  ·exact fun _ h=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  intro e he no
  have d:¬x∉e.val := fun i=>no (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2,i⟩)
  exact dif_neg d
 rw [first]
 apply sum_bij (fun e he=>adjoin e (mem_filter.mp he).2.2) carry
 ·intro e he f hf eq
  apply Subtype.ext
  have b := congrArg (fun z:Œ n (t+1)=>z.val.erase x) eq
  simpa only [adjoin,erase_insert (mem_filter.mp he).2.2,
   erase_insert (mem_filter.mp hf).2.2] using b
 ·intro f hf
  obtain ⟨hit,inc⟩ := insert_subset_iff.mp (mem_filter.mp hf).2
  have h:remove f hit∈Y :=
   mem_filter.mpr ⟨mem_univ _,subset_erase.mpr ⟨inc,a⟩,notMem_erase _ _⟩
  exact ⟨_,h,dR f hit⟩
 intro e he
 rw [link,dif_pos (mem_filter.mp he).2.2]
theorem hY {v:Œ n (t+1)→ℤ} (div:Integral (k+1) v):
 Integral k (link x v) := by
 intro S s
 by_cases h:x∈S
 ·have zero:moment (link x v) S=0 := by
   apply sum_eq_zero
   intro e he
   rw [link,dif_neg (not_not.mpr ((mem_filter.mp he).2 h))]
  rw [zero]
  exact dvd_zero _
 rw [cZ v h]
 have a := div (insert x S) (by rw [card_insert_of_notMem h];omega)
 simpa only [card_insert_of_notMem h,L,Nat.add_sub_add_right] using a
theorem jx {z:Œ n k→ℤ} (h:On (X.erase x) U j z)
 (e:Œ n (t+1)) (hit:x∈e.val):
 shadow (t+1) (lift x z) e=shadow t z (remove e hit) := by
 have eq := cZ (lift x z) (notMem_erase x e.val)
 rw [gR h,insert_erase hit] at eq
 exact eq.symm
end
end ő.ŗ
end
end
section
section
namespace ő.ŗ
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {X U:Finset (Fin n)}
 {v:Œ n t→ℤ} {z:Œ n k→ℤ} {x:Fin n}
def reduce (U:Finset (Fin n)) (x:Fin n) (j:ℕ) := j-if x∈U then 1 else 0
theorem eU (u:Finset (Fin n)) (no:x∉u):
 ((insert x u)∩U).card<j↔(u∩U).card<reduce U x j := by
 unfold reduce
 by_cases h:x∈U
 ·have eq:insert x u∩U=insert x (u∩U) := by ext;simp [h]
  rw [eq,card_insert_of_notMem (fun a=>no (mem_inter.mp a).1),if_pos h]
  omega
 have eq:insert x u∩U=u∩U := by ext;simp;grind
 rw [eq,if_neg h,Nat.sub_zero]
theorem On.link {v:Œ n (t+1)→ℤ} (a:On X U j v) (x:Fin n):
 On (X.erase x) U (reduce U x j) (ŗ.link x v) := by
 intro e ne
 unfold ŗ.link at ne
 split at ne
 ·rename_i no
  obtain ⟨s,b⟩ := a _ ne
  exact ⟨subset_erase.mpr ⟨subset_insert x e.val |>.trans s,no⟩,(eU _ no).mp b⟩
 contradiction
theorem On.lift (hx:x∈X) (a:On (X.erase x) U (reduce U x j) z):
 On X U j (ŗ.lift x z) := by
 intro e ne
 unfold ŗ.lift at ne
 split at ne
 ·rename_i hit
  obtain ⟨s,b⟩ := a _ ne
  have eq:insert x (remove e hit).val=e.val := insert_erase hit
  rw [←eq]
  exact ⟨insert_subset hx (s.trans (erase_subset _ _)),
   (eU _ (notMem_erase _ _)).mpr b⟩
 contradiction
theorem lD {v:Œ n (t+1)→ℤ} (hx:x∈X) (a:On X U j v)
 (z':On (X.erase x) U (reduce U x j) z) (eq:shadow t z=link x v):
 On (X.erase x) U j (v-shadow (t+1) (lift x z)) := by
 intro e ne
 obtain ⟨s,b⟩ := (a.sub ((z'.lift hx).shadow _)) _ ne
 refine ⟨subset_erase.mpr ⟨s,?_⟩,b⟩
 intro hit
 have no:x∉(remove e hit).val := notMem_erase _ _
 apply ne
 rw [Pi.sub_apply,jx z' e hit,eq,link,dif_pos no,dR,sub_self]
theorem lR {v:Œ n 0→ℤ} (a:On X U j v) (size:k≤(X \ U).card):
 ∃z:Œ n k→ℤ,On X U j z∧shadow 0 z=v := by
 obtain ⟨V,sub,b⟩ := exists_subset_card_eq size
 let B:Œ n k := ⟨V,b⟩
 let e:Œ n 0 := ⟨∅,card_empty⟩
 refine ⟨fun T=>if T=B then v e else 0,?_,?_⟩
 ·intro T ne
  dsimp only at ne
  split at ne
  ·rename_i eq
   subst T
   have dj:Disjoint V U := sdiff_disjoint.mono_left sub
   have p := (a e ne).2
   exact ⟨sub.trans sdiff_subset,by
    change (V∩U).card<j
    rw [disjoint_iff_inter_eq_empty.mp dj,card_empty]
    omega⟩
  contradiction
 funext f
 have eq:f=e := Subtype.ext (card_eq_zero.mp f.property)
 subst f
 simp [shadow,moment,e]
theorem lI (size:k≤(X \ U).card) (lt:k<X.card):
 ∃x∈X,k≤(X.erase x \ U).card := by
 obtain ⟨W,s,c⟩ := exists_subset_card_eq size
 have out:¬X⊆W := fun h=>lt.not_ge ((card_le_card h).trans_eq c)
 obtain ⟨x,h,a⟩ := not_subset.mp out
 refine ⟨x,h,c.ge.trans (card_le_card ?_)⟩
 intro i hi
 obtain ⟨b,d⟩ := mem_sdiff.mp (s hi)
 exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun eq=>a (eq▸hi),b⟩,d⟩
end
end ő.ŗ
end
end
section
section
namespace ő.ŗ
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {X U:Finset (Fin n)}
 {v:Œ n t→ℤ} {z:Œ n k→ℤ} {x:Fin n}
theorem ik (size:X.card=k+t) (big:k+t≤(X \ U).card)
 (pos:1≤j) (v:Œ n t→ℤ):On X U j (inverse (k := k) X v) := by
 have eq:X \ U=X := eq_of_subset_of_card_le sdiff_subset (size.le.trans big)
 have dj:Disjoint X U := by
  apply disjoint_left.mpr
  intro x h
  exact (mem_sdiff.mp (show x∈X \ U by rwa [eq])).2
 intro B ne
 have sub:B.val⊆X := by
  by_contra h
  exact ne (sum_eq_zero (fun S _=>if_neg fun a=>h (a.trans sdiff_subset)))
 exact ⟨sub,by rw [disjoint_iff_inter_eq_empty.mp (dj.mono_left sub),card_empty];exact pos⟩
theorem decompose (hk:t≤k) (size:k+t≤(X \ U).card) (a:On X U j v)
 (div:Integral k v):∃z:Œ n k→ℤ,On X U j z∧shadow t z=v := by
 induction X using Finset.strongInductionOn generalizing t k j with
 | _ X ih=>
   by_cases pos:1≤j
   case neg=>
    refine ⟨0,fun e h=>False.elim (h rfl),?_⟩
    funext e
    have zero:v e=0 := by_contra fun b=>pos (Nat.succ_le_of_lt
     (lt_of_le_of_lt (Nat.zero_le _) (a e b).2))
    simp [shadow,moment,zero]
   have room := size.trans (card_le_card (sdiff_subset:X \ U⊆X))
   by_cases eq:X.card=k+t
   ·exact ⟨inverse X v,ik eq size pos v,base hk eq a div⟩
   cases t with
   | zero=>exact lR a size
   | succ t=>
     cases k with
     | zero=>omega
     | succ k=>
       obtain ⟨x,hx,sm⟩ := lI size (by omega)
       have lt := erase_ssubset hx
       obtain ⟨z,hz,ez⟩ := ih _ lt (show t≤k by omega) (by omega)
        (a.link x) (hY div)
       obtain ⟨w,hw,ew⟩ := ih _ lt hk sm (lD hx a hz ez)
        (div.sub (bH _ _))
       refine ⟨lift x z+w,(hz.lift hx).add (hw.enlarge (erase_subset _ _)),?_⟩
       rw [fR,ew,add_sub_cancel]
theorem mn (hk:t≤k) (size:k+t≤(X \ U).card) (div:Integral k v)
 (inside:∀e,v e≠0→e.val⊆X) (zero:∀e,e.val⊆U→v e=0):
 ∃z:Œ n k→ℤ,On X U t z∧shadow t z=v := by
 apply decompose hk size _ div
 intro e ne
 refine ⟨inside e ne,lt_of_not_ge ?_⟩
 intro big
 have eq := eq_of_subset_of_card_le (inter_subset_left:e.val∩U⊆e.val)
  (e.property.le.trans big)
 exact ne (zero e (eq.symm.subset.trans inter_subset_right))
end
end ő.ŗ
end
end
section
section
namespace ő.ŗ
open Finset
open scoped Classical
noncomputable section
variable {n N t k m:ℕ} {h:n≤N} {U:Finset (Fin n)} {c:Œ n t→ℕ}
 {V W:Ő n t}
open ŕ Ϫ
def ŭ (t:ℕ) (U:Finset (Fin n)):Ő n t :=
 univ.filter fun e=>e.val⊆U
theorem eI {u:Œ n m} (a:u.val⊆U) (le:m≤t):
 degree (ŭ t U) u.val=(U.card-m).choose (t-m) := by
 rw [degree,ŭ,filter_filter]
 simp_rw [and_comm]
 exact aS u _ le a
theorem md (h:Admissible U.card k t 1):ź k (Ŷ (ŭ t U)) := by
 rw [dvd_iff]
 intro j lt u
 by_cases a:u.val⊆U
 ·rw [eI a lt.le]
  simpa using h j lt
 have z:((ŭ t U).filter fun e=>u.val⊆e.val)= ∅ := by
  apply eq_empty_of_forall_notMem
  intro e h
  exact a ((mem_filter.mp h).2.trans (mem_filter.mp (mem_filter.mp h).1).2)
 rw [degree,z,card_empty]
 exact dvd_zero _
theorem ϰ (t:ℕ) (U:Finset (Fin n)):
 (ŭ t U).card=U.card.choose t := by
 simpa [degree] using
  (eI (u := (⟨∅,card_empty⟩:Œ n 0)) (empty_subset U) (Nat.zero_le t))
end
end ő.ŗ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
open ŗ
variable {m h:ℕ} {H Y:Finset (Fin n)} {T:Ő n t}
theorem lH (size:m*(k-t)≤H.card):
 ∃y:Fin m→Finset (Fin n),(∀i,y i⊆H∧(y i).card=k-t)∧
  ∀i j,i≠j→Disjoint (y i) (y j) := by
 let X := Fin m×Fin (k-t)
 have b:Fintype.card X≤Fintype.card ↥H := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
  exact size
 let f:X→ ↥H := fun a=>(Fintype.equivFin ↥H).symm
  (Fin.castLE b (Fintype.equivFin X a))
 have inj:Function.Injective f :=
  (Fintype.equivFin _).symm.injective.comp
    ((Fin.castLE_injective _).comp (Fintype.equivFin _).injective)
 let g (i:Fin m):Fin (k-t) ↪ Fin n :=
  ⟨fun j=>(f (i,j)).val,fun _ _ e=>congrArg Prod.snd (inj (Subtype.ext e))⟩
 refine ⟨fun i=>univ.map (g i),?_,?_⟩
 ·intro i
  refine ⟨?_,by rw [card_map,card_univ,Fintype.card_fin]⟩
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_map.mp hx
  exact (f (i,j)).property
 intro i j ne
 apply disjoint_left.mpr
 intro x hx hy
 obtain ⟨u,_,rfl⟩ := mem_map.mp hx
 obtain ⟨v,_,eq⟩ := mem_map.mp hy
 exact ne (congrArg Prod.fst (inj (Subtype.ext eq.symm)))
def meet (Y:Finset (Fin n)) (f:Word n t M) :=
 (supp f).filter fun e=>¬Disjoint e.val Y
omit [NeZero M] in
theorem eL {y:Fin m→Finset (Fin n)} (mp:1≤ m)
 (sep:∀i j,i≠j→Disjoint (y i) (y j)) (f:Word n t M):
 ∃i,m*(meet (y i) f).card≤t*wt f := by
 have step (e:Œ n t) (_:e∈supp f):
  (univ.filter fun i=>¬Disjoint e.val (y i)).card≤t := by
  let D := univ.filter fun i=>¬Disjoint e.val (y i)
  have each (i: ↥D) := not_disjoint_iff.mp (mem_filter.mp i.property).2
  choose x a b using each
  have bound:(univ:Finset ↥D).card≤e.val.card := by
   apply card_le_card_of_injOn x (fun i _=>a i)
   intro i _ j _ eq
   apply Subtype.ext
   exact by_contra fun h=>disjoint_left.mp (sep _ _ h) (b i) (eq.symm▸b j)
  rw [card_univ,Fintype.card_coe,e.property] at bound
  exact bound
 have h := sum_le_sum step
 rw [sum_const,Nat.nsmul_eq_mul,mul_comm] at h
 simp_rw [card_filter] at h
 rw [sum_comm] at h
 have a:∑i,(meet (y i) f).card≤t*wt f := by
  simpa only [meet,card_filter,wt] using h
 have:Nonempty (Fin m) := ⟨⟨0,mp⟩⟩
 obtain ⟨i,_,least⟩ := exists_min_image univ (fun i=>(meet (y i) f).card) univ_nonempty
 have le := (sum_le_sum least).trans a
 rw [sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin] at le
 exact ⟨i,le⟩
omit [NeZero M] in
theorem gM (val:Valid k {ŭ t H} (ŭ t H) f)
 (B:Œ n k) (sub:B.val⊆H):pair f (covered t {B})=0 := by
 have inc:covered t {B}⊆ŭ t H := by
  intro e he
  obtain ⟨T,m,s⟩ := ũ.ř.mp he
  obtain rfl := mem_singleton.mp m
  exact mem_filter.mpr ⟨mem_univ _,s.trans sub⟩
 apply val.2 _ inc
 intro T h
 rw [mem_singleton.mp h,inter_eq_left.mpr inc]
 exact cx B
omit [NeZero M] in
theorem kO (ht:t≤k) (ys:Y⊆H) (yc:Y.card=k-t)
 (val:Valid k {ŭ t H} (ŭ t H) f) (good:Valid k {ŭ t H} (ŭ t H) g)
 (eq:∀e,¬Disjoint e.val Y→f e=g e):f=g := by
 funext e
 by_cases m:e∈ŭ t H
 case neg=>rw [val.1 _ m,good.1 _ m]
 by_cases d:Disjoint e.val Y
 case neg=>exact eq e d
 let B:Œ n k := ⟨e.val∪Y,by rw [card_union_of_disjoint d,e.property,yc,Nat.add_sub_of_le ht]⟩
 have sub:B.val⊆H := union_subset (mem_filter.mp m).2 ys
 let D := covered t {B}
 have eD:e∈D := ũ.ř.mpr ⟨_,mem_singleton_self _,subset_union_left⟩
 have part:∑u∈D.erase e,f u=∑u∈D.erase e,g u := by
  apply sum_congr rfl
  intro u hu
  obtain ⟨ne,a⟩ := mem_erase.mp hu
  obtain ⟨T,b,s⟩ := ũ.ř.mp a
  obtain rfl := mem_singleton.mp b
  apply eq u
  intro no
  have inc:u.val⊆e.val :=
   fun x hx=>(mem_union.mp (s hx)).resolve_right (disjoint_left.mp no hx)
  exact ne (Subtype.ext (eq_of_subset_of_card_le inc (e.property.trans u.property.symm).le))
 have h:∑u∈D,f u=∑u∈D,g u := (gM val B sub).trans (gM good B sub).symm
 rw [←add_sum_erase _ f eD,←add_sum_erase _ g eD,part] at h
 exact add_right_cancel h
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
open ŗ
variable {m h:ℕ} {H Y:Finset (Fin n)} {T:Ő n t}
def bF (Y:Finset (Fin n)) (f:Word n t M) :=
 (meet Y f).image fun e=>(e,f e)
omit [NeZero M] in
theorem eS (Y:Finset (Fin n)) (f:Word n t M):
 (bF Y f).card=(meet Y f).card :=
 card_image_of_injective _ (fun _ _ h=>congrArg Prod.fst h)
omit [NeZero M] in
theorem eT (eq:bF Y f=bF Y g)
 (e:Œ n t) (h:¬Disjoint e.val Y) (p:f e≠0):f e=g e := by
 have a:(e,f e)∈bF Y f :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_supp.mpr p,h⟩)
 rw [eq] at a
 obtain ⟨u,_,r⟩ := mem_image.mp a
 obtain rfl:u=e := congrArg Prod.fst r
 exact (congrArg Prod.snd r).symm
omit [NeZero M] in
theorem fm (ht:t≤k) (ys:Y⊆H) (yc:Y.card=k-t)
 (val:Valid k {ŭ t H} (ŭ t H) f) (good:Valid k {ŭ t H} (ŭ t H) g)
 (eq:bF Y f=bF Y g):f=g := by
 apply kO ht ys yc val good
 intro e h
 by_cases a:f e=0
 ·by_cases b:g e=0
  ·exact a.trans b.symm
  exact (eT eq.symm e h b).symm
 exact eT eq e h a
theorem fF (ht:t≤k) (ys:Y⊆H) (yc:Y.card=k-t)
 (a:f∈ϔ M k (ŭ t H)):
 bF Y f∈((ŭ t H ×ˢ (univ:Finset (ZMod M))).powerset.filter
  fun V=>V.Nonempty) := by
 obtain ⟨m,ne⟩ := mem_filter.mp a
 have good := ţ.mp m
 refine mem_filter.mpr ⟨mem_powerset.mpr ?_,nonempty_iff_ne_empty.mpr ?_⟩
 ·intro x hx
  obtain ⟨e,h,rfl⟩ := mem_image.mp hx
  exact mem_product.mpr ⟨by_contra (fun out=>mem_supp.mp (mem_filter.mp h).1
   (good.1 _ out)),mem_univ _⟩
 intro empty
 apply ne
 apply fm ht ys yc good valid_zero
 rw [empty]
 simp [bF,meet,supp]
theorem km {α:Type} (S:Finset α) (x:ℝ):
 ∑V∈S.powerset with V.Nonempty,exp (-x*V.card)≤
  exp (S.card*exp (-x))-1 := by
 have h := bZ S (fun _=>exp (-x)) (fun _=>(exp_pos _).le)
 have eq:(S.powerset.filter fun V=>V.Nonempty)=S.powerset.erase ∅ := by
  ext U
  simp [nonempty_iff_ne_empty,and_comm]
 rw [eq]
 simp only [prod_const,←exp_nat_mul,sum_const,nsmul_eq_mul] at h
 rw [←add_sum_erase _ _ (mem_powerset.mpr (empty_subset _)),card_empty,Nat.cast_zero,
  zero_mul,exp_zero] at h
 rw [le_sub_iff_add_le,add_comm]
 simpa only [mul_comm (-x)] using h
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
open ŗ
variable {m h:ℕ} {H Y:Finset (Fin n)} {T:Ő n t}
theorem ij {ι κ:Type*} [DecidableEq κ] {s:Finset ι} {t:Finset κ} {f:ι→ℝ} {g:κ→ℝ}
 (e:ι→κ) (inj:Set.InjOn e s) (sub:s.image e⊆t) (le:∀i∈s,f i≤g (e i))
 (nn:∀j∈t,j∉s.image e→0≤g j):∑i∈s,f i≤∑j∈t,g j :=
 (sum_le_sum le).trans ((sum_image (f := g) inj).symm.le.trans
   (sum_le_sum_of_subset_of_nonneg sub nn))
theorem jQ (M:ℕ) [NeZero M] (ht:t≤k) (ys:Y⊆H)
 (yc:Y.card=k-t) (x:ℝ):
 ∑f∈ϔ M k (ŭ t H),exp (-x*(meet Y f).card)≤
  exp (((H.card.choose t*M:ℕ):ℝ)*exp (-x))-1 := by
 let B := ŭ t H ×ˢ (univ:Finset (ZMod M))
 have eq:B.card=H.card.choose t*M := by
  rw [card_product,card_univ,ϰ,ZMod.card]
 rw [←eq]
 apply le_trans _ (km B x)
 apply ij (bF Y)
 ·intro f hf g hg e
  exact fm ht ys yc (ţ.mp (mem_filter.mp hf).1)
   (ţ.mp (mem_filter.mp hg).1) e
 ·intro V hv
  obtain ⟨f,a,rfl⟩ := mem_image.mp hv
  exact fF ht ys yc a
 ·intro f _
  rw [eS]
 exact fun _ _ _=>(exp_pos _).le
theorem k4 (M:ℕ) [NeZero M] (ht:t≤k) (mp:1≤ m)
 (size:m*(k-t)≤H.card) {x:ℝ} (xp:0≤x) (a:x*t≤l*m):
 ∑f∈ϔ M k (ŭ t H),ŷ l f≤
  m*(2*(exp (((H.card.choose t*M:ℕ):ℝ)*exp (-x))-1)) := by
 obtain ⟨y,good,sep⟩ := lH size
 have one (f:Word n t M) (_:f∈ϔ M k (ŭ t H)):
  ŷ l f≤∑i,2*exp (-x*(meet (y i) f).card) := by
  obtain ⟨i,h⟩ := eL mp sep f
  apply le_trans _ (single_le_sum (fun _ _=>by positivity) (mem_univ i))
  unfold ŷ
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp,neg_mul,neg_le_neg_iff]
  have b:(m:ℝ)*(meet (y i) f).card≤(t:ℝ)*wt f := by exact_mod_cast h
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr mp:(0:ℝ)< m)).mp
  calc
   _=x*(m*(meet (y i) f).card) := by ring
   _≤x*(t*wt f) := mul_le_mul_of_nonneg_left b xp
   _=x*t*wt f := by ring
   _≤l*m*wt f := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)
   _=_ := by ring
 apply (sum_le_sum one).trans
 rw [sum_comm]
 have each (i:Fin m) (_:i∈univ) :=
  mul_le_mul_of_nonneg_left (jQ M ht (good i).1 (good i).2 x)
   (by norm_num:(0:ℝ)≤2)
 have b := sum_le_sum each
 simp only [mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at b
 exact b
theorem fo (ht:t≤k) (mp:1≤ m) (size:m*(k-t)≤H.card)
 (a:f∈ϔ M k (ŭ t H)):m≤t*wt f := by
 obtain ⟨y,good,sep⟩ := lH size
 obtain ⟨i,b⟩ := eL mp sep f
 have h := (mem_filter.mp (fF ht (good i).1 (good i).2 a)).2
 have p := card_pos.mpr h
 rw [eS] at p
 exact (Nat.le_mul_of_pos_right _ p).trans b
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
open ŗ
variable {m h:ℕ} {H Y:Finset (Fin n)} {T:Ő n t}
def Shape (h:ℕ) (tiles:Finset (Ő n t)) :=
 ∀T∈tiles,∃H:Finset (Fin n),H.card=h∧T=ŭ t H
theorem gi (sep:Ŕ tiles) (B:Ő n t):
 (tiles.filter fun T=>¬Disjoint B T).card≤B.card := by
 let R := tiles.filter fun T=>¬Disjoint B T
 choose x a b using fun T: ↥R=>not_disjoint_iff.mp (mem_filter.mp T.property).2
 rw [←Fintype.card_coe (s := R),←card_univ]
 apply card_le_card_of_injOn x (fun T _=>a T)
 intro S _ T _ eq
 apply Subtype.ext
 by_contra h
 exact disjoint_left.mp (sep _ (mem_filter.mp S.property).1 _
  (mem_filter.mp T.property).1 h) (b S) (eq.symm▸b T)
theorem Ϥ (sep:Ŕ tiles) (bound:∀T∈tiles,T.card≤h)
 (B:Ő n t):(expand tiles B).card≤(1+h)*B.card := by
 let R := tiles.filter fun T=>¬Disjoint B T
 have c:(R.biUnion id).card≤h*B.card := by
  apply card_biUnion_le.trans
  calc
   _≤∑_∈R,h := sum_le_sum fun _ m=>bound _ (mem_filter.mp m).1
   _≤_ := by
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (gi sep _)
 rw [add_mul,one_mul]
 exact (card_union_le _ _).trans (Nat.add_le_add_left c _)
theorem gX (p:ų t Q):
 Ŕ (Q.image fun B=>covered t {B}) := by
 intro V v W w ne
 obtain ⟨B,a,rfl⟩ := mem_image.mp v
 obtain ⟨C,b,rfl⟩ := mem_image.mp w
 apply disjoint_left.mpr
 intro e x y
 have le := (Ť Q e).trans p
 have eq:B=C := card_le_one.mp le
  _ (mem_filter.mpr ⟨a,by simpa [ũ.ř] using x⟩)
  _ (mem_filter.mpr ⟨b,by simpa [ũ.ř] using y⟩)
 exact ne (by rw [eq])
theorem ϓ (a:Shape h tiles) (m:T∈tiles):T.card≤h^t := by
 obtain ⟨U,c,rfl⟩ := a _ m
 rw [ϰ,c]
 exact Nat.choose_le_pow _ _
theorem fK (p:ų t Q) (sep:Ŕ tiles) (a:Shape h tiles)
 (B:Ő n t):(bR tiles Q B).card≤(2+h^t+2^k)*B.card := by
 have size:∀V∈Q.image (fun B=>covered t {B}),V.card≤2^k := by
  intro V v
  obtain ⟨C,_,rfl⟩ := mem_image.mp v
  have eq:covered t {C}=ŭ t C.val := by ext;simp [ŭ,ũ.ř]
  rw [eq,ϰ,C.property]
  exact Nat.choose_le_two_pow _ _
 refine (card_union_le _ _).trans ((Nat.add_le_add
  (Ϥ sep (fun _ m=>ϓ a m) B)
  (Ϥ (gX p) size B)).trans_eq ?_)
 ring
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
open ŗ
variable {m h:ℕ} {H Y:Finset (Fin n)} {T:Ő n t}
open Filter Topology
def ϒ (t M:ℕ) (u:ℝ) (h:ℕ) := ((h:ℝ)^t*M)*exp (-(u*h))
def ϕ (t M:ℕ) (u:ℝ) (h:ℕ) := 4*exp 1*h*ϒ t M u h
theorem dH (t M:ℕ) (u:ℝ) (h:ℕ):0≤ϒ t M u h := by
 unfold ϒ;positivity
theorem kg (t M:ℕ) (u:ℝ) (h:ℕ):0≤ϕ t M u h :=
 mul_nonneg (by positivity) (dH _ _ _ _)
theorem cD (j:ℕ) {u:ℝ} (up:0<u):
 Tendsto (fun h:ℕ=>(h:ℝ)^j*exp (-(u*h))) atTop (𝓝 0) := by
 have s := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
  ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop up)).const_mul ((u⁻¹)^j)
 rw [mul_zero] at s
 apply s.congr'
 filter_upwards with h
 simp only [Function.comp_apply,←mul_assoc,←mul_pow,inv_mul_cancel₀ up.ne',one_mul]
theorem l7 (t M:ℕ) {u:ℝ} (up:0<u):
 Tendsto (ϒ t M u) atTop (𝓝 0) := by
 have s := (cD t up).const_mul (M:ℝ)
 rw [mul_zero] at s
 exact s.congr' (Eventually.of_forall fun _=>by unfold ϒ;ring)
theorem eX (j t M:ℕ) {u:ℝ} (up:0<u):
 Tendsto (fun h:ℕ=>(h:ℝ)^j*ϕ t M u h) atTop (𝓝 0) := by
 have s := (cD (j+1+t) up).const_mul (4*exp 1*M)
 rw [mul_zero] at s
 exact s.congr' (Eventually.of_forall fun _=>by unfold ϕ ϒ;rw [pow_add,pow_succ];ring)
theorem gW (j k t M:ℕ) {u:ℝ} (up:0<u):
 Tendsto (fun h:ℕ=>((2+h^t+2^k:ℕ):ℝ)*(h:ℝ)^j*
  ϕ t M u h) atTop (𝓝 0) := by
 have s := ((eX j t M up).const_mul (2+(2:ℝ)^k)).add (eX (t+j) t M up)
 rw [mul_zero,add_zero] at s
 apply s.congr'
 filter_upwards with h
 push_cast
 rw [pow_add]
 ring
theorem gN (M:ℕ) [NeZero M] (ht:t<k)
 (large:k≤H.card) {u:ℝ} (up:0<u) (budget:2*k*t*u≤l)
 (small:ϒ t M u H.card≤1):
 ∑f∈ϔ M k (ŭ t H),ŷ l f≤4*H.card*ϒ t M u H.card := by
 let m := H.card/k
 have kp:0<k := by omega
 have mp:1≤ m := (Nat.le_div_iff_mul_le kp).mpr (by simpa using large)
 have size:m*(k-t)≤H.card :=
  (Nat.mul_le_mul_left _ (Nat.sub_le k t)).trans (Nat.div_mul_le_self _ _)
 have bound:H.card≤2*k*m := by
  have a:H.card<(m+1)*k := (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self m)
  exact a.le.trans ((Nat.mul_le_mul_right k (by omega:m+1≤2*m)).trans_eq (by ring))
 have Š:u*H.card*t≤l*m := by
  calc
   _≤u*(2*k*(m:ℝ))*t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast bound) up.le) (Nat.cast_nonneg _)
   _=2*k*t*u*m := by ring
   _≤_ := mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg _)
 apply (k4 M ht.le mp size (by positivity) Š).trans
 have p := dH t M u H.card
 have expbd := abs_exp_sub_one_le (show |ϒ t M u H.card| ≤1 by rwa [abs_of_nonneg p])
 rw [abs_of_nonneg p] at expbd
 have y:(((H.card.choose t*M:ℕ):ℝ)*exp (-(u*H.card)))≤ϒ t M u H.card := by
  unfold ϒ
  exact mul_le_mul_of_nonneg_right (by
   exact_mod_cast Nat.mul_le_mul_right M (Nat.choose_le_pow H.card t)) (exp_pos _).le
 have z := (sub_le_sub_right (exp_le_exp.mpr y) 1).trans ((le_abs_self _).trans expbd)
 refine le_trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left z (by norm_num:(0:ℝ)≤2)) (Nat.cast_nonneg m)) ?_
 have a:(m:ℝ)≤H.card := Nat.cast_le.mpr (Nat.div_le_self _ _)
 exact (mul_le_mul_of_nonneg_right a (by positivity:0≤2*(2*ϒ t M u H.card))).trans_eq
  (by ring)
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
open ŗ
variable {m h:ℕ} {H Y:Finset (Fin n)} {T:Ő n t}
open Filter Topology
def bound (k t h:ℕ) := 2+h^t+2^k
theorem kq (M:ℕ) [NeZero M] (ht:t<k)
 (large:k≤h) {u:ℝ} (up:0<u) (budget:2*k*t*u≤l)
 (small:ϒ t M u h≤1) (limit:(bound k t h:ℝ)*h^t*ϕ t M u h≤1)
 (p:ų t Q) (sep:Ŕ tiles) (sh:Shape h tiles):
 d3 M k tiles Q l (ϕ t M u h) := by
 intro T m
 obtain ⟨H,e,rfl⟩ := sh _ m
 subst h
 have a := gN M ht large up budget small
 have nb:((bR tiles Q (ŭ t H)).card:ℝ)≤(bound k t H.card:ℝ)*H.card^t := by
  unfold bound
  exact_mod_cast (fK p sep sh (ŭ t H)).trans (Nat.mul_le_mul_left _
   (ϓ sh m))
 have b := (mul_le_mul_of_nonneg_right nb (kg _ _ _ _)).trans limit
 exact (mul_le_mul a (exp_le_exp.mpr b) (exp_pos _).le
  (mul_nonneg (by positivity) (dH _ _ _ _))).trans_eq (by unfold ϕ;ring)
def Ϯ (M:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (A:Ő n t)
    (Q:Ő n k) (γ:ℝ) :=
 ∀f∈reps M k tiles A,γ*wt f≤(Ś Q f).card
theorem jL {γ:ℝ} (rp:0<r) (rs:r<1) (d:0≤δ)
 (pay:2*δ*(bound k t h:ℝ)≤l) (ix:3*l≤ -log r*γ)
 (p:ų t Q) (sep:Ŕ tiles) (sh:Shape h tiles)
 (det:Ϯ M tiles A Q γ):
 dA M tiles A Q r (1+2*δ) l := by
 intro f m
 have b:((bR tiles Q (supp f)).card:ℝ)≤(bound k t h:ℝ)*wt f := by
  unfold bound wt
  exact_mod_cast fK p sep sh (supp f)
 have bq:((bR tiles Q (supp f)).card:ℝ)*(2*δ)≤l*wt f := by
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left b (by positivity:0≤2*δ)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right pay (Nat.cast_nonneg _)
 have a := mul_le_mul_of_nonpos_right (det f (mem_filter.mp m).1) (log_neg rp rs).le
 have g := mul_le_mul_of_nonneg_right ix (Nat.cast_nonneg (wt f))
 have c:1+2*δ≤exp (2*δ) := by rw [add_comm];exact add_one_le_exp _
 unfold Š
 apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c _) (by positivity)).trans
 rw [←exp_nat_mul,←exp_log rp,←exp_nat_mul,←exp_add,←exp_add,exp_le_exp]
 linarith
theorem fC (k t M:ℕ) {u b:ℝ} (up:0<u) (lp:0<l) (bp:0<b):
 ∀ᶠ h:ℕ in atTop,k≤h∧ϒ t M u h≤1∧
  (bound k t h:ℝ)*h^t*ϕ t M u h≤1∧
  2*ϕ t M u h≤b∧2*ϕ t M u h≤1∧
  2*ϕ t M u h*(bound k t h:ℝ)≤l := by
 have d:Tendsto (fun h=>2*ϕ t M u h) atTop (𝓝 0) := by
  simpa only [mul_zero,pow_zero,one_mul] using (eX 0 t M up).const_mul 2
 have a:Tendsto (fun h=>2*ϕ t M u h*(bound k t h:ℝ)) atTop (𝓝 0) := by
  have z := (gW 0 k t M up).const_mul 2
  rw [mul_zero] at z
  refine z.congr' (Eventually.of_forall fun h=>?_)
  unfold bound
  ring
 filter_upwards [eventually_ge_atTop k,(l7 t M up).eventually (ge_mem_nhds zero_lt_one),
  (gW t k t M up).eventually (ge_mem_nhds zero_lt_one),
  d.eventually (ge_mem_nhds bp),d.eventually (ge_mem_nhds zero_lt_one),
  a.eventually (ge_mem_nhds lp)] with h s d e f g j
 exact ⟨s,d,e,f,g,j⟩
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
open ŗ
variable {m h:ℕ} {H Y:Finset (Fin n)} {T:Ő n t}
open Filter Topology
def lower (n t:ℕ) := (univ:Finset (Finset (Fin n))).filter fun s=>s.card<t
def a3 (A:Ő n t) (s:Finset (Fin n)) := A.filter fun e=>s⊆e.val
def reference (t:ℕ) (α:ℝ) (s:Finset (Fin n)) := α*n^(t-s.card)
theorem eQ (hn:1≤n):(lower n t).card≤t*n^t := by
 let B (j:ℕ) := (univ:Ő n j).image Subtype.val
 have sub:lower n t⊆(range t).biUnion B := by
  intro s hs
  exact mem_biUnion.mpr ⟨s.card,mem_range.mpr (mem_filter.mp hs).2,
   mem_image.mpr ⟨⟨s,rfl⟩,mem_univ _,rfl⟩⟩
 have each (j) (hj:j∈range t):(B j).card≤n^t := by
  apply card_image_le.trans
  rw [card_univ,aG]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hn (mem_range.mp hj).le)
 apply ((card_le_card sub).trans card_biUnion_le).trans
 simpa only [sum_const,Nat.nsmul_eq_mul,card_range] using sum_le_sum each
theorem jt (t:ℕ) {b α:ℝ} (bp:0<b) (ap:0<α):
 ∀ᶠ n:ℕ in atTop,exp (∑s∈lower n t,exp (-(b*reference t α s)))<2 := by
 have l := ((cD t (mul_pos bp ap)).const_mul (t:ℝ)).rexp
 rw [mul_zero,exp_zero] at l
 filter_upwards [eventually_ge_atTop 1,l.eventually (gt_mem_nhds (by norm_num:(1:ℝ)<2))]
  with n hn bnd
 refine lt_of_le_of_lt (exp_le_exp.mpr ?_) bnd
 have each (s) (h:s∈lower n t):
  exp (-(b*reference t α s))≤exp (-(b*α*n)) := by
  rw [exp_le_exp,neg_le_neg_iff,mul_assoc,reference]
  apply mul_le_mul_of_nonneg_left _ bp.le
  apply mul_le_mul_of_nonneg_left _ ap.le
  have lt := (mem_filter.mp h).2
  exact_mod_cast Nat.le_self_pow (by omega:t-s.card≠0) n
 apply (sum_le_sum each).trans
 rw [sum_const,nsmul_eq_mul,←mul_assoc]
 exact mul_le_mul_of_nonneg_right (by exact_mod_cast eQ hn) (exp_pos _).le
def a7 (M k:ℕ) [NeZero M] (tiles:Finset (Ő n t))
    (A:Ő n t) (α L:ℝ) :=
 ey M k tiles A (lower n t) (a3 A) (reference t α) L
def Closed (A:Ő n t) (α L C₀:ℝ) :=
 Closure A (lower n t) (a3 A) (reference t α) L C₀
def aF (A:Ő n t) (α:ℝ) :=
 ∀i∈lower n t,((a3 A i).card:ℝ)≤2*reference t α i
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
open ŗ
variable {m h:ℕ} {H Y:Finset (Fin n)} {T:Ő n t}
open Filter Topology
theorem gC (ht:t<k) (tp:1≤t) (base:Base k t M)
 {γ C₀:ℝ} (gp:0<γ) (cp:0<C₀):
 ∀ᶠ h:ℕ in atTop,∀α:ℝ,0<α→ ∀ᶠ n:ℕ in atTop,
  ∀(A:Ő n t) (tiles:Finset (Ő n t)) (Q:Ő n k),
  Ŕ tiles→Shape h tiles→(∀T∈tiles,T⊆A)→
  (∀e∈A,∃T∈tiles,e∈T)→ų t Q→
  ∀L:ℝ,0<L→a7 M k tiles A α L→Closed A α L C₀→aF A α→
   Ϯ M tiles A Q γ→dx tiles A Q := by
 obtain ⟨r,rp,rs,hr⟩ := contraction M
 let l := -log r*γ/3
 have pos:0<l := div_pos (mul_pos (neg_pos.mpr (log_neg rp rs)) gp) (by norm_num)
 let b := l/(2*C₀)
 have bp:0<b := by unfold b;positivity
 have budget:2*b*C₀≤l := by
  rw [mul_comm 2 b,mul_assoc]
  exact (div_mul_cancel₀ l (by positivity:2*C₀≠0)).le
 have tk:0<t := tp
 have kp:0<k := tk.trans ht
 let u := l/(2*(k:ℝ)*t)
 have up:0<u := by unfold u;positivity
 have pay:2*(k:ℝ)*t*u≤l := (mul_div_cancel₀ l (by positivity:2*(k:ℝ)*t≠0)).le
 filter_upwards [fC k t M up pos bp] with h hh
 obtain ⟨large,low,lim,d,eM,loss⟩ := hh
 let δ := ϕ t M u h
 have dp:0≤δ := kg _ _ _ _
 let c := 1+2*δ
 have c1:1≤c := by unfold c;linarith
 have gap:c*δ≤c-1 := by
  have c2:c≤2 := by change 2*δ≤1 at eM;unfold c;linarith
  exact (mul_le_mul_of_nonneg_right c2 dp).trans_eq (by unfold c;ring)
 intro α ap
 filter_upwards [jt t bp ap] with n small
 intro A tiles Q sep sh sub cover pack L lp short close count det
 have loc := kq M ht large up pay low lim pack sep sh
 have ix:3*l≤ -log r*γ := by unfold l;linarith
 have dec := jL rp rs dp loss ix pack sep sh det
 exact gD base sep sub cover pack lp short close count dp d budget small
  c1 rp.le pos.le hr gap loc dec
end
end ő.œ
end
end
section
section
namespace ő.Ž
open Finset ϥ
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Ő n k}
open Ř ŕ ť Ϫ Extension œ Filter
variable {D C κ p h:ℕ} {G A:Ő n t} {F Y:Ő n k}
 {tiles:Finset (Ő n t)}
def bI (D C h:ℕ) (α γ C₀:ℝ) (G:Ő n t) (F:Ő n k)
    (tiles:Finset (Ő n t)) (A:Ő n t) (Y:Ő n k) :=
 ∃V⊆A,∃Ŭ:Finset (Ő n t),
  (∀T∈tiles,T∉Ŭ→Disjoint V T)∧Ŕ Ŭ∧Shape h Ŭ∧
  (∀T∈Ŭ,T⊆V)∧(∀e∈V,∃T∈Ŭ,e∈T)∧
  (∃L:ℝ,0<L∧a7 (modulus k) k Ŭ V α L∧Closed V α L C₀)∧
  aF V α∧
  ∃P Z:Ő n t,∃M:Finset (Finset (Fin n)),
   Ϸ D t M∧D*delta (t-1) Z≤n∧
   (∀e∈G \ V,ef M e.val→e∉Z→ϵ C P F e)∧
   ∃Q⊆Y,P⊆V∧Disjoint P (covered t Q)∧
    Q⊆Ű V F∧ų t Q∧Ϯ (modulus k) Ŭ V Q γ
theorem fQ (ht:t<k) (tp:1≤t)
 {γ C₀:ℝ} (gp:0<γ) (cp:0<C₀):
 ∀ᶠ h:ℕ in atTop,Admissible h k t 1→
  ∀α:ℝ,0<α→ ∀ᶠ n:ℕ in atTop,
  ∀D C κ p,∀(G:Ő n t) (F:Ő n k)
   (tiles:Finset (Ő n t)) (A:Ő n t),
  aj t κ p (bI D C h α γ C₀ G F tiles A)→fD D C κ p G F tiles A := by
 filter_upwards [gC ht tp (base ht.le) gp cp] with h test
 intro adm α ap
 filter_upwards [test α ap] with n h5
 intro D C κ p G F tiles A ok
 refine ok.mono ?_
 rintro Y ⟨V,v,Ŭ,discard,sep,sh,inc,cover,⟨L,pos,short,close⟩,count,
  P,Z,M,small,few,menus,Q,m,pv,dj,leg,pack,det⟩
 refine ⟨V,v,Ŭ,discard,?_,P,Z,M,small,few,menus,Q,m,pv,dj,leg,pack,
  h5 V Ŭ Q sep sh inc cover pack L pos short close count det⟩
 intro T hs
 rw [inter_eq_right.mpr (inc _ hs)]
 obtain ⟨H,e,rfl⟩ := sh _ hs
 exact ŗ.md (by rwa [e])
end
end ő.Ž
end
end
section
section
namespace ő.ad
open Finset Real ş
open scoped Classical
noncomputable section
variable {α β:Type} [DecidableEq α] [DecidableEq β] {s:α→Finset β}
 {X Y Z D:Finset α} {i:α}
def Ÿ (s:α→Finset β) (X:Finset α) :=
 X.Nonempty∧∀Y Z,Y∪Z=X→Disjoint Y Z→
  Disjoint (Y.biUnion s) (Z.biUnion s)→Y= ∅ ∨Z= ∅
def components (s:α→Finset β) (X:Finset α) (F:Finset (Finset α)) :=
 F.biUnion id=X∧(∀Y∈F,Ÿ s Y)∧
  ∀Y∈F,∀Z∈F,Y≠Z→Disjoint Y Z∧Disjoint (Y.biUnion s) (Z.biUnion s)
variable {F G:Finset (Finset α)}
theorem components.sub (a:components s X F) (m:Y∈F):Y⊆X := by
 rw [←a.1]
 exact fun _ h=>mem_biUnion.mpr ⟨_,m,h⟩
theorem components.merge (a:components s X F) (b:components s Y G)
 (d:Disjoint X Y) (e:Disjoint (X.biUnion s) (Y.biUnion s)):
 components s (X∪Y) (F∪G) := by
 have pair (Z) (m:Z∈F) (W) (n:W∈G):
  Disjoint Z W∧Disjoint (Z.biUnion s) (W.biUnion s) :=
  ⟨d.mono (a.sub m) (b.sub n),
   e.mono (biUnion_subset_biUnion_of_subset_left _ (a.sub m))
    (biUnion_subset_biUnion_of_subset_left _ (b.sub n))⟩
 refine ⟨by rw [union_biUnion,a.1,b.1],fun Z m=>
  (mem_union.mp m).elim (a.2.1 Z) (b.2.1 Z),?_⟩
 intro Z m W n ne
 rcases mem_union.mp m with u|u<;>rcases mem_union.mp n with v|v
 ·exact a.2.2 Z u W v ne
 ·exact pair _ u _ v
 ·exact ⟨(pair _ v _ u).1.symm,(pair _ v _ u).2.symm⟩
 exact b.2.2 Z u W v ne
theorem split (s:α→Finset β) (X:Finset α):∃F,components s X F := by
 induction X using Finset.strongInductionOn with
 | _ X ih=>
   rcases eq_empty_or_nonempty X with rfl|ne
   ·exact ⟨∅,by simp [components]⟩
   by_cases h:Ÿ s X
   ·exact ⟨{X},by simp [components,h]⟩
   simp only [Ÿ,ne,true_and] at h
   push Not at h
   obtain ⟨Y,Z,rfl,d,e,y,z⟩ := h
   have lt {A B:Finset α} (a:Disjoint A B) (b:B.Nonempty):A⊂A∪B := by
    obtain ⟨p,m⟩ := b
    exact ⟨subset_union_left,fun c=>disjoint_right.mp a m (c (mem_union_right _ m))⟩
   obtain ⟨F,f⟩ := ih _ (lt d z)
   obtain ⟨G,g⟩ := ih _ (by rw [union_comm];exact lt d.symm y:Z⊂Y∪Z)
   exact ⟨_,f.merge g d e⟩
theorem components.product (a:components s X F) (w:α→ℝ):
 (∏i∈X,w i)=∏Y∈F,∏i∈Y,w i := by
 rw [←a.1]
 exact prod_biUnion fun _ m _ n ne=>(a.2.2 _ m _ n ne).1
theorem gi (h:Ÿ s X) (m:i∈X) (a:components s (X.erase i) F)
 (u:Y∈F):¬Disjoint (Y.biUnion s) (s i) := by
 intro no
 let Z := insert i ((F.erase Y).biUnion id)
 have eq:Y∪Z=X := by
  have e:(insert Y (F.erase Y)).biUnion id=X.erase i := by rw [insert_erase u,a.1]
  rw [biUnion_insert,id_eq] at e
  unfold Z
  rw [union_insert,e,insert_erase m]
 have d:Disjoint Y Z := by
  apply disjoint_left.mpr
  intro j jy jz
  rcases mem_insert.mp jz with rfl|b
  ·exact notMem_erase _ _ (a.sub u jy)
  obtain ⟨W,w,q⟩ := mem_biUnion.mp b
  exact disjoint_left.mp (a.2.2 _ (mem_erase.mp w).2 _ u (mem_erase.mp w).1).1 q jy
 have e:Disjoint (Y.biUnion s) (Z.biUnion s) := by
  apply disjoint_left.mpr
  intro x xy xz
  obtain ⟨j,jz,xj⟩ := mem_biUnion.mp xz
  rcases mem_insert.mp jz with rfl|b
  ·exact disjoint_left.mp no xy xj
  obtain ⟨W,w,q⟩ := mem_biUnion.mp b
  exact disjoint_left.mp (a.2.2 _ (mem_erase.mp w).2 _ u (mem_erase.mp w).1).2
   (mem_biUnion.mpr ⟨j,q,xj⟩) xy
 have z := (h.2 _ _ eq d e).resolve_left (a.2.1 _ u).1.ne_empty
 exact (show Z.Nonempty from ⟨i,mem_insert_self _ _⟩).ne_empty z
end
end ő.ad
end
end
section
section
namespace ő.ad
open Finset Real ş
open scoped Classical
noncomputable section
variable {α β:Type} [DecidableEq α] [DecidableEq β] {s:α→Finset β}
 {X Y Z D:Finset α} {i:α}
def ei (D:Finset α) (s:α→Finset β) (i:α) :=
 D.filter fun j=>¬Disjoint (s j) (s i)
def list (D:Finset α) (s:α→Finset β) (m:ℕ) :=
 D.powerset.filter fun X=>X.card≤ m∧Ÿ s X
variable {w b:α→ℝ}
omit [DecidableEq β] in
theorem i4 (F:Finset (Finset α)) (J:Finset α)
 (wp:∀i,0≤w i)
 (one:∀i∈J,∑X∈F with i∈X,∏j∈X,w j≤b i):
 ∑U∈(bc F id J).powerset,∏X∈U,∏j∈X,w j≤
  exp (∑i∈J,b i) := by
 refine (bZ _ _ (fun _=>prod_nonneg fun _ _=>wp _)).trans (exp_le_exp.mpr ?_)
 calc
  _≤∑X∈bc F id J,∑i∈J with i∈X,∏j∈X,w j := by
   apply sum_le_sum
   intro X h
   obtain ⟨i,a,c⟩ := not_disjoint_iff.mp (mem_filter.mp h).2
   apply single_le_sum _ (show i∈J.filter (fun i=>i∈X) from mem_filter.mpr ⟨c,a⟩)
   exact fun _ _=>prod_nonneg fun _ _=>wp _
  _≤_ := by
   simp_rw [sum_filter (s := J)]
   rw [sum_comm]
   apply sum_le_sum
   intro i hi
   rw [←sum_filter]
   apply le_trans _ (one i hi)
   exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
    (fun X _ _=>prod_nonneg fun _ _=>wp _)
theorem children {m:ℕ} {F:Finset (Finset α)}
 (h:X∈list D s (m+1)) (hit:i∈X)
 (a:components s (X.erase i) F):F⊆bc (list D s m) id (ei D s i) := by
 obtain ⟨x,size,conn⟩ := mem_filter.mp h
 have inside := mem_powerset.mp x
 intro Y mY
 have y := a.sub mY
 have sub := y.trans ((erase_subset _ _).trans inside)
 have le:Y.card≤ m := (card_le_card y).trans (by rw [card_erase_of_mem hit];omega)
 refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr sub,le,a.2.1 _ mY⟩,?_⟩
 obtain ⟨x,hx,hi⟩ := not_disjoint_iff.mp (gi conn hit a mY)
 obtain ⟨j,mj,xj⟩ := mem_biUnion.mp hx
 exact fun d=>disjoint_left.mp d mj (mem_filter.mpr ⟨sub mj,
  fun z=>disjoint_left.mp z xj hi⟩)
theorem kP (wp:∀i,0≤w i)
 (step:∀i∈D,w i*exp (∑j∈ei D s i,b j)≤b i)
 (m:ℕ) (i:α) (hi:i∈D):
 ∑X∈list D s m with i∈X,∏j∈X,w j≤b i := by
 induction m generalizing i with
 | zero=>
   have z:(list D s 0).filter (fun X=>i∈X)= ∅ := by
    apply eq_empty_of_forall_notMem
    intro X h
    exact (card_pos.mpr ⟨_,(mem_filter.mp h).2⟩).not_ge (mem_filter.mp (mem_filter.mp h).1).2.1
   rw [z,sum_empty]
   exact (mul_nonneg (wp i) (exp_pos _).le).trans (step i hi)
 | succ m ih=>
   let F := (bc (list D s m) id (ei D s i)).powerset
   let a (U:Finset (Finset α)) := w i*∏X∈U,∏j∈X,w j
   have nn (U) (_:U∈F):0≤a U := mul_nonneg (wp i)
    (prod_nonneg fun _ _=>prod_nonneg fun _ _=>wp _)
   refine (cu nn (fun U=>insert i (U.biUnion id)) ?_).trans ?_
   ·intro X h
    obtain ⟨mX,m⟩ := mem_filter.mp h
    obtain ⟨U,u⟩ := split s (X.erase i)
    refine ⟨U,mem_powerset.mpr (children mX m u),by rw [u.1,insert_erase m],?_⟩
    unfold a
    rw [←u.product,mul_prod_erase _ w m]
   unfold a F
   rw [←mul_sum]
   exact (mul_le_mul_of_nonneg_left (i4 _ _ wp
    (fun j h=>ih j (mem_filter.mp h).1)) (wp i)).trans (step i hi)
end
end ő.ad
end
end
section
section
namespace ő.ad
open Finset Real ş
open scoped Classical
noncomputable section
variable {α β:Type} [DecidableEq α] [DecidableEq β] {s:α→Finset β}
 {X Y Z D:Finset α} {i:α}
theorem singleton (s:α→Finset β) (i:α):Ÿ s {i} := by
 refine ⟨singleton_nonempty _,?_⟩
 intro Y Z eq d _
 by_cases e:Y= ∅
 ·exact Or.inl e
 right
 obtain ⟨a,m⟩ := nonempty_iff_ne_empty.mpr e
 apply eq_empty_of_forall_notMem
 intro b n
 have x:a=i := mem_singleton.mp (eq▸mem_union_left Z m)
 have y:b=i := mem_singleton.mp (eq▸mem_union_right Y n)
 exact disjoint_left.mp d m ((y.trans x.symm)▸n)
theorem Ÿ.side (a:Ÿ s X) (sub:X⊆Y∪Z) (d:Disjoint Y Z)
 (sep:Disjoint (Y.biUnion s) (Z.biUnion s)):X⊆Y∨X⊆Z := by
 have eq:X∩Y∪X∩Z=X := by rw [←inter_union_distrib_left,inter_eq_left.mpr sub]
 have h := a.2 _ _ eq (d.mono inter_subset_right inter_subset_right)
  (sep.mono (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)
    (biUnion_subset_biUnion_of_subset_left _ inter_subset_right))
 rcases h with h|h
 ·rw [h,empty_union] at eq;exact Or.inr (inter_eq_left.mp eq)
 rw [h,union_empty] at eq;exact Or.inl (inter_eq_left.mp eq)
theorem Ÿ.union (a:Ÿ s X) (b:Ÿ s Y)
 (touch:¬Disjoint (X.biUnion s) (Y.biUnion s)):Ÿ s (X∪Y) := by
 refine ⟨a.1.mono subset_union_left,?_⟩
 intro V W eq d sep
 have l := a.side (by rw [eq];exact subset_union_left) d sep
 have r := b.side (by rw [eq];exact subset_union_right) d sep
 have first (h:X∪Y⊆V):W= ∅ := eq_empty_of_forall_notMem fun _ m=>
  disjoint_right.mp d m (h (eq▸mem_union_right _ m))
 have snd (h:X∪Y⊆W):V= ∅ := eq_empty_of_forall_notMem fun _ m=>
  disjoint_left.mp d m (h (eq▸mem_union_left _ m))
 rcases l with l|l<;>rcases r with r|r
 ·exact Or.inr (first (union_subset l r))
 ·exact False.elim (touch (sep.mono (biUnion_subset_biUnion_of_subset_left _ l)
   (biUnion_subset_biUnion_of_subset_left _ r)))
 ·exact False.elim (touch (sep.symm.mono (biUnion_subset_biUnion_of_subset_left _ l)
   (biUnion_subset_biUnion_of_subset_left _ r)))
 exact Or.inl (snd (union_subset l r))
theorem Ÿ.insert {j:α} (h:Ÿ s X) (m:j∈X)
 (touch:¬Disjoint (s j) (s i)):Ÿ s (insert i X) := by
 have d:¬Disjoint (X.biUnion s) (({i}:Finset α).biUnion s) := by
  rw [singleton_biUnion]
  exact fun Ϟ=>touch (Ϟ.mono_left (subset_biUnion_of_mem s m))
 simpa using h.union (singleton s i) d
theorem span (a:X.Nonempty)
 (bridge:∀Y⊆X,Y.Nonempty→Y≠X→
   ∃z∈D,∃x∈Y,∃y∈X \ Y,¬Disjoint (s x) (s z)∧¬Disjoint (s z) (s y)):
 ∃B⊆D,B.card<X.card∧Ÿ s (X∪B) := by
 let R := X.powerset.filter fun Y=>Y.Nonempty∧
  ∃B⊆D,B.card<Y.card∧Ÿ s (Y∪B)
 obtain ⟨x,m⟩ := a
 have init:{x}∈R := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr m),
  singleton_nonempty _,∅,empty_subset _,by simp,by simpa using singleton s x⟩
 obtain ⟨Y,mY,max⟩ := exists_max_image R Finset.card ⟨_,init⟩
 obtain ⟨sub,ne,B,b,c,h⟩ := mem_filter.mp mY
 by_cases e:Y=X
 ·exact e▸(show ∃B⊆D,B.card<Y.card∧Ÿ s (Y∪B) from ⟨B,b,c,h⟩)
 obtain ⟨z,hz,x,hx,y,hy,p,q⟩ := bridge Y (mem_powerset.mp sub) ne e
 have conn := (h.insert (mem_union_left B hx) p).insert (mem_insert_self _ _) q
 have hy' := mem_sdiff.mp hy
 have hit:insert y Y∈R := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy'.1 (mem_powerset.mp sub)),
   insert_nonempty _ _,insert z B,insert_subset hz b,?_,?_⟩
  ·rw [card_insert_of_notMem hy'.2]
   exact (card_insert_le _ _).trans_lt (Nat.succ_lt_succ c)
  rwa [insert_union,union_insert]
 have z := max _ hit
 rw [card_insert_of_notMem hy'.2] at z
 omega
end
end ő.ad
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {K:Ő n k}
def atoms (M k:ℕ) [NeZero M] (tiles:Finset (Ő n t)) :=
 tiles.biUnion (ϔ M k)
theorem is_atom (sep:Ŕ tiles) (sub:∀T∈tiles,T⊆A)
 (cover:∀e∈A,∃T∈tiles,e∈T)
 (a:f∈reps M k tiles A) (conn:Ÿ tiles (∅ :Ő n k) (supp f)):
 f∈atoms M k tiles := by
 obtain ⟨e,he⟩ := conn.1
 obtain ⟨T,hT,m⟩ := cover e (Ϙ a he)
 have hit := not_disjoint_iff.mpr ⟨e,he,m⟩
 have h:supp f⊆A∩T := conn.left (by
  intro x m
  by_cases hx:x∈T
  ·exact mem_union_left _ (mem_inter.mpr ⟨Ϙ a m,hx⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨Ϙ a m,hx⟩))
  (fq sep hT A) (not_disjoint_iff.mpr ⟨e,he,mem_inter.mpr ⟨Ϙ a he,m⟩⟩)
 have eq:Ŵ f T=f := by
  funext x
  by_cases hx:x∈T
  ·simp [Ŵ,hx]
  have z:f x=0 := by_contra fun nz=>hx (mem_inter.mp (h (mem_supp.mpr nz))).2
  simp [Ŵ,hx,z]
 exact mem_biUnion.mpr ⟨T,hT,eq▸gJ sep (ţ.mp (mem_filter.mp a).1)
  (sub T hT) hT hit⟩
theorem jd (a:U∈Ŧ M tiles A (∅ :Ő n k))
 (conn:Ÿ tiles Q (supp (total U))) (s:S⊆U) (ne:S.Nonempty) (lt:S≠U):
 ∃T∈Q,∃f∈S,∃g∈U \ S,¬Disjoint (supp f) (covered t {T})∧
  ¬Disjoint (covered t {T}) (supp g) := by
 have d (f) (m:f∈S) (g) (u:g∈U \ S) :=
  (Ϻ.mp a).2 f (s m) g (mem_sdiff.mp u).1
    (fun e=>(mem_sdiff.mp u).2 (e▸m))
 have eq:S.biUnion supp∪(U \ S).biUnion supp=supp (total U) := by
  rw [←union_biUnion,union_sdiff_of_subset s,ϗ a]
 have pos (V) (h:V⊆U) (v:V.Nonempty):V.biUnion supp≠ ∅ := by
  obtain ⟨f,m⟩ := v
  exact ((Ϣ a (h m)).2.1.mono (subset_biUnion_of_mem _ m)).ne_empty
 have neg := (sdiff_nonempty.mpr (show ¬U⊆S from fun h=>lt (Subset.antisymm s h)))
 have Ϟ:¬Ż tiles Q (S.biUnion supp) ((U \ S).biUnion supp) :=
  fun h=>pos _ sdiff_subset neg ((conn.2 _ _ eq h).resolve_left (pos _ s ne))
 by_contra! none
 apply Ϟ
 constructor
 ·refine disjoint_left.mpr fun x m u=>?_
  obtain ⟨f,m,i⟩ := mem_biUnion.mp m
  obtain ⟨g,u,j⟩ := mem_biUnion.mp u
  exact disjoint_left.mp (d _ m _ u).1 i j
 constructor
 ·intro T h
  apply or_iff_not_imp_left.mpr
  intro aX
  obtain ⟨x,mx,xt⟩ := not_disjoint_iff.mp aX
  obtain ⟨f,m,i⟩ := mem_biUnion.mp mx
  refine disjoint_left.mpr fun y my yt=>?_
  obtain ⟨g,u,j⟩ := mem_biUnion.mp my
  exact disjoint_left.mp (((d _ m _ u).2.1 _ h).resolve_left
   (not_disjoint_iff.mpr ⟨x,i,xt⟩)) j yt
 intro T h
 apply or_iff_not_imp_left.mpr
 intro aX
 obtain ⟨x,mx,xt⟩ := not_disjoint_iff.mp aX
 obtain ⟨f,m,i⟩ := mem_biUnion.mp mx
 refine disjoint_left.mpr fun y my yt=>?_
 obtain ⟨g,u,j⟩ := mem_biUnion.mp my
 exact disjoint_left.mp (none T h f m g u (not_disjoint_iff.mpr ⟨x,i,xt⟩)) yt j
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
abbrev Tag (n t k M:ℕ) := Word n t M⊕Œ n k
def site:Tag n t k M→Ő n t := Sum.elim supp fun T=>covered t {T}
def cg (M:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (K:Ő n k) :=
 (atoms M k tiles).disjSum K
def Ϡ (M:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (A:Ő n t)
    (K:Ő n k) :=
 (ad.list (cg M tiles K) site (cg M tiles K).card).filter fun X=>
   X.toRight.card<X.toLeft.card∧X.toLeft∈Ŧ M tiles A (∅ :Ő n k)∧
    total X.toLeft∈reps M k tiles A
variable {K:Ő n k} {X:Finset (Tag n t k M)}
theorem bL (h:X∈Ϡ M tiles A K):X⊆cg M tiles K :=
 mem_powerset.mp (mem_filter.mp (mem_filter.mp h).1).1
theorem lS (a:U∈Ŧ M tiles A (∅ :Ő n k))
 (conn:Ÿ tiles Q (supp (total U))):
 ∃H⊆Q,H.card<U.card∧ad.Ÿ site (U.disjSum H) := by
 let Y:Finset (Tag n t k M) := U.disjSum ∅
 let D:Finset (Tag n t k M) := disjSum ∅ Q
 have pos:Y.Nonempty := by
  obtain ⟨e,h⟩ := conn.1
  rw [ϗ a] at h
  obtain ⟨f,m,_⟩ := mem_biUnion.mp h
  exact ⟨.inl f,by simpa [Y] using m⟩
 have bridge:∀Z⊆Y,Z.Nonempty→Z≠Y→
  ∃z∈D,∃x∈Z,∃y∈Y \ Z,¬Disjoint (site x) (site z)∧
   ¬Disjoint (site z) (site y) := by
  intro Z sub ne lt
  obtain ⟨l,r⟩ := subset_disjSum.mp sub
  have e:Z.toRight= ∅ := subset_empty.mp r
  have h:Z.toLeft.Nonempty := nonempty_iff_ne_empty.mpr fun van=>
   ne.ne_empty (by rw [←toLeft_disjSum_toRight (u := Z),van,e];simp)
  obtain ⟨T,m,f,mf,g,mg,b,c⟩ := jd a conn l h
   (fun eq=>lt (eq_disjSum_iff.mpr ⟨eq,e⟩))
  exact ⟨.inr T,by simpa [D] using m,.inl f,mem_toLeft.mp mf,.inl g,mem_sdiff.mpr
   ⟨by simpa [Y] using (mem_sdiff.mp mg).1,fun j=>(mem_sdiff.mp mg).2 (mem_toLeft.mpr j)⟩,b,c⟩
 obtain ⟨B,sub,b,c⟩ := ad.span pos bridge
 obtain ⟨l,r⟩ := subset_disjSum.mp sub
 have eq:B=(∅ :Finset (Word n t M)).disjSum B.toRight :=
  eq_disjSum_iff.mpr ⟨subset_empty.mp l,rfl⟩
 refine ⟨B.toRight,r,card_toRight_le.trans_lt (by simpa [Y] using b),?_⟩
 have join:Y∪B=U.disjSum B.toRight := by
  conv=>lhs;rw [eq]
  ext (x|x)<;>simp [Y]
 rwa [←join]
theorem dU (sep:Ŕ tiles) (sub:∀T∈tiles,T⊆A)
 (cover:∀e∈A,∃T∈tiles,e∈T) (q:Q⊆K)
 (a:f∈reps M k tiles A) (conn:Ÿ tiles Q (supp f)):
 ∃X∈Ϡ M tiles A K,X.toRight⊆Q∧total X.toLeft=f := by
 obtain ⟨U,h,rfl⟩ := a1 sep (∅ :Ő n k) a
 obtain ⟨H,b,s,link⟩ := lS h conn
 have inc:U.disjSum H⊆cg M tiles K := disjSum_mono (fun _ m=>
  is_atom sep sub cover (Ϣ h m).1 (Ϣ h m).2) (b.trans q)
 exact ⟨U.disjSum H,mem_filter.mpr
  ⟨mem_filter.mpr ⟨mem_powerset.mpr inc,card_le_card inc,link⟩,
   by simpa using And.intro s (And.intro h a)⟩,by simpa using b,by simp⟩
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {K H:Ő n k} {X:Finset (Tag n t k M)} {γ p η:ℝ}
omit [NeZero M] in
theorem eV (a:Ż tiles Q (supp f) (supp g)):
 (Ś Q (f+g)).card=(Ś Q f).card+(Ś Q g).card := by
 have eq:Ś Q (f+g)=Ś Q f∪Ś Q g := by
  ext T
  by_cases h:T∈Q
  ·rcases a.2.2 T h with e|e<;>simp [Ś,pair_add,h,aa e]
  simp [Ś,h]
 rw [eq]
 apply card_union_of_disjoint
 intro V s t T h
 have i := mem_filter.mp (s h)
 have j := mem_filter.mp (t h)
 exact False.elim ((a.2.2 T i.1).elim (fun e=>i.2 (aa e))
  (fun e=>j.2 (aa e)))
theorem hO (h:U∈Ŧ M tiles A Q):
 (Ś Q (total U)).card=∑f∈U,(Ś Q f).card := by
 induction U using Finset.induction_on with
 | empty=>simp [Ś,pair]
 | @insert f U no ih=>
   rw [show total (insert f U)=f+total U from sum_insert no,
    eV (aR h no),sum_insert no,ih (ώ h (subset_insert _ _))]
def aP (K:Ő n k) (X:Finset (Tag n t k M)) := Ś K (total X.toLeft)
def er (K:Ő n k) (γ:ℝ) (X:Finset (Tag n t k M)) (Q:Ő n k):Prop :=
 X.toRight⊆Q∧((aP K X∩Q).card:ℝ)<γ*wt (total X.toLeft)
theorem fL (sep:Ŕ tiles) (sub:∀T∈tiles,T⊆A)
 (cover:∀e∈A,∃T∈tiles,e∈T) (q:Q⊆K)
 (good:bY.avoid (er K γ) (Ϡ M tiles A K) Q):
 Ϯ M tiles A Q γ := by
 intro f a
 obtain ⟨U,h,rfl⟩ := a1 sep Q a
 rw [ϡ h,hO h,Nat.cast_sum,Nat.cast_sum,mul_sum]
 apply sum_le_sum
 intro g m
 obtain ⟨X,r,b,eq⟩ := dU sep sub cover q (Ϣ h m).1 (Ϣ h m).2
 rw [←eq]
 have ee:aP K X∩Q=Ś Q (total X.toLeft) := by
  ext T
  simp only [aP,Ś,mem_inter,mem_filter]
  exact ⟨fun p=>⟨p.2,p.1.2⟩,fun p=>⟨⟨q p.1,p.2⟩,p.1⟩⟩
 rw [←ee]
 exact le_of_not_gt fun less=>good X r ⟨b,less⟩
omit [NeZero M] in
theorem jI (K:Ő n k) (γ:ℝ) (X:Finset (Tag n t k M)):
 ϊ.fy (er K γ X) X.toRight (aP K X) := by
 constructor
 ·intro a no Q h
  refine ⟨fun x m=>(mem_insert.mp (h.1 m)).resolve_left (fun eq=>no (eq▸m)),?_⟩
  exact lt_of_le_of_lt (Nat.cast_le.mpr
   (card_le_card (inter_subset_inter (Subset.refl _) (subset_insert _ _)))) h.2
 intro a no Q h
 have eq:aP K X∩insert a Q=aP K X∩Q := by
  ext x
  by_cases e:x=a<;>simp [e,no]
 exact ⟨h.1.trans (subset_insert _ _),by rw [eq];exact h.2⟩
end
end ő.œ
end
end
section
section
namespace ő.ϊ
open Finset bY Real
open scoped Classical
noncomputable section
variable {α ι:Type} [DecidableEq α] {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p:ℝ} {f g:Finset α→Prop}
variable {κ:Type} {J:Finset κ} {Q:κ→Finset α→Prop}
 {R B:ι→Finset α} {C W:κ→Finset α} {b:ι→ℝ} {c:κ→ℝ}
 {u v w z x y:ℝ}
theorem combine (a:aI I P R B b u v) (d:aI J Q C W c w z)
 (r:u+w≤x) (s:v+z≤y):
 aI (I.disjSum J) (Sum.elim P Q) (Sum.elim R C) (Sum.elim B W) (Sum.elim b c) x y := by
 constructor
 ·rintro (i|j) m
  ·exact a.pos i (by simpa using m)
  exact d.pos j (by simpa using m)
 ·rintro (i|j) m
  ·exact a.cz i (by simpa using m)
  exact d.cz j (by simpa using m)
 ·intro i
  have h := (add_le_add (a.yes i) (d.yes i)).trans r
  simpa only [sum_filter,sum_disjSum,Sum.elim_inl,Sum.elim_inr] using! h
 intro i
 have h := (add_le_add (a.no i) (d.no i)).trans s
 simpa only [sum_filter,sum_disjSum,Sum.elim_inl,Sum.elim_inr] using! h
theorem js (a:aI I P R B b u v) (d:aI J Q C W c w z)
 (r:u+w≤x) (s:v+z≤y) (hp:0≤p) (hp':p≤1)
 (one:ϴ A p I P R B b x y) (two:ϴ A p J Q C W c x y):
 ∃D⊆A,avoid P I D∧avoid Q J D := by
 have Ş:ϴ A p (I.disjSum J) (Sum.elim P Q) (Sum.elim R C)
  (Sum.elim B W) (Sum.elim b c) x y := by
  unfold ϴ
  rintro (i|j) m
  ·exact one i (by simpa using m)
  exact two j (by simpa using m)
 obtain ⟨D,sub,ok⟩ := (combine a d r s).nB hp hp' Ş
 exact ⟨D,sub,fun i m=>ok (.inl i) (by simpa using m),
  fun i m=>ok (.inr i) (by simpa using m)⟩
end
end ő.ϊ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {K H:Ő n k} {X:Finset (Tag n t k M)} {γ p η:ℝ}
open ϊ
def d4 (K:Ő n k) (A:Ő n t) :=
 K.filter fun T=>¬Disjoint A (covered t {T})
theorem c4 (K:Ő n k) (A:Ő n t):
 (d4 K A).card≤A.card*delta t K := by
 have sub:d4 K A⊆A.biUnion (Ŗ.star K) := by
  intro T h
  obtain ⟨m,o⟩ := mem_filter.mp h
  obtain ⟨e,i,j⟩ := not_disjoint_iff.mp o
  obtain ⟨x,mx,b⟩ := ũ.ř.mp j
  rw [mem_singleton.mp mx] at b
  exact mem_biUnion.mpr ⟨e,i,mem_filter.mpr ⟨m,b⟩⟩
 apply ((card_le_card sub).trans card_biUnion_le).trans
 exact (sum_le_sum (s := A) (fun e _=>show (Ŗ.star K e).card≤delta t K from
  Ť K e)).trans_eq (by rw [sum_const,Nat.nsmul_eq_mul])
omit [NeZero M] in
theorem lw (K:Ő n k) (f:Word n t M):
 (Ś K f).card≤wt f*delta t K := by
 apply le_trans _ (c4 K (supp f))
 exact card_le_card fun T h=>mem_filter.mpr
  ⟨(mem_filter.mp h).1,fun d=>(mem_filter.mp h).2 (aa d)⟩
def cn (t:ℕ) (K:Ő n k) :=
 (K.powersetCard 2).filter fun E=>¬ų t E
def cq (E Q:Ő n k) := E⊆Q
theorem j9 (q:Q⊆K) (h:bY.avoid cq (cn t K) Q):
 ų t Q := by
 apply Finset.sup_le
 intro e _
 apply card_le_one.mpr
 intro T m W j
 obtain ⟨tm,s⟩ := mem_filter.mp m
 obtain ⟨wm,r⟩ := mem_filter.mp j
 by_contra ne
 have Ϟ:¬ų t ({T,W}:Ő n k) := by
  intro pack
  exact ne (card_le_one.mp ((Ť {T,W} e).trans pack) T
   (mem_filter.mpr ⟨by simp,s⟩) W (mem_filter.mpr ⟨by simp,r⟩))
 have sm:({T,W}:Ő n k)⊆Q := insert_subset tm (singleton_subset_iff.mpr wm)
 exact h _ (mem_filter.mpr
  ⟨mem_powersetCard.mpr ⟨sm.trans q,by simp [ne]⟩,Ϟ⟩) sm
theorem aU (t:ℕ) (T:Œ n k):(covered t {T}).card≤b k t := by
 simpa using Ŗ.fw (t := t) ({T}:Ő n k)
theorem kt (K:Ő n k) (t:ℕ) (T:Œ n k):
 ((cn t K).filter fun E=>T∈E).card≤b k t*delta t K := by
 have bound := (c4 K (covered t {T})).trans
  (Nat.mul_le_mul_right _ (aU _ _))
 apply le_trans _ bound
 apply le_trans _ (card_image_le (f := fun W=>({T,W}:Ő n k)))
 apply card_le_card
 intro E m
 obtain ⟨z,mem⟩ := mem_filter.mp m
 obtain ⟨sub,ne⟩ := mem_filter.mp z
 obtain ⟨sub,c⟩ := mem_powersetCard.mp sub
 obtain ⟨W,eq⟩ := card_eq_one.mp (show (E.erase T).card=1 from by
  rw [card_erase_of_mem mem,c])
 have he:E={T,W} := by rw [←eq,insert_erase mem]
 refine mem_image.mpr ⟨W,mem_filter.mpr ⟨sub (by rw [he];simp),?_⟩,he.symm⟩
 intro dis
 apply ne
 apply Finset.sup_le
 intro e _
 by_cases h:e.val⊆T.val
 ·have out:¬e.val⊆W.val := fun b=>disjoint_left.mp dis
   (ũ.ř.mpr ⟨T,mem_singleton_self _,h⟩)
   (ũ.ř.mpr ⟨W,mem_singleton_self _,b⟩)
  simp [degree,he,filter_insert,filter_singleton,h,out]
 simp [degree,he,filter_insert,h]
 exact (card_le_card (filter_subset _ _)).trans_eq (card_singleton _)
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {K H:Ő n k} {X:Finset (Tag n t k M)} {γ p η:ℝ}
open ϊ
def Ϩ (l r:ℝ):Tag n t k M→ℝ :=
 Sum.elim (fun f=>exp (-(l*wt f))) fun _=>r
def bG (l r:ℝ) (X:Finset (Tag n t k M)) :=
 ∏i∈X,Ϩ l r i
omit [NeZero M] in
theorem dk (l:ℝ) (rp:0≤r) (i:Tag n t k M):
 0≤Ϩ l r i := by
 cases i
 ·exact (exp_pos _).le
 exact rp
omit [NeZero M] in
theorem a8 (l:ℝ) (rp:0≤r) (X:Finset (Tag n t k M)):
 0≤bG l r X := prod_nonneg fun i _=>dk l rp i
theorem ke (l r:ℝ) (m:X∈Ϡ M tiles A K):
 bG l r X=exp (-(l*wt (total X.toLeft)))*r^X.toRight.card := by
 rw [bG,prod_sum_eq_prod_toLeft_mul_prod_toRight]
 simp only [Ϩ,Sum.elim_inl,Sum.elim_inr,prod_const,←exp_sum,sum_neg_distrib,
  ←mul_sum,ϡ (mem_filter.mp m).2.2.1,Nat.cast_sum]
def aZ (M k:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (l δ:ℝ) :=
 ∀e,∑f∈atoms M k tiles with e∈supp f,exp (-(l*wt f))≤δ
theorem jK (a:aZ M k tiles l δ) (K:Ő n k) (rp:0≤r)
 (e:Œ n t):
 ∑j∈cg M tiles K with e∈site j,Ϩ l (2*r) j≤
  δ+2*r*delta t K := by
 have eq:(K.filter fun T=>e∈covered t {T})=Ŗ.star K e := by
  ext T
  simp [Ŗ.star,ũ.ř]
 have one:∑T∈K with e∈covered t {T},2*r≤2*r*delta t K := by
  rw [eq,sum_const,nsmul_eq_mul,mul_comm (2*r)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Ť K e)) (by positivity)
 rw [sum_filter,cg,sum_disjSum]
 simpa only [sum_filter,Ϩ,site,Sum.elim_inl,Sum.elim_inr]
  using! add_le_add (a e) one
theorem j1 (a:aZ M k tiles l δ) (K:Ő n k) (rp:0≤r)
 (i:Tag n t k M):
 ∑j∈ad.ei (cg M tiles K) site i,Ϩ l (2*r) j≤
  (δ+2*r*delta t K)*(site i).card := by
 have eq:ad.ei (cg M tiles K) site i=
  (cg M tiles K).filter fun j=>¬Disjoint (site i) (site j) := by
  ext j
  simp [ad.ei,disjoint_comm]
 rw [eq]
 exact coordinate _ _ _ (fun j _=>dk l (by positivity) j) (jK a K rp)
theorem dQ (lp:0≤l) (a:aZ M k tiles l δ) (rp:0≤r)
 (Ş:δ+2*r*delta t K≤l) (limit:exp (l*b k t)≤2)
 (A:Ő n t) (i:Tag n t k M):
 ∑X∈Ϡ M tiles A K with i∈X,bG (2*l) r X≤Ϩ l (2*r) i := by
 by_cases m:i∈cg M tiles K
 ·have step (j:Tag n t k M) (_:j∈cg M tiles K):
   Ϩ (2*l) r j*
     exp (∑z∈ad.ei (cg M tiles K) site j,Ϩ l (2*r) z)≤
      Ϩ l (2*r) j := by
   apply (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ((j1 a K rp j).trans
      (mul_le_mul_of_nonneg_right Ş (Nat.cast_nonneg _))))
    (dk _ rp j)).trans
   cases j with
   | inl f=>
     change exp (-(2*l*wt f))*exp (l*wt f)≤exp (-(l*wt f))
     rw [←exp_add,exp_le_exp]
     linarith
   | inr T=>
     change r*exp (l*(covered t {T}).card)≤2*r
     rw [mul_comm]
     exact mul_le_mul_of_nonneg_right ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (aU t T)) lp)).trans limit) rp
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
   (fun _ _ _=>a8 _ rp _)).trans
     (ad.kP (dk _ rp) step _ _ m)
 have z:(Ϡ M tiles A K).filter (fun X=>i∈X)= ∅ :=
  eq_empty_of_forall_notMem fun X h=>m (bL (mem_filter.mp h).1 (mem_filter.mp h).2)
 rw [z,sum_empty]
 exact dk l (by positivity) i
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {K H:Ő n k} {X:Finset (Tag n t k M)} {γ p η:ℝ}
open ϊ
theorem fO (lp:0≤l) (a:aZ M k tiles l δ) (rp:0≤r)
 (Ş:δ+2*r*delta t K≤l) (limit:exp (l*b k t)≤2)
 (A:Ő n t) (e:Œ n t):
 ∑X∈Ϡ M tiles A K with e∈supp (total X.toLeft),bG (2*l) r X≤δ := by
 let F := (atoms M k tiles).filter fun f=>e∈supp f
 calc
  _≤∑X∈Ϡ M tiles A K,∑f∈F with f∈X.toLeft,bG (2*l) r X := by
   rw [sum_filter]
   apply sum_le_sum
   intro X m
   split
   next h=>
    rw [ϗ (mem_filter.mp m).2.2.1] at h
    obtain ⟨f,mf,hf⟩ := mem_biUnion.mp h
    have inc:X.toLeft⊆atoms M k tiles := (subset_disjSum.mp (bL m)).1
    have j:f∈F := mem_filter.mpr ⟨inc mf,hf⟩
    exact single_le_sum (fun _ _=>a8 _ rp X) (mem_filter.mpr ⟨j,mf⟩)
   exact sum_nonneg fun _ _=>a8 _ rp X
  _≤_ := by
   simp_rw [sum_filter (s := F)]
   rw [sum_comm]
   apply le_trans _ (a e)
   apply sum_le_sum
   intro f _
   have h := dQ lp a rp Ş limit A (.inl f)
   rw [sum_filter] at h
   simpa only [mem_toLeft,Ϩ,Sum.elim_inl] using! h
theorem i2 (lp:0≤l) (dp:0≤δ) (a:aZ M k tiles l δ) (rp:0≤r)
 (Ş:δ+2*r*delta t K≤l) (limit:exp (l*b k t)≤2)
 (A:Ő n t) (γ:ℝ):
 aI (Ϡ M tiles A K) (er K γ) toRight (aP K)
  (bG (2*l) r) (2*r) (δ*b k t) := by
 refine ⟨fun _ _=>a8 _ rp _,fun X _=>jI K γ X,?_,?_⟩
 ·intro T
  simpa only [mem_toRight,Ϩ,Sum.elim_inr] using!
   dQ lp a rp Ş limit A (.inr T)
 intro T
 have z := coordinate (Ϡ M tiles A K) (fun X=>supp (total X.toLeft))
  (covered t {T}) (fun _ _=>a8 _ rp _) (fO lp a rp Ş limit A)
 apply le_trans _ (z.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (aU t T)) dp))
 apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>a8 _ rp _)
 intro X h
 obtain ⟨m,j⟩ := mem_filter.mp h
 exact mem_filter.mpr ⟨m,fun d=>(mem_filter.mp j).2 (aa d.symm)⟩
theorem ko (K:Ő n k) (t:ℕ) (p:ℝ):
 aI (cn t K) cq id (fun _=> ∅)
  (fun _=>4*p^2) (4*p^2*b k t*delta t K) 0 := by
 constructor
 ·intro E _
  positivity
 ·intro E _
  exact ⟨fun a no D s x m=>(mem_insert.mp (s m)).resolve_left (fun e=>no (e▸m)),
   fun a _ D s=>s.trans (subset_insert _ _)⟩
 ·intro T
  rw [sum_const,nsmul_eq_mul,mul_comm,mul_assoc (4*p^2)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast kt K t T) (by positivity)
 intro T
 simp
theorem kF {x y:ℝ} (K:Ő n k) (t:ℕ) (hp:0≤p) (small:p≤1/2)
 (yl:exp (2*y)≤2):
 ϴ K p (cn t K) cq id (fun _=> ∅)
   (fun _=>4*p^2) x y := by
 intro E m
 obtain ⟨sub,c⟩ := mem_powersetCard.mp (mem_filter.mp m).1
 refine ⟨by nlinarith,?_⟩
 unfold cq
 rw [ce p sub,id_eq,c]
 simp only [card_empty,Nat.cast_zero,mul_zero,add_zero,Nat.cast_ofNat,mul_comm y]
 nlinarith only [mul_le_mul_of_nonneg_left yl (sq_nonneg p)]
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {K H:Ő n k} {X:Finset (Tag n t k M)} {γ p η:ℝ}
open ϊ
variable {x y J:ℝ}
def eA (M k:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (l J:ℝ) :=
 ∀f∈atoms M k tiles,J+2≤l*wt f
theorem h8 (a:eA M k tiles l J) (m:X∈Ϡ M tiles A K)
 (jp:0≤J) (yp:y≤1):
 1+(y+J)*X.toRight.card≤l*wt (total X.toLeft) := by
 have sub := (subset_disjSum.mp (bL m)).1
 have many:(X.toRight.card:ℝ)+1≤X.toLeft.card := by
  exact_mod_cast (show X.toRight.card+1≤X.toLeft.card from (mem_filter.mp m).2.1)
 have z := sum_le_sum (s := X.toLeft) fun f h=>a f (sub h)
 rw [←mul_sum,←Nat.cast_sum,←ϡ (mem_filter.mp m).2.2.1,sum_const,nsmul_eq_mul] at z
 apply le_trans _ z
 nlinarith [mul_le_mul_of_nonneg_right many (show 0≤J+2 by linarith),
  mul_le_mul_of_nonneg_right yp (Nat.cast_nonneg X.toRight.card:(0:ℝ)≤_)]
theorem kD {i j:ℕ} {v w:ℝ}
 (hp:0≤p) (few:1+(y+J)*i≤l*w)
 (small:x*j≤l*w) (mean:64*l*w≤v):
 2*(p^i*exp (-v/16))*exp (y*i+x*j)≤
  exp (-(2*l*w))*(exp (-J)*p)^i := by
 have two:2≤exp 1 := by linarith [add_one_le_exp 1]
 apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right two
  (mul_nonneg (pow_nonneg hp _) (exp_pos _).le)) (exp_pos _).le).trans
 rw [mul_pow,←exp_nat_mul]
 calc
  _=exp (1+(-v/16)+(y*i+x*j))*p^i := by simp only [exp_add];ring
  _≤exp (-(2*l*w)+i* -J)*p^i :=
   mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (pow_nonneg hp _)
  _=_ := by rw [exp_add,mul_assoc]
theorem is (a:eA M k tiles l J) (jp:0≤J) (lp:0≤l)
 (hp:0≤p) (hp':p≤1) (xp:0≤x) (yp:y≤1) (size:x*delta t K≤l)
 (low:∀f∈reps M k tiles A,64*l*wt f≤(Ś K f).card*p):
 ϴ K p (Ϡ M tiles A K) (er K l) toRight (aP K)
   (bG (2*l) (exp (-J)*p)) x y := by
 intro X m
 let f := total X.toLeft
 have pos:0≤(wt f:ℝ) := Nat.cast_nonneg _
 have head:64*l*wt f≤(aP K X).card*p := low _ (mem_filter.mp m).2.2.2
 have small:x*(aP K X).card≤l*wt f := by
  calc
   _≤x*((wt f:ℝ)*delta t K) := mul_le_mul_of_nonneg_left
    (by exact_mod_cast lw K f) xp
   _=x*delta t K*wt f := by ring
   _≤_ := mul_le_mul_of_nonneg_right size pos
 rw [ke _ _ m]
 constructor
 ·have z:exp (-J)*p≤1 :=
   (mul_le_of_le_one_left hp (exp_le_one_iff.mpr (neg_nonpos.mpr jp))).trans hp'
  exact (mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr
   (neg_nonpos.mpr (by positivity)))).trans (pow_le_one₀ (by positivity) z)
 have ϫ := fv hp hp' (show aP K X⊆K from filter_subset _ _)
  (subset_disjSum.mp (bL m)).2 (z := l*wt f) (by nlinarith [mul_nonneg lp pos])
 exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ϫ (by norm_num:(0:ℝ)≤2))
  (exp_pos _).le).trans (kD hp (h8 a m jp yp) small head)
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {K H:Ő n k} {X:Finset (Tag n t k M)} {γ p η:ℝ}
open Filter Topology ŗ
variable {J:ℝ} {h:ℕ}
theorem dd (ht:t<k) (M:ℕ) [NeZero M] (lp:0<l) (J:ℝ):
 ∀ᶠ h:ℕ in atTop,∀{n:ℕ} (tiles:Finset (Ő n t)),Shape h tiles→
  eA M k tiles l J := by
 obtain ⟨m,hm⟩ := exists_nat_gt ((J+2)*t/l)
 have bet := (div_lt_iff₀ lp).mp hm
 filter_upwards [eventually_ge_atTop ((m+1)*(k-t))] with h large
 intro n tiles sh f a
 obtain ⟨T,z,v⟩ := mem_biUnion.mp a
 obtain ⟨Y,e,rfl⟩ := sh T z
 have w := fo ht.le (Nat.succ_pos m) (large.trans_eq e.symm) v
 have tr:(0:ℝ)<t := Nat.cast_pos.mpr (by
  by_contra h
  have t0:t=0 := by omega
  rw [show t*wt f=0 from (congrArg (· *wt f) t0).trans (zero_mul _)] at w
  omega)
 have co:(m:ℝ)+1≤t*(wt f:ℝ) := by exact_mod_cast w
 apply (mul_le_mul_iff_left₀ tr).mp
 nlinarith [mul_le_mul_of_nonneg_right co lp.le]
theorem ba {T:Ő n t} (a:f∈ϔ M k T):supp f⊆T := by
 intro e m
 exact by_contra fun z=>mem_supp.mp m ((ţ.mp (mem_filter.mp a).1).1 e z)
theorem gA (sep:Ŕ tiles) (dp:0≤δ)
 (small:∀T∈tiles,∑f∈ϔ M k T,ŷ l f≤δ):
 aZ M k tiles l δ := by
 intro e
 let F := (atoms M k tiles).filter fun f=>e∈supp f
 rcases eq_empty_or_nonempty F with z|ne
 ·change ∑f∈F,_≤_
  rw [z,sum_empty]
  exact dp
 obtain ⟨f,m⟩ := ne
 obtain ⟨a,j⟩ := mem_filter.mp m
 obtain ⟨T,mT,b⟩ := mem_biUnion.mp a
 have sub:F⊆ϔ M k T := by
  intro g h
  obtain ⟨i,v⟩ := mem_filter.mp h
  obtain ⟨C,z,c⟩ := mem_biUnion.mp i
  have eq:C=T := by_contra fun nz=>disjoint_left.mp (sep C z T mT nz)
   (ba c v) (ba b j)
  exact eq▸c
 apply le_trans _ (small T mT)
 apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub fun g _ _=>bU l g)
 exact sum_le_sum fun g _=>by unfold ŷ;linarith [exp_pos (-(l*wt g))]
theorem ds (ht:t<k) (tp:1≤t) (M:ℕ) [NeZero M] (lp:0<l)
 (dp:0<δ):
 ∀ᶠ h:ℕ in atTop,∀{n:ℕ} (tiles:Finset (Ő n t)),Shape h tiles→
  Ŕ tiles→aZ M k tiles l δ := by
 have kp:0<k := by omega
 let u := l/(2*k*t)
 have up:0<u := by unfold u;positivity
 have budget:2*k*t*u≤l := (mul_div_cancel₀ l (by positivity:(2*(k:ℝ)*t)≠0)).le
 filter_upwards [fC k t M up lp dp] with h h0
 intro n tiles sh sep
 apply gA sep dp.le
 intro T m
 obtain ⟨Y,e,rfl⟩ := sh T m
 subst h
 apply (gN M ht h0.1 up budget h0.2.1).trans
 apply le_trans _ h0.2.2.2.1
 unfold ϕ
 have nn := dH t M u Y.card
 nlinarith only [mul_nonneg (show 0≤2*exp 1-1 by linarith [add_one_le_exp 1])
  (show 0≤(Y.card:ℝ)*ϒ t M u Y.card from mul_nonneg (Nat.cast_nonneg _) nn)]
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {K H:Ő n k} {X:Finset (Tag n t k M)} {γ p η:ℝ}
open ϊ Filter Topology
variable {J a D:ℝ}
theorem kT (sep:Ŕ tiles) (sub:∀T∈tiles,T⊆A)
 (cover:∀e∈A,∃T∈tiles,e∈T)
 (lp:0<l) (jp:0≤J) (ls:l*b k t≤1) (limit:exp (l*b k t)≤2)
 (light:aZ M k tiles l (l/2)) (heavy:eA M k tiles l J)
 (hp:0≤p) (hp':p≤1/2)
 (bp:4*p^2*b k t*delta t K*delta t K≤l/2) (cp:2*(exp (-J)*p)*delta t K≤l/2)
 (det:∀f∈reps M k tiles A,64*l*wt f≤(Ś K f).card*p):
 ∃Q⊆K,ų t Q∧Ϯ M tiles A Q l := by
 let x := 4*p^2*b k t*delta t K+2*(exp (-J)*p)
 let y := l/2*b k t
 have xp:0≤x := by unfold x;positivity
 have yp:y≤1 := by unfold y;linarith
 have yl:exp (2*y)≤2 := by rwa [show 2*y=l*b k t by unfold y;ring]
 have size:x*delta t K≤l := by unfold x;rw [add_mul];linarith
 have lb := i2 lp.le (by positivity:(0:ℝ)≤l/2) light
  (by positivity:0≤exp (-J)*p) (by linarith:l/2+2*(exp (-J)*p)*delta t K≤l) limit A l
 have ub := ko K t p
 have paid := is heavy jp lp.le hp (by linarith) xp yp size det
 have paid' := kF (x := x) K t hp hp' yl
 obtain ⟨Q,q,ok,good⟩ := js ub lb (le_refl x) (by rw [zero_add])
  hp (by linarith) paid' paid
 exact ⟨Q,q,j9 q ok,fL sep sub cover q good⟩
theorem dr (k t:ℕ) (cp:0<c):
 ∃l a J:ℝ,0<l∧0<a∧0≤J∧a≤1/2∧l*b k t≤1∧
  exp (l*b k t)≤2∧4*a^2*b k t≤l/2∧exp (-J)≤l/2∧64*l≤c*a := by
 let v:ℝ := b k t
 have vp:0≤v := Nat.cast_nonneg _
 have logp:0<log 2 := log_pos (by norm_num)
 obtain ⟨a,ap,small⟩ := exists_between (show (0:ℝ)< min (1/2)
  (min (c/(512*(v+1))) (min (64/(c*(v+1))) (64*log 2/(c*(v+1))))) from by positivity)
 obtain ⟨as,u⟩ := lt_min_iff.mp small
 obtain ⟨s,u⟩ := lt_min_iff.mp u
 obtain ⟨d,e⟩ := lt_min_iff.mp u
 have z := (lt_div_iff₀ (by positivity)).mp s
 have y := (lt_div_iff₀ (by positivity)).mp d
 have w := (lt_div_iff₀ (by positivity)).mp e
 let l := c*a/64
 have lp:0<l := by unfold l;positivity
 have le:l*v≤1 := by unfold l;nlinarith [mul_pos cp ap]
 have ex:exp (l*v)≤2 := (exp_le_exp.mpr
  (by unfold l;nlinarith [mul_pos cp ap]:l*v≤log 2)).trans_eq (exp_log (by norm_num))
 let J := max 0 (-log (l/2))
 have Ş:exp (-J)≤l/2 :=
  (exp_le_exp.mpr (neg_le.mp (le_max_right 0 (-log (l/2))))).trans_eq (exp_log (by positivity))
 refine ⟨l,a,J,lp,ap,le_max_left _ _,as.le,le,ex,?_,Ş,by unfold l;linarith⟩
 change 4*a^2*v≤c*a/64/2
 nlinarith [mul_lt_mul_of_pos_right z ap,sq_nonneg a]
theorem eB (ht:t<k) (tp:1≤t) (M:ℕ) [NeZero M] (cp:0<c):
 ∃γ:ℝ,0<γ∧ ∀ᶠ h:ℕ in atTop,
  ∀{n:ℕ} (tiles:Finset (Ő n t)) (A:Ő n t) (K:Ő n k) (D:ℝ),
   Ŕ tiles→Shape h tiles→(∀T∈tiles,T⊆A)→
   (∀e∈A,∃T∈tiles,e∈T)→1≤D→(delta t K:ℝ)≤D→
   Ϯ M tiles A K (c*D)→∃Q⊆K,ų t Q∧Ϯ M tiles A Q γ := by
 obtain ⟨l,a,J,lp,ap,jp,as,ls,lim,pa,pe,hc⟩ := dr k t cp
 refine ⟨l,lp,?_⟩
 filter_upwards [ds ht tp M lp (half_pos lp),dd ht M lp J] with h v w
 intro n tiles A K D sep sh sub cover dp size det
 have pos:0<D := by linarith
 let p := a/D
 have hp:0<p := by unfold p;positivity
 have eq:p*D=a := div_mul_cancel₀ a pos.ne'
 have hp':p≤1/2 := by nlinarith
 have pr:p*delta t K≤a := (mul_le_mul_of_nonneg_left size hp.le).trans_eq eq
 refine kT sep sub cover lp jp ls lim (v tiles sh sep) (w tiles sh)
  hp.le hp' ?_ ?_ ?_
 ·apply le_trans _ pa
  rw [show 4*p^2*b k t*delta t K*delta t K=4*(p*delta t K)^2*b k t by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
   (pow_le_pow_left₀ (by positivity) pr 2) (by norm_num)) (Nat.cast_nonneg _)
 ·apply le_trans _ pe
  rw [show 2*(exp (-J)*p)*delta t K=exp (-J)*(2*(p*delta t K)) by ring]
  exact mul_le_of_le_one_right (exp_pos _).le (by linarith)
 intro f m
 apply le_trans _ (mul_le_mul_of_nonneg_right (det f m) hp.le)
 rw [show c*D*(wt f:ℝ)*p=c*(p*D)*wt f by ring,eq]
 exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
end
end ő.œ
end
end
section
section
namespace ő.Ž
open Finset ϥ
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Ő n k}
open Ř ŕ ť Ϫ Extension œ Filter
def fA (D C h:ℕ) (α c C₀:ℝ) (G:Ő n t) (F:Ő n k)
    (tiles:Finset (Ő n t)) (A:Ő n t) (Y:Ő n k) :=
 ∃V⊆A,∃Ŭ:Finset (Ő n t),
  (∀T∈tiles,T∉Ŭ→Disjoint V T)∧Ŕ Ŭ∧Shape h Ŭ∧
  (∀T∈Ŭ,T⊆V)∧(∀e∈V,∃T∈Ŭ,e∈T)∧
  (∃L:ℝ,0<L∧a7 (modulus k) k Ŭ V α L∧Closed V α L C₀)∧
  aF V α∧
  ∃P Z:Ő n t,∃M:Finset (Finset (Fin n)),
   Ϸ D t M∧D*delta (t-1) Z≤n∧
   (∀e∈G \ V,ef M e.val→e∉Z→ϵ C P F e)∧
   ∃K⊆Y,P⊆V∧Disjoint P (covered t K)∧K⊆Ű V F∧
    ∃d:ℝ,1≤d∧(delta t K:ℝ)≤d∧Ϯ (modulus k) Ŭ V K (c*d)
theorem dZ (ht:t<k) (tp:1≤t)
 {c C₀:ℝ} (cp:0<c) (bp:0<C₀):
 ∀ᶠ h:ℕ in atTop,Admissible h k t 1→
  ∀α:ℝ,0<α→ ∀ᶠ n:ℕ in atTop,
  ∀D C κ p,∀(G:Ő n t) (F:Ő n k)
   (tiles:Finset (Ő n t)) (A:Ő n t),
  aj t κ p (fA D C h α c C₀ G F tiles A)→fD D C κ p G F tiles A := by
 obtain ⟨γ,gp,pack⟩ := eB ht tp (modulus k) cp
 filter_upwards [fQ ht tp gp bp,pack] with h test pick
 intro adm α ap
 filter_upwards [test adm α ap] with n ready
 intro D C κ p G F tiles A ok
 apply ready D C κ p G F tiles A
 refine ok.mono ?_
 rintro Y ⟨V,v,Ŭ,discard,sep,sh,inc,cover,localData,count,
  P,Z,M,small,few,menus,K,m,pv,dj,leg,d,dp,deg,det⟩
 obtain ⟨Q,q,good,bN⟩ := pick Ŭ V K d sep sh inc cover dp deg det
 exact ⟨V,v,Ŭ,discard,sep,sh,inc,cover,localData,count,
  P,Z,M,small,few,menus,Q,q.trans m,pv,dj.mono_right (ũ.aK q),q.trans leg,good,bN⟩
end
end ő.Ž
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {K H:Ő n k} {X:Finset (Tag n t k M)} {γ p η:ℝ}
open ϊ
variable {z D:ℝ} {s:ℕ}
theorem eR (m:X∈Ϡ M tiles A K):
 X.toRight.card<wt (total X.toLeft) := by
 have c := (mem_filter.mp m).2.2.1
 rw [ϡ c]
 exact (mem_filter.mp m).2.1.trans_le (by
  simpa using sum_le_sum (s := X.toLeft) (fun f mf=>
   show 1≤wt f from card_pos.mpr (Ϣ c mf).2.1))
theorem jU (lp:0≤l) (a:aZ M k tiles l δ) (rp:0≤r)
 (Ş:δ+2*r*delta t K≤l) (limit:exp (l*b k t)≤2)
 (A:Ő n t):
 ∑X∈Ϡ M tiles A K,bG (2*l) r X≤A.card*δ := by
 calc
  _≤∑X∈Ϡ M tiles A K,
    ∑e∈A with e∈supp (total X.toLeft),bG (2*l) r X := by
   apply sum_le_sum
   intro X m
   obtain ⟨e,h⟩ := card_pos.mp (show 0<(supp (total X.toLeft)).card from
    (Nat.zero_le _).trans_lt (eR m))
   exact single_le_sum (fun _ _=>a8 _ rp _)
    (mem_filter.mpr ⟨Ϙ (mem_filter.mp m).2.2.2 h,h⟩)
  _≤_ := by
   simp_rw [sum_filter (s := A)]
   rw [sum_comm]
   have h := sum_le_sum (s := A) fun e _=>fO lp a rp Ş limit A e
   simpa only [sum_filter,sum_const,nsmul_eq_mul] using! h
theorem jP (hp:0≤p) (hp':p≤1) (lp:0≤l) (zl:l≤z)
 (low:∀f∈reps M k tiles A,64*z*wt f≤(Ś K f).card*p)
 (m:X∈Ϡ M tiles A K) (large:s≤wt (total X.toLeft)):
 pr K p (er K (32*z) X)≤exp (-(z*s))*bG (2*l) (exp (-z)*p) X := by
 let f := total X.toLeft
 have head:64*z*wt f≤(aP K X).card*p := low _ (mem_filter.mp m).2.2.2
 have ϫ := fv hp hp' (show aP K X⊆K from filter_subset _ _)
  (subset_disjSum.mp (bL m)).2 (z := 32*z*wt f) (by linarith)
 apply ϫ.trans
 rw [ke _ _ m,mul_pow,←exp_nat_mul,mul_comm (p^_),←mul_assoc,
  ←mul_assoc,←exp_add,←exp_add]
 apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
 rw [exp_le_exp]
 have small:(X.toRight.card:ℝ)≤wt f := Nat.cast_le.mpr (eR m).le
 have big:(s:ℝ)≤wt f := Nat.cast_le.mpr large
 have zp := lp.trans zl
 change _≤ -(z*s)+ -(2*l*wt f)+X.toRight.card* -z
 linarith [mul_le_mul_of_nonneg_left small zp,mul_le_mul_of_nonneg_left big zp,
  mul_le_mul_of_nonneg_right zl (Nat.cast_nonneg (wt f):(0:ℝ)≤_)]
def ϯ (M:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (A:Ő n t)
    (Q:Ő n k) (s:ℕ) (γ:ℝ) :=
 ∀f∈reps M k tiles A,Ÿ tiles Q (supp f)→s≤wt f→
  γ*wt f≤(Ś Q f).card
theorem f4 (sep:Ŕ tiles) (sub:∀T∈tiles,T⊆A)
 (cover:∀e∈A,∃T∈tiles,e∈T)
 (hp:0≤p) (hp':p≤1) (lp:0≤l) (zl:l≤z)
 (low:∀f∈reps M k tiles A,64*z*wt f≤(Ś K f).card*p)
 (a:aZ M k tiles l δ)
 (Ş:δ+2*(exp (-z)*p)*delta t K≤l) (limit:exp (l*b k t)≤2) (s:ℕ):
 pr K p (fun Q=>¬ϯ M tiles A Q s (32*z))≤
  exp (-(z*s))*(A.card*δ) := by
 let F := (Ϡ M tiles A K).filter fun X=>s≤wt (total X.toLeft)
 apply le_trans (Ϲ hp hp' F (er K (32*z)) ?_)
 ·have rp:0≤exp (-z)*p := by positivity
  have Š := jU lp a rp Ş limit A
  have est := sum_le_sum (s := F) fun X m=>
   jP hp hp' lp zl low (mem_filter.mp m).1 (mem_filter.mp m).2
  rw [←mul_sum] at est
  exact est.trans (mul_le_mul_of_nonneg_left
   ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>
     a8 _ rp _)).trans Š) (exp_pos _).le)
 intro Q q no
 unfold ϯ at no
 push Not at no
 obtain ⟨f,m,b,c,d⟩ := no
 obtain ⟨X,x,h,rfl⟩ := dU sep sub cover q m b
 refine ⟨X,mem_filter.mpr ⟨x,c⟩,h,?_⟩
 apply lt_of_le_of_lt _ d
 exact Nat.cast_le.mpr (card_le_card fun T u=>
  mem_filter.mpr ⟨(mem_inter.mp u).2,(mem_filter.mp (mem_inter.mp u).1).2⟩)
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {K H:Ő n k} {X:Finset (Tag n t k M)} {γ p η:ℝ}
open Filter Topology
variable {z ρ:ℝ}
theorem b2 (hn:1≤n) (t p:ℕ) (big:((t:ℝ)+p)*log n≤z):
 exp (-z)*(n:ℝ)^t≤((n:ℝ)^p)⁻¹ := by
 have pn:0<(n:ℝ) := Nat.cast_pos.mpr hn
 apply (mul_le_mul_iff_left₀ (pow_pos pn p)).mp
 rw [inv_mul_cancel₀ (by positivity),mul_assoc,←pow_add,←exp_log (pow_pos pn (t+p)),
  log_pow,←exp_add,exp_le_one_iff,Nat.cast_add]
 linarith
theorem h9 (cp:0<c) (lp:0<l):
 ∀ᶠ z:ℝ in atTop,l≤c*z/64∧2*exp (-(c*z/64))*z≤l/2 := by
 have u:Tendsto (fun z:ℝ=>c*z/64) atTop atTop :=
  (tendsto_id.const_mul_atTop cp).atTop_div_const (by norm_num)
 have van := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp u).const_mul (128/c)
 rw [mul_zero] at van
 filter_upwards [u.eventually (eventually_ge_atTop l),
  van.eventually (ge_mem_nhds (half_pos lp))] with z h Š
 refine ⟨h,?_⟩
 simp only [Function.comp_apply,pow_one] at Š
 apply le_trans _ Š
 apply le_of_eq
 field_simp
 ring
theorem fE (ht:t<k) (tp:1≤t) (M:ℕ) [NeZero M] (cp:0<c):
 ∀ᶠ h:ℕ in atTop,∀ρ:ℝ,0<ρ→∀q:ℕ,∃s:ℕ,∀ᶠ n:ℕ in atTop,
  ∀(tiles:Finset (Ő n t)) (A:Ő n t) (K:Ő n k) (D p:ℝ),
   Ŕ tiles→Shape h tiles→(∀T∈tiles,T⊆A)→
   (∀e∈A,∃T∈tiles,e∈T)→(delta t K:ℝ)≤D→
   Ϯ M tiles A K (c*D)→0≤p→p≤1→ρ*log n≤p*D→
   pr K p (fun Q=>¬ϯ M tiles A Q s (c*(p*D)/2))≤
    ((n:ℝ)^q)⁻¹ := by
 obtain ⟨l,_,_,lp,_,_,_,ls,lim,_⟩ := dr k t cp
 filter_upwards [ds ht tp M lp (half_pos lp)] with h light
 intro ρ rp q
 obtain ⟨s,sb⟩ := exists_nat_gt (((t:ℝ)+q)*64/(c*ρ))
 have sm := (div_lt_iff₀ (mul_pos cp rp)).mp sb
 obtain ⟨L,hL⟩ := eventually_atTop.1 (h9 cp lp)
 have high:Tendsto (fun n:ℕ=>ρ*log n) atTop atTop :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop rp
 refine ⟨s,?_⟩
 filter_upwards [eventually_ge_atTop 1,high.eventually (eventually_ge_atTop L)] with n hn big
 intro tiles A K D p sep sh sub cover size det hp hp' mass
 obtain ⟨lb,bq⟩ := hL _ (big.trans mass)
 let z := c*(p*D)/64
 have pay:l/2+2*(exp (-z)*p)*delta t K≤l := by
  have b:2*(exp (-z)*p)*delta t K≤2*exp (-z)*(p*D) := by
   rw [show 2*(exp (-z)*p)*delta t K=2*exp (-z)*p*delta t K by ring,←mul_assoc]
   exact mul_le_mul_of_nonneg_left size (by positivity)
  change 2*exp (-z)*(p*D)≤_ at bq
  linarith
 have e:c*(p*D)/2=32*z := by unfold z;ring
 rw [e]
 have low (f) (m:f∈reps M k tiles A):64*z*wt f≤(Ś K f).card*p := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (det f m) hp)
  unfold z
  exact le_of_eq (by ring)
 apply (f4 sep sub cover hp hp' lp.le lb low (light tiles sh sep) pay lim s).trans
 have le:(A.card:ℝ)≤(n:ℝ)^t := by
  have h := card_le_univ A
  rw [aG,N] at h
  exact_mod_cast h.trans (Nat.choose_le_pow n t)
 have b1:(1:ℝ)≤b k t := by exact_mod_cast Nat.choose_pos ht.le
 have small:l/2≤1 := by nlinarith
 apply le_trans (mul_le_mul_of_nonneg_left
  ((mul_le_of_le_one_right (Nat.cast_nonneg _:(0:ℝ)≤A.card) small).trans le) (exp_pos _).le)
 apply b2 hn t q
 have ln := log_nonneg (Nat.one_le_cast.mpr hn:(1:ℝ)≤n)
 linarith [mul_le_mul_of_nonneg_right sm.le ln,
  mul_le_mul_of_nonneg_left mass (show 0≤c*s by positivity)]
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {K H:Ő n k} {X:Finset (Tag n t k M)} {γ p η:ℝ}
variable {Ŭ:Finset (Ő n t)}
structure ac (tiles Ŭ:Finset (Ő n t)) (A V:Ő n t):Prop where
 kept_sub:Ŭ⊆tiles
 sub:V⊆A
 inc:∀T∈Ŭ,T⊆V
 ar:∀T∈tiles,T∉Ŭ→Disjoint V T
omit [NeZero M] in
theorem iQ (s:W⊆V) (f:Word n t M):pair (Ŵ f V) W=pair f W :=
 sum_congr rfl fun e m=>by simp [Ŵ,s m]
theorem ac.restrict (a:ac tiles Ŭ A V) (mem:g∈ś M k tiles A):
 Ŵ g V∈ś M k Ŭ V := by
 obtain ⟨h,f⟩ := mem_filter.mp mem
 refine mem_filter.mpr ⟨ţ.mpr ⟨fun e out=>by simp [Ŵ,out],?_⟩,?_⟩
 ·intro W s q
  rw [iQ s]
  apply (ţ.mp h).2 _ (s.trans a.sub)
  intro T m
  by_cases i:T∈Ŭ
  ·exact q T i
  rw [disjoint_iff_inter_eq_empty.mp ((a.ar T m i).mono_left s)]
  intro j _ U
  simp [Ŷ]
 intro W s q
 rw [iQ s]
 exact f W (s.trans a.sub) q
theorem ac.extend (a:ac tiles Ŭ A V) (mem:f∈code M k Ŭ V):
 f∈code M k tiles A := by
 have h := ţ.mp mem
 refine ţ.mpr ⟨fun e out=>h.1 _ (fun m=>out (a.sub m)),?_⟩
 intro W _ q
 have z:pair f (W∩V)=0 := by
  apply h.2 _ inter_subset_right
  intro T m
  rw [inter_assoc,inter_eq_right.mpr (a.inc T m)]
  exact q _ (a.kept_sub m)
 rw [←z]
 exact (sum_subset inter_subset_left fun e m out=>h.1 _ (fun v=>out
  (mem_inter.mpr ⟨m,v⟩))).symm
theorem ac.rep (a:ac tiles Ŭ A V) (mem:f∈reps M k Ŭ V):
 f∈reps M k tiles A := by
 obtain ⟨h,c⟩ := mem_filter.mp mem
 refine mem_filter.mpr ⟨a.extend h,?_⟩
 intro g m
 apply le_trans (c _ (a.restrict m))
 have zero (e) (out:e∉V):(f+Ŵ g V) e=0 := by
  simp [Ŵ,out,(ţ.mp h).1 e out]
 have dis:Disjoint (supp (f+Ŵ g V)) (supp (g-Ŵ g V)) := by
  apply disjoint_left.mpr
  intro e x y
  by_cases b:e∈V
  ·exact mem_supp.mp y (by simp [Ŵ,b])
  exact mem_supp.mp x (zero _ b)
 have eq:(f+Ŵ g V)+(g-Ŵ g V)=f+g := by
  rw [add_assoc,add_comm (Ŵ g V),sub_add_cancel]
 rw [←eq,b7 dis]
 exact Nat.le_add_right _ _
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {K H:Ő n k} {X:Finset (Tag n t k M)} {γ p η:ℝ}
variable {P:Ő n t} {h:ℕ}
def cc (k:ℕ) (tiles:Finset (Ő n t)) (P:Ő n t) :=
 ∀T∈tiles,(T∩P).card≤ő.b k t
theorem l9 (ht:t≤k) (tp:1≤t) (sh:Shape h tiles)
 (large:2*ő.b k t*t*(k-t)≤h) (one:cc k tiles P) (a:f∈atoms M k tiles):
 wt f≤2*(supp f \ P).card := by
 obtain ⟨T,m,b⟩ := mem_biUnion.mp a
 have small := (card_le_card (inter_subset_inter (ba b)
  (Subset.refl P))).trans (one T m)
 obtain ⟨Y,e,rfl⟩ := sh T m
 have bp:0<ő.b k t := Nat.choose_pos ht
 have w := fo ht (show 1≤2*ő.b k t*t from Nat.mul_pos (Nat.mul_pos (by decide) bp) tp) (large.trans_eq e.symm) b
 have g := (Nat.le_of_mul_le_mul_left
  ((Nat.mul_comm (2*ő.b k t) t).symm.le.trans w) (show 0<t from tp))
 have eq := card_sdiff_add_card_inter (supp f) P
 unfold wt at*
 omega
theorem mH (ht:t≤k) (tp:1≤t) (sh:Shape h tiles)
 (large:2*ő.b k t*t*(k-t)≤h) (one:cc k tiles P)
 (sep:Ŕ tiles) (sub:∀T∈tiles,T⊆A)
 (cover:∀e∈A,∃T∈tiles,e∈T) (m:f∈reps M k tiles A):
 wt f≤2*(supp f \ P).card := by
 obtain ⟨U,a,rfl⟩ := a1 sep (∅ :Ő n k) m
 have eq:supp (total U) \ P=U.biUnion fun g=>supp g \ P := by
  rw [ϗ a]
  ext x
  simp only [mem_sdiff,mem_biUnion]
  exact ⟨fun ⟨⟨g,m,u⟩,v⟩=>⟨g,m,u,v⟩,fun ⟨g,m,u,v⟩=>⟨⟨g,m,u⟩,v⟩⟩
 have dj:Set.PairwiseDisjoint (↑U:Set (Word n t M)) (fun g=>supp g \ P) := by
  intro f u g v ne
  exact ((Ϻ.mp a).2 f u g v ne).1.mono sdiff_subset sdiff_subset
 rw [eq,card_biUnion dj,ϡ a,mul_sum]
 exact sum_le_sum fun g b=>l9 ht tp sh large one
  (is_atom sep sub cover (Ϣ a b).1 (Ϣ a b).2)
variable {e:Œ n t} {T:Œ n k} {L:ℕ}
def a0 (K:Ő n k) (W:Ő n t) (e:Œ n t) :=
 (Ŗ.star K e).filter fun T=>∀g∈W,g≠e→¬g.val⊆T.val
theorem gg (co:Ŗ.ϻ L t K) (W:Ő n t) (e:Œ n t):
 degree K e.val≤(a0 K W e).card+W.card*L := by
 have a:Ŗ.star K e⊆a0 K W e∪(W.erase e).biUnion (Ŗ.ϫ K e) := by
  intro T i
  apply mem_union.mpr
  by_cases good:∀g∈W,g≠e→¬g.val⊆T.val
  ·exact Or.inl (mem_filter.mpr ⟨i,good⟩)
  push Not at good
  obtain ⟨g,u,v,h⟩ := good
  exact Or.inr (mem_biUnion.mpr ⟨g,mem_erase.mpr ⟨v,u⟩,mem_filter.mpr ⟨i,h⟩⟩)
 apply ((card_le_card a).trans (card_union_le _ _)).trans
 apply Nat.add_le_add_left
 exact card_biUnion_le.trans ((sum_le_sum (s := W.erase e) (fun g i=>
  co e g (mem_erase.mp i).1.symm)).trans (by
   rw [sum_const,Nat.nsmul_eq_mul];exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))))
omit [NeZero M] in
theorem eG (m:e∈supp f) (i:T∈a0 K (supp f) e):
 T∈Ś K f := by
 obtain ⟨a,h⟩ := mem_filter.mp i
 obtain ⟨u,v⟩ := mem_filter.mp a
 refine mem_filter.mpr ⟨u,?_⟩
 have hit:e∈covered t {T} := ũ.ř.mpr ⟨_,mem_singleton_self _,v⟩
 rw [pair,sum_eq_single_of_mem e hit]
 ·exact mem_supp.mp m
 intro g j ne
 obtain ⟨B,b,d⟩ := ũ.ř.mp j
 exact by_contra fun z=>h g (mem_supp.mpr z) ne ((mem_singleton.mp b)▸d)
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {K H:Ő n k} {X:Finset (Tag n t k M)} {γ p η:ℝ}
variable {P:Ő n t} {L s:ℕ}
omit [NeZero M] in
theorem f0 (co:Ŗ.ϻ L t Q) (short:wt f≤ s)
 (safe:wt f≤2*(supp f \ P).card) (gp:0≤γ)
 (deg:∀e∈supp f \ P,2*γ+s*L≤degree Q e.val):
 γ*wt f≤(Ś Q f).card := by
 have bound (e) (m:e∈supp f \ P):2*γ≤(a0 Q (supp f) e).card := by
  have c := (gg co (supp f) e).trans
   (Nat.add_le_add_left (Nat.mul_le_mul_right L short) _)
  have d:(degree Q e.val:ℝ)≤(a0 Q (supp f) e).card+(s:ℝ)*L := by exact_mod_cast c
  linarith [deg e m]
 have u:(supp f \ P).biUnion (a0 Q (supp f))⊆Ś Q f := by
  intro T m
  obtain ⟨e,u,j⟩ := mem_biUnion.mp m
  exact eG (mem_sdiff.mp u).1 j
 have d:Set.PairwiseDisjoint (↑(supp f \ P):Set (Œ n t)) (a0 Q (supp f)) := by
  intro e _ g m ne
  exact disjoint_left.mpr fun T i j=>(mem_filter.mp i).2 g (mem_sdiff.mp m).1 ne.symm
   (mem_filter.mp (mem_filter.mp j).1).2
 have le := card_le_card u
 rw [card_biUnion d] at le
 apply le_trans _ (Nat.cast_le.mpr le)
 rw [Nat.cast_sum]
 apply le_trans _ (sum_le_sum bound)
 rw [sum_const,nsmul_eq_mul,show ((supp f \ P).card:ℝ)*(2*γ)=
  γ*(2*(supp f \ P).card) by ring]
 exact mul_le_mul_of_nonneg_left (by exact_mod_cast safe) gp
omit [NeZero M] in
theorem fV (loss:∀e∈supp f,degree (K \ Q) e.val≤L):
 (Ś K f).card≤(Ś Q f).card+wt f*L := by
 have sub:Ś K f⊆Ś Q f∪(supp f).biUnion (Ŗ.star (K \ Q)) := by
  intro T m
  obtain ⟨u,v⟩ := mem_filter.mp m
  by_cases h:T∈Q
  ·exact mem_union_left _ (mem_filter.mpr ⟨h,v⟩)
  obtain ⟨e,j,b⟩ := not_disjoint_iff.mp
   (show ¬Disjoint (supp f) (covered t {T}) from fun d=>v (aa d))
  obtain ⟨B,i,x⟩ := ũ.ř.mp b
  exact mem_union_right _ (mem_biUnion.mpr ⟨e,j,mem_filter.mpr
   ⟨mem_sdiff.mpr ⟨u,h⟩,(mem_singleton.mp i)▸x⟩⟩)
 apply ((card_le_card sub).trans (card_union_le _ _)).trans
 apply Nat.add_le_add_left
 exact card_biUnion_le.trans ((sum_le_sum loss).trans_eq (by rw [sum_const,Nat.nsmul_eq_mul];rfl))
omit [NeZero M] in
theorem dc (loss:∀e∈supp f,degree (K \ Q) e.val≤L)
 (scale:γ+L≤c) (high:c*wt f≤(Ś K f).card):
 γ*wt f≤(Ś Q f).card := by
 have d:((Ś K f).card:ℝ)≤(Ś Q f).card+(wt f:ℝ)*L := by
  exact_mod_cast fV loss
 linarith [mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg (wt f):(0:ℝ)≤_)]
theorem gn (a:U∈Ŧ M tiles A K) (q:Q⊆K):
 (Ś Q (total U)).card=∑f∈U,(Ś Q f).card := by
 induction U using Finset.induction_on with
 | empty=>simp [Ś,pair]
 | @insert f U no ih=>
   have h := aR a no
   have d:Ż tiles Q (supp f) (supp (total U)) :=
    ⟨h.1,h.2.1,fun T m=>h.2.2 _ (q m)⟩
   rw [show total (insert f U)=f+total U from sum_insert no,
    eV d,sum_insert no,ih (ώ a (subset_insert _ _))]
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Ř ŕ
variable {A V W:Ő n t} {Q:Ő n k}
 {tiles:Finset (Ő n t)}
variable {f g u:Word n t M}
open ş
variable {U S:Finset (Word n t M)} {B C:Ő n t}
open Real
variable {r c l δ:ℝ}
variable {K H:Ő n k} {X:Finset (Tag n t k M)} {γ p η:ℝ}
variable {P:Ő n t} {L s h:ℕ} {Ŭ:Finset (Ő n t)}
theorem ek (ht:t≤k) (tp:1≤t) (sh:Shape h tiles)
 (large:2*b k t*t*(k-t)≤h) (one:cc k tiles P)
 (sep:Ŕ tiles) (sub:∀T∈tiles,T⊆A)
 (cover:∀e∈A,∃T∈tiles,e∈T)
 (keep:ac tiles Ŭ A V) (q:Q⊆K)
 (co:Ŗ.ϻ L t Q) (gp:0≤γ)
 (deg:∀e∈V \ P,2*γ+s*L≤degree Q e.val)
 (loss:∀e∈V,degree (K \ Q) e.val≤L)
 (scale:γ+L≤c) (high:ϯ M tiles A K s c):
 Ϯ M Ŭ V Q γ := by
 intro f a
 have inc := Ϙ a
 obtain ⟨U,m,rfl⟩ := a1 sep K (keep.rep a)
 rw [ϡ m,gn m q,Nat.cast_sum,Nat.cast_sum,mul_sum]
 apply sum_le_sum
 intro g i
 have b := (az m i).trans inc
 obtain ⟨z,link⟩ := Ϣ m i
 rcases le_total (wt g) s with small|big
 ·exact f0 co small (mH ht tp sh large one sep sub cover z) gp
   fun e j=>deg _ (sdiff_subset_sdiff b (Subset.refl P) j)
 exact dc (fun e j=>loss _ (b j)) scale (high _ z link big)
def trim (K:Ő n k) (V:Ő n t) :=
 K.filter fun T=>covered t {T}⊆V
theorem gU (K:Ő n k) (V:Ő n t):covered t (trim K V)⊆V := by
 intro e h
 obtain ⟨T,m,a⟩ := ũ.ř.mp h
 exact (mem_filter.mp m).2 (ũ.ř.mpr ⟨T,mem_singleton_self _,a⟩)
theorem gc (V:Ő n t) (co:Ŗ.ϻ L t K):
 Ŗ.ϻ L t (trim K V) := fun e f ne=>
 (card_le_card (filter_subset_filter _ (filter_subset_filter _ (filter_subset _ _)))).trans
   (co e f ne)
theorem l6 (K:Ő n k) (V:Ő n t) (e:Œ n t):
 degree K e.val=degree (trim K V) e.val+degree (K \ trim K V) e.val := by
 have h := cE (show Disjoint (trim K V) (K \ trim K V) from sdiff_disjoint.symm)
  e.val
 rwa [union_sdiff_of_subset (show trim K V⊆K from filter_subset _ _)] at h
theorem j0 (dis:Disjoint (covered t K) P) {d:ℝ} (dp:0≤d)
 (high:∀e∈V \ P,(degree K e.val:ℝ)≤d):
 (delta t (trim K V):ℝ)≤d := by
 rcases (univ:Ő n t).eq_empty_or_nonempty with no|ne
 ·simp [delta,no,dp]
 obtain ⟨e,_,eq⟩ := exists_mem_eq_sup _ ne (fun e=>degree (trim K V) e.val)
 rw [delta,eq]
 by_cases m:e∈covered t (trim K V)
 ·have inc:trim K V⊆K := filter_subset _ _
  have out := disjoint_left.mp dis (ũ.aK inc m)
  exact (Nat.cast_le.mpr (degree_mono inc e.val)).trans
   (high e (mem_sdiff.mpr ⟨gU _ _ m,out⟩))
 have z:degree (trim K V) e.val=0 := Nat.eq_zero_of_not_pos fun pos=>
  m (mem_filter.mpr ⟨mem_univ _,pos⟩)
 simpa [z]
end
end ő.œ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
theorem force {α:Type} [DecidableEq α] {S E:Finset α} (sub:S⊆E)
 (p:ℝ) (f:Finset α→Prop):
 pr E p (fun B=>S⊆B∧f B)=p^S.card*pr E p (fun B=>f (S∪B)) := by
 have e:pr E p (fun B=>S⊆B∧f B)=
  pr E p (fun B=>S⊆B∧f (S∪B)) := by
  refine ic fun B _=>and_congr_right fun s=>?_
  rw [union_eq_right.mpr s]
 rw [e,au E p (fun B=>S⊆B) (fun B=>f (S∪B)) ?_,
  ϊ.ce p sub]
 intro i _
 by_cases m:i∈S
 ·exact Or.inr fun B=>by rw [union_insert,insert_eq_of_mem (mem_union_left _ m)]
 exact Or.inl fun B=>⟨fun s j a=>(mem_insert.mp (s a)).resolve_left
  (fun eq=>m (eq▸a)),fun s=>s.trans (subset_insert _ _)⟩
def totalDegree (K:Ő n k) (W:Ő n t) (Q:Ő n k):ℝ :=
 ∑e∈W,((Ŗ.star K e∩Q).card:ℝ)
theorem fd (sub:Q⊆K) (W:Ő n t):
 totalDegree K W Q=∑e∈W,(degree Q e.val:ℝ) := by
 apply sum_congr rfl
 intro e _
 have eq:Ŗ.star K e∩Q=Ŗ.star Q e := by
  ext T
  simp only [Ŗ.star,mem_inter,mem_filter]
  exact ⟨fun a=>⟨a.2,a.1.2⟩,fun a=>⟨⟨sub a.1,a.2⟩,a.1⟩⟩
 rw [eq]
 rfl
theorem expected (K:Ő n k) (W:Ő n t) (p:ℝ):
 ž.mean K p (totalDegree K W)=∑e∈W,(degree K e.val:ℝ)*p := by
 unfold totalDegree
 rw [ž.bD]
 exact sum_congr rfl fun e _=>ϊ.average p (filter_subset _ _)
theorem cw {α:Type} [da:DecidableEq α] (S:Finset α):
 ž.ao S 1 (fun D=>((S∩D).card:ℝ)) := by
 rw [show da=(fun a b=>Classical.propDecidable (a=b)) from Subsingleton.elim _ _]
 exact ϊ.cw S
theorem ip (K:Ő n k) (W:Ő n t):
 ž.ao (d4 K W) (b k t) (totalDegree K W) := by
 intro T Q
 unfold totalDegree
 rw [←sum_sub_distrib]
 apply (abs_sum_le_sum_abs _ _).trans
 apply (sum_le_sum (s := W) fun e _=>
  cw (Ŗ.star K e) T Q).trans
 let U := W.filter fun e=>T∈Ŗ.star K e
 apply le_trans (b := (U.card:ℝ))
 ·have eq:(∑e∈W,if T∈Ŗ.star K e then (1:ℝ) else 0)=U.card := by
   rw [sum_boole]
  rw [←eq]
  apply sum_le_sum
  intro i _
  by_cases h:T∈Ŗ.star K i<;>simp [h]
 split
 ·have sub:U⊆covered t {T} := fun e h=>ũ.ř.mpr
   ⟨_,mem_singleton_self _,(mem_filter.mp (mem_filter.mp h).2).2⟩
  exact Nat.cast_le.mpr ((card_le_card sub).trans (aU _ _))
 next no=>
  have van:U= ∅ := by
   apply eq_empty_of_forall_notMem
   intro e m
   obtain ⟨i,j⟩ := mem_filter.mp m
   obtain ⟨z,w⟩ := mem_filter.mp j
   exact no (mem_filter.mpr ⟨z,not_disjoint_iff.mpr
    ⟨e,i,ũ.ř.mpr ⟨_,mem_singleton_self _,w⟩⟩⟩)
  simp [van]
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
theorem jG (H:Ő n k) (W:Ő n t):
 ∑e∈W,(degree H e.val:ℝ)≤H.card*b k t := by
 let z:Œ n 0 := ⟨∅,rfl⟩
 have eq:∑e:Œ n t,degree H e.val=H.card*b k t := by
  simpa [z,degree,b,L] using dN H z (Nat.zero_le t)
 rw [←Nat.cast_sum]
 exact_mod_cast (sum_le_sum_of_subset_of_nonneg (subset_univ W)
  (fun _ _ _=>Nat.zero_le _)).trans_eq eq
theorem jo (h:H⊆K) (sub:Q⊆K) (W:Ő n t):
 |totalDegree K W (H∪Q)-totalDegree K W Q| ≤H.card*b k t := by
 rw [fd (union_subset h sub),fd sub,←sum_sub_distrib]
 apply (abs_sum_le_sum_abs _ _).trans
 apply le_trans _ (jG H W)
 apply sum_le_sum
 intro e _
 rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr
  (degree_mono (subset_union_right (s₁ := H) (s₂ := Q)) e.val)))]
 apply sub_le_iff_le_add.mpr
 unfold degree
 rw [filter_union]
 exact_mod_cast card_union_le _ _
def aD (K:Ő n k) (p:ℝ) (W:Ő n t) (d:ℝ) (Q:Ő n k) :=
 d*W.card≤ |totalDegree K W Q-ž.mean K p (totalDegree K W)|
theorem fg (hp:0≤p) (hp':p≤1)
 (h:H⊆K) (small:(H.card:ℝ)*b k t≤d*W.card)
 (ap:0≤a) (scale:a*b k t≤1):
 pr K p (fun Q=>H⊆Q∧aD K p W (2*d) Q)≤
  p^H.card*(2*exp ((d4 K W).card*(p*(a*b k t)^2)-a*(d*W.card))) := by
 rw [force h]
 apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
 have z := ž.lr hp hp' (filter_subset _ K) (ip K W) ap scale (d*W.card)
 apply le_trans _ z
 apply Ź hp hp'
 intro Q s m
 have b := abs_sub_le (totalDegree K W (H∪Q)) (totalDegree K W Q)
  (ž.mean K p (totalDegree K W))
 unfold aD at m
 linarith [jo h s W]
theorem gB (hp:0≤p) (hp':p≤1) (h:H⊆K)
 (size:H.card≤W.card) (budget:(delta t K:ℝ)*p≤D)
 (large:(b k t:ℝ)≤c*D) (ap:0≤a) (scale:a*b k t≤1)
 (cheap:2*(a*b k t)^2≤a*c):
 pr K p (fun Q=>H⊆Q∧aD K p W (2*(c*D)) Q)≤
  p^H.card*(2*exp (-(a*c/2*D*W.card))) := by
 have small:(H.card:ℝ)*b k t≤c*D*W.card :=
  (mul_comm _ _).le.trans (mul_le_mul large (Nat.cast_le.mpr size) (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans large))
 apply (fg hp hp' h small ap scale).trans
 apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
 apply mul_le_mul_of_nonneg_left _ (by norm_num)
 rw [exp_le_exp]
 have dp := (mul_nonneg (Nat.cast_nonneg _) hp).trans budget
 have b:((d4 K W).card:ℝ)*p≤W.card*D := by
  calc
   _≤(W.card:ℝ)*delta t K*p := mul_le_mul_of_nonneg_right
    (by exact_mod_cast c4 K W) hp
   _≤_ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg _)
 linarith [mul_le_mul_of_nonneg_right b (sq_nonneg (a*↑(ő.b k t))),
  mul_le_mul_of_nonneg_right cheap (mul_nonneg dp (Nat.cast_nonneg W.card:(0:ℝ)≤_))]
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
def Ϟ (t:ℕ) (K:Ő n k) (p d:ℝ) (Q:Ő n k) :=
 (univ:Ő n t).filter fun e=>d≤ |(degree Q e.val:ℝ)-degree K e.val*p|
def side (K:Ő n k) (p d:ℝ) (Q:Ő n k) (W:Ő n t) :=
 (∀e∈W,d≤(degree Q e.val:ℝ)-degree K e.val*p)∨
 (∀e∈W,d≤ -((degree Q e.val:ℝ)-degree K e.val*p))
theorem lZ (h:side K p d Q W) (s:V⊆W):side K p d Q V :=
 h.imp (fun g e m=>g e (s m)) (fun g e m=>g e (s m))
theorem gb (h:side K p d Q W) (s:Q⊆K):aD K p W d Q := by
 unfold aD
 rw [fd s,expected,←sum_sub_distrib]
 rcases h with h|h
 ·apply le_trans _ (le_abs_self _)
  simpa only [sum_const,nsmul_eq_mul,mul_comm d] using! sum_le_sum h
 apply le_trans _ (neg_le_abs _)
 simpa only [sum_const,nsmul_eq_mul,mul_comm d,sum_neg_distrib] using! sum_le_sum h
theorem gE (A:Ő n t) (K:Ő n k) (p d:ℝ) (Q:Ő n k):
 ∃W⊆A,(A∩Ϟ t K p d Q).card≤2*W.card∧side K p d Q W := by
 let B := A.filter fun e=>d≤(degree Q e.val:ℝ)-degree K e.val*p
 let C := A.filter fun e=>d≤ -((degree Q e.val:ℝ)-degree K e.val*p)
 have hit:A∩Ϟ t K p d Q⊆B∪C := by
  intro e m
  obtain ⟨x,y⟩ := mem_inter.mp m
  exact mem_union.mpr ((le_abs.mp (mem_filter.mp y).2).imp
   (fun h=>mem_filter.mpr ⟨x,h⟩) (fun h=>mem_filter.mpr ⟨x,by linarith⟩))
 have c := (card_le_card hit).trans (card_union_le _ _)
 rcases le_total B.card C.card with b|b
 ·exact ⟨C,filter_subset _ _,by omega,Or.inr fun e m=>(mem_filter.mp m).2⟩
 exact ⟨B,filter_subset _ _,by omega,Or.inl fun e m=>(mem_filter.mp m).2⟩
theorem kh (hp:0≤p) (hp':p≤1) (h:H⊆K) (budget:(delta t K:ℝ)*p≤D)
 (large:(b k t:ℝ)≤c*D) (ap:0≤a) (scale:a*b k t≤1)
 (cheap:2*(a*b k t)^2≤a*c) (A:Ő n t) (s:ℝ) (hs:(H.card:ℝ)≤ s):
 pr K p (fun Q=>H⊆Q∧∃W⊆A,s≤(W.card:ℝ)∧side K p (2*(c*D)) Q W)≤
  p^H.card*(2^A.card*(2*exp (-(a*c/2*D*s)))) := by
 let I := A.powerset.filter fun W=>s≤(W.card:ℝ)
 let P (W:Ő n t) (Q:Ő n k) := H⊆Q∧aD K p W (2*(c*D)) Q
 have bd (W) (m:W∈I):pr K p (P W)≤p^H.card*(2*exp (-(a*c/2*D*s))) := by
  have sw := (mem_filter.mp m).2
  apply (gB hp hp' h (Nat.cast_le.mp (hs.trans sw)) budget large ap scale cheap).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp,neg_le_neg_iff]
  have pos:0≤a*c/2*D := by
   rw [show a*c/2*D=a*(c*D)/2 by ring]
   exact div_nonneg (mul_nonneg ap ((Nat.cast_nonneg _).trans large)) (by norm_num)
  exact mul_le_mul_of_nonneg_left sw pos
 apply (Ϲ hp hp' I P ?_).trans
 ·apply (sum_le_sum bd).trans
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have z:I.card≤2^A.card := (card_le_card (filter_subset _ _)).trans_eq (card_powerset A)
  exact_mod_cast z
 rintro Q q ⟨inc,W,w,sb,j⟩
 exact ⟨W,mem_filter.mpr ⟨mem_powerset.mpr w,sb⟩,inc,gb j q⟩
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
def ag (tiles:Finset (Ő n t)) (Q:Ő n k) :=
 expand tiles (covered t Q)
theorem k3 (tiles:Finset (Ő n t)) (inc:H⊆Q):
 ag tiles H⊆ag tiles Q := by
 have a:covered t H⊆covered t Q := ũ.aK inc
 exact union_subset_union a (biUnion_subset_biUnion_of_subset_left _ fun T m=>
  mem_filter.mpr ⟨(mem_filter.mp m).1,fun d=>(mem_filter.mp m).2 (d.mono_left a)⟩)
theorem mc (m:e∈ag tiles Q):
 ∃T∈Q,e∈ag tiles {T} := by
 rcases mem_union.mp m with a|a
 ·obtain ⟨T,m,s⟩ := ũ.ř.mp a
  exact ⟨T,m,mem_union_left _ (ũ.ř.mpr ⟨_,mem_singleton_self _,s⟩)⟩
 obtain ⟨C,j,u⟩ := mem_biUnion.mp a
 obtain ⟨i,o⟩ := mem_filter.mp j
 obtain ⟨x,v,b⟩ := not_disjoint_iff.mp o
 obtain ⟨T,m,s⟩ := ũ.ř.mp v
 exact ⟨T,m,mem_union_right _ (mem_biUnion.mpr
  ⟨C,mem_filter.mpr ⟨i,not_disjoint_iff.mpr
    ⟨x,ũ.ř.mpr ⟨_,mem_singleton_self _,s⟩,b⟩⟩,u⟩)⟩
theorem ho (sub:W⊆ag tiles Q):
 ∃H⊆Q,H.card≤W.card∧W⊆ag tiles H := by
 choose T good hit using fun x: ↥W=>mc (sub x.property)
 refine ⟨univ.image T,?_,?_,?_⟩
 ·intro B m
  obtain ⟨x,_,rfl⟩ := mem_image.mp m
  exact good x
 ·simpa using card_image_le (f := T) (s := univ)
 intro e h
 let x: ↥W := ⟨e,h⟩
 exact k3 tiles (singleton_subset_iff.mpr (mem_image_of_mem T (mem_univ x))) (hit x)
def localized (tiles:Finset (Ő n t)) (K:Ő n k) (p d:ℝ)
    (m:ℕ) (H Q:Ő n k) :=
 H⊆Q∧∃W⊆ag tiles H,(m:ℝ)≤W.card∧side K p d Q W
theorem i6 (tiles:Finset (Ő n t)) (K Q:Ő n k) (p d:ℝ)
 (e:Œ n t) (sub:Q⊆K)
 (wide:2*m≤(ag tiles (Ŗ.star Q e)∩Ϟ t K p d Q).card):
 ∃j∈range (m+1),∃H∈(Ŗ.star K e).powersetCard j,
  localized tiles K p d m H Q := by
 obtain ⟨W,s,c,sign⟩ := gE (ag tiles (Ŗ.star Q e)) K p d Q
 obtain ⟨V,v,g⟩ := exists_subset_card_eq (show m≤W.card by omega)
 obtain ⟨H,u,l,h⟩ := ho (v.trans s)
 refine ⟨H.card,mem_range.mpr (by omega),H,
  mem_powersetCard.mpr ⟨u.trans (filter_subset_filter _ sub),rfl⟩,
  u.trans (filter_subset _ _),V,h,?_,lZ sign v⟩
 exact_mod_cast g.ge
theorem kK (sep:Ŕ tiles) (sh:Shape h tiles) (z:H.card≤ m):
 (ag tiles H).card≤(1+h^t)*(m*b k t) :=
 (Ϥ sep (fun _ v=>ϓ sh v) _).trans
   (Nat.mul_le_mul_left _ ((Ŗ.fw H).trans (Nat.mul_le_mul_right _ z)))
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
theorem b3 {α ι:Type} {E:Finset α} {f:Finset α→Prop}
 (hp:0≤p) (hp':p≤1) (I:Finset ι) (g:ι→Finset α→Prop)
 (cover:∀Q⊆E,f Q→∃i∈I,g i Q)
 (each:∀i∈I,pr E p (g i)≤d):
 pr E p f≤I.card*d := by
 apply (Ϲ hp hp' I g cover).trans
 exact (sum_le_sum each).trans_eq (by rw [sum_const,nsmul_eq_mul])
theorem aL {j:ℕ} {f:Ő n k→Prop}
 (hp:0≤p) (hp':p≤1) (g:Œ n j→Ő n k→Prop)
 (cover:∀Q⊆K,f Q→∃e,g e Q)
 (each:∀e,pr K p (g e)≤d) (dp:0≤d):
 pr K p f≤(n:ℝ)^j*d := by
 apply (b3 hp hp' univ g (fun Q s b=>by simpa using cover Q s b)
  (fun e _=>each e)).trans
 apply mul_le_mul_of_nonneg_right _ dp
 rw [card_univ,aG,N]
 exact_mod_cast Nat.choose_le_pow n j
def Ş (k t h m:ℕ) (u D:ℝ) :=
 (m+1:ℝ)*((D^m)*(2^((1+h^t)*(m*b k t))*(2*exp (-(u*D*m)))))
theorem kY (sep:Ŕ tiles) (sh:Shape h tiles)
 (hp:0≤p) (hp':p≤1) (budget:(delta t K:ℝ)*p≤D)
 (large:(b k t:ℝ)≤c*D) (ap:0≤a) (scale:a*b k t≤1)
 (cheap:2*(a*b k t)^2≤a*c) (dp:1≤D) (m:ℕ) (e:Œ n t):
 pr K p (fun Q=>2*m≤(ag tiles (Ŗ.star Q e)∩Ϟ t K p (2*(c*D)) Q).card)≤
  Ş k t h m (a*c/2) D := by
 let F := localized tiles K p (2*(c*D)) m
 let Š := 2^((1+h^t)*(m*b k t))*(2*exp (-(a*c/2*D*m)))
 have pos:0≤Š := by unfold Š;positivity
 let E := Ŗ.star K e
 have bd (j:ℕ) (mj:j∈range (m+1)):
  pr K p (fun Q=>∃H∈E.powersetCard j,F H Q)≤D^m*Š := by
  have le:j≤ m := Nat.le_of_lt_succ (mem_range.mp mj)
  have one (H) (z:H∈E.powersetCard j):pr K p (F H)≤p^j*Š := by
   obtain ⟨i,cj⟩ := mem_powersetCard.mp z
   have hle := cj.le.trans le
   have z := kh hp hp' (i.trans (filter_subset _ _)) budget large ap scale cheap
    (ag tiles H) m (Nat.cast_le.mpr hle)
   apply z.trans
   rw [cj]
   unfold Š
   exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (kK sep sh hle)) (by positivity)) (pow_nonneg hp _)
  have s:(E.card:ℝ)*p≤D := (mul_le_mul_of_nonneg_right
   (Nat.cast_le.mpr (Ť K e)) hp).trans budget
  apply (b3 hp hp' (E.powersetCard j) F (fun _ _ b=>b) one).trans
  rw [←mul_assoc,card_powersetCard]
  apply mul_le_mul_of_nonneg_right _ pos
  calc
   _≤(E.card:ℝ)^j*p^j := mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.choose_le_pow E.card j) (pow_nonneg hp _)
   _≤D^m := by
    rw [←mul_pow]
    exact (pow_le_pow_left₀ (by positivity) s j).trans (pow_le_pow_right₀ dp le)
 apply (b3 hp hp' (range (m+1))
  (fun j Q=>∃H∈E.powersetCard j,F H Q)
  (fun Q=>i6 tiles K Q p (2*(c*D)) e) bd).trans_eq
 rw [card_range,Nat.cast_add,Nat.cast_one]
 rfl
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
theorem eF (m:ℕ) (C:ℝ) (up:0<u):
 ∀ᶠ D:ℝ in atTop,C*D^m*exp (-(u*D))≤1 := by
 have s := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
  (tendsto_id.const_mul_atTop up)).const_mul (C*(u⁻¹)^m)
 rw [mul_zero] at s
 filter_upwards [s.eventually (ge_mem_nhds zero_lt_one)] with D le
 apply le_trans _ le
 simp only [Function.comp_apply,id_eq]
 rw [mul_pow,inv_pow]
 exact le_of_eq (by field_simp)
theorem j2 (k t h m:ℕ) (up:0<u) (mp:1≤ m):
 ∀ᶠ D:ℝ in atTop,Ş k t h m u D≤exp (-(u*D*m/2)) := by
 let C := ((m:ℝ)+1)*2^((1+h^t)*(m*b k t))*2
 have pos:0<u*m/2 := by positivity
 filter_upwards [eF m C pos] with D z
 have eq:Ş k t h m u D=
  (C*D^m*exp (-(u*m/2*D)))*exp (-(u*D*m/2)) := by
  unfold Ş C
  rw [mul_assoc _ (exp _) (exp _),←exp_add,
   show -(u*m/2*D)+ -(u*D*m/2)= -(u*D*m) by ring]
  ring
 rw [eq]
 exact mul_le_of_le_one_left (exp_pos _).le z
theorem jD (k t h q:ℕ) (up:0<u) (rp:0<ρ):
 ∃m:ℕ,1≤ m∧ ∀ᶠ n:ℕ in atTop,∀D:ℝ,ρ*log n≤D→
  (n:ℝ)^t*Ş k t h m u D≤((n:ℝ)^q)⁻¹ := by
 obtain ⟨m,z⟩ := exists_nat_gt (2*((t:ℝ)+q)/(u*ρ))
 have mp:1≤ m := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) z)
 have s := (div_lt_iff₀ (by positivity)).mp z
 obtain ⟨L,b⟩ := eventually_atTop.mp (j2 k t h m up mp)
 have grow:Tendsto (fun n:ℕ=>ρ*log n) atTop atTop :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop rp
 refine ⟨m,mp,?_⟩
 filter_upwards [eventually_ge_atTop 1,grow.eventually (eventually_ge_atTop L)] with n pn h
 intro D d
 rw [mul_comm]
 apply (mul_le_mul_of_nonneg_right (b D (h.trans d)) (by positivity:0≤(n:ℝ)^t)).trans
 apply b2 pn t q
 have ln := log_nonneg (Nat.one_le_cast.mpr pn:(1:ℝ)≤n)
 linarith [mul_le_mul_of_nonneg_right s.le ln,
  mul_le_mul_of_nonneg_left d (show 0≤u*m by positivity)]
def e6 (tiles:Finset (Ő n t)) (K:Ő n k) (p d:ℝ)
    (m:ℕ) (Q:Ő n k) :=
 ∀e:Œ n t,(ag tiles (Ŗ.star Q e)∩Ϟ t K p d Q).card<2*m
theorem lW (k t h q:ℕ) (rp:0<ρ) (cp:0<c) (ap:0<a)
 (scale:a*b k t≤1) (cheap:2*(a*b k t)^2≤a*c):
 ∃m:ℕ,1≤ m∧ ∀ᶠ n:ℕ in atTop,
  ∀(tiles:Finset (Ő n t)) (K:Ő n k) (p D:ℝ),
  Ŕ tiles→Shape h tiles→0≤p→p≤1→
  (delta t K:ℝ)*p≤D→ρ*log n≤D→1≤D→(b k t:ℝ)≤c*D→
  pr K p (fun Q=>¬e6 tiles K p (2*(c*D)) m Q)≤((n:ℝ)^q)⁻¹ := by
 obtain ⟨m,mp,ev⟩ := jD k t h q (by positivity:0<a*c/2) rp
 refine ⟨m,mp,?_⟩
 filter_upwards [ev] with n best
 intro tiles K p D sep sh hp hp' budget high dp large
 apply le_trans _ (best D high)
 apply aL hp hp'
  (fun e Q=>2*m≤(ag tiles (Ŗ.star Q e)∩Ϟ t K p (2*(c*D)) Q).card)
  _ (kY sep sh hp hp' budget large ap.le scale cheap dp m)
 ·unfold Ş
  have:0<D := by linarith
  positivity
 intro Q _ no
 unfold e6 at no
 simpa using no
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
def Ŭ (tiles:Finset (Ő n t)) (B:Ő n t) :=
 tiles.filter fun T=>Disjoint B T
variable {B C:Ő n t}
theorem m6 (sep:Ŕ tiles) (sub:∀T∈tiles,T⊆A) (B:Ő n t):
 ac tiles (Ŭ tiles B) A (A \ expand tiles B) := by
 refine ⟨filter_subset _ _,sdiff_subset,?_,?_⟩
 ·intro T z
  obtain ⟨m,d⟩ := mem_filter.mp z
  have no:Disjoint T (expand tiles B) := ai.mpr
   ⟨d.symm,fun U u=>or_iff_not_imp_right.mpr fun hit=>
    sep _ m _ u (fun eq=>hit (eq▸d))⟩
  exact fun e j=>mem_sdiff.mpr ⟨sub T m j,disjoint_left.mp no j⟩
 intro T m out
 have h:T⊆expand tiles B := fun e j=>mem_union_right _
  (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨m,fun d=>out (mem_filter.mpr ⟨m,d⟩)⟩,j⟩)
 exact sdiff_disjoint.mono_right h
theorem k6 (cover:∀e∈A,∃T∈tiles,e∈T) (B:Ő n t):
 ∀e∈A \ expand tiles B,∃T∈Ŭ tiles B,e∈T := by
 intro e z
 obtain ⟨m,no⟩ := mem_sdiff.mp z
 obtain ⟨T,i,j⟩ := cover e m
 exact ⟨T,mem_filter.mpr ⟨i,by_contra fun d=>no (mem_union_right _
  (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨i,d⟩,j⟩))⟩,j⟩
theorem exchange (m:e∈C) (z:e∈expand tiles B):
 e∈expand tiles (expand tiles C∩B) := by
 rcases mem_union.mp z with j|j
 ·exact mem_union_left _ (mem_inter.mpr ⟨mem_union_left _ m,j⟩)
 obtain ⟨T,k,x⟩ := mem_biUnion.mp j
 obtain ⟨i,d⟩ := mem_filter.mp k
 obtain ⟨f,a,b⟩ := not_disjoint_iff.mp d
 have h:f∈expand tiles C := mem_union_right _ (mem_biUnion.mpr
  ⟨T,mem_filter.mpr ⟨i,not_disjoint_iff.mpr ⟨e,m,x⟩⟩,b⟩)
 exact mem_union_right _ (mem_biUnion.mpr ⟨T,mem_filter.mpr
  ⟨i,not_disjoint_iff.mpr ⟨f,mem_inter.mpr ⟨h,a⟩,b⟩⟩,x⟩)
theorem iZ (sep:Ŕ tiles) (sh:Shape h tiles)
 (inside:covered t Q⊆A) (co:Ŗ.ϻ L t Q)
 (size:(ag tiles (Ŗ.star Q e)∩B).card≤ m)
 (live:e∈A \ expand tiles B):
 degree (Q \ trim Q (A \ expand tiles B)) e.val≤(1+h^t)*m*L := by
 let W := expand tiles (ag tiles (Ŗ.star Q e)∩B)
 have inc:Ŗ.star (Q \ trim Q (A \ expand tiles B)) e⊆
  (W.erase e).biUnion (Ŗ.ϫ Q e) := by
  intro T z
  obtain ⟨u,s⟩ := mem_filter.mp z
  obtain ⟨a,b⟩ := mem_sdiff.mp u
  have no:¬covered t {T}⊆A \ expand tiles B := fun g=>b (mem_filter.mpr ⟨a,g⟩)
  obtain ⟨x,j,out⟩ := not_subset.mp no
  have ax := inside (ũ.aK (singleton_subset_iff.mpr a) j)
  have hit := ũ.aK (singleton_subset_iff.mpr
   (show T∈Ŗ.star Q e from mem_filter.mpr ⟨a,s⟩)) j
  have wx:x∈W := exchange hit (by_contra fun h=>out (mem_sdiff.mpr ⟨ax,h⟩))
  obtain ⟨S,mS,r⟩ := ũ.ř.mp j
  exact mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨fun eq=>out (eq.symm▸live),wx⟩,
   mem_filter.mpr ⟨mem_filter.mpr ⟨a,s⟩,(mem_singleton.mp mS)▸r⟩⟩
 have count:W.card≤(1+h^t)*m :=
  (Ϥ sep (fun _ z=>ϓ sh z) _).trans (Nat.mul_le_mul_left _ size)
 apply ((card_le_card inc).trans card_biUnion_le).trans
 apply (sum_le_sum (s := W.erase e) fun x z=>co e x (mem_erase.mp z).1.symm).trans
 rw [sum_const,Nat.nsmul_eq_mul]
 exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans count)
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
theorem kR (sep:Ŕ tiles) (sh:Shape h tiles)
 (W B:Ő n t):
 (W∩expand tiles B).card≤(1+h^t)*(expand tiles W∩B).card := by
 apply le_trans _ (Ϥ sep (fun _ z=>ϓ sh z) (expand tiles W∩B))
 exact card_le_card fun e m=>exchange (mem_inter.mp m).1 (mem_inter.mp m).2
theorem g6 (tp:1≤t) (e:Œ n (t-1)):
 ((univ:Ő n t).filter fun f=>e.val⊆f.val).card≤n := by
 change degree _ _≤_
 rw [an e (by omega),show t-(t-1)=1 by omega,Nat.choose_one_right]
 omega
theorem gw (sep:Ŕ tiles) (sh:Shape h tiles)
 (W:Ő n t) (size:W.card≤n) (r:ℝ) (rp:0≤r)
 (hp:0≤p) (hp':p≤1) (budget:(delta t K:ℝ)*p≤D)
 (large:(b k t:ℝ)≤c*D) (ap:0≤a) (scale:a*b k t≤1)
 (cheap:2*(a*b k t)^2≤a*c) (pn:1≤n)
 (Š:((1+h^t:ℕ):ℝ)+2≤a*c/2*D*r):
 pr K p (fun Q=>2*((1+h^t:ℕ):ℝ)*r*n≤(W∩expand tiles (Ϟ t K p (2*(c*D)) Q)).card)≤
  exp (-(n:ℝ)) := by
 let x := (1+h^t:ℕ)
 have xp:(0:ℝ)<x := by unfold x;positivity
 have b0 := kh hp hp' (empty_subset K) budget large ap scale cheap
  (expand tiles W) (r*n) (by simp;positivity)
 apply le_trans (Ź hp hp' ?_:_≤_) (b0.trans ?_)
 ·intro Q _ m
  obtain ⟨U,s,z,sig⟩ := gE (expand tiles W) K p (2*(c*D)) Q
  refine ⟨empty_subset _,U,s,?_,sig⟩
  let B := Ϟ t K p (2*(c*D)) Q
  have le:((W∩expand tiles B).card:ℝ)≤x*(2*U.card:ℝ) := by
   exact_mod_cast (kR sep sh W B).trans (Nat.mul_le_mul_left x z)
  apply (mul_le_mul_iff_right₀ (show 0<2*(x:ℝ) by positivity)).mp
  change 2*(x:ℝ)*r*n≤((W∩expand tiles B).card:ℝ) at m
  linarith
 rw [card_empty,pow_zero,one_mul]
 have many := (Ϥ sep (fun _ z=>ϓ sh z) W).trans
  (Nat.mul_le_mul_left _ size)
 have e:(2:ℝ)^((expand tiles W).card)≤exp ((x:ℝ)*n) := by
  apply le_trans (pow_le_pow_right₀ (by norm_num) many)
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,x] using ũ.gV (x*n)
 have two:2≤exp 1 := by linarith [add_one_le_exp 1]
 apply (mul_le_mul e (mul_le_mul_of_nonneg_right two (exp_pos _).le)
  (by positivity) (exp_pos _).le).trans
 rw [←exp_add,←exp_add,exp_le_exp]
 have hn:(1:ℝ)≤n := by exact_mod_cast pn
 change (x:ℝ)+2≤_ at Š
 linarith [mul_le_mul_of_nonneg_right Š (Nat.cast_nonneg n:(0:ℝ)≤_)]
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
theorem ny (t q:ℕ):
 ∀ᶠ n:ℕ in atTop,(n:ℝ)^t*exp (-(n:ℝ))≤((n:ℝ)^q)⁻¹ := by
 have l:Tendsto (fun x:ℝ=>log x/x) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
 have z := (l.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((t:ℝ)+q)
 rw [mul_zero] at z
 filter_upwards [eventually_ge_atTop 1,z.eventually (ge_mem_nhds zero_lt_one)] with n hn e
 rw [mul_comm]
 apply b2 hn
 change ((t:ℝ)+q)*(log n/n)≤1 at e
 rw [←mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hn:(0:ℝ)<n),one_mul] at e
 exact e
theorem d6 (rp:0<ρ) (ap:0<a) (C:ℝ):
 ∀ᶠ n:ℕ in atTop,∀D:ℝ,ρ*log n≤D→C≤a*D := by
 have s:Tendsto (fun n:ℕ=>a*(ρ*log n)) atTop atTop :=
  ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop rp).const_mul_atTop ap
 filter_upwards [s.eventually (eventually_ge_atTop C)] with n e
 exact fun D h=>e.trans (mul_le_mul_of_nonneg_left h ap.le)
theorem lA (k t h q:ℕ) (tp:1≤t) (rp:0<ρ) (cp:0<c) (ap:0<a)
 (scale:a*b k t≤1) (cheap:2*(a*b k t)^2≤a*c) {ξ:ℝ} (xp:0<ξ):
 ∀ᶠ n:ℕ in atTop,∀(tiles:Finset (Ő n t)) (K:Ő n k) (p D:ℝ),
  Ŕ tiles→Shape h tiles→0≤p→p≤1→
  (delta t K:ℝ)*p≤D→ρ*log n≤D→
  pr K p (fun Q=>ξ*n<(delta (t-1) (expand tiles (Ϟ t K p (2*(c*D)) Q)):ℝ))≤
   ((n:ℝ)^q)⁻¹ := by
 let r := ξ/(2*((1+h^t:ℕ):ℝ))
 have pos:0<r := by unfold r;positivity
 have eq:2*((1+h^t:ℕ):ℝ)*r=ξ := mul_div_cancel₀ _ (by positivity)
 filter_upwards [d6 rp (show 0<a*c/2*r by positivity) (((1+h^t:ℕ):ℝ)+2),
  d6 rp cp (b k t),ny (t-1) q,eventually_ge_atTop 1] with n pre large ex pn
 intro tiles K p D sep sh hp hp' budget high
 let W (e:Œ n (t-1)) := (univ:Ő n t).filter fun f=>e.val⊆f.val
 have Š:((1+h^t:ℕ):ℝ)+2≤a*c/2*D*r := by linarith [pre D high]
 apply le_trans _ ex
 apply aL hp hp'
  (fun e Q=>2*((1+h^t:ℕ):ℝ)*r*n≤(W e∩expand tiles (Ϟ t K p (2*(c*D)) Q)).card)
  _ (fun e=>gw sep sh _ (g6 tp e) r pos.le hp hp'
    budget (large _ high) ap.le scale cheap pn Š) (exp_pos _).le
 intro Q _ wide
 let R := expand tiles (Ϟ t K p (2*(c*D)) Q)
 rcases (univ:Ő n (t-1)).eq_empty_or_nonempty with no|ne
 ·change ξ*n<(delta (t-1) R:ℝ) at wide
  simp [delta,no] at wide
  exact False.elim (not_lt.mpr (by positivity) wide)
 obtain ⟨e,_,me⟩ := exists_mem_eq_sup _ ne (fun e=>degree R e.val)
 have id:W e∩R=R.filter (fun f=>e.val⊆f.val) := by
  ext x;simp [W,and_comm]
 refine ⟨e,?_⟩
 change ξ*n<(delta (t-1) R:ℝ) at wide
 rw [delta,me] at wide
 rw [eq]
 change ξ*n≤((W e∩R).card:ℝ)
 rw [id]
 exact wide.le
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
theorem ky (ht:t<k):
 ∀ᶠ n:ℕ in atTop,∀(K:Ő n k) (p:ℝ),
  0≤p→p*B n k t≤log n→∀e f:Œ n t,e≠f→
   ((Ŗ.ϫ K e f).card*p)^2*n≤1 := by
 have l:Tendsto (fun x:ℝ=>log x^2/x) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
 have z := (l.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
  ((2*(ő.d k t:ℝ))^2)
 rw [mul_zero] at z
 filter_upwards [eventually_ge_atTop (2*k),z.eventually (ge_mem_nhds zero_lt_one)] with n hn l
 intro K p hp size e f ne
 have pn:0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
 change (2*(ő.d k t:ℝ))^2*(log n^2/n)≤1 at l
 rw [←mul_div_assoc,div_le_iff₀ pn,one_mul,←mul_pow] at l
 have b:n*(Ŗ.ϫ K e f).card≤2*(B n k t*ő.d k t) := by
  have eq:(Ŗ.ϫ K e f).card=aX K e f := by
   simp only [Ŗ.ϫ,Ŗ.star,filter_filter,aX]
  rw [eq]
  apply (Nat.mul_le_mul_right _ (show n≤2*(n-t) by omega)).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (dW _ ne ht (by omega))
 have v:(n:ℝ)*(Ŗ.ϫ K e f).card≤2*(B n k t*(ő.d k t:ℝ)) := by
  exact_mod_cast b
 have s:(n:ℝ)*((Ŗ.ϫ K e f).card*p)≤2*ő.d k t*log n := by
  linarith [mul_le_mul_of_nonneg_right v hp,
   mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (ő.d k t):(0:ℝ)≤_)]
 apply (mul_le_mul_iff_right₀ pn).mp
 linarith [(pow_le_pow_left₀ (by positivity) s 2).trans l]
theorem kI (hp:0≤p) (hp':p≤1) (e f:Œ n t) (m:ℕ):
 pr K p (fun Q=>m<(Ŗ.ϫ Q e f).card)≤
  ((Ŗ.ϫ K e f).card*p)^m := by
 let R := Ŗ.ϫ K e f
 apply le_trans (b3 hp hp' (R.powersetCard m)
  (fun H Q=>H⊆Q) ?_ (d := p^m) ?_)
 ·rw [card_powersetCard,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow R.card m) (by positivity)
 ·intro Q h b
  obtain ⟨H,j,u⟩ := exists_subset_card_eq b.le
  exact ⟨H,mem_powersetCard.mpr
   ⟨j.trans (filter_subset_filter _ (filter_subset_filter _ h)),u⟩,
   j.trans ((filter_subset _ _).trans (filter_subset _ _))⟩
 intro H h
 obtain ⟨s,eq⟩ := mem_powersetCard.mp h
 rw [ϊ.ce p (s.trans ((filter_subset _ _).trans (filter_subset _ _))),eq]
theorem jM (ht:t<k) (q:ℕ):
 ∀ᶠ n:ℕ in atTop,∀(K:Ő n k) (p:ℝ),
  0≤p→p≤1→p*B n k t≤log n→
  pr K p (fun Q=>¬Ŗ.ϻ (2*(q+t+t)) t Q)≤((n:ℝ)^q)⁻¹ := by
 filter_upwards [ky ht,eventually_ge_atTop 1] with n small hn
 intro K p hp hp' size
 let m := q+t+t
 have pn:0<(n:ℝ) := Nat.cast_pos.mpr hn
 let F (e f:Œ n t) (Q:Ő n k) := e≠f∧2*m<(Ŗ.ϫ Q e f).card
 have Š (e f:Œ n t):pr K p (F e f)≤((n:ℝ)^m)⁻¹ := by
  by_cases ne:e=f
  ·simp [F,ne]
  apply (Ź hp hp' fun _ _ u=>u.2).trans
   ((kI hp hp' e f (2*m)).trans ?_)
  apply (mul_le_mul_iff_left₀ (pow_pos pn m)).mp
  rw [pow_mul,←mul_pow,inv_mul_cancel₀ (by positivity)]
  exact pow_le_one₀ (by positivity) (small K p hp size e f ne)
 have val:(n:ℝ)^t*(n^t*((n:ℝ)^m)⁻¹)=((n:ℝ)^q)⁻¹ := by
  unfold m
  rw [pow_add,pow_add]
  field_simp
 rw [←val]
 apply aL hp hp' (fun e Q=>∃f,F e f Q) _ _ (by positivity)
 ·intro Q _ h
  unfold Ŗ.ϻ at h
  push Not at h
  exact h
 intro e
 exact aL hp hp' (F e) (fun _ _ h=>h) (Š e) (by positivity)
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
variable {M s:ℕ} [NeZero M] {ξ:ℝ}
structure aJ (M:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (A P:Ő n t)
 (K:Ő n k) (c D:ℝ):Prop where
 inc:covered t K⊆A
 free:Disjoint (covered t K) P
 one:cc k tiles P
 upper:(delta t K:ℝ)≤D
 lower:∀e∈A \ P,c*D≤degree K e.val
 Ś:Ϯ M tiles A K (c*D)
def dg (M:ℕ) [NeZero M] (tiles:Finset (Ő n t)) (A:Ő n t)
    (K:Ő n k) (ξ r:ℝ) (Q:Ő n k) :=
 ∃V⊆A,∃S:Finset (Ő n t),ac tiles S A V∧
  (∀e∈V,∃T∈S,e∈T)∧(delta (t-1) (A \ V):ℝ)≤ξ*n∧
  ∃Y⊆K,Y⊆Q∧covered t Y⊆V∧
   ∃z:ℝ,1≤z∧(delta t Y:ℝ)≤z∧Ϯ M S V Y (r*z)
theorem iI (sub:Q⊆H) (h:dg M tiles A K ξ u Q):
 dg M tiles A K ξ u H := by
 obtain ⟨V,v,S,ret,cover,size,Y,y,q,r⟩ := h
 exact ⟨V,v,S,ret,cover,size,Y,y,q.trans sub,r⟩
theorem iV (dense:aJ M tiles A P K c D)
 (hp:0≤p) (cp:c≤1) (m:e∈A \ P)
 (good:e∉Ϟ t K p (2*(c/8*(p*D))) Q):
 3*(c*(p*D))/4≤degree Q e.val∧(degree Q e.val:ℝ)≤2*(p*D) := by
 let x := (degree Q e.val:ℝ)-degree K e.val*p
 have z: |x| <2*(c/8*(p*D)) := lt_of_not_ge fun a=>good (mem_filter.mpr ⟨mem_univ _,a⟩)
 obtain ⟨l,r⟩ := abs_lt.mp z
 unfold x at l r
 have u := (Nat.cast_le.mpr (Ť K e)).trans dense.upper
 have dp := (Nat.cast_nonneg _).trans dense.upper
 constructor
 ·linarith [mul_le_mul_of_nonneg_right (dense.lower _ m) hp]
 linarith [mul_le_mul_of_nonneg_right u hp,
  mul_le_mul_of_nonneg_right cp (mul_nonneg hp dp)]
theorem ly (ht:t≤k) (tp:1≤t)
 (sep:Ŕ tiles) (sh:Shape h tiles) (large:2*b k t*t*(k-t)≤h)
 (sub:∀T∈tiles,T⊆A) (cover:∀e∈A,∃T∈tiles,e∈T)
 (dense:aJ M tiles A P K c D) (hp:0≤p) (cp:0<c) (cs:c≤1)
 (scale:1≤p*D) (q:Q⊆K) (co:Ŗ.ϻ L t Q)
 (size:(delta (t-1) (expand tiles (Ϟ t K p (2*(c/8*(p*D))) Q)):ℝ)≤ξ*n)
 (few:e6 tiles K p (2*(c/8*(p*D))) m Q)
 (high:ϯ M tiles A Q s (c*(p*D)/2))
 (pay:8*((s:ℝ)+1)*(L+(1+(h:ℝ)^t)*(2*m)*L)≤c*(p*D)):
 dg M tiles A K ξ (c/16) Q := by
 let B := Ϟ t K p (2*(c/8*(p*D))) Q
 let V := A \ expand tiles B
 let N := L+(1+h^t)*(2*m)*L
 have keep := m6 sep sub B
 have v:A \ V⊆expand tiles B := fun _ z=>by_contra fun b=>
  (mem_sdiff.mp z).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp z).1,b⟩)
 have inc:trim Q V⊆Q := filter_subset _ _
 have dp:0<p*D := by linarith
 have bd (e) (i:e∈V \ P):3*(c*(p*D))/4≤degree Q e.val∧
  (degree Q e.val:ℝ)≤2*(p*D) := by
  obtain ⟨w,no⟩ := mem_sdiff.mp i
  exact iV dense hp cs (mem_sdiff.mpr ⟨(mem_sdiff.mp w).1,no⟩)
   (fun g=>(mem_sdiff.mp w).2 (mem_union_left _ g))
 have loss (e) (i:e∈V):degree (Q \ trim Q V) e.val≤N :=
  (iZ sep sh ((ũ.aK q).trans dense.inc) co (few e).le i).trans
    (Nat.le_add_left _ _)
 have z:8*((s:ℝ)+1)*N≤c*(p*D) := by unfold N;push_cast;exact pay
 refine ⟨V,keep.sub,Ŭ tiles B,keep,k6 cover B,?_,trim Q V,inc.trans q,inc,
  gU _ _,2*(p*D),by linarith,
  j0 (dense.free.mono_left (ũ.aK q)) (by positivity) (fun e i=>(bd e i).2),?_⟩
 ·apply le_trans _ size
  apply Nat.cast_le.mpr
  exact Finset.sup_le fun e _=>(degree_mono v e.val).trans (Ť _ _)
 have co':Ŗ.ϻ N t Q := fun e f ne=>(co e f ne).trans (Nat.le_add_right _ _)
 apply ek ht tp sh large dense.one sep sub cover keep inc
  (gc V co') (by positivity) _ loss _ high
 ·intro e i
  have x:(degree Q e.val:ℝ)≤degree (trim Q V) e.val+(N:ℝ) := by
   exact_mod_cast (l6 Q V e).le.trans (Nat.add_le_add_left (loss _ (mem_sdiff.mp i).1) _)
  linarith [(bd e i).1,mul_pos cp dp]
 nlinarith [mul_nonneg (Nat.cast_nonneg s:(0:ℝ)≤_) (Nat.cast_nonneg N:(0:ℝ)≤_)]
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
theorem dL {α:Type} {E:Finset α} (hp:0≤p) (hp':p≤1)
 {P S T:Finset α→Prop} (inc:∀X⊆E,P X→S X∨T X):
 pr E p P≤pr E p S+pr E p T := by
 rw [bT E p P S]
 exact add_le_add (Ź hp hp' fun _ _ m=>m.2)
  (Ź hp hp' fun X i m=>(inc X i m.1).resolve_left m.2)
theorem four {α:Type} {E:Finset α} (hp:0≤p) (hp':p≤1)
 {P S T R Z:Finset α→Prop} (hn:4≤n)
 (one:pr E p (fun X=>¬S X)≤((n:ℝ)^(q+1))⁻¹)
 (two:pr E p (fun X=>¬T X)≤((n:ℝ)^(q+1))⁻¹)
 (three:pr E p (fun X=>¬R X)≤((n:ℝ)^(q+1))⁻¹)
 (last:pr E p (fun X=>¬Z X)≤((n:ℝ)^(q+1))⁻¹)
 (ok:∀X⊆E,S X→T X→R X→Z X→P X):
 pr E p (fun X=>¬P X)≤((n:ℝ)^q)⁻¹ := by
 have pn:0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
 have lp:(4:ℝ)≤n := by exact_mod_cast hn
 have a:pr E p (fun X=>¬(S X∧T X))≤((n:ℝ)^(q+1))⁻¹ +((n:ℝ)^(q+1))⁻¹ :=
  (dL hp hp' (fun _ _ h=>or_iff_not_imp_left.mpr (fun a b=>
    h ⟨not_not.mp a,b⟩))).trans (add_le_add one two)
 have b:pr E p (fun X=>¬(R X∧Z X))≤((n:ℝ)^(q+1))⁻¹ +((n:ℝ)^(q+1))⁻¹ :=
  (dL hp hp' (fun _ _ h=>or_iff_not_imp_left.mpr (fun a b=>
    h ⟨not_not.mp a,b⟩))).trans (add_le_add three last)
 apply le_trans _ (show _≤((n:ℝ)^q)⁻¹ from (add_le_add a b).trans ?_)
 ·apply dL hp hp'
  exact fun X m h=>or_iff_not_imp_left.mpr fun l r=>
   h (ok X m (not_not.mp l).1 (not_not.mp l).2 r.1 r.2)
 have v := mul_le_mul_of_nonneg_right lp (show 0≤((n:ℝ)^(q+1))⁻¹ by positivity)
 have e:(n:ℝ)*((n:ℝ)^(q+1))⁻¹ =((n:ℝ)^q)⁻¹ := by rw [pow_succ];field_simp
 linarith
theorem kj (k t:ℕ) (cp:0<c):
 ∃a:ℝ,0<a∧a*b k t≤1∧2*(a*b k t)^2≤a*c := by
 let v:ℝ := b k t
 have vp:0≤v := Nat.cast_nonneg _
 obtain ⟨a,ap,h⟩ := exists_between (show (0:ℝ)< min (1/(v+1)) (c/(2*v^2+1)) by positivity)
 obtain ⟨l,r⟩ := lt_min_iff.mp h
 have z := (lt_div_iff₀ (by positivity)).mp l
 have w := (lt_div_iff₀ (by positivity)).mp r
 refine ⟨a,ap,?_,?_⟩
 ·change a*v≤1
  linarith
 change 2*(a*v)^2≤a*c
 nlinarith [mul_lt_mul_of_pos_left w ap,sq_nonneg a]
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
theorem e8 (ht:t<k) (tp:1≤t) (M:ℕ) [NeZero M]
 (cp:0<c) (cs:c≤1):
 ∀ᶠ h:ℕ in atTop,∀ρ ξ:ℝ,0<ρ→0<ξ→∀q:ℕ,∀ᶠ n:ℕ in atTop,
  ∀(tiles:Finset (Ő n t)) (A P:Ő n t) (K:Ő n k) (D p:ℝ),
  Ŕ tiles→Shape h tiles→(∀T∈tiles,T⊆A)→
  (∀e∈A,∃T∈tiles,e∈T)→aJ M tiles A P K c D→
  0≤p→p≤1→p*B n k t≤log n→ρ*log n≤p*D→
  pr K p (fun Q=>¬dg M tiles A K ξ (c/16) Q)≤((n:ℝ)^q)⁻¹ := by
 filter_upwards [fE ht tp M cp,eventually_ge_atTop (2*b k t*t*(k-t))] with h test large
 intro ρ ξ rp xp q
 have pos:0<c/8 := by positivity
 obtain ⟨a,ap,step,cheap⟩ := kj k t pos
 obtain ⟨s,l⟩ := test ρ rp (q+1)
 obtain ⟨m,_,local_bound⟩ := lW k t h (q+1) rp pos ap step cheap
 let L := 2*(q+1+t+t)
 let Š := 8*((s:ℝ)+1)*(L+(1+(h:ℝ)^t)*(2*m)*L)
 filter_upwards [l,local_bound,jM ht (q+1),d6 rp cp Š,
  d6 rp pos (b k t),d6 rp zero_lt_one 1,eventually_ge_atTop 4,
  lA k t h (q+1) tp rp pos ap step cheap xp] with n bN ok pair pay high one hn del
 intro tiles A P K D p sep sh sub cover dense hp hp' Ŵ mass
 have Ş:(delta t K:ℝ)*p≤p*D :=
  (mul_le_mul_of_nonneg_right dense.upper hp).trans_eq (mul_comm _ _)
 have unit:1≤p*D := by simpa using one _ mass
 have few := ok tiles K p (p*D) sep sh hp hp' Ş mass unit (high _ mass)
 have big := bN tiles A K D p sep sh sub cover dense.upper dense.Ś hp hp' mass
 have gone := del tiles K p (p*D) sep sh hp hp' Ş mass
 let good (Q:Ő n k) :=
  (delta (t-1) (expand tiles (Ϟ t K p (2*(c/8*(p*D))) Q)):ℝ)≤ξ*n
 have size:pr K p (fun Q=>¬good Q)≤((n:ℝ)^(q+1))⁻¹ := by
  simpa only [good,not_le] using gone
 exact four hp hp' hn (pair K p hp hp' Ŵ) size few big
  (fun Q inc co size few high=>ly ht.le tp sep sh large sub cover dense hp cp cs
    unit inc co size few high (pay _ mass))
end
end ő.Ŝ
end
end
section
section
namespace ő.Ų
open Finset Real Filter Topology Ŗ
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} [DecidableEq β] {A B:Finset β} {i:β}
 {f g:Finset β→Prop} {x u p R:ℝ} {m:ℕ}
def tick (x:ℝ) := 1-exp (-x)
def place (i:β) (f:Finset β→Prop) (S:Finset β) := f (insert i S)
def value (A:Finset β) (f:Finset β→Prop) (x:ℝ) :=
 exp (A.card*x)*pr A (tick x) f
theorem br (h:0≤x):0≤tick x := sub_nonneg.mpr
 (exp_le_one_iff.mpr (by linarith))
theorem bB (x:ℝ):tick x≤1 := sub_le_self _ (exp_pos _).le
theorem fk (x:ℝ):tick x≤x := by unfold tick;linarith [add_one_le_exp (-x)]
theorem dI (h:0≤x) (s:x≤1):x/2≤tick x := by
 have pos := exp_pos x
 rw [tick,exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ pos]
 nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp x) (show 0≤1-x/2 by linarith)]
omit [DecidableEq β] in
theorem li (A:Finset β) (f:Finset β→Prop) (h:0≤x):
 0≤value A f x := mul_nonneg (exp_pos _).le (a9 (br h) (bB _) _ _)
theorem bK (m:i∉A) (f:Finset β→Prop) (x:ℝ):
 value (insert i A) f x=value A f x+(exp x-1)*value A (place i f) x := by
 rw [value,value,value,ϖ m,card_insert_of_notMem m,Nat.cast_add,Nat.cast_one,
  add_mul,one_mul,exp_add,tick,exp_neg]
 unfold place
 field_simp
 ring
theorem start (A:Finset β) (f:Finset β→Prop):
 value A f 0=bit (f ∅) := by
 induction A using Finset.induction_on with
 | empty=>simp [value,bit]
 | @insert i A m ih=>simp [bK m,ih]
theorem jV (A:Finset β) (f:Finset β→Prop) (x:ℝ):
 HasDerivAt (value A f) (∑i∈A,value A (place i f) x) x := by
 induction A using Finset.induction_on generalizing f with
 | empty=>
   simpa [show value (∅ :Finset β) f=fun _=>bit (f ∅) by
    ext;simp [value,bit]] using hasDerivAt_const x (bit (f ∅))
 | @insert i A m ih=>
   have comm (j):place i (place j f)=place j (place i f) := by
    funext S;simp only [place,insert_comm j i]
   have same:place i (place i f)=place i f := by funext S;simp [place]
   have eq:value (insert i A) f=
    fun z=>value A f z+(exp z-1)*value A (place i f) z :=
    funext (bK m f)
   rw [eq,sum_insert m,bK m,same]
   have e (j):value (insert i A) (place j f) x=
    value A (place j f) x+(exp x-1)*value A (place j (place i f)) x := by
    rw [bK m,comm]
   simp_rw [e]
   rw [sum_add_distrib,←mul_sum]
   have d := (ih f).add (((Real.hasDerivAt_exp x).sub_const 1).mul (ih (place i f)))
   refine HasDerivAt.congr_deriv (f := fun z=>value A f z+(exp z-1)*value A (place i f) z) d ?_
   ring
end
end ő.Ų
end
end
section
section
namespace ő.Pattern
open Finset Real Ŗ Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
def meet (T D:Finset α) := ∃x∈T,x∈D
def ϱ (V:ι→Finset α) (I:Finset ι) (D:Finset α) :=
 ∀i∈I,meet (V i) D
theorem bl {x:α} {T:Finset α} (h:x∉T) (D:Finset α):
 meet T (insert x D)↔meet T D := by
 unfold meet
 simp only [mem_insert]
 exact ⟨fun ⟨y,a,b⟩=>⟨y,a,b.resolve_left (fun eq=>h (eq▸a))⟩,
  fun ⟨y,a,b⟩=>⟨y,a,.inr b⟩⟩
theorem mz (V:ι→Finset α) (I:Finset ι):Monotone (ϱ V I) := by
 intro S T sub m i h
 obtain ⟨x,a,b⟩ := m i h
 exact ⟨x,a,sub b⟩
theorem fX (V:ι→Finset α) (I:Finset ι) (i:ι):
 ϱ V (insert i I)=fun D=>meet (V i) D∧ϱ V I D := by
 funext D;simp [ϱ]
theorem j7 {T:Finset α} (p:ℝ) (sub:T⊆A):
 pr A p (meet T)=1-(1-p)^T.card := by
 have eq:(fun D=>¬meet T D)=fun D:Finset α=>(D.filter (· ∈T)).card=0 := by
  funext D
  rw [card_eq_zero,filter_eq_empty_iff]
  exact propext ⟨fun h x m n=>h ⟨x,n,m⟩,fun h ⟨x,m,n⟩=>h n m⟩
 have t := fj A p (meet T)
 rw [eq,nl,show A.filter (· ∈T)=T from by ext;simp;grind] at t
 linarith
theorem lz {T:Finset α} {x:ℝ} (sub:T⊆A) (eq:T.card*p=x):
 pr A (Ų.tick p) (meet T)=Ų.tick x := by
 rw [j7 _ sub,Ų.tick,sub_sub_cancel,←Real.exp_nat_mul,
  mul_neg,eq,Ų.tick]
theorem nm {T:Finset α} (hp:0≤p) (hp':p≤1) (sub:T⊆A):
 pr A p (meet T)≤p*T.card := by
 refine (Ϲ hp hp' T (fun i D=>i∈D) (fun _ _ h=>h)).trans_eq ?_
 rw [sum_congr rfl (fun i h=>eo.present p (sub h)),sum_const,nsmul_eq_mul,mul_comm]
theorem m4 (hp:0≤p) (hp':p≤1) (sp:0≤ s)
 (site:∀i∈I,s≤pr A p (meet (V i))):s^I.card≤pr A p (ϱ V I) := by
 induction I using Finset.induction_on with
 | empty=>simp [show ϱ V ∅ =fun _=>True by funext D;simp [ϱ]]
 | @insert i I no ih=>
   rw [fX,card_insert_of_notMem no,pow_succ']
   have mono:Monotone (meet (V i)) := fun _ _ sub ⟨x,m,b⟩=>⟨x,m,sub b⟩
   exact (mul_le_mul (site i (mem_insert_self _ _))
    (ih (fun j h=>site j (mem_insert_of_mem h))) (pow_nonneg sp _) (a9 hp hp' _ _)).trans
      (lJ hp hp' A mono (mz V I))
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Ŗ Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {i:ι} {T:Finset α}
theorem iL (dis:Disjoint T (I.biUnion V)):
 pr A p (fun D=>meet T D∧ϱ V I D)=pr A p (meet T)*pr A p (ϱ V I) := by
 apply au
 intro x _
 by_cases b:x∈T
 ·right
  intro D
  have h (j) (m:j∈I):x∉V j := fun u=>
   disjoint_left.mp dis b (mem_biUnion.mpr ⟨j,m,u⟩)
  exact ⟨fun f j m=>(bl (h j m) D).mp (f j m),
   fun f j m=>(bl (h j m) D).mpr (f j m)⟩
 exact Or.inl (bl b)
theorem mO (hp:0≤p) (hp':p≤1) (sub:V i⊆A)
 (few:∀j∈I,p*((V i∩V j).card:ℝ)≤δ):
 pr A p (ϱ V (insert i I))≤
  pr A p (meet (V i))*pr A p (ϱ V I)+I.card*δ := by
 let T := V i \ I.biUnion V
 rw [bT A p _ (meet T)]
 apply add_le_add
 ·apply le_trans _ (mul_le_mul_of_nonneg_right
   (show pr A p (meet T)≤pr A p (meet (V i)) from
     Ź hp hp' (fun _ _ ⟨x,u,v⟩=>⟨x,(mem_sdiff.mp u).1,v⟩)) (a9 hp hp' _ _))
  rw [←iL sdiff_disjoint,fX]
  exact Ź hp hp' fun _ _ h=>⟨h.2,h.1.2⟩
 apply le_trans (Ϲ hp hp' I (fun j=>meet (V i∩V j)) ?_)
 ·refine (sum_le_sum fun j m=>(nm hp hp' (inter_subset_left.trans sub)).trans
   (few j m)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
 intro D _ h
 obtain ⟨x,a,b⟩ := h.1 i (mem_insert_self _ _)
 have s:x∈I.biUnion V := by_contra fun u=>h.2 ⟨x,mem_sdiff.mpr ⟨a,u⟩,b⟩
 obtain ⟨j,m,l⟩ := mem_biUnion.mp s
 exact ⟨j,m,x,mem_inter.mpr ⟨a,l⟩,b⟩
theorem m0 (hp:0≤p) (hp':p≤1) (sp:0≤ s) (ss:s≤1) (dp:0≤δ)
 (sub:∀i∈I,V i⊆A) (site:∀i∈I,pr A p (meet (V i))≤ s)
 (few:∀i∈I,∀j∈I,i≠j→p*((V i∩V j).card:ℝ)≤δ):
 pr A p (ϱ V I)≤ s^I.card+I.card^2*δ := by
 induction I using Finset.induction_on with
 | empty=>simp [show ϱ V ∅ =fun _=>True by funext D;simp [ϱ]]
 | @insert i I no ih=>
   have m := mem_insert_self i I
   have b := ih (fun j h=>sub j (mem_insert_of_mem h))
    (fun j h=>site j (mem_insert_of_mem h))
    (fun j h k v=>few j (mem_insert_of_mem h) k (mem_insert_of_mem v))
   apply le_trans (mO hp hp' (sub i m)
    (fun j h=>few i m j (mem_insert_of_mem h) (fun e=>no (e▸h))))
   apply le_trans (add_le_add_left (mul_le_mul (site _ m) b
    (a9 hp hp' _ _) sp) _)
   rw [card_insert_of_notMem no,pow_succ' s,Nat.cast_add,Nat.cast_one]
   have z := mul_le_of_le_one_left (show 0≤(I.card:ℝ)^2*δ by positivity) ss
   nlinarith only [z,dp,mul_nonneg (Nat.cast_nonneg (I.card):(0:ℝ)≤_) dp]
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Ŗ Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {u:ℝ}
theorem aD (hp:0≤p) (hp':p≤1) (up:0<u) (cp:0≤C)
 (one:C*u≤1) (budget:2*C^2*u≤δ)
 (ne:I.Nonempty) (use:d1 I V P)
 (small:∀i∈I,p*((V i).card:ℝ)≤C)
 (rare:∀x∈A,n*((aQ I V x).card:ℝ)≤C*I.card)
 (low:∀i∈I,s≤pr A p (P i))
 (high:∀i∈I,pr A p (P i)≤ s+δ):
 pr A p (fun X=>¬((s-δ)*I.card≤count I P X∧
  count I P X≤(s+2*δ)*I.card))≤2*exp (-(u*δ/2*n)) := by
 let R := fun i X=>¬P i X
 have cz:d1 I V R := fun i m x h X=>not_congr (use i m x h X)
 have lo (i) (h:i∈I):1-(s+δ)≤pr A p (R i) := by
  unfold R
  rw [fj]
  exact sub_le_sub_left (high i h) _
 let Z := fun X=>count I P X<(s-δ)*I.card
 let Y := fun X=>count I R X<(1-(s+δ)-δ)*I.card
 have cover (X) (Ϟ:¬((s-δ)*I.card≤count I P X∧count I P X≤(s+2*δ)*I.card))
  (out:¬Z X):Y X := by
  have eq:count I P X+count I R X=I.card := by
   rw [count,count,←sum_add_distrib]
   have b (i) (_:i∈I):bit (P i X)+bit (R i X)=1 := by
    by_cases h:P i X<;>simp [bit,R,h]
   rw [sum_congr rfl b,sum_const,nsmul_eq_mul,mul_one]
  have h := lt_of_not_ge fun e=>Ϟ ⟨le_of_not_gt out,e⟩
  unfold Y
  linarith
 rw [bT A p _ Z,two_mul (exp _)]
 apply add_le_add
 ·apply le_trans _ (cX hp hp' up cp one budget ne use small rare low)
  exact Ź hp hp' fun _ _ h=>h.2
 apply le_trans _ (cX hp hp' up cp one budget ne cz small rare lo)
 exact Ź hp hp' fun X _ h=>cover X h.1 h.2
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Ŗ Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {t h b:ℕ} {H:α→Finset (Fin n)} {G:Ő n t}
 {U Y:Finset (Fin n)} {S:Finset (Finset (Fin n))} {x:Fin n} {u ρ:ℝ}
def ϣ (A:Finset α) (H:α→Finset (Fin n)) (Y:Finset (Fin n)) :=
 A.filter fun i=>Y⊆H i
def sample (t:ℕ) (H:α→Finset (Fin n)) (X:Finset α) :=
 univ.filter fun e:Œ n t=>∃i∈X,e.val⊆H i
def valid (t:ℕ) (U:Finset (Fin n)) (S:Finset (Finset (Fin n))) :=
 ∀Y∈S,Y⊆U∧Y.card+1=t
def ϙ (U:Finset (Fin n)) := (univ:Finset (Fin n)) \ U
def extensions (G:Ő n t) (U:Finset (Fin n)) (S:Finset (Finset (Fin n))) :=
 (ϙ U).filter fun x=>∀Y∈S,insert x Y∈G.image Subtype.val
def fz (A:Finset α) (H:α→Finset (Fin n)) (x:Fin n) (Y:Finset (Fin n)) :=
 ϣ A H (insert x Y)
structure Regular (A:Finset α) (H:α→Finset (Fin n)) (t h:ℕ)
 (p s ρ:ℝ):Prop where
 bound:∀i∈A,(H i).card≤h
 ż:∀Y,Y.card=t→pr A p (meet (ϣ A H Y))=s
 mean:∀Y,Y.card=t→p*((ϣ A H Y).card:ℝ)≤1
 shared:∀Y Z,Y.card=t→Z.card=t→Y≠Z→
  p*((ϣ A H Y∩ϣ A H Z).card:ℝ)≤ρ
theorem valid.size (v:valid t U S) (m:x∈ϙ U) (i:Y∈S):
 (insert x Y).card=t := by
 obtain ⟨s,e⟩ := v Y i
 rw [card_insert_of_notMem (fun a=>(mem_sdiff.mp m).2 (s a)),e]
theorem valid.distinct (v:valid t U S) (m:x∈ϙ U)
 {Z:Finset (Fin n)} (i:Y∈S) (j:Z∈S) (ne:Y≠Z):
 insert x Y≠insert x Z := by
 intro a
 have e := congrArg (fun W:Finset (Fin n)=>W.erase x) a
 have no (W) (h:W∈S):x∉W := fun b=>(mem_sdiff.mp m).2 ((v _ h).1 b)
 exact ne (by simpa only [erase_insert (no _ i),erase_insert (no _ j)] using e)
theorem valid.card (v:valid t U S):S.card≤2^U.card := by
 rw [←card_powerset]
 exact card_le_card fun i m=>mem_powerset.mpr (v i m).1
theorem valid.count {X:Finset α} (v:valid t U S) (sub:X⊆A)
 (H:α→Finset (Fin n)):
 count (ϙ U) (fun x=>ϱ (fz A H x) S) X=
  (extensions (sample t H X) U S).card := by
 rw [count_eq]
 congr 2
 ext x
 simp only [extensions,mem_filter]
 refine and_congr_right fun m=>?_
 constructor
 ·intro h Y i
  obtain ⟨j,b,d⟩ := h Y i
  exact mem_image.mpr ⟨⟨_,v.size m i⟩,mem_filter.mpr
   ⟨mem_univ _,j,d,(mem_filter.mp b).2⟩,rfl⟩
 intro a Y i
 obtain ⟨y,b,e⟩ := mem_image.mp (a Y i)
 obtain ⟨j,d,q⟩ := (mem_filter.mp b).2
 exact ⟨j,mem_filter.mpr ⟨sub d,e▸q⟩,d⟩
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Ŗ Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {t h b:ℕ} {H:α→Finset (Fin n)} {G:Ő n t}
 {U Y:Finset (Fin n)} {S:Finset (Finset (Fin n))} {x:Fin n} {u ρ:ℝ}
def bm (A:Finset α) (H:α→Finset (Fin n))
    (S:Finset (Finset (Fin n))) (x:Fin n) := S.biUnion (fz A H x)
theorem kA (A:Finset α) (H:α→Finset (Fin n))
 (U:Finset (Fin n)) (S:Finset (Finset (Fin n))):
 d1 (ϙ U) (bm A H S) (fun x=>ϱ (fz A H x) S) := by
 intro x _ i hi X
 have no (Y) (m:Y∈S):i∉fz A H x Y :=
  fun b=>hi (mem_biUnion.mpr ⟨Y,m,b⟩)
 exact ⟨fun f Y m=>(bl (no Y m) X).mp (f Y m),
  fun f Y m=>(bl (no Y m) X).mpr (f Y m)⟩
theorem Regular.i7 (reg:Regular A H t h p s ρ)
 (hp:0≤p) (v:valid t U S) (m:x∈ϙ U):
 p*((bm A H S x).card:ℝ)≤S.card := by
 apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le) hp)
 rw [Nat.cast_sum,mul_sum]
 apply (sum_le_sum fun i j=>reg.mean _ (v.size m j)).trans_eq
 rw [sum_const,nsmul_eq_mul,mul_one]
theorem Regular.k2 (reg:Regular A H t h p s ρ)
 (S:Finset (Finset (Fin n))) (hn:2*U.card≤n)
 (c:2*(h:ℝ)≤C) (i:α) (j:i∈A):
 n*((aQ (ϙ U) (bm A H S) i).card:ℝ)≤C*(ϙ U).card := by
 have sub:aQ (ϙ U) (bm A H S) i⊆H i := by
  intro x m
  obtain ⟨Y,_,b⟩ := mem_biUnion.mp (mem_filter.mp m).2
  exact (insert_subset_iff.mp (mem_filter.mp b).2).1
 have size:n≤2*(ϙ U).card := by
  rw [ϙ,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega
 apply le_trans _ (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg _))
 exact_mod_cast (Nat.mul_le_mul size ((card_le_card sub).trans (reg.bound i j))).trans_eq
  (show 2*(ϙ U).card*h=2*h*(ϙ U).card by ring)
def cH (G:Ő n t) (U:Finset (Fin n))
    (S:Finset (Finset (Fin n))) (s δ:ℝ) :=
 (s^S.card-δ)*(ϙ U).card≤(extensions G U S).card∧
 ((extensions G U S).card:ℝ)≤(s^S.card+2*δ)*(ϙ U).card
theorem Regular.mF (reg:Regular A H t h p s ρ) (hp:0≤p) (hp':p≤1)
 (sp:0≤ s) (ss:s≤1) (rp:0≤ρ) (v:valid t U S)
 (hn:2*U.card<n) (pair:(S.card:ℝ)^2*ρ≤δ)
 (up:0<u) (cp:0≤C) (one:C*u≤1) (budget:2*C^2*u≤δ)
 (b:S.card≤C) (c:2*(h:ℝ)≤C):
 pr A p (fun X=>¬cH (sample t H X) U S s δ)≤2*exp (-(u*δ/2*n)) := by
 have ne:(ϙ U).Nonempty := by
  rw [←card_pos,ϙ,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega
 have val (x) (m:x∈ϙ U) (Y) (j:Y∈S):
  pr A p (meet (fz A H x Y))=s := reg.ż _ (v.size m j)
 apply le_trans _ (aD (s := s^S.card) hp hp' up cp one budget ne (kA A H U S)
  (fun _ m=>(reg.i7 hp v m).trans b) (reg.k2 S hn.le c)
  (fun x m=>m4 hp hp' sp (fun Y j=>(val x m Y j).ge)) ?_)
 ·apply Ź hp hp'
  intro X hx
  rw [v.count hx]
  exact id
 intro x m
 apply le_trans _ (add_le_add_right pair _)
 exact m0 hp hp' sp ss rp (fun _ _=>filter_subset _ _)
  (fun Y j=>(val x m Y j).le)
  (fun Y i Z j neq=>reg.shared _ _ (v.size m i) (v.size m j) (v.distinct m i j neq))
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Ŗ Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {t h b:ℕ} {H:α→Finset (Fin n)} {G:Ő n t}
 {U Y:Finset (Fin n)} {S:Finset (Finset (Fin n))} {x:Fin n} {u ρ:ℝ}
def Uniform (G:Ő n t) (b:ℕ) (s δ:ℝ) :=
 ∀U:Finset (Fin n),U.card≤b→
  ∀S,valid t U S→cH G U S s δ
def bf (b h:ℕ):ℝ := 2^b+2*h
theorem c7 (b h:ℕ):0<bf b h := by
 unfold bf
 positivity
def error (b n:ℕ) (a:ℝ) :=
 ((b:ℝ)+1)*2^(2^b:ℕ)*2*((n:ℝ)^(b+1)*exp (-(a*n)))
theorem jR (reg:Regular A H t h p s ρ) (hp:0≤p) (hp':p≤1)
 (sp:0≤ s) (ss:s≤1) (rp:0≤ρ)
 (hn:2*b<n) (pair:((2:ℝ)^b)^2*ρ≤δ)
 (up:0<u) (one:bf b h*u≤1) (budget:2*bf b h^2*u≤δ):
 pr A p (fun X=>¬Uniform (sample t H X) b s δ)≤error b n (u*δ/2) := by
 let test (U:Finset (Fin n)) := U.powerset.powerset.filter (valid t U)
 let fail (U:Finset (Fin n)) (X:Finset α) :=
  ∃S∈test U,¬cH (sample t H X) U S s δ
 have site (U:Finset (Fin n)) (m:U∈œ.lower n (b+1)):
  pr A p (fail U)≤2^(2^b:ℕ)*(2*exp (-(u*δ/2*n))) := by
  have low:U.card≤b := Nat.le_of_lt_succ (mem_filter.mp m).2
  have small:(test U).card≤2^(2^b:ℕ) := by
   apply (card_filter_le _ _).trans
   rw [card_powerset,card_powerset]
   exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) low)
  have per (S) (hS:S∈test U):
   pr A p (fun X=>¬cH (sample t H X) U S s δ)≤2*exp (-(u*δ/2*n)) := by
   have v := (mem_filter.mp hS).2
   have k:(S.card:ℝ)≤2^b := by
    exact_mod_cast v.card.trans (Nat.pow_le_pow_right (by decide) low)
   apply reg.mF hp hp' sp ss rp v (by omega) _ up (c7 b h).le one budget
   ·unfold bf;linarith [Nat.cast_nonneg (α := ℝ) h]
   ·unfold bf;linarith [show (0:ℝ)≤2^b by positivity]
   exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) k 2) rp) pair
  apply le_trans (Ϲ hp hp' (test U)
   (fun S X=>¬cH (sample t H X) U S s δ) (fun _ _ h=>h))
  apply le_trans (sum_le_sum per)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) (by positivity)
 apply le_trans (Ϲ hp hp' (œ.lower n (b+1)) fail ?_)
 ·apply le_trans (sum_le_sum site)
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
   (Nat.cast_le.mpr (œ.eQ (by omega:1≤n))) (by positivity))
  unfold error
  push_cast
  exact le_of_eq (by ring)
 intro X _ Ϟ
 unfold Uniform at Ϟ
 push Not at Ϟ
 obtain ⟨U,k,S,v,z⟩ := Ϟ
 have sub:S⊆U.powerset := fun i m=>mem_powerset.mpr (v i m).1
 exact ⟨U,mem_filter.mpr ⟨mem_univ _,by omega⟩,S,
  mem_filter.mpr ⟨mem_powerset.mpr sub,v⟩,z⟩
theorem iH (b h:ℕ) {ε:ℝ} (ep:0<ε) (dp:0<δ):
 ∀ᶠ n:ℕ in atTop,∀{α:Type} {A:Finset α} {H:α→Finset (Fin n)}
  {t:ℕ} {p s ρ:ℝ},Regular A H t h p s ρ→0≤p→p≤1→0≤ s→s≤1→
  0≤ρ→((2:ℝ)^b)^2*ρ≤δ→
  pr A p (fun X=>¬Uniform (sample t H X) b s δ)≤ε := by
 obtain ⟨u,up,one,budget⟩ := constants (c7 b h) dp
 have l := (œ.cD (b+1) (show 0<u*δ/2 by positivity)).const_mul
  (((b:ℝ)+1)*2^(2^b:ℕ)*2)
 rw [mul_zero] at l
 filter_upwards [eventually_gt_atTop (2*b),l.eventually (gt_mem_nhds ep)] with n hn bound
 intro α A H t p s ρ reg hp hp' sp ss rp pair
 exact (jR reg hp hp' sp ss rp hn pair up one budget).trans (le_of_lt bound)
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
def aA (P:Finset (Finset ι)) (V U:Finset ι) :=
 P.filter fun E=>E⊆V∧¬E⊆U
def link (P:Finset (Finset ι)) (V:Finset ι) (x:ι) :=
 (aA P (insert x V) V).image fun E=>E.erase x
def dz (P:Finset (Finset ι)) (V:Finset ι) (x:ι) (f:ι→Fin n) :=
 (link P V x).image fun E=>E.image f
def eh (G:Ő n t) (P:Finset (Finset ι)) (V U:Finset ι) (z f:ι→Fin n) :=
 Set.InjOn f ↑V∧(∀i,i∈U∨i∉V→f i=z i)∧
 ∀E∈aA P V U,E.image f∈G.image Subtype.val
def Ţ [Fintype ι] (G:Ő n t) (P:Finset (Finset ι)) (V U:Finset ι)
    (z:ι→Fin n) := univ.filter (eh G P V U z)
@[simp] theorem Ů [Fintype ι]:
 f∈Ţ G P V U z↔eh G P V U z f :=
  mem_filter.trans (and_iff_right (mem_univ _))
theorem fS (sub:U⊆V) (x:ι):
 aA P (insert x V) U=aA P V U∪aA P (insert x V) V := by
 ext E
 simp only [aA,mem_filter,mem_union]
 by_cases v:E⊆V
 ·simp [v,v.trans (subset_insert x V)]
 simp [v,show ¬E⊆U from fun h=>v (h.trans sub)]
theorem dy (m:E∈aA P (insert x V) V):x∈E∧E.erase x⊆V := by
 obtain ⟨_,i,o⟩ := mem_filter.mp m
 refine ⟨?_,fun j a=>(mem_insert.mp (i (mem_erase.mp a).2)).resolve_left
  (mem_erase.mp a).1⟩
 by_contra b
 exact o fun j h=>(mem_insert.mp (i h)).resolve_left (fun eq=>b (eq▸h))
theorem e1 (m:E∈link P V x):E⊆V := by
 obtain ⟨F,i,rfl⟩ := mem_image.mp m
 exact (dy i).2
theorem la (sub:U⊆V) (x:ι):
 (aA P (insert x V) U).card=(aA P V U).card+(link P V x).card := by
 have h:Disjoint (aA P V U) (aA P (insert x V) V) :=
  disjoint_left.mpr fun _ u v=>(mem_filter.mp v).2.2 (mem_filter.mp u).2.1
 rw [fS sub,card_union_of_disjoint h,link,card_image_of_injOn]
 intro E he F hf e
 simpa [insert_erase (dy he).1,insert_erase (dy hf).1] using
  congrArg (insert x) e
theorem j8 (hf:Set.InjOn f ↑V):
 (dz P V x f).card=(link P V x).card := by
 apply card_image_of_injOn
 intro E he F hf' e
 exact (image_eq_image_iff_of_injOn hf (e1 he) (e1 hf')).mp e
theorem mN (size:∀F∈P,F.card=t) (hf:Set.InjOn f ↑V):
 valid t (V.image f) (dz P V x f) := by
 intro Y m
 obtain ⟨E,i,rfl⟩ := mem_image.mp m
 have l := e1 i
 refine ⟨image_mono f l,?_⟩
 rw [card_image_of_injOn (hf.mono (coe_subset.mpr l))]
 obtain ⟨F,j,rfl⟩ := mem_image.mp i
 rw [card_erase_add_one (dy j).1,size F (mem_filter.mp j).1]
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
theorem fu {g:ι→Fin n} (hx:x∉V) (sub:U⊆V)
 (eq:∀i,i≠x→f i=g i) (gz:g x=z x):
 eh G P (insert x V) U z f↔
  eh G P V U z g∧f x∈extensions G (V.image g) (dz P V x g) := by
 have a:Set.EqOn f g ↑V := fun i hi=>eq i (fun e=>hx (e▸hi))
 have b:V.image f=V.image g := image_congr a
 have inj:Set.InjOn f ↑(insert x V)↔Set.InjOn g ↑V∧f x∈ϙ (V.image g) := by
  rw [coe_insert,Set.injOn_insert (show x∉(↑V:Set ι) from hx)]
  have e:f x∈f '' ↑V↔f x∈V.image g := by rw [←b,←mem_coe,coe_image]
  rw [e]
  exact and_congr ⟨fun i=>i.congr a,fun i=>i.congr a.symm⟩
   ⟨fun h=>mem_sdiff.mpr ⟨mem_univ _,h⟩,fun h=>(mem_sdiff.mp h).2⟩
 have step (F) (m:F∈aA P (insert x V) V):
  F.image f=insert (f x) ((F.erase x).image g) := by
  rw [←image_congr (f := f) (g := g)
   (show ∀i∈F.erase x,f i=g i from fun i h=>eq i (mem_erase.mp h).1)]
  rw [←image_insert,insert_erase (dy m).1]
 unfold eh extensions
 rw [inj,fS sub,mem_filter]
 constructor
 ·rintro ⟨⟨i,d⟩,z',old⟩
  refine ⟨⟨i,?_,?_⟩,d,?_⟩
  ·intro j hj
   by_cases e:j=x
   ·rw [e,gz]
   rw [←eq _ e]
   exact z' _ (hj.imp_right fun no h=>no ((mem_insert.mp h).resolve_left e))
  ·intro F m
   rw [←image_congr (show ∀j∈F,f j=g j from
    fun _ h=>a ((mem_filter.mp m).2.1 h))]
   exact old F (mem_union_left _ m)
  intro Y h
  obtain ⟨H,l,rfl⟩ := mem_image.mp h
  obtain ⟨F,m,rfl⟩ := mem_image.mp l
  rw [←step F m]
  exact old _ (mem_union_right _ m)
 rintro ⟨⟨i,h,old⟩,d,s⟩
 refine ⟨⟨i,d⟩,?_,?_⟩
 ·intro j hj
  have ne:j≠x := by
   rintro rfl
   exact hj.elim (fun e=>hx (sub e)) (fun b=>b (mem_insert_self _ _))
  rw [eq _ ne]
  exact h _ (hj.imp_right fun no m=>no (mem_insert_of_mem m))
 intro F m
 rcases mem_union.mp m with q|q
 ·rw [image_congr (show ∀j∈F,f j=g j from fun _ h=>a ((mem_filter.mp q).2.1 h))]
  exact old _ q
 rw [step F q]
 exact s _ (mem_image.mpr ⟨_,mem_image.mpr ⟨F,q,rfl⟩,rfl⟩)
variable [Fintype ι]
theorem f1 (hx:x∉V) (sub:U⊆V):
 (Ţ G P (insert x V) U z).card=
   ∑f∈Ţ G P V U z,(extensions G (V.image f) (dz P V x f)).card := by
 rw [←card_sigma]
 apply card_bij' (fun f _=>⟨Function.update f x (z x),f x⟩)
  (fun a _=>Function.update a.1 x a.2)
 ·intro f _
  simp
 ·rintro ⟨f,y⟩ m
  have hz := (Ů.mp (mem_sigma.mp m).1).2.1 x (Or.inr hx)
  simp [←hz]
 ·intro f m
  rw [mem_sigma,Ů]
  exact (fu (g := Function.update f x (z x)) hx sub (fun i h=>(Function.update_of_ne h _ _).symm)
   (Function.update_self _ _ _)).mp (Ů.mp m)
 rintro ⟨f,y⟩ m
 obtain ⟨h,h'⟩ := mem_sigma.mp m
 rw [Ů] at h ⊢
 rw [fu hx sub (g := f) (fun i a=>Function.update_of_ne a _ _)
  (h.2.1 x (Or.inr hx)),Function.update_self]
 exact ⟨h,h'⟩
theorem fP (hz:Set.InjOn z ↑U):
 Ţ G P U U z={z} := by
 ext f
 rw [Ů,mem_singleton]
 constructor
 ·intro h
  exact funext fun i=>h.2.1 i (em _)
 rintro rfl
 exact ⟨hz,fun _ _=>rfl,fun _ m=>
  ((mem_filter.mp m).2.2 (mem_filter.mp m).2.1).elim⟩
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
def df (G:Ő n t) (b:ℕ) (a ε:ℝ):Prop :=
 ∀V:Finset (Fin n),V.card≤b→∀S,valid t V S→
  (1-ε)*a^S.card*n≤(extensions G V S).card∧
  ((extensions G V S).card:ℝ)≤(1+ε)*a^S.card*n
theorem fn (ap:0<a) (al:a≤1) (ep:0<ε) (b t:ℕ):
 ∃δ:ℝ,0<δ∧ ∀ᶠ n:ℕ in atTop,∀G:Ő n t,
  Uniform G b a δ→df G b a ε := by
 let δ := ε*a^(2^b)/2
 have dp:0<δ := by unfold δ;positivity
 obtain ⟨N,hN⟩ := exists_nat_gt (b/δ)
 refine ⟨δ,dp,?_⟩
 filter_upwards [eventually_ge_atTop N] with n hn
 intro G reg V bv S valid
 obtain ⟨l,u⟩ := reg V bv S valid
 have small:2*δ≤ε*a^S.card := by
  unfold δ
  rw [mul_div_cancel₀ _ (by norm_num:(2:ℝ)≠0)]
  exact mul_le_mul_of_nonneg_left
   (pow_le_pow_of_le_one ap.le al (valid.card.trans
     (Nat.pow_le_pow_right (by decide) bv))) ep.le
 have v:(V.card:ℝ)≤δ*n := (Nat.cast_le.mpr bv).trans
  ((div_le_iff₀' dp).mp (hN.le.trans (Nat.cast_le.mpr hn)))
 have size:((ϙ V).card:ℝ)+V.card=n := by
  rw [←Nat.cast_add,ϙ,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
 have le:((ϙ V).card:ℝ)≤n := by linarith [Nat.cast_nonneg (α := ℝ) V.card]
 have unit:a^S.card≤1 := pow_le_one₀ ap.le al
 constructor
 ·apply le_trans _ l
  calc
   _=a^S.card*(ϙ V).card+a^S.card*V.card-ε*a^S.card*n := by
    rw [←mul_add,size];ring
   _≤a^S.card*(ϙ V).card+δ*n-2*δ*n := by
    apply sub_le_sub (add_le_add le_rfl ?_) (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _))
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) unit).trans v
   _≤_ := by linarith only [mul_le_mul_of_nonneg_left le dp.le]
 apply u.trans
 exact mul_le_mul (by linarith only [small]) le (Nat.cast_nonneg _) (by positivity)
theorem df.l1 (h:df G b a ε) (size:∀F∈P,F.card=t)
 (bv:V.card≤b) (hf:Set.InjOn f ↑V) (x:ι):
 (1-ε)*a^(link P V x).card*n≤(extensions G (V.image f) (dz P V x f)).card∧
 ((extensions G (V.image f) (dz P V x f)).card:ℝ)≤(1+ε)*a^(link P V x).card*n := by
 simpa only [j8 hf] using
  h _ (card_image_le.trans bv) _ (mN (x := x) size hf)
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
def ϳ (n:ℕ) (P:Finset (Finset ι)) (V U:Finset ι) (a r:ℝ) :=
 (r*n)^(V.card-U.card)*a^(aA P V U).card
theorem cP (sub:U⊆V) (hx:x∉V) (r:ℝ):
 ϳ n P (insert x V) U a r=
   ϳ n P V U a r*(r*a^(link P V x).card*n) := by
 have le := card_le_card sub
 rw [ϳ,ϳ,card_insert_of_notMem hx,la sub,
  show V.card+1-U.card=V.card-U.card+1 by omega,pow_succ,pow_add]
 ring
variable [Fintype ι]
theorem kN (h:df G b a ε) (size:∀E∈P,E.card=t)
 (bv:V.card≤b) (sub:U⊆V) (hx:x∉V) (z:ι→Fin n):
 (Ţ G P V U z).card*((1-ε)*a^(link P V x).card*n)≤
   (Ţ G P (insert x V) U z).card∧
 ((Ţ G P (insert x V) U z).card:ℝ)≤
   (Ţ G P V U z).card*((1+ε)*a^(link P V x).card*n) := by
 rw [f1 hx sub,Nat.cast_sum]
 have c (f) (m:f∈Ţ G P V U z) :=
  h.l1 size bv (Ů.mp m).1 x
 constructor
 ·simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (fun f m=>(c f m).1)
 simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (fun f m=>(c f m).2)
theorem f7 (h:df G b a ε) (ap:0<a) (ep:0<ε) (el:ε≤1)
 (size:∀E∈P,E.card=t) (hz:Set.InjOn z ↑U) (sub:U⊆V) (bv:V.card≤b):
 ϳ n P V U a (1-ε)≤(Ţ G P V U z).card∧
 ((Ţ G P V U z).card:ℝ)≤ϳ n P V U a (1+ε) := by
 induction V using Finset.strongInductionOn with
 | _ V ih=>
   by_cases eq:U=V
   ·subst V
    have e:aA P U U= ∅ := by ext j;simp [aA]
    simp [ϳ,e,fP hz]
   obtain ⟨x,m,no⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
   have inc := subset_erase.mpr ⟨sub,no⟩
   have bound := (card_le_card (erase_subset x V)).trans bv
   obtain ⟨l,u⟩ := ih _ (erase_ssubset m) inc bound
   have out := notMem_erase x V
   obtain ⟨l',u'⟩ := kN h size bound inc out z
   have sign:0≤1-ε := sub_nonneg.mpr el
   have c := And.intro ((mul_le_mul_of_nonneg_right l
    (by positivity:0≤(1-ε)*a^(link P (V.erase x) x).card*n)).trans l')
    (u'.trans (mul_le_mul_of_nonneg_right u (by positivity)))
   rwa [←cP inc out,←cP inc out,insert_erase m] at c
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
def expected (n:ℕ) (P:Finset (Finset ι)) (V U:Finset ι) (a:ℝ) :=
 a^(aA P V U).card*(n:ℝ)^(V.card-U.card)
def ű (G:Ő n t) (b:ℕ) (a δ:ℝ):Prop :=
 ∀{ι:Type} [DecidableEq ι] [Fintype ι] {P:Finset (Finset ι)}
  {U V:Finset ι} {z:ι→Fin n},
  (∀E∈P,E.card=t)→Set.InjOn z ↑U→U⊆V→V.card≤b→
  (1-δ)*expected n P V U a≤(Ţ G P V U z).card∧
  ((Ţ G P V U z).card:ℝ)≤(1+δ)*expected n P V U a
theorem i9 (b:ℕ) (dp:0<δ):
 ∃ε:ℝ,0<ε∧ε≤1∧1-δ≤(1-ε)^b∧(1+ε)^b≤1+δ := by
 have l:Tendsto (fun x:ℝ=>(1-x)^b) (𝓝[>] 0) (𝓝 1) := by
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
   (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ))))).pow b
 have u:Tendsto (fun x:ℝ=>(1+x)^b) (𝓝[>] 0) (𝓝 1) := by
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
   (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ))))).pow b
 have pos: ∀ᶠ x:ℝ in 𝓝[>] 0,0<x := self_mem_nhdsWithin
 have le: ∀ᶠ x:ℝ in 𝓝[>] 0,x<1 :=
  mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
 have q := l.eventually (lt_mem_nhds (by linarith:1-δ<1))
 have r := u.eventually (gt_mem_nhds (by linarith:1<1+δ))
 obtain ⟨x,xp,xl,g,f⟩ := (pos.and (le.and (q.and r))).exists
 exact ⟨x,xp,xl.le,le_of_lt g,le_of_lt f⟩
theorem iv (b t:ℕ) (ap:0<a) (al:a≤1) (dp:0<δ):
 ∃η:ℝ,0<η∧ ∀ᶠ n:ℕ in atTop,∀G:Ő n t,
  Uniform G b a η→ű G b a δ := by
 obtain ⟨ε,ep,el,lo,hi⟩ := i9 b dp
 obtain ⟨η,hη,one⟩ := fn ap al ep b t
 refine ⟨η,hη,?_⟩
 filter_upwards [one] with n reg
 intro G h ι _ _ P U V z size roots sub bv
 obtain ⟨l,u⟩ := f7 (reg G h) ap ep el size roots sub bv
 have lim := (Nat.sub_le V.card U.card).trans bv
 have eq (r:ℝ):ϳ n P V U a r=r^(V.card-U.card)*expected n P V U a := by
  rw [ϳ,expected,mul_pow];ring
 rw [eq] at l u
 have p:0≤expected n P V U a := by unfold expected;positivity
 constructor
 ·exact le_trans (mul_le_mul_of_nonneg_right
   (lo.trans (pow_le_pow_of_le_one (sub_nonneg.mpr el) (by linarith) lim)) p) l
 exact u.trans (mul_le_mul_of_nonneg_right
  ((pow_le_pow_right₀ (by linarith:1≤1+ε) lim).trans hi) p)
end
end ő.Pattern
end
end
section
section
namespace ő.ŗ
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {R S U:Finset (Fin n)} {x:Fin n}
 {v:Œ n t→ℤ} {a:Finset (Fin n)→ℤ}
structure ϑ (R:Finset (Fin n)) (t:ℕ) (a:Finset (Fin n)→ℤ):Prop where
 one:a ∅ =1
 off:∀S,¬S⊆R→a S=0
 marginal:∀j≤t,∀U,moment (fun e:Œ n j=>a e.val) U=
  (j.choose U.card:ℤ)*a U
theorem ea (v:Œ n t→ℤ) (b:ℤ) (S:Finset (Fin n)):
 moment (fun e=>b*v e) S=b*moment v S := by
 rw [moment,moment,mul_sum]
theorem ϑ.next (h:ϑ R t a) (size:t+1+t≤R.card):
 ∃z:Œ n (t+1)→ℤ,(∀e,z e≠0→e.val⊆R)∧
  ∀U,U.card≤t→moment z U=((t+1).choose U.card:ℤ)*a U := by
 let b:Œ n t→ℤ := fun e=>(↑(t+1):ℤ)*a e.val
 have m (U:Finset (Fin n)) (le:U.card≤t):
  moment b U=(L (t+1) t U.card:ℤ)*(((t+1).choose U.card:ℤ)*a U) := by
  have eq:L (t+1) t U.card=t+1-U.card := by
   rw [L,←Nat.choose_symm (by omega:t-U.card≤t+1-U.card),
    show t+1-U.card-(t-U.card)=1 by omega,Nat.choose_one_right]
  have z := congrArg (Nat.cast:ℕ→ℤ) (Nat.choose_mul_succ_eq t U.card)
  simp only [Nat.cast_mul] at z
  unfold b
  rw [ea,h.marginal _ le_rfl,eq,←mul_assoc,mul_comm _ (↑(t.choose U.card):ℤ),
   z,mul_comm _ (↑(t+1-U.card):ℤ),mul_assoc]
 have div:Integral (t+1) b := fun U lt=>⟨_,m U lt.le⟩
 have inc:On R ∅ 1 b := by
  intro e ne
  exact ⟨by_contra fun out=>ne (by simp [b,h.off e.val out]),by simp⟩
 obtain ⟨z,bnd,add⟩ := decompose (by omega:t≤t+1) (by simpa) inc div
 refine ⟨z,fun e ne=>(bnd e ne).1,?_⟩
 intro U le
 have eq := dS U le z
 rw [add,m U le] at eq
 have pos:0<L (t+1) t U.card := Nat.choose_pos (by omega)
 exact mul_left_cancel₀ (by exact_mod_cast pos.ne') eq.symm
theorem anchors (size:2*t≤R.card):∃a,ϑ R t a := by
 induction t with
 | zero=>
   refine ⟨fun S=>if S= ∅ then 1 else 0,rfl,
    fun S h=>if_neg (fun e=>h (by rw [e];apply empty_subset)),?_⟩
   intro j le U
   by_cases h:U.card≤j
   ·have u:U.card=j := by omega
    have eq := eO (⟨U,u⟩:Œ n j)
     (fun e=>if e.val= ∅ then 1 else 0)
    rw [u,Nat.choose_self,Nat.cast_one,one_mul]
    exact eq
   rw [cM _ (by omega),Nat.choose_eq_zero_of_lt (by omega)]
   simp
 | succ t ih=>
   obtain ⟨a,h⟩ := ih (by omega)
   obtain ⟨z,s,m⟩ := h.next (by omega)
   let b := fun U:Finset (Fin n)=>if e:U.card=t+1 then z ⟨U,e⟩ else a U
   have old (U) (le:U.card≤t):b U=a U := dif_neg (by omega)
   refine ⟨b,(old _ (by simp)).trans h.one,?_,?_⟩
   ·intro U no
    unfold b
    split
    ·exact by_contra fun ne=>no (s _ ne)
    exact h.off _ no
   intro j le U
   by_cases big:j<U.card
   ·rw [cM _ big,Nat.choose_eq_zero_of_lt big];simp
   by_cases eq:j=t+1
   ·subst j
    have f:(fun e:Œ n (t+1)=>b e.val)=z := by
     funext e
     exact dif_pos e.property
    rw [f]
    by_cases q:U.card=t+1
    ·have z' := eO (⟨U,q⟩:Œ n (t+1)) z
     rw [q,Nat.choose_self,Nat.cast_one,one_mul]
     exact z'.trans (show b U=z ⟨U,q⟩ from dif_pos q).symm
    rw [old U (by omega),m U (by omega)]
   have f:(fun e:Œ n j=>b e.val)=(fun e=>a e.val) := by
    funext e
    exact old _ (by rw [e.property];omega)
   rw [f,old U (by omega),h.marginal _ (by omega)]
end
end ő.ŗ
end
end
section
section
namespace ő.ŗ
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {R S U:Finset (Fin n)} {x:Fin n}
 {v:Œ n t→ℤ} {a:Finset (Fin n)→ℤ}
def vector (a:Finset (Fin n)→ℤ) (t:ℕ) (S:Finset (Fin n)) (e:Œ n t) :=
 (-1:ℤ)^(S \ e.val).card*a (e.val \ S)
theorem ϑ.inside (h:ϑ R r a) {e:Œ n t} (m:vector a t S e≠0):
 e.val⊆R∪S := by
 have sub:e.val \ S⊆R := by_contra fun b=>
  m (by rw [vector,h.off _ b,mul_zero])
 intro y hy
 exact mem_union.mpr (or_iff_not_imp_right.mpr fun no=>sub (mem_sdiff.mpr ⟨hy,no⟩))
theorem ϑ.ca (h:ϑ R r a) (out:x∉R) (no:x∉S)
 (e:Œ n t) (m:x∈e.val):vector a t S e=0 :=
 by_contra fun ne=>(mem_union.mp (h.inside ne m)).elim out no
theorem ϑ.dO (h:ϑ R r a) (out:x∉R) (no:x∉S):
 vector a (t+1) (insert x S)=lift x (vector a t S)-vector a (t+1) S := by
 funext e
 rw [Pi.sub_apply,lift]
 by_cases m:x∈e.val
 ·rw [dif_pos m,h.ca out no _ m,sub_zero]
  have u:insert x S \ e.val=S \ e.val.erase x := by
   ext i
   by_cases eq:i=x<;>simp [eq,m,no]
  have v:e.val \ insert x S=e.val.erase x \ S := by
   ext i
   by_cases eq:i=x<;>simp [eq]
  rw [vector,u,v];rfl
 rw [dif_neg m,zero_sub]
 have u:insert x S \ e.val=insert x (S \ e.val) := by
  ext i
  by_cases eq:i=x<;>simp [eq,m]
 have v:e.val \ insert x S=e.val \ S := by
  ext i
  by_cases eq:i=x<;>simp [eq,m]
 rw [vector,u,v,card_insert_of_notMem (fun a=>no (mem_sdiff.mp a).1),pow_succ,vector]
 ring
theorem jq (v:Œ n t→ℤ) (no:∀e,x∈e.val→v e=0)
 (U:Finset (Fin n)):moment (lift x v) U=moment v (U.erase x) := by
 have h:On (univ.erase x) ∅ 1 v := fun e ne=>
  ⟨subset_erase.mpr ⟨subset_univ _,fun m=>ne (no e m)⟩,by simp⟩
 have eq := cZ (lift x v) (notMem_erase x U)
 rw [gR h,show insert x (U.erase x)=insert x U by grind] at eq
 rw [eq]
 symm
 apply sum_subset
 ·exact fun _ m=>mem_filter.mpr ⟨mem_univ _,(insert_subset_iff.mp (mem_filter.mp m).2).2⟩
 intro e he b
 rw [lift,dif_neg]
 exact fun m=>b (mem_filter.mpr ⟨mem_univ _,insert_subset m (mem_filter.mp he).2⟩)
end
end ő.ŗ
end
end
section
section
namespace ő.ŗ
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {R S U:Finset (Fin n)} {x:Fin n}
 {v:Œ n t→ℤ} {a:Finset (Fin n)→ℤ}
theorem ϑ.degrees (h:ϑ R r a) (le:t≤r)
 (dis:Disjoint S R) (st:S.card≤t) (ut:U.card≤t):
 moment (vector a t S) U=
  (-1:ℤ)^(S \ U).card*((t-S.card).choose (t-U.card):ℤ)*a (U \ S) := by
 induction S using Finset.induction_on generalizing t U with
 | empty=>
   have eq:vector a t ∅ =(fun e:Œ n t=>a e.val) := by
    funext e;simp [vector]
   rw [eq,h.marginal _ le]
   simp [Nat.choose_symm ut]
 | @insert x S no ih=>
   obtain ⟨out,dj⟩ := disjoint_insert_left.mp dis
   rw [card_insert_of_notMem no] at st ⊢
   cases t with
   | zero=>omega
   | succ t=>
     have eq:moment (vector a (t+1) (insert x S)) U=
      moment (vector a t S) (U.erase x)-moment (vector a (t+1) S) U := by
      rw [h.dO out no,←jq _ (h.ca out no)]
      simp [moment,sum_sub_distrib]
     rw [eq,Nat.add_sub_add_right]
     by_cases i:x∈U
     ·have z:moment (vector a (t+1) S) U=0 :=
       sum_eq_zero fun e m=>h.ca out no e ((mem_filter.mp m).2 i)
      have b:insert x S \ U=S \ U.erase x := by
       ext y
       by_cases m:y=x<;>simp [m,no,i]
      have c:U \ insert x S=U.erase x \ S := by
       ext y
       by_cases m:y=x<;>simp [m]
      rw [z,sub_zero,ih (by omega) dj (by omega) (by rw [card_erase_of_mem i];omega),
       b,c,card_erase_of_mem i]
      have := card_pos.mpr (show U.Nonempty from ⟨x,i⟩)
      rw [show t-(U.card-1)=t+1-U.card by omega]
     have b:insert x S \ U=insert x (S \ U) := by
      ext y
      by_cases m:y=x<;>simp [m,i]
     have c:U \ insert x S=U \ S := by
      ext y
      by_cases m:y=x<;>simp [m,i]
     rw [erase_eq_of_notMem i,ih le dj (by omega) ut,b,c,
      card_insert_of_notMem (fun m=>no (mem_sdiff.mp m).1),
      show t+1-S.card=t-S.card+1 by omega,pow_succ]
     by_cases y:U.card≤t
     ·rw [ih (by omega) dj (by omega) y,show t+1-U.card=t-U.card+1 by omega,
       Nat.choose_succ_succ,Nat.cast_add]
      ring
     rw [cM _ (by omega),show t+1-U.card=0 by omega]
     simp only [Nat.choose_zero_right,Nat.cast_one]
     ring
theorem ϑ.integral (h:ϑ R r a) (le:t≤r)
 (dis:Disjoint S R) (st:S.card≤t):
 Integral k (fun e=>(L k t S.card:ℤ)*vector a t S e) := by
 intro U u
 rw [ea,h.degrees le dis st u.le]
 by_cases b:S.card≤U.card
 ·have eq:L k t S.card*(t-S.card).choose (t-U.card)=
   (k-S.card).choose (U.card-S.card)*L k t U.card := by
   rw [L,L,←Nat.choose_symm (by omega:t-U.card≤t-S.card),
    show t-S.card-(t-U.card)=U.card-S.card by omega,
    Nat.choose_mul (by omega:U.card-S.card≤t-S.card),
    show k-S.card-(U.card-S.card)=k-U.card by omega,
    show t-S.card-(U.card-S.card)=t-U.card by omega]
  refine ⟨((k-S.card).choose (U.card-S.card):ℤ)*(-1:ℤ)^(S \ U).card*a (U \ S),?_⟩
  have v := congrArg (Nat.cast:ℕ→ℤ) eq
  simp only [Nat.cast_mul] at v
  rw [←mul_assoc,←mul_assoc,mul_right_comm _ ((-1:ℤ)^(S \ U).card),v]
  ring
 rw [Nat.choose_eq_zero_of_lt (by omega:t-S.card<t-U.card)]
 simp
end
end ő.ŗ
end
end
section
section
namespace ő.ŗ
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {R S U:Finset (Fin n)} {x:Fin n}
 {v:Œ n t→ℤ} {a:Finset (Fin n)→ℤ}
def dB (e y:Œ n t):ℤ := if y=e then 1 else 0
theorem ϑ.expand (h:ϑ R r a) (e:Œ n t)
 (free:Disjoint e.val R):
 ∑S∈e.val.powerset,vector a t S=dB e := by
 funext y
 rw [Finset.sum_apply,dB]
 by_cases eq:y=e
 ·subst y
  rw [if_pos rfl,sum_eq_single_of_mem e.val (mem_powerset.mpr (Subset.refl _))]
  ·simp [vector,h.one]
  intro S m ne
  by_contra Ϟ
  have inc := h.inside Ϟ
  apply ne
  apply Subset.antisymm (mem_powerset.mp m)
  intro x hx
  exact (mem_union.mp (inc hx)).resolve_left (disjoint_left.mp free hx)
 rw [if_neg eq]
 have sub:¬e.val⊆y.val := fun b=>eq
  (Subtype.ext (eq_of_subset_of_card_le b (y.property.trans e.property.symm).le).symm)
 obtain ⟨x,j,no⟩ := not_subset.mp sub
 cases t with
 | zero=>
   have z:e.val= ∅ := card_eq_zero.mp e.property
   exact False.elim (notMem_empty _ (z▸j))
 | succ t=>
   let X := e.val.erase x
   have p:x∉X := notMem_erase _ _
   have s:insert x X=e.val := insert_erase j
   rw [←s,sum_powerset_insert p,←sum_add_distrib]
   apply sum_eq_zero
   intro S m
   rw [h.dO (disjoint_left.mp free j)
    (fun b=>p (mem_powerset.mp m b)),Pi.sub_apply,lift,dif_neg no,zero_sub]
   simp
theorem ϑ.recover (h:ϑ R r a) (e:Œ n t)
 (free:Disjoint e.val R):
 dB e-∑S∈e.val.powerset.erase e.val,vector a t S=vector a t e.val := by
 rw [←h.expand e free,←add_sum_erase _ _ (mem_powerset.mpr (Subset.refl _)),add_sub_cancel_right]
theorem ϑ.top (h:ϑ R r a) (le:t≤r) (e:Œ n t)
 (free:Disjoint e.val R) (k:ℕ):Integral k (vector a t e.val) := by
 have b := h.integral (k := k) le free e.property.le
 simpa [L,e.property] using b
end
end ő.ŗ
end
end
section
section
namespace ő.ŗ
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {R S U:Finset (Fin n)} {x:Fin n}
 {v:Œ n t→ℤ} {a:Finset (Fin n)→ℤ}
variable {X V:Finset (Fin n)}
def ci (k:ℕ) (U V:Finset (Fin n)) (v:Œ n t→ℤ) (B:Œ n k) :=
 ∑e:Œ n t with e.val⊆U∧B.val=e.val∪V,v e
theorem h7 (dis:Disjoint U V) (size:t+V.card=k)
 (e:Œ n t) (inc:e.val⊆U):
 shadow t (ci k U V v) e=v e := by
 let B:Œ n k := ⟨e.val∪V,by rw [card_union_of_disjoint (dis.mono_left inc),e.property,size]⟩
 have same (T:Œ n k) (sub:e.val⊆T.val) (f:Œ n t)
  (i:f.val⊆U) (eq:T.val=f.val∪V):f=e := by
  have p:T.val∩U=f.val := by
   rw [eq,union_inter_distrib_right,inter_eq_left.mpr i,
    disjoint_iff_inter_eq_empty.mp dis.symm,union_empty]
  have s:e.val⊆f.val := by rw [←p];exact subset_inter sub inc
  exact Subtype.ext (eq_of_subset_of_card_le s (f.property.trans e.property.symm).le).symm
 rw [shadow,moment,sum_eq_single_of_mem B (mem_filter.mpr ⟨mem_univ _,subset_union_left⟩)]
 ·rw [ci,sum_eq_single_of_mem e (mem_filter.mpr ⟨mem_univ _,inc,rfl⟩)]
  intro f m ne
  exact False.elim (ne (same B subset_union_left f (mem_filter.mp m).2.1 (mem_filter.mp m).2.2))
 intro T m ne
 apply sum_eq_zero
 intro f j
 obtain ⟨_,i,eq⟩ := mem_filter.mp j
 have t := same T (mem_filter.mp m).2 f i eq
 subst f
 exact False.elim (ne (Subtype.ext eq))
theorem relative (hk:t≤k) (size:k+t≤(X \ U).card) (inc:U⊆X)
 (div:Integral k v) (sub:∀e,v e≠0→e.val⊆X):
 ∃z:Œ n k→ℤ,shadow t z=v∧
  ∀B,z B≠0→B.val⊆X∧∀e:Œ n t,e.val⊆B.val→e.val⊆U→v e≠0 := by
 obtain ⟨V,inside,c⟩ := exists_subset_card_eq (show k-t≤(X \ U).card by omega)
 have dj:Disjoint U V := sdiff_disjoint.symm.mono_right inside
 let b := ci k U V v
 have support (B) (h:b B≠0):
  B.val⊆X∧∀e:Œ n t,e.val⊆B.val→e.val⊆U→v e≠0 := by
  obtain ⟨f,m,nz⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨_,i,eq⟩ := mem_filter.mp m
  refine ⟨eq▸union_subset (i.trans inc) (inside.trans sdiff_subset),?_⟩
  intro e sub' u
  have p:B.val∩U=f.val := by
   rw [eq,union_inter_distrib_right,inter_eq_left.mpr i,
    disjoint_iff_inter_eq_empty.mp dj.symm,union_empty]
  have s:e.val⊆f.val := by rw [←p];exact subset_inter sub' u
  exact (show f=e from Subtype.ext (eq_of_subset_of_card_le s
   (f.property.trans e.property.symm).le).symm)▸nz
 have bsub:On X ∅ 1 b := fun B h=>⟨(support B h).1,by simp⟩
 have vsub:On X ∅ 1 v := fun e h=>⟨sub e h,by simp⟩
 have zero (e:Œ n t) (s:e.val⊆U):(v-shadow t b) e=0 :=
  sub_eq_zero.mpr (h7 dj (by omega:t+V.card=k) e s).symm
 obtain ⟨z,h,eq⟩ := mn hk size (div.sub (bH t b))
  (fun e m=>(vsub.sub (bsub.shadow t) e m).1) zero
 refine ⟨z+b,by rw [fR,eq,sub_add_cancel],?_⟩
 intro B nonzero
 by_cases a:b B≠0
 ·exact support _ a
 obtain ⟨i,p⟩ := h B (by simpa [not_not.mp a] using nonzero)
 refine ⟨i,?_⟩
 intro e l g
 exact False.elim (p.not_ge (e.property.ge.trans (card_le_card (subset_inter l g))))
end
end ő.ŗ
end
end
section
section
namespace ő.ŗ
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {R S U:Finset (Fin n)} {x:Fin n}
 {v:Œ n t→ℤ} {a:Finset (Fin n)→ℤ}
open œ
variable {M:ℕ} {X:Finset (Fin n)} {A:Ő n t} {f:Word n t M}
 {z:Œ n k→ℤ} {e:Œ n t}
def form (f:Word n t M) (v:Œ n t→ℤ) := ∑e,(v e:ZMod M)*f e
theorem iW (f:Word n t M) (v w:Œ n t→ℤ):
 form f (v-w)=form f v-form f w := by
 simp [form,sub_mul,sum_sub_distrib]
theorem kM (f:Word n t M) (v:Œ n t→ℤ) (u:ℕ):
 form f (fun e=>(u:ℤ)*v e)=(u:ZMod M)*form f v := by
 simp [form,mul_assoc,mul_sum]
theorem l8 (f:Word n t M) (e:Œ n t):
 form f (dB e)=f e := by
 simp [form,dB]
theorem m1 {ι:Type} (f:Word n t M) (I:Finset ι) (v:ι→Œ n t→ℤ):
 form f (∑i∈I,v i)=∑i∈I,form f (v i) := by
 simp only [form,Finset.sum_apply,Int.cast_sum,sum_mul]
 exact sum_comm
theorem eP (f:Word n t M) (z:Œ n k→ℤ):
 form f (shadow t z)=∑B,(z B:ZMod M)*pair f (covered t {B}) := by
 simp only [form,shadow,moment,Int.cast_sum,sum_mul,sum_filter]
 rw [sum_comm]
 apply sum_congr rfl
 intro B _
 have eq:covered t {B}=univ.filter (fun e:Œ n t=>e.val⊆B.val) := by
  ext e;simp [ũ.ř]
 rw [pair,eq,mul_sum,sum_filter]
 apply sum_congr rfl
 intro e _
 split<;>simp
structure bI (k:ℕ) (X U:Finset (Fin n)) (A:Ő n t) (f:Word n t M):Prop where
 inc:U⊆X
 room:k+t≤(X \ U).card
 ready:∀e:Œ n t,e.val⊆X→¬e.val⊆U→e∈A
 zero:∀B:Œ n k,B.val⊆X→covered t {B}⊆A→pair f (covered t {B})=0
theorem bI.l2 (h:bI k X U A f) (hk:t≤k) (div:Integral k v)
 (inside:∀e,v e≠0→e.val⊆X∧e∈A):form f v=0 := by
 obtain ⟨z,eq,sub⟩ := relative hk h.room h.inc div (fun e b=>(inside e b).1)
 rw [←eq,eP]
 apply sum_eq_zero
 intro B _
 by_cases a:z B=0
 ·simp [a]
 obtain ⟨inc,ok⟩ := sub B a
 have b:covered t {B}⊆A := by
  intro e m
  have u:e.val⊆B.val := by simpa [ũ.ř] using m
  by_cases i:e.val⊆U
  ·exact (inside _ (ok _ u i)).2
  exact h.ready _ (u.trans inc) i
 rw [h.zero _ inc b,mul_zero]
end
end ő.ŗ
end
end
section
section
namespace ő.ŗ
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {R S U:Finset (Fin n)} {x:Fin n}
 {v:Œ n t→ℤ} {a:Finset (Fin n)→ℤ}
open œ
variable {M:ℕ} {X:Finset (Fin n)} {A:Ő n t} {f:Word n t M}
 {z:Œ n k→ℤ} {e:Œ n t}
variable {p:Œ n t→Option (Œ n k)}
def correction (p:Œ n t→Option (Œ n k)) (v:Œ n t→ℤ) (B:Œ n k) :=
 ∑y with p y=some B,v y
def cN (p:Œ n t→Option (Œ n k)) (f:Word n t M) (y:Œ n t) :=
 f y-∑B:Œ n k with p y=some B,pair f (covered t {B})
def b8 (U:Finset (Fin n)) (A:Ő n t) (p:Œ n t→Option (Œ n k))
    (y:Œ n t):Prop :=
 (p y=none∧y.val⊆U∧y∈A)∨
   ∃B,p y=some B∧B.val⊆U∧y.val⊆B.val∧(covered t {B}).erase y⊆A
theorem kV (h:p e=none) (f:Word n t M):cN p f e=f e := by
 simp [cN,h]
theorem iy (p:Œ n t→Option (Œ n k)) (f:Word n t M)
 (v:Œ n t→ℤ):
 form (cN p f) v=form f (v-shadow t (correction p v)) := by
 rw [iW,eP]
 simp only [form,cN,mul_sub,sum_sub_distrib,correction,Int.cast_sum,sum_mul,mul_sum]
 congr 1
 simp only [sum_filter]
 exact sum_comm
theorem d0 (ok:∀y,v y≠0→b8 U A p y)
 (ar:¬(e.val⊆U∧e∈A)):shadow t (correction p v) e=v e := by
 have eq (B:Œ n k) (sub:e.val⊆B.val):
  correction p v B=if p e=some B then v e else 0 := by
  rw [correction,sum_filter,sum_eq_single_of_mem e (mem_univ _)]
  intro y _ ne
  by_cases a:p y=some B
  ·rw [if_pos a]
   by_contra b
   rcases ok y b with ⟨h,_,_⟩|⟨C,h,i,_,l⟩
   ·simp [a] at h
   rw [a] at h
   cases Option.some.inj h
   exact ar ⟨sub.trans i,l (mem_erase.mpr ⟨ne.symm,
    ũ.ř.mpr ⟨B,mem_singleton_self _,sub⟩⟩)⟩
  rw [if_neg a]
 rw [shadow,moment,sum_congr rfl (fun B m=>eq B (mem_filter.mp m).2)]
 by_cases b:v e=0
 ·simp [b]
 rcases ok e b with ⟨_,i,j⟩|⟨B,h,_,s,_⟩
 ·exact False.elim (ar ⟨i,j⟩)
 simp [h,s]
theorem bI.replace (h:bI k X U A f) (hk:t≤k) (div:Integral k v)
 (ok:∀y,v y≠0→b8 U A p y):form (cN p f) v=0 := by
 rw [iy]
 apply h.l2 hk (div.sub (bH _ _))
 intro y m
 have b:y.val⊆U∧y∈A := by_contra fun no=>
  m (sub_eq_zero.mpr (d0 ok no).symm)
 exact ⟨b.1.trans h.inc,b.2⟩
end
end ő.ŗ
end
end
section
section
namespace ő.ŗ
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {R S U:Finset (Fin n)} {x:Fin n}
 {v:Œ n t→ℤ} {a:Finset (Fin n)→ℤ}
open œ
variable {M:ℕ} {X:Finset (Fin n)} {A:Ő n t} {f:Word n t M}
 {z:Œ n k→ℤ} {e:Œ n t}
variable {p:Œ n t→Option (Œ n k)}
def project (R:Finset (Fin n)) (a:Finset (Fin n)→ℤ)
    (p:Œ n t→Option (Œ n k)) (f:Word n t M) (S:Finset (Fin n)) :=
 let u := form (cN p f) (vector a t S)
 if Disjoint S R∧(L k t S.card:ZMod M)*u=0 then u else 0
theorem f6 (R:Finset (Fin n)) (a:Finset (Fin n)→ℤ)
 (p:Œ n t→Option (Œ n k)) (f:Word n t M) (S:Finset (Fin n)):
 (L k t S.card:ZMod M)*project R a p f S=0 := by
 unfold project
 dsimp only
 split
 ·exact ‹_∧_›.2
 exact mul_zero _
theorem bI.recover (test:bI k X U A f) (hk:t≤k)
 (anchor:ϑ R t a) (free:Disjoint e.val R) (none:p e= .none)
 (ok:∀y:Œ n t,y.val⊆R∪e.val→b8 U A p y):
 f e=∑S∈e.val.powerset.erase e.val,project R a p f S := by
 have same (S) (inc:S⊆e.val) (y) (h:vector a t S y≠0):
  b8 U A p y := ok y ((anchor.inside h).trans
   (union_subset_union (Subset.refl _) inc))
 have top := test.replace hk (anchor.top le_rfl e free k) (same e.val (Subset.refl _))
 rw [←anchor.recover e free,iW,l8,kV none,m1] at top
 rw [sub_eq_zero.mp top]
 apply sum_congr rfl
 intro S m
 have sub := mem_powerset.mp (mem_of_mem_erase m)
 have dj := free.mono_left sub
 have le := (card_le_card sub).trans e.property.le
 have c6 := test.replace hk (anchor.integral le_rfl dj le)
  (fun y b=>same S sub y (right_ne_zero_of_mul b))
 rw [kM] at c6
 unfold project
 exact (if_pos ⟨dj,c6⟩).symm
theorem fr (anchor:ϑ R t a) (p:Œ n t→Option (Œ n k))
 (f:Word n t M) (m:project R a p f S≠0):
 Disjoint S R∧∃y:Œ n t,y.val⊆R∪S∧cN p f y≠0 := by
 unfold project at m
 dsimp only at m
 split at m
 ·obtain ⟨y,_,b⟩ := exists_ne_zero_of_sum_ne_zero m
  have ne:vector a t S y≠0 := fun z=>b (by rw [z,Int.cast_zero,zero_mul])
  exact ⟨‹_∧_›.1,y,anchor.inside ne,right_ne_zero_of_mul b⟩
 contradiction
end
end ő.ŗ
end
end
section
section
namespace ő.Ų
open Finset Real Filter Topology Ŗ
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} [DecidableEq β] {A B:Finset β} {i:β}
 {f g:Finset β→Prop} {x u p R:ℝ} {m:ℕ}
def Down (f:Finset β→Prop) := ∀⦃S T⦄,S⊆T→f T→f S
theorem Down.next (d:Down f) (i:β):Down (place i f) :=
 fun _ _ s=>d (insert_subset_insert i s)
variable [Fintype α] [Nonempty α]
def aN (v:α→β) (x:Fin m→α) := univ.image fun i=>v (x i)
def cJ (v:α→β) (m:ℕ) (f:Finset β→Prop) :=
 Ŗ.ϩ fun y:Fin m→α=>f (aN v y)
omit [Fintype α] [Nonempty α] in
theorem mQ (v:α→β) (a:α) (y:Fin m→α):
 aN v (Fin.cons a y:Fin (m+1)→α)=insert (v a) (aN v y) := by
 ext i
 simp only [aN,mem_image,mem_univ,true_and,mem_insert]
 constructor
 ·rintro ⟨j,e⟩
  cases j using Fin.cases with
  | zero=>exact Or.inl (by simpa using e.symm)
  | succ j=>exact Or.inr ⟨j,by simpa using e⟩
 rintro (rfl|⟨j,rfl⟩)
 ·exact ⟨0,by simp⟩
 exact ⟨j.succ,by simp⟩
omit [Nonempty α] in
theorem lG (v:α→β) (m:ℕ) (f:Finset β→Prop):
 cJ v (m+1) f=𝔼 a,cJ v m (place (v a) f) := by
 let e:α×(Fin m→α) ≃ (Fin (m+1)→α) := Fin.consEquiv fun _=>α
 have h := Fintype.expect_equiv e
  (fun z=>bit (place (v z.1) f (aN v z.2)))
  (fun y=>bit (f (aN v y))) (fun z=>by
    change _=bit (f (aN v (Fin.cons z.1 z.2:Fin (m+1)→α)))
    rw [mQ];rfl)
 rw [←univ_product_univ,expect_product] at h
 exact h.symm
theorem mB (v:α ↪ β) (m:ℕ) (f:Finset β→Prop):
 ∑i∈univ.image v,cJ v m (place i f)=
  ((univ.image v).card:ℝ)*cJ v (m+1) f := by
 rw [sum_image v.injective.injOn,card_image_of_injective _ v.injective,card_univ,
  lG,Fintype.expect_eq_sum_div_card]
 have h:(0:ℝ)<Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
 rw [mul_div_cancel₀ _ h.ne']
theorem down_zero (d:Down f) (v:α→β) (m:ℕ):
 cJ v m f≤bit (f ∅) := by
 apply expect_le univ_nonempty
 exact fun _ _=>ϐ (d (empty_subset _))
theorem ng (v:α→β) (m:ℕ) (f:Finset β→Prop):cJ v m f≤1 :=
 Ŗ.lM _
end
end ő.Ų
end
end
section
section
namespace ő.Ų
open Finset Real Filter Topology Ŗ
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} [DecidableEq β] {A B:Finset β} {i:β}
 {f g:Finset β→Prop} {x u p R:ℝ} {m:ℕ}
def extra (N m:ℕ) (R x:ℝ) := (R⁻¹)^m*exp (R*N*x)
theorem kL (N m:ℕ) (hp:0<R) (x:ℝ):
 HasDerivAt (extra N (m+1) R) (N*extra N m R x) x := by
 have h := ((((hasDerivAt_id' x).const_mul (R*N)).exp).const_mul ((R⁻¹)^(m+1)))
 refine HasDerivAt.congr_deriv (f := extra N (m+1) R) h ?_
 unfold extra
 rw [pow_succ]
 field_simp
variable [Fintype α] [Nonempty α]
def cV (v:α ↪ β) (m:ℕ) (R:ℝ) (f:Finset β→Prop) (x:ℝ) :=
 value (univ.image v) f x+extra (univ.image v).card m R x -
  exp ((univ.image v).card*x)*cJ v m f
theorem step (v:α ↪ β) (m:ℕ) (hp:0<R) (f:Finset β→Prop) (x:ℝ):
 HasDerivAt (cV v (m+1) R f)
  (∑i∈univ.image v,cV v m R (place i f) x) x := by
 let S := univ.image v
 have e := ((hasDerivAt_id' x).const_mul (S.card:ℝ)).exp
 have h := ((jV S f x).add (kL S.card m hp x)).sub
  (e.mul_const (cJ v (m+1) f))
 refine HasDerivAt.congr_deriv (f := cV v (m+1) R f) h ?_
 unfold cV
 rw [sum_sub_distrib,sum_add_distrib,←mul_sum,mB,sum_const,nsmul_eq_mul]
 unfold S
 ring
theorem nonneg (v:α ↪ β) (r:1≤R) (m:ℕ) (d:Down f) (z:0≤x):
 0≤cV v m R f x := by
 have rp:0<R := by linarith
 induction m generalizing f x with
 | zero=>
   have le:exp ((univ.image v).card*x)≤extra (univ.image v).card 0 R x := by
    rw [extra,pow_zero,one_mul,exp_le_exp]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) r) z
   exact sub_nonneg.mpr ((mul_le_of_le_one_right (exp_pos _).le (ng _ _ _)).trans
    (le.trans (le_add_of_nonneg_left (li _ _ z))))
 | succ m ih=>
   have grow:MonotoneOn (cV v (m+1) R f) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
     (fun y _=>(step v m rp f y).continuousAt.continuousWithinAt)
     (fun y _=>(step v m rp f y).hasDerivWithinAt)
    exact fun y hy=>sum_nonneg fun i _=>ih (d.next i) (interior_subset hy)
   apply le_trans _ (grow (Set.mem_Ici.mpr (le_refl (0:ℝ))) z z)
   rw [cV,start,mul_zero,exp_zero,one_mul]
   have pos:0≤extra (univ.image v).card (m+1) R 0 := by unfold extra;positivity
   linarith [down_zero d v (m+1)]
theorem nd (v:α ↪ β) (r:1≤R) (m:ℕ) (d:Down f) (z:0≤x):
 cJ v m f≤pr (univ.image v) (tick x) f+extra (Fintype.card α) m R x := by
 have h := nonneg v r m d z
 rw [cV,value,sub_nonneg] at h
 rw [←card_univ,←card_image_of_injective _ v.injective]
 apply (mul_le_mul_iff_right₀ (exp_pos ((univ.image v).card*x))).mp
 rw [mul_add]
 apply h.trans
 apply add_le_add le_rfl
 have rp:0<R := by linarith
 exact le_mul_of_one_le_left (by unfold extra;positivity)
  (one_le_exp_iff.mpr (by positivity))
end
end ő.Ų
end
end
section
section
namespace ő.Ų
open Finset Real Filter Topology Ŗ
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} [DecidableEq β] {A B:Finset β} {i:β}
 {f g:Finset β→Prop} {x u p R:ℝ} {m:ℕ}
theorem bh {γ:Type} [d:DecidableEq γ] {S:Finset γ} {x:γ} (hx:x∉S)
 (p:ℝ) (f:Finset γ→ℝ):
 ž.mean (insert x S) p f=
  (1-p)*ž.mean S p f+p*ž.mean S p (fun D=>f (insert x D)) := by
 rw [show d=(fun a b=>Classical.propDecidable (a=b)) from Subsingleton.elim _ _]
 exact ž.bh hx p f
theorem bV (h:Disjoint A B) (p:ℝ) (f:Finset β→Prop):
 ž.mean A p (fun U=>pr B p (fun V=>f (U∪V)))=pr (A∪B) p f := by
 induction A using Finset.induction_on generalizing f with
 | empty=>simp [ž.mean,atom]
 | @insert i A out ih=>
   obtain ⟨no,d⟩ := disjoint_insert_left.mp h
   rw [bh out,insert_union,ϖ (by simp [out,no]),ih d f]
   simp only [insert_union]
   congr 2
   exact ih d (place i f)
theorem restrict (hp:0≤p) (hp':p≤1) (d:Down f) (s:A⊆B):
 pr B p f≤pr A p f := by
 have a := bV (show Disjoint (B \ A) A from sdiff_disjoint) p f
 rw [sdiff_union_of_subset s] at a
 rw [←a]
 apply le_trans _ (ž.constant (B \ A) p (pr A p f)).le
 exact ž.mono hp hp' fun U _=>Ź hp hp' fun V _=>d subset_union_right
omit [DecidableEq β] in
theorem exchange [Fintype α] [Nonempty α] (A:Finset β) (p:ℝ) (g:α→Finset β→Prop):
 (𝔼 y,pr A p (g y))=ž.mean A p (fun U=>Ŗ.ϩ fun y=>g y U) := by
 simp only [←ž.indicator,ž.mean,Ŗ.ϩ,bit,expect_sum_comm,mul_expect]
theorem compose [Fintype α] [Nonempty α] (hp:0≤p) (hp':p≤1)
 (d:Disjoint A B) (f:Finset β→Prop) (v:α→Finset β)
 (h:∀U,Ŗ.ϩ (fun y=>f (U∪v y))≤pr B p (fun V=>f (U∪V))+u):
 (𝔼 y,pr A p (fun U=>f (U∪v y)))≤pr (A∪B) p f+u := by
 rw [exchange]
 apply (ž.mono hp hp' (g := fun U=>pr B p (fun V=>f (U∪V))+u)
  (fun U _=>h U)).trans_eq
 rw [ž.plus,ž.constant,bV d]
theorem nf {ι:Type} [Fintype ι] [DecidableEq ι] (V:ι→Type)
 [∀i,Fintype (V i)] [∀i,Nonempty (V i)] (i:ι) (f:((i:ι)→V i)→ℝ):
 (𝔼 y,f y)=𝔼 y,𝔼 z,f (Function.update y i z) := by
 let e:(((j:ι)→V j)×V i) ≃ (((j:ι)→V j)×V i) :=
  { toFun := fun x=>(Function.update x.1 i x.2,x.1 i)
    invFun := fun x=>(Function.update x.1 i x.2,x.1 i)
    left_inv := by intro z;simp
    right_inv := by intro z;simp}
 have a := Fintype.expect_equiv e
  (fun z=>f (Function.update z.1 i z.2)) (fun z=>f z.1) (fun _=>rfl)
 rw [←univ_product_univ,expect_product,expect_product] at a
 simpa only [Fintype.expect_const] using a.symm
end
end ő.Ų
end
end
section
section
namespace ő.Ų
open Finset Real Filter Topology Ŗ
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} [DecidableEq β] {A:Finset β} {i:β}
 {f g:Finset β→Prop} {x u p R:ℝ} {m:ℕ}
variable {n k t:ℕ} {K:Ő n k} {S:Ő n t} {e:Œ n t} {F:Ő n k→Prop}
def label (k:ℕ) (e:Œ n t):Candidate k e ↪ Œ n k := ⟨Subtype.val,Subtype.val_injective⟩
def ae (S:Ő n t) (y:Lists n k t m) :=
 S.biUnion fun e=>aN (label k e) (y e)
def cf (ht:t≤k) (K:Ő n k) (S:Ő n t) :=
 K.filter fun T=>ϥ.root ht T∈S
theorem gq (ht:t≤k) (e:Œ n t):Fintype.card (Candidate k e)=B n k t :=
 (Fintype.card_congr (ϥ.mr ht e)).trans (Fintype.card_fin _)
theorem kC (ht:t≤k) (K:Ő n k) (e:Œ n t):
 cf ht K {e}⊆univ.image (label k e) := by
 intro T m
 have eq := mem_singleton.mp (mem_filter.mp m).2
 exact mem_image.mpr ⟨⟨T,eq▸ϥ.mC ht T⟩,mem_univ _,rfl⟩
theorem iU (ht:t≤k) (K:Ő n k) (ofree:e∉S):
 cf ht K {e}∪cf ht K S=cf ht K (insert e S)∧
  Disjoint (cf ht K {e}) (cf ht K S) := by
 constructor
 ·ext T
  simp [cf,and_or_left]
 apply disjoint_left.mpr
 intro T m i
 exact ofree ((mem_singleton.mp (mem_filter.mp m).2)▸(mem_filter.mp i).2)
theorem ju (y:Lists n k t m) (ofree:e∉S) (a:Fin m→Candidate k e):
 ae (insert e S) (Function.update y e a)=aN (label k e) a∪ae S y := by
 rw [ae,biUnion_insert,Function.update_self]
 congr 1
 apply biUnion_congr rfl
 intro f j
 rw [Function.update_of_ne (show f≠e from fun h=>ofree (h▸j))]
theorem g4 (ht:t≤k) (hn:k≤n) (K:Ő n k) (m:ℕ)
 (rp:1≤R) (z:0≤x) (S:Ő n t) (d:Down F):
 Ŗ.ϩ (fun y:Lists n k t m=>F (ae S y))≤
  pr (cf ht K S) (tick x) F+S.card*extra (B n k t) m R x := by
 have letters (e:Œ n t):Nonempty (Candidate k e) := by
  apply Fintype.card_pos_iff.mp
  rw [gq ht]
  exact Nat.choose_pos (by unfold ő.d;omega)
 have ready:Nonempty (Lists n k t m) :=
  ⟨fun e _=>(letters e).some⟩
 induction S using Finset.induction_on generalizing F with
 | empty=>
   simp [cf,Ŗ.ϩ,ae,bit]
   exact expect_le (Finset.univ_nonempty (α := Lists n k t m)) fun _ _=>le_rfl
 | @insert e S out ih=>
   let E := cf ht K {e}
   let err := extra (B n k t) m R x
   have one (y:Lists n k t m):
    (𝔼 a,bit (F (ae (insert e S) (Function.update y e a))))≤
    pr E (tick x) (fun U=>F (U∪ae S y))+err := by
    let g := fun U=>F (U∪ae S y)
    have dec:Down g := fun _ _ s=>d (union_subset_union s (Subset.refl _))
    simp_rw [ju y out]
    apply (nd (label k e) rp m dec z).trans
    rw [gq ht]
    exact add_le_add (restrict (br z) (bB x) dec (kC ht K e)) le_rfl
   obtain ⟨eq,dis⟩ := iU ht K out
   have h := compose (br z) (bB x) dis F (ae S (m := m))
    (u := S.card*err) (fun U=>ih (fun _ _ s=>d (union_subset_union (Subset.refl U) s)))
   rw [Ŗ.ϩ,nf (fun f:Œ n t=>Fin m→Candidate k f) e]
   apply (expect_le_expect (s := univ) (fun y _=>one y)).trans
   rw [expect_add_distrib,Fintype.expect_const,card_insert_of_notMem out,Nat.cast_add,
    Nat.cast_one,add_mul,one_mul,←add_assoc]
   rw [←eq]
   exact add_le_add h le_rfl
theorem hM (ht:t≤k) (hn:k≤n) (K:Ő n k) (m:ℕ)
 (rp:1≤R) (z:0≤x) (d:Down F):
 Ŗ.ϩ (fun y:Lists n k t m=>F (seen y))≤
  pr K (tick x) F+N n t*extra (B n k t) m R x := by
 have a := g4 ht hn K m rp z univ d
 rw [card_univ,aG,show cf ht K univ=K by simp [cf]] at a
 exact a
end
end ő.Ų
end
end
section
section
namespace ő.Ŗ
open Finset
open scoped BigOperators Classical
noncomputable section
variable {n k t:ℕ}
theorem cQ (hn:k≤n) (t:ℕ):0<B n k t :=
 Nat.choose_pos (Nat.sub_le_sub_right hn t)
end
end ő.Ŗ
end
end
section
section
namespace ő.Ŗ
open Finset Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t h m C l D κ J K u:ℕ} {F:Ő n k}
theorem fY (ht:1≤t): ∀ᶠ n:ℕ in atTop,n≤N n t^2 := by
 filter_upwards [eventually_ge_atTop (2*t+4)] with n hn
 have h:n-t≤N n t := by
  have := cG (n-t) t ht
  rwa [Nat.sub_add_cancel (by omega:t≤n)] at this
 exact (show n≤2*N n t by omega).trans (by
  rw [sq];exact Nat.mul_le_mul_right _ (by omega))
theorem hK (hk:t<k) (ht:1≤t):
 ∀ᶠ n in atTop,dn t n≤B n k t := by
 filter_upwards [(gh hk ht 1).eventually (gt_mem_nhds zero_lt_one),
  eventually_ge_atTop k] with n h kn
 rw [pow_one] at h
 exact (div_le_iff₀ (Nat.cast_pos.mpr (cQ kn t):(0:ℝ)<B n k t)).mp h.le
  |>.trans_eq (one_mul _)
end
end ő.Ŗ
end
end
section
section
namespace ő.Ų
open Finset Real Filter Topology Ŗ
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} [DecidableEq β] {A B:Finset β} {i:β}
 {f g:Finset β→Prop} {x u p R:ℝ} {m:ℕ}
variable {n k t q κ:ℕ} {K:Ő n k} {F:Ő n k→Prop}
def speed (t q κ:ℕ) := exp ((((t:ℝ)+(q+1))+1)*κ)
theorem jS (t q:ℕ) (kp:1≤κ):2≤ speed t q κ := by
 have a:(1:ℝ)≤κ := by exact_mod_cast kp
 unfold speed
 exact le_trans (by nlinarith:(2:ℝ)≤(((t:ℝ)+(q+1))+1)*κ+1) (add_one_le_exp _)
theorem nq (ht:t<k) (tp:1≤t):
 ∀ᶠ n:ℕ in atTop,log n≤2*ő.B n k t := by
 filter_upwards [fY tp,hK ht tp,eventually_ge_atTop 1] with n h j pos
 have eq:(n:ℝ)≤(N n t:ℝ)^2 := by exact_mod_cast h
 have a := log_le_log (Nat.cast_pos.mpr pos) eq
 rw [log_pow,Nat.cast_ofNat] at a
 unfold dn at j
 linarith
theorem Ş (pn:1≤n) (sz:n≤2^(κ*m)) (q:ℕ)
 (budget:speed t q κ*ő.B n k t*x=log n):
 N n t*extra (ő.B n k t) m (speed t q κ) x≤((n:ℝ)^(q+1))⁻¹ := by
 let v := (((t:ℝ)+(q+1))+1)*κ
 have pay:((t:ℝ)+((q+1:ℕ):ℝ))*log n≤(m:ℝ)*v-log n := by
  unfold v
  push_cast
  linarith [mul_le_mul_of_nonneg_left (ũ.lm pn sz)
   (show 0≤((t:ℝ)+(q+1))+1 by positivity)]
 have eq:extra (ő.B n k t) m (speed t q κ) x=exp (-((m:ℝ)*v-log n)) := by
  rw [extra,budget]
  change (exp v)⁻¹ ^m*_=_
  rw [←exp_neg,←exp_nat_mul,←exp_add]
  congr 1
  ring
 rw [eq,mul_comm]
 exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_pow n t:
  (N n t:ℝ)≤n^t) (exp_pos _).le).trans (œ.b2 pn t (q+1) pay)
theorem jw (pn:2≤n) (hn:k≤n) (ht:t≤k)
 (R:ℝ) (rp:1≤R) (z:0≤x) (d:Down F)
 (Š:N n t*extra (ő.B n k t) m R x≤((n:ℝ)^(q+1))⁻¹)
 (bs:pr K (tick x) F≤((n:ℝ)^(q+1))⁻¹):
 n^q*(univ.filter fun y:Lists n k t m=>F (seen y)).card≤
   Fintype.card (Lists n k t m) := by
 have a := (hM ht hn K m rp z d).trans (add_le_add bs Š)
 have pos:0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
 have b:Ŗ.ϩ (fun y:Lists n k t m=>F (seen y))≤((n:ℝ)^q)⁻¹ := by
  apply a.trans
  rw [←two_mul]
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast pn:(2:ℝ)≤n) (by positivity:
   0≤((n:ℝ)^(q+1))⁻¹)).trans_eq
  rw [pow_succ]
  field_simp
 have ne:Nonempty (Lists n k t m) := by
  refine ⟨fun e _=>Classical.choice (Fintype.card_pos_iff.mp ?_)⟩
  rw [gq ht]
  exact cQ hn _
 have size:0<(Fintype.card (Lists n k t m):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
 rw [jY,div_le_iff₀ size,←div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm] at b
 exact_mod_cast b
end
end ő.Ų
end
end
section
section
namespace ő.Ų
open Finset Real Filter Topology Ŗ
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} [DecidableEq β] {A B:Finset β} {i:β}
 {f g:Finset β→Prop} {x u p R:ℝ} {m:ℕ}
variable {n k t q κ:ℕ} {K:Ő n k} {F:Ő n k→Prop}
open ŕ Ŝ œ
theorem transfer (ht:t<k) (tp:1≤t) (kp:1≤κ) (q:ℕ):
 ∃δ:ℝ,0<δ∧ ∀ᶠ n:ℕ in atTop,∃p:ℝ,
  0≤p∧p≤1∧p*ő.B n k t≤log n∧δ*log n≤p*ő.B n k t∧
  ∀(K:Ő n k) (F:Ő n k→Prop),
   (∀⦃U V⦄,U⊆V→F U→F V)→
   pr K p (fun Y=>¬F Y)≤((n:ℝ)^(q+1))⁻¹ →aj t κ q F := by
 let R := speed t q κ
 have a:2≤R := jS _ _ kp
 have rp:0<R := by linarith
 refine ⟨1/(2*R),by positivity,?_⟩
 filter_upwards [nq ht tp,eventually_ge_atTop 2,eventually_ge_atTop k] with n big pn kn
 let b := (ő.B n k t:ℝ)
 have bp:0<b := Nat.cast_pos.mpr (cQ kn t)
 let x := log n/(R*b)
 have xp:0≤x := div_nonneg (log_natCast_nonneg _) (by positivity)
 have xl:x≤1 := (div_le_one (by positivity:0<R*b)).mpr
  (big.trans (mul_le_mul_of_nonneg_right a bp.le))
 have eq:R*b*x=log n := mul_div_cancel₀ _ (by positivity)
 refine ⟨tick x,br xp,bB _,?_,?_,?_⟩
 ·apply (mul_le_mul_of_nonneg_right (fk x) bp.le).trans
  nlinarith [mul_le_mul_of_nonneg_right a (mul_nonneg bp.le xp)]
 ·apply le_trans _ (mul_le_mul_of_nonneg_right (dI xp xl) bp.le)
  rw [←eq]
  exact le_of_eq (by field_simp)
 intro K F mono bs m sz
 have b := jw (F := fun Y=>¬F Y) pn kn ht.le R (by linarith) xp (fun _ _ s z h=>z (mono s h))
  (Ş (by omega) sz q eq) bs
 convert b using 3
 congr 1
theorem gx (ht:t<k) (tp:1≤t) (M:ℕ) [NeZero M]
 {c:ℝ} (cp:0<c) (cs:c≤1):
 ∀ᶠ h:ℕ in atTop,∀β ξ:ℝ,0<β→0<ξ→∀κ q:ℕ,1≤κ→
 ∀ᶠ n:ℕ in atTop,∀(tiles:Finset (Ő n t)) (A P:Ő n t) (K:Ő n k)
  (D:ℝ),Ŕ tiles→Shape h tiles→(∀T∈tiles,T⊆A)→
  (∀e∈A,∃T∈tiles,e∈T)→aJ M tiles A P K c D→
  β*ő.B n k t≤D→aj t κ q (dg M tiles A K ξ (c/16)) := by
 filter_upwards [e8 ht tp M cp cs] with h det
 intro β ξ bp xp κ q kp
 obtain ⟨δ,dp,get⟩ := transfer ht tp kp q
 filter_upwards [get,det (β*δ) ξ (by positivity) xp (q+1)] with n ż good
 intro tiles A P K D sep sh sub cover dense size
 obtain ⟨p,pp,pl,ps,big,z⟩ := ż
 apply z K _ (fun _ _ i=>iI i)
 apply good tiles A P K D p sep sh sub cover dense pp pl ps
 linarith [mul_le_mul_of_nonneg_left big bp.le,mul_le_mul_of_nonneg_left size pp]
end
end ő.Ų
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
open Extension ť
variable {F:Ő n k} {C:ℕ}
def bq (k C:ℕ) := 2*C*2^k
theorem jF (P V A:Ő n t) (F:Ő n k)
 (s:P⊆A) (e:Œ n t):
 (options P F e).card≤(options (P∩V) F e).card+
   degree (bS k ((A \ V).erase e)) e.val := by
 let W := options P F e \ options (P∩V) F e
 have b:W.card≤degree (bS k ((A \ V).erase e)) e.val := by
  apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ h=>Subtype.ext h)
  intro T m
  obtain ⟨a,z⟩ := mem_sdiff.mp m
  obtain ⟨_,out,inc,live⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨?_,inc⟩
  by_contra Ϟ
  apply z
  refine mem_filter.mpr ⟨mem_univ _,out,inc,?_⟩
  intro f j
  apply or_iff_not_imp_left.mpr
  intro ne
  have p := (live _ j).resolve_left ne
  exact mem_inter.mpr ⟨p,by_contra fun h=>Ϟ (mem_biUnion.mpr
   ⟨f,mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨s p,h⟩⟩,mem_filter.mpr ⟨mem_univ _,j⟩⟩)⟩
 have z:(options P F e).card-(options (P∩V) F e).card≤W.card := le_card_sdiff _ _
 omega
theorem lv (ht:t<k) (s:P⊆A) (m:ϵ C P F e)
 (loss:bq k C*delta (t-1) (A \ V)≤n):ϵ (2*C) (P∩V) F e := by
 let R := (A \ V).erase e
 have small:delta (t-1) R≤delta (t-1) (A \ V) :=
  Finset.sup_le fun u _=>(degree_mono (erase_subset _ _) u.val).trans (Ť _ _)
 have d:2*C*degree (bS k R) e.val≤n^ő.d k t := by
  apply (Nat.mul_le_mul_left _ (cI.kc k (show e∉R from notMem_erase _ _))).trans
  have a := gd (k := k-1) e (by omega)
  calc
   _=degree (univ:Ő n (k-1)) e.val*(bq k C*delta (t-1) R) := by
    unfold bq
    ring
   _≤n^(k-1-t)*n := Nat.mul_le_mul a ((Nat.mul_le_mul_left _ small).trans loss)
   _=_ := by rw [←pow_succ,show k-1-t+1=ő.d k t by unfold ő.d;omega]
 have z := Nat.mul_le_mul_left (2*C) (jF P V A F s e)
 rw [Nat.mul_add] at z
 unfold ϵ at*
 unfold R at d
 rw [Nat.mul_assoc] at z
 omega
theorem mA (k:ℕ) (cp:1≤C):0<bq k C := by unfold bq;positivity
theorem lk {Y:Ő n k} (free:Disjoint K F)
 (sub:Y⊆K) (bt:covered t Y⊆V):Y⊆Ű V F :=
 fun T h=>mem_filter.mpr ⟨mem_univ _,disjoint_left.mp free (sub h),
  fun _ m=>bt (ũ.ř.mpr ⟨T,h,m⟩)⟩
end
end ő.Ŝ
end
end
section
section
namespace ő.Ž
open Finset ϥ
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Ő n k}
open Ř ŕ ť Ϫ Extension œ Filter Ŝ
variable {D C κ p h:ℕ} {G A:Ő n t} {F Y:Ő n k}
 {tiles:Finset (Ő n t)} {α c C₀ β ξ:ℝ}
def cB (k:ℕ) (tiles:Finset (Ő n t)) (A:Ő n t)
    (α ξ C₀:ℝ) :=
 aF A α∧∀S V,ac tiles S A V→(delta (t-1) (A \ V):ℝ)≤ξ*n→
  ∃L:ℝ,0<L∧a7 (modulus k) k S V α L∧Closed V α L C₀
def cU (D C h:ℕ) (α β c ξ C₀:ℝ) (G:Ő n t) (F:Ő n k)
    (tiles:Finset (Ő n t)) (A:Ő n t) :=
 Ŕ tiles∧Shape h tiles∧(∀T∈tiles,T⊆A)∧
 (∀e∈A,∃T∈tiles,e∈T)∧cB k tiles A α ξ C₀∧
 ∃P⊆A,∃Z:Ő n t,∃M:Finset (Finset (Fin n)),
  Ϸ D t M∧D*delta (t-1) Z≤n∧
  (∀e∈G,ef M e.val→e∉Z→ϵ C P F e)∧
  ∃K:Ő n k,Disjoint K F∧∃d:ℝ,β*B n k t≤d∧
   aJ (modulus k) tiles A P K c d
theorem fG (ht:t<k) (tp:1≤t)
 (cp:0<c) (cs:c≤1):
 ∀ᶠ h:ℕ in atTop,∀β ξ:ℝ,0<β→0<ξ→∀κ p,1≤κ→
  ∀ᶠ n:ℕ in atTop,∀D C α C₀,(bq k C:ℝ)*ξ≤1→
  ∀(G:Ő n t) (F:Ő n k) (tiles:Finset (Ő n t)) (A:Ő n t),
  cU D C h α β c ξ C₀ G F tiles A→
   aj t κ p (fA D (2*C) h α (c/16) C₀ G F tiles A) := by
 filter_upwards [Ų.gx ht tp (modulus k) cp cs] with h sample
 intro β ξ bp xp κ p kp
 filter_upwards [sample β ξ bp xp κ p kp] with n get
 rintro D C α C₀ pay G F tiles A ⟨sep,sh,sub,cover,check,
  P,inc,Z,M,low,few,menus,K,free,d,bd,test⟩
 have ok := get tiles A P K d sep sh sub cover test bd
 refine ok.mono ?_
 rintro Q ⟨V,v,S,keep,cov,size,Y,y,q,within,z,zp,deg,det⟩
 have budget:bq k C*delta (t-1) (A \ V)≤n := by
  have Š:(bq k C:ℝ)*delta (t-1) (A \ V)≤n := (mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (bq k C))).trans
   (by rw [←mul_assoc];exact mul_le_of_le_one_left (Nat.cast_nonneg _) pay)
  exact_mod_cast Š
 refine ⟨V,v,S,keep.ar,fun _ m _ i=>sep _ (keep.kept_sub m) _ (keep.kept_sub i),
  fun _ m=>sh _ (keep.kept_sub m),keep.inc,cov,check.2 S V keep size,?_,
  P∩V,Z,M,low,few,?_,Y,q,inter_subset_right,
  test.free.symm.mono inter_subset_left (ũ.aK y),lk free y within,z,zp,deg,det⟩
 ·intro i m
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ v))).trans (check.1 i m)
 intro e a live out
 exact lv ht inc (menus _ (mem_sdiff.mp a).1 live out) budget
theorem gk (ht:t<k) (tp:1≤t)
 (cp:0<c) (cs:c≤1) (bp:0<C₀):
 ∀ᶠ h:ℕ in atTop,Admissible h k t 1→∀α β ξ:ℝ,0<α→0<β→0<ξ→
  ∀κ p,1≤κ→ ∀ᶠ n:ℕ in atTop,∀D C,(bq k C:ℝ)*ξ≤1→
  ∀(G:Ő n t) (F:Ő n k) (tiles:Finset (Ő n t)) (A:Ő n t),
  cU D C h α β c ξ C₀ G F tiles A→fD D (2*C) κ p G F tiles A := by
 filter_upwards [fG ht tp cp cs,
  dZ ht tp (by positivity:0<c/16) bp] with h one two
 intro adm α β ξ ap vp xp κ p kp
 filter_upwards [one β ξ vp xp κ p kp,two adm α ap] with n l r
 intro D C Š G F tiles A dense
 exact r D (2*C) κ p G F tiles A (l D C α C₀ Š G F tiles A dense)
end
end ő.Ž
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
open Pattern ť Extension
variable {C J:ℕ} {T:Œ n k} {B:Ő n t} {F:Ő n k}
def ay (r:ℕ) (tiles:Finset (Ő n t)) (X:Ő n t) :=
 X.filter fun e=>(expand tiles {e}∩X).card≤r
theorem dJ (r:ℕ) (tiles:Finset (Ő n t)) (X:Ő n t):
 ay r tiles X⊆X := filter_subset _ _
theorem eM (k:ℕ) (tiles:Finset (Ő n t)) (X:Ő n t):
 cc k tiles (ay (b k t) tiles X) := by
 intro T m
 rcases eq_empty_or_nonempty (T∩ay (b k t) tiles X) with z|ne
 ·rw [z,card_empty];exact Nat.zero_le _
 obtain ⟨e,s⟩ := ne
 obtain ⟨i,u⟩ := mem_inter.mp s
 have inc:T⊆expand tiles {e} := fun x h=>mem_union_right _ (mem_biUnion.mpr
  ⟨T,mem_filter.mpr ⟨m,not_disjoint_iff.mpr ⟨_,mem_singleton_self _,i⟩⟩,h⟩)
 exact (card_le_card (inter_subset_inter inc (dJ _ _ _))).trans (mem_filter.mp u).2
theorem gS (e:Œ n t) (h:e∈W):expand tiles {e}⊆expand tiles W := by
 have a := singleton_subset_iff.mpr h
 exact union_subset_union a (biUnion_subset_biUnion_of_subset_left _ fun T m=>
  mem_filter.mpr ⟨(mem_filter.mp m).1,fun d=>(mem_filter.mp m).2 (d.mono_left a)⟩)
theorem k9 (r:ℕ) (x:Œ n t) (out:x∉expand tiles W) (X:Ő n t)
 (m:e∈W):
 e∈ay r tiles (insert x X)↔e∈ay r tiles X := by
 have no:x∉expand tiles {e} := fun j=>out (gS e m j)
 have ne:e≠x := fun h=>out (mem_union_left _ (h▸m))
 have eq:expand tiles {e}∩insert x X=expand tiles {e}∩X := by
  ext y
  by_cases h:y=x<;>simp [h,no]
 simp [ay,eq,ne]
theorem success (r:ℕ) (size:W.card≤r) (X:Ő n t) (inc:W⊆X)
 (no:Disjoint (expand tiles W \ W) X):
 W⊆ay r tiles X := by
 intro e h
 refine mem_filter.mpr ⟨inc h,(card_le_card ?_).trans size⟩
 intro y m
 obtain ⟨a,z⟩ := mem_inter.mp m
 exact by_contra fun out=>disjoint_left.mp no
  (mem_sdiff.mpr ⟨gS e h a,out⟩) z
def ϩ (k t h:ℕ) (p:ℝ) := p^b k t*(1-p)^((1+h^t)*b k t)
theorem mD (k:ℕ) (sep:Ŕ tiles) (sh:Shape h tiles)
 (hp:0≤p) (hp':p≤1) (sub:W⊆A) (size:W.card≤b k t):
 ϩ k t h p≤pr A p (fun X=>W⊆ay (b k t) tiles X) := by
 let R := (expand tiles W \ W)∩A
 have eM:R.card≤(1+h^t)*b k t :=
  (card_le_card (inter_subset_left.trans sdiff_subset)).trans
    ((Ϥ sep (fun _ m=>ϓ sh m) _).trans (Nat.mul_le_mul_left _ size))
 let f := fun X=>W⊆X
 let g := fun X=>Disjoint R X
 apply le_trans _ (Ź hp hp' (f := fun X=>f X∧g X) ?_)
 ·rw [au A p f g ?_]
  ·unfold f g
   rw [ϊ.ce p sub,eo.ca p (show R⊆A from inter_subset_right)]
   exact mul_le_mul (pow_le_pow_of_le_one hp hp' size)
    (pow_le_pow_of_le_one (by linarith) (by linarith) eM)
    (pow_nonneg (by linarith) _) (pow_nonneg hp _)
  intro x _
  by_cases m:x∈W
  ·have no:x∉R := fun i=>(mem_sdiff.mp (mem_inter.mp i).1).2 m
   exact Or.inr fun X=>by simp [g,disjoint_insert_right,no]
  exact Or.inl fun X=>⟨fun s y a=>(mem_insert.mp (s a)).resolve_left
   (fun h=>m (h▸a)),fun s=>s.trans (subset_insert _ _)⟩
 intro X x m
 exact success _ size X m.1 (disjoint_left.mpr fun i h j=>
  disjoint_left.mp m.2 (mem_inter.mpr ⟨h,x j⟩) j)
theorem ml (k:ℕ) (tiles:Finset (Ő n t)) (hp:0≤p) (hp':p≤1)
 (sub:W⊆A) (size:W.card≤b k t):
 1-b k t*p≤pr A p (fun X=>Disjoint W (ay (b k t) tiles X)) := by
 apply le_trans _ (Ź hp hp' (f := fun X=>Disjoint W X)
  (fun X _ z=>z.mono_right (dJ _ _ _)))
 rw [eo.ca p sub,sub_eq_add_neg 1 p]
 apply le_trans _ (one_add_mul_le_pow (by linarith:(-2:ℝ)≤ -p) W.card)
 linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size:(W.card:ℝ)≤b k t) hp]
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
open Pattern ť Extension
variable {C J:ℕ} {T:Œ n k} {B:Ő n t} {F:Ő n k}
def others (e:Œ n t) (T:Œ n k) := (covered t {T}).erase e
def ϧ (A:Ő n t) (F:Ő n k) (e:Œ n t) :=
 univ.filter fun T=>T∉F∧e.val⊆T.val∧others e T⊆A
theorem bo (A:Ő n t) (F:Ő n k) (e:Œ n t):
 (ϧ A F e).card=(options A F e).card := by
 symm
 apply card_bij (fun U _=>U.val)
 ·intro U h
  obtain ⟨_,m,j,z⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_univ _,m,j,?_⟩
  intro g a
  obtain ⟨ne,hg⟩ := mem_erase.mp a
  obtain ⟨T,w,s⟩ := ũ.ř.mp hg
  exact (z g ((mem_singleton.mp w)▸s)).resolve_left ne
 ·exact fun _ _ _ _ h=>Subtype.ext h
 intro T h
 obtain ⟨_,i,j,z⟩ := mem_filter.mp h
 exact ⟨⟨T,j⟩,mem_filter.mpr ⟨mem_univ _,i,j,fun g a=>or_iff_not_imp_left.mpr fun ne=>
  z (mem_erase.mpr ⟨ne,ũ.ř.mpr ⟨T,mem_singleton_self _,a⟩⟩)⟩,rfl⟩
theorem cm (F:Ő n k) (m:e∈A):
 ϧ A F e=Ŗ.star (Ű A F) e := by
 ext T
 simp only [ϧ,Ŗ.star,Ű,mem_filter,mem_univ,true_and]
 constructor
 ·rintro ⟨out,sub,o⟩
  refine ⟨⟨out,fun f h=>?_⟩,sub⟩
  by_cases ne:f=e
  ·exact ne▸m
  exact o (mem_erase.mpr ⟨ne,ũ.ř.mpr ⟨T,mem_singleton_self _,h⟩⟩)
 rintro ⟨⟨out,o⟩,s⟩
 refine ⟨out,s,?_⟩
 intro f h
 obtain ⟨U,mU,r⟩ := ũ.ř.mp (mem_of_mem_erase h)
 exact o _ ((mem_singleton.mp mU)▸r)
def c9 (b:Bool) (P:Ő n t) (e:Œ n t) (T:Œ n k):Prop :=
 if b then others e T⊆P else Disjoint (others e T) P
def event (b₀:Bool) (tiles:Finset (Ő n t)) (e:Œ n t)
    (T:Œ n k) (X:Ő n t) := c9 b₀ (ay (b k t) tiles X) e T
def bm (tiles:Finset (Ő n t)) (e:Œ n t) (T:Œ n k) :=
 expand tiles (others e T)
theorem j6 (sep:Ŕ tiles) (sh:Shape h tiles)
 (e:Œ n t) (T:Œ n k):
 (bm tiles e T).card≤(1+h^t)*b k t :=
 (Ϥ sep (fun _ z=>ϓ sh z) _).trans
   (Nat.mul_le_mul_left _ ((card_le_card (erase_subset _ _)).trans (aU _ _)))
theorem g8 {α ι:Type} [d:DecidableEq α] {I:Finset ι}
 {S:ι→Finset α} {P:ι→Finset α→Prop}
 (h:∀i∈I,∀x∉S i,∀X,P i (insert x X)↔P i X):
 d1 I S P := by
 rw [show d=(fun a b=>Classical.propDecidable (a=b)) from Subsingleton.elim _ _] at h
 exact h
theorem cz (b₀:Bool) (K:Ő n k) (tiles:Finset (Ő n t)) (e:Œ n t):
 d1 K (bm tiles e) (event b₀ tiles e) := by
 apply g8
 intro T _ x no X
 have a {y} (i:y∈others e T) := k9 (b k t) x no X i
 cases b₀
 ·simp only [event,c9,Bool.false_eq_true,ite_false,disjoint_left]
  exact ⟨fun z y i j=>z i ((a i).mpr j),fun z y i j=>z i ((a i).mp j)⟩
 exact ⟨fun z y i=>(a i).mp (z i),fun z y i=>(a i).mpr (z i)⟩
theorem gj {x:Œ n t} (m:x∈expand tiles W):
 ∃f∈expand tiles {x},f∈W := by
 rcases mem_union.mp m with i|i
 ·exact ⟨x,mem_union_left _ (mem_singleton_self _),i⟩
 obtain ⟨T,j,v⟩ := mem_biUnion.mp i
 obtain ⟨k,d⟩ := mem_filter.mp j
 obtain ⟨f,w,s⟩ := not_disjoint_iff.mp d
 exact ⟨f,mem_union_right _ (mem_biUnion.mpr ⟨T,mem_filter.mpr
  ⟨k,not_disjoint_iff.mpr ⟨x,mem_singleton_self _,v⟩⟩,s⟩),w⟩
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
open Pattern ť Extension
variable {C J:ℕ} {T:Œ n k} {B:Ő n t} {F:Ő n k}
theorem m9 {α ι:Type} {I:Finset ι} {S:ι→Finset α} {x:α} {i:ι}:
 i∈aQ I S x↔i∈I∧x∈S i := mem_filter
theorem ku (ht:t<k) (hn:2*k≤n) (A:Ő n t) (F:Ő n k)
 (sep:Ŕ tiles) (sh:Shape h tiles) (e x:Œ n t):
 n*(aQ (ϧ A F e) (bm tiles e) x).card≤
   (1+h^t)*(2*ő.d k t)*ő.B n k t := by
 let W := (expand tiles {x}).erase e
 have sub:aQ (ϧ A F e) (bm tiles e) x⊆W.biUnion (Ŗ.ϫ univ e) := by
  intro T z
  obtain ⟨i,u⟩ := m9.mp z
  obtain ⟨f,m,a⟩ := gj u
  obtain ⟨ne,b⟩ := mem_erase.mp a
  obtain ⟨U,iu,ft⟩ := ũ.ř.mp b
  exact mem_biUnion.mpr ⟨f,mem_erase.mpr ⟨ne,m⟩,mem_filter.mpr
   ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp i).2.2.1⟩,(mem_singleton.mp iu)▸ft⟩⟩
 have size:W.card≤1+h^t := (card_le_card (erase_subset _ _)).trans
  ((Ϥ sep (fun _ m=>ϓ sh m) _).trans_eq (by simp))
 have one (f) (i:f∈W):n*(Ŗ.ϫ (univ:Ő n k) e f).card≤
  2*ő.d k t*ő.B n k t := by
  have eq:(Ŗ.ϫ (univ:Ő n k) e f).card=aX (univ:Ő n k) e f := by
   simp only [Ŗ.ϫ,Ŗ.star,filter_filter,aX]
  rw [eq]
  apply (Nat.mul_le_mul_right _ (show n≤2*(n-t) by omega)).trans
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left 2 (dW _ (mem_erase.mp i).1.symm ht
   (by omega))).trans_eq (by ring)
 apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
 rw [mul_sum]
 apply (sum_le_sum one).trans
 rw [sum_const,Nat.nsmul_eq_mul,←Nat.mul_assoc]
 exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size)
def Š (k t h:ℕ) (ρ:ℝ) :=
 1+(((1+h^t)*b k t:ℕ):ℝ)+(((1+h^t)*(2*ő.d k t):ℕ):ℝ)/ρ
theorem iK (k t h:ℕ) (rp:0<ρ):0<Š k t h ρ := by
 unfold Š;positivity
theorem kW (ht:t<k) (hn:2*k≤n) (sep:Ŕ tiles) (sh:Shape h tiles)
 (rp:0<ρ) (low:ρ*ő.B n k t≤(ϧ A F e).card)
 (x:Œ n t):
 (n:ℝ)*(aQ (ϧ A F e) (bm tiles e) x).card≤Š k t h ρ*(ϧ A F e).card := by
 let z := (((1+h^t)*(2*ő.d k t):ℕ):ℝ)
 have a:(n:ℝ)*(aQ (ϧ A F e) (bm tiles e) x).card≤z*ő.B n k t :=
  by unfold z;exact_mod_cast ku ht hn A F sep sh e x
 apply a.trans
 have b:z/ρ≤Š k t h ρ := le_add_of_nonneg_left (by positivity)
 apply le_trans _ (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _))
 have zp:0≤z := Nat.cast_nonneg _
 rw [div_mul_eq_mul_div,le_div_iff₀ rp]
 linarith [mul_le_mul_of_nonneg_left low zp]
theorem kk (sep:Ŕ tiles) (sh:Shape h tiles) (rp:0<ρ)
 (e:Œ n t) (T:Œ n k):
 ((bm tiles e T).card:ℝ)≤Š k t h ρ := by
 apply (Nat.cast_le.mpr (j6 sep sh e T)).trans
 unfold Š
 exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
open Pattern ť Extension
variable {C J:ℕ} {T:Œ n k} {B:Ő n t} {F:Ő n k}
variable {δ:ℝ}
def target (k t h:ℕ) (p:ℝ) (j:Bool) := if j then ϩ k t h p else 1-b k t*p
def cb (ρ:ℝ) (A:Ő n t) (F:Ő n k) (e:Œ n t) :=
 ρ*ő.B n k t≤(ϧ A F e).card
def bi (s:ℝ) (j:Bool) (A:Ő n t) (F:Ő n k) (e:Œ n t)
    (P:Ő n t) :=
 s*(ϧ A F e).card≤
   (((ϧ A F e).filter fun T=>c9 j P e T).card:ℝ)
theorem kv (sep:Ŕ tiles) (sh:Shape h tiles) (hp:0≤p) (hp':p≤1)
 (j:Bool) (i:T∈ϧ A F e):
 target k t h p j≤pr A p (event j tiles e T) := by
 have sub := (mem_filter.mp i).2.2.2
 have sz:(others e T).card≤b k t := (card_le_card (erase_subset _ _)).trans (aU _ _)
 cases j
 ·exact ml _ _ hp hp' sub sz
 exact mD _ sep sh hp hp' sub sz
theorem ks (j:Bool) (r:ℝ) (tiles:Finset (Ő n t)) (A X:Ő n t)
 (F:Ő n k) (e:Œ n t):
 bi r j A F e (ay (b k t) tiles X)↔
  r*(ϧ A F e).card≤count (ϧ A F e) (event j tiles e) X := by
 rw [count_eq]
 rfl
theorem mV (ht:t<k) (hn:2*k≤n) (sep:Ŕ tiles) (sh:Shape h tiles)
 (hp:0≤p) (hp':p≤1) (rp:0<ρ)
 (up:0<u) (one:Š k t h ρ*u≤1) (budget:2*(Š k t h ρ)^2*u≤δ)
 (A:Ő n t) (F:Ő n k) (e:Œ n t) (j:Bool):
 pr A p (fun X=>cb ρ A F e∧
  ¬bi (target k t h p j-δ) j A F e (ay (b k t) tiles X))≤
  exp (-(u*δ/2*n)) := by
 by_cases good:cb ρ A F e
 ·have ne:(ϧ A F e).Nonempty := card_pos.mp (Nat.cast_pos.mp
   ((mul_pos rp (Nat.cast_pos.mpr (Ŗ.cQ (by omega) t))).trans_le good))
  apply le_trans _ (Pattern.tail hp hp' up (iK k t h rp).le one budget ne
   (cz j _ tiles e) (fun T _=>kk sep sh rp e T)
   (fun x _=>kW ht hn sep sh rp good x)
   (fun T i=>kv sep sh hp hp' j i))
  exact Ź hp hp' fun X _ r=>lt_of_not_ge (fun z=>
   r.2 ((ks _ _ _ _ _ _ _).mpr z))
 simp [good,(exp_pos _).le]
theorem kJ (t:ℕ) (up:0<u) (dp:0<δ):
 ∀ᶠ n:ℕ in atTop,(n:ℝ)^t*exp (-(u*δ/2*n))<1/2 := by
 have s := œ.cD t (by positivity:0<u*δ/2)
 exact s.eventually (gt_mem_nhds (by norm_num))
theorem mh (ht:t<k) (h:ℕ) (hp:0≤p) (hp':p≤1)
 (rp:0<ρ) (dp:0<δ):
 ∀ᶠ n:ℕ in atTop,∀(tiles:Finset (Ő n t)) (A:Ő n t) (F:Ő n k),
  Ŕ tiles→Shape h tiles→
  ∃P⊆A,cc k tiles P∧∀e,cb ρ A F e→
   ∀j,bi (target k t h p j-δ) j A F e P := by
 obtain ⟨u,up,one,budget⟩ := Pattern.constants (iK k t h rp) dp
 filter_upwards [kJ t up dp,eventually_ge_atTop (2*k)] with n low hn
 intro tiles A F sep sh
 let R := fun X=>ay (b k t) tiles X
 let fail (j:Bool) (X:Ő n t) := ∃e,cb ρ A F e∧
  ¬bi (target k t h p j-δ) j A F e (R X)
 have err (j):pr A p (fail j)<1/2 :=
  lt_of_le_of_lt (Ŝ.aL hp hp'
   (fun e X=>cb ρ A F e∧¬bi (target k t h p j-δ) j A F e (R X))
   (fun _ _ h=>h) (fun e=>mV ht hn sep sh hp hp' rp up one budget A F e j)
   (exp_pos _).le) low
 by_contra! no
 have h:(1:ℝ)≤pr A p (fail true)+pr A p (fail false) := by
  rw [←gl A p]
  apply dL hp hp'
  intro X x _
  obtain ⟨e,y,j,z⟩ := no (R X) ((dJ _ _ _).trans x) (eM k tiles X)
  cases j
  ·exact Or.inr ⟨e,y,z⟩
  exact Or.inl ⟨e,y,z⟩
 linarith [err true,err false]
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
open Pattern ť Extension
variable {C J:ℕ} {T:Œ n k} {B:Ő n t} {F:Ő n k}
variable {M:ℕ} [NeZero M] {f:Word n t M} {δ:ℝ}
theorem lQ (sep:Ŕ tiles) (sub:∀T∈tiles,T⊆A)
 (cover:∀e∈A,∃T∈tiles,e∈T) (ch:cc k tiles P)
 (heavy:eA M k tiles δ (b k t)) (a:f∈reps M k tiles A):
 ((supp f∩P).card:ℝ)≤δ*wt f := by
 obtain ⟨U,u,rfl⟩ := a1 sep (∅ :Ő n k) a
 have eq:supp (total U)∩P=U.biUnion fun g=>supp g∩P := by
  rw [ϗ u]
  ext x
  simp only [mem_inter,mem_biUnion]
  exact ⟨fun ⟨⟨g,m,v⟩,w⟩=>⟨g,m,v,w⟩,fun ⟨g,m,v,w⟩=>⟨⟨g,m,v⟩,w⟩⟩
 rw [eq,ϡ u,Nat.cast_sum,mul_sum]
 apply le_trans (Nat.cast_le.mpr card_biUnion_le)
 rw [Nat.cast_sum]
 apply sum_le_sum
 intro g m
 have i := is_atom sep sub cover (Ϣ u m).1 (Ϣ u m).2
 obtain ⟨T,z,h⟩ := mem_biUnion.mp i
 apply (Nat.cast_le.mpr ((card_le_card (inter_subset_inter (ba h)
  (Subset.refl P))).trans (ch T z))).trans
 exact (le_add_of_nonneg_right (by norm_num:(0:ℝ)≤2)).trans (heavy g i)
omit [NeZero M] in
theorem gy (dense:(delta t K:ℝ)≤D) (inc:supp f⊆A)
 (low:∀e∈A \ P,(degree (K \ Q) e.val:ℝ)≤δ*D)
 (light:((supp f∩P).card:ℝ)≤δ*wt f) (dp:0≤δ):
 ((Ś K f).card:ℝ)≤(Ś Q f).card+2*δ*D*wt f := by
 have pos := (Nat.cast_nonneg _).trans dense
 have sub:Ś K f⊆Ś Q f∪(supp f).biUnion (Ŗ.star (K \ Q)) := by
  intro T m
  obtain ⟨u,v⟩ := mem_filter.mp m
  by_cases h:T∈Q
  ·exact mem_union_left _ (mem_filter.mpr ⟨h,v⟩)
  obtain ⟨e,j,z⟩ := not_disjoint_iff.mp
   (show ¬Disjoint (supp f) (covered t {T}) from fun d=>v (aa d))
  obtain ⟨B,i,x⟩ := ũ.ř.mp z
  exact mem_union_right _ (mem_biUnion.mpr ⟨e,j,mem_filter.mpr
   ⟨mem_sdiff.mpr ⟨u,h⟩,(mem_singleton.mp i)▸x⟩⟩)
 have bound := ((card_le_card sub).trans (card_union_le _ _)).trans
  (Nat.add_le_add_left card_biUnion_le _)
 apply (Nat.cast_le.mpr bound).trans
 rw [Nat.cast_add,Nat.cast_sum]
 apply add_le_add le_rfl
 have one (e) (m:e∈supp f):
  ((Ŗ.star (K \ Q) e).card:ℝ)≤δ*D+Ŗ.bit (e∈P)*D := by
  by_cases yes:e∈P
  ·rw [Ŗ.ύ yes,one_mul]
   exact (Nat.cast_le.mpr ((degree_mono sdiff_subset e.val).trans
    (Ť K e))).trans (dense.trans (le_add_of_nonneg_left (by positivity)))
  rw [Ŗ.ϟ yes,zero_mul,add_zero]
  exact low e (mem_sdiff.mpr ⟨inc m,yes⟩)
 apply (sum_le_sum one).trans
 rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul,Pattern.cW,
  filter_mem_eq_inter]
 unfold wt at*
 linarith [mul_le_mul_of_nonneg_right light pos]
def ϲ (K:Ő n k) (P:Ő n t) :=
 K.filter fun T=>Disjoint (covered t {T}) P
theorem unused (K:Ő n k) (P:Ő n t):
 Disjoint (covered t (ϲ K P)) P := by
 apply disjoint_left.mpr
 intro e m z
 obtain ⟨T,u,v⟩ := ũ.ř.mp m
 exact disjoint_left.mp (mem_filter.mp u).2 (ũ.ř.mpr ⟨_,mem_singleton_self _,v⟩) z
theorem jT (h:e∈A \ P) (F:Ő n k):
 ((ϧ A F e).filter fun T=>c9 false P e T).card=
   degree (ϲ (Ű A F) P) e.val := by
 rw [cm F (mem_sdiff.mp h).1]
 apply congrArg card
 ext T
 simp only [Ŗ.star,ϲ,mem_filter,c9,others,
  Bool.false_eq_true,ite_false]
 have eq:Disjoint ((covered t {T}).erase e) P↔Disjoint (covered t {T}) P := by
  constructor
  ·exact fun d=>disjoint_left.mpr fun f m i=>disjoint_left.mp d
    (mem_erase.mpr ⟨fun eq=>(mem_sdiff.mp h).2 (eq▸i),m⟩) i
  exact fun d=>d.mono_left (erase_subset _ _)
 rw [eq]
 tauto
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
open Pattern ť Extension
variable {C J:ℕ} {T:Œ n k} {B:Ő n t} {F:Ő n k}
variable {M:ℕ} [NeZero M] {δ v r:ℝ}
theorem ll (h:e∈A \ P) (high:(delta t (Ű A F):ℝ)≤D)
 (raw:c*D≤degree (Ű A F) e.val) (cp:0<c) (_cs:c≤1)
 (save:bi r false A F e P) (ϒ:1-c/4≤r):
 c/2*D≤degree (ϲ (Ű A F) P) e.val∧
   (degree (Ű A F \ ϲ (Ű A F) P) e.val:ℝ)≤c/4*D := by
 unfold bi at save
 rw [jT h,cm F (mem_sdiff.mp h).1] at save
 let K := Ű A F
 let Q := ϲ K P
 have size:(degree K e.val:ℝ)≤D := (Nat.cast_le.mpr (Ť K e)).trans high
 have q:Q⊆K := filter_subset _ _
 have eq:(degree K e.val:ℝ)=degree Q e.val+(degree (K \ Q) e.val:ℝ) := by
  have h := cE (show Disjoint Q (K \ Q) from sdiff_disjoint.symm) e.val
  rw [union_sdiff_of_subset q] at h
  exact_mod_cast h
 have b:(1-c/4)*(degree K e.val:ℝ)≤degree Q e.val :=
  (mul_le_mul_of_nonneg_right ϒ (Nat.cast_nonneg _)).trans save
 have z := mul_le_mul_of_nonneg_left size cp.le
 change c*D≤degree K e.val at raw
 change c/2*D≤degree Q e.val∧(degree (K \ Q) e.val:ℝ)≤_
 have pos:0≤D := (Nat.cast_nonneg _).trans size
 constructor<;>nlinarith only [raw,eq,z,b,mul_nonneg cp.le pos]
structure dt (M:ℕ) [NeZero M] (tiles:Finset (Ő n t))
 (A:Ő n t) (F:Ő n k) (c D:ℝ):Prop where
 upper:(delta t (Ű A F):ℝ)≤D
 lower:∀e∈A,c*D≤degree (Ű A F) e.val
 bN:Ϯ M tiles A (Ű A F) (c*D)
theorem iB (cp:0<c) (cs:c≤1)
 (sep:Ŕ tiles) (sub:∀T∈tiles,T⊆A)
 (cover:∀e∈A,∃T∈tiles,e∈T)
 (dense:dt M tiles A F c D) (eM:cc k tiles P)
 (heavy:eA M k tiles (c/4) (b k t))
 (save:∀e∈A,bi r false A F e P) (ϒ:1-c/4≤r):
 aJ M tiles A P (ϲ (Ű A F) P) (c/2) D := by
 let K := Ű A F
 let Q := ϲ K P
 have good (e) (h:e∈A \ P) := ll h dense.upper
  (dense.lower e (mem_sdiff.mp h).1) cp cs (save _ (mem_sdiff.mp h).1) ϒ
 have q:Q⊆K := filter_subset _ _
 refine ⟨?_,unused K P,eM,?_,fun e h=>(good e h).1,?_⟩
 ·intro e h
  obtain ⟨T,i,s⟩ := ũ.ř.mp (ũ.aK q h)
  exact (mem_filter.mp i).2.2 _ s
 ·apply le_trans _ dense.upper
  exact Nat.cast_le.mpr (Finset.sup_le fun e _=>(degree_mono q e.val).trans (Ť _ _))
 intro f m
 have loss := gy (Q := Q) dense.upper (Ϙ m) (fun e h=>(good e h).2)
  (lQ sep sub cover eM heavy m) (by positivity)
 change c/2*D*wt f≤(Ś Q f).card
 linarith [dense.bN f m]
theorem l3 (m:ϵ J A F e)
 (rich:bi r true A F e P) (cover:(J:ℝ)≤C*r):
 ϵ C P F e := by
 have sub:((ϧ A F e).filter fun T=>c9 true P e T)⊆ϧ P F e := by
  intro T h
  obtain ⟨z,o⟩ := mem_filter.mp h
  obtain ⟨i,j,s,_⟩ := mem_filter.mp z
  exact mem_filter.mpr ⟨i,j,s,o⟩
 unfold bi at rich
 have z := rich.trans (Nat.cast_le.mpr (card_le_card sub))
 rw [bo,bo] at z
 apply le_trans m
 apply Nat.cast_le (α := ℝ) |>.mp
 rw [Nat.cast_mul,Nat.cast_mul]
 exact (mul_le_mul_of_nonneg_right cover (Nat.cast_nonneg _)).trans
  (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _))
end
end ő.Ŝ
end
end
section
section
namespace ő.Ŝ
open Finset œ Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Ő n k} {A W V P:Ő n t}
 {e:Œ n t} {tiles:Finset (Ő n t)}
 {a p c d u D ρ:ℝ}
open Pattern ť Extension
variable {C J:ℕ} {T:Œ n k} {B:Ő n t} {F:Ő n k}
variable {M:ℕ} [NeZero M] {δ r:ℝ}
theorem ld (k t h:ℕ) (cp:0<c) (cs:c≤1):
 ∃p δ:ℝ,0<p∧p<1∧0<δ∧0<target k t h p true-δ∧
  1-c/4≤target k t h p false-δ := by
 let p := c/(8*((b k t:ℝ)+1))
 have pp:0<p := by unfold p;positivity
 have pa:p*(8*((b k t:ℝ)+1))=c := div_mul_cancel₀ _ (by positivity)
 have ps:p<1 := by nlinarith [mul_nonneg pp.le (Nat.cast_nonneg (b k t):(0:ℝ)≤_)]
 have pos:0<ϩ k t h p := by unfold ϩ;have := sub_pos.mpr ps;positivity
 obtain ⟨δ,dp,small⟩ := exists_between (show (0:ℝ)< min (ϩ k t h p) (c/8) by positivity)
 obtain ⟨l,r⟩ := lt_min_iff.mp small
 exact ⟨p,δ,pp,ps,dp,sub_pos.mpr l,by simp [target];linarith⟩
theorem kH (m:ϵ J A F e) (small:ρ*J≤1) (rp:0<ρ):
 cb ρ A F e := by
 have size:ő.B n k t≤n^ő.d k t :=
  (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
 unfold cb
 rw [bo]
 apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (size.trans m)) rp.le).trans
 rw [Nat.cast_mul,←mul_assoc]
 exact mul_le_of_le_one_left (Nat.cast_nonneg _) small
theorem f3 (ht:t<k) (M:ℕ) [NeZero M] (cp:0<c) (cs:c≤1):
 ∀ᶠ h:ℕ in atTop,∀β:ℝ,0<β→∀J:ℕ,1≤J→∃C:ℕ,1≤C∧
  ∀ᶠ n:ℕ in atTop,
  ∀(tiles:Finset (Ő n t)) (A:Ő n t) (F:Ő n k) (D:ℝ),
   Ŕ tiles→Shape h tiles→(∀T∈tiles,T⊆A)→
   (∀e∈A,∃T∈tiles,e∈T)→β*ő.B n k t≤D→dt M tiles A F c D→
   ∃P⊆A,(∀e,ϵ J A F e→ϵ C P F e)∧
    ∃K:Ő n k,Disjoint K F∧aJ M tiles A P K (c/2) D := by
 filter_upwards [dd ht M (show 0<c/4 by positivity) (b k t)] with h heavy
 intro β bp J jp
 obtain ⟨p,δ,pp,ps,dp,pos,ϒ⟩ := ld k t h cp cs
 let r := target k t h p true-δ
 obtain ⟨C,sz⟩ := exists_nat_gt ((J:ℝ)/r)
 have rp:0<r := pos
 have enough := (div_lt_iff₀ rp).mp sz
 have cp':1≤C := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) sz)
 let ρ := min (c*β) (1/(J:ℝ))
 have up:0<ρ := by unfold ρ;positivity
 have low:ρ*J≤1 := (le_div_iff₀ (Nat.cast_pos.mpr jp)).mp (min_le_right _ _)
 refine ⟨C,cp',?_⟩
 filter_upwards [mh ht h pp.le ps.le up dp] with n choose
 intro tiles A F D sep sh sub cover size before
 obtain ⟨P,v,eM,ok⟩ := choose tiles A F sep sh
 refine ⟨P,v,fun e m=>l3 m (ok e (kH m low up) true) enough.le,
  ϲ (Ű A F) P,?_,?_⟩
 ·exact disjoint_left.mpr fun T m=>(mem_filter.mp (mem_filter.mp m).1).2.1
 apply iB cp cs sep sub cover before eM (heavy _ sh) _ ϒ
 intro e m
 apply ok e
 rw [cb,cm F m]
 apply le_trans _ (before.lower e m)
 exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans
  (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left size cp.le)
end
end ő.Ŝ
end
end
section
section
namespace ő.Ž
open Finset ϥ
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Ő n k}
open Ř ŕ ť Ϫ Extension œ Filter Ŝ
variable {D C κ p h J:ℕ} {G A:Ő n t} {F Y:Ő n k}
 {tiles:Finset (Ő n t)} {α c C₀ β ξ:ℝ}
def lF (D J h:ℕ) (α β c ξ C₀:ℝ) (G:Ő n t) (F:Ő n k)
    (tiles:Finset (Ő n t)) (A:Ő n t) :=
 Ŕ tiles∧Shape h tiles∧(∀T∈tiles,T⊆A)∧
 (∀e∈A,∃T∈tiles,e∈T)∧cB k tiles A α ξ C₀∧
 (∃d:ℝ,β*B n k t≤d∧dt (modulus k) tiles A F c d)∧
 ∃Z:Ő n t,∃M:Finset (Finset (Fin n)),
  Ϸ D t M∧D*delta (t-1) Z≤n∧
  ∀e∈G,ef M e.val→e∉Z→ϵ J A F e
theorem ii (ht:t<k) (tp:1≤t)
 (cp:0<c) (cs:c≤1) (bp:0<C₀):
 ∀ᶠ h:ℕ in atTop,Admissible h k t 1→
 ∀α β:ℝ,0<α→0<β→∀J:ℕ,1≤J→
 ∃C:ℕ,1≤C∧∃ξ₀:ℝ,0<ξ₀∧
 ∀ξ:ℝ,0<ξ→ξ≤ξ₀→∀κ p,1≤κ→ ∀ᶠ n:ℕ in atTop,
  ∀(D:ℕ) (G:Ő n t) (F:Ő n k)
   (tiles:Finset (Ő n t)) (A:Ő n t),
  lF D J h α β c ξ C₀ G F tiles A→fD D C κ p G F tiles A := by
 filter_upwards [f3 ht (modulus k) cp cs,
  gk ht tp (half_pos cp) (by linarith) bp] with h pick sample
 intro adm α β ap vp J jp
 obtain ⟨C,pos,select⟩ := pick β vp J jp
 have fp:0<(bq k C:ℝ) := Nat.cast_pos.mpr (mA k pos)
 refine ⟨2*C,by omega,1/(bq k C:ℝ),by positivity,?_⟩
 intro ξ xp Ş κ p kp
 filter_upwards [select,sample adm α β ξ ap vp xp κ p kp] with n choose finish
 rintro D G F tiles A ⟨sep,sh,sub,cover,stable,⟨d,size,dense⟩,Z,M,low,few,menus⟩
 obtain ⟨P,v,ok,K,free,test⟩ := choose tiles A F d sep sh sub cover size dense
 exact finish D C ((le_div_iff₀' fp).mp Ş) G F tiles A
  ⟨sep,sh,sub,cover,stable,P,v,Z,M,low,few,
   fun e i j m=>ok e (menus e i j m),K,free,d,size,test⟩
end
end ő.Ž
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open ť Ř ŕ
variable {A V W:Ő n t} {K Q F:Ő n k} {tiles Ŭ:Finset (Ő n t)}
 {f g u:Word n t M} {γ c D L α C₀ ξ:ℝ}
omit [NeZero M] in
theorem gF (f g:Word n t M):wt (f+g)≤wt f+wt g :=
 (card_le_card bw).trans (card_union_le _ _)
omit [NeZero M] in
theorem nH (f:Word n t M):wt (-f)=wt f := by
 simp [wt,supp]
omit [NeZero M] in
theorem kf (f g:Word n t M) (V:Ő n t):
 Ŵ (f+g) V=Ŵ f V+Ŵ g V := by
 funext e
 by_cases h:e∈V<;>simp [Ŵ,h]
theorem fa (mem:g∈ś M k tiles A) (inc:covered t K⊆A)
 (f:Word n t M):Ś K (f+g)=Ś K f := by
 ext B
 simp only [Ś,mem_filter]
 refine and_congr_right fun b=>?_
 rw [pair_add,(mem_filter.mp mem).2 _
  ((trace_sub (singleton_subset_iff.mpr b)).trans inc) (cx B),add_zero]
theorem eg (mem:g∈ś M k tiles A) (inc:covered t K⊆A):
 Ś K g= ∅ := by
 apply eq_empty_of_forall_notMem
 intro B m
 obtain ⟨b,v⟩ := mem_filter.mp m
 exact v ((mem_filter.mp mem).2 _ ((trace_sub (singleton_subset_iff.mpr b)).trans inc)
  (cx B))
theorem jk {r:ℕ} (ret:ac tiles Ŭ A V)
 (inc:covered t K⊆A) (bt:covered t Q⊆V)
 (loss:∀e∈V,degree (K \ Q) e.val≤r) (gp:0<γ) (small:2*(r:ℝ)≤γ)
 (det:Ϯ M tiles A K γ) (m:g∈ś M k Ŭ V):
 ∃u∈ś M k tiles A,Ŵ u V=g∧wt u≤3*wt g := by
 induction a:wt g using Nat.strong_induction_on generalizing g with
 | h m₀ ih=>
   have ok := ţ.mp (mem_filter.mp m).1
   by_cases z:wt g=0
   ·have eq:g=0 := by
     funext e
     exact of_not_not fun ne=>notMem_empty e (α := Œ n t)
      ((card_eq_zero.mp z:supp g= ∅)▸(mem_supp.mpr ne:e∈supp g))
    exact ⟨0,b6,by ext;simp [eq,Ŵ],by simp [wt,supp]⟩
   obtain ⟨f,rep,u,gu,eq⟩ := decompose (ret.extend (mem_filter.mp m).1)
   have test := det _ rep
   rw [←fa gu inc,eq] at test
   have gr := fV (K := K) (Q := Q) (f := g) (L := r)
    (fun e b=>loss e (by_contra fun h=>mem_supp.mp b (ok.1 e h)))
   rw [eg m bt,card_empty,zero_add] at gr
   have shrink:2*wt f≤wt g := by
    have h':γ*(wt f:ℝ)≤wt g*(r:ℝ) :=
     test.trans (by exact_mod_cast gr)
    have h'':γ*(2*(wt f:ℝ))≤γ*wt g := by
     nlinarith only [h',mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (wt g):(0:ℝ)≤_)]
    exact_mod_cast (mul_le_mul_iff_right₀ gp).mp h''
   have le:wt (Ŵ f V)≤wt f := by
    rw [wt,bz]
    exact card_le_card inter_subset_left
   have same:Ŵ g V=g := by
    funext e
    by_cases h:e∈V<;>simp [Ŵ,h,ok.1]
   have split:Ŵ f V+Ŵ u V=g := by rw [←kf,eq,same]
   have gm:Ŵ f V∈ś M k Ŭ V := by
    have b := aH m (aO (ret.restrict gu))
    rwa [←split,add_neg_cancel_right] at b
   obtain ⟨v,vh,ev,bv⟩ := ih _ (by omega:wt (Ŵ f V)< m₀) gm rfl
   have bound := gF (-f) g
   rw [nH,←eq,←add_assoc,neg_add_cancel,zero_add,eq] at bound
   refine ⟨v+u,aH vh gu,by rw [kf,ev,split],?_⟩
   exact (gF v u).trans (by omega)
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open ť Ř ŕ
variable {A V W:Ő n t} {K Q F:Ő n k} {tiles Ŭ:Finset (Ő n t)}
 {f g u:Word n t M} {γ c D L α C₀ ξ:ℝ}
theorem Closed.subset (cl:Closed A α L C₀) (s:V⊆A) (lp:0<L):
 Closed V α L C₀ := by
 intro W w
 obtain ⟨R,r,p,h⟩ := cl W (w.trans s)
 refine ⟨R,r,p,?_⟩
 have eq (i):a3 V i=a3 A i∩V := by
  ext e
  simp only [a3,mem_filter,mem_inter]
  exact ⟨fun a=>⟨⟨s a.1,a.2⟩,a.1⟩,fun a=>⟨a.2,a.1.2⟩⟩
 intro i hi
 rcases h i hi with sub|light
 ·left
  intro e a
  rw [eq] at a
  obtain ⟨j,m,b⟩ := mem_biUnion.mp (sub (mem_inter.mp a).1)
  exact mem_biUnion.mpr ⟨j,m,by rw [eq];exact mem_inter.mpr ⟨b,(mem_inter.mp a).2⟩⟩
 right
 refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_))
  (by positivity)) light
 exact inter_subset_inter (eq i▸inter_subset_left)
  (union_subset_union (Subset.refl _) (biUnion_mono fun j _=>by
    rw [eq];exact inter_subset_left))
theorem jJ (ret:ac tiles Ŭ A V)
 (lift:∀g∈ś M k Ŭ V,∃u∈ś M k tiles A,
   Ŵ u V=g∧wt u≤3*wt g)
 (lp:0<L) (short:a7 M k tiles A α L):a7 M k Ŭ V α (3*L) := by
 intro g m
 obtain ⟨u,hu,eq,b⟩ := lift g m
 obtain ⟨R,r,z,add,Š,s⟩ := short _ hu
 refine ⟨R,r,fun i=>Ŵ (z i) V,?_,Š.trans ?_,?_⟩
 ·rw [←eq,←add]
  funext e
  rw [Finset.sum_apply]
  by_cases h:e∈V<;>simp [Ŵ,h,Finset.sum_apply]
 ·rw [mul_comm 3,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast b) lp.le
 intro i hi
 refine ⟨ret.restrict (s i hi).1,?_⟩
 rw [bz]
 intro e h
 obtain ⟨a,v⟩ := mem_inter.mp h
 exact mem_filter.mpr ⟨v,(mem_filter.mp ((s i hi).2 a)).2⟩
theorem iG {r:ℕ} (ret:ac tiles Ŭ A V)
 (inc:covered t K⊆A) (bt:covered t Q⊆V)
 (loss:∀e∈V,degree (K \ Q) e.val≤r) (gp:0<γ) (small:2*(r:ℝ)≤γ)
 (det:Ϯ M tiles A K γ) (lp:0<L)
 (short:a7 M k tiles A α L) (cl:Closed A α (3*L) C₀):
 a7 M k Ŭ V α (3*L)∧Closed V α (3*L) C₀ :=
 ⟨jJ ret (fun _=>jk ret inc bt loss gp small det) lp short,
  cl.subset ret.sub (by positivity)⟩
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open ť Ř ŕ
variable {A V W:Ő n t} {K Q F:Ő n k} {tiles Ŭ:Finset (Ő n t)}
 {f g u:Word n t M} {γ c D L α C₀ ξ:ℝ}
theorem kG (ht:t<k) (hn:2*k≤n) (xp:0<ξ)
 (few:(delta (t-1) (A \ V):ℝ)≤ξ*n) (F:Ő n k):
 ∃r:ℕ,(r:ℝ)≤2^k*(2*k:ℝ)*ξ*B n k t∧
  ∀e∈V,degree (Ű A F \ Ű V F) e.val≤r := by
 have sub:Ű A F \ Ű V F⊆bS k (A \ V) := by
  intro T h
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨_,out,live⟩ := mem_filter.mp a
  by_contra no
  apply b
  refine mem_filter.mpr ⟨mem_univ _,out,fun e s=>?_⟩
  by_contra ca
  exact no (mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨live e s,ca⟩,mem_filter.mpr ⟨mem_univ _,s⟩⟩)
 let r := (n-t).choose (k-1-t)
 obtain ⟨S,_,u⟩ := exists_subset_card_eq
  (show t≤(univ:Finset (Fin n)).card by simp;omega)
 have high := Request.iC ht hn (⟨S,u⟩:Œ n t)
 rw [an _ (by omega)] at high
 have bound:(r:ℝ)*n≤(B n k t:ℝ)*(2*k) := by exact_mod_cast high
 refine ⟨r*(2^k*delta (t-1) (A \ V)),?_,?_⟩
 ·push_cast
  calc
   _≤(r:ℝ)*(2^k*(ξ*n)) := by gcongr
   _=2^k*ξ*(r*n) := by ring
   _≤2^k*ξ*(B n k t*(2*k:ℝ)) := by gcongr
   _=_ := by ring
 intro e h
 have z := cI.kc k (show e∉A \ V from fun j=>(mem_sdiff.mp j).2 h)
 rw [an _ (by omega)] at z
 exact (degree_mono sub _).trans z
theorem e4 {β:ℝ} (ht:t<k) (hn:2*k≤n)
 (xp:0<ξ) (cp:0<c) (bp:0<β) (small:2*2^k*(2*k:ℝ)*ξ≤c*β)
 (size:β*B n k t≤D)
 (det:Ϯ (modulus k) tiles A (Ű A F) (c*D)) (lp:0<L)
 (short:a7 (modulus k) k tiles A α L)
 (cl:Closed A α (3*L) C₀) (count:aF A α):
 Ž.cB k tiles A α ξ C₀ := by
 refine ⟨count,?_⟩
 intro S V ret few
 obtain ⟨r,b,loss⟩ := kG ht hn xp few F
 have pos:0<(B n k t:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by unfold d;omega))
 have dp := (mul_pos bp pos).trans_le size
 have pay:2*(r:ℝ)≤c*D := by
  apply le_trans _ (mul_le_mul_of_nonneg_left size cp.le)
  linarith only [b,mul_le_mul_of_nonneg_right small pos.le]
 refine ⟨3*L,by positivity,iG ret ?_ ?_ loss (mul_pos cp dp) pay det lp short cl⟩
 all_goals
  intro e h
  obtain ⟨T,m,i⟩ := ũ.ř.mp h
  exact (mem_filter.mp m).2.2 _ i
end
end ő.œ
end
end
section
section
namespace ő.Ž
open Finset ϥ
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Ő n k}
open Ř ŕ ť Ϫ Extension œ Filter Ŝ
variable {D C h E:ℕ} {G A:Ő n t} {F:Ő n k}
 {tiles:Finset (Ő n t)} {α c C₀ β ξ x:ℝ}
theorem ga {e:Œ n t}
 (abundant:ϵ (k := k) J A ∅ e) (few:2*J*delta t F≤B n k t):
 ϵ (2*J) A F e := by
 have le:(options A (∅ :Ő n k) e \ options A F e).card≤delta t F := by
  apply le_trans _ (Ť F e)
  apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ h=>Subtype.ext h)
  intro T m
  obtain ⟨u,v⟩ := mem_sdiff.mp m
  refine mem_filter.mpr ⟨?_,T.property⟩
  exact by_contra fun h=>v (mem_filter.mpr ⟨mem_univ _,h,(mem_filter.mp u).2.2⟩)
 have a:(options A (∅ :Ő n k) e).card≤(options A F e).card+delta t F := by
  have b := (le_card_sdiff _ _).trans le
  omega
 have top:B n k t≤n^d k t :=
  (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
 have b := abundant.trans (Nat.mul_le_mul_left _ a)
 unfold ϵ
 rw [Nat.mul_add] at b
 rw [Nat.mul_assoc] at few ⊢
 omega
theorem lC {M:ℕ} [NeZero M] (raw:dt M tiles A (∅ :Ő n k) c x)
 (small:(delta t F:ℝ)≤c/2*x):dt M tiles A F (c/2) x := by
 let K := Ű A (∅ :Ő n k)
 let Q := Ű A F
 have sub:Q⊆K := fun T h=>
  mem_filter.mpr ⟨mem_univ _,notMem_empty _,(mem_filter.mp h).2.2⟩
 have loss:K \ Q⊆F := by
  intro T h
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  exact by_contra fun b=>v (mem_filter.mpr ⟨mem_univ _,b,(mem_filter.mp u).2.2⟩)
 have b (e:Œ n t):degree (K \ Q) e.val≤delta t F :=
  (degree_mono loss _).trans (Ť F e)
 refine ⟨?_,?_,?_⟩
 ·apply le_trans _ raw.upper
  exact Nat.cast_le.mpr (Finset.sup_le fun e _=>(degree_mono sub e.val).trans
   (Ť _ _))
 ·intro e h
  have eq := cE (show Disjoint Q (K \ Q) from sdiff_disjoint.symm) e.val
  rw [union_sdiff_of_subset sub] at eq
  have v:(degree K e.val:ℝ)≤degree Q e.val+(delta t F:ℝ) := by
   exact_mod_cast eq.trans_le (Nat.add_le_add_left (b e) _)
  have p:c*x≤degree K e.val := raw.lower _ h
  change c/2*x≤(degree Q e.val:ℝ)
  linarith
 intro f m
 exact dc (fun e _=>b e) (by linarith) (raw.bN _ m)
end
end ő.Ž
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
variable [Fintype ι] {Y:Finset (Fin n)}
def dF (V:Finset ι) (Y:Finset (Fin n)) (z:ι→Fin n) :=
 univ.filter fun f:ι→Fin n=>V.image f=Y∧∀i∉V,f i=z i
theorem dT (eq:V.card=Y.card) (z:ι→Fin n):
 (dF V Y z).card=V.card.factorial := by
 have same:Fintype.card ↥V=Fintype.card ↥Y := by simpa using eq
 let place (e: ↥V ≃ ↥Y) (i:ι) := if m:i∈V then (e ⟨i,m⟩).val else z i
 have onV (e: ↥V ≃ ↥Y) (m:ι) (h:m∈V):
  place e m=(e ⟨m,h⟩).val := dif_pos h
 have cnt:(univ:Finset (↥V ≃ ↥Y)).card=V.card.factorial := by
  rw [card_univ,Fintype.card_equiv (Fintype.equivOfCardEq same),Fintype.card_coe]
 rw [←cnt,eq_comm]
 apply card_bij (fun e _=>place e)
 ·intro e _
  refine mem_filter.mpr ⟨mem_univ _,?_,fun i h=>dif_neg h⟩
  ext y
  constructor
  ·intro m
   obtain ⟨i,h,rfl⟩ := mem_image.mp m
   rw [onV e i h]
   exact (e _).property
  intro m
  obtain ⟨i,x⟩ := e.surjective ⟨y,m⟩
  exact mem_image.mpr ⟨i.val,i.property,(onV _ _ i.property).trans (congrArg Subtype.val x)⟩
 ·intro e _ d _ h
  apply Equiv.ext
  intro i
  apply Subtype.ext
  exact (onV _ _ i.property).symm.trans ((congrFun h _).trans (onV _ _ i.property))
 intro f m
 obtain ⟨_,i,j⟩ := mem_filter.mp m
 have inY (x: ↥V):f x∈Y := i▸mem_image_of_mem f x.property
 let g: ↥V→ ↥Y := fun x=>⟨f x,inY x⟩
 have onto:Function.Surjective g := by
  rintro ⟨y,h⟩
  obtain ⟨x,a,u⟩ := mem_image.mp (i.symm▸h:y∈V.image f)
  exact ⟨⟨x,a⟩,Subtype.ext u⟩
 let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨onto,same⟩)
 refine ⟨e,mem_univ _,?_⟩
 funext x
 by_cases a:x∈V
 ·exact onV e x a
 exact (dif_neg a).trans (j x a).symm
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
variable {Y W:Finset (Fin n)}
def š (G:Ő n t) (k:ℕ) (Y:Finset (Fin n)) :=
 univ.filter fun W:Finset (Fin n)=>
  W.card=k∧Y⊆W∧∀e:Œ n t,e.val⊆W→¬e.val⊆Y→e∈G
@[simp] theorem Ũ:
 W∈š G k Y↔W.card=k∧Y⊆W∧
  ∀e:Œ n t,e.val⊆W→¬e.val⊆Y→e∈G :=
  mem_filter.trans (and_iff_right (mem_univ _))
omit [DecidableEq ι] in
theorem eY (h:Set.InjOn f ↑V) {e:Œ n t} (m:e.val⊆V.image f):
 ∃E∈V.powersetCard t,E.image f=e.val := by
 let E := V.filter fun j=>f j∈e.val
 have i:E⊆V := filter_subset _ _
 have q:E.image f=e.val := by
  ext y
  constructor
  ·intro h
   obtain ⟨j,a,rfl⟩ := mem_image.mp h
   exact (mem_filter.mp a).2
  intro a
  obtain ⟨j,b,rfl⟩ := mem_image.mp (m a)
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨b,a⟩,rfl⟩
 refine ⟨E,mem_powersetCard.mpr ⟨i,?_⟩,q⟩
 rw [←card_image_of_injOn (h.mono (coe_subset.mpr i)),q,e.property]
theorem jN (sub:U⊆V) (m:eh G (V.powersetCard t) V U z f):
 V.image f∈š G V.card (U.image z) := by
 have r:U.image z=U.image f := image_congr fun i h=>(m.2.1 i (Or.inl h)).symm
 rw [Ũ,r]
 refine ⟨card_image_of_injOn m.1,image_mono f sub,?_⟩
 intro e i o
 obtain ⟨E,p,q⟩ := eY m.1 i
 have a:E∈aA (V.powersetCard t) V U :=
  mem_filter.mpr ⟨p,(mem_powersetCard.mp p).1,fun d=>o (q▸image_mono f d)⟩
 obtain ⟨u,g,b⟩ := mem_image.mp (m.2.2 E a)
 exact (show u=e from Subtype.ext (b.trans q))▸g
theorem jn (sub:U⊆V) (r:∀i,i∈U∨i∉V→f i=z i)
 (m:V.image f∈š G V.card (U.image z)):
 eh G (V.powersetCard t) V U z f := by
 obtain ⟨eq,_,a⟩ := Ũ.mp m
 have h := card_image_iff.mp eq
 refine ⟨h,r,?_⟩
 intro E d
 obtain ⟨q,i,o⟩ := mem_filter.mp d
 have c:(E.image f).card=t :=
  (card_image_of_injOn (h.mono (coe_subset.mpr i))).trans (mem_powersetCard.mp q).2
 refine mem_image.mpr ⟨⟨_,c⟩,a _ (image_mono f i) ?_,rfl⟩
 change ¬E.image f⊆U.image z
 rw [image_congr (show ∀j∈U,z j=f j from fun j l=>(r j (Or.inl l)).symm),
  image_subset_image_iff_of_injOn h i sub]
 exact o
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
variable [Fintype ι] {W:Finset (Fin n)}
theorem iY (sub:U⊆V) (m:W∈š G V.card (U.image z)):
 ((Ţ G (V.powersetCard t) V U z).filter fun f=>V.image f=W)=
   dF (V \ U) (W \ U.image z) z := by
 ext f
 simp only [dF,mem_filter,mem_univ,true_and,Ů]
 constructor
 ·rintro ⟨h,rfl⟩
  have a:U.image f=U.image z := image_congr fun j i=>h.2.1 j (Or.inl i)
  refine ⟨by rw [image_sdiff_of_injOn h.1 sub,a],?_⟩
  intro i out
  apply h.2.1
  exact or_iff_not_imp_left.mpr fun no p=>out (mem_sdiff.mpr ⟨p,no⟩)
 rintro ⟨y,r⟩
 have fix (i) (e:i∈U∨i∉V):f i=z i := by
  apply r
  intro j
  obtain ⟨v,no⟩ := mem_sdiff.mp j
  exact e.elim no (· v)
 have a:U.image f=U.image z := image_congr fun j i=>fix j (Or.inl i)
 have d:V.image f=W := by
  calc
   _=((V \ U)∪U).image f := by rw [sdiff_union_of_subset sub]
   _=W := by rw [image_union,a,y,sdiff_union_of_subset (Ũ.mp m).2.1]
 exact ⟨jn sub fix (d.symm▸m),d⟩
theorem dX (hz:Set.InjOn z ↑U) (sub:U⊆V):
 (Ţ G (V.powersetCard t) V U z).card=
   (š G V.card (U.image z)).card*(V.card-U.card).factorial := by
 have fits (f) (m:f∈Ţ G (V.powersetCard t) V U z) :=
  jN sub (Ů.mp m)
 rw [card_eq_sum_card_fiberwise (f := fun f=>V.image f) fits]
 have c (W) (m:W∈š G V.card (U.image z)):
  ((Ţ G (V.powersetCard t) V U z).filter fun f=>V.image f=W).card=
    (V.card-U.card).factorial := by
  obtain ⟨eq,i,_⟩ := Ũ.mp m
  have e:(V \ U).card=(W \ U.image z).card := by
   rw [card_sdiff_of_subset sub,card_sdiff_of_subset i,eq,card_image_of_injOn hz]
  rw [iY sub m,dT e,card_sdiff_of_subset sub]
 rw [sum_congr rfl c,sum_const,Nat.nsmul_eq_mul]
omit [Fintype ι] in
theorem bQ (sub:U⊆V) (t:ℕ):
 (aA (V.powersetCard t) V U).card=V.card.choose t-U.card.choose t := by
 have q:aA (V.powersetCard t) V U=V.powersetCard t \ U.powersetCard t := by
  ext E
  constructor
  ·intro m
   obtain ⟨h,_,o⟩ := mem_filter.mp m
   exact mem_sdiff.mpr ⟨h,fun a=>o (mem_powersetCard.mp a).1⟩
  intro m
  obtain ⟨h,no⟩ := mem_sdiff.mp m
  obtain ⟨i,e⟩ := mem_powersetCard.mp h
  exact mem_filter.mpr ⟨h,i,fun a=>no (mem_powersetCard.mpr ⟨a,e⟩)⟩
 have i:U.powersetCard t⊆V.powersetCard t := by
  intro E m
  obtain ⟨a,c⟩ := mem_powersetCard.mp m
  exact mem_powersetCard.mpr ⟨a.trans sub,c⟩
 rw [q,card_sdiff_of_subset i,card_powersetCard,card_powersetCard]
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Ŗ Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {t h b:ℕ} {H:α→Finset (Fin n)} {G:Ő n t}
 {U Y:Finset (Fin n)} {S:Finset (Finset (Fin n))} {x:Fin n} {u ρ:ℝ}
variable {w:ℕ} {D:Finset (Fin w)} {Z:Finset (Fin n)}
def points (D:Finset (Fin w)) (f:Fin w ↪ Fin n) := D.map f
def Ϧ (D:Finset (Fin w)) (Y:Finset (Fin n)) :=
 ϣ univ (points D) Y
theorem move (eq:Y.card=Z.card):
 ∃e:Equiv.Perm (Fin n),Y.map e.toEmbedding=Z := by
 let u := Fintype.equivOfCardEq (α := {x // x∈Y}) (β := {x // x∈Z}) (by simpa using eq)
 let v := Fintype.equivOfCardEq (α := {x // x∉Y}) (β := {x // x∉Z})
  (by simp [Fintype.card_subtype_compl,eq])
 let e := (Equiv.sumCompl (fun x=>x∈Y)).symm.trans
  ((Equiv.sumCongr u v).trans (Equiv.sumCompl (fun x=>x∈Z)))
 refine ⟨e,eq_of_subset_of_card_le ?_ (by rw [card_map,eq])⟩
 intro x m
 obtain ⟨y,h,rfl⟩ := mem_map.mp m
 change e y∈Z
 simp only [e,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos h]
 exact (u ⟨y,h⟩).property
theorem e5 (D:Finset (Fin w)) (eq:Y.card=Z.card):
 (Ϧ D Y).card=(Ϧ D Z).card := by
 obtain ⟨e,rfl⟩ := move eq
 apply card_bij (fun f _=>f.trans e.toEmbedding)
 ·intro f m
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [points,←Finset.map_map]
  exact map_subset_map.mpr (mem_filter.mp m).2
 ·intro f _ g _ h
  apply Function.Embedding.ext
  intro x
  exact e.injective (congrArg (fun z:Fin w ↪ Fin n=>z x) h)
 intro g m
 let f := g.trans e.symm.toEmbedding
 have h:f.trans e.toEmbedding=g := by ext x;simp [f]
 refine ⟨f,mem_filter.mpr ⟨mem_univ _,?_⟩,h⟩
 have b := (mem_filter.mp m).2
 change Y.map e.toEmbedding⊆points D g at b
 rw [←h,points,←Finset.map_map] at b
 exact map_subset_map.mp b
theorem gI (D:Finset (Fin w)) (Y:Finset (Fin n)):
 n.choose Y.card*(Ϧ D Y).card=n.descFactorial w*D.card.choose Y.card := by
 let t := Y.card
 have eq:n.choose t*(Ϧ D Y).card=
  ∑e:Œ n t,∑f:Fin w ↪ Fin n,if e.val⊆points D f then 1 else 0 := by
  have same (e:Œ n t):(Ϧ D e.val).card=(Ϧ D Y).card :=
   e5 _ e.property
  simp only [←card_filter]
  change _=∑e:Œ n t,(Ϧ D e.val).card
  rw [sum_congr rfl (fun i _=>same i),sum_const,Nat.nsmul_eq_mul,card_univ,aG,N]
 rw [eq,sum_comm]
 have count (f:Fin w ↪ Fin n):
  (∑e:Œ n t,if e.val⊆points D f then 1 else 0)=D.card.choose t := by
  rw [←card_filter]
  exact (ŗ.ϰ _ _).trans (by rw [points,card_map])
 rw [sum_congr rfl (fun i _=>count i),sum_const,Nat.nsmul_eq_mul,card_univ,
  Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Ŗ Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {t h b:ℕ} {H:α→Finset (Fin n)} {G:Ő n t}
 {U Y:Finset (Fin n)} {S:Finset (Finset (Fin n))} {x:Fin n} {u ρ:ℝ}
variable {w:ℕ} {D:Finset (Fin w)} {Z:Finset (Fin n)}
def multiplicity (n t:ℕ) (D:Finset (Fin w)) :=
 n.descFactorial w*D.card.choose t/n.choose t
theorem aY (D:Finset (Fin w)) (e:Y.card=t):
 multiplicity n t D=(Ϧ D Y).card := by
 subst t
 have le:Y.card≤n := by simpa using card_le_univ Y
 rw [multiplicity,←gI D Y,Nat.mul_div_cancel_left _ (Nat.choose_pos le)]
theorem a6 (hn:t≤n) (D:Finset (Fin w)):
 n.choose t*multiplicity n t D=n.descFactorial w*D.card.choose t := by
 obtain ⟨Y,_,e⟩ := exists_subset_card_eq (show t≤(univ:Finset (Fin n)).card by simpa)
 rw [aY D e,←e,gI]
theorem multiplicity_pos (hn:w≤n) (m:t≤D.card):0< multiplicity n t D := by
 have le:D.card≤w := by simpa using card_le_univ D
 have h := a6 (m.trans (le.trans hn)) D
 have p:0<n.descFactorial w*D.card.choose t := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos hn)) (Nat.choose_pos m)
 exact Nat.pos_of_ne_zero fun z=>p.ne' (by rw [←h,z,mul_zero])
theorem eE (hn:t<n) (D:Finset (Fin w)):
 (n-t)*multiplicity n (t+1) D=(D.card-t)*multiplicity n t D := by
 apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos hn.le)
 calc
  _=(t+1)*(n.choose (t+1)*multiplicity n (t+1) D) := by
   rw [←mul_assoc,←Nat.choose_succ_right_eq]
   ring
  _=n.descFactorial w*(D.card.choose (t+1)*(t+1)) := by
   rw [a6 hn];ring
  _=(D.card-t)*(n.choose t*multiplicity n t D) := by
   rw [Nat.choose_succ_right_eq,a6 hn.le];ring
  _=_ := by ring
local instance (priority := high) embeddingEq (w n:ℕ):DecidableEq (Fin w ↪ Fin n) :=
 fun i j=>Classical.propDecidable (i=j)
theorem f9 (D:Finset (Fin w)) (a:Y.card=t) (b:Z.card=t)
 (ne:Y≠Z):
 (Ϧ D Y∩Ϧ D Z).card≤ multiplicity n (t+1) D := by
 obtain ⟨x,i,j⟩ := not_subset.mp (show ¬Z⊆Y from fun s=>
  ne (eq_of_subset_of_card_le s (a.trans b.symm).le).symm)
 rw [aY D (show (insert x Y).card=t+1 by rw [card_insert_of_notMem j,a])]
 apply card_le_card
 intro f m
 obtain ⟨u,v⟩ := mem_inter.mp m
 exact mem_filter.mpr ⟨mem_univ _,insert_subset ((mem_filter.mp v).2 i) (mem_filter.mp u).2⟩
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Ŗ Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {t h b:ℕ} {H:α→Finset (Fin n)} {G:Ő n t}
 {U Y:Finset (Fin n)} {S:Finset (Finset (Fin n))} {x:Fin n} {u ρ:ℝ}
variable {w:ℕ} {D:Finset (Fin w)} {Z:Finset (Fin n)}
open Ų
def ϒ (n t:ℕ) (D:Finset (Fin w)) (s:ℝ) :=
 tick (s/multiplicity n t D)
theorem aT (n t:ℕ) (D:Finset (Fin w)) (sp:0≤ s):0≤ϒ n t D s :=
 br (by positivity)
theorem c8 (n t:ℕ) (D:Finset (Fin w)) (s:ℝ):ϒ n t D s≤1 := bB _
theorem kQ (hn:w≤n) (m:t≤D.card) (s:ℝ):
 ϒ n t D s*multiplicity n t D≤ s := by
 have p:0<(multiplicity n t D:ℝ) := Nat.cast_pos.mpr (multiplicity_pos hn m)
 exact (le_div_iff₀ p).mp (fk _)
theorem ed (hn:w≤n) (big:t<n) (m:t≤D.card)
 (sp:0≤ s) (ss:s≤1):
 Regular univ (points D:(Fin w ↪ Fin n)→Finset (Fin n)) t w
  (ϒ n t D s) (tick s) ((w:ℝ)/(n-t:ℕ)) := by
 have pos:0<(multiplicity n t D:ℝ) := Nat.cast_pos.mpr (multiplicity_pos hn m)
 have le:D.card≤w := by simpa using card_le_univ D
 have b := (kQ hn m s).trans ss
 constructor
 ·intro f _
  rwa [points,card_map]
 ·intro Y e
  apply lz (filter_subset _ _)
  change ((Ϧ D Y).card:ℝ)*(s/multiplicity n t D)=s
  rw [←aY D e,mul_div_cancel₀ _ pos.ne']
 ·intro Y e
  rwa [aY D e] at b
 intro Y Z a e ne
 have np:0<((n-t:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt big)
 have pair := f9 D a e ne
 apply le_trans (mul_le_mul_of_nonneg_left
  (Nat.cast_le.mpr pair) (aT n t D sp))
 apply (le_div_iff₀' np).mpr
 have eq:((n-t:ℕ):ℝ)*multiplicity n (t+1) D=
  ((D.card-t:ℕ):ℝ)*multiplicity n t D := by exact_mod_cast eE big D
 rw [mul_left_comm,eq,mul_left_comm]
 exact (mul_le_of_le_one_right (Nat.cast_nonneg _) b).trans (by exact_mod_cast
  ((Nat.sub_le D.card t).trans le))
theorem e9 (b:ℕ) (m:t≤D.card) (sp:0≤ s) (ss:s≤1)
 {ε:ℝ} (ep:0<ε) (dp:0<δ):
 ∀ᶠ n:ℕ in atTop,pr (univ:Finset (Fin w ↪ Fin n)) (ϒ n t D s)
  (fun X=>¬Uniform (sample t (points D) X) b (tick s) δ)≤ε := by
 obtain ⟨N,big⟩ := exists_nat_gt (((2:ℝ)^b)^2*w/δ)
 filter_upwards [iH b w ep dp,eventually_ge_atTop w,eventually_gt_atTop (N+t)]
  with n h hn tall
 have pos:0<((n-t:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
 apply h (ed hn (by omega) m sp ss) (aT _ _ _ sp)
  (c8 _ _ _ _) (br sp) (bB _) (by positivity)
 rw [←mul_div_assoc]
 apply (div_le_iff₀ pos).mpr
 rw [mul_comm δ]
 exact (div_le_iff₀ dp).mp (big.le.trans (by exact_mod_cast (show N≤n-t by omega)))
end
end ő.Pattern
end
end
section
section
namespace ő.ŗ
open Finset
open scoped Classical
noncomputable section
variable {n N t k m:ℕ} {h:n≤N} {U:Finset (Fin n)} {c:Œ n t→ℕ}
 {V W:Ő n t}
open ŕ
def place (f:Fin n ↪ Fin N) (k:ℕ):Œ n k ↪ Œ N k where
 toFun T := ⟨T.val.map f,by rw [card_map,T.property]⟩
 inj' := fun _ _ eq=>Subtype.ext (map_inj.mp (congrArg Subtype.val eq))
theorem bO (f:Fin n ↪ Fin N) (t:ℕ) (U:Finset (Fin n)):
 ŭ t (U.map f)=(ŭ t U).map (place f t) := by
 ext e
 constructor
 ·intro he
  obtain ⟨A,inc,eq⟩ := subset_map_iff.mp (mem_filter.mp he).2
  have sz := e.property
  rw [eq,card_map] at sz
  exact mem_map.mpr ⟨⟨A,sz⟩,mem_filter.mpr ⟨mem_univ _,inc⟩,Subtype.ext eq.symm⟩
 intro he
 obtain ⟨a,ha,rfl⟩ := mem_map.mp he
 exact mem_filter.mpr ⟨mem_univ _,map_subset_map.mpr (mem_filter.mp ha).2⟩
variable {ι:Type} {F:Ő N k} {f:ι→(Fin n ↪ Fin N)}
end
end ő.ŗ
end
end
section
section
namespace ő.Ž
open Finset ϥ
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Ő n k}
open Pattern Ų Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Ő n t} {F:Ő n k}
 {R:Finset (Ő n t)→Ő n t→Prop} {p x θ s:ℝ}
open ŗ ŕ
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
def cF (t:ℕ) (f:Fin w ↪ Fin n) := ŭ t (points univ f)
theorem lY (t:ℕ) (f:Fin w ↪ Fin n):
 cF t f=(univ:Ő w t).map (place f t) := by
 rw [cF,points,bO,show ŭ t (univ:Finset (Fin w))=univ by
  ext;simp [ŭ]]
end
end ő.Ž
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
variable {Y:Finset (Fin n)} {w:ℕ} {D:Finset (Fin w)} {s:ℝ}
open Ų Ŗ
theorem hH (b:ℕ) (m:t≤D.card) (sp:0<s) (ss:s≤1)
 (ep:0<ε) (dp:0<δ):
 ∀ᶠ n:ℕ in atTop,pr (univ:Finset (Fin w ↪ Fin n)) (ϒ n t D s)
  (fun X=>¬ű (sample t (points D) X) b (tick s) δ)≤ε := by
 have pos := (half_pos sp).trans_le (dI sp.le ss)
 obtain ⟨η,p,good⟩ := iv b t pos (bB _) dp
 filter_upwards [e9 b m sp.le ss ep p,good] with n ok a
 exact le_trans (Ź (aT _ _ _ sp.le) (c8 _ _ _ _)
  (fun X _ no h=>no (a _ h))) ok
def scale (n k t r:ℕ) (a:ℝ) := a^(k.choose t-r.choose t)*(n:ℝ)^(k-r)
theorem ű.dD (h:ű G b a δ) (small:Y.card≤k) (le:k≤b)
 (hn:k≤n):
 (1-δ)*scale n k t Y.card a≤(š G k Y).card*((k-Y.card).factorial:ℝ)∧
 (š G k Y).card*((k-Y.card).factorial:ℝ)≤(1+δ)*scale n k t Y.card a := by
 obtain ⟨V,i,_,v⟩ := exists_subsuperset_card_eq (subset_univ Y) small
  (by simpa using hn:k≤(univ:Finset (Fin n)).card)
 have inj:Set.InjOn (id:Fin n→Fin n) ↑Y := Function.injective_id.injOn
 have q := h (P := V.powersetCard t) (fun _ p=>(mem_powersetCard.mp p).2)
  inj i (v.trans_le le)
 rw [dX inj i,expected,bQ i,v,Nat.cast_mul,image_id] at q
 exact q
theorem ű.ŵ (h:ű G b a δ) (small:Y.card<t) (le:t≤b)
 (hn:t≤n):
 (1-δ)*(a*n^(t-Y.card))≤degree G Y*((t-Y.card).factorial:ℝ)∧
 degree G Y*((t-Y.card).factorial:ℝ)≤(1+δ)*(a*n^(t-Y.card)) := by
 have eq:(š G t Y).card=degree G Y := by
  symm
  apply card_bij (fun e _=>e.val)
  ·intro e m
   obtain ⟨g,i⟩ := mem_filter.mp m
   refine Ũ.mpr ⟨e.property,i,?_⟩
   intro u j _
   have r:u=e := Subtype.ext (eq_of_subset_of_card_le j (by rw [u.property,e.property]))
   exact r.symm▸g
  ·exact fun _ _ _ _ a=>Subtype.ext a
  intro W m
  obtain ⟨e,i,r⟩ := Ũ.mp m
  refine ⟨⟨W,e⟩,mem_filter.mpr ⟨r _ (Subset.refl _) ?_,i⟩,rfl⟩
  exact fun d=>small.not_ge (e▸card_le_card (show W⊆Y from d))
 simpa only [eq,scale,Nat.choose_self,Nat.choose_eq_zero_of_lt small,Nat.sub_zero,pow_one]
  using h.dD small.le le hn
end
end ő.Pattern
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open ť Ř ŕ
variable {A V W:Ő n t} {K Q F:Ő n k} {tiles Ŭ:Finset (Ő n t)}
 {f g u:Word n t M} {γ c D L α C₀ ξ:ℝ}
variable {z y:Finset (Fin n)→ZMod M} {S:Finset (Fin n)}
 {C:ℝ}
structure Ϭ (tiles:Finset (Ő n t)) (A:Ő n t):Prop where
 sep:Ŕ tiles
 cover:∀e∈A,∃T∈tiles,e∈T
theorem Ϭ.div (part:Ϭ tiles A) (sub:V⊆A)
 (h:ϛ k tiles V):ź k (Ŷ V) := by
 apply Ϫ.dvd_iff.mpr
 intro j lt U
 let xs := fun T=>(V∩T).filter fun e=>U.val⊆e.val
 have eq:(V.filter fun e=>U.val⊆e.val)=tiles.biUnion xs := by
  ext e
  constructor
  ·intro m
   obtain ⟨i,b⟩ := mem_filter.mp m
   obtain ⟨T,u,v⟩ := part.cover _ (sub i)
   exact mem_biUnion.mpr ⟨T,u,mem_filter.mpr ⟨mem_inter.mpr ⟨i,v⟩,b⟩⟩
  intro m
  obtain ⟨T,_,u⟩ := mem_biUnion.mp m
  exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp u).1).1,(mem_filter.mp u).2⟩
 have dj:Set.PairwiseDisjoint ↑tiles xs := by
  intro T a B b ne
  exact (part.sep T a B b ne).mono
   ((filter_subset _ _).trans inter_subset_right) ((filter_subset _ _).trans inter_subset_right)
 rw [degree,eq,card_biUnion dj]
 exact dvd_sum fun T m=>Ϫ.dvd_iff.mp (h T m) j lt U
def aB (k t:ℕ) (z:Finset (Fin n)→ZMod M) :=
 ∀S∈lower n t,(ő.L k t S.card:ZMod M)*z S=0
def term (A:Ő n t) (z:Finset (Fin n)→ZMod M) (S:Finset (Fin n)):
    Word n t M := fun e=>if e∈A∧S⊆e.val then z S else 0
def relation (A:Ő n t) (z:Finset (Fin n)→ZMod M):Word n t M :=
 ∑S∈lower n t,term A z S
omit [NeZero M] in
theorem aB.pair (kill:aB k t z) (s:S∈lower n t)
 (sub:V⊆A) (div:ź k (Ŷ V)):pair (term A z S) V=0 := by
 have eq:V.filter (fun e=>e∈A∧S⊆e.val)=V.filter (fun e=>S⊆e.val) := by
  ext e
  by_cases m:e∈V
  ·simp [m,sub m]
  simp [m]
 rw [œ.pair]
 simp only [term,←sum_filter,eq,sum_const,nsmul_eq_mul]
 change (degree V S:ZMod M)*z S=0
 obtain ⟨p,h⟩ := Ϫ.dvd_iff.mp div _ (mem_filter.mp s).2 (⟨S,rfl⟩:Œ n S.card)
 change degree V S=ő.L k t S.card*p at h
 rw [h,Nat.cast_mul,mul_right_comm,kill _ s,zero_mul]
theorem aB.global (kill:aB k t z) (s:S∈lower n t)
 (part:Ϭ tiles A):term A z S∈ś M k tiles A := by
 refine mem_filter.mpr ⟨ţ.mpr ⟨fun e h=>by simp [term,h],?_⟩,fun _=>
  kill.pair s⟩
 exact fun _ sub h=>kill.pair s sub (part.div sub h)
theorem aB.relation (kill:aB k t z) (part:Ϭ tiles A):
 œ.relation A z∈ś M k tiles A :=
 fs _ _ fun _ m=>kill.global m part
omit [NeZero M] in
theorem eK (z:Finset (Fin n)→ZMod M) {e:Œ n t} (m:e∈A):
 relation A z e=∑S∈e.val.powerset.erase e.val,z S := by
 have eq:(lower n t).filter (fun S=>S⊆e.val)=e.val.powerset.erase e.val := by
  ext S
  simp only [lower,mem_filter,mem_univ,true_and,mem_erase,mem_powerset]
  refine ⟨fun p=>⟨fun a=>p.1.ne (by rw [a,e.property]),p.2⟩,?_⟩
  exact fun p=>⟨lt_of_not_ge fun b=>p.1
   (eq_of_subset_of_card_le p.2 (e.property.le.trans b)),p.2⟩
 simp only [relation,Finset.sum_apply,term,m,true_and,←sum_filter,eq]
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open ť Ř ŕ
variable {A V W:Ő n t} {K Q F:Ő n k} {tiles Ŭ:Finset (Ő n t)}
 {f g u:Word n t M} {γ c D L α C₀ ξ:ℝ}
variable {z y:Finset (Fin n)→ZMod M} {S:Finset (Fin n)}
 {C:ℝ}
def cr (t:ℕ) (z:Finset (Fin n)→ZMod M) := (lower n t).filter fun S=>z S≠0
def aC (t:ℕ) (α:ℝ) (z:Finset (Fin n)→ZMod M) :=
 ∑S∈cr t z,reference t α S
omit [NeZero M] in
theorem dV (ap:0≤α) (z:Finset (Fin n)→ZMod M):
 0≤aC t α z := sum_nonneg fun _ _=>by unfold reference;positivity
omit [NeZero M] in
theorem kw (ap:0≤α) (z y:Finset (Fin n)→ZMod M):
 aC t α (z+y)≤aC t α z+aC t α y := by
 have sub:cr t (z+y)⊆cr t z∪cr t y := by
  intro S m
  obtain ⟨b,no⟩ := mem_filter.mp m
  by_cases a:z S=0
  ·exact mem_union_right _ (mem_filter.mpr ⟨b,by simpa [a] using no⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨b,a⟩)
 unfold aC
 refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by unfold reference;positivity)).trans ?_
 rw [←sum_union_inter]
 exact le_add_of_nonneg_right (sum_nonneg (fun _ _=>by unfold reference;positivity))
omit [NeZero M] in
theorem aB.add (a:aB k t z) (b:aB k t y):aB k t (z+y) := by
 intro S h
 rw [Pi.add_apply,mul_add,a S h,b S h,zero_add]
omit [NeZero M] in
theorem iq (A:Ő n t) (z y:Finset (Fin n)→ZMod M):
 relation A (z+y)=relation A z+relation A y := by
 unfold relation
 rw [←sum_add_distrib]
 apply sum_congr rfl
 intro S _
 funext e
 simp only [term,Pi.add_apply]
 split<;>simp
omit [NeZero M] in
theorem di (A:Ő n t) (z:Finset (Fin n)→ZMod M):
 (∑S∈cr t z,term A z S)=relation A z := by
 apply sum_subset (filter_subset _ _)
 intro S h m
 have eq:z S=0 := by_contra fun a=>m (mem_filter.mpr ⟨h,a⟩)
 funext e
 simp [term,eq]
def aM (M:ℕ) [NeZero M] (tiles:Finset (Ő n t))
    (A:Ő n t) (K:Ő n k) (α γ L:ℝ) :=
 ∀f∈code M k tiles A,∃z:Finset (Fin n)→ZMod M,aB k t z∧
  γ*(L*wt (f-relation A z)+aC t α z)≤
    γ/2*(L*wt f)+L*(Ś K f).card
theorem aM.bN (p:aM M tiles A K α γ L)
 (part:Ϭ tiles A) (ap:0<α) (lp:0<L) (gp:0<γ):
 Ϯ M tiles A K (γ/2) := by
 intro f m
 obtain ⟨b,r⟩ := mem_filter.mp m
 obtain ⟨z,h,Š⟩ := p f b
 have le:wt f≤wt (f-relation A z) := by
  rw [sub_eq_add_neg]
  exact le_of_not_gt fun x=>(dM x).not_ge (r _ (aO (h.relation part)))
 have a := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (mul_pos gp lp).le
 apply le_of_mul_le_mul_left _ lp
 linarith only [Š,a,mul_nonneg gp.le (dV (t := t) ap.le z)]
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open ť Ř ŕ
variable {A V W:Ő n t} {K Q F:Ő n k} {tiles Ŭ:Finset (Ő n t)}
 {f g u:Word n t M} {γ c D L α C₀ ξ:ℝ}
variable {z y:Finset (Fin n)→ZMod M} {S:Finset (Fin n)}
 {C:ℝ}
theorem aM.lh (p:aM M tiles A K α γ L)
 (part:Ϭ tiles A) (inc:covered t K⊆A)
 (ap:0<α) (lp:0<L) (gp:0<γ)
 (m:f∈ś M k tiles A):
 ∃z:Finset (Fin n)→ZMod M,aB k t z∧relation A z=f∧
  aC t α z≤L*wt f := by
 induction a:wt f using Nat.strong_induction_on generalizing f with
 | h u ih=>
   by_cases b:wt f=0
   ·have eq:f=0 := by
     funext e
     exact of_not_not fun ne=>notMem_empty e (α := Œ n t)
      ((card_eq_zero.mp b:supp f= ∅)▸(mem_supp.mpr ne:e∈supp f))
    refine ⟨0,fun _ _=>by simp,?_,?_⟩
    ·rw [eq,←di]
     simp [cr]
    simp [aC,cr,show u=0 by omega]
   obtain ⟨z,h,Š⟩ := p _ (mem_filter.mp m).1
   let g := f-relation A z
   have mem:g∈ś M k tiles A := by
    rw [show g=f+ -relation A z from sub_eq_add_neg _ _]
    exact aH m (aO (h.relation part))
   rw [eg m inc,card_empty,Nat.cast_zero,mul_zero,add_zero] at Š
   have c:L*(wt g:ℝ)+aC t α z≤L*wt f/2 := by
    apply le_of_mul_le_mul_left _ gp
    unfold g
    linarith only [Š]
   have ht:wt g<u := by
    have pos:0<(wt f:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero b)
    have r:(wt g:ℝ)<wt f := by
     apply lt_of_mul_lt_mul_left _ lp.le
     linarith only [c,mul_pos lp pos,dV (t := t) ap.le z]
    rw [←a]
    exact_mod_cast r
   obtain ⟨y,c6,eq,l⟩ := ih _ ht mem rfl
   refine ⟨y+z,c6.add h,?_,(kw ap.le _ _).trans ?_⟩
   ·rw [iq,eq,show g=f-relation A z from rfl,sub_add_cancel]
   rw [←a]
   linarith only [c,l,mul_nonneg lp.le (Nat.cast_nonneg (wt f):(0:ℝ)≤_)]
theorem aM.nG (p:aM M tiles A K α γ L)
 (part:Ϭ tiles A) (inc:covered t K⊆A)
 (ap:0<α) (lp:0<L) (gp:0<γ):
 a7 M k tiles A α L := by
 intro f m
 obtain ⟨z,h,eq,l⟩ := p.lh part inc ap lp gp m
 refine ⟨cr t z,filter_subset _ _,term A z,(di A z).trans eq,l,?_⟩
 intro S s
 refine ⟨h.global (mem_filter.mp s).1 part,?_⟩
 intro e a
 exact mem_filter.mpr (by_contra fun b=>
  mem_supp.mp a (show term A z S e=0 from if_neg b))
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open ť Ř ŕ
variable {A V W:Ő n t} {K Q F:Ő n k} {tiles Ŭ:Finset (Ő n t)}
 {f g u:Word n t M} {γ c D L α C₀ ξ:ℝ}
variable {z y:Finset (Fin n)→ZMod M} {S:Finset (Fin n)}
 {C:ℝ}
open ŗ
structure ū (n k t:ℕ) where
 R:Finset (Fin n)
 size:2*t≤R.card
 p:Œ n t→Option (Œ n k)
 U:Œ n t→Finset (Fin n)
 X:Œ n t→Finset (Fin n)
variable {i:ū n k t} {e u:Œ n t} {B:Œ n k}
def ū.ό (i:ū n k t) (f:Word n t M) :=
 project i.R (anchors i.size).choose i.p f
def ū.Reaches (i:ū n k t) (S:Finset (Fin n)) (u:Œ n t) :=
 ∃y:Œ n t,y.val⊆i.R∪S∧
  (u=y∨∃B,i.p y=some B∧u.val⊆B.val)
def ū.ak (i:ū n k t) (A:Ő n t) (e:Œ n t) :=
 Disjoint e.val i.R∧i.p e=none∧
  (∀y:Œ n t,y.val⊆i.R∪e.val→b8 (i.U e) A i.p y)∧
  i.U e⊆i.X e∧k+t≤(i.X e \ i.U e).card∧
  ∀y:Œ n t,y.val⊆i.X e→¬y.val⊆i.U e→y∈A
def ū.aV (i:ū n k t) (α:ℝ) (u:Œ n t) :=
 ∑S∈lower n t with Disjoint S i.R∧i.Reaches S u,reference t α S
def ū.a5 (i:ū n k t) (A:Ő n t) (u:Œ n t) :=
 A.filter fun e=>¬i.ak A e∧i.Reaches e.val u
def ū.search (i:ū n k t) (A:Ő n t) (B:Œ n k) :=
 A.filter fun e=>i.ak A e∧B.val⊆i.X e
omit [NeZero M] in
theorem ū.c6 (i:ū n k t) (f:Word n t M):aB k t (i.ό f) :=
 fun S _=>f6 _ _ _ _ S
omit [NeZero M] in
theorem ū.witness (m:i.ό f S≠0):
 Disjoint S i.R∧∃u∈supp f,i.Reaches S u := by
 obtain ⟨dj,y,sub,nz⟩ := fr (anchors i.size).choose_spec i.p f m
 refine ⟨dj,?_⟩
 by_cases a:f y=0
 ·have h:(∑B:Œ n k with i.p y=some B,pair f (covered t {B}))≠0 :=
   fun b=>nz (by rw [cN,a,b,sub_zero])
  obtain ⟨B,hB,q⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨u,j,v⟩ := exists_ne_zero_of_sum_ne_zero q
  exact ⟨u,mem_supp.mpr v,y,sub,.inr ⟨B,(mem_filter.mp hB).2,by
   simpa [ũ.ř] using j⟩⟩
 exact ⟨y,mem_supp.mpr a,y,sub,.inl rfl⟩
omit [NeZero M] in
theorem ū.hI (m:e∈A) (err:f e≠relation A (i.ό f) e):
 ∃u∈supp f,i.Reaches e.val u := by
 by_cases a:f e=0
 ·rw [a,eK _ m] at err
  obtain ⟨S,j,b⟩ := exists_ne_zero_of_sum_ne_zero (Ne.symm err)
  obtain ⟨_,u,s,y,h,c⟩ := ū.witness b
  exact ⟨u,s,y,h.trans (union_subset_union (Subset.refl _)
   (mem_powerset.mp (mem_of_mem_erase j))),c⟩
 exact ⟨e,mem_supp.mpr a,e,subset_union_right,.inl rfl⟩
omit [NeZero M] in
theorem ū.find (ht:t≤k) (m:e∈A) (good:i.ak A e)
 (err:f e≠relation A (i.ό f) e):
 ∃B∈Ś (Ű A (∅ :Ő n k)) f,e∈i.search A B := by
 obtain ⟨dj,none,b8,sub,room,ready⟩ := good
 by_contra no
 have test:bI k (i.X e) (i.U e) A f := by
  refine ⟨sub,room,ready,?_⟩
  intro B s v
  by_contra b
  have l:B∈Ű A (∅ :Ő n k) :=
   mem_filter.mpr ⟨mem_univ _,notMem_empty _,fun y h=>
    v (ũ.ř.mpr ⟨B,mem_singleton_self _,h⟩)⟩
  exact no ⟨B,mem_filter.mpr ⟨l,b⟩,
   mem_filter.mpr ⟨m,⟨dj,none,b8,sub,room,ready⟩,s⟩⟩
 rw [eK _ m] at err
 exact err (test.recover ht (anchors i.size).choose_spec dj none b8)
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open ť Ř ŕ
variable {A V W:Ő n t} {K Q F:Ő n k} {tiles Ŭ:Finset (Ő n t)}
 {f g u:Word n t M} {γ c D L α C₀ ξ:ℝ}
variable {z y:Finset (Fin n)→ZMod M} {S:Finset (Fin n)}
 {C:ℝ}
open ŗ
variable {i:ū n k t} {e u:Œ n t} {B:Œ n k}
omit [NeZero M] in
theorem ū.kx (i:ū n k t) (ap:0<α) (f:Word n t M):
 aC t α (i.ό f)≤∑u∈supp f,i.aV α u := by
 unfold aC cr ū.aV
 simp only [sum_filter]
 rw [sum_comm (s := supp f)]
 apply sum_le_sum
 intro S _
 have h (u:Œ n t) (_:u∈supp f):
  0≤ if Disjoint S i.R∧i.Reaches S u then reference t α S else 0 := by
  unfold reference;split<;>positivity
 split
 ·rename_i b
  obtain ⟨d,u,m,r⟩ := ū.witness b
  exact le_trans (le_of_eq (if_pos (show Disjoint S i.R∧i.Reaches S u
   from ⟨d,r⟩)).symm) (single_le_sum h m)
 exact sum_nonneg h
omit [NeZero M] in
theorem ū.jX (i:ū n k t) (ht:t≤k)
 (off:∀e∉A,f e=0):
 wt (f-relation A (i.ό f))≤
  (∑u∈supp f,(i.a5 A u).card)+
  ∑B∈Ś (Ű A (∅ :Ő n k)) f,(i.search A B).card := by
 let W := (supp f).biUnion (i.a5 A)
 let Z := (Ś (Ű A (∅ :Ő n k)) f).biUnion (i.search A)
 have sub:supp (f-relation A (i.ό f))⊆W∪Z := by
  intro e m
  have err:f e≠relation A (i.ό f) e :=
   sub_ne_zero.mp (mem_supp.mp m)
  have a:e∈A := by
   by_contra out
   apply err
   simp [relation,Finset.sum_apply,term,out,off e out]
  by_cases good:i.ak A e
  ·exact mem_union_right _ (mem_biUnion.mpr (i.find ht a good err))
  obtain ⟨u,b,c⟩ := ū.hI a err
  exact mem_union_left _ (mem_biUnion.mpr ⟨u,b,mem_filter.mpr ⟨a,good,c⟩⟩)
 exact ((card_le_card sub).trans (card_union_le _ _)).trans
  (Nat.add_le_add card_biUnion_le card_biUnion_le)
structure ū.Ū {ι:Type} (I:Finset ι) (P:ι→ū n k t)
 (w:ι→ℝ) (A:Ő n t) (α γ L:ℝ):Prop where
 positive:∀j∈I,0<w j
 norm:∑j∈I,w j=1
 aV:∀u∈A,∑j∈I,w j*(P j).aV α u≤L/4
 a5:∀u∈A,∑j∈I,w j*((P j).a5 A u).card≤1/4
 search:∀B∈Ű A (∅ :Ő n k),γ*(∑j∈I,w j*((P j).search A B).card)≤1
end
end ő.œ
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open ť Ř ŕ
variable {A V W:Ő n t} {K Q F:Ő n k} {tiles Ŭ:Finset (Ő n t)}
 {f g u:Word n t M} {γ c D L α C₀ ξ:ℝ}
variable {z y:Finset (Fin n)→ZMod M} {S:Finset (Fin n)}
 {C:ℝ}
open ŗ
variable {i:ū n k t} {e u:Œ n t} {B:Œ n k}
variable {ι:Type} {I:Finset ι} {P:ι→ū n k t} {w:ι→ℝ}
omit [NeZero M] in
theorem ū.Ū.lL (bg:ū.Ū I P w A α γ L) (ap:0<α)
 (inc:supp f⊆A):
 ∑j∈I,w j*aC t α ((P j).ό f)≤wt f*(L/4) := by
 apply le_trans (sum_le_sum (fun j m=>mul_le_mul_of_nonneg_left
  ((P j).kx ap f) (bg.positive _ m).le))
 simp only [mul_sum]
 rw [sum_comm]
 exact (sum_le_sum (fun u m=>bg.aV _ (inc m))).trans_eq
  (by rw [sum_const,nsmul_eq_mul,wt])
omit [NeZero M] in
theorem ū.Ū.kE (bg:ū.Ū I P w A α γ L) (ht:t≤k)
 (gp:0<γ) (off:∀e∉A,f e=0):
 γ*(∑j∈I,w j*wt (f-relation A ((P j).ό f)))≤
   γ*(wt f/4)+(Ś (Ű A (∅ :Ő n k)) f).card := by
 let N := Ś (Ű A (∅ :Ő n k)) f
 have inc:supp f⊆A := fun e h=>by_contra fun a=>mem_supp.mp h (off _ a)
 have per (j) (h:j∈I):
  w j*wt (f-relation A ((P j).ό f))≤
  (∑u∈supp f,w j*((P j).a5 A u).card)+
  ∑B∈N,w j*((P j).search A B).card := by
  rw [←mul_sum,←mul_sum,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (bg.positive _ h).le
  exact_mod_cast (P j).jX ht off
 apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum per) gp.le)
 rw [sum_add_distrib,mul_add]
 apply add_le_add
 ·apply mul_le_mul_of_nonneg_left _ gp.le
  rw [sum_comm]
  apply (sum_le_sum (fun u m=>bg.a5 _ (inc m))).trans_eq
  rw [sum_const,nsmul_eq_mul,wt]
  ring
 rw [sum_comm,mul_sum]
 apply (sum_le_sum (fun B (m:B∈N)=>bg.search _ (mem_filter.mp m).1)).trans_eq
 rw [sum_const,nsmul_eq_mul,mul_one]
theorem ū.Ū.projection (bg:ū.Ū I P w A α γ L) (ht:t≤k)
 (ap:0<α) (gp:0<γ) (lp:0<L):
 aM M tiles A (Ű A (∅ :Ő n k)) α γ L := by
 intro f m
 have off := (ţ.mp m).1
 have inc:supp f⊆A := fun e h=>by_contra fun a=>mem_supp.mp h (off _ a)
 have Š := bg.lL ap inc
 have err := bg.kE ht gp off
 let b := γ/2*(L*wt f)+L*(Ś (Ű A (∅ :Ő n k)) f).card
 let v j := γ*(L*wt (f-relation A ((P j).ό f))+
  aC t α ((P j).ό f))
 have total:∑j∈I,w j*v j≤∑j∈I,w j*b := by
  rw [←sum_mul,bg.norm,one_mul]
  unfold v b
  simp only [mul_left_comm (w _) γ,mul_add (w _),mul_left_comm (w _) L,←mul_sum,
   sum_add_distrib]
  linarith only [mul_le_mul_of_nonneg_left Š gp.le,
   mul_le_mul_of_nonneg_left err lp.le]
 have ne:I.Nonempty := by
  by_contra empty
  simpa [not_nonempty_iff_eq_empty.mp empty] using bg.norm
 obtain ⟨j,hj,p⟩ := exists_le_of_sum_le ne total
 exact ⟨_,(P j).c6 f,le_of_mul_le_mul_left p (bg.positive j hj)⟩
end
end ő.œ
end
end
section
section
namespace ő.Ž
open Finset ϥ
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Ő n k}
open Ř ŕ ť Ϫ Extension œ Filter Ŝ
variable {D C h E:ℕ} {G A:Ő n t} {F:Ő n k}
 {tiles:Finset (Ő n t)} {α c C₀ β ξ x:ℝ}
def a4 (k D J h:ℕ) (α β c C₀:ℝ)
    (tiles:Finset (Ő n t)) (A:Ő n t) :=
 Ŕ tiles∧Shape h tiles∧(∀T∈tiles,T⊆A)∧
 (∀e∈A,∃T∈tiles,e∈T)∧aF A α∧
 (∃L:ℝ,0<L∧a7 (modulus k) k tiles A α L∧Closed A α (3*L) C₀)∧
 (∃x:ℝ,β*B n k t≤x∧dt (modulus k) tiles A (∅ :Ő n k) c x)∧
 ∃Z:Ő n t,∃M:Finset (Finset (Fin n)),
  Ϸ D t M∧D*delta (t-1) Z≤n∧
  ∀e:Œ n t,ef M e.val→e∉Z→ϵ (k := k) J A ∅ e
theorem a4.nL (ht:t<k) (hn:2*k≤n)
 (cp:0<c) (bp:0<β) (xp:0<ξ)
 (small:2*2^k*(2*k:ℝ)*ξ≤c/2*β)
 (Ş:(delta t F:ℝ)≤c/2*β*B n k t) (few:2*J*delta t F≤B n k t)
 (a:a4 k D J h α β c C₀ tiles A):
 lF D (2*J) h α β (c/2) ξ C₀ G F tiles A := by
 obtain ⟨sep,sh,sub,cov,star,⟨L,lp,short,cl⟩,⟨x,b,raw⟩,Z,M,s,many,ext⟩ := a
 have safe := lC (F := F) raw (Ş.trans (by
  rw [mul_assoc];exact mul_le_mul_of_nonneg_left b (by positivity)))
 exact ⟨sep,sh,sub,cov,e4 ht hn xp (half_pos cp) bp small b safe.bN lp
  short cl star,⟨x,b,safe⟩,Z,M,s,many,fun e _ r z=>ga (ext _ r z) few⟩
theorem d8 (ht:t<k) (tp:1≤t)
 (cp:0<c) (cs:c≤1) (bp:0<C₀):
 ∀ᶠ h:ℕ in atTop,Admissible h k t 1→
 ∀α β:ℝ,0<α→0<β→∀J:ℕ,1≤J→
 ∃C E:ℕ,1≤C∧1≤E∧∀κ p,1≤κ→ ∀ᶠ n:ℕ in atTop,
  ∀(D:ℕ) (G:Ő n t) (F:Ő n k),E*delta t F≤B n k t→
   ∀(tiles:Finset (Ő n t)) (A:Ő n t),
    a4 k D J h α β c C₀ tiles A→fD D C κ p G F tiles A := by
 filter_upwards [ii ht tp (half_pos cp) (by linarith) bp] with h get
 intro adm α β ap vp J jp
 obtain ⟨C,pos,ξ₀,hp,a⟩ := get adm α β ap vp (2*J) (by omega)
 obtain ⟨E,e⟩ := exists_nat_gt (1/(c/2*β))
 let u := (2*2^k*(2*k:ℝ))
 have up:0<u := by
  have:0<k := by omega
  unfold u
  positivity
 let ξ := min ξ₀ (c/2*β/u)
 have xp:0<ξ := by unfold ξ;positivity
 have s:u*ξ≤c/2*β := (le_div_iff₀' up).mp (min_le_right _ _)
 refine ⟨C,max (2*J) E,pos,by omega,?_⟩
 intro κ p kp
 filter_upwards [a ξ xp (min_le_left _ _) κ p kp,eventually_ge_atTop (2*k)] with n use hn
 intro D G F few tiles A raw
 have b := (Nat.mul_le_mul_right _ (le_max_right _ _)).trans few
 have l:(E:ℝ)*delta t F≤B n k t := by exact_mod_cast b
 have Š:(delta t F:ℝ)≤c/2*β*B n k t := by
  have le := (div_lt_iff₀' (by positivity:0<c/2*β)).mp e
  calc
   _≤c/2*β*E*delta t F := by
    simpa using mul_le_mul_of_nonneg_right le.le (Nat.cast_nonneg (delta t F):(0:ℝ)≤_)
   _≤_ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left l (by positivity)
 exact use _ _ _ _ _ (raw.nL ht hn cp vp xp s Š
  ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans few))
end
end ő.Ž
end
end
section
section
namespace ő.œ
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open ť Ř ŕ
variable {A V W:Ő n t} {K Q F:Ő n k} {tiles Ŭ:Finset (Ő n t)}
 {f g u:Word n t M} {γ c D L α C₀ ξ:ℝ}
variable {z y:Finset (Fin n)→ZMod M} {S:Finset (Fin n)}
 {C:ℝ}
open ŗ
variable {i:ū n k t} {e u:Œ n t} {B:Œ n k}
variable {ι:Type} {I:Finset ι} {P:ι→ū n k t} {w:ι→ℝ}
open Ŝ Ř Extension Ϫ Ž
theorem ū.Ū.d9 {D₀ J h:ℕ} {β x:ℝ}
 (ht:t≤k) (cp:0<c) (xp:0<x) (ap:0<α) (lp:0<L)
 (bg:ū.Ū I P w A α (2*c*x) L)
 (part:Ϭ tiles A) (sh:Shape h tiles) (sub:∀T∈tiles,T⊆A)
 (ŵ:aF A α) (closure:Closed A α (3*L) C₀)
 (size:β*ő.B n k t≤x)
 (upper:(delta t (Ű A (∅ :Ő n k)):ℝ)≤x)
 (low:∀e∈A,c*x≤degree (Ű A (∅ :Ő n k)) e.val)
 (menus:∃Z:Ő n t,∃H:Finset (Finset (Fin n)),
   Ϸ D₀ t H∧D₀*delta (t-1) Z≤n∧
   ∀e:Œ n t,ef H e.val→e∉Z→ϵ (k := k) J A ∅ e):
 a4 k D₀ J h α β c C₀ tiles A := by
 have gp:0<2*c*x := by positivity
 have proj := bg.projection (M := modulus k) (tiles := tiles) ht ap gp lp
 have inc:covered t (Ű A (∅ :Ő n k))⊆A := by
  intro e m
  obtain ⟨T,u,s⟩ := ũ.ř.mp m
  exact (mem_filter.mp u).2.2 _ s
 have det := proj.bN part ap lp gp
 rw [show 2*c*x/2=c*x by ring] at det
 exact ⟨part.sep,sh,sub,part.cover,ŵ,⟨L,lp,proj.nG part inc ap lp gp,closure⟩,
  ⟨x,size,upper,low,det⟩,menus⟩
end
end ő.œ
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open ť Extension œ Ŝ
variable {A:Ő n t} {e:Œ n t} {Y:Finset (Fin n)}
 {M:Finset (Finset (Fin n))} {D J:ℕ} {c β:ℝ}
theorem eH (A:Ő n t) (k:ℕ) (e:Œ n t):
 (options A (∅ :Ő n k) e).card=(š A k e.val).card := by
 apply card_bij (fun B _=>B.val.val)
 ·intro B m
  obtain ⟨_,_,s,r⟩ := mem_filter.mp m
  refine Ũ.mpr ⟨B.val.property,s,?_⟩
  intro u h d
  exact (r u h).resolve_left (fun eq=>d (eq▸Subset.refl _))
 ·exact fun _ _ _ _ h=>Subtype.ext (Subtype.ext h)
 intro W h
 obtain ⟨size,i,f⟩ := Ũ.mp h
 refine ⟨⟨⟨W,size⟩,i⟩,mem_filter.mpr ⟨mem_univ _,notMem_empty _,i,?_⟩,rfl⟩
 intro u s
 by_cases sub:u.val⊆e.val
 ·exact Or.inl (Subtype.ext (eq_of_subset_of_card_le sub (by rw [u.property,e.property])))
 exact Or.inr (f u s sub)
theorem fZ (m:e∈A) (k:ℕ):
 degree (Ű A (∅ :Ő n k)) e.val=(š A k e.val).card := by
 rw [←eH,←bo,cm _ m]
 rfl
theorem ű.kz (h:ű G b a δ) (sub:A⊆G)
 (le:t≤b) (hn:t≤n) (dl:δ≤1) (ap:0<a):aF A a := by
 intro Y m
 have q := (h.ŵ (mem_filter.mp m).2 le hn).2
 have one:(1:ℝ)≤(t-Y.card).factorial := by exact_mod_cast Nat.factorial_pos _
 have l:((a3 A Y).card:ℝ)≤degree G Y := Nat.cast_le.mpr (degree_mono sub Y)
 exact ((l.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) one)).trans q).trans
  (mul_le_mul_of_nonneg_right (by linarith only [dl]) (by positivity))
theorem ű.i3 (h:ű G b a δ) (sub:A⊆G)
 (ht:t≤k) (le:k≤b) (hn:k≤n) (dl:δ≤1) (ap:0<a):
 (ő.delta t (Ű A (∅ :Ő n k)):ℝ)≤2*scale n k t t a := by
 have pos:0≤ scale n k t t a := by unfold scale;positivity
 rcases (univ:Ő n t).eq_empty_or_nonempty with no|ne
 ·rw [ő.delta,no,sup_empty,Nat.bot_eq_zero,Nat.cast_zero];positivity
 obtain ⟨e,_,eq⟩ := exists_mem_eq_sup _ ne (fun e=>degree (Ű A (∅ :Ő n k)) e.val)
 rw [ő.delta,eq]
 have incl:Ű A (∅ :Ő n k)⊆Ű G ∅ := by
  intro B m
  obtain ⟨i,j,u⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨i,j,fun l s=>sub (u l s)⟩
 apply le_trans (Nat.cast_le.mpr (degree_mono incl e.val))
 by_cases m:e∈G
 ·rw [fZ m]
  have q := (h.dD (e.property.trans_le ht) le hn).2
  rw [e.property] at q
  have one:(1:ℝ)≤(k-t).factorial := by exact_mod_cast Nat.factorial_pos _
  exact ((le_mul_of_one_le_right (Nat.cast_nonneg _) one).trans q).trans
   (mul_le_mul_of_nonneg_right (by linarith only [dl]) pos)
 have z:degree (Ű G (∅ :Ő n k)) e.val=0 :=
  card_eq_zero.mpr (eq_empty_of_forall_notMem fun _ h=>
   m ((mem_filter.mp (mem_filter.mp h).1).2.2 _ (mem_filter.mp h).2))
 rw [z,Nat.cast_zero]
 positivity
end
end ő.Pattern
end
end
section
namespace ő.Ϫ
open Finset ŕ Ř Extension
open scoped Classical
theorem mM {n k t C:ℕ} {P:Ő n t} {F:Ő n k} {e:Œ n t}:ϵ C P F e↔n^(k-t)≤C*
 (univ.filter fun B:Candidate k e=>B.val∉F∧e.val⊆B.val.val∧
   ∀g:Œ n t,g.val⊆B.val.val→ g=e∨g∈P).card := by
 unfold ϵ d
 have:options P F e=(univ.filter fun B:Candidate k e=>B.val∉F∧e.val⊆B.val.val∧
  ∀g:Œ n t,g.val⊆B.val.val→ g=e∨g∈P) := by
  ext B;unfold options
  exact ⟨fun h=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,fun h=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
 rw [this]
end ő.Ϫ
namespace ő
open Finset
open scoped Classical
end ő
end
section
section
namespace ő.aq
open Finset Real Ŗ Filter Topology œ Pattern
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A X:Finset α} {J U V:Finset ι} {f:α→ℝ}
 {p a s δ C u ε ξ:ℝ} {n t:ℕ}
abbrev ŝ (n:ℕ) := Finset (Fin n)
end
end ő.aq
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open ť Extension œ Ŝ
variable {A:Ő n t} {e:Œ n t} {Y:Finset (Fin n)}
 {M:Finset (Finset (Fin n))} {D J:ℕ} {c β:ℝ}
def Ϛ (A:Ő n t) (b:ℕ) (a ε:ℝ) (e:Œ n t) :=
 ∀{ι:Type} [DecidableEq ι] [Fintype ι] {P:Finset (Finset ι)}
  {U V:Finset ι} {z:ι→Fin n},
  (∀E∈P,E.card=t)→Set.InjOn z ↑U→U.image z=e.val→
  U⊆V→V.card≤b→(1-ε)*expected n P V U a≤(Ţ A P V U z).card
theorem Ϛ.dD (h:Ϛ A b a ε e) (ht:t≤k) (le:k≤b)
 (hn:k≤n):
 (1-ε)*scale n k t t a≤(š A k e.val).card*((k-t).factorial:ℝ) := by
 obtain ⟨V,i,_,v⟩ := exists_subsuperset_card_eq (subset_univ e.val) (e.property.trans_le ht)
  (by simpa using hn:k≤(univ:Finset (Fin n)).card)
 have inj:Set.InjOn (id:Fin n→Fin n) ↑e.val := Function.injective_id.injOn
 have q := h (P := V.powersetCard t) (fun _ p=>(mem_powersetCard.mp p).2)
  inj image_id i (v.trans_le le)
 rw [dX inj i,expected,bQ i,v,Nat.cast_mul,image_id,e.property] at q
 exact q
theorem a2 (ap:0<a) (hn:0<n) (k t j:ℕ):0<scale n k t j a := by
 unfold scale
 positivity
def density (k t:ℕ) (a:ℝ) := a^(k.choose t-1)/(2*(k-t).factorial)
theorem jb (ap:0<a) (k t:ℕ):0<density k t a := by
 have fact:(0:ℝ)<(k-t).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
 unfold density
 positivity
theorem Ϛ.lower (h:Ϛ A b a ε e) (ht:t≤k) (le:k≤b)
 (hn:k≤n) (el:ε≤1/2) (ap:0<a):
 density k t a*(n:ℝ)^(k-t)≤(š A k e.val).card := by
 have fact:(0:ℝ)<(k-t).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
 have q := h.dD ht le hn
 rw [scale,Nat.choose_self] at q
 rw [density,div_mul_eq_mul_div]
 apply (div_le_iff₀ (by positivity)).mpr
 linarith only [q,mul_le_mul_of_nonneg_right el
  (show 0≤a^(k.choose t-1)*(n:ℝ)^(k-t) by positivity)]
theorem Ϛ.many (h:Ϛ A b a ε e) (ht:t≤k) (le:k≤b)
 (hn:k≤n) (el:ε≤1/2) (ap:0<a) (large:1≤J*density k t a):
 ϵ J A (∅ :Ő n k) e := by
 rw [ϵ,eH,d]
 have q := le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg n) (k-t)) large
 rw [mul_assoc] at q
 have q := q.trans (mul_le_mul_of_nonneg_left (h.lower ht le hn el ap) (Nat.cast_nonneg _))
 exact_mod_cast q
theorem Ϛ.iM (h:Ϛ A b a ε e) (ht:t≤k) (le:k≤b)
 (hn:k≤n) (el:ε≤1/2) (ap:0<a)
 (cl:4*c*(k-t).factorial≤1) (m:e∈A):
 c*(2*scale n k t t a)≤degree (Ű A (∅ :Ő n k)) e.val := by
 rw [fZ m]
 apply le_trans _ (h.lower ht le hn el ap)
 have fact:(0:ℝ)<(k-t).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
 rw [density,div_mul_eq_mul_div,scale,Nat.choose_self]
 apply (le_div_iff₀ (by positivity)).mpr
 linarith only [mul_le_mul_of_nonneg_right cl
  (show 0≤a^(k.choose t-1)*(n:ℝ)^(k-t) by positivity)]
end
end ő.Pattern
end
end
section
section
namespace ő.Ž
open Finset ϥ
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Ő n k}
open Pattern Ų Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Ő n t} {F:Ő n k}
 {R:Finset (Ő n t)→Ő n t→Prop} {p x θ s:ℝ}
open ŗ ŕ
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
variable {budget σ:ℝ}
def ab (t:ℕ) (I:Finset (Fin w ↪ Fin n)) :=
 ∀i∈I,∀j∈I,i≠j→Disjoint (cF t i) (cF t j)
def ϝ (t:ℕ) (U:Finset (Fin w)) (i:Fin w ↪ Fin n) :=
 (ŭ t U).map (place i t)
def db (U:Finset (Fin w)) (budget:ℝ)
    (R:Finset (Ő n t)→Ő n t→Prop) (Y:Finset (Fin w ↪ Fin n)) :=
 ∀V⊆Y,ab t V→((Y \ V).card:ℝ)≤budget→
  ∃S⊆V,R (S.image (ϝ t U)) (S.biUnion (ϝ t U))
end
end ő.Ž
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open ť Extension œ Ŝ
variable {A:Ő n t} {e:Œ n t} {Y:Finset (Fin n)}
 {M:Finset (Finset (Fin n))} {D J:ℕ} {c β:ℝ}
open Ž ŗ
variable {w:ℕ} {R:Finset (Fin w)} {X S:Finset (Fin w ↪ Fin n)}
theorem dP (t:ℕ) (R:Finset (Fin w)) (f:Fin w ↪ Fin n):
 ϝ t R f⊆cF t f := by
 rw [lY,ϝ]
 exact map_subset_map.mpr (subset_univ _)
theorem cC (t:ℕ) (R:Finset (Fin w)) (S:Finset (Fin w ↪ Fin n)):
 S.biUnion (ϝ t R)=sample t (points R) S := by
 ext e
 constructor
 ·intro m
  obtain ⟨f,h,u⟩ := mem_biUnion.mp m
  rw [ϝ,←bO] at u
  exact mem_filter.mpr ⟨mem_univ _,f,h,(mem_filter.mp u).2⟩
 intro m
 obtain ⟨i,f,h,u⟩ := mem_filter.mp m
 refine mem_biUnion.mpr ⟨f,h,?_⟩
 rw [ϝ,←bO]
 exact mem_filter.mpr ⟨i,u⟩
theorem fi (sub:S⊆X) (sep:ab t X) (R:Finset (Fin w)):
 Ϭ (S.image (ϝ t R)) (sample t (points R) S)∧
 Shape R.card (S.image (ϝ t R))∧
 ∀T∈S.image (ϝ t R),T⊆sample t (points R) S := by
 rw [←cC]
 refine ⟨⟨?_,?_⟩,?_,?_⟩
 ·intro B m C l ne
  obtain ⟨f,u,rfl⟩ := mem_image.mp m
  obtain ⟨g,v,rfl⟩ := mem_image.mp l
  exact (sep _ (sub u) _ (sub v) (fun e=>ne (e▸rfl))).mono
   (dP _ _ _) (dP _ _ _)
 ·intro e m
  obtain ⟨f,h,i⟩ := mem_biUnion.mp m
  exact ⟨_,mem_image_of_mem _ h,i⟩
 ·intro B m
  obtain ⟨f,h,rfl⟩ := mem_image.mp m
  exact ⟨R.map f,card_map f,(bO f t R).symm⟩
 intro B m e h
 obtain ⟨f,i,rfl⟩ := mem_image.mp m
 exact mem_biUnion.mpr ⟨_,i,h⟩
theorem jZ (sub:S⊆X) (t:ℕ) (R:Finset (Fin w)):
 sample t (points R) S⊆sample t (points R) X := by
 intro e m
 obtain ⟨i,f,u,h⟩ := mem_filter.mp m
 exact mem_filter.mpr ⟨i,f,sub u,h⟩
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open œ Ŗ aq
variable {A:Ő n t} {e e' u:Œ n t} {H I Y W:ŝ n}
 {R:Finset (Finset ι)} {ξ:ℝ}
def present (G:Ő n t) (Y W:ŝ n) :=
 G.filter fun e=>e.val⊆W∧¬e.val⊆Y
def weight (G:Ő n t) (a:ℝ) (Y W:ŝ n) :=
 (a⁻¹)^(present G Y W).card
def bA (G:Ő n t) (V U:Finset ι) (f:ι→Fin n) :=
 (aA (V.powersetCard t) V U).filter fun E=>E.image f∈G.image Subtype.val
theorem dw (sub:U⊆V) (h:Set.InjOn f ↑V):
 (bA G V U f).card=(present G (U.image f) (V.image f)).card := by
 apply card_bij (fun E m=>(⟨E.image f,by
  have a := (mem_filter.mp (mem_filter.mp m).1).1
  obtain ⟨i,q⟩ := mem_powersetCard.mp a
  rw [card_image_of_injOn (h.mono (coe_subset.mpr i)),q]⟩:Œ n t))
 ·intro E m
  obtain ⟨r,g⟩ := mem_filter.mp m
  obtain ⟨_,i,j⟩ := mem_filter.mp r
  obtain ⟨e,l,q⟩ := mem_image.mp g
  apply mem_filter.mpr
  refine ⟨?_,image_mono f i,fun d=>j ((image_subset_image_iff_of_injOn h i sub).mp d)⟩
  exact (show e=(⟨E.image f,by
   rw [←q,e.property]⟩:Œ n t)
   from Subtype.ext q)▸l
 ·intro E m F j a
  exact (image_eq_image_iff_of_injOn h (mem_filter.mp (mem_filter.mp m).1).2.1
   (mem_filter.mp (mem_filter.mp j).1).2.1).mp (congrArg Subtype.val a)
 intro e m
 obtain ⟨g,i,d⟩ := mem_filter.mp m
 obtain ⟨E,p,q⟩ := eY h i
 have r:E∈aA (V.powersetCard t) V U :=
  mem_filter.mpr ⟨p,(mem_powersetCard.mp p).1,fun j=>d (q▸image_mono f j)⟩
 exact ⟨E,mem_filter.mpr ⟨r,mem_image.mpr ⟨e,g,q.symm⟩⟩,Subtype.ext q⟩
theorem iA (sub:R⊆aA P V U):aA R V U=R := by
 ext E
 exact mem_filter.trans (and_iff_left_of_imp fun i=>(mem_filter.mp (sub i)).2)
variable [Fintype ι]
theorem bP (m:f∈Ţ G P V U z):
 f∈Ţ G (bA G V U f) V U z := by
 obtain ⟨h,r,_⟩ := Ů.mp m
 exact Ů.mpr ⟨h,r,fun _ a=>(mem_filter.mp (mem_filter.mp a).1).2⟩
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open œ Ŗ aq
variable {A:Ő n t} {e e' u:Œ n t} {H I Y W:ŝ n}
 {R:Finset (Finset ι)} {ξ:ℝ}
def ϭ (b:ℕ):ℝ := 2^(2^b:ℕ)*2
theorem bJ (b:ℕ):0<ϭ b := by unfold ϭ;positivity
variable [Fintype ι]
theorem ű.g5 (cnt:ű G b a δ) (ap:0<a) (dl:δ≤1)
 (sub:U⊆V) (bv:V.card≤b) (hz:Set.InjOn z ↑U):
 ∑f∈Ţ G ∅ V U z,weight G a (U.image z) (V.image f)≤
  ϭ b*n^(V.card-U.card) := by
 let F := Ţ G ∅ V U z
 let T := aA (V.powersetCard t) V U
 let g := bA G V U
 have s (f:ι→Fin n) (_:f∈F):g f∈T.powerset :=
  mem_powerset.mpr (filter_subset _ _)
 have Š (R) (m:R∈T.powerset):
  ∑f∈F with g f=R,weight G a (U.image z) (V.image f)≤
   2*(n:ℝ)^(V.card-U.card) := by
  have q := mem_powerset.mp m
  have sz (E) (h:E∈R) := (mem_powersetCard.mp (mem_filter.mp (q h)).1).2
  have up := (cnt sz hz sub bv).2
  rw [expected,iA q] at up
  have inc:F.filter (fun f=>g f=R)⊆Ţ G R V U z := by
   intro f k
   obtain ⟨i,rfl⟩ := mem_filter.mp k
   exact bP i
  calc
   _=∑_f∈F with g _f=R,(a⁻¹)^R.card := by
    apply sum_congr rfl
    intro f h
    obtain ⟨i,rfl⟩ := mem_filter.mp h
    obtain ⟨inj,fixed,_⟩ := Ů.mp i
    rw [weight,image_congr (show ∀j∈U,z j=f j from
     fun j h=>(fixed j (Or.inl h)).symm),←dw sub inj]
   _≤((1+δ)*(a^R.card*n^(V.card-U.card)))*(a⁻¹)^R.card := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card inc)).trans up)
     (by positivity)
   _=(1+δ)*n^(V.card-U.card) := by rw [inv_pow];field_simp
   _≤_ := mul_le_mul_of_nonneg_right (by linarith only [dl]) (by positivity)
 rw [←sum_fiberwise_of_maps_to (g := g) s]
 apply le_trans (sum_le_sum Š)
 have j:T.card≤2^b := (card_le_card
  (show T⊆V.powerset from fun _ m=>mem_powerset.mpr (mem_filter.mp m).2.1)).trans
    (by rw [card_powerset];exact Nat.pow_le_pow_right (by decide) bv)
 rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,ϭ,←mul_assoc]
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) j) zero_le_two) (by positivity)
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open œ Ŗ aq
variable {A:Ő n t} {e e' u:Œ n t} {H I Y W:ŝ n}
 {R:Finset (Finset ι)} {ξ:ℝ}
theorem j3 [Fintype ι] (m:f∈dF V Y z):
 V.image f=Y∧∀i∉V,f i=z i := (mem_filter.mp m).2
theorem dm (s:H⊆Y) (q:H⊆W) (sz:Y.card=W.card)
 (G:Ő n t):
 ∃f∈Ţ G ∅ Y H id,Y.image f=W := by
 have sz':(Y \ H).card=(W \ H).card := by
  rw [card_sdiff_of_subset s,card_sdiff_of_subset q,sz]
 obtain ⟨f,h⟩ := card_pos.mp ((Nat.factorial_pos _).trans_eq
  (dT sz' (id:Fin n→Fin n)).symm)
 obtain ⟨d,r⟩ := j3 h
 have fix (i) (e:i∈H∨i∉Y):f i=id i := by
  apply r
  intro j
  obtain ⟨v,no⟩ := mem_sdiff.mp j
  exact e.elim no (· v)
 have a:H.image f=H := (image_congr (show ∀i∈H,f i=id i from
  fun j i=>fix j (Or.inl i))).trans image_id
 have fW:Y.image f=W := by
  calc
   _=((Y \ H)∪H).image f := by rw [sdiff_union_of_subset s]
   _=W := by rw [image_union,a,d,sdiff_union_of_subset q]
 exact ⟨f,Ů.mpr ⟨card_image_iff.mp (by rw [fW,sz]),fix,
  fun _ m=>(notMem_empty _ (mem_filter.mp m).1).elim⟩,fW⟩
theorem ű.fh (cnt:ű G b a δ) (ap:0<a) (dl:δ≤1)
 {d:ℕ} {T:Finset (ŝ n)} (bv:H.card+d≤b) (hn:b≤n)
 (inc:∀W∈T,H⊆W∧W.card=H.card+d):
 ∑W∈T,weight G a H W≤ϭ b*n^d := by
 obtain ⟨Y,s,_,eq⟩ := exists_subsuperset_card_eq (subset_univ H) (Nat.le_add_right H.card d)
  (by simpa using bv.trans hn:H.card+d≤(univ:Finset (Fin n)).card)
 have lim := cnt.g5 ap dl s (eq.trans_le bv)
  (Function.injective_id.injOn (s := (↑H:Set (Fin n))))
 rw [image_id,eq,Nat.add_sub_cancel_left] at lim
 apply le_trans _ lim
 apply ş.cu (fun _ _=>by unfold weight;positivity) (fun f=>Y.image f)
 intro W m
 obtain ⟨i,l⟩ := inc W m
 obtain ⟨f,k,q⟩ := dm s i (eq.trans l.symm) G
 exact ⟨f,k,q,by rw [q]⟩
end
end ő.Pattern
end
end
section
section
namespace ő.Ž
open Finset ϥ
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Ő n k}
open Pattern Ų Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Ő n t} {F:Ő n k}
 {R:Finset (Ő n t)→Ő n t→Prop} {p x θ s:ℝ}
open ŗ ŕ
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
variable {budget σ ν r ε η μ:ℝ}
open œ
def kd (k t:ℕ):Prop :=
 ∀D:ℕ,1≤D→∃c C₀:ℝ,0<c∧c≤1∧0<C₀∧
  ∀ᶠ h:ℕ in atTop,Admissible h k t 1→∀w:ℕ,∀U:Finset (Fin w),
   U.card=h→∃ν:ℝ,0<ν∧∀s₀:ℝ,0<s₀→
   ∃(s β:ℝ) (J:ℕ),0<s∧s≤ s₀∧0<β∧1≤J∧ ∀ᶠ n:ℕ in atTop,
    pr (univ:Finset (Fin w ↪ Fin n)) (ϒ n t U s)
     (fun Y=>¬db (t := t) U (ν*s*n^t) (a4 k D J h (tick s) β c C₀) Y)≤1/64
end
end ő.Ž
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open ť Extension œ Ŝ
variable {A:Ő n t} {e:Œ n t} {Y:Finset (Fin n)}
 {M:Finset (Finset (Fin n))} {D J:ℕ} {c β:ℝ}
open Ž ŗ Ř Ϫ Ų
variable {w h:ℕ} {R:Finset (Fin w)} {X S:Finset (Fin w ↪ Fin n)}
 {L C₀ s ν:ℝ}
structure bW (D b:ℕ) (a ε L C₀:ℝ) (A:Ő n t):Prop where
 closure:Closed A a (3*L) C₀
 bt:∀e∈A,Ϛ A b a ε e
 off:∃Z:Ő n t,∃M:Finset (Finset (Fin n)),
  Ϸ D t M∧D*delta (t-1) Z≤n∧
  ∀e:Œ n t,ef M e.val→e∉Z→Ϛ A b a ε e
def fb (k b:ℕ) (a ε L c:ℝ) (G:Ő n t):Prop :=
 ∀A⊆G,(∀e∈A,Ϛ A b a ε e)→
  ∃(ι:Type) (I:Finset ι) (P:ι→ū n k t) (w:ι→ℝ),
   ū.Ū I P w A a (2*c*(2*scale n k t t a)) L
theorem jf (ap:0<a) (n k t:ℕ):
 a^(k.choose t-1)*B n k t≤2*scale n k t t a := by
 have l:B n k t≤n^(k-t) :=
  (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
 have h:(B n k t:ℝ)≤(n:ℝ)^(k-t) := by exact_mod_cast l
 rw [scale,Nat.choose_self]
 exact (mul_le_mul_of_nonneg_left h (by positivity:0≤a^(k.choose t-1))).trans
  (le_mul_of_one_le_left (by positivity) (by norm_num))
theorem bW.d9 (ht:t≤k) (le:k≤b) (hn:k≤n) (np:0<n)
 (ap:0<a) (ep:ε≤1/2) (lp:0<L) (cp:0<c)
 (cl:4*c*(k-t).factorial≤1) (large:1≤J*density k t a)
 (gs:G=sample t (points R) X) (sub:S⊆X) (sep:ab t S)
 (reg:ű G b a ε) (bg:fb k b a ε L c G)
 (ret:bW D b a ε L C₀ (sample t (points R) S)):
 a4 k D J R.card a (a^(k.choose t-1)) c C₀
  (S.image (ϝ t R)) (S.biUnion (ϝ t R)) := by
 rw [cC]
 have inc := gs.symm▸jZ sub t R
 obtain ⟨ι,I,P,p,test⟩ := bg _ inc ret.bt
 have up:ε≤1 := by linarith
 have xp := mul_pos (by norm_num:(0:ℝ)<2) (a2 ap np k t t)
 obtain ⟨part,sh,incl⟩ := fi (Subset.refl S) sep R
 apply ū.Ū.d9 ht cp xp ap lp test part sh incl
  (reg.kz inc (ht.trans le) (ht.trans hn) up ap) ret.closure
  (jf ap n k t) (reg.i3 inc ht le hn up ap)
 ·exact fun e m=>Ϛ.iM (ret.bt e m) ht le hn ep ap cl m
 obtain ⟨Z,M,s',z,ext⟩ := ret.off
 exact ⟨Z,M,s',z,fun e i j=>Ϛ.many (ext e i j) ht le hn ep ap large⟩
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open ť Extension œ Ŝ
variable {A:Ő n t} {e:Œ n t} {Y:Finset (Fin n)}
 {M:Finset (Finset (Fin n))} {D J:ℕ} {c β:ℝ}
open Ž ŗ Ř Ϫ Ų
variable {w h:ℕ} {R:Finset (Fin w)} {X S:Finset (Fin w ↪ Fin n)}
 {L C₀ s ν:ℝ}
open Ŗ
def cY (k t:ℕ) :=
 ∃(b:ℕ) (ε L c:ℝ),k≤b∧0<ε∧ε≤1/2∧0<L∧0<c∧c≤1∧
  4*c*(k-t).factorial≤1∧∀a:ℝ,0<a→a≤1→ ∀ᶠ n:ℕ in atTop,
  ∀G:Ő n t,ű G b a ε→fb k b a ε L c G
def ig (t:ℕ) :=
 ∀D b:ℕ,1≤D→t≤b→∀ε L:ℝ,0<ε→0<L→
 ∃C₀:ℝ,0<C₀∧∀w:ℕ,∀R:Finset (Fin w),t≤R.card→
  ∃ν:ℝ,0<ν∧∀s:ℝ,0<s→s≤1→ ∀ᶠ n:ℕ in atTop,
   pr (univ:Finset (Fin w ↪ Fin n)) (ϒ n t R s) (fun X=>
    ¬db (t := t) R (ν*s*n^t) (fun _=>bW D b (tick s) ε L C₀) X)≤1/128
theorem jB (ht:t≤k) (le:k≤b) (hn:k≤n) (np:0<n)
 (ap:0<a) (ep:ε≤1/2) (lp:0<L) (cp:0<c)
 (cl:4*c*(k-t).factorial≤1) (large:1≤J*density k t a)
 (reg:ű (sample t (points R) X) b a ε)
 (bg:fb k b a ε L c (sample t (points R) X))
 (q:db (t := t) R ν (fun _=>bW D b a ε L C₀) X):
 db (t := t) R ν (a4 k D J R.card a (a^(k.choose t-1)) c C₀) X := by
 intro V v sep Š
 obtain ⟨S,i,r⟩ := q _ v sep Š
 rw [cC] at r
 exact ⟨S,i,bW.d9 ht le hn np ap ep lp cp cl large rfl (i.trans v)
  (fun f m g l=>sep f (i m) g (i l)) reg bg r⟩
theorem m7 (ht:t≤k) (prj:cY k t) (del:ig t):
 kd k t := by
 intro D dp
 obtain ⟨b,ε,L,c,le,ep,el,lp,cp,cs,cl,test⟩ := prj
 obtain ⟨C₀,bp,start⟩ := del D b dp (ht.trans le) ε L ep lp
 refine ⟨c,C₀,cp,cs,bp,?_⟩
 filter_upwards [eventually_ge_atTop t] with h he
 intro _ w R eq
 subst h
 obtain ⟨ν,vp,use⟩ := start _ R he
 refine ⟨ν,vp,?_⟩
 intro s₀ pos
 let s := min s₀ 1
 have sp:0<s := lt_min pos one_pos
 have ss:s≤1 := min_le_right _ _
 have ap := (half_pos sp).trans_le (dI sp.le ss)
 have pp := jb ap k t
 obtain ⟨J,big⟩ := exists_nat_gt (1/density k t (tick s))
 have jl := (div_le_iff₀ pp).mp big.le
 refine ⟨s,(tick s)^(k.choose t-1),J,sp,min_le_left _ _,by positivity,?_,?_⟩
 ·exact Nat.cast_pos.mp ((by positivity:0<1/density k t (tick s)).trans big)
 filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0,use s sp ss,
  hH b he sp ss (by norm_num:(0:ℝ)<1/128) ep,
  test _ ap (bB _)] with n hn np loss cnt bg
 have rp := aT n t R sp.le
 have rs := c8 n t R s
 rw [bT _ _ _ (fun X=>ű (sample t (points R) X) b (tick s) ε)]
 apply le_trans _ (by norm_num:(1:ℝ)/128+1/128≤1/64)
 refine add_le_add (le_trans (Ź rp rs ?_) loss) (le_trans (Ź rp rs ?_) cnt)
 ·exact fun X _ q ret=>q.1 (jB ht le hn np ap el lp cp cl jl q.2 (bg _ q.2) ret)
 exact fun _ _ q=>q.2
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open œ Ŗ aq
variable {A:Ő n t} {e e' u:Œ n t} {H I Y W:ŝ n}
 {R:Finset (Finset ι)} {ξ:ℝ}
open ŗ
variable {T:Finset (ŝ n)} {d:ℕ}
def aw (G A:Ő n t) (X:ŝ n) :=
 ∃u∈G,u∉A∧u.val⊆X
variable [Fintype ι]
theorem fI (h:eh G ∅ V U z f)
 (i:U.image z=e.val) (m:e∈A) (gr:aw G A (V.image f)):
 f∉Ţ A (bA G V U f) V U z := by
 intro g
 obtain ⟨u,q,no,d⟩ := gr
 obtain ⟨E,p,b⟩ := eY h.1 d
 have v := (mem_powersetCard.mp p).1
 have out:¬E⊆U := by
  intro l
  have r:U.image f=e.val :=
   (image_congr (show ∀j∈U,f j=z j from fun j p=>h.2.1 j (Or.inl p))).trans i
  have s:u.val⊆e.val := by rw [←r,←b];exact image_mono _ l
  exact no ((show u=e from Subtype.ext (eq_of_subset_of_card_le s
   (by rw [u.property,e.property]))).symm▸m)
 have a:E∈bA G V U f := mem_filter.mpr ⟨mem_filter.mpr ⟨p,v,out⟩,
  mem_image.mpr ⟨u,q,b.symm⟩⟩
 obtain ⟨w,r,j⟩ := mem_image.mp ((Ů.mp g).2.2 E (mem_filter.mpr ⟨a,v,out⟩))
 exact no ((show w=u from Subtype.ext (j.trans b))▸r)
theorem fH (inc:A⊆G) (P:Finset (Finset ι)) (V U:Finset ι)
 (z:ι→Fin n):Ţ A P V U z⊆Ţ G P V U z := by
 intro f m
 obtain ⟨h,g,r⟩ := Ů.mp m
 exact Ů.mpr ⟨h,g,fun E i=>image_mono _ inc (r E i)⟩
theorem ű.gr (cnt:ű G b a δ) (inc:A⊆G) (good:Ϛ A b a δ e)
 (size:∀E∈P,E.card=t) (sub:U⊆V) (hz:Set.InjOn z ↑U)
 (i:U.image z=e.val) (bv:V.card≤b):
 ((Ţ G P V U z \ Ţ A P V U z).card:ℝ)≤
   2*δ*expected n P V U a := by
 have q := fH inc P V U z
 rw [card_sdiff_of_subset q,Nat.cast_sub (card_le_card q)]
 linarith only [(cnt size hz sub bv).2,good size hz i sub bv]
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open œ Ŗ aq
variable {A:Ő n t} {e e' u:Œ n t} {H I Y W:ŝ n}
 {R:Finset (Finset ι)} {ξ:ℝ}
open ŗ
variable {T:Finset (ŝ n)} {d:ℕ}
variable [Fintype ι]
theorem ű.gv (cnt:ű G b a δ) (ap:0<a) (dp:0<δ)
 (inc:A⊆G) (good:Ϛ A b a δ e) (m:e∈A)
 (sub:U⊆V) (bv:V.card≤b) (hz:Set.InjOn z ↑U) (i:U.image z=e.val):
 (∑f∈Ţ G ∅ V U z with aw G A (V.image f),
   weight G a e.val (V.image f))≤ϭ b*δ*n^(V.card-U.card) := by
 let F := (Ţ G ∅ V U z).filter fun f=>aw G A (V.image f)
 let T := aA (V.powersetCard t) V U
 let g := bA G V U
 have s (f:ι→Fin n) (_:f∈F):g f∈T.powerset :=
  mem_powerset.mpr (filter_subset _ _)
 have Š (R) (l:R∈T.powerset):
  ∑f∈F with g f=R,weight G a e.val (V.image f)≤
   2*δ*(n:ℝ)^(V.card-U.card) := by
  have q := mem_powerset.mp l
  have sz (E) (h:E∈R) := (mem_powersetCard.mp (mem_filter.mp (q h)).1).2
  have up := cnt.gr inc good sz sub hz i bv
  rw [expected,iA q] at up
  have inR:F.filter (fun f=>g f=R)⊆Ţ G R V U z \ Ţ A R V U z := by
   intro f k
   obtain ⟨j,rfl⟩ := mem_filter.mp k
   obtain ⟨p,h⟩ := mem_filter.mp j
   exact mem_sdiff.mpr ⟨bP p,fI (Ů.mp p) i m h⟩
  calc
   _=∑_f∈F with g _f=R,(a⁻¹)^R.card := by
    apply sum_congr rfl
    intro f h
    obtain ⟨j,rfl⟩ := mem_filter.mp h
    obtain ⟨inj,fixed,_⟩ := Ů.mp (mem_filter.mp j).1
    have r:U.image f=e.val := (image_congr
     (show ∀j∈U,f j=z j from fun j h=>fixed j (Or.inl h))).trans i
    rw [weight,←r,←dw sub inj]
   _≤(2*δ*(a^R.card*n^(V.card-U.card)))*(a⁻¹)^R.card := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card inR)).trans up)
     (by positivity)
   _=2*δ*n^(V.card-U.card) := by rw [inv_pow];field_simp
 rw [←sum_fiberwise_of_maps_to (g := g) s]
 apply le_trans (sum_le_sum Š)
 have j:T.card≤2^b := (card_le_card
  (show T⊆V.powerset from fun _ m=>mem_powerset.mpr (mem_filter.mp m).2.1)).trans
    (by rw [card_powerset];exact Nat.pow_le_pow_right (by decide) bv)
 rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,ϭ,
  ←mul_assoc,←mul_assoc]
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) j) zero_le_two)
      dp.le) (by positivity)
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open œ Ŗ aq
variable {A:Ő n t} {e e' u:Œ n t} {H I Y W:ŝ n}
 {R:Finset (Finset ι)} {ξ:ℝ}
open ŗ
variable {T:Finset (ŝ n)} {d:ℕ}
theorem ű.ie (cnt:ű G b a δ) (ap:0<a) (dp:0<δ)
 (inc:A⊆G) (good:Ϛ A b a δ e) (m:e∈A)
 (bv:t+d≤b) (hn:b≤n)
 (sub:∀W∈T,e.val⊆W∧W.card=t+d∧aw G A W):
 ∑W∈T,weight G a e.val W≤ϭ b*δ*n^d := by
 obtain ⟨Y,s,_,eq⟩ := exists_subsuperset_card_eq (subset_univ e.val)
  (e.property.trans_le (Nat.le_add_right t d))
  (by simpa using bv.trans hn:t+d≤(univ:Finset (Fin n)).card)
 have lim := cnt.gv ap dp inc good m s (eq.trans_le bv)
  (Function.injective_id.injOn (s := (↑e.val:Set (Fin n)))) image_id
 rw [eq,e.property,Nat.add_sub_cancel_left] at lim
 apply le_trans _ lim
 apply ş.cu (fun _ _=>by unfold weight;positivity) (fun f=>Y.image f)
 intro W l
 obtain ⟨i,h,v⟩ := sub W l
 obtain ⟨f,k,q⟩ := dm s i (eq.trans h.symm) G
 exact ⟨f,mem_filter.mpr ⟨k,by rw [q];exact v⟩,q,by rw [q]⟩
def ϸ (G:Ő n t) (W:ŝ n) := (G∩ŭ t W).card
def ch (G:Ő n t) (a:ℝ) (W:ŝ n) := (a⁻¹)^(ϸ G W)
theorem k5 (G:Ő n t) (H W:ŝ n):
 present G H W=(G∩ŭ t W) \ ŭ t H := by
 ext u
 constructor
 ·intro m
  obtain ⟨i,l,o⟩ := mem_filter.mp m
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,l⟩⟩,
   fun q=>o (mem_filter.mp q).2⟩
 intro m
 obtain ⟨q,o⟩ := mem_sdiff.mp m
 obtain ⟨i,l⟩ := mem_inter.mp q
 exact mem_filter.mpr ⟨i,(mem_filter.mp l).2,fun b=>o (mem_filter.mpr ⟨mem_univ _,b⟩)⟩
theorem nu (ap:0<a) (base:ŭ t H⊆G) (s:H⊆W):
 a^(H.card.choose t)*ch G a W=weight G a H W := by
 have sub:ŭ t H⊆G∩ŭ t W :=
  subset_inter base (fun _ j=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp j).2.trans s⟩)
 have e:ϸ G W=H.card.choose t+(present G H W).card := by
  rw [ϸ,k5,←ϰ,card_sdiff_of_subset sub,Nat.add_sub_of_le (card_le_card sub)]
 rw [ch,weight,e,pow_add,←mul_assoc,←mul_pow,mul_inv_cancel₀ ap.ne',one_pow,one_mul]
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open œ Ŗ aq
variable {A:Ő n t} {e e' u:Œ n t} {H I Y W:ŝ n}
 {R:Finset (Finset ι)} {ξ:ℝ}
open ŗ
variable {T:Finset (ŝ n)} {d:ℕ}
variable {C:ℝ} {j:ℕ}
def boxes (b:ℕ) (H:ŝ n) :=
 univ.filter fun X:ŝ n=>H⊆X∧X.card≤b
def Ş (G:Ő n t) (a:ℝ) (j:ℕ) (X:ŝ n) :=
 a^(j.choose t)*n^j*ch G a X/(n:ℝ)^X.card
def gf (b:ℕ):ℝ := (b+1)*ϭ b
theorem ms (b:ℕ):0<gf b :=
 mul_pos (by positivity) (bJ b)
theorem dG (G:Ő n t) (ap:0<a) (j:ℕ) (X:ŝ n):
 0≤Ş G a j X := by unfold Ş ch;positivity
theorem iO (ap:0<a) (np:0<n) (base:ŭ t H⊆G)
 (sub:T⊆boxes b H) (cp:0<C)
 (bound:∀d:ℕ,H.card+d≤b→∀F⊆T,(∀W∈F,W.card=H.card+d)→
   ∑W∈F,weight G a H W≤C*n^d):
 ∑W∈T,Ş G a H.card W≤(b+1)*C := by
 let g := fun W:ŝ n=>W.card-H.card
 have fits (W) (m:W∈T) := (mem_filter.mp (sub m)).2
 have s (W) (m:W∈T):g W∈range (b+1) :=
  mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (fits W m).2))
 have each (d) (_:d∈range (b+1)):
  ∑W∈T with g W=d,Ş G a H.card W≤C := by
  let F := T.filter fun W=>g W=d
  have eq (W) (m:W∈F):W.card=H.card+d := by
   obtain ⟨i,rfl⟩ := mem_filter.mp m
   exact (Nat.add_sub_of_le (card_le_card (fits _ i).1)).symm
  rcases F.eq_empty_or_nonempty with q|⟨Y,l⟩
  ·change ∑W∈F,Ş G a H.card W≤C
   rw [q,sum_empty]
   exact cp.le
  have le := (eq Y l).symm.trans_le (fits _ (mem_filter.mp l).1).2
  have rwq (W) (m:W∈F):Ş G a H.card W=(n:ℝ)⁻¹^d*weight G a H W := by
   rw [Ş,←nu ap base (fits _ (mem_filter.mp m).1).1,eq W m,pow_add,inv_pow]
   field_simp
  change ∑W∈F,Ş G a H.card W≤C
  rw [sum_congr rfl rwq,←mul_sum]
  exact (mul_le_mul_of_nonneg_left (bound d le F (filter_subset _ _) eq)
   (by positivity:(0:ℝ)≤(n:ℝ)⁻¹^d)).trans_eq (by rw [inv_pow];field_simp)
 rw [←sum_fiberwise_of_maps_to (g := g) s]
 apply le_trans (sum_le_sum each)
 rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
theorem ű.boxes (cnt:ű G b a δ) (ap:0<a) (dl:δ≤1)
 (np:0<n) (hn:b≤n) (base:ŭ t H⊆G):
 ∑W∈Pattern.boxes b H,Ş G a H.card W≤gf b := by
 apply iO ap np base (Subset.refl _) (bJ b)
 intro d le F sub v
 exact cnt.fh ap dl le hn fun W m=>⟨(mem_filter.mp (sub m)).2.1,v W m⟩
end
end ő.Pattern
end
end
section
section
namespace ő.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Ő n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open œ Ŗ aq
variable {A:Ő n t} {e e' u:Œ n t} {H I Y W:ŝ n}
 {R:Finset (Finset ι)} {ξ:ℝ}
open ŗ
variable {T:Finset (ŝ n)} {d:ℕ}
variable {C:ℝ} {j:ℕ}
def bs (G A:Ő n t) (δ:ℝ) (W:ŝ n) := δ+bit (aw G A W)
theorem nA (G A:Ő n t) (dp:0<δ) (W:ŝ n):0≤bs G A δ W :=
 add_nonneg dp.le (Ϗ _)
theorem bk (m:e∈G):ŭ t e.val⊆G := by
 intro u l
 have eq := eq_of_subset_of_card_le (mem_filter.mp l).2 (by rw [e.property,u.property])
 exact (show u=e from Subtype.ext eq).symm▸m
theorem ű.g9 (cnt:ű G b a δ) (ap:0<a) (dp:0<δ)
 (np:0<n) (hn:b≤n) (inc:A⊆G) (good:Ϛ A b a δ e) (m:e∈A):
 ∑W∈Pattern.boxes b e.val with aw G A W,Ş G a t W≤gf b*δ := by
 rw [gf,mul_assoc]
 have q:(fun W=>Ş G a t W)=(fun W=>Ş G a e.val.card W) := by rw [e.property]
 rw [q]
 apply iO ap np (bk (inc m)) (filter_subset _ _)
  (mul_pos (bJ b) dp)
 intro d le F s eq
 rw [e.property] at le eq
 apply cnt.ie ap dp inc good m le hn
 intro W l
 obtain ⟨q,v⟩ := mem_filter.mp (s l)
 exact ⟨(mem_filter.mp q).2.1,eq W l,v⟩
theorem ű.bs (cnt:ű G b a δ) (ap:0<a) (dp:0<δ) (dl:δ≤1)
 (np:0<n) (hn:b≤n) (inc:A⊆G) (good:Ϛ A b a δ e) (m:e∈A):
 ∑W∈Pattern.boxes b e.val,Ş G a t W*Pattern.bs G A δ W≤2*gf b*δ := by
 have all := cnt.boxes ap dl np hn (bk (inc m))
 rw [e.property] at all
 have h (W:ŝ n):Ş G a t W*bit (aw G A W)=
  if aw G A W then Ş G a t W else 0 := by
  by_cases i:aw G A W<;>simp [i]
 simp only [Pattern.bs,mul_add,h,sum_add_distrib,←sum_filter,←sum_mul]
 exact (add_le_add (mul_le_mul_of_nonneg_right all dp.le)
  (cnt.g9 ap dp np hn inc good m)).trans_eq (by ring)
end
end ő.Pattern
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology Ŗ œ ŗ aq Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
structure Ū (α:Type) where
 support:Finset α
 p:α→ℝ
 positive:∀i∈support,0<p i
 norm:∑i∈support,p i=1
variable {μ:Ū α} {Q P:α→Prop} {T:Finset ι}
def Ū.ż (μ:Ū α) (Q:α→Prop) := ∑i∈μ.support,μ.p i*bit (Q i)
theorem Ū.f2 (μ:Ū α) (Q:α→Prop):0≤μ.ż Q :=
 sum_nonneg fun i m=>mul_nonneg (μ.positive i m).le (Ϗ _)
theorem Ū.mono (h:∀i∈μ.support,Q i→P i):μ.ż Q≤μ.ż P :=
 sum_le_sum fun i m=>mul_le_mul_of_nonneg_left (ϐ (h i m)) (μ.positive i m).le
theorem Ū.zero (h:∀i∈μ.support,¬Q i):μ.ż Q=0 :=
 sum_eq_zero fun i m=>by rw [ϟ (h i m),mul_zero]
theorem Ū.cover {V:ι→α→Prop} (h:∀i∈μ.support,Q i→∃j∈T,V j i):
 μ.ż Q≤∑j∈T,μ.ż (V j) := by
 unfold Ū.ż
 rw [sum_comm (s := T)]
 apply sum_le_sum
 intro i m
 rw [←mul_sum]
 exact mul_le_mul_of_nonneg_left (ſ (h i m)) (μ.positive i m).le
theorem Ū.Š (μ:Ū α) (T:Finset ι) (v:ι→ℝ) (V:ι→α→Prop):
 ∑i∈μ.support,μ.p i*∑j∈T,v j*bit (V j i)=
  ∑j∈T,v j*μ.ż (V j) := by
 simp only [Ū.ż,mul_sum]
 rw [sum_comm]
 exact sum_congr rfl fun j _=>sum_congr rfl fun i _=>mul_left_comm _ _ _
theorem Ū.jO {V:ι→α→Prop} {z:ℝ}
 (h:∀i∈μ.support,Q i→∃j∈T,V j i)
 (bound:∀j∈T,μ.ż (V j)≤z):
 μ.ż Q≤T.card*z :=
 (Ū.cover h).trans ((sum_le_sum bound).trans_eq (by rw [sum_const,nsmul_eq_mul]))
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {μ:Ū α} {Q P:α→Prop} {T:Finset ι}
def Ū.uniform (s:Finset α) (h:s.Nonempty):Ū α where
 support := s
 p := fun _=>(s.card:ℝ)⁻¹
 positive := fun _ _=>inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr h))
 norm := by
  rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀]
  exact (Nat.cast_pos.mpr (card_pos.mpr h)).ne'
theorem Ū.d2 (s:Finset α) (h:s.Nonempty) (Q:α→Prop)
 [DecidablePred Q]:
 (Ū.uniform s h).ż Q=((s.filter Q).card:ℝ)/s.card := by
 change (∑i∈s,(s.card:ℝ)⁻¹ *bit (Q i))=_
 rw [←mul_sum,div_eq_mul_inv,mul_comm]
 congr 1
 rw [←sum_boole]
 exact sum_congr rfl fun i _=>by by_cases h:Q i<;>simp [Ŗ.bit,h]
def Ū.prod (μ:Ū α) (ν:Ū β):Ū (α×β) where
 support := μ.support ×ˢ ν.support
 p := fun i=>μ.p i.1*ν.p i.2
 positive := fun i m=>mul_pos (μ.positive _ (mem_product.mp m).1)
  (ν.positive _ (mem_product.mp m).2)
 norm := by
  rw [sum_product]
  simp_rw [←mul_sum,ν.norm,mul_one,μ.norm]
theorem Ū.pair (μ:Ū α) (ν:Ū β) (P:α→Prop) (Q:β→Prop):
 (μ.prod ν).ż (fun i=>P i.1∧Q i.2)=μ.ż P*ν.ż Q := by
 unfold Ū.ż
 dsimp [Ū.prod]
 rw [sum_product,sum_mul]
 apply sum_congr rfl
 intro i _
 rw [mul_sum]
 apply sum_congr rfl
 intro j _
 by_cases p:P i
 ·simp only [p,true_and,ύ True.intro]
  ring
 simp [p,Ŗ.bit]
theorem Ū.one {s:Finset α} (h:s.Nonempty) (x:α):
 (Ū.uniform s h).ż (· =x)≤1/s.card := by
 rw [Ū.d2]
 apply div_le_div_of_nonneg_right _ (by positivity)
 norm_cast
 apply card_le_one.mpr
 intro i hi j hj
 exact Eq.trans (mem_filter.mp hi).2 (Eq.symm (mem_filter.mp hj).2)
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {μ:Ū α} {Q P:α→Prop} {T:Finset ι}
variable [Fintype ι] {s:ι→Finset β}
def Ū.table (s:ι→Finset β) (ne:∀i,(s i).Nonempty):Ū (ι→β) :=
 Ū.uniform (Fintype.piFinset s) (Fintype.piFinset_nonempty.mpr ne)
theorem Ū.gO (ne:∀i,(s i).Nonempty) (f:ι→β):
 f∈(Ū.table s ne).support↔∀i,f i∈s i :=
 Fintype.mem_piFinset
theorem Ū.restrict (ne:∀i,(s i).Nonempty) (T:Finset ι) (H:Finset β)
 {z:ℝ} (ϒ:∀i∈T,(H.card:ℝ)/(s i).card≤z):
 (Ū.table s ne).ż (fun f=>∀i∈T,f i∈H)≤z^T.card := by
 let v := fun i=>if i∈T then (s i)∩H else s i
 have sub:(Fintype.piFinset s).filter (fun f=>∀i∈T,f i∈H)⊆
  Fintype.piFinset v := by
  intro f hf
  obtain ⟨m,h⟩ := mem_filter.mp hf
  exact Fintype.mem_piFinset.mpr fun i=>by
   dsimp [v]
   split
   ·exact mem_inter.mpr ⟨Fintype.mem_piFinset.mp m i,h i ‹_›⟩
   exact Fintype.mem_piFinset.mp m i
 unfold Ū.table
 rw [Ū.d2]
 apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
  (Nat.cast_nonneg _)).trans
 rw [Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod,←prod_div_distrib]
 have drop:∀i∈(univ:Finset ι),i∉T→((v i).card:ℝ)/(s i).card=1 := by
  intro i _ m
  dsimp [v]
  rw [if_neg m,div_self (Nat.cast_pos.mpr (card_pos.mpr (ne i))).ne']
 rw [←prod_subset (subset_univ T) drop,←prod_const]
 apply prod_le_prod (fun i _=>by positivity)
 intro i m
 apply le_trans _ (ϒ i m)
 apply div_le_div_of_nonneg_right _ (by positivity)
 dsimp [v]
 rw [if_pos m]
 exact Nat.cast_le.mpr (card_le_card inter_subset_right)
theorem Ū.single (ne:∀i,(s i).Nonempty) (i:ι) (x:β):
 (Ū.table s ne).ż (fun f=>f i=x)≤1/(s i).card := by
 have h := Ū.restrict ne {i} {x} (z := 1/(s i).card) (by simp)
 simpa using h
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology Ŗ œ ŗ aq Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {μ:Ū α} {Q P:α→Prop} {T:Finset ι}
theorem jA {v:ι→ŝ n} (inj:Function.Injective v) (le:X.card≤b)
 (T:Finset ι):
 ((T.filter fun j=>v j⊆X).card:ℝ)≤2^b := by
 have q:(T.filter fun j=>v j⊆X).card≤X.powerset.card :=
  card_le_card_of_injOn v (fun _ m=>mem_powerset.mpr (mem_filter.mp m).2) inj.injOn
 exact_mod_cast q.trans ((card_powerset _).trans_le (Nat.pow_le_pow_right (by decide) le))
theorem Ū.ib {v:ι→ŝ n} (inj:Function.Injective v)
 {Š:ι→ℝ} {F:ŝ n→ℝ} {Q:ι→α→Prop} {box:ι→α→ŝ n}
 (cp:∀j∈T,0≤Š j) (fp:∀X,0≤F X)
 (sz:∀j∈T,∀i∈μ.support,v j⊆box j i∧(box j i).card≤b)
 (need:∀j∈T,∀i∈μ.support,Q j i→H⊆box j i)
 (per:∀j∈T,∀X∈boxes b H,
   Š j*μ.ż (fun i=>box j i=X∧Q j i)≤F X):
 ∑i∈μ.support,μ.p i*∑j∈T,Š j*bit (Q j i)≤
  2^b*∑X∈boxes b H,F X := by
 let V := fun j X i=>box j i=X∧Q j i
 have each (j) (m:j∈T):
  Š j*μ.ż (Q j)≤∑X∈boxes b H,Š j*μ.ż (V j X) := by
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (cp j m)
  exact Ū.cover fun i l q=>⟨box j i,mem_filter.mpr
   ⟨mem_univ _,need j m i l q,(sz j m i l).2⟩,rfl,q⟩
 rw [μ.Š]
 apply le_trans (sum_le_sum each)
 rw [sum_comm,mul_sum]
 apply sum_le_sum
 intro X x
 have term (j) (m:j∈T):Š j*μ.ż (V j X)≤
  if v j⊆X then F X else 0 := by
  split
  ·exact per j m X x
  next no=>
   have z:μ.ż (V j X)=0 := Ū.zero fun i l q=>no (q.1▸(sz j m i l).1)
   rw [z,mul_zero]
 apply (sum_le_sum term).trans
 rw [←sum_filter,sum_const,nsmul_eq_mul]
 exact mul_le_mul_of_nonneg_right (jA inj (mem_filter.mp x).2.2 T) (fp X)
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {μ:Ū α} {Q P:α→Prop} {T:Finset ι}
structure bj (μ:Ū α) (P:α→ū n k t) (box:ŝ n→α→ŝ n)
 (G A:Ő n t) (b:ℕ) (a δ M:ℝ):Prop where
 size:∀S:ŝ n,S.card≤t→∀i∈μ.support,S⊆box S i∧(box S i).card≤b
 reaches:∀S:ŝ n,S.card≤t→∀i∈μ.support,∀u:Œ n t,
  (P i).Reaches S u→u.val⊆box S i
 search:∀e:Œ n t,∀i∈μ.support,(P i).X e=box e.val i
 lower:∀S:ŝ n,S.card<t→∀X:ŝ n,X.card≤b→
  μ.ż (fun i=>box S i=X)≤M*Ş G a S.card X
 row:∀e∈A,∀X:ŝ n,X.card≤b→
  μ.ż (fun i=>box e.val i=X)≤M*Ş G a t X
 failure:∀e∈A,∀X:ŝ n,X.card≤b→
  μ.ż (fun i=>box e.val i=X∧¬(P i).ak A e)≤
   M*(Ş G a t X*bs G A δ X)
theorem hQ (s:S.card<t) (G:Ő n t) (a:ℝ) (X:ŝ n):
 reference t a S*Ş G a S.card X=Ş G a t X := by
 rw [reference,Ş,Ş,Nat.choose_self,Nat.choose_eq_zero_of_lt s,pow_zero,pow_one]
 have eq:(n:ℝ)^(t-S.card)*n^S.card=n^t := by rw [←pow_add,Nat.sub_add_cancel s.le]
 simp only [one_mul]
 rw [←eq]
 ring
theorem iD (ht:t≤k) (G:Ő n t) (a:ℝ) (X:ŝ n):
 scale n k t t a*Ş G a t X=Ş G a k X := by
 rw [scale,Ş,Ş,Nat.choose_self]
 have eq:(n:ℝ)^(k-t)*n^t=n^k := by rw [←pow_add,Nat.sub_add_cancel ht]
 have p:a^(k.choose t-1)*a^1=a^(k.choose t) := by
  rw [←pow_add,Nat.sub_add_cancel (Nat.choose_pos ht)]
 rw [←eq,←p]
 ring
def major (b:ℕ) (M:ℝ) := 2^b*M*gf b
theorem lT (b:ℕ) (p:0<M):0< major b M :=
 mul_pos (by positivity) (ms b)
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {μ:Ū α} {Q P:α→Prop} {T:Finset ι}
variable {P:α→ū n k t} {box:ŝ n→α→ŝ n}
theorem bj.aV (h:bj μ P box G A b a δ M) (cnt:ű G b a δ)
 (ap:0<a) (dl:δ≤1) (mp:0<M) (np:0<n) (hn:b≤n) (m:u∈G):
 ∑i∈μ.support,μ.p i*(P i).aV a u≤ major b M := by
 let Q (S:ŝ n) (i:α) := Disjoint S (P i).R∧(P i).Reaches S u
 have eq (i:α):(P i).aV a u=
  ∑S∈œ.lower n t,reference t a S*bit (Q S i) := by
  rw [ū.aV,sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases q:Q S i
  ·rw [ύ q,mul_one,if_pos q]
  rw [ϟ q,mul_zero,if_neg q]
 have each (S) (j:S∈œ.lower n t) (X) (x:X∈boxes b u.val):
  reference t a S*μ.ż (fun i=>box S i=X∧Q S i)≤M*Ş G a t X := by
  have l := (mem_filter.mp j).2
  have q := (Ū.mono (Q := fun i=>box S i=X∧Q S i) (fun _ _ z=>z.1)).trans
   (h.lower S l X (mem_filter.mp x).2.2)
  apply (mul_le_mul_of_nonneg_left q (by unfold reference;positivity:
   0≤reference t a S)).trans_eq
  rw [mul_left_comm,hQ l]
 have lim := cnt.boxes ap dl np hn (bk m)
 rw [u.property] at lim
 simp_rw [eq]
 apply (Ū.ib (T := œ.lower n t) (Š := reference t a) (F := fun X=>M*Ş G a t X) (H := u.val) (b := b) (μ := μ) (box := box) (Q := Q) Function.injective_id
  (fun _ _=>by unfold reference;positivity) (fun _=>mul_nonneg mp.le (dG _ ap _ _))
  (fun S j=>h.size S (mem_filter.mp j).2.le)
  (fun S j i l q=>h.reaches S (mem_filter.mp j).2.le i l u q.2) each).trans
 rw [←mul_sum,major,←mul_assoc]
 exact mul_le_mul_of_nonneg_left lim (by positivity)
theorem eN {T:Finset ι} (Q:ι→Prop) [DecidablePred Q] (c:ℝ):
 c*((T.filter Q).card:ℝ)=∑j∈T,c*bit (Q j) := by
 rw [card_filter,Nat.cast_sum,mul_sum]
 apply sum_congr rfl
 intro i _
 by_cases h:Q i<;>simp [h]
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {μ:Ū α} {Q P:α→Prop} {T:Finset ι}
variable {P:α→ū n k t} {box:ŝ n→α→ŝ n}
theorem bj.failed (h:bj μ P box G A b a δ M) (cnt:ű G b a δ)
 (ap:0<a) (dp:0<δ) (dl:δ≤1) (mp:0<M) (np:0<n) (hn:b≤n)
 (inc:A⊆G) (m:u∈A) (good:Ϛ A b a δ u):
 ∑i∈μ.support,μ.p i*((P i).a5 A u).card≤2*major b M*δ := by
 let Q (e:Œ n t) (i:α) := ¬(P i).ak A e∧(P i).Reaches e.val u
 let F := fun X=>M*(Ş G a t X*bs G A δ X)
 have eq (i:α):(((P i).a5 A u).card:ℝ)=
  ∑e∈A,(1:ℝ)*bit (Q e i) := by
  exact (one_mul _).symm.trans (eN (T := A) (fun e=>Q e i) 1)
 have per (e) (j:e∈A) (X) (x:X∈boxes b u.val):
  1*μ.ż (fun i=>box e.val i=X∧Q e i)≤F X := by
  rw [one_mul]
  exact le_trans (Ū.mono (fun _ _ y=>⟨y.1,y.2.1⟩)) (h.failure e j X (mem_filter.mp x).2.2)
 have lim := cnt.bs ap dp dl np hn inc good m
 simp_rw [eq]
 apply (Ū.ib (T := A) (Š := fun _=>1) (F := F) (H := u.val) (b := b)
  (μ := μ) (box := fun e i=>box e.val i) (Q := Q) Subtype.val_injective
  (fun _ _=>zero_le_one) (fun _=>mul_nonneg mp.le
    (mul_nonneg (dG _ ap _ _) (nA _ _ dp _)))
  (fun e _=>h.size _ e.property.le)
  (fun e _ i l q=>h.reaches e.val e.property.le i l u q.2) per).trans
 unfold F
 rw [←mul_sum,←mul_assoc]
 exact (mul_le_mul_of_nonneg_left lim (by positivity:0≤2^b*M)).trans_eq
  (by unfold major;ring)
theorem bj.jh (h:bj μ P box G A b a δ M) (cnt:ű G b a δ)
 (ap:0<a) (dl:δ≤1) (mp:0<M) (np:0<n) (hn:b≤n)
 (ht:t≤k) (inc:A⊆G) (m:B∈ť.Ű A (∅ :Ő n k)):
 scale n k t t a*(∑i∈μ.support,μ.p i*((P i).search A B).card)≤ major b M := by
 let Q (e:Œ n t) (i:α) := (P i).ak A e∧B.val⊆(P i).X e
 let z := scale n k t t a
 have zp := a2 ap np k t t
 have eq (i:α):z*(μ.p i*((P i).search A B).card)=
  μ.p i*∑e∈A,z*bit (Q e i) := by
  rw [mul_left_comm]
  exact congrArg _ (eN (T := A) (fun e=>Q e i) z)
 have per (e) (j:e∈A) (X) (x:X∈boxes b B.val):
  z*μ.ż (fun i=>box e.val i=X∧Q e i)≤M*Ş G a k X := by
  have q := (Ū.mono (Q := fun i=>box e.val i=X∧Q e i) (fun _ _ y=>y.1)).trans
   (h.row e j X (mem_filter.mp x).2.2)
  apply (mul_le_mul_of_nonneg_left q zp.le).trans_eq
  rw [mul_left_comm,iD ht]
 have g:ŭ t B.val⊆G := fun e j=>inc ((mem_filter.mp m).2.2 e (mem_filter.mp j).2)
 have lim := cnt.boxes ap dl np hn g
 rw [B.property] at lim
 change z*_≤_
 rw [mul_sum]
 simp_rw [eq]
 apply (Ū.ib (T := A) (Š := fun _=>z) (F := fun X=>M*Ş G a k X)
  (H := B.val) (b := b) (μ := μ) (box := fun e i=>box e.val i) (Q := Q)
  Subtype.val_injective (fun _ _=>zp.le) (fun _=>mul_nonneg mp.le (dG _ ap _ _))
  (fun e _=>h.size _ e.property.le)
  (fun e _ i l q=>(h.search e i l)▸q.2) per).trans
 rw [←mul_sum,major,←mul_assoc]
 exact mul_le_mul_of_nonneg_left lim (by positivity)
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {μ:Ū α} {Q P:α→Prop} {T:Finset ι}
variable {P:α→ū n k t} {box:ŝ n→α→ŝ n}
theorem bj.bg (h:bj μ P box G A b a δ M) (cnt:ű G b a δ)
 (ap:0<a) (dp:0<δ) (dl:δ≤1) (mp:0<M) (np:0<n) (hn:b≤n)
 (ht:t≤k) (inc:A⊆G) (good:∀u∈A,Ϛ A b a δ u)
 (p:0<c) (tiny:2*major b M*δ≤1/4) (small:4*c*major b M≤1):
 ū.Ū μ.support P μ.p A a (2*c*(2*scale n k t t a)) (4*major b M) := by
 refine ⟨μ.positive,μ.norm,?_,?_,?_⟩
 ·intro u m
  exact (h.aV cnt ap dl mp np hn (inc m)).trans_eq (by ring)
 ·intro u m
  exact (h.failed cnt ap dp dl mp np hn inc m (good _ m)).trans tiny
 intro B m
 apply le_trans _ small
 rw [show 2*c*(2*scale n k t t a)=4*c*scale n k t t a by ring,mul_assoc]
 exact mul_le_mul_of_nonneg_left (h.jh cnt ap dl mp np hn ht inc m) (by positivity)
def fU (k t b:ℕ) (M:ℝ) :=
 ∀a δ:ℝ,0<a→a≤1→0<δ→δ≤1/2→ ∀ᶠ n:ℕ in atTop,
  ∀G:Ő n t,ű G b a δ→∀A⊆G,
  ∃(α:Type) (μ:Ū α) (P:α→ū n k t) (box:ŝ n→α→ŝ n),
   bj μ P box G A b a δ M
theorem j5 (ht:t≤k) (kb:k≤b) (mp:0<M)
 (aP:fU k t b M):cY k t := by
 let B := major b M
 have bp:0<B := lT b mp
 let δ := min (1/2) ((1/4)/(2*B))
 have dp:0<δ := by unfold δ;positivity
 have dl:δ≤1/2 := min_le_left _ _
 have tiny:2*B*δ≤1/4 := (le_div_iff₀' (by positivity:0<2*B)).mp (min_le_right _ _)
 have fp:(0:ℝ)<(k-t).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
 let c := min 1 (min (1/(4*B)) (1/(4*(k-t).factorial)))
 have cp:0<c := by unfold c;positivity
 have small:4*c*B≤1 := by
  rw [mul_right_comm]
  exact (le_div_iff₀' (by positivity:0<4*B)).mp ((min_le_right _ _).trans (min_le_left _ _))
 have fc:4*c*(k-t).factorial≤1 := by
  rw [mul_right_comm]
  exact (le_div_iff₀' (by positivity:(0:ℝ)<4*(k-t).factorial)).mp
   ((min_le_right _ _).trans (min_le_right _ _))
 refine ⟨b,δ,4*B,c,kb,dp,dl,by positivity,cp,min_le_left _ _,fc,?_⟩
 intro a ap al
 filter_upwards [aP a δ ap al dp dl,eventually_gt_atTop 0,eventually_ge_atTop b]
  with n test np hn
 intro G count A inc good
 obtain ⟨α,μ,P,box,h⟩ := test _ count A inc
 exact ⟨α,μ.support,P,μ.p,h.bg count ap dp (by linarith) mp np hn ht inc good cp tiny small⟩
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
abbrev ϶ (n t:ℕ) :=
 Œ n (2*t)×(Œ n t→ŝ n)×(ŝ n→ŝ n)
def width (k t:ℕ) := 3*t+2^(3*t)*(k-t)+(k+t)
def keys (t:ℕ) (R S:ŝ n) :=
 (ŭ t (R∪S)).filter fun y=>¬Disjoint y.val R
def extra (F:Œ n t→ŝ n) (y:Œ n t) := F y \ y.val
def ah (R S:ŝ n) (F:Œ n t→ŝ n) :=
 R∪S∪(keys t R S).biUnion (extra F)
def finish (S:ŝ n) (i: ϶ n t) :=
 i.2.2 (ah i.1.val S i.2.1)
def b9 (k:ℕ) (R:ŝ n) (F:Œ n t→ŝ n) (y:Œ n t):
    Option (Œ n k) :=
 if Disjoint y.val R then none else
  if h:(F y).card=k then some ⟨F y,h⟩ else none
def cy (k:ℕ) (i: ϶ n t):ū n k t where
 R := i.1.val
 size := i.1.property.ge
 p := b9 k i.1.val i.2.1
 U e := ah i.1.val e.val i.2.1
 X e := finish e.val i
def av (G:Ő n t) (k b:ℕ) (H:ŝ n):Finset (ŝ n) :=
 if H.card+(k+t)≤b then š G (H.card+(k+t)) H else {∅}
def Ϝ (G:Ő n t) (k b:ℕ) (i: ϶ n t) :=
 (∀y,i.2.1 y∈š G k y.val)∧
   ∀H,i.2.2 H∈av G k b H
variable {i: ϶ n t} {F:Œ n t→ŝ n} {y:Œ n t}
theorem en:y∈keys t R S↔y.val⊆R∪S∧¬Disjoint y.val R := by
 simp [keys,ŭ]
theorem iP (R S:ŝ n) (t:ℕ):
 (keys t R S).card≤2^(R.card+S.card) :=
 (card_le_card (filter_subset _ _)).trans ((ϰ _ _).le.trans
   ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (card_union_le _ _))))
theorem bb (R S:ŝ n) (F:Œ n t→ŝ n):R∪S⊆ah R S F :=
 subset_union_left
theorem b5 (F:Œ n t→ŝ n) (hy:y∈keys t R S):F y⊆ah R S F := by
 intro x m
 by_cases u:x∈y.val
 ·exact bb R S F ((en.mp hy).1 u)
 exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_sdiff.mpr ⟨m,u⟩⟩)
theorem fx (ok:∀y,F y∈š G k y.val) (y:Œ n t):
 (extra F y).card=k-t := by
 obtain ⟨s,q,_⟩ := Ũ.mp (ok y)
 rw [extra,card_sdiff_of_subset q,s,y.property]
theorem eW (R S:ŝ n) (ok:∀y,F y∈š G k y.val):
 (ah R S F).card≤R.card+S.card+(keys t R S).card*(k-t) := by
 apply (card_union_le _ _).trans
 apply Nat.add_le_add (card_union_le _ _)
 exact card_biUnion_le.trans_eq (by simp [fx ok])
theorem b4 (r:R.card=2*t) (s:S.card≤t)
 (ok:∀y,F y∈š G k y.val):
 (ah R S F).card+(k+t)≤width k t := by
 have le:R.card+S.card≤3*t := by omega
 exact Nat.add_le_add_right ((eW R S ok).trans (Nat.add_le_add le
  (Nat.mul_le_mul_right _ ((iP R S t).trans (Nat.pow_le_pow_right (by decide) le))))) _
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {i: ϶ n t} {F:Œ n t→ŝ n} {y:Œ n t}
theorem Ϝ.last (ok:Ϝ G k (width k t) i) (s:S.card≤t):
 finish S i∈š G ((ah i.1.val S i.2.1).card+(k+t))
  (ah i.1.val S i.2.1) := by
 have q := ok.2 (ah i.1.val S i.2.1)
 rw [av,if_pos (b4 i.1.property s ok.1)] at q
 exact q
theorem Ϝ.inside (ok:Ϝ G k (width k t) i) (s:S.card≤t):
 ah i.1.val S i.2.1⊆finish S i :=
 (Ũ.mp (ok.last s)).2.1
theorem Ϝ.size (ok:Ϝ G k (width k t) i) (s:S.card≤t):
 S⊆finish S i∧(finish S i).card≤width k t :=
 ⟨subset_union_right.trans ((bb _ _ _).trans (ok.inside s)),
  (Ũ.mp (ok.last s)).1.trans_le (b4 i.1.property s ok.1)⟩
theorem Ϝ.ag (ok:Ϝ G k (width k t) i) (s:S.card≤t)
 (h:(cy k i).Reaches S u):u.val⊆finish S i := by
 obtain ⟨y,m,rfl|⟨B,q,h⟩⟩ := h
 ·exact m.trans ((bb _ _ _).trans (ok.inside s))
 change b9 k i.1.val i.2.1 y=_ at q
 unfold b9 at q
 split at q
 ·contradiction
 rename_i sep
 split at q
 ·cases q
  exact h.trans ((b5 _ (en.mpr ⟨m,sep⟩)).trans (ok.inside s))
 contradiction
theorem cT {u y:Œ n t} (m:u.val⊆y.val):u=y :=
 Subtype.ext (eq_of_subset_of_card_le m (y.property.trans u.property.symm).le)
theorem Ϝ.mI (ok:Ϝ G k (width k t) i) (m:e∈A)
 (sep:Disjoint e.val i.1.val) (h:¬aw G A (finish e.val i)):
 (cy k i).ak A e := by
 have add:∀u∈G,u.val⊆finish e.val i→u∈A := by
  intro u mem sub
  by_contra no
  exact h ⟨u,mem,no,sub⟩
 have gone:(cy k i).p e=none := by simp [cy,b9,sep]
 obtain ⟨z,sub,full⟩ := Ũ.mp (ok.last e.property.le)
 refine ⟨sep,gone,?_,sub,?_,fun y l r=>add _ (full _ l r) l⟩
 ·intro y p
  by_cases a:Disjoint y.val i.1.val
  ·have q:y=e := cT fun x b=>(mem_union.mp (p b)).resolve_left
    (disjoint_left.mp a b)
   subst y
   exact Or.inl ⟨gone,p.trans (bb _ _ _),m⟩
  obtain ⟨card,root,bt⟩ := Ũ.mp (ok.1 y)
  have f := b5 i.2.1 ((en (R := i.1.val) (S := e.val) (y := y)).mpr ⟨p,a⟩)
  refine Or.inr ⟨⟨i.2.1 y,card⟩,?_,f,root,?_⟩
  ·simp [cy,b9,a,card]
  intro u mem
  obtain ⟨ne,c⟩ := mem_erase.mp mem
  have j:u.val⊆i.2.1 y := by simpa [ũ.ř] using c
  exact add _ (bt u j (fun l=>ne (cT l))) (j.trans (f.trans sub))
 change k+t≤(finish e.val i \ ah i.1.val e.val i.2.1).card
 rw [card_sdiff_of_subset sub,z,Nat.add_sub_cancel_left]
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {i: ϶ n t} {F:Œ n t→ŝ n} {y:Œ n t}
theorem lB [DecidableEq α] [DecidableEq β] {T:Finset α} {f:α→Finset β}
 (h:(T.biUnion f).card=∑j∈T,(f j).card):
 Set.PairwiseDisjoint (↑T:Set α) f := by
 intro u m v mv ne
 change u∈T at m
 change v∈T at mv
 have a:T.biUnion f=f u∪(T.erase u).biUnion f := by
  conv=>lhs;rw [←insert_erase m,biUnion_insert]
 rw [a,←add_sum_erase _ _ m] at h
 have b := card_union_le (f u) ((T.erase u).biUnion f)
 have q := card_biUnion_le (s := T.erase u) (t := f)
 have c := card_union_eq_card_add_card.mp (b.antisymm (by omega))
 exact c.mono_right fun x hx=>mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨Ne.symm ne,mv⟩,hx⟩
structure bX (R S:ŝ n) (F:Œ n t→ŝ n):Prop where
 disjoint:Disjoint S R
 core:Disjoint (R∪S) ((keys t R S).biUnion (extra F))
 pairs:Set.PairwiseDisjoint (↑(keys t R S):Set (Œ n t)) (extra F)
theorem gY (ok:∀y,F y∈š G k y.val)
 (size:(ah R S F).card=R.card+S.card+(keys t R S).card*(k-t)):
 bX R S F := by
 let K := keys t R S
 change (R∪S∪K.biUnion (extra F)).card=R.card+S.card+K.card*(k-t) at size
 have q:(∑y∈K,(extra F y).card)=K.card*(k-t) := by simp [fx ok]
 have j := card_biUnion_le (s := K) (t := extra F)
 have l := card_union_le (R∪S) (K.biUnion (extra F))
 have c := card_union_le R S
 refine ⟨(card_union_eq_card_add_card.mp (c.antisymm (by omega))).symm,
  card_union_eq_card_add_card.mp (l.antisymm (by omega)),lB (j.antisymm (by omega))⟩
def chunk (F:Œ n t→ŝ n) (y:Œ n t) := (ŭ t (F y)).erase y
theorem kr (ok:∀y,F y∈š G k y.val) (y:Œ n t):
 (chunk F y).card=k.choose t-1 := by
 obtain ⟨s,i,_⟩ := Ũ.mp (ok y)
 have m:y∈ŭ t (F y) := mem_filter.mpr ⟨mem_univ _,i⟩
 rw [chunk,card_erase_of_mem m,ϰ,s]
theorem cL (m:u∈chunk F y):u.val⊆F y :=
 (mem_filter.mp (mem_erase.mp m).2).2
theorem eJ (m:u∈chunk F y):∃x∈u.val,x∈extra F y := by
 have a:¬u.val⊆y.val := fun s=>(mem_erase.mp m).1 (cT s)
 obtain ⟨x,p,q⟩ := not_subset.mp a
 exact ⟨x,p,mem_sdiff.mpr ⟨cL m p,q⟩⟩
theorem bX.ar (h:bX R S F) (m:y∈keys t R S)
 (p:u∈chunk F y):¬u.val⊆R∪S := by
 obtain ⟨x,c,j⟩ := eJ p
 exact fun s=>disjoint_left.mp h.core (s c) (mem_biUnion.mpr ⟨y,m,j⟩)
theorem bX.nI (h:bX R S F):
 Set.PairwiseDisjoint (↑(keys t R S):Set (Œ n t)) (chunk F) := by
 intro y m v l ne
 apply disjoint_left.mpr
 intro u p r
 obtain ⟨x,c,j⟩ := eJ p
 have nx:x∉v.val := fun g=>
  disjoint_left.mp h.core ((en.mp l).1 g) (mem_biUnion.mpr ⟨y,m,j⟩)
 exact disjoint_left.mp (h.pairs m l ne) j (mem_sdiff.mpr ⟨cL r c,nx⟩)
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {i: ϶ n t} {F:Œ n t→ŝ n} {y:Œ n t}
theorem bX.first (h:bX R S F)
 (ok:∀y,F y∈š G k y.val) (base:ŭ t S⊆G):
 S.card.choose t+(keys t R S).card*(k.choose t-1)≤ϸ G (ah R S F) := by
 have dj:Disjoint (ŭ t S) ((keys t R S).biUnion (chunk F)) := by
  apply disjoint_left.mpr
  intro u m v
  obtain ⟨y,my,p⟩ := mem_biUnion.mp v
  exact h.ar my p ((mem_filter.mp m).2.trans subset_union_right)
 have z:(ŭ t S∪(keys t R S).biUnion (chunk F)).card=
  S.card.choose t+(keys t R S).card*(k.choose t-1) := by
  rw [card_union_of_disjoint dj,ϰ,card_biUnion h.nI]
  simp [kr ok]
 rw [←z]
 apply card_le_card
 intro u m
 rcases mem_union.mp m with l|r
 ·exact mem_inter.mpr ⟨base l,mem_filter.mpr ⟨mem_univ _,
   (mem_filter.mp l).2.trans (subset_union_right.trans (bb _ _ _))⟩⟩
 obtain ⟨y,j,p⟩ := mem_biUnion.mp r
 exact mem_inter.mpr ⟨(Ũ.mp (ok y)).2.2 _ (cL p)
  (fun l=>(mem_erase.mp p).1 (cT l)),
  mem_filter.mpr ⟨mem_univ _,(cL p).trans (b5 _ j)⟩⟩
theorem iz (m:X∈š G j H):
 ϸ G H+(X.card.choose t-H.card.choose t)≤ϸ G X := by
 have c := Ũ.mp m
 have sub:ŭ t H⊆ŭ t X :=
  fun _ l=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp l).2.trans c.2.1⟩
 have dj:Disjoint (G∩ŭ t H) (ŭ t X \ ŭ t H) :=
  disjoint_left.mpr fun _ p q=>(mem_sdiff.mp q).2 (mem_inter.mp p).2
 unfold ϸ
 rw [←ϰ,←ϰ,←card_sdiff_of_subset sub,←card_union_of_disjoint dj]
 apply card_le_card
 intro u h
 rcases mem_union.mp h with l|r
 ·exact mem_inter.mpr ⟨(mem_inter.mp l).1,sub (mem_inter.mp l).2⟩
 obtain ⟨a,b⟩ := mem_sdiff.mp r
 exact mem_inter.mpr ⟨c.2.2 u (mem_filter.mp a).2 (fun l=>b (mem_filter.mpr ⟨mem_univ _,l⟩)),a⟩
theorem bX.count (h:bX R S F) (ok:∀y,F y∈š G k y.val)
 (base:ŭ t S⊆G) (m:X∈š G j (ah R S F)):
 S.card.choose t+((keys t R S).card*(k.choose t-1)+
  (X.card.choose t-(ah R S F).card.choose t))≤ϸ G X := by
 rw [←add_assoc]
 exact (Nat.add_le_add_right (h.first ok base) _).trans (iz m)
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {i: ϶ n t} {F:Œ n t→ŝ n} {y:Œ n t}
def dC (b:ℕ):ℝ := 2^b*(2*(b.factorial:ℝ))
theorem lx (b:ℕ):1≤dC b := by
 have p:1≤(b.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos b
 exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
  (one_le_mul_of_one_le_of_one_le (by norm_num) p)
theorem go (b:ℕ):0<dC b := lt_of_lt_of_le zero_lt_one (lx _)
theorem ma (le:j≤b):2*(j.factorial:ℝ)≤dC b :=
 (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.factorial_le le)) (by norm_num:(0:ℝ)≤2)).trans
   (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
theorem it (j:ℕ): ∀ᶠ n:ℕ in atTop,
 (n:ℝ)^j≤2*(j.factorial:ℝ)*(n.choose j:ℝ) := by
 have p:0<(j.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
 have l:(1:ℝ)/(2*(j.factorial:ℝ))<1/(j.factorial:ℝ) := by
  apply one_div_lt_one_div_of_lt p
  linarith
 filter_upwards [(ir j).eventually (lt_mem_nhds l),eventually_gt_atTop 0] with n q np
 change 1/(2*(j.factorial:ℝ))<(n.choose j:ℝ)/(n:ℝ)^j at q
 rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ (2*_)] at q
 exact q.le
structure ϋ (G:Ő n t) (k b:ℕ) (a δ:ℝ):Prop where
 ht:t≤k
 kb:k≤b
 rb:2*t≤b
 hn:b≤n
 np:0<n
 ap:0<a
 dl:δ≤1/2
 cnt:ű G b a δ
 initial:(n:ℝ)^(2*t)≤2*((2*t).factorial:ℝ)*(n.choose (2*t):ℝ)
variable (h:ϋ G k b a δ)
include h
theorem ϋ.lower (l:Y.card≤j) (s:j≤b):
 scale n j t Y.card a≤2*(b.factorial:ℝ)*(š G j Y).card := by
 have q := (ű.dD h.cnt l s (s.trans h.hn)).1
 have f := Nat.factorial_le ((Nat.sub_le j Y.card).trans s)
 have i := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr f)
  (Nat.cast_nonneg (α := ℝ) (š G j Y).card)
 have z := mul_le_mul_of_nonneg_right (show (1:ℝ)/2≤1-δ by linarith [h.dl])
  (a2 h.ap h.np j t Y.card).le
 linarith only [z,q,i]
theorem ϋ.nonempty (l:Y.card≤j) (s:j≤b):
 (š G j Y).Nonempty := by
 have q := (a2 h.ap h.np _ _ _).trans_le (h.lower l s)
 by_contra emp
 rw [not_nonempty_iff_eq_empty.mp emp,card_empty,Nat.cast_zero,mul_zero] at q
 exact lt_irrefl _ q
theorem ϋ.roots:(univ:Ő n (2*t)).Nonempty := by
 rw [←card_pos,card_univ,aG,N]
 exact Nat.choose_pos (h.rb.trans h.hn)
theorem ϋ.bt (y:Œ n t):(š G k y.val).Nonempty :=
 h.nonempty (y.property.trans_le h.ht) h.kb
theorem ϋ.final (Y:ŝ n):(av G k b Y).Nonempty := by
 unfold av
 split
 ·exact h.nonempty (by omega) ‹_›
 exact singleton_nonempty _
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {i: ϶ n t} {F:Œ n t→ŝ n} {y:Œ n t}
variable (h:ϋ G k b a δ)
def ϋ.anchors (h:ϋ G k b a δ) := Ū.uniform univ h.roots
def ϋ.blocks (h:ϋ G k b a δ) :=
 Ū.table (fun y:Œ n t=>š G k y.val) h.bt
def ϋ.enlarge (h:ϋ G k b a δ) :=
 Ū.table (av G k b) h.final
def ϋ.ae (h:ϋ G k b a δ) :=
 h.anchors.prod (h.blocks.prod h.enlarge)
theorem ϋ.valid (m:i∈h.ae.support):Ϝ G k b i :=
 ⟨(Ū.gO h.bt i.2.1).mp (mem_product.mp (mem_product.mp m).2).1,
   (Ū.gO h.final i.2.2).mp (mem_product.mp (mem_product.mp m).2).2⟩
theorem ϋ.jm (r:Œ n (2*t)):
 h.anchors.ż (· =r)≤dC b/(n:ℝ)^(2*t) := by
 apply (Ū.one h.roots r).trans
 rw [card_univ,aG,N]
 have np := h.np
 have hp:(0:ℝ)<(n.choose (2*t):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (h.rb.trans h.hn))
 rw [div_le_div_iff₀ hp (by positivity),one_mul]
 exact h.initial.trans (mul_le_mul_of_nonneg_right (ma h.rb) hp.le)
include h in
theorem ϋ.dY (s:Y.card≤j) (l:j≤b) (x:X.card≤b):
 (X.powerset.card:ℝ)/(š G j Y).card≤dC b/scale n j t Y.card a := by
 rw [div_le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (h.nonempty s l)))
  (a2 h.ap h.np _ _ _),card_powerset,Nat.cast_pow,Nat.cast_ofNat,dC,mul_assoc]
 exact mul_le_mul (pow_le_pow_right₀ (by norm_num) x) (h.lower s l)
  (a2 h.ap h.np _ _ _).le (by positivity)
theorem ϋ.iJ (T:Ő n t) (x:X.card≤b):
 h.blocks.ż (fun f=>∀y∈T,f y∈X.powerset)≤
  (dC b/scale n k t t a)^T.card := by
 apply Ū.restrict
 intro y _
 have q := h.dY (y.property.trans_le h.ht) h.kb x
 rw [y.property] at q
 exact q
theorem ϋ.jv (l:H.card+(k+t)≤b) (x:X.card≤b):
 h.enlarge.ż (fun f=>f H=X)≤dC b/scale n (H.card+(k+t)) t H.card a := by
 apply (Ū.single h.final H X).trans
 rw [av,if_pos l]
 refine le_trans ?_ (h.dY (Nat.le_add_right _ _) l x)
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast card_pos.mpr (powerset_nonempty X)
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {i: ϶ n t} {F:Œ n t→ŝ n} {y:Œ n t}
variable {r:Œ n (2*t)} {P: ϶ n t→Prop} {D:ℝ} {q:ℕ}
def branch (S X:ŝ n) (P: ϶ n t→Prop) (r:Œ n (2*t)) (H:ŝ n)
    (i: ϶ n t) :=
 finish S i=X∧P i∧i.1=r∧ah i.1.val S i.2.1=H
def Š (n k t b q h:ℕ) (a:ℝ) :=
 dC b/(n:ℝ)^(2*t)*
  ((dC b/scale n k t t a)^q*(dC b/scale n (h+(k+t)) t h a))
theorem ϋ.je (h:ϋ G k (width k t) a δ)
 (s:S.card≤t) (x:X.card≤width k t) (l:H.card+(k+t)≤width k t):
 h.ae.ż (branch S X P r H)≤
  Š n k t (width k t) (keys t r.val S).card H.card a := by
 let C := fun i: ϶ n t=>
  i.1=r∧(∀y∈keys t r.val S,i.2.1 y∈X.powerset)∧i.2.2 H=X
 have m:h.ae.ż (branch S X P r H)≤h.ae.ż C := by
  apply Ū.mono
  rintro i hi ⟨e,_,u,v⟩
  subst r X H
  exact ⟨rfl,fun y m=>mem_powerset.mpr
   ((b5 _ m).trans ((h.valid hi).inside s)),rfl⟩
 apply m.trans
 unfold C ϋ.ae
 rw [Ū.pair h.anchors (h.blocks.prod h.enlarge) (· =r)
  (fun j=>(∀y∈keys t r.val S,j.1 y∈X.powerset)∧j.2 H=X),
     Ū.pair h.blocks h.enlarge (fun f=>∀y∈keys t r.val S,f y∈X.powerset)
      (fun f=>f H=X),Š]
 exact mul_le_mul (h.jm r)
  (mul_le_mul (h.iJ _ x) (h.jv l x)
    (Ū.f2 _ _) (pow_nonneg (div_nonneg (go _).le (a2 h.ap h.np _ _ _).le) _))
  (mul_nonneg (Ū.f2 _ _) (Ū.f2 _ _))
  (div_nonneg (go _).le (by positivity))
def multiplicity (b:ℕ):ℝ := 2^b*2^b
theorem ϋ.nD (h:ϋ G k (width k t) a δ) (s:S.card≤t)
 (x:X.card≤width k t) (dp:0≤D)
 (bound:∀i,Ϝ G k (width k t) i→finish S i=X→P i→
   Š n k t (width k t) (keys t i.1.val S).card (ah i.1.val S i.2.1).card a≤D):
 h.ae.ż (fun i=>finish S i=X∧P i)≤ multiplicity (width k t)*D := by
 let T := ŭ (2*t) X ×ˢ X.powerset
 let V := fun j:Œ n (2*t)×ŝ n=>branch S X P j.1 j.2
 have nT:(T.card:ℝ)≤ multiplicity (width k t) := by
  unfold T multiplicity
  rw [card_product,ϰ,card_powerset]
  exact_mod_cast Nat.mul_le_mul ((Nat.choose_le_two_pow _ _).trans
   (Nat.pow_le_pow_right (by decide) x)) (Nat.pow_le_pow_right (by decide) x)
 apply le_trans _ (mul_le_mul_of_nonneg_right nT dp)
 apply Ū.jO (V := V)
 ·rintro i m ⟨e,p⟩
  subst X
  have j := (h.valid m).inside s
  exact ⟨⟨i.1,ah i.1.val S i.2.1⟩,mem_product.mpr ⟨mem_filter.mpr
   ⟨mem_univ _,subset_union_left.trans ((bb _ _ _).trans j)⟩,
   mem_powerset.mpr j⟩,rfl,p,rfl,rfl⟩
 rintro ⟨r,H⟩ _
 change h.ae.ż (branch S X P r H)≤_
 by_cases m:∃i∈h.ae.support,branch S X P r H i
 ·obtain ⟨i,hi,e,p,u,v⟩ := m
  subst r H
  exact (h.je s x (b4 i.1.property s (h.valid hi).1)).trans
   (bound i (h.valid hi) e p)
 rw [Ū.zero (fun i a b=>m ⟨i,a,b⟩)]
 exact dp
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {i: ϶ n t} {F:Œ n t→ŝ n} {y:Œ n t}
variable {r:Œ n (2*t)} {P: ϶ n t→Prop} {D:ℝ} {q:ℕ}
def exponent (k t q h:ℕ) :=
 q*(k.choose t-1)+((h+(k+t)).choose t-h.choose t)
def bM (k t q:ℕ) := 2*t+q*(k-t)+(k+t)
def mk (b:ℕ) := dC b^(2^b+2)
def af (b:ℕ):ℕ := 2^b*2^b+2^b+2^b
theorem fe (b:ℕ):0< mk b := pow_pos (go _) _
theorem m8 (n k t b q j:ℕ) (a:ℝ):
 Š n k t b q j a=dC b^(q+2)*
   ((a⁻¹)^(exponent k t q j)/(n:ℝ)^(bM k t q)) := by
 unfold Š exponent bM scale
 simp only [Nat.choose_self,Nat.add_sub_cancel_left,mul_pow,pow_add,
  pow_mul',←inv_pow,div_eq_mul_inv,mul_inv]
 ring
theorem kl (ap:0<a) (qb:q≤2^b):
 Š n k t b q j a≤ mk b*
   ((a⁻¹)^(exponent k t q j)/(n:ℝ)^(bM k t q)) := by
 rw [m8]
 exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (lx b) (by omega:q+2≤2^b+2))
  (by positivity)
theorem exp_bound (qb:q≤2^b) (kb:k≤b) (le:j+(k+t)≤b) (s:d≤b):
 exponent k t q j+d.choose t≤af b := by
 have l:∀i≤b,i.choose t≤2^b := fun i p=>
  (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) p)
 exact Nat.add_le_add (Nat.add_le_add
  (Nat.mul_le_mul qb ((Nat.sub_le _ _).trans (l k kb)))
  ((Nat.sub_le _ _).trans (l _ le))) (l _ s)
theorem nM (ap:0<a) (dp:0<δ) (b:ℕ):
 ∀ᶠ n:ℕ in atTop,1≤a^(af b)*δ*(n:ℝ) := by
 filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
  (eventually_ge_atTop (1/(a^(af b)*δ)))] with n h
 exact (div_le_iff₀' (by positivity)).mp h
theorem iF (ap:0<a) (al:a≤1) (G:Ő n t) (X:ŝ n):
 1≤ch G a X := one_le_pow₀ ((one_le_inv₀ ap).mpr al)
theorem lK (ap:0<a) (al:a≤1)
 (h:d.choose t+j≤ϸ G X):
 (a⁻¹)^j≤a^(d.choose t)*ch G a X := by
 have p := pow_le_pow_right₀ ((one_le_inv₀ ap).mpr al) h
 refine le_trans ?_ (mul_le_mul_of_nonneg_left p (pow_pos ap (d.choose t)).le)
 rw [pow_add,←mul_assoc,inv_pow a (d.choose t),mul_inv_cancel₀ (pow_pos ap _).ne',one_mul]
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {i: ϶ n t} {F:Œ n t→ŝ n} {y:Œ n t}
variable {r:Œ n (2*t)} {P: ϶ n t→Prop} {D:ℝ} {q:ℕ}
theorem ix (ap:0<a) (al:a≤1) (dp:0<δ) (l:δ≤D)
 (large:1≤a^(af b)*δ*(n:ℝ)) (bound:j+d.choose t≤af b):
 (a⁻¹)^j≤a^(d.choose t)*ch G a X*D*(n:ℝ) := by
 have p := pow_le_pow_of_le_one ap.le al bound
 rw [inv_pow,inv_le_iff_one_le_mul₀' (by positivity)]
 apply large.trans
 calc
  _≤a^(j+d.choose t)*D*(n:ℝ) := by
   exact mul_le_mul_of_nonneg_right (mul_le_mul p l dp.le (by positivity)) (by positivity)
  _=a^j*(a^(d.choose t)*D*(n:ℝ)) := by rw [pow_add];ring
  _≤_ := by
   have z := dp.trans_le l
   have m:a^(d.choose t)≤a^(d.choose t)*ch G a X :=
    le_mul_of_one_le_right (by positivity) (iF ap al G X)
   exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right m z.le) (Nat.cast_nonneg _)) (by positivity)
theorem ϒ (np:0<n) (ap:0<a) (al:a≤1) (dp:0<δ) (l:δ≤D)
 (large:1≤a^(af b)*δ*(n:ℝ)) (bound:j+d.choose t≤af b)
 (le:X.card≤d+q)
 (tight:X.card=d+q→d.choose t+j≤ϸ G X∧1≤D):
 (a⁻¹)^j/(n:ℝ)^q≤Ş G a d X*D := by
 have np':1≤(n:ℝ) := by exact_mod_cast np
 have mg := iF ap al G X
 have pos := dp.trans_le l
 rw [Ş,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
 let c := a^(d.choose t)*ch G a X*D
 have cp:0≤c := mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans mg)) pos.le
 rw [show a^(d.choose t)*(n:ℝ)^d*ch G a X*D*(n:ℝ)^q=c*(n:ℝ)^(d+q) by
  unfold c;rw [pow_add];ring]
 rcases le.eq_or_lt with e|e
 ·obtain ⟨bt,unit⟩ := tight e
  have p:(a⁻¹)^j≤c := (lK ap al bt).trans
   (le_mul_of_one_le_right (mul_nonneg (by positivity) (zero_le_one.trans mg)) unit)
  rw [e]
  exact mul_le_mul_of_nonneg_right p (by positivity)
 have p:(a⁻¹)^j≤c*(n:ℝ) := ix ap al dp l large bound
 refine (mul_le_mul_of_nonneg_right p (by positivity:0≤(n:ℝ)^X.card)).trans ?_
 rw [mul_assoc,←pow_succ']
 exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ np' e) cp
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {i: ϶ n t} {F:Œ n t→ŝ n} {y:Œ n t}
variable {r:Œ n (2*t)} {P: ϶ n t→Prop} {D:ℝ} {q:ℕ}
def constant (b:ℕ) := multiplicity b*mk b
theorem iE (b:ℕ):0<constant b :=
 mul_pos (by unfold multiplicity;positivity) (fe _)
theorem ϋ.pointwise (h:ϋ G k (width k t) a δ)
 (al:a≤1) (dp:0<δ) (l:δ≤D)
 (large:1≤a^(af (width k t))*δ*(n:ℝ))
 (s:S.card≤t) (x:X.card≤width k t) (base:ŭ t S⊆G)
 (tight:∀i,Ϝ G k (width k t) i→finish S i=X→P i→
   Disjoint S i.1.val→1≤D):
 h.ae.ż (fun i=>finish S i=X∧P i)≤
  constant (width k t)*(Ş G a S.card X*D) := by
 rw [constant,mul_assoc]
 apply h.nD s x (mul_nonneg (fe _).le
  (mul_nonneg (dG _ h.ap _ _) (dp.le.trans l)))
 intro i ok e p
 have root := i.1.property
 have le:i.1.val.card+S.card≤width k t := by unfold width;omega
 have qb := (iP i.1.val S t).trans (Nat.pow_le_pow_right (by decide) le)
 have last := ok.last s
 rw [e] at last
 have z := (Ũ.mp last).1
 have ub := eW i.1.val S ok.1
 have w := b4 root s ok.1
 apply (kl h.ap qb).trans
 apply mul_le_mul_of_nonneg_left _ (fe _).le
 apply ϒ h.np h.ap al dp l large (exp_bound qb h.kb w (s.trans (h.ht.trans h.kb)))
 ·unfold bM
  omega
 intro eq
 unfold bM at eq
 have ϙ:bX i.1.val S i.2.1 := gY ok.1 (by omega)
 have ct := ϙ.count ok.1 base last
 rw [z] at ct
 exact ⟨ct,tight i ok e p ϙ.disjoint⟩
theorem ϋ.ki (h:ϋ G k (width k t) a δ)
 (al:a≤1) (dp:0<δ) (large:1≤a^(af (width k t))*δ*(n:ℝ))
 (s:S.card≤t) (x:X.card≤width k t) (base:ŭ t S⊆G):
 h.ae.ż (fun i=>finish S i=X)≤constant (width k t)*Ş G a S.card X := by
 simpa using h.pointwise (P := fun _=>True) al dp (by linarith [h.dl]:δ≤1)
  large s x base (fun _ _ _ _ _=>le_rfl)
theorem ϋ.nh (h:ϋ G k (width k t) a δ)
 (al:a≤1) (dp:0<δ) (large:1≤a^(af (width k t))*δ*(n:ℝ))
 (inc:A⊆G) (m:e∈A) (x:X.card≤width k t):
 h.ae.ż (fun i=>finish e.val i=X∧¬(cy k i).ak A e)≤
  constant (width k t)*(Ş G a t X*bs G A δ X) := by
 have l:δ≤bs G A δ X := le_add_of_nonneg_right (Ϗ _)
 have q:∀i: ϶ n t,Ϝ G k (width k t) i→finish e.val i=X→
  ¬(cy k i).ak A e→Disjoint e.val i.1.val→1≤bs G A δ X := by
  intro i ok eq no sep
  subst X
  have Ϟ:aw G A (finish e.val i) := by
   by_contra pos
   exact no (ok.mI m sep pos)
  rw [bs,ύ Ϟ]
  exact le_add_of_nonneg_left dp.le
 simpa only [e.property] using h.pointwise al dp l large e.property.le x
  (bk (inc m)) q
end
end ő.ŧ
end
end
section
section
namespace ő.ŧ
open Finset Real Filter Topology œ ŗ aq Pattern
open Ŗ (bit Ϗ ϐ ϟ ύ ſ)
open scoped BigOperators Classical
noncomputable section
variable {α β ι:Type} {n k t b j d:ℕ}
 {G A:Ő n t} {S H R X Y:ŝ n}
 {a δ M L c:ℝ} {e u:Œ n t} {B:Œ n k}
variable {i: ϶ n t} {F:Œ n t→ŝ n} {y:Œ n t}
variable {r:Œ n (2*t)} {P: ϶ n t→Prop} {D:ℝ} {q:ℕ}
theorem ϋ.nE (h:ϋ G k (width k t) a δ)
 (al:a≤1) (dp:0<δ) (large:1≤a^(af (width k t))*δ*(n:ℝ))
 (inc:A⊆G):
 bj h.ae (cy k) finish G A (width k t) a δ (constant (width k t)) where
 size _ s _ m := (h.valid m).size s
 reaches _ s _ m _ q := (h.valid m).ag s q
 search _ _ _ := rfl
 lower S s X x := by
  apply h.ki al dp large s.le x
  intro y m
  exact False.elim (s.not_ge (y.property.ge.trans (card_le_card (mem_filter.mp m).2)))
 row e m X x := by
  simpa only [e.property] using h.ki al dp large e.property.le x (bk (inc m))
 failure _ m _ x := h.nh al dp large inc m x
theorem jr (ht:t≤k):fU k t (width k t) (constant (width k t)) := by
 intro a δ ap al dp dl
 filter_upwards [eventually_ge_atTop (width k t),eventually_gt_atTop 0,
  it (2*t),nM ap dp (width k t)] with n hn np initial large
 intro G cnt A inc
 have setup:ϋ G k (width k t) a δ :=
  ⟨ht,by unfold width;omega,by unfold width;omega,hn,np,ap,dl,cnt,initial⟩
 exact ⟨϶ n t,setup.ae,cy k,finish,setup.nE al dp large inc⟩
theorem f5 (ht:t≤k):cY k t :=
 j5 ht (by unfold width;omega) (iE _) (jr ht)
open Ž
end
end ő.ŧ
end
end
section
namespace ő.Ϫ
open Finset ŕ Ř Extension
open scoped Classical
theorem cA {n r j:ℕ} {A:Ő n r} {D N:ℕ}:D*delta j A≤N↔∀U:Œ n j,D*degree A U.val≤N := by
 constructor
 ·intro h U;exact (Nat.mul_le_mul_left _ (Ť A U)).trans h
 intro h
 rcases (univ:Ő n j).eq_empty_or_nonempty with e | e
 ·simp [delta,e]
 obtain ⟨U,_,u⟩ := exists_mem_eq_sup univ e fun U:Œ n j=>degree A U.val
 rw [delta,u];exact h U
theorem g2 {n k t:ℕ} {A:Ő n t}:ź k (Ŷ A)↔
 ∀j<t,∀U:Œ n j,(k-j).choose (t-j)∣ #{e∈A | U.1⊆e.1} := by
 have e (U:Finset (Fin n)):(∑e:Œ n t with U⊆e.val,Ŷ A e)= #{e∈A | U⊆e.1} := by
  unfold Ŷ
  rw [sum_boole,filter_filter,Nat.cast_id]
  congr 1;ext;simp [and_comm]
 unfold ź L
 simp only [e]
theorem mJ {n k t m:ℕ} {A:Ő n t} {F:Ő n k} {x:Lists n k t m}:Fill (Ŷ A) F (seen x)↔
 ∃Q:Ő n k,(∀B∈Q,B∉F∧∃e i,(x e i).1=B)∧
  ∀e:Œ n t,#{B∈Q | e.1⊆B.1}=if e∈A then 1 else 0 := by
 constructor
 ·rintro ⟨Q,a,b,c⟩
  exact ⟨Q,fun B hB=>⟨disjoint_left.mp a hB,by simpa [seen] using b hB⟩,c⟩
 ·rintro ⟨Q,a,c⟩
  exact ⟨Q,disjoint_left.mpr fun B hB=>(a B hB).1,fun B hB=>by simpa [seen] using (a B hB).2,c⟩
theorem il {n s:ℕ} (hs:1≤ s) (M:Finset (Finset (Fin n))) (U:Œ n (s-1)):
 degree (cK s M) U.val≤ #{x | x∉U.val∧insert x U.val∈M} := by
 have sub:((cK s M).filter fun T=>U.val⊆T.val).image Subtype.val⊆
  ({x | x∉U.val∧insert x U.val∈M}:Finset (Fin n)).image fun x=>insert x U.val := by
  intro S hS
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
  obtain ⟨m,inc⟩ := mem_filter.mp hT
  have c: #(T.val \ U.val)=1 := by rw [card_sdiff_of_subset inc,T.2,U.2];omega
  obtain ⟨x,hx⟩ := card_eq_one.mp c
  have xm := mem_sdiff.mp (hx▸mem_singleton_self x)
  have eq:insert x U.val=T.val := by
   rw [insert_eq,←hx,sdiff_union_of_subset inc]
  refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,xm.2,?_⟩,eq⟩
  rw [eq];exact (mem_filter.mp m).2
 calc degree (cK s M) U.val= #(((cK s M).filter fun T=>U.val⊆T.val).image Subtype.val) :=
       (card_image_of_injective _ Subtype.val_injective).symm
  _≤_ := (card_le_card sub).trans card_image_le
theorem mi {n s:ℕ} (M:Finset (Finset (Fin n))) (U:Finset (Fin n)) (hU: #U+1=s):
 #{x | x∉U∧insert x U∈M}≤delta (s-1) (cK s M) := by
 subst hU
 refine le_trans (card_le_card ?_) (ka U (cK (#U+1) M))
 intro x hx
 obtain ⟨no,m⟩ := (mem_filter.mp hx).2
 exact mem_filter.mpr ⟨mem_univ _,no,mem_image.mpr ⟨⟨insert x U,card_insert_of_notMem no⟩,
  mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩⟩
theorem lj {n k t C:ℕ} {P:Ő n t} {F:Ő n k} {e:Œ n t}:ϵ C P F e↔n^(k-t)≤C*
 #{B:Œ n k | B∉F∧e.1⊆B.1∧∀g:Œ n t,g.1⊆B.1→ g=e∨g∈P} := by
 rw [mM]
 have: #(univ.filter fun B:Candidate k e=>B.val∉F∧e.val⊆B.val.val∧
  ∀g:Œ n t,g.val⊆B.val.val→ g=e∨g∈P)=
  #{B:Œ n k | B∉F∧e.1⊆B.1∧∀g:Œ n t,g.1⊆B.1→ g=e∨g∈P} := by
  refine card_bij (fun B _=>B.val) (fun B h=>?_) (fun _ _ _ _ h=>Subtype.ext h) fun B h=>?_
  ·exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  ·have := (mem_filter.mp h).2
   exact ⟨⟨B,this.2.1⟩,mem_filter.mpr ⟨mem_univ _,this⟩,rfl⟩
 rw [this]
end ő.Ϫ
end
section
namespace ő.Step
open Finset Filter Ž Pattern Ų ŗ
open scoped Classical
variable {n t w q:ℕ}
def RR (t:ℕ) {n w} (U:Finset (Fin w)) (s ν c:ℝ) (G:Finset (Fin w ↪ Fin n)→Prop):Prop :=
 let p := Real.exp (-(s/(n.descFactorial w*(#U).choose t/n.choose t:ℕ)))
 c*∑Y with ¬∀V⊆Y,(∀i∈V,∀j∈V,i≠j→ #(univ.map i∩univ.map j)<t)→
  #(Y \ V)≤ν*s*n^t→∃S⊆V,G S,(1-p)^#Y*p^#Yᶜ≤1
theorem fT {U:Finset (Fin w)} {i:Fin w ↪ Fin n} {e:Œ n t}:e∈ϝ t U i↔e.1⊆U.map i := by
 rw [ϝ,←bO];simp [ŭ]
theorem mw {i j:Fin w ↪ Fin n}:Disjoint (cF t i) (cF t j)↔ #(univ.map i∩univ.map j)<t := by
 constructor
 ·intro h
  by_contra! c
  obtain ⟨S,s,e⟩ := exists_subset_card_eq c
  obtain ⟨a,b⟩ := subset_inter_iff.mp s
  exact disjoint_left.mp h (mem_filter.mpr ⟨mem_univ (⟨S,e⟩:Œ n t),a⟩) (mem_filter.mpr ⟨mem_univ _,b⟩)
 ·intro h
  refine disjoint_left.mpr fun e a b=>h.not_ge ?_
  rw [←e.2]
  exact card_le_card (subset_inter (mem_filter.mp a).2 (mem_filter.mp b).2)
theorem lX {U:Finset (Fin w)} {s ν c:ℝ} {G:Finset (Fin w ↪ Fin n)→Prop}:RR t U s ν c G↔
 c*pr univ (ϒ n t U s) (fun Y=>¬∀V⊆Y,ab t V→((Y \ V).card:ℝ)≤ν*s*n^t→∃S⊆V,G S)≤1 := by
 unfold RR pr ab
 simp only [mw,sum_filter,powerset_univ,atom,ϒ,tick,Pattern.multiplicity,sub_sub_cancel,card_compl,card_univ]
 refine iff_of_eq ?_
 congr!
end ő.Step
end
section
namespace ő.Step
open Finset Pattern
open scoped Classical
variable {n t:ℕ}
theorem lu {A:Ő n t} {e:Œ n t} {a ε:ℝ} {b q:ℕ} (ha:0≤a) (hbq:b≤q) (hbn:b≤n) (hε:1/(q:ℝ)≤ε)
 (H:∀m≤q,∀(P:Finset (Finset (Fin m))) (J:Finset (Fin m)) (z:Fin m ↪ Fin n),J.map z=e.1→(∀E∈P,#E=t∧¬E⊆J)→
   (1-1/(q:ℝ))*a^#P*(n:ℝ)^(m-t)≤ #{g:Fin m ↪ Fin n | (∀i∈J,g i=z i)∧∀E∈P,∃e∈A,e.1=E.map g}):
 Ϛ A b a ε e := by
 intro ι _ _ P U V z hP hz he hUV hV
 let c:Fin #V ↪ ι := V.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
 have hc (i):c i∈V := (V.equivFin.symm i).2
 have cs (x) (hx:x∈V):c (V.equivFin ⟨x,hx⟩)=x := by simp [c]
 let pull (E:Finset ι):Finset (Fin #V) := univ.filter (c · ∈E)
 have mp (E i):i∈pull E↔c i∈E := by simp [pull]
 have pp (E) (hE:E⊆V):(pull E).map c=E := by
  ext x;simp only [mem_map,mp]
  exact ⟨fun ⟨i,h,e⟩=>e▸h,fun h=>⟨_,by rw [cs x (hE h)];exact h,cs x (hE h)⟩⟩
 have sz (E) (hE:E⊆V): #(pull E)= #E := by conv_rhs=>rw [←pp E hE,card_map]
 have zi:Set.InjOn (fun i=>z (c i)) (pull U:Set (Fin #V)) := fun i hi j hj h=>
  c.injective (hz ((mp _ _).mp hi) ((mp _ _).mp hj) h)
 obtain ⟨T,h1,_,h2⟩ := exists_subsuperset_card_eq (subset_univ ((pull U).image fun i=>z (c i)))
  (card_image_le.trans ((sz U hUV).le.trans (card_le_card hUV))) (by simpa using hV.trans hbn)
 obtain ⟨g,hg⟩ := exists_equiv_extend_of_card_eq (by rw [h2,Fintype.card_fin]) h1 zi
 let z':Fin #V ↪ Fin n := g.toEmbedding.trans (Function.Embedding.subtype _)
 have hz' (i) (hi:i∈pull U):z' i=z (c i) := hg i hi
 have im {β} [DecidableEq β] (E) (hE:E⊆V) (f:ι→β):E.image f=(pull E).image fun i=>f (c i) := by
  conv_lhs=>rw [←pp E hE,map_eq_image,image_image]
  rfl
 have hJ:(pull U).map z'=e.1 := by
  rw [←he,im U hUV,map_eq_image]
  exact image_congr fun i hi=>hz' i hi
 have tU: #U=t := by rw [←sz U hUV,←card_map z',hJ,e.2]
 have hr {E} (h:E∈aA P V U):E∈P∧E⊆V∧¬E⊆U := mem_filter.mp h
 have h := H #V (hV.trans hbq) ((aA P V U).image pull) (pull U) z' hJ (by
  intro E' h'
  obtain ⟨E,h,rfl⟩ := mem_image.mp h'
  refine ⟨(sz E (hr h).2.1).trans (hP E (hr h).1),fun s=>(hr h).2.2 ?_⟩
  rw [←pp E (hr h).2.1,←pp U hUV];exact map_subset_map.mpr s)
 rw [card_image_of_injOn fun E hE E' hE' (h:pull E=pull E')=>by
  rw [←pp E (hr hE).2.1,h,pp E' (hr hE').2.1]] at h
 rw [expected,tU,←mul_assoc]
 refine le_trans ?_ (h.trans (Nat.cast_le.mpr ?_))
 ·have:1-ε≤1-1/(q:ℝ) := by linarith
  gcongr
 let F (g:Fin #V ↪ Fin n) (x:ι):Fin n := if h:x∈V then g (V.equivFin ⟨x,h⟩) else z x
 have Fc (g i):F g (c i)=g i := by simp [F,c]
 refine card_le_card_of_injOn F (fun g hg=>?_) fun g _ g' _ h=>?_
 ·obtain ⟨h1,h2⟩ := (mem_filter.mp (mem_coe.mp hg)).2
  refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,fun x hx y hy h=>?_,fun x hx=>?_,fun E hE=>?_⟩)
  ·have hx := mem_coe.mp hx
   have hy := mem_coe.mp hy
   rw [←cs x hx,←cs y hy,Fc,Fc] at h
   rw [←cs x hx,←cs y hy,g.injective h]
  ·by_cases xv:x∈V
   ·have xu := hx.resolve_right (not_not.mpr xv)
    have:V.equivFin ⟨x,xv⟩∈pull U := (mp _ _).mpr (by rw [cs];exact xu)
    conv_lhs=>rw [←cs x xv,Fc,h1 _ this,hz' _ this,cs x xv]
   ·simp [F,xv]
  ·obtain ⟨e',m,h⟩ := h2 _ (mem_image_of_mem _ hE)
   refine mem_image.mpr ⟨e',m,?_⟩
   rw [h,im E (hr hE).2.1,map_eq_image]
   exact image_congr fun i _=>(Fc g i).symm
 ·ext i;rw [←Fc g i,←Fc g' i,h]
end ő.Step
end
section
namespace ő.Step
open Finset Filter Ž Pattern Ų ŗ Ř Ϫ ő.œ
open scoped Classical
variable {n t w q:ℕ}
def Sm (q:ℕ) (M:Finset (Finset (Fin n))):Prop := ∅ ∉M∧∀U,q* #{x | x∉U∧insert x U∈M}≤n
theorem mW {D:ℕ} {M:Finset (Finset (Fin n))} {Z:Ő n t} (ht:1≤t) (hq:q≤D)
 (h:Ϸ D t M) (z:D*delta (t-1) Z≤n):Sm q (M∪Z.image Subtype.val) := by
 obtain ⟨lo,few⟩ := h
 have weak {a:ℕ} (c:D*a≤n):q*a≤n := (Nat.mul_le_mul_right _ hq).trans c
 refine ⟨fun a=>?_,fun U=>?_⟩
 ·rcases mem_union.mp a with a | a
  ·exact not_nonempty_empty (lo _ a).1
  ·obtain ⟨S,_,e⟩ := mem_image.mp a
   have := S.2;rw [e,card_empty] at this;omega
 ·rcases lt_trichotomy (#U+1) t with c | c | c
  ·refine weak ((Nat.mul_le_mul_left _ (le_trans (card_le_card ?_) (mi M U rfl))).trans (few _ (by omega) c))
   intro x hx
   obtain ⟨no,m⟩ := (mem_filter.mp hx).2
   refine mem_filter.mpr ⟨mem_univ _,no,(mem_union.mp m).resolve_right fun a=>?_⟩
   obtain ⟨S,_,e⟩ := mem_image.mp a
   have := S.2;rw [e,card_insert_of_notMem no] at this;omega
  ·refine weak ((Nat.mul_le_mul_left _ (le_trans (card_le_card ?_) (ka U Z))).trans z)
   intro x hx
   obtain ⟨no,m⟩ := (mem_filter.mp hx).2
   refine mem_filter.mpr ⟨mem_univ _,no,(mem_union.mp m).resolve_left fun a=>?_⟩
   have := (lo _ a).2;rw [card_insert_of_notMem no] at this;omega
  ·have z:({x | x∉U∧insert x U∈M∪Z.image Subtype.val}:Finset (Fin n))= ∅ := by
    refine filter_eq_empty_iff.mpr fun x _ ⟨no,m⟩=>?_
    rcases mem_union.mp m with a | a
    ·have := (lo _ a).2;rw [card_insert_of_notMem no] at this;omega
    ·obtain ⟨S,_,e⟩ := mem_image.mp a
     have := S.2;rw [e,card_insert_of_notMem no] at this;omega
   rw [z];simp
def m3 (q:ℕ) (C a:ℝ) (A:Finset (Œ n t)):Prop :=
 (∀W⊆A,∃Z:Finset (Finset (Fin n)),(∀z∈Z,#z<t)∧∑z∈Z,a*n^(t-#z)≤C* #W∧
   let B:Finset (Œ n t) := {e | ∃z∈Z,z⊆e.1}
   ∀z,#z<t→(∀e∈A,z⊆e.1→e∈B)∨q* #{e∈A | z⊆e.1∧e∈W∪B}≤a*n^(t-#z))∧
 ∃M,Sm q M∧∀e:Œ n t,(e∈A∨∀S∈M,¬S⊆e.1)→
  ∀m≤q,∀(P:Finset (Finset (Fin m))) J (z:Fin m ↪ Fin n),J.map z=e.1→(∀E∈P,#E=t∧¬E⊆J)→
  (1-1/q)*a^#P*n^(m-t)≤ #{g:Fin m ↪ Fin n | (∀i∈J,g i=z i)∧∀E∈P,∃e∈A,e.1=E.map g}
def XT (t:ℕ):Prop := ∀q:ℕ,∃C:ℝ,∀w (U:Finset (Fin w)),t≤ #U→∃ν>0,∀s>0,s≤1→ ∀ᶠ n in atTop,
 RR t (n := n) U s ν 128 fun S=>m3 q C (1-Real.exp (-s)) {e:Œ n t | ∃i∈S,e.1⊆U.map i}
theorem jW {A:Ő n t} {a C C₀ ε L:ℝ} {D b:ℕ} (ht:1≤t) (hD:D≤q) (hb:b≤q) (hn:b≤n) (ha:0≤a)
 (hε:1/(q:ℝ)≤ε) (hL:12*L≤q) (hC:C≤C₀) (h:m3 q C a A):bW D b a ε L C₀ A := by
 obtain ⟨cl,M,⟨e0,small⟩,sup⟩ := h
 have weak {a:ℕ} (b:q*a≤n):D*a≤n := (Nat.mul_le_mul_right _ hD).trans b
 have conv (e:Œ n t) (he:e∈A∨∀S∈M,¬S⊆e.1):Ϛ A b a ε e := lu ha hb hn hε (sup e he)
 refine ⟨fun W hW=>?_,fun e he=>conv e (.inl he),cK t M,M.filter fun S=> #S<t,
  ⟨fun S hS=>⟨nonempty_iff_ne_empty.mpr fun q=>e0 (q▸(mem_filter.mp hS).1),(mem_filter.mp hS).2⟩,
   fun s hs st=>cA.mpr fun U=>?_⟩,cA.mpr fun U=>?_,fun e live hz=>conv e (.inr fun S hS sub=>?_)⟩
 ·obtain ⟨Z,hZ,Š,light⟩ := cl W hW
  refine ⟨Z,fun z hz=>mem_filter.mpr ⟨mem_univ _,hZ z hz⟩,Š.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)),fun z hz=>?_⟩
  rcases light z (mem_filter.mp hz).2 with h | h
  ·left;intro e he
   obtain ⟨hA,hs⟩ := mem_filter.mp he
   obtain ⟨y,hy,hh⟩ := (mem_filter.mp (h e hA hs)).2
   exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hA,hh⟩⟩
  ·right
   refine le_trans (mul_le_mul (by linarith:4*(3*L)≤(q:ℝ)) (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h
   intro e he
   simp only [mem_filter,mem_inter,mem_union,mem_biUnion,a3,mem_univ,true_and] at he ⊢
   obtain ⟨⟨a,b⟩,c | ⟨y,hy,_,c⟩⟩ := he
   exacts [⟨a,b,.inl c⟩,⟨a,b,.inr ⟨y,hy,c⟩⟩]
 ·refine (Nat.mul_le_mul_left _ (degree_mono ?_ U.val)).trans
   ((Nat.mul_le_mul_left _ (il hs M U)).trans (weak (small U.val)))
  exact fun e he=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp he).2).1⟩
 ·exact (Nat.mul_le_mul_left _ (il (by omega) M U)).trans (weak (small U.val))
 ·by_cases c: #S<t
  ·exact live S (mem_filter.mpr ⟨hS,c⟩) sub
  ·have q:S=e.val := eq_of_subset_of_card_le sub (by rw [e.2];omega)
   exact hz (mem_filter.mpr ⟨mem_univ _,q▸hS⟩)
theorem i5 (U:Finset (Fin w)) (S:Finset (Fin w ↪ Fin n)):S.biUnion (ϝ t U)=({e:Œ n t | ∃i∈S,e.1⊆U.map i}:Finset (Œ n t)) := by
 ext e;simp [fT]
theorem jj {U:Finset (Fin w)} {s ν:ℝ} {c:ℕ} {R:Finset (Ő n t)→Ő n t→Prop} {G:Finset (Fin w ↪ Fin n)→Prop}
 (hs:0≤ s) (h:pr univ (ϒ n t U s) (fun Y=>¬db U (ν*s*n^t) R Y)≤1/c)
 (use:∀S,R (S.image (ϝ t U)) (S.biUnion (ϝ t U))→G S):RR t U s ν c G := by
 rw [lX]
 have h := (Ź (aT _ _ _ hs) (c8 _ _ _ _) (fun Y _ (no:¬∀V⊆Y,ab t V→((Y \ V).card:ℝ)≤ν*s*n^t→∃S⊆V,G S) (ok:db U (ν*s*n^t) R Y)=>
  no fun V v sep Š=>by
   obtain ⟨S,i,r⟩ := ok V v sep Š
   exact ⟨S,i,use S r⟩)).trans h
 rcases Nat.eq_zero_or_pos c with rfl | hc
 ·simp
 ·have:(0:ℝ)<c := Nat.cast_pos.mpr hc
  rwa [le_div_iff₀' this] at h
theorem mb (ht:1≤t) (h:XT t):Pattern.ig t := by
 intro D b _ _ ε L ep lp
 obtain ⟨m,hm⟩ := exists_nat_ge (1/ε+12*L)
 obtain ⟨C,h⟩ := h (D+b+m+1)
 refine ⟨max C 1,by positivity,fun w U hU=>?_⟩
 obtain ⟨ν,vp,h⟩ := h w U hU
 refine ⟨ν,vp,fun s hs h1=>?_⟩
 filter_upwards [h s hs h1,eventually_ge_atTop b] with n h hn
 rw [lX] at h
 have q1:(m:ℝ)≤(D+b+m+1:ℕ) := by push_cast;linarith [(Nat.cast_nonneg D:(0:ℝ)≤D),(Nat.cast_nonneg b:(0:ℝ)≤b)]
 have q2:1/ε≤(D+b+m+1:ℕ) := by linarith
 have q3:12*L≤(D+b+m+1:ℕ) := by linarith [show 0<1/ε by positivity]
 have q4:1/((D+b+m+1:ℕ):ℝ)≤ε := by
  rw [div_le_iff₀ (by positivity)];rwa [div_le_iff₀' ep] at q2
 refine le_trans ?_ ((le_div_iff₀' (by norm_num:(0:ℝ)<128)).mpr h)
 refine Ź (aT _ _ _ hs.le) (c8 _ _ _ _) fun Y _ no ok=>no fun V v sep Š=>?_
 obtain ⟨S,i,r⟩ := ok V v sep Š
 rw [←i5] at r
 exact ⟨S,i,jW ht (by omega) (by omega) hn (br hs.le) q4 q3 (le_max_left _ _) r⟩
end ő.Step
end
section
namespace ő.Step
open Finset Filter Ž Pattern Ų ŗ Ř Ϫ ŕ Extension ť
open scoped Classical
variable {n k t w q m C:ℕ}
theorem dq {A:Ő n t}:ź k (Ŷ A)↔∀U:Finset (Fin n),#U<t→(k-#U).choose (t-#U)∣ #{e∈A | U⊆e.1} := by
 rw [g2]
 exact ⟨fun h U hU=>h _ hU ⟨U,rfl⟩,fun h j hj U=>by have := h U.1 (by rw [U.2];exact hj);rwa [U.2] at this⟩
def mR (q C:ℕ) (F:Ő n k) (tiles:Finset (Ő n t)) (A:Ő n t) (X:Ő n k):Prop :=
 ∃V P:Ő n t,∃M:Finset (Finset (Fin n)),P⊆V∧ź k (Ŷ V)∧Sm q M∧V⊆A∧
  (∀W⊆P,ź k (Ŷ (V \ W))→∃D⊆V \ W,ϛ k tiles D∧Fill (Ŷ ((V \ W) \ D)) F X)∧
  ∀e∉V,(∀S∈M,¬S⊆e.1)→ϵ C P F e
def PS (q C:ℕ) (U:Finset (Fin w)) (F:Finset (Œ n k)) (S:Finset (Fin w ↪ Fin n)) (x:Lists n k t m):Prop :=
 let v (A:Finset (Œ n t)) := ∀U,#U<t→(k-#U).choose (t-#U)∣ #{e∈A | U⊆e.1}
 ∃V P:Finset (Œ n t),∃M,P⊆V∧v V∧Sm q M∧(∀e∈V,∃i∈S,e.1⊆U.map i)∧
 (∀W⊆P,v (V \ W)→∃D⊆V \ W,(∀i∈S,v {e∈D | e.1⊆U.map i})∧
 ∃Q:Finset (Œ n k),(∀B∈Q,B∉F∧∃e i,(x e i).1=B)∧
 ∀e:Œ n t,#{B∈Q | e.1⊆B.1}=if e∈(V \ W) \ D then 1 else 0)∧∀e∉V,(∀S∈M,¬S⊆e.1)→
 n^(k-t)≤C* #{B:Œ n k | B∉F∧e.1⊆B.1∧∀g:Œ n t,g.1⊆B.1→ g=e∨g∈P}
theorem iR {U:Finset (Fin w)} {S:Finset (Fin w ↪ Fin n)} {V:Ő n t}:ϛ k (S.image (ϝ t U)) V↔
 ∀i∈S,∀T:Finset (Fin n),#T<t→(k-#T).choose (t-#T)∣ #{e∈({e∈V | e.1⊆U.map i}:Finset (Œ n t)) | T⊆e.1} := by
 unfold ϛ
 simp only [mem_image,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
 refine forall₂_congr fun i _=>?_
 rw [dq,show V∩ϝ t U i=({e∈V | e.1⊆U.map i}:Finset (Œ n t)) by ext;simp [fT]]
theorem nF {U:Finset (Fin w)} {F:Finset (Œ n k)} {S:Finset (Fin w ↪ Fin n)} {x:Lists n k t m}:
 mR q C F (S.image (ϝ t U)) (S.biUnion (ϝ t U)) (seen x)↔PS q C U F S x := by
 unfold mR PS
 refine exists_congr fun V=>exists_congr fun P=>exists_congr fun M=>and_congr_right fun _=>and_congr dq (and_congr_right fun _=>and_congr ?_ (and_congr ?_ ?_))
 ·rw [i5]
  exact forall₂_congr fun e _=>by simp
 ·refine forall₂_congr fun W _=>imp_congr dq (exists_congr fun D=>and_congr_right fun _=>and_congr iR mJ)
 ·exact forall₂_congr fun e _=>imp_congr_right fun _=>lj
theorem rel_iff {p:Ő n k→Prop} {κ M:ℕ}:aj t κ M p↔∀m,n≤2^(κ*m)→∃Z:Finset (Lists n k t m),n^M* #Z≤ #Z+ #Zᶜ∧∀x∉Z,p (seen x) := by
 refine forall₂_congr fun m _=>?_
 simp only [card_add_card_compl]
 refine ⟨fun h=>⟨_,h,fun x hx=>by simpa using hx⟩,fun ⟨Z,h,g⟩=>(Nat.mul_le_mul_left _ (card_le_card fun x hx=>?_)).trans h⟩
 by_contra c
 exact (mem_filter.mp hx).2 (g x c)
def PP (k t:ℕ):Prop := ∀q,∀ᶠ h in atTop,(∀i<t,(k-i).choose (t-i)∣(h-i).choose (t-i))→∀w (U:Finset (Fin w)),#U=h→
 ∃ν>0,∀b>(0:ℝ),∃s>0,s≤b∧∃C,∀ᶠ n in atTop,
 ∀F:Finset (Œ n k),(∀e:Œ n t,C* #{B∈F | e.1⊆B.1}≤(n-t).choose (k-t))→RR t (n := n) U s ν 64 fun S=>
 ∀m,n≤2^(q*m)→∃Z:Finset ((e:Œ n t)→Fin m→{B:Œ n k // e.1⊆B.1}),n^q* #Z≤ #Z+ #Zᶜ∧∀x∉Z,PS q C U F S x
end ő.Step
end
section
namespace ő.Step
open Finset Filter Ž Pattern Ų ŗ Ř Ϫ ŕ Extension ť
open scoped Classical
variable {n k t w q m C:ℕ}
theorem h6 {V:Ő n t} {tiles:Finset (Ő n t)} (sep:ő.œ.Ŕ tiles) (cov:∀e∈V,∃T∈tiles,e∈T)
 (h:ϛ k tiles V):ź k (Ŷ V) := by
 rw [dq]
 intro U hU
 have eq:({e∈V | U⊆e.1}:Finset (Œ n t))=tiles.biUnion fun T=>{e∈V∩T | U⊆e.1} := by
  ext e;simp only [mem_filter,mem_biUnion,mem_inter]
  exact ⟨fun h=>(cov e h.1).imp fun T c=>⟨c.1,⟨h.1,c.2⟩,h.2⟩,fun ⟨_,_,h,s⟩=>⟨h.1,s⟩⟩
 rw [eq,card_biUnion fun B hB C hC ne=>disjoint_left.mpr fun e a b=>
  disjoint_left.mp (sep B hB C hC ne) (mem_inter.mp (mem_filter.mp a).1).2 (mem_inter.mp (mem_filter.mp b).1).2]
 exact dvd_sum fun T hT=>dq.mp (h T hT) U hU
theorem j4 {D C':ℕ} (hq:q≤D) (hC:C≤C') (ht:1≤t) {F:Ő n k} {tiles:Finset (Ő n t)} {A:Ő n t} {X:Ő n k}
 (tiled:ő.œ.Ŕ tiles) (cov:∀e∈A,∃T∈tiles,e∈T) (h:gT D C univ F tiles A X):mR q C' F tiles A X := by
 obtain ⟨V,va,Ŭ,drop,all,P,Z,M,small,few,menus,Q,found,p,sep,leg,pack,adj⟩ := h
 have tw {W:Ő n t} (sub:W⊆V) (h:ϛ k Ŭ W):ϛ k tiles W := by
  intro T hT
  by_cases a:T∈Ŭ
  ·exact h T a
  have z:W∩T= ∅ := disjoint_iff_inter_eq_empty.mp ((drop T hT a).mono_left sub)
  intro j _ U
  simp [z,Ŷ]
 refine ⟨V,P,M∪Z.image Subtype.val,p,h6 tiled (fun e he=>cov e (va he)) (tw (Subset.refl _) all),mW ht hq small few,va,
  fun W hW dv=>?_,fun e he live=>?_⟩
 ·have alive:covered t Q⊆V \ W := fun _ he=>
   mem_sdiff.mpr ⟨cI.k1 leg he,fun u=>disjoint_right.mp sep he (hW u)⟩
  obtain ⟨S,hs,states⟩ := adj _ sdiff_subset alive dv
  have cS:covered t S⊆V \ W := fun e he=>alive (by
   obtain ⟨T,hT,h⟩ := ũ.ř.mp he
   exact ũ.ř.mpr ⟨T,hs hT,h⟩)
  refine ⟨(V \ W) \ covered t S,sdiff_subset,tw (sdiff_subset.trans sdiff_subset) states,S,
   disjoint_left.mpr fun T hT=>(mem_filter.mp (leg (hs hT))).2.1,hs.trans found,fun e=>?_⟩
  rw [Finset.sdiff_sdiff_eq_self cS,Ŷ]
  split_ifs with c
  ·exact le_antisymm ((degree_mono hs e.val).trans ((Ť Q e).trans pack)) (mem_filter.mp c).2
  ·exact Nat.eq_zero_of_not_pos fun h=>c (mem_filter.mpr ⟨mem_univ _,h⟩)
 ·have := menus e (mem_sdiff.mpr ⟨mem_univ _,he⟩) (fun S hS=>live S (mem_union_left _ hS))
   fun hZ=>live e.1 (mem_union_right _ (mem_image_of_mem _ hZ)) (Subset.refl _)
  exact this.trans (Nat.mul_le_mul_right _ hC)
theorem g1 (ht:t<k) (tp:1≤t) (pru:kd k t):PP k t := by
 intro q
 obtain ⟨c,C₀,cp,cs,bp,H⟩ := pru (q+1) (by omega)
 filter_upwards [H,d8 ht tp cp cs bp] with h h1 h2
 intro adm w U hU
 have adm:Admissible h k t 1 := fun j hj=>by rw [one_mul];exact adm j hj
 obtain ⟨ν,vp,h1⟩ := h1 adm w U hU
 refine ⟨ν,vp,fun s₀ hs=>?_⟩
 obtain ⟨s,β,J,sp,sl,bp',jp,h1⟩ := h1 s₀ hs
 obtain ⟨C,E,hC,hE,h2⟩ := h2 adm (tick s) β (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos sp))) bp' J jp
 refine ⟨s,sp,sl,C+E,?_⟩
 filter_upwards [h1,h2 (q+1) (q+1) (by omega),eventually_ge_atTop 1] with n h1 h2 hn
 intro F hF
 refine jj (c := 64) sp.le (by exact_mod_cast h1) fun S r=>?_
 obtain ⟨tiled,_,_,cov,_⟩ := id r
 have r := h2 (q+1) univ F (cA.mpr fun U=>(Nat.mul_le_mul_right _ (by omega)).trans (hF U)) _ _ r
 intro m hm
 obtain ⟨Z,z,good⟩ := rel_iff.mp r m (hm.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))))
 exact ⟨Z,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn (by omega))).trans z,fun x hx=>
  nF.mp (j4 (by omega) (by omega) tp tiled cov (good x hx))⟩
theorem mP (ht:t<k) (tp:1≤t) (h:XT t):PP k t :=
 g1 ht tp (Pattern.m7 ht.le (ŧ.f5 ht.le) (mb tp h))
end ő.Step
end
section
namespace ő.Step
theorem q2:∀k t:ℕ,2≤t→t<k→XT t→PP k t := fun _ _ ht hk=>mP hk (by omega)
end ő.Step
end
theorem OMA.solution : OMA.R_SteinerSystems_infinitely_many_steiner_t5_R2.H2 := ő.Step.q2
