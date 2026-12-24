import OMAReductions.R_SteinerSystems_infinitely_many_steiner_t5_R2
import Mathlib
-- Problem: Steiner systems: infinitely many with t = 5, step R2.H1
-- The same statement and proof as step R3.H1 of Erdos722.erdos_722, filed by the same author.
-- Credit: @gearashi
-- Source: https://github.com/methuku-git-hub/ordinary-designs-lean/tree/5cfa8c31c6c37b527ba1541de214ee1827c43cb7/OrdinaryDesigns
/-!
# The deletion law for a random family of tiles

This is a port, in one file, of a part of the public Lean development ordinary-designs-lean by Abhishek Methuku with
OpenAI Codex (source above, Apache License 2.0), namely of what its module Deletion needs.
The development formalizes Hitting times for designs in random hypergraphs by Dong Yeap Kang, Hyunwoo Lee and Abhishek
Methuku.

Changes: the original is written for Lean 4.35.0, and some proofs were adapted to Lean 4.33.1 and the Mathlib version used
here. The modules are joined, declarations that are not needed, comments and optional blanks are removed.
The sections at the end are new. They bring the theorem to the wording of the step, in which every notion is written out.

Outline.
* Every embedding of the points of a tile is chosen independently with a small probability. With high probability, for all
  sets of roots and all patterns on a bounded number of points, the number of extensions of the roots to the pattern is
  within a factor 1 ± δ of the expected number (sections on rooted patterns and reference samples).
* Weighted sums over pairs of families of lower faces are bounded for all families at the same time, by exponential weights.
  For pairs of members a second moment is used (sections on cuts, pairs and row moments).
* When few copies are lost, faces that lost too much are removed one after the other, smallest faces first, together with
  the tiles through them. Each removal is charged to the last earlier choice through each intersection. The charges sum to
  a small multiple of the loss, so only a small family M of faces is bad (choice histories, charges, total cost).
* The remaining tiles have typical pattern counts, and every W in their union lies in a cheap union of stars that is closed
  for the star rule. The constant C does not depend on the tile size or the density (star closure, stable survivors).
-/
section
section
namespace Designs
open Finset
noncomputable section
abbrev Face (n r:ℕ) := {U:Finset (Fin n) // U.card=r}
abbrev Family (n r:ℕ) := Finset (Face n r)
variable {n k t h:ℕ}
def N (n t:ℕ) := n.choose t
def degree (G:Family n k) (U:Finset (Fin n)):ℕ :=
 (G.filter fun T=>U⊆T.val).card
def delta (j:ℕ) (G:Family n k):ℕ :=
 (univ:Family n j).sup fun U=>degree G U.val
end
end Designs
end
end
section
section
namespace Designs
open Finset
variable {n k t v j h:ℕ}
theorem degree_mono {D G:Family n k} (sub:D⊆G) (U:Finset (Fin n)):
 degree D U≤degree G U :=
 card_le_card (filter_subset_filter _ sub)
theorem degree_le_delta (D:Family n k) (e:Face n j):
 degree D e.val≤delta j D :=
 le_sup (f := fun U:Face n j=>degree D U.val) (mem_univ e)
end Designs
end
end
section
section
namespace Designs
open Finset
noncomputable section
open scoped Classical
variable {n k t h v u:ℕ} {p:ℝ}
def atom (p:ℝ) (M j:ℕ) := p^j*(1-p)^(M-j)
def bin (p:ℝ) (M j:ℕ) := atom p M j*(M.choose j:ℝ)
end
end Designs
end
end
section
section
namespace Designs
open Finset
noncomputable section
open scoped Classical
variable {α:Type} {A:Finset α} {p:ℝ} {f g:Finset α→Prop}
def pr (A:Finset α) (p:ℝ) (f:Finset α→Prop):ℝ :=
 ∑D∈A.powerset,if f D then atom p A.card D.card else 0
@[simp] theorem pr_empty (p:ℝ) (f:Finset α→Prop):
 pr ∅ p f=if f ∅ then 1 else 0 := by simp [pr,atom]
theorem pr_insert [DecidableEq α] {a:α} (ha:a∉A) (p:ℝ) (f:Finset α→Prop):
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
theorem pr_mono (hp:0≤p) (hp':p≤1) (le:∀D⊆A,f D→ g D):
 pr A p f≤pr A p g := by
 apply sum_le_sum
 intro D hD
 have hw:0≤atom p A.card D.card :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)
 by_cases h:f D
 ·simp [h,le _ (mem_powerset.mp hD) h]
 ·simp only [if_neg h]
  split<;>first | assumption | exact le_rfl
theorem pr_congr (eq:∀D⊆A,f D↔g D):pr A p f=pr A p g := by
 apply sum_congr rfl
 intro D hd
 simp only [eq D (mem_powerset.mp hd)]
@[simp] theorem pr_true (A:Finset α) (p:ℝ):pr A p (fun _=>True)=1 := by
  classical
  induction A using Finset.induction_on with
  | empty=>simp
  | @insert a A ha ih=>rw [pr_insert ha];simpa only [ih] using
     (show (1-p)*1+p*1=(1:ℝ) by ring)
@[simp] theorem pr_false (A:Finset α) (p:ℝ):pr A p (fun _=>False)=0 := by
  simp [pr]
theorem pr_nonneg (hp:0≤p) (hp':p≤1) (A:Finset α) (f:Finset α→Prop):
 0≤pr A p f := (pr_false A p).symm.le.trans (pr_mono hp hp' (fun _ _ h=>h.elim))
theorem pr_split (A:Finset α) (p:ℝ) (f g:Finset α→Prop):
 pr A p f=pr A p (fun D=>f D∧g D)+pr A p (fun D=>f D∧¬g D) := by
 unfold pr
 rw [←sum_add_distrib]
 apply sum_congr rfl
 intro D _
 by_cases h:g D<;>simp [h]
theorem pr_compl (A:Finset α) (p:ℝ) (f:Finset α→Prop):
 pr A p (fun D=>¬f D)=1-pr A p f := by
 have e := pr_split A p (fun _=>True) f
 simp only [true_and,pr_true] at e
 exact eq_sub_of_add_eq' e.symm
theorem pr_union_le {ι:Type} (hp:0≤p) (hp':p≤1) (s:Finset ι)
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
theorem pr_independent [DecidableEq α] (A:Finset α) (p:ℝ) (f g:Finset α→Prop)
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
   rw [pr_insert ha,pr_insert ha p f,pr_insert ha p g,h1,h2]
   rcases sep a (mem_insert_self _ _) with h | h
   ·rw [show (fun D=>f (insert a D))=f from funext fun D=>propext (h D)]
    ring
   ·rw [show (fun D=>g (insert a D))=g from funext fun D=>propext (h D)]
    ring
theorem pr_harris [DecidableEq α] (hp:0≤p) (hp':p≤1) (A:Finset α)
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
   have hF:pr A p f≤pr A p F := pr_mono hp hp' fun D _=>hf (subset_insert _ D)
   have hG:pr A p g≤pr A p G := pr_mono hp hp' fun D _=>hg (subset_insert _ D)
   rw [pr_insert ha,pr_insert ha p g,pr_insert ha]
   apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left h2 hp))
   have nn := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
    (mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hG))
   unfold F G at*
   linarith only [nn]
end
end Designs
end
end
section
section
namespace Designs
open Finset
variable {n k t j v:ℕ}
theorem interval_card (U:Face n j) (V:Finset (Fin n)) (hj:j≤t)
 (sub:U.val⊆V):
 ((univ:Family n t).filter fun e=>U.val⊆e.val∧e.val⊆V).card=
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
theorem full_degree (U:Face n j) (hj:j≤k):
 degree (univ:Family n k) U.val=(n-j).choose (k-j) := by
 simpa [degree] using interval_card (t := k) U univ hj (subset_univ _)
theorem face_count (n t:ℕ):Fintype.card (Face n t)=N n t := by
 simp [N]
end Designs
end
end
section
section
namespace Designs
open Finset
noncomputable section
variable {n k t v j r J K:ℕ}
theorem full_degree_le (U:Face n j) (hj:j≤k):
 degree (univ:Family n k) U.val≤n^(k-j) := by
 rw [full_degree U hj]
 exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
end
end Designs
end
end
section
section
namespace Designs
open Finset
noncomputable section
variable {n k t h v:ℕ}
def lowerTail (M v:ℕ) (p:ℝ) := ∑j∈range v,bin p M j
end
end Designs
end
end
section
section
namespace Designs
open Finset Real
open scoped Classical
noncomputable section
variable {α:Type} {p:ℝ} {M h v:ℕ}
theorem pr_filter (A:Finset α) (p:ℝ) (q:α→Prop) [DecidablePred q]
 (f:Finset α→Prop):
 pr A p (fun D=>f (D.filter q))=pr (A.filter q) p f := by
 classical
 induction A using Finset.induction_on generalizing f with
 | empty=>simp
 | @insert a A ha ih=>
   rw [pr_insert ha,filter_insert]
   by_cases h:q a
   ·rw [if_pos h,pr_insert (show a∉A.filter q from fun h=>ha (mem_filter.mp h).1)]
    simp only [filter_insert,h,ite_true,ih]
    rw [ih (fun D=>f (insert a D))]
   ·simp only [filter_insert,h,ite_false,ih]
    ring
theorem pr_card (A:Finset α) (p:ℝ) (v:ℕ):
 pr A p (fun D=>D.card<v)=lowerTail A.card v p := by
 unfold lowerTail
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
theorem pr_count (A:Finset α) (p:ℝ) (q:α→Prop) [DecidablePred q] (v:ℕ):
 pr A p (fun D=>(D.filter q).card<v)=lowerTail (A.filter q).card v p := by
 rw [pr_filter A p q (fun D=>D.card<v),pr_card]
theorem pr_none (A:Finset α) (p:ℝ) (q:α→Prop) [DecidablePred q]:
 pr A p (fun D=>(D.filter q).card=0)=(1-p)^(A.filter q).card := by
 simpa [lowerTail,bin,atom,Nat.lt_one_iff] using pr_count A p q 1
end
end Designs
end
end
section
section
namespace Designs.Coin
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
theorem expectation_sum (A:Finset α) (p:ℝ) (S:Finset ι) (f:ι→Finset α→ℝ):
 mean A p (fun D=>∑i∈S,f i D)=∑i∈S,mean A p (f i) := by
 unfold mean
 simp only [mul_sum]
 rw [sum_comm]
theorem insert_mean {x:α} (hx:x∉A) (p:ℝ) (f:Finset α→ℝ):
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
end Designs.Coin
end
end
section
section
namespace Designs.Coin
open Finset Real
open scoped Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p β:ℝ}
variable {f:Finset α→ℝ} {c:α→ℝ}
theorem bit_cost {d y x:ℝ} (hp:0≤p) (close: |y-x| ≤d) (le:d≤1):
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
def Changes (A:Finset α) (c:α→ℝ) (f:Finset α→ℝ) :=
 ∀x∈A,∀D,|f (insert x D)-f D| ≤c x
theorem mean_distance {g:Finset α→ℝ} {d:ℝ}
 (hp:0≤p) (hp':p≤1) (close:∀D,|g D-f D| ≤d):
 |mean A p g-mean A p f| ≤d := by
 have upper:mean A p g≤ mean A p (fun D=>f D+d) :=
  mono hp hp' fun D _=>by linarith [(abs_le.mp (close D)).2]
 have lower:mean A p f≤ mean A p (fun D=>g D+d) :=
  mono hp hp' fun D _=>by linarith [(abs_le.mp (close D)).1]
 rw [plus,constant] at upper lower
 exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem bounded (hp:0≤p) (hp':p≤1)
 (close:Changes A c f) (small:∀x∈A,c x≤1):
 mean A p (fun D=>exp (f D))≤exp (mean A p f+∑x∈A,p*(c x)^2) := by
 induction A using Finset.induction_on generalizing f with
 | empty=>simp [mean,atom]
 | @insert x A hx ih=>
   let g := fun D=>f (insert x D)
   have size := fun y (hy:y∈A)=>small y (mem_insert_of_mem hy)
   have rest:Changes A c f := fun y hy=>close y (mem_insert_of_mem hy)
   have other:Changes A c g := by
    intro y hy D
    unfold g
    rw [insert_comm]
    exact rest y hy _
   have lo := ih rest size
   have hi := ih other size
   have pay := bit_cost hp (mean_distance (A := A) hp hp'
    (close x (mem_insert_self _ _))) (small x (mem_insert_self _ _))
   rw [insert_mean hx,insert_mean hx,sum_insert hx,add_comm (p*c x^2)]
   apply (add_le_add (mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left hi hp)).trans
   rw [exp_add,exp_add (mean A p g),←mul_assoc,←mul_assoc,←add_mul]
   apply (mul_le_mul_of_nonneg_right pay (exp_pos _).le).trans_eq
   rw [←exp_add]
   congr 1;ring
end
end Designs.Coin
end
end
section
section
namespace Designs.Round
open Finset Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
theorem present (p:ℝ) (hi:i∈E):pr E p (fun A=>i∈A)=p := by
 have no:pr (E.erase i) p (fun A=>i∈A)=0 :=
  (pr_congr (g := fun _=>False) (fun A h=>iff_false_intro
    (fun ha=>notMem_erase i E (h ha)))).trans (pr_false _ _)
 rw [←insert_erase hi,pr_insert (notMem_erase _ _),no]
 simp
end
end Designs.Round
end
end
section
section
namespace Designs.Draw
open Finset
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} [Fintype α] {d:ℕ}
def bit (p:Prop):ℝ := if p then 1 else 0
theorem bit_pos (p:Prop):0≤bit p := by unfold bit;split<;>simp
@[simp] theorem bit_yes {p:Prop} (hp:p):bit p=1 := if_pos hp
@[simp] theorem bit_no {p:Prop} (hp:¬p):bit p=0 := if_neg hp
namespace Fixing
end Fixing
end
end Designs.Draw
end
end
section
section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
def hits (I:Finset ι) (V:ι→Finset α) (x:α) := I.filter fun i=>x∈V i
def count (I:Finset ι) (P:ι→Finset α→Prop) (X:Finset α) :=
 ∑i∈I,bit (P i X)
def Uses (I:Finset ι) (V:ι→Finset α) (P:ι→Finset α→Prop) :=
 ∀i∈I,∀x∉V i,∀X,P i (insert x X)↔P i X
theorem count_eq (I:Finset ι) (P:ι→Finset α→Prop) (X:Finset α):
 count I P X=((I.filter fun i=>P i X).card:ℝ) := by
 rw [count]
 simp [bit]
theorem mean_count (A:Finset α) (p:ℝ) (h:∀i∈I,s≤pr A p (P i)):
 I.card*s≤Coin.mean A p (count I P) := by
 unfold count
 rw [Coin.expectation_sum]
 have eq (i):Coin.mean A p (fun X=>bit (P i X))=pr A p (P i) := Coin.indicator _ _ _
 simpa only [eq,sum_const,nsmul_eq_mul] using! sum_le_sum h
theorem count_bit (I:Finset ι) (f:ι→Prop) [DecidablePred f]:
 ∑i∈I,bit (f i)=((I.filter f).card:ℝ) := by
 rw [card_filter,Nat.cast_sum]
 exact sum_congr rfl fun i _=>by by_cases h:f i<;>simp [bit,h]
theorem total_hits (A:Finset α) (small:∀i∈I,((V i).card:ℝ)≤C):
 ∑x∈A,((hits I V x).card:ℝ)≤I.card*C := by
 have eq (x):((hits I V x).card:ℝ)=∑i∈I,bit (x∈V i) := by
  exact (count_bit I (fun i=>x∈V i)).symm
 simp_rw [eq]
 rw [sum_comm]
 apply le_trans _ ((sum_le_sum small).trans_eq (by rw [sum_const,nsmul_eq_mul]))
 apply sum_le_sum
 intro i _
 rw [count_bit A (fun x=>x∈V i)]
 exact Nat.cast_le.mpr (card_le_card fun _ m=>(mem_filter.mp m).2)
theorem change (h:Uses I V P) (ap:0≤a) (A:Finset α):
 Coin.Changes A (fun x=>a*(hits I V x).card) (fun X=> -a*count I P X) := by
 intro x _ D
 dsimp only
 rw [←mul_sub,abs_mul,abs_neg,abs_of_nonneg ap]
 apply mul_le_mul_of_nonneg_left _ ap
 rw [count,count,←sum_sub_distrib]
 apply (abs_sum_le_sum_abs _ _).trans
 have eq:((hits I V x).card:ℝ)=∑i∈I,bit (x∈V i) := (count_bit I (fun i=>x∈V i)).symm
 rw [eq]
 apply sum_le_sum
 intro i m
 by_cases z:x∈V i
 ·rw [bit_yes z]
  by_cases a:P i (insert x D)<;>by_cases b:P i D<;>simp [bit,a,b]
 simp [h i m x z D,z]
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {u:ℝ}
theorem quadratic (hp:0≤p) (up:0≤u) (cp:0≤C)
 (small:∀i∈I,p*((V i).card:ℝ)≤C)
 (ap:0≤a) (limit:∀x∈A,a*(hits I V x).card≤C*u):
 ∑x∈A,p*(a*(hits I V x).card)^2≤C*u*a*(I.card*C) := by
 have total:p*∑x∈A,((hits I V x).card:ℝ)≤I.card*C := by
  rcases hp.eq_or_lt with h|h
  ·rw [←h,zero_mul];positivity
  apply (mul_le_mul_of_nonneg_left (total_hits A (C := C/p)
   (fun i m=>(le_div_iff₀' h).mpr (small i m))) h.le).trans_eq
  field_simp
 apply le_trans _ (mul_le_mul_of_nonneg_left total (show 0≤C*u*a by positivity))
 rw [mul_sum,mul_sum]
 apply sum_le_sum
 intro x h
 rw [sq,mul_left_comm (C*u*a) p,mul_assoc (C*u)]
 exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (limit x h) (by positivity)) hp
theorem sparse_tail (hp:0≤p) (hp':p≤1) (up:0<u) (cp:0≤C)
 (one:C*u≤1) (budget:2*C^2*u≤δ)
 (ne:I.Nonempty) (use:Uses I V P)
 (small:∀i∈I,p*((V i).card:ℝ)≤C)
 (rare:∀x∈A,n*((hits I V x).card:ℝ)≤C*I.card)
 (low:∀i∈I,s≤pr A p (P i)):
 pr A p (fun X=>count I P X<(s-δ)*I.card)≤exp (-(u*δ/2*n)) := by
 let a := u*n/I.card
 have ap:0≤a := by unfold a;positivity
 have num:0<(I.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
 have eq:a*I.card=u*n := div_mul_cancel₀ _ num.ne'
 have lim (x) (m:x∈A):a*(hits I V x).card≤C*u := by
  apply (mul_le_mul_iff_left₀ num).mp
  calc
   _=a*I.card*(hits I V x).card := by ring
   _≤_ := by rw [eq];linarith [mul_le_mul_of_nonneg_left (rare x m) up.le]
 have z := Coin.bounded hp hp' (change use ap A) (fun x m=>(lim x m).trans one)
 let E := fun X=>count I P X<(s-δ)*I.card
 let r := -a*((s-δ)*I.card)
 have le:exp r*pr A p E≤Coin.mean A p (fun X=>exp (-a*count I P X)) := by
  rw [←Coin.indicator,←Coin.linear]
  apply Coin.mono hp hp'
  intro X _
  split
  next b=>
   rw [mul_one]
   exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt b) (neg_nonpos.mpr ap))
  rw [mul_zero];exact (exp_pos _).le
 apply (mul_le_mul_iff_right₀ (exp_pos r)).mp
 apply (le.trans z).trans
 rw [←exp_add,exp_le_exp,Coin.linear]
 have upper := quadratic hp up.le cp small ap lim
 have v := mul_le_mul_of_nonpos_left (mean_count A p low) (neg_nonpos.mpr ap)
 apply (add_le_add v upper).trans
 unfold r
 calc
  _= -a*((s-δ)*I.card)+(C^2*u-δ)*(a*I.card) := by ring
  _≤_ := by rw [eq];linarith [mul_le_mul_of_nonneg_right budget (show 0≤u*n by positivity)]
theorem constants (cp:0<C) (dp:0<δ):
 ∃u:ℝ,0<u∧C*u≤1∧2*C^2*u≤δ := by
 exact ⟨min (1/C) (δ/(2*C^2)),by positivity,
  (le_div_iff₀' cp).mp (min_le_left _ _),
  (le_div_iff₀' (by positivity)).mp (min_le_right _ _)⟩
end
end Designs.Pattern
end
end
section
section
namespace Designs.Reserve
open Finset
open scoped Classical
noncomputable section
variable {n k t D:ℕ} {G V W R P:Family n t} {X Y F:Family n k}
 {g:Face n t→ℕ}
theorem lost_le (S:Finset (Fin n)) (R:Family n t):
 (univ.filter fun x:Fin n=>x∉S∧insert x S∈R.image Subtype.val).card≤
   delta (t-1) R := by
 by_cases eq:S.card=t-1
 ·let s:Face n (t-1) := ⟨S,eq⟩
  refine le_trans ?_ (degree_le_delta R s)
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
end Designs.Reserve
end
end
section
section
namespace Designs.Link
open Finset
open scoped Classical
noncomputable section
variable {n t k A:ℕ} {G:Family n t} {Q B:Family n k}
 {M H:Finset (Finset (Fin n))} {U S:Finset (Fin n)}
def Live (H:Finset (Finset (Fin n))) (U:Finset (Fin n)) :=
 ∀S∈H,¬S⊆U
theorem live_down {V:Finset (Fin n)} (h:Live H U) (sub:V⊆U):Live H V :=
 fun _ hs s=>h _ hs (s.trans sub)
end
end Designs.Link
end
end
section
section
namespace Designs.Reserve
open Finset Link
open scoped Classical
noncomputable section
variable {n k t D C κ p:ℕ} {G R:Family n t} {M:Finset (Finset (Fin n))}
 {F X:Family n k}
def layer (s:ℕ) (M:Finset (Finset (Fin n))):Family n s :=
 univ.filter fun e=>e.val∈M
def SmallFaces (D t:ℕ) (M:Finset (Finset (Fin n))):Prop :=
 (∀S∈M,S.Nonempty∧S.card<t)∧
   ∀s,1≤ s→s<t→D*delta (s-1) (layer s M)≤n
end
end Designs.Reserve
end
end
section
section
namespace Designs.Polymer
open Finset Real
open scoped Classical
noncomputable section
variable {α β:Type} [DecidableEq α] [DecidableEq β]
omit [DecidableEq β] in
theorem mass_bound {U:Finset α} {B:Finset β} {a:α→ℝ} {b:β→ℝ}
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
theorem all_subsets (B:Finset α) (a:α→ℝ) (pos:∀p,0≤a p):
 (∑U∈B.powerset,∏p∈U,a p)≤exp (∑p∈B,a p) := by
 rw [←prod_one_add,exp_sum]
 exact prod_le_prod (fun p _=>add_nonneg zero_le_one (pos _))
  (fun p _=>by rw [add_comm];exact add_one_le_exp _)
end
end Designs.Polymer
end
end
section
section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Reserve
variable {A V W:Family n t} {Q:Family n k}
 {tiles:Finset (Family n t)}
open Polymer
variable {B C:Family n t}
open Real
variable {r c l δ:ℝ}
variable {ι:Type} {I:Finset ι} {stars:ι→Family n t} {scale:ι→ℝ} {L:ℝ}
def LightOutside (I:Finset ι) (stars:ι→Family n t) (scale:ι→ℝ)
    (L:ℝ) (W B:Family n t) :=
 ∀i∈I,stars i⊆B∨4*L*((stars i∩(W∪B)).card:ℝ)≤ scale i
end
end Designs.Fourier
end
end
section
section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Reserve
variable {A V W:Family n t} {Q:Family n k}
 {tiles:Finset (Family n t)}
open Polymer
variable {B C:Family n t}
open Real
variable {r c l δ:ℝ}
variable {ι:Type} {I:Finset ι} {stars:ι→Family n t} {scale:ι→ℝ} {L:ℝ}
variable {C₀ b:ℝ}
def Closure (A:Family n t) (I:Finset ι) (stars:ι→Family n t)
    (scale:ι→ℝ) (L C₀:ℝ) :=
 ∀W⊆A,∃R⊆I,(∑i∈R,scale i)≤C₀*W.card∧
  LightOutside I stars scale L W (R.biUnion stars)
end
end Designs.Fourier
end
end
section
section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section
variable {n N t k m:ℕ} {h:n≤N} {U:Finset (Fin n)} {c:Face n t→ℕ}
 {V W:Family n t}
open Link
def tile (t:ℕ) (U:Finset (Fin n)):Family n t :=
 univ.filter fun e=>e.val⊆U
theorem tile_degree {u:Face n m} (a:u.val⊆U) (le:m≤t):
 degree (tile t U) u.val=(U.card-m).choose (t-m) := by
 rw [degree,tile,filter_filter]
 simp_rw [and_comm]
 exact interval_card u _ le a
theorem tile_size (t:ℕ) (U:Finset (Fin n)):
 (tile t U).card=U.card.choose t := by
 simpa [degree] using
  (tile_degree (u := (⟨∅,card_empty⟩:Face n 0)) (empty_subset U) (Nat.zero_le t))
end
end Designs.Signed
end
end
section
section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Reserve
variable {A V W:Family n t} {Q:Family n k}
 {tiles:Finset (Family n t)}
open Polymer
variable {B C:Family n t}
open Real
variable {r c l δ:ℝ}
open Signed
variable {m h:ℕ} {H Y:Finset (Fin n)} {T:Family n t}
open Filter Topology
theorem poly_exp (j:ℕ) {u:ℝ} (up:0<u):
 Tendsto (fun h:ℕ=>(h:ℝ)^j*exp (-(u*h))) atTop (𝓝 0) := by
 have s := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
  ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop up)).const_mul ((u⁻¹)^j)
 rw [mul_zero] at s
 apply s.congr'
 filter_upwards with h
 simp only [Function.comp_apply,←mul_assoc,←mul_pow,inv_mul_cancel₀ up.ne',one_mul]
end
end Designs.Fourier
end
end
section
section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section
variable {n k t j M:ℕ} [NeZero M]
open Reserve
variable {A V W:Family n t} {Q:Family n k}
 {tiles:Finset (Family n t)}
open Polymer
variable {B C:Family n t}
open Real
variable {r c l δ:ℝ}
open Signed
variable {m h:ℕ} {H Y:Finset (Fin n)} {T:Family n t}
open Filter Topology
def lower (n t:ℕ) := (univ:Finset (Finset (Fin n))).filter fun s=>s.card<t
def starRows (A:Family n t) (s:Finset (Fin n)) := A.filter fun e=>s⊆e.val
def reference (t:ℕ) (α:ℝ) (s:Finset (Fin n)) := α*n^(t-s.card)
theorem lower_count (hn:1≤n):(lower n t).card≤t*n^t := by
 let B (j:ℕ) := (univ:Family n j).image Subtype.val
 have sub:lower n t⊆(range t).biUnion B := by
  intro s hs
  exact mem_biUnion.mpr ⟨s.card,mem_range.mpr (mem_filter.mp hs).2,
   mem_image.mpr ⟨⟨s,rfl⟩,mem_univ _,rfl⟩⟩
 have each (j) (hj:j∈range t):(B j).card≤n^t := by
  apply card_image_le.trans
  rw [card_univ,face_count]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hn (mem_range.mp hj).le)
 apply ((card_le_card sub).trans card_biUnion_le).trans
 simpa only [sum_const,Nat.nsmul_eq_mul,card_range] using sum_le_sum each
theorem lower_limit (t:ℕ) {b α:ℝ} (bp:0<b) (ap:0<α):
 ∀ᶠ n:ℕ in atTop,exp (∑s∈lower n t,exp (-(b*reference t α s)))<2 := by
 have l := ((poly_exp t (mul_pos bp ap)).const_mul (t:ℝ)).rexp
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
 exact mul_le_mul_of_nonneg_right (by exact_mod_cast lower_count hn) (exp_pos _).le
def Closed (A:Family n t) (α L C₀:ℝ) :=
 Closure A (lower n t) (starRows A) (reference t α) L C₀
def StarBound (A:Family n t) (α:ℝ) :=
 ∀i∈lower n t,((starRows A i).card:ℝ)≤2*reference t α i
end
end Designs.Fourier
end
end
section
section
namespace Designs.Poisson
open Finset Real Filter Topology Draw
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} [DecidableEq β] {A B:Finset β} {i:β}
 {f g:Finset β→Prop} {x u p R:ℝ} {m:ℕ}
def tick (x:ℝ) := 1-exp (-x)
theorem tick_pos (h:0≤x):0≤tick x := sub_nonneg.mpr
 (exp_le_one_iff.mpr (by linarith))
theorem tick_le (x:ℝ):tick x≤1 := sub_le_self _ (exp_pos _).le
theorem tick_small (x:ℝ):tick x≤x := by unfold tick;linarith [add_one_le_exp (-x)]
theorem tick_large (h:0≤x) (s:x≤1):x/2≤tick x := by
 have pos := exp_pos x
 rw [tick,exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ pos]
 nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp x) (show 0≤1-x/2 by linarith)]
end
end Designs.Poisson
end
end
section
section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
def meet (T D:Finset α) := ∃x∈T,x∈D
def allHit (V:ι→Finset α) (I:Finset ι) (D:Finset α) :=
 ∀i∈I,meet (V i) D
theorem meet_insert {x:α} {T:Finset α} (h:x∉T) (D:Finset α):
 meet T (insert x D)↔meet T D := by
 unfold meet
 simp only [mem_insert]
 exact ⟨fun ⟨y,a,b⟩=>⟨y,a,b.resolve_left (fun eq=>h (eq▸a))⟩,
  fun ⟨y,a,b⟩=>⟨y,a,.inr b⟩⟩
theorem hit_mono (V:ι→Finset α) (I:Finset ι):Monotone (allHit V I) := by
 intro S T sub m i h
 obtain ⟨x,a,b⟩ := m i h
 exact ⟨x,a,sub b⟩
theorem hit_insert (V:ι→Finset α) (I:Finset ι) (i:ι):
 allHit V (insert i I)=fun D=>meet (V i) D∧allHit V I D := by
 funext D;simp [allHit]
theorem meet_chance {T:Finset α} (p:ℝ) (sub:T⊆A):
 pr A p (meet T)=1-(1-p)^T.card := by
 have eq:(fun D=>¬meet T D)=fun D:Finset α=>(D.filter (· ∈T)).card=0 := by
  funext D
  rw [card_eq_zero,filter_eq_empty_iff]
  exact propext ⟨fun h x m n=>h ⟨x,n,m⟩,fun h ⟨x,m,n⟩=>h n m⟩
 have t := pr_compl A p (meet T)
 rw [eq,pr_none,show A.filter (· ∈T)=T from by ext;simp;grind] at t
 linarith
theorem meet_rate {T:Finset α} {x:ℝ} (sub:T⊆A) (eq:T.card*p=x):
 pr A (Poisson.tick p) (meet T)=Poisson.tick x := by
 rw [meet_chance _ sub,Poisson.tick,sub_sub_cancel,←Real.exp_nat_mul,
  mul_neg,eq,Poisson.tick]
theorem meet_le {T:Finset α} (hp:0≤p) (hp':p≤1) (sub:T⊆A):
 pr A p (meet T)≤p*T.card := by
 refine (pr_union_le hp hp' T (fun i D=>i∈D) (fun _ _ h=>h)).trans_eq ?_
 rw [sum_congr rfl (fun i h=>Round.present p (sub h)),sum_const,nsmul_eq_mul,mul_comm]
theorem hit_low (hp:0≤p) (hp':p≤1) (sp:0≤ s)
 (site:∀i∈I,s≤pr A p (meet (V i))):s^I.card≤pr A p (allHit V I) := by
 induction I using Finset.induction_on with
 | empty=>simp [show allHit V ∅ =fun _=>True by funext D;simp [allHit]]
 | @insert i I no ih=>
   rw [hit_insert,card_insert_of_notMem no,pow_succ']
   have mono:Monotone (meet (V i)) := fun _ _ sub ⟨x,m,b⟩=>⟨x,m,sub b⟩
   exact (mul_le_mul (site i (mem_insert_self _ _))
    (ih (fun j h=>site j (mem_insert_of_mem h))) (pow_nonneg sp _) (pr_nonneg hp hp' _ _)).trans
      (pr_harris hp hp' A mono (hit_mono V I))
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {i:ι} {T:Finset α}
theorem meet_product (dis:Disjoint T (I.biUnion V)):
 pr A p (fun D=>meet T D∧allHit V I D)=pr A p (meet T)*pr A p (allHit V I) := by
 apply pr_independent
 intro x _
 by_cases b:x∈T
 ·right
  intro D
  have h (j) (m:j∈I):x∉V j := fun u=>
   disjoint_left.mp dis b (mem_biUnion.mpr ⟨j,m,u⟩)
  exact ⟨fun f j m=>(meet_insert (h j m) D).mp (f j m),
   fun f j m=>(meet_insert (h j m) D).mpr (f j m)⟩
 exact Or.inl (meet_insert b)
theorem hit_step (hp:0≤p) (hp':p≤1) (sub:V i⊆A)
 (few:∀j∈I,p*((V i∩V j).card:ℝ)≤δ):
 pr A p (allHit V (insert i I))≤
  pr A p (meet (V i))*pr A p (allHit V I)+I.card*δ := by
 let T := V i \ I.biUnion V
 rw [pr_split A p _ (meet T)]
 apply add_le_add
 ·apply le_trans _ (mul_le_mul_of_nonneg_right
   (show pr A p (meet T)≤pr A p (meet (V i)) from
     pr_mono hp hp' (fun _ _ ⟨x,u,v⟩=>⟨x,(mem_sdiff.mp u).1,v⟩)) (pr_nonneg hp hp' _ _))
  rw [←meet_product sdiff_disjoint,hit_insert]
  exact pr_mono hp hp' fun _ _ h=>⟨h.2,h.1.2⟩
 apply le_trans (pr_union_le hp hp' I (fun j=>meet (V i∩V j)) ?_)
 ·refine (sum_le_sum fun j m=>(meet_le hp hp' (inter_subset_left.trans sub)).trans
   (few j m)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
 intro D _ h
 obtain ⟨x,a,b⟩ := h.1 i (mem_insert_self _ _)
 have s:x∈I.biUnion V := by_contra fun u=>h.2 ⟨x,mem_sdiff.mpr ⟨a,u⟩,b⟩
 obtain ⟨j,m,l⟩ := mem_biUnion.mp s
 exact ⟨j,m,x,mem_inter.mpr ⟨a,l⟩,b⟩
theorem hit_high (hp:0≤p) (hp':p≤1) (sp:0≤ s) (ss:s≤1) (dp:0≤δ)
 (sub:∀i∈I,V i⊆A) (site:∀i∈I,pr A p (meet (V i))≤ s)
 (few:∀i∈I,∀j∈I,i≠j→p*((V i∩V j).card:ℝ)≤δ):
 pr A p (allHit V I)≤ s^I.card+I.card^2*δ := by
 induction I using Finset.induction_on with
 | empty=>simp [show allHit V ∅ =fun _=>True by funext D;simp [allHit]]
 | @insert i I no ih=>
   have m := mem_insert_self i I
   have b := ih (fun j h=>sub j (mem_insert_of_mem h))
    (fun j h=>site j (mem_insert_of_mem h))
    (fun j h k v=>few j (mem_insert_of_mem h) k (mem_insert_of_mem v))
   apply le_trans (hit_step hp hp' (sub i m)
    (fun j h=>few i m j (mem_insert_of_mem h) (fun e=>no (e▸h))))
   apply le_trans (add_le_add_left (mul_le_mul (site _ m) b
    (pr_nonneg hp hp' _ _) sp) _)
   rw [card_insert_of_notMem no,pow_succ' s,Nat.cast_add,Nat.cast_one]
   have z := mul_le_of_le_one_left (show 0≤(I.card:ℝ)^2*δ by positivity) ss
   nlinarith only [z,dp,mul_nonneg (Nat.cast_nonneg (I.card):(0:ℝ)≤_) dp]
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {u:ℝ}
theorem deviation (hp:0≤p) (hp':p≤1) (up:0<u) (cp:0≤C)
 (one:C*u≤1) (budget:2*C^2*u≤δ)
 (ne:I.Nonempty) (use:Uses I V P)
 (small:∀i∈I,p*((V i).card:ℝ)≤C)
 (rare:∀x∈A,n*((hits I V x).card:ℝ)≤C*I.card)
 (low:∀i∈I,s≤pr A p (P i))
 (high:∀i∈I,pr A p (P i)≤ s+δ):
 pr A p (fun X=>¬((s-δ)*I.card≤count I P X∧
  count I P X≤(s+2*δ)*I.card))≤2*exp (-(u*δ/2*n)) := by
 let R := fun i X=>¬P i X
 have uses:Uses I V R := fun i m x h X=>not_congr (use i m x h X)
 have lo (i) (h:i∈I):1-(s+δ)≤pr A p (R i) := by
  unfold R
  rw [pr_compl]
  exact sub_le_sub_left (high i h) _
 let Z := fun X=>count I P X<(s-δ)*I.card
 let Y := fun X=>count I R X<(1-(s+δ)-δ)*I.card
 have cover (X) (bad:¬((s-δ)*I.card≤count I P X∧count I P X≤(s+2*δ)*I.card))
  (out:¬Z X):Y X := by
  have eq:count I P X+count I R X=I.card := by
   rw [count,count,←sum_add_distrib]
   have b (i) (_:i∈I):bit (P i X)+bit (R i X)=1 := by
    by_cases h:P i X<;>simp [bit,R,h]
   rw [sum_congr rfl b,sum_const,nsmul_eq_mul,mul_one]
  have h := lt_of_not_ge fun e=>bad ⟨le_of_not_gt out,e⟩
  unfold Y
  linarith
 rw [pr_split A p _ Z,two_mul (exp _)]
 apply add_le_add
 ·apply le_trans _ (sparse_tail hp hp' up cp one budget ne use small rare low)
  exact pr_mono hp hp' fun _ _ h=>h.2
 apply le_trans _ (sparse_tail hp hp' up cp one budget ne uses small rare lo)
 exact pr_mono hp hp' fun X _ h=>cover X h.1 h.2
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {t h b:ℕ} {H:α→Finset (Fin n)} {G:Family n t}
 {U Y:Finset (Fin n)} {S:Finset (Finset (Fin n))} {x:Fin n} {u ρ:ℝ}
def sites (A:Finset α) (H:α→Finset (Fin n)) (Y:Finset (Fin n)) :=
 A.filter fun i=>Y⊆H i
def sample (t:ℕ) (H:α→Finset (Fin n)) (X:Finset α) :=
 univ.filter fun e:Face n t=>∃i∈X,e.val⊆H i
def valid (t:ℕ) (U:Finset (Fin n)) (S:Finset (Finset (Fin n))) :=
 ∀Y∈S,Y⊆U∧Y.card+1=t
def fresh (U:Finset (Fin n)) := (univ:Finset (Fin n)) \ U
def extensions (G:Family n t) (U:Finset (Fin n)) (S:Finset (Finset (Fin n))) :=
 (fresh U).filter fun x=>∀Y∈S,insert x Y∈G.image Subtype.val
def rates (A:Finset α) (H:α→Finset (Fin n)) (x:Fin n) (Y:Finset (Fin n)) :=
 sites A H (insert x Y)
structure Regular (A:Finset α) (H:α→Finset (Fin n)) (t h:ℕ)
 (p s ρ:ℝ):Prop where
 bound:∀i∈A,(H i).card≤h
 prob:∀Y,Y.card=t→pr A p (meet (sites A H Y))=s
 mean:∀Y,Y.card=t→p*((sites A H Y).card:ℝ)≤1
 shared:∀Y Z,Y.card=t→Z.card=t→Y≠Z→
  p*((sites A H Y∩sites A H Z).card:ℝ)≤ρ
theorem valid.size (v:valid t U S) (m:x∈fresh U) (i:Y∈S):
 (insert x Y).card=t := by
 obtain ⟨s,e⟩ := v Y i
 rw [card_insert_of_notMem (fun a=>(mem_sdiff.mp m).2 (s a)),e]
theorem valid.distinct (v:valid t U S) (m:x∈fresh U)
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
 count (fresh U) (fun x=>allHit (rates A H x) S) X=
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
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {t h b:ℕ} {H:α→Finset (Fin n)} {G:Family n t}
 {U Y:Finset (Fin n)} {S:Finset (Finset (Fin n))} {x:Fin n} {u ρ:ℝ}
def reads (A:Finset α) (H:α→Finset (Fin n))
    (S:Finset (Finset (Fin n))) (x:Fin n) := S.biUnion (rates A H x)
theorem uses_reads (A:Finset α) (H:α→Finset (Fin n))
 (U:Finset (Fin n)) (S:Finset (Finset (Fin n))):
 Uses (fresh U) (reads A H S) (fun x=>allHit (rates A H x) S) := by
 intro x _ i hi X
 have no (Y) (m:Y∈S):i∉rates A H x Y :=
  fun b=>hi (mem_biUnion.mpr ⟨Y,m,b⟩)
 exact ⟨fun f Y m=>(meet_insert (no Y m) X).mp (f Y m),
  fun f Y m=>(meet_insert (no Y m) X).mpr (f Y m)⟩
theorem Regular.reads_small (reg:Regular A H t h p s ρ)
 (hp:0≤p) (v:valid t U S) (m:x∈fresh U):
 p*((reads A H S x).card:ℝ)≤S.card := by
 apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le) hp)
 rw [Nat.cast_sum,mul_sum]
 apply (sum_le_sum fun i j=>reg.mean _ (v.size m j)).trans_eq
 rw [sum_const,nsmul_eq_mul,mul_one]
theorem Regular.reads_rare (reg:Regular A H t h p s ρ)
 (S:Finset (Finset (Fin n))) (hn:2*U.card≤n)
 (c:2*(h:ℝ)≤C) (i:α) (j:i∈A):
 n*((hits (fresh U) (reads A H S) i).card:ℝ)≤C*(fresh U).card := by
 have sub:hits (fresh U) (reads A H S) i⊆H i := by
  intro x m
  obtain ⟨Y,_,b⟩ := mem_biUnion.mp (mem_filter.mp m).2
  exact (insert_subset_iff.mp (mem_filter.mp b).2).1
 have size:n≤2*(fresh U).card := by
  rw [fresh,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega
 apply le_trans _ (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg _))
 exact_mod_cast (Nat.mul_le_mul size ((card_le_card sub).trans (reg.bound i j))).trans_eq
  (show 2*(fresh U).card*h=2*h*(fresh U).card by ring)
def Accurate (G:Family n t) (U:Finset (Fin n))
    (S:Finset (Finset (Fin n))) (s δ:ℝ) :=
 (s^S.card-δ)*(fresh U).card≤(extensions G U S).card∧
 ((extensions G U S).card:ℝ)≤(s^S.card+2*δ)*(fresh U).card
theorem Regular.accurate (reg:Regular A H t h p s ρ) (hp:0≤p) (hp':p≤1)
 (sp:0≤ s) (ss:s≤1) (rp:0≤ρ) (v:valid t U S)
 (hn:2*U.card<n) (pair:(S.card:ℝ)^2*ρ≤δ)
 (up:0<u) (cp:0≤C) (one:C*u≤1) (budget:2*C^2*u≤δ)
 (b:S.card≤C) (c:2*(h:ℝ)≤C):
 pr A p (fun X=>¬Accurate (sample t H X) U S s δ)≤2*exp (-(u*δ/2*n)) := by
 have ne:(fresh U).Nonempty := by
  rw [←card_pos,fresh,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega
 have val (x) (m:x∈fresh U) (Y) (j:Y∈S):
  pr A p (meet (rates A H x Y))=s := reg.prob _ (v.size m j)
 apply le_trans _ (deviation (s := s^S.card) hp hp' up cp one budget ne (uses_reads A H U S)
  (fun _ m=>(reg.reads_small hp v m).trans b) (reg.reads_rare S hn.le c)
  (fun x m=>hit_low hp hp' sp (fun Y j=>(val x m Y j).ge)) ?_)
 ·apply pr_mono hp hp'
  intro X hx
  rw [v.count hx]
  exact id
 intro x m
 apply le_trans _ (add_le_add_right pair _)
 exact hit_high hp hp' sp ss rp (fun _ _=>filter_subset _ _)
  (fun Y j=>(val x m Y j).le)
  (fun Y i Z j neq=>reg.shared _ _ (v.size m i) (v.size m j) (v.distinct m i j neq))
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {t h b:ℕ} {H:α→Finset (Fin n)} {G:Family n t}
 {U Y:Finset (Fin n)} {S:Finset (Finset (Fin n))} {x:Fin n} {u ρ:ℝ}
def Uniform (G:Family n t) (b:ℕ) (s δ:ℝ) :=
 ∀U:Finset (Fin n),U.card≤b→
  ∀S,valid t U S→Accurate G U S s δ
def complexity (b h:ℕ):ℝ := 2^b+2*h
theorem complexity_pos (b h:ℕ):0<complexity b h := by
 unfold complexity
 positivity
def error (b n:ℕ) (a:ℝ) :=
 ((b:ℝ)+1)*2^(2^b:ℕ)*2*((n:ℝ)^(b+1)*exp (-(a*n)))
theorem regular_all (reg:Regular A H t h p s ρ) (hp:0≤p) (hp':p≤1)
 (sp:0≤ s) (ss:s≤1) (rp:0≤ρ)
 (hn:2*b<n) (pair:((2:ℝ)^b)^2*ρ≤δ)
 (up:0<u) (one:complexity b h*u≤1) (budget:2*complexity b h^2*u≤δ):
 pr A p (fun X=>¬Uniform (sample t H X) b s δ)≤error b n (u*δ/2) := by
 let test (U:Finset (Fin n)) := U.powerset.powerset.filter (valid t U)
 let fail (U:Finset (Fin n)) (X:Finset α) :=
  ∃S∈test U,¬Accurate (sample t H X) U S s δ
 have site (U:Finset (Fin n)) (m:U∈Fourier.lower n (b+1)):
  pr A p (fail U)≤2^(2^b:ℕ)*(2*exp (-(u*δ/2*n))) := by
  have low:U.card≤b := Nat.le_of_lt_succ (mem_filter.mp m).2
  have small:(test U).card≤2^(2^b:ℕ) := by
   apply (card_filter_le _ _).trans
   rw [card_powerset,card_powerset]
   exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) low)
  have per (S) (hS:S∈test U):
   pr A p (fun X=>¬Accurate (sample t H X) U S s δ)≤2*exp (-(u*δ/2*n)) := by
   have v := (mem_filter.mp hS).2
   have k:(S.card:ℝ)≤2^b := by
    exact_mod_cast v.card.trans (Nat.pow_le_pow_right (by decide) low)
   apply reg.accurate hp hp' sp ss rp v (by omega) _ up (complexity_pos b h).le one budget
   ·unfold complexity;linarith [Nat.cast_nonneg (α := ℝ) h]
   ·unfold complexity;linarith [show (0:ℝ)≤2^b by positivity]
   exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) k 2) rp) pair
  apply le_trans (pr_union_le hp hp' (test U)
   (fun S X=>¬Accurate (sample t H X) U S s δ) (fun _ _ h=>h))
  apply le_trans (sum_le_sum per)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) (by positivity)
 apply le_trans (pr_union_le hp hp' (Fourier.lower n (b+1)) fail ?_)
 ·apply le_trans (sum_le_sum site)
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
   (Nat.cast_le.mpr (Fourier.lower_count (by omega:1≤n))) (by positivity))
  unfold error
  push_cast
  exact le_of_eq (by ring)
 intro X _ bad
 unfold Uniform at bad
 push Not at bad
 obtain ⟨U,k,S,v,z⟩ := bad
 have sub:S⊆U.powerset := fun i m=>mem_powerset.mpr (v i m).1
 exact ⟨U,mem_filter.mpr ⟨mem_univ _,by omega⟩,S,
  mem_filter.mpr ⟨mem_powerset.mpr sub,v⟩,z⟩
theorem uniform_high (b h:ℕ) {ε:ℝ} (ep:0<ε) (dp:0<δ):
 ∀ᶠ n:ℕ in atTop,∀{α:Type} {A:Finset α} {H:α→Finset (Fin n)}
  {t:ℕ} {p s ρ:ℝ},Regular A H t h p s ρ→0≤p→p≤1→0≤ s→s≤1→
  0≤ρ→((2:ℝ)^b)^2*ρ≤δ→
  pr A p (fun X=>¬Uniform (sample t H X) b s δ)≤ε := by
 obtain ⟨u,up,one,budget⟩ := constants (complexity_pos b h) dp
 have l := (Fourier.poly_exp (b+1) (show 0<u*δ/2 by positivity)).const_mul
  (((b:ℝ)+1)*2^(2^b:ℕ)*2)
 rw [mul_zero] at l
 filter_upwards [eventually_gt_atTop (2*b),l.eventually (gt_mem_nhds ep)] with n hn bound
 intro α A H t p s ρ reg hp hp' sp ss rp pair
 exact (regular_all reg hp hp' sp ss rp hn pair up one budget).trans (le_of_lt bound)
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
def req (P:Finset (Finset ι)) (V U:Finset ι) :=
 P.filter fun E=>E⊆V∧¬E⊆U
def link (P:Finset (Finset ι)) (V:Finset ι) (x:ι) :=
 (req P (insert x V) V).image fun E=>E.erase x
def rowsAt (P:Finset (Finset ι)) (V:Finset ι) (x:ι) (f:ι→Fin n) :=
 (link P V x).image fun E=>E.image f
def Fits (G:Family n t) (P:Finset (Finset ι)) (V U:Finset ι) (z f:ι→Fin n) :=
 Set.InjOn f ↑V∧(∀i,i∈U∨i∉V→f i=z i)∧
 ∀E∈req P V U,E.image f∈G.image Subtype.val
def placements [Fintype ι] (G:Family n t) (P:Finset (Finset ι)) (V U:Finset ι)
    (z:ι→Fin n) := univ.filter (Fits G P V U z)
@[simp] theorem mem_placements [Fintype ι]:
 f∈placements G P V U z↔Fits G P V U z f :=
  mem_filter.trans (and_iff_right (mem_univ _))
theorem req_insert (sub:U⊆V) (x:ι):
 req P (insert x V) U=req P V U∪req P (insert x V) V := by
 ext E
 simp only [req,mem_filter,mem_union]
 by_cases v:E⊆V
 ·simp [v,v.trans (subset_insert x V)]
 simp [v,show ¬E⊆U from fun h=>v (h.trans sub)]
theorem new_row (m:E∈req P (insert x V) V):x∈E∧E.erase x⊆V := by
 obtain ⟨_,i,o⟩ := mem_filter.mp m
 refine ⟨?_,fun j a=>(mem_insert.mp (i (mem_erase.mp a).2)).resolve_left
  (mem_erase.mp a).1⟩
 by_contra b
 exact o fun j h=>(mem_insert.mp (i h)).resolve_left (fun eq=>b (eq▸h))
theorem link_sub (m:E∈link P V x):E⊆V := by
 obtain ⟨F,i,rfl⟩ := mem_image.mp m
 exact (new_row i).2
theorem step_count (sub:U⊆V) (x:ι):
 (req P (insert x V) U).card=(req P V U).card+(link P V x).card := by
 have h:Disjoint (req P V U) (req P (insert x V) V) :=
  disjoint_left.mpr fun _ u v=>(mem_filter.mp v).2.2 (mem_filter.mp u).2.1
 rw [req_insert sub,card_union_of_disjoint h,link,card_image_of_injOn]
 intro E he F hf e
 simpa [insert_erase (new_row he).1,insert_erase (new_row hf).1] using
  congrArg (insert x) e
theorem rowsAt_card (hf:Set.InjOn f ↑V):
 (rowsAt P V x f).card=(link P V x).card := by
 apply card_image_of_injOn
 intro E he F hf' e
 exact (image_eq_image_iff_of_injOn hf (link_sub he) (link_sub hf')).mp e
theorem valid_at (size:∀F∈P,F.card=t) (hf:Set.InjOn f ↑V):
 valid t (V.image f) (rowsAt P V x f) := by
 intro Y m
 obtain ⟨E,i,rfl⟩ := mem_image.mp m
 have l := link_sub i
 refine ⟨image_mono f l,?_⟩
 rw [card_image_of_injOn (hf.mono (coe_subset.mpr l))]
 obtain ⟨F,j,rfl⟩ := mem_image.mp i
 rw [card_erase_add_one (new_row j).1,size F (mem_filter.mp j).1]
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
theorem place_step {g:ι→Fin n} (hx:x∉V) (sub:U⊆V)
 (eq:∀i,i≠x→f i=g i) (gz:g x=z x):
 Fits G P (insert x V) U z f↔
  Fits G P V U z g∧f x∈extensions G (V.image g) (rowsAt P V x g) := by
 have a:Set.EqOn f g ↑V := fun i hi=>eq i (fun e=>hx (e▸hi))
 have b:V.image f=V.image g := image_congr a
 have inj:Set.InjOn f ↑(insert x V)↔Set.InjOn g ↑V∧f x∈fresh (V.image g) := by
  rw [coe_insert,Set.injOn_insert (show x∉(↑V:Set ι) from hx)]
  have e:f x∈f '' ↑V↔f x∈V.image g := by rw [←b,←mem_coe,coe_image]
  rw [e]
  exact and_congr ⟨fun i=>i.congr a,fun i=>i.congr a.symm⟩
   ⟨fun h=>mem_sdiff.mpr ⟨mem_univ _,h⟩,fun h=>(mem_sdiff.mp h).2⟩
 have step (F) (m:F∈req P (insert x V) V):
  F.image f=insert (f x) ((F.erase x).image g) := by
  rw [←image_congr (f := f) (g := g)
   (show ∀i∈F.erase x,f i=g i from fun i h=>eq i (mem_erase.mp h).1)]
  rw [←image_insert,insert_erase (new_row m).1]
 unfold Fits extensions
 rw [inj,req_insert sub,mem_filter]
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
theorem placements_step (hx:x∉V) (sub:U⊆V):
 (placements G P (insert x V) U z).card=
   ∑f∈placements G P V U z,(extensions G (V.image f) (rowsAt P V x f)).card := by
 rw [←card_sigma]
 apply card_bij' (fun f _=>⟨Function.update f x (z x),f x⟩)
  (fun a _=>Function.update a.1 x a.2)
 ·intro f _
  simp
 ·rintro ⟨f,y⟩ m
  have hz := (mem_placements.mp (mem_sigma.mp m).1).2.1 x (Or.inr hx)
  simp [←hz]
 ·intro f m
  rw [mem_sigma,mem_placements]
  exact (place_step (g := Function.update f x (z x)) hx sub (fun i h=>(Function.update_of_ne h _ _).symm)
   (Function.update_self _ _ _)).mp (mem_placements.mp m)
 rintro ⟨f,y⟩ m
 obtain ⟨h,h'⟩ := mem_sigma.mp m
 rw [mem_placements] at h ⊢
 rw [place_step hx sub (g := f) (fun i a=>Function.update_of_ne a _ _)
  (h.2.1 x (Or.inr hx)),Function.update_self]
 exact ⟨h,h'⟩
theorem placements_root (hz:Set.InjOn z ↑U):
 placements G P U U z={z} := by
 ext f
 rw [mem_placements,mem_singleton]
 constructor
 ·intro h
  exact funext fun i=>h.2.1 i (em _)
 rintro rfl
 exact ⟨hz,fun _ _=>rfl,fun _ m=>
  ((mem_filter.mp m).2.2 (mem_filter.mp m).2.1).elim⟩
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
def OneStep (G:Family n t) (b:ℕ) (a ε:ℝ):Prop :=
 ∀V:Finset (Fin n),V.card≤b→∀S,valid t V S→
  (1-ε)*a^S.card*n≤(extensions G V S).card∧
  ((extensions G V S).card:ℝ)≤(1+ε)*a^S.card*n
theorem relative_counts (ap:0<a) (al:a≤1) (ep:0<ε) (b t:ℕ):
 ∃δ:ℝ,0<δ∧ ∀ᶠ n:ℕ in atTop,∀G:Family n t,
  Uniform G b a δ→OneStep G b a ε := by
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
 have size:((fresh V).card:ℝ)+V.card=n := by
  rw [←Nat.cast_add,fresh,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
 have le:((fresh V).card:ℝ)≤n := by linarith [Nat.cast_nonneg (α := ℝ) V.card]
 have unit:a^S.card≤1 := pow_le_one₀ ap.le al
 constructor
 ·apply le_trans _ l
  calc
   _=a^S.card*(fresh V).card+a^S.card*V.card-ε*a^S.card*n := by
    rw [←mul_add,size];ring
   _≤a^S.card*(fresh V).card+δ*n-2*δ*n := by
    apply sub_le_sub (add_le_add le_rfl ?_) (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _))
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) unit).trans v
   _≤_ := by linarith only [mul_le_mul_of_nonneg_left le dp.le]
 apply u.trans
 exact mul_le_mul (by linarith only [small]) le (Nat.cast_nonneg _) (by positivity)
theorem OneStep.at_vertex (h:OneStep G b a ε) (size:∀F∈P,F.card=t)
 (bv:V.card≤b) (hf:Set.InjOn f ↑V) (x:ι):
 (1-ε)*a^(link P V x).card*n≤(extensions G (V.image f) (rowsAt P V x f)).card∧
 ((extensions G (V.image f) (rowsAt P V x f)).card:ℝ)≤(1+ε)*a^(link P V x).card*n := by
 simpa only [rowsAt_card hf] using
  h _ (card_image_le.trans bv) _ (valid_at (x := x) size hf)
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
def prediction (n:ℕ) (P:Finset (Finset ι)) (V U:Finset ι) (a r:ℝ) :=
 (r*n)^(V.card-U.card)*a^(req P V U).card
theorem prediction_step (sub:U⊆V) (hx:x∉V) (r:ℝ):
 prediction n P (insert x V) U a r=
  prediction n P V U a r*(r*a^(link P V x).card*n) := by
 have le := card_le_card sub
 rw [prediction,prediction,card_insert_of_notMem hx,step_count sub,
  show V.card+1-U.card=V.card-U.card+1 by omega,pow_succ,pow_add]
 ring
variable [Fintype ι]
theorem count_step (h:OneStep G b a ε) (size:∀E∈P,E.card=t)
 (bv:V.card≤b) (sub:U⊆V) (hx:x∉V) (z:ι→Fin n):
 (placements G P V U z).card*((1-ε)*a^(link P V x).card*n)≤
   (placements G P (insert x V) U z).card∧
 ((placements G P (insert x V) U z).card:ℝ)≤
   (placements G P V U z).card*((1+ε)*a^(link P V x).card*n) := by
 rw [placements_step hx sub,Nat.cast_sum]
 have c (f) (m:f∈placements G P V U z) :=
  h.at_vertex size bv (mem_placements.mp m).1 x
 constructor
 ·simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (fun f m=>(c f m).1)
 simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (fun f m=>(c f m).2)
theorem count_patterns (h:OneStep G b a ε) (ap:0<a) (ep:0<ε) (el:ε≤1)
 (size:∀E∈P,E.card=t) (hz:Set.InjOn z ↑U) (sub:U⊆V) (bv:V.card≤b):
 prediction n P V U a (1-ε)≤(placements G P V U z).card∧
 ((placements G P V U z).card:ℝ)≤prediction n P V U a (1+ε) := by
 induction V using Finset.strongInductionOn with
 | _ V ih=>
   by_cases eq:U=V
   ·subst V
    have e:req P U U= ∅ := by ext j;simp [req]
    simp [prediction,e,placements_root hz]
   obtain ⟨x,m,no⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
   have inc := subset_erase.mpr ⟨sub,no⟩
   have bound := (card_le_card (erase_subset x V)).trans bv
   obtain ⟨l,u⟩ := ih _ (erase_ssubset m) inc bound
   have out := notMem_erase x V
   obtain ⟨l',u'⟩ := count_step h size bound inc out z
   have sign:0≤1-ε := sub_nonneg.mpr el
   have c := And.intro ((mul_le_mul_of_nonneg_right l
    (by positivity:0≤(1-ε)*a^(link P (V.erase x) x).card*n)).trans l')
    (u'.trans (mul_le_mul_of_nonneg_right u (by positivity)))
   rwa [←prediction_step inc out,←prediction_step inc out,insert_erase m] at c
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
def expected (n:ℕ) (P:Finset (Finset ι)) (V U:Finset ι) (a:ℝ) :=
 a^(req P V U).card*(n:ℝ)^(V.card-U.card)
def Counts (G:Family n t) (b:ℕ) (a δ:ℝ):Prop :=
 ∀{ι:Type} [DecidableEq ι] [Fintype ι] {P:Finset (Finset ι)}
  {U V:Finset ι} {z:ι→Fin n},
  (∀E∈P,E.card=t)→Set.InjOn z ↑U→U⊆V→V.card≤b→
  (1-δ)*expected n P V U a≤(placements G P V U z).card∧
  ((placements G P V U z).card:ℝ)≤(1+δ)*expected n P V U a
theorem small_power (b:ℕ) (dp:0<δ):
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
theorem all_patterns (b t:ℕ) (ap:0<a) (al:a≤1) (dp:0<δ):
 ∃η:ℝ,0<η∧ ∀ᶠ n:ℕ in atTop,∀G:Family n t,
  Uniform G b a η→ Counts G b a δ := by
 obtain ⟨ε,ep,el,lo,hi⟩ := small_power b dp
 obtain ⟨η,hη,one⟩ := relative_counts ap al ep b t
 refine ⟨η,hη,?_⟩
 filter_upwards [one] with n reg
 intro G h ι _ _ P U V z size roots sub bv
 obtain ⟨l,u⟩ := count_patterns (reg G h) ap ep el size roots sub bv
 have lim := (Nat.sub_le V.card U.card).trans bv
 have eq (r:ℝ):prediction n P V U a r=r^(V.card-U.card)*expected n P V U a := by
  rw [prediction,expected,mul_pow];ring
 rw [eq] at l u
 have p:0≤expected n P V U a := by unfold expected;positivity
 constructor
 ·exact le_trans (mul_le_mul_of_nonneg_right
   (lo.trans (pow_le_pow_of_le_one (sub_nonneg.mpr el) (by linarith) lim)) p) l
 exact u.trans (mul_le_mul_of_nonneg_right
  ((pow_le_pow_right₀ (by linarith:1≤1+ε) lim).trans hi) p)
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
variable [Fintype ι] {Y:Finset (Fin n)}
def readings (V:Finset ι) (Y:Finset (Fin n)) (z:ι→Fin n) :=
 univ.filter fun f:ι→Fin n=>V.image f=Y∧∀i∉V,f i=z i
theorem readings_card (eq:V.card=Y.card) (z:ι→Fin n):
 (readings V Y z).card=V.card.factorial := by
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
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
variable {Y W:Finset (Fin n)}
def completions (G:Family n t) (k:ℕ) (Y:Finset (Fin n)) :=
 univ.filter fun W:Finset (Fin n)=>
  W.card=k∧Y⊆W∧∀e:Face n t,e.val⊆W→¬e.val⊆Y→e∈G
@[simp] theorem mem_completions:
 W∈completions G k Y↔W.card=k∧Y⊆W∧
  ∀e:Face n t,e.val⊆W→¬e.val⊆Y→e∈G :=
  mem_filter.trans (and_iff_right (mem_univ _))
omit [DecidableEq ι] in
theorem lift_row (h:Set.InjOn f ↑V) {e:Face n t} (m:e.val⊆V.image f):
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
theorem fits_clique (sub:U⊆V) (m:Fits G (V.powersetCard t) V U z f):
 V.image f∈completions G V.card (U.image z) := by
 have r:U.image z=U.image f := image_congr fun i h=>(m.2.1 i (Or.inl h)).symm
 rw [mem_completions,r]
 refine ⟨card_image_of_injOn m.1,image_mono f sub,?_⟩
 intro e i o
 obtain ⟨E,p,q⟩ := lift_row m.1 i
 have a:E∈req (V.powersetCard t) V U :=
  mem_filter.mpr ⟨p,(mem_powersetCard.mp p).1,fun d=>o (q▸image_mono f d)⟩
 obtain ⟨u,g,b⟩ := mem_image.mp (m.2.2 E a)
 exact (show u=e from Subtype.ext (b.trans q))▸g
theorem clique_fits (sub:U⊆V) (r:∀i,i∈U∨i∉V→f i=z i)
 (m:V.image f∈completions G V.card (U.image z)):
 Fits G (V.powersetCard t) V U z f := by
 obtain ⟨eq,_,a⟩ := mem_completions.mp m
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
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
variable [Fintype ι] {W:Finset (Fin n)}
theorem clique_fibre (sub:U⊆V) (m:W∈completions G V.card (U.image z)):
 ((placements G (V.powersetCard t) V U z).filter fun f=>V.image f=W)=
   readings (V \ U) (W \ U.image z) z := by
 ext f
 simp only [readings,mem_filter,mem_univ,true_and,mem_placements]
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
   _=W := by rw [image_union,a,y,sdiff_union_of_subset (mem_completions.mp m).2.1]
 exact ⟨clique_fits sub fix (d.symm▸m),d⟩
theorem clique_labels (hz:Set.InjOn z ↑U) (sub:U⊆V):
 (placements G (V.powersetCard t) V U z).card=
   (completions G V.card (U.image z)).card*(V.card-U.card).factorial := by
 have fits (f) (m:f∈placements G (V.powersetCard t) V U z) :=
  fits_clique sub (mem_placements.mp m)
 rw [card_eq_sum_card_fiberwise (f := fun f=>V.image f) fits]
 have c (W) (m:W∈completions G V.card (U.image z)):
  ((placements G (V.powersetCard t) V U z).filter fun f=>V.image f=W).card=
    (V.card-U.card).factorial := by
  obtain ⟨eq,i,_⟩ := mem_completions.mp m
  have e:(V \ U).card=(W \ U.image z).card := by
   rw [card_sdiff_of_subset sub,card_sdiff_of_subset i,eq,card_image_of_injOn hz]
  rw [clique_fibre sub m,readings_card e,card_sdiff_of_subset sub]
 rw [sum_congr rfl c,sum_const,Nat.nsmul_eq_mul]
omit [Fintype ι] in
theorem clique_requirements (sub:U⊆V) (t:ℕ):
 (req (V.powersetCard t) V U).card=V.card.choose t-U.card.choose t := by
 have q:req (V.powersetCard t) V U=V.powersetCard t \ U.powersetCard t := by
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
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {t h b:ℕ} {H:α→Finset (Fin n)} {G:Family n t}
 {U Y:Finset (Fin n)} {S:Finset (Finset (Fin n))} {x:Fin n} {u ρ:ℝ}
variable {w:ℕ} {D:Finset (Fin w)} {Z:Finset (Fin n)}
def points (D:Finset (Fin w)) (f:Fin w ↪ Fin n) := D.map f
def containing (D:Finset (Fin w)) (Y:Finset (Fin n)) :=
 sites univ (points D) Y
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
theorem containing_congr (D:Finset (Fin w)) (eq:Y.card=Z.card):
 (containing D Y).card=(containing D Z).card := by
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
theorem incidence (D:Finset (Fin w)) (Y:Finset (Fin n)):
 n.choose Y.card*(containing D Y).card=n.descFactorial w*D.card.choose Y.card := by
 let t := Y.card
 have eq:n.choose t*(containing D Y).card=
  ∑e:Face n t,∑f:Fin w ↪ Fin n,if e.val⊆points D f then 1 else 0 := by
  have same (e:Face n t):(containing D e.val).card=(containing D Y).card :=
   containing_congr _ e.property
  simp only [←card_filter]
  change _=∑e:Face n t,(containing D e.val).card
  rw [sum_congr rfl (fun i _=>same i),sum_const,Nat.nsmul_eq_mul,card_univ,face_count,N]
 rw [eq,sum_comm]
 have count (f:Fin w ↪ Fin n):
  (∑e:Face n t,if e.val⊆points D f then 1 else 0)=D.card.choose t := by
  rw [←card_filter]
  exact (Signed.tile_size _ _).trans (by rw [points,card_map])
 rw [sum_congr rfl (fun i _=>count i),sum_const,Nat.nsmul_eq_mul,card_univ,
  Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {t h b:ℕ} {H:α→Finset (Fin n)} {G:Family n t}
 {U Y:Finset (Fin n)} {S:Finset (Finset (Fin n))} {x:Fin n} {u ρ:ℝ}
variable {w:ℕ} {D:Finset (Fin w)} {Z:Finset (Fin n)}
def multiplicity (n t:ℕ) (D:Finset (Fin w)) :=
 n.descFactorial w*D.card.choose t/n.choose t
theorem multiplicity_eq (D:Finset (Fin w)) (e:Y.card=t):
 multiplicity n t D=(containing D Y).card := by
 subst t
 have le:Y.card≤n := by simpa using card_le_univ Y
 rw [multiplicity,←incidence D Y,Nat.mul_div_cancel_left _ (Nat.choose_pos le)]
theorem multiplicity_count (hn:t≤n) (D:Finset (Fin w)):
 n.choose t*multiplicity n t D=n.descFactorial w*D.card.choose t := by
 obtain ⟨Y,_,e⟩ := exists_subset_card_eq (show t≤(univ:Finset (Fin n)).card by simpa)
 rw [multiplicity_eq D e,←e,incidence]
theorem multiplicity_pos (hn:w≤n) (m:t≤D.card):0< multiplicity n t D := by
 have le:D.card≤w := by simpa using card_le_univ D
 have h := multiplicity_count (m.trans (le.trans hn)) D
 have p:0<n.descFactorial w*D.card.choose t := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos hn)) (Nat.choose_pos m)
 exact Nat.pos_of_ne_zero fun z=>p.ne' (by rw [←h,z,mul_zero])
theorem multiplicity_next (hn:t<n) (D:Finset (Fin w)):
 (n-t)*multiplicity n (t+1) D=(D.card-t)*multiplicity n t D := by
 apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos hn.le)
 calc
  _=(t+1)*(n.choose (t+1)*multiplicity n (t+1) D) := by
   rw [←mul_assoc,←Nat.choose_succ_right_eq]
   ring
  _=n.descFactorial w*(D.card.choose (t+1)*(t+1)) := by
   rw [multiplicity_count hn];ring
  _=(D.card-t)*(n.choose t*multiplicity n t D) := by
   rw [Nat.choose_succ_right_eq,multiplicity_count hn.le];ring
  _=_ := by ring
local instance (priority := high) embeddingEq (w n:ℕ):DecidableEq (Fin w ↪ Fin n) :=
 fun i j=>Classical.propDecidable (i=j)
theorem containing_two (D:Finset (Fin w)) (a:Y.card=t) (b:Z.card=t)
 (ne:Y≠Z):
 (containing D Y∩containing D Z).card≤ multiplicity n (t+1) D := by
 obtain ⟨x,i,j⟩ := not_subset.mp (show ¬Z⊆Y from fun s=>
  ne (eq_of_subset_of_card_le s (a.trans b.symm).le).symm)
 rw [multiplicity_eq D (show (insert x Y).card=t+1 by rw [card_insert_of_notMem j,a])]
 apply card_le_card
 intro f m
 obtain ⟨u,v⟩ := mem_inter.mp m
 exact mem_filter.mpr ⟨mem_univ _,insert_subset ((mem_filter.mp v).2 i) (mem_filter.mp u).2⟩
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
variable {t h b:ℕ} {H:α→Finset (Fin n)} {G:Family n t}
 {U Y:Finset (Fin n)} {S:Finset (Finset (Fin n))} {x:Fin n} {u ρ:ℝ}
variable {w:ℕ} {D:Finset (Fin w)} {Z:Finset (Fin n)}
open Poisson
def rate (n t:ℕ) (D:Finset (Fin w)) (s:ℝ) :=
 tick (s/multiplicity n t D)
theorem rate_nonneg (n t:ℕ) (D:Finset (Fin w)) (sp:0≤ s):0≤rate n t D s :=
 tick_pos (by positivity)
theorem rate_le (n t:ℕ) (D:Finset (Fin w)) (s:ℝ):rate n t D s≤1 := tick_le _
theorem rate_bound (hn:w≤n) (m:t≤D.card) (s:ℝ):
 rate n t D s*multiplicity n t D≤ s := by
 have p:0<(multiplicity n t D:ℝ) := Nat.cast_pos.mpr (multiplicity_pos hn m)
 exact (le_div_iff₀ p).mp (tick_small _)
theorem regular_injections (hn:w≤n) (big:t<n) (m:t≤D.card)
 (sp:0≤ s) (ss:s≤1):
 Regular univ (points D:(Fin w ↪ Fin n)→Finset (Fin n)) t w
  (rate n t D s) (tick s) ((w:ℝ)/(n-t:ℕ)) := by
 have pos:0<(multiplicity n t D:ℝ) := Nat.cast_pos.mpr (multiplicity_pos hn m)
 have le:D.card≤w := by simpa using card_le_univ D
 have b := (rate_bound hn m s).trans ss
 constructor
 ·intro f _
  rwa [points,card_map]
 ·intro Y e
  apply meet_rate (filter_subset _ _)
  change ((containing D Y).card:ℝ)*(s/multiplicity n t D)=s
  rw [←multiplicity_eq D e,mul_div_cancel₀ _ pos.ne']
 ·intro Y e
  rwa [multiplicity_eq D e] at b
 intro Y Z a e ne
 have np:0<((n-t:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt big)
 have pair := containing_two D a e ne
 apply le_trans (mul_le_mul_of_nonneg_left
  (Nat.cast_le.mpr pair) (rate_nonneg n t D sp))
 apply (le_div_iff₀' np).mpr
 have eq:((n-t:ℕ):ℝ)*multiplicity n (t+1) D=
  ((D.card-t:ℕ):ℝ)*multiplicity n t D := by exact_mod_cast multiplicity_next big D
 rw [mul_left_comm,eq,mul_left_comm]
 exact (mul_le_of_le_one_right (Nat.cast_nonneg _) b).trans (by exact_mod_cast
  ((Nat.sub_le D.card t).trans le))
theorem reference_sample (b:ℕ) (m:t≤D.card) (sp:0≤ s) (ss:s≤1)
 {ε:ℝ} (ep:0<ε) (dp:0<δ):
 ∀ᶠ n:ℕ in atTop,pr (univ:Finset (Fin w ↪ Fin n)) (rate n t D s)
  (fun X=>¬Uniform (sample t (points D) X) b (tick s) δ)≤ε := by
 obtain ⟨N,big⟩ := exists_nat_gt (((2:ℝ)^b)^2*w/δ)
 filter_upwards [uniform_high b w ep dp,eventually_ge_atTop w,eventually_gt_atTop (N+t)]
  with n h hn tall
 have pos:0<((n-t:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
 apply h (regular_injections hn (by omega) m sp ss) (rate_nonneg _ _ _ sp)
  (rate_le _ _ _ _) (tick_pos sp) (tick_le _) (by positivity)
 rw [←mul_div_assoc]
 apply (div_le_iff₀ pos).mpr
 rw [mul_comm δ]
 exact (div_le_iff₀ dp).mp (big.le.trans (by exact_mod_cast (show N≤n-t by omega)))
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
variable {Y:Finset (Fin n)} {w:ℕ} {D:Finset (Fin w)} {s:ℝ}
open Poisson Draw
theorem sample_counts (b:ℕ) (m:t≤D.card) (sp:0<s) (ss:s≤1)
 (ep:0<ε) (dp:0<δ):
 ∀ᶠ n:ℕ in atTop,pr (univ:Finset (Fin w ↪ Fin n)) (rate n t D s)
  (fun X=>¬Counts (sample t (points D) X) b (tick s) δ)≤ε := by
 have pos := (half_pos sp).trans_le (tick_large sp.le ss)
 obtain ⟨η,p,good⟩ := all_patterns b t pos (tick_le _) dp
 filter_upwards [reference_sample b m sp.le ss ep p,good] with n ok a
 exact le_trans (pr_mono (rate_nonneg _ _ _ sp.le) (rate_le _ _ _ _)
  (fun X _ no h=>no (a _ h))) ok
def scale (n k t r:ℕ) (a:ℝ) := a^(k.choose t-r.choose t)*(n:ℝ)^(k-r)
theorem Counts.cliques (h:Counts G b a δ) (small:Y.card≤k) (le:k≤b)
 (hn:k≤n):
 (1-δ)*scale n k t Y.card a≤(completions G k Y).card*((k-Y.card).factorial:ℝ)∧
 (completions G k Y).card*((k-Y.card).factorial:ℝ)≤(1+δ)*scale n k t Y.card a := by
 obtain ⟨V,i,_,v⟩ := exists_subsuperset_card_eq (subset_univ Y) small
  (by simpa using hn:k≤(univ:Finset (Fin n)).card)
 have inj:Set.InjOn (id:Fin n→Fin n) ↑Y := Function.injective_id.injOn
 have q := h (P := V.powersetCard t) (fun _ p=>(mem_powersetCard.mp p).2)
  inj i (v.trans_le le)
 rw [clique_labels inj i,expected,clique_requirements i,v,Nat.cast_mul,image_id] at q
 exact q
theorem Counts.stars (h:Counts G b a δ) (small:Y.card<t) (le:t≤b)
 (hn:t≤n):
 (1-δ)*(a*n^(t-Y.card))≤degree G Y*((t-Y.card).factorial:ℝ)∧
 degree G Y*((t-Y.card).factorial:ℝ)≤(1+δ)*(a*n^(t-Y.card)) := by
 have eq:(completions G t Y).card=degree G Y := by
  symm
  apply card_bij (fun e _=>e.val)
  ·intro e m
   obtain ⟨g,i⟩ := mem_filter.mp m
   refine mem_completions.mpr ⟨e.property,i,?_⟩
   intro u j _
   have r:u=e := Subtype.ext (eq_of_subset_of_card_le j (by rw [u.property,e.property]))
   exact r.symm▸g
  ·exact fun _ _ _ _ a=>Subtype.ext a
  intro W m
  obtain ⟨e,i,r⟩ := mem_completions.mp m
  refine ⟨⟨W,e⟩,mem_filter.mpr ⟨r _ (Subset.refl _) ?_,i⟩,rfl⟩
  exact fun d=>small.not_ge (e▸card_le_card (show W⊆Y from d))
 simpa only [eq,scale,Nat.choose_self,Nat.choose_eq_zero_of_lt small,Nat.sub_zero,pow_one]
  using h.cliques small.le le hn
end
end Designs.Pattern
end
end
section
section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A X:Finset α} {J U V:Finset ι} {f:α→ℝ}
 {p a s δ C u ε ξ:ℝ} {n t:ℕ}
theorem weighted_mean (A:Finset α) (p:ℝ) (f:α→ℝ):
 Coin.mean A p (fun D=>∑i∈D,f i)=p*∑i∈A,f i := by
 let w (i:α) (D:Finset α):ℝ := f i*if i∈D then 1 else 0
 have eq (D:Finset α) (m:D∈A.powerset):
  ∑i∈D,f i=∑i∈A,w i D := by
  have l:A.filter (· ∈D)=D := by
   ext i
   exact mem_filter.trans (and_iff_right_of_imp fun hi=>mem_powerset.mp m hi)
  simp only [w,mul_ite,mul_one,mul_zero,←sum_filter,l]
 have h:Coin.mean A p (fun D=>∑i∈D,f i)=
  Coin.mean A p (fun D=>∑i∈A,w i D) :=
  sum_congr rfl fun D m=>congrArg _ (eq D m)
 rw [h,Coin.expectation_sum,mul_sum]
 apply sum_congr rfl
 intro i hi
 unfold w
 rw [Coin.linear,Coin.indicator,Round.present p hi,mul_comm]
theorem upper_tail (hp:0≤p) (hs:p≤1) (cp:0<C)
 (pos:∀i∈A,0≤f i) (lim:∀i∈A,f i≤C)
 (mean:p*∑i∈A,f i≤a) (δ:ℝ):
 pr A p (fun X=>2*a+δ<∑i∈X,f i)≤exp (-(δ/C)) := by
 let w := fun i=>f i/C
 have wp (i) (m:i∈A):0≤w i := div_nonneg (pos i m) cp.le
 have wl (i) (m:i∈A):w i≤1 := (div_le_one cp).mpr (lim i m)
 have cost:Coin.Changes A w (fun X=>∑i∈X,w i) := by
  intro i m D
  by_cases e:i∈D
  ·simpa only [insert_eq_of_mem e,sub_self,abs_zero] using wp i m
  dsimp only
  rw [sum_insert e,add_sub_cancel_right,abs_of_nonneg (wp i m)]
 have m:p*∑i∈A,w i≤a/C := by
  unfold w
  simp only [div_eq_mul_inv,←sum_mul,←mul_assoc]
  rw [←div_eq_mul_inv,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right mean cp.le
 have q:∑i∈A,p*(w i)^2≤a/C := by
  apply le_trans _ m
  rw [mul_sum]
  exact sum_le_sum fun i h=>mul_le_mul_of_nonneg_left
   (sq_le (wp i h) (wl i h)) hp
 let r := (2*a+δ)/C
 apply (mul_le_mul_iff_right₀ (exp_pos r)).mp
 apply le_trans _ ((Coin.bounded hp hs cost wl).trans ?_)
 ·rw [←Coin.indicator,←Coin.linear]
  apply Coin.mono hp hs
  intro D _
  split
  next h=>
   rw [mul_one,exp_le_exp]
   unfold w r
   simp only [div_eq_mul_inv,←sum_mul]
   rw [←div_eq_mul_inv,←div_eq_mul_inv]
   exact div_le_div_of_nonneg_right (le_of_lt h) cp.le
  rw [mul_zero];exact (exp_pos _).le
 rw [←exp_add,exp_le_exp,weighted_mean]
 exact (add_le_add m q).trans_eq (by unfold r;ring)
end
end Designs.Cut
end
end
section
section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A X:Finset α} {J U V:Finset ι} {f:α→ℝ}
 {p a s δ C u ε ξ:ℝ} {n t:ℕ}
variable {d:ι→ℝ} {r:ℝ}
def mass (d:ι→ℝ) (U:Finset ι) := ∑j∈U,d j
def factor (d:ι→ℝ) (u:ℝ) (U:Finset ι) := exp (-(u*mass d U))
theorem factors (J:Finset ι) (d:ι→ℝ) (u:ℝ):
 ∑U∈J.powerset,factor d u U≤exp (∑i∈J,exp (-(u*d i))) := by
 unfold factor mass
 simp only [mul_sum,←sum_neg_distrib,exp_sum]
 rw [←exp_sum]
 exact Polymer.all_subsets J _ (fun _=>(exp_pos _).le)
theorem tail_factor (hp:0≤p) (hs:p≤1) (cp:0<C)
 (xp:0<ξ) (rp:0≤r) (dl:∀i∈J,r≤d i)
 (sub:U⊆J) (sub':V⊆J) (ne:U.Nonempty)
 (pos:∀i∈A,0≤f i) (lim:∀i∈A,f i≤C):
 pr A p (fun X=>2*(p*∑i∈A,f i)+ξ*(mass d U+mass d V)<∑i∈X,f i)≤
  exp (-(ξ/(2*C)*r))*factor d (ξ/(2*C)) U*factor d (ξ/(2*C)) V := by
 have nn (i) (m:i∈J) := rp.trans (dl i m)
 obtain ⟨j,hj⟩ := ne
 have l:r≤ mass d U := (dl j (sub hj)).trans
  (single_le_sum (fun i h=>nn i (sub h)) hj)
 have v:0≤ mass d V := sum_nonneg fun i h=>nn i (sub' h)
 apply (upper_tail hp hs cp pos lim le_rfl _).trans
 rw [factor,factor,←exp_add,←exp_add,exp_le_exp]
 field_simp
 linarith only [l,v]
theorem weighted_union (hp:0≤p) (hs:p≤1)
 (F:Finset ι→Finset ι→Finset α→Prop)
 (lim:exp (∑i∈J,exp (-(u*d i)))≤2)
 (per:∀U⊆J,∀V⊆J,U.Nonempty→
   pr A p (F U V)≤exp (-r)*factor d u U*factor d u V):
 pr A p (fun X=>∃U⊆J,∃V⊆J,U.Nonempty∧F U V X)≤4*exp (-r) := by
 have lo := (factors J d u).trans lim
 have pos (S):0≤factor d u S := (exp_pos _).le
 let a := exp (-r)
 let P := fun U X=>∃V⊆J,U.Nonempty∧F U V X
 have each (U) (m:U∈J.powerset):pr A p (P U)≤a*factor d u U*2 := by
  by_cases e:U.Nonempty
  ·apply le_trans (pr_union_le hp hs J.powerset (F U) ?_)
   ·apply le_trans (sum_le_sum (fun V h=>per U (mem_powerset.mp m) V
     (mem_powerset.mp h) e))
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left lo (mul_nonneg (exp_pos _).le (pos _))
   rintro X _ ⟨V,h,_,j⟩
   exact ⟨V,mem_powerset.mpr h,j⟩
  apply le_trans (pr_mono (g := fun _=>False) hp hs ?_)
  ·rw [pr_false]
   exact mul_nonneg (mul_nonneg (exp_pos _).le (pos _)) (by norm_num)
  rintro _ _ ⟨_,_,b,_⟩
  exact e b
 apply le_trans (pr_union_le hp hs J.powerset P ?_)
 ·apply le_trans (sum_le_sum each)
  rw [←sum_mul,←mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lo (exp_pos _).le)
   (by norm_num:(0:ℝ)≤2)).trans_eq (by ring)
 rintro _ _ ⟨U,m,b⟩
 exact ⟨U,mem_powerset.mpr m,b⟩
end
end Designs.Cut
end
end
section
section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A X:Finset α} {J U V:Finset ι} {f:α→ℝ}
 {p a s δ C u ε ξ:ℝ} {n t:ℕ}
abbrev Site (n:ℕ) := Finset (Fin n)
abbrev Cost (n:ℕ) (α:Type) := Site n→Finset (Site n)→Finset (Site n)→α→ℝ
def Over (F:Cost n α) (A:Finset α) (t:ℕ) (p a ξ:ℝ)
    (I:Site n) (U V:Finset (Site n)) (X:Finset α) :=
 2*(p*∑i∈A,F I U V i)+ξ*(mass (reference t a) U+mass (reference t a) V)<
   ∑i∈X,F I U V i
def Excess (F:Cost n α) (A:Finset α) (t:ℕ) (p a ξ:ℝ) (X:Finset α) :=
 ∃I∈lower n t,∃U⊆lower n t,∃V⊆lower n t,U.Nonempty∧Over F A t p a ξ I U V X
theorem lower_price {n:ℕ} (ap:0≤a) (I:Site n) (m:I∈lower n t):
 a*n≤reference t a I := by
 have l := (mem_filter.mp m).2
 exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_self_pow (show t-I.card≠0 by omega) n) ap
theorem simultaneous (t:ℕ) (ap:0<a) (cp:0<C) (xp:0<ξ) (ep:0<ε):
 ∀ᶠ n:ℕ in atTop,∀{α:Type} (F:Cost n α) (A:Finset α) (p:ℝ),
  0≤p→p≤1→(∀I∈lower n t,∀U⊆lower n t,∀V⊆lower n t,
   ∀i∈A,0≤F I U V i∧F I U V i≤C)→
  pr A p (Excess F A t p a ξ)≤ε := by
 let u := ξ/(2*C)
 have up:0<u := by unfold u;positivity
 have l := (poly_exp t (mul_pos up ap)).const_mul (4*t:ℝ)
 rw [mul_zero] at l
 filter_upwards [lower_limit t up ap,l.eventually (gt_mem_nhds ep),
  eventually_ge_atTop 1] with n lim h hn
 change 4*t*((n:ℝ)^t*exp (-(u*a*n)))<ε at h
 intro α F A p hp hs bounded
 let bad := fun I X=>∃U⊆lower n t,∃V⊆lower n t,
  U.Nonempty∧Over F A t p a ξ I U V X
 have per (I) (m:I∈lower n t):pr A p (bad I)≤4*exp (-(u*(a*n))) := by
  apply weighted_union hp hs _ lim.le
  intro U q V r ne
  have b := bounded _ m _ q _ r
  exact tail_factor hp hs cp xp (by positivity) (lower_price ap.le) q r ne
   (fun i k=>(b i k).1) (fun i k=>(b i k).2)
 apply le_trans (pr_union_le hp hs (lower n t) bad (fun _ _ e=>e))
 apply le_trans (sum_le_sum per)
 rw [sum_const,nsmul_eq_mul]
 apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lower_count hn)) (by positivity)).trans
 apply le_trans _ (le_of_lt h)
 push_cast
 rw [←mul_assoc u]
 exact le_of_eq (by ring)
end
end Designs.Cut
end
end
section
section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A X:Finset α} {J U V:Finset ι} {f:α→ℝ}
 {p a s δ C u ε ξ:ℝ} {n t:ℕ}
variable {I H Y Z:Site n} {B D:Finset (Site n)}
 {R:α→Site n→ℝ} {w:ℕ} {W:Finset (Fin w)}
def rect (v:Site n→ℝ) (I:Site n) (B D:Finset (Site n)) :=
 ∑Y∈B,∑Z∈D,if Y∩Z=I then v (Y∪Z) else 0
def budget (d:Site n→ℝ) (C ξ:ℝ) (I:Site n) (B D:Finset (Site n)) :=
 C/d I*mass d B*mass d D+ξ*(mass d B+mass d D)
def Mixing (t:ℕ) (a C ξ:ℝ) (v:Site n→ℝ) :=
 ∀I∈lower n t,∀B⊆lower n t,∀D⊆lower n t,
  rect v I B D≤budget (reference t a) C ξ I B D
def cuts (R:α→Site n→ℝ):Cost n α := fun I B D i=>rect (R i) I B D
theorem sum_cuts (R:α→Site n→ℝ) (A:Finset α)
 (I:Site n) (B D:Finset (Site n)):
 ∑i∈A,cuts R I B D i=rect (fun Y=>∑i∈A,R i Y) I B D := by
 unfold cuts rect
 rw [sum_comm]
 apply sum_congr rfl
 intro Y _
 rw [sum_comm]
 apply sum_congr rfl
 intro Z _
 by_cases m:Y∩Z=I<;>simp [m]
theorem rect_mono {v u:Site n→ℝ} (I:Site n) (B D:Finset (Site n))
 (h:∀Y,v Y≤u Y):rect v I B D≤rect u I B D := by
 apply sum_le_sum
 intro Y _
 apply sum_le_sum
 intro Z _
 split
 ·exact h _
 exact le_rfl
theorem Mixing.mono {v u:Site n→ℝ} (m:Mixing t a C ξ v)
 (h:∀Y,u Y≤v Y):Mixing t a C ξ u :=
 fun i l B p D q=>(rect_mono i B D h).trans (m i l B p D q)
def PairMean (A:Finset α) (R:α→Site n→ℝ) (t:ℕ) (a C p:ℝ) :=
 ∀Y∈lower n t,∀Z∈lower n t,
  p*∑i∈A,R i (Y∪Z)≤
   C/reference t a (Y∩Z)*reference t a Y*reference t a Z
theorem rect_mean (ap:0<a) (cp:0≤C) (mean:PairMean A R t a C p)
 (I:Site n) (b:B⊆lower n t) (d:D⊆lower n t):
 p*∑i∈A,cuts R I B D i≤
  C/reference t a I*mass (reference t a) B*mass (reference t a) D := by
 rw [sum_cuts,rect,mass,mass,mul_sum,mul_sum (a := C/reference t a I),sum_mul]
 apply sum_le_sum
 intro Y y
 rw [mul_sum,mul_sum]
 apply sum_le_sum
 intro Z z
 by_cases e:Y∩Z=I
 ·rw [if_pos e,←e]
  exact mean _ (b y) _ (d z)
 rw [if_neg e,mul_zero]
 unfold reference
 positivity
theorem mixing (ap:0<a) (cp:0≤C) (xp:0≤ξ)
 (mean:PairMean A R t a C p) (ok:¬Excess (cuts R) A t p a ξ X):
 Mixing t a (2*C) ξ (fun Y=>∑i∈X,R i Y) := by
 intro I l B b D d
 rcases B.eq_empty_or_nonempty with e|ne
 ·subst B
  simp only [rect,budget,mass,sum_empty,mul_zero,zero_mul,zero_add]
  exact mul_nonneg xp (sum_nonneg fun _ _=>by unfold reference;positivity)
 have h:¬Over (cuts R) A t p a ξ I B D X := fun m=>ok ⟨I,l,B,b,D,d,ne,m⟩
 rw [Over,sum_cuts R X] at h
 apply (le_of_not_gt h).trans
 apply add_le_add _ le_rfl
 apply (mul_le_mul_of_nonneg_left (rect_mean ap cp mean I b d) zero_le_two).trans_eq
 ring
end
end Designs.Cut
end
end
section
section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A X:Finset α} {J U V:Finset ι} {f:α→ℝ}
 {p a s δ C u ε ξ:ℝ} {n t:ℕ}
variable {I H Y Z:Site n} {B D:Finset (Site n)}
 {R:α→Site n→ℝ} {w:ℕ} {W:Finset (Fin w)}
open Signed
def tilesAt (W:Finset (Fin w)) (f:Fin w ↪ Fin n) (Y:Site n) :=
 bit (Y⊆points W f)
def rowsAt (t:ℕ) (W:Finset (Fin w)) (f:Fin w ↪ Fin n) (Y:Site n):ℝ :=
 degree (tile t (points W f)) Y
theorem tiles_sum (W:Finset (Fin w)) (Y:Site n):
 ∑f:Fin w ↪ Fin n,tilesAt W f Y=multiplicity n Y.card W := by
 rw [multiplicity_eq W (Y := Y) rfl,containing,sites,card_filter]
 push_cast
 apply sum_congr rfl
 intro f _
 by_cases m:Y⊆points W f<;>simp [tilesAt,m]
theorem rows_count (t:ℕ) (W:Finset (Fin w)) (f:Fin w ↪ Fin n) (Y:Site n):
 rowsAt t W f Y=∑e∈(univ:Family n t).filter (fun e=>Y⊆e.val),
  tilesAt W f e.val := by
 have eq:(tile t (points W f)).filter (fun e=>Y⊆e.val)=
  ((univ:Family n t).filter fun e=>Y⊆e.val).filter
    (fun e=>e.val⊆points W f) := by
  ext e
  simp only [mem_filter,tile]
  tauto
 rw [rowsAt,degree,eq,card_filter]
 push_cast
 apply sum_congr rfl
 intro e _
 by_cases m:e.val⊆points W f<;>simp [tilesAt,m]
theorem rows_sum (t:ℕ) (W:Finset (Fin w)) (Y:Site n):
 ∑f:Fin w ↪ Fin n,rowsAt t W f Y=degree (univ:Family n t) Y*
  (multiplicity n t W:ℝ) := by
 simp only [rows_count]
 rw [sum_comm]
 have eq (e:Face n t):e.val.card=t := e.property
 simp only [tiles_sum,eq,sum_const,nsmul_eq_mul,degree]
theorem tiles_le_rows (tW:t≤W.card) (sm:Y.card≤t) (f:Fin w ↪ Fin n):
 tilesAt W f Y≤rowsAt t W f Y := by
 unfold tilesAt rowsAt
 by_cases m:Y⊆points W f
 ·rw [bit_yes m]
  have sz:(points W f).card=W.card := card_map _
  obtain ⟨H,i,v,q⟩ := exists_subsuperset_card_eq m sm (tW.trans_eq sz.symm)
  have pos:0<degree (tile t (points W f)) Y :=
   card_pos.mpr ⟨⟨H,q⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,v⟩,i⟩⟩
  exact_mod_cast pos
 rw [bit_no m]
 positivity
theorem rows_bound (t:ℕ) (W:Finset (Fin w)) (f:Fin w ↪ Fin n) (Y:Site n):
 rowsAt t W f Y≤2^w*tilesAt W f Y := by
 by_cases m:Y⊆points W f
 ·rw [tilesAt,bit_yes m,mul_one,rowsAt,degree]
  apply le_trans (Nat.cast_le.mpr (card_filter_le _ _))
  rw [tile_size,points,card_map]
  exact_mod_cast (Nat.choose_le_two_pow _ _).trans
   (Nat.pow_le_pow_right (by decide) (by simpa using card_le_univ W:W.card≤w))
 have z:degree (tile t (points W f)) Y=0 :=
  card_eq_zero.mpr (eq_empty_of_forall_notMem fun _ h=>m
   ((mem_filter.mp h).2.trans (mem_filter.mp (mem_filter.mp h).1).2))
 rw [rowsAt,z,tilesAt,bit_no m,mul_zero,Nat.cast_zero]
end
end Designs.Cut
end
end
section
section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A X:Finset α} {J U V:Finset ι} {f:α→ℝ}
 {p a s δ C u ε ξ:ℝ} {n t:ℕ}
variable {I H Y Z:Site n} {B D:Finset (Site n)}
 {R:α→Site n→ℝ} {w:ℕ} {W:Finset (Fin w)}
theorem bit_sum (B:Finset (Site n)) (H:Site n):
 ∑Y∈B,bit (Y⊆H)≤2^H.card := by
 have eq:∑Y∈B,bit (Y⊆H)=((B.filter fun Y=>Y⊆H).card:ℝ) := by
  rw [card_filter]
  push_cast
  apply sum_congr rfl
  intro Y _
  by_cases h:Y⊆H<;>simp [h]
 rw [eq]
 have b:B.filter (fun Y=>Y⊆H)⊆H.powerset :=
  fun _ m=>mem_powerset.mpr (mem_filter.mp m).2
 exact_mod_cast (card_le_card b).trans_eq (card_powerset _)
theorem bounded_rect {v:Site n→ℝ} (hw:H.card≤w)
 (pos:∀Y,0≤v Y) (val:∀Y,v Y≤2^w*bit (Y⊆H))
 (I:Site n) (B D:Finset (Site n)):
 0≤rect v I B D∧rect v I B D≤(2^w:ℝ)^3 := by
 have b (E:Finset (Site n)):∑Y∈E,bit (Y⊆H)≤2^w :=
  (bit_sum E H).trans (pow_le_pow_right₀ (by norm_num) hw)
 constructor
 ·exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>by split;exact pos _;exact le_rfl
 calc
  _≤∑Y∈B,∑Z∈D,2^w*bit (Y⊆H)*bit (Z⊆H) := by
   apply sum_le_sum
   intro Y _
   apply sum_le_sum
   intro Z _
   have eq:bit (Y∪Z⊆H)=bit (Y⊆H)*bit (Z⊆H) := by
    by_cases m:Y⊆H<;>by_cases l:Z⊆H<;>simp [union_subset_iff,m,l]
   rw [mul_assoc,←eq]
   split
   ·exact val _
   exact mul_nonneg (by positivity) (bit_pos _)
  _=2^w*(∑Y∈B,bit (Y⊆H))*(∑Z∈D,bit (Z⊆H)) := by
   simp only [←mul_sum,←sum_mul]
  _≤2^w*2^w*(2^w:ℝ) := mul_le_mul
   (mul_le_mul_of_nonneg_left (b B) (by positivity)) (b D)
   (sum_nonneg fun _ _=>bit_pos _) (by positivity)
  _=_ := by ring
theorem bounded_tiles (W:Finset (Fin w)) (I:Site n) (B D:Finset (Site n))
 (f:Fin w ↪ Fin n):
 0≤cuts (tilesAt W) I B D f∧cuts (tilesAt W) I B D f≤(2^w:ℝ)^3 := by
 have le:(points W f).card≤w := by rw [points,card_map];simpa using card_le_univ W
 exact bounded_rect le (fun _=>bit_pos _)
  (fun _=>le_mul_of_one_le_left (bit_pos _) (one_le_pow₀ (by norm_num))) I B D
theorem bounded_rows (t:ℕ) (W:Finset (Fin w)) (I:Site n) (B D:Finset (Site n))
 (f:Fin w ↪ Fin n):
 0≤cuts (rowsAt t W) I B D f∧cuts (rowsAt t W) I B D f≤(2^w:ℝ)^3 := by
 have le:(points W f).card≤w := by rw [points,card_map];simpa using card_le_univ W
 exact bounded_rect le (fun _=>Nat.cast_nonneg _) (rows_bound t W f) I B D
end
end Designs.Cut
end
end
section
section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A X:Finset α} {J U V:Finset ι} {f:α→ℝ}
 {p a s δ C u ε ξ:ℝ} {n t:ℕ}
variable {I H Y Z:Site n} {B D:Finset (Site n)}
 {R:α→Site n→ℝ} {w:ℕ} {W:Finset (Fin w)}
open Poisson
theorem rows_mean (hn:w≤n) (tw:t≤W.card) (sp:0≤ s) (ss:s≤1) (Y:Site n):
 rate n t W s*(∑f:Fin w ↪ Fin n,rowsAt t W f Y)*n^Y.card≤
  2*tick s*n^t := by
 have price := (rate_bound hn tw s).trans (by linarith [tick_large sp ss]:s≤2*tick s)
 have big:(degree (univ:Family n t) Y:ℝ)*n^Y.card≤(n:ℝ)^t := by
  by_cases d:Y.card≤t
  ·have h := Nat.mul_le_mul_right (n^Y.card) (full_degree_le
    (⟨Y,rfl⟩:Face n Y.card) d)
   rw [←pow_add,Nat.sub_add_cancel d] at h
   exact_mod_cast h
  have z:degree (univ:Family n t) Y=0 := card_eq_zero.mpr
   (eq_empty_of_forall_notMem fun e m=>d ((card_le_card (mem_filter.mp m).2).trans_eq e.property))
  rw [z,Nat.cast_zero,zero_mul]
  positivity
 rw [rows_sum,mul_left_comm,mul_comm (degree (univ:Family n t) Y:ℝ),mul_assoc]
 exact mul_le_mul price big (by positivity) (mul_nonneg zero_le_two (tick_pos sp))
theorem large_multiplicity (hn:4*t≤n) (W:Finset (Fin w))
 (j:ℕ) (start:t≤j) (end':j≤2*t):
 multiplicity n j W*n^j≤
  multiplicity n t W*n^t*(2*w+1)^(j-t) := by
 induction j,start using Nat.le_induction with
 | base=>simp
 | succ j le ih=>
   by_cases np:n=0
   ·omega
   have hj:j<n := by omega
   have hs:n≤2*(n-j) := by omega
   have step:multiplicity n (j+1) W*n≤ multiplicity n j W*(2*w+1) := by
    have iw:W.card-j≤w := (Nat.sub_le _ _).trans (by simpa using card_le_univ W)
    calc
     _≤ multiplicity n (j+1) W*(2*(n-j)) := Nat.mul_le_mul_left _ hs
     _=2*((n-j)*multiplicity n (j+1) W) := by ring
     _=multiplicity n j W*(2*(W.card-j)) := by rw [multiplicity_next hj];ring
     _≤_ := Nat.mul_le_mul_left _ (by omega)
   calc
    _=multiplicity n (j+1) W*n*n^j := by rw [pow_succ'];ring
    _≤ multiplicity n j W*(2*w+1)*n^j := Nat.mul_le_mul_right _ step
    _≤_ := by
     rw [mul_right_comm,show j+1-t=j-t+1 by omega,pow_succ,←mul_assoc]
     exact Nat.mul_le_mul_right _ (ih (by omega))
def gain (w t:ℕ):ℝ := (2*w+1)^(2*t)
theorem gain_one (w t:ℕ):1≤gain w t := one_le_pow₀ (by simp)
theorem tiles_mean (hn:w≤n) (large:4*t≤n) (tw:t≤W.card)
 (sp:0≤ s) (ss:s≤1) (y:Y.card≤2*t):
 rate n t W s*(∑f:Fin w ↪ Fin n,tilesAt W f Y)*n^Y.card≤
  (2*gain w t)*tick s*n^t := by
 have rp := rate_nonneg n t W sp
 have tp := tick_pos sp
 by_cases d:Y.card≤t
 ·apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
   (sum_le_sum fun f _=>tiles_le_rows tw d f) rp) (by positivity))
  apply (rows_mean hn tw sp ss Y).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
   (le_mul_of_one_le_right zero_le_two (gain_one w t)) tp) (by positivity)
 have bound:(multiplicity n Y.card W:ℝ)*n^Y.card≤
  multiplicity n t W*(n:ℝ)^t*gain w t := by
  unfold gain
  exact_mod_cast (large_multiplicity large W _ (by omega:t≤Y.card) y).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega:Y.card-t≤2*t)))
 rw [tiles_sum,mul_assoc]
 apply (mul_le_mul_of_nonneg_left bound rp).trans
 have price := (rate_bound hn tw s).trans (by linarith [tick_large sp ss]:s≤2*tick s)
 rw [←mul_assoc,←mul_assoc]
 exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right price (by positivity:
  0≤(n:ℝ)^t)) (zero_le_one.trans (gain_one w t))).trans_eq (by ring)
end
end Designs.Cut
end
end
section
section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A X:Finset α} {J U V:Finset ι} {f:α→ℝ}
 {p a s δ C u ε ξ:ℝ} {n t:ℕ}
variable {I H Y Z:Site n} {B D:Finset (Site n)}
 {R:α→Site n→ℝ} {w:ℕ} {W:Finset (Fin w)}
open Poisson
theorem pair_scale (hn:0<n) (ap:0<a) (y:Y.card<t) (z:Z.card<t)
 (C:ℝ):
 C/reference t a (Y∩Z)*reference t a Y*reference t a Z*n^(Y∪Z).card=
   C*a*n^t := by
 have np:(0:ℝ)<n := Nat.cast_pos.mpr hn
 have eq := card_union_add_card_inter Y Z
 have le := (card_le_card (inter_subset_left:Y∩Z⊆Y)).trans y.le
 have pe:(n:ℝ)^(t-Y.card)*n^(t-Z.card)*n^(Y∪Z).card=
  n^t*(n:ℝ)^(t-(Y∩Z).card) := by
  rw [←pow_add,←pow_add,←pow_add]
  congr 1
  omega
 unfold reference
 field_simp
 linarith only [congrArg (fun x:ℝ=>C*x) pe]
theorem to_mean (hn:0<n) (ap:0<a)
 (h:∀Y:Site n,Y.card≤2*t→p*(∑i∈A,R i Y)*n^Y.card≤C*a*n^t):
 PairMean A R t a C p := by
 intro Y l Z r
 have y := (mem_filter.mp l).2
 have z := (mem_filter.mp r).2
 apply (mul_le_mul_iff_left₀ (by positivity:0<(n:ℝ)^(Y∪Z).card)).mp
 rw [pair_scale hn ap y z]
 exact h _ ((card_union_le Y Z).trans (by omega))
theorem rows_pairs (hn:w≤n) (np:0<n) (tw:t≤W.card)
 (sp:0<s) (ss:s≤1):
 PairMean (univ:Finset (Fin w ↪ Fin n)) (rowsAt t W) t (tick s) 2 (rate n t W s) :=
 to_mean np ((half_pos sp).trans_le (tick_large sp.le ss))
  (fun Y _=>rows_mean hn tw sp.le ss Y)
theorem tiles_pairs (hn:w≤n) (np:0<n) (large:4*t≤n) (tw:t≤W.card)
 (sp:0<s) (ss:s≤1):
 PairMean (univ:Finset (Fin w ↪ Fin n)) (tilesAt W) t (tick s)
  (2*gain w t) (rate n t W s) :=
 to_mean np ((half_pos sp).trans_le (tick_large sp.le ss))
  (fun _ m=>tiles_mean hn large tw sp.le ss m)
end
end Designs.Cut
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier
variable {A:Family n t} {e:Face n t} {Y:Finset (Fin n)}
 {M:Finset (Finset (Fin n))} {D J:ℕ} {c β:ℝ}
theorem Counts.upper_star (h:Counts G b a δ) (sub:A⊆G)
 (le:t≤b) (hn:t≤n) (dl:δ≤1) (ap:0<a):StarBound A a := by
 intro Y m
 have q := (h.stars (mem_filter.mp m).2 le hn).2
 have one:(1:ℝ)≤(t-Y.card).factorial := by exact_mod_cast Nat.factorial_pos _
 have l:((starRows A Y).card:ℝ)≤degree G Y := Nat.cast_le.mpr (degree_mono sub Y)
 exact ((l.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) one)).trans q).trans
  (mul_le_mul_of_nonneg_right (by linarith only [dl]) (by positivity))
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier
variable {A:Family n t} {e:Face n t} {Y:Finset (Fin n)}
 {M:Finset (Finset (Fin n))} {D J:ℕ} {c β:ℝ}
def Supply (A:Family n t) (b:ℕ) (a ε:ℝ) (e:Face n t) :=
 ∀{ι:Type} [DecidableEq ι] [Fintype ι] {P:Finset (Finset ι)}
  {U V:Finset ι} {z:ι→Fin n},
  (∀E∈P,E.card=t)→Set.InjOn z ↑U→U.image z=e.val→
  U⊆V→V.card≤b→(1-ε)*expected n P V U a≤(placements A P V U z).card
end
end Designs.Pattern
end
end
section
section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section
variable {n N t k m:ℕ} {h:n≤N} {U:Finset (Fin n)} {c:Face n t→ℕ}
 {V W:Family n t}
def place (f:Fin n ↪ Fin N) (k:ℕ):Face n k ↪ Face N k where
 toFun T := ⟨T.val.map f,by rw [card_map,T.property]⟩
 inj' := fun _ _ eq=>Subtype.ext (map_inj.mp (congrArg Subtype.val eq))
theorem place_tile (f:Fin n ↪ Fin N) (t:ℕ) (U:Finset (Fin n)):
 tile t (U.map f)=(tile t U).map (place f t) := by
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
variable {ι:Type} {F:Family N k} {f:ι→(Fin n ↪ Fin N)}
end
end Designs.Signed
end
end
section
section
namespace Designs.Trials
open Finset
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
open Signed
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
def copies (t:ℕ) (f:Fin w ↪ Fin n) := tile t (points univ f)
end
end Designs.Trials
end
end
section
section
namespace Designs.Trials
open Finset
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
open Signed
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
variable {budget σ:ℝ}
def DisjointCopies (t:ℕ) (I:Finset (Fin w ↪ Fin n)) :=
 ∀i∈I,∀j∈I,i≠j→Disjoint (copies t i) (copies t j)
def atTile (t:ℕ) (U:Finset (Fin w)) (i:Fin w ↪ Fin n) :=
 (tile t U).map (place i t)
def Robust (U:Finset (Fin w)) (budget:ℝ)
    (R:Finset (Family n t)→Family n t→Prop) (Y:Finset (Fin w ↪ Fin n)) :=
 ∀V⊆Y,DisjointCopies t V→((Y \ V).card:ℝ)≤budget→
  ∃S⊆V,R (S.image (atTile t U)) (S.biUnion (atTile t U))
end
end Designs.Trials
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier
variable {A:Family n t} {e:Face n t} {Y:Finset (Fin n)}
 {M:Finset (Finset (Fin n))} {D J:ℕ} {c β:ℝ}
open Trials Signed
variable {w:ℕ} {R:Finset (Fin w)} {X S:Finset (Fin w ↪ Fin n)}
theorem union_sample (t:ℕ) (R:Finset (Fin w)) (S:Finset (Fin w ↪ Fin n)):
 S.biUnion (atTile t R)=sample t (points R) S := by
 ext e
 constructor
 ·intro m
  obtain ⟨f,h,u⟩ := mem_biUnion.mp m
  rw [atTile,←place_tile] at u
  exact mem_filter.mpr ⟨mem_univ _,f,h,(mem_filter.mp u).2⟩
 intro m
 obtain ⟨i,f,h,u⟩ := mem_filter.mp m
 refine mem_biUnion.mpr ⟨f,h,?_⟩
 rw [atTile,←place_tile]
 exact mem_filter.mpr ⟨i,u⟩
theorem initial_damage (t:ℕ) (R:Finset (Fin w)) (S X:Finset (Fin w ↪ Fin n)):
 (sample t (points R) X \ sample t (points R) S).card≤(X \ S).card*R.card.choose t := by
 have q:sample t (points R) X \ sample t (points R) S⊆
  (X \ S).biUnion (atTile t R) := by
  rw [union_sample]
  intro e m
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  obtain ⟨i,f,u,h⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨i,f,mem_sdiff.mpr ⟨u,fun v=>b (mem_filter.mpr ⟨i,f,v,h⟩)⟩,h⟩
 have c (f:Fin w ↪ Fin n):(atTile t R f).card=R.card.choose t := by
  rw [atTile,card_map]
  have l:(tile t R).card=(R.powersetCard t).card := by
   apply card_bij (fun e _=>e.val)
   ·exact fun e m=>mem_powersetCard.mpr ⟨(mem_filter.mp m).2,e.property⟩
   ·exact fun _ _ _ _ h=>Subtype.ext h
   intro Y h
   obtain ⟨i,y⟩ := mem_powersetCard.mp h
   exact ⟨⟨Y,y⟩,mem_filter.mpr ⟨mem_univ _,i⟩,rfl⟩
  rw [l,card_powersetCard]
 exact ((card_le_card q).trans card_biUnion_le).trans_eq
  (by simp only [c,sum_const,Nat.nsmul_eq_mul])
end
end Designs.Pattern
end
end
section
section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A X:Finset α} {J U V:Finset ι} {f:α→ℝ}
 {p a s δ C u ε ξ:ℝ} {n t:ℕ}
variable {I H Y Z:Site n} {B D:Finset (Site n)}
 {R:α→Site n→ℝ} {w:ℕ} {W:Finset (Fin w)}
open Poisson Signed
theorem sample_degree (t:ℕ) (W:Finset (Fin w)) (X:Finset (Fin w ↪ Fin n))
 (Y:Site n):
 (degree (sample t (points W) X) Y:ℝ)≤∑i∈X,rowsAt t W i Y := by
 have s:(sample t (points W) X).filter (fun e=>Y⊆e.val)⊆
  X.biUnion fun f=>(tile t (points W f)).filter fun e=>Y⊆e.val := by
  intro e m
  obtain ⟨m,v⟩ := mem_filter.mp m
  obtain ⟨a,f,b,u⟩ := mem_filter.mp m
  exact mem_biUnion.mpr ⟨f,b,mem_filter.mpr ⟨mem_filter.mpr ⟨a,u⟩,v⟩⟩
 unfold rowsAt degree
 exact_mod_cast (card_le_card s).trans card_biUnion_le
def LowerPairs (t:ℕ) (W:Finset (Fin w)) (a ξ:ℝ) (X:Finset (Fin w ↪ Fin n)) :=
 Mixing t a (4*gain w t) ξ (fun Y=>∑f∈X,tilesAt W f Y)∧
 Mixing t a 4 ξ (fun Y=>degree (sample t (points W) X) Y)
theorem lower_pairs (tw:t≤W.card) (sp:0<s) (ss:s≤1)
 (xp:0<ξ) (ep:0<ε):
 ∀ᶠ n:ℕ in atTop,pr (univ:Finset (Fin w ↪ Fin n)) (rate n t W s)
  (fun X=>¬LowerPairs t W (tick s) ξ X)≤ε := by
 have ap := (half_pos sp).trans_le (tick_large sp.le ss)
 filter_upwards [simultaneous t ap (by positivity:(0:ℝ)<(2^w:ℝ)^3) xp (half_pos ep),
  eventually_ge_atTop w,eventually_gt_atTop 0,eventually_ge_atTop (4*t)] with n ok hn np large
 have rp := rate_nonneg n t W sp.le
 have rs := rate_le n t W s
 have a := ok (cuts (tilesAt W)) univ _ rp rs
  (fun I _ B _ D _ f _=>bounded_tiles W I B D f)
 have b := ok (cuts (rowsAt t W)) univ _ rp rs
  (fun I _ B _ D _ f _=>bounded_rows t W I B D f)
 rw [pr_split _ _ _ (Excess (cuts (tilesAt W)) univ t (rate n t W s) (tick s) ξ)]
 apply le_trans _ (le_of_eq (add_halves ε))
 refine add_le_add (le_trans (pr_mono rp rs ?_) a) (le_trans (pr_mono rp rs ?_) b)
 ·exact fun _ _ h=>h.2
 intro X _ h
 by_contra no
 apply h.1
 have gp := zero_le_one.trans (gain_one w t)
 have tile := mixing ap (mul_nonneg zero_le_two gp) xp.le
  (tiles_pairs hn np large tw sp ss) h.2
 have row := mixing ap zero_le_two xp.le (rows_pairs hn np tw sp ss) no
 rw [show (2:ℝ)*(2*gain w t)=4*gain w t by ring] at tile
 rw [show (2:ℝ)*2=4 by norm_num] at row
 exact ⟨tile,row.mono (sample_degree t W X)⟩
end
end Designs.Cut
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier Draw Cut
variable {A:Family n t} {e e' u:Face n t} {H I Y W:Site n}
 {R:Finset (Finset ι)} {ξ:ℝ}
def present (G:Family n t) (Y W:Site n) :=
 G.filter fun e=>e.val⊆W∧¬e.val⊆Y
def weight (G:Family n t) (a:ℝ) (Y W:Site n) :=
 (a⁻¹)^(present G Y W).card
def fulfilled (G:Family n t) (V U:Finset ι) (f:ι→Fin n) :=
 (req (V.powersetCard t) V U).filter fun E=>E.image f∈G.image Subtype.val
theorem fulfilled_size (sub:U⊆V) (h:Set.InjOn f ↑V):
 (fulfilled G V U f).card=(present G (U.image f) (V.image f)).card := by
 apply card_bij (fun E m=>(⟨E.image f,by
  have a := (mem_filter.mp (mem_filter.mp m).1).1
  obtain ⟨i,q⟩ := mem_powersetCard.mp a
  rw [card_image_of_injOn (h.mono (coe_subset.mpr i)),q]⟩:Face n t))
 ·intro E m
  obtain ⟨r,g⟩ := mem_filter.mp m
  obtain ⟨_,i,j⟩ := mem_filter.mp r
  obtain ⟨e,l,q⟩ := mem_image.mp g
  apply mem_filter.mpr
  refine ⟨?_,image_mono f i,fun d=>j ((image_subset_image_iff_of_injOn h i sub).mp d)⟩
  exact (show e=(⟨E.image f,by
   rw [←q,e.property]⟩:Face n t)
   from Subtype.ext q)▸l
 ·intro E m F j a
  exact (image_eq_image_iff_of_injOn h (mem_filter.mp (mem_filter.mp m).1).2.1
   (mem_filter.mp (mem_filter.mp j).1).2.1).mp (congrArg Subtype.val a)
 intro e m
 obtain ⟨g,i,d⟩ := mem_filter.mp m
 obtain ⟨E,p,q⟩ := lift_row h i
 have r:E∈req (V.powersetCard t) V U :=
  mem_filter.mpr ⟨p,(mem_powersetCard.mp p).1,fun j=>d (q▸image_mono f j)⟩
 exact ⟨E,mem_filter.mpr ⟨r,mem_image.mpr ⟨e,g,q.symm⟩⟩,Subtype.ext q⟩
theorem req_self (sub:R⊆req P V U):req R V U=R := by
 ext E
 exact mem_filter.trans (and_iff_left_of_imp fun i=>(mem_filter.mp (sub i)).2)
variable [Fintype ι]
theorem fulfilled_placement (m:f∈placements G P V U z):
 f∈placements G (fulfilled G V U f) V U z := by
 obtain ⟨h,r,_⟩ := mem_placements.mp m
 exact mem_placements.mpr ⟨h,r,fun _ a=>(mem_filter.mp (mem_filter.mp a).1).2⟩
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier Draw Cut
variable {A:Family n t} {e e' u:Face n t} {H I Y W:Site n}
 {R:Finset (Finset ι)} {ξ:ℝ}
def momentBound (b:ℕ):ℝ := 2^(2^b:ℕ)*2
theorem momentBound_pos (b:ℕ):0< momentBound b := by unfold momentBound;positivity
variable [Fintype ι]
theorem Counts.weight_moment (cnt:Counts G b a δ) (ap:0<a) (dl:δ≤1)
 (sub:U⊆V) (bv:V.card≤b) (hz:Set.InjOn z ↑U):
 ∑f∈placements G ∅ V U z,weight G a (U.image z) (V.image f)≤
  momentBound b*n^(V.card-U.card) := by
 let F := placements G ∅ V U z
 let T := req (V.powersetCard t) V U
 let g := fulfilled G V U
 have s (f:ι→Fin n) (_:f∈F):g f∈T.powerset :=
  mem_powerset.mpr (filter_subset _ _)
 have cost (R) (m:R∈T.powerset):
  ∑f∈F with g f=R,weight G a (U.image z) (V.image f)≤
   2*(n:ℝ)^(V.card-U.card) := by
  have q := mem_powerset.mp m
  have sz (E) (h:E∈R) := (mem_powersetCard.mp (mem_filter.mp (q h)).1).2
  have up := (cnt sz hz sub bv).2
  rw [expected,req_self q] at up
  have inc:F.filter (fun f=>g f=R)⊆placements G R V U z := by
   intro f k
   obtain ⟨i,rfl⟩ := mem_filter.mp k
   exact fulfilled_placement i
  calc
   _=∑_f∈F with g _f=R,(a⁻¹)^R.card := by
    apply sum_congr rfl
    intro f h
    obtain ⟨i,rfl⟩ := mem_filter.mp h
    obtain ⟨inj,fixed,_⟩ := mem_placements.mp i
    rw [weight,image_congr (show ∀j∈U,z j=f j from
     fun j h=>(fixed j (Or.inl h)).symm),←fulfilled_size sub inj]
   _≤((1+δ)*(a^R.card*n^(V.card-U.card)))*(a⁻¹)^R.card := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card inc)).trans up)
     (by positivity)
   _=(1+δ)*n^(V.card-U.card) := by rw [inv_pow];field_simp
   _≤_ := mul_le_mul_of_nonneg_right (by linarith only [dl]) (by positivity)
 rw [←sum_fiberwise_of_maps_to (g := g) s]
 apply le_trans (sum_le_sum cost)
 have j:T.card≤2^b := (card_le_card
  (show T⊆V.powerset from fun _ m=>mem_powerset.mpr (mem_filter.mp m).2.1)).trans
    (by rw [card_powerset];exact Nat.pow_le_pow_right (by decide) bv)
 rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,momentBound,←mul_assoc]
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) j) zero_le_two) (by positivity)
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier Draw Cut
variable {A:Family n t} {e e' u:Face n t} {H I Y W:Site n}
 {R:Finset (Finset ι)} {ξ:ℝ}
theorem read_values [Fintype ι] (m:f∈readings V Y z):
 V.image f=Y∧∀i∉V,f i=z i := (mem_filter.mp m).2
theorem place_superset (s:H⊆Y) (q:H⊆W) (sz:Y.card=W.card)
 (G:Family n t):
 ∃f∈placements G ∅ Y H id,Y.image f=W := by
 have sz':(Y \ H).card=(W \ H).card := by
  rw [card_sdiff_of_subset s,card_sdiff_of_subset q,sz]
 obtain ⟨f,h⟩ := card_pos.mp ((Nat.factorial_pos _).trans_eq
  (readings_card sz' (id:Fin n→Fin n)).symm)
 obtain ⟨d,r⟩ := read_values h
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
 exact ⟨f,mem_placements.mpr ⟨card_image_iff.mp (by rw [fW,sz]),fix,
  fun _ m=>(notMem_empty _ (mem_filter.mp m).1).elim⟩,fW⟩
theorem Counts.extension_moment (cnt:Counts G b a δ) (ap:0<a) (dl:δ≤1)
 {d:ℕ} {T:Finset (Site n)} (bv:H.card+d≤b) (hn:b≤n)
 (inc:∀W∈T,H⊆W∧W.card=H.card+d):
 ∑W∈T,weight G a H W≤ momentBound b*n^d := by
 obtain ⟨Y,s,_,eq⟩ := exists_subsuperset_card_eq (subset_univ H) (Nat.le_add_right H.card d)
  (by simpa using bv.trans hn:H.card+d≤(univ:Finset (Fin n)).card)
 have lim := cnt.weight_moment ap dl s (eq.trans_le bv)
  (Function.injective_id.injOn (s := (↑H:Set (Fin n))))
 rw [image_id,eq,Nat.add_sub_cancel_left] at lim
 apply le_trans _ lim
 apply Polymer.mass_bound (fun _ _=>by unfold weight;positivity) (fun f=>Y.image f)
 intro W m
 obtain ⟨i,l⟩ := inc W m
 obtain ⟨f,k,q⟩ := place_superset s i (eq.trans l.symm) G
 exact ⟨f,k,q,by rw [q]⟩
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier Draw Cut
variable {A:Family n t} {e e' u:Face n t} {H I Y W:Site n}
 {R:Finset (Finset ι)} {ξ:ℝ}
def mixed (G:Family n t) (Y W:Site n) :=
 G.filter fun e=>e.val⊆Y∪W∧¬e.val⊆Y∧¬e.val⊆W
def penalty (G:Family n t) (a:ℝ) (Y W:Site n) := (a⁻¹)^(mixed G Y W).card
theorem mixed_sub (i:Y⊆H) (q:H∩W⊆Y):
 mixed G Y W⊆present G H (H∪W) := by
 intro e m
 obtain ⟨r,j,k,_⟩ := mem_filter.mp m
 refine mem_filter.mpr ⟨r,j.trans (union_subset_union i (Subset.refl W)),?_⟩
 intro h
 apply k
 intro x u
 exact (mem_union.mp (j u)).elim id fun w=>q (mem_inter.mpr ⟨h u,w⟩)
theorem mixed_disjoint (q:Y∩H⊆W):
 Disjoint (mixed G Y W) (mixed G H W) := by
 apply disjoint_left.mpr
 intro e m m'
 obtain ⟨_,i,_,o⟩ := mem_filter.mp m
 apply o
 have k := subset_inter i (mem_filter.mp m').2.1
 rwa [←inter_union_distrib_right,union_eq_right.mpr q] at k
theorem mixed_joint (ap:0<a) (al:a≤1) (uG:u∈G)
 (l:I.card<t) (s:Y∩H=I) (i:Y∩u.val=I) (j:H∩u.val=I):
 penalty G a Y u.val*penalty G a H u.val≤
  a*weight G a (Y∪H) ((Y∪H)∪u.val) := by
 have iu:I⊆u.val := i▸inter_subset_right
 have h:(Y∪H)∩u.val=I := by rw [union_inter_distrib_right,i,j,union_idempotent]
 have dis := mixed_disjoint (G := G) (s.trans_le iu)
 have off:¬u.val⊆Y∪H := by
  intro inc
  rw [inter_eq_right.mpr inc] at h
  exact l.ne (h.symm▸u.property)
 have m:u∈present G (Y∪H) ((Y∪H)∪u.val) :=
  mem_filter.mpr ⟨uG,subset_union_right,off⟩
 have no:u∉mixed G Y u.val∪mixed G H u.val := by
  intro r
  rcases mem_union.mp r with r|r<;>exact (mem_filter.mp r).2.2.2 (Subset.refl _)
 have l₁ := mixed_sub (G := G) (subset_union_left (s₁ := Y) (s₂ := H))
  (h.trans_le (i▸inter_subset_left))
 have l₂ := mixed_sub (G := G) (subset_union_right (s₁ := Y) (s₂ := H))
  (h.trans_le (j▸inter_subset_left))
 have size := card_le_card (insert_subset m (union_subset l₁ l₂))
 rw [card_insert_of_notMem no,card_union_of_disjoint dis] at size
 have p := pow_le_pow_right₀ (one_le_inv₀ ap |>.mpr al) size
 apply le_trans _ (mul_le_mul_of_nonneg_left p ap.le)
 rw [pow_succ,pow_add,mul_left_comm,mul_inv_cancel₀ ap.ne',mul_one]
 rfl
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier Draw Cut
variable {A:Family n t} {e e' u:Face n t} {H I Y W:Site n}
 {R:Finset (Finset ι)} {ξ:ℝ}
def interaction (G:Family n t) (a:ℝ) (I:Site n) (e u:Face n t) :=
 if e.val∩u.val=I then penalty G a e.val u.val else 0
theorem interaction_nn (ap:0<a) (e u:Face n t):0≤ interaction G a I e u := by
 unfold interaction penalty
 split<;>positivity
def codegree (G:Family n t) (a:ℝ) (I:Site n) (e e':Face n t) :=
 ∑u∈G,interaction G a I e u*interaction G a I e' u
theorem add_row_inj (m:H∩e.val=I) (l:H∩e'.val=I)
 (eq:H∪e.val=H∪e'.val):e=e' := by
 have r (W:Site n) (m:H∩W=I):(H∪W) \ H∪I=W := by
  rw [←m]
  ext j
  constructor
  ·intro u
   rcases mem_union.mp u with p|p
   ·exact (mem_union.mp (mem_sdiff.mp p).1).resolve_left (mem_sdiff.mp p).2
   exact (mem_inter.mp p).2
  intro u
  by_cases i:j∈H
  ·exact mem_union_right _ (mem_inter.mpr ⟨i,u⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_right _ u,i⟩)
 exact Subtype.ext (by rw [←r e.val m,←r e'.val l,eq])
theorem Counts.codegree (cnt:Counts G b a δ) (ap:0<a) (al:a≤1) (dl:δ≤1)
 (big:3*t≤b) (hn:b≤n) (l:I.card<t) (s:e.val∩e'.val=I):
 codegree G a I e e'≤ momentBound b*reference t a I := by
 let H := e.val∪e'.val
 let T := G.filter fun u=>e.val∩u.val=I∧e'.val∩u.val=I
 let F := fun u:Face n t=>H∪u.val
 have meet (u) (m:u∈T):H∩u.val=I := by
  obtain ⟨_,i,j⟩ := mem_filter.mp m
  rw [show H=e.val∪e'.val from rfl,union_inter_distrib_right,i,j,union_idempotent]
 have inj:Set.InjOn F ↑T := fun _ m _ m'=>add_row_inj (meet _ m) (meet _ m')
 have size (W) (m:W∈T.image F):H⊆W∧W.card=H.card+(t-I.card) := by
  obtain ⟨u,h,rfl⟩ := mem_image.mp m
  refine ⟨subset_union_left,?_⟩
  have d := card_union_add_card_inter H u.val
  rw [meet _ h,u.property] at d
  unfold F
  omega
 have big':H.card+(t-I.card)≤b := by
  have v:H.card≤t+t := (card_union_le _ _).trans (by rw [e.property,e'.property])
  omega
 have lim := cnt.extension_moment ap dl big' hn size
 rw [sum_image inj] at lim
 calc
  _≤∑u∈T,a*weight G a H (F u) := by
   rw [Pattern.codegree]
   unfold T
   rw [sum_filter]
   apply sum_le_sum
   intro u m
   by_cases i:e.val∩u.val=I
   ·by_cases j:e'.val∩u.val=I
    ·simp only [interaction,i,j,ite_true,true_and]
     exact mixed_joint ap al m l s i j
    simp [interaction,j]
   simp [interaction,i]
  _≤_ := by
   rw [←mul_sum,reference]
   exact (mul_le_mul_of_nonneg_left lim ap.le).trans_eq (by ring)
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier Draw Cut
variable {A:Family n t} {e e' u:Face n t} {H I Y W:Site n}
 {R:Finset (Finset ι)} {ξ:ℝ}
def maxPenalty (t:ℕ) (a:ℝ) := (a⁻¹)^(2^(t+t):ℕ)
theorem penalty_le (ap:0<a) (al:a≤1) (e u:Face n t):
 penalty G a e.val u.val≤ maxPenalty t a := by
 apply pow_le_pow_right₀ ((one_le_inv₀ ap).mpr al)
 have inc:mixed G e.val u.val⊆Signed.tile t (e.val∪u.val) :=
  fun _ m=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩
 apply (card_le_card inc).trans
 rw [Signed.tile_size]
 exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide)
  ((card_union_le _ _).trans_eq (by rw [e.property,u.property])))
theorem interaction_bound (ap:0<a) (al:a≤1) (e u:Face n t):
 interaction G a I e u≤ maxPenalty t a := by
 unfold interaction
 split
 ·exact penalty_le ap al _ _
 unfold maxPenalty;positivity
theorem codegree_crude (ap:0<a) (al:a≤1) (l:I.card<t) (e e':Face n t):
 codegree G a I e e'≤n^(t-I.card)*(maxPenalty t a)^2 := by
 have np:0≤ maxPenalty t a := by unfold maxPenalty;positivity
 have c := full_degree_le (⟨I,rfl⟩:Face n I.card) l.le
 calc
  _≤∑_∈G.filter (fun u=>I⊆u.val),(maxPenalty t a)^2 := by
   rw [codegree,sum_filter]
   apply sum_le_sum
   intro u _
   by_cases q:I⊆u.val
   ·rw [if_pos q,sq]
    exact mul_le_mul (interaction_bound ap al _ _) (interaction_bound ap al _ _)
     (interaction_nn ap _ _) np
   have j:e.val∩u.val≠I := fun a=>q (a▸inter_subset_right)
   simp [interaction,j,q]
  _≤_ := by
   rw [sum_const,nsmul_eq_mul]
   exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (degree_mono (subset_univ G) I).trans c) (sq_nonneg _)
theorem overlaps (l:I.card<t) (A:Family n t) (common:∀e∈A,I⊆e.val)
 (m:e∈A):
 (A.filter fun e'=>e.val∩e'.val≠I).card≤t*n^(t-I.card-1) := by
 let F (x:Fin n) := (univ:Family n t).filter fun e'=>insert x I⊆e'.val
 have inc:(A.filter fun e'=>e.val∩e'.val≠I)⊆(e.val \ I).biUnion F := by
  intro u h
  obtain ⟨i,o⟩ := mem_filter.mp h
  obtain ⟨x,a,b⟩ := not_subset.mp (show ¬e.val∩u.val⊆I from
   fun q=>o (Subset.antisymm q (subset_inter (common _ m) (common _ i))))
  exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨(mem_inter.mp a).1,b⟩,
   mem_filter.mpr ⟨mem_univ _,insert_subset (mem_inter.mp a).2 (common _ i)⟩⟩
 have each (x) (h:x∈e.val \ I):(F x).card≤n^(t-I.card-1) := by
  rw [Nat.sub_sub]
  exact full_degree_le (⟨insert x I,card_insert_of_notMem (mem_sdiff.mp h).2⟩:
   Face n (I.card+1)) l
 apply ((card_le_card inc).trans card_biUnion_le).trans
 apply (sum_le_sum each).trans
 rw [sum_const,Nat.nsmul_eq_mul]
 exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans_eq e.property)
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier Draw Cut
variable {A:Family n t} {e e' u:Face n t} {H I Y W:Site n}
 {R:Finset (Finset ι)} {ξ:ℝ}
variable {w:Face n t→ℝ} {D:Family n t} {η r:ℝ}
theorem overlap_small (t:ℕ) (ap:0<a) (ep:0<η):
 ∀ᶠ n:ℕ in atTop,∀I:Site n,I.card<t→
 t*(n:ℝ)^(t-I.card-1)*((n:ℝ)^(t-I.card)*(maxPenalty t a)^2)≤
   η*(reference t a I)^2 := by
 obtain ⟨N,h⟩ := exists_nat_gt ((t:ℝ)*(maxPenalty t a)^2/(η*a^2))
 filter_upwards [eventually_ge_atTop N] with n hn
 intro I i
 have lim := (div_le_iff₀ (by positivity:0<η*a^2)).mp (h.le.trans (Nat.cast_le.mpr hn))
 have x := mul_le_mul_of_nonneg_right lim (by positivity:
  0≤(n:ℝ)^(t-I.card-1)*n^(t-I.card))
 have q:(n:ℝ)*n^(t-I.card-1)=(n:ℝ)^(t-I.card) := by
  rw [←pow_succ',Nat.sub_add_cancel (by omega)]
 unfold reference
 calc
  _=(t:ℝ)*(maxPenalty t a)^2*(n^(t-I.card-1)*n^(t-I.card)) := by ring
  _≤_ := x.trans_eq (by
   rw [show (n:ℝ)*(η*a^2)*(n^(t-I.card-1)*n^(t-I.card))=
    η*a^2*(n*n^(t-I.card-1))*n^(t-I.card) by ring,q]
   ring)
def CostBound (G:Family n t) (b:ℕ) (a η:ℝ) :=
 ∀I:Site n,I.card<t→∀A:Family n t,(∀e∈A,I⊆e.val)→
 ∀w:Face n t→ℝ,(∀e∈A,0≤w e∧w e≤1)→∀e∈A,
  ∑j∈A,w j*codegree G a I e j≤
   momentBound b*reference t a I*mass w A+η*(reference t a I)^2
theorem moment_control (t:ℕ) (big:3*t≤b) (ap:0<a) (al:a≤1)
 (dl:δ≤1) (ep:0<η):
 ∀ᶠ n:ℕ in atTop,∀G:Family n t,Counts G b a δ→ CostBound G b a η := by
 filter_upwards [eventually_ge_atTop b,overlap_small t ap ep] with n hn small
 intro G cnt I l A inc w val e m
 let y:ℝ := (n:ℝ)^(t-I.card)*(maxPenalty t a)^2
 let z := momentBound b*reference t a I
 have yp:0≤y := by unfold y;positivity
 have zp:0≤z := by unfold z momentBound reference;positivity
 have per (j) (h:j∈A):w j*codegree G a I e j≤z*w j+
  (if e.val∩j.val≠I then y else 0) := by
  by_cases s:e.val∩j.val=I
  ·rw [if_neg (not_not.mpr s),add_zero,mul_comm z]
   exact mul_le_mul_of_nonneg_left (cnt.codegree ap al dl big hn l s) (val j h).1
  rw [if_pos s]
  exact ((mul_le_mul_of_nonneg_left (codegree_crude ap al l e j)
   (val j h).1).trans (mul_le_of_le_one_left yp (val j h).2)).trans
     (le_add_of_nonneg_left (mul_nonneg zp (val j h).1))
 apply (sum_le_sum per).trans
 rw [sum_add_distrib,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul]
 apply add_le_add le_rfl
 exact (mul_le_mul_of_nonneg_right (by exact_mod_cast overlaps l A inc m:
  ((A.filter fun j=>e.val∩j.val≠I).card:ℝ)≤t*(n:ℝ)^(t-I.card-1)) yp).trans
    (small I l)
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier Draw Cut
variable {A:Family n t} {e e' u:Face n t} {H I Y W:Site n}
 {R:Finset (Finset ι)} {ξ:ℝ}
variable {w:Face n t→ℝ} {D:Family n t} {η r:ℝ}
theorem sum_square (G:Family n t) (A:Family n t) (w:Face n t→ℝ) (I:Site n)
 (a:ℝ):
 ∑u∈G,(∑e∈A,w e*interaction G a I e u)^2=
  ∑e∈A,w e*∑j∈A,w j*codegree G a I e j := by
 simp only [sq,sum_mul_sum]
 simp only [codegree,mul_sum]
 rw [sum_comm]
 apply sum_congr rfl
 intro e _
 rw [sum_comm]
 apply sum_congr rfl
 intro j _
 apply sum_congr rfl
 intro u _
 ring
theorem CostBound.cauchy (h:CostBound G b a η) (l:I.card<t) (sub:D⊆G)
 (inc:∀e∈A,I⊆e.val) (val:∀e∈A,0≤w e∧w e≤1):
 (∑e∈A,w e*∑u∈D,interaction G a I e u)^2≤
   D.card*(mass w A*(momentBound b*reference t a I*mass w A+
    η*(reference t a I)^2)) := by
 let f := fun u=>∑e∈A,w e*interaction G a I e u
 have cs := sum_mul_sq_le_sq_mul_sq D (fun _=>(1:ℝ)) f
 simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
 simp only [mul_sum (s := D)]
 rw [sum_comm]
 apply cs.trans
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>sq_nonneg (f _)))
 unfold f
 rw [sum_square,mass,sum_mul]
 exact sum_le_sum fun i m=>mul_le_mul_of_nonneg_left (h I l A inc w val _ m) (val i m).1
theorem square_estimate {d x y z M:ℝ} (dp:0≤d) (xp:0≤x) (yp:0≤y)
 (rp:0<r) (up:0<ξ) (small:M*y≤r^2*d)
 (cs:z^2≤y*(x*(M*d*x+2*r*ξ*d^2))):
 z≤d*(r*x+ξ*y) := by
 have q:z^2≤(d*(r*x+ξ*y))^2 := by
  apply cs.trans
  linarith only [mul_le_mul_of_nonneg_right small (show 0≤d*x^2 by positivity),
   sq_nonneg (d*ξ*y)]
 by_contra! ne
 exact (pow_lt_pow_left₀ ne (by positivity) (by decide:2≠0)).not_ge q
theorem CostBound.rows (h:CostBound G b a (2*r*ξ)) (ap:0<a)
 (rp:0<r) (up:0<ξ) (l:I.card<t) (sub:D⊆G)
 (inc:∀e∈A,I⊆e.val) (val:∀e∈A,0≤w e∧w e≤1)
 (small:momentBound b*D.card≤r^2*reference t a I):
 ∑e∈A,w e*∑u∈D,interaction G a I e u≤
  reference t a I*(r*mass w A+ξ*D.card) := by
 exact square_estimate (by unfold reference;positivity)
  (sum_nonneg fun i m=>(val i m).1) (Nat.cast_nonneg _) rp up small
  (h.cauchy l sub inc val)
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier Draw Cut
variable {A:Family n t} {e e' u:Face n t} {H I Y W:Site n}
 {R:Finset (Finset ι)} {ξ:ℝ}
variable {w:Face n t→ℝ} {D:Family n t} {η r:ℝ}
variable [Fintype ι] {T:Finset (ι→Fin n)}
theorem placement_labels
 (h:∀f∈T,Fits G P V U z f) (W:Site n):
 (T.filter (fun f=>V.image f=W)).card≤V.card.factorial := by
 rcases (T.filter (fun f=>V.image f=W)).eq_empty_or_nonempty with q|⟨f,m⟩
 ·simp [q]
 obtain ⟨j,rfl⟩ := mem_filter.mp m
 have sz:V.card=(V.image f).card := (card_image_of_injOn (h f j).1).symm
 rw [←readings_card sz z]
 apply card_le_card
 intro g y
 obtain ⟨q,i⟩ := mem_filter.mp y
 exact mem_filter.mpr ⟨mem_univ _,i,fun k no=>(h g q).2.1 k (Or.inr no)⟩
theorem Counts.image_weights (cnt:Counts G b a δ) (ap:0<a) (dl:δ≤1)
 (hn:b≤n) (bv:V.card≤b)
 (h:∀f∈T,Fits G P V U z f) (i:∀f∈T,H⊆V.image f)
 (ne:T.Nonempty):
 ∑f∈T,weight G a H (V.image f)≤
  b.factorial*(momentBound b*n^(V.card-H.card)) := by
 obtain ⟨u,m⟩ := ne
 have v:H.card≤V.card := (card_le_card (i _ m)).trans card_image_le
 let S := T.image fun f=>V.image f
 have inc (W) (l:W∈S):H⊆W∧W.card=H.card+(V.card-H.card) := by
  obtain ⟨f,p,rfl⟩ := mem_image.mp l
  exact ⟨i _ p,(card_image_of_injOn (h f p).1).trans (Nat.add_sub_of_le v).symm⟩
 have bound := cnt.extension_moment ap dl (by rw [Nat.add_sub_of_le v];exact bv) hn inc
 apply le_trans _ (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg b.factorial))
 rw [←sum_fiberwise_of_maps_to (g := fun f=>V.image f) (t := S)
  (fun _ j=>mem_image_of_mem _ j),mul_sum]
 apply sum_le_sum
 intro W _
 calc
  _=∑_f∈T with V.image _f=W,weight G a H W := by
   exact sum_congr rfl fun _ q=>by rw [(mem_filter.mp q).2]
  _≤_ := by
   rw [sum_const,nsmul_eq_mul]
   exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((placement_labels h W).trans (Nat.factorial_le bv))) (by unfold weight;positivity)
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier Draw Cut
variable {A:Family n t} {e e' u:Face n t} {H I Y W:Site n}
 {R:Finset (Finset ι)} {ξ:ℝ}
variable {w:Face n t→ℝ} {D:Family n t} {η r:ℝ}
theorem Fits.required (v:Fits G P V U z f) (size:∀E∈P,E.card=t)
 (sub:U⊆V) (root:U.image z=e.val):
 (req P V U).card≤(present G e.val (V.image f)).card := by
 have q:req P V U⊆fulfilled G V U f := by
  intro E m
  obtain ⟨i,j,d⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨j,size _ i⟩,j,d⟩,v.2.2 _ m⟩
 have y:U.image f=e.val :=
  (image_congr (show ∀i∈U,f i=z i from fun i h=>v.2.1 i (Or.inl h))).trans root
 rw [←y,←fulfilled_size sub v.1]
 exact card_le_card q
theorem present_split (G:Family n t) (e u:Face n t) (W:Site n):
 (present G e.val W).card≤
   (present G (e.val∪u.val) W).card+(mixed G e.val u.val).card+1 := by
 have s:present G e.val W⊆
  insert u (present G (e.val∪u.val) W∪mixed G e.val u.val) := by
  intro v m
  obtain ⟨g,i,d⟩ := mem_filter.mp m
  by_cases sub:v.val⊆u.val
  ·exact mem_insert.mpr (Or.inl (Subtype.ext
    (eq_of_subset_of_card_le sub (by rw [u.property,v.property]))))
  apply mem_insert_of_mem
  by_cases both:v.val⊆e.val∪u.val
  ·exact mem_union_right _ (mem_filter.mpr ⟨g,both,d,sub⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨g,i,both⟩)
 exact ((card_le_card s).trans (card_insert_le _ _)).trans (Nat.add_le_add_right
  (card_union_le _ _) _)
theorem Fits.penalty (v:Fits G P V U z f) (size:∀E∈P,E.card=t)
 (sub:U⊆V) (root:U.image z=e.val) (u:Face n t)
 (ap:0<a) (al:a≤1):
 (a⁻¹)^(req P V U).card≤
   a⁻¹ *Pattern.penalty G a e.val u.val*weight G a (e.val∪u.val) (V.image f) := by
 apply (pow_le_pow_right₀ ((one_le_inv₀ ap).mpr al)
  ((v.required size sub root).trans (present_split G e u _))).trans_eq
 rw [weight,Pattern.penalty,pow_succ,pow_add]
 ring
def lossConstant (b:ℕ):ℝ := b.factorial*momentBound b
theorem lossConstant_pos (b:ℕ):0<lossConstant b :=
 mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos b)) (momentBound_pos b)
def influence (G:Family n t) (a:ℝ) (e u:Face n t) :=
 if e=u then 0 else penalty G a e.val u.val/reference t a (e.val∩u.val)
theorem influence_nn (ap:0<a) (e u:Face n t):0≤ influence G a e u := by
 unfold influence penalty reference
 split<;>positivity
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier Draw Cut
variable {A:Family n t} {e e' u:Face n t} {H I Y W:Site n}
 {R:Finset (Finset ι)} {ξ:ℝ}
variable {w:Face n t→ℝ} {D:Family n t} {η r:ℝ}
theorem loss_scale (ap:0<a) (np:0<n) (ne:e≠u)
 (sz:U.card=t) (room:(e.val∪u.val).card≤V.card):
 a^((req P V U).card)*(a⁻¹ *penalty G a e.val u.val*
   ((b.factorial:ℝ)*(momentBound b*n^(V.card-(e.val∪u.val).card))))=
   expected n P V U a*lossConstant b*influence G a e u := by
 have h := card_union_add_card_inter e.val u.val
 rw [e.property,u.property] at h
 have ge := (card_le_card (subset_union_left (s₁ := e.val) (s₂ := u.val))).trans_eq rfl
 rw [e.property] at ge
 have eq:V.card-U.card=(V.card-(e.val∪u.val).card)+(t-(e.val∩u.val).card) := by
  omega
 rw [expected,eq,pow_add,lossConstant,influence,if_neg ne,reference]
 have npos:(0:ℝ)<n := Nat.cast_pos.mpr np
 field_simp
variable [Fintype ι]
def involved (G:Family n t) (P:Finset (Finset ι)) (V U:Finset ι)
    (z:ι→Fin n) (e u:Face n t) :=
 (placements G P V U z).filter fun f=>e≠u∧u.val⊆V.image f
theorem Counts.one_loss (cnt:Counts G b a δ) (ap:0<a) (al:a≤1) (dl:δ≤1)
 (hn:b≤n) (np:0<n) (size:∀E∈P,E.card=t)
 (hz:Set.InjOn z ↑U) (root:U.image z=e.val) (sub:U⊆V) (bv:V.card≤b)
 (u:Face n t):
 ((involved G P V U z e u).card:ℝ)≤
   expected n P V U a*lossConstant b*influence G a e u := by
 let T := involved G P V U z e u
 rcases T.eq_empty_or_nonempty with q|ne
 ·rw [show involved G P V U z e u= ∅ from q,card_empty,Nat.cast_zero]
  exact mul_nonneg (mul_nonneg (by unfold expected;positivity) (lossConstant_pos _).le)
   (influence_nn ap _ _)
 have fits (f) (m:f∈T) := mem_placements.mp (mem_filter.mp m).1
 have inc (f) (m:f∈T):e.val∪u.val⊆V.image f := by
  have r:U.image f=e.val := (image_congr
   (show ∀i∈U,f i=z i from fun i h=>(fits _ m).2.1 i (Or.inl h))).trans root
  exact union_subset (r▸image_mono f sub) (mem_filter.mp m).2.2
 have tot := cnt.image_weights ap dl hn bv fits inc ne
 obtain ⟨f,m⟩ := ne
 have sz := (card_image_of_injOn hz).symm.trans ((congrArg card root).trans e.property)
 have room := (card_le_card (inc f m)).trans card_image_le
 have cost := sum_le_sum (fun f m=>(fits f m).penalty size sub root u ap al)
 rw [sum_const,nsmul_eq_mul,←mul_sum] at cost
 rw [←loss_scale ap np (mem_filter.mp m).2.1 sz room]
 apply le_trans _ (mul_le_mul_of_nonneg_left (cost.trans
  (mul_le_mul_of_nonneg_left tot (by unfold penalty;positivity))) (by positivity))
 rw [inv_pow,mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier Draw Cut
variable {A:Family n t} {e e' u:Face n t} {H I Y W:Site n}
 {R:Finset (Finset ι)} {ξ:ℝ}
variable {w:Face n t→ℝ} {D:Family n t} {η r:ℝ}
variable [Fintype ι]
theorem loss_cover (root:U.image z=e.val) (sub:U⊆V):
 placements G P V U z⊆placements A P V U z∪
  (G \ A).biUnion (involved G P V U z e) := by
 intro f m
 obtain ⟨inj,r,s⟩ := mem_placements.mp m
 by_cases h:∀E∈req P V U,E.image f∈A.image Subtype.val
 ·exact mem_union_left _ (mem_placements.mpr ⟨inj,r,h⟩)
 push Not at h
 obtain ⟨E,i,d⟩ := h
 obtain ⟨u,g,v⟩ := mem_image.mp (s _ i)
 obtain ⟨_,iv,no⟩ := mem_filter.mp i
 have neq:e≠u := by
  intro eq
  have a:U.image f=e.val :=
   (image_congr (show ∀j∈U,f j=z j from fun j p=>r j (Or.inl p))).trans root
  exact no ((image_subset_image_iff_of_injOn inj iv sub).mp
   (by rw [a,eq,v]))
 exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_sdiff.mpr ⟨g,fun j=>
  d (mem_image.mpr ⟨u,j,v⟩)⟩,mem_filter.mpr ⟨m,neq,by rw [v];exact image_mono f iv⟩⟩)
theorem Counts.total_loss (cnt:Counts G b a δ) (ap:0<a) (al:a≤1) (dl:δ≤1)
 (hn:b≤n) (np:0<n) (size:∀E∈P,E.card=t)
 (hz:Set.InjOn z ↑U) (root:U.image z=e.val) (sub:U⊆V) (bv:V.card≤b)
 (A:Family n t):
 ((placements G P V U z).card:ℝ)≤(placements A P V U z).card+
   expected n P V U a*lossConstant b*∑u∈G \ A,influence G a e u := by
 have s := loss_cover (G := G) (A := A) (P := P) root sub
 have c := ((card_le_card s).trans (card_union_le _ _)).trans
  (Nat.add_le_add_left card_biUnion_le _)
 apply le_trans (Nat.cast_le.mpr c)
 rw [Nat.cast_add,Nat.cast_sum,mul_sum]
 exact add_le_add le_rfl (sum_le_sum fun u _=>cnt.one_loss ap al dl hn np size hz root sub bv u)
omit [Fintype ι] [DecidableEq ι] in
theorem Counts.supply (cnt:Counts G b a δ) (ap:0<a) (al:a≤1) (dl:δ≤1)
 (hn:b≤n) (np:0<n)
 (low:δ+lossConstant b*∑u∈G \ A,influence G a e u≤ε):
 Supply A b a ε e := by
 intro ι _ _ P U V z size hz root sub bv
 have bound := (cnt size hz sub bv).1.trans
  (cnt.total_loss ap al dl hn np size hz root sub bv A)
 linarith only [bound,mul_le_mul_of_nonneg_left low
  (by unfold expected;positivity:0≤expected n P V U a)]
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier Draw Cut
variable {A:Family n t} {e e' u:Face n t} {H I Y W:Site n}
 {R:Finset (Finset ι)} {ξ:ℝ}
variable {w:Face n t→ℝ} {D:Family n t} {η r:ℝ}
def share (G:Family n t) (a:ℝ) (I:Site n) (e u:Face n t) :=
 if e.val∩u.val=I then influence G a e u else 0
theorem share_nn (ap:0<a) (I:Site n) (e u:Face n t):0≤ share G a I e u := by
 unfold share
 split
 ·exact influence_nn ap _ _
 exact le_rfl
theorem share_sum (G:Family n t) (a:ℝ) (e u:Face n t):
 ∑I∈lower n t,share G a I e u=influence G a e u := by
 by_cases h:e=u
 ·simp [share,influence,h]
 have l:(e.val∩u.val).card<t := by
  by_contra! g
  have i := eq_of_subset_of_card_le inter_subset_left (e.property.trans_le g)
  have j := eq_of_subset_of_card_le inter_subset_right (u.property.trans_le g)
  exact h (Subtype.ext (i.symm.trans j))
 have m:e.val∩u.val∈lower n t := mem_filter.mpr ⟨mem_univ _,l⟩
 simp [share,m]
theorem scale_share (l:I.card<t) (G:Family n t) (a:ℝ) (e u:Face n t):
 share G a I e u=interaction G a I e u/reference t a I := by
 by_cases eq:e.val∩u.val=I
 ·have ne:e≠u := by
   rintro rfl
   rw [inter_self] at eq
   exact l.ne ((congrArg card eq.symm).trans e.property)
  rw [share,interaction,if_pos eq,if_pos eq,influence,if_neg ne,eq]
 simp [share,interaction,eq]
def RowBound (G:Family n t) (b:ℕ) (a r ξ:ℝ) :=
 ∀I:Site n,I.card<t→∀A:Family n t,(∀e∈A,I⊆e.val)→
 ∀w:Face n t→ℝ,(∀e∈A,0≤w e∧w e≤1)→
 ∀D⊆G,momentBound b*D.card≤r^2*reference t a I→
  ∑e∈A,w e*∑u∈D,share G a I e u≤r*mass w A+ξ*D.card
theorem row_bound (t:ℕ) (big:3*t≤b) (ap:0<a) (al:a≤1) (dl:δ≤1)
 (rp:0<r) (up:0<ξ):
 ∀ᶠ n:ℕ in atTop,∀G:Family n t,Counts G b a δ→RowBound G b a r ξ := by
 filter_upwards [eventually_gt_atTop 0,
  moment_control t big ap al dl (mul_pos (mul_pos zero_lt_two rp) up)]
  with n np h
 intro G cnt I l A inc w val D sub small
 have q := (h G cnt).rows ap rp up l sub inc val small
 have pos:0<reference t a I := by unfold reference;positivity
 simp only [scale_share l,div_eq_mul_inv,←sum_mul,←mul_assoc]
 rw [←div_eq_mul_inv,div_le_iff₀' pos]
 exact q
end
end Designs.Pattern
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {E F:Finset α} {Y:Finset β} {d:α→ℝ} {R:β→Finset α}
theorem nonneg (h:∀i,0≤d i) (E:Finset α):0≤ mass d E :=
 sum_nonneg fun _ _=>h _
theorem mono (p:∀i,0≤d i) (s:E⊆F):mass d E≤ mass d F :=
 sum_le_sum_of_subset_of_nonneg s (fun i _ _=>p i)
theorem union_mass [DecidableEq α] (p:∀i,0≤d i) (E F:Finset α):
 mass d (E∪F)≤ mass d E+mass d F := by
 exact le_trans (le_add_of_nonneg_right (nonneg p (E∩F))) sum_union_inter.le
theorem many_mass [DecidableEq α] (p:∀i,0≤d i) (Y:Finset β) (R:β→Finset α):
 mass d (Y.biUnion R)≤∑j∈Y,mass d (R j) := by
 induction Y using Finset.induction_on with
 | empty=>simp [mass]
 | @insert x Y h ih=>
   rw [biUnion_insert,sum_insert h]
   exact (union_mass p _ _).trans (add_le_add le_rfl ih)
theorem cover_mass [DecidableEq α] (p:∀i,0≤d i) (sub:E⊆F∪Y.biUnion R):
 mass d E≤ mass d F+∑j∈Y,mass d (R j) :=
 ((mono p sub).trans (union_mass p _ _)).trans (add_le_add le_rfl (many_mass p _ _))
theorem switch (p:∀i,0≤d i) (g:α→Site n) (sz:∀e∈E,(g e).card≤t)
 (U:Finset (Site n)):
 ∑S∈U,mass d (E.filter fun e=>S⊆g e)≤2^t*mass d E := by
 unfold mass
 simp only [sum_filter]
 rw [sum_comm,mul_sum]
 apply sum_le_sum
 intro i m
 rw [←sum_filter,sum_const,nsmul_eq_mul]
 have l:U.filter (fun S=>S⊆g i)⊆(g i).powerset :=
  fun S h=>mem_powerset.mpr (mem_filter.mp h).2
 apply mul_le_mul_of_nonneg_right _ (p i)
 exact_mod_cast (card_le_card l).trans ((card_powerset _).trans_le
  (Nat.pow_le_pow_right (by decide) (sz i m)))
theorem sum_stars (p:∀e,0≤w e) (D:Family n t) (U:Finset (Site n)):
 ∑S∈U,mass w (starRows D S)≤2^t*mass w D := by
 have q := switch p Subtype.val (E := D) (t := t) (fun e _=>e.property.le) U
 exact q
def Nested (E:Finset α) (past:α→Finset β) :=
 ∀i∈E,∀j∈E,past i⊆past j∨past j⊆past i
theorem Nested.latest {past:α→Finset β} (h:Nested E past)
 (s:F⊆E) (ne:F.Nonempty):
 ∃i∈F,∀j∈F,past j⊆past i := by
 obtain ⟨i,m,v⟩ := exists_mem_eq_sup F ne (fun i=>(past i).card)
 refine ⟨i,m,?_⟩
 intro j l
 rcases h j (s l) i (s m) with q|q
 ·exact q
 have a:(past j).card≤(past i).card := v▸le_sup (f := fun i=>(past i).card) l
 exact (eq_of_subset_of_card_le q a).symm.subset
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
structure LowCosts (U:Finset (Site n)) (K:Site n→Family n t)
 (w:Face n t→ℝ) (v:Site n→ℝ) (a C ξ:ℝ):Prop where
 size:∀S∈U,mass w (K S)≤C*reference t a S
 heavy:∀S∈U,reference t a S≤C*mass w (starRows (K S) S)
 cross:∀T∈U,∀S:Site n,mass w (starRows (K T) S)≤C*v (S∪T)
 pairs:Mixing t a C ξ v
 prices:∀e,0≤w e
 values:∀I,0≤v I
 density:0<a
 pos:0<C
 error:0<ξ
 points:1≤n
structure LowRun (U:Finset (Site n)) (past:Site n→Finset (Site n))
 (D:Family n t) (K:Site n→Family n t) (w:Face n t→ℝ)
 (a:ℝ) (τ:ℕ→ℝ):Prop where
 low:U⊆lower n t
 chain:Nested U past
 inc:∀S∈U,past S⊆U
 fresh:∀S∈U,∀T∈past S,¬T⊆S
 trigger:∀S∈U,τ S.card*reference t a S≤
  mass w (starRows (D∪(past S).biUnion K) S)
 priority:∀S∈U,∀I⊂S,mass w (starRows ((past S).biUnion K) I)≤
  τ I.card*reference t a I
def prior (U:Finset (Site n)) (past:Site n→Finset (Site n)) (I:Site n) :=
 U.filter fun T=>I⊆T∧∃S∈U,I⊂S∧T∈past S
def above (U:Finset (Site n)) (I:Site n) := U.filter fun S=>I⊆S
theorem prior_sub:prior U past I⊆above U I := by
 intro T m
 obtain ⟨i,h,_⟩ := mem_filter.mp m
 exact mem_filter.mpr ⟨i,h⟩
theorem star_incl (h:A⊆G) (I:Site n):starRows A I⊆starRows G I :=
 fun _ m=>mem_filter.mpr ⟨h (mem_filter.mp m).1,(mem_filter.mp m).2⟩
theorem prior_star (S:Site n) (h:∀T∈prior U past I,T∈past S)
 (K:Site n→Family n t) (m:T∈prior U past I):
 starRows (K T) T⊆starRows (starRows ((past S).biUnion K) I) T := by
 intro e l
 obtain ⟨i,q⟩ := mem_filter.mp l
 exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨T,h T m,i⟩,
  (mem_filter.mp m).2.1.trans q⟩,q⟩
theorem LowRun.last (h:LowRun U past D K w a τ) (ne:(prior U past I).Nonempty):
 ∃S∈U,I⊂S∧∀T∈prior U past I,T∈past S := by
 let F := U.filter fun S=>I⊂S
 obtain ⟨T,m⟩ := ne
 obtain ⟨Y,q,l,_⟩ := (mem_filter.mp m).2.2
 have f:F.Nonempty := ⟨Y,mem_filter.mpr ⟨q,l⟩⟩
 obtain ⟨S,j,top⟩ := h.chain.latest (filter_subset _ _) f
 refine ⟨S,(mem_filter.mp j).1,(mem_filter.mp j).2,?_⟩
 intro T m
 obtain ⟨Y,q,l,e⟩ := (mem_filter.mp m).2.2
 exact top Y (mem_filter.mpr ⟨q,l⟩) e
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
theorem ref_pos (ap:0<a) (np:1≤n) (t:ℕ) (S:Site n):
 0<reference t a S := by
 have hn:0<n := np
 unfold reference
 positivity
theorem LowCosts.price (h:LowCosts U K w v a C ξ) (S:Site n):
 0<reference t a S := ref_pos h.density h.points _ _
theorem LowRun.prior_bound (h:LowRun U past D K w a τ)
 (c:LowCosts U K w v a C ξ) (tp:∀j,0<τ j) (I:Site n):
 mass (reference t a) (prior U past I)≤C*2^t*τ I.card*reference t a I := by
 have cp := c.pos
 rcases (prior U past I).eq_empty_or_nonempty with q|ne
 ·have t' := tp I.card
  have z := c.price I
  rw [q,mass,sum_empty]
  positivity
 obtain ⟨S,m,l,j⟩ := h.last ne
 have b (T) (i:T∈prior U past I):
  reference t a T≤C*mass w (starRows (starRows ((past S).biUnion K) I) T) :=
  (c.heavy T (mem_filter.mp i).1).trans (mul_le_mul_of_nonneg_left
    (mono c.prices (prior_star _ j K i)) cp.le)
 apply (sum_le_sum b).trans
 rw [←mul_sum]
 apply le_trans (mul_le_mul_of_nonneg_left (sum_stars c.prices _ _) cp.le)
 rw [mul_assoc C,mul_assoc C,mul_assoc ((2:ℝ)^t)]
 exact mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left (h.priority S m I l) (by positivity)) cp.le
def gap (t:ℕ) (C:ℝ) (τ:ℕ→ℝ) :=
 ∀i j,i<j→j<t→C^3*2^t*τ i≤τ j/(2*2^t)
theorem LowRun.leading (h:LowRun U past D K w a τ)
 (c:LowCosts U K w v a C ξ) (tp:∀j,0<τ j) (g:gap t C τ)
 (is:I.card<s) (st:s<t) (V:Finset (Site n)):
 C*(C/reference t a I*mass (reference t a) V*
  mass (reference t a) (prior U past I))≤τ s/(2*2^t)*mass (reference t a) V := by
 have cp := c.pos
 have ip := c.price I
 have vp := nonneg (fun S=>(c.price S).le) V
 calc
  _≤C*(C/reference t a I*mass (reference t a) V*
    (C*2^t*τ I.card*reference t a I)) :=
   mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.prior_bound c tp _)
    (by positivity)) cp.le
  _=C^3*2^t*τ I.card*mass (reference t a) V := by field_simp
  _≤_ := mul_le_mul_of_nonneg_right (g _ _ is st) vp
theorem LowRun.rectangle (h:LowRun U past D K w a τ)
 (c:LowCosts U K w v a C ξ) (tp:∀j,0<τ j) (g:gap t C τ)
 (is:I.card<s) (st:s<t) (sub:V⊆U):
 C*rect v I (above V I) (prior U past I)≤
  τ s/(2*2^t)*mass (reference t a) (above V I)+
  2*C*ξ*mass (reference t a) (above U I) := by
 have i:I∈lower n t := mem_filter.mpr ⟨mem_univ _,is.trans st⟩
 have left:above V I⊆above U I := fun _ m=>
  mem_filter.mpr ⟨sub (mem_filter.mp m).1,(mem_filter.mp m).2⟩
 have both:above U I⊆lower n t := (filter_subset _ _).trans h.low
 have r := c.pairs _ i _ (left.trans both) _ ((prior_sub (past := past)).trans both)
 apply (mul_le_mul_of_nonneg_left r c.pos.le).trans
 rw [budget,mul_add]
 apply add_le_add (h.leading c tp g is st _)
 have pp := fun S=>(c.price S).le
 exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
  (add_le_add (mono pp left) (mono pp prior_sub)) c.error.le) c.pos.le).trans_eq (by ring)
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
def smaller (past:Site n→Finset (Site n)) (S:Site n) :=
 (past S).filter fun T=>T.card≤S.card
theorem LowRun.incomparable (h:LowRun U past D K w a τ)
 (m:S∈U) (l:T∈smaller past S):
 S∩T⊂S∧S∩T∈lower n S.card∧T∈prior U past (S∩T) := by
 obtain ⟨j,k⟩ := mem_filter.mp l
 have ne:S∩T≠S := by
  intro e
  have q := eq_of_subset_of_card_le (inter_eq_left.mp e) k
  exact h.fresh S m T j q.symm.subset
 have lt := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,ne⟩
 exact ⟨lt,mem_filter.mpr ⟨mem_univ _,card_lt_card lt⟩,
  mem_filter.mpr ⟨h.inc _ m j,inter_subset_right,S,m,lt,j⟩⟩
def cross (v:Site n→ℝ) (I S:Site n) (P:Finset (Site n)) :=
 ∑T∈P,if S∩T=I then v (S∪T) else 0
theorem LowRun.pair_sum (h:LowRun U past D K w a τ) (p:∀T,0≤v T)
 (m:S∈U):
 ∑T∈smaller past S,v (S∪T)≤
  ∑I∈lower n S.card,if I⊆S then cross v I S (prior U past I) else 0 := by
 let E := smaller past S
 have decomp (T) (l:T∈E):
  v (S∪T)=∑I∈lower n S.card,if S∩T=I then v (S∪T) else 0 := by
  have q := (h.incomparable m l).2.1
  simp [q]
 rw [sum_congr rfl decomp,sum_comm]
 apply sum_le_sum
 intro I _
 by_cases e:I⊆S
 ·rw [if_pos e,←sum_filter,cross,←sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>p _)
  intro T l
  obtain ⟨j,rfl⟩ := mem_filter.mp l
  exact mem_filter.mpr ⟨(h.incomparable m j).2.2,rfl⟩
 rw [if_neg e]
 exact (sum_eq_zero fun T _=>if_neg
  (show S∩T≠I from fun a=>e (a▸inter_subset_left))).le
theorem LowRun.cross_sum (h:LowRun U past D K w a τ) (p:∀T,0≤v T)
 (sub:V⊆U) (eq:∀S∈V,S.card=s):
 ∑S∈V,∑T∈smaller past S,v (S∪T)≤
  ∑I∈lower n s,rect v I (above V I) (prior U past I) := by
 apply le_trans (sum_le_sum fun S m=>h.pair_sum p (sub m))
 have fixed (S) (m:S∈V):
  (∑I∈lower n S.card,if I⊆S then cross v I S (prior U past I) else 0)=
  ∑I∈lower n s,if I⊆S then cross v I S (prior U past I) else 0 := by rw [eq _ m]
 rw [sum_congr rfl fixed,sum_comm]
 exact le_of_eq (sum_congr rfl fun I _=>by rw [←sum_filter];rfl)
theorem sum_above (p:∀I,0≤v I) (h:U⊆lower n t) (P:Finset (Site n)):
 ∑I∈P,mass v (above U I)≤2^t*mass v U :=
 switch p id (E := U) (fun _ m=>(mem_filter.mp (h m)).2.le) P
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
def aboveSize (U:Finset (Site n)) (s:ℕ) := U.filter fun T=>s≤T.card
def sameSize (U:Finset (Site n)) (s:ℕ) := U.filter fun T=>T.card=s
def paid (D:Family n t) (K:Site n→Family n t) (U:Finset (Site n)) (s:ℕ) :=
 D∪(aboveSize U (s+1)).biUnion K
theorem LowRun.trigger_sum (h:LowRun U past D K w a τ) (c:LowCosts U K w v a C ξ)
 (m:S∈U) (eq:S.card=s):
 τ s*reference t a S≤ mass w (starRows (paid D K U s) S)+
   C*∑T∈smaller past S,v (S∪T) := by
 have cover:starRows (D∪(past S).biUnion K) S⊆
  starRows (paid D K U s) S∪(smaller past S).biUnion (fun T=>starRows (K T) S) := by
  intro e l
  obtain ⟨j,y⟩ := mem_filter.mp l
  rcases mem_union.mp j with q|q
  ·exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ q,y⟩)
  obtain ⟨T,k,d⟩ := mem_biUnion.mp q
  by_cases r:T.card≤S.card
  ·exact mem_union_right _ (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨k,r⟩,mem_filter.mpr ⟨d,y⟩⟩)
  have i:T∈aboveSize U (s+1) := mem_filter.mpr ⟨h.inc _ m k,by omega⟩
  exact mem_union_left _ (mem_filter.mpr
   ⟨mem_union_right _ (mem_biUnion.mpr ⟨T,i,d⟩),y⟩)
 subst s
 apply ((h.trigger _ m).trans (cover_mass c.prices cover)).trans
 rw [mul_sum]
 exact add_le_add le_rfl (sum_le_sum fun T i=>c.cross T (h.inc _ m (mem_filter.mp i).1) S)
theorem LowRun.total_cross (h:LowRun U past D K w a τ) (c:LowCosts U K w v a C ξ)
 (tp:∀j,0<τ j) (g:gap t C τ) (st:s<t)
 (sub:V⊆U) (eq:∀S∈V,S.card=s):
 C*(∑S∈V,∑T∈smaller past S,v (S∪T))≤
  (τ s/2)*mass (reference t a) V+(2*C*2^t)*ξ*mass (reference t a) U := by
 apply le_trans (mul_le_mul_of_nonneg_left (h.cross_sum c.values sub eq) c.pos.le)
 rw [mul_sum]
 apply le_trans (sum_le_sum (fun I m=>h.rectangle c tp g (mem_filter.mp m).2 st sub))
 rw [sum_add_distrib,←mul_sum,←mul_sum]
 have pp := fun S=>(c.price S).le
 have sp := tp s
 have cp := c.pos
 have xp := c.error
 apply add_le_add
 ·apply (mul_le_mul_of_nonneg_left (sum_above pp (sub.trans h.low) _)
   (by positivity:0≤τ s/(2*2^t))).trans_eq
  field_simp
 exact (mul_le_mul_of_nonneg_left (sum_above pp h.low _)
  (by positivity:0≤2*C*ξ)).trans_eq (by ring)
theorem LowCosts.paid_bound (c:LowCosts U K w v a C ξ) (D:Family n t) (s:ℕ):
 mass w (paid D K U s)≤ mass w D+C*mass (reference t a) (aboveSize U (s+1)) := by
 apply le_trans (cover_mass c.prices (Subset.refl (paid D K U s)))
 unfold mass
 rw [mul_sum]
 exact add_le_add le_rfl (sum_le_sum fun T m=>c.size _ (mem_filter.mp m).1)
theorem LowRun.layer (h:LowRun U past D K w a τ) (c:LowCosts U K w v a C ξ)
 (tp:∀j,0<τ j) (g:gap t C τ) (st:s<t):
 (τ s/2)*mass (reference t a) (sameSize U s)≤
   2^t*(mass w D+C*mass (reference t a) (aboveSize U (s+1)))+
     (2*C*2^t)*ξ*mass (reference t a) U := by
 have sub:sameSize U s⊆U := filter_subset _ _
 have eq (S) (m:S∈sameSize U s):S.card=s := (mem_filter.mp m).2
 have x := sum_le_sum (fun S m=>h.trigger_sum c (sub m) (eq S m))
 rw [←mul_sum,sum_add_distrib,←mul_sum] at x
 have y := x.trans (add_le_add
  ((sum_stars c.prices _ _).trans (mul_le_mul_of_nonneg_left (c.paid_bound D s)
    (by positivity))) (h.total_cross c tp g st sub eq))
 change τ s*mass (reference t a) (sameSize U s)≤_ at y
 linarith only [y]
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
theorem slice_bound (p:∀I,0≤v I) (U:Finset (Site n)) (s:ℕ):
 mass v (aboveSize U s)≤ mass v (sameSize U s)+mass v (aboveSize U (s+1)) := by
 apply le_trans _ (union_mass p _ _)
 apply mono p
 intro I m
 obtain ⟨i,l⟩ := mem_filter.mp m
 rcases l.eq_or_lt with e|e
 ·exact mem_union_left _ (mem_filter.mpr ⟨i,e.symm⟩)
 exact mem_union_right _ (mem_filter.mpr ⟨i,e⟩)
theorem descending (st:s≤t) (cp:0<C) (tp:∀j,0<τ j) (g:gap t C τ):
 ∃M:ℝ,0<M∧∀{n:ℕ} {U:Finset (Site n)} {K:Site n→Family n t}
  {v:Site n→ℝ} {w:Face n t→ℝ} {a ξ:ℝ} {D:Family n t}
  {past:Site n→Finset (Site n)},
  LowRun U past D K w a τ→LowCosts U K w v a C ξ→
  mass (reference t a) (aboveSize U s)≤
   M*(mass w D+ξ*mass (reference t a) U) := by
 induction st using Nat.decreasingInduction with
 | self=>
   refine ⟨1,one_pos,?_⟩
   intro n U K v w a ξ D past h c
   have e:aboveSize U t= ∅ := eq_empty_of_forall_notMem fun _ m=>
    (mem_filter.mp (h.low (mem_filter.mp m).1)).2.not_ge (mem_filter.mp m).2
   rw [e,one_mul,show mass (reference t a) (∅ :Finset (Site n))=0 from sum_empty]
   exact add_nonneg (nonneg c.prices D) (mul_nonneg c.error.le
    (nonneg (fun S=>(c.price S).le) U))
 | of_succ s st ih=>
   obtain ⟨M,mp,old⟩ := ih
   let B := 2^t*(1+C*M)+2*C*2^t
   have bp:0<B := by unfold B;positivity
   have sp := tp s
   refine ⟨B/(τ s/2)+M,by positivity,?_⟩
   intro n U K v w a ξ D past h c
   let x := mass w D+ξ*mass (reference t a) U
   have zp := nonneg c.prices D
   have up := mul_nonneg c.error.le (nonneg (fun S=>(c.price S).le) U)
   have seed:mass w D≤x := le_add_of_nonneg_right up
   have err:ξ*mass (reference t a) U≤x := le_add_of_nonneg_left zp
   rw [add_mul]
   apply (slice_bound (fun S=>(c.price S).le) U s).trans
   apply add_le_add _ (old h c)
   rw [div_mul_eq_mul_div]
   apply (le_div_iff₀' (by positivity:0<τ s/2)).mpr
   apply (h.layer c tp g st).trans
   calc
    _≤2^t*(x+C*(M*x))+(2*C*2^t)*x := by
     rw [mul_assoc (2*C*2^t)]
     exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add seed
      (mul_le_mul_of_nonneg_left (old h c) cp.le)) (by positivity))
      (mul_le_mul_of_nonneg_left err (by positivity))
    _=B*x := by unfold B;ring
def Budgeted (t:ℕ) (τ:ℕ→ℝ) (C ξ L:ℝ) :=
 ∀{n:ℕ} {U:Finset (Site n)} {K:Site n→Family n t}
  {v:Site n→ℝ} {w:Face n t→ℝ} {a:ℝ} {D:Family n t}
  {past:Site n→Finset (Site n)},
  LowRun U past D K w a τ→LowCosts U K w v a C ξ→
  mass (reference t a) U≤L*mass w D
theorem low_total (cp:0<C) (tp:∀j,0<τ j) (g:gap t C τ):
 ∃ξ L:ℝ,0<ξ∧0<L∧Budgeted t τ C ξ L := by
 obtain ⟨M,mp,total⟩ := descending (Nat.zero_le _) cp tp g
 refine ⟨1/(2*M),2*M,by positivity,by positivity,?_⟩
 intro n U K v w a D past h c
 have y := total h c
 rw [show aboveSize U 0=U by simp [aboveSize],mul_add,←mul_assoc M] at y
 have l:M*(1/(2*M))=1/2 := by field_simp
 rw [l] at y
 linarith only [y]
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
theorem thresholds (t:ℕ) (cp:0<C) (ep:0<ε):
 ∃τ:ℕ→ℝ,(∀j,0<τ j)∧(∀j,τ j≤ε)∧gap t C τ := by
 let r := C^3*2^t*(2*2^t)+1
 have rp:0<r := by unfold r;positivity
 have rl:1≤r := le_add_of_nonneg_left (by positivity)
 let τ := fun i=>ε/r^(t-i)
 have tp (j):0<τ j := by unfold τ;positivity
 refine ⟨τ,tp,fun j=>div_le_self ep.le (one_le_pow₀ rl),?_⟩
 intro i j ij jt
 rw [le_div_iff₀ (by positivity:(0:ℝ)<2*2^t),mul_right_comm]
 have g:r*τ i≤τ j := by
  have e:r*τ i=ε/r^(t-i-1) := by
   unfold τ
   rw [show t-i=t-i-1+1 by omega,pow_succ]
   simp only [Nat.add_sub_cancel]
   field_simp
  rw [e]
  exact div_le_div_of_nonneg_left ep.le (by positivity) (pow_le_pow_right₀ rl (by omega))
 exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (tp i).le) g
theorem low_budget (t:ℕ) (cp:0<C) (ep:0<ε):
 ∃(τ:ℕ→ℝ) (ξ L:ℝ),(∀j,0<τ j)∧(∀j,τ j≤ε)∧
  0<ξ∧0<L∧Budgeted t τ C ξ L := by
 obtain ⟨τ,p,l,g⟩ := thresholds t cp ep
 obtain ⟨ξ,L,xp,lp,h⟩ := low_total cp p g
 exact ⟨τ,ξ,L,p,l,xp,lp,h⟩
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
open Link
variable {active:Site n→Finset (Site n)→Prop}
structure History (active:Site n→Finset (Site n)→Prop)
 (U:Finset (Site n)) (past:Site n→Finset (Site n)):Prop where
 inc:∀S∈U,past S⊆U
 chain:Nested U past
 live:∀S∈U,Live (past S) S
 fired:∀S∈U,active S (past S)
 first:∀S∈U,∀I⊂S,¬active I (past S)
def Stopped (active:Site n→Finset (Site n)→Prop) (U:Finset (Site n)) :=
 ∀S,Live U S→¬active S U
theorem History.extend (h:History active U past) (v:Live U S) (a:active S U)
 (p:∀I⊂S,¬active I U):
 History active (insert S U) (Function.update past S U) := by
 have ne:S∉U := fun m=>v S m (Subset.refl _)
 have fix (I) (i:I∈U):Function.update past S U I=past I :=
  Function.update_of_ne (fun e:I=S=>ne (e▸i)) _ _
 constructor
 ·intro I m
  rcases mem_insert.mp m with rfl|i
  ·rw [Function.update_self];exact subset_insert _ _
  rw [fix _ i]
  exact (h.inc _ i).trans (subset_insert _ _)
 ·intro I i J j
  rcases mem_insert.mp i with rfl|u<;>rcases mem_insert.mp j with rfl|l
  ·exact Or.inl (Subset.refl _)
  ·rw [Function.update_self,fix _ l]
   exact Or.inr (h.inc _ l)
  ·rw [Function.update_self,fix _ u]
   exact Or.inl (h.inc _ u)
  rw [fix _ u,fix _ l]
  exact h.chain I u J l
 ·intro I m
  rcases mem_insert.mp m with rfl|i
  ·rwa [Function.update_self]
  rw [fix _ i];exact h.live _ i
 ·intro I m
  rcases mem_insert.mp m with rfl|i
  ·rwa [Function.update_self]
  rw [fix _ i];exact h.fired _ i
 intro I m
 rcases mem_insert.mp m with rfl|i
 ·rwa [Function.update_self]
 rw [fix _ i];exact h.first _ i
theorem run (active:Site n→Finset (Site n)→Prop):
 ∃U past,History active U past∧Stopped active U := by
 let R := univ.filter fun U=>∃past,History active U past
 have empty:History active ∅ (fun _=> ∅) := by
  constructor<;>simp [Nested]
 have ne:R.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,_,empty⟩⟩
 obtain ⟨U,m,max⟩ := exists_max_image R card ne
 obtain ⟨past,h⟩ := (mem_filter.mp m).2
 refine ⟨U,past,h,?_⟩
 intro S v a
 let Q := univ.filter fun T=>Live U T∧active T U
 have i:S∈Q := mem_filter.mpr ⟨mem_univ _,v,a⟩
 obtain ⟨T,j,min⟩ := exists_min_image Q card ⟨_,i⟩
 obtain ⟨_,l,u⟩ := mem_filter.mp j
 have p (I) (d:I⊂T):¬active I U := fun y=>(card_lt_card d).not_ge
  (min I (mem_filter.mpr ⟨mem_univ _,live_down l (Finset.ssubset_iff_subset_ne.mp d).1,y⟩))
 have b := max (insert T U) (mem_filter.mpr ⟨mem_univ _,_,h.extend l u p⟩)
 rw [card_insert_of_notMem (fun m=>l T m (Subset.refl _))] at b
 exact (Nat.lt_succ_self _).not_ge b
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
open Link
def lowActive (D:Family n t) (K:Site n→Family n t) (w:Face n t→ℝ)
    (a:ℝ) (τ:ℕ→ℝ) (S:Site n) (U:Finset (Site n)) :=
 S.card<t∧τ S.card*reference t a S≤ mass w (starRows (D∪U.biUnion K) S)
theorem History.low (h:History (lowActive D K w a τ) U past) (p:∀e,0≤w e):
 LowRun U past D K w a τ := by
 refine ⟨fun S m=>mem_filter.mpr ⟨mem_univ _,(h.fired _ m).1⟩,h.chain,h.inc,
  h.live,fun S m=>(h.fired _ m).2,?_⟩
 intro S m I i
 apply (mono p (star_incl (subset_union_right (s₁ := D)) I)).trans
 exact le_of_not_ge fun g=>h.first _ m I i
  ⟨(card_lt_card i).trans (h.fired _ m).1,g⟩
theorem mass_unit (D:Family n t):mass (fun _=>(1:ℝ)) D=D.card := by
 simp [mass]
theorem star_degree (D:Family n t) (S:Site n):(starRows D S).card=degree D S := rfl
theorem double_star (A:Family n t) (S T:Site n):
 starRows (starRows A T) S=starRows A (S∪T) := by
 ext e
 simp only [starRows,mem_filter,union_subset_iff]
 tauto
theorem star_inter (D A:Family n t) (s:D⊆A) (S:Site n):
 starRows D S=starRows A S∩D := by
 ext e
 simp only [starRows,mem_filter,mem_inter]
 exact ⟨fun h=>⟨⟨s h.1,h.2⟩,h.1⟩,fun h=>⟨h.2,h.1.2⟩⟩
theorem union_stars (A:Family n t) (U:Finset (Site n)):
 U.biUnion (starRows A)⊆A := by
 intro e m
 obtain ⟨_,_,u⟩ := mem_biUnion.mp m
 exact (mem_filter.mp u).1
def Thick (A:Family n t) (a C:ℝ) :=
 ∀S∈lower n t,(starRows A S).Nonempty→ reference t a S≤C*degree A S
theorem LowRun.active_star (h:LowRun U past D (starRows A) (fun _=>1) a τ)
 (ap:0<a) (np:1≤n) (tp:∀j,0<τ j) (d:D⊆A)
 (m:S∈U):(starRows A S).Nonempty := by
 have g := h.trigger S m
 rw [mass_unit] at g
 have l := Nat.cast_pos.mp ((mul_pos (tp _) (ref_pos ap np _ _)).trans_le g)
 exact (card_pos.mp l).mono (star_incl (union_subset d (union_stars _ _)) _)
theorem Stopped.light (h:Stopped (lowActive D (starRows A) (fun _=>1) a τ) U)
 (ap:0<a) (lp:0<L) (ts:∀j,τ j≤1/(4*L)) (d:D⊆A):
 LightOutside (lower n t) (starRows A) (reference t a) L D (U.biUnion (starRows A)) := by
 intro S j
 by_cases l:Live U S
 ·right
  have g:mass (fun _=>(1:ℝ)) (starRows (D∪U.biUnion (starRows A)) S)<
   τ S.card*reference t a S :=
   lt_of_not_ge fun a=>h S l ⟨(mem_filter.mp j).2,a⟩
  rw [mass_unit,star_inter _ _ (union_subset d (union_stars _ _))] at g
  have q:0≤reference t a S := by unfold reference;positivity
  apply (le_div_iff₀' (by positivity:0<4*L)).mp
  exact g.le.trans ((mul_le_mul_of_nonneg_right (ts _) q).trans_eq (by ring))
 left
 unfold Live at l
 push Not at l
 obtain ⟨T,m,i⟩ := l
 intro e y
 obtain ⟨r,s⟩ := mem_filter.mp y
 exact mem_biUnion.mpr ⟨T,m,mem_filter.mpr ⟨r,i.trans s⟩⟩
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
theorem enlarge {c:ℝ} (h:Mixing t a c ξ v) (ap:0<a) (l:c≤C):
 Mixing t a C ξ v := by
 intro I i B b D d
 have p (W:Site n):0≤reference t a W := by unfold reference;positivity
 apply (h _ i B b D d).trans
 unfold budget
 exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
  (div_le_div_of_nonneg_right l (p I)) (nonneg p B)) (nonneg p D)) le_rfl
theorem LowRun.star_costs (h:LowRun U past D (starRows A) (fun _=>1) a τ)
 (ap:0<a) (np:1≤n) (tp:∀j,0<τ j) (d:D⊆A)
 (big:4≤C) (xp:0<ξ) (up:StarBound A a) (lo:Thick A a C)
 (pair:Mixing t a 4 ξ (fun S=>degree A S)):
 LowCosts U (starRows A) (fun _=>1) (fun S=>degree A S) a C ξ := by
 refine ⟨?_,?_,?_,enlarge pair ap big,fun _=>zero_le_one,
  fun _=>Nat.cast_nonneg _,ap,by linarith,xp,np⟩
 ·intro S m
  rw [mass_unit]
  exact (up S (h.low m)).trans
   (mul_le_mul_of_nonneg_right (by linarith) (ref_pos ap np _ _).le)
 ·intro S m
  rw [mass_unit,double_star,union_idempotent,star_degree]
  exact lo _ (h.low m) (h.active_star ap np tp d m)
 intro T _ S
 rw [mass_unit,double_star,star_degree]
 exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
theorem closure (t:ℕ) (big:4≤C) (lp:0<L):
 ∃ξ C₀:ℝ,0<ξ∧0<C₀∧∀{n:ℕ} {a:ℝ} {G A:Family n t},
  1≤n→0<a→A⊆G→StarBound A a→Thick A a C→
  Mixing t a 4 ξ (fun S=>degree G S)→Closed A a L C₀ := by
 obtain ⟨τ,ξ,C₀,tp,ts,xp,bp,bound⟩ := low_budget t (by linarith:0<C)
  (by positivity:0<1/(4*L))
 refine ⟨ξ,C₀,xp,bp,?_⟩
 intro n a G A np ap sub up lo pair D d
 obtain ⟨U,past,h,done⟩ := run (lowActive D (starRows A) (fun _=>1) a τ)
 have hist := h.low (fun _=>zero_le_one)
 have m := hist.star_costs ap np tp d big xp up lo
  (pair.mono fun S=>Nat.cast_le.mpr (degree_mono sub S))
 have b := bound hist m
 rw [mass_unit] at b
 exact ⟨U,hist.low,b,done.light ap lp ts d⟩
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
structure HighRun (G E D:Family n t) (B:Face n t→Family n t)
 (a γ ρ:ℝ):Prop where
 sub:D⊆G
 chain:Nested E B
 inc:∀e∈E,B e⊆D
 trigger:∀e∈E,γ≤∑u∈B e,influence G a e u
 priority:∀e∈E,∀I⊂e.val,(degree (B e) I:ℝ)≤ρ*reference t a I
def column (B:Face n t→Family n t) (E:Family n t) (I:Site n) :=
 (starRows E I).biUnion fun e=>starRows (B e) I
theorem HighRun.column_sub (h:HighRun G E D B a γ ρ) (I:Site n):
 column B E I⊆starRows D I := by
 intro u m
 obtain ⟨e,l,j⟩ := mem_biUnion.mp m
 exact star_incl (h.inc _ (mem_filter.mp l).1) I j
theorem HighRun.column_bound (h:HighRun G E D B a γ ρ) (ap:0<a)
 (p:0<ρ) (l:I.card<t):
 ((column B E I).card:ℝ)≤ρ*reference t a I := by
 rcases (starRows E I).eq_empty_or_nonempty with q|ne
 ·simp [column,q]
  unfold reference;positivity
 obtain ⟨e,m,j⟩ := h.chain.latest (filter_subset _ _) ne
 have inc:column B E I⊆starRows (B e) I := by
  intro u y
  obtain ⟨f,h,s⟩ := mem_biUnion.mp y
  exact star_incl (j f h) _ s
 obtain ⟨k,d⟩ := mem_filter.mp m
 have lt := Finset.ssubset_iff_subset_ne.mpr ⟨d,fun eq=>l.ne (eq▸e.property)⟩
 exact (Nat.cast_le.mpr (card_le_card inc)).trans (h.priority e k I lt)
theorem HighRun.row_sum (h:HighRun G E D B a γ ρ) (ap:0<a)
 (m:e∈E):
 γ≤∑I∈lower n t,if I⊆e.val then ∑u∈column B E I,share G a I e u else 0 := by
 apply (h.trigger _ m).trans
 simp_rw [←share_sum G a e]
 rw [sum_comm]
 apply sum_le_sum
 intro I _
 by_cases j:I⊆e.val
 ·rw [if_pos j]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
   (show starRows (B e) I⊆column B E I from fun u i=>
     mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨m,j⟩,i⟩) (fun u _ _=>share_nn ap _ _ _))
  rw [starRows,sum_filter]
  exact sum_le_sum fun u _=>by
   split
   ·exact le_rfl
   next no=>
    rw [share,if_neg (show e.val∩u.val≠I from fun eq=>no (eq▸inter_subset_right))]
 rw [if_neg j]
 exact (sum_eq_zero fun u _=>by
  rw [share,if_neg (show e.val∩u.val≠I from fun eq=>j (eq▸inter_subset_left))]).le
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
theorem HighRun.pair_bound (h:HighRun G E D B a γ ρ) (ap:0<a) (p:0<ρ)
 (wgt:∀e,0≤w e∧w e≤1) (pair:RowBound G b a r ξ)
 (xp:0<ξ) (small:momentBound b*ρ≤r^2)
 (l:I∈lower n t):
 (∑e∈E,w e*(if I⊆e.val then ∑u∈column B E I,share G a I e u else 0))≤
   r*mass w (starRows E I)+ξ*mass (fun _=>(1:ℝ)) (starRows D I) := by
 have vl := (mem_filter.mp l).2
 have room:momentBound b*((column B E I).card:ℝ)≤r^2*reference t a I := by
  apply (mul_le_mul_of_nonneg_left (h.column_bound ap p vl) (momentBound_pos _).le).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right small (by unfold reference;positivity)
 have inc := h.column_sub I
 have sub:column B E I⊆G := inc.trans ((filter_subset _ _).trans h.sub)
 have lim := pair I vl (starRows E I) (fun _ m=>(mem_filter.mp m).2)
  w (fun e _=>wgt e) _ sub room
 rw [mass_unit]
 simp only [mul_ite,mul_zero,←sum_filter]
 exact lim.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
  (Nat.cast_le.mpr (card_le_card inc)) xp.le))
theorem HighRun.cost (h:HighRun G E D B a γ ρ) (ap:0<a) (p:0<ρ)
 (wgt:∀e,0≤w e∧w e≤1) (pair:RowBound G b a r ξ)
 (rp:0<r) (xp:0<ξ) (small:momentBound b*ρ≤r^2):
 γ*mass w E≤r*(2^t*mass w E)+ξ*(2^t*D.card) := by
 have tot := sum_le_sum fun e m=>mul_le_mul_of_nonneg_left (h.row_sum ap m) (wgt e).1
 simp only [mul_sum] at tot
 rw [←sum_mul,sum_comm] at tot
 rw [mul_comm γ]
 apply tot.trans
 apply le_trans (sum_le_sum fun _ l=>h.pair_bound ap p wgt pair xp small l)
 rw [sum_add_distrib,←mul_sum,←mul_sum,←mass_unit D]
 exact add_le_add (mul_le_mul_of_nonneg_left (sum_stars (fun e=>(wgt e).1) _ _) rp.le)
  (mul_le_mul_of_nonneg_left (sum_stars (fun _=>zero_le_one) _ _) xp.le)
theorem HighRun.total (h:HighRun G E D B a γ ρ) (ap:0<a) (p:0<ρ)
 (wgt:∀e,0≤w e∧w e≤1) (pair:RowBound G b a r ξ)
 (rp:0<r) (xp:0<ξ) (gp:0<γ) (small:momentBound b*ρ≤r^2)
 (rl:r*2^t≤γ/2) (xl:ξ*2^t≤γ/2*η):
 mass w E≤η*D.card := by
 have c := h.cost ap p wgt pair rp xp small
 apply (mul_le_mul_iff_right₀ gp).mp
 linarith only [c,mul_le_mul_of_nonneg_right rl (nonneg (fun e=>(wgt e).1) E),
  mul_le_mul_of_nonneg_right xl (Nat.cast_nonneg (α := ℝ) D.card)]
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
open Link Reserve
def lows (t:ℕ) (U:Finset (Site n)) := U.filter fun S=>S.card<t
def damage (D:Family n t) (K:Site n→Family n t) (U:Finset (Site n)) :=
 D∪U.biUnion K
def upperDamage (D:Family n t) (K:Site n→Family n t) (U:Finset (Site n)) :=
 D∪(layer t U).biUnion fun e=>K e.val
def charged (G:Family n t) (a:ℝ) (e:Face n t):ℝ :=
 if e∈G then 1 else a
def active (G D:Family n t) (K:Site n→Family n t) (a γ:ℝ) (τ:ℕ→ℝ)
    (S:Site n) (U:Finset (Site n)) :=
 lowActive D K (charged G a) a τ S U∨
 ∃e:Face n t,e.val=S∧γ≤∑u∈G∩damage D K U,influence G a e u
theorem weights (G:Family n t) (ap:0<a) (al:a≤1) (e:Face n t):
 0≤charged G a e∧charged G a e≤1 := by
 unfold charged
 split
 ·exact ⟨zero_le_one,le_rfl⟩
 exact ⟨ap.le,al⟩
theorem damaged_count (ap:0<a) (al:a≤1) (G D:Family n t):
 ((G∩D).card:ℝ)≤ mass (charged G a) D := by
 have h (e) (m:e∈G∩D):charged G a e=1 := if_pos (mem_inter.mp m).1
 have l := mono (fun e=>(weights G ap al e).1) (inter_subset_right (s₁ := G) (s₂ := D))
 rwa [mass,sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one] at l
theorem lows_mono (t:ℕ) (s:U⊆V):lows t U⊆lows t V :=
 fun _ m=>mem_filter.mpr ⟨s (mem_filter.mp m).1,(mem_filter.mp m).2⟩
theorem damage_mono (D:Family n t) (K:Site n→Family n t) (s:U⊆V):
 damage D K U⊆damage D K V :=
 union_subset_union (Subset.refl _) (biUnion_subset_biUnion_of_subset_left K s)
theorem History.max_size (h:History (active G D K a γ τ) U past) (m:S∈U):
 S.card≤t := by
 rcases h.fired _ m with l|⟨e,rfl,_⟩
 ·exact l.1.le
 exact e.property.le
theorem History.cover (h:History (active G D K a γ τ) U past) (s:V⊆U):
 damage D K V⊆upperDamage D K U∪(lows t V).biUnion K := by
 intro e m
 rcases mem_union.mp m with d|d
 ·exact mem_union_left _ (mem_union_left _ d)
 obtain ⟨S,j,i⟩ := mem_biUnion.mp d
 rcases (h.max_size (s j)).eq_or_lt with q|q
 ·exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
   ⟨⟨S,q⟩,mem_filter.mpr ⟨mem_univ _,s j⟩,i⟩))
 exact mem_union_right _ (mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨j,q⟩,i⟩)
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
open Link Reserve
theorem History.earlier (h:History (active G D K a γ τ) U past)
 (m:S∈U) (i:I⊂S):
 mass (charged G a) (starRows (damage D K (past S)) I)≤τ I.card*reference t a I :=
 le_of_not_ge fun l=>h.first S m I i (Or.inl
  ⟨(card_lt_card i).trans_le (h.max_size m),l⟩)
theorem History.lower (h:History (active G D K a γ τ) U past) (ap:0<a) (al:a≤1):
 LowRun (lows t U) (fun S=>lows t (past S)) (upperDamage D K U) K (charged G a) a τ := by
 have p := fun e=>(weights G ap al e).1
 refine ⟨fun S m=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩,?_,?_,?_,?_,?_⟩
 ·intro S m T j
  exact (h.chain S (mem_filter.mp m).1 T (mem_filter.mp j).1).imp
   (lows_mono t) (lows_mono t)
 ·exact fun _ m=>lows_mono _ (h.inc _ (mem_filter.mp m).1)
 ·exact fun _ m _ i=>h.live _ (mem_filter.mp m).1 _ (mem_filter.mp i).1
 ·intro S m
  obtain ⟨j,l⟩ := mem_filter.mp m
  rcases h.fired _ j with q|⟨e,rfl,_⟩
  ·exact q.2.trans (mono p (star_incl (h.cover (h.inc _ j)) _))
  exact (l.ne e.property).elim
 intro S m I d
 have sub:(lows t (past S)).biUnion K⊆damage D K (past S) :=
  (biUnion_subset_biUnion_of_subset_left K (filter_subset _ _)).trans subset_union_right
 exact (mono p (star_incl sub _)).trans (h.earlier (mem_filter.mp m).1 d)
theorem History.higher (h:History (active G D K a γ τ) U past) (ap:0<a)
 (al:a≤1) (ts:∀j,τ j≤ρ):
 HighRun G (layer t U) (G∩damage D K U)
  (fun e=>G∩damage D K (past e.val)) a γ ρ := by
 have inc:∀e∈layer t U,e.val∈U := fun _ h=>(mem_filter.mp h).2
 have mono' {S T:Site n} (i:past S⊆past T):
  G∩damage D K (past S)⊆G∩damage D K (past T) :=
  inter_subset_inter (Subset.refl G) (damage_mono _ _ i)
 refine ⟨inter_subset_left,?_,?_,?_,?_⟩
 ·intro e m u i
  exact (h.chain _ (inc e m) _ (inc u i)).imp mono' mono'
 ·exact fun _ m=>inter_subset_inter (Subset.refl G) (damage_mono _ _ (h.inc _ (inc _ m)))
 ·intro e m
  rcases h.fired _ (inc e m) with l|⟨f,eq,l⟩
  ·exact (l.1.ne e.property).elim
  exact (show f=e from Subtype.ext eq)▸l
 intro e m I i
 have eq:degree (G∩damage D K (past e.val)) I=
  (G∩starRows (damage D K (past e.val)) I).card := by
  unfold degree
  congr 1
  ext u
  simp only [mem_filter,starRows,mem_inter,and_assoc]
 rw [eq]
 exact ((damaged_count ap al G _).trans (h.earlier (inc e m) i)).trans
  (mul_le_mul_of_nonneg_right (ts _) (by unfold reference;positivity))
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
open Link Reserve
def factor (C L:ℝ) := 1+C*L
def Tops (K:Site n→Family n t) (w:Face n t→ℝ) (C:ℝ) :=
 ∀e:Face n t,mass w (K e.val)≤C*w e
theorem History.damage_bound (h:History (active G D K a γ τ) U past)
 (cost:LowCosts (lows t U) K (charged G a) v a C ξ) (al:a≤1)
 (large:Tops K (charged G a) C) (budget:Budgeted t τ C ξ L) (lp:0<L):
 mass (charged G a) (damage D K U)≤
  factor C L*(mass (charged G a) D+C*mass (charged G a) (layer t U)) := by
 have c := cost.pos
 have up:mass (charged G a) (upperDamage D K U)≤
  mass (charged G a) D+C*mass (charged G a) (layer t U) := by
  unfold upperDamage
  apply (cover_mass cost.prices (Subset.refl _)).trans
  unfold mass
  rw [mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun _ _=>large _)
 have lo := budget (h.lower cost.density al) cost
 apply (cover_mass cost.prices (h.cover (Subset.refl U))).trans
 apply le_trans _ (mul_le_mul_of_nonneg_left up (by unfold factor;positivity:
  0≤factor C L))
 rw [factor,add_mul,one_mul,mul_assoc C]
 apply add_le_add le_rfl
 apply le_trans _ (mul_le_mul_of_nonneg_left lo c.le)
 unfold mass
 rw [mul_sum]
 exact sum_le_sum fun S m=>cost.size S m
structure Plan (t b:ℕ) (C γ ε:ℝ) (τ:ℕ→ℝ) (ρ r ξ η L:ℝ):Prop where
 threshold:∀j,0<τ j
 small:∀j,τ j≤ρ
 ceiling:ρ≤ε
 pos:0<ρ
 rate:0<r
 shrink:momentBound b*ρ≤r^2
 scale:r*2^t≤γ/2
 tolerance:0<ξ
 rowError:0<η
 lp:0<L
 low:Budgeted t τ C ξ L
 absorb:factor C L*C*(η*2^t)≤γ/4
theorem plan (t b:ℕ) (cp:0<C) (gp:0<γ) (ep:0<ε):
 ∃(τ:ℕ→ℝ) (ρ r ξ η L:ℝ),Plan t b C γ ε τ ρ r ξ η L := by
 let r := γ/2/2^t
 have rp:0<r := by unfold r;positivity
 have mp := momentBound_pos b
 let ρ := min ε (r^2/momentBound b)
 have pp:0<ρ := by unfold ρ;positivity
 obtain ⟨τ,ξ,L,tp,tc,xp,lp,bud⟩ := low_budget t cp pp
 let η := γ/4/(factor C L*C)/2^t
 have f:0<factor C L := by unfold factor;positivity
 refine ⟨τ,ρ,r,ξ,η,L,tp,tc,min_le_left _ _,pp,rp,?_,?_,xp,?_,lp,bud,?_⟩
 ·exact (le_div_iff₀' mp).mp (min_le_right _ _)
 ·exact (div_mul_cancel₀ _ (by positivity:(2:ℝ)^t≠0)).le
 ·unfold η;positivity
 unfold η
 rw [div_mul_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)]
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
open Link Reserve
theorem Plan.cost (p:Plan t b C γ ε τ ρ r ξ η L) (cp:0<C) (gp:0<γ)
 (al:a≤1) (h:History (active G D K a γ τ) U past)
 (low:LowCosts (lows t U) K (charged G a) v a C ξ)
 (high:Tops K (charged G a) C) (pair:RowBound G b a r η):
 mass (charged G a) (damage D K U)≤
  2*factor C L*mass (charged G a) D := by
 have lp := p.lp
 have f:0<factor C L := by unfold factor;positivity
 have ap := low.density
 let w := charged G a
 let W := damage D K U
 have top := (h.higher ap al p.small).total ap p.pos (weights G ap al) pair
  p.rate p.rowError gp p.shrink p.scale
  (η := 1/(2*(factor C L*C))) (by
    apply (mul_le_mul_iff_right₀ (by positivity:0<factor C L*C)).mp
    apply p.absorb.trans_eq
    field_simp
    norm_num)
 have q:mass w (layer t U)≤1/(2*(factor C L*C))*mass w W :=
  top.trans (mul_le_mul_of_nonneg_left (damaged_count ap al G W) (by positivity))
 have l := (h.damage_bound low al high p.low p.lp).trans
  (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left q cp.le)) f.le)
 have h':factor C L*(C*(1/(2*(factor C L*C))*mass w W))=mass w W/2 := by
  field_simp
 rw [mul_add,h'] at l
 change mass w W≤_+mass w W/2 at l
 change mass w W≤_
 linarith only [l]
theorem Plan.low_stopped (p:Plan t b C γ ε τ ρ r ξ η L)
 (h:Stopped (active G D K a γ τ) U)
 (ap:0<a) (l:I.card<t) (v:Live U I):
 mass (charged G a) (starRows (damage D K U) I)≤ε*reference t a I := by
 have lt:mass (charged G a) (starRows (damage D K U) I)<τ I.card*reference t a I :=
  lt_of_not_ge fun q=>h _ v (Or.inl ⟨l,q⟩)
 exact lt.le.trans (mul_le_mul_of_nonneg_right ((p.small _).trans p.ceiling)
  (by unfold reference;positivity))
theorem root_stopped (h:Stopped (active G D K a γ τ) U)
 (v:Live U e.val):
 ∑u∈G \ (G \ damage D K U),influence G a e u≤γ := by
 have eq:G \ (G \ damage D K U)=G∩damage D K U := by
  ext u
  constructor
  ·intro q
   obtain ⟨a,b⟩ := mem_sdiff.mp q
   exact mem_inter.mpr ⟨a,by_contra fun d=>b (mem_sdiff.mpr ⟨a,d⟩)⟩
  intro q
  obtain ⟨a,b⟩ := mem_inter.mp q
  exact mem_sdiff.mpr ⟨a,fun j=>(mem_sdiff.mp j).2 b⟩
 rw [eq]
 exact le_of_not_ge fun q=>h _ v (Or.inr ⟨e,rfl,q⟩)
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
open Link Reserve
open Trials Signed
variable {m d:ℕ} {R:Finset (Fin m)} {X Y:Finset (Fin m ↪ Fin n)}
 {f g:Fin m ↪ Fin n}
def destroyed (t:ℕ) (R:Finset (Fin m)) (Y:Finset (Fin m ↪ Fin n)) (S:Site n) :=
 sample t (points R) (sites Y (points R) S)
def kill (G:Family n t) (R:Finset (Fin m)) (Y:Finset (Fin m ↪ Fin n)) (S:Site n) :=
 (starRows G S∪destroyed t R Y S)∪layer t {S}
def survivors (R:Finset (Fin m)) (Y:Finset (Fin m ↪ Fin n)) (U:Finset (Site n)) :=
 Y.filter fun f=>Live U (points R f)
theorem common_copy (sep:DisjointCopies t Y) (i:f∈Y) (j:g∈Y)
 (p:e.val⊆points R f) (q:e.val⊆points R g):f=g := by
 by_contra ne
 have inc (d:Fin m ↪ Fin n) (s:e.val⊆points R d):e∈copies t d :=
  mem_filter.mpr ⟨mem_univ _,s.trans (map_subset_map.mpr (subset_univ _))⟩
 exact disjoint_left.mp (sep _ i _ j ne) (inc _ p) (inc _ q)
theorem protected_row (sep:DisjointCopies t Y) (m:f∈Y) (live:Live U (points R f))
 (p:e.val⊆points R f) (j:S∈U):e∉kill G R Y S := by
 intro h
 apply live _ j
 rcases mem_union.mp h with h|h
 ·rcases mem_union.mp h with h|h
  ·exact (mem_filter.mp h).2.trans p
  obtain ⟨_,g,l,q⟩ := mem_filter.mp h
  obtain ⟨a,s⟩ := mem_filter.mp l
  exact common_copy sep a m q p▸s
 rwa [←mem_singleton.mp (mem_filter.mp h).2]
theorem survivors_eq (inc:Y⊆X) (sep:DisjointCopies t Y)
 (R:Finset (Fin m)) (U:Finset (Site n)):
 sample t (points R) (survivors R Y U)=
  sample t (points R) X \ damage (sample t (points R) X \ sample t (points R) Y)
   (kill (sample t (points R) X) R Y) U := by
 ext e
 constructor
 ·intro m
  obtain ⟨l,f,i,q⟩ := mem_filter.mp m
  obtain ⟨j,s⟩ := mem_filter.mp i
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨l,f,inc j,q⟩,?_⟩
  intro b
  rcases mem_union.mp b with h|h
  ·exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨l,f,j,q⟩)
  obtain ⟨S,i,d⟩ := mem_biUnion.mp h
  exact protected_row sep j s q i d
 intro h
 obtain ⟨i,b⟩ := mem_sdiff.mp h
 have y:e∈sample t (points R) Y :=
  by_contra fun a=>b (mem_union_left _ (mem_sdiff.mpr ⟨i,a⟩))
 obtain ⟨l,f,m,q⟩ := mem_filter.mp y
 refine mem_filter.mpr ⟨l,f,mem_filter.mpr ⟨m,?_⟩,q⟩
 intro S j r
 apply b
 exact mem_union_right _ (mem_biUnion.mpr ⟨S,j,mem_union_left _ (mem_union_right _
  (mem_filter.mpr ⟨l,f,mem_filter.mpr ⟨m,r⟩,q⟩))⟩)
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
open Link Reserve
open Trials Signed
variable {m d:ℕ} {R:Finset (Fin m)} {X Y:Finset (Fin m ↪ Fin n)}
 {f g:Fin m ↪ Fin n}
theorem star_sites (inc:Y⊆X) (sep:DisjointCopies t Y) (tr:t≤R.card)
 (i:S.card≤t):(sites Y (points R) S).card≤degree (sample t (points R) X) S := by
 let F := fun f:Fin m ↪ Fin n=>starRows (tile t (points R f)) S
 have pair:(↑(sites Y (points R) S):Set (Fin m ↪ Fin n)).PairwiseDisjoint F := by
  intro f j g l ne
  apply disjoint_left.mpr
  intro e a b
  exact ne (common_copy sep (mem_filter.mp j).1 (mem_filter.mp l).1
   (e := e) (R := R) (mem_filter.mp (mem_filter.mp a).1).2
   (mem_filter.mp (mem_filter.mp b).1).2)
 have ne (f) (j:f∈sites Y (points R) S):(F f).Nonempty := by
  obtain ⟨Z,s,r,q⟩ := exists_subsuperset_card_eq (mem_filter.mp j).2 i
   (by rw [points,card_map];exact tr)
  exact ⟨⟨Z,q⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,r⟩,s⟩⟩
 apply (card_le_card_biUnion pair ne).trans
 apply card_le_card
 intro e h
 obtain ⟨f,j,a⟩ := mem_biUnion.mp h
 obtain ⟨l,b⟩ := mem_filter.mp a
 exact mem_filter.mpr ⟨mem_filter.mpr
  ⟨mem_univ _,f,inc (mem_filter.mp j).1,(mem_filter.mp l).2⟩,b⟩
theorem destroyed_size (Y:Finset (Fin m ↪ Fin n)) (t:ℕ) (R:Finset (Fin m))
 (S:Site n):
 (destroyed t R Y S).card≤2^m*(sites Y (points R) S).card := by
 rw [destroyed,←union_sample,Nat.mul_comm]
 apply card_biUnion_le.trans
 have b (f:Fin m ↪ Fin n) (_:f∈sites Y (points R) S):
  (atTile t R f).card≤2^m := by
  rw [atTile,card_map,tile_size]
  exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide)
   (by simpa using card_le_univ R))
 simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum b
theorem star_one (e:Face n t) (G:Family n t):
 starRows G e.val⊆{e} := by
 intro u h
 exact mem_singleton.mpr (Subtype.ext (eq_of_subset_of_card_le
  (mem_filter.mp h).2 (by rw [u.property,e.property])).symm)
theorem below_card (Y:Family n t) (p:∀e,w e≤1):
 mass w Y≤Y.card := by
 rw [←mass_unit]
 exact sum_le_sum fun e _=>p e
theorem kill_low (l:S.card<t) (G:Family n t) (R:Finset (Fin m))
 (Y:Finset (Fin m ↪ Fin n)):
 kill G R Y S=starRows G S∪destroyed t R Y S := by
 have q:layer t {S}= ∅ := by
  apply eq_empty_of_forall_notMem
  intro e h
  exact l.ne ((congrArg card (mem_singleton.mp (mem_filter.mp h).2)).symm.trans e.property)
 rw [kill,q,union_empty]
theorem kill_high (inc:Y⊆X) (sep:DisjointCopies t Y) (tr:t≤R.card)
 (ap:0<a) (al:a≤1) (big:1+(2:ℝ)^m≤C):
 Tops (kill (sample t (points R) X) R Y) (charged (sample t (points R) X) a) C := by
 let G := sample t (points R) X
 intro e
 have s:kill G R Y e.val⊆{e}∪destroyed t R Y e.val := by
  intro u h
  rcases mem_union.mp h with v|v
  ·exact union_subset_union (star_one e G) (Subset.refl _) v
  exact mem_union_left _ (mem_singleton.mpr (Subtype.ext (mem_singleton.mp (mem_filter.mp v).2)))
 have pos := fun u=>(weights G ap al u).1
 apply ((mono pos s).trans (union_mass pos _ _)).trans
 have p := (below_card (destroyed t R Y e.val) (fun u=>(weights G ap al u).2)).trans
  (Nat.cast_le.mpr ((destroyed_size Y t R e.val).trans (Nat.mul_le_mul_left _
    (star_sites inc sep tr e.property.le))))
 have q:(degree G e.val:ℝ)≤charged G a e := by
  by_cases m:e∈G
  ·rw [charged,if_pos m]
   exact_mod_cast (card_le_card (star_one e G)).trans_eq (card_singleton _)
  have zero:starRows G e.val= ∅ := eq_empty_of_forall_notMem
   fun _ i=>m ((mem_singleton.mp (star_one e G i))▸(mem_filter.mp i).1)
  rw [←star_degree,zero,card_empty,Nat.cast_zero]
  exact pos _
 rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at p
 have y := p.trans (mul_le_mul_of_nonneg_left q (by positivity))
 apply le_trans _ (mul_le_mul_of_nonneg_right big (pos e))
 rw [add_mul,one_mul]
 exact add_le_add (le_of_eq (sum_singleton _ _)) y
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
open Link Reserve
open Trials Signed
variable {m d:ℕ} {R:Finset (Fin m)} {X Y:Finset (Fin m ↪ Fin n)}
 {f g:Fin m ↪ Fin n}
theorem charge_sites (X:Finset (Fin m ↪ Fin n)) (R:Finset (Fin m)) (S:Site n):
 ((sites X (points R) S).card:ℝ)=∑f∈X,tilesAt R f S := by
 rw [sites,card_filter]
 push_cast
 apply sum_congr rfl
 intro f _
 by_cases m:S⊆points R f<;>simp [tilesAt,m]
theorem kill_cross (inc:Y⊆X) (lt:T.card<t) (R:Finset (Fin m)) (S:Site n):
 starRows (kill (sample t (points R) X) R Y T) S⊆destroyed t R X (S∪T) := by
 rw [kill_low lt]
 intro e h
 obtain ⟨m,i⟩ := mem_filter.mp h
 rcases mem_union.mp m with j|j
 ·obtain ⟨l,y⟩ := mem_filter.mp j
  obtain ⟨a,f,u,r⟩ := mem_filter.mp l
  exact mem_filter.mpr ⟨a,f,mem_filter.mpr ⟨u,(union_subset i y).trans r⟩,r⟩
 obtain ⟨a,f,u,r⟩ := mem_filter.mp j
 obtain ⟨b,y⟩ := mem_filter.mp u
 exact mem_filter.mpr ⟨a,f,mem_filter.mpr ⟨inc b,union_subset (i.trans r) y⟩,r⟩
theorem low_size (inc:Y⊆X) (sep:DisjointCopies t Y) (tr:t≤R.card)
 (ap:0<a) (al:a≤1) (big:(1+(2:ℝ)^m)*2≤C)
 (upper:StarBound (sample t (points R) X) a) (l:S.card<t):
 mass (charged (sample t (points R) X) a) (kill (sample t (points R) X) R Y S)≤
  C*reference t a S := by
 let G := sample t (points R) X
 rw [kill_low l]
 apply (below_card _ (fun e=>(weights G ap al e).2)).trans
 have b := (card_union_le (starRows G S) (destroyed t R Y S)).trans
  (Nat.add_le_add_left ((destroyed_size _ _ _ _).trans
    (Nat.mul_le_mul_left _ (star_sites inc sep tr l.le))) _)
 rw [←star_degree] at b
 apply (Nat.cast_le.mpr b).trans
 rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←one_add_mul]
 have h := upper S (mem_filter.mpr ⟨mem_univ _,l⟩)
 apply (mul_le_mul_of_nonneg_left h (by positivity:0≤1+(2:ℝ)^m)).trans
 rw [←mul_assoc]
 exact mul_le_mul_of_nonneg_right big (by unfold reference;positivity)
theorem star_weight (G:Family n t) (a:ℝ) (S:Site n):
 mass (charged G a) (starRows G S)=degree G S := by
 have q (e) (m:e∈starRows G S):charged G a e=1 := if_pos (mem_filter.mp m).1
 rw [mass,sum_congr rfl q,sum_const,nsmul_eq_mul,mul_one,star_degree]
theorem half_star (cnt:Counts G b a ε) (el:ε≤1/2) (tb:t≤b) (bn:b≤n)
 (ap:0<a) (l:S.card<t):
 reference t a S≤2*t.factorial*(degree G S:ℝ) := by
 have d := mul_le_mul_of_nonneg_left
  (Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le t S.card))) (Nat.cast_nonneg (α := ℝ) (degree G S))
 have r := (cnt.stars l tb (tb.trans bn)).1.trans d
 unfold reference
 linarith only [r,mul_le_mul_of_nonneg_right el
  (by positivity:0≤a*n^(t-S.card))]
theorem heavy_kill (cnt:Counts G b a ε) (el:ε≤1/2) (tb:t≤b) (bn:b≤n)
 (ap:0<a) (al:a≤1) (big:2*(t.factorial:ℝ)≤C)
 (R:Finset (Fin m)) (Y:Finset (Fin m ↪ Fin n)) (l:S.card<t):
 reference t a S≤C*mass (charged G a) (starRows (kill G R Y S) S) := by
 have s:starRows G S⊆starRows (kill G R Y S) S := by
  intro e h
  exact mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ h),(mem_filter.mp h).2⟩
 apply (half_star cnt el tb bn ap l).trans
 rw [←star_weight G a S]
 have p := fun e=>(weights G ap al e).1
 exact mul_le_mul big (mono p s) (nonneg p _) ((by positivity:0≤2*(t.factorial:ℝ)).trans big)
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
open Link Reserve
open Trials Signed
variable {m d:ℕ} {R:Finset (Fin m)} {X Y:Finset (Fin m ↪ Fin n)}
 {f g:Fin m ↪ Fin n}
def tilePrice (m t:ℕ):ℝ := 4*gain m t+(1+2^m)*2+4*t.factorial
theorem price_bounds (m t:ℕ):
 0<tilePrice m t∧4*gain m t≤tilePrice m t∧2^m≤tilePrice m t∧
 1+2^m≤tilePrice m t∧(1+2^m)*2≤tilePrice m t∧2*t.factorial≤tilePrice m t := by
 unfold tilePrice
 have l := gain_one m t
 have p := Nat.cast_nonneg (α := ℝ) t.factorial
 have q:(0:ℝ)≤2^m := by positivity
 exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
theorem choice_costs (inc:Y⊆X) (sep:DisjointCopies t Y) (tr:t≤R.card)
 (ap:0<a) (al:a≤1) (xp:0<ξ) (el:ε≤1/2)
 (tb:t≤b) (bn:b≤n) (np:1≤n)
 (cnt:Counts (sample t (points R) X) b a ε) (pair:LowerPairs t R a ξ X)
 (U:Finset (Site n)):
 LowCosts (lows t U) (kill (sample t (points R) X) R Y) (charged (sample t (points R) X) a)
  (fun S=>∑f∈X,tilesAt R f S) a (tilePrice m t) ξ∧
 Tops (kill (sample t (points R) X) R Y) (charged (sample t (points R) X) a)
  (tilePrice m t) := by
 obtain ⟨cp,gp,p,h,l,c⟩ := price_bounds m t
 have v := weights (sample t (points R) X) ap al
 have upper := cnt.upper_star (Subset.refl _) tb (tb.trans bn) (by linarith) ap
 refine ⟨⟨fun S j=>low_size inc sep tr ap al l upper (mem_filter.mp j).2,
  fun S j=>heavy_kill cnt el tb bn ap al c R Y (mem_filter.mp j).2,?_,
  enlarge pair.1 ap gp,fun e=>(v e).1,fun _=>sum_nonneg fun _ _=>Draw.bit_pos _,
  ap,cp,xp,np⟩,kill_high inc sep tr ap al h⟩
 intro T j S
 apply (below_card _ (fun e=>(v e).2)).trans
 apply (Nat.cast_le.mpr ((card_le_card (kill_cross inc (mem_filter.mp j).2 R S)).trans
  (destroyed_size _ _ _ _))).trans
 rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←charge_sites]
 exact mul_le_mul_of_nonneg_right p (Nat.cast_nonneg _)
theorem seed_cost (ap:0<a) (al:a≤1) (t:ℕ) (R:Finset (Fin m))
 (Y X:Finset (Fin m ↪ Fin n)):
 mass (charged (sample t (points R) X) a)
  (sample t (points R) X \ sample t (points R) Y)≤
  ((X \ Y).card:ℝ)*R.card.choose t := by
 apply (below_card _ (fun e=>(weights _ ap al e).2)).trans
 exact_mod_cast initial_damage t R Y X
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
open Link Reserve
def minimal (U:Finset (Site n)) := U.filter fun S=>∀I⊂S,Live U I
theorem min_subset:minimal U⊆U := filter_subset _ _
theorem live_min (S:Site n) (U:Finset (Site n)):Live (minimal U) S↔Live U S := by
 constructor
 ·intro h I i l
  let F := U.filter fun T=>T⊆S
  have m:I∈F := mem_filter.mpr ⟨i,l⟩
  obtain ⟨T,j,min⟩ := exists_min_image F card ⟨I,m⟩
  obtain ⟨q,d⟩ := mem_filter.mp j
  apply h T _ d
  apply mem_filter.mpr
  refine ⟨q,?_⟩
  intro Y s J u k
  have b:J⊆S := k.trans ((Finset.ssubset_iff_subset_ne.mp s).1.trans d)
  exact ((card_le_card k).trans_lt (card_lt_card s)).not_ge
   (min J (mem_filter.mpr ⟨u,b⟩))
 exact fun h T j=>h T (min_subset j)
theorem live_row (e:Face n t) (U:Finset (Site n)):
 Live U e.val↔Live (lows t (minimal U)) e.val∧e∉layer t (minimal U) := by
 rw [←live_min]
 constructor
 ·intro h
  exact ⟨fun S m=>h S (mem_filter.mp m).1,fun j=>
   h _ (mem_filter.mp j).2 (Subset.refl _)⟩
 rintro ⟨h,j⟩ S m i
 rcases ((card_le_card i).trans_eq e.property).eq_or_lt with eq|l
 ·have q := eq_of_subset_of_card_le i (e.property.trans eq.symm).le
  exact j (mem_filter.mpr ⟨mem_univ _,q▸m⟩)
 exact h S (mem_filter.mpr ⟨m,l⟩) i
theorem min_root {j:ℕ} (I:Face n (j-1)) (jp:1≤j)
 (m:(starRows (layer j (minimal U)) I.val).Nonempty):Live U I.val := by
 obtain ⟨S,l⟩ := m
 obtain ⟨u,i⟩ := mem_filter.mp l
 have lt:I.val.card<S.val.card := by rw [I.property,S.property];omega
 exact (mem_filter.mp (mem_filter.mp u).2).2 _ (Finset.ssubset_iff_subset_ne.mpr
  ⟨i,fun eq=>lt.ne (congrArg card eq)⟩)
theorem layer_lows (U:Finset (Site n)) (l:s<t):
 layer s (lows t U)=layer s U := by
 ext e
 simp [layer,lows,e.property,l]
def Light (G D:Family n t) (U:Finset (Site n)) (a ε:ℝ) :=
 ∀I:Site n,I.card<t→Live U I→
  mass (charged G a) (starRows D I)≤ε*reference t a I
def Heavy (G D:Family n t) (U:Finset (Site n)) (a:ℝ) :=
 ∀S∈U,reference t a S≤2*t.factorial*mass (charged G a) (starRows D S)
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
open Link Reserve
variable {j N:ℕ} {δ:ℝ}
theorem Heavy.layer_cost (heavy:Heavy G D U a) (ap:0<a) (al:a≤1)
 (I:Site n) (j:ℕ):
 (degree (layer j (minimal U)) I:ℝ)*(a*n^(t-j))≤
   2*t.factorial*(2^t*mass (charged G a) (starRows D I)) := by
 let F := starRows (layer j (minimal U)) I
 let P := F.image Subtype.val
 have eq:P.card=degree (layer j (minimal U)) I :=
  card_image_of_injective _ Subtype.val_injective
 have p := fun e=>(weights G ap al e).1
 have pay (S) (m:S∈P):
  a*n^(t-j)≤2*t.factorial*mass (charged G a) (starRows (starRows D I) S) := by
  obtain ⟨e,h,rfl⟩ := mem_image.mp m
  obtain ⟨l,d⟩ := mem_filter.mp h
  have q := heavy e.val (min_subset (mem_filter.mp l).2)
  rw [reference,e.property] at q
  rw [double_star,union_eq_left.mpr d]
  exact q
 have c := sum_le_sum pay
 rw [sum_const,nsmul_eq_mul,eq,←mul_sum] at c
 exact c.trans (mul_le_mul_of_nonneg_left (sum_stars p _ _) (by positivity))
def starPrice (t:ℕ):ℝ := 2*t.factorial*2^t
theorem starPrice_pos (t:ℕ):0<starPrice t := by
 have h:(0:ℝ)<t.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
 unfold starPrice;positivity
theorem Heavy.degree_bound (heavy:Heavy G D U a) (light:Light G D U a ε)
 (ap:0<a) (al:a≤1) (np:1≤n) (small:N*starPrice t*ε≤1)
 (jp:1≤j) (jt:j≤t) (I:Face n (j-1)):
 N*degree (layer j (minimal U)) I.val≤n := by
 rcases (starRows (layer j (minimal U)) I.val).eq_empty_or_nonempty with q|m
 ·rw [←star_degree,q,card_empty,mul_zero];exact Nat.zero_le _
 have l:I.val.card<t := by rw [I.property];omega
 have y := light _ l (min_root I jp m)
 have q := (heavy.layer_cost ap al I.val j).trans
  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y (by positivity)) (by positivity))
 rw [reference,I.property,show t-(j-1)=t-j+1 by omega,pow_succ] at q
 have z:(0:ℝ)<n := Nat.cast_pos.mpr np
 have b:(N:ℝ)*degree (layer j (minimal U)) I.val≤n := by
  apply (mul_le_mul_iff_left₀ (by positivity:(0:ℝ)<a*n^(t-j))).mp
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg N:(0:ℝ)≤_)).trans
  unfold starPrice at small
  linarith only [mul_le_mul_of_nonneg_right small (by positivity:(0:ℝ)≤n*(a*n^(t-j)))]
 exact_mod_cast b
theorem Heavy.delta_bound (heavy:Heavy G D U a) (light:Light G D U a ε)
 (ap:0<a) (al:a≤1) (np:1≤n) (small:N*starPrice t*ε≤1)
 (jp:1≤j) (jt:j≤t):
 N*delta (j-1) (layer j (minimal U))≤n := by
 rcases (univ:Family n (j-1)).eq_empty_or_nonempty with q|m
 ·rw [delta,q,sup_empty,Nat.bot_eq_zero,mul_zero];exact Nat.zero_le _
 obtain ⟨I,_,eq⟩ := exists_mem_eq_sup _ m (fun I=>degree (layer j (minimal U)) I.val)
 rw [delta,eq]
 exact heavy.degree_bound light ap al np small jp jt I
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
open Link Reserve
variable {j N:ℕ} {δ:ℝ}
theorem Heavy.empty_free (heavy:Heavy G D U a) (ap:0<a) (al:a≤1)
 (budget:2*t.factorial*mass (charged G a) D<a*n^t):
 ∅ ∉U := by
 intro m
 have h := heavy ∅ m
 rw [reference,card_empty,Nat.sub_zero] at h
 exact budget.not_ge (h.trans (mul_le_mul_of_nonneg_left
  (mono (fun e=>(weights G ap al e).1) (filter_subset _ _)) (by positivity)))
theorem Heavy.exceptional (heavy:Heavy G D U a) (light:Light G D U a ε)
 (ap:0<a) (al:a≤1) (np:1≤n) (small:N*starPrice t*ε≤1)
 (tp:1≤t) (budget:2*t.factorial*mass (charged G a) D<a*n^t):
 SmallFaces N t (lows t (minimal U))∧N*delta (t-1) (layer t (minimal U))≤n := by
 refine ⟨⟨?_,?_⟩,heavy.delta_bound light ap al np small tp le_rfl⟩
 ·intro S h
  obtain ⟨i,l⟩ := mem_filter.mp h
  exact ⟨nonempty_iff_ne_empty.mpr fun e=>heavy.empty_free ap al budget (e▸min_subset i),l⟩
 intro j p l
 rw [layer_lows _ l]
 exact heavy.delta_bound light ap al np small p l.le
theorem remaining (G D:Family n t) (ap:0<a) (al:a≤1) (S:Site n):
 (degree G S:ℝ)≤degree (G \ D) S+mass (charged G a) (starRows D S) := by
 have q:starRows G S⊆starRows (G \ D) S∪starRows D S := by
  intro e m
  obtain ⟨i,j⟩ := mem_filter.mp m
  by_cases l:e∈D
  ·exact mem_union_right _ (mem_filter.mpr ⟨l,j⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨i,l⟩,j⟩)
 have p := fun e=>(weights G ap al e).1
 rw [←star_weight G a S,←star_degree (G \ D)]
 exact ((mono p q).trans (union_mass p _ _)).trans
  (add_le_add (below_card _ fun e=>(weights G ap al e).2) le_rfl)
theorem Light.thick (light:Light G D U a ε)
 (cnt:Counts G b a δ) (dl:δ≤1/2) (tb:t≤b) (bn:b≤n)
 (ap:0<a) (al:a≤1) (small:4*t.factorial*ε≤1)
 (live:∀e∈G \ D,Live U e.val):
 Thick (G \ D) a (4*t.factorial) := by
 intro S m ne
 have l := (mem_filter.mp m).2
 obtain ⟨e,j⟩ := ne
 obtain ⟨u,s⟩ := mem_filter.mp j
 have q := (remaining G D ap al S).trans
  (add_le_add le_rfl (light S l (live_down (live _ u) s)))
 have r := (half_star cnt dl tb bn ap l).trans
  (mul_le_mul_of_nonneg_left q (by positivity))
 linarith only [r,mul_le_mul_of_nonneg_right small (by unfold reference;positivity:
  0≤reference t a S)]
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
open Link Reserve
open Trials Signed
variable {m d:ℕ} {R:Finset (Fin m)} {X Y:Finset (Fin m ↪ Fin n)}
 {f g:Fin m ↪ Fin n}
theorem History.heavy (h:History (active G D (kill G R Y) a γ τ) U past)
 (cnt:Counts G b a ε) (el:ε≤1/2) (tb:t≤b) (bn:b≤n)
 (ap:0<a) (al:a≤1):
 Heavy G (damage D (kill G R Y) U) U a := by
 intro S j
 have inc:kill G R Y S⊆damage D (kill G R Y) U :=
  fun _ m=>mem_union_right _ (mem_biUnion.mpr ⟨S,j,m⟩)
 have pos := fun e=>(weights G ap al e).1
 apply le_trans _ (mul_le_mul_of_nonneg_left (mono pos (star_incl inc S)) (by positivity))
 rcases (h.max_size j).eq_or_lt with l|l
 ·let e:Face n t := ⟨S,l⟩
  have m:e∈starRows (kill G R Y S) S := mem_filter.mpr
   ⟨mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_singleton_self _⟩),Subset.refl _⟩
  have q:a≤charged G a e := by
   unfold charged;split
   ·exact al
   exact le_rfl
  have fp:(1:ℝ)≤t.factorial := by exact_mod_cast Nat.factorial_pos t
  rw [reference,l,Nat.sub_self,pow_zero,mul_one]
  exact (le_mul_of_one_le_left ap.le (by linarith:1≤2*(t.factorial:ℝ))).trans
   (mul_le_mul_of_nonneg_left (q.trans (single_le_sum (fun e _=>pos e) m)) (by positivity))
 exact heavy_kill cnt el tb bn ap al le_rfl R Y l
theorem clean_survivor
 (j:e∈G \ damage D (kill G R Y) U):Live U e.val := by
 intro S i l
 obtain ⟨g,r⟩ := mem_sdiff.mp j
 apply r
 exact mem_union_right _ (mem_biUnion.mpr ⟨S,i,mem_union_left _
  (mem_union_left _ (mem_filter.mpr ⟨g,l⟩))⟩)
end
end Designs.Prune
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier
variable {A:Family n t} {e:Face n t} {Y:Finset (Fin n)}
 {M:Finset (Finset (Fin n))} {D J:ℕ} {c β:ℝ}
open Trials Signed Reserve Link Poisson
variable {w h:ℕ} {R:Finset (Fin w)} {X S:Finset (Fin w ↪ Fin n)}
 {L C₀ s ν:ℝ}
structure Retained (D b:ℕ) (a ε L C₀:ℝ) (A:Family n t):Prop where
 closure:Closed A a (3*L) C₀
 rows:∀e∈A,Supply A b a ε e
 off:∃Z:Family n t,∃M:Finset (Finset (Fin n)),
  SmallFaces D t M∧D*delta (t-1) Z≤n∧
  ∀e:Face n t,Live M e.val→e∉Z→Supply A b a ε e
end
end Designs.Pattern
end
end
section
section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {ι:Type} [DecidableEq ι] {n k t b:ℕ} {G:Family n t}
 {P:Finset (Finset ι)} {U V E:Finset ι} {x:ι}
 {z f:ι→Fin n} {y:Fin n} {a ε δ:ℝ}
open Fourier
variable {A:Family n t} {e:Face n t} {Y:Finset (Fin n)}
 {M:Finset (Finset (Fin n))} {D J:ℕ} {c β:ℝ}
open Trials Signed Reserve Link Poisson
variable {w h:ℕ} {R:Finset (Fin w)} {X S:Finset (Fin w ↪ Fin n)}
 {L C₀ s ν:ℝ}
open Draw
def Deletion (t:ℕ) :=
 ∀D b:ℕ,1≤D→t≤b→∀ε L:ℝ,0<ε→0<L→
 ∃C₀:ℝ,0<C₀∧∀w:ℕ,∀R:Finset (Fin w),t≤R.card→
  ∃ν:ℝ,0<ν∧∀s:ℝ,0<s→s≤1→ ∀ᶠ n:ℕ in atTop,
   pr (univ:Finset (Fin w ↪ Fin n)) (rate n t R s) (fun X=>
    ¬Robust (t := t) R (ν*s*n^t) (fun _=>Retained D b (tick s) ε L C₀) X)≤1/128
end
end Designs.Pattern
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
open Link Reserve
open Trials Signed
variable {m d:ℕ} {R:Finset (Fin m)} {X Y:Finset (Fin m ↪ Fin n)}
 {f g:Fin m ↪ Fin n}
variable {N b':ℕ} {δ x y q ν C₀ Λ:ℝ}
structure Tolerances (t b N:ℕ) (ε δ γ x:ℝ):Prop where
 dp:0<δ
 dl:δ≤1/2
 gp:0<γ
 xp:0<x
 loss:δ+lossConstant b*γ≤ε
 layers:N*starPrice t*x≤1
 stars:4*t.factorial*x≤1
theorem tolerances (t b:ℕ) (np:1≤N) (ep:0<ε):
 ∃δ γ x:ℝ,Tolerances t b N ε δ γ x := by
 have p := lossConstant_pos b
 have q := starPrice_pos t
 have f:(0:ℝ)<t.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
 have n:0<N := np
 let x := min (1/(N*starPrice t)) (1/(4*t.factorial))
 refine ⟨min (ε/2) (1/2),ε/2/lossConstant b,x,by positivity,min_le_right _ _,
  by positivity,by unfold x;positivity,?_,?_,?_⟩
 ·rw [mul_div_cancel₀ _ p.ne']
  exact (add_le_add (min_le_left _ _) le_rfl).trans_eq (add_halves _)
 ·exact (le_div_iff₀' (by positivity:0<N*starPrice t)).mp (min_le_left _ _)
 exact (le_div_iff₀' (by positivity:(0:ℝ)<4*t.factorial)).mp (min_le_right _ _)
def ClosureAt (G:Family n t) (a Λ C₀:ℝ) :=
 ∀A⊆G,StarBound A a→Thick A a (4*t.factorial)→Closed A a (3*Λ) C₀
theorem survivors_good (setup:Tolerances t b N ε δ γ x)
 (tp:1≤t) (tb:t≤b) (sb:b'≤b) (bn:b≤n)
 (ap:0<a) (al:a≤1) (cnt:Counts G b a δ) (cl:ClosureAt G a Λ C₀)
 (heavy:Heavy G D U a) (light:Light G D U a x)
 (live:∀e∈G \ D,Live U e.val) (budget:2*t.factorial*mass (charged G a) D<a*n^t)
 (roots:∀e:Face n t,Live U e.val→∑u∈G \ (G \ D),influence G a e u≤γ):
 Retained N b' a ε Λ C₀ (G \ D) := by
 have np := tp.trans (tb.trans bn)
 have dl := setup.dl.trans (by norm_num:(1:ℝ)/2≤1)
 have per (e:Face n t) (h:Live U e.val):Supply (G \ D) b' a ε e := by
  have low := (add_le_add le_rfl (mul_le_mul_of_nonneg_left (roots e h)
   (lossConstant_pos b).le)).trans setup.loss
  intro ι _ _ P U V z size inj e sub le
  exact cnt.supply ap al dl bn np low size inj e sub (le.trans sb)
 obtain ⟨s,d⟩ := heavy.exceptional light ap al np setup.layers tp budget
 exact ⟨cl _ sdiff_subset (cnt.upper_star sdiff_subset tb (tb.trans bn) dl ap)
  (light.thick cnt setup.dl tb bn ap al setup.stars live),
  fun e m=>per e (live e m),_,_,s,d,fun e l z=>per e ((live_row e U).mpr ⟨l,z⟩)⟩
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
open Link Reserve
open Trials Signed
variable {m d:ℕ} {R:Finset (Fin m)} {X Y:Finset (Fin m ↪ Fin n)}
 {f g:Fin m ↪ Fin n}
variable {N b':ℕ} {δ x y q ν C₀ Λ:ℝ}
def unitCost (t:ℕ) (R:Finset (Fin m)) (L:ℝ):ℝ :=
 2*t.factorial*(2*factor (tilePrice m t) L)*2*R.card.choose t
theorem unitCost_pos (t:ℕ) (tr:t≤R.card) (lp:0<L):
 0<unitCost t R L := by
 have f := (price_bounds m t).1
 have p := Nat.factorial_pos t
 have h := Nat.choose_pos tr
 unfold unitCost factor;positivity
theorem damage_small (ap:0<a) (np:1≤n) (sa:q≤2*a)
 (lp:0<L) (vp:0<ν) (cost:unitCost t R L*ν<1)
 (lim:((X \ Y).card:ℝ)≤ν*q*n^t)
 (pay:mass (charged G a) D≤
   2*factor (tilePrice m t) L*(((X \ Y).card:ℝ)*R.card.choose t)):
 2*t.factorial*mass (charged G a) D<a*n^t := by
 have f := (price_bounds m t).1
 have p:0<factor (tilePrice m t) L := by unfold factor;positivity
 have pos:0<n := np
 have u:((X \ Y).card:ℝ)≤ν*(2*a)*n^t := lim.trans
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sa vp.le) (by positivity))
 have b := pay.trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)) (by positivity))
 apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by positivity:0≤2*(t.factorial:ℝ)))
 unfold unitCost at cost
 linarith only [mul_lt_mul_of_pos_right cost (by positivity:0<a*(n:ℝ)^t)]
theorem Plan.robust (p:Plan t b (tilePrice m t) γ x τ ρ r ξ η L)
 (setup:Tolerances t b N ε δ γ x) (tp:1≤t) (tb:t≤b) (sb:b'≤b)
 (bn:b≤n) (ap:0<a) (al:a≤1) (sa:q≤2*a) (tr:t≤R.card)
 (vp:0<ν) (cost:unitCost t R L*ν<1)
 (cnt:Counts (sample t (points R) X) b a δ)
 (cl:ClosureAt (sample t (points R) X) a Λ C₀)
 (pair:LowerPairs t R a ξ X) (row:RowBound (sample t (points R) X) b a r η):
 Robust (t := t) R (ν*q*n^t) (fun _=>Retained N b' a ε Λ C₀) X := by
 intro Y i sep lim
 let G := sample t (points R) X
 let D := G \ sample t (points R) Y
 let K := kill G R Y
 obtain ⟨U,past,h,done⟩ := run (active G D K a γ τ)
 let S := survivors R Y U
 refine ⟨S,filter_subset _ _,?_⟩
 rw [union_sample,survivors_eq i sep]
 have np := tp.trans (tb.trans bn)
 have cp := (price_bounds m t).1
 obtain ⟨low,high⟩ := choice_costs i sep tr ap al p.tolerance setup.dl tb bn np cnt pair U
 have f:0<factor (tilePrice m t) L := add_pos one_pos (mul_pos cp p.lp)
 have pay := (p.cost cp setup.gp al h low high row).trans (mul_le_mul_of_nonneg_left
  (seed_cost ap al t R Y X) (by positivity))
 exact survivors_good setup tp tb sb bn ap al cnt cl (h.heavy cnt setup.dl tb bn ap al)
  (fun _ l j=>p.low_stopped done ap l j) (fun _ m=>clean_survivor m)
  (damage_small ap np sa p.lp vp cost lim pay)
  (fun _ j=>root_stopped done j)
end
end Designs.Prune
end
end
section
section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} {n k t s b:ℕ} {S T I:Site n} {U V P:Finset (Site n)}
 {G A D Z:Family n t} {e:Face n t} {w:Face n t→ℝ}
 {a C L ξ ε r:ℝ} {τ:ℕ→ℝ} {v:Site n→ℝ} {K:Site n→Family n t}
variable {past:Site n→Finset (Site n)}
variable {E:Family n t} {B:Face n t→Family n t} {u:Face n t}
 {γ η ρ:ℝ}
open Link Reserve
open Trials Signed
variable {m d:ℕ} {R:Finset (Fin m)} {X Y:Finset (Fin m ↪ Fin n)}
 {f g:Fin m ↪ Fin n}
variable {N b':ℕ} {δ x y q ν C₀ Λ:ℝ}
open Draw Poisson
theorem combine {α:Type} {A:Finset α} {p:ℝ} (hp:0≤p) (hs:p≤1)
 {F H J T:Finset α→Prop}
 (f:pr A p (fun X=>¬F X)≤1/512)
 (h:pr A p (fun X=>¬H X)≤1/512)
 (j:pr A p (fun X=>¬J X)≤1/512)
 (use:∀X,F X→H X→J X→T X):
 pr A p (fun X=>¬T X)≤1/128 := by
 rw [pr_split _ _ _ F,pr_split _ _ (fun X=>¬T X∧F X) H]
 apply le_trans _ (by norm_num:(1:ℝ)/512+1/512+1/512≤1/128)
 refine add_le_add (add_le_add (le_trans (pr_mono hp hs ?_) j)
  (le_trans (pr_mono hp hs ?_) h)) (le_trans (pr_mono hp hs ?_) f)
 ·exact fun X _ h y=>h.1.1 (use X h.1.2 h.2 y)
 ·exact fun _ _ z=>z.2
 exact fun _ _ z=>z.2
theorem deletion (tp:1≤t):Deletion t := by
 intro N b' np tb' ε Λ ep lp
 let b := max b' (3*t)
 have sb:b'≤b := le_max_left _ _
 have tb := tb'.trans sb
 have big:3*t≤b := le_max_right _ _
 obtain ⟨δ,γ,x,setup⟩ := tolerances t b np ep
 have f:(1:ℝ)≤t.factorial := by exact_mod_cast Nat.factorial_pos _
 obtain ⟨ξ₀,C₀,xp,cp,close⟩ := closure t (by linarith:(4:ℝ)≤4*t.factorial)
  (by positivity:0<3*Λ)
 refine ⟨C₀,cp,?_⟩
 intro m R tr
 obtain ⟨τ,ρ,r,ξ,η,L,p⟩ := plan t b (price_bounds m t).1 setup.gp setup.xp
 have u := unitCost_pos t tr p.lp
 let ν := (1/2)/unitCost t R L
 have vp:0<ν := by unfold ν;positivity
 have cost:unitCost t R L*ν<1 := by
  unfold ν
  rw [mul_div_cancel₀ _ u.ne']
  norm_num
 refine ⟨ν,vp,?_⟩
 intro s sp ss
 have ap := (half_pos sp).trans_le (tick_large sp.le ss)
 have sa:s≤2*tick s := by linarith [tick_large sp.le ss]
 have budget:(0:ℝ)<1/512 := by norm_num
 have dl := setup.dl.trans (by norm_num:(1:ℝ)/2≤1)
 filter_upwards [eventually_ge_atTop b,sample_counts b tr sp ss budget setup.dp,
  lower_pairs tr sp ss p.tolerance budget,lower_pairs tr sp ss xp budget,
  row_bound t big ap (tick_le _) dl p.rate p.rowError] with n bn cnt left right row
 apply combine (rate_nonneg _ _ _ sp.le) (rate_le _ _ _ _) cnt left right
 intro X counts pair cl
 have a:ClosureAt (sample t (points R) X) (tick s) Λ C₀ :=
  fun _ i h l=>close (tp.trans (tb.trans bn)) ap i h l cl.2
 exact p.robust setup tp tb sb bn ap (tick_le _) sa tr vp cost counts a pair (row _ counts)
end
end Designs.Prune
end
end
section
namespace Designs.Link
open Finset Reserve
open scoped Classical
theorem le_layer {n s:ℕ} (M:Finset (Finset (Fin n))) (U:Finset (Fin n)) (hU: #U+1=s):
 #{x | x∉U∧insert x U∈M}≤delta (s-1) (layer s M) := by
 subst hU
 refine le_trans (card_le_card ?_) (lost_le U (layer (#U+1) M))
 intro x hx
 obtain ⟨no,m⟩ := (mem_filter.mp hx).2
 exact mem_filter.mpr ⟨mem_univ _,no,mem_image.mpr ⟨⟨insert x U,card_insert_of_notMem no⟩,
  mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩⟩
end Designs.Link
end
section
namespace Designs.Step
open Finset Filter Trials Pattern Poisson Signed
open scoped Classical
variable {n t w q:ℕ}
def RR (t:ℕ) {n w} (U:Finset (Fin w)) (s ν c:ℝ) (G:Finset (Fin w ↪ Fin n)→Prop):Prop :=
 let p := Real.exp (-(s/(n.descFactorial w*(#U).choose t/n.choose t:ℕ)))
 c*∑Y with ¬∀V⊆Y,(∀i∈V,∀j∈V,i≠j→ #(univ.map i∩univ.map j)<t)→
  #(Y \ V)≤ν*s*n^t→∃S⊆V,G S,(1-p)^#Y*p^#Yᶜ≤1
theorem mem_atTile {U:Finset (Fin w)} {i:Fin w ↪ Fin n} {e:Face n t}:e∈atTile t U i↔e.1⊆U.map i := by
 rw [atTile,←place_tile];simp [tile]
theorem disj_iff {i j:Fin w ↪ Fin n}:Disjoint (copies t i) (copies t j)↔ #(univ.map i∩univ.map j)<t := by
 constructor
 ·intro h
  by_contra! c
  obtain ⟨S,s,e⟩ := exists_subset_card_eq c
  obtain ⟨a,b⟩ := subset_inter_iff.mp s
  exact disjoint_left.mp h (mem_filter.mpr ⟨mem_univ (⟨S,e⟩:Face n t),a⟩) (mem_filter.mpr ⟨mem_univ _,b⟩)
 ·intro h
  refine disjoint_left.mpr fun e a b=>h.not_ge ?_
  rw [←e.2]
  exact card_le_card (subset_inter (mem_filter.mp a).2 (mem_filter.mp b).2)
theorem rr_iff {U:Finset (Fin w)} {s ν c:ℝ} {G:Finset (Fin w ↪ Fin n)→Prop}:RR t U s ν c G↔
 c*pr univ (rate n t U s) (fun Y=>¬∀V⊆Y,DisjointCopies t V→((Y \ V).card:ℝ)≤ν*s*n^t→∃S⊆V,G S)≤1 := by
 unfold RR pr DisjointCopies
 simp only [disj_iff,sum_filter,powerset_univ,atom,rate,tick,Pattern.multiplicity,sub_sub_cancel,card_compl,card_univ]
 refine iff_of_eq ?_
 congr!
end Designs.Step
end
section
namespace Designs.Step
open Finset Filter Trials Pattern Poisson Signed Reserve Link Designs.Fourier
open scoped Classical
variable {n t w q:ℕ}
def Sm (q:ℕ) (M:Finset (Finset (Fin n))):Prop := ∅ ∉M∧∀U,q* #{x | x∉U∧insert x U∈M}≤n
theorem sm_union {D:ℕ} {M:Finset (Finset (Fin n))} {Z:Family n t} (ht:1≤t) (hq:q≤D)
 (h:SmallFaces D t M) (z:D*delta (t-1) Z≤n):Sm q (M∪Z.image Subtype.val) := by
 obtain ⟨lo,few⟩ := h
 have weak {a:ℕ} (c:D*a≤n):q*a≤n := (Nat.mul_le_mul_right _ hq).trans c
 refine ⟨fun a=>?_,fun U=>?_⟩
 ·rcases mem_union.mp a with a | a
  ·exact not_nonempty_empty (lo _ a).1
  ·obtain ⟨S,_,e⟩ := mem_image.mp a
   have := S.2;rw [e,card_empty] at this;omega
 ·rcases lt_trichotomy (#U+1) t with c | c | c
  ·refine weak ((Nat.mul_le_mul_left _ (le_trans (card_le_card ?_) (le_layer M U rfl))).trans (few _ (by omega) c))
   intro x hx
   obtain ⟨no,m⟩ := (mem_filter.mp hx).2
   refine mem_filter.mpr ⟨mem_univ _,no,(mem_union.mp m).resolve_right fun a=>?_⟩
   obtain ⟨S,_,e⟩ := mem_image.mp a
   have := S.2;rw [e,card_insert_of_notMem no] at this;omega
  ·refine weak ((Nat.mul_le_mul_left _ (le_trans (card_le_card ?_) (lost_le U Z))).trans z)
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
def GoodA (q:ℕ) (C a:ℝ) (A:Finset (Face n t)):Prop :=
 (∀W⊆A,∃Z:Finset (Finset (Fin n)),(∀z∈Z,#z<t)∧∑z∈Z,a*n^(t-#z)≤C* #W∧
   let B:Finset (Face n t) := {e | ∃z∈Z,z⊆e.1}
   ∀z,#z<t→(∀e∈A,z⊆e.1→e∈B)∨q* #{e∈A | z⊆e.1∧e∈W∪B}≤a*n^(t-#z))∧
 ∃M,Sm q M∧∀e:Face n t,(e∈A∨∀S∈M,¬S⊆e.1)→
  ∀m≤q,∀(P:Finset (Finset (Fin m))) J (z:Fin m ↪ Fin n),J.map z=e.1→(∀E∈P,#E=t∧¬E⊆J)→
  (1-1/q)*a^#P*n^(m-t)≤ #{g:Fin m ↪ Fin n | (∀i∈J,g i=z i)∧∀E∈P,∃e∈A,e.1=E.map g}
def XT (t:ℕ):Prop := ∀q:ℕ,∃C:ℝ,∀w (U:Finset (Fin w)),t≤ #U→∃ν>0,∀s>0,s≤1→ ∀ᶠ n in atTop,
 RR t (n := n) U s ν 128 fun S=>GoodA q C (1-Real.exp (-s)) {e:Face n t | ∃i∈S,e.1⊆U.map i}
theorem good_of_ret {A:Family n t} {a C:ℝ} (ht:1≤t) (h:Retained q q a (1/q) (q/12) C A):GoodA q C a A := by
 obtain ⟨cl,rows,Z,M,sm,dz,off⟩ := h
 refine ⟨fun W hW=>?_,M∪Z.image Subtype.val,sm_union ht le_rfl sm dz,fun e he m hm P J z hz hP=>?_⟩
 ·obtain ⟨R,hR,cost,light⟩ := cl W hW
  refine ⟨R,fun z hz=>(mem_filter.mp (hR hz)).2,cost,fun z hz=>?_⟩
  rcases light z (mem_filter.mpr ⟨mem_univ _,hz⟩) with h | h
  ·left;intro e he hs
   obtain ⟨y,hy,hh⟩ := mem_biUnion.mp (h (mem_filter.mpr ⟨he,hs⟩))
   exact mem_filter.mpr ⟨mem_univ _,y,hy,(mem_filter.mp hh).2⟩
  ·right
   refine le_trans (le_of_eq ?_) h
   rw [show 4*(3*((q:ℝ)/12))=q by ring]
   congr 2;congr 1
   ext e
   simp only [mem_filter,mem_inter,mem_union,mem_biUnion,starRows,mem_univ,true_and]
   constructor
   ·rintro ⟨a,b,c | ⟨y,hy,c⟩⟩
    exacts [⟨⟨a,b⟩,.inl c⟩,⟨⟨a,b⟩,.inr ⟨y,hy,a,c⟩⟩]
   ·rintro ⟨⟨a,b⟩,c | ⟨y,hy,_,c⟩⟩
    exacts [⟨a,b,.inl c⟩,⟨a,b,.inr ⟨y,hy,c⟩⟩]
 ·have sup:Supply A q a (1/q) e := by
   rcases he with he | he
   ·exact rows e he
   ·exact off e (fun S hS=>he S (mem_union_left _ hS)) fun h=>he e.1 (mem_union_right _ (mem_image_of_mem _ h)) (Subset.refl _)
  have h := sup (P := P) (U := J) (V := univ) (z := z) (fun E hE=>(hP E hE).1) z.injective.injOn
   (by rw [←hz,map_eq_image]) (subset_univ _) (by simpa using hm)
  have r:req P univ J=P := filter_eq_self.mpr fun E hE=>⟨subset_univ _,(hP E hE).2⟩
  have tJ: #J=t := by rw [←card_map z,hz,e.2]
  rw [Pattern.expected,r,tJ,card_univ,Fintype.card_fin,←mul_assoc] at h
  refine h.trans (Nat.cast_le.mpr ((card_le_card ?_).trans (card_image_le (f := fun g:Fin m ↪ Fin n=>(g:Fin m→Fin n)))))
  intro f hf
  obtain ⟨h1,h2,h3⟩ := (mem_filter.mp hf).2
  rw [coe_univ,Set.injOn_univ] at h1
  refine mem_image.mpr ⟨⟨f,h1⟩,mem_filter.mpr ⟨mem_univ _,fun i hi=>h2 i (.inl hi),fun E hE=>?_⟩,rfl⟩
  obtain ⟨e',m',h⟩ := mem_image.mp (h3 E (r.symm▸hE))
  exact ⟨e',m',h.trans (by ext;simp)⟩
theorem tiles_eq (U:Finset (Fin w)) (S:Finset (Fin w ↪ Fin n)):S.biUnion (atTile t U)=({e:Face n t | ∃i∈S,e.1⊆U.map i}:Finset (Face n t)) := by
 ext e;simp [mem_atTile]
theorem good_mono {A:Family n t} {a C:ℝ} {p:ℕ} (ht:1≤t) (ha:0≤a) (le:q≤p) (h:GoodA p C a A):GoodA q C a A := by
 obtain ⟨cl,M,⟨e0,small⟩,sup⟩ := h
 have le':(q:ℝ)≤p := Nat.cast_le.mpr le
 refine ⟨fun W hW=>?_,M,⟨e0,fun U=>(Nat.mul_le_mul_right _ le).trans (small U)⟩,fun e he m hm P J z hz hP=>le_trans ?_ (sup e he m (hm.trans le) P J z hz hP)⟩
 ·obtain ⟨Z,hZ,cost,light⟩ := cl W hW
  refine ⟨Z,hZ,cost,fun z hz=>(light z hz).imp_right fun h=>le_trans ?_ h⟩
  gcongr
 ·have q0:(0:ℝ)<q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h=>by
   have c := card_le_univ J
   rw [←card_map z,hz,e.2,Fintype.card_fin] at c;omega)
  gcongr
theorem robust_mono {U:Finset (Fin w)} {s ν:ℝ} {c:ℕ} {R:Finset (Family n t)→Family n t→Prop} {G:Finset (Fin w ↪ Fin n)→Prop}
 (hs:0≤ s) (h:pr univ (rate n t U s) (fun Y=>¬Robust U (ν*s*n^t) R Y)≤1/c)
 (use:∀S,R (S.image (atTile t U)) (S.biUnion (atTile t U))→G S):RR t U s ν c G := by
 rw [rr_iff]
 have h := (pr_mono (rate_nonneg _ _ _ hs) (rate_le _ _ _ _) (fun Y _ (no:¬∀V⊆Y,DisjointCopies t V→((Y \ V).card:ℝ)≤ν*s*n^t→∃S⊆V,G S) (ok:Robust U (ν*s*n^t) R Y)=>
  no fun V v sep cost=>by
   obtain ⟨S,i,r⟩ := ok V v sep cost
   exact ⟨S,i,use S r⟩)).trans h
 rcases Nat.eq_zero_or_pos c with rfl | hc
 ·simp
 ·have:(0:ℝ)<c := Nat.cast_pos.mpr hc
  rwa [le_div_iff₀' this] at h
theorem xt_of_del (ht:1≤t) (h:Pattern.Deletion t):XT t := by
 intro q
 obtain ⟨C,_,h⟩ := h (q+t) (q+t) (by omega) (by omega) (1/(q+t:ℕ)) ((q+t:ℕ)/12) (by positivity) (by positivity)
 refine ⟨C,fun w U hU=>?_⟩
 obtain ⟨ν,vp,h⟩ := h w U hU
 refine ⟨ν,vp,fun s hs h1=>?_⟩
 filter_upwards [h s hs h1] with n h
 refine robust_mono (c := 128) hs.le (by exact_mod_cast h) fun S r=>?_
 rw [←tiles_eq]
 exact good_mono ht (tick_pos hs.le) (by omega) (good_of_ret ht r)
end Designs.Step
end
section
namespace Designs.Step
theorem q1:∀t:ℕ,2≤t→XT t := fun _ ht=>xt_of_del (by omega) (Prune.deletion (by omega))
end Designs.Step
end
theorem OMA.solution : OMA.R_SteinerSystems_infinitely_many_steiner_t5_R2.H1 := Designs.Step.q1
