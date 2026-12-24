import OMAReductions.R_SteinerSystems_infinitely_many_steiner_t4_R2
import Mathlib
-- Problem: Steiner systems: infinitely many with t = 4, step R2.H4
-- The same statement and proof as step R3.H4 of Erdos722.erdos_722, filed by the same author.
-- Credit: @gearashi
-- Source: https://github.com/methuku-git-hub/ordinary-designs-lean/tree/5cfa8c31c6c37b527ba1541de214ee1827c43cb7/OrdinaryDesigns
/-!
# The existence of designs from the reserve theorem

This is a port, in one file, of a part of the public Lean development ordinary-designs-lean by Abhishek Methuku with
OpenAI Codex (source above, Apache License 2.0), namely of what its modules MatchingStep, Higher and
ComplexInduction need.
The development formalizes Hitting times for designs in random hypergraphs by Dong Yeap Kang, Hyunwoo Lee and Abhishek
Methuku.

Changes: the original is written for Lean 4.35.0, and some proofs were adapted to Lean 4.33.1 and the Mathlib version used
here. The modules are joined, declarations that are not needed, comments and optional blanks are removed.
The sections at the end are new. They bring the theorem to the wording of the step, in which every notion is written out.

Outline.
* Fractional decompositions of dense complexes with exact sums, by a local correction with inclusion and exclusion.
* A random greedy packing in rounds. Each round avoids collisions and keeps degrees nearly regular by the conditional local
  lemma, which bounds the probability that a given set survives (sections on rounds and matchings). The case t = 1 follows.
* Sparse requests are served from fresh lists without conflicts (sections on requests and local service).
* Induction on t for all dense complexes: serve the exceptional faces by decompositions of their links, take the reserve of
  the premise, pack almost everything else, cover the leftover with ports and let the reserve absorb the rest (sections on
  links, reserve steps and complex induction).
* This holds with positive probability for random lists of blocks on the complete complex. So some family of k-subsets covers
  each t-subset exactly once.
-/
section
section
namespace Designs
open Finset
noncomputable section
abbrev Face (n r:ℕ) := {U:Finset (Fin n) // U.card=r}
abbrev Family (n r:ℕ) := Finset (Face n r)
variable {n k t h:ℕ}
def d (k t:ℕ) := k-t
def b (k t:ℕ) := k.choose t
def N (n t:ℕ) := n.choose t
def B (n k t:ℕ) := (n-t).choose (d k t)
def L (k t j:ℕ) := (k-j).choose (t-j)
def degree (G:Family n k) (U:Finset (Fin n)):ℕ :=
 (G.filter fun T=>U⊆T.val).card
def delta (j:ℕ) (G:Family n k):ℕ :=
 (univ:Family n j).sup fun U=>degree G U.val
def covered (t:ℕ) (G:Family n k):Family n t :=
 univ.filter fun e=>0<degree G e.val
def IsPacking (t:ℕ) (P:Family n k):Prop := delta t P≤1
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
@[simp] theorem delta_empty:delta j (∅ :Family n k)=0 := by
  apply Nat.eq_zero_of_le_zero
  unfold delta
  exact Finset.sup_le fun e _=>by simp [degree]
end Designs
end
end
section
section
namespace Designs
open Finset
variable {n k t j v:ℕ}
theorem degree_union {D G:Family n k} (disj:Disjoint D G) (U:Finset (Fin n)):
 degree (D∪G) U=degree D U+degree G U := by
 unfold degree
 rw [filter_union,card_union_of_disjoint (disj.mono (filter_subset _ _) (filter_subset _ _))]
theorem delta_union (j:ℕ) (D G:Family n k):
 delta j (D∪G)≤delta j D+delta j G := by
 apply Finset.sup_le
 intro U _
 unfold degree
 rw [filter_union]
 exact (card_union_le _ _).trans
  (Nat.add_le_add (degree_le_delta D U) (degree_le_delta G U))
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
theorem flag_count (D:Family n k) (U:Face n j) (hj:j≤t):
 ∑e:Face n t with U.val⊆e.val,degree D e.val=
  degree D U.val*L k t j := by
 simp only [degree,card_filter (fun T:Face n k=>_)]
 rw [sum_comm]
 have inner (T:Face n k):
  (∑e:Face n t with U.val⊆e.val,if e.val⊆T.val then 1 else 0)=
    (if U.val⊆T.val then 1 else 0)*L k t j := by
  rw [←card_filter,filter_filter]
  by_cases hu:U.val⊆T.val
  ·rw [if_pos hu,one_mul,interval_card U T.val hj hu,T.property,L]
  ·rw [if_neg hu,zero_mul,card_eq_zero]
   exact eq_empty_of_forall_notMem fun e he=>hu
    ((mem_filter.mp he).2.1.trans (mem_filter.mp he).2.2)
 rw [sum_mul]
 exact sum_congr rfl fun T _=>inner T
theorem covered_degree_le (D:Family n k) (U:Face n j) (hj:j≤t):
 degree (covered t D) U.val≤degree D U.val*L k t j := by
 rw [←flag_count D U hj]
 let A := (univ:Family n t).filter fun e=>U.val⊆e.val
 have sub:((covered t D).filter fun e=>U.val⊆e.val)⊆A :=
  filter_subset_filter _ (subset_univ _)
 unfold degree
 apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>Nat.zero_le _)
 rw [←sum_const_nat (m := 1) (f := fun _=>1) (s := (covered t D).filter
  fun e=>U.val⊆e.val) (fun _ _=>rfl) |>.trans (Nat.mul_one _)]
 exact sum_le_sum fun _ h=>(mem_filter.mp (mem_filter.mp h).1).2
end Designs
end
end
section
section
namespace Designs
open Finset
noncomputable section
open scoped Classical
variable {n k t h m v J K κ:ℕ}
abbrev Candidate (k:ℕ) (e:Face n t) := {T:Face n k // e.val⊆T.val}
abbrev Lists (n k t m:ℕ) := (e:Face n t)→Fin m→Candidate k e
def seen (x:Lists n k t m):Family n k :=
 univ.biUnion fun e=>univ.image fun r=>(x e r).val
end
end Designs
end
end
section
section
namespace Designs
open Finset
noncomputable section
variable {n k t j v m J K:ℕ}
def Divisible (k:ℕ) (g:Face n t→ℕ):Prop :=
 ∀j<t,∀U:Face n j,L k t j∣∑e:Face n t with U.val⊆e.val,g e
theorem covered_delta (ht:1≤t) (hkt:t≤k) (D:Family n k):
 delta (t-1) (covered t D)≤delta (t-1) D*(d k t+1) := by
 have eq:L k t (t-1)=d k t+1 := by
  unfold L d
  rw [show t-(t-1)=1 by omega,Nat.choose_one_right]
  omega
 apply Finset.sup_le
 intro U _
 have b := covered_degree_le (t := t) D U (Nat.sub_le _ _)
 rw [eq] at b
 exact b.trans (Nat.mul_le_mul_right _ (degree_le_delta D U))
end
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
theorem lower_degree (D:Family n k) (U:Face n j) (hjr:j≤r) (hrk:r≤k):
 degree D U.val≤n^(r-j)*delta r D := by
 have pos:0<L k r j := Nat.choose_pos (Nat.sub_le_sub_right hrk j)
 apply (Nat.le_mul_of_pos_right (degree D U.val) pos).trans
 rw [←flag_count D U hjr]
 apply (sum_le_sum (fun e _=>degree_le_delta D e)).trans
 rw [sum_const,Nat.nsmul_eq_mul]
 exact Nat.mul_le_mul_right _ (full_degree_le U hjr)
def touching (k:ℕ) (G:Family n t):Family n k :=
 G.biUnion fun e=>univ.filter fun T=>e.val⊆T.val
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
variable {n k t m r s:ℕ}
def appendLists (n k t r s:ℕ):
    Lists n k t r×Lists n k t s ≃ Lists n k t (r+s) where
 toFun z e := Fin.append (z.1 e) (z.2 e)
 invFun x := (fun e j=>x e (Fin.castAdd s j),fun e j=>x e (Fin.natAdd r j))
 left_inv _ := Prod.ext (funext fun _=>funext fun _=>Fin.append_left _ _ _)
  (funext fun _=>funext fun _=>Fin.append_right _ _ _)
 right_inv _ := funext fun _=>Fin.append_castAdd_natAdd
theorem seen_append (x:Lists n k t r) (y:Lists n k t s):
 seen x∪seen y⊆seen (appendLists n k t r s (x,y)) := by
 intro T ht
 rcases mem_union.mp ht with h | h
 ·obtain ⟨e,he,h⟩ := mem_biUnion.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact mem_biUnion.mpr ⟨e,he,mem_image.mpr
   ⟨Fin.castAdd s i,mem_univ _,congrArg Subtype.val (Fin.append_left _ _ _)⟩⟩
 ·obtain ⟨e,he,h⟩ := mem_biUnion.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact mem_biUnion.mpr ⟨e,he,mem_image.mpr
   ⟨Fin.natAdd r i,mem_univ _,congrArg Subtype.val (Fin.append_right _ _ _)⟩⟩
theorem two_trials {α β γ:Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ] (e:α×β ≃ γ)
 (hn:2≤n) (bad:Finset γ) (first:Finset α)
 (err:n^2*first.card≤Fintype.card α)
 (next:∀x∉first,n^2*(univ.filter fun y=>e (x,y)∈bad).card≤Fintype.card β):
 n*bad.card≤Fintype.card γ := by
 let c := fun x=>(univ.filter fun y=>e (x,y)∈bad).card
 have count:bad.card=∑x,c x := by
  have eq:(univ.filter fun z=>e z∈bad).card=bad.card :=
   card_equiv e fun z=>by simp
  rw [←eq,card_filter,←univ_product_univ,sum_product]
  simp only [c,card_filter]
 have bound (x:α) (_:x∈(univ:Finset α)):
  n^2*c x≤(if x∈first then n^2*Fintype.card β else 0)+Fintype.card β := by
  by_cases h:x∈first
  ·rw [if_pos h]
   apply le_trans _ (Nat.le_add_right _ _)
   exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans_eq card_univ)
  ·rw [if_neg h,zero_add]
   exact next x h
 have le := sum_le_sum bound
 rw [←mul_sum,←count,sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,
  sum_const,sum_const,card_univ,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,
  ←Nat.mul_assoc,Nat.mul_comm first.card] at le
 have h2 := le.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (Fintype.card β) err) _)
 rw [←Fintype.card_congr e,Fintype.card_prod]
 apply Nat.le_of_mul_le_mul_left _ (by omega:0<n)
 rw [←Nat.mul_assoc,←sq]
 apply h2.trans
 rw [←two_mul]
 exact Nat.mul_le_mul_right _ hn
theorem split_size {κ:ℕ} (hn:2^κ<n) (sz:n≤2^(κ*m)):
 ∃r s:ℕ,m=r+s∧n≤2^(3*κ*r)∧n≤2^(3*κ*s) := by
 have hm:2≤ m := by
  by_contra! lt
  have le:κ*m≤κ := (Nat.mul_le_mul_left κ (show m≤1 by omega)).trans_eq (Nat.mul_one _)
  exact hn.not_ge (sz.trans (Nat.pow_le_pow_right (by decide) le))
 refine ⟨m/2,m-m/2,by omega,?_,?_⟩<;>
  apply sz.trans<;>apply Nat.pow_le_pow_right (by decide)<;>
   rw [Nat.mul_comm 3,Nat.mul_assoc]<;>exact Nat.mul_le_mul_left _ (by omega)
end
end Designs
end
end
section
section
namespace Designs.Residual
open Finset
open scoped Classical
noncomputable section
variable {n k t κ M G:ℕ}
def Reliable (t κ M:ℕ) (p:Family n k→Prop):Prop :=
 ∀m,n≤2^(κ*m)→
  n^M*(univ.filter fun x:Lists n k t m=>¬p (seen x)).card≤
    Fintype.card (Lists n k t m)
theorem Reliable.mono {P Q:Family n k→Prop} (ok:Reliable t κ M P)
 (f:∀X,P X→Q X):Reliable t κ M Q := by
 intro m size
 refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (ok m size)
 intro x hx
 exact mem_filter.mpr ⟨mem_univ _,fun h=>(mem_filter.mp hx).2 (f _ h)⟩
theorem bind {P Q:Family n k→Prop} (big:2^κ<n)
 (one:Reliable t (3*κ) (M*2) P)
 (two:∀X,P X→Reliable t (3*κ) (M*2) (fun Y=>Q (X∪Y)))
 (mono:∀{X Y},X⊆Y→Q X→Q Y) (hm:1≤M):
 Reliable t κ M Q := by
 intro m size
 obtain ⟨r,s,rfl,sz,sz'⟩ := split_size big size
 have hn:2≤n := by have := Nat.two_pow_pos κ;omega
 have hn':2≤n^M := hn.trans (Nat.le_self_pow (by omega) _)
 have err := one r sz
 rw [pow_mul] at err
 refine two_trials (appendLists n k t r s) hn' _ _ err ?_
 intro x hx
 have hp:P (seen x) := by simpa using hx
 have next := two _ hp s sz'
 rw [pow_mul] at next
 refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) next
 intro y hy
 simp only [mem_filter,mem_univ,true_and] at hy ⊢
 exact fun h=>hy (mono (seen_append x y) h)
def Fill (g:Face n t→ℕ) (F X:Family n k):Prop :=
 ∃P:Family n k,Disjoint P F∧P⊆X∧∀e,degree P e.val=g e
theorem fill_mono {g:Face n t→ℕ} {F X Y:Family n k}
 (sub:X⊆Y) (ok:Fill g F X):Fill g F Y := by
 obtain ⟨P,dj,inc,eq⟩ := ok
 exact ⟨P,dj,inc.trans sub,eq⟩
def debit (g:Face n t→ℕ) (P:Family n k) (e:Face n t) := g e-degree P e.val
theorem debit_divisible {g:Face n t→ℕ} {P:Family n k}
 (div:Divisible k g) (le:∀e,degree P e.val≤g e):Divisible k (debit g P) := by
 intro j hj U
 have eq:(∑e:Face n t with U.val⊆e.val,debit g P e)+
  degree P U.val*L k t j=∑e:Face n t with U.val⊆e.val,g e := by
  rw [←flag_count P U hj.le,←sum_add_distrib]
  exact sum_congr rfl fun e _=>Nat.sub_add_cancel (le e)
 have h := div j hj U
 rw [←eq] at h
 exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left _ _)).mpr h
def SolvesAt (n k t v κ M C:ℕ):Prop :=
 ∀U:Family n t,C*delta (t-1) U≤n→
 ∀g:Face n t→ℕ,(∀e,g e≤v)→(∀e,e∉U→ g e=v)→Divisible k g→
 ∀F:Family n k,C*delta t F≤B n k t→Reliable t κ M (Fill g F)
def Solves (k t v κ M:ℕ):Prop :=
 ∃C:ℕ,1≤C∧∃n₀:ℕ,∀n≥n₀,SolvesAt n k t v κ M C
def UnitRows:Prop :=
 ∀k t κ M:ℕ,k>t→1≤t→1≤κ→1≤M→Solves k t 1 κ M
end
end Designs.Residual
end
end
section
section
namespace Designs.Residual
open Finset
noncomputable section
variable {n k t κ M C L v:ℕ} {P Q F X Y:Family n k} {U:Family n t}
 {g:Face n t→ℕ}
def Serve (L:ℕ) (V W:Family n t) (F X:Family n k):Prop :=
 ∃Q:Family n k,Disjoint Q F∧Q⊆X∧IsPacking t Q∧
  (∀e∈V,degree Q e.val=if e∈W then 1 else 0)∧
  L*delta (t-1) (covered t Q)≤n
end
end Designs.Residual
end
end
section
section
namespace Designs.Request
open Finset
open scoped Classical
noncomputable section
variable {n k t j A:ℕ} {V W:Family n t} {Q:Family n k}
def load (V W:Family n t) (Q:Family n k) (S:Finset (Fin n)) :=
 degree V S+degree W S+degree Q S
def Budget (A:ℕ) (V W:Family n t) (Q:Family n k):Prop :=
 ∀S:Finset (Fin n),S.card<t→
  A^(t-S.card)*load V W Q S≤n^(t-S.card)
def Fits (A:ℕ) (V W:Family n t) (Q:Family n k) (S:Finset (Fin n)) :=
 A^(t-S.card)*(load V W Q S+1)≤n^(t-S.card)
theorem start (ha:1≤A) (sub:W⊆V)
 (b:2*A^t*delta (t-1) V≤n):Budget A V W (∅ :Family n k) := by
 intro S h
 let U:Face n S.card := ⟨S,rfl⟩
 have d:degree V S≤n^((t-1)-S.card)*delta (t-1) V :=
  lower_degree V U (by omega) (Nat.sub_le _ _)
 have h0:degree (∅ :Family n k) S=0 := by simp [degree]
 have sum:load V W (∅ :Family n k) S≤2*(n^((t-1)-S.card)*delta (t-1) V) := by
  rw [load,h0]
  have := degree_mono sub S
  omega
 calc
  _≤A^t*(2*(n^((t-1)-S.card)*delta (t-1) V)) :=
   Nat.mul_le_mul (Nat.pow_le_pow_right ha (Nat.sub_le _ _)) sum
  _=n^((t-1)-S.card)*(2*A^t*delta (t-1) V) := by ring
  _≤n^((t-1)-S.card)*n := Nat.mul_le_mul_left _ b
  _=_ := by rw [←pow_succ,show (t-1)-S.card+1=t-S.card by omega]
theorem degree_sum (P:Family n j) (S:Finset (Fin n)):
 ∑x:Fin n,degree P (insert x S)=j*degree P S := by
 unfold degree
 simp only [card_filter]
 rw [sum_comm,mul_sum]
 apply sum_congr rfl
 intro T _
 by_cases h:S⊆T.val
 ·simp only [insert_subset_iff,h,and_true,ite_true,mul_one]
  rw [←card_filter,filter_mem_eq_inter,univ_inter,T.property]
 simp [insert_subset_iff,h]
theorem load_sum (hk:t≤k) (V W:Family n t) (Q:Family n k) (S:Finset (Fin n)):
 ∑x:Fin n,load V W Q (insert x S)≤k*load V W Q S := by
 unfold load
 rw [sum_add_distrib,sum_add_distrib,degree_sum,degree_sum,degree_sum,Nat.mul_add,
  Nat.mul_add]
 exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hk)
  (Nat.mul_le_mul_right _ hk)) le_rfl
def blocked (A:ℕ) (V W:Family n t) (Q:Family n k) (S:Finset (Fin n)) :=
 univ.filter fun x=>S.card<t∧x∉S∧¬Fits A V W Q (insert x S)
theorem blocked_bound (hk:t≤k) (hn:0<n) (ha:A≤n)
 (budget:Budget A V W Q) (S:Finset (Fin n)):
 A*(blocked A V W Q S).card≤2*k*n := by
 by_cases h:S.card<t
 case neg=>simp [blocked,h]
 let r := t-(S.card+1)
 have prev:t-S.card=r+1 := by unfold r;omega
 have pos:0<n^r := Nat.pow_pos hn
 have step (x:Fin n) (hx:x∈blocked A V W Q S):
  n^r≤2*A^r*load V W Q (insert x S) := by
  obtain ⟨_,_,new,bad⟩ := mem_filter.mp hx
  unfold Fits at bad
  rw [card_insert_of_notMem new] at bad
  have lt:n^r<A^r*(load V W Q (insert x S)+1) := lt_of_not_ge bad
  have nz:0<load V W Q (insert x S) := by
   by_contra! he
   rw [Nat.eq_zero_of_le_zero he,zero_add,mul_one] at lt
   exact lt.not_ge (Nat.pow_le_pow_left ha _)
  have le := Nat.mul_le_mul_left (A^r)
   (show load V W Q (insert x S)+1≤2*load V W Q (insert x S) by omega)
  exact (lt.le.trans le).trans_eq (by ring)
 have s := sum_le_sum step
 rw [sum_const,Nat.nsmul_eq_mul,←mul_sum] at s
 have bound := (sum_le_univ_sum_of_nonneg (s := blocked A V W Q S)
  (f := fun x=>load V W Q (insert x S)) (fun _=>Nat.zero_le _)).trans
  (load_sum hk V W Q S)
 have b := budget S h
 rw [prev,pow_succ,pow_succ] at b
 apply Nat.le_of_mul_le_mul_right _ pos
 calc
  _=A*((blocked A V W Q S).card*n^r) := Nat.mul_assoc ..
  _≤A*(2*A^r*(k*load V W Q S)) :=
   Nat.mul_le_mul_left _ (s.trans (Nat.mul_le_mul_left _ bound))
  _=2*k*(A^r*A*load V W Q S) := by ring
  _≤2*k*(n^r*n) := Nat.mul_le_mul_left _ b
  _=_ := by ring
end
end Designs.Request
end
end
section
section
namespace Designs.Request
open Finset
open scoped Classical
noncomputable section
variable {n k t A R:ℕ} {V W:Family n t} {Q F:Family n k}
def Safe (A:ℕ) (V W:Family n t) (Q:Family n k) (e:Face n t) (T:Face n k) :=
 ∀S⊆T.val,S.card≤t→¬S⊆e.val→Fits A V W Q S
def obstruction (A:ℕ) (V W:Family n t) (Q:Family n k) (U:Face n (k-1)) :=
 U.val.powerset.biUnion fun S=>(blocked A V W Q S).image fun x=>insert x U.val
theorem obstruction_size (hk:t≤k) (hn:0<n) (ha:A≤n)
 (budget:Budget A V W Q) (U:Face n (k-1)):
 A*(obstruction A V W Q U).card≤2^k*(2*k*n) := by
 unfold obstruction
 apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
 rw [mul_sum]
 apply (sum_le_sum (g := fun _=>2*k*n) (fun S _=>
  (Nat.mul_le_mul_left _ card_image_le).trans (blocked_bound hk hn ha budget S))).trans
 rw [sum_const,Nat.nsmul_eq_mul,card_powerset,U.property]
 exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 1))
theorem shadow_bound (hk:t<k) (hn:2*k≤n) (e:Face n t):
 degree (univ:Family n (k-1)) e.val*n≤B n k t*(2*k) := by
 rw [full_degree e (by omega)]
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
def cost (k:ℕ) := 2^k*(2*k)*(2*k)
theorem unsafe_count (hk:t<k) (hn:2*k≤n) (ha:A≤n)
 (budget:Budget A V W Q) (e:Face n t):
 A*(univ.filter fun T:Candidate k e=>¬Safe A V W Q e T.val).card≤
  cost k*B n k t := by
 let D := (univ:Family n (k-1)).filter fun U=>e.val⊆U.val
 have count:(univ.filter fun T:Candidate k e=>¬Safe A V W Q e T.val).card≤
  (D.biUnion (obstruction A V W Q)).card := by
  apply card_le_card_of_injOn (fun T=>T.val.val) _ (fun _ _ _ _ eq=>
   Subtype.ext (Subtype.ext eq))
  intro T h
  have no := (mem_filter.mp h).2
  unfold Safe at no
  push Not at no
  obtain ⟨S,hS,ss,ne,bad⟩ := no
  obtain ⟨x,hx,hxe⟩ := not_subset.mp ne
  have hxT := hS hx
  let U:Face n (k-1) := ⟨T.val.val.erase x,by rw [card_erase_of_mem hxT,T.val.property]⟩
  have hU:U∈D := mem_filter.mpr ⟨mem_univ _,subset_erase.mpr ⟨T.property,hxe⟩⟩
  have obs:x∈blocked A V W Q (S.erase x) := by
   have pos := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
   refine mem_filter.mpr ⟨mem_univ _,?_,notMem_erase _ _,?_⟩
   ·rw [card_erase_of_mem hx]
    omega
   rwa [insert_erase hx]
  exact mem_biUnion.mpr ⟨U,hU,mem_biUnion.mpr ⟨_,mem_powerset.mpr
   (erase_subset_erase x hS),mem_image.mpr ⟨x,obs,insert_erase hxT⟩⟩⟩
 apply (Nat.mul_le_mul_left _ (count.trans card_biUnion_le)).trans
 rw [mul_sum]
 apply (sum_le_sum (fun U _=>obstruction_size hk.le (by omega) ha budget U)).trans
 rw [sum_const,Nat.nsmul_eq_mul]
 have h:D.card*n≤B n k t*(2*k) := shadow_bound hk hn e
 calc
  _=(2^k*(2*k))*(D.card*n) := by ring
  _≤(2^k*(2*k))*(B n k t*(2*k)) := Nat.mul_le_mul_left _ h
  _=_ := by unfold cost;ring
def bad (A:ℕ) (V W:Family n t) (Q F:Family n k) (e:Face n t) :=
 univ.filter fun T:Candidate k e=>T.val∈F∨¬Safe A V W Q e T.val
theorem bad_count_at (hk:t<k) (hn:2*k≤n) (ha:A≤n)
 (big:2*R*cost k≤A) (budget:Budget A V W Q)
 (e:Face n t) (hf:2*R*degree F e.val≤B n k t):
 R*(bad A V W Q F e).card≤B n k t := by
 let X := univ.filter fun T:Candidate k e=>T.val∈F
 let Y := univ.filter fun T:Candidate k e=>¬Safe A V W Q e T.val
 have x:X.card≤degree F e.val := by
  apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ eq=>Subtype.ext eq)
  intro T h
  exact mem_filter.mpr ⟨(mem_filter.mp h).2,T.property⟩
 have bx := (Nat.mul_le_mul_left (2*R) x).trans hf
 have by':2*R*Y.card≤B n k t := by
  have pos:0<cost k := Nat.mul_pos
   (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) (by omega)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [←Nat.mul_assoc,Nat.mul_comm (cost k)]
  exact (Nat.mul_le_mul_right _ big).trans (unsafe_count hk hn ha budget e)
 have sub:bad A V W Q F e⊆X∪Y := by
  intro T h
  exact mem_union.mpr ((mem_filter.mp h).2.imp
   (fun a=>mem_filter.mpr ⟨mem_univ _,a⟩) (fun a=>mem_filter.mpr ⟨mem_univ _,a⟩))
 apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le X Y))).trans
 rw [Nat.mul_add]
 rw [Nat.mul_assoc] at bx by'
 omega
end
end Designs.Request
end
end
section
section
namespace Designs.Request
open Finset
open scoped Classical
noncomputable section
variable {n k t A m:ℕ} {V W:Family n t} {Q F:Family n k} {e:Face n t} {T:Face n k}
theorem insert_degree {j:ℕ} {D:Family n j} {U:Face n j} (hu:U∉D)
 (S:Finset (Fin n)):
 degree (insert U D) S=degree D S+if S⊆U.val then 1 else 0 := by
 unfold degree
 rw [filter_insert]
 split
 ·rw [card_insert_of_notMem (fun h=>hu (mem_filter.mp h).1)]
 simp
theorem budget_insert (ev:e∈V) (ew:e∉W) (et:e.val⊆T.val) (fresh:T∉Q)
 (cap:Budget A V (V \ W) Q) (ok:Safe A V (V \ W) Q e T):
 Budget A V (V \ insert e W) (insert T Q) := by
 have decomp:V \ W=insert e (V \ insert e W) := by
  ext f
  by_cases eq:f=e<;>simp [eq,ev,ew]
 have no:e∉V \ insert e W := by simp
 intro S hs
 by_cases h:S⊆T.val∧¬S⊆e.val
 ·have b := ok S h.1 hs.le h.2
  unfold Fits load at b
  rw [decomp,insert_degree no,if_neg h.2,add_zero] at b
  rw [load,insert_degree fresh,if_pos h.1,←Nat.add_assoc]
  exact b
 have eq:(S⊆T.val)↔(S⊆e.val) :=
  ⟨fun s=>Classical.byContradiction (fun a=>h ⟨s,a⟩),fun s=>s.trans et⟩
 have b := cap S hs
 rw [load,decomp,insert_degree no] at b
 simp only [load,insert_degree fresh,eq]
 rw [←Nat.add_assoc,Nat.add_right_comm _ (degree Q S),
  Nat.add_assoc (degree V S)]
 exact b
def available (W:Family n t) (x:Lists n k t m):Family n k :=
 W.biUnion fun f=>univ.image fun j=>(x f j).val
theorem available_mono (x:Lists n k t m) {U:Family n t} (h:W⊆U):
 available W x⊆available U x := by
 intro T ht
 obtain ⟨f,hf,hh⟩ := mem_biUnion.mp ht
 exact mem_biUnion.mpr ⟨f,h hf,hh⟩
structure State (A:ℕ) (V W:Family n t) (F:Family n k)
 (x:Lists n k t m) (Q:Family n k):Prop where
 clean:Disjoint Q F
 present:Q⊆available W x
 pack:IsPacking t Q
 root:∀f∈V,degree Q f.val=if f∈W then 1 else 0
 cap:Budget A V (V \ W) Q
theorem extend {x:Lists n k t m} (s:State A V W F x Q) (ev:e∈V) (ew:e∉W)
 (j:Fin m) (good:x e j∉bad A V (V \ W) Q F e):
 State A V (insert e W) F x (insert (x e j).val Q) := by
 let T := (x e j).val
 have et:e.val⊆T.val := (x e j).property
 have safe:Safe A V (V \ W) Q e T := Classical.byContradiction fun h=>
  good (mem_filter.mpr ⟨mem_univ _,Or.inr h⟩)
 have tf:T∉F := fun h=>good (mem_filter.mpr ⟨mem_univ _,Or.inl h⟩)
 have de:degree Q e.val=0 := by simpa [ew] using s.root e ev
 have fresh:T∉Q := by
  intro h
  exact de.not_gt (card_pos.mpr ⟨T,mem_filter.mpr ⟨h,et⟩⟩)
 have avoid (f:Face n t) (ne:f≠e) (sub:f.val⊆T.val):
  f∉V∧degree Q f.val=0 := by
  have ns:¬f.val⊆e.val := fun h=>ne (Subtype.ext
   (eq_of_subset_of_card_le h (e.property.trans f.property.symm).le))
  have h := safe f.val sub f.property.le ns
  simp only [Fits,f.property,Nat.sub_self,pow_zero,one_mul,load] at h
  refine ⟨fun hf=>?_,by omega⟩
  have pos:0<degree V f.val :=
   card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,Subset.refl _⟩⟩
  omega
 refine ⟨disjoint_insert_left.mpr ⟨tf,s.clean⟩,?_,?_,?_,
  budget_insert ev ew et fresh s.cap safe⟩
 ·exact insert_subset (mem_biUnion.mpr ⟨e,mem_insert_self _ _,
   mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩)
   (s.present.trans (available_mono x (subset_insert _ _)))
 ·apply Finset.sup_le
  intro f _
  rw [insert_degree fresh]
  split
  ·rename_i sub
   by_cases eq:f=e
   ·rw [eq,de]
   rw [(avoid f eq sub).2]
  rw [add_zero]
  exact (degree_le_delta Q f).trans s.pack
 intro f hf
 rw [insert_degree fresh]
 by_cases eq:f=e
 ·simp [eq,de,et]
 have no:¬f.val⊆T.val := fun h=>(avoid f eq h).1 hf
 rw [if_neg no,add_zero,s.root f hf]
 simp [eq]
end
end Designs.Request
end
end
section
section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section
variable {n k t:ℕ}
abbrev Column (n k t:ℕ) := Lists n k t 1
def root (ht:t≤k) (T:Face n k):Face n t :=
 let s := exists_subset_card_eq (s := T.val) (n := t) (T.property.symm▸ht)
 ⟨s.choose,s.choose_spec.2⟩
theorem incident (ht:t≤k) (T:Face n k):(root ht T).val⊆T.val :=
 (exists_subset_card_eq (s := T.val) (n := t) (T.property.symm▸ht)).choose_spec.1
def atRow (ht:t≤k) (S:Family n k) (e:Face n t) (T:Candidate k e):Prop :=
 T.val∈S∧root ht T.val=e
def overlay (ht:t≤k) (S:Family n k) (x:Column n k t):Column n k t :=
 fun e j=>if h:∃T,atRow ht S e T then h.choose else x e j
theorem forced {S:Family n k} (ht:t≤k) (pack:IsPacking t S)
 (x:Column n k t) {T:Face n k} (hT:T∈S):
 (overlay ht S x (root ht T) 0).val=T := by
 have h:∃V,atRow ht S (root ht T) V := ⟨⟨T,incident ht T⟩,hT,rfl⟩
 rw [overlay,dif_pos h]
 have he := (degree_le_delta S (root ht T)).trans pack
 exact card_le_one.mp he _ (mem_filter.mpr ⟨h.choose_spec.1,h.choose.property⟩)
  _ (mem_filter.mpr ⟨hT,incident ht T⟩)
theorem original (ht:t≤k) (S:Family n k) (x:Column n k t) (e:Face n t)
 (h:¬∃T,atRow ht S e T):overlay ht S x e 0=x e 0 := by
 rw [overlay,dif_neg h]
theorem overlap {S T:Family n k} {x y:Column n k t} (ht:t≤k)
 (pack:IsPacking t T) (eq:overlay ht S x=overlay ht T y):
 T⊆seen x∪(S∩T) := by
 intro V hv
 have ha:(overlay ht S x (root ht V) 0).val=V := eq.symm▸forced ht pack y hv
 by_cases h:∃U,atRow ht S (root ht V) U
 ·rw [overlay,dif_pos h] at ha
  exact mem_union_right _ (mem_inter.mpr ⟨ha▸h.choose_spec.1,hv⟩)
 rw [original _ _ _ _ h] at ha
 exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_univ _,mem_image.mpr ⟨0,mem_univ _,ha⟩⟩)
def alphabet (ht:t≤k) (e:Face n t):Candidate k e ≃ Fin (B n k t) :=
 Fintype.equivFinOfCardEq (by
  unfold Candidate
  rw [Fintype.card_subtype]
  exact full_degree e ht)
theorem collisions (ht:t≤k) (S T:Family n k):
 (univ.filter fun z:Column n k t×Column n k t=>
   overlay ht S z.1=overlay ht T z.2).card≤
    Fintype.card (Column n k t)*B n k t^(S∩T).card := by
 let W (z:Column n k t×Column n k t):Column n k t :=
  fun e j=>if ∃U,atRow ht T e U then z.2 e j else z.1 e j
 let V (z:Column n k t×Column n k t): ↥(S∩T)→Fin (B n k t) :=
  fun U=>alphabet ht _ (z.1 (root ht U.val) 0)
 let c := fun z=>(W z,V z)
 have size:(univ:Finset (Column n k t×(↥(S∩T)→Fin (B n k t)))).card=
  Fintype.card (Column n k t)*B n k t^(S∩T).card := by
  rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
 rw [←size]
 refine card_le_card_of_injOn c (fun _ _=>mem_univ _) ?_
 intro z hz w hw eq
 have ez := (mem_filter.mp hz).2
 have ew := (mem_filter.mp hw).2
 have localEq (e:Face n t):z.1 e 0=w.1 e 0∧z.2 e 0=w.2 e 0 := by
  have g:W z e 0=W w e 0 := congrArg (fun p=>p.1 e 0) eq
  have f:overlay ht S z.1 e 0=overlay ht T z.2 e 0 := congrFun (congrFun ez e) 0
  have f':overlay ht S w.1 e 0=overlay ht T w.2 e 0 := congrFun (congrFun ew e) 0
  by_cases a:∃U,atRow ht T e U
  ·simp only [W,if_pos a] at g
   refine ⟨?_,g⟩
   by_cases b:∃U,atRow ht S e U
   ·rw [overlay,overlay,dif_pos a,dif_pos b] at f
    have hu:b.choose.val∈S∩T := mem_inter.mpr
     ⟨b.choose_spec.1,f.symm▸a.choose_spec.1⟩
    have hg:V z ⟨_,hu⟩=V w ⟨_,hu⟩ := congrArg (fun p=>p.2 ⟨_,hu⟩) eq
    have e' := (alphabet ht _).injective hg
    change z.1 (root ht b.choose.val) 0=w.1 (root ht b.choose.val) 0 at e'
    rw [b.choose_spec.2] at e'
    exact e'
   rw [original _ _ _ _ b,overlay,dif_pos a] at f f'
   exact f.trans f'.symm
  simp only [W,if_neg a] at g
  refine ⟨g,?_⟩
  rw [original _ _ _ _ a] at f f'
  rw [←f,←f']
  by_cases b:∃U,atRow ht S e U
  ·rw [overlay,overlay,dif_pos b,dif_pos b]
  rw [original _ _ _ _ b,original _ _ _ _ b,g]
 exact Prod.ext (funext fun e=>funext fun j=>by rw [Subsingleton.elim j 0];exact (localEq e).1)
  (funext fun e=>funext fun j=>by rw [Subsingleton.elim j 0];exact (localEq e).2)
end
end Designs.Sampling
end
end
section
section
namespace Designs.Branch
open Finset
open scoped Classical
noncomputable section
variable {α:Type} [DecidableEq α] {S:Finset (Finset α)} {r:ℕ}
 {M:Finset α→Finset α} {P:α→Prop}
def Spread (r:ℕ) (S:Finset (Finset α)) :=
 ∀T:Finset α,r^T.card*(S.filter fun Q=>T⊆Q).card≤S.card
def step (S:Finset (Finset α)) (M:Finset α→Finset α) :=
 S.biUnion fun Q=>(M Q).image (fun B=>insert B Q)
structure Fresh (S:Finset (Finset α)) (M:Finset α→Finset α) (P:α→Prop) (r:ℕ):
 Prop where
 old:∀Q∈S,∀B∈Q,¬P B
 new:∀Q∈S,∀B∈M Q,P B
 size:∀Q∈S,(M Q).card=r
theorem mem_step {U:Finset α}:
 U∈step S M↔∃Q∈S,∃B∈M Q,insert B Q=U := by
 simp only [step,mem_biUnion,mem_image]
theorem Fresh.size_step (ok:Fresh S M P r):(step S M).card=S.card*r := by
 have undo (Q) (hq:Q∈S) (B) (hb:B∈M Q):
  (insert B Q).filter (fun T=>¬P T)=Q := by
  rw [filter_insert,if_neg (not_not.mpr (ok.new Q hq B hb)),
   filter_eq_self.mpr (ok.old Q hq)]
 unfold step
 rw [card_biUnion]
 ·apply sum_const_nat
  intro Q hq
  rw [card_image_of_injOn,ok.size Q hq]
  intro B hb C hc eq
  change insert B Q=insert C Q at eq
  have h:B∈insert C Q := eq▸mem_insert_self _ _
  exact (mem_insert.mp h).resolve_right (fun hh=>ok.old Q hq B hh (ok.new Q hq B hb))
 intro Q hq R hr ne
 apply disjoint_left.mpr
 intro U hu hv
 obtain ⟨B,hb,rfl⟩ := mem_image.mp hu
 obtain ⟨C,hc,eq⟩ := mem_image.mp hv
 exact ne ((undo Q hq B hb).symm.trans (eq▸undo R hr C hc))
theorem first:Spread r ({∅}:Finset (Finset α)) := by
 intro T
 by_cases h:T= ∅
 ·simp [h]
 simp [filter_singleton,h]
theorem Fresh.advance (ok:Fresh S M P r) (prev:Spread r S):
 Spread r (step S M) := by
 intro T
 rw [ok.size_step]
 by_cases h:∃B∈T,P B
 ·obtain ⟨B,hb,p⟩ := h
  have bound:((step S M).filter fun U=>T⊆U).card≤
   (S.filter fun Q=>T.erase B⊆Q).card := by
   apply card_le_card_of_injOn (fun U=>U.erase B)
   ·intro U hU
    obtain ⟨s,sub⟩ := mem_filter.mp hU
    obtain ⟨Q,hq,C,hc,rfl⟩ := mem_step.mp s
    have eq := (mem_insert.mp (sub hb)).resolve_right (fun b=>ok.old Q hq B b p)
    subst C
    dsimp only
    rw [erase_insert (fun b=>ok.old Q hq B b p)]
    refine mem_filter.mpr ⟨hq,?_⟩
    intro V hv
    exact (mem_insert.mp (sub (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
   intro U hU V hV eq
   change U.erase B=V.erase B at eq
   rw [←insert_erase ((mem_filter.mp hU).2 hb),eq,insert_erase ((mem_filter.mp hV).2 hb)]
  have power:T.card=(T.erase B).card+1 := (card_erase_add_one hb).symm
  apply (Nat.mul_le_mul_left _ bound).trans
  rw [power,pow_succ,Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (prev _)
 let R := S.filter fun Q=>T⊆Q
 have inc:((step S M).filter fun U=>T⊆U)⊆step R M := by
  intro U hU
  obtain ⟨s,sub⟩ := mem_filter.mp hU
  obtain ⟨Q,hq,C,hc,rfl⟩ := mem_step.mp s
  refine mem_step.mpr ⟨Q,mem_filter.mpr ⟨hq,?_⟩,C,hc,rfl⟩
  intro B hb
  exact (mem_insert.mp (sub hb)).resolve_left fun eq=>h ⟨B,hb,eq.symm▸ok.new Q hq C hc⟩
 have rest:Fresh R M P r :=
  ⟨fun Q hq=>ok.old Q (mem_filter.mp hq).1,fun Q hq=>ok.new Q (mem_filter.mp hq).1,
   fun Q hq=>ok.size Q (mem_filter.mp hq).1⟩
 apply (Nat.mul_le_mul_left _ (card_le_card inc)).trans
 rw [rest.size_step,←Nat.mul_assoc]
 exact Nat.mul_le_mul_right _ (prev _)
end
end Designs.Branch
end
end
section
section
namespace Designs.Extension
open Finset Request
open scoped Classical
noncomputable section
variable {n k t A r C:ℕ} {P V W:Family n t} {F Q:Family n k} {e:Face n t}
def Through (P:Family n t) (e:Face n t) (B:Face n k) :=
 e.val⊆B.val∧∀f:Face n t,f.val⊆B.val→f=e∨f∈P
def options (P:Family n t) (F:Family n k) (e:Face n t) :=
 univ.filter fun B:Candidate k e=>B.val∉F∧Through P e B.val
def Many (C:ℕ) (P:Family n t) (F:Family n k) (e:Face n t) :=
 n^d k t≤C*(options P F e).card
def fanout (n k t C:ℕ) := n^d k t/(4*C)+1
def capacity (k C:ℕ) := 4*C*cost k
theorem fanout_bounds (k n t:ℕ) (hc:1≤C):
 n^d k t≤4*C*fanout n k t C∧
 cost k*B n k t≤capacity k C*fanout n k t C := by
 have up:n^d k t≤4*C*fanout n k t C := by
  rw [Nat.mul_comm]
  exact ((Nat.div_lt_iff_lt_mul (by omega:0<4*C)).mp (Nat.lt_succ_self _)).le
 refine ⟨up,?_⟩
 have bd:B n k t≤n^d k t :=
  (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
 apply (Nat.mul_le_mul_left _ (bd.trans up)).trans_eq
 unfold capacity;ring
theorem branches (hk:t<k) (hc:1≤C) (big:4*C≤n) (h:Many C P F e):
 2*fanout n k t C≤(options P F e).card := by
 have large:4*C≤n^d k t := big.trans (Nat.le_self_pow (by unfold d;omega) _)
 apply Nat.le_of_mul_le_mul_left _ (by omega:0<2*C)
 rw [←Nat.mul_assoc,show 2*C*2=4*C by ring,fanout,Nat.mul_succ]
 have low := Nat.mul_div_le (n^d k t) (4*C)
 rw [Nat.mul_assoc 2]
 unfold Many at h
 omega
theorem capacity_pos (hk:t<k) (hc:1≤C):1≤capacity k C := by
 unfold capacity cost
 exact Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) (by omega))
theorem choose_options (hk:t<k) (hn:2*k≤n) (ha:A≤n) (ap:1≤A)
 (rich:2*r≤(options P F e).card) (room:cost k*B n k t≤A*r)
 (cap:Budget A V (V \ W) Q):
 ∃M:Family n k,M.card=r∧∀B∈M,
  Through P e B∧∃b:Candidate k e,b.val=B∧b∉bad A V (V \ W) Q F e := by
 let U := univ.filter fun T:Candidate k e=>¬Safe A V (V \ W) Q e T.val
 have small:U.card≤r := Nat.le_of_mul_le_mul_left
  ((unsafe_count hk hn ha cap e).trans room) ap
 have enough:r≤(options P F e \ U).card :=
  (show r≤(options P F e).card-U.card by omega).trans (le_card_sdiff _ _)
 obtain ⟨S,sub,size⟩ := exists_subset_card_eq enough
 refine ⟨S.image Subtype.val,(card_image_of_injective _ Subtype.val_injective).trans size,?_⟩
 intro B hb
 obtain ⟨b,mem,rfl⟩ := mem_image.mp hb
 obtain ⟨op,yes⟩ := mem_sdiff.mp (sub mem)
 obtain ⟨_,clean,ok⟩ := mem_filter.mp op
 refine ⟨ok,b,rfl,?_⟩
 intro miss
 exact yes (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp miss).2.resolve_left clean⟩)
end
end Designs.Extension
end
end
section
section
namespace Designs.Extension
open Finset Request
open scoped Classical
noncomputable section
variable {n k t A r C:ℕ} {P V W:Family n t} {F Q:Family n k} {e:Face n t}
structure Routed (P W:Family n t) (F Q:Family n k):Prop where
 fresh:Disjoint Q F
 pack:IsPacking t Q
 serve:∀e∈W,degree Q e.val=1
 trace:∀B∈Q,∃e∈W,Through P e B
def catalog (n:ℕ) (hk:t≤k):Lists n k t (B n k t) :=
 fun e=>(Sampling.alphabet hk e).symm
def Good (hk:t≤k) (A:ℕ) (P V W:Family n t) (F Q:Family n k) :=
 State A V W F (catalog n hk) Q∧∀B∈Q,∃e∈W,Through P e B
theorem next (hk:t<k) (hn:2*k≤n) (ha:A≤n) (ap:1≤A)
 (rich:2*r≤(options P F e).card) (room:cost k*B n k t≤A*r)
 (ev:e∈V) (ew:e∉W) (ok:Good hk.le A P V W F Q):
 ∃M:Family n k,M.card=r∧∀B∈M,e.val⊆B.val∧
  Good hk.le A P V (insert e W) F (insert B Q) := by
 obtain ⟨M,size,mem⟩ := choose_options hk hn ha ap rich room ok.1.cap
 refine ⟨M,size,?_⟩
 intro B hb
 obtain ⟨through,b,rfl,allow⟩ := mem B hb
 refine ⟨through.1,?_,?_⟩
 ·let j := Sampling.alphabet hk.le e b
  have eq:catalog n hk.le e j=b := (Sampling.alphabet hk.le e).symm_apply_apply _
  have add := Request.extend ok.1 ev ew j (by rw [eq];exact allow)
  rwa [eq] at add
 intro T ht
 rcases mem_insert.mp ht with rfl | past
 ·exact ⟨e,mem_insert_self _ _,through⟩
 obtain ⟨f,hf,sub⟩ := ok.2 _ past
 exact ⟨f,mem_insert_of_mem hf,sub⟩
theorem tree (hk:t<k) (hn:2*k≤n) (ha:A≤n) (ap:1≤A)
 (small:2*A^t*delta (t-1) V≤n)
 (rich:∀e∈V,2*r≤(options P F e).card) (room:cost k*B n k t≤A*r)
 (sub:W⊆V):
 ∃S:Finset (Family n k),S.card=r^W.card∧Branch.Spread r S∧
  ∀Q∈S,Good hk.le A P V W F Q := by
 induction W using Finset.induction_on with
 | empty=>
   refine ⟨{∅},by simp,Branch.first,?_⟩
   intro Q hq
   obtain rfl := mem_singleton.mp hq
   refine ⟨⟨disjoint_empty_left _,empty_subset _,by simp [IsPacking],
    fun f _=>by simp [degree],?_⟩,by simp⟩
   rw [sdiff_empty]
   exact start ap (Subset.refl _) small
 | @insert e W ew ih=>
   obtain ⟨ev,inc⟩ := insert_subset_iff.mp sub
   obtain ⟨S,num,spread,ok⟩ := ih inc
   have menus (Q) (hq:Q∈S) := next hk hn ha ap (rich e ev) room ev ew (ok Q hq)
   let M (Q) := if h:Q∈S then (menus Q h).choose else ∅
   have spec (Q) (h:Q∈S):(M Q).card=r∧∀B∈M Q,e.val⊆B.val∧
    Good hk.le A P V (insert e W) F (insert B Q) := by
    simp only [M,dif_pos h]
    exact (menus Q h).choose_spec
   have fresh:Branch.Fresh S M (fun T=>e.val⊆T.val) r := by
    refine ⟨?_,fun Q h B hb=>((spec Q h).2 B hb).1,fun Q h=>(spec Q h).1⟩
    intro Q hq B hb he
    have z:degree Q e.val=0 := by simpa [ew] using (ok Q hq).1.root e ev
    exact z.not_gt (card_pos.mpr ⟨B,mem_filter.mpr ⟨hb,he⟩⟩)
   refine ⟨Branch.step S M,?_,fresh.advance spread,?_⟩
   ·rw [fresh.size_step,num,card_insert_of_notMem ew,pow_succ]
   intro U hu
   obtain ⟨Q,hq,B,hb,rfl⟩ := Branch.mem_step.mp hu
   exact ((spec Q hq).2 _ hb).2
theorem extension_family (hk:t<k) (hn:2*k≤n) (hc:1≤C)
 (big:4*C≤n) (ha:capacity k C≤n)
 (small:2*(capacity k C)^t*delta (t-1) W≤n)
 (rich:∀e∈W,Many C P F e):
 ∃S:Finset (Family n k),S.Nonempty∧Branch.Spread (fanout n k t C) S∧
  ∀Q∈S,Routed P W F Q := by
 have room := (fanout_bounds k n t hc).2
 obtain ⟨S,num,test,ok⟩ := tree hk hn ha (capacity_pos hk hc) small
  (fun e he=>branches hk hc big (rich e he)) room (Subset.refl W)
 refine ⟨S,card_pos.mp (num.symm▸Nat.pow_pos (Nat.succ_pos _)),test,?_⟩
 intro Q hq
 obtain ⟨s,h⟩ := ok Q hq
 exact ⟨s.clean,s.pack,fun e he=>by simpa [he] using s.root e he,h⟩
end
end Designs.Extension
end
end
section
section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section
variable {α ι:Type} [Fintype α] [DecidableEq α]
theorem second_moment (A:Finset ι) (bad:ι→α→Prop) (f:ι→α→α):
 (∑x,(A.filter fun i=>bad i x).card)^2≤Fintype.card α*
 ∑i∈A,∑j∈A,(univ.filter fun z:α×α=>
  bad i z.1∧bad j z.2∧f i z.1=f j z.2).card := by
 let U (i:ι) := univ.filter (bad i)
 let W (i:ι) (y:α) := (U i).filter fun x=>f i x=y
 let w (y:α) := ∑i∈A,(W i y).card
 have cnt:(∑x,(A.filter fun i=>bad i x).card)=∑y,w y := by
  unfold w
  rw [sum_comm (s := univ) (t := A) (f := fun y i=>(W i y).card)]
  simp only [card_filter (s := A)]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←card_filter]
  exact card_eq_sum_card_fiberwise (f := f i) (fun _ _=>mem_univ _)
 have pair (i j:ι):
  ∑y,(W i y).card*(W j y).card=(univ.filter fun z:α×α=>
   bad i z.1∧bad j z.2∧f i z.1=f j z.2).card := by
  let V := (univ.filter fun z:α×α=>bad i z.1∧bad j z.2∧f i z.1=f j z.2)
  have eq (y:α):W i y ×ˢ W j y=V.filter fun z=>f i z.1=y := by
   ext z
   simp only [V,W,U,mem_product,mem_filter,mem_univ,true_and]
   exact ⟨fun ⟨⟨a,b⟩,c,d⟩=>⟨⟨a,c,b.trans d.symm⟩,b⟩,
    fun ⟨⟨a,c,h⟩,b⟩=>⟨⟨a,b⟩,c,h.symm.trans b⟩⟩
  simp only [←card_product,eq]
  exact (card_eq_sum_card_fiberwise (s := V) (t := univ) (f := fun z=>f i z.1)
   (fun _ _=>mem_univ _)).symm
 have cs := sum_mul_sq_le_sq_mul_sq univ (fun _=>(1:ℕ)) w
 simp only [one_mul,one_pow,sum_const,card_univ,Nat.nsmul_eq_mul,mul_one] at cs
 rw [cnt]
 refine cs.trans_eq (congrArg (Fintype.card α* ·) ?_)
 simp only [w,sq,sum_mul_sum]
 rw [sum_comm]
 apply sum_congr rfl
 intro i _
 rw [sum_comm]
 exact sum_congr rfl fun j _=>pair i j
variable {n k t r D J l:ℕ}
theorem spread_factor {j:ℕ} (hr:0<r) (hd:0<D)
 (large:(2*(16*D)^2)^D≤J) (heavy:r/D<j):
 2^r*(8*r*D)^2*B n k t^j≤(J*n^d k t)^j := by
 have exp:r≤D*j := (Nat.div_lt_iff_lt_mul hd |>.mp heavy).le.trans_eq (Nat.mul_comm j D)
 have le:8*r*D≤(16*D)^r := by
  calc
   _≤8*2^r*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
   _=2^r*(8*D) := by ring
   _≤2^r*(8*D)^r := Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
   _=_ := by rw [←mul_pow];ring
 have coeff:2^r*(8*r*D)^2≤J^j := by
  calc
   _≤2^r*((16*D)^r)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
   _=(2*(16*D)^2)^r := by rw [mul_pow 2 _ r,←pow_mul,←pow_mul,Nat.mul_comm r]
   _≤(2*(16*D)^2)^(D*j) := Nat.pow_le_pow_right (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide) hd))) exp
   _≤_ := by rw [pow_mul];exact Nat.pow_le_pow_left large _
 rw [mul_pow J]
 exact Nat.mul_le_mul coeff (Nat.pow_le_pow_left
  ((Nat.choose_le_pow (n-t) (d k t)).trans (Nat.pow_le_pow_left (Nat.sub_le n t) _)) _)
end
end Designs.Sampling
end
end
section
section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section
variable {n k t w:ℕ}
abbrev Color (n k w:ℕ) := Face n k→Fin w
def markedAt (ht:t≤k) (S:Family n k) (a:Color n k w)
    (e:Face n t) (j:Fin w) (T:Candidate k e) :=
 atRow ht S e T∧a T.val=j
def paint (ht:t≤k) (S:Family n k) (a:Color n k w)
    (x:Lists n k t w):Lists n k t w :=
 fun e j=>if h:∃T,markedAt ht S a e j T then h.choose else x e j
def aligned (S T:Family n k) (a b:Color n k w) :=
 (S∩T).filter fun U=>a U=b U
def Separate (ht:t≤k) (S:Family n k) (a:Color n k w) :=
 ∀U∈S,∀V∈S,root ht U=root ht V→a U=a V→U=V
theorem paint_at {S:Family n k} (ht:t≤k) (a:Color n k w) (sep:Separate ht S a)
 (x:Lists n k t w) {T:Face n k} (hT:T∈S):
 (paint ht S a x (root ht T) (a T)).val=T := by
 have h:∃V,markedAt ht S a (root ht T) (a T) V :=
  ⟨⟨T,incident ht T⟩,⟨hT,rfl⟩,rfl⟩
 rw [paint,dif_pos h]
 exact sep _ h.choose_spec.1.1 T hT h.choose_spec.1.2 h.choose_spec.2
theorem paint_overlap {S T:Family n k} {x y:Lists n k t w} {a b:Color n k w}
 (ht:t≤k) (sep:Separate ht T b) (eq:paint ht S a x=paint ht T b y):
 T⊆seen x∪aligned S T a b := by
 intro V hv
 have ha:(paint ht S a x (root ht V) (b V)).val=V :=
  eq.symm▸paint_at ht b sep y hv
 by_cases h:∃U,markedAt ht S a (root ht V) (b V) U
 ·rw [paint,dif_pos h] at ha
  exact mem_union_right _ (mem_filter.mpr
   ⟨mem_inter.mpr ⟨ha▸h.choose_spec.1.1,hv⟩,
    (congrArg a ha).symm.trans h.choose_spec.2⟩)
 rw [paint,dif_neg h] at ha
 exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_univ _,mem_image.mpr ⟨_,mem_univ _,ha⟩⟩)
theorem paint_collisions (ht:t≤k) (S T:Family n k) (a b:Color n k w):
 (univ.filter fun z:Lists n k t w×Lists n k t w=>
   paint ht S a z.1=paint ht T b z.2).card≤
    Fintype.card (Lists n k t w)*B n k t^(aligned S T a b).card := by
 let W (z:Lists n k t w×Lists n k t w):Lists n k t w :=
  fun e j=>if ∃U,markedAt ht T b e j U then z.2 e j else z.1 e j
 let V (z:Lists n k t w×Lists n k t w): ↥(aligned S T a b)→Fin (B n k t) :=
  fun U=>alphabet ht _ (z.1 (root ht U.val) (a U.val))
 let c := fun z=>(W z,V z)
 have size:(univ:Finset (Lists n k t w×(↥(aligned S T a b)→Fin (B n k t)))).card=
  Fintype.card (Lists n k t w)*B n k t^(aligned S T a b).card := by
  rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
 rw [←size]
 refine card_le_card_of_injOn c (fun _ _=>mem_univ _) ?_
 intro z hz y hy eq
 have ez := (mem_filter.mp hz).2
 have ey := (mem_filter.mp hy).2
 have localEq (e:Face n t) (j:Fin w):z.1 e j=y.1 e j∧z.2 e j=y.2 e j := by
  have g:W z e j=W y e j := congrArg (fun p=>p.1 e j) eq
  have f := congrFun (congrFun ez e) j
  have f' := congrFun (congrFun ey e) j
  by_cases t':∃U,markedAt ht T b e j U
  ·simp only [W,if_pos t'] at g
   refine ⟨?_,g⟩
   by_cases s:∃U,markedAt ht S a e j U
   ·rw [paint,paint,dif_pos t',dif_pos s] at f
    have hx:b s.choose.val=j := (congrArg (fun u=>b u.val) f).trans t'.choose_spec.2
    have hu:s.choose.val∈aligned S T a b := mem_filter.mpr
     ⟨mem_inter.mpr ⟨s.choose_spec.1.1,f.symm▸t'.choose_spec.1.1⟩,
      s.choose_spec.2.trans hx.symm⟩
    have hg:V z ⟨_,hu⟩=V y ⟨_,hu⟩ := congrArg (fun p=>p.2 ⟨_,hu⟩) eq
    have e' := (alphabet ht _).injective hg
    change z.1 (root ht s.choose.val) (a s.choose.val)=
     y.1 (root ht s.choose.val) (a s.choose.val) at e'
    rwa [s.choose_spec.1.2,s.choose_spec.2] at e'
   rw [paint,paint,dif_pos t',dif_neg s] at f f'
   exact f.trans f'.symm
  simp only [W,if_neg t'] at g
  refine ⟨g,?_⟩
  rw [paint,paint,dif_neg t'] at f f'
  rw [←f,←f',g]
 exact Prod.ext (funext fun e=>funext fun j=>(localEq e j).1)
  (funext fun e=>funext fun j=>(localEq e j).2)
end
end Designs.Sampling
end
end
section
section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section
variable {n k t r D J l:ℕ} {p:Fin l→Family n k} {A:Finset (Fin l)}
 {R:Fin l→Family n k}
def SmallTests (t J r:ℕ) (p:Fin l→Family n k):Prop :=
 ∀T:Family n k,T.card≤r→
  (J*n^d k t)^T.card*(univ.filter fun i=>T⊆p i).card≤l
theorem sum_targets (hr:0<r) (hd:0<D) (large:(2*(16*D)^2)^D≤J)
 (spread:SmallTests t J r p) (sub:∀i∈A,R i⊆p i)
 (S:Family n k) (small:S.card≤r) (c:Fin l→ℕ) (M:ℕ)
 (cnt:∀j∈A,c j≤M*B n k t^(S∩R j).card)
 (zero:∀j∈A,(S∩R j).card≤r/D→c j=0):
 (8*r*D)^2*(∑j∈A,c j)≤M*l := by
 let g := fun j=>S∩R j
 have step (U:Family n k) (hu:U∈S.powerset):
  (2^r*(8*r*D)^2)*(∑j∈A with g j=U,c j)≤M*l := by
  let F := A.filter fun j=>g j=U
  by_cases h:U.card≤r/D
  ·have empty:∑j∈F,c j=0 := sum_eq_zero fun j hj=>
    zero j (mem_filter.mp hj).1 (by change (g j).card≤_;rwa [(mem_filter.mp hj).2])
   rw [show (A.filter fun j=>g j=U)=F from rfl,empty,mul_zero]
   exact Nat.zero_le _
  have b:∑j∈F,c j≤F.card*(M*B n k t^U.card) := by
   rw [←Nat.nsmul_eq_mul,←sum_const]
   apply sum_le_sum
   intro j hj
   obtain ⟨hj,eq⟩ := mem_filter.mp hj
   rw [←eq]
   exact cnt j hj
  have s:F⊆univ.filter fun j=>U⊆p j := by
   intro j hj
   obtain ⟨hj,eq⟩ := mem_filter.mp hj
   exact mem_filter.mpr ⟨mem_univ _,eq▸(inter_subset_right.trans (sub j hj):g j⊆p j)⟩
  apply (Nat.mul_le_mul_left _ b).trans
  calc
   _=M*((2^r*(8*r*D)^2*B n k t^U.card)*F.card) := by ring
   _≤M*((J*n^d k t)^U.card*(univ.filter fun j=>U⊆p j).card) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (spread_factor hr hd large (lt_of_not_ge h))
     (card_le_card s))
   _≤_ := Nat.mul_le_mul_left _ (spread U ((card_le_card (mem_powerset.mp hu)).trans small))
 have all := sum_le_sum step
 rw [←mul_sum,sum_fiberwise_of_maps_to (g := g)
  (fun _ _=>mem_powerset.mpr inter_subset_left),sum_const,card_powerset,
  Nat.nsmul_eq_mul,Nat.mul_assoc (2^r)] at all
 exact Nat.le_of_mul_le_mul_left (all.trans (Nat.mul_le_mul_right _
  (Nat.pow_le_pow_right (by decide:0<2) small))) (Nat.two_pow_pos _)
def lost (A:Finset (Fin l)) (R:Fin l→Family n k) (r D:ℕ)
    (i:Fin l) (x:Column n k t):Prop :=
 ¬∃j∈A,(R i∩R j).card≤r/D∧R j⊆seen x∪(R i∩R j)
theorem mean_loss (ht:t≤k) (hr:0<r) (hd:0<D)
 (large:(2*(16*D)^2)^D≤J)
 (spread:SmallTests t J r p) (pack:∀i,IsPacking t (p i))
 (sub:∀i∈A,R i⊆p i) (small:∀i∈A,(R i).card≤r):
 8*r*D*(∑x:Column n k t,(A.filter fun i=>lost A R r D i x).card)≤
   Fintype.card (Column n k t)*l := by
 let M := Fintype.card (Column n k t)
 let f := fun i=>overlay ht (R i)
 let c := fun i j=>(univ.filter fun z:Column n k t×Column n k t=>
  lost A R r D i z.1∧lost A R r D j z.2∧f i z.1=f j z.2).card
 have single (i:Fin l) (hi:i∈A):
  (8*r*D)^2*(∑j∈A,c i j)≤M*l := by
  refine sum_targets hr hd large spread sub (R i) (small i hi) _ _ ?_ ?_
  ·intro j _
   refine le_trans ?_ (collisions ht (R i) (R j))
   unfold c
   apply card_le_card
   intro z hz
   exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.2.2⟩
  intro j hj h
  have jp:IsPacking t (R j) :=
   Finset.sup_le fun e _=>(degree_mono (sub j hj) _).trans
    ((degree_le_delta (p j) e).trans (pack j))
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨_,bad,_,eq⟩ := mem_filter.mp hz
  exact bad ⟨j,hj,h,overlap (S := R i) (x := z.1) (y := z.2) ht jp eq⟩
 have all := sum_le_sum single
 rw [←mul_sum,sum_const,Nat.nsmul_eq_mul] at all
 have al:A.card≤l := (card_le_univ _).trans_eq (Fintype.card_fin _)
 have cm := second_moment A (lost A R r D) f
 apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
 rw [mul_pow (8*r*D)]
 apply (Nat.mul_le_mul_left _ cm).trans
 rw [Nat.mul_left_comm]
 exact (Nat.mul_le_mul_left M (all.trans (Nat.mul_le_mul_right _ al))).trans_eq
  (by change M*(l*(M*l))=(M*l)^2;ring)
end
end Designs.Sampling
end
end
section
section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section
variable {n k t m D r l:ℕ}
theorem loss_budget {b c:ℕ} (hr:0<r) (hd:2≤D)
 (prev:2*(r+1)*b≤l) (fresh:8*r*c≤l):
 2*(r/D+1)*(b+c)≤l := by
 have half:2*(r/D)≤r :=
  (Nat.mul_le_mul_right _ hd).trans (Nat.mul_div_le _ _)
 have h1:3*(2*(r/D+1)*b)≤2*l := by
  rw [←Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (show 3*(2*(r/D+1))≤2*(2*(r+1)) by omega)).trans
   (by rw [Nat.mul_assoc 2];exact Nat.mul_le_mul_left 2 prev)
 have h2:3*(2*(r/D+1)*c)≤l := by
  rw [←Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (show 3*(2*(r/D+1))≤8*r by omega)).trans fresh
 rw [Nat.mul_add]
 omega
theorem expected_rank {α:Type} [Fintype α] {a:ℕ}
 (hd:D=2*a) (hl:0<l) (c:α→ℕ)
 (mean:8*r*D*(∑x,c x)≤Fintype.card α*l):
 a*(∑x,if 8*r*c x≤l then r/D else r)≤r*Fintype.card α := by
 have point (x:α) (_:x∈(univ:Finset α)):
  l*D*(if 8*r*c x≤l then r/D else r)≤l*r+r*(8*r*D*c x) := by
  split
  ·rw [Nat.mul_assoc]
   exact (Nat.mul_le_mul_left _ (Nat.mul_div_le r D)).trans (Nat.le_add_right _ _)
  ·rename_i hx
   calc
    _≤8*r*c x*D*r :=
     Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_of_not_ge hx))
    _=r*(8*r*D*c x) := by ring
    _≤_ := Nat.le_add_left _ _
 have sum := sum_le_sum point
 rw [←mul_sum,sum_add_distrib,sum_const,card_univ,Nat.nsmul_eq_mul,←mul_sum,
  ←mul_sum] at sum
 have total := sum.trans (Nat.add_le_add_left (Nat.mul_le_mul_left r mean) _)
 apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide:0<2) hl)
 rw [←Nat.mul_assoc,show 2*l*a=l*D by rw [hd];ring]
 exact total.trans_eq (by ring)
def misses (p:Fin l→Family n k) (G:Family n k) (t m:ℕ) :=
 univ.filter fun x:Lists n k t m=>¬∃i,p i⊆G∪seen x
theorem first_column (p:Fin l→Family n k) (G:Family n k):
 (misses p G t (m+1)).card≤
   ∑x:Column n k t,(misses p (G∪seen x) t m).card := by
 let E:Column n k t×Lists n k t m ≃ Lists n k t (m+1) :=
  (Equiv.prodComm _ _).trans (appendLists n k t m 1)
 have inc (x:Column n k t) (y:Lists n k t m):
  seen x∪seen y⊆seen (E (x,y)) := by
  rw [union_comm]
  exact seen_append y x
 let U := univ.filter fun z:Column n k t×Lists n k t m=>E z∈misses p G t (m+1)
 have eq:U.card=(misses p G t (m+1)).card := card_equiv E fun _=>by simp [U]
 rw [←eq]
 have sub:U⊆univ.filter fun z:Column n k t×Lists n k t m=>
  z.2∈misses p (G∪seen z.1) t m := by
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rintro ⟨i,hi⟩
  rw [union_assoc] at hi
  exact (mem_filter.mp (mem_filter.mp hz).2).2 ⟨i,hi.trans
   (union_subset_union (Subset.refl G) (inc z.1 z.2))⟩
 refine (card_le_card sub).trans_eq ?_
 rw [card_filter,←univ_product_univ,sum_product]
 apply sum_congr rfl
 intro x _
 rw [←card_filter]
 congr 1
 ext y
 simp
end
end Designs.Sampling
end
end
section
section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section
variable {n k t m D r l a J:ℕ} {p:Fin l→Family n k} {G:Family n k}
def Fragments (p:Fin l→Family n k) (G:Family n k) (r:ℕ):Prop :=
 ∃A:Finset (Fin l),∃R:Fin l→Family n k,
  2*(r+1)*(l-A.card)≤l∧(∀i∈A,R i⊆p i)∧(∀i∈A,(R i).card≤r)∧
  ∀i∈A,∃j,p j⊆G∪R i
theorem Fragments.mono (frag:Fragments p G r) (H:Family n k):
 Fragments p (G∪H) r := by
 obtain ⟨A,R,b,u,s,done⟩ := frag
 refine ⟨A,R,b,u,s,fun i hi=>?_⟩
 obtain ⟨j,hj⟩ := done i hi
 exact ⟨j,hj.trans (union_subset_union subset_union_left (Subset.refl _))⟩
theorem Fragments.zero (hl:0<l) (frag:Fragments p G 0):
 (misses p G t m).card=0 := by
 obtain ⟨A,R,b,_,s,done⟩ := frag
 obtain ⟨i,hi⟩ := card_pos.mp (show 0<A.card by omega)
 obtain ⟨j,hj⟩ := done i hi
 rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero (s i hi)),union_empty] at hj
 apply card_eq_zero.mpr
 exact eq_empty_of_forall_notMem fun _ hy=>
  (mem_filter.mp hy).2 ⟨j,hj.trans subset_union_left⟩
theorem advance {A:Finset (Fin l)} {R:Fin l→Family n k} (x:Column n k t)
 (hr:0<r) (hd:2≤D)
 (b:2*(r+1)*(l-A.card)≤l) (sub:∀i∈A,R i⊆p i)
 (done:∀i∈A,∃j,p j⊆G∪R i)
 (ok:8*r*(A.filter fun i=>lost A R r D i x).card≤l):
 Fragments p (G∪seen x) (r/D) := by
 let C := A.filter fun i=>lost A R r D i x
 let Q := A \ C
 have target (i:Fin l) (hi:i∈Q):
  ∃j∈A,(R i∩R j).card≤r/D∧R j⊆seen x∪(R i∩R j) :=
  Classical.byContradiction fun h=>(mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
 let W (i:Fin l) := if h:i∈Q then R i∩R (target i h).choose else ∅
 have num:l-Q.card=(l-A.card)+C.card := by
  have al := (card_le_univ A).trans_eq (Fintype.card_fin _)
  have subc:C⊆A := filter_subset _ _
  have cl := card_le_card subc
  rw [show Q=A \ C from rfl,card_sdiff_of_subset subc]
  omega
 refine ⟨Q,W,num.symm▸loss_budget hr hd b ok,?_,?_,?_⟩
 ·intro i hi
  unfold W
  rw [dif_pos hi]
  exact inter_subset_left.trans (sub i (mem_sdiff.mp hi).1)
 ·intro i hi
  unfold W
  rw [dif_pos hi]
  exact (target i hi).choose_spec.2.1
 intro i hi
 obtain ⟨j,hj⟩ := done _ (target i hi).choose_spec.1
 unfold W
 rw [dif_pos hi,union_assoc]
 exact ⟨j,hj.trans (union_subset_union (Subset.refl _) (target i hi).choose_spec.2.2)⟩
theorem decay (ht:t≤k) (hl:0<l) (hd:D=2*a) (ha:1≤a)
 (large:(2*(16*D)^2)^D≤J)
 (spread:SmallTests t J r p) (pack:∀i,IsPacking t (p i)) (frag:Fragments p G r):
 a^m*(misses p G t m).card≤r*Fintype.card (Lists n k t m) := by
 induction m generalizing G r with
 | zero=>
   by_cases hr:r=0
   ·subst r
    rw [frag.zero hl,mul_zero,zero_mul]
   rw [pow_zero,one_mul]
   exact (card_le_univ _).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hr))
 | succ m ih=>
   by_cases hr:r=0
   ·subst r
    rw [frag.zero hl,mul_zero,zero_mul]
   have pos := Nat.pos_of_ne_zero hr
   obtain ⟨A,R,b,u,s,done⟩ := frag
   let c := fun x:Column n k t=>(A.filter fun i=>lost A R r D i x).card
   let next := fun x=>if 8*r*c x≤l then r/D else r
   have bound (x:Column n k t) (_:x∈(univ:Finset (Column n k t))):
    a^m*(misses p (G∪seen x) t m).card≤next x*Fintype.card (Lists n k t m) := by
    have lower:next x≤r := by
     unfold next
     split
     ·exact Nat.div_le_self _ _
     exact le_rfl
    apply ih (fun T hT=>spread T (hT.trans lower))
    unfold next
    split
    ·rename_i ok
     exact advance x pos (by omega) b u done ok
    exact Fragments.mono ⟨A,R,b,u,s,done⟩ _
   have sum := sum_le_sum bound
   rw [←mul_sum,←sum_mul] at sum
   have exp:a*(∑x,next x)≤r*Fintype.card (Column n k t) :=
    expected_rank hd hl c (mean_loss ht pos (by omega) large spread pack u s)
   rw [pow_succ',Nat.mul_assoc]
   apply (Nat.mul_le_mul_left a ((Nat.mul_le_mul_left _ (first_column p G)).trans sum)).trans
   rw [←Nat.mul_assoc,←Fintype.card_congr (appendLists n k t m 1),Fintype.card_prod,
    Nat.mul_comm (Fintype.card (Lists n k t m)),←Nat.mul_assoc]
   exact Nat.mul_le_mul_right _ exp
end
end Designs.Sampling
end
end
section
section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section
variable {n k t H M r D w l:ℕ} {p:Fin l→Family n k}
def WideTests (t H:ℕ) (p:Fin l→Family n k):Prop :=
 ∀U:Family n k,(n^d k t)^U.card*(univ.filter fun j=>U⊆p j).card≤H^U.card*l
abbrev Labels (n k l w:ℕ) := Fin l×Color n k w
def width (H M D:ℕ) := H*((2*(16*D)^2)^D*2^(D*(M*2)))
def penalty (n M r D:ℕ) := 8*r*D*n^M
theorem width_pos (hH:1≤H) (hd:1≤D) (M:ℕ):0<width H M D := by
 unfold width
 exact Nat.mul_pos hH (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (by decide)
  (Nat.pow_pos (Nat.mul_pos (by decide) hd)))) (Nat.two_pow_pos _))
theorem aligned_color_count (U:Family n k) (a:Color n k w):
 w^U.card*(univ.filter (fun c:Color n k w=>∀T∈U,a T=c T)).card≤
   Fintype.card (Color n k w) := by
 let F := univ.filter (fun c:Color n k w=>∀T∈U,a T=c T)
 let write (x:(↥U→Fin w)×Color n k w):Color n k w :=
  fun T=>if h:T∈U then x.1 ⟨T,h⟩ else x.2 T
 have ne:((univ:Finset (↥U→Fin w)) ×ˢ F).card≤(univ:Finset (Color n k w)).card := by
  apply card_le_card_of_injOn write (fun _ _=>mem_univ _)
  intro x hx y hy eq
  apply Prod.ext
  ·funext T
   simpa only [write,dif_pos T.property] using congrFun eq T.val
  funext T
  by_cases h:T∈U
  ·exact ((mem_filter.mp (mem_product.mp hx).2).2 T h).symm.trans
    ((mem_filter.mp (mem_product.mp hy).2).2 T h)
  simpa only [write,dif_neg h] using congrFun eq T
 rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_univ] at ne
 exact ne
theorem wide_factor (hr:0<r) (hn:n≤r) (hd:0<D) {j:ℕ} (large:r/D<j):
 2^r*penalty n M r D^2*B n k t^j*H^j≤
   (n^d k t)^j*width H M D^j := by
 have le := spread_factor (n := n) (k := k) (t := t) hr hd
  (le_refl ((2*(16*D)^2)^D)) large
 have len:n≤D*j := hn.trans ((Nat.div_lt_iff_lt_mul hd |>.mp large).le.trans_eq
  (Nat.mul_comm j D))
 have factor:(n^M)^2≤(2^(D*(M*2)))^j := by
  rw [←pow_mul,←pow_mul,Nat.mul_right_comm D]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le.trans
   (Nat.pow_le_pow_right (by decide) len)) _ |>.trans_eq (pow_mul _ _ _).symm
 unfold width penalty
 calc
  _=(2^r*(8*r*D)^2*B n k t^j)*(n^M)^2*H^j := by ring
  _≤_ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul le factor)).trans_eq (by
   simp only [mul_pow];ring)
theorem aligned_spread (pos:0<n) (hr:0<r) (hn:n≤r) (hd:0<D)
 (hw:w=width H M D) (hp:WideTests t H p)
 (S U:Family n k) (a:Color n k w) (large:r/D<U.card):
 2^r*penalty n M r D^2*B n k t^U.card*
   (univ.filter fun j:Labels n k l w=>aligned S (p j.1) a j.2=U).card≤
   Fintype.card (Labels n k l w) := by
 let A := univ.filter (fun i=>U⊆p i)
 let C := univ.filter (fun c:Color n k w=>∀T∈U,a T=c T)
 have sub:(univ.filter fun j:Labels n k l w=>aligned S (p j.1) a j.2=U)⊆A ×ˢ C := by
  intro j hj
  have eq := (mem_filter.mp hj).2
  have mem (T) (ht:T∈U):T∈aligned S (p j.1) a j.2 := eq.symm▸ht
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun _ h=>
   (mem_inter.mp (mem_filter.mp (mem _ h)).1).2⟩,
   mem_filter.mpr ⟨mem_univ _,fun T ht=>(mem_filter.mp (mem T ht)).2⟩⟩
 let L := 2^r*penalty n M r D^2*B n k t^U.card
 apply (Nat.mul_le_mul_left L (card_le_card sub)).trans
 rw [card_product,Fintype.card_prod,Fintype.card_fin]
 apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := U.card)
  (Nat.pow_pos pos:0<n^d k t))
 have e:L*H^U.card≤(n^d k t)^U.card*w^U.card := hw.symm▸wide_factor hr hn hd large
 calc
  _=L*((n^d k t)^U.card*A.card)*C.card := by ring
  _≤L*(H^U.card*l)*C.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hp U))
  _=L*H^U.card*(l*C.card) := by ring
  _≤(n^d k t)^U.card*w^U.card*(l*C.card) := Nat.mul_le_mul_right _ e
  _=(n^d k t)^U.card*(l*(w^U.card*C.card)) := by ring
  _≤_ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (aligned_color_count U a))
end
end Designs.Sampling
end
end
section
section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section
variable {n k t H M r D w l:ℕ} {p:Fin l→Family n k}
def failsWide (p:Fin l→Family n k) (s:ℕ) (i:Fin l) (x:Lists n k t w):Prop :=
 ¬∃U⊆p i,U.card≤ s∧∃j,p j⊆seen x∪U
theorem sum_wide (pos:0<n) (hr:0<r) (hn:n≤r) (hd:0<D)
 (hw:w=width H M D) (hp:WideTests t H p)
 (S:Family n k) (a:Color n k w) (size:S.card≤r)
 (c:Labels n k l w→ℕ) (L:ℕ)
 (cnt:∀j,c j≤L*B n k t^(aligned S (p j.1) a j.2).card)
 (zero:∀j,(aligned S (p j.1) a j.2).card≤r/D→c j=0):
 penalty n M r D^2*(∑j,c j)≤L*Fintype.card (Labels n k l w) := by
 let g := fun j:Labels n k l w=>aligned S (p j.1) a j.2
 have step (U:Family n k) (_:U∈S.powerset):
  (2^r*penalty n M r D^2)*(∑j with g j=U,c j)≤
    L*Fintype.card (Labels n k l w) := by
  let F := univ.filter fun j=>g j=U
  by_cases h:U.card≤r/D
  ·have empty:∑j∈F,c j=0 := sum_eq_zero fun j hj=>
    zero j (by change (g j).card≤_;rwa [(mem_filter.mp hj).2])
   rw [show (univ.filter fun j=>g j=U)=F from rfl,empty,mul_zero]
   exact Nat.zero_le _
  have b:∑j∈F,c j≤F.card*(L*B n k t^U.card) := by
   rw [←Nat.nsmul_eq_mul,←sum_const]
   apply sum_le_sum
   intro j hj
   rw [←(mem_filter.mp hj).2]
   exact cnt j
  apply (Nat.mul_le_mul_left _ b).trans
  apply le_trans _ (Nat.mul_le_mul_left L (aligned_spread pos hr hn hd hw hp S U a
   (lt_of_not_ge h)))
  change _≤L*(_*F.card)
  exact le_of_eq (by ring)
 have all := sum_le_sum step
 rw [←mul_sum,sum_fiberwise_of_maps_to (g := g) (fun j _=>mem_powerset.mpr
  ((filter_subset _ _).trans inter_subset_left)),sum_const,card_powerset,Nat.nsmul_eq_mul,
  Nat.mul_assoc (2^r)] at all
 exact Nat.le_of_mul_le_mul_left (all.trans (Nat.mul_le_mul_right _
  (Nat.pow_le_pow_right (by decide:0<2) size))) (Nat.two_pow_pos _)
theorem wide_loss_slots {v:ℕ} (ht:t≤k) (pos:0<n) (hr:0<r) (hn:n≤r) (hd:0<D)
 (hw:w=width H M D) (hp:WideTests t H p) (hH:1≤H)
 (slot:Fin l→ Color n k w→ Color n k v)
 (sep:∀i a,Separate ht (p i) (slot i a))
 (sub:∀i j a b,aligned (p i) (p j) (slot i a) (slot j b)⊆aligned (p i) (p j) a b)
 (size:∀i,(p i).card≤r):
 penalty n M r D*(∑x:Lists n k t v,(univ.filter fun i=>failsWide p (r/D) i x).card)
  ≤Fintype.card (Lists n k t v)*l := by
 let L := Fintype.card (Lists n k t v)
 let bad := fun (i:Labels n k l w) (x:Lists n k t v)=>failsWide p (r/D) i.1 x
 let f := fun i:Labels n k l w=>paint ht (p i.1) (slot i.1 i.2)
 let c := fun i j=>(univ.filter fun z:Lists n k t v×Lists n k t v=>
  bad i z.1∧bad j z.2∧f i z.1=f j z.2).card
 have single (i:Labels n k l w) (_:i∈univ):
  penalty n M r D^2*(∑j,c i j)≤L*Fintype.card (Labels n k l w) := by
  apply sum_wide pos hr hn hd hw hp _ i.2 (size i.1)
  ·intro j
   refine le_trans ?_ ((paint_collisions ht (p i.1) (p j.1) (slot i.1 i.2)
    (slot j.1 j.2)).trans (Nat.mul_le_mul_left _ ?_))
   ·exact card_le_card fun z hz=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.2.2⟩
   ·by_cases ne:(p i.1).Nonempty
    ·obtain ⟨T,_⟩ := ne
     have kt := (card_le_univ T.val).trans_eq (Fintype.card_fin n)
     rw [T.property] at kt
     refine Nat.pow_le_pow_right ?_ (card_le_card (sub _ _ _ _))
     unfold B
     exact Nat.choose_pos (by unfold d;omega)
    simp [not_nonempty_iff_eq_empty.mp ne,aligned]
  intro j h
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨_,bad,_,eq⟩ := mem_filter.mp hz
  exact bad ⟨_,(filter_subset _ _).trans inter_subset_left,h,j.1,
   (paint_overlap ht (sep j.1 j.2) eq).trans (union_subset_union (Subset.refl _) (sub _ _ _ _))⟩
 have all := sum_le_sum single
 rw [←mul_sum,sum_const,card_univ,Nat.nsmul_eq_mul] at all
 have cm := second_moment univ bad f
 have support (x:Lists n k t v):(univ.filter fun i=>bad i x).card=
  (univ.filter fun i=>failsWide p (r/D) i x).card*Fintype.card (Color n k w) := by
  rw [←card_univ,←card_product]
  apply congrArg Finset.card
  ext i;simp [bad]
 have inequality:penalty n M r D*∑x,(univ.filter fun i=>bad i x).card≤
  L*Fintype.card (Labels n k l w) := by
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ cm).trans
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left L all).trans_eq (by ring)
 simp only [support,←sum_mul,Fintype.card_prod,Fintype.card_fin,←Nat.mul_assoc] at inequality
 have wh:0<w := hw.symm▸width_pos hH hd M
 have cp:0<Fintype.card (Color n k w) := by
  rw [Fintype.card_fun,Fintype.card_fin];exact Nat.pow_pos wh
 exact Nat.le_of_mul_le_mul_right inequality cp
theorem wide_loss (ht:t≤k) (pos:0<n) (hr:0<r) (hn:n≤r) (hd:0<D)
 (hw:w=width H M D) (hp:WideTests t H p) (hH:1≤H)
 (pack:∀i,IsPacking t (p i)) (size:∀i,(p i).card≤r):
 penalty n M r D*(∑x:Lists n k t w,(univ.filter fun i=>failsWide p (r/D) i x).card)
  ≤Fintype.card (Lists n k t w)*l := by
 refine wide_loss_slots ht pos hr hn hd hw hp hH (fun _ a=>a) ?_ (fun _ _ _ _=>Subset.refl _) size
 intro i a X hx Y hy eq _
 exact card_le_one.mp ((degree_le_delta (p i) (root ht X)).trans (pack i))
  _ (mem_filter.mpr ⟨hx,incident ht X⟩)
  _ (mem_filter.mpr ⟨hy,by rw [eq];exact incident ht Y⟩)
end
end Designs.Sampling
end
end
section
section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section
variable {n k t H M r D w l J m κ:ℕ} {p:Fin l→Family n k}
theorem packing_rank (ht:t≤k) {P:Family n k} (hp:IsPacking t P):
 P.card≤n^t := by
 refine le_trans (b := (univ:Family n t).card) ?_
  ((card_univ.trans (face_count n t)).le.trans (Nat.choose_le_pow _ _))
 apply card_le_card_of_injOn (root ht) (fun _ _=>mem_univ _)
 intro X hx Y hy eq
 exact card_le_one.mp ((degree_le_delta P (root ht X)).trans hp)
  _ (mem_filter.mpr ⟨hx,incident ht X⟩)
  _ (mem_filter.mpr ⟨hy,by rw [eq];exact incident ht Y⟩)
theorem wide_fragments (x:Lists n k t w) (hr:0<r) (hd:2≤D)
 (ok:8*r*(univ.filter (fun i=>failsWide p (r/D) i x)).card≤l):
 Fragments p (seen x) (r/D) := by
 let C := univ.filter fun i=>failsWide p (r/D) i x
 let A := univ \ C
 have good (i:Fin l) (h:i∈A):
  ∃U⊆p i,U.card≤r/D∧∃j,p j⊆seen x∪U :=
  Classical.byContradiction fun bad=>(mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,bad⟩)
 let R (i:Fin l) := if h:i∈A then (good i h).choose else ∅
 have size:l-A.card=0+C.card := by
  have le := (card_le_univ C).trans_eq (Fintype.card_fin _)
  rw [show A=univ \ C from rfl,card_sdiff_of_subset (subset_univ C),card_univ,
   Fintype.card_fin]
  omega
 refine ⟨A,R,by rw [size];exact loss_budget hr hd (by simp) ok,?_,?_,?_⟩
 ·intro i hi;simp only [R,dif_pos hi];exact (good i hi).choose_spec.1
 ·intro i hi;simp only [R,dif_pos hi];exact (good i hi).choose_spec.2.1
 intro i hi;simp only [R,dif_pos hi];exact (good i hi).choose_spec.2.2
theorem first_reduction (ht:t≤k) (pos:0<n) (tp:1≤t) (hd:2≤D)
 (hw:w=width H M D) (hp:WideTests t H p) (hH:1≤H)
 (hl:0<l) (pack:∀i,IsPacking t (p i)):
 n^M*(univ.filter fun x:Lists n k t w=>¬Fragments p (seen x) (n^t/D)).card≤
   Fintype.card (Lists n k t w) := by
 let r := n^t
 have hr:0<r := Nat.pow_pos pos
 let B := univ.filter fun x:Lists n k t w=>¬Fragments p (seen x) (r/D)
 let c (x:Lists n k t w) := (univ.filter fun i=>failsWide p (r/D) i x).card
 have point (x:Lists n k t w) (hx:x∈B):l≤8*r*D*c x := by
  have ne:¬8*r*c x≤l := fun le=>(mem_filter.mp hx).2 (wide_fragments x hr hd le)
  exact (le_of_not_ge ne).trans (Nat.mul_le_mul_right _
   (Nat.le_mul_of_pos_right _ (by omega:0<D)))
 have count := sum_le_sum point
 rw [sum_const,Nat.nsmul_eq_mul,←mul_sum] at count
 have all := count.trans (Nat.mul_le_mul_left _ (sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _))
 have est := wide_loss ht pos hr (Nat.le_self_pow (by omega) _) (by omega:0<D)
  hw hp hH pack (fun i=>packing_rank ht (pack i))
 apply Nat.le_of_mul_le_mul_right _ hl
 rw [Nat.mul_assoc]
 apply (Nat.mul_le_mul_left _ all).trans
 rw [←Nat.mul_assoc,Nat.mul_comm (n^M)]
 exact est
end
end Designs.Sampling
end
end
section
section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section
variable {n k t H M r D w l J m κ:ℕ} {p:Fin l→Family n k}
def speed (κ t M:ℕ) := 2^(2*κ*(t+2*M))
def cost (κ t M:ℕ) := (2*(16*(2*speed κ t M))^2)^(2*speed κ t M)
theorem cost_pos (κ t M:ℕ):1≤cost κ t M := by
 unfold cost speed
 exact Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide)
  (Nat.mul_pos (by decide) (Nat.two_pow_pos _)))))
theorem finish_reduction (ht:t≤k) (pos:0<n) (hl:0<l)
 (size:n≤2^(2*κ*m)) (pack:∀i,IsPacking t (p i))
 (spread:SmallTests t (cost κ t M) (n^t/D) p)
 {G:Family n k} (frag:Fragments p G (n^t/D)):
 n^(M*2)*(misses p G t m).card≤Fintype.card (Lists n k t m) := by
 have bound := decay (m := m) ht hl (rfl:2*speed κ t M=2*speed κ t M)
  (show 1≤ speed κ t M from Nat.two_pow_pos _) (le_refl (cost κ t M)) spread pack frag
 have factor:n^t*n^(M*2)≤ speed κ t M^m := by
  rw [speed,←pow_add,←pow_mul,Nat.mul_comm M]
  have le := Nat.pow_le_pow_left size (t+2*M)
  rw [←pow_mul,Nat.mul_assoc,Nat.mul_comm m,←Nat.mul_assoc] at le
  exact le
 apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := t) pos)
 rw [←Nat.mul_assoc]
 exact (Nat.mul_le_mul_right _ factor).trans (bound.trans
  (Nat.mul_le_mul_right _ (Nat.div_le_self _ _)))
theorem two_scales (ht:t≤k) (tp:1≤t) (mp:1≤M)
 (hp:1≤H) (hd:2≤D) (big:2^(κ*(2*width H (M*2) D))<n)
 (hl:0<l) (pack:∀i,IsPacking t (p i))
 (wide:WideTests t H p) (small:SmallTests t (cost κ t M) (n^t/D) p):
 Residual.Reliable t κ M (fun G=>∃i,p i⊆G) := by
 let w := width H (M*2) D
 have pos:2≤n := by have := Nat.two_pow_pos (κ*(2*w));change 2^(κ*(2*w))<n at big;omega
 have err := first_reduction ht (by omega:0<n) tp hd (rfl:w=width H (M*2) D)
  wide hp hl pack
 rw [pow_mul] at err
 intro m size
 have mw:2*w< m := by
  by_contra! le
  exact big.not_ge (size.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ le)))
 obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega:w≤ m)
 have len:n≤2^(2*κ*s) := by
  apply size.trans
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm 2,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)
 refine two_trials (appendLists n k t w s) (pos.trans (Nat.le_self_pow (by omega:M≠0) _))
  _ _ err ?_
 intro x hx
 have frag:Fragments p (seen x) (n^t/D) := by simpa using hx
 have last := finish_reduction ht (by omega) hl len pack small frag
 rw [pow_mul] at last
 refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) last
 intro y hy
 simp only [mem_filter,mem_univ,true_and,misses] at hy ⊢
 rintro ⟨i,hi⟩
 exact hy ⟨i,hi.trans (seen_append x y)⟩
end
end Designs.Sampling
end
end
section
section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section
variable {α ι:Type} [Fintype α] [Fintype ι]
structure Feasible (E:α→ι→Prop) (b:ι→ℝ) (u:α→ι→ℝ):Prop where
 pos:∀x i,0≤u x i
 legal:∀x i,0<u x i→E x i
 row:∀x,∑i,u x i≤1
 col:∀i,∑x,u x i≤b i
theorem allocate_on (E:α→ι→Prop) (b:ι→ℝ) (hb:∀i,0≤b i)
 (S:Finset (α×ι)):
 ∃u:α→ι→ℝ,Feasible E b u∧
  ∀z∈S,E z.1 z.2→(∑i,u z.1 i)=1∨(∑x,u x z.2)=b z.2 := by
 induction S using Finset.induction_on with
 | empty=>
   exact ⟨fun _ _=>0,⟨by simp,by simp,by simp,by simpa using hb⟩,by simp⟩
 | @insert z S fresh ih=>
   obtain ⟨u,ok,done⟩ := ih
   by_cases h:E z.1 z.2
   ·let d := min (1-∑i,u z.1 i) (b z.2-∑x,u x z.2)
    have hd:0≤d := le_min (sub_nonneg.mpr (ok.row _)) (sub_nonneg.mpr (ok.col _))
    let v := fun x i=>u x i+if x=z.1∧i=z.2 then d else 0
    have up (x:α) (i:ι):u x i≤v x i :=
     le_add_of_nonneg_right (by split<;>first | exact hd | exact le_rfl)
    have row (x:α):∑i,v x i=(∑i,u x i)+if x=z.1 then d else 0 := by
     by_cases he:x=z.1<;>simp [v,sum_add_distrib,he]
    have col (i:ι):∑x,v x i=(∑x,u x i)+if i=z.2 then d else 0 := by
     by_cases he:i=z.2<;>simp [v,sum_add_distrib,he]
    have val:Feasible E b v := by
     refine ⟨fun x i=>(ok.pos x i).trans (up x i),?_,?_,?_⟩
     ·intro x i pos
      by_cases ha:x=z.1∧i=z.2
      ·rwa [ha.1,ha.2]
      exact ok.legal x i (by simpa only [v,if_neg ha,add_zero] using pos)
     ·intro x
      rw [row]
      split
      ·rename_i eq;rw [eq]
       exact add_le_of_le_sub_left (min_le_left _ _)
      simpa using ok.row x
     intro i
     rw [col]
     split
     ·rename_i eq;rw [eq]
      exact add_le_of_le_sub_left (min_le_right _ _)
     simpa using ok.col i
    refine ⟨v,val,?_⟩
    intro a ha e
    rcases mem_insert.mp ha with rfl | old
    ·rw [row,col,if_pos rfl,if_pos rfl]
     unfold d
     rcases le_total (1-∑i,u a.1 i) (b a.2-∑x,u x a.2) with le | le
     ·left;rw [min_eq_left le,add_sub_cancel]
     right;rw [min_eq_right le,add_sub_cancel]
    rcases done a old e with full | full
    ·exact .inl (le_antisymm (val.row _) (full▸sum_le_sum (fun i _=>up a.1 i)))
    exact .inr (le_antisymm (val.col _) (full▸sum_le_sum (fun x _=>up x a.2)))
   refine ⟨u,ok,?_⟩
   intro a ha e
   rcases mem_insert.mp ha with rfl | old
   ·exact (h e).elim
   exact done _ old e
end
end Designs.Sampling
end
end
section
section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section
variable {α ι:Type} [Fintype α] [Fintype ι]
def Controlled (E:α→ι→Prop) (w:ι→ℝ) (R:ℕ):Prop :=
 ∃bad:Finset α,R*bad.card≤Fintype.card α∧
  ∃u:α→ι→ℝ,Feasible E (fun i=>2*(Fintype.card α:ℝ)*w i) u∧
   ∀x,(∑i,u x i)=if x∈bad then 0 else 1
theorem controlled_of_half (E:α→ι→Prop) (w:ι→ℝ) (R:ℕ)
 (nonneg:∀i,0≤w i) (total:∑i,w i=1)
 (sample:∀S:Finset ι,1≤2*(∑i∈S,w i)→
   R*(univ.filter fun x=>¬∃i∈S,E x i).card≤Fintype.card α):
 Controlled E w R := by
 let N:ℝ := Fintype.card α
 let b := fun i=>2*N*w i
 have bpos (i:ι):0≤b i := mul_nonneg (by unfold N;positivity) (nonneg i)
 obtain ⟨u,ok,full⟩ := allocate_on E b bpos univ
 let S := univ.filter fun i=>(∑x,u x i)≠b i
 let bad := univ.filter fun x=>¬∃i∈S,E x i
 have count:R*bad.card≤Fintype.card α := by
  by_cases h:Fintype.card α=0
  ·have h' := (card_le_univ bad).trans_eq h
   rw [Nat.eq_zero_of_le_zero h',mul_zero]
   exact Nat.zero_le _
  have pos:0<N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have sat:(∑i∈Sᶜ,b i)≤N := by
   calc
    _=∑i∈Sᶜ,∑x,u x i := sum_congr rfl fun i hi=>
     (Classical.byContradiction fun ne=>(mem_compl.mp hi)
       (mem_filter.mpr ⟨mem_univ _,ne⟩):(∑x,u x i)=b i).symm
    _≤∑i,∑x,u x i := sum_le_univ_sum_of_nonneg fun i=>
     sum_nonneg fun x _=>ok.pos x i
    _=∑x,∑i,u x i := sum_comm
    _≤∑_x:α,(1:ℝ) := sum_le_sum fun x _=>ok.row x
    _=N := by simp [N]
  simp only [b,←mul_sum] at sat
  have small:2*(∑i∈Sᶜ,w i)≤1 := by
   apply (mul_le_mul_iff_right₀ pos).mp
   rw [mul_one,←mul_assoc,mul_comm N]
   exact sat
  apply sample S
  have add := (sum_add_sum_compl S w).trans total
  linarith
 let v := fun x i=>if x∈bad then (0:ℝ) else u x i
 have le (x:α) (i:ι):v x i≤u x i := by
  unfold v;split;exact ok.pos _ _;exact le_rfl
 refine ⟨bad,count,v,⟨?_,?_,?_,?_⟩,?_⟩
 ·intro x i;unfold v;split;exact le_rfl;exact ok.pos _ _
 ·exact fun x i p=>ok.legal _ _ (p.trans_le (le x i))
 ·exact fun x=>(sum_le_sum fun i _=>le x i).trans (ok.row x)
 ·exact fun i=>(sum_le_sum fun x _=>le x i).trans (ok.col i)
 intro x
 by_cases hx:x∈bad
 ·simp [v,hx]
 have h:∃i∈S,E x i := Classical.byContradiction fun ne=>
  hx (mem_filter.mpr ⟨mem_univ _,ne⟩)
 obtain ⟨i,hi,e⟩ := h
 simp only [v,if_neg hx]
 exact (full (x,i) (mem_univ _) e).resolve_right (mem_filter.mp hi).2
end
end Designs.Sampling
end
end
section
section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section
variable {n k t H M r D w l J m κ:ℕ} {p:Fin l→Family n k}
variable {ι:Type} [Fintype ι]
theorem quantize (w:ι→ℝ) (hw:∀i,0≤w i):
 ∃A:ℕ,1≤A∧∃c:ι→ℕ,(∀i,(c i:ℝ)≤4*(A:ℝ)*w i)∧
  ∀S:Finset ι,1≤2*(∑i∈S,w i)→A≤∑i∈S,c i := by
 let A := univ.sup (fun i=> ⌈1/w i⌉₊)+1
 let c := fun i=> ⌈2*(A:ℝ)*w i⌉₊
 refine ⟨A,Nat.succ_pos _,c,?_,?_⟩
 ·intro i
  rcases (hw i).eq_or_lt with z | pos
  ·simp [c,←z]
  have h:1≤(A:ℝ)*w i := by
   apply (div_le_iff₀ pos).mp
   apply (Nat.le_ceil _).trans
   exact Nat.cast_le.mpr ((Finset.le_sup (f := fun i=> ⌈1/w i⌉₊)
    (mem_univ i)).trans (Nat.le_succ _))
  apply (Nat.ceil_lt_add_one (by positivity:0≤2*(A:ℝ)*w i)).le.trans
  apply (add_le_add le_rfl h).trans
  rw [show 2*(A:ℝ)*w i+A*w i=3*A*w i by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
   (by norm_num:(3:ℝ)≤4) (Nat.cast_nonneg A)) pos.le
 intro S size
 apply (Nat.cast_le (α := ℝ)).mp
 rw [Nat.cast_sum]
 calc
  (A:ℝ)≤(A:ℝ)*(2*∑i∈S,w i) := le_mul_of_one_le_right (Nat.cast_nonneg A) size
  _=∑i∈S,2*(A:ℝ)*w i := by rw [←mul_sum,←mul_assoc,mul_comm _ (2:ℝ)]
  _≤∑i∈S,(c i:ℝ) := sum_le_sum fun i _=>Nat.le_ceil _
theorem repeat_on (Q:ι→Family n k) (c:ι→ℕ) (S:Finset ι):
 ∃p:Fin (∑i∈S,c i)→Family n k,(∀j,∃i∈S,0<c i∧p j=Q i)∧
  ∀T:Family n k,(univ.filter fun j=>T⊆p j).card≤
   ∑i with T⊆Q i,c i := by
 let Ω := Σ i:S,Fin (c i.val)
 have size:Fintype.card Ω=∑i∈S,c i := by
  simp only [Ω,Fintype.card_sigma,Fintype.card_fin]
  exact sum_attach S c
 let e:Fin (∑i∈S,c i) ≃ Ω := (Fintype.equivFinOfCardEq size).symm
 refine ⟨fun j=>Q (e j).1.val,
  fun j=>⟨_,(e j).1.property,Nat.zero_lt_of_lt (e j).2.isLt,rfl⟩,?_⟩
 intro T
 rw [card_filter,Fintype.sum_equiv e _ (fun z=>if T⊆Q z.1.val then 1 else 0)
  (fun _=>rfl),Fintype.sum_sigma,sum_filter]
 calc
  _=∑i:S,if T⊆Q i.val then c i.val else 0 := by
   apply sum_congr rfl
   intro i _
   by_cases h:T⊆Q i.val<;>simp [h]
  _=∑i∈S,if T⊆Q i then c i else 0 :=
   sum_attach S (fun i=>if T⊆Q i then c i else 0)
  _≤_ := sum_le_univ_sum_of_nonneg fun i=>Nat.zero_le _
omit [Fintype ι] in
theorem quantized_test (w:ι→ℝ) (c:ι→ℕ) (S:Finset ι)
 {A L a b:ℕ} (upper:∀i,(c i:ℝ)≤4*(A:ℝ)*w i)
 (size:A≤L) (test:4*(a:ℝ)*(∑i∈S,w i)≤b):
 a*(∑i∈S,c i)≤b*L := by
 apply le_trans _ (Nat.mul_le_mul_left b size)
 apply (Nat.cast_le (α := ℝ)).mp
 rw [Nat.cast_mul,Nat.cast_sum,Nat.cast_mul]
 calc
  _≤(a:ℝ)*(∑i∈S,4*(A:ℝ)*w i) :=
   mul_le_mul_of_nonneg_left (sum_le_sum fun i _=>upper i) (Nat.cast_nonneg _)
  _=4*(a:ℝ)*(∑i∈S,w i)*A := by rw [←mul_sum];ring
  _≤_ := mul_le_mul_of_nonneg_right test (Nat.cast_nonneg A)
end
end Designs.Sampling
end
end
section
section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section
variable {n k t H M r D w l J m κ:ℕ} {p:Fin l→Family n k}
variable {ι:Type} [Fintype ι] {Q:ι→Family n k} {π:ι→ℝ}
structure TestLaw (t J H D:ℕ) (Q:ι→Family n k) (π:ι→ℝ):Prop where
 pos:∀i,0≤π i
 total:∑i,π i=1
 pack:∀i,0<π i→IsPacking t (Q i)
 wide:∀T:Family n k,T.Nonempty→
  4*(((n^d k t)^T.card:ℕ):ℝ)*(∑i with T⊆Q i,π i)≤((H^T.card:ℕ):ℝ)
 small:∀T:Family n k,T.Nonempty→T.card≤n^t/D→
  4*(((J*n^d k t)^T.card:ℕ):ℝ)*(∑i with T⊆Q i,π i)≤1
theorem TestLaw.positions (law:TestLaw t J H D Q π)
 (S:Finset ι) (half:1≤2*∑i∈S,π i):
 ∃l:ℕ,1≤l∧∃p:Fin l→Family n k,
  (∀j,∃i∈S,0<π i∧p j=Q i)∧
  (∀j,IsPacking t (p j))∧WideTests t H p∧SmallTests t J (n^t/D) p := by
 obtain ⟨A,hA,c,upper,size⟩ := quantize π law.pos
 obtain ⟨p,mem,cnt⟩ := repeat_on Q c S
 have valid (j):∃i∈S,0<π i∧p j=Q i := by
  obtain ⟨i,h,good,eq⟩ := mem j
  refine ⟨i,h,(law.pos i).lt_of_ne ?_,eq⟩
  intro ne
  have z := upper i
  rw [←ne,mul_zero] at z
  exact (Nat.cast_pos.mpr good:(0:ℝ)<c i).not_ge z
 refine ⟨_,hA.trans (size S half),p,valid,?_,?_,?_⟩
 ·intro j
  obtain ⟨i,_,pos,eq⟩ := valid j
  exact eq.symm▸law.pack i pos
 ·intro T
  rcases eq_empty_or_nonempty T with rfl | ne
  ·simp
  exact (Nat.mul_le_mul_left _ (cnt T)).trans
   (quantized_test π c _ upper (size S half) (law.wide T ne))
 intro T lt
 rcases eq_empty_or_nonempty T with rfl | ne
 ·simp
 apply (Nat.mul_le_mul_left _ (cnt T)).trans
 have test := quantized_test (b := 1) (a := (J*n^d k t)^T.card) π c
  (univ.filter fun i=>T⊆Q i) upper (size S half) (by simpa using law.small T ne lt)
 rwa [one_mul] at test
theorem transfer (ht:t≤k) (tp:1≤t) (mp:1≤M) (hp:1≤H) (hd:2≤D)
 (big:2^(κ*(2*width H (M*2) D))<n) (size:n≤2^(κ*m))
 (law:TestLaw t (cost κ t M) H D Q π):
 Controlled (fun (x:Lists n k t m) i=>0<π i∧Q i⊆seen x) π (n^M) := by
 apply controlled_of_half _ _ _ law.pos law.total
 intro S half
 obtain ⟨l,hl,p,valid,pack,wide,small⟩ := law.positions S half
 have err := two_scales ht tp mp hp hd big hl pack wide small m size
 refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) err
 intro x hx
 simp only [mem_filter,mem_univ,true_and] at hx ⊢
 rintro ⟨j,hj⟩
 obtain ⟨i,hi,pos,eq⟩ := valid j
 exact hx ⟨i,hi,pos,eq▸hj⟩
theorem realise (ht:t≤k) (tp:1≤t) (mp:1≤M) (hp:1≤H) (hd:2≤D)
 (big:2^(κ*(2*width H (M*2) D))<n)
 (law:TestLaw t (cost κ t M) H D Q π):
 Residual.Reliable t κ M (fun G=>∃i,0<π i∧Q i⊆G) := by
 intro m size
 obtain ⟨bad,count,u,ok,rows⟩ := transfer ht tp mp hp hd big size law
 refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) count
 intro x hx
 simp only [mem_filter,mem_univ,true_and] at hx
 by_contra ne
 have full := rows x
 rw [if_neg ne] at full
 have z:∑i,u x i=0 := sum_eq_zero fun i _=>
  le_antisymm (le_of_not_gt fun pos=>hx ⟨i,ok.legal x i pos⟩) (ok.pos _ _)
 exact zero_ne_one (z.symm.trans full)
end
end Designs.Sampling
end
end
section
section
namespace Designs.Residual
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t H D κ M J:ℕ} {g:Face n t→ℕ} {F X:Family n k}
def Prepared (J H D:ℕ) (g:Face n t→ℕ) (F X:Family n k):Prop :=
 ∃ι:Type,∃_:Fintype ι,∃Q:ι→Family n k,∃π:ι→ℝ,
  TestLaw t J H D Q π∧∀i,0<π i→Fill g F (X∪Q i)
theorem Prepared.finish (ht:t≤k) (tp:1≤t) (mp:1≤M)
 (hp:1≤H) (hd:2≤D) (big:2^(κ*(2*width H (M*2) D))<n)
 (h:Prepared (cost κ t M) H D g F X):
 Reliable t κ M (fun Y=>Fill g F (X∪Y)) := by
 obtain ⟨ι,inst,Q,π,law,done⟩ := h
 apply (realise ht tp mp hp hd big law).mono
 rintro Y ⟨i,pos,sub⟩
 exact fill_mono (union_subset_union (Subset.refl X) sub) (done i pos)
theorem finish_prepared (ht:t≤k) (tp:1≤t) (mp:1≤M)
 (hp:1≤H) (hd:2≤D) (big:2^κ<n)
 (scale:2^((3*κ)*(2*width H (M*2*2) D))<n)
 (first:Reliable t (3*κ) (M*2) (Prepared (cost (3*κ) t (M*2)) H D g F)):
 Reliable t κ M (Fill g F) :=
 bind big first (fun _ hx=>hx.finish ht tp (by omega) hp hd scale)
  (fun sub=>fill_mono sub) mp
def Preparation (k t κ M J:ℕ):Prop :=
 ∃C H D:ℕ,1≤C∧1≤H∧2≤D∧∃n₀:ℕ,∀n≥n₀,
  ∀U:Family n t,C*delta (t-1) U≤n→
  ∀g:Face n t→ℕ,(∀e,g e≤1)→(∀e,e∉U→ g e=1)→Divisible k g→
  ∀F:Family n k,C*delta t F≤B n k t→
   Reliable t κ M (Prepared J H D g F)
theorem solves_of_preparation (ht:t≤k) (tp:1≤t) (mp:1≤M)
 (prep:Preparation k t (3*κ) (M*2) (cost (3*κ) t (M*2))):
 Solves k t 1 κ M := by
 obtain ⟨C,H,D,c,h,d,n₀,ok⟩ := prep
 let N := 2^((3*κ)*(2*width H (M*2*2) D))
 refine ⟨C,c,n₀+2^κ+N+1,?_⟩
 intro n hn U u g le off div F f
 have top:n₀+2^κ+N<n := hn
 have l := lt_of_le_of_lt (Nat.le_add_right (n₀+2^κ) N) top
 apply finish_prepared ht tp mp h d (lt_of_le_of_lt (Nat.le_add_left _ _) l)
  (lt_of_le_of_lt (Nat.le_add_left _ _) top)
 exact ok n ((Nat.le_add_right _ _).trans l.le) U u g le off div F f
end
end Designs.Residual
end
end
section
section
namespace Designs.Mixture
open Finset
open scoped Classical
noncomputable section
variable {ι:Type} [Fintype ι] {n k:ℕ}
abbrev Label (S:ι→Finset (Family n k)) := Σ i,↥(S i)
def choice (S:ι→Finset (Family n k)) (z:Label S):Family n k := z.2.val
def mass (S:ι→Finset (Family n k)) (π:ι→ℝ) (z:Label S) := π z.1/(S z.1).card
variable {S:ι→Finset (Family n k)} {π:ι→ℝ}
omit [Fintype ι] in
theorem nonneg (pos:∀i,0≤π i) (z:Label S):0≤ mass S π z :=
 div_nonneg (pos z.1) (Nat.cast_nonneg _)
theorem total (rich:∀i,(S i).Nonempty) (h:∑i,π i=1):
 ∑z,mass S π z=1 := by
 rw [Fintype.sum_sigma,←h]
 refine sum_congr rfl ?_
 intro i _
 have p:0<((S i).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (rich i))
 simp only [mass,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_div_cancel₀ _ p.ne']
theorem probability (S:ι→Finset (Family n k)) (π:ι→ℝ) (T:Family n k):
 (∑z with T⊆choice S z,mass S π z)=
   ∑i,(((S i).filter fun Q=>T⊆Q).card:ℝ)*(π i/(S i).card) := by
 rw [sum_filter,Fintype.sum_sigma]
 refine sum_congr rfl ?_
 intro i _
 let f (Q:Family n k) := if T⊆Q then π i/(S i).card else 0
 change (∑Q:S i,f Q.val)=_
 rw [show (∑Q:S i,f Q.val)=∑Q∈S i,f Q from sum_attach _ _]
 unfold f
 rw [←sum_filter,sum_const,nsmul_eq_mul]
theorem test (pos:∀i,0≤π i) (T:Family n k) {a b:ℕ}
 (spread:∀i,a*((S i).filter fun Q=>T⊆Q).card≤b*(S i).card)
 (E:ι→Prop) [DecidablePred E] (force:∀i,∀Q∈S i,T⊆Q→E i):
 (a:ℝ)*(∑z with T⊆choice S z,mass S π z)≤b*(∑i with E i,π i) := by
 rw [probability,sum_filter,mul_sum,mul_sum]
 apply sum_le_sum
 intro i _
 by_cases hit:E i
 ·rw [if_pos hit,←mul_assoc]
  have h:(a:ℝ)*((S i).filter fun Q=>T⊆Q).card≤(b:ℝ)*(S i).card := by
   exact_mod_cast spread i
  apply (mul_le_mul_of_nonneg_right h (div_nonneg (pos i) (Nat.cast_nonneg _))).trans
  rcases Nat.eq_zero_or_pos (S i).card with zero | gt
  ·rw [zero,Nat.cast_zero,mul_zero,zero_mul]
   exact mul_nonneg (Nat.cast_nonneg _) (pos i)
  rw [mul_assoc,mul_div_cancel₀ _ (Nat.cast_pos.mpr gt:(0:ℝ)<(S i).card).ne']
 have z:(S i).filter (fun Q=>T⊆Q)= ∅ :=
  eq_empty_of_forall_notMem fun Q h=>
   hit (force i Q (mem_filter.mp h).1 (mem_filter.mp h).2)
 simp [z,hit]
end
end Designs.Mixture
end
end
section
section
namespace Designs.Extension
open Finset Request
open scoped Classical
noncomputable section
variable {n k t A r C:ℕ} {P V W:Family n t} {F Q:Family n k} {e:Face n t}
variable {ι:Type} [Fintype ι] {S:ι→Finset (Family n k)} {π:ι→ℝ}
 {U:ι→Family n t} {Y J:ℕ}
def Survival (Y:ℕ) (U:ι→Family n t) (π:ι→ℝ) :=
 ∀R:Family n t,((Y^R.card:ℕ):ℝ)*(∑i with R⊆U i,π i)≤1
omit [Fintype ι] in
theorem sources (dj:∀i,Disjoint (U i) P) (ok:∀i,∀Q∈S i,Routed P (U i) F Q)
 (T:Family n k) (hit:∃i,∃Q∈S i,T⊆Q):
 ∃R:Family n t,R.card=T.card∧∀i,∀Q∈S i,T⊆Q→R⊆U i := by
 obtain ⟨i,Q,hq,sub⟩ := hit
 have valid := ok i Q hq
 have sel (B:T):∃e∈U i,Through P e B.val := valid.trace _ (sub B.property)
 let s (B:T) := (sel B).choose
 have atB (B:T):(s B).val⊆B.val.val := (sel B).choose_spec.2.1
 have inj:Function.Injective s := by
  intro B D eq
  exact Subtype.ext (card_le_one.mp ((degree_le_delta Q (s B)).trans valid.pack)
   _ (mem_filter.mpr ⟨sub B.property,atB B⟩)
   _ (mem_filter.mpr ⟨sub D.property,by rw [eq];exact atB D⟩))
 refine ⟨univ.image s,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe],?_⟩
 intro j Q' hq' sub' e he
 obtain ⟨B,_,rfl⟩ := mem_image.mp he
 obtain ⟨f,hf,through⟩ := (ok j Q' hq').trace _ (sub' B.property)
 have eq := (through.2 (s B) (atB B)).resolve_right
  (disjoint_left.mp (dj i) (sel B).choose_spec.1)
 exact eq.symm▸hf
theorem joint (pos:∀i,0≤π i) (surv:Survival Y U π)
 (dj:∀i,Disjoint (U i) P) (ok:∀i,∀Q∈S i,Routed P (U i) F Q)
 (spread:∀i,Branch.Spread r (S i)) (T:Family n k):
 (((Y*r)^T.card:ℕ):ℝ)*
   (∑z with T⊆Mixture.choice S z,Mixture.mass S π z)≤1 := by
 by_cases hit:∃i,∃Q∈S i,T⊆Q
 ·obtain ⟨R,size,force⟩ := sources dj ok T hit
  have test := Mixture.test (b := 1) (a := r^T.card) pos T
   (fun i=>by rw [one_mul];exact spread i T) (fun i=>R⊆U i) force
  rw [Nat.cast_one,one_mul] at test
  rw [mul_pow,Nat.cast_mul,mul_assoc]
  apply (mul_le_mul_of_nonneg_left test (Nat.cast_nonneg _)).trans
  simpa only [size] using surv R
 have zero:(univ.filter fun z=>T⊆Mixture.choice S z)= ∅ :=
  eq_empty_of_forall_notMem fun z h=>hit ⟨z.1,z.2.val,z.2.property,(mem_filter.mp h).2⟩
 rw [zero,sum_empty,mul_zero]
 exact zero_le_one
theorem gain {a b:ℕ} {x:ℝ} (pos:0≤x) (p:0<r)
 (small:4*a≤b) (raw:((b^r:ℕ):ℝ)*x≤1):
 4*((a^r:ℕ):ℝ)*x≤1 := by
 have le:4*a^r≤b^r := by
  apply le_trans _ (Nat.pow_le_pow_left small r)
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow p.ne' _)
 exact (mul_le_mul_of_nonneg_right (by exact_mod_cast le:
  (4:ℝ)*((a^r:ℕ):ℝ)≤((b^r:ℕ):ℝ)) pos).trans raw
end
end Designs.Extension
end
end
section
section
namespace Designs.Extension
open Finset Request
open scoped Classical
noncomputable section
variable {n k t A r C:ℕ} {P V W:Family n t} {F Q:Family n k} {e:Face n t}
variable {ι:Type} [Fintype ι] {S:ι→Finset (Family n k)} {π:ι→ℝ}
 {U:ι→Family n t} {J:ℕ}
theorem cheap (hc:1≤C) (hj:1≤J)
 (pos:∀i,0≤π i) (total:∑i,π i=1) (surv:Survival (16*J*C) U π)
 (dj:∀i,Disjoint (U i) P) (ok:∀i,∀Q∈S i,Routed P (U i) F Q)
 (spread:∀i,Branch.Spread (fanout n k t C) (S i))
 (rich:∀i,(S i).Nonempty):
 Sampling.TestLaw t J 1 2 (Mixture.choice S) (Mixture.mass S π) := by
 have lower:4*(J*n^d k t)≤16*J*C*fanout n k t C := by
  rw [←Nat.mul_assoc]
  apply (Nat.mul_le_mul_left _ (fanout_bounds k n t hc).1).trans_eq
  ring
 have nonneg (T:Family n k):
  0≤∑z with T⊆Mixture.choice S z,Mixture.mass S π z :=
  sum_nonneg fun z _=>Mixture.nonneg pos z
 refine ⟨Mixture.nonneg pos,Mixture.total rich total,?_,?_,?_⟩
 ·exact fun z _=>(ok _ z.2.val z.2.property).pack
 ·intro T ne
  rw [one_pow,Nat.cast_one]
  exact gain (nonneg T) (card_pos.mpr ne)
   ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hj)).trans lower)
   (joint pos surv dj ok spread T)
 intro T ne _
 exact gain (nonneg T) (card_pos.mpr ne) lower (joint pos surv dj ok spread T)
theorem prepare (hk:t<k) (hn:2*k≤n) (hc:1≤C) (hj:1≤J)
 (big:4*C≤n) (ha:capacity k C≤n)
 (pos:∀i,0≤π i) (total:∑i,π i=1)
 (surv:Survival (16*J*C) U π)
 (dj:∀i,Disjoint (U i) P)
 (small:∀i,2*(capacity k C)^t*delta (t-1) (U i)≤n)
 (rich:∀i,∀e∈U i,Many C P F e)
 {g:Face n t→ℕ} {X:Family n k}
 (finish:∀i,∀Q,Routed P (U i) F Q→Residual.Fill g F (X∪Q)):
 Residual.Prepared J 1 2 g F X := by
 have choices (i) := extension_family hk hn hc big ha (small i) (rich i)
 let S i := (choices i).choose
 have ok:∀i,∀Q∈S i,Routed P (U i) F Q := fun i=>(choices i).choose_spec.2.2
 exact ⟨Mixture.Label S,inferInstance,Mixture.choice S,Mixture.mass S π,
  cheap hc hj pos total surv dj ok (fun i=>(choices i).choose_spec.2.1)
   (fun i=>(choices i).choose_spec.1),
  fun z _=>finish _ _ (ok z.1 _ z.2.property)⟩
end
end Designs.Extension
end
end
section
section
namespace Designs.Residual
open Finset Extension
open scoped Classical
noncomputable section
variable {n k t J C:ℕ} {P R W:Family n t} {F X Q:Family n k} {g:Face n t→ℕ}
def loadOf (W:Family n t) (e:Face n t) := if e∈W then 1 else 0
def Partial (g h:Face n t→ℕ) (F X:Family n k) :=
 ∃D:Family n k,Disjoint D F∧D⊆X∧∀e,degree D e.val+h e=g e
theorem Partial.divisible {h:Face n t→ℕ}
 (s:Partial g h F X) (div:Divisible k g):Divisible k h := by
 obtain ⟨D,_,_,eq⟩ := s
 have le (e):degree D e.val≤g e := by rw [←eq];omega
 have d:debit g D=h := by
  funext e
  rw [debit,←eq,Nat.add_sub_cancel_left]
 exact d▸debit_divisible div le
theorem Partial.combine {h:Face n t→ℕ} {Y:Family n k} (ht:t≤k)
 (one:∀e,g e≤1) (s:Partial g h F X) (fin:Fill h F Y):
 Fill g F (X∪Y) := by
 obtain ⟨D,clean,sub,eq⟩ := s
 obtain ⟨B,good,inc,sat⟩ := fin
 have disj:Disjoint D B := by
  apply disjoint_left.mpr
  intro T hd hb
  let e := Sampling.root ht T
  have a:0<degree D e.val := card_pos.mpr
   ⟨T,mem_filter.mpr ⟨hd,Sampling.incident ht T⟩⟩
  have b:0<degree B e.val := card_pos.mpr
   ⟨T,mem_filter.mpr ⟨hb,Sampling.incident ht T⟩⟩
  have := eq e
  have := one e
  rw [sat] at b
  omega
 refine ⟨D∪B,disjoint_union_left.mpr ⟨clean,good⟩,union_subset_union sub inc,?_⟩
 intro e
 rw [degree_union disj,sat,eq]
structure Absorbs (R P:Family n t) (F X:Family n k):Prop where
 sub:P⊆R
 fill:∀U⊆P,Divisible k (loadOf (R \ U))→Fill (loadOf (R \ U)) F X
theorem debit_extension (dj:Disjoint W R) (inc:P⊆R) (ext:Routed P W F Q):
 ∃U⊆P,Partial (loadOf (R∪W)) (loadOf (R \ U)) F Q := by
 let U := P∩covered t Q
 refine ⟨U,inter_subset_left,Q,ext.fresh,Subset.refl _,?_⟩
 intro e
 by_cases w:e∈W
 ·have no:e∉R := disjoint_left.mp dj w
  simp [loadOf,ext.serve e w,w,no]
 by_cases hit:0<degree Q e.val
 ·have eq:degree Q e.val=1 := le_antisymm
   ((degree_le_delta Q e).trans ext.pack) hit
  obtain ⟨B,hb⟩ := card_pos.mp hit
  obtain ⟨h,sub⟩ := mem_filter.mp hb
  obtain ⟨f,hf,tr⟩ := ext.trace _ h
  have p:e∈P := (tr.2 e sub).resolve_left (fun e'=>w (e'.symm▸hf))
  have u:e∈U := mem_inter.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  simp [loadOf,eq,inc p,u]
 have z:degree Q e.val=0 := by omega
 have no:e∉U := fun h=>hit (mem_filter.mp (mem_inter.mp h).2).2
 simp [loadOf,w,no,z]
theorem absorb (ht:t≤k) (one:∀e,g e≤1) (div:Divisible k g)
 (reserve:Absorbs R P F X) (dj:Disjoint W R)
 (first:Partial g (loadOf (R∪W)) F X) (ext:Routed P W F Q):
 Fill g F (X∪Q) := by
 obtain ⟨U,sub,step⟩ := debit_extension dj reserve.sub ext
 have ready := reserve.fill U sub (step.divisible (first.divisible div))
 have last := step.combine ht (fun e=>by unfold loadOf;split<;>omega) ready
 exact fill_mono (union_subset subset_union_left (union_subset subset_union_right
  subset_union_left)) (first.combine ht one last)
end
end Designs.Residual
end
end
section
section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section
variable {n k t j D A:ℕ} {G:Family n t} {F:Family n k}
def coeff (e:Face n t) (Y:Face n (k+t)) (B:Face n k):ℝ :=
 ∑S∈e.val.powerset,if B.val⊆Y.val \ S then
  (-1:ℝ)^S.card/((k-S.card).choose (k-t):ℝ) else 0
theorem zero_off (e:Face n t) (Y:Face n (k+t)) (B:Face n k) (no:¬B.val⊆Y.val):
 coeff e Y B=0 := by
 apply sum_eq_zero
 intro S _
 exact if_neg fun h=>no (h.trans sdiff_subset)
theorem bounded (e:Face n t) (Y:Face n (k+t)) (B:Face n k):
 |coeff e Y B| ≤(2:ℝ)^t := by
 have one (S:Finset (Fin n)) (_:S∈e.val.powerset):
  |if B.val⊆Y.val \ S then
    (-1:ℝ)^S.card/((k-S.card).choose (k-t):ℝ) else 0| ≤1 := by
  split
  ·rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (Nat.cast_nonneg _)]
   rcases Nat.eq_zero_or_pos ((k-S.card).choose (k-t)) with z | p
   ·simp [z]
   exact (div_le_iff₀ (Nat.cast_pos.mpr p)).mpr (by rw [one_mul];exact_mod_cast p)
  simp
 apply (abs_sum_le_sum_abs _ _).trans
 apply (sum_le_sum one).trans_eq
 rw [sum_const,card_powerset,e.property,nsmul_eq_mul,mul_one]
 norm_cast
theorem local_sum (hk:t≤k) (e f:Face n t) (Y:Face n (k+t)) (ey:e.val⊆Y.val)
 (S:Finset (Fin n)) (hs:S∈e.val.powerset):
 (∑B:Face n k with f.val⊆B.val,if B.val⊆Y.val \ S then
   (-1:ℝ)^S.card/((k-S.card).choose (k-t):ℝ) else 0)=
   if f.val⊆Y.val \ S then (-1:ℝ)^S.card else 0 := by
 by_cases ok:f.val⊆Y.val \ S
 ·rw [if_pos ok,←sum_filter,sum_const,nsmul_eq_mul,filter_filter,interval_card f _ hk ok]
  have size := (card_le_card (mem_powerset.mp hs)).trans_eq e.property
  have pos:(0:ℝ)<(k-S.card).choose (k-t) :=
   Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [card_sdiff_of_subset ((mem_powerset.mp hs).trans ey),Y.property,
   show k+t-S.card-t=k-S.card by omega,mul_div_cancel₀ _ pos.ne']
 rw [if_neg ok]
 apply sum_eq_zero
 intro B hb
 exact if_neg fun h=>ok ((mem_filter.mp hb).2.trans h)
theorem correct (hk:t≤k) (e f:Face n t) (Y:Face n (k+t)) (ey:e.val⊆Y.val):
 (∑B:Face n k with f.val⊆B.val,coeff e Y B)=if e=f then 1 else 0 := by
 unfold coeff
 rw [sum_comm,sum_congr rfl (local_sum hk e f Y ey)]
 by_cases fy:f.val⊆Y.val
 ·have eq:(e.val.powerset.filter fun S=>f.val⊆Y.val \ S)=(e.val \ f.val).powerset := by
   ext S
   simp only [mem_filter,mem_powerset,subset_sdiff,fy,true_and,disjoint_comm (a := f.val)]
  have empty:e.val \ f.val= ∅ ↔e=f := by
   rw [sdiff_eq_empty_iff_subset]
   exact ⟨fun h=>Subtype.ext (eq_of_subset_of_card_le h
    (f.property.trans e.property.symm).le),fun h=>h▸Subset.refl _⟩
  rw [←sum_filter,eq]
  simp only [←empty]
  exact_mod_cast (sum_powerset_neg_one_pow_card (x := e.val \ f.val))
 have ne:e≠f := fun h=>fy (h▸ey)
 rw [if_neg ne]
 exact sum_eq_zero fun S _=>if_neg fun h=>fy (h.trans sdiff_subset)
end
end Designs.Balance
end
end
section
section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section
variable {n k t j D A:ℕ} {G:Family n t} {F:Family n k}
variable {X:Finset (Finset (Fin n))} {V S:Finset (Fin n)}
structure Host (A t:ℕ) (X:Finset (Finset (Fin n))) (F:Family n k):Prop where
 high:t<k
 pos:2≤A
 size:2*(k+t)≤n
 down:∀V∈X,∀S⊆V,S∈X
 dense:∀S∈X,S.card<t→
  A*(univ.filter fun x:Fin n=>x∈S∨insert x S∉X).card≤n
 sparse:A^(k-t+1)*delta t F≤B n k t
def permitted (A t:ℕ) (X:Finset (Finset (Fin n))) (F:Family n k)
    (S:Finset (Fin n)) :=
 (S.card≤t→S∈X)∧
   (t≤S.card→S.card≤k→A^(k-S.card+1)*degree F S≤n^(k-S.card))
def good (A t:ℕ) (X:Finset (Finset (Fin n))) (F:Family n k)
    (V:Finset (Fin n)) := ∀S⊆V,permitted A t X F S
theorem Host.at_row (host:Host A t X F) (e:Face n t):
 A^(k-t+1)*degree F e.val≤n^(k-t) := by
 apply (Nat.mul_le_mul_left _ (degree_le_delta _ e)).trans
 apply host.sparse.trans
 exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
theorem Host.start (host:Host A t X F) (e:Face n t) (he:e.val∈X):
 good A t X F e.val := by
 intro S sub
 refine ⟨fun _=>host.down e.val he S sub,?_⟩
 intro large _
 have size := le_antisymm ((card_le_card sub).trans_eq e.property) large
 rw [size]
 exact host.at_row ⟨S,size⟩
theorem Host.legal (host:Host A t X F) (hv:good A t X F V) (B:Face n k)
 (sub:B.val⊆V):B∉F := by
 have bound := (hv B.val sub).2 (host.high.le.trans_eq B.property.symm) B.property.le
 rw [B.property,Nat.sub_self,pow_one,pow_zero] at bound
 intro h
 have p:0<degree F B.val := card_pos.mpr ⟨B,mem_filter.mpr ⟨h,Subset.refl _⟩⟩
 have := (Nat.le_mul_of_pos_right A p).trans bound
 exact (by have := host.pos;omega)
def losses (A t:ℕ) (X:Finset (Finset (Fin n))) (F:Family n k)
    (S:Finset (Fin n)) :=
 univ.filter fun x=>x∉S∧¬permitted A t X F (insert x S)
theorem Host.losses (host:Host A t X F) (ok:permitted A t X F S):
 A*(Balance.losses A t X F S).card≤k*n := by
 have hk := host.high
 let U := Balance.losses A t X F S
 have miss (x) (h:x∈U) := (mem_filter.mp h).2
 by_cases small:S.card<t
 ·apply le_trans _ (Nat.le_mul_of_pos_left n (by omega:0<k))
  apply le_trans _ (host.dense S (ok.1 small.le) small)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨out,no⟩ := miss x hx
  refine mem_filter.mpr ⟨mem_univ _,Or.inr ?_⟩
  intro present
  apply no
  refine ⟨fun _=>present,?_⟩
  intro big _
  have eq:(insert x S).card=t := by rw [card_insert_of_notMem out] at big ⊢;omega
  rw [eq]
  exact host.at_row ⟨_,eq⟩
 by_cases large:k≤S.card
 ·have emp:U= ∅ := by
   apply eq_empty_of_forall_notMem
   intro x hx
   obtain ⟨out,no⟩ := miss x hx
   apply no
   unfold permitted
   rw [card_insert_of_notMem out]
   exact ⟨fun _=>by omega,fun _ _=>by omega⟩
  rw [show Balance.losses A t X F S=U from rfl,emp,card_empty,mul_zero]
  exact Nat.zero_le _
 let j := k-S.card-1
 have size:k-S.card=j+1 := by unfold j;omega
 have each (x) (hx:x∈U):n^j≤A^(j+1)*degree F (insert x S) := by
  obtain ⟨out,no⟩ := miss x hx
  apply le_of_not_ge
  intro le
  apply no
  unfold permitted
  rw [card_insert_of_notMem out,show k-(S.card+1)=j by unfold j;omega]
  exact ⟨fun _=>by omega,fun _ _=>le⟩
 have cnt := sum_le_sum each
 rw [sum_const,Nat.nsmul_eq_mul,←mul_sum] at cnt
 have upper:∑x∈U,degree F (insert x S)≤k*degree F S :=
  (sum_le_univ_sum_of_nonneg fun x=>Nat.zero_le _).trans_eq (Request.degree_sum F S)
 have cap := ok.2 (le_of_not_gt small) (le_of_not_ge large)
 rw [size,pow_succ n] at cap
 have pn:0<n := by have := host.size;omega
 apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := j) pn)
 rw [Nat.mul_assoc A]
 apply (Nat.mul_le_mul_left A (cnt.trans (Nat.mul_le_mul_left _ upper))).trans
 rw [show A*(A^(j+1)*(k*degree F S))=k*(A^(j+1+1)*degree F S) by rw [pow_succ A (j+1)];ring]
 exact (Nat.mul_le_mul_left k cap).trans_eq (by ring)
end
end Designs.Balance
end
end
section
section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section
variable {n k t j D A:ℕ} {G:Family n t} {F:Family n k}
variable {X:Finset (Finset (Fin n))} {V S:Finset (Fin n)}
def lossCost (k t:ℕ) := 2^(k+t)*k
def goodSets (A t j:ℕ) (X:Finset (Finset (Fin n))) (F:Family n k):Family n j :=
 univ.filter fun Y=>good A t X F Y.val
theorem Host.bad_points (host:Host A t X F) (ok:good A t X F V) (size:V.card≤k+t):
 A*(univ.filter fun x=>x∉V∧¬good A t X F (insert x V)).card≤lossCost k t*n := by
 have inc:(univ.filter fun x=>x∉V∧¬good A t X F (insert x V))⊆
  V.powerset.biUnion (Balance.losses A t X F) := by
  intro x hx
  obtain ⟨_,out,bad⟩ := mem_filter.mp hx
  unfold good at bad
  push Not at bad
  obtain ⟨S,sub,fail⟩ := bad
  have mem:x∈S := by
   by_contra no
   exact fail (ok S (fun a ha=>
    (mem_insert.mp (sub ha)).resolve_left (fun he=>no (he▸ha))))
  have old:S.erase x⊆V := fun a ha=>
   (mem_insert.mp (sub (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
  exact mem_biUnion.mpr ⟨S.erase x,mem_powerset.mpr old,
   mem_filter.mpr ⟨mem_univ _,notMem_erase _ _,by rwa [insert_erase mem]⟩⟩
 apply (Nat.mul_le_mul_left _ ((card_le_card inc).trans card_biUnion_le)).trans
 rw [mul_sum]
 apply (sum_le_sum (fun S hs=>host.losses (ok S (mem_powerset.mp hs)))).trans
 rw [sum_const,Nat.nsmul_eq_mul,card_powerset,lossCost,Nat.mul_assoc]
 exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) size)
theorem Host.successors (host:Host A t X F) (hj:j<k+t)
 (V:Face n j) (ok:good A t X F V.val):
 A*(n-j)≤A*degree (goodSets A t (j+1) X F) V.val+2*lossCost k t*(n-j) := by
 let bad := univ.filter fun x=>x∉V.val∧¬good A t X F (insert x V.val)
 let U := univ \ V.val
 have le:(U \ bad).card≤degree (goodSets A t (j+1) X F) V.val := by
  have size (x:Fin n) (h:x∈U \ bad):(insert x V.val).card=j+1 := by
   rw [card_insert_of_notMem (mem_sdiff.mp (mem_sdiff.mp h).1).2,V.property]
  let f (x: ↥(U \ bad)):Face n (j+1) := ⟨_,size x x.property⟩
  rw [←Fintype.card_coe,←card_univ]
  apply card_le_card_of_injOn f
  ·intro x _
   have hx := mem_sdiff.mp x.property
   have goodX:good A t X F (insert x.val V.val) := Classical.byContradiction fun no=>
    hx.2 (mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hx.1).2,no⟩)
   exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,goodX⟩,subset_insert _ _⟩
  intro x _ y _ eq
  have h:insert x.val V.val=insert y.val V.val := congrArg Subtype.val eq
  apply Subtype.ext
  exact (mem_insert.mp (show x.val∈insert y.val V.val from h▸mem_insert_self _ _)).resolve_right
   (mem_sdiff.mp (mem_sdiff.mp x.property).1).2
 have cnt:n-j≤degree (goodSets A t (j+1) X F) V.val+bad.card := by
  have a:U.card=n-j := by
   rw [show U=univ \ V.val from rfl,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin,V.property]
  have b := (le_card_sdiff bad U).trans le
  omega
 apply (Nat.mul_le_mul_left A cnt).trans
 rw [Nat.mul_add]
 apply Nat.add_le_add_left
 have bd := host.bad_points ok (V.property.le.trans hj.le)
 apply bd.trans
 rw [Nat.mul_comm 2,Nat.mul_assoc]
 exact Nat.mul_le_mul_left _ (by have := host.size;omega)
end
end Designs.Balance
end
end
section
section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section
variable {n k t j D A:ℕ} {G:Family n t} {F:Family n k}
variable {X:Finset (Finset (Fin n))} {V S:Finset (Fin n)}
theorem Host.growth (host:Host A t X F) (lo:t≤j) (hi:j<k+t)
 (e:Face n t):
 A*degree (goodSets A t j X F) e.val*(n-j)≤
  A*degree (goodSets A t (j+1) X F) e.val*(j+1-t)+
   2*lossCost k t*degree (goodSets A t j X F) e.val*(n-j) := by
 let S := (goodSets A t j X F).filter fun V=>e.val⊆V.val
 let f (V:Face n j) := degree (goodSets A t (j+1) X F) V.val
 have le:(∑V∈S,f V)≤degree (goodSets A t (j+1) X F) e.val*(j+1-t) := by
  have count := flag_count (t := j) (goodSets A t (j+1) X F) e lo
  rw [L,show j+1-t=j-t+1 by omega,Nat.choose_succ_self_right,
   show j-t+1=j+1-t by omega] at count
  apply le_trans _ count.le
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>Nat.zero_le _)
  exact fun V h=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
 have each (V) (h:V∈S) := host.successors hi V (mem_filter.mp (mem_filter.mp h).1).2
 have sum := sum_le_sum each
 rw [sum_const,sum_add_distrib,←mul_sum,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at sum
 have s:S.card=degree (goodSets A t j X F) e.val := rfl
 rw [s] at sum
 have fin := sum.trans (Nat.add_le_add_right (Nat.mul_le_mul_left A le) _)
 simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using fin
theorem Host.count (host:Host A t X F) (e:Face n t) (he:e.val∈X)
 (lo:t≤j) (hi:j≤k+t):
 A*(n-t).choose (j-t)≤A*degree (goodSets A t j X F) e.val+
  2*lossCost k t*(j-t)*(n-t).choose (j-t) := by
 induction j,lo using Nat.le_induction with
 | base=>
   have one:1≤degree (goodSets A t t X F) e.val :=
    card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,host.start e he⟩,Subset.refl _⟩⟩
   rw [Nat.sub_self,Nat.choose_zero_right,mul_zero,zero_mul,add_zero]
   exact Nat.mul_le_mul_left _ one
 | succ j hj ih=>
   have le := ih (by omega)
   have p := host.growth hj hi e
   have all:degree (goodSets A t j X F) e.val≤(n-t).choose (j-t) :=
    (degree_mono (subset_univ _) _).trans_eq (full_degree e hj)
   have aux:(n-t).choose (j+1-t)*(j+1-t)=(n-t).choose (j-t)*(n-j) := by
    rw [show j+1-t=j-t+1 by omega,Nat.choose_succ_right_eq,show n-t-(j-t)=n-j by omega]
   apply Nat.le_of_mul_le_mul_right _ (by omega:0<j+1-t)
   rw [Nat.add_mul,Nat.mul_assoc A,aux,←Nat.mul_assoc,Nat.mul_assoc (2*lossCost k t*(j+1-t)),aux]
   apply (Nat.mul_le_mul_right _ le).trans
   rw [Nat.add_mul]
   apply (Nat.add_le_add_right p _).trans
   have h := Nat.mul_le_mul_right (n-j) (Nat.mul_le_mul_left (2*lossCost k t) all)
   apply (Nat.add_le_add_right (Nat.add_le_add_left h _) _).trans_eq
   rw [show j+1-t=j-t+1 by omega]
   ring
end
end Designs.Balance
end
end
section
section
namespace Designs.Extension
open Finset Request
open scoped Classical
noncomputable section
variable {n k t A r C:ℕ} {P V W:Family n t} {F Q:Family n k} {e:Face n t}
variable {ι:Type} [Fintype ι] {U:ι→Family n t} {π:ι→ℝ} {Y L:ℕ}
def star (t:ℕ) (e:Face n (t-1)) := (univ:Family n t).filter fun f=>e.val⊆f.val
def tests (n t L:ℕ) :=
 (univ:Family n (t-1)).biUnion fun e=>
   (star t e).powerset.filter fun R=>n<L*R.card
theorem tests_card (ht:1≤t):(tests n t L).card≤2^(n+n) := by
 have cnt (e:Face n (t-1)) (_:e∈univ):
  ((star t e).powerset.filter fun R=>n<L*R.card).card≤2^n := by
  apply (card_filter_le _ _).trans
  rw [card_powerset]
  apply Nat.pow_le_pow_right (by decide)
  change degree (univ:Family n t) e.val≤_
  rw [full_degree e (Nat.sub_le _ _),show t-(t-1)=1 by omega,Nat.choose_one_right]
  exact Nat.sub_le _ _
 apply card_biUnion_le.trans
 apply (sum_le_sum cnt).trans
 rw [sum_const,Nat.nsmul_eq_mul,pow_add]
 apply Nat.mul_le_mul_right
 have sub:(univ:Family n (t-1)).card≤((univ:Finset (Fin n)).powerset).card :=
  card_le_card_of_injOn Subtype.val (fun _ _=>mem_powerset.mpr (subset_univ _))
   (fun _ _ _ _ eq=>Subtype.ext eq)
 simpa only [card_powerset,card_univ,Fintype.card_fin] using sub
theorem witness (W:Family n t) (bad:¬L*delta (t-1) W≤n):
 ∃R∈tests n t L,R⊆W := by
 have ex:∃e:Face n (t-1),n<L*degree W e.val := by
  by_contra! h
  apply bad
  unfold delta
  by_cases lp:L=0
  ·simp [lp]
  have pos := Nat.pos_of_ne_zero lp
  rw [Nat.mul_comm,←Nat.le_div_iff_mul_le pos]
  apply Finset.sup_le
  intro e _
  rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]
  exact h _
 obtain ⟨e,high⟩ := ex
 let R := W.filter fun f=>e.val⊆f.val
 have sub:R⊆star t e := fun f hf=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩
 exact ⟨R,mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨mem_powerset.mpr sub,high⟩⟩,
  filter_subset _ _⟩
theorem bad_mass (ht:1≤t) (hn:1≤n) (hy:1≤Y) (pos:∀i,0≤π i)
 (surv:Survival (2^(3*L)*Y) U π):
 2*(∑i with ¬L*delta (t-1) (U i)≤n,π i)≤1 := by
 let f := fun R:Family n t=>∑i with R⊆U i,π i
 let D := tests n t L
 have bound (R) (hr:R∈D):((2^(3*n):ℕ):ℝ)*f R≤1 := by
  obtain ⟨e,_,hh⟩ := mem_biUnion.mp hr
  have large := (mem_filter.mp hh).2
  have le:2^(3*n)≤(2^(3*L)*Y)^R.card := by
   apply le_trans _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hy) _)
   rw [←pow_mul,Nat.mul_assoc]
   exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ large.le)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
   (sum_nonneg fun i _=>pos i)).trans (surv R)
 have cnt := sum_le_sum bound
 rw [←mul_sum,sum_const,nsmul_eq_mul,mul_one] at cnt
 have cover:(∑i with ¬L*delta (t-1) (U i)≤n,π i)≤∑R∈D,f R := by
  unfold f
  simp only [sum_filter]
  rw [sum_comm (s := D)]
  apply sum_le_sum
  intro i _
  by_cases h:L*delta (t-1) (U i)≤n
  ·rw [if_neg (not_not.mpr h)]
   exact sum_nonneg fun _ _=>by split;exact pos _;exact le_rfl
  obtain ⟨R,hr,sub⟩ := witness _ h
  apply le_trans _ (single_le_sum (f := fun R=>if R⊆U i then π i else 0)
   (fun _ _=>by split;exact pos _;exact le_rfl) hr)
  simp [h,sub]
 have size:2*D.card≤2^(3*n) := by
  apply (Nat.mul_le_mul_left _ (tests_card ht)).trans
  rw [Nat.mul_comm,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)
 have positive:(0:ℝ)<((2^(3*n):ℕ):ℝ) := by positivity
 apply (mul_le_mul_iff_right₀ positive).mp
 rw [mul_one,mul_left_comm]
 have le := (mul_le_mul_of_nonneg_left cover positive.le).trans cnt
 apply (mul_le_mul_of_nonneg_left le (by norm_num:(0:ℝ)≤2)).trans
 exact_mod_cast size
end
end Designs.Extension
end
end
section
section
namespace Designs.Extension
open Finset Request
open scoped Classical
noncomputable section
variable {n k t A r C:ℕ} {P V W:Family n t} {F Q:Family n k} {e:Face n t}
variable {ι:Type} [Fintype ι] {U:ι→Family n t} {π:ι→ℝ} {Y L:ℕ}
theorem restrict (π:ι→ℝ) (pos:∀i,0≤π i) (S:Finset ι) (p:ι→Prop)
 [DecidablePred p]:
 (∑i:S with p i.val,π i.val)≤∑i with p i,π i := by
 rw [sum_filter,sum_filter]
 apply le_trans (le_of_eq (sum_attach S (fun i=>if p i then π i else 0)))
 exact sum_le_univ_sum_of_nonneg fun i=>by split;exact pos _;exact le_rfl
theorem condition (ht:1≤t) (hn:1≤n) (hy:1≤Y) (pos:∀i,0≤π i)
 (total:∑i,π i=1) (surv:Survival (2^(3*L)*(2*Y)) U π):
 ∃S:Finset ι,∃ρ:S→ℝ,(∀i,0≤ρ i)∧(∑i,ρ i=1)∧
  Survival Y (fun i:S=>U i.val) ρ∧∀i:S,L*delta (t-1) (U i.val)≤n := by
 let good := fun i=>L*delta (t-1) (U i)≤n
 let S := univ.filter good
 let B := ∑i∈S,π i
 have big:1≤2*B := by
  have err := bad_mass ht hn (by omega:1≤2*Y) pos surv
  have eq := (sum_filter_add_sum_filter_not (s := univ) good π).trans total
  change B+(∑i with ¬L*delta (t-1) (U i)≤n,π i)=1 at eq
  linarith
 have p:0<B := by linarith
 let ρ := fun i:S=>π i.val/B
 have norm:∑i,ρ i=1 := by
  unfold ρ
  simp only [div_eq_mul_inv,←sum_mul]
  rw [←div_eq_mul_inv,show (∑i:S,π i.val)=B from sum_attach S π,div_self p.ne']
 refine ⟨S,ρ,fun i=>div_nonneg (pos i.val) p.le,norm,?_,fun i=>(mem_filter.mp i.property).2⟩
 intro R
 rcases eq_empty_or_nonempty R with rfl | ne
 ·simpa using norm.le
 have coeff:2*Y^R.card≤(2^(3*L)*(2*Y))^R.card := by
  apply le_trans _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (3*L))) R.card)
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (card_pos.mpr ne).ne' _)
 have one := restrict π pos S (fun i=>R⊆U i)
 unfold ρ
 simp only [div_eq_mul_inv,←sum_mul]
 rw [←div_eq_mul_inv,←mul_div_assoc,div_le_iff₀ p,one_mul]
 apply (mul_le_mul_iff_right₀ (by norm_num:(0:ℝ)<2)).mp
 rw [←mul_assoc]
 apply le_trans _ big
 apply le_trans _ (surv R)
 have h:(2:ℝ)*((Y^R.card:ℕ):ℝ)≤(((2^(3*L)*(2*Y))^R.card:ℕ):ℝ) :=
  by exact_mod_cast coeff
 exact mul_le_mul h one (sum_nonneg fun _ _=>pos _) (Nat.cast_nonneg _)
end
end Designs.Extension
end
end
section
section
namespace Designs.Residual
open Finset Extension
open scoped Classical
noncomputable section
variable {n k t J C:ℕ} {P R W:Family n t} {F X Q:Family n k} {g:Face n t→ℕ}
variable {G:Family n t} {Z:Family n k} {D Y:ℕ}
def Dense (D:ℕ) (G:Family n t):Prop :=
 ∃X:Finset (Finset (Fin n)),∅ ∈X∧
  (∀U∈X,U.card≤t∧∀V⊆U,V∈X)∧
  (∀e:Face n t,e∈G↔e.val∈X)∧
  ∀U∈X,U.card<t→
   D*(univ.filter fun x:Fin n=>x∈U∨insert x U∉X).card≤n
def Pilot (D C:ℕ) (g:Face n t→ℕ) (F X:Family n k):Prop :=
 ∃R P G:Family n t,Absorbs R P F X∧Disjoint G R∧Dense D G∧
  Partial g (loadOf (R∪G)) F X∧∀e∈G,Many C P F e
def Leftovers (Y:ℕ) (G:Family n t) (F Z:Family n k):Prop :=
 ∃ι:Type,∃_:Fintype ι,∃U:ι→Family n t,∃π:ι→ℝ,
  (∀i,0≤π i)∧(∑i,π i=1)∧Survival Y U π∧
  ∀i,U i⊆G∧Partial (loadOf G) (loadOf (U i)) F Z
theorem Partial.keep (dj:Disjoint G R) (sub:W⊆G)
 (step:Partial (loadOf G) (loadOf W) F Z):
 Partial (loadOf (R∪G)) (loadOf (R∪W)) F Z := by
 obtain ⟨B,clean,inc,ok⟩ := step
 refine ⟨B,clean,inc,?_⟩
 intro e
 have eq := ok e
 by_cases h:e∈R
 ·have no:e∉G := disjoint_right.mp dj h
  have nw:e∉W := fun w=>no (sub w)
  simp [loadOf,no,nw] at eq
  simp [loadOf,h,eq]
 simpa [loadOf,h] using eq
def demand (k t J C:ℕ) := 2^(3*(2*capacity k C^t))*(2*(16*J*C))
theorem prepare_last (hk:t<k) (ht:1≤t) (hn:2*k≤n) (hc:1≤C) (hj:1≤J)
 (big:4*C≤n) (ha:capacity k C≤n)
 (one:∀e,g e≤1) (div:Divisible k g)
 (reserve:Absorbs R P F X) (dj:Disjoint G R)
 (first:Partial g (loadOf (R∪G)) F X) (rich:∀e∈G,Many C P F e)
 (data:Leftovers (demand k t J C) G F Z):
 Prepared J 1 2 g F (X∪Z) := by
 obtain ⟨ι,inst,U,π,pos,total,surv,steps⟩ := data
 obtain ⟨S,ρ,hρ,norm,bound,small⟩ := condition ht (by omega)
  (Nat.mul_pos (Nat.mul_pos (by decide:0<16) hj) hc) pos total surv
 refine prepare hk hn hc hj big ha hρ norm bound
  (fun i=>disjoint_of_subset_right reserve.sub (disjoint_of_subset_left (steps i.val).1 dj)) small
  (fun i e he=>rich e ((steps i.val).1 he)) ?_
 intro i Q ext
 have part := (steps i.val).2.keep dj (steps i.val).1
 have reserve':Absorbs R P F (X∪Z) :=
  ⟨reserve.sub,fun U h d=>fill_mono subset_union_left (reserve.fill U h d)⟩
 have part':Partial (loadOf (R∪G)) (loadOf (R∪U i.val)) F (X∪Z) := by
  obtain ⟨B,clean,inc,ok⟩ := part
  exact ⟨B,clean,inc.trans subset_union_right,ok⟩
 have done := absorb hk.le (fun e=>by unfold loadOf;split<;>omega)
  (first.divisible div) reserve' (disjoint_of_subset_left (steps i.val).1 dj) part' ext
 exact fill_mono (union_subset (subset_trans subset_union_left subset_union_left) (Subset.refl _))
  (first.combine hk.le one done)
end
end Designs.Residual
end
end
section
section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section
variable {n k t j D A:ℕ} {G:Family n t} {F:Family n k}
variable {X:Finset (Finset (Fin n))} {V S:Finset (Fin n)}
def legal (G:Family n t) (F:Family n k) :=
 univ.filter fun T:Face n k=>T∉F∧∀e:Face n t,e.val⊆T.val→e∈G
def defect (k t:ℕ) := 2*lossCost k t*k
def price (k t:ℕ) := 2^t*(k+t).choose t*k.choose (k-t)
def limit (k t:ℕ) := 4*defect k t*price k t+2*defect k t+2
def tolerance (k t:ℕ) := limit k t^(k-t+1)
def templates (n k t:ℕ) := (n-t).choose k
def short (G:Family n t) (F:Family n k) (e:Face n t) :=
 B n k t-degree (legal G F) e.val
structure Data (G:Family n t) (F:Family n k) (H:Family n (k+t)):Prop where
 high:t<k
 big:k+t≤n
 localLegal:∀Y∈H,∀T:Face n k,T.val⊆Y.val→T∈legal G F
 many:∀e∈G,templates n k t≤2*degree H e.val
 gap:∀e∈G,limit k t*short G F e≤defect k t*B n k t
theorem Host.valid (host:Host A t X F) (rows:∀e:Face n t,e∈G↔e.val∈X)
 (hv:good A t X F V) (T:Face n k) (sub:T.val⊆V):T∈Balance.legal G F := by
 refine mem_filter.mpr ⟨mem_univ _,host.legal hv T sub,?_⟩
 exact fun e h=>(rows e).mpr ((hv e.val (h.trans sub)).1 e.property.le)
theorem limit_pos (k t:ℕ):2≤limit k t := Nat.le_add_left _ _
theorem make_data (hk:t<k) (hn:2*(k+t)≤n)
 (dense:Residual.Dense (tolerance k t) G) (sparse:tolerance k t*delta t F≤B n k t):
 ∃H:Family n (k+t),Data G F H := by
 obtain ⟨X,_,down,rows,ext⟩ := dense
 let A := limit k t
 have ap:2≤A := limit_pos k t
 have host:Host A t X F := by
  refine ⟨hk,ap,hn,fun _ h=>(down _ h).2,?_,sparse⟩
  intro U hu u
  exact (Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.succ_ne_zero (k-t)) A)).trans (ext U hu u)
 refine ⟨goodSets A t (k+t) X F,⟨hk,by omega,?_,?_,?_⟩⟩
 ·exact fun Y h=>host.valid rows (mem_filter.mp h).2
 ·intro e he
  have cnt := host.count e ((rows e).mp he) (by omega:t≤k+t) le_rfl
  rw [Nat.add_sub_cancel] at cnt
  have loss:2*defect k t≤A := by unfold A limit;omega
  have p:0<A := by omega
  unfold templates
  apply Nat.le_of_mul_le_mul_left _ p
  have a := Nat.mul_le_mul_right ((n-t).choose k) loss
  rw [Nat.mul_assoc 2] at a
  rw [Nat.mul_left_comm]
  unfold defect at a
  omega
 intro e he
 have sub:goodSets A t k X F⊆legal G F :=
  fun T h=>host.valid rows (mem_filter.mp h).2 T (Subset.refl _)
 have cnt := host.count e ((rows e).mp he) hk.le (by omega)
 have upper := Nat.mul_le_mul (Nat.mul_le_mul_left (2*lossCost k t) (Nat.sub_le k t))
  (le_refl ((n-t).choose (k-t)))
 have add := cnt.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (degree_mono sub e.val)) upper)
 unfold short
 rw [Nat.mul_sub]
 exact Nat.sub_le_iff_le_add'.mpr add
theorem count_identity (hk:t≤k) (e:Face n t):
 B n k t*(n-k).choose t=templates n k t*k.choose (k-t) := by
 have h := flag_count (t := k) (univ:Family n (k+t)) e hk
 simp only [full_degree _ (Nat.le_add_right k t),sum_const,Nat.nsmul_eq_mul,
  Nat.add_sub_cancel_left] at h
 have cnt:((univ:Family n k).filter fun T=>e.val⊆T.val).card=B n k t :=
  full_degree e hk
 rw [cnt,full_degree e (by omega),Nat.add_sub_cancel,L,Nat.add_sub_cancel] at h
 exact h
end
end Designs.Balance
end
end
section
section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section
variable {n k t j D A:ℕ} {G:Family n t} {F:Family n k}
variable {H:Family n (k+t)}
def charge (G:Family n t) (F:Family n k) (H:Family n (k+t)) (e:Face n t):ℝ :=
 (short G F e:ℝ)/degree H e.val
def adjust (G:Family n t) (F:Family n k) (H:Family n (k+t))
    (Y:Face n (k+t)) (T:Face n k):ℝ :=
 ∑e∈G with e.val⊆Y.val,charge G F H e*coeff e Y T
def patch (G:Family n t) (F:Family n k) (H:Family n (k+t)) (T:Face n k):ℝ :=
 ∑Y∈H,adjust G F H Y T
def weight (G:Family n t) (F:Family n k) (H:Family n (k+t)) (T:Face n k):ℝ :=
 ((if T∈legal G F then 1 else 0)+patch G F H T)/B n k t
theorem adjust_off (G:Family n t) (F:Family n k) (H:Family n (k+t))
 (Y:Face n (k+t)) (T:Face n k) (no:¬T.val⊆Y.val):
 adjust G F H Y T=0 := by
 exact sum_eq_zero fun e _=>by rw [zero_off _ _ _ no,mul_zero]
theorem Data.off (ok:Data G F H) (T:Face n k) (no:T∉legal G F):
 weight G F H T=0 := by
 have z:patch G F H T=0 := sum_eq_zero fun Y hy=>
  adjust_off _ _ _ Y T fun sub=>no (ok.localLegal Y hy T sub)
 rw [weight,if_neg no,z,add_zero,zero_div]
theorem Data.pos (ok:Data G F H):0<B n k t∧0<templates n k t := by
 have := ok.big
 exact ⟨Nat.choose_pos (by unfold d;omega),Nat.choose_pos (by omega)⟩
theorem Data.patch_sum (ok:Data G F H) (f:Face n t) (hf:f∈G):
 (∑T:Face n k with f.val⊆T.val,patch G F H T)=short G F f := by
 have part (Y:Face n (k+t)) (_:Y∈H):
  (∑T:Face n k with f.val⊆T.val,adjust G F H Y T)=
    if f.val⊆Y.val then charge G F H f else 0 := by
  unfold adjust
  rw [sum_comm]
  have each (e) (he:e∈G.filter fun e=>e.val⊆Y.val):
   (∑T:Face n k with f.val⊆T.val,charge G F H e*coeff e Y T)=
     if e=f then charge G F H e else 0 := by
   rw [←mul_sum,correct ok.high.le _ _ _ (mem_filter.mp he).2,mul_ite,mul_one,mul_zero]
  rw [sum_congr rfl each,sum_ite_eq']
  simp [hf]
 have dp:0<degree H f.val := by have := ok.many f hf;have := ok.pos.2;omega
 unfold patch
 rw [sum_comm,sum_congr rfl part,←sum_filter,sum_const,nsmul_eq_mul,charge]
 exact mul_div_cancel₀ _ (Nat.cast_pos.mpr dp:(0:ℝ)<degree H f.val).ne'
theorem Data.balanced (ok:Data G F H) (f:Face n t) (hf:f∈G):
 (∑T:Face n k with f.val⊆T.val,weight G F H T)=1 := by
 have le:degree (legal G F) f.val≤B n k t :=
  (degree_mono (subset_univ _) f.val).trans_eq (full_degree f ok.high.le)
 have first:(∑T:Face n k with f.val⊆T.val,if T∈legal G F then (1:ℝ) else 0)=
  degree (legal G F) f.val := by
  rw [←sum_filter,filter_filter,sum_const,nsmul_eq_mul,mul_one]
  have sub:((univ:Family n k).filter fun T=>f.val⊆T.val∧T∈legal G F)=
   (legal G F).filter fun T=>f.val⊆T.val := by ext;simp [and_comm]
  rw [sub]
  rfl
 unfold weight
 simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib]
 rw [first,ok.patch_sum f hf,short,←Nat.cast_add,Nat.add_sub_of_le le,
  mul_inv_cancel₀ (Nat.cast_pos.mpr ok.pos.1:(0:ℝ)<B n k t).ne']
end
end Designs.Balance
end
end
section
section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section
variable {n k t j D A:ℕ} {G:Family n t} {F:Family n k}
variable {H:Family n (k+t)}
def scale (n k t:ℕ):ℝ :=
 (2*(defect k t:ℝ)*B n k t)/((limit k t:ℝ)*templates n k t)
theorem scale_nonneg (n k t:ℕ):0≤ scale n k t := by unfold scale;positivity
theorem Data.charge_le (ok:Data G F H) (e:Face n t) (he:e∈G):
 |charge G F H e| ≤ scale n k t := by
 have a := ok.many e he
 have p := ok.pos.2
 have q := limit_pos k t
 have b:0<(degree H e.val:ℝ) := Nat.cast_pos.mpr (by omega)
 have l:0<(limit k t:ℝ) := Nat.cast_pos.mpr (by omega)
 have m:0<(templates n k t:ℝ) := Nat.cast_pos.mpr p
 rw [charge,abs_of_nonneg (by positivity),scale,div_le_div_iff₀ b (mul_pos l m)]
 have h:short G F e*(limit k t*templates n k t)≤
  2*defect k t*B n k t*degree H e.val := by
  rw [Nat.mul_comm (short G F e),Nat.mul_right_comm]
  exact (Nat.mul_le_mul (ok.gap e he) a).trans_eq (by ring)
 exact_mod_cast h
theorem Data.adjust_le (ok:Data G F H) (Y:Face n (k+t)) (T:Face n k):
 |adjust G F H Y T| ≤(((k+t).choose t:ℕ):ℝ)*(scale n k t*2^t) := by
 have cnt:(G.filter fun e=>e.val⊆Y.val).card≤(k+t).choose t := by
  have h := interval_card (t := t) (⟨∅,rfl⟩:Face n 0) Y.val (Nat.zero_le _)
   (empty_subset _)
  simp only [empty_subset,true_and,Nat.sub_zero,Y.property] at h
  exact (card_le_card (filter_subset_filter _ (subset_univ G))).trans_eq h
 have each (e:Face n t) (he:e∈G.filter fun f=>f.val⊆Y.val):
  |charge G F H e*coeff e Y T| ≤ scale n k t*2^t := by
  rw [abs_mul]
  exact mul_le_mul (ok.charge_le e (mem_filter.mp he).1) (bounded _ _ _) (abs_nonneg _)
   (scale_nonneg _ _ _)
 apply (abs_sum_le_sum_abs _ _).trans
 apply (sum_le_sum each).trans
 rw [sum_const,nsmul_eq_mul]
 exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cnt)
  (mul_nonneg (scale_nonneg _ _ _) (by positivity))
theorem Data.cancel (ok:Data G F H):
 (((n-k).choose t:ℕ):ℝ)*(((k+t).choose t:ℕ):ℝ)*(scale n k t*2^t)≤1/2 := by
 have p:0<(templates n k t:ℝ) := Nat.cast_pos.mpr ok.pos.2
 have q:0<(limit k t:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (limit_pos _ _))
 have a:4*defect k t*price k t≤limit k t := by unfold limit;omega
 have r := ok.big
 obtain ⟨U,u⟩ := exists_subset_card_eq (s := (univ:Finset (Fin n))) (n := t)
  (by rw [card_univ,Fintype.card_fin];omega)
 have identity:(B n k t:ℝ)*(n-k).choose t=
  (templates n k t:ℝ)*k.choose (k-t) := by
  exact_mod_cast count_identity ok.high.le (⟨U,u.2⟩:Face n t)
 have bd:4*(defect k t:ℝ)*price k t≤limit k t := by exact_mod_cast a
 unfold scale
 calc
  _=(2*(defect k t:ℝ)*price k t)/limit k t := by
   unfold price
   push_cast
   field_simp
   linear_combination ((defect k t:ℝ)*((k+t).choose t:ℝ))*identity
  _≤_ := by rw [div_le_div_iff₀ q (by norm_num:(0:ℝ)<2)];linarith only [bd]
theorem Data.patch_le (ok:Data G F H) (T:Face n k): |patch G F H T| ≤1/2 := by
 have eq:patch G F H T=∑Y∈H with T.val⊆Y.val,adjust G F H Y T := by
  symm
  exact sum_subset (filter_subset _ _) fun Y hy no=>
   adjust_off _ _ _ Y T (fun h=>no (mem_filter.mpr ⟨hy,h⟩))
 rw [eq]
 apply (abs_sum_le_sum_abs _ _).trans
 apply (sum_le_sum (fun Y _=>ok.adjust_le Y T)).trans
 rw [sum_const,nsmul_eq_mul,←mul_assoc]
 have le:degree H T.val≤(n-k).choose t := by
  apply (degree_mono (subset_univ _) _).trans
  rw [full_degree T (Nat.le_add_right k t),Nat.add_sub_cancel_left]
 apply le_trans _ ok.cancel
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (Nat.cast_nonneg _))
  (mul_nonneg (scale_nonneg _ _ _) (by positivity))
end
end Designs.Balance
end
end
section
section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section
variable {n k t j D A:ℕ} {G:Family n t} {F:Family n k}
variable {H:Family n (k+t)}
structure Balanced (G:Family n t) (F:Family n k) (w:Face n k→ℝ):Prop where
 support:∀T∉legal G F,w T=0
 bounds:∀T∈legal G F,1/(2*(B n k t:ℝ))≤w T∧w T≤2/B n k t
 sums:∀e∈G,∑T:Face n k with e.val⊆T.val,w T=1
theorem Data.weights (ok:Data G F H):Balanced G F (weight G F H) := by
 refine ⟨ok.off,?_,ok.balanced⟩
 intro T ht
 have b:(0:ℝ)<B n k t := Nat.cast_pos.mpr ok.pos.1
 have bounds := abs_le.mp (ok.patch_le T)
 rw [weight,if_pos ht]
 constructor
 ·rw [←div_div]
  exact div_le_div_of_nonneg_right (by linarith) b.le
 exact div_le_div_of_nonneg_right (by linarith) b.le
theorem tolerance_pos (k t:ℕ):1≤tolerance k t :=
 Nat.pow_pos (lt_of_lt_of_le (by decide) (limit_pos _ _))
theorem fractional (hk:t<k) (hn:2*(k+t)≤n)
 (dense:Residual.Dense (tolerance k t) G) (sparse:tolerance k t*delta t F≤B n k t):
 ∃w,Balanced G F w := by
 obtain ⟨H,ok⟩ := make_data hk hn dense sparse
 exact ⟨_,ok.weights⟩
end
end Designs.Balance
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
abbrev Bits (n t m:ℕ) := Face n t→Fin m→Bool
def atom (t:ℕ) (w:Face n k→ℝ) (T:Face n k) (v:Bool):ℝ :=
 if v then w T/2 else 1/(B n k t:ℝ)-w T/2
def mass (w:Face n k→ℝ) (x:Lists n k t m) (z:Bits n t m):ℝ :=
 ∏e,∏j,atom t w (x e j).val (z e j)
def sample (x:Lists n k t m) (z:Bits n t m) :=
 univ.biUnion fun e=>(univ.filter (fun j=>z e j=true)).image fun j=>(x e j).val
theorem subset_seen (x:Lists n k t m) (z:Bits n t m):sample x z⊆seen x := by
 intro T h
 obtain ⟨e,he,j,hj,rfl⟩ := show ∃e∈univ,∃j,z e j=true∧(x e j).val=T by
  obtain ⟨e,he,h'⟩ := mem_biUnion.mp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h'
  exact ⟨e,he,j,(mem_filter.mp hj).2,rfl⟩
 exact mem_biUnion.mpr ⟨e,he,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
theorem positive (law:Balanced G F w) (T:Face n k) (v:Bool):0≤atom t w T v := by
 by_cases h:T∈legal G F
 ·obtain ⟨a,b⟩ := law.bounds T h
  have p := (show (0:ℝ)≤1/(2*(B n k t:ℝ)) by positivity).trans a
  cases v
  ·simp only [atom,Bool.false_eq_true,ite_false]
   rw [show (2:ℝ)/B n k t=1/B n k t+1/B n k t by
    rw [←add_div,one_add_one_eq_two]] at b
   linarith
  exact div_nonneg p (by norm_num)
 cases v<;>simp [atom,law.support _ h]
theorem mass_nonneg (law:Balanced G F w) (x:Lists n k t m) (z:Bits n t m):
 0≤ mass w x z :=
 prod_nonneg fun _ _=>prod_nonneg fun _ _=>positive law _ _
theorem legal_sample (law:Balanced G F w) {x:Lists n k t m} {z:Bits n t m}
 (pos:0< mass w x z):sample x z⊆legal G F := by
 intro T h
 obtain ⟨e,he,h'⟩ := mem_biUnion.mp h
 obtain ⟨j,hj,rfl⟩ := mem_image.mp h'
 by_contra no
 apply pos.ne'
 unfold mass
 apply prod_eq_zero he
 apply prod_eq_zero (mem_univ j)
 simp [atom,(mem_filter.mp hj).2,law.support _ no]
theorem atom_total (t:ℕ) (w:Face n k→ℝ) (T:Face n k):
 (∑v,atom t w T v)=(B n k t:ℝ)⁻¹ := by
 simp [atom,one_div]
theorem marginal (ht:t≤k) (w:Face n k→ℝ) (x:Lists n k t m):
 ∑z,mass w x z=(Fintype.card (Lists n k t m):ℝ)⁻¹ := by
 have eq (e:Face n t):Fintype.card (Candidate k e)=B n k t :=
  (Fintype.card_congr (Sampling.alphabet ht e)).trans (Fintype.card_fin _)
 unfold mass
 rw [←Fintype.prod_sum (fun e (a:Fin m→Bool)=>∏j,atom t w (x e j).val (a j))]
 have inner (e:Face n t):
  (∑a:Fin m→Bool,∏j,atom t w (x e j).val (a j))=((B n k t:ℝ)⁻¹)^m := by
  rw [←Fintype.prod_sum (fun j v=>atom t w (x e j).val v)]
  simp only [atom_total,prod_const,card_univ,Fintype.card_fin]
 rw [Fintype.card_pi]
 simp only [inner,Fintype.card_fun,eq,Fintype.card_fin,prod_const,card_univ,
  Nat.cast_pow,inv_pow]
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
def avg (w:Face n k→ℝ) (f:Lists n k t m→Bits n t m→ℝ) :=
 ∑x,∑z,mass w x z*f x z
def single (w:Face n k→ℝ) (e:Face n t) (f:Candidate k e→Bool→ℝ) :=
 ∑T,∑v,atom t w T.val v*f T v
theorem single_one (ht:t≤k) (hn:k≤n) (w:Face n k→ℝ) (e:Face n t):
 single w e (fun _ _=>1)=1 := by
 have p:0<B n k t := Nat.choose_pos (by unfold d;omega)
 have eq := (Fintype.card_congr (Sampling.alphabet ht e)).trans (Fintype.card_fin _)
 simp only [single,mul_one,atom_total,sum_const,card_univ,nsmul_eq_mul,eq]
 exact mul_inv_cancel₀ (Nat.cast_pos.mpr p).ne'
theorem single_nonneg (law:Balanced G F w) (e:Face n t)
 (f:Candidate k e→Bool→ℝ) (pos:∀a b,0≤f a b):
 0≤ single w e f :=
 sum_nonneg fun _ _=>sum_nonneg fun _ _=>mul_nonneg (positive law _ _) (pos _ _)
theorem factorization (w:Face n k→ℝ)
 (f:(e:Face n t)→Fin m→Candidate k e→Bool→ℝ):
 avg w (fun x z=>∏e,∏j,f e j (x e j) (z e j))=
  ∏e,∏j,single w e (f e j) := by
 let g := fun (e:Face n t) (j:Fin m) (a:Candidate k e) (b:Bool)=>
  atom t w a.val b*f e j a b
 have row (x:Lists n k t m) (e:Face n t):
  (∑z:Fin m→Bool,∏j,g e j (x e j) (z j))=
    ∏j,∑b,g e j (x e j) b :=
  (Fintype.prod_sum _).symm
 have split (x:Lists n k t m):
  (∑z,mass w x z*(∏e,∏j,f e j (x e j) (z e j)))=
    ∏e,∏j,∑b,g e j (x e j) b := by
  simp only [mass,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun e (a:Fin m→Bool)=>∏j,g e j (x e j) (a j))]
  simp only [row]
 unfold avg
 rw [sum_congr rfl (fun x _=>split x)]
 rw [←Fintype.prod_sum (fun e (a:Fin m→Candidate k e)=>∏j,∑b,g e j (a j) b)]
 exact prod_congr rfl fun e _=>
  (Fintype.prod_sum (fun j (a:Candidate k e)=>∑b,g e j a b)).symm
theorem forget (ht:t≤k) (hn:k≤n) (law:Balanced G F w)
 (goal:Family n k→Prop) (R:ℕ)
 (bad:Lists n k t m→Bits n t m→Prop)
 (done:∀x z,0< mass w x z→¬bad x z→ goal (seen x))
 (err:(R:ℝ)*avg w (fun x z=>if bad x z then 1 else 0)≤1):
 R*(univ.filter fun x:Lists n k t m=>¬goal (seen x)).card≤
  Fintype.card (Lists n k t m) := by
 let S := univ.filter fun x:Lists n k t m=>¬goal (seen x)
 let L := Fintype.card (Lists n k t m)
 have le:(S.card:ℝ)*(L:ℝ)⁻¹ ≤avg w (fun x z=>if bad x z then 1 else 0) := by
  rw [←nsmul_eq_mul,←sum_const]
  apply le_trans (b := ∑x∈S,∑z,mass w x z)
  ·exact le_of_eq (sum_congr rfl fun x _=>(marginal ht w x).symm)
  have point (x) (hx:x∈S):
   (∑z,mass w x z)≤∑z,mass w x z*if bad x z then 1 else 0 := by
   apply sum_le_sum
   intro z _
   split
   ·rw [mul_one]
   rename_i no
   rw [mul_zero]
   exact le_of_not_gt fun p=>(mem_filter.mp hx).2 (done x z p no)
  exact (sum_le_sum point).trans (sum_le_univ_sum_of_nonneg fun x=>
   sum_nonneg fun z _=>mul_nonneg (mass_nonneg law _ _) (by split<;>simp))
 have pos:0<L := by
  apply Fintype.card_pos_iff.mpr
  have p:0<B n k t := Nat.choose_pos (by unfold d;omega)
  exact ⟨fun e _=>(Sampling.alphabet ht e).symm ⟨0,p⟩⟩
 have h := (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg R)).trans err
 rw [←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr pos),one_mul,←Nat.cast_mul] at h
 exact Nat.cast_le.mp h
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
def touches (S:Family n t) (T:Face n k) :=
 (S.filter fun f=>f.val⊆T.val).card
theorem touches_all (T:Face n k):
 touches (univ:Family n t) T=b k t := by
 have eq := interval_card (t := t) (⟨∅,rfl⟩:Face n 0) T.val (Nat.zero_le _) (empty_subset _)
 simpa only [empty_subset,true_and,Nat.sub_zero,T.property,touches,b] using eq
theorem touches_le (S:Family n t) (T:Face n k):touches S T≤b k t :=
 (card_le_card (filter_subset_filter _ (subset_univ S))).trans_eq (touches_all T)
theorem flip (S:Family n t) (w:Face n k→ℝ):
 (∑e∈S,∑T:Face n k with e.val⊆T.val,w T)=
   ∑T,w T*(touches S T:ℝ) := by
 simp only [sum_filter]
 rw [sum_comm]
 apply sum_congr rfl
 intro T _
 rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
 rfl
theorem touched_sum (law:Balanced G F w) {S:Family n t} (sub:S⊆G):
 ∑T,w T*(touches S T:ℝ)=(S.card:ℝ) := by
 rw [←flip,sum_congr rfl (fun e he=>law.sums e (sub he)),sum_const,nsmul_eq_mul,mul_one]
def pointMean (w:Face n k→ℝ) (h:Face n k→ℝ) (e:Face n t) :=
 ∑T:Candidate k e,w T.val/2*h T.val
theorem point_sum (t:ℕ) (w h:Face n k→ℝ):
 (∑e:Face n t,pointMean w h e)=b k t/(2:ℝ)*(∑T,w T*h T) := by
 have atE (e:Face n t) (_:e∈univ):pointMean w h e=
  ∑T:Face n k with e.val⊆T.val,w T/2*h T :=
  (sum_subtype _ (fun _=>by simp) (fun T:Face n k=>w T/2*h T)).symm
 rw [sum_congr rfl atE,flip,mul_sum]
 exact sum_congr rfl fun T _=>by rw [touches_all];ring
theorem mean_touched (law:Balanced G F w) {S:Family n t} (sub:S⊆G):
 (∑e:Face n t,∑_j:Fin m,pointMean w (fun T=>touches S T) e)=
   (m:ℝ)*b k t/2*S.card := by
 simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
 rw [point_sum,touched_sum law sub]
 ring
theorem accepted_sum (e:Face n t) (w h:Face n k→ℝ):
 single w e (fun T v=>if v then h T.val else 0)=pointMean w h e := by
 simp [single,pointMean,atom]
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
theorem chord (a x:ℝ) (p:0≤x) (h:x≤1):
 exp (a*x)≤1+(exp a-1)*x := by
 have s := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ a)
  (sub_nonneg.mpr h) p (sub_add_cancel 1 x)
 simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one,mul_comm x a] at s
 exact s.trans_eq (by ring)
theorem single_moment (ht:t≤k) (hn:k≤n) (law:Balanced G F w)
 (e:Face n t) (a:ℝ) (h:Face n k→ℝ)
 (pos:∀T,0≤h T) (le:∀T,h T≤1):
 single w e (fun T y=>exp (a*if y then h T.val else 0))≤
  exp ((exp a-1)*pointMean w h e) := by
 let g := fun (T:Candidate k e) (y:Bool)=>if y then h T.val else 0
 have z (T:Candidate k e) (y:Bool):exp (a*g T y)≤1+(exp a-1)*g T y :=
  chord _ _ (by unfold g;split;exact pos _;exact le_rfl)
   (by unfold g;split;exact le _;exact zero_le_one)
 have cmp:single w e (fun T y=>exp (a*g T y))≤
  single w e (fun T y=>1+(exp a-1)*g T y) :=
  sum_le_sum fun T _=>sum_le_sum fun y _=>
   mul_le_mul_of_nonneg_left (z T y) (positive law _ _)
 have eq:single w e (fun T y=>1+(exp a-1)*g T y)=
  single w e (fun _ _=>1)+(exp a-1)*single w e g := by
  simp only [single,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>mul_left_comm _ _ _
 apply cmp.trans
 rw [eq,single_one ht hn]
 change 1+_*single w e (fun T y=>if y then h T.val else 0)≤_
 rw [accepted_sum,add_comm]
 exact add_one_le_exp _
def score (h:Face n k→ℝ) (x:Lists n k t m) (z:Bits n t m) :=
 ∑e,∑j,if z e j then h (x e j).val else 0
theorem moment (ht:t≤k) (hn:k≤n) (law:Balanced G F w) (a:ℝ) (h:Face n k→ℝ)
 (pos:∀T,0≤h T) (le:∀T,h T≤1):
 avg w (fun (x:Lists n k t m) z=>exp (a*score h x z))≤
  exp ((exp a-1)*(∑e:Face n t,∑_j:Fin m,pointMean w h e)) := by
 let f (e:Face n t) (_:Fin m) (T:Candidate k e) (v:Bool) := exp (a*if v then h T.val else 0)
 simp only [score,mul_sum,Real.exp_sum]
 rw [factorization w f]
 have safe (e:Face n t) (j:Fin m):0≤ single w e (f e j) :=
  single_nonneg law _ _ fun _ _=>(exp_pos _).le
 apply prod_le_prod (fun e _=>prod_nonneg fun j _=>safe e j)
 exact fun e _=>prod_le_prod (fun j _=>safe e j)
  (fun _ _=>single_moment ht hn law e a h pos le)
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
abbrev Event (n k t m:ℕ) := Lists n k t m→Bits n t m→Prop
def prob (w:Face n k→ℝ) (E:Event n k t m) := avg w (fun x z=>if E x z then 1 else 0)
theorem avg_mono (law:Balanced G F w) {f g:Lists n k t m→Bits n t m→ℝ}
 (le:∀x z,f x z≤g x z):avg w f≤avg w g :=
 sum_le_sum fun x _=>sum_le_sum fun z _=>
  mul_le_mul_of_nonneg_left (le _ _) (mass_nonneg law x z)
theorem union {ι:Type} (law:Balanced G F w) (E:Event n k t m)
 (S:Finset ι) (P:ι→Event n k t m)
 (sub:∀x z,E x z→∃i∈S,P i x z):
 prob w E≤∑i∈S,prob w (P i) := by
 let f := fun x z=>∑i∈S,if P i x z then (1:ℝ) else 0
 have le (x) (z):(if E x z then (1:ℝ) else 0)≤f x z := by
  dsimp only [f]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  by_cases h:E x z
  ·obtain ⟨i,hi,p⟩ := sub x z h
   rw [if_pos h]
   exact_mod_cast (card_pos.mpr (show (S.filter fun i=>P i x z).Nonempty from
    ⟨i,mem_filter.mpr ⟨hi,p⟩⟩):1≤_)
  rw [if_neg h];exact Nat.cast_nonneg _
 apply (avg_mono law le).trans_eq
 simp only [avg,prob,f,mul_sum]
 rw [sum_comm (s := S)]
 exact sum_congr rfl fun x _=>sum_comm
theorem or_bound (law:Balanced G F w) {E P Q:Event n k t m}
 (sub:∀x z,E x z→P x z∨Q x z):prob w E≤prob w P+prob w Q := by
 have z := union law E (univ:Finset Bool) (fun b=>if b then Q else P)
  (fun x z h=>(sub x z h).elim (fun hp=>⟨false,mem_univ _,hp⟩)
    (fun hq=>⟨true,mem_univ _,hq⟩))
 simpa [add_comm] using z
def rate (a:ℝ) := a*exp a-(exp a-1)
theorem rate_pos {a:ℝ} (h:a≠0):0<rate a := by
 have le := mul_lt_mul_of_pos_right (add_one_lt_exp (neg_ne_zero.mpr h)) (exp_pos a)
 rw [←exp_add,neg_add_cancel,exp_zero] at le
 unfold rate;linarith
theorem chernoff (ht:t≤k) (hn:k≤n) (law:Balanced G F w)
 (a:ℝ) (h:Face n k→ℝ) (pos:∀T,0≤h T) (le:∀T,h T≤1)
 (μ:ℝ) (mean:(∑e:Face n t,∑_j:Fin m,pointMean w h e)=μ)
 (E:Event n k t m) (deviation:∀x z,E x z→a*exp a*μ≤a*score h x z):
 prob w E≤exp (-rate a*μ) := by
 have h0 := moment (m := m) ht hn law a h pos le
 rw [mean] at h0
 have step (x) (z):exp (a*exp a*μ)*(if E x z then 1 else 0)≤exp (a*score h x z) := by
  by_cases b:E x z
  ·rw [if_pos b,mul_one];exact exp_le_exp.mpr (deviation _ _ b)
  rw [if_neg b,mul_zero]
  exact (exp_pos _).le
 apply (mul_le_mul_iff_right₀ (exp_pos (a*exp a*μ))).mp
 rw [←exp_add,show a*exp a*μ+ -rate a*μ=(exp a-1)*μ by unfold rate;ring]
 apply le_trans _ h0
 apply le_trans _ (avg_mono law step)
 simp only [prob,avg,mul_sum]
 exact le_of_eq (sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>mul_left_comm _ _ _)
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
def count (x:Lists n k t m) (z:Bits n t m) (f:Face n t) :=
 score (fun T=>if f.val⊆T.val then 1 else 0) x z
def portion (k:ℕ) (S:Family n t) (T:Face n k):ℝ := (touches S T:ℝ)/b k t
theorem portion_bounds (S:Family n t) (T:Face n k):
 0≤portion k S T∧portion k S T≤1 := by
 have bound:(touches S T:ℝ)≤b k t := Nat.cast_le.mpr (touches_le _ _)
 exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
  div_le_one_of_le₀ bound (Nat.cast_nonneg _)⟩
theorem portion_sum (ht:t≤k) (law:Balanced G F w)
 {S:Family n t} (sub:S⊆G):
 (∑e:Face n t,∑_j:Fin m,pointMean w (portion k S) e)=(m:ℝ)/2*S.card := by
 have one (e:Face n t):
  pointMean w (portion k S) e=
   pointMean w (fun T=>touches S T) e*(b k t:ℝ)⁻¹ := by
  simp only [pointMean,portion,div_eq_mul_inv,←mul_assoc,←sum_mul]
 simp only [one,←sum_mul]
 rw [mean_touched law sub]
 have p:0<(b k t:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
 field_simp
theorem sum_counts (x:Lists n k t m) (z:Bits n t m) (S:Family n t):
 score (portion k S) x z=(∑f∈S,count x z f)/b k t := by
 unfold count score
 rw [sum_comm (s := S),div_eq_mul_inv,sum_mul]
 refine sum_congr rfl ?_
 intro e _
 rw [sum_comm,sum_mul]
 refine sum_congr rfl ?_
 intro j _
 cases z e j<;>simp [portion,touches,div_eq_mul_inv]
def deviant (a:ℝ) (x:Lists n k t m) (z:Bits n t m) (f:Face n t) :=
 a*exp a*((m:ℝ)*b k t/2)≤a*count x z f
theorem all_deviate (ht:t≤k) (hn:k≤n) (law:Balanced G F w)
 {S:Family n t} (sub:S⊆G) (m:ℕ) (a:ℝ):
 prob w (fun (x:Lists n k t m) z=>∀f∈S,deviant a x z f)≤
  exp (-rate a*(m/2*(S.card:ℝ))) := by
 apply chernoff ht hn law a (portion k S) (fun T=>(portion_bounds _ T).1)
  (fun T=>(portion_bounds _ T).2) _ (portion_sum ht law sub)
 intro x z high
 have sum := sum_le_sum (fun f hf=>show a*exp a*((m:ℝ)*b k t/2)≤a*count x z f
  from high f hf)
 rw [sum_const,nsmul_eq_mul,←mul_sum] at sum
 rw [sum_counts,←mul_div_assoc,le_div_iff₀
  (Nat.cast_pos.mpr (Nat.choose_pos ht):0<(b k t:ℝ))]
 apply le_trans _ sum
 exact le_of_eq (by ring)
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {a:ℝ} {L:ℕ}
def marked (G:Family n t) (a:ℝ) (x:Lists n k t m) (z:Bits n t m) :=
 G.filter fun e=>deviant a x z e
def atypical (G:Family n t) (a:ℝ) (x:Lists n k t m) (z:Bits n t m) :=
 marked G a x z∪marked G (-a) x z
theorem typical {x:Lists n k t m} {z:Bits n t m} {e:Face n t}
 (p:0<a) (he:e∈G) (h:e∉atypical G a x z):
 exp (-a)*((m:ℝ)*b k t/2)<count x z e∧count x z e<exp a*((m:ℝ)*b k t/2) := by
 have n1:¬deviant a x z e := fun d=>h (mem_union_left _ (mem_filter.mpr ⟨he,d⟩))
 have n2:¬deviant (-a) x z e := fun d=>h (mem_union_right _ (mem_filter.mpr ⟨he,d⟩))
 unfold deviant at n1 n2
 rw [mul_assoc] at n1 n2
 exact ⟨lt_of_not_ge (fun hle=>n2 (mul_le_mul_of_nonpos_left hle (by linarith))),
  (mul_lt_mul_iff_right₀ p).mp (lt_of_not_ge n1)⟩
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
theorem test_single (ht:t≤k) (hn:k≤n) (e:Face n t) (w h:Face n k→ℝ):
 single w e (fun T y=>exp (if y then h T.val else 0))≤
  exp (pointMean w (fun T=>exp (h T)-1) e) := by
 have eq (T:Candidate k e) (y:Bool):
  exp (if y then h T.val else 0)=1+(if y then exp (h T.val)-1 else 0) := by
  cases y<;>simp
 simp only [eq,single,mul_add,sum_add_distrib]
 change single w e (fun _ _=>1)+
  single w e (fun T y=>if y then exp (h T.val)-1 else 0)≤_
 rw [single_one ht hn,accepted_sum e w (fun T=>exp (h T)-1),add_comm]
 exact add_one_le_exp _
def budget (t m:ℕ) (w h:Face n k→ℝ):ℝ :=
 (m:ℝ)*b k t/2*∑T,w T*h T
theorem budget_eq (t m:ℕ) (w h:Face n k→ℝ):
 (∑e:Face n t,∑_j:Fin m,pointMean w h e)=budget t m w h := by
 simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
 rw [point_sum,budget];ring
theorem test_moment (ht:t≤k) (hn:k≤n) (law:Balanced G F w) (h:Face n k→ℝ):
 avg w (fun (x:Lists n k t m) z=>exp (score h x z))≤
  exp (budget t m w (fun T=>exp (h T)-1)) := by
 let f (e:Face n t) (_:Fin m) (T:Candidate k e) (v:Bool) := exp (if v then h T.val else 0)
 rw [←budget_eq]
 simp only [score,Real.exp_sum]
 rw [factorization w f]
 have safe (e:Face n t) (j:Fin m):0≤ single w e (f e j) :=
  single_nonneg law _ _ fun _ _=>(exp_pos _).le
 apply prod_le_prod (fun e _=>prod_nonneg fun j _=>safe e j)
 exact fun e _=>prod_le_prod (fun j _=>safe e j)
  (fun _ _=>test_single ht hn e w h)
theorem exponential_test (ht:t≤k) (hn:k≤n) (law:Balanced G F w) (h:Face n k→ℝ)
 (r:ℝ) (E:Event n k t m) (high:∀x z,E x z→ r≤ score h x z):
 prob w E≤exp (budget t m w (fun T=>exp (h T)-1)-r) := by
 have step (x) (z):exp r*(if E x z then 1 else 0)≤exp (score h x z) := by
  by_cases b:E x z
  ·rw [if_pos b,mul_one];exact exp_le_exp.mpr (high _ _ b)
  rw [if_neg b,mul_zero]
  exact (exp_pos _).le
 apply (mul_le_mul_iff_right₀ (exp_pos r)).mp
 rw [←exp_add,add_sub_cancel]
 apply le_trans _ (test_moment ht hn law h)
 apply le_trans _ (avg_mono law step)
 simp only [prob,avg,mul_sum]
 exact le_of_eq (sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>mul_left_comm _ _ _)
theorem wt_nonneg (law:Balanced G F w) (T:Face n k):0≤w T := by
 have z := positive law T true
 simp only [atom,ite_true] at z
 linarith
theorem wt_le (law:Balanced G F w) (T:Face n k):w T≤2/B n k t := by
 by_cases h:T∈legal G F
 ·exact (law.bounds T h).2
 rw [law.support _ h]
 positivity
theorem budget_mono (law:Balanced G F w) (m:ℕ) {f g:Face n k→ℝ}
 (le:∀T,f T≤g T):budget t m w f≤budget t m w g :=
 mul_le_mul_of_nonneg_left (sum_le_sum fun T _=>
  mul_le_mul_of_nonneg_left (le T) (wt_nonneg law T)) (by positivity)
theorem budget_linear (t m:ℕ) (w f g:Face n k→ℝ) (a c:ℝ):
 budget t m w (fun T=>a*f T+c*g T)=
  a*budget t m w f+c*budget t m w g := by
 simp only [budget,mul_add,sum_add_distrib,mul_sum]
 congr 1<;>exact sum_congr rfl fun _ _=>by ring
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
def hit (R:Family n k) (T:Face n k):ℝ := if T∈R then 1 else 0
theorem hit_budget (law:Balanced G F w) (m:ℕ) (R:Family n k):
 budget t m w (hit R)≤ m*(b k t:ℝ)/B n k t*R.card := by
 have eq:(∑T,w T*hit R T)=∑T∈R,w T := by
  simp [hit]
 unfold budget
 rw [eq]
 apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun T (_:T∈R)=>
  wt_le law T) (by positivity))
 rw [sum_const,nsmul_eq_mul]
 exact le_of_eq (by ring)
theorem score_sum {ι:Type} (S:Finset ι) (h:ι→Face n k→ℝ)
 (x:Lists n k t m) (z:Bits n t m):
 score (fun T=>∑i∈S,h i T) x z=∑i∈S,score (h i) x z := by
 unfold score
 rw [sum_comm (s := S)]
 refine sum_congr rfl fun e _=>?_
 rw [sum_comm (s := S)]
 refine sum_congr rfl fun j _=>?_
 cases z e j<;>simp
theorem hit_score {R:Family n k} {x:Lists n k t m} {z:Bits n t m}
 (sub:R⊆sample x z):(R.card:ℝ)≤ score (hit R) x z := by
 have eq:hit R=fun T=>∑A∈R,hit {A} T := by
  funext T
  simp [hit]
 rw [eq,score_sum]
 have single (A:Face n k) (ha:A∈R):1≤ score (hit {A}) x z := by
  obtain ⟨e,he,h⟩ := mem_biUnion.mp (sub ha)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have ok := (mem_filter.mp hj).2
  unfold score
  apply le_trans _ (single_le_sum (fun i _=>sum_nonneg
   fun r _=>by simp only [hit];split_ifs<;>norm_num) he)
  apply le_trans _ (single_le_sum (fun r _=>by simp only [hit];split_ifs<;>norm_num)
   (mem_univ j))
  simp [ok,hit]
 simpa using sum_le_sum single
theorem combo (f g:Face n k→ℝ) (a c:ℝ) (x:Lists n k t m) (z:Bits n t m):
 score (fun T=>a*f T+c*g T) x z=a*score f x z+c*score g x z := by
 simp only [score,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun e _=>sum_congr rfl fun j _=>?_
 cases z e j<;>simp
theorem hit_chord {c:ℝ} (p:0≤c) (a:ℝ) (S:Family n t)
 (R:Family n k) (T:Face n k):
 exp (a*portion k S T+log (1+c)*hit R T)-1≤
  (exp a-1)*portion k S T+(exp |a| *c)*hit R T := by
 obtain ⟨z,h⟩ := portion_bounds S T
 have ch := chord a _ z h
 have norm:exp (a*portion k S T)≤exp |a| := exp_le_exp.mpr
  ((mul_le_mul_of_nonneg_right (le_abs_self a) z).trans
    (mul_le_of_le_one_right (abs_nonneg a) h))
 unfold hit
 split
 ·rw [mul_one,mul_one,exp_add,exp_log (by positivity)]
  linarith only [ch,mul_le_mul_of_nonneg_right norm p]
 rw [mul_zero,mul_zero,add_zero,add_zero]
 linarith only [ch]
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {S:Family n t} {x:Lists n k t m} {z:Bits n t m}
theorem push_cost (ht:t≤k) (hn:k≤n) (mp:0< m) (law:Balanced G F w)
 (R:Family n k) (sub:S⊆G) (a:ℝ):
 budget t m w (fun T=>
  exp (a*portion k S T+log (1+(B n k t:ℝ)/m)*hit R T)-1)≤
  (exp a-1)*(m/2*(S.card:ℝ))+exp |a| *b k t*R.card := by
 have pos:(0:ℝ)<B n k t := Nat.cast_pos.mpr (Nat.choose_pos (by unfold d;omega))
 have nz:0<(m:ℝ) := Nat.cast_pos.mpr mp
 apply (budget_mono law m (hit_chord (div_nonneg pos.le nz.le) a S R)).trans
 rw [budget_linear,←budget_eq t m w (portion k S),portion_sum ht law sub]
 apply add_le_add le_rfl
 apply (mul_le_mul_of_nonneg_left (hit_budget law m R) (by positivity)).trans_eq
 field_simp
theorem marked_score (ht:t≤k) {a:ℝ} (high:S⊆marked G a x z):
 a*exp a*(m/2*(S.card:ℝ))≤a*score (portion k S) x z := by
 have sum := sum_le_sum (fun f hf=>show a*exp a*((m:ℝ)*b k t/2)≤a*count x z f
  from (mem_filter.mp (high hf)).2)
 rw [sum_const,nsmul_eq_mul,←mul_sum] at sum
 rw [sum_counts,←mul_div_assoc,le_div_iff₀
  (Nat.cast_pos.mpr (Nat.choose_pos ht):0<(b k t:ℝ))]
 apply le_trans _ sum
 exact le_of_eq (by ring)
theorem joint_tail (ht:t≤k) (hn:k≤n) (mp:0< m) (law:Balanced G F w)
 (R:Family n k) (sub:S⊆G) (a:ℝ):
 prob w (fun (x:Lists n k t m) z=>R⊆sample x z∧S⊆marked G a x z)≤
  exp ((exp |a| *b k t+log m-log (B n k t))*R.card -
   rate a*(m/2*(S.card:ℝ))) := by
 let c := (B n k t:ℝ)/m
 have pos:(0:ℝ)<B n k t := Nat.cast_pos.mpr (Nat.choose_pos (by unfold d;omega))
 have nz:0<(m:ℝ) := Nat.cast_pos.mpr mp
 have pc:0<c := div_pos pos nz
 have lc:0≤log (1+c) := log_nonneg (by linarith)
 let h := fun T=>a*portion k S T+log (1+c)*hit R T
 let r:ℝ := a*exp a*(m/2*(S.card:ℝ))+log (1+c)*R.card
 apply le_trans (exponential_test ht hn law h r _ ?_)
 ·apply exp_le_exp.mpr
  have cmp:log (B n k t)-log m≤log (1+c) := by
   rw [←log_div pos.ne' nz.ne']
   exact log_le_log pc (by linarith)
  have pay := mul_le_mul_of_nonneg_right cmp (Nat.cast_nonneg (α := ℝ) R.card)
  apply (sub_le_sub_right (push_cost ht hn mp law R sub a) r).trans
  unfold rate r c
  unfold c at pay
  linarith only [pay]
 intro x z h0
 unfold h
 rw [combo]
 exact add_le_add (marked_score ht h0.2) (mul_le_mul_of_nonneg_left (hit_score h0.1) lc)
end
end Designs.Thin
end
end
section
section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section
variable {n k t h C:ℕ} {e f r:Face n t} {E:Family n t}
 {G X:Family n k} {R:Face n t→Family n k}
def star (X:Family n k) (e:Face n t) := X.filter fun T=>e.val⊆T.val
theorem rows_bound (G:Family n k):(covered t G).card≤G.card*b k t := by
 let z:Face n 0 := ⟨∅,rfl⟩
 simpa [z,degree,L,b] using covered_degree_le (t := t) G z (Nat.zero_le _)
end
end Designs.Draw
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {s:ℕ} {X:Family n k} {E:Family n t} {e:Face n t}
def adjacent (E:Family n t) (X:Family n k) (e:Face n t) :=
 E∩covered t (Draw.star X e)
theorem cover_mem:e∈covered t X↔∃T∈X,e.val⊆T.val := by
 rw [covered,mem_filter,and_iff_right (mem_univ _),degree,card_pos]
 exact ⟨fun ⟨T,h⟩=>⟨T,(mem_filter.mp h).1,(mem_filter.mp h).2⟩,
  fun ⟨T,h,u⟩=>⟨T,mem_filter.mpr ⟨h,u⟩⟩⟩
theorem cover_le {Y:Family n k} (h:X⊆Y):covered t X⊆covered t Y := by
 intro f hf
 obtain ⟨T,hT,hf⟩ := cover_mem.mp hf
 exact cover_mem.mpr ⟨T,h hT,hf⟩
theorem small_witness (wide:s*b k t<(E∩covered t X).card):
 ∃R⊆X,R.card=s∧∃S⊆covered t R,S.card=s∧S⊆E := by
 induction s with
 | zero=>exact ⟨∅,empty_subset _,rfl,∅,empty_subset _,rfl,empty_subset _⟩
 | succ s ih=>
   rw [Nat.succ_mul] at wide
   obtain ⟨R,hR,hr,S,hS,hs,sub⟩ := ih (by omega)
   have cmp:(covered t R).card≤ s*b k t := hr▸Draw.rows_bound R
   have no:¬E∩covered t X⊆covered t R :=
    fun bad=>by have := card_le_card bad;omega
   obtain ⟨f,hf,out⟩ := not_subset.mp no
   obtain ⟨fe,inX⟩ := mem_inter.mp hf
   obtain ⟨T,hT,hfT⟩ := cover_mem.mp inX
   have fresh:T∉R := fun h=>out (cover_mem.mpr ⟨T,h,hfT⟩)
   exact ⟨insert T R,insert_subset hT hR,by rw [card_insert_of_notMem fresh,hr],
    insert f S,insert_subset (cover_mem.mpr ⟨T,mem_insert_self _ _,hfT⟩)
     (hS.trans (cover_le (subset_insert _ _))),
    by rw [card_insert_of_notMem (fun h=>out (hS h)),hs],insert_subset fe sub⟩
def rootTests (k s:ℕ) (e:Face n t):Finset (Family n k) :=
 (Draw.star univ e).powersetCard s
def rowTests (s:ℕ) (G:Family n t) (R:Family n k) :=
 (covered t R∩G).powersetCard s
theorem root_card (ht:t≤k) (s:ℕ) (e:Face n t):
 (rootTests k s e).card≤(B n k t)^s := by
 rw [rootTests,card_powersetCard,show (Draw.star (univ:Family n k) e).card=B n k t
  from full_degree _ ht]
 exact Nat.choose_le_pow _ _
theorem row_card {R:Family n k} (hR:R∈rootTests k s e) (G:Family n t):
 (rowTests s G R).card≤2^(s*b k t) := by
 have he := (mem_powersetCard.mp hR).2
 have le:rowTests s G R⊆(covered t R).powerset :=
  fun S h=>mem_powerset.mpr ((mem_powersetCard.mp h).1.trans inter_subset_left)
 apply (card_le_card le).trans
 rw [card_powerset]
 exact Nat.pow_le_pow_right (by decide) ((Draw.rows_bound R).trans_eq (by rw [he]))
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
theorem union_card {ι:Type} (law:Balanced G F w) (E:Event n k t m)
 (S:Finset ι) (P:ι→Event n k t m)
 (sub:∀x z,E x z→∃i∈S,P i x z)
 {C p:ℝ} (size:(S.card:ℝ)≤C) (pos:0≤p)
 (tail:∀i∈S,prob w (P i)≤p):prob w E≤C*p := by
 apply (union law E S P sub).trans
 apply (sum_le_sum tail).trans
 rw [sum_const,nsmul_eq_mul]
 exact mul_le_mul_of_nonneg_right size pos
theorem power_pay (l:ℕ):((2^l:ℕ):ℝ)≤exp l := by
 have le:(2:ℝ)≤exp 1 := by linarith [Real.add_one_le_exp 1]
 have eq := exp_nat_mul 1 l
 rw [mul_one] at eq
 rw [eq,Nat.cast_pow,Nat.cast_ofNat]
 exact pow_le_pow_left₀ (by norm_num) le _
theorem power_exact {l:ℕ} (s:ℕ) (p:0<l):((l^s:ℕ):ℝ)=exp (s*log l) := by
 rw [exp_nat_mul,exp_log (Nat.cast_pos.mpr p),Nat.cast_pow]
def cost (k t m:ℕ) (a:ℝ) := (exp |a| +1)*b k t+log m-rate a*m/2
theorem root_tail (ht:t≤k) (hn:k≤n) (mp:0< m) (law:Balanced G F w)
 (s:ℕ) (a:ℝ) (e:Face n t):
 prob w (fun (x:Lists n k t m) z=>
  s*b k t<(adjacent (marked G a x z) (sample x z) e).card)≤
  exp (cost k t m a*s) := by
 let event := fun (R:Family n k) (S:Family n t) (x:Lists n k t m) z=>
  R⊆sample x z∧S⊆marked G a x z
 let P := fun R x z=>∃S∈rowTests s G R,event R S x z
 let r := (exp |a| *b k t+log m-log (B n k t))*s-rate a*(m/2*(s:ℝ))
 let p := exp ((s*b k t:ℕ):ℝ)*exp r
 have inner (R:Family n k) (hR:R∈rootTests k s e):prob w (P R)≤p := by
  apply union_card law _ _ (event R) (fun _ _ h=>h)
   ((Nat.cast_le.mpr (row_card hR G)).trans (power_pay _)) (exp_pos r).le
  intro S hS
  obtain ⟨inc,card⟩ := mem_powersetCard.mp hS
  have tail := joint_tail ht hn mp law R (inc.trans inter_subset_right) a
  rw [(mem_powersetCard.mp hR).2,card] at tail
  exact tail
 have bpos:0<B n k t := Nat.choose_pos (by unfold d;omega)
 apply le_trans (union_card law _ _ P ?_
  ((Nat.cast_le.mpr (root_card ht s e)).trans_eq (power_exact s bpos))
  (show 0≤p from mul_nonneg (exp_pos _).le (exp_pos _).le) inner)
 ·unfold cost p r
  rw [←exp_add,←exp_add,Nat.cast_mul]
  exact le_of_eq (congrArg exp (by ring))
 intro x z wide
 obtain ⟨R,hr,sz,S,hs,card,sub⟩ := small_witness wide
 have inc:R⊆sample x z := hr.trans (filter_subset _ _)
 exact ⟨R,mem_powersetCard.mpr ⟨hr.trans (filter_subset_filter _ (subset_univ _)),sz⟩,
  S,mem_powersetCard.mpr ⟨subset_inter hs (sub.trans (filter_subset _ _)),card⟩,inc,sub⟩
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {κ M s:ℕ} {a:ℝ}
def error (n M:ℕ) := exp (-(M:ℝ)*log n)
theorem error_pay (pn:0<n) (M:ℕ):((n^M:ℕ):ℝ)*error n M=1 := by
 rw [power_exact _ pn,error,←exp_add,neg_mul,add_neg_cancel,exp_zero]
theorem loose_union (hn:2≤n) (law:Balanced G F w) {E P Q:Event n k t m}
 (sub:∀x z,E x z→P x z∨Q x z)
 (p:prob w P≤error n (M+1)) (q:prob w Q≤error n (M+1)):
 prob w E≤error n M := by
 apply (or_bound law sub).trans
 apply (add_le_add p q).trans
 rw [←two_mul]
 apply le_trans (mul_le_mul_of_nonneg_right
  (show (2:ℝ)≤n by exact_mod_cast hn) (exp_pos _).le)
 have pn:0<n := by omega
 change (n:ℝ)*error n (M+1)≤_
 rw [error,error,Nat.cast_add,Nat.cast_one,
  show (-((M:ℝ)+1)*log n)= -log n+(-(M:ℝ)*log n) by ring,
  exp_add,exp_neg,exp_log (Nat.cast_pos.mpr pn),←mul_assoc,
  mul_inv_cancel₀ (Nat.cast_pos.mpr pn).ne',one_mul]
theorem rows_union (pn:0<n) (law:Balanced G F w) (E:Event n k t m)
 (P:Face n t→Event n k t m) (sub:∀x z,E x z→∃e,P e x z)
 (rare:∀e,prob w (P e)≤error n (M+t)):prob w E≤error n M := by
 have size:((univ:Family n t).card:ℝ)≤exp (t*log n) := by
  rw [card_univ,face_count,←power_exact _ pn,Nat.cast_le]
  exact Nat.choose_le_pow _ _
 apply (union_card law E _ P (fun x z h=>by simpa only [mem_univ,true_and] using sub x z h)
  size (show 0≤error n (M+t) from (exp_pos _).le) (fun e _=>rare e)).trans_eq
 rw [error,error,←exp_add,Nat.cast_add]
 congr 1;ring
theorem log_input (pn:0<n) (sz:n≤2^(κ*m)):
 log n≤(κ:ℝ)*m := by
 apply (log_le_iff_le_exp (Nat.cast_pos.mpr pn)).mpr
 rw [←Nat.cast_mul]
 exact (Nat.cast_le.mpr sz).trans (power_pay _)
theorem choose_cost (k t κ M:ℕ) (nz:a≠0):
 ∃s m₀:ℕ,∀m≥m₀,∀n:ℕ,0<n→n≤2^(κ*m)→
  exp (cost k t m a*s)≤error n M := by
 let c := rate a/6
 have pc:0<c := div_pos (rate_pos nz) (by norm_num)
 obtain ⟨s,hs⟩ := exists_nat_gt ((M:ℝ)*κ/c)
 obtain ⟨m₀,hm⟩ := exists_nat_gt (((exp |a| +1)*b k t-log c+1)/c)
 refine ⟨s,m₀+1,fun m big n pn sz=>exp_le_exp.mpr ?_⟩
 have hm' := (div_lt_iff₀ pc).mp (hm.trans_le (Nat.cast_le.mpr (show m₀≤ m by omega)))
 have mp:0< m := by omega
 have logb := log_le_sub_one_of_pos (mul_pos pc (Nat.cast_pos.mpr mp))
 rw [log_mul pc.ne' (Nat.cast_pos.mpr mp).ne'] at logb
 have low:cost k t m a≤ -c*m := by
  unfold cost
  have eq:rate a=6*c := by unfold c;ring
  rw [eq]
  linarith only [hm',logb]
 apply (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg s)).trans
 have high := mul_le_mul_of_nonneg_right ((div_lt_iff₀ pc).mp hs).le (Nat.cast_nonneg (α := ℝ) m)
 linarith only [high,mul_le_mul_of_nonneg_left (log_input pn sz) (Nat.cast_nonneg (α := ℝ) M)]
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {κ M s:ℕ} {a:ℝ}
def close (C:ℕ) (E:Family n t) (x:Lists n k t m) (z:Bits n t m) :=
 ∀e,(adjacent E (sample x z) e).card≤C
theorem local_close (ht:t≤k) (hn:k≤n) (mp:0< m) (pn:0<n)
 (law:Balanced G F w) (cheap:exp (cost k t m a*s)≤error n (M+t)):
 prob w (fun (x:Lists n k t m) z=>¬close (s*b k t) (marked G a x z) x z)≤
  error n M := by
 apply rows_union pn law _ (fun e x z=>s*b k t<(adjacent (marked G a x z) (sample x z) e).card)
 ·intro x z bad
  unfold close at bad
  push Not at bad
  exact bad
 exact fun e=>(root_tail ht hn mp law s a e).trans cheap
theorem both_signs {x:Lists n k t m} {z:Bits n t m} {C C':ℕ}
 (u:close C (marked G a x z) x z) (l:close C' (marked G (-a) x z) x z):
 close (C+C') (atypical G a x z) x z := by
 intro e
 unfold adjacent atypical
 rw [union_inter_distrib_right]
 exact (card_union_le _ _).trans (Nat.add_le_add (u e) (l e))
theorem neighbor_bound (k t κ M:ℕ) (nz:a≠0):
 ∃C m₀:ℕ,∀m≥m₀,∀n:ℕ,2≤n→t≤k→k≤n→n≤2^(κ*m)→
 ∀{G:Family n t} {F:Family n k} {w:Face n k→ℝ},Balanced G F w→
 prob w (fun (x:Lists n k t m) z=>¬close C (atypical G a x z) x z)≤error n M := by
 obtain ⟨s,u,up⟩ := choose_cost k t κ (M+1+t) nz
 obtain ⟨r,v,down⟩ := choose_cost k t κ (M+1+t) (neg_ne_zero.mpr nz)
 refine ⟨s*b k t+r*b k t,u+v+1,?_⟩
 intro m hm n big ht hn sz G F w law
 apply loose_union big law _
  (local_close ht hn (by omega) (by omega) law (up m (by omega) n (by omega) sz))
  (local_close ht hn (by omega) (by omega) law (down m (by omega) n (by omega) sz))
 exact fun x z bad=>or_iff_not_imp_left.mpr fun h l=>bad (both_signs (not_not.mp h) l)
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {κ M s:ℕ} {a:ℝ}
variable {L:ℕ} {c:ℝ}
theorem exp_subsets (R:Family n t) (u:ℝ):
 ∑S∈R.powerset,exp (u*S.card)≤exp (R.card*exp u) := by
 have one (S:Family n t):
  exp (u*S.card)=∏_∈S,exp u := by rw [prod_const,mul_comm,exp_nat_mul]
 simp only [one]
 rw [←prod_one_add,prod_const,exp_nat_mul]
 apply pow_le_pow_left₀ (by positivity)
 rw [add_comm]
 exact add_one_le_exp _
theorem star_local (ht:t≤k) (hn:k≤n) (law:Balanced G F w)
 (R:Family n t) (cnt:R.card≤n) (pc:0<c)
 (cost:8*c*(L:ℝ)≤rate a) (large:exp (-rate a/4*m)≤c):
 prob w (fun (x:Lists n k t m) z=>
  n<L*m*(marked G a x z∩R).card)≤exp (-c*n) := by
 let T := (R.powerset).filter fun S=>S⊆G∧n<L*m*S.card
 let P := fun (S:Family n t) (x:Lists n k t m) z=>∀f∈S,deviant a x z f
 have tail (S:Family n t) (hs:S∈T):
  prob w (P S)≤exp (-2*c*n)*exp ((-rate a/4*m)*S.card) := by
  obtain ⟨_,sub,sz⟩ := mem_filter.mp hs
  have h:(n:ℝ)≤L*(m:ℝ)*S.card := by exact_mod_cast sz.le
  apply (all_deviate ht hn law sub m a).trans
  rw [←exp_add]
  apply exp_le_exp.mpr
  have pay := mul_le_mul_of_nonneg_right cost
   (show (0:ℝ)≤(m:ℝ)*S.card from by positivity)
  linarith only [pay,mul_le_mul_of_nonneg_left h pc.le]
 apply (union law _ T P ?_).trans
 ·apply (sum_le_sum tail).trans
  rw [←mul_sum]
  have cut := (sum_le_sum_of_subset_of_nonneg (filter_subset
   (fun S=>S⊆G∧n<L*m*S.card) R.powerset)
   (fun S _ _=>(exp_pos ((-rate a/4*m)*S.card)).le)).trans
   (exp_subsets R (-rate a/4*m))
  apply (mul_le_mul_of_nonneg_left cut (exp_pos _).le).trans
  rw [←exp_add]
  apply exp_le_exp.mpr
  have h := mul_le_mul (Nat.cast_le.mpr cnt) large (exp_pos _).le
   (Nat.cast_nonneg n)
  linarith only [h]
 intro x z wide
 exact ⟨marked G a x z∩R,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
  inter_subset_left.trans (filter_subset _ _),wide⟩,
  fun f hf=>(mem_filter.mp (mem_inter.mp hf).1).2⟩
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {κ M s:ℕ} {a:ℝ}
open Filter Topology
theorem cheap_exp {c:ℝ} (pc:0<c) (M:ℕ):
 ∃n₀:ℕ,∀n≥n₀,exp (-c*(n:ℕ))≤error n M := by
 have l:Tendsto (fun x:ℝ=>log x/x) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
 have p := (l.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (M:ℝ)
 rw [mul_zero] at p
 apply eventually_atTop.mp
 filter_upwards [p.eventually (gt_mem_nhds pc),eventually_gt_atTop 0] with n h hn
 change (M:ℝ)*(log n/n)<c at h
 rw [←mul_div_assoc,div_lt_iff₀ (Nat.cast_pos.mpr hn)] at h
 exact exp_le_exp.mpr (by linarith)
theorem star_all (ht:t≤k) (tp:1≤t) (hn:k≤n) (law:Balanced G F w)
 {L:ℕ} {c:ℝ} (pc:0<c)
 (cost:8*c*(L:ℝ)≤rate a) (large:exp (-rate a/4*m)≤c)
 (cheap:exp (-c*n)≤error n (M+(t-1))):
 prob w (fun (x:Lists n k t m) z=>¬L*m*delta (t-1) (marked G a x z)≤n)≤
  error n M := by
 let P := fun (e:Face n (t-1)) (x:Lists n k t m) z=>
  n<L*m*(marked G a x z∩Extension.star t e).card
 have rare (e:Face n (t-1)) (_:e∈univ):prob w (P e)≤error n (M+(t-1)) := by
  have cnt:(Extension.star t e).card≤n := by
   change degree (univ:Family n t) e.val≤_
   rw [full_degree e (Nat.sub_le _ _),show t-(t-1)=1 by omega,Nat.choose_one_right]
   exact Nat.sub_le _ _
  exact (star_local ht hn law _ cnt pc cost large).trans cheap
 have size:((univ:Family n (t-1)).card:ℝ)≤exp (((t-1:ℕ):ℝ)*log n) := by
  rw [card_univ,face_count,←power_exact _ (show 0<n by omega),Nat.cast_le]
  exact Nat.choose_le_pow _ _
 apply (union_card law _ _ P ?_ size (show 0≤error n (M+(t-1)) from (exp_pos _).le) rare).trans_eq
 ·rw [error,error,←exp_add,Nat.cast_add]
  congr 1;ring
 intro x z bad
 obtain ⟨S,hS,inc⟩ := Extension.witness _ bad
 obtain ⟨e,he,hh⟩ := mem_biUnion.mp hS
 obtain ⟨hs,wide⟩ := mem_filter.mp hh
 exact ⟨e,he,wide.trans_le (Nat.mul_le_mul_left _
  (card_le_card (subset_inter inc (mem_powerset.mp hs))))⟩
theorem choose_star (M t:ℕ) {L:ℕ} (lp:0<L) (nz:a≠0):
 ∃m₀ n₀:ℕ,∀m≥m₀,∀n≥n₀,∀k:ℕ,t≤k→1≤t→k≤n→
 ∀{G:Family n t} {F:Family n k} {w:Face n k→ℝ},Balanced G F w→
 prob w (fun (x:Lists n k t m) z=>¬L*m*delta (t-1) (marked G a x z)≤n)≤
  error n M := by
 let c := rate a/(8*(L:ℝ))
 have rp := rate_pos nz
 have pc:0<c := by unfold c;positivity
 have eq:8*c*L=rate a := by unfold c;field_simp
 obtain ⟨m₀,h⟩ := exists_nat_gt ((-4*log c)/rate a)
 obtain ⟨n₀,cheap⟩ := cheap_exp pc (M+(t-1))
 refine ⟨m₀,n₀,?_⟩
 intro m hm n hn k ht tp big G F w law
 apply star_all ht tp big law pc eq.le _ (cheap n hn)
 apply (le_log_iff_exp_le pc).mp
 have z := (div_lt_iff₀ rp).mp (h.trans_le (Nat.cast_le.mpr hm))
 linarith
end
end Designs.Thin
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
end
end Designs
end
end
section
section
namespace Designs
open Finset
noncomputable section
variable {n k t v:ℕ} {p δ:ℝ} {A:Family n k} {s:Family n t}
def overlap (A:Family n k) (e f:Face n t) :=
 (A.filter fun T=>e.val⊆T.val∧f.val⊆T.val).card
end
end Designs
end
end
section
section
namespace Designs
open Finset Real Filter Topology
noncomputable section
variable {n k t h v:ℕ} {p M:ℝ}
theorem overlap_bound (A:Family n k) {e f:Face n t} (hne:e≠f)
 (hk:t<k) (hn:k≤n):
 (n-t)*overlap A e f≤B n k t*d k t := by
 have ns:¬f.val⊆e.val := fun h=>hne (Subtype.ext (eq_of_subset_of_card_le
  h (by rw [e.property,f.property])).symm)
 obtain ⟨x,hx,hxe⟩ := not_subset.mp ns
 let U:Face n (t+1) := ⟨insert x e.val,by rw [card_insert_of_notMem hxe,e.property]⟩
 have sub:overlap A e f≤degree (univ:Family n k) U.val := by
  apply card_le_card
  intro T hT
  obtain ⟨_,he,hf⟩ := mem_filter.mp hT
  exact mem_filter.mpr ⟨mem_univ _,insert_subset (hf hx) he⟩
 rw [full_degree U hk] at sub
 apply (Nat.mul_le_mul_left _ sub).trans
 have eq := Nat.add_one_mul_choose_eq (n-(t+1)) (k-(t+1))
 rw [show n-(t+1)+1=n-t by omega,show k-(t+1)+1=k-t by omega] at eq
 exact eq.le
end
end Designs
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {κ M s:ℕ} {a:ℝ}
def pair (k:ℕ) (e f:Face n t):Family n k :=
 univ.filter fun T=>e.val⊆T.val∧f.val⊆T.val
def pairCount (x:Lists n k t m) (z:Bits n t m) (e f:Face n t) :=
 score (hit (pair k e f)) x z
theorem pair_cost (hk:t<k) (hn:2*k≤n) (mp:0< m) (law:Balanced G F w)
 {e f:Face n t} (ne:e≠f):
 exp (log n-log m)*budget t m w (hit (pair k e f))≤
  2*(b k t:ℝ)*d k t := by
 have p:(0:ℝ)<B n k t := Nat.cast_pos.mpr (Nat.choose_pos (by unfold d;omega))
 have pn:(0:ℝ)<n := Nat.cast_pos.mpr (by omega)
 have pm:(0:ℝ)< m := Nat.cast_pos.mpr mp
 have h:n*(pair k e f).card≤2*(B n k t*d k t) := by
  apply (Nat.mul_le_mul_right _ (show n≤2*(n-t) by omega)).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (overlap_bound _ ne hk (by omega))
 have bound:(n:ℝ)*(pair k e f).card≤2*(B n k t*(d k t:ℝ)) := by exact_mod_cast h
 apply (mul_le_mul_of_nonneg_left (hit_budget law m (pair k e f)) (exp_pos _).le).trans
 rw [exp_sub,exp_log pn,exp_log pm]
 field_simp
 linarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) (b k t))]
theorem chi_tail (ht:t≤k) (hn:k≤n) (law:Balanced G F w)
 (R:Family n k) {u:ℝ} (a:ℝ) (E:Event n k t m)
 (high:∀x z,E x z→u≤a*score (hit R) x z):
 prob w E≤exp (exp a*budget t m w (hit R)-u) := by
 let h := fun T=>a*hit R T
 apply (exponential_test ht hn law h u E ?_).trans
 ·apply exp_le_exp.mpr
  apply sub_le_sub _ le_rfl
  have eq:exp a*budget t m w (hit R)=
   budget t m w (fun T=>exp a*hit R T) := by
   simp only [budget,mul_sum]
   exact sum_congr rfl fun _ _=>by ring
  rw [eq]
  apply budget_mono law m
  intro T
  unfold h hit
  split<;>simp
 intro x z bad
 apply (high x z bad).trans_eq
 simp only [score,h,mul_sum]
 exact sum_congr rfl fun e _=>sum_congr rfl fun j _=>by cases z e j<;>simp
theorem tilt (mp:0< m) (short:m^2≤n):
 log n≤2*(log n-log m) := by
 have h:(m:ℝ)^2≤n := by exact_mod_cast short
 have eq := log_le_log (by positivity) h
 rw [log_pow,Nat.cast_ofNat] at eq
 linarith
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {κ M s:ℕ} {a:ℝ}
def cap (t M:ℕ) := 2*(M+t+t+1)
theorem pair_rare (hk:t<k) (hn:2*k≤n) (mp:0< m) (law:Balanced G F w)
 (short:m^2≤n) (big:2*(b k t:ℝ)*d k t≤log n)
 (e f:Face n t) (M:ℕ):
 prob w (fun (x:Lists n k t m) z=>e≠f∧(cap t M:ℝ)<pairCount x z e f)≤
  error n (M+t+t) := by
 have p := tilt mp short
 have pos:0≤log n-log m := by linarith [log_natCast_nonneg n]
 by_cases ne:e=f
 ·have z:prob w (fun (x:Lists n k t m) z=>e≠f∧(cap t M:ℝ)<pairCount x z e f)=0 :=
   by simp [prob,ne,avg]
  rw [z]
  exact (exp_pos _).le
 apply (chi_tail hk.le (by omega) law (pair k e f) (u := (log n-log m)*(cap t M:ℝ))
  (log n-log m) _ (fun _ _ h=>mul_le_mul_of_nonneg_left h.2.le pos)).trans
 apply exp_le_exp.mpr
 have costle := (pair_cost hk hn mp law ne).trans big
 have times := mul_le_mul_of_nonneg_right p
  (show (0:ℝ)≤((M+t+t:ℕ):ℝ)+1 from by positivity)
 unfold cap
 rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
 linarith only [times,costle]
def Codegrees (C:ℕ) (x:Lists n k t m) (z:Bits n t m) :=
 ∀e f,e≠f→pairCount x z e f≤C
theorem pair_bound (hk:t<k) (hn:2*k≤n) (mp:0< m) (law:Balanced G F w)
 (short:m^2≤n) (big:2*(b k t:ℝ)*d k t≤log n) (M:ℕ):
 prob w (fun (x:Lists n k t m) z=>¬Codegrees (cap t M) x z)≤error n M := by
 let P := fun e f (x:Lists n k t m) z=>e≠f∧(cap t M:ℝ)<pairCount x z e f
 have pn:0<n := by omega
 apply rows_union pn law _ (fun e x z=>∃f,P e f x z)
 ·intro x z bad
  unfold Codegrees at bad
  push Not at bad
  exact bad
 intro e
 exact rows_union pn law _ (P e) (fun _ _ h=>h)
  (fun f=>pair_rare hk hn mp law short big e f M)
end
end Designs.Thin
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {κ M s:ℕ} {a:ℝ}
variable {L:ℕ}
theorem both_stars {x:Lists n k t m} {z:Bits n t m}
 (u:2*L*m*delta (t-1) (marked G a x z)≤n)
 (l:2*L*m*delta (t-1) (marked G (-a) x z)≤n):
 L*m*delta (t-1) (atypical G a x z)≤n := by
 apply (Nat.mul_le_mul_left _ (delta_union _ _ _)).trans
 rw [Nat.mul_add]
 simp only [Nat.mul_assoc] at u l ⊢
 omega
theorem sparse_bound (M t:ℕ) (lp:0<L) (nz:a≠0):
 ∃m₀ n₀:ℕ,∀m≥m₀,∀n≥n₀,∀k:ℕ,t≤k→1≤t→k≤n→
 ∀{G:Family n t} {F:Family n k} {w:Face n k→ℝ},Balanced G F w→
 prob w (fun (x:Lists n k t m) z=>¬L*m*delta (t-1) (atypical G a x z)≤n)≤
  error n M := by
 have l:0<2*L := by omega
 obtain ⟨m₁,n₁,up⟩ := choose_star (M+1) t l nz
 obtain ⟨m₂,n₂,down⟩ := choose_star (M+1) t l (neg_ne_zero.mpr nz)
 refine ⟨m₁+m₂,n₁+n₂+2,?_⟩
 intro m hm n hn k ht tp big G F w law
 apply loose_union (by omega) law _
  (up m (by omega) n (by omega) k ht tp big law)
  (down m (by omega) n (by omega) k ht tp big law)
 exact fun x z bad=>or_iff_not_imp_left.mpr fun h s=>bad (both_stars (not_not.mp h) s)
structure Control (G:Family n t) (L C J:ℕ) (a:ℝ)
 (x:Lists n k t m) (z:Bits n t m):Prop where
 small:L*m*delta (t-1) (atypical G a x z)≤n
 neighbors:close J (atypical G a x z) x z
 pairs:Codegrees C x z
theorem inexpensive (k t κ M:ℕ) (lp:0<L) (nz:a≠0):
 ∃J m₀ n₀:ℕ,∀m≥m₀,∀n≥n₀,t<k→1≤t→n≤2^(κ*m)→m^2≤n→
 ∀{G:Family n t} {F:Family n k} {w:Face n k→ℝ},Balanced G F w→
 prob w (fun (x:Lists n k t m) z=>¬Control G L (cap t (M+2)) J a x z)≤
  error n M := by
 obtain ⟨m₁,n₁,star⟩ := sparse_bound (M+1) t lp nz
 obtain ⟨J,m₂,near⟩ := neighbor_bound k t κ (M+2) nz
 obtain ⟨n₂,num⟩ := exists_nat_gt (exp (2*(b k t:ℝ)*d k t))
 refine ⟨J,m₁+m₂+1,n₁+n₂+2*k+2,?_⟩
 intro m hm n hn hk tp sz short G F w law
 have big:2*(b k t:ℝ)*d k t≤log n :=
  (le_log_iff_exp_le (Nat.cast_pos.mpr (by omega:0<n))).mpr (num.le.trans (Nat.cast_le.mpr (by omega)))
 have adjacent := near m (by omega) n (by omega) hk.le (by omega) sz law
 have codeg := pair_bound hk (by omega) (by omega) law short big (M+2)
 have second := loose_union (by omega) law (E := fun (x:Lists n k t m) z=>
  ¬close J (atypical G a x z) x z∨¬Codegrees (cap t (M+2)) x z)
  (fun _ _ h=>h) (M := M+1) adjacent codeg
 apply loose_union (by omega) law _
  (star m (by omega) n (by omega) k hk.le tp (by omega) law) second
 intro x z bad
 by_contra! h
 exact bad ⟨h.1,h.2.1,h.2.2⟩
end
end Designs.Thin
end
end
section
section
namespace Designs.Residual
open Finset
open scoped Classical
noncomputable section
variable {n k t d r K Y D κ M:ℕ} {G R:Family n t}
theorem prefix_count {α β γ:Type} [Fintype α] [Fintype β] [Fintype γ]
 (e:α×β ≃ γ) (bad:Finset γ) (first:Finset α)
 (err:K*first.card≤Fintype.card α)
 (sub:∀x y,e (x,y)∈bad→x∈first):
 K*bad.card≤Fintype.card γ := by
 have cmp:bad.card≤(first ×ˢ (univ:Finset β)).card := by
  apply card_le_card_of_injOn e.symm
  ·intro z h
   exact mem_product.mpr ⟨sub _ (e.symm z).2 (by simpa using h),mem_univ _⟩
  exact e.symm.injective.injOn
 apply (Nat.mul_le_mul_left K cmp).trans
 rw [card_product,card_univ,←Fintype.card_congr e,Fintype.card_prod,←Nat.mul_assoc]
 exact Nat.mul_le_mul_right _ err
theorem root_power {l:ℕ} (h:6≤l):(l+1)^2≤2^l := by
 induction l,h using Nat.le_induction with
 | base=>decide
 | succ l h ih=>
   rw [pow_succ]
   apply le_trans _ (Nat.mul_le_mul_right 2 ih)
   nlinarith
theorem root_size (hn:36≤n) (hk:1≤κ):n≤2^(κ*n.sqrt) := by
 have six:6≤n.sqrt := Nat.le_sqrt.mpr hn
 have l:n<(n.sqrt+1)^2 := by
  rw [sq]
  exact Nat.lt_succ_sqrt _
 apply (l.le.trans (root_power six)).trans
 exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hk)
theorem short_lists (hn:36≤n) (hk:1≤κ) {P:Family n k→Prop}
 (mono:∀{X Y},X⊆Y→P X→P Y)
 (trial:∀m,n≤2^(κ*m)→m^2≤n→
   n^M*(univ.filter fun x:Lists n k t m=>¬P (seen x)).card≤
     Fintype.card (Lists n k t m)):
 Reliable t κ M P := by
 intro m sz
 by_cases short:m≤n.sqrt
 ·exact trial m sz ((Nat.pow_le_pow_left short _).trans (Nat.sqrt_le' _))
 obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge short)
 refine prefix_count (appendLists n k t n.sqrt s) _ _
  (trial _ (root_size hn hk) (Nat.sqrt_le' _)) ?_
 intro x y h
 exact mem_filter.mpr ⟨mem_univ _,fun hx=>(mem_filter.mp h).2
  (mono (subset_union_left.trans (seen_append x y)) hx)⟩
end
end Designs.Residual
end
end
section
section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {κ M s:ℕ} {a:ℝ}
open Residual
variable {L C J r:ℕ}
def Seed (G:Family n t) (F:Family n k) (κ r L C J:ℕ) (a:ℝ) (X:Family n k) :=
 ∃m≥r,n≤2^(κ*m)∧∃(x:Lists n k t m) (z:Bits n t m),
  sample x z⊆X∧sample x z⊆legal G F∧Control G L C J a x z
theorem Seed.mono {X Y:Family n k} (sub:X⊆Y) (h:Seed G F κ r L C J a X):
 Seed G F κ r L C J a Y := by
 obtain ⟨m,hm,sz,x,z,inc,ok,test⟩ := h
 exact ⟨m,hm,sz,x,z,inc.trans sub,ok,test⟩
theorem first_sample (hk:t<k) (tp:1≤t) (speed:1≤κ) (M:ℕ)
 (lp:0<L) (nz:a≠0):
 ∃J:ℕ,∀r:ℕ,∃n₀:ℕ,∀n≥n₀,
 ∀G:Family n t,Dense (tolerance k t) G→
 ∀F:Family n k,tolerance k t*delta t F≤B n k t→
 Reliable t κ M (Seed G F κ r L (cap t (M+2)) J a) := by
 obtain ⟨J,m₀,n₀,h⟩ := inexpensive k t κ M lp nz
 refine ⟨J,fun r=>⟨n₀+2*(k+t)+36+2^(κ*(m₀+r)),?_⟩⟩
 intro n hn G dense F ban
 have trivial_bound := Nat.zero_le (2^(κ*(m₀+r)))
 obtain ⟨w,law⟩ := fractional hk (by omega) dense ban
 refine short_lists (by omega) speed (fun sub=>Seed.mono sub) ?_
 intro m sz short
 have big:m₀+r< m := by
  by_contra! le
  have cmp := sz.trans (Nat.pow_le_pow_right (by decide:0<2) (Nat.mul_le_mul_left κ le))
  omega
 have test := h m (by omega) n (by omega) hk tp sz short law
 refine forget hk.le (by omega) law _ _
  (fun x z=>¬Control G L (cap t (M+2)) J a x z) ?_ ?_
 ·intro x z pos good
  exact ⟨m,by omega,sz,x,z,subset_seen x z,legal_sample law pos,not_not.mp good⟩
 exact (mul_le_mul_of_nonneg_left test (Nat.cast_nonneg _)).trans_eq
  (error_pay (by omega) _)
end
end Designs.Thin
end
end
section
section
namespace Designs.Request
open Finset
open scoped Classical
noncomputable section
variable {n k t A m R:ℕ} {V W:Family n t} {Q F:Family n k} {e:Face n t}
theorem replace_count {ι:Type} [DecidableEq ι] [Fintype ι] {β:ι→Type}
 [∀i,Fintype (β i)] (i:ι) (Z:Finset ((j:ι)→β j))
 (cnt:∀x,R*(univ.filter fun y=>Function.update x i y∈Z).card≤
   Fintype.card (β i)):
 R*Z.card≤Fintype.card ((j:ι)→β j) := by
 by_cases hz:Z.Nonempty
 case neg=>
  rw [not_nonempty_iff_eq_empty.mp hz,card_empty,mul_zero]
  exact Nat.zero_le _
 let X := (j:ι)→β j
 let swap (z:X×β i) := (Function.update z.1 i z.2,z.1 i)
 have inv (z:X×β i):swap (swap z)=z := by simp [swap]
 let U := univ.filter fun z:X×β i=>Function.update z.1 i z.2∈Z
 have eq:U.card=(Z ×ˢ (univ:Finset (β i))).card := by
  apply card_bij' (fun z _=>swap z) (fun z _=>swap z) _ _
   (fun z _=>inv z) (fun z _=>inv z)
  ·intro z h
   exact mem_product.mpr ⟨(mem_filter.mp h).2,mem_univ _⟩
  intro z h
  have g:(swap (swap z)).1∈Z := by rw [inv];exact (mem_product.mp h).1
  exact mem_filter.mpr ⟨mem_univ _,g⟩
 have sum := sum_le_sum (s := univ) (fun x _=>cnt x)
 rw [←mul_sum,sum_const,card_univ,Nat.nsmul_eq_mul] at sum
 have pos:0<Fintype.card (β i) := Fintype.card_pos_iff.mpr ⟨hz.choose i⟩
 apply Nat.le_of_mul_le_mul_right _ pos
 rw [Nat.mul_assoc,←card_univ,←card_product,←eq]
 unfold U
 rw [card_filter,←univ_product_univ,sum_product,card_univ]
 simp only [card_filter] at sum
 exact sum
theorem all_bad {α:Type} [Fintype α] [DecidableEq α] (D:Finset α)
 (bnd:R*D.card≤Fintype.card α):
 R^m*(univ.filter fun y:Fin m→α=>∀i,y i∈D).card≤Fintype.card (Fin m→α) := by
 have eq:(univ.filter fun y:Fin m→α=>∀i,y i∈D)=
  Fintype.piFinset (fun _:Fin m=>D) := by
  ext
  simp [Fintype.mem_piFinset]
 rw [eq,Fintype.card_piFinset,prod_const,card_fin,←mul_pow,Fintype.card_fun,Fintype.card_fin]
 exact Nat.pow_le_pow_left bnd _
theorem unchanged (ew:e∉W) (x:Lists n k t m) (y:Fin m→Candidate k e):
 State A V W F (Function.update x e y) Q↔State A V W F x Q := by
 have eq:available W (Function.update x e y)=available W x := by
  apply biUnion_congr rfl
  intro f hf
  have ne:f≠e := fun h=>ew (h▸hf)
  rw [Function.update_of_ne ne]
 constructor<;>intro h<;>refine ⟨h.clean,?_,h.pack,h.root,h.cap⟩
 ·exact h.present.trans eq.subset
 exact h.present.trans eq.symm.subset
def fail (A m:ℕ) (V W:Family n t) (F:Family n k) :=
 univ.filter fun x:Lists n k t m=>¬∃Q,State A V W F x Q
theorem first_failure (hk:t<k) (hn:2*k≤n) (ha:A≤n)
 (big:2*R*cost k≤A) (hf:2*R*degree F e.val≤B n k t) (ev:e∈V) (ew:e∉W):
 R^m*(fail A m V (insert e W) F \ fail A m V W F).card≤Fintype.card (Lists n k t m) := by
 refine replace_count e _ ?_
 intro x
 by_cases ok:∃Q,State A V W F x Q
 ·obtain ⟨Q,hq⟩ := ok
  have b := bad_count_at hk hn ha big hq.cap e hf
  have size:Fintype.card (Candidate k e)=B n k t := by
   unfold Candidate
   rw [Fintype.card_subtype]
   exact full_degree e hk.le
  rw [←size] at b
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (all_bad _ b)
  intro y hy
  refine mem_filter.mpr ⟨mem_univ _,fun j=>?_⟩
  by_contra good
  have now := (unchanged ew x y).mpr hq
  have g:Function.update x e y e j∉bad A V (V \ W) Q F e := by
   rw [Function.update_self]
   exact good
  simp only [mem_filter,mem_univ,true_and,mem_sdiff] at hy
  exact (mem_filter.mp hy.1).2 ⟨_,extend now ev ew j g⟩
 have none (y:Fin m→Candidate k e):Function.update x e y∈fail A m V W F := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨D,hd⟩
  exact ok ⟨D,(unchanged ew x y).mp hd⟩
 simp [none]
end
end Designs.Request
end
end
section
section
namespace Designs
open Finset
open scoped Classical
noncomputable section
namespace Request
variable {n k t A m L R κ M:ℕ} {V W:Family n t} {F Q:Family n k}
theorem fail_count (hk:t<k) (hn:2*k≤n) (ha:A≤n) (pos:1≤A)
 (big:2*R*cost k≤A) (hf:∀e∈V,2*R*degree F e.val≤B n k t)
 (small:2*A^t*delta (t-1) V≤n) (sub:W⊆V):
 R^m*(fail A m V W F).card≤W.card*Fintype.card (Lists n k t m) := by
 induction W using Finset.induction_on with
 | empty=>
   have first (x:Lists n k t m):State A V ∅ F x ∅ := by
    refine ⟨disjoint_empty_left _,empty_subset _,by simp [IsPacking],
     fun f _=>by simp [degree],?_⟩
    rw [sdiff_empty]
    exact start pos (Subset.refl _) small
   have eq:fail A m V ∅ F= ∅ := eq_empty_of_forall_notMem fun x h=>
    (mem_filter.mp h).2 ⟨∅,first x⟩
   simp [eq]
 | @insert e W ew ih=>
   obtain ⟨ev,sub⟩ := insert_subset_iff.mp sub
   have prev := ih sub
   have next := first_failure (m := m) hk hn ha big (hf e ev) ev ew
   let Z := fail A m V (insert e W) F
   let Y := fail A m V W F
   have cover:Z⊆(Z \ Y)∪Y :=
    fun _ hz=>mem_union.mpr (or_iff_not_imp_right.mpr fun h=>mem_sdiff.mpr ⟨hz,h⟩)
   apply (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le _ _))).trans
   rw [Nat.mul_add,card_insert_of_notMem ew,Nat.succ_mul,Nat.add_comm (W.card*_)]
   exact Nat.add_le_add next prev
theorem covered_budget (ht:1≤t) (hk:t<k) (big:L*(d k t+1)≤A)
 (cap:Budget A V W Q):L*delta (t-1) (covered t Q)≤n := by
 have bound:A*delta (t-1) Q≤n := by
  by_cases h:A=0
  ·simp [h]
  have hp := Nat.pos_of_ne_zero h
  rw [Nat.mul_comm,←Nat.le_div_iff_mul_le hp]
  apply Finset.sup_le
  intro U _
  have b := cap U.val (by rw [U.property];omega)
  rw [U.property,show t-(t-1)=1 by omega,pow_one,pow_one] at b
  rw [Nat.le_div_iff_mul_le hp,Nat.mul_comm]
  exact (Nat.mul_le_mul_left A (Nat.le_add_left _ _)).trans b
 apply (Nat.mul_le_mul_left L (covered_delta ht hk.le Q)).trans
 rw [Nat.mul_comm (delta (t-1) Q),←Nat.mul_assoc]
 exact (Nat.mul_le_mul_right _ big).trans bound
theorem requests_at (hk:t<k) (ht:1≤t) (hn:2*k≤n)
 (ha:A≤n) (pos:1≤A) (big:2*R*cost k≤A) (hf:∀e∈V,2*R*degree F e.val≤B n k t)
 (small:2*A^t*delta (t-1) V≤n) (sub:W⊆V) (room:L*(d k t+1)≤A)
 (rate:R=2^(κ*(M+t))):Residual.Reliable t κ M (Residual.Serve L V W F) := by
 intro m size
 have b := fail_count (m := m) hk hn ha pos big hf small sub
 have power:n^M*n^t≤R^m := by
  rw [rate,←pow_add,←pow_mul]
  have z := Nat.pow_le_pow_left size (M+t)
  rw [←pow_mul,Nat.mul_assoc,Nat.mul_comm m,←Nat.mul_assoc] at z
  exact z
 have card:W.card≤n^t :=
  (card_le_univ _).trans ((face_count n t).le.trans (Nat.choose_le_pow _ _))
 have prob:n^M*(fail A m V W F).card≤Fintype.card (Lists n k t m) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := t) (by omega:0<n))
  rw [←Nat.mul_assoc,Nat.mul_comm (n^t)]
  exact ((Nat.mul_le_mul_right _ power).trans b).trans (Nat.mul_le_mul_right _ card)
 refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) prob
 intro x hx
 refine mem_filter.mpr ⟨mem_univ _,?_⟩
 rintro ⟨Q,s⟩
 exact (mem_filter.mp hx).2 ⟨Q,s.clean,s.present.trans (available_mono x (subset_univ _)),
  s.pack,s.root,covered_budget ht hk room s.cap⟩
end Request
end
end Designs
end
end
section
section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Family n t} {Q:Family n k} {v:Face n t}
def ban (G:Family n t) (F:Family n k) := univ \ legal G F
def strength (k t R:ℕ) := 2*R*defect k t+2
def need (k t R:ℕ) := (strength k t R)^(k-t+1)+tolerance k t
theorem weaken {D D':ℕ} (le:D'≤D) (host:Dense D G):Dense D' G := by
 obtain ⟨X,zero,down,rows,ext⟩ := host
 exact ⟨X,zero,down,rows,fun U hu h=>(Nat.mul_le_mul_right _ le).trans (ext U hu h)⟩
theorem local_count (hk:t<k) (hn:2*(k+t)≤n)
 (dense:Dense (need k t R) G) (sparse:need k t R*delta t F≤B n k t)
 (e:Face n t) (he:e∈G):2*R*degree (ban G F) e.val≤B n k t := by
 let D := strength k t R
 have pd:2≤D := by unfold D strength;omega
 have lo:D^(k-t+1)≤need k t R := Nat.le_add_right _ _
 obtain ⟨X,_,down,rows,ext⟩ := weaken lo dense
 have host:Host D t X F := by
  refine ⟨hk,pd,hn,fun _ h=>(down _ h).2,?_,(Nat.mul_le_mul_right _ lo).trans sparse⟩
  intro U hu u
  exact (Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.succ_ne_zero (k-t)) D)).trans (ext U hu u)
 have sub:goodSets D t k X F⊆legal G F :=
  fun T h=>host.valid rows (mem_filter.mp h).2 T (Subset.refl _)
 have cnt := host.count e ((rows e).mp he) hk.le (by omega)
 have upper := Nat.mul_le_mul (Nat.mul_le_mul_left (2*lossCost k t) (Nat.sub_le k t))
  (le_refl ((n-t).choose (k-t)))
 have add := cnt.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (degree_mono sub e.val)) upper)
 have eq:degree (ban G F) e.val+degree (legal G F) e.val=B n k t := by
  rw [←degree_union (show Disjoint (ban G F) (legal G F) from sdiff_disjoint),
   ban,sdiff_union_of_subset (subset_univ _),full_degree _ hk.le];rfl
 change D*B n k t≤D*degree (legal G F) e.val+defect k t*B n k t at add
 have b:D*degree (ban G F) e.val≤defect k t*B n k t := by
  rw [←eq,Nat.mul_add] at add
  rw [←eq]
  omega
 by_cases p:defect k t=0
 ·rw [p,Nat.zero_mul] at b
  have z := (Nat.le_mul_of_pos_left _ (by omega:0<D)).trans b
  rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero]
  exact Nat.zero_le _
 apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero p)
 rw [←Nat.mul_assoc,Nat.mul_comm (defect k t)]
 exact (Nat.mul_le_mul_right _ (show 2*R*defect k t≤D from Nat.le_add_right _ _)).trans b
end
end Designs.Repair
end
end
section
section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Family n t} {Q:Family n k} {v:Face n t}
def speed (t κ M:ℕ) := 2^(κ*(M+t))
def budget (k t κ M:ℕ) := 2*speed t κ M*Request.cost k+1
def Served (G V:Family n t) (F:Family n k) (x:Lists n k t r) :=
 ∃Q,Q⊆legal G F∧Q⊆available V x∧IsPacking t Q∧V⊆covered t Q
theorem serve (hk:t<k) (hn:2*(k+t)≤n)
 (host:Dense (need k t (speed t κ M)) G)
 (sparse:need k t (speed t κ M)*delta t F≤B n k t)
 (ha:budget k t κ M≤n)
 (small:2*budget k t κ M^t*delta (t-1) V≤n)
 (sub:V⊆G) (size:n≤2^(κ*r)):
 n^M*(univ.filter fun x:Lists n k t r=>¬Served G V F x).card≤
   Fintype.card (Lists n k t r) := by
 let R := speed t κ M
 let A := budget k t κ M
 have big:2*R*Request.cost k≤A := Nat.le_add_right _ _
 have f (e) (he:e∈V) := local_count hk hn host sparse e (sub he)
 have b := fail_count (m := r) hk (by omega) ha (by unfold budget;omega)
  big f small (Subset.refl _)
 have power:n^M*n^t≤R^r := by
  unfold R speed
  rw [←pow_add,←pow_mul]
  have z := Nat.pow_le_pow_left size (M+t)
  rw [←pow_mul,Nat.mul_assoc,Nat.mul_comm r,←Nat.mul_assoc] at z
  exact z
 have card:V.card≤n^t :=
  (card_le_univ _).trans ((face_count n t).le.trans (Nat.choose_le_pow _ _))
 have prob:n^M*(fail A r V V (ban G F)).card≤Fintype.card (Lists n k t r) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := t) (by omega:0<n))
  rw [←Nat.mul_assoc,Nat.mul_comm (n^t)]
  exact ((Nat.mul_le_mul_right _ power).trans b).trans (Nat.mul_le_mul_right _ card)
 refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) prob
 intro x hx
 refine mem_filter.mpr ⟨mem_univ _,?_⟩
 rintro ⟨Q,s⟩
 apply (mem_filter.mp hx).2
 refine ⟨Q,?_,s.present,s.pack,?_⟩
 ·intro T hT
  by_contra h
  exact disjoint_left.mp s.clean hT (mem_sdiff.mpr ⟨mem_univ _,h⟩)
 intro e he
 exact mem_filter.mpr ⟨mem_univ _,by rw [s.root _ he,if_pos he];exact Nat.one_pos⟩
end
end Designs.Repair
end
end
section
section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Family n t} {Q:Family n k} {v:Face n t}
def pieces (U:Face n (k-1)) (t:ℕ) := U.val.powersetCard (t-1)
def extras (V:Family n t) (U:Face n (k-1)) :=
 (pieces U t).biUnion fun S=>(V.filter fun e=>S⊆e.val).image fun e=>U.val∪e.val
theorem extras_bound (V:Family n t) (U:Face n (k-1)):
 (extras V U).card≤2^k*delta (t-1) V := by
 apply card_biUnion_le.trans
 have one (S) (h:S∈pieces U t):
  ((V.filter fun e=>S⊆e.val).image fun e=>U.val∪e.val).card≤delta (t-1) V :=
  card_image_le.trans (degree_le_delta V (⟨S,(mem_powersetCard.mp h).2⟩:Face n (t-1)))
 apply (sum_le_sum one).trans
 rw [sum_const,Nat.nsmul_eq_mul,pieces,card_powersetCard,U.property]
 exact Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans
  (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
theorem foreign (k:ℕ) (out:v∉V):
 degree (touching k V) v.val≤
  degree (univ:Family n (k-1)) v.val*(2^k*delta (t-1) V) := by
 let D := (univ:Family n (k-1)).filter fun U=>v.val⊆U.val
 have b:degree (touching k V) v.val≤(D.biUnion (extras V)).card := by
  apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ h=>Subtype.ext h)
  intro T ht
  obtain ⟨hT,hv⟩ := mem_filter.mp ht
  obtain ⟨e,he,hh⟩ := mem_biUnion.mp hT
  have et := (mem_filter.mp hh).2
  have ne:¬e.val⊆v.val := fun sub=>out ((Subtype.ext
   (eq_of_subset_of_card_le sub (by rw [v.property,e.property])):e=v)▸he)
  obtain ⟨i,hi,ni⟩ := not_subset.mp ne
  let U:Face n (k-1) := ⟨T.val.erase i,by rw [card_erase_of_mem (et hi),T.property]⟩
  have du:U∈D := mem_filter.mpr ⟨mem_univ _,subset_erase.mpr ⟨hv,ni⟩⟩
  have hp:e.val.erase i∈pieces U t :=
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
 apply (sum_le_sum fun U _=>extras_bound V U).trans
 rw [sum_const,Nat.nsmul_eq_mul]
 exact le_rfl
theorem contacts (hk:t<k) (hn:2*k≤n) (out:v∉V)
 (small:L*m*delta (t-1) V≤n):
 L*m*degree (touching k V) v.val≤2^k*(2*k)*B n k t := by
 apply (Nat.mul_le_mul_left _ (foreign k out)).trans
 let h := degree (univ:Family n (k-1)) v.val
 calc
  _=2^k*(h*(L*m*delta (t-1) V)) := by unfold h;ring
  _≤2^k*(B n k t*(2*k)) :=
   Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ small).trans (shadow_bound hk hn v))
  _=_ := by ring
end
end Designs.Repair
end
end
section
section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Family n t} {Q:Family n k} {v:Face n t}
def visits (P:Family n k) (y:Lists n k t r) :=
 score (hit P) y (fun _ _=>true)
theorem hit_le (P:Family n k) (y:Lists n k t r):
 ((P∩seen y).card:ℝ)≤visits P y := by
 have whole:sample y (fun _ _=>true)=seen y := by simp [sample,seen]
 apply (hit_score (show P∩seen y⊆sample y (fun _ _=>true) from
  by rw [whole];exact inter_subset_right)).trans
 exact sum_le_sum fun _ _=>sum_le_sum fun _ _=>by
  simp only [ite_true,hit]
  split
  ·rename_i h
   rw [if_pos (mem_inter.mp h).1]
  split<;>norm_num
def rowScore (P:Family n k) (v:Face n t):ℝ :=
 ∑T:Candidate k v,hit P T.val
theorem total_score (P:Family n k) (t r:ℕ):
 (∑e:Face n t,∑_:Fin r,rowScore P e)=(r:ℝ)*b k t*P.card := by
 have row (e:Face n t):rowScore P e=
  ∑T:Face n k with e.val⊆T.val,hit P T :=
  (sum_subtype _ (fun _=>by simp) (hit P)).symm
 simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,row]
 rw [Thin.flip]
 simp only [touches_all,←sum_mul]
 have s:∑T,hit P T=(P.card:ℝ) := by simp [hit]
 rw [s];ring
theorem list_atom (ht:t≤k) (hn:k≤n) (P:Family n k) (v:Face n t) (a:ℝ):
 ∑T:Candidate k v,exp (a*hit P T.val)≤
  (B n k t:ℝ)*exp ((exp a/B n k t)*rowScore P v) := by
 have bp:0<(B n k t:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hn _))
 have size := (Fintype.card_congr (Sampling.alphabet ht v)).trans (Fintype.card_fin _)
 have cmp (T:Candidate k v) (_:T∈univ):exp (a*hit P T.val)≤exp a*hit P T.val+1 := by
  unfold hit
  split<;>simp
 apply (sum_le_sum cmp).trans
 rw [sum_add_distrib,←mul_sum,sum_const,card_univ,size,nsmul_eq_mul,mul_one]
 apply (div_le_iff₀' bp).mp
 apply le_trans _ (add_one_le_exp _)
 exact le_of_eq (by unfold rowScore;field_simp)
theorem visits_moment (ht:t≤k) (hn:k≤n) (P:Family n k) (tlt:ℝ) (r:ℕ):
 ∑y:Lists n k t r,exp (tlt*visits P y)≤
  Fintype.card (Lists n k t r)*
   exp ((exp tlt/B n k t)*(r*b k t*(P.card:ℝ))) := by
 let f (e:Face n t) (_:Fin r) (T:Candidate k e) := exp (tlt*hit P T.val)
 have size (e:Face n t):Fintype.card (Candidate k e)=B n k t :=
  (Fintype.card_congr (Sampling.alphabet ht e)).trans (Fintype.card_fin _)
 have eq:(Fintype.card (Lists n k t r):ℝ)=
  ∏_:Face n t,∏_:Fin r,(B n k t:ℝ) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun,Fintype.card_fin,size,Nat.cast_pow,
   prod_const,card_univ]
 rw [eq,←total_score P t r]
 simp only [visits,score,ite_true,mul_sum,exp_sum,←prod_mul_distrib]
 rw [←Fintype.prod_sum (fun e (u:Fin r→Candidate k e)=>∏j,f e j (u j))]
 apply prod_le_prod (fun _ _=>sum_nonneg fun _ _=>prod_nonneg fun _ _=>(exp_pos _).le)
 intro e _
 rw [←Fintype.prod_sum (f e)]
 exact prod_le_prod (fun _ _=>sum_nonneg fun _ _=>(exp_pos _).le)
  fun _ _=>list_atom ht hn P e tlt
end
end Designs.Repair
end
end
section
section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Family n t} {Q:Family n k} {v:Face n t}
variable {H E:ℕ}
def cross (k:ℕ) (V W:Family n t) :=
 touching k V∩touching k W
def coefficient (k E:ℕ) := E*(2^k*(2*k))
theorem cross_count (hk:t<k) (hn:2*k≤n) (mp:0< m)
 (small:L*m*delta (t-1) V≤n) (disj:Disjoint V W) (few:W.card≤E*m):
 L*(cross k V W).card≤coefficient k E*B n k t := by
 let D := touching k V
 have sub:cross k V W⊆W.biUnion (fun f=>D.filter fun T=>f.val⊆T.val) := by
  intro T ht
  obtain ⟨h,h'⟩ := mem_inter.mp ht
  obtain ⟨f,hf,sub⟩ := mem_biUnion.mp h'
  exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨h,(mem_filter.mp sub).2⟩⟩
 apply Nat.le_of_mul_le_mul_left _ mp
 rw [←Nat.mul_assoc,Nat.mul_comm m L]
 apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
 rw [mul_sum]
 apply (sum_le_sum fun f hf=>contacts hk hn (disjoint_right.mp disj hf) small).trans
 rw [sum_const,Nat.nsmul_eq_mul]
 apply (Nat.mul_le_mul_right _ few).trans_eq
 unfold coefficient;ring
def tilt (κ M H:ℕ):ℝ := ((κ:ℝ)*M+1)*H
theorem cross_cost (hk:t<k) (hn:2*k≤n) (mp:0< m)
 (small:L*m*delta (t-1) V≤n) (disj:Disjoint V W) (few:W.card≤E*m)
 (hr:r≤ m) (a:ℝ)
 (lp:0<L) (large:exp a*b k t*coefficient k E≤(L:ℝ)):
 exp a/B n k t*(r*b k t*((cross k V W).card:ℝ))≤ m := by
 have p:0<(B n k t:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by unfold d;omega))
 have l:0<(L:ℝ) := by positivity
 have est:(L:ℝ)*(cross k V W).card≤(coefficient k E:ℝ)*B n k t :=
  by exact_mod_cast cross_count hk hn mp small disj few
 let q := ((cross k V W).card:ℝ)
 have h:exp a*b k t*q≤(B n k t:ℝ) := by
  apply (mul_le_mul_iff_right₀ l).mp
  have bound := mul_le_mul_of_nonneg_left est
   (show (0:ℝ)≤exp a*b k t from by positivity)
  unfold q
  linarith only [bound,mul_le_mul_of_nonneg_right large p.le]
 apply le_trans _ (Nat.cast_le.mpr hr)
 rw [div_mul_eq_mul_div,div_le_iff₀ p]
 unfold q at h
 linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) r)]
end
end Designs.Repair
end
end
section
section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Family n t} {Q:Family n k} {v:Face n t}
variable {H E:ℕ}
theorem visits_tail (hk:t<k) (hn:2*k≤n) (mp:0< m)
 (small:L*m*delta (t-1) V≤n) (disj:Disjoint V W) (few:W.card≤E*m)
 (hr:r≤ m) (size:n≤2^(κ*m))
 (lp:0<L) (large:exp (tilt κ M H)*b k t*coefficient k E≤(L:ℝ)):
 n^M*(univ.filter fun y:Lists n k t r=>
   ¬H*visits (cross k V W) y≤(m:ℝ)).card≤Fintype.card (Lists n k t r) := by
 let P := cross k V W
 let a := tilt κ M H
 let D := univ.filter fun y:Lists n k t r=>¬H*visits P y≤(m:ℝ)
 have one (y) (hy:y∈D):((n^M:ℕ):ℝ)*exp m≤exp (a*visits P y) := by
  have z := (lt_of_not_ge (mem_filter.mp hy).2).le
  have p := log_input (show 0<n by omega) size
  rw [power_exact _ (show 0<n by omega),←exp_add]
  apply exp_le_exp.mpr
  unfold a tilt
  linarith only [mul_le_mul_of_nonneg_left z (show (0:ℝ)≤(κ:ℝ)*M+1 by positivity),
   mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) M)]
 have bound := (sum_le_sum one).trans (sum_le_univ_sum_of_nonneg
  (fun y=>(exp_pos (a*visits P y)).le))
 have cost := cross_cost hk hn mp small disj few hr a lp large
 have h := (bound.trans (visits_moment hk.le (by omega) P a r)).trans
  (mul_le_mul_of_nonneg_left (exp_le_exp.mpr cost) (Nat.cast_nonneg _))
 rw [sum_const,nsmul_eq_mul,←mul_assoc,mul_comm (D.card:ℝ),←Nat.cast_mul] at h
 exact Nat.cast_le.mp ((mul_le_mul_iff_left₀ (exp_pos _)).mp h)
def Limit (H m:ℕ) (V:Family n t) (W:Face n t→Family n t)
    (y:Lists n k t r) := ∀v,H*visits (cross k V (W v)) y≤(m:ℝ)
theorem all_visits (hk:t<k) (hn:2*k≤n) (mp:0< m)
 (small:L*m*delta (t-1) V≤n) (W:Face n t→Family n t)
 (disj:∀v,Disjoint V (W v)) (few:∀v,(W v).card≤E*m)
 (hr:r≤ m) (size:n≤2^(κ*m))
 (lp:0<L) (large:exp (tilt κ (M+t) H)*b k t*coefficient k E≤(L:ℝ)):
 n^M*(univ.filter fun y:Lists n k t r=>¬Limit H m V W y).card≤
   Fintype.card (Lists n k t r) := by
 let D (v:Face n t) := univ.filter fun y:Lists n k t r=>
  ¬H*visits (cross k V (W v)) y≤(m:ℝ)
 have each (v) (_:v∈univ):n^(M+t)*(D v).card≤Fintype.card (Lists n k t r) :=
  visits_tail hk hn mp small (disj v) (few v) hr size lp large
 have cnt := sum_le_sum each
 rw [←mul_sum,sum_const,Nat.nsmul_eq_mul,card_univ,face_count] at cnt
 let bad := univ.filter fun y:Lists n k t r=>¬Limit H m V W y
 have sub:bad⊆univ.biUnion D := by
  intro y hy
  obtain ⟨v,hv⟩ := not_forall.mp (mem_filter.mp hy).2
  exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
 apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := t) (by omega:0<n))
 rw [←Nat.mul_assoc,Nat.mul_comm (n^t),←pow_add]
 apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
 exact cnt.trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))
end
end Designs.Repair
end
end
section
section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Family n t} {Q:Family n k} {v:Face n t}
abbrev Label (n t m:ℕ) := Face n t×Fin m
def block (x:Lists n k t m) (i:Label n t m) := (x i.1 i.2).val
def live (z:Bits n t m) := univ.filter fun i:Label n t m=>z i.1 i.2=true
variable {x:Lists n k t m} {z:Bits n t m}
theorem block_mem {i:Label n t m} (hi:i∈live z):
 block x i∈sample x z :=
 mem_biUnion.mpr ⟨i.1,mem_univ _,mem_image.mpr ⟨i.2,
  mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,rfl⟩⟩
theorem sample_eq (x:Lists n k t m) (z:Bits n t m):sample x z=(live z).image (block x) := by
 ext T
 constructor
 ·intro h
  obtain ⟨e,_,hh⟩ := mem_biUnion.mp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
  exact mem_image.mpr ⟨(e,j),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩
 intro h
 obtain ⟨i,hi,rfl⟩ := mem_image.mp h
 exact block_mem hi
theorem score_count (p:Face n k→Prop) [DecidablePred p] (x:Lists n k t m)
 (z:Bits n t m):
 score (fun T=>if p T then 1 else 0) x z=
  (((live z).filter fun i=>p (block x i)).card:ℝ) := by
 rw [live,filter_filter,←sum_boole,←univ_product_univ,sum_product]
 unfold score
 refine sum_congr rfl fun e _=>sum_congr rfl fun j _=>?_
 simp only [block]
 cases z e j<;>simp
variable {ι:Type} {E:Finset ι} {B':ι→Face n k}
def star (E:Finset ι) (B':ι→Face n k) (v:Face n t) :=
 E.filter fun i=>v.val⊆(B' i).val
def joint (E:Finset ι) (B':ι→Face n k) (v f:Face n t) :=
 (star E B' v).filter fun i=>f.val⊆(B' i).val
def remove (E:Finset ι) (B':ι→Face n k) (U:Family n t) :=
 E.filter fun i=>∀f∈U,¬f.val⊆(B' i).val
theorem count_star (x:Lists n k t m) (z:Bits n t m) (v:Face n t):
 Thin.count x z v=((star (live z) (block x) v).card:ℝ) :=
 score_count (fun T=>v.val⊆T.val) x z
theorem count_joint (x:Lists n k t m) (z:Bits n t m) (v f:Face n t):
 pairCount x z v f=((joint (live z) (block x) v f).card:ℝ) := by
 unfold pairCount hit
 rw [score_count,joint,star,filter_filter]
 simp only [pair,mem_filter,mem_univ,true_and]
theorem star_image (x:Lists n k t m) (z:Bits n t m) (v:Face n t):
 Draw.star (sample x z) v=(star (live z) (block x) v).image (block x) := by
 rw [sample_eq,Draw.star,filter_image];rfl
end
end Designs.Repair
end
end
section
section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Family n t} {Q:Family n k} {v:Face n t}
variable {x:Lists n k t m} {z:Bits n t m} {a:ℝ} {C J H E:ℕ}
def fringe (G V:Family n t) (x:Lists n k t m) (z:Bits n t m) (v:Face n t) :=
 if v∈G \ V then covered t (Draw.star (sample x z) v) \ V else ∅
theorem fringe_disjoint (G V:Family n t) (x:Lists n k t m) (z:Bits n t m)
 (v:Face n t):Disjoint V (fringe G V x z v) := by
 unfold fringe
 split
 ·exact disjoint_sdiff_self_right
 exact disjoint_empty_right _
theorem fringe_size (pa:0<a) (le:exp a*b k t*b k t≤(E:ℝ))
 (v:Face n t):(fringe G (atypical G a x z) x z v).card≤E*m := by
 unfold fringe
 split
 ·rename_i hv
  apply ((card_le_card sdiff_subset).trans (Draw.rows_bound _)).trans
  rw [star_image]
  apply (Nat.mul_le_mul_right _ card_image_le).trans
  obtain ⟨h,no⟩ := mem_sdiff.mp hv
  have hi := (typical pa h no).2.le
  rw [count_star] at hi
  have est := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (b k t))
  have cmp := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) m)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul]
  linarith only [est,cmp,show (0:ℝ)≤(E:ℝ)*m by positivity]
 exact Nat.zero_le _
theorem secondary {y:Lists n k t r} (inc:Q⊆available V y) (W:Family n t):
 ((W∩covered t Q).card:ℝ)≤visits (cross k V W) y*b k t := by
 have sub:W∩covered t Q⊆covered t (cross k V W∩seen y) := by
  intro f hf
  obtain ⟨fw,hq⟩ := mem_inter.mp hf
  obtain ⟨T,hT,ft⟩ := cover_mem.mp hq
  obtain ⟨e,he,hh⟩ := mem_biUnion.mp (inc hT)
  obtain ⟨j,_,rfl⟩ := mem_image.mp hh
  apply cover_mem.mpr
  exact ⟨_,mem_inter.mpr ⟨mem_inter.mpr
   ⟨mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,(y e j).property⟩⟩,
    mem_biUnion.mpr ⟨f,fw,mem_filter.mpr ⟨mem_univ _,ft⟩⟩⟩,
    available_mono y (subset_univ _) (inc hT)⟩,ft⟩
 apply (Nat.cast_le.mpr ((card_le_card sub).trans (Draw.rows_bound _))).trans
 rw [Nat.cast_mul]
 exact mul_le_mul_of_nonneg_right (hit_le _ _) (Nat.cast_nonneg _)
theorem local_loss {y:Lists n k t r} (inc:Q⊆available V y)
 (near:close J V x z) (hv:v∈G \ V)
 (lim:Limit H m V (fringe G V x z) y):
 H*((adjacent (covered t Q) (sample x z) v).card:ℝ)≤
   (H:ℝ)*J+m*(b k t:ℝ) := by
 let W := fringe G V x z v
 have sub:adjacent (covered t Q) (sample x z) v⊆
  adjacent V (sample x z) v∪(W∩covered t Q) := by
  intro f hf
  obtain ⟨inQ,atV⟩ := mem_inter.mp hf
  by_cases h:f∈V
  ·exact mem_union_left _ (mem_inter.mpr ⟨h,atV⟩)
  have fw:f∈W := by
   unfold W fringe
   rw [if_pos hv]
   exact mem_sdiff.mpr ⟨atV,h⟩
  exact mem_union_right _ (mem_inter.mpr ⟨fw,inQ⟩)
 have sz := ((card_le_card sub).trans (card_union_le _ _)).trans
  (Nat.add_le_add (near v) (le_refl _))
 apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sz) (Nat.cast_nonneg _)).trans
 rw [Nat.cast_add,mul_add]
 apply add_le_add le_rfl
 apply (mul_le_mul_of_nonneg_left (secondary inc W) (Nat.cast_nonneg _)).trans
 rw [←mul_assoc]
 exact mul_le_mul_of_nonneg_right (lim v) (Nat.cast_nonneg _)
end
end Designs.Repair
end
end
section
section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Family n t} {Q:Family n k} {v:Face n t}
variable {x:Lists n k t m} {z:Bits n t m} {a:ℝ} {C J H:ℕ}
theorem loss_count (pair:Codegrees C x z) (nv:v∉W):
 (star (live z) (block x) v).card≤
   (star (remove (live z) (block x) W) (block x) v).card+
     (adjacent W (sample x z) v).card*C := by
 let A := adjacent W (sample x z) v
 let R := remove (live z) (block x) W
 let D (f:Face n t) := joint (live z) (block x) v f
 have sub:star (live z) (block x) v⊆star R (block x) v∪A.biUnion D := by
  intro i hi
  obtain ⟨alive,atv⟩ := mem_filter.mp hi
  by_cases ok:∀f∈W,¬f.val⊆(block x i).val
  ·exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨alive,ok⟩,atv⟩)
  push Not at ok
  obtain ⟨f,hf,h⟩ := ok
  have mem:f∈A := mem_inter.mpr ⟨hf,cover_mem.mpr
   ⟨_,mem_filter.mpr ⟨block_mem alive,atv⟩,h⟩⟩
  exact mem_union_right _ (mem_biUnion.mpr ⟨f,mem,mem_filter.mpr ⟨hi,h⟩⟩)
 have bound (f) (hf:f∈A):(D f).card≤C := by
  have p := pair v f (fun eq=>nv (eq.symm▸(mem_inter.mp hf).1))
  rw [count_joint] at p
  exact Nat.cast_le.mp p
 apply ((card_le_card sub).trans (card_union_le _ _)).trans
 apply Nat.add_le_add_left
 apply card_biUnion_le.trans
 simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum bound
theorem debit_limit {y:Lists n k t r} (inc:Q⊆available V y)
 (near:close J V x z) (hv:v∈G \ V)
 (lim:Limit H m V (fringe G V x z) y)
 (long:H*J≤ m) (ht:t≤k)
 {ε:ℝ} (wide:8*(C:ℝ)≤ε*H) (ph:0<H):
 ((adjacent (covered t Q) (sample x z) v).card:ℝ)*C≤ε/2*((m:ℝ)*b k t/2) := by
 have bound := local_loss inc near hv lim
 have bp:(1:ℝ)≤b k t := by exact_mod_cast (Nat.choose_pos ht:1≤b k t)
 have le:(H:ℝ)*J≤ m := by exact_mod_cast long
 have pay := mul_le_mul_of_nonneg_left bp (Nat.cast_nonneg (α := ℝ) m)
 let s := (adjacent (covered t Q) (sample x z) v).card
 have le':H*(s:ℝ)≤2*((m:ℝ)*b k t) := by unfold s;linarith only [bound,le,pay]
 apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr ph:0<(H:ℝ))).mp
 have h := mul_le_mul_of_nonneg_right le' (Nat.cast_nonneg (α := ℝ) C)
 have z' := mul_le_mul_of_nonneg_right wide
  (show (0:ℝ)≤(m:ℝ)*b k t from by positivity)
 unfold s at h
 linarith only [h,z']
end
end Designs.Repair
end
end
section
section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Family n t} {Q:Family n k} {v:Face n t}
variable {ι:Type} {E:Finset ι} {p:ι→Face n k}
 {C J H Y:ℕ} {X:Family n k} {D ε a:ℝ}
structure Regular (C:ℕ) (ε D:ℝ) (G:Family n t) (F X:Family n k)
 (E:Finset ι) (p:ι→Face n k):Prop where
 good:∀i∈E,p i∈legal G F
 present:∀i∈E,p i∈X
 low:∀v∈G,(1-ε)*D≤(star E p v).card
 high:∀v∈G,((star E p v).card:ℝ)≤(1+ε)*D
 pairs:∀v f:Face n t,v≠f→(joint E p v f).card≤C
def MatchLaw (k t:ℕ) :=
 ∀C Y:ℕ,1≤Y→∃ε D₀:ℝ,0<ε∧∀(n:ℕ) (G:Family n t) (F X:Family n k),
  ∀(ι:Type) (E:Finset ι) (p:ι→Face n k) (D:ℝ),
   D₀≤D→Regular C ε D G F X E p→Leftovers Y G F X
theorem removed_good {i:ι} (ok:∀j∈E,p j∈legal G F)
 (hi:i∈remove E p W):p i∈legal (G \ W) F := by
 obtain ⟨he,h⟩ := mem_filter.mp hi
 obtain ⟨h1,h2⟩ := (mem_filter.mp (ok i he)).2
 exact mem_filter.mpr ⟨mem_univ _,h1,fun e sub=>
  mem_sdiff.mpr ⟨h2 e sub,fun hw=>h e hw sub⟩⟩
theorem scale_tolerance (pos:0<ε):∃a:ℝ,0<a∧exp a≤1+ε∧
 1-ε/2≤exp (-a) := by
 refine ⟨log (1+ε/2),log_pos (by linarith),?_,?_⟩
 ·rw [exp_log (by positivity)];linarith
 have h := add_one_le_exp (-log (1+ε/2))
 have u := log_le_sub_one_of_pos (show 0<1+ε/2 by positivity)
 linarith
theorem regular_after {x:Lists n k t m} {z:Bits n t m} {y:Lists n k t r}
 (ht:t≤k) (pa:0<a) (up:exp a≤1+ε) (down:1-ε/2≤exp (-a))
 (ph:0<H) (wide:8*(C:ℝ)≤ε*H) (long:H*J≤ m)
 (ok:sample x z⊆legal G F) (inc:sample x z⊆X)
 (control:Control G L C J a x z)
 (served:atypical G a x z⊆covered t Q) (use:Q⊆available (atypical G a x z) y)
 (lim:Limit H m (atypical G a x z) (fringe G (atypical G a x z) x z) y):
 Regular C ε ((m:ℝ)*b k t/2) (G \ covered t Q) F X
  (remove (live z) (block x) (covered t Q)) (block x) := by
 have sub:G \ covered t Q⊆G \ atypical G a x z :=
  sdiff_subset_sdiff (Subset.refl _) served
 have d:(0:ℝ)≤(m:ℝ)*b k t/2 := by positivity
 refine ⟨fun _ hi=>removed_good (fun _ hj=>ok (block_mem hj)) hi,
  fun _ hi=>inc (block_mem (mem_filter.mp hi).1),?_,?_,?_⟩
 ·intro v hv
  obtain ⟨h,no⟩ := mem_sdiff.mp (sub hv)
  have lo := (mul_le_mul_of_nonneg_right down d).trans (typical pa h no).1.le
  have le := loss_count control.pairs (mem_sdiff.mp hv).2
  have pay := debit_limit use control.neighbors (sub hv) lim long ht wide ph
  rw [count_star] at lo
  have bound := Nat.cast_le (α := ℝ) |>.mpr le
  rw [Nat.cast_add,Nat.cast_mul] at bound
  linarith only [lo,bound,pay]
 ·intro v hv
  obtain ⟨h,no⟩ := mem_sdiff.mp (sub hv)
  have hi := (typical pa h no).2.le.trans (mul_le_mul_of_nonneg_right up d)
  rw [count_star] at hi
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))).trans hi
 intro v f ne
 have b := control.pairs v f ne
 rw [count_joint,Nat.cast_le] at b
 exact (card_le_card (filter_subset_filter _ (filter_subset_filter _ (filter_subset _ _)))).trans b
end
end Designs.Repair
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
def rows (t:ℕ) (u:ι→Face n k) (i:ι):Family n t :=
 univ.filter fun v=>v.val⊆(u i).val
def zone (E:Finset ι) (u:ι→Face n k) (W:Family n t) :=
 W.biUnion (star E u)
def neighbors (t:ℕ) (E:Finset ι) (u:ι→Face n k) (i:ι) :=
 zone E u (rows t u i)
theorem num_rows (t:ℕ) (u:ι→Face n k) (i:ι):
 (rows t u i).card=b k t := Thin.touches_all (u i)
theorem mem_rows:v∈rows t u i↔v.val⊆(u i).val := by simp [rows]
theorem mem_star:i∈star E u v↔i∈E∧v∈rows t u i := by
 simp only [Repair.star,mem_filter,mem_rows]
theorem mem_zone:i∈zone E u W↔i∈E∧∃v∈W,v∈rows t u i := by
 constructor
 ·intro h
  obtain ⟨v,hv,hi⟩ := mem_biUnion.mp h
  exact ⟨(mem_star.mp hi).1,v,hv,(mem_star.mp hi).2⟩
 rintro ⟨hi,v,hv,h⟩
 exact mem_biUnion.mpr ⟨v,hv,mem_star.mpr ⟨hi,h⟩⟩
theorem zone_sub (E:Finset ι) (u:ι→Face n k) (W:Family n t):
 zone E u W⊆E := fun _ h=>(mem_zone.mp h).1
theorem zone_mono {W':Family n t} (sub:W⊆W'):zone E u W⊆zone E u W' :=
 fun i h=>by
  obtain ⟨v,hv,hi⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨v,sub hv,hi⟩
theorem symmetry (hi:i∈E) (h:j∈neighbors t E u i):i∈neighbors t E u j := by
 obtain ⟨_,v,hv,hj⟩ := mem_zone.mp h
 exact mem_zone.mpr ⟨hi,v,hj,hv⟩
theorem legal_rows (reg:Regular C ε D G F X E u) (hi:i∈E):rows t u i⊆G :=
 fun _ h=>(mem_filter.mp (reg.good i hi)).2.2 _ (mem_rows.mp h)
theorem zone_incidence (E:Finset ι) (u:ι→Face n k) (W:Family n t):
 ∑v∈W,(star E u v).card≤(zone E u W).card*b k t := by
 have row (v) (hv:v∈W):star E u v=(zone E u W).filter fun i=>v∈rows t u i := by
  ext i
  rw [mem_filter,mem_star]
  exact ⟨fun ⟨he,h⟩=>⟨mem_zone.mpr ⟨he,v,hv,h⟩,h⟩,
   fun ⟨hz,h⟩=>⟨(mem_zone.mp hz).1,h⟩⟩
 rw [sum_congr rfl (fun v hv=>congrArg Finset.card (row v hv))]
 simp only [card_filter]
 rw [sum_comm]
 refine le_trans (b := ∑_∈zone E u W,b k t) ?_ ?_
 ·apply sum_le_sum
  intro i _
  rw [←card_filter]
  exact (card_le_card (show (W.filter fun v=>v∈rows t u i)⊆rows t u i from fun _ h=>(mem_filter.mp h).2)).trans_eq (num_rows t u i)
 rw [sum_const,Nat.nsmul_eq_mul]
end
end Designs.Round
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
theorem shared (reg:Regular C ε D G F X E u) (nv:v∉W):
 (star E u v∩zone E u W).card≤W.card*C := by
 have sub:star E u v∩zone E u W⊆W.biUnion fun f=>joint E u v f := by
  intro i hi
  obtain ⟨hv,hw⟩ := mem_inter.mp hi
  obtain ⟨_,f,hf,h⟩ := mem_zone.mp hw
  exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨hv,mem_rows.mp h⟩⟩
 apply ((card_le_card sub).trans card_biUnion_le).trans
 apply (sum_le_sum fun f hf=>reg.pairs v f (fun h=>nv (h.symm▸hf))).trans_eq
 rw [sum_const,Nat.nsmul_eq_mul]
theorem overcount (reg:Regular C ε D G F X E u) (W:Family n t):
 ∑v∈W,(star E u v).card≤(zone E u W).card+W.card^2*C := by
 induction W using Finset.induction_on with
 | empty=>simp [zone]
 | @insert v W nv ih=>
   have le := shared reg nv
   have eq := card_union_add_card_inter (star E u v) (zone E u W)
   have add:zone E u (insert v W)=star E u v∪zone E u W := biUnion_insert
   rw [sum_insert nv,add,card_insert_of_notMem nv]
   have cmp:W.card^2*C+W.card*C≤(W.card+1)^2*C := by
    rw [←Nat.add_mul]
    apply Nat.mul_le_mul_right
    nlinarith
   omega
theorem zone_upper (reg:Regular C ε D G F X E u) (sub:W⊆G):
 ((zone E u W).card:ℝ)≤W.card*((1+ε)*D) := by
 have high := sum_le_sum fun v (h:v∈W)=>reg.high v (sub h)
 rw [sum_const,nsmul_eq_mul,←Nat.cast_sum] at high
 exact (Nat.cast_le.mpr card_biUnion_le).trans high
theorem zone_lower (reg:Regular C ε D G F X E u) (sub:W⊆G):
 (W.card:ℝ)*((1-ε)*D)≤(zone E u W).card*(b k t:ℝ) := by
 have low := sum_le_sum fun v (h:v∈W)=>reg.low v (sub h)
 rw [sum_const,nsmul_eq_mul,←Nat.cast_sum] at low
 apply low.trans
 rw [←Nat.cast_mul]
 exact Nat.cast_le.mpr (zone_incidence _ _ _)
theorem zone_fine (reg:Regular C ε D G F X E u) (sub:W⊆G):
 (W.card:ℝ)*((1-ε)*D)≤(zone E u W).card+(W.card:ℝ)^2*C := by
 have low := sum_le_sum fun v (h:v∈W)=>reg.low v (sub h)
 rw [sum_const,nsmul_eq_mul,←Nat.cast_sum] at low
 apply low.trans
 exact_mod_cast overcount reg W
theorem neighbor_size (reg:Regular C ε D G F X E u)
 (pos:0≤D) (small:ε≤1) (hi:i∈E):
 ((neighbors t E u i).card:ℝ)≤2*b k t*D := by
 apply (zone_upper reg (legal_rows reg hi)).trans
 rw [num_rows]
 have le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
  (show 1+ε≤2 by linarith) pos) (Nat.cast_nonneg (α := ℝ) (b k t))
 linarith only [le]
end
end Designs.Round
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
namespace Designs.Coin
open Finset Real
open scoped Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p β:ℝ}
variable {f:Finset α→ℝ} {c:α→ℝ}
variable {V:Finset α} {d a z:ℝ}
def LocalChange (V:Finset α) (d:ℝ) (f:Finset α→ℝ) :=
 ∀x D,|f (insert x D)-f D| ≤ if x∈V then d else 0
theorem moment (hp:0≤p) (hp':p≤1) (sub:V⊆A)
 (h:LocalChange V d f) (scale: |a| *d≤1):
 mean A p (fun D=>exp (a*f D))≤
  exp (a*mean A p f+V.card*(p*(|a| *d)^2)) := by
 let c := fun x=>if x∈V then |a| *d else 0
 have le:Changes A c (fun D=>a*f D) := by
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
theorem one_side (hp:0≤p) (hp':p≤1) (sub:V⊆A)
 (h:LocalChange V d f) (scale: |a| *d≤1) (z:ℝ):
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
theorem two_sides (hp:0≤p) (hp':p≤1) (sub:V⊆A)
 (h:LocalChange V d f) (pa:0≤a) (scale:a*d≤1) (z:ℝ):
 pr A p (fun D=>z≤ |f D-mean A p f|)≤
  2*exp (V.card*(p*(a*d)^2)-a*z) := by
 let P := fun (b:Bool) D=>a*z≤(if b then a else -a)*(f D-mean A p f)
 have each (b) (_:b∈univ):
  pr A p (P b)≤exp (V.card*(p*(a*d)^2)-a*z) := by
  have eq: |if b then a else -a| =a := by cases b<;>simp [abs_of_nonneg pa]
  have t := one_side (a := if b then a else -a) hp hp' sub h (by rw [eq];exact scale) (a*z)
  rw [eq] at t
  exact t
 apply (pr_union_le hp hp' univ P ?_).trans
 ·apply (sum_le_sum each).trans_eq
  simp
 intro D _ e
 by_cases neg:0≤f D-mean A p f
 ·rw [abs_of_nonneg neg] at e
  exact ⟨true,mem_univ _,mul_le_mul_of_nonneg_left e pa⟩
 rw [abs_of_neg (lt_of_not_ge neg)] at e
 exact ⟨false,mem_univ _,by simpa only [P,Bool.false_eq_true,ite_false,neg_mul,mul_neg] using mul_le_mul_of_nonneg_left e pa⟩
end
end Designs.Coin
end
end
section
section
namespace Designs.Local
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
theorem step_of_test (i:ι)
 (small:pr A p (fun D=>P i D∧avoid P S D)≤
   (1-exp (-β))*pr A p (avoid P S)):
 Step A p β P S i := by
 have eq := pr_split A p (avoid P S) (P i)
 have a:(fun D=>avoid P S D∧P i D)=(fun D=>P i D∧avoid P S D) :=
  funext fun _=>propext and_comm
 have b:(fun D=>avoid P S D∧¬P i D)=avoid P (insert i S) :=
  funext fun _=>by simp [avoid,and_comm]
 rw [a,b] at eq
 unfold Step
 apply (mul_le_mul_iff_right₀ (exp_pos (-β))).mp
 rw [←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul]
 linarith only [eq,small]
theorem add_events (sub:S⊆T)
 (step:∀U,U⊂T→∀i∈T,i∉U→Step A p β P U i):
 pr A p (avoid P S)≤exp (β*((T \ S).card:ℝ))*pr A p (avoid P T) := by
 induction T using Finset.strongInductionOn with
 | _ T ih=>
   by_cases eq:S=T
   ·subst T;simp
   obtain ⟨i,hi,out⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
   have lt := erase_ssubset hi
   have inc := subset_erase.mpr ⟨sub,out⟩
   have pay := ih _ lt inc fun U u j hj nj=>
    step U (ssubset_trans u lt) j (mem_of_mem_erase hj) nj
   have one := step _ lt i hi (notMem_erase _ _)
   unfold Step at one
   rw [insert_erase hi] at one
   apply pay.trans
   apply (mul_le_mul_of_nonneg_left one (exp_pos _).le).trans_eq
   have sz:(T \ S).card=(T.erase i \ S).card+1 := by
    rw [card_sdiff_of_subset sub,card_sdiff_of_subset inc,card_erase_of_mem hi]
    have := card_le_card inc
    rw [card_erase_of_mem hi] at this
    have := card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
    omega
   rw [←mul_assoc,←exp_add,sz,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
end
end Designs.Local
end
end
section
section
namespace Designs.Local
open Finset Real
open scoped Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p β:ℝ}
def Uses (f:Finset α→Prop) (V:Finset α) :=
 ∀a∉V,∀D,f (insert a D)↔f D
variable {R:ι→Finset α} {u₀:ℝ}
structure Budget (I:Finset ι) (P:ι→Finset α→Prop) (R:ι→Finset α)
 (β u₀:ℝ):Prop where
 nonneg:0≤β
 support:∀i∈I,Uses (P i) (R i)
 cost:∀a,β*((I.filter fun i=>a∈R i).card:ℝ)≤u₀
def near (I:Finset ι) (R:ι→Finset α) (V:Finset α) :=
 V.biUnion fun a=>I.filter fun i=>a∈R i
theorem Budget.price (h:Budget I P R β u₀) (V:Finset α):
 β*((near I R V).card:ℝ)≤u₀*V.card := by
 apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_biUnion_le
  (s := V) (t := fun a=>I.filter fun i=>a∈R i))) h.nonneg).trans
 rw [Nat.cast_sum,mul_sum]
 apply (sum_le_sum fun a _=>h.cost a).trans_eq
 rw [sum_const,nsmul_eq_mul,mul_comm]
theorem Budget.independent (h:Budget I P R β u₀) (A:Finset α) (p:ℝ)
 (sub:S⊆I) {f:Finset α→Prop} {V:Finset α} (u:Uses f V):
 pr A p (fun D=>f D∧avoid P (S \ near I R V) D)=
  pr A p f*pr A p (avoid P (S \ near I R V)) := by
 apply pr_independent
 intro a _
 by_cases ha:a∈V
 ·right
  have free (i) (hi:i∈S \ near I R V):∀D,P i (insert a D)↔P i D := by
   obtain ⟨hs,no⟩ := mem_sdiff.mp hi
   exact h.support i (sub hs) a (fun yes=>
    no (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨sub hs,yes⟩⟩))
  intro D
  exact ⟨fun g i hi b=>g i hi ((free i hi D).mpr b),
   fun g i hi b=>g i hi ((free i hi D).mp b)⟩
 exact Or.inl (u _ ha)
theorem Budget.test (h:Budget I P R β u₀) (hp:0≤p) (hp':p≤1)
 (sub:S⊆I) (step:∀U,U⊂S→∀i∈S,i∉U→Step A p β P U i)
 {f:Finset α→Prop} {V:Finset α} (u:Uses f V):
 pr A p (fun D=>f D∧avoid P S D)≤
  pr A p f*exp (u₀*V.card)*pr A p (avoid P S) := by
 let T := S \ near I R V
 have cost:β*((S \ T).card:ℝ)≤u₀*V.card := by
  have inc:S \ T⊆near I R V := by
   intro i hi
   obtain ⟨hs,no⟩ := mem_sdiff.mp hi
   exact Classical.byContradiction fun bad=>no (mem_sdiff.mpr ⟨hs,bad⟩)
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inc)) h.nonneg).trans
   (h.price V)
 have le := add_events (show T⊆S from sdiff_subset) step
 apply (pr_mono hp hp' (g := fun D=>f D∧avoid P T D)
  (fun _ _ hf=>⟨hf.1,fun i hi=>hf.2 i (mem_sdiff.mp hi).1⟩)).trans
 rw [h.independent A p sub u,mul_assoc]
 apply mul_le_mul_of_nonneg_left _ (pr_nonneg hp hp' _ _)
 exact le.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr cost) (pr_nonneg hp hp' _ _))
end
end Designs.Local
end
end
section
section
namespace Designs.Local
open Finset Real
open scoped Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p β:ℝ}
variable {R:ι→Finset α} {u₀:ℝ}
structure Admissible (A:Finset α) (p β u₀:ℝ) (I:Finset ι)
 (P:ι→Finset α→Prop) (R:ι→Finset α):Prop
 extends Budget I P R β u₀ where
 rate:0≤p
 prob:p≤1
 small:∀i∈I,pr A p (P i)*exp (u₀*(R i).card)≤1-exp (-β)
theorem Admissible.step (h:Admissible A p β u₀ I P R)
 (sub:S⊆I) (i:ι) (hi:i∈I) (_out:i∉S):
 Step A p β P S i := by
 induction S using Finset.strongInductionOn generalizing i with
 | _ S ih=>
   apply step_of_test
   apply (h.toBudget.test h.rate h.prob sub _ (h.support i hi)).trans
   ·exact mul_le_mul_of_nonneg_right (h.small _ hi) (pr_nonneg h.rate h.prob _ _)
   exact fun U u j hj nj=>ih U u ((Finset.ssubset_iff_subset_ne.mp u).1.trans sub)
    _ (sub hj) nj
theorem Admissible.positive (h:Admissible A p β u₀ I P R):
 0<pr A p (avoid P I) := by
 have cmp := add_events (empty_subset I)
  (fun _ u i hi out=>h.step (Finset.ssubset_iff_subset_ne.mp u).1 i hi out)
 have a:avoid P ∅ =fun _=>True := funext fun _=>by simp [avoid]
 rw [a,pr_true] at cmp
 exact pos_of_mul_pos_right (zero_lt_one.trans_le cmp) (exp_pos _).le
theorem Admissible.conditional (h:Admissible A p β u₀ I P R)
 {f:Finset α→Prop} {V:Finset α} (u:Uses f V):
 pr A p (fun D=>f D∧avoid P I D)/pr A p (avoid P I)≤
  pr A p f*exp (u₀*V.card) := by
 rw [div_le_iff₀ h.positive]
 exact h.toBudget.test h.rate h.prob (Subset.refl _)
  (fun _ s i hi out=>h.step (Finset.ssubset_iff_subset_ne.mp s).1 i hi out) u
theorem price_lower (p:0≤β) (b:β≤1):β/2≤1-exp (-β) := by
 have h := mul_le_mul_of_nonneg_right (add_one_le_exp β) (exp_pos (-β)).le
 rw [←exp_add,add_neg_cancel,exp_zero] at h
 have cmp := mul_le_mul_of_nonneg_left (sub_nonneg.mpr b) p
 apply (mul_le_mul_iff_right₀ (show 0<β+1 by positivity)).mp
 linarith only [h,cmp]
end
end Designs.Local
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
def other (E:Finset ι) (u:ι→Face n k) (v:Face n t) (i:ι) :=
 zone E u ((rows t u i).erase v)
def support (E:Finset ι) (u:ι→Face n k) (v:Face n t) :=
 (star E u v).biUnion (neighbors t E u)
def retained (E:Finset ι) (u:ι→Face n k) (v:Face n t) (A:Finset ι) :=
 (star E u v).filter fun i=>Disjoint (other E u v i) A
def score (E:Finset ι) (u:ι→Face n k) (v:Face n t) (A:Finset ι):ℝ :=
 (retained E u v A).card
theorem support_sub (E:Finset ι) (u:ι→Face n k) (v:Face n t):
 support E u v⊆E := by
 intro a h
 obtain ⟨i,_,ha⟩ := mem_biUnion.mp h
 exact zone_sub _ _ _ ha
theorem support_size (reg:Regular C ε D G F X E u)
 (pos:0≤D) (small:ε≤1) (hv:v∈G):
 ((support E u v).card:ℝ)≤4*b k t*D^2 := by
 have bnd := sum_le_sum fun i (hi:i∈star E u v)=>
  neighbor_size reg pos small (mem_star.mp hi).1
 rw [sum_const,nsmul_eq_mul,←Nat.cast_sum] at bnd
 apply ((Nat.cast_le.mpr card_biUnion_le).trans bnd).trans
 have hi := (reg.high v hv).trans (mul_le_mul_of_nonneg_right
  (show 1+ε≤2 by linarith) pos)
 exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq (by ring)
theorem influences {a:ι} (h:a∈support E u v):
 v∈(neighbors t E u a).biUnion (rows t u) := by
 obtain ⟨i,hi,ha⟩ := mem_biUnion.mp h
 obtain ⟨ie,hv⟩ := mem_star.mp hi
 exact mem_biUnion.mpr ⟨i,symmetry ie ha,hv⟩
theorem inverse_size (reg:Regular C ε D G F X E u)
 (pos:0≤D) (small:ε≤1) (a:ι):
 ((G.filter fun v=>a∈support E u v).card:ℝ)≤2*(b k t:ℝ)^2*D := by
 by_cases ha:a∈E
 ·have sub:(G.filter fun v=>a∈support E u v)⊆
   (neighbors t E u a).biUnion (rows t u) :=
   fun _ h=>influences (mem_filter.mp h).2
  have le := (card_le_card sub).trans card_biUnion_le
  simp only [num_rows,sum_const,Nat.nsmul_eq_mul] at le
  apply (Nat.cast_le.mpr le).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right (neighbor_size reg pos small ha) (Nat.cast_nonneg _)).trans_eq
  ring
 have empty:(G.filter fun v=>a∈support E u v)= ∅ :=
  eq_empty_of_forall_notMem fun v h=>ha (support_sub _ _ _ (mem_filter.mp h).2)
 rw [empty,card_empty,Nat.cast_zero]
 positivity
theorem independent (out:i∉support E u v) (A:Finset ι):
 retained E u v (insert i A)=retained E u v A := by
 apply filter_congr
 intro j hj
 have no:i∉other E u v j := fun h=>
  out (mem_biUnion.mpr ⟨j,hj,zone_mono (erase_subset _ _) h⟩)
 rw [disjoint_insert_right,and_iff_right no]
end
end Designs.Round
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
theorem loss (reg:Regular C ε D G F X E u)
 (v:Face n t) (a:ι) (A:Finset ι):
 (retained E u v A \ retained E u v (insert a A)).card≤b k t*C := by
 let W := (rows t u a).erase v
 have sub:retained E u v A \ retained E u v (insert a A)⊆star E u v∩zone E u W := by
  intro i hi
  obtain ⟨keep,bad⟩ := mem_sdiff.mp hi
  obtain ⟨h,free⟩ := mem_filter.mp keep
  have mem:a∈other E u v i := by
   by_contra no
   exact bad (mem_filter.mpr ⟨h,disjoint_insert_right.mpr ⟨no,free⟩⟩)
  obtain ⟨_,f,hf,fa⟩ := mem_zone.mp mem
  obtain ⟨ne,fi⟩ := mem_erase.mp hf
  exact mem_inter.mpr ⟨h,mem_zone.mpr
   ⟨(mem_star.mp h).1,f,mem_erase.mpr ⟨ne,fa⟩,fi⟩⟩
 apply ((card_le_card sub).trans (shared reg (notMem_erase v _))).trans
 exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans_eq (num_rows t u a))
theorem score_changes (reg:Regular C ε D G F X E u) (v:Face n t):
 Coin.LocalChange (support E u v) ((b k t:ℝ)*C) (score E u v) := by
 intro a A
 unfold score
 split
 ·have sub:retained E u v (insert a A)⊆retained E u v A := by
   intro i h
   obtain ⟨h₁,h₂⟩ := mem_filter.mp h
   exact mem_filter.mpr ⟨h₁,(disjoint_insert_right.mp h₂).2⟩
  have le := loss reg v a A
  rw [card_sdiff_of_subset sub] at le
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (card_le_card sub))),neg_sub,
   ←Nat.cast_sub (card_le_card sub),←Nat.cast_mul,Nat.cast_le]
  exact le
 rename_i h
 rw [independent h,sub_self,abs_zero]
theorem score_tail (reg:Regular C ε D G F X E u)
 (pos:0≤D) (small:ε≤1) (hv:v∈G) (hp:0≤p) (hp':p≤1)
 {a:ℝ} (pa:0≤a) (scale:a*((b k t:ℝ)*C)≤1) (z:ℝ):
 pr E p (fun A=>z≤ |score E u v A-Coin.mean E p (score E u v)|)≤
  2*exp (4*b k t*D^2*(p*(a*((b k t:ℝ)*C))^2)-a*z) := by
 apply (Coin.two_sides hp hp' (support_sub E u v) (score_changes reg v) pa scale z).trans
 exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub
  (mul_le_mul_of_nonneg_right (support_size reg pos small hv) (by positivity))
  le_rfl)) (by norm_num)
end
end Designs.Round
end
end
section
section
namespace Designs.Round
open Finset Repair Real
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
theorem absent (p:ℝ) (sub:A⊆E):
 pr E p (fun S=>Disjoint A S)=(1-p)^A.card := by
 induction A using Finset.induction_on with
 | empty=>simp
 | @insert i A hi ih=>
   obtain ⟨mem,sub⟩ := insert_subset_iff.mp sub
   have one:pr E p (fun S=>i∉S)=1-p :=
    (pr_compl E p (fun S=>i∈S)).trans (by rw [present p mem])
   simp only [disjoint_insert_left,card_insert_of_notMem hi,pow_succ']
   rw [pr_independent E p (fun S=>i∉S) (fun S=>Disjoint A S) ?_,one,ih sub]
   intro x _
   by_cases h:x=i
   ·exact Or.inr fun D=>by simp [h,disjoint_insert_right,hi]
   exact Or.inl fun D=>by simp [Ne.symm h]
theorem pair_prob (p:ℝ) (hi:i∈E) (hj:j∈E) (ne:i≠j):
 pr E p (fun A=>i∈A∧j∈A)=p^2 := by
 rw [pr_independent E p (fun A=>i∈A) (fun A=>j∈A) ?_,
  present p hi,present p hj,sq]
 intro a _
 by_cases h:i=a
 ·exact Or.inr fun _=>by simp [←h,Ne.symm ne]
 exact Or.inl fun _=>by simp [h]
theorem expectation (E:Finset ι) (u:ι→Face n k) (v:Face n t) (p:ℝ):
 Coin.mean E p (score E u v)=∑i∈star E u v,(1-p)^(other E u v i).card := by
 let h (i:ι) (A:Finset ι):ℝ := if Disjoint (other E u v i) A then 1 else 0
 have eq:score E u v=fun A=>∑i∈star E u v,h i A := by
  funext A
  unfold score retained h
  rw [sum_boole]
 rw [eq,Coin.expectation_sum]
 apply sum_congr rfl
 intro i _
 unfold h
 rw [Coin.indicator]
 exact absent p (zone_sub _ _ _)
theorem miss_exp (hp:p≤1) (r:ℕ):(1-p)^r≤exp (-(r:ℝ)*p) := by
 have cmp:1-p≤exp (-p) := by linarith [add_one_le_exp (-p)]
 apply (pow_le_pow_left₀ (sub_nonneg.mpr hp) cmp r).trans_eq
 rw [←exp_nat_mul,mul_neg,neg_mul]
theorem miss_bounds (hp:0≤p) (hp':p≤1) (r:ℕ) (small:(r:ℝ)*p≤1):
 |(1-p)^r-(1-r*p)| ≤((r:ℝ)*p)^2 := by
 have h := one_add_mul_le_pow (show (-2:ℝ)≤ -p by linarith) r
 rw [←sub_eq_add_neg,mul_neg,←sub_eq_add_neg] at h
 rw [abs_of_nonneg (sub_nonneg.mpr h)]
 have cmp := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := -((r:ℝ)*p))
  (by rw [abs_neg,abs_of_nonneg (by positivity)];exact small))).2
 have upper := miss_exp hp' r
 rw [neg_mul] at upper
 linarith only [cmp,upper]
end
end Designs.Round
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
def factor (B θ:ℝ) := 1-(B-1)*θ
structure Scale (C:ℕ) (B D ε θ δ p:ℝ):Prop where
 width:1≤B
 positive:0<D
 tolerance:0≤ε
 small:ε≤1/2
 step:0<θ
 slack:θ≤δ
 width_step:2*B*θ≤1
 degree:(C:ℝ)≤δ*D
 rate:0≤p
 prob:p≤1
 eq:p*D=θ
variable {B:ℝ}
theorem Scale.loss (s:Scale C B D ε θ δ p) {r:ℕ}
 (lo:(B-1)*((1-ε)*D)≤(r:ℝ)+(B-1)^2*C)
 (hi:(r:ℝ)≤(B-1)*((1+ε)*D)):
 |(r:ℝ)*p-(B-1)*θ| ≤B*ε*θ+B^2*δ*θ∧(r:ℝ)*p≤2*B*θ := by
 have bp := s.width
 have pp := s.rate
 have ep := s.tolerance
 have dp := s.positive
 have de := s.step.le.trans s.slack
 have th := s.step
 have upper:(r:ℝ)*p≤(B-1)*((1+ε)*θ) := by
  rw [←s.eq]
  linarith only [mul_le_mul_of_nonneg_right hi pp]
 have charge:(B-1)^2*C*p≤B^2*δ*θ := by
  have h := mul_le_mul (pow_le_pow_left₀ (by linarith:0≤B-1)
   (by linarith:B-1≤B) 2) s.degree (Nat.cast_nonneg _) (sq_nonneg _)
  rw [←s.eq]
  linarith only [mul_le_mul_of_nonneg_right h pp]
 have lower:(B-1)*((1-ε)*θ)≤(r:ℝ)*p+(B-1)^2*C*p := by
  rw [←s.eq]
  linarith only [mul_le_mul_of_nonneg_right lo pp]
 have err:0≤ε*θ := mul_nonneg ep th.le
 have err':0≤B^2*δ*θ := by positivity
 constructor
 ·rw [abs_le]
  constructor<;>linarith only [lower,charge,upper,err,err']
 have bound := mul_le_mul_of_nonneg_right (mul_le_mul
  (show B-1≤B by linarith) (show 1+ε≤2 by linarith [s.small])
  (by linarith) (by linarith)) th.le
 linarith only [bound,upper]
theorem Scale.miss (s:Scale C B D ε θ δ p) {r:ℕ}
 (lo:(B-1)*((1-ε)*D)≤(r:ℝ)+(B-1)^2*C)
 (hi:(r:ℝ)≤(B-1)*((1+ε)*D)):
 |(1-p)^r-factor B θ| ≤5*B^2*(ε+δ)*θ := by
 obtain ⟨err,le⟩ := s.loss lo hi
 have h := miss_bounds s.rate s.prob r (le.trans s.width_step)
 have th := s.step.le
 have bound := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) s.rate) le 2
 have sq := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s.slack th) (sq_nonneg B)
 have high := mul_le_mul_of_nonneg_right (show B≤5*B^2 by nlinarith [s.width])
  (mul_nonneg s.tolerance th)
 unfold factor
 rw [abs_le]
 obtain ⟨u,v⟩ := abs_le.mp err
 obtain ⟨x,y⟩ := abs_le.mp h
 constructor<;>linarith only [u,v,x,y,bound,sq,high]
end
end Designs.Round
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
variable {B:ℝ}
def nextError (B ε θ δ:ℝ) := ε+24*B^2*(ε+δ)*θ
theorem Scale.factor_le (s:Scale C B D ε θ δ p):
 1/2≤factor B θ∧factor B θ≤1 := by
 unfold factor
 have b := s.width_step
 have z := mul_nonneg (sub_nonneg.mpr s.width) s.step.le
 constructor<;>linarith [s.step]
theorem Scale.advance (s:Scale C B D ε θ δ p)
 {d y μ:ℝ} (lo:(1-ε)*D≤d) (hi:d≤(1+ε)*D)
 (mean: |μ-d*factor B θ| ≤d*(5*B^2*(ε+δ)*θ))
 (err: |y-μ| ≤δ*θ*D):
 |y-factor B θ*D| ≤nextError B ε θ δ*(factor B θ*D) := by
 have b := s.width
 have dp := s.positive
 have ep := s.tolerance
 have th := s.step
 have de := s.step.le.trans s.slack
 have d2:d≤2*D := hi.trans (mul_le_mul_of_nonneg_right
  (show 1+ε≤2 by linarith [s.small]) dp.le)
 have target: |d*factor B θ-factor B θ*D| ≤ε*(factor B θ*D) := by
  have z:0≤factor B θ := (by linarith [s.factor_le.1])
  rw [abs_le]
  constructor<;>linarith only [mul_le_mul_of_nonneg_right lo z,
   mul_le_mul_of_nonneg_right hi z]
 have a := mean.trans (mul_le_mul_of_nonneg_right d2 (by positivity))
 have err': |y-μ| ≤B^2*(ε+δ)*θ*D :=
  err.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
   (by nlinarith [show 1≤B^2 by nlinarith,
     mul_nonneg (show 0≤B^2-1 by nlinarith) de,mul_nonneg (sq_nonneg B) ep]:
     δ≤B^2*(ε+δ)) th.le) dp.le)
 have extra := mul_le_mul_of_nonneg_left s.factor_le.1
  (show (0:ℝ)≤B^2*(ε+δ)*θ*D by positivity)
 obtain ⟨d₁,d₂⟩ := abs_le.mp target
 obtain ⟨a₁,a₂⟩ := abs_le.mp a
 obtain ⟨e₁,e₂⟩ := abs_le.mp err'
 unfold nextError
 have pay := (show (0:ℝ)≤B^2*(ε+δ)*θ*D by positivity)
 rw [abs_le]
 constructor<;>linarith only [d₁,d₂,a₁,a₂,e₁,e₂,pay,extra]
theorem mean_bound (reg:Regular C ε D G F X E u)
 (s:Scale C (b k t) D ε θ δ p) (v:Face n t):
 |Coin.mean E p (score E u v)-(star E u v).card*factor (b k t) θ| ≤
   (star E u v).card*(5*(b k t:ℝ)^2*(ε+δ)*θ) := by
 have one (i) (hi:i∈star E u v):
  |(1-p)^(other E u v i).card-factor (b k t) θ| ≤5*(b k t:ℝ)^2*(ε+δ)*θ := by
  obtain ⟨h,hv⟩ := mem_star.mp hi
  have sub := (erase_subset v _).trans (legal_rows reg h)
  have eq:(((rows t u i).erase v).card:ℝ)=b k t-(1:ℝ) := by
   rw [card_erase_of_mem hv,num_rows,Nat.cast_sub (by exact_mod_cast s.width:1≤b k t),
    Nat.cast_one]
  have lo := zone_fine reg sub
  have up := zone_upper reg sub
  rw [eq] at lo up
  exact s.miss lo up
 rw [expectation,←nsmul_eq_mul,←nsmul_eq_mul,←sum_const,←sum_const,←sum_sub_distrib]
 exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum one)
end
end Designs.Round
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
abbrev Test (ι:Type) (n t:ℕ) := (ι×ι)⊕Face n t
def pairs (t:ℕ) (E:Finset ι) (u:ι→Face n k) :=
 (E ×ˢ E).filter fun z=>z.1≠z.2∧z.2∈neighbors t E u z.1
def tests (E:Finset ι) (u:ι→Face n k) (G:Family n t):Finset (Test ι n t) :=
 (pairs t E u).image Sum.inl∪G.image Sum.inr
def relevant (E:Finset ι) (u:ι→Face n k):Test ι n t→Finset ι
 | .inl z=>{z.1,z.2}
 | .inr v=>support E u v
def bad (E:Finset ι) (u:ι→Face n k) (p z:ℝ):Test ι n t→Finset ι→Prop
 | .inl h=>fun A=>h.1∈A∧h.2∈A
 | .inr v=>fun A=>z≤ |score E u v A-Coin.mean E p (score E u v)|
theorem uses (E:Finset ι) (u:ι→Face n k) (p z:ℝ) (e:Test ι n t):
 Local.Uses (bad E u p z e) (relevant E u e) := by
 intro a h A
 cases e with
 | inl b=>
   have n₁:b.1≠a := fun h'=>h (by simp [relevant,h'])
   have n₂:b.2≠a := fun h'=>h (by simp [relevant,h'])
   simp [bad,n₁,n₂]
 | inr v=>
   simp only [bad,score,independent (show a∉support E u v from h)]
theorem tests_left:Sum.inl (i,j)∈tests E u G↔
 (i∈E∧j∈E)∧i≠j∧j∈neighbors t E u i := by
 simp [tests,pairs]
theorem tests_right:Sum.inr v∈tests E u G↔v∈G := by
 simp [tests]
def conflicts (t:ℕ) (E:Finset ι) (u:ι→Face n k) (a:ι):Finset (Test ι n t) :=
 (pairs t E u |>.filter fun h=>a=h.1∨a=h.2).image Sum.inl
theorem conflict_size (reg:Regular C ε D G F X E u)
 (pos:0≤D) (small:ε≤1) (a:ι):
 ((conflicts t E u a).card:ℝ)≤4*b k t*D := by
 let S := (pairs t E u).filter fun h=>a=h.1∨a=h.2
 apply (Nat.cast_le.mpr (show (conflicts t E u a).card≤S.card from card_image_le)).trans
 by_cases ha:a∈E
 ·let U := neighbors t E u a
  have sub:S⊆U.image (fun i=>(a,i))∪U.image (fun i=>(i,a)) := by
   rintro ⟨i,j⟩ h
   obtain ⟨mem,h⟩ := mem_filter.mp h
   obtain ⟨he,_,ij⟩ := mem_filter.mp mem
   rcases h with h|h
   ·change a=i at h
    subst i
    exact mem_union_left _ (mem_image.mpr ⟨j,ij,rfl⟩)
   change a=j at h
   subst j
   exact mem_union_right _ (mem_image.mpr ⟨i,symmetry (mem_product.mp he).1 ij,rfl⟩)
  have cmp := ((card_le_card sub).trans (card_union_le _ _)).trans
   (Nat.add_le_add card_image_le card_image_le)
  apply (Nat.cast_le.mpr cmp).trans
  rw [Nat.cast_add]
  unfold U
  linarith only [neighbor_size reg pos small ha]
 have no:S= ∅ := by
  apply eq_empty_of_forall_notMem
  intro h hh
  obtain ⟨mem,eq⟩ := mem_filter.mp hh
  obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp mem).1
  exact ha (eq.elim (fun q=>q.symm▸l) (fun q=>q.symm▸r))
 rw [no,card_empty,Nat.cast_zero]
 positivity
end
end Designs.Round
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
def weight (B:ℝ) := 4*B+2*B^2
def price (B θ p:ℝ) := 8*weight B*θ*p
theorem incidence_cost (reg:Regular C ε D G F X E u)
 (pos:0≤D) (small:ε≤1) (a:ι):
 (((tests E u G).filter fun i=>a∈relevant E u i).card:ℝ)≤weight (b k t)*D := by
 let W := G.filter fun v=>a∈support E u v
 have sub:((tests E u G).filter fun i=>a∈relevant E u i)⊆
  conflicts t E u a∪W.image Sum.inr := by
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  rcases mem_union.mp hi with l|r
  ·obtain ⟨z,hz,rfl⟩ := mem_image.mp l
   exact mem_union_left _ (mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,by simpa [relevant] using h⟩,rfl⟩)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp r
  exact mem_union_right _ (mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,h⟩,rfl⟩)
 have cmp := ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add
  (le_refl _) card_image_le)
 apply (Nat.cast_le.mpr cmp).trans
 rw [Nat.cast_add]
 unfold W weight
 linarith only [conflict_size reg pos small a,inverse_size reg pos small a]
theorem charges (reg:Regular C ε D G F X E u)
 (s:Scale C (b k t) D ε θ δ p) (z:ℝ):
 Local.Budget (tests E u G) (bad E u p z) (relevant E u)
  (8*p^2) (price (b k t) θ p) := by
 refine ⟨by positivity,fun i _=>uses E u p z i,fun a=>?_⟩
 apply (mul_le_mul_of_nonneg_left (incidence_cost reg s.positive.le
  (s.small.trans (by norm_num)) a) (by positivity)).trans_eq
 rw [price,←s.eq]
 ring
theorem collision_cost
 (s:Scale C (b k t) D ε θ δ p)
 (cheap:price (b k t) θ p≤p/2) (tiny:8*p^2≤1) (z:ℝ)
 (h:Sum.inl (i,j)∈tests E u G):
 pr E p (bad (t := t) E u p z (.inl (i,j)))*exp (price (b k t) θ p*
  (relevant E u (Sum.inl (i,j):Test ι n t)).card)≤1-exp (-(8*p^2)) := by
 obtain ⟨⟨hi,hj⟩,ne,_⟩ := tests_left.mp h
 have le:0≤price (b k t) θ p := by
  have := s.step
  have := s.rate
  unfold price weight;positivity
 have h:exp (price (b k t) θ p*2)≤4 := by
  have b: |price (b k t) θ p*2| ≤1 := by
   rw [abs_of_nonneg (by positivity)]
   linarith [s.prob]
  have t := (abs_le.mp (abs_exp_sub_one_sub_id_le b)).2
  have q := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at q
  linarith [(abs_le.mp b).2]
 rw [bad,pair_prob p hi hj ne,relevant,card_insert_of_notMem
  (show i∉({j}:Finset ι) by simpa using ne),card_singleton,Nat.cast_add,Nat.cast_one,one_add_one_eq_two]
 apply le_trans _ (Local.price_lower (by positivity) tiny)
 linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg p)]
end
end Designs.Round
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
variable {a B:ℝ}
structure Feasible (C:ℕ) (B D ε θ δ p a:ℝ):Prop extends Scale C B D ε θ δ p where
 tiny:8*p^2≤1
 cheap:price B θ p≤p/2
 tilt:0<a
 range:a*(B*C)≤1
 variance:4*B*(a*(B*C))^2≤a*δ/4
 charge:price B θ p*(4*B)≤a*δ/4*p
 tail:exp (-(a*δ*θ/2)*D)≤p^2
theorem Feasible.pays (s:Feasible C B D ε θ δ p a):
 4*B*D^2*(p*(a*(B*C))^2)-a*(δ*θ*D)+price B θ p*(4*B*D^2)≤
   -(a*δ*θ/2)*D := by
 have v:4*B*D^2*(p*(a*(B*C))^2)≤a*δ/4*(θ*D) := by
  rw [←s.eq]
  linarith only [mul_le_mul_of_nonneg_right s.variance
   (mul_nonneg s.rate (sq_nonneg D))]
 have c:price B θ p*(4*B*D^2)≤a*δ/4*(θ*D) := by
  conv_rhs=>rw [←s.eq]
  linarith only [mul_le_mul_of_nonneg_right s.charge (sq_nonneg D)]
 linarith only [v,c]
theorem degree_cost (reg:Regular C ε D G F X E u)
 (s:Feasible C (b k t) D ε θ δ p a) (hv:v∈G):
 pr E p (bad E u p (δ*θ*D) (.inr v))*exp (price (b k t) θ p*
  (relevant E u (Sum.inr v)).card)≤1-exp (-(8*p^2)) := by
 have pos:0≤price (b k t) θ p := by
  have := s.step
  have := s.rate
  unfold price weight;positivity
 rw [bad,relevant]
 apply (mul_le_mul_of_nonneg_right (score_tail reg s.positive.le
  (s.small.trans (by norm_num)) hv s.rate s.prob s.tilt.le s.range _)
  (exp_pos _).le).trans
 rw [mul_assoc,←exp_add]
 have cost := mul_le_mul_of_nonneg_left (support_size reg s.positive.le
  (s.small.trans (by norm_num)) hv) pos
 apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
  ((add_le_add (le_refl _) cost).trans s.pays)) (by norm_num:(0:ℝ)≤2)).trans
 apply (mul_le_mul_of_nonneg_left s.tail (by norm_num:(0:ℝ)≤2)).trans
 exact (show 2*p^2≤8*p^2/2 by nlinarith [sq_nonneg p]).trans
  (Local.price_lower (by positivity) s.tiny)
theorem admissible (reg:Regular C ε D G F X E u)
 (s:Feasible C (b k t) D ε θ δ p a):
 Local.Admissible E p (8*p^2) (price (b k t) θ p) (tests E u G)
  (bad E u p (δ*θ*D)) (relevant E u) := by
 refine ⟨charges reg s.toScale _,s.rate,s.prob,?_⟩
 rintro (⟨i,j⟩|v) h
 ·exact collision_cost s.toScale s.cheap s.tiny _ h
 exact degree_cost reg s (tests_right.mp h)
end
end Designs.Round
end
end
section
section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Family n t} {Q:Family n k} {v:Face n t}
variable {U:Family n t} {X Z:Family n k} {Y:ℕ}
theorem legal_rows (h:Q⊆legal G F):covered t Q⊆G := by
 intro e he
 obtain ⟨T,hT,s⟩ := cover_mem.mp he
 exact (mem_filter.mp (h hT)).2.2 _ s
theorem partial_pack (h:Q⊆legal G F) (inc:Q⊆Z) (pack:IsPacking t Q):
 Partial (loadOf G) (loadOf (G \ covered t Q)) F Z := by
 refine ⟨Q,disjoint_left.mpr (fun _ hT=>(mem_filter.mp (h hT)).2.1),inc,?_⟩
 intro e
 by_cases p:0<degree Q e.val
 ·have mem:e∈covered t Q := mem_filter.mpr ⟨mem_univ _,p⟩
  have eq:degree Q e.val=1 := le_antisymm ((degree_le_delta Q e).trans pack) p
  simp [eq,loadOf,mem,legal_rows h mem]
 have no:e∉covered t Q := fun h=>p (mem_filter.mp h).2
 simp [loadOf,no,Nat.eq_zero_of_not_pos p]
theorem combine (ht:t≤k) (h:Partial (loadOf G) (loadOf W) F Z)
 (step:Partial (loadOf W) (loadOf U) F X):
 Partial (loadOf G) (loadOf U) F (X∪Z) := by
 obtain ⟨D,clean,inc,eq⟩ := h
 obtain ⟨P,ok,sub,done⟩ := step
 have dj:Disjoint P D := by
  apply disjoint_left.mpr
  intro T hp hd
  let e := Sampling.root ht T
  have p:0<degree P e.val := card_pos.mpr
   ⟨T,mem_filter.mpr ⟨hp,Sampling.incident ht T⟩⟩
  have d:0<degree D e.val := card_pos.mpr
   ⟨T,mem_filter.mpr ⟨hd,Sampling.incident ht T⟩⟩
  have le:loadOf G e≤1 := by unfold loadOf;split<;>omega
  have := eq e
  have := done e
  omega
 refine ⟨P∪D,disjoint_union_left.mpr ⟨ok,clean⟩,union_subset_union sub inc,?_⟩
 intro e
 rw [degree_union dj,Nat.add_right_comm,done,Nat.add_comm,eq]
theorem finish (ht:t≤k) (h:Q⊆legal G F) (inc:Q⊆Z) (pack:IsPacking t Q)
 (law:Leftovers Y (G \ covered t Q) F X):Leftovers Y G F (X∪Z) := by
 obtain ⟨ι,inst,U,weights,pos,norm,surv,done⟩ := law
 refine ⟨ι,inst,U,weights,pos,norm,surv,fun i=>
  ⟨(done i).1.trans sdiff_subset,combine ht (partial_pack h inc pack) (done i).2⟩⟩
end
end Designs.Repair
end
end
section
section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Family n t} {Q:Family n k} {v:Face n t}
variable {C J H E Y:ℕ} {X Z:Family n k} {D₀ ε a:ℝ}
def Ready (C:ℕ) (ε D₀:ℝ) (G:Family n t) (F X:Family n k) :=
 ∃Q:Family n k,Q⊆legal G F∧Q⊆X∧IsPacking t Q∧
  ∃(ι:Type) (E:Finset ι) (p:ι→Face n k) (D:ℝ),
   D₀≤D∧Regular C ε D (G \ covered t Q) F X E p
theorem ready_mono (sub:X⊆Z) (h:Ready C ε D₀ G F X):Ready C ε D₀ G F Z := by
 obtain ⟨Q,ok,inc,pack,ι,E,p,D,le,reg⟩ := h
 exact ⟨Q,ok,inc.trans sub,pack,ι,E,p,D,le,reg.good,fun i hi=>sub (reg.present i hi),
  reg.low,reg.high,reg.pairs⟩
theorem or_count {α:Type} [Fintype α] {P S T:α→Prop}
 [DecidablePred P] [DecidablePred S] [DecidablePred T]
 (hn:2≤n)
 (p:n^(M+1)*(univ.filter P).card≤Fintype.card α)
 (s:n^(M+1)*(univ.filter S).card≤Fintype.card α)
 (sub:∀x,T x→P x∨S x):
 n^M*(univ.filter T).card≤Fintype.card α := by
 have le:univ.filter T⊆univ.filter P∪univ.filter S := by
  intro x hx
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  exact mem_union.mpr ((sub x hx).imp (fun b=>mem_filter.mpr ⟨h,b⟩)
   fun b=>mem_filter.mpr ⟨h,b⟩)
 apply Nat.le_of_mul_le_mul_left _ (by decide:0<2)
 rw [←Nat.mul_assoc,Nat.mul_comm 2]
 apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn)
  ((card_le_card le).trans (card_union_le _ _))).trans
 rw [←pow_succ,Nat.mul_add,two_mul]
 exact Nat.add_le_add p s
theorem second_sample {x:Lists n k t m} {z:Bits n t m}
 (hk:t<k) (hn:2*(k+t)≤n) (mp:0< m) (size:n≤2^(κ*m))
 (host:Dense (need k t (speed t κ (M+1))) G)
 (sparse:need k t (speed t κ (M+1))*delta t F≤B n k t)
 (ha:budget k t κ (M+1)≤n)
 (pa:0<a) (up:exp a≤1+ε) (down:1-ε/2≤exp (-a))
 (ph:0<H) (wide:8*(C:ℝ)≤ε*H) (long:H*J≤ m)
 (le:exp a*b k t*b k t≤(E:ℝ))
 (init:2*budget k t κ (M+1)^t≤L)
 (large:exp (tilt κ (M+1+t) H)*b k t*coefficient k E≤(L:ℝ))
 (lp:0<L) (start:D₀≤(m:ℝ)*b k t/2)
 (ok:sample x z⊆legal G F) (inc:sample x z⊆X)
 (control:Control G L C J a x z) (hr:r≤ m) (sz:n≤2^(κ*r)):
 n^M*(univ.filter fun y:Lists n k t r=>
   ¬Ready C ε D₀ G F (X∪seen y)).card≤Fintype.card (Lists n k t r) := by
 let V := atypical G a x z
 let W := fringe G V x z
 have sub:V⊆G := union_subset (filter_subset _ _) (filter_subset _ _)
 have small := (Nat.mul_le_mul_right _ (init.trans (Nat.le_mul_of_pos_right _ mp))).trans
  control.small
 have first := serve hk hn host sparse ha small sub sz
 have second := all_visits hk (by omega) mp control.small W (fringe_disjoint G V x z)
  (fun v=>fringe_size pa le v) hr size lp large
 apply or_count (by omega) first second
 intro y bad
 by_contra! success
 obtain ⟨Q,hQ,use,pack,served⟩ := success.1
 apply bad
 exact ⟨Q,hQ,use.trans ((available_mono y (subset_univ _)).trans subset_union_right),
  pack,_,_,_,_,start,regular_after hk.le pa up down ph wide long ok
   (inc.trans subset_union_left) control served use success.2⟩
end
end Designs.Repair
end
end
section
section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Family n t} {Q:Family n k} {v:Face n t}
variable {C J H E:ℕ} {X:Family n k} {D₀ ε a:ℝ}
theorem capped (size:n≤2^(κ*m)) {P:Family n k→Prop}
 (mono:∀{X Y},X⊆Y→P X→P Y)
 (step:∀r,r≤ m→n≤2^(κ*r)→
   n^M*(univ.filter fun x:Lists n k t r=>¬P (seen x)).card≤
     Fintype.card (Lists n k t r)):Reliable t κ M P := by
 intro l sz
 by_cases short:l≤ m
 ·exact step l short sz
 obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge short)
 refine Residual.prefix_count (appendLists n k t m s) _ _ (step m le_rfl size) ?_
 intro x y h
 exact mem_filter.mpr ⟨mem_univ _,fun hx=>(mem_filter.mp h).2
  (mono (subset_union_left.trans (seen_append x y)) hx)⟩
theorem after_seed (hk:t<k) (hn:2*(k+t)≤n)
 (host:Dense (need k t (speed t κ (M+1))) G)
 (sparse:need k t (speed t κ (M+1))*delta t F≤B n k t)
 (ha:budget k t κ (M+1)≤n)
 (pa:0<a) (up:exp a≤1+ε) (down:1-ε/2≤exp (-a))
 (ph:0<H) (wide:8*(C:ℝ)≤ε*H)
 (le:exp a*b k t*b k t≤(E:ℝ))
 (init:2*budget k t κ (M+1)^t≤L)
 (large:exp (tilt κ (M+1+t) H)*b k t*coefficient k E≤(L:ℝ))
 (lp:0<L) (start:2*D₀≤r)
 (h:Seed G F κ (r+H*J+1) L C J a X):
 Reliable t κ M (fun Z=>Ready C ε D₀ G F (X∪Z)) := by
 obtain ⟨m,hm,sz,x,z,inc,ok,test⟩ := h
 have start':D₀≤(m:ℝ)*b k t/2 := by
  have cmp:r≤ m*b k t := (show r≤ m by omega).trans
   (Nat.le_mul_of_pos_right _ (Nat.choose_pos hk.le))
  have h := Nat.cast_le (α := ℝ) |>.mpr cmp
  rw [Nat.cast_mul] at h
  linarith
 apply capped sz (fun sub=>ready_mono (union_subset_union (Subset.refl _) sub))
 intro l le' sz'
 exact second_sample hk hn (by omega) sz host sparse ha pa up down ph wide (by omega)
  le init large lp start' ok inc test le' sz'
end
end Designs.Repair
end
end
section
section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section
variable {r d:ℕ}
abbrev Block (r d:ℕ) := Fin r×(Fin d→Fin r)
abbrev Table (r d:ℕ) := Fin d→Equiv.Perm (Fin r)
def Contains (A:Table r d) (e:Block r d) := ∀j,A j e.1=e.2 j
def meet (e f:Block r d) := e.1=f.1∨∃j,e.2 j=f.2 j
def tables (F T:Finset (Block r d)) :=
 univ.filter fun A:Table r d=>(∀f∈F,¬Contains A f)∧∀e∈T,Contains A e
def remote (F:Finset (Block r d)) (e:Block r d) := F.filter fun f=>¬meet e f
theorem separate {A:Table r d} {e f:Block r d} (a:Contains A e) (b:Contains A f)
 (ne:e≠f):¬meet e f := by
 have distinct:e.1≠f.1 := by
  intro eq
  exact ne (Prod.ext eq (funext fun j=>by rw [←a,←b,eq]))
 rintro (eq | ⟨j,eq⟩)
 ·exact distinct eq
 exact distinct ((A j).injective ((a j).trans (eq.trans (b j).symm)))
def free (T:Finset (Block r d)) (j:Fin d) := univ \ T.image fun f=>f.2 j
abbrev Replacements (T:Finset (Block r d)) := (j:Fin d)→ ↥(free T j)
theorem replacement_count (T:Finset (Block r d)):
 (r-T.card)^d≤Fintype.card (Replacements T) := by
 rw [Fintype.card_pi]
 have le (j:Fin d) (_:j∈univ):
  r-T.card≤Fintype.card ↥(free T j) := by
  rw [Fintype.card_coe,free,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  exact Nat.sub_le_sub_left card_image_le _
 simpa using prod_le_prod' le
def swap (e:Block r d) (y:Fin d→Fin r) (A:Table r d):Table r d :=
 fun j=>(A j).trans (Equiv.swap (e.2 j) (y j))
theorem undo (e:Block r d) (y:Fin d→Fin r) (A:Table r d):
 swap e y (swap e y A)=A := by
 funext j
 apply Equiv.ext
 intro x
 simp [swap]
theorem read {e:Block r d} {A:Table r d} (h:Contains A e) (y:Fin d→Fin r)
 (j:Fin d):swap e y A j e.1=y j := by
 simp [swap,h j]
theorem previous {e f:Block r d} {A:Table r d} (he:Contains A e) (ne:¬meet e f)
 {y:Fin d→Fin r} (h:Contains (swap e y A) f):Contains A f := by
 intro j
 have a:A j f.1≠e.2 j := fun eq=>ne (Or.inl
  ((A j).injective ((he j).trans eq.symm)))
 have b:A j f.1≠y j := by
  intro eq
  have val := h j
  simp only [swap,Equiv.trans_apply,eq,Equiv.swap_apply_right] at val
  exact ne (Or.inr ⟨j,val⟩)
 simpa only [swap,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne a b] using h j
theorem switching (F T:Finset (Block r d)) (e:Block r d) (fresh:e∉T):
 (tables F (insert e T)).card*(r-T.card)^d≤(tables (remote F e) T).card := by
 let f := fun z:Table r d×Replacements T=>swap e (fun j=>(z.2 j).val) z.1
 apply (Nat.mul_le_mul_left _ (replacement_count T)).trans
 rw [←card_univ,←card_product]
 apply card_le_card_of_injOn f
 ·intro z hz
  obtain ⟨_,avoid,inc⟩ := mem_filter.mp (mem_product.mp hz).1
  have he := inc e (mem_insert_self _ _)
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  ·intro g hg hg'
   obtain ⟨a,b⟩ := mem_filter.mp hg
   exact avoid g a (previous he b hg')
  intro g hg j
  have eq := inc g (mem_insert_of_mem hg)
  have a:g.2 j≠e.2 j := fun h=>separate he eq (fun ne=>fresh (ne.symm▸hg))
   (Or.inr ⟨j,h.symm⟩)
  have b:g.2 j≠(z.2 j).val := fun h=>
   (mem_sdiff.mp (z.2 j).property).2 (mem_image.mpr ⟨g,hg,h⟩)
  simp only [f,swap,Equiv.trans_apply,eq j,Equiv.swap_apply_of_ne_of_ne a b]
 rintro ⟨A,x⟩ hx ⟨B,y⟩ hy eq
 have ax := (mem_filter.mp (mem_product.mp hx).1).2.2 e (mem_insert_self _ _)
 have by' := (mem_filter.mp (mem_product.mp hy).1).2.2 e (mem_insert_self _ _)
 change swap e (fun j=>(x j).val) A=swap e (fun j=>(y j).val) B at eq
 have same:x=y := by
  funext j
  apply Subtype.ext
  rw [←read ax (fun j=>(x j).val) j,←read by' (fun j=>(y j).val) j,eq]
 subst y
 have h := congrArg (swap e (fun j=>(x j).val)) eq
 rw [undo,undo] at h
 subst B
 rfl
end
end Designs.Transversal
end
end
section
section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section
variable {r d:ℕ}
def Sparse (F:Finset (Block r d)) :=
 ∀e:Block r d,4*(F.filter (meet e)).card≤r^d
theorem Sparse.subset {F G:Finset (Block r d)} (h:Sparse F) (sub:G⊆F):
 Sparse G := fun e=>
 (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub))).trans (h e)
theorem single_switch (F:Finset (Block r d)) (e:Block r d):
 (tables F {e}).card*r^d≤(tables (remote F e) ∅).card := by
 simpa using switching F ∅ e (notMem_empty _)
theorem loss {G F:Finset (Block r d)} (hp:0<r^d)
 (small:4*(F \ G).card≤r^d)
 (avoid:∀f,(tables G {f}).card*r^d≤2*(tables G ∅).card):
 (tables G ∅).card≤2*(tables F ∅).card := by
 let U := (F \ G).biUnion fun f=>tables G {f}
 have inc:tables G ∅ ⊆tables F ∅ ∪U := by
  intro A ha
  by_cases h:∀f∈F,¬Contains A f
  ·exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h,by simp⟩)
  push Not at h
  obtain ⟨f,hf,hit⟩ := h
  have ok := (mem_filter.mp ha).2.1
  have out:f∉G := fun fg=>ok f fg hit
  exact mem_union_right _ (mem_biUnion.mpr
   ⟨f,mem_sdiff.mpr ⟨hf,out⟩,mem_filter.mpr ⟨mem_univ _,ok,by simpa⟩⟩)
 have bound:U.card*r^d≤(F \ G).card*(2*(tables G ∅).card) := by
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul,←Nat.nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun f _=>avoid f
 have half:2*U.card≤(tables G ∅).card := by
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [Nat.mul_assoc]
  apply (Nat.mul_le_mul_left _ bound).trans
  rw [show 2*((F \ G).card*(2*(tables G ∅).card))=
   (tables G ∅).card*(4*(F \ G).card) by ring]
  exact Nat.mul_le_mul_left _ small
 have le := (card_le_card inc).trans (card_union_le _ _)
 omega
theorem remote_price (hp:0<r^d) (F:Finset (Block r d)) (s:Sparse F)
 (e:Block r d):(tables (remote F e) ∅).card≤2*(tables F ∅).card := by
 induction F using Finset.strongInductionOn generalizing e with
 | _ F ih=>
   have sub:remote F e⊆F := filter_subset _ _
   by_cases eq:remote F e=F
   ·rw [eq];omega
   have strict:remote F e⊂F := Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩
   have small:4*(F \ remote F e).card≤r^d := by
    apply le_trans _ (s e)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro f hf
    obtain ⟨a,b⟩ := mem_sdiff.mp hf
    exact mem_filter.mpr ⟨a,Classical.byContradiction fun h=>b (mem_filter.mpr ⟨a,h⟩)⟩
   apply loss hp small
   intro f
   exact (single_switch _ _).trans (ih _ strict (s.subset sub) f)
theorem single_price (hp:0<r^d) (F:Finset (Block r d)) (s:Sparse F)
 (e:Block r d):(tables F {e}).card*r^d≤2*(tables F ∅).card :=
 (single_switch _ _).trans (remote_price hp F s e)
theorem exists_table (hp:0<r^d) (F:Finset (Block r d)) (s:Sparse F):
 (tables F ∅).Nonempty := by
 induction F using Finset.induction_on with
 | empty=>exact ⟨fun _=>Equiv.refl _,by simp [tables]⟩
 | @insert e F out ih=>
   have sub := s.subset (subset_insert e F)
   have small:4*(insert e F \ F).card≤r^d := by
    apply le_trans _ (s e)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro f h
    obtain ⟨hf,ne⟩ := mem_sdiff.mp h
    have eq := (mem_insert.mp hf).resolve_right ne
    exact mem_filter.mpr ⟨hf,Or.inl (congrArg Prod.fst eq.symm)⟩
   have take := loss hp small (single_price hp F sub)
   have one := card_pos.mpr (ih sub)
   exact card_pos.mp (by omega)
end
end Designs.Transversal
end
end
section
section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section
variable {r d:ℕ}
theorem count_tests (hp:0<r^d) (F T:Finset (Block r d)) (s:Sparse F):
 (tables F T).card*(r.descFactorial T.card)^d≤
   2^T.card*(tables F ∅).card := by
 induction T using Finset.induction_on generalizing F with
 | empty=>simp
 | @insert e T fresh ih=>
   rw [card_insert_of_notMem fresh,Nat.descFactorial_succ,mul_pow,←Nat.mul_assoc,pow_succ]
   have a := switching F T e fresh
   have b := ih (remote F e) (s.subset (filter_subset _ _))
   apply ((Nat.mul_le_mul_right _ a).trans b).trans
   rw [Nat.mul_assoc]
   exact Nat.mul_le_mul_left _ (remote_price hp F s e)
theorem power_factorial (r:ℕ):r^r≤4^r*r.factorial := by
 have h:r^r≤(2*r).descFactorial r :=
  (Nat.pow_le_pow_left (by omega:r≤2*r+1-r) _).trans (Nat.pow_sub_le_descFactorial _ _)
 rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_comm] at h
 apply h.trans
 apply Nat.mul_le_mul_right
 apply (Nat.choose_le_two_pow _ _).trans
 rw [pow_mul];exact le_rfl
theorem power_bound {l:ℕ} (hl:l≤r):r^l≤16^l*r.descFactorial l := by
 by_cases le:2*l≤r
 ·apply le_trans (Nat.pow_le_pow_left (by omega:r≤16*(r+1-l)) l)
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial r l)
 have hr:0<r := by omega
 apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := r-l) hr)
 rw [←pow_add,Nat.sub_add_cancel hl]
 apply (power_factorial r).trans
 rw [←Nat.factorial_mul_descFactorial hl]
 have a:4^r≤16^l := (Nat.pow_le_pow_right (by decide:0<4)
  (show r≤2*l by omega)).trans_eq (by rw [pow_mul];rfl)
 have b:(r-l).factorial≤r^(r-l) := by
  rw [←Nat.descFactorial_self]
  exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
 exact (Nat.mul_le_mul a (Nat.mul_le_mul_right _ b)).trans_eq (by ring)
theorem at_most {F T:Finset (Block r d)} (ok:(tables F T).Nonempty):T.card≤r := by
 obtain ⟨A,hA⟩ := ok
 have hit := (mem_filter.mp hA).2.2
 apply le_trans _ (le_of_eq (Fintype.card_fin r))
 rw [←card_univ]
 apply card_le_card_of_injOn Prod.fst (fun _ _=>mem_univ _)
 intro e he f hf eq
 exact Classical.byContradiction fun ne=>separate (hit _ he) (hit _ hf) ne (Or.inl eq)
theorem spread (hp:0<r^d) (F T:Finset (Block r d)) (s:Sparse F):
 (r^d)^T.card*(tables F T).card≤(2*16^d)^T.card*(tables F ∅).card := by
 rcases eq_empty_or_nonempty (tables F T) with empty | ok
 ·rw [empty,card_empty,mul_zero];exact Nat.zero_le _
 have factor:(r^d)^T.card≤(16^d)^T.card*(r.descFactorial T.card)^d := by
  rw [←pow_mul,Nat.mul_comm d,pow_mul,←pow_mul 16,Nat.mul_comm d,pow_mul]
  exact Nat.pow_le_pow_left (power_bound (at_most ok)) d |>.trans_eq (mul_pow _ _ _)
 apply (Nat.mul_le_mul_right _ factor).trans
 rw [Nat.mul_assoc,Nat.mul_comm ((r.descFactorial T.card)^d)]
 apply (Nat.mul_le_mul_left _ (count_tests hp F T s)).trans_eq
 rw [mul_pow 2,←Nat.mul_assoc,Nat.mul_comm _ (2^T.card)]
end
end Designs.Transversal
end
end
section
section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section
variable {n r d:ℕ} {W:Family n 1}
def point (e:Face n 1) := (card_eq_one.mp e.property).choose
theorem singleton (e:Face n 1):e.val={point e} := (card_eq_one.mp e.property).choose_spec
theorem point_inj:Function.Injective (point (n := n)) := by
 intro e f h
 apply Subtype.ext
 rw [singleton e,singleton f,h]
abbrev Grid (W:Family n 1) (r d:ℕ) := (Fin (d+1)×Fin r) ≃ ↥W
def coord (e:Block r d):Fin (d+1)→Fin r := Fin.cons e.1 e.2
theorem coord_zero (e:Block r d):coord e 0=e.1 := by simp [coord]
theorem coord_succ (e:Block r d) (j:Fin d):coord e j.succ=e.2 j := by simp [coord]
theorem meet_iff (e f:Block r d):meet e f↔∃i,coord e i=coord f i := by
 constructor
 ·rintro (a|⟨j,a⟩)
  ·exact ⟨0,by rw [coord_zero,coord_zero,a]⟩
  exact ⟨j.succ,by rw [coord_succ,coord_succ,a]⟩
 rintro ⟨i,h⟩
 cases i using Fin.cases with
 | zero=>exact Or.inl (by simpa [coord_zero] using h)
 | succ j=>exact Or.inr ⟨j,by simpa [coord_succ] using h⟩
def row (p:Grid W r d) (e:Block r d) (j:Fin (d+1)) := (p (j,coord e j)).val
theorem row_eq {p:Grid W r d} {e f:Block r d} {i j:Fin (d+1)}
 (h:row p e i=row p f j):i=j∧coord e i=coord f j :=
 Prod.mk.inj (p.injective (Subtype.ext h))
def encode (p:Grid W r d) (e:Block r d):Face n (d+1) :=
 ⟨univ.image (fun j=>point (row p e j)),by
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  exact fun _ _ h=>(row_eq (point_inj h)).1⟩
theorem incident {p:Grid W r d} {e:Block r d} {x:Face n 1}:
 x.val⊆(encode p e).val↔∃j,row p e j=x := by
 rw [singleton x,singleton_subset_iff]
 simp [encode,point_inj.eq_iff]
theorem encode_inj (p:Grid W r d):Function.Injective (encode p) := by
 intro e f eq
 have same (j:Fin (d+1)):coord e j=coord f j := by
  have h:(row p e j).val⊆(encode p f).val := eq▸incident.mpr ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := incident.mp h
  obtain ⟨rfl,a⟩ := row_eq hi
  exact a.symm
 apply Prod.ext
 ·simpa [coord_zero] using same 0
 funext j
 simpa [coord_succ] using same j.succ
variable {F:Family n (d+1)}
def bans (p:Grid W r d) (F:Family n (d+1)) :=
 univ.filter fun e=>encode p e∈F
theorem sparse_bans (p:Grid W r d) (h:4*((d+1)*delta 1 F)≤r^d):
 Sparse (bans p F) := by
 intro e
 let star := fun i=>F.filter fun B=>(row p e i).val⊆B.val
 have le:((bans p F).filter (meet e)).card≤(univ.biUnion star).card := by
  apply card_le_card_of_injOn (encode p) _ (fun _ _ _ _ eq=>encode_inj p eq)
  intro f hf
  obtain ⟨a,b⟩ := mem_filter.mp hf
  obtain ⟨i,eq⟩ := (meet_iff _ _).mp b
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
   ⟨(mem_filter.mp a).2,incident.mpr ⟨i,by unfold row;rw [eq]⟩⟩⟩
 have each (i:Fin (d+1)) (_:i∈univ):(star i).card≤delta 1 F :=
  degree_le_delta F (row p e i)
 apply le_trans _ h
 apply Nat.mul_le_mul_left
 apply le.trans (card_biUnion_le.trans (sum_le_sum each |>.trans_eq ?_))
 rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
end
end Designs.Transversal
end
end
section
section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section
variable {n r d:ℕ} {W:Family n 1}
def entry (A:Table r d) (x:Fin r):Block r d := (x,fun j=>A j x)
theorem contains_entry (A:Table r d) (x:Fin r):Contains A (entry A x) :=
 fun _=>rfl
def matching (p:Grid W r d) (A:Table r d) := univ.image fun x=>encode p (entry A x)
theorem mem_matching {p:Grid W r d} {A:Table r d} {e:Block r d}:
 encode p e∈matching p A↔Contains A e := by
 constructor
 ·intro h
  obtain ⟨x,_,eq⟩ := mem_image.mp h
  exact (encode_inj p eq)▸contains_entry A x
 intro h
 exact mem_image.mpr ⟨e.1,mem_univ _,congrArg (encode p) (Prod.ext rfl (funext h))⟩
theorem matching_inj (p:Grid W r d):Function.Injective (matching p) := by
 intro A B eq
 funext j
 apply Equiv.ext
 intro x
 have hx:encode p (entry A x)∈matching p B :=
  eq▸mem_matching.mpr (contains_entry A x)
 exact ((mem_matching.mp hx) j).symm
theorem packing (p:Grid W r d) (A:Table r d):IsPacking 1 (matching p A) := by
 apply Finset.sup_le
 intro x _
 apply card_le_one.mpr
 intro B hb D hd
 obtain ⟨m,b⟩ := mem_filter.mp hb
 obtain ⟨m',a⟩ := mem_filter.mp hd
 obtain ⟨u,_,rfl⟩ := mem_image.mp m
 obtain ⟨v,_,rfl⟩ := mem_image.mp m'
 obtain ⟨i,hi⟩ := incident.mp b
 obtain ⟨j,hj⟩ := incident.mp a
 obtain ⟨rfl,eq⟩ := row_eq (hi.trans hj.symm)
 have same:entry A u=entry A v := Classical.byContradiction fun ne=>
  separate (contains_entry A u) (contains_entry A v) ne ((meet_iff _ _).mpr ⟨_,eq⟩)
 exact congrArg _ same
theorem covers (p:Grid W r d) (A:Table r d) (x:Face n 1):
 0<degree (matching p A) x.val↔x∈W := by
 rw [degree,card_pos]
 constructor
 ·rintro ⟨B,hb⟩
  obtain ⟨m,h⟩ := mem_filter.mp hb
  obtain ⟨u,_,rfl⟩ := mem_image.mp m
  obtain ⟨i,rfl⟩ := incident.mp h
  exact (p _).property
 intro hx
 obtain ⟨⟨i,y⟩,eq⟩ := p.surjective ⟨x,hx⟩
 have atCol:∃u:Fin r,coord (entry A u) i=y := by
  cases i using Fin.cases with
  | zero=>exact ⟨y,coord_zero _⟩
  | succ j=>exact ⟨(A j).symm y,(coord_succ _ j).trans ((A j).apply_symm_apply _)⟩
 obtain ⟨u,hit⟩ := atCol
 exact ⟨_,mem_filter.mpr ⟨mem_matching.mpr (contains_entry A u),
  incident.mpr ⟨i,by rw [row,hit,eq]⟩⟩⟩
theorem degrees (p:Grid W r d) (A:Table r d) (x:Face n 1):
 degree (matching p A) x.val=Residual.loadOf W x := by
 unfold Residual.loadOf
 split
 ·rename_i hx
  exact le_antisymm ((degree_le_delta _ x).trans (packing p A)) ((covers p A x).mpr hx)
 rename_i hx
 exact Nat.eq_zero_of_not_pos (fun a=>hx ((covers p A x).mp a))
theorem avoids {p:Grid W r d} {F:Family n (d+1)} {A:Table r d}
 (ok:A∈tables (bans p F) ∅):Disjoint (matching p A) F := by
 apply disjoint_left.mpr
 intro B hb hf
 obtain ⟨u,_,rfl⟩ := mem_image.mp hb
 exact (mem_filter.mp ok).2.1 _ (mem_filter.mpr ⟨mem_univ _,hf⟩) (contains_entry _ u)
end
end Designs.Transversal
end
end
section
section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section
variable {n r d:ℕ} {W:Family n 1}
variable {k:ℕ}
def partitions (p:Grid W r d) (F:Family n (d+1)) :=
 (tables (bans p F) ∅).image (matching p)
theorem partition_bound (p:Grid W r d) (F T:Family n (d+1))
 (hp:0<r^d) (s:Sparse (bans p F)):
 (r^d)^T.card*((partitions p F).filter fun Q=>T⊆Q).card≤
   (2*16^d)^T.card*(partitions p F).card := by
 by_cases test:T⊆univ.image (encode p)
 ·obtain ⟨U,_,rfl⟩ := subset_image_iff.mp test
  have use:((partitions p F).filter fun Q=>U.image (encode p)⊆Q)⊆
   (tables (bans p F) U).image (matching p) := by
   intro Q hQ
   obtain ⟨h,sub⟩ := mem_filter.mp hQ
   obtain ⟨A,ha,rfl⟩ := mem_image.mp h
   refine mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.1,?_⟩,rfl⟩
   exact fun e he=>mem_matching.mp (sub (mem_image_of_mem _ he))
  rw [card_image_of_injective _ (encode_inj p)]
  apply (Nat.mul_le_mul_left _ ((card_le_card use).trans card_image_le)).trans
  simpa only [partitions,card_image_of_injective _ (matching_inj p)] using spread hp _ U s
 have zero:((partitions p F).filter fun Q=>T⊆Q)= ∅ := by
  apply eq_empty_of_forall_notMem
  intro Q hQ
  obtain ⟨h,sub⟩ := mem_filter.mp hQ
  obtain ⟨A,_,rfl⟩ := mem_image.mp h
  apply test
  apply sub.trans
  intro B hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  exact mem_image_of_mem _ (mem_univ _)
 rw [zero,card_empty,mul_zero]
 exact Nat.zero_le _
def Perfect (W:Family n 1) (F Q:Family n k) :=
 Disjoint Q F∧IsPacking 1 Q∧∀e,degree Q e.val=Residual.loadOf W e
theorem uniform_partitions (F:Family n (d+1)) (size:W.card=(d+1)*r)
 (hr:0<r) (small:4*((d+1)*delta 1 F)≤r^d):
 ∃S:Finset (Family n (d+1)),S.Nonempty∧(∀Q∈S,Perfect W F Q)∧
  ∀T:Family n (d+1),(r^d)^T.card*(S.filter fun Q=>T⊆Q).card≤
   (2*16^d)^T.card*S.card := by
 let p:Grid W r d := Fintype.equivOfCardEq (by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,size])
 have s := sparse_bans p small
 refine ⟨partitions p F,(exists_table (Nat.pow_pos hr) _ s).image _,?_,
  fun T=>partition_bound p F T (Nat.pow_pos hr) s⟩
 intro Q hQ
 obtain ⟨A,ha,rfl⟩ := mem_image.mp hQ
 exact ⟨avoids ha,packing p A,degrees p A⟩
end
end Designs.Transversal
end
end
section
section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section
variable {n r d:ℕ} {W:Family n 1}
variable {Y D J:ℕ} {F:Family n (d+1)}
def density (d Y:ℕ) := 4*(d+1)*(4*Y*(d+1))^d
def factor (d:ℕ) := 2*16^d*(4*(d+1))^d
theorem divisible_size (div:Divisible (d+1) (Residual.loadOf W)):d+1∣W.card := by
 have a := div 0 (by decide) ⟨∅,rfl⟩
 simp only [L,Nat.sub_zero,Nat.choose_one_right,empty_subset,filter_true,
  Residual.loadOf] at a
 simpa only [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,Nat.nsmul_eq_mul,
  Nat.mul_one] using a
theorem matching_supply (pn:0<n) (div:Divisible (d+1) (Residual.loadOf W))
 (many:n≤4*Y*W.card) (ban:density d Y*delta 1 F≤B n (d+1) 1):
 ∃S:Finset (Family n (d+1)),S.Nonempty∧(∀Q∈S,Perfect W F Q)∧
  ∀T:Family n (d+1),(n^d)^T.card*(S.filter fun Q=>T⊆Q).card≤
   (factor d*Y^d)^T.card*S.card := by
 obtain ⟨r,size⟩ := divisible_size div
 have big:n≤4*Y*(d+1)*r := by rwa [Nat.mul_assoc _ (d+1),←size]
 have rp:0<r := Nat.pos_of_ne_zero fun z=>by rw [z,mul_zero] at big;omega
 have ap:0<4*Y*(d+1) :=
  Nat.pos_of_ne_zero fun z=>by rw [z,zero_mul] at big;omega
 have up:n^d≤(4*Y*(d+1))^d*r^d := by rw [←mul_pow];exact Nat.pow_le_pow_left big _
 have small:4*((d+1)*delta 1 F)≤r^d := by
  have full:B n (d+1) 1≤n^d := by
   rw [B,Designs.d,Nat.add_sub_cancel]
   exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := d) ap)
  apply le_trans _ (ban.trans (full.trans up))
  unfold density
  exact le_of_eq (by ring)
 obtain ⟨S,ne,ok,spread⟩ := uniform_partitions F size rp small
 refine ⟨S,ne,ok,?_⟩
 intro T
 apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left up _)).trans
 rw [mul_pow ((4*Y*(d+1))^d),Nat.mul_assoc]
 apply (Nat.mul_le_mul_left _ (spread T)).trans_eq
 rw [←Nat.mul_assoc,←mul_pow,show (4*Y*(d+1))^d*(2*16^d)=factor d*Y^d by
  rw [show 4*Y*(d+1)=(4*(d+1))*Y by ring,mul_pow]
  unfold factor;ring]
theorem card_covered {k:ℕ} {T:Family n k} (pack:IsPacking 1 T):
 (covered 1 T).card=k*T.card := by
 have eq := flag_count (t := 1) T (⟨∅,rfl⟩:Face n 0) (by decide)
 have one (e:Face n 1):
  degree T e.val=if 0<degree T e.val then 1 else 0 := by
  have b := (degree_le_delta T e).trans pack
  split<;>omega
 simp only [L,Nat.sub_zero,Nat.choose_one_right,empty_subset,filter_true] at eq
 have a:(covered 1 T).card=∑e:Face n 1,degree T e.val := by
  rw [covered,card_filter]
  exact sum_congr rfl fun e _=>(one e).symm
 rw [a,eq,Nat.mul_comm]
 simp [degree]
theorem test_covered {k:ℕ} {F Q T:Family n k} (ok:Perfect W F Q) (sub:T⊆Q):
 covered 1 T⊆W∧(covered 1 T).card=k*T.card := by
 refine ⟨?_,card_covered ?_⟩
 ·intro e he
  have a := (mem_filter.mp he).2.trans_le (degree_mono sub e.val)
  rw [ok.2.2,Residual.loadOf] at a
  split at a;assumption;omega
 apply Finset.sup_le
 exact fun e _=>(degree_mono sub e.val).trans ((degree_le_delta Q e).trans ok.2.1)
end
end Designs.Transversal
end
end
section
section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section
variable {n r d:ℕ} {W:Family n 1}
variable {Y D J:ℕ} {F:Family n (d+1)}
variable {ι:Type} [Fintype ι] {U:ι→Family n 1} {π:ι→ℝ}
 {S:ι→Finset (Family n (d+1))}
def SmallSurvival (Y D:ℕ) (U:ι→Family n 1) (π:ι→ℝ) :=
 ∀R:Family n 1,R.card≤n/D→
  ((Y^R.card:ℕ):ℝ)*(∑i with R⊆U i,π i)≤1
theorem amplify {j:ℕ} {p q:ℝ} (hj:0<j)
 (large:4*J*factor d≤Y) (nonneg:0≤q)
 (rows:((Y^((d+1)*j):ℕ):ℝ)*q≤1)
 (blocks:(((n^d)^j:ℕ):ℝ)*p≤(((factor d*Y^d)^j:ℕ):ℝ)*q):
 4*(((J*n^d)^j:ℕ):ℝ)*p≤1 := by
 have le:4*J^j*(factor d*Y^d)^j≤Y^((d+1)*j) := by
  apply le_trans (Nat.mul_le_mul_right _
   (Nat.mul_le_mul_right _ (Nat.le_self_pow hj.ne' 4)))
  rw [←mul_pow,←mul_pow,pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ',←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ large
 rw [mul_pow J,Nat.cast_mul,←mul_assoc,mul_assoc _ _ p]
 apply (mul_le_mul_of_nonneg_left blocks (by positivity)).trans
 rw [←mul_assoc]
 exact (mul_le_mul_of_nonneg_right (by exact_mod_cast le) nonneg).trans rows
theorem mixture_law (hd:0<D) (large:4*J*factor d≤Y)
 (pos:∀i,0≤π i) (total:∑i,π i=1)
 (surv:SmallSurvival Y D U π)
 (ne:∀i,(S i).Nonempty)
 (ok:∀i,∀Q∈S i,Perfect (U i) F Q)
 (spread:∀i,∀T:Family n (d+1),
   (n^d)^T.card*((S i).filter fun Q=>T⊆Q).card≤
     (factor d*Y^d)^T.card*(S i).card):
 Sampling.TestLaw 1 J (4*(factor d*Y^d)) (2+D*(d+1))
  (Mixture.choice S) (Mixture.mass S π) := by
 refine ⟨Mixture.nonneg pos,Mixture.total ne total,
  fun z _=>(ok _ _ z.2.property).2.1,?_,?_⟩
 ·intro T nt
  have b := Mixture.test pos T (fun i=>spread i T) (fun _=>True) (by simp)
  rw [filter_true,total,mul_one] at b
  rw [Designs.d,Nat.add_sub_cancel,mul_assoc,mul_pow 4,Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left b (by norm_num:(0:ℝ)≤4)).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.le_self_pow (card_pos.mpr nt).ne' 4
 intro T nt size
 rw [Designs.d,Nat.add_sub_cancel]
 by_cases hit:∃i,∃Q∈S i,T⊆Q
 ·obtain ⟨i,Q,hq,sub⟩ := hit
  have eq := (test_covered (ok i Q hq) sub).2
  have small:(covered 1 T).card≤n/D := by
   rw [eq,Nat.le_div_iff_mul_le hd,Nat.mul_comm _ D,←Nat.mul_assoc]
   rw [pow_one] at size
   have cap := (Nat.le_div_iff_mul_le (by omega:0<2+D*(d+1))).mp size
   rw [Nat.mul_comm] at cap
   exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans cap
  have rows := surv (covered 1 T) small
  rw [eq] at rows
  have test := Mixture.test pos T (fun i=>spread i T)
   (fun i=>covered 1 T⊆U i) (fun i Q hq sub=>(test_covered (ok i Q hq) sub).1)
  exact amplify (card_pos.mpr nt) large (sum_nonneg fun i _=>pos i) rows test
 have z:(univ.filter fun i=>T⊆Mixture.choice S i)= ∅ :=
  eq_empty_of_forall_notMem fun i h=>hit ⟨_,_,i.2.property,(mem_filter.mp h).2⟩
 rw [z,sum_empty,mul_zero]
 exact zero_le_one
end
end Designs.Transversal
end
end
section
section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section
variable {n r d:ℕ} {W:Family n 1}
variable {Y D J:ℕ} {F:Family n (d+1)}
variable {κ M:ℕ} {g:Face n 1→ℕ} {X:Family n (d+1)}
def MatchingData (Y D:ℕ) (g:Face n 1→ℕ) (F X:Family n (d+1)):Prop :=
 ∃ι:Type,∃_:Fintype ι,∃U:ι→Family n 1,∃π:ι→ℝ,
  (∀i,0≤π i)∧(∑i,π i=1)∧SmallSurvival Y D U π∧
    ∀i,n≤4*Y*(U i).card∧Residual.Partial g (Residual.loadOf (U i)) F X
theorem prepare (pn:0<n) (hd:0<D) (large:4*J*factor d≤Y)
 (ban:density d Y*delta 1 F≤B n (d+1) 1) (one:∀e,g e≤1)
 (div:Divisible (d+1) g) (data:MatchingData Y D g F X):
 Residual.Prepared J (4*(factor d*Y^d)) (2+D*(d+1)) g F X := by
 obtain ⟨ι,inst,U,π,pos,total,surv,stage⟩ := data
 have supply (i) := matching_supply pn ((stage i).2.divisible div) (stage i).1 ban
 let S i := (supply i).choose
 have ok:∀i,∀Q∈S i,Perfect (U i) F Q := fun i=>(supply i).choose_spec.2.1
 have law := mixture_law hd large pos total surv
  (fun i=>(supply i).choose_spec.1) ok (fun i=>(supply i).choose_spec.2.2)
 refine ⟨Mixture.Label S,inferInstance,Mixture.choice S,Mixture.mass S π,law,?_⟩
 intro z _
 have done := ok z.1 _ z.2.property
 exact (stage z.1).2.combine (by omega) one ⟨z.2.val,done.1,Subset.refl _,done.2.2⟩
def MatchingNibble (d κ M:ℕ):Prop :=
 ∀Y₀:ℕ,∃Y D C:ℕ,Y₀≤Y∧1≤D∧1≤C∧∃n₀:ℕ,∀n≥n₀,
  ∀U:Family n 1,C*delta 0 U≤n→
  ∀g:Face n 1→ℕ,(∀e,g e≤1)→(∀e,e∉U→ g e=1)→
  ∀F:Family n (d+1),C*delta 1 F≤B n (d+1) 1→
   Residual.Reliable 1 κ M (MatchingData Y D g F)
theorem matching_preparation (h:MatchingNibble d κ M) (J:ℕ):
 Residual.Preparation (d+1) 1 κ M J := by
 obtain ⟨Y,D,C,big,hd,hc,n₀,go⟩ := h (4*J*factor d+1)
 have hy:0<Y := by omega
 have pos:1≤4*(factor d*Y^d) := by unfold factor;exact Nat.succ_le_of_lt (by positivity)
 refine ⟨C+density d Y,4*(factor d*Y^d),2+D*(d+1),by omega,pos,by omega,n₀+1,?_⟩
 intro n hn U hu g le off div F hf
 have data := go n (by omega) U ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hu)
  g le off F ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hf)
 have ban := (Nat.mul_le_mul_right _ (Nat.le_add_left (density d Y) C)).trans hf
 exact data.mono fun _ step=>prepare (by omega) hd (by omega) ban le div step
theorem base_case (hm:1≤M) (h:MatchingNibble d (3*κ) (M*2)):
 Residual.Solves (d+1) 1 1 κ M :=
 Residual.solves_of_preparation (by omega) le_rfl hm (matching_preparation h _)
end
end Designs.Transversal
end
end
section
section
namespace Designs.Residual
open Finset Extension
open scoped Classical
noncomputable section
variable {n k t J C:ℕ} {P R W:Family n t} {F X Q:Family n k} {g:Face n t→ℕ}
variable {κ M:ℕ}
def Nibble (k t κ M:ℕ):Prop :=
 ∃D:ℕ,1≤D∧∀Y:ℕ,1≤Y→∃n₀:ℕ,∀n≥n₀,
  ∀G:Family n t,Dense D G→
  ∀F:Family n k,D*delta t F≤B n k t→
   Reliable t κ M (Leftovers Y G F)
theorem Prepared.mono {H D:ℕ} {Z:Family n k}
 (sub:X⊆Z) (h:Prepared J H D g F X):Prepared J H D g F Z := by
 obtain ⟨ι,inst,Q,π,law,done⟩ := h
 exact ⟨ι,inst,Q,π,law,fun i hi=>fill_mono (union_subset_union sub (Subset.refl _)) (done i hi)⟩
end
end Designs.Residual
end
end
section
section
namespace Designs.Pad
open Finset
open scoped Classical
noncomputable section
variable {α β:Type} {z n t k m:ℕ}
theorem lists_pos (hk:t≤k) (hn:k≤z):0<Fintype.card (Lists z k t m) := by
 have each (e:Face z t):Nonempty (Candidate k e) := by
  apply Fintype.card_pos_iff.mp
  unfold Candidate
  rw [Fintype.card_subtype]
  change 0<degree (univ:Family z k) e.val
  rw [full_degree e hk]
  exact Nat.choose_pos (Nat.sub_le_sub_right hn t)
 exact Fintype.card_pos_iff.mpr ⟨fun e _=>Classical.choice (each e)⟩
end
end Designs.Pad
end
end
section
section
namespace Designs.Protect
open Finset Residual Extension Transversal
open scoped Classical
noncomputable section
variable {n k t d r K Y D κ M:ℕ} {G R:Family n t}
theorem ratio {v s:ℕ} (hs:s≤r) (hk:1≤K) (small:K*r≤v):
 K^s*(v-s).choose (r-s)≤v.choose r := by
 induction s generalizing r v with
 | zero=>simp
 | succ s ih=>
   cases r with
   | zero=>omega
   | succ r=>
     rw [Nat.mul_succ] at small
     cases v with
     | zero=>omega
     | succ v=>
       have h := ih (r := r) (v := v) (by omega) (by omega)
       rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub,pow_succ',Nat.mul_assoc]
       apply (Nat.mul_le_mul_left K h).trans
       apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
       rw [←Nat.add_one_mul_choose_eq,mul_right_comm]
       exact Nat.mul_le_mul_right _ (by rw [Nat.mul_succ];omega)
theorem held (hk:1≤K) (small:K*r≤G.card) (R:Family n t):
 K^R.card*((G.powersetCard r).filter fun A=>R⊆A).card≤
   (G.powersetCard r).card := by
 let S := (G.powersetCard r).filter fun A=>R⊆A
 by_cases ne:S.Nonempty
 ·obtain ⟨A,hA⟩ := ne
  obtain ⟨hA,ha⟩ := mem_filter.mp hA
  obtain ⟨ag,ar⟩ := mem_powersetCard.mp hA
  have hs := (card_le_card ha).trans_eq ar
  have counts:S.card≤((G \ R).powersetCard (r-R.card)).card := by
   apply card_le_card_of_injOn (fun A=>A \ R)
   ·intro B hb
    obtain ⟨p,q⟩ := mem_filter.mp hb
    obtain ⟨j,b⟩ := mem_powersetCard.mp p
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff j (Subset.refl _),
     by rw [card_sdiff_of_subset q,b]⟩
   intro B hB C hC eq
   dsimp only at eq
   rw [←sdiff_union_of_subset (mem_filter.mp hB).2,
    ←sdiff_union_of_subset (mem_filter.mp hC).2,eq]
  apply (Nat.mul_le_mul_left _ counts).trans
  rw [card_powersetCard,card_sdiff_of_subset (ha.trans ag),card_powersetCard]
  exact ratio hs hk small
 change _*S.card≤_
 rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.mul_zero]
 exact Nat.zero_le _
theorem average_cost {S:Finset (Family n t)} (hk:1≤K) (small:K*r≤G.card)
 (sub:S⊆G.powersetCard r) (R:Family n t):
 ∑A∈S,K^(R∩A).card≤2^R.card*(G.powersetCard r).card := by
 let f (B A:Family n t) := if B⊆A then K^B.card else 0
 have one (A:Family n t) (_h:A∈S):
  K^(R∩A).card≤∑B∈R.powerset,f B A := by
  apply le_trans _ (single_le_sum (f := fun B=>f B A)
   (fun _ _=>Nat.zero_le _) (mem_powerset.mpr (show R∩A⊆R from inter_subset_left)))
  unfold f
  rw [if_pos inter_subset_right]
 apply (sum_le_sum one).trans
 rw [sum_comm,←card_powerset,←Nat.nsmul_eq_mul,←sum_const]
 refine sum_le_sum fun B _=>?_
 apply le_trans _ (held hk small B)
 unfold f
 rw [←sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
 exact Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub))
end
end Designs.Protect
end
end
section
section
namespace Designs.Protect
open Finset Residual Extension Transversal
open scoped Classical
noncomputable section
variable {n k t d r K Y D κ M:ℕ} {G R:Family n t}
theorem conditional_cost {ι:Type} [Fintype ι] {U:ι→Family n t} {π:ι→ℝ}
 (h:Survival K U π) (R A:Family n t):
 ((K^R.card:ℕ):ℝ)*(∑i with R⊆A∪U i,π i)≤((K^(R∩A).card:ℕ):ℝ) := by
 have eq:(univ.filter fun i=>R⊆A∪U i)=univ.filter fun i=>R \ A⊆U i := by
  ext i
  simp only [mem_filter,mem_univ,true_and]
  constructor
  ·exact fun sub _ he=>(mem_union.mp (sub (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
  intro sub e he
  by_cases ha:e∈A
  ·exact mem_union_left _ ha
  exact mem_union_right _ (sub (mem_sdiff.mpr ⟨he,ha⟩))
 have cnt:K^R.card=K^(R∩A).card*K^(R \ A).card := by
  rw [←pow_add,card_inter_add_card_sdiff]
 rw [eq,cnt,Nat.cast_mul,mul_assoc]
 exact mul_le_of_le_one_right (Nat.cast_nonneg _) (h _)
variable {S:Finset (Family n t)} {ι:S→Type} [∀i,Fintype (ι i)]
 {U:∀i,ι i→Family n t} {π:∀i,ι i→ℝ}
def left (U:∀i,ι i→Family n t) (a: Σ i,ι i) := a.1.val∪U a.1 a.2
def wt (π:∀i,ι i→ℝ) (a: Σ i,ι i) := π a.1 a.2/S.card
theorem sum_div {α:Type} {T:Finset α} {f:α→ℝ} {d:ℝ}:
 (∑i∈T,f i)/d=∑i∈T,f i/d := by
 simp only [div_eq_mul_inv,sum_mul]
theorem wt_total (ne:S.Nonempty) (norm:∀i,∑j,π i j=1):
 ∑a,wt π a=1 := by
 have p:(0:ℝ)<S.card := Nat.cast_pos.mpr (card_pos.mpr ne)
 simp only [wt,Fintype.sum_sigma,←sum_div,norm,sum_const,card_univ,Fintype.card_coe,
  nsmul_eq_mul,mul_one,div_self p.ne']
theorem test (hk:1≤K) (small:K*r≤G.card) (sub:S⊆G.powersetCard r)
 (surv:∀i,Survival K (U i) (π i)) (R:Family n t):
 ((K^R.card:ℕ):ℝ)*(∑a with R⊆left U a,wt π a)≤
   ((2^R.card*(G.powersetCard r).card:ℕ):ℝ)/S.card := by
 rw [sum_filter,Fintype.sum_sigma]
 have row (i:S):
  (∑j:ι i,if R⊆left U ⟨i,j⟩ then wt π ⟨i,j⟩ else 0)=
    (∑j with R⊆i.val∪U i j,π i j)/S.card := by
  rw [sum_filter,sum_div]
  exact sum_congr rfl fun j _=>by
   by_cases h:R⊆i.val∪U i j
   ·rw [if_pos (show R⊆left U ⟨i,j⟩ from h),if_pos h];rfl
   rw [if_neg (show ¬R⊆left U ⟨i,j⟩ from h),if_neg h,zero_div]
 simp only [row,←sum_div,←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
 rw [mul_sum]
 apply (sum_le_sum (fun i _=>conditional_cost (surv i) R i.val)).trans
 rw [←Nat.cast_sum]
 apply Nat.cast_le.mpr
 rw [show (∑i:S,K^(R∩i.val).card)=∑A∈S,K^(R∩A).card from
  sum_attach S (fun A=>K^(R∩A).card)]
 exact average_cost hk small sub R
end
end Designs.Protect
end
end
section
section
namespace Designs.Protect
open Finset Residual Extension Transversal
open scoped Classical
noncomputable section
variable {n k t d r K Y D κ M:ℕ} {G R:Family n t}
theorem discount {s v u:ℕ} (p:0<s) (large:2*v≤3*u):
 2^s*v≤3^s*u := by
 cases s with
 | zero=>omega
 | succ s=>
   rw [pow_succ,pow_succ,mul_assoc,mul_assoc]
   exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) s) large
theorem mix {S:Finset (Family n t)} {ι:S→Type} [∀i,Fintype (ι i)]
 {U:∀i,ι i→Family n t} {π:∀i,ι i→ℝ}
 (hy:1≤Y) (small:3*Y*r≤G.card) (sub:S⊆G.powersetCard r)
 (large:2*(G.powersetCard r).card≤3*S.card) (ne:S.Nonempty)
 (norm:∀i,∑j,π i j=1)
 (surv:∀i,Survival (3*Y) (U i) (π i)):
 Survival Y (left U) (wt π) := by
 intro R
 by_cases e:R= ∅
 ·simp [e,wt_total ne norm]
 have cost := test (by omega) small sub surv R
 have p:0<((3^R.card:ℕ):ℝ) := by positivity
 apply (mul_le_mul_iff_right₀ p).mp
 rw [←mul_assoc,←Nat.cast_mul,←mul_pow,mul_one]
 apply cost.trans
 rw [div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ne)),←Nat.cast_mul]
 exact Nat.cast_le.mpr (discount (card_pos.mpr (nonempty_iff_ne_empty.mpr e)) large)
variable {A:Family n 1} {F X:Family n (d+1)}
theorem matching (hy:1≤Y) (small:3*Y*r≤A.card) (enough:n≤4*Y*r)
 {S:Finset (Family n 1)} (sub:S⊆A.powersetCard r)
 (large:2*(A.powersetCard r).card≤3*S.card)
 (h:∀i:S,Leftovers (3*Y) (A \ i.val) F X):
 MatchingData Y 1 (loadOf A) F X := by
 have ne:S.Nonempty := by
  have p:0<(A.powersetCard r).card := by
   rw [card_powersetCard]
   exact Nat.choose_pos ((Nat.le_mul_of_pos_left _ (by omega:0<3*Y)).trans small)
  exact card_pos.mp (by omega)
 choose ι inst U π pos norm surv stage using h
 let:∀i,Fintype (ι i) := inst
 refine ⟨Σ i,ι i,inferInstance,left U,wt π,
  fun z=>div_nonneg (pos z.1 z.2) (Nat.cast_nonneg _),wt_total ne norm,
  fun R _=>mix hy small sub large ne norm surv R,?_⟩
 rintro ⟨i,j⟩
 obtain ⟨ia,ic⟩ := mem_powersetCard.mp (sub i.property)
 obtain ⟨inc,done⟩ := stage i j
 constructor
 ·apply enough.trans
  apply Nat.mul_le_mul_left
  exact ic.ge.trans (card_le_card (show i.val⊆left U ⟨i,j⟩ from subset_union_left))
 have p := Partial.keep (show Disjoint (A \ i.val) i.val from sdiff_disjoint) inc done
 rwa [union_sdiff_of_subset ia] at p
end
end Designs.Protect
end
end
section
section
namespace Designs.Protect
open Finset Residual Extension Transversal
open scoped Classical
noncomputable section
variable {n k t d r K Y D κ M:ℕ} {G R:Family n t}
theorem to_sum {α:Type} (S:Finset α) (p:α→Prop) [DecidablePred p]:
 (S.filter p).card=∑a∈S,if p a then 1 else 0 := by
 rw [←sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
theorem average {α β:Type} [Fintype β] {T:Finset α} (ne:T.Nonempty)
 (P:α→β→Prop) {q:ℕ}
 (rare:∀a∈T,q*3*(univ.filter fun b=>¬P a b).card≤Fintype.card β):
 q*(univ.filter fun b=>¬2*T.card≤3*(T.filter fun a=>P a b).card).card≤
   Fintype.card β := by
 let B := univ.filter fun b=>¬2*T.card≤3*(T.filter fun a=>P a b).card
 let bad := fun b=>(T.filter fun a=>¬P a b).card
 have one (b:β) (hb:b∈B):T.card≤3*bad b := by
  have h := (mem_filter.mp hb).2
  have count:(T.filter fun a=>P a b).card+bad b=T.card := by
   unfold bad
   rw [to_sum,to_sum,←sum_add_distrib]
   have eq (a:α) (_:a∈T):
    (if P a b then (1:ℕ) else 0)+(if ¬P a b then 1 else 0)=1 := by
    by_cases p:P a b<;>simp [p]
   simp only [sum_congr rfl eq,sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  omega
 have both:(∑b,bad b)=∑a∈T,(univ.filter fun b=>¬P a b).card := by
  simp only [bad,to_sum]
  rw [sum_comm]
 have le := (sum_le_sum one).trans (sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _)
 rw [sum_const,Nat.nsmul_eq_mul,←mul_sum,both] at le
 apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ne)
 rw [Nat.mul_left_comm,Nat.mul_comm T.card]
 apply (Nat.mul_le_mul_left q le).trans
 rw [←Nat.mul_assoc,mul_sum]
 exact (sum_le_sum rare).trans_eq (by rw [sum_const,Nat.nsmul_eq_mul])
theorem filter_same {α:Type} {T:Finset α} {p:α→Prop} {a b:DecidablePred p}:
 @Finset.filter α p a T⊆@Finset.filter α p b T := by
 rw [Subsingleton.elim a b]
theorem many_inputs {α:Type} {T:Finset α} (ne:T.Nonempty) (hn:3≤n)
 (P:α→Family n k→Prop) (rare:∀a∈T,Reliable t κ (M+1) (P a)):
 Reliable t κ M (fun X=>2*T.card≤3*(T.filter fun a=>P a X).card) := by
 intro m size
 refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  (average (q := n^M) ne (fun a (x:Lists n k t m)=>P a (seen x)) ?_)
 ·exact filter_same
 intro a ha
 have h := rare a ha m size
 rw [pow_succ] at h
 refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) (card_le_card ?_)).trans h
 exact fun x h=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
end
end Designs.Protect
end
end
section
section
namespace Designs.Reserve
open Finset Balance Residual
open scoped Classical
noncomputable section
variable {n k t:ℕ} {A V W P J:Family n t} {Q X F:Family n k}
 {tiles:Finset (Family n t)}
theorem div_right (dj:Disjoint J V) (h:Divisible k (loadOf (J∪V)))
 (base:Divisible k (loadOf J)):Divisible k (loadOf V) := by
 have add:loadOf (J∪V)=fun e=>loadOf J e+loadOf V e := by
  funext e
  by_cases a:e∈J
  ·simp [loadOf,a,disjoint_left.mp dj a]
  simp [loadOf,a]
 intro j hj U
 have s := h j hj U
 rw [add,sum_add_distrib] at s
 exact (Nat.dvd_add_iff_right (base j hj U)).mpr s
end
end Designs.Reserve
end
end
section
section
namespace Designs.Reserve
open Finset Balance Residual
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
theorem dense_remove (ht:1≤t) (host:Dense (2*D) G)
 (small:2*D*delta (t-1) R≤n):Dense D (G \ R) := by
 obtain ⟨C,zero,down,rows,ext⟩ := host
 let H := C \ R.image Subtype.val
 have low (S:Finset (Fin n)) (h:S.card<t):S∉R.image Subtype.val := by
  intro a
  obtain ⟨e,_,rfl⟩ := mem_image.mp a
  rw [e.property] at h
  exact Nat.lt_irrefl _ h
 refine ⟨H,mem_sdiff.mpr ⟨zero,low ∅ (by simpa)⟩,?_,?_,?_⟩
 ·intro U hu
  obtain ⟨u,out⟩ := mem_sdiff.mp hu
  refine ⟨(down U u).1,fun S hs=>?_⟩
  by_cases h:S=U
  ·exact h.symm▸hu
  exact mem_sdiff.mpr ⟨(down U u).2 _ hs,low S
   ((card_lt_card ⟨hs,fun hu=>h (Subset.antisymm hs hu)⟩).trans_le (down U u).1)⟩
 ·intro e
  have h:e.val∈R.image Subtype.val↔e∈R :=
   ⟨fun h=>by
    obtain ⟨f,hf,a⟩ := mem_image.mp h
    exact (show f=e from Subtype.ext a)▸hf,fun h=>mem_image_of_mem _ h⟩
  simp only [H,mem_sdiff,h,rows]
 intro U hu _top
 let B := univ.filter fun x:Fin n=>x∈U∨insert x U∉C
 let L := univ.filter fun x:Fin n=>x∉U∧insert x U∈R.image Subtype.val
 have cover:(univ.filter fun x:Fin n=>x∈U∨insert x U∉H)⊆B∪L := by
  intro x hx
  by_cases b:x∈B
  ·exact mem_union_left _ b
  have no:¬(x∈U∨insert x U∉C) := fun h=>b (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨out,p⟩ := not_or.mp no
  have bad := (mem_filter.mp hx).2.resolve_left out
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,out,
   by_contra fun h=>bad (mem_sdiff.mpr ⟨not_not.mp p,h⟩)⟩)
 have a:2*D*B.card≤n := ext U (mem_sdiff.mp hu).1 _top
 have b:2*D*L.card≤n := (Nat.mul_le_mul_left _ (lost_le U R)).trans small
 apply (Nat.mul_le_mul_left D ((card_le_card cover).trans (card_union_le _ _))).trans
 rw [Nat.mul_add]
 rw [Nat.mul_assoc] at a b
 omega
theorem chain (ht:t≤k) (one:∀e,g e≤1)
 (h:Partial g (loadOf G) F X) (s:Partial (loadOf G) (loadOf W) F Y):
 Partial g (loadOf W) F (X∪Y) := by
 let U := univ.filter fun e=>g e=1
 have eq:g=loadOf U := by
  funext e
  have := one e
  simp only [loadOf,U,mem_filter,mem_univ,true_and]
  split<;>omega
 rw [eq] at h ⊢
 rw [union_comm]
 exact Repair.combine ht h s
theorem absorbs_mono (h:Absorbs R P F X) (s:X⊆Y):Absorbs R P F Y :=
 ⟨h.sub,fun U u d=>fill_mono s (h.fill U u d)⟩
theorem pilot_mono {C:ℕ} (s:X⊆Y) (h:Pilot D C g F X):Pilot D C g F Y := by
 obtain ⟨R,P,G,a,d,b,⟨Q,f,q,e⟩,m⟩ := h
 exact ⟨R,P,G,absorbs_mono a s,d,b,⟨Q,f,q.trans s,e⟩,m⟩
end
end Designs.Reserve
end
end
section
section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section
variable {n t k A:ℕ} {G:Family n t} {Q B:Family n k}
 {M H:Finset (Finset (Fin n))} {U S:Finset (Fin n)}
def Live (H:Finset (Finset (Fin n))) (U:Finset (Fin n)) :=
 ∀S∈H,¬S⊆U
theorem live_down {V:Finset (Fin n)} (h:Live H U) (sub:V⊆U):Live H V :=
 fun _ hs s=>h _ hs (s.trans sub)
def owing (M:Finset (Finset (Fin n))) (G:Family n t) (U:Finset (Fin n)) :=
 G.filter fun e=>∃S∈M,S⊆e.val∧¬S⊆U
def weight (M H:Finset (Finset (Fin n))) (G:Family n t) (Q:Family n k)
    (U:Finset (Fin n)) :=
 if Live H U then degree Q U+degree (owing M G U) U else 0
def Capacity (A:ℕ) (M H:Finset (Finset (Fin n))) (G:Family n t) (Q:Family n k) :=
 ∀U:Finset (Fin n),U.card<t→A^(t-U.card)*weight M H G Q U≤n^(t-U.card)
theorem weight_sum (hk:t≤k) (U:Finset (Fin n)):
 ∑x:Fin n,weight M H G Q (insert x U)≤k*weight M H G Q U := by
 by_cases hu:Live H U
 ·have h (x:Fin n) (_:x∈(univ:Finset (Fin n))):
   weight M H G Q (insert x U)≤
    degree Q (insert x U)+degree (owing M G U) (insert x U) := by
   rw [weight]
   split
   ·refine Nat.add_le_add_left (degree_mono ?_ _) _
    intro e he
    obtain ⟨a,S,b,c,d⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨a,S,b,c,fun s=>d (s.trans (subset_insert _ _))⟩
   exact Nat.zero_le _
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,Request.degree_sum,Request.degree_sum,weight,if_pos hu,Nat.mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
 have dead (x:Fin n):¬Live H (insert x U) := fun h=>hu (live_down h (subset_insert _ _))
 simp [weight,dead]
def Safe (A t:ℕ) (w:Finset (Fin n)→ℕ) (S:Finset (Fin n)) (T:Face n k) :=
 ∀U⊆T.val,U.card<t→t<(S∪U).card→
  A^(t-U.card)*(w U+1)≤n^(t-U.card)
theorem row_between (ht:t≤k) (T:Face n k) (sub:U⊆T.val) (le:U.card≤t):
 ∃e:Face n t,U⊆e.val∧e.val⊆T.val := by
 have eq := interval_card (t := t) (⟨U,rfl⟩:Face n U.card) T.val le sub
 rw [T.property] at eq
 obtain ⟨e,h⟩ := card_pos.mp (lt_of_lt_of_eq (Nat.choose_pos (Nat.sub_le_sub_right ht U.card)) eq.symm)
 exact ⟨e,(mem_filter.mp h).2⟩
theorem one_through (pack:IsPacking t B) (big:t≤U.card):degree B U≤1 := by
 obtain ⟨V,vu,v⟩ := exists_subset_card_eq big
 let e:Face n t := ⟨V,v⟩
 refine le_trans ?_ ((degree_le_delta B e).trans pack)
 exact card_le_card fun T h=>
  mem_filter.mpr ⟨(mem_filter.mp h).1,vu.trans (mem_filter.mp h).2⟩
theorem mandatory (ht:t≤k) (hs:S∈M) (no:¬S⊆U) (le:(S∪U).card≤t)
 (legalB:∀T∈B,S⊆T.val∧∀e:Face n t,e.val⊆T.val→e∈G)
 (pack:IsPacking t B):
 degree B U+degree (owing M (G \ covered t B) U) U≤degree (owing M G U) U := by
 let V := (owing M G U).filter fun e=>U⊆e.val
 let R := V∩covered t B
 have lift (T:Face n k) (h:T∈B.filter fun T=>U⊆T.val):
  ∃e∈R,e.val⊆T.val := by
  obtain ⟨hb,tu⟩ := mem_filter.mp h
  obtain ⟨ts,ok⟩ := legalB T hb
  obtain ⟨e,sub,inc⟩ := row_between ht T (union_subset ts tu) le
  exact ⟨e,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
   ⟨ok e inc,S,hs,subset_union_left.trans sub,no⟩,subset_union_right.trans sub⟩,
   Thin.cover_mem.mpr ⟨T,hb,inc⟩⟩,inc⟩
 have bound:degree B U≤R.card := by
  choose e mem inc using lift
  apply card_le_card_of_injective (f := fun T=>⟨e T.val T.property,mem T.val T.property⟩)
  rintro ⟨T,hT⟩ ⟨W,hW⟩ a
  apply Subtype.ext
  have eq:e T hT=e W hW := congrArg Subtype.val a
  have atMost := (degree_le_delta B (e T hT)).trans pack
  exact card_le_one.mp atMost T (mem_filter.mpr ⟨(mem_filter.mp hT).1,inc T hT⟩)
   W (mem_filter.mpr ⟨(mem_filter.mp hW).1,by rw [eq];exact inc W hW⟩)
 have sub:((owing M (G \ covered t B) U).filter fun e=>U⊆e.val)⊆V \ covered t B := by
  intro e he
  obtain ⟨h,inc⟩ := mem_filter.mp he
  obtain ⟨g,s⟩ := mem_filter.mp h
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp g).1,s⟩,inc⟩,
   (mem_sdiff.mp g).2⟩
 exact (Nat.add_le_add bound (card_le_card sub)).trans_eq (card_inter_add_card_sdiff _ _)
theorem pay (ht:t≤k) (hs:S∈M) (cap:Capacity A M H G Q)
 (leg:∀T∈B,S⊆T.val∧∀e:Face n t,e.val⊆T.val→e∈G)
 (pack:IsPacking t B) (dj:Disjoint Q B)
 (safe:∀T∈B,Safe A t (weight M H G Q) S T):
 Capacity A M (insert S H) (G \ covered t B) (Q∪B) := by
 intro U hu
 by_cases live:Live (insert S H) U
 case neg=>simp [weight,live]
 have old:Live H U := fun T h=>live T (mem_insert_of_mem h)
 have no := live S (mem_insert_self _ _)
 have dec:degree (owing M (G \ covered t B) U) U≤degree (owing M G U) U := by
  apply degree_mono
  intro e h
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨(mem_sdiff.mp a).1,b⟩
 rw [weight,if_pos live,degree_union dj]
 have prev := cap U hu
 rw [weight,if_pos old] at prev
 by_cases le:(S∪U).card≤t
 ·rw [Nat.add_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left
   (mandatory ht hs no le leg pack) _)).trans prev
 by_cases pos:0<degree B U
 ·obtain ⟨T,hT⟩ := card_pos.mp pos
  obtain ⟨hb,sub⟩ := mem_filter.mp hT
  have bound := safe T hb U sub hu (lt_of_not_ge le)
  rw [weight,if_pos old] at bound
  have eq:degree B U=degree B (S∪U) := by
   unfold degree
   congr 1
   ext T
   simp only [mem_filter,union_subset_iff]
   exact ⟨fun h=>⟨h.1,(leg T h.1).1,h.2⟩,fun h=>⟨h.1,h.2.2⟩⟩
  have atMost := one_through pack (lt_of_not_ge le).le
  exact (Nat.mul_le_mul_left _ (by omega:degree Q U+degree B U+
   degree (owing M (G \ covered t B) U) U≤degree Q U+degree (owing M G U) U+1)).trans bound
 rw [Nat.eq_zero_of_not_pos pos,Nat.add_zero]
 exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left dec _)).trans prev
end
end Designs.Link
end
end
section
section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section
variable {n t k A m:ℕ} {M:Finset (Finset (Fin n))} {U:Finset (Fin n)}
def closing (M:Finset (Finset (Fin n))) (U:Finset (Fin n)) :=
 univ.filter fun x=>x∉U∧∃S∈M,S⊆insert x U∧¬S⊆U
def Few (t m:ℕ) (M:Finset (Finset (Fin n))) :=
 ∀U:Finset (Fin n),U.card<t→(closing M U).card≤ m
theorem owing_bound (few:Few t m M) (G:Family n t) (r:ℕ)
 (size:U.card+r=t):
 n*degree (owing M G U) U≤r*m*n^r := by
 induction r generalizing U with
 | zero=>
   have z:((owing M G U).filter fun e=>U⊆e.val)= ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨h,s⟩ := mem_filter.mp he
    obtain ⟨_,S,_,a,b⟩ := mem_filter.mp h
    exact b (a.trans (eq_of_subset_of_card_le s (by rw [e.property];omega)).ge)
   simp [degree,z]
 | succ r ih=>
   let V := univ \ U
   let E (x:Fin n) := (owing M G (insert x U)).filter fun e=>insert x U⊆e.val
   let D (x:Fin n) := G.filter fun e=>insert x U⊆e.val
   have sub:((owing M G U).filter fun e=>U⊆e.val)⊆
    (V.biUnion E)∪((closing M U).biUnion D) := by
    intro e he
    obtain ⟨h,s⟩ := mem_filter.mp he
    obtain ⟨g,S,hs,a,b⟩ := mem_filter.mp h
    obtain ⟨x,hx,no⟩ := not_subset.mp b
    have ex := insert_subset (a hx) s
    by_cases c:S⊆insert x U
    ·exact mem_union_right _ (mem_biUnion.mpr ⟨x,
      mem_filter.mpr ⟨mem_univ _,no,S,hs,c,b⟩,mem_filter.mpr ⟨g,ex⟩⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,no⟩,
     mem_filter.mpr ⟨mem_filter.mpr ⟨g,S,hs,a,c⟩,ex⟩⟩)
   have left:n*(V.biUnion E).card≤n*(r*m*n^r) := by
    apply (Nat.mul_le_mul_left n card_biUnion_le).trans
    rw [mul_sum]
    apply (sum_le_sum (g := fun _=>r*m*n^r) (fun x hx=>?_)).trans
    ·rw [sum_const,Nat.nsmul_eq_mul]
     exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin _))
    exact ih (U := insert x U) (by rw [card_insert_of_notMem (mem_sdiff.mp hx).2];omega)
   have right:((closing M U).biUnion D).card≤ m*n^r := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _=>n^r) (fun x hx=>?_)).trans
    ·rw [sum_const,Nat.nsmul_eq_mul]
     exact Nat.mul_le_mul_right _ (few U (by omega))
    have eq := card_insert_of_notMem (mem_filter.mp hx).2.1
    have up := full_degree_le (k := t) (⟨insert x U,eq⟩:Face n (U.card+1)) (by omega)
    rw [show t-(U.card+1)=r by omega] at up
    exact (degree_mono (subset_univ G) (insert x U)).trans up
   apply (Nat.mul_le_mul_left n ((card_le_card sub).trans (card_union_le _ _))).trans
   rw [Nat.mul_add]
   exact (Nat.add_le_add left (Nat.mul_le_mul_left _ right)).trans_eq (by ring)
theorem start (hn:0<n) (ha:1≤A) (few:Few t m M) (small:A^t*t*m≤n)
 (G:Family n t):Capacity A M ∅ G (∅ :Family n k) := by
 intro U hu
 have live:Live ∅ U := by simp [Live]
 have z:degree (∅ :Family n k) U=0 := by simp [degree]
 rw [weight,if_pos live,z,zero_add]
 apply Nat.le_of_mul_le_mul_left _ hn
 let r := t-U.card
 have le:r≤t := Nat.sub_le _ _
 calc
  _=A^r*(n*degree (owing M G U) U) := by unfold r;ring
  _≤A^r*(r*m*n^r) := Nat.mul_le_mul_left _ (owing_bound few G r (by unfold r;omega))
  _=(A^r*r*m)*n^r := by ring
  _≤_ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _
   (Nat.mul_le_mul (Nat.pow_le_pow_right ha le) le)).trans small)
end
end Designs.Link
end
end
section
section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section
variable {n t k A:ℕ} {w:Finset (Fin n)→ℕ} {R:Finset (Fin n)}
def Cap (A t:ℕ) (w:Finset (Fin n)→ℕ) :=
 ∀U:Finset (Fin n),U.card<t→A^(t-U.card)*w U≤n^(t-U.card)
def Sums (k:ℕ) (w:Finset (Fin n)→ℕ) :=
 ∀U,∑x:Fin n,w (insert x U)≤k*w U
def unsafeBlocks (A t k:ℕ) (w:Finset (Fin n)→ℕ) (R:Finset (Fin n)):Family n k :=
 univ.filter fun T=>¬Safe A t w R T
def blocked (A t:ℕ) (w:Finset (Fin n)→ℕ) (S:Finset (Fin n)) :=
 univ.filter fun x=>S.card<t∧x∉S∧¬A^(t-(insert x S).card)*(w (insert x S)+1)≤n^(t-(insert x S).card)
theorem blocked_bound (hn:0<n) (ha:A≤n)
 (budget:Cap A t w) (stepSum:Sums k w) (S:Finset (Fin n)):
 A*(blocked A t w S).card≤2*k*n := by
 by_cases h:S.card<t
 case neg=>simp [blocked,h]
 let r := t-(S.card+1)
 have prev:t-S.card=r+1 := by unfold r;omega
 have pos:0<n^r := Nat.pow_pos hn
 have step (x:Fin n) (hx:x∈blocked A t w S):
  n^r≤2*A^r*w (insert x S) := by
  obtain ⟨_,_,new,bad⟩ := mem_filter.mp hx
  rw [card_insert_of_notMem new] at bad
  have lt:n^r<A^r*(w (insert x S)+1) := lt_of_not_ge bad
  have nz:0<w (insert x S) := by
   by_contra! he
   rw [Nat.eq_zero_of_le_zero he,zero_add,mul_one] at lt
   exact lt.not_ge (Nat.pow_le_pow_left ha _)
  have le := Nat.mul_le_mul_left (A^r)
   (show w (insert x S)+1≤2*w (insert x S) by omega)
  exact (lt.le.trans le).trans_eq (by ring)
 have s := sum_le_sum step
 rw [sum_const,Nat.nsmul_eq_mul,←mul_sum] at s
 have bound := (sum_le_univ_sum_of_nonneg (s := blocked A t w S)
  (f := fun x=>w (insert x S)) (fun _=>Nat.zero_le _)).trans
  (stepSum S)
 have b := budget S h
 rw [prev,pow_succ,pow_succ] at b
 apply Nat.le_of_mul_le_mul_right _ pos
 calc
  _=A*((blocked A t w S).card*n^r) := Nat.mul_assoc ..
  _≤A*(2*A^r*(k*w S)) :=
   Nat.mul_le_mul_left _ (s.trans (Nat.mul_le_mul_left _ bound))
  _=2*k*(A^r*A*w S) := by ring
  _≤2*k*(n^r*n) := Nat.mul_le_mul_left _ b
  _=_ := by ring
def obstruction (A t:ℕ) (w:Finset (Fin n)→ℕ) (U:Face n (k-1)) :=
 U.val.powerset.biUnion fun S=>(blocked A t w S).image fun x=>insert x U.val
theorem obstruction_size (hn:0<n) (ha:A≤n)
 (budget:Cap A t w) (stepSum:Sums k w) (U:Face n (k-1)):
 A*(obstruction A t w U).card≤2^k*(2*k*n) := by
 unfold obstruction
 apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
 rw [mul_sum]
 apply (sum_le_sum (g := fun _=>2*k*n) (fun S _=>
  (Nat.mul_le_mul_left _ card_image_le).trans (blocked_bound hn ha budget stepSum S))).trans
 rw [sum_const,Nat.nsmul_eq_mul,card_powerset,U.property]
 exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 1))
theorem unsafe_count (hk:t<k) (hn:2*k≤n) (ha:A≤n)
 (budget:Cap A t w) (stepSum:Sums k w) (e:Face n t) (se:R⊆e.val):
 A*degree (unsafeBlocks A t k w R) e.val≤
  Request.cost k*B n k t := by
 let D := (univ:Family n (k-1)).filter fun U=>e.val⊆U.val
 have count:degree (unsafeBlocks A t k w R) e.val≤
  (D.biUnion (obstruction A t w)).card := by
  apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ eq=>Subtype.ext eq)
  intro T h
  obtain ⟨a,inc⟩ := mem_filter.mp h
  have no := (mem_filter.mp a).2
  unfold Safe at no
  push Not at no
  obtain ⟨S,hS,ss,big,bad⟩ := no
  have ne:¬S⊆e.val := by
   intro sub
   exact big.not_ge ((card_le_card (union_subset se sub)).trans e.property.le)
  obtain ⟨x,hx,hxe⟩ := not_subset.mp ne
  have hxT := hS hx
  let U:Face n (k-1) := ⟨T.val.erase x,by rw [card_erase_of_mem hxT,T.property]⟩
  have hU:U∈D := mem_filter.mpr ⟨mem_univ _,subset_erase.mpr ⟨inc,hxe⟩⟩
  have obs:x∈blocked A t w (S.erase x) := by
   have pos := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
   refine mem_filter.mpr ⟨mem_univ _,?_,notMem_erase _ _,?_⟩
   ·rw [card_erase_of_mem hx]
    omega
   rw [insert_erase hx]
   exact bad.not_ge
  exact mem_biUnion.mpr ⟨U,hU,mem_biUnion.mpr ⟨_,mem_powerset.mpr
   (erase_subset_erase x hS),mem_image.mpr ⟨x,obs,insert_erase hxT⟩⟩⟩
 apply (Nat.mul_le_mul_left _ (count.trans card_biUnion_le)).trans
 rw [mul_sum]
 apply (sum_le_sum (fun U _=>obstruction_size (by omega) ha budget stepSum U)).trans
 rw [sum_const,Nat.nsmul_eq_mul]
 have h:D.card*n≤B n k t*(2*k) := Request.shadow_bound hk hn e
 calc
  _=(2^k*(2*k))*(D.card*n) := by ring
  _≤(2^k*(2*k))*(B n k t*(2*k)) := Nat.mul_le_mul_left _ h
  _=_ := by unfold Request.cost;ring
end
end Designs.Link
end
end
section
section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section
variable {n t k A m D:ℕ} {M H:Finset (Finset (Fin n))}
 {G:Family n t} {Q:Family n k} {U:Finset (Fin n)}
theorem loss (ht:1≤t) (hk:t≤k) (cap:Capacity A M H (G \ covered t Q) Q)
 (hu:U.card<t) (live:Live H U) (big:3*D*(d k t+1)≤A):
 3*D*(univ.filter fun x:Fin n=>x∉U∧insert x U∈
   (covered t Q).image Subtype.val).card≤n := by
 by_cases top:U.card=t-1
 ·let e:Face n (t-1) := ⟨U,top⟩
  have cnt:(univ.filter fun x:Fin n=>x∉U∧insert x U∈
   (covered t Q).image Subtype.val).card≤degree (covered t Q) U := by
   let E := (covered t Q).filter fun f=>U⊆f.val
   refine le_trans ?_ (card_image_le (s := E) (f := Subtype.val))
   apply card_le_card_of_injOn (fun x=>insert x U)
   ·intro x hx
    obtain ⟨f,hf,h⟩ := mem_image.mp (mem_filter.mp hx).2.2
    exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,h.symm▸subset_insert _ _⟩,h⟩
   intro x hx y _ h
   change insert x U=insert y U at h
   exact (mem_insert.mp (show x∈insert y U by rw [←h];exact mem_insert_self _ _)).resolve_right
    (mem_filter.mp hx).2.1
  have b := cap U hu
  rw [weight,if_pos live,top,show t-(t-1)=1 by omega,pow_one,pow_one] at b
  have le:A*degree Q U≤n := (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans b
  have c := covered_degree_le (t := t) Q e (by omega)
  have eq:L k t (t-1)=d k t+1 := by
   rw [L,show t-(t-1)=1 by omega,Nat.choose_one_right]
   unfold d
   omega
  rw [eq] at c
  apply (Nat.mul_le_mul_left _ (cnt.trans c)).trans
  rw [Nat.mul_comm (degree Q _),←Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ big).trans le
 have empty:(univ.filter fun x:Fin n=>x∉U∧insert x U∈
  (covered t Q).image Subtype.val)= ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨_,out,h⟩ := mem_filter.mp hx
  obtain ⟨e,_,a⟩ := mem_image.mp h
  have b := congrArg card a
  rw [e.property,card_insert_of_notMem out] at b
  omega
 rw [empty,card_empty,Nat.mul_zero]
 exact Nat.zero_le _
theorem density (ht:1≤t) (hk:t≤k) (host:Dense (3*D) G)
 (few:Few t m M) (small:3*D*m≤n) (big:3*D*(d k t+1)≤A)
 (inc:H⊆M) (pos:∀S∈M,S.Nonempty)
 (surv:∀e∈G \ covered t Q,Live H e.val)
 (cap:Capacity A M H (G \ covered t Q) Q):Dense D (G \ covered t Q) := by
 obtain ⟨C,zero,down,rows,ext⟩ := host
 let R := (covered t Q).image Subtype.val
 let X := (C \ R).filter (Live H)
 have low (S:Finset (Fin n)) (h:S.card<t):S∉R := by
  intro a
  obtain ⟨e,_,rfl⟩ := mem_image.mp a
  rw [e.property] at h
  exact Nat.lt_irrefl _ h
 have init:Live H ∅ := fun S hs a=>(pos S (inc hs)).ne_empty (subset_empty.mp a)
 refine ⟨X,mem_filter.mpr ⟨mem_sdiff.mpr ⟨zero,low ∅ (by simpa)⟩,init⟩,?_,?_,?_⟩
 ·intro U hu
  obtain ⟨z,l⟩ := mem_filter.mp hu
  obtain ⟨u,out⟩ := mem_sdiff.mp z
  refine ⟨(down U u).1,fun V hv=>?_⟩
  by_cases h:V=U
  ·exact h.symm▸hu
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(down U u).2 _ hv,low V
   ((card_lt_card ⟨hv,fun a=>h (Subset.antisymm hv a)⟩).trans_le (down U u).1)⟩,
     live_down l hv⟩
 ·intro e
  have h:e.val∈R↔e∈covered t Q :=
   ⟨fun h=>by
    obtain ⟨f,hf,a⟩ := mem_image.mp h
    exact (show f=e from Subtype.ext a)▸hf,fun h=>mem_image_of_mem _ h⟩
  simp only [X,mem_filter,mem_sdiff,h,rows]
  exact ⟨fun a=>⟨a,surv _ (mem_sdiff.mpr ⟨(rows e).mpr a.1,a.2⟩)⟩,And.left⟩
 intro U hu top
 obtain ⟨z,l⟩ := mem_filter.mp hu
 let B := univ.filter fun x:Fin n=>x∈U∨insert x U∉C
 let E := univ.filter fun x:Fin n=>x∉U∧insert x U∈R
 have sub:(univ.filter fun x:Fin n=>x∈U∨insert x U∉X)⊆
  B∪closing M U∪E := by
  intro x hx
  by_cases b:x∈B
  ·exact mem_union_left _ (mem_union_left _ b)
  have no:¬(x∈U∨insert x U∉C) := fun h=>b (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨out,p⟩ := not_or.mp no
  by_cases e:insert x U∈R
  ·exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,out,e⟩)
  have bad := (mem_filter.mp hx).2.resolve_left out
  have dead:¬Live H (insert x U) := fun a=>
   bad (mem_filter.mpr ⟨mem_sdiff.mpr ⟨not_not.mp p,e⟩,a⟩)
  unfold Live at dead
  push Not at dead
  obtain ⟨S,hS,ok⟩ := dead
  exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,out,S,inc hS,ok,l S hS⟩))
 have a:3*D*B.card≤n := ext U (mem_sdiff.mp z).1 top
 have b:3*D*(closing M U).card≤n := (Nat.mul_le_mul_left _ (few U top)).trans small
 have c:3*D*E.card≤n := loss ht hk cap top l big
 apply (Nat.mul_le_mul_left D (((card_le_card sub).trans (card_union_le _ _)).trans
  (Nat.add_le_add_right (card_union_le _ _) _))).trans
 rw [Nat.mul_add,Nat.mul_add]
 rw [Nat.mul_assoc] at a b c
 omega
end
end Designs.Link
end
end
section
section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section
variable {n t k r l D:ℕ} {G:Family n t} {S U:Finset (Fin n)}
 {e:Face n t} {u:Face n r}
def through (r:ℕ) (S:Finset (Fin n)) (G:Family n t):Family n r :=
 univ.filter fun u=>∃e∈G,e.val=S∪u.val
theorem separate (ht:S.card+r=t) (h:e.val=S∪u.val):Disjoint S u.val := by
 apply disjoint_iff_inter_eq_empty.mpr
 have a := card_union_add_card_inter S u.val
 rw [←h,e.property,u.property] at a
 exact card_eq_zero.mp (by omega)
theorem apart (ht:S.card+r=t) (h:u∈through r S G):Disjoint S u.val := by
 obtain ⟨e,_,a⟩ := (mem_filter.mp h).2
 exact separate ht a
def cut (ht:S.card+r=t) (e:Face n t) (s:S⊆e.val):Face n r :=
 ⟨e.val \ S,by rw [card_sdiff_of_subset s,e.property,←ht,Nat.add_sub_cancel_left]⟩
def joinFace (ht:S.card+r=t) (u:Face n r) (d:Disjoint S u.val):Face n t :=
 ⟨S∪u.val,by rw [card_union_of_disjoint d,u.property,ht]⟩
theorem cut_spec (ht:S.card+r=t) (e:Face n t) (s:S⊆e.val):
 e.val=S∪(cut ht e s).val := by
 change e.val=S∪(e.val \ S)
 rw [union_comm,sdiff_union_of_subset s]
theorem unique_cut (ht:S.card+r=t) (s:S⊆e.val) (eq:e.val=S∪u.val):
 cut ht e s=u := by
 apply Subtype.ext
 change e.val \ S=u.val
 have dj := separate ht eq
 rw [eq]
 ext x
 simp only [mem_sdiff,mem_union]
 exact ⟨fun h=>h.1.resolve_left h.2,fun h=>⟨Or.inr h,disjoint_right.mp dj h⟩⟩
theorem cut_mem (ht:S.card+r=t) (s:S⊆e.val):
 cut ht e s∈through r S G↔e∈G := by
 constructor
 ·intro h
  obtain ⟨v,hv,a⟩ := (mem_filter.mp h).2
  exact (show v=e from Subtype.ext (a.trans (cut_spec ht e s).symm))▸hv
 exact fun h=>mem_filter.mpr ⟨mem_univ _,e,h,cut_spec ht e s⟩
theorem through_degree (ht:S.card+r=t) (G:Family n t) (dj:Disjoint S U):
 degree (through r S G) U=degree G (S∪U) := by
 symm
 unfold degree
 apply card_bij (fun e h=>cut ht e (subset_union_left.trans (mem_filter.mp h).2))
 ·intro e h
  obtain ⟨he,s⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨(cut_mem ht _).mpr he,fun x hx=>
   mem_sdiff.mpr ⟨s (mem_union_right _ hx),disjoint_right.mp dj hx⟩⟩
 ·intro e he f hf a
  apply Subtype.ext
  exact (cut_spec ht e (subset_union_left.trans (mem_filter.mp he).2)).trans
   ((congrArg (fun u:Face n r=>S∪u.val) a).trans
     (cut_spec ht f (subset_union_left.trans (mem_filter.mp hf).2)).symm)
 intro u hu
 obtain ⟨h,s⟩ := mem_filter.mp hu
 obtain ⟨e,he,eq⟩ := (mem_filter.mp h).2
 have sub:S∪U⊆e.val := by rw [eq];exact union_subset_union (Subset.refl _) s
 exact ⟨e,mem_filter.mpr ⟨he,sub⟩,unique_cut ht _ eq⟩
theorem dvd_iff:Divisible k (loadOf G)↔
 ∀j<t,∀U:Face n j,L k t j∣degree G U.val := by
 have eq (j) (U:Face n j):
  (∑e:Face n t with U.val⊆e.val,loadOf G e)=degree G U.val := by
  simp only [loadOf,←card_filter,filter_filter,degree]
  congr 1
  ext e
  simp [and_comm]
 simp only [Divisible,eq]
theorem through_div (ht:S.card+r=t) (hk:S.card+l=k)
 (div:Divisible k (loadOf G)):Divisible l (loadOf (through r S G)) := by
 rw [dvd_iff]
 intro j hj U
 by_cases d:Disjoint S U.val
 ·let W:Face n (S.card+j) := ⟨S∪U.val,by rw [card_union_of_disjoint d,U.property]⟩
  have h := dvd_iff.mp div (S.card+j) (by omega) W
  rw [L,show k-(S.card+j)=l-j by omega,show t-(S.card+j)=r-j by omega] at h
  rw [through_degree ht G d]
  exact h
 have z:((through r S G).filter fun u=>U.val⊆u.val)= ∅ := by
  apply eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨a,b⟩ := mem_filter.mp hu
  exact d ((apart ht a).mono_right b)
 rw [degree,z,card_empty]
 exact dvd_zero _
theorem through_dense (ht:S.card+r=t) (dense:Dense D G)
 (active:∃e∈G,S⊆e.val):Dense D (through r S G) := by
 obtain ⟨C,_,down,rows,ext⟩ := dense
 obtain ⟨e,h,s⟩ := active
 let Y := (univ:Finset (Finset (Fin n))).filter fun U=>Disjoint S U∧S∪U∈C
 have he:S∈C := (down _ ((rows e).mp h)).2 _ s
 refine ⟨Y,by simp [Y,he],?_,?_,?_⟩
 ·intro U hu
  obtain ⟨_,d,c⟩ := mem_filter.mp hu
  have a := (down _ c).1
  rw [card_union_of_disjoint d] at a
  exact ⟨by omega,fun V hv=>mem_filter.mpr ⟨mem_univ _,d.mono_right hv,
   (down _ c).2 _ (union_subset_union (Subset.refl _) hv)⟩⟩
 ·intro u
  constructor
  ·intro h
   obtain ⟨f,hf,eq⟩ := (mem_filter.mp h).2
   exact mem_filter.mpr ⟨mem_univ _,separate ht eq,by rw [←eq];exact (rows f).mp hf⟩
  intro h
  obtain ⟨_,d,c⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _,joinFace ht u d,(rows _).mpr c,rfl⟩
 intro U hu lt
 obtain ⟨_,dj,c⟩ := mem_filter.mp hu
 apply le_trans _ (ext _ c (by rw [card_union_of_disjoint dj];omega))
 apply Nat.mul_le_mul_left
 apply card_le_card
 intro x hx
 refine mem_filter.mpr ⟨mem_univ _,or_iff_not_imp_left.mpr fun a b=>?_⟩
 have no := not_or.mp (mt mem_union.mpr a)
 apply (mem_filter.mp hx).2.resolve_left no.2
 exact mem_filter.mpr ⟨mem_univ _,disjoint_insert_right.mpr ⟨no.1,dj⟩,by
  rw [union_insert];exact b⟩
end
end Designs.Link
end
end
section
section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section
variable {n t k r l D A:ℕ} {G:Family n t} {S:Finset (Fin n)}
 {F:Family n k} {w:Finset (Fin n)→ℕ}
def bans (A l r:ℕ) (w:Finset (Fin n)→ℕ) (S:Finset (Fin n))
    (G:Family n t) (F:Family n k):Family n l :=
 (through l S (Repair.ban G F∪unsafeBlocks A t k w S)).filter fun T=>
   ∀u:Face n r,u.val⊆T.val→u∈through r S G
theorem costs (hk:t<k) (hn:2*(k+t)≤n) (ha:A≤n)
 (big:2*D*Request.cost k≤A)
 (dense:Dense (Repair.need k t D) G)
 (sparse:Repair.need k t D*delta t F≤B n k t)
 (budget:Cap A t w) (sum:Sums k w)
 (e:Face n t) (he:e∈G) (s:S⊆e.val):
 D*degree (Repair.ban G F∪unsafeBlocks A t k w S) e.val≤B n k t := by
 have a := Repair.local_count hk hn dense sparse e he
 have b:2*D*degree (unsafeBlocks A t k w S) e.val≤B n k t := by
  have p:0<Request.cost k :=
   Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) (by omega)
  apply Nat.le_of_mul_le_mul_left _ p
  rw [←Nat.mul_assoc,Nat.mul_comm (Request.cost k)]
  exact (Nat.mul_le_mul_right _ big).trans (unsafe_count hk (by omega) ha budget sum e s)
 have le:degree (Repair.ban G F∪unsafeBlocks A t k w S) e.val≤
  degree (Repair.ban G F) e.val+degree (unsafeBlocks A t k w S) e.val := by
  unfold degree
  rw [filter_union]
  exact card_union_le _ _
 apply (Nat.mul_le_mul_left D le).trans
 rw [Nat.mul_add]
 rw [Nat.mul_assoc] at a b
 omega
theorem ban_bound (hk:t<k) (hn:2*(k+t)≤n) (ha:A≤n)
 (big:2*D*Request.cost k≤A)
 (dense:Dense (Repair.need k t D) G)
 (sparse:Repair.need k t D*delta t F≤B n k t)
 (budget:Cap A t w) (sum:Sums k w) (ht:S.card+r=t) (hl:S.card+l=k):
 D*delta r (bans A l r w S G F)≤B n l r := by
 let Z := bans A l r w S G F
 let E := Repair.ban G F∪unsafeBlocks A t k w S
 by_cases hd:D=0
 ·simp [hd]
 have p := Nat.pos_of_ne_zero hd
 rw [Nat.mul_comm,←Nat.le_div_iff_mul_le p]
 apply Finset.sup_le
 intro u _
 rw [Nat.le_div_iff_mul_le p,Nat.mul_comm]
 by_cases live:u∈through r S G
 ·have dj := apart ht live
  obtain ⟨e,he,eq⟩ := (mem_filter.mp live).2
  have le:Z⊆through l S E := filter_subset _ _
  apply (Nat.mul_le_mul_left D (degree_mono le u.val)).trans
  rw [through_degree hl E dj,←eq]
  apply (costs hk hn ha big dense sparse budget sum e he
   (show S⊆e.val by rw [eq];exact subset_union_left)).trans
  unfold B d
  rw [show k-t=l-r by omega]
  exact Nat.choose_le_choose _ (by omega)
 have z:(Z.filter fun T=>u.val⊆T.val)= ∅ := by
  apply eq_empty_of_forall_notMem
  intro T h
  obtain ⟨hT,inc⟩ := mem_filter.mp h
  exact live ((mem_filter.mp hT).2 u inc)
 change D*degree Z u.val≤_
 rw [degree,z,card_empty,Nat.mul_zero]
 exact Nat.zero_le _
theorem allowed_block {T:Face n k} {V:Face n l}
 (eq:T.val=S∪V.val) (ok:V∉bans A l r w S G F)
 (good:∀u:Face n r,u.val⊆V.val→u∈through r S G):
 T∈legal G F∧Safe A t w S T := by
 have clean:T∉Repair.ban G F∪unsafeBlocks A t k w S := fun h=>
  ok (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,T,h,eq⟩,good⟩)
 constructor
 ·by_contra h
  exact clean (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,h⟩))
 by_contra h
 exact clean (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
end
end Designs.Link
end
end
section
section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section
variable {n t k r l A:ℕ} {G:Family n t} {S:Finset (Fin n)}
 {F:Family n k} {w:Finset (Fin n)→ℕ} {D:Family n l}
def extendBy (k:ℕ) (S:Finset (Fin n)) (D:Family n l):Family n k :=
 univ.filter fun T=>∃V∈D,T.val=S∪V.val
theorem extend_pack (ht:S.card+r=t) (pack:IsPacking r D):
 IsPacking t (extendBy k S D) := by
 apply Finset.sup_le
 intro e _
 have size:r≤(e.val \ S).card := by
  have a:e.val.card≤(e.val \ S).card+S.card := card_le_card_sdiff_add_card
  rw [e.property] at a
  omega
 obtain ⟨U,sub,hU⟩ := exists_subset_card_eq size
 let u:Face n r := ⟨U,hU⟩
 have lift (T:Face n k) (h:T∈(extendBy k S D).filter fun T=>e.val⊆T.val):
  ∃V∈D.filter (fun V=>u.val⊆V.val),T.val=S∪V.val := by
  obtain ⟨a,b⟩ := mem_filter.mp h
  obtain ⟨V,hV,eq⟩ := (mem_filter.mp a).2
  rw [eq] at b
  exact ⟨V,mem_filter.mpr ⟨hV,fun x hx=>
   (mem_union.mp (b (mem_sdiff.mp (sub hx)).1)).resolve_left (mem_sdiff.mp (sub hx)).2⟩,eq⟩
 apply card_le_one.mpr
 intro T hT W hW
 obtain ⟨V,hV,a⟩ := lift T hT
 obtain ⟨Z,hZ,b⟩ := lift W hW
 have eq := card_le_one.mp ((degree_le_delta D u).trans pack) V hV Z hZ
 rw [eq] at a
 exact Subtype.ext (a.trans b.symm)
theorem rows_present (eq:∀u,degree D u.val=loadOf (through r S G) u)
 {V:Face n l} (hv:V∈D):∀u:Face n r,u.val⊆V.val→u∈through r S G := by
 intro u hu
 have p:0<degree D u.val := card_pos.mpr ⟨V,mem_filter.mpr ⟨hv,hu⟩⟩
 rw [eq,loadOf] at p
 split at p
 ·assumption
 omega
theorem block_disjoint (ht:S.card+r=t) (hr:1≤r) (rl:r≤l)
 (eq:∀u,degree D u.val=loadOf (through r S G) u)
 {V:Face n l} (hv:V∈D):Disjoint S V.val := by
 apply disjoint_left.mpr
 intro x hs hx
 obtain ⟨u,sub,inc⟩ := row_between rl V (singleton_subset_iff.mpr hx) (by simpa)
 exact disjoint_left.mp (apart ht (rows_present eq hv u inc)) hs (singleton_subset_iff.mp sub)
theorem extend_cover (ht:S.card+r=t) (hl:S.card+l=k) (hr:1≤r) (rl:r≤l)
 (eq:∀u,degree D u.val=loadOf (through r S G) u)
 (e:Face n t) (he:e∈G) (s:S⊆e.val):e∈covered t (extendBy k S D) := by
 let u := cut ht e s
 have h:u∈through r S G := (cut_mem ht s).mpr he
 have p:0<degree D u.val := by rw [eq,loadOf,if_pos h];exact Nat.one_pos
 obtain ⟨V,a⟩ := card_pos.mp p
 obtain ⟨hv,inc⟩ := mem_filter.mp a
 let T := joinFace hl V (block_disjoint ht hr rl eq hv)
 have hT:T∈extendBy k S D := mem_filter.mpr ⟨mem_univ _,V,hv,rfl⟩
 exact Thin.cover_mem.mpr ⟨T,hT,(cut_spec ht e s).subset.trans (union_subset_union (Subset.refl _) inc)⟩
structure Cover (A:ℕ) (w:Finset (Fin n)→ℕ) (S:Finset (Fin n))
 (G:Family n t) (F X B:Family n k):Prop where
 leg:B⊆legal G F
 use:B⊆X
 pack:IsPacking t B
 root:∀T∈B,S⊆T.val
 safe:∀T∈B,Safe A t w S T
 done:∀e∈G,S⊆e.val→e∈covered t B
theorem lift (ht:S.card+r=t) (hl:S.card+l=k) (hr:1≤r) (rl:r≤l)
 {X:Family n k}
 (clean:Disjoint D (bans A l r w S G F))
 (use:extendBy k S D⊆X)
 (eq:∀u,degree D u.val=loadOf (through r S G) u):
 Cover A w S G F X (extendBy k S D) := by
 have ok (T) (h:T∈extendBy k S D):T∈legal G F∧Safe A t w S T := by
  obtain ⟨V,hv,a⟩ := (mem_filter.mp h).2
  exact allowed_block a (disjoint_left.mp clean hv) (rows_present eq hv)
 have pack:IsPacking r D := by
  apply Finset.sup_le
  intro u _
  rw [eq,loadOf]
  split<;>omega
 refine ⟨fun _ h=>(ok _ h).1,use,extend_pack ht pack,?_,fun _ h=>(ok _ h).2,
  extend_cover ht hl hr rl eq⟩
 intro T h
 obtain ⟨V,_,a⟩ := (mem_filter.mp h).2
 rw [a]
 exact subset_union_left
end
end Designs.Link
end
end
section
section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section
variable {n t k r l m:ℕ} {G:Family n t} {S:Finset (Fin n)}
 {H:Finset (Finset (Fin n))} {e:Face n t} {u:Face n r}
 {x:Lists n k t m} {y:Lists n l r m}
def matched (H:Finset (Finset (Fin n))) (S:Finset (Fin n)) (e:Face n t) (u:Face n r) :=
 e.val=S∪u.val∧Live H e.val
def give (ht:S.card+r=t) (hl:S.card+l=k) (H:Finset (Finset (Fin n)))
    (x:Lists n k t m) (y:Lists n l r m):Lists n k t m := fun e i=>
 if h:S⊆e.val∧Live H e.val then
  let V := y (cut ht e h.1) i
  if d:Disjoint S V.val.val then
   ⟨joinFace hl V.val d,(cut_spec ht e h.1).subset.trans
    (union_subset_union (Subset.refl _) V.property)⟩
  else x e i
 else x e i
def takeBack (ht:S.card+r=t) (hl:S.card+l=k) (H:Finset (Finset (Fin n)))
    (x:Lists n k t m) (y:Lists n l r m):Lists n l r m := fun u i=>
 if h:Disjoint S u.val∧Live H (S∪u.val)∧Disjoint S (y u i).val.val then
  let e := joinFace ht u h.1
  let T := x e i
  ⟨cut hl T.val (subset_union_left.trans T.property),fun _ ha=>
   mem_sdiff.mpr ⟨T.property (mem_union_right _ ha),disjoint_right.mp h.1 ha⟩⟩
 else y u i
theorem give_hit (ht:S.card+r=t) (hl:S.card+l=k)
 (pair:matched H S e u) (i:Fin m) (ok:Disjoint S (y u i).val.val):
 (give ht hl H x y e i).val.val=S∪(y u i).val.val := by
 have h:S⊆e.val∧Live H e.val :=
  ⟨subset_union_left.trans pair.1.symm.subset,pair.2⟩
 have eq := unique_cut ht h.1 pair.1
 subst u
 simp only [give,dif_pos h,dif_pos ok,joinFace]
theorem give_miss (ht:S.card+r=t) (hl:S.card+l=k)
 (pair:matched H S e u) (i:Fin m) (bad:¬Disjoint S (y u i).val.val):
 give ht hl H x y e i=x e i := by
 have h:S⊆e.val∧Live H e.val :=
  ⟨subset_union_left.trans pair.1.symm.subset,pair.2⟩
 have eq := unique_cut ht h.1 pair.1
 subst u
 simp only [give,dif_pos h,dif_neg bad]
theorem take_hit (ht:S.card+r=t) (hl:S.card+l=k)
 (pair:matched H S e u) (i:Fin m) (ok:Disjoint S (y u i).val.val):
 (x e i).val.val=S∪(takeBack ht hl H x y u i).val.val := by
 have h:Disjoint S u.val∧Live H (S∪u.val)∧Disjoint S (y u i).val.val :=
  ⟨separate ht pair.1,by rw [←pair.1];exact pair.2,ok⟩
 have eq:e=joinFace ht u h.1 := Subtype.ext pair.1
 rw [eq]
 unfold takeBack
 rw [dif_pos h]
 exact cut_spec hl _ (subset_union_left.trans (x (joinFace ht u h.1) i).property)
theorem take_miss (ht:S.card+r=t) (hl:S.card+l=k) (i:Fin m)
 (bad:¬Disjoint S (y u i).val.val):takeBack ht hl H x y u i=y u i := by
 simp [takeBack,bad]
theorem give_twice (ht:S.card+r=t) (hl:S.card+l=k)
 (x:Lists n k t m) (y:Lists n l r m) (H:Finset (Finset (Fin n))):
 give ht hl H (give ht hl H x y) (takeBack ht hl H x y)=x := by
 funext e i
 by_cases h:S⊆e.val∧Live H e.val
 case neg=>simp [give,h]
 let u := cut ht e h.1
 have pair:matched H S e u := ⟨cut_spec ht e h.1,h.2⟩
 by_cases d:Disjoint S (y u i).val.val
 ·have eq := take_hit (x := x) ht hl pair i d
  exact Subtype.ext (Subtype.ext ((give_hit ht hl pair i (separate hl eq)).trans eq.symm))
 have b := take_miss (H := H) (x := x) ht hl i d
 have bad:¬Disjoint S (takeBack ht hl H x y u i).val.val := by rw [b];exact d
 exact (give_miss ht hl pair i bad).trans (give_miss ht hl pair i d)
theorem take_twice (ht:S.card+r=t) (hl:S.card+l=k)
 (x:Lists n k t m) (y:Lists n l r m) (H:Finset (Finset (Fin n))):
 takeBack ht hl H (give ht hl H x y) (takeBack ht hl H x y)=y := by
 funext u i
 by_cases h:Disjoint S u.val∧Live H (S∪u.val)
 case neg=>
  have f (V:Face n l):¬(Disjoint S u.val∧Live H (S∪u.val)∧Disjoint S V.val) :=
   fun a=>h ⟨a.1,a.2.1⟩
  simp only [takeBack,dif_neg (f _)]
 let e := joinFace ht u h.1
 have pair:matched H S e u := ⟨rfl,h.2⟩
 by_cases d:Disjoint S (y u i).val.val
 ·have a := take_hit (x := x) ht hl pair i d
  have b := take_hit (x := give ht hl H x y) ht hl pair i (separate hl a)
  have c := give_hit (x := x) ht hl pair i d
  have inc:S⊆(give ht hl H x y e i).val.val := subset_union_left.trans b.symm.subset
  exact Subtype.ext ((unique_cut hl inc b).symm.trans (unique_cut hl inc c))
 have a := take_miss (H := H) (x := x) ht hl i d
 have bad:¬Disjoint S (takeBack ht hl H x y u i).val.val := by rw [a];exact d
 exact (take_miss ht hl i bad).trans a
def exchange (ht:S.card+r=t) (hl:S.card+l=k) (H:Finset (Finset (Fin n)))
    (z:Lists n k t m×Lists n l r m) :=
 (give ht hl H z.1 z.2,takeBack ht hl H z.1 z.2)
theorem exchange_inv (ht:S.card+r=t) (hl:S.card+l=k) (H:Finset (Finset (Fin n))):
 Function.Involutive (exchange (m := m) ht hl H) :=
 fun z=>Prod.ext (give_twice ht hl z.1 z.2 H) (take_twice ht hl z.1 z.2 H)
end
end Designs.Link
end
end
section
section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section
variable {n t k r l A m:ℕ} {G:Family n t} {S:Finset (Fin n)}
 {M H:Finset (Finset (Fin n))} {Q F B:Family n k} {D:Family n l}
 {x x':Lists n k t m} {y:Lists n l r m}
def used (t:ℕ) (H:Finset (Finset (Fin n))):Family n t :=
 univ.filter fun e=>¬Live H e.val
def pool (H:Finset (Finset (Fin n))) (x:Lists n k t m) :=
 Request.available (used t H) x
theorem enlarge (H:Finset (Finset (Fin n))) (S:Finset (Fin n))
 (x:Lists n k t m):pool H x⊆pool (insert S H) x := by
 apply Request.available_mono
 intro e h
 exact mem_filter.mpr ⟨mem_univ _,fun a=>(mem_filter.mp h).2
  (fun T hT=>a _ (mem_insert_of_mem hT))⟩
theorem old_pool (ht:S.card+r=t) (hl:S.card+l=k)
 (x:Lists n k t m) (y:Lists n l r m) (H:Finset (Finset (Fin n))):
 pool H x⊆pool (insert S H) (give ht hl H x y) := by
 refine Subset.trans ?_ (enlarge H S _)
 intro T h
 obtain ⟨e,he,a⟩ := mem_biUnion.mp h
 obtain ⟨i,hi,eq⟩ := mem_image.mp a
 have no:¬(S⊆e.val∧Live H e.val) := fun h=>(mem_filter.mp he).2 h.2
 exact mem_biUnion.mpr ⟨e,he,mem_image.mpr ⟨i,hi,by simp only [give,dif_neg no,eq]⟩⟩
theorem new_pool (ht:S.card+r=t) (hl:S.card+l=k)
 (surv:∀e∈G,Live H e.val)
 (inc:D⊆seen y) (eq:∀u,degree D u.val=loadOf (through r S G) u):
 extendBy k S D⊆pool (insert S H) (give ht hl H x y) := by
 intro T h
 obtain ⟨V,hV,a⟩ := (mem_filter.mp h).2
 obtain ⟨u,_,b⟩ := mem_biUnion.mp (inc hV)
 obtain ⟨i,hi,c⟩ := mem_image.mp b
 have sub:u.val⊆V.val := c▸(y u i).property
 obtain ⟨e,he,z⟩ := (mem_filter.mp (rows_present eq hV u sub)).2
 have live := surv e he
 have hit:e∈used t (insert S H) := mem_filter.mpr ⟨mem_univ _,fun f=>
  f S (mem_insert_self _ _) (subset_union_left.trans z.symm.subset)⟩
 have d:Disjoint S (y u i).val.val := by rw [c];exact separate hl a
 refine mem_biUnion.mpr ⟨e,hit,mem_image.mpr ⟨i,hi,Subtype.ext ?_⟩⟩
 rw [give_hit ht hl (show matched H S e u from ⟨z,live⟩) i d,c,a]
structure State (A:ℕ) (M H:Finset (Finset (Fin n))) (G:Family n t) (F:Family n k)
 (x:Lists n k t m) (Q:Family n k):Prop where
 legalQ:Q⊆legal G F
 use:Q⊆pool H x
 pack:IsPacking t Q
 surv:∀e∈G \ covered t Q,Live H e.val
 cap:Capacity A M H (G \ covered t Q) Q
theorem union_cover (t:ℕ) (Q B:Family n k):
 covered t (Q∪B)=covered t Q∪covered t B := by
 ext e
 rw [mem_union,Thin.cover_mem,Thin.cover_mem,Thin.cover_mem]
 simp only [mem_union]
 grind
theorem State.add (hk:t≤k) (hs:S∈M) (h:State A M H G F x Q)
 (old:pool H x⊆pool (insert S H) x')
 (b:Cover A (weight M H (G \ covered t Q) Q) S (G \ covered t Q)
   F (pool (insert S H) x') B):State A M (insert S H) G F x' (Q∪B) := by
 have dj:Disjoint Q B := by
  apply disjoint_left.mpr
  intro T a c
  let e := Sampling.root hk T
  have ue := Sampling.incident hk T
  exact (mem_sdiff.mp ((mem_filter.mp (b.leg c)).2.2 e ue)).2
   (Thin.cover_mem.mpr ⟨T,a,ue⟩)
 have lg:B⊆legal G F := by
  intro T ht
  obtain ⟨z,f,p⟩ := mem_filter.mp (b.leg ht)
  exact mem_filter.mpr ⟨z,f,fun e he=>(mem_sdiff.mp (p e he)).1⟩
 have rest:G \ covered t (Q∪B)=(G \ covered t Q) \ covered t B := by
  rw [union_cover]
  ext
  simp [and_assoc]
 refine ⟨union_subset h.legalQ lg,union_subset (h.use.trans old) b.use,?_,?_,?_⟩
 ·apply Finset.sup_le
  intro e _
  rw [degree_union dj]
  by_cases a:0<degree B e.val
  ·have live := Repair.legal_rows b.leg (mem_filter.mpr ⟨mem_univ e,a⟩)
   have no:¬0<degree Q e.val := fun p=>
    (mem_sdiff.mp live).2 (mem_filter.mpr ⟨mem_univ _,p⟩)
   rw [Nat.eq_zero_of_not_pos no,Nat.zero_add]
   exact (degree_le_delta B e).trans b.pack
  rw [Nat.eq_zero_of_not_pos a,Nat.add_zero]
  exact (degree_le_delta Q e).trans h.pack
 ·rw [rest]
  intro e he T hT
  obtain ⟨live,no⟩ := mem_sdiff.mp he
  rcases mem_insert.mp hT with rfl | a
  ·exact fun s=>no (b.done _ live s)
  exact h.surv _ live T a
 rw [rest]
 exact pay hk hs h.cap (fun T ht=>⟨b.root _ ht,(mem_filter.mp (b.leg ht)).2.2⟩) b.pack dj b.safe
theorem State.skip (hk:t≤k) (hs:S∈M) (h:State A M H G F x Q)
 (no:¬∃e∈G \ covered t Q,S⊆e.val):State A M (insert S H) G F x Q := by
 rw [←union_empty Q]
 have h':State A M (insert S H) G F x (Q∪ ∅) := by
  exact h.add hk hs (enlarge _ _ _) ⟨empty_subset _,empty_subset _,by simp [IsPacking],
   by simp,by simp,fun e he inc=>False.elim (no ⟨e,he,inc⟩)⟩
 exact h'
end
end Designs.Link
end
end
section
section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section
variable {n t k r l A m C a D κ p:ℕ} {G:Family n t} {S:Finset (Fin n)}
 {M H:Finset (Finset (Fin n))} {F:Family n k}
def slice {α β:Type} [Fintype β] [DecidableEq α]
    (swap:α×β→α×β) (bad:Finset α) (x:α) :=
 univ.filter fun y=>(swap (x,y)).1∈bad
theorem mem_slice {α β:Type} [Fintype β] [DecidableEq α]
 {swap:α×β→α×β} {bad:Finset α} {x:α} {y:β}:
 y∈slice swap bad x↔(swap (x,y)).1∈bad := by simp [slice]
theorem trial {α β:Type} [Fintype α] [Fintype β] [DecidableEq α]
 (swap:α×β→α×β) (inv:Function.Involutive swap) (pos:0<Fintype.card β)
 (bad:Finset α)
 (bound:∀x,p*(slice swap bad x).card≤Fintype.card β):
 p*bad.card≤Fintype.card α := by
 let E := univ.filter fun z:α×β=>(swap z).1∈bad
 have eq:E.card=(bad ×ˢ (univ:Finset β)).card := by
  apply card_bij' (fun z _=>swap z) (fun z _=>swap z) _ _
   (fun z _=>inv z) (fun z _=>inv z)
  ·intro z h
   exact mem_product.mpr ⟨(mem_filter.mp h).2,mem_univ _⟩
  intro z h
  exact mem_filter.mpr ⟨mem_univ _,by rw [inv z];exact (mem_product.mp h).1⟩
 have h := sum_le_sum (s := univ) (fun x _=>bound x)
 rw [←mul_sum,sum_const,card_univ,Nat.nsmul_eq_mul] at h
 apply Nat.le_of_mul_le_mul_right _ pos
 rw [Nat.mul_assoc,←card_univ,←card_product,←eq]
 unfold E
 rw [card_filter,←univ_product_univ,sum_product,card_univ]
 simp only [slice,card_filter] at h
 exact h
def DenseAt (n k t κ p D:ℕ):Prop :=
 ∀G:Family n t,Dense D G→Divisible k (loadOf G)→
  ∀F:Family n k,D*delta t F≤B n k t→Reliable t κ p (Fill (loadOf G) F)
def DenseLaw (k t κ p:ℕ):Prop :=
 ∃D:ℕ,1≤D∧∃n₀:ℕ,∀n≥n₀,DenseAt n k t κ p D
def Lower (n k t κ p D:ℕ):Prop :=
 ∀r<t,1≤r→∀l≤k,r<l→DenseAt n l r κ p D
def fail (A m:ℕ) (M H:Finset (Finset (Fin n))) (G:Family n t) (F:Family n k) :=
 univ.filter fun x:Lists n k t m=>¬∃Q,State A M H G F x Q
structure Ready (A C D κ p:ℕ) (M:Finset (Finset (Fin n))) (G:Family n t)
 (F:Family n k):Prop where
 hk:t<k
 ht:1≤t
 hn:2*(k+t)≤n
 ha:A≤n
 pos:1≤A
 big:2*D*Request.cost k≤A
 room:3*C*(d k t+1)≤A
 lower:Lower n k t κ p D
 dense:Dense (3*C) G
 target:D≤C
 enough:Repair.need k t D≤C
 div:Divisible k (loadOf G)
 sparse:Repair.need k t D*delta t F≤B n k t
 faces:∀S∈M,S.Nonempty∧S.card<t
 few:∃a,Few t a M∧3*C*a≤n∧A^t*t*a≤n
theorem first_loss (h:Ready A C D κ p M G F) (sz:n≤2^(κ*m))
 (sub:H⊆M) (hs:S∈M) (ht:S.card+r=t) (hl:S.card+l=k):
 n^p*(fail A m M (insert S H) G F \ fail A m M H G F).card≤
   Fintype.card (Lists n k t m) := by
 obtain ⟨ne,small⟩ := h.faces S hs
 have sp := card_pos.mpr ne
 have hk := h.hk
 have hn := h.hn
 have rl:r≤l := by omega
 have step := h.lower r (by omega) (by omega) l (by omega) (by omega)
 apply trial (exchange ht hl H) (exchange_inv ht hl H) (Pad.lists_pos rl (by omega))
 intro x
 by_cases old:∃Q,State A M H G F x Q
 case neg=>
  have z:slice (exchange ht hl H) (fail A m M (insert S H) G F \ fail A m M H G F) x= ∅ := by
   apply eq_empty_of_forall_notMem
   intro y hy
   have no := (mem_sdiff.mp (mem_slice.mp hy)).2
   apply no
   refine mem_filter.mpr ⟨mem_univ _,?_⟩
   rintro ⟨Q,st⟩
   apply old
   refine ⟨Q,st.legalQ,?_,st.pack,st.surv,st.cap⟩
   intro T ht'
   obtain ⟨e,he,a⟩ := mem_biUnion.mp (st.use ht')
   obtain ⟨i,hi,eq⟩ := mem_image.mp a
   have out:¬(S⊆e.val∧Live H e.val) := fun b=>(mem_filter.mp he).2 b.2
   exact mem_biUnion.mpr ⟨e,he,mem_image.mpr
    ⟨i,hi,by simpa only [exchange,give,dif_neg out] using eq⟩⟩
  rw [z,card_empty,Nat.mul_zero]
  exact Nat.zero_le _
 obtain ⟨Q,st⟩ := old
 let W := G \ covered t Q
 let w := weight M H W Q
 by_cases active:∃e∈W,S⊆e.val
 case neg=>
  have z:slice (exchange ht hl H) (fail A m M (insert S H) G F \ fail A m M H G F) x= ∅ := by
   apply eq_empty_of_forall_notMem
   intro y hy
   have a := (mem_filter.mp (mem_sdiff.mp (mem_slice.mp hy)).1).2
   have skip := st.skip hk.le hs active
   exact a ⟨Q,skip.legalQ,st.use.trans (old_pool ht hl x y H),skip.pack,skip.surv,skip.cap⟩
  rw [z,card_empty,Nat.mul_zero]
  exact Nat.zero_le _
 obtain ⟨a,few,small',_⟩ := h.few
 have dense:Dense C W := density h.ht hk.le h.dense few small' h.room sub
  (fun T a=>(h.faces T a).1) st.surv st.cap
 have div:Divisible k (loadOf W) := (Repair.partial_pack st.legalQ st.use st.pack).divisible h.div
 have ban:D*delta r (bans A l r w S W F)≤B n l r :=
  ban_bound hk hn h.ha h.big (Repair.weaken h.enough dense) h.sparse st.cap
   (fun _=>weight_sum hk.le _) ht hl
 have b := step _ (through_dense ht (Repair.weaken h.target dense) active)
  (through_div ht hl div) _ ban m sz
 apply le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) b
 intro y hy
 have bad := (mem_filter.mp (mem_sdiff.mp (mem_slice.mp hy)).1).2
 refine mem_filter.mpr ⟨mem_univ _,?_⟩
 rintro ⟨Z,clean,inc,eq⟩
 exact bad ⟨_,st.add hk.le hs (old_pool ht hl x y H)
  (lift ht hl (by omega) rl clean (new_pool ht hl st.surv inc eq) eq)⟩
end
end Designs.Link
end
end
section
section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section
variable {n t k A m C D κ p:ℕ} {G:Family n t} {M H:Finset (Finset (Fin n))}
 {F:Family n k}
theorem face_count_bound (ht:t≤n) (faces:∀S∈M,S.Nonempty∧S.card<t):
 M.card≤n^(t+1) := by
 have sub:M⊆(range t).biUnion fun j=>powersetCard j (univ:Finset (Fin n)) := by
  intro S h
  exact mem_biUnion.mpr ⟨S.card,mem_range.mpr (faces S h).2,
   mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
 apply ((card_le_card sub).trans card_biUnion_le).trans
 apply (sum_le_sum (g := fun _=>n^t) (fun j hj=>?_)).trans
 ·rw [sum_const,Nat.nsmul_eq_mul,card_range,pow_succ,Nat.mul_comm t]
  exact Nat.mul_le_mul_left _ ht
 rw [card_powersetCard,card_univ,Fintype.card_fin]
 have := mem_range.mp hj
 exact (Nat.choose_le_pow n j).trans (Nat.pow_le_pow_right (by omega) (by omega))
theorem fail_bound (h:Ready A C D κ p M G F) (sz:n≤2^(κ*m)) (sub:H⊆M):
 n^p*(fail A m M H G F).card≤H.card*Fintype.card (Lists n k t m) := by
 have hk := h.hk
 have ht := h.ht
 have hn := h.hn
 induction H using Finset.induction_on with
 | empty=>
   obtain ⟨a,few,_,small⟩ := h.few
   have first (x:Lists n k t m):State A M ∅ G F x ∅ := by
    refine ⟨empty_subset _,empty_subset _,by simp [IsPacking],by simp [Live],?_⟩
    exact start (by omega) h.pos few small _
   have z:fail A m M ∅ G F= ∅ := eq_empty_of_forall_notMem fun x hx=>
    (mem_filter.mp hx).2 ⟨∅,first x⟩
   simp [z]
 | @insert S H out ih=>
   obtain ⟨hs,inc⟩ := insert_subset_iff.mp sub
   have small := (h.faces S hs).2
   have new := first_loss (r := t-S.card) (l := k-S.card) h sz inc hs (by omega) (by omega)
   let E := fail A m M (insert S H) G F
   let Z := fail A m M H G F
   have cover:E⊆E \ Z∪Z :=
    fun _ hx=>mem_union.mpr (or_iff_not_imp_right.mpr fun a=>mem_sdiff.mpr ⟨hx,a⟩)
   apply (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le _ _))).trans
   rw [Nat.mul_add,card_insert_of_notMem out,Nat.succ_mul,Nat.add_comm (H.card*_)]
   exact Nat.add_le_add new (ih inc)
def Cleared (C:ℕ) (M:Finset (Finset (Fin n))) (G:Family n t) (F X:Family n k) :=
 ∃W⊆G,Dense C W∧Partial (loadOf G) (loadOf W) F X∧∀e∈W,Live M e.val
theorem clear (h:Ready A C D κ (p+(t+1)) M G F):Reliable t κ p (Cleared C M G F) := by
 intro m sz
 have hk := h.hk
 have hn := h.hn
 have count := face_count_bound (by omega) h.faces
 have b := (fail_bound h sz (Subset.refl _)).trans (Nat.mul_le_mul_right _ count)
 rw [pow_add,Nat.mul_comm (n^p),Nat.mul_assoc] at b
 have prob := Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by omega:0<n))
 apply le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) prob
 intro x hx
 refine mem_filter.mpr ⟨mem_univ _,?_⟩
 rintro ⟨Q,st⟩
 obtain ⟨a,few,sm,_⟩ := h.few
 have dense := density h.ht hk.le h.dense few sm h.room (Subset.refl _)
  (fun S s=>(h.faces S s).1) st.surv st.cap
 have sub:Q⊆seen x := st.use.trans (Request.available_mono x (subset_univ _))
 exact (mem_filter.mp hx).2 ⟨_,sdiff_subset,dense,Repair.partial_pack st.legalQ sub st.pack,st.surv⟩
end
end Designs.Link
end
end
section
section
namespace Designs.Reserve
open Finset Balance Residual Extension
open scoped Classical
noncomputable section
variable {n k t D C κ M A:ℕ} {G V R P:Family n t} {X Y F:Family n k}
 {g:Face n t→ℕ}
def BeforeRows (D C:ℕ) (g:Face n t→ℕ) (F X:Family n k):Prop :=
 ∃R P G Z:Family n t,Absorbs R P F X∧Disjoint G R∧Dense D G∧
  Partial g (loadOf (R∪G)) F X∧Z⊆G∧D*delta (t-1) Z≤n∧
   ∀e∈G,e∉Z→Many C P F e
theorem serve_rows (ht:1≤t) (hk:t<k) (one:∀e,g e≤1)
 (ab:Absorbs R P F X) (dj:Disjoint G R) (dense:Dense (2*D) G)
 (step:Partial g (loadOf (R∪G)) F X)
 (menus:∀e∈G,e∉V→Many C P F e)
 (service:Serve (2*D) V V (Repair.ban G F) Y):
 Pilot D C g F (X∪Y) := by
 obtain ⟨Q,f,inc,pack,roots,cap⟩ := service
 have leg:Q⊆legal G F := by
  intro T h
  by_contra b
  exact disjoint_left.mp f h (mem_sdiff.mpr ⟨mem_univ _,b⟩)
 have pay := Partial.keep dj sdiff_subset (Repair.partial_pack leg inc pack)
 refine ⟨R,P,G \ covered t Q,absorbs_mono ab subset_union_left,
  dj.mono_left sdiff_subset,dense_remove ht dense cap,chain hk.le one step pay,?_⟩
 intro e he
 obtain ⟨live,no⟩ := mem_sdiff.mp he
 apply menus e live
 intro h
 exact no (mem_filter.mpr ⟨mem_univ _,by rw [roots e h,if_pos h];exact Nat.one_pos⟩)
def requestSize (k t κ M D:ℕ) :=
 Repair.budget k t κ M+2*D*(d k t+1)
def margin (k t κ M D:ℕ) :=
 2*D+Repair.need k t (Repair.speed t κ M)+2*requestSize k t κ M D^t
theorem clear_rows (hk:t<k) (ht:1≤t) (hn:2*(k+t)≤n)
 (ha:requestSize k t κ M D≤n) (one:∀e,g e≤1)
 (h:BeforeRows (margin k t κ M D) C g F X)
 (f:Repair.need k t (Repair.speed t κ M)*delta t F≤B n k t):
 Reliable t κ M (fun Y=>Pilot D C g F (X∪Y)) := by
 obtain ⟨R,P,G,V,ab,dj,dense,step,sub,small,menus⟩ := h
 have bound (e) (he:e∈V) := Repair.local_count hk hn
  (Repair.weaken (by unfold margin;omega) dense) f e (sub he)
 have z := (Nat.mul_le_mul_right _ (show 2*requestSize k t κ M D^t≤ margin k t κ M D by
  unfold margin;omega)).trans small
 have serve:Reliable t κ M (Serve (2*D) V V (Repair.ban G F)) :=
  Request.requests_at hk ht (by omega) ha (by unfold requestSize Repair.budget;omega)
   (by unfold requestSize Repair.budget;omega) bound z (Subset.refl _)
   (by unfold requestSize;omega) rfl
 exact serve.mono fun _=>serve_rows ht hk one ab dj
  (Repair.weaken (by unfold margin;omega) dense) step menus
end
end Designs.Reserve
end
end
section
section
namespace Designs.Reserve
open Finset Balance Residual Link Extension
open scoped Classical
noncomputable section
variable {n k t D C κ p:ℕ} {G R:Family n t} {M:Finset (Finset (Fin n))}
 {F X:Family n k}
def layer (s:ℕ) (M:Finset (Finset (Fin n))):Family n s :=
 univ.filter fun e=>e.val∈M
def SmallFaces (D t:ℕ) (M:Finset (Finset (Fin n))):Prop :=
 (∀S∈M,S.Nonempty∧S.card<t)∧
   ∀s,1≤ s→s<t→D*delta (s-1) (layer s M)≤n
theorem small_few (pos:1≤D) (h:SmallFaces D t M):Few t (2^t*(n/D)) M := by
 intro U u
 let E (V:Finset (Fin n)) := univ.filter fun x:Fin n=>
  x∉V∧insert x V∈(layer (V.card+1) M).image Subtype.val
 have cover:closing M U⊆U.powerset.biUnion E := by
  intro x hx
  obtain ⟨_,out,S,hs,inc,no⟩ := mem_filter.mp hx
  have a:x∈S := by
   by_contra b
   exact no fun y hy=>(mem_insert.mp (inc hy)).resolve_left (fun eq=>b (eq▸hy))
  have sub:S.erase x⊆U := fun y hy=>
   (mem_insert.mp (inc (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
  let e:Face n ((S.erase x).card+1) :=
   ⟨insert x (S.erase x),card_insert_of_notMem (notMem_erase _ _)⟩
  have he:e.val∈M := by change insert x (S.erase x)∈M;rwa [insert_erase a]
  exact mem_biUnion.mpr ⟨_,mem_powerset.mpr sub,mem_filter.mpr
   ⟨mem_univ _,notMem_erase _ _,mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩⟩
 have each (V:Finset (Fin n)) (_:V∈U.powerset):(E V).card≤n/D := by
  by_cases a:V.card+1<t
  ·rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]
   exact (Nat.mul_le_mul_left _ (lost_le V (layer (V.card+1) M))).trans
    (h.2 _ (by omega) a)
  have z:E V= ∅ := by
   apply eq_empty_of_forall_notMem
   intro x hx
   obtain ⟨e,he,_⟩ := mem_image.mp (mem_filter.mp hx).2.2
   exact a (e.property▸(h.1 _ (mem_filter.mp he).2).2)
  rw [z,card_empty]
  exact Nat.zero_le _
 apply (((card_le_card cover).trans card_biUnion_le).trans (sum_le_sum each)).trans
 rw [sum_const,Nat.nsmul_eq_mul,card_powerset]
 exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) u.le)
theorem remove_div (sub:R⊆G) (div:Divisible k (loadOf G))
 (dvd:Divisible k (loadOf R)):Divisible k (loadOf (G \ R)) :=
 div_right sdiff_disjoint.symm (by rwa [union_comm,sdiff_union_of_subset sub]) dvd
def Data (D C:ℕ) (G:Family n t) (F X:Family n k) :=
 ∃R P Z:Family n t,∃M:Finset (Finset (Fin n)),
  R⊆G∧Divisible k (loadOf R)∧D*delta (t-1) R≤n∧
  Absorbs R P F X∧SmallFaces D t M∧D*delta (t-1) Z≤n∧
  ∀e∈G \ R,Live M e.val→e∉Z→Many C P F e
def Construction (k t κ p:ℕ):Prop :=
 ∀D:ℕ,1≤D→∃E C:ℕ,1≤E∧1≤C∧∃n₀:ℕ,∀n≥n₀,
  ∀G:Family n t,Dense E G→∀F:Family n k,E*delta t F≤B n k t→
   Reliable t κ p (Data D C G F)
def Supplies (k t κ p:ℕ)
    (P:{n:ℕ}→ℕ→ℕ→(Face n t→ℕ)→Family n k→Family n k→Prop) :=
 ∀D:ℕ,1≤D→∃E C:ℕ,1≤E∧1≤C∧∃n₀:ℕ,∀n≥n₀,
  ∀G:Family n t,Dense E G→Divisible k (loadOf G)→
  ∀F:Family n k,E*delta t F≤B n k t→
   Reliable t κ p (P D C (loadOf G) F)
end
end Designs.Reserve
end
end
section
section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section
variable {n k t r l D E κ p:ℕ}
theorem denseAt_mono (le:D≤E) (h:DenseAt n k t κ p D):DenseAt n k t κ p E :=
 fun G host div F hf=>h G (Repair.weaken le host) div F ((Nat.mul_le_mul_right _ le).trans hf)
def Smaller (k t κ p:ℕ) :=
 ∀r<t,1≤r→∀l≤k,r<l→DenseLaw l r κ p
theorem uniform (smaller:Smaller k t κ p):
 ∃D:ℕ,1≤D∧∃n₀:ℕ,∀n≥n₀,Lower n k t κ p D := by
 let I := {a:Fin t×Fin (k+1) // 1≤a.1.val∧a.1.val<a.2.val}
 have each (i:I):∃D n₀:ℕ,∀n≥n₀,DenseAt n i.val.2.val i.val.1.val κ p D := by
  obtain ⟨a,_,b,h⟩ := smaller _ i.val.1.isLt i.property.1 _ (Nat.le_of_lt_succ i.val.2.isLt)
   i.property.2
  exact ⟨a,b,h⟩
 choose D N h using each
 refine ⟨univ.sup D+1,by omega,univ.sup N,?_⟩
 intro n hn r hr a l hl b
 let i:I := ⟨(⟨r,hr⟩,⟨l,Nat.lt_succ_of_le hl⟩),a,b⟩
 exact denseAt_mono ((le_sup (f := D) (mem_univ i)).trans (Nat.le_add_right _ _))
  (h i n ((le_sup (f := N) (mem_univ i)).trans hn))
end
end Designs.Link
section
namespace Designs.Reserve
open Finset Balance Residual Link Extension
open scoped Classical
noncomputable section
variable {n t k b D C A E κ p:ℕ} {G:Family n t} {X F:Family n k}
def faceMargin (t A C:ℕ) :=
 2*(3*C)+(3*C+A^t*t)*2^t
theorem face_step (hk:t<k) (ht:1≤t) (hn:2*(k+t)≤n)
 (ha:A≤n) (pos:1≤A) (big:2*D*Request.cost k≤A)
 (room:3*C*(d k t+1)≤A)
 (low:Lower n k t κ (p+(t+1)) D)
 (host:Dense (2*(3*C)) G) (dvd:Divisible k (loadOf G))
 (dc:D≤C) (cp:1≤C) (demand:Repair.need k t D≤C)
 (sparse:C*delta t F≤B n k t)
 (h:Data (faceMargin t A C) b G F X):
 Reliable t κ p (fun Y=>BeforeRows C b (loadOf G) F (X∪Y)) := by
 obtain ⟨R,P,Z,M,sub,div,tiny,ab,f,sz,rich⟩ := h
 let E := faceMargin t A C
 have hi:2*(3*C)≤E := Nat.le_add_right _ _
 have ep:1≤E := by omega
 have dense := dense_remove ht host ((Nat.mul_le_mul_right _ hi).trans tiny)
 have a:(3*C+A^t*t)*(2^t*(n/E))≤n := by
  rw [←Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (Nat.mul_div_le n E)
 have ready:Ready A C D κ (p+(t+1)) M (G \ R) F :=
  ⟨hk,ht,hn,ha,pos,big,room,low,dense,dc,demand,remove_div sub dvd div,
   (Nat.mul_le_mul_right _ demand).trans sparse,f.1,_,small_few ep f,
   (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans a,
   (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans a⟩
 apply (Link.clear ready).mono
 rintro Y ⟨W,inc,hd,partialW,surv⟩
 have step := partialW.keep (R := R) sdiff_disjoint inc
 rw [union_comm R (G \ R),sdiff_union_of_subset sub] at step
 have z:delta (t-1) (W∩Z)≤delta (t-1) Z := by
  apply Finset.sup_le
  intro U _
  exact (degree_mono inter_subset_right U.val).trans (degree_le_delta Z U)
 obtain ⟨Q,ok,inY,eq⟩ := step
 refine ⟨R,P,W,W∩Z,absorbs_mono ab subset_union_left,sdiff_disjoint.mono_left inc,
  hd,⟨Q,ok,inY.trans subset_union_right,eq⟩,inter_subset_left,?_,?_⟩
 ·exact (Nat.mul_le_mul (show C≤E by omega) z).trans sz
 intro e he out
 exact rich e (inc he) (surv e he) (fun hz=>out (mem_inter.mpr ⟨he,hz⟩))
end
end Designs.Reserve
end
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
variable {B a D₀:ℝ}
structure Plan (C:ℕ) (B θ δ a:ℝ):Prop where
 width:1≤B
 slack:0<δ
 step:0<θ
 small:θ≤δ
 width_step:2*B*θ≤1
 cost:8*weight B*θ≤1/2
 tilt:0<a
 range:a*(B*C)≤1
 variance:4*B*(a*(B*C))^2≤a*δ/4
 charge:8*weight B*θ*(4*B)≤a*δ/4
open Filter Topology
theorem tiny_step (w:ℝ) {z:ℝ} (h:0<z):
 ∀ᶠ x:ℝ in 𝓝[>] 0,w*x≤z := by
 have le:Tendsto (fun x:ℝ=>w*x) (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds
   (tendsto_id (α := ℝ) (x := 𝓝 0)) (s := Set.Ioi 0)).const_mul w
 exact (le.eventually (gt_mem_nhds h)).mono fun _ hx=>hx.le
theorem plan (C:ℕ) (b:1≤B) (dp:0<δ):
 ∃θ a:ℝ,Plan C B θ δ a := by
 have pos: ∀ᶠ x:ℝ in 𝓝[>] 0,0<x := self_mem_nhdsWithin
 obtain ⟨a,pa,one,two⟩ := (pos.and ((tiny_step (B*C) one_pos).and
  (tiny_step (4*B*(B*C)^2) (show 0<δ/4 by positivity)))).exists
 have cost:4*B*(a*(B*C))^2≤a*δ/4 := by
  linarith only [mul_le_mul_of_nonneg_left two pa.le]
 obtain ⟨θ,pt,small,width,cheap,charge⟩ := (pos.and ((tiny_step 1 dp).and
  ((tiny_step (2*B) one_pos).and ((tiny_step (8*weight B)
    (show (0:ℝ)<1/2 by norm_num)).and
    (tiny_step (8*weight B*(4*B)) (show 0<a*δ/4 by positivity)))))).exists
 exact ⟨θ,a,b,dp,pt,by simpa using small,width,cheap,pa,
  by rw [mul_comm];exact one,cost,by rwa [mul_right_comm]⟩
theorem tail_threshold {c:ℝ} (pc:0<c) (pt:0<θ):
 ∃D₀:ℝ,∀D≥D₀,0<D→exp (-c*D)≤(θ/D)^2 := by
 have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
  (tendsto_id.atTop_mul_const pc)
 obtain ⟨D₀,big⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds
  (show (0:ℝ)<c^2*θ^2 by positivity)))
 refine ⟨D₀,fun D hd pd=>?_⟩
 have le:(D*c)^2*exp (-(D*c))<c^2*θ^2 := big D hd
 rw [div_pow,le_div_iff₀ (by positivity)]
 apply (mul_le_mul_iff_right₀ (show 0<c^2 by positivity)).mp
 rw [neg_mul,mul_comm c D]
 linarith only [le]
end
end Designs.Round
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
variable {a:ℝ}
def reward (B θ:ℝ) := θ/(4*B)
def success (E:Finset ι) (u:ι→Face n k) (G:Family n t)
    (p z:ℝ) (A:Finset ι) := Local.avoid (bad E u p z) (tests E u G) A
theorem survival_gain (reg:Regular C ε D G F X E u)
 (s:Feasible C (b k t) D ε θ δ p a) (sub:W⊆G):
 -((zone E u W).card:ℝ)*p+price (b k t) θ p*(zone E u W).card≤
   -reward (b k t) θ*W.card := by
 let B := (b k t:ℝ)
 have bp:0<B := lt_of_lt_of_le zero_lt_one s.width
 have low := zone_lower reg sub
 have lo:(W.card:ℝ)*(D/2)≤((zone E u W).card:ℝ)*b k t := by
  apply le_trans _ low
  exact mul_le_mul_of_nonneg_left (by nlinarith [s.small,s.positive]) (Nat.cast_nonneg _)
 have cut := mul_le_mul_of_nonneg_right s.cheap
  (Nat.cast_nonneg (α := ℝ) (zone E u W).card)
 have h:(p/2)*((zone E u W).card:ℝ)≥reward (b k t) θ*W.card := by
  unfold reward
  rw [←s.eq,div_mul_eq_mul_div (p*D),ge_iff_le,div_le_iff₀ (by positivity:(0:ℝ)<4*B)]
  try unfold B
  linarith only [mul_le_mul_of_nonneg_right lo s.rate]
 linarith only [cut,h]
theorem survival (reg:Regular C ε D G F X E u)
 (s:Feasible C (b k t) D ε θ δ p a) (sub:W⊆G):
 pr E p (fun A=>Disjoint (zone E u W) A∧success E u G p (δ*θ*D) A)/
  pr E p (success E u G p (δ*θ*D))≤exp (-reward (b k t) θ*W.card) := by
 have uses:Local.Uses (fun A=>Disjoint (zone E u W) A) (zone E u W) :=
  fun _ no _=>by simp only [disjoint_insert_right,and_iff_right no]
 apply ((admissible reg s).conditional uses).trans
 rw [absent p (zone_sub _ _ _)]
 apply (mul_le_mul_of_nonneg_right (miss_exp s.prob _) (exp_pos _).le).trans
 rw [←exp_add]
 exact exp_le_exp.mpr (survival_gain reg s sub)
theorem no_contact (ok:success E u G p D A) (sub:A⊆E)
 (hi:i∈A) (hj:j∈A) (hv:v∈rows t u i) (hv':v∈rows t u j):i=j := by
 by_contra ne
 have h:j∈neighbors t E u i := mem_zone.mpr ⟨sub hj,v,hv,hv'⟩
 exact ok (.inl (i,j)) (tests_left.mpr ⟨⟨sub hi,sub hj⟩,ne,h⟩) ⟨hi,hj⟩
end
end Designs.Round
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
theorem packing (ok:success E u G p D A) (sub:A⊆E):
 IsPacking t (A.image u) := by
 apply Finset.sup_le
 intro v _
 apply card_le_one.mpr
 intro T hT U hU
 obtain ⟨ht,vt⟩ := mem_filter.mp hT
 obtain ⟨hu,vu⟩ := mem_filter.mp hU
 obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
 obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
 exact congrArg u (no_contact ok sub hi hj (mem_rows.mpr vt) (mem_rows.mpr vu))
theorem covered_iff:v∈covered t (A.image u)↔∃i∈A,v∈rows t u i := by
 rw [Thin.cover_mem]
 constructor
 ·rintro ⟨T,hT,h⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hT
  exact ⟨i,hi,mem_rows.mpr h⟩
 rintro ⟨i,hi,hv⟩
 exact ⟨u i,mem_image_of_mem _ hi,mem_rows.mp hv⟩
theorem untouched (sub:A⊆E) (inc:W⊆G):
 W⊆G \ covered t (A.image u)↔Disjoint (zone E u W) A := by
 constructor
 ·intro h
  apply disjoint_left.mpr
  intro i hi ha
  obtain ⟨_,v,hv,hvi⟩ := mem_zone.mp hi
  exact (mem_sdiff.mp (h hv)).2 (covered_iff.mpr ⟨i,ha,hvi⟩)
 intro dj v hv
 refine mem_sdiff.mpr ⟨inc hv,fun h=>?_⟩
 obtain ⟨i,hi,hv'⟩ := covered_iff.mp h
 exact disjoint_left.mp dj (mem_zone.mpr ⟨sub hi,v,hv,hv'⟩) hi
theorem surviving_star (sub:A⊆E) (out:v∉covered t (A.image u)):
 star (remove E u (covered t (A.image u))) u v=retained E u v A := by
 ext i
 rw [mem_star,remove,mem_filter,retained,mem_filter,mem_star]
 constructor
 ·rintro ⟨⟨hi,h⟩,hv⟩
  refine ⟨⟨hi,hv⟩,disjoint_left.mpr ?_⟩
  intro j hj ha
  obtain ⟨_,f,hf,hj'⟩ := mem_zone.mp hj
  exact h f (covered_iff.mpr ⟨j,ha,hj'⟩) (mem_rows.mp (mem_erase.mp hf).2)
 rintro ⟨⟨hi,hv⟩,dj⟩
 refine ⟨⟨hi,?_⟩,hv⟩
 intro f hf fi
 have ne:f≠v := fun eq=>out (eq▸hf)
 obtain ⟨j,hj,hj'⟩ := covered_iff.mp hf
 exact disjoint_left.mp dj (mem_zone.mpr
  ⟨sub hj,f,mem_erase.mpr ⟨ne,mem_rows.mpr fi⟩,hj'⟩) hj
end
end Designs.Round
end
end
section
section
namespace Designs.Local
open Finset Real
open scoped Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p β:ℝ}
variable {f:Finset α→Prop}
theorem restrict (hp:0≤p) (hp':p≤1) (pos:0<pr A p f):
 ∃(ι:Type) (_:Fintype ι) (U:ι→Finset α) (w:ι→ℝ),
  (∀i,0≤w i)∧(∑i,w i=1)∧(∀i,U i⊆A∧f (U i))∧
  ∀g:Finset α→Prop,∑i with g (U i),w i=
   pr A p (fun D=>g D∧f D)/pr A p f := by
 let S := A.powerset.filter f
 let w (i:S) := atom p A.card i.val.card/pr A p f
 have valid (i:S):i.val⊆A∧f i.val :=
  ⟨mem_powerset.mp (mem_filter.mp i.property).1,(mem_filter.mp i.property).2⟩
 have eq (g:Finset α→Prop):
  (∑i:S with g i.val,w i)=pr A p (fun D=>g D∧f D)/pr A p f := by
  let h (D:Finset α) := if g D then atom p A.card D.card/pr A p f else 0
  rw [sum_filter]
  change (∑i:S,h i.val)=_
  rw [show (∑i:S,h i.val)=∑D∈S,h D from sum_attach _ _]
  unfold S
  conv_rhs=>lhs;unfold pr
  rw [sum_filter,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro D _
  by_cases y:f D<;>by_cases x:g D<;>simp [h,x,y,div_eq_mul_inv]
 refine ⟨S,inferInstance,Subtype.val,w,fun i=>div_nonneg
  (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)) pos.le,?_,valid,eq⟩
 simpa [div_self pos.ne'] using eq (fun _=>True)
end
end Designs.Local
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
variable {a:ℝ}
theorem update (reg:Regular C ε D G F X E u) (s:Scale C (b k t) D ε θ δ p)
 (sub:A⊆E) (ok:success E u G p (δ*θ*D) A):
 Regular C (nextError (b k t) ε θ δ) (factor (b k t) θ*D)
  (G \ covered t (A.image u)) F X (remove E u (covered t (A.image u))) u := by
 have acc (v:Face n t) (hv:v∈G \ covered t (A.image u)):
  -(nextError (b k t) ε θ δ*(factor (b k t) θ*D))≤ score E u v A-factor (b k t) θ*D∧
    score E u v A-factor (b k t) θ*D≤nextError (b k t) ε θ δ*(factor (b k t) θ*D) := by
  have good := lt_of_not_ge (show ¬δ*θ*D≤ |score E u v A-Coin.mean E p (score E u v)|
   from ok (.inr v) (tests_right.mpr (mem_sdiff.mp hv).1))
  exact abs_le.mp (s.advance (reg.low v (mem_sdiff.mp hv).1)
   (reg.high v (mem_sdiff.mp hv).1) (mean_bound reg s v) good.le)
 refine ⟨fun _ hi=>removed_good reg.good hi,
  fun _ hi=>reg.present _ (mem_filter.mp hi).1,?_,?_,?_⟩
 ·intro v hv
  rw [surviving_star sub (mem_sdiff.mp hv).2]
  have h := (acc v hv).1
  unfold score at h
  linarith only [h]
 ·intro v hv
  rw [surviving_star sub (mem_sdiff.mp hv).2]
  have h := (acc v hv).2
  unfold score at h
  linarith only [h]
 intro v f ne
 exact (card_le_card (filter_subset_filter _ (filter_subset_filter _ (filter_subset _ _)))).trans
  (reg.pairs v f ne)
def StepLaw (C:ℕ) (ε D r:ℝ) (G:Family n t) (F X:Family n k)
    (u:ι→Face n k) :=
 ∃(σ:Type) (_:Fintype σ) (V:σ→Family n t) (S:σ→Finset ι) (w:σ→ℝ),
  (∀i,0≤w i)∧(∑i,w i=1)∧
  (∀i,V i⊆G∧Residual.Partial (Residual.loadOf G) (Residual.loadOf (V i)) F X∧
    Regular C ε D (V i) F X (S i) u)∧
  ∀W⊆G,∑i with W⊆V i,w i≤exp (-r*W.card)
theorem filter_equal {α:Type} {D:Finset α} {p:α→Prop} {a b:DecidablePred p}:
 @Finset.filter α p a D=@Finset.filter α p b D := by
 rw [Subsingleton.elim a b]
theorem round (reg:Regular C ε D G F X E u)
 (s:Feasible C (b k t) D ε θ δ p a):
 StepLaw C (nextError (b k t) ε θ δ) (factor (b k t) θ*D)
  (reward (b k t) θ) G F X u := by
 obtain ⟨σ,inst,U,w,pos,norm,valid,eq⟩ := Local.restrict s.rate s.prob (admissible reg s).positive
 refine ⟨σ,inst,(fun i=>G \ covered t ((U i).image u)),
  (fun i=>remove E u (covered t ((U i).image u))),w,pos,norm,?_,?_⟩
 ·intro i
  obtain ⟨sub,ok⟩ := valid i
  refine ⟨sdiff_subset,partial_pack ?_ ?_ (packing ok sub),update reg s.toScale sub ok⟩
  ·intro T hT
   obtain ⟨j,hj,rfl⟩ := mem_image.mp hT
   exact reg.good j (sub hj)
  intro T hT
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hT
  exact reg.present j (sub hj)
 intro W sub
 have iff (i:σ) (_:i∈univ) :=
  untouched (u := u) (valid i).1 sub
 rw [filter_congr iff]
 apply le_trans _ (survival reg s sub)
 have he := eq (fun A=>Disjoint (zone E u W) A)
 apply le_of_eq
 refine Eq.trans ?_ he
 apply sum_congr _ (fun _ _=>rfl)
 exact filter_equal
end
end Designs.Round
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
open Residual
def Law (r:ℝ) (G:Family n t) (F X:Family n k) :=
 ∃(σ:Type) (_:Fintype σ) (V:σ→Family n t) (w:σ→ℝ),
  (∀i,0≤w i)∧(∑i,w i=1)∧
  (∀i,V i⊆G∧Partial (loadOf G) (loadOf (V i)) F X)∧
  ∀W⊆G,∑i with W⊆V i,w i≤exp (-r*W.card)
theorem initial (G:Family n t) (F X:Family n k):Law 0 G F X := by
 refine ⟨Unit,inferInstance,fun _=>G,fun _=>1,fun _=>zero_le_one,by simp,
  fun _=>⟨Subset.refl _,∅,disjoint_empty_left _,empty_subset _,fun e=>by simp [degree]⟩,?_⟩
 intro W sub
 simp [sub]
theorem compose {r s:ℝ} (ht:t≤k) (step:StepLaw C ε D r G F X u)
 (next:∀(V:Family n t) S,Regular C ε D V F X S u→Law s V F X):Law (r+s) G F X := by
 obtain ⟨σ,inst,V,S,w,pos,norm,valid,test⟩ := step
 have follows (i) := next (V i) (S i) (valid i).2.2
 unfold Law at follows
 choose τ inst' U q nn total done law using follows
 let _:∀i,Fintype (τ i) := inst'
 let out := fun a: Σ i,τ i=>U a.1 a.2
 let mass := fun a: Σ i,τ i=>w a.1*q a.1 a.2
 refine ⟨Σ i,τ i,inferInstance,out,mass,
  fun a=>mul_nonneg (pos a.1) (nn a.1 a.2),?_,?_,?_⟩
 ·simp only [Fintype.sum_sigma,mass,←mul_sum,total,mul_one,norm]
 ·rintro ⟨i,j⟩
  refine ⟨(done i j).1.trans (valid i).1,?_⟩
  have h := Repair.combine ht (valid i).2.1 (done i j).2
  simpa [out] using h
 intro W sub
 have one (i) (_:i∈univ):
  (∑j:τ i,if W⊆out ⟨i,j⟩ then mass ⟨i,j⟩ else 0)≤
    (if W⊆V i then w i else 0)*exp (-s*W.card) := by
  by_cases h:W⊆V i
  ·rw [if_pos h]
   apply le_trans _ (mul_le_mul_of_nonneg_left (law i W h) (pos i))
   rw [sum_filter,mul_sum]
   exact le_of_eq (sum_congr rfl fun j _=>by
    by_cases b:W⊆U i j<;>simp [out,mass,b])
  have no (j):¬W⊆out ⟨i,j⟩ := fun b=>h (b.trans (done i j).1)
  simp [h,no]
 rw [sum_filter,Fintype.sum_sigma]
 apply (sum_le_sum one).trans
 rw [←sum_mul,←sum_filter]
 apply (mul_le_mul_of_nonneg_right (test W sub) (exp_pos _).le).trans_eq
 rw [←exp_add];congr 1;ring
theorem conclude {r:ℝ} {Y:ℕ} (hy:0<Y)
 (big:log Y≤r) (law:Law r G F X):Leftovers Y G F X := by
 obtain ⟨σ,inst,V,w,pos,norm,done,test⟩ := law
 refine ⟨σ,inst,V,w,pos,norm,?_,done⟩
 intro W
 by_cases h:W⊆G
 ·apply (mul_le_mul_of_nonneg_left (test _ h) (Nat.cast_nonneg _)).trans
  rw [Thin.power_exact _ hy,←exp_add,←exp_zero]
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α := ℝ) W.card)]
 have no (i):¬W⊆V i := fun h'=>h (h'.trans (done i).1)
 simp [no]
end
end Designs.Round
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
variable {B a D₀:ℝ}
def Works (C:ℕ) (B θ δ a D₀:ℝ) :=
 ∀D≥D₀,∀ε:ℝ,0≤ε→ε≤1/2→Feasible C B D ε θ δ (θ/D) a
theorem Plan.threshold (h:Plan C B θ δ a):∃D₀:ℝ,Works C B θ δ a D₀ := by
 have dp := h.slack
 have tp := h.step
 have ap := h.tilt
 obtain ⟨D₁,tail⟩ := tail_threshold (show 0<a*δ*θ/2 by positivity) tp
 refine ⟨max D₁ (max (4*θ) (C/δ)),?_⟩
 intro D hd ε ep es
 obtain ⟨large,big⟩ := max_le_iff.mp hd
 obtain ⟨cut,cap⟩ := max_le_iff.mp big
 have pos:0<D := by linarith
 have rate:0≤θ/D := by positivity
 have small:θ/D≤1/4 := by rw [div_le_iff₀ pos];linarith
 have tiny:8*(θ/D)^2≤1 := by nlinarith only [pow_le_pow_left₀ rate small 2]
 have sc:Scale C B D ε θ δ (θ/D) :=
  ⟨h.width,pos,ep,es,tp,h.small,h.width_step,(div_le_iff₀' dp).mp cap,
   rate,by linarith,div_mul_cancel₀ _ pos.ne'⟩
 refine ⟨sc,tiny,?_,ap,h.range,h.variance,?_,tail _ large pos⟩
 ·unfold price
  linarith only [mul_le_mul_of_nonneg_right h.cost rate]
 unfold price
 linarith only [mul_le_mul_of_nonneg_right h.charge rate]
theorem Plan.iterate (h:Plan C (b k t) θ δ a)
 (works:Works C (b k t) θ δ a D₀) (ht:t≤k) (r:ℕ)
 (ep:0≤ε)
 (slack:(ε+δ)*exp (24*(b k t:ℝ)^2*θ*r)≤1/2)
 (big:D₀*2^r≤D) (reg:Regular C ε D G F X E u):
 Law (r*reward (b k t) θ) G F X := by
 induction r generalizing ε D G E with
 | zero=>rw [Nat.cast_zero,zero_mul];exact initial _ _ _
 | succ r ih=>
   let B := (b k t:ℝ)
   have dp := h.slack
   have tp := h.step
   have small:ε≤1/2 := by
    apply le_trans _ slack
    apply le_trans (show ε≤ε+δ by linarith)
    exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
   have pos:0<D₀ := by exact (works D₀ le_rfl 0 le_rfl (by norm_num)).positive
   have large:D₀≤D := (le_mul_of_one_le_right pos.le (one_le_pow₀
    (by norm_num:(1:ℝ)≤2))).trans big
   have s := works D large ε ep small
   rw [Nat.cast_succ,add_mul,one_mul,add_comm]
   apply compose ht (round reg s)
   intro V S reg'
   refine ih ?_ ?_ ?_ reg'
   ·unfold nextError;positivity
   ·have aux := add_one_le_exp (24*B^2*θ)
    have step:nextError B ε θ δ+δ≤(ε+δ)*exp (24*B^2*θ) := by
     unfold nextError
     linarith only [mul_le_mul_of_nonneg_left aux (show 0≤ε+δ by positivity)]
    apply (mul_le_mul_of_nonneg_right step (exp_pos _).le).trans
    rw [mul_assoc,←exp_add]
    rw [Nat.cast_succ,mul_add,mul_one,add_comm (_*(r:ℝ))] at slack
    exact slack
   rw [pow_succ] at big
   linarith only [big,mul_le_mul_of_nonneg_right s.toScale.factor_le.1 s.positive.le]
end
end Designs.Round
end
end
section
section
namespace Designs.Protect
open Finset Residual Extension Transversal
open scoped Classical
noncomputable section
variable {n k t d r K Y D κ M:ℕ} {G R:Family n t}
variable {A U:Family n 1} {g:Face n 1→ℕ}
theorem points (n:ℕ):(univ:Family n 1).card=n := by
 rw [card_univ,face_count,N,Nat.choose_one_right]
theorem dense (enough:D*(n-A.card)≤n):Dense D A := by
 let X := insert (∅ :Finset (Fin n)) (A.image Subtype.val)
 have row (e:Face n 1):e∈A↔e.val∈X := by
  constructor
  ·exact fun h=>mem_insert_of_mem (mem_image.mpr ⟨e,h,rfl⟩)
  intro h
  rcases mem_insert.mp h with empty | he
  ·have eq := e.property
   rw [empty,card_empty] at eq
   omega
  obtain ⟨f,hf,eq⟩ := mem_image.mp he
  exact (Subtype.ext eq:f=e)▸hf
 refine ⟨X,mem_insert_self _ _,?_,row,?_⟩
 ·intro W hw
  have sz:W.card≤1 := by
   rcases mem_insert.mp hw with empty | he
   ·simp [empty]
   obtain ⟨f,_,rfl⟩ := mem_image.mp he
   exact f.property.le
  refine ⟨sz,fun V inc=>?_⟩
  by_cases e:V= ∅
  ·rw [e];exact mem_insert_self _ _
  have p := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  exact (eq_of_subset_of_card_le inc (by omega)).symm▸hw
 intro W _ small
 have e:W= ∅ := card_eq_zero.mp (by omega)
 subst W
 apply le_trans _ enough
 apply Nat.mul_le_mul_left
 rw [show n-A.card=(univ \ A).card by rw [card_sdiff_of_subset (subset_univ _),points]]
 apply card_le_card_of_injOn (fun x=>(⟨{x},card_singleton _⟩:Face n 1))
 ·intro x hx
  exact mem_sdiff.mpr ⟨mem_univ _,fun h=>((mem_filter.mp hx).2.resolve_left
   (notMem_empty x)) ((row _).mp h)⟩
 intro x _ y _ h
 exact singleton_injective (congrArg Subtype.val h)
def active (g:Face n 1→ℕ) := univ.filter fun e=>g e=1
theorem load (one:∀e,g e≤1):loadOf (active g)=g := by
 funext e
 simp only [loadOf,active,mem_filter,mem_univ,true_and]
 have := one e
 split<;>omega
theorem missing (off:∀e,e∉U→ g e=1):
 n-(active g).card≤delta 0 U := by
 have sub:univ \ active g⊆U := by
  intro e he
  by_contra bad
  exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ _,off e bad⟩)
 have le := card_le_card sub
 rw [card_sdiff_of_subset (subset_univ _),points] at le
 apply le.trans
 have d := degree_le_delta U (⟨∅,rfl⟩:Face n 0)
 simpa [degree] using d
end
end Designs.Protect
end
end
section
section
namespace Designs.Protect
open Finset Residual Extension Transversal
open scoped Classical
noncomputable section
variable {n k t d r K Y D κ M:ℕ} {G R:Family n t}
variable {A:Family n 1} {F:Family n (d+1)}
theorem parameters (hd:1≤D) (big:D≤Y) (hn:24*Y≤n)
 (few:8*D*(n-A.card)≤n):
 ∃r,3*Y*r≤A.card∧n≤4*Y*r∧∀R∈A.powersetCard r,Dense D (A \ R) := by
 let q := n/(4*Y)
 have le:4*Y*q≤n := Nat.mul_div_le _ _
 have lt:n<4*Y*(q+1) := by
  have p:0<4*Y := by omega
  exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self q) |>.trans_eq (Nat.mul_comm _ _)
 have sparse:8*(n-A.card)≤n := (Nat.mul_le_mul_right _
  (by omega:8≤8*D)).trans few
 rw [Nat.mul_assoc] at le few
 refine ⟨q+1,?_,lt.le,?_⟩
 ·rw [Nat.mul_assoc,Nat.mul_succ];omega
 intro R hR
 obtain ⟨sub,eq⟩ := mem_powersetCard.mp hR
 apply dense
 rw [card_sdiff_of_subset sub,eq]
 apply (Nat.mul_le_mul_left _ (show n-(A.card-(q+1))≤n-A.card+(q+1) by omega)).trans
 rw [Nat.mul_add]
 have cmp := Nat.mul_le_mul_right (q+1) big
 rw [Nat.mul_succ Y] at cmp
 omega
theorem from_uniform (hy:1≤Y) (hn:3≤n) (small:3*Y*r≤A.card)
 (enough:n≤4*Y*r)
 (step:∀R∈A.powersetCard r,Reliable 1 κ (M+1) (Leftovers (3*Y) (A \ R) F)):
 Reliable 1 κ M (MatchingData Y 1 (loadOf A) F) := by
 have ne:(A.powersetCard r).Nonempty := by
  apply card_pos.mp
  rw [card_powersetCard]
  exact Nat.choose_pos ((Nat.le_mul_of_pos_left _ (by omega:0<3*Y)).trans small)
 apply (many_inputs ne hn (fun R=>Leftovers (3*Y) (A \ R) F) step).mono
 intro X h
 exact matching hy small enough (filter_subset _ _) h fun i=>(mem_filter.mp i.property).2
theorem matching_of_nibble (h:Nibble (d+1) 1 κ (M+1)):MatchingNibble d κ M := by
 intro Y₀
 obtain ⟨D,hd,ok⟩ := h
 let Y := Y₀+D
 have hy:1≤Y := by unfold Y;omega
 obtain ⟨n₀,go⟩ := ok (3*Y) (by omega)
 refine ⟨Y,1,8*D,Nat.le_add_right _ _,le_rfl,by omega,n₀+24*Y,?_⟩
 intro n hn U hu g one off F hf
 have few := (Nat.mul_le_mul_left _ (missing off)).trans hu
 obtain ⟨r,small,enough,denseG⟩ := parameters hd (show D≤Y from Nat.le_add_left _ _)
  (by omega) few
 rw [←load one]
 apply from_uniform hy (by omega) small enough
 intro R hR
 exact go n (by omega) _ (denseG R hR) F
  ((Nat.mul_le_mul_right _ (show D≤8*D by omega)).trans hf)
end
end Designs.Protect
end
end
section
section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Family n t} {Q:Family n k} {v:Face n t}
def density (k t κ M:ℕ) := need k t (speed t (3*κ) (M*2+1))
def bound (t M:ℕ) := cap t (M*2+2)
theorem density_pos (k t κ M:ℕ):1≤density k t κ M :=
 (tolerance_pos _ _).trans (Nat.le_add_left _ _)
theorem expose (hk:t<k) (tp:1≤t) (kp:1≤κ) (mp:1≤M)
 {ε:ℝ} (pos:0<ε) (D₀:ℝ):
 ∃n₀:ℕ,∀n≥n₀,∀G:Family n t,Dense (density k t κ M) G→
 ∀F:Family n k,density k t κ M*delta t F≤B n k t→
 Reliable t κ M (Ready (bound t M) ε D₀ G F) := by
 let K := 3*κ
 let P := M*2
 let C := bound t M
 let A := budget k t K (P+1)
 obtain ⟨a,pa,up,down⟩ := scale_tolerance pos
 obtain ⟨H,h⟩ := exists_nat_gt (8*(C:ℝ)/ε)
 have ph:0<H := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) h)
 have wide:8*(C:ℝ)≤ε*H := by rw [mul_comm ε];exact ((div_lt_iff₀ pos).mp h).le
 obtain ⟨E,le⟩ := exists_nat_gt (exp a*b k t*b k t)
 obtain ⟨L₀,ll⟩ := exists_nat_gt (exp (tilt K (P+1+t) H)*b k t*coefficient k E)
 let L := L₀+2*A^t+1
 have lp:0<L := Nat.succ_pos _
 have init:2*A^t≤L := (Nat.le_add_left _ _).trans (Nat.le_succ _)
 have large := ll.le.trans (Nat.cast_le.mpr (show L₀≤L from
  (Nat.le_add_right _ _).trans (Nat.le_succ _)))
 obtain ⟨J,go⟩ := first_sample hk tp (show 1≤K by unfold K;omega) P lp pa.ne'
 obtain ⟨r,start⟩ := exists_nat_gt (2*D₀)
 obtain ⟨n₀,trial⟩ := go (r+H*J+1)
 refine ⟨n₀+A+2*(k+t)+2^κ+1,?_⟩
 intro n hn G host F sparse
 have p := Nat.zero_le (2^κ)
 have tol:tolerance k t≤density k t κ M := Nat.le_add_left _ _
 have first := trial n (by omega) G (weaken tol host) F
  ((Nat.mul_le_mul_right _ tol).trans sparse)
 refine Residual.bind (by omega) first ?_ (fun sub=>ready_mono sub) mp
 intro X success
 exact after_seed hk (by omega) host sparse (show A≤n by omega)
  pa up down ph wide le.le init large lp start.le success
end
end Designs.Repair
end
end
section
section
namespace Designs
theorem Repair.nibble_of_matching {k t κ M:ℕ} (hk:t<k)
 (tp:1≤t) (kp:1≤κ) (mp:1≤M)
 (step:Repair.MatchLaw k t):Residual.Nibble k t κ M := by
 refine ⟨Repair.density k t κ M,Repair.density_pos _ _ _ _,?_⟩
 intro Y hy
 obtain ⟨ε,D₀,pos,law⟩ := step (Repair.bound t M) Y hy
 obtain ⟨n₀,run⟩ := Repair.expose hk tp kp mp pos D₀
 refine ⟨n₀,fun n hn G dense F ban=>(run n hn G dense F ban).mono ?_⟩
 intro X success
 obtain ⟨Q,ok,inc,pack,ι,E,p,D,big,reg⟩ := success
 have result := Repair.finish hk.le ok inc pack (law n _ _ _ ι E p D big reg)
 simpa using result
end Designs
end
end
section
section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section
variable {n k t C:ℕ} {ι:Type} {E A:Finset ι} {u:ι→Face n k}
 {G W:Family n t} {F X:Family n k} {v f:Face n t} {i j:ι}
 {D ε θ δ p:ℝ}
theorem duration {B a:ℝ} (h:Plan C B θ δ a) {T:ℝ} (pT:0≤T):
 ∃r:ℕ,T≤(r:ℝ)*reward B θ∧θ*r≤4*B*T+1 := by
 let m := 4*B*T/θ
 have bp:0<B := by linarith [h.width]
 have pt := h.step
 have pos:0≤ m := by unfold m;positivity
 have up := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one pos).le pt.le
 have down := (div_le_iff₀ pt).mp (show 4*B*T/θ≤(⌈m⌉₊:ℝ) from Nat.le_ceil _)
 have cut:θ≤1 := by
  have := mul_le_mul_of_nonneg_right h.width pt.le
  linarith [h.width_step]
 refine ⟨⌈m⌉₊,?_,?_⟩
 ·rw [reward,←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [down]
 unfold m at up
 rw [mul_add,mul_div_cancel₀ _ pt.ne',mul_one] at up
 exact up.trans (add_le_add le_rfl cut)
theorem matching (ht:t≤k):MatchLaw k t := by
 intro C Y hy
 let B := (b k t:ℝ)
 let T := log Y
 let Z := exp (24*B^2*(4*B*T+1))
 have pZ:0<Z := exp_pos _
 let δ := (1:ℝ)/(4*Z)
 have dp:0<δ := by unfold δ;positivity
 have width:1≤B := by
  unfold B
  rw [←Nat.cast_one (R := ℝ),Nat.cast_le]
  exact Nat.choose_pos ht
 obtain ⟨θ,a,h⟩ := plan C width dp
 obtain ⟨D₀,works⟩ := h.threshold
 obtain ⟨r,low,high⟩ := duration h (show 0≤T from log_natCast_nonneg _)
 have slack:(δ+δ)*exp (24*B^2*θ*r)≤1/2 := by
  have step:exp (24*B^2*θ*r)≤Z := by
   rw [mul_assoc (24*B^2)]
   exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left high (by positivity))
  apply (mul_le_mul_of_nonneg_left step (by positivity)).trans_eq
  unfold δ;field_simp;ring
 refine ⟨δ,D₀*2^r,dp,?_⟩
 intro n G F X ι E u D large reg
 exact conclude hy low (h.iterate works ht r dp.le slack large reg)
end
end Designs.Round
section
namespace Designs
theorem partial_packing {k t κ M:ℕ} (hk:t<k) (ht:1≤t)
 (hκ:1≤κ) (hm:1≤M):Residual.Nibble k t κ M :=
 Repair.nibble_of_matching hk ht hκ hm (Round.matching hk.le)
theorem strength_one {d κ M:ℕ} (hd:1≤d) (hκ:1≤κ) (hm:1≤M):
 Residual.Solves (d+1) 1 1 κ M :=
 Transversal.base_case hm (Protect.matching_of_nibble
  (partial_packing (by omega) le_rfl (by omega) (by omega)))
end Designs
end
end
end
section
section
namespace Designs.Reserve
open Finset Balance Residual Link Extension
open scoped Classical
noncomputable section
variable {k t κ p:ℕ}
theorem before_mono {n b C:ℕ} {g:Face n t→ℕ} {F X Y:Family n k}
 (sub:X⊆Y) (h:BeforeRows C b g F X):BeforeRows C b g F Y := by
 obtain ⟨R,P,G,Z,ab,dj,hd,⟨Q,good,inc,eq⟩,s,a,m⟩ := h
 exact ⟨R,P,G,Z,absorbs_mono ab sub,dj,hd,⟨Q,good,inc.trans sub,eq⟩,s,a,m⟩
theorem supply_faces (hk:t<k) (ht:1≤t) (hp:1≤p)
 (low:Smaller k t (3*κ) (p*2+(t+1))) (res:Construction k t (3*κ) (p*2)):
 Supplies k t κ p BeforeRows := by
 intro B₀ b₀
 obtain ⟨D,d₀,n₁,h⟩ := Link.uniform low
 let C := B₀+D+Repair.need k t D
 let A := 2*D*Request.cost k+3*C*(d k t+1)+1
 have c:1≤C := by unfold C;omega
 have pos:1≤faceMargin t A C := by unfold faceMargin;omega
 obtain ⟨E,b,e₀,b₁,n₂,s⟩ := res _ pos
 refine ⟨E+2*(3*C),b,by omega,b₁,n₁+n₂+2^κ+1+2*(k+t)+A,?_⟩
 intro n hn G host div F hf
 have z:0≤2^κ := Nat.zero_le _
 have a := s n (by omega) G (Repair.weaken (Nat.le_add_right _ _) host)
  F ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hf)
 refine bind (by omega) a ?_ (fun sub=>before_mono sub) hp
 intro X hx
 have u:B₀≤C := by unfold C;omega
 have v:D≤C := by unfold C;omega
 have w:Repair.need k t D≤C := Nat.le_add_left _ _
 have q := face_step hk ht (by omega) (by omega:A≤n) (by unfold A;omega)
  (by unfold A;omega:2*D*Request.cost k≤A) (by unfold A;omega:3*C*(d k t+1)≤A)
  (h n (by omega)) (Repair.weaken (Nat.le_add_left _ _) host) div v c w
  ((Nat.mul_le_mul_right _ (show C≤E+2*(3*C) by omega)).trans hf) hx
 apply q.mono
 rintro Y ⟨R,P,W,Z,ab,dj,hd,step,inc,small,rich⟩
 exact ⟨R,P,W,Z,ab,dj,Repair.weaken u hd,step,inc,(Nat.mul_le_mul_right _ u).trans small,rich⟩
theorem supply_rows (hk:t<k) (ht:1≤t) (hp:1≤p)
 (res:Supplies k t (3*κ) (p*2) BeforeRows):Supplies k t κ p Pilot := by
 intro D hd
 obtain ⟨A,C,a,c,n₀,h⟩ := res (margin k t (3*κ) (p*2) D) (by unfold margin;omega)
 let E := Repair.need k t (Repair.speed t (3*κ) (p*2))
 refine ⟨A+E,C,by omega,c,n₀+2^κ+1+2*(k+t)+requestSize k t (3*κ) (p*2) D,?_⟩
 intro n hn G host div F hf
 have z:0≤2^κ := Nat.zero_le _
 have first := h n (by omega) G (Repair.weaken (Nat.le_add_right _ _) host)
  div F ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hf)
 refine bind (by omega) first (fun X hx=>?_) (fun s=>pilot_mono s) hp
 exact clear_rows hk ht (by omega) (by omega) (fun e=>by unfold loadOf;split<;>omega) hx
  ((Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hf)
theorem dense_law (hk:t<k) (ht:1≤t) (hκ:1≤κ) (hp:1≤p)
 (supply:Supplies k t (3*(3*κ)) (p*2*2) Pilot):DenseLaw k t κ p := by
 let J := Sampling.cost (3*κ) t (p*2)
 have hj:1≤J := Sampling.cost_pos _ _ _
 obtain ⟨D,hD,law⟩ := partial_packing (κ := 3*(3*κ)) (M := p*2*2) hk ht (by omega) (by omega)
 obtain ⟨A,C,hA,hC,n₁,get⟩ := supply D hD
 have pos:1≤demand k t J C :=
  Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (by decide)
   (Nat.mul_pos (Nat.mul_pos (by decide) hj) hC))
 obtain ⟨n₂,run⟩ := law _ pos
 let N := 2^((3*κ)*(2*Sampling.width 1 (p*2*2) 2))
 refine ⟨A+D,by omega,n₁+n₂+2*k+4*C+capacity k C+2^(3*κ)+1+N+2^κ+1,?_⟩
 intro n hn G host div F hf
 have z:0≤2^κ := Nat.zero_le _
 have z':0≤2^(3*κ) := Nat.zero_le _
 have z'':0≤N := Nat.zero_le _
 have a := get n (by omega) G (Repair.weaken (Nat.le_add_right _ _) host)
  div F ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hf)
 refine finish_prepared hk.le ht hp (H := 1) (D := 2) le_rfl le_rfl
  (by omega) (by omega:N<n) ?_
 apply bind (by omega) a _ (fun sub=>Prepared.mono sub) (by omega)
 rintro X ⟨R,P,W,ab,dj,dense,first,rich⟩
 have b := run n (by omega) W dense F
  ((Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hf)
 exact b.mono (fun Z data=>prepare_last hk ht (by omega) hC hj (by omega) (by omega)
  (fun e=>by unfold loadOf;split<;>omega) div ab dj first rich data)
end
end Designs.Reserve
end
end
section
section
namespace Designs.Link
open Finset Balance Residual Reserve
open scoped Classical
noncomputable section
variable {n k t D κ p:ℕ}
theorem full (size:D*t≤n):Dense D (univ:Family n t) := by
 let X := (univ:Finset (Finset (Fin n))).filter fun U=>U.card≤t
 refine ⟨X,by simp [X],?_,?_,?_⟩
 ·intro U h
  have a := (mem_filter.mp h).2
  exact ⟨a,fun V v=>mem_filter.mpr ⟨mem_univ _,(card_le_card v).trans a⟩⟩
 ·intro e
  simp [X,e.property]
 intro U _ small
 have sub:(univ.filter fun x:Fin n=>x∈U∨insert x U∉X)⊆U := by
  intro x h
  exact (mem_filter.mp h).2.resolve_right fun a=>a (mem_filter.mpr
   ⟨mem_univ _,(card_insert_le _ _).trans small⟩)
 exact (Nat.mul_le_mul_left _ ((card_le_card sub).trans small.le)).trans size
theorem solves_of_dense (ht:1≤t) (h:DenseLaw k t κ p):Solves k t 1 κ p := by
 obtain ⟨D,pos,n₀,a⟩ := h
 refine ⟨2*D,by omega,n₀+2*D*t,?_⟩
 intro n hn U hu g one off div F hf
 let Z := univ.filter fun e=>g e=0
 have sub:Z⊆U := by
  intro e he
  by_contra no
  have := (mem_filter.mp he).2
  rw [off e no] at this
  contradiction
 have small:delta (t-1) Z≤delta (t-1) U := by
  apply Finset.sup_le
  intro V _
  exact (degree_mono sub V.val).trans (degree_le_delta U V)
 have eq:g=loadOf (univ \ Z) := by
  funext e
  have := one e
  simp only [loadOf,Z,mem_sdiff,mem_univ,mem_filter,true_and]
  split<;>omega
 rw [eq] at div ⊢
 exact a n (by omega) _ (dense_remove ht (full (by omega))
  ((Nat.mul_le_mul_left _ small).trans hu)) div F
  ((Nat.mul_le_mul_right _ (show D≤2*D by omega)).trans hf)
theorem missing_points {G:Family n 1} (host:Dense D G):
 D*delta 0 (univ \ G)≤n := by
 obtain ⟨X,zero,_,rows,ext⟩ := host
 let Z := univ.filter fun x:Fin n=>x∈(∅ :Finset (Fin n))∨insert x ∅ ∉X
 have sub:(univ \ G)⊆Z.image (fun x=>(⟨{x},card_singleton x⟩:Face n 1)) := by
  intro e he
  obtain ⟨x,hx⟩ := card_eq_one.mp e.property
  have h:x∈Z := mem_filter.mpr ⟨mem_univ _,Or.inr fun a=>
   (mem_sdiff.mp he).2 ((rows e).mpr (by rw [hx];exact a))⟩
  exact mem_image.mpr ⟨x,h,Subtype.ext hx.symm⟩
 have b:delta 0 (univ \ G)≤Z.card := by
  apply Finset.sup_le
  intro U _
  exact (card_filter_le _ _).trans ((card_le_card sub).trans card_image_le)
 exact (Nat.mul_le_mul_left _ b).trans (ext ∅ zero (by simp))
theorem base (hk:1<k) (hκ:1≤κ) (hp:1≤p):DenseLaw k 1 κ p := by
 cases k with
 | zero=>omega
 | succ d=>
   obtain ⟨D,a,n₀,h⟩ := strength_one (d := d) (by omega) hκ hp
   refine ⟨D,a,n₀,?_⟩
   intro n hn G host div F hf
   refine h n hn _ (missing_points host) _ (fun e=>by unfold loadOf;split<;>omega)
    ?_ div F hf
   intro e he
   have g:e∈G := by simpa using he
   simp [loadOf,g]
def Reserves:Prop :=
 ∀k t κ p,t<k→2≤t→1≤κ→1≤p→ Construction k t κ p
theorem induction (res:Reserves) (hk:t<k) (ht:1≤t) (hκ:1≤κ) (hp:1≤p):
 DenseLaw k t κ p := by
 induction t using Nat.strong_induction_on generalizing k κ p with
 | h t ih=>
   by_cases pt:t=1
   ·subst t
    exact base hk hκ hp
   apply dense_law hk ht hκ hp
   apply supply_rows hk ht (by omega)
   apply supply_faces hk ht (by omega)
   ·intro r small pos l _ hl
    exact ih r small hl pos (by omega) (by omega)
   exact res _ _ _ _ hk (by omega) (by omega) (by omega)
end
end Designs.Link
section
namespace Designs
theorem unit_of_reserves (res:Link.Reserves):Residual.UnitRows :=
 fun _ _ _ _ hk ht a b=>Link.solves_of_dense ht (Link.induction res hk ht a b)
end Designs
end
end
end
section
namespace Designs
open Finset
noncomputable section
open scoped Classical
theorem exists_of_reserves (res:Link.Reserves) {k t:ℕ} (hk:t<k) (ht:1≤t):
 ∃n₀:ℕ,k+t≤n₀∧∀n≥n₀,
  (∀i<t,(k-i).choose (t-i)∣(n-i).choose (t-i))→
  ∃P:Family n k,∀e:Face n t,degree P e.val=1 := by
 obtain ⟨C,_,n₀,h⟩ := unit_of_reserves res k t 1 1 hk ht le_rfl le_rfl
 refine ⟨n₀+k+t+2,by omega,fun n hn adm=>?_⟩
 have base:∀j:ℕ,delta j (∅ :Family n t)=0∧delta j (∅ :Family n k)=0 := by
  intro j;constructor<;>simp [delta,degree]
 have div:Divisible k (fun _:Face n t=>1) := by
  intro j hj U
  have e:(∑e:Face n t with U.val⊆e.val,1)=(n-j).choose (t-j) := by
   rw [←full_degree U hj.le,sum_const,smul_eq_mul,mul_one];rfl
  rw [e]
  exact adm j hj
 have good := h n (by omega) ∅ (by rw [(base _).1];omega) (fun _=>1) (fun _=>le_rfl)
  (fun _ _=>rfl) div ∅ (by rw [(base _).2];omega) n (by
    rw [one_mul];exact Nat.lt_two_pow_self.le)
 have pos:0<Fintype.card (Lists n k t n) := Pad.lists_pos hk.le (by omega)
 by_contra no
 push Not at no
 have all:(univ.filter fun x:Lists n k t n=>¬Residual.Fill (fun _:Face n t=>1) ∅ (seen x))=univ := by
  refine filter_true_of_mem fun x _ ⟨P,_,_,eq⟩=>?_
  obtain ⟨e,he⟩ := no P
  exact he (eq e)
 rw [all,pow_one,card_univ] at good
 have:2≤n := by omega
 nlinarith
end
end Designs
end
section
namespace Designs.Link
open Finset Residual Reserve Extension
open scoped Classical
theorem many_iff {n k t C:ℕ} {P:Family n t} {F:Family n k} {e:Face n t}:Many C P F e↔n^(k-t)≤C*
 (univ.filter fun B:Candidate k e=>B.val∉F∧e.val⊆B.val.val∧
   ∀g:Face n t,g.val⊆B.val.val→ g=e∨g∈P).card := by
 unfold Many d
 have:options P F e=(univ.filter fun B:Candidate k e=>B.val∉F∧e.val⊆B.val.val∧
  ∀g:Face n t,g.val⊆B.val.val→ g=e∨g∈P) := by
  ext B;unfold options
  exact ⟨fun h=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,fun h=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
 rw [this]
end Designs.Link
namespace Designs
open Finset
open scoped Classical
end Designs
end
section
namespace Designs.Link
open Finset Residual Reserve Extension
open scoped Classical
theorem mul_delta_le {n r j:ℕ} {A:Family n r} {D N:ℕ}:D*delta j A≤N↔∀U:Face n j,D*degree A U.val≤N := by
 constructor
 ·intro h U;exact (Nat.mul_le_mul_left _ (degree_le_delta A U)).trans h
 intro h
 rcases (univ:Family n j).eq_empty_or_nonempty with e | e
 ·simp [delta,e]
 obtain ⟨U,_,u⟩ := exists_mem_eq_sup univ e fun U:Face n j=>degree A U.val
 rw [delta,u];exact h U
theorem divisible_iff {n k t:ℕ} {A:Family n t}:Divisible k (loadOf A)↔
 ∀j<t,∀U:Face n j,(k-j).choose (t-j)∣ #{e∈A | U.1⊆e.1} := by
 have e (U:Finset (Fin n)):(∑e:Face n t with U⊆e.val,loadOf A e)= #{e∈A | U⊆e.1} := by
  unfold loadOf
  rw [sum_boole,filter_filter,Nat.cast_id]
  congr 1;ext;simp [and_comm]
 unfold Divisible L
 simp only [e]
theorem fill_iff {n k t m:ℕ} {A:Family n t} {F:Family n k} {x:Lists n k t m}:Fill (loadOf A) F (seen x)↔
 ∃Q:Family n k,(∀B∈Q,B∉F∧∃e i,(x e i).1=B)∧
  ∀e:Face n t,#{B∈Q | e.1⊆B.1}=if e∈A then 1 else 0 := by
 constructor
 ·rintro ⟨Q,a,b,c⟩
  exact ⟨Q,fun B hB=>⟨disjoint_left.mp a hB,by simpa [seen] using b hB⟩,c⟩
 ·rintro ⟨Q,a,c⟩
  exact ⟨Q,disjoint_left.mpr fun B hB=>(a B hB).1,fun B hB=>by simpa [seen] using (a B hB).2,c⟩
theorem layer_le {n s:ℕ} (hs:1≤ s) (M:Finset (Finset (Fin n))) (U:Face n (s-1)):
 degree (layer s M) U.val≤ #{x | x∉U.val∧insert x U.val∈M} := by
 have sub:((layer s M).filter fun T=>U.val⊆T.val).image Subtype.val⊆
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
 calc degree (layer s M) U.val= #(((layer s M).filter fun T=>U.val⊆T.val).image Subtype.val) :=
       (card_image_of_injective _ Subtype.val_injective).symm
  _≤_ := (card_le_card sub).trans card_image_le
theorem many_iff' {n k t C:ℕ} {P:Family n t} {F:Family n k} {e:Face n t}:Many C P F e↔n^(k-t)≤C*
 #{B:Face n k | B∉F∧e.1⊆B.1∧∀g:Face n t,g.1⊆B.1→ g=e∨g∈P} := by
 rw [many_iff]
 have: #(univ.filter fun B:Candidate k e=>B.val∉F∧e.val⊆B.val.val∧
  ∀g:Face n t,g.val⊆B.val.val→ g=e∨g∈P)=
  #{B:Face n k | B∉F∧e.1⊆B.1∧∀g:Face n t,g.1⊆B.1→ g=e∨g∈P} := by
  refine card_bij (fun B _=>B.val) (fun B h=>?_) (fun _ _ _ _ h=>Subtype.ext h) fun B h=>?_
  ·exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  ·have := (mem_filter.mp h).2
   exact ⟨⟨B,this.2.1⟩,mem_filter.mpr ⟨mem_univ _,this⟩,rfl⟩
 rw [this]
end Designs.Link
end
section
namespace Designs.Step
open Finset Filter Reserve Link
open scoped Classical
variable {n t w q:ℕ}
def Sm (q:ℕ) (M:Finset (Finset (Fin n))):Prop := ∅ ∉M∧∀U,q* #{x | x∉U∧insert x U∈M}≤n
end Designs.Step
end
section
namespace Designs.Step
open Finset Filter Reserve Link Residual Extension Balance
open scoped Classical
variable {n k t w q m C:ℕ}
theorem div_iff {A:Family n t}:Divisible k (loadOf A)↔∀U:Finset (Fin n),#U<t→(k-#U).choose (t-#U)∣ #{e∈A | U⊆e.1} := by
 rw [divisible_iff]
 exact ⟨fun h U hU=>h _ hU ⟨U,rfl⟩,fun h j hj U=>by have := h U.1 (by rw [U.2];exact hj);rwa [U.2] at this⟩
theorem rel_iff {p:Family n k→Prop} {κ M:ℕ}:Reliable t κ M p↔∀m,n≤2^(κ*m)→∃Z:Finset (Lists n k t m),n^M* #Z≤ #Z+ #Zᶜ∧∀x∉Z,p (seen x) := by
 refine forall₂_congr fun m _=>?_
 simp only [card_add_card_compl]
 refine ⟨fun h=>⟨_,h,fun x hx=>by simpa using hx⟩,fun ⟨Z,h,g⟩=>(Nat.mul_le_mul_left _ (card_le_card fun x hx=>?_)).trans h⟩
 by_contra c
 exact (mem_filter.mp hx).2 (g x c)
end Designs.Step
end
section
namespace Designs.Step
open Finset Filter Reserve Link Residual Extension Balance
open scoped Classical
def TT (k t:ℕ):Prop := ∀q,∃C>0,∀n≥C,∀X:Finset (Finset (Fin n)),∅ ∈X→(∀U∈X,#U≤t∧∀V⊆U,V∈X)→
 let v (A:Finset (Face n t)) := ∀U,#U<t→(k-#U).choose (t-#U)∣ #{e∈A | U⊆e.1}
 (∀U∈X,#U<t→C* #{x | x∈U∨insert x U∉X}≤n)→
 ∀F:Finset (Face n k),(∀e:Face n t,C* #{B∈F | e.1⊆B.1}≤(n-t).choose (k-t))→
 ∀m,n≤2^(q*m)→∃Z:Finset ((e:Face n t)→Fin m→{B:Face n k // e.1⊆B.1}),n^q* #Z≤ #Z+ #Zᶜ∧∀x∉Z,
 ∃V P:Finset (Face n t),∃M,P⊆V∧v V∧Sm q M∧(∀e∈V,e.1∈X)∧(∀U:Face n (t-1),q* #{e∈V | U.1⊆e.1}≤n)∧
 (∀W⊆P,v (V \ W)→∃Q:Finset (Face n k),(∀B∈Q,B∉F∧∃e i,(x e i).1=B)∧
 ∀e:Face n t,#{B∈Q | e.1⊆B.1}=if e∈V \ W then 1 else 0)∧∀e∉V,e.1∈X→(∀S∈M,¬S⊆e.1)→
 n^(k-t)≤C* #{B:Face n k | B∉F∧e.1⊆B.1∧∀g:Face n t,g.1⊆B.1→ g=e∨g∈P}
end Designs.Step
end
section
namespace Designs.Step
open Finset Filter Reserve Link Residual Extension Balance
open scoped Classical
theorem res_of_tt (h:∀k t,2≤t→t<k→TT k t):Reserves := by
 intro k t κ p hk ht hκ hp D hD
 obtain ⟨C,hC,H⟩ := h k t ht hk (κ+p+D)
 refine ⟨C,C,hC,hC,C,fun n hn G ⟨X,zero,down,rows,ext⟩ F hF=>rel_iff.mpr fun m hm=>?_⟩
 obtain ⟨Z,z,good⟩ := H n hn X zero down ext F (mul_delta_le.mp hF) m
  (hm.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))))
 have np:0<n := lt_of_lt_of_le hC hn
 refine ⟨Z,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right np (by omega))).trans z,fun x hx=>?_⟩
 obtain ⟨R,P,M,PR,dvR,⟨e0,small⟩,inX,dgR,fill,many⟩ := good x hx
 have weak {a:ℕ} (b:(κ+p+D)*a≤n):D*a≤n := (Nat.mul_le_mul_right _ (by omega)).trans b
 refine ⟨R,P,layer t M,M.filter fun S=> #S<t,fun e he=>(rows e).mpr (inX e he),div_iff.mpr dvR,
  mul_delta_le.mpr fun U=>weak (dgR U),⟨PR,fun U hU d=>fill_iff.mpr (fill U hU (div_iff.mp d))⟩,
  ⟨fun S hS=>⟨nonempty_iff_ne_empty.mpr fun q=>e0 (q▸(mem_filter.mp hS).1),(mem_filter.mp hS).2⟩,
   fun s hs st=>mul_delta_le.mpr fun U=>?_⟩,mul_delta_le.mpr fun U=>?_,fun e he live hz=>many_iff'.mpr ?_⟩
 ·refine (Nat.mul_le_mul_left _ (degree_mono ?_ U.val)).trans
   ((Nat.mul_le_mul_left _ (layer_le hs M U)).trans (weak (small U.val)))
  exact fun e he=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp he).2).1⟩
 ·exact (Nat.mul_le_mul_left _ (layer_le (by omega) M U)).trans (weak (small U.val))
 ·obtain ⟨g,r⟩ := mem_sdiff.mp he
  refine many e r ((rows e).mp g) fun S hS sub=>?_
  by_cases c: #S<t
  ·exact live S (mem_filter.mpr ⟨hS,c⟩) sub
  ·have q:S=e.val := eq_of_subset_of_card_le sub (by rw [e.2];omega)
   exact hz (mem_filter.mpr ⟨mem_univ _,q▸hS⟩)
def DS:Prop := ∀k t:ℕ,1≤t→t<k→ ∀ᶠ n in atTop,(∀i<t,(k-i).choose (t-i)∣(n-i).choose (t-i))→
 ∃P:Finset (Finset (Fin n)),(∀B∈P,#B=k)∧∀S:Finset (Fin n),#S=t→∃! B,B∈P∧S⊆B
theorem ds_of_tt (h:∀k t,2≤t→t<k→TT k t):DS := by
 intro k t ht hk
 obtain ⟨n₀,_,g⟩ := exists_of_reserves (res_of_tt h) hk ht
 filter_upwards [eventually_ge_atTop n₀] with n hn adm
 obtain ⟨P,p⟩ := g n hn adm
 refine ⟨P.image Subtype.val,fun B hB=>?_,fun S hS=>?_⟩
 ·obtain ⟨T,_,rfl⟩ := mem_image.mp hB;exact T.2
 obtain ⟨T,hT⟩ := card_eq_one.mp (p ⟨S,hS⟩)
 have m:T∈P.filter fun T=>S⊆T.val := by rw [hT];exact mem_singleton_self T
 refine ⟨T.1,⟨mem_image_of_mem _ (mem_filter.mp m).1,(mem_filter.mp m).2⟩,?_⟩
 rintro _ ⟨hB,sub⟩
 obtain ⟨V,hV,rfl⟩ := mem_image.mp hB
 have v:V∈P.filter fun T=>S⊆T.val := mem_filter.mpr ⟨hV,sub⟩
 rw [hT] at v
 rw [mem_singleton.mp v]
end Designs.Step
end
section
namespace Designs.Step
theorem q4:(∀k t:ℕ,2≤t→t<k→TT k t)→DS := ds_of_tt
end Designs.Step
end
theorem OMA.solution : OMA.R_SteinerSystems_infinitely_many_steiner_t4_R2.H4 := Designs.Step.q4
