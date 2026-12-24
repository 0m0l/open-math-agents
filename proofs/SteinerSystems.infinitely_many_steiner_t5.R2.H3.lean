import OMAReductions.R_SteinerSystems_infinitely_many_steiner_t5_R2
import Mathlib
-- Problem: Steiner systems: infinitely many with t = 5, step R2.H3
-- The same statement and proof as step R3.H3 of Erdos722.erdos_722, filed by the same author.
-- Credit: @gearashi
-- Source: https://github.com/methuku-git-hub/ordinary-designs-lean/tree/5cfa8c31c6c37b527ba1541de214ee1827c43cb7/OrdinaryDesigns
/-!
# The reserve theorem from the pruning law

This is a port, in one file, of a part of the public Lean development ordinary-designs-lean by Abhishek Methuku with
OpenAI Codex (source above, Apache License 2.0), namely of what its modules OfferedTiles, BernoulliTrials
and MaskHosts need.
The development formalizes Hitting times for designs in random hypergraphs by Dong Yeap Kang, Hyunwoo Lee and Abhishek
Methuku.

Changes: the original is written for Lean 4.35.0, and some proofs were adapted to Lean 4.33.1 and the Mathlib version used
here. The modules are joined, declarations that are not needed, comments and optional blanks are removed.
The sections at the end are new. They bring the theorem to the wording of the step, in which every notion is written out.

Outline.
* Each tile gets private points, such that any two divisible states of the tile are joined by exchanging small packings.
  This gives a finite connected graph of prescriptions (sections on signed profiles, walks and the finite cap).
* Random placements of these enlarged tiles are offered, and placements that meet are dropped. With probability at least 3/4
  enough of them survive, with a sparse host for which the premise applies (sections on trials and offers).
* One random family of blocks serves many prescriptions at the same time: proposals are drawn in rounds, coupled to every
  prescription, and only isolated proposals are kept (mask sections). Fractional weights on each host start the process.
* A Sauer-Shelah bound for connected graphs shows that the same blocks support every divisible state of all tiles at once
  (sections on words). Spread bounds then let the lists contain these blocks.
* For a set W of deleted ports the premise leaves a part that is divisible on each tile, and the supported states decompose
  this part exactly (section on tile assembly).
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
def Admissible (n k t v:ℕ):Prop :=
 ∀j:ℕ,j<t→L k t j∣v*(n-j).choose (t-j)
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
end
end Designs.Sampling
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
theorem Host.valid (host:Host A t X F) (rows:∀e:Face n t,e∈G↔e.val∈X)
 (hv:good A t X F V) (T:Face n k) (sub:T.val⊆V):T∈Balance.legal G F := by
 refine mem_filter.mpr ⟨mem_univ _,host.legal hv T sub,?_⟩
 exact fun e h=>(rows e).mpr ((hv e.val (h.trans sub)).1 e.property.le)
end
end Designs.Balance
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
theorem cover_mem:e∈covered t X↔∃T∈X,e.val⊆T.val := by
 rw [covered,mem_filter,and_iff_right (mem_univ _),degree,card_pos]
 exact ⟨fun ⟨T,h⟩=>⟨T,(mem_filter.mp h).1,(mem_filter.mp h).2⟩,
  fun ⟨T,h,u⟩=>⟨T,mem_filter.mpr ⟨h,u⟩⟩⟩
theorem cover_le {Y:Family n k} (h:X⊆Y):covered t X⊆covered t Y := by
 intro f hf
 obtain ⟨T,hT,hf⟩ := cover_mem.mp hf
 exact cover_mem.mpr ⟨T,h hT,hf⟩
end
end Designs.Thin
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
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section
variable {n k t m:ℕ} {G:Family n t} {F:Family n k} {w:Face n k→ℝ}
open Real
variable {A L R κ M r:ℕ} {V W:Family n t} {Q:Family n k} {v:Face n t}
theorem weaken {D D':ℕ} (le:D'≤D) (host:Dense D G):Dense D' G := by
 obtain ⟨X,zero,down,rows,ext⟩ := host
 exact ⟨X,zero,down,rows,fun U hu h=>(Nat.mul_le_mul_right _ le).trans (ext U hu h)⟩
end
end Designs.Repair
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
end
end Designs.Coin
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
end
end Designs.Round
end
end
section
section
namespace Designs.Lopsided
open Finset Real
open scoped Classical
noncomputable section
variable {α ι:Type} [dα:DecidableEq α] {A:Finset α} {I S T:Finset ι}
 {P:ι→Finset α→Prop} {p:ℝ} {f g:Finset α→Prop}
variable {V H:Finset α} {z:ℝ}
theorem average (p:ℝ) (sub:V⊆A):
 Coin.mean A p (fun D=>((V∩D).card:ℝ))=V.card*p := by
 let f (i:α) (D:Finset α):ℝ := if i∈D then 1 else 0
 have eq (D:Finset α):((V∩D).card:ℝ)=∑i∈V,f i D := by
  simp [f]
 simp_rw [eq]
 rw [Coin.expectation_sum]
 have one (i:α) (m:i∈V):Coin.mean A p (f i)=p :=
  (Coin.indicator A p (fun D=>i∈D)).trans (Round.present p (sub m))
 rw [sum_congr rfl one,sum_const,nsmul_eq_mul]
theorem one_change {β:Type} (V:Finset β):Coin.LocalChange V 1 (fun D=>((V∩D).card:ℝ)) := by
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
theorem half_mean (hp:0≤p) (hp':p≤1) (sub:V⊆A)
 (h:2*z≤V.card*p):
 pr A p (fun D=>((V∩D).card:ℝ)<z)≤exp (-(V.card*p)/16) := by
 have one:Coin.LocalChange V 1 (fun D=>((V∩D).card:ℝ)) := by
  rw [show dα=
   (fun a b=>Classical.propDecidable (a=b)) from Subsingleton.elim _ _]
  exact one_change V
 have b := Coin.one_side hp hp' sub one (a := -(1/4:ℝ)) (by norm_num) (V.card*p/8)
 rw [average p sub] at b
 refine (pr_mono hp hp' ?_).trans (b.trans_eq ?_)
 ·intro D _ m
  linarith
 congr 1
 norm_num
 ring
end
end Designs.Lopsided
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
theorem bit_mono {p q:Prop} (h:p→q):bit p≤bit q := by
 by_cases hp:p
 ·rw [bit_yes hp,bit_yes (h hp)]
 rw [bit_no hp];exact bit_pos _
def chance (P:α→Prop) := 𝔼 x,bit (P x)
theorem chance_card (P:α→Prop) [DecidablePred P]:
 chance P=((univ.filter P).card:ℝ)/Fintype.card α := by
 rw [chance,Fintype.expect_eq_sum_div_card,card_filter,Nat.cast_sum]
 congr 1
 apply sum_congr rfl
 intro i _
 by_cases h:P i<;>simp [h]
theorem chance_le [Nonempty α] (P:α→Prop):chance P≤1 :=
 expect_le univ_nonempty (fun _ _=>by unfold bit;split<;>simp)
theorem bit_exists {s:Finset β} {P:β→Prop} {q:Prop} (h:q→∃j∈s,P j):
 bit q≤∑j∈s,bit (P j) := by
 by_cases b:q
 ·obtain ⟨j,hj,v⟩ := h b
  exact (bit_mono (fun _=>v)).trans (single_le_sum (fun _ _=>bit_pos _) hj)
 rw [bit_no b]
 exact sum_nonneg fun _ _=>bit_pos _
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
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section
variable {n k t q H M r D w l κ m:ℕ} {p:Fin l→Family n k}
theorem make_slots (ht:t≤k) (hq:0<q) {S:Family n k} (bd:delta t S≤q):
 ∃c:Color n k q,Separate ht S c := by
 let rows (e:Face n t) := S.filter fun T=>e.val⊆T.val
 have le (e):Fintype.card ↥(rows e)≤q := by
  rw [Fintype.card_coe]
  exact (degree_le_delta S e).trans bd
 let g (e) (u: ↥(rows e)) := Fin.castLE (le e) (Fintype.equivFin _ u)
 let c:Color n k q := fun U=>
  if h:U∈S then g (root ht U) ⟨U,mem_filter.mpr ⟨h,incident ht U⟩⟩ else ⟨0,hq⟩
 have eq (e) (U:Face n k) (h:U∈S) (r:root ht U=e):
  c U=g e ⟨U,mem_filter.mpr ⟨h,r▸incident ht U⟩⟩ := by
  subst e;simp only [c,dif_pos h]
 refine ⟨c,fun U hu V hv h s=>?_⟩
 rw [eq _ _ hu h,eq _ _ hv rfl] at s
 exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.castLE_injective _ s))
theorem multiple_rank (ht:t≤k) {S:Family n k} {c:Color n k q}
 (sep:Separate ht S c):S.card≤q*n^t := by
 calc
  _≤((univ:Finset (Fin q)) ×ˢ (univ:Family n t)).card := by
   apply card_le_card_of_injOn (fun T=>(c T,root ht T))
    (fun _ _=>mem_product.mpr ⟨mem_univ _,mem_univ _⟩)
   exact fun X hx Y hy e=>sep X hx Y hy (congrArg Prod.snd e) (congrArg Prod.fst e)
  _≤_ := by
   rw [card_product,card_univ,card_univ,Fintype.card_fin,face_count]
   exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
theorem multiple_loss (ht:t≤k) (pos:0<n) (tp:1≤t) (hq:1≤q)
 (hd:0<D) (hw:w=width H M D) (hp:WideTests t H p)
 (hH:1≤H) (loads:∀i,delta t (p i)≤q):
 penalty n M (q*n^t) D*(∑x:Lists n k t (q*w),
  (univ.filter fun i=>failsWide p (q*n^t/D) i x).card)
  ≤Fintype.card (Lists n k t (q*w))*l := by
 choose c sep using fun i=>make_slots ht hq (loads i)
 let E:Fin q×Fin w ≃ Fin (q*w) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin])
 let slot := fun i (a:Color n k w) T=>E (c i T,a T)
 refine wide_loss_slots ht pos (Nat.mul_pos hq (Nat.pow_pos pos))
  ((Nat.le_self_pow (by omega:t≠0) n).trans (Nat.le_mul_of_pos_left _ hq))
  hd hw hp hH slot ?_ ?_ (fun i=>multiple_rank ht (sep i))
 ·intro i a U hu V hv h eq
  exact sep i U hu V hv h (congrArg Prod.fst (E.injective eq))
 intro i j a b U hu
 obtain ⟨h,eq⟩ := mem_filter.mp hu
 exact mem_filter.mpr ⟨h,congrArg Prod.snd (E.injective eq)⟩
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
variable {n k t q H M r D w l κ m:ℕ} {p:Fin l→Family n k}
theorem prefix_estimate (P:Family n k→Prop) (mono:∀{X Y},X⊆Y→P X→P Y)
 (bound:n^M*(univ.filter fun x:Lists n k t w=>¬P (seen x)).card≤
   Fintype.card (Lists n k t w)) (big:2^(κ*w)<n):
 Residual.Reliable t κ M P := by
 intro m size
 have wm:w≤ m := le_of_not_gt fun a=>big.not_ge
  (size.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ a.le)))
 obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le wm
 let e := appendLists n k t w s
 have le:(univ.filter fun x:Lists n k t (w+s)=>¬P (seen x)).card≤
  ((univ.filter fun x:Lists n k t w=>¬P (seen x)) ×ˢ
    (univ:Finset (Lists n k t s))).card := by
  apply card_le_card_of_injOn e.symm _ e.symm.injective.injOn
  intro x hx
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun hp=>(mem_filter.mp hx).2 ?_⟩,
   mem_univ _⟩
  apply mono _ hp
  have h := seen_append (e.symm x).1 (e.symm x).2
  rw [Prod.mk.eta,show appendLists n k t w s=e from rfl,e.apply_symm_apply] at h
  exact subset_union_left.trans h
 rw [card_product,card_univ] at le
 apply (Nat.mul_le_mul_left _ le).trans
 rw [←Nat.mul_assoc,←Fintype.card_congr e,Fintype.card_prod]
 exact Nat.mul_le_mul_right _ bound
theorem approximate_draw (ht:t≤k) (tp:1≤t) (hq:1≤q)
 (hd:1≤D) (hp:WideTests t H p) (hH:1≤H) (hl:1≤l)
 (loads:∀i,delta t (p i)≤q)
 (big:2^(κ*(q*width H M (q*D)))<n):
 Residual.Reliable t κ M (fun G=>∃i,(p i \ G).card≤n^t/D) := by
 let w := width H M (q*D)
 have pos:0<n := Nat.zero_lt_of_lt big
 have b := multiple_loss ht pos tp hq (Nat.mul_pos hq hd) (rfl:w=width H M (q*D))
  hp hH loads
 rw [Nat.mul_div_mul_left _ _ hq] at b
 let P := fun G:Family n k=>∃i,(p i \ G).card≤n^t/D
 let bad := @Finset.filter (Lists n k t (q*w)) (fun x=>¬P (seen x))
  (fun _=>@instDecidableNot _ (Classical.propDecidable _)) univ
 let c (x:Lists n k t (q*w)) := (univ.filter fun i=>failsWide p (n^t/D) i x).card
 have all (x) (hx:x∈bad):l≤c x := by
  have h:∀i,failsWide p (n^t/D) i x := by
   rintro i ⟨U,_,size,j,sub⟩
   have fail:¬P (seen x) := by simpa only [bad,mem_filter,mem_univ,true_and] using hx
   exact fail ⟨j,(card_le_card (show p j \ seen x⊆U from
    fun _ hm=>(mem_union.mp (sub (mem_sdiff.mp hm).1)).resolve_left
     (mem_sdiff.mp hm).2)).trans size⟩
  simp [c,h]
 have le := (sum_le_sum all).trans (sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _)
 rw [sum_const,Nat.nsmul_eq_mul] at le
 have pp:n^M≤penalty n M (q*n^t) (q*D) :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide)
   (Nat.mul_pos hq (Nat.pow_pos pos))) (Nat.mul_pos hq hd))
 apply prefix_estimate P _ _ big
 ·intro X Y sub
  rintro ⟨i,h⟩
  exact ⟨i,(card_le_card (sdiff_subset_sdiff (Subset.refl _) sub)).trans h⟩
 apply Nat.le_of_mul_le_mul_right _ hl
 rw [Nat.mul_assoc]
 exact (Nat.mul_le_mul pp le).trans b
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
variable {n k t q H M r D w l κ m:ℕ} {p:Fin l→Family n k}
def SpreadSupply (t q H:ℕ) (P:Family n k→Prop):Prop :=
 ∃(ι:Type) (_:Fintype ι) (Q:ι→Family n k) (π:ι→ℝ),
  (∀i,0≤π i)∧(∑i,π i=1)∧
  (∀i,0<π i→delta t (Q i)≤q∧P (Q i))∧
  ∀T:Family n k,T.Nonempty→
   4*(((n^d k t)^T.card:ℕ):ℝ)*(∑i with T⊆Q i,π i)≤((H^T.card:ℕ):ℝ)
theorem approximate (ht:t≤k) (tp:1≤t) (hq:1≤q)
 (hd:1≤D) (hH:1≤H) (big:2^(κ*(q*width H M (q*D)))<n)
 {P:Family n k→Prop} (law:SpreadSupply t q H P):
 Residual.Reliable t κ M (fun X=>∃R,P R∧(R \ X).card≤n^t/D) := by
 obtain ⟨ι,inst,Q,π,pos,total,ok,wide⟩ := law
 obtain ⟨A,hA,c,upper,size⟩ := quantize π pos
 obtain ⟨p,mem,cnt⟩ := repeat_on Q c univ
 have len := size univ (by rw [total];norm_num)
 have valid (j):delta t (p j)≤q∧P (p j) := by
  obtain ⟨i,_,good,eq⟩ := mem j
  rw [eq]
  apply ok
  refine (pos i).lt_of_ne fun ne=>?_
  have z := upper i
  rw [←ne,mul_zero] at z
  exact (Nat.cast_pos.mpr good:(0:ℝ)<c i).not_ge z
 have test:WideTests t H p := by
  intro T
  rcases eq_empty_or_nonempty T with rfl | ne
  ·simp
  exact (Nat.mul_le_mul_left _ (cnt T)).trans
   (quantized_test π c _ upper len (wide T ne))
 refine (approximate_draw ht tp hq hd test hH (hA.trans len)
  (fun j=>(valid j).1) big).mono ?_
 rintro X ⟨i,m⟩
 exact ⟨_,(valid i).2,m⟩
theorem realise_on {ι:Type} [Fintype ι] {Q:ι→Family n k} {π:ι→ℝ}
 (ht:t≤k) (tp:1≤t) (mp:1≤M) (hp:1≤H) (hd:2≤D)
 (big:2^(κ*(2*width H (M*2) D))<n)
 (law:TestLaw t (cost κ t M) H D Q π)
 (S:Finset ι) (half:1≤2*∑i∈S,π i):
 Residual.Reliable t κ M (fun X=>∃i∈S,0<π i∧Q i⊆X) := by
 obtain ⟨l,hl,p,valid,pack,wide,small⟩ := law.positions S half
 refine (two_scales ht tp mp hp hd big hl pack wide small).mono ?_
 rintro X ⟨j,h⟩
 obtain ⟨i,hi,pos,eq⟩ := valid j
 exact ⟨i,hi,pos,eq▸h⟩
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
variable {n k t q H M r D w l κ m:ℕ} {p:Fin l→Family n k}
variable {ι:Type} [Fintype ι] {π:ι→ℝ}
theorem half_mass {α:Type} [Fintype α] (a:ℕ)
 (pos:∀i,0≤π i) (total:∑i,π i=1)
 (P:ι→α→Prop)
 (rate:∀i,0<π i→2*a*(univ.filter fun x=>¬P i x).card≤Fintype.card α):
 a*(univ.filter fun x=>¬1≤2*∑i with P i x,π i).card≤Fintype.card α := by
 let bad := univ.filter fun x=>¬1≤2*∑i with P i x,π i
 let r (x:α) := ∑i with ¬P i x,π i
 have low (x) (hx:x∈bad):(1:ℝ)≤2*r x := by
  have h := (mem_filter.mp hx).2
  have eq := (sum_filter_add_sum_filter_not (s := univ) (fun i=>P i x) π).trans total
  unfold r
  linarith
 have l := (sum_le_sum low).trans (sum_le_univ_sum_of_nonneg fun x=>
  mul_nonneg (by norm_num) (sum_nonneg fun i _=>pos i))
 rw [sum_const,nsmul_eq_mul,mul_one,←mul_sum] at l
 have hi (i) (_:i∈univ):
  (2*(a:ℝ))*(∑x,if ¬P i x then π i else 0)≤(Fintype.card α:ℝ)*π i := by
  rcases (pos i).eq_or_lt with z | h
  ·simp [←z]
  rw [←sum_filter,sum_const,nsmul_eq_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h.le
  exact_mod_cast rate i h
 have u := sum_le_sum hi
 rw [←mul_sum,←mul_sum,total,mul_one,sum_comm] at u
 have e:(∑x,r x)=∑x,∑i,if ¬P i x then π i else 0 := by
  simp only [r,sum_filter]
 rw [←e] at u
 apply (Nat.cast_le (α := ℝ)).mp
 rw [Nat.cast_mul]
 apply (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg a)).trans
 rwa [←mul_assoc,mul_comm _ (2:ℝ)]
theorem reliable_half (hn:2≤n) (pos:∀i,0≤π i) (total:∑i,π i=1)
 {P:ι→Family n k→Prop}
 (rate:∀i,0<π i→Residual.Reliable t κ (M+1) (P i)):
 Residual.Reliable t κ M (fun X=>1≤2*∑i with P i X,π i) := by
 intro m size
 have b := half_mass (n^M) pos total (fun i (x:Lists n k t m)=>P i (seen x))
  (fun i h=>(Nat.mul_le_mul_right _ (show 2*n^M≤n^(M+1) by
    rw [pow_succ'];exact Nat.mul_le_mul_right _ hn)).trans (rate i h m size))
 exact b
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
variable {n k t q H M r D w l κ m:ℕ} {p:Fin l→Family n k}
variable {ι:Type} [Fintype ι] {π:ι→ℝ} {Can:ι→Family n k→Prop}
 {P:Family n k→Prop}
def Affordable (t J:ℕ) (π:ι→ℝ) (Can:ι→Family n k→Prop) :=
 ∀T:Family n k,T.Nonempty→
  4*(((J*n^d k t)^T.card:ℕ):ℝ)*(∑i with Can i T,π i)≤1
def PaidBy (t:ℕ) (Can:ι→Family n k→Prop) (P:Family n k→Prop)
    (i:ι) (X:Family n k) :=
 ∃Q,IsPacking t Q∧(∀T⊆Q,T.Nonempty→Can i T)∧P (X∪Q)
theorem price {Q:ι→Family n k}
 (pos:∀i,0≤π i) (total:∑i,π i=1)
 (pack:∀i,IsPacking t (Q i))
 (test:∀i,∀T⊆Q i,T.Nonempty→Can i T)
 (bd:Affordable t (cost κ t M) π Can):
 TestLaw t (cost κ t M) 1 2 Q π := by
 have b (T:Family n k) (h:T.Nonempty):
  4*(((cost κ t M*n^d k t)^T.card:ℕ):ℝ)*(∑i with T⊆Q i,π i)≤1 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (bd T h)
  exact sum_le_sum_of_subset_of_nonneg
   (fun i hi=>mem_filter.mpr ⟨mem_univ _,test i _ (mem_filter.mp hi).2 h⟩)
   (fun i _ _=>pos i)
 refine ⟨pos,total,fun i _=>pack i,?_,fun T h _=>b T h⟩
 intro T h
 rw [one_pow,Nat.cast_one]
 refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _=>pos i)) (b T h)
 exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.pow_le_pow_left
  (Nat.le_mul_of_pos_left _ (cost_pos κ t M)) _)) (by norm_num)
theorem pay (ht:t≤k) (tp:1≤t) (mp:1≤M)
 (big:2^(κ*(2*width 1 (M*2) 2))<n)
 (pos:∀i,0≤π i) (total:∑i,π i=1)
 (bd:Affordable t (cost κ t M) π Can)
 (mono:∀{X Y},X⊆Y→P X→P Y) {X:Family n k}
 (half:1≤2*∑i with PaidBy t Can P i X,π i):
 Residual.Reliable t κ M (fun Y=>P (X∪Y)) := by
 have chooseQ (i:ι):∃Q:Family n k,IsPacking t Q∧
  (∀T⊆Q,T.Nonempty→Can i T)∧(PaidBy t Can P i X→P (X∪Q)) := by
  by_cases h:PaidBy t Can P i X
  ·obtain ⟨Q,a,b,c⟩ := h
   exact ⟨Q,a,b,fun _=>c⟩
  refine ⟨∅,?_,?_,fun a=>False.elim (h a)⟩
  ·apply Finset.sup_le
   intros
   simp [degree]
  exact fun T sub ne=>False.elim (ne.ne_empty (subset_empty.mp sub))
 choose Q pack test done using chooseQ
 have law := price pos total pack test bd
 refine (realise_on ht tp mp le_rfl le_rfl big law _ half).mono ?_
 rintro Y ⟨i,h,_,sub⟩
 exact mono (union_subset_union (Subset.refl _) sub) (done i (mem_filter.mp h).2)
theorem two_samples (ht:t≤k) (tp:1≤t) (mp:1≤M)
 (hn:2^κ<n) (big:2^(3*κ*(2*width 1 (M*2*2) 2))<n)
 (pos:∀i,0≤π i) (total:∑i,π i=1)
 (bd:Affordable t (cost (3*κ) t (M*2)) π Can)
 (mono:∀{X Y},X⊆Y→P X→P Y)
 (one:∀i,0<π i→Residual.Reliable t (3*κ) (M*2+1) (PaidBy t Can P i)):
 Residual.Reliable t κ M P := by
 have a := reliable_half (by have := Nat.two_pow_pos κ;omega:2≤n) pos total one
 exact Residual.bind hn a (fun _ h=>pay ht tp (by omega) big pos total bd mono h) mono mp
end
end Designs.Sampling
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
abbrev Tape (n m w:ℕ) := Fin m×Fin w→Fin n
theorem letters {α β:Type} [Fintype α] [Fintype β] [DecidableEq α] (g:β→α)
 (inj:Function.Injective g) (f:β→Fin n):
 n^Fintype.card β*(univ.filter fun z:α→Fin n=>∀j,z (g j)=f j).card≤
   Fintype.card (α→Fin n) := by
 let A := univ.filter fun z:α→Fin n=>∀j,z (g j)=f j
 let edit (x:(β→Fin n)×(α→Fin n)) (i:α) :=
  if h:∃j,g j=i then x.1 h.choose else x.2 i
 have at_g (x) (j):edit x (g j)=x.1 j := by
  have h:∃y,g y=g j := ⟨j,rfl⟩
  simp only [edit,dif_pos h,inj h.choose_spec]
 have cnt:((univ:Finset (β→Fin n)) ×ˢ A).card≤(univ:Finset (α→Fin n)).card := by
  apply card_le_card_of_injOn edit (fun _ _=>mem_univ _)
  intro x hx y hy eq
  apply Prod.ext
  ·funext j;rw [←at_g,eq,at_g]
  funext i
  by_cases h:∃j,g j=i
  ·obtain ⟨j,rfl⟩ := h
   exact ((mem_filter.mp (mem_product.mp hx).2).2 j).trans
    ((mem_filter.mp (mem_product.mp hy).2).2 j).symm
  simpa only [edit,dif_neg h] using congrFun eq i
 rw [card_product,card_univ,card_univ,Fintype.card_fun,Fintype.card_fin] at cnt
 exact cnt
def order (B:Face n k):Fin k ≃ ↥B.val :=
 (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,B.property])).symm
abbrev Guess (T:Family n k) (m w:ℕ) := ↥T→Fin m×(Fin k→Fin w)
def address (a:Guess T m w) (x: ↥T×Fin k):Fin m×Fin w :=
 ((a x.1).1,(a x.1).2 x.2)
def entry (T:Family n k) (x: ↥T×Fin k) := (order x.1.val x.2).val
def Can (z:Tape n m w) (T:Family n k) :=
 ∃f: ↥T→Fin m,Function.Injective f∧
  ∀B: ↥T,∀u∈B.val.val,∃j,z (f B,j)=u
theorem guess {z:Tape n m w} (h:Can z T):∃a:Guess T m w,
 Function.Injective (address a)∧∀x,z (address a x)=entry T x := by
 obtain ⟨f,inj,p⟩ := h
 choose j hit using fun (B: ↥T) (u:Fin k)=>
  p B _ (order B.val u).property
 refine ⟨fun B=>(f B,j B),?_,fun x=>hit x.1 x.2⟩
 rintro ⟨B,u⟩ ⟨C,v⟩ eq
 have e:f B=f C := congrArg Prod.fst eq
 obtain rfl := inj e
 have b:j B u=j B v := congrArg Prod.snd eq
 have r := hit B u
 rw [b,hit] at r
 exact Prod.ext rfl ((order B.val).injective (Subtype.ext r.symm))
theorem test_count (T:Family n k):
 (n^k)^T.card*(univ.filter fun z:Tape n m w=>Can z T).card≤
   (m*w^k)^T.card*Fintype.card (Tape n m w) := by
 let U (a:Guess T m w) := univ.filter fun z:Tape n m w=>
  Function.Injective (address a)∧∀x,z (address a x)=entry T x
 have cover:(univ.filter fun z:Tape n m w=>Can z T)⊆univ.biUnion U := by
  intro z hz
  obtain ⟨a,e⟩ := guess (mem_filter.mp hz).2
  exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,e⟩⟩
 have each (a:Guess T m w) (_:a∈univ):
  (n^k)^T.card*(U a).card≤Fintype.card (Tape n m w) := by
  by_cases h:Function.Injective (address a)
  ·have b := letters (address a) h (entry T)
   rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.mul_comm T.card k,pow_mul] at b
   refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) b
   exact fun z hz=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.2⟩
  simp [U,h]
 apply (Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)).trans
 rw [mul_sum]
 apply (sum_le_sum each).trans
 simp only [sum_const,card_univ,Nat.nsmul_eq_mul,Guess,Fintype.card_fun,
  Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
 exact le_rfl
end
end Designs.Trials
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
theorem price_count (ht:t≤k) (hn:1≤n) (small:8*J*m*w^k≤n^t)
 {S:Finset (Tape n m w)} (large:Fintype.card (Tape n m w)≤2*S.card)
 (ne:T.Nonempty):
 4*(J*n^d k t)^T.card*(univ.filter fun z:S=>Can z.val T).card≤S.card := by
 have cnt:(univ.filter fun z:S=>Can z.val T).card≤
  (univ.filter fun z:Tape n m w=>Can z T).card :=
  card_le_card_of_injOn Subtype.val
   (fun z hz=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)
   Subtype.val_injective.injOn
 have a:8*(J*n^d k t)^T.card*(m*w^k)^T.card≤(n^k)^T.card := by
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
   (Nat.le_self_pow (card_pos.mpr ne).ne' 8))).trans
  rw [←mul_pow,←mul_pow]
  apply Nat.pow_le_pow_left
  calc
   _=(8*J*m*w^k)*n^d k t := by ring
   _≤n^t*n^d k t := Nat.mul_le_mul_right _ small
   _=n^k := by rw [←pow_add,show t+d k t=k by unfold d;omega]
 have v := (Nat.mul_le_mul_left _ cnt).trans (test_count T)
 have b := v.trans (Nat.mul_le_mul_left _ large)
 refine Nat.le_of_mul_le_mul_left ?_ (show 0<2*(n^k)^T.card from
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos hn)))
 apply le_trans _ (Nat.mul_le_mul_right S.card (Nat.mul_le_mul_left 2 a))
 exact (le_of_eq (by ring:2*(n^k)^T.card*(4*(J*n^d k t)^T.card*
  (univ.filter fun z:S=>Can z.val T).card)=
  (8*(J*n^d k t)^T.card)*((n^k)^T.card*
  (univ.filter fun z:S=>Can z.val T).card))).trans
  ((Nat.mul_le_mul_left _ b).trans_eq (by ring))
theorem affordable (ht:t≤k) (hn:1≤n) (small:8*J*m*w^k≤n^t)
 {S:Finset (Tape n m w)} (large:Fintype.card (Tape n m w)≤2*S.card):
 ∃π:S→ℝ,(∀i,0≤π i)∧(∑i,π i=1)∧
  Affordable (k := k) t J π (fun z=>Can z.val) := by
 have h:0<Fintype.card (Tape n m w) := by
  rw [Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_pos hn
 have pos:(0:ℝ)<S.card := Nat.cast_pos.mpr (by omega)
 refine ⟨fun _=>(S.card:ℝ)⁻¹,fun _=>(inv_pos.mpr pos).le,?_,?_⟩
 ·rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,mul_inv_cancel₀ pos.ne']
 intro T ne
 rw [sum_const,nsmul_eq_mul,←mul_assoc,←div_eq_mul_inv,div_le_iff₀ pos,one_mul]
 exact_mod_cast price_count ht hn small large ne
theorem obtain_support {κ M:ℕ} {P:Family n k→Prop}
 (ht:t≤k) (tp:1≤t) (mp:1≤M)
 (hn:2^κ<n) (big:2^(3*κ*(2*width 1 (M*2*2) 2))<n)
 (small:8*cost (3*κ) t (M*2)*m*w^k≤n^t)
 {S:Finset (Tape n m w)} (large:Fintype.card (Tape n m w)≤2*S.card)
 (mono:∀{X Y},X⊆Y→P X→P Y)
 (one:∀z∈S,Residual.Reliable t (3*κ) (M*2+1) (PaidBy t Can P z)):
 Residual.Reliable t κ M P := by
 obtain ⟨π,pos,total,bd⟩ := affordable ht (Nat.zero_lt_of_lt hn) small large
 exact two_samples ht tp mp hn big pos total bd mono (fun z _=>one _ z.property)
end
end Designs.Trials
end
end
section
section
namespace Designs.Words
open Finset
open scoped Classical
noncomputable section
variable {α:Type} [Fintype α] {E T:Finset (α×α)} {U:Finset α}
def Touch (e:α×α) (B:Finset α):Prop := e.1∈B∨e.2∈B
def Connected (E:Finset (α×α)) :=
 ∀U:Finset α,U.Nonempty→U≠univ→
  ∃e∈E,(e.1∈U∧e.2∉U)∨(e.2∈U∧e.1∉U)
structure Tree (E T:Finset (α×α)) (U:Finset α):Prop where
 sub:T⊆E
 endpoints:∀e∈T,e.1∈U∧e.2∈U
 size:T.card+1=U.card
 hits:∀B,(U∩B).card≤(T.filter fun e=>Touch e B).card+if U⊆B then 1 else 0
omit [Fintype α] in
theorem Tree.grow (h:Tree E T U) {x:α} (out:x∉U)
 {e:α×α} (he:e∈E)
 (edge:(e.1∈U∧e.2=x)∨(e.2∈U∧e.1=x)):
 Tree E (insert e T) (insert x U) := by
 have fresh:e∉T := by
  intro g
  obtain ⟨a,b⟩ := h.endpoints _ g
  rcases edge with ⟨_,rfl⟩ | ⟨_,rfl⟩<;>contradiction
 refine ⟨insert_subset he h.sub,?_,?_,?_⟩
 ·intro f hf
  rcases mem_insert.mp hf with rfl | a
  ·rcases edge with ⟨s,rfl⟩ | ⟨s,rfl⟩<;>simp [s]
  obtain ⟨a,b⟩ := h.endpoints _ a
  exact ⟨mem_insert_of_mem a,mem_insert_of_mem b⟩
 ·rw [card_insert_of_notMem fresh,card_insert_of_notMem out,h.size]
 intro B
 have old := h.hits B
 have score:((insert e T).filter fun f=>Touch f B).card=
  (T.filter fun f=>Touch f B).card+if Touch e B then 1 else 0 := by
  rw [filter_insert]
  split
  ·rw [card_insert_of_notMem (fun a=>fresh (mem_filter.mp a).1)]
  simp
 simp only [score,insert_subset_iff]
 by_cases hx:x∈B
 ·have yes:Touch e B := by rcases edge with ⟨_,rfl⟩ | ⟨_,rfl⟩<;>simp [Touch,hx]
  have eq:insert x U∩B=insert x (U∩B) := by ext;simp [hx]
  rw [eq,card_insert_of_notMem (fun a=>out (mem_inter.mp a).1),
   if_pos yes]
  simp only [hx,true_and]
  omega
 have eq:insert x U∩B=U∩B := by ext;simp;grind
 rw [eq,if_neg (show ¬(x∈B∧U⊆B) from fun a=>hx a.1)]
 by_cases b:U⊆B
 ·have yes:Touch e B := by
   rcases edge with ⟨u,_⟩ | ⟨u,_⟩
   ·exact Or.inl (b u)
   exact Or.inr (b u)
  rw [if_pos yes]
  rw [if_pos b] at old
  omega
 rw [if_neg b] at old
 omega
theorem spanning [Nonempty α] (conn:Connected E):∃T,Tree E T univ := by
 have grow (m:ℕ) (U:Finset α) (ne:U.Nonempty)
  (le:Fintype.card α≤U.card+m) (T) (h:Tree E T U):∃Z,Tree E Z univ := by
  induction m generalizing U T with
  | zero=>
    have eq:U=univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using le)
    exact ⟨_,eq▸h⟩
  | succ m ih=>
    by_cases a:U=univ
    ·exact ⟨_,a▸h⟩
    obtain ⟨e,he,edge⟩ := conn U ne a
    rcases edge with ⟨u,v⟩ | ⟨u,v⟩
    ·exact ih _ (insert_nonempty _ _) (by rw [card_insert_of_notMem v];omega) _
      (h.grow v he (Or.inl ⟨u,rfl⟩))
    exact ih _ (insert_nonempty _ _) (by rw [card_insert_of_notMem v];omega) _
     (h.grow v he (Or.inr ⟨u,rfl⟩))
 let a := Classical.arbitrary α
 apply grow (Fintype.card α) {a} (singleton_nonempty _) (Nat.le_add_left _ _) ∅
 refine ⟨empty_subset _,by simp,by simp,?_⟩
 intro B
 by_cases h:a∈B<;>simp [h]
theorem meets (conn:Connected E) (p:2≤Fintype.card α) (x:α):
 ∃e∈E,e.1=x∨e.2=x := by
 have ne:({x}:Finset α)≠univ := by
  intro h
  have a := congrArg card h
  rw [card_univ,card_singleton] at a
  omega
 obtain ⟨e,h,a⟩ := conn {x} (singleton_nonempty _) ne
 exact ⟨e,h,a.imp (fun b=>mem_singleton.mp b.1) (fun b=>mem_singleton.mp b.1)⟩
end
end Designs.Words
end
end
section
section
namespace Designs.Words
open Finset
open scoped Classical
noncomputable section
variable {α ι:Type} {E T:Finset (α×α)} {U S:Finset ι}
 {L:Finset (ι→α)} {i:ι} {e:α×α} {z:α}
def Cert (E:Finset (α×α)) (U:Finset ι) (L:Finset (ι→α)) (S:Finset ι) :=
 ∃edges:ι→α×α,(∀i∈U,i∉S→edges i∈E)∧
  ∀a:ι→α,∃w∈L,∀i∈U,
   if i∈S then w i=a i else w i=(edges i).1∨w i=(edges i).2
theorem down [Fintype α] (conn:Connected E) (p:2≤Fintype.card α)
 {V:Finset ι} (sub:V⊆S) (c:Cert E U L S):Cert E U L V := by
 obtain ⟨f,edges,ext⟩ := c
 have pos:0<Fintype.card α := by omega
 obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
 obtain ⟨e,he,a⟩ := meets conn p x
 refine ⟨fun i=>if i∈S then e else f i,?_,?_⟩
 ·intro i hi _
  dsimp only
  split
  ·exact he
  exact edges i hi (by assumption)
 intro b
 obtain ⟨w,hw,h⟩ := ext (fun i=>if i∈V then b i else x)
 refine ⟨w,hw,?_⟩
 intro i hi
 have h' := h i hi
 by_cases v:i∈V
 ·simpa only [if_pos (sub v),if_pos v] using h'
 by_cases s:i∈S
 ·simp only [if_pos s,if_neg v] at h' ⊢
  rw [h']
  exact a.imp Eq.symm Eq.symm
 simpa only [if_neg s,if_neg v] using h'
def Fixed (U:Finset ι) (z:α) (L:Finset (ι→α)) :=
 ∀w∈L,∀j∉U,w j=z
def alphabet (L:Finset (ι→α)) (i:ι) (w:ι→α) [Fintype ι] [Fintype α] :=
 univ.filter fun x=>Function.update w i x∈L
variable [Fintype ι] [Fintype α]
def prefixes (i:ι) (z:α):Finset (ι→α) :=
 univ.filter fun w=>w i=z
def eitherEnd (L:Finset (ι→α)) (i:ι) (z:α) (e:α×α) :=
 (prefixes i z).filter fun w=>Touch e (alphabet L i w)
def allEnds (L:Finset (ι→α)) (i:ι) (z:α) :=
 (prefixes i z).filter fun w=>univ⊆alphabet L i w
theorem section_count (L:Finset (ι→α)) (i:ι) (z:α):
 L.card=∑w∈prefixes i z,(alphabet L i w).card := by
 rw [←card_sigma]
 apply card_bij' (fun w _=>⟨Function.update w i z,w i⟩)
  (fun a _=>Function.update a.1 i a.2)
 ·intro w _
  simp
 ·rintro ⟨w,x⟩ h
  have eq:w i=z := (mem_filter.mp (mem_sigma.mp h).1).2
  simp [←eq]
 ·intro w h
  simp [prefixes,alphabet,h]
 intro a h
 exact (mem_filter.mp (mem_sigma.mp h).2).2
theorem split_last (L:Finset (ι→α)) (i:ι) (z:α) (tree:Tree E T univ):
 L.card≤(∑e∈T,(eitherEnd L i z e).card)+(allEnds L i z).card := by
 rw [section_count L i z]
 have h := sum_le_sum (s := prefixes i z) (fun w _=>tree.hits (alphabet L i w))
 simp only [univ_inter,sum_add_distrib,card_filter] at h
 simp only [eitherEnd,allEnds,card_filter]
 rw [sum_comm (s := T)]
 exact h
theorem shorter (h:Fixed (insert i U) z L) (w:ι→α)
 (hw:w∈prefixes i z) (a:(alphabet L i w).Nonempty):∀j∉U,w j=z := by
 obtain ⟨x,hx⟩ := a
 intro j out
 by_cases eq:j=i
 ·rw [eq]
  exact (mem_filter.mp hw).2
 have a := h _ (mem_filter.mp hx).2 j (by simp [out,eq])
 rwa [Function.update_of_ne eq] at a
theorem lift_either (out:i∉U) (sub:S⊆U) (he:e∈E)
 (c:Cert E U (eitherEnd L i z e) S):Cert E (insert i U) L S := by
 obtain ⟨f,inE,ext⟩ := c
 have no:i∉S := fun h=>out (sub h)
 refine ⟨Function.update f i e,?_,?_⟩
 ·intro j hj n
  rcases mem_insert.mp hj with rfl | h
  ·simpa only [Function.update_self] using he
  rw [Function.update_of_ne (show j≠i from fun a=>out (a▸h))]
  exact inE _ h n
 intro a
 obtain ⟨w,hw,ok⟩ := ext a
 have both:∃x∈alphabet L i w,x=e.1∨x=e.2 := by
  rcases (mem_filter.mp hw).2 with h | h
  ·exact ⟨_,h,Or.inl rfl⟩
  exact ⟨_,h,Or.inr rfl⟩
 obtain ⟨x,hx,edge⟩ := both
 refine ⟨_,(mem_filter.mp hx).2,?_⟩
 intro j hj
 rcases mem_insert.mp hj with rfl | h
 ·simpa only [if_neg no,Function.update_self] using edge
 have ne:j≠i := fun eq=>out (eq▸h)
 simpa only [Function.update_of_ne ne] using ok j h
theorem lift_all (out:i∉U) (c:Cert E U (allEnds L i z) S):
 Cert E (insert i U) L (insert i S) := by
 obtain ⟨f,inE,ext⟩ := c
 refine ⟨f,?_,?_⟩
 ·intro j hj n
  rcases mem_insert.mp hj with rfl | h
  ·exact False.elim (n (mem_insert_self _ _))
  exact inE _ h (fun b=>n (mem_insert_of_mem b))
 intro a
 obtain ⟨w,hw,ok⟩ := ext a
 have use:a i∈alphabet L i w := (mem_filter.mp hw).2 (mem_univ _)
 refine ⟨_,(mem_filter.mp use).2,?_⟩
 intro j hj
 rcases mem_insert.mp hj with rfl | h
 ·simp
 have ne:j≠i := fun eq=>out (eq▸h)
 simpa only [Function.update_of_ne ne,mem_insert,ne,false_or] using ok j h
end
end Designs.Words
end
end
section
section
namespace Designs.Words
open Finset
open scoped Classical
noncomputable section
variable {α ι:Type} [Fintype ι] [Fintype α] {E T:Finset (α×α)} {U:Finset ι}
 {L:Finset (ι→α)} {z:α}
theorem section_weight (tree:Tree E T univ) (p:2≤Fintype.card α)
 (fix:Fixed U z L):
 (L.card:ℝ)≤(Fintype.card α:ℝ)^U.card*
   pr U (1/Fintype.card α) (Cert E U L) := by
 let q := (Fintype.card α:ℝ)
 have p₂:(2:ℝ)≤q := by unfold q;exact_mod_cast p
 have pos:0<q := by linarith
 have a:0≤1/q := by positivity
 have b:1/q≤1 := (div_le_iff₀ pos).mpr (by linarith)
 change (L.card:ℝ)≤q^U.card*pr U (1/q) (Cert E U L)
 induction U using Finset.induction_on generalizing L with
 | empty=>
   have le:L.card≤1 := by
    apply card_le_one.mpr
    intro v hv w hw
    exact funext fun j=>(fix v hv j (notMem_empty _)).trans (fix w hw j (notMem_empty _)).symm
   by_cases ne:L.Nonempty
   ·obtain ⟨w,h⟩ := ne
    have c:Cert E ∅ L ∅ :=
     ⟨fun _=>(z,z),by simp,fun _=>⟨w,h,by simp⟩⟩
    simpa [c] using (show (L.card:ℝ)≤1 by exact_mod_cast le)
   rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
   exact mul_nonneg (pow_nonneg pos.le _) (pr_nonneg a b _ _)
 | @insert i U out ih=>
   let P := Cert E (insert i U) L
   let f := q^U.card*pr U (1/q) P
   let g := q^U.card*pr U (1/q) (fun S=>P (insert i S))
   have left (e) (he:e∈T):((eitherEnd L i z e).card:ℝ)≤f := by
    have fixed:Fixed U z (eitherEnd L i z e) := by
     intro w hw
     obtain ⟨h,c⟩ := mem_filter.mp hw
     apply shorter fix w h
     exact c.elim (fun a=>⟨_,a⟩) (fun a=>⟨_,a⟩)
    apply (ih fixed).trans
    exact mul_le_mul_of_nonneg_left (pr_mono a b
     (fun _ sub c=>lift_either out sub (tree.sub he) c)) (pow_nonneg pos.le _)
   have right:((allEnds L i z).card:ℝ)≤g := by
    have fixed:Fixed U z (allEnds L i z) := by
     intro w hw
     obtain ⟨h,c⟩ := mem_filter.mp hw
     exact shorter fix w h ⟨z,c (mem_univ _)⟩
    apply (ih fixed).trans
    exact mul_le_mul_of_nonneg_left (pr_mono a b (fun _ _ c=>lift_all out c))
     (pow_nonneg pos.le _)
   have cnt := Nat.cast_le (α := ℝ) |>.mpr (split_last L i z tree)
   rw [Nat.cast_add,Nat.cast_sum] at cnt
   apply (cnt.trans (add_le_add (sum_le_sum left) right)).trans_eq
   have size:(T.card:ℝ)+1=q := by
    have h := tree.size
    rw [card_univ] at h
    unfold q
    exact_mod_cast h
   rw [sum_const,nsmul_eq_mul,card_insert_of_notMem out,pow_succ,pr_insert out]
   change (T.card:ℝ)*f+g=q^U.card*q*((1-1/q)*pr U (1/q) P+
    1/q*pr U (1/q) (fun S=>P (insert i S)))
   rw [show (T.card:ℝ)=q-1 by linarith]
   unfold f g
   field_simp
theorem sauer (conn:Connected E) (p:2≤Fintype.card α) (L:Finset (ι→α)):
 (L.card:ℝ)≤(Fintype.card α:ℝ)^Fintype.card ι*
   pr univ (1/Fintype.card α) (Cert E univ L) := by
 have ne:Nonempty α := Fintype.card_pos_iff.mp (by omega)
 obtain ⟨T,tree⟩ := spanning conn
 have h:Fixed univ (Classical.arbitrary α) L := by simp [Fixed]
 simpa only [card_univ] using section_weight tree p h
end
end Designs.Words
end
end
section
section
namespace Designs.Words
open Finset Real Coin
open scoped Classical
noncomputable section
variable {ι α:Type} {P:Finset ι→Prop} {b σ:ℝ} {D S:Finset ι}
theorem deletion_exists (h:P ∅) (D:Finset ι):
 ∃n:ℕ,∃S,P S∧(D \ S).card=n :=
 ⟨_,∅,h,rfl⟩
def distance (h:P ∅) (D:Finset ι) := Nat.find (deletion_exists h D)
theorem attain (h:P ∅) (D:Finset ι):
 ∃S,P S∧(D \ S).card=distance h D :=
 Nat.find_spec (deletion_exists h D)
theorem distance_le (h:P ∅) (D:Finset ι) (s:P S):
 distance h D≤(D \ S).card :=
 Nat.find_min' (deletion_exists h D) ⟨S,s,rfl⟩
theorem changes [Fintype ι] (h:P ∅):LocalChange univ 1 (fun D=>(distance h D:ℝ)) := by
 intro x V
 obtain ⟨U,hu,eq⟩ := attain h V
 obtain ⟨T,ht,a⟩ := attain h (insert x V)
 have left:distance h V≤distance h (insert x V) :=
  (distance_le h V ht).trans ((card_le_card (sdiff_subset_sdiff (subset_insert x V)
    (Subset.refl T))).trans_eq a)
 have sub:insert x V \ U⊆insert x (V \ U) := by
  intro y hy
  obtain ⟨i,n⟩ := mem_sdiff.mp hy
  exact mem_insert.mpr ((mem_insert.mp i).imp_right fun v=>mem_sdiff.mpr ⟨v,n⟩)
 have right := (distance_le h (insert x V) hu).trans ((card_le_card sub).trans (card_insert_le _ _))
 rw [eq] at right
 rw [if_pos (mem_univ x),abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr left)),sub_le_iff_le_add']
 exact_mod_cast right
theorem close_sets [Fintype ι] (h:P ∅) (hb:0≤b) (hb':b≤1)
 (pos:0<σ) (le:σ≤1)
 (lower:exp (-(σ^2*Fintype.card ι))≤pr univ b P):
 pr univ b (fun D=>4*σ*Fintype.card ι≤(distance h D:ℝ))≤
  exp (-(σ^2*Fintype.card ι)) := by
 let f (D:Finset ι) := (distance h D:ℝ)
 let μ := mean univ b f
 let n := (Fintype.card ι:ℝ)
 have up:n*(b*σ^2)≤σ^2*n := by
  rw [mul_comm (σ^2)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hb') (Nat.cast_nonneg _)
 have m:μ≤2*σ*n := by
  have c:pr univ b P≤pr univ b (fun D=>σ*μ≤ -σ*(f D-μ)) := by
   apply pr_mono hb hb'
   intro D _ d
   have z:distance h D=0 := Nat.eq_zero_of_le_zero (by simpa using distance_le h D d)
   simp [f,z]
  have l := one_side hb hb' (Subset.refl _) (changes h)
   (a := -σ) (by simpa [abs_of_pos pos]) (σ*μ)
  rw [card_univ,abs_neg,abs_of_pos pos,mul_one] at l
  have q := exp_le_exp.mp (lower.trans (c.trans l))
  change -(σ^2*n)≤n*(b*σ^2)-σ*μ at q
  apply le_of_mul_le_mul_left _ pos
  linarith
 have l := one_side hb hb' (Subset.refl _) (changes h)
  (a := σ) (by simpa [abs_of_pos pos]) (2*σ^2*n)
 rw [card_univ,abs_of_pos pos,mul_one] at l
 refine (pr_mono hb hb' ?_).trans (l.trans (exp_le_exp.mpr ?_))
 ·intro D _ d
  change 4*σ*n≤f D at d
  change 2*σ^2*n≤σ*(f D-μ)
  linarith [mul_le_mul_of_nonneg_left m pos.le,mul_le_mul_of_nonneg_left d pos.le]
 change n*(b*σ^2)-2*σ^2*n≤ -(σ^2*n)
 linarith
variable [Fintype ι] [Fintype α] {E:Finset (α×α)} {L:Finset (ι→α)}
theorem zero_cert (conn:Connected E) (p:2≤Fintype.card α) (ne:L.Nonempty):
 Cert E univ L ∅ := by
 obtain ⟨w,hw⟩ := ne
 choose e ok hit using (fun i=>meets conn p (w i))
 refine ⟨e,fun i _ _=>ok i,fun _=>⟨w,hw,?_⟩⟩
 intro i _
 rw [if_neg (notMem_empty i)]
 exact (hit i).imp Eq.symm Eq.symm
theorem select (conn:Connected E) (p:2≤Fintype.card α)
 (pos:0<σ) (le:σ≤1)
 (size:(Fintype.card α:ℝ)^Fintype.card ι*exp (-(σ^2*Fintype.card ι))≤L.card)
 (mark:exp (-(σ^2*Fintype.card ι))<pr univ (1/Fintype.card α) P):
 ∃D,P D∧∃S⊆D,Cert E univ L S∧((D \ S).card:ℝ)<4*σ*Fintype.card ι := by
 have a:(2:ℝ)≤Fintype.card α := by exact_mod_cast p
 have b:0<(Fintype.card α:ℝ) := by linarith
 have ne:L.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
  (lt_of_lt_of_le (by positivity) size))
 have h := zero_cert conn p ne
 have hb:0≤1/(Fintype.card α:ℝ) := by positivity
 have hb':1/(Fintype.card α:ℝ)≤1 := (div_le_iff₀ b).mpr (by linarith)
 have c := close_sets h hb hb' pos le (le_of_mul_le_mul_left
  (size.trans (sauer conn p L)) (by positivity))
 by_contra no
 refine mark.not_ge ((pr_mono hb hb' ?_).trans c)
 intro D _ d
 obtain ⟨T,t,eq⟩ := attain h D
 apply le_of_not_gt
 intro a
 have same:D \ (D∩T)=D \ T := by ext;simp
 exact no ⟨D,d,D∩T,inter_subset_left,down conn p inter_subset_right t,by rw [same,eq];exact a⟩
end
end Designs.Words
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
end
end Designs.Repair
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
def Tilewise (k:ℕ) (tiles:Finset (Family n t)) (W:Family n t):Prop :=
 ∀T∈tiles,Divisible k (loadOf (W∩T))
def Universal (tiles:Finset (Family n t)) (A J:Family n t) (F X:Family n k):Prop :=
 ∀W⊆A,Tilewise k tiles W→Fill (loadOf (J∪W)) F X
theorem fill_div (h:Fill (loadOf J) F X):Divisible k (loadOf J) := by
 obtain ⟨D,_,_,eq⟩ := h
 intro j hj U
 simp_rw [←eq]
 rw [flag_count D U hj.le]
 exact Nat.dvd_mul_left _ _
theorem empty_states (support:Universal tiles A J F X):Divisible k (loadOf J) := by
 have h:Tilewise k tiles (∅ :Family n t) := by
  intro T _ j _ U
  simp [loadOf]
 simpa using fill_div (support ∅ (empty_subset _) h)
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
namespace Designs.Words
open Finset Residual Reserve
open scoped Classical
noncomputable section
variable {n k t:ℕ} {G V:Family n t} {F X D R:Family n k}
 {α ι:Type} [Fintype ι] {L:Finset (ι→α)}
 {mask:ι→α→Family n t}
def holes (mask:ι→α→Family n t) (w:ι→α) := univ.biUnion fun i=>mask i (w i)
def Realises (mask:ι→α→Family n t) (G:Family n t) (F D:Family n k)
    (L:Finset (ι→α)) :=
 ∀w∈L,holes mask w⊆G∧Fill (loadOf (G \ holes mask w)) F D
theorem drop_missing (a:V⊆G) (dj:Disjoint R F)
 (eq:∀e,degree R e.val=loadOf (G \ V) e) (X:Family n k):
 V⊆G \ covered t (R \ X)∧
  Fill (loadOf ((G \ covered t (R \ X)) \ V)) F X := by
 have pair (e:Face n t):
  degree (R \ X) e.val+degree (R∩X) e.val=loadOf (G \ V) e := by
  have dis:Disjoint (R \ X) (R∩X) := sdiff_disjoint.mono_right inter_subset_right
  rw [←degree_union dis,sdiff_union_inter,eq]
 constructor
 ·intro e h
  refine mem_sdiff.mpr ⟨a h,fun bad=>?_⟩
  have c := pair e
  simp [loadOf,h] at c
  exact (mem_filter.mp bad).2.ne' c.1
 refine ⟨R∩X,dj.mono_left inter_subset_left,inter_subset_right,?_⟩
 intro e
 have b := pair e
 by_cases p:0<degree (R \ X) e.val
 ·have h:e∈covered t (R \ X) := mem_filter.mpr ⟨mem_univ _,p⟩
  simp [loadOf,h]
  unfold loadOf at b
  split at b<;>omega
 have h:e∉covered t (R \ X) := fun a=>p (mem_filter.mp a).2
 simpa [loadOf,h,Nat.eq_zero_of_not_pos p] using b
theorem freeze (h:Realises mask G F D L) (X:Family n k):
 ∃W⊆L,∃G'⊆G,Realises mask G' F X W∧L.card≤2^(D \ X).card*W.card := by
 have chooseR (w:ι→α):
  ∃R:Family n k,w∈L→Disjoint R F∧R⊆D∧
   ∀e,degree R e.val=loadOf (G \ holes mask w) e := by
  by_cases hw:w∈L
  ·obtain ⟨R,dj,inc,eq⟩ := (h _ hw).2
   exact ⟨R,fun _=>⟨dj,inc,eq⟩⟩
  exact ⟨∅,fun a=>False.elim (hw a)⟩
 choose f use using chooseR
 let key (w:ι→α) := f w \ X
 let W (B:Family n k) := L.filter fun w=>key w=B
 have inRange:∀w∈L,key w∈(D \ X).powerset := by
  intro w hw
  exact mem_powerset.mpr (sdiff_subset_sdiff (use w hw).2.1 (Subset.refl _))
 obtain ⟨B,_,largest⟩ := exists_max_image (D \ X).powerset (fun B=>(W B).card)
  ⟨∅,mem_powerset.mpr (empty_subset _)⟩
 refine ⟨W B,filter_subset _ _,G \ covered t B,sdiff_subset,?_,?_⟩
 ·intro w hw
  obtain ⟨a,eq⟩ := mem_filter.mp hw
  rw [←eq]
  exact drop_missing (h w a).1 (use _ a).1 (use _ a).2.2 X
 rw [card_eq_sum_card_fiberwise inRange]
 apply (sum_le_sum largest).trans_eq
 rw [sum_const,Nat.nsmul_eq_mul,card_powerset]
end
end Designs.Words
end
end
section
section
namespace Designs.Words
open Finset Residual Reserve
open scoped Classical
noncomputable section
structure Layout {n k t:ℕ} {α ι:Type} (E:Finset (α×α)) (F:Family n k)
 (mask:ι→α→Family n t) where
 part:ι→Family n t
 tile:ι→Family n t
 aux:ι→α×α→Face n k
 fixedRows:ι→α×α→Family n t
 apart:∀i j,i≠j→Disjoint (part i) (part j)
 sub:∀i,tile i⊆part i
 state:∀i,∀W⊆tile i,Divisible k (loadOf W)→∃a,mask i a=part i \ W
 clean:∀i e,e∈E→aux i e∉F
 trace:∀i e,e∈E→covered t {aux i e}⊆part i
 common:∀i e,e∈E→fixedRows i e⊆part i
 split:∀i e,e∈E→Disjoint (fixedRows i e) (covered t {aux i e})
 change:∀i e,e∈E→∀a,a=e.1∨a=e.2→
  mask i a=fixedRows i e∨mask i a=fixedRows i e∪covered t {aux i e}
namespace Layout
variable {n t k:ℕ} {ι α:Type} [Fintype ι] {E:Finset (α×α)}
 {F:Family n k} {mask:ι→α→Family n t}
 (d:Layout E F mask) (S:Finset ι) (f:ι→α×α)
def pieces := S.biUnion d.part
def rows := S.biUnion d.tile
def core := (univ \ S).biUnion fun i=>d.fixedRows i (f i)
def extra := (univ \ S).image fun i=>d.aux i (f i)
omit [Fintype ι] in
theorem rows_sub:d.rows S⊆d.pieces S := by
 intro e he
 obtain ⟨i,hi,a⟩ := mem_biUnion.mp he
 exact mem_biUnion.mpr ⟨i,hi,d.sub i a⟩
omit [Fintype ι] in
theorem disjoint_parts {i:ι} (no:i∉S):Disjoint (d.part i) (d.pieces S) := by
 apply disjoint_left.mpr
 intro e h b
 obtain ⟨j,hj,g⟩ := mem_biUnion.mp b
 exact disjoint_left.mp (d.apart i j (fun eq=>no (eq.symm▸hj))) h g
omit [Fintype ι] in
theorem choose_states [Nonempty α] {W:Family n t}
 (h:Tilewise k (S.image d.tile) W):
 ∃a:ι→α,∀i∈S,mask i (a i)=d.part i \ (W∩d.tile i) := by
 have each (i):∃v,i∈S→mask i v=d.part i \ (W∩d.tile i) := by
  by_cases hi:i∈S
  ·obtain ⟨v,a⟩ := d.state i _ inter_subset_right (h _ (mem_image_of_mem _ hi))
   exact ⟨v,fun _=>a⟩
  exact ⟨Classical.arbitrary α,fun b=>False.elim (hi b)⟩
 exact Classical.axiomOfChoice each
omit [Fintype ι] in
theorem retained {W:Family n t} (sub:W⊆d.rows S) {w:ι→α}
 (states:∀i∈S,mask i (w i)=d.part i \ (W∩d.tile i)):
 (S.biUnion fun i=>mask i (w i))=d.pieces S \ W := by
 ext e
 constructor
 ·intro h
  obtain ⟨i,hi,b⟩ := mem_biUnion.mp h
  rw [states i hi] at b
  obtain ⟨p,no⟩ := mem_sdiff.mp b
  refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,p⟩,fun he=>?_⟩
  obtain ⟨j,hj,q⟩ := mem_biUnion.mp (sub he)
  by_cases eq:i=j
  ·exact no (mem_inter.mpr ⟨he,eq.symm▸q⟩)
  exact disjoint_left.mp (d.apart i j eq) p (d.sub j q)
 intro h
 obtain ⟨p,no⟩ := mem_sdiff.mp h
 obtain ⟨i,hi,b⟩ := mem_biUnion.mp p
 exact mem_biUnion.mpr ⟨i,hi,by rw [states i hi];exact mem_sdiff.mpr ⟨b,fun h=>no (mem_inter.mp h).1⟩⟩
theorem extra_ok (edges:∀i∉S,f i∈E):
 Disjoint (d.extra S f) F∧IsPacking t (d.extra S f)∧
  Disjoint (covered t (d.extra S f)) (d.pieces S∪d.core S f) := by
 have hit (e:Face n t) (T:Face n k) (h:T∈d.extra S f) (s:e.val⊆T.val):
  ∃i∉S,d.aux i (f i)=T∧e∈d.part i := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have no := (mem_sdiff.mp hi).2
  exact ⟨i,no,rfl,d.trace i _ (edges _ no) (Thin.cover_mem.mpr ⟨_,mem_singleton_self _,s⟩)⟩
 refine ⟨disjoint_left.mpr ?_,?_,disjoint_left.mpr ?_⟩
 ·intro T h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact d.clean i _ (edges _ (mem_sdiff.mp hi).2)
 ·apply Finset.sup_le
  intro e _
  apply card_le_one.mpr
  intro T h V g
  obtain ⟨i,_,a,p⟩ := hit e _ (mem_filter.mp h).1 (mem_filter.mp h).2
  obtain ⟨j,_,b,q⟩ := hit e _ (mem_filter.mp g).1 (mem_filter.mp g).2
  have eq:i=j := by_contra fun ne=>disjoint_left.mp (d.apart i j ne) p q
  rw [←a,←b,eq]
 intro e h a
 obtain ⟨T,hT,inc⟩ := Thin.cover_mem.mp h
 obtain ⟨i,hi,b,p⟩ := hit e T hT inc
 rcases mem_union.mp a with part | core
 ·exact disjoint_left.mp (d.disjoint_parts S hi) p part
 obtain ⟨j,hj,q⟩ := mem_biUnion.mp core
 by_cases eq:i=j
 ·subst j
  exact disjoint_left.mp (d.split i _ (edges _ hi)) q
   (Thin.cover_mem.mpr ⟨T,mem_singleton.mpr b.symm,inc⟩)
 exact disjoint_left.mp (d.apart i j eq) p (d.common j _ (edges _ (mem_sdiff.mp hj).2) q)
end Layout
end
end Designs.Words
end
end
section
section
namespace Designs.Words.Layout
open Finset Residual Reserve
open scoped Classical
noncomputable section
variable {n t k:ℕ} {ι α:Type} [Fintype ι] {E:Finset (α×α)}
 {F X:Family n k} {mask:ι→α→Family n t}
 (d:Layout E F mask) {S:Finset ι} {f:ι→α×α}
 {G W:Family n t} {L:Finset (ι→α)}
theorem unused (edges:∀i∉S,f i∈E) {w:ι→α}
 (out:∀i∉S,w i=(f i).1∨w i=(f i).2):
 ∃B⊆d.extra S f,((univ \ S).biUnion fun i=>mask i (w i))=
  d.core S f∪covered t B := by
 let I := (univ \ S).filter fun i=>
  mask i (w i)=d.fixedRows i (f i)∪covered t {d.aux i (f i)}
 let B := I.image fun i=>d.aux i (f i)
 refine ⟨B,image_subset_image (filter_subset _ _),?_⟩
 ext e
 constructor
 ·intro h
  obtain ⟨i,hi,g⟩ := mem_biUnion.mp h
  have o := (mem_sdiff.mp hi).2
  rcases d.change i _ (edges i o) _ (out i o) with a | a
  ·rw [a] at g
   exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,g⟩)
  rw [a] at g
  rcases mem_union.mp g with z | z
  ·exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,z⟩)
  have sub:{d.aux i (f i)}⊆B := singleton_subset_iff.mpr
   (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,a⟩,rfl⟩)
  exact mem_union_right _ (Thin.cover_le sub z)
 intro h
 rcases mem_union.mp h with a | a
 ·obtain ⟨i,hi,z⟩ := mem_biUnion.mp a
  have o := (mem_sdiff.mp hi).2
  refine mem_biUnion.mpr ⟨i,hi,?_⟩
  rcases d.change i _ (edges i o) _ (out i o) with eq | eq
  ·rwa [eq]
  rw [eq]
  exact mem_union_left _ z
 obtain ⟨T,hT,sub⟩ := Thin.cover_mem.mp a
 obtain ⟨i,hI,rfl⟩ := mem_image.mp hT
 obtain ⟨hi,eq⟩ := mem_filter.mp hI
 refine mem_biUnion.mpr ⟨i,hi,?_⟩
 rw [eq]
 exact mem_union_right _ (Thin.cover_mem.mpr ⟨_,mem_singleton_self _,sub⟩)
theorem reduce_holes [Nonempty α] (edges:∀i∉S,f i∈E)
 (ext:∀a:ι→α,∃w∈L,∀i∈(univ:Finset ι),
   if i∈S then w i=a i else w i=(f i).1∨w i=(f i).2)
 (sub:W⊆d.rows S) (states:Tilewise k (S.image d.tile) W):
 ∃w∈L,∃B⊆d.extra S f,holes mask w=
  ((d.pieces S \ W)∪d.core S f)∪covered t B := by
 obtain ⟨a,h⟩ := d.choose_states S states
 obtain ⟨w,hw,eq⟩ := ext a
 have good (i) (hi:i∈S):mask i (w i)=d.part i \ (W∩d.tile i) := by
  have e := eq i (mem_univ _)
  rw [if_pos hi] at e
  rw [e,h i hi]
 have other (i) (hi:i∉S):w i=(f i).1∨w i=(f i).2 := by
  simpa only [if_neg hi] using eq i (mem_univ _)
 obtain ⟨B,b,un⟩ := d.unused edges other
 refine ⟨w,hw,B,b,?_⟩
 have all:S∪(univ \ S)=univ := by rw [union_comm,sdiff_union_of_subset (subset_univ _)]
 unfold holes
 conv_lhs=>rw [←all]
 rw [union_biUnion,d.retained S sub good,un,union_assoc]
theorem restore (ht:t≤k) (edges:∀i∉S,f i∈E) {B:Family n k}
 (sub:B⊆d.extra S f)
 (paid:covered t B⊆G)
 (fill:Fill (loadOf ((G \ ((d.pieces S \ W)∪d.core S f)) \ covered t B)) F X):
 Fill (loadOf (G \ ((d.pieces S \ W)∪d.core S f))) F (X∪d.extra S f) := by
 obtain ⟨dj,pack,sep⟩ := d.extra_ok S f edges
 have small:IsPacking t B := by
  apply Finset.sup_le
  intro e _
  exact (degree_mono sub e.val).trans ((degree_le_delta _ e).trans pack)
 have ok:B⊆Balance.legal (G \ ((d.pieces S \ W)∪d.core S f)) F := by
  intro T hT
  refine mem_filter.mpr ⟨mem_univ _,disjoint_left.mp dj (sub hT),fun e he=>?_⟩
  have a:e∈covered t B := Thin.cover_mem.mpr (show ∃T∈B,e.val⊆T.val from ⟨T,hT,he⟩)
  exact mem_sdiff.mpr ⟨paid a,fun b=>disjoint_left.mp sep (Thin.cover_le sub a)
   ((union_subset_union sdiff_subset (Subset.refl _)) b)⟩
 rw [union_comm X]
 exact (Repair.partial_pack ok sub small).combine ht
  (fun e=>by unfold loadOf;split<;>omega) fill
end
end Designs.Words.Layout
end
end
section
section
namespace Designs.Words.Layout
open Finset Residual Reserve Real
open scoped Classical
noncomputable section
variable {n t k:ℕ} {ι α:Type} [Fintype ι] {E:Finset (α×α)}
 {F X:Family n k} {mask:ι→α→Family n t}
 (d:Layout E F mask) {S:Finset ι} {f:ι→α×α}
 {G W:Family n t} {L:Finset (ι→α)}
theorem fixed_base (edges:∀i∉S,f i∈E)
 (inside:d.pieces S⊆G) (sub:W⊆d.rows S):
 G \ ((d.pieces S \ W)∪d.core S f)=(G \ (d.pieces S∪d.core S f))∪W := by
 have live:W⊆d.pieces S := sub.trans (d.rows_sub S)
 have sep:Disjoint (d.core S f) W := by
  apply disjoint_left.mpr
  intro e he w
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
  have no := (mem_sdiff.mp hi).2
  exact disjoint_left.mp (d.disjoint_parts S no) (d.common _ _ (edges _ no) h) (live w)
 ext e
 by_cases a:e∈W
 ·simp [a,inside (live a),disjoint_right.mp sep a]
 simp [a]
theorem universal [Nonempty α] (ht:t≤k) (h:Realises mask G F X L)
 (cert:Cert E univ L S):
 ∃f:ι→α×α,(∀i∉S,f i∈E)∧d.rows S⊆G∧
  ∃J⊆G,Disjoint J (d.rows S)∧
   Universal (S.image d.tile) (d.rows S) J F (X∪d.extra S f) := by
 obtain ⟨f,edge,ext⟩ := cert
 have edges (i) (hi:i∉S) := edge i (mem_univ _) hi
 have inside:d.pieces S⊆G := by
  have empty:Tilewise k (S.image d.tile) ∅ := by
   intro T _ j _ U
   simp [loadOf]
  obtain ⟨w,hw,B,_,eq⟩ := d.reduce_holes edges ext (empty_subset _) empty
  have sub := (h _ hw).1
  rw [eq,sdiff_empty] at sub
  exact subset_union_left.trans (subset_union_left.trans sub)
 refine ⟨f,edges,(d.rows_sub S).trans inside,G \ (d.pieces S∪d.core S f),sdiff_subset,
  sdiff_disjoint.mono_right ((d.rows_sub S).trans subset_union_left),?_⟩
 intro W sub good
 obtain ⟨w,hw,B,inc,eq⟩ := d.reduce_holes edges ext sub good
 obtain ⟨a,b⟩ := h w hw
 rw [eq] at a b
 rw [←d.fixed_base edges inside sub]
 apply d.restore ht edges inc (subset_union_right.trans a)
 have diff (V Z:Family n t):G \ (V∪Z)=(G \ V) \ Z := by ext;simp [and_assoc]
 rwa [diff] at b
def Supports (d:Layout E F mask) (G:Family n t) (X:Family n k) (S:Finset ι) :=
 ∃f:ι→α×α,(∀i∉S,f i∈E)∧d.rows S⊆G∧
  ∃J⊆G,Disjoint J (d.rows S)∧
   Universal (S.image d.tile) (d.rows S) J F (X∪d.extra S f)
theorem activate [Fintype α] {D:Family n k} {σ:ℝ} {P:Finset ι→Prop}
 (ht:t≤k) (conn:Connected E) (p:2≤Fintype.card α)
 (pos:0<σ) (le:σ≤1)
 (h:Realises mask G F D L)
 (size:2^(D \ X).card*((Fintype.card α:ℝ)^Fintype.card ι*
   exp (-(σ^2*Fintype.card ι)))≤L.card)
 (mark:exp (-(σ^2*Fintype.card ι))<pr univ (1/Fintype.card α) P):
 ∃Y,P Y∧∃V⊆Y,((Y \ V).card:ℝ)<4*σ*Fintype.card ι∧
  ∀S⊆V,d.Supports G X S := by
 obtain ⟨K,_,G',inside,real,count⟩ := freeze h X
 have a:(L.card:ℝ)≤2^(D \ X).card*(K.card:ℝ) := by exact_mod_cast count
 have sz := le_of_mul_le_mul_left (size.trans a) (by positivity)
 obtain ⟨Y,good,V,sub,cert,bound⟩ := select conn p pos le sz mark
 refine ⟨Y,good,V,sub,bound,?_⟩
 intro S s
 have ne:Nonempty α := Fintype.card_pos_iff.mp (by omega)
 obtain ⟨f,edges,rows,J,inc,dj,ok⟩ := d.universal ht real (down conn p s cert)
 exact ⟨f,edges,rows.trans inside,J,inc.trans inside,dj,ok⟩
end
end Designs.Words.Layout
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Words Residual Reserve
variable {F X:Family n k} {G:Family n t}
 {α ι:Type} [Fintype ι] {E:Finset (α×α)}
 {mask:ι→α→Family n t} {d:Layout E F mask} {z:Tape n m w}
 {S:Finset ι} {f:ι→α×α}
 {R:Finset (Family n t)→Family n t→Prop}
def Drawn (z:Tape n m w) (d:Layout E F mask) :=
 ∃i:ι ↪ Fin m,∀j e,e∈E→∀u∈(d.aux j e).val,∃a,z (i j,a)=u
theorem drawn_test (draw:Drawn z d) (edges:∀i∉S,f i∈E)
 (sub:T⊆d.extra S f):Can z T := by
 obtain ⟨i,h⟩ := draw
 choose j good using fun B: ↥T=>mem_image.mp (sub B.property)
 refine ⟨fun B=>i (j B),?_,?_⟩
 ·intro B C e
  have eq := i.injective e
  exact Subtype.ext ((good B).2.symm.trans
   ((congrArg (fun a=>d.aux a (f a)) eq).trans (good C).2))
 intro B u hu
 apply h _ _ (edges _ (mem_sdiff.mp (good B).1).2)
 rwa [(good B).2]
def Prepared (G:Family n t) (F:Family n k)
    (R:Finset (Family n t)→Family n t→Prop) (X:Family n k) :=
 ∃tiles A J,R tiles A∧A⊆G∧J⊆G∧Disjoint J A∧Universal tiles A J F X
theorem prepared_mono {Y:Family n k} (s:X⊆Y) (h:Prepared G F R X):
 Prepared G F R Y := by
 obtain ⟨tiles,A,B,a,b,c,e,u⟩ := h
 exact ⟨tiles,A,B,a,b,c,e,fun V sub states=>fill_mono s (u V sub states)⟩
theorem support_cost (draw:Drawn z d) {G':Family n t} (inc:G'⊆G)
 (retained:R (S.image d.tile) (d.rows S)) (h:d.Supports G' X S):
 PaidBy t Can (Prepared G F R) z X := by
 obtain ⟨f,edges,rows,B,b,dj,support⟩ := h
 refine ⟨_,(d.extra_ok S f edges).2.1,fun _ sub _=>drawn_test draw edges sub,
  _,_,_,retained,rows.trans inc,b.trans inc,dj,support⟩
open Real
variable {D H q κ M:ℕ}
def Rich [Fintype α] (mask:ι→α→Family n t) (G:Family n t)
    (F:Family n k) (σ:ℝ) (D:ℕ) (B:Family n k) :=
 ∃G'⊆G,∃L,Realises mask G' F B L∧
  2^(n^t/D)*((Fintype.card α:ℝ)^Fintype.card ι*
    exp (-(σ^2*Fintype.card ι)))≤L.card
def Prunable (tile:ι→Family n t) (σ:ℝ)
    (R:Finset (Family n t)→Family n t→Prop) (Y:Finset ι) :=
 ∀V⊆Y,((Y \ V).card:ℝ)<4*σ*Fintype.card ι→
  ∃S⊆V,R (S.image tile) (S.biUnion tile)
theorem first_sample [Fintype α] {σ:ℝ}
 (ht:t≤k) (tp:1≤t) (hq:1≤q) (hd:1≤D) (hp:1≤H)
 (big:2^(κ*(q*width H M (q*D)))<n)
 (draw:Drawn z d) (conn:Connected E) (card:2≤Fintype.card α)
 (pos:0<σ) (le:σ≤1)
 (supply:SpreadSupply t q H (Rich mask G F σ D))
 (mark:exp (-(σ^2*Fintype.card ι))<
   pr univ (1/Fintype.card α) (Prunable d.tile σ R)):
 Reliable t κ M (PaidBy t Can (Prepared G F R) z) := by
 refine (approximate ht tp hq hd hp big supply).mono ?_
 rintro X ⟨B,⟨G',inc,L,h,size⟩,missing⟩
 have b:(2:ℝ)^(B \ X).card≤2^(n^t/D) :=
  pow_le_pow_right₀ (by norm_num) missing
 obtain ⟨Y,ok,V,sub,loss,valid⟩ := d.activate ht conn card pos le h
  ((mul_le_mul_of_nonneg_right b (by positivity)).trans size) mark
 obtain ⟨S,s,r⟩ := ok V sub loss
 exact support_cost draw inc r (valid S s)
end
end Designs.Trials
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
theorem absorbs_mono (h:Absorbs R P F X) (s:X⊆Y):Absorbs R P F Y :=
 ⟨h.sub,fun U u d=>fill_mono s (h.fill U u d)⟩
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
variable {n t k r l D:ℕ} {G:Family n t} {S U:Finset (Fin n)}
 {e:Face n t} {u:Face n r}
theorem dvd_iff:Divisible k (loadOf G)↔
 ∀j<t,∀U:Face n j,L k t j∣degree G U.val := by
 have eq (j) (U:Face n j):
  (∑e:Face n t with U.val⊆e.val,loadOf G e)=degree G U.val := by
  simp only [loadOf,←card_filter,filter_filter,degree]
  congr 1
  ext e
  simp [and_comm]
 simp only [Divisible,eq]
end
end Designs.Link
end
end
section
section
namespace Designs.Pad
open Finset
open scoped Classical
noncomputable section
variable {n z k t j:ℕ}
theorem nearby (hk:t≤k) (ht:1≤t):
 ∃c:ℕ,∀n≥k,∃z,n≤z∧z≤n+c∧Admissible z k t 1 := by
 let a := fun j=>L k t j*(t-j)
 let m := ∏j∈range t,a j
 have pos:0< m := by
  apply prod_pos
  intro j hj
  exact Nat.mul_pos (Nat.choose_pos (Nat.sub_le_sub_right hk _))
   (Nat.sub_pos_of_lt (mem_range.mp hj))
 refine ⟨m+t,?_⟩
 intro n hn
 let z := m*(n/m+1)+(t-1)
 have lower := Nat.lt_mul_div_succ n pos
 have upper := Nat.mul_div_le n m
 have nz:n≤z := by unfold z;omega
 refine ⟨z,nz,by unfold z;rw [Nat.mul_add,mul_one];omega,?_⟩
 intro j hj
 have div:L k t j*(t-j)∣z-j-(t-j-1) := by
  have eq:z-j-(t-j-1)=m*(n/m+1) := by unfold z;omega
  rw [eq]
  exact dvd_mul_of_dvd_left (dvd_prod_of_mem a (mem_range.mpr hj)) _
 rw [one_mul]
 apply Nat.dvd_of_mul_dvd_mul_right (Nat.sub_pos_of_lt hj)
 have eq := Nat.choose_succ_right_eq (z-j) (t-j-1)
 rw [show t-j-1+1=t-j by omega] at eq
 rw [eq]
 exact dvd_mul_of_dvd_right div _
def up (h:n≤z) (j:ℕ):Face n j ↪ Face z j where
 toFun U := ⟨U.val.map (Fin.castLEEmb h),by rw [card_map,U.property]⟩
 inj' := fun _ _ eq=>Subtype.ext (map_inj.mp (congrArg Subtype.val eq))
theorem up_val (h:n≤z) (U:Face n j):
 (up h j U).val=U.val.map (Fin.castLEEmb h) := rfl
theorem up_subset (h:n≤z) {U:Face n j} {T:Face n k}:
 (up h j U).val⊆(up h k T).val↔U.val⊆T.val := map_subset_map
def old (h:n≤z) := (univ:Finset (Fin n)).map (Fin.castLEEmb h)
theorem old_face (h:n≤z) {U:Face z j}:
 U.val⊆old h↔∃S,up h j S=U := by
 constructor
 ·intro sub
  obtain ⟨S,_,eq⟩ := subset_map_iff.mp sub
  have size := U.property
  rw [eq,card_map] at size
  exact ⟨⟨S,size⟩,Subtype.ext eq.symm⟩
 rintro ⟨S,rfl⟩
 exact map_subset_map.mpr (subset_univ _)
theorem up_old (h:n≤z) (U:Face n j):(up h j U).val⊆old h :=
 (old_face h).mpr ⟨U,rfl⟩
theorem degree_up (h:n≤z) (D:Family n k) (U:Face n j):
 degree (D.map (up h k)) (up h j U).val=degree D U.val := by
 unfold degree
 rw [filter_map,card_map]
 congr 1
 exact filter_congr fun _ _=>up_subset h
end
end Designs.Pad
end
end
section
section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {X U:Finset (Fin n)}
 {v:Face n t→ℤ} {z:Face n k→ℤ} {x:Fin n}
def moment (v:Face n t→ℤ) (S:Finset (Fin n)) :=
 ∑e:Face n t with S⊆e.val,v e
def shadow (t:ℕ) (z:Face n k→ℤ) (e:Face n t) := moment z e.val
def Integral (k:ℕ) (v:Face n t→ℤ) :=
 ∀S:Finset (Fin n),S.card<t→(L k t S.card:ℤ)∣moment v S
def On (X U:Finset (Fin n)) (j:ℕ) (v:Face n t→ℤ) :=
 ∀e,v e≠0→e.val⊆X∧(e.val∩U).card<j
theorem integral_of_nat {g:Face n t→ℕ} (h:Divisible k g):
 Integral k (fun e=>(g e:ℤ)) := by
 intro S hs
 obtain ⟨q,a⟩ := h _ hs (⟨S,rfl⟩:Face n S.card)
 change (∑e:Face n t with S⊆e.val,g e)=L k t S.card*q at a
 refine ⟨(q:ℤ),?_⟩
 simp only [moment,←Nat.cast_sum,a,Nat.cast_mul]
theorem shadow_add (v w:Face n k→ℤ):
 shadow t (v+w)=shadow t v+shadow t w := by
 funext
 simp [shadow,moment,sum_add_distrib]
theorem shadow_moment (S:Finset (Fin n)) (le:S.card≤t) (z:Face n k→ℤ):
 moment (shadow t z) S=(L k t S.card:ℤ)*moment z S := by
 change (∑e:Face n t with S⊆e.val,∑B:Face n k with e.val⊆B.val,z B)=_
 simp only [sum_filter (s := (univ:Family n k))]
 unfold moment
 rw [sum_comm,sum_filter,mul_sum]
 apply sum_congr rfl
 intro B _
 by_cases h:S⊆B.val
 ·rw [if_pos h,←sum_filter,filter_filter,sum_const,nsmul_eq_mul,
   interval_card (⟨S,rfl⟩:Face n S.card) _ le h,B.property]
  rfl
 rw [if_neg h,mul_zero]
 exact sum_eq_zero fun e he=>if_neg fun a=>h ((mem_filter.mp he).2.trans a)
theorem shadow_integral (t:ℕ) (z:Face n k→ℤ):Integral k (shadow t z) := by
 intro S le
 rw [shadow_moment S le.le]
 exact dvd_mul_right _ _
theorem Integral.sub {w:Face n t→ℤ} (a:Integral k v) (b:Integral k w):
 Integral k (v-w) := by
 intro S hs
 simp only [moment,Pi.sub_apply,sum_sub_distrib]
 exact dvd_sub (a S hs) (b S hs)
theorem On.shadow (h:On X U j z) (t:ℕ):On X U j (Signed.shadow t z) := by
 intro e ne
 unfold Signed.shadow moment at ne
 obtain ⟨B,b,g⟩ := exists_ne_zero_of_sum_ne_zero ne
 have s := (mem_filter.mp b).2
 exact ⟨s.trans (h B g).1,(card_le_card (inter_subset_inter s (Subset.refl _))).trans_lt (h B g).2⟩
theorem On.combine {w:Face n t→ℤ} (a:On X U j v) (b:On X U j w)
 {f:Face n t→ℤ} (h:∀e,v e=0→w e=0→f e=0):On X U j f := by
 intro e ne
 by_cases u:v e=0
 ·exact b e (fun d=>ne (h e u d))
 exact a e u
theorem On.add {w:Face n t→ℤ} (a:On X U j v) (b:On X U j w):
 On X U j (v+w) := a.combine b (fun e s t=>by simp [s,t])
theorem On.sub {w:Face n t→ℤ} (a:On X U j v) (b:On X U j w):
 On X U j (v-w) := a.combine b (fun e s t=>by simp [s,t])
theorem On.enlarge {Y:Finset (Fin n)} (a:On X U j v) (s:X⊆Y):On Y U j v :=
 fun e h=>⟨(a e h).1.trans s,(a e h).2⟩
end
end Designs.Signed
end
end
section
section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {X U:Finset (Fin n)}
 {v:Face n t→ℤ} {z:Face n k→ℤ} {x:Fin n}
def inverse (X:Finset (Fin n)) (v:Face n t→ℤ) (B:Face n k):ℤ :=
 ∑S∈X.powerset,if B.val⊆X \ S then
  (-1:ℤ)^S.card*(moment v S/(L k t S.card:ℤ)) else 0
theorem zero_high (v:Face n t→ℤ) {S:Finset (Fin n)} (lt:t<S.card):
 moment v S=0 := by
 apply sum_eq_zero
 intro e he
 exact False.elim (lt.not_ge ((card_le_card (mem_filter.mp he).2).trans_eq e.property))
theorem factor (hk:t≤k) (v:Face n t→ℤ) (div:Integral k v)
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
 simp [zero_high v (lt_of_not_ge h)]
theorem column (hk:t≤k) (size:X.card=k+t) (div:Integral k v)
 (e:Face n t) (S:Finset (Fin n)) (s:S∈X.powerset):
 (∑B:Face n k with e.val⊆B.val,if B.val⊆X \ S then
   (-1:ℤ)^S.card*(moment v S/(L k t S.card:ℤ)) else 0)=
   if e.val⊆X \ S then (-1:ℤ)^S.card*moment v S else 0 := by
 by_cases inc:e.val⊆X \ S
 ·rw [if_pos inc,←sum_filter,filter_filter,sum_const,nsmul_eq_mul,interval_card e _ hk inc,
   card_sdiff_of_subset (mem_powerset.mp s),size,
   show k+t-S.card-t=k-S.card by omega,mul_left_comm,factor hk v div]
 rw [if_neg inc]
 exact sum_eq_zero fun B hb=>if_neg fun c=>inc ((mem_filter.mp hb).2.trans c)
theorem alternating (e:Face n t) (inside:e.val⊆X) (f:Face n t) (a:f.val⊆X):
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
    ∑f:Face n t,if e.val⊆X \ S then
     (-1:ℤ)^S.card*(if S⊆f.val then v f else 0) else 0 := by
  by_cases s:e.val⊆X \ S
  ·simp only [if_pos s,moment,sum_filter,mul_sum]
  simp [s]
 simp_rw [inner]
 rw [sum_comm]
 have row (f:Face n t) (_:f∈univ):
  (∑S∈X.powerset,if e.val⊆X \ S then
    (-1:ℤ)^S.card*(if S⊆f.val then v f else 0) else 0)=
    if f=e then v f else 0 := by
  by_cases a:v f=0
  ·simp [a]
  exact alternating e inside f (support f a).1
 rw [sum_congr rfl row]
 simp
end
end Designs.Signed
end
end
section
section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {X U:Finset (Fin n)}
 {v:Face n t→ℤ} {z:Face n k→ℤ} {x:Fin n}
def adjoin (e:Face n t) (h:x∉e.val):Face n (t+1) :=
 ⟨insert x e.val,by rw [card_insert_of_notMem h,e.property]⟩
def remove (f:Face n (t+1)) (h:x∈f.val):Face n t :=
 ⟨f.val.erase x,by rw [card_erase_of_mem h,f.property,Nat.add_sub_cancel]⟩
theorem insert_remove (f:Face n (t+1)) (h:x∈f.val):
 adjoin (remove f h) (show x∉(remove f h).val from notMem_erase _ _)=f :=
 Subtype.ext (insert_erase h)
theorem remove_insert (e:Face n t) (h:x∉e.val):
 remove (adjoin e h) (show x∈(adjoin e h).val from mem_insert_self _ _)=e :=
 Subtype.ext (erase_insert h)
def link (x:Fin n) (v:Face n (t+1)→ℤ) (e:Face n t) :=
 if h:x∉e.val then v (adjoin e h) else 0
def lift (x:Fin n) (v:Face n t→ℤ) (f:Face n (t+1)) :=
 if h:x∈f.val then v (remove f h) else 0
theorem link_lift (h:On (X.erase x) U j v):link x (lift x v)=v := by
 funext e
 by_cases a:x∉e.val
 ·have i:x∈(adjoin e a).val := mem_insert_self _ _
  rw [link,dif_pos a,lift,dif_pos i,remove_insert]
 rw [link,dif_neg a]
 exact (show v e=0 from by_contra fun ne=>a fun b=>
  notMem_erase x X ((h e ne).1 b)).symm
theorem moment_link (v:Face n (t+1)→ℤ) (a:x∉U):
 moment (link x v) U=moment v (insert x U) := by
 let Y := (univ:Family n t).filter fun e=>U⊆e.val∧x∉e.val
 let Z := (univ:Family n (t+1)).filter fun f=>insert x U⊆f.val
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
  have b := congrArg (fun z:Face n (t+1)=>z.val.erase x) eq
  simpa only [adjoin,erase_insert (mem_filter.mp he).2.2,
   erase_insert (mem_filter.mp hf).2.2] using b
 ·intro f hf
  obtain ⟨hit,inc⟩ := insert_subset_iff.mp (mem_filter.mp hf).2
  have h:remove f hit∈Y :=
   mem_filter.mpr ⟨mem_univ _,subset_erase.mpr ⟨inc,a⟩,notMem_erase _ _⟩
  exact ⟨_,h,insert_remove f hit⟩
 intro e he
 rw [link,dif_pos (mem_filter.mp he).2.2]
theorem link_integral {v:Face n (t+1)→ℤ} (div:Integral (k+1) v):
 Integral k (link x v) := by
 intro S s
 by_cases h:x∈S
 ·have zero:moment (link x v) S=0 := by
   apply sum_eq_zero
   intro e he
   rw [link,dif_neg (not_not.mpr ((mem_filter.mp he).2 h))]
  rw [zero]
  exact dvd_zero _
 rw [moment_link v h]
 have a := div (insert x S) (by rw [card_insert_of_notMem h];omega)
 simpa only [card_insert_of_notMem h,L,Nat.add_sub_add_right] using a
theorem shadow_lift {z:Face n k→ℤ} (h:On (X.erase x) U j z)
 (e:Face n (t+1)) (hit:x∈e.val):
 shadow (t+1) (lift x z) e=shadow t z (remove e hit) := by
 have eq := moment_link (lift x z) (notMem_erase x e.val)
 rw [link_lift h,insert_erase hit] at eq
 exact eq.symm
end
end Designs.Signed
end
end
section
section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {X U:Finset (Fin n)}
 {v:Face n t→ℤ} {z:Face n k→ℤ} {x:Fin n}
def reduce (U:Finset (Fin n)) (x:Fin n) (j:ℕ) := j-if x∈U then 1 else 0
theorem inter_limit (u:Finset (Fin n)) (no:x∉u):
 ((insert x u)∩U).card<j↔(u∩U).card<reduce U x j := by
 unfold reduce
 by_cases h:x∈U
 ·have eq:insert x u∩U=insert x (u∩U) := by ext;simp [h]
  rw [eq,card_insert_of_notMem (fun a=>no (mem_inter.mp a).1),if_pos h]
  omega
 have eq:insert x u∩U=u∩U := by ext;simp;grind
 rw [eq,if_neg h,Nat.sub_zero]
theorem On.link {v:Face n (t+1)→ℤ} (a:On X U j v) (x:Fin n):
 On (X.erase x) U (reduce U x j) (Signed.link x v) := by
 intro e ne
 unfold Signed.link at ne
 split at ne
 ·rename_i no
  obtain ⟨s,b⟩ := a _ ne
  exact ⟨subset_erase.mpr ⟨subset_insert x e.val |>.trans s,no⟩,(inter_limit _ no).mp b⟩
 contradiction
theorem On.lift (hx:x∈X) (a:On (X.erase x) U (reduce U x j) z):
 On X U j (Signed.lift x z) := by
 intro e ne
 unfold Signed.lift at ne
 split at ne
 ·rename_i hit
  obtain ⟨s,b⟩ := a _ ne
  have eq:insert x (remove e hit).val=e.val := insert_erase hit
  rw [←eq]
  exact ⟨insert_subset hx (s.trans (erase_subset _ _)),
   (inter_limit _ (notMem_erase _ _)).mpr b⟩
 contradiction
theorem eliminate {v:Face n (t+1)→ℤ} (hx:x∈X) (a:On X U j v)
 (z':On (X.erase x) U (reduce U x j) z) (eq:shadow t z=link x v):
 On (X.erase x) U j (v-shadow (t+1) (lift x z)) := by
 intro e ne
 obtain ⟨s,b⟩ := (a.sub ((z'.lift hx).shadow _)) _ ne
 refine ⟨subset_erase.mpr ⟨s,?_⟩,b⟩
 intro hit
 have no:x∉(remove e hit).val := notMem_erase _ _
 apply ne
 rw [Pi.sub_apply,shadow_lift z' e hit,eq,link,dif_pos no,insert_remove,sub_self]
theorem zero_case {v:Face n 0→ℤ} (a:On X U j v) (size:k≤(X \ U).card):
 ∃z:Face n k→ℤ,On X U j z∧shadow 0 z=v := by
 obtain ⟨V,sub,b⟩ := exists_subset_card_eq size
 let B:Face n k := ⟨V,b⟩
 let e:Face n 0 := ⟨∅,card_empty⟩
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
theorem removable (size:k≤(X \ U).card) (lt:k<X.card):
 ∃x∈X,k≤(X.erase x \ U).card := by
 obtain ⟨W,s,c⟩ := exists_subset_card_eq size
 have out:¬X⊆W := fun h=>lt.not_ge ((card_le_card h).trans_eq c)
 obtain ⟨x,h,a⟩ := not_subset.mp out
 refine ⟨x,h,c.ge.trans (card_le_card ?_)⟩
 intro i hi
 obtain ⟨b,d⟩ := mem_sdiff.mp (s hi)
 exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun eq=>a (eq▸hi),b⟩,d⟩
end
end Designs.Signed
end
end
section
section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {X U:Finset (Fin n)}
 {v:Face n t→ℤ} {z:Face n k→ℤ} {x:Fin n}
theorem base_support (size:X.card=k+t) (big:k+t≤(X \ U).card)
 (pos:1≤j) (v:Face n t→ℤ):On X U j (inverse (k := k) X v) := by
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
 (div:Integral k v):∃z:Face n k→ℤ,On X U j z∧shadow t z=v := by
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
   ·exact ⟨inverse X v,base_support eq size pos v,base hk eq a div⟩
   cases t with
   | zero=>exact zero_case a size
   | succ t=>
     cases k with
     | zero=>omega
     | succ k=>
       obtain ⟨x,hx,sm⟩ := removable size (by omega)
       have lt := erase_ssubset hx
       obtain ⟨z,hz,ez⟩ := ih _ lt (show t≤k by omega) (by omega)
        (a.link x) (link_integral div)
       obtain ⟨w,hw,ew⟩ := ih _ lt hk sm (eliminate hx a hz ez)
        (div.sub (shadow_integral _ _))
       refine ⟨lift x z+w,(hz.lift hx).add (hw.enlarge (erase_subset _ _)),?_⟩
       rw [shadow_add,ew,add_sub_cancel]
theorem external (hk:t≤k) (size:k+t≤(X \ U).card) (div:Integral k v)
 (inside:∀e,v e≠0→e.val⊆X) (zero:∀e,e.val⊆U→v e=0):
 ∃z:Face n k→ℤ,On X U t z∧shadow t z=v := by
 apply decompose hk size _ div
 intro e ne
 refine ⟨inside e ne,lt_of_not_ge ?_⟩
 intro big
 have eq := eq_of_subset_of_card_le (inter_subset_left:e.val∩U⊆e.val)
  (e.property.le.trans big)
 exact ne (zero e (eq.symm.subset.trans inter_subset_right))
end
end Designs.Signed
end
end
section
section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {X U:Finset (Fin n)}
 {v:Face n t→ℤ} {z:Face n k→ℤ} {x:Fin n}
open Residual
variable {M:Family n t}
def tally (p:Face n k→ℕ) (e:Face n t) := ∑B:Face n k with e.val⊆B.val,p B
def attachTo (V:Finset (Fin n)) (k:ℕ) (M:Family n t):Family n k :=
 univ.filter fun B=>∃e∈M,B.val=e.val∪V
theorem attachment {V:Finset (Fin n)} (sub:∀e∈M,e.val⊆U)
 (dj:Disjoint U V) (B:Face n k) (mem:B∈attachTo V k M):
 ∃e∈M,B.val∩U=e.val∧B.val=e.val∪V := by
 obtain ⟨e,h,eq⟩ := (mem_filter.mp mem).2
 refine ⟨e,h,?_,eq⟩
 rw [eq,union_inter_distrib_right,inter_eq_left.mpr (sub e h),
  disjoint_iff_inter_eq_empty.mp dj.symm,union_empty]
theorem attachment_trace {V:Finset (Fin n)} (sub:∀e∈M,e.val⊆U)
 (dj:Disjoint U V) (size:t+V.card=k) (e:Face n t) (s:e.val⊆U):
 shadow t (fun B=>(loadOf (attachTo V k M) B:ℤ)) e=(loadOf M e:ℤ) := by
 let B:Face n k := ⟨e.val∪V,by rw [card_union_of_disjoint (dj.mono_left s),e.property,size]⟩
 have a:B∈attachTo V k M↔e∈M := by
  constructor
  ·intro h
   obtain ⟨f,hf,eq,_⟩ := attachment sub dj B h
   have le:e.val⊆f.val := by rw [←eq];exact subset_inter subset_union_left s
   exact (show f=e from Subtype.ext (eq_of_subset_of_card_le le
    (f.property.trans e.property.symm).le).symm)▸hf
  exact fun he=>mem_filter.mpr ⟨mem_univ _,e,he,rfl⟩
 unfold shadow moment
 rw [sum_eq_single B]
 ·simp [loadOf,a]
 ·intro T h ne
  have no:T∉attachTo V k M := by
   intro mem
   obtain ⟨f,_,eq,b⟩ := attachment sub dj T mem
   have le:e.val⊆f.val := by rw [←eq];exact subset_inter (mem_filter.mp h).2 s
   have same := eq_of_subset_of_card_le le (f.property.trans e.property.symm).le
   exact ne (Subtype.ext (b.trans (congrArg (· ∪V) same.symm)))
  simp [loadOf,no]
 exact fun no=>False.elim (no (mem_filter.mpr ⟨mem_univ _,subset_union_left⟩))
theorem profile (hk:t≤k) (room:k+t≤((univ:Finset (Fin n)) \ U).card)
 (sub:∀e∈M,e.val⊆U) (div:Divisible k (loadOf M)):
 ∃z:Face n k→ℤ,shadow t z=(fun e=>(loadOf M e:ℤ))∧
  (∀B,z B≠0→(B.val∩U).card≤t)∧
  (∀B,z B<0→(B.val∩U).card<t) := by
 obtain ⟨V,inc,c⟩ := exists_subset_card_eq (show k-t≤((univ:Finset (Fin n)) \ U).card by omega)
 have dj:Disjoint U V := sdiff_disjoint.symm.mono_right inc
 let v := fun e=>(loadOf M e:ℤ)
 let b := fun B=>(loadOf (attachTo V k M) B:ℤ)
 have zero (e) (s:e.val⊆U):(v-shadow t b) e=0 :=
  sub_eq_zero.mpr (attachment_trace sub dj (by omega:t+V.card=k) e s).symm
 obtain ⟨z,a,eq⟩ := external hk room
  ((integral_of_nat div).sub (shadow_integral t b)) (fun _ _=>subset_univ _) zero
 refine ⟨z+b,?_,?_,?_⟩
 ·rw [shadow_add,eq,sub_add_cancel]
 ·intro B h
  by_cases p:z B=0
  ·have m:B∈attachTo V k M := by
    by_contra no
    simp [p,b,loadOf,no] at h
   obtain ⟨e,_,s,_⟩ := attachment sub dj _ m
   rw [s,e.property]
  exact (a B p).2.le
 intro B h
 have nonneg:0≤b B := Nat.cast_nonneg _
 rw [Pi.add_apply] at h
 exact (a B (by omega)).2
theorem balance (z:Face n k→ℤ) (e:Face n t):
 shadow t z e=(tally (fun B=>(z B).toNat) e:ℤ) -
  (tally (fun B=>(-z B).toNat) e:ℤ) := by
 simp only [tally,Nat.cast_sum,←sum_sub_distrib,shadow,moment]
 exact sum_congr rfl fun B _=>by omega
structure Profile (k:ℕ) (U:Finset (Fin n)) (M:Family n t) where
 plus:Face n k→ℕ
 minus:Face n k→ℕ
 positive:∀B,0<plus B→(B.val∩U).card≤t
 negative:∀B,0< minus B→(B.val∩U).card<t
 eq:∀e:Face n t,tally plus e=tally minus e+loadOf M e
theorem profiles (hk:t≤k) (room:k+t≤((univ:Finset (Fin n)) \ U).card)
 (sub:∀e∈M,e.val⊆U) (div:Divisible k (loadOf M)):
 Nonempty (Profile k U M) := by
 obtain ⟨z,h,pos,neg⟩ := profile hk room sub div
 refine ⟨⟨fun B=>(z B).toNat,fun B=>(-z B).toNat,
  fun B h=>pos B (by omega),fun B h=>neg B (by omega),?_⟩⟩
 intro e
 have a := balance z e
 rw [h] at a
 dsimp only at a
 omega
end
end Designs.Signed
end
end
section
section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {X U:Finset (Fin n)}
 {v:Face n t→ℤ} {z:Face n k→ℤ} {x:Fin n}
open Residual
variable {m:ℕ} {M W:Family n t} {c d:Face n t→ℕ} {p:Face n k→ℕ}
inductive Walk (k t m:ℕ) (U:Finset (Fin n)):
 Family n t→(Face n t→ℕ)→Family n t→(Face n t→ℕ)→Prop
 | same (W:Family n t) (c:Face n t→ℕ):Walk k t m U W c W c
 | back {V W:Family n t} {c d:Face n t→ℕ}:Walk k t m U V c W d→Walk k t m U W d V c
 | thenStep {V W Y:Family n t} {c d f:Face n t→ℕ}:Walk k t m U V c W d→Walk k t m U W d Y f→Walk k t m U V c Y f
 | block (B:Face n k) (W:Family n t) (c:Face n t→ℕ) (size:(B.val∩U).card≤t)
    (dj:Disjoint W (covered t {B})):Walk k t m U W c (W∪covered t {B}) c
 | store (e:Face n t) (W:Family n t) (c:Face n t→ℕ) (out:e∉W) (room:c e< m):
    Walk k t m U W c (insert e W) (c+loadOf {e})
theorem store_set (k:ℕ) (U:Finset (Fin n)) (dj:Disjoint M W) (h:∀e∈W,c e< m):
 Walk k t m U M c (M∪W) (c+loadOf W) := by
 induction W using Finset.induction_on with
 | empty=>
   have z:loadOf (∅ :Family n t)=0 := by funext e;simp [loadOf]
   rw [union_empty,z,add_zero]
   exact .same _ _
 | @insert e W out ih=>
   obtain ⟨a,b⟩ := disjoint_insert_right.mp dj
   have prev := ih b (fun f hf=>h f (mem_insert_of_mem hf))
   have pos:(c+loadOf W) e< m := by
    simpa [loadOf,out] using h e (mem_insert_self _ _)
   have next := Walk.store (k := k) (U := U) e (M∪W) (c+loadOf W) (by simp [a,out]) pos
   have eq:loadOf (insert e W)=loadOf W+loadOf {e} := by
    funext f
    by_cases b:f=e
    ·simp [b,loadOf,out]
    simp [loadOf,b]
   rw [eq,←add_assoc,union_insert]
   exact prev.thenStep next
theorem tally_single (B:Face n k) (e:Face n t):
 tally (loadOf {B}) e=loadOf (covered t {B}) e := by
 have eq:e∈covered t {B}↔e.val⊆B.val := by simp [Thin.cover_mem]
 by_cases a:e.val⊆B.val<;>simp [tally,loadOf,eq,a]
theorem tally_split {B:Face n k} (b:0<p B) (e:Face n t):
 tally p e=tally (p-loadOf {B}) e+loadOf (covered t {B}) e := by
 rw [←tally_single]
 unfold tally
 rw [←sum_add_distrib]
 apply sum_congr rfl
 intro T _
 rw [Pi.sub_apply]
 exact (Nat.sub_add_cancel (show loadOf {B} T≤p T by
  by_cases h:T=B<;>simp [loadOf,h]
  exact b)).symm
theorem smaller (p:Face n k→ℕ) (B:Face n k) (h:0<p B):
 (∑T,(p-loadOf {B}) T)<∑T,p T := by
 apply sum_lt_sum
 ·intro T _
  exact Nat.sub_le _ _
 exact ⟨B,mem_univ _,by simp [loadOf];omega⟩
theorem remove_block (k:ℕ) (U:Finset (Fin n)) {B:Face n k}
 (ok:(B.val∩U).card≤t) (room:∀e∈covered t {B} \ M,c e< m):
 Walk k t m U M c (M \ covered t {B}) (c+loadOf (covered t {B} \ M)) := by
 have first := store_set k U sdiff_disjoint.symm room
 have second := Walk.block (m := m) (U := U) B (M \ covered t {B})
  (c+loadOf (covered t {B} \ M)) ok sdiff_disjoint
 have eq:M∪(covered t {B} \ M)=M \ covered t {B}∪covered t {B} := by
  ext
  simp
 rw [eq] at first
 exact first.thenStep second.back
theorem step_account (eq:∀e,tally p e+c e=d e+loadOf M e)
 {B:Face n k} (b:0<p B):
 ∀e,tally (p-loadOf {B}) e+(c+loadOf (covered t {B} \ M)) e=
  d e+loadOf (M \ covered t {B}) e := by
 intro e
 have a := eq e
 rw [tally_split b] at a
 by_cases g:e∈M<;>by_cases h:e∈covered t {B}<;>
  simp [loadOf,g,h] at a ⊢ <;>omega
end
end Designs.Signed
end
end
section
section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section
variable {n t k j r:ℕ} {X U:Finset (Fin n)}
 {v:Face n t→ℤ} {z:Face n k→ℤ} {x:Fin n}
open Residual
variable {m:ℕ} {M:Family n t} {c d:Face n t→ℕ} {p:Face n k→ℕ}
theorem strip {p:Face n k→ℕ} {c:Face n t→ℕ} {M:Family n t}
 (ok:∀B,0<p B→(B.val∩U).card≤t)
 (budget:∀e,d e≤ m) (le:∀e,c e≤d e)
 (inside:∀e∈M,d e=0)
 (eq:∀e,tally p e+c e=d e+loadOf M e):
 Walk k t m U M c ∅ d := by
 by_cases pos:∃B,0<p B
 case neg=>
  have z (e:Face n t):tally p e=0 := sum_eq_zero fun T _=>
   Nat.eq_zero_of_not_pos (fun a=>pos ⟨T,a⟩)
  have empty:M= ∅ := by
   apply eq_empty_of_forall_notMem
   intro e he
   have a := eq e
   rw [z,loadOf,if_pos he] at a
   have := le e
   omega
  subst M
  have same:c=d := by
   funext e
   simpa [z,loadOf] using eq e
  subst c
  exact .same _ _
 obtain ⟨B,b⟩ := pos
 let R := covered t {B}
 let p' := p-loadOf {B}
 let c' := c+loadOf (R \ M)
 have room (e) (h:e∈R \ M):c e<d e := by
  obtain ⟨a,no⟩ := mem_sdiff.mp h
  have f := eq e
  rw [tally_split b,loadOf,if_pos a,loadOf,if_neg no] at f
  omega
 have step := remove_block k U (ok B b) (fun e he=>(room e he).trans_le (budget e))
 have le' (e):c' e≤d e := by
  change c e+loadOf (R \ M) e≤_
  rw [loadOf]
  split
  ·exact room e (by assumption)
  simpa using le e
 have ok' (T) (h:0<p' T) := ok T (h.trans_le (Nat.sub_le _ _))
 have next := strip (M := M \ R) ok' budget le'
  (fun e he=>inside e (mem_sdiff.mp he).1) (step_account eq b)
 exact step.thenStep next
termination_by ∑B,p B
decreasing_by exact smaller p B b
theorem Profile.no_negative (a:Profile k U M) (e:Face n t) (sub:e.val⊆U):
 tally a.minus e=0 := by
 apply sum_eq_zero
 intro B h
 have s := subset_inter (mem_filter.mp h).2 sub
 exact Nat.eq_zero_of_not_pos fun p=>
  (a.negative B p).not_ge (e.property.ge.trans (card_le_card s))
theorem Profile.walk (a:Profile k U M) (sub:∀e∈M,e.val⊆U)
 (big:∀e:Face n t,tally a.minus e≤ m):
 Walk k t m U ∅ 0 M 0 := by
 have p:Walk k t m U M 0 ∅ (fun e=>tally a.minus e) :=
  strip a.positive big (fun _=>Nat.zero_le _)
   (fun e h=>a.no_negative _ (sub _ h)) (fun e=>by simpa using a.eq e)
 have q:Walk k t m U ∅ 0 ∅ (fun e=>tally a.minus e) :=
  strip (fun T h=>(a.negative T h).le) big (fun _=>Nat.zero_le _) (by simp)
   (fun _=>by simp [loadOf])
 exact q.thenStep p.back
def states (k t:ℕ) (U:Finset (Fin n)) :=
 univ.filter fun M:Family n t=>(∀e∈M,e.val⊆U)∧Divisible k (loadOf M)
theorem walks (hk:t≤k) (room:k+t≤((univ:Finset (Fin n)) \ U).card):
 ∃m,∀M∈states k t U,Walk k t m U ∅ 0 M 0 := by
 have each (M:Family n t):
  ∃m:ℕ,∀m'≥m,M∈states k t U→Walk k t m' U ∅ 0 M 0 := by
  by_cases h:M∈states k t U
  ·obtain ⟨_,sub,div⟩ := mem_filter.mp h
   obtain ⟨a⟩ := profiles hk room sub div
   exact ⟨univ.sup (fun e:Face n t=>tally a.minus e),fun _ le _=>
    a.walk sub fun e=>(le_sup (f := fun e:Face n t=>tally a.minus e)
     (mem_univ e)).trans le⟩
  exact ⟨0,fun _ _ a=>False.elim (h a)⟩
 choose m spec using each
 exact ⟨univ.sup m,fun M h=>spec M _ (le_sup (f := m) (mem_univ M)) h⟩
end
end Designs.Signed
end
end
section
section
namespace Designs.Signed
open Finset Pad
open scoped Classical
noncomputable section
variable {n N t k m:ℕ} {h:n≤N} {U:Finset (Fin n)} {c:Face n t→ℕ}
 {V W:Family n t}
structure Stock (h:n≤N) (k t m:ℕ) where
 new:Face n t×Fin m→Finset (Fin N)
 outside:∀a,Disjoint (new a) (old h)
 separate:∀a b,a≠b→Disjoint (new a) (new b)
 size:∀a,(new a).card=k-t
theorem allocate (n k t m:ℕ):∃N,∃h:n≤N,Nonempty (Stock h k t m) := by
 let A := Face n t×Fin m
 let J := A×Fin (k-t)
 let N := n+Fintype.card J
 have h:n≤N := Nat.le_add_right _ _
 let f (a:J):Fin N := Fin.natAdd n (Fintype.equivFin J a)
 have inj:Function.Injective f := by
  intro a b eq
  apply (Fintype.equivFin J).injective
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val eq:n+(Fintype.equivFin J a).val=
   n+(Fintype.equivFin J b).val)
 let g (a:A):Fin (k-t) ↪ Fin N :=
  ⟨fun i=>f (a,i),fun _ _ eq=>congrArg Prod.snd (inj eq)⟩
 refine ⟨N,h,⟨⟨fun a=>univ.map (g a),?_,?_,?_⟩⟩⟩
 ·intro a
  apply disjoint_left.mpr
  intro x u v
  obtain ⟨i,_,rfl⟩ := mem_map.mp u
  obtain ⟨j,_,eq⟩ := mem_map.mp v
  have z:j.val=n+(Fintype.equivFin J (a,i)).val := congrArg Fin.val eq
  omega
 ·intro a b ne
  apply disjoint_left.mpr
  intro x u v
  obtain ⟨i,_,rfl⟩ := mem_map.mp u
  obtain ⟨j,_,eq⟩ := mem_map.mp v
  exact ne (congrArg Prod.fst (inj eq.symm))
 intro a
 rw [card_map,card_univ,Fintype.card_fin]
namespace Stock
variable (s:Stock h k t m) (hk:t≤k)
def privateBlock (s:Stock h k t m) (hk:t≤k) (a:Face n t×Fin m):Face N k :=
 ⟨(up h t a.1).val∪s.new a,by
   rw [card_union_of_disjoint ((s.outside a).symm.mono_left (up_old h _)),
    (up h t a.1).property,s.size,Nat.add_sub_of_le hk]⟩
def spare (s:Stock h k t m) (hk:t≤k) (a:Face n t×Fin m) :=
 (covered t {s.privateBlock hk a}).erase (up h t a.1)
theorem meets_old (a:Face n t×Fin m):
 (s.privateBlock hk a).val∩old h=(up h t a.1).val := by
 change ((up h t a.1).val∪s.new a)∩_=_
 rw [union_inter_distrib_right,inter_eq_left.mpr (up_old h _),
  disjoint_iff_inter_eq_empty.mp (s.outside a),union_empty]
theorem clean (a:Face n t×Fin m) {e:Face N t} (mem:e∈s.spare hk a):
 ∃x∈e.val,x∈s.new a := by
 obtain ⟨ne,r⟩ := mem_erase.mp mem
 have sub:e.val⊆(up h t a.1).val∪s.new a := by
  simpa only [Thin.cover_mem,mem_singleton,exists_eq_left,privateBlock] using r
 by_contra! no
 have inc:e.val⊆(up h t a.1).val := fun x hx=>
  (mem_union.mp (sub hx)).resolve_right (no x hx)
 exact ne (Subtype.ext (eq_of_subset_of_card_le inc
  ((up h t a.1).property.trans e.property.symm).le))
theorem spare_old (a:Face n t×Fin m) (W:Family n t):
 Disjoint (s.spare hk a) (W.map (up h t)) := by
 apply disjoint_left.mpr
 intro e mem eW
 obtain ⟨x,hx,u⟩ := s.clean hk a mem
 obtain ⟨e,_,rfl⟩ := mem_map.mp eW
 exact disjoint_left.mp (s.outside a) u (up_old h _ hx)
theorem spare_apart (a b:Face n t×Fin m) (ne:a≠b):
 Disjoint (s.spare hk a) (s.spare hk b) := by
 apply disjoint_left.mpr
 intro e ha hb
 obtain ⟨x,hx,u⟩ := s.clean hk a ha
 have sub:e.val⊆(up h t b.1).val∪s.new b := by
  simpa only [Thin.cover_mem,mem_singleton,exists_eq_left,privateBlock] using (mem_erase.mp hb).2
 rcases mem_union.mp (sub hx) with v | v
 ·exact disjoint_left.mp (s.outside a) u (up_old h _ v)
 exact disjoint_left.mp (s.separate a b ne) u v
theorem old_trace (B:Face n k):
 covered t {up h k B}=(covered t {B}).map (up h t) := by
 ext e
 simp only [Thin.cover_mem,mem_singleton,exists_eq_left]
 constructor
 ·intro inc
  obtain ⟨u,rfl⟩ := (old_face h).mp (inc.trans (up_old h _))
  exact mem_map.mpr ⟨u,Thin.cover_mem.mpr ⟨B,mem_singleton_self _,(up_subset h).mp inc⟩,rfl⟩
 intro he
 obtain ⟨u,hu,rfl⟩ := mem_map.mp he
 exact (up_subset h).mpr (by simpa [Thin.cover_mem] using hu)
end Stock
end
end Designs.Signed
end
end
section
section
namespace Designs.Signed
open Finset Pad
open scoped Classical
noncomputable section
variable {n N t k m:ℕ} {h:n≤N} {U:Finset (Fin n)} {c:Face n t→ℕ}
 {V W:Family n t}
open Residual
def Toggle (k:ℕ) (U:Finset (Fin n)) (V W:Family n t) :=
 ∃B:Face n k,(B.val∩U).card≤t∧Disjoint V (covered t {B})∧W=V∪covered t {B}
inductive Moves (k t:ℕ) (U:Finset (Fin n)):Family n t→Family n t→Prop
 | same (W:Family n t):Moves k t U W W
 | back {V W:Family n t}:Moves k t U V W→Moves k t U W V
 | join {V W Z:Family n t}:Moves k t U V W→Moves k t U W Z→Moves k t U V Z
 | change {V W:Family n t}:Toggle k U V W→Moves k t U V W
namespace Stock
def levels (c:Face n t→ℕ) (m:ℕ) :=
 univ.filter fun a:Face n t×Fin m=>a.2.val<c a.1
def tokens (s:Stock h k t m) (hk:t≤k) (c:Face n t→ℕ) :=
 (levels c m).biUnion (s.spare hk)
def config (s:Stock h k t m) (hk:t≤k) (W:Family n t) (c:Face n t→ℕ) :=
 W.map (up h t)∪s.tokens hk c
variable (s:Stock h k t m) (hk:t≤k)
theorem clean_tokens (W:Family n t) (c:Face n t→ℕ):
 Disjoint (s.tokens hk c) (W.map (up h t)) := by
 apply disjoint_left.mpr
 intro e ht he
 obtain ⟨a,_,i⟩ := mem_biUnion.mp ht
 exact disjoint_left.mp (s.spare_old hk _ _) i he
theorem old_move {B:Face n k} (size:(B.val∩U).card≤t) (dis:Disjoint W (covered t {B})):
 Toggle k (U.map (Fin.castLEEmb h)) (s.config hk W c) (s.config hk (W∪covered t {B}) c) := by
 refine ⟨up h k B,?_,?_,?_⟩
 ·rw [up_val,←map_inter,card_map]
  exact size
 ·rw [old_trace]
  exact disjoint_union_left.mpr ⟨(disjoint_map _).mpr dis,s.clean_tokens hk _ _⟩
 rw [config,config,map_union,old_trace,union_right_comm]
theorem next_level {e:Face n t} (room:c e< m):
 levels (c+loadOf {e}) m=insert (e,⟨c e,room⟩) (levels c m) := by
 ext ⟨f,i⟩
 by_cases a:f=e
 ·subst f
  simp [levels,loadOf,Fin.ext_iff]
  omega
 simp [levels,loadOf,a]
theorem store_move {e:Face n t} (out:e∉W) (room:c e< m):
 Toggle k (U.map (Fin.castLEEmb h)) (s.config hk W c)
  (s.config hk (insert e W) (c+loadOf {e})) := by
 let a:Face n t×Fin m := (e,⟨c e,room⟩)
 let B := s.privateBlock hk a
 have mem:up h t e∈covered t {B} :=
  Thin.cover_mem.mpr ⟨B,mem_singleton_self _,subset_union_left⟩
 have eq:covered t {B}={up h t e}∪s.spare hk a := by
  rw [singleton_union]
  exact (insert_erase mem).symm
 have dj:Disjoint (s.tokens hk c) (s.spare hk a) := by
  apply disjoint_left.mpr
  intro f hf b
  obtain ⟨i,hi,q⟩ := mem_biUnion.mp hf
  have ne:i≠a := by
   rintro rfl
   exact Nat.lt_irrefl _ (mem_filter.mp hi).2
  exact disjoint_left.mp (s.spare_apart hk i a ne) q b
 refine ⟨B,?_,?_,?_⟩
 ·have sub:U.map (Fin.castLEEmb h)⊆old h := map_subset_map.mpr (subset_univ _)
  apply (card_le_card (inter_subset_inter (Subset.refl _) sub)).trans
  rw [s.meets_old hk]
  exact (up h t e).property.le
 ·rw [eq,config]
  refine disjoint_union_right.mpr ⟨disjoint_union_left.mpr ⟨?_,?_⟩,
   disjoint_union_left.mpr ⟨(s.spare_old hk _ _).symm,dj⟩⟩
  ·simpa using out
  exact s.clean_tokens hk {e} c |>.mono_right (by simp)
 rw [config,config,eq,map_insert,tokens,tokens,next_level room,biUnion_insert]
 change insert (up h t e) (W.map (up h t))∪(s.spare hk a∪s.tokens hk c)=_
 rw [←singleton_union]
 unfold tokens
 ac_rfl
theorem physical {d:Face n t→ℕ} (walk:Walk k t m U V c W d):
 Moves k t (U.map (Fin.castLEEmb h)) (s.config hk V c) (s.config hk W d) := by
 induction walk with
 | same=>exact .same _
 | back _ ih=>exact .back ih
 | thenStep _ _ a b=>exact .join a b
 | block _ _ _ size dj=>exact .change (s.old_move hk size dj)
 | store _ _ _ out room=>exact .change (s.store_move hk out room)
include s hk in
theorem realise (walk:Walk k t m U ∅ 0 W 0):
 Moves k t (U.map (Fin.castLEEmb h)) ∅ (W.map (up h t)) := by
 simpa [config,tokens,levels] using s.physical hk walk
end Stock
end
end Designs.Signed
end
end
section
section
namespace Designs.Signed
open Finset Pad
open scoped Classical
noncomputable section
variable {n N t k m:ℕ} {h:n≤N} {U:Finset (Fin n)} {c:Face n t→ℕ}
 {V W:Family n t}
open Residual Link
def tile (t:ℕ) (U:Finset (Fin n)):Family n t :=
 univ.filter fun e=>e.val⊆U
theorem tile_map (h:n≤N) (t:ℕ) (U:Finset (Fin n)):
 tile t (U.map (Fin.castLEEmb h))=(tile t U).map (up h t) := by
 ext e
 have inc:U.map (Fin.castLEEmb h)⊆old h := map_subset_map.mpr (subset_univ _)
 constructor
 ·intro a
  have sub := (mem_filter.mp a).2
  obtain ⟨v,rfl⟩ := (old_face h).mp (sub.trans inc)
  exact mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,map_subset_map.mp sub⟩,rfl⟩
 intro a
 obtain ⟨v,hv,rfl⟩ := mem_map.mp a
 exact mem_filter.mpr ⟨mem_univ _,map_subset_map.mpr (mem_filter.mp hv).2⟩
theorem mapped_div (h:n≤N):
 Divisible k (loadOf (W.map (up h t)))↔Divisible k (loadOf W) := by
 rw [dvd_iff,dvd_iff]
 constructor
 ·intro a j lt u
  rw [←degree_up h]
  exact a j lt _
 intro a j lt u
 by_cases p:u.val⊆old h
 ·obtain ⟨e,rfl⟩ := (old_face h).mp p
  rw [degree_up]
  exact a _ lt _
 have z:((W.map (up h t)).filter fun v=>u.val⊆v.val)= ∅ := by
  apply eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨m,inc⟩ := mem_filter.mp hv
  obtain ⟨v,_,rfl⟩ := mem_map.mp m
  exact p (inc.trans (up_old h v))
 rw [degree,z,card_empty]
 exact dvd_zero _
def AllStates (k t:ℕ) (U:Finset (Fin n)) :=
 ∀W⊆tile t U,Divisible k (loadOf W)→Moves k t U ∅ W
theorem all_states (hk:t≤k) (room:k+t≤((univ:Finset (Fin n)) \ U).card):
 ∃N,∃h:n≤N,AllStates k t (U.map (Fin.castLEEmb h)) := by
 obtain ⟨m,b⟩ := walks hk room
 obtain ⟨N,h,⟨s⟩⟩ := allocate n k t m
 refine ⟨N,h,?_⟩
 intro W sub div
 rw [tile_map] at sub
 obtain ⟨V,a,eq⟩ := subset_map_iff.mp sub
 subst W
 apply s.realise hk
 exact b V (mem_filter.mpr ⟨mem_univ _,fun e he=>(mem_filter.mp (a he)).2,
  (mapped_div h).mp div⟩)
theorem tile_degree {u:Face n m} (a:u.val⊆U) (le:m≤t):
 degree (tile t U) u.val=(U.card-m).choose (t-m) := by
 rw [degree,tile,filter_filter]
 simp_rw [and_comm]
 exact interval_card u _ le a
theorem tile_div (h:Admissible U.card k t 1):Divisible k (loadOf (tile t U)) := by
 rw [dvd_iff]
 intro j lt u
 by_cases a:u.val⊆U
 ·rw [tile_degree a lt.le]
  simpa using h j lt
 have z:((tile t U).filter fun e=>u.val⊆e.val)= ∅ := by
  apply eq_empty_of_forall_notMem
  intro e h
  exact a ((mem_filter.mp h).2.trans (mem_filter.mp (mem_filter.mp h).1).2)
 rw [degree,z,card_empty]
 exact dvd_zero _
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
open Reserve Residual
variable {A V W:Family n t} {Q:Family n k}
 {tiles:Finset (Family n t)}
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
open Reserve Residual
variable {A V W:Family n t} {Q:Family n k}
 {tiles:Finset (Family n t)}
variable {B C:Family n t}
open Real
variable {r c l δ:ℝ}
open Signed
variable {m h:ℕ} {H Y:Finset (Fin n)} {T:Family n t}
open Filter Topology
def lower (n t:ℕ) := (univ:Finset (Finset (Fin n))).filter fun s=>s.card<t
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
def place (i:β) (f:Finset β→Prop) (S:Finset β) := f (insert i S)
def value (A:Finset β) (f:Finset β→Prop) (x:ℝ) :=
 exp (A.card*x)*pr A (tick x) f
theorem tick_pos (h:0≤x):0≤tick x := sub_nonneg.mpr
 (exp_le_one_iff.mpr (by linarith))
theorem tick_le (x:ℝ):tick x≤1 := sub_le_self _ (exp_pos _).le
theorem tick_small (x:ℝ):tick x≤x := by unfold tick;linarith [add_one_le_exp (-x)]
theorem tick_large (h:0≤x) (s:x≤1):x/2≤tick x := by
 have pos := exp_pos x
 rw [tick,exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ pos]
 nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp x) (show 0≤1-x/2 by linarith)]
omit [DecidableEq β] in
theorem value_pos (A:Finset β) (f:Finset β→Prop) (h:0≤x):
 0≤value A f x := mul_nonneg (exp_pos _).le (pr_nonneg (tick_pos h) (tick_le _) _ _)
theorem value_insert (m:i∉A) (f:Finset β→Prop) (x:ℝ):
 value (insert i A) f x=value A f x+(exp x-1)*value A (place i f) x := by
 rw [value,value,value,pr_insert m,card_insert_of_notMem m,Nat.cast_add,Nat.cast_one,
  add_mul,one_mul,exp_add,tick,exp_neg]
 unfold place
 field_simp
 ring
theorem start (A:Finset β) (f:Finset β→Prop):
 value A f 0=bit (f ∅) := by
 induction A using Finset.induction_on with
 | empty=>simp [value,bit]
 | @insert i A m ih=>simp [value_insert m,ih]
theorem value_deriv (A:Finset β) (f:Finset β→Prop) (x:ℝ):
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
    funext (value_insert m f)
   rw [eq,sum_insert m,value_insert m,same]
   have e (j):value (insert i A) (place j f) x=
    value A (place j f) x+(exp x-1)*value A (place j (place i f)) x := by
    rw [value_insert m,comm]
   simp_rw [e]
   rw [sum_add_distrib,←mul_sum]
   have d := (ih f).add (((Real.hasDerivAt_exp x).sub_const 1).mul (ih (place i f)))
   refine HasDerivAt.congr_deriv (f := fun z=>value A f z+(exp z-1)*value A (place i f) z) d ?_
   ring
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
namespace Designs.Poisson
open Finset Real Filter Topology Draw
open scoped BigOperators Classical
noncomputable section
variable {α β:Type} [DecidableEq β] {A B:Finset β} {i:β}
 {f g:Finset β→Prop} {x u p R:ℝ} {m:ℕ}
def Down (f:Finset β→Prop) := ∀⦃S T⦄,S⊆T→f T→f S
theorem Down.next (d:Down f) (i:β):Down (place i f) :=
 fun _ _ s=>d (insert_subset_insert i s)
variable [Fintype α] [Nonempty α]
def occupied (v:α→β) (x:Fin m→α) := univ.image fun i=>v (x i)
def miss (v:α→β) (m:ℕ) (f:Finset β→Prop) :=
 Draw.chance fun y:Fin m→α=>f (occupied v y)
omit [Fintype α] [Nonempty α] in
theorem occ_cons (v:α→β) (a:α) (y:Fin m→α):
 occupied v (Fin.cons a y:Fin (m+1)→α)=insert (v a) (occupied v y) := by
 ext i
 simp only [occupied,mem_image,mem_univ,true_and,mem_insert]
 constructor
 ·rintro ⟨j,e⟩
  cases j using Fin.cases with
  | zero=>exact Or.inl (by simpa using e.symm)
  | succ j=>exact Or.inr ⟨j,by simpa using e⟩
 rintro (rfl|⟨j,rfl⟩)
 ·exact ⟨0,by simp⟩
 exact ⟨j.succ,by simp⟩
omit [Nonempty α] in
theorem miss_next (v:α→β) (m:ℕ) (f:Finset β→Prop):
 miss v (m+1) f=𝔼 a,miss v m (place (v a) f) := by
 let e:α×(Fin m→α) ≃ (Fin (m+1)→α) := Fin.consEquiv fun _=>α
 have h := Fintype.expect_equiv e
  (fun z=>bit (place (v z.1) f (occupied v z.2)))
  (fun y=>bit (f (occupied v y))) (fun z=>by
    change _=bit (f (occupied v (Fin.cons z.1 z.2:Fin (m+1)→α)))
    rw [occ_cons];rfl)
 rw [←univ_product_univ,expect_product] at h
 exact h.symm
theorem miss_sum (v:α ↪ β) (m:ℕ) (f:Finset β→Prop):
 ∑i∈univ.image v,miss v m (place i f)=
  ((univ.image v).card:ℝ)*miss v (m+1) f := by
 rw [sum_image v.injective.injOn,card_image_of_injective _ v.injective,card_univ,
  miss_next,Fintype.expect_eq_sum_div_card]
 have h:(0:ℝ)<Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
 rw [mul_div_cancel₀ _ h.ne']
theorem down_zero (d:Down f) (v:α→β) (m:ℕ):
 miss v m f≤bit (f ∅) := by
 apply expect_le univ_nonempty
 exact fun _ _=>bit_mono (d (empty_subset _))
theorem miss_le (v:α→β) (m:ℕ) (f:Finset β→Prop):miss v m f≤1 :=
 Draw.chance_le _
end
end Designs.Poisson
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
def extra (N m:ℕ) (R x:ℝ) := (R⁻¹)^m*exp (R*N*x)
theorem extra_step (N m:ℕ) (hp:0<R) (x:ℝ):
 HasDerivAt (extra N (m+1) R) (N*extra N m R x) x := by
 have h := ((((hasDerivAt_id' x).const_mul (R*N)).exp).const_mul ((R⁻¹)^(m+1)))
 refine HasDerivAt.congr_deriv (f := extra N (m+1) R) h ?_
 unfold extra
 rw [pow_succ]
 field_simp
variable [Fintype α] [Nonempty α]
def slack (v:α ↪ β) (m:ℕ) (R:ℝ) (f:Finset β→Prop) (x:ℝ) :=
 value (univ.image v) f x+extra (univ.image v).card m R x -
  exp ((univ.image v).card*x)*miss v m f
theorem step (v:α ↪ β) (m:ℕ) (hp:0<R) (f:Finset β→Prop) (x:ℝ):
 HasDerivAt (slack v (m+1) R f)
  (∑i∈univ.image v,slack v m R (place i f) x) x := by
 let S := univ.image v
 have e := ((hasDerivAt_id' x).const_mul (S.card:ℝ)).exp
 have h := ((value_deriv S f x).add (extra_step S.card m hp x)).sub
  (e.mul_const (miss v (m+1) f))
 refine HasDerivAt.congr_deriv (f := slack v (m+1) R f) h ?_
 unfold slack
 rw [sum_sub_distrib,sum_add_distrib,←mul_sum,miss_sum,sum_const,nsmul_eq_mul]
 unfold S
 ring
theorem nonneg (v:α ↪ β) (r:1≤R) (m:ℕ) (d:Down f) (z:0≤x):
 0≤ slack v m R f x := by
 have rp:0<R := by linarith
 induction m generalizing f x with
 | zero=>
   have le:exp ((univ.image v).card*x)≤extra (univ.image v).card 0 R x := by
    rw [extra,pow_zero,one_mul,exp_le_exp]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) r) z
   exact sub_nonneg.mpr ((mul_le_of_le_one_right (exp_pos _).le (miss_le _ _ _)).trans
    (le.trans (le_add_of_nonneg_left (value_pos _ _ z))))
 | succ m ih=>
   have grow:MonotoneOn (slack v (m+1) R f) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
     (fun y _=>(step v m rp f y).continuousAt.continuousWithinAt)
     (fun y _=>(step v m rp f y).hasDerivWithinAt)
    exact fun y hy=>sum_nonneg fun i _=>ih (d.next i) (interior_subset hy)
   apply le_trans _ (grow (Set.mem_Ici.mpr (le_refl (0:ℝ))) z z)
   rw [slack,start,mul_zero,exp_zero,one_mul]
   have pos:0≤extra (univ.image v).card (m+1) R 0 := by unfold extra;positivity
   linarith [down_zero d v (m+1)]
theorem one_row (v:α ↪ β) (r:1≤R) (m:ℕ) (d:Down f) (z:0≤x):
 miss v m f≤pr (univ.image v) (tick x) f+extra (Fintype.card α) m R x := by
 have h := nonneg v r m d z
 rw [slack,value,sub_nonneg] at h
 rw [←card_univ,←card_image_of_injective _ v.injective]
 apply (mul_le_mul_iff_right₀ (exp_pos ((univ.image v).card*x))).mp
 rw [mul_add]
 apply h.trans
 apply add_le_add le_rfl
 have rp:0<R := by linarith
 exact le_mul_of_one_le_left (by unfold extra;positivity)
  (one_le_exp_iff.mpr (by positivity))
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
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
open Coin Poisson
variable {f g:Finset α→Prop} {q:ℝ}
theorem mean_eq {u v:Finset α→ℝ} (eq:∀S⊆A,u S=v S):
 mean A p u=mean A p v :=
 sum_congr rfl fun S m=>congrArg (_* ·) (eq S (mem_powerset.mp m))
theorem thin (A:Finset α) (p q:ℝ) (f:Finset α→Prop):
 mean A p (fun S=>pr S q f)=pr A (p*q) f := by
 induction A using Finset.induction_on generalizing f with
 | empty=>simp [mean,atom]
 | @insert x A no ih=>
   have h:mean A p (fun S=>pr (insert x S) q f)=
    mean A p (fun S=>(1-q)*pr S q f+q*pr S q (place x f)) := by
    apply mean_eq
    intro S sub
    exact pr_insert (fun h=>no (sub h)) _ _
   rw [insert_mean no,h,Coin.plus,Coin.linear,Coin.linear,ih,ih,pr_insert no]
   unfold place
   ring
theorem bad_marks (hp:0≤p) (hs:p≤1) (hq:0≤q) (qs:q≤1)
 (A:Finset α) (f:Finset α→Prop) (d:ℝ):
 d*pr A p (fun S=>d<pr S q f)≤pr A (p*q) f := by
 rw [←thin,←indicator,←linear]
 apply Coin.mono hp hs
 intro S _
 split
 next h=>simpa using h.le
 rw [mul_zero]
 exact pr_nonneg hq qs _ _
theorem down_rate (hp:0≤p) (le:p≤q) (hq:q≤1) (A:Finset α)
 (down:Down f):pr A q f≤pr A p f := by
 by_cases b:q=0
 ·rw [show p=q by linarith]
 have h := lt_of_le_of_ne (hp.trans le) (Ne.symm b)
 conv_rhs=>rw [←mul_div_cancel₀ p b,←thin]
 rw [←indicator A q]
 apply Coin.mono h.le hq
 intro S _
 split
 next yes=>
  have eq := pr_congr (A := S) (p := p/q) (f := f) (g := fun _=>True)
   (fun _ sub=>iff_true_intro (down sub yes))
  rw [eq,pr_true]
 exact pr_nonneg (by positivity) ((div_le_one h).mpr le) _ _
theorem up_rate (hp:0≤p) (le:p≤q) (hq:q≤1) (A:Finset α)
 (up:Monotone f):pr A p f≤pr A q f := by
 have d:Down (fun X=>¬f X) := fun _ _ s h m=>h (up s m)
 have b := down_rate hp le hq A d
 rw [pr_compl,pr_compl] at b
 linarith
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
open Poisson
variable {β:Type} [DecidableEq β] {f:Finset β→Prop} {x:ℝ}
theorem map_trial (v:α ↪ β) (A:Finset α) (p:ℝ) (f:Finset β→Prop):
 pr (A.map v) p f=pr A p (fun Y=>f (Y.map v)) := by
 induction A using Finset.induction_on generalizing f with
 | empty=>by_cases h:f ∅ <;>simp [h]
 | @insert i A m ih=>
   have no:v i∉A.map v := by simpa
   rw [map_insert,pr_insert no,pr_insert m,ih,ih]
   simp only [map_insert]
theorem down_union (hp:0≤p) (hs:p≤1) (down:Down f) (A D:Finset β):
 pr (A∪D) p f≤pr D p f := by
 induction A using Finset.induction_on with
 | empty=>simp
 | @insert x A m ih=>
   rw [insert_union]
   by_cases b:x∈A∪D
   ·rwa [insert_eq_of_mem b]
   rw [pr_insert b]
   have le:pr (A∪D) p (fun Y=>f (insert x Y))≤pr (A∪D) p f :=
    pr_mono hp hs fun Y _=>down (subset_insert x Y)
   linarith only [ih,mul_le_mul_of_nonneg_left le hp]
def findSample (v:α ↪ β) (F:Finset α→Prop) (D:Finset β) :=
 ∃S:Finset α,S.map v⊆D∧F S
theorem subsample [Fintype α] [Fintype β] [Nonempty β]
 (v:α ↪ β) (F:Finset α→Prop) (m:ℕ)
 (hp:0≤p) (le:p≤tick x) (xp:0≤x):
 Draw.chance (fun y:Fin m→β=>¬findSample v F (univ.image y))≤
  pr univ p (fun S=>¬F S)+extra (Fintype.card β) m 2 x := by
 let fail := fun D=>¬findSample v F D
 have down:Down fail := fun _ _ sub h ⟨S,i,a⟩=>h ⟨S,i.trans sub,a⟩
 have l := one_row (Function.Embedding.refl β) (by norm_num:(1:ℝ)≤2) m down xp
 have eq:(univ:Finset β).image (Function.Embedding.refl β)=univ := by
  ext;simp
 rw [eq] at l
 apply l.trans
 apply add_le_add_left
 apply le_trans (down_rate hp le (tick_le _) _ down)
 have b := down_union hp (le.trans (tick_le _)) down univ (univ.map v)
 rw [union_eq_left.mpr (subset_univ _),map_trial] at b
 exact b.trans (pr_mono hp (le.trans (tick_le _)) fun S _ h m=>h ⟨S,Subset.refl _,m⟩)
end
end Designs.Pattern
end
end
section
section
namespace Designs.Signed
open Finset Pad
open scoped Classical
noncomputable section
variable {n N t k m:ℕ} {h:n≤N} {U:Finset (Fin n)} {c:Face n t→ℕ}
 {V W:Family n t}
open Residual Words
abbrev Vertex (k t:ℕ) (U:Finset (Fin n)) :=
 {V:Family n t // Moves k t U ∅ V}
noncomputable instance vertexFintype (k t:ℕ) (U:Finset (Fin n)):
 Fintype (Vertex k t U) := Fintype.ofFinite _
def edges (k t:ℕ) (U:Finset (Fin n)):Finset (Vertex k t U×Vertex k t U) :=
 univ.filter fun e=>Toggle k U e.1.val e.2.val
theorem Moves.invariant {P:Family n t→Prop}
 (f:∀A B,Toggle k U A B→(P A↔P B)) (h:Moves k t U V W):P V↔P W := by
 induction h with
 | same=>exact Iff.rfl
 | join _ _ a b=>exact a.trans b
 | back _ a=>exact a.symm
 | change a=>exact f _ _ a
theorem graph_connected (k t:ℕ) (U:Finset (Fin n)):Connected (edges k t U) := by
 intro A ne proper
 by_contra no
 let P := fun V:Family n t=>∃v∈A,v.val=V
 have inv (V W:Family n t) (b:Toggle k U V W):P V↔P W := by
  constructor
  ·rintro ⟨v,hv,rfl⟩
   let w:Vertex k t U := ⟨W,.join v.property (.change b)⟩
   by_cases a:w∈A
   ·exact ⟨w,a,rfl⟩
   exact False.elim (no ⟨(v,w),mem_filter.mpr ⟨mem_univ _,b⟩,Or.inl ⟨hv,a⟩⟩)
  rintro ⟨w,hw,rfl⟩
  let v:Vertex k t U := ⟨V,.join w.property (.back (.change b))⟩
  by_cases a:v∈A
  ·exact ⟨v,a,rfl⟩
  exact False.elim (no ⟨(v,w),mem_filter.mpr ⟨mem_univ _,b⟩,Or.inr ⟨hw,a⟩⟩)
 obtain ⟨v,hv⟩ := ne
 have all:P ∅ := (v.property.invariant inv).mpr ⟨v,hv,rfl⟩
 apply proper
 apply eq_univ_of_forall
 intro w
 obtain ⟨z,hz,eq⟩ := (w.property.invariant inv).mp all
 exact (show z=w from Subtype.ext eq)▸hz
def mask (v:Vertex k t U) := univ \ v.val
theorem state_vertex (a:AllStates k t U) (s:W⊆tile t U) (d:Divisible k (loadOf W)):
 ∃v:Vertex k t U,mask v=univ \ W :=
 ⟨⟨W,a W s d⟩,rfl⟩
theorem vertices_many (a:AllStates k t U) (h:Admissible U.card k t 1)
 (size:t≤U.card):2≤Fintype.card (Vertex k t U) := by
 have p:0<(tile t U).card := by rw [tile_size];exact Nat.choose_pos size
 apply Fintype.one_lt_card_iff_nontrivial.mpr
 refine ⟨⟨⟨∅,.same _⟩,⟨tile t U,a _ (Subset.refl _) (tile_div h)⟩,?_⟩⟩
 intro eq
 exact (card_pos.mp p).ne_empty (congrArg Subtype.val eq.symm)
theorem witness {e:Vertex k t U×Vertex k t U} (a:e∈edges k t U):
 ∃B:Face n k,(B.val∩U).card≤t∧
  Disjoint (mask e.2) (covered t {B})∧mask e.1=mask e.2∪covered t {B} := by
 obtain ⟨B,h,dj,eq⟩ := (mem_filter.mp a).2
 refine ⟨B,h,?_,?_⟩
 ·rw [mask,eq]
  exact sdiff_disjoint.mono_right subset_union_right
 rw [mask,mask,eq]
 ext f
 by_cases hf:f∈covered t {B}
 ·simp [hf,disjoint_right.mp dj hf]
 simp [hf]
theorem cap (hk:t≤k) (size:k≤ m) (adm:Admissible m k t 1):
 ∃N,∃H:Finset (Fin N),H.card=m∧AllStates k t H∧
  Connected (edges k t H)∧2≤Fintype.card (Vertex k t H) := by
 let z := m+(k+t)
 obtain ⟨H,_,eq⟩ := exists_subset_card_eq
  (show m≤(univ:Finset (Fin z)).card by simp [z])
 have room:k+t≤((univ:Finset (Fin z)) \ H).card := by
  rw [card_sdiff_of_subset (subset_univ _),eq,card_univ,Fintype.card_fin]
  unfold z
  omega
 obtain ⟨N,h,a⟩ := all_states hk room
 have b:(H.map (Fin.castLEEmb h)).card=m := by rw [card_map,eq]
 exact ⟨N,_,b,a,graph_connected _ _ _,vertices_many a (by rwa [b]) (by omega)⟩
end
end Designs.Signed
end
end
section
section
namespace Designs.Signed
open Finset Pad
open scoped Classical
noncomputable section
variable {n N t k m:ℕ} {h:n≤N} {U:Finset (Fin n)} {c:Face n t→ℕ}
 {V W:Family n t}
open Residual Words
def place (f:Fin n ↪ Fin N) (k:ℕ):Face n k ↪ Face N k where
 toFun T := ⟨T.val.map f,by rw [card_map,T.property]⟩
 inj' := fun _ _ eq=>Subtype.ext (map_inj.mp (congrArg Subtype.val eq))
theorem placement_div (f:Fin n ↪ Fin N) (a:Divisible k (loadOf (W.map (place f t)))):
 Divisible k (loadOf W) := by
 rw [Link.dvd_iff] at a ⊢
 intro j lt u
 have h := a j lt (place f j u)
 have eq:degree (W.map (place f t)) (place f j u).val=degree W u.val := by
  rw [degree,degree,filter_map,card_map]
  congr 1
  exact filter_congr fun _ _=>map_subset_map
 rwa [eq] at h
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
theorem place_trace (f:Fin n ↪ Fin N) (t:ℕ) (B:Face n k):
 covered t {place f k B}=(covered t {B}).map (place f t) := by
 have a {z:ℕ} (T:Face z k):covered t {T}=tile t T.val := by
  ext e
  simp [Thin.cover_mem,tile]
 rw [a,a]
 exact place_tile f t B.val
def Roles (aux:Vertex k t U×Vertex k t U→Face n k) :=
 ∀e∈edges k t U,((aux e).val∩U).card≤t∧
  Disjoint (mask e.2) (covered t {aux e})∧mask e.1=mask e.2∪covered t {aux e}
theorem roles (size:k≤U.card):
 ∃aux:Vertex k t U×Vertex k t U→Face n k,Roles aux := by
 obtain ⟨A,_,a⟩ := exists_subset_card_eq size
 have each (e:Vertex k t U×Vertex k t U):∃B:Face n k,e∈edges k t U→
  (B.val∩U).card≤t∧Disjoint (mask e.2) (covered t {B})∧
    mask e.1=mask e.2∪covered t {B} := by
  by_cases h:e∈edges k t U
  ·obtain ⟨B,b⟩ := witness h
   exact ⟨B,fun _=>b⟩
  exact ⟨⟨A,a⟩,fun m=>False.elim (h m)⟩
 exact Classical.axiomOfChoice each
variable {ι:Type} {aux:Vertex k t U×Vertex k t U→Face n k}
 {F:Family N k} {f:ι→(Fin n ↪ Fin N)}
def placed (f:ι→(Fin n ↪ Fin N)) (t:ℕ) (i:ι) :=
 (univ:Family n t).map (place (f i) t)
def placedMask (f:ι→(Fin n ↪ Fin N)) (k t:ℕ) (U:Finset (Fin n))
    (i:ι) (v:Vertex k t U) := (mask v).map (place (f i) t)
def layout (all:AllStates k t U) (role:Roles aux)
    (apart:∀i j,i≠j→Disjoint (placed f t i) (placed f t j))
    (clean:∀i e,e∈edges k t U→place (f i) k (aux e)∉F):
    Layout (edges k t U) F (placedMask f k t U) where
 part := placed f t
 tile i := (tile t U).map (place (f i) t)
 aux i e := place (f i) k (aux e)
 fixedRows i e := placedMask f k t U i e.2
 apart := apart
 sub _ := map_subset_map.mpr (subset_univ _)
 state := by
  intro i W sub div
  obtain ⟨V,a,rfl⟩ := subset_map_iff.mp sub
  obtain ⟨v,eq⟩ := state_vertex all a (placement_div _ div)
  exact ⟨v,by rw [placedMask,eq,Finset.map_sdiff];rfl⟩
 clean := clean
 trace := by
  intro i e _
  rw [place_trace]
  exact map_subset_map.mpr (subset_univ _)
 common := fun _ _ _=>map_subset_map.mpr (subset_univ _)
 split := by
  intro i e he
  rw [place_trace]
  exact (disjoint_map _).mpr (role _ he).2.1
 change := by
  intro i e he a h
  rcases h with rfl | rfl
  ·right
   rw [placedMask,(role _ he).2.2,map_union,place_trace]
   rfl
  exact Or.inl rfl
end
end Designs.Signed
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Words Residual Signed Real
variable {κ M D C H q a:ℕ} {F:Family n k} {G:Family n t}
 {U:Finset (Fin w)} {z:Tape n m w}
def Offers (D q H a:ℕ) (U:Finset (Fin w)) (G:Family n t) (F:Family n k)
    (R:Finset (Family n t)→Family n t→Prop) (s:Finset (Fin w ↪ Fin n)) :=
 let f: ↥s→(Fin w ↪ Fin n) := Subtype.val
 (∀i j,i≠j→Disjoint (placed f t i) (placed f t j))∧
   (∀i B,place (f i) k B∉F)∧
   ∃W⊆G,D*delta (t-1) W≤n∧
   ∃σ:ℝ,0<σ∧σ≤1∧
    SpreadSupply t q H (Rich (placedMask f k t U) W F σ a)∧
    exp (-(σ^2*Fintype.card ↥s))<
     pr univ (1/Fintype.card (Vertex k t U)) (Prunable
      (fun i=>(tile t U).map (place (f i) t)) σ R)
def Supplied (D q H a:ℕ) (U:Finset (Fin w)) (G:Family n t) (F:Family n k)
    (R:Finset (Family n t)→Family n t→Prop) (z:Tape n m w) :=
 ∃(s:Finset (Fin w ↪ Fin n)) (pos: ↥s ↪ Fin m),
  (∀i j,i.val j=z (pos i,j))∧Offers D q H a U G F R s
end
end Designs.Trials
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real
variable {D q H a:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x:ℝ}
def entries (w n:ℕ):(Fin w ↪ Fin n) ↪ (Fin w→Fin n) :=
 ⟨fun f=>f,fun _ _ e=>Function.Embedding.ext (congrFun e)⟩
def Succeeds (D q H a:ℕ) (U:Finset (Fin w)) (G:Family n t) (F:Family n k)
    (R:Finset (Family n t)→Family n t→Prop) (X:Finset (Fin w ↪ Fin n)) :=
 ∃S⊆X,Offers D q H a U G F R S
theorem read_positions {y:Fin m→Fin w→Fin n}
 (h:findSample (entries w n) (Succeeds D q H a U G F R) (univ.image y)):
 Supplied D q H a U G F R (Function.uncurry y) := by
 obtain ⟨X,sub,S,s,ok⟩ := h
 have read (i: ↥S):∃j,y j=i.val := by
  obtain ⟨j,_,e⟩ := mem_image.mp (sub (mem_map.mpr ⟨i.val,s i.property,rfl⟩))
  exact ⟨j,e⟩
 choose index eq using read
 have inj:Function.Injective index := fun i j b=>Subtype.ext
  ((entries w n).injective ((eq i).symm.trans ((congrArg y b).trans (eq j))))
 exact ⟨S,⟨index,inj⟩,fun i j=>(congrFun (eq i) j).symm,ok⟩
theorem half_of_chance {α β:Type} [Fintype α] [Fintype β] [Nonempty α]
 (e:α ≃ β) (f:α→Prop) (g:β→Prop) (ok:∀i,f i→ g (e i))
 (low:Draw.chance (fun i=>¬f i)≤1/2):
 Fintype.card β≤2*(univ.filter g).card := by
 have num:0<(Fintype.card α:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
 rw [Draw.chance_card,div_le_iff₀ num] at low
 have bad:2*(univ.filter (fun i=>¬f i)).card≤Fintype.card α := by
  exact_mod_cast (show 2*((univ.filter (fun i=>¬f i)).card:ℝ)≤Fintype.card α by linarith)
 have sum := card_filter_add_card_filter_not f (s := univ)
 rw [card_univ] at sum
 have le:(univ.filter f).card≤(univ.filter g).card :=
  card_le_card_of_injOn e (fun i h=>mem_filter.mpr ⟨mem_univ _,ok _ (mem_filter.mp h).2⟩)
   e.injective.injOn
 rw [←Fintype.card_congr e]
 omega
theorem tape_transfer (hn:1≤n) (hp:0≤p) (small:p≤tick x) (xp:0≤x)
 (cost:extra (n^w) m 2 x≤1/4)
 (risk:pr univ p (fun X=>¬Succeeds D q H a U G F R X)≤1/4):
 Fintype.card (Tape n m w)≤2*(univ.filter (Supplied (m := m) D q H a U G F R)).card := by
 let:Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
 have b := subsample (entries w n) (Succeeds D q H a U G F R) m hp small xp
 rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at b
 exact half_of_chance (Equiv.curry (Fin m) (Fin w) (Fin n)).symm _ _
  (fun _=>read_positions) (b.trans (by linarith))
end
end Designs.Trials
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
theorem extra_le {N:ℕ} (small:8*N*x≤(m:ℝ)) (big:16≤ m):
 extra N m 2 x≤1/4 := by
 have h := add_one_le_exp (-log 2)
 rw [exp_neg,exp_log (by norm_num:(0:ℝ)<2)] at h
 have l:1/2≤log 2 := by linarith
 have ml := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg m:(0:ℝ)≤_)
 have eq:(2:ℝ)⁻¹^m=exp (m*(-log 2)) := by
  rw [exp_nat_mul,exp_neg,exp_log (by norm_num:(0:ℝ)<2)]
 have b:(16:ℝ)≤ m := by exact_mod_cast big
 rw [extra,eq,←exp_add]
 apply le_trans (exp_le_exp.mpr
  (show m*(-log 2)+2*N*x≤ -(3:ℝ) by linarith))
 rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
 linarith [add_one_le_exp 3]
theorem mult_lower (hn:2*w≤n) (m:t≤U.card):
 n^w≤2^w*n^t*multiplicity n t U := by
 have le:U.card≤w := by simpa using card_le_univ U
 have r := Nat.pow_sub_le_descFactorial n w
 have z:n^w≤2^w*n.descFactorial w := by
  apply le_trans _ (Nat.mul_le_mul_left _ r)
  rw [←mul_pow]
  exact Nat.pow_le_pow_left (by omega) _
 rw [mul_assoc]
 apply z.trans
 apply Nat.mul_le_mul_left
 apply (Nat.le_mul_of_pos_right _ (Nat.choose_pos m)).trans
 rw [←multiplicity_count (by omega)]
 exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
theorem draw_count (ht:1≤t) (hn:32*(b+1)≤n):
 ∃m,b*m≤n^t∧16≤ m∧n^t≤2*(b+1)*m := by
 let m := n^t/(b+1)
 have low:32*(b+1)≤n^t := hn.trans (Nat.le_self_pow (by omega) n)
 have large:32≤ m := (Nat.le_div_iff_mul_le (by omega:0<b+1)).mpr low
 refine ⟨m,(Nat.mul_le_mul_right _ (Nat.le_succ b)).trans (Nat.mul_div_le _ _),by omega,?_⟩
 have h:n^t<(b+1)*(m+1) := Nat.lt_mul_div_succ _ (by omega)
 exact h.le.trans (by rw [show 2*(b+1)*m=(b+1)*(2*m) by ring]
                      exact Nat.mul_le_mul_left _ (by omega))
def sampleRate (n t:ℕ) (U:Finset (Fin w)) (s θ:ℝ) :=
 rate n t U s/θ
theorem sample_rate_le (sp:0≤ s) (tp:0<θ) (le:2*s≤θ)
 (hn:w≤n) (m:t≤U.card):
 sampleRate n t U s θ≤tick (2*s/θ/multiplicity n t U) := by
 have z:(1:ℝ)≤ multiplicity n t U := by
  exact_mod_cast (show 1≤ multiplicity n t U from multiplicity_pos hn m)
 have small:2*s/θ/multiplicity n t U≤1 :=
  (div_le_one (by linarith:(0:ℝ)< multiplicity n t U)).mpr ((div_le_one tp).mpr le |>.trans z)
 apply le_trans _ (tick_large (by positivity) small)
 unfold sampleRate rate
 apply (div_le_div_of_nonneg_right (tick_small _) tp.le).trans_eq
 ring
end
end Designs.Trials
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
def Affordable (b w:ℕ) (θ s:ℝ) :=
 2*s≤θ∧32*(2:ℝ)^w*(b+1)*s≤θ
theorem affordable_pos (b w:ℕ) (tp:0<θ):
 ∃s₀:ℝ,0<s₀∧∀s≤ s₀,Affordable b w θ s := by
 refine ⟨min (θ/2) (θ/(32*2^w*(b+1))),by positivity,?_⟩
 intro s h
 obtain ⟨x,y⟩ := le_min_iff.mp h
 exact ⟨by linarith,(le_div_iff₀' (by positivity)).mp y⟩
theorem bernoulli_trials (ht:1≤t) (size:t≤U.card) (hn:2*w≤n)
 (big:32*(b+1)≤n) (tp:0<θ) (sp:0<s) (pay:Affordable b w θ s)
 (ok:pr univ (sampleRate n t U s θ)
   (fun X=>¬Succeeds D q H a U G F R X)≤1/4):
 ∃m:ℕ,b*m≤n^t∧Fintype.card (Tape n m w)≤
   2*(univ.filter (Supplied (m := m) D q H a U G F R)).card := by
 obtain ⟨m,low,large,cost⟩ := draw_count ht big
 let L := multiplicity n t U
 have pos:0<(L:ℝ) := Nat.cast_pos.mpr (multiplicity_pos (by omega) size)
 have max:((n^w:ℕ):ℝ)≤2^w*(2*((b:ℝ)+1)*m)*L := by
  exact_mod_cast (mult_lower hn size).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cost))
 have price:8*((n^w:ℕ):ℝ)*(2*s/θ/L)≤ m := by
  calc
   _≤8*(2^w*(2*((b:ℝ)+1)*m)*L)*(2*s/θ/L) := by gcongr
   _=(32*2^w*((b:ℝ)+1)*s/θ)*m := by field_simp;ring
   _≤_ := mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one tp).mpr pay.2)
 have hp := div_nonneg (rate_nonneg n t U sp.le) tp.le
 exact ⟨m,low,tape_transfer (by omega) hp (sample_rate_le sp.le tp pay.1 (by omega) size)
  (by positivity) (extra_le price large) ok⟩
theorem mark_transfer (m:t≤U.card) (tp:0<θ) (ts:θ≤1) (sp:0<s)
 (aff:2*s≤θ) (hn:w≤n) (bad:Finset (Fin w ↪ Fin n)→Prop) (δ:ℝ):
 δ*pr univ (sampleRate n t U s θ) (fun S=>δ<pr S θ bad)≤
  pr univ (rate n t U s) bad := by
 have b := bad_marks (div_nonneg (rate_nonneg n t U sp.le) tp.le)
  ((sample_rate_le sp.le tp aff hn m).trans (tick_le _)) tp.le ts univ bad δ
 rw [div_mul_cancel₀ _ tp.ne'] at b
 exact b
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
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
open Signed Residual
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
def absent (j:ℕ) (Y:Finset (Finset (Fin n))) :=
 univ.filter fun e:Face n j=>e.val∉Y
theorem missing_bound {Y:Finset (Finset (Fin n))} (zero: ∅ ∈Y)
 (ext:∀S∈Y,S.card<t→
   E*(univ.filter fun x:Fin n=>x∈S∨insert x S∉Y).card≤n)
 (j:ℕ) (le:j≤t):E*(absent j Y).card≤j*n^j := by
 induction j with
 | zero=>
   have eq:absent 0 Y= ∅ := by
    apply eq_empty_of_forall_notMem
    intro e m
    exact (mem_filter.mp m).2 (by rw [card_eq_zero.mp e.property];exact zero)
   simp [eq]
 | succ j ih=>
   let bad (e:Face n j) := univ.filter fun x:Fin n=>x∈e.val∨insert x e.val∉Y
   let grow (e:Face n j) := (bad e).image fun x=>insert x e.val
   have cover:(absent (j+1) Y).card≤(univ.biUnion grow).card := by
    apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ e=>Subtype.ext e)
    intro f m
    obtain ⟨x,i⟩ := card_pos.mp (show 0<f.val.card by rw [f.property];omega)
    let e := remove f i
    have z:insert x e.val=f.val := insert_erase i
    exact mem_biUnion.mpr ⟨e,mem_univ _,mem_image.mpr
     ⟨x,mem_filter.mpr ⟨mem_univ _,.inr (by rw [z];exact (mem_filter.mp m).2)⟩,z⟩⟩
   have per (e:Face n j) (_:e∈univ):
    E*(grow e).card≤(if e.val∉Y then E*n else 0)+n := by
    apply (Nat.mul_le_mul_left _ card_image_le).trans
    split
    ·have c:(bad e).card≤n := by simpa using card_le_univ (bad e)
     exact (Nat.mul_le_mul_left E c).trans (Nat.le_add_right _ _)
    next h=>
     rw [zero_add]
     exact ext _ (not_not.mp h) (by rw [e.property];omega)
   apply (Nat.mul_le_mul_left _ (cover.trans card_biUnion_le)).trans
   rw [mul_sum]
   apply (sum_le_sum per).trans
   rw [sum_add_distrib,←sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,
    card_univ,face_count,N]
   have c := ih (by omega)
   unfold absent at c
   rw [mul_left_comm,←mul_assoc]
   apply (Nat.add_le_add (Nat.mul_le_mul_right n c)
    (Nat.mul_le_mul_right n (Nat.choose_le_pow _ _))).trans_eq
   ring
theorem outside_count (host:Dense E G):E*(univ \ G).card≤t*n^t := by
 obtain ⟨Y,zero,_,rows,ext⟩ := host
 have eq:univ \ G=absent t Y := by
  ext e
  simp [absent,rows]
 rw [eq]
 exact missing_bound zero ext _ le_rfl
theorem forbidden_count (ht:t≤k) (few:E*delta t F≤B n k t):
 E*F.card≤n^k := by
 have h := lower_degree F (⟨∅,rfl⟩:Face n 0) (Nat.zero_le t) ht
 have count:F.card≤n^t*delta t F := by simpa [degree] using h
 have b:B n k t≤n^(k-t) :=
  (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
 apply (Nat.mul_le_mul_left _ count).trans
 rw [mul_left_comm]
 exact (Nat.mul_le_mul_left _ (few.trans b)).trans_eq (by rw [←pow_add,Nat.add_sub_of_le ht])
end
end Designs.Trials
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
open Signed Residual
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
def copies (t:ℕ) (f:Fin w ↪ Fin n) := tile t (points univ f)
theorem copies_eq (t:ℕ) (f:Fin w ↪ Fin n):
 copies t f=(univ:Family w t).map (place f t) := by
 rw [copies,points,place_tile,show tile t (univ:Finset (Fin w))=univ by
  ext;simp [tile]]
def throughSome (w:ℕ) (G:Family n t) :=
 G.biUnion fun e=>containing (univ:Finset (Fin w)) e.val
theorem through_iff {f:Fin w ↪ Fin n}:
 f∈throughSome w G↔∃e∈G,e∈copies t f := by
 simp [throughSome,containing,sites,copies,tile]
theorem through_count (w:ℕ) (G:Family n t):
 (throughSome w G).card≤G.card*multiplicity n t (univ:Finset (Fin w)) := by
 apply card_biUnion_le.trans
 rw [←Nat.nsmul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>(multiplicity_eq _ i.property).ge
def widthCost (w:ℕ) := 2^w*w.factorial*2^w
theorem multiplicity_upper (hn:2*w≤n) (le:t≤w):
 n^t*multiplicity n t (univ:Finset (Fin w))≤widthCost w*n.descFactorial w := by
 have a:n^t≤2^w*w.factorial*n.choose t := by
  have z := Nat.pow_sub_le_descFactorial n t
  apply le_trans (b := 2^t*n.descFactorial t)
  ·refine le_trans ?_ (Nat.mul_le_mul_left _ z)
   rw [←mul_pow]
   exact Nat.pow_le_pow_left (by omega) _
  rw [Nat.descFactorial_eq_factorial_mul_choose,←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le)
   (Nat.factorial_le le))
 apply (Nat.mul_le_mul_right _ a).trans
 rw [mul_assoc,multiplicity_count (by omega),card_univ,Fintype.card_fin]
 apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))).trans_eq
 unfold widthCost
 ring
theorem through_small (hn:2*w≤n) (le:t≤w) (m:E*G.card≤b*n^t):
 E*(throughSome w G).card≤b*widthCost w*Fintype.card (Fin w ↪ Fin n) := by
 apply (Nat.mul_le_mul_left E (through_count w G)).trans
 rw [←mul_assoc,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
 apply (Nat.mul_le_mul_right _ m).trans
 rw [mul_assoc,mul_assoc]
 exact Nat.mul_le_mul_left _ (multiplicity_upper hn le)
def unfit (w:ℕ) (G:Family n t) (F:Family n k) :=
 throughSome w (univ \ G)∪throughSome w F
theorem unfit_bound (ht:t≤k) (sz:k≤w) (hn:2*w≤n)
 (host:Dense E G) (few:E*delta t F≤B n k t):
 E*(unfit w G F).card≤(t+1)*widthCost w*Fintype.card (Fin w ↪ Fin n) := by
 have a := through_small hn (ht.trans sz) (outside_count host)
 have b := through_small hn sz (b := 1) (by simpa using forbidden_count ht few)
 apply (Nat.mul_le_mul_left E (card_union_le _ _)).trans
 rw [mul_add,add_mul,add_mul]
 exact Nat.add_le_add a b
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
variable {Y:Finset (Fin n)} {w:ℕ} {D:Finset (Fin w)} {s:ℝ}
open Poisson Draw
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
end
end Designs.Pattern
end
end
section
section
namespace Designs.Trimming
open Finset Fourier Real Filter Topology
open scoped Classical
noncomputable section
variable {n k t m h q L:ℕ} {K Q H:Family n k} {A W V P:Family n t}
 {e:Face n t} {tiles:Finset (Family n t)}
 {a p c d u D ρ:ℝ}
open Pattern Balance Extension
variable {C J:ℕ} {T:Face n k} {B:Family n t} {F:Family n k}
def others (e:Face n t) (T:Face n k) := (covered t {T}).erase e
def offers (A:Family n t) (F:Family n k) (e:Face n t) :=
 univ.filter fun T=>T∉F∧e.val⊆T.val∧others e T⊆A
theorem offer_options (A:Family n t) (F:Family n k) (e:Face n t):
 (offers A F e).card=(options A F e).card := by
 symm
 apply card_bij (fun U _=>U.val)
 ·intro U h
  obtain ⟨_,m,j,z⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_univ _,m,j,?_⟩
  intro g a
  obtain ⟨ne,hg⟩ := mem_erase.mp a
  obtain ⟨T,w,s⟩ := Thin.cover_mem.mp hg
  exact (z g ((mem_singleton.mp w)▸s)).resolve_left ne
 ·exact fun _ _ _ _ h=>Subtype.ext h
 intro T h
 obtain ⟨_,i,j,z⟩ := mem_filter.mp h
 exact ⟨⟨T,j⟩,mem_filter.mpr ⟨mem_univ _,i,j,fun g a=>or_iff_not_imp_left.mpr fun ne=>
  z (mem_erase.mpr ⟨ne,Thin.cover_mem.mpr ⟨T,mem_singleton_self _,a⟩⟩)⟩,rfl⟩
theorem offer_star (F:Family n k) (m:e∈A):
 offers A F e=Draw.star (legal A F) e := by
 ext T
 simp only [offers,Draw.star,legal,mem_filter,mem_univ,true_and]
 constructor
 ·rintro ⟨out,sub,o⟩
  refine ⟨⟨out,fun f h=>?_⟩,sub⟩
  by_cases ne:f=e
  ·exact ne▸m
  exact o (mem_erase.mpr ⟨ne,Thin.cover_mem.mpr ⟨T,mem_singleton_self _,h⟩⟩)
 rintro ⟨⟨out,o⟩,s⟩
 refine ⟨out,s,?_⟩
 intro f h
 obtain ⟨U,mU,r⟩ := Thin.cover_mem.mp (mem_of_mem_erase h)
 exact o _ ((mem_singleton.mp mU)▸r)
end
end Designs.Trimming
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
open Balance Extension Fourier Trimming
variable {A:Family n t} {e:Face n t} {Y:Finset (Fin n)}
 {M:Finset (Finset (Fin n))} {D J:ℕ} {c β:ℝ}
theorem row_options (A:Family n t) (k:ℕ) (e:Face n t):
 (options A (∅ :Family n k) e).card=(completions A k e.val).card := by
 apply card_bij (fun B _=>B.val.val)
 ·intro B m
  obtain ⟨_,_,s,r⟩ := mem_filter.mp m
  refine mem_completions.mpr ⟨B.val.property,s,?_⟩
  intro u h d
  exact (r u h).resolve_left (fun eq=>d (eq▸Subset.refl _))
 ·exact fun _ _ _ _ h=>Subtype.ext (Subtype.ext h)
 intro W h
 obtain ⟨size,i,f⟩ := mem_completions.mp h
 refine ⟨⟨⟨W,size⟩,i⟩,mem_filter.mpr ⟨mem_univ _,notMem_empty _,i,?_⟩,rfl⟩
 intro u s
 by_cases sub:u.val⊆e.val
 ·exact Or.inl (Subtype.ext (eq_of_subset_of_card_le sub (by rw [u.property,e.property])))
 exact Or.inr (f u s sub)
theorem row_blocks (m:e∈A) (k:ℕ):
 degree (legal A (∅ :Family n k)) e.val=(completions A k e.val).card := by
 rw [←row_options,←offer_options,offer_star _ m]
 rfl
end
end Designs.Pattern
end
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
section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {α ι:Type} {A:Finset α} {I:Finset ι} {V:ι→Finset α}
 {P:ι→Finset α→Prop} {p a s δ C:ℝ} {n:ℕ}
open Coin
variable {B:Finset α} {N:α→Finset α}
variable [DecidableEq α]
def isolated (B:Finset α) (N:α→Finset α) (X:Finset α) :=
 X.filter fun i=>i∉B∧¬meet (N i) X
theorem lost_at {i:α} (m:i∈A) (hp:0≤p) (hs:p≤1)
 (small:p*(N i).card≤δ) (dp:0≤δ) (sub:N i⊆A) (no:i∉N i):
 pr A p (fun X=>i∈X \ isolated B N X)≤(if i∈B then p else 0)+p*δ := by
 by_cases b:i∈B
 ·rw [if_pos b]
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hp dp))
  apply le_trans _ (Round.present p m).le
  exact pr_mono hp hs fun _ _ h=>(mem_sdiff.mp h).1
 have sep (j) (_:j∈A):
  (∀X:Finset α,i∈insert j X↔i∈X)∨
    (∀X,meet (N i) (insert j X)↔meet (N i) X) := by
  by_cases eq:i=j
  ·subst j
   right
   intro X
   simp only [meet,mem_insert]
   exact ⟨fun ⟨y,a,b⟩=>⟨y,a,b.resolve_left (fun eq=>no (eq▸a))⟩,
    fun ⟨y,a,b⟩=>⟨y,a,.inr b⟩⟩
  exact .inl fun _=>by simp [eq]
 rw [if_neg b,zero_add]
 apply le_trans _ (mul_le_mul_of_nonneg_left ((meet_le hp hs sub).trans small) hp)
 have ind := pr_independent A p (fun X=>i∈X) (meet (N i)) sep
 rw [Round.present p m] at ind
 rw [←ind]
 apply pr_mono hp hs
 intro X _ h
 obtain ⟨a,k⟩ := mem_sdiff.mp h
 exact ⟨a,by_contra fun c=>k (mem_filter.mpr ⟨a,b,c⟩)⟩
theorem expected_lost (hp:0≤p) (hs:p≤1) (dp:0≤δ)
 (small:∀i∈A,p*(N i).card≤δ)
 (sub:∀i∈A,N i⊆A) (no:∀i∈A,i∉N i)
 (few:(B.card:ℝ)≤δ*A.card):
 mean A p (fun X=>((X \ isolated B N X).card:ℝ))≤2*δ*(A.card*p) := by
 let f (i:α) (X:Finset α) := bit (i∈X \ isolated B N X)
 have eq:mean A p (fun X=>((X \ isolated B N X).card:ℝ))=
  mean A p (fun X=>∑i∈A,f i X) := by
  apply mean_eq
  intro X x
  unfold f
  rw [count_bit,show A.filter (· ∈X \ isolated B N X)=X \ isolated B N X by
   ext i
   simp only [mem_filter]
   exact and_iff_right_of_imp fun m=>x (mem_sdiff.mp m).1]
 have a (i) (m:i∈A):
  mean A p (f i)≤(if i∈B then p else 0)+p*δ :=
  (@Coin.indicator α A p (fun X=>i∈X \ isolated B N X)
    (fun _=>Classical.propDecidable _)).trans_le
    (lost_at m hp hs (small i m) dp (sub i m) (no i m))
 rw [eq,expectation_sum]
 apply le_trans (sum_le_sum a)
 rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
 have le:((A.filter (· ∈B)).card:ℝ)≤δ*A.card :=
  (Nat.cast_le.mpr (card_le_card fun i m=>(mem_filter.mp m).2)).trans few
 linarith only [mul_le_mul_of_nonneg_right le hp]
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
open Coin
variable {B:Finset α} {N:α→Finset α} {b:ℝ}
theorem markov (hp:0≤p) (hs:p≤1) {f:Finset α→ℝ} (pos:∀X,0≤f X)
 (A:Finset α) (b:ℝ):
 b*pr A p (fun X=>b<f X)≤ mean A p f := by
 rw [←indicator,←linear]
 apply Coin.mono hp hs
 intro X _
 split
 next h=>simpa using h.le
 rw [mul_zero];exact pos _
theorem three {f a b c:Finset α→Prop} (hp:0≤p) (hs:p≤1)
 (imp:∀X⊆A,f X→a X∨b X∨c X):
 pr A p f≤pr A p a+(pr A p b+pr A p c) := by
 rw [pr_split A p f a]
 apply add_le_add
 ·exact pr_mono hp hs fun _ _ h=>h.2
 rw [pr_split A p _ b]
 exact add_le_add (pr_mono hp hs fun _ _ h=>h.2)
  (pr_mono hp hs fun X s h=>((imp X s h.1.1).resolve_left h.1.2).resolve_left h.2)
variable [DecidableEq α]
def Typical (B:Finset α) (N:α→Finset α) (b δ:ℝ) (X:Finset α) :=
 b/4≤((isolated B N X).card:ℝ)∧(X.card:ℝ)≤32*b∧
   ((X \ isolated B N X).card:ℝ)≤64*δ*b
theorem typical (hp:0≤p) (hs:p≤1) (dp:0<δ) (ds:256*δ≤1)
 (small:∀i∈A,p*(N i).card≤δ)
 (sub:∀i∈A,N i⊆A) (no:∀i∈A,i∉N i)
 (few:(B.card:ℝ)≤δ*A.card) (eq:A.card*p=b) (big:512≤b):
 pr A p (fun X=>¬Typical B N b δ X)≤1/8 := by
 have bp:0<b := by linarith
 let low := fun X:Finset α=>(X.card:ℝ)<b/2
 let high := fun X:Finset α=>32*b<(X.card:ℝ)
 let lost := fun X=>64*δ*b<((X \ isolated B N X).card:ℝ)
 have l:pr A p low≤1/32 := by
  have z := Lopsided.half_mean hp hs (V := A) (Subset.refl _) (show 2*(b/2)≤A.card*p by
   rw [eq];linarith)
  rw [eq] at z
  apply le_trans _ (z.trans ?_)
  ·exact pr_mono hp hs fun X s h=>by rw [inter_eq_right.mpr s];exact h
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith [add_one_le_exp (b/16)]
 have h:pr A p high≤1/32 := by
  have val:mean A p (fun X=>(X.card:ℝ))=b :=
   (mean_eq (v := fun X=>((A∩X).card:ℝ)) (fun X s=>by rw [inter_eq_right.mpr s])).trans
     ((Lopsided.average p (Subset.refl _)).trans eq)
  have a := (markov hp hs (fun X=>Nat.cast_nonneg X.card) A (32*b)).trans_eq val
  apply le_of_mul_le_mul_left _ bp
  unfold high
  linarith only [a]
 have d:pr A p lost≤1/32 := by
  have e := expected_lost hp hs dp.le small sub no few
  rw [eq] at e
  have a := (markov hp hs (fun X=>Nat.cast_nonneg (X \ isolated B N X).card)
   A (64*δ*b)).trans e
  apply le_of_mul_le_mul_left _ (mul_pos dp bp)
  unfold lost
  linarith only [a]
 apply le_trans (three (a := low) (b := high) (c := lost) hp hs ?_)
 ·linarith
 intro X _ bad
 by_contra! z
 obtain ⟨a,u,r⟩ := z
 unfold low at a
 unfold high at u
 unfold lost at r
 have v:(X.card:ℝ)=(isolated B N X).card+((X \ isolated B N X).card:ℝ) := by
  have sub:isolated B N X⊆X := filter_subset _ _
  rw [←Nat.cast_add,card_sdiff_of_subset sub,Nat.add_sub_of_le (card_le_card sub)]
 exact bad ⟨by linarith [mul_le_mul_of_nonneg_right ds bp.le],le_of_not_gt u,le_of_not_gt r⟩
end
end Designs.Pattern
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
open Signed Residual
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
def expected (n t:ℕ) (U:Finset (Fin w)) (s θ:ℝ) :=
 (Fintype.card (Fin w ↪ Fin n):ℝ)*sampleRate n t U s θ
theorem mult_comparison (hn:w≤n) (size:t≤U.card):
 multiplicity n t U≤ multiplicity n t (univ:Finset (Fin w))∧
 multiplicity n t (univ:Finset (Fin w))≤2^w*multiplicity n t U := by
 have u:U.card≤w := by simpa using card_le_univ U
 have le := size.trans (u.trans hn)
 constructor
 ·apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos le)
  rw [multiplicity_count le,multiplicity_count le,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ u)
 apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos le)
 rw [mul_left_comm (n.choose t) (2^w),multiplicity_count le,multiplicity_count le,
  card_univ,Fintype.card_fin,mul_left_comm (2^w)]
 exact Nat.mul_le_mul_left _ ((Nat.choose_le_two_pow _ _).trans
  (Nat.le_mul_of_pos_right _ (Nat.choose_pos size)))
theorem expected_upper (hn:w≤n) (size:t≤U.card) (sp:0≤ s) (tp:0<θ):
 expected n t U s θ≤ s/θ*n^t := by
 have u:U.card≤w := by simpa using card_le_univ U
 have nat:n.descFactorial w≤n^t*multiplicity n t U := by
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))
  rw [multiplicity_count (size.trans (u.trans hn))]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos size)
 have le:(n.descFactorial w:ℝ)≤n^t*(multiplicity n t U:ℝ) := by exact_mod_cast nat
 rw [expected,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,sampleRate]
 apply (mul_le_mul_of_nonneg_right le (div_nonneg (rate_nonneg _ _ _ sp) tp.le)).trans
 calc
  _=(rate n t U s*multiplicity n t U)/θ*n^t := by ring
  _≤_ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (rate_bound hn size _) tp.le)
   (by positivity)
theorem rate_lower (hn:w≤n) (size:t≤U.card) (sp:0≤ s) (ss:s≤1):
 s/2≤rate n t U s*multiplicity n t U := by
 have pos:(1:ℝ)≤ multiplicity n t U := by
  exact_mod_cast (show 1≤ multiplicity n t U from multiplicity_pos hn size)
 have z:0<(multiplicity n t U:ℝ) := by linarith
 rw [←div_le_iff₀ z,div_right_comm]
 exact tick_large (by positivity) ((div_le_one z).mpr (ss.trans pos))
theorem expected_lower (hn:2*w≤n) (size:t≤U.card) (sp:0≤ s) (ss:s≤1)
 (tp:0<θ):
 s/θ*n^t≤(2*widthCost w:ℝ)*expected n t U s θ := by
 have u:U.card≤w := by simpa using card_le_univ U
 have le:(n:ℝ)^t*multiplicity n t U≤(widthCost w:ℝ)*n.descFactorial w := by
  exact_mod_cast (Nat.mul_le_mul_left _ (mult_comparison (by omega:w≤n) size).1).trans
   (multiplicity_upper hn (size.trans u))
 rw [expected,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,sampleRate]
 calc
  _=(2/θ)*n^t*(s/2) := by ring
  _≤(2/θ)*n^t*(rate n t U s*multiplicity n t U) :=
   mul_le_mul_of_nonneg_left (rate_lower (by omega) size sp ss) (by positivity)
  _=2*(rate n t U s/θ)*(n^t*multiplicity n t U) := by ring
  _≤2*(rate n t U s/θ)*(widthCost w*n.descFactorial w) :=
   mul_le_mul_of_nonneg_left le (mul_nonneg (by norm_num) (div_nonneg
    (rate_nonneg _ _ _ sp) tp.le))
  _=_ := by ring
end
end Designs.Trials
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
open Signed Residual
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
def neighbors (t:ℕ) (f:Fin w ↪ Fin n) :=
 (throughSome w (copies t f)).erase f
def keep (G:Family n t) (F:Family n k) (X:Finset (Fin w ↪ Fin n)) :=
 isolated (unfit w G F) (neighbors t) X
theorem keep_sub:keep G F X⊆X := filter_subset _ _
theorem keep_clean (i: ↥(keep G F X)) (B:Face w k):place i.val k B∉F := by
 intro h
 have bad:i.val∈throughSome w F := through_iff.mpr ⟨_,h,by
  rw [copies_eq];exact mem_map.mpr ⟨B,mem_univ _,rfl⟩⟩
 exact (mem_filter.mp i.property).2.1 (mem_union_right _ bad)
theorem keep_inside (i: ↥(keep G F X)):copies t i.val⊆G := by
 intro e h
 by_contra b
 have bad:i.val∈throughSome w (univ \ G) :=
  through_iff.mpr ⟨e,mem_sdiff.mpr ⟨mem_univ _,b⟩,h⟩
 exact (mem_filter.mp i.property).2.1 (mem_union_left _ bad)
theorem keep_apart (i j: ↥(keep G F X)) (ne:i≠j):
 Disjoint (placed (fun i: ↥(keep G F X)=>i.val) t i)
  (placed (fun i: ↥(keep G F X)=>i.val) t j) := by
 have v:Disjoint (copies t i.val) (copies t j.val) := by
  apply disjoint_left.mpr
  intro e m b
  exact (mem_filter.mp i.property).2.2 ⟨j.val,mem_erase.mpr
   ⟨fun eq=>ne (Subtype.ext eq.symm),through_iff.mpr ⟨e,m,b⟩⟩,keep_sub j.property⟩
 rw [copies_eq,copies_eq] at v
 exact v
theorem full_rate (hn:w≤n) (size:t≤U.card) (sp:0≤ s) (tp:0<θ):
 sampleRate n t U s θ*multiplicity n t (univ:Finset (Fin w))≤2^w*(s/θ) := by
 apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mult_comparison hn size).2)
  (div_nonneg (rate_nonneg n t U sp) tp.le))
 rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_left_comm,div_mul_eq_mul_div]
 exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (rate_bound hn size s) tp.le)
  (by positivity)
theorem neighbor_bound (hn:w≤n) (size:t≤U.card) (sp:0≤ s) (tp:0<θ)
 (f:Fin w ↪ Fin n):
 sampleRate n t U s θ*(neighbors t f).card≤2^w*(2^w*(s/θ)) := by
 have sz:(copies t f).card≤2^w := by
  rw [copies,tile_size,points,card_map,card_univ,Fintype.card_fin]
  exact Nat.choose_le_two_pow _ _
 have b := ((card_le_card (erase_subset f _)).trans (through_count w (copies t f))).trans
  (Nat.mul_le_mul_right _ sz)
 apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b)
  (div_nonneg (rate_nonneg n t U sp) tp.le))
 rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_left_comm]
 exact mul_le_mul_of_nonneg_left (full_rate hn size sp tp) (by positivity)
theorem rate_dominated {r:ℝ} (hn:w≤n) (size:t≤U.card)
 (sp:0≤ s) (tp:0<θ) (rp:0≤r) (rs:r≤1)
 (small:2^w*(s/θ)≤r/2):
 sampleRate n t U s θ≤rate n t (univ:Finset (Fin w)) r := by
 have b:t≤(univ:Finset (Fin w)).card := size.trans (card_le_univ _)
 have pos:0<(multiplicity n t (univ:Finset (Fin w)):ℝ) := Nat.cast_pos.mpr (multiplicity_pos hn b)
 exact le_of_mul_le_mul_right (((full_rate hn size sp tp).trans small).trans
  (rate_lower hn b rp rs)) pos
end
end Designs.Trials
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
open Signed Residual
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
def TypicalOffers (s θ δ:ℝ) (U:Finset (Fin w)) (G:Family n t)
    (F:Family n k) (X:Finset (Fin w ↪ Fin n)) :=
 Typical (unfit w G F) (neighbors t) (expected n t U s θ) δ X
theorem plenty (ht:1≤t) (size:t≤U.card) (tp:0<θ) (sp:0<s) (ss:s≤1):
 ∀ᶠ n:ℕ in atTop,512≤expected n t U s θ := by
 obtain ⟨m,b⟩ := exists_nat_gt ((2*widthCost w:ℝ)*512/(s/θ))
 filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (2*w)] with n large hn
 have c:0<(widthCost w:ℝ) := by unfold widthCost;positivity
 apply le_of_mul_le_mul_left _ (by positivity:0<(2*widthCost w:ℝ))
 refine le_trans ?_ (expected_lower hn size sp.le ss tp)
 apply (div_le_iff₀' (by positivity:0<s/θ)).mp
 exact b.le.trans (by exact_mod_cast large.trans (Nat.le_self_pow (by omega:t≠0) n))
theorem typical_offers (ht:t≤k) (sz:k≤w) (size:t≤U.card) (hn:2*w≤n)
 (tp:0<θ) (sp:0<s) (low:2*s≤θ)
 (dp:0<δ) (ds:256*δ≤1) (small:2^w*(2^w*(s/θ))≤δ)
 (ep:1≤E) (budget:((t:ℝ)+1)*widthCost w≤δ*E)
 (host:Dense E G) (few:E*delta t F≤B n k t)
 (big:512≤expected n t U s θ):
 pr univ (sampleRate n t U s θ) (fun X=>¬TypicalOffers s θ δ U G F X)≤1/8 := by
 have e:0<(E:ℝ) := Nat.cast_pos.mpr ep
 have le:w≤n := by omega
 refine typical (div_nonneg (rate_nonneg _ _ _ sp.le) tp.le)
  ((sample_rate_le sp.le tp low le size).trans (tick_le _)) dp ds ?_ ?_ ?_ ?_ ?_ big
 ·exact fun i _=>(neighbor_bound le size sp.le tp i).trans small
 ·exact fun _ _=>subset_univ _
 ·exact fun _ _=>notMem_erase _ _
 ·rw [card_univ]
  apply le_of_mul_le_mul_left _ e
  have lim:E*((unfit w G F).card:ℝ)≤((t:ℝ)+1)*widthCost w*Fintype.card (Fin w ↪ Fin n) :=
   by exact_mod_cast unfit_bound ht sz hn host few
  refine lim.trans ((mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg _)).trans_eq ?_)
  ring
 ·rw [card_univ];rfl
theorem TypicalOffers.bounds (a:TypicalOffers s θ δ U G F X) (hn:2*w≤n)
 (size:t≤U.card) (dp:0<δ) (sp:0<s) (ss:s≤1) (tp:0<θ):
 s/θ*n^t≤(8*widthCost w:ℝ)*(keep G F X).card∧
   (X.card:ℝ)≤32*(s/θ*n^t)∧((X \ keep G F X).card:ℝ)≤64*δ*(s/θ*n^t) := by
 have b := expected_upper (by omega:w≤n) size sp.le tp
 refine ⟨(expected_lower hn size sp.le ss tp).trans ?_,
  a.2.1.trans (mul_le_mul_of_nonneg_left b (by norm_num)),
  a.2.2.trans (mul_le_mul_of_nonneg_left b (by positivity))⟩
 have v:expected n t U s θ/4≤((keep G F X).card:ℝ) := a.1
 linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (widthCost w):(0:ℝ)≤_)]
end
end Designs.Trials
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
open Signed Residual
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
variable {budget σ:ℝ}
def DisjointCopies (t:ℕ) (I:Finset (Fin w ↪ Fin n)) :=
 ∀i∈I,∀j∈I,i≠j→Disjoint (copies t i) (copies t j)
theorem keep_separate (t:ℕ) (G:Family n t) (F:Family n k)
 (X:Finset (Fin w ↪ Fin n)):DisjointCopies t (keep G F X) := by
 intro i hi j hj ne
 rw [copies_eq,copies_eq]
 exact keep_apart (X := X) ⟨i,hi⟩ ⟨j,hj⟩ (fun h=>ne (congrArg Subtype.val h))
def atTile (t:ℕ) (U:Finset (Fin w)) (i:Fin w ↪ Fin n) :=
 (tile t U).map (place i t)
def Robust (U:Finset (Fin w)) (budget:ℝ)
    (R:Finset (Family n t)→Family n t→Prop) (Y:Finset (Fin w ↪ Fin n)) :=
 ∀V⊆Y,DisjointCopies t V→((Y \ V).card:ℝ)≤budget→
  ∃S⊆V,R (S.image (atTile t U)) (S.biUnion (atTile t U))
def GoodMarks (U:Finset (Fin w)) (σ:ℝ)
    (R:Finset (Family n t)→Family n t→Prop) (I Y:Finset (Fin w ↪ Fin n)) :=
 ∀V⊆Y,((Y \ V).card:ℝ)<4*σ*I.card→
  ∃S⊆V,R (S.image (atTile t U)) (S.biUnion (atTile t U))
theorem Robust.good {Y:Finset (Fin w ↪ Fin n)} (s:Y⊆X)
 (sep:DisjointCopies t I) (pay:((X \ I).card:ℝ)+4*σ*I.card≤budget)
 (rob:Robust U budget R Y):GoodMarks U σ R I (Y.filter (· ∈I)) := by
 intro V v cost
 have sub:V⊆I := fun _ m=>(mem_filter.mp (v m)).2
 have room:Y \ V⊆(X \ I)∪((Y.filter (· ∈I)) \ V) := by
  intro i m
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  by_cases h:i∈I
  ·exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,h⟩,b⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨s a,h⟩)
 apply rob _ (v.trans (filter_subset _ _)) (fun i m j l=>sep i (sub m) j (sub l))
 apply le_trans _ pay
 exact (Nat.cast_le.mpr ((card_le_card room).trans (card_union_le _ _))).trans
  (by rw [Nat.cast_add];exact add_le_add le_rfl cost.le)
theorem marks_map (U:Finset (Fin w)) (σ θ:ℝ)
 (R:Finset (Family n t)→Family n t→Prop) (I:Finset (Fin w ↪ Fin n)):
 pr I θ (GoodMarks U σ R I)=
  pr univ θ (Prunable (fun i: ↥I=>atTile t U i.val) σ R) := by
 let v: ↥I ↪ (Fin w ↪ Fin n) := Function.Embedding.subtype _
 have eq:univ.map v=I := by ext;simp [v]
 have h := map_trial v univ θ (GoodMarks U σ R I)
 rw [eq] at h
 rw [h]
 apply pr_congr
 let:DecidableEq ↥I := fun a b=>Classical.propDecidable (a=b)
 intro Y _
 have sub (V:Finset ↥I):V.map v⊆Y.map v↔V⊆Y := map_subset_map
 have count (V:Finset ↥I):(Y.map v \ V.map v).card=(Y \ V).card := by
  rw [←Finset.map_sdiff,card_map]
 have same (S:Finset ↥I):
  R ((S.map v).image (atTile t U)) ((S.map v).biUnion (atTile t U))↔
    R (S.image fun i=>atTile t U i.val) (S.biUnion fun i=>atTile t U i.val) := by
  have eq₁:(S.map v).image (atTile t U)=S.image (fun i=>atTile t U i.val) := by
   rw [map_eq_image,image_image]
   rfl
  have eq₂:(S.map v).biUnion (atTile t U)=S.biUnion (fun i=>atTile t U i.val) := by
   ext e
   simp [v]
  rw [eq₁,eq₂]
 rw [Prunable,Fintype.card_coe]
 constructor
 ·intro a V m c
  obtain ⟨S,b,d⟩ := a (V.map v) ((sub _).mpr m) (by rwa [count])
  obtain ⟨Z,j,rfl⟩ := subset_map_iff.mp b
  exact ⟨Z,j,(same _).mp d⟩
 intro a V m c
 obtain ⟨T,j,rfl⟩ := subset_map_iff.mp m
 rw [count] at c
 obtain ⟨Z,b,d⟩ := a T j c
 exact ⟨_,map_subset_map.mpr b,(same _).mpr d⟩
end
end Designs.Trials
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
open Signed Residual
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
variable {budget σ ν r ε η μ:ℝ}
theorem marks_restrict (sub:I⊆X) (sep:DisjointCopies t I)
 (pay:((X \ I).card:ℝ)+4*σ*I.card≤budget)
 (tp:0<θ) (ts:θ≤1)
 (good:pr X θ (fun Y=>¬Robust U budget R Y)≤1/2):
 1/2≤pr univ θ (Prunable (fun i: ↥I=>atTile t U i.val) σ R) := by
 rw [←marks_map]
 rw [pr_compl] at good
 have eq := pr_filter X θ (· ∈I) (GoodMarks U σ R I)
 rw [show X.filter (· ∈I)=I by ext;simp;grind] at eq
 rw [←eq]
 apply le_trans (show 1/2≤pr X θ (Robust U budget R) by linarith)
 exact pr_mono tp.le ts (fun _ m h=>h.good m sep pay)
theorem TypicalOffers.price (a:TypicalOffers s θ δ U G F X) (hn:2*w≤n)
 (size:t≤U.card) (dp:0<δ) (sp:0<s) (ss:s≤1)
 (tp:0<θ) (pos:0<σ) (budget:64*δ+128*σ≤ν*θ):
 ((X \ keep G F X).card:ℝ)+4*σ*(keep G F X).card≤ν*s*n^t := by
 obtain ⟨_,upper,loss⟩ := a.bounds hn size dp sp ss tp
 have b := (Nat.cast_le.mpr (card_le_card (keep_sub (G := G) (F := F) (X := X)))).trans upper
 calc
  _≤64*δ*(s/θ*n^t)+4*σ*(32*(s/θ*n^t)) :=
   add_le_add loss (mul_le_mul_of_nonneg_left b (by positivity))
  _=(64*δ+128*σ)*(s/θ*n^t) := by ring
  _≤ν*θ*(s/θ*n^t) := mul_le_mul_of_nonneg_right budget (by positivity)
  _=_ := by field_simp
def marking (k t:ℕ) (U:Finset (Fin w)):ℝ := 1/Fintype.card (Vertex k t U)
theorem marking_rate (k t:ℕ) (U:Finset (Fin w)):
 0< marking k t U∧marking k t U≤1 := by
 have:Nonempty (Vertex k t U) := ⟨⟨∅,.same _⟩⟩
 have p:0<(Fintype.card (Vertex k t U):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
 exact ⟨by unfold marking;positivity,(div_le_one p).mpr
  (by exact_mod_cast (show 1≤Fintype.card (Vertex k t U) from Fintype.card_pos))⟩
theorem mark_strict (tp:0<θ) (ts:θ≤1) (sub:I⊆X) (sep:DisjointCopies t I)
 (pay:((X \ I).card:ℝ)+4*σ*I.card≤budget)
 (gain:2≤σ^2*I.card)
 (good:pr X θ (fun Y=>¬Robust U budget R Y)≤1/2):
 exp (-(σ^2*Fintype.card ↥I))<
  pr univ θ (Prunable (fun i: ↥I=>atTile t U i.val) σ R) := by
 apply lt_of_lt_of_le _ (marks_restrict sub sep pay tp ts good)
 rw [Fintype.card_coe,exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
 linarith only [gain,add_one_le_exp (σ^2*I.card)]
end
end Designs.Trials
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
open Signed Residual
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
variable {budget σ ν r ε η μ:ℝ}
def Background (t b:ℕ) (r ε:ℝ) (X:Finset (Fin w ↪ Fin n)) :=
 ∃V:Family n t,sample t (points univ) X⊆V∧Uniform V b (tick r) ε
theorem host_high (size:t≤U.card) (sp:0<s) (tp:0<θ)
 (rp:0<r) (rs:r≤1) (ep:0<ε) (small:2^w*(s/θ)≤r/2) (b:ℕ):
 ∀ᶠ n:ℕ in atTop,pr (univ:Finset (Fin w ↪ Fin n)) (sampleRate n t U s θ)
  (fun X=>¬Background t b r ε X)≤1/32 := by
 have le:t≤(univ:Finset (Fin w)).card := size.trans (card_le_univ _)
 filter_upwards [eventually_ge_atTop w,reference_sample b le rp.le rs
  (by norm_num:(0:ℝ)<1/32) ep] with n hn sure
 apply le_trans (up_rate (div_nonneg (rate_nonneg n t U sp.le) tp.le)
  (rate_dominated hn size sp.le tp rp.le rs small) (rate_le _ _ _ _) univ ?_)
 ·exact le_trans (pr_mono (rate_nonneg _ _ _ rp.le) (rate_le _ _ _ _)
   (fun X _ no h=>no ⟨_,Subset.refl _,h⟩)) sure
 intro S T sub bad good
 obtain ⟨V,i,a⟩ := good
 refine bad ⟨V,?_,a⟩
 intro e h
 obtain ⟨f,m,k⟩ := (mem_filter.mp h).2
 exact i (mem_filter.mpr ⟨mem_univ _,f,sub m,k⟩)
theorem degree_extensions (ht:1≤t) (V:Family n t) (U:Face n (t-1)):
 degree V U.val≤(extensions V U.val {U.val}).card := by
 apply le_trans _ (card_image_le (f := fun x=>insert x U.val))
 apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ e=>Subtype.ext e)
 intro e m
 obtain ⟨a,sub⟩ := mem_filter.mp m
 have b:(e.val \ U.val).card=1 := by
  rw [card_sdiff_of_subset sub,e.property,U.property]
  omega
 obtain ⟨x,c⟩ := card_eq_one.mp b
 have ins:insert x U.val=e.val := by
  rw [←singleton_union,←c,sdiff_union_of_subset sub]
 have u:x∉U.val := (mem_sdiff.mp (show x∈e.val \ U.val by rw [c];simp)).2
 refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,u⟩,?_⟩,ins⟩
 intro S h
 rw [mem_singleton.mp h,ins]
 exact mem_image.mpr ⟨e,a,rfl⟩
theorem uniform_delta {V:Family n t} (ht:1≤t)
 (rp:0<r) (ep:0<ε) (test:Uniform V t (tick r) ε):
 (delta (t-1) V:ℝ)≤(r+2*ε)*n := by
 rcases (univ:Family n (t-1)).eq_empty_or_nonempty with no|ne
 ·rw [delta,no,sup_empty,Nat.bot_eq_zero,Nat.cast_zero];positivity
 obtain ⟨e,_,eq⟩ := exists_mem_eq_sup _ ne (fun e=>degree V e.val)
 have a := (test e.val (by rw [e.property];omega) {e.val}
  (by simp [valid,e.property,Nat.sub_add_cancel ht])).2
 rw [card_singleton,pow_one] at a
 rw [delta,eq]
 apply ((Nat.cast_le.mpr (degree_extensions ht V e)).trans a).trans
 exact mul_le_mul (by linarith [tick_small r]) (by exact_mod_cast
  (show (fresh e.val).card≤n by simpa using card_le_univ (fresh e.val)))
    (Nat.cast_nonneg _) (by positivity)
theorem thin_host (ht:1≤t) (rp:0<r) (ep:0<ε)
 (pay:r+2*ε≤η) (test:Background t t r ε X):
 (delta (t-1) (sample t (points univ) X):ℝ)≤η*n := by
 obtain ⟨V,i,m⟩ := test
 apply le_trans _ ((uniform_delta ht rp ep m).trans
  (mul_le_mul_of_nonneg_right pay (Nat.cast_nonneg _)))
 exact Nat.cast_le.mpr (Finset.sup_le fun e _=>
  (degree_mono i e.val).trans (degree_le_delta _ _))
end
end Designs.Trials
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
open Signed Residual
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
variable {budget σ ν r ε η μ:ℝ}
open Fourier
def Colouring (k t:ℕ):Prop :=
 ∀w:ℕ,∀U:Finset (Fin w),k≤U.card→AllStates k t U→
  ∀r σ:ℝ,0<r→ r≤1→0<σ→σ≤1→∃η:ℝ,0<η∧
   ∀μ:ℝ,0<μ→∃E q H a b:ℕ,1≤E∧1≤q∧1≤H∧1≤a∧
    ∃ε:ℝ,0<ε∧ ∀ᶠ n:ℕ in atTop,
    ∀G:Family n t,Dense E G→∀F:Family n k,E*delta t F≤B n k t→
    ∀V:Family n t,Uniform V b (tick r) ε→
    ∀I:Finset (Fin w ↪ Fin n),DisjointCopies t I→
     (∀i∈I,copies t i⊆G∩V)→μ*n^t≤I.card→
     (delta (t-1) (sample t (points univ) I):ℝ)≤η*n→
     SpreadSupply t q H (Rich
      (placedMask (fun i: ↥I=>i.val) k t U) (G∩V) F σ a)
theorem weaken_uniform {c:ℕ} (le:b≤c) (ep:ε≤δ)
 (v:Uniform G c r ε):Uniform G b r δ := by
 intro S hs Y a
 obtain ⟨l,u⟩ := v S (hs.trans le) Y a
 constructor
 ·apply le_trans _ l
  exact mul_le_mul_of_nonneg_right (by linarith only [ep]) (Nat.cast_nonneg _)
 apply u.trans
 exact mul_le_mul_of_nonneg_right (by linarith only [ep]) (Nat.cast_nonneg _)
theorem keep_host {V:Family n t} (v:sample t (points univ) X⊆V)
 (i) (m:i∈keep G F X):copies t i⊆G∩V := by
 apply subset_inter (keep_inside ⟨i,m⟩)
 intro e h
 exact v (mem_filter.mpr ⟨mem_univ _,i,keep_sub m,(mem_filter.mp h).2⟩)
theorem sample_mono (sub:I⊆X) (t:ℕ):
 sample t (points univ) I⊆sample t (points univ) X := by
 intro e h
 obtain ⟨i,m,b⟩ := (mem_filter.mp h).2
 exact mem_filter.mpr ⟨mem_univ _,i,sub m,b⟩
theorem delta_mono {V:Family n t} (sub:G⊆V):
 delta (t-1) G≤delta (t-1) V :=
 Finset.sup_le fun e _=>(degree_mono sub e.val).trans (degree_le_delta _ _)
theorem host_budget {V:Family n t} (ht:1≤t) (le:t≤b)
 (ep:0<ε) (rp:0<r) (small:D*(r+2*ε)≤1)
 (v:Uniform V b (tick r) ε) (G:Family n t):D*delta (t-1) (G∩V)≤n := by
 have z := uniform_delta ht rp ep (weaken_uniform le le_rfl v)
 have g := (Nat.cast_le.mpr (delta_mono (inter_subset_right (s₁ := G)))).trans z
 have bound := (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg D:(0:ℝ)≤_)).trans
  (by rw [←mul_assoc];exact mul_le_of_le_one_left (Nat.cast_nonneg _) small:
    (D:ℝ)*((r+2*ε)*n)≤n)
 exact_mod_cast bound
end
end Designs.Trials
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
open Signed Residual
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
variable {budget σ ν r ε η μ:ℝ}
def density (w:ℕ) (s θ:ℝ) := s/θ/(8*widthCost w)
theorem density_pos (w:ℕ) (sp:0<s) (tp:0<θ):0<density w s θ := by
 unfold density widthCost
 positivity
theorem gain_bound (ht:1≤t) (w:ℕ) (sp:0<s) (tp:0<θ) (dp:0<σ):
 ∀ᶠ n:ℕ in atTop,2≤σ^2*(density w s θ*n^t) := by
 have p := density_pos w sp tp
 obtain ⟨m,mx⟩ := exists_nat_gt (2/(σ^2*density w s θ))
 filter_upwards [eventually_ge_atTop m] with n hn
 rw [←mul_assoc,←div_le_iff₀' (by positivity)]
 exact mx.le.trans (by exact_mod_cast hn.trans (Nat.le_self_pow (by omega:t≠0) n))
theorem successful (ht:1≤t) (size:t≤U.card) (hn:2*w≤n)
 (tp:0<θ) (ts:θ≤1) (mark:θ=marking k t U)
 (sp:0<s) (ss:s≤1) (dp:0<σ) (ds:σ≤1) (pay:64*σ+128*σ≤ν*θ)
 (rp:0<r) (ep:0<ε) (small:D*(r+2*ε)≤1) (lo:t≤b)
 (gain:2≤σ^2*(density w s θ*n^t))
 (colour:∀V:Family n t,Uniform V b (tick r) ε→
   ∀I:Finset (Fin w ↪ Fin n),DisjointCopies t I→
    (∀i∈I,copies t i⊆G∩V)→density w s θ*n^t≤I.card→
    (delta (t-1) (sample t (points univ) I):ℝ)≤η*n→
    SpreadSupply t q H (Rich
     (placedMask (fun i: ↥I=>i.val) k t U) (G∩V) F σ a))
 (ok:TypicalOffers s θ σ U G F X) (large:Background t b r ε X)
 (thin:(delta (t-1) (sample t (points univ) X):ℝ)≤η*n)
 (good:pr X θ (fun Y=>¬Robust U (ν*s*n^t) R Y)≤1/2):
 Succeeds D q H a U G F R X := by
 obtain ⟨V,i,v⟩ := large
 have sep := keep_separate t G F X
 have low:density w s θ*n^t≤(keep G F X).card := by
  have p:0<(8*widthCost w:ℝ) := by unfold widthCost;positivity
  rw [density,div_mul_eq_mul_div,div_le_iff₀' p]
  exact (ok.bounds hn size dp sp ss tp).1
 have supply := colour V v _ sep (keep_host i) low
  ((Nat.cast_le.mpr (delta_mono (sample_mono keep_sub t))).trans thin)
 refine ⟨keep G F X,keep_sub,keep_apart,keep_clean,G∩V,inter_subset_left,
  host_budget ht lo ep rp small v G,σ,dp,ds,supply,?_⟩
 have m := mark_strict tp ts keep_sub sep (ok.price hn size dp sp ss tp dp pay)
  (gain.trans (mul_le_mul_of_nonneg_left low (sq_nonneg _))) good
 rw [mark] at m
 exact m
end
end Designs.Trials
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
open Signed Residual
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
variable {budget σ ν r ε η μ:ℝ}
variable {z:ℝ}
theorem offer_risk (ht:1≤t) (size:t≤U.card) (hn:2*w≤n)
 (tp:0<θ) (ts:θ≤1) (sp:0<s) (price:2*s≤θ)
 (typ:pr univ (sampleRate n t U s θ) (fun X=>¬TypicalOffers s θ σ U G F X)≤1/8)
 (host:pr (univ:Finset (Fin w ↪ Fin n)) (sampleRate n t U s θ)
   (fun X=>¬Background t b r ε X)≤1/32)
 (deg:pr (univ:Finset (Fin w ↪ Fin n)) (sampleRate n t U s θ)
   (fun X=>¬Background t t z z X)≤1/32) (zp:0<z) (zs:z+2*z≤η)
 (mark:pr univ (rate n t U s) (fun Y=>¬Robust U (ν*s*n^t) R Y)≤1/64)
 (ok:∀X,TypicalOffers s θ σ U G F X→Background t b r ε X→
   (delta (t-1) (sample t (points univ) X):ℝ)≤η*n→
   pr X θ (fun Y=>¬Robust U (ν*s*n^t) R Y)≤1/2→
   Succeeds D q H a U G F R X):
 pr univ (sampleRate n t U s θ) (fun X=>¬Succeeds D q H a U G F R X)≤1/4 := by
 have le:w≤n := by omega
 have hp := div_nonneg (rate_nonneg n t U sp.le) tp.le
 have hs := (sample_rate_le sp.le tp price le size).trans (tick_le _)
 let Bad := fun X=>1/2<pr X θ (fun Y=>¬Robust U (ν*s*n^t) R Y)
 have marks:pr univ (sampleRate n t U s θ) Bad≤1/32 := by
  have v := (mark_transfer size tp ts sp price le _ (1/2)).trans mark
  unfold Bad
  linarith
 rw [pr_split _ _ _ Bad]
 apply le_trans _ (show 1/32+(1/8+(1/32+1/32))≤1/(4:ℝ) by norm_num)
 apply add_le_add
 ·apply le_trans _ marks
  exact pr_mono hp hs fun _ _ h=>h.2
 apply le_trans _ (add_le_add typ (add_le_add host deg))
 apply three hp hs
 intro X _ h
 by_contra! b
 exact h.1 (ok X b.1 b.2.1 (thin_host ht zp zp zs b.2.2) (le_of_not_gt h.2))
end
end Designs.Trials
end
end
section
section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section
variable {n k t J w m:ℕ} {T:Family n k}
open Pattern Poisson Real Filter
variable {D q H a b:ℕ} {U:Finset (Fin w)} {G:Family n t} {F:Family n k}
 {R:Finset (Family n t)→Family n t→Prop} {p x θ s:ℝ}
open Signed Residual
variable {E:ℕ} {I X:Finset (Fin w ↪ Fin n)} {δ:ℝ}
variable {budget σ ν r ε η μ:ℝ}
theorem small_density (b w:ℕ) (tp:0<θ) (rp:0<r)
 {z:ℝ} (zp:0<z) (dp:0<σ):
 ∃s₀:ℝ,0<s₀∧∀s≤ s₀,Affordable b w θ s∧
  2^w*(2^w*(s/θ))≤σ∧2^w*(s/θ)≤r/2∧2^w*(s/θ)≤z/2 := by
 obtain ⟨x,xp,ok⟩ := affordable_pos b w tp
 let u := min (σ/2^w) (min (r/2) (z/2))
 have up:0<u := by unfold u;positivity
 refine ⟨min x (u/(2^w)*θ),by positivity,?_⟩
 intro s h
 obtain ⟨a,b⟩ := le_min_iff.mp h
 have le:2^w*(s/θ)≤u := (le_div_iff₀' (by positivity:(0:ℝ)<2^w)).mp
  ((div_le_iff₀ tp).mpr b)
 obtain ⟨l,m⟩ := le_min_iff.mp le
 exact ⟨ok _ a,(le_div_iff₀' (by positivity)).mp l,le_min_iff.mp m⟩
theorem offer_parameters (tp:0<θ) (vp:0<ν):
 ∃σ:ℝ,0<σ∧σ≤1∧256*σ≤1∧64*σ+128*σ≤ν*θ := by
 let σ := min (1/256) (ν*θ/192)
 have a:σ≤1/256 := min_le_left _ _
 have b:σ≤ν*θ/192 := min_le_right _ _
 exact ⟨σ,by unfold σ;positivity,by linarith,by linarith,by linarith⟩
theorem host_parameters (dp:1≤D):
 ∃r:ℝ,0<r∧r≤1∧∀ε≤r,(D:ℝ)*(r+2*ε)≤1 := by
 have p:(1:ℝ)≤D := by exact_mod_cast dp
 have pos:0<(D:ℝ) := by linarith
 let r := 1/(4*(D:ℝ))
 have eq:(D:ℝ)*r=1/4 := by unfold r;field_simp
 refine ⟨r,by unfold r;positivity,(div_le_one (by positivity)).mpr (by linarith),?_⟩
 intro ε b
 linarith [mul_le_mul_of_nonneg_left b pos.le]
theorem wide_enough (t w E:ℕ) (dp:0<σ):
 ∃J:ℕ,E≤J∧((t:ℝ)+1)*widthCost w≤σ*J := by
 obtain ⟨j,b⟩ := exists_nat_gt (((t:ℝ)+1)*widthCost w/σ)
 exact ⟨max E j,le_max_left _ _,(div_le_iff₀' dp).mp (b.le.trans (by
  exact_mod_cast le_max_right E j))⟩
end
end Designs.Trials
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
structure Die (α:Type) [Fintype α] where
 mass:α→ℝ
 positive:∀i,0≤ mass i
 norm:∑i,mass i=1
variable [Fintype α] [Fintype β] (D:Die α)
def Die.avg (f:α→ℝ) := ∑i,D.mass i*f i
def Die.prob (P:α→Prop) := D.avg fun i=>bit (P i)
theorem Die.const (c:ℝ):D.avg (fun _=>c)=c := by
 rw [avg,←sum_mul,D.norm,one_mul]
theorem Die.mono {f g:α→ℝ} (h:∀i,f i≤g i):D.avg f≤D.avg g :=
 sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (h i) (D.positive i)
theorem Die.congr {f g:α→ℝ} (h:∀i,f i=g i):D.avg f=D.avg g :=
 congrArg D.avg (funext h)
theorem Die.nn {f:α→ℝ} (h:∀i,0≤f i):0≤D.avg f :=
 (D.const 0).symm.le.trans (D.mono h)
theorem Die.add (f g:α→ℝ):
 D.avg (fun i=>f i+g i)=D.avg f+D.avg g := by
 simp only [avg,mul_add,sum_add_distrib]
theorem Die.sub (f g:α→ℝ):
 D.avg (fun i=>f i-g i)=D.avg f-D.avg g := by
 simp only [avg,mul_sub,sum_sub_distrib]
theorem Die.mul (c:ℝ) (f:α→ℝ):
 D.avg (fun i=>c*f i)=c*D.avg f := by
 rw [avg,avg,mul_sum]
 exact sum_congr rfl fun _ _=>mul_left_comm _ _ _
theorem Die.sum (S:Finset ι) (f:ι→α→ℝ):
 D.avg (fun i=>∑j∈S,f j i)=∑j∈S,D.avg (f j) := by
 simp only [avg,mul_sum]
 rw [sum_comm]
theorem Die.abs_le (f:α→ℝ): |D.avg f| ≤D.avg (fun i=> |f i|) := by
 apply (abs_sum_le_sum_abs _ _).trans
 exact sum_le_sum fun i _=>by rw [abs_mul,abs_of_nonneg (D.positive i)]
theorem Die.pos (P:α→Prop):0≤D.prob P := D.nn fun _=>bit_pos _
theorem Die.prop {P Q:α→Prop} (h:∀i,P i→Q i):D.prob P≤D.prob Q :=
 D.mono fun i=>bit_mono (h i)
theorem Die.sure {P:α→Prop} (h:∀i,P i):D.prob P=1 := by
 unfold prob
 exact (D.congr (g := fun _=>1) fun i=>bit_yes (h i)).trans (D.const 1)
theorem Die.never {P:α→Prop} (h:∀i,¬P i):D.prob P=0 := by
 unfold prob
 exact (D.congr (g := fun _=>0) fun i=>bit_no (h i)).trans (D.const 0)
theorem Die.upper (P:α→Prop):D.prob P≤1 :=
 (D.prop (Q := fun _=>True) (fun _ _=>trivial)).trans_eq (D.sure fun _=>trivial)
theorem Die.same {P Q:α→Prop} (e:∀i,P i↔Q i):D.prob P=D.prob Q :=
 congrArg D.prob (funext fun i=>propext (e i))
theorem Die.cover {I:Finset ι} {P:α→Prop} (Q:ι→α→Prop)
 (h:∀i,P i→∃j∈I,Q j i):D.prob P≤∑j∈I,D.prob (Q j) :=
 (D.mono (fun i=>bit_exists (h i))).trans_eq (D.sum I (fun j i=>bit (Q j i)))
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
def point:Die Unit where
 mass _ := 1
 positive _ := zero_le_one
 norm := by simp
def coin (p:ℝ) (hp:0≤p) (hl:p≤1):Die Bool where
 mass i := if i then p else 1-p
 positive i := by cases i<;>simp [hp,hl]
 norm := by simp
theorem coin_yes (hp:0≤p) (hl:p≤1):
 (coin p hp hl).prob (· =true)=p := by
 simp [Die.prob,Die.avg,coin,Draw.bit]
variable [Fintype α] [Fintype β] (D:Die α) (E:Die β)
def Die.prod (D:Die α) (E:Die β):Die (α×β) where
 mass i := D.mass i.1*E.mass i.2
 positive i := mul_nonneg (D.positive _) (E.positive _)
 norm := by
  rw [Fintype.sum_prod_type]
  simp_rw [←mul_sum,E.norm,mul_one,D.norm]
theorem Die.fubini (f:α×β→ℝ):
 (D.prod E).avg f=D.avg fun i=>E.avg fun j=>f (i,j) := by
 unfold avg
 rw [Fintype.sum_prod_type]
 simp only [prod,mul_assoc,mul_sum]
theorem Die.left (f:α→ℝ):(D.prod E).avg (fun i=>f i.1)=D.avg f := by
 rw [fubini]
 simp_rw [const]
theorem Die.right (g:β→ℝ):(D.prod E).avg (fun i=>g i.2)=E.avg g := by
 rw [fubini]
 exact D.const (E.avg g)
theorem Die.both (P:α→Prop) (Q:β→Prop):
 (D.prod E).prob (fun i=>P i.1∧Q i.2)=D.prob P*E.prob Q := by
 unfold prob
 rw [fubini,mul_comm,←D.mul]
 apply D.congr
 intro i
 by_cases p:P i
 ·simp [p,Draw.bit]
 simp [p,Draw.bit,const]
theorem Die.compl (P:α→Prop):
 D.prob (fun i=>¬P i)=1-D.prob P := by
 unfold prob
 rw [←D.const 1,←D.sub]
 exact D.congr fun i=>by by_cases p:P i<;>simp [p,Draw.bit]
theorem Die.first (P:α→Prop):(D.prod E).prob (fun i=>P i.1)=D.prob P :=
 D.left E (fun i=>bit (P i))
theorem Die.second (P:β→Prop):(D.prod E).prob (fun i=>P i.2)=E.prob P :=
 D.right E (fun i=>bit (P i))
theorem Die.constant_and (P:α→Prop) (Q:Prop):
 D.prob (fun i=>Q∧P i)=bit Q*D.prob P := by
 by_cases m:Q
 ·simp [m,Draw.bit]
 rw [D.never (fun i a=>m a.1),bit_no m,zero_mul]
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
theorem indicators (I:Finset ι) (q:ι→ℝ) (pos:∀j,0≤q j)
 (le:∀j,q j≤1):
 ∃(α:Type) (_:Fintype α) (D:Die α) (P:ι→α→Prop),
  ∀j∈I,D.prob (P j)=q j := by
 induction I using Finset.induction_on with
 | empty=>exact ⟨Unit,inferInstance,point,fun _ _=>False,by simp⟩
 | @insert i I m ih=>
   obtain ⟨α,inst,D,P,h⟩ := ih
   let E := coin (q i) (pos i) (le i)
   refine ⟨α×Bool,inferInstance,D.prod E,
    fun j x=>if j=i then x.2=true else P j x.1,?_⟩
   intro j hj
   rcases mem_insert.mp hj with rfl|jI
   ·simp only [ite_true]
    exact (D.second E (· =true)).trans (coin_yes (pos j) (le j))
   have ne:j≠i := by rintro rfl;contradiction
   simp only [if_neg ne]
   exact (D.first E (P j)).trans (h j jI)
theorem shared_coin [Fintype ι] (p:ℝ) (hp:0<p) (hl:p≤1)
 (q:ι→ℝ) (pos:∀j,0≤q j) (le:∀j,q j≤p):
 ∃(α:Type) (_:Fintype α) (D:Die α) (R:α→Prop) (Y:ι→α→Prop),
  D.prob R=p∧(∀j x,Y j x→R x)∧∀j,D.prob (Y j)=q j := by
 obtain ⟨α,inst,D,P,h⟩ := indicators univ (fun j=>q j/p)
  (fun j=>div_nonneg (pos _) hp.le) (fun j=>(div_le_one hp).mpr (le j))
 let E := coin p hp.le hl
 refine ⟨Bool×α,inferInstance,E.prod D,fun x=>x.1=true,
  fun j x=>x.1=true∧P j x.2,(E.first D (· =true)).trans (coin_yes _ _),
  fun _ _ h=>h.1,?_⟩
 intro j
 rw [E.both D (· =true) (P j),h j (mem_univ _)]
 exact (congrArg (· *(q j/p)) (coin_yes hp.le hl)).trans (mul_div_cancel₀ _ hp.ne')
theorem exponential_coin [Fintype ι] (hp:0<p) (hl:p≤1)
 (w:ι→ℝ) (pos:∀j,0≤a*w j) (le:∀j,a*w j≤p):
 ∃(α:Type) (_:Fintype α) (D:Die α) (R:α→Prop) (Y:ι→α→Prop),
  D.prob R=p∧(∀j x,Y j x→R x)∧
  ∀j,D.prob (fun x=>¬Y j x)=exp (-(a*w j)) := by
 obtain ⟨α,inst,D,R,Y,r,m,f⟩ := shared_coin p hp hl (fun j=>1-exp (-(a*w j)))
  (fun j=>sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (pos j))))
  (fun j=>by linarith [le j,add_one_le_exp (-(a*w j))])
 exact ⟨α,inst,D,R,Y,r,m,fun j=>by rw [D.compl,f j,sub_sub_cancel]⟩
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
variable [Fintype α] [Fintype β] [DecidableEq γ]
 {V U:Finset γ} {z:γ} {D:Die α} {E:Die β} {X:α→Finset γ}
def extend (z:γ) (X:α→Finset γ) (P:β→Prop) (i:α×β) :=
 if P i.2 then insert z (X i.1) else X i.1
omit [Fintype α] [Fintype β] in
theorem extend_sub (h:∀i,X i⊆V) (P:β→Prop) (i:α×β):
 extend z X P i⊆insert z V := by
 unfold extend
 split
 ·exact insert_subset_insert _ (h _)
 exact (h _).trans (subset_insert _ _)
omit [Fintype α] [Fintype β] in
theorem extend_mono {Y:α→Finset γ} {P Q:β→Prop}
 (h:∀i,X i⊆Y i) (pq:∀i,P i→Q i) (i:α×β):
 extend z X P i⊆extend z Y Q i := by
 unfold extend
 by_cases p:P i.2
 ·rw [if_pos p,if_pos (pq _ p)]
  exact insert_subset_insert _ (h _)
 rw [if_neg p]
 split
 ·exact (h _).trans (subset_insert _ _)
 exact h _
theorem erase_subset_iff:U.erase z⊆V↔U⊆insert z V := by
 constructor
 ·intro h x m
  by_cases l:x=z
  ·exact mem_insert.mpr (.inl l)
  exact mem_insert.mpr (.inr (h (mem_erase.mpr ⟨l,m⟩)))
 exact fun h _ m=>(mem_insert.mp (h (mem_erase.mp m).2)).resolve_left (mem_erase.mp m).1
theorem extend_has (m:z∉V) (sub:∀i,X i⊆V) (P:β→Prop)
 (pr:E.prob P=p)
 (h:∀U⊆V,D.prob (fun i=>U⊆X i)=p^U.card)
 (l:U⊆insert z V):
 (D.prod E).prob (fun i=>U⊆extend z X P i)=p^U.card := by
 by_cases u:z∈U
 ·have v:U.erase z⊆V := erase_subset_iff.mpr l
  have eq:∀i,U⊆extend z X P i↔U.erase z⊆X i.1∧P i.2 := by
   intro i
   unfold extend
   split
   ·rename_i p
    simp only [p,and_true,erase_subset_iff]
   rename_i p
   exact iff_of_false (fun a=>m (sub _ (a u))) (fun a=>p a.2)
  rw [(D.prod E).same eq,D.both E (fun i=>U.erase z⊆X i) P,h _ v,pr,
   ←pow_succ,card_erase_add_one u]
 have v:U⊆V := fun _ q=>(mem_insert.mp (l q)).resolve_left (by rintro rfl;contradiction)
 have eq:∀i,U⊆extend z X P i↔U⊆X i.1 := by
  intro i
  unfold extend
  split
  ·rw [←erase_subset_iff,erase_eq_of_notMem u]
  rfl
 rw [(D.prod E).same eq,D.first E (fun i=>U⊆X i),h _ v]
theorem extend_miss (m:z∉V) (sub:∀i,X i⊆V) (P:β→Prop)
 {w:γ→ℝ} (pr:E.prob (fun i=>¬P i)=exp (-(a*w z)))
 (h:∀U⊆V,D.prob (fun i=>Disjoint U (X i))=exp (-(a*∑z∈U,w z)))
 (l:U⊆insert z V):
 (D.prod E).prob (fun i=>Disjoint U (extend z X P i))=exp (-(a*∑z∈U,w z)) := by
 by_cases u:z∈U
 ·have v:U.erase z⊆V := erase_subset_iff.mpr l
  have eq:∀i,Disjoint U (extend z X P i)↔Disjoint (U.erase z) (X i.1)∧¬P i.2 := by
   intro i
   have nz:z∉X i.1 := fun j=>m (sub _ j)
   have q:Disjoint U (X i.1)↔Disjoint (U.erase z) (X i.1) := by
    conv=>lhs;rw [←insert_erase u,disjoint_insert_left]
    simp [nz]
   unfold extend
   split
   ·rename_i h
    simp [u,h]
   rename_i h
   simp [q,h]
  rw [(D.prod E).same eq,D.both E (fun i=>Disjoint (U.erase z) (X i)) (fun i=>¬P i),
   h _ v,pr,←exp_add,←sum_erase_add U w u,mul_add,neg_add]
 have v:U⊆V := fun _ q=>(mem_insert.mp (l q)).resolve_left (by rintro rfl;contradiction)
 have eq:∀i,Disjoint U (extend z X P i)↔Disjoint U (X i.1) := by
  intro i
  unfold extend
  split
  ·simp [disjoint_insert_right,u]
  rfl
 rw [(D.prod E).same eq,D.first E (fun i=>Disjoint U (X i)),h _ v]
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
variable [Fintype ι]
theorem sample_round [DecidableEq γ] (V:Finset γ) (w:ι→γ→ℝ)
 (hp:0<p) (hl:p≤1) (lo:∀j z,0≤a*w j z) (hi:∀j z,a*w j z≤p):
 ∃(α:Type) (_:Fintype α) (D:Die α) (X:α→Finset γ) (Y:ι→α→Finset γ),
  (∀i,X i⊆V)∧(∀j i,Y j i⊆X i)∧
  (∀U⊆V,D.prob (fun i=>U⊆X i)=p^U.card)∧
  ∀j,∀U⊆V,D.prob (fun i=>Disjoint U (Y j i))=exp (-(a*∑z∈U,w j z)) := by
 induction V using Finset.induction_on with
 | empty=>
   refine ⟨Unit,inferInstance,point,fun _=> ∅,fun _ _=> ∅,fun _=>Subset.refl _,fun _ _=>Subset.refl _,
    fun U h=>?_,fun j U h=>?_⟩
   ·rw [subset_empty.mp h,card_empty,pow_zero]
    exact point.sure fun _=>empty_subset _
   rw [subset_empty.mp h,sum_empty,mul_zero,neg_zero,exp_zero]
   exact point.sure fun _=>by simp
 | @insert z V m ih=>
   obtain ⟨α,inst,D,X,Y,sub,incl,test,miss⟩ := ih
   obtain ⟨β,binst,E,R,P,pr,g,o⟩ :=
    exponential_coin (a := a) hp hl (fun j=>w j z) (fun j=>lo j z) (fun j=>hi j z)
   refine ⟨α×β,inferInstance,D.prod E,extend z X R,fun j=>extend z (Y j) (P j),
    extend_sub sub R,fun j=>extend_mono (incl j) (g j),
    fun U l=>extend_has m sub R pr test l,?_⟩
   exact fun j U l=>extend_miss m (fun i=>(incl j i).trans (sub i)) (P j) (o j) (miss j) l
def Spread [Fintype α] (D:Die α) (X:α→Finset γ) (p:ℝ) :=
 ∀U,D.prob (fun i=>U⊆X i)≤p^U.card
def Avoids [Fintype α] (D:Die α) (Y:α→Finset γ) (w:γ→ℝ) (a:ℝ) :=
 ∀U:Finset γ,D.prob (fun i=>Disjoint U (Y i))=exp (-(a*∑z∈U,w z))
theorem common_round [Fintype γ] (w:ι→γ→ℝ)
 (hp:0<p) (hl:p≤1) (lo:∀j z,0≤a*w j z) (hi:∀j z,a*w j z≤p):
 ∃(α:Type) (_:Fintype α) (D:Die α) (X:α→Finset γ) (Y:ι→α→Finset γ),
  Spread D X p∧∀j,(∀i,Y j i⊆X i)∧Avoids D (Y j) (w j) a := by
 obtain ⟨α,inst,D,X,Y,_,incl,test,miss⟩ := sample_round univ w hp hl lo hi
 exact ⟨α,inst,D,X,Y,fun U=>(test U (subset_univ _)).le,
  fun j=>⟨incl j,fun U=>miss j U (subset_univ _)⟩⟩
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
variable [Fintype α] [Fintype β] {D:Die α} {E:Die β}
 {U:α→Finset γ} {V:β→Finset γ}
theorem Spread.sub (h:Spread D U p) {W:α→Finset γ} (s:∀i,W i⊆U i):
 Spread D W p :=
 fun T=>(D.prop (fun i x=>Subset.trans x (s i))).trans (h T)
theorem Spread.combine [DecidableEq γ] (h:Spread D U c) (g:Spread E V p)
 (hp:0≤p) (l:p≤c):
 Spread (D.prod E) (fun i=>U i.1∪V i.2) (2*c) := by
 intro T
 let f := fun S:Finset γ=>fun i:α×β=>S⊆U i.1∧T \ S⊆V i.2
 have bound:∀S∈T.powerset,(D.prod E).prob (f S)≤c^T.card := by
  intro S m
  unfold f
  rw [D.both E (fun i=>S⊆U i) (fun i=>T \ S⊆V i)]
  have hc := hp.trans l
  refine (mul_le_mul (h S) ((g _).trans (pow_le_pow_left₀ hp l _))
   (E.pos _) (pow_nonneg hc _)).trans_eq ?_
  rw [←pow_add,card_sdiff_of_subset (mem_powerset.mp m),
   Nat.add_sub_of_le (card_le_card (mem_powerset.mp m))]
 apply le_trans _ ((sum_le_sum bound).trans_eq (by
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_pow]))
 apply Die.cover _ f
 intro i m
 refine ⟨T∩U i.1,mem_powerset.mpr inter_subset_left,inter_subset_right,?_⟩
 intro x mx
 obtain ⟨t,y⟩ := mem_sdiff.mp mx
 exact (mem_union.mp (m t)).resolve_left (fun j=>y (mem_inter.mpr ⟨t,j⟩))
theorem Spread.pair [DecidableEq γ] (h:Spread D U p) {x y:γ} (ne:x≠y):
 D.prob (fun i=>x∈U i∧y∈U i)≤p^2 := by
 simpa [ne,insert_subset_iff] using h {x,y}
theorem Die.size (D:Die α) (U:α→Finset γ) [Fintype γ]:
 D.avg (fun i=>((U i).card:ℝ))=∑x,D.prob (fun i=>x∈U i) := by
 refine Eq.trans ?_ (D.sum univ (fun x i=>bit (x∈U i)))
 apply D.congr
 intro i
 have q:(univ.filter fun x=>x∈U i)=U i := by ext;simp
 conv=>lhs;rw [←q,←sum_boole]
 exact sum_congr rfl fun x _=>by by_cases m:x∈U i<;>simp [Draw.bit,m]
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
def trace (t:ℕ) (T:Face n k) := tile t T.val
@[simp] theorem in_trace:e∈trace t T↔e.val⊆T.val := by simp [trace,tile]
theorem trace_size (t:ℕ) (T:Face n k):(trace t T).card=k.choose t := by
 rw [trace,tile_size,T.property]
def around (k:ℕ) (e:Face n t) := (univ:Family n k).filter fun T=>e.val⊆T.val
@[simp] theorem in_around:T∈around k e↔e.val⊆T.val := by simp [around]
theorem around_limit (ht:t≤k) (e:Face n t):(around k e).card≤n^(k-t) := by
 change degree (univ:Family n k) e.val≤_
 rw [full_degree e ht]
 exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le n t) _)
def conflicts (t:ℕ) (T:Face n k) :=
 ((trace t T).biUnion (around k)).erase T
theorem conflicts_limit (ht:t≤k) (T:Face n k):
 (conflicts t T).card≤k.choose t*n^(k-t) := by
 apply (card_le_card (erase_subset _ _)).trans
 apply card_biUnion_le.trans
 exact (sum_le_sum fun e _=>around_limit ht e).trans_eq
  (by rw [sum_const,Nat.nsmul_eq_mul,trace_size])
def alone (t:ℕ) (X:Family n k) := X.filter fun T=>Disjoint (conflicts t T) X
theorem alone_packs (X:Family n k) (t:ℕ):IsPacking t (alone t X) := by
 apply Finset.sup_le
 intro e _
 apply card_le_one.mpr
 intro B bg T tg
 obtain ⟨a,b⟩ := mem_filter.mp bg
 obtain ⟨c,d⟩ := mem_filter.mp tg
 by_contra ne
 have z:T∈conflicts t B := mem_erase.mpr ⟨Ne.symm ne,mem_biUnion.mpr
  ⟨e,in_trace.mpr b,in_around.mpr d⟩⟩
 exact disjoint_left.mp (mem_filter.mp a).2 z (mem_filter.mp c).1
variable [Fintype α] {D:Die α} {R:α→Family n k}
theorem Spread.loss (h:Spread D R p) (ht:t≤k) (T:Face n k):
 D.prob (fun i=>T∈R i \ alone t (R i))≤
  (k.choose t:ℝ)*(n:ℝ)^(k-t)*p^2 := by
 have cost:∀B∈conflicts t T,D.prob (fun i=>T∈R i∧B∈R i)≤p^2 :=
  fun _ m=>h.pair (Ne.symm (mem_erase.mp m).1)
 refine (D.cover (I := conflicts t T) (fun B i=>T∈R i∧B∈R i) ?_).trans
  ((sum_le_sum cost).trans ?_)
 ·intro i m
  obtain ⟨x,l⟩ := mem_sdiff.mp m
  have no:¬Disjoint (conflicts t T) (R i) := fun y=>l (mem_filter.mpr ⟨x,y⟩)
  obtain ⟨B,m,b⟩ := not_disjoint_iff.mp no
  exact ⟨B,m,x,b⟩
 rw [sum_const,nsmul_eq_mul]
 exact mul_le_mul_of_nonneg_right (by exact_mod_cast conflicts_limit ht T) (sq_nonneg _)
theorem Spread.collisions (h:Spread D R p) (ht:t≤k):
 D.avg (fun i=>((R i \ alone t (R i)).card:ℝ))≤
  (k.choose t:ℝ)*((n:ℝ)^(k-t)*p)^2*(n:ℝ)^t := by
 rw [D.size]
 apply (sum_le_sum (fun T _=>h.loss ht T)).trans
 rw [sum_const,nsmul_eq_mul,card_univ,face_count,N]
 have le:(n.choose k:ℝ)≤(n:ℝ)^(k-t)*(n:ℝ)^t := by
  rw [←pow_add,Nat.sub_add_cancel ht]
  exact_mod_cast Nat.choose_le_pow _ _
 exact (mul_le_mul_of_nonneg_right le (by positivity:
  0≤(k.choose t:ℝ)*(n:ℝ)^(k-t)*p^2)).trans_eq (by ring)
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
def through (K:Family n k) (e:Face n t) := K.filter fun B=>e∈trace t B
theorem through_iff:B∈through K e↔B∈K∧e∈trace t B := mem_filter
structure Weights (A:Family n t) (F K:Family n k) (w:Face n k→ℝ) (C:ℝ):Prop where
 good:K⊆legal A F
 pos:∀B,0≤w B
 cap:∀B,w B*(n:ℝ)^(k-t)≤C
 rows:∀e∈A,∑B∈through K e,w B=1
def PairBound (t:ℕ) (K:Family n k) (w:Face n k→ℝ) (δ:ℝ) :=
 ∀e u:Face n t,e≠u→∑B∈through K e with u∈trace t B,w B≤δ
theorem Weights.inside (h:Weights A F K w C) (m:B∈K):trace t B⊆A :=
 fun _ v=>(mem_filter.mp (h.good m)).2.2 _ (in_trace.mp v)
theorem Weights.pairs (h:Weights A F K w C) (ht:t<k)
 (hn:2*k≤n) (cp:0<C) (le:2*(k-t:ℕ)*C≤δ*(n:ℝ)):
 PairBound t K w δ := by
 intro e u ne
 let R := (through K e).filter fun B=>u∈trace t B
 have v:R.card=overlap K e u := by simp only [R,through,filter_filter,in_trace,overlap]
 have size:n*R.card≤2*(n^(k-t)*(k-t)) := by
  rw [v]
  apply (Nat.mul_le_mul_right _ (show n≤2*(n-t) by omega)).trans
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact (overlap_bound K ne ht (by omega)).trans
   (Nat.mul_le_mul_right _ ((Nat.choose_le_pow _ _).trans
     (Nat.pow_le_pow_left (Nat.sub_le n t) _)))
 have np:0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
 have sc:(n:ℝ)*R.card≤2*((n:ℝ)^(k-t)*((k-t:ℕ):ℝ)) := by exact_mod_cast size
 have total:(∑B∈R,w B)*(n:ℝ)^(k-t)≤R.card*C := by
  rw [sum_mul]
  exact (sum_le_sum fun B _=>h.cap B).trans_eq (by rw [sum_const,nsmul_eq_mul])
 apply le_of_mul_le_mul_right _ (pow_pos np (k-t))
 apply total.trans
 apply le_of_mul_le_mul_left _ np
 rw [←mul_assoc]
 refine (mul_le_mul_of_nonneg_right sc cp.le).trans ?_
 convert mul_le_mul_of_nonneg_right le (pow_pos np (k-t)).le using 1<;>ring
theorem PairBound.many (h:PairBound t K w δ) (pos:∀B,0≤w B)
 (no:e∉S):
 ∑B∈through K e with ¬Disjoint S (trace t B),w B≤S.card*δ := by
 have fold:∀B,w B*bit (¬Disjoint S (trace t B))≤
  ∑u∈S,w B*bit (u∈trace t B) := by
  intro B
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (bit_exists (fun m=>not_disjoint_iff.mp m)) (pos B)
 have c := sum_le_sum (s := through K e) fun B _=>fold B
 rw [sum_comm (s := through K e) (t := S)] at c
 have l (u) (m:u∈S):(∑B∈through K e with u∈trace t B,w B)≤δ :=
  h e u (by rintro rfl;contradiction)
 have bound := sum_le_sum l
 rw [sum_const,nsmul_eq_mul] at bound
 simp only [Draw.bit,mul_ite,mul_one,mul_zero,←sum_filter] at c
 exact c.trans bound
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
def liveWeight (w:Face n k→ℝ) (L:Family n t) (B:Face n k) :=
 w B*bit (trace t B⊆L)
def volume (K:Family n k) (w:Face n k→ℝ) (e:Face n t) (L:Family n t) :=
 ∑B∈through K e,liveWeight w L B
def hit (K:Family n k) (S:Family n t) :=
 K.filter fun B=>¬Disjoint S (trace t B)
def rate (K:Family n k) (w:Face n k→ℝ) (S L:Family n t) :=
 ∑B∈hit K S,liveWeight w L B
theorem live_bound (pos:∀B,0≤w B) (L:Family n t) (T:Face n k):
 0≤liveWeight w L T∧liveWeight w L T≤w T := by
 unfold liveWeight Draw.bit
 split<;>simp [pos]
theorem rate_nn (pos:∀B,0≤w B) (K:Family n k) (S L:Family n t):
 0≤rate K w S L :=
 sum_nonneg fun T _=>(live_bound pos L T).1
theorem volume_zero (m:e∉L) (K:Family n k) (w:Face n k→ℝ):
 volume K w e L=0 := by
 apply sum_eq_zero
 intro T t
 have v:¬trace _ T⊆L := fun h=>m (h (through_iff.mp t).2)
 rw [liveWeight,bit_no v,mul_zero]
theorem rate_insert (K:Family n k) (w:Face n k→ℝ) (e:Face n t) (S L:Family n t):
 rate K w (insert e S) L+
  (∑B∈through K e∩hit K S,liveWeight w L B)=volume K w e L+rate K w S L := by
 have u:hit K (insert e S)=through K e∪hit K S := by
  ext T
  simp only [hit,mem_filter,disjoint_insert_left,not_and_or,not_not,mem_union,through_iff]
  tauto
 unfold rate volume
 rw [u,sum_union_inter]
theorem PairBound.rate_error (h:PairBound t K w δ) (pos:∀B,0≤w B)
 (dp:0≤δ) (S L:Family n t):
 |rate K w S L-∑e∈S,volume K w e L| ≤(S.card:ℝ)^2*δ := by
 induction S using Finset.induction_on with
 | empty=>simp [rate,hit]
 | @insert e S m ih=>
   let R := through K e∩hit K S
   have sub:R⊆(through K e).filter fun T=>¬Disjoint S (trace t T) :=
    fun _ a=>mem_filter.mpr ⟨(mem_inter.mp a).1,(mem_filter.mp (mem_inter.mp a).2).2⟩
   have l:0≤∑B∈R,liveWeight w L B :=
    sum_nonneg fun B _=>(live_bound pos L B).1
   have u:(∑B∈R,liveWeight w L B)≤S.card*δ :=
    (sum_le_sum (fun B _=>(live_bound pos L B).2)).trans
      ((sum_le_sum_of_subset_of_nonneg sub (fun B _ _=>pos B)).trans (h.many pos m))
   have eq := rate_insert K w e S L
   rw [sum_insert m,card_insert_of_notMem m,Nat.cast_add,Nat.cast_one]
   have sl:(S.card:ℝ)*δ≤(S.card:ℝ)*δ+(S.card:ℝ)*δ+δ := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) dp]
   rw [abs_le] at ih ⊢
   dsimp [R] at l u
   constructor<;>linarith only [ih.1,ih.2,l,u,eq,sl]
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable [Fintype α] {D:Die α} {V:α→Family n t} {h:ℕ}
def Accurate (D:Die α) (V:α→Family n t) (A:Family n t) (h:ℕ) (s δ:ℝ) :=
 ∀S⊆A,S.card≤h→ |D.prob (fun i=>S⊆V i)-s^S.card| ≤δ
theorem Accurate.one (acc:Accurate D V A h s δ) (l:1≤h) (m:e∈A):
 D.prob (fun i=>e∈V i)≤ s+δ := by
 have a := (abs_le.mp (acc {e} (singleton_subset_iff.mpr m) (by simpa using l))).2
 simp only [singleton_subset_iff,card_singleton,pow_one] at a
 linarith
theorem Weights.first (f:Weights A F K w C) (m:e∈A)
 (acc:Accurate D V A h s δ) (l:k.choose t≤h):
 s^(k.choose t)-δ≤D.avg (fun i=>volume K w e (V i)) := by
 have low (T) (mt:T∈through K e):
  w T*(s^(k.choose t)-δ)≤D.avg (fun i=>liveWeight w (V i) T) := by
  have a := (abs_le.mp (acc _ (f.inside (through_iff.mp mt).1)
   ((trace_size t T).trans_le l))).1
  rw [trace_size] at a
  unfold liveWeight
  rw [D.mul]
  apply mul_le_mul_of_nonneg_left _ (f.pos _)
  unfold Die.prob at a
  linarith
 unfold volume
 rw [D.sum _ (fun T i=>liveWeight w (V i) T)]
 refine le_trans ?_ (sum_le_sum low)
 rw [←sum_mul,f.rows e m,one_mul]
theorem joined_size (a:e∈trace t B) (b:e∈trace t T)
 (sep:Disjoint ((trace t B).erase e) (trace t T)):
 (trace t B∪trace t T).card=k.choose t+(k.choose t-1) := by
 have eq:trace t B∪trace t T=(trace t B).erase e∪trace t T := by
  ext x
  by_cases p:x=e
  ·simp [p,b]
  simp [p]
 rw [eq,card_union_of_disjoint sep,card_erase_of_mem a,trace_size,trace_size,add_comm]
theorem Accurate.joint (acc:Accurate D V A h s δ) (f:Weights A F K w C)
 (l:2*k.choose t≤h) (sp:0≤ s) (dp:0≤δ)
 (a:B∈through K e) (b:T∈through K e):
 D.prob (fun i=>trace t B∪trace t T⊆V i)≤
  s^(k.choose t+(k.choose t-1))+δ+
    bit (¬Disjoint ((trace t B).erase e) (trace t T)) := by
 by_cases sep:Disjoint ((trace t B).erase e) (trace t T)
 ·have eq := joined_size (through_iff.mp a).2 (through_iff.mp b).2 sep
  have q := (abs_le.mp (acc _
   (union_subset (f.inside (through_iff.mp a).1) (f.inside (through_iff.mp b).1))
   (eq.trans_le (by omega)))).2
  rw [eq] at q
  rw [bit_no (not_not_intro sep)]
  linarith
 rw [bit_yes sep]
 exact (D.upper _).trans (le_add_of_nonneg_left (by positivity))
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable [Fintype α] {D:Die α} {V:α→Family n t} {h:ℕ}
theorem pair_avg (D:Die α) (V:α→Family n t) (w:Face n k→ℝ) (B T:Face n k):
 D.avg (fun i=>liveWeight w (V i) B*liveWeight w (V i) T)=
  w B*(w T*D.prob (fun i=>trace t B∪trace t T⊆V i)) := by
 unfold Die.prob
 rw [←D.mul,←D.mul]
 apply D.congr
 intro i
 by_cases b:trace t B⊆V i<;>by_cases q:trace t T⊆V i<;>
  simp [liveWeight,Draw.bit,union_subset_iff,b,q]
theorem Weights.cross (f:Weights A F K w C) (m:e∈A)
 (acc:Accurate D V A h s δ) (l:2*k.choose t≤h)
 (sp:0≤ s) (dp:0≤δ) (pairs:PairBound t K w δ)
 (a:B∈through K e):
 D.avg (fun i=>liveWeight w (V i) B*volume K w e (V i))≤
  w B*(s^(k.choose t+(k.choose t-1))+δ+(k.choose t:ℝ)*δ) := by
 unfold volume
 simp_rw [mul_sum]
 rw [D.sum _ (fun T i=>liveWeight w (V i) B*liveWeight w (V i) T)]
 simp_rw [pair_avg]
 rw [←mul_sum]
 apply mul_le_mul_of_nonneg_left _ (f.pos B)
 apply (sum_le_sum (fun T p=>mul_le_mul_of_nonneg_left
  (acc.joint f l sp dp a p) (f.pos T))).trans
 simp only [mul_add,sum_add_distrib,←sum_mul,f.rows _ m,one_mul]
 apply add_le_add le_rfl
 have r := pairs.many f.pos (notMem_erase e (trace t B))
 have size:((trace t B).erase e).card≤k.choose t :=
  (card_le_card (erase_subset _ _)).trans_eq (trace_size t B)
 simp only [Draw.bit,mul_ite,mul_one,mul_zero,←sum_filter]
 exact r.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) dp)
theorem Weights.second (f:Weights A F K w C) (m:e∈A)
 (acc:Accurate D V A h s δ) (l:2*k.choose t≤h)
 (sp:0≤ s) (dp:0≤δ) (pairs:PairBound t K w δ):
 D.avg (fun i=>volume K w e (V i)^2)≤
  s^(k.choose t+(k.choose t-1))+δ+(k.choose t:ℝ)*δ := by
 have eq:∀i,volume K w e (V i)^2=
  ∑B∈through K e,liveWeight w (V i) B*volume K w e (V i) :=
  fun i=>by rw [←sum_mul,sq];rfl
 rw [D.congr eq,D.sum _ (fun B i=>liveWeight w (V i) B*volume K w e (V i))]
 apply (sum_le_sum (fun B mB=>f.cross m acc l sp dp pairs mB)).trans
 rw [←sum_mul,f.rows _ m,one_mul]
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable [Fintype α] {D:Die α} {V:α→Family n t} {h:ℕ}
def residual (K:Family n k) (w:Face n k→ℝ) (s:ℝ) (e:Face n t) (L:Family n t) :=
 volume K w e L-s^(k.choose t-1)*bit (e∈L)
theorem residual_sq (K:Family n k) (w:Face n k→ℝ) (s:ℝ) (e:Face n t)
 (L:Family n t):
 residual K w s e L^2=volume K w e L^2 -
  2*s^(k.choose t-1)*volume K w e L+(s^(k.choose t-1))^2*bit (e∈L) := by
 unfold residual
 by_cases m:e∈L
 ·rw [bit_yes m]
  ring
 rw [bit_no m,volume_zero m]
 ring
theorem variance_calc {b:ℕ} {x y z:ℝ} (bp:1≤b)
 (sp:0≤ s) (sl:s≤1) (dp:0≤δ)
 (first:s^b-δ≤x) (second:y≤ s^(b+(b-1))+δ+(b:ℝ)*δ) (unit:z≤ s+δ):
 y-2*s^(b-1)*x+(s^(b-1))^2*z≤(b+4:ℝ)*δ := by
 have v:s^b=s^(b-1)*s := by rw [←pow_succ,Nat.sub_add_cancel bp]
 rw [pow_add,v] at second
 rw [v] at first
 have h := pow_le_one₀ sp sl (n := b-1)
 have i := pow_le_one₀ (pow_nonneg sp (b-1)) h (n := 2)
 have a := mul_le_mul_of_nonneg_left first (by positivity:0≤2*s^(b-1))
 have b' := mul_le_mul_of_nonneg_left unit (sq_nonneg (s^(b-1)))
 linarith only [second,a,b',mul_le_mul_of_nonneg_right h dp,mul_le_mul_of_nonneg_right i dp]
theorem Weights.variance (f:Weights A F K w C) (m:e∈A) (ht:t≤k)
 (acc:Accurate D V A h s δ) (l:2*k.choose t≤h)
 (sp:0≤ s) (sl:s≤1) (dp:0≤δ) (pairs:PairBound t K w δ):
 D.avg (fun i=>residual K w s e (V i)^2)≤((k.choose t:ℝ)+4)*δ := by
 have bp := Nat.choose_pos ht
 simp_rw [residual_sq]
 rw [D.add,D.sub,D.mul,D.mul]
 exact variance_calc bp sp sl dp (f.first m acc (by omega))
  (f.second m acc l sp dp pairs) (acc.one (by omega) m)
theorem Die.deviation (D:Die α) (f:α→ℝ) (ep:0<ε)
 (sq:D.avg (fun i=>f i^2)≤ε^2):
 D.avg (fun i=> |f i|)≤ε := by
 have h:∀i,2*ε*|f i| ≤f i^2+ε^2 := by
  intro i
  nlinarith only [sq_nonneg (|f i|-ε),sq_abs (f i)]
 have q := D.mono h
 rw [D.mul,D.add,D.const] at q
 apply le_of_mul_le_mul_left _ (show 0<2*ε by positivity)
 linarith only [q,sq]
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
def active (K:Family n k) (L:Family n t) (Y:Family n k) :=
 Y.filter fun T=>T∈K∧trace t T⊆L
def nextRows (K:Family n k) (L:Family n t) (Y:Family n k) :=
 L \ covered t (active K L Y)
def danger (K:Family n k) (S L:Family n t) :=
 (hit K S).filter fun T=>trace t T⊆L
theorem danger_sum (K:Family n k) (S L:Family n t) (w:Face n k→ℝ):
 ∑T∈danger K S L,w T=rate K w S L := by
 simp only [danger,rate,liveWeight,Draw.bit,mul_ite,mul_one,mul_zero,sum_filter]
theorem survive_iff:
 S⊆nextRows K L Y↔S⊆L∧Disjoint (danger K S L) Y := by
 constructor
 ·intro m
  refine ⟨m.trans sdiff_subset,disjoint_left.mpr ?_⟩
  intro T q y
  obtain ⟨h,l⟩ := mem_filter.mp q
  obtain ⟨k,d⟩ := mem_filter.mp h
  obtain ⟨e,es,et⟩ := not_disjoint_iff.mp d
  exact (mem_sdiff.mp (m es)).2
   (Thin.cover_mem.mpr ⟨T,mem_filter.mpr ⟨y,k,l⟩,in_trace.mp et⟩)
 rintro ⟨m,d⟩ e es
 refine mem_sdiff.mpr ⟨m es,?_⟩
 intro c
 obtain ⟨T,h,l⟩ := Thin.cover_mem.mp c
 obtain ⟨y,k,s⟩ := mem_filter.mp h
 exact disjoint_left.mp d (mem_filter.mpr ⟨mem_filter.mpr ⟨k,
  not_disjoint_iff.mpr ⟨e,es,in_trace.mpr l⟩⟩,s⟩) y
variable [Fintype α] [Fintype β] {E:Die β} {Z:β→Family n k}
theorem Avoids.step (av:Avoids E Z w a) (K:Family n k) (S L:Family n t):
 E.prob (fun i=>S⊆nextRows K L (Z i))=
  bit (S⊆L)*exp (-(a*rate K w S L)) := by
 rw [E.same (fun i=>survive_iff (S := S) (K := K) (L := L) (Y := Z i)),
  E.constant_and (fun i=>Disjoint (danger K S L) (Z i)) (S⊆L),av _,danger_sum]
theorem Avoids.survival (av:Avoids E Z w a) (D:Die α) (V:α→Family n t)
 (K:Family n k) (S:Family n t):
 (D.prod E).prob (fun i=>S⊆nextRows K (V i.1) (Z i.2))=
   D.avg (fun i=>bit (S⊆V i)*exp (-(a*rate K w S (V i)))) := by
 rw [Die.prob,D.fubini]
 exact D.congr fun i=>av.step K S (V i)
theorem decay_diff {x y:ℝ} (xp:0≤x) (yp:0≤y):
 |exp (-x)-exp (-y)| ≤ |x-y| := by
 have half (u v:ℝ) (up:0≤u):exp (-u)-exp (-v)≤ |v-u| := by
  have q := mul_le_mul_of_nonneg_left (add_one_le_exp (u-v)) (exp_pos (-u)).le
  rw [←exp_add,show -u+(u-v)= -v by ring] at q
  have h := mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (show -u≤0 from
   neg_nonpos.mpr up)) (abs_nonneg (v-u))
  have l := mul_le_mul_of_nonneg_left (le_abs_self (v-u)) (exp_pos (-u)).le
  linarith only [q,h,l]
 exact abs_sub_le_iff.mpr ⟨by rw [abs_sub_comm];exact half x y xp,half y x yp⟩
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable [Fintype α] {D:Die α} {V:α→Family n t} {h:ℕ}
def nextDensity (b:ℕ) (a s:ℝ) := s*exp (-(a*s^(b-1)))
theorem next_power (b j:ℕ) (a s:ℝ):
 nextDensity b a s^j=exp (-(a*((j:ℝ)*s^(b-1))))*s^j := by
 rw [nextDensity,mul_pow,←exp_nat_mul,mul_comm]
 congr 2
 ring
theorem PairBound.change (h:PairBound t K w δ) (pos:∀B,0≤w B)
 (dp:0≤δ) (ap:0≤a) (al:a≤1) (sp:0≤ s) (S L:Family n t):
 |bit (S⊆L)*exp (-(a*rate K w S L)) -
   exp (-(a*((S.card:ℝ)*s^(k.choose t-1))))*bit (S⊆L)| ≤
   (S.card:ℝ)^2*δ+∑e∈S,|residual K w s e L| := by
 by_cases m:S⊆L
 ·rw [bit_yes m,one_mul,mul_one]
  apply (decay_diff (mul_nonneg ap (rate_nn pos _ _ _)) (by positivity)).trans
  rw [←mul_sub,abs_mul,abs_of_nonneg ap]
  apply (mul_le_of_le_one_left (abs_nonneg _) al).trans
  apply (abs_sub_le _ (∑e∈S,volume K w e L) _).trans
  apply add_le_add (h.rate_error pos dp S L)
  have eq:(∑e∈S,residual K w s e L)=
   (∑e∈S,volume K w e L)-S.card*s^(k.choose t-1) := by
   unfold residual
   rw [sum_sub_distrib,sum_congr (s₁ := S) (f := fun e=>s^(k.choose t-1)*bit (e∈L))
    rfl (fun e v=>by rw [bit_yes (m v),mul_one]:∀e∈S,
     s^(k.choose t-1)*bit (e∈L)=s^(k.choose t-1)),sum_const,nsmul_eq_mul]
  rw [←eq]
  exact abs_sum_le_sum_abs _ _
 rw [bit_no m,mul_zero,zero_mul,sub_zero,abs_zero]
 exact add_nonneg (by positivity) (sum_nonneg fun _ _=>abs_nonneg _)
theorem Weights.mean_change (f:Weights A F K w C) (ht:t≤k)
 (acc:Accurate D V A h s δ) (l:2*k.choose t≤h)
 (sp:0≤ s) (sl:s≤1) (dp:0≤δ) (pairs:PairBound t K w δ)
 (ep:0<ε) (small:((k.choose t:ℝ)+4)*δ≤ε^2)
 (ap:0≤a) (al:a≤1) (sub:S⊆A):
 |D.avg (fun i=>bit (S⊆V i)*exp (-(a*rate K w S (V i)))) -
   exp (-(a*((S.card:ℝ)*s^(k.choose t-1))))*D.prob (fun i=>S⊆V i)| ≤
   (S.card:ℝ)^2*δ+S.card*ε := by
 rw [Die.prob,←D.mul,←D.sub]
 apply (D.abs_le _).trans
 apply (D.mono (fun i=>pairs.change f.pos dp ap al sp S (V i))).trans
 rw [D.add,D.const,D.sum S (fun e i=> |residual K w s e (V i)|)]
 apply add_le_add le_rfl
 have bound (e) (m:e∈S) := D.deviation (fun i=>residual K w s e (V i)) ep
  ((f.variance (sub m) ht acc l sp sl dp pairs).trans small)
 exact (sum_le_sum bound).trans_eq (by rw [sum_const,nsmul_eq_mul])
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable [Fintype α] {D:Die α} {V:α→Family n t} {h:ℕ}
theorem tolerance (b h:ℕ) (ep:0<ε):
 ∃z δ:ℝ,0<z∧0<δ∧(b+4:ℝ)*δ≤z^2∧
  (h:ℝ)^2*δ+h*z+δ≤ε := by
 let z := ε/((h:ℝ)^2+h+1)
 have zp:0<z := by unfold z;positivity
 let δ := min z (z^2/(b+4:ℝ))
 have dp:0<δ := by unfold δ;positivity
 refine ⟨z,δ,zp,dp,(le_div_iff₀' (by positivity)).mp (min_le_right _ _),?_⟩
 have dz:δ≤z := min_le_left _ _
 have eq:((h:ℝ)^2+h+1)*z=ε := mul_div_cancel₀ _ (by positivity)
 linarith only [eq,dz,mul_le_mul_of_nonneg_left dz (sq_nonneg (h:ℝ))]
variable [Fintype β] {E:Die β} {Z:β→Family n k}
theorem advance (ht:t≤k) (f:Weights A F K w C) (pairs:PairBound t K w δ)
 (ap:0≤a) (al:a≤1) (sp:0≤ s) (sl:s≤1)
 (acc:Accurate D V A (h+2*k.choose t) s δ) (av:Avoids E Z w a)
 (ep:0<ε) (dp:0<δ) (small:((k.choose t:ℝ)+4)*δ≤ε^2):
 Accurate (D.prod E) (fun i=>nextRows K (V i.1) (Z i.2)) A h
  (nextDensity (k.choose t) a s) ((h:ℝ)^2*δ+h*ε+δ) := by
 intro S sub size
 rw [av.survival,next_power]
 have l := f.mean_change ht acc (Nat.le_add_left _ _) sp sl dp.le pairs ep small ap al sub
 apply (abs_sub_le _ _ _).trans
 apply add_le_add
 ·apply l.trans
  have sz:(S.card:ℝ)≤h := Nat.cast_le.mpr size
  gcongr
 rw [←mul_sub,abs_mul,abs_of_pos (exp_pos _)]
 apply (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
  (neg_nonpos.mpr (by positivity)))).trans
 exact acc _ sub (size.trans (Nat.le_add_right _ _))
def density (b:ℕ) (a:ℝ):ℕ→ℝ
 | 0=>1
 | r+1=>nextDensity b a (density b a r)
theorem density_bounds (ap:0≤a) (b r:ℕ):0≤density b a r∧density b a r≤1 := by
 induction r with
 | zero=>simp [density]
 | succ r ih=>
   rw [density,nextDensity]
   exact ⟨mul_nonneg ih.1 (exp_pos _).le,
    (mul_le_of_le_one_right ih.1 (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg ap (pow_nonneg ih.1 _))))).trans ih.2⟩
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable {P Q R:Family n k}
structure Frame (A:Family n t) (K X P:Family n k) (L:Family n t) (c:ℝ):Prop where
 pack:IsPacking t P
 ok:P⊆K
 seen:P⊆X
 inside:L⊆A
 free:Disjoint L (covered t P)
 lost:(((A \ covered t P) \ L).card:ℝ)≤c
def addBlocks (K P:Family n k) (L:Family n t) (R Y:Family n k) :=
 P∪(active K L Y∩alone t R)
theorem Frame.packs (h:Frame A K X P L c) (R Y:Family n k):
 IsPacking t (addBlocks K P L R Y) := by
 apply Finset.sup_le
 intro e _
 by_cases live:e∈L
 ·have no:∀T∈P,¬e.val⊆T.val :=
   fun T m z=>disjoint_left.mp h.free live (Thin.cover_mem.mpr ⟨T,m,z⟩)
  have s:(addBlocks K P L R Y).filter (fun B=>e.val⊆B.val)⊆
   (alone t R).filter (fun B=>e.val⊆B.val) := by
   intro B m
   obtain ⟨l,i⟩ := mem_filter.mp m
   exact mem_filter.mpr ⟨(mem_inter.mp
    ((mem_union.mp l).resolve_left (fun p=>no _ p i))).2,i⟩
  exact (card_le_card s).trans ((degree_le_delta _ e).trans (alone_packs R t))
 have s:(addBlocks K P L R Y).filter (fun B=>e.val⊆B.val)⊆
  P.filter (fun B=>e.val⊆B.val) := by
  intro B m
  obtain ⟨l,i⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨(mem_union.mp l).resolve_right
   (fun p=>live ((mem_filter.mp (mem_inter.mp p).1).2.2 (in_trace.mpr i))),i⟩
 exact (card_le_card s).trans ((degree_le_delta _ e).trans h.pack)
theorem Frame.step (h:Frame A K X P L c) (sub:Y⊆R):
 Frame A K (X∪alone t R) (addBlocks K P L R Y) (nextRows K L Y)
  (c+(k.choose t:ℝ)*(R \ alone t R).card) := by
 refine ⟨h.packs R Y,union_subset h.ok (fun _ m=>(mem_filter.mp (mem_inter.mp m).1).2.1),
  union_subset_union h.seen inter_subset_right,sdiff_subset.trans h.inside,?_,?_⟩
 ·apply disjoint_left.mpr
  intro e m a
  obtain ⟨l,v⟩ := mem_sdiff.mp m
  obtain ⟨B,b,u⟩ := Thin.cover_mem.mp a
  rcases mem_union.mp b with z|z
  ·exact disjoint_left.mp h.free l (Thin.cover_mem.mpr ⟨B,z,u⟩)
  exact v (Thin.cover_mem.mpr ⟨B,(mem_inter.mp z).1,u⟩)
 have inc:(A \ covered t (addBlocks K P L R Y)) \ nextRows K L Y⊆
  ((A \ covered t P) \ L)∪covered t (R \ alone t R) := by
  intro e m
  obtain ⟨a,v⟩ := mem_sdiff.mp m
  obtain ⟨g,z⟩ := mem_sdiff.mp a
  by_cases l:e∈L
  ·have x:e∈covered t (active K L Y) := by
    by_contra no
    exact v (mem_sdiff.mpr ⟨l,no⟩)
   obtain ⟨B,b,u⟩ := Thin.cover_mem.mp x
   exact mem_union_right _ (Thin.cover_mem.mpr ⟨B,mem_sdiff.mpr
    ⟨sub (mem_filter.mp b).1,fun t=>z (Thin.cover_mem.mpr
     ⟨B,mem_union_right _ (mem_inter.mpr ⟨b,t⟩),u⟩)⟩,u⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr
   ⟨g,fun r=>z (Thin.cover_le subset_union_left r)⟩,l⟩)
 apply (Nat.cast_le.mpr ((card_le_card inc).trans (card_union_le _ _))).trans
 rw [Nat.cast_add,mul_comm]
 exact add_le_add h.lost (by exact_mod_cast Draw.rows_bound (t := t) (R \ alone t R))
theorem Frame.missing (h:Frame A K X P L c):
 ((A \ covered t P).card:ℝ)≤L.card+c := by
 have z:A \ covered t P⊆L∪((A \ covered t P) \ L) := by
  intro e m
  by_cases l:e∈L
  ·exact mem_union_left _ l
  exact mem_union_right _ (mem_sdiff.mpr ⟨m,l⟩)
 refine (Nat.cast_le.mpr ((card_le_card z).trans (card_union_le _ _))).trans ?_
 rw [Nat.cast_add]
 exact add_le_add le_rfl h.lost
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable {H:ι→Family n t} {J:ι→Family n k} {v:ι→Face n k→ℝ} {m:ℕ}
def charge (k t n:ℕ) (p:ℝ) := (k.choose t:ℝ)^2*((n:ℝ)^(k-t)*p)^2*(n:ℝ)^t
def Series (H:ι→Family n t) (J:ι→Family n k) (r m:ℕ) (a p ε:ℝ) :=
 ∃(α:Type) (_:Fintype α) (D:Die α) (X:α→Family n k)
  (P:ι→α→Family n k) (V:ι→α→Family n t) (loss:α→ℝ),
  Spread D X (2^r*p)∧(∀i,delta t (X i)≤r)∧
  D.avg loss≤r*charge k t n p∧
  ∀j,(∀i,Frame (H j) (J j) (X i) (P j i) (V j i) (loss i))∧
   Accurate D (V j) (H j) m (density (k.choose t) a r) ε
theorem start (H:ι→Family n t) (J:ι→Family n k) (m:ℕ) (a:ℝ)
 (hp:0<p) (ep:0<ε):Series H J 0 m a p ε := by
 refine ⟨Unit,inferInstance,point,fun _=> ∅,fun _ _=> ∅,fun j _=>H j,fun _=>0,?_,
  fun _=>delta_empty.le,by rw [point.const,Nat.cast_zero,zero_mul],?_⟩
 ·intro U
  rcases eq_empty_or_nonempty U with eq|ne
  ·rw [eq,card_empty,pow_zero]
   exact point.upper _
  rw [point.never (fun _ h=>ne.ne_empty (subset_empty.mp h))]
  positivity
 intro j
 have emp:covered t (∅ :Family n k)= ∅ := by ext;simp [Thin.cover_mem]
 constructor
 ·intro i
  refine ⟨by simp [IsPacking],empty_subset _,empty_subset _,Subset.refl _,?_,?_⟩<;>simp [emp]
 intro S sub _
 rw [point.sure (fun _=>sub),density,one_pow,sub_self,abs_zero]
 exact ep.le
theorem next_loss [Fintype α] [Fintype β] {D:Die α} {E:Die β}
 {loss:α→ℝ} {R:β→Family n k} (ht:t≤k)
 (l:D.avg loss≤r*charge k t n p) (h:Spread E R p):
 (D.prod E).avg (fun i=>loss i.1+(k.choose t:ℝ)*(R i.2 \ alone t (R i.2)).card)≤
   ((r+1:ℕ):ℝ)*charge k t n p := by
 rw [Die.add,D.left E loss,D.right E
  (fun i=>(k.choose t:ℝ)*(R i \ alone t (R i)).card),E.mul,
  Nat.cast_add,Nat.cast_one,add_mul,one_mul]
 apply add_le_add l
 exact (mul_le_mul_of_nonneg_left (h.collisions ht) (Nat.cast_nonneg (k.choose t))).trans_eq
  (by unfold charge;ring)
theorem Series.step [Fintype ι] (ht:t≤k) (weights:∀j,Weights (H j) F (J j) (v j) C)
 (ap:0≤a) (al:a≤1) (hp:0<p) (hl:p≤1)
 (cap:∀j B,a*v j B≤p) (pairs:∀j,PairBound t (J j) (v j) δ)
 (dp:0<δ) (ep:0<ε) (tiny:((k.choose t:ℝ)+4)*δ≤ε^2)
 (old:Series H J r (m+2*k.choose t) a p δ):
 Series H J (r+1) m a p ((m:ℝ)^2*δ+m*ε+δ) := by
 obtain ⟨α,inst,D,X,P,V,loss,h,b,z,g⟩ := old
 obtain ⟨β,inst',E,R,Y,q,u⟩ := common_round v hp hl
  (fun j B=>mul_nonneg ap ((weights j).pos B)) cap
 refine ⟨α×β,inferInstance,D.prod E,fun i=>X i.1∪alone t (R i.2),
  fun j i=>addBlocks (J j) (P j i.1) (V j i.1) (R i.2) (Y j i.2),
  fun j i=>nextRows (J j) (V j i.1) (Y j i.2),
  fun i=>loss i.1+(k.choose t:ℝ)*(R i.2 \ alone t (R i.2)).card,
  ?_,fun i=>(delta_union _ _ _).trans (Nat.add_le_add (b _) (alone_packs _ _)),
  next_loss ht z q,?_⟩
 ·rw [show (2:ℝ)^(r+1)*p=2*(2^r*p) by rw [pow_succ',mul_assoc]]
  have sub:Spread E (fun i=>alone t (R i)) p :=
   q.sub (W := fun i=>alone t (R i)) (fun i=>filter_subset _ _)
  have le:p≤2^r*p := le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num))
  have bound := h.combine sub hp.le le
  exact bound
 intro j
 obtain ⟨sp,sl⟩ := density_bounds ap (k.choose t) r
 exact ⟨fun i=>((g j).1 i.1).step ((u j).1 i.2),
  advance (h := m) ht (weights j) (pairs j) ap al sp sl (g j).2 (u j).2 ep dp tiny⟩
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable {H:ι→Family n t} {J:ι→Family n k} {v:ι→Face n k→ℝ} {m:ℕ}
theorem Series.weaken (h:Series H J r m a p δ) (l:δ≤ε):
 Series H J r m a p ε := by
 obtain ⟨α,i,D,X,P,V,c,u,b,z,g⟩ := h
 exact ⟨α,i,D,X,P,V,c,u,b,z,fun j=>
  ⟨(g j).1,fun _ sub s=>((g j).2 _ sub s).trans l⟩⟩
theorem PairBound.mono (h:PairBound t K w δ) (l:δ≤ε):PairBound t K w ε :=
 fun e u ne=>(h e u ne).trans l
theorem iteration (ht:t≤k) (r m:ℕ) (ep:0<ε):
 ∃δ:ℝ,0<δ∧∀{ι:Type} [Fintype ι] {n:ℕ}
  {H:ι→Family n t} {J:ι→Family n k} {F:Family n k}
  {v:ι→Face n k→ℝ} {a p C:ℝ},
  (∀j,Weights (H j) F (J j) (v j) C)→
  0≤a→a≤1→0<p→p≤1→(∀j B,a*v j B≤p)→
  (∀j,PairBound t (J j) (v j) δ)→Series H J r m a p ε := by
 induction r generalizing ε m with
 | zero=>
   refine ⟨1,one_pos,?_⟩
   intro ι inst n H J F v a p C _ _ _ hp _ _ _
   exact start H J m a hp ep
 | succ r ih=>
   obtain ⟨z,u,zp,up,small,cost⟩ := tolerance (k.choose t) m ep
   obtain ⟨δ,dp,work⟩ := ih (m+2*k.choose t) up
   refine ⟨min u δ,lt_min up dp,?_⟩
   intro ι inst n H J F v a p C weights ap al hp hl cap pairs
   have old := work weights ap al hp hl cap (fun j=>(pairs j).mono (min_le_right _ _))
   exact (Series.step (m := m) ht weights ap al hp hl cap
    (fun j=>(pairs j).mono (min_le_left _ _)) up zp small old).weaken cost
theorem Accurate.count [Fintype α] {D:Die α} {V:α→Family n t}
 (h:Accurate D V A 1 s ε) (sub:∀i,V i⊆A) (sp:0≤ s) (ep:0≤ε):
 D.avg (fun i=>((V i).card:ℝ))≤(s+ε)*(n:ℝ)^t := by
 rw [D.size]
 have mass (e:Face n t) (_:e∈univ):D.prob (fun i=>e∈V i)≤ s+ε := by
  by_cases a:e∈A
  ·exact h.one le_rfl a
  rw [D.never (fun i m=>a (sub i m))]
  positivity
 apply (sum_le_sum mass).trans
 rw [sum_const,nsmul_eq_mul,mul_comm,card_univ,face_count,N]
 exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
theorem Series.approx (h:Series H J r 1 a p ε) (ap:0≤a) (ep:0≤ε):
 ∃(α:Type) (_:Fintype α) (D:Die α) (X:α→Family n k) (P:ι→α→Family n k),
  Spread D X (2^r*p)∧(∀i,delta t (X i)≤r)∧
  ∀j,(∀i,IsPacking t (P j i)∧P j i⊆J j∧P j i⊆X i)∧
   D.avg (fun i=>(((H j \ covered t (P j i)).card):ℝ))≤
    (density (k.choose t) a r+ε)*(n:ℝ)^t+r*charge k t n p := by
 obtain ⟨α,i,D,X,P,V,c,u,b,z,g⟩ := h
 refine ⟨α,i,D,X,P,u,b,?_⟩
 intro j
 obtain ⟨f,acc⟩ := g j
 refine ⟨fun i=>⟨(f i).pack,(f i).ok,(f i).seen⟩,?_⟩
 apply (D.mono (fun i=>(f i).missing)).trans
 rw [D.add]
 exact add_le_add (acc.count (fun i=>(f i).inside) (density_bounds ap _ _).1 ep) z
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable {H:ι→Family n t} {J:ι→Family n k} {v:ι→Face n k→ℝ} {m:ℕ}
theorem duration_bound (bp:1≤b) (ap:0≤a) (ep:0<ε)
 (le:ε≤density b a r):
 (r:ℝ)*a*ε^b+density b a r≤1 := by
 induction r with
 | zero=>simp [density]
 | succ r ih=>
   let s := density b a r
   let y := density b a (r+1)
   have sp:0≤ s := (density_bounds ap b r).1
   have l:y≤ s :=
    mul_le_of_le_one_right sp (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
   have lp:0≤y := ep.le.trans le
   have h:ε^b≤ s^(b-1)*y := by
    apply le_trans _ (mul_le_mul
     (pow_le_pow_left₀ ep.le (le.trans l) (b-1)) le ep.le (by positivity))
    rw [←pow_succ,Nat.sub_add_cancel bp]
   have add:(a*s^(b-1)+1)*y≤ s := by
    apply (mul_le_mul_of_nonneg_right (add_one_le_exp _) lp).trans_eq
    change exp (a*s^(b-1))*(s*exp (-(a*s^(b-1))))=s
    rw [mul_left_comm,←exp_add,add_neg_cancel,exp_zero,mul_one]
   change ((_:ℕ):ℝ)*a*ε^b+y≤1
   rw [Nat.cast_add,Nat.cast_one]
   have fact:(r:ℝ)*a*ε^b+s≤1 := ih (le.trans l)
   linarith only [fact,add,mul_le_mul_of_nonneg_left h ap]
theorem duration (bp:1≤b) (cp:0<C) (ep:0<ε):
 ∃(a:ℝ) (r:ℕ),0<a∧a≤1∧1≤r∧density b a r≤ε∧
  r*((b:ℝ)^2*(a*C)^2)≤ε := by
 obtain ⟨J,jl⟩ := exists_nat_gt (1/ε^b)
 have jp:0<(J:ℝ) := lt_trans (by positivity) jl
 have j:1<(J:ℝ)*ε^b := (div_lt_iff₀ (by positivity)).mp jl
 obtain ⟨m,ml⟩ := exists_nat_gt ((J:ℝ)*b^2*C^2/ε)
 have mp:0<(m:ℝ) := lt_trans (by positivity) ml
 have up:1≤(m:ℝ) := by exact_mod_cast Nat.cast_pos.mp mp
 have z:((J*m:ℕ):ℝ)*(1/(m:ℝ))=J := by push_cast;field_simp
 refine ⟨1/m,J*m,by positivity,(div_le_one mp).mpr up,
  Nat.mul_pos (Nat.cast_pos.mp jp) (Nat.cast_pos.mp mp),?_,?_⟩
 ·by_contra! h
  have q := duration_bound bp (a := (1:ℝ)/m) (by positivity) ep h.le
  rw [z] at q
  linarith
 have a := (div_lt_iff₀ ep).mp ml
 push_cast
 field_simp
 linarith only [a]
theorem charge_small (np:0<n) (cost:r*((k.choose t:ℝ)^2*(a*C)^2)≤ε):
 r*charge k t n (a*C/(n:ℝ)^(k-t))≤ε*(n:ℝ)^t := by
 rw [charge,mul_div_cancel₀ _ (by positivity),←mul_assoc]
 exact mul_le_mul_of_nonneg_right cost (by positivity)
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable {H:ι→Family n t} {J:ι→Family n k} {v:ι→Face n k→ℝ} {m:ℕ}
theorem Die.tail [Fintype α] (D:Die α) (f:α→ℝ)
 (pos:∀i,0≤f i) (cp:0<c) (le:D.avg f≤c/4):
 D.prob (fun i=>c<f i)≤1/4 := by
 have q:∀i,c*bit (c<f i)≤f i := by
  intro i
  by_cases h:c<f i
  ·rw [bit_yes h,mul_one]
   exact h.le
  rw [bit_no h,mul_zero]
  exact pos i
 apply le_of_mul_le_mul_left _ cp
 rw [Die.prob,←D.mul]
 exact (D.mono q).trans (le.trans_eq (by ring))
def Supported (A:Family n t) (F X:Family n k) (ε:ℝ) :=
 ∃P⊆X,P⊆legal A F∧IsPacking t P∧
  ((A \ covered t P).card:ℝ)≤ε*(n:ℝ)^t
def Supply (H:ι→Family n t) (F:Family n k) (ε:ℝ) (q M:ℕ) :=
 ∃(α:Type) (_:Fintype α) (D:Die α) (X:α→Family n k),
  Spread D X ((M:ℝ)/(n:ℝ)^(k-t))∧(∀i,delta t (X i)≤q)∧
   ∀j,D.prob (fun i=>¬Supported (H j) F (X i) ε)≤1/4
theorem Series.supply (old:Series H J r 1 a p (ε/12)) (weights:∀j,
 Weights (H j) F (J j) (v j) C) (ap:0≤a) (hp:0<p) (np:0<n) (ep:0<ε)
 (le:density (k.choose t) a r≤ε/12)
 (bound:r*charge k t n p≤ε/12*(n:ℝ)^t)
 {M:ℕ} (wide:(2:ℝ)^r*p≤(M:ℝ)/(n:ℝ)^(k-t)):Supply H F ε r M := by
 obtain ⟨α,inst,D,X,P,test,size,g⟩ := old.approx ap (by positivity)
 refine ⟨α,inst,D,X,fun T=>(test T).trans (pow_le_pow_left₀ (by positivity) wide _),size,?_⟩
 intro j
 let f:α→ℝ := fun i=>(H j \ covered t (P j i)).card
 have avg:D.avg f≤ε*(n:ℝ)^t/4 := by
  refine (g j).2.trans ?_
  linarith only [bound,mul_le_mul_of_nonneg_right le (by positivity:0≤(n:ℝ)^t)]
 apply le_trans _ (D.tail f (fun _=>Nat.cast_nonneg _) (by positivity) avg)
 apply D.prop
 intro i no
 obtain ⟨pack,ok,seen⟩ := (g j).1 i
 exact lt_of_not_ge fun z=>no ⟨_,seen,ok.trans (weights j).good,pack,z⟩
theorem supply (ht:t<k) (cp:0<C) (ep:0<ε):
 ∃q M:ℕ,1≤q∧1≤M∧ ∀ᶠ n:ℕ in atTop,∀{ι:Type} [Fintype ι]
  (H:ι→Family n t) (F:Family n k),
  (∀j,∃K w,Weights (H j) F K w C)→Supply H F ε q M := by
 have p:0<ε/12 := by positivity
 obtain ⟨a,r,ap,al,rp,le,cost⟩ := duration (Nat.choose_pos ht.le) cp p
 obtain ⟨δ,dp,work⟩ := iteration ht.le r 1 p
 obtain ⟨M,big⟩ := exists_nat_gt ((2:ℝ)^r*(a*C))
 have mp:0<(M:ℝ) := lt_trans (by positivity) big
 refine ⟨r,M,rp,Nat.cast_pos.mp mp,?_⟩
 filter_upwards [eventually_ge_atTop (2*k),eventually_ge_atTop M,
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*(k-t:ℕ)*C/δ))] with n hn mn price
 intro ι inst H F h
 choose J v weights using h
 have np:0<n := by omega
 have wide:(2:ℝ)^r*(a*C/(n:ℝ)^(k-t))≤(M:ℝ)/(n:ℝ)^(k-t) := by
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right big.le (by positivity)
 have cap (j) (B:Face n k):a*v j B≤a*C/(n:ℝ)^(k-t) := by
  rw [le_div_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((weights j).cap _) ap.le
 have lim:a*C/(n:ℝ)^(k-t)≤1 := by
  apply (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))).trans
   (wide.trans _)
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast
   (mn.trans (Nat.le_self_pow (show k-t≠0 by omega) n)))
 have pair (j) := (weights j).pairs ht hn cp ((div_le_iff₀' dp).mp price)
 have old := work weights ap.le al (by positivity) lim cap pair
 exact old.supply weights ap.le (by positivity) np ep le (charge_small np cost) wide
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
def leaves (n t:ℕ) (ε:ℝ) :=
 (univ:Family n t).powerset.filter fun Z=>(Z.card:ℝ)≤ε*(n:ℝ)^t
theorem leaves_ne (n t:ℕ) (ep:0<ε):(leaves n t ε).Nonempty :=
 ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),by rw [card_empty,Nat.cast_zero];positivity⟩⟩
theorem count_leaves (n t:ℕ) (ap:0≤a) (ε:ℝ):
 ((leaves n t ε).card:ℝ)≤exp ((exp (-a)+a*ε)*(n:ℝ)^t) := by
 let U:Family n t := univ
 have each (Z:Family n t) (m:Z∈leaves n t ε):
  exp (-(a*ε*(n:ℝ)^t))≤∏_∈Z,exp (-a) := by
  rw [prod_const,←exp_nat_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (mem_filter.mp m).2 ap]
 have c := sum_le_sum each
 rw [sum_const,nsmul_eq_mul] at c
 apply le_of_mul_le_mul_right _ (exp_pos (-(a*ε*(n:ℝ)^t)))
 apply c.trans
 apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ U.powerset)
  (fun _ _ _=>prod_nonneg (fun _ _=>(exp_pos _).le))).trans
 rw [←prod_one_add,prod_const,←exp_add,show (exp (-a)+a*ε)*(n:ℝ)^t+
  -(a*ε*(n:ℝ)^t)=(n:ℝ)^t*exp (-a) by ring]
 have l:1+exp (-a)≤exp (exp (-a)) := by rw [add_comm];exact add_one_le_exp _
 apply (pow_le_pow_left₀ (by positivity) l _).trans
 rw [←exp_nat_mul,exp_le_exp]
 apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
 unfold U
 rw [card_univ,face_count,N]
 exact_mod_cast Nat.choose_le_pow _ _
theorem few_leaves (cp:0<c):
 ∃ε:ℝ,0<ε∧∀n t,((leaves n t ε).card:ℝ)≤exp (c*(n:ℝ)^t) := by
 obtain ⟨a,u,p⟩ := ((tendsto_exp_neg_atTop_nhds_zero.eventually
  (gt_mem_nhds (half_pos cp))).and (eventually_gt_atTop 0)).exists
 change exp (-a)<c/2 at u
 refine ⟨c/2/a,by positivity,fun n t=>(count_leaves n t p.le _).trans ?_⟩
 rw [exp_le_exp,mul_div_cancel₀ _ p.ne']
 exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
open Words Residual Trials Sampling
variable [Fintype ι] {mask:ι→γ→Family n t} {σ μ:ℝ} {M d₀:ℕ}
theorem Supported.leave (h:Supported (G \ A) F X ε) (inc:A⊆G):
 ∃Z∈leaves n t ε,A⊆G \ Z∧Fill (loadOf ((G \ Z) \ A)) F X := by
 obtain ⟨P,i,ok,pack,size⟩ := h
 let Z := (G \ A) \ covered t P
 have p:covered t P⊆G \ A := by
  intro e m
  obtain ⟨B,b,q⟩ := Thin.cover_mem.mp m
  exact (mem_filter.mp (ok b)).2.2 _ q
 have eq:(G \ Z) \ A=covered t P := by
  ext e
  constructor
  ·intro m
   obtain ⟨x,y⟩ := Finset.mem_sdiff.mp m
   by_contra v
   exact (Finset.mem_sdiff.mp x).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp x).1,y⟩,v⟩)
  intro m
  obtain ⟨x,y⟩ := Finset.mem_sdiff.mp (p m)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨x,fun z=>(Finset.mem_sdiff.mp z).2 m⟩,y⟩
 refine ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),size⟩,
  ?_,?_⟩
 ·intro e m
  refine Finset.mem_sdiff.mpr ⟨inc m,?_⟩
  intro z
  exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp z).1).2 m
 rw [eq]
 refine ⟨P,disjoint_left.mpr (fun B m=>(mem_filter.mp (ok m)).2.1),i,?_⟩
 intro e
 have l := (degree_le_delta P e).trans pack
 simp only [loadOf,covered,mem_filter,mem_univ,true_and]
 split<;>omega
theorem group_leaves (ep:0<ε) (inside:∀z,holes mask z⊆G)
 (W:Finset (ι→γ)) (good:∀z∈W,Supported (G \ holes mask z) F X ε):
 ∃G'⊆G,∃L,Realises mask G' F X L∧W.card≤(leaves n t ε).card*L.card := by
 let P := fun (z:ι→γ) (Z:Family n t)=>
  holes mask z⊆G \ Z∧Fill (loadOf ((G \ Z) \ holes mask z)) F X
 have chooseZ (z:ι→γ):∃Z,z∈W→Z∈leaves n t ε∧P z Z := by
  by_cases m:z∈W
  ·obtain ⟨Z,a,b⟩ := (good z m).leave (inside z)
   exact ⟨Z,fun _=>⟨a,b⟩⟩
  exact ⟨∅,fun z=>False.elim (m z)⟩
 choose f ok using chooseZ
 let B (Z) := W.filter fun z=>f z=Z
 obtain ⟨Z,_,best⟩ := exists_max_image _ (fun Z=>(B Z).card) (leaves_ne n t ep)
 refine ⟨G \ Z,sdiff_subset,B Z,?_,?_⟩
 ·intro z m
  obtain ⟨x,y⟩ := mem_filter.mp m
  rw [←y]
  exact (ok z x).2
 have sub:∀z∈W,f z∈leaves n t ε := fun z m=>(ok z m).1
 rw [card_eq_sum_card_fiberwise sub]
 exact (sum_le_sum best).trans_eq (by rw [sum_const,Nat.nsmul_eq_mul])
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable {H:Family n (k+t)} {ξ:ℝ} {Y:Face n (k+t)}
structure Templates (A:Family n t) (F:Family n k) (H:Family n (k+t))
 (p c ξ:ℝ):Prop where
 ht:t≤k
 np:0<n
 pp:0<p
 cp:0<c
 xp:0<ξ
 valid:∀Y∈H,∀B:Face n k,B.val⊆Y.val→B∈legal A F
 many:∀e∈A,c*(n:ℝ)^k≤degree H e.val
 gap:∀e∈A,|p*(n:ℝ)^(k-t)-degree (legal A F) e.val| ≤ξ*(n:ℝ)^(k-t)
def offset (A:Family n t) (F:Family n k) (H:Family n (k+t)) (p:ℝ) (e:Face n t) :=
 (p*(n:ℝ)^(k-t)-degree (legal A F) e.val)/(degree H e.val:ℝ)
def onTile (A:Family n t) (F:Family n k) (H:Family n (k+t)) (p:ℝ)
    (Y:Face n (k+t)) (T:Face n k) :=
 ∑e∈A with e.val⊆Y.val,offset A F H p e*coeff e Y T
def shift (A:Family n t) (F:Family n k) (H:Family n (k+t)) (p:ℝ) (T:Face n k) :=
 ∑Y∈H,onTile A F H p Y T
theorem onTile_off (A:Family n t) (F:Family n k) (H:Family n (k+t))
 (p:ℝ) (m:¬T.val⊆Y.val):onTile A F H p Y T=0 :=
 sum_eq_zero fun e _=>by rw [zero_off _ _ _ m,mul_zero]
theorem Templates.shift_off (h:Templates A F H p c ξ) (m:T∉legal A F):
 shift A F H p T=0 :=
 sum_eq_zero fun _ a=>onTile_off _ _ _ _ (fun b=>m (h.valid _ a _ b))
theorem Templates.positive (h:Templates A F H p c ξ) (m:e∈A):
 (0:ℝ)<degree H e.val :=
 (mul_pos h.cp (pow_pos (Nat.cast_pos.mpr h.np) _)).trans_le (h.many e m)
theorem Templates.shift_sum (h:Templates A F H p c ξ) (m:e∈A):
 ∑T∈through (legal A F) e,shift A F H p T=
  p*(n:ℝ)^(k-t)-degree (legal A F) e.val := by
 have eq:∑T∈through (legal A F) e,shift A F H p T=
  ∑T:Face n k with e.val⊆T.val,shift A F H p T := by
  apply sum_subset
  ·intro T j
   exact mem_filter.mpr ⟨mem_univ _,in_trace.mp (through_iff.mp j).2⟩
  intro T j no
  exact h.shift_off fun b=>no (through_iff.mpr ⟨b,in_trace.mpr (mem_filter.mp j).2⟩)
 have localY (Y:Face n (k+t)) (_:Y∈H):
  (∑T:Face n k with e.val⊆T.val,onTile A F H p Y T)=
    if e.val⊆Y.val then offset A F H p e else 0 := by
  unfold onTile
  rw [sum_comm]
  have each (u) (j:u∈A.filter fun f=>f.val⊆Y.val):
   (∑T:Face n k with e.val⊆T.val,offset A F H p u*coeff u Y T)=
     if u=e then offset A F H p u else 0 := by
   rw [←mul_sum,correct h.ht _ _ _ (mem_filter.mp j).2,mul_ite,mul_one,mul_zero]
  rw [sum_congr rfl each,sum_ite_eq']
  simp [m]
 rw [eq]
 unfold shift
 rw [sum_comm,sum_congr rfl localY,←sum_filter,sum_const,nsmul_eq_mul,offset]
 exact mul_div_cancel₀ _ (h.positive m).ne'
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable {H:Family n (k+t)} {ξ:ℝ} {Y:Face n (k+t)}
def magnitude (k t:ℕ) (c ξ:ℝ) := ((k+t).choose t:ℝ)*(ξ/c*2^t)
theorem small_shift (k t:ℕ) (cp:0<c):
 ∃ξ:ℝ,0<ξ∧magnitude k t c ξ≤1 := by
 have p:0<((k+t).choose t:ℝ) :=
  Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left _ _))
 refine ⟨c/(((k+t).choose t:ℝ)*2^t),by positivity,?_⟩
 unfold magnitude
 apply le_of_eq
 field_simp
theorem Templates.offset_bound (h:Templates A F H p c ξ) (m:e∈A):
 |offset A F H p e| ≤ξ/c/(n:ℝ)^t := by
 have npos:0<(n:ℝ) := Nat.cast_pos.mpr h.np
 have low := mul_pos h.cp (pow_pos npos k)
 rw [offset,abs_div,abs_of_pos (h.positive m)]
 apply (div_le_div₀ (mul_nonneg h.xp.le (pow_pos npos (k-t)).le)
  (h.gap _ m) low (h.many _ m)).trans_eq
 conv=>lhs;rhs;rhs;rw [←Nat.sub_add_cancel h.ht,pow_add]
 have cp := h.cp
 field_simp
theorem Templates.tile_bound (h:Templates A F H p c ξ)
 (Y:Face n (k+t)) (T:Face n k):
 |onTile A F H p Y T| ≤ magnitude k t c ξ/(n:ℝ)^t := by
 have l:(A.filter fun e=>e.val⊆Y.val).card≤(k+t).choose t := by
  refine (card_le_card ?_).trans_eq (trace_size t Y)
  exact fun _ m=>in_trace.mpr (mem_filter.mp m).2
 have each (e) (m:e∈A.filter fun e=>e.val⊆Y.val):
  |offset A F H p e*coeff e Y T| ≤ξ/c/(n:ℝ)^t*2^t := by
  rw [abs_mul]
  exact mul_le_mul (h.offset_bound (mem_filter.mp m).1) (bounded _ _ _)
   (abs_nonneg _) (by have := h.xp;have := h.cp;positivity)
 apply (abs_sum_le_sum_abs _ _).trans
 apply (sum_le_sum each).trans
 rw [sum_const,nsmul_eq_mul]
 have pos:0≤ξ/c/(n:ℝ)^t*2^t := by have := h.xp;have := h.cp;positivity
 exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) pos).trans_eq
  (by unfold magnitude;ring)
theorem Templates.bound (h:Templates A F H p c ξ) (T:Face n k):
 |shift A F H p T| ≤ magnitude k t c ξ := by
 have eq:shift A F H p T=∑Y∈H with T.val⊆Y.val,onTile A F H p Y T := by
  symm
  exact sum_subset (filter_subset _ _) fun Y hy no=>
   onTile_off _ _ _ _ fun sub=>no (mem_filter.mpr ⟨hy,sub⟩)
 have le:degree H T.val≤n^t := by
  apply (degree_mono (subset_univ _) _).trans
  rw [full_degree T (Nat.le_add_right k t),Nat.add_sub_cancel_left]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le n k) _)
 have l:(degree H T.val:ℝ)≤(n:ℝ)^t := by exact_mod_cast le
 rw [eq]
 apply (abs_sum_le_sum_abs _ _).trans
 apply (sum_le_sum fun Y _=>h.tile_bound Y T).trans
 rw [sum_const,nsmul_eq_mul]
 have pos:0≤ magnitude k t c ξ/(n:ℝ)^t := by
  unfold magnitude
  have := h.cp
  have := h.xp
  positivity
 exact (mul_le_mul_of_nonneg_right l pos).trans_eq
  (mul_div_cancel₀ _ (pow_pos (Nat.cast_pos.mpr h.np) _).ne')
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable {H:Family n (k+t)} {ξ:ℝ} {Y:Face n (k+t)}
def corrected (A:Family n t) (F:Family n k) (H:Family n (k+t))
    (p:ℝ) (B:Face n k) :=
 if B∈legal A F then (1+shift A F H p B)/(p*(n:ℝ)^(k-t)) else 0
theorem Templates.weights (h:Templates A F H p c ξ) (small:magnitude k t c ξ≤1):
 Weights A F (legal A F) (corrected A F H p) (2/p) := by
 have np := h.np
 have pp := h.pp
 have unit (B) := abs_le.mp ((h.bound B).trans small)
 refine ⟨Subset.refl _,?_,?_,?_⟩
 ·intro B
  unfold corrected
  split
  ·exact div_nonneg (by linarith [(unit B).1]) (by positivity)
  exact le_rfl
 ·intro B
  unfold corrected
  split
  ·have a:(1+shift A F H p B)/(p*(n:ℝ)^(k-t))*(n:ℝ)^(k-t)=
    (1+shift A F H p B)/p := by field_simp
   rw [a]
   exact div_le_div_of_nonneg_right (by linarith [(unit B).2]) pp.le
  rw [zero_mul]
  positivity
 intro e m
 have eq:(through (legal A F) e).card=degree (legal A F) e.val := by
  simp only [through,degree,in_trace]
 have each (B) (b:B∈through (legal A F) e):
  corrected A F H p B=(1+shift A F H p B)*(p*(n:ℝ)^(k-t))⁻¹ := by
  rw [corrected,if_pos (through_iff.mp b).1,div_eq_mul_inv]
 rw [sum_congr rfl each,←sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,eq,mul_one,
  h.shift_sum m,add_sub_cancel,mul_inv_cancel₀ (by positivity)]
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
open Words Residual Trials Sampling
variable [Fintype ι] {mask:ι→γ→Family n t} {σ μ:ℝ} {M d₀:ℕ}
variable [Fintype α] {D:Die α}
theorem Die.majority (D:Die α) (P:ι→α→Prop)
 (le:∀j,D.prob (fun i=>¬P j i)≤1/4):
 1/2≤D.prob (fun i=>Fintype.card ι≤2*(univ.filter fun j=>P j i).card) := by
 let N := Fintype.card ι
 let miss := fun i=>(univ.filter fun j=>¬P j i).card
 let event := fun i=>N≤2*(univ.filter fun j=>P j i).card
 have bound:D.avg (fun i=>(miss i:ℝ))≤(N:ℝ)/4 := by
  unfold miss
  rw [D.size]
  simp only [mem_filter,mem_univ,true_and]
  apply (sum_le_sum fun j _=>le j).trans_eq
  rw [sum_const,nsmul_eq_mul,card_univ]
  unfold N
  ring
 by_cases ne:N=0
 ·change 1/2≤D.prob event
  rw [D.sure (P := event) (fun i=>ne.trans_le (Nat.zero_le _))]
  norm_num
 have np:0<(N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ne)
 have cost (i):(N:ℝ)*bit (¬event i)≤2*(miss i:ℝ) := by
  by_cases ok:event i
  ·rw [bit_no (not_not_intro ok),mul_zero]
   positivity
  rw [bit_yes ok,mul_one]
  have q:(univ.filter fun j=>P j i).card+miss i=N :=
   (card_filter_add_card_filter_not (s := univ) (fun j=>P j i)).trans card_univ
  unfold event at ok
  exact_mod_cast (show N≤2*miss i by omega)
 have pay := D.mono cost
 rw [D.mul,D.mul] at pay
 change (N:ℝ)*D.prob (fun i=>¬event i)≤_ at pay
 rw [D.compl] at pay
 change 1/2≤D.prob event
 apply le_of_mul_le_mul_left _ np
 linarith only [pay,bound]
def restrict (D:Die α) (P:α→Prop) (i:α) :=
 D.mass i*bit (P i)/D.prob P
theorem restrict_sum (P:α→Prop) (hp:1/2≤D.prob P):
 ∑i,restrict D P i=1 := by
 have pp:0<D.prob P := by linarith
 unfold restrict
 simp only [div_eq_mul_inv,←sum_mul]
 exact mul_inv_cancel₀ pp.ne'
theorem restrict_test (P:α→Prop) (hp:1/2≤D.prob P)
 (Q:α→Prop) [DecidablePred Q]:
 ∑i with Q i,restrict D P i≤2*D.prob Q := by
 have pp:0<D.prob P := by linarith
 have bound:∀i,restrict D P i≤2*D.mass i := by
  intro i
  rw [restrict,div_le_iff₀ pp]
  have v := mul_le_mul_of_nonneg_left hp (D.positive i)
  by_cases u:P i
  ·rw [bit_yes u]
   linarith only [v]
  rw [bit_no u,mul_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) (D.positive i)) pp.le
 apply (sum_le_sum fun i _=>bound i).trans_eq
 rw [←mul_sum,Die.prob,Die.avg,sum_filter]
 congr 1
 exact sum_congr rfl fun i _=>by by_cases m:Q i<;>simp [Draw.bit,m]
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
open Words Residual Trials Sampling
variable [Fintype ι] {mask:ι→γ→Family n t} {σ μ:ℝ} {M d₀:ℕ}
variable [Fintype α] {D:Die α} {R:α→Family n k}
theorem spread_restrict (np:0<n)
 (h:Spread D R ((M:ℝ)/(n:ℝ)^(k-t))) (size:∀i,delta t (R i)≤q)
 {P:α→Prop} (hp:1/2≤D.prob P)
 {E:Family n k→Prop} (good:∀i,P i→E (R i)):
 SpreadSupply t q (8*M) E := by
 have pp:0<D.prob P := by linarith
 refine ⟨α,inferInstance,R,restrict D P,fun i=>
  div_nonneg (mul_nonneg (D.positive i) (bit_pos _)) pp.le,restrict_sum P hp,?_,?_⟩
 ·intro i m
  refine ⟨size i,good i ?_⟩
  by_contra no
  simp [restrict,bit_no no] at m
 intro T ne
 have l := (restrict_test P hp (fun i=>T⊆R i)).trans
  (mul_le_mul_of_nonneg_left (h T) (by norm_num:(0:ℝ)≤2))
 apply (mul_le_mul_of_nonneg_left l (by positivity:
  (0:ℝ)≤4*(((n^Designs.d k t)^T.card:ℕ):ℝ))).trans
 have f:(8:ℝ)≤(8:ℝ)^T.card := by
  exact_mod_cast (Nat.le_self_pow (card_pos.mpr ne).ne' 8)
 unfold Designs.d
 push_cast
 rw [div_pow,mul_pow (8:ℝ)]
 apply le_trans _ (mul_le_mul_of_nonneg_right f (by positivity:0≤(M:ℝ)^T.card))
 apply le_of_eq
 field_simp
 ring
theorem Supply.restrict (np:0<n) {H:ι→Family n t} (h:Supply H F ε q M)
 {E:Family n k→Prop}
 (good:∀X,Fintype.card ι≤2*(univ.filter fun j=>Supported (H j) F X ε).card→E X):
 SpreadSupply t q (8*M) E := by
 obtain ⟨α,inst,D,X,u,size,ok⟩ := h
 have half := D.majority (fun j i=>Supported (H j) F (X i) ε) ok
 exact spread_restrict np u size half (fun i=>good (X i))
theorem two_exp:(2:ℝ)≤exp 1 := by linarith [add_one_le_exp (1:ℝ)]
theorem power_cost {m:ℕ} (cp:0<c) (l:1≤c*d₀):
 (2:ℝ)^(m/d₀)≤exp (c*m) := by
 have z:(((m/d₀:ℕ):ℝ)*d₀)≤ m := by exact_mod_cast Nat.div_mul_le_self m d₀
 apply (pow_le_pow_left₀ (by norm_num) two_exp _).trans
 rw [←exp_nat_mul,mul_one,exp_le_exp]
 apply (le_mul_of_one_le_right (by positivity) l).trans
 rw [mul_left_comm]
 exact mul_le_mul_of_nonneg_left z cp.le
theorem group_cost {m l:ℕ} (cp:0<c) (large:1≤c*m) (l₀:1≤c*d₀)
 (ab:4*c*m≤σ^2*l) (size:a≤exp (c*m)) (pos:0≤a):
 2*a*((2:ℝ)^(m/d₀)*exp (-(σ^2*l)))≤1 := by
 have u:(2:ℝ)≤exp (c*m) := two_exp.trans (exp_le_exp.mpr large)
 apply (mul_le_mul (mul_le_mul u size pos (exp_pos _).le)
  (mul_le_mul_of_nonneg_right (power_cost cp l₀) (exp_pos (-(σ^2*l))).le)
  (by positivity) (by positivity)).trans
 rw [←exp_add,←exp_add,←exp_add,exp_le_one_iff]
 linarith
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
open Words Residual Trials Sampling
variable [Fintype ι] {mask:ι→γ→Family n t} {σ μ:ℝ} {M d₀:ℕ}
theorem many_words [Fintype γ]
 (inside:∀z,holes mask z⊆G) (ep:0<ε)
 (size:((leaves n t ε).card:ℝ)≤exp (c*(n:ℝ)^t))
 (cp:0<c) (large:1≤c*(n:ℝ)^t) (l₀:1≤c*d₀)
 (ab:4*c*(n:ℝ)^t≤σ^2*Fintype.card ι)
 (good:Fintype.card (ι→γ)≤
   2*(univ.filter fun z=>Supported (G \ holes mask z) F X ε).card):
 Rich mask G F σ d₀ X := by
 let W := univ.filter fun z=>Supported (G \ holes mask z) F X ε
 obtain ⟨G',sub,L,real,le⟩ := group_leaves (X := X) (F := F) ep inside W
  (fun _ m=>(mem_filter.mp m).2)
 refine ⟨G',sub,L,real,?_⟩
 let x:ℝ := (leaves n t ε).card
 have xp:0<x := Nat.cast_pos.mpr (card_pos.mpr (leaves_ne n t ep))
 have u:2*x*((2:ℝ)^(n^t/d₀)*exp (-(σ^2*Fintype.card ι)))≤1 := by
  apply group_cost (m := n^t) cp _ l₀ _ _ xp.le<;>simpa using ‹_›
 have v := good.trans (Nat.mul_le_mul_left 2 le)
 rw [Fintype.card_fun,←Nat.mul_assoc] at v
 have bound:(Fintype.card γ:ℝ)^Fintype.card ι≤2*x*(L.card:ℝ) := by
  unfold x
  exact_mod_cast v
 apply le_of_mul_le_mul_left _ (by positivity:0<2*x)
 apply le_trans _ bound
 calc
  _=2*x*((2:ℝ)^(n^t/d₀)*exp (-(σ^2*Fintype.card ι)))*
    (Fintype.card γ:ℝ)^Fintype.card ι := by ring
  _≤_ := mul_le_of_le_one_left (by positivity) u
theorem rich_sample (ht:t<k) (tp:1≤t) (cp:0<C)
 (sp:0<σ) (mp:0<μ):
 ∃q M d₀:ℕ,1≤q∧1≤M∧1≤d₀∧
  ∀ᶠ n:ℕ in atTop,∀{ι γ:Type} [Fintype ι] [Fintype γ]
   (mask:ι→γ→Family n t) (G:Family n t) (F:Family n k),
   μ*(n:ℝ)^t≤Fintype.card ι→(∀z,holes mask z⊆G)→
   (∀z,∃K w,Weights (G \ holes mask z) F K w C)→
   SpreadSupply t q M (Rich mask G F σ d₀) := by
 let c := σ^2*μ/4
 have pos:0<c := by unfold c;positivity
 obtain ⟨ε,ep,size⟩ := few_leaves pos
 obtain ⟨q,M,qp,m,draw⟩ := supply ht cp ep
 obtain ⟨d₀,large⟩ := exists_nat_gt (1/c)
 have dpos:0<d₀ := Nat.cast_pos.mp (lt_trans (by positivity) large)
 have l₀ := ((div_lt_iff₀' pos).mp large).le
 refine ⟨q,8*M,d₀,qp,by omega,dpos,?_⟩
 filter_upwards [eventually_ge_atTop d₀,draw] with n hn go
 intro ι γ i g mask G F many inside weights
 have h:1≤c*(n:ℝ)^t := l₀.trans (mul_le_mul_of_nonneg_left
  (by exact_mod_cast hn.trans (Nat.le_self_pow (by omega:t≠0) n)) pos.le)
 have ab:4*c*(n:ℝ)^t≤σ^2*Fintype.card ι := by
  unfold c
  linarith only [mul_le_mul_of_nonneg_left many (sq_nonneg σ)]
 apply (go (fun z=>G \ holes mask z) F weights).restrict (dpos.trans_le hn)
 exact fun _ ok=>many_words inside ep (size n t) pos h l₀ ab ok
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
open Words Residual Trials Sampling
variable [Fintype ι] {mask:ι→γ→Family n t} {σ μ:ℝ} {M d₀:ℕ}
open Pattern Poisson
def WeightedHosts (k t:ℕ) :=
 ∀a:ℝ,0<a→a≤1→∃(C η:ℝ) (E:ℕ) (ε:ℝ),
  0<C∧0<η∧1≤E∧0<ε∧ ∀ᶠ n:ℕ in atTop,∀G:Family n t,
  Dense E G→∀F:Family n k,E*delta t F≤Designs.B n k t→
  ∀V:Family n t,Uniform V (k+t) a ε→
   ∀Z:Family n t,(delta (t-1) Z:ℝ)≤η*n→
    ∃K w,Weights ((G∩V) \ Z) F K w C
theorem holes_inside {d:ℕ} (I:Finset (Fin d ↪ Fin n)) (U:Finset (Fin d))
 (z: ↥I→Vertex k t U) (sub:∀i∈I,copies t i⊆G):
 holes (placedMask (fun i: ↥I=>i.val) k t U) z⊆G∩sample t (points univ) I := by
 intro e m
 obtain ⟨i,_,p⟩ := mem_biUnion.mp m
 have b:e∈copies t i.val := by
  rw [copies_eq]
  exact map_subset_map.mpr (subset_univ _) p
 exact mem_inter.mpr ⟨sub i i.property b,
  mem_filter.mpr ⟨mem_univ _,i.val,i.property,(mem_filter.mp b).2⟩⟩
theorem colouring (ht:t<k) (tp:1≤t) (wgt:WeightedHosts k t):
 Trials.Colouring k t := by
 intro d U _ _ r σ rp rs sp _
 obtain ⟨C,η,E,ε,cp,yp,e,ep,weights⟩ := wgt (tick r)
  ((half_pos rp).trans_le (tick_large rp.le rs)) (tick_le _)
 refine ⟨η,yp,?_⟩
 intro μ mp
 obtain ⟨q,M,a,qp,m,ap,sample⟩ := rich_sample ht tp cp sp mp
 refine ⟨E,q,M,a,k+t,e,qp,m,ap,ε,ep,?_⟩
 filter_upwards [weights,sample] with n supplyN rich
 intro G g F f V v I _ inside many sparse
 apply rich _ _ _ (by simpa using many)
 ·exact fun z=>(holes_inside I U z inside).trans inter_subset_left
 intro z
 exact supplyN G g F f V v _ ((Nat.cast_le.mpr (Trials.delta_mono
  ((holes_inside I U z inside).trans inter_subset_right))).trans sparse)
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable {H:Family n (k+t)} {ξ:ℝ} {Y:Face n (k+t)}
open Pattern Residual
variable {V Z:Family n t} {R:Finset (Finset (Fin n))} {D E:ℕ}
def baseRate (j t:ℕ) (a:ℝ) := a^(j.choose t-1)/((j-t).factorial:ℝ)
theorem base_pos (j t:ℕ) (ap:0<a):0<baseRate j t a :=
 div_pos (pow_pos ap _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
theorem base_le (j t:ℕ) (ap:0<a) (al:a≤1):baseRate j t a≤1 :=
 (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos _):(0:ℝ)<(j-t).factorial)).mpr
   ((pow_le_one₀ ap.le al).trans (by exact_mod_cast Nat.factorial_pos (j-t)))
theorem reference_count (cnt:Counts V (k+t) a δ) (ht:t≤j) (le:j≤k+t)
 (hn:k+t≤n) (ap:0<a) (al:a≤1) (dp:0<δ) (m:e∈V):
 |baseRate j t a*(n:ℝ)^(j-t)-degree (legal V (∅ :Family n j)) e.val| ≤
   δ*(n:ℝ)^(j-t) := by
 obtain ⟨l,h⟩ := cnt.cliques (e.property.trans_le ht) le (le.trans hn)
 rw [e.property,Pattern.scale,Nat.choose_self] at l h
 rw [row_blocks m]
 have fp:(0:ℝ)<(j-t).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
 have eq:baseRate j t a*(n:ℝ)^(j-t)*((j-t).factorial:ℝ)=
  a^(j.choose t-1)*(n:ℝ)^(j-t) := by
  rw [baseRate,mul_right_comm,div_mul_cancel₀ _ fp.ne']
 have cost := mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (base_le j t ap al) dp.le) (pow_nonneg (Nat.cast_nonneg n) (j-t))
 have bound: |baseRate j t a*(n:ℝ)^(j-t)-(completions V j e.val).card| ≤
  δ*baseRate j t a*(n:ℝ)^(j-t) := by
  apply le_of_mul_le_mul_right _ fp
  rw [←abs_of_pos fp,←abs_mul,abs_of_pos fp,sub_mul,eq,
   mul_assoc δ,mul_assoc δ,eq,abs_le]
  constructor<;>linarith only [l,h]
 exact bound.trans (by simpa only [mul_one] using cost)
def allowedSets (D t j:ℕ) (R:Finset (Finset (Fin n))) (F:Family n k) (V:Family n t) :=
 goodSets D t j R F∩legal V (∅ :Family n j)
theorem inside_sets (host:Host D t R F)
 (rows:∀e:Face n t,e∈G↔e.val∈R)
 (m:Y∈allowedSets D t (k+t) R F V) (B:Face n k) (sub:B.val⊆Y.val):
 B∈legal (G∩V) F := by
 obtain ⟨a,b⟩ := mem_inter.mp m
 obtain ⟨_,out,g⟩ := mem_filter.mp (host.valid rows (mem_filter.mp a).2 B sub)
 exact mem_filter.mpr ⟨mem_univ _,out,fun _ l=>mem_inter.mpr
  ⟨g _ l,(mem_filter.mp b).2.2 _ (l.trans sub)⟩⟩
theorem sets_subset (host:Host D t R F)
 (rows:∀e:Face n t,e∈G↔e.val∈R):
 allowedSets D t k R F V⊆legal (G∩V) F := by
 intro T m
 obtain ⟨a,b⟩ := mem_inter.mp m
 obtain ⟨_,out,g⟩ := mem_filter.mp (host.valid rows (mem_filter.mp a).2 T (Subset.refl _))
 exact mem_filter.mpr ⟨mem_univ _,out,fun _ l=>mem_inter.mpr
  ⟨g _ l,(mem_filter.mp b).2.2 _ l⟩⟩
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable {H:Family n (k+t)} {ξ:ℝ} {Y:Face n (k+t)}
open Pattern Residual
variable {V Z:Family n t} {R:Finset (Finset (Fin n))} {D E:ℕ}
theorem degree_inter_bound (K L:Family n j) (e:Face n t) (ht:t≤j):
 degree K e.val+degree L e.val≤
  (n-t).choose (j-t)+degree (K∩L) e.val := by
 have eq := card_union_add_card_inter (K.filter fun T=>e.val⊆T.val)
  (L.filter fun T=>e.val⊆T.val)
 have upper := (degree_mono (subset_univ (K∪L)) e.val).trans_eq (full_degree e ht)
 unfold degree at upper ⊢
 rw [filter_union] at upper
 have q:(K∩L).filter (fun T=>e.val⊆T.val)=
  (K.filter fun T=>e.val⊆T.val)∩(L.filter fun T=>e.val⊆T.val) := by
  ext T
  simp only [mem_filter,mem_inter]
  tauto
 rw [q,←eq]
 exact Nat.add_le_add_right upper _
theorem host_loss (host:Host D t R F) (he:e.val∈R)
 (lo:t≤j) (hi:j≤k+t):
 D*(n-t).choose (j-t)≤D*degree (goodSets D t j R F) e.val+
  defect k t*n^(j-t) := by
 apply (host.count e he lo hi).trans
 exact Nat.add_le_add_left (Nat.mul_le_mul
  (Nat.mul_le_mul_left (2*lossCost k t) (show j-t≤k by omega))
  ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le n t) _))) _
theorem allowed_lower (host:Host D t R F) (he:e.val∈R)
 (lo:t≤j) (hi:j≤k+t) (budget:(defect k t:ℝ)≤D*δ)
 (V:Family n t):
 (degree (legal V (∅ :Family n j)) e.val:ℝ)≤
   degree (allowedSets D t j R F V) e.val+δ*(n:ℝ)^(j-t) := by
 have l := Nat.mul_le_mul_left D (degree_inter_bound (goodSets D t j R F)
  (legal V ∅) e lo)
 rw [Nat.mul_add,Nat.mul_add] at l
 have cnt := host_loss host he lo hi
 have pay:D*degree (legal V (∅ :Family n j)) e.val≤
  D*degree (allowedSets D t j R F V) e.val+defect k t*n^(j-t) := by
  unfold allowedSets
  omega
 have dp:(0:ℝ)<D := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) host.pos)
 apply le_of_mul_le_mul_left _ dp
 rw [mul_add,←mul_assoc (D:ℝ) δ]
 apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right budget
  (by positivity:0≤(n:ℝ)^(j-t))))
 exact_mod_cast pay
theorem reference_upper (G V:Family n t) (F:Family n k):
 legal (G∩V) F⊆legal V (∅ :Family n k) := by
 intro T m
 exact mem_filter.mpr ⟨mem_univ _,notMem_empty _,fun _ e=>
  (mem_inter.mp ((mem_filter.mp m).2.2 _ e)).2⟩
theorem allowed_estimates (host:Host D t R F)
 (rows:∀e:Face n t,e∈G↔e.val∈R) (cnt:Counts V (k+t) a δ)
 (ap:0<a) (al:a≤1) (dp:0<δ) (budget:(defect k t:ℝ)≤D*δ)
 (m:e∈G∩V):
 |baseRate k t a*(n:ℝ)^(k-t)-degree (legal (G∩V) F) e.val| ≤
   (2*δ)*(n:ℝ)^(k-t)∧
 (baseRate (k+t) t a-2*δ)*(n:ℝ)^k≤degree (allowedSets D t (k+t) R F V) e.val := by
 obtain ⟨g,v⟩ := mem_inter.mp m
 have root := (rows e).mp g
 have hi := host.high.le
 have hn:k+t≤n := by have := host.size;omega
 have lo := (reference_count cnt hi (Nat.le_add_right k t) hn ap al dp v)
 have low := allowed_lower host root hi (Nat.le_add_right k t) budget V
 have up := (Nat.cast_le (α := ℝ)).mpr (degree_mono (reference_upper G V F) e.val)
 have down := (Nat.cast_le (α := ℝ)).mpr
  (degree_mono (sets_subset (V := V) host rows) e.val)
 have big := reference_count cnt (Nat.le_add_left t k) le_rfl hn ap al dp v
 have enough := allowed_lower host root (Nat.le_add_left t k) le_rfl budget V
 rw [Nat.add_sub_cancel] at big enough
 have pos := mul_nonneg dp.le (pow_nonneg (Nat.cast_nonneg n) (k-t))
 rw [abs_le] at lo big ⊢
 exact ⟨⟨by linarith only [lo.1,up,pos],by linarith only [lo.2,low,down]⟩,
  by linarith only [enough,big.2]⟩
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable {H:Family n (k+t)} {ξ:ℝ} {Y:Face n (k+t)}
open Pattern Residual
variable {V Z:Family n t} {R:Finset (Finset (Fin n))} {D E:ℕ}
theorem make_templates (ht:t<k) (hn:2*(k+t)≤n)
 (hD:2≤D) (dense:Dense D G) (sparse:D^(k-t+1)*delta t F≤Designs.B n k t)
 (cnt:Counts V (k+t) a δ) (ap:0<a) (al:a≤1) (dp:0<δ)
 (budget:(defect k t:ℝ)≤D*δ) (xp:0<ξ) (cp:0<c)
 (xl:2*δ≤ξ) (cl:c+2*δ≤baseRate (k+t) t a):
 ∃H,Templates (G∩V) F H (baseRate k t a) c ξ := by
 obtain ⟨R,_,down,rows,ext⟩ := dense
 have host:Host D t R F := ⟨ht,hD,hn,fun _ m=>(down _ m).2,ext,sparse⟩
 refine ⟨allowedSets D t (k+t) R F V,ht.le,by omega,base_pos _ _ ap,cp,xp,
  fun _ m B b=>inside_sets host rows m B b,?_,?_⟩
 ·intro e m
  exact (mul_le_mul_of_nonneg_right (by linarith:c≤baseRate (k+t) t a-2*δ)
   (pow_nonneg (Nat.cast_nonneg n) _)).trans
   (allowed_estimates host rows cnt ap al dp budget m).2
 intro e m
 exact (allowed_estimates host rows cnt ap al dp budget m).1.trans
  (mul_le_mul_of_nonneg_right xl (by positivity))
theorem host_degree (hD:2≤D)
 (dense:Dense (2*D^(k-t+1)) G) (sparse:2*D^(k-t+1)*delta t F≤Designs.B n k t)
 (tp:1≤t) (small:(delta (t-1) Z:ℝ)≤(1/(2*(D:ℝ)))*n):
 Dense D (G \ Z)∧D^(k-t+1)*delta t F≤Designs.B n k t := by
 have dp:0<(D:ℝ) := Nat.cast_pos.mpr (by omega)
 have a:D≤D^(k-t+1) := Nat.le_self_pow (by omega) _
 have b:2*D*delta (t-1) Z≤n := by
  have q := mul_le_mul_of_nonneg_left small (by positivity:(0:ℝ)≤2*D)
  rw [←mul_assoc,mul_one_div_cancel (by positivity),one_mul] at q
  exact_mod_cast q
 exact ⟨Reserve.dense_remove tp (Repair.weaken (Nat.mul_le_mul_left _ a) dense) b,
  (Nat.mul_le_mul_right _ (by omega:D^(k-t+1)≤2*D^(k-t+1))).trans sparse⟩
theorem parameters (k t:ℕ) (ap:0<a):
 ∃(c ξ δ:ℝ) (D:ℕ),0<c∧0<ξ∧0<δ∧2≤D∧
  magnitude k t c ξ≤1∧2*δ≤ξ∧c+2*δ≤baseRate (k+t) t a∧
  (defect k t:ℝ)≤D*δ := by
 let c := baseRate (k+t) t a/2
 have cp:0<c := half_pos (base_pos _ _ ap)
 obtain ⟨ξ,xp,small⟩ := small_shift k t cp
 let δ := min (ξ/2) (c/2)
 have dp:0<δ := lt_min (half_pos xp) (half_pos cp)
 obtain ⟨D,d⟩ := exists_nat_gt ((defect k t:ℝ)/δ)
 refine ⟨c,ξ,δ,D+2,cp,xp,dp,by omega,small,?_,?_,?_⟩
 ·linarith [show δ≤ξ/2 from min_le_left _ _]
 ·have h:δ≤c/2 := min_le_right _ _
  unfold c at*
  linarith only [h]
 exact (div_le_iff₀ dp).mp (d.le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _)))
end
end Designs.Masks
end
end
section
section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section
variable {α β ι γ:Type} {n k t r b d q j:ℕ} {a p c s δ ε C:ℝ}
 {G A L S:Family n t} {F X K:Family n k} {e u:Face n t} {B T:Face n k}
open Signed Balance
variable {U Y:Family n k} {w:Face n k→ℝ}
variable {H:Family n (k+t)} {ξ:ℝ} {Y:Face n (k+t)}
open Pattern Residual
variable {V Z:Family n t} {R:Finset (Finset (Fin n))} {D E:ℕ}
theorem weighted_hosts (ht:t<k) (tp:1≤t):WeightedHosts k t := by
 intro a ap al
 obtain ⟨c,ξ,δ,D,cp,xp,dp,d,small,xl,cl,budget⟩ := parameters k t ap
 obtain ⟨ε,ep,cnt⟩ := all_patterns (k+t) t ap al dp
 have pp := base_pos k t ap
 have dpos:0<D := by omega
 exact ⟨2/baseRate k t a,1/(2*(D:ℝ)),2*D^(k-t+1),ε,by positivity,by positivity,
  Nat.mul_pos (by decide) (Nat.pow_pos dpos),ep,by
  filter_upwards [cnt,eventually_ge_atTop (2*(k+t))] with n reg hn
  intro G g F f V v Z z
  obtain ⟨dense,sparse⟩ := host_degree d g f tp z
  obtain ⟨H,h⟩ := make_templates ht hn d dense sparse (reg V v) ap al dp budget xp cp xl cl
  rw [show (G∩V) \ Z=(G \ Z)∩V by ext;simp [and_right_comm]]
  exact ⟨_,_,h.weights small⟩⟩
theorem colouring_law (ht:t<k) (tp:1≤t):Trials.Colouring k t :=
 colouring ht tp (weighted_hosts ht tp)
end
end Designs.Masks
end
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
theorem tiles_eq (U:Finset (Fin w)) (S:Finset (Fin w ↪ Fin n)):S.biUnion (atTile t U)=({e:Face n t | ∃i∈S,e.1⊆U.map i}:Finset (Face n t)) := by
 ext e;simp [mem_atTile]
end Designs.Step
end
section
namespace Designs.Step
open Finset Filter Trials Pattern Poisson Signed Reserve Link Residual Extension Balance
open scoped Classical
variable {n k t w q m C:ℕ}
theorem div_iff {A:Family n t}:Divisible k (loadOf A)↔∀U:Finset (Fin n),#U<t→(k-#U).choose (t-#U)∣ #{e∈A | U⊆e.1} := by
 rw [divisible_iff]
 exact ⟨fun h U hU=>h _ hU ⟨U,rfl⟩,fun h j hj U=>by have := h U.1 (by rw [U.2];exact hj);rwa [U.2] at this⟩
def Sel0 (q C:ℕ) (F:Family n k) (tiles:Finset (Family n t)) (A:Family n t) (X:Family n k):Prop :=
 ∃V P:Family n t,∃M:Finset (Finset (Fin n)),P⊆V∧Divisible k (loadOf V)∧Sm q M∧V⊆A∧
  (∀W⊆P,Divisible k (loadOf (V \ W))→∃D⊆V \ W,Tilewise k tiles D∧Fill (loadOf ((V \ W) \ D)) F X)∧
  ∀e∉V,(∀S∈M,¬S⊆e.1)→Many C P F e
def PS (q C:ℕ) (U:Finset (Fin w)) (F:Finset (Face n k)) (S:Finset (Fin w ↪ Fin n)) (x:Lists n k t m):Prop :=
 let v (A:Finset (Face n t)) := ∀U,#U<t→(k-#U).choose (t-#U)∣ #{e∈A | U⊆e.1}
 ∃V P:Finset (Face n t),∃M,P⊆V∧v V∧Sm q M∧(∀e∈V,∃i∈S,e.1⊆U.map i)∧
 (∀W⊆P,v (V \ W)→∃D⊆V \ W,(∀i∈S,v {e∈D | e.1⊆U.map i})∧
 ∃Q:Finset (Face n k),(∀B∈Q,B∉F∧∃e i,(x e i).1=B)∧
 ∀e:Face n t,#{B∈Q | e.1⊆B.1}=if e∈(V \ W) \ D then 1 else 0)∧∀e∉V,(∀S∈M,¬S⊆e.1)→
 n^(k-t)≤C* #{B:Face n k | B∉F∧e.1⊆B.1∧∀g:Face n t,g.1⊆B.1→ g=e∨g∈P}
theorem tilewise_iff {U:Finset (Fin w)} {S:Finset (Fin w ↪ Fin n)} {V:Family n t}:Tilewise k (S.image (atTile t U)) V↔
 ∀i∈S,∀T:Finset (Fin n),#T<t→(k-#T).choose (t-#T)∣ #{e∈({e∈V | e.1⊆U.map i}:Finset (Face n t)) | T⊆e.1} := by
 unfold Tilewise
 simp only [mem_image,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
 refine forall₂_congr fun i _=>?_
 rw [div_iff,show V∩atTile t U i=({e∈V | e.1⊆U.map i}:Finset (Face n t)) by ext;simp [mem_atTile]]
theorem ps_iff {U:Finset (Fin w)} {F:Finset (Face n k)} {S:Finset (Fin w ↪ Fin n)} {x:Lists n k t m}:
 Sel0 q C F (S.image (atTile t U)) (S.biUnion (atTile t U)) (seen x)↔PS q C U F S x := by
 unfold Sel0 PS
 refine exists_congr fun V=>exists_congr fun P=>exists_congr fun M=>and_congr_right fun _=>and_congr div_iff (and_congr_right fun _=>and_congr ?_ (and_congr ?_ ?_))
 ·rw [tiles_eq]
  exact forall₂_congr fun e _=>by simp
 ·refine forall₂_congr fun W _=>imp_congr div_iff (exists_congr fun D=>and_congr_right fun _=>and_congr tilewise_iff fill_iff)
 ·exact forall₂_congr fun e _=>imp_congr_right fun _=>many_iff'
theorem rel_iff {p:Family n k→Prop} {κ M:ℕ}:Reliable t κ M p↔∀m,n≤2^(κ*m)→∃Z:Finset (Lists n k t m),n^M* #Z≤ #Z+ #Zᶜ∧∀x∉Z,p (seen x) := by
 refine forall₂_congr fun m _=>?_
 simp only [card_add_card_compl]
 refine ⟨fun h=>⟨_,h,fun x hx=>by simpa using hx⟩,fun ⟨Z,h,g⟩=>(Nat.mul_le_mul_left _ (card_le_card fun x hx=>?_)).trans h⟩
 by_contra c
 exact (mem_filter.mp hx).2 (g x c)
def PP (k t:ℕ):Prop := ∀q,∀ᶠ h in atTop,(∀i<t,(k-i).choose (t-i)∣(h-i).choose (t-i))→∀w (U:Finset (Fin w)),#U=h→
 ∃ν>0,∀b>(0:ℝ),∃s>0,s≤b∧∃C,∀ᶠ n in atTop,
 ∀F:Finset (Face n k),(∀e:Face n t,C* #{B∈F | e.1⊆B.1}≤(n-t).choose (k-t))→RR t (n := n) U s ν 64 fun S=>
 ∀m,n≤2^(q*m)→∃Z:Finset ((e:Face n t)→Fin m→{B:Face n k // e.1⊆B.1}),n^q* #Z≤ #Z+ #Zᶜ∧∀x∉Z,PS q C U F S x
end Designs.Step
end
section
namespace Designs.Step
open Finset Filter Trials Pattern Poisson Signed Reserve Link Residual Extension Balance Words Sampling Real
open scoped Classical
variable {n k t w q m C D H a κ M:ℕ} {F X Y:Family n k} {G:Family n t} {R:Finset (Family n t)→Family n t→Prop} {U:Finset (Fin w)}
def Two (D:ℕ) (G:Family n t) (F:Family n k) (R:Finset (Family n t)→Family n t→Prop) (X:Family n k) :=
 ∃H⊆G,D*delta (t-1) H≤n∧Trials.Prepared H F R X
def Data0 (q D C:ℕ) (G:Family n t) (F X:Family n k) :=
 ∃R P:Family n t,∃M:Finset (Finset (Fin n)),R⊆G∧Divisible k (loadOf R)∧D*delta (t-1) R≤n∧
  Absorbs R P F X∧Sm q M∧∀e∈G,e∉R→(∀S∈M,¬S⊆e.1)→Many C P F e
theorem finish0 (ht:t≤k) (a:Two D G F (fun T A=>Reliable t κ M (Sel0 q C F T A)) X):
 Reliable t κ M (fun Y=>Data0 q D C G F (X∪Y)) := by
 obtain ⟨H,h,b,tiles,A,J,ready,inc,sub,dj,use⟩ := a
 refine ready.mono ?_
 rintro Y ⟨V,P,M,pv,dV,small,va,abs,menus⟩
 have dJ := dj.mono_right va
 have bound:J∪V⊆H := union_subset sub (va.trans inc)
 have size:delta (t-1) (J∪V)≤delta (t-1) H :=
  Finset.sup_le fun e _=>(degree_mono bound e.val).trans (degree_le_delta _ _)
 have base := empty_states use
 have add {W:Family n t} (hW:Disjoint J W) (h:Divisible k (loadOf W)):Divisible k (loadOf (J∪W)) := by
  rw [div_iff] at base h ⊢
  intro U hU
  rw [filter_union,card_union_of_disjoint (disjoint_filter_filter hW)]
  exact dvd_add (base U hU) (h U hU)
 refine ⟨J∪V,P,M,bound.trans h,add dJ dV,(Nat.mul_le_mul_left D size).trans b,
  ⟨pv.trans subset_union_right,fun W hW div=>?_⟩,small,fun e _ he live=>menus e (fun h=>he (mem_union_right _ h)) live⟩
 have eq:(J∪V) \ W=J∪(V \ W) := by
  ext e
  by_cases h:e∈J
  ·have no:e∉W := fun u=>disjoint_left.mp dJ h (pv (hW u))
   simp [h,no]
  simp [h]
 rw [eq] at div ⊢
 have inside:V \ W⊆A := sdiff_subset.trans va
 have dW := dj.mono_right inside
 obtain ⟨E,hE,states,Q,clean,found,cover⟩ := abs W hW (div_right dW div base)
 have step:Partial (loadOf (J∪(V \ W))) (loadOf (J∪E)) F Y := by
  refine ⟨Q,clean,found,fun e=>?_⟩
  rw [cover]
  unfold loadOf
  by_cases a:e∈J
  ·have no:e∉V \ W := disjoint_left.mp dW a
   simp only [mem_union,a,true_or,if_true,mem_sdiff (s := V \ W),no,false_and,if_false]
  by_cases c:e∈E
  ·simp only [mem_union,a,c,hE c,or_true,if_true,mem_sdiff (s := V \ W),not_true,and_false,if_false]
  ·simp only [mem_union,a,c,false_or,if_false,mem_sdiff (s := V \ W),not_false_eq_true,and_true,or_self,add_zero]
 rw [union_comm X Y]
 exact step.combine ht (fun e=>by unfold loadOf;split<;>omega) (use E (hE.trans inside) states)
theorem two_mono' (s:X⊆Y) (a:Two D G F R X):Two D G F R Y := by
 obtain ⟨H,h,b,p⟩ := a
 exact ⟨H,h,b,prepared_mono s p⟩
theorem combine0 (ht:t≤k) (mp:1≤M) (hn:2^κ<n)
 (one:Reliable t (3*κ) (M*2) (Two D G F (fun T A=>Reliable t (3*κ) (M*2) (Sel0 q C F T A)))):
 Reliable t κ M (Data0 q D C G F) :=
 Residual.bind hn one (fun _ h=>finish0 ht h) (fun s ⟨R,P,M,r,d,s',a,f,m⟩=>⟨R,P,M,r,d,s',absorbs_mono a s,f,m⟩) mp
theorem process0 {z:Tape n m w} (ht:t≤k) (tp:1≤t) (hq:1≤q) (ha:1≤a) (hp:1≤H)
 (big:2^(3*κ*(q*width H (M*2+1) (q*a)))<n)
 (size:k≤U.card) (adm:Admissible U.card k t 1) (all:AllStates k t U)
 (off:Supplied D q H a U G F R z):
 Reliable t (3*κ) (M*2+1) (PaidBy t Can (Two D G F R) z) := by
 obtain ⟨s,index,read,apart,clean,W,sub,thin,σ,pos,le,supply,mark⟩ := off
 obtain ⟨aux,role⟩ := roles (t := t) size
 let b := layout (F := F) all role apart (fun i e _=>clean i (aux e))
 have draw:Drawn z b := by
  refine ⟨index,?_⟩
  intro i e _ u hu
  change u∈(aux e).val.map i.val at hu
  obtain ⟨x,_,rfl⟩ := mem_map.mp hu
  exact ⟨x,(read i x).symm⟩
 have prob:exp (-(σ^2*Fintype.card ↥s))<
  pr univ (1/Fintype.card (Vertex k t U)) (Prunable b.tile σ R) := mark
 refine (first_sample ht tp hq ha hp big draw (graph_connected k t U)
  (vertices_many all adm (ht.trans size)) pos le supply prob).mono ?_
 rintro X ⟨Q,pay,test,ok⟩
 exact ⟨Q,pay,test,W,sub,thin,ok⟩
end Designs.Step
end
section
namespace Designs.Step
open Finset Filter Trials Pattern Poisson Signed Reserve Link Residual Extension Balance Words Sampling Real
open scoped Classical
variable {n k t w q m C D H a κ M:ℕ} {F X Y:Family n k} {G:Family n t} {R:Finset (Family n t)→Family n t→Prop} {U:Finset (Fin w)}
theorem robust_of_rr {s ν:ℝ} {P:Finset (Fin w ↪ Fin n)→Prop} (hs:0≤ s) (h:RR t U s ν 64 P)
 (use:∀S,P S→R (S.image (atTile t U)) (S.biUnion (atTile t U))):
 pr univ (rate n t U s) (fun Y=>¬Robust U (ν*s*n^t) R Y)≤1/64 := by
 rw [rr_iff] at h
 refine le_trans ?_ ((le_div_iff₀' (by norm_num:(0:ℝ)<64)).mpr h)
 refine pr_mono (rate_nonneg _ _ _ hs) (rate_le _ _ _ _) fun Y _ no ok=>no fun V v sep cost=>?_
 obtain ⟨S,i,r⟩ := ok V v sep cost
 exact ⟨S,i,use S r⟩
theorem construct0 {j:ℕ} (ht:t≤k) (tp:1≤t) (mp:1≤M)
 (hq:1≤q) (ha:1≤a) (hp:1≤H)
 (hn:2^(3*κ)<n)
 (wide:2^(3*(3*κ)*(q*width H (M*2*2+1) (q*a)))<n)
 (big:2^(3*(3*κ)*(2*width 1 (M*2*2*2) 2))<n)
 (small:8*cost (3*(3*κ)) t (M*2*2)*m*w^k≤n^t)
 (size:k≤U.card) (adm:Admissible U.card k t 1) (all:AllStates k t U)
 (many:Fintype.card (Tape n m w)≤
   2*(univ.filter (Supplied (m := m) D q H a U G F (fun T A=>Reliable t (3*κ) (M*2) (Sel0 j C F T A)))).card):
 Reliable t κ M (Data0 j D C G F) := by
 have h := (Nat.pow_le_pow_right (by decide:0<2)
  (Nat.le_mul_of_pos_left κ (by decide:0<3))).trans_lt hn
 apply combine0 ht mp h
 exact obtain_support ht tp (by omega) hn big small many (fun s=>two_mono' s)
  (fun _ hz=>process0 ht tp hq ha hp wide size adm all (mem_filter.mp hz).2)
theorem core (ht:t<k) (tp:1≤t) (pp:PP k t) (masks:Colouring k t) (d:ℕ) (dp:1≤d):
 ∃E C:ℕ,1≤E∧1≤C∧ ∀ᶠ n in atTop,∀G:Family n t,Residual.Dense E G→∀F:Family n k,
  E*delta t F≤Designs.B n k t→Reliable t d d (Data0 (3*d) d C G F) := by
 obtain ⟨z,top⟩ := eventually_atTop.1 (pp (3*d))
 obtain ⟨_,find⟩ := Pad.nearby ht.le tp
 obtain ⟨h,large,_,adm⟩ := find (max z k) (le_max_right _ _)
 have size:k≤h := (le_max_right _ _).trans large
 obtain ⟨w,U,eq,all,_,_⟩ := cap ht.le size adm
 let budget := 8*cost (3*(3*d)) t (d*2*2)*w^k
 have ku:k≤U.card := by rwa [eq]
 have tu := ht.le.trans ku
 have kw:k≤w := ku.trans (by simpa using card_le_univ U)
 obtain ⟨r,rp,rs,host⟩ := host_parameters dp
 obtain ⟨mp,ms⟩ := marking_rate k t U
 obtain ⟨ν,vp,mark⟩ := top h ((le_max_left _ _).trans large) (fun i hi=>by have := adm i hi;rwa [one_mul] at this) w U eq
 obtain ⟨σ,sp,ss,cap,pay⟩ := offer_parameters mp vp
 obtain ⟨η,ep,colours⟩ := masks w U ku all r σ rp rs sp ss
 let z := min (η/3) 1
 have zp:0<z := by unfold z;positivity
 have zs:z≤1 := min_le_right _ _
 have price:z+2*z≤η := by linarith [show z≤η/3 from min_le_left _ _]
 obtain ⟨s₀,small,cheap⟩ := small_density budget w mp rp zp sp
 obtain ⟨s,pos,le,C,robust⟩ := mark s₀ small
 obtain ⟨aff,rare,background,degree⟩ := cheap s le
 have s1:s≤1 := by linarith [aff.1]
 obtain ⟨E,q,H,a,b,pe,pq,ph,pa,ε,ep',colour⟩ := colours _ (density_pos w pos mp)
 obtain ⟨E',bigger,fits⟩ := wide_enough t w E sp
 have ep'':0< min ε r := lt_min ep' rp
 refine ⟨E'+C,C+1,by omega,by omega,?_⟩
 filter_upwards [robust,colour,eventually_ge_atTop (2*w),
  eventually_ge_atTop (32*(budget+1)),plenty tp tu mp pos s1,
  gain_bound tp w pos mp sp,host_high tu pos mp rp rs ep'' background (max b t),
  host_high tu pos mp zp zs zp degree t,eventually_gt_atTop (2^(3*d)),
  eventually_gt_atTop (2^(3*(3*d)*(q*width H (d*2*2+1) (q*a)))),
  eventually_gt_atTop (2^(3*(3*d)*(2*width 1 (d*2*2*2) 2)))] with n pruneN colourN hn big many gain high thin hn' wide big'
 intro G g F f
 have fs {x:ℕ} (hx:x≤E'+C):x*delta t F≤Designs.B n k t := (Nat.mul_le_mul_right _ hx).trans f
 have np:0<n := by omega
 have pruneF := robust_of_rr (R := fun T A=>Reliable t (3*d) (d*2) (Sel0 (3*d) (C+1) F T A)) pos.le
  (pruneN F (mul_delta_le.mp (fs (by omega)))) fun S h=>rel_iff.mpr fun m hm=>by
    obtain ⟨Z,z,good⟩ := h m hm
    refine ⟨Z,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right np (by omega))).trans z,fun x hx=>?_⟩
    obtain ⟨V,P,M,a,b,c,d,e,f⟩ := ps_iff.mpr (good x hx)
    exact ⟨V,P,M,a,b,c,d,e,fun i hi l=>(f i hi l).trans (Nat.mul_le_mul_right _ (by omega))⟩
 have g' := Repair.weaken (show E'≤E'+C by omega) g
 obtain ⟨m,small,many⟩:∃m:ℕ,budget*m≤n^t∧Fintype.card (Tape n m w)≤
  2*(univ.filter (Supplied (m := m) d q H a U G F (fun T A=>Reliable t (3*d) (d*2) (Sel0 (3*d) (C+1) F T A)))).card := by
  apply bernoulli_trials tp tu hn big mp pos aff
  have ok := typical_offers ht.le kw tu hn mp pos aff.1 sp cap rare (pe.trans bigger) fits g' (fs (by omega)) many
  apply offer_risk tp tu hn mp ms pos aff.1 ok high thin zp price pruneF
  have col := colourN G (Repair.weaken bigger g') F (fs (by omega))
  intro X
  apply successful tp tu hn mp ms rfl pos s1 sp ss pay rp ep''
   (host _ (min_le_right _ _)) (le_max_right _ _) gain
  exact fun V v=>col V (weaken_uniform (le_max_left _ _) (min_le_left _ _) v)
 rw [mul_right_comm] at small
 exact construct0 ht.le tp dp pq pa ph hn' wide big' small ku (by rwa [eq]) all many
end Designs.Step
end
section
namespace Designs.Step
open Finset Filter Trials Pattern Poisson Signed Reserve Link Residual Extension Balance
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
theorem tt_of_pp {k t:ℕ} (ht:2≤t) (hk:t<k) (h:PP k t):TT k t := by
 intro q
 obtain ⟨E,C,hE,hC,H⟩ := core hk (by omega) h (Masks.colouring_law hk (by omega)) (q+1) (by omega)
 obtain ⟨n₀,H⟩ := eventually_atTop.1 H
 refine ⟨E+C+n₀,by omega,fun n hn X zero down ext F hF m hm=>?_⟩
 have weak {a b:ℕ} (c:(E+C+n₀)*a≤b):E*a≤b := (Nat.mul_le_mul_right _ (by omega)).trans c
 have weak' {a d:ℕ} (e:q≤d) (c:d*a≤n):q*a≤n := (Nat.mul_le_mul_right _ e).trans c
 have rows (e:Face n t):e∈(univ.filter fun e:Face n t=>e.val∈X)↔e.val∈X := by simp
 obtain ⟨Z,z,good⟩ := rel_iff.mp (H n (by omega) (univ.filter fun e:Face n t=>e.val∈X)
  ⟨X,zero,down,rows,fun U a b=>weak (ext U a b)⟩ F (mul_delta_le.mpr fun U=>weak (hF U))) m
  (hm.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))))
 have np:0<n := by omega
 refine ⟨Z,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right np (by omega))).trans z,fun x hx=>?_⟩
 obtain ⟨R,P,M,inG,dvR,dgR,⟨PR,fill⟩,⟨e0,sm⟩,many⟩ := good x hx
 exact ⟨R,P,M,PR,div_iff.mp dvR,⟨e0,fun U=>weak' (by omega) (sm U)⟩,fun e he=>(rows e).mp (inG he),
  fun U=>weak' (by omega) (mul_delta_le.mp dgR U),fun U hU d=>fill_iff.mp (fill U hU (div_iff.mpr d)),
  fun e r he live=>(many_iff'.mp (many e ((rows e).mpr he) r live)).trans (Nat.mul_le_mul_right _ (by omega))⟩
end Designs.Step
end
section
namespace Designs.Step
theorem q3:∀k t:ℕ,2≤t→t<k→PP k t→TT k t := fun _ _ ht hk=>tt_of_pp ht hk
end Designs.Step
end
theorem OMA.solution : OMA.R_SteinerSystems_infinitely_many_steiner_t5_R2.H3 := Designs.Step.q3
