import OMAStatements.S_oeis_a217876
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finite.Perm
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!  Completing a partial permutation

Nonattacking rooks specify a bijection between their occupied rows and
columns. On the complementary sets the permutation is completely free.
-/

namespace Conjectures.Rook
noncomputable section
open Finset Equiv
variable {ι α : Type*}

abbrev q0 (r : ι ↪ α) := {x : α // x ∉ Set.range r}
abbrev q1 (r c : ι ↪ α) := {π : Equiv.Perm α // ∀ i, π (r i)=c i}

def q2 (r : ι ↪ α) : ι ⊕ q0 r ≃ α := by
  classical
  exact ((Equiv.ofInjective r r.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (fun x => x∈Set.range r))

theorem q3 (r : ι ↪ α) (i : ι) : q2 r (.inl i)=r i := rfl
theorem q4 (r : ι ↪ α) (o : q0 r) : q2 r (.inr o)=o.val := rfl

def q5 (r c : ι ↪ α) (e : q0 r ≃ q0 c) : Equiv.Perm α :=
  ((q2 r).symm.trans ((Equiv.refl ι).sumCongr e)).trans (q2 c)

theorem q6 (r c : ι ↪ α) (e : q0 r ≃ q0 c) (i : ι) :
    q5 r c e (r i)=c i := by
  have hi : (q2 r).symm (r i)=.inl i := (q2 r).symm_apply_eq.mpr (q3 r i).symm
  simp [q5,hi,q3]

theorem q7 (r c : ι ↪ α) (e : q0 r ≃ q0 c) (o : q0 r) :
    q5 r c e o.val=(e o).val := by
  have hi : (q2 r).symm o.val=.inr o := (q2 r).symm_apply_eq.mpr (q4 r o).symm
  simp [q5,hi,q4]

def q8 (r c : ι ↪ α) : (q0 r ≃ q0 c) ≃ q1 r c := by
  let φ (e : q0 r ≃ q0 c) : q1 r c := ⟨q5 r c e,q6 _ _ _⟩
  apply Equiv.ofBijective φ
  constructor
  · intro e e' h
    ext o
    have he := congrArg (fun π : q1 r c => π.val o.val) h
    simpa only [φ,q7] using he
  · intro π
    have hf (x : α) : x∉Set.range r ↔ π.1 x∉Set.range c := by
      constructor
      · rintro hx ⟨i,hi⟩
        exact hx ⟨i,π.1.injective ((π.2 i).trans hi)⟩
      · rintro hx ⟨i,rfl⟩
        exact hx ⟨i,(π.2 i).symm⟩
    let e : q0 r ≃ q0 c := π.1.subtypeEquiv hf
    refine ⟨e,Subtype.ext (Equiv.ext fun x => ?_)⟩
    by_cases h : x∈Set.range r
    · obtain ⟨i,rfl⟩ := h
      exact (q6 r c e i).trans (π.2 i).symm
    · exact q7 r c e ⟨x,h⟩

theorem q9 [Fintype α] [Fintype ι] (r : ι ↪ α) :
    Nat.card (q0 r)=Fintype.card α-Fintype.card ι := by
  classical
  change Nat.card ↥((Set.range r)ᶜ)=_
  rw [Nat.card_eq_fintype_card,Fintype.card_compl_set,Fintype.card_range]

end
end Conjectures.Rook

/-!  Matchings of one path and two disjoint paths

The edges selected in a linear path have nonconsecutive indices.
Deleting the last vertex gives the two terms of a Fibonacci recurrence.
-/

namespace Conjectures.Rook.Path
open Finset
noncomputable section

def q10 (s : Finset ℕ) := ∀ i∈s, i+1∉s

def q11 (l : ℕ) : Finset (Finset ℕ) :=
  ((range (l-1)).powerset).filter (fun s => ∀ i∈s, i+1∉s)

theorem q12 {l : ℕ} {s : Finset ℕ} :
    s∈q11 l ↔ (∀ i∈s, i<l-1) ∧ q10 s := by
  simp only [q11,mem_filter,mem_powerset,q10,Finset.subset_iff,mem_range]

theorem q13 {l : ℕ} {s : Finset ℕ} (hs : s∈q11 l) : l∉s := by
  intro h
  have := (q12.mp hs).1 l h
  omega

theorem q14 (n : ℕ) : q11 (n+2)=q11 (n+1) ∪ (q11 n).image (insert n) := by
  ext s
  rw [mem_union,mem_image]
  constructor
  · intro hs
    obtain ⟨hb,hd⟩ := q12.mp hs
    by_cases h : n∈s
    · right
      refine ⟨s.erase n,q12.mpr ⟨?_,?_⟩,Finset.insert_erase h⟩
      · intro i hi
        obtain ⟨hne,hi⟩ := mem_erase.mp hi
        have hle := hb i hi
        have hprev : i+1≠n := by intro e; exact hd i hi (e ▸ h)
        omega
      · intro i hi he
        exact hd i (mem_of_mem_erase hi) (mem_of_mem_erase he)
    · left
      exact q12.mpr ⟨fun i hi => by
        have := hb i hi
        have hne : i≠n := fun e => h (e ▸ hi)
        omega,hd⟩
  · rintro (hs|⟨t,ht,rfl⟩)
    · obtain ⟨hb,hd⟩ := q12.mp hs
      exact q12.mpr ⟨fun i hi => by have := hb i hi; omega,hd⟩
    · obtain ⟨hb,hd⟩ := q12.mp ht
      refine q12.mpr ⟨?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · omega
        · have := hb i hi; omega
      · intro i hi hi'
        rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hi' with he|he
        · omega
        · have := hb _ he; omega
        · have := hb _ hi; omega
        · exact hd i hi he

def q15 (l : ℕ) (f : ℕ → ℤ) : ℤ := ∑ s ∈ q11 l, f s.card
def q16 (f : ℕ → ℤ) (j : ℕ) := f (j+1)

theorem q17 (f : ℕ → ℤ) : q15 0 f=f 0 := by simp [q15,q11,Finset.filter_singleton]
theorem q18 (f : ℕ → ℤ) : q15 1 f=f 0 := by simp [q15,q11,Finset.filter_singleton]

theorem q19 (n : ℕ) (f : ℕ → ℤ) : q15 (n+2) f=q15 (n+1) f+q15 n (q16 f) := by
  simp only [q15,q14]
  rw [sum_union]
  · congr 1
    rw [sum_image]
    · apply sum_congr rfl
      intro s hs
      rw [card_insert_of_notMem (q13 hs)]
      rfl
    · intro s hs t ht e
      simpa [q13 hs,q13 ht] using congrArg (fun u : Finset ℕ => u.erase n) e
  · apply disjoint_left.mpr
    intro s hs h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    have he := (q12.mp hs).1 n (mem_insert_self ..)
    omega

def q20 (a b : ℕ) (f : ℕ → ℤ) : ℤ := q15 a (fun i => q15 b (fun j => f (i+j)))

end
end Conjectures.Rook.Path

/-!  The q24 of matchings of each size in a path -/

namespace Conjectures.Rook.Path
open Finset
noncomputable section

def q21 (j i : ℕ) : ℤ := if i=j then 1 else 0

theorem q22 (l j : ℕ) : q15 l (q21 j)=(Nat.choose (l-j) j:ℤ) := by
  induction l using Nat.twoStepInduction generalizing j with
  | zero =>
    rw [q17]
    cases j <;> simp [q21]
  | one =>
    rw [q18]
    cases j with
    | zero => simp [q21]
    | succ j => cases j <;> simp [q21]
  | more l h₀ h₁ =>
    rw [q19,h₁]
    cases j with
    | zero =>
      have h : q16 (q21 0)=(fun _ => 0) := by funext i; simp [q16,q21]
      simp [h,q15]
    | succ j =>
      have h : q16 (q21 (j+1))=q21 j := by funext i; simp [q16,q21]
      rw [h,h₀]
      by_cases hle : j≤l
      · rw [show l+2-(j+1)=(l-j)+1 by omega,Nat.choose_succ_succ,
          show l+1-(j+1)=l-j by omega,Nat.cast_add]
        ring
      · have hj : l+2-(j+1)<j+1 := by omega
        rw [Nat.choose_eq_zero_of_lt hj,
          Nat.choose_eq_zero_of_lt (show l-j<j by omega),
          Nat.choose_eq_zero_of_lt (show l+1-(j+1)<j+1 by omega)]
        simp

end
end Conjectures.Rook.Path

/-!  Completing a prescribed q11 of fixed points and transpositions

An involution specified on an embedded finite set is freely specified
by another involution on its complement. The construction uses actual
permutations and conjugation along the decomposition of the set.
-/

namespace Conjectures.Involution
open Finset Equiv Conjectures.Rook
noncomputable section
open scoped Classical
abbrev q23 (α : Type*) := {σ : Equiv.Perm α // Function.Involutive σ}
def q24 (n : ℕ) := Nat.card (q23 (Fin n))

def q25 {α β : Type*} (e : α ≃ β) : q23 α ≃ q23 β where
  toFun σ := ⟨e.permCongr σ.1, fun x => by simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,Equiv.apply_symm_apply]; rw [σ.2]; simp⟩
  invFun σ := ⟨e.symm.permCongr σ.1, fun x => by simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,Equiv.apply_symm_apply]; rw [σ.2]; simp⟩
  left_inv σ := Subtype.ext (by ext x; simp [Equiv.permCongr_apply])
  right_inv σ := Subtype.ext (by ext x; simp [Equiv.permCongr_apply])

theorem q26 (α : Type*) [Finite α] : Nat.card (q23 α)=q24 (Nat.card α) := by
  exact Nat.card_congr (q25 (Finite.equivFin α))

variable {ι α : Type*}
abbrev q27 (r : ι ↪ α) (τ : q23 ι) := {σ : q23 α // ∀ i, σ.1 (r i)=r (τ.1 i)}

def q28 (r : ι ↪ α) (τ : q23 ι) (φ : q23 (q0 r)) : q23 α :=
  q25 (q2 r) ⟨τ.1.sumCongr φ.1, by rintro (i|x); exact congrArg Sum.inl (τ.2 i); exact congrArg Sum.inr (φ.2 x)⟩

theorem q29 (r : ι ↪ α) (τ : q23 ι) (φ : q23 (q0 r)) (i : ι) :
    (q28 r τ φ).1 (r i)=r (τ.1 i) := by
  have e : (q2 r).symm (r i)=.inl i := (q2 r).symm_apply_eq.mpr (q3 r i).symm
  simp [q28,q25,e,q3]

theorem q30 (r : ι ↪ α) (τ : q23 ι) (φ : q23 (q0 r)) (x : q0 r) :
    (q28 r τ φ).1 x.val=(φ.1 x).val := by
  have e : (q2 r).symm x.val=.inr x := (q2 r).symm_apply_eq.mpr (q4 r x).symm
  simp [q28,q25,e,q4]

theorem q31 (r : ι ↪ α) (τ : q23 ι) (σ : q27 r τ) (x : α) :
    x∉Set.range r ↔ σ.1.1 x∉Set.range r := by
  constructor
  · rintro h ⟨i,hi⟩
    apply h
    refine ⟨τ.1 i,?_⟩
    rw [←σ.2 i,hi,σ.1.2]
  · rintro h ⟨i,rfl⟩
    exact h ⟨τ.1 i,(σ.2 i).symm⟩

def q8 (r : ι ↪ α) (τ : q23 ι) : q23 (q0 r) ≃ q27 r τ := by
  let φ (s : q23 (q0 r)) : q27 r τ := ⟨q28 r τ s,q29 r τ s⟩
  apply Equiv.ofBijective φ
  constructor
  · intro a b h
    apply Subtype.ext
    ext x
    have hh := congrArg (fun e : q27 r τ => e.1.1 x.val) h
    simpa only [φ,q30] using hh
  · intro σ
    let f : q23 (q0 r) := ⟨σ.1.1.subtypeEquiv (q31 r τ σ),
      fun x => Subtype.ext (σ.1.2 x.val)⟩
    refine ⟨f,Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_))⟩
    by_cases h : x∈Set.range r
    · obtain ⟨i,rfl⟩ := h
      exact (q29 r τ f i).trans (σ.2 i).symm
    · exact q30 r τ f ⟨x,h⟩

theorem q32 [Fintype ι] [Fintype α] (r : ι ↪ α) (τ : q23 ι) :
    Nat.card (q27 r τ)=q24 (Fintype.card α-Fintype.card ι) := by
  rw [←Nat.card_congr (q8 r τ),q26,q9]

end
end Conjectures.Involution

/-!  Counting involutions by the partner of a distinguished q35 -/

namespace Conjectures.Involution
open Finset Equiv
noncomputable section
open scoped Classical

def q33 (α : Type*) : q23 α := ⟨Equiv.refl _,fun _ => rfl⟩
def q34 : q23 Bool := ⟨⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩,Bool.not_not⟩

def q35 {α : Type*} (x : α) : Unit ↪ α := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim ..⟩
def q20 {α : Type*} (x y : α) (h : x≠y) : Bool ↪ α :=
  ⟨fun b => if b then y else x,by rintro (_|_) (_|_) <;> simp_all [Ne.symm h]⟩

def q36 {α : Type*} (x y : α) := {σ : q23 α // σ.1 x=y}
instance {α : Type*} [Finite α] (x y : α) : Finite (q36 x y) :=
  inferInstanceAs (Finite {σ : q23 α // σ.1 x=y})

theorem q37 {α : Type*} [Fintype α] (x : α) :
    Nat.card (q36 x x)=q24 (Fintype.card α-1) := by
  have e : q36 x x ≃ q27 (q35 x) (q33 Unit) :=
    Equiv.subtypeEquivRight (fun σ => ⟨fun h _ => h,fun h => h ()⟩)
  rw [Nat.card_congr e,q32,Fintype.card_unit]

theorem q38 {α : Type*} [Fintype α] (x y : α) (h : x≠y) :
    Nat.card (q36 x y)=q24 (Fintype.card α-2) := by
  have e : q36 x y ≃ q27 (q20 x y h) q34 := by
    apply Equiv.subtypeEquivRight
    intro σ
    constructor
    · intro he b
      cases b with
      | false => exact he
      | true => change σ.1 y=x; rw [←he,σ.2]
    · intro he
      exact he false
  rw [Nat.card_congr e,q32,Fintype.card_bool]

theorem q39 (n : ℕ) : q24 (n+2)=q24 (n+1)+(n+1)*q24 n := by
  let x : Fin (n+2) := 0
  have e := Equiv.sigmaFiberEquiv (fun σ : q23 (Fin (n+2)) => σ.1 x)
  have hh : q24 (n+2)=∑ y, Nat.card (q36 x y) := (Nat.card_congr e).symm.trans (by
    rw [Nat.card_sigma]; rfl)
  rw [hh,←add_sum_erase _ _ (mem_univ x),q37,Fintype.card_fin]
  change q24 (n+1)+(∑ y∈univ.erase x, Nat.card (q36 x y))=_
  congr 1
  calc
    _ = ∑ _y∈univ.erase x, q24 n := by
      apply sum_congr rfl
      intro y hy
      rw [q38 x y (Ne.symm (ne_of_mem_erase hy)),Fintype.card_fin,Nat.add_sub_cancel]
    _ = _ := by simp [card_erase_of_mem,card_univ,Fintype.card_fin]

theorem q40 (α : Type*) [Finite α] [Subsingleton α] :
    Nat.card (q23 α)=1 := by
  letI : Nonempty (q23 α) := ⟨q33 α⟩
  haveI : Subsingleton (q23 α) := inferInstance
  exact Nat.card_unique

theorem q41 : q24 0=1 := q40 (Fin 0)
theorem q42 : q24 1=1 := q40 (Fin 1)

theorem q43 (n : ℕ) : 0<q24 n := by
  letI : Nonempty (q23 (Fin n)) := ⟨q33 _⟩
  exact Nat.card_pos

end
end Conjectures.Involution

/-!  Binomial q54 of adjacent transpositions

An involution's adjacent transpositions form a matching in the line
of n positions. A marked path matching using k edges prescribes k
two-cycles and leaves an arbitrary involution on n-2k points.
-/

namespace Conjectures.Involution
open Finset Equiv
open Conjectures.Rook
noncomputable section
open scoped Classical

def q44 {n : ℕ} (σ : q23 (Fin n)) : Finset ℕ := (range n).filter fun i =>
  ∃ x : Fin n, x.val=i ∧ (σ.1 x).val=i+1

theorem q45 {n i : ℕ} {σ : q23 (Fin n)} : i∈q44 σ ↔
    ∃ x : Fin n, x.val=i ∧ (σ.1 x).val=i+1 := by
  simp only [q44,mem_filter,mem_range,and_iff_right_iff_imp]
  rintro ⟨x,rfl,_⟩
  exact x.isLt

theorem q46 {n : ℕ} (σ : q23 (Fin n)) : q44 σ∈Path.q11 n := by
  apply Path.q12.mpr
  constructor
  · intro i hi
    obtain ⟨x,_,h⟩ := q45.mp hi
    have := (σ.1 x).isLt
    omega
  · intro i hi hj
    obtain ⟨x,hx,hx'⟩ := q45.mp hi
    obtain ⟨y,hy,hy'⟩ := q45.mp hj
    have he : σ.1 x=y := Fin.ext (hx'.trans hy.symm)
    rw [←he,σ.2] at hy'
    omega

def q47 {n : ℕ} {s : Finset ℕ} (hs : s∈Path.q11 n) : (↥s × Bool) ↪ Fin n where
  toFun a := ⟨a.1.val+if a.2 then 1 else 0,by have := (Path.q12.mp hs).1 _ a.1.2; split <;> omega⟩
  inj' := by
    rintro ⟨⟨i,hi⟩,a⟩ ⟨⟨j,hj⟩,b⟩ e
    have eq := congrArg Fin.val e
    obtain ⟨_,sp⟩ := Path.q12.mp hs
    cases a <;> cases b <;> simp only [Bool.false_eq_true,if_false,if_true,add_zero] at eq
    · simp [eq]
    · exfalso; exact sp j hj (eq ▸ hi)
    · exfalso; exact sp i hi (eq.symm ▸ hj)
    · simp [Nat.add_right_cancel eq]

def q48 (s : Finset ℕ) : q23 (↥s × Bool) :=
  ⟨(Equiv.refl _).prodCongr q34.1, by rintro ⟨x,b⟩; cases b <;> rfl⟩

theorem q49 {n : ℕ} {s : Finset ℕ} (hs : s∈Path.q11 n) (σ : q23 (Fin n)) :
    s⊆q44 σ ↔ ∀ a, σ.1 (q47 hs a)=q47 hs ((q48 s).1 a) := by
  constructor
  · rintro sub ⟨i,b⟩
    obtain ⟨x,hx,hy⟩ := q45.mp (sub i.2)
    have e : q47 hs (i,false)=x := Fin.ext hx.symm
    have f : σ.1 x=q47 hs (i,true) := Fin.ext hy
    cases b with
    | false => exact (congrArg σ.1 e).trans f
    | true => change σ.1 (q47 hs (i,true))=q47 hs (i,false); rw [←f,σ.2,e]
  · intro h i hi
    let j : ↥s := ⟨i,hi⟩
    refine q45.mpr ⟨q47 hs (j,false),rfl,?_⟩
    have eq := congrArg Fin.val (h (j,false))
    exact eq

theorem q50 {n : ℕ} {s : Finset ℕ} (hs : s∈Path.q11 n) :
    Nat.card {σ : q23 (Fin n) // s⊆q44 σ}=q24 (n-2*s.card) := by
  have e := Equiv.subtypeEquivRight (q49 hs)
  change Nat.card _=_
  rw [Nat.card_congr e]
  change Nat.card (q27 (q47 hs) (q48 s))=_
  rw [q32]
  simp [mul_comm]

def q51 (n k : ℕ) := (Path.q11 n).filter fun s => s.card=k

theorem q52 (n k : ℕ) : (q51 n k).card=(n-k).choose k := by
  have e := Path.q22 n k
  simp only [Path.q15,Path.q21,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
  exact_mod_cast e

theorem q53 {n : ℕ} (σ : q23 (Fin n)) (k : ℕ) :
    (q44 σ).powersetCard k=(q51 n k).filter fun s => s⊆q44 σ := by
  ext s
  simp only [mem_powersetCard,q51,mem_filter]
  constructor
  · rintro ⟨sub,sz⟩
    obtain ⟨bound,sp⟩ := Path.q12.mp (q46 σ)
    exact ⟨⟨Path.q12.mpr ⟨fun i hi => bound i (sub hi),fun i hi hj => sp i (sub hi) (sub hj)⟩,sz⟩,sub⟩
  · exact fun h => ⟨h.2,h.1.2⟩

theorem q54 (n k : ℕ) :
    (∑ σ : q23 (Fin n), (q44 σ).card.choose k)=(n-k).choose k*q24 (n-2*k) := by
  classical
  have h (σ : q23 (Fin n)) : (q44 σ).card.choose k=
      ∑ s∈q51 n k, if s⊆q44 σ then 1 else 0 := by
    rw [←card_powersetCard,q53,←sum_filter]
    simp
  simp_rw [h]
  rw [sum_comm]
  calc
    _ = ∑ _s∈q51 n k, q24 (n-2*k) := by
      apply sum_congr rfl
      intro s hs
      obtain ⟨hp,sz⟩ := mem_filter.mp hs
      have he := q50 hp
      rw [sz] at he
      rw [←he,←sum_filter]
      simp [Fintype.card_subtype]
    _ = _ := by simp [q52]

end
end Conjectures.Involution

/-!  The q58 of successive involution counts

The classical recurrence bounds I(n+1)/I(n) between sqrt(n+1) and
1+sqrt(n). In particular the fixed-q35 term in the two-step
recurrence is of lower order than its transposition term.
-/

namespace Conjectures.Involution
open Filter
open scoped Topology
noncomputable section

def q55 (n : ℕ) : ℝ := q24 n
theorem q56 (n : ℕ) : 0<q55 n := by unfold q55; exact_mod_cast q43 n

theorem q57 (n : ℕ) : q55 (n+2)=q55 (n+1)+((n:ℝ)+1)*q55 n := by
  unfold q55
  exact_mod_cast q39 n

def q58 (n : ℕ) := q55 (n+1)/q55 n
theorem q59 (n : ℕ) : 0<q58 n := div_pos (q56 _) (q56 _)

theorem q60 (n : ℕ) : q58 (n+1)=1+((n:ℝ)+1)/q58 n := by
  unfold q58
  rw [q57]
  field_simp [(q56 n).ne',(q56 (n+1)).ne']

theorem q61 (x : ℝ) (hx : 0≤x) :
    Real.sqrt (x+1)≤1+x/(1+Real.sqrt x) := by
  have hp : 0<1+Real.sqrt x := by positivity
  have he : 1+x/(1+Real.sqrt x)=((1+Real.sqrt x)+x)/(1+Real.sqrt x) := by
    field_simp
  rw [he]
  apply (le_div_iff₀ hp).mpr
  have alg (u : ℝ) : (u^2+1)*(1+u)^2 ≤ (1+u+u^2)^2 := by nlinarith [sq_nonneg u]
  have hsq := alg (Real.sqrt x)
  rw [Real.sq_sqrt hx] at hsq
  have hh : (Real.sqrt (x+1)*(1+Real.sqrt x))^2 ≤ ((1+Real.sqrt x)+x)^2 := by
    rwa [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith [show 0≤1+Real.sqrt x+x by positivity]

theorem q62 (n : ℕ) : Real.sqrt ((n:ℝ)+1)≤q58 n ∧ q58 n≤1+Real.sqrt n := by
  induction n with
  | zero => norm_num [q58,q55,q41,q42]
  | succ n ih =>
    rw [q60,Nat.cast_succ]
    have hs : Real.sqrt (n:ℝ)≤Real.sqrt ((n:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have hp := q59 n
    have hq : 0<Real.sqrt ((n:ℝ)+1) := by positivity
    constructor
    · apply (q61 ((n:ℝ)+1) (by positivity)).trans
      gcongr
      exact ih.2.trans (by linarith)
    · have he : ((n:ℝ)+1)/Real.sqrt ((n:ℝ)+1)=Real.sqrt ((n:ℝ)+1) :=
        (div_eq_iff hq.ne').mpr (by nlinarith [Real.sq_sqrt (show 0≤(n:ℝ)+1 by positivity)])
      rw [←he]
      gcongr
      exact ih.1

theorem q63 (c : ℝ) : Tendsto (fun n : ℕ => (n:ℝ)+c) atTop atTop :=
  tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop

theorem q64 : Tendsto (fun n : ℕ => q58 n/((n:ℝ)+1)) atTop (𝓝 0) := by
  have h := q63 1
  have ha := tendsto_inv_atTop_zero.comp h
  have hb := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h)
  apply squeeze_zero (fun n => div_nonneg (q59 n).le (by positivity))
  · intro n
    calc
      _ ≤ (1+Real.sqrt ((n:ℝ)+1))/((n:ℝ)+1) := by
        gcongr
        exact (q62 n).2.trans (by gcongr; linarith)
      _ = ((n:ℝ)+1)⁻¹+(Real.sqrt ((n:ℝ)+1))⁻¹ := by
        rw [add_div,one_div,Real.sqrt_div_self]
  · simpa using ha.add hb

def q65 (n k : ℕ) : ℝ := ((n:ℝ)+k+1)/((n:ℝ)+2*k+1+q58 (n+2*k))

theorem q66 (n k : ℕ) : q65 n k≤1 := by
  have h := q59 (n+2*k)
  apply (div_le_one (by positivity)).mpr
  linarith

theorem q67 (k : ℕ) : Tendsto (fun n => q65 n k) atTop (𝓝 1) := by
  have ha := q64.comp (tendsto_add_atTop_nat (2*k))
  have hb := (tendsto_const_nhds (x := (k:ℝ))).mul
    (tendsto_inv_atTop_zero.comp (q63 (2*(k:ℝ)+1)))
  have denom : Tendsto (fun n : ℕ => 1+q58 (n+2*k)/((n:ℝ)+2*k+1)) atTop (𝓝 1) := by
    simpa [Function.comp_def,add_assoc] using (tendsto_const_nhds (x := (1:ℝ))).add ha
  have numer : Tendsto (fun n : ℕ => 1-(k:ℝ)/((n:ℝ)+2*k+1)) atTop (𝓝 1) := by
    simpa [Function.comp_def,div_eq_mul_inv,add_assoc] using (tendsto_const_nhds (x := (1:ℝ))).sub hb
  have lim := numer.div denom (by norm_num)
  convert lim using 1
  · funext n
    have hr := q59 (n+2*k)
    have h₁ : (n:ℝ)+2*k+1≠0 := by positivity
    have h₂ : (n:ℝ)+2*k+1+q58 (n+2*k)≠0 := by positivity
    simp only [Pi.div_apply]
    unfold q65
    field_simp
    <;> ring
  · norm_num

end
end Conjectures.Involution

/-!  Bounds and limits for binomial q54 of adjacent transpositions -/

namespace Conjectures.Involution
open Filter
open scoped Topology
noncomputable section

def q68 (n k : ℕ) : ℝ := ((n-k).choose k:ℝ)*q55 (n-2*k)/q55 n

theorem q69 (n : ℕ) : q68 n 0=1 := by simp [q68,(q56 n).ne']

theorem q70 (n : ℕ) : q55 (n+2)=((n:ℝ)+1+q58 n)*q55 n := by
  rw [q57,q58]
  field_simp [(q56 n).ne']
  <;> ring

theorem q71 (n k : ℕ) :
    q68 (n+2*(k+1)) (k+1)=q68 (n+2*k) k*q65 n k/(k+1) := by
  have e := congrArg (fun z : ℕ => (z:ℝ)) (Nat.add_one_mul_choose_eq (n+k) k)
  push_cast at e
  unfold q68 q65
  rw [show n+2*(k+1)-(k+1)=n+k+1 by omega,show n+2*k-k=n+k by omega,
    Nat.add_sub_cancel,Nat.add_sub_cancel,show n+2*(k+1)=n+2*k+2 by omega,q70]
  push_cast
  have a := q56 (n+2*k)
  have b := q59 (n+2*k)
  have hp : (n:ℝ)+2*k+1+q58 (n+2*k)≠0 := by positivity
  field_simp
  linear_combination q55 n*e*(-1)

theorem q72 (n k : ℕ) : 0≤q68 n k := by
  have := q56 (n-2*k)
  have := q56 n
  unfold q68
  positivity

theorem q73 {n k : ℕ} (h : n<2*k) : q68 n k=0 := by
  have hk : n-k<k := by omega
  simp [q68,Nat.choose_eq_zero_of_lt hk]

theorem q74 (n k : ℕ) : q68 (n+2*k) k≤1/(k.factorial:ℝ) := by
  induction k with
  | zero => simp [q69]
  | succ k ih =>
    rw [q71,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have h : q68 (n+2*k) k*q65 n k≤q68 (n+2*k) k :=
      mul_le_of_le_one_right (q72 ..) (q66 ..)
    have hk : 0<(k:ℝ)+1 := by positivity
    apply (div_le_iff₀ hk).mpr
    calc
      _ ≤ 1/(k.factorial:ℝ) := h.trans ih
      _ = _ := by field_simp

theorem q75 (n k : ℕ) : q68 n k≤1/(k.factorial:ℝ) := by
  by_cases h : 2*k≤n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
    exact q74 m k
  · rw [q73 (by omega)]
    positivity

theorem q76 (k : ℕ) :
    Tendsto (fun n => q68 (n+2*k) k) atTop (𝓝 (1/(k.factorial:ℝ))) := by
  induction k with
  | zero => simp [q69,tendsto_const_nhds]
  | succ k ih =>
    simp only [q71]
    have h := (ih.mul (q67 k)).div_const ((k:ℝ)+1)
    simpa [Nat.factorial_succ,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using h

theorem q77 (k : ℕ) : Tendsto (fun n => q68 n k) atTop (𝓝 (1/(k.factorial:ℝ))) :=
  (tendsto_add_atTop_iff_nat (2*k)).mp (q76 k)

end
end Conjectures.Involution

/-!  Recovering q35 probabilities from binomial q54

Binomial inversion is finite at every n. Its alternating sum can
also be written as an infinite sum, since no involution on n points
has more than floor(n/2) adjacent transpositions.
-/

namespace Conjectures.Involution
open Finset
noncomputable section
open scoped Classical

def q78 (n r : ℕ) := ((univ : Finset (q23 (Fin n))).filter fun σ => (q44 σ).card=r).card
def q79 (n r : ℕ) : ℝ := q78 n r/q55 n

theorem q80 (n a : ℕ) (h : a≤n) :
    (∑ j∈range (n+1), (-1:ℝ)^j*(a.choose j:ℝ))=if a=0 then 1 else 0 := by
  have e : (∑ j∈range (a+1), (-1:ℝ)^j*(a.choose j:ℝ))=if a=0 then 1 else 0 := by
    split <;> rename_i hx
    · subst a; simp
    · exact_mod_cast Int.alternating_sum_range_choose_of_ne hx
  rw [←e]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro i _ hi
  rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hi; omega)]
  simp

theorem q81 (n a r : ℕ) (ha : a≤n) :
    (∑ j∈range (n+1), (-1:ℝ)^j*((r+j).choose r:ℝ)*(a.choose (r+j):ℝ))=
      if a=r then 1 else 0 := by
  have term (j : ℕ) : (-1:ℝ)^j*((r+j).choose r:ℝ)*(a.choose (r+j):ℝ)=
      (a.choose r:ℝ)*((-1:ℝ)^j*((a-r).choose j:ℝ)) := by
    have e := Nat.choose_mul (n:=a) (k:=r+j) (s:=r) (by omega)
    rw [Nat.add_sub_cancel_left] at e
    have q := congrArg (fun z : ℕ => (z:ℝ)) e
    push_cast at q
    linear_combination (-1:ℝ)^j*q
  simp only [term,←mul_sum,q80 n (a-r) (by omega)]
  by_cases h : a=r
  · simp [h]
  · by_cases le : a<r
    · simp [Nat.choose_eq_zero_of_lt le,h]
    · simp [show a-r≠0 by omega,h]

theorem q82 {n : ℕ} (σ : q23 (Fin n)) : (q44 σ).card≤n := by
  calc
    _ ≤ (range n).card := card_le_card (fun i hi => by
      obtain ⟨x,e,_⟩ := q45.mp hi
      exact mem_range.mpr (e ▸ x.isLt))
    _ = _ := card_range n

theorem q83 (n r : ℕ) : q79 n r=∑ j∈range (n+1),
    (-1:ℝ)^j*((r+j).choose r:ℝ)*q68 n (r+j) := by
  have f : (q78 n r:ℝ)=∑ σ : q23 (Fin n), if (q44 σ).card=r then 1 else 0 := by
    rw [←sum_filter]
    simp [q78]
  have m (k : ℕ) : ∑ σ : q23 (Fin n), ((q44 σ).card.choose k:ℝ)=
      ((n-k).choose k:ℝ)*q55 (n-2*k) := by unfold q55; exact_mod_cast q54 n k
  rw [q79,f]
  simp_rw [←q81 n _ r (q82 _)]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro j _
  rw [←mul_sum,m]
  unfold q68
  ring

theorem q84 (n r : ℕ) : q79 n r=∑' j : ℕ,
    (-1:ℝ)^j*((r+j).choose r:ℝ)*q68 n (r+j) := by
  rw [q83,tsum_eq_sum (s:=range (n+1))]
  intro j hj
  rw [q73 (by simp only [mem_range] at hj; omega),mul_zero]

end
end Conjectures.Involution

/-!  OEIS A217876 — a Poisson law for neighboring transpositions

For a uniform involution the q24 of cycles (i,i+1) converges
in distribution to Poisson(1). The exact q35 probabilities come
from binomial inversion. The factorial bound on all q54 gives
a uniform summable majorant, so each individual q79 has
the claimed limit.
-/

namespace Conjectures.Involution
open Filter Finset
open scoped Topology
noncomputable section

theorem q85 (r j : ℕ) :
    ((r+j).choose r:ℝ)*(1/((r+j).factorial:ℝ))=(1/(r.factorial:ℝ))*(1/(j.factorial:ℝ)) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show r≤r+j by omega)
  rw [Nat.add_sub_cancel_left] at h
  have eq := congrArg (fun n : ℕ => (n:ℝ)) h
  push_cast at eq
  field_simp
  linear_combination eq

def q86 (r n j : ℕ) : ℝ := (-1:ℝ)^j*((r+j).choose r:ℝ)*q68 n (r+j)

theorem q87 (r j : ℕ) : Tendsto (fun n => q86 r n j) atTop
    (𝓝 ((1/(r.factorial:ℝ))*((-1:ℝ)^j/(j.factorial:ℝ)))) := by
  have e : (-1:ℝ)^j*((r+j).choose r:ℝ)*(1/((r+j).factorial:ℝ))=
      (1/(r.factorial:ℝ))*((-1:ℝ)^j/(j.factorial:ℝ)) := by
    rw [mul_assoc,q85]
    ring
  rw [←e]
  exact (q77 (r+j)).const_mul _

theorem q88 (r n j : ℕ) : ‖q86 r n j‖≤(1/(r.factorial:ℝ))*(1/(j.factorial:ℝ)) := by
  rw [q86,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (q72 ..),←q85]
  gcongr
  exact q75 ..

theorem q89 (r : ℕ) : Tendsto (fun n => q79 n r) atTop
    (𝓝 (Real.exp (-1)/(r.factorial:ℝ))) := by
  have hs : Summable (fun j : ℕ => (1/(r.factorial:ℝ))*(1/(j.factorial:ℝ))) := by
    simpa only [one_pow] using (Real.summable_pow_div_factorial 1).mul_left (1/(r.factorial:ℝ))
  have h := tendsto_tsum_of_dominated_convergence hs (q87 r)
    (Filter.Eventually.of_forall fun n j => q88 r n j)
  have e : (∑' j : ℕ, (-1:ℝ)^j/(j.factorial:ℝ))=Real.exp (-1) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_left,e] at h
  have he : (fun n => q79 n r)=(fun n => ∑' j, q86 r n j) := funext fun n => q84 n r
  rw [he,div_eq_inv_mul]
  simpa only [one_div] using h

end
end Conjectures.Involution

open Conjectures.Involution in
theorem OMA.solution : type_of% @OMA.S_oeis_a217876.main := by
  intro r
  exact q89 r
