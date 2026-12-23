import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Partition the four-subdivision obstruction by the numbers of distinct
original rows and columns incident with the four marked edges. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-- Four distinct rows and four distinct columns. -/
def H1 : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (s : K → K → Prop) [DecidableRel s],
    let b := fun i j : Fin 7 => (j.val + 7 - i.val) % 7 ∈ ({0, 1, 3} : Finset ℕ)
    let N := fun (s : K → K → Prop) [DecidableRel s] (X : Finset K) =>
      univ.filter fun j => ∃ i ∈ X, s i j
    (∀ i, (univ.filter (s i)).card ≤ 3) →
    (∀ j, (univ.filter fun i => s i j).card ≤ 3) →
    (∀ X, X.Nonempty → N s X ≠ univ → X.card + 2 ≤ (N s X).card) →
    (∀ X, X.Nonempty → N (fun i j => s j i) X ≠ univ → X.card + 2 ≤ (N (fun i j => s j i) X).card) →
    (∃ (w : K → K → ℤˣ) (e : ℤˣ), ∀ f : Equiv.Perm K, (∀ j, s (f j) j) →
      Equiv.Perm.sign f * ∏ j, w (f j) j = e) →
    ∀ (T : Type) (r c : Fin 7 ⊕ T ≃ K) (p : Fin 7 → Fin 7 → List T),
      (∀ i j, (p i j).Nodup) ∧
      (∀ i j k l, (i, j) ≠ (k, l) → (p i j).Disjoint (p k l)) ∧
      (∀ t, s (r (.inr t)) (c (.inr t))) ∧
      (∀ i j, b i j → (p i j).foldr
        (fun t rest x => s x (c (.inr t)) ∧ rest (r (.inr t)))
        (fun x => s x (c (.inl j))) (r (.inl i))) →
      let used := univ.filter fun e : Fin 7 × Fin 7 => b e.1 e.2 ∧ (p e.1 e.2).isEmpty = false
      used.card = 4 →
      ((used.image Prod.fst).card = 4 ∧ (used.image Prod.snd).card = 4) → False

/-- Exactly one pair of incidences shares a row or column. -/
def H2 : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (s : K → K → Prop) [DecidableRel s],
    let b := fun i j : Fin 7 => (j.val + 7 - i.val) % 7 ∈ ({0, 1, 3} : Finset ℕ)
    let N := fun (s : K → K → Prop) [DecidableRel s] (X : Finset K) =>
      univ.filter fun j => ∃ i ∈ X, s i j
    (∀ i, (univ.filter (s i)).card ≤ 3) →
    (∀ j, (univ.filter fun i => s i j).card ≤ 3) →
    (∀ X, X.Nonempty → N s X ≠ univ → X.card + 2 ≤ (N s X).card) →
    (∀ X, X.Nonempty → N (fun i j => s j i) X ≠ univ → X.card + 2 ≤ (N (fun i j => s j i) X).card) →
    (∃ (w : K → K → ℤˣ) (e : ℤˣ), ∀ f : Equiv.Perm K, (∀ j, s (f j) j) →
      Equiv.Perm.sign f * ∏ j, w (f j) j = e) →
    ∀ (T : Type) (r c : Fin 7 ⊕ T ≃ K) (p : Fin 7 → Fin 7 → List T),
      (∀ i j, (p i j).Nodup) ∧
      (∀ i j k l, (i, j) ≠ (k, l) → (p i j).Disjoint (p k l)) ∧
      (∀ t, s (r (.inr t)) (c (.inr t))) ∧
      (∀ i j, b i j → (p i j).foldr
        (fun t rest x => s x (c (.inr t)) ∧ rest (r (.inr t)))
        (fun x => s x (c (.inl j))) (r (.inl i))) →
      let used := univ.filter fun e : Fin 7 × Fin 7 => b e.1 e.2 ∧ (p e.1 e.2).isEmpty = false
      used.card = 4 →
      (((used.image Prod.fst).card = 3 ∧ (used.image Prod.snd).card = 4) ∨
        ((used.image Prod.fst).card = 4 ∧ (used.image Prod.snd).card = 3)) → False

/-- Three distinct rows and three distinct columns. -/
def H3 : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (s : K → K → Prop) [DecidableRel s],
    let b := fun i j : Fin 7 => (j.val + 7 - i.val) % 7 ∈ ({0, 1, 3} : Finset ℕ)
    let N := fun (s : K → K → Prop) [DecidableRel s] (X : Finset K) =>
      univ.filter fun j => ∃ i ∈ X, s i j
    (∀ i, (univ.filter (s i)).card ≤ 3) →
    (∀ j, (univ.filter fun i => s i j).card ≤ 3) →
    (∀ X, X.Nonempty → N s X ≠ univ → X.card + 2 ≤ (N s X).card) →
    (∀ X, X.Nonempty → N (fun i j => s j i) X ≠ univ → X.card + 2 ≤ (N (fun i j => s j i) X).card) →
    (∃ (w : K → K → ℤˣ) (e : ℤˣ), ∀ f : Equiv.Perm K, (∀ j, s (f j) j) →
      Equiv.Perm.sign f * ∏ j, w (f j) j = e) →
    ∀ (T : Type) (r c : Fin 7 ⊕ T ≃ K) (p : Fin 7 → Fin 7 → List T),
      (∀ i j, (p i j).Nodup) ∧
      (∀ i j k l, (i, j) ≠ (k, l) → (p i j).Disjoint (p k l)) ∧
      (∀ t, s (r (.inr t)) (c (.inr t))) ∧
      (∀ i j, b i j → (p i j).foldr
        (fun t rest x => s x (c (.inr t)) ∧ rest (r (.inr t)))
        (fun x => s x (c (.inl j))) (r (.inl i))) →
      let used := univ.filter fun e : Fin 7 × Fin 7 => b e.1 e.2 ∧ (p e.1 e.2).isEmpty = false
      used.card = 4 →
      ((used.image Prod.fst).card = 3 ∧ (used.image Prod.snd).card = 3) → False

/-- At most two rows or at most two columns. -/
def H4 : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (s : K → K → Prop) [DecidableRel s],
    let b := fun i j : Fin 7 => (j.val + 7 - i.val) % 7 ∈ ({0, 1, 3} : Finset ℕ)
    let N := fun (s : K → K → Prop) [DecidableRel s] (X : Finset K) =>
      univ.filter fun j => ∃ i ∈ X, s i j
    (∀ i, (univ.filter (s i)).card ≤ 3) →
    (∀ j, (univ.filter fun i => s i j).card ≤ 3) →
    (∀ X, X.Nonempty → N s X ≠ univ → X.card + 2 ≤ (N s X).card) →
    (∀ X, X.Nonempty → N (fun i j => s j i) X ≠ univ → X.card + 2 ≤ (N (fun i j => s j i) X).card) →
    (∃ (w : K → K → ℤˣ) (e : ℤˣ), ∀ f : Equiv.Perm K, (∀ j, s (f j) j) →
      Equiv.Perm.sign f * ∏ j, w (f j) j = e) →
    ∀ (T : Type) (r c : Fin 7 ⊕ T ≃ K) (p : Fin 7 → Fin 7 → List T),
      (∀ i j, (p i j).Nodup) ∧
      (∀ i j k l, (i, j) ≠ (k, l) → (p i j).Disjoint (p k l)) ∧
      (∀ t, s (r (.inr t)) (c (.inr t))) ∧
      (∀ i j, b i j → (p i j).foldr
        (fun t rest x => s x (c (.inr t)) ∧ rest (r (.inr t)))
        (fun x => s x (c (.inl j))) (r (.inl i))) →
      let used := univ.filter fun e : Fin 7 × Fin 7 => b e.1 e.2 ∧ (p e.1 e.2).isEmpty = false
      used.card = 4 →
      ((used.image Prod.fst).card ≤ 2 ∨ (used.image Prod.snd).card ≤ 2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro allDisjoint oneShared threeByThree atMostTwo K _ _ s _ incidence neighbors rowBound colBound slack
    revSlack signed T r c p paths count
  let used := univ.filter fun e : Fin 7 × Fin 7 => incidence e.1 e.2 ∧ (p e.1 e.2).isEmpty = false
  have rows : (used.image Prod.fst).card ≤ 4 := card_image_le.trans count.le
  have cols : (used.image Prod.snd).card ≤ 4 := card_image_le.trans count.le
  by_cases few : (used.image Prod.fst).card ≤ 2 ∨ (used.image Prod.snd).card ≤ 2
  · exact atMostTwo K s rowBound colBound slack revSlack signed T r c p paths count few
  by_cases fourRows : (used.image Prod.fst).card = 4
  · by_cases fourCols : (used.image Prod.snd).card = 4
    · exact allDisjoint K s rowBound colBound slack revSlack signed T r c p paths count ⟨fourRows, fourCols⟩
    · have colThree : (used.image Prod.snd).card = 3 := by omega
      exact oneShared K s rowBound colBound slack revSlack signed T r c p paths count (Or.inr ⟨fourRows, colThree⟩)
  by_cases fourCols : (used.image Prod.snd).card = 4
  · have rowThree : (used.image Prod.fst).card = 3 := by omega
    exact oneShared K s rowBound colBound slack revSlack signed T r c p paths count (Or.inl ⟨rowThree, fourCols⟩)
  · have rowThree : (used.image Prod.fst).card = 3 := by omega
    have colThree : (used.image Prod.snd).card = 3 := by omega
    exact threeByThree K s rowBound colBound slack revSlack signed T r c p paths count ⟨rowThree, colThree⟩

end OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
