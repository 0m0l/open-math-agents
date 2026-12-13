/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit 80dd2d3634ef44b8ded24ca84df44392849e4603).
Proof from @MattGaiser (PR #192061, commit 564b222071139819c07e406979c00237cdfc6093).
Source: https://github.com/MattGaiser/open-math-agents/blob/564b222071139819c07e406979c00237cdfc6093/proofs/arxiv-2512.24343.lean
Changes: added source attribution, normalized line endings, and addressed Lean style warnings.
-/

import OMAStatements.S_arxiv_2512_24343
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-
A direct diagonal-fiber proof of the even-dimensional charge-function conjecture.
The local coordinate-flip principle also appears in Zhuo--Chen--Zhang,
arXiv2608.23667. The global argument below uses the last occupied diagonal lift.
Original conjecture: Feng--Chen--Zhang, arXiv2512.24343.
-/

namespace U4Charge

open Finset

variable {α : Type*} [DecidableEq α]

def flip (i : α) (S : Finset α) : Finset α :=
  if i ∈ S then S.erase i else insert i S

lemma flip_flip (i : α) (S : Finset α) : flip i (flip i S) = S := by
  by_cases h : i ∈ S <;> simp [flip, h]

lemma flip_injective (i : α) : Function.Injective (flip i) := by
  intro S T h
  have hh := congrArg (flip i) h
  simpa only [flip_flip] using hh

lemma flip_subset {i : α} {S A : Finset α} (hi : i ∈ A) (hS : S ⊆ A) :
    flip i S ⊆ A := by
  by_cases h : i ∈ S
  · simpa [flip, h] using (Finset.erase_subset i S).trans hS
  · simpa [flip, h] using Finset.insert_subset hi hS

lemma flip_parity (i : α) (S : Finset α) :
    Odd (flip i S).card ↔ Even S.card := by
  by_cases h : i ∈ S
  · have hc : S.card = (S.erase i).card + 1 := by
      have hp := Finset.card_pos.mpr ⟨i, h⟩
      rw [Finset.card_erase_of_mem h]
      omega
    simp only [flip, if_pos h]
    rw [hc]
    simp [Nat.even_iff, Nat.odd_iff]
    omega
  · simp [flip, h, Finset.card_insert_of_notMem h, Nat.even_iff, Nat.odd_iff]
    omega

lemma flip_even (i : α) (S : Finset α) :
    Even (flip i S).card ↔ Odd S.card := by
  simpa only [flip_flip] using (flip_parity i (flip i S)).symm

lemma flip_empty (i : α) : flip i ∅ = {i} := by simp [flip]

lemma flip_singleton (i : α) : flip i {i} = ∅ := by simp [flip]

lemma flip_eq_empty (i : α) (S : Finset α) : flip i S = ∅ ↔ S = {i} := by
  constructor
  · intro h
    apply flip_injective i
    simpa only [flip_singleton] using h
  · rintro rfl
    exact flip_singleton i

lemma card_le_flip {i : α} {X Y : Finset (Finset α)}
    (h : ∀ S ∈ X, flip i S ∈ Y) : X.card ≤ Y.card := by
  apply Finset.card_le_card_of_injOn (flip i)
  · exact h
  · intro S hS T hT heq
    exact flip_injective i heq

lemma odd_even_card (A : Finset α) (i : α) (hi : i ∈ A) :
    (A.powerset.filter fun S => Odd S.card).card =
      (A.powerset.filter fun S => Even S.card).card := by
  apply Nat.le_antisymm
  · apply card_le_flip (i := i)
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact ⟨flip_subset hi hS.1, (flip_even i S).mpr hS.2⟩
  · apply card_le_flip (i := i)
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact ⟨flip_subset hi hS.1, (flip_parity i S).mpr hS.2⟩

lemma odd_even_nonempty (A : Finset α) (hA : A.Nonempty) :
    ((A.powerset.filter fun S => Odd S.card).card : ℤ) -
      ((A.powerset.filter fun S => S.Nonempty ∧ Even S.card).card : ℤ) = 1 := by
  obtain ⟨i, hi⟩ := hA
  have heq := odd_even_card A i hi
  have hs : (A.powerset.filter fun S => Even S.card) =
      insert ∅ (A.powerset.filter fun S => S.Nonempty ∧ Even S.card) := by
    ext S
    by_cases h : S = ∅
    · subst S
      simp
    · have hp : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
      simp [h, hp]
  rw [hs, Finset.card_insert_of_notMem (by simp)] at heq
  omega

end U4Charge

namespace U4Charge

open Finset

noncomputable section

variable {α β : Type*} [DecidableEq α]

def cnt (X : Finset β) (p : β → Prop) : ℤ := by
  classical
  exact ((X.filter p).card : ℤ)

lemma cnt_eq_card (X : Finset β) (p : β → Prop) [DecidablePred p] :
    cnt X p = ((X.filter p).card : ℤ) := by
  classical
  unfold cnt
  congr

lemma cnt_congr (X : Finset β) (p q : β → Prop)
    (h : ∀ x ∈ X, p x ↔ q x) : cnt X p = cnt X q := by
  classical
  unfold cnt
  exact congrArg (fun Y : Finset β => (Y.card : ℤ)) (Finset.filter_congr h)

lemma cnt_le (X : Finset β) (p q : β → Prop)
    (h : ∀ x ∈ X, p x → q x) : cnt X p ≤ cnt X q := by
  classical
  unfold cnt
  have hh : X.filter p ⊆ X.filter q := by
    intro x hx
    have hx0 := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx0.1, h x hx0.1 hx0.2⟩
  have hc := Finset.card_le_card hh
  omega

lemma cnt_eq_zero (X : Finset β) (p : β → Prop)
    (h : ∀ x ∈ X, ¬ p x) : cnt X p = 0 := by
  classical
  rw [cnt_eq_card]
  have he : X.filter p = ∅ := Finset.filter_eq_empty_iff.mpr (fun x hx => h x hx)
  rw [he]
  simp

lemma cnt_nonneg (X : Finset β) (p : β → Prop) : 0 ≤ cnt X p := by
  classical
  unfold cnt
  exact Int.natCast_nonneg _

omit [DecidableEq α] in
lemma odd_nonempty {S : Finset α} (h : Odd S.card) : S.Nonempty := by
  apply Finset.card_pos.mp
  have hh := Nat.odd_iff.mp h
  omega

def lowStar (F : Finset α → Prop) (S : Finset α) : Prop :=
  if S.card = 1 then F S else ∀ i ∈ S, F (S.erase i)

def firstStat (n : ℕ) (A : Finset α) (F : Finset α → Prop) : ℤ :=
  cnt A.powerset (fun S => Odd S.card ∧ lowStar F S) -
    cnt A.powerset (fun S => S.Nonempty ∧ Even S.card ∧ F S) +
    cnt A.powerset (fun S => S.card + 1 = n ∧ ∀ i ∈ S, F (S.erase i)) -
    cnt A.powerset (fun S => S.card + 1 = n ∧ F S)

lemma lowStar_mem {A S : Finset α} {F : Finset α → Prop}
    (up : ∀ {T U : Finset α}, T ⊆ U → U ⊆ A → F T → F U)
    (hS : S ⊆ A) (ho : Odd S.card) (h : lowStar F S) : F S := by
  by_cases hc : S.card = 1
  · simpa [lowStar, hc] using h
  · have hall : ∀ i ∈ S, F (S.erase i) := by simpa [lowStar, hc] using h
    obtain ⟨i, hi⟩ := odd_nonempty ho
    exact up (Finset.erase_subset i S) hS (hall i hi)

lemma lowStar_flip {A S : Finset α} {F : Finset α → Prop} {i : α}
    (up : ∀ {T U : Finset α}, T ⊆ U → U ⊆ A → F T → F U)
    (hi : i ∈ A) (hS : S ⊆ A) (ho : Odd S.card) (h : lowStar F S)
    (hne : flip i S ≠ ∅) : F (flip i S) := by
  by_cases hm : i ∈ S
  · have hc : S.card ≠ 1 := by
      intro hc
      have hs : S = {i} := by
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
        rw [hj] at hm ⊢
        simp [Finset.mem_singleton.mp hm]
      exact hne (by simp [hs, flip])
    have hall : ∀ j ∈ S, F (S.erase j) := by simpa [lowStar, hc] using h
    simpa [flip, hm] using hall i hm
  · have hf := lowStar_mem up hS ho h
    apply up (U := flip i S) ?_ (flip_subset hi hS) hf
    simp [flip, hm]

lemma first_base_le {A : Finset α} {F : Finset α → Prop}
    (hA : A.Nonempty)
    (up : ∀ {T U : Finset α}, T ⊆ U → U ⊆ A → F T → F U) :
    cnt A.powerset (fun S => Odd S.card ∧ lowStar F S) -
      cnt A.powerset (fun S => S.Nonempty ∧ Even S.card ∧ F S) ≤ 1 := by
  classical
  obtain ⟨i, hi⟩ := hA
  let X := A.powerset.filter fun S => Odd S.card ∧ lowStar F S
  let Y := A.powerset.filter fun S => S.Nonempty ∧ Even S.card ∧ F S
  have hcard : X.card ≤ (insert ∅ Y).card := by
    apply card_le_flip (i := i)
    intro S hS
    have hs : S ⊆ A ∧ Odd S.card ∧ lowStar F S := by
      simpa [X, Finset.mem_powerset] using hS
    by_cases hz : flip i S = ∅
    · simp [hz]
    · apply Finset.mem_insert_of_mem
      simp only [Y, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨flip_subset hi hs.1, Finset.nonempty_iff_ne_empty.mpr hz,
        (flip_even i S).mpr hs.2.1, lowStar_flip up hi hs.1 hs.2.1 hs.2.2 hz⟩
  have he : (insert ∅ Y).card = Y.card + 1 :=
    Finset.card_insert_of_notMem (by simp [Y])
  rw [cnt_eq_card, cnt_eq_card]
  change (X.card : ℤ) - (Y.card : ℤ) ≤ 1
  omega

lemma first_base_le_zero {A : Finset α} {F : Finset α → Prop} {i : α}
    (hi : i ∈ A) (hFi : ¬ F {i})
    (up : ∀ {T U : Finset α}, T ⊆ U → U ⊆ A → F T → F U) :
    cnt A.powerset (fun S => Odd S.card ∧ lowStar F S) -
      cnt A.powerset (fun S => S.Nonempty ∧ Even S.card ∧ F S) ≤ 0 := by
  classical
  let X := A.powerset.filter fun S => Odd S.card ∧ lowStar F S
  let Y := A.powerset.filter fun S => S.Nonempty ∧ Even S.card ∧ F S
  have hcard : X.card ≤ Y.card := by
    apply card_le_flip (i := i)
    intro S hS
    have hs : S ⊆ A ∧ Odd S.card ∧ lowStar F S := by
      simpa [X, Finset.mem_powerset] using hS
    have hz : flip i S ≠ ∅ := by
      intro hz
      have he := (flip_eq_empty i S).mp hz
      subst S
      exact hFi (by simpa [lowStar] using hs.2.2)
    simp only [Y, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨flip_subset hi hs.1, Finset.nonempty_iff_ne_empty.mpr hz,
      (flip_even i S).mpr hs.2.1, lowStar_flip up hi hs.1 hs.2.1 hs.2.2 hz⟩
  rw [cnt_eq_card, cnt_eq_card]
  change (X.card : ℤ) - (Y.card : ℤ) ≤ 0
  omega

lemma first_correction_le {n : ℕ} {A : Finset α} {F : Finset α → Prop}
    (hn : 4 ≤ n)
    (up : ∀ {T U : Finset α}, T ⊆ U → U ⊆ A → F T → F U) :
    cnt A.powerset (fun S => S.card + 1 = n ∧ ∀ i ∈ S, F (S.erase i)) ≤
      cnt A.powerset (fun S => S.card + 1 = n ∧ F S) := by
  apply cnt_le
  intro S hS h
  have hs : S ⊆ A := Finset.mem_powerset.mp hS
  have hp : 0 < S.card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hp
  exact ⟨h.1, up (Finset.erase_subset i S) hs (h.2 i hi)⟩

lemma firstStat_le {n : ℕ} {A : Finset α} {F : Finset α → Prop}
    (hn : 4 ≤ n) (hA : A.Nonempty)
    (up : ∀ {T U : Finset α}, T ⊆ U → U ⊆ A → F T → F U) :
    firstStat n A F ≤ 1 := by
  have h1 := first_base_le hA up
  have h2 := first_correction_le hn up
  unfold firstStat
  omega

end
end U4Charge

namespace U4Charge

open Finset

noncomputable section

variable {α : Type*} [DecidableEq α]

lemma firstStat_all {n : ℕ} {A : Finset α} {F : Finset α → Prop}
    (hn : 4 ≤ n) (hA : A.Nonempty)
    (up : ∀ {T U : Finset α}, T ⊆ U → U ⊆ A → F T → F U)
    (hall : ∀ i ∈ A, F {i}) : firstStat n A F = 1 := by
  have hF : ∀ S ⊆ A, S.Nonempty → F S := by
    intro S hS hne
    obtain ⟨i, hi⟩ := hne
    exact up (Finset.singleton_subset_iff.mpr hi) hS (hall i (hS hi))
  have hP : cnt A.powerset (fun S => Odd S.card ∧ lowStar F S) =
      cnt A.powerset (fun S => Odd S.card) := by
    apply cnt_congr
    intro S hS
    have hs := Finset.mem_powerset.mp hS
    constructor
    · exact And.left
    · intro ho
      refine ⟨ho, ?_⟩
      by_cases hc : S.card = 1
      · simpa [lowStar, hc] using hF S hs (odd_nonempty ho)
      · simp only [lowStar, if_neg hc]
        intro i hi
        apply hF (S.erase i) ((Finset.erase_subset i S).trans hs)
        apply Finset.card_pos.mp
        have hp := Finset.card_pos.mpr (odd_nonempty ho)
        rw [Finset.card_erase_of_mem hi]
        omega
  have hN : cnt A.powerset (fun S => S.Nonempty ∧ Even S.card ∧ F S) =
      cnt A.powerset (fun S => S.Nonempty ∧ Even S.card) := by
    apply cnt_congr
    intro S hS
    exact ⟨fun h => ⟨h.1, h.2.1⟩,
      fun h => ⟨h.1, h.2, hF S (Finset.mem_powerset.mp hS) h.1⟩⟩
  have hC : cnt A.powerset (fun S => S.card + 1 = n ∧ F S) =
      cnt A.powerset (fun S => S.card + 1 = n) := by
    apply cnt_congr
    intro S hS
    refine ⟨And.left, fun hc => ⟨hc, ?_⟩⟩
    apply hF S (Finset.mem_powerset.mp hS)
    apply Finset.card_pos.mp
    omega
  have hU : cnt A.powerset (fun S => S.card + 1 = n ∧ ∀ i ∈ S, F (S.erase i)) =
      cnt A.powerset (fun S => S.card + 1 = n) := by
    apply cnt_congr
    intro S hS
    refine ⟨And.left, fun hc => ⟨hc, ?_⟩⟩
    intro i hi
    apply hF (S.erase i) ((Finset.erase_subset i S).trans (Finset.mem_powerset.mp hS))
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hi]
    omega
  unfold firstStat
  rw [hP, hN, hC, hU]
  have he := odd_even_nonempty A hA
  simp only [cnt_eq_card]
  omega

lemma firstStat_eq_one {n : ℕ} {A : Finset α} {F : Finset α → Prop}
    (hn : 4 ≤ n) (hA : A.Nonempty)
    (up : ∀ {T U : Finset α}, T ⊆ U → U ⊆ A → F T → F U) :
    firstStat n A F = 1 ↔ ∀ i ∈ A, F {i} := by
  classical
  constructor
  · intro he
    by_contra hh
    push Not at hh
    obtain ⟨i, hi, hFi⟩ := hh
    have h1 := first_base_le_zero hi hFi up
    have h2 := first_correction_le hn up
    unfold firstStat at he
    omega
  · exact firstStat_all hn hA up

lemma firstStat_empty {n : ℕ} {F : Finset α → Prop} (hn : 4 ≤ n) :
    firstStat n ∅ F = 0 := by
  have h1 : (1 : ℕ) ≠ n := by omega
  simp [firstStat, cnt, Finset.filter_singleton, h1]

end
end U4Charge

namespace U4Charge

open Finset

noncomputable section

variable {n : ℕ}

def upperStar (C : Finset (Fin n) → Prop) (S : Finset (Fin n)) : Prop :=
  ∀ i ∉ S, C (insert i S)

def nextPos (C : Finset (Fin n) → Prop) (S : Finset (Fin n)) : Prop :=
  if S.card + 1 = n then C S else upperStar C S

def nextStat (C : Finset (Fin n) → Prop) : ℤ := by
  classical
  exact cnt (univ : Finset (Fin n)).powerset (fun S => Odd S.card ∧ nextPos C S) -
    cnt (univ : Finset (Fin n)).powerset
      (fun S => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ C S) +
    cnt (univ : Finset (Fin n)).powerset (fun S => S.card = 1 ∧ upperStar C S) -
    cnt (univ : Finset (Fin n)).powerset (fun S => S.card = 1 ∧ C S) -
    (if ∀ i : Fin n, C {i} then 2 else 0)

lemma exists_not_mem {S : Finset (Fin n)} (h : S.card < n) : ∃ i, i ∉ S := by
  classical
  by_contra hn
  push Not at hn
  have hh : (univ : Finset (Fin n)) ⊆ S := by
    intro i hi
    exact hn i
  have hc := Finset.card_le_card hh
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

lemma card_lt_of_ne_univ {S : Finset (Fin n)} (h : S ≠ univ) : S.card < n := by
  have hc : S.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ S)
  by_contra hh
  apply h
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
  simpa using (show n ≤ S.card by omega)

lemma odd_proper {S : Finset (Fin n)} (hn : Even n) (h : Odd S.card) : S.card < n := by
  have hc : S.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ S)
  have he := Nat.even_iff.mp hn
  have ho := Nat.odd_iff.mp h
  omega

lemma coatom_eq_erase {S : Finset (Fin n)} (hc : S.card + 1 = n) {i : Fin n}
    (hi : i ∉ S) : S = (univ : Finset (Fin n)).erase i := by
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    have hji : j ≠ i := by rintro rfl; exact hi hj
    simp [hji]
  · have he := Finset.card_erase_of_mem (Finset.mem_univ i)
    simp only [Finset.card_univ, Fintype.card_fin] at he
    omega

lemma erase_univ_coatom (hn : 0 < n) (i : Fin n) :
    ((univ : Finset (Fin n)).erase i).card + 1 = n := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

lemma flip_univ (i : Fin n) : flip i univ = (univ : Finset (Fin n)).erase i := by
  simp [flip]

lemma flip_erase_univ (i : Fin n) : flip i ((univ : Finset (Fin n)).erase i) = univ := by
  simpa only [flip_univ] using flip_flip i (univ : Finset (Fin n))

lemma flip_eq_univ (i : Fin n) (S : Finset (Fin n)) :
    flip i S = univ ↔ S = (univ : Finset (Fin n)).erase i := by
  constructor
  · intro h
    apply flip_injective i
    simpa only [flip_erase_univ] using h
  · rintro rfl
    exact flip_erase_univ i

lemma upperStar_mem {C : Finset (Fin n) → Prop}
    (down : ∀ {S T : Finset (Fin n)}, S ⊆ T → C T → C S)
    {S : Finset (Fin n)} (hs : S.card < n) (h : upperStar C S) : C S := by
  obtain ⟨i, hi⟩ := exists_not_mem hs
  exact down (Finset.subset_insert i S) (h i hi)

lemma upperStar_axes {C : Finset (Fin n) → Prop}
    (down : ∀ {S T : Finset (Fin n)}, S ⊆ T → C T → C S)
    {S : Finset (Fin n)} (hs : S.card < n) (h : upperStar C S) :
    ∀ i : Fin n, C {i} := by
  have hC := upperStar_mem down hs h
  intro i
  by_cases hi : i ∈ S
  · exact down (Finset.singleton_subset_iff.mpr hi) hC
  · exact down (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i S)) (h i hi)

lemma nextPos_flip {C : Finset (Fin n) → Prop}
    (hn : Even n)
    (down : ∀ {S T : Finset (Fin n)}, S ⊆ T → C T → C S)
    {S : Finset (Fin n)} (ho : Odd S.card) (h : nextPos C S) (i : Fin n)
    (_he : flip i S ≠ ∅) (hu : flip i S ≠ univ) : C (flip i S) := by
  by_cases hc : S.card + 1 = n
  · have hC : C S := by simpa [nextPos, hc] using h
    by_cases hi : i ∈ S
    · simpa [flip, hi] using down (Finset.erase_subset i S) hC
    · have hs := coatom_eq_erase hc hi
      exact False.elim (hu ((flip_eq_univ i S).mpr hs))
  · have hU : upperStar C S := by simpa [nextPos, hc] using h
    by_cases hi : i ∈ S
    · have hC := upperStar_mem down (odd_proper hn ho) hU
      simpa [flip, hi] using down (Finset.erase_subset i S) hC
    · simpa [flip, hi] using hU i hi

lemma next_count_le_two {C : Finset (Fin n) → Prop} (hn : Even n)
    (down : ∀ {S T : Finset (Fin n)}, S ⊆ T → C T → C S) (i : Fin n) :
    cnt (univ : Finset (Fin n)).powerset (fun S => Odd S.card ∧ nextPos C S) -
      cnt (univ : Finset (Fin n)).powerset
        (fun S => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ C S) ≤ 2 := by
  classical
  let X := (univ : Finset (Fin n)).powerset.filter fun S => Odd S.card ∧ nextPos C S
  let Y := (univ : Finset (Fin n)).powerset.filter
    fun S => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ C S
  have hc : X.card ≤ (insert ∅ (insert univ Y)).card := by
    apply card_le_flip (i := i)
    intro S hS
    have hs : Odd S.card ∧ nextPos C S := (Finset.mem_filter.mp hS).2
    by_cases he : flip i S = ∅
    · simp [he]
    by_cases hu : flip i S = univ
    · simp [hu]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    simp only [Y, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact ⟨Finset.nonempty_iff_ne_empty.mpr he, (flip_even i S).mpr hs.1,
      card_lt_of_ne_univ hu, nextPos_flip hn down hs.1 hs.2 i he hu⟩
  have h1 := Finset.card_insert_le (∅ : Finset (Fin n)) (insert univ Y)
  have h2 := Finset.card_insert_le (univ : Finset (Fin n)) Y
  rw [cnt_eq_card, cnt_eq_card]
  change (X.card : ℤ) - (Y.card : ℤ) ≤ 2
  omega

end
end U4Charge

namespace U4Charge

open Finset

noncomputable section

variable {n : ℕ}

lemma next_count_le_one {C : Finset (Fin n) → Prop} (hn : Even n) (hnp : 0 < n)
    (down : ∀ {S T : Finset (Fin n)}, S ⊆ T → C T → C S)
    (i : Fin n) (hmiss : ¬ C ((univ : Finset (Fin n)).erase i)) :
    cnt (univ : Finset (Fin n)).powerset (fun S => Odd S.card ∧ nextPos C S) -
      cnt (univ : Finset (Fin n)).powerset
        (fun S => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ C S) ≤ 1 := by
  classical
  let X := (univ : Finset (Fin n)).powerset.filter fun S => Odd S.card ∧ nextPos C S
  let Y := (univ : Finset (Fin n)).powerset.filter
    fun S => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ C S
  have hc : X.card ≤ (insert ∅ Y).card := by
    apply card_le_flip (i := i)
    intro S hS
    have hs : Odd S.card ∧ nextPos C S := (Finset.mem_filter.mp hS).2
    by_cases he : flip i S = ∅
    · simp [he]
    have hu : flip i S ≠ univ := by
      intro hu
      have hse := (flip_eq_univ i S).mp hu
      have hco : S.card + 1 = n := by rw [hse]; exact erase_univ_coatom hnp i
      have hC : C S := by simpa [nextPos, hco] using hs.2
      exact hmiss (by simpa only [hse] using hC)
    apply Finset.mem_insert_of_mem
    simp only [Y, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact ⟨Finset.nonempty_iff_ne_empty.mpr he, (flip_even i S).mpr hs.1,
      card_lt_of_ne_univ hu, nextPos_flip hn down hs.1 hs.2 i he hu⟩
  have h1 := Finset.card_insert_le (∅ : Finset (Fin n)) Y
  rw [cnt_eq_card, cnt_eq_card]
  change (X.card : ℤ) - (Y.card : ℤ) ≤ 1
  omega

lemma next_count_le_zero {C : Finset (Fin n) → Prop} (hn : Even n) (hn4 : 4 ≤ n)
    (down : ∀ {S T : Finset (Fin n)}, S ⊆ T → C T → C S)
    (i j : Fin n) (hji : j ≠ i) (hmiss : ¬ C {i}) :
    cnt (univ : Finset (Fin n)).powerset (fun S => Odd S.card ∧ nextPos C S) -
      cnt (univ : Finset (Fin n)).powerset
        (fun S => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ C S) ≤ 0 := by
  classical
  let X := (univ : Finset (Fin n)).powerset.filter fun S => Odd S.card ∧ nextPos C S
  let Y := (univ : Finset (Fin n)).powerset.filter
    fun S => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ C S
  have hc : X.card ≤ Y.card := by
    apply card_le_flip (i := j)
    intro S hS
    have hs : Odd S.card ∧ nextPos C S := (Finset.mem_filter.mp hS).2
    have hco : S.card + 1 = n := by
      by_contra hco
      have hu : upperStar C S := by simpa [nextPos, hco] using hs.2
      exact hmiss (upperStar_axes down (odd_proper hn hs.1) hu i)
    have hC : C S := by simpa [nextPos, hco] using hs.2
    have hi : i ∉ S := by
      intro hi
      exact hmiss (down (Finset.singleton_subset_iff.mpr hi) hC)
    have hse := coatom_eq_erase hco hi
    have hj : j ∈ S := by simp [hse, hji]
    have hf : (flip j S).card = S.card - 1 := by
      simp [flip, hj, Finset.card_erase_of_mem hj]
    simp only [Y, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    refine ⟨Finset.card_pos.mp (by omega), (flip_even j S).mpr hs.1, by omega, ?_⟩
    simpa [flip, hj] using down (Finset.erase_subset j S) hC
  rw [cnt_eq_card, cnt_eq_card]
  change (X.card : ℤ) - (Y.card : ℤ) ≤ 0
  omega

lemma upper_single_zero {C : Finset (Fin n) → Prop} (hn : 4 ≤ n)
    (down : ∀ {S T : Finset (Fin n)}, S ⊆ T → C T → C S)
    (i : Fin n) (hmiss : ¬ C {i}) :
    cnt (univ : Finset (Fin n)).powerset (fun S => S.card = 1 ∧ upperStar C S) = 0 := by
  apply cnt_eq_zero
  intro S hS h
  have hp : S.card < n := by omega
  exact hmiss (upperStar_axes down hp h.2 i)

lemma single_C_pos {C : Finset (Fin n) → Prop} (j : Fin n) (hj : C {j}) :
    0 < cnt (univ : Finset (Fin n)).powerset (fun S => S.card = 1 ∧ C S) := by
  classical
  rw [cnt_eq_card]
  have hc : 0 < (((univ : Finset (Fin n)).powerset.filter
      fun S => S.card = 1 ∧ C S).card) := by
    apply Finset.card_pos.mpr
    refine ⟨{j}, ?_⟩
    simp [hj]
  omega

lemma upper_single_le {C : Finset (Fin n) → Prop} (hall : ∀ i : Fin n, C {i}) :
    cnt (univ : Finset (Fin n)).powerset (fun S => S.card = 1 ∧ upperStar C S) ≤
      cnt (univ : Finset (Fin n)).powerset (fun S => S.card = 1 ∧ C S) := by
  apply cnt_le
  intro S hS h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h.1
  exact ⟨h.1, by simpa only [hi] using hall i⟩

lemma nextStat_no_axes {C : Finset (Fin n) → Prop} (hn : Even n) (hn4 : 4 ≤ n)
    (down : ∀ {S T : Finset (Fin n)}, S ⊆ T → C T → C S)
    (hnone : ∀ i : Fin n, ¬ C {i}) : nextStat C = 0 := by
  let i : Fin n := ⟨0, by omega⟩
  have hC : ∀ S : Finset (Fin n), S.Nonempty → ¬ C S := by
    intro S hS hs
    obtain ⟨j, hj⟩ := hS
    exact hnone j (down (Finset.singleton_subset_iff.mpr hj) hs)
  have hp : cnt (univ : Finset (Fin n)).powerset
      (fun S => Odd S.card ∧ nextPos C S) = 0 := by
    apply cnt_eq_zero
    intro S hS h
    by_cases hc : S.card + 1 = n
    · exact hC S (odd_nonempty h.1) (by simpa [nextPos, hc] using h.2)
    · have hu : upperStar C S := by simpa [nextPos, hc] using h.2
      exact hnone i (upperStar_axes down (odd_proper hn h.1) hu i)
  have he : cnt (univ : Finset (Fin n)).powerset
      (fun S => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ C S) = 0 := by
    apply cnt_eq_zero
    intro S hS h
    exact hC S h.1 h.2.2.2
  have hs : cnt (univ : Finset (Fin n)).powerset (fun S => S.card = 1 ∧ C S) = 0 := by
    apply cnt_eq_zero
    intro S hS h
    exact hC S (Finset.card_pos.mp (by omega)) h.2
  have hu := upper_single_zero hn4 down i (hnone i)
  have hnot : ¬ ∀ j : Fin n, C {j} := fun h => hnone i (h i)
  unfold nextStat
  rw [hp, he, hs, hu, if_neg hnot]
  omega

end
end U4Charge

namespace U4Charge

open Finset

noncomputable section

variable {n : ℕ}

lemma odd_even_proper (hn : Even n) (hnp : 0 < n) :
    cnt (univ : Finset (Fin n)).powerset (fun S => Odd S.card) -
      cnt (univ : Finset (Fin n)).powerset
        (fun S => S.Nonempty ∧ Even S.card ∧ S.card < n) = 2 := by
  classical
  let i : Fin n := ⟨0, hnp⟩
  let E := (univ : Finset (Fin n)).powerset.filter
    fun S => S.Nonempty ∧ Even S.card ∧ S.card < n
  have he := odd_even_card (univ : Finset (Fin n)) i (Finset.mem_univ i)
  have hne : (univ : Finset (Fin n)) ≠ ∅ := by
    intro h
    have hh := congrArg Finset.card h
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hh
    omega
  have hs : ((univ : Finset (Fin n)).powerset.filter fun S => Even S.card) =
      insert ∅ (insert univ E) := by
    ext S
    by_cases h0 : S = ∅
    · subst S
      simp
    by_cases hu : S = univ
    · subst S
      simp [hn]
    have hp := Finset.nonempty_iff_ne_empty.mpr h0
    have hl := card_lt_of_ne_univ hu
    simp [E, h0, hu, hp, hl]
  rw [hs] at he
  rw [Finset.card_insert_of_notMem (by simp [E, Ne.symm hne]),
    Finset.card_insert_of_notMem (by simp [E])] at he
  rw [cnt_eq_card, cnt_eq_card]
  change _ - (E.card : ℤ) = 2
  omega

lemma C_proper_of_coatoms {C : Finset (Fin n) → Prop}
    (down : ∀ {S T : Finset (Fin n)}, S ⊆ T → C T → C S)
    (hall : ∀ i : Fin n, C ((univ : Finset (Fin n)).erase i)) :
    ∀ S : Finset (Fin n), S.card < n → C S := by
  intro S hs
  obtain ⟨i, hi⟩ := exists_not_mem hs
  apply down (T := (univ : Finset (Fin n)).erase i) ?_ (hall i)
  intro j hj
  have hji : j ≠ i := by rintro rfl; exact hi hj
  simp [hji]

lemma nextStat_coatoms {C : Finset (Fin n) → Prop} (hn : Even n) (hn4 : 4 ≤ n)
    (down : ∀ {S T : Finset (Fin n)}, S ⊆ T → C T → C S)
    (hall : ∀ i : Fin n, C ((univ : Finset (Fin n)).erase i)) : nextStat C = 0 := by
  have hp := C_proper_of_coatoms down hall
  have ha : ∀ i : Fin n, C {i} := by
    intro i
    apply hp {i}
    simp
    omega
  have hu : ∀ S : Finset (Fin n), S.card + 1 < n → upperStar C S := by
    intro S hs i hi
    apply hp (insert i S)
    rw [Finset.card_insert_of_notMem hi]
    exact hs
  have hP : cnt (univ : Finset (Fin n)).powerset (fun S => Odd S.card ∧ nextPos C S) =
      cnt (univ : Finset (Fin n)).powerset (fun S => Odd S.card) := by
    apply cnt_congr
    intro S hS
    refine ⟨And.left, fun ho => ⟨ho, ?_⟩⟩
    have hs := odd_proper hn ho
    by_cases hc : S.card + 1 = n
    · simpa [nextPos, hc] using hp S hs
    · have hl : S.card + 1 < n := by omega
      simpa [nextPos, hc] using hu S hl
  have hE : cnt (univ : Finset (Fin n)).powerset
      (fun S => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ C S) =
      cnt (univ : Finset (Fin n)).powerset
        (fun S => S.Nonempty ∧ Even S.card ∧ S.card < n) := by
    apply cnt_congr
    intro S hS
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
      fun h => ⟨h.1, h.2.1, h.2.2, hp S h.2.2⟩⟩
  have hU : cnt (univ : Finset (Fin n)).powerset (fun S => S.card = 1 ∧ upperStar C S) =
      cnt (univ : Finset (Fin n)).powerset (fun S => S.card = 1 ∧ C S) := by
    apply cnt_congr
    intro S hS
    constructor
    · intro h
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h.1
      exact ⟨h.1, by simpa only [hi] using ha i⟩
    · intro h
      refine ⟨h.1, hu S ?_⟩
      omega
  have hpar := odd_even_proper hn (by omega)
  unfold nextStat
  rw [hP, hE, hU, if_pos ha]
  omega

lemma nextStat_nonpos_eq {C : Finset (Fin n) → Prop} (hn : Even n) (hn4 : 4 ≤ n)
    (down : ∀ {S T : Finset (Fin n)}, S ⊆ T → C T → C S) :
    nextStat C ≤ 0 ∧
      (nextStat C = 0 ↔
        (∀ i : Fin n, ¬ C {i}) ∨ (∀ i : Fin n, C ((univ : Finset (Fin n)).erase i))) := by
  classical
  let z : Fin n := ⟨0, by omega⟩
  by_cases ha : ∀ i : Fin n, C {i}
  · have hc := next_count_le_two hn down z
    have hs := upper_single_le ha
    have hle : nextStat C ≤ 0 := by
      unfold nextStat
      rw [if_pos ha]
      omega
    refine ⟨hle, ?_⟩
    constructor
    · intro he
      right
      intro i
      by_contra hm
      have h1 := next_count_le_one hn (by omega) down i hm
      unfold nextStat at he
      rw [if_pos ha] at he
      omega
    · rintro (hno | hco)
      · exact False.elim (hno z (ha z))
      · exact nextStat_coatoms hn hn4 down hco
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, ¬ C {i} := by simpa using not_forall.mp ha
    by_cases hno : ∀ j : Fin n, ¬ C {j}
    · have he := nextStat_no_axes hn hn4 down hno
      exact ⟨by omega, ⟨fun _ => Or.inl hno, fun _ => he⟩⟩
    · obtain ⟨j, hj⟩ : ∃ j : Fin n, C {j} := by simpa using not_forall.mp hno
      have hji : j ≠ i := by rintro rfl; exact hi hj
      have hc := next_count_le_zero hn hn4 down i j hji hi
      have hu := upper_single_zero hn4 down i hi
      have hs := single_C_pos j hj
      have hlt : nextStat C < 0 := by
        unfold nextStat
        rw [if_neg ha, hu]
        omega
      refine ⟨by omega, ?_⟩
      constructor
      · intro he
        omega
      · rintro (hh | hh)
        · exact False.elim (hh j hj)
        · have he := nextStat_coatoms hn hn4 down hh
          omega

end
end U4Charge

namespace U4Charge

open Finset OMA.S_arxiv_2512_24343

noncomputable section

variable {n : ℕ}

lemma canonical_count (X : Finset α) (p : α → Prop) :
    OMA.S_arxiv_2512_24343.count X p = cnt X p := by
  classical
  unfold OMA.S_arxiv_2512_24343.count cnt
  congr

lemma lower_le (a : Box n) (S : Finset (Fin n)) : lower a S ≤ a := by
  intro i
  dsimp [lower]
  split_ifs <;> omega

lemma le_raise (a : Box n) (S : Finset (Fin n)) : a ≤ raise a S := by
  intro i
  dsimp [raise]
  split_ifs <;> omega

lemma raise_mono {S T : Finset (Fin n)} (h : S ⊆ T) (a : Box n) :
    raise a S ≤ raise a T := by
  intro i
  by_cases hs : i ∈ S
  · have ht := h hs
    simp [raise, hs, ht]
  · by_cases ht : i ∈ T <;> simp [raise, hs, ht]

lemma lower_anti {S T : Finset (Fin n)} (h : S ⊆ T) (a : Box n) :
    lower a T ≤ lower a S := by
  intro i
  by_cases hs : i ∈ S
  · have ht := h hs
    simp [lower, hs, ht]
  · by_cases ht : i ∈ T <;> simp [lower, hs, ht]

lemma cube_down {D : Finset (Box n)} (hD : IsPartition D)
    {S T : Finset (Fin n)} (h : S ⊆ T) (a : Box n) :
    cube D a T → cube D a S := by
  intro hT
  exact hD hT (raise_mono h a)

lemma admissible_up {D : Finset (Box n)} (hD : IsPartition D) (a : Box n)
    {S T : Finset (Fin n)} (hst : S ⊆ T) (ht : T ⊆ supports a) :
    admissible D a S → admissible D a T := by
  intro hs
  refine ⟨?_, hD hs.2 (lower_anti hst a)⟩
  intro i hi
  have hh := ht hi
  simpa [supports] using hh

lemma firstOrder_stat (D : Finset (Box n)) (a : Box n) :
    firstOrder D a = firstStat n (supports a) (admissible D a) := by
  simp only [firstOrder, firstStat, canonical_count, lowStar]

lemma supports_nonempty {a : Box n} (ha : a ≠ 0) : (supports a).Nonempty := by
  classical
  by_contra hh
  apply ha
  funext i
  have hi : i ∉ supports a := fun hi => hh ⟨i, hi⟩
  have hz : ¬ 0 < a i := by simpa [supports] using hi
  exact Nat.eq_zero_of_not_pos hz

lemma firstOrder_zero (hn : 4 ≤ n) (D : Finset (Box n)) :
    firstOrder D (0 : Box n) = 0 := by
  rw [firstOrder_stat]
  have he : supports (0 : Box n) = ∅ := by ext i; simp [supports]
  rw [he]
  exact firstStat_empty hn

lemma firstOrder_spec (hn : 4 ≤ n) {D : Finset (Box n)} (hD : IsPartition D)
    (a : Box n) (ha : a ≠ 0) :
    firstOrder D a ≤ 1 ∧
      (firstOrder D a = 1 ↔ ∀ i : Fin n, 0 < a i → lower a {i} ∈ D) := by
  have hA := supports_nonempty ha
  have hup : ∀ {S T : Finset (Fin n)}, S ⊆ T → T ⊆ supports a →
      admissible D a S → admissible D a T := by
    intro S T hST hT hS
    exact admissible_up hD a hST hT hS
  simp only [firstOrder_stat]
  refine ⟨firstStat_le hn hA hup, ?_⟩
  have he := firstStat_eq_one hn hA hup
  refine he.trans ⟨?_, ?_⟩
  · intro hall i hi
    have hm : i ∈ supports a := by simpa [supports] using hi
    exact (hall i hm).2
  · intro hall i hi
    have hp : 0 < a i := by simpa [supports] using hi
    refine ⟨?_, hall i hp⟩
    intro j hj
    have hji := Finset.mem_singleton.mp hj
    simpa only [hji] using hp

lemma cnt_split (X : Finset α) (p q : α → Prop) :
    cnt X p = cnt X (fun x => p x ∧ q x) + cnt X (fun x => p x ∧ ¬ q x) := by
  classical
  have hh := Finset.card_filter_add_card_filter_not (s := X.filter p) q
  simp only [Finset.filter_filter] at hh
  simp only [cnt_eq_card]
  omega

lemma next_positive_split (hn : Even n) (C : Finset (Fin n) → Prop) :
    cnt (univ : Finset (Fin n)).powerset (fun S => Odd S.card ∧ nextPos C S) =
      cnt (univ : Finset (Fin n)).powerset (fun S => S.card + 1 = n ∧ C S) +
      cnt (univ : Finset (Fin n)).powerset
        (fun S => Odd S.card ∧ S.card + 1 < n ∧ upperStar C S) := by
  have hh := cnt_split (univ : Finset (Fin n)).powerset
    (fun S => Odd S.card ∧ nextPos C S) (fun S => S.card + 1 = n)
  have h1 : cnt (univ : Finset (Fin n)).powerset
      (fun S => (Odd S.card ∧ nextPos C S) ∧ S.card + 1 = n) =
      cnt (univ : Finset (Fin n)).powerset (fun S => S.card + 1 = n ∧ C S) := by
    apply cnt_congr
    intro S hS
    constructor
    · intro h
      exact ⟨h.2, by simpa [nextPos, h.2] using h.1.2⟩
    · intro h
      have ho : Odd S.card := by
        have he := Nat.even_iff.mp hn
        rw [Nat.odd_iff]
        omega
      exact ⟨⟨ho, by simpa [nextPos, h.1] using h.2⟩, h.1⟩
  have h2 : cnt (univ : Finset (Fin n)).powerset
      (fun S => (Odd S.card ∧ nextPos C S) ∧ ¬ S.card + 1 = n) =
      cnt (univ : Finset (Fin n)).powerset
        (fun S => Odd S.card ∧ S.card + 1 < n ∧ upperStar C S) := by
    apply cnt_congr
    intro S hS
    constructor
    · intro h
      have hp := odd_proper hn h.1.1
      exact ⟨h.1.1, by omega, by simpa [nextPos, h.2] using h.1.2⟩
    · intro h
      have hc : ¬ S.card + 1 = n := by omega
      exact ⟨⟨h.1, by simpa [nextPos, hc] using h.2.2⟩, hc⟩
  rw [h1, h2] at hh
  exact hh

lemma nextOrder_stat (hn : Even n) (D : Finset (Box n)) (a : Box n) :
    nextOrder D a = nextStat (cube D a) := by
  have hh := next_positive_split hn (cube D a)
  dsimp only [nextOrder, nextStat]
  simp only [canonical_count]
  dsimp only [upperStar] at hh ⊢
  omega

lemma nextOrder_spec (hn : Even n) (hn4 : 4 ≤ n) {D : Finset (Box n)}
    (hD : IsPartition D) (a : Box n) :
    nextOrder D a ≤ 0 ∧
      (nextOrder D a = 0 ↔
        (∀ i : Fin n, raise a {i} ∉ D) ∨
        (∀ i : Fin n, raise a ((univ : Finset (Fin n)).erase i) ∈ D)) := by
  rw [nextOrder_stat hn]
  exact nextStat_nonpos_eq hn hn4 (fun h ht => cube_down hD h a ht)

end
end U4Charge

namespace U4Charge

open Finset OMA.S_arxiv_2512_24343
open scoped BigOperators

noncomputable section

variable {n : ℕ}

lemma diagonal_zero (a : Box n) : diagonalShift a 0 = a := by
  funext i
  simp [diagonalShift]

lemma diagonal_mono (a : Box n) {s t : ℕ} (h : s ≤ t) :
    diagonalShift a s ≤ diagonalShift a t := by
  intro i
  dsimp [diagonalShift]
  omega

lemma le_diagonal (a : Box n) (t : ℕ) : a ≤ diagonalShift a t := by
  intro i
  dsimp [diagonalShift]
  omega

lemma raise_full_diagonal (a : Box n) (t : ℕ) :
    raise (diagonalShift a t) univ = diagonalShift a (t + 1) := by
  funext i
  simp [raise, diagonalShift, Nat.add_assoc]

lemma lower_next_diagonal (a : Box n) (t : ℕ) (i : Fin n) :
    lower (diagonalShift a (t + 1)) {i} =
      raise (diagonalShift a t) ((univ : Finset (Fin n)).erase i) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [lower, raise, diagonalShift]
  · simp [lower, raise, diagonalShift, hj]
    omega

lemma diagonal_pred_le_lower (a : Box n) {t : ℕ} (ht : 0 < t) (i : Fin n) :
    diagonalShift a (t - 1) ≤ lower (diagonalShift a t) {i} := by
  intro j
  dsimp [diagonalShift, lower]
  split_ifs <;> omega

lemma le_lower_diagonal (a : Box n) {t : ℕ} (ht : 0 < t) (i : Fin n) :
    a ≤ lower (diagonalShift a t) {i} := by
  intro j
  dsimp [diagonalShift, lower]
  split_ifs <;> omega

lemma diagonal_mem_bound (hn : 0 < n) {D : Finset (Box n)} {a : Box n} {t : ℕ}
    (h : diagonalShift a t ∈ D) :
    t ≤ D.sup (fun b => ∑ i, b i) := by
  let i : Fin n := ⟨0, hn⟩
  have hi : t ≤ diagonalShift a t i := by dsimp [diagonalShift]; omega
  have hs : diagonalShift a t i ≤ ∑ j : Fin n, diagonalShift a t j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (diagonalShift a t j)) (Finset.mem_univ i)
  have hb : (∑ j : Fin n, diagonalShift a t j) ≤ D.sup (fun b => ∑ j, b j) :=
    Finset.le_sup h
  omega

lemma exists_last_height (hn : 0 < n) {D : Finset (Box n)} (hD : IsPartition D)
    (a : Box n) (ha : a ∈ D) :
    ∃ T : ℕ, (∀ t : ℕ, diagonalShift a t ∈ D ↔ t ≤ T) ∧
      T ≤ D.sup (fun b => ∑ i, b i) := by
  classical
  let B := D.sup (fun b => ∑ i, b i)
  let H := (Finset.range (B + 1)).filter fun t => diagonalShift a t ∈ D
  have hH : H.Nonempty := by
    refine ⟨0, ?_⟩
    simp [H, diagonal_zero, ha]
  let T := H.max' hH
  have ht : T ∈ H := Finset.max'_mem H hH
  have htD : diagonalShift a T ∈ D := (Finset.mem_filter.mp ht).2
  have htB : T ≤ B := by
    have hh := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    omega
  refine ⟨T, ?_, htB⟩
  intro t
  constructor
  · intro h
    have hb := diagonal_mem_bound hn h
    have hm : t ∈ H := by
      simp only [H, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, h⟩
    exact Finset.le_max' H t hm
  · intro h
    exact hD htD (diagonal_mono a h)

lemma nextOrder_no_mem (hn : Even n) (hn4 : 4 ≤ n) {D : Finset (Box n)}
    (hD : IsPartition D) (a : Box n) (ha : a ∉ D) : nextOrder D a = 0 := by
  apply (nextOrder_spec hn hn4 hD a).2.mpr
  left
  intro i hi
  exact ha (hD hi (le_raise a {i}))

lemma nextOrder_full (hn : Even n) (hn4 : 4 ≤ n) {D : Finset (Box n)}
    (hD : IsPartition D) (a : Box n) (ha : raise a univ ∈ D) : nextOrder D a = 0 := by
  apply (nextOrder_spec hn hn4 hD a).2.mpr
  right
  intro i
  exact hD ha (raise_mono (Finset.erase_subset i univ) a)

lemma sum_next_last (hn : Even n) (hn4 : 4 ≤ n) {D : Finset (Box n)}
    (hD : IsPartition D) (a : Box n) (T : ℕ)
    (hocc : ∀ t : ℕ, diagonalShift a t ∈ D ↔ t ≤ T)
    (hT : T ≤ D.sup (fun b => ∑ i, b i)) :
    (∑ t ∈ Finset.range (D.sup (fun b => ∑ i, b i) + 1),
      nextOrder D (diagonalShift a t)) = nextOrder D (diagonalShift a T) := by
  apply Finset.sum_eq_single T
  · intro s hs hne
    by_cases hlt : s < T
    · apply nextOrder_full hn hn4 hD
      rw [raise_full_diagonal]
      exact (hocc (s + 1)).mpr (by omega)
    · apply nextOrder_no_mem hn hn4 hD
      intro h
      have hh := (hocc s).mp h
      omega
  · intro ht
    exact False.elim (ht (Finset.mem_range.mpr (by omega)))

lemma boundary_next_corner (hn : Even n) (hn4 : 4 ≤ n) {D : Finset (Box n)}
    (hD : IsPartition D) (a : Box n) (T : ℕ)
    (hocc : ∀ t : ℕ, diagonalShift a t ∈ D ↔ t ≤ T) :
    nextOrder D (diagonalShift a T) = 0 ↔
      Removable D (diagonalShift a T) ∨ Addable D (diagonalShift a (T + 1)) := by
  have hmem := (hocc T).mpr (by omega)
  have hnot : diagonalShift a (T + 1) ∉ D := by
    intro h
    have hh := (hocc (T + 1)).mp h
    omega
  constructor
  · intro he
    rcases (nextOrder_spec hn hn4 hD (diagonalShift a T)).2.mp he with hno | hco
    · exact Or.inl ⟨hmem, hno⟩
    · right
      refine ⟨hnot, ?_⟩
      intro i hi
      simpa only [lower_next_diagonal] using hco i
  · rintro (hr | ha)
    · exact (nextOrder_spec hn hn4 hD (diagonalShift a T)).2.mpr (Or.inl hr.2)
    · apply (nextOrder_spec hn hn4 hD (diagonalShift a T)).2.mpr
      right
      intro i
      have hi : 0 < diagonalShift a (T + 1) i := by dsimp [diagonalShift]; omega
      simpa only [lower_next_diagonal] using ha.2 i hi

lemma fiber_corner_last (hn : 0 < n) {D : Finset (Box n)} (hD : IsPartition D)
    (a : Box n) (T : ℕ) (hocc : ∀ t : ℕ, diagonalShift a t ∈ D ↔ t ≤ T) :
    (∃ t : ℕ, Addable D (diagonalShift a t) ∨ Removable D (diagonalShift a t)) ↔
      Removable D (diagonalShift a T) ∨ Addable D (diagonalShift a (T + 1)) := by
  let i : Fin n := ⟨0, hn⟩
  constructor
  · rintro ⟨t, ha | hr⟩
    · have ht : T < t := by
        by_contra hh
        exact ha.1 ((hocc t).mpr (by omega))
      have ht0 : 0 < t := by omega
      have hi : 0 < diagonalShift a t i := by dsimp [diagonalShift]; omega
      have hp := ha.2 i hi
      have hd := hD hp (diagonal_pred_le_lower a ht0 i)
      have hs := (hocc (t - 1)).mp hd
      have he : t = T + 1 := by omega
      exact Or.inr (by simpa only [he] using ha)
    · have ht := (hocc t).mp hr.1
      have he : t = T := by
        by_contra hh
        have hlt : t < T := by omega
        have hf : raise (diagonalShift a t) univ ∈ D := by
          rw [raise_full_diagonal]
          exact (hocc (t + 1)).mpr (by omega)
        have hs := hD hf (raise_mono (Finset.subset_univ {i}) (diagonalShift a t))
        exact hr.2 i hs
      exact Or.inl (by simpa only [he] using hr)
  · rintro (hr | ha)
    · exact ⟨T, Or.inr hr⟩
    · exact ⟨T + 1, Or.inl ha⟩

lemma fiber_corner_outside (hn : 0 < n) {D : Finset (Box n)} (hD : IsPartition D)
    (a : Box n) (ha : a ∉ D) :
    (∃ t : ℕ, Addable D (diagonalShift a t) ∨ Removable D (diagonalShift a t)) ↔
      Addable D a := by
  let i : Fin n := ⟨0, hn⟩
  constructor
  · rintro ⟨t, had | hr⟩
    · by_cases ht : t = 0
      · simpa only [ht, diagonal_zero] using had
      · have ht0 : 0 < t := by omega
        have hi : 0 < diagonalShift a t i := by dsimp [diagonalShift]; omega
        exact False.elim (ha (hD (had.2 i hi) (le_lower_diagonal a ht0 i)))
    · exact False.elim (ha (hD hr.1 (le_diagonal a t)))
  · intro had
    exact ⟨0, Or.inl (by simpa only [diagonal_zero] using had)⟩

lemma sum_next_outside (hn : Even n) (hn4 : 4 ≤ n) {D : Finset (Box n)}
    (hD : IsPartition D) (a : Box n) (ha : a ∉ D) :
    (∑ t ∈ Finset.range (D.sup (fun b => ∑ i, b i) + 1),
      nextOrder D (diagonalShift a t)) = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  apply nextOrder_no_mem hn hn4 hD
  intro h
  exact ha (hD h (le_diagonal a t))

end
end U4Charge

namespace U4Charge

open Finset OMA.S_arxiv_2512_24343
open scoped BigOperators

noncomputable section

lemma whole {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n) {D : Finset (Box n)}
    (hD : IsPartition D) (a : Box n) :
    poleOrder D a ≤ 1 ∧
      (poleOrder D a = 1 ↔
        ∃ t : ℕ, Addable D (diagonalShift a t) ∨ Removable D (diagonalShift a t)) := by
  classical
  have hnp : 0 < n := by omega
  by_cases ha : a ∈ D
  · obtain ⟨T, hocc, hT⟩ := exists_last_height hnp hD a ha
    have hsum := sum_next_last hn hn4 hD a T hocc hT
    have hseed : (if a = 0 then (1 : ℤ) else 0) + firstOrder D a = 1 := by
      by_cases hz : a = 0
      · subst a
        simp [firstOrder_zero hn4 D]
      · have hf : firstOrder D a = 1 :=
          (firstOrder_spec hn4 hD a hz).2.mpr (fun i _ => hD ha (lower_le a {i}))
        simp [hz, hf]
    have hp : poleOrder D a = 1 + nextOrder D (diagonalShift a T) := by
      dsimp only [poleOrder]
      rw [hsum]
      omega
    have hnext := (nextOrder_spec hn hn4 hD (diagonalShift a T)).1
    have hboundary := boundary_next_corner hn hn4 hD a T hocc
    have hcorner := fiber_corner_last hnp hD a T hocc
    refine ⟨by rw [hp]; omega, ?_⟩
    constructor
    · intro he
      have hz : nextOrder D (diagonalShift a T) = 0 := by omega
      exact hcorner.mpr (hboundary.mp hz)
    · intro he
      have hz := hboundary.mpr (hcorner.mp he)
      omega
  · have hsum := sum_next_outside hn hn4 hD a ha
    have hcorner := fiber_corner_outside hnp hD a ha
    by_cases hz : a = 0
    · subst a
      have hp : poleOrder D (0 : Box n) = 1 := by
        dsimp only [poleOrder]
        rw [hsum, firstOrder_zero hn4 D]
        simp
      have had : Addable D (0 : Box n) := by
        refine ⟨ha, ?_⟩
        intro i hi
        simp at hi
      have hc := hcorner.mpr had
      exact ⟨by omega, ⟨fun _ => hc, fun _ => hp⟩⟩
    · have hf := firstOrder_spec hn4 hD a hz
      have hp : poleOrder D a = firstOrder D a := by
        dsimp only [poleOrder]
        rw [hsum, if_neg hz]
        omega
      have he : Addable D a ↔ ∀ i : Fin n, 0 < a i → lower a {i} ∈ D := by
        simp [Addable, ha]
      rw [hp]
      exact ⟨hf.1, hf.2.trans (he.symm.trans hcorner.symm)⟩

end
end U4Charge
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24343.main := by
  intro n hn hn4 D hD a ha
  exact U4Charge.whole hn hn4 hD a
