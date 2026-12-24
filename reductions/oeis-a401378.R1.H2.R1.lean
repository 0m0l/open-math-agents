import OMAReductions.R_oeis_a401378_R1
import Mathlib

/-!
# A counting reduction for the large-prime obstruction in A401378.

The first hypothesis bounds from below the number of bases whose every
small prime-length geometric sum has an external prime divisor. The second
bounds from above the number of bases admitting a large prime-length pure
power of the exceptional external prime. A finite-set counting argument
then selects a base satisfying both requirements.
-/

namespace OMA.R_oeis_a401378_R1_H2_R1

open Finset

def H1 : Prop := by
  classical
  exact ∀ S : Finset ℕ, 2 ≤ S.card → (∀ p ∈ S, Nat.Prime p) →
    (∀ p ∈ S, ∀ q ∈ S, ∀ r : ℕ, r.Prime → p < r → r < q → r ∈ S) →
    ¬(2 ∈ S ∧ 3 ∈ S ∧ ∀ p ∈ S, p ∣ 30) →
    let B := S.sup id
    min 3 S.card ≤
      (S.filter fun p =>
        ∀ l : ℕ, l.Prime → Odd l → l ≤ B →
          ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ range l, p ^ i) ∧ q ∉ S).card

def H2 : Prop := by
  classical
  exact ∀ S : Finset ℕ, 2 ≤ S.card → (∀ p ∈ S, Nat.Prime p) →
    (∀ p ∈ S, ∀ q ∈ S, ∀ r : ℕ, r.Prime → p < r → r < q → r ∈ S) →
    ¬(2 ∈ S ∧ 3 ∈ S ∧ ∀ p ∈ S, p ∣ 30) →
    let B := S.sup id
    ∀ t : ℕ, t.Prime → t ∉ S → B ^ B < t →
      ((3 ∈ S ∧ 5 ∈ S ∧ ∀ r ∈ S, r ∣ 210) →
        (t ^ 2 ∣ 3 ^ (t - 1) - 1 ∨ t ^ 2 ∣ 5 ^ (t - 1) - 1)) →
      (S.filter fun p =>
        ∃ l : ℕ, l.Prime ∧ Odd l ∧ B < l ∧ l ∣ t - 1 ∧
          ∃ a : ℕ, 0 < a ∧ (∑ i ∈ range l, p ^ i) = t ^ a).card < min 3 S.card

theorem main : H1 → H2 → OMA.R_oeis_a401378_R1.H2 := by
  classical
  intro hsmall hlarge S hcard hprime hconsecutive hexception
  dsimp only
  intro t ht htS hbound hspecial
  let B := S.sup id
  let smallGood := S.filter fun p =>
    ∀ l : ℕ, l.Prime → Odd l → l ≤ B →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ range l, p ^ i) ∧ q ∉ S
  let largeBad := S.filter fun p =>
    ∃ l : ℕ, l.Prime ∧ Odd l ∧ B < l ∧ l ∣ t - 1 ∧
      ∃ a : ℕ, 0 < a ∧ (∑ i ∈ range l, p ^ i) = t ^ a
  have hsmallBound : min 3 S.card ≤ smallGood.card := by
    simpa [smallGood, B] using hsmall S hcard hprime hconsecutive hexception
  have hlargeBound : largeBad.card < min 3 S.card := by
    simpa [largeBad, B] using
      hlarge S hcard hprime hconsecutive hexception t ht htS hbound hspecial
  have hcount : largeBad.card < smallGood.card := lt_of_lt_of_le hlargeBound hsmallBound
  have hnot : ¬ smallGood ⊆ largeBad := by
    intro hsub
    have hcardSub := card_le_card hsub
    omega
  obtain ⟨p, hpSmall, hpNotBad⟩ := not_subset.mp hnot
  have hpS : p ∈ S := mem_filter.mp hpSmall |>.1
  have hpGood : ∀ l : ℕ, l.Prime → Odd l → l ≤ B →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ range l, p ^ i) ∧ q ∉ S :=
    mem_filter.mp hpSmall |>.2
  refine ⟨p, hpS, hpGood, ?_⟩
  intro l hl ho hBl hlt a ha heq
  apply hpNotBad
  exact mem_filter.mpr ⟨hpS, ⟨l, hl, ho, hBl, hlt, a, ha, heq⟩⟩

end OMA.R_oeis_a401378_R1_H2_R1
