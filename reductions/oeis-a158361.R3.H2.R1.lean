import OMAReductions.R_oeis_a158361_R3

/-!
Split the divisor sum in H2 at the cutoff `d = p` into the small-divisor
part `1 < d ≤ p` and the complementary part `p < d ≤ p^2`.  The two
eventual bounds below have constants `1/4` and `3/4` of the target bound,
so adding them recovers `OMA.R_oeis_a158361_R3.H2`.
-/

open Finset ArithmeticFunction
open scoped BigOperators

namespace OMA.R_oeis_a158361_R3_H2_R1

def H1 : Prop :=
  ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
    let P := (Ioc X (2 * X)).filter Nat.Prime
    (-(((P.card : ℝ) * Real.log 17) / 4)) ≤
      ∑ p ∈ P, ∑ d ∈ (p ^ 4 + 16).divisors with 1 < d ∧ d ≤ p,
        (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d

def H2 : Prop :=
  ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
    let P := (Ioc X (2 * X)).filter Nat.Prime
    (-(3 * ((P.card : ℝ) * Real.log 17) / 4)) ≤
      ∑ p ∈ P, ∑ d ∈ (p ^ 4 + 16).divisors with 1 < d ∧ p < d ∧ d ≤ p ^ 2,
        (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d

lemma sum_split (X : ℕ) :
    let P := (Ioc X (2 * X)).filter Nat.Prime
    (∑ p ∈ P, ∑ d ∈ (p ^ 4 + 16).divisors with 1 < d ∧ d ≤ p ^ 2,
        (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d) =
      (∑ p ∈ P, ∑ d ∈ (p ^ 4 + 16).divisors with 1 < d ∧ d ≤ p,
        (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d) +
      (∑ p ∈ P, ∑ d ∈ (p ^ 4 + 16).divisors with 1 < d ∧ p < d ∧ d ≤ p ^ 2,
        (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d) := by
  intro P
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  let s := (p ^ 4 + 16).divisors
  let f : ℕ → ℝ := fun d => (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d
  change (∑ d ∈ s with 1 < d ∧ d ≤ p ^ 2, f d) =
    (∑ d ∈ s with 1 < d ∧ d ≤ p, f d) +
      (∑ d ∈ s with 1 < d ∧ p < d ∧ d ≤ p ^ 2, f d)
  have hpp : p ≤ p ^ 2 := by
    cases p with
    | zero => simp
    | succ p =>
        rw [pow_two]
        exact Nat.le_mul_of_pos_right (p + 1) (Nat.succ_pos p)
  have hleft :
      (s.filter (fun d => 1 < d ∧ d ≤ p ^ 2)).filter (fun d => d ≤ p) =
        s.filter (fun d => 1 < d ∧ d ≤ p) := by
    ext d
    simp only [mem_filter, and_assoc]
    constructor
    · rintro ⟨hds, hd1, _, hdp⟩
      exact ⟨hds, hd1, hdp⟩
    · rintro ⟨hds, hd1, hdp⟩
      exact ⟨hds, hd1, hdp.trans hpp, hdp⟩
  have hright :
      (s.filter (fun d => 1 < d ∧ d ≤ p ^ 2)).filter (fun d => ¬ d ≤ p) =
        s.filter (fun d => 1 < d ∧ p < d ∧ d ≤ p ^ 2) := by
    ext d
    simp only [mem_filter, and_assoc]
    constructor
    · rintro ⟨hds, hd1, hd2, hnot⟩
      exact ⟨hds, hd1, Nat.not_le.mp hnot, hd2⟩
    · rintro ⟨hds, hd1, hpd, hd2⟩
      exact ⟨hds, hd1, hd2, Nat.not_le.mpr hpd⟩
  have hsum := sum_filter_add_sum_filter_not
    (s.filter (fun d => 1 < d ∧ d ≤ p ^ 2)) (fun d => d ≤ p) f
  rw [hleft, hright] at hsum
  exact hsum.symm

theorem main : H1 → H2 → OMA.R_oeis_a158361_R3.H2 := by
  rintro ⟨M1, h1⟩ ⟨M2, h2⟩
  refine ⟨max M1 M2, fun X hX => ?_⟩
  have hA := h1 X (le_trans (le_max_left M1 M2) hX)
  have hB := h2 X (le_trans (le_max_right M1 M2) hX)
  dsimp only at hA hB ⊢
  have hs := sum_split X
  dsimp only at hs
  rw [hs]
  have hsum := add_le_add hA hB
  linarith

end OMA.R_oeis_a158361_R3_H2_R1
