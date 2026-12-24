import OMAReductions.R_oeis_a158361_R3_H2_R1_H2_R1

/-!
Split the low block `p < d` with `d ^ 2 ≤ p ^ 3` of `H1` in
`oeis-a158361.R3.H2.R1.H2.R1` at the geometric midpoint `d ^ 4 = p ^ 5`:
the lower piece `d ^ 4 ≤ p ^ 5` and the upper piece `p ^ 5 < d ^ 4`.

The eventual constants `1/5` and `3/10` of `P.card * log 17` add to the
target coefficient `1/2`, recovering `OMA.R_oeis_a158361_R3_H2_R1_H2_R1.H1`.
-/

open Finset ArithmeticFunction
open scoped BigOperators

namespace OMA.R_oeis_a158361_R3_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
    let P := (Ioc X (2 * X)).filter Nat.Prime
    (-(((P.card : ℝ) * Real.log 17) / 5)) ≤
      ∑ p ∈ P, ∑ d ∈ (p ^ 4 + 16).divisors with
          1 < d ∧ p < d ∧ d ^ 2 ≤ p ^ 3 ∧ d ≤ p ^ 2 ∧ d ^ 4 ≤ p ^ 5,
        (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d

def H2 : Prop :=
  ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
    let P := (Ioc X (2 * X)).filter Nat.Prime
    (-(3 * ((P.card : ℝ) * Real.log 17) / 10)) ≤
      ∑ p ∈ P, ∑ d ∈ (p ^ 4 + 16).divisors with
          1 < d ∧ p < d ∧ d ^ 2 ≤ p ^ 3 ∧ d ≤ p ^ 2 ∧ p ^ 5 < d ^ 4,
        (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d

lemma sum_split (X : ℕ) :
    let P := (Ioc X (2 * X)).filter Nat.Prime
    (∑ p ∈ P, ∑ d ∈ (p ^ 4 + 16).divisors with
        1 < d ∧ p < d ∧ d ^ 2 ≤ p ^ 3 ∧ d ≤ p ^ 2,
        (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d) =
      (∑ p ∈ P, ∑ d ∈ (p ^ 4 + 16).divisors with
          1 < d ∧ p < d ∧ d ^ 2 ≤ p ^ 3 ∧ d ≤ p ^ 2 ∧ d ^ 4 ≤ p ^ 5,
        (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d) +
      (∑ p ∈ P, ∑ d ∈ (p ^ 4 + 16).divisors with
          1 < d ∧ p < d ∧ d ^ 2 ≤ p ^ 3 ∧ d ≤ p ^ 2 ∧ p ^ 5 < d ^ 4,
        (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d) := by
  intro P
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  let s := (p ^ 4 + 16).divisors
  let f : ℕ → ℝ := fun d =>
    (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d
  let t := s.filter (fun d => 1 < d ∧ p < d ∧ d ^ 2 ≤ p ^ 3 ∧ d ≤ p ^ 2)
  have hsum := sum_filter_add_sum_filter_not t (fun d => d ^ 4 ≤ p ^ 5) f
  have hleft :
      t.filter (fun d => d ^ 4 ≤ p ^ 5) =
        s.filter (fun d =>
          1 < d ∧ p < d ∧ d ^ 2 ≤ p ^ 3 ∧ d ≤ p ^ 2 ∧ d ^ 4 ≤ p ^ 5) := by
    ext d
    simp only [t, mem_filter]
    constructor
    · rintro ⟨⟨hds, hd1, hpd, hsq, hdp⟩, hcut⟩
      exact ⟨hds, hd1, hpd, hsq, hdp, hcut⟩
    · rintro ⟨hds, hd1, hpd, hsq, hdp, hcut⟩
      exact ⟨⟨hds, hd1, hpd, hsq, hdp⟩, hcut⟩
  have hright :
      t.filter (fun d => ¬ d ^ 4 ≤ p ^ 5) =
        s.filter (fun d =>
          1 < d ∧ p < d ∧ d ^ 2 ≤ p ^ 3 ∧ d ≤ p ^ 2 ∧ p ^ 5 < d ^ 4) := by
    ext d
    simp only [t, mem_filter]
    constructor
    · rintro ⟨⟨hds, hd1, hpd, hsq, hdp⟩, hnot⟩
      exact ⟨hds, hd1, hpd, hsq, hdp, Nat.not_le.mp hnot⟩
    · rintro ⟨hds, hd1, hpd, hsq, hdp, hlt⟩
      exact ⟨⟨hds, hd1, hpd, hsq, hdp⟩, Nat.not_le.mpr hlt⟩
  rw [hleft, hright] at hsum
  exact hsum.symm

theorem main : H1 → H2 → OMA.R_oeis_a158361_R3_H2_R1_H2_R1.H1 := by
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

end OMA.R_oeis_a158361_R3_H2_R1_H2_R1_H1_R1
