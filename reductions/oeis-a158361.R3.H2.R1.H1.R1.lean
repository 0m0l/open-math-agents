import OMAReductions.R_oeis_a158361_R3_H2_R1

/-!
Split the small-divisor block `1 < d ≤ p` of `H1` in `oeis-a158361.R3.H2.R1`
at the natural hyperbola cutoff `d ^ 2 = p`: the lower block `d ^ 2 ≤ p`
and the upper block `p < d ^ 2` with `d ≤ p`.

The eventual constants `11/100` and `7/50` of `P.card * log 17` add to the
target coefficient `1/4`, recovering `OMA.R_oeis_a158361_R3_H2_R1.H1`.
-/

open Finset ArithmeticFunction
open scoped BigOperators

namespace OMA.R_oeis_a158361_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
    let P := (Ioc X (2 * X)).filter Nat.Prime
    (-(11 * ((P.card : ℝ) * Real.log 17) / 100)) ≤
      ∑ p ∈ P, ∑ d ∈ (p ^ 4 + 16).divisors with
          1 < d ∧ d ^ 2 ≤ p,
        (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d

def H2 : Prop :=
  ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
    let P := (Ioc X (2 * X)).filter Nat.Prime
    (-(7 * ((P.card : ℝ) * Real.log 17) / 50)) ≤
      ∑ p ∈ P, ∑ d ∈ (p ^ 4 + 16).divisors with
          1 < d ∧ p < d ^ 2 ∧ d ≤ p,
        (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d

lemma sum_split (X : ℕ) :
    let P := (Ioc X (2 * X)).filter Nat.Prime
    (∑ p ∈ P, ∑ d ∈ (p ^ 4 + 16).divisors with 1 < d ∧ d ≤ p,
        (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d) =
      (∑ p ∈ P, ∑ d ∈ (p ^ 4 + 16).divisors with 1 < d ∧ d ^ 2 ≤ p,
        (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d) +
      (∑ p ∈ P, ∑ d ∈ (p ^ 4 + 16).divisors with 1 < d ∧ p < d ^ 2 ∧ d ≤ p,
        (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d) := by
  intro P
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  let s := (p ^ 4 + 16).divisors
  let f : ℕ → ℝ := fun d =>
    (moebius ((p ^ 4 + 16) / d) : ℝ) * Real.log d
  let t := s.filter (fun d => 1 < d ∧ d ≤ p)
  have hsum := sum_filter_add_sum_filter_not t (fun d => d ^ 2 ≤ p) f
  have hleft :
      t.filter (fun d => d ^ 2 ≤ p) =
        s.filter (fun d => 1 < d ∧ d ^ 2 ≤ p) := by
    ext d
    simp only [t, mem_filter]
    constructor
    · rintro ⟨⟨hds, hd1, hdp⟩, hsq⟩
      exact ⟨hds, hd1, hsq⟩
    · rintro ⟨hds, hd1, hsq⟩
      have hdpos : 0 < d := by omega
      have hle_sq : d ≤ d ^ 2 := by
        calc d = d ^ 1 := (pow_one d).symm
             _ ≤ d ^ 2 := Nat.pow_le_pow_right hdpos (by norm_num)
      exact ⟨⟨hds, hd1, le_trans hle_sq hsq⟩, hsq⟩
  have hright :
      t.filter (fun d => ¬ d ^ 2 ≤ p) =
        s.filter (fun d => 1 < d ∧ p < d ^ 2 ∧ d ≤ p) := by
    ext d
    simp only [t, mem_filter]
    constructor
    · rintro ⟨⟨hds, hd1, hdp⟩, hnot⟩
      exact ⟨hds, hd1, Nat.not_le.mp hnot, hdp⟩
    · rintro ⟨hds, hd1, hlt, hdp⟩
      exact ⟨⟨hds, hd1, hdp⟩, Nat.not_le.mpr hlt⟩
  rw [hleft, hright] at hsum
  exact hsum.symm

theorem main : H1 → H2 → OMA.R_oeis_a158361_R3_H2_R1.H1 := by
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

end OMA.R_oeis_a158361_R3_H2_R1_H1_R1
