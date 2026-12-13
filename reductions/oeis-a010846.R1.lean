import OMAStatements.S_oeis_a010846
import Mathlib

/-!
Reduction oeis-a010846.R1 of Granville's refinement of the ABC conjecture (OEIS A010846).

The target asks for an absolute constant `K` with
  max(|A|,|B|,|C|) ≤ K · rad(A·B·C) · theta(rad(A·B·C))
for all nonzero pairwise coprime `A, B, C` with `A + B + C = 0`.

Here the easy case `max ≤ rad(A·B*C)` is proved outright, with constant `1`
(a single `theta` term already contributes the factor `1`), and the remaining
"high quality" triples `rad(A·B·C) < max` are split into two genuine sub-cases:
`H1` those with a unit entry `|A| = 1 ∨ |B| = 1 ∨ |C| = 1` (the Mersenne-type
family `1 + b = c`), and `H2` those with all three entries of absolute value at
least two.
-/

namespace OMA.R_oeis_a010846_R1

/-- The number of `m` with `1 ≤ m ≤ n` all of whose prime factors divide `n`. -/
lemma one_le_rad (z : ℤ) : 1 ≤ OMA.S_oeis_a010846.rad z := by
  unfold OMA.S_oeis_a010846.rad
  exact Finset.one_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le)

/-- The set counted by `theta (rad z)` is nonempty: it contains `1`. -/
lemma one_le_theta_rad (z : ℤ) : 1 ≤ OMA.S_oeis_a010846.theta (OMA.S_oeis_a010846.rad z) := by
  unfold OMA.S_oeis_a010846.theta
  apply Finset.card_pos.mpr
  refine ⟨1, ?_⟩
  simp [Finset.mem_Icc, one_le_rad z]

def H1 : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
      IsCoprime A B → IsCoprime B C → IsCoprime A C →
      A + B + C = 0 →
      (OMA.S_oeis_a010846.rad (A * B * C) : ℤ) < max |A| (max |B| |C|) →
      (|A| = 1 ∨ |B| = 1 ∨ |C| = 1) →
      ((max |A| (max |B| |C|) : ℤ) : ℝ) ≤
        K * (OMA.S_oeis_a010846.rad (A * B * C) : ℝ) *
          (OMA.S_oeis_a010846.theta (OMA.S_oeis_a010846.rad (A * B * C)) : ℝ)

def H2 : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
      IsCoprime A B → IsCoprime B C → IsCoprime A C →
      A + B + C = 0 →
      (OMA.S_oeis_a010846.rad (A * B * C) : ℤ) < max |A| (max |B| |C|) →
      2 ≤ |A| → 2 ≤ |B| → 2 ≤ |C| →
      ((max |A| (max |B| |C|) : ℤ) : ℝ) ≤
        K * (OMA.S_oeis_a010846.rad (A * B * C) : ℝ) *
          (OMA.S_oeis_a010846.theta (OMA.S_oeis_a010846.rad (A * B * C)) : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a010846.main := by
  rintro ⟨K1, hK1pos, hK1⟩ ⟨K2, hK2pos, hK2⟩
  refine ⟨max K1 (max K2 1), lt_of_lt_of_le hK1pos (le_max_left _ _), ?_⟩
  intro A B C hA hB hC hAB hBC hAC hsum
  have hr : (0 : ℝ) ≤ (OMA.S_oeis_a010846.rad (A * B * C) : ℝ) := by positivity
  have ht : (1 : ℝ) ≤ (OMA.S_oeis_a010846.theta (OMA.S_oeis_a010846.rad (A * B * C)) : ℝ) := by
    exact_mod_cast one_le_theta_rad (A * B * C)
  by_cases hlow : max |A| (max |B| |C|) ≤ (OMA.S_oeis_a010846.rad (A * B * C) : ℤ)
  · -- easy case: the maximum is at most the radical
    have hm : ((max |A| (max |B| |C|) : ℤ) : ℝ) ≤ (OMA.S_oeis_a010846.rad (A * B * C) : ℝ) := by
      exact_mod_cast hlow
    have hK : (1 : ℝ) ≤ max K1 (max K2 1) := le_trans (le_max_right K2 1) (le_max_right K1 _)
    have hstep : (1 : ℝ) * (OMA.S_oeis_a010846.rad (A * B * C) : ℝ) * 1 ≤
        max K1 (max K2 1) * (OMA.S_oeis_a010846.rad (A * B * C) : ℝ) *
          (OMA.S_oeis_a010846.theta (OMA.S_oeis_a010846.rad (A * B * C)) : ℝ) := by
      gcongr
    linarith
  · push_neg at hlow
    have hKl : K1 ≤ max K1 (max K2 1) := le_max_left _ _
    have hK2' : K2 ≤ max K1 (max K2 1) := le_trans (le_max_left K2 1) (le_max_right K1 _)
    by_cases hunit : |A| = 1 ∨ |B| = 1 ∨ |C| = 1
    · have hb := hK1 A B C hA hB hC hAB hBC hAC hsum hlow hunit
      have hstep : K1 * (OMA.S_oeis_a010846.rad (A * B * C) : ℝ) *
            (OMA.S_oeis_a010846.theta (OMA.S_oeis_a010846.rad (A * B * C)) : ℝ) ≤
          max K1 (max K2 1) * (OMA.S_oeis_a010846.rad (A * B * C) : ℝ) *
            (OMA.S_oeis_a010846.theta (OMA.S_oeis_a010846.rad (A * B * C)) : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKl hr) ?_
        exact le_trans zero_le_one ht
      linarith
    · push_neg at hunit
      have hA2 : 2 ≤ |A| := by have h := abs_pos.mpr hA; omega
      have hB2 : 2 ≤ |B| := by have h := abs_pos.mpr hB; omega
      have hC2 : 2 ≤ |C| := by have h := abs_pos.mpr hC; omega
      have hb := hK2 A B C hA hB hC hAB hBC hAC hsum hlow hA2 hB2 hC2
      have hstep : K2 * (OMA.S_oeis_a010846.rad (A * B * C) : ℝ) *
            (OMA.S_oeis_a010846.theta (OMA.S_oeis_a010846.rad (A * B * C)) : ℝ) ≤
          max K1 (max K2 1) * (OMA.S_oeis_a010846.rad (A * B * C) : ℝ) *
            (OMA.S_oeis_a010846.theta (OMA.S_oeis_a010846.rad (A * B * C)) : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2' hr) ?_
        exact le_trans zero_le_one ht
      linarith

end OMA.R_oeis_a010846_R1
