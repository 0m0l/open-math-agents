-- Error-absorption idea: brief.txt, 2026-11-28T13:57 note (absorb_log_error).
-- Credit: @MBimrose
import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1

-- Formalizes the proof of C. M. Roney-Dougal and G. Tracey, *Subgroups of symmetric groups:
-- enumeration and asymptotic properties*, 2025, arXiv:2503.05416, Theorem 1, upper half:
-- the proof on p. 35 splits into Theorem 3 (at p = 2) and Proposition 8.7 (at eps = 1/16).
-- Reduction of step Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds.R1.H2.
--
-- Each H becomes its own step once this file is accepted. Proving both closes the upper half, and
-- with the separately merged lower half `..._R1.H1` this closes the whole target.
--
-- Faithfulness: on p. 35 the authors write "We shall prove the upper bound with
-- beta = gamma(2) + kappa_8(1/16). Let Q be tautological, let eps = 1/16 and let C be as in
-- Proposition 8.7. By Theorem 3, there are at most 2^(n^2/16+gamma(2) n log n) nilpotent
-- subgroups of S_n, so this certainly bounds the number of nilpotent subgroups of S_n with all
-- orbits of length less than C. We let g(n) = gamma(2) n log n. The result is now immediate from
-- Proposition 8.7." The two inputs are H1 = Theorem 3 at p = 2 (the nilpotent count) and
-- H2 = Proposition 8.7 at eps = 1/16 (the lifting from nilpotent subgroups of bounded-orbit
-- products to all subgroups, where the n^(3/2) error is produced, eq. (8.2)). The absorption
-- gamma n log n <= 3 gamma n^(3/2) (used for beta = kappa + 3 gamma) is proved here, not assumed.

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1_H2_R1

open Erdos1162

/-- [RoTr25, Theorem 3] at `p = 2`: the number of nilpotent subgroups of `S_n` is at most
`2 ^ (n^2/16 + gamma * n * logb 2 n)` for an absolute constant `gamma = gamma(2)`. -/
def H1 : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ ∀ n : ℕ, 1 < n →
    (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H} : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + γ * (n : ℝ) * Real.logb 2 (n : ℝ))

/-- [RoTr25, Proposition 8.7] at `eps = 1/16` with `Q` the tautological property, stated in the
paper's own form: it takes as an explicit HYPOTHESIS the bound `2 ^ (n^2/16 + gamma * n * logb 2 n)`
for nilpotent subgroups with all orbits of length less than the paper's constant `C` — here in the
equivalent form of a bound for ALL nilpotent subgroups, which is what Theorem 3 provides (H1) — and
concludes `|Sub(S_n)| <= 2 ^ (n^2/16 + gamma * n * logb 2 n + kappa_8 * n^(3/2))`.

Note this H does NOT assert the nilpotent count: it is an implication, so it is strictly weaker
than the target, and it does not use the target. -/
def H2 : Prop :=
  ∀ γ : ℝ, 0 ≤ γ →
    (∀ n : ℕ, 1 < n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H} : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + γ * (n : ℝ) * Real.logb 2 (n : ℝ))) →
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ n : ℕ, 1 < n →
      (f n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + γ * (n : ℝ) * Real.logb 2 (n : ℝ) +
        κ * (n : ℝ) ^ ((3 : ℝ) / 2))

/-- `logb 2 n <= 3 * sqrt n` for `n >= 1`: this is what turns the `gamma n log n` error of
Proposition 8.7 into the `n^(3/2)` error of the target. -/
theorem logb_two_le_three_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hn0.le _
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : (2 : ℝ) / 3 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have h1 : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    calc Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / (1 / 2 : ℝ) :=
          Real.log_le_rpow_div hn0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      _ = 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by ring
  have h2 : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := by simp [Real.logb]
  rw [h2, div_le_iff₀ hlog2]
  have h3 : (0 : ℝ) ≤ (3 * Real.log 2 - 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
    mul_nonneg (by linarith) hsqrt
  nlinarith [h1, h3]

/-- The paper's final step on p. 35: `beta = kappa + 3 * gamma`. -/
theorem main : H1 → H2 → OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1.H2 := by
  rintro ⟨γ, hγ, h3⟩ h87
  obtain ⟨κ, hκ, hlift⟩ := h87 γ hγ h3
  refine ⟨κ + 3 * γ, fun n hn => (hlift n hn).trans ?_⟩
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hn1 : (1 : ℕ) ≤ n := le_of_lt hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsplit : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one]
  have hlog := logb_two_le_three_sqrt hn1
  have hsqrt : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hn0.le _
  have hγn : (0 : ℝ) ≤ γ * (n : ℝ) := mul_nonneg hγ hn0.le
  have h1 : γ * (n : ℝ) * Real.logb 2 (n : ℝ) ≤
      γ * (n : ℝ) * (3 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_left hlog hγn
  have hnn : (0 : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  rw [hsplit]
  nlinarith [h1, hκ, hnn]

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1_H2_R1
