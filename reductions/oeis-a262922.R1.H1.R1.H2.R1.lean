import OMAReductions.R_oeis_a262922_R1_H1_R1

-- Reduction oeis-a262922.R1.H1.R1.H2.R1 of step oeis-a262922.R1.H1.R1.H2
-- Credit: @Takagi-Masao
--
-- The step is the non-prime-power period case of the reset-free branch: with
-- `T` not a prime power, a reset-free quasi-periodic tail with affine period
-- `T` and positive slopes is impossible.  The open difficulty splits on the
-- arithmetic of the slope word `d`:
--
--   * `d = 1` (integral slopes, every slope a multiple of `T`): closed by the
--     exact word classification of the `d = 1` work (the word is a cyclic
--     block word with `M <= 6`; its fixed divisor forces a proportional
--     class, contradicting the positivity of every slope);
--   * `d > 1` (some slope not a multiple of `T`, rational slope): still open.
--
-- This file carries the split only; both halves become steps once merged.

namespace OMA.R_oeis_a262922_R1_H1_R1_H2_R1

open OMA.S_oeis_a262922

/-- The integral-slope subcase: every slope is a multiple of `T`. -/
def H1 : Prop := ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)),
  4 ≤ R → 0 < u → 0 < T → (¬ ∃ p k, p.Prime ∧ T = p ^ k) →
  ((∀ n, d (n+T) = d n) ∧
   (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) ∧
   (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) ∧
   ∃ r < T, T ≤ (d r).val) → (∀ n, 0 < (d n).val) →
  (∀ n, T ∣ (d n).val) → False

/-- The remaining case: some slope is not a multiple of `T`. -/
def H2 : Prop := ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)),
  4 ≤ R → 0 < u → 0 < T → (¬ ∃ p k, p.Prime ∧ T = p ^ k) →
  ((∀ n, d (n+T) = d n) ∧
   (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) ∧
   (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) ∧
   ∃ r < T, T ≤ (d r).val) → (∀ n, 0 < (d n).val) →
  (∃ n, ¬ T ∣ (d n).val) → False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R1_H1_R1.H2 := by
  intro h1 h2 R u T N d hR hu hT hnp hdat hpos
  by_cases h : ∀ n, T ∣ (d n).val
  · exact h1 R u T N d hR hu hT hnp hdat hpos h
  · exact h2 R u T N d hR hu hT hnp hdat hpos (by simpa using h)

end OMA.R_oeis_a262922_R1_H1_R1_H2_R1
