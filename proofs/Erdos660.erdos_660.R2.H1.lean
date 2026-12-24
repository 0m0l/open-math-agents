import OMAReductions.R_Erdos660_erdos_660_R2
import Mathlib

/-!
# Proof of `Erdos660.erdos_660.R2.H1`

Bridge: given `ε > 0` pick `k` with `1/(k+1) < ε`, so `(1 - ε)(k+1) ≤ k`. Then
`k n ≤ 2 (k+1) D` gives `(1 - ε) (n/2) ≤ k n / (2 (k+1)) ≤ D`.
-/

open Filter in
open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos660_erdos_660_R2.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [h k] with n hn
  intro P hP hpoly
  have h1 := hn P hP hpoly
  generalize distinctDistances P = D at h1 ⊢
  have hR : (k : ℝ) * n ≤ 2 * ((k : ℝ) + 1) * D := by exact_mod_cast h1
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk0] at hk
    linarith
  have hk2 : (1 - ε) * ((k : ℝ) + 1) ≤ k := by nlinarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : (1 - ε) * ((k : ℝ) + 1) * n ≤ k * n := mul_le_mul_of_nonneg_right hk2 hn0
  by_contra hlt
  push_neg at hlt
  nlinarith [mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1))]
