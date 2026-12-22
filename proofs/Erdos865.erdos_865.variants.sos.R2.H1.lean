import OMAReductions.R_Erdos865_erdos_865_variants_sos_R2
import Mathlib

open Finset Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos865_erdos_865_variants_sos_R2.H1 := by
  intro hcore k hk
  have hcD : (1 / 2 * (1 + ∑ r ∈ Icc 1 (k - 2), (1 / 4 : ℝ) ^ r)) * (2 * 4 ^ (k - 2)) =
      ((4 ^ (k - 2) + ∑ r ∈ Icc 1 (k - 2), 4 ^ (k - 2 - r) : ℕ) : ℝ) := by
    push_cast
    rw [show ∑ r ∈ Icc 1 (k - 2), (4 : ℝ) ^ (k - 2 - r) = (∑ r ∈ Icc 1 (k - 2), (1 / 4 : ℝ) ^ r) * 4 ^ (k - 2) by
      rw [sum_mul]
      refine sum_congr rfl fun r hr => ?_
      rw [one_div, inv_pow, pow_sub₀ _ (by norm_num) (mem_Icc.1 hr).2, mul_comm]]
    ring
  have hc0 : (0 : ℝ) ≤ 1 / 2 * (1 + ∑ r ∈ Icc 1 (k - 2), (1 / 4 : ℝ) ^ r) := by positivity
  generalize (1 / 2 * (1 + ∑ r ∈ Icc 1 (k - 2), (1 / 4 : ℝ) ^ r)) = c at hcD hc0 ⊢
  rw [Asymptotics.IsEquivalent, isLittleO_iff]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  have hj0 : (0 : ℝ) < j := lt_trans (by positivity) hj
  obtain ⟨N₀, hN₀⟩ := hcore k hk j (Nat.cast_pos.1 hj0)
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  have hD : (0 : ℝ) < 2 * 4 ^ (k - 2) := by positivity
  have h1R : (j : ℝ) * (2 * 4 ^ (k - 2) * Erdos865.f N k) ≤
      (j + 1) * (((4 ^ (k - 2) + ∑ r ∈ Icc 1 (k - 2), 4 ^ (k - 2 - r) : ℕ) : ℝ) * N) := by
    exact_mod_cast h1
  have h2R : ((j : ℝ) - 1) * (((4 ^ (k - 2) + ∑ r ∈ Icc 1 (k - 2), 4 ^ (k - 2 - r) : ℕ) : ℝ) * N) ≤
      j * (2 * 4 ^ (k - 2) * Erdos865.f N k) := by
    rw [← Nat.cast_pred (Nat.cast_pos.1 hj0)]
    exact_mod_cast h2
  rw [← hcD] at h1R h2R
  have a1 : (j : ℝ) * Erdos865.f N k ≤ (j + 1) * (c * N) :=
    le_of_mul_le_mul_left (by linarith) hD
  have a2 : ((j : ℝ) - 1) * (c * N) ≤ j * Erdos865.f N k :=
    le_of_mul_le_mul_left (by linarith) hD
  have hcN : 0 ≤ c * N := by positivity
  have e : 1 ≤ ε * j := by rw [div_lt_iff₀ hε] at hj; linarith
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg hcN, abs_le]
  constructor <;> nlinarith [mul_nonneg hcN (sub_nonneg.2 e)]
