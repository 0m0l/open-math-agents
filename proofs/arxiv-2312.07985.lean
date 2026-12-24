import OMAStatements.S_arxiv_2312_07985
import Mathlib

open MeasureTheory OMA.S_arxiv_2312_07985

lemma oma2312_int {n : ℕ} (g : (Fin n → ℝ) → ℂ) (k : ℕ) (x ξ : Fin n → ℝ) (τ : ℝ) (hτ : τ ≠ 0) :
    (∫ t : ℝ, t ^ k • g (x + t • (τ • ξ))) =
      (|τ⁻¹| * (τ⁻¹) ^ k) • ∫ t : ℝ, t ^ k • g (x + t • ξ) := by
  have h := Measure.integral_comp_mul_left (fun s : ℝ => (τ⁻¹ * s) ^ k • g (x + s • ξ)) τ
  have e : (fun t : ℝ => t ^ k • g (x + t • (τ • ξ))) =
      fun t : ℝ => (τ⁻¹ * (τ * t)) ^ k • g (x + (τ * t) • ξ) := by
    funext t
    rw [← mul_assoc, inv_mul_cancel₀ hτ, one_mul, smul_smul, mul_comm t τ]
  rw [e, h, mul_smul]
  congr 1
  simp_rw [mul_pow, mul_smul]
  rw [integral_smul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_07985.main := by
  intro n m k f x ξ hξ τ hτ
  unfold momentumRay
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := oma2312_int (fun y => f.coeff y i) k x ξ τ hτ
  try simp only at hi
  rw [hi, smul_smul, smul_smul]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    zpow_sub₀ hτ, zpow_natCast, zpow_natCast, abs_inv]
  have ha : |τ| ≠ 0 := abs_ne_zero.2 hτ
  have hk : τ ^ k ≠ 0 := pow_ne_zero k hτ
  rw [inv_pow]
  field_simp
