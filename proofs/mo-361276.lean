import OMAStatements.S_mo_361276
import Mathlib

open Real

namespace OMA.P_mo_361276

/-- `c 0 = 0`, `c (k+1) = r (c k + 1)`: the exponent of `a⁻¹` after `k` steps. -/
noncomputable def c (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => r * (c r k + 1)

lemma c_nonneg {r : ℝ} (hr : 0 ≤ r) : ∀ k, 0 ≤ c r k
  | 0 => le_rfl
  | k + 1 => mul_nonneg hr (by linarith [c_nonneg hr k])

lemma iter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) (x : ℝ) (hx : 0 < x) :
    (fun y : ℝ => (y / a) ^ (1 / b))^[k] x = x ^ ((1 / b) ^ k) * a ^ (-c (1 / b) k) := by
  induction k with
  | zero => simp [c]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have h1 : 0 < x ^ ((1 / b) ^ k) := rpow_pos_of_pos hx _
    have h2 : 0 < a ^ (-c (1 / b) k) := rpow_pos_of_pos ha _
    have e : x ^ ((1 / b) ^ k) * a ^ (-c (1 / b) k) / a =
        x ^ ((1 / b) ^ k) * a ^ (-c (1 / b) k - 1) := by
      rw [rpow_sub ha, rpow_one]; ring
    rw [e, mul_rpow h1.le (rpow_pos_of_pos ha _).le, ← rpow_mul hx.le, ← rpow_mul ha.le]
    simp only [c, pow_succ]
    congr 2; ring

end OMA.P_mo_361276

open OMA.P_mo_361276 in
theorem OMA.solution : type_of% @OMA.S_mo_361276.main := by
  intro n hn
  -- a root `b ∈ (1, 2)` of `b^(n+1) - b^n - 1`
  have hcont : ContinuousOn (fun b : ℝ => b ^ (n + 1) - b ^ n - 1) (Set.Icc 1 2) := by fun_prop
  have h1 : (fun b : ℝ => b ^ (n + 1) - b ^ n - 1) 1 ≤ 0 := by simp
  have h2 : 0 ≤ (fun b : ℝ => b ^ (n + 1) - b ^ n - 1) 2 := by
    simp only [pow_succ]
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ := intermediate_value_Icc (by norm_num) hcont ⟨h1, h2⟩
  simp only at hb
  have hbpos : 0 < b := by linarith
  set r : ℝ := 1 / b with hr
  have hrpos : 0 < r := by positivity
  set C := c r n with hC
  have hC0 : 0 ≤ C := c_nonneg hrpos.le n
  set a : ℝ := b ^ (-(1 / (1 + C))) with ha
  have hapos : 0 < a := rpow_pos_of_pos hbpos _
  have haC : a ^ (1 + C) = 1 / b := by
    rw [ha, ← rpow_mul hbpos.le]
    have : -(1 / (1 + C)) * (1 + C) = -1 := by field_simp
    rw [this, rpow_neg_one, one_div]
  refine ⟨a, b, hapos, hbpos, hb, ?_, ?_, ?_⟩
  · intro x hx
    rw [mul_div_cancel_left₀ _ hapos.ne', one_div, rpow_rpow_inv hx.le hbpos.ne']
  · intro y hy
    rw [one_div, rpow_inv_rpow (div_pos hy hapos).le hbpos.ne']
    field_simp
  · intro x hx
    have hd := ((hasDerivAt_rpow_const (p := b) (Or.inl hx.ne')).const_mul a)
    refine hd.congr_deriv ?_
    rw [iter hapos hbpos n x hx, ← hr]
    -- exponent: `b - 1 = r ^ n`
    have hexp : b - 1 = r ^ n := by
      rw [hr, one_div_pow, eq_div_iff (pow_pos hbpos n).ne']
      have : b ^ (n + 1) = b ^ n * b := pow_succ _ _
      nlinarith
    -- constant: `a * b = a ^ (-C)`
    have hconst : a * b = a ^ (-C) := by
      rw [rpow_neg hapos.le]
      apply eq_inv_of_mul_eq_one_left
      have : a * b * a ^ C = a ^ (1 + C) * b := by
        rw [rpow_add hapos, rpow_one]; ring
      rw [this, haC]; field_simp
    rw [← hexp, ← hC, ← hconst]
    ring
