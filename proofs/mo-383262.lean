import OMAStatements.S_mo_383262
import Mathlib

namespace OMA.P383262

open Finset

/-- `u z = sqrt |z|`. -/
noncomputable def u (z : ℂ) : ℝ := Real.sqrt ‖z‖
/-- Real part of `z / sqrt |z|` (zero for `z = 0`). -/
noncomputable def X (z : ℂ) : ℝ := z.re / u z
/-- Imaginary part of `z / sqrt |z|` (zero for `z = 0`). -/
noncomputable def Y (z : ℂ) : ℝ := z.im / u z

lemma norm_sq' (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- Key pointwise bound: `|a| + |b| - |a + b| <= u a u b - (X a X b + Y a Y b)`. -/
lemma key (a b : ℂ) : ‖a‖ + ‖b‖ - ‖a + b‖ ≤ u a * u b - (X a * X b + Y a * Y b) := by
  by_cases ha : a = 0
  · subst ha; simp [u, X, Y]
  by_cases hb : b = 0
  · subst hb; simp [u, X, Y]
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  set x := u a with hx
  set y := u b with hy
  have hx0 : 0 < x := Real.sqrt_pos.mpr hna
  have hy0 : 0 < y := Real.sqrt_pos.mpr hnb
  have hxa : x ^ 2 = ‖a‖ := Real.sq_sqrt hna.le
  have hyb : y ^ 2 = ‖b‖ := Real.sq_sqrt hnb.le
  set d := a.re * b.re + a.im * b.im with hd
  have hXY : X a * X b + Y a * Y b = d / (x * y) := by
    simp only [X, Y, ← hx, ← hy, hd]; field_simp
  rw [hXY]
  set m := x * y with hm
  have hm0 : 0 < m := mul_pos hx0 hy0
  set D := d / m with hD
  have hdD : d = m * D := by rw [hD]; field_simp
  have hab : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * d := by
    rw [norm_sq', norm_sq', norm_sq', Complex.add_re, Complex.add_im, hd]; ring
  have hcs : d ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_sq', norm_sq', hd]; nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
  have hm4 : ‖a‖ ^ 2 * ‖b‖ ^ 2 = m ^ 4 := by rw [← hxa, ← hyb, hm]; ring
  have hDm : D ^ 2 ≤ m ^ 2 := by
    rw [hdD, hm4] at hcs
    have : m ^ 2 * (m ^ 2 - D ^ 2) ≥ 0 := by nlinarith
    have h2 : 0 < m ^ 2 := by positivity
    nlinarith [(mul_nonneg_iff_of_pos_left h2).mp this]
  have hD1 : D ≤ m := by nlinarith [sq_nonneg (D - m), sq_nonneg (D + m)]
  have hD2 : -m ≤ D := by nlinarith [sq_nonneg (D - m), sq_nonneg (D + m)]
  have hS : 2 * m ≤ x ^ 2 + y ^ 2 := by rw [hm]; nlinarith [sq_nonneg (x - y)]
  have hab' : ‖a + b‖ ^ 2 = (x ^ 2 + y ^ 2) ^ 2 - 2 * m * (m - D) := by
    rw [hab, ← hxa, ← hyb, hdD, hm]; ring
  have hprod : 0 ≤ (m - D) * (2 * (x ^ 2 + y ^ 2) - 3 * m + D) := by
    apply mul_nonneg <;> linarith
  have hn0 : 0 ≤ ‖a + b‖ := norm_nonneg _
  rw [← hxa, ← hyb]
  nlinarith [sq_nonneg (‖a + b‖ - (x ^ 2 + y ^ 2 - m + D))]

lemma solution_aux (n : ℕ) (a : Fin n → ℂ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) :
    ∑ i, p i * ‖a i‖ ≤ ∑ i, ∑ j, ‖a i + a j‖ * (p i * p j) := by
  set A := ∑ i, p i * ‖a i‖ with hA
  -- the trivial part: sum of (|a_i| + |a_j|) p_i p_j equals 2 A
  have htriv : ∑ i, ∑ j, (‖a i‖ + ‖a j‖) * (p i * p j) = 2 * A := by
    have e1 : ∑ i, ∑ j, (‖a i‖ + ‖a j‖) * (p i * p j)
        = (∑ i, p i * ‖a i‖) * (∑ j, p j) + (∑ i, p i) * (∑ j, p j * ‖a j‖) := by
      rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [e1, h1, hA]; ring
  -- the kernel part
  have hker : ∑ i, ∑ j, (‖a i‖ + ‖a j‖ - ‖a i + a j‖) * (p i * p j)
      ≤ ∑ i, ∑ j, (u (a i) * u (a j) - (X (a i) * X (a j) + Y (a i) * Y (a j))) * (p i * p j) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_right (key _ _) (mul_nonneg (hp i) (hp j))
  have hexp : ∑ i, ∑ j, (u (a i) * u (a j) - (X (a i) * X (a j) + Y (a i) * Y (a j))) * (p i * p j)
      = (∑ i, p i * u (a i)) * (∑ j, p j * u (a j))
        - ((∑ i, p i * X (a i)) * (∑ j, p j * X (a j))
          + (∑ i, p i * Y (a i)) * (∑ j, p j * Y (a j))) := by
    rw [sum_mul_sum, sum_mul_sum, sum_mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  have hcs : (∑ i, p i * u (a i)) ^ 2 ≤ (∑ i, p i) * ∑ i, p i * ‖a i‖ := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro i _; exact hp i
    · intro i _; exact mul_nonneg (hp i) (norm_nonneg _)
    · intro i _
      have : u (a i) ^ 2 = ‖a i‖ := Real.sq_sqrt (norm_nonneg _)
      rw [mul_pow, this]; nlinarith [hp i, norm_nonneg (a i)]
  rw [h1, one_mul, ← hA] at hcs
  have hsplit : ∑ i, ∑ j, ‖a i + a j‖ * (p i * p j)
      = ∑ i, ∑ j, (‖a i‖ + ‖a j‖) * (p i * p j)
        - ∑ i, ∑ j, (‖a i‖ + ‖a j‖ - ‖a i + a j‖) * (p i * p j) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit, htriv]
  rw [hexp] at hker
  nlinarith [sq_nonneg (∑ i, p i * X (a i)), sq_nonneg (∑ i, p i * Y (a i))]

end OMA.P383262

theorem OMA.solution : type_of% @OMA.S_mo_383262.main :=
  OMA.P383262.solution_aux
