import OMAStatements.S_mo_461719
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_461719

private theorem shiftBound (z : ℂ) (δ : ℝ) (h : 0 < δ) (p : δ ≤ z.re) :
    ‖z⁻¹ - (z + δ)⁻¹‖ ≤ 2 * ((z + δ)⁻¹).re := by
  have a := p.trans (Complex.re_le_norm z)
  have u : 0 < ‖z‖ := h.trans_le a
  have v : 0 < ‖z + (δ : ℂ)‖ := by
    apply lt_of_lt_of_le _ (Complex.re_le_norm _)
    simp only [Complex.add_re,Complex.ofReal_re]
    linarith
  have e : z⁻¹ - (z + δ)⁻¹ = (δ : ℂ) / (z * (z + δ)) := by
    have hz := norm_pos_iff.mp u
    have hw := norm_pos_iff.mp v
    field_simp
    <;> ring
  rw [e,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,
    Complex.inv_re,Complex.normSq_eq_norm_sq,Complex.add_re,Complex.ofReal_re]
  have w := norm_add_le z (δ : ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h] at w
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left w h.le,mul_le_mul_of_nonneg_right p u.le,
    mul_le_mul_of_nonneg_left a h.le]

theorem OMA.solution : type_of% @OMA.S_mo_461719.main := by
  constructor
  · intro m
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, ← Complex.isPrimitiveRoot_I.zpow_eq_one_iff_dvd]
    constructor
    · intro h
      simpa using h 1 1
    · intro h z k
      rw [mul_zpow,← zpow_mul,mul_comm k, zpow_mul,h,one_zpow,one_mul]
  intro L t m C δ n z s B h p shifted err base
  let U := ∑ j, (z j)⁻¹
  let V := ∑ j, (z j + δ)⁻¹
  have hv : ‖V‖ ≤ 2 * B := by
    have q := norm_sub_le (D L (s + δ)) (D L (s + δ) - V)
    rw [sub_sub_cancel] at q
    change ‖D L (s + δ) - V‖ ≤ B at err
    linarith
  have diff : ‖U - V‖ ≤ 2 * V.re := by
    unfold U V
    rw [← Finset.sum_sub_distrib,Complex.re_sum,Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => shiftBound _ _ h (p i))
  change ‖D L s - U‖ ≤ B at base
  have a := norm_add_le (D L s - U) U
  have b := norm_add_le (U - V) V
  rw [sub_add_cancel] at a b
  linarith [Complex.re_le_norm V]
