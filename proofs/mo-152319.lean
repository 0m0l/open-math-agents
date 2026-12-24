import OMAStatements.S_mo_152319
import Mathlib

namespace Mo152319

open intervalIntegral

lemma I0 (p c1 c0 d : ℝ) (hp : 0 < p) (hd : 0 ≤ d) :
    ∫ t in (0:ℝ)..d, t ^ p * (c1 * t + c0)
      = c1 * (d ^ (p + 1 + 1) / (p + 1 + 1)) + c0 * (d ^ (p + 1) / (p + 1)) := by
  have hcongr : ∫ t in (0:ℝ)..d, t ^ p * (c1 * t + c0)
      = ∫ t in (0:ℝ)..d, (c1 * t ^ (p + 1) + c0 * t ^ p) := by
    apply integral_congr
    intro t ht
    rw [Set.uIcc_of_le hd] at ht
    simp only
    rw [Real.rpow_add_one' ht.1 (by linarith)]
    ring
  rw [hcongr, integral_add, integral_const_mul, integral_const_mul,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    simp
  · exact (intervalIntegrable_rpow' (by linarith)).const_mul c1
  · exact (intervalIntegrable_rpow' (by linarith)).const_mul c0

lemma I1 (p a b x y : ℝ) (hp : 0 < p) (hyx : y ≤ x) :
    ∫ s in y..x, (s - y) ^ p * (b * s + a * y)
      = b * ((x - y) ^ (p + 1 + 1) / (p + 1 + 1)) + (a + b) * y * ((x - y) ^ (p + 1) / (p + 1)) := by
  have h := integral_comp_sub_right (a := y) (b := x)
    (fun t : ℝ => t ^ p * (b * t + (a + b) * y)) y
  rw [sub_self, I0 p b ((a + b) * y) (x - y) hp (by linarith)] at h
  rw [← h]
  congr 1
  ext s
  ring

lemma I2 (p a b x y : ℝ) (hp : 0 < p) (hyx : y ≤ x) :
    ∫ s in y..x, (x - s) ^ p * (b * x + a * s)
      = -a * ((x - y) ^ (p + 1 + 1) / (p + 1 + 1)) + (a + b) * x * ((x - y) ^ (p + 1) / (p + 1)) := by
  have h := integral_comp_sub_left (a := y) (b := x)
    (fun t : ℝ => t ^ p * (-a * t + (a + b) * x)) x
  rw [sub_self, I0 p (-a) ((a + b) * x) (x - y) hp (by linarith)] at h
  rw [← h]
  congr 1
  ext s
  ring

end Mo152319

theorem OMA.solution : type_of% @OMA.S_mo_152319.main := by
  intro a b ha hb
  have hp : 0 < a + b - 1 := by linarith
  refine ⟨fun x y => (x - y) ^ (a + b - 1) * (b * x + a * y), ?_, ?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    have h1 : ContDiff ℝ 1 (fun t : ℝ => t ^ (a + b - 1)) := by
      have := Real.contDiff_rpow_const_of_le (p := a + b - 1) (n := 1) (by norm_num; linarith)
      exact_mod_cast this
    have h2 : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.1 - q.2) := contDiff_fst.sub contDiff_snd
    exact (h1.comp h2).mul (by fun_prop)
  · intro x _ _
    simp only [sub_self]
    rw [Real.zero_rpow (by linarith)]
    ring
  · intro x y hy hyx hx
    simp only
    rw [Mo152319.I1 _ a b x y hp hyx, Mo152319.I2 _ a b x y hp hyx]
    rcases eq_or_lt_of_le hyx with h | h
    · subst h
      simp only [sub_self]
      rw [Real.zero_rpow (by linarith)]
      simp
    · have hd : 0 < x - y := by linarith
      rw [Real.rpow_add_one hd.ne', Real.rpow_add_one hd.ne']
      have e1 : a + b - 1 + 1 + 1 ≠ 0 := by linarith
      have e2 : a + b - 1 + 1 ≠ 0 := by linarith
      field_simp
      ring
  · rintro ⟨C, hC⟩
    have h1 := hC 1 0 le_rfl zero_le_one le_rfl
    have h2 := hC 1 (1 / 2) (by norm_num) (by norm_num) le_rfl
    simp only [sub_zero, Real.one_rpow, mul_zero, add_zero, mul_one, one_mul] at h1
    have hpos : (0:ℝ) < (1 - 1 / 2 : ℝ) ^ (a + b - 1) := Real.rpow_pos_of_pos (by norm_num) _
    rw [← h1] at h2
    have h3 : (1 - 1 / 2 : ℝ) ^ (a + b - 1) * (a * (1 / 2)) = 0 := by linarith
    have h4 : 0 < (1 - 1 / 2 : ℝ) ^ (a + b - 1) * (a * (1 / 2)) :=
      mul_pos hpos (by linarith)
    linarith
