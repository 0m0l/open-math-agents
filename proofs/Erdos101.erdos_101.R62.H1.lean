import OMAReductions.R_Erdos101_erdos_101_R62
import Mathlib

/-!
# Erdos101.erdos_101.R62.H1: angle bisectors, the incenter and the excenter cross-ratio

With `a, b, c` the side lengths, `D_A = (b B + c C) / (b + c)` and
`I = (a A + b B + c C) / (a + b + c)`, so the three cevian descriptions of `I` agree and the area
splitting is a polynomial identity. The strict triangle inequality is Cauchy-Schwarz with a nonzero
cross product. Distances along the line `A D_A` are `|t - s| * dist A D_A`.
-/

namespace OMA.R62H1Proof

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma pt_eq {X Y : EuclideanSpace ℝ (Fin 2)} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma dist2 (X Y : EuclideanSpace ℝ (Fin 2)) :
    dist X Y = Real.sqrt ((X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma dsq (X Y : EuclideanSpace ℝ (Fin 2)) : dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [dist2, Real.sq_sqrt (by positivity)]

end OMA.R62H1Proof

open OMA.R62H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R62.H1 := by
  intro S B hB A B₀ C hdet a b c D_A D_B D_C I I_A
  have hBC : B₀ ≠ C := by intro h; apply hdet; rw [h]; ring
  have hCA : C ≠ A := by intro h; apply hdet; rw [h]; ring
  have hAB : A ≠ B₀ := by intro h; apply hdet; rw [h]; ring
  have ha : 0 < a := dist_pos.mpr hBC
  have hb : 0 < b := dist_pos.mpr hCA
  have hc : 0 < c := dist_pos.mpr hAB
  have ha2 : a ^ 2 = (B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2 := dsq B₀ C
  have hb2 : b ^ 2 = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := dsq C A
  have hc2 : c ^ 2 = (A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2 := dsq A B₀
  have hlag : ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1)) ^ 2 +
      ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ^ 2 = (b * c) ^ 2 := by
    rw [mul_pow, hb2, hc2]; ring
  have hcr : 0 < ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hdet))
  have hdl := abs_lt_of_sq_lt_sq'
    (by linarith : ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1)) ^ 2 < (b * c) ^ 2)
    (mul_pos hb hc).le
  have ha2' : a ^ 2 = b ^ 2 + c ^ 2 -
      2 * ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1)) := by
    rw [ha2, hb2, hc2]; ring
  have h1 : a < b + c :=
    (abs_lt_of_sq_lt_sq' (by nlinarith [hdl.1]) (by linarith)).2
  have hbc : b + c ≠ 0 := by linarith
  have hca : c + a ≠ 0 := by linarith
  have hab : a + b ≠ 0 := by linarith
  have hs : a + b + c ≠ 0 := by linarith
  have hx : b + c - a ≠ 0 := by linarith
  have e4 : I = AffineMap.lineMap B₀ D_B ((c + a) / (a + b + c)) := by
    apply pt_eq <;> simp only [I, D_A, D_B, lm] <;> field_simp <;> ring
  have e5 : I = AffineMap.lineMap C D_C ((a + b) / (a + b + c)) := by
    apply pt_eq <;> simp only [I, D_A, D_C, lm] <;> field_simp <;> ring
  refine ⟨h1, ?_, ?_, e4, e5, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [D_A]
    rw [dist_left_lineMap, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hc.le (by linarith)),
      show (1 : ℝ) - c / (b + c) = b / (b + c) by field_simp; ring,
      abs_of_nonneg (div_nonneg hb.le (by linarith))]
    field_simp
  · simp only [D_A, lm]
    generalize hkd : c / (b + c) = k
    have hk : k * (b + c) = c := by rw [← hkd]; field_simp
    linear_combination ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1) - b * c) * hk -
      b * (1 - k) * hc2 + c * k * hb2
  · simp only [I, D_A, lm]; field_simp; ring
  · simp only [I, D_A, lm]; field_simp; ring
  · simp only [I, D_A, lm]; field_simp; ring
  · simp only [I, I_A]
    rw [dist_left_lineMap, dist_right_lineMap, dist_lineMap_right, dist_left_lineMap]
    simp only [Real.norm_eq_abs]
    have key : (b + c) / (a + b + c) * (1 - (b + c) / (b + c - a)) =
        -((1 - (b + c) / (a + b + c)) * ((b + c) / (b + c - a))) := by
      field_simp; ring
    have hh : |(b + c) / (a + b + c)| * |1 - (b + c) / (b + c - a)| =
        |1 - (b + c) / (a + b + c)| * |(b + c) / (b + c - a)| := by
      rw [← abs_mul, ← abs_mul, key, abs_neg]
    linear_combination (dist A D_A) ^ 2 * hh
  · intro L₁ _ L₂ _ L₃ _ hA1 hD1 hB2 hD2 hC3 hD3
    refine ⟨AffineMap.lineMap_mem _ hA1 hD1, ?_, ?_, AffineMap.lineMap_mem _ hA1 hD1⟩
    · rw [e4]; exact AffineMap.lineMap_mem _ hB2 hD2
    · rw [e5]; exact AffineMap.lineMap_mem _ hC3 hD3
