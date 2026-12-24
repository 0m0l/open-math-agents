import OMAStatements.S_arxiv_2109_05647
import Mathlib

-- Credit: @pankajarm

namespace OMA.P_arxiv_2109_05647

open OMA.S_arxiv_2109_05647

lemma lip (α : ℝ) (hα : 0 < α) (x : ℝ) (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 2) :
    |x ^ (-α) - 1| ≤ α * (1 / 2 : ℝ) ^ (-α - 1) * |x - 1| := by
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y : ℝ => y ^ (-α)) (f' := fun y : ℝ => -α * y ^ (-α - 1))
    (C := α * (1 / 2 : ℝ) ^ (-α - 1)) (s := Set.Icc (1 / 2 : ℝ) 2) (x := 1) (y := x)
    (fun y hy => by
      have hy0 : y ≠ 0 := by linarith [hy.1]
      exact (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hy0)).hasDerivWithinAt)
    (fun y hy => by
      have hy0 : 0 < y := by linarith [hy.1]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hα,
        abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
      apply mul_le_mul_of_nonneg_left _ hα.le
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hy.1 (by linarith))
    (convex_Icc _ _) ⟨by norm_num, by norm_num⟩ ⟨hx1, hx2⟩
  simpa [Real.norm_eq_abs] using key

end OMA.P_arxiv_2109_05647

open OMA.S_arxiv_2109_05647 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_05647.main := by
  intro N s hN hs0 hs1
  set α : ℝ := ((N : ℝ) - 2 * s) / 2 with hαdef
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hα : 0 < α := by rw [hαdef]; linarith
  set c := rieszConstant N s
  set K := α * (1 / 2 : ℝ) ^ (-α - 1)
  have hK : 0 ≤ K := mul_nonneg hα.le (Real.rpow_nonneg (by norm_num) _)
  refine ⟨|c| * K * 3 + 1, by positivity, ?_⟩
  intro M t t' hM ht htt ω ω' hω hω'
  have ht0 : 0 < t := by linarith
  set a : ℝ := inner ℝ ω ω'
  have ha : |a| ≤ 1 := by
    have := abs_real_inner_le_norm ω ω'
    rw [hω, hω'] at this; simpa using this
  set δ := Real.exp (t - t')
  have hδpos : 0 < δ := Real.exp_pos _
  have hδ : δ ≤ t ^ (-M) := by
    rw [Real.rpow_def_of_pos ht0]
    apply Real.exp_le_exp.mpr
    nlinarith
  have htM : t ^ (-M) ≤ 1 / 8 := by
    have h1 : t ^ (-M) ≤ t ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    have : t⁻¹ ≤ 1 / 8 := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
    linarith
  have hδ8 : δ ≤ 1 / 8 := le_trans hδ htM
  set b := 1 + Real.exp (2 * (t - t')) - 2 * Real.exp (t - t') * a
  have hb : b = 1 + δ ^ 2 - 2 * δ * a := by
    simp only [b, δ]; rw [sq, ← Real.exp_add]; ring_nf
  have ha1 := abs_le.mp ha
  have hb1 : |b - 1| ≤ 3 * δ := by
    rw [hb, abs_le]; constructor <;> nlinarith
  have hbl : 1 / 2 ≤ b := by rw [abs_le] at hb1; linarith
  have hbu : b ≤ 2 := by rw [abs_le] at hb1; linarith
  have hbpos : 0 < b := by linarith
  have hkern : kernel N s (t - t') a = c * b ^ (-α) := by
    simp only [kernel, c, b, α]
    rw [Real.rpow_neg hbpos.le, div_eq_mul_inv]
  rw [hkern]
  have e : c * b ^ (-α) - c = c * (b ^ (-α) - 1) := by ring
  rw [e, abs_mul]
  have hl := OMA.P_arxiv_2109_05647.lip α hα b hbl hbu
  have htpos : 0 ≤ t ^ (-M) := Real.rpow_nonneg ht0.le _
  calc |c| * |b ^ (-α) - 1| ≤ |c| * (K * (3 * δ)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact hl.trans (mul_le_mul_of_nonneg_left hb1 hK)
    _ ≤ |c| * (K * (3 * t ^ (-M))) := by gcongr
    _ ≤ (|c| * K * 3 + 1) * t ^ (-M) := by nlinarith [abs_nonneg c]
