import OMAStatements.S_arxiv_1806_08497
import Mathlib

open Real OMA.S_arxiv_1806_08497

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_08497.main := by
  constructor
  · intro t l ht _ h
    have hq : 0 ≤ 1 - exp (-t) := by simpa using (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)))
    have hr : exp l * (1 - exp (-t)) < 1 := by
      by_cases hz : t = 0
      · simp [hz]
      · have hp : 0 < 1 - exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by grind))
        have hh := Real.exp_lt_exp.mpr (h.resolve_left hz)
        rw [exp_neg, exp_log hp, ← one_div] at hh
        exact (lt_div_iff₀ hp).mp hh
    have hs := (hasSum_geometric_of_lt_one (mul_nonneg (exp_pos l).le hq) hr).mul_left (exp l * exp (-t))
    have he : (1 + exp (t-l) - exp t)⁻¹ = exp l * exp (-t) * (1 - exp l * (1 - exp (-t)))⁻¹ := by
      apply inv_injective
      simp only [inv_inv, mul_inv_rev, exp_neg, exp_sub]
      field_simp
      <;> ring
    rw [he]
    apply hs.congr_fun
    intro k
    rw [show l * ((k:ℝ)+1) = (k:ℝ)*l+l by ring, exp_add, exp_nat_mul, mul_pow, law]
    ring
  · let q := 1 - exp (-2)
    have hp : 0 < q := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hq : q < 1 := by dsimp [q]; linarith [exp_pos (-2)]
    refine ⟨exp (-log q / 2), fun m => ⟨q^m, ?_, ?_⟩⟩
    · have hs := (hasSum_geometric_of_lt_one hp.le hq).mul_left (exp (-2) * q^m)
      have he : exp (-2) * q^m * (1-q)⁻¹ = q^m := by dsimp [q]; field_simp; ring
      rw [← he]
      apply hs.congr_fun
      intro k
      simp only [law, pow_add, q]; ring
    · change q^m ≤ exp _ * exp (-(-log q / 2) * ((m:ℝ)+1))
      rw [← Real.exp_log hp, ← Real.exp_nat_mul, Real.exp_log hp, ← exp_add]
      apply exp_le_exp.mpr
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m : 0 ≤ (m:ℝ)) (Real.log_neg hp hq).le]
