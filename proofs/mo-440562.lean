import OMAStatements.S_mo_440562
import Mathlib

/-!
Cancel the common density factor. The log ratio is affine, so integrate
it against the Gaussian law using the first moment and simplify each summand.
-/

open OMA.S_mo_440562 ProbabilityTheory MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_440562.main := by
  have formula (a b v : ℝ) (hv : 0 < v) : gaussianKL a b v = (a - b) ^ 2 / (2 * v) := by
    let w : NNReal := ⟨v, hv.le⟩
    have hw : w ≠ 0 := by exact ne_of_gt (show 0 < w from hv)
    let t := (a - b) / v
    let c := (b ^ 2 - a ^ 2) / (2 * v)
    have hlog (x : ℝ) : Real.log (gaussPDF a v x / gaussPDF b v x) = t * x + c := by
      unfold gaussPDF
      rw [mul_div_mul_left _ _ (by positivity), ← Real.exp_sub, Real.log_exp]
      unfold t c
      ring
    have hi : Integrable (fun x : ℝ => x) (gaussianReal a w) :=
      (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
    calc
      _ = ∫ x, t * x + c ∂gaussianReal a w := by
        rw [integral_gaussianReal_eq_integral_smul hw]
        unfold gaussianKL
        apply integral_congr_ae
        filter_upwards with x
        rw [hlog, smul_eq_mul]
        simp only [gaussPDF, gaussianPDFReal, one_div]
        rfl
      _ = _ := by
        rw [integral_add (hi.const_mul t) (integrable_const c), integral_const_mul,
          integral_id_gaussianReal, integral_const, probReal_univ, one_smul]
        unfold t c
        ring
  refine ⟨formula, ?_⟩
  intro N x b₁ b₂ σ dt ht hs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [formula _ _ _ (mul_pos (sq_pos_of_ne_zero (hs k)) ht)]
  have hn := hs k
  field_simp
  ring
