import OMAStatements.S_mo_454340
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Tactic.LinearCombination

open UpperHalfPlane Matrix

namespace Displacement

private lemma bound (g : GL (Fin 2) ℝ) (hg : g.det.val = 1)
    (z : UpperHalfPlane) {M : ℝ} (h : dist (g • z) z ≤ M) :
    ‖num g z - (z : ℂ) * denom g z‖ ≤ 2 * Real.sinh (M / 2) * z.im := by
  have hd := denom_ne_zero g z
  have hn := norm_pos_iff.mpr hd
  have hs : Real.sinh (dist (g • z) z / 2) ≤ Real.sinh (M / 2) :=
    Real.sinh_le_sinh.mpr (div_le_div_of_nonneg_right h (by norm_num))
  rw [sinh_half_dist, im_smul_eq_div_normSq, hg, abs_one, one_mul,
    Complex.normSq_eq_norm_sq, div_mul_eq_mul_div, ← sq,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq z.im_pos.le, Real.sqrt_sq hn.le] at hs
  have hdist := (div_le_iff₀ (by have := z.im_pos; positivity)).mp hs
  calc
    _ = dist (↑(g • z) : ℂ) (z : ℂ) * ‖denom g z‖ := by
      rw [dist_eq_norm, ← norm_mul, sub_mul, coe_smul_of_det_pos (by rw [hg]; norm_num),
        div_mul_cancel₀ _ hd]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hdist hn.le).trans_eq ?_
      field_simp
      <;> ring

private lemma boundary (g : GL (Fin 2) ℝ) (hg : g.det.val = 1)
    {M : ℝ} (h : ∀ z : UpperHalfPlane, dist (g • z) z ≤ M)
    (x : ℂ) (hx : x.im = 0) : num g x - x * denom g x = 0 := by
  have hsub : closure (Complex.im ⁻¹' Set.Ioi (0 : ℝ)) ⊆
      {z : ℂ | ‖num g z - z * denom g z‖ ≤ 2 * Real.sinh (M / 2) * z.im} := by
    apply closure_minimal
    · intro z hz
      exact bound g hg ⟨z, hz⟩ (h _)
    · apply isClosed_le
      · unfold num denom
        fun_prop
      · fun_prop
  have hx' : x ∈ closure (Complex.im ⁻¹' Set.Ioi (0 : ℝ)) := by
    rw [Complex.closure_preimage_im, closure_Ioi]
    exact hx.ge
  have hb : ‖num g x - x * denom g x‖ ≤ 2 * Real.sinh (M / 2) * x.im := hsub hx'
  simpa [hx] using hb

private lemma fixed (g : GL (Fin 2) ℝ) (hg : g.det.val = 1)
    {M : ℝ} (h : ∀ z : UpperHalfPlane, dist (g • z) z ≤ M)
    (z : UpperHalfPlane) : g • z = z := by
  have h₀ := boundary g hg h 0 (by simp)
  have h₁ := boundary g hg h 1 (by simp)
  have h₂ := boundary g hg h (-1) (by simp)
  apply UpperHalfPlane.ext
  rw [coe_smul_of_det_pos (by rw [hg]; norm_num), div_eq_iff (denom_ne_zero g z)]
  unfold num denom at *
  linear_combination (1 - (z : ℂ)^2) * h₀ +
    ((z : ℂ)^2 + (z : ℂ)) / 2 * h₁ + ((z : ℂ)^2 - (z : ℂ)) / 2 * h₂

end Displacement

theorem OMA.solution : type_of% @OMA.S_mo_454340.main := by
  rintro g ⟨M, h⟩ z
  exact Displacement.fixed (SpecialLinearGroup.mapGL ℝ g)
    (by rw [SpecialLinearGroup.det_mapGL]; rfl) h z
