import OMAStatements.S_mo_384376
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384376.main := by
  refine ⟨⟨Homeomorph.prodCongr Real.expOrderIso.toHomeomorph.symm (Homeomorph.refl ℝ)⟩,
    fun r => r⁻¹, ?_, fun r hr => inv_pos.2 hr, ?_⟩
  · exact contDiffOn_inv ℝ |>.mono (fun x hx => ne_of_gt hx)
  · intro δ hδ B hB
    have hd1 : deriv (fun x : ℝ => x⁻¹) = fun x => -(x ^ 2)⁻¹ := by
      funext x; exact deriv_inv
    set r := min (δ / 2) (1 / (B + 1)) with hr
    have hr0 : 0 < r := lt_min (by positivity) (by positivity)
    have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hrB : r ≤ 1 / (B + 1) := min_le_right _ _
    refine ⟨r, ⟨hr0, hrδ⟩, ?_⟩
    have hd2 : deriv (fun x : ℝ => -(x ^ 2)⁻¹) r = 2 * r / (r ^ 2) ^ 2 := by
      have h : HasDerivAt (fun x : ℝ => -(x ^ 2)⁻¹) _ r :=
        ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr0.ne')).neg
      rw [h.deriv]
      push_cast; field_simp
    rw [hd1, hd2]
    have hr2 : r * (B + 1) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hrB; linarith
    rw [show -(2 * r / (r ^ 2) ^ 2) / r⁻¹ = -(2 / r ^ 2) by field_simp]
    rw [neg_lt_neg_iff, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hr0 hr0]
