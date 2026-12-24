import OMAStatements.S_arxiv_2403_17906
import Mathlib
-- Credit: @pankajarm

namespace OMA.R88W1_2403

theorem spectral_scale (A : Matrix (Fin 2) (Fin 2) ℂ) (u v w μ : ℂ) (h : v - u ≠ 0) :
    OMA.S_arxiv_2403_17906.spectral A u v w μ =
      (v - u) ^ 2 * OMA.S_arxiv_2403_17906.spectral A 0 1 (w / (v - u))
        ((μ - Complex.I * u) / (v - u)) := by
  unfold OMA.S_arxiv_2403_17906.spectral
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [Matrix.diagonal_apply]
  field_simp
  ring

end OMA.R88W1_2403

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_17906.main := by
  intro A u v huv
  have h : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  have hc : (v - u)⁻¹ ≠ 0 := inv_ne_zero h
  let φ : (ℂ × ℂ) ≃ᵃ[ℂ] (ℂ × ℂ) :=
    (LinearEquiv.smulOfNeZero ℂ (ℂ × ℂ) (v - u)⁻¹ hc).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℂ (ℂ × ℂ) (0, -((v - u)⁻¹ * (Complex.I * u))))
  have hφ : ∀ p, φ p = (p.1 / (v - u), (p.2 - Complex.I * u) / (v - u)) := by
    intro p
    ext
    · simp [φ]; ring
    · simp [φ]; ring
  have key : ∀ p, p ∈ OMA.S_arxiv_2403_17906.curve A u v ↔
      φ p ∈ OMA.S_arxiv_2403_17906.curve A 0 1 := by
    intro p
    rw [hφ]
    simp only [OMA.S_arxiv_2403_17906.curve, Set.mem_setOf_eq]
    rw [OMA.R88W1_2403.spectral_scale A u v p.1 p.2 h]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨div_ne_zero h1 h, ?_⟩
      rcases mul_eq_zero.mp h2 with e | e
      · exact absurd e (pow_ne_zero _ h)
      · exact e
    · rintro ⟨h1, h2⟩
      refine ⟨fun e => h1 (by rw [e, zero_div]), ?_⟩
      rw [h2, mul_zero]
  refine ⟨φ, hφ, fun p hp => (key p).1 hp, φ.injective.injOn, fun q hq => ⟨φ.symm q, ?_, ?_⟩⟩
  · rw [key]; simpa using hq
  · simp
