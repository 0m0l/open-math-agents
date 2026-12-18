import OMAStatements.S_mo_407804
import Mathlib

open MeasureTheory SchwartzMap

theorem OMA.solution : type_of% @OMA.S_mo_407804.main := by
  intro Ω H _ μ _ _ _ d j Φ f hf hj
  have h_eq : ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
      (j (∫ ω, f ω ∂μ)) φ = ∫ ω, Φ ω φ ∂μ := by
    intro φ
    let L : H →L[ℂ] ℂ :=
      { toFun := fun h => (j h) φ
        map_add' := fun x y => by simp
        map_smul' := fun c x => by simp
        cont := (continuous_eval_const φ).comp j.continuous }
    have h1 : L (∫ ω, f ω ∂μ) = ∫ ω, L (f ω) ∂μ := (L.integral_comp_comm hf).symm
    have h2 : (fun ω => L (f ω)) =ᵐ[μ] (fun ω => Φ ω φ) := by
      filter_upwards [hj] with ω hω
      simp [L, hω]
    rw [← integral_congr_ae h2]
    exact h1
  refine ⟨j (∫ ω, f ω ∂μ), h_eq, ?_⟩
  intro T hT
  ext φ
  rw [hT φ, h_eq φ]
