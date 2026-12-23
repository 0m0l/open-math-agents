import OMAStatements.S_mo_67675
import Mathlib

open MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_67675.main := by
  intro C hC
  constructor
  · rintro ⟨F, hF, hmap⟩
    refine ⟨fun i ω => F ω i, fun i => (measurable_pi_apply i).comp hF, fun μ hμ => ?_⟩
    have := hC μ hμ
    have hmarg : ∀ i, μ.map (fun ω => F ω i) = OMA.S_mo_67675.fairCoin := by
      intro i
      have e : (fun ω => F ω i) = (fun x : ℕ → Bool => x i) ∘ F := rfl
      rw [e, ← Measure.map_map (measurable_pi_apply i) hF, hmap μ hμ]
      exact Measure.infinitePi_map_eval _ i
    refine ⟨?_, hmarg⟩
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ hF.aemeasurable]
    show μ.map F = Measure.infinitePi (fun i => μ.map (fun ω => F ω i))
    simp only [hmarg]
    exact hmap μ hμ
  · rintro ⟨B, hB, h⟩
    refine ⟨fun ω i => B i ω, measurable_pi_lambda _ hB, fun μ hμ => ?_⟩
    have := hC μ hμ
    obtain ⟨hind, hmarg⟩ := h μ hμ
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map₀ (measurable_pi_lambda _ hB).aemeasurable).1 hind]
    simp only [hmarg]
    rfl
