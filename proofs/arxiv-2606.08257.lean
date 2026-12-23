import OMAStatements.S_arxiv_2606_08257
import Mathlib

open Filter Topology Asymptotics InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_08257.main := by
  intro Ω B u G f K hΩ hB hG hu hGB hfΩ hinv hf
  intro w
  have hgrad : ∀ p ∈ B, HasGradientAt w (f p) p := by
    intro p hp
    set q := f p with hq
    have hqΩ : q ∈ Ω := hfΩ hp
    have hGq : G q = p := hinv.2 hp
    have hfc : ContinuousAt f p := (hf.continuousOn.continuousAt (hB.mem_nhds hp))
    have hB' : ∀ᶠ x in 𝓝 p, x ∈ B := hB.mem_nhds hp
    have hu' := hasGradientAt_iff_isLittleO.1 (hu q hqΩ)
    rw [hGq] at hu'
    have h1 : (fun x => u (f x) - u q - inner ℝ p (f x - q)) =o[𝓝 p] (fun x => f x - q) :=
      hu'.comp_tendsto (by rw [hq]; exact hfc)
    have h2 : (fun x => f x - q) =O[𝓝 p] (fun x => x - p) := by
      refine IsBigO.of_bound K ?_
      filter_upwards [hB'] with x hx
      rw [← dist_eq_norm, ← dist_eq_norm, hq]
      exact hf.dist_le_mul x hx p hp
    have h3 : (fun x => inner ℝ (x - p) (f x - q)) =o[𝓝 p] (fun x => x - p) := by
      rw [isLittleO_iff]
      intro c hc
      have hfc' : ∀ᶠ x in 𝓝 p, ‖f x - q‖ ≤ c := by
        have := (hfc.sub_const q).norm
        rw [hq, sub_self, norm_zero] at this
        exact this.eventually (ge_mem_nhds hc)
      filter_upwards [hfc'] with x hx
      calc ‖inner ℝ (x - p) (f x - q)‖ ≤ ‖x - p‖ * ‖f x - q‖ := norm_inner_le_norm _ _
        _ ≤ ‖x - p‖ * c := by gcongr
        _ = c * ‖x - p‖ := by ring
    rw [hasGradientAt_iff_isLittleO]
    have h4 := h3.sub (h1.trans_isBigO h2)
    refine h4.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    simp only [w]
    rw [← hq]
    simp only [inner_sub_left, inner_sub_right]
    have e1 := real_inner_comm q x
    have e2 := real_inner_comm q p
    linarith
  refine ⟨hgrad, ?_⟩
  intro x hx y hy
  rw [(hgrad x hx).gradient, (hgrad y hy).gradient]
  exact hf hx hy
