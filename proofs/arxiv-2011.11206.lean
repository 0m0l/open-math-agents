import OMAStatements.S_arxiv_2011_11206
import Mathlib

open Filter Set OMA.S_arxiv_2011_11206
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11206.main := by
  intro f p d hf hp1 hp2 hhom
  have crit : ∀ t : ℝ, 0 < t → ∀ z, Critical f z → Critical f (dilate p t z) := by
    intro t ht z hz hL
    have h1 := pow_ne_zero p.1 ht.ne'
    have h2 := pow_ne_zero p.2 ht.ne'
    have htd := pow_ne_zero d ht.ne'
    let L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
      (t ^ p.1 • ContinuousLinearMap.id ℝ ℂ).prodMap (t ^ p.2 • ContinuousLinearMap.id ℝ ℂ)
    have hc : (fderiv ℝ f (dilate p t z)).comp L = t ^ d • fderiv ℝ f z := by
      have := fderiv_comp z (hf (L z)) L.differentiableAt
      rw [L.fderiv, show f ∘ L = fun y => t ^ d • f y from
        funext fun y => hhom t ht y, fderiv_fun_const_smul (hf z)] at this
      exact this.symm
    have h3 := hL.comp (Function.Surjective.prodMap (fun u => ⟨(t ^ p.1)⁻¹ • u, smul_inv_smul₀ h1 u⟩)
      (fun u => ⟨(t ^ p.2)⁻¹ • u, smul_inv_smul₀ h2 u⟩) : Function.Surjective L)
    apply hz
    intro y
    obtain ⟨x, hx⟩ := h3 (t ^ d • y)
    exact ⟨x, smul_right_injective ℂ htd ((DFunLike.congr_fun hc x).symm.trans hx)⟩
  refine ⟨fun hgood q _ _ γ a b _ _ hcrit ha hb => ?_, fun h => h p hp1 hp2⟩
  by_contra hab
  push Not at hab
  obtain ⟨t0, hc, h1, h2⟩ := (hcrit.and ((ha.eventually_ne hab.1).and (hb.eventually_ne hab.2))).exists
  have := hgood (fun τ => dilate p τ (γ t0)) (γ t0).1 (γ t0).2 (by
      unfold dilate; fun_prop)
    (by simp [dilate, hp1.ne', hp2.ne'])
    (by filter_upwards [self_mem_nhdsWithin] with τ hτ using crit τ hτ _ hc)
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact (inv_smul_smul₀ (pow_ne_zero _ hτ.ne') _).symm))
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact (inv_smul_smul₀ (pow_ne_zero _ hτ.ne') _).symm))
  rcases this with h | h <;> simp [h] at h1 h2
