import OMAReductions.R_mo_410413_R1

-- Step mo-410413.R1.H2: Inverse-clock chain rule for positiveSecond
-- Credit: @PhantasticUniverse

namespace Mo410413R1H2

open OMA.S_mo_410413 Set
open scoped Topology

private theorem solve_H2 : OMA.R_mo_410413_R1.H2 := by
  intro J w e hclk g v hgv
  obtain ⟨hsrc, htgt, _, hw, _⟩ := hclk
  have he_symm_deriv : ∀ y ∈ ray, HasDerivAt e.symm (w (e.symm y))⁻¹ y := by
    intro y hy
    have hy_tgt : y ∈ e.target := htgt.symm ▸ hy
    have ht_src : e.symm y ∈ J := hsrc ▸ e.map_target hy_tgt
    have hwt : 0 < w (e.symm y) := (hw _ ht_src).1
    have hed : HasDerivAt e (w (e.symm y)) (e.symm y) := (hw _ ht_src).2
    have hcont : ContinuousAt e.symm y := e.continuousAt_symm hy_tgt
    have hinv : ∀ᶠ z in 𝓝 y, e (e.symm z) = z := by
      filter_upwards [e.open_target.mem_nhds hy_tgt] with z hz
      exact e.right_inv hz
    exact HasDerivAt.of_local_left_inverse hcont hed hwt.ne' hinv
  have hg_comp_deriv : ∀ y ∈ ray, HasDerivAt (g ∘ e.symm) (v (e.symm y)) y := by
    intro y hy
    have hy_tgt : y ∈ e.target := htgt.symm ▸ hy
    have ht_src : e.symm y ∈ J := hsrc ▸ e.map_target hy_tgt
    have hwt : 0 < w (e.symm y) := (hw _ ht_src).1
    have hg_d : HasDerivAt g (w (e.symm y) * v (e.symm y)) (e.symm y) := (hgv _ ht_src).1
    have hcomp := hg_d.comp y (he_symm_deriv y hy)
    have heq : w (e.symm y) * v (e.symm y) * (w (e.symm y))⁻¹ = v (e.symm y) := by
      rw [mul_comm (w (e.symm y)) (v (e.symm y)), mul_assoc, mul_inv_cancel₀ hwt.ne', mul_one]
    rwa [heq] at hcomp
  intro s hs
  have hs_tgt : s ∈ e.target := htgt.symm ▸ hs
  have ht_src : e.symm s ∈ J := hsrc ▸ e.map_target hs_tgt
  have hwt : 0 < w (e.symm s) := (hw _ ht_src).1
  obtain ⟨a, ha_pos, hv_d⟩ := (hgv _ ht_src).2
  have hv_comp : HasDerivAt (v ∘ e.symm) (a * (w (e.symm s))⁻¹) s :=
    hv_d.comp s (he_symm_deriv s hs)
  have hderiv_eq : deriv (g ∘ e.symm) =ᶠ[𝓝 s] (v ∘ e.symm) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with y hy
    exact (hg_comp_deriv y hy).deriv
  have hderiv_d : HasDerivAt (deriv (g ∘ e.symm)) (a * (w (e.symm s))⁻¹) s :=
    hv_comp.congr_of_eventuallyEq hderiv_eq
  exact ⟨v (e.symm s), a * (w (e.symm s))⁻¹, hg_comp_deriv s hs, hderiv_d,
    mul_pos ha_pos (inv_pos.mpr hwt)⟩

end Mo410413R1H2

theorem OMA.solution : OMA.R_mo_410413_R1.H2 :=
  Mo410413R1H2.solve_H2
