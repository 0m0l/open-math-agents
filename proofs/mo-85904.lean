import OMAStatements.S_mo_85904
import Mathlib
open Filter Set OMA.S_mo_85904
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85904.main) := by
  intro h
  obtain ⟨s,y,hs,h0,hy,hv,H⟩ := h 1 (by norm_num) le_rfl (fun _ => 1) id ⟨0, LipschitzWith.const 1⟩ ⟨1,LipschitzWith.id⟩ 0 0 1
  have D := (H 0 h0).1.hasDerivAt
  rw [hv] at D
  have E := (H 0 h0).2
  simp [hy,heaviside] at E
  have neg : ∀ᶠ x in 𝓝[<] (0:ℝ), y x < 0 := by
    have L := D.tendsto_slope
    filter_upwards [((L.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))).filter_mono (nhdsWithin_mono _ (show Iio (0:ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_lt hx))), self_mem_nhdsWithin] with x hx hlt
    simp [slope,hy] at hx
    rcases mul_pos_iff.mp hx with hp | hn
    · exact False.elim ((not_lt_of_ge (inv_nonpos.mpr (le_of_lt hlt))) hp.1)
    · exact hn.2
  have ev : ∀ᶠ x in 𝓝[<] (0:ℝ), deriv (deriv y) x = 0 := by
    filter_upwards [neg, mem_nhdsWithin_of_mem_nhds (hs.mem_nhds h0)] with x hx hxs
    simpa [heaviside,hx] using (H x hxs).2.deriv
  have Z := hasDerivWithinAt_Iic_of_tendsto_deriv (s := s) (f := deriv y) (fun x hx => (H x hx).2.differentiableAt.differentiableWithinAt) E.continuousAt.continuousWithinAt (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds h0)) (tendsto_const_nhds.congr' (ev.mono fun _ hx => hx.symm))
  have eq := Z.derivWithin (uniqueDiffWithinAt_Iic 0) |>.symm.trans (E.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0))
  norm_num at eq
