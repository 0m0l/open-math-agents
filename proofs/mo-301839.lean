import OMAStatements.S_mo_301839
import Mathlib
-- Credit: @pankajarm
theorem OMA.S301839_axisLimit (f : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) (hU : IsOpen U)
    (h0 : (0 : ℂ × ℂ) ∈ U) (hf : ContinuousOn f U) (g : ℂ → ℂ × ℂ) (hg : Continuous g)
    (hg0 : g 0 = 0) (hz : ∀ y : ℂ, y ≠ 0 → g y ∈ U → f (g y) = 0) : f 0 = 0 := by
  have hca : ContinuousAt f 0 := hf.continuousAt (hU.mem_nhds h0)
  have ht : Filter.Tendsto (f ∘ g) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds (f 0)) := by
    have h1 : Filter.Tendsto g (nhds (0 : ℂ)) (nhds 0) := by
      have := hg.tendsto 0; rwa [hg0] at this
    exact (hca.tendsto.comp h1).mono_left nhdsWithin_le_nhds
  have hev : (f ∘ g) =ᶠ[nhdsWithin (0 : ℂ) {0}ᶜ] fun _ => (0 : ℂ) := by
    have hpre : g ⁻¹' U ∈ nhds (0 : ℂ) := hg.continuousAt.preimage_mem_nhds (by rw [hg0]; exact hU.mem_nhds h0)
    filter_upwards [nhdsWithin_le_nhds hpre, self_mem_nhdsWithin] with y hy hy0
    exact hz y hy0 hy
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)

theorem OMA.solution : type_of% @OMA.S_mo_301839.main := by
  rintro ⟨U, a, b, hU, h0, ha, hb, hne, h⟩
  rcases hne with hne | hne
  · apply hne
    refine OMA.S301839_axisLimit a U hU h0 ha (fun y => ((0 : ℂ), y)) (by fun_prop) rfl ?_
    intro y hy hyU
    have := h _ hyU (by intro e; exact hy (congrArg Prod.snd e))
    simpa [hy] using this
  · apply hne
    refine OMA.S301839_axisLimit b U hU h0 hb (fun x => (x, (0 : ℂ))) (by fun_prop) rfl ?_
    intro x hx hxU
    have := h _ hxU (by intro e; exact hx (congrArg Prod.fst e))
    simp at this
    rcases this.symm with h' | h'
    · exact absurd h' hx
    · exact h'
