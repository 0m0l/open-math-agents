import OMAStatements.S_mo_266673

open OMA.S_mo_266673
open Function Set Filter
open scoped Manifold Topology Filter ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_266673.main := by
  classical
  intro X _ _ _ _ _ _ p f g hf hg hmf hmg hfg
  let e := extChartAt 𝓘(ℂ) p
  let z := e p
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ e.target := e.map_source hp
  have htarget : e.target ∈ 𝓝 z := extChartAt_target_mem_nhds p
  have hsource : e.source ∈ 𝓝 p := extChartAt_source_mem_nhds p
  have hprod : (fun w => (f ∘ e.symm) w * (g ∘ e.symm) w) =ᶠ[𝓝[≠] z]
      (fun _ => (1 : ℂ)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds htarget, self_mem_nhdsWithin] with w hw hne
    apply hfg
    intro heq
    apply hne
    change w = z
    rw [← e.right_inv hw, heq]
  have ho : meromorphicOrderAt (f ∘ e.symm) z + meromorphicOrderAt (g ∘ e.symm) z = 0 := by
    rw [← meromorphicOrderAt_mul hmf hmg]
    exact (meromorphicOrderAt_congr hprod).trans (by simp [meromorphicOrderAt_const])
  have helper (u : X → ℂ) (hu : ∀ x, x ≠ p → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u x)
      (hmu : MeromorphicAt (u ∘ e.symm) z)
      (hou : 0 ≤ meromorphicOrderAt (u ∘ e.symm) z) :
      ∃ c : ℂ, ∀ x, x ≠ p → u x = c := by
    let a := toMeromorphicNFAt (u ∘ e.symm) z
    have ha : AnalyticAt ℂ a z := hmu.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hou
    let v := Function.update u p (a z)
    have heq : v =ᶠ[𝓝 p] a ∘ e := by
      filter_upwards [hsource] with x hx
      by_cases hxp : x = p
      · subst x
        simp [v, z]
      · have hne : e x ≠ z := fun hh => hxp (e.injOn hx hp hh)
        have h := hmu.eqOn_compl_singleton_toMeromorphicNFAt (show e x ∈ {z}ᶜ from hne)
        change u (e.symm (e x)) = a (e x) at h
        rw [e.left_inv hx] at h
        simpa [v, hxp] using h
    have hdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) v := by
      intro x
      by_cases hx : x = p
      · subst x
        apply heq.mdifferentiableAt_iff.mpr
        exact ha.differentiableAt.mdifferentiableAt.comp p (mdifferentiableAt_extChartAt (ChartedSpace.mem_chart_source p))
      · have hv : v =ᶠ[𝓝 x] u := by
          filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ {p}ᶜ from hx)] with y hy
          exact Function.update_of_ne hy _ _
        exact hv.mdifferentiableAt_iff.mpr (hu x hx)
    refine ⟨v p, fun x hx => ?_⟩
    simpa [v, hx] using hdiff.apply_eq_of_compactSpace x p
  by_cases h : 0 ≤ meromorphicOrderAt (f ∘ e.symm) z
  · exact helper f hf hmf h
  · have hg0 : 0 ≤ meromorphicOrderAt (g ∘ e.symm) z := by
      by_contra! hh
      have hlt := WithTop.add_lt_add (lt_of_not_ge h) hh
      rw [ho, add_zero] at hlt
      exact (lt_irrefl _ hlt)
    obtain ⟨c, hc⟩ := helper g hg hmg hg0
    refine ⟨c⁻¹, fun x hx => ?_⟩
    have hmul := hfg x hx
    rw [hc x hx] at hmul
    calc
      f x = f x * c * c⁻¹ := by
        have hn : c ≠ 0 := by
          intro hz
          simp [hz] at hmul
        rw [mul_assoc, mul_inv_cancel₀ hn, mul_one]
      _ = c⁻¹ := by rw [hmul, one_mul]
