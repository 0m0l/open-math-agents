import OMAStatements.S_mo_115022
import Mathlib

/-!
Use the constant Dirichlet series with a zero gamma exponent and change its value at zero.
The cut hides this change, whereas global analyticity would imply continuity at zero.
-/

open Topology in
open OMA.S_mo_115022 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_115022.main) := by
  intro h
  let D : GammaFactorData := ⟨1, fun _ => 0, fun _ => 1, fun _ => 0,
    fun _ _ => 1, 1, 1⟩
  let L : ℂ → ℂ := fun z => if z = 0 then 0 else 1
  have hn (z : ℂ) (hz : z ∈ D.slitDomain) : z ≠ 0 := by
    rintro rfl
    exact hz.2 (Set.mem_iUnion.mpr ⟨0, by norm_num [GammaFactorData.branchCut, D]⟩)
  have he (z : ℂ) (hz : z ∈ D.slitDomain) : L z = 1 := if_neg (hn z hz)
  have hx : IsExtendedSelbergElement L LSeries.delta D := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp [GammaFactorData.scalarWellFormed, D]
    · intro j
      exact analyticOn_const
    · intro j s _
      simp [D]
    · simp [LSeries.delta]
    · simp [LSeries.delta]
    · intro s hs
      have ns : s ≠ 0 := by rintro rfl; norm_num at hs
      refine ⟨?_, by simp [L, ns, LSeries_delta]⟩
      unfold LSeriesSummable
      apply summable_of_ne_finset_zero (s := {1})
      intro n hn'
      simp only [Finset.mem_singleton] at hn'
      rw [LSeries.term_delta, if_neg hn']
    · intro ε _
      refine ⟨1, fun n => ?_⟩
      by_cases e : n = 1
      · simp [LSeries.delta, e]
      · simp [LSeries.delta, e]
        positivity
    · refine ⟨0, fun _ _ => rfl, ⟨0, by norm_num, 1, fun n _ => by simp⟩, ?_⟩
      intro s hs
      have ns : s ≠ 0 := by rintro rfl; norm_num at hs
      exact ⟨LSeriesSummable_zero, by simp [LSeries_zero, L, ns]⟩
    · exact (analyticOn_const (v := (1 : ℂ))).congr (fun z hz => he z hz.1)
    · have ha : AnalyticOn ℂ L D.slitDomain := analyticOn_const.congr he
      exact (analyticOn_id.sub analyticOn_const).mul ha
    · intro s hs ht
      have ns : star s ≠ 0 := by simpa using hn s hs.1
      rw [GammaFactorData.completed, GammaFactorData.completed, he _ ht.1,
        show L (star s) = 1 from if_neg ns]
      simp [D]
  obtain ⟨_, _, _, _, ha, _⟩ := h L _ D hx
  have hc := (ha.continuousOn.continuousAt (Filter.univ_mem : Set.univ ∈ 𝓝 (0 : ℂ)))
  have ht : Filter.Tendsto (fun z : ℂ => (z - 1) * L z) (𝓝[≠] 0) (𝓝 (-1)) := by
    have hh : Filter.Tendsto (fun z : ℂ => z - 1) (𝓝[≠] 0) (𝓝 (-1)) := by
      have hsub : ContinuousAt (fun z : ℂ => z - 1) 0 := by fun_prop
      simpa using (hsub.continuousWithinAt (s := ({0}ᶜ : Set ℂ))).tendsto
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have nz : z ≠ 0 := hz
    simp [L, nz]
  have hf := tendsto_nhds_unique (hc.continuousWithinAt (s := ({0}ᶜ : Set ℂ))).tendsto ht
  norm_num [L] at hf
