import OMAStatements.S_mo_324703

/-!
The empirical marginals vanish outside the two finite sample sets.
Restricting a coupling to their product therefore leaves the measure unchanged,
and restriction to each singleton gives the corresponding table entry.
-/

namespace OMA.S_mo_324703

open MeasureTheory
open scoped ENNReal BigOperators

private theorem empirical_compl {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    {n : ℕ} (x : Fin n → X) : empirical x (↑(sampleValues x) : Set X)ᶜ = 0 := by
  classical
  have singleton_mass (i : Fin n) :
      Measure.dirac (x i) (↑(sampleValues x) : Set X)ᶜ = 0 := by
    have hi : x i ∈ sampleValues x := by simp [sampleValues]
    simp [hi]
  simp [empirical, Measure.smul_apply, Measure.finsetSum_apply, singleton_mass]

private theorem restrict_to_finset {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) (s : Finset X) :
    μ.restrict (s : Set X) = ∑ x ∈ s, μ {x} • Measure.dirac x := by
  have hUnion : (⋃ x ∈ s, ({x} : Set X)) = (s : Set X) := by
    ext x
    simp
  have hDisjoint : (s : Set X).Pairwise (fun x y => Disjoint ({x} : Set X) {y}) := by
    intro x _ y _ hxy
    exact Set.disjoint_singleton.mpr hxy
  rw [← hUnion, Measure.restrict_biUnion_finset hDisjoint (fun x => measurableSet_singleton x),
    ← Measure.sum_coe_finset]
  simp only [Measure.restrict_singleton]

private theorem map_atoms {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset X) (w : X → ℝ≥0∞) {f : X → Y} (hf : Measurable f) :
    (∑ x ∈ s, w x • Measure.dirac x).map f = ∑ x ∈ s, w x • Measure.dirac (f x) := by
  rw [Measure.map_finset_sum hf.aemeasurable]
  simp only [Measure.map_smul, Measure.map_dirac' hf]

theorem empirical_couplings : type_of% @main := by
  intro X Y _ _ _ _ n m _ _ x y γ
  classical
  set F := sampleValues x ×ˢ sampleValues y
  constructor
  · rintro ⟨hx, hy⟩
    let s : Set X := sampleValues x
    let t : Set Y := sampleValues y
    have hs : MeasurableSet s := (sampleValues x).finite_toSet.measurableSet
    have ht : MeasurableSet t := (sampleValues y).finite_toSet.measurableSet
    have hxs : γ (Prod.fst ⁻¹' sᶜ) = 0 := by
      rw [← Measure.map_apply measurable_fst hs.compl, hx]
      exact empirical_compl x
    have hyt : γ (Prod.snd ⁻¹' tᶜ) = 0 := by
      rw [← Measure.map_apply measurable_snd ht.compl, hy]
      exact empirical_compl y
    have hset : (F : Set (X × Y))ᶜ = (Prod.fst ⁻¹' sᶜ) ∪ (Prod.snd ⁻¹' tᶜ) := by
      ext z
      simp [F, s, t]
      tauto
    have hzero : γ (F : Set (X × Y))ᶜ = 0 := by
      rw [hset, ← nonpos_iff_eq_zero]
      exact (measure_union_le _ _).trans_eq (by rw [hxs, hyt, add_zero])
    have htable : γ = ∑ z ∈ F, γ {z} • Measure.dirac z :=
      (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hzero)).symm.trans
        (restrict_to_finset γ F)
    refine ⟨fun z => γ {z}, htable, ?_, ?_⟩
    · rw [htable, map_atoms F _ measurable_fst] at hx
      exact hx
    · rw [htable, map_atoms F _ measurable_snd] at hy
      exact hy
  · rintro ⟨w, hw, hx, hy⟩
    exact ⟨by rw [hw, map_atoms F _ measurable_fst, hx],
      by rw [hw, map_atoms F _ measurable_snd, hy]⟩

end OMA.S_mo_324703

theorem OMA.solution : type_of% @OMA.S_mo_324703.main :=
  OMA.S_mo_324703.empirical_couplings
