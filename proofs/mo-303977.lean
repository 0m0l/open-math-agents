import OMAStatements.S_mo_303977
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_303977.X

open MeasureTheory

theorem sub_swap {X : Type} [MetricSpace X] [MeasurableSpace X] (μ ν : Measure X) :
    {c : ENNReal | ∃ π : Measure (X × X),
      π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
      c = ∫⁻ p : X × X, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂π} ⊆
    {c : ENNReal | ∃ π : Measure (X × X),
      π.map Prod.fst = ν ∧ π.map Prod.snd = μ ∧
      c = ∫⁻ p : X × X, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂π} := by
  rintro c ⟨π, h1, h2, rfl⟩
  refine ⟨π.map (MeasurableEquiv.prodComm : X × X ≃ᵐ X × X), ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst MeasurableEquiv.prodComm.measurable]
    exact h2
  · rw [Measure.map_map measurable_snd MeasurableEquiv.prodComm.measurable]
    exact h1
  · rw [lintegral_map_equiv]
    congr 1
    funext p
    simp [MeasurableEquiv.prodComm, dist_comm]

theorem symm' (X : Type) [MetricSpace X] [MeasurableSpace X] (μ ν : Measure X) :
    wasserstein2 μ ν = wasserstein2 ν μ := by
  unfold wasserstein2
  rw [Set.Subset.antisymm (sub_swap μ ν) (sub_swap ν μ)]

theorem refl' (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) : wasserstein2 μ μ = 0 := by
  unfold wasserstein2
  have hd : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  have hc : Measurable (fun p : X × X => ENNReal.ofReal (dist p.1 p.2 ^ 2)) :=
    (ENNReal.continuous_ofReal.comp ((continuous_fst.dist continuous_snd).pow 2)).measurable
  have h0 : (0 : ENNReal) ∈ {c : ENNReal | ∃ π : Measure (X × X),
      π.map Prod.fst = μ ∧ π.map Prod.snd = μ ∧
      c = ∫⁻ p : X × X, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂π} := by
    refine ⟨μ.map (fun x => (x, x)), ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hd]; exact Measure.map_id
    · rw [Measure.map_map measurable_snd hd]; exact Measure.map_id
    · rw [lintegral_map hc hd]; simp
  rw [le_antisymm (sInf_le h0) bot_le]
  exact ENNReal.zero_rpow_of_pos (by norm_num)

theorem dirac' (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (x y : X) :
    wasserstein2 (Measure.dirac x) (Measure.dirac y) = ENNReal.ofReal (dist x y) := by
  unfold wasserstein2
  have hS : {c : ENNReal | ∃ π : Measure (X × X),
      π.map Prod.fst = Measure.dirac x ∧ π.map Prod.snd = Measure.dirac y ∧
      c = ∫⁻ p : X × X, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂π} =
      {ENNReal.ofReal (dist x y ^ 2)} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨π, h1, h2, rfl⟩
      have hu : π Set.univ = 1 := by
        have : (π.map Prod.fst) Set.univ = (Measure.dirac x) Set.univ := by rw [h1]
        rw [Measure.map_apply measurable_fst MeasurableSet.univ] at this
        simpa using this
      have hx : π (Prod.fst ⁻¹' {x}ᶜ) = 0 := by
        have : (π.map Prod.fst) {x}ᶜ = (Measure.dirac x) {x}ᶜ := by rw [h1]
        rw [Measure.map_apply measurable_fst (measurableSet_singleton x).compl] at this
        rw [this]; simp
      have hy : π (Prod.snd ⁻¹' {y}ᶜ) = 0 := by
        have : (π.map Prod.snd) {y}ᶜ = (Measure.dirac y) {y}ᶜ := by rw [h2]
        rw [Measure.map_apply measurable_snd (measurableSet_singleton y).compl] at this
        rw [this]; simp
      have hae : ∀ᵐ p ∂π, p = (x, y) := by
        rw [ae_iff]
        apply measure_mono_null (t := Prod.fst ⁻¹' {x}ᶜ ∪ Prod.snd ⁻¹' {y}ᶜ)
        · intro p hp
          simp only [Set.mem_ofPred_eq] at hp
          simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
          by_contra hc
          push Not at hc
          exact hp (Prod.ext hc.1 hc.2)
        · exact measure_union_null hx hy
      rw [lintegral_congr_ae (hae.mono fun p hp => by
        show ENNReal.ofReal (dist p.1 p.2 ^ 2) = ENNReal.ofReal (dist x y ^ 2)
        rw [hp]), lintegral_const, hu, mul_one]
    · rintro rfl
      refine ⟨Measure.dirac (x, y), ?_, ?_, ?_⟩
      · rw [Measure.map_dirac' measurable_fst]
      · rw [Measure.map_dirac' measurable_snd]
      · rw [lintegral_dirac]
  rw [hS, sInf_singleton, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq dist_nonneg]

end OMA.S_mo_303977.X

theorem OMA.solution : type_of% @OMA.S_mo_303977.main := by
  intro X _ _ _ _
  exact ⟨OMA.S_mo_303977.X.symm' X, OMA.S_mo_303977.X.refl' X, OMA.S_mo_303977.X.dirac' X⟩
