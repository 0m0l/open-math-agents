import OMAStatements.S_mo_452181

/- Reduction for pseudo-three-mixing. A two-sided stationary history provides the invertible model.
   The time-zero coordinate is a measure-preserving factor almost everywhere. -/
namespace OMA.R_mo_452181_R1
open MeasureTheory Set Filter
open scoped Topology
open OMA.S_mo_452181

def H1 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y), MeasurePreserving S ν ν → IsMixing S ν → ∀ A B C : Set Y,
    MeasurableSet A → MeasurableSet B → MeasurableSet C →
      Tendsto (fun p : ℕ×ℕ => ν.real (A ∩ (S^[p.1]) ⁻¹' B ∩ (S^[p.1+p.2]) ⁻¹' C)) atTop (𝓝 (ν.real A*ν.real B*ν.real C))

def H2 : Prop := ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
    Continuous T → MeasurePreserving T μ μ → IsMixing T μ →
    ∃ (Y : Type) (mY : MeasurableSpace Y) (ν : Measure Y), IsProbabilityMeasure ν ∧
      ∃ (S : Y ≃ᵐ Y) (π : Y → X), MeasurePreserving S ν ν ∧ IsMixing S ν ∧
        MeasurePreserving π ν μ ∧ ∀ᵐ y ∂ν, π (S y) = T (π y)

theorem main : H1 → H2 → type_of% @OMA.S_mo_452181.main := by
  intro three lift X _ _ _ _ _ μ _ T hT inv hm A B C ma mb mc
  obtain ⟨Y,mY,ν,prob,S,π,pres,mix,proj,factor⟩ := lift X μ T hT inv hm
  letI : MeasurableSpace Y := mY
  letI : IsProbabilityMeasure ν := prob
  have iter (n : ℕ) : ∀ᵐ y ∂ν, π ((S^[n]) y) = (T^[n]) (π y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      filter_upwards [ih,(pres.iterate n).quasiMeasurePreserving.ae factor] with y h h'
      simpa only [Function.iterate_succ_apply',h',h]
  let correlation (T : X → X) (μ : Measure X) (A B C : Set X) (p : ℕ×ℕ) :=
    μ.real (A ∩ (T^[p.1]) ⁻¹' B ∩ (T^[p.1+p.2]) ⁻¹' C)
  have full (C : Set X) (hc : MeasurableSet C) :
      Tendsto (correlation T μ A B C) atTop (𝓝 (μ.real A * μ.real B * μ.real C)) := by
    have ht := three Y ν S pres mix (π ⁻¹' A) (π ⁻¹' B) (π ⁻¹' C)
      (ma.preimage proj.measurable) (mb.preimage proj.measurable) (hc.preimage proj.measurable)
    rw [proj.measureReal_preimage ma.nullMeasurableSet,proj.measureReal_preimage mb.nullMeasurableSet,
        proj.measureReal_preimage hc.nullMeasurableSet] at ht
    apply ht.congr
    intro p
    have e : (π ⁻¹' A ∩ (S^[p.1]) ⁻¹' (π ⁻¹' B) ∩ (S^[p.1+p.2]) ⁻¹' (π ⁻¹' C) : Set Y) =ᵐ[ν]
        (π ⁻¹' (A ∩ (T^[p.1]) ⁻¹' B ∩ (T^[p.1+p.2]) ⁻¹' C) : Set Y) := by
      filter_upwards [iter p.1,iter (p.1+p.2)] with y h g
      change ((π y ∈ A ∧ π (S^[p.1] y) ∈ B) ∧ π (S^[p.1+p.2] y) ∈ C) =
        ((π y ∈ A ∧ T^[p.1] (π y) ∈ B) ∧ T^[p.1+p.2] (π y) ∈ C)
      rw [h,g]
    dsimp only [correlation]
    rw [measureReal_congr e,proj.measureReal_preimage ((ma.inter (mb.preimage (inv.iterate _).measurable)).inter
        (hc.preimage (inv.iterate _).measurable)).nullMeasurableSet]
  have lim := (full C mc).sub (full (T ⁻¹' C) (mc.preimage inv.measurable))
  rw [inv.measureReal_preimage mc.nullMeasurableSet,sub_self] at lim
  apply lim.congr
  intro p
  unfold correlation pseudoThreeMixingIncrement
  rw [←Set.preimage_comp,←Function.iterate_succ' T (p.1+p.2)]
  rfl
end OMA.R_mo_452181_R1
