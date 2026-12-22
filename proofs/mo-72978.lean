import OMAStatements.S_mo_72978

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_72978_Proof

private theorem main_proof :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [PolishSpace G] [MeasurableMul₂ G] [MeasurableInv G]
      (P : Measure G) [IsProbabilityMeasure P],
      (∀ x : G, OMA.S_mo_72978.leftTranslate G P x ≪ P) →
      (∀ x : G, OMA.S_mo_72978.rightTranslate G P x ≪ P) →
      ∃ Φ : G × G → ℝ,
        (∀ p : G × G, 0 ≤ Φ p) ∧
        Measurable Φ ∧
        ∀ x : G,
          (fun y : G => Φ (x, y)) =ᵐ[P]
            (fun y : G => ((OMA.S_mo_72978.leftTranslate G P x).rnDeriv P y).toReal) := by
  intro G _ _ _ _ _ _ _ P _ _ _
  let κ : Kernel G G :=
    (Kernel.id ×ₖ Kernel.const G P).map (fun p : G × G => p.1⁻¹ * p.2)
  let η : Kernel G G := Kernel.const G P
  have hκ_apply : ∀ x : G, κ x = OMA.S_mo_72978.leftTranslate G P x := by
    intro x
    have hmul : Measurable (fun p : G × G => p.1⁻¹ * p.2) :=
      measurable_fst.inv.mul measurable_snd
    have hmulx : Measurable (fun y : G => x⁻¹ * y) :=
      measurable_const.mul measurable_id
    change ((Kernel.id ×ₖ Kernel.const G P).map (fun p : G × G => p.1⁻¹ * p.2)) x =
      Measure.map (fun y : G => x⁻¹ * y) P
    rw [Kernel.map_apply _ hmul, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
    ext s hs
    rw [Measure.map_apply hmul hs, Measure.map_apply hmulx hs,
      Measure.prod_apply (hmul hs), lintegral_dirac]
    rfl
  have hη_apply : ∀ x : G, η x = P := fun _ => rfl
  refine ⟨fun p => (Kernel.rnDeriv κ η p.1 p.2).toReal,
    fun _ => ENNReal.toReal_nonneg,
    (Kernel.measurable_rnDeriv κ η).ennreal_toReal,
    fun x => ?_⟩
  have hae : Kernel.rnDeriv κ η x =ᵐ[η x] (κ x).rnDeriv (η x) :=
    Kernel.rnDeriv_eq_rnDeriv_measure
  rw [hκ_apply x, hη_apply x] at hae
  filter_upwards [hae] with y hy
  exact congrArg ENNReal.toReal hy

end OMA.S_mo_72978_Proof

theorem OMA.solution : type_of% @OMA.S_mo_72978.main :=
  OMA.S_mo_72978_Proof.main_proof
