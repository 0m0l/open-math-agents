import OMAStatements.S_mo_479924

-- Source: Nandor, MathOverflow question 479924 (2024).
-- Credit: @Aryan-Poonacha

open MeasureTheory

private theorem cyclicCounterexample.{v} :
    ¬ (type_of% @OMA.S_mo_479924.main.{v}) := by
  classical
  intro h
  let G := Multiplicative (ULift.{v} ℤ)
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  let X := G ⧸ (⊤ : Subgroup G)
  letI : Subsingleton X := QuotientGroup.subsingleton_quotient_top
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  let p : X := QuotientGroup.mk (1 : G)
  let m : Measure X := Measure.dirac p
  have hm : IsProbabilityMeasure m := by
    dsimp [m]
    infer_instance
  have hr : m.Regular := by
    letI : IsProbabilityMeasure m := hm
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m
  let z : G → C(X, ℝ) := fun g =>
    ContinuousMap.const X (g.toAdd.down : ℝ)
  obtain ⟨a, b, hab⟩ := h G ⊤ isClosed_univ m hm hr (fun _ => 0)
    (by
      intro g
      have hid : (fun x : X => g • x) = id :=
        funext fun _ => Subsingleton.elim _ _
      rw [hid, Measure.map_id]
      simpa using (withDensity_one (μ := m)).symm)
    (by intros; simp) z (by
      intro g k x
      change ((g.toAdd.down + k.toAdd.down : ℤ) : ℝ) =
        (g.toAdd.down : ℝ) + (k.toAdd.down : ℝ)
      exact Int.cast_add _ _)
  let t : G := Multiplicative.ofAdd (ULift.up (1 : ℤ))
  have he := hab t p
  rw [show t⁻¹ • p = p from Subsingleton.elim _ _] at he
  change ((1 : ℤ) : ℝ) = a * 0 + (b p - b p) at he
  norm_num at he

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479924.main) := by
  exact cyclicCounterexample