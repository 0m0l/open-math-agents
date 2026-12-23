import OMAStatements.S_mo_508569
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

open ContinuousMap Topology unitInterval

/-- Lifting a homotopy to the identity would give a section of the real-line covering. -/
private theorem circle_const_not_homotopic_id (c : UnitAddCircle) :
    ¬ (ContinuousMap.const UnitAddCircle c).Homotopic (ContinuousMap.id UnitAddCircle) := by
  rintro ⟨homotopy⟩
  let projection : UnitAddTorus ℝ := fun x ↦ (x : UnitAddCircle)
  have covering : IsCoveringMap projection := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨x, hx⟩ : ∃ x, projection x = c := QuotientAddGroup.mk_surjective c
  let initial : C(UnitAddCircle, ℝ) := ContinuousMap.const _ x
  have initial_lifts (z : UnitAddCircle) : homotopy (0, z) = projection (initial z) :=
    (homotopy.apply_zero z).trans hx.symm
  let lift := covering.liftHomotopy homotopy.toContinuousMap initial initial_lifts
  let sectionMap : UnitAddCircle → ℝ := fun z ↦ lift (1, z)
  have section_continuous : Continuous sectionMap :=
    lift.continuous.comp (continuous_const.prodMk continuous_id)
  have section_eq (z : UnitAddCircle) : projection (sectionMap z) = z :=
    (congr_fun (covering.liftHomotopy_lifts homotopy.toContinuousMap initial initial_lifts)
      (1, z)).trans (homotopy.apply_one z)
  let difference : ℝ → ℝ := fun t ↦ sectionMap (projection t) - t
  have difference_continuous : Continuous difference :=
    (section_continuous.comp covering.continuous).sub continuous_id
  have difference_projects (t : ℝ) : projection (difference t) = 0 := by
    change ((sectionMap (projection t) - t : ℝ) : UnitAddCircle) = 0
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (section_eq (projection t))
  have h := covering.const_of_comp difference_continuous
    (fun t s ↦ (difference_projects t).trans (difference_projects s).symm) 0 1
  change sectionMap (projection 0) - 0 = sectionMap (projection 1) - 1 at h
  have projection_period : projection 1 = projection 0 :=
    (AddCircle.coe_period (1 : ℝ)).trans (AddCircle.coe_zero (1 : ℝ)).symm
  rw [projection_period] at h
  exact zero_ne_one (sub_right_inj.mp h)

/-- At the all-zero point, each member of a countable neighborhood basis in the target
requires controlling only finitely many coordinates of the source. -/
private theorem product_continuous_collapses_coordinate {Y : Type*} [MetricSpace Y]
    (f : C(UnitAddTorus ℝ, Y)) :
    ∃ i : ℝ, ∀ z : UnitAddCircle, f (Function.update 0 i z) = f 0 := by
  classical
  have finite_restrictions (n : ℕ) : ∃ s : Finset ℝ, ∀ i ∉ s, ∀ z : UnitAddCircle,
      dist (f (Function.update 0 i z)) (f 0) < 1 / (n + 1 : ℝ) := by
    have hball : f ⁻¹' Metric.ball (f 0) (1 / (n + 1 : ℝ)) ∈ 𝓝 (0 : UnitAddTorus ℝ) :=
      f.continuous.continuousAt (Metric.ball_mem_nhds _
        (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)))
    rw [nhds_pi, Filter.mem_pi'] at hball
    obtain ⟨s, neighborhoods, hneighborhoods, hsubset⟩ := hball
    refine ⟨s, fun i hi z ↦ hsubset ?_⟩
    intro j hj
    have hji : j ≠ i := by
      intro h
      exact hi (h ▸ hj)
    simpa [Function.update_of_ne hji] using mem_of_mem_nhds (hneighborhoods j)
  choose s hs using finite_restrictions
  have hcount : (⋃ n, (s n : Set ℝ)).Countable :=
    Set.countable_iUnion fun n ↦ (s n).finite_toSet.countable
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i ∉ ⋃ n, (s n : Set ℝ) := by
    apply not_forall.mp
    intro hall
    exact Set.not_countable_univ (hcount.mono (fun i _ ↦ hall i))
  refine ⟨i, fun z ↦ dist_eq_zero.mp ?_⟩
  by_contra h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne dist_nonneg (Ne.symm h))
  exact (not_lt_of_ge hn.le) (hs n i (fun hin ↦ hi (Set.mem_iUnion.mpr ⟨n, hin⟩)) z)

/-- Each factor circle is a retract, so a homotopy equivalence cannot collapse one. -/
private theorem product_circle_no_metric_model {Y : Type*} [MetricSpace Y] :
    ¬ Nonempty ((UnitAddTorus ℝ) ≃ₕ Y) := by
  rintro ⟨equiv⟩
  classical
  obtain ⟨i, hi⟩ := product_continuous_collapses_coordinate equiv.toFun
  let inclusion : C(UnitAddCircle, UnitAddTorus ℝ) :=
    ⟨fun z ↦ Function.update (0 : UnitAddTorus ℝ) i z,
      (continuous_const (y := (0 : UnitAddTorus ℝ))).update i continuous_id⟩
  let projection : C(UnitAddTorus ℝ, UnitAddCircle) := ⟨fun z ↦ z i, continuous_apply i⟩
  have composite := ((ContinuousMap.Homotopic.refl projection).comp equiv.left_inv).comp
    (ContinuousMap.Homotopic.refl inclusion)
  have constant_side :
      (projection.comp (equiv.invFun.comp equiv.toFun)).comp inclusion =
        ContinuousMap.const UnitAddCircle (projection (equiv.invFun (equiv.toFun 0))) := by
    ext z
    change projection (equiv.invFun (equiv.toFun (Function.update 0 i z))) = _
    rw [hi z, ContinuousMap.const_apply]
  have identity_side : (projection.comp (ContinuousMap.id _)).comp inclusion =
      ContinuousMap.id UnitAddCircle := by
    ext z
    exact Function.update_self i z (0 : UnitAddTorus ℝ)
  rw [constant_side, identity_side] at composite
  exact circle_const_not_homotopic_id _ composite

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508569.main) := by
  rintro ⟨P, model, _⟩
  have model_of_torus := model (TopCat.of (ULift (UnitAddTorus ℝ)))
  exact product_circle_no_metric_model
    ⟨Homeomorph.ulift.symm.toHomotopyEquiv.trans model_of_torus⟩
