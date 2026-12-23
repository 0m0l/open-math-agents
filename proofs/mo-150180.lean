import OMAStatements.S_mo_150180
import Mathlib

open OMA.S_mo_150180

private lemma curve_le_liftedPeriods {N : ℕ} (x : Enhanced N) :
    x.curve.periods ≤ x.liftedPeriods := by
  intro z hz
  change QuotientAddGroup.mk' x.curve.periods z ∈ x.level
  rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff z).mpr hz]
  exact x.level.zero_mem

private noncomputable def enhancedToPeriodLattice {N : ℕ} (x : Enhanced N) (hN : 0 < N) :
    PeriodLattice where
  periods := x.liftedPeriods
  discrete := by
    have hmul : ∀ z ∈ x.liftedPeriods, (N : ℂ) * z ∈ x.curve.periods := by
      intro z hz
      have hcard : Nat.card x.level •
          (⟨QuotientAddGroup.mk' x.curve.periods z, hz⟩ : x.level) = 0 :=
        card_nsmul_eq_zero'
      have hval := congrArg Subtype.val hcard
      rw [AddSubmonoidClass.coe_nsmul, ZeroMemClass.coe_zero, x.order,
        ← map_nsmul, nsmul_eq_mul, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff] at hval
      exact hval
    let φ : x.liftedPeriods → x.curve.periods := fun z => ⟨(N : ℂ) * z.1, hmul z.1 z.2⟩
    have hcont : Continuous φ := (continuous_const.mul continuous_subtype_val).subtype_mk _
    have hinj : Function.Injective φ := by
      intro a b hab
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      exact Subtype.ext (mul_left_cancel₀ hN0 (congrArg Subtype.val hab))
    have := x.curve.discrete
    exact DiscreteTopology.of_continuous_injective hcont hinj
  spans := top_unique <| x.curve.spans.symm.trans_le <|
    Submodule.span_mono (curve_le_liftedPeriods x)

private lemma enhancedToPeriodLattice_maps_periods {N : ℕ} (x : Enhanced N) (hN : 0 < N) :
    x.curve.periods ≤ (enhancedToPeriodLattice x hN).periods.comap (scale 1) := by
  intro z hz
  change scale 1 z ∈ x.liftedPeriods
  simpa [scale] using curve_le_liftedPeriods x hz

private lemma pointMap_one_ker {N : ℕ} (x : Enhanced N) (hN : 0 < N) :
    (pointMap (L := x.curve) (M := enhancedToPeriodLattice x hN) 1
      (enhancedToPeriodLattice_maps_periods x hN)).ker = x.level := by
  ext q
  refine Quotient.inductionOn q fun z => ?_
  change (pointMap (L := x.curve) (M := enhancedToPeriodLattice x hN) 1
      (enhancedToPeriodLattice_maps_periods x hN)
      (QuotientAddGroup.mk z) = 0) ↔ QuotientAddGroup.mk' x.curve.periods z ∈ x.level
  rw [pointMap, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff]
  change scale 1 z ∈ x.liftedPeriods ↔ QuotientAddGroup.mk' x.curve.periods z ∈ x.level
  simp [scale]
  rfl

private noncomputable def enhancedToIsogeny {N : ℕ} (x : Enhanced N) (hN : 0 < N) :
    CyclicIsogeny N where
  source := x.curve
  target := enhancedToPeriodLattice x hN
  scalar := 1
  maps_periods := enhancedToPeriodLattice_maps_periods x hN
  cyclic := by
    rw [pointMap_one_ker x hN]
    exact x.cyclic
  degree := by
    rw [pointMap_one_ker x hN]
    exact x.order

private lemma mem_enhanced_liftedPeriods_iff {N : ℕ} (f : CyclicIsogeny N) (z : ℂ) :
    z ∈ f.enhanced.liftedPeriods ↔ (f.scalar : ℂ) * z ∈ f.target.periods := by
  change pointMap f.scalar f.maps_periods (QuotientAddGroup.mk' f.source.periods z) = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, pointMap, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_150180.main := by
  intro N hN
  let toFun : Quot (@IsogenyIso N) → Quot (@EnhancedIso N) :=
    Quot.lift (fun f => Quot.mk _ f.enhanced) fun f g ⟨a, b, ha, hb, hcomm⟩ => by
      apply Quot.sound
      refine ⟨a, ha, fun z => ?_⟩
      have hmul : (g.scalar : ℂ) * (a : ℂ) = (b : ℂ) * (f.scalar : ℂ) := by
        simpa [Units.val_mul] using congrArg Units.val hcomm.symm
      rw [mem_enhanced_liftedPeriods_iff, mem_enhanced_liftedPeriods_iff]
      change (g.scalar : ℂ) * ((a : ℂ) * z) ∈ g.target.periods ↔ _
      rw [← mul_assoc, hmul, mul_assoc]
      exact hb ((f.scalar : ℂ) * z)
  let invFun : Quot (@EnhancedIso N) → Quot (@IsogenyIso N) :=
    Quot.lift (fun x => Quot.mk _ (enhancedToIsogeny x hN)) fun x y ⟨a, ha, ha_lift⟩ => by
      apply Quot.sound
      exact ⟨a, a, ha, ha_lift, by simp [enhancedToIsogeny]⟩
  have left_inv : Function.LeftInverse invFun toFun := by
    intro q
    refine Quot.inductionOn q fun f => Quot.sound ?_
    refine ⟨1, f.scalar, ?_, ?_, rfl⟩
    · intro z
      simp [enhancedToIsogeny, CyclicIsogeny.enhanced, scale]
    · intro z
      exact (mem_enhanced_liftedPeriods_iff f z).symm
  have right_inv : Function.RightInverse invFun toFun := by
    intro q
    refine Quot.inductionOn q fun x => Quot.sound ?_
    refine ⟨1, ?_, ?_⟩
    · intro z
      simp [enhancedToIsogeny, CyclicIsogeny.enhanced, scale]
    · intro z
      rw [mem_enhanced_liftedPeriods_iff]
      simp [enhancedToIsogeny, enhancedToPeriodLattice, scale]
  let e : Quot (@IsogenyIso N) ≃ Quot (@EnhancedIso N) :=
    ⟨toFun, invFun, left_inv, right_inv⟩
  exact ⟨e, fun _ => rfl, fun x => ⟨enhancedToIsogeny x hN, rfl, rfl, rfl, rfl⟩⟩
