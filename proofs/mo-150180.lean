import OMAStatements.S_mo_150180

namespace OMA.P_mo_150180

open OMA.S_mo_150180

variable {N : ℕ}

private lemma scale_one (z : ℂ) : scale 1 z = z := by
  change (1 : ℂ) * z = z
  exact one_mul z

private lemma scale_mul (a b : ℂˣ) (z : ℂ) :
    scale (a * b) z = scale a (scale b z) := by
  change ((a : ℂ) * (b : ℂ)) * z = (a : ℂ) * ((b : ℂ) * z)
  exact mul_assoc _ _ _

private lemma pointMap_mk_zero {L M : PeriodLattice} {a : ℂˣ}
    {h : L.periods ≤ M.periods.comap (scale a)} (z : ℂ) :
    pointMap a h (QuotientAddGroup.mk' L.periods z) = 0 ↔
      scale a z ∈ M.periods :=
  QuotientAddGroup.eq_zero_iff _

private lemma lifted_kernel (f : CyclicIsogeny N) (z : ℂ) :
    z ∈ f.enhanced.liftedPeriods ↔ scale f.scalar z ∈ f.target.periods :=
  pointMap_mk_zero z

private lemma original_periods (x : Enhanced N) :
    x.curve.periods ≤ x.liftedPeriods := by
  intro z hz
  change QuotientAddGroup.mk' x.curve.periods z ∈ x.level
  have he : QuotientAddGroup.mk' x.curve.periods z = 0 :=
    (QuotientAddGroup.eq_zero_iff z).mpr hz
  rw [he]
  exact x.level.zero_mem

private lemma multiple_mem_periods (x : Enhanced N) {z : ℂ}
    (hz : z ∈ x.liftedPeriods) : (N : ℂ) * z ∈ x.curve.periods := by
  let v : x.level := ⟨QuotientAddGroup.mk' x.curve.periods z, hz⟩
  have hv : N • v = 0 := by
    have h : Nat.card x.level • v = 0 := card_nsmul_eq_zero'
    simpa only [x.order] using h
  apply (QuotientAddGroup.eq_zero_iff ((N : ℂ) * z)).mp
  change QuotientAddGroup.mk' x.curve.periods ((N : ℂ) * z) = 0
  rw [← nsmul_eq_mul, map_nsmul]
  exact congrArg (fun w : x.level => (w : Point x.curve)) hv

private def quotientLattice (hN : 0 < N) (x : Enhanced N) : PeriodLattice where
  periods := x.liftedPeriods
  spans := top_unique (by
    rw [← x.curve.spans]
    exact Submodule.span_mono (original_periods x))
  discrete := by
    let _ : DiscreteTopology x.curve.periods := x.curve.discrete
    let m : ℂ → ℂ := fun z => (N : ℂ) * z
    have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hd : DiscreteTopology (m ⁻¹' (x.curve.periods : Set ℂ)) :=
      DiscreteTopology.preimage_of_continuous_injective _
        (continuous_const.mul continuous_id) (mul_right_injective₀ hn)
    exact hd.of_subset (fun _ hz => multiple_mem_periods x hz)

private lemma quotientMaps (hN : 0 < N) (x : Enhanced N) :
    x.curve.periods ≤ (quotientLattice hN x).periods.comap (scale 1) := by
  intro z hz
  change scale 1 z ∈ x.liftedPeriods
  rw [scale_one]
  exact original_periods x hz

private lemma quotientKernel (hN : 0 < N) (x : Enhanced N) :
    (pointMap 1 (quotientMaps hN x)).ker = x.level := by
  apply AddSubgroup.ext
  intro p
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective x.curve.periods p
  change pointMap 1 (quotientMaps hN x) (QuotientAddGroup.mk' x.curve.periods z) = 0 ↔
    z ∈ x.liftedPeriods
  rw [pointMap_mk_zero, scale_one]
  rfl

private def quotientIsogeny (hN : 0 < N) (x : Enhanced N) : CyclicIsogeny N where
  source := x.curve
  target := quotientLattice hN x
  scalar := 1
  maps_periods := quotientMaps hN x
  cyclic := by rw [quotientKernel]; exact x.cyclic
  degree := by rw [quotientKernel]; exact x.order

private lemma enhanced_respects {f g : CyclicIsogeny N} (h : IsogenyIso f g) :
    EnhancedIso f.enhanced g.enhanced := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  refine ⟨a, ha, fun z => ?_⟩
  rw [lifted_kernel, lifted_kernel]
  calc
    scale g.scalar (scale a z) ∈ g.target.periods ↔
        scale b (scale f.scalar z) ∈ g.target.periods := by
          simp only [← scale_mul, hab]
    _ ↔ scale f.scalar z ∈ f.target.periods := hb _

private lemma quotient_respects (hN : 0 < N) {x y : Enhanced N}
    (h : EnhancedIso x y) : IsogenyIso (quotientIsogeny hN x) (quotientIsogeny hN y) := by
  obtain ⟨a, ha, hb⟩ := h
  exact ⟨a, a, ha, hb, by simp [quotientIsogeny]⟩

private lemma quotient_enhanced (hN : 0 < N) (f : CyclicIsogeny N) :
    IsogenyIso (quotientIsogeny hN f.enhanced) f := by
  refine ⟨1, f.scalar, ?_, ?_, ?_⟩
  · intro z
    simp only [scale_one]
    rfl
  · exact fun z => (lifted_kernel f z).symm
  · simp [quotientIsogeny]

private lemma enhanced_quotient (hN : 0 < N) (x : Enhanced N) :
    EnhancedIso (quotientIsogeny hN x).enhanced x := by
  refine ⟨1, ?_, ?_⟩
  · intro z
    simp only [scale_one]
    rfl
  · intro z
    simp only [scale_one]
    change z ∈ x.liftedPeriods ↔
      QuotientAddGroup.mk' x.curve.periods z ∈ (pointMap 1 (quotientMaps hN x)).ker
    rw [quotientKernel]
    rfl

private def correspondence (hN : 0 < N) :
    Quot (@IsogenyIso N) ≃ Quot (@EnhancedIso N) where
  toFun := Quot.lift (fun f => Quot.mk _ f.enhanced)
    (fun _ _ h => Quot.sound (enhanced_respects h))
  invFun := Quot.lift (fun x => Quot.mk _ (quotientIsogeny hN x))
    (fun _ _ h => Quot.sound (quotient_respects hN h))
  left_inv := fun q => Quot.inductionOn q (fun f => Quot.sound (quotient_enhanced hN f))
  right_inv := fun q => Quot.inductionOn q (fun x => Quot.sound (enhanced_quotient hN x))

theorem solution : type_of% @OMA.S_mo_150180.main := by
  intro N hN
  refine ⟨correspondence hN, fun _ => rfl, fun x => ?_⟩
  exact ⟨quotientIsogeny hN x, rfl, rfl, rfl, rfl⟩

end OMA.P_mo_150180

theorem OMA.solution : type_of% @OMA.S_mo_150180.main :=
  OMA.P_mo_150180.solution
