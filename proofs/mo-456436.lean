import OMAStatements.S_mo_456436

/- Counterexample to the Frobenius–Tor inequality, statement #173789.
Take the complete DVR F₂[[X]], the free module of rank one, and the residue
field. Frobenius preserves the free module upon base change. In degree zero,
both Tor modules have length one, while the proposed factor is two. -/

open OMA.S_mo_456436 CategoryTheory MonoidalCategory

universe u

private lemma completeIntersection (K : Type u) [Field K] :
    IsCompleteIntersection (PowerSeries K) := by
  let R := PowerSeries K
  let I := IsLocalRing.maximalIdeal R
  have : IsAdicComplete I R := by
    dsimp [I, R]
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  let f := algebraMap R (AdicCompletion I R)
  have bij : Function.Bijective f := AdicCompletion.of_bijective I R
  exact ⟨R, inferInstance, inferInstance, f, [], bij.surjective,
    RingTheory.Sequence.IsRegular.nil R R, by simpa only [Ideal.ofList_nil] using (RingHom.injective_iff_ker_eq_bot f).mp bij.injective⟩

private noncomputable def torZero {R : Type u} [CommRing R] (M N : ModuleCat.{u} R) :
    tor 0 M N ≃ₗ[R] TensorProduct R M N :=
  (((tensoringLeft (ModuleCat R)).obj M).leftDerivedZeroIsoSelf.app N).toLinearEquiv

private lemma counterexample : ¬ (type_of% @OMA.S_mo_456436.main.{u}) := by
  intro claim
  let K := ULift.{u} (ZMod 2)
  let R := PowerSeries K
  have : CharP R 2 := charP_of_injective_ringHom (PowerSeries.C_injective (R := K)) 2
  let I := IsLocalRing.maximalIdeal R
  let M := ModuleCat.of R R
  let N := ModuleCat.of R (R ⧸ I)
  have dimR : ringKrullDim R = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one R
  have dimM : moduleDim M = 1 := by
    change ringKrullDim (R ⧸ Module.annihilator R R) = 1
    rw [← Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      Module.supportDim_self_eq_ringKrullDim, dimR]
  have dimN : moduleDim N = 0 := by
    change ringKrullDim (R ⧸ Module.annihilator R (R ⧸ I)) = 0
    rw [Ideal.annihilator_quotient]
    exact ringKrullDim_eq_zero_of_field (IsLocalRing.ResidueField R)
  have len : Module.length R N = 1 := by
    apply Module.length_eq_one_iff.mpr
    exact isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (inferInstance : I.IsMaximal))
  have unitTensor : TensorProduct R M N ≃ₗ[R] N := TensorProduct.lid R N
  have before : Module.length R (TensorProduct R M N) = 1 := unitTensor.length_eq.trans len
  have free : M ≅ frobeniusModule 2 M :=
    Functor.Monoidal.εIso (ModuleCat.extendScalars (frobenius R 2))
  have after := ((Tor (ModuleCat R) 0).mapIso free).app N
  have same : Module.length R (tor 0 M N) = Module.length R (tor 0 (frobeniusModule 2 M) N) :=
    after.toLinearEquiv.length_eq
  have bad := claim R 2 (completeIntersection K) 1 (by exact dimR) M N
    (by rw [before]; exact ENat.natCast_lt_top 1) (by simp [dimM, dimN]) 0
  rw [← same, (torZero M N).length_eq, before] at bad
  norm_num at bad

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456436.main) := counterexample
