import OMAStatements.S_mo_319169

open OMA.S_mo_319169
open IsLocalRing
open scoped Polynomial

namespace OMA.P_mo_319169

noncomputable section

private abbrev evalOne : ℂ[X] →+* ℂ := Polynomial.evalRingHom 1

private theorem evalOne_surjective : Function.Surjective evalOne := by
  intro a
  exact ⟨Polynomial.C a, by simp [evalOne]⟩

private abbrev basePrime : Ideal ℂ[X] := RingHom.ker evalOne

private instance : basePrime.IsMaximal := RingHom.ker_isMaximal_of_surjective _ evalOne_surjective

private theorem basePrime_ne_bot : basePrime ≠ ⊥ := by
  intro h
  have hm : (Polynomial.X - 1 : ℂ[X]) ∈ basePrime := by simp [evalOne, RingHom.mem_ker]
  have hz : (Polynomial.X - 1 : ℂ[X]) = 0 := by simpa [h] using hm
  have hc := congrArg (fun f : ℂ[X] => f.coeff 1) hz
  simp [Polynomial.coeff_one] at hc

private abbrev Base := Localization.AtPrime (R := ℂ[X]) basePrime

private instance : IsDiscreteValuationRing Base :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ basePrime_ne_bot _

private instance : IsAlgClosed (ResidueField Base) :=
  IsAlgClosed.of_ringEquiv ℂ (ResidueField Base) <|
    (RingHom.quotientKerEquivOfSurjective evalOne_surjective).symm.trans
      (IsLocalization.AtPrime.equivQuotMaximalIdeal basePrime Base)

private abbrev baseVariable : Base := algebraMap ℂ[X] Base Polynomial.X

private theorem baseVariable_sub_one_mem : baseVariable - 1 ∈ maximalIdeal Base := by
  rw [← map_one (algebraMap ℂ[X] Base), ← map_sub]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Base basePrime _).2
    (by simp [evalOne, RingHom.mem_ker])

private theorem ratFuncDenominator (d : basePrime.primeCompl) :
    IsUnit (algebraMap ℂ[X] (RatFunc ℂ) d) := by
  apply isUnit_iff_ne_zero.mpr
  rw [map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))]
  intro h
  apply d.property
  change (d : ℂ[X]) ∈ basePrime
  rw [h]
  exact basePrime.zero_mem

private noncomputable def intoRatFunc : Base →+* RatFunc ℂ :=
  IsLocalization.lift (S := Base) ratFuncDenominator

private theorem baseVariable_not_square (a : Base) : a ^ 2 ≠ baseVariable := by
  intro ha
  have hm := congrArg intoRatFunc ha
  change intoRatFunc (a ^ 2) = intoRatFunc (algebraMap ℂ[X] Base Polynomial.X) at hm
  have hx : intoRatFunc (algebraMap ℂ[X] Base Polynomial.X) = RatFunc.X := by
    exact (IsLocalization.lift_eq (S := Base) ratFuncDenominator Polynomial.X).trans
      RatFunc.algebraMap_X
  rw [map_pow, hx] at hm
  have hn : intoRatFunc a ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide)] at hm
    exact RatFunc.X_ne_zero hm.symm
  have hd : RatFunc.intDegree (intoRatFunc a ^ 2) = RatFunc.intDegree (RatFunc.X : RatFunc ℂ) :=
    congrArg RatFunc.intDegree hm
  rw [pow_two, RatFunc.intDegree_mul hn hn, RatFunc.intDegree_X] at hd
  omega

private abbrev Surface := Base[X]

private abbrev atZero : Surface →+* Base := Polynomial.constantCoeff

private abbrev closedPoint : Ideal Surface := (maximalIdeal Base).comap atZero

private instance : closedPoint.IsMaximal :=
  Ideal.comap_isMaximal_of_surjective atZero fun a => ⟨Polynomial.C a, by simp [atZero]⟩

private theorem closedPoint_over : closedPoint.comap (algebraMap Base Surface) = maximalIdeal Base := by
  ext a
  simp [closedPoint, atZero, Polynomial.algebraMap_eq]

private theorem surface_dim : ringKrullDim Surface = 2 := by
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, IsDiscreteValuationRing.ringKrullDim_eq_one]
  norm_num

private theorem surface_semistable : SemistableFiber (ResidueField Base) (SpecialFiber Base Surface) := by
  let e : SpecialFiber Base Surface ≃+* (ResidueField Base)[X] :=
    (polyEquivTensor Base (ResidueField Base)).symm.toRingEquiv
  let : IsRegularRing (SpecialFiber Base Surface) := IsRegularRing.of_ringEquiv e.symm
  refine ⟨?_, ?_, fun q _ => Or.inl inferInstance⟩
  · exact isReduced_of_injective e.toRingHom e.injective
  · rw [ringKrullDim_eq_of_ringEquiv e, Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field]
    simp

private abbrev Local := Localization.AtPrime (R := Surface) closedPoint

private instance : CommRing Local :=
  OreLocalization.instCommRing (R := Surface) (S := closedPoint.primeCompl)

private instance : IsNoetherianRing Local :=
  IsLocalization.isNoetherianRing closedPoint.primeCompl Local inferInstance

private abbrev Complete := AdicCompletion (R := Local) (maximalIdeal Local) Local

private instance : IsLocalRing Complete :=
  AdicCompletion.isLocalRing_of_fg (maximalIdeal Local).fg_of_isNoetherianRing

private instance : IsAdicComplete (maximalIdeal Complete) Complete :=
  AdicCompletion.isAdicComplete_of_fg (maximalIdeal Local).fg_of_isNoetherianRing

/-- Hensel’s lemma lifts the simple residue root of the square-root equation at one. -/
private theorem baseVariable_square_in_completion :
    ∃ z : Complete, z ^ 2 = algebraMap Base Complete baseVariable := by
  let a : Complete := algebraMap Base Complete baseVariable
  let f : Complete[X] := Polynomial.X ^ 2 - Polynomial.C a
  have hmem : a - 1 ∈ maximalIdeal Complete := by
    have hi : algebraMap Base Local (baseVariable - 1) ∈ maximalIdeal Local := by
      apply (IsLocalization.AtPrime.to_map_mem_maximal_iff Local closedPoint _).2
      change baseVariable - 1 ∈ closedPoint.comap (algebraMap Base Surface)
      rw [closedPoint_over]
      exact baseVariable_sub_one_mem
    rw [AdicCompletion.maximalIdeal_eq_map]
    have hm : algebraMap Base Complete (baseVariable - 1) ∈
        (maximalIdeal Local).map (algebraMap Local Complete) := by
      rw [IsScalarTower.algebraMap_apply Base Local Complete]
      exact Ideal.mem_map_of_mem (algebraMap Local Complete) hi
    rw [map_sub, map_one] at hm
    exact hm
  have htwo : IsUnit (2 : Complete) := by
    let g : ℂ →+* Complete := (algebraMap Base Complete).comp
      ((algebraMap ℂ[X] Base).comp Polynomial.C)
    have hh : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using hh.map g
  have heval : f.eval 1 = 1 - a := by simp [f]
  have hzero : f.eval 1 ∈ maximalIdeal Complete := by
    rw [heval, ← neg_sub a 1]
    exact (maximalIdeal Complete).neg_mem hmem
  have hder : f.derivative.eval 1 = 2 := by
    simp [f, one_add_one_eq_two]
  obtain ⟨z, hz, _⟩ :=
    HenselianRing.is_henselian (R := Complete) (I := maximalIdeal Complete) f
      (Polynomial.monic_X_pow_sub_C a (by decide)) 1 hzero
      (hder.symm ▸ htwo.map (Ideal.Quotient.mk (maximalIdeal Complete)))
  exact ⟨z, by simpa [Polynomial.IsRoot, f, sub_eq_zero] using hz⟩

private theorem no_smooth_model : ¬ Nonempty (Complete ≃ₐ[Base] PowerSeries Base) := by
  rintro ⟨e⟩
  obtain ⟨z, hz⟩ := baseVariable_square_in_completion
  let g : Complete →+* Base := PowerSeries.constantCoeff.comp e.toRingHom
  have h := congrArg g hz
  have hc : g (algebraMap Base Complete baseVariable) = baseVariable := by
    change PowerSeries.constantCoeff (e (algebraMap Base Complete baseVariable)) = baseVariable
    rw [e.commutes]
    simp
  exact baseVariable_not_square (g z) (by rwa [map_pow, hc] at h)

private noncomputable def atZeroLocal : Local →+* Base :=
  IsLocalization.lift (M := closedPoint.primeCompl) (g := atZero) fun u =>
    IsLocalRing.notMem_maximalIdeal.mp u.property

private theorem atZeroLocal_base (a : Base) : atZeroLocal (algebraMap Base Local a) = a := by
  rw [IsScalarTower.algebraMap_apply Base Surface Local, atZeroLocal, IsLocalization.lift_eq]
  simp [atZero, Polynomial.algebraMap_eq]

private theorem atZeroLocal_maximal :
    (maximalIdeal Local).map atZeroLocal ≤ maximalIdeal Base := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal closedPoint Local, Ideal.map_map, Ideal.map_le_iff_le_comap]
  intro x hx
  change atZeroLocal (algebraMap Surface Local x) ∈ maximalIdeal Base
  rw [atZeroLocal, IsLocalization.lift_eq]
  exact hx

private abbrev SecondQuotient := Base ⧸ maximalIdeal Base ^ 2

private theorem atZeroLocal_maximal_sq :
    maximalIdeal Local ^ 2 ≤ (maximalIdeal Base ^ 2).comap atZeroLocal := by
  apply Ideal.map_le_iff_le_comap.mp
  exact (Ideal.map_pow atZeroLocal (maximalIdeal Local) 2).le.trans <| by
    simpa only [pow_two] using Ideal.mul_mono atZeroLocal_maximal atZeroLocal_maximal

private noncomputable def toSecondQuotient : Complete →+* SecondQuotient :=
  (Ideal.quotientMap (maximalIdeal Base ^ 2) atZeroLocal atZeroLocal_maximal_sq).comp
    (AdicCompletion.evalₐ (maximalIdeal Local) 2).toRingHom

private theorem toSecondQuotient_base (a : Base) :
    toSecondQuotient (algebraMap Base Complete a) = Ideal.Quotient.mk _ a := by
  rw [IsScalarTower.algebraMap_apply Base Local Complete]
  simp [toSecondQuotient, AdicCompletion.algebraMap_apply, atZeroLocal_base]

private theorem uniformizer_survives (π : Base) (hπ : Ideal.span {π} = maximalIdeal Base) :
    Ideal.Quotient.mk (maximalIdeal Base ^ 2) π ≠ 0 := by
  intro hz
  have hmem : π ∈ maximalIdeal Base ^ 2 := (Ideal.Quotient.eq_zero_iff_mem).mp hz
  rw [← hπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨a, ha⟩ := hmem
  have hn : π ≠ 0 := by
    intro he
    have hbot : maximalIdeal Base = ⊥ := by simpa [he] using hπ.symm
    exact IsDiscreteValuationRing.not_a_field Base hbot
  have hu : IsUnit π := isUnit_of_dvd_one ⟨a, mul_left_cancel₀ hn (by
    calc
      π * 1 = π := mul_one _
      _ = π ^ 2 * a := ha
      _ = π * (π * a) := by ring)⟩
  have hπm : π ∈ maximalIdeal Base := hπ ▸ Ideal.mem_span_singleton_self π
  exact (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hπm)) hu

/-- The nodal equation would kill the uniformizer in the second quotient. -/
private theorem no_nodal_model (π : Base) (hπ : Ideal.span {π} = maximalIdeal Base) :
    ¬ Nonempty (Complete ≃ₐ[Base] NodeModel Base π) := by
  rintro ⟨e⟩
  let J : Ideal (MvPowerSeries (Fin 2) Base) :=
    Ideal.span {MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) -
      algebraMap Base (MvPowerSeries (Fin 2) Base) π}
  let g : MvPowerSeries (Fin 2) Base →+* SecondQuotient :=
    toSecondQuotient.comp (e.symm.toRingHom.comp (Ideal.Quotient.mk J))
  have hg (a : Base) :
      g (algebraMap Base (MvPowerSeries (Fin 2) Base) a) = Ideal.Quotient.mk _ a := by
    change toSecondQuotient (e.symm (algebraMap Base (NodeModel Base π) a)) = _
    rw [e.symm.commutes, toSecondQuotient_base]
  have hsurj : Function.Surjective g := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨algebraMap Base (MvPowerSeries (Fin 2) Base) a, hg a⟩
  let : Nontrivial SecondQuotient := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal Base).ne_top (Ideal.pow_le_self (by decide)))
  have hX (i : Fin 2) : ¬ IsUnit (g (MvPowerSeries.X i)) := by
    intro hu
    obtain ⟨b, hb⟩ := hsurj (↑(hu.unit⁻¹) : SecondQuotient)
    have hunit : IsUnit (1 - b * MvPowerSeries.X i) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      simp
    have hz : g (1 - b * MvPowerSeries.X i) = 0 := by
      rw [map_sub, map_one, map_mul, hb, sub_eq_zero]
      exact ((Units.inv_mul_eq_one).2 hu.unit_spec).symm
    exact not_isUnit_zero (hz ▸ hunit.map g)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g (MvPowerSeries.X (0 : Fin 2)))
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (g (MvPowerSeries.X (1 : Fin 2)))
  have ham : a ∈ maximalIdeal Base := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro h
    exact hX 0 (ha ▸ h.map (Ideal.Quotient.mk (maximalIdeal Base ^ 2)))
  have hbm : b ∈ maximalIdeal Base := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro h
    exact hX 1 (hb ▸ h.map (Ideal.Quotient.mk (maximalIdeal Base ^ 2)))
  have hab : g (MvPowerSeries.X (0 : Fin 2)) * g (MvPowerSeries.X (1 : Fin 2)) = 0 := by
    rw [← ha, ← hb, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
    exact Ideal.mul_mem_mul ham hbm
  have heq : g (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) -
      algebraMap Base (MvPowerSeries (Fin 2) Base) π) = 0 := by
    change toSecondQuotient (e.symm (Ideal.Quotient.mk J _)) = 0
    rw [Ideal.Quotient.mk_singleton_self, map_zero, map_zero]
  rw [map_sub, map_mul, hab, hg, zero_sub, neg_eq_zero] at heq
  exact uniformizer_survives π hπ heq

private theorem surface_regular : IsRegularLocalRing Local := by
  exact @IsRegularRing.isRegularLocalRing_localization Surface
    (inferInstanceAs (CommRing Base[X])) (Polynomial.isRegularRing_of_isRegularRing Base)
    closedPoint inferInstance

end

end OMA.P_mo_319169

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319169.main) := by
  intro h
  open OMA.P_mo_319169 in
  rcases h Base Surface surface_dim surface_semistable closedPoint closedPoint_over surface_regular with
    hs | ⟨π, hπ, hn⟩
  · exact no_smooth_model hs
  · exact no_nodal_model π hπ hn
