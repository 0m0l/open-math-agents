import OMAStatements.S_mo_326516

open OMA.S_mo_326516

universe u

private theorem series_add_eq_zero {a b : PowerSeries OrdinalCoefficients.{u}} :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hc (n : ℕ) (m : Ordinal.{u} →₀ ℕ) :
        MvPolynomial.coeff m (PowerSeries.coeff n a) = 0 ∧
          MvPolynomial.coeff m (PowerSeries.coeff n b) = 0 := by
      have hn := congrArg (PowerSeries.coeff n) h
      rw [map_add, map_zero] at hn
      simpa only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero, Nat.add_eq_zero_iff]
        using congrArg (MvPolynomial.coeff m) hn
    exact ⟨PowerSeries.ext fun n => MvPolynomial.ext _ _ fun m => by simpa using (hc n m).1,
      PowerSeries.ext fun n => MvPolynomial.ext _ _ fun m => by simpa using (hc n m).2⟩
  · rintro ⟨rfl, rfl⟩
    exact add_zero 0

/-- Two series are equivalent if they are both zero or both nonzero. -/
private def seriesZeroCongruence : RingCon (PowerSeries OrdinalCoefficients.{u}) where
  r a b := a = 0 ↔ b = 0
  iseqv := ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
  add' := fun hab hcd =>
    series_add_eq_zero.trans ((hab.and hcd).trans series_add_eq_zero.symm)
  mul' := fun hab hcd =>
    mul_eq_zero.trans ((hab.or hcd).trans mul_eq_zero.symm)

theorem OMA.solution : type_of% @OMA.S_mo_326516.main := by
  intro p
  classical
  have noInverse : ¬ ∃ s : OrdinalSeriesQuotient p, 1 + s = 0 := by
    let f : PowerSeries OrdinalCoefficients →+* PowerSeries OrdinalCoefficients :=
      if p = 0 then PowerSeries.C.comp PowerSeries.constantCoeff else RingHom.id _
    have hle : seriesCongruence p ≤ seriesZeroCongruence.comap f := by
      apply RingCon.ringConGen_le.mpr
      rintro a b ⟨rfl, rfl⟩
      change f PowerSeries.X = 0 ↔ f (PowerSeries.C p) = 0
      by_cases hp : p = 0
      · simp [f, hp]
      · have hCp : PowerSeries.C p ≠ 0 := by
          intro h
          apply hp
          simpa using congrArg PowerSeries.constantCoeff h
        simp [f, hp, PowerSeries.X_ne_zero, hCp]
    rintro ⟨s, hs⟩
    obtain ⟨s, rfl⟩ := (seriesCongruence p).mk'_surjective s
    change (↑(1 + s) : OrdinalSeriesQuotient p) = ↑(0 : PowerSeries OrdinalCoefficients) at hs
    have h := hle ((seriesCongruence p).eq.mp hs)
    change (f (1 + s) = 0 ↔ f 0 = 0) at h
    rw [map_add, map_one, map_zero] at h
    exact one_ne_zero (series_add_eq_zero.mp (h.mpr rfl)).1
  refine ⟨noInverse, ?_⟩
  rintro ⟨e⟩
  apply noInverse
  refine ⟨e.symm (-1), e.injective ?_⟩
  simp
