import OMAStatements.S_mo_442954

open OMA.S_mo_442954

private theorem exists_unit_of_pderiv_closed {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (P : Series K n → Prop)
    (hder : ∀ i a, P a → P (MvPowerSeries.pderiv K i a))
    {a : Series K n} (ha : P a) (ha0 : a ≠ 0) :
    ∃ b, P b ∧ IsUnit b := by
  classical
  have coeff_step (d : Fin n →₀ ℕ) (i : Fin n) (b : Series K n)
      (hb : MvPowerSeries.coeff (d + Finsupp.single i 1) b ≠ 0) :
      MvPowerSeries.coeff d (MvPowerSeries.pderiv K i b) ≠ 0 := by
    rw [MvPowerSeries.coeff_pderiv]
    exact mul_ne_zero hb (by exact_mod_cast Nat.succ_ne_zero (d i))
  have from_coeff (d : Fin n →₀ ℕ) :
      ∀ b : Series K n, P b → MvPowerSeries.coeff d b ≠ 0 →
        ∃ c, P c ∧ IsUnit c := by
    induction d using Finsupp.induction₂ with
    | zero =>
        intro b hb hcoeff
        exact ⟨b, hb, MvPowerSeries.isUnit_iff_constantCoeff.mpr
          (isUnit_iff_ne_zero.mpr hcoeff)⟩
    | add_single i k d _ hk ih =>
        clear hk
        induction k with
        | zero => simpa using ih
        | succ k ihk =>
            intro b hb hcoeff
            rw [Finsupp.single_add, ← add_assoc] at hcoeff
            exact ihk _ (hder i b hb) (coeff_step _ i b hcoeff)
  by_contra! h
  apply ha0
  ext d
  rw [map_zero]
  by_contra hcoeff
  obtain ⟨c, hc, hunit⟩ := from_coeff d a ha hcoeff
  exact h c hc hunit

theorem OMA.solution : type_of% @OMA.S_mo_442954.main := by
  intro K _ _ n f hf
  classical
  obtain ⟨m, g, hf, hstable⟩ := hf
  let ι : Series K n →+* Fractions K n := includeSeries
  have ι_ne_zero {b : Series K n} (hb : b ≠ 0) : ι b ≠ 0 :=
    (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr hb
  -- Clearing the denominators of the generators clears the denominators of every expansion.
  let Clears (b : Series K n) : Prop :=
    ∀ z, HasPolynomialExpansion g z → ∃ c, ι c = ι b * z
  have common : ∃ b : Series K n, Clears b ∧ b ≠ 0 := by
    have representations (j : Fin m) :
        ∃ a b : Series K n, b ≠ 0 ∧ ι a / ι b = g j := by
      obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (Series K n) (g j)
      exact ⟨a, b, nonZeroDivisors.ne_zero hb, h⟩
    choose numer denom hdenom hrepr using representations
    let b := ∏ j, denom j
    have clears_gen (j : Fin m) : ∃ c, ι c = ι b * g j := by
      have hdvd : denom j ∣ b := Finset.dvd_prod_of_mem denom (Finset.mem_univ j)
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨k * numer j, ?_⟩
      calc
        ι (k * numer j) = ι k * (ι (numer j) / ι (denom j) * ι (denom j)) := by
          rw [map_mul, div_mul_cancel₀ _ (ι_ne_zero (hdenom j))]
        _ = ι b * g j := by
          rw [hk, map_mul, ← hrepr j]
          ac_rfl
    choose c hc using clears_gen
    refine ⟨b, ?_, Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hdenom j)⟩
    rintro z ⟨p, rfl⟩
    refine ⟨∑ j, (p j).toMvPowerSeries * c j, ?_⟩
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, hc, mul_left_comm]
  -- The quotient rule makes the common denominators stable under partial differentiation.
  have clears_pderiv (i : Fin n) (b : Series K n) (hb : Clears b) :
      Clears (MvPowerSeries.pderiv K i b) := by
    intro z hz
    by_cases hb0 : b = 0
    · subst b
      exact ⟨0, by simp⟩
    obtain ⟨a, ha⟩ := hb z hz
    have hb' := ι_ne_zero hb0
    have hfrac : ι a / ι b = z :=
      (div_eq_iff hb').mpr (ha.trans (mul_comm _ _))
    have hz' : HasPolynomialExpansion g (includeSeries a / includeSeries b) := by
      change HasPolynomialExpansion g (ι a / ι b)
      rwa [hfrac]
    obtain ⟨c, hc⟩ := hb _ (hstable i a b hb0 hz')
    refine ⟨MvPowerSeries.pderiv K i a - c, ?_⟩
    rw [map_sub, hc, ← hfrac]
    change ι (MvPowerSeries.pderiv K i a) -
      ι b * ((ι (MvPowerSeries.pderiv K i a) * ι b -
        ι a * ι (MvPowerSeries.pderiv K i b)) / (ι b) ^ 2) =
      ι (MvPowerSeries.pderiv K i b) * (ι a / ι b)
    field_simp
    ring
  obtain ⟨b, hb, hb0⟩ := common
  obtain ⟨u, hu, v, rfl⟩ := exists_unit_of_pderiv_closed Clears clears_pderiv hb hb0
  obtain ⟨c, hc⟩ := hu f hf
  refine ⟨(↑v⁻¹ : Series K n) * c, ?_⟩
  change ι ((↑v⁻¹ : Series K n) * c) = f
  rw [map_mul, hc, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
