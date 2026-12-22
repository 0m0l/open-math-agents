import OMAReductions.R_OeisA5258_conjecture_R2

-- Step OeisA5258.conjecture.R2.H1: hypothesis H1 of reduction OeisA5258.conjecture.R2
-- Credit: @EN1AK

open Polynomial

theorem OMA.solution : OMA.R_OeisA5258_conjecture_R2.H1 := by
  intro p d f hp h0 hl hs hhigh hred
  classical
  let : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  let ι := Int.castRingHom ℚ
  have hprim : f.IsPrimitive := by
    intro c hc
    exact isUnit_of_dvd_one (h0 ▸ (C_dvd_iff_dvd_coeff _ _).mp hc 0)
  have hni := mt (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hred
  have hnu : ¬ IsUnit f := by
    intro hu
    have he := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu)
    rw [h0, C_1] at he
    rw [he, leadingCoeff_one] at hl
    exact hp.not_dvd_one (by exact_mod_cast hl)
  rw [irreducible_iff] at hni
  simp only [hnu, not_false_eq_true, true_and] at hni
  push Not at hni
  obtain ⟨a, b, hab, hua, hub⟩ := hni
  have hdeg : (f.map φ).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hhigh k hk)
  have hmod : f.map φ ≠ 0 := by
    intro hz
    have he := congrArg (fun z : (ZMod p)[X] => z.coeff 0) hz
    simp [coeff_map, h0] at he
  have build (a b : ℤ[X]) (hab : f = a * b) (hu : ¬ IsUnit a)
      (ha : ¬ (p : ℤ) ∣ a.leadingCoeff) :
      ∃ g : ℚ[X], g ∣ f.map ι ∧ 0 < g.natDegree ∧ g.natDegree ≤ d := by
    refine ⟨a.map ι, ⟨b.map ι, by rw [hab, Polynomial.map_mul]⟩, ?_, ?_⟩
    · rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
      by_contra! h
      have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
      apply hu
      have hpr := isPrimitive_of_dvd hprim (show a ∣ f from ⟨b, hab⟩)
      exact he ▸ isUnit_C.mpr (hpr _ (he ▸ dvd_refl _))
    · have hkeep : (a.map φ).natDegree = a.natDegree := natDegree_map_eq_iff.mpr
        (Or.inl (fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)))
      have hprod : f.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
      have hne := mul_ne_zero_iff.mp (hprod ▸ hmod)
      rw [hprod, natDegree_mul hne.1 hne.2, hkeep] at hdeg
      rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
      omega
  by_cases ha : (p : ℤ) ∣ a.leadingCoeff
  · apply build b a (hab.trans (mul_comm _ _)) hub
    intro hb
    apply hs
    rw [hab, leadingCoeff_mul, pow_two]
    exact mul_dvd_mul ha hb
  · exact build a b hab hua ha
