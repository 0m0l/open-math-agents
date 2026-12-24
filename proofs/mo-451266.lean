import OMAStatements.S_mo_451266

open OMA.S_mo_451266

theorem OMA.solution : type_of% @OMA.S_mo_451266.main := by
  intro A _ _ _ _ _ _ V B hself hjordan
  have scalar_inj : Function.Injective (fun z : ℂ => z • (1 : A)) :=
    smul_left_injective ℂ one_ne_zero
  have hsquare : ∀ a ∈ V, a * a = (B a a : ℂ) • (1 : A) := by
    intro a ha
    have h := hjordan a ha a ha
    push_cast at h
    rw [← two_smul ℂ (a * a), mul_smul] at h
    exact (IsUnit.smul_left_cancel (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0))).mp h
  have hnonneg : ∀ a ∈ V, 0 ≤ B a a := by
    intro a ha
    by_contra! hneg
    let r := Real.sqrt (-B a a)
    let z : ℂ := (r : ℂ) * Complex.I
    have hr : 0 < r := Real.sqrt_pos.2 (neg_pos.mpr hneg)
    have hr_sq : r ^ 2 = -B a a := Real.sq_sqrt (by linarith)
    have hz_ne : z ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hr.ne') Complex.I_ne_zero
    have hz_star : star z = -z := by
      simp [z, Complex.star_def]
    have hz_sq : z * z = (B a a : ℂ) := by
      have hc : (r : ℂ) ^ 2 = -(B a a : ℂ) := by exact_mod_cast hr_sq
      calc
        z * z = (r : ℂ) ^ 2 * (Complex.I * Complex.I) := by dsimp [z]; ring
        _ = (B a a : ℂ) := by rw [hc, Complex.I_mul_I]; ring
    have hstar : star (a + z • (1 : A)) = a - z • (1 : A) := by
      rw [star_add, star_smul, hself a ha, hz_star, star_one, neg_smul, sub_eq_add_neg]
    have hzero : a + z • (1 : A) = 0 := by
      apply (CStarRing.star_mul_self_eq_zero_iff _).mp
      rw [hstar, sub_mul, mul_add, mul_add]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        mul_one, one_mul, smul_smul, hsquare a ha, hz_sq]
      abel
    have ha_eq : a = z • (1 : A) :=
      sub_eq_zero.mp (hstar.symm.trans (by rw [hzero, star_zero]))
    rw [ha_eq, ← add_smul, ← zero_smul ℂ (1 : A)] at hzero
    have hz_sum : z + z = 0 := scalar_inj hzero
    exact hz_ne (by linear_combination (1 / 2 : ℂ) * hz_sum)
  have hnorm : ∀ a ∈ V, ‖a‖ ^ 2 = B a a := by
    intro a ha
    calc
      ‖a‖ ^ 2 = ‖a * a‖ := (IsSelfAdjoint.norm_mul_self (hself a ha)).symm
      _ = B a a := by
        rw [hsquare a ha, norm_smul, CStarRing.norm_one, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg a ha)]
  refine ⟨hsquare, ?_, ?_⟩
  · intro a ha
    refine ⟨hnonneg a ha, hnorm a ha, ?_⟩
    rw [← hnorm a ha, pow_eq_zero_iff (by decide : 2 ≠ 0), norm_eq_zero]
  · intro a ha b hb
    have habAdd := V.add_mem ha hb
    have habSub := V.sub_mem ha hb
    rw [hnorm _ habAdd, hnorm _ habSub, hnorm a ha, hnorm b hb]
    apply Complex.ofReal_injective
    apply scalar_inj
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      two_mul, add_smul, ← hsquare _ habAdd, ← hsquare _ habSub,
      ← hsquare a ha, ← hsquare b hb]
    noncomm_ring
