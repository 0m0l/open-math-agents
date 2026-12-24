import OMAStatements.S_mo_344453
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_344453.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq d hd α β hα hβ
    have hsq_nn : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
    have hnorm_sq : ‖(Real.sqrt q : ℂ)‖ = Real.sqrt q := by
      rw [Complex.norm_real, Real.norm_of_nonneg hsq_nn]
    have hpow_sq : (Real.sqrt q) ^ d = Real.sqrt (q ^ d) :=
      (Real.sqrt_eq_iff_eq_sq (pow_nonneg hq.le d) (pow_nonneg hsq_nn d)).mpr
        (by rw [← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt hq.le]) |>.symm
    have hβ_norm : ‖β‖ = 1 := by
      have hp : ‖β‖ ^ d = 1 := by rw [← norm_pow, hβ, hα]
      have hpos : 0 ≤ ‖β‖ := norm_nonneg β
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ‖β‖ ^ d < 1 ^ d := pow_lt_pow_left₀ hlt hpos (by omega)
        rw [one_pow] at this; linarith
      · have : (1 : ℝ) ^ d < ‖β‖ ^ d := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
        rw [one_pow] at this; linarith
    refine ⟨by rw [norm_mul, hnorm_sq, hα, mul_one],
            by rw [norm_mul, norm_pow, hnorm_sq, hα, mul_one, hpow_sq],
            by rw [norm_mul, hnorm_sq, hβ_norm, mul_one]⟩
  · intro d hd ζ hζ c T
    set u : ℂ := c * T
    by_cases hu : u = 0
    · simp_rw [mul_assoc (ζ ^ _)]
      simp only [show c * T = 0 from hu, mul_zero, sub_zero, Finset.prod_const_one]
      rw [← mul_pow, show c * T = 0 from hu, zero_pow (by omega : d ≠ 0), sub_zero]
    · have hpoly : (Polynomial.X ^ d - 1 : Polynomial ℂ) =
          ∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
        have hpos : 0 < d := by omega
        have hroots : ∀ j ∈ Finset.range d,
            (Polynomial.X ^ d - 1 : Polynomial ℂ).IsRoot (ζ ^ j) := fun j _ ↦ by
          rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm j d, pow_mul,
            hζ.pow_eq_one, one_pow, sub_self]
        have hnodup : (Finset.range d).toList.Nodup := Finset.nodup_toList _
        have hinj : Set.InjOn (fun j ↦ ζ ^ j) (Finset.range d : Set ℕ) := by
          intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_range] at ha hb
          exact hζ.pow_inj ha hb hab
        have hdvd : (∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (ζ ^ j))) ∣
            (Polynomial.X ^ d - 1 : Polynomial ℂ) := by
          refine Finset.prod_dvd_of_coprime ?_ fun j hj ↦ ?_
          · intro a ha b hb hne
            have hval : ζ ^ a ≠ ζ ^ b := fun heq ↦ hne (hinj ha hb heq)
            exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hval).isUnit
          · exact Polynomial.dvd_iff_isRoot.mpr (hroots j hj)
        have hm1 : (Polynomial.X ^ d - 1 : Polynomial ℂ).Monic :=
          Polynomial.monic_X_pow_sub_C 1 (by omega)
        have hm2 : (∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (ζ ^ j))).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
        have hd1 : (Polynomial.X ^ d - 1 : Polynomial ℂ).natDegree = d := by
          simpa [map_one] using (Polynomial.natDegree_X_pow_sub_C (n := d) (r := (1 : ℂ)))
        have hd2 : (∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (ζ ^ j))).natDegree = d := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
          simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        exact (Polynomial.eq_of_monic_of_associated hm1 hm2
          (by
            obtain ⟨q, hq⟩ := hdvd
            have hqne : q ≠ 0 := fun h0 ↦ by
              rw [h0, mul_zero] at hq; exact hm1.ne_zero hq
            have hdegq : q.natDegree = 0 := by
              have hdeg := congrArg Polynomial.natDegree hq
              rw [Polynomial.natDegree_mul hm2.ne_zero hqne, hd1, hd2] at hdeg
              omega
            obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hdegq
            have ha1 : a = 1 := by
              have hlc := congrArg Polynomial.leadingCoeff hq
              rw [hm1.leadingCoeff, Polynomial.leadingCoeff_mul, hm2.leadingCoeff,
                ← ha, Polynomial.leadingCoeff_C, one_mul] at hlc
              exact hlc.symm
            rw [← ha, ha1, map_one, mul_one] at hq
            exact hq ▸ Associated.refl _))
      have heval := congrArg (Polynomial.eval u⁻¹) hpoly
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C] at heval
      have hmul := congrArg (fun z : ℂ ↦ u ^ d * z) heval
      have hlhs : u ^ d * (u⁻¹ ^ d - 1) = 1 - u ^ d := by
        rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hu, one_pow]
      have hrhs : u ^ d * ∏ j ∈ Finset.range d, (u⁻¹ - ζ ^ j) =
          ∏ j ∈ Finset.range d, (1 - ζ ^ j * u) := by
        have hpow : u ^ d = ∏ _j ∈ Finset.range d, u := by simp
        rw [hpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [mul_sub, mul_inv_cancel₀ hu, mul_comm u (ζ ^ j)]
      rw [hlhs, hrhs] at hmul
      calc ∏ j ∈ Finset.range d, (1 - ζ ^ j * c * T)
          = ∏ j ∈ Finset.range d, (1 - ζ ^ j * u) := by simp [u, mul_assoc]
        _ = 1 - u ^ d := hmul.symm
        _ = 1 - c ^ d * T ^ d := by simp [u, mul_pow]
  · intro q hq d γ hγ
    rw [norm_pow, hγ]
    exact (Real.sqrt_eq_iff_eq_sq (pow_nonneg hq d) (pow_nonneg (Real.sqrt_nonneg q) d)).mpr
      (by rw [← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt hq]) |>.symm
  · intro m hm
    refine ⟨fun X ↦ by ring, ?_, by ring⟩
    rw [Complex.norm_natCast, Real.sqrt_sq (Nat.cast_nonneg m)]
