import OMAStatements.S_mo_441678
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441678.main := by
  refine ⟨fun α β t ↦ ⟨by ring, by ring, by ring⟩, ?_, ?_⟩
  · intro f hf u
    have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (f : ℂ))) f :=
      Complex.isPrimitiveRoot_exp f hf.ne'
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (f : ℂ))
    have hpow : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (f : ℂ)) = ζ ^ j := by
      intro j
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    simp_rw [hpow]
    by_cases hu : u = 0
    · subst hu; simp [hf.ne']
    · have hfac : (Polynomial.X ^ f - 1 : Polynomial ℂ) =
          ∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
        have hroot : ∀ j ∈ Finset.range f, Polynomial.IsRoot (Polynomial.X ^ f - 1 : Polynomial ℂ) (ζ ^ j) := by
          intro j _
          simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one, sub_eq_zero]
          rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
        have hinj : Set.InjOn (fun j : ℕ ↦ ζ ^ j) (Finset.range f : Set ℕ) := by
          intro a ha b hb hab
          exact hprim.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
        have hmon1 : (Polynomial.X ^ f - 1 : Polynomial ℂ).Monic := Polynomial.monic_X_pow_sub_C 1 hf.ne'
        have hmon2 : (∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
        have hdvd : (∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))) ∣
            (Polynomial.X ^ f - 1 : Polynomial ℂ) := by
          refine Finset.prod_dvd_of_coprime ?_ fun j hj ↦
            Polynomial.dvd_iff_isRoot.mpr (hroot j hj)
          intro a ha b hb hab
          have hne : ζ ^ a ≠ ζ ^ b := fun h ↦ hab (hinj ha hb h)
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
        obtain ⟨q, hq⟩ := hdvd
        have hdeg1 : (Polynomial.X ^ f - 1 : Polynomial ℂ).natDegree = f :=
          Polynomial.natDegree_X_pow_sub_C
        have hdeg2 : (∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))).natDegree = f := by
          rw [Polynomial.natDegree_prod _ _ fun j _ ↦ Polynomial.X_sub_C_ne_zero _]
          simp_rw [Polynomial.natDegree_X_sub_C]; simp
        have hne2 : (∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))) ≠ 0 := hmon2.ne_zero
        have hqne : q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hq; exact hmon1.ne_zero hq
        have hqdeg : q.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hq
          rw [hdeg1, Polynomial.natDegree_mul hne2 hqne, hdeg2] at this; omega
        have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
        have hlc : q.leadingCoeff = 1 := by
          have := congrArg Polynomial.leadingCoeff hq
          rw [hmon1.leadingCoeff, Polynomial.leadingCoeff_mul, hmon2.leadingCoeff, one_mul] at this
          exact this.symm
        rw [hqC, Polynomial.leadingCoeff_C] at hlc
        rw [hq, hqC, hlc, map_one, mul_one]
      have heval := congrArg (Polynomial.eval u⁻¹) hfac
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_prod, Polynomial.eval_C] at heval
      have hmul := congrArg (fun z : ℂ ↦ (-u) ^ f * z) heval
      have hlhs : (-u) ^ f * (u⁻¹ ^ f - 1) = (-1) ^ f * (1 - u ^ f) := by
        rw [mul_sub, mul_one, ← mul_pow, show (-u) * u⁻¹ = -1 by field_simp [hu]]
        rw [show (-u) ^ f = (-1 : ℂ) ^ f * u ^ f by rw [← mul_pow]; ring]
        ring
      have hrhs : (-u) ^ f * ∏ j ∈ Finset.range f, (u⁻¹ - ζ ^ j) =
          (-1) ^ f * ∏ j ∈ Finset.range f, (1 - ζ ^ j * u) := by
        have hneg : (-u) ^ f = ∏ _j ∈ Finset.range f, (-u) := by simp
        rw [hneg, ← Finset.prod_mul_distrib]
        have hneg1 : (-1 : ℂ) ^ f = ∏ _j ∈ Finset.range f, (-1 : ℂ) := by simp
        rw [hneg1, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        field_simp [hu]
      rw [hlhs, hrhs] at hmul
      exact (mul_left_cancel₀ (pow_ne_zero f (by norm_num : (-1 : ℂ) ≠ 0)) hmul).symm
  · intro n hn k
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))
    have hpow : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ)) = w ^ j := by
      intro j
      dsimp only [w]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    simp_rw [hpow]
    by_cases hdvd : n ∣ k
    · rw [if_pos hdvd]
      obtain ⟨m, rfl⟩ := hdvd
      have hw1 : w = 1 := by
        dsimp only [w]
        rw [show 2 * Real.pi * Complex.I * ((n * m : ℕ) : ℂ) / (n : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [Nat.cast_ne_zero.mpr hn.ne']]
        exact Complex.exp_nat_mul_two_pi_mul_I m
      simp [hw1]
    · rw [if_neg hdvd]
      have hwne : w ≠ 1 := by
        intro hw1
        have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) n :=
          Complex.isPrimitiveRoot_exp n hn.ne'
        have hwk : Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) ^ k = 1 := by
          rw [← Complex.exp_nat_mul]
          convert hw1 using 2; ring
        exact hdvd (hprim.dvd_of_pow_eq_one k hwk)
      have hwn : w ^ n = 1 := by
        dsimp only [w]
        rw [← Complex.exp_nat_mul,
          show (n : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
            (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [Nat.cast_ne_zero.mpr hn.ne']]
        exact Complex.exp_nat_mul_two_pi_mul_I k
      rw [geom_sum_eq hwne, hwn, sub_self, zero_div]
