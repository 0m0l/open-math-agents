import OMAStatements.S_oeis_a386257
import Mathlib

open Polynomial OMA.S_oeis_a386257

theorem OMA.solution : type_of% @OMA.S_oeis_a386257.main := by
  refine ⟨fun h => ?_, fun p q hp hq h => ?_⟩
  · have hdeg : (C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]).degree = 2 := degree_quadratic (by norm_num)
    have hlc : (C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]).leadingCoeff = 21 := leadingCoeff_quadratic (by norm_num)
    have i1 : Irreducible (C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]) :=
      irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two)
        (by rw [hlc, Ideal.mem_span_singleton]; norm_num)
        (fun n hn => by
          have : n < 2 := by rw [hdeg] at hn; exact_mod_cast hn
          rw [Ideal.mem_span_singleton]; interval_cases n <;> simp [coeff_X])
        (by rw [hdeg]; norm_num) (by rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; simp [coeff_X])
        (isPrimitive_iff_isUnit_of_C_dvd.2 fun r hr => isUnit_of_dvd_one (by
          have h0 := C_dvd_iff_dvd_coeff _ _ |>.1 hr 0; have h2 := C_dvd_iff_dvd_coeff _ _ |>.1 hr 2
          simp [coeff_X] at h0 h2
          simpa using dvd_sub h0 h2))
    have key := h 2 ![C 2 * X + C 1, C 21 * X ^ 2 + C 16 * X + C (-22)] (Fin.forall_fin_two.2
      ⟨⟨irreducible_C_mul_X_add_C (by norm_num) isRelPrime_one_right,
        (by rw [leadingCoeff_linear (by norm_num)]; norm_num : 0 < (C 2 * X + C 1 : ℤ[X]).leadingCoeff)⟩,
       ⟨i1, (by rw [hlc]; norm_num : 0 < (C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]).leadingCoeff)⟩⟩) fun p hp => ?_
    · refine Set.Infinite.mono ?_ (key.image (f := fun m : ℕ => (2 * m + 1, (21 * (m : ℤ) ^ 2 + 16 * m + -22).natAbs))
        fun a _ b _ hab => by simp at hab; omega)
      rintro _ ⟨m, hm, rfl⟩
      have h0 := hm 0
      have h1 := hm 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eval_add, eval_mul, eval_C, eval_X, eval_pow] at h0 h1
      rw [show (2 * (m : ℤ) + 1).natAbs = 2 * m + 1 by omega] at h0
      refine ⟨h0.2, h1.2, ?_⟩
      simp only [Int.natCast_natAbs, abs_of_pos h1.1]
      push_cast
      ring
    · by_cases hd : (p : ℤ) ∣ 22
      · refine ⟨1, fun hdvd => ?_⟩
        simp [Fin.prod_univ_two] at hdvd
        have := Nat.le_of_dvd one_pos (by exact_mod_cast (show (p : ℤ) ∣ 1 by simpa using dvd_sub hdvd (hd.mul_left 2)))
        have := hp.two_le
        omega
      · exact ⟨0, fun hdvd => hd (by simpa [Fin.prod_univ_two] using hdvd)⟩
  · have hsum : sumSqPrimeFactors (5 * p * q) = 25 + p ^ 2 + q ^ 2 := by
      have hz : ∀ a : ℕ, (fun r e : ℕ => e * r ^ 2) a 0 = 0 := by simp
      have ha : ∀ a b c : ℕ, (fun r e : ℕ => e * r ^ 2) a (b + c) = (fun r e : ℕ => e * r ^ 2) a b + (fun r e : ℕ => e * r ^ 2) a c := by
        simp [add_mul]
      unfold sumSqPrimeFactors
      rw [← Nat.support_factorization]
      show Finsupp.sum _ (fun r e => e * r ^ 2) = _
      rw [Nat.factorization_mul (by simp [hp.ne_zero]) hq.ne_zero,
        Nat.factorization_mul (by norm_num) hp.ne_zero, Nat.prime_five.factorization, hp.factorization,
        hq.factorization, Finsupp.sum_add_index' hz ha, Finsupp.sum_add_index' hz ha,
        Finsupp.sum_single_index (hz 5), Finsupp.sum_single_index (hz p), Finsupp.sum_single_index (hz q)]
      norm_num
    obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := by
      rcases hp.eq_two_or_odd' with rfl | ⟨m, hm⟩
      · norm_num at h; omega
      · exact ⟨m, hm⟩
    refine ⟨Nat.mul_pos (by omega) hq.pos, ⟨q + 5 * m + 2, ?_⟩⟩
    rw [hsum]
    zify
    rw [show (q : ℤ) = 21 * m ^ 2 + 16 * m - 22 by push_cast at h; linarith]
    ring
