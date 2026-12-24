import OMAStatements.S_mo_72924

open OMA.S_mo_72924

namespace OMA.P_mo_72924

lemma tl_nat {K : Type} [Field K] (f : Polynomial K) (n : ℕ) :
    (Polynomial.toLaurent f).coeff (n : ℤ) = f.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact (Finsupp.mapDomain_apply Nat.castEmbedding.injective _ n).trans
    (Polynomial.toFinsupp_apply f n)

lemma tl_neg {K : Type} [Field K] (f : Polynomial K) (n : ℕ) :
    (Polynomial.toLaurent f).coeff (-((n : ℤ) + 1)) = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨m, hm⟩
  simp only [Nat.castEmbedding_apply] at hm
  omega

lemma key {K : Type} [Field K] (p q : Polynomial K)
    (h : Polynomial.toLaurent p = LaurentPolynomial.invert (Polynomial.toLaurent q)) :
    ∃ c : K, p = Polynomial.C c ∧ q = Polynomial.C c := by
  have h0 : q.coeff 0 = p.coeff 0 := by
    rw [← tl_nat, ← tl_nat, h, LaurentPolynomial.invert_apply]
    simp
  refine ⟨p.coeff 0, ?_, ?_⟩
  · ext n
    rcases n with _ | m
    · simp
    · rw [Polynomial.coeff_C, if_neg (Nat.succ_ne_zero m), ← tl_nat, h,
        LaurentPolynomial.invert_apply]
      push_cast
      exact tl_neg q m
  · ext n
    rcases n with _ | m
    · simp [h0]
    · rw [Polynomial.coeff_C, if_neg (Nat.succ_ne_zero m), ← tl_nat]
      have : (Polynomial.toLaurent q).coeff ((((m + 1 : ℕ)) : ℤ)) =
          (LaurentPolynomial.invert (Polynomial.toLaurent q)).coeff (-(((m : ℤ)) + 1)) := by
        rw [LaurentPolynomial.invert_apply]; push_cast; ring_nf
      rw [this, ← h]
      exact tl_neg p m

end OMA.P_mo_72924

theorem OMA.solution : type_of% @OMA.S_mo_72924.main := by
  intro K _
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨p, q⟩, hpq⟩ he
    have h : Polynomial.toLaurent p = LaurentPolynomial.invert (Polynomial.toLaurent q) := hpq
    obtain ⟨c, rfl, rfl⟩ := OMA.P_mo_72924.key p q h
    have hc : c ≠ 0 := by
      rintro rfl
      apply he
      apply Subtype.ext
      apply Prod.ext <;> simp
    have hmem : (Polynomial.C c⁻¹, Polynomial.C c⁻¹) ∈ endRing K := by
      show Polynomial.toLaurent (Polynomial.C c⁻¹) =
        LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C c⁻¹))
      simp [Polynomial.toLaurent_C]
    refine IsUnit.of_mul_eq_one ⟨_, hmem⟩ ?_
    apply Subtype.ext
    apply Prod.ext
    · show Polynomial.C c * Polynomial.C c⁻¹ = 1
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1]
    · show Polynomial.C c * Polynomial.C c⁻¹ = 1
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1]
  · refine ⟨Ideal.span {Polynomial.X}, ⊤, ⟨{Polynomial.X}, by rw [Finset.coe_singleton]; try rfl⟩,
      ⟨{1}, by rw [Finset.coe_singleton]; try exact Ideal.span_singleton_one⟩, ?_, ?_, ?_⟩
    · rw [Ideal.map_top]
      apply Ideal.eq_top_of_isUnit_mem _
        (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self Polynomial.X))
      show IsUnit (Polynomial.toLaurent (Polynomial.X : Polynomial K))
      rw [Polynomial.toLaurent_X]
      exact LaurentPolynomial.isUnit_T 1
    · left
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Polynomial.X_ne_zero
    · left
      rw [Ne, Ideal.span_singleton_eq_top]
      exact Polynomial.not_isUnit_X
