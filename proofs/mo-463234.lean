import OMAStatements.S_mo_463234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_463234.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R T _ _ _ _ φ hsurj hle
    have hcard_le : Nat.card T ≤ Nat.card R := Nat.card_le_card_of_surjective φ hsurj
    have hcard_eq : Nat.card R = Nat.card T := le_antisymm hle hcard_le
    have hbij : Function.Bijective φ := by
      letI := Fintype.ofFinite R
      letI := Fintype.ofFinite T
      have hfeq : Fintype.card R = Fintype.card T := by
        simpa [Nat.card_eq_fintype_card] using hcard_eq
      exact (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hfeq⟩
    have hker : RingHom.ker φ = ⊥ := (RingHom.injective_iff_ker_eq_bot φ).mp hbij.1
    exact ⟨hbij, hker, ⟨RingEquiv.ofBijective φ hbij⟩⟩
  · intro R _ _ I hle
    let φ : R →+* R ⧸ I := Ideal.Quotient.mk I
    have hsurj : Function.Surjective φ := Ideal.Quotient.mk_surjective
    have hcard_eq : Nat.card R = Nat.card (R ⧸ I) :=
      le_antisymm hle (Nat.card_le_card_of_surjective φ hsurj)
    have hinj : Function.Injective φ := by
      letI := Fintype.ofFinite R
      letI := Fintype.ofFinite (R ⧸ I)
      have hfeq : Fintype.card R = Fintype.card (R ⧸ I) := by
        simpa [Nat.card_eq_fintype_card] using hcard_eq
      exact ((Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hfeq⟩).1
    rw [← Ideal.mk_ker (I := I)]
    exact (RingHom.injective_iff_ker_eq_bot φ).mp hinj
  · intro R _ r
    let ev : MvPolynomial (Fin r) R →+* R := MvPolynomial.eval (0 : Fin r → R)
    have hsurj : Function.Surjective ev := fun a ↦ ⟨MvPolynomial.C a, MvPolynomial.eval_C a⟩
    have hker : RingHom.ker ev = Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) R)) := by
      apply le_antisymm
      · intro p hp
        rw [RingHom.mem_ker] at hp
        have hconst : MvPolynomial.coeff 0 p = 0 := by
          have : ev p = MvPolynomial.coeff 0 p := by
            dsimp only [ev]
            rw [show MvPolynomial.eval (0 : Fin r → R) p = MvPolynomial.constantCoeff p from congrArg (fun f : MvPolynomial (Fin r) R →+* R ↦ f p) MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
          rwa [this] at hp
        rw [MvPolynomial.as_sum p]
        refine Ideal.sum_mem _ fun s hs ↦ ?_
        have hsne : s ≠ 0 := fun h0 ↦ by
          subst h0
          exact (MvPolynomial.mem_support_iff.mp hs) hconst
        obtain ⟨i, hi⟩ : ∃ i : Fin r, s i ≠ 0 := by
          by_contra hall; push Not at hall
          exact hsne (Finsupp.ext hall)
        have hXi : (MvPolynomial.X i : MvPolynomial (Fin r) R) ∈
            Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) R)) :=
          Ideal.subset_span ⟨i, rfl⟩
        have hmon : MvPolynomial.monomial s (MvPolynomial.coeff s p) =
            MvPolynomial.X i * MvPolynomial.monomial (s - Finsupp.single i 1) (MvPolynomial.coeff s p) := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          refine congrArg (fun t : Fin r →₀ ℕ ↦ MvPolynomial.monomial t (MvPolynomial.coeff s p)) ?_
          ext j
          by_cases hj : j = i
          · rw [hj]; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hj]
        rw [hmon]
        exact Ideal.mul_mem_right _ _ hXi
      · refine Ideal.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        change MvPolynomial.eval (0 : Fin r → R) (MvPolynomial.X i) = 0
        exact MvPolynomial.eval_X i
    exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩
