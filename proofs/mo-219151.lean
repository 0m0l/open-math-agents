import OMAStatements.S_mo_219151

open OMA.S_mo_219151

theorem OMA.solution : type_of% @OMA.S_mo_219151.main := by
  intro n m q _hq
  constructor
  · intro h i
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx
    have hx0 : x = 0 := by
      by_contra hne
      refine h ⟨x, hne, fun j => ?_⟩
      have := hx (q j) (Ideal.subset_span ⟨j, rfl⟩)
      exact this
    subst hx0
    simp
  · rintro h ⟨x, hx0, hx⟩
    apply hx0
    funext i
    obtain ⟨k, hk⟩ := h i
    have hle : Ideal.span (Set.range q) ≤ RingHom.ker (MvPolynomial.eval x) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hx j
    have h2 := hle hk
    rw [RingHom.mem_ker, map_pow, MvPolynomial.eval_X] at h2
    simpa using IsReduced.eq_zero _ ⟨k, h2⟩
