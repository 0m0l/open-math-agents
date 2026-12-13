import OMAStatements.S_mo_329997
import Mathlib

open AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_329997.main := by
  intro R _ _ _ hnf
  obtain ⟨a, ha0, hau⟩ : ∃ a : R, a ≠ 0 ∧ ¬ IsUnit a := by
    by_contra h
    push Not at h
    exact hnf ⟨exists_pair_ne R, mul_comm, fun ha => (h _ ha).exists_right_inv⟩
  obtain ⟨p, hpi, -⟩ := WfDvdMonoid.exists_irreducible_factor hau ha0
  have hpp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpi
  have hp0 : p ≠ 0 := hpp.ne_zero
  have hprime : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp0).mpr hpp
  refine ⟨(Spec R).basicOpen ((Scheme.ΓSpecIso R).inv p),
    (isAffineOpen_top (Spec R)).basicOpen _, ?_, ?_⟩
  · rw [basicOpen_eq_of_affine]
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    show (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen p
    rw [PrimeSpectrum.mem_basicOpen]
    simpa using hp0
  · rw [basicOpen_eq_of_affine]
    have : ((PrimeSpectrum.basicOpen p : TopologicalSpace.Opens (PrimeSpectrum R)) :
        Set (PrimeSpectrum R))ᶜ = closure {(⟨Ideal.span {p}, hprime⟩ : PrimeSpectrum R)} := by
      rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.zeroLocus_span,
        PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl]
    exact this ▸ isIrreducible_singleton.closure
