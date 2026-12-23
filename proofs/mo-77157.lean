import OMAStatements.S_mo_77157
import Mathlib
open AlgebraicGeometry

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77157.main) := by
  intro h
  let U : (Spec (.of ℤ)).Opens := PrimeSpectrum.basicOpen 2
  have := (h _ U.ι (isCompact_iff_compactSpace.1 (PrimeSpectrum.isCompact_basicOpen _)) inferInstance inferInstance inferInstance inferInstance inferInstance)
  have := U.ι.isClosedMap _ isClosed_univ
  rw [Set.image_univ, U.range_ι] at this
  obtain h | h := isClopen_iff.1 ⟨this, U.2⟩
  · exact h.subset (show (⊥ : PrimeSpectrum ℤ) ∈ U from show (2 : ℤ) ∉ (⊥ : Ideal ℤ) by simp)
  · exact (h.symm.subset trivial : ⟨_, (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two⟩ ∈ U) (Ideal.mem_span_singleton_self 2)
