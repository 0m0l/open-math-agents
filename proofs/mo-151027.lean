import OMAStatements.S_mo_151027
import Mathlib
open OMA.S_mo_151027

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151027.main) := by
  intro hyp
  have hne : algebraMap ℤ (⊥ : PrimeSpectrum ℤ).asIdeal.ResidueField 2 ≠ 0 := by
    rw [Ne, Ideal.algebraMap_residueField_eq_zero]; simp
  obtain ⟨y, hy⟩ : ∃ y : PrimeSpectrum ℤ, (2 : ℤ) ∈ y.asIdeal :=
    ⟨⟨_, (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two⟩, Ideal.mem_span_singleton_self 2⟩
  obtain ⟨t, ht, -⟩ := (hyp ℤ 2 2 1 1 rfl).closure_subset (closure_mono
    (Set.singleton_subset_iff.2 (show ⊥ ∈ zeroLocus (2 : ℤ) 2 1 1 from ⟨_, by simpa using (inv_mul_cancel₀ hne).symm,
      by simpa using (mul_inv_cancel₀ hne).symm⟩)) ((PrimeSpectrum.le_iff_mem_closure _ y).1 bot_le))
  rw [Ideal.algebraMap_residueField_eq_zero.2 hy, mul_zero, map_one] at ht
  exact one_ne_zero ht
