import OMAStatements.S_mo_151027
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151027.main) := by
  intro H
  have h0 : algebraMap ℤ (⊥ : PrimeSpectrum ℤ).asIdeal.ResidueField 2 ≠ 0 :=
    Ideal.algebraMap_residueField_eq_zero.not.2 (by simp [PrimeSpectrum.asIdeal_bot])
  obtain ⟨y, hy⟩ : ∃ y : PrimeSpectrum ℤ, y.asIdeal = Ideal.span {2} := ⟨⟨_, (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two⟩, rfl⟩
  obtain ⟨t, ht, -⟩ := ((PrimeSpectrum.le_iff_specializes ⊥ y).1 bot_le).mem_closed (H ℤ 2 2 1 1 rfl)
    ⟨_, by rw [map_one, inv_mul_cancel₀ h0], by rw [map_one, mul_inv_cancel₀ h0]⟩
  rw [map_one, Ideal.algebraMap_residueField_eq_zero.2 (hy ▸ Ideal.mem_span_singleton_self (2 : ℤ)), mul_zero] at ht
  exact one_ne_zero ht
