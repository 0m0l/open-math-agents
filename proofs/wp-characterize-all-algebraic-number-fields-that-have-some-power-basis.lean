import OMAStatements.S_wp_characterize_all_algebraic_number_fields_that_have_some_power_basis
import Mathlib

theorem OMA.solution :
    type_of% @OMA.S_wp_characterize_all_algebraic_number_fields_that_have_some_power_basis.main := by
  intro n hn
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero ((n : ℕ) : ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  haveI : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  refine ⟨hζ.integralPowerBasis, ?_, hζ.integralPowerBasis_dim⟩
  rw [hζ.integralPowerBasis_gen]
  exact hζ
