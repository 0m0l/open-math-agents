import OMAStatements.S_mo_268347
import Mathlib

instance OMA.P_mo_268347.fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

open OMA.S_mo_268347 in
/-- Mathlib's continuity of the cyclotomic character; scalar matrices are a continuous ring hom; Fermat x^5 = x in ZMod 5. -/
theorem OMA.solution : type_of% @OMA.S_mo_268347.main := by
  have hchi : Continuous chi := cyclotomicCharacter.continuous 5 ℚ (AlgebraicClosure ℚ)
  refine ⟨hchi, fun n => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, isConnected_singleton⟩
  · simp [rho]
  · intro g h
    simp only [rho, map_mul, Units.val_mul, mul_pow]
  · have hc : Continuous fun g : G => (chi g).val ^ n :=
      (Units.continuous_val.comp hchi).pow n
    have : rho n = fun g => Matrix.diagonal fun _ => (chi g).val ^ n := by
      funext g; simp [rho, Matrix.scalar_apply]
    rw [this]
    exact Continuous.matrix_diagonal (continuous_pi fun _ => hc)
  · have : normalized n = fun _ => 1 := by
      funext g
      simp only [normalized, rho, ← map_mul, ← mul_pow, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_pow, map_one]
    rw [this, Set.range_const]
  · intro g
    simp only [rhoMod, pow_one]
    rw [← map_one (Matrix.scalar (Fin 4)), Matrix.scalar_inj]
  · intro g
    simp only [rhoMod, pow_one]
    rw [map_pow PadicInt.toZMod, ZMod.pow_card]
