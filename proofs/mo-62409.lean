import OMAStatements.S_mo_62409
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_62409.main := by
  intro n d hd
  refine ⟨fun x => ⟨fun h => ?_, fun h i => ?_⟩, fun σ x => ?_, fun ζ x h => ?_, ?_⟩
  · funext i
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (h i)).resolve_left hd0)
  · have hd1 : d - 1 ≠ 0 := by omega
    rw [h, Pi.zero_apply, zero_pow hd1, mul_zero]
  · exact Equiv.sum_comp σ (fun i => x i ^ d)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, h i, one_mul]
  · omega
