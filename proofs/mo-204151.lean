import OMAStatements.S_mo_204151
import Mathlib
open OMA.S_mo_204151 Real
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204151.main) := by
  rintro ⟨v, H⟩
  have ht : 0 < 1 / (|v| + 1) := by positivity
  have := (mul_le_mul_iff_left₀ (div_pos (((HurwitzKernelBounds.summable_f_int 0 (1/2) (t := (|v| + 1) / π) (by positivity)).congr fun n => by simp [HurwitzKernelBounds.f_int]; field_simp; ring_nf).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)) (by positivity))).1 (H _ ht 1 0)
  simp at this
  rw [le_inv_mul_iff₀ (by positivity)] at this
  linarith [le_abs_self v, abs_nonneg v]
