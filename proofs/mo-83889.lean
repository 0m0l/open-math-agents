import OMAStatements.S_mo_83889
import Mathlib

open OMA.S_mo_83889

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83889.main) := by
  intro h
  have bad := h 1 0 (by norm_num)
  have good := hasSum_single (f := fun n : ℕ => L n 1 * (0 : ℝ) ^ n) 0 (fun n hn => by simp [zero_pow hn])
  have he := good.unique bad
  norm_num [L] at he
