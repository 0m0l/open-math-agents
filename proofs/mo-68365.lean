import OMAStatements.S_mo_68365
import Mathlib

open Polynomial OMA.S_mo_68365
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68365.main) := by
  intro h
  let G : Matrix (Fin 1) (Fin 1) ℝ[X] := fun _ _ => C (-1)
  have hc : Criterion G := (h.1 1 1 G).mp (by omega)
  have hn := hc.1 0 0 0
  norm_num [G] at hn

