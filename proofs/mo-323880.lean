import OMAStatements.S_mo_323880
import Mathlib

open OMA.S_mo_323880


theorem OMA.solution : type_of% @OMA.S_mo_323880.main := by
  intro u p q f rho E hb h0 hq hf
  have hu0 : u 0 = p := funext h0
  have c0 : (fun t => u t 0) = fun _ => 0 := funext fun t => (hb t).1
  have c1 : (fun t => u t 1) = fun _ => 0 := funext fun t => (hb t).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hq 0, c0]; simp
  · rw [← hq 1, c1]; simp
  · rw [← hf 0, c0, hu0]; simp
  · rw [← hf 1, c1, hu0]; simp
