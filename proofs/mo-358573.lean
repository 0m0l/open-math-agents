import OMAStatements.S_mo_358573
import Mathlib
open OMA.S_mo_358573
private theorem eqArea (v : V) : area 0 2 v (Complex.I • v) = area 1 3 v (Complex.I • v) := by
  rcases v with ⟨x,y⟩
  simp [area, coord, Complex.mul_re, Complex.mul_im, smul_eq_mul]
  ring
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358573.main) := by
  intro h
  obtain ⟨n,U,f,C,g,w,_,_,_,_,_,_,H⟩ := h (fun p => if p = (0,2) then 1 else 0)
  have A := H 0 2 (by decide)
  have B := H 1 3 (by decide)
  simp only [eqArea] at A
  rw [← B] at A
  norm_num at A
