import OMAStatements.S_mo_356262
import Mathlib
open scoped ContDiff
open OMA.S_mo_356262

theorem OMA.solution : type_of% @OMA.S_mo_356262.main := by
  constructor
  · intro A
    simp [LieRing.of_associative_ring_bracket, smul_mul_assoc, mul_smul_comm]
  · rintro ⟨D, h⟩
    let f : (Fin 2 → Fin 2 → ℂ) → ℂ := fun A => A 1 1 - 1
    have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
    have hz : f ∘ block = fun _ => 0 := by
      funext z
      change ((1 : ℂ) - 1) = 0
      norm_num
    have h0 := h (fun _ => 0) contDiff_const (1 : Circle)
    have h1 := h f hf (1 : Circle)
    rw [hz] at h1
    simp [Function.comp_def] at h0
    have he := ((Complex.hasDerivAt_exp (0 * Complex.I)).comp 0 ((hasDerivAt_id (0 : ℂ)).mul_const Complex.I)).comp_ofReal
    have hd : HasDerivAt (fun t : ℝ => f (rotate t (block 1))) Complex.I 0 := by
      simpa [f, rotate, block, Matrix.diagonal_apply, Function.comp_def] using he.sub_const 1
    rw [hd.deriv] at h1
    exact Complex.I_ne_zero (h1.symm.trans h0)
