import OMAStatements.S_mo_368266
import Mathlib

namespace OMA.MO368266

open OMA.S_mo_368266

open OMA.S_mo_368266

theorem main' : 
    ∀ (n : ℕ) (g : Matrix.unitaryGroup (Fin n) ℂ),
      g.1 * g.1.conjTranspose = 1 ∧
      g.1.conjTranspose * g.1 = 1 ∧
      IsUnit g.1 ∧
      ‖g.1.det‖ = 1
    := by
  intro n g
  have h1 : g.1 * g.1.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp g.2
  have h2 : g.1.conjTranspose * g.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp g.2
  refine ⟨h1, h2, ⟨⟨g.1, g.1.conjTranspose, h1, h2⟩, rfl⟩, ?_⟩
  have hd := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hd
  have hn : ‖g.1.det‖ * ‖g.1.det‖ = 1 := by
    have h3 := congrArg norm hd
    rwa [norm_mul, norm_star, norm_one] at h3
  refine (mul_self_eq_one_iff.mp hn).resolve_right ?_
  intro h4
  have h5 := norm_nonneg g.1.det
  linarith

end OMA.MO368266

theorem OMA.solution : type_of% @OMA.S_mo_368266.main := by
  exact OMA.MO368266.main'
