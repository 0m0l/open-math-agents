import OMAStatements.S_mo_230836
import Mathlib

-- Problem: Exponential analogue of formal connections
-- Upstream: formal-conjectures statements/mo-230836.lean:0 (declaration OMA.S_mo_230836.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_230836.main := by
  intro R _ D n x
  have hmap : ∀ A B : Matrix (Fin n) (Fin n) R, (A * B).map D = A.map D * B + A * B.map D := by
    intro A B
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
      smul_eq_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hone : (1 : Matrix (Fin n) (Fin n) R).map D = 0 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs <;> simp
  constructor
  · simp [OMA.S_mo_230836.act, hone]
  · intro g h
    have hh : (h : Matrix (Fin n) (Fin n) R) * ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    simp only [OMA.S_mo_230836.act, Units.val_mul, mul_inv_rev, hmap]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (h : Matrix (Fin n) (Fin n) R) ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R), hh,
      Matrix.one_mul]
    abel

