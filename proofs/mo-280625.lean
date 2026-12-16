import OMAStatements.S_mo_280625
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic

theorem OMA.solution : type_of% @OMA.S_mo_280625.main := by
  intro G F _ _ n ρ
  refine ⟨{
    carrier := {φ : Matrix (Fin n) (Fin n) F |
      ∀ g : G, (ρ g : Matrix (Fin n) (Fin n) F) * φ = φ * (ρ g : Matrix (Fin n) (Fin n) F)}
    mul_mem' := by
      intro a b ha hb g
      rw [← mul_assoc, ha g, mul_assoc, hb g, ← mul_assoc]
    one_mem' := by
      intro g
      rw [mul_one, one_mul]
    add_mem' := by
      intro a b ha hb g
      rw [mul_add, add_mul, ha g, hb g]
    zero_mem' := by
      intro g
      rw [mul_zero, zero_mul]
    algebraMap_mem' := by
      intro r g
      exact (Algebra.commutes r (ρ g : Matrix (Fin n) (Fin n) F)).symm
  }, rfl⟩
