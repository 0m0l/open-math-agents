import OMAStatements.S_mo_391114
import Mathlib

open Polynomial AdjoinRoot

theorem OMA.solution : type_of% @OMA.S_mo_391114.main := by
  intro k _ p _ _ r P
  constructor
  · exact (finrank_quotient_span_eq_natDegree (f := P)).trans (natDegree_X_pow _)
  intro A B _ _ _ _ _ e point
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g h
    exact AdjoinRoot.algHom_ext (add_left_cancel (e.injective h))
  · intro b
    constructor
    · rintro ⟨f, rfl⟩
      have h : f (root P) ^ (p ^ r) = 0 := by
        simpa only [P, aeval_X_pow] using aeval_algHom_eq_zero P f
      dsimp only [point]
      rw [← map_pow, add_pow_char_pow, h, one_pow, add_zero, map_one]
    · intro h
      have hz : eval₂ (Algebra.ofId k A) (e.symm b - 1) P = 0 := by
        rw [show P = X ^ (p ^ r) from rfl, eval₂_pow, eval₂_X, sub_pow_char_pow,
          ← map_pow, h, map_one, one_pow, sub_self]
      refine ⟨liftAlgHom P (Algebra.ofId k A) _ hz, ?_⟩
      dsimp only [point]
      rw [liftAlgHom_root, add_comm, sub_add_cancel, AlgEquiv.apply_symm_apply]
  · intro f g
    simp only [point, map_mul, AlgEquiv.symm_apply_apply]
    ring
  · intro C _ _ u f
    simp [point]
