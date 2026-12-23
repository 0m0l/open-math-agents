import OMAStatements.S_mo_391114
import Mathlib

-- Credit: @xor2k (first proof by AdjoinRoot and Frobenius)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/344140
-- Credit: @a458312 (shorter proof using a direct lift)

open Polynomial AdjoinRoot

theorem OMA.solution : type_of% @OMA.S_mo_391114.main := by
  intro k _ p _ _ r P
  refine ⟨(finrank_quotient_span_eq_natDegree (f := P)).trans (natDegree_X_pow _),
    fun A B _ _ _ _ _ e => ?_⟩
  intro pt
  refine ⟨fun _ _ h => AdjoinRoot.algHom_ext (add_left_cancel (e.injective h)),
    fun b => ⟨?_, ?_⟩, ?_, by simp [pt]⟩
  · rintro ⟨f,rfl⟩
    have h := aeval_algHom_eq_zero P f
    simp only [P, aeval_X_pow] at h
    simp [pt, -map_add, ← map_pow, add_pow_char_pow, P, h]
  · intro h
    refine ⟨liftAlgHom P (Algebra.ofId k A) (e.symm b - 1) ?_, ?_⟩
    · simp [P, sub_pow_char_pow, ← map_pow, h]
    · simp [pt]
  · intro f g
    simp only [pt, ← map_mul, AlgEquiv.symm_apply_apply]
    ring
