import OMAStatements.S_mo_331084
import Mathlib

open OMA.S_mo_331084

theorem OMA.solution : type_of% @OMA.S_mo_331084.main := by
  have hsq : ∀ x ∈ jCoset, x ^ 2 ≠ 1 := by
    rintro x ⟨h0, h1, _⟩ hx
    have := congrArg (fun q : Quaternion ℝ => q.re) hx
    simp [sq, h0, h1] at this
    have e : QuaternionAlgebra.re (1 : Quaternion ℝ) = 1 := rfl
    rw [e] at this
    nlinarith [sq_nonneg x.imJ, sq_nonneg x.imK]
  refine ⟨⟨rfl, rfl, Or.inl one_ne_zero⟩, ?_, hsq, ?_⟩
  · ext <;> simp [sq]
  · rintro ⟨s, hs⟩
    apply hsq _ hs
    have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
    have : (s (Multiplicative.ofAdd 1)) ^ 2 = 1 := by rw [← map_pow, h2, map_one]
    simpa using congrArg Units.val this
