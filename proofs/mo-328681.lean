import OMAStatements.S_mo_328681
import Mathlib

namespace OMA.P328681

universe u

/-- The dual numbers over the complex numbers, placed in an arbitrary universe. -/
abbrev DN : Type u := TrivSqZeroExt ℂ (ULift.{u} ℂ)

noncomputable instance : NormedCommRing DN.{u} := inferInstance
noncomputable instance : NormedAlgebra ℂ DN.{u} := inferInstance
instance : CompleteSpace DN.{u} := inferInstance

/-- The derivation that keeps the nilpotent part: D (x + y eps) = y eps. -/
noncomputable def D : Derivation ℂ DN.{u} DN.{u} where
  toFun x := TrivSqZeroExt.inr x.snd
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  map_one_eq_zero' := by ext <;> simp
  leibniz' x y := by
    ext <;> simp [add_comm]

theorem iter (k : ℕ) :
    ((fun b : DN.{u} => D b)^[k]) (TrivSqZeroExt.inr ⟨1⟩) = TrivSqZeroExt.inr ⟨1⟩ := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

end OMA.P328681

theorem OMA.solution : type_of% @OMA.S_mo_328681.main := by
  intro h
  obtain ⟨k, hk⟩ := h OMA.P328681.DN OMA.P328681.D (TrivSqZeroExt.inr ⟨1⟩) (by
    intro φ _
    refine ⟨0, ?_⟩
    have h2 : φ (TrivSqZeroExt.inr ⟨1⟩) * φ (TrivSqZeroExt.inr ⟨1⟩) = 0 := by
      rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
    simpa using h2)
  rw [OMA.P328681.iter] at hk
  have := congrArg TrivSqZeroExt.snd hk
  simp at this
  have h3 := congrArg ULift.down this
  simp at h3
