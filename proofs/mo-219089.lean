import OMAStatements.S_mo_219089
import Mathlib

open OMA.S_mo_219089

theorem OMA.solution : type_of% @OMA.S_mo_219089.main := by
  intro n k hk hkn p
  refine ⟨{
    toFun := fun q => ⟨q.val * indexShift n k, ?_⟩
    invFun := fun r => ⟨r.val * (indexShift n k)⁻¹, ?_⟩
    left_inv := ?_
    right_inv := ?_
  }, ?_, ?_⟩
  · simpa [pow_two, shiftProduct, mul_assoc] using
      congrArg (fun x => x * indexShift n k) q.property
  · have h := congrArg (fun x => x * (indexShift n k)⁻¹) r.property
    simpa [shiftProduct, pow_two, mul_assoc] using h
  · intro q
    apply Subtype.ext
    simp [mul_assoc]
  · intro r
    apply Subtype.ext
    simp [mul_assoc]
  · intro q
    rfl
  · intro r
    rfl
