import OMAStatements.S_mo_280548
import Mathlib

open scoped TensorProduct in
noncomputable def HD : (DualNumber ℚ)ᵐᵒᵖ ⊗[ℚ] DualNumber ℚ →ₗ[ℚ] ℚ :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun (a : (DualNumber ℚ)ᵐᵒᵖ) (b : DualNumber ℚ) =>
      (MulOpposite.unop a).fst * b.snd)
    (fun a a' b => by simp [add_mul])
    (fun c a b => by simp [mul_assoc])
    (fun a b b' => by simp [mul_add])
    (fun c a b => by simp [mul_left_comm]))

open scoped TensorProduct in
theorem HD_tmul (a : (DualNumber ℚ)ᵐᵒᵖ) (b : DualNumber ℚ) :
    HD (a ⊗ₜ[ℚ] b) = (MulOpposite.unop a).fst * b.snd := by
  simp [HD]

open scoped TensorProduct in
theorem HD_right (t : (DualNumber ℚ)ᵐᵒᵖ ⊗[ℚ] DualNumber ℚ) :
    HD (t * (MulOpposite.op DualNumber.eps ⊗ₜ[ℚ] (1 : DualNumber ℚ))) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, HD_tmul]
    simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, add_zero]

open scoped TensorProduct in
theorem HD_left (t : (DualNumber ℚ)ᵐᵒᵖ ⊗[ℚ] DualNumber ℚ) :
    HD (((1 : (DualNumber ℚ)ᵐᵒᵖ) ⊗ₜ[ℚ] DualNumber.eps) * t) =
      (OMA.S_mo_280548.mult ℚ (DualNumber ℚ) t).fst := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, HD_tmul]
    simp [OMA.S_mo_280548.mult]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, TrivSqZeroExt.fst_add]

open scoped TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280548.main) := by
  intro h
  obtain ⟨T, h1, h2, -⟩ := h ℚ (DualNumber ℚ)
  have e1 := HD_right T
  rw [h1 DualNumber.eps, HD_left, h2] at e1
  simp at e1
