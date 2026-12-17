import OMAStatements.S_mo_265604

/-!
Proof for MathOverflow 265604: canonical bijection between `A ⊗[k] Aᵐᵒᵖ`-module structures
and `(A, A)`-bimodule structures on a `k`-module `M`, via the universal property of the
tensor product of algebras.
Credit: @yhay81
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_265604.main := by
  intro k A M _ _ _ _ _
  refine ⟨{
    toFun := fun φ =>
      ⟨(φ.comp Algebra.TensorProduct.includeLeft,
        φ.comp (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := Aᵐᵒᵖ))), by
        intro a b
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.includeRight_apply, ← map_mul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]⟩
    invFun := fun p => Algebra.TensorProduct.lift p.1.1 p.1.2 (fun a b => show Commute _ _ from p.2 a b)
    left_inv := fun φ => by
      dsimp only
      apply Algebra.TensorProduct.ext'
      intro a b
      rw [Algebra.TensorProduct.lift_tmul]
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    right_inv := fun p => Subtype.ext (Prod.ext
      (Algebra.TensorProduct.lift_comp_includeLeft p.1.1 p.1.2 (fun a b => p.2 a b))
      (Algebra.TensorProduct.lift_comp_includeRight p.1.1 p.1.2 (fun a b => p.2 a b)))
  }, fun _ => rfl⟩
