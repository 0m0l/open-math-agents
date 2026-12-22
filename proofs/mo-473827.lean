import OMAStatements.S_mo_473827
import Mathlib
open OMA.S_mo_473827
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_473827.main := by
  intro R _ n d
  let f := FreeAlgebra.lift R fun p : Bool × Fin (n-1) => if p.1 then q R n d (s R n p.2) ⊗ₜ[R] q R n d (s R n p.2) else 0
  have H : ∀ ⦃x y⦄, Rel R n d x y → f x = f y := by
    intro x y h
    have hr : q R n d x = q R n d y := RingQuot.mkAlgHom_rel R h
    cases h
    case far a b i j _ => cases a <;> cases b <;> simp [f, s, Algebra.TensorProduct.tmul_mul_tmul] at hr ⊢; simp [hr]
    all_goals simp [f, s, e, Algebra.TensorProduct.tmul_mul_tmul] at hr ⊢ <;> simp [hr, Algebra.TensorProduct.one_def]
  refine ⟨RingQuot.liftAlgHom R ⟨f, H⟩, ?_, ?_⟩ <;> intro i <;> simp [f, s, e]
