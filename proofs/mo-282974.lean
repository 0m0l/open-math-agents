import OMAStatements.S_mo_282974
import Mathlib

open OMA.S_mo_282974 in
theorem OMA.solution : type_of% @OMA.S_mo_282974.main := by
  intro c hc
  have h0 : Hilbert 0 := by
    refine ⟨0, ⊤, fun f _ n => Submodule.mem_top, 0, fun n _ => ?_⟩
    have : Subsingleton (R 0 ⧸ (⊤ : Ideal (R 0))) := Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [Polynomial.eval_zero, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  let z : G := ⟨0, Subsemigroup.subset_closure h0⟩
  have hz : ∀ y : G, y * z = z := fun y => Subtype.ext (mul_zero _)
  refine ⟨fun x => c x z, fun x y => ?_⟩
  have := hc x y z
  rw [hz y] at this
  simp only
  linear_combination this
