import OMAStatements.S_mo_477092
import Mathlib.Algebra.Lie.BaseChange

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_477092.main := by
  intro k L _ _ _
  refine ⟨?_, ?_⟩
  · intro X
    let : LieRing (X → L) :=
      { bracket := fun f g x => ⁅f x, g x⁆
        add_lie := fun f g h => funext fun x => add_lie (f x) (g x) (h x)
        lie_add := fun f g h => funext fun x => lie_add (f x) (g x) (h x)
        lie_self := fun f => funext fun x => lie_self (f x)
        leibniz_lie := fun f g h => funext fun x => leibniz_lie (f x) (g x) (h x) }
    let : LieAlgebra k (X → L) :=
      { lie_smul := fun c f g => funext fun x => lie_smul c (f x) (g x) }
    refine ⟨inferInstance, inferInstance, fun _ _ _ => rfl, ?_⟩
    intro M _ _ _ _
    let : LieRingModule (X → L) (X → M) :=
      { bracket := fun f m x => ⁅f x, m x⁆
        add_lie := fun f g m => funext fun x => add_lie (f x) (g x) (m x)
        lie_add := fun f m n => funext fun x => lie_add (f x) (m x) (n x)
        leibniz_lie := fun f g m => funext fun x => leibniz_lie (f x) (g x) (m x) }
    let : LieModule k (X → L) (X → M) :=
      { smul_lie := fun c f m => funext fun x => smul_lie c (f x) (m x)
        lie_smul := fun c f m => funext fun x => lie_smul c (f x) (m x) }
    exact ⟨inferInstance, inferInstance, fun _ _ _ => rfl⟩
  · intro A _ _
    refine ⟨inferInstance, inferInstance, fun a b x y => ?_⟩
    simp
