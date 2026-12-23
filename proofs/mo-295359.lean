import OMAStatements.S_mo_295359

open OMA.S_mo_295359
open TensorProduct

-- Illusie's principal-parts correspondence (Remarque 2.3.7.5) in split coordinates.
theorem OMA.solution : type_of% @OMA.S_mo_295359.main := by
  intro k A M _ _ _ _ _ _ _
  let toSplit (d : Conn k A M) : Split k A M :=
    ⟨{ toFun := fun x => (x, d.1 x)
       map_add' := by
         intro x y
         exact Prod.ext rfl (d.1.map_add x y)
       map_smul' := by
         intro a x
         exact Prod.ext rfl (d.2 a x) }, fun _ => rfl⟩
  have split_leibniz (s : Split k A M) (a : A) (x : M) :
      (s.1 (a • x)).2 = a • (s.1 x).2 + x ⊗ₜ[A] KaehlerDifferential.D k A a := by
    have h := congrArg (fun p : Jet k A M => p.2) (s.1.map_smul a x)
    change (s.1 (a • x)).2 = a • (s.1 x).2 + (s.1 x).1 ⊗ₜ[A] _ at h
    rw [s.2 x] at h
    exact h
  let toConn (s : Split k A M) : Conn k A M :=
    ⟨{ toFun := fun x => (s.1 x).2
       map_add' := by
         intro x y
         exact congrArg (fun p : Jet k A M => p.2) (s.1.map_add x y)
       map_smul' := by
         intro r x
         change (s.1 (r • x)).2 = r • (s.1 x).2
         rw [← IsScalarTower.algebraMap_smul A r x, split_leibniz s,
           Derivation.map_algebraMap, tmul_zero, add_zero, IsScalarTower.algebraMap_smul A] },
     split_leibniz s⟩
  refine ⟨{ toFun := toSplit, invFun := toConn, left_inv := ?_, right_inv := ?_ }, ?_⟩
  · intro d
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rfl
  · intro s
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (s.2 x).symm rfl
  · intro d x
    rfl
