import OMAStatements.S_mo_356680

/-!
Source: https://mathoverflow.net/questions/356680
Credit: @Kay0k1

Product foliation for a manifold factor F times a one-manifold B given by open real charts. Construct open saturated neighborhoods homeomorphic to F times an open real interval, with horizontal slices exactly the fibers. No assertion about arbitrary Euler-zero manifolds.
-/

theorem OMA.solution : type_of% @OMA.S_mo_356680.main := by
  intro F B _ _ U a b e hu
  refine ⟨hu.preimage continuous_snd, ?_⟩
  let h : {q : F × B | q.2 ∈ U} ≃ₜ F × Set.Ioo a b := {
    toFun := fun q => (q.val.1, e ⟨q.val.2,q.property⟩)
    invFun := fun q => ⟨(q.1,(e.symm q.2).val),(e.symm q.2).property⟩
    left_inv := by intro q; simp
    right_inv := by intro q; simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  refine ⟨h, fun q => rfl, ?_⟩
  intro q r
  change e ⟨q.val.2,q.property⟩ = e ⟨r.val.2,r.property⟩ ↔ _
  rw [e.injective.eq_iff, Subtype.mk.injEq]
