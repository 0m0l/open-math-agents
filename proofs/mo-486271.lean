import OMAStatements.S_mo_486271

theorem OMA.solution : type_of% @OMA.S_mo_486271.main := by
  rintro A B D R S Q C _ _ _ _ _ _ _ u v i j det mean f dense hu norm cont rat cusp
    ⟨a, b, hab⟩
  have obstruction : ∃ a b r, f (a * (a⁻¹ * u r * a)) b ≠ f a b := by
    by_contra none
    have realInv : ∀ x y r, f (u r * x) y = f x y := by
      intro x y r
      have e : f (x * (x⁻¹ * u r * x)) y = f x y := by
        by_contra h
        exact none ⟨x, y, r, h⟩
      simpa only [← mul_assoc, mul_inv_cancel, one_mul] using e
    have finiteInv : ∀ s, f a (v s * b) = f a b := by
      have closed : IsClosed {s | f a (v s * b) = f a b} :=
        isClosed_eq (cont a b) continuous_const
      have sub : Set.range j ⊆ {s | f a (v s * b) = f a b} := by
        rintro _ ⟨q, rfl⟩
        change f a (v (j q) * b) = f a b
        rw [← realInv a (v (j q) * b) (i q), rat]
      exact fun s => closure_minimal sub closed (dense s)
    have eq : (fun r s => f (u r * a) (v s * b)) = fun _ _ => f a b := by
      funext r s
      rw [realInv, finiteInv]
    apply hab
    exact (norm (f a b)).symm.trans ((congrArg mean eq.symm).trans (cusp a b))
  refine ⟨obstruction, ?_⟩
  intro h
  obtain ⟨x, y, r, ne⟩ := obstruction
  exact ne (h x y _ (by rw [map_mul, map_mul, map_inv, hu, mul_one, inv_mul_cancel]))
