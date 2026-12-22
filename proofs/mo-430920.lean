import OMAStatements.S_mo_430920

/-!
An automorphism is injective and sends 0 to 0, which gives the forward direction.
Conversely, if both are zero use the identity. Otherwise y = c • x with c ≠ 0; the bracket of a
one-dimensional Lie algebra vanishes, so multiplication by c is a Lie algebra automorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430920.main := by
  intro K L _ _ _ h x y
  refine ⟨fun ⟨φ, e⟩ => e ▸ φ.toLinearEquiv.map_eq_zero_iff.symm, fun hxy => ?_⟩
  by_cases hx : x = 0
  · exact ⟨1, by simp [hx, hxy.1 hx]⟩
  have H := exists_smul_eq_of_finrank_eq_one h hx
  obtain ⟨c, rfl⟩ := H y
  exact ⟨{ LinearEquiv.smulOfNeZero K L c (by rintro rfl; simp_all) with map_lie' := fun {a b} => by obtain ⟨s, rfl⟩ := H a; obtain ⟨t, rfl⟩ := H b; simp }, rfl⟩
