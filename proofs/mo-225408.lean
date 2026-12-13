import OMAStatements.S_mo_225408

/-- The closure of the image is the least closed subalgebra through which the map factors. -/
theorem OMA.solution : type_of% @OMA.S_mo_225408.main := by
  intro R A B _ _ _ _ _ _ _ _ _ f
  constructor
  · rintro hDense S hClosed ⟨g, hg⟩
    have hRange : Set.range f ⊆ (S : Set B) := by
      rw [← hg]
      rintro _ ⟨a, rfl⟩
      exact (g a).property
    exact top_unique fun b _ => closure_minimal hRange hClosed (hDense b)
  · intro h
    let T := f.toAlgHom.range
    have hmem (a : A) : f a ∈ T.topologicalClosure :=
      T.le_topologicalClosure (f.toAlgHom.mem_range_self a)
    have htop : T.topologicalClosure = ⊤ :=
      h T.topologicalClosure T.isClosed_topologicalClosure
        ⟨f.codRestrict T.topologicalClosure hmem, ContinuousAlgHom.ext fun _ => rfl⟩
    change Dense (T : Set B)
    rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe, htop]
    rfl
