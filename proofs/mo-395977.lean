import OMAStatements.S_mo_395977

open Filter Set
open scoped Uniformity

theorem OMA.solution : type_of% @OMA.S_mo_395977.main := by
  intro X Y _ _ h
  obtain ⟨K, hK, hcover⟩ := h
  let U (ij : ℕ × ℕ) : Set (C(X, Y) × C(X, Y)) :=
    {fg | ∀ x ∈ K ij.1, dist (fg.1 x) (fg.2 x) ≤ 1 / ((ij.2 : ℝ) + 1)}
  have hbase := (Metric.uniformity_basis_dist_le_inv_nat_succ (α := Y)).compactConvergenceUniformity
    (α := X)
  have hb : (𝓤 C(X, Y)).HasBasis (fun _ => True) U := by
    refine ⟨fun s => ⟨?_, ?_⟩⟩
    · intro hs
      obtain ⟨⟨L, j⟩, ⟨hL, _⟩, hsub⟩ := hbase.mem_iff.mp hs
      obtain ⟨i, hi⟩ := hcover L hL
      refine ⟨(i, j), trivial, ?_⟩
      intro fg hfg
      apply hsub
      intro x hx
      exact closure_minimal hfg
        (isClosed_le (fg.1.continuous.dist fg.2.continuous) continuous_const) (hi hx)
    · rintro ⟨⟨i, j⟩, _, hsub⟩
      exact hbase.mem_iff.mpr ⟨(K i, j), ⟨hK i, trivial⟩, hsub⟩
  let _ : IsCountablyGenerated (𝓤 C(X, Y)) := hb.isCountablyGenerated
  infer_instance
