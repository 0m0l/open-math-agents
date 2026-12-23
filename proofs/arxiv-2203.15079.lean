import OMAStatements.S_arxiv_2203_15079

open OMA.S_arxiv_2203_15079 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_15079.main := by
  intro V _ _ G hG D hD
  classical
  have hneg : ∀ l : List (V × V), (l.map (fun e => vertexDivisor e.2 - vertexDivisor e.1)).sum
      = -(l.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; abel
  let P : AddSubgroup (V → ℤ) :=
    { carrier := {D | ∃ edges : List (V × V), (∀ e ∈ edges, G.Adj e.1 e.2) ∧
        (edges.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum = D}
      zero_mem' := ⟨[], by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨e1, h1, s1⟩ ⟨e2, h2, s2⟩
        refine ⟨e1 ++ e2, ?_, ?_⟩
        · intro e he
          rcases List.mem_append.mp he with h | h
          · exact h1 e h
          · exact h2 e h
        · simp [s1, s2]
      neg_mem' := by
        rintro a ⟨e1, h1, s1⟩
        refine ⟨(e1.map Prod.swap).reverse, ?_, ?_⟩
        · intro e he
          simp only [List.mem_reverse, List.mem_map] at he
          obtain ⟨e', he', rfl⟩ := he
          exact (h1 e' he').symm
        · rw [← s1, List.map_reverse, List.sum_reverse, List.map_map]
          exact hneg e1 }
  have hw : ∀ u v : V, G.Walk u v → vertexDivisor u - vertexDivisor v ∈ P := by
    intro u v w
    induction w with
    | nil => simp [zero_mem]
    | @cons a b c h p ih =>
      have h1 : vertexDivisor a - vertexDivisor b ∈ P := ⟨[(a, b)], by simpa using h, by simp⟩
      have := P.add_mem h1 ih
      simpa using this
  obtain ⟨r⟩ := hG.nonempty
  have key : D = ∑ v, D v • (vertexDivisor v - vertexDivisor r) := by
    funext x
    simp [vertexDivisor, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hD]
  have : D ∈ P := by
    rw [key]
    refine P.sum_mem (fun v _ => P.zsmul_mem ?_ _)
    obtain ⟨w⟩ := hG.preconnected v r
    exact hw v r w
  exact this
