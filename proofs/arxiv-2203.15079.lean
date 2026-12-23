import OMAStatements.S_arxiv_2203_15079

open OMA.S_arxiv_2203_15079 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_15079.main := by
  intro V _ _ G hG D hD
  let S : AddSubgroup (V → ℤ) :=
    { carrier := {x | ∃ edges : List (V × V), (∀ e ∈ edges, G.Adj e.1 e.2) ∧
        (edges.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum = x}
      add_mem' := by
        rintro x y ⟨l1, h1, rfl⟩ ⟨l2, h2, rfl⟩
        refine ⟨l1 ++ l2, fun e he => ?_, by rw [List.map_append, List.sum_append]⟩
        rcases List.mem_append.1 he with h | h
        · exact h1 e h
        · exact h2 e h
      zero_mem' := ⟨[], by simp, by simp⟩
      neg_mem' := by
        rintro x ⟨l, h, rfl⟩
        refine ⟨l.map Prod.swap, fun e he => ?_, ?_⟩
        · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
          exact (h e' he').symm
        · rw [List.map_map]
          rw [show ((fun e : V × V => vertexDivisor e.1 - vertexDivisor e.2) ∘ Prod.swap) =
              fun e => -(vertexDivisor e.1 - vertexDivisor e.2) from by
                funext e; simp]
          clear h
          induction l with
          | nil => simp
          | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, neg_add] }
  have hwalk : ∀ (u v : V) (p : G.Walk u v), vertexDivisor u - vertexDivisor v ∈ S := by
    intro u v p
    induction p with
    | nil => simpa using S.zero_mem
    | @cons a b c h p ih =>
      have hab : vertexDivisor a - vertexDivisor b ∈ S :=
        ⟨[(a, b)], by simpa using h, by simp⟩
      have := S.add_mem hab ih
      simpa using this
  obtain ⟨r⟩ := hG.nonempty
  have hdiff : ∀ v, vertexDivisor v - vertexDivisor r ∈ S :=
    fun v => hwalk v r (hG.preconnected v r).some
  have hmem : D ∈ S := by
    have h1 : D = ∑ v, D v • (vertexDivisor v - vertexDivisor r) := by
      rw [Finset.sum_congr rfl (fun v _ => smul_sub (D v) (vertexDivisor v) (vertexDivisor r)),
        Finset.sum_sub_distrib, ← Finset.sum_smul, hD, zero_smul, sub_zero]
      funext x
      simp [vertexDivisor, Finset.sum_apply, Pi.single_apply]
    rw [h1]
    exact S.sum_mem (fun v _ => S.zsmul_mem (hdiff v) _)
  exact hmem
