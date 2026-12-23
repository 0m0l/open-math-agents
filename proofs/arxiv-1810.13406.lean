import OMAStatements.S_arxiv_1810_13406

open OMA.S_arxiv_1810_13406 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_13406.main := by
  intro E V edges src dst label n h
  classical
  set I := vertexIdeal edges src dst label n
  let C : ℕ → Finset E := fun k => edges.filter (fun e => src e ≤ k ∧ k < dst e)
  let A : ℕ → Finset E := fun k => edges.filter (fun e => src e ≤ k ∧ k + 1 < dst e)
  have key : ∀ k, k + 1 ≤ n →
      Ideal.Quotient.mk I (edgeProduct label (C k)) =
        Ideal.Quotient.mk I (edgeProduct label (C (k+1))) := by
    intro k hk
    have h1 : C k = A k ∪ incoming edges dst (k+1) := by
      ext e
      simp only [C, A, incoming, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨he, h2, h3⟩
        by_cases hd : dst e = k + 1
        · right; exact ⟨he, hd⟩
        · left; exact ⟨he, by omega⟩
      · rintro (⟨he, h2, h3⟩ | ⟨he, h2⟩)
        · exact ⟨he, by omega⟩
        · have := (h e he).1; exact ⟨he, by omega⟩
    have h2 : C (k+1) = A k ∪ outgoing edges src (k+1) := by
      ext e
      simp only [C, A, outgoing, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨he, h2, h3⟩
        by_cases hd : src e = k + 1
        · right; exact ⟨he, hd⟩
        · left; exact ⟨he, by omega⟩
      · rintro (⟨he, h2, h3⟩ | ⟨he, h2⟩)
        · exact ⟨he, by omega⟩
        · have := (h e he).1; exact ⟨he, by omega⟩
    have d1 : Disjoint (A k) (incoming edges dst (k+1)) := by
      rw [Finset.disjoint_left]
      intro e ha hb
      simp only [A, incoming, Finset.mem_filter] at ha hb
      omega
    have d2 : Disjoint (A k) (outgoing edges src (k+1)) := by
      rw [Finset.disjoint_left]
      intro e ha hb
      simp only [A, outgoing, Finset.mem_filter] at ha hb
      omega
    have hrel : Ideal.Quotient.mk I (edgeProduct label (incoming edges dst (k+1))) =
        Ideal.Quotient.mk I (edgeProduct label (outgoing edges src (k+1))) := by
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨k+1, by omega, hk, rfl⟩
    rw [h1, h2]
    simp only [edgeProduct] at hrel ⊢
    rw [Finset.prod_union d1, Finset.prod_union d2, map_mul, map_mul, hrel]
  have ind : ∀ k, k ≤ n →
      Ideal.Quotient.mk I (edgeProduct label (C 0)) =
        Ideal.Quotient.mk I (edgeProduct label (C k)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [ih (by omega), key k hk]
  have e0 : outgoing edges src 0 = C 0 := by
    ext e
    simp only [C, outgoing, Finset.mem_filter]
    constructor
    · rintro ⟨he, h2⟩; have := (h e he).1; exact ⟨he, by omega⟩
    · rintro ⟨he, h2⟩; exact ⟨he, by omega⟩
  have en : incoming edges dst (n+1) = C n := by
    ext e
    simp only [C, incoming, Finset.mem_filter]
    constructor
    · rintro ⟨he, h2⟩; have := (h e he).1; exact ⟨he, by omega⟩
    · rintro ⟨he, h2⟩; have := (h e he).2; exact ⟨he, by omega⟩
  rw [e0, en]
  exact ind n le_rfl
