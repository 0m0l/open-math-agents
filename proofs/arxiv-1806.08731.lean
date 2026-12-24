import OMAStatements.S_arxiv_1806_08731

open OMA.S_arxiv_1806_08731

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_08731.main := by
  intro m hm
  dsimp only
  let l := 3 * m - 2
  change ∃ e : Source l ≃ Target l, _
  let forward (p : Source l) : Target l :=
    ⟨(l - p.val.1 - p.val.2.1 - 1, p.val.1, 1 + p.val.2.1 + p.val.2.2), by
      have hp := p.property
      dsimp only at hp ⊢
      constructor <;> omega⟩
  let backward (p : Target l) : Source l :=
    ⟨(p.val.2.1, l - 1 - p.val.1 - p.val.2.1, p.val.1 + p.val.2.1 + p.val.2.2 - l), by
      have hp := p.property.1
      have hpos : 0 < l := by dsimp [l]; omega
      dsimp only at hp ⊢
      omega⟩
  let e : Source l ≃ Target l :=
    { toFun := forward
      invFun := backward
      left_inv := by
        intro p
        have hp := p.property
        apply Subtype.ext
        rcases p with ⟨⟨a, b, c⟩, hab⟩
        dsimp [forward, backward] at hp ⊢
        apply Prod.ext
        · rfl
        · apply Prod.ext <;> dsimp only <;> omega
      right_inv := by
        intro p
        have hp := p.property.1
        have hsum := p.property.2
        apply Subtype.ext
        rcases p with ⟨⟨a, b, c⟩, hab⟩
        dsimp [forward, backward] at hp hsum ⊢
        apply Prod.ext
        · dsimp only
          omega
        · apply Prod.ext
          · rfl
          · dsimp only
            omega }
  refine ⟨e, fun p => rfl, fun p => rfl, ?_⟩
  intro p
  have hp := p.property
  change l - p.val.1 - p.val.2.1 - 1 + 2 * p.val.1 +
      3 * (1 + p.val.2.1 + p.val.2.2) =
    p.val.1 + 2 * p.val.2.1 + 3 * p.val.2.2 + 3 * m
  dsimp [l] at hp ⊢
  omega
