import OMAStatements.S_arxiv_1811_06188

open OMA.S_arxiv_1811_06188 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1811_06188.main := by
  intro n τ weight
  have hl : ∀ (l : List (Fin (n + 2))) (f : Fin (n + 2) → CylindricalBraid n τ),
      (∀ j, SemidirectProduct.rightHom (f j) = 1) →
      SemidirectProduct.rightHom (l.map f).prod = 1 := by
    intro l f hf
    rw [map_list_prod, List.map_map]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact hf j
  have hs : ∀ i, SemidirectProduct.rightHom (strandWinding τ i) = Multiplicative.ofAdd 1 := by
    intro i
    simp only [strandWinding, map_mul]
    rw [hl _ _ (fun j => by simp [crossing]), hl _ _ (fun j => by simp [crossing])]
    simp [seam]
  rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, translation,
    map_list_prod, List.map_ofFn, List.prod_ofFn]
  have : ∀ i, (⇑SemidirectProduct.rightHom ∘ fun i => strandWinding τ i ^ weight i) i
      = Multiplicative.ofAdd (weight i) := by
    intro i
    simp only [Function.comp, map_zpow, hs]
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  simp only [this, ← ofAdd_sum]
  exact ofAdd_eq_one
