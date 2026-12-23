import OMAStatements.S_mo_433382

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_433382.main := by
  intro X
  -- Helper: constant map [0] -> [n] sending 0 to i
  let c : ∀ (n : ℕ) (i : Fin (n + 1)), SimplexCategory.mk 0 ⟶ SimplexCategory.mk n :=
    fun n i => SimplexCategory.Hom.mk (OrderHom.const (Fin 1) i)
  -- Helper: map [1] -> [n] sending 0 to i and 1 to j (for i ≤ j)
  let seg : ∀ (n : ℕ) (i j : Fin (n + 1)), i ≤ j →
      (SimplexCategory.mk 1 ⟶ SimplexCategory.mk n) :=
    fun n i j hij => SimplexCategory.Hom.mk
      ⟨fun k => if k = 0 then i else j, by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all⟩
  -- Key lemma: if X.map (δ 0) x = X.map (δ 1) x, then X.map (c n i) x = X.map (c n 0) x
  have h_const : ∀ (x : X.obj (SimplexCategory.mk 0)),
      X.map (SimplexCategory.δ (n := 0) 0) x = X.map (SimplexCategory.δ (n := 0) 1) x →
      ∀ (n : ℕ) (i : Fin (n + 1)), X.map (c n i) x = X.map (c n 0) x := by
    intro x hx n i
    have h0 : (0 : Fin (n + 1)) ≤ i := Fin.zero_le i
    have h_comp1 : SimplexCategory.δ (n := 0) 1 ≫ seg n 0 i h0 = c n 0 := by
      ext k
      fin_cases k
      rfl
    have h_comp0 : SimplexCategory.δ (n := 0) 0 ≫ seg n 0 i h0 = c n i := by
      ext k
      fin_cases k
      rfl
    rw [← h_comp0, ← h_comp1, Functor.map_comp, Functor.map_comp]
    exact congrArg (X.map (seg n 0 i h0)) hx
  -- Equivalence with X.sections
  let e_sec : X.sections ≃
      {x : X.obj (SimplexCategory.mk 0) //
        X.map (SimplexCategory.δ (n := 0) 0) x = X.map (SimplexCategory.δ (n := 0) 1) x} :=
    { toFun := fun s =>
        ⟨s.1 (SimplexCategory.mk 0),
          (s.2 (SimplexCategory.δ (n := 0) 0)).trans (s.2 (SimplexCategory.δ (n := 0) 1)).symm⟩
      invFun := fun ⟨x, hx⟩ =>
        ⟨fun Δ => X.map (c Δ.len 0) x, by
          intro Δ₁ Δ₂ f
          have hf : c Δ₁.len 0 ≫ f = c Δ₂.len (f.toOrderHom 0) := by
            ext k
            fin_cases k
            rfl
          change (X.map (c Δ₁.len 0) ≫ X.map f) x = X.map (c Δ₂.len 0) x
          rw [← Functor.map_comp, hf]
          exact h_const x hx Δ₂.len (f.toOrderHom 0)⟩
      left_inv := by
        intro s
        ext Δ
        exact s.2 (c Δ.len 0)
      right_inv := by
        intro ⟨x, hx⟩
        ext
        have hid : c 0 0 = 𝟙 (SimplexCategory.mk 0) := by
          ext k
          fin_cases k
          rfl
        change X.map (c 0 0) x = x
        rw [hid, X.map_id]
        rfl }
  exact ⟨(Types.limitEquivSections X).trans e_sec⟩
