import OMAStatements.S_arxiv_2003_13812

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13812.main := by
  intro B _ x y f
  constructor
  · rintro ⟨g, ⟨η⟩, ⟨ε⟩⟩
    let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
    let adj : Bicategory.Adjunction f g :=
      { unit := e.unit.hom
        counit := e.counit.hom
        left_triangle := e.left_triangle_hom
        right_triangle := e.right_triangle_hom }
    exact ⟨g, adj, inferInstanceAs (IsIso e.unit.hom), inferInstanceAs (IsIso e.counit.hom)⟩
  · rintro ⟨g, adj, h1, h2⟩
    haveI : IsIso adj.unit := h1
    haveI : IsIso adj.counit := h2
    exact ⟨g, ⟨asIso adj.unit⟩, ⟨asIso adj.counit⟩⟩
