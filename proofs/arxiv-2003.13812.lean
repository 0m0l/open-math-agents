import OMAStatements.S_arxiv_2003_13812
import Mathlib
open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13812.main := by
  intro B _ x y f
  constructor
  · rintro ⟨g, ⟨η⟩, ⟨ε⟩⟩
    let e := CategoryTheory.Bicategory.Equivalence.mkOfAdjointifyCounit η ε
    exact ⟨g, ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩,
      inferInstanceAs (IsIso e.unit.hom), inferInstanceAs (IsIso e.counit.hom)⟩
  · rintro ⟨g, adj, hu, hc⟩
    exact ⟨g, ⟨asIso adj.unit⟩, ⟨asIso adj.counit⟩⟩
