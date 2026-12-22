import OMAStatements.S_mo_408345
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_408345.main := by
  intro C D _ _ F U adj
  refine ⟨?_, ?_⟩
  · intro A A' B B' i r j s
    rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_left_symm]
    exact (adj.homEquiv _ _).symm.apply_eq_iff_eq.symm
  · constructor
    · intro h X
      constructor
      intro Z f g hfg
      apply h
      have key : ∀ k : Z ⟶ X,
          (adj.homEquiv Z (F.obj X)).symm (k ≫ adj.unit.app X) = F.map k := by
        intro k
        rw [adj.homEquiv_counit, F.map_comp, Category.assoc,
          adj.left_triangle_components, Category.comp_id]
      rw [← key f, ← key g]
      exact congrArg _ hfg
    · intro h X Y f g hfg
      have := h Y
      rw [← cancel_mono (adj.unit.app Y)]
      have hf : f ≫ adj.unit.app Y = adj.unit.app X ≫ U.map (F.map f) :=
        adj.unit.naturality f
      have hg : g ≫ adj.unit.app Y = adj.unit.app X ≫ U.map (F.map g) :=
        adj.unit.naturality g
      rw [hf, hg, hfg]
