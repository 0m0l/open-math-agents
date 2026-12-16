import OMAStatements.S_mo_44676
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Functor.EpiMono

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_44676.main := by
  constructor
  · intro C D _ _ L R adj hL X hX
    refine ⟨fun {A B} f i hi => ?_⟩
    have hLi : Mono (L.map i) := inferInstance
    obtain ⟨g, hg⟩ := hX.factors ((adj.homEquiv A X).symm f) (L.map i)
    refine ⟨adj.homEquiv B X g, ?_⟩
    rw [← adj.homEquiv_naturality_left, hg, Equiv.apply_symm_apply]
  · intro C D _ _ L R adj hR X hX
    refine ⟨fun {A B} f e he => ?_⟩
    have hRe : Epi (R.map e) := inferInstance
    obtain ⟨g, hg⟩ := hX.factors (adj.homEquiv X B f) (R.map e)
    refine ⟨(adj.homEquiv X A).symm g, ?_⟩
    rw [← adj.homEquiv_naturality_right_symm, hg, Equiv.symm_apply_apply]
