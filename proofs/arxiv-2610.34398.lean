import OMAStatements.S_arxiv_2610_34398
import Mathlib

open CategoryTheory

 theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34398.main := by
  intro k R _ _ _ _ T T₀ hT g hg
  refine ⟨⟨T₀, hg.1, 𝟙 T₀, inferInstance⟩, ?_⟩
  intro X hX h
  rcases hX with ⟨Y, hY, p, hp⟩
  letI : Epi p := hp
  letI : Projective (ModuleCat.of R R) :=
    ModuleCat.projective_of_free (Module.Basis.singleton Unit R)
  obtain ⟨q, hq⟩ := Projective.factors h p
  obtain ⟨v, hv⟩ := hg.2 Y hY q
  refine ⟨v ≫ p, ?_⟩
  rw [← Category.assoc, hv, hq]
