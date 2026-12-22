import OMAStatements.S_arxiv_1905_01868

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_01868.main := by
  intro B C E _ _ _ rest extend incl approx adj ass hc hu X Y W e τ
  have hE := adj.fullyFaithfulROfIsIsoCounit
  have hI := ass.fullyFaithfulLOfIsIsoUnit
  haveI := hE.full
  haveI := hE.faithful
  haveI := hI.full
  haveI := hI.faithful
  -- key bijection facts
  have key : ∀ g : rest.obj X ⟶ incl.obj (approx.obj (rest.obj Y)),
      (adj.unit.app X ≫ extend.map g ≫ extend.map (ass.counit.app (rest.obj Y)) =
        τ ≫ adj.unit.app Y) ↔ g ≫ ass.counit.app (rest.obj Y) = rest.map τ := by
    intro g
    have h1 : τ ≫ adj.unit.app Y = adj.unit.app X ≫ extend.map (rest.map τ) := by
      simpa using adj.unit.naturality τ
    rw [h1, ← Functor.map_comp]
    constructor
    · intro h
      have := congrArg (adj.homEquiv _ _).symm h
      simpa [Adjunction.homEquiv_counit] using this
    · intro h; rw [h]
  let f : rest.obj X ⟶ incl.obj (approx.obj (rest.obj Y)) :=
    e.inv ≫ incl.map (ass.homEquiv _ _ (e.hom ≫ rest.map τ))
  have hf : f ≫ ass.counit.app (rest.obj Y) = rest.map τ := by
    simp [f, Adjunction.homEquiv_unit]
  refine ⟨extend.map f, (key f).2 hf, ?_⟩
  intro L hL
  obtain ⟨g, rfl⟩ := extend.map_surjective L
  have hg := (key g).1 hL
  congr 1
  obtain ⟨h, hh⟩ := incl.map_surjective (e.hom ≫ g)
  have : h = ass.homEquiv _ _ (e.hom ≫ rest.map τ) := by
    rw [← hg, ← Category.assoc, ← hh, ← Adjunction.homEquiv_counit, Equiv.apply_symm_apply]
  simp only [f, ← this, hh, Iso.inv_hom_id_assoc]
