import OMAStatements.S_mo_389789

open CategoryTheory CategoryTheory.PreGaloisCategory

theorem OMA.solution : type_of% @OMA.S_mo_389789.main := by
  intro C _ _ F _
  let transition : ∀ {A B : PointedGaloisObject F}, (A ⟶ B) → Aut A.obj →* Aut B.obj :=
    fun f => autMapHom f.val
  refine ⟨transition, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro A B f σ
    exact comp_autMap f.val σ
  · intro A
    apply MonoidHom.ext
    intro σ
    change autMap (𝟙 A.obj) σ = σ
    simp
  · intro A B D f g
    apply MonoidHom.ext
    intro σ
    change autMap (f.val ≫ g.val) σ = autMap g.val (autMap f.val σ)
    simp
  · intro t ht
    funext A B f
    apply MonoidHom.ext
    intro σ
    change t f σ = autMap f.val σ
    exact (autMap_unique f.val σ (t f σ) (ht.1 f σ)).symm
