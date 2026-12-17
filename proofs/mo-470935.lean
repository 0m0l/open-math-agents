import OMAStatements.S_mo_470935

open CategoryTheory TrivSqZeroExt OMA.S_mo_470935 in
theorem OMA.solution : type_of% @OMA.S_mo_470935.main := by
  intro k _ V _ _ W _ _ F
  have key : ∀ f : V →ₗ[k] W, encodedFunctor f = F ↔
      (TrivSqZeroExt.map f).toMonoidHom =
        (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm F := by
    intro f
    unfold encodedFunctor
    constructor
    · rintro rfl; simp
    · intro h; rw [h]; simp
  simp only [key]
  constructor
  · rintro ⟨hadd, halg, hfst⟩
    set g := (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm F with hg
    have hinl : ∀ r : k, g (inl r) = inl r := fun r => halg r
    have hinr : ∀ v : V, g (inr v) = inr (g (inr v)).snd := by
      intro v; ext
      · simp [hfst]
      · rfl
    let f : V →ₗ[k] W :=
      { toFun := fun v => (g (inr v)).snd
        map_add' := fun x y => by
          change (g (inr (x + y))).snd = (g (inr x)).snd + (g (inr y)).snd
          rw [inr_add, hadd]; rfl
        map_smul' := fun r v => by
          have h1 := g.map_mul (inl r) (inr v)
          rw [inl_mul_inr, hinl, hinr v, inl_mul_inr] at h1
          simp only [RingHom.id_apply]
          rw [h1]; rfl }
    have hgf : (TrivSqZeroExt.map f).toMonoidHom = g := by
      ext x
      · change (map f x).fst = (g x).fst
        simp [hfst]
      · change (map f x).snd = (g x).snd
        conv_rhs => rw [← inl_fst_add_inr_snd_eq x, hadd, hinl]
        simp [f]
    refine ⟨f, hgf, fun f' hf' => ?_⟩
    ext v
    have := congrArg (fun φ : TrivSqZeroExt k V →* TrivSqZeroExt k W => (φ (inr v)).snd)
      (hf'.trans hgf.symm)
    simpa using this
  · rintro ⟨f, hf, -⟩
    obtain rfl := (key f).mpr hf
    unfold preservesStructure encodedFunctor
    simp only [Equiv.symm_apply_apply]
    exact ⟨fun x y => map_add (map f) x y, fun r => (map f).commutes r, fun x => fst_map f x⟩
