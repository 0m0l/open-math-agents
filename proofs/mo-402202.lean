import OMAStatements.S_mo_402202

open CategoryTheory Limits

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/mo-402202.lean#L6-L32 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/mo-402202.lean#L34-L37 (via LTS Wiki)
-- Each rational vector space is already projective. At the point of evaluation, the
-- adjunction unit splits its counit, giving the required pointwise epimorphism.
theorem OMA.solution : type_of% @OMA.S_mo_402202.main := by
  intro C _ V
  classical
  let : EnoughProjectives (C ⥤ ModuleCat ℚ) := ⟨fun W => by
    let adj (c : C) := evaluationAdjunctionRight (ModuleCat.{0} ℚ) c
    let P (c : C) := (evaluationLeftAdjoint (ModuleCat.{0} ℚ) c).obj (W.obj c)
    let p (c : C) : P c ⟶ W := (adj c).counit.app W
    let (c : C) : Projective (P c) := (adj c).map_projective _ inferInstance
    let q : ∐ P ⟶ W := Sigma.desc p
    have : Epi q := (NatTrans.epi_iff_epi_app q).2 fun c => by
      have : Epi ((p c).app c) := epi_of_epi_fac ((adj c).right_triangle_components W)
      exact epi_of_epi_fac (congrArg (fun f : P c ⟶ W => f.app c) (Sigma.ι_desc p c))
    exact ⟨⟨∐ P, q⟩⟩⟩
  exact ⟨ProjectiveResolution.of V⟩
