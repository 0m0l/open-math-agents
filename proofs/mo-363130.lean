import OMAStatements.S_mo_363130
/- References:
Daniel Robert-Nicoud, When is the dual of a limit the same as the colimit of the duals?, 2020, https://mathoverflow.net/questions/363130
-/

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_363130

lemma mo363130_module {K J : Type} [Field K] [SmallCategory J]
    (D : J ⥤ ModuleCat.{0} K) (L : Cone D)
    (hD : ∀ j, FiniteDimensional K (D.obj j)) [FiniteDimensional K L.pt]
    (hL : IsLimit L) :
    Nonempty (IsColimit ((linearDual K).mapCocone L.op)) := by
  classical
  let F := D.op ⋙ linearDual K
  let t := (linearDual K).mapCocone L.op
  let p : colimit F ⟶ t.pt := colimit.desc F t
  have hp (j : J) (a : Module.Dual K (D.obj j)) :
      p.hom ((colimit.ι F (op j)).hom a) = a.comp (L.π.app j).hom :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (colimit.ι_desc (F := F) t (op j))) a
  let E := Module.evalEquiv K L.pt
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget (ModuleCat K)) hL)
  have hb : Function.Bijective p.hom.dualMap := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := E.surjective a
      obtain ⟨y, rfl⟩ := E.surjective b
      apply congrArg E
      apply e.injective
      apply Subtype.ext
      funext j
      change (L.π.app j).hom x = (L.π.app j).hom y
      apply (Module.evalEquiv K (D.obj j)).injective
      ext f
      have h := LinearMap.congr_fun hab ((colimit.ι F (op j)).hom f)
      change (E x) (p.hom ((colimit.ι F (op j)).hom f)) = (E y) (p.hom ((colimit.ι F (op j)).hom f)) at h
      rw [hp] at h
      exact h
    · intro b
      let x (j : J) : D.obj j := (Module.evalEquiv K (D.obj j)).symm
        (b.comp (colimit.ι F (op j)).hom)
      have hx (j : J) (a : Module.Dual K (D.obj j)) :
          a (x j) = b ((colimit.ι F (op j)).hom a) :=
        LinearMap.congr_fun ((Module.evalEquiv K (D.obj j)).apply_symm_apply _) a
      have hs : x ∈ (D ⋙ forget (ModuleCat K)).sections := by
        intro i j f
        change (D.map f).hom (x i) = x j
        apply (Module.evalEquiv K (D.obj j)).injective
        ext a
        change (a.comp (D.map f).hom) (x i) = a (x j)
        rw [hx, hx]
        apply congrArg b
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (colimit.w F f.op)) a
      let v := e.symm ⟨x, hs⟩
      have hv (j : J) : (L.π.app j).hom v = x j :=
        Types.isLimitEquivSections_symm_apply (isLimitOfPreserves (forget (ModuleCat K)) hL) ⟨x, hs⟩ j
      refine ⟨E v, ?_⟩
      have heq : ModuleCat.ofHom (p.hom.dualMap (E v)) = ModuleCat.ofHom b := by
        apply colimit.hom_ext (F := F)
        intro j
        apply ModuleCat.hom_ext
        ext a
        change Module.Dual K (D.obj j.unop) at a
        change (E v) (p.hom ((colimit.ι F (op j.unop)).hom a)) = b _
        rw [hp]
        change a ((L.π.app j.unop).hom v) = _
        rw [hv, hx]
        rfl
      exact congrArg ModuleCat.Hom.hom heq
  let B := LinearEquiv.ofBijective p.hom (LinearMap.dualMap_bijective_iff.mp hb)
  have : IsIso ((colimit.isColimit F).desc t) := by
    change IsIso p
    exact ⟨⟨ModuleCat.ofHom B.symm.toLinearMap,
    ModuleCat.hom_ext (LinearMap.ext B.symm_apply_apply),
    ModuleCat.hom_ext (LinearMap.ext B.apply_symm_apply)⟩⟩
  exact ⟨(colimit.isColimit F).ofPointIso (t := t)⟩

theorem OMA.solution : type_of% @OMA.S_mo_363130.main := by
  intro K J _ _ c D L hD hL h
  obtain ⟨h⟩ := h
  classical
  refine ⟨HomologicalComplex.isColimitOfEval _ _ fun n => ?_⟩
  let ev := HomologicalComplex.eval (ModuleCat K) c n
  letI : FiniteDimensional K (ev.mapCone L).pt := hL n
  exact (mo363130_module (D ⋙ ev) (ev.mapCone L) (fun j => hD j n)
    (hL := isLimitOfPreserves ev h)).some
