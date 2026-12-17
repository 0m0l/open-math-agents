import OMAStatements.S_mo_461162
import Mathlib

open CategoryTheory Opposite TopologicalSpace TopCat in
theorem OMA.solution : type_of% @OMA.S_mo_461162.main := by
  refine ⟨?_, fun h => ?_⟩
  · intro X _ F hF U
    have hG := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types F).1 hF
    let V : U → Opens X := fun x => OMA.S_mo_461162.pointOpen x.1
    have hV : U = iSup V := by
      apply le_antisymm
      · intro y hy
        exact (Opens.mem_iSup (s := V)).2 ⟨⟨y, hy⟩, rfl⟩
      · exact iSup_le fun x => by
          intro y hy
          rw [show y = x.1 from hy]; exact x.2
    have compat : ∀ sf : ∀ x : U, F.obj (op (V x)), TopCat.Presheaf.IsCompatible F V sf := by
      intro sf
      unfold TopCat.Presheaf.IsCompatible
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · have hb : V i ⊓ V j = ⊥ := by
          rw [eq_bot_iff]; intro y hy
          exact absurd (Subtype.ext ((show y = i.1 from hy.1).symm.trans hy.2)) hij
        have it := TopCat.Sheaf.isTerminalOfEqEmpty ⟨F, hF⟩ hb
        haveI := (Limits.Types.isTerminalEquivUnique _ it).instSubsingleton
        exact Subsingleton.elim _ _
    have glue : ∀ (s : F.obj (op U)) (x : U),
        F.map (Opens.leSupr V x).op (F.map (eqToHom hV.symm).op s) =
          OMA.S_mo_461162.pointRestrictions F U s x := by
      intro s x
      rw [← ConcreteCategory.comp_apply, ← F.map_comp]
      rfl
    constructor
    · intro s t hst
      obtain ⟨g, -, hg⟩ := hG V (fun x => OMA.S_mo_461162.pointRestrictions F U s x) (compat _)
      have e1 := hg _ (fun x => glue s x)
      have e2 := hg _ (fun x => by rw [glue t x, hst])
      have e3 := e1.trans e2.symm
      have := congrArg (F.map (eqToHom hV).op) e3
      rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp,
        eqToHom_trans, eqToHom_refl, op_id, F.map_id, ConcreteCategory.id_apply,
        ConcreteCategory.id_apply] at this
    · intro f
      obtain ⟨g, hg, -⟩ := hG V f (compat _)
      refine ⟨F.map (eqToHom hV).op g, funext fun x => ?_⟩
      rw [← hg x]
      show F.map _ (F.map _ g) = _
      rw [← ConcreteCategory.comp_apply, ← F.map_comp]
      rfl
  · have hD : @DiscreteTopology (TopCat.of PUnit) _ := ⟨Subsingleton.elim _ _⟩
    obtain ⟨e⟩ := @h (TopCat.of PUnit) hD ((Functor.const _).obj PUnit)
      (TopCat.Presheaf.isSheaf_on_punit_of_isTerminal _ Limits.Types.isTerminalPunit) ⊥
    exact (e PUnit.unit).1.2
