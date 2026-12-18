import OMAStatements.S_mo_371041
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_371041
private abbrev b : B := SingleObj.star _
private abbrev Y := yoneda.obj b
private abbrev K := CostructuredArrow yoneda Y
private instance (i : K) : IsIso i.hom := by
  rw [← yoneda.map_preimage i.hom]
  infer_instance
private noncomputable def arr (i j : K) : i ⟶ j := CostructuredArrow.homMk (yoneda.preimage (i.hom ≫ inv j.hom)) (by simp)
private noncomputable instance (i j : K) : Unique (i ⟶ j) where
  default := arr i j
  uniq f := by
    apply CostructuredArrow.hom_ext
    apply yoneda.map_injective
    apply (cancel_mono j.hom).1
    simp
private noncomputable def eqv : Over Y ≌ Type := by
  let k : Kᵒᵖ := Opposite.op (CostructuredArrow.mk (𝟙 Y))
  let ev := (evaluation Kᵒᵖ (Type)).obj k
  apply (overEquivPresheafCostructuredArrow Y).trans
  refine ⟨ev, Functor.const _, ?_, ?_, ?_⟩
  · refine NatIso.ofComponents (fun P => ?_) ?_
    · refine NatIso.ofComponents (fun i => P.mapIso (⟨(arr k.unop i.unop).op, (arr i.unop k.unop).op, Quiver.Hom.unop_inj (Subsingleton.elim _ _), Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩ : i ≅ k)) ?_
      intro i j f
      change P.map f ≫ P.map _ = P.map _ ≫ 𝟙 _
      rw [Category.comp_id, ← P.map_comp]
      congr 1
      apply Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    · intro P Q f; ext i x; exact (NatTrans.naturality_apply f _ x).symm
  · exact Iso.refl _
  · intro P; ext x; change P.map _ x = x; rw [show (arr k.unop k.unop).op = 𝟙 k from Quiver.Hom.unop_inj (Subsingleton.elim _ _), P.map_id]; rfl
private lemma comparable {C : Type*} [Category C] (e : C ≌ Type) (i j : C) : Nonempty (i ⟶ j) ∨ Nonempty (j ⟶ i) := by
  classical
  by_cases h : Nonempty (e.functor.obj j)
  · exact Or.inl ⟨e.functor.preimage (↾fun _ => h.some)⟩
  · exact Or.inr ⟨e.functor.preimage (↾fun x => (h ⟨x⟩).elim)⟩
theorem OMA.solution : type_of% @OMA.S_mo_371041.main := by
  classical
  refine ⟨Y, terminal.from Y, ?_, ⟨eqv⟩, ?_⟩
  · haveI : ∀ i, Epi ((terminal.from Y).app i) := by
      intro i
      suffices hs : Function.Surjective ((terminal.from Y).app i) by
        constructor
        intro Z g h he
        ext z
        obtain ⟨w,rfl⟩ := hs z
        exact ConcreteCategory.congr_hom he w
      
      intro x
      refine ⟨(1 : Multiplicative (ZMod 2)), ?_⟩
      let q : (yoneda.obj i.unop ⟶ ⊤_ E) ≃ (⊤_ E).obj i := yonedaEquiv
      apply q.symm.injective
      exact terminalIsTerminal.hom_ext _ _
    exact NatTrans.epi_of_epi_app _
  · rintro ⟨e⟩
    let a : b ⟶ b := Multiplicative.ofAdd (1 : ZMod 2)
    let d : Y ⟶ Y ⨯ Y := prod.lift (𝟙 _) (𝟙 _)
    let t : Y ⟶ Y ⨯ Y := prod.lift (𝟙 _) (yoneda.map a)
    have hn : yoneda.map a ≠ 𝟙 Y := by
      intro h
      have hh : a = 𝟙 b := yoneda.map_injective (h.trans (yoneda.map_id _).symm)
      exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1) hh
    rcases comparable e (Over.mk d) (Over.mk t) with hf | hf <;> obtain ⟨f⟩ := hf
    · have h := Over.w f
      change f.left ≫ t = d at h
      have h1 := congrArg (· ≫ prod.fst) h
      have h2 := congrArg (· ≫ prod.snd) h
      simp only [Category.assoc, t, d, prod.lift_fst, prod.lift_snd, Category.comp_id] at h1 h2
      simp_all
    · have h := Over.w f
      change f.left ≫ d = t at h
      have h1 := congrArg (· ≫ prod.fst) h
      have h2 := congrArg (· ≫ prod.snd) h
      simp only [Category.assoc, t, d, prod.lift_fst, prod.lift_snd, Category.comp_id] at h1 h2
      simp_all
