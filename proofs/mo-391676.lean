import OMAStatements.S_mo_391676
open OMA.S_mo_391676
open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace Mo391676

abbrev One := Discrete PUnit.{u+1}
abbrev A := One.{u} ⥤ Type u
abbrev E := SmallFunctors A.{u}

def point : One.{u} := ⟨PUnit.unit⟩

abbrev const (T : Type u) : A.{u} := (Functor.const One.{u}).obj T

def liftHom {T : Type u} {X : A.{u}} (f : T → X.obj point) : const T ⟶ X where
  app j := by
    have h : j = point := Subsingleton.elim _ _
    exact h.symm ▸ (TypeCat.ofHom f : (const T).obj point ⟶ X.obj point)
  naturality i j g := by
    have hi : i = point := Subsingleton.elim _ _
    have hj : j = point := Subsingleton.elim _ _
    subst i
    subst j
    have hg : g = 𝟙 point := Subsingleton.elim _ _
    subst g
    simp [const]

@[simp] lemma liftHom_app {T : Type u} {X : A.{u}} (f : T → X.obj point) :
    (liftHom f).app point = TypeCat.ofHom f := rfl

lemma hom_ext {T : Type u} {X : A.{u}} {f g : const T ⟶ X}
    (h : f.app point = g.app point) : f = g := by
  ext j x
  have hj : j = point := Subsingleton.elim _ _
  subst j
  rw [h]

noncomputable def collapse {T : Type u} (a b : T) : T → T := by
  classical
  exact fun x => if x = b then a else x

lemma collapse_noninj {T : Type u} {a b : T} (h : a ≠ b) :
    ¬ Function.Injective (collapse a b) := by
  classical
  intro hi
  apply h
  apply hi
  simp [collapse, h]

abbrev shape (T : Type u) : MultispanShape where
  L := {p : T × T // p.1 ≠ p.2}
  R := ULift.{u} Bool
  fst _ := ⟨true⟩
  snd _ := ⟨false⟩

noncomputable def empHom (T : Type u) : const PEmpty.{u+1} ⟶ const T :=
  liftHom PEmpty.elim

noncomputable abbrev index (T : Type u) : MultispanIndex (shape T) Aᵒᵖ where
  left _ := op (const T)
  right b := if b.down then op (const T) else op (const PEmpty.{u+1})
  fst p := (liftHom (X := const T) (collapse p.val.1 p.val.2)).op
  snd _ := (empHom T).op

noncomputable abbrev diagram (T : Type u) := (index T).multispan ⋙ coyoneda

noncomputable def bad (T : Type u) : E.{u} :=
  ⟨colimit (diagram T), ⟨WalkingMultispan (shape T), inferInstance,
    (index T).multispan, colimit.cocone (diagram T), rfl, ⟨colimit.isColimit _⟩⟩⟩

abbrev topLeg {T : Type u} : WalkingMultispan (shape T) :=
  WalkingMultispan.right ⟨true⟩

abbrev botLeg {T : Type u} : WalkingMultispan (shape T) :=
  WalkingMultispan.right ⟨false⟩

def emptyAt (X : A.{u}) : const PEmpty.{u+1} ⟶ X := liftHom PEmpty.elim

noncomputable def base (T : Type u) (X : A.{u}) : (bad T).obj.obj X :=
  (colimit.ι (diagram T) botLeg).app X (emptyAt X)

lemma smallEval (T : Type u) (X : A.{u})
    (h : Cardinal.mk (X.obj point) < Cardinal.mk T) :
    Subsingleton ((bad T).obj.obj X) := by
  have hv := isColimitOfPreserves ((evaluation A (Type u)).obj X)
    (colimit.isColimit (diagram T))
  have top_eq (f : const T ⟶ X) :
      (colimit.ι (diagram T) topLeg).app X f = base T X := by
    have hf : ¬ Function.Injective (f.app point) :=
      fun hi => (not_le_of_gt h) (Cardinal.mk_le_of_injective hi)
    obtain ⟨a, b, hab, hn⟩ : ∃ a b, f.app point a = f.app point b ∧ a ≠ b := by
      simpa [Function.Injective] using hf
    let p : (shape T).L := ⟨(a,b), hn⟩
    have he : liftHom (X := const T) (collapse a b) ≫ f = f := by
      apply hom_ext
      ext x
      change f.app point (collapse a b x) = f.app point x
      classical
      by_cases hx : x = b
      · simpa [collapse, hx] using hab
      · have hx' : (x : T) ≠ b := hx
        rw [show collapse a b x = x by unfold collapse; exact if_neg hx']
    have hl := congrArg (fun n => n.app X f) ((colimit.cocone (diagram T)).w
      (WalkingMultispan.Hom.fst p))
    have hr := congrArg (fun n => n.app X f) ((colimit.cocone (diagram T)).w
      (WalkingMultispan.Hom.snd p))
    change (colimit.ι (diagram T) topLeg).app X
        (liftHom (X := const T) (collapse a b) ≫ f) =
      (colimit.ι (diagram T) (WalkingMultispan.left p)).app X f at hl
    change (colimit.ι (diagram T) botLeg).app X (empHom T ≫ f) =
      (colimit.ι (diagram T) (WalkingMultispan.left p)).app X f at hr
    have hb : empHom T ≫ f = emptyAt X := by
      apply hom_ext
      ext x
      exact x.elim
    erw [he] at hl
    erw [hb] at hr
    exact hl.trans hr.symm
  have all_eq (x : (bad T).obj.obj X) : x = base T X := by
    obtain ⟨j, f, hf⟩ := Types.jointly_surjective_of_isColimit hv x
    change (colimit.ι (diagram T) j).app X f = x at hf
    rw [← hf]
    cases j with
    | left p =>
      have hr := congrArg (fun n => n.app X f) ((colimit.cocone (diagram T)).w
        (WalkingMultispan.Hom.snd p))
      change (colimit.ι (diagram T) botLeg).app X (empHom T ≫ f) =
        (colimit.ι (diagram T) (WalkingMultispan.left p)).app X f at hr
      have hb : empHom T ≫ f = emptyAt X := by
        apply hom_ext
        ext x
        exact x.elim
      erw [hb] at hr
      exact hr.symm
    | right b =>
      obtain ⟨b⟩ := b
      cases b
      · have hb : f = emptyAt X := by
          apply hom_ext
          ext x
          exact x.elim
        subst f
        rfl
      · exact top_eq f
  exact ⟨fun x y => (all_eq x).trans (all_eq y).symm⟩

noncomputable def testLeg (T : Type u) :
    (j : WalkingMultispan (shape T)) →
      ((diagram T ⋙ (evaluation A (Type u)).obj (const T)).obj j ⟶ ULift.{u} Bool)
  | .left _ => TypeCat.ofHom (fun _ => ⟨false⟩)
  | .right ⟨false⟩ => TypeCat.ofHom (fun _ => ⟨false⟩)
  | .right ⟨true⟩ => by
    classical
    exact TypeCat.ofHom (fun f => ⟨if Function.Injective (f.app point) then true else false⟩)

noncomputable def testCocone (T : Type u) :
    Cocone (diagram T ⋙ (evaluation A (Type u)).obj (const T)) where
  pt := ULift.{u} Bool
  ι :=
    { app := testLeg T
      naturality := by
        intro i j f
        change WalkingMultispan.Hom i j at f
        cases f with
        | id i => simp
        | fst p =>
          classical
          ext g
          change (ULift.up (if Function.Injective
            ((liftHom (X := const T) (collapse p.val.1 p.val.2) ≫ g).app point)
              then true else false) : ULift.{u} Bool) = ⟨false⟩
          classical
          have h : ¬ Function.Injective
              ((liftHom (X := const T) (collapse p.val.1 p.val.2) ≫ g).app point) := by
            intro hi
            apply collapse_noninj p.property
            intro x y he
            apply hi
            change g.app point (collapse p.val.1 p.val.2 x) =
              g.app point (collapse p.val.1 p.val.2 y)
            exact congrArg (fun t : T => g.app point t) he
          rw [if_neg h]
        | snd p => rfl }

lemma nontriv (T : Type u) :
    (colimit.ι (diagram T) topLeg).app (const T) (𝟙 (const T)) ≠ base T (const T) := by
  intro h
  let hv := isColimitOfPreserves ((evaluation A (Type u)).obj (const T))
    (colimit.isColimit (diagram T))
  have ht := congrArg (fun f => f (𝟙 (const T))) (hv.fac (testCocone T) topLeg)
  have hb := congrArg (fun f => f (emptyAt (const T))) (hv.fac (testCocone T) botLeg)
  classical
  change hv.desc (testCocone T) ((colimit.ι (diagram T) topLeg).app (const T)
    (𝟙 (const T))) = ULift.up
      (if Function.Injective ((𝟙 (const T) : const T ⟶ const T).app point) then true else false) at ht
  change hv.desc (testCocone T) (base T (const T)) = ULift.up false at hb
  have hi : Function.Injective ((𝟙 (const T) : const T ⟶ const T).app point) := fun _ _ e => e
  rw [h, hb, if_pos hi] at ht
  cases ht

lemma bounded (G : E.{u}) : ∃ κ : Cardinal.{u}, ∀ μ > κ,
    Subsingleton (G ⟶ bad (Quotient.out μ)) := by
  obtain ⟨J, hJ, D, c, hGc, ⟨hc⟩⟩ := G.property
  letI := hJ
  let S := Σ j : J, (D.obj j).unop.obj point
  refine ⟨Cardinal.mk S, ?_⟩
  intro μ hμ
  have inst (j : J) : Subsingleton ((bad (Quotient.out μ)).obj.obj (D.obj j).unop) := by
    apply smallEval
    rw [Cardinal.mk_out]
    exact lt_of_le_of_lt (Cardinal.mk_le_of_injective
      (f := fun x => (⟨j, x⟩ : S)) (fun _ _ h => by cases h; rfl)) hμ
  constructor
  intro f g
  let hf : c.pt ⟶ (bad (Quotient.out μ)).obj := eqToHom hGc ≫ f.hom
  let hg : c.pt ⟶ (bad (Quotient.out μ)).obj := eqToHom hGc ≫ g.hom
  have hfg : hf = hg := by
    apply hc.hom_ext
    intro j
    apply (coyonedaEquiv (X := (D.obj j).unop)).injective
    letI := inst j
    exact Subsingleton.elim _ _
  apply ObjectProperty.hom_ext
  apply (cancel_epi (eqToHom hGc)).mp
  exact hfg

abbrev Family (G : E.{u}) := ∀ κ : Cardinal.{u}, G ⟶ bad (Quotient.out κ)

instance familySmall [LocallySmall.{u} E.{u}] (G : E.{u}) : Small.{u} (Family G) := by
  obtain ⟨κ, hκ⟩ := bounded G
  letI := Cardinal.small_Iic κ
  apply small_of_injective (f := fun (f : Family G) (μ : Set.Iic κ) => f μ)
  intro f g h
  funext μ
  by_cases hm : μ ≤ κ
  · exact congrFun h ⟨μ, hm⟩
  · exact (hκ μ (lt_of_not_ge hm)).elim _ _

noncomputable def weightMap [LocallySmall.{u} E.{u}] {G H : E.{u}ᵒᵖ} (f : G ⟶ H)
    (x : Shrink.{u} (Family G.unop)) : Shrink.{u} (Family H.unop) :=
  equivShrink _ (fun κ => f.unop ≫ (equivShrink _).symm x κ)

noncomputable def weight [LocallySmall.{u} E.{u}] : E.{u}ᵒᵖ ⥤ Type u where
  obj G := Shrink.{u} (Family G.unop)
  map f := TypeCat.ofHom (weightMap f)
  map_id := by
    intro G
    ext : 2
    funext x
    change weightMap (𝟙 G) x = x
    apply (equivShrink _).symm.injective
    simp [weightMap]
  map_comp := by
    intro G H K f g
    ext : 2
    funext x
    change weightMap (f ≫ g) x = weightMap g (weightMap f x)
    apply (equivShrink _).symm.injective
    simp [weightMap, Category.assoc]

noncomputable def projection [LocallySmall.{u} E.{u}] (κ : Cardinal.{u}) :
    weight ⟶ shrinkYoneda.{u}.obj (bad (Quotient.out κ)) where
  app G := TypeCat.ofHom (fun x => shrinkYonedaObjObjEquiv.symm ((equivShrink _).symm x κ))
  naturality := by
    intro G H f
    ext : 2
    funext x
    change shrinkYonedaObjObjEquiv.symm ((equivShrink _).symm (weightMap f x) κ) =
      (shrinkYoneda.{u}.obj (bad (Quotient.out κ))).map f
        (shrinkYonedaObjObjEquiv.symm ((equivShrink _).symm x κ))
    erw [shrinkYoneda_obj_map]
    simp [weightMap]

lemma postcomp [LocallySmall.{u} E.{u}] {X Y G : E.{u}} (p : X ⟶ Y)
    (x : (shrinkYoneda.{u}.obj X).obj (op G)) :
    shrinkYonedaObjObjEquiv ((shrinkYoneda.{u}.map p).app (op G) x) =
      shrinkYonedaObjObjEquiv x ≫ p := by
  change (equivShrink (G ⟶ Y)).symm
    (equivShrink (G ⟶ Y) ((equivShrink (G ⟶ X)).symm x ≫ p)) = _
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def toEmpty (F : A.{u} ⥤ Type u) :
    F ⟶ coyoneda.obj (op (const PEmpty.{u+1})) where
  app X := TypeCat.ofHom (fun _ => emptyAt X)
  naturality := by
    intro X Y f
    ext : 2
    funext x
    change emptyAt Y = emptyAt X ≫ f
    apply hom_ext
    ext z
    exact z.elim

noncomputable def zeroHom (G : E.{u}) (T : Type u) : G ⟶ bad T :=
  ObjectProperty.homMk (toEmpty G.obj ≫ colimit.ι (diagram T) botLeg)

lemma zeroHom_apply (G : E.{u}) (T : Type u) (X : A.{u}) (x : G.obj.obj X) :
    (zeroHom G T).hom.app X x = base T X := rfl

noncomputable def chosenFamily (κ : Cardinal.{u}) : Family (bad (Quotient.out κ)) := by
  classical
  exact fun μ => if h : κ = μ then h ▸ (𝟙 (bad (Quotient.out κ)))
    else zeroHom _ _

lemma chosenFamily_eq (κ : Cardinal.{u}) :
    chosenFamily κ κ = 𝟙 (bad (Quotient.out κ)) := by
  classical
  simp [chosenFamily]

lemma fails : ¬ IsTotal.{u} E.{u} := by
  rintro ⟨hl, hr⟩
  letI := hl
  letI : (shrinkYoneda.{u} (C := E)).IsRightAdjoint := hr
  let Y := shrinkYoneda.{u} (C := E)
  let adj := Adjunction.ofIsRightAdjoint Y
  let W := weight.{u}
  let R := Y.leftAdjoint.obj W
  obtain ⟨κ, hκ⟩ := bounded R
  let μ : Cardinal.{u} := 2 ^ κ
  have hμ : κ < μ := Cardinal.cantor κ
  let B := bad (Quotient.out μ)
  let p : R ⟶ B := (adj.homEquiv W B).symm (projection μ)
  let v : W.obj (op B) := equivShrink (Family B) (chosenFamily μ)
  let q : B ⟶ R := shrinkYonedaObjObjEquiv ((adj.unit.app W).app (op B) v)
  have he : adj.unit.app W ≫ Y.map p = projection μ := by
    calc
      _ = adj.homEquiv W B p := (adj.homEquiv_unit W B p).symm
      _ = _ := (adj.homEquiv W B).apply_symm_apply _
  have hev := congrArg (fun t : W ⟶ Y.obj B => t.app (op B) v) he
  have hpq : q ≫ p = 𝟙 B := by
    change (Y.map p).app (op B) ((adj.unit.app W).app (op B) v) =
      (projection μ).app (op B) v at hev
    have hh := congrArg shrinkYonedaObjObjEquiv hev
    rw [postcomp] at hh
    let e : (Y.obj B).obj (op B) ≃ (B ⟶ B) := shrinkYonedaObjObjEquiv
    change q ≫ p = e (e.symm ((equivShrink (Family B)).symm v μ)) at hh
    calc
      q ≫ p = e (e.symm ((equivShrink (Family B)).symm v μ)) := hh
      _ = (equivShrink (Family B)).symm v μ := e.apply_symm_apply _
      _ = 𝟙 B := by simp only [v, Equiv.symm_apply_apply, chosenFamily_eq, B]
  have hp : p = zeroHom R (Quotient.out μ) := (hκ μ hμ).elim _ _
  let T := Quotient.out μ
  let x := (colimit.ι (diagram T) topLeg).app (const T) (𝟙 (const T))
  have hh := congrArg (fun f : B ⟶ B => f.hom.app (const T) x) hpq
  rw [hp] at hh
  change (zeroHom R T).hom.app (const T) (q.hom.app (const T) x) = x at hh
  rw [zeroHom_apply] at hh
  exact nontriv T hh.symm

end Mo391676

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391676.main) := by
  intro h
  exact Mo391676.fails (h Mo391676.One).1
