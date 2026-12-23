import OMAStatements.S_mo_70612

open OMA.S_mo_70612 CategoryTheory CategoryTheory.Limits
open Cospan

private def objs (A B C : SSet.{0}) : Cospan → SSet.{0}
  | a => A
  | b => B
  | c => C

private theorem impossible {p q : Cospan} (f : p ⟶ q) (h : p ≠ q) (k : q ≠ c) : False := by
  rcases leOfHom f with e | e
  · exact h e
  · exact k e

private def arrows {A B C : SSet.{0}} (u : A ⟶ C) (v : B ⟶ C)
    {p q : Cospan} (f : p ⟶ q) : objs A B C p ⟶ objs A B C q := by
  cases p <;> cases q
  all_goals first | exact 𝟙 _ | exact u | exact v | exact (impossible f (by decide) (by decide)).elim

private def mkSpan {A B C : SSet.{0}} (u : A ⟶ C) (v : B ⟶ C) : Cospan ⥤ SSet.{0} where
  obj := objs A B C
  map := arrows u v
  map_id p := by cases p <;> rfl
  map_comp {p q r} f g := by
    cases p <;> cases q <;> cases r
    all_goals first
    | exact (impossible f (by decide) (by decide)).elim
    | exact (impossible g (by decide) (by decide)).elim
    | simp [arrows, objs]

private theorem natcheck {F G : Cospan ⥤ SSet.{0}}
    (h : ∀ p, F.obj p ⟶ G.obj p)
    (ha : F.map ac ≫ h c = h a ≫ G.map ac)
    (hb : F.map bc ≫ h c = h b ≫ G.map bc) :
    ∀ ⦃p q⦄ (f : p ⟶ q), F.map f ≫ h q = h p ≫ G.map f := by
  intro p q f
  cases p <;> cases q
  all_goals first
  | exact (impossible f (by decide) (by decide)).elim
  | simpa only [Subsingleton.elim f ac] using ha
  | simpa only [Subsingleton.elim f bc] using hb
  | rw [Subsingleton.elim f (𝟙 _), F.map_id, G.map_id, Category.id_comp, Category.comp_id]

private def sumS (A B : SSet.{0}) : SSet.{0} where
  obj n := Sum (A.obj n) (B.obj n)
  map f := ↾(Sum.map (A.map f) (B.map f))
  map_id n := by ext x; cases x <;> simp
  map_comp f g := by ext x; cases x <;> simp

private def desc {A B C : SSet.{0}} (u : A ⟶ C) (v : B ⟶ C) : sumS A B ⟶ C where
  app n := ↾(Sum.elim (u.app n) (v.app n))
  naturality n m f := by
    ext x
    cases x <;> simp [sumS, ← NatTrans.naturality_apply]

private theorem liftobj {A X Y : SSet.{0}} (p : X ⟶ Y) (hp : IsTrivialFibration p)
    (g : A ⟶ Y) : ∃ h : A ⟶ X, h ≫ p = g := by
  have hr : (MorphismProperty.monomorphisms SSet.{0}).rlp p := by
    rw [SSet.rlp_monomorphisms]; exact hp
  haveI : HasLiftingProperty (initial.to A) p := hr _ (by infer_instance)
  have sq : CommSq (initial.to X) (initial.to A) p g := ⟨initialIsInitial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

private theorem suff (F : Cospan ⥤ SSet.{0}) (hm : IsDiagramOfCofibrations F)
    (hd : ∀ n x y, (F.map ac).app n x ≠ (F.map bc).app n y) :
    IsProjectivelyCofibrant F := by
  intro X Y p hp g
  obtain ⟨ha, ea⟩ := liftobj (p.app a) (hp a) (g.app a)
  obtain ⟨hb, eb⟩ := liftobj (p.app b) (hp b) (g.app b)
  let i := desc (F.map ac) (F.map bc)
  haveI : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    haveI := hm ac
    haveI := hm bc
    have ia := (mono_iff_injective ((F.map ac).app n)).mp inferInstance
    have ib := (mono_iff_injective ((F.map bc).app n)).mp inferInstance
    intro x y e
    cases x <;> cases y
    · exact congrArg Sum.inl (ia e)
    · exact (hd n _ _ e).elim
    · exact (hd n _ _ e.symm).elim
    · exact congrArg Sum.inr (ib e)
  have hr : (MorphismProperty.monomorphisms SSet.{0}).rlp (p.app c) := by
    rw [SSet.rlp_monomorphisms]; exact hp c
  haveI : HasLiftingProperty i (p.app c) := hr _ (by infer_instance)
  have sq : CommSq (desc (ha ≫ X.map ac) (hb ≫ X.map bc)) i (p.app c) (g.app c) := by
    constructor
    ext n x
    cases x with
    | inl x =>
      change ((ha ≫ X.map ac ≫ p.app c).app n x) = ((F.map ac ≫ g.app c).app n x)
      rw [p.naturality, ← Category.assoc, ea, g.naturality]
    | inr x =>
      change ((hb ≫ X.map bc ≫ p.app c).app n x) = ((F.map bc ≫ g.app c).app n x)
      rw [p.naturality, ← Category.assoc, eb, g.naturality]
  have ea' : F.map ac ≫ sq.lift = ha ≫ X.map ac := by
    ext n x
    exact congrFun (congrArg (fun t => (t.app n : _ → _)) sq.fac_left) (Sum.inl x)
  have eb' : F.map bc ≫ sq.lift = hb ≫ X.map bc := by
    ext n x
    exact congrFun (congrArg (fun t => (t.app n : _ → _)) sq.fac_left) (Sum.inr x)
  let h : ∀ q, F.obj q ⟶ X.obj q := fun
    | a => ha
    | b => hb
    | c => sq.lift
  refine ⟨⟨h, natcheck h ea' eb'⟩, ?_⟩
  apply NatTrans.ext
  funext q
  cases q
  · exact ea
  · exact eb
  · exact sq.fac_right

private abbrev vertex : SimplexCategoryᵒᵖ := Opposite.op (SimplexCategory.mk 0)

private def labels : SSet.{0} where
  obj n := (n ⟶ vertex) → Bool
  map f := ↾(fun x t => x (f ≫ t))
  map_id n := by ext x t; simp
  map_comp f g := by ext x t; simp [Category.assoc]

private def pt : SSet.{0} := (Functor.const _).obj PUnit

private def color (b : Bool) : pt ⟶ labels where
  app n := ↾(fun _ _ => b)
  naturality n m f := rfl

private def forget : labels ⟶ pt where
  app n := ↾(fun _ => PUnit.unit)
  naturality n m f := rfl

private theorem forget_rlp : IsTrivialFibration forget := by
  unfold IsTrivialFibration
  rw [← SSet.rlp_monomorphisms]
  intro A B i hi
  haveI : Mono i := hi
  have inj := (mono_iff_injective (i.app vertex)).mp inferInstance
  constructor
  intro f g sq
  classical
  let e := Function.extend (i.app vertex) (fun x => f.app vertex x (𝟙 vertex)) (fun _ => false)
  have he (x : A.obj vertex) : e (i.app vertex x) = f.app vertex x (𝟙 vertex) := inj.extend_apply _ _ x
  let l : B ⟶ labels :=
    { app n := ↾(fun x t => e (B.map t x))
      naturality n m t := by
        ext x
        funext s
        change e (B.map s (B.map t x)) = e (B.map (t ≫ s) x)
        rw [B.map_comp]; rfl }
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · ext n x
    funext t
    change e (B.map t (i.app n x)) = f.app n x t
    rw [← i.naturality_apply, he]
    have h := f.naturality_apply t x
    exact (congrFun h (𝟙 vertex)).trans (by change f.app n x (t ≫ 𝟙 vertex) = f.app n x t; rw [Category.comp_id])
  · ext n x
    exact @Subsingleton.elim PUnit inferInstance _ _

private theorem nec (F : Cospan ⥤ SSet.{0}) (h : IsProjectivelyCofibrant F) :
    ∀ n x y, (F.map ac).app n x ≠ (F.map bc).app n y := by
  let X := mkSpan (color false) (color true)
  let Y := (Functor.const Cospan).obj pt
  let papp : ∀ q, X.obj q ⟶ Y.obj q := fun
    | a => 𝟙 _
    | b => 𝟙 _
    | c => forget
  let p : X ⟶ Y := ⟨papp, natcheck papp (by ext n x; exact @Subsingleton.elim PUnit inferInstance _ _) (by ext n x; exact @Subsingleton.elim PUnit inferInstance _ _)⟩
  have hp : ∀ q, IsTrivialFibration (p.app q) := by
    intro q
    cases q
    · change IsTrivialFibration (𝟙 pt)
      exact MorphismProperty.rlp_of_isIso _ _
    · change IsTrivialFibration (𝟙 pt)
      exact MorphismProperty.rlp_of_isIso _ _
    · exact forget_rlp
  let ga : ∀ q, F.obj q ⟶ Y.obj q := fun q =>
    { app n := ↾(fun _ => PUnit.unit)
      naturality n m f := rfl }
  let g : F ⟶ Y := ⟨ga, natcheck ga (by ext n x; exact @Subsingleton.elim PUnit inferInstance _ _) (by ext n x; exact @Subsingleton.elim PUnit inferInstance _ _)⟩
  obtain ⟨l, _⟩ := h X Y p hp g
  intro n x y eq
  have ea := congrFun (congrArg (fun t => (t.app n : _ → _)) (l.naturality ac)) x
  have eb := congrFun (congrArg (fun t => (t.app n : _ → _)) (l.naturality bc)) y
  change (l.app c).app n ((F.map ac).app n x) = (fun _ => false) at ea
  change (l.app c).app n ((F.map bc).app n y) = (fun _ => true) at eb
  rw [eq, eb] at ea
  exact Bool.noConfusion (congrFun ea (SimplexCategory.const _ n.unop 0).op)

theorem OMA.solution : type_of% @OMA.S_mo_70612.main := by
  refine ⟨fun p => Or.inr rfl, fun F hm => ⟨nec F, suff F hm⟩, ?_⟩
  let F := (Functor.const Cospan).obj pt
  refine ⟨F, ?_, ?_⟩
  · intro p q f
    change Mono (𝟙 pt)
    infer_instance
  · intro h
    exact nec F h vertex PUnit.unit PUnit.unit rfl
