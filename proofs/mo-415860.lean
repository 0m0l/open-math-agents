import OMAStatements.S_mo_415860

open OMA.S_mo_415860 CategoryTheory CategoryTheory.Functor

namespace OMA.P_mo_415860

theorem emptyHom {C D : Cat.{0,1}} (h : ∀ x : C, False) (f g : C ⟶ D) : f = g := by
  apply Cat.ext
  refine CategoryTheory.Functor.ext (C := (C : Type 1)) (D := (D : Type 1)) (fun x => (h x).elim) ?_
  intro x y k
  exact (h x).elim

theorem first : ¬ ∃ L : MorphismProperty Cat.{0,1}, L.rlp = MonadicClass := by
  rintro ⟨L, hL⟩
  let E := Cat.of (Codiscrete (ULift.{1} Empty))
  let U := Cat.of (Codiscrete (ULift.{1} Unit))
  let V := Cat.of (Codiscrete (ULift.{1} Bool))
  let r : U ⟶ V := (Codiscrete.functor (fun _ : U => ULift.up false)).toCatHom
  let p : E ⟶ U := (Codiscrete.functor (fun _ : E => ULift.up ())).toCatHom
  let q : V ⥤ U := Codiscrete.functor (fun _ => ULift.up ())
  letI : Reflective r.toFunctor := {
    L := q
    adj := Adjunction.mkOfUnitCounit {
      unit := Codiscrete.natTrans
      counit := Codiscrete.natTrans
      left_triangle := by ext; rfl
      right_triangle := by ext; rfl }
    map_surjective := fun f => ⟨(), by rfl⟩
    map_injective := fun _ => by rfl }
  have hr : L.rlp r := by
    rw [hL]
    exact ⟨inferInstance⟩
  have hp : L.rlp p := by
    intro A B i hi
    constructor
    intro f g sq
    have hA (x : A) : False := (f.toFunctor.obj x).as.down.elim
    let f' : A ⟶ U := (Codiscrete.functor (fun _ : A => ULift.up ())).toCatHom
    let g' : B ⟶ V := (Codiscrete.functor (fun _ : B => ULift.up true)).toCatHom
    have sq' : CommSq f' i r g' := ⟨emptyHom hA _ _⟩
    haveI := hr i hi
    have hB (x : B) : False := by
      have hh := Functor.congr_obj (congrArg Cat.Hom.toFunctor sq'.fac_right) x
      have he := congrArg (fun y : V => y.as.down) hh
      exact Bool.noConfusion he
    let l : B ⟶ E := (Codiscrete.functor (fun x : B => (hB x).elim)).toCatHom
    exact CommSq.HasLift.mk' {
      l := l
      fac_left := emptyHom hA _ _
      fac_right := emptyHom hB _ _ }
  rw [hL] at hp
  obtain ⟨m⟩ := hp
  exact (m.L.obj (Codiscrete.mk (ULift.up ()))).as.down.elim

universe u v u' v'
variable {A : Type u'} {B : Type u} [Category.{v'} A] [Category.{v} B]

theorem action_eq {T : Monad B} {F : A ⥤ B} {a b : Action T F}
    (h : a.α = b.α) : a = b := by
  cases a; cases b; cases h; rfl

theorem coaction_eq {T : Comonad B} {F : A ⥤ B} {a b : Coaction T F}
    (h : a.α = b.α) : a = b := by
  cases a; cases b; cases h; rfl

def fromAction {T S : Monad B} (c : Action S T.forget) : S.toFunctor ⟶ T.toFunctor where
  app X := S.map (T.η.app X) ≫ c.α.app (T.free.obj X)
  naturality X Y f := by
    have h := c.α.naturality (T.free.map f)
    change S.map (T.map f) ≫ c.α.app (T.free.obj Y) =
      c.α.app (T.free.obj X) ≫ T.map f at h
    erw [← Functor.map_comp_assoc, T.η.naturality, Functor.map_comp_assoc, h, ← Category.assoc]
    rfl

theorem fromAction_fac {T S : Monad B} (c : Action S T.forget) (X : T.Algebra) :
    (fromAction c).app X.A ≫ X.a = c.α.app X := by
  let f : T.free.obj X.A ⟶ X := ⟨X.a, X.assoc.symm⟩
  have h := c.α.naturality f
  change S.map X.a ≫ c.α.app X = c.α.app (T.free.obj X.A) ≫ X.a at h
  change (S.map (T.η.app X.A) ≫ c.α.app (T.free.obj X.A)) ≫ X.a = _
  erw [Category.assoc, ← h, ← Functor.map_comp_assoc, X.unit]
  erw [S.toFunctor.map_id]
  exact Category.id_comp (c.α.app X)

theorem right (F : A ⥤ B) (T : Monad B) (a : Action T F)
    [T.toFunctor.IsRightKanExtension a.α] (S : Monad B) :
    Function.Bijective (restrictAction (S := S) a) := by
  constructor
  · intro c d h
    have e : fromAction c = fromAction d := by
      apply T.toFunctor.hom_ext_of_isRightKanExtension a.α
      ext X
      change (fromAction c).app (F.obj X) ≫ a.α.app X = (fromAction d).app (F.obj X) ≫ a.α.app X
      exact (fromAction_fac c ((algebraLift a).obj X)).trans
        ((congrArg (fun z : Action S F => z.α.app X) h).trans
          (fromAction_fac d ((algebraLift a).obj X)).symm)
    apply action_eq
    ext X
    exact (fromAction_fac c X).symm.trans (e ▸ fromAction_fac d X)
  · intro b
    let θ := T.toFunctor.liftOfIsRightKanExtension a.α S.toFunctor b.α
    have hf X : θ.app (F.obj X) ≫ a.α.app X = b.α.app X :=
      T.toFunctor.liftOfIsRightKanExtension_fac_app a.α _ _ X
    have hu X : S.η.app X ≫ θ.app X = T.η.app X := by
      have e : S.η ≫ θ = T.η := by
        apply T.toFunctor.hom_ext_of_isRightKanExtension a.α
        ext Y
        change (S.η.app (F.obj Y) ≫ θ.app (F.obj Y)) ≫ a.α.app Y = T.η.app (F.obj Y) ≫ a.α.app Y
        rw [Category.assoc, hf, b.unit, a.unit]
      exact NatTrans.congr_app e X
    have hm X : S.μ.app X ≫ θ.app X = S.map (θ.app X) ≫ θ.app (T.obj X) ≫ T.μ.app X := by
      have e : S.μ ≫ θ = whiskerRight θ S.toFunctor ≫ whiskerLeft T.toFunctor θ ≫ T.μ := by
        apply T.toFunctor.hom_ext_of_isRightKanExtension a.α
        ext Y
        change (S.μ.app (F.obj Y) ≫ θ.app (F.obj Y)) ≫ a.α.app Y =
          (S.map (θ.app (F.obj Y)) ≫ θ.app (T.obj (F.obj Y)) ≫ T.μ.app (F.obj Y)) ≫ a.α.app Y
        simp only [Category.assoc, hf, b.mult, a.mult, ← θ.naturality_assoc (a.α.app Y), ← Functor.map_comp_assoc]
        erw [← θ.naturality_assoc (a.α.app Y), ← Functor.map_comp_assoc, hf]
      exact NatTrans.congr_app e X
    let c : Action S T.forget := {
      α := {
        app := fun X => θ.app X.A ≫ X.a
        naturality := by
          intro X Y f
          change S.map f.f ≫ θ.app Y.A ≫ Y.a = (θ.app X.A ≫ X.a) ≫ f.f
          rw [θ.naturality_assoc, f.h, Category.assoc] }
      unit := fun X => by
        change S.η.app X.A ≫ θ.app X.A ≫ X.a = _
        rw [← Category.assoc, hu, X.unit]
        rfl
      mult := fun X => by
        change S.μ.app X.A ≫ θ.app X.A ≫ X.a = S.map (θ.app X.A ≫ X.a) ≫ θ.app X.A ≫ X.a
        rw [← Category.assoc, hm]
        simp only [Category.assoc, X.assoc, ← θ.naturality_assoc X.a, ← Functor.map_comp_assoc] }
    refine ⟨c, action_eq ?_⟩
    ext X
    exact hf X

def fromCoaction {T S : Comonad B} (c : Coaction S T.forget) : T.toFunctor ⟶ S.toFunctor where
  app X := c.α.app (T.cofree.obj X) ≫ S.map (T.ε.app X)
  naturality X Y f := by
    have h := c.α.naturality (T.cofree.map f)
    change T.map f ≫ c.α.app (T.cofree.obj Y) =
      c.α.app (T.cofree.obj X) ≫ S.map (T.map f) at h
    erw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, T.ε.naturality, Functor.map_comp, Category.assoc]
    rfl

theorem fromCoaction_fac {T S : Comonad B} (c : Coaction S T.forget) (X : T.Coalgebra) :
    X.a ≫ (fromCoaction c).app X.A = c.α.app X := by
  let f : X ⟶ T.cofree.obj X.A := ⟨X.a, X.coassoc.symm⟩
  have h := c.α.naturality f
  change X.a ≫ c.α.app (T.cofree.obj X.A) = c.α.app X ≫ S.map X.a at h
  change X.a ≫ c.α.app (T.cofree.obj X.A) ≫ S.map (T.ε.app X.A) = _
  erw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, X.counit]
  erw [S.toFunctor.map_id]
  exact Category.comp_id _

theorem left (F : A ⥤ B) (T : Comonad B) (a : Coaction T F)
    [T.toFunctor.IsLeftKanExtension a.α] (S : Comonad B) :
    Function.Bijective (restrictCoaction (S := S) a) := by
  constructor
  · intro c d h
    have e : fromCoaction c = fromCoaction d := by
      apply T.toFunctor.hom_ext_of_isLeftKanExtension a.α
      ext X
      change a.α.app X ≫ (fromCoaction c).app (F.obj X) = a.α.app X ≫ (fromCoaction d).app (F.obj X)
      exact (fromCoaction_fac c ((coalgebraLift a).obj X)).trans
        ((congrArg (fun z : Coaction S F => z.α.app X) h).trans
          (fromCoaction_fac d ((coalgebraLift a).obj X)).symm)
    apply coaction_eq
    ext X
    exact (fromCoaction_fac c X).symm.trans (e ▸ fromCoaction_fac d X)
  · intro b
    let θ := T.toFunctor.descOfIsLeftKanExtension a.α S.toFunctor b.α
    have hf X : a.α.app X ≫ θ.app (F.obj X) = b.α.app X :=
      T.toFunctor.descOfIsLeftKanExtension_fac_app a.α _ _ X
    have hu X : θ.app X ≫ S.ε.app X = T.ε.app X := by
      have e : θ ≫ S.ε = T.ε := by
        apply T.toFunctor.hom_ext_of_isLeftKanExtension a.α
        ext Y
        change a.α.app Y ≫ θ.app (F.obj Y) ≫ S.ε.app (F.obj Y) = a.α.app Y ≫ T.ε.app (F.obj Y)
        rw [← Category.assoc, hf, b.counit, a.counit]
      exact NatTrans.congr_app e X
    have hm X : θ.app X ≫ S.δ.app X = T.δ.app X ≫ θ.app (T.obj X) ≫ S.map (θ.app X) := by
      have e : θ ≫ S.δ = T.δ ≫ whiskerLeft T.toFunctor θ ≫ whiskerRight θ S.toFunctor := by
        apply T.toFunctor.hom_ext_of_isLeftKanExtension a.α
        ext Y
        change a.α.app Y ≫ θ.app (F.obj Y) ≫ S.δ.app (F.obj Y) =
          a.α.app Y ≫ T.δ.app (F.obj Y) ≫ θ.app (T.obj (F.obj Y)) ≫ S.map (θ.app (F.obj Y))
        rw [← Category.assoc, hf, b.comult, ← Category.assoc, ← Category.assoc, a.comult]
        symm
        calc
          ((a.α.app Y ≫ T.map (a.α.app Y)) ≫ θ.app (T.obj (F.obj Y))) ≫ S.map (θ.app (F.obj Y)) =
              a.α.app Y ≫ T.map (a.α.app Y) ≫ θ.app (T.obj (F.obj Y)) ≫ S.map (θ.app (F.obj Y)) :=
            (Category.assoc _ _ _).trans (Category.assoc _ _ _)
          _ = a.α.app Y ≫ θ.app (F.obj Y) ≫ S.map (a.α.app Y) ≫ S.map (θ.app (F.obj Y)) := by
            erw [θ.naturality_assoc (a.α.app Y)]
          _ = b.α.app Y ≫ S.map (b.α.app Y) := by
            erw [← Functor.map_comp, hf, ← Category.assoc, hf]
      exact NatTrans.congr_app e X
    let c : Coaction S T.forget := {
      α := {
        app := fun X => X.a ≫ θ.app X.A
        naturality := by
          intro X Y f
          change f.f ≫ Y.a ≫ θ.app Y.A = (X.a ≫ θ.app X.A) ≫ S.map f.f
          rw [← Category.assoc, ← f.h, Category.assoc, θ.naturality, Category.assoc] }
      counit := fun X => by
        change (X.a ≫ θ.app X.A) ≫ S.ε.app X.A = _
        rw [Category.assoc, hu, X.counit]
        rfl
      comult := fun X => by
        change (X.a ≫ θ.app X.A) ≫ S.δ.app X.A = (X.a ≫ θ.app X.A) ≫ S.map (X.a ≫ θ.app X.A)
        rw [Category.assoc, hm, ← Category.assoc, X.coassoc]
        simp only [Category.assoc, θ.naturality_assoc X.a, ← Functor.map_comp] }
    refine ⟨c, coaction_eq ?_⟩
    ext X
    exact hf X

end OMA.P_mo_415860

theorem OMA.solution : type_of% @OMA.S_mo_415860.main := by
  refine ⟨OMA.P_mo_415860.first, ?_, ?_⟩
  · intro A B _ _ F T a h S
    exact OMA.P_mo_415860.right F T a S
  · intro A B _ _ F T a h S
    exact OMA.P_mo_415860.left F T a S
