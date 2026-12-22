import OMAStatements.S_mo_514550
import Mathlib.Data.Fintype.BigOperators

open OMA.S_mo_514550

namespace OMA.P_mo_514550

theorem binj {A B : Type} (e : Bijection A B) {a b : A} (h : e.toFun a = e.toFun b) : a = b := by
  rw [← e.left_inv a, ← e.left_inv b, h]

def bsymm {A B : Type} (e : Bijection A B) : Bijection B A :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

def btrans {A B E : Type} (e : Bijection A B) (f : Bijection B E) : Bijection A E :=
  ⟨fun a => f.toFun (e.toFun a), fun c => e.invFun (f.invFun c),
    fun a => by rw [f.left_inv, e.left_inv], fun c => by rw [e.right_inv, f.right_inv]⟩

theorem cone_ext {D C} {F : DiagramFunctor D C} {X Y} {a b : Cone F X Y}
    (h : ∀ d, a.leg d = b.leg d) : a = b := by
  cases a; cases b; congr; exact funext h

theorem cocone_ext {D C} {G : OpDiagramFunctor D C} {X Y} {a b : Cocone G X Y}
    (h : ∀ d, a.leg d = b.leg d) : a = b := by
  cases a; cases b; congr; exact funext h

theorem part1 (D : SmallCat) (C : Cat) (F : DiagramFunctor D C) (G : OpDiagramFunctor D C)
    (L : LimitData F) (K : ColimitData G) :
    Nonempty (StarEquiv F G) ↔ Nonempty (Adjunction K.colimG L.limF) := by
  constructor
  · rintro ⟨s⟩
    refine ⟨⟨fun X Y => btrans (btrans (K.univ X Y) (s.equiv X Y)) (bsymm (L.univ X Y)), ?_, ?_⟩⟩
    · intro X' X Y f h
      apply binj (L.univ X' Y)
      change (L.univ X' Y).toFun ((L.univ X' Y).invFun ((s.equiv X' Y).toFun ((K.univ X' Y).toFun _))) = _
      rw [(L.univ X' Y).right_inv, K.natural_left, s.natural_left, L.natural_left]
      simp only [btrans, bsymm, (L.univ X Y).right_inv]
    · intro X Y Y' h g
      apply binj (L.univ X Y')
      change (L.univ X Y').toFun ((L.univ X Y').invFun ((s.equiv X Y').toFun ((K.univ X Y').toFun _))) = _
      rw [(L.univ X Y').right_inv, K.natural_right, s.natural_right, L.natural_right]
      simp only [btrans, bsymm, (L.univ X Y).right_inv]
  · rintro ⟨a⟩
    refine ⟨⟨fun X Y => btrans (btrans (bsymm (K.univ X Y)) (a.homEquiv X Y)) (L.univ X Y), ?_, ?_⟩⟩
    · intro X' X Y f ψ
      have h : (K.univ X' Y).invFun (ψ.precomp f) =
          C.comp (K.colimG.map f) ((K.univ X Y).invFun ψ) := by
        apply binj (K.univ X' Y)
        rw [(K.univ X' Y).right_inv, K.natural_left, (K.univ X Y).right_inv]
      change (L.univ X' Y).toFun ((a.homEquiv X' Y).toFun ((K.univ X' Y).invFun _)) = _
      rw [h, a.natural_left, L.natural_left]
      rfl
    · intro X Y Y' ψ g
      have h : (K.univ X Y').invFun (ψ.postcomp g) =
          C.comp ((K.univ X Y).invFun ψ) g := by
        apply binj (K.univ X Y')
        rw [(K.univ X Y').right_inv, K.natural_right, (K.univ X Y).right_inv]
      change (L.univ X Y').toFun ((a.homEquiv X Y').toFun ((K.univ X Y').invFun _)) = _
      rw [h, a.natural_right, L.natural_right]
      rfl

def diagramStar {D C} (A : AdjDiagram D C) : StarEquiv A.F A.G where
  equiv X Y :=
    { toFun := fun ψ => ⟨fun d => ((A.adj d).homEquiv X Y).toFun (ψ.leg d),
          fun {d d'} α => by erw [← A.mate α X Y, ψ.comm α] <;> rfl⟩
      invFun := fun θ => ⟨fun d => ((A.adj d).homEquiv X Y).invFun (θ.leg d), fun {d d'} α => by
        apply binj ((A.adj d').homEquiv X Y)
        erw [A.mate, Bijection.right_inv, Bijection.right_inv, θ.comm α] <;> rfl⟩
      left_inv := fun ψ => cocone_ext (fun d => ((A.adj d).homEquiv X Y).left_inv _)
      right_inv := fun θ => cone_ext (fun d => ((A.adj d).homEquiv X Y).right_inv _) }
  natural_left f ψ := cone_ext fun d => (A.adj d).natural_left f (ψ.leg d)
  natural_right ψ g := cone_ext fun d => (A.adj d).natural_right (ψ.leg d) g

def mateMap {D C} (F : DiagramFunctor D C) (G : D.Obj → EndoFunctor C)
    (adj : ∀ d, Adjunction (G d) (F.eval d)) {d e : D.Obj} (α : D.Hom d e) (X : C.Obj) :
    C.Hom ((G e).obj X) ((G d).obj X) :=
  ((adj e).homEquiv X ((G d).obj X)).invFun
    (C.comp (((adj d).homEquiv X ((G d).obj X)).toFun (C.id _)) (F.mapD α _))

theorem mateMap_spec {D C} (F : DiagramFunctor D C) (G : D.Obj → EndoFunctor C)
    (adj : ∀ d, Adjunction (G d) (F.eval d)) {d e : D.Obj} (α : D.Hom d e) (X Y : C.Obj)
    (h : C.Hom ((G d).obj X) Y) :
    ((adj e).homEquiv X Y).toFun (C.comp (mateMap F G adj α X) h) =
      C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y) := by
  rw [(adj e).natural_right]
  change C.comp (((adj e).homEquiv X ((G d).obj X)).toFun (mateMap F G adj α X)) (F.mapC e h) = _
  erw [mateMap, Bijection.right_inv, C.comp_assoc, ← F.interchange, ← C.comp_assoc]
  change C.comp (C.comp (((adj d).homEquiv X ((G d).obj X)).toFun (C.id _)) ((F.eval d).map h)) _ = _
  erw [← (adj d).natural_right, C.id_comp] <;> rfl

def initialLimit {D C} (I : InitialObj D) (F : DiagramFunctor D C) : LimitData F where
  limF := F.eval I.init
  univ X Y :=
    { toFun := fun h => ⟨fun d => C.comp h (F.mapD (I.toObj d) Y), fun {d e} α => by
        erw [C.comp_assoc, ← F.mapD_comp, I.unique e (D.comp (I.toObj d) α)] <;> rfl⟩
      invFun := fun θ => θ.leg I.init
      left_inv := fun h => by
        change C.comp h (F.mapD (I.toObj I.init) Y) = h
        erw [← I.unique I.init (D.id _), F.mapD_id, C.comp_id] <;> rfl
      right_inv := fun θ => cone_ext fun d => θ.comm (I.toObj d) }
  natural_left f h := cone_ext fun d => C.comp_assoc _ _ _
  natural_right h g := cone_ext fun d => by
    change C.comp (C.comp h (F.mapC I.init g)) (F.mapD (I.toObj d) _) = _
    erw [C.comp_assoc, F.interchange, ← C.comp_assoc] <;> rfl

def initialColimit {D C} (I : InitialObj D) (G : OpDiagramFunctor D C) : ColimitData G where
  colimG := G.eval I.init
  univ X Y :=
    { toFun := fun h => ⟨fun d => C.comp (G.mapD (I.toObj d) X) h, fun {d e} α => by
        erw [← C.comp_assoc, ← G.mapD_comp, I.unique e (D.comp (I.toObj d) α)] <;> rfl⟩
      invFun := fun ψ => ψ.leg I.init
      left_inv := fun h => by
        change C.comp (G.mapD (I.toObj I.init) X) h = h
        erw [← I.unique I.init (D.id _), G.mapD_id, C.id_comp] <;> rfl
      right_inv := fun ψ => cocone_ext fun d => ψ.comm (I.toObj d) }
  natural_left f h := cocone_ext fun d => by
    change C.comp (G.mapD (I.toObj d) _) (C.comp (G.mapC I.init f) h) = _
    erw [← C.comp_assoc, G.interchange, C.comp_assoc] <;> rfl
  natural_right h g := cocone_ext fun d => (C.comp_assoc _ _ _).symm

def constantF (D : SmallCat) {C} (E : EndoFunctor C) : DiagramFunctor D C where
  obj := fun _ => E.obj
  mapD := fun {_ _} _ X => C.id (E.obj X)
  mapC := fun _ {_ _} f => E.map f
  mapD_id := fun _ _ => rfl
  mapD_comp := fun {_ _ _} _ _ _ => (C.id_comp _).symm
  mapC_id := fun _ => E.map_id
  mapC_comp := fun _ {_ _ _} f g => E.map_comp f g
  interchange := fun {_ _} _ {_ _} f => (C.comp_id _).trans (C.id_comp _).symm

def constantG (D : SmallCat) {C} (E : EndoFunctor C) : OpDiagramFunctor D C where
  obj := fun _ => E.obj
  mapD := fun {_ _} _ X => C.id (E.obj X)
  mapC := fun _ {_ _} f => E.map f
  mapD_id := fun _ _ => rfl
  mapD_comp := fun {_ _ _} _ _ _ => (C.id_comp _).symm
  mapC_id := fun _ => E.map_id
  mapC_comp := fun _ {_ _ _} f g => E.map_comp f g
  interchange := fun {_ _} _ {_ _} f => (C.id_comp _).trans (C.comp_id _).symm

def expF : EndoFunctor typeCat :=
  ⟨fun X => Bool → X, fun {_ _} f h b => f (h b), fun _ => rfl, fun {_ _ _} _ _ => rfl⟩

def prodG : EndoFunctor typeCat :=
  ⟨fun X => X × Bool, fun {_ _} f p => (f p.1, p.2), fun _ => rfl, fun {_ _ _} _ _ => rfl⟩

def boolAdj : Adjunction prodG expF :=
  ⟨fun _ _ => ⟨fun f x b => f (x,b), fun f p => f p.1 p.2, fun _ => rfl, fun _ => rfl⟩,
    fun {_ _ _} _ _ => rfl, fun {_ _ _} _ _ => rfl⟩

def arrowAdj : AdjDiagram arrowCat typeCat where
  F := constantF arrowCat expF
  G := constantG arrowCat prodG
  adj := fun _ => by
    dsimp [constantG, constantF, DiagramFunctor.eval, OpDiagramFunctor.eval]
    exact boolAdj
  mate := by intro d e α X Y h; rfl

def idE : EndoFunctor typeCat :=
  ⟨fun X => X, fun {_ _} f => f, fun _ => rfl, fun {_ _ _} _ _ => rfl⟩

def arrowF : DiagramFunctor arrowCat typeCat where
  obj := fun (d : Bool) (X : Type) => match d with
    | false => X
    | true => Unit
  mapD := fun {d e} α _ => by
    cases d <;> cases e
    · exact id
    · exact fun _ => ()
    · exact False.elim (by simpa [arrowCat] using α.down)
    · exact id
  mapC := fun d {_ _} f => by cases d; exact f; exact id
  mapD_id := fun d X => by cases d <;> rfl
  mapD_comp := fun {a b c} α β X => by
    rcases α with ⟨ha⟩; rcases β with ⟨hb⟩
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact False.elim (ha.elim (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)) | exact False.elim (hb.elim (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h))
  mapC_id := fun d X => by cases d <;> rfl
  mapC_comp := fun d {_ _ _} f g => by cases d <;> rfl
  interchange := fun {d e} α {_ _} f => by
    rcases α with ⟨ha⟩
    cases d <;> cases e <;>
      first | rfl | exact False.elim (ha.elim (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h))

def arrowInit : InitialObj arrowCat where
  init := false
  toObj d := ⟨Or.inl rfl⟩
  unique := fun _ _ => rfl

def coneZero {D} (P : PointedCat) (F : DiagramFunctor D P.cat) (Y : P.cat.Obj) : Cone F P.zero Y :=
  ⟨fun d => P.fromZero _, fun _ => P.fromZero_unique _ _⟩

def coconeZero {D} (P : PointedCat) (G : OpDiagramFunctor D P.cat) (X : P.cat.Obj) : Cocone G X P.zero :=
  ⟨fun d => P.toZero _, fun _ => P.toZero_unique _ _⟩

def spanCone (P : PointedCat) (X Y : P.cat.Obj) : Cone (pointedSpanF P) X Y where
  leg := fun d => match d with
    | .left | .right => P.toZero X
    | .center => P.cat.comp (P.toZero X) (P.fromZero Y)
  comm := fun {d e} α => by
    change SpanHom _ _ at α
    cases α with
    | id => cases d <;> exact P.cat.comp_id _
    | leftToCenter => rfl
    | rightToCenter => rfl

def spanCocone (P : PointedCat) (X Y : P.cat.Obj) : Cocone (pointedSpanG P) X Y where
  leg := fun d => match d with
    | .left | .right => P.fromZero Y
    | .center => P.cat.comp (P.toZero X) (P.fromZero Y)
  comm := fun {d e} α => by
    change SpanHom _ _ at α
    cases α with
    | id => cases d <;> exact P.cat.id_comp _
    | leftToCenter => rfl
    | rightToCenter => rfl

theorem spanCone_eq (P : PointedCat) {X Y} (θ : Cone (pointedSpanF P) X Y) : θ = spanCone P X Y := by
  apply cone_ext
  intro d
  have h : θ.leg SpanObj.left = P.toZero X := P.toZero_unique _ _
  cases d
  · exact h
  · exact P.toZero_unique _ _
  · rw [← θ.comm SpanHom.leftToCenter, h]; rfl

theorem spanCocone_eq (P : PointedCat) {X Y} (ψ : Cocone (pointedSpanG P) X Y) : ψ = spanCocone P X Y := by
  apply cocone_ext
  intro d
  have h : ψ.leg SpanObj.left = P.fromZero Y := P.fromZero_unique _ _
  cases d
  · exact h
  · exact P.fromZero_unique _ _
  · rw [← ψ.comm SpanHom.leftToCenter, h]; rfl

def spanStar (P : PointedCat) : StarEquiv (pointedSpanF P) (pointedSpanG P) where
  equiv X Y := ⟨fun _ => spanCone P X Y, fun _ => spanCocone P X Y,
    fun ψ => (spanCocone_eq P ψ).symm, fun θ => (spanCone_eq P θ).symm⟩
  natural_left _ _ := (spanCone_eq P _).symm
  natural_right _ _ := (spanCone_eq P _).symm

def diagStar (C : Cat) : StarEquiv (discreteDiagF C) (discreteDiagG C) where
  equiv X Y :=
    ⟨fun ψ => ⟨ψ.leg, fun α => by
        simpa only [discreteDiagF, discreteDiagG, C.comp_id, C.id_comp] using ψ.comm α⟩,
      fun θ => ⟨θ.leg, fun α => by
        simpa only [discreteDiagF, discreteDiagG, C.comp_id, C.id_comp] using θ.comm α⟩,
      fun _ => rfl, fun _ => rfl⟩
  natural_left _ _ := rfl
  natural_right _ _ := rfl

end OMA.P_mo_514550

open OMA.P_mo_514550

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_514550.main := by
  refine ⟨part1, ⟨fun D C A => ⟨diagramStar A⟩, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨fun P => ⟨spanStar P⟩, fun C => ⟨diagStar C⟩, ?_⟩⟩
  · intro D C F G adj
    let m := @mateMap D C F G adj
    have H := @mateMap_spec D C F G adj
    refine ⟨@m, ?_, ?_, ?_, @H, ?_⟩
    · intro d X
      apply binj ((adj d).homEquiv X ((G d).obj X))
      have h := H (D.id d) X ((G d).obj X) (C.id _)
      rw [C.comp_id, F.mapD_id] at h
      erw [C.comp_id] at h
      exact h
    · intro a b c α β X
      apply binj ((adj c).homEquiv X ((G a).obj X))
      have h1 := H (D.comp α β) X ((G a).obj X) (C.id _)
      have h2 := H α X ((G a).obj X) (C.id _)
      rw [C.comp_id, F.mapD_comp] at h1
      erw [← C.comp_assoc] at h1
      rw [C.comp_id] at h2
      erw [h1, H β, h2]
      rfl
    · intro d e α X Y f
      apply binj ((adj e).homEquiv X ((G d).obj Y))
      rw [H, (adj e).natural_left]
      have h := (adj d).natural_left f (C.id ((G d).obj Y))
      rw [C.comp_id] at h
      rw [h]
      erw [C.comp_assoc]
      congr 1
      have h' := H α Y ((G d).obj Y) (C.id _)
      rw [C.comp_id] at h'
      exact h'.symm
    · intro m' hm d e α X
      apply binj ((adj e).homEquiv X ((G d).obj X))
      have h := hm α X ((G d).obj X) (C.id _)
      have h' := H α X ((G d).obj X) (C.id _)
      rw [C.comp_id] at h h'
      exact h.trans h'.symm
  · intro D I C F G
    exact part1 D C F G (initialLimit I F) (initialColimit I G)
  · refine ⟨arrowAdj, ⟨Bool, ?_, ?_⟩, ⟨diagramStar arrowAdj⟩⟩
    · rintro ⟨e⟩
      dsimp [arrowAdj, constantF, expF] at e
      have h := Fintype.card_congr (⟨e.toFun,e.invFun,e.left_inv,e.right_inv⟩ : (Bool → Bool) ≃ Bool)
      simp [Fintype.card_fun] at h
    · rintro ⟨e⟩
      dsimp [arrowAdj, constantF, expF] at e
      have h := Fintype.card_congr (⟨e.toFun,e.invFun,e.left_inv,e.right_inv⟩ : (Bool → Bool) ≃ Unit)
      simp [Fintype.card_fun] at h
  · refine ⟨arrowF, constantG arrowCat idE, ?_, ?_⟩
    · apply (part1 _ _ _ _ (initialLimit arrowInit arrowF) (initialColimit arrowInit (constantG arrowCat idE))).mpr
      have h : Nonempty (Adjunction idE idE) :=
        ⟨⟨fun _ _ => ⟨id, id, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩⟩
      simpa [initialColimit, initialLimit, constantG, arrowF, arrowInit, DiagramFunctor.eval, OpDiagramFunctor.eval, idE, id, typeCat] using h
    · rintro ⟨a⟩
      have q : typeCat.Hom Unit ((arrowF.eval true).obj Empty) := by
        dsimp [typeCat, arrowF, DiagramFunctor.eval]
        exact id
      have h := (a.homEquiv Unit Empty).invFun q
      dsimp [typeCat, constantG, OpDiagramFunctor.eval, idE] at h
      exact (h ()).elim
  · intro P D F G ⟨s⟩
    constructor
    · intro X
      refine ⟨⟨(s.equiv X P.zero).toFun (coconeZero P G X)⟩, ?_⟩
      intro θ₁ θ₂
      apply binj (bsymm (s.equiv X P.zero))
      apply cocone_ext
      intro d
      exact (P.toZero_unique _ _).trans (P.toZero_unique _ _).symm
    · intro Y
      refine ⟨⟨(s.equiv P.zero Y).invFun (coneZero P F Y)⟩, ?_⟩
      intro ψ₁ ψ₂
      apply binj (s.equiv P.zero Y)
      apply cone_ext
      intro d
      exact (P.fromZero_unique _ _).trans (P.fromZero_unique _ _).symm
