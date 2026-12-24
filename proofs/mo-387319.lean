import OMAStatements.S_mo_387319
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_387319

theorem ntExt {C : SmallCat} {P Q : Presheaf C} {α β : NatTrans P Q}
    (h : ∀ c x, α.app c x = β.app c x) : α = β := by
  cases α; cases β
  congr
  funext c x
  exact h c x

def yEquiv (C : SmallCat) (c : C.Obj) (P : Presheaf C) : NatTrans (yoneda C c) P ≃ P.obj c where
  toFun α := α.app c (C.id c)
  invFun x := ⟨fun _ f => P.map f x, fun f g => P.map_comp f g x⟩
  left_inv α := by
    apply ntExt
    intro a f
    have h := α.natural f (C.id c)
    have e : (yoneda C c).map f (C.id c) = f := C.comp_id f
    rw [e] at h
    exact h.symm
  right_inv x := P.map_id x

def nerveIso {D C : SmallCat} (F : Functor D C) (P : Presheaf C) :
    PshIso (nervePsh F P) (resPsh F P) where
  hom := ⟨fun d α => α.app (F.mapObj d) (C.id _), by
    intro d₁ d₂ g α
    show α.app (F.mapObj d₁) (C.comp (C.id _) (F.mapHom g)) = P.map (F.mapHom g) (α.app _ (C.id _))
    rw [← α.natural (F.mapHom g) (C.id _)]
    show α.app (F.mapObj d₁) (C.comp (C.id _) (F.mapHom g)) =
      α.app (F.mapObj d₁) (C.comp (F.mapHom g) (C.id _))
    rw [C.id_comp, C.comp_id]⟩
  inv := ⟨fun d x => (yEquiv C _ P).symm x, by
    intro d₁ d₂ g x
    apply ntExt
    intro a f
    exact (P.map_comp f (F.mapHom g) x).symm⟩
  hom_inv := by
    apply ntExt
    intro d α
    exact (yEquiv C _ P).left_inv α
  inv_hom := by
    apply ntExt
    intro d x
    exact P.map_id x

def adjLanRes {D C : SmallCat} (F : Functor D C) :
    PshAdjunction (lanPsh F) (lanPshMap F) (resPsh F) (resPshMap F) where
  homEquiv Q P := {
    toFun := fun φ => NatTrans.comp (lanUnit F Q) (resPshMap F φ)
    invFun := fun ψ => ⟨fun c => Quot.lift (fun r : LanRaw F Q c => P.map r.2.2 (ψ.app r.1 r.2.1)) (by
        intro x y hr
        cases hr with
        | slide g q h =>
          exact (congrArg (P.map h) (ψ.natural g q)).trans (P.map_comp h (F.mapHom g) _).symm), by
        intro a b f x
        induction x using Quot.ind with
        | _ r =>
          rcases r with ⟨d, q, h⟩
          exact P.map_comp f h _⟩
    left_inv := fun φ => by
      apply ntExt
      intro c x
      induction x using Quot.ind with
      | _ r =>
        rcases r with ⟨d, q, h⟩
        exact (φ.natural h (Quot.mk _ ⟨d, q, C.id _⟩)).symm.trans (congrArg (φ.app c)
          (congrArg (fun k => (Quot.mk (LanRel F Q c) ⟨d, q, k⟩ : (lanPsh F Q).obj c)) (C.comp_id h)))
    right_inv := fun ψ => by
      apply ntExt
      intro d q
      exact P.map_id _ }
  natural_left _ _ := rfl
  natural_right _ _ := rfl

def adjLanNerve {D C : SmallCat} (F : Functor D C) :
    PshAdjunction (lanPsh F) (lanPshMap F) (nervePsh F) (nervePshMap F) where
  homEquiv Q P := {
    toFun := fun φ => ⟨fun d q => ⟨fun c h => φ.app c (Quot.mk _ ⟨d, q, h⟩), by
        intro a b f h
        exact φ.natural f (Quot.mk _ ⟨d, q, h⟩)⟩, by
        intro d₁ d₂ g q
        apply ntExt
        intro c h
        show φ.app c (Quot.mk _ ⟨d₁, Q.map g q, h⟩) = φ.app c (Quot.mk _ ⟨d₂, q, C.comp h (F.mapHom g)⟩)
        rw [Quot.sound (LanRel.slide g q h)]⟩
    invFun := fun ψ => ⟨fun c => Quot.lift (fun r : LanRaw F Q c => (ψ.app r.1 r.2.1).app c r.2.2) (by
        intro x y hr
        cases hr with
        | slide g q h =>
          show (ψ.app _ (Q.map g q)).app c h = (ψ.app _ q).app c (C.comp h (F.mapHom g))
          rw [ψ.natural g q]
          rfl), by
        intro a b f x
        induction x using Quot.ind with
        | _ r =>
          rcases r with ⟨d, q, h⟩
          exact (ψ.app d q).natural f h⟩
    left_inv := fun φ => by
      apply ntExt
      intro c x
      induction x using Quot.ind with
      | _ r => rfl
    right_inv := fun ψ => by
      apply ntExt
      intro d q
      apply ntExt
      intro c h
      rfl }
  natural_left _ _ := rfl
  natural_right _ _ := rfl

def adjResRan {D C : SmallCat} (F : Functor D C) :
    PshAdjunction (resPsh F) (resPshMap F) (ranPsh F) (ranPshMap F) where
  homEquiv P Q := {
    toFun := fun φ => ⟨fun c x => ⟨fun d h => φ.app d (P.map h x), by
        intro d₁ d₂ g h
        exact (congrArg (φ.app d₁) (P.map_comp (F.mapHom g) h x)).trans (φ.natural g (P.map h x))⟩, by
        intro a b f x
        apply ntExt
        intro d h
        exact congrArg (φ.app d) (P.map_comp h f x).symm⟩
    invFun := fun ψ => ⟨fun d x => (ψ.app (F.mapObj d) x).app d (C.id _), by
        intro d₁ d₂ g x
        show (ψ.app (F.mapObj d₁) (P.map (F.mapHom g) x)).app d₁ (C.id _) =
          Q.map g ((ψ.app (F.mapObj d₂) x).app d₂ (C.id _))
        rw [ψ.natural (F.mapHom g) x]
        show (ψ.app (F.mapObj d₂) x).app d₁ (C.comp (C.id _) (F.mapHom g)) = _
        rw [← (ψ.app (F.mapObj d₂) x).natural g (C.id _)]
        show _ = (ψ.app (F.mapObj d₂) x).app d₁ (C.comp (F.mapHom g) (C.id _))
        rw [C.id_comp, C.comp_id]⟩
    left_inv := fun φ => by
      apply ntExt
      intro d x
      exact congrArg (φ.app d) (P.map_id (a := F.mapObj d) x)
    right_inv := fun ψ => by
      apply ntExt
      intro c x
      apply ntExt
      intro d h
      show (ψ.app (F.mapObj d) (P.map h x)).app d (C.id _) = (ψ.app c x).app d h
      rw [ψ.natural h x]
      exact congrArg (NatTrans.app (ψ.app c x) d) (C.id_comp (a := F.mapObj d) h) }
  natural_left α φ := by
    apply ntExt
    intro c x
    apply ntExt
    intro d h
    show φ.app d (α.app _ (_)) = φ.app d (_)
    congr 1
    exact α.natural h x
  natural_right _ _ := rfl

def lanYonedaIso {D C : SmallCat} (F : Functor D C) (d : D.Obj) :
    PshIso (lanPsh F (yoneda D d)) (yoneda C (F.mapObj d)) where
  hom := ⟨fun c => Quot.lift (fun r : LanRaw F (yoneda D d) c => C.comp r.2.2 (F.mapHom r.2.1)) (by
      intro x y hr
      cases hr with
      | slide g q h =>
        exact (congrArg (C.comp h) (F.map_comp g q)).trans (C.comp_assoc h _ _).symm), by
      intro a b f x
      induction x using Quot.ind with
      | _ r =>
        rcases r with ⟨d', g, h⟩
        exact C.comp_assoc f h (F.mapHom g)⟩
  inv := ⟨fun c h => Quot.mk _ ⟨d, D.id d, h⟩, fun _ _ => rfl⟩
  hom_inv := by
    apply ntExt
    intro c x
    induction x using Quot.ind with
    | _ r =>
      rcases r with ⟨d', g, h⟩
      have hs := Quot.sound (LanRel.slide (F := F) (Q := yoneda D d) g (D.id d) h)
      have e : (yoneda D d).map g (D.id d) = g := D.comp_id g
      rw [e] at hs
      exact hs.symm
  inv_hom := by
    apply ntExt
    intro c h
    exact (congrArg (C.comp h) (F.map_id d)).trans (C.comp_id (a := c) h)

def coprodIso {D C : SmallCat} (F : Functor D C) (Q₁ Q₂ : Presheaf D) :
    PshIso (lanPsh F (coprodPsh Q₁ Q₂)) (coprodPsh (lanPsh F Q₁) (lanPsh F Q₂)) where
  hom := ⟨fun c => Quot.lift (fun r : LanRaw F (coprodPsh Q₁ Q₂) c =>
      Sum.elim (fun q => Sum.inl (Quot.mk (LanRel F Q₁ c) ⟨r.1, q, r.2.2⟩))
        (fun q => Sum.inr (Quot.mk (LanRel F Q₂ c) ⟨r.1, q, r.2.2⟩)) r.2.1) (by
      intro x y hr
      cases hr with
      | slide g q h =>
        cases q with
        | inl q => exact congrArg Sum.inl (Quot.sound (LanRel.slide g q h))
        | inr q => exact congrArg Sum.inr (Quot.sound (LanRel.slide g q h))), by
      intro a b f x
      induction x using Quot.ind with
      | _ r =>
        rcases r with ⟨d, q, h⟩
        cases q <;> rfl⟩
  inv := ⟨fun c => Sum.elim
      (Quot.lift (fun r : LanRaw F Q₁ c => Quot.mk (LanRel F (coprodPsh Q₁ Q₂) c)
        ⟨r.1, Sum.inl r.2.1, r.2.2⟩) (by
          intro x y hr
          cases hr with
          | slide g q h => exact Quot.sound (LanRel.slide (Q := coprodPsh Q₁ Q₂) g (Sum.inl q) h)))
      (Quot.lift (fun r : LanRaw F Q₂ c => Quot.mk (LanRel F (coprodPsh Q₁ Q₂) c)
        ⟨r.1, Sum.inr r.2.1, r.2.2⟩) (by
          intro x y hr
          cases hr with
          | slide g q h => exact Quot.sound (LanRel.slide (Q := coprodPsh Q₁ Q₂) g (Sum.inr q) h))), by
      intro a b f x
      cases x with
      | inl x =>
        induction x using Quot.ind with
        | _ r => rfl
      | inr x =>
        induction x using Quot.ind with
        | _ r => rfl⟩
  hom_inv := by
    apply ntExt
    intro c x
    induction x using Quot.ind with
    | _ r =>
      rcases r with ⟨d, q, h⟩
      cases q <;> rfl
  inv_hom := by
    apply ntExt
    intro c x
    cases x with
    | inl x =>
      induction x using Quot.ind with
      | _ r => rfl
    | inr x =>
      induction x using Quot.ind with
      | _ r => rfl

section FF
variable {D C : SmallCat} {F : Functor D C} (ff : FullFaithful F)

theorem ffMapPre {a b : D.Obj} (h : C.Hom (F.mapObj a) (F.mapObj b)) :
    F.mapHom ((ff.homEquiv a b).symm h) = h := by
  rw [← ff.toFun_eq]
  exact (ff.homEquiv a b).apply_symm_apply h

theorem ffPreMap {a b : D.Obj} (f : D.Hom a b) :
    (ff.homEquiv a b).symm (F.mapHom f) = f := by
  rw [← ff.toFun_eq]
  exact (ff.homEquiv a b).symm_apply_apply f

theorem ffPreComp {a b c : D.Obj} (h : C.Hom (F.mapObj a) (F.mapObj b))
    (k : C.Hom (F.mapObj b) (F.mapObj c)) :
    (ff.homEquiv a c).symm (C.comp h k) =
      D.comp ((ff.homEquiv a b).symm h) ((ff.homEquiv b c).symm k) := by
  conv_lhs => rw [← ffMapPre ff h, ← ffMapPre ff k, ← F.map_comp]
  exact ffPreMap ff _

theorem unitIso (ff : FullFaithful F) (Q : Presheaf D) : IsPshIso (lanUnit F Q) := by
  refine ⟨⟨fun d => Quot.lift (fun r : LanRaw F Q (F.mapObj d) =>
      Q.map ((ff.homEquiv d r.1).symm r.2.2) r.2.1) ?_, ?_⟩, ?_, ?_⟩
  · intro x y hr
    cases hr with
    | slide g q h =>
      show Q.map ((ff.homEquiv d _).symm h) (Q.map g q) =
        Q.map ((ff.homEquiv d _).symm (C.comp h (F.mapHom g))) q
      rw [ffPreComp ff, ffPreMap ff, Q.map_comp]
  · intro d₁ d₂ g x
    induction x using Quot.ind with
    | _ r =>
      rcases r with ⟨d', q, h⟩
      show Q.map ((ff.homEquiv d₁ d').symm (C.comp (F.mapHom g) h)) q =
        Q.map g (Q.map ((ff.homEquiv d₂ d').symm h) q)
      rw [ffPreComp ff, ffPreMap ff, Q.map_comp]
  · apply ntExt
    intro d q
    show Q.map ((ff.homEquiv d d).symm (C.id _)) q = q
    rw [← F.map_id, ffPreMap ff, Q.map_id]
  · apply ntExt
    intro d x
    induction x using Quot.ind with
    | _ r =>
      rcases r with ⟨d', q, h⟩
      exact (Quot.sound (LanRel.slide (F := F) (Q := Q) (c := F.mapObj d)
        ((ff.homEquiv d d').symm h) q (C.id _))).trans
        (congrArg (fun k => (Quot.mk (LanRel F Q (F.mapObj d)) ⟨d', q, k⟩))
          ((C.id_comp _).trans (ffMapPre ff h)))

end FF

theorem noAdjCollapse : ¬ HasRightAdjoint collapseFunctor := by
  rintro ⟨⟨G, adj⟩⟩
  have h := ((adj.homEquiv (!(G.mapObj ())) ()) ()).down
  cases hb : G.mapObj () <;> rw [hb] at h <;> exact absurd h (by decide)

theorem noAdjIncl : ¬ HasRightAdjoint inclFunctor := by
  rintro ⟨⟨G, adj⟩⟩
  have h := ((adj.homEquiv () false).symm ()).down
  exact Bool.noConfusion (h : true = false)

def inclFF : FullFaithful inclFunctor where
  homEquiv _ _ := ⟨fun _ => ⟨rfl⟩, fun _ => (), fun _ => rfl, fun _ => rfl⟩
  toFun_eq _ := rfl

theorem notIsoCollapse : ¬ IsPshIso (lanUnit collapseFunctor (yoneda Discrete2Cat true)) := by
  rintro ⟨β, _, _⟩
  let r : LanRaw collapseFunctor (yoneda Discrete2Cat true) () := ⟨true, ⟨rfl⟩, ()⟩
  have h := (β.app false (Quot.mk _ r)).down
  exact absurd h (by decide)

theorem sol387319 : type_of% @main :=
  ⟨fun C c P => ⟨yEquiv C c P⟩, fun D C F P => ⟨nerveIso F P⟩,
   fun D C F => ⟨⟨adjLanRes F⟩, ⟨adjLanNerve F⟩, ⟨adjResRan F⟩⟩,
   fun _ _ F d => ⟨lanYonedaIso F d⟩, fun D C F Q₁ Q₂ => ⟨coprodIso F Q₁ Q₂⟩,
   fun D C F ff Q => unitIso ff Q,
   ⟨noAdjCollapse, noAdjIncl, ⟨inclFF⟩⟩, notIsoCollapse⟩

end OMA.S_mo_387319

theorem OMA.solution : type_of% @OMA.S_mo_387319.main := OMA.S_mo_387319.sol387319
