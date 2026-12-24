import OMAStatements.S_mo_491828

open OMA.S_mo_491828

namespace OMA.P_mo_491828

lemma sh_ext {A : SymMonCat} {F G : SmallPSh A} {f g : SmallPShHom F G}
    (h : ∀ a x, f.app a x = g.app a x) : f = g := by
  cases f
  cases g
  congr
  funext a x
  exact h a x

lemma lh_ext {A : SymMonCat} {F G : LargePSh A} {f g : LargePShHom F G}
    (h : ∀ a x, f.app a x = g.app a x) : f = g := by
  cases f
  cases g
  congr
  funext a x
  exact h a x

lemma mh_ext {A : SymMonCat} {F G : MetaPSh A} {f g : MetaPShHom F G}
    (h : ∀ a x, f.app a x = g.app a x) : f = g := by
  cases f
  cases g
  congr
  funext a x
  exact h a x

def elem {A : SymMonCat} {F : SmallPSh A} {a : A.Obj} (x : F.obj a) :
    SmallPShHom (smallYoneda A a) F where
  app _ f := F.map f x
  nat f g := F.map_comp g f x

lemma elem_eval {A : SymMonCat} {F : SmallPSh A} {a : A.Obj}
    (f : SmallPShHom (smallYoneda A a) F) :
    elem (f.app a (A.id a)) = f := by
  apply sh_ext
  intro b g
  change F.map g (f.app a (A.id a)) = f.app b g
  rw [← f.nat]
  change f.app b (A.comp (A.id a) g) = f.app b g
  rw [A.id_comp]

lemma elem_comp {A : SymMonCat} {F G : SmallPSh A} {a : A.Obj}
    (f : SmallPShHom F G) (x : F.obj a) :
    SmallPShHom.comp f (elem x) = elem (f.app a x) := by
  apply sh_ext
  intro b g
  exact f.nat g x

lemma elem_map {A : SymMonCat} {F : SmallPSh A} {a b : A.Obj}
    (f : A.Hom a b) (x : F.obj b) :
    SmallPShHom.comp (elem x) (smallYonedaMap f) = elem (F.map f x) := by
  apply sh_ext
  intro c g
  exact F.map_comp f g x

lemma yon_id {A : SymMonCat} (a : A.Obj) :
    smallYonedaMap (A.id a) = SmallPShHom.id (smallYoneda A a) := by
  apply sh_ext
  intro b g
  exact A.id_comp g

def dayInner {A : SymMonCat} (X Y : MetaPSh A) {F G : SmallPSh A}
    {a : A.Obj} (x : X.obj F) (y : Y.obj G) :
    (smallDayConv A F G).obj a →
      (largeDayConv A (precompYoneda A X) (precompYoneda A Y)).obj a :=
  Quot.lift (fun d => Quot.mk _ ⟨d.a₁, d.a₂, X.map (elem d.x₁) x, Y.map (elem d.x₂) y, d.mor⟩)
    (by
      intro _ _ h
      cases h with
      | step u v p q f =>
        have hh := Quot.sound (LargeDayRel.step (X := precompYoneda A X) (Y := precompYoneda A Y)
          u v (X.map (elem p) x) (Y.map (elem q) y) f)
        change Quot.mk (LargeDayRel (X := precompYoneda A X) (Y := precompYoneda A Y)) ⟨_, _, X.map (smallYonedaMap u) (X.map (elem p) x), Y.map (smallYonedaMap v) (Y.map (elem q) y), f⟩ = _ at hh
        rw [← X.map_comp, ← Y.map_comp, elem_map, elem_map] at hh
        exact hh)

def dayInv {A : SymMonCat} (X Y : MetaPSh A) (a : A.Obj) :
    (precompYoneda A (metaDayConv A X Y)).obj a →
      (largeDayConv A (precompYoneda A X) (precompYoneda A Y)).obj a :=
  Quot.lift (fun d => dayInner X Y d.x₁ d.x₂ (d.mor.app a (A.id a)))
    (by
      intro _ _ h
      cases h with
      | step p q x y phi =>
        change dayInner X Y (X.map p x) (Y.map q y) (phi.app a (A.id a)) =
          dayInner X Y x y ((smallDayMap p q).app a (phi.app a (A.id a)))
        generalize phi.app a (A.id a) = z
        induction z using Quot.ind with
        | _ d =>
          change Quot.mk (LargeDayRel (X := precompYoneda A X) (Y := precompYoneda A Y)) ⟨_, _, X.map (elem d.x₁) (X.map p x), Y.map (elem d.x₂) (Y.map q y), d.mor⟩ =
            Quot.mk (LargeDayRel (X := precompYoneda A X) (Y := precompYoneda A Y)) ⟨_, _, X.map (elem (p.app d.a₁ d.x₁)) x, Y.map (elem (q.app d.a₂ d.x₂)) y, d.mor⟩
          rw [← X.map_comp, ← Y.map_comp, elem_comp, elem_comp])

lemma day_left {A : SymMonCat} (X Y : MetaPSh A) (a : A.Obj)
    (z : (largeDayConv A (precompYoneda A X) (precompYoneda A Y)).obj a) :
    dayInv X Y a ((precompDayMap A X Y).app a z) = z := by
  induction z using Quot.ind with
  | _ d =>
    cases d with
    | mk b c x y f =>
      change X.obj (smallYoneda A b) at x
      change Y.obj (smallYoneda A c) at y
      change Quot.mk (LargeDayRel (X := precompYoneda A X) (Y := precompYoneda A Y)) ⟨b, c, X.map (elem (A.id b)) x, Y.map (elem (A.id c)) y, A.comp f (A.id a)⟩ = _
      have h (b : A.Obj) : elem (F := smallYoneda A b) (A.id b) = SmallPShHom.id (smallYoneda A b) := by
        apply sh_ext
        intro c g
        exact A.id_comp g
      rw [h, h, X.map_id, Y.map_id, A.comp_id]

lemma day_right {A : SymMonCat} (X Y : MetaPSh A) (a : A.Obj)
    (z : (precompYoneda A (metaDayConv A X Y)).obj a) :
    (precompDayMap A X Y).app a (dayInv X Y a z) = z := by
  induction z using Quot.ind with
  | _ d =>
    cases d with
    | mk F G x y phi =>
      have hv := elem_eval phi
      generalize he : phi.app a (A.id a) = v at hv
      induction v using Quot.ind with
      | _ w =>
        cases w with
        | mk b c p q f =>
          let k : SmallPShHom (smallYoneda A a) (smallDayConv A (smallYoneda A b) (smallYoneda A c)) :=
            elem (Quot.mk _ ⟨b,c,A.id b,A.id c,f⟩)
          have hm : SmallPShHom.comp (smallDayMap (elem p) (elem q)) k = phi := by
            rw [← hv]
            apply sh_ext
            intro i g
            change Quot.mk (SmallDayRel (F := F) (G := G)) ⟨b,c,F.map (A.id b) p,G.map (A.id c) q,A.comp f g⟩ = Quot.mk (SmallDayRel (F := F) (G := G)) ⟨b,c,p,q,A.comp f g⟩
            rw [F.map_id, G.map_id]
          have hh := Quot.sound (MetaDayRel.step (X := X) (Y := Y) (elem p) (elem q) x y k)
          rw [hm] at hh
          change (precompDayMap A X Y).app a (dayInner X Y x y (phi.app a (A.id a))) = _
          rw [he]
          exact hh

def lanEval {A : SymMonCat} (H : LargePSh A) (a : A.Obj) :
    (lanYoneda A H).obj (smallYoneda A a) → H.obj a :=
  Quot.lift (fun d => H.map (d.mor.app a (A.id a)) d.val)
    (by
      intro _ _ h
      cases h with
      | step f x alpha =>
        change H.map (alpha.app a (A.id a)) (H.map f x) = H.map (A.comp f (alpha.app a (A.id a))) x
        exact (H.map_comp _ _ _).symm)

def lanHom {A : SymMonCat} (H : LargePSh A) (X : MetaPSh A)
    (f : LargePShHom H (precompYoneda A X)) : MetaPShHom (lanYoneda A H) X where
  app F := Quot.lift (fun d => X.map d.mor (f.app d.a d.val)) (by
    intro _ _ h
    cases h with
    | step g x alpha =>
      change X.map alpha (f.app _ (H.map g x)) = X.map (SmallPShHom.comp (smallYonedaMap g) alpha) (f.app _ x)
      exact (congrArg (X.map alpha) (f.nat g x)).trans (X.map_comp _ _ _).symm)
  nat alpha := Quot.ind (fun d => (X.map_comp _ _ _))

def lanRes {A : SymMonCat} (H : LargePSh A) (X : MetaPSh A)
    (f : MetaPShHom (lanYoneda A H) X) : LargePShHom H (precompYoneda A X) where
  app a x := f.app _ ((lanUnit A H).app a x)
  nat g x := by
    rw [(lanUnit A H).nat]
    exact f.nat (smallYonedaMap g) ((lanUnit A H).app _ x)

def ranHom {A : SymMonCat} (X : MetaPSh A) (H : LargePSh A)
    (f : LargePShHom (precompYoneda A X) H) : MetaPShHom X (ranYoneda A H) where
  app F x := {
    app := fun a y => f.app a (X.map (elem y.down) x)
    nat := fun {a b} g y => by
      change ULift.{1,0} (F.obj b) at y
      change f.app _ (X.map (elem (F.map g y.down)) x) = H.map g (f.app _ (X.map (elem y.down) x))
      have hh := f.nat g (X.map (elem y.down) x)
      change f.app a (X.map (smallYonedaMap g) (X.map (elem y.down) x)) = _ at hh
      rw [← hh, ← X.map_comp, elem_map] }
  nat g x := by
    apply lh_ext
    intro a y
    change f.app a (X.map (elem y.down) (X.map g x)) = f.app a (X.map (elem (g.app a y.down)) x)
    rw [← X.map_comp, elem_comp]

def ranRes {A : SymMonCat} (X : MetaPSh A) (H : LargePSh A)
    (f : MetaPShHom X (ranYoneda A H)) : LargePShHom (precompYoneda A X) H where
  app a x := (ranCounit A H).app a (f.app _ x)
  nat {a b} g x := by
    change X.obj (smallYoneda A b) at x
    change (ranCounit A H).app _ (f.app _ (X.map (smallYonedaMap g) x)) = _
    rw [f.nat]
    exact (ranCounit A H).nat g (f.app _ x)

end OMA.P_mo_491828

open OMA.P_mo_491828

theorem OMA.solution : type_of% @OMA.S_mo_491828.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A F a
    refine ⟨?_, ?_⟩
    · intro x y h
      have h' := congrArg ULift.down h
      exact congrArg ULift.up ((elem_eval x.down).symm.trans ((congrArg elem h').trans (elem_eval y.down)))
    · intro x
      refine ⟨ULift.up (elem x.down), ?_⟩
      exact congrArg ULift.up (F.map_id _ _)
  · intro A a
    refine ⟨?_, ?_⟩
    · intro x y h
      change ULift.{1,0} (A.Hom a A.unit) at x y
      have h' := congrArg (fun v => v.down.app a (A.id a)) h
      change A.comp x.down (A.id a) = A.comp y.down (A.id a) at h'
      rw [A.comp_id, A.comp_id] at h'
      exact congrArg ULift.up h'
    · intro x
      refine ⟨ULift.up (x.down.app a (A.id a)), ?_⟩
      apply congrArg ULift.up
      apply sh_ext
      intro b g
      have hh := congrArg (fun h : SmallPShHom (smallYoneda A a) (smallDayUnit A) => h.app b g) (elem_eval x.down)
      exact hh
  · intro A X Y a
    exact ⟨fun _ _ h => by simpa only [day_left] using congrArg (dayInv X Y a) h,
      fun z => ⟨dayInv X Y a z, day_right X Y a z⟩⟩
  · intro A H X
    refine ⟨⟨lanRes H X, lanHom H X, ?_, ?_⟩⟩
    · intro f
      apply mh_ext
      intro F z
      induction z using Quot.ind with
      | _ d =>
        exact (f.nat d.mor (Quot.mk _ ⟨d.a,d.val,SmallPShHom.id _⟩)).symm
    · intro f
      apply lh_ext
      intro a x
      exact X.map_id _ _
  · intro A H a
    constructor
    · intro x y h
      have hh := congrArg (lanEval H a) h
      change H.map (A.id a) x = H.map (A.id a) y at hh
      simpa only [H.map_id] using hh
    · intro z
      induction z using Quot.ind with
      | _ d =>
        refine ⟨H.map (d.mor.app a (A.id a)) d.val, ?_⟩
        have hh := Quot.sound (LanRel.step (H := H) (d.mor.app a (A.id a)) d.val (SmallPShHom.id (smallYoneda A a)))
        have he : smallYonedaMap (d.mor.app a (A.id a)) = d.mor := by
          exact elem_eval d.mor
        change Quot.mk _ _ = _
        exact hh.trans (by rw [he]; rfl)
  · intro A X H
    refine ⟨⟨ranHom X H, ranRes X H, ?_, ?_⟩⟩
    · intro f
      apply lh_ext
      intro a x
      change X.obj (smallYoneda A a) at x
      change f.app a (X.map (elem (A.id a)) x) = f.app a x
      have h : elem (F := smallYoneda A a) (A.id a) = SmallPShHom.id (smallYoneda A a) := by
        apply sh_ext
        intro b g
        exact A.id_comp g
      rw [h, X.map_id]
    · intro f
      apply mh_ext
      intro F x
      apply lh_ext
      intro a y
      have hh := congrArg (fun g : LargePShHom (liftPSh A (smallYoneda A a)) H => g.app a (ULift.up (A.id a))) (f.nat (elem y.down) x)
      change (f.app _ (X.map (elem y.down) x)).app a (ULift.up (A.id a)) =
        (f.app F x).app a (ULift.up (F.map (A.id a) y.down)) at hh
      rw [F.map_id] at hh
      exact hh
  · intro A H a
    constructor
    · intro x y h
      apply lh_ext
      intro b g
      have hx := x.nat g.down (ULift.up (A.id a))
      have hy := y.nat g.down (ULift.up (A.id a))
      change x.app b (ULift.up (A.comp (A.id a) g.down)) = _ at hx
      change y.app b (ULift.up (A.comp (A.id a) g.down)) = _ at hy
      rw [A.id_comp] at hx hy
      exact hx.trans ((congrArg (H.map g.down) h).trans hy.symm)
    · intro x
      refine ⟨{ app := fun b g => H.map g.down x, nat := ?_ }, H.map_id a x⟩
      intro b c f g
      exact H.map_comp _ _ _
