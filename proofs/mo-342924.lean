import OMAStatements.S_mo_342924
import Mathlib

-- Problem: mo-342924
-- Upstream: https://mathoverflow.net/questions/342924
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P342924
open OMA.S_mo_342924

theorem bijExt {α β : Type} {f g : Bij α β} (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  have hi : ∀ b, f.invFun b = g.invFun b := fun b => by
    have h1 := f.left_inv (g.invFun b)
    rw [h, g.right_inv] at h1
    exact h1
  cases f; cases g
  have e1 := funext h
  have e2 := funext hi
  dsimp only at e1 e2
  subst e1; subst e2; rfl

theorem grpdHomExt {X : Type} {G H : Grpd X} {Φ Ψ : GrpdHom G H}
    (h : ∀ x y (f : G.Hom x y), Φ.map f = Ψ.map f) : Φ = Ψ := by
  cases Φ with
  | mk m1 a1 b1 =>
    cases Ψ with
    | mk m2 a2 b2 =>
      have e : @m1 = @m2 := by
        funext x y f
        exact h x y f
      subst e; rfl

theorem locHomExt {X : Type} {G H : LocGrpd X} {Φ Ψ : LocHom G H}
    (h : ∀ x y (f : G.Hom x y), Φ.map f = Ψ.map f) : Φ = Ψ := by
  cases Φ with
  | mk m1 a1 b1 c1 =>
    cases Ψ with
    | mk m2 a2 b2 c2 =>
      have e : @m1 = @m2 := by
        funext x y f
        exact h x y f
      subst e; rfl

section mon
variable {X : Type} {L : LocGrpd X}

def app : ∀ {x y z : X}, LocPath L x y → LocPath L y z → LocPath L x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons a p, q => .cons a (app p q)

def rev : ∀ {x y : X}, LocPath L x y → LocPath L y x
  | _, _, .nil x => .nil x
  | _, _, .cons a p => app (rev p) (.cons (L.inv a) (.nil _))

theorem app_nil {x y : X} (p : LocPath L x y) : app p (.nil y) = p := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (LocPath.cons a) ih

theorem app_assoc {w x y z : X} (p : LocPath L w x) (q : LocPath L x y) (r : LocPath L y z) :
    app (app p q) r = app p (app q r) := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (LocPath.cons a) (ih q)

theorem rel_left {x y z : X} {p p' : LocPath L x y} (h : MonRel L p p') (r : LocPath L y z) :
    MonRel L (app p r) (app p' r) := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact .symm (ih r)
  | trans _ _ i1 i2 => exact .trans (i1 r) (i2 r)
  | cons_congr a _ ih => exact .cons_congr a (ih r)
  | id_step p => exact .id_step _
  | mul_step h p => exact .mul_step h _

theorem rel_right {x y z : X} (p : LocPath L x y) {r r' : LocPath L y z} (h : MonRel L r r') :
    MonRel L (app p r) (app p r') := by
  induction p with
  | nil => exact h
  | cons a p ih => exact .cons_congr a (ih h)

theorem rel_inv_right {x y : X} (p : LocPath L x y) : MonRel L (app p (rev p)) (.nil x) := by
  induction p with
  | nil => exact .refl _
  | cons a p ih =>
    change MonRel L (.cons a (app p (app (rev p) _))) _
    rw [← app_assoc]
    exact .trans (.cons_congr a (rel_left ih _))
      (.trans (.mul_step (L.pmul_inv_right a) _) (.id_step _))

theorem rel_inv_left {x y : X} (p : LocPath L x y) : MonRel L (app (rev p) p) (.nil y) := by
  induction p with
  | nil => exact .refl _
  | cons a p ih =>
    change MonRel L (app (app (rev p) _) _) _
    rw [app_assoc]
    exact .trans (rel_right _ (.trans (.mul_step (L.pmul_inv_left a) _) (.id_step _))) ih

theorem rel_rev {x y : X} {p q : LocPath L x y} (h : MonRel L p q) :
    MonRel L (rev p) (rev q) := by
  have h1 : MonRel L (app (rev p) (app q (rev q))) (rev p) := by
    have := rel_right (rev p) (rel_inv_right q)
    rwa [app_nil] at this
  have h2 : MonRel L (app (rev p) (app q (rev q))) (rev q) := by
    rw [← app_assoc]
    exact rel_left (.trans (rel_right _ (.symm h)) (rel_inv_left p)) (rev q)
  exact .trans (.symm h1) h2

end mon

def Mon {X : Type} (L : LocGrpd X) : Grpd X where
  Hom := MonHom L
  id x := Quot.mk _ (.nil x)
  comp := fun {x y z} f g => Quot.lift (fun p => Quot.lift (fun q => (Quot.mk _ (app p q) : MonHom L x z))
      (fun _ _ h => Quot.sound (rel_right p h)) g)
      (fun p p' h => by
        induction g using Quot.ind with
        | mk q => exact Quot.sound (rel_left h q)) f
  inv := fun {x y} f => Quot.lift (fun p => (Quot.mk _ (rev p) : MonHom L y x))
      (fun _ _ h => Quot.sound (rel_rev h)) f
  id_comp f := by
    induction f using Quot.ind with
    | mk p => rfl
  comp_id f := by
    induction f using Quot.ind with
    | mk p => exact congrArg (Quot.mk _) (app_nil p)
  comp_assoc f g h := by
    induction f using Quot.ind with
    | mk p =>
      induction g using Quot.ind with
      | mk q =>
        induction h using Quot.ind with
        | mk r => exact congrArg (Quot.mk _) (app_assoc p q r)
  inv_comp f := by
    induction f using Quot.ind with
    | mk p => exact Quot.sound (rel_inv_left p)
  comp_inv f := by
    induction f using Quot.ind with
    | mk p => exact Quot.sound (rel_inv_right p)

section ev
variable {X : Type} {L : LocGrpd X} {H : Grpd X} (f : LocHom L (forgetGrpd H))

theorem eval_app {x y z : X} (p : LocPath L x y) (q : LocPath L y z) :
    evalLocPath f (app p q) = H.comp (evalLocPath f p) (evalLocPath f q) := by
  induction p with
  | nil => exact (H.id_comp _).symm
  | cons a p ih =>
    exact (congrArg (H.comp (f.map a)) (ih q)).trans (H.comp_assoc _ _ _).symm

theorem eval_rel {x y : X} {p q : LocPath L x y} (h : MonRel L p q) :
    evalLocPath f p = evalLocPath f q := by
  induction h with
  | refl p => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i1 i2 => exact i1.trans i2
  | cons_congr a _ ih => exact congrArg (H.comp (f.map a)) ih
  | id_step p =>
    exact (congrArg (fun u => H.comp u (evalLocPath f p)) (f.map_id _)).trans (H.id_comp _)
  | mul_step h p =>
    exact (H.comp_assoc _ _ _).symm.trans
      (congrArg (fun u => H.comp u (evalLocPath f p)) (Option.some.inj (f.map_pmul h)))

def fromLoc : GrpdHom (Mon L) H where
  map := fun {_ _} m => Quot.lift (fun p => evalLocPath f p) (fun _ _ h => eval_rel f h) m
  map_id _ := rfl
  map_comp a b := by
    induction a using Quot.ind with
    | mk p =>
      induction b using Quot.ind with
      | mk q => exact eval_app f p q
end ev

def unit {X : Type} (L : LocGrpd X) : LocHom L (forgetGrpd (Mon L)) where
  map a := Quot.mk _ (.cons a (.nil _))
  map_id _ := Quot.sound (.id_step _)
  map_inv _ := rfl
  map_pmul h := congrArg some (Quot.sound (.mul_step h _))

def toLoc {X : Type} {L : LocGrpd X} {H : Grpd X} (Φ : GrpdHom (Mon L) H) :
    LocHom L (forgetGrpd H) := LocHom.comp (unit L) (forgetGrpdMap Φ)

theorem from_to {X : Type} {L : LocGrpd X} {H : Grpd X} (Φ : GrpdHom (Mon L) H) :
    fromLoc (toLoc Φ) = Φ := by
  apply grpdHomExt
  intro x y m
  induction m using Quot.ind with
  | mk p =>
    change evalLocPath (toLoc Φ) p = _
    induction p with
    | nil x => exact (Φ.map_id x).symm
    | cons a p ih =>
      exact (congrArg (H.comp ((toLoc Φ).map a)) ih).trans
        (Φ.map_comp (Quot.mk _ (.cons a (.nil _))) (Quot.mk _ p)).symm

theorem to_from {X : Type} {L : LocGrpd X} {H : Grpd X} (f : LocHom L (forgetGrpd H)) :
    toLoc (fromLoc f) = f :=
  locHomExt fun _ _ a => H.comp_id (f.map a)

/-- Conjugation of a germ by stalk equivalences. -/
def conj {A B C D : Type} (s : Bij A C) (g : Bij A B) (t : Bij B D) : Bij C D :=
  Bij.trans (Bij.symm s) (Bij.trans g t)

theorem conj_reach {X : Type} {L₁ L₂ : LocGerm X} (v : LocGermHom L₁ L₂) {x y : X}
    {g : Bij (L₁.stalk x) (L₁.stalk y)} (h : HolReach L₁ g) :
    HolReach L₂ (conj (v.stalkEquiv x) g (v.stalkEquiv y)) := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | nil x => exact ⟨.nil x, bijExt fun a => ((v.stalkEquiv x).right_inv a).symm⟩
  | @cons x y z a p ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨r, hr⟩ := v.germ_compat a
    refine ⟨app r q, ?_⟩
    rw [eval_app, hq, hr]
    apply bijExt
    intro b
    exact congrArg (fun u => (v.stalkEquiv z).toFun ((evalLocPath L₁.rep p).toFun u))
      ((v.stalkEquiv y).left_inv _)

def Hol {X : Type} (L : LocGerm X) : GermGrpd X where
  grpd := {
    Hom := fun x y => { g : Bij (L.stalk x) (L.stalk y) // HolReach L g }
    id := fun x => ⟨Bij.id _, .nil x, rfl⟩
    comp := fun f g => ⟨Bij.trans f.1 g.1, by
      obtain ⟨_, p, rfl⟩ := f
      obtain ⟨_, q, rfl⟩ := g
      exact ⟨app p q, eval_app L.rep p q⟩⟩
    inv := fun f => ⟨Bij.symm f.1, by
      obtain ⟨_, p, rfl⟩ := f
      exact ⟨rev p, (forgetGrpdMap (fromLoc L.rep)).map_inv (Quot.mk _ p)⟩⟩
    id_comp := fun f => Subtype.ext ((isoGrpd L.stalk).id_comp f.1)
    comp_id := fun f => Subtype.ext ((isoGrpd L.stalk).comp_id f.1)
    comp_assoc := fun f g h => Subtype.ext ((isoGrpd L.stalk).comp_assoc f.1 g.1 h.1)
    inv_comp := fun f => Subtype.ext ((isoGrpd L.stalk).inv_comp f.1)
    comp_inv := fun f => Subtype.ext ((isoGrpd L.stalk).comp_inv f.1) }
  stalk := L.stalk
  act := {
    map := fun f => f.1
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

def HolMap {X : Type} {L₁ L₂ : LocGerm X} (v : LocGermHom L₁ L₂) :
    GermGrpdHom (Hol L₁) (Hol L₂) where
  grpdMap := {
    map := fun g => ⟨conj (v.stalkEquiv _) g.1 (v.stalkEquiv _), conj_reach v g.2⟩
    map_id := fun x => Subtype.ext (bijExt fun a => (v.stalkEquiv x).right_inv a)
    map_comp := fun {x y z} f g => Subtype.ext (bijExt fun a =>
      (congrArg (fun u => (v.stalkEquiv z).toFun (g.1.toFun u))
        ((v.stalkEquiv y).left_inv _)).symm) }
  stalkEquiv := v.stalkEquiv
  intertwine _ := rfl

def locComp {X : Type} {L₁ L₂ L₃ : LocGerm X} (u : LocGermHom L₁ L₂) (v : LocGermHom L₂ L₃) :
    LocGermHom L₁ L₃ where
  stalkEquiv x := Bij.trans (u.stalkEquiv x) (v.stalkEquiv x)
  germ_compat a := conj_reach v (u.germ_compat a)

def toGerm {X : Type} (G : GermGrpd X) (L : LocGerm X) (Φ : GermGrpdHom G (Hol L)) :
    LocGermHom (embedGerm G) L where
  stalkEquiv := Φ.stalkEquiv
  germ_compat := fun {x y} (a : G.grpd.Hom x y) =>
    (Φ.intertwine a) ▸ (Φ.grpdMap.map a).2

def fromGerm {X : Type} (G : GermGrpd X) (L : LocGerm X) (f : LocGermHom (embedGerm G) L) :
    GermGrpdHom G (Hol L) where
  grpdMap := {
    map := fun a => ⟨conj (f.stalkEquiv _) (G.act.map a) (f.stalkEquiv _), f.germ_compat a⟩
    map_id := fun x => Subtype.ext (by
      change conj _ (G.act.map (G.grpd.id x)) _ = Bij.id _
      rw [G.act.map_id]
      exact bijExt fun a => (f.stalkEquiv x).right_inv a)
    map_comp := fun {x y z} a b => Subtype.ext (by
      change conj _ (G.act.map (G.grpd.comp a b)) _ = _
      rw [G.act.map_comp]
      exact bijExt fun c =>
        (congrArg (fun u => (f.stalkEquiv z).toFun ((G.act.map b).toFun u))
          ((f.stalkEquiv y).left_inv _)).symm) }
  stalkEquiv := f.stalkEquiv
  intertwine _ := rfl

theorem germHomExt {X : Type} {G H : GermGrpd X} {Φ Ψ : GermGrpdHom G H}
    (h : Φ.grpdMap = Ψ.grpdMap) (h' : Φ.stalkEquiv = Ψ.stalkEquiv) : Φ = Ψ := by
  cases Φ; cases Ψ
  dsimp only at h h'
  subst h; subst h'; rfl

def holQ {X : Type} (L : LocGerm X) : GrpdHom (Mon L.loc) (Hol L).grpd where
  map := fun {_ _} m => ⟨(fromLoc L.rep).map m, by
    induction m using Quot.ind with
    | mk p => exact ⟨p, rfl⟩⟩
  map_id _ := rfl
  map_comp a b := Subtype.ext ((fromLoc L.rep).map_comp a b)

/-- Parity groupoid: every hom-set is `Bool` with xor. -/
def par : Grpd (Fin 3) where
  Hom _ _ := Bool
  id _ := false
  comp a b := Bool.xor a b
  inv a := a
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  comp_assoc f g h := by cases f <;> cases g <;> cases h <;> rfl
  inv_comp f := by cases f <;> rfl
  comp_inv f := by cases f <;> rfl

def parMap : ∀ {x y : Fin 3}, CycleHom x y → Bool
  | _, _, .id _ => false
  | _, _, .step01 => true
  | _, _, .step10 => true
  | _, _, .step12 => true
  | _, _, .step21 => true
  | _, _, .step20 => true
  | _, _, .step02 => true

theorem parMap_pmul {x y z : Fin 3} (a : CycleHom x y) (b : CycleHom y z) (c : CycleHom x z)
    (h : CycleHom.pmul a b = some c) : Bool.xor (parMap a) (parMap b) = parMap c := by
  cases a <;> cases b <;> simp [CycleHom.pmul] at h <;> subst h <;> rfl

def parHom : LocHom cycleLocGrpd (forgetGrpd par) where
  map a := parMap a
  map_id _ := rfl
  map_inv a := by cases a <;> rfl
  map_pmul h := congrArg some (parMap_pmul _ _ _ h)

def loop : LocPath cycleLocGrpd 0 0 :=
  .cons CycleHom.step01 (.cons CycleHom.step12 (.cons CycleHom.step20 (.nil 0)))

theorem loop_ne : (Quot.mk _ loop : MonHom cycleLocGrpd 0 0) ≠ (Mon cycleLocGrpd).id 0 := by
  intro h
  have h1 : true = false := congrArg (fromLoc parHom).map h
  exact Bool.noConfusion h1

end OMA.P342924

open OMA.S_mo_342924 OMA.P342924 in
theorem OMA.solution : type_of% @OMA.S_mo_342924.main := by
  refine ⟨fun X => ⟨Mon, fun u => fromLoc (LocHom.comp u (unit _)), fun _ _ => toLoc,
      fun _ _ => fromLoc, fun _ _ _ => rfl, fun _ _ => from_to, fun _ _ => to_from, ?_⟩,
    fun X => ⟨Hol, HolMap, locComp, toGerm, fromGerm, fun _ _ _ => rfl, ?_, fun _ _ _ => rfl,
      ?_, ?_⟩,
    ⟨Mon cycleLocGrpd, Hol cycleLocGerm, holQ cycleLocGerm, Quot.mk _ loop,
      fun _ _ => rfl, fun _ _ => rfl, loop_ne, rfl⟩⟩
  · intro L₁ L₂ u H₁ H₂ v Φ
    exact locHomExt fun _ _ _ => rfl
  · intro G L Φ
    exact germHomExt (grpdHomExt fun _ _ a => Subtype.ext (Φ.intertwine a).symm) rfl
  · intro G₁ G₂ u L₁ L₂ v Φ
    rfl
  · intro L
    refine ⟨Mon L.loc, holQ L, fromLoc L.rep, fun _ _ => rfl, ?_, ?_, ?_⟩
    · rintro x y ⟨_, p, rfl⟩
      exact ⟨Quot.mk _ p, rfl⟩
    · intro x y m₁ m₂
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    · intro hf x y m₁ m₂ h
      exact hf m₁ m₂ (congrArg Subtype.val h)
