import OMAStatements.S_mo_506096
import Mathlib.Tactic.Basic

open OMA.S_mo_506096

namespace OMA.P_mo_506096

theorem pointedSquare {D : SmallCat} {X Y P : D.Obj} (hx : X = P) (hy : Y = P)
    (a : D.Hom X Y) (f : D.Hom X X) (g : D.Hom Y Y)
    (h : D.comp a f = D.comp g a) :
    D.comp (castHom hx hy a) (castHom hx hx f) =
      D.comp (castHom hy hy g) (castHom hx hy a) := by
  cases hx
  cases hy
  exact h

abbrev boolPoint : PointedCat where
  cat :=
    { Obj := Unit
      Hom := fun _ _ => Bool
      id := fun _ => true
      comp := fun g f => g && f
      id_comp := fun f => by change (true && f) = f; cases f <;> rfl
      comp_id := fun f => by change (f && true) = f; cases f <;> rfl
      comp_assoc := fun h g f => by
        change ((h && g) && f) = (h && (g && f))
        cases h <;> rfl }
  pt := ()

abbrev boolOne (constant : Bool) : PointedFunctor boolPoint boolPoint where
  functor :=
    { obj := fun _ => ()
      map := fun f => constant || f
      map_id := fun _ => by cases constant <;> rfl
      map_comp := fun g f => by cases constant <;> rfl }
  map_pt := rfl

abbrev natCat : SmallCat where
  Obj := Nat
  Hom := fun x y => PLift (x ≤ y)
  id := fun _ => ⟨Nat.le_refl _⟩
  comp := fun g f => ⟨Nat.le_trans f.down g.down⟩
  id_comp := fun _ => Subsingleton.elim _ _
  comp_id := fun _ => Subsingleton.elim _ _
  comp_assoc := fun _ _ _ => Subsingleton.elim _ _

abbrev natMon : StrictMonCat where
  cat := natCat
  unit := 0
  tensor := Nat.add
  tensorHom := fun f g => ⟨Nat.add_le_add f.down g.down⟩
  tensorHom_id := fun _ _ => Subsingleton.elim _ _
  tensorHom_comp := fun _ _ _ _ => Subsingleton.elim _ _
  tensor_unit_left := Nat.zero_add
  tensor_unit_right := Nat.add_zero
  tensor_assoc := Nat.add_assoc

abbrev natFn (k : Nat → Nat) (hk : ∀ x y, x ≤ y → k x ≤ k y) : CatFunctor natCat natCat where
  obj := k
  map := fun {x y} f => ⟨hk x y f.down⟩
  map_id := fun _ => Subsingleton.elim _ _
  map_comp := fun _ _ => Subsingleton.elim _ _

def natNat {F G : CatFunctor natCat natCat} (h : ∀ x, F.obj x ≤ G.obj x) : NatTrans F G :=
  ⟨fun x => ⟨h x⟩, fun _ => Subsingleton.elim _ _⟩

abbrev big := natFn (fun x => 2*x) (fun x y h => by omega)
abbrev small := natFn (fun x => x/2) (fun x y h => by omega)
abbrev same := natFn id (fun _ _ h => h)
def up : NatTrans same big := natNat (fun x => by exact Nat.le_mul_of_pos_left x (by decide : 0 < 2))
abbrev sameMon : StrictMonFunctor natMon natMon := ⟨same, rfl, fun _ _ => rfl⟩
abbrev bigMon : StrictMonFunctor natMon natMon := ⟨big, rfl, fun x y => by
  exact Nat.mul_add 2 x y⟩

theorem cellHEq {D : StrictTwoCat} {X Y : D.Obj} {a b c d : D.Hom1 X Y}
    (h : a = c) (k : b = d) (p : D.Hom2 a b) (q : D.Hom2 c d)
    (e : k ▸ (h ▸ p) = q) : HEq p q := by
  cases h
  cases k
  exact heq_of_eq e

theorem identityWhisker {D : StrictTwoCat} {X Y : D.Obj} {f g : D.Hom1 X Y}
    (p : D.Hom2 f g) :
    HEq (D.hcomp2 (D.id2 (D.id1 Y)) p) p ∧
    HEq (D.hcomp2 p (D.id2 (D.id1 X))) p :=
  ⟨cellHEq _ _ _ _ (D.hcomp2_id1_left p), cellHEq _ _ _ _ (D.hcomp2_id1_right p)⟩

theorem unitCells {D : StrictTwoCat} {X Y P : D.Obj} (hx : X = P) (hy : Y = P)
    (a : D.Hom1 X Y) (ha : castHom1 hx hy a = D.id1 P)
    {f g : D.Hom1 X X} {f' g' : D.Hom1 Y Y}
    (p : D.Hom2 f g) (q : D.Hom2 f' g')
    (hf : D.comp1 a f = D.comp1 f' a) (hg : D.comp1 a g = D.comp1 g' a)
    (h : hg ▸ (hf ▸ D.hcomp2 (D.id2 a) p) = D.hcomp2 q (D.id2 a)) :
    castHom1 hx hx f = castHom1 hy hy f' ∧
    HEq (castEndHom2 hx p) (castEndHom2 hy q) := by
  cases hx
  cases hy
  change a = D.id1 _ at ha
  subst a
  exact ⟨(D.id1_comp1 f).symm.trans (hf.trans (D.comp1_id1 f')),
    (identityWhisker p).1.symm.trans ((cellHEq _ _ _ _ h).trans (identityWhisker q).2)⟩

theorem naturalSquare {D : SmallCat} {A B A' B' : D.Obj}
    (p : D.Hom A B) (q : D.Hom A' B') (ep : HEq p q)
    (eA : A = A') (eB : B = B') :
    D.comp (castHom rfl eB (D.id B)) p = D.comp q (castHom rfl eA (D.id A)) := by
  cases eA
  cases eB
  rw [eq_of_heq ep]
  exact (D.id_comp q).trans (D.comp_id q).symm

theorem natByEq {C D : SmallCat} {F G : CatFunctor C D}
    (h : ∀ X, F.obj X = G.obj X) (hm : ∀ {X Y} (f : C.Hom X Y), HEq (F.map f) (G.map f)) :
    Nonempty (NatTrans F G) :=
  ⟨⟨fun X => castHom rfl (h X) (D.id (F.obj X)),
    fun f => naturalSquare _ _ (hm f) _ _⟩⟩

abbrev boolTwo : PointedTwoCat where
  twoCat :=
    { Obj := Unit
      Hom1 := fun _ _ => Bool
      Hom2 := fun f g => PLift (f = true → g = true)
      id1 := fun _ => true
      comp1 := fun g f => g && f
      id1_comp1 := fun f => by change (true && f) = f; cases f <;> rfl
      comp1_id1 := fun f => by change (f && true) = f; cases f <;> rfl
      comp1_assoc := fun h g f => by
        change ((h && g) && f) = (h && (g && f))
        cases h <;> rfl
      id2 := fun _ => ⟨id⟩
      vcomp2 := fun q p => ⟨q.down ∘ p.down⟩
      id2_vcomp2 := fun _ => Subsingleton.elim _ _
      vcomp2_id2 := fun _ => Subsingleton.elim _ _
      vcomp2_assoc := fun _ _ _ => Subsingleton.elim _ _
      hcomp2 := fun q p => ⟨fun h => Bool.and_eq_true_iff.mpr
        ⟨q.down (Bool.and_eq_true_iff.mp h).1, p.down (Bool.and_eq_true_iff.mp h).2⟩⟩
      hcomp2_id2 := fun _ _ => Subsingleton.elim _ _
      interchange := fun _ _ _ _ => Subsingleton.elim _ _
      hcomp2_id1_left := fun _ => Subsingleton.elim _ _
      hcomp2_id1_right := fun _ => Subsingleton.elim _ _ }
  pt := ()

abbrev boolTwoFn (k : Bool) : PointedTwoFunctor boolTwo boolTwo where
  obj := fun _ => ()
  map1 := fun f => k || f
  map2 := fun {_ _ f g} p => by
    change PLift ((k || f) = true → (k || g) = true)
    cases k
    · exact p
    · exact ⟨id⟩
  map1_id := fun _ => by cases k <;> rfl
  map1_comp := fun g f => by cases k <;> rfl
  map2_id := fun _ => Subsingleton.elim _ _
  map2_vcomp := fun _ _ => Subsingleton.elim _ _
  map_pt := rfl

theorem transExt {C D : SmallCat} {F G : CatFunctor C D} (α β : NatTrans F G)
    (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α
  cases β
  cases funext h
  rfl

theorem counitCancel {C D : SmallCat} {F : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction F R) {X : C.Obj} {Y : D.Obj} (t : D.Hom (F.obj X) Y) :
    D.comp (adj.counit Y) (F.map (C.comp (R.map t) (adj.unit X))) = t := by
  rw [F.map_comp, ← D.comp_assoc, ← adj.counit_nat, D.comp_assoc,
    adj.triangle_left, D.comp_id]

end OMA.P_mo_506096

open OMA.P_mo_506096

theorem OMA.solution : type_of% @OMA.S_mo_506096.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro C D F G α a ai ha hi _
    have sq (f) := pointedSquare F.map_pt G.map_pt _ _ _ (α.natural f)
    have eqn (f : C.cat.Hom C.pt C.pt) :
        D.cat.comp a (endMap F f) = D.cat.comp (endMap G f) a := by
      simpa only [endMap, ha] using sq f
    constructor
    · intro f
      rw [eqn, D.cat.comp_assoc, hi, D.cat.comp_id]
    · intro comm f
      calc
        endMap F f = D.cat.comp (endMap F f) (D.cat.id D.pt) := (D.cat.comp_id _).symm
        _ = D.cat.comp (D.cat.comp a (endMap F f)) ai := by
          rw [comm a (endMap F f), D.cat.comp_assoc, hi]
        _ = endMap G f := by rw [eqn, D.cat.comp_assoc, hi, D.cat.comp_id]
  · refine ⟨boolPoint, boolPoint, boolOne false, boolOne true, ⟨fun _ => false, ?_⟩, ?_, false, ?_⟩
    · intro X Y f
      change (false && f) = (true && false)
      rfl
    · intro u v
      change (u && v) = (v && u)
      cases u <;> cases v <;> rfl
    · change false ≠ true
      decide
  · intro C D F G α f
    have h := pointedSquare F.map_unit G.map_unit _ _ _ (α.trans.natural f)
    rw [α.unit_coh, D.cat.id_comp, D.cat.comp_id] at h
    exact h
  · refine ⟨natMon, natMon, sameMon, bigMon, ⟨up, Subsingleton.elim _ _⟩, 1, ?_⟩
    rintro ⟨inv, _⟩
    have h : PLift (2 ≤ 1) := inv
    exact (by decide : ¬ 2 ≤ 1) h.down
  · intro B E F G α ha
    apply natByEq
    · intro f
      exact (unitCells F.map_pt G.map_pt _ ha _ _ (α.nat1 f) (α.nat1 f)
        (α.nat2 (B.twoCat.id2 f))).1
    · intro f g p
      exact (unitCells F.map_pt G.map_pt _ ha _ _ (α.nat1 f) (α.nat1 g) (α.nat2 p)).2
  · refine ⟨boolTwo, boolTwo, boolTwoFn true, boolTwoFn false,
      ⟨fun _ => false, ?_, fun _ => Subsingleton.elim _ _⟩, ?_⟩
    · intro X Y f
      change (false && true) = (f && false)
      cases f <;> rfl
    · intro α
      have h : PLift (true = true → false = true) := α.app false
      exact Bool.noConfusion (h.down rfl)
  · intro C D F FR adj
    apply transExt
    intro Y
    change C.comp (FR.map (D.comp (adj.counit Y) (D.id _))) (adj.unit _) = C.id _
    rw [D.comp_id, adj.triangle_right]
  · intro C D F G H FR GR HR adjF adjG adjH β α
    apply transExt
    intro Y
    let t := D.comp (adjH.counit Y) (β.app (HR.obj Y))
    let u := C.comp (GR.map t) (adjG.unit (HR.obj Y))
    change C.comp (FR.map (D.comp (adjH.counit Y)
        (D.comp (β.app (HR.obj Y)) (α.app (HR.obj Y))))) (adjF.unit _) =
      C.comp (C.comp (FR.map (D.comp (adjG.counit Y) (α.app (GR.obj Y)))) (adjF.unit _)) u
    rw [C.comp_assoc, adjF.unit_nat u, ← C.comp_assoc, ← FR.map_comp, D.comp_assoc,
      α.natural u]
    rw [← D.comp_assoc (adjG.counit Y) (G.map u) (α.app (HR.obj Y))]
    change _ = C.comp (FR.map (D.comp (D.comp (adjG.counit Y)
      (G.map (C.comp (GR.map t) (adjG.unit (HR.obj Y))))) (α.app _))) (adjF.unit _)
    rw [counitCancel adjG t, D.comp_assoc]
  · refine ⟨natCat, natCat, same, big, same, small, ?_, ?_, up, ?_⟩
    · exact ⟨fun x => ⟨Nat.le_refl x⟩, fun _ => Subsingleton.elim _ _,
        fun x => ⟨Nat.le_refl x⟩, fun _ => Subsingleton.elim _ _,
        fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · refine ⟨fun x => ⟨?_⟩, fun _ => Subsingleton.elim _ _,
        fun y => ⟨?_⟩, fun _ => Subsingleton.elim _ _,
        fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
      · exact (show ∀ n : Nat, n ≤ (2*n)/2 from fun n => by omega) x
      · exact (show ∀ n : Nat, 2*(n/2) ≤ n from fun n => by omega) y
    · intro α
      have h : PLift (1 ≤ 0) := α.app 1
      exact (by decide : ¬ 1 ≤ 0) h.down
