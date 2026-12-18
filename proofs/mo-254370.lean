import OMAStatements.S_mo_254370

namespace OMA.S_mo_254370

/-! ## Section 1: General Helper Lemmas for Strict 2-Categories and Icons -/

private theorem two_inv_unique {C : Strict2Cat} {x y : C.Obj} {f g : C.Hom x y}
    (α : C.TwoCell f g) (β₁ β₂ : C.TwoCell g f)
    (h1 : C.vcomp β₁ α = C.id2 f) (h2 : C.vcomp α β₂ = C.id2 g) :
    β₁ = β₂ := by
  calc
    β₁ = C.vcomp β₁ (C.id2 g) := (C.vcomp_id2 β₁).symm
    _ = C.vcomp β₁ (C.vcomp α β₂) := by rw [h2]
    _ = C.vcomp (C.vcomp β₁ α) β₂ := (C.vcomp_assoc β₁ α β₂).symm
    _ = C.vcomp (C.id2 f) β₂ := by rw [h1]
    _ = β₂ := C.id2_vcomp β₂

private theorem vcomp_cast2_both {C : Strict2Cat} {x y : C.Obj}
    {a a' b b' c c' : C.Hom x y}
    (hb : b = b') (hc : c = c') (ha : a = a') (hb' : b = b')
    (β : C.TwoCell b c) (α : C.TwoCell a b) :
    C.vcomp (C.cast2 hb hc β) (C.cast2 ha hb' α) = C.cast2 ha hc (C.vcomp β α) := by
  cases ha; cases hb; cases hc; rfl

private theorem vcomp_cast2_rfl_id2 {C : Strict2Cat} {x y : C.Obj}
    {a b c : C.Hom x y} (hab : a = b) (α : C.TwoCell b c) :
    C.vcomp α (C.cast2 rfl hab (C.id2 a)) = C.cast2 hab.symm rfl α := by
  cases hab; exact C.vcomp_id2 α

private theorem vcomp_cast2_id2_l {C : Strict2Cat} {x y : C.Obj}
    {a b c : C.Hom x y} (hbc : b = c) (α : C.TwoCell a b) :
    C.vcomp (C.cast2 rfl hbc (C.id2 b)) α = C.cast2 rfl hbc α := by
  cases hbc; exact C.id2_vcomp α

private theorem cast1_eq_trans {C : Strict2Cat} {x₁ x₂ x₃ y₁ y₂ y₃ : C.Obj}
    (hx1 : x₁ = x₂) (hx2 : x₂ = x₃) (hy1 : y₁ = y₂) (hy2 : y₂ = y₃) (f : C.Hom x₁ y₁) :
    C.cast1 (hx1.trans hx2) (hy1.trans hy2) f = C.cast1 hx2 hy2 (C.cast1 hx1 hy1 f) := by
  cases hx1; cases hx2; cases hy1; cases hy2; rfl

private theorem cast2_obj_vcomp {C : Strict2Cat} {x x' y y' : C.Obj}
    (hx : x = x') (hy : y = y') {f g h : C.Hom x y}
    (β : C.TwoCell g h) (α : C.TwoCell f g) :
    C.cast2_obj hx hy (C.vcomp β α) =
      C.vcomp (C.cast2_obj hx hy β) (C.cast2_obj hx hy α) := by
  cases hx; cases hy; rfl

private theorem cast2_obj_id2 {C : Strict2Cat} {x x' y y' : C.Obj}
    (hx : x = x') (hy : y = y') (f : C.Hom x y) :
    C.cast2_obj hx hy (C.id2 f) = C.id2 (C.cast1 hx hy f) := by
  cases hx; cases hy; rfl

private theorem cast2_obj_hcomp {C : Strict2Cat} {x x' y y' z z' : C.Obj}
    (hx : x = x') (hy : y = y') (hz : z = z')
    {g g' : C.Hom y z} {f f' : C.Hom x y}
    (β : C.TwoCell g g') (α : C.TwoCell f f') :
    C.cast2 (C.cast1_comp1 hx hy hz g f) (C.cast1_comp1 hx hy hz g' f')
      (C.cast2_obj hx hz (C.hcomp β α)) =
      C.hcomp (C.cast2_obj hy hz β) (C.cast2_obj hx hy α) := by
  cases hx; cases hy; cases hz; rfl

private theorem cast2_obj_cast2 {C : Strict2Cat} {x x' y y' : C.Obj}
    (hx : x = x') (hy : y = y') {f f' g g' : C.Hom x y}
    (hf : f = f') (hg : g = g') (α : C.TwoCell f g) :
    C.cast2_obj hx hy (C.cast2 hf hg α) =
      C.cast2 (congrArg (C.cast1 hx hy) hf) (congrArg (C.cast1 hx hy) hg)
        (C.cast2_obj hx hy α) := by
  cases hx; cases hy; cases hf; cases hg; rfl

private theorem Icon.ext {C D : Strict2Cat} {F G : LaxFunctor C D}
    {α β : Icon F G}
    (hnat : ∀ {x y : C.Obj} (u : C.Hom x y),
      D.cast2 (by congr) rfl (α.nat u) = β.nat u) :
    α = β := by
  cases α with | mk aeq anat _ _ _ =>
  cases β with | mk beq bnat _ _ _ =>
  have heq : aeq = beq := rfl
  cases heq
  congr
  funext x y u
  exact hnat u

private def IconIso.refl {C D : Strict2Cat} (F : LaxFunctor C D) : IconIso F F where
  toIcon := {
    obj_eq := rfl
    nat := fun u => D.id2 (F.map1 u)
    naturality := fun α => by
      dsimp only [Strict2Cat.cast1, Strict2Cat.cast2_obj]
      rw [D.vcomp_id2, D.id2_vcomp]
    unit_compat := fun x => by
      dsimp only [Strict2Cat.cast1, Strict2Cat.cast2, Strict2Cat.cast2_obj]
      exact D.id2_vcomp (F.unitor x)
    comp_compat := fun g f => by
      dsimp only [Strict2Cat.cast1, Strict2Cat.cast2, Strict2Cat.cast2_obj]
      rw [D.id2_vcomp, D.hcomp_id2, D.vcomp_id2]
  }
  inv_nat := fun u => D.id2 (F.map1 u)
  inv_comp := fun u => D.id2_vcomp (D.id2 (F.map1 u))
  comp_inv := fun u => D.id2_vcomp (D.id2 (F.map1 u))

private def IconIso.ofEq {C D : Strict2Cat} {F G : LaxFunctor C D} (h : F = G) : IconIso F G := by
  cases h
  exact IconIso.refl F

private theorem fin3_all {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (i : Fin 3) : P i := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

private theorem fin2_all {P : Fin 2 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (i : Fin 2) : P i := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1

/-! ## Section 2: Part 1 — Finite Constructive Counterexample for MO-254370 -/

private inductive CHom where
  | one | x | y | z1 | z2 | top
  deriving DecidableEq

private def CHom.ble : CHom → CHom → Bool
  | .one, _ => true
  | .x, .one => false
  | .x, _ => true
  | .y, .one => false
  | .y, .x => false
  | .y, _ => true
  | .z1, .z1 => true
  | .z1, .top => true
  | .z1, _ => false
  | .z2, .z2 => true
  | .z2, .top => true
  | .z2, _ => false
  | .top, .top => true
  | .top, _ => false

private abbrev CHom.le (a b : CHom) : Prop := CHom.ble a b = true

private def CHom.mul : CHom → CHom → CHom
  | .one, u => u
  | u, .one => u
  | .x, .x => .y
  | .x, u => u
  | u, .x => u
  | .y, u => u
  | u, .y => u
  | .z1, .z1 => .z1
  | .z2, .z2 => .z2
  | _, _ => .top

private theorem CHom.le_refl (a : CHom) : CHom.le a a := by cases a <;> rfl
private theorem CHom.le_trans {a b c : CHom} (h1 : CHom.le a b) (h2 : CHom.le b c) :
    CHom.le a c := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
private theorem CHom.le_antisymm {a b : CHom} (h1 : CHom.le a b) (h2 : CHom.le b a) :
    a = b := by
  cases a <;> cases b <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
private theorem CHom.one_mul (a : CHom) : CHom.mul .one a = a := by cases a <;> rfl
private theorem CHom.mul_one (a : CHom) : CHom.mul a .one = a := by cases a <;> rfl
private theorem CHom.mul_assoc (a b c : CHom) :
    CHom.mul (CHom.mul a b) c = CHom.mul a (CHom.mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem CHom.mul_mono {a a' b b' : CHom} (ha : CHom.le a a') (hb : CHom.le b b') :
    CHom.le (CHom.mul a b) (CHom.mul a' b') := by
  cases a <;> cases a' <;> cases b <;> cases b' <;>
    first | rfl | exact absurd ha (by decide) | exact absurd hb (by decide)

private theorem CHom.squeeze_y {u : CHom}
    (h1 : CHom.le .y u) (h2 : CHom.le u .z1) (h3 : CHom.le u .z2) : u = .y := by
  cases u <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide) | exact absurd h3 (by decide)

private def CCat : Strict2Cat where
  Obj := PUnit
  Hom := fun _ _ => CHom
  id1 := fun _ => .one
  comp1 := CHom.mul
  id1_comp1 := CHom.one_mul
  comp1_id1 := CHom.mul_one
  comp1_assoc := CHom.mul_assoc
  TwoCell := fun u v => PLift (CHom.le u v)
  id2 := fun u => PLift.up (CHom.le_refl u)
  vcomp := fun β α => PLift.up (CHom.le_trans α.down β.down)
  id2_vcomp := fun α => by cases α; rfl
  vcomp_id2 := fun α => by cases α; rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp := fun β α => PLift.up (CHom.mul_mono β.down α.down)
  hcomp_id2 := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  hcomp_id1_left := fun α => by cases α; rfl
  hcomp_id1_right := fun α => by cases α; rfl
  hcomp_assoc := fun _ _ _ => rfl

private inductive EHom where
  | one | a | b
  deriving DecidableEq

private def EHom.ble : EHom → EHom → Bool
  | .one, _ => true
  | .a, .one => false
  | .a, _ => true
  | .b, .b => true
  | .b, _ => false

private abbrev EHom.le (u v : EHom) : Prop := EHom.ble u v = true

private def EHom.mul : EHom → EHom → EHom
  | .one, u => u
  | u, .one => u
  | .a, .a => .a
  | _, _ => .b

private theorem EHom.le_refl (u : EHom) : EHom.le u u := by cases u <;> rfl
private theorem EHom.le_trans {u v w : EHom} (h1 : EHom.le u v) (h2 : EHom.le v w) :
    EHom.le u w := by
  cases u <;> cases v <;> cases w <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
private theorem EHom.le_antisymm {u v : EHom} (h1 : EHom.le u v) (h2 : EHom.le v u) :
    u = v := by
  cases u <;> cases v <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
private theorem EHom.one_mul (u : EHom) : EHom.mul .one u = u := by cases u <;> rfl
private theorem EHom.mul_one (u : EHom) : EHom.mul u .one = u := by cases u <;> rfl
private theorem EHom.mul_assoc (u v w : EHom) :
    EHom.mul (EHom.mul u v) w = EHom.mul u (EHom.mul v w) := by
  cases u <;> cases v <;> cases w <;> rfl
private theorem EHom.mul_mono {u u' v v' : EHom} (hu : EHom.le u u') (hv : EHom.le v v') :
    EHom.le (EHom.mul u v) (EHom.mul u' v') := by
  cases u <;> cases u' <;> cases v <;> cases v' <;>
    first | rfl | exact absurd hu (by decide) | exact absurd hv (by decide)

private def ECat : Strict2Cat where
  Obj := PUnit
  Hom := fun _ _ => EHom
  id1 := fun _ => .one
  comp1 := EHom.mul
  id1_comp1 := EHom.one_mul
  comp1_id1 := EHom.mul_one
  comp1_assoc := EHom.mul_assoc
  TwoCell := fun u v => PLift (EHom.le u v)
  id2 := fun u => PLift.up (EHom.le_refl u)
  vcomp := fun β α => PLift.up (EHom.le_trans α.down β.down)
  id2_vcomp := fun α => by cases α; rfl
  vcomp_id2 := fun α => by cases α; rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp := fun β α => PLift.up (EHom.mul_mono β.down α.down)
  hcomp_id2 := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  hcomp_id1_left := fun α => by cases α; rfl
  hcomp_id1_right := fun α => by cases α; rfl
  hcomp_assoc := fun _ _ _ => rfl

private inductive DHom where
  | one | b
  deriving DecidableEq

private def DHom.ble : DHom → DHom → Bool
  | .one, _ => true
  | .b, .b => true
  | .b, .one => false

private abbrev DHom.le (u v : DHom) : Prop := DHom.ble u v = true

private def DHom.mul : DHom → DHom → DHom
  | .one, u => u
  | u, .one => u
  | .b, .b => .b

private theorem DHom.le_refl (u : DHom) : DHom.le u u := by cases u <;> rfl
private theorem DHom.le_trans {u v w : DHom} (h1 : DHom.le u v) (h2 : DHom.le v w) :
    DHom.le u w := by
  cases u <;> cases v <;> cases w <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
private theorem DHom.le_antisymm {u v : DHom} (h1 : DHom.le u v) (h2 : DHom.le v u) :
    u = v := by
  cases u <;> cases v <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
private theorem DHom.one_mul (u : DHom) : DHom.mul .one u = u := by cases u <;> rfl
private theorem DHom.mul_one (u : DHom) : DHom.mul u .one = u := by cases u <;> rfl
private theorem DHom.mul_assoc (u v w : DHom) :
    DHom.mul (DHom.mul u v) w = DHom.mul u (DHom.mul v w) := by
  cases u <;> cases v <;> cases w <;> rfl
private theorem DHom.mul_mono {u u' v v' : DHom} (hu : DHom.le u u') (hv : DHom.le v v') :
    DHom.le (DHom.mul u v) (DHom.mul u' v') := by
  cases u <;> cases u' <;> cases v <;> cases v' <;>
    first | rfl | exact absurd hu (by decide) | exact absurd hv (by decide)

private def DCat : Strict2Cat where
  Obj := PUnit
  Hom := fun _ _ => DHom
  id1 := fun _ => .one
  comp1 := DHom.mul
  id1_comp1 := DHom.one_mul
  comp1_id1 := DHom.mul_one
  comp1_assoc := DHom.mul_assoc
  TwoCell := fun u v => PLift (DHom.le u v)
  id2 := fun u => PLift.up (DHom.le_refl u)
  vcomp := fun β α => PLift.up (DHom.le_trans α.down β.down)
  id2_vcomp := fun α => by cases α; rfl
  vcomp_id2 := fun α => by cases α; rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp := fun β α => PLift.up (DHom.mul_mono β.down α.down)
  hcomp_id2 := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  hcomp_id1_left := fun α => by cases α; rfl
  hcomp_id1_right := fun α => by cases α; rfl
  hcomp_assoc := fun _ _ _ => rfl

private def FMap : CHom → EHom
  | .one => .one
  | .x => .one
  | .y => .a
  | .z1 => .b
  | .z2 => .b
  | .top => .b

private theorem FMap_mono {u v : CHom} (h : CHom.le u v) : EHom.le (FMap u) (FMap v) := by
  cases u <;> cases v <;> first | rfl | exact absurd h (by decide)

private theorem FMap_lax (u v : CHom) :
    EHom.le (EHom.mul (FMap u) (FMap v)) (FMap (CHom.mul u v)) := by
  cases u <;> cases v <;> rfl

private def FLax : LaxFunctor CCat ECat where
  obj := fun _ => PUnit.unit
  map1 := fun u => FMap u
  map2 := fun α => PLift.up (FMap_mono α.down)
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  unitor := fun _ => PLift.up rfl
  compositor := fun g f => PLift.up (FMap_lax g f)
  compositor_natural := fun _ _ => rfl
  left_unit := fun _ => rfl
  right_unit := fun _ => rfl
  assoc := fun _ _ _ => rfl

private theorem FLax_not_pseudo : ¬ IsPseudoFunctor FLax := by
  intro h
  rcases h.2 (x := PUnit.unit) (y := PUnit.unit) (z := PUnit.unit) CHom.x CHom.x with ⟨β, _, _⟩
  have hle : EHom.le EHom.a EHom.one := β.down
  cases hle

private def GMap : DHom → EHom
  | .one => .one
  | .b => .b

private theorem GMap_mono {u v : DHom} (h : DHom.le u v) : EHom.le (GMap u) (GMap v) := by
  cases u <;> cases v <;> first | rfl | exact absurd h (by decide)

private theorem GMap_mul_le (u v : DHom) :
    EHom.le (EHom.mul (GMap u) (GMap v)) (GMap (DHom.mul u v)) := by
  cases u <;> cases v <;> rfl

private theorem GMap_mul_le_rev (u v : DHom) :
    EHom.le (GMap (DHom.mul u v)) (EHom.mul (GMap u) (GMap v)) := by
  cases u <;> cases v <;> rfl

private def GLax : LaxFunctor DCat ECat where
  obj := fun _ => PUnit.unit
  map1 := fun u => GMap u
  map2 := fun α => PLift.up (GMap_mono α.down)
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  unitor := fun _ => PLift.up rfl
  compositor := fun g f => PLift.up (GMap_mul_le g f)
  compositor_natural := fun _ _ => rfl
  left_unit := fun _ => rfl
  right_unit := fun _ => rfl
  assoc := fun _ _ _ => rfl

private theorem GLax_is_pseudo : IsPseudoFunctor GLax := by
  refine ⟨fun _ => ⟨PLift.up rfl, rfl, rfl⟩, fun g f => ?_⟩
  exact ⟨PLift.up (GMap_mul_le_rev g f), rfl, rfl⟩

/-! ### Locally discrete probe 2-categories `Cat2` and `Cat3` -/

private def Cat2 : Strict2Cat where
  Obj := Fin 2
  Hom := fun i j => PLift (i.val ≤ j.val)
  id1 := fun i => PLift.up (Nat.le_refl i.val)
  comp1 := fun g f => PLift.up (Nat.le_trans f.down g.down)
  id1_comp1 := fun f => by cases f; rfl
  comp1_id1 := fun f => by cases f; rfl
  comp1_assoc := fun _ _ _ => rfl
  TwoCell := fun u v => PLift (u = v)
  id2 := fun _ => PLift.up rfl
  vcomp := fun β α => PLift.up (α.down.trans β.down)
  id2_vcomp := fun α => by cases α; rfl
  vcomp_id2 := fun α => by cases α; rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp := fun _ _ => PLift.up rfl
  hcomp_id2 := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  hcomp_id1_left := fun α => by cases α; rfl
  hcomp_id1_right := fun α => by cases α; rfl
  hcomp_assoc := fun _ _ _ => rfl

private def Cat3 : Strict2Cat where
  Obj := Fin 3
  Hom := fun i j => PLift (i.val ≤ j.val)
  id1 := fun i => PLift.up (Nat.le_refl i.val)
  comp1 := fun g f => PLift.up (Nat.le_trans f.down g.down)
  id1_comp1 := fun f => by cases f; rfl
  comp1_id1 := fun f => by cases f; rfl
  comp1_assoc := fun _ _ _ => rfl
  TwoCell := fun u v => PLift (u = v)
  id2 := fun _ => PLift.up rfl
  vcomp := fun β α => PLift.up (α.down.trans β.down)
  id2_vcomp := fun α => by cases α; rfl
  vcomp_id2 := fun α => by cases α; rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp := fun _ _ => PLift.up rfl
  hcomp_id2 := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  hcomp_id1_left := fun α => by cases α; rfl
  hcomp_id1_right := fun α => by cases α; rfl
  hcomp_assoc := fun _ _ _ => rfl

private def incF : LaxFunctor Cat2 Cat3 where
  obj := fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  map1 := fun f => PLift.up f.down
  map2 := fun _ => PLift.up rfl
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  unitor := fun _ => PLift.up rfl
  compositor := fun _ _ => PLift.up rfl
  compositor_natural := fun _ _ => rfl
  left_unit := fun _ => rfl
  right_unit := fun _ => rfl
  assoc := fun _ _ _ => rfl

private def incG : LaxFunctor Cat2 Cat3 where
  obj := fun i => ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩
  map1 := fun f => PLift.up (Nat.add_le_add_right f.down 1)
  map2 := fun _ => PLift.up rfl
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  unitor := fun _ => PLift.up rfl
  compositor := fun _ _ => PLift.up rfl
  compositor_natural := fun _ _ => rfl
  left_unit := fun _ => rfl
  right_unit := fun _ => rfl
  assoc := fun _ _ _ => rfl

private def H1Map (i j : Fin 3) : CHom :=
  if i.val = j.val then .one
  else if i.val = 0 ∧ j.val = 2 then .z1
  else .x

private def H2Map (i j : Fin 3) : CHom :=
  if i.val = j.val then .one
  else if i.val = 0 ∧ j.val = 2 then .z2
  else .x

private def K3Map (i j : Fin 3) : DHom :=
  if i.val = 0 ∧ j.val = 2 then .b else .one

private theorem H1Map_lax (i j k : Fin 3) :
    i.val ≤ j.val → j.val ≤ k.val →
    CHom.le (CHom.mul (H1Map j k) (H1Map i j)) (H1Map i k) := by
  revert i j k; decide

private theorem H2Map_lax (i j k : Fin 3) :
    i.val ≤ j.val → j.val ≤ k.val →
    CHom.le (CHom.mul (H2Map j k) (H2Map i j)) (H2Map i k) := by
  revert i j k; decide

private theorem K3Map_lax (i j k : Fin 3) :
    i.val ≤ j.val → j.val ≤ k.val →
    DHom.le (DHom.mul (K3Map j k) (K3Map i j)) (K3Map i k) := by
  revert i j k; decide

private def H1 : LaxFunctor Cat3 CCat where
  obj := fun _ => PUnit.unit
  map1 := fun {i j} _ => H1Map i j
  map2 := fun {i j} {_ _} _ => PLift.up (CHom.le_refl (H1Map i j))
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  unitor := fun (i : Fin 3) => PLift.up (by change CHom.le .one (H1Map i i); revert i; decide)
  compositor := fun {i j k} g f => PLift.up (H1Map_lax i j k f.down g.down)
  compositor_natural := fun _ _ => rfl
  left_unit := fun _ => rfl
  right_unit := fun _ => rfl
  assoc := fun _ _ _ => rfl

private def H2 : LaxFunctor Cat3 CCat where
  obj := fun _ => PUnit.unit
  map1 := fun {i j} _ => H2Map i j
  map2 := fun {i j} {_ _} _ => PLift.up (CHom.le_refl (H2Map i j))
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  unitor := fun (i : Fin 3) => PLift.up (by change CHom.le .one (H2Map i i); revert i; decide)
  compositor := fun {i j k} g f => PLift.up (H2Map_lax i j k f.down g.down)
  compositor_natural := fun _ _ => rfl
  left_unit := fun _ => rfl
  right_unit := fun _ => rfl
  assoc := fun _ _ _ => rfl

private def K3 : LaxFunctor Cat3 DCat where
  obj := fun _ => PUnit.unit
  map1 := fun {i j} _ => K3Map i j
  map2 := fun {i j} {_ _} _ => PLift.up (DHom.le_refl (K3Map i j))
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  unitor := fun (i : Fin 3) => PLift.up (by change DHom.le .one (K3Map i i); revert i; decide)
  compositor := fun {i j k} g f => PLift.up (K3Map_lax i j k f.down g.down)
  compositor_natural := fun _ _ => rfl
  left_unit := fun _ => rfl
  right_unit := fun _ => rfl
  assoc := fun _ _ _ => rfl

private theorem lax_ECat_ext {X : Strict2Cat} {U V : LaxFunctor X ECat}
    (hmap : ∀ {x y : X.Obj} (u : X.Hom x y), U.map1 u = V.map1 u) : U = V := by
  cases U with | mk uobj umap1 umap2 _ _ uunitor ucomp _ _ _ _ =>
  cases V with | mk vobj vmap1 vmap2 _ _ vunitor vcomp _ _ _ _ =>
  have ho : uobj = vobj := funext (fun _ => rfl)
  subst ho
  have hm : @umap1 = @vmap1 := by
    funext x y u
    exact hmap u
  subst hm
  congr
  · funext x y f g α; cases umap2 α; cases vmap2 α; rfl
  · funext x; cases uunitor x; cases vunitor x; rfl
  · funext x y z g f; cases ucomp g f; cases vcomp g f; rfl

private theorem lax_CCat_ext {X : Strict2Cat} {U V : LaxFunctor X CCat}
    (hmap : ∀ {x y : X.Obj} (u : X.Hom x y), U.map1 u = V.map1 u) : U = V := by
  cases U with | mk uobj umap1 umap2 _ _ uunitor ucomp _ _ _ _ =>
  cases V with | mk vobj vmap1 vmap2 _ _ vunitor vcomp _ _ _ _ =>
  have ho : uobj = vobj := funext (fun _ => rfl)
  subst ho
  have hm : @umap1 = @vmap1 := by
    funext x y u
    exact hmap u
  subst hm
  congr
  · funext x y f g α; cases umap2 α; cases vmap2 α; rfl
  · funext x; cases uunitor x; cases vunitor x; rfl
  · funext x y z g f; cases ucomp g f; cases vcomp g f; rfl

private theorem lax_DCat_ext {X : Strict2Cat} {U V : LaxFunctor X DCat}
    (hmap : ∀ {x y : X.Obj} (u : X.Hom x y), U.map1 u = V.map1 u) : U = V := by
  cases U with | mk uobj umap1 umap2 _ _ uunitor ucomp _ _ _ _ =>
  cases V with | mk vobj vmap1 vmap2 _ _ vunitor vcomp _ _ _ _ =>
  have ho : uobj = vobj := funext (fun _ => rfl)
  subst ho
  have hm : @umap1 = @vmap1 := by
    funext x y u
    exact hmap u
  subst hm
  congr
  · funext x y f g α; cases umap2 α; cases vmap2 α; rfl
  · funext x; cases uunitor x; cases vunitor x; rfl
  · funext x y z g f; cases ucomp g f; cases vcomp g f; rfl

private theorem FH1_eq_GK3 : FLax.comp H1 = GLax.comp K3 := by
  apply lax_ECat_ext
  intro i j _
  have h : ∀ a b : Fin 3, FMap (H1Map a b) = GMap (K3Map a b) := by decide
  exact h i j

private theorem FH2_eq_GK3 : FLax.comp H2 = GLax.comp K3 := by
  apply lax_ECat_ext
  intro i j _
  have h : ∀ a b : Fin 3, FMap (H2Map a b) = GMap (K3Map a b) := by decide
  exact h i j

private theorem ECat_iconIso_eq {X : Strict2Cat} {U V : LaxFunctor X ECat}
    (e : IconIso U V) {x y : X.Obj} (u : X.Hom x y) : U.map1 u = V.map1 u := by
  have h1 : EHom.le (U.map1 u) (V.map1 u) := (e.toIcon.nat u).down
  have h2 : EHom.le (V.map1 u) (U.map1 u) := (e.inv_nat u).down
  exact EHom.le_antisymm h1 h2

private theorem CCat_iconIso_eq {X : Strict2Cat} {U V : LaxFunctor X CCat}
    (e : IconIso U V) {x y : X.Obj} (u : X.Hom x y) : U.map1 u = V.map1 u := by
  have h1 : CHom.le (U.map1 u) (V.map1 u) := (e.toIcon.nat u).down
  have h2 : CHom.le (V.map1 u) (U.map1 u) := (e.inv_nat u).down
  exact CHom.le_antisymm h1 h2

private theorem DCat_iconIso_eq {X : Strict2Cat} {U V : LaxFunctor X DCat}
    (e : IconIso U V) {x y : X.Obj} (u : X.Hom x y) : U.map1 u = V.map1 u := by
  have h1 : DHom.le (U.map1 u) (V.map1 u) := (e.toIcon.nat u).down
  have h2 : DHom.le (V.map1 u) (U.map1 u) := (e.inv_nat u).down
  exact DHom.le_antisymm h1 h2

private theorem ECat_icon_subsingleton {X : Strict2Cat} {U V : LaxFunctor X ECat}
    (α β : Icon U V) : α = β := by
  apply Icon.ext
  intro x y u
  cases α.nat u; cases β.nat u; rfl

private theorem map1_cast1_CCat {P : Strict2Cat} (p : LaxFunctor P CCat)
    {x x' y y' : P.Obj} (hx : x = x') (hy : y = y') (u : P.Hom x y) :
    p.map1 (P.cast1 hx hy u) = p.map1 u := by
  cases hx; cases hy; rfl

private theorem H1Map_eq_H2Map_incF (i j : Fin 2) :
    H1Map (incF.obj i) (incF.obj j) = H2Map (incF.obj i) (incF.obj j) := by
  revert i j; decide

private theorem H1Map_eq_H2Map_incG (i j : Fin 2) :
    H1Map (incG.obj i) (incG.obj j) = H2Map (incG.obj i) (incG.obj j) := by
  revert i j; decide

private theorem no_bipullback_counterexample
    (cone : BipullbackCone FLax GLax) (hbi : IsBipullback cone) : False := by
  have hcomm : ∀ {x y : cone.apex.Obj} (u : cone.apex.Hom x y),
      FMap (cone.proj1.map1 u) = GMap (cone.proj2.map1 u) := fun u =>
    ECat_iconIso_eq cone.comm u
  rcases hbi.1 Cat3 H1 K3 (IconIso.ofEq FH1_eq_GK3) with ⟨L1, α1, β1, _⟩
  rcases hbi.1 Cat3 H2 K3 (IconIso.ofEq FH2_eq_GK3) with ⟨L2, α2, β2, _⟩
  have hp1 : ∀ {i j : Fin 3} (u : Cat3.Hom i j), cone.proj1.map1 (L1.map1 u) = H1Map i j :=
    fun u => CCat_iconIso_eq α1 u
  have hp2 : ∀ {i j : Fin 3} (u : Cat3.Hom i j), cone.proj1.map1 (L2.map1 u) = H2Map i j :=
    fun u => CCat_iconIso_eq α2 u
  have hq1 : ∀ {i j : Fin 3} (u : Cat3.Hom i j), cone.proj2.map1 (L1.map1 u) = K3Map i j :=
    fun u => DCat_iconIso_eq β1 u
  have hq2 : ∀ {i j : Fin 3} (u : Cat3.Hom i j), cone.proj2.map1 (L2.map1 u) = K3Map i j :=
    fun u => DCat_iconIso_eq β2 u
  have hp_incF : cone.proj1.comp (L1.comp incF) = cone.proj1.comp (L2.comp incF) := by
    apply lax_CCat_ext
    intro i j u
    exact (hp1 (incF.map1 u)).trans ((H1Map_eq_H2Map_incF i j).trans (hp2 (incF.map1 u)).symm)
  have hq_incF : cone.proj2.comp (L1.comp incF) = cone.proj2.comp (L2.comp incF) := by
    apply lax_DCat_ext
    intro i j u
    exact (hq1 (incF.map1 u)).trans (hq2 (incF.map1 u)).symm
  have hp_incG : cone.proj1.comp (L1.comp incG) = cone.proj1.comp (L2.comp incG) := by
    apply lax_CCat_ext
    intro i j u
    exact (hp1 (incG.map1 u)).trans ((H1Map_eq_H2Map_incG i j).trans (hp2 (incG.map1 u)).symm)
  have hq_incG : cone.proj2.comp (L1.comp incG) = cone.proj2.comp (L2.comp incG) := by
    apply lax_DCat_ext
    intro i j u
    exact (hq1 (incG.map1 u)).trans (hq2 (incG.map1 u)).symm
  rcases hbi.2 Cat2 (L1.comp incF) (L2.comp incF)
      (IconIso.ofEq hp_incF) (IconIso.ofEq hq_incF)
      (ECat_icon_subsingleton _ _) with ⟨θ, _, _⟩
  rcases hbi.2 Cat2 (L1.comp incG) (L2.comp incG)
      (IconIso.ofEq hp_incG) (IconIso.ofEq hq_incG)
      (ECat_icon_subsingleton _ _) with ⟨σ, _, _⟩
  let u01 : Cat2.Hom ⟨0, by decide⟩ ⟨1, by decide⟩ := PLift.up (by decide)
  let f01 : Cat3.Hom ⟨0, by decide⟩ ⟨1, by decide⟩ := PLift.up (by decide)
  let g12 : Cat3.Hom ⟨1, by decide⟩ ⟨2, by decide⟩ := PLift.up (by decide)
  let h02 : Cat3.Hom ⟨0, by decide⟩ ⟨2, by decide⟩ := PLift.up (by decide)
  let m : cone.apex.Hom (L1.obj ⟨0, by decide⟩) (L1.obj ⟨2, by decide⟩) :=
    cone.apex.comp1 (L1.map1 g12) (L1.map1 f01)
  have h_lower : CHom.le .y (cone.proj1.map1 m) := by
    have hcomp := (cone.proj1.compositor (L1.map1 g12) (L1.map1 f01)).down
    change CHom.le (CHom.mul (cone.proj1.map1 (L1.map1 g12)) (cone.proj1.map1 (L1.map1 f01)))
      (cone.proj1.map1 m) at hcomp
    rw [hp1 g12, hp1 f01] at hcomp
    exact hcomp
  have h_upper1 : CHom.le (cone.proj1.map1 m) .z1 := by
    have hc1 := (cone.proj1.map2 (L1.compositor g12 f01)).down
    change CHom.le (cone.proj1.map1 m) (cone.proj1.map1 (L1.map1 h02)) at hc1
    rw [hp1 h02] at hc1
    exact hc1
  have h_upper2 : CHom.le (cone.proj1.map1 m) .z2 := by
    have h0 : L1.obj ⟨0, by decide⟩ = L2.obj ⟨0, by decide⟩ :=
      congrFun θ.toIcon.obj_eq ⟨0, by decide⟩
    have h1 : L1.obj ⟨1, by decide⟩ = L2.obj ⟨1, by decide⟩ :=
      congrFun θ.toIcon.obj_eq ⟨1, by decide⟩
    have h2 : L1.obj ⟨2, by decide⟩ = L2.obj ⟨2, by decide⟩ :=
      congrFun σ.toIcon.obj_eq ⟨1, by decide⟩
    have hθf : cone.apex.TwoCell
        (cone.apex.cast1 h0 h1 (L1.map1 f01)) (L2.map1 f01) := θ.toIcon.nat u01
    have hσg : cone.apex.TwoCell
        (cone.apex.cast1 h1 h2 (L1.map1 g12)) (L2.map1 g12) := σ.toIcon.nat u01
    have hcell : cone.apex.TwoCell
        (cone.apex.cast1 h0 h2 m) (L2.map1 h02) :=
      cone.apex.vcomp (L2.compositor g12 f01)
        (cone.apex.cast2 (cone.apex.cast1_comp1 h0 h1 h2 (L1.map1 g12) (L1.map1 f01)).symm rfl
          (cone.apex.hcomp hσg hθf))
    have hc2 := (cone.proj1.map2 hcell).down
    rw [map1_cast1_CCat cone.proj1 h0 h2 m, hp2 h02] at hc2
    exact hc2
  have hpm : cone.proj1.map1 m = .y := CHom.squeeze_y h_lower h_upper1 h_upper2
  have hEq : FMap (cone.proj1.map1 m) = GMap (cone.proj2.map1 m) := hcomm m
  rw [hpm] at hEq
  cases hd : cone.proj2.map1 m <;> rw [hd] at hEq <;> cases hEq

private theorem no_strict_pullback_counterexample
    (cone : StrictPullbackCone FLax GLax) (hsp : IsStrictPullback cone) : False := by
  have hcomm : ∀ {x y : cone.apex.Obj} (u : cone.apex.Hom x y),
      FMap (cone.proj1.map1 u) = GMap (cone.proj2.map1 u) := fun u => by
    have h := congrArg (fun F : LaxFunctor cone.apex ECat => F.map1 u) cone.comm
    exact h
  rcases hsp Cat3 H1 K3 FH1_eq_GK3 with ⟨L1, ⟨hp1_eq, hq1_eq⟩, _⟩
  rcases hsp Cat3 H2 K3 FH2_eq_GK3 with ⟨L2, ⟨hp2_eq, hq2_eq⟩, _⟩
  have hp1 : ∀ {i j : Fin 3} (u : Cat3.Hom i j), cone.proj1.map1 (L1.map1 u) = H1Map i j := fun u =>
    congrArg (fun F : LaxFunctor Cat3 CCat => F.map1 u) hp1_eq
  have hp2 : ∀ {i j : Fin 3} (u : Cat3.Hom i j), cone.proj1.map1 (L2.map1 u) = H2Map i j := fun u =>
    congrArg (fun F : LaxFunctor Cat3 CCat => F.map1 u) hp2_eq
  have hq1 : ∀ {i j : Fin 3} (u : Cat3.Hom i j), cone.proj2.map1 (L1.map1 u) = K3Map i j := fun u =>
    congrArg (fun F : LaxFunctor Cat3 DCat => F.map1 u) hq1_eq
  have hq2 : ∀ {i j : Fin 3} (u : Cat3.Hom i j), cone.proj2.map1 (L2.map1 u) = K3Map i j := fun u =>
    congrArg (fun F : LaxFunctor Cat3 DCat => F.map1 u) hq2_eq
  have hF_comm : FLax.comp (H1.comp incF) = GLax.comp (K3.comp incF) := by
    rw [← LaxFunctor.comp_assoc, FH1_eq_GK3, LaxFunctor.comp_assoc]
  have hG_comm : FLax.comp (H1.comp incG) = GLax.comp (K3.comp incG) := by
    rw [← LaxFunctor.comp_assoc, FH1_eq_GK3, LaxFunctor.comp_assoc]
  rcases hsp Cat2 (H1.comp incF) (K3.comp incF) hF_comm with ⟨_, _, huniqF⟩
  rcases hsp Cat2 (H1.comp incG) (K3.comp incG) hG_comm with ⟨_, _, huniqG⟩
  have hL1F : cone.proj1.comp (L1.comp incF) = H1.comp incF := by
    rw [← LaxFunctor.comp_assoc, hp1_eq]
  have hL1Fq : cone.proj2.comp (L1.comp incF) = K3.comp incF := by
    rw [← LaxFunctor.comp_assoc, hq1_eq]
  have hL2F : cone.proj1.comp (L2.comp incF) = H1.comp incF := by
    apply lax_CCat_ext; intro i j u
    exact (hp2 (incF.map1 u)).trans (H1Map_eq_H2Map_incF i j).symm
  have hL2Fq : cone.proj2.comp (L2.comp incF) = K3.comp incF := by
    rw [← LaxFunctor.comp_assoc, hq2_eq]
  have hL1G : cone.proj1.comp (L1.comp incG) = H1.comp incG := by
    rw [← LaxFunctor.comp_assoc, hp1_eq]
  have hL1Gq : cone.proj2.comp (L1.comp incG) = K3.comp incG := by
    rw [← LaxFunctor.comp_assoc, hq1_eq]
  have hL2G : cone.proj1.comp (L2.comp incG) = H1.comp incG := by
    apply lax_CCat_ext; intro i j u
    exact (hp2 (incG.map1 u)).trans (H1Map_eq_H2Map_incG i j).symm
  have hL2Gq : cone.proj2.comp (L2.comp incG) = K3.comp incG := by
    rw [← LaxFunctor.comp_assoc, hq2_eq]
  have hEqF : L1.comp incF = L2.comp incF :=
    (huniqF (L1.comp incF) hL1F hL1Fq).trans (huniqF (L2.comp incF) hL2F hL2Fq).symm
  have hEqG : L1.comp incG = L2.comp incG :=
    (huniqG (L1.comp incG) hL1G hL1Gq).trans (huniqG (L2.comp incG) hL2G hL2Gq).symm
  let θ : IconIso (L1.comp incF) (L2.comp incF) := IconIso.ofEq hEqF
  let σ : IconIso (L1.comp incG) (L2.comp incG) := IconIso.ofEq hEqG
  let u01 : Cat2.Hom ⟨0, by decide⟩ ⟨1, by decide⟩ := PLift.up (by decide)
  let f01 : Cat3.Hom ⟨0, by decide⟩ ⟨1, by decide⟩ := PLift.up (by decide)
  let g12 : Cat3.Hom ⟨1, by decide⟩ ⟨2, by decide⟩ := PLift.up (by decide)
  let h02 : Cat3.Hom ⟨0, by decide⟩ ⟨2, by decide⟩ := PLift.up (by decide)
  let m : cone.apex.Hom (L1.obj ⟨0, by decide⟩) (L1.obj ⟨2, by decide⟩) :=
    cone.apex.comp1 (L1.map1 g12) (L1.map1 f01)
  have h_lower : CHom.le .y (cone.proj1.map1 m) := by
    have hcomp := (cone.proj1.compositor (L1.map1 g12) (L1.map1 f01)).down
    change CHom.le (CHom.mul (cone.proj1.map1 (L1.map1 g12)) (cone.proj1.map1 (L1.map1 f01)))
      (cone.proj1.map1 m) at hcomp
    rw [hp1 g12, hp1 f01] at hcomp
    exact hcomp
  have h_upper1 : CHom.le (cone.proj1.map1 m) .z1 := by
    have hc1 := (cone.proj1.map2 (L1.compositor g12 f01)).down
    change CHom.le (cone.proj1.map1 m) (cone.proj1.map1 (L1.map1 h02)) at hc1
    rw [hp1 h02] at hc1
    exact hc1
  have h_upper2 : CHom.le (cone.proj1.map1 m) .z2 := by
    have h0 : L1.obj ⟨0, by decide⟩ = L2.obj ⟨0, by decide⟩ :=
      congrFun θ.toIcon.obj_eq ⟨0, by decide⟩
    have h1 : L1.obj ⟨1, by decide⟩ = L2.obj ⟨1, by decide⟩ :=
      congrFun θ.toIcon.obj_eq ⟨1, by decide⟩
    have h2 : L1.obj ⟨2, by decide⟩ = L2.obj ⟨2, by decide⟩ :=
      congrFun σ.toIcon.obj_eq ⟨1, by decide⟩
    have hθf : cone.apex.TwoCell
        (cone.apex.cast1 h0 h1 (L1.map1 f01)) (L2.map1 f01) := θ.toIcon.nat u01
    have hσg : cone.apex.TwoCell
        (cone.apex.cast1 h1 h2 (L1.map1 g12)) (L2.map1 g12) := σ.toIcon.nat u01
    have hcell : cone.apex.TwoCell
        (cone.apex.cast1 h0 h2 m) (L2.map1 h02) :=
      cone.apex.vcomp (L2.compositor g12 f01)
        (cone.apex.cast2 (cone.apex.cast1_comp1 h0 h1 h2 (L1.map1 g12) (L1.map1 f01)).symm rfl
          (cone.apex.hcomp hσg hθf))
    have hc2 := (cone.proj1.map2 hcell).down
    rw [map1_cast1_CCat cone.proj1 h0 h2 m, hp2 h02] at hc2
    exact hc2
  have hpm : cone.proj1.map1 m = .y := CHom.squeeze_y h_lower h_upper1 h_upper2
  have hEq : FMap (cone.proj1.map1 m) = GMap (cone.proj2.map1 m) := hcomm m
  rw [hpm] at hEq
  cases hd : cone.proj2.map1 m <;> rw [hd] at hEq <;> cases hEq

/-! ## Section 3: Part 2 — Positive Benchmark (Iso-Comma Bipullback for Strict 2-Functors) -/

section IsoComma

variable {C D E : Strict2Cat} (F : Strict2Functor C E) (G : Strict2Functor D E)

private structure IsoCommaObj where
  c : C.Obj
  d : D.Obj
  eq : F.obj c = G.obj d

private theorem IsoCommaObj.ext {x y : IsoCommaObj F G}
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; cases hc; cases hd; rfl

private structure IsoCommaHom (x y : IsoCommaObj F G) where
  u : C.Hom x.c y.c
  v : D.Hom x.d y.d
  iso : E.TwoCell (E.cast1 x.eq y.eq (F.map1 u)) (G.map1 v)
  inv : E.TwoCell (G.map1 v) (E.cast1 x.eq y.eq (F.map1 u))
  inv_iso : E.vcomp inv iso = E.id2 (E.cast1 x.eq y.eq (F.map1 u))
  iso_inv : E.vcomp iso inv = E.id2 (G.map1 v)

private theorem IsoCommaHom.ext {x y : IsoCommaObj F G} {p q : IsoCommaHom F G x y}
    (hu : p.u = q.u) (hv : p.v = q.v)
    (hiso : E.cast2 (congrArg (fun k => E.cast1 x.eq y.eq (F.map1 k)) hu)
        (congrArg G.map1 hv) p.iso = q.iso) : p = q := by
  cases p with | mk pu pv piso pinv pinv_iso piso_inv =>
  cases q with | mk qu qv qiso qinv qinv_iso qiso_inv =>
  dsimp only at hu hv hiso
  subst hu; subst hv
  dsimp only [Strict2Cat.cast2] at hiso
  subst hiso
  have hinv : pinv = qinv := two_inv_unique piso pinv qinv pinv_iso qiso_inv
  subst hinv
  rfl

private structure IsoCommaTwo {x y : IsoCommaObj F G} (p q : IsoCommaHom F G x y) where
  σ : C.TwoCell p.u q.u
  τ : D.TwoCell p.v q.v
  comm : E.vcomp (G.map2 τ) p.iso = E.vcomp q.iso (E.cast2_obj x.eq y.eq (F.map2 σ))

private theorem IsoCommaTwo.ext {x y : IsoCommaObj F G} {p q : IsoCommaHom F G x y}
    {α β : IsoCommaTwo F G p q} (hσ : α.σ = β.σ) (hτ : α.τ = β.τ) : α = β := by
  cases α; cases β; cases hσ; cases hτ; rfl

private theorem isoComma_id1_eq (x : IsoCommaObj F G) :
    E.cast1 x.eq x.eq (F.map1 (C.id1 x.c)) = G.map1 (D.id1 x.d) := by
  rw [F.map1_id, E.cast1_id1, G.map1_id]

private def isoCommaId1 (x : IsoCommaObj F G) : IsoCommaHom F G x x where
  u := C.id1 x.c
  v := D.id1 x.d
  iso := E.cast2 rfl (isoComma_id1_eq F G x) (E.id2 (E.cast1 x.eq x.eq (F.map1 (C.id1 x.c))))
  inv := E.cast2 (isoComma_id1_eq F G x) rfl (E.id2 (E.cast1 x.eq x.eq (F.map1 (C.id1 x.c))))
  inv_iso := by
    rw [E.cast2_vcomp_mid, E.id2_vcomp]
  iso_inv := by
    rw [vcomp_cast2_both rfl (isoComma_id1_eq F G x) (isoComma_id1_eq F G x) rfl,
        E.id2_vcomp, E.cast2_id2]

private theorem isoComma_comp1_dom {x y z : IsoCommaObj F G}
    (q : IsoCommaHom F G y z) (p : IsoCommaHom F G x y) :
    E.comp1 (E.cast1 y.eq z.eq (F.map1 q.u)) (E.cast1 x.eq y.eq (F.map1 p.u)) =
      E.cast1 x.eq z.eq (F.map1 (C.comp1 q.u p.u)) := by
  rw [F.map1_comp, E.cast1_comp1]

private def isoCommaComp1 {x y z : IsoCommaObj F G}
    (q : IsoCommaHom F G y z) (p : IsoCommaHom F G x y) : IsoCommaHom F G x z where
  u := C.comp1 q.u p.u
  v := D.comp1 q.v p.v
  iso := E.cast2 (isoComma_comp1_dom F G q p) (G.map1_comp q.v p.v).symm (E.hcomp q.iso p.iso)
  inv := E.cast2 (G.map1_comp q.v p.v).symm (isoComma_comp1_dom F G q p) (E.hcomp q.inv p.inv)
  inv_iso := by
    rw [vcomp_cast2_both (G.map1_comp q.v p.v).symm (isoComma_comp1_dom F G q p)
          (isoComma_comp1_dom F G q p) (G.map1_comp q.v p.v).symm,
        E.interchange, q.inv_iso, p.inv_iso, E.hcomp_id2, E.cast2_id2]
  iso_inv := by
    rw [vcomp_cast2_both (isoComma_comp1_dom F G q p) (G.map1_comp q.v p.v).symm
          (G.map1_comp q.v p.v).symm (isoComma_comp1_dom F G q p),
        E.interchange, q.iso_inv, p.iso_inv, E.hcomp_id2, E.cast2_id2]

private theorem isoComma_id1_comp1 {x y : IsoCommaObj F G} (p : IsoCommaHom F G x y) :
    isoCommaComp1 F G (isoCommaId1 F G y) p = p := by
  apply IsoCommaHom.ext F G (C.id1_comp1 p.u) (D.id1_comp1 p.v)
  have hd : E.comp1 (E.cast1 y.eq y.eq (F.map1 (C.id1 y.c))) (E.cast1 x.eq y.eq (F.map1 p.u)) =
      E.cast1 x.eq y.eq (F.map1 (C.comp1 (C.id1 y.c) p.u)) :=
    isoComma_comp1_dom F G (isoCommaId1 F G y) p
  have h0 : E.cast2 (congrArg (fun k => E.cast1 x.eq y.eq (F.map1 k)) (C.id1_comp1 p.u))
      (congrArg G.map1 (D.id1_comp1 p.v))
      (E.cast2 hd (G.map1_comp (D.id1 y.d) p.v).symm
        (E.hcomp (E.cast2 rfl (isoComma_id1_eq F G y)
          (E.id2 (E.cast1 y.eq y.eq (F.map1 (C.id1 y.c))))) p.iso)) = p.iso := by
    rw [E.cast2_cast2, E.hcomp_cast2_left, E.cast2_cast2]
    have h1 : E.cast1 y.eq y.eq (F.map1 (C.id1 y.c)) = E.id1 (G.obj y.d) := by
      rw [F.map1_id, E.cast1_id1]
    have h2 := E.hcomp_cast2_left h1 h1 (E.id2 (E.cast1 y.eq y.eq (F.map1 (C.id1 y.c)))) p.iso
    rw [E.cast2_id2] at h2
    have h3 : E.cast2 (E.id1_comp1 _) (E.id1_comp1 _)
        (E.hcomp (E.id2 (E.id1 (G.obj y.d))) p.iso) = p.iso := E.hcomp_id1_left p.iso
    rw [h2, E.cast2_cast2] at h3
    exact h3
  exact h0

private theorem isoComma_comp1_id1 {x y : IsoCommaObj F G} (p : IsoCommaHom F G x y) :
    isoCommaComp1 F G p (isoCommaId1 F G x) = p := by
  apply IsoCommaHom.ext F G (C.comp1_id1 p.u) (D.comp1_id1 p.v)
  have hd : E.comp1 (E.cast1 x.eq y.eq (F.map1 p.u)) (E.cast1 x.eq x.eq (F.map1 (C.id1 x.c))) =
      E.cast1 x.eq y.eq (F.map1 (C.comp1 p.u (C.id1 x.c))) :=
    isoComma_comp1_dom F G p (isoCommaId1 F G x)
  have h0 : E.cast2 (congrArg (fun k => E.cast1 x.eq y.eq (F.map1 k)) (C.comp1_id1 p.u))
      (congrArg G.map1 (D.comp1_id1 p.v))
      (E.cast2 hd (G.map1_comp p.v (D.id1 x.d)).symm
        (E.hcomp p.iso (E.cast2 rfl (isoComma_id1_eq F G x)
          (E.id2 (E.cast1 x.eq x.eq (F.map1 (C.id1 x.c))))))) = p.iso := by
    rw [E.cast2_cast2, E.hcomp_cast2_right, E.cast2_cast2]
    have h1 : E.cast1 x.eq x.eq (F.map1 (C.id1 x.c)) = E.id1 (G.obj x.d) := by
      rw [F.map1_id, E.cast1_id1]
    have h2 := E.hcomp_cast2_right h1 h1 p.iso (E.id2 (E.cast1 x.eq x.eq (F.map1 (C.id1 x.c))))
    rw [E.cast2_id2] at h2
    have h3 : E.cast2 (E.comp1_id1 _) (E.comp1_id1 _)
        (E.hcomp p.iso (E.id2 (E.id1 (G.obj x.d)))) = p.iso := E.hcomp_id1_right p.iso
    rw [h2, E.cast2_cast2] at h3
    exact h3
  exact h0

private theorem isoComma_comp1_assoc {w x y z : IsoCommaObj F G}
    (r : IsoCommaHom F G y z) (q : IsoCommaHom F G x y) (p : IsoCommaHom F G w x) :
    isoCommaComp1 F G (isoCommaComp1 F G r q) p = isoCommaComp1 F G r (isoCommaComp1 F G q p) := by
  apply IsoCommaHom.ext F G (C.comp1_assoc r.u q.u p.u) (D.comp1_assoc r.v q.v p.v)
  have hd1 : E.comp1 (E.cast1 x.eq z.eq (F.map1 (C.comp1 r.u q.u))) (E.cast1 w.eq x.eq (F.map1 p.u)) =
      E.cast1 w.eq z.eq (F.map1 (C.comp1 (C.comp1 r.u q.u) p.u)) :=
    isoComma_comp1_dom F G (isoCommaComp1 F G r q) p
  have hd2 : E.comp1 (E.cast1 y.eq z.eq (F.map1 r.u)) (E.cast1 w.eq y.eq (F.map1 (C.comp1 q.u p.u))) =
      E.cast1 w.eq z.eq (F.map1 (C.comp1 r.u (C.comp1 q.u p.u))) :=
    isoComma_comp1_dom F G r (isoCommaComp1 F G q p)
  have h0 : E.cast2 (congrArg (fun k => E.cast1 w.eq z.eq (F.map1 k)) (C.comp1_assoc r.u q.u p.u))
      (congrArg G.map1 (D.comp1_assoc r.v q.v p.v))
      (E.cast2 hd1 (G.map1_comp (D.comp1 r.v q.v) p.v).symm
        (E.hcomp (E.cast2 (isoComma_comp1_dom F G r q) (G.map1_comp r.v q.v).symm
          (E.hcomp r.iso q.iso)) p.iso)) =
      E.cast2 hd2 (G.map1_comp r.v (D.comp1 q.v p.v)).symm
        (E.hcomp r.iso (E.cast2 (isoComma_comp1_dom F G q p) (G.map1_comp q.v p.v).symm
          (E.hcomp q.iso p.iso))) := by
    rw [E.cast2_cast2, E.hcomp_cast2_left, E.hcomp_cast2_right, E.cast2_cast2, E.cast2_cast2]
    have ha : E.cast2 (E.comp1_assoc _ _ _) (E.comp1_assoc _ _ _)
        (E.hcomp (E.hcomp r.iso q.iso) p.iso) = E.hcomp r.iso (E.hcomp q.iso p.iso) :=
      E.hcomp_assoc r.iso q.iso p.iso
    rw [← ha, E.cast2_cast2]
  exact h0

private theorem isoCommaTwo_cast_σ {x y : IsoCommaObj F G} {a b p q : IsoCommaHom F G x y}
    (ha : a = p) (hb : b = q) (γ : IsoCommaTwo F G a b) :
    (ha ▸ hb ▸ γ : IsoCommaTwo F G p q).σ =
      (congrArg IsoCommaHom.u ha) ▸ (congrArg IsoCommaHom.u hb) ▸ γ.σ := by
  cases ha; cases hb; rfl

private theorem isoCommaTwo_cast_τ {x y : IsoCommaObj F G} {a b p q : IsoCommaHom F G x y}
    (ha : a = p) (hb : b = q) (γ : IsoCommaTwo F G a b) :
    (ha ▸ hb ▸ γ : IsoCommaTwo F G p q).τ =
      (congrArg IsoCommaHom.v ha) ▸ (congrArg IsoCommaHom.v hb) ▸ γ.τ := by
  cases ha; cases hb; rfl

private def IsoCommaCat : Strict2Cat where
  Obj := IsoCommaObj F G
  Hom := IsoCommaHom F G
  id1 := isoCommaId1 F G
  comp1 := isoCommaComp1 F G
  id1_comp1 := isoComma_id1_comp1 F G
  comp1_id1 := isoComma_comp1_id1 F G
  comp1_assoc := isoComma_comp1_assoc F G
  TwoCell := IsoCommaTwo F G
  id2 := fun p => {
    σ := C.id2 p.u
    τ := D.id2 p.v
    comm := by
      rw [G.map2_id, F.map2_id, cast2_obj_id2, E.id2_vcomp, E.vcomp_id2]
  }
  vcomp := fun β α => {
    σ := C.vcomp β.σ α.σ
    τ := D.vcomp β.τ α.τ
    comm := by
      rw [G.map2_vcomp, F.map2_vcomp, cast2_obj_vcomp,
          E.vcomp_assoc, α.comm, ← E.vcomp_assoc, β.comm, E.vcomp_assoc]
  }
  id2_vcomp := fun α => IsoCommaTwo.ext F G (C.id2_vcomp α.σ) (D.id2_vcomp α.τ)
  vcomp_id2 := fun α => IsoCommaTwo.ext F G (C.vcomp_id2 α.σ) (D.vcomp_id2 α.τ)
  vcomp_assoc := fun γ β α => IsoCommaTwo.ext F G (C.vcomp_assoc γ.σ β.σ α.σ) (D.vcomp_assoc γ.τ β.τ α.τ)
  hcomp := fun {x y z q q' p p'} β α => {
    σ := C.hcomp β.σ α.σ
    τ := D.hcomp β.τ α.τ
    comm := by
      dsimp only [isoCommaComp1]
      have hG := G.map2_hcomp β.τ α.τ
      have hF := F.map2_hcomp β.σ α.σ
      have hG' : G.map2 (D.hcomp β.τ α.τ) =
          E.cast2 (G.map1_comp q.v p.v).symm (G.map1_comp q'.v p'.v).symm
            (E.hcomp (G.map2 β.τ) (G.map2 α.τ)) := by
        rw [← hG, E.cast2_cast2]; rfl
      have hF' : E.cast2_obj x.eq z.eq (F.map2 (C.hcomp β.σ α.σ)) =
          E.cast2 (isoComma_comp1_dom F G q p) (isoComma_comp1_dom F G q' p')
            (E.hcomp (E.cast2_obj y.eq z.eq (F.map2 β.σ))
                     (E.cast2_obj x.eq y.eq (F.map2 α.σ))) := by
        rw [← cast2_obj_hcomp x.eq y.eq z.eq (F.map2 β.σ) (F.map2 α.σ), ← hF,
            cast2_obj_cast2, E.cast2_cast2, E.cast2_cast2]
        rfl
      rw [hG', hF',
          vcomp_cast2_both (G.map1_comp q.v p.v).symm (G.map1_comp q'.v p'.v).symm
            (isoComma_comp1_dom F G q p) (G.map1_comp q.v p.v).symm,
          vcomp_cast2_both (isoComma_comp1_dom F G q' p') (G.map1_comp q'.v p'.v).symm
            (isoComma_comp1_dom F G q p) (isoComma_comp1_dom F G q' p'),
          E.interchange, β.comm, α.comm, ← E.interchange]
  }
  hcomp_id2 := fun q p => IsoCommaTwo.ext F G (C.hcomp_id2 q.u p.u) (D.hcomp_id2 q.v p.v)
  interchange := fun β₂ β₁ α₂ α₁ =>
    IsoCommaTwo.ext F G (C.interchange β₂.σ β₁.σ α₂.σ α₁.σ) (D.interchange β₂.τ β₁.τ α₂.τ α₁.τ)
  hcomp_id1_left := fun α =>
    IsoCommaTwo.ext F G
      ((isoCommaTwo_cast_σ F G _ _ _).trans (C.hcomp_id1_left α.σ))
      ((isoCommaTwo_cast_τ F G _ _ _).trans (D.hcomp_id1_left α.τ))
  hcomp_id1_right := fun α =>
    IsoCommaTwo.ext F G
      ((isoCommaTwo_cast_σ F G _ _ _).trans (C.hcomp_id1_right α.σ))
      ((isoCommaTwo_cast_τ F G _ _ _).trans (D.hcomp_id1_right α.τ))
  hcomp_assoc := fun γ β α =>
    IsoCommaTwo.ext F G
      ((isoCommaTwo_cast_σ F G _ _ _).trans (C.hcomp_assoc γ.σ β.σ α.σ))
      ((isoCommaTwo_cast_τ F G _ _ _).trans (D.hcomp_assoc γ.τ β.τ α.τ))

private def isoCommaProj1 : Strict2Functor (IsoCommaCat F G) C where
  obj := IsoCommaObj.c
  map1 := IsoCommaHom.u
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2 := IsoCommaTwo.σ
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_hcomp := fun _ _ => rfl

private def isoCommaProj2 : Strict2Functor (IsoCommaCat F G) D where
  obj := IsoCommaObj.d
  map1 := IsoCommaHom.v
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2 := IsoCommaTwo.τ
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_hcomp := fun _ _ => rfl

private def isoCommaComm :
    IconIso (F.toLax.comp (isoCommaProj1 F G).toLax)
            (G.toLax.comp (isoCommaProj2 F G).toLax) where
  toIcon := {
    obj_eq := funext (fun x => x.eq)
    nat := fun p => p.iso
    naturality := fun α => α.comm
    unit_compat := fun (x : IsoCommaObj F G) => by
      change E.vcomp (E.cast2 rfl (isoComma_id1_eq F G x)
          (E.id2 (E.cast1 x.eq x.eq (F.map1 (C.id1 x.c)))))
        (E.cast2 (E.cast1_id1 x.eq) rfl
          (E.cast2_obj x.eq x.eq
            (E.vcomp (F.map2 (C.id2 (C.id1 x.c)))
              (E.cast2 rfl (F.map1_id x.c).symm (E.id2 (E.id1 (F.obj x.c))))))) =
        E.vcomp (G.map2 (D.id2 (D.id1 x.d)))
          (E.cast2 rfl (G.map1_id x.d).symm (E.id2 (E.id1 (G.obj x.d))))
      rw [F.map2_id, G.map2_id, E.id2_vcomp, E.id2_vcomp, cast2_obj_cast2,
          cast2_obj_id2, E.cast2_cast2]
      have h1 : E.cast1 x.eq x.eq (E.id1 (F.obj x.c)) = E.id1 (G.obj x.d) := E.cast1_id1 x.eq
      have h2 : E.cast1 x.eq x.eq (E.id1 (F.obj x.c)) = E.cast1 x.eq x.eq (F.map1 (C.id1 x.c)) :=
        congrArg (E.cast1 x.eq x.eq) (F.map1_id x.c).symm
      rw [E.vcomp_cast2_id2 h1 h2 (isoComma_id1_eq F G x)]
      have h3 : E.cast1 x.eq x.eq (E.id1 (F.obj x.c)) = G.map1 (D.id1 x.d) :=
        h1.trans (G.map1_id x.d).symm
      rw [← E.cast2_id2 (G.map1_id x.d).symm, E.cast2_cast2]
    comp_compat := fun {x y z : IsoCommaObj F G} (q : IsoCommaHom F G y z) (p : IsoCommaHom F G x y) => by
      change E.vcomp
          (E.cast2 (isoComma_comp1_dom F G q p) (G.map1_comp q.v p.v).symm (E.hcomp q.iso p.iso))
          (E.cast2 (E.cast1_comp1 x.eq y.eq z.eq (F.map1 q.u) (F.map1 p.u)) rfl
            (E.cast2_obj x.eq z.eq
              (E.vcomp (F.map2 (C.id2 (C.comp1 q.u p.u)))
                (E.cast2 rfl (F.map1_comp q.u p.u).symm (E.id2 (E.comp1 (F.map1 q.u) (F.map1 p.u))))))) =
        E.vcomp
          (E.vcomp (G.map2 (D.id2 (D.comp1 q.v p.v)))
            (E.cast2 rfl (G.map1_comp q.v p.v).symm (E.id2 (E.comp1 (G.map1 q.v) (G.map1 p.v)))))
          (E.hcomp q.iso p.iso)
      rw [F.map2_id, G.map2_id, E.id2_vcomp, E.id2_vcomp, cast2_obj_cast2,
          cast2_obj_id2, E.cast2_cast2]
      have h1 : E.cast1 x.eq z.eq (E.comp1 (F.map1 q.u) (F.map1 p.u)) =
          E.comp1 (E.cast1 y.eq z.eq (F.map1 q.u)) (E.cast1 x.eq y.eq (F.map1 p.u)) :=
        E.cast1_comp1 x.eq y.eq z.eq (F.map1 q.u) (F.map1 p.u)
      have h2 : E.cast1 x.eq z.eq (E.comp1 (F.map1 q.u) (F.map1 p.u)) =
          E.cast1 x.eq z.eq (F.map1 (C.comp1 q.u p.u)) :=
        congrArg (E.cast1 x.eq z.eq) (F.map1_comp q.u p.u).symm
      rw [← E.cast2_id2 h1.symm, E.cast2_cast2]
      have h3 : E.vcomp
          (E.cast2 (isoComma_comp1_dom F G q p) (G.map1_comp q.v p.v).symm (E.hcomp q.iso p.iso))
          (E.cast2 rfl (isoComma_comp1_dom F G q p)
            (E.id2 (E.comp1 (E.cast1 y.eq z.eq (F.map1 q.u)) (E.cast1 x.eq y.eq (F.map1 p.u))))) =
        E.cast2 rfl (G.map1_comp q.v p.v).symm (E.hcomp q.iso p.iso) := by
        rw [vcomp_cast2_both (isoComma_comp1_dom F G q p) (G.map1_comp q.v p.v).symm
              rfl (isoComma_comp1_dom F G q p), E.vcomp_id2]
      rw [h3, vcomp_cast2_id2_l]
  }
  inv_nat := fun p => p.inv
  inv_comp := fun p => p.inv_iso
  comp_inv := fun p => p.iso_inv

private def isoCommaCone : BipullbackCone F.toLax G.toLax where
  apex := IsoCommaCat F G
  proj1 := (isoCommaProj1 F G).toLax
  proj2 := (isoCommaProj2 F G).toLax
  comm := isoCommaComm F G

private theorem Icon.nat_eq_of_eq {A B : Strict2Cat} {U V : LaxFunctor A B}
    {α β : Icon U V} (h : α = β) {x y : A.Obj} (u : A.Hom x y) : α.nat u = β.nat u := by
  cases h; rfl

private theorem iconIso_whiskerRight_nat {A B C : Strict2Cat}
    {U V : LaxFunctor B C} (e : IconIso U V) (L : LaxFunctor A B)
    {x y : A.Obj} (u : A.Hom x y) :
    (e.whiskerRight L).toIcon.nat u = e.toIcon.nat (L.map1 u) := by
  cases U; cases V
  cases e with | mk eI _ _ _ => cases eI with | mk eeq _ _ _ _ =>
  dsimp only at eeq; subst eeq; rfl

private theorem isoComma_isBipullback : IsBipullback (isoCommaCone F G) := by
  constructor
  · -- Part 1: Existence of lifts for cones over `X`
    intro X H K e
    cases e with | mk eIcon einv eic eci =>
    cases eIcon with | mk eobj enat enat_nat eunit ecomp =>
    dsimp only [LaxFunctor.comp, Strict2Functor.toLax] at eobj enat enat_nat eunit ecomp einv eic eci
    have h_obj : ∀ x : X.Obj, F.obj (H.obj x) = G.obj (K.obj x) := fun x => congrFun eobj x
    let L : LaxFunctor X (IsoCommaCat F G) := {
      obj := fun x => ⟨H.obj x, K.obj x, h_obj x⟩
      map1 := fun u => {
        u := H.map1 u
        v := K.map1 u
        iso := enat u
        inv := einv u
        inv_iso := eic u
        iso_inv := eci u
      }
      map2 := fun α => {
        σ := H.map2 α
        τ := K.map2 α
        comm := enat_nat α
      }
      map2_id := fun u => IsoCommaTwo.ext F G (H.map2_id u) (K.map2_id u)
      map2_vcomp := fun β α => IsoCommaTwo.ext F G (H.map2_vcomp β α) (K.map2_vcomp β α)
      unitor := fun x => {
        σ := H.unitor x
        τ := K.unitor x
        comm := by
          have hu : E.vcomp (enat (X.id1 x))
              (E.cast2 (E.cast1_id1 (h_obj x)) rfl
                (E.cast2_obj (h_obj x) (h_obj x)
                  (E.vcomp (F.map2 (H.unitor x)) (E.cast2 rfl (F.map1_id (H.obj x)).symm (E.id2 (E.id1 (F.obj (H.obj x)))))))) =
              E.vcomp (G.map2 (K.unitor x)) (E.cast2 rfl (G.map1_id (K.obj x)).symm (E.id2 (E.id1 (G.obj (K.obj x))))) := eunit x
          rw [vcomp_cast2_rfl_id2, vcomp_cast2_rfl_id2, cast2_obj_cast2, E.cast2_cast2,
              E.cast2_vcomp_right] at hu
          dsimp only [IsoCommaCat, isoCommaId1]
          have h1 : E.vcomp (G.map2 (K.unitor x))
              (E.cast2 rfl (isoComma_id1_eq F G ⟨H.obj x, K.obj x, h_obj x⟩)
                (E.id2 (E.cast1 (h_obj x) (h_obj x) (F.map1 (C.id1 (H.obj x)))))) =
            E.cast2 (isoComma_id1_eq F G ⟨H.obj x, K.obj x, h_obj x⟩).symm rfl
              (G.map2 (K.unitor x)) := vcomp_cast2_rfl_id2 _ _
          have heq : E.id1 (G.obj (K.obj x)) = E.cast1 (h_obj x) (h_obj x) (F.map1 (C.id1 (H.obj x))) :=
            (E.cast1_id1 (h_obj x)).symm.trans (congrArg (E.cast1 (h_obj x) (h_obj x)) (F.map1_id (H.obj x)).symm)
          have h3 := congrArg (E.cast2 heq rfl) hu
          rw [E.cast2_cast2, E.cast2_cast2] at h3
          exact h1.trans h3.symm
      }
      compositor := fun {x y z} g f => {
        σ := H.compositor g f
        τ := K.compositor g f
        comm := by
          have hc : E.vcomp (enat (X.comp1 g f))
              (E.cast2 (E.cast1_comp1 (h_obj x) (h_obj y) (h_obj z) (F.map1 (H.map1 g)) (F.map1 (H.map1 f))) rfl
                (E.cast2_obj (h_obj x) (h_obj z)
                  (E.vcomp (F.map2 (H.compositor g f))
                    (E.cast2 rfl (F.map1_comp (H.map1 g) (H.map1 f)).symm (E.id2 (E.comp1 (F.map1 (H.map1 g)) (F.map1 (H.map1 f)))))))) =
              E.vcomp (E.vcomp (G.map2 (K.compositor g f))
                (E.cast2 rfl (G.map1_comp (K.map1 g) (K.map1 f)).symm (E.id2 (E.comp1 (G.map1 (K.map1 g)) (G.map1 (K.map1 f))))))
                (E.hcomp (enat g) (enat f)) := ecomp g f
          rw [vcomp_cast2_rfl_id2, vcomp_cast2_rfl_id2, cast2_obj_cast2, E.cast2_cast2,
              E.cast2_vcomp_right] at hc
          dsimp only [IsoCommaCat, isoCommaComp1]
          have h1_gen : ∀ {f0 f1 f2 g1 g2 : E.Hom (G.obj (K.obj x)) (G.obj (K.obj z))}
              (hf : f0 = f1) (hg : g1 = g2) (β : E.TwoCell g1 f2) (α : E.TwoCell f0 g2),
              E.vcomp β (E.cast2 hf hg.symm α) =
                E.cast2 hf rfl (E.vcomp (E.cast2 hg rfl β) α) := by
            intro _ _ _ _ _ hf hg _ _; cases hf; cases hg; rfl
          let pg : IsoCommaHom F G ⟨H.obj y, K.obj y, h_obj y⟩ ⟨H.obj z, K.obj z, h_obj z⟩ :=
            ⟨H.map1 g, K.map1 g, enat g, einv g, eic g, eci g⟩
          let pf : IsoCommaHom F G ⟨H.obj x, K.obj x, h_obj x⟩ ⟨H.obj y, K.obj y, h_obj y⟩ :=
            ⟨H.map1 f, K.map1 f, enat f, einv f, eic f, eci f⟩
          have hd : E.comp1 (E.cast1 (h_obj y) (h_obj z) (F.map1 (H.map1 g)))
              (E.cast1 (h_obj x) (h_obj y) (F.map1 (H.map1 f))) =
              E.cast1 (h_obj x) (h_obj z) (F.map1 (C.comp1 (H.map1 g) (H.map1 f))) :=
            isoComma_comp1_dom F G pg pf
          have h1 := h1_gen hd (G.map1_comp (K.map1 g) (K.map1 f))
            (G.map2 (K.compositor g f)) (E.hcomp (enat g) (enat f))
          have h2 := congrArg (E.cast2 hd rfl) hc
          rw [E.cast2_cast2] at h2
          exact h1.trans h2.symm
      }
      compositor_natural := fun β α =>
        IsoCommaTwo.ext F G (H.compositor_natural β α) (K.compositor_natural β α)
      left_unit := fun f =>
        let cσ : ∀ {x y : (IsoCommaCat F G).Obj} {a b a' b' : (IsoCommaCat F G).Hom x y}
            (ha : a = a') (hb : b = b') (γ : (IsoCommaCat F G).TwoCell a b),
            (Strict2Cat.cast2 (C := IsoCommaCat F G) ha hb γ).σ =
              C.cast2 (congrArg IsoCommaHom.u ha) (congrArg IsoCommaHom.u hb) γ.σ :=
          fun ha hb γ => by cases ha; cases hb; rfl
        let cτ : ∀ {x y : (IsoCommaCat F G).Obj} {a b a' b' : (IsoCommaCat F G).Hom x y}
            (ha : a = a') (hb : b = b') (γ : (IsoCommaCat F G).TwoCell a b),
            (Strict2Cat.cast2 (C := IsoCommaCat F G) ha hb γ).τ =
              D.cast2 (congrArg IsoCommaHom.v ha) (congrArg IsoCommaHom.v hb) γ.τ :=
          fun ha hb γ => by cases ha; cases hb; rfl
        IsoCommaTwo.ext F G
          ((congr (congrArg C.vcomp (cσ _ _ _)) (cσ _ _ _)).trans (H.left_unit f))
          ((congr (congrArg D.vcomp (cτ _ _ _)) (cτ _ _ _)).trans (K.left_unit f))
      right_unit := fun f =>
        let cσ : ∀ {x y : (IsoCommaCat F G).Obj} {a b a' b' : (IsoCommaCat F G).Hom x y}
            (ha : a = a') (hb : b = b') (γ : (IsoCommaCat F G).TwoCell a b),
            (Strict2Cat.cast2 (C := IsoCommaCat F G) ha hb γ).σ =
              C.cast2 (congrArg IsoCommaHom.u ha) (congrArg IsoCommaHom.u hb) γ.σ :=
          fun ha hb γ => by cases ha; cases hb; rfl
        let cτ : ∀ {x y : (IsoCommaCat F G).Obj} {a b a' b' : (IsoCommaCat F G).Hom x y}
            (ha : a = a') (hb : b = b') (γ : (IsoCommaCat F G).TwoCell a b),
            (Strict2Cat.cast2 (C := IsoCommaCat F G) ha hb γ).τ =
              D.cast2 (congrArg IsoCommaHom.v ha) (congrArg IsoCommaHom.v hb) γ.τ :=
          fun ha hb γ => by cases ha; cases hb; rfl
        IsoCommaTwo.ext F G
          ((congr (congrArg C.vcomp (cσ _ _ _)) (cσ _ _ _)).trans (H.right_unit f))
          ((congr (congrArg D.vcomp (cτ _ _ _)) (cτ _ _ _)).trans (K.right_unit f))
      assoc := fun h g f =>
        let cσ : ∀ {x y : (IsoCommaCat F G).Obj} {a b a' b' : (IsoCommaCat F G).Hom x y}
            (ha : a = a') (hb : b = b') (γ : (IsoCommaCat F G).TwoCell a b),
            (Strict2Cat.cast2 (C := IsoCommaCat F G) ha hb γ).σ =
              C.cast2 (congrArg IsoCommaHom.u ha) (congrArg IsoCommaHom.u hb) γ.σ :=
          fun ha hb γ => by cases ha; cases hb; rfl
        let cτ : ∀ {x y : (IsoCommaCat F G).Obj} {a b a' b' : (IsoCommaCat F G).Hom x y}
            (ha : a = a') (hb : b = b') (γ : (IsoCommaCat F G).TwoCell a b),
            (Strict2Cat.cast2 (C := IsoCommaCat F G) ha hb γ).τ =
              D.cast2 (congrArg IsoCommaHom.v ha) (congrArg IsoCommaHom.v hb) γ.τ :=
          fun ha hb γ => by cases ha; cases hb; rfl
        IsoCommaTwo.ext F G
          (((congrArg (fun t => C.vcomp t (C.hcomp (H.compositor h g) (C.id2 (H.map1 f))))
              (cσ _ _ _)).trans (H.assoc h g f)).trans
            (congrArg (C.vcomp (H.compositor h (X.comp1 g f))) (cσ _ _ _)).symm)
          (((congrArg (fun t => D.vcomp t (D.hcomp (K.compositor h g) (D.id2 (K.map1 f))))
              (cτ _ _ _)).trans (K.assoc h g f)).trans
            (congrArg (D.vcomp (K.compositor h (X.comp1 g f))) (cτ _ _ _)).symm)
    }
    have hL1 : (isoCommaProj1 F G).toLax.comp L = H := by
      cases H with | mk hobj hmap1 hmap2 _ _ hunitor hcomp _ _ _ _ =>
      dsimp only [LaxFunctor.comp, Strict2Functor.toLax, isoCommaProj1, L]
      congr 1
      · funext x; exact C.vcomp_id2 (hunitor x)
      · funext x y z g f; exact C.vcomp_id2 (hcomp g f)
    have hL2 : (isoCommaProj2 F G).toLax.comp L = K := by
      cases K with | mk kobj kmap1 kmap2 _ _ kunitor kcomp _ _ _ _ =>
      dsimp only [LaxFunctor.comp, Strict2Functor.toLax, isoCommaProj2, L]
      congr 1
      · funext x; exact D.vcomp_id2 (kunitor x)
      · funext x y z g f; exact D.vcomp_id2 (kcomp g f)
    refine ⟨L, IconIso.ofEq hL1, IconIso.ofEq hL2, ?_⟩
    apply Icon.ext
    intro x y u
    have hα : ((IconIso.ofEq hL1).whiskerLeft F.toLax).toIcon.nat u = E.id2 (F.map1 (H.map1 u)) := by
      have hgen : ∀ {A B : LaxFunctor X C} (h : A = B),
          HEq (((IconIso.ofEq h).whiskerLeft F.toLax).toIcon.nat u) (E.id2 (F.map1 (B.map1 u))) := by
        intro A B h; subst h
        dsimp only [IconIso.ofEq, IconIso.refl, IconIso.whiskerLeft, Strict2Functor.toLax]
        exact heq_of_eq (F.map2_id (A.map1 u))
      exact eq_of_heq (hgen hL1)
    have hβ : ((IconIso.ofEq hL2).whiskerLeft G.toLax).toIcon.nat u = E.id2 (G.map1 (K.map1 u)) := by
      have hgen : ∀ {A B : LaxFunctor X D} (h : A = B),
          HEq (((IconIso.ofEq h).whiskerLeft G.toLax).toIcon.nat u) (E.id2 (G.map1 (B.map1 u))) := by
        intro A B h; subst h
        dsimp only [IconIso.ofEq, IconIso.refl, IconIso.whiskerLeft, Strict2Functor.toLax]
        exact heq_of_eq (G.map2_id (A.map1 u))
      exact eq_of_heq (hgen hL2)
    have hnat_vcomp : ∀ {U V W : LaxFunctor X E} (β : IconIso V W) (α : IconIso U V),
        (β.vcomp α).toIcon.nat u =
          E.vcomp (β.toIcon.nat u)
            (E.cast2 (cast1_eq_trans (congrFun α.toIcon.obj_eq x) (congrFun β.toIcon.obj_eq x)
                (congrFun α.toIcon.obj_eq y) (congrFun β.toIcon.obj_eq y) (U.map1 u)).symm rfl
              (E.cast2_obj (congrFun β.toIcon.obj_eq x) (congrFun β.toIcon.obj_eq y)
                (α.toIcon.nat u))) := by
      intro U V W β α
      cases U; cases V; cases W
      cases α with | mk aI _ _ _ => cases aI with | mk aeq _ _ _ _ =>
      cases β with | mk bI _ _ _ => cases bI with | mk beq _ _ _ _ =>
      dsimp only at aeq beq; subst aeq; subst beq; rfl
    have hnat_comm :
        (LaxFunctor.comp_assoc F.toLax (isoCommaProj1 F G).toLax L ▸
         LaxFunctor.comp_assoc G.toLax (isoCommaProj2 F G).toLax L ▸
         ((isoCommaComm F G).whiskerRight L)).toIcon.nat u = enat u := by
      have hgen : ∀ {U U' V V' : LaxFunctor X E} (hU : U = U') (hV : V = V')
          (γ : IconIso U V),
          HEq ((hU ▸ hV ▸ γ : IconIso U' V').toIcon.nat u) (γ.toIcon.nat u) := by
        intro _ _ _ _ hU hV _; subst hU; subst hV; rfl
      have h0 : (LaxFunctor.comp_assoc F.toLax (isoCommaProj1 F G).toLax L ▸
           LaxFunctor.comp_assoc G.toLax (isoCommaProj2 F G).toLax L ▸
           ((isoCommaComm F G).whiskerRight L)).toIcon.nat u =
          ((isoCommaComm F G).whiskerRight L).toIcon.nat u :=
        eq_of_heq (hgen (LaxFunctor.comp_assoc F.toLax (isoCommaProj1 F G).toLax L)
          (LaxFunctor.comp_assoc G.toLax (isoCommaProj2 F G).toLax L)
          ((isoCommaComm F G).whiskerRight L))
      exact h0.trans (iconIso_whiskerRight_nat (isoCommaComm F G) L u)
    dsimp only [isoCommaCone]
    rw [hnat_vcomp, hnat_vcomp, hα, hβ, hnat_comm]
    change E.vcomp (enat u)
        (E.cast2 rfl rfl (E.cast2_obj (h_obj x) (h_obj y) (E.id2 (F.map1 (H.map1 u))))) =
      E.vcomp (E.id2 (G.map1 (K.map1 u))) (enat u)
    rw [cast2_obj_id2, E.id2_vcomp]
    exact E.vcomp_id2 (enat u)
  · -- Part 2: 2-cell fullness and uniqueness
    intro X L₁ L₂ α β hpast
    have hobj : L₁.obj = L₂.obj := by
      funext x
      exact IsoCommaObj.ext F G (congrFun α.toIcon.obj_eq x) (congrFun β.toIcon.obj_eq x)
    cases L₁ with | mk l1obj l1map1 l1map2 l1m2id l1m2vc l1un l1comp l1cn l1lu l1ru l1as =>
    cases L₂ with | mk l2obj l2map1 l2map2 l2m2id l2m2vc l2un l2comp l2cn l2lu l2ru l2as =>
    dsimp only at hobj
    subst hobj
    cases α with | mk aIcon ainv aic aci =>
    cases aIcon with | mk aeq anat anat_nat aunit acomp =>
    cases β with | mk bIcon binv bic bci =>
    cases bIcon with | mk beq bnat bnat_nat bunit bcomp =>
    have haeq : aeq = rfl := rfl
    have hbeq : beq = rfl := rfl
    subst haeq; subst hbeq
    dsimp only [Strict2Cat.cast1, Strict2Cat.cast2, Strict2Cat.cast2_obj, isoCommaCone, LaxFunctor.comp, Strict2Functor.toLax, isoCommaProj1, isoCommaProj2] at anat anat_nat aunit acomp ainv aic aci bnat bnat_nat bunit bcomp binv bic bci
    have hcomm_nat : ∀ {x y : X.Obj} (u : X.Hom x y),
        E.vcomp (G.map2 (bnat u)) (l1map1 u).iso =
          E.vcomp (l2map1 u).iso (E.cast2_obj (l1obj x).eq (l1obj y).eq (F.map2 (anat u))) := by
      intro x y u
      have hp := Icon.nat_eq_of_eq hpast u
      have hcomm1 : ∀ (L : LaxFunctor X (IsoCommaCat F G)),
          (LaxFunctor.comp_assoc F.toLax (isoCommaProj1 F G).toLax L ▸
           LaxFunctor.comp_assoc G.toLax (isoCommaProj2 F G).toLax L ▸
           ((isoCommaComm F G).whiskerRight L)).toIcon.nat u = (L.map1 u).iso := by
        intro L
        have hgen : ∀ {U U' V V' : LaxFunctor X E} (hU : U = U') (hV : V = V')
            (γ : IconIso U V),
            HEq ((hU ▸ hV ▸ γ : IconIso U' V').toIcon.nat u) (γ.toIcon.nat u) := by
          intro _ _ _ _ hU hV _; subst hU; subst hV; rfl
        have h0 : (LaxFunctor.comp_assoc F.toLax (isoCommaProj1 F G).toLax L ▸
             LaxFunctor.comp_assoc G.toLax (isoCommaProj2 F G).toLax L ▸
             ((isoCommaComm F G).whiskerRight L)).toIcon.nat u =
            ((isoCommaComm F G).whiskerRight L).toIcon.nat u :=
          eq_of_heq (hgen (LaxFunctor.comp_assoc F.toLax (isoCommaProj1 F G).toLax L)
            (LaxFunctor.comp_assoc G.toLax (isoCommaProj2 F G).toLax L)
            ((isoCommaComm F G).whiskerRight L))
        exact h0.trans (iconIso_whiskerRight_nat (isoCommaComm F G) L u)
      have hnat_vcomp : ∀ {U V W : LaxFunctor X E} (δ : IconIso V W) (γ : IconIso U V),
          (δ.vcomp γ).toIcon.nat u =
            E.vcomp (δ.toIcon.nat u)
              (E.cast2 (cast1_eq_trans (congrFun γ.toIcon.obj_eq x) (congrFun δ.toIcon.obj_eq x)
                  (congrFun γ.toIcon.obj_eq y) (congrFun δ.toIcon.obj_eq y) (U.map1 u)).symm rfl
                (E.cast2_obj (congrFun δ.toIcon.obj_eq x) (congrFun δ.toIcon.obj_eq y)
                  (γ.toIcon.nat u))) := by
        intro U V W δ γ
        cases U; cases V; cases W
        cases γ with | mk gI _ _ _ => cases gI with | mk geq _ _ _ _ =>
        cases δ with | mk dI _ _ _ => cases dI with | mk deq _ _ _ _ =>
        dsimp only at geq deq; subst geq; subst deq; rfl
      dsimp only [isoCommaCone] at hp
      rw [hnat_vcomp, hnat_vcomp, hcomm1, hcomm1] at hp
      exact hp.symm
    have hcomm_inv : ∀ {x y : X.Obj} (u : X.Hom x y),
        E.vcomp (G.map2 (binv u)) (l2map1 u).iso =
          E.vcomp (l1map1 u).iso (E.cast2_obj (l1obj x).eq (l1obj y).eq (F.map2 (ainv u))) := by
      intro x y u
      have h1 := hcomm_nat u
      calc
        E.vcomp (G.map2 (binv u)) (l2map1 u).iso
            = E.vcomp (E.vcomp (G.map2 (binv u)) (l2map1 u).iso)
                (E.id2 (E.cast1 (l1obj x).eq (l1obj y).eq (F.map1 (l2map1 u).u))) :=
              (E.vcomp_id2 _).symm
        _ = E.vcomp (E.vcomp (G.map2 (binv u)) (l2map1 u).iso)
              (E.cast2_obj (l1obj x).eq (l1obj y).eq (F.map2 (C.vcomp (anat u) (ainv u)))) := by
              rw [aci u, F.map2_id, cast2_obj_id2]
        _ = E.vcomp (G.map2 (binv u))
              (E.vcomp (E.vcomp (l2map1 u).iso
                (E.cast2_obj (l1obj x).eq (l1obj y).eq (F.map2 (anat u))))
                (E.cast2_obj (l1obj x).eq (l1obj y).eq (F.map2 (ainv u)))) := by
              rw [F.map2_vcomp, cast2_obj_vcomp, E.vcomp_assoc, E.vcomp_assoc]
        _ = E.vcomp (G.map2 (binv u))
              (E.vcomp (E.vcomp (G.map2 (bnat u)) (l1map1 u).iso)
                (E.cast2_obj (l1obj x).eq (l1obj y).eq (F.map2 (ainv u)))) := by
              rw [← h1]
        _ = E.vcomp (E.vcomp (G.map2 (binv u)) (G.map2 (bnat u)))
              (E.vcomp (l1map1 u).iso
                (E.cast2_obj (l1obj x).eq (l1obj y).eq (F.map2 (ainv u)))) := by
              rw [E.vcomp_assoc, ← E.vcomp_assoc (G.map2 (binv u))]
        _ = E.vcomp (l1map1 u).iso
              (E.cast2_obj (l1obj x).eq (l1obj y).eq (F.map2 (ainv u))) := by
              rw [← G.map2_vcomp, bic u, G.map2_id, E.id2_vcomp]
    let θ : IconIso
        { obj := l1obj, map1 := l1map1, map2 := l1map2, map2_id := l1m2id,
          map2_vcomp := l1m2vc, unitor := l1un, compositor := l1comp,
          compositor_natural := l1cn, left_unit := l1lu, right_unit := l1ru, assoc := l1as }
        { obj := l1obj, map1 := l2map1, map2 := l2map2, map2_id := l2m2id,
          map2_vcomp := l2m2vc, unitor := l2un, compositor := l2comp,
          compositor_natural := l2cn, left_unit := l2lu, right_unit := l2ru, assoc := l2as } := {
      toIcon := {
        obj_eq := rfl
        nat := fun u => ⟨anat u, bnat u, hcomm_nat u⟩
        naturality := fun γ => IsoCommaTwo.ext F G (anat_nat γ) (bnat_nat γ)
        unit_compat := fun x =>
          IsoCommaTwo.ext F G
            ((congrArg (C.vcomp (anat (X.id1 x))) (C.vcomp_id2 (l1un x).σ)).symm.trans
              ((aunit x).trans (C.vcomp_id2 (l2un x).σ)))
            ((congrArg (D.vcomp (bnat (X.id1 x))) (D.vcomp_id2 (l1un x).τ)).symm.trans
              ((bunit x).trans (D.vcomp_id2 (l2un x).τ)))
        comp_compat := fun g f =>
          IsoCommaTwo.ext F G
            ((congrArg (C.vcomp (anat (X.comp1 g f))) (C.vcomp_id2 (l1comp g f).σ)).symm.trans
              ((acomp g f).trans (congrArg (fun t => C.vcomp t (C.hcomp (anat g) (anat f))) (C.vcomp_id2 (l2comp g f).σ))))
            ((congrArg (D.vcomp (bnat (X.comp1 g f))) (D.vcomp_id2 (l1comp g f).τ)).symm.trans
              ((bcomp g f).trans (congrArg (fun t => D.vcomp t (D.hcomp (bnat g) (bnat f))) (D.vcomp_id2 (l2comp g f).τ))))
      }
      inv_nat := fun u => ⟨ainv u, binv u, hcomm_inv u⟩
      inv_comp := fun u => IsoCommaTwo.ext F G (aic u) (bic u)
      comp_inv := fun u => IsoCommaTwo.ext F G (aci u) (bci u)
    }
    refine ⟨θ, ⟨?_, ?_⟩, ?_⟩
    · apply Icon.ext; intro x y u; rfl
    · apply Icon.ext; intro x y u; rfl
    · intro θ' h1 h2
      apply Icon.ext
      intro x y u
      have hσ : (θ'.toIcon.nat u).σ = anat u := Icon.nat_eq_of_eq h1 u
      have hτ : (θ'.toIcon.nat u).τ = bnat u := Icon.nat_eq_of_eq h2 u
      cases θ' with | mk tI _ _ _ =>
      cases tI with | mk teq tnat _ _ _ =>
      have hteq : teq = rfl := rfl
      subst hteq
      exact IsoCommaTwo.ext F G hσ hτ

end IsoComma

end OMA.S_mo_254370

theorem OMA.solution : type_of% @OMA.S_mo_254370.main := by
  open OMA.S_mo_254370 in
  refine ⟨⟨CCat, DCat, ECat, FLax, GLax, FLax_not_pseudo, GLax_is_pseudo,
    no_bipullback_counterexample, no_strict_pullback_counterexample⟩,
    fun C D E F G => ⟨isoCommaCone F G, isoComma_isBipullback F G⟩⟩
