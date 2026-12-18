import OMAStatements.S_mo_402258

/-
Crux: ∀ (k : HomFlavor) (C : Strict2Cat),
  Nonempty (Strict2Functor (Square2Cat k) C ≃ SquareData k C).
Restriction reads the boundary edges and filler. Extension interprets the diagonal
paths and their 2-cells. The maps are inverse to each other.
-/

namespace OMA.S_mo_402258
open SqObj

private structure Generators (k : HomFlavor) (C : Strict2Cat) where
  O : SqObj → C.Obj
  f : C.Hom1 (O v00) (O v01)
  u : C.Hom1 (O v00) (O v10)
  v : C.Hom1 (O v01) (O v11)
  g : C.Hom1 (O v10) (O v11)
  fill : SquareFiller k C (C.comp1 g u) (C.comp1 v f)

private def low (k : HomFlavor) : SqHom1 k v00 v11 :=
  sqComp1 k (b := v10) PUnit.unit PUnit.unit

private def high (k : HomFlavor) : SqHom1 k v00 v11 :=
  sqComp1 k (b := v01) PUnit.unit PUnit.unit

private def Generators.p {k C} (s : Generators k C) := C.comp1 s.g s.u
private def Generators.q {k C} (s : Generators k C) := C.comp1 s.v s.f

private def boolPath {k C} (s : Generators k C) : Bool → C.Hom1 (s.O v00) (s.O v11)
  | false => s.p
  | true => s.q

private def diagonal {C} : ∀ {k}, (s : Generators k C) →
    SqHom1 k v00 v11 → C.Hom1 (s.O v00) (s.O v11)
  | .cartesian, s, _ => s.p
  | .funny, s, x => boolPath s x
  | .pseudoGray, s, x => boolPath s x
  | .laxGray, s, x => boolPath s x
  | .oplaxGray, s, x => boolPath s x

private def extend1 {k C} (s : Generators k C) : ∀ {a b}, SqHom1 k a b → C.Hom1 (s.O a) (s.O b)
  | v00, v00, _ => C.id1 (s.O v00)
  | v00, v01, _ => s.f
  | v00, v10, _ => s.u
  | v00, v11, x => diagonal s x
  | v01, v00, x => PEmpty.elim x
  | v01, v01, _ => C.id1 (s.O v01)
  | v01, v10, x => PEmpty.elim x
  | v01, v11, _ => s.v
  | v10, v00, x => PEmpty.elim x
  | v10, v01, x => PEmpty.elim x
  | v10, v10, _ => C.id1 (s.O v10)
  | v10, v11, _ => s.g
  | v11, v00, x => PEmpty.elim x
  | v11, v01, x => PEmpty.elim x
  | v11, v10, x => PEmpty.elim x
  | v11, v11, _ => C.id1 (s.O v11)

private theorem noLax (α : SqHom2 .laxGray (a := v00) (b := v11) true false) : False := by
  have h : true = false ∨ false = true := α.down
  simp at h

private theorem noOplax (α : SqHom2 .oplaxGray (a := v00) (b := v11) false true) : False := by
  have h : false = true ∨ true = false := α.down
  simp at h

private def diagonal2 {k C} (s : Generators k C) {p q : SqHom1 k v00 v11}
    (α : SqHom2 k p q) : C.Hom2 (diagonal s p) (diagonal s q) := by
  cases k with
  | cartesian => exact C.id2 s.p
  | funny =>
    have e : p = q := α.down
    cases e
    exact C.id2 (diagonal s p)
  | pseudoGray =>
    cases p <;> cases q
    · exact C.id2 s.p
    · exact s.fill.fwd
    · exact s.fill.bwd
    · exact C.id2 s.q
  | laxGray =>
    cases p <;> cases q
    · exact C.id2 s.p
    · exact s.fill
    · exact (noLax α).elim
    · exact C.id2 s.q
  | oplaxGray =>
    cases p <;> cases q
    · exact C.id2 s.p
    · exact (noOplax α).elim
    · exact s.fill
    · exact C.id2 s.q

private def extend2 {k C} (s : Generators k C) {a b : SqObj} {f g : SqHom1 k a b}
    (α : SqHom2 k f g) : C.Hom2 (extend1 s f) (extend1 s g) := by
  cases a <;> cases b <;> first
  | exact C.id2 (extend1 s f)
  | exact PEmpty.elim f
  | exact diagonal2 s α

private theorem extendId1 {k C} (s : Generators k C) (a : SqObj) :
    extend1 s (sqId1 k a) = C.id1 (s.O a) := by
  cases a <;> rfl

private theorem extendComp1 {k C} (s : Generators k C) {a b c : SqObj}
    (g : SqHom1 k b c) (f : SqHom1 k a b) :
    extend1 s (sqComp1 k g f) = C.comp1 (extend1 s g) (extend1 s f) := by
  cases a <;> cases b <;> try exact PEmpty.elim f
  all_goals cases c <;> first
    | exact PEmpty.elim g
    | exact (C.comp1_id_left _).symm
    | exact (C.comp1_id_right _).symm
    | cases k <;> first | rfl | exact s.fill.down

private theorem extendId2 {k C} (s : Generators k C) {a b : SqObj} (f : SqHom1 k a b) :
    extend2 s (sqId2 k f) = C.id2 (extend1 s f) := by
  cases a <;> cases b <;> first
  | rfl
  | exact PEmpty.elim f
  | cases k <;> first | rfl | (cases f <;> rfl)

private theorem extendVcomp {k C} (s : Generators k C) {a b : SqObj}
    {f g h : SqHom1 k a b} (β : SqHom2 k g h) (α : SqHom2 k f g) :
    extend2 s (sqVcomp k β α) = C.vcomp (extend2 s β) (extend2 s α) := by
  cases a <;> cases b <;> try exact PEmpty.elim f
  all_goals try exact (C.vcomp_id_left _).symm
  cases k with
  | cartesian => exact (C.vcomp_id_left _).symm
  | funny =>
    have e : f = g := α.down
    have e' : g = h := β.down
    subst g
    subst h
    exact (C.vcomp_id_left _).symm
  | pseudoGray =>
    cases f <;> cases g <;> cases h <;> first
    | exact (C.vcomp_id_left _).symm
    | exact (C.vcomp_id_right _).symm
    | exact s.fill.bwd_fwd.symm
    | exact s.fill.fwd_bwd.symm
  | laxGray =>
    cases f <;> cases g <;> cases h <;> first
    | exact (noLax α).elim
    | exact (noLax β).elim
    | exact (C.vcomp_id_left _).symm
    | exact (C.vcomp_id_right _).symm
  | oplaxGray =>
    cases f <;> cases g <;> cases h <;> first
    | exact (noOplax α).elim
    | exact (noOplax β).elim
    | exact (C.vcomp_id_left _).symm
    | exact (C.vcomp_id_right _).symm

private theorem cast2_flip {C : Strict2Cat} {a b : C.Obj} {p q p' q' : C.Hom1 a b}
    (e : p = p') (f : q = q') {α : C.Hom2 p q} {β : C.Hom2 p' q'} :
    cast2 C e f α = β ↔ α = cast2 C e.symm f.symm β := by
  cases e
  cases f
  rfl

private theorem castHorizontalIds {C : Strict2Cat} {a b c : C.Obj}
    {f : C.Hom1 a b} {g : C.Hom1 b c} {p : C.Hom1 a c}
    (e e' : p = C.comp1 g f) :
    cast2 C e e' (C.id2 p) = C.hcomp (C.id2 g) (C.id2 f) := by
  cases e
  exact (C.hcomp_id2 g f).symm

private theorem castHorizontalLeftId {C : Strict2Cat} {a b : C.Obj}
    {f g : C.Hom1 a b} (α : C.Hom2 f g)
    (e : f = C.comp1 (C.id1 b) f) (e' : g = C.comp1 (C.id1 b) g) :
    cast2 C e e' α = C.hcomp (C.id2 (C.id1 b)) α :=
  (cast2_flip e e').2 (C.hcomp_id1_left α).symm

private theorem castHorizontalRightId {C : Strict2Cat} {a b : C.Obj}
    {f g : C.Hom1 a b} (α : C.Hom2 f g)
    (e : f = C.comp1 f (C.id1 a)) (e' : g = C.comp1 g (C.id1 a)) :
    cast2 C e e' α = C.hcomp α (C.id2 (C.id1 a)) :=
  (cast2_flip e e').2 (C.hcomp_id1_right α).symm

private theorem extendHcomp {k C} (s : Generators k C) {a b c : SqObj}
    {f₁ f₂ : SqHom1 k a b} {g₁ g₂ : SqHom1 k b c} (β : SqHom2 k g₁ g₂) (α : SqHom2 k f₁ f₂) :
    cast2 C (extendComp1 s g₁ f₁) (extendComp1 s g₂ f₂) (extend2 s (sqHcomp k β α)) =
      C.hcomp (extend2 s β) (extend2 s α) := by
  cases a <;> cases b <;> try exact PEmpty.elim f₁
  all_goals cases c <;> first
    | exact PEmpty.elim g₁
    | exact castHorizontalIds _ _
    | exact castHorizontalLeftId _ _ _
    | exact castHorizontalRightId _ _ _
    | cases k <;> exact castHorizontalIds _ _

private def extend {k C} (s : Generators k C) : Strict2Functor (Square2Cat k) C where
  onObj := s.O
  onHom1 := extend1 s
  onHom2 := extend2 s
  map_id1 := extendId1 s
  map_comp1 := extendComp1 s
  map_id2 := extendId2 s
  map_vcomp := extendVcomp s
  map_hcomp := extendHcomp s

private theorem lowImage {k C} (F : Strict2Functor (Square2Cat k) C) :
    F.onHom1 (A := v00) (B := v11) (low k) = C.comp1 (F.onHom1 (A := v10) (B := v11) PUnit.unit)
      (F.onHom1 (A := v00) (B := v10) PUnit.unit) :=
  F.map_comp1 (A := v00) (B := v10) (C := v11) PUnit.unit PUnit.unit

private theorem highImage {k C} (F : Strict2Functor (Square2Cat k) C) :
    F.onHom1 (A := v00) (B := v11) (high k) = C.comp1 (F.onHom1 (A := v01) (B := v11) PUnit.unit)
      (F.onHom1 (A := v00) (B := v01) PUnit.unit) :=
  F.map_comp1 (A := v00) (B := v01) (C := v11) PUnit.unit PUnit.unit

private def imageIso {K C} (F : Strict2Functor K C) {a b : K.Obj} {p q : K.Hom1 a b}
    (i : Iso2Cell K p q) {p' q' : C.Hom1 (F.onObj a) (F.onObj b)}
    (e : F.onHom1 p = p') (f : F.onHom1 q = q') : Iso2Cell C p' q' where
  fwd := cast2 C e f (F.onHom2 i.fwd)
  bwd := cast2 C f e (F.onHom2 i.bwd)
  bwd_fwd := by
    cases e
    cases f
    change C.vcomp (F.onHom2 i.bwd) (F.onHom2 i.fwd) = C.id2 (F.onHom1 p)
    rw [← F.map_vcomp, i.bwd_fwd, F.map_id2]
  fwd_bwd := by
    cases e
    cases f
    change C.vcomp (F.onHom2 i.fwd) (F.onHom2 i.bwd) = C.id2 (F.onHom1 q)
    rw [← F.map_vcomp, i.fwd_bwd, F.map_id2]

private def pseudoCell : Iso2Cell (Square2Cat .pseudoGray) (A := v00) (B := v11)
    (low .pseudoGray) (high .pseudoGray) :=
  ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

private def laxCell : SqHom2 .laxGray (low .laxGray) (high .laxGray) := ⟨Or.inl rfl⟩

private def oplaxCell : SqHom2 .oplaxGray (high .oplaxGray) (low .oplaxGray) := ⟨Or.inl rfl⟩

private def restrict {C} {k} (F : Strict2Functor (Square2Cat k) C) : Generators k C where
  O := F.onObj
  f := F.onHom1 (A := v00) (B := v01) PUnit.unit
  u := F.onHom1 (A := v00) (B := v10) PUnit.unit
  v := F.onHom1 (A := v01) (B := v11) PUnit.unit
  g := F.onHom1 (A := v10) (B := v11) PUnit.unit
  fill := by
    cases k with
    | cartesian => exact ⟨(lowImage F).symm.trans (highImage F)⟩
    | funny => exact PUnit.unit
    | pseudoGray => exact imageIso F pseudoCell (lowImage F) (highImage F)
    | laxGray => exact cast2 C (lowImage F) (highImage F) (F.onHom2 laxCell)
    | oplaxGray => exact cast2 C (highImage F) (lowImage F) (F.onHom2 oplaxCell)

private theorem restrict_extend {k C} (s : Generators k C) : restrict (extend s) = s := by
  cases s with
  | mk O f u v g fill =>
    apply congrArg (Generators.mk O f u v g)
    cases k
    · exact Subsingleton.elim (α := PLift (C.comp1 g u = C.comp1 v f)) _ _
    · exact Subsingleton.elim (α := PUnit.{1}) _ _
    · cases fill
      rfl
    · rfl
    · rfl

private theorem functorExt {K C} {F G : Strict2Functor K C}
    (obj : F.onObj = G.onObj)
    (hom1 : ∀ {a b : K.Obj} (f : K.Hom1 a b), HEq (F.onHom1 f) (G.onHom1 f))
    (hom2 : ∀ {a b : K.Obj} {f g : K.Hom1 a b} (α : K.Hom2 f g),
      HEq (F.onHom2 α) (G.onHom2 α)) : F = G := by
  cases F with
  | mk FO F1 F2 =>
    cases G with
    | mk GO G1 G2 =>
      change FO = GO at obj
      subst GO
      have e₁ : @F1 = @G1 := by
        funext a b f
        exact eq_of_heq (hom1 f)
      subst G1
      have e₂ : @F2 = @G2 := by
        funext a b f g α
        exact eq_of_heq (hom2 α)
      subst G2
      rfl

private theorem recover1 {k C} (F : Strict2Functor (Square2Cat k) C)
    {a b : SqObj} (f : SqHom1 k a b) : extend1 (restrict F) f = F.onHom1 f := by
  cases a <;> cases b <;> try exact PEmpty.elim f
  all_goals try (cases f; first | rfl | exact (F.map_id1 _).symm)
  cases k <;> cases f <;> first | exact (lowImage F).symm | exact (highImage F).symm

private theorem sqHom2Subsingleton {k : HomFlavor} {a b : SqObj} (f g : SqHom1 k a b) :
    Subsingleton (SqHom2 k f g) := by
  cases a <;> cases b <;> first
  | exact PEmpty.elim f
  | exact (inferInstance : Subsingleton PUnit.{1})
  | cases k <;> unfold SqHom2 <;> infer_instance

private theorem cast2_heq {C : Strict2Cat} {a b : C.Obj} {p q p' q' : C.Hom1 a b}
    (e : p = p') (f : q = q') (α : C.Hom2 p q) : HEq (cast2 C e f α) α := by
  cases e
  cases f
  rfl

private theorem recover2 {k C} (F : Strict2Functor (Square2Cat k) C)
    {a b : SqObj} {f g : SqHom1 k a b} (α : SqHom2 k f g) :
    HEq (extend2 (restrict F) α) (F.onHom2 α) := by
  have idCase (e : f = g) : HEq (extend2 (restrict F) α) (F.onHom2 α) := by
    subst g
    have hα : α = sqId2 k f := (sqHom2Subsingleton f f).elim _ _
    subst α
    rw [extendId2]
    have h := F.map_id2 f
    change F.onHom2 (sqId2 k f) = C.id2 (F.onHom1 f) at h
    rw [h, recover1 F f]
    rfl
  cases a <;> cases b <;> try exact PEmpty.elim f
  all_goals try exact idCase (Subsingleton.elim (α := PUnit) f g)
  cases k with
  | cartesian => exact idCase (Subsingleton.elim (α := PUnit) f g)
  | funny => exact idCase α.down
  | pseudoGray =>
    cases f <;> cases g
    · exact idCase rfl
    · have h : α = pseudoCell.fwd := (sqHom2Subsingleton _ _).elim _ _
      subst α
      exact cast2_heq (lowImage F) (highImage F) (F.onHom2 pseudoCell.fwd)
    · have h : α = pseudoCell.bwd := (sqHom2Subsingleton _ _).elim _ _
      subst α
      exact cast2_heq (highImage F) (lowImage F) (F.onHom2 pseudoCell.bwd)
    · exact idCase rfl
  | laxGray =>
    cases f <;> cases g
    · exact idCase rfl
    · have h : α = laxCell := (sqHom2Subsingleton _ _).elim _ _
      subst α
      exact cast2_heq (lowImage F) (highImage F) (F.onHom2 laxCell)
    · exact (noLax α).elim
    · exact idCase rfl
  | oplaxGray =>
    cases f <;> cases g
    · exact idCase rfl
    · exact (noOplax α).elim
    · have h : α = oplaxCell := (sqHom2Subsingleton _ _).elim _ _
      subst α
      exact cast2_heq (highImage F) (lowImage F) (F.onHom2 oplaxCell)
    · exact idCase rfl

private theorem extend_restrict {k C} (F : Strict2Functor (Square2Cat k) C) : extend (restrict F) = F := by
  apply functorExt (F := extend (restrict F)) (G := F) rfl
  · intro a b f
    exact heq_of_eq (recover1 F f)
  · intro a b f g α
    exact recover2 F α

private theorem generatorsExt {k C} {s t : Generators k C} (obj : s.O = t.O)
    (f : HEq s.f t.f) (u : HEq s.u t.u) (v : HEq s.v t.v) (g : HEq s.g t.g)
    (fill : HEq s.fill t.fill) : s = t := by
  cases s with
  | mk sO sf su sv sg sx =>
    cases t with
    | mk tO tf tu tv tg tx =>
      change sO = tO at obj
      subst tO
      have ef : sf = tf := eq_of_heq f
      have eu : su = tu := eq_of_heq u
      have ev : sv = tv := eq_of_heq v
      have eg : sg = tg := eq_of_heq g
      subst tf tu tv tg
      have ex : sx = tx := eq_of_heq fill
      subst tx
      rfl

private def generatorsEquiv (k : HomFlavor) (C : Strict2Cat) : Generators k C ≃ SquareData k C where
  toFun s := ⟨s.O v00, s.O v01, s.O v10, s.O v11, s.f, s.u, s.v, s.g, s.fill⟩
  invFun s := ⟨fun a => match a with
    | v00 => s.c00
    | v01 => s.c01
    | v10 => s.c10
    | v11 => s.c11, s.f, s.u, s.v, s.g, s.fill⟩
  left_inv s := by
    apply generatorsExt
    · funext a
      cases a <;> rfl
    all_goals rfl
  right_inv _ := rfl

private def representingEquiv (k : HomFlavor) (C : Strict2Cat) :
    Strict2Functor (Square2Cat k) C ≃ SquareData k C :=
  (Equiv.mk restrict extend extend_restrict restrict_extend).trans (generatorsEquiv k C)

private def transposeSquare {C : Strict2Cat} : SquareData .laxGray C ≃ SquareData .oplaxGray C where
  toFun s := ⟨s.c00, s.c10, s.c01, s.c11, s.u, s.f, s.g, s.v, s.fill⟩
  invFun s := ⟨s.c00, s.c10, s.c01, s.c11, s.u, s.f, s.g, s.v, s.fill⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def swapSquare (k : HomFlavor) (C : Strict2Cat) : SquareData k C ≃ SquareData (swapFlavor k) C := by
  cases k
  · exact Equiv.refl _
  · exact Equiv.refl _
  · exact Equiv.refl _
  · exact transposeSquare
  · exact transposeSquare.symm

private def boundaryFiller {k l} (F : Strict2Functor (Square2Cat k) (Square2Cat l))
    (h : ∀ a : SqObj, F.onObj a = a) :
    SquareFiller k (Square2Cat l) (A := v00) (B := v11) (low l) (high l) := by
  have fromGenerators (s : Generators k (Square2Cat l)) (e : s.O = id) :
      SquareFiller k (Square2Cat l) (A := v00) (B := v11) (low l) (high l) := by
    cases s with
    | mk O f u v g fill =>
      change O = id at e
      subst O
      cases f
      cases u
      cases v
      cases g
      exact fill
  exact fromGenerators (restrict F) (funext h)

private theorem boundaryFlavor {k l : HomFlavor} (B : BoundarySquareBiMap k l) : k = l := by
  let x := boundaryFiller B.toFun B.to_onObj
  let y := boundaryFiller B.invFun B.inv_onObj
  cases k <;> cases l <;> first
  | rfl
  | exact False.elim (Bool.noConfusion x.down)
  | exact False.elim (Bool.noConfusion y.down)
  | exact False.elim (Bool.noConfusion x.fwd.down)
  | exact False.elim (Bool.noConfusion y.fwd.down)
  | exact False.elim (noLax x)
  | exact False.elim (noLax y)
  | exact False.elim (noOplax x)
  | exact False.elim (noOplax y)
  | exact False.elim (noLax x.bwd)
  | exact False.elim (noLax y.bwd)
  | exact False.elim (noOplax x.fwd)
  | exact False.elim (noOplax y.fwd)

private def reFill {k l C} (e : ∀ {a b : C.Obj} (p q : C.Hom1 a b),
    SquareFiller k C p q ≃ SquareFiller l C p q) : SquareData k C ≃ SquareData l C where
  toFun s := ⟨s.c00, s.c01, s.c10, s.c11, s.f, s.u, s.v, s.g, (e _ _) s.fill⟩
  invFun s := ⟨s.c00, s.c01, s.c10, s.c11, s.f, s.u, s.v, s.g, (e _ _).symm s.fill⟩
  left_inv s := congrArg (SquareData.mk s.c00 s.c01 s.c10 s.c11 s.f s.u s.v s.g) ((e _ _).left_inv s.fill)
  right_inv s := congrArg (SquareData.mk s.c00 s.c01 s.c10 s.c11 s.f s.u s.v s.g) ((e _ _).right_inv s.fill)

private def discreteLax {C} (d : IsLocallyDiscrete C) {a b : C.Obj} (p q : C.Hom1 a b) :
    SquareFiller .laxGray C p q ≃ SquareFiller .cartesian C p q where
  toFun α := ⟨d.1 α⟩
  invFun e := e.down ▸ C.id2 p
  left_inv α := by
    have h : p = q := d.1 α
    subst q
    exact (d.2 α).symm
  right_inv _ := Subsingleton.elim (α := PLift (p = q)) _ _

private def discreteOplax {C} (d : IsLocallyDiscrete C) {a b : C.Obj} (p q : C.Hom1 a b) :
    SquareFiller .oplaxGray C p q ≃ SquareFiller .cartesian C p q where
  toFun α := ⟨(d.1 α).symm⟩
  invFun e := e.down ▸ C.id2 p
  left_inv α := by
    have h : p = q := (d.1 α).symm
    subst q
    exact (d.2 α).symm
  right_inv _ := Subsingleton.elim (α := PLift (p = q)) _ _

private def discretePseudo {C} (d : IsLocallyDiscrete C) {a b : C.Obj} (p q : C.Hom1 a b) :
    SquareFiller .pseudoGray C p q ≃ SquareFiller .cartesian C p q where
  toFun α := ⟨d.1 α.fwd⟩
  invFun e := by
    have h : p = q := e.down
    subst q
    exact ⟨C.id2 p, C.id2 p, C.vcomp_id_left _, C.vcomp_id_left _⟩
  left_inv α := by
    have h : p = q := d.1 α.fwd
    subst q
    change Iso2Cell C p p at α
    cases α with
    | mk fwd bwd =>
      have h₁ := d.2 fwd
      have h₂ := d.2 bwd
      subst fwd bwd
      rfl
  right_inv _ := Subsingleton.elim (α := PLift (p = q)) _ _

private theorem funnyDiscrete : IsLocallyDiscrete (Square2Cat .funny) := by
  constructor
  · intro a b f g α
    cases a <;> cases b <;> first
    | exact PEmpty.elim f
    | exact Subsingleton.elim (α := PUnit) f g
    | exact α.down
  · intro a b f α
    exact (sqHom2Subsingleton (k := .funny) (a := a) (b := b) f f).elim _ _

private theorem laxNotDiscrete : ¬ IsLocallyDiscrete (Square2Cat .laxGray) := by
  intro d
  have e : false = true := d.1 (A := v00) (B := v11) (f := false) (g := true) laxCell
  exact Bool.noConfusion e

private def laxSquare : SquareData .laxGray (Square2Cat .laxGray) :=
  ⟨v00, v01, v10, v11, PUnit.unit, PUnit.unit, PUnit.unit, PUnit.unit, laxCell⟩

private def funnySquare : SquareData .funny (Square2Cat .funny) :=
  ⟨v00, v01, v10, v11, PUnit.unit, PUnit.unit, PUnit.unit, PUnit.unit, PUnit.unit⟩

end OMA.S_mo_402258

open OMA.S_mo_402258 in
theorem OMA.solution : type_of% @OMA.S_mo_402258.main := by
  refine ⟨fun k C => ⟨representingEquiv k C⟩, fun k C => ⟨swapSquare k C⟩, ?_, ?_, ?_, ?_⟩
  · intro k l h
    exact h.elim boundaryFlavor
  · intro C d
    exact ⟨⟨reFill (discreteLax d)⟩, ⟨reFill (discreteOplax d)⟩, ⟨reFill (discretePseudo d)⟩⟩
  · exact ⟨laxNotDiscrete, laxSquare, ⟨noLax⟩⟩
  · refine ⟨funnyDiscrete, funnySquare, ⟨?_⟩⟩
    intro α
    have e : false = true := α.down
    exact Bool.noConfusion e
