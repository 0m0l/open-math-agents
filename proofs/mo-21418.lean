import OMAStatements.S_mo_21418

namespace OMA.P_mo_21418

open OMA.S_mo_21418

/-! ### Part 1: StrictFunctor Extensionality and HEq Helpers -/

private theorem strictFunctor_ext {A B : Bicat} {F G : StrictFunctor A B}
    (hobj : ∀ x, F.obj x = G.obj x)
    (hmap1 : ∀ {x y : A.Ob} (f : A.Hom x y), HEq (F.map1 f) (G.map1 f))
    (hmap2 : ∀ {x y : A.Ob} {f g : A.Hom x y} (α : A.Cell f g), HEq (F.map2 α) (G.map2 α)) :
    F = G := by
  cases F with
  | mk objF map1F map2F _ _ _ _ _ _ _ _ =>
  cases G with
  | mk objG map1G map2G _ _ _ _ _ _ _ _ =>
  have hobj' : objF = objG := funext hobj
  subst hobj'
  have hmap1' : @map1F = @map1G := by
    funext x y f
    exact eq_of_heq (hmap1 f)
  subst hmap1'
  have hmap2' : @map2F = @map2G := by
    funext x y f g α
    exact eq_of_heq (hmap2 α)
  subst hmap2'
  rfl

private theorem compStrict_id_left {A B : Bicat} (F : StrictFunctor A B) :
    compStrict (idStrict B) F = F :=
  strictFunctor_ext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

private theorem heq_vid {C : Bicat} {x y : C.Ob} {f g : C.Hom x y} (h : f = g) :
    HEq (C.vid f) (C.vid g) := by
  subst h; exact HEq.rfl

private theorem heq_vcomp {C : Bicat} {x y : C.Ob}
    {f1 f2 g1 g2 h1 h2 : C.Hom x y}
    {β1 : C.Cell g1 h1} {β2 : C.Cell g2 h2}
    {α1 : C.Cell f1 g1} {α2 : C.Cell f2 g2}
    (hf : f1 = f2) (hg : g1 = g2) (hh : h1 = h2)
    (hβ : HEq β1 β2) (hα : HEq α1 α2) :
    HEq (C.vcomp β1 α1) (C.vcomp β2 α2) := by
  subst hf; subst hg; subst hh; cases hβ; cases hα; exact HEq.rfl

private theorem heq_hcomp2 {C : Bicat} {x y z : C.Ob}
    {g1 g1' g2 g2' : C.Hom y z} {f1 f1' f2 f2' : C.Hom x y}
    {β1 : C.Cell g1 g1'} {β2 : C.Cell g2 g2'}
    {α1 : C.Cell f1 f1'} {α2 : C.Cell f2 f2'}
    (hg : g1 = g2) (hg' : g1' = g2') (hf : f1 = f2) (hf' : f1' = f2')
    (hβ : HEq β1 β2) (hα : HEq α1 α2) :
    HEq (C.hcomp2 β1 α1) (C.hcomp2 β2 α2) := by
  subst hg; subst hg'; subst hf; subst hf'; cases hβ; cases hα; exact HEq.rfl

private theorem vcomp_eq_left {C : Bicat} {x y : C.Ob} {f g g' : C.Hom x y}
    (hg : g = g') (φ : C.Cell g g') (hφ : HEq φ (C.vid g')) (α : C.Cell f g) :
    HEq (C.vcomp φ α) α := by
  subst hg; rw [eq_of_heq hφ, C.vid_vcomp]

private theorem vcomp_eq_right {C : Bicat} {x y : C.Ob} {f f' g : C.Hom x y}
    (hf : f = f') (φ : C.Cell f f') (hφ : HEq φ (C.vid f')) (α : C.Cell f' g) :
    HEq (C.vcomp α φ) α := by
  subst hf; rw [eq_of_heq hφ, C.vcomp_vid]

private theorem strict_hcomp2_assoc {C : Bicat} (hC : IsStrict2Cat C)
    {w x y z : C.Ob} {h h' : C.Hom y z} {g g' : C.Hom x y} {f f' : C.Hom w x}
    (γ : C.Cell h h') (β : C.Cell g g') (α : C.Cell f f') :
    HEq (C.hcomp2 (C.hcomp2 γ β) α) (C.hcomp2 γ (C.hcomp2 β α)) := by
  rcases hC with ⟨hassoc, _, _, hassoc2, _, _⟩
  have hL := vcomp_eq_left (hassoc h' g' f') (C.assoc h' g' f').hom (hassoc2 h' g' f')
    (C.hcomp2 (C.hcomp2 γ β) α)
  have hR := vcomp_eq_right (hassoc h g f) (C.assoc h g f).hom (hassoc2 h g f)
    (C.hcomp2 γ (C.hcomp2 β α))
  exact HEq.trans hL.symm (HEq.trans (heq_of_eq (C.assoc_nat γ β α)) hR)

private theorem strict_hcomp2_lunit {C : Bicat} (hC : IsStrict2Cat C)
    {x y : C.Ob} {f f' : C.Hom x y} (α : C.Cell f f') :
    HEq (C.hcomp2 (C.vid (C.id1 y)) α) α := by
  rcases hC with ⟨_, hlunit, _, _, hlunit2, _⟩
  have hL := vcomp_eq_left (hlunit f') (C.lunit f').hom (hlunit2 f') (C.hcomp2 (C.vid (C.id1 y)) α)
  have hR := vcomp_eq_right (hlunit f) (C.lunit f).hom (hlunit2 f) α
  exact HEq.trans hL.symm (HEq.trans (heq_of_eq (C.lunit_nat α)) hR)

private theorem strict_hcomp2_runit {C : Bicat} (hC : IsStrict2Cat C)
    {x y : C.Ob} {f f' : C.Hom x y} (α : C.Cell f f') :
    HEq (C.hcomp2 α (C.vid (C.id1 x))) α := by
  rcases hC with ⟨_, _, hrunit, _, _, hrunit2⟩
  have hL := vcomp_eq_left (hrunit f') (C.runit f').hom (hrunit2 f') (C.hcomp2 α (C.vid (C.id1 x)))
  have hR := vcomp_eq_right (hrunit f) (C.runit f).hom (hrunit2 f) α
  exact HEq.trans hL.symm (HEq.trans (heq_of_eq (C.runit_nat α)) hR)

/-! ### Part 2: Non-Strict Binary-Tree Bicategory and Obstruction Lemma -/

private inductive Tree : Type
  | unit : Tree
  | leaf : Tree
  | node : Tree → Tree → Tree

private def treeMul : Tree → Tree → Tree
  | .unit, t => t
  | t, .unit => t
  | t1, t2   => .node t1 t2

private def treeBicat : Bicat where
  Ob := Unit
  Hom := fun _ _ => Tree
  Cell := fun _ _ => Unit
  vid := fun _ => ()
  vcomp := fun _ _ => ()
  vcomp_assoc := fun _ _ _ => rfl
  vid_vcomp := fun _ => rfl
  vcomp_vid := fun _ => rfl
  id1 := fun _ => .unit
  hcomp := fun g f => treeMul g f
  hcomp2 := fun _ _ => ()
  hcomp2_vid := fun _ _ => rfl
  hcomp2_vcomp := fun _ _ _ _ => rfl
  assoc := fun _ _ _ => ⟨(), (), rfl, rfl⟩
  assoc_nat := fun _ _ _ => rfl
  lunit := fun _ => ⟨(), (), rfl, rfl⟩
  lunit_nat := fun _ => rfl
  runit := fun _ => ⟨(), (), rfl, rfl⟩
  runit_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

private def arrowToTree : ∀ {x y : Bool}, ArrowHom x y → Tree
  | _, _, .id0 => .unit
  | _, _, .id1 => .unit
  | _, _, .arr => .leaf

private def functorU : StrictFunctor (prodBicat termBicat walkArrow) treeBicat where
  obj := fun _ => ()
  map1 := fun f => arrowToTree f.2
  map2 := fun _ => ()
  map_vid := fun _ => rfl
  map_vcomp := fun _ _ => rfl
  map_id1 := fun x => by cases x with | mk x1 x2 => cases x2 <;> rfl
  map_hcomp := fun {x y z} g f => by
    cases x; cases y; cases z
    cases g with | mk g1 g2 =>
    cases f with | mk f1 f2 =>
    cases g2 <;> cases f2 <;> rfl
  map_hcomp2 := fun _ _ => HEq.rfl
  map_assoc := fun _ _ _ => HEq.rfl
  map_lunit := fun _ => HEq.rfl
  map_runit := fun _ => HEq.rfl

private def sqToTree : ∀ {x1 y1 x2 y2 : Bool}, ArrowHom x1 y1 → ArrowHom x2 y2 → Tree
  | _, _, _, _, .id0, .id0 => .unit
  | _, _, _, _, .id0, .id1 => .unit
  | _, _, _, _, .id1, .id0 => .unit
  | _, _, _, _, .id1, .id1 => .unit
  | _, _, _, _, .arr, .id0 => .leaf
  | _, _, _, _, .arr, .id1 => .leaf
  | _, _, _, _, .id0, .arr => .leaf
  | _, _, _, _, .id1, .arr => .leaf
  | _, _, _, _, .arr, .arr => .node .leaf .leaf

private def functorF : StrictFunctor (prodBicat walkArrow walkArrow) treeBicat where
  obj := fun _ => ()
  map1 := fun f => sqToTree f.1 f.2
  map2 := fun _ => ()
  map_vid := fun _ => rfl
  map_vcomp := fun _ _ => rfl
  map_id1 := fun x => by cases x with | mk x1 x2 => cases x1 <;> cases x2 <;> rfl
  map_hcomp := fun {x y z} g f => by
    cases x; cases y; cases z
    cases g with | mk g1 g2 =>
    cases f with | mk f1 f2 =>
    cases g1 <;> cases g2 <;> cases f1 <;> cases f2 <;> rfl
  map_hcomp2 := fun _ _ => HEq.rfl
  map_assoc := fun _ _ _ => HEq.rfl
  map_lunit := fun _ => HEq.rfl
  map_runit := fun _ => HEq.rfl

private theorem functorF_src :
    compStrict functorF (prodMapStrict srcInc (idStrict walkArrow)) = functorU := by
  apply strictFunctor_ext
  · intro _; rfl
  · intro x y f
    cases x; cases y; cases f with | mk f1 f2 =>
    cases f2 <;> exact HEq.rfl
  · intro _ _ _ _ _; exact HEq.rfl

private theorem functorF_tgt :
    compStrict functorF (prodMapStrict tgtInc (idStrict walkArrow)) = functorU := by
  apply strictFunctor_ext
  · intro _; rfl
  · intro x y f
    cases x; cases y; cases f with | mk f1 f2 =>
    cases f2 <;> exact HEq.rfl
  · intro _ _ _ _ _; exact HEq.rfl

private def castHomSrc {E : Bicat} {x x' y : E.Ob} (h : x = x') (p : E.Hom x y) : E.Hom x' y :=
  h ▸ p

private theorem map1_cast_src {E : Bicat}
    (ev : StrictFunctor (prodBicat E walkArrow) treeBicat)
    {x x' y : E.Ob} {b1 b2 : Bool} (h : x = x') (p : E.Hom x y) (a : ArrowHom b1 b2) :
    ev.map1 (x := (x', b1)) (y := (y, b2)) (castHomSrc h p, a) =
    ev.map1 (x := (x, b1)) (y := (y, b2)) (p, a) := by
  subst h; rfl

private theorem non_assoc_obstruction {E : Bicat} {x y z : E.Ob}
    (p0 : E.Hom x y) (p1 : E.Hom y z)
    (ev : StrictFunctor (prodBicat E walkArrow) treeBicat)
    (hp0_id : ev.map1 (x := (x, false)) (y := (y, false)) (p0, ArrowHom.id0) = Tree.leaf)
    (hp0_arr : ev.map1 (x := (x, false)) (y := (y, true)) (p0, ArrowHom.arr) = Tree.node Tree.leaf Tree.leaf)
    (hp1_id : ev.map1 (x := (y, true)) (y := (z, true)) (p1, ArrowHom.id1) = Tree.leaf)
    (hp1_arr : ev.map1 (x := (y, false)) (y := (z, true)) (p1, ArrowHom.arr) = Tree.node Tree.leaf Tree.leaf) : False := by
  have h1 : ev.map1 (x := (x, false)) (y := (z, true)) (E.hcomp p1 p0, ArrowHom.arr) =
      treeMul (ev.map1 (x := (y, true)) (y := (z, true)) (p1, ArrowHom.id1))
        (ev.map1 (x := (x, false)) (y := (y, true)) (p0, ArrowHom.arr)) :=
    ev.map_hcomp (x := (x, false)) (y := (y, true)) (z := (z, true)) (p1, ArrowHom.id1) (p0, ArrowHom.arr)
  have h2 : ev.map1 (x := (x, false)) (y := (z, true)) (E.hcomp p1 p0, ArrowHom.arr) =
      treeMul (ev.map1 (x := (y, false)) (y := (z, true)) (p1, ArrowHom.arr))
        (ev.map1 (x := (x, false)) (y := (y, false)) (p0, ArrowHom.id0)) :=
    ev.map_hcomp (x := (x, false)) (y := (y, false)) (z := (z, true)) (p1, ArrowHom.arr) (p0, ArrowHom.id0)
  rw [hp1_id, hp0_arr] at h1
  rw [hp1_arr, hp0_id] at h2
  have hcontra : Tree.node Tree.leaf (Tree.node Tree.leaf Tree.leaf) =
      Tree.node (Tree.node Tree.leaf Tree.leaf) Tree.leaf := h1.symm.trans h2
  cases hcontra

/-! ### Part 3: Failure of Cartesian Closure and Pushout Preservation in `Bicat_str` -/

private theorem no_exp_treeBicat (E : Bicat) : ¬ IsExponential walkArrow treeBicat E := by
  rintro ⟨Φ, hnat⟩
  let ev : StrictFunctor (prodBicat E walkArrow) treeBicat := (Φ E).symm (idStrict E)
  let G : StrictFunctor walkArrow E := Φ walkArrow functorF
  have hev_G : compStrict ev (prodMapStrict G (idStrict walkArrow)) = functorF := by
    apply (Φ walkArrow).injective
    have h1 := hnat ev G
    rw [show Φ E ev = idStrict E from (Φ E).apply_symm_apply (idStrict E),
        compStrict_id_left] at h1
    exact h1
  have hG_src_tgt : compStrict G srcInc = compStrict G tgtInc := by
    have hs := hnat functorF srcInc
    have ht := hnat functorF tgtInc
    rw [functorF_src] at hs
    rw [functorF_tgt] at ht
    exact hs.symm.trans ht
  have hobj : G.obj false = G.obj true := congrArg (fun F => F.obj ()) hG_src_tgt
  let p0 : E.Hom (G.obj false) (G.obj true) := G.map1 ArrowHom.arr
  let p1 : E.Hom (G.obj true) (G.obj true) := castHomSrc hobj p0
  have hev_eq : ∀ {a b : Bool × Bool} (u : (prodBicat walkArrow walkArrow).Hom a b),
      ev.map1 (x := (G.obj a.1, a.2)) (y := (G.obj b.1, b.2)) (G.map1 u.1, u.2) = functorF.map1 u := by
    intro a b u
    exact congrArg (fun F : StrictFunctor (prodBicat walkArrow walkArrow) treeBicat => F.map1 u) hev_G
  have hp0_id : ev.map1 (x := (G.obj false, false)) (y := (G.obj true, false)) (p0, ArrowHom.id0) = Tree.leaf :=
    hev_eq (a := (false, false)) (b := (true, false)) (ArrowHom.arr, ArrowHom.id0)
  have hp0_arr : ev.map1 (x := (G.obj false, false)) (y := (G.obj true, true)) (p0, ArrowHom.arr) = Tree.node Tree.leaf Tree.leaf :=
    hev_eq (a := (false, false)) (b := (true, true)) (ArrowHom.arr, ArrowHom.arr)
  have hp1_id : ev.map1 (x := (G.obj true, true)) (y := (G.obj true, true)) (p1, ArrowHom.id1) = Tree.leaf :=
    (map1_cast_src ev hobj p0 ArrowHom.id1).trans
      (hev_eq (a := (false, true)) (b := (true, true)) (ArrowHom.arr, ArrowHom.id1))
  have hp1_arr : ev.map1 (x := (G.obj true, false)) (y := (G.obj true, true)) (p1, ArrowHom.arr) = Tree.node Tree.leaf Tree.leaf :=
    (map1_cast_src ev hobj p0 ArrowHom.arr).trans
      (hev_eq (a := (false, false)) (b := (true, true)) (ArrowHom.arr, ArrowHom.arr))
  exact non_assoc_obstruction p0 p1 ev hp0_id hp0_arr hp1_id hp1_arr

private theorem not_cartesian_closed_bicat : ¬ IsCartesianClosedBicat := by
  intro hcc
  rcases hcc walkArrow treeBicat with ⟨E, hE⟩
  exact no_exp_treeBicat E hE

private theorem no_pushout_preservation (P : Bicat) (i0 i1 : StrictFunctor walkArrow P)
    (hcomm : compStrict i0 tgtInc = compStrict i1 srcInc) :
    ¬ IsPushoutCocone
        (prodMapStrict tgtInc (idStrict walkArrow))
        (prodMapStrict srcInc (idStrict walkArrow))
        (prodMapStrict i0 (idStrict walkArrow))
        (prodMapStrict i1 (idStrict walkArrow)) := by
  rintro ⟨_, huniv⟩
  have hagree : compStrict functorF (prodMapStrict tgtInc (idStrict walkArrow)) =
      compStrict functorF (prodMapStrict srcInc (idStrict walkArrow)) :=
    functorF_tgt.trans functorF_src.symm
  rcases huniv functorF functorF hagree with ⟨H, hH0, hH1⟩
  have hobj : i0.obj true = i1.obj false := congrArg (fun F => F.obj ()) hcomm
  let p0 : P.Hom (i0.obj false) (i0.obj true) := i0.map1 ArrowHom.arr
  let p1 : P.Hom (i0.obj true) (i1.obj true) := castHomSrc hobj.symm (i1.map1 ArrowHom.arr)
  have hp0_id : H.map1 (x := (i0.obj false, false)) (y := (i0.obj true, false)) (p0, ArrowHom.id0) = Tree.leaf :=
    congrArg (fun F => F.map1 (x := (false, false)) (y := (true, false)) (ArrowHom.arr, ArrowHom.id0)) hH0
  have hp0_arr : H.map1 (x := (i0.obj false, false)) (y := (i0.obj true, true)) (p0, ArrowHom.arr) = Tree.node Tree.leaf Tree.leaf :=
    congrArg (fun F => F.map1 (x := (false, false)) (y := (true, true)) (ArrowHom.arr, ArrowHom.arr)) hH0
  have hp1_id : H.map1 (x := (i0.obj true, true)) (y := (i1.obj true, true)) (p1, ArrowHom.id1) = Tree.leaf :=
    (map1_cast_src H hobj.symm (i1.map1 ArrowHom.arr) ArrowHom.id1).trans
      (congrArg (fun F => F.map1 (x := (false, true)) (y := (true, true)) (ArrowHom.arr, ArrowHom.id1)) hH1)
  have hp1_arr : H.map1 (x := (i0.obj true, false)) (y := (i1.obj true, true)) (p1, ArrowHom.arr) = Tree.node Tree.leaf Tree.leaf :=
    (map1_cast_src H hobj.symm (i1.map1 ArrowHom.arr) ArrowHom.arr).trans
      (congrArg (fun F => F.map1 (x := (false, false)) (y := (true, true)) (ArrowHom.arr, ArrowHom.arr)) hH1)
  exact non_assoc_obstruction p0 p1 H hp0_id hp0_arr hp1_id hp1_arr

/-! ### Part 4: Sharp Contrast in `2-Cat_str` — Exponential `[walkArrow, C]` Exists -/

private structure ArrowObj (C : Bicat) where
  src : C.Ob
  tgt : C.Ob
  arr : C.Hom src tgt

private structure ArrowSq (C : Bicat) (u v : ArrowObj C) where
  f0 : C.Hom u.src v.src
  f1 : C.Hom u.tgt v.tgt
  sq : C.hcomp f1 u.arr = C.hcomp v.arr f0

private theorem arrowSq_ext {C : Bicat} {u v : ArrowObj C} {s t : ArrowSq C u v}
    (h0 : s.f0 = t.f0) (h1 : s.f1 = t.f1) : s = t := by
  cases s; cases t; dsimp at h0 h1; subst h0; subst h1; rfl

private structure ArrowMod (C : Bicat) {u v : ArrowObj C} (s t : ArrowSq C u v) where
  c0 : C.Cell s.f0 t.f0
  c1 : C.Cell s.f1 t.f1
  comm : HEq (C.hcomp2 c1 (C.vid u.arr)) (C.hcomp2 (C.vid v.arr) c0)

private theorem arrowMod_ext {C : Bicat} {u v : ArrowObj C} {s t : ArrowSq C u v}
    {α β : ArrowMod C s t} (h0 : α.c0 = β.c0) (h1 : α.c1 = β.c1) : α = β := by
  cases α; cases β; dsimp at h0 h1; subst h0; subst h1; rfl

private theorem arrowMod_heq {C : Bicat} {u v : ArrowObj C}
    {s1 s2 t1 t2 : ArrowSq C u v} {α : ArrowMod C s1 t1} {β : ArrowMod C s2 t2}
    (hs : s1 = s2) (ht : t1 = t2) (h0 : HEq α.c0 β.c0) (h1 : HEq α.c1 β.c1) :
    HEq α β := by
  subst hs; subst ht
  exact heq_of_eq (arrowMod_ext (eq_of_heq h0) (eq_of_heq h1))

private theorem arrowMod_heq_c0 {C : Bicat} {u v : ArrowObj C}
    {s1 s2 t1 t2 : ArrowSq C u v} {α : ArrowMod C s1 t1} {β : ArrowMod C s2 t2}
    (hs : s1 = s2) (ht : t1 = t2) (h : HEq α β) : HEq α.c0 β.c0 := by
  subst hs; subst ht; cases h; exact HEq.rfl

private theorem arrowMod_heq_c1 {C : Bicat} {u v : ArrowObj C}
    {s1 s2 t1 t2 : ArrowSq C u v} {α : ArrowMod C s1 t1} {β : ArrowMod C s2 t2}
    (hs : s1 = s2) (ht : t1 = t2) (h : HEq α β) : HEq α.c1 β.c1 := by
  subst hs; subst ht; cases h; exact HEq.rfl

private def arrowExpVid (C : Bicat) {u v : ArrowObj C} (s : ArrowSq C u v) : ArrowMod C s s where
  c0 := C.vid s.f0
  c1 := C.vid s.f1
  comm := by
    rw [C.hcomp2_vid, C.hcomp2_vid]
    exact heq_vid s.sq

private def arrowExpVcomp (C : Bicat) {u v : ArrowObj C} {s1 s2 s3 : ArrowSq C u v}
    (β : ArrowMod C s2 s3) (α : ArrowMod C s1 s2) : ArrowMod C s1 s3 where
  c0 := C.vcomp β.c0 α.c0
  c1 := C.vcomp β.c1 α.c1
  comm := by
    have hL : C.hcomp2 (C.vcomp β.c1 α.c1) (C.vid u.arr) =
        C.vcomp (C.hcomp2 β.c1 (C.vid u.arr)) (C.hcomp2 α.c1 (C.vid u.arr)) := by
      rw [← C.hcomp2_vcomp, C.vid_vcomp]
    have hR : C.hcomp2 (C.vid v.arr) (C.vcomp β.c0 α.c0) =
        C.vcomp (C.hcomp2 (C.vid v.arr) β.c0) (C.hcomp2 (C.vid v.arr) α.c0) := by
      rw [← C.hcomp2_vcomp, C.vid_vcomp]
    rw [hL, hR]
    exact heq_vcomp s1.sq s2.sq s3.sq β.comm α.comm

private def arrowExpId1 (C : Bicat) (hC : IsStrict2Cat C) (u : ArrowObj C) : ArrowSq C u u where
  f0 := C.id1 u.src
  f1 := C.id1 u.tgt
  sq := by
    rcases hC with ⟨_, hlunit, hrunit, _, _, _⟩
    rw [hlunit, hrunit]

private def arrowExpHcomp (C : Bicat) (hC : IsStrict2Cat C) {u v w : ArrowObj C}
    (t : ArrowSq C v w) (s : ArrowSq C u v) : ArrowSq C u w where
  f0 := C.hcomp t.f0 s.f0
  f1 := C.hcomp t.f1 s.f1
  sq := by
    rcases hC with ⟨hassoc, _, _, _, _, _⟩
    rw [hassoc, s.sq, ← hassoc, t.sq, hassoc]

private def arrowExpHcomp2 (C : Bicat) (hC : IsStrict2Cat C) {u v w : ArrowObj C}
    {t1 t2 : ArrowSq C v w} {s1 s2 : ArrowSq C u v}
    (β : ArrowMod C t1 t2) (α : ArrowMod C s1 s2) :
    ArrowMod C (arrowExpHcomp C hC t1 s1) (arrowExpHcomp C hC t2 s2) where
  c0 := C.hcomp2 β.c0 α.c0
  c1 := C.hcomp2 β.c1 α.c1
  comm := by
    have h1 := strict_hcomp2_assoc hC β.c1 α.c1 (C.vid u.arr)
    have h2 := heq_hcomp2 (β1 := β.c1) (β2 := β.c1) rfl rfl s1.sq s2.sq HEq.rfl α.comm
    have h3 := (strict_hcomp2_assoc hC β.c1 (C.vid v.arr) α.c0).symm
    have h4 := heq_hcomp2 (α1 := α.c0) (α2 := α.c0) t1.sq t2.sq rfl rfl β.comm HEq.rfl
    have h5 := strict_hcomp2_assoc hC (C.vid w.arr) β.c0 α.c0
    exact HEq.trans h1 (HEq.trans h2 (HEq.trans h3 (HEq.trans h4 h5)))

private def arrowExpEqIso (C : Bicat) {u v : ArrowObj C} {s t : ArrowSq C u v} (h : s = t) :
    Iso2 (fun {a b} x y => ArrowMod C (u := a) (v := b) x y)
      (fun {a b} x => arrowExpVid C (u := a) (v := b) x)
      (fun {a b} {_ _ _} β α => arrowExpVcomp C (u := a) (v := b) β α)
      s t := by
  subst h
  exact ⟨arrowExpVid C s, arrowExpVid C s,
    arrowMod_ext (C.vid_vcomp _) (C.vid_vcomp _),
    arrowMod_ext (C.vid_vcomp _) (C.vid_vcomp _)⟩

private theorem arrowExpEqIso_hom_heq (C : Bicat) {u v : ArrowObj C} {s t : ArrowSq C u v}
    (h : s = t) : HEq (arrowExpEqIso C h).hom (arrowExpVid C t) := by
  subst h; exact HEq.rfl

private theorem arrowExpEqIso_c0 (C : Bicat) {u v : ArrowObj C} {s t : ArrowSq C u v}
    (h : s = t) : HEq (arrowExpEqIso C h).hom.c0 (C.vid t.f0) := by
  subst h; exact HEq.rfl

private theorem arrowExpEqIso_c1 (C : Bicat) {u v : ArrowObj C} {s t : ArrowSq C u v}
    (h : s = t) : HEq (arrowExpEqIso C h).hom.c1 (C.vid t.f1) := by
  subst h; exact HEq.rfl

private theorem arrowExp_assoc_eq {C : Bicat} (hC : IsStrict2Cat C)
    {w x y z : ArrowObj C} (h : ArrowSq C y z) (g : ArrowSq C x y) (f : ArrowSq C w x) :
    arrowExpHcomp C hC (arrowExpHcomp C hC h g) f =
    arrowExpHcomp C hC h (arrowExpHcomp C hC g f) :=
  arrowSq_ext (hC.1 h.f0 g.f0 f.f0) (hC.1 h.f1 g.f1 f.f1)

private theorem arrowExp_lunit_eq {C : Bicat} (hC : IsStrict2Cat C)
    {x y : ArrowObj C} (f : ArrowSq C x y) :
    arrowExpHcomp C hC (arrowExpId1 C hC y) f = f :=
  arrowSq_ext (hC.2.1 f.f0) (hC.2.1 f.f1)

private theorem arrowExp_runit_eq {C : Bicat} (hC : IsStrict2Cat C)
    {x y : ArrowObj C} (f : ArrowSq C x y) :
    arrowExpHcomp C hC f (arrowExpId1 C hC x) = f :=
  arrowSq_ext (hC.2.2.1 f.f0) (hC.2.2.1 f.f1)

private def arrowExp (C : Bicat) (hC : IsStrict2Cat C) : Bicat where
  Ob := ArrowObj C
  Hom := ArrowSq C
  Cell := ArrowMod C
  vid := fun s => arrowExpVid C s
  vcomp := fun β α => arrowExpVcomp C β α
  vcomp_assoc := fun γ β α => arrowMod_ext (C.vcomp_assoc _ _ _) (C.vcomp_assoc _ _ _)
  vid_vcomp := fun α => arrowMod_ext (C.vid_vcomp _) (C.vid_vcomp _)
  vcomp_vid := fun α => arrowMod_ext (C.vcomp_vid _) (C.vcomp_vid _)
  id1 := fun u => arrowExpId1 C hC u
  hcomp := fun t s => arrowExpHcomp C hC t s
  hcomp2 := fun β α => arrowExpHcomp2 C hC β α
  hcomp2_vid := fun t s => arrowMod_ext (C.hcomp2_vid _ _) (C.hcomp2_vid _ _)
  hcomp2_vcomp := fun β2 β1 α2 α1 =>
    arrowMod_ext (C.hcomp2_vcomp _ _ _ _) (C.hcomp2_vcomp _ _ _ _)
  assoc := fun h g f => arrowExpEqIso C (arrowExp_assoc_eq hC h g f)
  assoc_nat := fun {w x y z h h' g g' f f'} γ β α => by
    have hL0 := vcomp_eq_left (C := C) (hC.1 h'.f0 g'.f0 f'.f0)
      (arrowExpEqIso C (arrowExp_assoc_eq hC h' g' f')).hom.c0
      (arrowExpEqIso_c0 C (arrowExp_assoc_eq hC h' g' f'))
      (C.hcomp2 (C.hcomp2 γ.c0 β.c0) α.c0)
    have hR0 := vcomp_eq_right (C := C) (hC.1 h.f0 g.f0 f.f0)
      (arrowExpEqIso C (arrowExp_assoc_eq hC h g f)).hom.c0
      (arrowExpEqIso_c0 C (arrowExp_assoc_eq hC h g f))
      (C.hcomp2 γ.c0 (C.hcomp2 β.c0 α.c0))
    have hL1 := vcomp_eq_left (C := C) (hC.1 h'.f1 g'.f1 f'.f1)
      (arrowExpEqIso C (arrowExp_assoc_eq hC h' g' f')).hom.c1
      (arrowExpEqIso_c1 C (arrowExp_assoc_eq hC h' g' f'))
      (C.hcomp2 (C.hcomp2 γ.c1 β.c1) α.c1)
    have hR1 := vcomp_eq_right (C := C) (hC.1 h.f1 g.f1 f.f1)
      (arrowExpEqIso C (arrowExp_assoc_eq hC h g f)).hom.c1
      (arrowExpEqIso_c1 C (arrowExp_assoc_eq hC h g f))
      (C.hcomp2 γ.c1 (C.hcomp2 β.c1 α.c1))
    exact arrowMod_ext
      (eq_of_heq (HEq.trans hL0 (HEq.trans (strict_hcomp2_assoc hC γ.c0 β.c0 α.c0) hR0.symm)))
      (eq_of_heq (HEq.trans hL1 (HEq.trans (strict_hcomp2_assoc hC γ.c1 β.c1 α.c1) hR1.symm)))
  lunit := fun f => arrowExpEqIso C (arrowExp_lunit_eq hC f)
  lunit_nat := fun {x y f f'} α => by
    have hL0 := vcomp_eq_left (C := C) (hC.2.1 f'.f0)
      (arrowExpEqIso C (arrowExp_lunit_eq hC f')).hom.c0
      (arrowExpEqIso_c0 C (arrowExp_lunit_eq hC f'))
      (C.hcomp2 (C.vid (C.id1 y.src)) α.c0)
    have hR0 := vcomp_eq_right (C := C) (hC.2.1 f.f0)
      (arrowExpEqIso C (arrowExp_lunit_eq hC f)).hom.c0
      (arrowExpEqIso_c0 C (arrowExp_lunit_eq hC f))
      α.c0
    have hL1 := vcomp_eq_left (C := C) (hC.2.1 f'.f1)
      (arrowExpEqIso C (arrowExp_lunit_eq hC f')).hom.c1
      (arrowExpEqIso_c1 C (arrowExp_lunit_eq hC f'))
      (C.hcomp2 (C.vid (C.id1 y.tgt)) α.c1)
    have hR1 := vcomp_eq_right (C := C) (hC.2.1 f.f1)
      (arrowExpEqIso C (arrowExp_lunit_eq hC f)).hom.c1
      (arrowExpEqIso_c1 C (arrowExp_lunit_eq hC f))
      α.c1
    exact arrowMod_ext
      (eq_of_heq (HEq.trans hL0 (HEq.trans (strict_hcomp2_lunit hC α.c0) hR0.symm)))
      (eq_of_heq (HEq.trans hL1 (HEq.trans (strict_hcomp2_lunit hC α.c1) hR1.symm)))
  runit := fun f => arrowExpEqIso C (arrowExp_runit_eq hC f)
  runit_nat := fun {x y f f'} α => by
    have hL0 := vcomp_eq_left (C := C) (hC.2.2.1 f'.f0)
      (arrowExpEqIso C (arrowExp_runit_eq hC f')).hom.c0
      (arrowExpEqIso_c0 C (arrowExp_runit_eq hC f'))
      (C.hcomp2 α.c0 (C.vid (C.id1 x.src)))
    have hR0 := vcomp_eq_right (C := C) (hC.2.2.1 f.f0)
      (arrowExpEqIso C (arrowExp_runit_eq hC f)).hom.c0
      (arrowExpEqIso_c0 C (arrowExp_runit_eq hC f))
      α.c0
    have hL1 := vcomp_eq_left (C := C) (hC.2.2.1 f'.f1)
      (arrowExpEqIso C (arrowExp_runit_eq hC f')).hom.c1
      (arrowExpEqIso_c1 C (arrowExp_runit_eq hC f'))
      (C.hcomp2 α.c1 (C.vid (C.id1 x.tgt)))
    have hR1 := vcomp_eq_right (C := C) (hC.2.2.1 f.f1)
      (arrowExpEqIso C (arrowExp_runit_eq hC f)).hom.c1
      (arrowExpEqIso_c1 C (arrowExp_runit_eq hC f))
      α.c1
    exact arrowMod_ext
      (eq_of_heq (HEq.trans hL0 (HEq.trans (strict_hcomp2_runit hC α.c0) hR0.symm)))
      (eq_of_heq (HEq.trans hL1 (HEq.trans (strict_hcomp2_runit hC α.c1) hR1.symm)))
  pentagon := fun k h g f => by
    have hL0 : HEq (C.vcomp (arrowExpEqIso C (arrowExp_assoc_eq hC k h (arrowExpHcomp C hC g f))).hom.c0
        (arrowExpEqIso C (arrowExp_assoc_eq hC (arrowExpHcomp C hC k h) g f)).hom.c0)
        (C.vid (C.hcomp k.f0 (C.hcomp h.f0 (C.hcomp g.f0 f.f0)))) :=
      HEq.trans (vcomp_eq_left (hC.1 k.f0 h.f0 (C.hcomp g.f0 f.f0)) _
        (arrowExpEqIso_c0 C (arrowExp_assoc_eq hC k h (arrowExpHcomp C hC g f))) _)
        (HEq.trans (arrowExpEqIso_c0 C (arrowExp_assoc_eq hC (arrowExpHcomp C hC k h) g f))
          (heq_vid (hC.1 k.f0 h.f0 (C.hcomp g.f0 f.f0))))
    have hR0 : HEq (C.vcomp (C.hcomp2 (C.vid k.f0) (arrowExpEqIso C (arrowExp_assoc_eq hC h g f)).hom.c0)
        (C.vcomp (arrowExpEqIso C (arrowExp_assoc_eq hC k (arrowExpHcomp C hC h g) f)).hom.c0
          (C.hcomp2 (arrowExpEqIso C (arrowExp_assoc_eq hC k h g)).hom.c0 (C.vid f.f0))))
        (C.vid (C.hcomp k.f0 (C.hcomp h.f0 (C.hcomp g.f0 f.f0)))) := by
      have hm1 : HEq (C.hcomp2 (C.vid k.f0) (arrowExpEqIso C (arrowExp_assoc_eq hC h g f)).hom.c0)
          (C.vid (C.hcomp k.f0 (C.hcomp h.f0 (C.hcomp g.f0 f.f0)))) := by
        refine HEq.trans (heq_hcomp2 (β1 := C.vid k.f0) (β2 := C.vid k.f0)
          rfl rfl (hC.1 h.f0 g.f0 f.f0) rfl HEq.rfl (arrowExpEqIso_c0 C (arrowExp_assoc_eq hC h g f))) ?_
        exact heq_of_eq (C.hcomp2_vid _ _)
      have hm3 : HEq (C.hcomp2 (arrowExpEqIso C (arrowExp_assoc_eq hC k h g)).hom.c0 (C.vid f.f0))
          (C.vid (C.hcomp (C.hcomp k.f0 (C.hcomp h.f0 g.f0)) f.f0)) := by
        refine HEq.trans (heq_hcomp2 (α1 := C.vid f.f0) (α2 := C.vid f.f0)
          (hC.1 k.f0 h.f0 g.f0) rfl rfl rfl (arrowExpEqIso_c0 C (arrowExp_assoc_eq hC k h g)) HEq.rfl) ?_
        exact heq_of_eq (C.hcomp2_vid _ _)
      have hm23 := HEq.trans (vcomp_eq_left (hC.1 k.f0 (C.hcomp h.f0 g.f0) f.f0) _
        (arrowExpEqIso_c0 C (arrowExp_assoc_eq hC k (arrowExpHcomp C hC h g) f)) _) hm3
      exact HEq.trans (vcomp_eq_left (congrArg (C.hcomp k.f0) (hC.1 h.f0 g.f0 f.f0)) _ hm1 _)
        (HEq.trans hm23 (heq_vid (by rw [hC.1, hC.1])))
    have hL1 : HEq (C.vcomp (arrowExpEqIso C (arrowExp_assoc_eq hC k h (arrowExpHcomp C hC g f))).hom.c1
        (arrowExpEqIso C (arrowExp_assoc_eq hC (arrowExpHcomp C hC k h) g f)).hom.c1)
        (C.vid (C.hcomp k.f1 (C.hcomp h.f1 (C.hcomp g.f1 f.f1)))) :=
      HEq.trans (vcomp_eq_left (hC.1 k.f1 h.f1 (C.hcomp g.f1 f.f1)) _
        (arrowExpEqIso_c1 C (arrowExp_assoc_eq hC k h (arrowExpHcomp C hC g f))) _)
        (HEq.trans (arrowExpEqIso_c1 C (arrowExp_assoc_eq hC (arrowExpHcomp C hC k h) g f))
          (heq_vid (hC.1 k.f1 h.f1 (C.hcomp g.f1 f.f1))))
    have hR1 : HEq (C.vcomp (C.hcomp2 (C.vid k.f1) (arrowExpEqIso C (arrowExp_assoc_eq hC h g f)).hom.c1)
        (C.vcomp (arrowExpEqIso C (arrowExp_assoc_eq hC k (arrowExpHcomp C hC h g) f)).hom.c1
          (C.hcomp2 (arrowExpEqIso C (arrowExp_assoc_eq hC k h g)).hom.c1 (C.vid f.f1))))
        (C.vid (C.hcomp k.f1 (C.hcomp h.f1 (C.hcomp g.f1 f.f1)))) := by
      have hm1 : HEq (C.hcomp2 (C.vid k.f1) (arrowExpEqIso C (arrowExp_assoc_eq hC h g f)).hom.c1)
          (C.vid (C.hcomp k.f1 (C.hcomp h.f1 (C.hcomp g.f1 f.f1)))) := by
        refine HEq.trans (heq_hcomp2 (β1 := C.vid k.f1) (β2 := C.vid k.f1)
          rfl rfl (hC.1 h.f1 g.f1 f.f1) rfl HEq.rfl (arrowExpEqIso_c1 C (arrowExp_assoc_eq hC h g f))) ?_
        exact heq_of_eq (C.hcomp2_vid _ _)
      have hm3 : HEq (C.hcomp2 (arrowExpEqIso C (arrowExp_assoc_eq hC k h g)).hom.c1 (C.vid f.f1))
          (C.vid (C.hcomp (C.hcomp k.f1 (C.hcomp h.f1 g.f1)) f.f1)) := by
        refine HEq.trans (heq_hcomp2 (α1 := C.vid f.f1) (α2 := C.vid f.f1)
          (hC.1 k.f1 h.f1 g.f1) rfl rfl rfl (arrowExpEqIso_c1 C (arrowExp_assoc_eq hC k h g)) HEq.rfl) ?_
        exact heq_of_eq (C.hcomp2_vid _ _)
      have hm23 := HEq.trans (vcomp_eq_left (hC.1 k.f1 (C.hcomp h.f1 g.f1) f.f1) _
        (arrowExpEqIso_c1 C (arrowExp_assoc_eq hC k (arrowExpHcomp C hC h g) f)) _) hm3
      exact HEq.trans (vcomp_eq_left (congrArg (C.hcomp k.f1) (hC.1 h.f1 g.f1 f.f1)) _ hm1 _)
        (HEq.trans hm23 (heq_vid (by rw [hC.1, hC.1])))
    exact arrowMod_ext (eq_of_heq (HEq.trans hL0 hR0.symm)) (eq_of_heq (HEq.trans hL1 hR1.symm))
  triangle := fun {x y z} g f => by
    have hL0 : HEq (C.vcomp (C.hcomp2 (C.vid g.f0) (arrowExpEqIso C (arrowExp_lunit_eq hC f)).hom.c0)
        (arrowExpEqIso C (arrowExp_assoc_eq hC g (arrowExpId1 C hC y) f)).hom.c0)
        (C.vid (C.hcomp g.f0 f.f0)) := by
      have hm1 : HEq (C.hcomp2 (C.vid g.f0) (arrowExpEqIso C (arrowExp_lunit_eq hC f)).hom.c0)
          (C.vid (C.hcomp g.f0 f.f0)) := by
        refine HEq.trans (heq_hcomp2 (β1 := C.vid g.f0) (β2 := C.vid g.f0)
          rfl rfl (hC.2.1 f.f0) rfl HEq.rfl (arrowExpEqIso_c0 C (arrowExp_lunit_eq hC f))) ?_
        rw [C.hcomp2_vid]
      exact HEq.trans (vcomp_eq_left (congrArg (C.hcomp g.f0) (hC.2.1 f.f0)) _ hm1 _)
        (HEq.trans (arrowExpEqIso_c0 C (arrowExp_assoc_eq hC g (arrowExpId1 C hC y) f))
          (heq_vid (congrArg (C.hcomp g.f0) (hC.2.1 f.f0))))
    have hR0 : HEq (C.hcomp2 (arrowExpEqIso C (arrowExp_runit_eq hC g)).hom.c0 (C.vid f.f0))
        (C.vid (C.hcomp g.f0 f.f0)) := by
      refine HEq.trans (heq_hcomp2 (α1 := C.vid f.f0) (α2 := C.vid f.f0)
        (hC.2.2.1 g.f0) rfl rfl rfl (arrowExpEqIso_c0 C (arrowExp_runit_eq hC g)) HEq.rfl) ?_
      rw [C.hcomp2_vid]
    have hL1 : HEq (C.vcomp (C.hcomp2 (C.vid g.f1) (arrowExpEqIso C (arrowExp_lunit_eq hC f)).hom.c1)
        (arrowExpEqIso C (arrowExp_assoc_eq hC g (arrowExpId1 C hC y) f)).hom.c1)
        (C.vid (C.hcomp g.f1 f.f1)) := by
      have hm1 : HEq (C.hcomp2 (C.vid g.f1) (arrowExpEqIso C (arrowExp_lunit_eq hC f)).hom.c1)
          (C.vid (C.hcomp g.f1 f.f1)) := by
        refine HEq.trans (heq_hcomp2 (β1 := C.vid g.f1) (β2 := C.vid g.f1)
          rfl rfl (hC.2.1 f.f1) rfl HEq.rfl (arrowExpEqIso_c1 C (arrowExp_lunit_eq hC f))) ?_
        rw [C.hcomp2_vid]
      exact HEq.trans (vcomp_eq_left (congrArg (C.hcomp g.f1) (hC.2.1 f.f1)) _ hm1 _)
        (HEq.trans (arrowExpEqIso_c1 C (arrowExp_assoc_eq hC g (arrowExpId1 C hC y) f))
          (heq_vid (congrArg (C.hcomp g.f1) (hC.2.1 f.f1))))
    have hR1 : HEq (C.hcomp2 (arrowExpEqIso C (arrowExp_runit_eq hC g)).hom.c1 (C.vid f.f1))
        (C.vid (C.hcomp g.f1 f.f1)) := by
      refine HEq.trans (heq_hcomp2 (α1 := C.vid f.f1) (α2 := C.vid f.f1)
        (hC.2.2.1 g.f1) rfl rfl rfl (arrowExpEqIso_c1 C (arrowExp_runit_eq hC g)) HEq.rfl) ?_
      rw [C.hcomp2_vid]
    exact arrowMod_ext (eq_of_heq (HEq.trans hL0 hR0.symm)) (eq_of_heq (HEq.trans hL1 hR1.symm))

private theorem arrowExp_isStrict2Cat (C : Bicat) (hC : IsStrict2Cat C) :
    IsStrict2Cat (arrowExp C hC) :=
  ⟨fun h g f => arrowExp_assoc_eq hC h g f,
   fun f => arrowExp_lunit_eq hC f,
   fun f => arrowExp_runit_eq hC f,
   fun h g f => arrowExpEqIso_hom_heq C (arrowExp_assoc_eq hC h g f),
   fun f => arrowExpEqIso_hom_heq C (arrowExp_lunit_eq hC f),
   fun f => arrowExpEqIso_hom_heq C (arrowExp_runit_eq hC f)⟩

private def curryStrict {A C : Bicat} (hA : IsStrict2Cat A) (hC : IsStrict2Cat C)
    (F : StrictFunctor (prodBicat A walkArrow) C) :
    StrictFunctor A (arrowExp C hC) where
  obj := fun a => ⟨F.obj (a, false), F.obj (a, true),
    F.map1 (x := (a, false)) (y := (a, true)) (A.id1 a, ArrowHom.arr)⟩
  map1 := fun {a b} f =>
    { f0 := F.map1 (x := (a, false)) (y := (b, false)) (f, ArrowHom.id0)
      f1 := F.map1 (x := (a, true)) (y := (b, true)) (f, ArrowHom.id1)
      sq := by
        have h1 : C.hcomp (F.map1 (x := (a, true)) (y := (b, true)) (f, ArrowHom.id1))
            (F.map1 (x := (a, false)) (y := (a, true)) (A.id1 a, ArrowHom.arr)) =
            F.map1 (x := (a, false)) (y := (b, true)) (A.hcomp f (A.id1 a), ArrowHom.arr) :=
          (F.map_hcomp (x := (a, false)) (y := (a, true)) (z := (b, true))
            (f, ArrowHom.id1) (A.id1 a, ArrowHom.arr)).symm
        have h2 : C.hcomp (F.map1 (x := (b, false)) (y := (b, true)) (A.id1 b, ArrowHom.arr))
            (F.map1 (x := (a, false)) (y := (b, false)) (f, ArrowHom.id0)) =
            F.map1 (x := (a, false)) (y := (b, true)) (A.hcomp (A.id1 b) f, ArrowHom.arr) :=
          (F.map_hcomp (x := (a, false)) (y := (b, false)) (z := (b, true))
            (A.id1 b, ArrowHom.arr) (f, ArrowHom.id0)).symm
        rw [h1, h2, hA.2.1 f, hA.2.2.1 f] }
  map2 := fun {a b f g} α =>
    { c0 := F.map2 (x := (a, false)) (y := (b, false)) (f := (f, ArrowHom.id0)) (g := (g, ArrowHom.id0)) (α, ())
      c1 := F.map2 (x := (a, true)) (y := (b, true)) (f := (f, ArrowHom.id1)) (g := (g, ArrowHom.id1)) (α, ())
      comm := by
        have hL1 : HEq (C.hcomp2 (F.map2 (x := (a, true)) (y := (b, true)) (f := (f, ArrowHom.id1)) (g := (g, ArrowHom.id1)) (α, ()))
              (C.vid (F.map1 (x := (a, false)) (y := (a, true)) (A.id1 a, ArrowHom.arr))))
            (F.map2 (x := (a, false)) (y := (b, true))
              (f := (A.hcomp f (A.id1 a), ArrowHom.arr)) (g := (A.hcomp g (A.id1 a), ArrowHom.arr))
              (A.hcomp2 α (A.vid (A.id1 a)), ())) := by
          rw [← F.map_vid (x := (a, false)) (y := (a, true)) (A.id1 a, ArrowHom.arr)]
          exact (F.map_hcomp2 (x := (a, false)) (y := (a, true)) (z := (b, true))
            (g := (f, ArrowHom.id1)) (g' := (g, ArrowHom.id1))
            (f := (A.id1 a, ArrowHom.arr)) (f' := (A.id1 a, ArrowHom.arr))
            (α, ()) (A.vid (A.id1 a), ())).symm
        have hR1 : HEq (C.hcomp2 (C.vid (F.map1 (x := (b, false)) (y := (b, true)) (A.id1 b, ArrowHom.arr)))
              (F.map2 (x := (a, false)) (y := (b, false)) (f := (f, ArrowHom.id0)) (g := (g, ArrowHom.id0)) (α, ())))
            (F.map2 (x := (a, false)) (y := (b, true))
              (f := (A.hcomp (A.id1 b) f, ArrowHom.arr)) (g := (A.hcomp (A.id1 b) g, ArrowHom.arr))
              (A.hcomp2 (A.vid (A.id1 b)) α, ())) := by
          rw [← F.map_vid (x := (b, false)) (y := (b, true)) (A.id1 b, ArrowHom.arr)]
          exact (F.map_hcomp2 (x := (a, false)) (y := (b, false)) (z := (b, true))
            (g := (A.id1 b, ArrowHom.arr)) (g' := (A.id1 b, ArrowHom.arr))
            (f := (f, ArrowHom.id0)) (f' := (g, ArrowHom.id0))
            (A.vid (A.id1 b), ()) (α, ())).symm
        have hmp : ∀ {f1 f2 g1 g2 : A.Hom a b}
            {α1 : A.Cell f1 g1} {α2 : A.Cell f2 g2},
            f1 = f2 → g1 = g2 → HEq α1 α2 →
            HEq (F.map2 (x := (a, false)) (y := (b, true)) (f := (f1, ArrowHom.arr)) (g := (g1, ArrowHom.arr)) (α1, ()))
                (F.map2 (x := (a, false)) (y := (b, true)) (f := (f2, ArrowHom.arr)) (g := (g2, ArrowHom.arr)) (α2, ())) := by
          intro _ _ _ _ _ _ hf hg hα; subst hf; subst hg; cases hα; exact HEq.rfl
        have hM1 := hmp (hA.2.2.1 f) (hA.2.2.1 g) (strict_hcomp2_runit hA α)
        have hM2 := hmp (hA.2.1 f) (hA.2.1 g) (strict_hcomp2_lunit hA α)
        exact HEq.trans hL1 (HEq.trans hM1 (HEq.trans hM2.symm hR1.symm)) }
  map_vid := fun {a b} f =>
    arrowMod_ext
      (F.map_vid (x := (a, false)) (y := (b, false)) (f, ArrowHom.id0))
      (F.map_vid (x := (a, true)) (y := (b, true)) (f, ArrowHom.id1))
  map_vcomp := fun {a b f g h} β α =>
    arrowMod_ext
      (F.map_vcomp (x := (a, false)) (y := (b, false)) (f := (f, ArrowHom.id0)) (g := (g, ArrowHom.id0)) (h := (h, ArrowHom.id0)) (β, ()) (α, ()))
      (F.map_vcomp (x := (a, true)) (y := (b, true)) (f := (f, ArrowHom.id1)) (g := (g, ArrowHom.id1)) (h := (h, ArrowHom.id1)) (β, ()) (α, ()))
  map_id1 := fun a =>
    arrowSq_ext (F.map_id1 (a, false)) (F.map_id1 (a, true))
  map_hcomp := fun {a b c} g f =>
    arrowSq_ext
      (F.map_hcomp (x := (a, false)) (y := (b, false)) (z := (c, false)) (g, ArrowHom.id0) (f, ArrowHom.id0))
      (F.map_hcomp (x := (a, true)) (y := (b, true)) (z := (c, true)) (g, ArrowHom.id1) (f, ArrowHom.id1))
  map_hcomp2 := fun {a b c g g' f f'} β α =>
    arrowMod_heq
      (arrowSq_ext
        (F.map_hcomp (x := (a, false)) (y := (b, false)) (z := (c, false)) (g, ArrowHom.id0) (f, ArrowHom.id0))
        (F.map_hcomp (x := (a, true)) (y := (b, true)) (z := (c, true)) (g, ArrowHom.id1) (f, ArrowHom.id1)))
      (arrowSq_ext
        (F.map_hcomp (x := (a, false)) (y := (b, false)) (z := (c, false)) (g', ArrowHom.id0) (f', ArrowHom.id0))
        (F.map_hcomp (x := (a, true)) (y := (b, true)) (z := (c, true)) (g', ArrowHom.id1) (f', ArrowHom.id1)))
      (F.map_hcomp2 (x := (a, false)) (y := (b, false)) (z := (c, false))
        (g := (g, ArrowHom.id0)) (g' := (g', ArrowHom.id0))
        (f := (f, ArrowHom.id0)) (f' := (f', ArrowHom.id0)) (β, ()) (α, ()))
      (F.map_hcomp2 (x := (a, true)) (y := (b, true)) (z := (c, true))
        (g := (g, ArrowHom.id1)) (g' := (g', ArrowHom.id1))
        (f := (f, ArrowHom.id1)) (f' := (f', ArrowHom.id1)) (β, ()) (α, ()))
  map_assoc := fun {w x y z} h g f => by
    refine arrowMod_heq ?_ ?_ ?_ ?_
    · exact arrowSq_ext
        ((F.map_hcomp (x := (w, false)) (y := (x, false)) (z := (z, false)) (A.hcomp h g, ArrowHom.id0) (f, ArrowHom.id0)).trans
          (congrArg (fun u => C.hcomp u (F.map1 (x := (w, false)) (y := (x, false)) (f, ArrowHom.id0)))
            (F.map_hcomp (x := (x, false)) (y := (y, false)) (z := (z, false)) (h, ArrowHom.id0) (g, ArrowHom.id0))))
        ((F.map_hcomp (x := (w, true)) (y := (x, true)) (z := (z, true)) (A.hcomp h g, ArrowHom.id1) (f, ArrowHom.id1)).trans
          (congrArg (fun u => C.hcomp u (F.map1 (x := (w, true)) (y := (x, true)) (f, ArrowHom.id1)))
            (F.map_hcomp (x := (x, true)) (y := (y, true)) (z := (z, true)) (h, ArrowHom.id1) (g, ArrowHom.id1))))
    · exact arrowSq_ext
        ((F.map_hcomp (x := (w, false)) (y := (y, false)) (z := (z, false)) (h, ArrowHom.id0) (A.hcomp g f, ArrowHom.id0)).trans
          (congrArg (C.hcomp (F.map1 (x := (y, false)) (y := (z, false)) (h, ArrowHom.id0)))
            (F.map_hcomp (x := (w, false)) (y := (x, false)) (z := (y, false)) (g, ArrowHom.id0) (f, ArrowHom.id0))))
        ((F.map_hcomp (x := (w, true)) (y := (y, true)) (z := (z, true)) (h, ArrowHom.id1) (A.hcomp g f, ArrowHom.id1)).trans
          (congrArg (C.hcomp (F.map1 (x := (y, true)) (y := (z, true)) (h, ArrowHom.id1)))
            (F.map_hcomp (x := (w, true)) (y := (x, true)) (z := (y, true)) (g, ArrowHom.id1) (f, ArrowHom.id1))))
    · dsimp only [arrowExp]
      refine HEq.trans
        (F.map_assoc (w := (w, false)) (x := (x, false)) (y := (y, false)) (z := (z, false))
          (h, ArrowHom.id0) (g, ArrowHom.id0) (f, ArrowHom.id0))
        (HEq.trans (hC.2.2.2.1 _ _ _) ?_)
      apply HEq.symm; exact arrowExpEqIso_c0 C _
    · dsimp only [arrowExp]
      refine HEq.trans
        (F.map_assoc (w := (w, true)) (x := (x, true)) (y := (y, true)) (z := (z, true))
          (h, ArrowHom.id1) (g, ArrowHom.id1) (f, ArrowHom.id1))
        (HEq.trans (hC.2.2.2.1 _ _ _) ?_)
      apply HEq.symm; exact arrowExpEqIso_c1 C _
  map_lunit := fun {a b} f => by
    refine arrowMod_heq ?_ rfl ?_ ?_
    · exact arrowSq_ext
        ((F.map_hcomp (x := (a, false)) (y := (b, false)) (z := (b, false)) (A.id1 b, ArrowHom.id0) (f, ArrowHom.id0)).trans
          (congrArg (fun u => C.hcomp u (F.map1 (x := (a, false)) (y := (b, false)) (f, ArrowHom.id0)))
            (F.map_id1 (b, false))))
        ((F.map_hcomp (x := (a, true)) (y := (b, true)) (z := (b, true)) (A.id1 b, ArrowHom.id1) (f, ArrowHom.id1)).trans
          (congrArg (fun u => C.hcomp u (F.map1 (x := (a, true)) (y := (b, true)) (f, ArrowHom.id1)))
            (F.map_id1 (b, true))))
    · dsimp only [arrowExp]
      refine HEq.trans (F.map_lunit (x := (a, false)) (y := (b, false)) (f, ArrowHom.id0))
        (HEq.trans (hC.2.2.2.2.1 _) ?_)
      apply HEq.symm; exact arrowExpEqIso_c0 C _
    · dsimp only [arrowExp]
      refine HEq.trans (F.map_lunit (x := (a, true)) (y := (b, true)) (f, ArrowHom.id1))
        (HEq.trans (hC.2.2.2.2.1 _) ?_)
      apply HEq.symm; exact arrowExpEqIso_c1 C _
  map_runit := fun {a b} f => by
    refine arrowMod_heq ?_ rfl ?_ ?_
    · exact arrowSq_ext
        ((F.map_hcomp (x := (a, false)) (y := (a, false)) (z := (b, false)) (f, ArrowHom.id0) (A.id1 a, ArrowHom.id0)).trans
          (congrArg (C.hcomp (F.map1 (x := (a, false)) (y := (b, false)) (f, ArrowHom.id0)))
            (F.map_id1 (a, false))))
        ((F.map_hcomp (x := (a, true)) (y := (a, true)) (z := (b, true)) (f, ArrowHom.id1) (A.id1 a, ArrowHom.id1)).trans
          (congrArg (C.hcomp (F.map1 (x := (a, true)) (y := (b, true)) (f, ArrowHom.id1)))
            (F.map_id1 (a, true))))
    · dsimp only [arrowExp]
      refine HEq.trans (F.map_runit (x := (a, false)) (y := (b, false)) (f, ArrowHom.id0))
        (HEq.trans (hC.2.2.2.2.2 _) ?_)
      apply HEq.symm; exact arrowExpEqIso_c0 C _
    · dsimp only [arrowExp]
      refine HEq.trans (F.map_runit (x := (a, true)) (y := (b, true)) (f, ArrowHom.id1))
        (HEq.trans (hC.2.2.2.2.2 _) ?_)
      apply HEq.symm; exact arrowExpEqIso_c1 C _

private theorem prod_arrow_isStrict2Cat {A : Bicat} (hA : IsStrict2Cat A) :
    IsStrict2Cat (prodBicat A walkArrow) := by
  have hp : ∀ {α1 α2 β1 β2 : Type} {a1 : α1} {a2 : α2} {b1 : β1} {b2 : β2},
      α1 = α2 → β1 = β2 → HEq a1 a2 → HEq b1 b2 → HEq (a1, b1) (a2, b2) := by
    intro _ _ _ _ _ _ _ _ hα hβ ha hb; subst hα; subst hβ; cases ha; cases hb; exact HEq.rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w x y z h g f
    cases w; cases x; cases y; cases z
    cases h with | mk h1 h2 =>
    cases g with | mk g1 g2 =>
    cases f with | mk f1 f2 =>
    exact Prod.ext (hA.1 h1 g1 f1) (by cases h2 <;> cases g2 <;> cases f2 <;> rfl)
  · intro x y f
    cases x; cases y; cases f with | mk f1 f2 =>
    exact Prod.ext (hA.2.1 f1) (by cases f2 <;> rfl)
  · intro x y f
    cases x; cases y; cases f with | mk f1 f2 =>
    exact Prod.ext (hA.2.2.1 f1) (by cases f2 <;> rfl)
  · intro w x y z h g f
    cases w; cases x; cases y; cases z
    cases h with | mk h1 h2 =>
    cases g with | mk g1 g2 =>
    cases f with | mk f1 f2 =>
    exact hp (by dsimp [prodBicat]; rw [hA.1])
      (by dsimp [prodBicat]; cases h2 <;> cases g2 <;> cases f2 <;> rfl)
      (hA.2.2.2.1 h1 g1 f1) HEq.rfl
  · intro x y f
    cases x; cases y; cases f with | mk f1 f2 =>
    exact hp (by dsimp [prodBicat]; rw [hA.2.1])
      (by dsimp [prodBicat]; cases f2 <;> rfl)
      (hA.2.2.2.2.1 f1) HEq.rfl
  · intro x y f
    cases x; cases y; cases f with | mk f1 f2 =>
    exact hp (by dsimp [prodBicat]; rw [hA.2.2.1])
      (by dsimp [prodBicat]; cases f2 <;> rfl)
      (hA.2.2.2.2.2 f1) HEq.rfl

private def uncurryObj {A C : Bicat} {hC : IsStrict2Cat C}
    (G : StrictFunctor A (arrowExp C hC)) : A.Ob × Bool → C.Ob
  | (a, false) => (G.obj a).src
  | (a, true)  => (G.obj a).tgt

private def uncurryMap1 {A C : Bicat} {hC : IsStrict2Cat C}
    (G : StrictFunctor A (arrowExp C hC)) :
    ∀ {x y : (prodBicat A walkArrow).Ob}, (prodBicat A walkArrow).Hom x y →
      C.Hom (uncurryObj G x) (uncurryObj G y)
  | (_, _), (_, _), (f, .id0) => (G.map1 f).f0
  | (_, _), (_, _), (f, .id1) => (G.map1 f).f1
  | (_, _), (_, _), (f, .arr) => C.hcomp (G.map1 f).f1 (G.obj _).arr

private def uncurryMap2 {A C : Bicat} {hC : IsStrict2Cat C}
    (G : StrictFunctor A (arrowExp C hC)) :
    ∀ {x y : (prodBicat A walkArrow).Ob} {f g : (prodBicat A walkArrow).Hom x y},
      (prodBicat A walkArrow).Cell f g →
      C.Cell (uncurryMap1 G f) (uncurryMap1 G g)
  | (_, _), (_, _), (_, .id0), (_, .id0), (α, ()) => (G.map2 α).c0
  | (_, _), (_, _), (_, .id1), (_, .id1), (α, ()) => (G.map2 α).c1
  | (_, _), (_, _), (_, .arr), (_, .arr), (α, ()) => C.hcomp2 (G.map2 α).c1 (C.vid (G.obj _).arr)

private theorem uncurryMap2_heq {A C : Bicat} {hC : IsStrict2Cat C}
    (G : StrictFunctor A (arrowExp C hC))
    {x y : (prodBicat A walkArrow).Ob} {f1 f2 g1 g2 : (prodBicat A walkArrow).Hom x y}
    {α1 : (prodBicat A walkArrow).Cell f1 g1} {α2 : (prodBicat A walkArrow).Cell f2 g2}
    (hf : f1 = f2) (hg : g1 = g2) (hα : HEq α1 α2) :
    HEq (uncurryMap2 G α1) (uncurryMap2 G α2) := by
  subst hf; subst hg; cases hα; exact HEq.rfl

private theorem uncurryMap1_hcomp {A C : Bicat} {hC : IsStrict2Cat C}
    (G : StrictFunctor A (arrowExp C hC))
    {x y z : (prodBicat A walkArrow).Ob}
    (g : (prodBicat A walkArrow).Hom y z) (f : (prodBicat A walkArrow).Hom x y) :
    uncurryMap1 G ((prodBicat A walkArrow).hcomp g f) =
    C.hcomp (uncurryMap1 G g) (uncurryMap1 G f) := by
  cases x; cases y; cases z
  cases g with | mk g1 g2 =>
  cases f with | mk f1 f2 =>
  have hf0 : (G.map1 (A.hcomp g1 f1)).f0 = C.hcomp (G.map1 g1).f0 (G.map1 f1).f0 :=
    congrArg ArrowSq.f0 (G.map_hcomp g1 f1)
  have hf1 : (G.map1 (A.hcomp g1 f1)).f1 = C.hcomp (G.map1 g1).f1 (G.map1 f1).f1 :=
    congrArg ArrowSq.f1 (G.map_hcomp g1 f1)
  cases g2 <;> cases f2
  · exact hf0
  · exact hf1
  · change C.hcomp (G.map1 (A.hcomp g1 f1)).f1 (G.obj _).arr =
      C.hcomp (G.map1 g1).f1 (C.hcomp (G.map1 f1).f1 (G.obj _).arr)
    rw [hf1, hC.1]
  · change C.hcomp (G.map1 (A.hcomp g1 f1)).f1 (G.obj _).arr =
      C.hcomp (C.hcomp (G.map1 g1).f1 (G.obj _).arr) (G.map1 f1).f0
    rw [hf1, hC.1, (G.map1 f1).sq, ← hC.1]

private theorem uncurryMap2_vid {A C : Bicat} {hC : IsStrict2Cat C}
    (G : StrictFunctor A (arrowExp C hC))
    {x y : (prodBicat A walkArrow).Ob} (f : (prodBicat A walkArrow).Hom x y) :
    uncurryMap2 G ((prodBicat A walkArrow).vid f) = C.vid (uncurryMap1 G f) := by
  cases x; cases y; cases f with | mk f1 f2 =>
  have hv0 : (G.map2 (A.vid f1)).c0 = C.vid (G.map1 f1).f0 := congrArg ArrowMod.c0 (G.map_vid f1)
  have hv1 : (G.map2 (A.vid f1)).c1 = C.vid (G.map1 f1).f1 := congrArg ArrowMod.c1 (G.map_vid f1)
  cases f2
  · exact hv0
  · exact hv1
  · change C.hcomp2 (G.map2 (A.vid f1)).c1 (C.vid (G.obj _).arr) =
      C.vid (C.hcomp (G.map1 f1).f1 (G.obj _).arr)
    rw [hv1, C.hcomp2_vid]

private def uncurryStrict {A C : Bicat} (hA : IsStrict2Cat A) (hC : IsStrict2Cat C)
    (G : StrictFunctor A (arrowExp C hC)) :
    StrictFunctor (prodBicat A walkArrow) C where
  obj := uncurryObj G
  map1 := uncurryMap1 G
  map2 := uncurryMap2 G
  map_vid := fun f => uncurryMap2_vid G f
  map_vcomp := fun {x y f g h} β α => by
    cases x; cases y
    cases f with | mk f1 f2 =>
    cases g with | mk g1 g2 =>
    cases h with | mk h1 h2 =>
    cases β with | mk β1 β2 =>
    cases α with | mk α1 α2 =>
    have hv0 : (G.map2 (A.vcomp β1 α1)).c0 = C.vcomp (G.map2 β1).c0 (G.map2 α1).c0 :=
      congrArg ArrowMod.c0 (G.map_vcomp β1 α1)
    have hv1 : (G.map2 (A.vcomp β1 α1)).c1 = C.vcomp (G.map2 β1).c1 (G.map2 α1).c1 :=
      congrArg ArrowMod.c1 (G.map_vcomp β1 α1)
    cases f2 <;> cases g2 <;> cases h2
    · exact hv0
    · exact hv1
    · cases β2; cases α2
      change C.hcomp2 (G.map2 (A.vcomp β1 α1)).c1 (C.vid (G.obj _).arr) =
        C.vcomp (C.hcomp2 (G.map2 β1).c1 (C.vid (G.obj _).arr))
          (C.hcomp2 (G.map2 α1).c1 (C.vid (G.obj _).arr))
      rw [hv1, ← C.hcomp2_vcomp, C.vid_vcomp]
  map_id1 := fun x => by
    cases x with | mk a b =>
    cases b
    · exact congrArg ArrowSq.f0 (G.map_id1 a)
    · exact congrArg ArrowSq.f1 (G.map_id1 a)
  map_hcomp := fun g f => uncurryMap1_hcomp G g f
  map_hcomp2 := fun {x y z g g' f f'} β α => by
    cases x with | mk ax bx =>
    cases y with | mk ay by_ =>
    cases z with | mk az bz =>
    cases g with | mk g1 g2 =>
    cases g' with | mk g1' g2' =>
    cases f with | mk f1 f2 =>
    cases f' with | mk f1' f2' =>
    cases β with | mk β1 β2 =>
    cases α with | mk α1 α2 =>
    have hmc0 := arrowMod_heq_c0 (G.map_hcomp g1 f1) (G.map_hcomp g1' f1') (G.map_hcomp2 β1 α1)
    have hmc1 := arrowMod_heq_c1 (G.map_hcomp g1 f1) (G.map_hcomp g1' f1') (G.map_hcomp2 β1 α1)
    cases g2 <;> cases g2' <;> cases f2 <;> cases f2'
    · exact hmc0
    · exact hmc1
    · dsimp only [prodBicat, walkArrow, arrowHcomp, uncurryMap2]
      refine HEq.trans (heq_hcomp2 (congrArg ArrowSq.f1 (G.map_hcomp g1 f1))
        (congrArg ArrowSq.f1 (G.map_hcomp g1' f1')) rfl rfl hmc1 HEq.rfl) ?_
      exact strict_hcomp2_assoc hC (G.map2 β1).c1 (G.map2 α1).c1 (C.vid (G.obj ax).arr)
    · dsimp only [prodBicat, walkArrow, arrowHcomp, uncurryMap2]
      refine HEq.trans (heq_hcomp2 (congrArg ArrowSq.f1 (G.map_hcomp g1 f1))
        (congrArg ArrowSq.f1 (G.map_hcomp g1' f1')) rfl rfl hmc1 HEq.rfl) ?_
      have h1 := strict_hcomp2_assoc hC (G.map2 β1).c1 (G.map2 α1).c1 (C.vid (G.obj ax).arr)
      have h2 := heq_hcomp2 (β1 := (G.map2 β1).c1) (β2 := (G.map2 β1).c1)
        rfl rfl (G.map1 f1).sq (G.map1 f1').sq HEq.rfl (G.map2 α1).comm
      have h3 := (strict_hcomp2_assoc hC (G.map2 β1).c1 (C.vid (G.obj ay).arr) (G.map2 α1).c0).symm
      exact HEq.trans h1 (HEq.trans h2 h3)
  map_assoc := fun h g f => by
    have hP := prod_arrow_isStrict2Cat hA
    have h1 := uncurryMap2_heq G (hP.1 h g f) rfl (hP.2.2.2.1 h g f)
    have h2 := uncurryMap2_vid G ((prodBicat A walkArrow).hcomp h ((prodBicat A walkArrow).hcomp g f))
    have h3 : HEq (C.vid (uncurryMap1 G ((prodBicat A walkArrow).hcomp h ((prodBicat A walkArrow).hcomp g f))))
        (C.vid (C.hcomp (uncurryMap1 G h) (C.hcomp (uncurryMap1 G g) (uncurryMap1 G f)))) :=
      heq_vid (by rw [uncurryMap1_hcomp, uncurryMap1_hcomp])
    exact HEq.trans h1 (HEq.trans (heq_of_eq h2) (HEq.trans h3 (hC.2.2.2.1 _ _ _).symm))
  map_lunit := fun f => by
    have hP := prod_arrow_isStrict2Cat hA
    have h1 := uncurryMap2_heq G (hP.2.1 f) rfl (hP.2.2.2.2.1 f)
    have h2 := uncurryMap2_vid G f
    exact HEq.trans h1 (HEq.trans (heq_of_eq h2) (hC.2.2.2.2.1 _).symm)
  map_runit := fun f => by
    have hP := prod_arrow_isStrict2Cat hA
    have h1 := uncurryMap2_heq G (hP.2.2.1 f) rfl (hP.2.2.2.2.2 f)
    have h2 := uncurryMap2_vid G f
    exact HEq.trans h1 (HEq.trans (heq_of_eq h2) (hC.2.2.2.2.2 _).symm)

private theorem uncurry_curry {A C : Bicat} (hA : IsStrict2Cat A) (hC : IsStrict2Cat C)
    (F : StrictFunctor (prodBicat A walkArrow) C) :
    uncurryStrict hA hC (curryStrict hA hC F) = F := by
  apply strictFunctor_ext
  · intro x; cases x with | mk a b => cases b <;> rfl
  · intro x y f
    cases x with | mk ax bx =>
    cases y with | mk ay by_ =>
    cases f with | mk f1 f2 =>
    cases f2
    · exact HEq.rfl
    · exact HEq.rfl
    · exact heq_of_eq
        ((F.map_hcomp (x := (ax, false)) (y := (ax, true)) (z := (ay, true))
            (f1, ArrowHom.id1) (A.id1 ax, ArrowHom.arr)).symm.trans
          (congrArg (fun u => F.map1 (x := (ax, false)) (y := (ay, true)) (u, ArrowHom.arr)) (hA.2.2.1 f1)))
  · intro x y f g α
    cases x with | mk ax bx =>
    cases y with | mk ay by_ =>
    cases f with | mk f1 f2 =>
    cases g with | mk g1 g2 =>
    cases α with | mk α1 α2 =>
    cases f2 <;> cases g2
    · exact HEq.rfl
    · exact HEq.rfl
    · dsimp only [uncurryStrict, uncurryMap2, curryStrict]
      have h1 : HEq (C.hcomp2 (F.map2 (x := (ax, true)) (y := (ay, true))
              (f := (f1, ArrowHom.id1)) (g := (g1, ArrowHom.id1)) (α1, ()))
            (C.vid (F.map1 (x := (ax, false)) (y := (ax, true)) (A.id1 ax, ArrowHom.arr))))
          (F.map2 (x := (ax, false)) (y := (ay, true))
            (f := (A.hcomp f1 (A.id1 ax), ArrowHom.arr))
            (g := (A.hcomp g1 (A.id1 ax), ArrowHom.arr))
            (A.hcomp2 α1 (A.vid (A.id1 ax)), ())) := by
        rw [← F.map_vid (x := (ax, false)) (y := (ax, true)) (A.id1 ax, ArrowHom.arr)]
        exact (F.map_hcomp2 (x := (ax, false)) (y := (ax, true)) (z := (ay, true))
          (g := (f1, ArrowHom.id1)) (g' := (g1, ArrowHom.id1))
          (f := (A.id1 ax, ArrowHom.arr)) (f' := (A.id1 ax, ArrowHom.arr))
          (α1, ()) (A.vid (A.id1 ax), ())).symm
      have hmp : ∀ {f1' f2' g1' g2' : A.Hom ax ay}
          {α1' : A.Cell f1' g1'} {α2' : A.Cell f2' g2'},
          f1' = f2' → g1' = g2' → HEq α1' α2' →
          HEq (F.map2 (x := (ax, false)) (y := (ay, true)) (f := (f1', ArrowHom.arr)) (g := (g1', ArrowHom.arr)) (α1', ()))
              (F.map2 (x := (ax, false)) (y := (ay, true)) (f := (f2', ArrowHom.arr)) (g := (g2', ArrowHom.arr)) (α2', ())) := by
        intro _ _ _ _ _ _ hf hg hα; subst hf; subst hg; cases hα; exact HEq.rfl
      exact HEq.trans h1 (hmp (hA.2.2.1 f1) (hA.2.2.1 g1) (strict_hcomp2_runit hA α1))

private theorem arrowObj_mk_eq {C : Bicat} : ∀ (u : ArrowObj C) (arr' : C.Hom u.src u.tgt),
    arr' = u.arr → ArrowObj.mk u.src u.tgt arr' = u
  | ⟨_, _, _⟩, _, rfl => rfl

private theorem curry_uncurry {A C : Bicat} (hA : IsStrict2Cat A) (hC : IsStrict2Cat C)
    (G : StrictFunctor A (arrowExp C hC)) :
    curryStrict hA hC (uncurryStrict hA hC G) = G := by
  have hobj_eq : ∀ a, (curryStrict hA hC (uncurryStrict hA hC G)).obj a = G.obj a := by
    intro a
    dsimp only [curryStrict, uncurryStrict, uncurryObj, uncurryMap1]
    have h1 : C.hcomp (G.map1 (A.id1 a)).f1 (G.obj a).arr = (G.obj a).arr := by
      rw [congrArg ArrowSq.f1 (G.map_id1 a)]
      exact hC.2.1 (G.obj a).arr
    exact arrowObj_mk_eq (G.obj a) _ h1
  have hsq : ∀ {u1 u2 v1 v2 : ArrowObj C} (hu : u1 = u2) (hv : v1 = v2)
      (s : ArrowSq C u1 v1) (t : ArrowSq C u2 v2),
      HEq s.f0 t.f0 → HEq s.f1 t.f1 → HEq s t := by
    intro _ _ _ _ hu hv s t h0 h1; subst hu; subst hv
    exact heq_of_eq (arrowSq_ext (eq_of_heq h0) (eq_of_heq h1))
  have hmod : ∀ {u1 u2 v1 v2 : ArrowObj C} (hu : u1 = u2) (hv : v1 = v2)
      {s1 t1 : ArrowSq C u1 v1} {s2 t2 : ArrowSq C u2 v2}
      (hs : HEq s1 s2) (ht : HEq t1 t2)
      (m1 : ArrowMod C s1 t1) (m2 : ArrowMod C s2 t2),
      HEq m1.c0 m2.c0 → HEq m1.c1 m2.c1 → HEq m1 m2 := by
    intro _ _ _ _ hu hv _ _ _ _ hs ht m1 m2 h0 h1
    subst hu; subst hv; cases hs; cases ht
    exact heq_of_eq (arrowMod_ext (eq_of_heq h0) (eq_of_heq h1))
  apply strictFunctor_ext
  · exact hobj_eq
  · intro a b f
    exact hsq (hobj_eq a) (hobj_eq b) _ _ HEq.rfl HEq.rfl
  · intro a b f g α
    exact hmod (hobj_eq a) (hobj_eq b)
      (hsq (hobj_eq a) (hobj_eq b) _ _ HEq.rfl HEq.rfl)
      (hsq (hobj_eq a) (hobj_eq b) _ _ HEq.rfl HEq.rfl)
      _ _ HEq.rfl HEq.rfl

private theorem arrowExp_isStrictExponential (C : Bicat) (hC : IsStrict2Cat C) :
    IsStrictExponential walkArrow C (arrowExp C hC) := by
  refine ⟨fun A hA =>
    { toFun := curryStrict hA hC
      invFun := uncurryStrict hA hC
      left_inv := uncurry_curry hA hC
      right_inv := curry_uncurry hA hC }, ?_⟩
  intro A A' hA hA' F H
  have hobj_eq : ∀ a, (curryStrict hA' hC (compStrict F (prodMapStrict H (idStrict walkArrow)))).obj a =
      (compStrict (curryStrict hA hC F) H).obj a := by
    intro a
    dsimp only [curryStrict, compStrict, prodMapStrict, idStrict]
    have hid : F.map1 (x := (H.obj a, false)) (y := (H.obj a, true)) (H.map1 (A'.id1 a), ArrowHom.arr) =
        F.map1 (x := (H.obj a, false)) (y := (H.obj a, true)) (A.id1 (H.obj a), ArrowHom.arr) := by
      rw [H.map_id1 a]
    exact congrArg (ArrowObj.mk (F.obj (H.obj a, false)) (F.obj (H.obj a, true))) hid
  have hsq : ∀ {u1 u2 v1 v2 : ArrowObj C} (hu : u1 = u2) (hv : v1 = v2)
      (s : ArrowSq C u1 v1) (t : ArrowSq C u2 v2),
      HEq s.f0 t.f0 → HEq s.f1 t.f1 → HEq s t := by
    intro _ _ _ _ hu hv s t h0 h1; subst hu; subst hv
    exact heq_of_eq (arrowSq_ext (eq_of_heq h0) (eq_of_heq h1))
  have hmod : ∀ {u1 u2 v1 v2 : ArrowObj C} (hu : u1 = u2) (hv : v1 = v2)
      {s1 t1 : ArrowSq C u1 v1} {s2 t2 : ArrowSq C u2 v2}
      (hs : HEq s1 s2) (ht : HEq t1 t2)
      (m1 : ArrowMod C s1 t1) (m2 : ArrowMod C s2 t2),
      HEq m1.c0 m2.c0 → HEq m1.c1 m2.c1 → HEq m1 m2 := by
    intro _ _ _ _ hu hv _ _ _ _ hs ht m1 m2 h0 h1
    subst hu; subst hv; cases hs; cases ht
    exact heq_of_eq (arrowMod_ext (eq_of_heq h0) (eq_of_heq h1))
  apply strictFunctor_ext
  · exact hobj_eq
  · intro a b f
    exact hsq (hobj_eq a) (hobj_eq b) _ _ HEq.rfl HEq.rfl
  · intro a b f g α
    exact hmod (hobj_eq a) (hobj_eq b)
      (hsq (hobj_eq a) (hobj_eq b) _ _ HEq.rfl HEq.rfl)
      (hsq (hobj_eq a) (hobj_eq b) _ _ HEq.rfl HEq.rfl)
      _ _ HEq.rfl HEq.rfl

/-! ### Part 5: Non-Vacuity Witness (`walkArrow` as a Non-Trivial Strict 2-Category) -/

private theorem walkArrow_isStrict2Cat : IsStrict2Cat walkArrow :=
  ⟨fun h g f => by cases h <;> cases g <;> cases f <;> rfl,
   fun f => by cases f <;> rfl,
   fun f => by cases f <;> rfl,
   fun _ _ _ => HEq.rfl,
   fun _ => HEq.rfl,
   fun _ => HEq.rfl⟩

end OMA.P_mo_21418

open OMA.S_mo_21418 in
theorem OMA.solution : type_of% @OMA.S_mo_21418.main :=
  ⟨⟨OMA.P_mo_21418.not_cartesian_closed_bicat,
    ⟨OMA.P_mo_21418.treeBicat, OMA.P_mo_21418.no_exp_treeBicat⟩⟩,
   OMA.P_mo_21418.no_pushout_preservation,
   fun C hC =>
     ⟨OMA.P_mo_21418.arrowExp C hC,
      OMA.P_mo_21418.arrowExp_isStrict2Cat C hC,
      OMA.P_mo_21418.arrowExp_isStrictExponential C hC⟩,
   ⟨walkArrow, OMA.P_mo_21418.walkArrow_isStrict2Cat,
    false, true, Bool.false_ne_true, ⟨ArrowHom.arr⟩⟩⟩
