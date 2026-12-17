import OMAStatements.S_mo_247071

namespace OMA.P_mo_247071

open OMA.S_mo_247071

universe u

/-! ## Section 0: Basic Helpers, Extensionality & Pushout Preservation -/

theorem Strict2Functor.ext {C D : Strict2Cat.{u}} {F G : Strict2Functor C D}
    (hObj : ∀ x, F.mapObj x = G.mapObj x)
    (h1 : ∀ f, F.map1 f = G.map1 f)
    (h2 : ∀ α, F.map2 α = G.map2 α) : F = G := by
  cases F with
  | mk mO1 m11 m21 _ _ _ _ _ _ _ _ _ =>
    cases G with
    | mk mO2 m12 m22 _ _ _ _ _ _ _ _ _ =>
      have hO : mO1 = mO2 := funext hObj
      have hM1 : m11 = m12 := funext h1
      have hM2 : m21 = m22 := funext h2
      subst hO; subst hM1; subst hM2
      rfl

theorem Slice2Hom.ext {B : Strict2Cat.{u}} {X Y : Slice2Obj B} {F G : Slice2Hom X Y}
    (h : F.functor = G.functor) : F = G := by
  cases F; cases G; simp only at h; subst h; rfl

theorem compSlice2Hom_assoc {B : Strict2Cat.{u}} {W X Y Z : Slice2Obj B}
    (f : Slice2Hom W X) (g : Slice2Hom X Y) (h : Slice2Hom Y Z) :
    compSlice2Hom (compSlice2Hom f g) h = compSlice2Hom f (compSlice2Hom g h) := by
  apply Slice2Hom.ext; rfl

theorem pullback2Map_comp {E B : Strict2Cat.{u}} (P : Strict2Functor E B)
    {X Y Z : Slice2Obj B} (f : Slice2Hom X Y) (g : Slice2Hom Y Z) :
    pullback2Map P (compSlice2Hom f g) =
      compSlice2Hom (pullback2Map P f) (pullback2Map P g) := by
  apply Slice2Hom.ext
  apply Strict2Functor.ext <;> intro p <;> exact Subtype.ext rfl

theorem comp1_id_left (C : Strict2Cat.{u}) (f : C.Cell1) (x : C.Obj)
    (hx : x = C.src1 f) (h : C.tgt1 (C.id1 x) = C.src1 f) :
    C.comp1 (C.id1 x) f h = f := by
  subst hx; exact C.id1_comp f h

theorem comp1_id_right (C : Strict2Cat.{u}) (f : C.Cell1) (x : C.Obj)
    (hx : x = C.tgt1 f) (h : C.tgt1 f = C.src1 (C.id1 x)) :
    C.comp1 f (C.id1 x) h = f := by
  subst hx; exact C.comp1_id f h

theorem vcomp_id_left (C : Strict2Cat.{u}) (α : C.Cell2) (f : C.Cell1)
    (hf : f = C.src2 α) (h : C.tgt2 (C.id2 f) = C.src2 α) :
    C.vcomp (C.id2 f) α h = α := by
  subst hf; exact C.id2_vcomp α h

theorem vcomp_id_right (C : Strict2Cat.{u}) (α : C.Cell2) (f : C.Cell1)
    (hf : f = C.tgt2 α) (h : C.tgt2 α = C.src2 (C.id2 f)) :
    C.vcomp α (C.id2 f) h = α := by
  subst hf; exact C.vcomp_id2 α h

theorem hcomp_id_left (C : Strict2Cat.{u}) (α : C.Cell2) (x : C.Obj)
    (hx : x = C.src1 (C.src2 α))
    (h : C.tgt1 (C.src2 (C.id2 (C.id1 x))) = C.src1 (C.src2 α)) :
    C.hcomp (C.id2 (C.id1 x)) α h = α := by
  subst hx; exact C.id2_id1_hcomp α h

theorem hcomp_id_right (C : Strict2Cat.{u}) (α : C.Cell2) (x : C.Obj)
    (hx : x = C.tgt1 (C.src2 α))
    (h : C.tgt1 (C.src2 α) = C.src1 (C.src2 (C.id2 (C.id1 x)))) :
    C.hcomp α (C.id2 (C.id1 x)) h = α := by
  subst hx; exact C.hcomp_id2_id1 α h

theorem comp1_congr {C : Strict2Cat.{u}} {f1 f2 g1 g2 : C.Cell1}
    (hf : f1 = f2) (hg : g1 = g2)
    (h1 : C.tgt1 f1 = C.src1 g1) (h2 : C.tgt1 f2 = C.src1 g2) :
    C.comp1 f1 g1 h1 = C.comp1 f2 g2 h2 := by
  subst hf; subst hg; rfl

theorem vcomp_congr {C : Strict2Cat.{u}} {α1 α2 β1 β2 : C.Cell2}
    (hα : α1 = α2) (hβ : β1 = β2)
    (h1 : C.tgt2 α1 = C.src2 β1) (h2 : C.tgt2 α2 = C.src2 β2) :
    C.vcomp α1 β1 h1 = C.vcomp α2 β2 h2 := by
  subst hα; subst hβ; rfl

theorem hcomp_congr {C : Strict2Cat.{u}} {α1 α2 β1 β2 : C.Cell2}
    (hα : α1 = α2) (hβ : β1 = β2)
    (h1 : C.tgt1 (C.src2 α1) = C.src1 (C.src2 β1))
    (h2 : C.tgt1 (C.src2 α2) = C.src1 (C.src2 β2)) :
    C.hcomp α1 β1 h1 = C.hcomp α2 β2 h2 := by
  subst hα; subst hβ; rfl

/-- If `P` is exponentiable in `2-Cat`, then `P^*` preserves pushouts in `2-Cat / B`. -/
theorem pushout_exists_of_exponentiable {E B : Strict2Cat.{u}} {P : Strict2Functor E B}
    (hExp : IsExponentiable2 P)
    {Y0 Y1 Y2 Y : Slice2Obj B}
    (j1 : Slice2Hom Y0 Y1) (j2 : Slice2Hom Y0 Y2)
    (i1 : Slice2Hom Y1 Y) (i2 : Slice2Hom Y2 Y)
    (hPush : ∀ (R : Slice2Obj B) (H1 : Slice2Hom Y1 R) (H2 : Slice2Hom Y2 R),
      compSlice2Hom j1 H1 = compSlice2Hom j2 H2 →
      ∃ H : Slice2Hom Y R, compSlice2Hom i1 H = H1 ∧ compSlice2Hom i2 H = H2)
    (Q : Slice2Obj E)
    (G1 : Slice2Hom (pullback2Obj P Y1) Q) (G2 : Slice2Hom (pullback2Obj P Y2) Q)
    (hCompat : compSlice2Hom (pullback2Map P j1) G1 = compSlice2Hom (pullback2Map P j2) G2) :
    ∃ G : Slice2Hom (pullback2Obj P Y) Q,
      compSlice2Hom (pullback2Map P i1) G = G1 ∧
      compSlice2Hom (pullback2Map P i2) G = G2 := by
  rcases hExp Q with ⟨R, counit, hUniv⟩
  rcases hUniv Y1 G1 with ⟨H1, hH1, _⟩
  rcases hUniv Y2 G2 with ⟨H2, hH2, _⟩
  have hEq0 : compSlice2Hom j1 H1 = compSlice2Hom j2 H2 := by
    rcases hUniv Y0 (compSlice2Hom (pullback2Map P j1) G1) with ⟨H0, _, hUniq0⟩
    have h1 : compSlice2Hom j1 H1 = H0 := hUniq0 (compSlice2Hom j1 H1) (by
      rw [pullback2Map_comp, compSlice2Hom_assoc, hH1])
    have h2 : compSlice2Hom j2 H2 = H0 := hUniq0 (compSlice2Hom j2 H2) (by
      rw [pullback2Map_comp, compSlice2Hom_assoc, hH2, ← hCompat])
    exact h1.trans h2.symm
  rcases hPush R H1 H2 hEq0 with ⟨H, hHi1, hHi2⟩
  refine ⟨compSlice2Hom (pullback2Map P H) counit, ?_, ?_⟩
  · rw [← compSlice2Hom_assoc, ← pullback2Map_comp, hHi1, hH1]
  · rw [← compSlice2Hom_assoc, ← pullback2Map_comp, hHi2, hH2]

/-- Setoid generated by a binary relation via `Relation.EqvGen`. -/
def eqvSetoid {α : Type u} (r : α → α → Prop) : Setoid α where
  r := Relation.EqvGen r
  iseqv := Relation.EqvGen.is_equivalence r

/-! ## Section 1: Part 1 — `IsExponentiable2 P → IsConduche1 P` -/

/-- The walking 0-cell strict 2-category `G0`. -/
def G0Cat : Strict2Cat.{u} where
  Obj := PUnit.{u+1}
  Cell1 := PUnit.{u+1}
  Cell2 := PUnit.{u+1}
  src1 _ := PUnit.unit
  tgt1 _ := PUnit.unit
  id1 _ := PUnit.unit
  comp1 _ _ _ := PUnit.unit
  src1_id _ := rfl
  tgt1_id _ := rfl
  src1_comp _ _ _ := rfl
  tgt1_comp _ _ _ := rfl
  id1_comp _ _ := rfl
  comp1_id _ _ := rfl
  comp1_assoc _ _ _ _ _ _ _ := rfl
  src2 _ := PUnit.unit
  tgt2 _ := PUnit.unit
  src1_src2_eq_tgt2 _ := rfl
  tgt1_src2_eq_tgt2 _ := rfl
  id2 _ := PUnit.unit
  vcomp _ _ _ := PUnit.unit
  hcomp _ _ _ := PUnit.unit
  src2_id _ := rfl
  tgt2_id _ := rfl
  src2_vcomp _ _ _ := rfl
  tgt2_vcomp _ _ _ := rfl
  id2_vcomp _ _ := rfl
  vcomp_id2 _ _ := rfl
  vcomp_assoc _ _ _ _ _ _ _ := rfl
  src2_hcomp _ _ _ := rfl
  tgt2_hcomp _ _ _ _ := rfl
  hcomp_id2 _ _ _ _ := rfl
  id2_id1_hcomp _ _ := rfl
  hcomp_id2_id1 _ _ := rfl
  hcomp_assoc _ _ _ _ _ _ _ := rfl
  interchange _ _ _ _ _ _ _ _ _ _ := rfl

inductive G1Obj : Type u
  | o0 | o1

inductive G1Cell1 : Type u
  | id0 | id1 | arr

def G1_src1 : G1Cell1.{u} → G1Obj.{u}
  | .id0 => .o0
  | .id1 => .o1
  | .arr => .o0

def G1_tgt1 : G1Cell1.{u} → G1Obj.{u}
  | .id0 => .o0
  | .id1 => .o1
  | .arr => .o1

def G1_id1 : G1Obj.{u} → G1Cell1.{u}
  | .o0 => .id0
  | .o1 => .id1

def G1_comp1 : (f g : G1Cell1.{u}) → G1_tgt1 f = G1_src1 g → G1Cell1.{u}
  | .id0, g, _ => g
  | .id1, g, _ => g
  | .arr, .id1, _ => .arr
  | .arr, .id0, h => nomatch h
  | .arr, .arr, h => nomatch h

def G1SmallCat : SmallCat.{u} where
  Obj := G1Obj.{u}
  Mor := G1Cell1.{u}
  src := G1_src1
  tgt := G1_tgt1
  id := G1_id1
  comp := G1_comp1
  src_id x := by cases x <;> rfl
  tgt_id x := by cases x <;> rfl
  src_comp f g h := by cases f <;> cases g <;> first | rfl | cases h
  tgt_comp f g h := by cases f <;> cases g <;> first | rfl | cases h
  id_comp f h := by cases f <;> rfl
  comp_id f h := by cases f <;> rfl
  comp_assoc f g k h1 _ _ _ := by
    cases f <;> cases g <;> cases k <;> first | rfl | cases h1

def G1Cat : Strict2Cat.{u} := disc2Cat G1SmallCat.{u}

inductive H2Obj : Type u
  | o0 | o1 | o2

inductive H2Cell1 : Type u
  | id0 | id1 | id2 | a01 | a12 | a02

def H2_src1 : H2Cell1.{u} → H2Obj.{u}
  | .id0 => .o0
  | .id1 => .o1
  | .id2 => .o2
  | .a01 => .o0
  | .a12 => .o1
  | .a02 => .o0

def H2_tgt1 : H2Cell1.{u} → H2Obj.{u}
  | .id0 => .o0
  | .id1 => .o1
  | .id2 => .o2
  | .a01 => .o1
  | .a12 => .o2
  | .a02 => .o2

def H2_id1 : H2Obj.{u} → H2Cell1.{u}
  | .o0 => .id0
  | .o1 => .id1
  | .o2 => .id2

def H2_comp1 : (f g : H2Cell1.{u}) → H2_tgt1 f = H2_src1 g → H2Cell1.{u}
  | .id0, g, _ => g
  | .id1, g, _ => g
  | .id2, g, _ => g
  | .a01, .id1, _ => .a01
  | .a01, .a12, _ => .a02
  | .a12, .id2, _ => .a12
  | .a02, .id2, _ => .a02
  | .a01, .id0, h => nomatch h
  | .a01, .id2, h => nomatch h
  | .a01, .a01, h => nomatch h
  | .a01, .a02, h => nomatch h
  | .a12, .id0, h => nomatch h
  | .a12, .id1, h => nomatch h
  | .a12, .a01, h => nomatch h
  | .a12, .a12, h => nomatch h
  | .a12, .a02, h => nomatch h
  | .a02, .id0, h => nomatch h
  | .a02, .id1, h => nomatch h
  | .a02, .a01, h => nomatch h
  | .a02, .a12, h => nomatch h
  | .a02, .a02, h => nomatch h

def H2SmallCat : SmallCat.{u} where
  Obj := H2Obj.{u}
  Mor := H2Cell1.{u}
  src := H2_src1
  tgt := H2_tgt1
  id := H2_id1
  comp := H2_comp1
  src_id x := by cases x <;> rfl
  tgt_id x := by cases x <;> rfl
  src_comp f g h := by cases f <;> cases g <;> first | rfl | cases h
  tgt_comp f g h := by cases f <;> cases g <;> first | rfl | cases h
  id_comp f h := by cases f <;> rfl
  comp_id f h := by cases f <;> rfl
  comp_assoc f g k h1 h2 h3 _ := by
    cases f <;> cases g <;> cases k <;> dsimp [H2_tgt1, H2_src1, H2_comp1] at h1 h2 h3 ⊢ <;> first | rfl | contradiction

def H2Cat : Strict2Cat.{u} := disc2Cat H2SmallCat.{u}

/-- Helper: build a strict 2-functor out of a locally discrete 2-category `disc2Cat C`. -/
def disc2ToStrict {C : SmallCat.{u}} {B : Strict2Cat.{u}}
    (mO : C.Obj → B.Obj) (m1 : C.Mor → B.Cell1)
    (hsrc : ∀ f, B.src1 (m1 f) = mO (C.src f))
    (htgt : ∀ f, B.tgt1 (m1 f) = mO (C.tgt f))
    (hid : ∀ x, m1 (C.id x) = B.id1 (mO x))
    (hcomp : ∀ f g h h', m1 (C.comp f g h) = B.comp1 (m1 f) (m1 g) h') :
    Strict2Functor (disc2Cat C) B where
  mapObj := mO
  map1 := m1
  map2 f := B.id2 (m1 f)
  map1_src := hsrc
  map1_tgt := htgt
  map1_id := hid
  map1_comp := hcomp
  map2_src f := B.src2_id (m1 f)
  map2_tgt f := B.tgt2_id (m1 f)
  map2_id _ := rfl
  map2_vcomp f g h h' := by
    cases h
    exact (vcomp_id_left B (B.id2 (m1 f)) (m1 f) (B.src2_id (m1 f)).symm h').symm
  map2_hcomp f g h h' := by
    have h1 : B.tgt1 (m1 f) = B.src1 (m1 g) := (htgt f).trans ((congrArg mO h).trans (hsrc g).symm)
    exact (congrArg B.id2 (hcomp f g h h1)).trans (B.hcomp_id2 (m1 f) (m1 g) h' h1).symm

def G0Fun {B : Strict2Cat.{u}} (b : B.Obj) : Strict2Functor G0Cat.{u} B where
  mapObj _ := b
  map1 _ := B.id1 b
  map2 _ := B.id2 (B.id1 b)
  map1_src _ := B.src1_id b
  map1_tgt _ := B.tgt1_id b
  map1_id _ := rfl
  map1_comp _ _ _ h' := (comp1_id_left B (B.id1 b) b (B.src1_id b).symm h').symm
  map2_src _ := B.src2_id (B.id1 b)
  map2_tgt _ := B.tgt2_id (B.id1 b)
  map2_id _ := rfl
  map2_vcomp _ _ _ h' := (vcomp_id_left B (B.id2 (B.id1 b)) (B.id1 b) (B.src2_id _).symm h').symm
  map2_hcomp _ _ _ h' := by
    have h1 : B.tgt1 (B.id1 b) = B.src1 (B.id1 b) := by rw [B.tgt1_id, B.src1_id]
    rw [B.hcomp_id2 (B.id1 b) (B.id1 b) h' h1, comp1_id_left B (B.id1 b) b (B.src1_id b).symm h1]

def G1Fun {B : Strict2Cat.{u}} (u : B.Cell1) : Strict2Functor G1Cat.{u} B :=
  disc2ToStrict
    (fun | .o0 => B.src1 u | .o1 => B.tgt1 u)
    (fun | .id0 => B.id1 (B.src1 u) | .id1 => B.id1 (B.tgt1 u) | .arr => u)
    (fun f => by cases f; exact B.src1_id _; exact B.src1_id _; rfl)
    (fun f => by cases f; exact B.tgt1_id _; exact B.tgt1_id _; rfl)
    (fun x => by cases x <;> rfl)
    (fun f g h h' => by
      cases f <;> cases g <;> try (cases h)
      · exact (comp1_id_left B _ _ (B.src1_id _).symm h').symm
      · exact (comp1_id_left B u _ rfl h').symm
      · exact (comp1_id_left B _ _ (B.src1_id _).symm h').symm
      · exact (comp1_id_right B u _ rfl h').symm)

def H2Fun {B : Strict2Cat.{u}} (u v : B.Cell1) (huv : B.tgt1 u = B.src1 v) :
    Strict2Functor H2Cat.{u} B :=
  disc2ToStrict
    (fun | .o0 => B.src1 u | .o1 => B.tgt1 u | .o2 => B.tgt1 v)
    (fun
      | .id0 => B.id1 (B.src1 u)
      | .id1 => B.id1 (B.tgt1 u)
      | .id2 => B.id1 (B.tgt1 v)
      | .a01 => u
      | .a12 => v
      | .a02 => B.comp1 u v huv)
    (fun f => by
      cases f
      · exact B.src1_id _
      · exact B.src1_id _
      · exact B.src1_id _
      · rfl
      · exact huv.symm
      · exact B.src1_comp u v huv)
    (fun f => by
      cases f
      · exact B.tgt1_id _
      · exact B.tgt1_id _
      · exact B.tgt1_id _
      · rfl
      · rfl
      · exact B.tgt1_comp u v huv)
    (fun x => by cases x <;> rfl)
    (fun f g h h' => by
      cases f <;> cases g <;> try (cases h)
      · exact (comp1_id_left B _ _ (B.src1_id _).symm h').symm
      · exact (comp1_id_left B u _ rfl h').symm
      · exact (comp1_id_left B (B.comp1 u v huv) _ (B.src1_comp u v huv).symm h').symm
      · exact (comp1_id_left B _ _ (B.src1_id _).symm h').symm
      · exact (comp1_id_left B v _ huv h').symm
      · exact (comp1_id_left B _ _ (B.src1_id _).symm h').symm
      · exact (comp1_id_right B u _ rfl h').symm
      · rfl
      · exact (comp1_id_right B v _ rfl h').symm
      · exact (comp1_id_right B (B.comp1 u v huv) _ (B.tgt1_comp u v huv).symm h').symm)

def G0Slice {B : Strict2Cat.{u}} (b : B.Obj) : Slice2Obj B := ⟨G0Cat.{u}, G0Fun b⟩
def G1Slice {B : Strict2Cat.{u}} (u : B.Cell1) : Slice2Obj B := ⟨G1Cat.{u}, G1Fun u⟩
def H2Slice {B : Strict2Cat.{u}} (u v : B.Cell1) (huv : B.tgt1 u = B.src1 v) : Slice2Obj B :=
  ⟨H2Cat.{u}, H2Fun u v huv⟩

def G0ToG1Left {B : Strict2Cat.{u}} (u : B.Cell1) :
    Slice2Hom (G0Slice (B.tgt1 u)) (G1Slice u) where
  functor :=
    { mapObj := fun _ => .o1
      map1 := fun _ => .id1
      map2 := fun _ => .id1
      map1_src := fun _ => rfl
      map1_tgt := fun _ => rfl
      map1_id := fun _ => rfl
      map1_comp := fun _ _ _ _ => rfl
      map2_src := fun _ => rfl
      map2_tgt := fun _ => rfl
      map2_id := fun _ => rfl
      map2_vcomp := fun _ _ _ _ => rfl
      map2_hcomp := fun _ _ _ _ => rfl }
  comm := by apply Strict2Functor.ext <;> intro x <;> rfl

def G0ToG1Right {B : Strict2Cat.{u}} (u v : B.Cell1) (huv : B.tgt1 u = B.src1 v) :
    Slice2Hom (G0Slice (B.tgt1 u)) (G1Slice v) where
  functor :=
    { mapObj := fun _ => .o0
      map1 := fun _ => .id0
      map2 := fun _ => .id0
      map1_src := fun _ => rfl
      map1_tgt := fun _ => rfl
      map1_id := fun _ => rfl
      map1_comp := fun _ _ _ _ => rfl
      map2_src := fun _ => rfl
      map2_tgt := fun _ => rfl
      map2_id := fun _ => rfl
      map2_vcomp := fun _ _ _ _ => rfl
      map2_hcomp := fun _ _ _ _ => rfl }
  comm := by
    apply Strict2Functor.ext
    · intro _; exact huv.symm
    · intro _; exact congrArg B.id1 huv.symm
    · intro _; exact congrArg (fun x => B.id2 (B.id1 x)) huv.symm

def G1LeftToH2 {B : Strict2Cat.{u}} (u v : B.Cell1) (huv : B.tgt1 u = B.src1 v) :
    Slice2Hom (G1Slice u) (H2Slice u v huv) where
  functor := disc2ToStrict
    (fun | .o0 => .o0 | .o1 => .o1)
    (fun | .id0 => .id0 | .id1 => .id1 | .arr => .a01)
    (fun f => by cases f <;> rfl)
    (fun f => by cases f <;> rfl)
    (fun x => by cases x <;> rfl)
    (fun f g h _ => by cases f <;> cases g <;> first | rfl | cases h)
  comm := by apply Strict2Functor.ext <;> intro x <;> cases x <;> rfl

def G1RightToH2 {B : Strict2Cat.{u}} (u v : B.Cell1) (huv : B.tgt1 u = B.src1 v) :
    Slice2Hom (G1Slice v) (H2Slice u v huv) where
  functor := disc2ToStrict
    (fun | .o0 => .o1 | .o1 => .o2)
    (fun | .id0 => .id1 | .id1 => .id2 | .arr => .a12)
    (fun f => by cases f <;> rfl)
    (fun f => by cases f <;> rfl)
    (fun x => by cases x <;> rfl)
    (fun f g h _ => by cases f <;> cases g <;> first | rfl | cases h)
  comm := by
    apply Strict2Functor.ext
    · intro x; cases x
      · exact huv
      · rfl
    · intro f; cases f
      · exact congrArg B.id1 huv
      · rfl
      · rfl
    · intro f; cases f
      · exact congrArg (fun x => B.id2 (B.id1 x)) huv
      · rfl
      · rfl

theorem H2_pushout {B : Strict2Cat.{u}} (u v : B.Cell1) (huv : B.tgt1 u = B.src1 v)
    (R : Slice2Obj B)
    (H1 : Slice2Hom (G1Slice u) R) (H2 : Slice2Hom (G1Slice v) R)
    (hEq : compSlice2Hom (G0ToG1Left u) H1 = compSlice2Hom (G0ToG1Right u v huv) H2) :
    ∃ H : Slice2Hom (H2Slice u v huv) R,
      compSlice2Hom (G1LeftToH2 u v huv) H = H1 ∧
      compSlice2Hom (G1RightToH2 u v huv) H = H2 := by
  have hMid : H1.functor.mapObj G1Obj.o1 = H2.functor.mapObj G1Obj.o0 :=
    congrArg (fun F : Slice2Hom _ R => F.functor.mapObj PUnit.unit) hEq
  let f1 : R.dom.Cell1 := H1.functor.map1 G1Cell1.arr
  let f2 : R.dom.Cell1 := H2.functor.map1 G1Cell1.arr
  have hf1_src : R.dom.src1 f1 = H1.functor.mapObj G1Obj.o0 := H1.functor.map1_src G1Cell1.arr
  have hf1_tgt : R.dom.tgt1 f1 = H1.functor.mapObj G1Obj.o1 := H1.functor.map1_tgt G1Cell1.arr
  have hf2_src : R.dom.src1 f2 = H2.functor.mapObj G1Obj.o0 := H2.functor.map1_src G1Cell1.arr
  have hf2_tgt : R.dom.tgt1 f2 = H2.functor.mapObj G1Obj.o1 := H2.functor.map1_tgt G1Cell1.arr
  have hf12 : R.dom.tgt1 f1 = R.dom.src1 f2 := hf1_tgt.trans (hMid.trans hf2_src.symm)
  have h1_id0 : H1.functor.map1 G1Cell1.id0 = R.dom.id1 (H1.functor.mapObj G1Obj.o0) :=
    H1.functor.map1_id G1Obj.o0
  have h1_id1 : H1.functor.map1 G1Cell1.id1 = R.dom.id1 (H1.functor.mapObj G1Obj.o1) :=
    H1.functor.map1_id G1Obj.o1
  have h2_id0 : H2.functor.map1 G1Cell1.id0 = R.dom.id1 (H2.functor.mapObj G1Obj.o0) :=
    H2.functor.map1_id G1Obj.o0
  have h2_id1 : H2.functor.map1 G1Cell1.id1 = R.dom.id1 (H2.functor.mapObj G1Obj.o1) :=
    H2.functor.map1_id G1Obj.o1
  let Hfun : Strict2Functor H2Cat.{u} R.dom :=
    disc2ToStrict
      (fun
        | .o0 => H1.functor.mapObj G1Obj.o0
        | .o1 => H1.functor.mapObj G1Obj.o1
        | .o2 => H2.functor.mapObj G1Obj.o1)
      (fun
        | .id0 => R.dom.id1 (H1.functor.mapObj G1Obj.o0)
        | .id1 => R.dom.id1 (H1.functor.mapObj G1Obj.o1)
        | .id2 => R.dom.id1 (H2.functor.mapObj G1Obj.o1)
        | .a01 => f1
        | .a12 => f2
        | .a02 => R.dom.comp1 f1 f2 hf12)
      (fun f => by
        cases f
        · exact R.dom.src1_id _
        · exact R.dom.src1_id _
        · exact R.dom.src1_id _
        · exact hf1_src
        · exact hf2_src.trans hMid.symm
        · exact (R.dom.src1_comp f1 f2 hf12).trans hf1_src)
      (fun f => by
        cases f
        · exact R.dom.tgt1_id _
        · exact R.dom.tgt1_id _
        · exact R.dom.tgt1_id _
        · exact hf1_tgt
        · exact hf2_tgt
        · exact (R.dom.tgt1_comp f1 f2 hf12).trans hf2_tgt)
      (fun x => by cases x <;> rfl)
      (fun f g h h' => by
        cases f <;> cases g <;> try (cases h)
        · exact (comp1_id_left R.dom _ _ (R.dom.src1_id _).symm h').symm
        · exact (comp1_id_left R.dom f1 _ hf1_src.symm h').symm
        · exact (comp1_id_left R.dom (R.dom.comp1 f1 f2 hf12) _
            ((R.dom.src1_comp f1 f2 hf12).trans hf1_src).symm h').symm
        · exact (comp1_id_left R.dom _ _ (R.dom.src1_id _).symm h').symm
        · exact (comp1_id_left R.dom f2 _ (hf2_src.trans hMid.symm).symm h').symm
        · exact (comp1_id_left R.dom _ _ (R.dom.src1_id _).symm h').symm
        · exact (comp1_id_right R.dom f1 _ hf1_tgt.symm h').symm
        · rfl
        · exact (comp1_id_right R.dom f2 _ hf2_tgt.symm h').symm
        · exact (comp1_id_right R.dom (R.dom.comp1 f1 f2 hf12) _
            ((R.dom.tgt1_comp f1 f2 hf12).trans hf2_tgt).symm h').symm)
  have hc1_obj : ∀ x, R.proj.mapObj (H1.functor.mapObj x) = (G1Fun u).mapObj x :=
    fun x => congrArg (fun F : Strict2Functor G1Cat B => F.mapObj x) H1.comm
  have hc2_obj : ∀ x, R.proj.mapObj (H2.functor.mapObj x) = (G1Fun v).mapObj x :=
    fun x => congrArg (fun F : Strict2Functor G1Cat B => F.mapObj x) H2.comm
  have hc1_1 : ∀ f, R.proj.map1 (H1.functor.map1 f) = (G1Fun u).map1 f :=
    fun f => congrArg (fun F : Strict2Functor G1Cat B => F.map1 f) H1.comm
  have hc2_1 : ∀ f, R.proj.map1 (H2.functor.map1 f) = (G1Fun v).map1 f :=
    fun f => congrArg (fun F : Strict2Functor G1Cat B => F.map1 f) H2.comm
  have hMap1 : ∀ f : H2Cell1, R.proj.map1 (Hfun.map1 f) = (H2Fun u v huv).map1 f := by
    intro f; cases f
    · exact (R.proj.map1_id _).trans (congrArg B.id1 (hc1_obj G1Obj.o0))
    · exact (R.proj.map1_id _).trans (congrArg B.id1 (hc1_obj G1Obj.o1))
    · exact (R.proj.map1_id _).trans (congrArg B.id1 (hc2_obj G1Obj.o1))
    · exact hc1_1 G1Cell1.arr
    · exact hc2_1 G1Cell1.arr
    · have hu : R.proj.map1 f1 = u := hc1_1 G1Cell1.arr
      have hv : R.proj.map1 f2 = v := hc2_1 G1Cell1.arr
      have hB : B.tgt1 (R.proj.map1 f1) = B.src1 (R.proj.map1 f2) := by rw [hu, hv]; exact huv
      exact (R.proj.map1_comp f1 f2 hf12 hB).trans (comp1_congr hu hv hB huv)
  have hComm : comp2Fun Hfun R.proj = H2Fun u v huv := by
    apply Strict2Functor.ext
    · intro x; cases x
      · exact hc1_obj G1Obj.o0
      · exact hc1_obj G1Obj.o1
      · exact hc2_obj G1Obj.o1
    · intro f; exact hMap1 f
    · intro f
      change R.proj.map2 (R.dom.id2 (Hfun.map1 f)) = B.id2 ((H2Fun u v huv).map1 f)
      rw [R.proj.map2_id, hMap1 f]
  refine ⟨⟨Hfun, hComm⟩, ?_, ?_⟩
  · apply Slice2Hom.ext; apply Strict2Functor.ext
    · intro x; cases x <;> rfl
    · intro f; cases f
      · exact h1_id0.symm
      · exact h1_id1.symm
      · rfl
    · intro f; cases f
      · change R.dom.id2 (R.dom.id1 (H1.functor.mapObj G1Obj.o0)) = H1.functor.map2 G1Cell1.id0
        rw [← h1_id0]; exact (H1.functor.map2_id G1Cell1.id0).symm
      · change R.dom.id2 (R.dom.id1 (H1.functor.mapObj G1Obj.o1)) = H1.functor.map2 G1Cell1.id1
        rw [← h1_id1]; exact (H1.functor.map2_id G1Cell1.id1).symm
      · exact (H1.functor.map2_id G1Cell1.arr).symm
  · apply Slice2Hom.ext; apply Strict2Functor.ext
    · intro x; cases x
      · exact hMid
      · rfl
    · intro f; cases f
      · change R.dom.id1 (H1.functor.mapObj G1Obj.o1) = H2.functor.map1 G1Cell1.id0
        rw [hMid]; exact h2_id0.symm
      · exact h2_id1.symm
      · rfl
    · intro f; cases f
      · change R.dom.id2 (R.dom.id1 (H1.functor.mapObj G1Obj.o1)) = H2.functor.map2 G1Cell1.id0
        rw [hMid, ← h2_id0]; exact (H2.functor.map2_id G1Cell1.id0).symm
      · change R.dom.id2 (R.dom.id1 (H2.functor.mapObj G1Obj.o1)) = H2.functor.map2 G1Cell1.id1
        rw [← h2_id1]; exact (H2.functor.map2_id G1Cell1.id1).symm
      · exact (H2.functor.map2_id G1Cell1.arr).symm

/-- Helper: left-whiskering a `Fact1` by a fiber 1-cell over `id1 (src1 u)`. -/
def fact1_precomp {E B : Strict2Cat.{u}} {P : Strict2Functor E B}
    {k w : E.Cell1} {u v : B.Cell1} (hkw : E.tgt1 k = E.src1 w)
    (hk : P.map1 k = B.id1 (B.src1 u)) (F : Fact1 P w u v) :
    Fact1 P (E.comp1 k w hkw) u v :=
  have hkf : E.tgt1 k = E.src1 F.f := by
    have hs := congrArg E.src1 F.eq_w
    rw [E.src1_comp] at hs
    exact hkw.trans hs.symm
  have hkf_g : E.tgt1 (E.comp1 k F.f hkf) = E.src1 F.g := by
    rw [E.tgt1_comp]; exact F.comp_ok
  { f := E.comp1 k F.f hkf
    g := F.g
    comp_ok := hkf_g
    eq_w := by
      have h1 : E.tgt1 k = E.src1 (E.comp1 F.f F.g F.comp_ok) := by rw [F.eq_w]; exact hkw
      rw [E.comp1_assoc k F.f F.g hkf hkf_g F.comp_ok h1]
      exact comp1_congr rfl F.eq_w h1 hkw
    map_f := by
      have hB : B.tgt1 (P.map1 k) = B.src1 (P.map1 F.f) := by rw [P.map1_tgt, P.map1_src, hkf]
      have hB' : B.tgt1 (B.id1 (B.src1 u)) = B.src1 u := by rw [B.tgt1_id]
      rw [P.map1_comp k F.f hkf hB, comp1_congr hk F.map_f hB hB']
      exact B.id1_comp u hB'
    map_g := F.map_g }

/-- Helper: right-whiskering a `Fact1` by a fiber 1-cell over `id1 (tgt1 v)`. -/
def fact1_postcomp {E B : Strict2Cat.{u}} {P : Strict2Functor E B}
    {w k : E.Cell1} {u v : B.Cell1} (hwk : E.tgt1 w = E.src1 k)
    (hk : P.map1 k = B.id1 (B.tgt1 v)) (F : Fact1 P w u v) :
    Fact1 P (E.comp1 w k hwk) u v :=
  have hgk : E.tgt1 F.g = E.src1 k := by
    have ht := congrArg E.tgt1 F.eq_w
    rw [E.tgt1_comp] at ht
    exact ht.trans hwk
  have hf_gk : E.tgt1 F.f = E.src1 (E.comp1 F.g k hgk) := by
    rw [E.src1_comp]; exact F.comp_ok
  { f := F.f
    g := E.comp1 F.g k hgk
    comp_ok := hf_gk
    eq_w := by
      have h1 : E.tgt1 (E.comp1 F.f F.g F.comp_ok) = E.src1 k := by rw [F.eq_w]; exact hwk
      rw [← E.comp1_assoc F.f F.g k F.comp_ok h1 hgk hf_gk]
      exact comp1_congr F.eq_w rfl h1 hwk
    map_f := F.map_f
    map_g := by
      have hB : B.tgt1 (P.map1 F.g) = B.src1 (P.map1 k) := by rw [P.map1_tgt, P.map1_src, hgk]
      have hB' : B.tgt1 v = B.src1 (B.id1 (B.tgt1 v)) := by rw [B.src1_id]
      rw [P.map1_comp F.g k hgk hB, comp1_congr F.map_g hk hB hB']
      exact B.comp1_id v hB' }

theorem Fact1.ext {E B : Strict2Cat.{u}} {P : Strict2Functor E B}
    {w : E.Cell1} {u v : B.Cell1} {F1 F2 : Fact1 P w u v}
    (hf : F1.f = F2.f) (hg : F1.g = F2.g) : F1 = F2 := by
  cases F1; cases F2; simp only at hf hg; subst hf; subst hg; rfl

/-- Part 1a: Existence of 1-cell factorizations for exponentiable 2-functors. -/
theorem conduche1_exists {E B : Strict2Cat.{u}} {P : Strict2Functor E B}
    (hExp : IsExponentiable2 P)
    (w : E.Cell1) (u v : B.Cell1) (huv : B.tgt1 u = B.src1 v)
    (hw : P.map1 w = B.comp1 u v huv) :
    Nonempty (Fact1 P w u v) := by
  let PB := Pullback2Cat P (H2Fun u v huv)
  let Cell1Pred (p : PB.Cell1) : Prop := p.1.2 = H2Cell1.a02 → Nonempty (Fact1 P p.1.1 u v)
  have hPred_comp : ∀ (p q : PB.Cell1) (h : PB.tgt1 p = PB.src1 q),
      Cell1Pred p → Cell1Pred q → Cell1Pred (PB.comp1 p q h) := by
    rintro ⟨⟨p1, p2⟩, hp_eq⟩ ⟨⟨q1, q2⟩, hq_eq⟩ h hp hq hcomp
    have hE : E.tgt1 p1 = E.src1 q1 := congrArg (fun x => x.1.1) h
    have hH : H2_tgt1 p2 = H2_src1 q2 := congrArg (fun x => x.1.2) h
    cases p2 <;> cases q2 <;> try (cases hH) <;> try (cases hcomp)
    · rcases hq rfl with ⟨F⟩
      exact ⟨fact1_precomp hE hp_eq F⟩
    · exact ⟨⟨p1, q1, hE, rfl, hp_eq, hq_eq⟩⟩
    · rcases hp rfl with ⟨F⟩
      exact ⟨fact1_postcomp hE hq_eq F⟩
  let Q1Dom : Strict2Cat.{u} :=
    { Obj := PB.Obj
      Cell1 := { p : PB.Cell1 // Cell1Pred p }
      Cell2 := { α : PB.Cell2 // Cell1Pred (PB.src2 α) ∧ Cell1Pred (PB.tgt2 α) }
      src1 := fun p => PB.src1 p.1
      tgt1 := fun p => PB.tgt1 p.1
      id1 := fun x => ⟨PB.id1 x, fun h => by
        rcases x with ⟨⟨x1, x2⟩, hx⟩; cases x2 <;> cases h⟩
      comp1 := fun p q h => ⟨PB.comp1 p.1 q.1 h, hPred_comp p.1 q.1 h p.2 q.2⟩
      src1_id := fun x => PB.src1_id x
      tgt1_id := fun x => PB.tgt1_id x
      src1_comp := fun p q h => PB.src1_comp p.1 q.1 h
      tgt1_comp := fun p q h => PB.tgt1_comp p.1 q.1 h
      id1_comp := fun p h => Subtype.ext (PB.id1_comp p.1 h)
      comp1_id := fun p h => Subtype.ext (PB.comp1_id p.1 h)
      comp1_assoc := fun p q k h1 h2 h3 h4 => Subtype.ext (PB.comp1_assoc p.1 q.1 k.1 h1 h2 h3 h4)
      src2 := fun α => ⟨PB.src2 α.1, α.2.1⟩
      tgt2 := fun α => ⟨PB.tgt2 α.1, α.2.2⟩
      src1_src2_eq_tgt2 := fun α => PB.src1_src2_eq_tgt2 α.1
      tgt1_src2_eq_tgt2 := fun α => PB.tgt1_src2_eq_tgt2 α.1
      id2 := fun p => ⟨PB.id2 p.1, by rw [PB.src2_id]; exact p.2, by rw [PB.tgt2_id]; exact p.2⟩
      vcomp := fun α β h => ⟨PB.vcomp α.1 β.1 (congrArg Subtype.val h),
        by rw [PB.src2_vcomp]; exact α.2.1, by rw [PB.tgt2_vcomp]; exact β.2.2⟩
      hcomp := fun α β h => ⟨PB.hcomp α.1 β.1 h,
        by
          rw [PB.src2_hcomp]
          exact hPred_comp (PB.src2 α.1) (PB.src2 β.1) h α.2.1 β.2.1,
        by
          have h' : PB.tgt1 (PB.tgt2 α.1) = PB.src1 (PB.tgt2 β.1) := by
            rw [← PB.tgt1_src2_eq_tgt2, ← PB.src1_src2_eq_tgt2]; exact h
          rw [PB.tgt2_hcomp α.1 β.1 h h']
          exact hPred_comp (PB.tgt2 α.1) (PB.tgt2 β.1) h' α.2.2 β.2.2⟩
      src2_id := fun p => Subtype.ext (PB.src2_id p.1)
      tgt2_id := fun p => Subtype.ext (PB.tgt2_id p.1)
      src2_vcomp := fun α β h => Subtype.ext (PB.src2_vcomp α.1 β.1 (congrArg Subtype.val h))
      tgt2_vcomp := fun α β h => Subtype.ext (PB.tgt2_vcomp α.1 β.1 (congrArg Subtype.val h))
      id2_vcomp := fun α h => Subtype.ext (PB.id2_vcomp α.1 (congrArg Subtype.val h))
      vcomp_id2 := fun α h => Subtype.ext (PB.vcomp_id2 α.1 (congrArg Subtype.val h))
      vcomp_assoc := fun α β γ h1 h2 h3 h4 =>
        Subtype.ext (PB.vcomp_assoc α.1 β.1 γ.1
          (congrArg Subtype.val h1) (congrArg Subtype.val h2)
          (congrArg Subtype.val h3) (congrArg Subtype.val h4))
      src2_hcomp := fun α β h => Subtype.ext (PB.src2_hcomp α.1 β.1 h)
      tgt2_hcomp := fun α β h h' => Subtype.ext (PB.tgt2_hcomp α.1 β.1 h h')
      hcomp_id2 := fun p q h h' => Subtype.ext (PB.hcomp_id2 p.1 q.1 h h')
      id2_id1_hcomp := fun α h => Subtype.ext (PB.id2_id1_hcomp α.1 h)
      hcomp_id2_id1 := fun α h => Subtype.ext (PB.hcomp_id2_id1 α.1 h)
      hcomp_assoc := fun α β γ h1 h2 h3 h4 =>
        Subtype.ext (PB.hcomp_assoc α.1 β.1 γ.1 h1 h2 h3 h4)
      interchange := fun α1 α2 β1 β2 hα hβ h1 h2 h3 h4 =>
        Subtype.ext (PB.interchange α1.1 α2.1 β1.1 β2.1
          (congrArg Subtype.val hα) (congrArg Subtype.val hβ) h1 h2 h3 (congrArg Subtype.val h4)) }
  let Q1 : Slice2Obj E :=
    { dom := Q1Dom
      proj :=
        { mapObj := fun x => x.1.1
          map1 := fun p => p.1.1.1
          map2 := fun α => α.1.1.1
          map1_src := fun _ => rfl
          map1_tgt := fun _ => rfl
          map1_id := fun _ => rfl
          map1_comp := fun _ _ _ _ => rfl
          map2_src := fun _ => rfl
          map2_tgt := fun _ => rfl
          map2_id := fun _ => rfl
          map2_vcomp := fun _ _ _ _ => rfl
          map2_hcomp := fun _ _ _ _ => rfl } }
  let i1 := G1LeftToH2 u v huv
  let i2 := G1RightToH2 u v huv
  let j1 := G0ToG1Left u
  let j2 := G0ToG1Right u v huv
  let liftLeft : Slice2Hom (pullback2Obj P (G1Slice u)) Q1 :=
    { functor :=
        { mapObj := fun x => (pullback2Map P i1).functor.mapObj x
          map1 := fun p => ⟨(pullback2Map P i1).functor.map1 p, fun h => by
            rcases p with ⟨⟨_, p2⟩, _⟩; cases p2 <;> cases h⟩
          map2 := fun α => ⟨(pullback2Map P i1).functor.map2 α,
            ⟨(fun h => by rcases α with ⟨⟨_, α2⟩, _⟩; cases α2 <;> cases h),
             (fun h => by rcases α with ⟨⟨_, α2⟩, _⟩; cases α2 <;> cases h)⟩⟩
          map1_src := fun p => (pullback2Map P i1).functor.map1_src p
          map1_tgt := fun p => (pullback2Map P i1).functor.map1_tgt p
          map1_id := fun x => Subtype.ext ((pullback2Map P i1).functor.map1_id x)
          map1_comp := fun p q h h' => Subtype.ext ((pullback2Map P i1).functor.map1_comp p q h h')
          map2_src := fun α => Subtype.ext ((pullback2Map P i1).functor.map2_src α)
          map2_tgt := fun α => Subtype.ext ((pullback2Map P i1).functor.map2_tgt α)
          map2_id := fun p => Subtype.ext ((pullback2Map P i1).functor.map2_id p)
          map2_vcomp := fun α β h h' => Subtype.ext ((pullback2Map P i1).functor.map2_vcomp α β h (congrArg Subtype.val h'))
          map2_hcomp := fun α β h h' => Subtype.ext ((pullback2Map P i1).functor.map2_hcomp α β h h') }
      comm := rfl }
  let liftRight : Slice2Hom (pullback2Obj P (G1Slice v)) Q1 :=
    { functor :=
        { mapObj := fun x => (pullback2Map P i2).functor.mapObj x
          map1 := fun p => ⟨(pullback2Map P i2).functor.map1 p, fun h => by
            rcases p with ⟨⟨_, p2⟩, _⟩; cases p2 <;> cases h⟩
          map2 := fun α => ⟨(pullback2Map P i2).functor.map2 α,
            ⟨(fun h => by rcases α with ⟨⟨_, α2⟩, _⟩; cases α2 <;> cases h),
             (fun h => by rcases α with ⟨⟨_, α2⟩, _⟩; cases α2 <;> cases h)⟩⟩
          map1_src := fun p => (pullback2Map P i2).functor.map1_src p
          map1_tgt := fun p => (pullback2Map P i2).functor.map1_tgt p
          map1_id := fun x => Subtype.ext ((pullback2Map P i2).functor.map1_id x)
          map1_comp := fun p q h h' => Subtype.ext ((pullback2Map P i2).functor.map1_comp p q h h')
          map2_src := fun α => Subtype.ext ((pullback2Map P i2).functor.map2_src α)
          map2_tgt := fun α => Subtype.ext ((pullback2Map P i2).functor.map2_tgt α)
          map2_id := fun p => Subtype.ext ((pullback2Map P i2).functor.map2_id p)
          map2_vcomp := fun α β h h' => Subtype.ext ((pullback2Map P i2).functor.map2_vcomp α β h (congrArg Subtype.val h'))
          map2_hcomp := fun α β h h' => Subtype.ext ((pullback2Map P i2).functor.map2_hcomp α β h h') }
      comm := rfl }
  have hCompat : compSlice2Hom (pullback2Map P j1) liftLeft =
      compSlice2Hom (pullback2Map P j2) liftRight := by
    apply Slice2Hom.ext; apply Strict2Functor.ext
    · intro x; exact Subtype.ext rfl
    · intro p; exact Subtype.ext (Subtype.ext rfl)
    · intro α; exact Subtype.ext (Subtype.ext rfl)
  rcases pushout_exists_of_exponentiable hExp j1 j2 i1 i2 (H2_pushout u v huv)
      Q1 liftLeft liftRight hCompat with ⟨G, hG1, hG2⟩
  let wPB : PB.Cell1 := ⟨(w, H2Cell1.a02), hw⟩
  let img := G.functor.map1 wPB
  have hEeq : img.1.1.1 = w :=
    congrArg (fun F : Strict2Functor PB E => F.map1 wPB) G.comm
  have hSrc0 : (G.functor.mapObj (PB.src1 wPB)).1.2 = H2Obj.o0 := by
    have hObj0 : PB.src1 wPB = (pullback2Map P i1).functor.mapObj
        ⟨(E.src1 w, G1Obj.o0), by rw [← P.map1_src, hw, B.src1_comp]; rfl⟩ := Subtype.ext rfl
    rw [hObj0]
    exact congrArg (fun F : Slice2Hom (pullback2Obj P (G1Slice u)) Q1 =>
      (F.functor.mapObj ⟨(E.src1 w, G1Obj.o0), by rw [← P.map1_src, hw, B.src1_comp]; rfl⟩).1.2) hG1
  have hTgt2 : (G.functor.mapObj (PB.tgt1 wPB)).1.2 = H2Obj.o2 := by
    have hObj2 : PB.tgt1 wPB = (pullback2Map P i2).functor.mapObj
        ⟨(E.tgt1 w, G1Obj.o1), by rw [← P.map1_tgt, hw, B.tgt1_comp]; rfl⟩ := Subtype.ext rfl
    rw [hObj2]
    exact congrArg (fun F : Slice2Hom (pullback2Obj P (G1Slice v)) Q1 =>
      (F.functor.mapObj ⟨(E.tgt1 w, G1Obj.o1), by rw [← P.map1_tgt, hw, B.tgt1_comp]; rfl⟩).1.2) hG2
  have hImgSrc : H2_src1 img.1.1.2 = H2Obj.o0 := by
    have hs := congrArg (fun x : PB.Obj => x.1.2) (G.functor.map1_src wPB)
    exact hs.trans hSrc0
  have hImgTgt : H2_tgt1 img.1.1.2 = H2Obj.o2 := by
    have ht := congrArg (fun x : PB.Obj => x.1.2) (G.functor.map1_tgt wPB)
    exact ht.trans hTgt2
  have hImgA02 : img.1.1.2 = H2Cell1.a02 := by
    cases h : img.1.1.2 <;> rw [h] at hImgSrc hImgTgt <;> dsimp [H2_src1, H2_tgt1] at hImgSrc hImgTgt <;> first | rfl | exact H2Obj.noConfusion hImgSrc | exact H2Obj.noConfusion hImgTgt
  have hFac := img.2 hImgA02
  rw [hEeq] at hFac
  exact hFac

/-- Tag type for connectedness of 1-cell factorizations over `H2`. -/
def Tag1 {E B : Strict2Cat.{u}} (P : Strict2Functor E B) (u v : B.Cell1)
    (e : E.Cell1) : H2Cell1.{u} → Type u
  | .a02 => Quotient (eqvSetoid (Fact1Step P (w := e) (u := u) (v := v)))
  | _ => PUnit.{u+1}

/-- Composition of tags along `H2_comp1`. -/
def compTag1 {E B : Strict2Cat.{u}} (P : Strict2Functor E B) (u v : B.Cell1)
    {huv : B.tgt1 u = B.src1 v} :
    (p q : (Pullback2Cat P (H2Fun u v huv)).Cell1) →
    (h : (Pullback2Cat P (H2Fun u v huv)).tgt1 p = (Pullback2Cat P (H2Fun u v huv)).src1 q) →
    Tag1 P u v p.1.1 p.1.2 → Tag1 P u v q.1.1 q.1.2 →
    Tag1 P u v ((Pullback2Cat P (H2Fun u v huv)).comp1 p q h).1.1
      ((Pullback2Cat P (H2Fun u v huv)).comp1 p q h).1.2 := by
  rintro ⟨⟨p1, p2⟩, hp⟩ ⟨⟨q1, q2⟩, hq⟩ h tp tq
  have hE : E.tgt1 p1 = E.src1 q1 := congrArg (fun x => x.1.1) h
  have hH : H2_tgt1 p2 = H2_src1 q2 := congrArg (fun x => x.1.2) h
  cases p2 <;> cases q2 <;> try (cases hH)
  · exact PUnit.unit
  · exact PUnit.unit
  · refine Quotient.lift (fun F => Quotient.mk (eqvSetoid (Fact1Step P)) (fact1_precomp hE hp F)) ?_ tq
    intro F1 F2 hRel
    apply Quotient.sound
    induction hRel with
    | rel a b hab =>
      apply Relation.EqvGen.rel
      rcases hab with ⟨m, h1, h2, hm, hf, hg⟩
      have hpa : E.tgt1 p1 = E.src1 a.f := by
        have hs := congrArg E.src1 a.eq_w; rw [E.src1_comp] at hs; exact hE.trans hs.symm
      have hpb : E.tgt1 p1 = E.src1 b.f := by
        have hs := congrArg E.src1 b.eq_w; rw [E.src1_comp] at hs; exact hE.trans hs.symm
      have h1' : E.tgt1 (fact1_precomp hE hp a).f = E.src1 m := by
        change E.tgt1 (E.comp1 p1 a.f hpa) = E.src1 m; rw [E.tgt1_comp]; exact h1
      refine ⟨m, h1', h2, hm, ?_, hg⟩
      change E.comp1 (E.comp1 p1 a.f hpa) m h1' = E.comp1 p1 b.f hpb
      have ha1 : E.tgt1 p1 = E.src1 (E.comp1 a.f m h1) := by rw [E.src1_comp]; exact hpa
      rw [E.comp1_assoc p1 a.f m hpa h1' h1 ha1]
      exact comp1_congr rfl hf ha1 hpb
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · exact PUnit.unit
  · exact PUnit.unit
  · exact PUnit.unit
  · exact PUnit.unit
  · exact Quotient.mk (eqvSetoid (Fact1Step P)) ⟨p1, q1, hE, rfl, hp, hq⟩
  · exact PUnit.unit
  · refine Quotient.lift (fun F => Quotient.mk (eqvSetoid (Fact1Step P)) (fact1_postcomp hE hq F)) ?_ tp
    intro F1 F2 hRel
    apply Quotient.sound
    induction hRel with
    | rel a b hab =>
      apply Relation.EqvGen.rel
      rcases hab with ⟨m, h1, h2, hm, hf, hg⟩
      have hbq : E.tgt1 b.g = E.src1 q1 := by
        have ht := congrArg E.tgt1 b.eq_w; rw [E.tgt1_comp] at ht; exact ht.trans hE
      have haq : E.tgt1 a.g = E.src1 q1 := by
        have ht := congrArg E.tgt1 a.eq_w; rw [E.tgt1_comp] at ht; exact ht.trans hE
      have h2' : E.tgt1 m = E.src1 (fact1_postcomp hE hq b).g := by
        change E.tgt1 m = E.src1 (E.comp1 b.g q1 hbq); rw [E.src1_comp]; exact h2
      refine ⟨m, h1, h2', hm, hf, ?_⟩
      change E.comp1 m (E.comp1 b.g q1 hbq) h2' = E.comp1 a.g q1 haq
      have hb2 : E.tgt1 (E.comp1 m b.g h2) = E.src1 q1 := by rw [E.tgt1_comp]; exact hbq
      rw [← E.comp1_assoc m b.g q1 h2 hb2 hbq h2']
      exact comp1_congr hg rfl hb2 haq
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

def idTag1 {E B : Strict2Cat.{u}} (P : Strict2Functor E B) (u v : B.Cell1)
    {huv : B.tgt1 u = B.src1 v} (x : (Pullback2Cat P (H2Fun u v huv)).Obj) :
    Tag1 P u v ((Pullback2Cat P (H2Fun u v huv)).id1 x).1.1
      ((Pullback2Cat P (H2Fun u v huv)).id1 x).1.2 := by
  rcases x with ⟨⟨_, x2⟩, _⟩
  cases x2 <;> exact PUnit.unit

theorem sigma_tag1_ext {E B : Strict2Cat.{u}} {P : Strict2Functor E B} {u v : B.Cell1}
    {huv : B.tgt1 u = B.src1 v}
    {x y : Σ p : (Pullback2Cat P (H2Fun u v huv)).Cell1, Tag1 P u v p.1.1 p.1.2}
    (h1 : x.1 = y.1)
    (h2 : h1 ▸ x.2 = y.2) : x = y := by
  cases x; cases y; simp only at h1; subst h1; simp only at h2; subst h2; rfl

theorem compTag1_id_left {E B : Strict2Cat.{u}} {P : Strict2Functor E B} {u v : B.Cell1}
    {huv : B.tgt1 u = B.src1 v}
    (p : (Pullback2Cat P (H2Fun u v huv)).Cell1)
    (tp : Tag1 P u v p.1.1 p.1.2)
    (h : (Pullback2Cat P (H2Fun u v huv)).tgt1
          ((Pullback2Cat P (H2Fun u v huv)).id1 ((Pullback2Cat P (H2Fun u v huv)).src1 p)) =
        (Pullback2Cat P (H2Fun u v huv)).src1 p) :
    (⟨(Pullback2Cat P (H2Fun u v huv)).comp1
        ((Pullback2Cat P (H2Fun u v huv)).id1 ((Pullback2Cat P (H2Fun u v huv)).src1 p)) p h,
      compTag1 P u v _ p h (idTag1 P u v ((Pullback2Cat P (H2Fun u v huv)).src1 p)) tp⟩ :
      Σ q : (Pullback2Cat P (H2Fun u v huv)).Cell1, Tag1 P u v q.1.1 q.1.2) = ⟨p, tp⟩ := by
  rcases p with ⟨⟨p1, p2⟩, hp⟩
  cases p2
  · exact sigma_tag1_ext ((Pullback2Cat P (H2Fun u v huv)).id1_comp _ h) rfl
  · exact sigma_tag1_ext ((Pullback2Cat P (H2Fun u v huv)).id1_comp _ h) rfl
  · exact sigma_tag1_ext ((Pullback2Cat P (H2Fun u v huv)).id1_comp _ h) rfl
  · exact sigma_tag1_ext ((Pullback2Cat P (H2Fun u v huv)).id1_comp _ h) rfl
  · exact sigma_tag1_ext ((Pullback2Cat P (H2Fun u v huv)).id1_comp _ h) rfl
  · refine Quotient.inductionOn tp (fun F => ?_)
    have hE1 : E.comp1 (E.id1 (E.src1 p1)) p1 (congrArg (fun x => x.1.1) h) = p1 :=
      E.id1_comp p1 (congrArg (fun x => x.1.1) h)
    have hF : ∀ (w' : E.Cell1) (hw : w' = p1)
        (G : Fact1 P w' u v), G.f = F.f → G.g = F.g →
        (⟨⟨(w', H2Cell1.a02), by rw [hw]; exact hp⟩,
          Quotient.mk (eqvSetoid (Fact1Step P)) G⟩ :
          Σ q : (Pullback2Cat P (H2Fun u v huv)).Cell1, Tag1 P u v q.1.1 q.1.2) =
        ⟨⟨(p1, H2Cell1.a02), hp⟩, Quotient.mk (eqvSetoid (Fact1Step P)) F⟩ := by
      intro w' hw G hGf hGg
      subst hw
      have hGF : G = F := Fact1.ext hGf hGg
      subst hGF; rfl
    apply hF _ hE1
    · change E.comp1 (E.id1 (E.src1 p1)) F.f _ = F.f
      have hs : E.src1 p1 = E.src1 F.f := by
        have h1 := congrArg E.src1 F.eq_w; rw [E.src1_comp] at h1; exact h1.symm
      exact comp1_id_left E F.f (E.src1 p1) hs _
    · rfl

theorem compTag1_id_right {E B : Strict2Cat.{u}} {P : Strict2Functor E B} {u v : B.Cell1}
    {huv : B.tgt1 u = B.src1 v}
    (p : (Pullback2Cat P (H2Fun u v huv)).Cell1)
    (tp : Tag1 P u v p.1.1 p.1.2)
    (h : (Pullback2Cat P (H2Fun u v huv)).tgt1 p =
        (Pullback2Cat P (H2Fun u v huv)).src1
          ((Pullback2Cat P (H2Fun u v huv)).id1 ((Pullback2Cat P (H2Fun u v huv)).tgt1 p))) :
    (⟨(Pullback2Cat P (H2Fun u v huv)).comp1 p
        ((Pullback2Cat P (H2Fun u v huv)).id1 ((Pullback2Cat P (H2Fun u v huv)).tgt1 p)) h,
      compTag1 P u v p _ h tp (idTag1 P u v ((Pullback2Cat P (H2Fun u v huv)).tgt1 p))⟩ :
      Σ q : (Pullback2Cat P (H2Fun u v huv)).Cell1, Tag1 P u v q.1.1 q.1.2) = ⟨p, tp⟩ := by
  rcases p with ⟨⟨p1, p2⟩, hp⟩
  cases p2
  · exact sigma_tag1_ext ((Pullback2Cat P (H2Fun u v huv)).comp1_id _ h) rfl
  · exact sigma_tag1_ext ((Pullback2Cat P (H2Fun u v huv)).comp1_id _ h) rfl
  · exact sigma_tag1_ext ((Pullback2Cat P (H2Fun u v huv)).comp1_id _ h) rfl
  · exact sigma_tag1_ext ((Pullback2Cat P (H2Fun u v huv)).comp1_id _ h) rfl
  · exact sigma_tag1_ext ((Pullback2Cat P (H2Fun u v huv)).comp1_id _ h) rfl
  · refine Quotient.inductionOn tp (fun F => ?_)
    have hE1 : E.comp1 p1 (E.id1 (E.tgt1 p1)) (congrArg (fun x => x.1.1) h) = p1 :=
      E.comp1_id p1 (congrArg (fun x => x.1.1) h)
    have hF : ∀ (w' : E.Cell1) (hw : w' = p1)
        (G : Fact1 P w' u v), G.f = F.f → G.g = F.g →
        (⟨⟨(w', H2Cell1.a02), by rw [hw]; exact hp⟩,
          Quotient.mk (eqvSetoid (Fact1Step P)) G⟩ :
          Σ q : (Pullback2Cat P (H2Fun u v huv)).Cell1, Tag1 P u v q.1.1 q.1.2) =
        ⟨⟨(p1, H2Cell1.a02), hp⟩, Quotient.mk (eqvSetoid (Fact1Step P)) F⟩ := by
      intro w' hw G hGf hGg
      subst hw
      have hGF : G = F := Fact1.ext hGf hGg
      subst hGF; rfl
    apply hF _ hE1
    · rfl
    · change E.comp1 F.g (E.id1 (E.tgt1 p1)) _ = F.g
      have ht : E.tgt1 p1 = E.tgt1 F.g := by
        have h1 := congrArg E.tgt1 F.eq_w; rw [E.tgt1_comp] at h1; exact h1.symm
      exact comp1_id_right E F.g (E.tgt1 p1) ht _

theorem compTag1_assoc {E B : Strict2Cat.{u}} {P : Strict2Functor E B} {u v : B.Cell1}
    {huv : B.tgt1 u = B.src1 v}
    (p q k : (Pullback2Cat P (H2Fun u v huv)).Cell1)
    (tp : Tag1 P u v p.1.1 p.1.2) (tq : Tag1 P u v q.1.1 q.1.2) (tk : Tag1 P u v k.1.1 k.1.2)
    (h1 : (Pullback2Cat P (H2Fun u v huv)).tgt1 p = (Pullback2Cat P (H2Fun u v huv)).src1 q)
    (h2 : (Pullback2Cat P (H2Fun u v huv)).tgt1 ((Pullback2Cat P (H2Fun u v huv)).comp1 p q h1) =
      (Pullback2Cat P (H2Fun u v huv)).src1 k)
    (h3 : (Pullback2Cat P (H2Fun u v huv)).tgt1 q = (Pullback2Cat P (H2Fun u v huv)).src1 k)
    (h4 : (Pullback2Cat P (H2Fun u v huv)).tgt1 p =
      (Pullback2Cat P (H2Fun u v huv)).src1 ((Pullback2Cat P (H2Fun u v huv)).comp1 q k h3)) :
    (⟨(Pullback2Cat P (H2Fun u v huv)).comp1 ((Pullback2Cat P (H2Fun u v huv)).comp1 p q h1) k h2,
      compTag1 P u v _ k h2 (compTag1 P u v p q h1 tp tq) tk⟩ :
      Σ r : (Pullback2Cat P (H2Fun u v huv)).Cell1, Tag1 P u v r.1.1 r.1.2) =
    ⟨(Pullback2Cat P (H2Fun u v huv)).comp1 p ((Pullback2Cat P (H2Fun u v huv)).comp1 q k h3) h4,
      compTag1 P u v p _ h4 tp (compTag1 P u v q k h3 tq tk)⟩ := by
  let PB := Pullback2Cat P (H2Fun u v huv)
  have hAssocPB := PB.comp1_assoc p q k h1 h2 h3 h4
  rcases p with ⟨⟨p1, p2⟩, hp⟩
  rcases q with ⟨⟨q1, q2⟩, hq⟩
  rcases k with ⟨⟨k1, k2⟩, hk⟩
  have hH1 : H2_tgt1 p2 = H2_src1 q2 := congrArg (fun x => x.1.2) h1
  have hH3 : H2_tgt1 q2 = H2_src1 k2 := congrArg (fun x => x.1.2) h3
  have hE1 : E.tgt1 p1 = E.src1 q1 := congrArg (fun x => x.1.1) h1
  have hE2 : E.tgt1 (E.comp1 p1 q1 hE1) = E.src1 k1 := congrArg (fun x => x.1.1) h2
  have hE3 : E.tgt1 q1 = E.src1 k1 := congrArg (fun x => x.1.1) h3
  have hE4 : E.tgt1 p1 = E.src1 (E.comp1 q1 k1 hE3) := congrArg (fun x => x.1.1) h4
  have hEassoc : E.comp1 (E.comp1 p1 q1 hE1) k1 hE2 = E.comp1 p1 (E.comp1 q1 k1 hE3) hE4 :=
    E.comp1_assoc p1 q1 k1 hE1 hE2 hE3 hE4
  have hMkEqSame : ∀ {w1 w2 : E.Cell1} (hw : w1 = w2)
      (hw1 : P.map1 w1 = (H2Fun u v huv).map1 H2Cell1.a02)
      (hw2 : P.map1 w2 = (H2Fun u v huv).map1 H2Cell1.a02)
      (F1 : Fact1 P w1 u v) (F2 : Fact1 P w2 u v),
      F1.f = F2.f → F1.g = F2.g →
      (⟨⟨(w1, H2Cell1.a02), hw1⟩, Quotient.mk (eqvSetoid (Fact1Step P)) F1⟩ :
        Σ r : PB.Cell1, Tag1 P u v r.1.1 r.1.2) =
      ⟨⟨(w2, H2Cell1.a02), hw2⟩, Quotient.mk (eqvSetoid (Fact1Step P)) F2⟩ := by
    intro w1 w2 hw hw1 hw2 F1 F2 hf hg
    subst hw
    have hEq := Fact1.ext hf hg
    subst hEq; rfl
  have hMkEqStep : ∀ {w1 w2 : E.Cell1} (hw : w1 = w2)
      (hw1 : P.map1 w1 = (H2Fun u v huv).map1 H2Cell1.a02)
      (hw2 : P.map1 w2 = (H2Fun u v huv).map1 H2Cell1.a02)
      (F1 : Fact1 P w1 u v) (F2 : Fact1 P w2 u v)
      (m : E.Cell1) (hm1 : E.tgt1 F2.f = E.src1 m) (hm2 : E.tgt1 m = E.src1 F1.g)
      (hmP : P.map1 m = B.id1 (B.tgt1 u))
      (hf : E.comp1 F2.f m hm1 = F1.f) (hg : E.comp1 m F1.g hm2 = F2.g),
      (⟨⟨(w1, H2Cell1.a02), hw1⟩, Quotient.mk (eqvSetoid (Fact1Step P)) F1⟩ :
        Σ r : PB.Cell1, Tag1 P u v r.1.1 r.1.2) =
      ⟨⟨(w2, H2Cell1.a02), hw2⟩, Quotient.mk (eqvSetoid (Fact1Step P)) F2⟩ := by
    intro w1 w2 hw hw1 hw2 F1 F2 m hm1 hm2 hmP hf hg
    subst hw
    exact sigma_tag1_ext (Subtype.ext rfl)
      (Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨m, hm1, hm2, hmP, hf, hg⟩)))
  cases p2 <;> cases q2 <;> cases k2 <;> try (cases hH1) <;> try (cases hH3)
  · exact sigma_tag1_ext hAssocPB rfl
  · exact sigma_tag1_ext hAssocPB rfl
  · -- id0 ; id0 ; a02
    refine Quotient.inductionOn tk (fun F => ?_)
    exact hMkEqSame hEassoc _ _ _ _ (E.comp1_assoc p1 q1 F.f hE1 _ _ _) rfl
  · exact sigma_tag1_ext hAssocPB rfl
  · -- id0 ; a01 ; a12
    exact hMkEqSame hEassoc _ _ _ _ rfl rfl
  · -- id0 ; a02 ; id2
    refine Quotient.inductionOn tq (fun F => ?_)
    exact hMkEqSame hEassoc _ _ _ _ rfl rfl
  · exact sigma_tag1_ext hAssocPB rfl
  · exact sigma_tag1_ext hAssocPB rfl
  · exact sigma_tag1_ext hAssocPB rfl
  · exact sigma_tag1_ext hAssocPB rfl
  · exact sigma_tag1_ext hAssocPB rfl
  · -- a01 ; id1 ; a12  (THE KEY CONDUCHÉ STEP!)
    exact hMkEqStep hEassoc _ _ _ _ q1 hE1 hE3 hq rfl rfl
  · -- a01 ; a12 ; id2
    exact hMkEqSame hEassoc _ _ _ _ rfl rfl
  · exact sigma_tag1_ext hAssocPB rfl
  · -- a02 ; id2 ; id2
    refine Quotient.inductionOn tp (fun F => ?_)
    exact hMkEqSame hEassoc _ _ _ _ rfl (E.comp1_assoc F.g q1 k1 _ _ hE3 _)

/-- Cast-free 2-cell structure for `Q1cDom`. -/
structure Cell2Tag1 {E B : Strict2Cat.{u}} (P : Strict2Functor E B) (u v : B.Cell1)
    (huv : B.tgt1 u = B.src1 v) where
  α : (Pullback2Cat P (H2Fun u v huv)).Cell2
  s : Σ p : (Pullback2Cat P (H2Fun u v huv)).Cell1, Tag1 P u v p.1.1 p.1.2
  t : Σ p : (Pullback2Cat P (H2Fun u v huv)).Cell1, Tag1 P u v p.1.1 p.1.2
  hs : (Pullback2Cat P (H2Fun u v huv)).src2 α = s.1
  ht : (Pullback2Cat P (H2Fun u v huv)).tgt2 α = t.1

theorem Cell2Tag1.ext {E B : Strict2Cat.{u}} {P : Strict2Functor E B} {u v : B.Cell1}
    {huv : B.tgt1 u = B.src1 v} {x y : Cell2Tag1 P u v huv}
    (hα : x.α = y.α) (hs : x.s = y.s) (ht : x.t = y.t) : x = y := by
  cases x; cases y; simp only at hα hs ht; subst hα; subst hs; subst ht; rfl

/-- Part 1b: Connectedness of 1-cell factorizations for exponentiable 2-functors. -/
theorem conduche1_connected {E B : Strict2Cat.{u}} {P : Strict2Functor E B}
    (hExp : IsExponentiable2 P)
    (w : E.Cell1) (u v : B.Cell1) (huv : B.tgt1 u = B.src1 v)
    (hw : P.map1 w = B.comp1 u v huv)
    (F1 F2 : Fact1 P w u v) :
    Relation.EqvGen (Fact1Step P) F1 F2 := by
  let PB := Pullback2Cat P (H2Fun u v huv)
  let Cell1T := Σ p : PB.Cell1, Tag1 P u v p.1.1 p.1.2
  let Q1cDom : Strict2Cat.{u} :=
    { Obj := PB.Obj
      Cell1 := Cell1T
      Cell2 := Cell2Tag1 P u v huv
      src1 := fun p => PB.src1 p.1
      tgt1 := fun p => PB.tgt1 p.1
      id1 := fun x => ⟨PB.id1 x, idTag1 P u v x⟩
      comp1 := fun p q h => ⟨PB.comp1 p.1 q.1 h, compTag1 P u v p.1 q.1 h p.2 q.2⟩
      src1_id := fun x => PB.src1_id x
      tgt1_id := fun x => PB.tgt1_id x
      src1_comp := fun p q h => PB.src1_comp p.1 q.1 h
      tgt1_comp := fun p q h => PB.tgt1_comp p.1 q.1 h
      id1_comp := fun p h => compTag1_id_left p.1 p.2 h
      comp1_id := fun p h => compTag1_id_right p.1 p.2 h
      comp1_assoc := fun p q k h1 h2 h3 h4 =>
        compTag1_assoc p.1 q.1 k.1 p.2 q.2 k.2 h1 h2 h3 h4
      src2 := fun x => x.s
      tgt2 := fun x => x.t
      src1_src2_eq_tgt2 := fun x => by
        change PB.src1 x.s.1 = PB.src1 x.t.1
        rw [← x.hs, ← x.ht]; exact PB.src1_src2_eq_tgt2 x.α
      tgt1_src2_eq_tgt2 := fun x => by
        change PB.tgt1 x.s.1 = PB.tgt1 x.t.1
        rw [← x.hs, ← x.ht]; exact PB.tgt1_src2_eq_tgt2 x.α
      id2 := fun p => ⟨PB.id2 p.1, p, p, PB.src2_id p.1, PB.tgt2_id p.1⟩
      vcomp := fun x y h =>
        let hxy : PB.tgt2 x.α = PB.src2 y.α := x.ht.trans ((congrArg Sigma.fst h).trans y.hs.symm)
        ⟨PB.vcomp x.α y.α hxy, x.s, y.t,
          (PB.src2_vcomp x.α y.α hxy).trans x.hs,
          (PB.tgt2_vcomp x.α y.α hxy).trans y.ht⟩
      hcomp := fun x y h =>
        let hxy : PB.tgt1 (PB.src2 x.α) = PB.src1 (PB.src2 y.α) := by
          rw [x.hs, y.hs]; exact h
        let h' : PB.tgt1 x.t.1 = PB.src1 y.t.1 := by
          rw [← x.ht, ← y.ht, ← PB.tgt1_src2_eq_tgt2, ← PB.src1_src2_eq_tgt2]; exact hxy
        let hxy' : PB.tgt1 (PB.tgt2 x.α) = PB.src1 (PB.tgt2 y.α) := by
          rw [x.ht, y.ht]; exact h'
        ⟨PB.hcomp x.α y.α hxy,
          ⟨PB.comp1 x.s.1 y.s.1 h, compTag1 P u v x.s.1 y.s.1 h x.s.2 y.s.2⟩,
          ⟨PB.comp1 x.t.1 y.t.1 h', compTag1 P u v x.t.1 y.t.1 h' x.t.2 y.t.2⟩,
          (PB.src2_hcomp x.α y.α hxy).trans (comp1_congr x.hs y.hs hxy h),
          (PB.tgt2_hcomp x.α y.α hxy hxy').trans (comp1_congr x.ht y.ht hxy' h')⟩
      src2_id := fun _ => rfl
      tgt2_id := fun _ => rfl
      src2_vcomp := fun _ _ _ => rfl
      tgt2_vcomp := fun _ _ _ => rfl
      id2_vcomp := fun x _ => Cell2Tag1.ext
        (vcomp_id_left PB x.α x.s.1 x.hs.symm (by rw [PB.tgt2_id, x.hs])) rfl rfl
      vcomp_id2 := fun x _ => Cell2Tag1.ext
        (vcomp_id_right PB x.α x.t.1 x.ht.symm (by rw [PB.src2_id, x.ht])) rfl rfl
      vcomp_assoc := fun x y z h1 h2 h3 h4 => Cell2Tag1.ext
        (PB.vcomp_assoc x.α y.α z.α
          (x.ht.trans ((congrArg Sigma.fst h1).trans y.hs.symm))
          (by rw [PB.tgt2_vcomp]; exact y.ht.trans ((congrArg Sigma.fst h2).trans z.hs.symm))
          (y.ht.trans ((congrArg Sigma.fst h3).trans z.hs.symm))
          (by rw [PB.src2_vcomp]; exact x.ht.trans ((congrArg Sigma.fst h4).trans y.hs.symm)))
        rfl rfl
      src2_hcomp := fun _ _ _ => rfl
      tgt2_hcomp := fun _ _ _ _ => rfl
      hcomp_id2 := fun p q h h' => Cell2Tag1.ext
        (PB.hcomp_id2 p.1 q.1 (by rw [PB.src2_id, PB.src2_id]; exact h') h') rfl rfl
      id2_id1_hcomp := fun x h => Cell2Tag1.ext
        (hcomp_id_left PB x.α (PB.src1 x.s.1) (by rw [x.hs]) (by rw [PB.src2_id, x.hs]; exact h))
        (compTag1_id_left x.s.1 x.s.2 h)
        (by
          have hsrc : PB.src1 x.s.1 = PB.src1 x.t.1 := by
            rw [← x.hs, ← x.ht]; exact PB.src1_src2_eq_tgt2 x.α
          have hGen : ∀ (a : PB.Obj) (ha : a = PB.src1 x.t.1) (h' : PB.tgt1 (PB.id1 a) = PB.src1 x.t.1),
              (⟨PB.comp1 (PB.id1 a) x.t.1 h', compTag1 P u v (PB.id1 a) x.t.1 h' (idTag1 P u v a) x.t.2⟩ : Cell1T) = x.t := by
            intro a ha h'; subst ha; exact compTag1_id_left x.t.1 x.t.2 h'
          exact hGen (PB.src1 x.s.1) hsrc _)
      hcomp_id2_id1 := fun x h => Cell2Tag1.ext
        (hcomp_id_right PB x.α (PB.tgt1 x.s.1) (by rw [x.hs]) (by rw [PB.src2_id, x.hs]; exact h))
        (compTag1_id_right x.s.1 x.s.2 h)
        (by
          have htgt : PB.tgt1 x.s.1 = PB.tgt1 x.t.1 := by
            rw [← x.hs, ← x.ht]; exact PB.tgt1_src2_eq_tgt2 x.α
          have hGen : ∀ (a : PB.Obj) (ha : a = PB.tgt1 x.t.1) (h' : PB.tgt1 x.t.1 = PB.src1 (PB.id1 a)),
              (⟨PB.comp1 x.t.1 (PB.id1 a) h', compTag1 P u v x.t.1 (PB.id1 a) h' x.t.2 (idTag1 P u v a)⟩ : Cell1T) = x.t := by
            intro a ha h'; subst ha; exact compTag1_id_right x.t.1 x.t.2 h'
          exact hGen (PB.tgt1 x.s.1) htgt _)
      hcomp_assoc := fun x y z h1 h2 h3 h4 => Cell2Tag1.ext
        (PB.hcomp_assoc x.α y.α z.α
          (by rw [x.hs, y.hs]; exact h1)
          (by rw [PB.src2_hcomp, PB.tgt1_comp, y.hs, z.hs]; exact h3)
          (by rw [y.hs, z.hs]; exact h3)
          (by rw [PB.src2_hcomp, PB.src1_comp, x.hs, y.hs]; exact h1))
        (compTag1_assoc x.s.1 y.s.1 z.s.1 x.s.2 y.s.2 z.s.2 h1 h2 h3 h4)
        (compTag1_assoc x.t.1 y.t.1 z.t.1 x.t.2 y.t.2 z.t.2 _ _ _ _)
      interchange := fun x1 x2 y1 y2 hx hy h1 h2 h3 h4 => Cell2Tag1.ext
        (PB.interchange x1.α x2.α y1.α y2.α
          (x1.ht.trans ((congrArg Sigma.fst hx).trans x2.hs.symm))
          (y1.ht.trans ((congrArg Sigma.fst hy).trans y2.hs.symm))
          (by rw [PB.src2_vcomp, PB.src2_vcomp, x1.hs, y1.hs]; exact h1)
          (by rw [x1.hs, y1.hs]; exact h2)
          (by rw [x2.hs, y2.hs]; exact h3)
          (by
            have h2' : PB.tgt1 (PB.tgt2 x1.α) = PB.src1 (PB.tgt2 y1.α) := by
              rw [← PB.tgt1_src2_eq_tgt2, ← PB.src1_src2_eq_tgt2, x1.hs, y1.hs]; exact h2
            rw [PB.tgt2_hcomp x1.α y1.α _ h2', PB.src2_hcomp]
            exact comp1_congr (x1.ht.trans ((congrArg Sigma.fst hx).trans x2.hs.symm))
              (y1.ht.trans ((congrArg Sigma.fst hy).trans y2.hs.symm)) h2' (by rw [x2.hs, y2.hs]; exact h3)))
        rfl rfl }
  let Q1c : Slice2Obj E :=
    { dom := Q1cDom
      proj :=
        { mapObj := fun x => x.1.1
          map1 := fun p => p.1.1.1
          map2 := fun x => x.α.1.1
          map1_src := fun _ => rfl
          map1_tgt := fun _ => rfl
          map1_id := fun _ => rfl
          map1_comp := fun _ _ _ _ => rfl
          map2_src := fun x => congrArg (fun p : PB.Cell1 => p.1.1) x.hs
          map2_tgt := fun x => congrArg (fun p : PB.Cell1 => p.1.1) x.ht
          map2_id := fun _ => rfl
          map2_vcomp := fun _ _ _ _ => rfl
          map2_hcomp := fun _ _ _ _ => rfl } }
  let i1 := G1LeftToH2 u v huv
  let i2 := G1RightToH2 u v huv
  let j1 := G0ToG1Left u
  let j2 := G0ToG1Right u v huv
  let tagLeft (p : (Pullback2Cat P (G1Fun u)).Cell1) :
      Tag1 P u v ((pullback2Map P i1).functor.map1 p).1.1
        ((pullback2Map P i1).functor.map1 p).1.2 := by
    rcases p with ⟨⟨_, p2⟩, _⟩; cases p2 <;> exact PUnit.unit
  let tagRight (p : (Pullback2Cat P (G1Fun v)).Cell1) :
      Tag1 P u v ((pullback2Map P i2).functor.map1 p).1.1
        ((pullback2Map P i2).functor.map1 p).1.2 := by
    rcases p with ⟨⟨_, p2⟩, _⟩; cases p2 <;> exact PUnit.unit
  let liftLeft : Slice2Hom (pullback2Obj P (G1Slice u)) Q1c :=
    { functor :=
        { mapObj := fun x => (pullback2Map P i1).functor.mapObj x
          map1 := fun p => ⟨(pullback2Map P i1).functor.map1 p, tagLeft p⟩
          map2 := fun α =>
            ⟨(pullback2Map P i1).functor.map2 α,
              ⟨(pullback2Map P i1).functor.map1 ((Pullback2Cat P (G1Fun u)).src2 α),
                tagLeft ((Pullback2Cat P (G1Fun u)).src2 α)⟩,
              ⟨(pullback2Map P i1).functor.map1 ((Pullback2Cat P (G1Fun u)).tgt2 α),
                tagLeft ((Pullback2Cat P (G1Fun u)).tgt2 α)⟩,
              (pullback2Map P i1).functor.map2_src α,
              (pullback2Map P i1).functor.map2_tgt α⟩
          map1_src := fun p => (pullback2Map P i1).functor.map1_src p
          map1_tgt := fun p => (pullback2Map P i1).functor.map1_tgt p
          map1_id := fun x => sigma_tag1_ext ((pullback2Map P i1).functor.map1_id x) (by
            rcases x with ⟨⟨_, x2⟩, _⟩; cases x2 <;> rfl)
          map1_comp := fun p q h h' => sigma_tag1_ext ((pullback2Map P i1).functor.map1_comp p q h h') (by
            rcases p with ⟨⟨_, p2⟩, _⟩; rcases q with ⟨⟨_, q2⟩, _⟩
            have hH : G1_tgt1 p2 = G1_src1 q2 := congrArg (fun x => x.1.2) h
            cases p2 <;> cases q2 <;> first | rfl | cases hH)
          map2_src := fun _ => rfl
          map2_tgt := fun _ => rfl
          map2_id := fun p => Cell2Tag1.ext ((pullback2Map P i1).functor.map2_id p)
            (sigma_tag1_ext (congrArg (pullback2Map P i1).functor.map1 ((Pullback2Cat P (G1Fun u)).src2_id p))
              (by rcases p with ⟨⟨_, p2⟩, _⟩; cases p2 <;> rfl))
            (sigma_tag1_ext (congrArg (pullback2Map P i1).functor.map1 ((Pullback2Cat P (G1Fun u)).tgt2_id p))
              (by rcases p with ⟨⟨_, p2⟩, _⟩; cases p2 <;> rfl))
          map2_vcomp := fun α β h _ => Cell2Tag1.ext ((pullback2Map P i1).functor.map2_vcomp α β h (by rw [(pullback2Map P i1).functor.map2_tgt, (pullback2Map P i1).functor.map2_src]; exact congrArg (pullback2Map P i1).functor.map1 h))
            (sigma_tag1_ext (congrArg (pullback2Map P i1).functor.map1 ((Pullback2Cat P (G1Fun u)).src2_vcomp α β h))
              (by rcases α with ⟨⟨_, α2⟩, _⟩; cases α2 <;> rfl))
            (sigma_tag1_ext (congrArg (pullback2Map P i1).functor.map1 ((Pullback2Cat P (G1Fun u)).tgt2_vcomp α β h))
              (by rcases β with ⟨⟨_, β2⟩, _⟩; cases β2 <;> rfl))
          map2_hcomp := fun α β h h' => Cell2Tag1.ext ((pullback2Map P i1).functor.map2_hcomp α β h h')
            (sigma_tag1_ext ((congrArg (pullback2Map P i1).functor.map1 ((Pullback2Cat P (G1Fun u)).src2_hcomp α β h)).trans
                ((pullback2Map P i1).functor.map1_comp _ _ h h'))
              (by
                rcases α with ⟨⟨_, α2⟩, _⟩; rcases β with ⟨⟨_, β2⟩, _⟩
                have hH : G1_tgt1 α2 = G1_src1 β2 := congrArg (fun x => x.1.2) h
                cases α2 <;> cases β2 <;> first | rfl | cases hH))
            (sigma_tag1_ext (by
                let PB1 := (pullback2Obj P (G1Slice u)).dom
                have ht : PB1.tgt1 (PB1.tgt2 α) = PB1.src1 (PB1.tgt2 β) := by
                  rw [← PB1.tgt1_src2_eq_tgt2, ← PB1.src1_src2_eq_tgt2]; exact h
                have ht' : PB.tgt1 ((pullback2Map P i1).functor.map1 (PB1.tgt2 α)) =
                    PB.src1 ((pullback2Map P i1).functor.map1 (PB1.tgt2 β)) := by
                  exact ((pullback2Map P i1).functor.map1_tgt (PB1.tgt2 α)).trans
                    ((congrArg (pullback2Map P i1).functor.mapObj ht).trans
                      ((pullback2Map P i1).functor.map1_src (PB1.tgt2 β)).symm)
                exact (congrArg (pullback2Map P i1).functor.map1 (PB1.tgt2_hcomp α β h ht)).trans
                  ((pullback2Map P i1).functor.map1_comp _ _ ht ht'))
              (by
                rcases α with ⟨⟨_, α2⟩, _⟩; rcases β with ⟨⟨_, β2⟩, _⟩
                have hH : G1_tgt1 α2 = G1_src1 β2 := congrArg (fun x => x.1.2) h
                cases α2 <;> cases β2 <;> first | rfl | cases hH)) }
      comm := rfl }
  let liftRight : Slice2Hom (pullback2Obj P (G1Slice v)) Q1c :=
    { functor :=
        { mapObj := fun x => (pullback2Map P i2).functor.mapObj x
          map1 := fun p => ⟨(pullback2Map P i2).functor.map1 p, tagRight p⟩
          map2 := fun α =>
            ⟨(pullback2Map P i2).functor.map2 α,
              ⟨(pullback2Map P i2).functor.map1 ((Pullback2Cat P (G1Fun v)).src2 α),
                tagRight ((Pullback2Cat P (G1Fun v)).src2 α)⟩,
              ⟨(pullback2Map P i2).functor.map1 ((Pullback2Cat P (G1Fun v)).tgt2 α),
                tagRight ((Pullback2Cat P (G1Fun v)).tgt2 α)⟩,
              (pullback2Map P i2).functor.map2_src α,
              (pullback2Map P i2).functor.map2_tgt α⟩
          map1_src := fun p => (pullback2Map P i2).functor.map1_src p
          map1_tgt := fun p => (pullback2Map P i2).functor.map1_tgt p
          map1_id := fun x => sigma_tag1_ext ((pullback2Map P i2).functor.map1_id x) (by
            rcases x with ⟨⟨_, x2⟩, _⟩; cases x2 <;> rfl)
          map1_comp := fun p q h h' => sigma_tag1_ext ((pullback2Map P i2).functor.map1_comp p q h h') (by
            rcases p with ⟨⟨_, p2⟩, _⟩; rcases q with ⟨⟨_, q2⟩, _⟩
            have hH : G1_tgt1 p2 = G1_src1 q2 := congrArg (fun x => x.1.2) h
            cases p2 <;> cases q2 <;> first | rfl | cases hH)
          map2_src := fun _ => rfl
          map2_tgt := fun _ => rfl
          map2_id := fun p => Cell2Tag1.ext ((pullback2Map P i2).functor.map2_id p)
            (sigma_tag1_ext (congrArg (pullback2Map P i2).functor.map1 ((Pullback2Cat P (G1Fun v)).src2_id p))
              (by rcases p with ⟨⟨_, p2⟩, _⟩; cases p2 <;> rfl))
            (sigma_tag1_ext (congrArg (pullback2Map P i2).functor.map1 ((Pullback2Cat P (G1Fun v)).tgt2_id p))
              (by rcases p with ⟨⟨_, p2⟩, _⟩; cases p2 <;> rfl))
          map2_vcomp := fun α β h _ => Cell2Tag1.ext ((pullback2Map P i2).functor.map2_vcomp α β h (by rw [(pullback2Map P i2).functor.map2_tgt, (pullback2Map P i2).functor.map2_src]; exact congrArg (pullback2Map P i2).functor.map1 h))
            (sigma_tag1_ext (congrArg (pullback2Map P i2).functor.map1 ((Pullback2Cat P (G1Fun v)).src2_vcomp α β h))
              (by rcases α with ⟨⟨_, α2⟩, _⟩; cases α2 <;> rfl))
            (sigma_tag1_ext (congrArg (pullback2Map P i2).functor.map1 ((Pullback2Cat P (G1Fun v)).tgt2_vcomp α β h))
              (by rcases β with ⟨⟨_, β2⟩, _⟩; cases β2 <;> rfl))
          map2_hcomp := fun α β h h' => Cell2Tag1.ext ((pullback2Map P i2).functor.map2_hcomp α β h h')
            (sigma_tag1_ext ((congrArg (pullback2Map P i2).functor.map1 ((Pullback2Cat P (G1Fun v)).src2_hcomp α β h)).trans
                ((pullback2Map P i2).functor.map1_comp _ _ h h'))
              (by
                rcases α with ⟨⟨_, α2⟩, _⟩; rcases β with ⟨⟨_, β2⟩, _⟩
                have hH : G1_tgt1 α2 = G1_src1 β2 := congrArg (fun x => x.1.2) h
                cases α2 <;> cases β2 <;> first | rfl | cases hH))
            (sigma_tag1_ext (by
                let PB2 := (pullback2Obj P (G1Slice v)).dom
                have ht : PB2.tgt1 (PB2.tgt2 α) = PB2.src1 (PB2.tgt2 β) := by
                  rw [← PB2.tgt1_src2_eq_tgt2, ← PB2.src1_src2_eq_tgt2]; exact h
                have ht' : PB.tgt1 ((pullback2Map P i2).functor.map1 (PB2.tgt2 α)) =
                    PB.src1 ((pullback2Map P i2).functor.map1 (PB2.tgt2 β)) := by
                  exact ((pullback2Map P i2).functor.map1_tgt (PB2.tgt2 α)).trans
                    ((congrArg (pullback2Map P i2).functor.mapObj ht).trans
                      ((pullback2Map P i2).functor.map1_src (PB2.tgt2 β)).symm)
                exact (congrArg (pullback2Map P i2).functor.map1 (PB2.tgt2_hcomp α β h ht)).trans
                  ((pullback2Map P i2).functor.map1_comp _ _ ht ht'))
              (by
                rcases α with ⟨⟨_, α2⟩, _⟩; rcases β with ⟨⟨_, β2⟩, _⟩
                have hH : G1_tgt1 α2 = G1_src1 β2 := congrArg (fun x => x.1.2) h
                cases α2 <;> cases β2 <;> first | rfl | cases hH)) }
      comm := rfl }
  have hCompat : compSlice2Hom (pullback2Map P j1) liftLeft =
      compSlice2Hom (pullback2Map P j2) liftRight := by
    apply Slice2Hom.ext; apply Strict2Functor.ext
    · intro x; exact Subtype.ext rfl
    · intro p; exact sigma_tag1_ext (Subtype.ext rfl) rfl
    · intro α; exact Cell2Tag1.ext (Subtype.ext rfl)
        (sigma_tag1_ext (Subtype.ext rfl) rfl) (sigma_tag1_ext (Subtype.ext rfl) rfl)
  rcases pushout_exists_of_exponentiable hExp j1 j2 i1 i2 (H2_pushout u v huv)
      Q1c liftLeft liftRight hCompat with ⟨G, hG1, hG2⟩
  let wPB : PB.Cell1 := ⟨(w, H2Cell1.a02), hw⟩
  have hEval : ∀ F : Fact1 P w u v,
      G.functor.map1 wPB = ⟨wPB, Quotient.mk (eqvSetoid (Fact1Step P)) F⟩ := by
    intro F
    let fPB : PB.Cell1 := ⟨(F.f, H2Cell1.a01), F.map_f⟩
    let gPB : PB.Cell1 := ⟨(F.g, H2Cell1.a12), F.map_g⟩
    have hfg : PB.tgt1 fPB = PB.src1 gPB := Subtype.ext (Prod.ext F.comp_ok rfl)
    have hCompW : PB.comp1 fPB gPB hfg = wPB := Subtype.ext (Prod.ext F.eq_w rfl)
    let fG1 : (Pullback2Cat P (G1Fun u)).Cell1 := ⟨(F.f, G1Cell1.arr), F.map_f⟩
    let gG1 : (Pullback2Cat P (G1Fun v)).Cell1 := ⟨(F.g, G1Cell1.arr), F.map_g⟩
    have hGf : G.functor.map1 fPB = ⟨fPB, PUnit.unit⟩ :=
      congrArg (fun H : Slice2Hom (pullback2Obj P (G1Slice u)) Q1c => H.functor.map1 fG1) hG1
    have hGg : G.functor.map1 gPB = ⟨gPB, PUnit.unit⟩ :=
      congrArg (fun H : Slice2Hom (pullback2Obj P (G1Slice v)) Q1c => H.functor.map1 gG1) hG2
    have hGfg : Q1cDom.tgt1 (G.functor.map1 fPB) = Q1cDom.src1 (G.functor.map1 gPB) := by
      rw [hGf, hGg]; exact hfg
    have hStep1 : G.functor.map1 wPB = G.functor.map1 (PB.comp1 fPB gPB hfg) :=
      congrArg G.functor.map1 hCompW.symm
    have hStep2 : G.functor.map1 (PB.comp1 fPB gPB hfg) =
        Q1cDom.comp1 (G.functor.map1 fPB) (G.functor.map1 gPB) hGfg :=
      G.functor.map1_comp fPB gPB hfg hGfg
    have hStep3 : Q1cDom.comp1 (G.functor.map1 fPB) (G.functor.map1 gPB) hGfg =
        Q1cDom.comp1 ⟨fPB, PUnit.unit⟩ ⟨gPB, PUnit.unit⟩ hfg := by
      clear hStep2; revert hGfg; rw [hGf, hGg]; intro hGfg; rfl
    have hGoal : (⟨PB.comp1 fPB gPB hfg,
        Quotient.mk (eqvSetoid (Fact1Step P)) ⟨F.f, F.g, F.comp_ok, rfl, F.map_f, F.map_g⟩⟩ : Cell1T) =
        ⟨wPB, Quotient.mk (eqvSetoid (Fact1Step P)) F⟩ := by
      have hW : ∀ (w' : E.Cell1) (hw' : w' = w) (F' : Fact1 P w' u v),
          F'.f = F.f → F'.g = F.g →
          (⟨⟨(w', H2Cell1.a02), by rw [hw']; exact hw⟩,
            Quotient.mk (eqvSetoid (Fact1Step P)) F'⟩ : Cell1T) =
          ⟨wPB, Quotient.mk (eqvSetoid (Fact1Step P)) F⟩ := by
        intro w' hw' F' h1 h2; subst hw'
        have hEq := Fact1.ext h1 h2; subst hEq; rfl
      exact hW _ F.eq_w _ rfl rfl
    exact hStep1.trans (hStep2.trans (hStep3.trans hGoal))
  have hEq := (hEval F1).symm.trans (hEval F2)
  have hQ : Quotient.mk (eqvSetoid (Fact1Step P)) F1 = Quotient.mk (eqvSetoid (Fact1Step P)) F2 :=
    eq_of_heq (Sigma.mk.inj hEq).2
  exact Quotient.exact hQ

/-- Part 1: Every exponentiable strict 2-functor satisfies the 1-cell Giraud–Conduché condition. -/
theorem exponentiable_implies_conduche1 (E B : Strict2Cat.{u}) (P : Strict2Functor E B)
    (hExp : IsExponentiable2 P) : IsConduche1 P := by
  intro w u v huv hw
  exact ⟨conduche1_exists hExp w u v huv hw, conduche1_connected hExp w u v huv hw⟩


/-! ### Section 2: Part 2 (`IsExponentiable2 P → IsLocalConduche2 P`) -/

/-- 1-cells of the walking 2-cell `G2`. -/
inductive G2Cell1 : Type u
  | id0 | id1 | f0 | f1

def G2_src1 : G2Cell1.{u} → G1Obj.{u}
  | .id0 => .o0 | .id1 => .o1 | .f0 => .o0 | .f1 => .o0

def G2_tgt1 : G2Cell1.{u} → G1Obj.{u}
  | .id0 => .o0 | .id1 => .o1 | .f0 => .o1 | .f1 => .o1

def G2_id1 : G1Obj.{u} → G2Cell1.{u}
  | .o0 => .id0 | .o1 => .id1

def G2_comp1 : (f g : G2Cell1.{u}) → G2_tgt1 f = G2_src1 g → G2Cell1.{u}
  | .id0, .id0, _ => .id0
  | .id0, .f0, _ => .f0
  | .id0, .f1, _ => .f1
  | .id1, .id1, _ => .id1
  | .f0, .id1, _ => .f0
  | .f1, .id1, _ => .f1
  | .id0, .id1, h => nomatch h
  | .id1, .id0, h => nomatch h
  | .id1, .f0, h => nomatch h
  | .id1, .f1, h => nomatch h
  | .f0, .id0, h => nomatch h
  | .f0, .f0, h => nomatch h
  | .f0, .f1, h => nomatch h
  | .f1, .id0, h => nomatch h
  | .f1, .f0, h => nomatch h
  | .f1, .f1, h => nomatch h

/-- 2-cells of the walking 2-cell `G2`. -/
inductive G2Cell2 : Type u
  | id_id0 | id_id1 | id_f0 | id_f1 | c01

def G2_src2 : G2Cell2.{u} → G2Cell1.{u}
  | .id_id0 => .id0 | .id_id1 => .id1 | .id_f0 => .f0 | .id_f1 => .f1 | .c01 => .f0

def G2_tgt2 : G2Cell2.{u} → G2Cell1.{u}
  | .id_id0 => .id0 | .id_id1 => .id1 | .id_f0 => .f0 | .id_f1 => .f1 | .c01 => .f1

def G2_id2 : G2Cell1.{u} → G2Cell2.{u}
  | .id0 => .id_id0 | .id1 => .id_id1 | .f0 => .id_f0 | .f1 => .id_f1

def G2_vcomp : (α β : G2Cell2.{u}) → G2_tgt2 α = G2_src2 β → G2Cell2.{u}
  | .id_id0, .id_id0, _ => .id_id0
  | .id_id1, .id_id1, _ => .id_id1
  | .id_f0, .id_f0, _ => .id_f0
  | .id_f0, .c01, _ => .c01
  | .id_f1, .id_f1, _ => .id_f1
  | .c01, .id_f1, _ => .c01
  | .id_id0, .id_id1, h => nomatch h
  | .id_id0, .id_f0, h => nomatch h
  | .id_id0, .id_f1, h => nomatch h
  | .id_id0, .c01, h => nomatch h
  | .id_id1, .id_id0, h => nomatch h
  | .id_id1, .id_f0, h => nomatch h
  | .id_id1, .id_f1, h => nomatch h
  | .id_id1, .c01, h => nomatch h
  | .id_f0, .id_id0, h => nomatch h
  | .id_f0, .id_id1, h => nomatch h
  | .id_f0, .id_f1, h => nomatch h
  | .id_f1, .id_id0, h => nomatch h
  | .id_f1, .id_id1, h => nomatch h
  | .id_f1, .id_f0, h => nomatch h
  | .id_f1, .c01, h => nomatch h
  | .c01, .id_id0, h => nomatch h
  | .c01, .id_id1, h => nomatch h
  | .c01, .id_f0, h => nomatch h
  | .c01, .c01, h => nomatch h

def G2_hcomp : (α β : G2Cell2.{u}) → G2_tgt1 (G2_src2 α) = G2_src1 (G2_src2 β) → G2Cell2.{u}
  | .id_id0, .id_id0, _ => .id_id0
  | .id_id0, .id_f0, _ => .id_f0
  | .id_id0, .id_f1, _ => .id_f1
  | .id_id0, .c01, _ => .c01
  | .id_id1, .id_id1, _ => .id_id1
  | .id_f0, .id_id1, _ => .id_f0
  | .id_f1, .id_id1, _ => .id_f1
  | .c01, .id_id1, _ => .c01
  | .id_id0, .id_id1, h => nomatch h
  | .id_id1, .id_id0, h => nomatch h
  | .id_id1, .id_f0, h => nomatch h
  | .id_id1, .id_f1, h => nomatch h
  | .id_id1, .c01, h => nomatch h
  | .id_f0, .id_id0, h => nomatch h
  | .id_f0, .id_f0, h => nomatch h
  | .id_f0, .id_f1, h => nomatch h
  | .id_f0, .c01, h => nomatch h
  | .id_f1, .id_id0, h => nomatch h
  | .id_f1, .id_f0, h => nomatch h
  | .id_f1, .id_f1, h => nomatch h
  | .id_f1, .c01, h => nomatch h
  | .c01, .id_id0, h => nomatch h
  | .c01, .id_f0, h => nomatch h
  | .c01, .id_f1, h => nomatch h
  | .c01, .c01, h => nomatch h

def G2Cat : Strict2Cat.{u} where
  Obj := G1Obj.{u}
  Cell1 := G2Cell1.{u}
  Cell2 := G2Cell2.{u}
  src1 := G2_src1
  tgt1 := G2_tgt1
  id1 := G2_id1
  comp1 := G2_comp1
  src1_id x := by cases x <;> rfl
  tgt1_id x := by cases x <;> rfl
  src1_comp f g h := by cases f <;> cases g <;> first | rfl | cases h
  tgt1_comp f g h := by cases f <;> cases g <;> first | rfl | cases h
  id1_comp f _ := by cases f <;> rfl
  comp1_id f _ := by cases f <;> rfl
  comp1_assoc f g k h1 h2 h3 _ := by
    cases f <;> cases g <;> cases k <;> dsimp [G2_tgt1, G2_src1, G2_comp1] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
  src2 := G2_src2
  tgt2 := G2_tgt2
  src1_src2_eq_tgt2 α := by cases α <;> rfl
  tgt1_src2_eq_tgt2 α := by cases α <;> rfl
  id2 := G2_id2
  vcomp := G2_vcomp
  hcomp := G2_hcomp
  src2_id f := by cases f <;> rfl
  tgt2_id f := by cases f <;> rfl
  src2_vcomp α β h := by cases α <;> cases β <;> first | rfl | cases h
  tgt2_vcomp α β h := by cases α <;> cases β <;> first | rfl | cases h
  id2_vcomp α _ := by cases α <;> rfl
  vcomp_id2 α _ := by cases α <;> rfl
  vcomp_assoc α β γ h1 h2 h3 _ := by
    cases α <;> cases β <;> cases γ <;> dsimp [G2_tgt2, G2_src2, G2_vcomp] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
  src2_hcomp α β h := by cases α <;> cases β <;> first | rfl | cases h
  tgt2_hcomp α β h _ := by cases α <;> cases β <;> first | rfl | cases h
  hcomp_id2 f g h _ := by cases f <;> cases g <;> first | rfl | cases h
  id2_id1_hcomp α _ := by cases α <;> rfl
  hcomp_id2_id1 α _ := by cases α <;> rfl
  hcomp_assoc α β γ h1 h2 h3 _ := by
    cases α <;> cases β <;> cases γ <;> dsimp [G2_tgt1, G2_src1, G2_src2, G2_hcomp] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
  interchange α1 α2 β1 β2 hα hβ h1 h2 h3 _ := by
    cases α1 <;> cases α2 <;> dsimp [G2_tgt2, G2_src2] at hα <;> try contradiction
    all_goals (cases β1 <;> cases β2 <;> dsimp [G2_tgt2, G2_src2, G2_tgt1, G2_src1, G2_vcomp, G2_hcomp] at hβ h1 h2 h3 ⊢ <;> first | rfl | contradiction)

/-- 1-cells of the walking vertically composable pair of 2-cells `V2`. -/
inductive V2Cell1 : Type u
  | id0 | id1 | f0 | f1 | f2

def V2_src1 : V2Cell1.{u} → G1Obj.{u}
  | .id0 => .o0 | .id1 => .o1 | .f0 => .o0 | .f1 => .o0 | .f2 => .o0

def V2_tgt1 : V2Cell1.{u} → G1Obj.{u}
  | .id0 => .o0 | .id1 => .o1 | .f0 => .o1 | .f1 => .o1 | .f2 => .o1

def V2_id1 : G1Obj.{u} → V2Cell1.{u}
  | .o0 => .id0 | .o1 => .id1

def V2_comp1 : (f g : V2Cell1.{u}) → V2_tgt1 f = V2_src1 g → V2Cell1.{u}
  | .id0, g, _ => g
  | .id1, .id1, _ => .id1
  | .f0, .id1, _ => .f0
  | .f1, .id1, _ => .f1
  | .f2, .id1, _ => .f2
  | .id1, .id0, h => nomatch h
  | .id1, .f0, h => nomatch h
  | .id1, .f1, h => nomatch h
  | .id1, .f2, h => nomatch h
  | .f0, .id0, h => nomatch h
  | .f0, .f0, h => nomatch h
  | .f0, .f1, h => nomatch h
  | .f0, .f2, h => nomatch h
  | .f1, .id0, h => nomatch h
  | .f1, .f0, h => nomatch h
  | .f1, .f1, h => nomatch h
  | .f1, .f2, h => nomatch h
  | .f2, .id0, h => nomatch h
  | .f2, .f0, h => nomatch h
  | .f2, .f1, h => nomatch h
  | .f2, .f2, h => nomatch h

/-- 2-cells of `V2`. -/
inductive V2Cell2 : Type u
  | id_id0 | id_id1 | id_f0 | id_f1 | id_f2 | c01 | c12 | c02

def V2_src2 : V2Cell2.{u} → V2Cell1.{u}
  | .id_id0 => .id0 | .id_id1 => .id1 | .id_f0 => .f0 | .id_f1 => .f1 | .id_f2 => .f2
  | .c01 => .f0 | .c12 => .f1 | .c02 => .f0

def V2_tgt2 : V2Cell2.{u} → V2Cell1.{u}
  | .id_id0 => .id0 | .id_id1 => .id1 | .id_f0 => .f0 | .id_f1 => .f1 | .id_f2 => .f2
  | .c01 => .f1 | .c12 => .f2 | .c02 => .f2

def V2_id2 : V2Cell1.{u} → V2Cell2.{u}
  | .id0 => .id_id0 | .id1 => .id_id1 | .f0 => .id_f0 | .f1 => .id_f1 | .f2 => .id_f2

def V2_vcomp : (α β : V2Cell2.{u}) → V2_tgt2 α = V2_src2 β → V2Cell2.{u}
  | .id_id0, .id_id0, _ => .id_id0
  | .id_id1, .id_id1, _ => .id_id1
  | .id_f0, .id_f0, _ => .id_f0
  | .id_f0, .c01, _ => .c01
  | .id_f0, .c02, _ => .c02
  | .id_f1, .id_f1, _ => .id_f1
  | .id_f1, .c12, _ => .c12
  | .id_f2, .id_f2, _ => .id_f2
  | .c01, .id_f1, _ => .c01
  | .c01, .c12, _ => .c02
  | .c12, .id_f2, _ => .c12
  | .c02, .id_f2, _ => .c02
  | .id_id0, .id_id1, h => nomatch h
  | .id_id0, .id_f0, h => nomatch h
  | .id_id0, .id_f1, h => nomatch h
  | .id_id0, .id_f2, h => nomatch h
  | .id_id0, .c01, h => nomatch h
  | .id_id0, .c12, h => nomatch h
  | .id_id0, .c02, h => nomatch h
  | .id_id1, .id_id0, h => nomatch h
  | .id_id1, .id_f0, h => nomatch h
  | .id_id1, .id_f1, h => nomatch h
  | .id_id1, .id_f2, h => nomatch h
  | .id_id1, .c01, h => nomatch h
  | .id_id1, .c12, h => nomatch h
  | .id_id1, .c02, h => nomatch h
  | .id_f0, .id_id0, h => nomatch h
  | .id_f0, .id_id1, h => nomatch h
  | .id_f0, .id_f1, h => nomatch h
  | .id_f0, .id_f2, h => nomatch h
  | .id_f0, .c12, h => nomatch h
  | .id_f1, .id_id0, h => nomatch h
  | .id_f1, .id_id1, h => nomatch h
  | .id_f1, .id_f0, h => nomatch h
  | .id_f1, .id_f2, h => nomatch h
  | .id_f1, .c01, h => nomatch h
  | .id_f1, .c02, h => nomatch h
  | .id_f2, .id_id0, h => nomatch h
  | .id_f2, .id_id1, h => nomatch h
  | .id_f2, .id_f0, h => nomatch h
  | .id_f2, .id_f1, h => nomatch h
  | .id_f2, .c01, h => nomatch h
  | .id_f2, .c12, h => nomatch h
  | .id_f2, .c02, h => nomatch h
  | .c01, .id_id0, h => nomatch h
  | .c01, .id_id1, h => nomatch h
  | .c01, .id_f0, h => nomatch h
  | .c01, .id_f2, h => nomatch h
  | .c01, .c01, h => nomatch h
  | .c01, .c02, h => nomatch h
  | .c12, .id_id0, h => nomatch h
  | .c12, .id_id1, h => nomatch h
  | .c12, .id_f0, h => nomatch h
  | .c12, .id_f1, h => nomatch h
  | .c12, .c01, h => nomatch h
  | .c12, .c12, h => nomatch h
  | .c12, .c02, h => nomatch h
  | .c02, .id_id0, h => nomatch h
  | .c02, .id_id1, h => nomatch h
  | .c02, .id_f0, h => nomatch h
  | .c02, .id_f1, h => nomatch h
  | .c02, .c01, h => nomatch h
  | .c02, .c12, h => nomatch h
  | .c02, .c02, h => nomatch h

def V2_hcomp : (α β : V2Cell2.{u}) → V2_tgt1 (V2_src2 α) = V2_src1 (V2_src2 β) → V2Cell2.{u}
  | .id_id0, .id_id0, _ => .id_id0
  | .id_id0, .id_f0, _ => .id_f0
  | .id_id0, .id_f1, _ => .id_f1
  | .id_id0, .id_f2, _ => .id_f2
  | .id_id0, .c01, _ => .c01
  | .id_id0, .c12, _ => .c12
  | .id_id0, .c02, _ => .c02
  | .id_id0, .id_id1, h => nomatch h
  | .id_id1, .id_id1, _ => .id_id1
  | .id_f0, .id_id1, _ => .id_f0
  | .id_f1, .id_id1, _ => .id_f1
  | .id_f2, .id_id1, _ => .id_f2
  | .c01, .id_id1, _ => .c01
  | .c12, .id_id1, _ => .c12
  | .c02, .id_id1, _ => .c02
  | .id_id1, .id_id0, h => nomatch h
  | .id_id1, .id_f0, h => nomatch h
  | .id_id1, .id_f1, h => nomatch h
  | .id_id1, .id_f2, h => nomatch h
  | .id_id1, .c01, h => nomatch h
  | .id_id1, .c12, h => nomatch h
  | .id_id1, .c02, h => nomatch h
  | .id_f0, .id_id0, h => nomatch h
  | .id_f0, .id_f0, h => nomatch h
  | .id_f0, .id_f1, h => nomatch h
  | .id_f0, .id_f2, h => nomatch h
  | .id_f0, .c01, h => nomatch h
  | .id_f0, .c12, h => nomatch h
  | .id_f0, .c02, h => nomatch h
  | .id_f1, .id_id0, h => nomatch h
  | .id_f1, .id_f0, h => nomatch h
  | .id_f1, .id_f1, h => nomatch h
  | .id_f1, .id_f2, h => nomatch h
  | .id_f1, .c01, h => nomatch h
  | .id_f1, .c12, h => nomatch h
  | .id_f1, .c02, h => nomatch h
  | .id_f2, .id_id0, h => nomatch h
  | .id_f2, .id_f0, h => nomatch h
  | .id_f2, .id_f1, h => nomatch h
  | .id_f2, .id_f2, h => nomatch h
  | .id_f2, .c01, h => nomatch h
  | .id_f2, .c12, h => nomatch h
  | .id_f2, .c02, h => nomatch h
  | .c01, .id_id0, h => nomatch h
  | .c01, .id_f0, h => nomatch h
  | .c01, .id_f1, h => nomatch h
  | .c01, .id_f2, h => nomatch h
  | .c01, .c01, h => nomatch h
  | .c01, .c12, h => nomatch h
  | .c01, .c02, h => nomatch h
  | .c12, .id_id0, h => nomatch h
  | .c12, .id_f0, h => nomatch h
  | .c12, .id_f1, h => nomatch h
  | .c12, .id_f2, h => nomatch h
  | .c12, .c01, h => nomatch h
  | .c12, .c12, h => nomatch h
  | .c12, .c02, h => nomatch h
  | .c02, .id_id0, h => nomatch h
  | .c02, .id_f0, h => nomatch h
  | .c02, .id_f1, h => nomatch h
  | .c02, .id_f2, h => nomatch h
  | .c02, .c01, h => nomatch h
  | .c02, .c12, h => nomatch h
  | .c02, .c02, h => nomatch h

def V2Cat : Strict2Cat.{u} where
  Obj := G1Obj.{u}
  Cell1 := V2Cell1.{u}
  Cell2 := V2Cell2.{u}
  src1 := V2_src1
  tgt1 := V2_tgt1
  id1 := V2_id1
  comp1 := V2_comp1
  src1_id x := by cases x <;> rfl
  tgt1_id x := by cases x <;> rfl
  src1_comp f g h := by cases f <;> cases g <;> first | rfl | cases h
  tgt1_comp f g h := by cases f <;> cases g <;> first | rfl | cases h
  id1_comp f _ := by cases f <;> rfl
  comp1_id f _ := by cases f <;> rfl
  comp1_assoc f g k h1 h2 h3 _ := by
    cases f <;> cases g <;> cases k <;> dsimp [V2_tgt1, V2_src1, V2_comp1] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
  src2 := V2_src2
  tgt2 := V2_tgt2
  src1_src2_eq_tgt2 α := by cases α <;> rfl
  tgt1_src2_eq_tgt2 α := by cases α <;> rfl
  id2 := V2_id2
  vcomp := V2_vcomp
  hcomp := V2_hcomp
  src2_id f := by cases f <;> rfl
  tgt2_id f := by cases f <;> rfl
  src2_vcomp α β h := by cases α <;> cases β <;> first | rfl | cases h
  tgt2_vcomp α β h := by cases α <;> cases β <;> first | rfl | cases h
  id2_vcomp α _ := by cases α <;> rfl
  vcomp_id2 α _ := by cases α <;> rfl
  vcomp_assoc α β γ h1 h2 h3 _ := by
    cases α with
    | id_id0 => (cases β with | id_id0 => (cases γ with | id_id0 => rfl | _ => cases h2) | _ => cases h1)
    | id_id1 => (cases β with | id_id1 => (cases γ with | id_id1 => rfl | _ => cases h2) | _ => cases h1)
    | id_f0 =>
      cases β with
      | id_f0 => cases γ <;> first | rfl | cases h2
      | c01 => cases γ <;> first | rfl | cases h2
      | c02 => cases γ <;> first | rfl | cases h2
      | _ => cases h1
    | id_f1 =>
      cases β with
      | id_f1 => cases γ <;> first | rfl | cases h2
      | c12 => cases γ <;> first | rfl | cases h2
      | _ => cases h1
    | id_f2 => (cases β with | id_f2 => (cases γ with | id_f2 => rfl | _ => cases h2) | _ => cases h1)
    | c01 =>
      cases β with
      | id_f1 => cases γ <;> first | rfl | cases h2
      | c12 => cases γ <;> first | rfl | cases h2
      | _ => cases h1
    | c12 => (cases β with | id_f2 => (cases γ with | id_f2 => rfl | _ => cases h2) | _ => cases h1)
    | c02 => (cases β with | id_f2 => (cases γ with | id_f2 => rfl | _ => cases h2) | _ => cases h1)
  src2_hcomp α β h := by cases α <;> cases β <;> first | rfl | cases h
  tgt2_hcomp α β h _ := by cases α <;> cases β <;> first | rfl | cases h
  hcomp_id2 f g h _ := by cases f <;> cases g <;> first | rfl | cases h
  id2_id1_hcomp α _ := by cases α <;> rfl
  hcomp_id2_id1 α _ := by cases α <;> rfl
  hcomp_assoc α β γ h1 h2 h3 _ := by
    cases α with
    | id_id0 =>
      cases β with
      | id_id0 => cases γ <;> first | rfl | cases h3
      | id_id1 => cases h1
      | _ => (cases γ with | id_id1 => rfl | _ => cases h3)
    | _ =>
      cases β with
      | id_id1 => (cases γ with | id_id1 => rfl | _ => cases h3)
      | _ => cases h1
  interchange α1 α2 β1 β2 hα hβ h1 h2 h3 _ := by
    cases α1 with
    | id_id0 =>
      cases α2 with
      | id_id0 => cases β1 <;> cases β2 <;> first | rfl | nomatch hβ
      | _ => cases hα
    | _ =>
      cases β1 with
      | id_id1 =>
        cases β2 with
        | id_id1 => cases α2 <;> first | rfl | cases hα
        | _ => cases hβ
      | _ => cases h2

def G2Fun {B : Strict2Cat.{u}} (θ : B.Cell2) : Strict2Functor G2Cat.{u} B where
  mapObj
    | .o0 => B.src1 (B.src2 θ)
    | .o1 => B.tgt1 (B.src2 θ)
  map1
    | .id0 => B.id1 (B.src1 (B.src2 θ))
    | .id1 => B.id1 (B.tgt1 (B.src2 θ))
    | .f0 => B.src2 θ
    | .f1 => B.tgt2 θ
  map2
    | .id_id0 => B.id2 (B.id1 (B.src1 (B.src2 θ)))
    | .id_id1 => B.id2 (B.id1 (B.tgt1 (B.src2 θ)))
    | .id_f0 => B.id2 (B.src2 θ)
    | .id_f1 => B.id2 (B.tgt2 θ)
    | .c01 => θ
  map1_src f := by
    cases f
    · exact B.src1_id _
    · exact B.src1_id _
    · rfl
    · exact (B.src1_src2_eq_tgt2 θ).symm
  map1_tgt f := by
    cases f
    · exact B.tgt1_id _
    · exact B.tgt1_id _
    · rfl
    · exact (B.tgt1_src2_eq_tgt2 θ).symm
  map1_id x := by cases x <;> rfl
  map1_comp f g h h' := by
    cases f <;> cases g <;> try (cases h)
    · exact (comp1_id_left B _ _ (B.src1_id _).symm h').symm
    · exact (comp1_id_left B _ _ rfl h').symm
    · exact (comp1_id_left B _ _ (B.src1_src2_eq_tgt2 θ) h').symm
    · exact (comp1_id_left B _ _ (B.src1_id _).symm h').symm
    · exact (comp1_id_right B _ _ rfl h').symm
    · exact (comp1_id_right B _ _ (B.tgt1_src2_eq_tgt2 θ) h').symm
  map2_src α := by
    cases α
    · exact B.src2_id _
    · exact B.src2_id _
    · exact B.src2_id _
    · exact B.src2_id _
    · rfl
  map2_tgt α := by
    cases α
    · exact B.tgt2_id _
    · exact B.tgt2_id _
    · exact B.tgt2_id _
    · exact B.tgt2_id _
    · rfl
  map2_id f := by cases f <;> rfl
  map2_vcomp α β h h' := by
    cases α <;> cases β <;> try (cases h)
    · exact (vcomp_id_left B _ _ (B.src2_id _).symm h').symm
    · exact (vcomp_id_left B _ _ (B.src2_id _).symm h').symm
    · exact (vcomp_id_left B _ _ (B.src2_id _).symm h').symm
    · exact (vcomp_id_left B _ _ rfl h').symm
    · exact (vcomp_id_left B _ _ (B.src2_id _).symm h').symm
    · exact (vcomp_id_right B _ _ rfl h').symm
  map2_hcomp α β h h' := by
    cases α <;> cases β <;> try (cases h)
    · exact (hcomp_id_left B _ _ (by rw [B.src2_id, B.src1_id]) h').symm
    · exact (hcomp_id_left B _ _ (by rw [B.src2_id]) h').symm
    · exact (hcomp_id_left B _ _ (by rw [B.src2_id]; exact B.src1_src2_eq_tgt2 θ) h').symm
    · exact (hcomp_id_left B _ _ rfl h').symm
    · exact (hcomp_id_left B _ _ (by rw [B.src2_id, B.src1_id]) h').symm
    · exact (hcomp_id_right B _ _ (by rw [B.src2_id]) h').symm
    · exact (hcomp_id_right B _ _ (by rw [B.src2_id]; exact B.tgt1_src2_eq_tgt2 θ) h').symm
    · exact (hcomp_id_right B _ _ rfl h').symm

def V2Fun {B : Strict2Cat.{u}} (θ1 θ2 : B.Cell2) (h12 : B.tgt2 θ1 = B.src2 θ2) :
    Strict2Functor V2Cat.{u} B where
  mapObj
    | .o0 => B.src1 (B.src2 θ1)
    | .o1 => B.tgt1 (B.src2 θ1)
  map1
    | .id0 => B.id1 (B.src1 (B.src2 θ1))
    | .id1 => B.id1 (B.tgt1 (B.src2 θ1))
    | .f0 => B.src2 θ1
    | .f1 => B.tgt2 θ1
    | .f2 => B.tgt2 θ2
  map2
    | .id_id0 => B.id2 (B.id1 (B.src1 (B.src2 θ1)))
    | .id_id1 => B.id2 (B.id1 (B.tgt1 (B.src2 θ1)))
    | .id_f0 => B.id2 (B.src2 θ1)
    | .id_f1 => B.id2 (B.tgt2 θ1)
    | .id_f2 => B.id2 (B.tgt2 θ2)
    | .c01 => θ1
    | .c12 => θ2
    | .c02 => B.vcomp θ1 θ2 h12
  map1_src f := by
    cases f
    · exact B.src1_id _
    · exact B.src1_id _
    · rfl
    · exact (B.src1_src2_eq_tgt2 θ1).symm
    · exact ((B.src1_src2_eq_tgt2 θ2).symm.trans ((congrArg B.src1 h12.symm).trans (B.src1_src2_eq_tgt2 θ1).symm))
  map1_tgt f := by
    cases f
    · exact B.tgt1_id _
    · exact B.tgt1_id _
    · rfl
    · exact (B.tgt1_src2_eq_tgt2 θ1).symm
    · exact ((B.tgt1_src2_eq_tgt2 θ2).symm.trans ((congrArg B.tgt1 h12.symm).trans (B.tgt1_src2_eq_tgt2 θ1).symm))
  map1_id x := by cases x <;> rfl
  map1_comp f g h h' := by
    cases f <;> cases g <;> try (cases h)
    · exact (comp1_id_left B _ _ (B.src1_id _).symm h').symm
    · exact (comp1_id_left B _ _ rfl h').symm
    · exact (comp1_id_left B _ _ (B.src1_src2_eq_tgt2 θ1) h').symm
    · exact (comp1_id_left B _ _ ((B.src1_src2_eq_tgt2 θ1).trans ((congrArg B.src1 h12).trans (B.src1_src2_eq_tgt2 θ2))) h').symm
    · exact (comp1_id_left B _ _ (B.src1_id _).symm h').symm
    · exact (comp1_id_right B _ _ rfl h').symm
    · exact (comp1_id_right B _ _ (B.tgt1_src2_eq_tgt2 θ1) h').symm
    · exact (comp1_id_right B _ _ ((B.tgt1_src2_eq_tgt2 θ1).trans ((congrArg B.tgt1 h12).trans (B.tgt1_src2_eq_tgt2 θ2))) h').symm
  map2_src α := by
    cases α
    · exact B.src2_id _
    · exact B.src2_id _
    · exact B.src2_id _
    · exact B.src2_id _
    · exact B.src2_id _
    · rfl
    · exact h12.symm
    · exact B.src2_vcomp θ1 θ2 h12
  map2_tgt α := by
    cases α
    · exact B.tgt2_id _
    · exact B.tgt2_id _
    · exact B.tgt2_id _
    · exact B.tgt2_id _
    · exact B.tgt2_id _
    · rfl
    · rfl
    · exact B.tgt2_vcomp θ1 θ2 h12
  map2_id f := by cases f <;> rfl
  map2_vcomp α β h h' := by
    cases α <;> cases β <;> try (cases h)
    · exact (vcomp_id_left B _ _ (B.src2_id _).symm h').symm
    · exact (vcomp_id_left B _ _ (B.src2_id _).symm h').symm
    · exact (vcomp_id_left B _ _ (B.src2_id _).symm h').symm
    · exact (vcomp_id_left B _ _ rfl h').symm
    · exact (vcomp_id_left B _ _ (B.src2_vcomp θ1 θ2 h12).symm h').symm
    · exact (vcomp_id_left B _ _ (B.src2_id _).symm h').symm
    · exact (vcomp_id_left B _ _ h12 h').symm
    · exact (vcomp_id_left B _ _ (B.src2_id _).symm h').symm
    · exact (vcomp_id_right B _ _ rfl h').symm
    · rfl
    · exact (vcomp_id_right B _ _ rfl h').symm
    · exact (vcomp_id_right B _ _ (B.tgt2_vcomp θ1 θ2 h12).symm h').symm
  map2_hcomp α β h h' := by
    cases α <;> cases β <;> try (cases h)
    · exact (hcomp_id_left B _ _ (by rw [B.src2_id, B.src1_id]) h').symm
    · exact (hcomp_id_left B _ _ (by rw [B.src2_id]) h').symm
    · exact (hcomp_id_left B _ _ (by rw [B.src2_id]; exact B.src1_src2_eq_tgt2 θ1) h').symm
    · exact (hcomp_id_left B _ _ (by rw [B.src2_id]; exact (B.src1_src2_eq_tgt2 θ1).trans ((congrArg B.src1 h12).trans (B.src1_src2_eq_tgt2 θ2))) h').symm
    · exact (hcomp_id_left B _ _ rfl h').symm
    · exact (hcomp_id_left B _ _ ((B.src1_src2_eq_tgt2 θ1).trans (congrArg B.src1 h12)) h').symm
    · exact (hcomp_id_left B _ _ (by rw [B.src2_vcomp]) h').symm
    · exact (hcomp_id_left B _ _ (by rw [B.src2_id, B.src1_id]) h').symm
    · exact (hcomp_id_right B _ _ (by rw [B.src2_id]) h').symm
    · exact (hcomp_id_right B _ _ (by rw [B.src2_id]; exact B.tgt1_src2_eq_tgt2 θ1) h').symm
    · exact (hcomp_id_right B _ _ (by rw [B.src2_id]; exact (B.tgt1_src2_eq_tgt2 θ1).trans ((congrArg B.tgt1 h12).trans (B.tgt1_src2_eq_tgt2 θ2))) h').symm
    · exact (hcomp_id_right B _ _ rfl h').symm
    · exact (hcomp_id_right B _ _ ((B.tgt1_src2_eq_tgt2 θ1).trans (congrArg B.tgt1 h12)) h').symm
    · exact (hcomp_id_right B _ _ (by rw [B.src2_vcomp]) h').symm

def G2Slice {B : Strict2Cat.{u}} (θ : B.Cell2) : Slice2Obj B :=
  ⟨G2Cat.{u}, G2Fun θ⟩

def V2Slice {B : Strict2Cat.{u}} (θ1 θ2 : B.Cell2) (h12 : B.tgt2 θ1 = B.src2 θ2) : Slice2Obj B :=
  ⟨V2Cat.{u}, V2Fun θ1 θ2 h12⟩

def G1ToG2Tgt {B : Strict2Cat.{u}} (θ : B.Cell2) :
    Slice2Hom (G1Slice (B.tgt2 θ)) (G2Slice θ) where
  functor := disc2ToStrict
    (fun x => x)
    (fun | .id0 => .id0 | .id1 => .id1 | .arr => .f1)
    (fun f => by cases f <;> rfl)
    (fun f => by cases f <;> rfl)
    (fun x => by cases x <;> rfl)
    (fun f g h _ => by cases f <;> cases g <;> first | rfl | cases h)
  comm := by
    apply Strict2Functor.ext
    · intro x; cases x
      · exact B.src1_src2_eq_tgt2 θ
      · exact B.tgt1_src2_eq_tgt2 θ
    · intro f; cases f
      · exact congrArg B.id1 (B.src1_src2_eq_tgt2 θ)
      · exact congrArg B.id1 (B.tgt1_src2_eq_tgt2 θ)
      · rfl
    · intro α; cases α
      · exact congrArg (fun x => B.id2 (B.id1 x)) (B.src1_src2_eq_tgt2 θ)
      · exact congrArg (fun x => B.id2 (B.id1 x)) (B.tgt1_src2_eq_tgt2 θ)
      · rfl

def G1ToG2Src {B : Strict2Cat.{u}} (θ1 θ2 : B.Cell2) (h12 : B.tgt2 θ1 = B.src2 θ2) :
    Slice2Hom (G1Slice (B.tgt2 θ1)) (G2Slice θ2) where
  functor := disc2ToStrict
    (fun x => x)
    (fun | .id0 => .id0 | .id1 => .id1 | .arr => .f0)
    (fun f => by cases f <;> rfl)
    (fun f => by cases f <;> rfl)
    (fun x => by cases x <;> rfl)
    (fun f g h _ => by cases f <;> cases g <;> first | rfl | cases h)
  comm := by
    apply Strict2Functor.ext
    · intro x; cases x
      · exact congrArg B.src1 h12.symm
      · exact congrArg B.tgt1 h12.symm
    · intro f; cases f
      · exact congrArg (fun x => B.id1 (B.src1 x)) h12.symm
      · exact congrArg (fun x => B.id1 (B.tgt1 x)) h12.symm
      · exact h12.symm
    · intro α; cases α
      · exact congrArg (fun x => B.id2 (B.id1 (B.src1 x))) h12.symm
      · exact congrArg (fun x => B.id2 (B.id1 (B.tgt1 x))) h12.symm
      · exact congrArg B.id2 h12.symm

def G2TopToV2 {B : Strict2Cat.{u}} (θ1 θ2 : B.Cell2) (h12 : B.tgt2 θ1 = B.src2 θ2) :
    Slice2Hom (G2Slice θ1) (V2Slice θ1 θ2 h12) where
  functor :=
    { mapObj := fun x => x
      map1 := fun | .id0 => .id0 | .id1 => .id1 | .f0 => .f0 | .f1 => .f1
      map2 := fun | .id_id0 => .id_id0 | .id_id1 => .id_id1 | .id_f0 => .id_f0 | .id_f1 => .id_f1 | .c01 => .c01
      map1_src := fun f => by cases f <;> rfl
      map1_tgt := fun f => by cases f <;> rfl
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun f g h _ => by cases f <;> cases g <;> first | rfl | cases h
      map2_src := fun α => by cases α <;> rfl
      map2_tgt := fun α => by cases α <;> rfl
      map2_id := fun f => by cases f <;> rfl
      map2_vcomp := fun α β h _ => by cases α <;> cases β <;> first | rfl | cases h
      map2_hcomp := fun α β h _ => by cases α <;> cases β <;> first | rfl | cases h }
  comm := by
    apply Strict2Functor.ext
    · intro x; cases x <;> rfl
    · intro f; cases f <;> rfl
    · intro α; cases α <;> rfl

def G2BotToV2 {B : Strict2Cat.{u}} (θ1 θ2 : B.Cell2) (h12 : B.tgt2 θ1 = B.src2 θ2) :
    Slice2Hom (G2Slice θ2) (V2Slice θ1 θ2 h12) where
  functor :=
    { mapObj := fun x => x
      map1 := fun | .id0 => .id0 | .id1 => .id1 | .f0 => .f1 | .f1 => .f2
      map2 := fun | .id_id0 => .id_id0 | .id_id1 => .id_id1 | .id_f0 => .id_f1 | .id_f1 => .id_f2 | .c01 => .c12
      map1_src := fun f => by cases f <;> rfl
      map1_tgt := fun f => by cases f <;> rfl
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun f g h _ => by cases f <;> cases g <;> first | rfl | cases h
      map2_src := fun α => by cases α <;> rfl
      map2_tgt := fun α => by cases α <;> rfl
      map2_id := fun f => by cases f <;> rfl
      map2_vcomp := fun α β h _ => by cases α <;> cases β <;> first | rfl | cases h
      map2_hcomp := fun α β h _ => by cases α <;> cases β <;> first | rfl | cases h }
  comm := by
    apply Strict2Functor.ext
    · intro x; cases x
      · exact (B.src1_src2_eq_tgt2 θ1).trans (congrArg B.src1 h12)
      · exact (B.tgt1_src2_eq_tgt2 θ1).trans (congrArg B.tgt1 h12)
    · intro f; cases f
      · exact congrArg B.id1 ((B.src1_src2_eq_tgt2 θ1).trans (congrArg B.src1 h12))
      · exact congrArg B.id1 ((B.tgt1_src2_eq_tgt2 θ1).trans (congrArg B.tgt1 h12))
      · exact h12
      · rfl
    · intro α; cases α
      · exact congrArg (fun x => B.id2 (B.id1 x)) ((B.src1_src2_eq_tgt2 θ1).trans (congrArg B.src1 h12))
      · exact congrArg (fun x => B.id2 (B.id1 x)) ((B.tgt1_src2_eq_tgt2 θ1).trans (congrArg B.tgt1 h12))
      · exact congrArg B.id2 h12
      · rfl
      · rfl

/-- Strict pushout predicate in `2-Cat / B`. -/
def IsPushout2 {B : Strict2Cat.{u}} {Y0 Y1 Y2 Y : Slice2Obj B}
    (j1 : Slice2Hom Y0 Y1) (j2 : Slice2Hom Y0 Y2)
    (i1 : Slice2Hom Y1 Y) (i2 : Slice2Hom Y2 Y) : Prop :=
  compSlice2Hom j1 i1 = compSlice2Hom j2 i2 ∧
  ∀ (R : Slice2Obj B) (H1 : Slice2Hom Y1 R) (H2 : Slice2Hom Y2 R),
    compSlice2Hom j1 H1 = compSlice2Hom j2 H2 →
    ∃ H : Slice2Hom Y R, (compSlice2Hom i1 H = H1 ∧ compSlice2Hom i2 H = H2) ∧
      ∀ H' : Slice2Hom Y R, compSlice2Hom i1 H' = H1 ∧ compSlice2Hom i2 H' = H2 → H' = H

/-- `V2 = G2 ∪_{G1} G2` is a strict pushout in `Cat2 / B`. -/
theorem V2_pushout {B : Strict2Cat.{u}} (θ1 θ2 : B.Cell2) (h12 : B.tgt2 θ1 = B.src2 θ2) :
    IsPushout2 (G1ToG2Tgt θ1) (G1ToG2Src θ1 θ2 h12) (G2TopToV2 θ1 θ2 h12) (G2BotToV2 θ1 θ2 h12) := by
  refine ⟨?_, ?_⟩
  · apply Slice2Hom.ext; apply Strict2Functor.ext
    · intro x; cases x <;> rfl
    · intro f; cases f <;> rfl
    · intro α; cases α <;> rfl
  · intro Z M1 M2 hM
    have hO0 : M1.functor.mapObj .o0 = M2.functor.mapObj .o0 :=
      congrArg (fun H : Slice2Hom (G1Slice (B.tgt2 θ1)) Z => H.functor.mapObj .o0) hM
    have hO1 : M1.functor.mapObj .o1 = M2.functor.mapObj .o1 :=
      congrArg (fun H : Slice2Hom (G1Slice (B.tgt2 θ1)) Z => H.functor.mapObj .o1) hM
    have hId0 : M1.functor.map1 .id0 = M2.functor.map1 .id0 :=
      congrArg (fun H : Slice2Hom (G1Slice (B.tgt2 θ1)) Z => H.functor.map1 .id0) hM
    have hId1 : M1.functor.map1 .id1 = M2.functor.map1 .id1 :=
      congrArg (fun H : Slice2Hom (G1Slice (B.tgt2 θ1)) Z => H.functor.map1 .id1) hM
    have hF1 : M1.functor.map1 .f1 = M2.functor.map1 .f0 :=
      congrArg (fun H : Slice2Hom (G1Slice (B.tgt2 θ1)) Z => H.functor.map1 .arr) hM
    have hIdId0 : M1.functor.map2 .id_id0 = M2.functor.map2 .id_id0 :=
      congrArg (fun H : Slice2Hom (G1Slice (B.tgt2 θ1)) Z => H.functor.map2 .id0) hM
    have hIdId1 : M1.functor.map2 .id_id1 = M2.functor.map2 .id_id1 :=
      congrArg (fun H : Slice2Hom (G1Slice (B.tgt2 θ1)) Z => H.functor.map2 .id1) hM
    have hIdF1 : M1.functor.map2 .id_f1 = M2.functor.map2 .id_f0 :=
      congrArg (fun H : Slice2Hom (G1Slice (B.tgt2 θ1)) Z => H.functor.map2 .arr) hM
    have hC12 : Z.dom.tgt2 (M1.functor.map2 .c01) = Z.dom.src2 (M2.functor.map2 .c01) :=
      (M1.functor.map2_tgt .c01).trans (hF1.trans (M2.functor.map2_src .c01).symm)
    let mO : G1Obj.{u} → Z.dom.Obj := M1.functor.mapObj
    let m1 : V2Cell1.{u} → Z.dom.Cell1
      | .id0 => M1.functor.map1 .id0
      | .id1 => M1.functor.map1 .id1
      | .f0 => M1.functor.map1 .f0
      | .f1 => M1.functor.map1 .f1
      | .f2 => M2.functor.map1 .f1
    let m2 : V2Cell2.{u} → Z.dom.Cell2
      | .id_id0 => M1.functor.map2 .id_id0
      | .id_id1 => M1.functor.map2 .id_id1
      | .id_f0 => M1.functor.map2 .id_f0
      | .id_f1 => M1.functor.map2 .id_f1
      | .id_f2 => M2.functor.map2 .id_f1
      | .c01 => M1.functor.map2 .c01
      | .c12 => M2.functor.map2 .c01
      | .c02 => Z.dom.vcomp (M1.functor.map2 .c01) (M2.functor.map2 .c01) hC12
    let Hfun : Strict2Functor V2Cat.{u} Z.dom :=
      { mapObj := mO
        map1 := m1
        map2 := m2
        map1_src := fun f => by
          cases f
          · exact M1.functor.map1_src .id0
          · exact M1.functor.map1_src .id1
          · exact M1.functor.map1_src .f0
          · exact M1.functor.map1_src .f1
          · exact (M2.functor.map1_src .f1).trans hO0.symm
        map1_tgt := fun f => by
          cases f
          · exact M1.functor.map1_tgt .id0
          · exact M1.functor.map1_tgt .id1
          · exact M1.functor.map1_tgt .f0
          · exact M1.functor.map1_tgt .f1
          · exact (M2.functor.map1_tgt .f1).trans hO1.symm
        map1_id := fun x => by cases x; exact M1.functor.map1_id .o0; exact M1.functor.map1_id .o1
        map1_comp := fun f g h h' => by
          cases f <;> cases g <;> try (cases h)
          · exact M1.functor.map1_comp .id0 .id0 rfl h'
          · exact M1.functor.map1_comp .id0 .f0 rfl h'
          · exact M1.functor.map1_comp .id0 .f1 rfl h'
          · have h2' : Z.dom.tgt1 (M2.functor.map1 .id0) = Z.dom.src1 (M2.functor.map1 .f1) := by
              rw [← hId0]; exact h'
            exact (M2.functor.map1_comp .id0 .f1 rfl h2').trans (comp1_congr hId0.symm rfl h2' h')
          · exact M1.functor.map1_comp .id1 .id1 rfl h'
          · exact M1.functor.map1_comp .f0 .id1 rfl h'
          · exact M1.functor.map1_comp .f1 .id1 rfl h'
          · have h2' : Z.dom.tgt1 (M2.functor.map1 .f1) = Z.dom.src1 (M2.functor.map1 .id1) := by
              rw [← hId1]; exact h'
            exact (M2.functor.map1_comp .f1 .id1 rfl h2').trans (comp1_congr rfl hId1.symm h2' h')
        map2_src := fun α => by
          cases α
          · exact M1.functor.map2_src .id_id0
          · exact M1.functor.map2_src .id_id1
          · exact M1.functor.map2_src .id_f0
          · exact M1.functor.map2_src .id_f1
          · exact M2.functor.map2_src .id_f1
          · exact M1.functor.map2_src .c01
          · exact (M2.functor.map2_src .c01).trans hF1.symm
          · exact (Z.dom.src2_vcomp _ _ hC12).trans (M1.functor.map2_src .c01)
        map2_tgt := fun α => by
          cases α
          · exact M1.functor.map2_tgt .id_id0
          · exact M1.functor.map2_tgt .id_id1
          · exact M1.functor.map2_tgt .id_f0
          · exact M1.functor.map2_tgt .id_f1
          · exact M2.functor.map2_tgt .id_f1
          · exact M1.functor.map2_tgt .c01
          · exact M2.functor.map2_tgt .c01
          · exact (Z.dom.tgt2_vcomp _ _ hC12).trans (M2.functor.map2_tgt .c01)
        map2_id := fun f => by
          cases f
          · exact M1.functor.map2_id .id0
          · exact M1.functor.map2_id .id1
          · exact M1.functor.map2_id .f0
          · exact M1.functor.map2_id .f1
          · exact M2.functor.map2_id .f1
        map2_vcomp := fun α β h h' => by
          cases α <;> cases β <;> try (cases h)
          · exact M1.functor.map2_vcomp .id_id0 .id_id0 rfl h'
          · exact M1.functor.map2_vcomp .id_id1 .id_id1 rfl h'
          · exact M1.functor.map2_vcomp .id_f0 .id_f0 rfl h'
          · exact M1.functor.map2_vcomp .id_f0 .c01 rfl h'
          · have h1 : Z.dom.tgt2 (M1.functor.map2 .id_f0) = Z.dom.src2 (M1.functor.map2 .c01) :=
              (M1.functor.map2_tgt .id_f0).trans (M1.functor.map2_src .c01).symm
            have h2 : Z.dom.tgt2 (Z.dom.vcomp (M1.functor.map2 .id_f0) (M1.functor.map2 .c01) h1) =
                Z.dom.src2 (M2.functor.map2 .c01) := by rw [Z.dom.tgt2_vcomp]; exact hC12
            calc Z.dom.vcomp (M1.functor.map2 .c01) (M2.functor.map2 .c01) hC12
                = Z.dom.vcomp (Z.dom.vcomp (M1.functor.map2 .id_f0) (M1.functor.map2 .c01) h1)
                    (M2.functor.map2 .c01) h2 := by
                  exact vcomp_congr (M1.functor.map2_vcomp .id_f0 .c01 rfl h1) rfl hC12 h2
              _ = Z.dom.vcomp (M1.functor.map2 .id_f0)
                    (Z.dom.vcomp (M1.functor.map2 .c01) (M2.functor.map2 .c01) hC12) h' :=
                  Z.dom.vcomp_assoc _ _ _ h1 h2 hC12 h'
          · exact M1.functor.map2_vcomp .id_f1 .id_f1 rfl h'
          · have h2' : Z.dom.tgt2 (M2.functor.map2 .id_f0) = Z.dom.src2 (M2.functor.map2 .c01) := by
              rw [← hIdF1]; exact h'
            exact (M2.functor.map2_vcomp .id_f0 .c01 rfl h2').trans (vcomp_congr hIdF1.symm rfl h2' h')
          · exact M2.functor.map2_vcomp .id_f1 .id_f1 rfl h'
          · exact M1.functor.map2_vcomp .c01 .id_f1 rfl h'
          · rfl
          · exact M2.functor.map2_vcomp .c01 .id_f1 rfl h'
          · have h1 : Z.dom.tgt2 (M2.functor.map2 .c01) = Z.dom.src2 (M2.functor.map2 .id_f1) :=
              (M2.functor.map2_tgt .c01).trans (M2.functor.map2_src .id_f1).symm
            have h2 : Z.dom.tgt2 (M1.functor.map2 .c01) =
                Z.dom.src2 (Z.dom.vcomp (M2.functor.map2 .c01) (M2.functor.map2 .id_f1) h1) := by
              rw [Z.dom.src2_vcomp]; exact hC12
            calc Z.dom.vcomp (M1.functor.map2 .c01) (M2.functor.map2 .c01) hC12
                = Z.dom.vcomp (M1.functor.map2 .c01)
                    (Z.dom.vcomp (M2.functor.map2 .c01) (M2.functor.map2 .id_f1) h1) h2 :=
                  vcomp_congr rfl (M2.functor.map2_vcomp .c01 .id_f1 rfl h1) hC12 h2
              _ = Z.dom.vcomp (Z.dom.vcomp (M1.functor.map2 .c01) (M2.functor.map2 .c01) hC12)
                    (M2.functor.map2 .id_f1) h' :=
                  (Z.dom.vcomp_assoc _ _ _ hC12 h' h1 h2).symm
        map2_hcomp := fun α β h h' => by
          cases α <;> cases β <;> try (cases h)
          · exact M1.functor.map2_hcomp .id_id0 .id_id0 rfl h'
          · exact M1.functor.map2_hcomp .id_id0 .id_f0 rfl h'
          · exact M1.functor.map2_hcomp .id_id0 .id_f1 rfl h'
          · have h2' : Z.dom.tgt1 (Z.dom.src2 (M2.functor.map2 .id_id0)) = Z.dom.src1 (Z.dom.src2 (M2.functor.map2 .id_f1)) := by
              rw [← hIdId0]; exact h'
            exact (M2.functor.map2_hcomp .id_id0 .id_f1 rfl h2').trans (hcomp_congr hIdId0.symm rfl h2' h')
          · exact M1.functor.map2_hcomp .id_id0 .c01 rfl h'
          · have h2' : Z.dom.tgt1 (Z.dom.src2 (M2.functor.map2 .id_id0)) = Z.dom.src1 (Z.dom.src2 (M2.functor.map2 .c01)) := by
              rw [← hIdId0]; exact h'
            exact (M2.functor.map2_hcomp .id_id0 .c01 rfl h2').trans (hcomp_congr hIdId0.symm rfl h2' h')
          · have hId : M1.functor.map2 .id_id0 = Z.dom.id2 (Z.dom.id1 (Z.dom.src1 (Z.dom.src2 (M1.functor.map2 .c01)))) :=
              (M1.functor.map2_id .id0).trans (congrArg Z.dom.id2 ((M1.functor.map1_id .o0).trans (congrArg Z.dom.id1 ((M1.functor.map1_src .f0).symm.trans (congrArg Z.dom.src1 (M1.functor.map2_src .c01).symm)))))
            have ha : Z.dom.src1 (Z.dom.src2 (M1.functor.map2 .c01)) =
                Z.dom.src1 (Z.dom.src2 (Z.dom.vcomp (M1.functor.map2 .c01) (M2.functor.map2 .c01) hC12)) := by
              rw [Z.dom.src2_vcomp]
            have hId' : Z.dom.tgt1 (Z.dom.src2 (Z.dom.id2 (Z.dom.id1 (Z.dom.src1 (Z.dom.src2 (M1.functor.map2 .c01)))))) =
                Z.dom.src1 (Z.dom.src2 (Z.dom.vcomp (M1.functor.map2 .c01) (M2.functor.map2 .c01) hC12)) := by
              rw [← hId]; exact h'
            exact (hcomp_id_left Z.dom _ _ ha hId').symm.trans (hcomp_congr hId.symm rfl hId' h')
          · exact M1.functor.map2_hcomp .id_id1 .id_id1 rfl h'
          · exact M1.functor.map2_hcomp .id_f0 .id_id1 rfl h'
          · exact M1.functor.map2_hcomp .id_f1 .id_id1 rfl h'
          · have h2' : Z.dom.tgt1 (Z.dom.src2 (M2.functor.map2 .id_f1)) = Z.dom.src1 (Z.dom.src2 (M2.functor.map2 .id_id1)) := by
              rw [← hIdId1]; exact h'
            exact (M2.functor.map2_hcomp .id_f1 .id_id1 rfl h2').trans (hcomp_congr rfl hIdId1.symm h2' h')
          · exact M1.functor.map2_hcomp .c01 .id_id1 rfl h'
          · have h2' : Z.dom.tgt1 (Z.dom.src2 (M2.functor.map2 .c01)) = Z.dom.src1 (Z.dom.src2 (M2.functor.map2 .id_id1)) := by
              rw [← hIdId1]; exact h'
            exact (M2.functor.map2_hcomp .c01 .id_id1 rfl h2').trans (hcomp_congr rfl hIdId1.symm h2' h')
          · have hId : M1.functor.map2 .id_id1 = Z.dom.id2 (Z.dom.id1 (Z.dom.tgt1 (Z.dom.src2 (M1.functor.map2 .c01)))) :=
              (M1.functor.map2_id .id1).trans (congrArg Z.dom.id2 ((M1.functor.map1_id .o1).trans (congrArg Z.dom.id1 ((M1.functor.map1_tgt .f0).symm.trans (congrArg Z.dom.tgt1 (M1.functor.map2_src .c01).symm)))))
            have ha : Z.dom.tgt1 (Z.dom.src2 (M1.functor.map2 .c01)) =
                Z.dom.tgt1 (Z.dom.src2 (Z.dom.vcomp (M1.functor.map2 .c01) (M2.functor.map2 .c01) hC12)) := by
              rw [Z.dom.src2_vcomp]
            have hId' : Z.dom.tgt1 (Z.dom.src2 (Z.dom.vcomp (M1.functor.map2 .c01) (M2.functor.map2 .c01) hC12)) =
                Z.dom.src1 (Z.dom.src2 (Z.dom.id2 (Z.dom.id1 (Z.dom.tgt1 (Z.dom.src2 (M1.functor.map2 .c01)))))) := by
              rw [← hId]; exact h'
            exact (hcomp_id_right Z.dom _ _ ha hId').symm.trans (hcomp_congr rfl hId.symm hId' h') }
    let H : Slice2Hom (V2Slice θ1 θ2 h12) Z :=
      { functor := Hfun
        comm := by
          apply Strict2Functor.ext
          · intro x; cases x
            · exact congrArg (fun F : Strict2Functor G2Cat B => F.mapObj .o0) M1.comm
            · exact congrArg (fun F : Strict2Functor G2Cat B => F.mapObj .o1) M1.comm
          · intro f; cases f
            · exact congrArg (fun F : Strict2Functor G2Cat B => F.map1 .id0) M1.comm
            · exact congrArg (fun F : Strict2Functor G2Cat B => F.map1 .id1) M1.comm
            · exact congrArg (fun F : Strict2Functor G2Cat B => F.map1 .f0) M1.comm
            · exact congrArg (fun F : Strict2Functor G2Cat B => F.map1 .f1) M1.comm
            · exact congrArg (fun F : Strict2Functor G2Cat B => F.map1 .f1) M2.comm
          · intro α; cases α
            · exact congrArg (fun F : Strict2Functor G2Cat B => F.map2 .id_id0) M1.comm
            · exact congrArg (fun F : Strict2Functor G2Cat B => F.map2 .id_id1) M1.comm
            · exact congrArg (fun F : Strict2Functor G2Cat B => F.map2 .id_f0) M1.comm
            · exact congrArg (fun F : Strict2Functor G2Cat B => F.map2 .id_f1) M1.comm
            · exact congrArg (fun F : Strict2Functor G2Cat B => F.map2 .id_f1) M2.comm
            · exact congrArg (fun F : Strict2Functor G2Cat B => F.map2 .c01) M1.comm
            · exact congrArg (fun F : Strict2Functor G2Cat B => F.map2 .c01) M2.comm
            · have hP1 : Z.proj.map2 (M1.functor.map2 .c01) = θ1 :=
                congrArg (fun F : Strict2Functor G2Cat B => F.map2 .c01) M1.comm
              have hP2 : Z.proj.map2 (M2.functor.map2 .c01) = θ2 :=
                congrArg (fun F : Strict2Functor G2Cat B => F.map2 .c01) M2.comm
              have hP12 : B.tgt2 (Z.proj.map2 (M1.functor.map2 .c01)) =
                  B.src2 (Z.proj.map2 (M2.functor.map2 .c01)) := by
                rw [hP1, hP2]; exact h12
              exact (Z.proj.map2_vcomp _ _ hC12 hP12).trans (vcomp_congr hP1 hP2 hP12 h12) }
    refine ⟨H, ⟨?_, ?_⟩, ?_⟩
    · apply Slice2Hom.ext; apply Strict2Functor.ext
      · intro x; cases x <;> rfl
      · intro f; cases f <;> rfl
      · intro α; cases α <;> rfl
    · apply Slice2Hom.ext; apply Strict2Functor.ext
      · intro x; cases x; exact hO0; exact hO1
      · intro f; cases f; exact hId0; exact hId1; exact hF1; rfl
      · intro α; cases α; exact hIdId0; exact hIdId1; exact hIdF1; rfl; rfl
    · intro H' ⟨hH1, hH2⟩
      apply Slice2Hom.ext; apply Strict2Functor.ext
      · intro x; cases x
        · exact congrArg (fun F : Slice2Hom (G2Slice θ1) Z => F.functor.mapObj .o0) hH1
        · exact congrArg (fun F : Slice2Hom (G2Slice θ1) Z => F.functor.mapObj .o1) hH1
      · intro f; cases f
        · exact congrArg (fun F : Slice2Hom (G2Slice θ1) Z => F.functor.map1 .id0) hH1
        · exact congrArg (fun F : Slice2Hom (G2Slice θ1) Z => F.functor.map1 .id1) hH1
        · exact congrArg (fun F : Slice2Hom (G2Slice θ1) Z => F.functor.map1 .f0) hH1
        · exact congrArg (fun F : Slice2Hom (G2Slice θ1) Z => F.functor.map1 .f1) hH1
        · exact congrArg (fun F : Slice2Hom (G2Slice θ2) Z => F.functor.map1 .f1) hH2
      · intro α; cases α
        · exact congrArg (fun F : Slice2Hom (G2Slice θ1) Z => F.functor.map2 .id_id0) hH1
        · exact congrArg (fun F : Slice2Hom (G2Slice θ1) Z => F.functor.map2 .id_id1) hH1
        · exact congrArg (fun F : Slice2Hom (G2Slice θ1) Z => F.functor.map2 .id_f0) hH1
        · exact congrArg (fun F : Slice2Hom (G2Slice θ1) Z => F.functor.map2 .id_f1) hH1
        · exact congrArg (fun F : Slice2Hom (G2Slice θ2) Z => F.functor.map2 .id_f1) hH2
        · exact congrArg (fun F : Slice2Hom (G2Slice θ1) Z => F.functor.map2 .c01) hH1
        · exact congrArg (fun F : Slice2Hom (G2Slice θ2) Z => F.functor.map2 .c01) hH2
        · have h1 := congrArg (fun F : Slice2Hom (G2Slice θ1) Z => F.functor.map2 .c01) hH1
          have h2 := congrArg (fun F : Slice2Hom (G2Slice θ2) Z => F.functor.map2 .c01) hH2
          change H'.functor.map2 .c01 = M1.functor.map2 .c01 at h1
          change H'.functor.map2 .c12 = M2.functor.map2 .c01 at h2
          have hc : Z.dom.tgt2 (H'.functor.map2 .c01) = Z.dom.src2 (H'.functor.map2 .c12) := by
            rw [h1, h2]; exact hC12
          exact (H'.functor.map2_vcomp .c01 .c12 rfl hc).trans (vcomp_congr h1 h2 hc hC12)

/-- Extensionality for `Fact2Vert`. -/
theorem Fact2Vert.ext {E B : Strict2Cat.{u}} {P : Strict2Functor E B}
    {γ : E.Cell2} {θ1 θ2 : B.Cell2} {F1 F2 : Fact2Vert P γ θ1 θ2}
    (hα : F1.α = F2.α) (hβ : F1.β = F2.β) : F1 = F2 := by
  cases F1; cases F2; simp only at hα hβ; subst hα; subst hβ; rfl

/-- Vertical precomposition of a `Fact2Vert` by a 2-cell over `id_{src2 θ1}`. -/
def fact2Vert_vpre {E B : Strict2Cat.{u}} {P : Strict2Functor E B}
    {γ1 γ2 : E.Cell2} {θ1 θ2 : B.Cell2}
    (hγ : E.tgt2 γ1 = E.src2 γ2)
    (h1 : P.map2 γ1 = B.id2 (B.src2 θ1))
    (F : Fact2Vert P γ2 θ1 θ2) :
    Fact2Vert P (E.vcomp γ1 γ2 hγ) θ1 θ2 := by
  have h1α : E.tgt2 γ1 = E.src2 F.α := by
    have hs := congrArg E.src2 F.eq_γ; rw [E.src2_vcomp] at hs; exact hγ.trans hs.symm
  have hαβ : E.tgt2 (E.vcomp γ1 F.α h1α) = E.src2 F.β := by
    rw [E.tgt2_vcomp]; exact F.vcomp_ok
  refine ⟨E.vcomp γ1 F.α h1α, F.β, hαβ, ?_, ?_, F.map_β⟩
  · have h2 : E.tgt2 γ1 = E.src2 (E.vcomp F.α F.β F.vcomp_ok) := by rw [E.src2_vcomp]; exact h1α
    exact (E.vcomp_assoc γ1 F.α F.β h1α hαβ F.vcomp_ok h2).trans (vcomp_congr rfl F.eq_γ h2 hγ)
  · have hB : B.tgt2 (P.map2 γ1) = B.src2 (P.map2 F.α) := by
      rw [h1, F.map_α, B.tgt2_id]
    rw [P.map2_vcomp γ1 F.α h1α hB]
    exact (vcomp_congr h1 F.map_α hB (B.tgt2_id (B.src2 θ1))).trans (B.id2_vcomp θ1 (B.tgt2_id (B.src2 θ1)))

/-- Vertical postcomposition of a `Fact2Vert` by a 2-cell over `id_{tgt2 θ2}`. -/
def fact2Vert_vpost {E B : Strict2Cat.{u}} {P : Strict2Functor E B}
    {γ1 γ2 : E.Cell2} {θ1 θ2 : B.Cell2}
    (hγ : E.tgt2 γ1 = E.src2 γ2)
    (h2 : P.map2 γ2 = B.id2 (B.tgt2 θ2))
    (F : Fact2Vert P γ1 θ1 θ2) :
    Fact2Vert P (E.vcomp γ1 γ2 hγ) θ1 θ2 := by
  have hβ2 : E.tgt2 F.β = E.src2 γ2 := by
    have ht := congrArg E.tgt2 F.eq_γ; rw [E.tgt2_vcomp] at ht; exact ht.trans hγ
  have hαβ : E.tgt2 F.α = E.src2 (E.vcomp F.β γ2 hβ2) := by
    rw [E.src2_vcomp]; exact F.vcomp_ok
  refine ⟨F.α, E.vcomp F.β γ2 hβ2, hαβ, ?_, F.map_α, ?_⟩
  · have h1 : E.tgt2 (E.vcomp F.α F.β F.vcomp_ok) = E.src2 γ2 := by rw [E.tgt2_vcomp]; exact hβ2
    exact (E.vcomp_assoc F.α F.β γ2 F.vcomp_ok h1 hβ2 hαβ).symm.trans (vcomp_congr F.eq_γ rfl h1 hγ)
  · have hB : B.tgt2 (P.map2 F.β) = B.src2 (P.map2 γ2) := by
      rw [F.map_β, h2, B.src2_id]
    rw [P.map2_vcomp F.β γ2 hβ2 hB]
    exact (vcomp_congr F.map_β h2 hB (B.src2_id (B.tgt2 θ2)).symm).trans
      (B.vcomp_id2 θ2 (B.src2_id (B.tgt2 θ2)).symm)

/-- Horizontal left whiskering of a `Fact2Vert` by a 2-cell over `id_{id_{src1(src2 θ1)}}`. -/
def fact2Vert_hpre {E B : Strict2Cat.{u}} {P : Strict2Functor E B}
    {γ1 γ2 : E.Cell2} {θ1 θ2 : B.Cell2}
    (h12 : B.tgt2 θ1 = B.src2 θ2)
    (hγ : E.tgt1 (E.src2 γ1) = E.src1 (E.src2 γ2))
    (h1 : P.map2 γ1 = B.id2 (B.id1 (B.src1 (B.src2 θ1))))
    (F : Fact2Vert P γ2 θ1 θ2) :
    Fact2Vert P (E.hcomp γ1 γ2 hγ) θ1 θ2 := by
  have hα : E.tgt1 (E.src2 γ1) = E.src1 (E.src2 F.α) := by
    have hs := congrArg E.src2 F.eq_γ; rw [E.src2_vcomp] at hs; exact hγ.trans (congrArg E.src1 hs.symm)
  have hβ : E.tgt1 (E.src2 (E.id2 (E.tgt2 γ1))) = E.src1 (E.src2 F.β) := by
    rw [E.src2_id, ← E.tgt1_src2_eq_tgt2, hα, E.src1_src2_eq_tgt2, F.vcomp_ok]
  have hv1 : E.tgt2 γ1 = E.src2 (E.id2 (E.tgt2 γ1)) := (E.src2_id _).symm
  have hαβ : E.tgt2 (E.hcomp γ1 F.α hα) = E.src2 (E.hcomp (E.id2 (E.tgt2 γ1)) F.β hβ) := by
    have hα' : E.tgt1 (E.tgt2 γ1) = E.src1 (E.tgt2 F.α) := by
      rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hα
    rw [E.tgt2_hcomp γ1 F.α hα hα', E.src2_hcomp]
    exact comp1_congr (E.src2_id _).symm F.vcomp_ok hα' hβ
  have hVγ1 : E.vcomp γ1 (E.id2 (E.tgt2 γ1)) hv1 = γ1 := E.vcomp_id2 γ1 hv1
  have hVh : E.tgt1 (E.src2 (E.vcomp γ1 (E.id2 (E.tgt2 γ1)) hv1)) =
      E.src1 (E.src2 (E.vcomp F.α F.β F.vcomp_ok)) := by
    rw [E.src2_vcomp, E.src2_vcomp]; exact hα
  refine ⟨E.hcomp γ1 F.α hα, E.hcomp (E.id2 (E.tgt2 γ1)) F.β hβ, hαβ, ?_, ?_, ?_⟩
  · exact (E.interchange γ1 (E.id2 (E.tgt2 γ1)) F.α F.β hv1 F.vcomp_ok hVh hα hβ hαβ).symm.trans
      (hcomp_congr hVγ1 F.eq_γ hVh hγ)
  · have hB : B.tgt1 (B.src2 (P.map2 γ1)) = B.src1 (B.src2 (P.map2 F.α)) := by
      rw [h1, F.map_α, B.src2_id, B.tgt1_id]
    rw [P.map2_hcomp γ1 F.α hα hB]
    exact (hcomp_congr h1 F.map_α hB (by rw [B.src2_id, B.tgt1_id])).trans
      (B.id2_id1_hcomp θ1 (by rw [B.src2_id, B.tgt1_id]))
  · have hId : P.map2 (E.id2 (E.tgt2 γ1)) = B.id2 (B.id1 (B.src1 (B.src2 θ2))) := by
      have ht : P.map1 (E.tgt2 γ1) = B.id1 (B.src1 (B.src2 θ1)) := by
        rw [← P.map2_tgt, h1, B.tgt2_id]
      rw [P.map2_id, ht, ← h12, B.src1_src2_eq_tgt2]
    have hB : B.tgt1 (B.src2 (P.map2 (E.id2 (E.tgt2 γ1)))) = B.src1 (B.src2 (P.map2 F.β)) := by
      rw [hId, F.map_β, B.src2_id, B.tgt1_id]
    rw [P.map2_hcomp _ F.β hβ hB]
    exact (hcomp_congr hId F.map_β hB (by rw [B.src2_id, B.tgt1_id])).trans
      (B.id2_id1_hcomp θ2 (by rw [B.src2_id, B.tgt1_id]))

/-- Horizontal right whiskering of a `Fact2Vert` by a 2-cell over `id_{id_{tgt1(src2 θ1)}}`. -/
def fact2Vert_hpost {E B : Strict2Cat.{u}} {P : Strict2Functor E B}
    {γ1 γ2 : E.Cell2} {θ1 θ2 : B.Cell2}
    (h12 : B.tgt2 θ1 = B.src2 θ2)
    (hγ : E.tgt1 (E.src2 γ1) = E.src1 (E.src2 γ2))
    (h2 : P.map2 γ2 = B.id2 (B.id1 (B.tgt1 (B.src2 θ1))))
    (F : Fact2Vert P γ1 θ1 θ2) :
    Fact2Vert P (E.hcomp γ1 γ2 hγ) θ1 θ2 := by
  have hα : E.tgt1 (E.src2 F.α) = E.src1 (E.src2 γ2) := by
    have hs := congrArg E.src2 F.eq_γ; rw [E.src2_vcomp] at hs; exact (congrArg E.tgt1 hs).trans hγ
  have hβ : E.tgt1 (E.src2 F.β) = E.src1 (E.src2 (E.id2 (E.tgt2 γ2))) := by
    rw [E.src2_id, ← E.src1_src2_eq_tgt2, ← hα, ← F.vcomp_ok, ← E.tgt1_src2_eq_tgt2]
  have hv2 : E.tgt2 γ2 = E.src2 (E.id2 (E.tgt2 γ2)) := (E.src2_id _).symm
  have hαβ : E.tgt2 (E.hcomp F.α γ2 hα) = E.src2 (E.hcomp F.β (E.id2 (E.tgt2 γ2)) hβ) := by
    have hα' : E.tgt1 (E.tgt2 F.α) = E.src1 (E.tgt2 γ2) := by
      rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hα
    rw [E.tgt2_hcomp F.α γ2 hα hα', E.src2_hcomp]
    exact comp1_congr F.vcomp_ok (E.src2_id _).symm hα' hβ
  have hVγ2 : E.vcomp γ2 (E.id2 (E.tgt2 γ2)) hv2 = γ2 := E.vcomp_id2 γ2 hv2
  have hVh : E.tgt1 (E.src2 (E.vcomp F.α F.β F.vcomp_ok)) =
      E.src1 (E.src2 (E.vcomp γ2 (E.id2 (E.tgt2 γ2)) hv2)) := by
    rw [E.src2_vcomp, E.src2_vcomp]; exact hα
  refine ⟨E.hcomp F.α γ2 hα, E.hcomp F.β (E.id2 (E.tgt2 γ2)) hβ, hαβ, ?_, ?_, ?_⟩
  · exact (E.interchange F.α F.β γ2 (E.id2 (E.tgt2 γ2)) F.vcomp_ok hv2 hVh hα hβ hαβ).symm.trans
      (hcomp_congr F.eq_γ hVγ2 hVh hγ)
  · have hB : B.tgt1 (B.src2 (P.map2 F.α)) = B.src1 (B.src2 (P.map2 γ2)) := by
      rw [F.map_α, h2, B.src2_id, B.src1_id]
    rw [P.map2_hcomp F.α γ2 hα hB]
    exact (hcomp_congr F.map_α h2 hB (by rw [B.src2_id, B.src1_id])).trans
      (B.hcomp_id2_id1 θ1 (by rw [B.src2_id, B.src1_id]))
  · have hId : P.map2 (E.id2 (E.tgt2 γ2)) = B.id2 (B.id1 (B.tgt1 (B.src2 θ2))) := by
      have ht : P.map1 (E.tgt2 γ2) = B.id1 (B.tgt1 (B.src2 θ1)) := by
        rw [← P.map2_tgt, h2, B.tgt2_id]
      rw [P.map2_id, ht, ← h12, B.tgt1_src2_eq_tgt2]
    have hB : B.tgt1 (B.src2 (P.map2 F.β)) = B.src1 (B.src2 (P.map2 (E.id2 (E.tgt2 γ2)))) := by
      rw [F.map_β, hId, B.src2_id, B.src1_id]
    rw [P.map2_hcomp F.β _ hβ hB]
    exact (hcomp_congr F.map_β hId hB (by rw [B.src2_id, B.src1_id])).trans
      (B.hcomp_id2_id1 θ2 (by rw [B.src2_id, B.src1_id]))

/-- Part 2a: Existence of vertical 2-cell factorizations for exponentiable 2-functors. -/
theorem localConduche2_exists {E B : Strict2Cat.{u}} {P : Strict2Functor E B}
    (hExp : IsExponentiable2 P)
    (γ : E.Cell2) (θ1 θ2 : B.Cell2) (h12 : B.tgt2 θ1 = B.src2 θ2)
    (hγ : P.map2 γ = B.vcomp θ1 θ2 h12) :
    Nonempty (Fact2Vert P γ θ1 θ2) := by
  let PB := Pullback2Cat P (V2Fun θ1 θ2 h12)
  let Cell2Pred (α : PB.Cell2) : Prop :=
    α.1.2 = V2Cell2.c02 → Nonempty (Fact2Vert P α.1.1 θ1 θ2)
  have hPred_vcomp : ∀ (α β : PB.Cell2) (h : PB.tgt2 α = PB.src2 β),
      Cell2Pred α → Cell2Pred β → Cell2Pred (PB.vcomp α β h) := by
    rintro ⟨⟨α1, α2⟩, hα⟩ ⟨⟨β1, β2⟩, hβ⟩ h pα pβ heq
    have hE : E.tgt2 α1 = E.src2 β1 := congrArg (fun p => p.1.1) h
    have hV : V2_tgt2 α2 = V2_src2 β2 := congrArg (fun p => p.1.2) h
    cases α2 <;> cases β2 <;> try (cases hV) <;> try (cases heq)
    · rcases pβ rfl with ⟨F⟩; exact ⟨fact2Vert_vpre hE hα F⟩
    · exact ⟨⟨α1, β1, hE, rfl, hα, hβ⟩⟩
    · rcases pα rfl with ⟨F⟩; exact ⟨fact2Vert_vpost hE hβ F⟩
  have hPred_hcomp : ∀ (α β : PB.Cell2) (h : PB.tgt1 (PB.src2 α) = PB.src1 (PB.src2 β)),
      Cell2Pred α → Cell2Pred β → Cell2Pred (PB.hcomp α β h) := by
    rintro ⟨⟨α1, α2⟩, hα⟩ ⟨⟨β1, β2⟩, hβ⟩ h pα pβ heq
    have hE : E.tgt1 (E.src2 α1) = E.src1 (E.src2 β1) := congrArg (fun x => x.1.1) h
    have hV : V2_tgt1 (V2_src2 α2) = V2_src1 (V2_src2 β2) := congrArg (fun x => x.1.2) h
    cases α2 <;> cases β2 <;> try (cases hV) <;> try (cases heq)
    · rcases pβ rfl with ⟨F⟩; exact ⟨fact2Vert_hpre h12 hE hα F⟩
    · rcases pα rfl with ⟨F⟩; exact ⟨fact2Vert_hpost h12 hE hβ F⟩
  let Q2Dom : Strict2Cat.{u} :=
    { Obj := PB.Obj
      Cell1 := PB.Cell1
      Cell2 := { α : PB.Cell2 // Cell2Pred α }
      src1 := PB.src1
      tgt1 := PB.tgt1
      id1 := PB.id1
      comp1 := PB.comp1
      src1_id := PB.src1_id
      tgt1_id := PB.tgt1_id
      src1_comp := PB.src1_comp
      tgt1_comp := PB.tgt1_comp
      id1_comp := PB.id1_comp
      comp1_id := PB.comp1_id
      comp1_assoc := PB.comp1_assoc
      src2 := fun α => PB.src2 α.1
      tgt2 := fun α => PB.tgt2 α.1
      src1_src2_eq_tgt2 := fun α => PB.src1_src2_eq_tgt2 α.1
      tgt1_src2_eq_tgt2 := fun α => PB.tgt1_src2_eq_tgt2 α.1
      id2 := fun p => ⟨PB.id2 p, fun h => by rcases p with ⟨⟨_, p2⟩, _⟩; cases p2 <;> cases h⟩
      vcomp := fun α β h => ⟨PB.vcomp α.1 β.1 h, hPred_vcomp α.1 β.1 h α.2 β.2⟩
      hcomp := fun α β h => ⟨PB.hcomp α.1 β.1 h, hPred_hcomp α.1 β.1 h α.2 β.2⟩
      src2_id := fun p => PB.src2_id p
      tgt2_id := fun p => PB.tgt2_id p
      src2_vcomp := fun α β h => PB.src2_vcomp α.1 β.1 h
      tgt2_vcomp := fun α β h => PB.tgt2_vcomp α.1 β.1 h
      id2_vcomp := fun α h => Subtype.ext (PB.id2_vcomp α.1 h)
      vcomp_id2 := fun α h => Subtype.ext (PB.vcomp_id2 α.1 h)
      vcomp_assoc := fun α β γ h1 h2 h3 h4 => Subtype.ext (PB.vcomp_assoc α.1 β.1 γ.1 h1 h2 h3 h4)
      src2_hcomp := fun α β h => PB.src2_hcomp α.1 β.1 h
      tgt2_hcomp := fun α β h h' => PB.tgt2_hcomp α.1 β.1 h h'
      hcomp_id2 := fun p q h h' => Subtype.ext (PB.hcomp_id2 p q h h')
      id2_id1_hcomp := fun α h => Subtype.ext (PB.id2_id1_hcomp α.1 h)
      hcomp_id2_id1 := fun α h => Subtype.ext (PB.hcomp_id2_id1 α.1 h)
      hcomp_assoc := fun α β γ h1 h2 h3 h4 => Subtype.ext (PB.hcomp_assoc α.1 β.1 γ.1 h1 h2 h3 h4)
      interchange := fun α1 α2 β1 β2 hα hβ h1 h2 h3 h4 =>
        Subtype.ext (PB.interchange α1.1 α2.1 β1.1 β2.1 hα hβ h1 h2 h3 h4) }
  let Q2 : Slice2Obj E :=
    { dom := Q2Dom
      proj :=
        { mapObj := fun x => x.1.1
          map1 := fun p => p.1.1
          map2 := fun α => α.1.1.1
          map1_src := fun _ => rfl
          map1_tgt := fun _ => rfl
          map1_id := fun _ => rfl
          map1_comp := fun _ _ _ _ => rfl
          map2_src := fun _ => rfl
          map2_tgt := fun _ => rfl
          map2_id := fun _ => rfl
          map2_vcomp := fun _ _ _ _ => rfl
          map2_hcomp := fun _ _ _ _ => rfl } }
  let i1 := G2TopToV2 θ1 θ2 h12
  let i2 := G2BotToV2 θ1 θ2 h12
  let j1 := G1ToG2Tgt θ1
  let j2 := G1ToG2Src θ1 θ2 h12
  let liftTop : Slice2Hom (pullback2Obj P (G2Slice θ1)) Q2 :=
    { functor :=
        { mapObj := (pullback2Map P i1).functor.mapObj
          map1 := (pullback2Map P i1).functor.map1
          map2 := fun α => ⟨(pullback2Map P i1).functor.map2 α, fun h => by
            rcases α with ⟨⟨_, α2⟩, _⟩; cases α2 <;> cases h⟩
          map1_src := (pullback2Map P i1).functor.map1_src
          map1_tgt := (pullback2Map P i1).functor.map1_tgt
          map1_id := (pullback2Map P i1).functor.map1_id
          map1_comp := (pullback2Map P i1).functor.map1_comp
          map2_src := (pullback2Map P i1).functor.map2_src
          map2_tgt := (pullback2Map P i1).functor.map2_tgt
          map2_id := fun p => Subtype.ext ((pullback2Map P i1).functor.map2_id p)
          map2_vcomp := fun α β h h' => Subtype.ext ((pullback2Map P i1).functor.map2_vcomp α β h h')
          map2_hcomp := fun α β h h' => Subtype.ext ((pullback2Map P i1).functor.map2_hcomp α β h h') }
      comm := rfl }
  let liftBot : Slice2Hom (pullback2Obj P (G2Slice θ2)) Q2 :=
    { functor :=
        { mapObj := (pullback2Map P i2).functor.mapObj
          map1 := (pullback2Map P i2).functor.map1
          map2 := fun α => ⟨(pullback2Map P i2).functor.map2 α, fun h => by
            rcases α with ⟨⟨_, α2⟩, _⟩; cases α2 <;> cases h⟩
          map1_src := (pullback2Map P i2).functor.map1_src
          map1_tgt := (pullback2Map P i2).functor.map1_tgt
          map1_id := (pullback2Map P i2).functor.map1_id
          map1_comp := (pullback2Map P i2).functor.map1_comp
          map2_src := (pullback2Map P i2).functor.map2_src
          map2_tgt := (pullback2Map P i2).functor.map2_tgt
          map2_id := fun p => Subtype.ext ((pullback2Map P i2).functor.map2_id p)
          map2_vcomp := fun α β h h' => Subtype.ext ((pullback2Map P i2).functor.map2_vcomp α β h h')
          map2_hcomp := fun α β h h' => Subtype.ext ((pullback2Map P i2).functor.map2_hcomp α β h h') }
      comm := rfl }
  have hCompat : compSlice2Hom (pullback2Map P j1) liftTop =
      compSlice2Hom (pullback2Map P j2) liftBot := by
    apply Slice2Hom.ext; apply Strict2Functor.ext
    · intro x; rfl
    · intro p; rcases p with ⟨⟨p1, p2⟩, hp⟩; cases p2 <;> exact Subtype.ext rfl
    · intro α; rcases α with ⟨⟨α1, α2⟩, hα⟩; cases α2 <;> exact Subtype.ext (Subtype.ext rfl)
  rcases pushout_exists_of_exponentiable hExp j1 j2 i1 i2
      (fun R H1 H2 hM => let ⟨H, hH, _⟩ := (V2_pushout θ1 θ2 h12).2 R H1 H2 hM; ⟨H, hH⟩)
      Q2 liftTop liftBot hCompat with ⟨G, hG1, hG2⟩
  let γPB : PB.Cell2 := ⟨(γ, V2Cell2.c02), hγ⟩
  let img := G.functor.map2 γPB
  have hEeq : img.1.1.1 = γ :=
    congrArg (fun F : Strict2Functor PB E => F.map2 γPB) G.comm
  have hSrc0 : (G.functor.map1 (PB.src2 γPB)).1.2 = V2Cell1.f0 := by
    have hP0 : PB.src2 γPB = (pullback2Map P i1).functor.map1
        ⟨(E.src2 γ, G2Cell1.f0), by rw [← P.map2_src, hγ, B.src2_vcomp]; rfl⟩ := Subtype.ext rfl
    rw [hP0]
    exact congrArg (fun F : Slice2Hom (pullback2Obj P (G2Slice θ1)) Q2 =>
      (F.functor.map1 ⟨(E.src2 γ, G2Cell1.f0), by rw [← P.map2_src, hγ, B.src2_vcomp]; rfl⟩).1.2) hG1
  have hTgt2 : (G.functor.map1 (PB.tgt2 γPB)).1.2 = V2Cell1.f2 := by
    have hP2 : PB.tgt2 γPB = (pullback2Map P i2).functor.map1
        ⟨(E.tgt2 γ, G2Cell1.f1), by rw [← P.map2_tgt, hγ, B.tgt2_vcomp]; rfl⟩ := Subtype.ext rfl
    rw [hP2]
    exact congrArg (fun F : Slice2Hom (pullback2Obj P (G2Slice θ2)) Q2 =>
      (F.functor.map1 ⟨(E.tgt2 γ, G2Cell1.f1), by rw [← P.map2_tgt, hγ, B.tgt2_vcomp]; rfl⟩).1.2) hG2
  have hImgSrc : V2_src2 img.1.1.2 = V2Cell1.f0 :=
    (congrArg (fun p : PB.Cell1 => p.1.2) (G.functor.map2_src γPB)).trans hSrc0
  have hImgTgt : V2_tgt2 img.1.1.2 = V2Cell1.f2 :=
    (congrArg (fun p : PB.Cell1 => p.1.2) (G.functor.map2_tgt γPB)).trans hTgt2
  have hImgC02 : img.1.1.2 = V2Cell2.c02 := by
    cases h : img.1.1.2 <;> rw [h] at hImgSrc hImgTgt <;> dsimp [V2_src2, V2_tgt2] at hImgSrc hImgTgt <;>
      first | rfl | exact V2Cell1.noConfusion hImgSrc | exact V2Cell1.noConfusion hImgTgt
  have hFac := img.2 hImgC02
  rw [hEeq] at hFac
  exact hFac

/-- Tag type for connectedness of vertical 2-cell factorizations over `V2`. -/
def Tag2 {E B : Strict2Cat.{u}} (P : Strict2Functor E B) (θ1 θ2 : B.Cell2)
    (e : E.Cell2) : V2Cell2.{u} → Type u
  | .c02 => Quotient (eqvSetoid (Fact2VertStep P (γ := e) (θ1 := θ1) (θ2 := θ2)))
  | _ => PUnit.{u+1}

def idTag2 {E B : Strict2Cat.{u}} (P : Strict2Functor E B) (θ1 θ2 : B.Cell2)
    {h12 : B.tgt2 θ1 = B.src2 θ2} (p : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell1) :
    Tag2 P θ1 θ2 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).id2 p).1.1
      ((Pullback2Cat P (V2Fun θ1 θ2 h12)).id2 p).1.2 := by
  rcases p with ⟨⟨_, p2⟩, _⟩
  cases p2 <;> exact PUnit.unit

theorem sigma_tag2_ext {E B : Strict2Cat.{u}} {P : Strict2Functor E B} {θ1 θ2 : B.Cell2}
    {h12 : B.tgt2 θ1 = B.src2 θ2}
    {x y : Σ α : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell2, Tag2 P θ1 θ2 α.1.1 α.1.2}
    (h1 : x.1 = y.1)
    (h2 : h1 ▸ x.2 = y.2) : x = y := by
  cases x; cases y; simp only at h1; subst h1; simp only at h2; subst h2; rfl

/-- Vertical composition of `Tag2` tags along `V2_vcomp`. -/
def vcompTag2 {E B : Strict2Cat.{u}} (P : Strict2Functor E B) (θ1 θ2 : B.Cell2)
    {h12 : B.tgt2 θ1 = B.src2 θ2} :
    (α β : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell2) →
    (h : (Pullback2Cat P (V2Fun θ1 θ2 h12)).tgt2 α = (Pullback2Cat P (V2Fun θ1 θ2 h12)).src2 β) →
    Tag2 P θ1 θ2 α.1.1 α.1.2 → Tag2 P θ1 θ2 β.1.1 β.1.2 →
    Tag2 P θ1 θ2 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).vcomp α β h).1.1
      ((Pullback2Cat P (V2Fun θ1 θ2 h12)).vcomp α β h).1.2 := by
  rintro ⟨⟨α1, α2⟩, hα⟩ ⟨⟨β1, β2⟩, hβ⟩ h tα tβ
  have hE : E.tgt2 α1 = E.src2 β1 := congrArg (fun p => p.1.1) h
  have hV : V2_tgt2 α2 = V2_src2 β2 := congrArg (fun p => p.1.2) h
  cases α2 <;> cases β2 <;> try (cases hV)
  · exact PUnit.unit
  · exact PUnit.unit
  · exact PUnit.unit
  · exact PUnit.unit
  · refine Quotient.lift (fun F => Quotient.mk (eqvSetoid (Fact2VertStep P)) (fact2Vert_vpre hE hα F)) ?_ tβ
    intro F1 F2 hRel
    apply Quotient.sound
    induction hRel with
    | rel a b hab =>
      apply Relation.EqvGen.rel
      rcases hab with ⟨μ, h1, h2, hμ, hα', hβ'⟩
      have h1a : E.tgt2 α1 = E.src2 a.α := by
        have hs := congrArg E.src2 a.eq_γ; rw [E.src2_vcomp] at hs; exact hE.trans hs.symm
      have h1b : E.tgt2 α1 = E.src2 b.α := by
        have hs := congrArg E.src2 b.eq_γ; rw [E.src2_vcomp] at hs; exact hE.trans hs.symm
      have h1' : E.tgt2 (fact2Vert_vpre hE hα a).α = E.src2 μ := by
        change E.tgt2 (E.vcomp α1 a.α h1a) = E.src2 μ; rw [E.tgt2_vcomp]; exact h1
      refine ⟨μ, h1', h2, hμ, ?_, hβ'⟩
      change E.vcomp (E.vcomp α1 a.α h1a) μ h1' = E.vcomp α1 b.α h1b
      have ha1 : E.tgt2 α1 = E.src2 (E.vcomp a.α μ h1) := by rw [E.src2_vcomp]; exact h1a
      rw [E.vcomp_assoc α1 a.α μ h1a h1' h1 ha1]
      exact vcomp_congr rfl hα' ha1 h1b
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · exact PUnit.unit
  · exact PUnit.unit
  · exact PUnit.unit
  · exact PUnit.unit
  · exact Quotient.mk (eqvSetoid (Fact2VertStep P)) ⟨α1, β1, hE, rfl, hα, hβ⟩
  · exact PUnit.unit
  · refine Quotient.lift (fun F => Quotient.mk (eqvSetoid (Fact2VertStep P)) (fact2Vert_vpost hE hβ F)) ?_ tα
    intro F1 F2 hRel
    apply Quotient.sound
    induction hRel with
    | rel a b hab =>
      apply Relation.EqvGen.rel
      rcases hab with ⟨μ, h1, h2, hμ, hα', hβ'⟩
      have hb2 : E.tgt2 b.β = E.src2 β1 := by
        have ht := congrArg E.tgt2 b.eq_γ; rw [E.tgt2_vcomp] at ht; exact ht.trans hE
      have ha2 : E.tgt2 a.β = E.src2 β1 := by
        have ht := congrArg E.tgt2 a.eq_γ; rw [E.tgt2_vcomp] at ht; exact ht.trans hE
      have h2' : E.tgt2 μ = E.src2 (fact2Vert_vpost hE hβ b).β := by
        change E.tgt2 μ = E.src2 (E.vcomp b.β β1 hb2); rw [E.src2_vcomp]; exact h2
      refine ⟨μ, h1, h2', hμ, hα', ?_⟩
      change E.vcomp μ (E.vcomp b.β β1 hb2) h2' = E.vcomp a.β β1 ha2
      have hmb : E.tgt2 (E.vcomp μ b.β h2) = E.src2 β1 := by rw [E.tgt2_vcomp]; exact hb2
      rw [← E.vcomp_assoc μ b.β β1 h2 hmb hb2 h2']
      exact vcomp_congr hβ' rfl hmb ha2
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Horizontal composition of `Tag2` tags along `V2_hcomp`. -/
def hcompTag2 {E B : Strict2Cat.{u}} (P : Strict2Functor E B) (θ1 θ2 : B.Cell2)
    {h12 : B.tgt2 θ1 = B.src2 θ2} :
    (α β : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell2) →
    (h : (Pullback2Cat P (V2Fun θ1 θ2 h12)).tgt1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2 α) =
         (Pullback2Cat P (V2Fun θ1 θ2 h12)).src1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2 β)) →
    Tag2 P θ1 θ2 α.1.1 α.1.2 → Tag2 P θ1 θ2 β.1.1 β.1.2 →
    Tag2 P θ1 θ2 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp α β h).1.1
      ((Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp α β h).1.2 := by
  rintro ⟨⟨α1, α2⟩, hα⟩ ⟨⟨β1, β2⟩, hβ⟩ h tα tβ
  have hE : E.tgt1 (E.src2 α1) = E.src1 (E.src2 β1) := congrArg (fun x => x.1.1) h
  have hV : V2_tgt1 (V2_src2 α2) = V2_src1 (V2_src2 β2) := congrArg (fun x => x.1.2) h
  cases α2 <;> cases β2 <;> try (cases hV)
  · exact PUnit.unit
  · exact PUnit.unit
  · exact PUnit.unit
  · exact PUnit.unit
  · exact PUnit.unit
  · exact PUnit.unit
  · refine Quotient.lift (fun F => Quotient.mk (eqvSetoid (Fact2VertStep P)) (fact2Vert_hpre h12 hE hα F)) ?_ tβ
    intro F1 F2 hRel
    apply Quotient.sound
    induction hRel with
    | rel a b hab =>
      apply Relation.EqvGen.rel
      rcases hab with ⟨μ, h1, h2, hμ, hα', hβ'⟩
      have hαa : E.tgt1 (E.src2 α1) = E.src1 (E.src2 a.α) := by
        have hs := congrArg E.src2 a.eq_γ; rw [E.src2_vcomp] at hs; exact hE.trans (congrArg E.src1 hs.symm)
      have hαb : E.tgt1 (E.src2 α1) = E.src1 (E.src2 b.α) := by
        have hs := congrArg E.src2 b.eq_γ; rw [E.src2_vcomp] at hs; exact hE.trans (congrArg E.src1 hs.symm)
      have hIdμ : E.tgt1 (E.src2 (E.id2 (E.tgt2 α1))) = E.src1 (E.src2 μ) := by
        rw [E.src2_id, ← E.tgt1_src2_eq_tgt2, hαa, E.src1_src2_eq_tgt2, h1]
      have hIdb : E.tgt1 (E.src2 (E.id2 (E.tgt2 α1))) = E.src1 (E.src2 b.β) := by
        rw [E.src2_id, ← E.tgt1_src2_eq_tgt2, hαa, E.src1_src2_eq_tgt2, h1, E.src1_src2_eq_tgt2, h2]
      have hIda : E.tgt1 (E.src2 (E.id2 (E.tgt2 α1))) = E.src1 (E.src2 a.β) := by
        rw [E.src2_id, ← E.tgt1_src2_eq_tgt2, hαa, E.src1_src2_eq_tgt2, a.vcomp_ok]
      let μ' := E.hcomp (E.id2 (E.tgt2 α1)) μ hIdμ
      have h1' : E.tgt2 (fact2Vert_hpre h12 hE hα a).α = E.src2 μ' := by
        have hαa' : E.tgt1 (E.tgt2 α1) = E.src1 (E.tgt2 a.α) := by
          rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hαa
        change E.tgt2 (E.hcomp α1 a.α hαa) = E.src2 (E.hcomp (E.id2 (E.tgt2 α1)) μ hIdμ)
        rw [E.tgt2_hcomp α1 a.α hαa hαa', E.src2_hcomp]
        exact comp1_congr (E.src2_id _).symm h1 hαa' hIdμ
      have h2' : E.tgt2 μ' = E.src2 (fact2Vert_hpre h12 hE hα b).β := by
        have hIdμ' : E.tgt1 (E.tgt2 (E.id2 (E.tgt2 α1))) = E.src1 (E.tgt2 μ) := by
          rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hIdμ
        change E.tgt2 (E.hcomp (E.id2 (E.tgt2 α1)) μ hIdμ) = E.src2 (E.hcomp (E.id2 (E.tgt2 α1)) b.β hIdb)
        rw [E.tgt2_hcomp _ μ hIdμ hIdμ', E.src2_hcomp]
        exact comp1_congr ((E.tgt2_id _).trans (E.src2_id _).symm) h2 hIdμ' hIdb
      have hPμ' : P.map2 μ' = B.id2 (B.tgt2 θ1) := by
        have hPId : P.map2 (E.id2 (E.tgt2 α1)) = B.id2 (B.id1 (B.src1 (B.tgt2 θ1))) := by
          have ht : P.map1 (E.tgt2 α1) = B.id1 (B.src1 (B.src2 θ1)) := by
            dsimp only [V2Fun] at hα; rw [← P.map2_tgt, hα, B.tgt2_id]
          rw [P.map2_id, ht, B.src1_src2_eq_tgt2]
        have hB : B.tgt1 (B.src2 (P.map2 (E.id2 (E.tgt2 α1)))) = B.src1 (B.src2 (P.map2 μ)) := by
          rw [hPId, hμ, B.src2_id, B.src2_id, B.tgt1_id]
        rw [P.map2_hcomp _ μ hIdμ hB]
        exact (hcomp_congr hPId hμ hB (by rw [B.src2_id, B.src2_id, B.tgt1_id])).trans
          (hcomp_id_left B (B.id2 (B.tgt2 θ1)) (B.src1 (B.tgt2 θ1)) (by rw [B.src2_id]) (by rw [B.src2_id, B.src2_id, B.tgt1_id]))
      refine ⟨μ', h1', h2', hPμ', ?_, ?_⟩
      · change E.vcomp (E.hcomp α1 a.α hαa) (E.hcomp (E.id2 (E.tgt2 α1)) μ hIdμ) h1' = E.hcomp α1 b.α hαb
        have hv1 : E.tgt2 α1 = E.src2 (E.id2 (E.tgt2 α1)) := (E.src2_id _).symm
        have hVh : E.tgt1 (E.src2 (E.vcomp α1 (E.id2 (E.tgt2 α1)) hv1)) = E.src1 (E.src2 (E.vcomp a.α μ h1)) := by
          rw [E.src2_vcomp, E.src2_vcomp]; exact hαa
        exact (E.interchange α1 (E.id2 (E.tgt2 α1)) a.α μ hv1 h1 hVh hαa hIdμ h1').symm.trans
          (hcomp_congr (E.vcomp_id2 α1 hv1) hα' hVh hαb)
      · change E.vcomp (E.hcomp (E.id2 (E.tgt2 α1)) μ hIdμ) (E.hcomp (E.id2 (E.tgt2 α1)) b.β hIdb) h2' =
            E.hcomp (E.id2 (E.tgt2 α1)) a.β hIda
        have hv1 : E.tgt2 (E.id2 (E.tgt2 α1)) = E.src2 (E.id2 (E.tgt2 α1)) :=
          (E.tgt2_id _).trans (E.src2_id _).symm
        have hVh : E.tgt1 (E.src2 (E.vcomp (E.id2 (E.tgt2 α1)) (E.id2 (E.tgt2 α1)) hv1)) =
            E.src1 (E.src2 (E.vcomp μ b.β h2)) := by
          rw [E.src2_vcomp, E.src2_vcomp]; exact hIdμ
        exact (E.interchange _ _ μ b.β hv1 h2 hVh hIdμ hIdb h2').symm.trans
          (hcomp_congr (vcomp_id_left E _ _ (E.src2_id _).symm hv1) hβ' hVh hIda)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · exact PUnit.unit
  · exact PUnit.unit
  · exact PUnit.unit
  · exact PUnit.unit
  · exact PUnit.unit
  · exact PUnit.unit
  · refine Quotient.lift (fun F => Quotient.mk (eqvSetoid (Fact2VertStep P)) (fact2Vert_hpost h12 hE hβ F)) ?_ tα
    intro F1 F2 hRel
    apply Quotient.sound
    induction hRel with
    | rel a b hab =>
      apply Relation.EqvGen.rel
      rcases hab with ⟨μ, h1, h2, hμ, hα', hβ'⟩
      have hαa : E.tgt1 (E.src2 a.α) = E.src1 (E.src2 β1) := by
        have hs := congrArg E.src2 a.eq_γ; rw [E.src2_vcomp] at hs; exact (congrArg E.tgt1 hs).trans hE
      have hαb : E.tgt1 (E.src2 b.α) = E.src1 (E.src2 β1) := by
        have hs := congrArg E.src2 b.eq_γ; rw [E.src2_vcomp] at hs; exact (congrArg E.tgt1 hs).trans hE
      have hIdμ : E.tgt1 (E.src2 μ) = E.src1 (E.src2 (E.id2 (E.tgt2 β1))) := by
        rw [E.src2_id, ← E.src1_src2_eq_tgt2, ← hαa, ← h1, ← E.tgt1_src2_eq_tgt2]
      have hIdb : E.tgt1 (E.src2 b.β) = E.src1 (E.src2 (E.id2 (E.tgt2 β1))) := by
        rw [E.src2_id, ← E.src1_src2_eq_tgt2, ← hαa, ← h2, ← E.tgt1_src2_eq_tgt2, ← h1, ← E.tgt1_src2_eq_tgt2]
      have hIda : E.tgt1 (E.src2 a.β) = E.src1 (E.src2 (E.id2 (E.tgt2 β1))) := by
        rw [E.src2_id, ← E.src1_src2_eq_tgt2, ← hαa, ← a.vcomp_ok, ← E.tgt1_src2_eq_tgt2]
      let μ' := E.hcomp μ (E.id2 (E.tgt2 β1)) hIdμ
      have h1' : E.tgt2 (fact2Vert_hpost h12 hE hβ a).α = E.src2 μ' := by
        have hαa' : E.tgt1 (E.tgt2 a.α) = E.src1 (E.tgt2 β1) := by
          rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hαa
        change E.tgt2 (E.hcomp a.α β1 hαa) = E.src2 (E.hcomp μ (E.id2 (E.tgt2 β1)) hIdμ)
        rw [E.tgt2_hcomp a.α β1 hαa hαa', E.src2_hcomp]
        exact comp1_congr h1 (E.src2_id _).symm hαa' hIdμ
      have h2' : E.tgt2 μ' = E.src2 (fact2Vert_hpost h12 hE hβ b).β := by
        have hIdμ' : E.tgt1 (E.tgt2 μ) = E.src1 (E.tgt2 (E.id2 (E.tgt2 β1))) := by
          rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hIdμ
        change E.tgt2 (E.hcomp μ (E.id2 (E.tgt2 β1)) hIdμ) = E.src2 (E.hcomp b.β (E.id2 (E.tgt2 β1)) hIdb)
        rw [E.tgt2_hcomp μ _ hIdμ hIdμ', E.src2_hcomp]
        exact comp1_congr h2 ((E.tgt2_id _).trans (E.src2_id _).symm) hIdμ' hIdb
      have hPμ' : P.map2 μ' = B.id2 (B.tgt2 θ1) := by
        have hPId : P.map2 (E.id2 (E.tgt2 β1)) = B.id2 (B.id1 (B.tgt1 (B.tgt2 θ1))) := by
          have ht : P.map1 (E.tgt2 β1) = B.id1 (B.tgt1 (B.src2 θ1)) := by
            dsimp only [V2Fun] at hβ; rw [← P.map2_tgt, hβ, B.tgt2_id]
          rw [P.map2_id, ht, B.tgt1_src2_eq_tgt2]
        have hB : B.tgt1 (B.src2 (P.map2 μ)) = B.src1 (B.src2 (P.map2 (E.id2 (E.tgt2 β1)))) := by
          rw [hμ, hPId, B.src2_id, B.src2_id, B.src1_id]
        rw [P.map2_hcomp μ _ hIdμ hB]
        exact (hcomp_congr hμ hPId hB (by rw [B.src2_id, B.src2_id, B.src1_id])).trans
          (hcomp_id_right B (B.id2 (B.tgt2 θ1)) (B.tgt1 (B.tgt2 θ1)) (by rw [B.src2_id]) (by rw [B.src2_id, B.src2_id, B.src1_id]))
      refine ⟨μ', h1', h2', hPμ', ?_, ?_⟩
      · change E.vcomp (E.hcomp a.α β1 hαa) (E.hcomp μ (E.id2 (E.tgt2 β1)) hIdμ) h1' = E.hcomp b.α β1 hαb
        have hv2 : E.tgt2 β1 = E.src2 (E.id2 (E.tgt2 β1)) := (E.src2_id _).symm
        have hVh : E.tgt1 (E.src2 (E.vcomp a.α μ h1)) = E.src1 (E.src2 (E.vcomp β1 (E.id2 (E.tgt2 β1)) hv2)) := by
          rw [E.src2_vcomp, E.src2_vcomp]; exact hαa
        exact (E.interchange a.α μ β1 (E.id2 (E.tgt2 β1)) h1 hv2 hVh hαa hIdμ h1').symm.trans
          (hcomp_congr hα' (E.vcomp_id2 β1 hv2) hVh hαb)
      · change E.vcomp (E.hcomp μ (E.id2 (E.tgt2 β1)) hIdμ) (E.hcomp b.β (E.id2 (E.tgt2 β1)) hIdb) h2' =
            E.hcomp a.β (E.id2 (E.tgt2 β1)) hIda
        have hv2 : E.tgt2 (E.id2 (E.tgt2 β1)) = E.src2 (E.id2 (E.tgt2 β1)) :=
          (E.tgt2_id _).trans (E.src2_id _).symm
        have hVh : E.tgt1 (E.src2 (E.vcomp μ b.β h2)) =
            E.src1 (E.src2 (E.vcomp (E.id2 (E.tgt2 β1)) (E.id2 (E.tgt2 β1)) hv2)) := by
          rw [E.src2_vcomp, E.src2_vcomp]; exact hIdμ
        exact (E.interchange μ b.β _ _ h2 hv2 hVh hIdμ hIdb h2').symm.trans
          (hcomp_congr hβ' (vcomp_id_left E _ _ (E.src2_id _).symm hv2) hVh hIda)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Helper for equality of tagged `c02` 2-cells when factorizations agree componentwise. -/
theorem tag2_mk_eq_same {E B : Strict2Cat.{u}} {P : Strict2Functor E B} {θ1 θ2 : B.Cell2}
    {h12 : B.tgt2 θ1 = B.src2 θ2}
    {γ1 γ2 : E.Cell2} (hγ : γ1 = γ2)
    (h1 : P.map2 γ1 = (V2Fun θ1 θ2 h12).map2 V2Cell2.c02)
    (h2 : P.map2 γ2 = (V2Fun θ1 θ2 h12).map2 V2Cell2.c02)
    (F1 : Fact2Vert P γ1 θ1 θ2) (F2 : Fact2Vert P γ2 θ1 θ2)
    (hα : F1.α = F2.α) (hβ : F1.β = F2.β) :
    (⟨⟨(γ1, V2Cell2.c02), h1⟩, Quotient.mk (eqvSetoid (Fact2VertStep P)) F1⟩ :
      Σ r : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell2, Tag2 P θ1 θ2 r.1.1 r.1.2) =
    ⟨⟨(γ2, V2Cell2.c02), h2⟩, Quotient.mk (eqvSetoid (Fact2VertStep P)) F2⟩ := by
  subst hγ
  have hEq := Fact2Vert.ext hα hβ
  subst hEq; rfl

/-- Helper for equality of tagged `c02` 2-cells connected by a single `Fact2VertStep` (reversed). -/
theorem tag2_mk_eq_step_symm {E B : Strict2Cat.{u}} {P : Strict2Functor E B} {θ1 θ2 : B.Cell2}
    {h12 : B.tgt2 θ1 = B.src2 θ2}
    {γ1 γ2 : E.Cell2} (hγ : γ1 = γ2)
    (h1 : P.map2 γ1 = (V2Fun θ1 θ2 h12).map2 V2Cell2.c02)
    (h2 : P.map2 γ2 = (V2Fun θ1 θ2 h12).map2 V2Cell2.c02)
    (F1 : Fact2Vert P γ1 θ1 θ2) (F2 : Fact2Vert P γ2 θ1 θ2)
    (μ : E.Cell2) (hm1 : E.tgt2 F2.α = E.src2 μ) (hm2 : E.tgt2 μ = E.src2 F1.β)
    (hmP : P.map2 μ = B.id2 (B.tgt2 θ1))
    (hα : E.vcomp F2.α μ hm1 = F1.α) (hβ : E.vcomp μ F1.β hm2 = F2.β) :
    (⟨⟨(γ1, V2Cell2.c02), h1⟩, Quotient.mk (eqvSetoid (Fact2VertStep P)) F1⟩ :
      Σ r : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell2, Tag2 P θ1 θ2 r.1.1 r.1.2) =
    ⟨⟨(γ2, V2Cell2.c02), h2⟩, Quotient.mk (eqvSetoid (Fact2VertStep P)) F2⟩ := by
  subst hγ
  exact sigma_tag2_ext (Subtype.ext rfl)
    (Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨μ, hm1, hm2, hmP, hα, hβ⟩)))

private theorem Q2c_hcomp_assoc {E B : Strict2Cat.{u}} (P : Strict2Functor E B)
    (θ1 θ2 : B.Cell2) (h12 : B.tgt2 θ1 = B.src2 θ2)
    (α β γ : Σ x : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell2, Tag2 P θ1 θ2 x.1.1 x.1.2)
    (h1 : (Pullback2Cat P (V2Fun θ1 θ2 h12)).tgt1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2 α.1) =
          (Pullback2Cat P (V2Fun θ1 θ2 h12)).src1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2 β.1))
    (h2 : (Pullback2Cat P (V2Fun θ1 θ2 h12)).tgt1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2
            ((⟨(Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp α.1 β.1 h1,
               hcompTag2 P θ1 θ2 α.1 β.1 h1 α.2 β.2⟩ :
               Σ x : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell2, Tag2 P θ1 θ2 x.1.1 x.1.2).1)) =
          (Pullback2Cat P (V2Fun θ1 θ2 h12)).src1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2 γ.1))
    (h3 : (Pullback2Cat P (V2Fun θ1 θ2 h12)).tgt1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2 β.1) =
          (Pullback2Cat P (V2Fun θ1 θ2 h12)).src1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2 γ.1))
    (h4 : (Pullback2Cat P (V2Fun θ1 θ2 h12)).tgt1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2 α.1) =
          (Pullback2Cat P (V2Fun θ1 θ2 h12)).src1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2
            ((⟨(Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp β.1 γ.1 h3,
               hcompTag2 P θ1 θ2 β.1 γ.1 h3 β.2 γ.2⟩ :
               Σ x : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell2, Tag2 P θ1 θ2 x.1.1 x.1.2).1))) :
    (⟨(Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp
        ((Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp α.1 β.1 h1) γ.1 h2,
      hcompTag2 P θ1 θ2 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp α.1 β.1 h1) γ.1 h2
        (hcompTag2 P θ1 θ2 α.1 β.1 h1 α.2 β.2) γ.2⟩ :
      Σ x : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell2, Tag2 P θ1 θ2 x.1.1 x.1.2) =
    ⟨(Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp α.1
        ((Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp β.1 γ.1 h3) h4,
      hcompTag2 P θ1 θ2 α.1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp β.1 γ.1 h3) h4
        α.2 (hcompTag2 P θ1 θ2 β.1 γ.1 h3 β.2 γ.2)⟩ := by
  let PB := Pullback2Cat P (V2Fun θ1 θ2 h12)
  have hAP := PB.hcomp_assoc α.1 β.1 γ.1 h1 h2 h3 h4
  rcases α with ⟨⟨⟨α1, α2⟩, hα⟩, tα⟩
  rcases β with ⟨⟨⟨β1, β2⟩, hβ⟩, tβ⟩
  rcases γ with ⟨⟨⟨γ1, γ2⟩, hγ'⟩, tγ⟩
  have hV1 : V2_tgt1 (V2_src2 α2) = V2_src1 (V2_src2 β2) := congrArg (fun x => x.1.2) h1
  have hV3 : V2_tgt1 (V2_src2 β2) = V2_src1 (V2_src2 γ2) := congrArg (fun x => x.1.2) h3
  have hE1 : E.tgt1 (E.src2 α1) = E.src1 (E.src2 β1) := congrArg (fun x => x.1.1) h1
  have hE2 : E.tgt1 (E.src2 (E.hcomp α1 β1 hE1)) = E.src1 (E.src2 γ1) := congrArg (fun x => x.1.1) h2
  have hE3 : E.tgt1 (E.src2 β1) = E.src1 (E.src2 γ1) := congrArg (fun x => x.1.1) h3
  have hE4 : E.tgt1 (E.src2 α1) = E.src1 (E.src2 (E.hcomp β1 γ1 hE3)) := congrArg (fun x => x.1.1) h4
  have hEassoc := E.hcomp_assoc α1 β1 γ1 hE1 hE2 hE3 hE4
  cases α2 with
  | id_id0 =>
    cases β2 with
    | id_id0 =>
      cases γ2 with
      | c02 =>
        refine Quotient.inductionOn tγ (fun F => ?_)
        apply tag2_mk_eq_same hEassoc _ _ _ _
        · exact E.hcomp_assoc α1 β1 F.α hE1 _ _ _
        · have h1' : E.tgt1 (E.tgt2 α1) = E.src1 (E.tgt2 β1) := by
            rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hE1
          have hId : E.id2 (E.tgt2 (E.hcomp α1 β1 hE1)) =
              E.hcomp (E.id2 (E.tgt2 α1)) (E.id2 (E.tgt2 β1)) (by rw [E.src2_id, E.src2_id]; exact h1') := by
            rw [E.tgt2_hcomp α1 β1 hE1 h1']; exact (E.hcomp_id2 _ _ _ h1').symm
          have h_lhs : E.tgt1 (E.src2 (E.id2 (E.tgt2 (E.hcomp α1 β1 hE1)))) = E.src1 (E.src2 F.β) := by
            rw [E.src2_id, ← E.tgt1_src2_eq_tgt2, hE2]
            have hs := congrArg E.src2 F.eq_γ; rw [E.src2_vcomp] at hs
            rw [← hs, E.src1_src2_eq_tgt2, F.vcomp_ok]
          have h2_id : E.tgt1 (E.src2 (E.hcomp (E.id2 (E.tgt2 α1)) (E.id2 (E.tgt2 β1))
              (by rw [E.src2_id, E.src2_id]; exact h1'))) = E.src1 (E.src2 F.β) := by
            rw [← hId]; exact h_lhs
          exact (hcomp_congr hId rfl h_lhs h2_id).trans (E.hcomp_assoc (E.id2 (E.tgt2 α1)) (E.id2 (E.tgt2 β1)) F.β _ h2_id _ _)
      | id_id1 => cases hV3
      | _ => exact sigma_tag2_ext hAP rfl
    | id_id1 => cases hV1
    | c02 =>
      cases γ2 with
      | id_id1 =>
        refine Quotient.inductionOn tβ (fun F => ?_)
        apply tag2_mk_eq_same hEassoc _ _ _ _
        · exact E.hcomp_assoc α1 F.α γ1 _ _ _ _
        · exact E.hcomp_assoc (E.id2 (E.tgt2 α1)) F.β (E.id2 (E.tgt2 γ1)) _ _ _ _
      | _ => cases hV3
    | _ =>
      cases γ2 with
      | id_id1 => exact sigma_tag2_ext hAP rfl
      | _ => cases hV3
  | c02 =>
    cases β2 with
    | id_id1 =>
      cases γ2 with
      | id_id1 =>
        refine Quotient.inductionOn tα (fun F => ?_)
        apply tag2_mk_eq_same hEassoc _ _ _ _
        · exact E.hcomp_assoc F.α β1 γ1 _ _ hE3 _
        · have h3' : E.tgt1 (E.tgt2 β1) = E.src1 (E.tgt2 γ1) := by
            rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hE3
          have hId : E.id2 (E.tgt2 (E.hcomp β1 γ1 hE3)) =
              E.hcomp (E.id2 (E.tgt2 β1)) (E.id2 (E.tgt2 γ1)) (by rw [E.src2_id, E.src2_id]; exact h3') := by
            rw [E.tgt2_hcomp β1 γ1 hE3 h3']; exact (E.hcomp_id2 _ _ _ h3').symm
          have h_rhs : E.tgt1 (E.src2 F.β) = E.src1 (E.src2 (E.id2 (E.tgt2 (E.hcomp β1 γ1 hE3)))) := by
            rw [E.src2_id, ← E.src1_src2_eq_tgt2, ← hE4]
            have hs := congrArg E.src2 F.eq_γ; rw [E.src2_vcomp] at hs
            rw [← F.vcomp_ok, ← E.tgt1_src2_eq_tgt2, hs]
          have h4_id : E.tgt1 (E.src2 F.β) = E.src1 (E.src2 (E.hcomp (E.id2 (E.tgt2 β1)) (E.id2 (E.tgt2 γ1))
              (by rw [E.src2_id, E.src2_id]; exact h3'))) := by
            rw [← hId]; exact h_rhs
          exact (E.hcomp_assoc F.β (E.id2 (E.tgt2 β1)) (E.id2 (E.tgt2 γ1)) _ _ _ h4_id).trans
            (hcomp_congr rfl hId.symm h4_id h_rhs)
      | _ => cases hV3
    | _ => cases hV1
  | _ =>
    cases β2 with
    | id_id1 =>
      cases γ2 with
      | id_id1 => exact sigma_tag2_ext hAP rfl
      | _ => cases hV3
    | _ => cases hV1

private theorem Q2c_interchange {E B : Strict2Cat.{u}} (P : Strict2Functor E B)
    (θ1 θ2 : B.Cell2) (h12 : B.tgt2 θ1 = B.src2 θ2)
    (α1 α2 β1 β2 : Σ x : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell2, Tag2 P θ1 θ2 x.1.1 x.1.2)
    (hα : (Pullback2Cat P (V2Fun θ1 θ2 h12)).tgt2 α1.1 = (Pullback2Cat P (V2Fun θ1 θ2 h12)).src2 α2.1)
    (hβ : (Pullback2Cat P (V2Fun θ1 θ2 h12)).tgt2 β1.1 = (Pullback2Cat P (V2Fun θ1 θ2 h12)).src2 β2.1)
    (h1 : (Pullback2Cat P (V2Fun θ1 θ2 h12)).tgt1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2
            ((⟨(Pullback2Cat P (V2Fun θ1 θ2 h12)).vcomp α1.1 α2.1 hα,
               vcompTag2 P θ1 θ2 α1.1 α2.1 hα α1.2 α2.2⟩ :
               Σ x : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell2, Tag2 P θ1 θ2 x.1.1 x.1.2).1)) =
          (Pullback2Cat P (V2Fun θ1 θ2 h12)).src1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2
            ((⟨(Pullback2Cat P (V2Fun θ1 θ2 h12)).vcomp β1.1 β2.1 hβ,
               vcompTag2 P θ1 θ2 β1.1 β2.1 hβ β1.2 β2.2⟩ :
               Σ x : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell2, Tag2 P θ1 θ2 x.1.1 x.1.2).1)))
    (h2 : (Pullback2Cat P (V2Fun θ1 θ2 h12)).tgt1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2 α1.1) =
          (Pullback2Cat P (V2Fun θ1 θ2 h12)).src1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2 β1.1))
    (h3 : (Pullback2Cat P (V2Fun θ1 θ2 h12)).tgt1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2 α2.1) =
          (Pullback2Cat P (V2Fun θ1 θ2 h12)).src1 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).src2 β2.1))
    (h4 : (Pullback2Cat P (V2Fun θ1 θ2 h12)).tgt2
            ((⟨(Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp α1.1 β1.1 h2,
               hcompTag2 P θ1 θ2 α1.1 β1.1 h2 α1.2 β1.2⟩ :
               Σ x : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell2, Tag2 P θ1 θ2 x.1.1 x.1.2).1) =
          (Pullback2Cat P (V2Fun θ1 θ2 h12)).src2
            ((⟨(Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp α2.1 β2.1 h3,
               hcompTag2 P θ1 θ2 α2.1 β2.1 h3 α2.2 β2.2⟩ :
               Σ x : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell2, Tag2 P θ1 θ2 x.1.1 x.1.2).1)) :
    (⟨(Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp
        ((Pullback2Cat P (V2Fun θ1 θ2 h12)).vcomp α1.1 α2.1 hα)
        ((Pullback2Cat P (V2Fun θ1 θ2 h12)).vcomp β1.1 β2.1 hβ) h1,
      hcompTag2 P θ1 θ2 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).vcomp α1.1 α2.1 hα)
        ((Pullback2Cat P (V2Fun θ1 θ2 h12)).vcomp β1.1 β2.1 hβ) h1
        (vcompTag2 P θ1 θ2 α1.1 α2.1 hα α1.2 α2.2)
        (vcompTag2 P θ1 θ2 β1.1 β2.1 hβ β1.2 β2.2)⟩ :
      Σ x : (Pullback2Cat P (V2Fun θ1 θ2 h12)).Cell2, Tag2 P θ1 θ2 x.1.1 x.1.2) =
    ⟨(Pullback2Cat P (V2Fun θ1 θ2 h12)).vcomp
        ((Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp α1.1 β1.1 h2)
        ((Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp α2.1 β2.1 h3) h4,
      vcompTag2 P θ1 θ2 ((Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp α1.1 β1.1 h2)
        ((Pullback2Cat P (V2Fun θ1 θ2 h12)).hcomp α2.1 β2.1 h3) h4
        (hcompTag2 P θ1 θ2 α1.1 β1.1 h2 α1.2 β1.2)
        (hcompTag2 P θ1 θ2 α2.1 β2.1 h3 α2.2 β2.2)⟩ := by
  let PB := Pullback2Cat P (V2Fun θ1 θ2 h12)
  have hIP := PB.interchange α1.1 α2.1 β1.1 β2.1 hα hβ h1 h2 h3 h4
  rcases α1 with ⟨⟨⟨a1, a1v⟩, ha1⟩, ta1⟩
  rcases α2 with ⟨⟨⟨a2, a2v⟩, ha2⟩, ta2⟩
  rcases β1 with ⟨⟨⟨b1, b1v⟩, hb1⟩, tb1⟩
  rcases β2 with ⟨⟨⟨b2, b2v⟩, hb2⟩, tb2⟩
  have hVa : V2_tgt2 a1v = V2_src2 a2v := congrArg (fun p => p.1.2) hα
  have hVb : V2_tgt2 b1v = V2_src2 b2v := congrArg (fun p => p.1.2) hβ
  have hV2 : V2_tgt1 (V2_src2 a1v) = V2_src1 (V2_src2 b1v) := congrArg (fun x => x.1.2) h2
  have hEa : E.tgt2 a1 = E.src2 a2 := congrArg (fun p => p.1.1) hα
  have hEb : E.tgt2 b1 = E.src2 b2 := congrArg (fun p => p.1.1) hβ
  have hE1 : E.tgt1 (E.src2 (E.vcomp a1 a2 hEa)) = E.src1 (E.src2 (E.vcomp b1 b2 hEb)) := congrArg (fun x => x.1.1) h1
  have hE2 : E.tgt1 (E.src2 a1) = E.src1 (E.src2 b1) := congrArg (fun x => x.1.1) h2
  have hE3 : E.tgt1 (E.src2 a2) = E.src1 (E.src2 b2) := congrArg (fun x => x.1.1) h3
  have hE4 : E.tgt2 (E.hcomp a1 b1 hE2) = E.src2 (E.hcomp a2 b2 hE3) := congrArg (fun p => p.1.1) h4
  have hEint := E.interchange a1 a2 b1 b2 hEa hEb hE1 hE2 hE3 hE4
  cases a1v with
  | id_id0 =>
    cases a2v with
    | id_id0 =>
      cases b1v with
      | id_f0 =>
        cases b2v with
        | c02 =>
          refine Quotient.inductionOn tb2 (fun F => ?_)
          have h1F : E.tgt2 b1 = E.src2 F.α := by
            have hs := congrArg E.src2 F.eq_γ; rw [E.src2_vcomp] at hs; exact hEb.trans hs.symm
          have hTgtA : E.tgt2 (E.vcomp a1 a2 hEa) = E.tgt2 a2 := E.tgt2_vcomp a1 a2 hEa
          apply tag2_mk_eq_same hEint _ _ _ _
          · exact E.interchange a1 a2 b1 F.α hEa h1F _ hE2 _ _
          · exact hcomp_congr (congrArg E.id2 hTgtA) rfl _ _
        | id_f0 => exact sigma_tag2_ext hIP rfl
        | c01 => exact sigma_tag2_ext hIP rfl
        | _ => cases hVb
      | c01 =>
        cases b2v with
        | c12 =>
          have hμh : E.tgt1 (E.src2 a2) = E.src1 (E.src2 (E.id2 (E.tgt2 b1))) := by
            rw [E.src2_id, ← E.src1_src2_eq_tgt2, ← hE2, ← hEa, ← E.tgt1_src2_eq_tgt2]
          let μ := E.hcomp a2 (E.id2 (E.tgt2 b1)) hμh
          have hPμ : P.map2 μ = B.id2 (B.tgt2 θ1) := by
            dsimp only [V2Fun] at ha2 hb1
            have hB : B.tgt1 (B.src2 (P.map2 a2)) = B.src1 (B.src2 (P.map2 (E.id2 (E.tgt2 b1)))) := by
              rw [ha2, P.map2_id, ← P.map2_tgt, hb1, B.src2_id, B.src2_id, B.tgt1_id, B.src1_src2_eq_tgt2]
            rw [P.map2_hcomp a2 _ hμh hB]
            have h1id : P.map2 (E.id2 (E.tgt2 b1)) = B.id2 (B.tgt2 θ1) := by
              rw [P.map2_id, ← P.map2_tgt, hb1]
            exact (hcomp_congr ha2 h1id hB (by rw [B.src2_id, B.src2_id, B.tgt1_id, B.src1_src2_eq_tgt2])).trans
              (hcomp_id_left B (B.id2 (B.tgt2 θ1)) (B.src1 (B.src2 θ1)) (by rw [B.src2_id, B.src1_src2_eq_tgt2]) _)
          have hm1 : E.tgt2 (E.hcomp a1 b1 hE2) = E.src2 μ := by
            have hE2' : E.tgt1 (E.tgt2 a1) = E.src1 (E.tgt2 b1) := by
              rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hE2
            rw [E.tgt2_hcomp a1 b1 hE2 hE2', E.src2_hcomp]
            exact comp1_congr hEa (E.src2_id _).symm hE2' hμh
          have hm2_h : E.tgt1 (E.src2 (E.id2 (E.tgt2 (E.vcomp a1 a2 hEa)))) = E.src1 (E.src2 b2) := by
            rw [E.src2_id, E.tgt2_vcomp, ← E.tgt1_src2_eq_tgt2]; exact hE3
          have hm2 : E.tgt2 μ = E.src2 (E.hcomp (E.id2 (E.tgt2 (E.vcomp a1 a2 hEa))) b2 hm2_h) := by
            have hμh' : E.tgt1 (E.tgt2 a2) = E.src1 (E.tgt2 (E.id2 (E.tgt2 b1))) := by
              rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hμh
            rw [E.tgt2_hcomp a2 _ hμh hμh', E.src2_hcomp]
            exact comp1_congr ((E.tgt2_vcomp a1 a2 hEa).symm.trans (E.src2_id _).symm) ((E.tgt2_id _).trans hEb) hμh' hm2_h
          apply tag2_mk_eq_step_symm hEint _ _ _ _ μ hm1 hm2 hPμ
          · have hv : E.tgt2 b1 = E.src2 (E.id2 (E.tgt2 b1)) := (E.src2_id _).symm
            have h1v : E.tgt1 (E.src2 (E.vcomp a1 a2 hEa)) = E.src1 (E.src2 (E.vcomp b1 (E.id2 (E.tgt2 b1)) hv)) := by
              rw [E.src2_vcomp, E.src2_vcomp]; exact hE2
            exact (E.interchange a1 a2 b1 (E.id2 (E.tgt2 b1)) hEa hv h1v hE2 hμh hm1).symm.trans
              (hcomp_congr rfl (E.vcomp_id2 b1 hv) h1v _)
          · have hv1 : E.tgt2 a2 = E.src2 (E.id2 (E.tgt2 (E.vcomp a1 a2 hEa))) := by
              rw [E.src2_id, E.tgt2_vcomp]
            have hv2 : E.tgt2 (E.id2 (E.tgt2 b1)) = E.src2 b2 := by rw [E.tgt2_id]; exact hEb
            have h1v2 : E.tgt1 (E.src2 (E.vcomp a2 (E.id2 (E.tgt2 (E.vcomp a1 a2 hEa))) hv1)) =
                E.src1 (E.src2 (E.vcomp (E.id2 (E.tgt2 b1)) b2 hv2)) := by
              rw [E.src2_vcomp, E.src2_vcomp]; exact hμh
            exact (E.interchange a2 (E.id2 (E.tgt2 (E.vcomp a1 a2 hEa))) (E.id2 (E.tgt2 b1)) b2 hv1 hv2 h1v2 hμh hm2_h hm2).symm.trans
              (hcomp_congr (vcomp_id_right E a2 _ (E.tgt2_vcomp a1 a2 hEa) hv1) (vcomp_id_left E b2 _ hEb hv2) h1v2 hE3)
        | id_f1 => exact sigma_tag2_ext hIP rfl
        | _ => cases hVb
      | c02 =>
        cases b2v with
        | id_f2 =>
          refine Quotient.inductionOn tb1 (fun F => ?_)
          have hF2 : E.tgt2 F.β = E.src2 b2 := by
            have ht := congrArg E.tgt2 F.eq_γ; rw [E.tgt2_vcomp] at ht; exact ht.trans hEb
          have hμh : E.tgt1 (E.src2 a2) = E.src1 (E.src2 (E.id2 (E.tgt2 F.α))) := by
            rw [E.src2_id, ← E.src1_src2_eq_tgt2]
            have hs := congrArg E.src2 F.eq_γ; rw [E.src2_vcomp] at hs
            rw [← hEa, ← E.tgt1_src2_eq_tgt2, hE2, ← hs]
          let μ := E.hcomp a2 (E.id2 (E.tgt2 F.α)) hμh
          have hPμ : P.map2 μ = B.id2 (B.tgt2 θ1) := by
            have h1id : P.map2 (E.id2 (E.tgt2 F.α)) = B.id2 (B.tgt2 θ1) := by
              rw [P.map2_id, ← P.map2_tgt, F.map_α]
            dsimp only [V2Fun] at ha2
            have hB : B.tgt1 (B.src2 (P.map2 a2)) = B.src1 (B.src2 (P.map2 (E.id2 (E.tgt2 F.α)))) := by
              rw [ha2, h1id, B.src2_id, B.src2_id, B.tgt1_id, B.src1_src2_eq_tgt2]
            rw [P.map2_hcomp a2 _ hμh hB]
            exact (hcomp_congr ha2 h1id hB (by rw [B.src2_id, B.src2_id, B.tgt1_id, B.src1_src2_eq_tgt2])).trans
              (hcomp_id_left B (B.id2 (B.tgt2 θ1)) (B.src1 (B.src2 θ1)) (by rw [B.src2_id, B.src1_src2_eq_tgt2]) _)
          have hE2F : E.tgt1 (E.src2 a1) = E.src1 (E.src2 F.α) := by
            have hs := congrArg E.src2 F.eq_γ; rw [E.src2_vcomp] at hs; exact hE2.trans (congrArg E.src1 hs.symm)
          have hm1 : E.tgt2 (E.hcomp a1 F.α hE2F) = E.src2 μ := by
            have h1' : E.tgt1 (E.tgt2 a1) = E.src1 (E.tgt2 F.α) := by
              rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hE2F
            rw [E.tgt2_hcomp a1 F.α hE2F h1', E.src2_hcomp]
            exact comp1_congr hEa (E.src2_id _).symm h1' hμh
          have hm2_h : E.tgt1 (E.src2 (E.id2 (E.tgt2 (E.vcomp a1 a2 hEa)))) = E.src1 (E.src2 (E.vcomp F.β b2 hF2)) := by
            rw [E.src2_id, E.tgt2_vcomp, ← E.tgt1_src2_eq_tgt2, E.src2_vcomp, ← F.vcomp_ok, ← E.src2_id (E.tgt2 F.α)]; exact hμh
          have hm2 : E.tgt2 μ = E.src2 (E.hcomp (E.id2 (E.tgt2 (E.vcomp a1 a2 hEa))) (E.vcomp F.β b2 hF2) hm2_h) := by
            have hμh' : E.tgt1 (E.tgt2 a2) = E.src1 (E.tgt2 (E.id2 (E.tgt2 F.α))) := by
              rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hμh
            rw [E.tgt2_hcomp a2 _ hμh hμh', E.src2_hcomp]
            exact comp1_congr ((E.tgt2_vcomp a1 a2 hEa).symm.trans (E.src2_id _).symm)
              ((E.tgt2_id _).trans (F.vcomp_ok.trans (E.src2_vcomp F.β b2 hF2).symm)) hμh' hm2_h
          apply tag2_mk_eq_step_symm hEint _ _ _ _ μ hm1 hm2 hPμ
          · have hv : E.tgt2 F.α = E.src2 (E.id2 (E.tgt2 F.α)) := (E.src2_id _).symm
            have h1v : E.tgt1 (E.src2 (E.vcomp a1 a2 hEa)) = E.src1 (E.src2 (E.vcomp F.α (E.id2 (E.tgt2 F.α)) hv)) := by
              rw [E.src2_vcomp, E.src2_vcomp]; exact hE2F
            exact (E.interchange a1 a2 F.α (E.id2 (E.tgt2 F.α)) hEa hv h1v hE2F hμh hm1).symm.trans
              (hcomp_congr rfl (E.vcomp_id2 F.α hv) h1v _)
          · have hv1 : E.tgt2 a2 = E.src2 (E.id2 (E.tgt2 (E.vcomp a1 a2 hEa))) := by
              rw [E.src2_id, E.tgt2_vcomp]
            have hv2 : E.tgt2 (E.id2 (E.tgt2 F.α)) = E.src2 (E.vcomp F.β b2 hF2) := by
              rw [E.tgt2_id, E.src2_vcomp]; exact F.vcomp_ok
            have h1L : E.tgt1 (E.src2 (E.vcomp a2 (E.id2 (E.tgt2 (E.vcomp a1 a2 hEa))) hv1)) =
                E.src1 (E.src2 (E.vcomp (E.id2 (E.tgt2 F.α)) (E.vcomp F.β b2 hF2) hv2)) := by
              rw [E.src2_vcomp, E.src2_vcomp]; exact hμh
            have h1M : E.tgt1 (E.src2 a2) = E.src1 (E.src2 (E.vcomp F.β b2 hF2)) := by
              rw [E.src2_vcomp, ← F.vcomp_ok, ← E.src2_id (E.tgt2 F.α)]; exact hμh
            have hLeft := (E.interchange a2 (E.id2 (E.tgt2 (E.vcomp a1 a2 hEa))) (E.id2 (E.tgt2 F.α)) (E.vcomp F.β b2 hF2) hv1 hv2 h1L hμh hm2_h hm2).symm.trans
              (hcomp_congr (vcomp_id_right E a2 _ (E.tgt2_vcomp a1 a2 hEa) hv1)
                (vcomp_id_left E (E.vcomp F.β b2 hF2) _ (by rw [E.src2_vcomp]; exact F.vcomp_ok) hv2) h1L h1M)
            have hv3 : E.tgt2 (E.id2 (E.tgt2 a1)) = E.src2 a2 := by rw [E.tgt2_id]; exact hEa
            have h1R : E.tgt1 (E.src2 (E.vcomp (E.id2 (E.tgt2 a1)) a2 hv3)) = E.src1 (E.src2 (E.vcomp F.β b2 hF2)) := by
              rw [E.src2_vcomp, E.src2_id, hEa]; exact h1M
            have h2R : E.tgt1 (E.src2 (E.id2 (E.tgt2 a1))) = E.src1 (E.src2 F.β) := by
              rw [E.src2_id, hEa]; rw [E.src2_vcomp] at h1M; exact h1M
            have h4R : E.tgt2 (E.hcomp (E.id2 (E.tgt2 a1)) F.β h2R) = E.src2 (E.hcomp a2 b2 hE3) := by
              have h2R' : E.tgt1 (E.tgt2 (E.id2 (E.tgt2 a1))) = E.src1 (E.tgt2 F.β) := by
                rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact h2R
              rw [E.tgt2_hcomp _ F.β h2R h2R', E.src2_hcomp]
              exact comp1_congr hv3 hF2 h2R' hE3
            have hRight := (E.interchange (E.id2 (E.tgt2 a1)) a2 F.β b2 hv3 hF2 h1R h2R hE3 h4R).symm.trans
              (hcomp_congr (vcomp_id_left E a2 _ hEa hv3) rfl h1R h1M)
            exact hLeft.trans hRight.symm
        | _ => cases hVb
      | id_id1 => cases hV2
      | _ => cases b2v <;> first | exact sigma_tag2_ext hIP rfl | cases hVb
    | _ => cases hVa
  | id_f0 =>
    cases b1v with
    | id_id1 =>
      cases b2v with
      | id_id1 =>
        cases a2v with
        | c02 =>
          refine Quotient.inductionOn ta2 (fun F => ?_)
          have h1F : E.tgt2 a1 = E.src2 F.α := by
            have hs := congrArg E.src2 F.eq_γ; rw [E.src2_vcomp] at hs; exact hEa.trans hs.symm
          have hTgtB : E.tgt2 (E.vcomp b1 b2 hEb) = E.tgt2 b2 := E.tgt2_vcomp b1 b2 hEb
          apply tag2_mk_eq_same hEint _ _ _ _
          · exact E.interchange a1 F.α b1 b2 h1F hEb _ hE2 _ _
          · exact hcomp_congr rfl (congrArg E.id2 hTgtB) _ _
        | id_f0 => exact sigma_tag2_ext hIP rfl
        | c01 => exact sigma_tag2_ext hIP rfl
        | _ => cases hVa
      | _ => cases hVb
    | _ => cases hV2
  | c01 =>
    cases b1v with
    | id_id1 =>
      cases b2v with
      | id_id1 =>
        cases a2v with
        | c12 =>
          have hμh : E.tgt1 (E.src2 (E.id2 (E.tgt2 a1))) = E.src1 (E.src2 b2) := by
            rw [E.src2_id, ← E.tgt1_src2_eq_tgt2, hE2, E.src1_src2_eq_tgt2, hEb]
          let μ := E.hcomp (E.id2 (E.tgt2 a1)) b2 hμh
          have hPμ : P.map2 μ = B.id2 (B.tgt2 θ1) := by
            dsimp only [V2Fun] at ha1 hb2
            have h1id : P.map2 (E.id2 (E.tgt2 a1)) = B.id2 (B.tgt2 θ1) := by
              rw [P.map2_id, ← P.map2_tgt, ha1]
            have hB : B.tgt1 (B.src2 (P.map2 (E.id2 (E.tgt2 a1)))) = B.src1 (B.src2 (P.map2 b2)) := by
              rw [h1id, hb2, B.src2_id, B.src2_id, B.src1_id, B.tgt1_src2_eq_tgt2]
            rw [P.map2_hcomp _ b2 hμh hB]
            exact (hcomp_congr h1id hb2 hB (by rw [B.src2_id, B.src2_id, B.src1_id, B.tgt1_src2_eq_tgt2])).trans
              (hcomp_id_right B (B.id2 (B.tgt2 θ1)) (B.tgt1 (B.src2 θ1)) (by rw [B.src2_id, B.tgt1_src2_eq_tgt2]) _)
          have hm1 : E.tgt2 (E.hcomp a1 b1 hE2) = E.src2 μ := by
            have hE2' : E.tgt1 (E.tgt2 a1) = E.src1 (E.tgt2 b1) := by
              rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hE2
            rw [E.tgt2_hcomp a1 b1 hE2 hE2', E.src2_hcomp]
            exact comp1_congr (E.src2_id _).symm hEb hE2' hμh
          have hm2_h : E.tgt1 (E.src2 a2) = E.src1 (E.src2 (E.id2 (E.tgt2 (E.vcomp b1 b2 hEb)))) := by
            rw [E.src2_id, E.tgt2_vcomp, ← E.src1_src2_eq_tgt2]; exact hE3
          have hm2 : E.tgt2 μ = E.src2 (E.hcomp a2 (E.id2 (E.tgt2 (E.vcomp b1 b2 hEb))) hm2_h) := by
            have hμh' : E.tgt1 (E.tgt2 (E.id2 (E.tgt2 a1))) = E.src1 (E.tgt2 b2) := by
              rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hμh
            rw [E.tgt2_hcomp _ b2 hμh hμh', E.src2_hcomp]
            exact comp1_congr ((E.tgt2_id _).trans hEa) ((E.tgt2_vcomp b1 b2 hEb).symm.trans (E.src2_id _).symm) hμh' hm2_h
          apply tag2_mk_eq_step_symm hEint _ _ _ _ μ hm1 hm2 hPμ
          · have hv : E.tgt2 a1 = E.src2 (E.id2 (E.tgt2 a1)) := (E.src2_id _).symm
            have h1v : E.tgt1 (E.src2 (E.vcomp a1 (E.id2 (E.tgt2 a1)) hv)) = E.src1 (E.src2 (E.vcomp b1 b2 hEb)) := by
              rw [E.src2_vcomp, E.src2_vcomp]; exact hE2
            exact (E.interchange a1 (E.id2 (E.tgt2 a1)) b1 b2 hv hEb h1v hE2 hμh hm1).symm.trans
              (hcomp_congr (E.vcomp_id2 a1 hv) rfl h1v _)
          · have hv1 : E.tgt2 (E.id2 (E.tgt2 a1)) = E.src2 a2 := by rw [E.tgt2_id]; exact hEa
            have hv2 : E.tgt2 b2 = E.src2 (E.id2 (E.tgt2 (E.vcomp b1 b2 hEb))) := by
              rw [E.src2_id, E.tgt2_vcomp]
            have h1v2 : E.tgt1 (E.src2 (E.vcomp (E.id2 (E.tgt2 a1)) a2 hv1)) =
                E.src1 (E.src2 (E.vcomp b2 (E.id2 (E.tgt2 (E.vcomp b1 b2 hEb))) hv2)) := by
              rw [E.src2_vcomp, E.src2_vcomp]; exact hμh
            exact (E.interchange (E.id2 (E.tgt2 a1)) a2 b2 (E.id2 (E.tgt2 (E.vcomp b1 b2 hEb))) hv1 hv2 h1v2 hμh hm2_h hm2).symm.trans
              (hcomp_congr (vcomp_id_left E a2 _ hEa hv1) (vcomp_id_right E b2 _ (E.tgt2_vcomp b1 b2 hEb) hv2) h1v2 hE3)
        | id_f1 => exact sigma_tag2_ext hIP rfl
        | _ => cases hVa
      | _ => cases hVb
    | _ => cases hV2
  | c02 =>
    cases b1v with
    | id_id1 =>
      cases b2v with
      | id_id1 =>
        cases a2v with
        | id_f2 =>
          refine Quotient.inductionOn ta1 (fun F => ?_)
          have hF2 : E.tgt2 F.β = E.src2 a2 := by
            have ht := congrArg E.tgt2 F.eq_γ; rw [E.tgt2_vcomp] at ht; exact ht.trans hEa
          have hμh : E.tgt1 (E.src2 (E.id2 (E.tgt2 F.α))) = E.src1 (E.src2 b2) := by
            rw [E.src2_id, ← E.tgt1_src2_eq_tgt2]
            have hs := congrArg E.src2 F.eq_γ; rw [E.src2_vcomp] at hs
            rw [← hEb, ← E.src1_src2_eq_tgt2, ← hE2, ← hs]
          let μ := E.hcomp (E.id2 (E.tgt2 F.α)) b2 hμh
          have hPμ : P.map2 μ = B.id2 (B.tgt2 θ1) := by
            have h1id : P.map2 (E.id2 (E.tgt2 F.α)) = B.id2 (B.tgt2 θ1) := by
              rw [P.map2_id, ← P.map2_tgt, F.map_α]
            dsimp only [V2Fun] at hb2
            have hB : B.tgt1 (B.src2 (P.map2 (E.id2 (E.tgt2 F.α)))) = B.src1 (B.src2 (P.map2 b2)) := by
              rw [h1id, hb2, B.src2_id, B.src2_id, B.src1_id, B.tgt1_src2_eq_tgt2]
            rw [P.map2_hcomp _ b2 hμh hB]
            exact (hcomp_congr h1id hb2 hB (by rw [B.src2_id, B.src2_id, B.src1_id, B.tgt1_src2_eq_tgt2])).trans
              (hcomp_id_right B (B.id2 (B.tgt2 θ1)) (B.tgt1 (B.src2 θ1)) (by rw [B.src2_id, B.tgt1_src2_eq_tgt2]) _)
          have hE2F : E.tgt1 (E.src2 F.α) = E.src1 (E.src2 b1) := by
            have hs := congrArg E.src2 F.eq_γ; rw [E.src2_vcomp] at hs; exact (congrArg E.tgt1 hs).trans hE2
          have hm1 : E.tgt2 (E.hcomp F.α b1 hE2F) = E.src2 μ := by
            have h1' : E.tgt1 (E.tgt2 F.α) = E.src1 (E.tgt2 b1) := by
              rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hE2F
            rw [E.tgt2_hcomp F.α b1 hE2F h1', E.src2_hcomp]
            exact comp1_congr (E.src2_id _).symm hEb h1' hμh
          have hm2_h : E.tgt1 (E.src2 (E.vcomp F.β a2 hF2)) = E.src1 (E.src2 (E.id2 (E.tgt2 (E.vcomp b1 b2 hEb)))) := by
            rw [E.src2_id, E.tgt2_vcomp, ← E.src1_src2_eq_tgt2, E.src2_vcomp, ← F.vcomp_ok, ← E.src2_id (E.tgt2 F.α)]; exact hμh
          have hm2 : E.tgt2 μ = E.src2 (E.hcomp (E.vcomp F.β a2 hF2) (E.id2 (E.tgt2 (E.vcomp b1 b2 hEb))) hm2_h) := by
            have hμh' : E.tgt1 (E.tgt2 (E.id2 (E.tgt2 F.α))) = E.src1 (E.tgt2 b2) := by
              rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hμh
            rw [E.tgt2_hcomp _ b2 hμh hμh', E.src2_hcomp]
            exact comp1_congr ((E.tgt2_id _).trans (F.vcomp_ok.trans (E.src2_vcomp F.β a2 hF2).symm))
              ((E.tgt2_vcomp b1 b2 hEb).symm.trans (E.src2_id _).symm) hμh' hm2_h
          apply tag2_mk_eq_step_symm hEint _ _ _ _ μ hm1 hm2 hPμ
          · have hv : E.tgt2 F.α = E.src2 (E.id2 (E.tgt2 F.α)) := (E.src2_id _).symm
            have h1v : E.tgt1 (E.src2 (E.vcomp F.α (E.id2 (E.tgt2 F.α)) hv)) = E.src1 (E.src2 (E.vcomp b1 b2 hEb)) := by
              rw [E.src2_vcomp, E.src2_vcomp]; exact hE2F
            exact (E.interchange F.α (E.id2 (E.tgt2 F.α)) b1 b2 hv hEb h1v hE2F hμh hm1).symm.trans
              (hcomp_congr (E.vcomp_id2 F.α hv) rfl h1v _)
          · have hv1 : E.tgt2 (E.id2 (E.tgt2 F.α)) = E.src2 (E.vcomp F.β a2 hF2) := by
              rw [E.tgt2_id, E.src2_vcomp]; exact F.vcomp_ok
            have hv2 : E.tgt2 b2 = E.src2 (E.id2 (E.tgt2 (E.vcomp b1 b2 hEb))) := by
              rw [E.src2_id, E.tgt2_vcomp]
            have h1L : E.tgt1 (E.src2 (E.vcomp (E.id2 (E.tgt2 F.α)) (E.vcomp F.β a2 hF2) hv1)) =
                E.src1 (E.src2 (E.vcomp b2 (E.id2 (E.tgt2 (E.vcomp b1 b2 hEb))) hv2)) := by
              rw [E.src2_vcomp, E.src2_vcomp]; exact hμh
            have h1M : E.tgt1 (E.src2 (E.vcomp F.β a2 hF2)) = E.src1 (E.src2 b2) := by
              rw [E.src2_vcomp, ← F.vcomp_ok, ← E.src2_id (E.tgt2 F.α)]; exact hμh
            have hLeft := (E.interchange (E.id2 (E.tgt2 F.α)) (E.vcomp F.β a2 hF2) b2 (E.id2 (E.tgt2 (E.vcomp b1 b2 hEb))) hv1 hv2 h1L hμh hm2_h hm2).symm.trans
              (hcomp_congr (vcomp_id_left E (E.vcomp F.β a2 hF2) _ (by rw [E.src2_vcomp]; exact F.vcomp_ok) hv1)
                (vcomp_id_right E b2 _ (E.tgt2_vcomp b1 b2 hEb) hv2) h1L h1M)
            have hv3 : E.tgt2 (E.id2 (E.tgt2 b1)) = E.src2 b2 := by rw [E.tgt2_id]; exact hEb
            have h1R : E.tgt1 (E.src2 (E.vcomp F.β a2 hF2)) = E.src1 (E.src2 (E.vcomp (E.id2 (E.tgt2 b1)) b2 hv3)) := by
              rw [E.src2_vcomp, E.src2_vcomp, E.src2_id, hEb]; rw [E.src2_vcomp] at h1M; exact h1M
            have h2R : E.tgt1 (E.src2 F.β) = E.src1 (E.src2 (E.id2 (E.tgt2 b1))) := by
              rw [E.src2_id, hEb]; rw [E.src2_vcomp] at h1M; exact h1M
            have h4R : E.tgt2 (E.hcomp F.β (E.id2 (E.tgt2 b1)) h2R) = E.src2 (E.hcomp a2 b2 hE3) := by
              have h2R' : E.tgt1 (E.tgt2 F.β) = E.src1 (E.tgt2 (E.id2 (E.tgt2 b1))) := by
                rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact h2R
              rw [E.tgt2_hcomp F.β _ h2R h2R', E.src2_hcomp]
              exact comp1_congr hF2 hv3 h2R' hE3
            have hRight := (E.interchange F.β a2 (E.id2 (E.tgt2 b1)) b2 hF2 hv3 h1R h2R hE3 h4R).symm.trans
              (hcomp_congr rfl (vcomp_id_left E b2 _ hEb hv3) h1R h1M)
            exact hLeft.trans hRight.symm
        | _ => cases hVa
      | _ => cases hVb
    | _ => cases hV2
  | id_id1 =>
    cases b1v with
    | id_id1 =>
      cases b2v with
      | id_id1 =>
        cases a2v with
        | id_id1 => exact sigma_tag2_ext hIP rfl
        | _ => cases hVa
      | _ => cases hVb
    | _ => cases hV2
  | _ =>
    cases b1v with
    | id_id1 =>
      cases b2v with
      | id_id1 => cases a2v <;> first | exact sigma_tag2_ext hIP rfl | cases hVa
      | _ => cases hVb
    | _ => cases hV2

private def mkQ2cDom {E B : Strict2Cat.{u}} (P : Strict2Functor E B)
    (θ1 θ2 : B.Cell2) (h12 : B.tgt2 θ1 = B.src2 θ2) : Strict2Cat.{u} :=
  let PB := Pullback2Cat P (V2Fun θ1 θ2 h12)
  let Cell2T := Σ α : PB.Cell2, Tag2 P θ1 θ2 α.1.1 α.1.2
  {
      Obj := PB.Obj
      Cell1 := PB.Cell1
      Cell2 := Cell2T
      src1 := PB.src1
      tgt1 := PB.tgt1
      id1 := PB.id1
      comp1 := PB.comp1
      src1_id := PB.src1_id
      tgt1_id := PB.tgt1_id
      src1_comp := PB.src1_comp
      tgt1_comp := PB.tgt1_comp
      id1_comp := PB.id1_comp
      comp1_id := PB.comp1_id
      comp1_assoc := PB.comp1_assoc
      src2 := fun α => PB.src2 α.1
      tgt2 := fun α => PB.tgt2 α.1
      src1_src2_eq_tgt2 := fun α => PB.src1_src2_eq_tgt2 α.1
      tgt1_src2_eq_tgt2 := fun α => PB.tgt1_src2_eq_tgt2 α.1
      id2 := fun p => ⟨PB.id2 p, idTag2 P θ1 θ2 p⟩
      vcomp := fun α β h => ⟨PB.vcomp α.1 β.1 h, vcompTag2 P θ1 θ2 α.1 β.1 h α.2 β.2⟩
      hcomp := fun α β h => ⟨PB.hcomp α.1 β.1 h, hcompTag2 P θ1 θ2 α.1 β.1 h α.2 β.2⟩
      src2_id := fun p => PB.src2_id p
      tgt2_id := fun p => PB.tgt2_id p
      src2_vcomp := fun α β h => PB.src2_vcomp α.1 β.1 h
      tgt2_vcomp := fun α β h => PB.tgt2_vcomp α.1 β.1 h
      id2_vcomp := fun α h => by
        rcases α with ⟨⟨⟨α1, α2⟩, hα⟩, tα⟩
        cases α2
        · exact sigma_tag2_ext (PB.id2_vcomp _ h) rfl
        · exact sigma_tag2_ext (PB.id2_vcomp _ h) rfl
        · exact sigma_tag2_ext (PB.id2_vcomp _ h) rfl
        · exact sigma_tag2_ext (PB.id2_vcomp _ h) rfl
        · exact sigma_tag2_ext (PB.id2_vcomp _ h) rfl
        · exact sigma_tag2_ext (PB.id2_vcomp _ h) rfl
        · exact sigma_tag2_ext (PB.id2_vcomp _ h) rfl
        · refine Quotient.inductionOn tα (fun F => ?_)
          exact tag2_mk_eq_same (E.id2_vcomp α1 (congrArg (fun p => p.1.1) h)) _ _ _ _
            (by
              change E.vcomp (E.id2 (E.src2 α1)) F.α _ = F.α
              have hs : E.src2 α1 = E.src2 F.α := by
                have h1 := congrArg E.src2 F.eq_γ; rw [E.src2_vcomp] at h1; exact h1.symm
              exact vcomp_id_left E F.α (E.src2 α1) hs _) rfl
      vcomp_id2 := fun α h => by
        rcases α with ⟨⟨⟨α1, α2⟩, hα⟩, tα⟩
        cases α2
        · exact sigma_tag2_ext (PB.vcomp_id2 _ h) rfl
        · exact sigma_tag2_ext (PB.vcomp_id2 _ h) rfl
        · exact sigma_tag2_ext (PB.vcomp_id2 _ h) rfl
        · exact sigma_tag2_ext (PB.vcomp_id2 _ h) rfl
        · exact sigma_tag2_ext (PB.vcomp_id2 _ h) rfl
        · exact sigma_tag2_ext (PB.vcomp_id2 _ h) rfl
        · exact sigma_tag2_ext (PB.vcomp_id2 _ h) rfl
        · refine Quotient.inductionOn tα (fun F => ?_)
          exact tag2_mk_eq_same (E.vcomp_id2 α1 (congrArg (fun p => p.1.1) h)) _ _ _ _ rfl
            (by
              change E.vcomp F.β (E.id2 (E.tgt2 α1)) _ = F.β
              have ht : E.tgt2 α1 = E.tgt2 F.β := by
                have h1 := congrArg E.tgt2 F.eq_γ; rw [E.tgt2_vcomp] at h1; exact h1.symm
              exact vcomp_id_right E F.β (E.tgt2 α1) ht _)
      vcomp_assoc := fun α β γ h1 h2 h3 h4 => by
        have hAP := PB.vcomp_assoc α.1 β.1 γ.1 h1 h2 h3 h4
        rcases α with ⟨⟨⟨α1, α2⟩, hα⟩, tα⟩
        rcases β with ⟨⟨⟨β1, β2⟩, hβ⟩, tβ⟩
        rcases γ with ⟨⟨⟨γ1, γ2⟩, hγ'⟩, tγ⟩
        have hV1 : V2_tgt2 α2 = V2_src2 β2 := congrArg (fun p => p.1.2) h1
        have hV3 : V2_tgt2 β2 = V2_src2 γ2 := congrArg (fun p => p.1.2) h3
        have hE1 : E.tgt2 α1 = E.src2 β1 := congrArg (fun p => p.1.1) h1
        have hE2 : E.tgt2 (E.vcomp α1 β1 hE1) = E.src2 γ1 := congrArg (fun p => p.1.1) h2
        have hE3 : E.tgt2 β1 = E.src2 γ1 := congrArg (fun p => p.1.1) h3
        have hE4 : E.tgt2 α1 = E.src2 (E.vcomp β1 γ1 hE3) := congrArg (fun p => p.1.1) h4
        have hEassoc := E.vcomp_assoc α1 β1 γ1 hE1 hE2 hE3 hE4
        cases α2 <;> cases β2 <;> first | (cases hV1; done) | (cases γ2 <;> first | (cases hV3; done) | skip)
        · exact sigma_tag2_ext hAP rfl
        · exact sigma_tag2_ext hAP rfl
        · exact sigma_tag2_ext hAP rfl
        · exact sigma_tag2_ext hAP rfl
        · refine Quotient.inductionOn tγ (fun F => ?_)
          exact tag2_mk_eq_same hEassoc _ _ _ _ (E.vcomp_assoc α1 β1 F.α hE1 _ _ _) rfl
        · exact sigma_tag2_ext hAP rfl
        · exact tag2_mk_eq_same hEassoc _ _ _ _ rfl rfl
        · refine Quotient.inductionOn tβ (fun F => ?_)
          exact tag2_mk_eq_same hEassoc _ _ _ _ rfl rfl
        · exact sigma_tag2_ext hAP rfl
        · exact sigma_tag2_ext hAP rfl
        · exact sigma_tag2_ext hAP rfl
        · exact sigma_tag2_ext hAP rfl
        · exact sigma_tag2_ext hAP rfl
        · exact tag2_mk_eq_step_symm hEassoc _ _ _ _ β1 hE1 hE3 hβ rfl rfl
        · exact tag2_mk_eq_same hEassoc _ _ _ _ rfl rfl
        · exact sigma_tag2_ext hAP rfl
        · refine Quotient.inductionOn tα (fun F => ?_)
          exact tag2_mk_eq_same hEassoc _ _ _ _ rfl (E.vcomp_assoc F.β β1 γ1 _ _ hE3 _)
      src2_hcomp := fun α β h => PB.src2_hcomp α.1 β.1 h
      tgt2_hcomp := fun α β h h' => PB.tgt2_hcomp α.1 β.1 h h'
      hcomp_id2 := fun p q h h' => by
        rcases p with ⟨⟨_, p2⟩, _⟩; rcases q with ⟨⟨_, q2⟩, _⟩
        have hV : V2_tgt1 p2 = V2_src1 q2 := congrArg (fun x => x.1.2) h'
        cases p2 <;> cases q2 <;> first | exact sigma_tag2_ext (PB.hcomp_id2 _ _ h h') rfl | cases hV
      id2_id1_hcomp := fun α h => by
        have hH := PB.id2_id1_hcomp α.1 h
        rcases α with ⟨⟨⟨α1, α2⟩, hα⟩, tα⟩
        cases α2
        · exact sigma_tag2_ext hH rfl
        · exact sigma_tag2_ext hH rfl
        · exact sigma_tag2_ext hH rfl
        · exact sigma_tag2_ext hH rfl
        · exact sigma_tag2_ext hH rfl
        · exact sigma_tag2_ext hH rfl
        · exact sigma_tag2_ext hH rfl
        · refine Quotient.inductionOn tα (fun F => ?_)
          have hE := E.id2_id1_hcomp α1 (congrArg (fun x => x.1.1) h)
          have hsα : E.src1 (E.src2 α1) = E.src1 (E.src2 F.α) := by
            have h1 := congrArg E.src2 F.eq_γ; rw [E.src2_vcomp] at h1; exact congrArg E.src1 h1.symm
          have hsβ : E.src1 (E.src2 α1) = E.src1 (E.src2 F.β) := by
            rw [hsα, E.src1_src2_eq_tgt2, F.vcomp_ok]
          apply tag2_mk_eq_same hE _ _ _ _
          · exact hcomp_id_left E F.α (E.src1 (E.src2 α1)) hsα _
          · have hTgt : E.tgt2 (E.id2 (E.id1 (E.src1 (E.src2 α1)))) = E.id1 (E.src1 (E.src2 α1)) := E.tgt2_id _
            have hEq1 : E.tgt1 (E.src2 (E.id2 (E.tgt2 (E.id2 (E.id1 (E.src1 (E.src2 α1))))))) = E.src1 (E.src2 F.β) := by
              rw [E.src2_id, hTgt, E.tgt1_id]; exact hsβ
            have hEq : E.hcomp (E.id2 (E.tgt2 (E.id2 (E.id1 (E.src1 (E.src2 α1)))))) F.β hEq1 =
                E.hcomp (E.id2 (E.id1 (E.src1 (E.src2 α1)))) F.β (by rw [E.src2_id, E.tgt1_id]; exact hsβ) :=
              hcomp_congr (congrArg E.id2 hTgt) rfl hEq1 _
            exact hEq.trans (hcomp_id_left E F.β (E.src1 (E.src2 α1)) hsβ _)
      hcomp_id2_id1 := fun α h => by
        have hH := PB.hcomp_id2_id1 α.1 h
        rcases α with ⟨⟨⟨α1, α2⟩, hα⟩, tα⟩
        cases α2
        · exact sigma_tag2_ext hH rfl
        · exact sigma_tag2_ext hH rfl
        · exact sigma_tag2_ext hH rfl
        · exact sigma_tag2_ext hH rfl
        · exact sigma_tag2_ext hH rfl
        · exact sigma_tag2_ext hH rfl
        · exact sigma_tag2_ext hH rfl
        · refine Quotient.inductionOn tα (fun F => ?_)
          have hE := E.hcomp_id2_id1 α1 (congrArg (fun x => x.1.1) h)
          have htα : E.tgt1 (E.src2 α1) = E.tgt1 (E.src2 F.α) := by
            have h1 := congrArg E.src2 F.eq_γ; rw [E.src2_vcomp] at h1; exact congrArg E.tgt1 h1.symm
          have htβ : E.tgt1 (E.src2 α1) = E.tgt1 (E.src2 F.β) := by
            rw [htα, E.tgt1_src2_eq_tgt2, F.vcomp_ok]
          apply tag2_mk_eq_same hE _ _ _ _
          · exact hcomp_id_right E F.α (E.tgt1 (E.src2 α1)) htα _
          · have hTgt : E.tgt2 (E.id2 (E.id1 (E.tgt1 (E.src2 α1)))) = E.id1 (E.tgt1 (E.src2 α1)) := E.tgt2_id _
            have hEq1 : E.tgt1 (E.src2 F.β) = E.src1 (E.src2 (E.id2 (E.tgt2 (E.id2 (E.id1 (E.tgt1 (E.src2 α1))))))) := by
              rw [E.src2_id, hTgt, E.src1_id]; exact htβ.symm
            have hEq : E.hcomp F.β (E.id2 (E.tgt2 (E.id2 (E.id1 (E.tgt1 (E.src2 α1)))))) hEq1 =
                E.hcomp F.β (E.id2 (E.id1 (E.tgt1 (E.src2 α1)))) (by rw [E.src2_id, E.src1_id]; exact htβ.symm) :=
              hcomp_congr rfl (congrArg E.id2 hTgt) hEq1 _
            exact hEq.trans (hcomp_id_right E F.β (E.tgt1 (E.src2 α1)) htβ _)
      hcomp_assoc := fun α β γ h1 h2 h3 h4 => Q2c_hcomp_assoc P θ1 θ2 h12 α β γ h1 h2 h3 h4
      interchange := fun α1 α2 β1 β2 hα hβ h1 h2 h3 h4 => Q2c_interchange P θ1 θ2 h12 α1 α2 β1 β2 hα hβ h1 h2 h3 h4 }

/-- Part 2b: Connectedness of vertical 2-cell factorizations for exponentiable 2-functors. -/
theorem localConduche2_connected {E B : Strict2Cat.{u}} {P : Strict2Functor E B}
    (hExp : IsExponentiable2 P)
    (γ : E.Cell2) (θ1 θ2 : B.Cell2) (h12 : B.tgt2 θ1 = B.src2 θ2)
    (hγ : P.map2 γ = B.vcomp θ1 θ2 h12)
    (F1 F2 : Fact2Vert P γ θ1 θ2) :
    Relation.EqvGen (Fact2VertStep P) F1 F2 := by
  let PB := Pullback2Cat P (V2Fun θ1 θ2 h12)
  let Q2cDom := mkQ2cDom P θ1 θ2 h12
  let Q2c : Slice2Obj E :=
    { dom := Q2cDom
      proj :=
        { mapObj := fun x => x.1.1
          map1 := fun p => p.1.1
          map2 := fun α => α.1.1.1
          map1_src := fun _ => rfl
          map1_tgt := fun _ => rfl
          map1_id := fun _ => rfl
          map1_comp := fun _ _ _ _ => rfl
          map2_src := fun _ => rfl
          map2_tgt := fun _ => rfl
          map2_id := fun _ => rfl
          map2_vcomp := fun _ _ _ _ => rfl
          map2_hcomp := fun _ _ _ _ => rfl } }
  let i1 := G2TopToV2 θ1 θ2 h12
  let i2 := G2BotToV2 θ1 θ2 h12
  let j1 := G1ToG2Tgt θ1
  let j2 := G1ToG2Src θ1 θ2 h12
  let tagTop (α : (Pullback2Cat P (G2Fun θ1)).Cell2) :
      Tag2 P θ1 θ2 ((pullback2Map P i1).functor.map2 α).1.1
        ((pullback2Map P i1).functor.map2 α).1.2 := by
    rcases α with ⟨⟨_, α2⟩, _⟩; cases α2 <;> exact PUnit.unit
  let tagBot (α : (Pullback2Cat P (G2Fun θ2)).Cell2) :
      Tag2 P θ1 θ2 ((pullback2Map P i2).functor.map2 α).1.1
        ((pullback2Map P i2).functor.map2 α).1.2 := by
    rcases α with ⟨⟨_, α2⟩, _⟩; cases α2 <;> exact PUnit.unit
  let liftTop : Slice2Hom (pullback2Obj P (G2Slice θ1)) Q2c :=
    { functor :=
        { mapObj := (pullback2Map P i1).functor.mapObj
          map1 := (pullback2Map P i1).functor.map1
          map2 := fun α => ⟨(pullback2Map P i1).functor.map2 α, tagTop α⟩
          map1_src := (pullback2Map P i1).functor.map1_src
          map1_tgt := (pullback2Map P i1).functor.map1_tgt
          map1_id := (pullback2Map P i1).functor.map1_id
          map1_comp := (pullback2Map P i1).functor.map1_comp
          map2_src := (pullback2Map P i1).functor.map2_src
          map2_tgt := (pullback2Map P i1).functor.map2_tgt
          map2_id := fun p => sigma_tag2_ext ((pullback2Map P i1).functor.map2_id p) (by
            rcases p with ⟨⟨_, p2⟩, _⟩; cases p2 <;> rfl)
          map2_vcomp := fun α β h h' => sigma_tag2_ext ((pullback2Map P i1).functor.map2_vcomp α β h h') (by
            rcases α with ⟨⟨_, α2⟩, _⟩; rcases β with ⟨⟨_, β2⟩, _⟩
            have hV : G2_tgt2 α2 = G2_src2 β2 := congrArg (fun p => p.1.2) h
            cases α2 <;> cases β2 <;> first | rfl | cases hV)
          map2_hcomp := fun α β h h' => sigma_tag2_ext ((pullback2Map P i1).functor.map2_hcomp α β h h') (by
            rcases α with ⟨⟨_, α2⟩, _⟩; rcases β with ⟨⟨_, β2⟩, _⟩
            have hV : G2_tgt1 (G2_src2 α2) = G2_src1 (G2_src2 β2) := congrArg (fun x => x.1.2) h
            cases α2 <;> cases β2 <;> first | rfl | cases hV) }
      comm := rfl }
  let liftBot : Slice2Hom (pullback2Obj P (G2Slice θ2)) Q2c :=
    { functor :=
        { mapObj := (pullback2Map P i2).functor.mapObj
          map1 := (pullback2Map P i2).functor.map1
          map2 := fun α => ⟨(pullback2Map P i2).functor.map2 α, tagBot α⟩
          map1_src := (pullback2Map P i2).functor.map1_src
          map1_tgt := (pullback2Map P i2).functor.map1_tgt
          map1_id := (pullback2Map P i2).functor.map1_id
          map1_comp := (pullback2Map P i2).functor.map1_comp
          map2_src := (pullback2Map P i2).functor.map2_src
          map2_tgt := (pullback2Map P i2).functor.map2_tgt
          map2_id := fun p => sigma_tag2_ext ((pullback2Map P i2).functor.map2_id p) (by
            rcases p with ⟨⟨_, p2⟩, _⟩; cases p2 <;> rfl)
          map2_vcomp := fun α β h h' => sigma_tag2_ext ((pullback2Map P i2).functor.map2_vcomp α β h h') (by
            rcases α with ⟨⟨_, α2⟩, _⟩; rcases β with ⟨⟨_, β2⟩, _⟩
            have hV : G2_tgt2 α2 = G2_src2 β2 := congrArg (fun p => p.1.2) h
            cases α2 <;> cases β2 <;> first | rfl | cases hV)
          map2_hcomp := fun α β h h' => sigma_tag2_ext ((pullback2Map P i2).functor.map2_hcomp α β h h') (by
            rcases α with ⟨⟨_, α2⟩, _⟩; rcases β with ⟨⟨_, β2⟩, _⟩
            have hV : G2_tgt1 (G2_src2 α2) = G2_src1 (G2_src2 β2) := congrArg (fun x => x.1.2) h
            cases α2 <;> cases β2 <;> first | rfl | cases hV) }
      comm := rfl }
  have hCompat : compSlice2Hom (pullback2Map P j1) liftTop =
      compSlice2Hom (pullback2Map P j2) liftBot := by
    apply Slice2Hom.ext; apply Strict2Functor.ext
    · rintro ⟨⟨_, x2⟩, _⟩; cases x2 <;> rfl
    · rintro ⟨⟨_, p2⟩, _⟩; cases p2 <;> rfl
    · rintro ⟨⟨_, α2⟩, _⟩; cases α2 <;> exact sigma_tag2_ext (Subtype.ext rfl) rfl
  rcases pushout_exists_of_exponentiable hExp j1 j2 i1 i2
      (fun R H1 H2 h => let ⟨H, hH, _⟩ := (V2_pushout θ1 θ2 h12).2 R H1 H2 h; ⟨H, hH⟩)
      Q2c liftTop liftBot hCompat with ⟨G, hG1, hG2⟩
  let γPB : PB.Cell2 := ⟨(γ, V2Cell2.c02), hγ⟩
  have hEval : ∀ F : Fact2Vert P γ θ1 θ2,
      G.functor.map2 γPB = ⟨γPB, Quotient.mk (eqvSetoid (Fact2VertStep P)) F⟩ := by
    intro F
    let αPB : PB.Cell2 := ⟨(F.α, V2Cell2.c01), F.map_α⟩
    let βPB : PB.Cell2 := ⟨(F.β, V2Cell2.c12), F.map_β⟩
    have hαβ : PB.tgt2 αPB = PB.src2 βPB := Subtype.ext (Prod.ext F.vcomp_ok rfl)
    have hCompγ : PB.vcomp αPB βPB hαβ = γPB := Subtype.ext (Prod.ext F.eq_γ rfl)
    let αG2 : (Pullback2Cat P (G2Fun θ1)).Cell2 := ⟨(F.α, G2Cell2.c01), F.map_α⟩
    let βG2 : (Pullback2Cat P (G2Fun θ2)).Cell2 := ⟨(F.β, G2Cell2.c01), F.map_β⟩
    have hGα : G.functor.map2 αPB = ⟨αPB, PUnit.unit⟩ :=
      congrArg (fun H : Slice2Hom (pullback2Obj P (G2Slice θ1)) Q2c => H.functor.map2 αG2) hG1
    have hGβ : G.functor.map2 βPB = ⟨βPB, PUnit.unit⟩ :=
      congrArg (fun H : Slice2Hom (pullback2Obj P (G2Slice θ2)) Q2c => H.functor.map2 βG2) hG2
    have hGαβ : Q2cDom.tgt2 (G.functor.map2 αPB) = Q2cDom.src2 (G.functor.map2 βPB) := by
      rw [hGα, hGβ]; exact hαβ
    have hStep1 : G.functor.map2 γPB = G.functor.map2 (PB.vcomp αPB βPB hαβ) :=
      congrArg G.functor.map2 hCompγ.symm
    have hStep2 : G.functor.map2 (PB.vcomp αPB βPB hαβ) =
        Q2cDom.vcomp (G.functor.map2 αPB) (G.functor.map2 βPB) hGαβ :=
      G.functor.map2_vcomp αPB βPB hαβ hGαβ
    have hStep3 : Q2cDom.vcomp (G.functor.map2 αPB) (G.functor.map2 βPB) hGαβ =
        Q2cDom.vcomp ⟨αPB, PUnit.unit⟩ ⟨βPB, PUnit.unit⟩ hαβ := by
      clear hStep2; revert hGαβ; rw [hGα, hGβ]; intro hGαβ; rfl
    have hGoal : (⟨PB.vcomp αPB βPB hαβ,
        Quotient.mk (eqvSetoid (Fact2VertStep P)) ⟨F.α, F.β, F.vcomp_ok, rfl, F.map_α, F.map_β⟩⟩ : Q2cDom.Cell2) =
        ⟨γPB, Quotient.mk (eqvSetoid (Fact2VertStep P)) F⟩ :=
      tag2_mk_eq_same F.eq_γ _ _ _ _ rfl rfl
    exact hStep1.trans (hStep2.trans (hStep3.trans hGoal))
  have hEq := (hEval F1).symm.trans (hEval F2)
  have hQ : Quotient.mk (eqvSetoid (Fact2VertStep P)) F1 = Quotient.mk (eqvSetoid (Fact2VertStep P)) F2 :=
    eq_of_heq (Sigma.mk.inj hEq).2
  exact Quotient.exact hQ

/-- Part 2: Every exponentiable strict 2-functor satisfies the local (vertical 2-cell) Conduché condition. -/
theorem exponentiable_implies_localConduche2 (E B : Strict2Cat.{u}) (P : Strict2Functor E B)
    (hExp : IsExponentiable2 P) : IsLocalConduche2 P := by
  intro γ θ1 θ2 h12 hγ
  exact ⟨localConduche2_exists hExp γ θ1 θ2 h12 hγ, localConduche2_connected hExp γ θ1 θ2 h12 hγ⟩

/-! ### Section 3: Part 3 (Counterexample: Conduché on 1-cells & locally Conduché on 2-cells, yet NOT exponentiable) -/

/-- Objects of the counterexample base `B = G1 ∪_{G0} G2`. -/
inductive CEObj : Type u
  | w0 | w1 | w2

/-- 1-cells of `B` and `E`. -/
inductive CECell1 : Type u
  | id0 | id1 | id2 | u | v0 | v1 | vu0 | vu1

def CE_src1 : CECell1.{u} → CEObj.{u}
  | .id0 => .w0 | .id1 => .w1 | .id2 => .w2
  | .u => .w0 | .v0 => .w1 | .v1 => .w1 | .vu0 => .w0 | .vu1 => .w0

def CE_tgt1 : CECell1.{u} → CEObj.{u}
  | .id0 => .w0 | .id1 => .w1 | .id2 => .w2
  | .u => .w1 | .v0 => .w2 | .v1 => .w2 | .vu0 => .w2 | .vu1 => .w2

def CE_id1 : CEObj.{u} → CECell1.{u}
  | .w0 => .id0 | .w1 => .id1 | .w2 => .id2

def CE_comp1 : (f g : CECell1.{u}) → CE_tgt1 f = CE_src1 g → CECell1.{u}
  | .id0, .id0, _ => .id0
  | .id0, .u, _ => .u
  | .id0, .vu0, _ => .vu0
  | .id0, .vu1, _ => .vu1
  | .id1, .id1, _ => .id1
  | .id1, .v0, _ => .v0
  | .id1, .v1, _ => .v1
  | .id2, .id2, _ => .id2
  | .u, .id1, _ => .u
  | .u, .v0, _ => .vu0
  | .u, .v1, _ => .vu1
  | .v0, .id2, _ => .v0
  | .v1, .id2, _ => .v1
  | .vu0, .id2, _ => .vu0
  | .vu1, .id2, _ => .vu1
  | .id0, .id1, h => nomatch h
  | .id0, .id2, h => nomatch h
  | .id0, .v0, h => nomatch h
  | .id0, .v1, h => nomatch h
  | .id1, .id0, h => nomatch h
  | .id1, .id2, h => nomatch h
  | .id1, .u, h => nomatch h
  | .id1, .vu0, h => nomatch h
  | .id1, .vu1, h => nomatch h
  | .id2, .id0, h => nomatch h
  | .id2, .id1, h => nomatch h
  | .id2, .u, h => nomatch h
  | .id2, .v0, h => nomatch h
  | .id2, .v1, h => nomatch h
  | .id2, .vu0, h => nomatch h
  | .id2, .vu1, h => nomatch h
  | .u, .id0, h => nomatch h
  | .u, .id2, h => nomatch h
  | .u, .u, h => nomatch h
  | .u, .vu0, h => nomatch h
  | .u, .vu1, h => nomatch h
  | .v0, .id0, h => nomatch h
  | .v0, .id1, h => nomatch h
  | .v0, .u, h => nomatch h
  | .v0, .v0, h => nomatch h
  | .v0, .v1, h => nomatch h
  | .v0, .vu0, h => nomatch h
  | .v0, .vu1, h => nomatch h
  | .v1, .id0, h => nomatch h
  | .v1, .id1, h => nomatch h
  | .v1, .u, h => nomatch h
  | .v1, .v0, h => nomatch h
  | .v1, .v1, h => nomatch h
  | .v1, .vu0, h => nomatch h
  | .v1, .vu1, h => nomatch h
  | .vu0, .id0, h => nomatch h
  | .vu0, .id1, h => nomatch h
  | .vu0, .u, h => nomatch h
  | .vu0, .v0, h => nomatch h
  | .vu0, .v1, h => nomatch h
  | .vu0, .vu0, h => nomatch h
  | .vu0, .vu1, h => nomatch h
  | .vu1, .id0, h => nomatch h
  | .vu1, .id1, h => nomatch h
  | .vu1, .u, h => nomatch h
  | .vu1, .v0, h => nomatch h
  | .vu1, .v1, h => nomatch h
  | .vu1, .vu0, h => nomatch h
  | .vu1, .vu1, h => nomatch h

/-- 2-cells of `CEB` (`G1 ∪_{G0} G2`). -/
inductive CEBCell2 : Type u
  | id (f : CECell1.{u})
  | beta
  | beta_u

def CEB_src2 : CEBCell2.{u} → CECell1.{u}
  | .id f => f | .beta => .v0 | .beta_u => .vu0

def CEB_tgt2 : CEBCell2.{u} → CECell1.{u}
  | .id f => f | .beta => .v1 | .beta_u => .vu1

def CEB_vcomp : (α β : CEBCell2.{u}) → CEB_tgt2 α = CEB_src2 β → CEBCell2.{u}
  | .id _, β, _ => β
  | α, .id _, _ => α
  | .beta, .beta, h => nomatch h
  | .beta, .beta_u, h => nomatch h
  | .beta_u, .beta, h => nomatch h
  | .beta_u, .beta_u, h => nomatch h

def CEB_hcomp : (α β : CEBCell2.{u}) → CE_tgt1 (CEB_src2 α) = CE_src1 (CEB_src2 β) → CEBCell2.{u}
  | .id f, .id g, h => .id (CE_comp1 f g h)
  | .id .id1, .beta, _ => .beta
  | .id .u, .beta, _ => .beta_u
  | .id .id0, .beta_u, _ => .beta_u
  | .beta, .id .id2, _ => .beta
  | .beta_u, .id .id2, _ => .beta_u
  | .id .id0, .beta, h => nomatch h
  | .id .id2, .beta, h => nomatch h
  | .id .v0, .beta, h => nomatch h
  | .id .v1, .beta, h => nomatch h
  | .id .vu0, .beta, h => nomatch h
  | .id .vu1, .beta, h => nomatch h
  | .id .id1, .beta_u, h => nomatch h
  | .id .id2, .beta_u, h => nomatch h
  | .id .u, .beta_u, h => nomatch h
  | .id .v0, .beta_u, h => nomatch h
  | .id .v1, .beta_u, h => nomatch h
  | .id .vu0, .beta_u, h => nomatch h
  | .id .vu1, .beta_u, h => nomatch h
  | .beta, .id .id0, h => nomatch h
  | .beta, .id .id1, h => nomatch h
  | .beta, .id .u, h => nomatch h
  | .beta, .id .v0, h => nomatch h
  | .beta, .id .v1, h => nomatch h
  | .beta, .id .vu0, h => nomatch h
  | .beta, .id .vu1, h => nomatch h
  | .beta, .beta, h => nomatch h
  | .beta, .beta_u, h => nomatch h
  | .beta_u, .id .id0, h => nomatch h
  | .beta_u, .id .id1, h => nomatch h
  | .beta_u, .id .u, h => nomatch h
  | .beta_u, .id .v0, h => nomatch h
  | .beta_u, .id .v1, h => nomatch h
  | .beta_u, .id .vu0, h => nomatch h
  | .beta_u, .id .vu1, h => nomatch h
  | .beta_u, .beta, h => nomatch h
  | .beta_u, .beta_u, h => nomatch h

def CEBCat : Strict2Cat.{u} where
  Obj := CEObj.{u}
  Cell1 := CECell1.{u}
  Cell2 := CEBCell2.{u}
  src1 := CE_src1
  tgt1 := CE_tgt1
  id1 := CE_id1
  comp1 := CE_comp1
  src1_id x := by cases x <;> rfl
  tgt1_id x := by cases x <;> rfl
  src1_comp f g h := by cases f <;> cases g <;> first | rfl | cases h
  tgt1_comp f g h := by cases f <;> cases g <;> first | rfl | cases h
  id1_comp f _ := by cases f <;> rfl
  comp1_id f _ := by cases f <;> rfl
  comp1_assoc f g k h1 h2 h3 _ := by
    cases f <;> cases g <;> first | contradiction | (cases k <;> first | rfl | contradiction)
  src2 := CEB_src2
  tgt2 := CEB_tgt2
  src1_src2_eq_tgt2 α := by cases α <;> rfl
  tgt1_src2_eq_tgt2 α := by cases α <;> rfl
  id2 := CEBCell2.id
  vcomp := CEB_vcomp
  hcomp := CEB_hcomp
  src2_id _ := rfl
  tgt2_id _ := rfl
  src2_vcomp α β h := by cases α <;> cases β <;> first | rfl | (cases h; done) | exact h.symm
  tgt2_vcomp α β h := by cases α <;> cases β <;> first | rfl | (cases h; done) | exact h
  id2_vcomp α _ := by cases α <;> rfl
  vcomp_id2 α _ := by cases α <;> rfl
  vcomp_assoc α β γ h1 h2 h3 _ := by
    cases α <;> cases β <;> first | contradiction | (cases γ <;> rfl)
  src2_hcomp α β h := by
    cases α with
    | id f => cases β with
      | id g => rfl
      | beta => cases f <;> first | rfl | cases h
      | beta_u => cases f <;> first | rfl | cases h
    | beta => cases β with
      | id g => cases g <;> first | rfl | cases h
      | beta => cases h
      | beta_u => cases h
    | beta_u => cases β with
      | id g => cases g <;> first | rfl | cases h
      | beta => cases h
      | beta_u => cases h
  tgt2_hcomp α β h _ := by
    cases α with
    | id f => cases β with
      | id g => rfl
      | beta => cases f <;> first | rfl | cases h
      | beta_u => cases f <;> first | rfl | cases h
    | beta => cases β with
      | id g => cases g <;> first | rfl | cases h
      | beta => cases h
      | beta_u => cases h
    | beta_u => cases β with
      | id g => cases g <;> first | rfl | cases h
      | beta => cases h
      | beta_u => cases h
  hcomp_id2 _ _ _ _ := rfl
  id2_id1_hcomp α _ := by
    cases α with
    | id f => cases f <;> rfl
    | beta => rfl
    | beta_u => rfl
  hcomp_id2_id1 α _ := by
    cases α with
    | id f => cases f <;> rfl
    | beta => rfl
    | beta_u => rfl
  hcomp_assoc α β γ h1 h2 h3 _ := by
    cases α with
    | id f =>
      cases β with
      | id g =>
        cases γ with
        | id k =>
          dsimp [CEB_hcomp]
          congr 1
          cases f <;> cases g <;> first | contradiction | (cases k <;> first | rfl | contradiction)
        | beta => cases f <;> cases g <;> dsimp [CE_tgt1, CE_src1, CE_comp1, CEB_src2, CEB_hcomp] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
        | beta_u => cases f <;> cases g <;> dsimp [CE_tgt1, CE_src1, CE_comp1, CEB_src2, CEB_hcomp] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
      | beta =>
        cases γ with
        | id k => cases f <;> cases k <;> dsimp [CE_tgt1, CE_src1, CE_comp1, CEB_src2, CEB_hcomp] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
        | beta => cases h3
        | beta_u => cases h3
      | beta_u =>
        cases γ with
        | id k => cases f <;> cases k <;> dsimp [CE_tgt1, CE_src1, CE_comp1, CEB_src2, CEB_hcomp] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
        | beta => cases h3
        | beta_u => cases h3
    | beta =>
      cases β with
      | id g =>
        cases γ with
        | id k => cases g <;> cases k <;> dsimp [CE_tgt1, CE_src1, CE_comp1, CEB_src2, CEB_hcomp] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
        | beta => cases g <;> contradiction
        | beta_u => cases g <;> contradiction
      | beta => cases h1
      | beta_u => cases h1
    | beta_u =>
      cases β with
      | id g =>
        cases γ with
        | id k => cases g <;> cases k <;> dsimp [CE_tgt1, CE_src1, CE_comp1, CEB_src2, CEB_hcomp] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
        | beta => cases g <;> contradiction
        | beta_u => cases g <;> contradiction
      | beta => cases h1
      | beta_u => cases h1
  interchange α1 α2 β1 β2 hα hβ h1 h2 h3 _ := by
    cases α1 with
    | id f1 =>
      cases α2 with
      | id f2 =>
        dsimp [CEB_tgt2, CEB_src2] at hα; subst hα
        cases β1 with
        | id g1 =>
          cases β2 with
          | id g2 => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; rfl
          | beta => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases f1 <;> rfl
          | beta_u => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases f1 <;> rfl
        | beta =>
          cases β2 with
          | id g2 => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases f1 <;> first | rfl | contradiction
          | beta => cases hβ
          | beta_u => cases hβ
        | beta_u =>
          cases β2 with
          | id g2 => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases f1 <;> first | rfl | contradiction
          | beta => cases hβ
          | beta_u => cases hβ
      | beta =>
        dsimp [CEB_tgt2, CEB_src2] at hα; subst hα
        cases β1 with
        | id g1 =>
          cases β2 with
          | id g2 => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases g1 <;> rfl
          | beta => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases h2
          | beta_u => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases h2
        | beta => cases h2
        | beta_u => cases h2
      | beta_u =>
        dsimp [CEB_tgt2, CEB_src2] at hα; subst hα
        cases β1 with
        | id g1 =>
          cases β2 with
          | id g2 => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases g1 <;> rfl
          | beta => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases h2
          | beta_u => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases h2
        | beta => cases h2
        | beta_u => cases h2
    | beta =>
      cases α2 with
      | id f2 =>
        dsimp [CEB_tgt2, CEB_src2] at hα; subst hα
        cases β1 with
        | id g1 =>
          cases β2 with
          | id g2 => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases g1 <;> first | rfl | nomatch h2
          | beta => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases h2
          | beta_u => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases h2
        | beta => cases h2
        | beta_u => cases h2
      | beta => cases hα
      | beta_u => cases hα
    | beta_u =>
      cases α2 with
      | id f2 =>
        dsimp [CEB_tgt2, CEB_src2] at hα; subst hα
        cases β1 with
        | id g1 =>
          cases β2 with
          | id g2 => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases g1 <;> first | rfl | nomatch h2
          | beta => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases h2
          | beta_u => dsimp [CEB_tgt2, CEB_src2] at hβ; subst hβ; cases h2
        | beta => cases h2
        | beta_u => cases h2
      | beta => cases hα
      | beta_u => cases hα

/-- 2-cells of `CEE`: adds one extra 2-cell `beta_u_extra : vu0 ⇒ vu1` over `beta_u`. -/
inductive CEECell2 : Type u
  | base (α : CEBCell2.{u})
  | beta_u_extra

def CEE_src2 : CEECell2.{u} → CECell1.{u}
  | .base α => CEB_src2 α | .beta_u_extra => .vu0

def CEE_tgt2 : CEECell2.{u} → CECell1.{u}
  | .base α => CEB_tgt2 α | .beta_u_extra => .vu1

def CEE_vcomp : (α β : CEECell2.{u}) → CEE_tgt2 α = CEE_src2 β → CEECell2.{u}
  | .base α, .base β, h => .base (CEB_vcomp α β h)
  | .base (.id _), .beta_u_extra, _ => .beta_u_extra
  | .beta_u_extra, .base (.id _), _ => .beta_u_extra
  | .base .beta, .beta_u_extra, h => nomatch h
  | .base .beta_u, .beta_u_extra, h => nomatch h
  | .beta_u_extra, .base .beta, h => nomatch h
  | .beta_u_extra, .base .beta_u, h => nomatch h
  | .beta_u_extra, .beta_u_extra, h => nomatch h

def CEE_hcomp : (α β : CEECell2.{u}) → CE_tgt1 (CEE_src2 α) = CE_src1 (CEE_src2 β) → CEECell2.{u}
  | .base α, .base β, h => .base (CEB_hcomp α β h)
  | .base (.id .id0), .beta_u_extra, _ => .beta_u_extra
  | .beta_u_extra, .base (.id .id2), _ => .beta_u_extra
  | .base (.id .id1), .beta_u_extra, h => nomatch h
  | .base (.id .id2), .beta_u_extra, h => nomatch h
  | .base (.id .u), .beta_u_extra, h => nomatch h
  | .base (.id .v0), .beta_u_extra, h => nomatch h
  | .base (.id .v1), .beta_u_extra, h => nomatch h
  | .base (.id .vu0), .beta_u_extra, h => nomatch h
  | .base (.id .vu1), .beta_u_extra, h => nomatch h
  | .base .beta, .beta_u_extra, h => nomatch h
  | .base .beta_u, .beta_u_extra, h => nomatch h
  | .beta_u_extra, .base (.id .id0), h => nomatch h
  | .beta_u_extra, .base (.id .id1), h => nomatch h
  | .beta_u_extra, .base (.id .u), h => nomatch h
  | .beta_u_extra, .base (.id .v0), h => nomatch h
  | .beta_u_extra, .base (.id .v1), h => nomatch h
  | .beta_u_extra, .base (.id .vu0), h => nomatch h
  | .beta_u_extra, .base (.id .vu1), h => nomatch h
  | .beta_u_extra, .base .beta, h => nomatch h
  | .beta_u_extra, .base .beta_u, h => nomatch h
  | .beta_u_extra, .beta_u_extra, h => nomatch h

def CEECat : Strict2Cat.{u} where
  Obj := CEObj.{u}
  Cell1 := CECell1.{u}
  Cell2 := CEECell2.{u}
  src1 := CE_src1
  tgt1 := CE_tgt1
  id1 := CE_id1
  comp1 := CE_comp1
  src1_id := CEBCat.src1_id
  tgt1_id := CEBCat.tgt1_id
  src1_comp := CEBCat.src1_comp
  tgt1_comp := CEBCat.tgt1_comp
  id1_comp := CEBCat.id1_comp
  comp1_id := CEBCat.comp1_id
  comp1_assoc := CEBCat.comp1_assoc
  src2 := CEE_src2
  tgt2 := CEE_tgt2
  src1_src2_eq_tgt2 α := by cases α with | base a => exact CEBCat.src1_src2_eq_tgt2 a | beta_u_extra => rfl
  tgt1_src2_eq_tgt2 α := by cases α with | base a => exact CEBCat.tgt1_src2_eq_tgt2 a | beta_u_extra => rfl
  id2 f := .base (.id f)
  vcomp := CEE_vcomp
  hcomp := CEE_hcomp
  src2_id _ := rfl
  tgt2_id _ := rfl
  src2_vcomp α β h := by
    cases α with
    | base a => cases β with
      | base b => exact CEBCat.src2_vcomp a b h
      | beta_u_extra => cases a with | id f => exact h.symm | beta => cases h | beta_u => cases h
    | beta_u_extra => cases β with
      | base b => cases b with | id f => rfl | beta => cases h | beta_u => cases h
      | beta_u_extra => cases h
  tgt2_vcomp α β h := by
    cases α with
    | base a => cases β with
      | base b => exact CEBCat.tgt2_vcomp a b h
      | beta_u_extra => cases a with | id f => rfl | beta => cases h | beta_u => cases h
    | beta_u_extra => cases β with
      | base b => cases b with | id f => exact h | beta => cases h | beta_u => cases h
      | beta_u_extra => cases h
  id2_vcomp α h := by
    cases α with
    | base a => exact congrArg CEECell2.base (CEBCat.id2_vcomp a h)
    | beta_u_extra => rfl
  vcomp_id2 α h := by
    cases α with
    | base a => exact congrArg CEECell2.base (CEBCat.vcomp_id2 a h)
    | beta_u_extra => rfl
  vcomp_assoc α β γ h1 h2 h3 h4 := by
    cases α with
    | base a =>
      cases β with
      | base b =>
        cases γ with
        | base c => exact congrArg CEECell2.base (CEBCat.vcomp_assoc a b c h1 h2 h3 h4)
        | beta_u_extra =>
          cases a <;> cases b <;> dsimp [CEE_tgt2, CEE_src2, CEB_tgt2, CEB_src2, CEE_vcomp, CEB_vcomp] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
      | beta_u_extra =>
        cases γ with
        | base c =>
          cases a <;> cases c <;> dsimp [CEE_tgt2, CEE_src2, CEB_tgt2, CEB_src2, CEE_vcomp, CEB_vcomp] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
        | beta_u_extra => cases h3
    | beta_u_extra =>
      cases β with
      | base b =>
        cases γ with
        | base c =>
          cases b <;> cases c <;> dsimp [CEE_tgt2, CEE_src2, CEB_tgt2, CEB_src2, CEE_vcomp, CEB_vcomp] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
        | beta_u_extra => cases b with | id g => (cases g <;> contradiction) | beta => cases h1 | beta_u => cases h1
      | beta_u_extra => cases h1
  src2_hcomp α β h := by
    cases α with
    | base a => cases β with
      | base b => exact CEBCat.src2_hcomp a b h
      | beta_u_extra => cases a with
        | id f => cases f <;> first | rfl | cases h
        | beta => cases h
        | beta_u => cases h
    | beta_u_extra => cases β with
      | base b => cases b with
        | id g => cases g <;> first | rfl | cases h
        | beta => cases h
        | beta_u => cases h
      | beta_u_extra => cases h
  tgt2_hcomp α β h h' := by
    cases α with
    | base a => cases β with
      | base b => exact CEBCat.tgt2_hcomp a b h h'
      | beta_u_extra => cases a with
        | id f => cases f <;> first | rfl | cases h
        | beta => cases h
        | beta_u => cases h
    | beta_u_extra => cases β with
      | base b => cases b with
        | id g => cases g <;> first | rfl | cases h
        | beta => cases h
        | beta_u => cases h
      | beta_u_extra => cases h
  hcomp_id2 _ _ _ _ := rfl
  id2_id1_hcomp α h := by
    cases α with
    | base a => exact congrArg CEECell2.base (CEBCat.id2_id1_hcomp a h)
    | beta_u_extra => rfl
  hcomp_id2_id1 α h := by
    cases α with
    | base a => exact congrArg CEECell2.base (CEBCat.hcomp_id2_id1 a h)
    | beta_u_extra => rfl
  hcomp_assoc α β γ h1 h2 h3 h4 := by
    cases α with
    | base a =>
      cases β with
      | base b =>
        cases γ with
        | base c => exact congrArg CEECell2.base (CEBCat.hcomp_assoc a b c h1 h2 h3 h4)
        | beta_u_extra =>
          cases a with
          | id f => cases b with
            | id g => cases f <;> cases g <;> dsimp [CE_tgt1, CE_src1, CE_comp1, CEE_src2, CEB_src2, CEE_hcomp, CEB_hcomp] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
            | beta => cases h3
            | beta_u => cases h3
          | beta => cases b with | id g => (cases g <;> contradiction) | beta => cases h1 | beta_u => cases h1
          | beta_u => cases b with | id g => (cases g <;> contradiction) | beta => cases h1 | beta_u => cases h1
      | beta_u_extra =>
        cases γ with
        | base c =>
          cases a with
          | id f => cases c with
            | id k => cases f <;> cases k <;> dsimp [CE_tgt1, CE_src1, CE_comp1, CEE_src2, CEB_src2, CEE_hcomp, CEB_hcomp] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
            | beta => cases h3
            | beta_u => cases h3
          | beta => cases h1
          | beta_u => cases h1
        | beta_u_extra => cases h3
    | beta_u_extra =>
      cases β with
      | base b =>
        cases γ with
        | base c =>
          cases b with
          | id g => cases c with
            | id k => cases g <;> cases k <;> dsimp [CE_tgt1, CE_src1, CE_comp1, CEE_src2, CEB_src2, CEE_hcomp, CEB_hcomp] at h1 h2 h3 ⊢ <;> first | rfl | contradiction
            | beta => cases g <;> contradiction
            | beta_u => cases g <;> contradiction
          | beta => cases h1
          | beta_u => cases h1
        | beta_u_extra => cases b with
          | id g => cases g <;> contradiction
          | beta => cases h1
          | beta_u => cases h1
      | beta_u_extra => cases h1
  interchange α1 α2 β1 β2 hα hβ h1 h2 h3 h4 := by
    cases α1 with
    | base a1 =>
      cases α2 with
      | base a2 =>
        cases β1 with
        | base b1 =>
          cases β2 with
          | base b2 => exact congrArg CEECell2.base (CEBCat.interchange a1 a2 b1 b2 hα hβ h1 h2 h3 h4)
          | beta_u_extra =>
            cases b1 with
            | id fb =>
              cases fb <;> try cases hβ
              cases a1 with
              | id fa1 =>
                cases a2 with
                | id fa2 =>
                  cases fa1 <;> first | contradiction | (cases fa2 <;> first | rfl | contradiction)
                | beta => cases h3
                | beta_u => cases h3
              | beta => cases h2
              | beta_u => cases h2
            | beta => cases hβ
            | beta_u => cases hβ
        | beta_u_extra =>
          cases β2 with
          | base b2 =>
            cases b2 with
            | id fb =>
              cases fb <;> try cases hβ
              cases a1 with
              | id fa1 =>
                cases a2 with
                | id fa2 =>
                  cases fa1 <;> first | contradiction | (cases fa2 <;> first | rfl | contradiction)
                | beta => cases h3
                | beta_u => cases h3
              | beta => cases h2
              | beta_u => cases h2
            | beta => cases hβ
            | beta_u => cases hβ
          | beta_u_extra => cases hβ
      | beta_u_extra =>
        cases a1 with
        | id fa =>
          cases fa <;> try cases hα
          cases β1 with
          | base b1 =>
            cases β2 with
            | base b2 =>
              cases b1 with
              | id fb1 =>
                cases b2 with
                | id fb2 =>
                  cases fb1 <;> first | contradiction | (cases fb2 <;> first | rfl | contradiction)
                | beta => cases h3
                | beta_u => cases h3
              | beta => cases h2
              | beta_u => cases h2
            | beta_u_extra => cases h3
          | beta_u_extra => cases h2
        | beta => cases hα
        | beta_u => cases hα
    | beta_u_extra =>
      cases α2 with
      | base a2 =>
        cases a2 with
        | id fa =>
          cases fa <;> try cases hα
          cases β1 with
          | base b1 =>
            cases β2 with
            | base b2 =>
              cases b1 with
              | id fb1 =>
                cases b2 with
                | id fb2 =>
                  cases fb1 <;> first | contradiction | (cases fb2 <;> first | rfl | contradiction)
                | beta => cases h3
                | beta_u => cases h3
              | beta => cases h2
              | beta_u => cases h2
            | beta_u_extra => cases h3
          | beta_u_extra => cases h2
        | beta => cases hα
        | beta_u => cases hα
      | beta_u_extra => cases hα

/-- Projection `CEP : CEECat → CEBCat` collapsing `beta_u_extra` onto `beta_u`. -/
def CEP_map2 : CEECell2.{u} → CEBCell2.{u}
  | .base α => α
  | .beta_u_extra => .beta_u

def CEP : Strict2Functor CEECat.{u} CEBCat.{u} where
  mapObj x := x
  map1 f := f
  map2 := CEP_map2
  map1_src _ := rfl
  map1_tgt _ := rfl
  map1_id _ := rfl
  map1_comp _ _ _ _ := rfl
  map2_src α := by cases α <;> rfl
  map2_tgt α := by cases α <;> rfl
  map2_id _ := rfl
  map2_vcomp α β h _ := by
    cases α with
    | base a => cases β with
      | base b => rfl
      | beta_u_extra => cases a with | id f => rfl | beta => cases h | beta_u => cases h
    | beta_u_extra => cases β with
      | base b => cases b with | id f => rfl | beta => cases h | beta_u => cases h
      | beta_u_extra => cases h
  map2_hcomp α β h _ := by
    cases α with
    | base a => cases β with
      | base b => rfl
      | beta_u_extra => cases a with
        | id f => cases f <;> first | rfl | cases h
        | beta => cases h
        | beta_u => cases h
    | beta_u_extra => cases β with
      | base b => cases b with
        | id g => cases g <;> first | rfl | cases h
        | beta => cases h
        | beta_u => cases h
      | beta_u_extra => cases h

/-- Inclusion `CEIncl : CEBCat → CEECat` missing `beta_u_extra`. -/
def CEIncl : Strict2Functor CEBCat.{u} CEECat.{u} where
  mapObj x := x
  map1 f := f
  map2 := CEECell2.base
  map1_src _ := rfl
  map1_tgt _ := rfl
  map1_id _ := rfl
  map1_comp _ _ _ _ := rfl
  map2_src _ := rfl
  map2_tgt _ := rfl
  map2_id _ := rfl
  map2_vcomp _ _ _ _ := rfl
  map2_hcomp _ _ _ _ := rfl

/-- `CEP` satisfies `IsConduche1` (it is bijective on objects and 1-cells). -/
theorem CEP_conduche1 : IsConduche1 CEP.{u} := by
  intro w u0 v huv hw
  refine ⟨⟨⟨u0, v, huv, hw.symm, rfl, rfl⟩⟩, ?_⟩
  intro F1 F2
  have hEq : F1 = F2 := Fact1.ext (F1.map_f.trans F2.map_f.symm) (F1.map_g.trans F2.map_g.symm)
  subst hEq; exact Relation.EqvGen.refl _

/-- `CEP` satisfies `IsLocalConduche2` (every vertical factorization in `CEBCat` has an identity factor). -/
theorem CEP_localConduche2 : IsLocalConduche2 CEP.{u} := by
  intro γ θ1 θ2 h12 hγ
  have hUniqId : ∀ {a : CEECell2.{u}} {f : CECell1.{u}}, CEP_map2 a = .id f → a = .base (.id f) := by
    intro a f ha; cases a with | base b => cases ha; rfl | beta_u_extra => cases ha
  cases θ1 with
  | id f =>
    have hSrc : CEE_src2 γ = f := by
      have h1 := congrArg CEB_src2 hγ
      have h2 : CEB_src2 (CEP_map2 γ) = CEE_src2 γ := by cases γ <;> rfl
      have h3 : CEB_src2 (CEB_vcomp (.id f) θ2 h12) = f := CEBCat.src2_vcomp (.id f) θ2 h12
      exact h2.symm.trans (h1.trans h3)
    have hθ2 : CEP_map2 γ = θ2 := hγ
    have hF0 : Fact2Vert CEP.{u} γ (.id f) θ2 :=
      ⟨.base (.id f), γ, hSrc.symm, by cases hSrc; exact CEECat.id2_vcomp γ rfl, rfl, hθ2⟩
    refine ⟨⟨hF0⟩, ?_⟩
    intro F1 F2
    have h1 : F1.α = .base (.id f) := hUniqId F1.map_α
    have h2 : F2.α = .base (.id f) := hUniqId F2.map_α
    have hb1 : F1.β = γ := by
      have hv : f = CEECat.src2 F1.β := by have hv0 := F1.vcomp_ok; rw [h1] at hv0; exact hv0
      have hId : CEECat.vcomp (.base (.id f)) F1.β hv = F1.β := vcomp_id_left CEECat F1.β f hv hv
      exact hId.symm.trans ((vcomp_congr h1 rfl F1.vcomp_ok hv).symm.trans F1.eq_γ)
    have hb2 : F2.β = γ := by
      have hv : f = CEECat.src2 F2.β := by have hv0 := F2.vcomp_ok; rw [h2] at hv0; exact hv0
      have hId : CEECat.vcomp (.base (.id f)) F2.β hv = F2.β := vcomp_id_left CEECat F2.β f hv hv
      exact hId.symm.trans ((vcomp_congr h2 rfl F2.vcomp_ok hv).symm.trans F2.eq_γ)
    have hEq : F1 = F2 := Fact2Vert.ext (h1.trans h2.symm) (hb1.trans hb2.symm)
    subst hEq; exact Relation.EqvGen.refl _
  | beta =>
    cases θ2 with
    | id f =>
      have hTgt : CEE_tgt2 γ = f := by
        have h1 := congrArg CEB_tgt2 hγ
        have h2 : CEB_tgt2 (CEP_map2 γ) = CEE_tgt2 γ := by cases γ <;> rfl
        have h3 : CEB_tgt2 (CEB_vcomp .beta (.id f) h12) = f := CEBCat.tgt2_vcomp .beta (.id f) h12
        exact h2.symm.trans (h1.trans h3)
      have hF0 : Fact2Vert CEP.{u} γ .beta (.id f) :=
        ⟨γ, .base (.id f), hTgt, by cases hTgt; exact CEECat.vcomp_id2 γ rfl, hγ, rfl⟩
      refine ⟨⟨hF0⟩, ?_⟩
      intro F1 F2
      have h1 : F1.β = .base (.id f) := hUniqId F1.map_β
      have h2 : F2.β = .base (.id f) := hUniqId F2.map_β
      have ha1 : F1.α = γ := by
        have hv : CEECat.tgt2 F1.α = f := by have hv0 := F1.vcomp_ok; rw [h1] at hv0; exact hv0
        have hId : CEECat.vcomp F1.α (.base (.id f)) hv = F1.α := vcomp_id_right CEECat F1.α f hv.symm hv
        exact hId.symm.trans ((vcomp_congr rfl h1 F1.vcomp_ok hv).symm.trans F1.eq_γ)
      have ha2 : F2.α = γ := by
        have hv : CEECat.tgt2 F2.α = f := by have hv0 := F2.vcomp_ok; rw [h2] at hv0; exact hv0
        have hId : CEECat.vcomp F2.α (.base (.id f)) hv = F2.α := vcomp_id_right CEECat F2.α f hv.symm hv
        exact hId.symm.trans ((vcomp_congr rfl h2 F2.vcomp_ok hv).symm.trans F2.eq_γ)
      have hEq : F1 = F2 := Fact2Vert.ext (ha1.trans ha2.symm) (h1.trans h2.symm)
      subst hEq; exact Relation.EqvGen.refl _
    | beta => cases h12
    | beta_u => cases h12
  | beta_u =>
    cases θ2 with
    | id f =>
      have hTgt : CEE_tgt2 γ = f := by
        have h1 := congrArg CEB_tgt2 hγ
        have h2 : CEB_tgt2 (CEP_map2 γ) = CEE_tgt2 γ := by cases γ <;> rfl
        have h3 : CEB_tgt2 (CEB_vcomp .beta_u (.id f) h12) = f := CEBCat.tgt2_vcomp .beta_u (.id f) h12
        exact h2.symm.trans (h1.trans h3)
      have hF0 : Fact2Vert CEP.{u} γ .beta_u (.id f) :=
        ⟨γ, .base (.id f), hTgt, by cases hTgt; exact CEECat.vcomp_id2 γ rfl, hγ, rfl⟩
      refine ⟨⟨hF0⟩, ?_⟩
      intro F1 F2
      have h1 : F1.β = .base (.id f) := hUniqId F1.map_β
      have h2 : F2.β = .base (.id f) := hUniqId F2.map_β
      have ha1 : F1.α = γ := by
        have hv : CEECat.tgt2 F1.α = f := by have hv0 := F1.vcomp_ok; rw [h1] at hv0; exact hv0
        have hId : CEECat.vcomp F1.α (.base (.id f)) hv = F1.α := vcomp_id_right CEECat F1.α f hv.symm hv
        exact hId.symm.trans ((vcomp_congr rfl h1 F1.vcomp_ok hv).symm.trans F1.eq_γ)
      have ha2 : F2.α = γ := by
        have hv : CEECat.tgt2 F2.α = f := by have hv0 := F2.vcomp_ok; rw [h2] at hv0; exact hv0
        have hId : CEECat.vcomp F2.α (.base (.id f)) hv = F2.α := vcomp_id_right CEECat F2.α f hv.symm hv
        exact hId.symm.trans ((vcomp_congr rfl h2 F2.vcomp_ok hv).symm.trans F2.eq_γ)
      have hEq : F1 = F2 := Fact2Vert.ext (ha1.trans ha2.symm) (h1.trans h2.symm)
      subst hEq; exact Relation.EqvGen.refl _
    | beta => cases h12
    | beta_u => cases h12

def id2Fun (C : Strict2Cat.{u}) : Strict2Functor C C where
  mapObj x := x
  map1 f := f
  map2 α := α
  map1_src _ := rfl
  map1_tgt _ := rfl
  map1_id _ := rfl
  map1_comp _ _ _ _ := rfl
  map2_src _ := rfl
  map2_tgt _ := rfl
  map2_id _ := rfl
  map2_vcomp _ _ _ _ := rfl
  map2_hcomp _ _ _ _ := rfl

def CEBIdSlice : Slice2Obj CEBCat.{u} := ⟨CEBCat.{u}, id2Fun CEBCat.{u}⟩

def CE_j1 : Slice2Hom (G0Slice (B := CEBCat.{u}) .w1) (G1Slice (B := CEBCat.{u}) .u) where
  functor :=
    { mapObj := fun _ => G1Obj.o1
      map1 := fun _ => G1Cell1.id1
      map2 := fun _ => G1Cell1.id1
      map1_src := fun _ => rfl
      map1_tgt := fun _ => rfl
      map1_id := fun _ => rfl
      map1_comp := fun _ _ _ _ => rfl
      map2_src := fun _ => rfl
      map2_tgt := fun _ => rfl
      map2_id := fun _ => rfl
      map2_vcomp := fun _ _ _ _ => rfl
      map2_hcomp := fun _ _ _ _ => rfl }
  comm := by
    apply Strict2Functor.ext
    · intro x; cases x; rfl
    · intro f; cases f; rfl
    · intro α; cases α; rfl

def CE_j2 : Slice2Hom (G0Slice (B := CEBCat.{u}) .w1) (G2Slice (B := CEBCat.{u}) .beta) where
  functor :=
    { mapObj := fun _ => G1Obj.o0
      map1 := fun _ => G2Cell1.id0
      map2 := fun _ => G2Cell2.id_id0
      map1_src := fun _ => rfl
      map1_tgt := fun _ => rfl
      map1_id := fun _ => rfl
      map1_comp := fun _ _ _ _ => rfl
      map2_src := fun _ => rfl
      map2_tgt := fun _ => rfl
      map2_id := fun _ => rfl
      map2_vcomp := fun _ _ _ _ => rfl
      map2_hcomp := fun _ _ _ _ => rfl }
  comm := by
    apply Strict2Functor.ext
    · intro x; cases x; rfl
    · intro f; cases f; rfl
    · intro α; cases α; rfl

def CE_i1 : Slice2Hom (G1Slice (B := CEBCat.{u}) .u) CEBIdSlice.{u} where
  functor := G1Fun (B := CEBCat.{u}) .u
  comm := by apply Strict2Functor.ext <;> intro _ <;> rfl

def CE_i2 : Slice2Hom (G2Slice (B := CEBCat.{u}) .beta) CEBIdSlice.{u} where
  functor := G2Fun (B := CEBCat.{u}) .beta
  comm := by apply Strict2Functor.ext <;> intro _ <;> rfl

/-- `CEBCat = G1 ∪_{G0} G2` is a strict pushout in `Cat2 / CEBCat`. -/
theorem CE_pushout : IsPushout2 CE_j1.{u} CE_j2.{u} CE_i1.{u} CE_i2.{u} := by
  refine ⟨?_, ?_⟩
  · apply Slice2Hom.ext; apply Strict2Functor.ext
    · intro x; cases x; rfl
    · intro f; cases f; rfl
    · intro α; cases α; rfl
  · intro Z M1 M2 hM
    have hO1 : M1.functor.mapObj G1Obj.o1 = M2.functor.mapObj G1Obj.o0 :=
      congrArg (fun H : Slice2Hom (G0Slice (B := CEBCat.{u}) .w1) Z => H.functor.mapObj PUnit.unit) hM
    have hId1 : M1.functor.map1 G1Cell1.id1 = M2.functor.map1 G2Cell1.id0 :=
      congrArg (fun H : Slice2Hom (G0Slice (B := CEBCat.{u}) .w1) Z => H.functor.map1 PUnit.unit) hM
    have hId2_1 : M1.functor.map2 G1Cell1.id1 = M2.functor.map2 G2Cell2.id_id0 :=
      congrArg (fun H : Slice2Hom (G0Slice (B := CEBCat.{u}) .w1) Z => H.functor.map2 PUnit.unit) hM
    have huv0 : Z.dom.tgt1 (M1.functor.map1 .arr) = Z.dom.src1 (M2.functor.map1 .f0) :=
      (M1.functor.map1_tgt .arr).trans (hO1.trans (M2.functor.map1_src .f0).symm)
    have huv1 : Z.dom.tgt1 (M1.functor.map1 .arr) = Z.dom.src1 (M2.functor.map1 .f1) :=
      (M1.functor.map1_tgt .arr).trans (hO1.trans (M2.functor.map1_src .f1).symm)
    have hβu : Z.dom.tgt1 (Z.dom.src2 (M1.functor.map2 .arr)) = Z.dom.src1 (Z.dom.src2 (M2.functor.map2 .c01)) :=
      (congrArg Z.dom.tgt1 (M1.functor.map2_src .arr)).trans (huv0.trans (congrArg Z.dom.src1 (M2.functor.map2_src .c01)).symm)
    let mO : CEObj.{u} → Z.dom.Obj
      | .w0 => M1.functor.mapObj .o0
      | .w1 => M1.functor.mapObj .o1
      | .w2 => M2.functor.mapObj .o1
    let m1 : CECell1.{u} → Z.dom.Cell1
      | .id0 => M1.functor.map1 .id0
      | .id1 => M1.functor.map1 .id1
      | .id2 => M2.functor.map1 .id1
      | .u => M1.functor.map1 .arr
      | .v0 => M2.functor.map1 .f0
      | .v1 => M2.functor.map1 .f1
      | .vu0 => Z.dom.comp1 (M1.functor.map1 .arr) (M2.functor.map1 .f0) huv0
      | .vu1 => Z.dom.comp1 (M1.functor.map1 .arr) (M2.functor.map1 .f1) huv1
    let m2 : CEBCell2.{u} → Z.dom.Cell2
      | .id f => Z.dom.id2 (m1 f)
      | .beta => M2.functor.map2 .c01
      | .beta_u => Z.dom.hcomp (M1.functor.map2 .arr) (M2.functor.map2 .c01) hβu
    have hId1_id : M1.functor.map1 .id1 = Z.dom.id1 (M1.functor.mapObj .o1) := M1.functor.map1_id .o1
    have hId0_id : M1.functor.map1 .id0 = Z.dom.id1 (M1.functor.mapObj .o0) := M1.functor.map1_id .o0
    have hId2_id : M2.functor.map1 .id1 = Z.dom.id1 (M2.functor.mapObj .o1) := M2.functor.map1_id .o1
    have hM1arr2 : M1.functor.map2 .arr = Z.dom.id2 (M1.functor.map1 .arr) := M1.functor.map2_id .arr
    have hM2f0_2 : M2.functor.map2 .id_f0 = Z.dom.id2 (M2.functor.map1 .f0) := M2.functor.map2_id .f0
    have hM2f1_2 : M2.functor.map2 .id_f1 = Z.dom.id2 (M2.functor.map1 .f1) := M2.functor.map2_id .f1
    let Hfun : Strict2Functor CEBCat.{u} Z.dom :=
      { mapObj := mO
        map1 := m1
        map2 := m2
        map1_src := fun f => by
          cases f
          · exact M1.functor.map1_src .id0
          · exact M1.functor.map1_src .id1
          · exact M2.functor.map1_src .id1
          · exact M1.functor.map1_src .arr
          · exact (M2.functor.map1_src .f0).trans hO1.symm
          · exact (M2.functor.map1_src .f1).trans hO1.symm
          · exact (Z.dom.src1_comp _ _ huv0).trans (M1.functor.map1_src .arr)
          · exact (Z.dom.src1_comp _ _ huv1).trans (M1.functor.map1_src .arr)
        map1_tgt := fun f => by
          cases f
          · exact M1.functor.map1_tgt .id0
          · exact M1.functor.map1_tgt .id1
          · exact M2.functor.map1_tgt .id1
          · exact M1.functor.map1_tgt .arr
          · exact M2.functor.map1_tgt .f0
          · exact M2.functor.map1_tgt .f1
          · exact (Z.dom.tgt1_comp _ _ huv0).trans (M2.functor.map1_tgt .f0)
          · exact (Z.dom.tgt1_comp _ _ huv1).trans (M2.functor.map1_tgt .f1)
        map1_id := fun x => by cases x; exact hId0_id; exact hId1_id; exact hId2_id
        map1_comp := fun f g h h' => by
          cases f <;> cases g <;> try (cases h)
          · exact M1.functor.map1_comp .id0 .id0 rfl h'
          · exact M1.functor.map1_comp .id0 .arr rfl h'
          · have h1 : Z.dom.tgt1 (Z.dom.id1 (M1.functor.mapObj .o0)) = Z.dom.src1 (m1 .vu0) := by
              rw [← hId0_id]; exact h'
            exact (comp1_id_left Z.dom _ _ ((Z.dom.src1_comp _ _ huv0).trans (M1.functor.map1_src .arr)).symm h1).symm.trans
              (comp1_congr hId0_id.symm rfl h1 h')
          · have h1 : Z.dom.tgt1 (Z.dom.id1 (M1.functor.mapObj .o0)) = Z.dom.src1 (m1 .vu1) := by
              rw [← hId0_id]; exact h'
            exact (comp1_id_left Z.dom _ _ ((Z.dom.src1_comp _ _ huv1).trans (M1.functor.map1_src .arr)).symm h1).symm.trans
              (comp1_congr hId0_id.symm rfl h1 h')
          · exact M1.functor.map1_comp .id1 .id1 rfl h'
          · have h2' : Z.dom.tgt1 (M2.functor.map1 .id0) = Z.dom.src1 (M2.functor.map1 .f0) := by rw [← hId1]; exact h'
            exact (M2.functor.map1_comp .id0 .f0 rfl h2').trans (comp1_congr hId1.symm rfl h2' h')
          · have h2' : Z.dom.tgt1 (M2.functor.map1 .id0) = Z.dom.src1 (M2.functor.map1 .f1) := by rw [← hId1]; exact h'
            exact (M2.functor.map1_comp .id0 .f1 rfl h2').trans (comp1_congr hId1.symm rfl h2' h')
          · exact M2.functor.map1_comp .id1 .id1 rfl h'
          · exact M1.functor.map1_comp .arr .id1 rfl h'
          · rfl
          · rfl
          · exact M2.functor.map1_comp .f0 .id1 rfl h'
          · exact M2.functor.map1_comp .f1 .id1 rfl h'
          · have h1 : Z.dom.tgt1 (m1 .vu0) = Z.dom.src1 (Z.dom.id1 (M2.functor.mapObj .o1)) := by
              rw [← hId2_id]; exact h'
            exact (comp1_id_right Z.dom _ _ ((Z.dom.tgt1_comp _ _ huv0).trans (M2.functor.map1_tgt .f0)).symm h1).symm.trans
              (comp1_congr rfl hId2_id.symm h1 h')
          · have h1 : Z.dom.tgt1 (m1 .vu1) = Z.dom.src1 (Z.dom.id1 (M2.functor.mapObj .o1)) := by
              rw [← hId2_id]; exact h'
            exact (comp1_id_right Z.dom _ _ ((Z.dom.tgt1_comp _ _ huv1).trans (M2.functor.map1_tgt .f1)).symm h1).symm.trans
              (comp1_congr rfl hId2_id.symm h1 h')
        map2_src := fun α => by
          cases α with
          | id f => exact Z.dom.src2_id (m1 f)
          | beta => exact M2.functor.map2_src .c01
          | beta_u =>
            exact (Z.dom.src2_hcomp _ _ hβu).trans (comp1_congr (M1.functor.map2_src .arr) (M2.functor.map2_src .c01) hβu huv0)
        map2_tgt := fun α => by
          cases α with
          | id f => exact Z.dom.tgt2_id (m1 f)
          | beta => exact M2.functor.map2_tgt .c01
          | beta_u =>
            have hβu' : Z.dom.tgt1 (Z.dom.tgt2 (M1.functor.map2 .arr)) = Z.dom.src1 (Z.dom.tgt2 (M2.functor.map2 .c01)) :=
              (congrArg Z.dom.tgt1 (M1.functor.map2_tgt .arr)).trans (huv1.trans (congrArg Z.dom.src1 (M2.functor.map2_tgt .c01)).symm)
            exact (Z.dom.tgt2_hcomp _ _ hβu hβu').trans (comp1_congr (M1.functor.map2_tgt .arr) (M2.functor.map2_tgt .c01) hβu' huv1)
        map2_id := fun _ => rfl
        map2_vcomp := fun α β h h' => by
          cases α with
          | id f =>
            have hf : f = CEB_src2 β := h
            subst hf
            exact (vcomp_id_left Z.dom (m2 β) (m1 (CEB_src2 β)) (by
              cases β with
              | id g => exact (Z.dom.src2_id (m1 g)).symm
              | beta => exact (M2.functor.map2_src .c01).symm
              | beta_u =>
                exact ((Z.dom.src2_hcomp _ _ hβu).trans
                  (comp1_congr (M1.functor.map2_src .arr) (M2.functor.map2_src .c01) hβu huv0)).symm) h').symm
          | beta =>
            cases β with
            | id g =>
              have hg : g = .v1 := h.symm; subst hg
              exact (vcomp_id_right Z.dom (m2 .beta) (m1 .v1) (M2.functor.map2_tgt .c01).symm h').symm
            | beta => cases h
            | beta_u => cases h
          | beta_u =>
            cases β with
            | id g =>
              have hg : g = .vu1 := h.symm; subst hg
              have hβu' : Z.dom.tgt1 (Z.dom.tgt2 (M1.functor.map2 .arr)) = Z.dom.src1 (Z.dom.tgt2 (M2.functor.map2 .c01)) :=
                (congrArg Z.dom.tgt1 (M1.functor.map2_tgt .arr)).trans (huv1.trans (congrArg Z.dom.src1 (M2.functor.map2_tgt .c01)).symm)
              exact (vcomp_id_right Z.dom (m2 .beta_u) (m1 .vu1)
                ((Z.dom.tgt2_hcomp _ _ hβu hβu').trans (comp1_congr (M1.functor.map2_tgt .arr) (M2.functor.map2_tgt .c01) hβu' huv1)).symm h').symm
            | beta => cases h
            | beta_u => cases h
        map2_hcomp := fun α β h h' => by
          cases α with
          | id f =>
            cases β with
            | id g =>
              have h1 : Z.dom.tgt1 (m1 f) = Z.dom.src1 (m1 g) := by
                rw [← Z.dom.src2_id (m1 f), ← Z.dom.src2_id (m1 g)]; exact h'
              have hComp : m1 (CE_comp1 f g h) = Z.dom.comp1 (m1 f) (m1 g) h1 := by
                cases f <;> cases g <;> try (cases h)
                · exact M1.functor.map1_comp .id0 .id0 rfl h1
                · exact M1.functor.map1_comp .id0 .arr rfl h1
                · have ha : Z.dom.tgt1 (Z.dom.id1 (M1.functor.mapObj .o0)) = Z.dom.src1 (m1 .vu0) := by rw [← hId0_id]; exact h1
                  exact (comp1_id_left Z.dom _ _ ((Z.dom.src1_comp _ _ huv0).trans (M1.functor.map1_src .arr)).symm ha).symm.trans (comp1_congr hId0_id.symm rfl ha h1)
                · have ha : Z.dom.tgt1 (Z.dom.id1 (M1.functor.mapObj .o0)) = Z.dom.src1 (m1 .vu1) := by rw [← hId0_id]; exact h1
                  exact (comp1_id_left Z.dom _ _ ((Z.dom.src1_comp _ _ huv1).trans (M1.functor.map1_src .arr)).symm ha).symm.trans (comp1_congr hId0_id.symm rfl ha h1)
                · exact M1.functor.map1_comp .id1 .id1 rfl h1
                · have ha : Z.dom.tgt1 (M2.functor.map1 .id0) = Z.dom.src1 (M2.functor.map1 .f0) := by rw [← hId1]; exact h1
                  exact (M2.functor.map1_comp .id0 .f0 rfl ha).trans (comp1_congr hId1.symm rfl ha h1)
                · have ha : Z.dom.tgt1 (M2.functor.map1 .id0) = Z.dom.src1 (M2.functor.map1 .f1) := by rw [← hId1]; exact h1
                  exact (M2.functor.map1_comp .id0 .f1 rfl ha).trans (comp1_congr hId1.symm rfl ha h1)
                · exact M2.functor.map1_comp .id1 .id1 rfl h1
                · exact M1.functor.map1_comp .arr .id1 rfl h1
                · rfl
                · rfl
                · exact M2.functor.map1_comp .f0 .id1 rfl h1
                · exact M2.functor.map1_comp .f1 .id1 rfl h1
                · have ha : Z.dom.tgt1 (m1 .vu0) = Z.dom.src1 (Z.dom.id1 (M2.functor.mapObj .o1)) := by rw [← hId2_id]; exact h1
                  exact (comp1_id_right Z.dom _ _ ((Z.dom.tgt1_comp _ _ huv0).trans (M2.functor.map1_tgt .f0)).symm ha).symm.trans (comp1_congr rfl hId2_id.symm ha h1)
                · have ha : Z.dom.tgt1 (m1 .vu1) = Z.dom.src1 (Z.dom.id1 (M2.functor.mapObj .o1)) := by rw [← hId2_id]; exact h1
                  exact (comp1_id_right Z.dom _ _ ((Z.dom.tgt1_comp _ _ huv1).trans (M2.functor.map1_tgt .f1)).symm ha).symm.trans (comp1_congr rfl hId2_id.symm ha h1)
              exact (congrArg Z.dom.id2 hComp).trans (Z.dom.hcomp_id2 (m1 f) (m1 g) h' h1).symm
            | beta =>
              cases f <;> try (cases h)
              · have h1 : Z.dom.tgt1 (Z.dom.src2 (Z.dom.id2 (Z.dom.id1 (M1.functor.mapObj .o1)))) =
                    Z.dom.src1 (Z.dom.src2 (M2.functor.map2 .c01)) := by rw [← hId1_id]; exact h'
                exact (hcomp_id_left Z.dom (M2.functor.map2 .c01) (M1.functor.mapObj .o1)
                  (hO1.trans ((congrArg Z.dom.src1 (M2.functor.map2_src .c01)).trans (M2.functor.map1_src .f0)).symm) h1).symm.trans
                  (hcomp_congr (congrArg Z.dom.id2 hId1_id.symm) rfl h1 h')
              · exact hcomp_congr hM1arr2 rfl hβu h'
            | beta_u =>
              cases f <;> try (cases h)
              have h1 : Z.dom.tgt1 (Z.dom.src2 (Z.dom.id2 (Z.dom.id1 (M1.functor.mapObj .o0)))) =
                  Z.dom.src1 (Z.dom.src2 (m2 .beta_u)) := by rw [← hId0_id]; exact h'
              exact (hcomp_id_left Z.dom (m2 .beta_u) (M1.functor.mapObj .o0)
                ((congrArg Z.dom.src1 (Z.dom.src2_hcomp _ _ hβu)).trans ((Z.dom.src1_comp _ _ hβu).trans ((congrArg Z.dom.src1 (M1.functor.map2_src .arr)).trans (M1.functor.map1_src .arr)))).symm h1).symm.trans
                (hcomp_congr (congrArg Z.dom.id2 hId0_id.symm) rfl h1 h')
          | beta =>
            cases β with
            | id g =>
              cases g <;> try (cases h)
              have h1 : Z.dom.tgt1 (Z.dom.src2 (M2.functor.map2 .c01)) =
                  Z.dom.src1 (Z.dom.src2 (Z.dom.id2 (Z.dom.id1 (M2.functor.mapObj .o1)))) := by rw [← hId2_id]; exact h'
              exact (hcomp_id_right Z.dom (M2.functor.map2 .c01) (M2.functor.mapObj .o1)
                ((congrArg Z.dom.tgt1 (M2.functor.map2_src .c01)).trans (M2.functor.map1_tgt .f0)).symm h1).symm.trans
                (hcomp_congr rfl (congrArg Z.dom.id2 hId2_id.symm) h1 h')
            | beta => cases h
            | beta_u => cases h
          | beta_u =>
            cases β with
            | id g =>
              cases g <;> try (cases h)
              have h1 : Z.dom.tgt1 (Z.dom.src2 (m2 .beta_u)) =
                  Z.dom.src1 (Z.dom.src2 (Z.dom.id2 (Z.dom.id1 (M2.functor.mapObj .o1)))) := by rw [← hId2_id]; exact h'
              exact (hcomp_id_right Z.dom (m2 .beta_u) (M2.functor.mapObj .o1)
                ((congrArg Z.dom.tgt1 (Z.dom.src2_hcomp _ _ hβu)).trans ((Z.dom.tgt1_comp _ _ hβu).trans ((congrArg Z.dom.tgt1 (M2.functor.map2_src .c01)).trans (M2.functor.map1_tgt .f0)))).symm h1).symm.trans
                (hcomp_congr rfl (congrArg Z.dom.id2 hId2_id.symm) h1 h')
            | beta => cases h
            | beta_u => cases h }
    let H : Slice2Hom CEBIdSlice.{u} Z :=
      { functor := Hfun
        comm := by
          apply Strict2Functor.ext
          · intro x; cases x
            · exact congrArg (fun F : Strict2Functor G1Cat CEBCat => F.mapObj .o0) M1.comm
            · exact congrArg (fun F : Strict2Functor G1Cat CEBCat => F.mapObj .o1) M1.comm
            · exact congrArg (fun F : Strict2Functor G2Cat CEBCat => F.mapObj .o1) M2.comm
          · intro f; cases f
            · exact congrArg (fun F : Strict2Functor G1Cat CEBCat => F.map1 .id0) M1.comm
            · exact congrArg (fun F : Strict2Functor G1Cat CEBCat => F.map1 .id1) M1.comm
            · exact congrArg (fun F : Strict2Functor G2Cat CEBCat => F.map1 .id1) M2.comm
            · exact congrArg (fun F : Strict2Functor G1Cat CEBCat => F.map1 .arr) M1.comm
            · exact congrArg (fun F : Strict2Functor G2Cat CEBCat => F.map1 .f0) M2.comm
            · exact congrArg (fun F : Strict2Functor G2Cat CEBCat => F.map1 .f1) M2.comm
            · have hp1 := congrArg (fun F : Strict2Functor G1Cat CEBCat => F.map1 .arr) M1.comm
              have hp2 := congrArg (fun F : Strict2Functor G2Cat CEBCat => F.map1 .f0) M2.comm
              have hP : CEBCat.tgt1 (Z.proj.map1 (M1.functor.map1 .arr)) = CEBCat.src1 (Z.proj.map1 (M2.functor.map1 .f0)) :=
                (congrArg CEBCat.tgt1 hp1).trans (congrArg CEBCat.src1 hp2).symm
              exact (Z.proj.map1_comp _ _ huv0 hP).trans (comp1_congr hp1 hp2 hP rfl)
            · have hp1 := congrArg (fun F : Strict2Functor G1Cat CEBCat => F.map1 .arr) M1.comm
              have hp2 := congrArg (fun F : Strict2Functor G2Cat CEBCat => F.map1 .f1) M2.comm
              have hP : CEBCat.tgt1 (Z.proj.map1 (M1.functor.map1 .arr)) = CEBCat.src1 (Z.proj.map1 (M2.functor.map1 .f1)) :=
                (congrArg CEBCat.tgt1 hp1).trans (congrArg CEBCat.src1 hp2).symm
              exact (Z.proj.map1_comp _ _ huv1 hP).trans (comp1_congr hp1 hp2 hP rfl)
          · intro α; cases α with
            | id f =>
              have h1 : Z.proj.map1 (m1 f) = f := by
                cases f
                · exact congrArg (fun F : Strict2Functor G1Cat CEBCat => F.map1 .id0) M1.comm
                · exact congrArg (fun F : Strict2Functor G1Cat CEBCat => F.map1 .id1) M1.comm
                · exact congrArg (fun F : Strict2Functor G2Cat CEBCat => F.map1 .id1) M2.comm
                · exact congrArg (fun F : Strict2Functor G1Cat CEBCat => F.map1 .arr) M1.comm
                · exact congrArg (fun F : Strict2Functor G2Cat CEBCat => F.map1 .f0) M2.comm
                · exact congrArg (fun F : Strict2Functor G2Cat CEBCat => F.map1 .f1) M2.comm
                · have hp1 := congrArg (fun F : Strict2Functor G1Cat CEBCat => F.map1 .arr) M1.comm
                  have hp2 := congrArg (fun F : Strict2Functor G2Cat CEBCat => F.map1 .f0) M2.comm
                  have hP : CEBCat.tgt1 (Z.proj.map1 (M1.functor.map1 .arr)) = CEBCat.src1 (Z.proj.map1 (M2.functor.map1 .f0)) :=
                    (congrArg CEBCat.tgt1 hp1).trans (congrArg CEBCat.src1 hp2).symm
                  exact (Z.proj.map1_comp _ _ huv0 hP).trans (comp1_congr hp1 hp2 hP rfl)
                · have hp1 := congrArg (fun F : Strict2Functor G1Cat CEBCat => F.map1 .arr) M1.comm
                  have hp2 := congrArg (fun F : Strict2Functor G2Cat CEBCat => F.map1 .f1) M2.comm
                  have hP : CEBCat.tgt1 (Z.proj.map1 (M1.functor.map1 .arr)) = CEBCat.src1 (Z.proj.map1 (M2.functor.map1 .f1)) :=
                    (congrArg CEBCat.tgt1 hp1).trans (congrArg CEBCat.src1 hp2).symm
                  exact (Z.proj.map1_comp _ _ huv1 hP).trans (comp1_congr hp1 hp2 hP rfl)
              exact (Z.proj.map2_id (m1 f)).trans (congrArg CEBCell2.id h1)
            | beta => exact congrArg (fun F : Strict2Functor G2Cat CEBCat => F.map2 .c01) M2.comm
            | beta_u =>
              have hp1 := congrArg (fun F : Strict2Functor G1Cat CEBCat => F.map2 .arr) M1.comm
              have hp2 := congrArg (fun F : Strict2Functor G2Cat CEBCat => F.map2 .c01) M2.comm
              have hP : CEBCat.tgt1 (CEBCat.src2 (Z.proj.map2 (M1.functor.map2 .arr))) =
                  CEBCat.src1 (CEBCat.src2 (Z.proj.map2 (M2.functor.map2 .c01))) :=
                (congrArg (fun x => CEBCat.tgt1 (CEBCat.src2 x)) hp1).trans (congrArg (fun x => CEBCat.src1 (CEBCat.src2 x)) hp2).symm
              exact (Z.proj.map2_hcomp _ _ hβu hP).trans (hcomp_congr hp1 hp2 hP rfl) }
    refine ⟨H, ⟨?_, ?_⟩, ?_⟩
    · apply Slice2Hom.ext; apply Strict2Functor.ext
      · intro x; cases x <;> rfl
      · intro f; cases f <;> rfl
      · intro α; cases α
        · exact (M1.functor.map2_id .id0).symm
        · exact (M1.functor.map2_id .id1).symm
        · exact hM1arr2.symm
    · apply Slice2Hom.ext; apply Strict2Functor.ext
      · intro x; cases x; exact hO1; rfl
      · intro f; cases f; exact hId1; rfl; rfl; rfl
      · intro α; cases α
        · exact (M1.functor.map2_id .id1).symm.trans hId2_1
        · exact (M2.functor.map2_id .id1).symm
        · exact hM2f0_2.symm
        · exact hM2f1_2.symm
        · rfl
    · intro H' ⟨hH1, hH2⟩
      apply Slice2Hom.ext; apply Strict2Functor.ext
      · intro x; cases x
        · exact congrArg (fun F : Slice2Hom (G1Slice (B := CEBCat.{u}) .u) Z => F.functor.mapObj G1Obj.o0) hH1
        · exact congrArg (fun F : Slice2Hom (G1Slice (B := CEBCat.{u}) .u) Z => F.functor.mapObj G1Obj.o1) hH1
        · exact congrArg (fun F : Slice2Hom (G2Slice (B := CEBCat.{u}) .beta) Z => F.functor.mapObj G1Obj.o1) hH2
      · intro f; cases f
        · exact congrArg (fun F : Slice2Hom (G1Slice (B := CEBCat.{u}) .u) Z => F.functor.map1 G1Cell1.id0) hH1
        · exact congrArg (fun F : Slice2Hom (G1Slice (B := CEBCat.{u}) .u) Z => F.functor.map1 G1Cell1.id1) hH1
        · exact congrArg (fun F : Slice2Hom (G2Slice (B := CEBCat.{u}) .beta) Z => F.functor.map1 G2Cell1.id1) hH2
        · exact congrArg (fun F : Slice2Hom (G1Slice (B := CEBCat.{u}) .u) Z => F.functor.map1 G1Cell1.arr) hH1
        · exact congrArg (fun F : Slice2Hom (G2Slice (B := CEBCat.{u}) .beta) Z => F.functor.map1 G2Cell1.f0) hH2
        · exact congrArg (fun F : Slice2Hom (G2Slice (B := CEBCat.{u}) .beta) Z => F.functor.map1 G2Cell1.f1) hH2
        · have h1 := congrArg (fun F : Slice2Hom (G1Slice (B := CEBCat.{u}) .u) Z => F.functor.map1 G1Cell1.arr) hH1
          have h2 := congrArg (fun F : Slice2Hom (G2Slice (B := CEBCat.{u}) .beta) Z => F.functor.map1 G2Cell1.f0) hH2
          have hc : Z.dom.tgt1 (H'.functor.map1 .u) = Z.dom.src1 (H'.functor.map1 .v0) :=
            (congrArg Z.dom.tgt1 h1).trans (huv0.trans (congrArg Z.dom.src1 h2).symm)
          exact (H'.functor.map1_comp .u .v0 rfl hc).trans (comp1_congr h1 h2 hc huv0)
        · have h1 := congrArg (fun F : Slice2Hom (G1Slice (B := CEBCat.{u}) .u) Z => F.functor.map1 G1Cell1.arr) hH1
          have h2 := congrArg (fun F : Slice2Hom (G2Slice (B := CEBCat.{u}) .beta) Z => F.functor.map1 G2Cell1.f1) hH2
          have hc : Z.dom.tgt1 (H'.functor.map1 .u) = Z.dom.src1 (H'.functor.map1 .v1) :=
            (congrArg Z.dom.tgt1 h1).trans (huv1.trans (congrArg Z.dom.src1 h2).symm)
          exact (H'.functor.map1_comp .u .v1 rfl hc).trans (comp1_congr h1 h2 hc huv1)
      · intro α; cases α with
        | id f =>
          have hf : H'.functor.map1 f = m1 f := by
            cases f
            · exact congrArg (fun F : Slice2Hom (G1Slice (B := CEBCat.{u}) .u) Z => F.functor.map1 G1Cell1.id0) hH1
            · exact congrArg (fun F : Slice2Hom (G1Slice (B := CEBCat.{u}) .u) Z => F.functor.map1 G1Cell1.id1) hH1
            · exact congrArg (fun F : Slice2Hom (G2Slice (B := CEBCat.{u}) .beta) Z => F.functor.map1 G2Cell1.id1) hH2
            · exact congrArg (fun F : Slice2Hom (G1Slice (B := CEBCat.{u}) .u) Z => F.functor.map1 G1Cell1.arr) hH1
            · exact congrArg (fun F : Slice2Hom (G2Slice (B := CEBCat.{u}) .beta) Z => F.functor.map1 G2Cell1.f0) hH2
            · exact congrArg (fun F : Slice2Hom (G2Slice (B := CEBCat.{u}) .beta) Z => F.functor.map1 G2Cell1.f1) hH2
            · have h1 := congrArg (fun F : Slice2Hom (G1Slice (B := CEBCat.{u}) .u) Z => F.functor.map1 G1Cell1.arr) hH1
              have h2 := congrArg (fun F : Slice2Hom (G2Slice (B := CEBCat.{u}) .beta) Z => F.functor.map1 G2Cell1.f0) hH2
              have hc : Z.dom.tgt1 (H'.functor.map1 .u) = Z.dom.src1 (H'.functor.map1 .v0) := (congrArg Z.dom.tgt1 h1).trans (huv0.trans (congrArg Z.dom.src1 h2).symm)
              exact (H'.functor.map1_comp .u .v0 rfl hc).trans (comp1_congr h1 h2 hc huv0)
            · have h1 := congrArg (fun F : Slice2Hom (G1Slice (B := CEBCat.{u}) .u) Z => F.functor.map1 G1Cell1.arr) hH1
              have h2 := congrArg (fun F : Slice2Hom (G2Slice (B := CEBCat.{u}) .beta) Z => F.functor.map1 G2Cell1.f1) hH2
              have hc : Z.dom.tgt1 (H'.functor.map1 .u) = Z.dom.src1 (H'.functor.map1 .v1) := (congrArg Z.dom.tgt1 h1).trans (huv1.trans (congrArg Z.dom.src1 h2).symm)
              exact (H'.functor.map1_comp .u .v1 rfl hc).trans (comp1_congr h1 h2 hc huv1)
          exact (H'.functor.map2_id f).trans (congrArg Z.dom.id2 hf)
        | beta => exact congrArg (fun F : Slice2Hom (G2Slice (B := CEBCat.{u}) .beta) Z => F.functor.map2 G2Cell2.c01) hH2
        | beta_u =>
          have h1 := congrArg (fun F : Slice2Hom (G1Slice (B := CEBCat.{u}) .u) Z => F.functor.map2 G1Cell1.arr) hH1
          have h2 := congrArg (fun F : Slice2Hom (G2Slice (B := CEBCat.{u}) .beta) Z => F.functor.map2 G2Cell2.c01) hH2
          have hc : Z.dom.tgt1 (Z.dom.src2 (H'.functor.map2 (.id .u))) =
              Z.dom.src1 (Z.dom.src2 (H'.functor.map2 .beta)) :=
            (congrArg (fun x => Z.dom.tgt1 (Z.dom.src2 x)) h1).trans (hβu.trans (congrArg (fun x => Z.dom.src1 (Z.dom.src2 x)) h2).symm)
          exact (H'.functor.map2_hcomp (.id .u) .beta rfl hc).trans (hcomp_congr h1 h2 hc hβu)

/-- `CEP` is NOT exponentiable (it fails to preserve the pushout `CEBCat = G1 ∪_{G0} G2`). -/
theorem CEP_not_exponentiable : ¬ IsExponentiable2 CEP.{u} := by
  intro hExp
  let Q : Slice2Obj CEECat.{u} := ⟨CEBCat.{u}, CEIncl.{u}⟩
  let m1 : Slice2Hom (pullback2Obj CEP.{u} (G1Slice (B := CEBCat.{u}) .u)) Q :=
    { functor :=
        { mapObj := fun x => x.1.1
          map1 := fun p => p.1.1
          map2 := fun α => CEP_map2 α.1.1
          map1_src := fun _ => rfl
          map1_tgt := fun _ => rfl
          map1_id := fun _ => rfl
          map1_comp := fun _ _ _ _ => rfl
          map2_src := fun α => CEP.map2_src α.1.1
          map2_tgt := fun α => CEP.map2_tgt α.1.1
          map2_id := fun _ => rfl
          map2_vcomp := fun α β h h' => CEP.map2_vcomp α.1.1 β.1.1 (congrArg (fun p => p.1.1) h) h'
          map2_hcomp := fun α β h h' => CEP.map2_hcomp α.1.1 β.1.1 (congrArg (fun x => x.1.1) h) h' }
      comm := by
        apply Strict2Functor.ext
        · intro _; rfl
        · intro _; rfl
        · rintro ⟨⟨a, g⟩, ha⟩
          cases a with
          | base b => rfl
          | beta_u_extra => cases g <;> cases ha }
  let m2 : Slice2Hom (pullback2Obj CEP.{u} (G2Slice (B := CEBCat.{u}) .beta)) Q :=
    { functor :=
        { mapObj := fun x => x.1.1
          map1 := fun p => p.1.1
          map2 := fun α => CEP_map2 α.1.1
          map1_src := fun _ => rfl
          map1_tgt := fun _ => rfl
          map1_id := fun _ => rfl
          map1_comp := fun _ _ _ _ => rfl
          map2_src := fun α => CEP.map2_src α.1.1
          map2_tgt := fun α => CEP.map2_tgt α.1.1
          map2_id := fun _ => rfl
          map2_vcomp := fun α β h h' => CEP.map2_vcomp α.1.1 β.1.1 (congrArg (fun p => p.1.1) h) h'
          map2_hcomp := fun α β h h' => CEP.map2_hcomp α.1.1 β.1.1 (congrArg (fun x => x.1.1) h) h' }
      comm := by
        apply Strict2Functor.ext
        · intro _; rfl
        · intro _; rfl
        · rintro ⟨⟨a, g⟩, ha⟩
          cases a with
          | base b => rfl
          | beta_u_extra => cases g <;> cases ha }
  have hCompat : compSlice2Hom (pullback2Map CEP.{u} CE_j1.{u}) m1 =
      compSlice2Hom (pullback2Map CEP.{u} CE_j2.{u}) m2 := by
    apply Slice2Hom.ext; apply Strict2Functor.ext <;> intro _ <;> rfl
  rcases pushout_exists_of_exponentiable hExp CE_j1.{u} CE_j2.{u} CE_i1.{u} CE_i2.{u}
      (fun R H1 H2 h => let ⟨H, hH, _⟩ := CE_pushout.{u}.2 R H1 H2 h; ⟨H, hH⟩) Q m1 m2 hCompat with ⟨G, _, _⟩
  let xExtra : (Pullback2Cat CEP.{u} (id2Fun CEBCat.{u})).Cell2 := ⟨(.beta_u_extra, .beta_u), rfl⟩
  have hEq : CEECell2.base (G.functor.map2 xExtra) = CEECell2.beta_u_extra :=
    congrArg (fun F : Strict2Functor (Pullback2Cat CEP.{u} (id2Fun CEBCat.{u})) CEECat.{u} => F.map2 xExtra) G.comm
  exact CEECell2.noConfusion hEq

/-- Part 3: There exists a strict 2-functor satisfying both `IsConduche1` and `IsLocalConduche2` that is not exponentiable. -/
theorem counterexample_not_exponentiable :
    ∃ (E B : Strict2Cat.{u}) (P : Strict2Functor E B),
      IsConduche1 P ∧ IsLocalConduche2 P ∧ ¬ IsExponentiable2 P :=
  ⟨CEECat.{u}, CEBCat.{u}, CEP.{u}, CEP_conduche1, CEP_localConduche2, CEP_not_exponentiable⟩

section Part4

variable {C D : SmallCat.{u}} (F : SmallFunctor C D) (Q : Slice2Obj (disc2Cat C))

/-- An object of `Π_{disc2Functor F}(Q)` over `d : D.Obj`: a functor from the fiber `F⁻¹(d)`
to the 1-category of `Q.dom` lifting the inclusion `F⁻¹(d) ↪ C`. -/
structure DiscPiObj where
  d : D.Obj
  obj : ∀ c : C.Obj, F.mapObj c = d → Q.dom.Obj
  obj_proj : ∀ c hc, Q.proj.mapObj (obj c hc) = c
  mor : ∀ m : C.Mor, F.mapMor m = D.id d → Q.dom.Cell1
  mor_proj : ∀ m hm, Q.proj.map1 (mor m hm) = m
  mor_src : ∀ m hm, Q.dom.src1 (mor m hm) =
    obj (C.src m) ((F.mapMor_src m).symm.trans ((congrArg D.src hm).trans (D.src_id d)))
  mor_tgt : ∀ m hm, Q.dom.tgt1 (mor m hm) =
    obj (C.tgt m) ((F.mapMor_tgt m).symm.trans ((congrArg D.tgt hm).trans (D.tgt_id d)))
  mor_id : ∀ c hc, mor (C.id c) ((F.mapMor_id c).trans (congrArg D.id hc)) = Q.dom.id1 (obj c hc)
  mor_comp : ∀ m1 m2 h12 hm1 hm2 h12' hX,
    mor (C.comp m1 m2 h12) h12' = Q.dom.comp1 (mor m1 hm1) (mor m2 hm2) hX

theorem DiscPiObj.ext {x y : DiscPiObj F Q}
    (hd : x.d = y.d)
    (hObj : ∀ c hc1 hc2, x.obj c hc1 = y.obj c hc2)
    (hMor : ∀ m hm1 hm2, x.mor m hm1 = y.mor m hm2) : x = y := by
  cases x; cases y; dsimp at hd; subst hd
  have h1 : _ = _ := funext fun c => funext fun hc => hObj c hc hc
  have h2 : _ = _ := funext fun m => funext fun hm => hMor m hm hm
  subst h1; subst h2; rfl

/-- A 1-cell of `Π_{disc2Functor F}(Q)` over `u : D.Mor` from `s` to `t`. -/
structure DiscPiCell1 where
  u : D.Mor
  s : DiscPiObj F Q
  t : DiscPiObj F Q
  s_d : s.d = D.src u
  t_d : t.d = D.tgt u
  η : ∀ f : C.Mor, F.mapMor f = u → Q.dom.Cell1
  η_proj : ∀ f hf, Q.proj.map1 (η f hf) = f
  η_src : ∀ f hf, Q.dom.src1 (η f hf) =
    s.obj (C.src f) ((F.mapMor_src f).symm.trans ((congrArg D.src hf).trans s_d.symm))
  η_tgt : ∀ f hf, Q.dom.tgt1 (η f hf) =
    t.obj (C.tgt f) ((F.mapMor_tgt f).symm.trans ((congrArg D.tgt hf).trans t_d.symm))
  η_pre : ∀ m f hmf hm hf hcomp hX,
    η (C.comp m f hmf) hcomp = Q.dom.comp1 (s.mor m hm) (η f hf) hX
  η_post : ∀ f n hfn hf hn hcomp hX,
    η (C.comp f n hfn) hcomp = Q.dom.comp1 (η f hf) (t.mor n hn) hX

theorem DiscPiCell1.ext {p q : DiscPiCell1 F Q}
    (hu : p.u = q.u) (hs : p.s = q.s) (ht : p.t = q.t)
    (hη : ∀ f hf1 hf2, p.η f hf1 = q.η f hf2) : p = q := by
  cases p; cases q; dsimp at hu hs ht; subst hu; subst hs; subst ht
  have h1 : _ = _ := funext fun f => funext fun hf => hη f hf hf
  subst h1; rfl

/-- A 2-cell of `Π_{disc2Functor F}(Q)` over `u : D.Mor` from `s1` to `t1`. -/
structure DiscPiCell2 where
  u : D.Mor
  s1 : DiscPiCell1 F Q
  t1 : DiscPiCell1 F Q
  s1_u : s1.u = u
  t1_u : t1.u = u
  s1_s : s1.s = t1.s
  s1_t : s1.t = t1.t
  Φ : ∀ f : C.Mor, F.mapMor f = u → Q.dom.Cell2
  Φ_proj : ∀ f hf, Q.proj.map2 (Φ f hf) = f
  Φ_src : ∀ f hf, Q.dom.src2 (Φ f hf) = s1.η f (hf.trans s1_u.symm)
  Φ_tgt : ∀ f hf, Q.dom.tgt2 (Φ f hf) = t1.η f (hf.trans t1_u.symm)
  Φ_pre : ∀ m f hmf hm hf hcomp hX,
    Φ (C.comp m f hmf) hcomp = Q.dom.hcomp (Q.dom.id2 (s1.s.mor m hm)) (Φ f hf) hX
  Φ_post : ∀ f n hfn hf hn hcomp hX,
    Φ (C.comp f n hfn) hcomp = Q.dom.hcomp (Φ f hf) (Q.dom.id2 (s1.t.mor n hn)) hX

theorem DiscPiCell2.ext {A B : DiscPiCell2 F Q}
    (hu : A.u = B.u) (hs : A.s1 = B.s1) (ht : A.t1 = B.t1)
    (hΦ : ∀ f hf1 hf2, A.Φ f hf1 = B.Φ f hf2) : A = B := by
  cases A; cases B; dsimp at hu hs ht; subst hu; subst hs; subst ht
  have h1 : _ = _ := funext fun f => funext fun hf => hΦ f hf hf
  subst h1; rfl


theorem discPiObj_obj_congr {x y : DiscPiObj F Q} {c1 c2 : C.Obj}
    (hxy : x = y) (hc : c1 = c2) (h1 : F.mapObj c1 = x.d) (h2 : F.mapObj c2 = y.d) :
    x.obj c1 h1 = y.obj c2 h2 := by
  subst hxy; subst hc; rfl

theorem discPiObj_mor_congr {x y : DiscPiObj F Q} {m1 m2 : C.Mor}
    (hxy : x = y) (hm : m1 = m2) (h1 : F.mapMor m1 = D.id x.d) (h2 : F.mapMor m2 = D.id y.d) :
    x.mor m1 h1 = y.mor m2 h2 := by
  subst hxy; subst hm; rfl

theorem discPiCell1_η_congr {p q : DiscPiCell1 F Q} {f1 f2 : C.Mor}
    (hpq : p = q) (hf : f1 = f2) (h1 : F.mapMor f1 = p.u) (h2 : F.mapMor f2 = q.u) :
    p.η f1 h1 = q.η f2 h2 := by
  subst hpq; subst hf; rfl

theorem discPiCell2_Φ_congr {A B : DiscPiCell2 F Q} {f1 f2 : C.Mor}
    (hAB : A = B) (hf : f1 = f2) (h1 : F.mapMor f1 = A.u) (h2 : F.mapMor f2 = B.u) :
    A.Φ f1 h1 = B.Φ f2 h2 := by
  subst hAB; subst hf; rfl

/-- Identity 1-cell in `Π_{disc2Functor F}(Q)`. -/
def discPiId1 (x : DiscPiObj F Q) : DiscPiCell1 F Q where
  u := D.id x.d
  s := x
  t := x
  s_d := (D.src_id x.d).symm
  t_d := (D.tgt_id x.d).symm
  η := x.mor
  η_proj := x.mor_proj
  η_src m hm := x.mor_src m hm
  η_tgt m hm := x.mor_tgt m hm
  η_pre m f hmf hm hf hcomp hX := x.mor_comp m f hmf hm hf hcomp hX
  η_post f n hfn hf hn hcomp hX := x.mor_comp f n hfn hf hn hcomp hX

/-- Independence of 1-cell composition from the chosen Conduché factorization. -/
theorem discPiComp1_indep (hC : IsConduche1 (disc2Functor F))
    (p q : DiscPiCell1 F Q) (hpq : p.t = q.s)
    {w : C.Mor} (huv : D.tgt p.u = D.src q.u)
    (hw : F.mapMor w = D.comp p.u q.u huv)
    (F1 F2 : Fact1 (disc2Functor F) w p.u q.u) :
    Q.dom.comp1 (p.η F1.f F1.map_f) (q.η F1.g F1.map_g)
      ((p.η_tgt F1.f F1.map_f).trans
        ((discPiObj_obj_congr F Q hpq F1.comp_ok _ _).trans (q.η_src F1.g F1.map_g).symm)) =
    Q.dom.comp1 (p.η F2.f F2.map_f) (q.η F2.g F2.map_g)
      ((p.η_tgt F2.f F2.map_f).trans
        ((discPiObj_obj_congr F Q hpq F2.comp_ok _ _).trans (q.η_src F2.g F2.map_g).symm)) := by
  have hConn := (hC w p.u q.u huv hw).2 F1 F2
  induction hConn with
  | rel A B hStep =>
    rcases hStep with ⟨m, hfm, hmg, hm, hF2f, hF1g⟩
    have hm_t : F.mapMor m = D.id p.t.d := hm.trans (congrArg D.id p.t_d.symm)
    have hm_s : F.mapMor m = D.id q.s.d := hm.trans (congrArg D.id (huv.trans q.s_d.symm))
    have hptm : p.t.mor m hm_t = q.s.mor m hm_s := discPiObj_mor_congr F Q hpq rfl hm_t hm_s
    have hA : Q.dom.tgt1 (p.η A.f A.map_f) = Q.dom.src1 (p.t.mor m hm_t) :=
      (p.η_tgt A.f A.map_f).trans ((discPiObj_obj_congr F Q rfl hfm _ _).trans (p.t.mor_src m hm_t).symm)
    have hB : Q.dom.tgt1 (q.s.mor m hm_s) = Q.dom.src1 (q.η B.g B.map_g) :=
      (q.s.mor_tgt m hm_s).trans ((discPiObj_obj_congr F Q rfl hmg _ _).trans (q.η_src B.g B.map_g).symm)
    have hPost := p.η_post A.f m hfm A.map_f hm_t ((congrArg F.mapMor hF2f).trans B.map_f) hA
    have hPre := q.η_pre m B.g hmg hm_s B.map_g ((congrArg F.mapMor hF1g).trans A.map_g) hB
    have hBf : p.η B.f B.map_f = Q.dom.comp1 (p.η A.f A.map_f) (p.t.mor m hm_t) hA :=
      (discPiCell1_η_congr F Q rfl hF2f.symm _ _).trans hPost
    have hAg : q.η A.g A.map_g = Q.dom.comp1 (q.s.mor m hm_s) (q.η B.g B.map_g) hB :=
      (discPiCell1_η_congr F Q rfl hF1g.symm _ _).trans hPre
    have hA_qs : Q.dom.tgt1 (p.η A.f A.map_f) = Q.dom.src1 (q.s.mor m hm_s) := by
      rw [← hptm]; exact hA
    have hcomp_ok1 : Q.dom.tgt1 (Q.dom.comp1 (p.η A.f A.map_f) (q.s.mor m hm_s) hA_qs) =
        Q.dom.src1 (q.η B.g B.map_g) := by
      rw [Q.dom.tgt1_comp]; exact hB
    have hcomp_ok2 : Q.dom.tgt1 (p.η A.f A.map_f) =
        Q.dom.src1 (Q.dom.comp1 (q.s.mor m hm_s) (q.η B.g B.map_g) hB) := by
      rw [Q.dom.src1_comp]; exact hA_qs
    calc Q.dom.comp1 (p.η A.f A.map_f) (q.η A.g A.map_g) _
        = Q.dom.comp1 (p.η A.f A.map_f) (Q.dom.comp1 (q.s.mor m hm_s) (q.η B.g B.map_g) hB) hcomp_ok2 :=
          comp1_congr rfl hAg _ _
      _ = Q.dom.comp1 (Q.dom.comp1 (p.η A.f A.map_f) (q.s.mor m hm_s) hA_qs) (q.η B.g B.map_g) hcomp_ok1 :=
          (Q.dom.comp1_assoc _ _ _ hA_qs hcomp_ok1 hB hcomp_ok2).symm
      _ = Q.dom.comp1 (p.η B.f B.map_f) (q.η B.g B.map_g) _ :=
          comp1_congr (comp1_congr rfl hptm.symm hA_qs hA |>.trans hBf.symm) rfl _ _
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Composition of 1-cells in `Π_{disc2Functor F}(Q)`. -/
noncomputable def discPiComp1 (hC : IsConduche1 (disc2Functor F))
    (p q : DiscPiCell1 F Q) (hpq : p.t = q.s) : DiscPiCell1 F Q :=
  have huv : D.tgt p.u = D.src q.u := p.t_d.symm.trans ((congrArg DiscPiObj.d hpq).trans q.s_d)
  { u := D.comp p.u q.u huv
    s := p.s
    t := q.t
    s_d := p.s_d.trans (D.src_comp p.u q.u huv).symm
    t_d := q.t_d.trans (D.tgt_comp p.u q.u huv).symm
    η := fun w hw =>
      let F0 := Classical.choice (hC w p.u q.u huv hw).1
      Q.dom.comp1 (p.η F0.f F0.map_f) (q.η F0.g F0.map_g)
        ((p.η_tgt F0.f F0.map_f).trans
          ((discPiObj_obj_congr F Q hpq F0.comp_ok _ _).trans (q.η_src F0.g F0.map_g).symm))
    η_proj := fun w hw => by
      let F0 := Classical.choice (hC w p.u q.u huv hw).1
      refine (Q.proj.map1_comp _ _ _ ((congrArg C.tgt (p.η_proj F0.f F0.map_f)).trans (F0.comp_ok.trans (congrArg C.src (q.η_proj F0.g F0.map_g)).symm))).trans ?_
      exact (comp1_congr (p.η_proj F0.f F0.map_f) (q.η_proj F0.g F0.map_g) _ F0.comp_ok).trans F0.eq_w
    η_src := fun w hw => by
      let F0 := Classical.choice (hC w p.u q.u huv hw).1
      exact (Q.dom.src1_comp _ _ _).trans ((p.η_src F0.f F0.map_f).trans
        (discPiObj_obj_congr F Q rfl ((C.src_comp F0.f F0.g F0.comp_ok).symm.trans (congrArg C.src F0.eq_w)) _ _))
    η_tgt := fun w hw => by
      let F0 := Classical.choice (hC w p.u q.u huv hw).1
      exact (Q.dom.tgt1_comp _ _ _).trans ((q.η_tgt F0.g F0.map_g).trans
        (discPiObj_obj_congr F Q rfl ((C.tgt_comp F0.f F0.g F0.comp_ok).symm.trans (congrArg C.tgt F0.eq_w)) _ _))
    η_pre := fun m w hmw hm hw hcomp hX => by
      let F0 := Classical.choice (hC w p.u q.u huv hw).1
      have hmf : C.tgt m = C.src F0.f :=
        hmw.trans ((congrArg C.src F0.eq_w).symm.trans (C.src_comp F0.f F0.g F0.comp_ok))
      have hcomp_ok : C.tgt (C.comp m F0.f hmf) = C.src F0.g :=
        (C.tgt_comp m F0.f hmf).trans F0.comp_ok
      have hm_ps : F.mapMor m = D.id p.s.d := hm
      have hFmf : F.mapMor (C.comp m F0.f hmf) = p.u :=
        (F.mapMor_comp m F0.f hmf ((congrArg D.tgt hm_ps).trans ((D.tgt_id p.s.d).trans (p.s_d.trans (congrArg D.src F0.map_f).symm)))).trans
          ((comp1_congr (C := disc2Cat D) (hm_ps.trans (congrArg D.id p.s_d)) F0.map_f _ (D.tgt_id _)).trans (D.id_comp p.u (D.tgt_id _)))
      let F1 : Fact1 (disc2Functor F) (C.comp m w hmw) p.u q.u :=
        ⟨C.comp m F0.f hmf, F0.g, hcomp_ok,
          (C.comp_assoc m F0.f F0.g hmf hcomp_ok F0.comp_ok (hmf.trans (C.src_comp F0.f F0.g F0.comp_ok).symm)).trans
            (comp1_congr (C := disc2Cat C) rfl F0.eq_w _ hmw),
          hFmf, F0.map_g⟩
      have hInd := discPiComp1_indep F Q hC p q hpq huv hcomp
        (Classical.choice (hC (C.comp m w hmw) p.u q.u huv hcomp).1) F1
      have hA : Q.dom.tgt1 (p.s.mor m hm_ps) = Q.dom.src1 (p.η F0.f F0.map_f) :=
        (p.s.mor_tgt m hm_ps).trans ((discPiObj_obj_congr F Q rfl hmf _ _).trans (p.η_src F0.f F0.map_f).symm)
      have hPre := p.η_pre m F0.f hmf hm_ps F0.map_f hFmf hA
      have hMid : Q.dom.tgt1 (p.η F0.f F0.map_f) = Q.dom.src1 (q.η F0.g F0.map_g) :=
        (p.η_tgt F0.f F0.map_f).trans
          ((discPiObj_obj_congr F Q hpq F0.comp_ok _ _).trans (q.η_src F0.g F0.map_g).symm)
      have hMid2 : Q.dom.tgt1 (Q.dom.comp1 (p.s.mor m hm_ps) (p.η F0.f F0.map_f) hA) = Q.dom.src1 (q.η F0.g F0.map_g) :=
        (Q.dom.tgt1_comp _ _ hA).trans hMid
      exact hInd.trans ((comp1_congr hPre rfl _ hMid2).trans (Q.dom.comp1_assoc _ _ _ hA hMid2 hMid hX))
    η_post := fun w n hwn hw hn hcomp hX => by
      let F0 := Classical.choice (hC w p.u q.u huv hw).1
      have hgn : C.tgt F0.g = C.src n :=
        ((C.tgt_comp F0.f F0.g F0.comp_ok).symm.trans (congrArg C.tgt F0.eq_w)).trans hwn
      have hcomp_ok : C.tgt F0.f = C.src (C.comp F0.g n hgn) :=
        F0.comp_ok.trans (C.src_comp F0.g n hgn).symm
      have hn_qt : F.mapMor n = D.id q.t.d := hn
      have hFgn : F.mapMor (C.comp F0.g n hgn) = q.u :=
        (F.mapMor_comp F0.g n hgn ((congrArg D.tgt F0.map_g).trans (q.t_d.symm.trans ((D.src_id q.t.d).symm.trans (congrArg D.src hn_qt).symm)))).trans
          ((comp1_congr (C := disc2Cat D) F0.map_g (hn_qt.trans (congrArg D.id q.t_d)) _ (D.src_id _).symm).trans (D.comp_id q.u (D.src_id _).symm))
      let F1 : Fact1 (disc2Functor F) (C.comp w n hwn) p.u q.u :=
        ⟨F0.f, C.comp F0.g n hgn, hcomp_ok,
          (C.comp_assoc F0.f F0.g n F0.comp_ok ((C.tgt_comp F0.f F0.g F0.comp_ok).trans hgn) hgn hcomp_ok).symm.trans
            (comp1_congr (C := disc2Cat C) F0.eq_w rfl _ hwn),
          F0.map_f, hFgn⟩
      have hInd := discPiComp1_indep F Q hC p q hpq huv hcomp
        (Classical.choice (hC (C.comp w n hwn) p.u q.u huv hcomp).1) F1
      have hB : Q.dom.tgt1 (q.η F0.g F0.map_g) = Q.dom.src1 (q.t.mor n hn_qt) :=
        (q.η_tgt F0.g F0.map_g).trans ((discPiObj_obj_congr F Q rfl hgn _ _).trans (q.t.mor_src n hn_qt).symm)
      have hPost := q.η_post F0.g n hgn F0.map_g hn_qt hFgn hB
      have hMid : Q.dom.tgt1 (p.η F0.f F0.map_f) = Q.dom.src1 (q.η F0.g F0.map_g) :=
        (p.η_tgt F0.f F0.map_f).trans
          ((discPiObj_obj_congr F Q hpq F0.comp_ok _ _).trans (q.η_src F0.g F0.map_g).symm)
      have hMid2 : Q.dom.tgt1 (p.η F0.f F0.map_f) = Q.dom.src1 (Q.dom.comp1 (q.η F0.g F0.map_g) (q.t.mor n hn_qt) hB) :=
        hMid.trans (Q.dom.src1_comp _ _ hB).symm
      exact hInd.trans ((comp1_congr rfl hPost _ hMid2).trans (Q.dom.comp1_assoc _ _ _ hMid hX hB hMid2).symm) }

/-- Evaluation of `discPiComp1` at any factorization `F1`. -/
theorem discPiComp1_eval (hC : IsConduche1 (disc2Functor F))
    (p q : DiscPiCell1 F Q) (hpq : p.t = q.s)
    {w : C.Mor} (hw : F.mapMor w = (discPiComp1 F Q hC p q hpq).u)
    (F1 : Fact1 (disc2Functor F) w p.u q.u) :
    (discPiComp1 F Q hC p q hpq).η w hw =
      Q.dom.comp1 (p.η F1.f F1.map_f) (q.η F1.g F1.map_g)
        ((p.η_tgt F1.f F1.map_f).trans
          ((discPiObj_obj_congr F Q hpq F1.comp_ok _ _).trans (q.η_src F1.g F1.map_g).symm)) :=
  discPiComp1_indep F Q hC p q hpq _ hw _ F1

/-- Identity 2-cell in `Π_{disc2Functor F}(Q)`. -/
def discPiId2 (p : DiscPiCell1 F Q) : DiscPiCell2 F Q where
  u := p.u
  s1 := p
  t1 := p
  s1_u := rfl
  t1_u := rfl
  s1_s := rfl
  s1_t := rfl
  Φ f hf := Q.dom.id2 (p.η f hf)
  Φ_proj f hf := (Q.proj.map2_id (p.η f hf)).trans (p.η_proj f hf)
  Φ_src f hf := Q.dom.src2_id (p.η f hf)
  Φ_tgt f hf := Q.dom.tgt2_id (p.η f hf)
  Φ_pre m f hmf hm hf hcomp hX :=
    let h1 : Q.dom.tgt1 (p.s.mor m hm) = Q.dom.src1 (p.η f hf) :=
      (congrArg Q.dom.tgt1 (Q.dom.src2_id _)).symm.trans (hX.trans (congrArg Q.dom.src1 (Q.dom.src2_id _)))
    (congrArg Q.dom.id2 (p.η_pre m f hmf hm hf hcomp h1)).trans
      (Q.dom.hcomp_id2 (p.s.mor m hm) (p.η f hf) hX h1).symm
  Φ_post f n hfn hf hn hcomp hX :=
    let h1 : Q.dom.tgt1 (p.η f hf) = Q.dom.src1 (p.t.mor n hn) :=
      (congrArg Q.dom.tgt1 (Q.dom.src2_id _)).symm.trans (hX.trans (congrArg Q.dom.src1 (Q.dom.src2_id _)))
    (congrArg Q.dom.id2 (p.η_post f n hfn hf hn hcomp h1)).trans
      (Q.dom.hcomp_id2 (p.η f hf) (p.t.mor n hn) hX h1).symm

/-- Vertical composition of 2-cells in `Π_{disc2Functor F}(Q)`. -/
def discPiVcomp (A B : DiscPiCell2 F Q) (hAB : A.t1 = B.s1) : DiscPiCell2 F Q :=
  have huEq : A.u = B.u := A.t1_u.symm.trans ((congrArg DiscPiCell1.u hAB).trans B.s1_u)
  { u := A.u
    s1 := A.s1
    t1 := B.t1
    s1_u := A.s1_u
    t1_u := B.t1_u.trans huEq.symm
    s1_s := A.s1_s.trans ((congrArg DiscPiCell1.s hAB).trans B.s1_s)
    s1_t := A.s1_t.trans ((congrArg DiscPiCell1.t hAB).trans B.s1_t)
    Φ := fun f hf =>
      Q.dom.vcomp (A.Φ f hf) (B.Φ f (hf.trans huEq))
        ((A.Φ_tgt f hf).trans ((discPiCell1_η_congr F Q hAB rfl _ _).trans (B.Φ_src f _).symm))
    Φ_proj := fun f hf =>
      (Q.proj.map2_vcomp (A.Φ f hf) (B.Φ f (hf.trans huEq)) _
        ((A.Φ_proj f hf).trans (B.Φ_proj f (hf.trans huEq)).symm)).trans (A.Φ_proj f hf)
    Φ_src := fun f hf => (Q.dom.src2_vcomp _ _ _).trans (A.Φ_src f hf)
    Φ_tgt := fun f hf => (Q.dom.tgt2_vcomp _ _ _).trans (B.Φ_tgt f _)
    Φ_pre := fun m f hmf hm hf hcomp hX => by
      have hm_B : F.mapMor m = D.id B.s1.s.d := hm.trans (congrArg (fun x : DiscPiObj F Q => D.id x.d) (A.s1_s.trans (congrArg DiscPiCell1.s hAB)))
      have hmor : A.s1.s.mor m hm = B.s1.s.mor m hm_B :=
        discPiObj_mor_congr F Q (A.s1_s.trans (congrArg DiscPiCell1.s hAB)) rfl hm hm_B
      have hABf : Q.dom.tgt2 (A.Φ f hf) = Q.dom.src2 (B.Φ f (hf.trans huEq)) :=
        (A.Φ_tgt f hf).trans ((discPiCell1_η_congr F Q hAB rfl _ _).trans (B.Φ_src f (hf.trans huEq)).symm)
      have hXA : Q.dom.tgt1 (Q.dom.src2 (Q.dom.id2 (A.s1.s.mor m hm))) = Q.dom.src1 (Q.dom.src2 (A.Φ f hf)) :=
        hX.trans (congrArg Q.dom.src1 (Q.dom.src2_vcomp (A.Φ f hf) (B.Φ f (hf.trans huEq)) hABf))
      have hXB_A : Q.dom.tgt1 (Q.dom.src2 (Q.dom.id2 (A.s1.s.mor m hm))) = Q.dom.src1 (Q.dom.src2 (B.Φ f (hf.trans huEq))) :=
        hXA.trans ((Q.dom.src1_src2_eq_tgt2 (A.Φ f hf)).trans (congrArg Q.dom.src1 hABf))
      have hXB : Q.dom.tgt1 (Q.dom.src2 (Q.dom.id2 (B.s1.s.mor m hm_B))) = Q.dom.src1 (Q.dom.src2 (B.Φ f (hf.trans huEq))) :=
        (congrArg (fun x => Q.dom.tgt1 (Q.dom.src2 (Q.dom.id2 x))) hmor.symm).trans hXB_A
      have hA_pre := A.Φ_pre m f hmf hm hf hcomp hXA
      have hB_pre := B.Φ_pre m f hmf hm_B (hf.trans huEq) (hcomp.trans huEq) hXB
      have hId_ok : Q.dom.tgt2 (Q.dom.id2 (A.s1.s.mor m hm)) = Q.dom.src2 (Q.dom.id2 (A.s1.s.mor m hm)) :=
        (Q.dom.tgt2_id _).trans (Q.dom.src2_id _).symm
      have hId : Q.dom.vcomp (Q.dom.id2 (A.s1.s.mor m hm)) (Q.dom.id2 (A.s1.s.mor m hm)) hId_ok = Q.dom.id2 (A.s1.s.mor m hm) :=
        (vcomp_congr (congrArg Q.dom.id2 (Q.dom.src2_id _).symm) rfl hId_ok (Q.dom.tgt2_id _)).trans
          (Q.dom.id2_vcomp (Q.dom.id2 (A.s1.s.mor m hm)) (Q.dom.tgt2_id _))
      have hIC_ok : Q.dom.tgt1 (Q.dom.src2 (Q.dom.vcomp (Q.dom.id2 (A.s1.s.mor m hm)) (Q.dom.id2 (A.s1.s.mor m hm)) hId_ok)) =
          Q.dom.src1 (Q.dom.src2 (Q.dom.vcomp (A.Φ f hf) (B.Φ f (hf.trans huEq)) hABf)) :=
        (congrArg (fun α => Q.dom.tgt1 (Q.dom.src2 α)) hId).trans hX
      have hTgt_ok : Q.dom.tgt1 (Q.dom.tgt2 (Q.dom.id2 (A.s1.s.mor m hm))) = Q.dom.src1 (Q.dom.tgt2 (A.Φ f hf)) :=
        (congrArg Q.dom.tgt1 hId_ok).trans (hXA.trans (Q.dom.src1_src2_eq_tgt2 (A.Φ f hf)))
      have hV_ok : Q.dom.tgt2 (Q.dom.hcomp (Q.dom.id2 (A.s1.s.mor m hm)) (A.Φ f hf) hXA) =
          Q.dom.src2 (Q.dom.hcomp (Q.dom.id2 (A.s1.s.mor m hm)) (B.Φ f (hf.trans huEq)) hXB_A) :=
        (Q.dom.tgt2_hcomp _ _ hXA hTgt_ok).trans
          ((comp1_congr hId_ok hABf hTgt_ok hXB_A).trans (Q.dom.src2_hcomp _ _ hXB_A).symm)
      have hIC := Q.dom.interchange
        (Q.dom.id2 (A.s1.s.mor m hm)) (Q.dom.id2 (A.s1.s.mor m hm))
        (A.Φ f hf) (B.Φ f (hf.trans huEq)) hId_ok hABf hIC_ok hXA hXB_A hV_ok
      exact (vcomp_congr hA_pre (hB_pre.trans (hcomp_congr (congrArg Q.dom.id2 hmor.symm) rfl hXB hXB_A)) _ hV_ok).trans
        (hIC.symm.trans (hcomp_congr hId rfl hIC_ok hX))
    Φ_post := fun f n hfn hf hn hcomp hX => by
      have hn_B : F.mapMor n = D.id B.s1.t.d := hn.trans (congrArg (fun x : DiscPiObj F Q => D.id x.d) (A.s1_t.trans (congrArg DiscPiCell1.t hAB)))
      have hmor : A.s1.t.mor n hn = B.s1.t.mor n hn_B :=
        discPiObj_mor_congr F Q (A.s1_t.trans (congrArg DiscPiCell1.t hAB)) rfl hn hn_B
      have hABf : Q.dom.tgt2 (A.Φ f hf) = Q.dom.src2 (B.Φ f (hf.trans huEq)) :=
        (A.Φ_tgt f hf).trans ((discPiCell1_η_congr F Q hAB rfl _ _).trans (B.Φ_src f (hf.trans huEq)).symm)
      have hXA : Q.dom.tgt1 (Q.dom.src2 (A.Φ f hf)) = Q.dom.src1 (Q.dom.src2 (Q.dom.id2 (A.s1.t.mor n hn))) :=
        (congrArg Q.dom.tgt1 (Q.dom.src2_vcomp (A.Φ f hf) (B.Φ f (hf.trans huEq)) hABf)).symm.trans hX
      have hXB_A : Q.dom.tgt1 (Q.dom.src2 (B.Φ f (hf.trans huEq))) = Q.dom.src1 (Q.dom.src2 (Q.dom.id2 (A.s1.t.mor n hn))) :=
        ((congrArg Q.dom.tgt1 hABf).symm.trans (Q.dom.tgt1_src2_eq_tgt2 (A.Φ f hf)).symm).trans hXA
      have hXB : Q.dom.tgt1 (Q.dom.src2 (B.Φ f (hf.trans huEq))) = Q.dom.src1 (Q.dom.src2 (Q.dom.id2 (B.s1.t.mor n hn_B))) :=
        hXB_A.trans (congrArg (fun x => Q.dom.src1 (Q.dom.src2 (Q.dom.id2 x))) hmor)
      have hA_post := A.Φ_post f n hfn hf hn hcomp hXA
      have hB_post := B.Φ_post f n hfn (hf.trans huEq) hn_B (hcomp.trans huEq) hXB
      have hId_ok : Q.dom.tgt2 (Q.dom.id2 (A.s1.t.mor n hn)) = Q.dom.src2 (Q.dom.id2 (A.s1.t.mor n hn)) :=
        (Q.dom.tgt2_id _).trans (Q.dom.src2_id _).symm
      have hId : Q.dom.vcomp (Q.dom.id2 (A.s1.t.mor n hn)) (Q.dom.id2 (A.s1.t.mor n hn)) hId_ok = Q.dom.id2 (A.s1.t.mor n hn) :=
        (vcomp_congr (congrArg Q.dom.id2 (Q.dom.src2_id _).symm) rfl hId_ok (Q.dom.tgt2_id _)).trans
          (Q.dom.id2_vcomp (Q.dom.id2 (A.s1.t.mor n hn)) (Q.dom.tgt2_id _))
      have hIC_ok : Q.dom.tgt1 (Q.dom.src2 (Q.dom.vcomp (A.Φ f hf) (B.Φ f (hf.trans huEq)) hABf)) =
          Q.dom.src1 (Q.dom.src2 (Q.dom.vcomp (Q.dom.id2 (A.s1.t.mor n hn)) (Q.dom.id2 (A.s1.t.mor n hn)) hId_ok)) :=
        hX.trans (congrArg (fun α => Q.dom.src1 (Q.dom.src2 α)) hId.symm)
      have hTgt_ok : Q.dom.tgt1 (Q.dom.tgt2 (A.Φ f hf)) = Q.dom.src1 (Q.dom.tgt2 (Q.dom.id2 (A.s1.t.mor n hn))) :=
        ((Q.dom.tgt1_src2_eq_tgt2 (A.Φ f hf)).symm.trans hXA).trans (congrArg Q.dom.src1 hId_ok.symm)
      have hV_ok : Q.dom.tgt2 (Q.dom.hcomp (A.Φ f hf) (Q.dom.id2 (A.s1.t.mor n hn)) hXA) =
          Q.dom.src2 (Q.dom.hcomp (B.Φ f (hf.trans huEq)) (Q.dom.id2 (A.s1.t.mor n hn)) hXB_A) :=
        (Q.dom.tgt2_hcomp _ _ hXA hTgt_ok).trans
          ((comp1_congr hABf hId_ok hTgt_ok hXB_A).trans (Q.dom.src2_hcomp _ _ hXB_A).symm)
      have hIC := Q.dom.interchange
        (A.Φ f hf) (B.Φ f (hf.trans huEq))
        (Q.dom.id2 (A.s1.t.mor n hn)) (Q.dom.id2 (A.s1.t.mor n hn)) hABf hId_ok hIC_ok hXA hXB_A hV_ok
      exact (vcomp_congr hA_post (hB_post.trans (hcomp_congr rfl (congrArg Q.dom.id2 hmor.symm) hXB hXB_A)) _ hV_ok).trans
        (hIC.symm.trans (hcomp_congr rfl hId hIC_ok hX)) }

/-- Independence of horizontal 2-cell composition from the chosen Conduché factorization. -/
theorem discPiHcomp_indep (hC : IsConduche1 (disc2Functor F))
    (A B : DiscPiCell2 F Q) (hAB : A.s1.t = B.s1.s)
    {w : C.Mor} (huv : D.tgt A.u = D.src B.u)
    (hw : F.mapMor w = D.comp A.u B.u huv)
    (F1 F2 : Fact1 (disc2Functor F) w A.u B.u) :
    Q.dom.hcomp (A.Φ F1.f F1.map_f) (B.Φ F1.g F1.map_g)
      ((congrArg Q.dom.tgt1 (A.Φ_src F1.f F1.map_f)).trans ((A.s1.η_tgt F1.f _).trans
        ((discPiObj_obj_congr F Q hAB F1.comp_ok _ _).trans ((B.s1.η_src F1.g _).symm.trans (congrArg Q.dom.src1 (B.Φ_src F1.g F1.map_g)).symm)))) =
    Q.dom.hcomp (A.Φ F2.f F2.map_f) (B.Φ F2.g F2.map_g)
      ((congrArg Q.dom.tgt1 (A.Φ_src F2.f F2.map_f)).trans ((A.s1.η_tgt F2.f _).trans
        ((discPiObj_obj_congr F Q hAB F2.comp_ok _ _).trans ((B.s1.η_src F2.g _).symm.trans (congrArg Q.dom.src1 (B.Φ_src F2.g F2.map_g)).symm)))) := by
  have hConn := (hC w A.u B.u huv hw).2 F1 F2
  induction hConn with
  | rel X Y hStep =>
    rcases hStep with ⟨m, hfm, hmg, hm, hYf, hXg⟩
    have hm_t : F.mapMor m = D.id A.s1.t.d :=
      hm.trans (congrArg D.id ((congrArg D.tgt A.s1_u.symm).trans A.s1.t_d.symm))
    have hm_s : F.mapMor m = D.id B.s1.s.d :=
      hm.trans (congrArg D.id (huv.trans ((congrArg D.src B.s1_u.symm).trans B.s1.s_d.symm)))
    have htm : A.s1.t.mor m hm_t = B.s1.s.mor m hm_s := discPiObj_mor_congr F Q hAB rfl hm_t hm_s
    have h1 : Q.dom.tgt1 (Q.dom.src2 (A.Φ X.f X.map_f)) =
        Q.dom.src1 (Q.dom.src2 (Q.dom.id2 (A.s1.t.mor m hm_t))) :=
      (congrArg Q.dom.tgt1 (A.Φ_src X.f X.map_f)).trans ((A.s1.η_tgt X.f _).trans
        ((discPiObj_obj_congr F Q rfl hfm _ _).trans ((A.s1.t.mor_src m hm_t).symm.trans (congrArg Q.dom.src1 (Q.dom.src2_id _).symm))))
    have h2 : Q.dom.tgt1 (Q.dom.src2 (Q.dom.id2 (B.s1.s.mor m hm_s))) =
        Q.dom.src1 (Q.dom.src2 (B.Φ Y.g Y.map_g)) :=
      (congrArg Q.dom.tgt1 (Q.dom.src2_id _)).trans ((B.s1.s.mor_tgt m hm_s).trans
        ((discPiObj_obj_congr F Q rfl hmg _ _).trans ((B.s1.η_src Y.g _).symm.trans (congrArg Q.dom.src1 (B.Φ_src Y.g Y.map_g).symm))))
    have hPost := A.Φ_post X.f m hfm X.map_f hm_t ((congrArg F.mapMor hYf).trans Y.map_f) h1
    have hPre := B.Φ_pre m Y.g hmg hm_s Y.map_g ((congrArg F.mapMor hXg).trans X.map_g) h2
    have hYf_eq : A.Φ Y.f Y.map_f = Q.dom.hcomp (A.Φ X.f X.map_f) (Q.dom.id2 (A.s1.t.mor m hm_t)) h1 :=
      (discPiCell2_Φ_congr F Q rfl hYf.symm _ _).trans hPost
    have hXg_eq : B.Φ X.g X.map_g = Q.dom.hcomp (Q.dom.id2 (B.s1.s.mor m hm_s)) (B.Φ Y.g Y.map_g) h2 :=
      (discPiCell2_Φ_congr F Q rfl hXg.symm _ _).trans hPre
    have h1_bs : Q.dom.tgt1 (Q.dom.src2 (A.Φ X.f X.map_f)) =
        Q.dom.src1 (Q.dom.src2 (Q.dom.id2 (B.s1.s.mor m hm_s))) := by
      rw [← htm]; exact h1
    have hok1 : Q.dom.tgt1 (Q.dom.src2 (Q.dom.hcomp (A.Φ X.f X.map_f) (Q.dom.id2 (B.s1.s.mor m hm_s)) h1_bs)) =
        Q.dom.src1 (Q.dom.src2 (B.Φ Y.g Y.map_g)) := by
      rw [Q.dom.src2_hcomp, Q.dom.tgt1_comp]; exact h2
    have hok2 : Q.dom.tgt1 (Q.dom.src2 (A.Φ X.f X.map_f)) =
        Q.dom.src1 (Q.dom.src2 (Q.dom.hcomp (Q.dom.id2 (B.s1.s.mor m hm_s)) (B.Φ Y.g Y.map_g) h2)) := by
      rw [Q.dom.src2_hcomp, Q.dom.src1_comp]; exact h1_bs
    calc Q.dom.hcomp (A.Φ X.f X.map_f) (B.Φ X.g X.map_g) _
        = Q.dom.hcomp (A.Φ X.f X.map_f) (Q.dom.hcomp (Q.dom.id2 (B.s1.s.mor m hm_s)) (B.Φ Y.g Y.map_g) h2) hok2 :=
          hcomp_congr rfl hXg_eq _ _
      _ = Q.dom.hcomp (Q.dom.hcomp (A.Φ X.f X.map_f) (Q.dom.id2 (B.s1.s.mor m hm_s)) h1_bs) (B.Φ Y.g Y.map_g) hok1 :=
          (Q.dom.hcomp_assoc _ _ _ h1_bs hok1 h2 hok2).symm
      _ = Q.dom.hcomp (A.Φ Y.f Y.map_f) (B.Φ Y.g Y.map_g) _ :=
          hcomp_congr (hcomp_congr rfl (congrArg Q.dom.id2 htm.symm) h1_bs h1 |>.trans hYf_eq.symm) rfl _ _
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Horizontal composition of 2-cells in `Π_{disc2Functor F}(Q)`. -/
noncomputable def discPiHcomp (hC : IsConduche1 (disc2Functor F))
    (A B : DiscPiCell2 F Q) (hAB : A.s1.t = B.s1.s) : DiscPiCell2 F Q :=
  have huv : D.tgt A.u = D.src B.u :=
    (congrArg D.tgt A.s1_u.symm).trans (A.s1.t_d.symm.trans ((congrArg DiscPiObj.d hAB).trans (B.s1.s_d.trans (congrArg D.src B.s1_u))))
  have ht_ok : A.t1.t = B.t1.s := A.s1_t.symm.trans (hAB.trans B.s1_s)
  { u := D.comp A.u B.u huv
    s1 := discPiComp1 F Q hC A.s1 B.s1 hAB
    t1 := discPiComp1 F Q hC A.t1 B.t1 ht_ok
    s1_u := comp1_congr (C := disc2Cat D) A.s1_u B.s1_u _ _
    t1_u := comp1_congr (C := disc2Cat D) A.t1_u B.t1_u _ _
    s1_s := A.s1_s
    s1_t := B.s1_t
    Φ := fun w hw =>
      let F0 := Classical.choice (hC w A.u B.u huv hw).1
      Q.dom.hcomp (A.Φ F0.f F0.map_f) (B.Φ F0.g F0.map_g)
        ((congrArg Q.dom.tgt1 (A.Φ_src F0.f F0.map_f)).trans ((A.s1.η_tgt F0.f _).trans ((discPiObj_obj_congr F Q hAB F0.comp_ok _ _).trans ((B.s1.η_src F0.g _).symm.trans (congrArg Q.dom.src1 (B.Φ_src F0.g F0.map_g)).symm))))
    Φ_proj := fun w hw => by
      let F0 := Classical.choice (hC w A.u B.u huv hw).1
      have h1 := Q.proj.map2_hcomp (A.Φ F0.f F0.map_f) (B.Φ F0.g F0.map_g)
        ((congrArg Q.dom.tgt1 (A.Φ_src F0.f F0.map_f)).trans ((A.s1.η_tgt F0.f _).trans ((discPiObj_obj_congr F Q hAB F0.comp_ok _ _).trans ((B.s1.η_src F0.g _).symm.trans (congrArg Q.dom.src1 (B.Φ_src F0.g F0.map_g)).symm))))
        ((congrArg C.tgt (A.Φ_proj F0.f F0.map_f)).trans (F0.comp_ok.trans (congrArg C.src (B.Φ_proj F0.g F0.map_g)).symm))
      exact h1.trans ((comp1_congr (C := disc2Cat C) (A.Φ_proj F0.f F0.map_f) (B.Φ_proj F0.g F0.map_g) _ F0.comp_ok).trans F0.eq_w)
    Φ_src := fun w hw => by
      let F0 := Classical.choice (hC w A.u B.u huv hw).1
      let hF1 : Fact1 (disc2Functor F) w A.s1.u B.s1.u :=
        ⟨F0.f, F0.g, F0.comp_ok, F0.eq_w, F0.map_f.trans A.s1_u.symm, F0.map_g.trans B.s1_u.symm⟩
      exact (Q.dom.src2_hcomp _ _ _).trans
        ((comp1_congr (A.Φ_src F0.f F0.map_f) (B.Φ_src F0.g F0.map_g) _ _).trans
          (discPiComp1_eval F Q hC A.s1 B.s1 hAB _ hF1).symm)
    Φ_tgt := fun w hw => by
      let F0 := Classical.choice (hC w A.u B.u huv hw).1
      let hF1 : Fact1 (disc2Functor F) w A.t1.u B.t1.u :=
        ⟨F0.f, F0.g, F0.comp_ok, F0.eq_w, F0.map_f.trans A.t1_u.symm, F0.map_g.trans B.t1_u.symm⟩
      exact (Q.dom.tgt2_hcomp _ _ _ ((congrArg Q.dom.tgt1 (A.Φ_tgt F0.f F0.map_f)).trans ((A.t1.η_tgt F0.f _).trans
        ((discPiObj_obj_congr F Q ht_ok F0.comp_ok _ _).trans ((B.t1.η_src F0.g _).symm.trans (congrArg Q.dom.src1 (B.Φ_tgt F0.g F0.map_g)).symm))))).trans
        ((comp1_congr (A.Φ_tgt F0.f F0.map_f) (B.Φ_tgt F0.g F0.map_g) _ _).trans
          (discPiComp1_eval F Q hC A.t1 B.t1 ht_ok _ hF1).symm)
    Φ_pre := fun m w hmw hm hw hcomp hX => by
      let F0 := Classical.choice (hC w A.u B.u huv hw).1
      have hmf : C.tgt m = C.src F0.f :=
        hmw.trans ((congrArg C.src F0.eq_w).symm.trans (C.src_comp F0.f F0.g F0.comp_ok))
      have hcomp_ok : C.tgt (C.comp m F0.f hmf) = C.src F0.g :=
        (C.tgt_comp m F0.f hmf).trans F0.comp_ok
      have hm_As : F.mapMor m = D.id A.s1.s.d := hm
      have hFmf : F.mapMor (C.comp m F0.f hmf) = A.u :=
        (F.mapMor_comp m F0.f hmf ((congrArg D.tgt hm_As).trans ((D.tgt_id _).trans (A.s1.s_d.trans ((congrArg D.src A.s1_u).trans (congrArg D.src F0.map_f).symm))))).trans
          ((comp1_congr (C := disc2Cat D) (hm_As.trans (congrArg D.id (A.s1.s_d.trans (congrArg D.src A.s1_u)))) F0.map_f _ (D.tgt_id _)).trans (D.id_comp A.u (D.tgt_id _)))
      let F1 : Fact1 (disc2Functor F) (C.comp m w hmw) A.u B.u :=
        ⟨C.comp m F0.f hmf, F0.g, hcomp_ok,
          (C.comp_assoc m F0.f F0.g hmf hcomp_ok F0.comp_ok (hmf.trans (C.src_comp F0.f F0.g F0.comp_ok).symm)).trans
            (comp1_congr (C := disc2Cat C) rfl F0.eq_w _ hmw),
          hFmf, F0.map_g⟩
      have hInd := discPiHcomp_indep F Q hC A B hAB huv hcomp
        (Classical.choice (hC (C.comp m w hmw) A.u B.u huv hcomp).1) F1
      have h1 : Q.dom.tgt1 (Q.dom.src2 (Q.dom.id2 (A.s1.s.mor m hm_As))) =
          Q.dom.src1 (Q.dom.src2 (A.Φ F0.f F0.map_f)) :=
        (congrArg Q.dom.tgt1 (Q.dom.src2_id _)).trans ((A.s1.s.mor_tgt m hm_As).trans
          ((discPiObj_obj_congr F Q rfl hmf _ _).trans ((A.s1.η_src F0.f _).symm.trans (congrArg Q.dom.src1 (A.Φ_src F0.f F0.map_f)).symm)))
      have hPre := A.Φ_pre m F0.f hmf hm_As F0.map_f hFmf h1
      have hMid : Q.dom.tgt1 (Q.dom.src2 (A.Φ F0.f F0.map_f)) =
          Q.dom.src1 (Q.dom.src2 (B.Φ F0.g F0.map_g)) :=
        (congrArg Q.dom.tgt1 (A.Φ_src F0.f F0.map_f)).trans ((A.s1.η_tgt F0.f _).trans
          ((discPiObj_obj_congr F Q hAB F0.comp_ok _ _).trans ((B.s1.η_src F0.g _).symm.trans (congrArg Q.dom.src1 (B.Φ_src F0.g F0.map_g)).symm)))
      have hMid2 : Q.dom.tgt1 (Q.dom.src2 (Q.dom.hcomp (Q.dom.id2 (A.s1.s.mor m hm_As)) (A.Φ F0.f F0.map_f) h1)) =
          Q.dom.src1 (Q.dom.src2 (B.Φ F0.g F0.map_g)) :=
        (congrArg Q.dom.tgt1 (Q.dom.src2_hcomp _ _ h1)).trans ((Q.dom.tgt1_comp _ _ _).trans hMid)
      exact hInd.trans ((hcomp_congr hPre rfl _ hMid2).trans (Q.dom.hcomp_assoc _ _ _ h1 hMid2 hMid hX))
    Φ_post := fun w n hwn hw hn hcomp hX => by
      let F0 := Classical.choice (hC w A.u B.u huv hw).1
      have hgn : C.tgt F0.g = C.src n :=
        ((C.tgt_comp F0.f F0.g F0.comp_ok).symm.trans (congrArg C.tgt F0.eq_w)).trans hwn
      have hcomp_ok : C.tgt F0.f = C.src (C.comp F0.g n hgn) :=
        F0.comp_ok.trans (C.src_comp F0.g n hgn).symm
      have hn_Bt : F.mapMor n = D.id B.s1.t.d := hn
      have hFgn : F.mapMor (C.comp F0.g n hgn) = B.u :=
        (F.mapMor_comp F0.g n hgn ((congrArg D.tgt F0.map_g).trans (((congrArg D.tgt B.s1_u.symm).trans B.s1.t_d.symm).trans ((D.src_id _).symm.trans (congrArg D.src hn_Bt).symm)))).trans
          ((comp1_congr (C := disc2Cat D) F0.map_g (hn_Bt.trans (congrArg D.id (B.s1.t_d.trans (congrArg D.tgt B.s1_u)))) _ (D.src_id _).symm).trans (D.comp_id B.u (D.src_id _).symm))
      let F1 : Fact1 (disc2Functor F) (C.comp w n hwn) A.u B.u :=
        ⟨F0.f, C.comp F0.g n hgn, hcomp_ok,
          (C.comp_assoc F0.f F0.g n F0.comp_ok ((C.tgt_comp F0.f F0.g F0.comp_ok).trans hgn) hgn hcomp_ok).symm.trans
            (comp1_congr (C := disc2Cat C) F0.eq_w rfl _ hwn),
          F0.map_f, hFgn⟩
      have hInd := discPiHcomp_indep F Q hC A B hAB huv hcomp
        (Classical.choice (hC (C.comp w n hwn) A.u B.u huv hcomp).1) F1
      have h2 : Q.dom.tgt1 (Q.dom.src2 (B.Φ F0.g F0.map_g)) =
          Q.dom.src1 (Q.dom.src2 (Q.dom.id2 (B.s1.t.mor n hn_Bt))) :=
        (congrArg Q.dom.tgt1 (B.Φ_src F0.g F0.map_g)).trans ((B.s1.η_tgt F0.g _).trans
          ((discPiObj_obj_congr F Q rfl hgn _ _).trans ((B.s1.t.mor_src n hn_Bt).symm.trans (congrArg Q.dom.src1 (Q.dom.src2_id _)).symm)))
      have hPost := B.Φ_post F0.g n hgn F0.map_g hn_Bt hFgn h2
      have hMid : Q.dom.tgt1 (Q.dom.src2 (A.Φ F0.f F0.map_f)) =
          Q.dom.src1 (Q.dom.src2 (B.Φ F0.g F0.map_g)) :=
        (congrArg Q.dom.tgt1 (A.Φ_src F0.f F0.map_f)).trans ((A.s1.η_tgt F0.f _).trans
          ((discPiObj_obj_congr F Q hAB F0.comp_ok _ _).trans ((B.s1.η_src F0.g _).symm.trans (congrArg Q.dom.src1 (B.Φ_src F0.g F0.map_g)).symm)))
      have hMid2 : Q.dom.tgt1 (Q.dom.src2 (A.Φ F0.f F0.map_f)) =
          Q.dom.src1 (Q.dom.src2 (Q.dom.hcomp (B.Φ F0.g F0.map_g) (Q.dom.id2 (B.s1.t.mor n hn_Bt)) h2)) :=
        hMid.trans ((Q.dom.src1_comp _ _ _).symm.trans (congrArg Q.dom.src1 (Q.dom.src2_hcomp _ _ h2)).symm)
      exact hInd.trans ((hcomp_congr rfl hPost _ hMid2).trans (Q.dom.hcomp_assoc _ _ _ hMid hX h2 hMid2).symm) }

/-- Evaluation of `discPiHcomp` at any factorization `F1`. -/
theorem discPiHcomp_eval (hC : IsConduche1 (disc2Functor F))
    (A B : DiscPiCell2 F Q) (hAB : A.s1.t = B.s1.s)
    {w : C.Mor} (hw : F.mapMor w = (discPiHcomp F Q hC A B hAB).u)
    (F1 : Fact1 (disc2Functor F) w A.u B.u) :
    (discPiHcomp F Q hC A B hAB).Φ w hw =
      Q.dom.hcomp (A.Φ F1.f F1.map_f) (B.Φ F1.g F1.map_g)
        ((congrArg Q.dom.tgt1 (A.Φ_src F1.f F1.map_f)).trans ((A.s1.η_tgt F1.f _).trans ((discPiObj_obj_congr F Q hAB F1.comp_ok _ _).trans ((B.s1.η_src F1.g _).symm.trans (congrArg Q.dom.src1 (B.Φ_src F1.g F1.map_g)).symm)))) :=
  discPiHcomp_indep F Q hC A B hAB _ hw _ F1

/-- The strict 2-category `Π_{disc2Functor F}(Q)`. -/
noncomputable def DiscPiCat (hC : IsConduche1 (disc2Functor F)) : Strict2Cat.{u} where
  Obj := DiscPiObj F Q
  Cell1 := DiscPiCell1 F Q
  Cell2 := DiscPiCell2 F Q
  src1 p := p.s
  tgt1 p := p.t
  id1 := discPiId1 F Q
  comp1 := discPiComp1 F Q hC
  src1_id _ := rfl
  tgt1_id _ := rfl
  src1_comp _ _ _ := rfl
  tgt1_comp _ _ _ := rfl
  id1_comp p _ := by
    apply DiscPiCell1.ext F Q
    · exact comp1_id_left (disc2Cat D) p.u p.s.d p.s_d _
    · rfl
    · rfl
    · intro w hw1 hw2
      let hF1 : Fact1 (disc2Functor F) w (D.id p.s.d) p.u :=
        ⟨C.id (C.src w), w, C.tgt_id (C.src w), C.id_comp w (C.tgt_id _),
          (F.mapMor_id (C.src w)).trans (congrArg D.id ((F.mapMor_src w).symm.trans ((congrArg D.src hw2).trans p.s_d.symm))),
          hw2⟩
      have hIdL : Q.dom.tgt1 (Q.dom.id1 (p.s.obj (C.src w) _)) = Q.dom.src1 (p.η w hw2) :=
        (Q.dom.tgt1_id _).trans (p.η_src w hw2).symm
      exact (discPiComp1_eval F Q hC (discPiId1 F Q p.s) p rfl hw1 hF1).trans
        ((comp1_congr (p.s.mor_id (C.src w) _) rfl _ hIdL).trans
          (comp1_id_left Q.dom (p.η w hw2) _ (p.η_src w hw2).symm hIdL))
  comp1_id p _ := by
    apply DiscPiCell1.ext F Q
    · exact comp1_id_right (disc2Cat D) p.u p.t.d p.t_d _
    · rfl
    · rfl
    · intro w hw1 hw2
      let hF1 : Fact1 (disc2Functor F) w p.u (D.id p.t.d) :=
        ⟨w, C.id (C.tgt w), (C.src_id (C.tgt w)).symm, C.comp_id w (C.src_id _).symm,
          hw2,
          (F.mapMor_id (C.tgt w)).trans (congrArg D.id ((F.mapMor_tgt w).symm.trans ((congrArg D.tgt hw2).trans p.t_d.symm)))⟩
      have hIdR : Q.dom.tgt1 (p.η w hw2) = Q.dom.src1 (Q.dom.id1 (p.t.obj (C.tgt w) _)) :=
        (p.η_tgt w hw2).trans (Q.dom.src1_id _).symm
      exact (discPiComp1_eval F Q hC p (discPiId1 F Q p.t) rfl hw1 hF1).trans
        ((comp1_congr rfl (p.t.mor_id (C.tgt w) _) _ hIdR).trans
          (comp1_id_right Q.dom (p.η w hw2) _ (p.η_tgt w hw2).symm hIdR))
  comp1_assoc p q r hpq h2 hqr h4 := by
    apply DiscPiCell1.ext F Q
    · exact D.comp_assoc p.u q.u r.u _ _ _ _
    · rfl
    · rfl
    · intro w hw1 hw2
      let F12 := Classical.choice (hC w (discPiComp1 F Q hC p q hpq).u r.u _ hw1).1
      let F1 := Classical.choice (hC F12.f p.u q.u _ F12.map_f).1
      have h23_ok : C.tgt F1.g = C.src F12.g :=
        ((C.tgt_comp F1.f F1.g F1.comp_ok).symm.trans (congrArg C.tgt F1.eq_w)).trans F12.comp_ok
      have h12_dom : Q.dom.tgt1 (p.η F1.f F1.map_f) = Q.dom.src1 (q.η F1.g F1.map_g) :=
        (p.η_tgt F1.f F1.map_f).trans ((discPiObj_obj_congr F Q hpq F1.comp_ok _ _).trans (q.η_src F1.g F1.map_g).symm)
      have h23_dom : Q.dom.tgt1 (q.η F1.g F1.map_g) = Q.dom.src1 (r.η F12.g F12.map_g) :=
        (q.η_tgt F1.g F1.map_g).trans ((discPiObj_obj_congr F Q hqr h23_ok _ _).trans (r.η_src F12.g F12.map_g).symm)
      have hL_ok : Q.dom.tgt1 (Q.dom.comp1 (p.η F1.f F1.map_f) (q.η F1.g F1.map_g) h12_dom) = Q.dom.src1 (r.η F12.g F12.map_g) :=
        (Q.dom.tgt1_comp _ _ h12_dom).trans h23_dom
      have hR_ok : Q.dom.tgt1 (p.η F1.f F1.map_f) = Q.dom.src1 (Q.dom.comp1 (q.η F1.g F1.map_g) (r.η F12.g F12.map_g) h23_dom) :=
        h12_dom.trans (Q.dom.src1_comp _ _ h23_dom).symm
      have hL := (discPiComp1_eval F Q hC (discPiComp1 F Q hC p q hpq) r h2 hw1 F12).trans
        (comp1_congr (discPiComp1_eval F Q hC p q hpq F12.map_f F1) rfl _ hL_ok)
      have h23_D : D.tgt (F.mapMor F1.g) = D.src (F.mapMor F12.g) :=
        (F.mapMor_tgt F1.g).trans ((congrArg F.mapObj h23_ok).trans (F.mapMor_src F12.g).symm)
      have hF23_map : F.mapMor (C.comp F1.g F12.g h23_ok) = (discPiComp1 F Q hC q r hqr).u :=
        (F.mapMor_comp F1.g F12.g h23_ok h23_D).trans (comp1_congr (C := disc2Cat D) F1.map_g F12.map_g h23_D _)
      let F_qr : Fact1 (disc2Functor F) (C.comp F1.g F12.g h23_ok) q.u r.u :=
        ⟨F1.g, F12.g, h23_ok, rfl, F1.map_g, F12.map_g⟩
      have h1_23 : C.tgt F1.f = C.src (C.comp F1.g F12.g h23_ok) :=
        F1.comp_ok.trans (C.src_comp F1.g F12.g h23_ok).symm
      let F_pqr : Fact1 (disc2Functor F) w p.u (discPiComp1 F Q hC q r hqr).u :=
        ⟨F1.f, C.comp F1.g F12.g h23_ok, h1_23,
          (C.comp_assoc F1.f F1.g F12.g F1.comp_ok ((C.tgt_comp F1.f F1.g F1.comp_ok).trans h23_ok) h23_ok h1_23).symm.trans
            ((comp1_congr (C := disc2Cat C) F1.eq_w rfl _ F12.comp_ok).trans F12.eq_w),
          F1.map_f, hF23_map⟩
      have hR := (discPiComp1_eval F Q hC p (discPiComp1 F Q hC q r hqr) h4 hw2 F_pqr).trans
        (comp1_congr rfl (discPiComp1_eval F Q hC q r hqr hF23_map F_qr) _ hR_ok)
      exact hL.trans ((Q.dom.comp1_assoc _ _ _ h12_dom hL_ok h23_dom hR_ok).trans hR.symm)
  src2 A := A.s1
  tgt2 A := A.t1
  src1_src2_eq_tgt2 A := A.s1_s
  tgt1_src2_eq_tgt2 A := A.s1_t
  id2 := discPiId2 F Q
  vcomp := discPiVcomp F Q
  hcomp := discPiHcomp F Q hC
  src2_id _ := rfl
  tgt2_id _ := rfl
  src2_vcomp _ _ _ := rfl
  tgt2_vcomp _ _ _ := rfl
  id2_vcomp A _ := by
    refine DiscPiCell2.ext F Q A.s1_u rfl rfl ?_
    intro f hf1 hf2
    exact (vcomp_congr (congrArg Q.dom.id2 (A.Φ_src f hf2).symm) rfl _ (Q.dom.tgt2_id _)).trans (Q.dom.id2_vcomp (A.Φ f hf2) (Q.dom.tgt2_id _))
  vcomp_id2 A _ := by
    refine DiscPiCell2.ext F Q rfl rfl rfl ?_
    intro f hf1 hf2
    exact (vcomp_congr rfl (congrArg Q.dom.id2 (A.Φ_tgt f hf1).symm) _ (Q.dom.src2_id _).symm).trans (Q.dom.vcomp_id2 (A.Φ f hf1) (Q.dom.src2_id _).symm)
  vcomp_assoc A B G h1 h2 h3 h4 := by
    refine DiscPiCell2.ext F Q rfl rfl rfl ?_
    intro f hf1 hf2
    exact Q.dom.vcomp_assoc _ _ _ _ _ _ _
  src2_hcomp _ _ _ := rfl
  tgt2_hcomp _ _ _ _ := rfl
  hcomp_id2 p q hpq _ := by
    refine DiscPiCell2.ext F Q rfl rfl rfl ?_
    intro w hw1 hw2
    exact Q.dom.hcomp_id2 _ _ _ _
  id2_id1_hcomp A _ := by
    apply DiscPiCell2.ext F Q
    · exact comp1_id_left (disc2Cat D) A.u A.s1.s.d (A.s1.s_d.trans (congrArg D.src A.s1_u)) _
    · dsimp [discPiHcomp, discPiId2]
      apply DiscPiCell1.ext F Q
      · exact comp1_id_left (disc2Cat D) A.s1.u A.s1.s.d A.s1.s_d _
      · rfl
      · rfl
      · intro w hw1 hw2
        let hF1 : Fact1 (disc2Functor F) w (D.id A.s1.s.d) A.s1.u :=
          ⟨C.id (C.src w), w, C.tgt_id (C.src w), C.id_comp w (C.tgt_id _),
            (F.mapMor_id (C.src w)).trans (congrArg D.id ((F.mapMor_src w).symm.trans ((congrArg D.src hw2).trans A.s1.s_d.symm))),
            hw2⟩
        have hIdL : Q.dom.tgt1 (Q.dom.id1 (A.s1.s.obj (C.src w) _)) = Q.dom.src1 (A.s1.η w hw2) :=
          (Q.dom.tgt1_id _).trans (A.s1.η_src w hw2).symm
        exact (discPiComp1_eval F Q hC (discPiId1 F Q A.s1.s) A.s1 rfl hw1 hF1).trans
          ((comp1_congr (A.s1.s.mor_id (C.src w) _) rfl _ hIdL).trans
            (comp1_id_left Q.dom (A.s1.η w hw2) _ (A.s1.η_src w hw2).symm hIdL))
    · dsimp [discPiHcomp, discPiId2]
      apply DiscPiCell1.ext F Q
      · exact comp1_id_left (disc2Cat D) A.t1.u A.s1.s.d ((congrArg DiscPiObj.d A.s1_s).trans A.t1.s_d) _
      · exact A.s1_s
      · rfl
      · intro w hw1 hw2
        let hF1 : Fact1 (disc2Functor F) w (D.id A.s1.s.d) A.t1.u :=
          ⟨C.id (C.src w), w, C.tgt_id (C.src w), C.id_comp w (C.tgt_id _),
            (F.mapMor_id (C.src w)).trans (congrArg D.id ((F.mapMor_src w).symm.trans ((congrArg D.src hw2).trans (A.t1.s_d.symm.trans (congrArg DiscPiObj.d A.s1_s.symm))))),
            hw2⟩
        have hw_s : F.mapObj (C.src w) = A.s1.s.d :=
          (F.mapMor_src w).symm.trans ((congrArg D.src hw2).trans (A.t1.s_d.symm.trans (congrArg DiscPiObj.d A.s1_s.symm)))
        have hSrc : A.s1.s.obj (C.src w) hw_s = Q.dom.src1 (A.t1.η w hw2) :=
          (discPiObj_obj_congr F Q A.s1_s rfl hw_s _).trans (A.t1.η_src w hw2).symm
        have hIdL : Q.dom.tgt1 (Q.dom.id1 (A.s1.s.obj (C.src w) hw_s)) = Q.dom.src1 (A.t1.η w hw2) :=
          (Q.dom.tgt1_id _).trans hSrc
        exact (discPiComp1_eval F Q hC (discPiId1 F Q A.s1.s) A.t1 A.s1_s hw1 hF1).trans
          ((comp1_congr (A.s1.s.mor_id (C.src w) _) rfl _ hIdL).trans
            (comp1_id_left Q.dom (A.t1.η w hw2) _ hSrc hIdL))
    · intro w hw1 hw2
      let hF1 : Fact1 (disc2Functor F) w (D.id A.s1.s.d) A.u :=
        ⟨C.id (C.src w), w, C.tgt_id (C.src w), C.id_comp w (C.tgt_id _),
          (F.mapMor_id (C.src w)).trans (congrArg D.id ((F.mapMor_src w).symm.trans ((congrArg D.src hw2).trans ((congrArg D.src A.s1_u.symm).trans A.s1.s_d.symm)))),
          hw2⟩
      have hSrc : Q.dom.src1 (Q.dom.src2 (A.Φ w hw2)) = A.s1.s.obj (C.src w) _ :=
        (congrArg Q.dom.src1 (A.Φ_src w hw2)).trans (A.s1.η_src w (hw2.trans A.s1_u.symm))
      have hIdL : Q.dom.tgt1 (Q.dom.src2 (Q.dom.id2 (Q.dom.id1 (A.s1.s.obj (C.src w) _)))) = Q.dom.src1 (Q.dom.src2 (A.Φ w hw2)) :=
        (congrArg Q.dom.tgt1 (Q.dom.src2_id _)).trans ((Q.dom.tgt1_id _).trans hSrc.symm)
      exact (discPiHcomp_eval F Q hC (discPiId2 F Q (discPiId1 F Q A.s1.s)) A rfl hw1 hF1).trans
        ((hcomp_congr (congrArg Q.dom.id2 (A.s1.s.mor_id (C.src w) _)) rfl _ hIdL).trans
          (hcomp_id_left Q.dom (A.Φ w hw2) _ hSrc.symm hIdL))
  hcomp_id2_id1 A _ := by
    apply DiscPiCell2.ext F Q
    · exact comp1_id_right (disc2Cat D) A.u A.s1.t.d (A.s1.t_d.trans (congrArg D.tgt A.s1_u)) _
    · dsimp [discPiHcomp, discPiId2]
      apply DiscPiCell1.ext F Q
      · exact comp1_id_right (disc2Cat D) A.s1.u A.s1.t.d A.s1.t_d _
      · rfl
      · rfl
      · intro w hw1 hw2
        let hF1 : Fact1 (disc2Functor F) w A.s1.u (D.id A.s1.t.d) :=
          ⟨w, C.id (C.tgt w), (C.src_id (C.tgt w)).symm, C.comp_id w (C.src_id _).symm,
            hw2,
            (F.mapMor_id (C.tgt w)).trans (congrArg D.id ((F.mapMor_tgt w).symm.trans ((congrArg D.tgt hw2).trans A.s1.t_d.symm)))⟩
        have hIdR : Q.dom.tgt1 (A.s1.η w hw2) = Q.dom.src1 (Q.dom.id1 (A.s1.t.obj (C.tgt w) _)) :=
          (A.s1.η_tgt w hw2).trans (Q.dom.src1_id _).symm
        exact (discPiComp1_eval F Q hC A.s1 (discPiId1 F Q A.s1.t) rfl hw1 hF1).trans
          ((comp1_congr rfl (A.s1.t.mor_id (C.tgt w) _) _ hIdR).trans
            (comp1_id_right Q.dom (A.s1.η w hw2) _ (A.s1.η_tgt w hw2).symm hIdR))
    · dsimp [discPiHcomp, discPiId2]
      apply DiscPiCell1.ext F Q
      · exact comp1_id_right (disc2Cat D) A.t1.u A.s1.t.d ((congrArg DiscPiObj.d A.s1_t).trans A.t1.t_d) _
      · rfl
      · exact A.s1_t
      · intro w hw1 hw2
        let hF1 : Fact1 (disc2Functor F) w A.t1.u (D.id A.s1.t.d) :=
          ⟨w, C.id (C.tgt w), (C.src_id (C.tgt w)).symm, C.comp_id w (C.src_id _).symm,
            hw2,
            (F.mapMor_id (C.tgt w)).trans (congrArg D.id ((F.mapMor_tgt w).symm.trans ((congrArg D.tgt hw2).trans (A.t1.t_d.symm.trans (congrArg DiscPiObj.d A.s1_t.symm)))))⟩
        have hw_t : F.mapObj (C.tgt w) = A.s1.t.d :=
          (F.mapMor_tgt w).symm.trans ((congrArg D.tgt hw2).trans (A.t1.t_d.symm.trans (congrArg DiscPiObj.d A.s1_t.symm)))
        have hTgt : A.s1.t.obj (C.tgt w) hw_t = Q.dom.tgt1 (A.t1.η w hw2) :=
          (discPiObj_obj_congr F Q A.s1_t rfl hw_t _).trans (A.t1.η_tgt w hw2).symm
        have hIdR : Q.dom.tgt1 (A.t1.η w hw2) = Q.dom.src1 (Q.dom.id1 (A.s1.t.obj (C.tgt w) hw_t)) :=
          hTgt.symm.trans (Q.dom.src1_id _).symm
        exact (discPiComp1_eval F Q hC A.t1 (discPiId1 F Q A.s1.t) A.s1_t.symm hw1 hF1).trans
          ((comp1_congr rfl (A.s1.t.mor_id (C.tgt w) _) _ hIdR).trans
            (comp1_id_right Q.dom (A.t1.η w hw2) _ hTgt hIdR))
    · intro w hw1 hw2
      let hF1 : Fact1 (disc2Functor F) w A.u (D.id A.s1.t.d) :=
        ⟨w, C.id (C.tgt w), (C.src_id (C.tgt w)).symm, C.comp_id w (C.src_id _).symm,
          hw2,
          (F.mapMor_id (C.tgt w)).trans (congrArg D.id ((F.mapMor_tgt w).symm.trans ((congrArg D.tgt hw2).trans ((congrArg D.tgt A.s1_u.symm).trans A.s1.t_d.symm))))⟩
      have hTgt : Q.dom.tgt1 (Q.dom.src2 (A.Φ w hw2)) = A.s1.t.obj (C.tgt w) _ :=
        (congrArg Q.dom.tgt1 (A.Φ_src w hw2)).trans (A.s1.η_tgt w (hw2.trans A.s1_u.symm))
      have hIdR : Q.dom.tgt1 (Q.dom.src2 (A.Φ w hw2)) = Q.dom.src1 (Q.dom.src2 (Q.dom.id2 (Q.dom.id1 (A.s1.t.obj (C.tgt w) _)))) :=
        hTgt.trans ((Q.dom.src1_id _).symm.trans (congrArg Q.dom.src1 (Q.dom.src2_id _)).symm)
      exact (discPiHcomp_eval F Q hC A (discPiId2 F Q (discPiId1 F Q A.s1.t)) rfl hw1 hF1).trans
        ((hcomp_congr rfl (congrArg Q.dom.id2 (A.s1.t.mor_id (C.tgt w) _)) _ hIdR).trans
          (hcomp_id_right Q.dom (A.Φ w hw2) _ hTgt.symm hIdR))
  hcomp_assoc A B G h1 h2 h3 h4 := by
    have hAssoc1 : ∀ (p q r : DiscPiCell1 F Q) (h1' : p.t = q.s) (h2' : q.t = r.s),
        discPiComp1 F Q hC (discPiComp1 F Q hC p q h1') r h2' =
        discPiComp1 F Q hC p (discPiComp1 F Q hC q r h2') h1' := by
      intro p q r h1' h2'
      refine DiscPiCell1.ext F Q (D.comp_assoc p.u q.u r.u _ _ _ _) rfl rfl ?_
      intro w hw1 hw2
      let F12 := Classical.choice (hC w (discPiComp1 F Q hC p q h1').u r.u _ hw1).1
      let F1 := Classical.choice (hC F12.f p.u q.u _ F12.map_f).1
      have h23_ok : C.tgt F1.g = C.src F12.g :=
        ((C.tgt_comp F1.f F1.g F1.comp_ok).symm.trans (congrArg C.tgt F1.eq_w)).trans F12.comp_ok
      have h12_dom : Q.dom.tgt1 (p.η F1.f F1.map_f) = Q.dom.src1 (q.η F1.g F1.map_g) :=
        (p.η_tgt F1.f F1.map_f).trans ((discPiObj_obj_congr F Q h1' F1.comp_ok _ _).trans (q.η_src F1.g F1.map_g).symm)
      have h23_dom : Q.dom.tgt1 (q.η F1.g F1.map_g) = Q.dom.src1 (r.η F12.g F12.map_g) :=
        (q.η_tgt F1.g F1.map_g).trans ((discPiObj_obj_congr F Q h2' h23_ok _ _).trans (r.η_src F12.g F12.map_g).symm)
      have hL_ok : Q.dom.tgt1 (Q.dom.comp1 (p.η F1.f F1.map_f) (q.η F1.g F1.map_g) h12_dom) = Q.dom.src1 (r.η F12.g F12.map_g) :=
        (Q.dom.tgt1_comp _ _ h12_dom).trans h23_dom
      have hR_ok : Q.dom.tgt1 (p.η F1.f F1.map_f) = Q.dom.src1 (Q.dom.comp1 (q.η F1.g F1.map_g) (r.η F12.g F12.map_g) h23_dom) :=
        h12_dom.trans (Q.dom.src1_comp _ _ h23_dom).symm
      have hL := (discPiComp1_eval F Q hC (discPiComp1 F Q hC p q h1') r h2' hw1 F12).trans
        (comp1_congr (discPiComp1_eval F Q hC p q h1' F12.map_f F1) rfl _ hL_ok)
      have h23_D : D.tgt (F.mapMor F1.g) = D.src (F.mapMor F12.g) :=
        (F.mapMor_tgt F1.g).trans ((congrArg F.mapObj h23_ok).trans (F.mapMor_src F12.g).symm)
      have hF23_map : F.mapMor (C.comp F1.g F12.g h23_ok) = (discPiComp1 F Q hC q r h2').u :=
        (F.mapMor_comp F1.g F12.g h23_ok h23_D).trans (comp1_congr (C := disc2Cat D) F1.map_g F12.map_g h23_D _)
      let F_qr : Fact1 (disc2Functor F) (C.comp F1.g F12.g h23_ok) q.u r.u :=
        ⟨F1.g, F12.g, h23_ok, rfl, F1.map_g, F12.map_g⟩
      have h1_23 : C.tgt F1.f = C.src (C.comp F1.g F12.g h23_ok) :=
        F1.comp_ok.trans (C.src_comp F1.g F12.g h23_ok).symm
      let F_pqr : Fact1 (disc2Functor F) w p.u (discPiComp1 F Q hC q r h2').u :=
        ⟨F1.f, C.comp F1.g F12.g h23_ok, h1_23,
          (C.comp_assoc F1.f F1.g F12.g F1.comp_ok ((C.tgt_comp F1.f F1.g F1.comp_ok).trans h23_ok) h23_ok h1_23).symm.trans
            ((comp1_congr (C := disc2Cat C) F1.eq_w rfl _ F12.comp_ok).trans F12.eq_w),
          F1.map_f, hF23_map⟩
      have hR := (discPiComp1_eval F Q hC p (discPiComp1 F Q hC q r h2') h1' hw2 F_pqr).trans
        (comp1_congr rfl (discPiComp1_eval F Q hC q r h2' hF23_map F_qr) _ hR_ok)
      exact hL.trans ((Q.dom.comp1_assoc _ _ _ h12_dom hL_ok h23_dom hR_ok).trans hR.symm)
    apply DiscPiCell2.ext F Q
    · exact D.comp_assoc A.u B.u G.u _ _ _ _
    · exact hAssoc1 A.s1 B.s1 G.s1 h1 h3
    · exact hAssoc1 A.t1 B.t1 G.t1 (A.s1_t.symm.trans (h1.trans B.s1_s)) (B.s1_t.symm.trans (h3.trans G.s1_s))
    · intro w hw1 hw2
      let F12 := Classical.choice (hC w (discPiHcomp F Q hC A B h1).u G.u _ hw1).1
      let F1 := Classical.choice (hC F12.f A.u B.u _ F12.map_f).1
      have h23_ok : C.tgt F1.g = C.src F12.g :=
        ((C.tgt_comp F1.f F1.g F1.comp_ok).symm.trans (congrArg C.tgt F1.eq_w)).trans F12.comp_ok
      have h12_dom : Q.dom.tgt1 (Q.dom.src2 (A.Φ F1.f F1.map_f)) = Q.dom.src1 (Q.dom.src2 (B.Φ F1.g F1.map_g)) :=
        (congrArg Q.dom.tgt1 (A.Φ_src F1.f F1.map_f)).trans ((A.s1.η_tgt F1.f _).trans
          ((discPiObj_obj_congr F Q h1 F1.comp_ok _ _).trans ((B.s1.η_src F1.g _).symm.trans (congrArg Q.dom.src1 (B.Φ_src F1.g F1.map_g)).symm)))
      have h23_dom : Q.dom.tgt1 (Q.dom.src2 (B.Φ F1.g F1.map_g)) = Q.dom.src1 (Q.dom.src2 (G.Φ F12.g F12.map_g)) :=
        (congrArg Q.dom.tgt1 (B.Φ_src F1.g F1.map_g)).trans ((B.s1.η_tgt F1.g _).trans
          ((discPiObj_obj_congr F Q h3 h23_ok _ _).trans ((G.s1.η_src F12.g _).symm.trans (congrArg Q.dom.src1 (G.Φ_src F12.g F12.map_g)).symm)))
      have hL_ok : Q.dom.tgt1 (Q.dom.src2 (Q.dom.hcomp (A.Φ F1.f F1.map_f) (B.Φ F1.g F1.map_g) h12_dom)) =
          Q.dom.src1 (Q.dom.src2 (G.Φ F12.g F12.map_g)) :=
        (congrArg Q.dom.tgt1 (Q.dom.src2_hcomp _ _ h12_dom)).trans ((Q.dom.tgt1_comp _ _ h12_dom).trans h23_dom)
      have hR_ok : Q.dom.tgt1 (Q.dom.src2 (A.Φ F1.f F1.map_f)) =
          Q.dom.src1 (Q.dom.src2 (Q.dom.hcomp (B.Φ F1.g F1.map_g) (G.Φ F12.g F12.map_g) h23_dom)) :=
        h12_dom.trans ((Q.dom.src1_comp _ _ h23_dom).symm.trans (congrArg Q.dom.src1 (Q.dom.src2_hcomp _ _ h23_dom)).symm)
      have hL := (discPiHcomp_eval F Q hC (discPiHcomp F Q hC A B h1) G h2 hw1 F12).trans
        (hcomp_congr (discPiHcomp_eval F Q hC A B h1 F12.map_f F1) rfl _ hL_ok)
      have h23_D : D.tgt (F.mapMor F1.g) = D.src (F.mapMor F12.g) :=
        (F.mapMor_tgt F1.g).trans ((congrArg F.mapObj h23_ok).trans (F.mapMor_src F12.g).symm)
      have hF23_map : F.mapMor (C.comp F1.g F12.g h23_ok) = (discPiHcomp F Q hC B G h3).u :=
        (F.mapMor_comp F1.g F12.g h23_ok h23_D).trans (comp1_congr (C := disc2Cat D) F1.map_g F12.map_g h23_D _)
      let F_bg : Fact1 (disc2Functor F) (C.comp F1.g F12.g h23_ok) B.u G.u :=
        ⟨F1.g, F12.g, h23_ok, rfl, F1.map_g, F12.map_g⟩
      have h1_23 : C.tgt F1.f = C.src (C.comp F1.g F12.g h23_ok) :=
        F1.comp_ok.trans (C.src_comp F1.g F12.g h23_ok).symm
      let F_abg : Fact1 (disc2Functor F) w A.u (discPiHcomp F Q hC B G h3).u :=
        ⟨F1.f, C.comp F1.g F12.g h23_ok, h1_23,
          (C.comp_assoc F1.f F1.g F12.g F1.comp_ok ((C.tgt_comp F1.f F1.g F1.comp_ok).trans h23_ok) h23_ok h1_23).symm.trans
            ((comp1_congr (C := disc2Cat C) F1.eq_w rfl _ F12.comp_ok).trans F12.eq_w),
          F1.map_f, hF23_map⟩
      have hR := (discPiHcomp_eval F Q hC A (discPiHcomp F Q hC B G h3) h4 hw2 F_abg).trans
        (hcomp_congr rfl (discPiHcomp_eval F Q hC B G h3 hF23_map F_bg) _ hR_ok)
      exact hL.trans ((Q.dom.hcomp_assoc _ _ _ h12_dom hL_ok h23_dom hR_ok).trans hR.symm)
  interchange A1 A2 B1 B2 hA hB h1 h2 h3 h4 := by
    have huA : A1.u = A2.u := A1.t1_u.symm.trans ((congrArg DiscPiCell1.u hA).trans A2.s1_u)
    have huB : B1.u = B2.u := B1.t1_u.symm.trans ((congrArg DiscPiCell1.u hB).trans B2.s1_u)
    refine DiscPiCell2.ext F Q rfl rfl rfl ?_
    intro w hw1 hw2
    let F0 := Classical.choice (hC w A1.u B1.u _ hw1).1
    let hF2 : Fact1 (disc2Functor F) w A2.u B2.u :=
      ⟨F0.f, F0.g, F0.comp_ok, F0.eq_w, F0.map_f.trans huA, F0.map_g.trans huB⟩
    have hA12 : Q.dom.tgt2 (A1.Φ F0.f F0.map_f) = Q.dom.src2 (A2.Φ F0.f (F0.map_f.trans huA)) :=
      (A1.Φ_tgt F0.f F0.map_f).trans ((discPiCell1_η_congr F Q hA rfl _ _).trans (A2.Φ_src F0.f _).symm)
    have hB12 : Q.dom.tgt2 (B1.Φ F0.g F0.map_g) = Q.dom.src2 (B2.Φ F0.g (F0.map_g.trans huB)) :=
      (B1.Φ_tgt F0.g F0.map_g).trans ((discPiCell1_η_congr F Q hB rfl _ _).trans (B2.Φ_src F0.g _).symm)
    have h1_ok : Q.dom.tgt1 (Q.dom.src2 (A1.Φ F0.f F0.map_f)) = Q.dom.src1 (Q.dom.src2 (B1.Φ F0.g F0.map_g)) :=
      (congrArg Q.dom.tgt1 (A1.Φ_src F0.f F0.map_f)).trans ((A1.s1.η_tgt F0.f _).trans
        ((discPiObj_obj_congr F Q h2 F0.comp_ok _ _).trans ((B1.s1.η_src F0.g _).symm.trans (congrArg Q.dom.src1 (B1.Φ_src F0.g F0.map_g)).symm)))
    have h2_ok : Q.dom.tgt1 (Q.dom.src2 (A2.Φ F0.f (F0.map_f.trans huA))) = Q.dom.src1 (Q.dom.src2 (B2.Φ F0.g (F0.map_g.trans huB))) :=
      (congrArg Q.dom.tgt1 (A2.Φ_src F0.f _)).trans ((A2.s1.η_tgt F0.f _).trans
        ((discPiObj_obj_congr F Q h3 F0.comp_ok _ _).trans ((B2.s1.η_src F0.g _).symm.trans (congrArg Q.dom.src1 (B2.Φ_src F0.g _)).symm)))
    have hIC_ok : Q.dom.tgt1 (Q.dom.src2 (Q.dom.vcomp (A1.Φ F0.f F0.map_f) (A2.Φ F0.f (F0.map_f.trans huA)) hA12)) =
        Q.dom.src1 (Q.dom.src2 (Q.dom.vcomp (B1.Φ F0.g F0.map_g) (B2.Φ F0.g (F0.map_g.trans huB)) hB12)) :=
      (congrArg Q.dom.tgt1 (Q.dom.src2_vcomp _ _ hA12)).trans (h1_ok.trans (congrArg Q.dom.src1 (Q.dom.src2_vcomp _ _ hB12)).symm)
    have hTgt_ok : Q.dom.tgt1 (Q.dom.tgt2 (A1.Φ F0.f F0.map_f)) = Q.dom.src1 (Q.dom.tgt2 (B1.Φ F0.g F0.map_g)) :=
      (congrArg Q.dom.tgt1 hA12).trans (h2_ok.trans (congrArg Q.dom.src1 hB12).symm)
    have hV_ok : Q.dom.tgt2 (Q.dom.hcomp (A1.Φ F0.f F0.map_f) (B1.Φ F0.g F0.map_g) h1_ok) =
        Q.dom.src2 (Q.dom.hcomp (A2.Φ F0.f (F0.map_f.trans huA)) (B2.Φ F0.g (F0.map_g.trans huB)) h2_ok) :=
      (Q.dom.tgt2_hcomp _ _ h1_ok hTgt_ok).trans ((comp1_congr hA12 hB12 hTgt_ok h2_ok).trans (Q.dom.src2_hcomp _ _ h2_ok).symm)
    have hL := discPiHcomp_eval F Q hC (discPiVcomp F Q A1 A2 hA) (discPiVcomp F Q B1 B2 hB) h1 hw1 F0
    have hR := vcomp_congr (discPiHcomp_eval F Q hC A1 B1 h2 hw2 F0)
      (discPiHcomp_eval F Q hC A2 B2 h3 (hw2.trans (comp1_congr (C := disc2Cat D) huA huB _ _)) hF2)
      (((discPiHcomp F Q hC A1 B1 h2).Φ_tgt w hw2).trans
        ((discPiCell1_η_congr F Q h4 rfl _ _).trans
          ((discPiHcomp F Q hC A2 B2 h3).Φ_src w (hw2.trans (comp1_congr (C := disc2Cat D) huA huB _ _))).symm))
      hV_ok
    exact hL.trans ((Q.dom.interchange _ _ _ _ hA12 hB12 hIC_ok h1_ok h2_ok hV_ok).trans hR.symm)

/-- Slice object `Π_{disc2Functor F}(Q)` over `disc2Cat D`. -/
noncomputable def DiscPiSlice (hC : IsConduche1 (disc2Functor F)) : Slice2Obj (disc2Cat D) where
  dom := DiscPiCat F Q hC
  proj :=
    { mapObj := fun (x : DiscPiObj F Q) => x.d
      map1 := fun (p : DiscPiCell1 F Q) => p.u
      map2 := fun (A : DiscPiCell2 F Q) => A.u
      map1_src := fun (p : DiscPiCell1 F Q) => p.s_d.symm
      map1_tgt := fun (p : DiscPiCell1 F Q) => p.t_d.symm
      map1_id := fun _ => rfl
      map1_comp := fun _ _ _ _ => rfl
      map2_src := fun (A : DiscPiCell2 F Q) => A.s1_u.symm
      map2_tgt := fun (A : DiscPiCell2 F Q) => A.t1_u.symm
      map2_id := fun _ => rfl
      map2_vcomp := fun _ _ _ _ => rfl
      map2_hcomp := fun _ _ _ _ => rfl }

/-- Evaluation counit `ε : P^*(Π_P Q) → Q`. -/
noncomputable def discPiCounit (hC : IsConduche1 (disc2Functor F)) :
    Slice2Hom (pullback2Obj (disc2Functor F) (DiscPiSlice F Q hC)) Q where
  functor :=
    { mapObj := fun p => p.1.2.obj p.1.1 p.2
      map1 := fun p => p.1.2.η p.1.1 p.2
      map2 := fun p => p.1.2.Φ p.1.1 p.2
      map1_src := fun p => p.1.2.η_src p.1.1 p.2
      map1_tgt := fun p => p.1.2.η_tgt p.1.1 p.2
      map1_id := fun p => p.1.2.mor_id p.1.1 p.2
      map1_comp := fun p q h _ => by
        let hF1 : Fact1 (disc2Functor F) (C.comp p.1.1 q.1.1 (congrArg Prod.fst (congrArg Subtype.val h))) p.1.2.u q.1.2.u :=
          ⟨p.1.1, q.1.1, congrArg Prod.fst (congrArg Subtype.val h), rfl, p.2, q.2⟩
        exact discPiComp1_eval F Q hC p.1.2 q.1.2 (congrArg Prod.snd (congrArg Subtype.val h)) _ hF1
      map2_src := fun p => p.1.2.Φ_src p.1.1 p.2
      map2_tgt := fun p => p.1.2.Φ_tgt p.1.1 p.2
      map2_id := fun _ => rfl
      map2_vcomp := fun p q h _ => vcomp_congr rfl (discPiCell2_Φ_congr F Q rfl (congrArg Prod.fst (congrArg Subtype.val h)) _ _) _ _
      map2_hcomp := fun p q h _ => by
        let hF1 : Fact1 (disc2Functor F) (C.comp p.1.1 q.1.1 (congrArg Prod.fst (congrArg Subtype.val h))) p.1.2.u q.1.2.u :=
          ⟨p.1.1, q.1.1, congrArg Prod.fst (congrArg Subtype.val h), rfl, p.2, q.2⟩
        exact discPiHcomp_eval F Q hC p.1.2 q.1.2 (congrArg Prod.snd (congrArg Subtype.val h)) _ hF1 }
  comm := by
    apply Strict2Functor.ext
    · intro p; exact p.1.2.obj_proj p.1.1 p.2
    · intro p; exact p.1.2.η_proj p.1.1 p.2
    · intro p; exact p.1.2.Φ_proj p.1.1 p.2

/-- Currying map `H : Y → Π_P Q` from `G : P^* Y → Q`. -/
def discPiCurry (hC : IsConduche1 (disc2Functor F))
    (Y : Slice2Obj (disc2Cat D)) (G : Slice2Hom (pullback2Obj (disc2Functor F) Y) Q) :
    Slice2Hom Y (DiscPiSlice F Q hC) :=
  let hObjComm : ∀ p, Q.proj.mapObj (G.functor.mapObj p) = p.1.1 :=
    fun p => congrArg (fun T : Strict2Functor _ _ => T.mapObj p) G.comm
  let h1Comm : ∀ p, Q.proj.map1 (G.functor.map1 p) = p.1.1 :=
    fun p => congrArg (fun T : Strict2Functor _ _ => T.map1 p) G.comm
  let h2Comm : ∀ p, Q.proj.map2 (G.functor.map2 p) = p.1.1 :=
    fun p => congrArg (fun T : Strict2Functor _ _ => T.map2 p) G.comm
  let mapO : Y.dom.Obj → DiscPiObj F Q := fun y =>
    { d := Y.proj.mapObj y
      obj := fun c hc => G.functor.mapObj ⟨(c, y), hc⟩
      obj_proj := fun c hc => hObjComm ⟨(c, y), hc⟩
      mor := fun m hm => G.functor.map1 ⟨(m, Y.dom.id1 y), hm.trans (Y.proj.map1_id y).symm⟩
      mor_proj := fun m hm => h1Comm ⟨(m, Y.dom.id1 y), hm.trans (Y.proj.map1_id y).symm⟩
      mor_src := fun m hm =>
        (G.functor.map1_src ⟨(m, Y.dom.id1 y), hm.trans (Y.proj.map1_id y).symm⟩).trans
          (congrArg G.functor.mapObj (Subtype.ext (Prod.ext rfl (Y.dom.src1_id y))))
      mor_tgt := fun m hm =>
        (G.functor.map1_tgt ⟨(m, Y.dom.id1 y), hm.trans (Y.proj.map1_id y).symm⟩).trans
          (congrArg G.functor.mapObj (Subtype.ext (Prod.ext rfl (Y.dom.tgt1_id y))))
      mor_id := fun c hc => (G.functor.map1_id ⟨(c, y), hc⟩)
      mor_comp := fun m1 m2 h12 hm1 hm2 h12' hX => by
        have hPb : (Pullback2Cat (disc2Functor F) Y.proj).tgt1
            ⟨(m1, Y.dom.id1 y), hm1.trans (Y.proj.map1_id y).symm⟩ =
            (Pullback2Cat (disc2Functor F) Y.proj).src1
            ⟨(m2, Y.dom.id1 y), hm2.trans (Y.proj.map1_id y).symm⟩ :=
          Subtype.ext (Prod.ext h12 ((Y.dom.tgt1_id y).trans (Y.dom.src1_id y).symm))
        have hEq : (⟨(C.comp m1 m2 h12, Y.dom.id1 y), h12'.trans (Y.proj.map1_id y).symm⟩ :
            (Pullback2Cat (disc2Functor F) Y.proj).Cell1) =
            (Pullback2Cat (disc2Functor F) Y.proj).comp1
              ⟨(m1, Y.dom.id1 y), hm1.trans (Y.proj.map1_id y).symm⟩
              ⟨(m2, Y.dom.id1 y), hm2.trans (Y.proj.map1_id y).symm⟩ hPb :=
          Subtype.ext (Prod.ext rfl (comp1_id_left Y.dom (Y.dom.id1 y) y (Y.dom.src1_id y).symm ((Y.dom.tgt1_id y).trans (Y.dom.src1_id y).symm)).symm)
        exact (congrArg G.functor.map1 hEq).trans (G.functor.map1_comp _ _ hPb hX) }
  let map1 : Y.dom.Cell1 → DiscPiCell1 F Q := fun k =>
    { u := Y.proj.map1 k
      s := mapO (Y.dom.src1 k)
      t := mapO (Y.dom.tgt1 k)
      s_d := (Y.proj.map1_src k).symm
      t_d := (Y.proj.map1_tgt k).symm
      η := fun f hf => G.functor.map1 ⟨(f, k), hf⟩
      η_proj := fun f hf => h1Comm ⟨(f, k), hf⟩
      η_src := fun f hf => G.functor.map1_src ⟨(f, k), hf⟩
      η_tgt := fun f hf => G.functor.map1_tgt ⟨(f, k), hf⟩
      η_pre := fun m f hmf hm hf hcomp hX => by
        have hPb : (Pullback2Cat (disc2Functor F) Y.proj).tgt1
            ⟨(m, Y.dom.id1 (Y.dom.src1 k)), hm.trans (Y.proj.map1_id _).symm⟩ =
            (Pullback2Cat (disc2Functor F) Y.proj).src1 ⟨(f, k), hf⟩ :=
          Subtype.ext (Prod.ext hmf (Y.dom.tgt1_id (Y.dom.src1 k)))
        have hEq : (⟨(C.comp m f hmf, k), hcomp⟩ : (Pullback2Cat (disc2Functor F) Y.proj).Cell1) =
            (Pullback2Cat (disc2Functor F) Y.proj).comp1
              ⟨(m, Y.dom.id1 (Y.dom.src1 k)), hm.trans (Y.proj.map1_id _).symm⟩
              ⟨(f, k), hf⟩ hPb :=
          Subtype.ext (Prod.ext rfl (Y.dom.id1_comp k (Y.dom.tgt1_id _)).symm)
        exact (congrArg G.functor.map1 hEq).trans (G.functor.map1_comp _ _ hPb hX)
      η_post := fun f n hfn hf hn hcomp hX => by
        have hPb : (Pullback2Cat (disc2Functor F) Y.proj).tgt1 ⟨(f, k), hf⟩ =
            (Pullback2Cat (disc2Functor F) Y.proj).src1
            ⟨(n, Y.dom.id1 (Y.dom.tgt1 k)), hn.trans (Y.proj.map1_id _).symm⟩ :=
          Subtype.ext (Prod.ext hfn (Y.dom.src1_id (Y.dom.tgt1 k)).symm)
        have hEq : (⟨(C.comp f n hfn, k), hcomp⟩ : (Pullback2Cat (disc2Functor F) Y.proj).Cell1) =
            (Pullback2Cat (disc2Functor F) Y.proj).comp1
              ⟨(f, k), hf⟩
              ⟨(n, Y.dom.id1 (Y.dom.tgt1 k)), hn.trans (Y.proj.map1_id _).symm⟩ hPb :=
          Subtype.ext (Prod.ext rfl (Y.dom.comp1_id k (Y.dom.src1_id _).symm).symm)
        exact (congrArg G.functor.map1 hEq).trans (G.functor.map1_comp _ _ hPb hX) }
  let map2 : Y.dom.Cell2 → DiscPiCell2 F Q := fun γ =>
    { u := Y.proj.map2 γ
      s1 := map1 (Y.dom.src2 γ)
      t1 := map1 (Y.dom.tgt2 γ)
      s1_u := (Y.proj.map2_src γ).symm
      t1_u := (Y.proj.map2_tgt γ).symm
      s1_s := congrArg mapO (Y.dom.src1_src2_eq_tgt2 γ)
      s1_t := congrArg mapO (Y.dom.tgt1_src2_eq_tgt2 γ)
      Φ := fun f hf => G.functor.map2 ⟨(f, γ), hf⟩
      Φ_proj := fun f hf => h2Comm ⟨(f, γ), hf⟩
      Φ_src := fun f hf => G.functor.map2_src ⟨(f, γ), hf⟩
      Φ_tgt := fun f hf => G.functor.map2_tgt ⟨(f, γ), hf⟩
      Φ_pre := fun m f hmf hm hf hcomp hX => by
        have hPb : (Pullback2Cat (disc2Functor F) Y.proj).tgt1
            ((Pullback2Cat (disc2Functor F) Y.proj).src2
              ⟨(m, Y.dom.id2 (Y.dom.id1 (Y.dom.src1 (Y.dom.src2 γ)))),
                hm.trans ((Y.proj.map1_id _).symm.trans (Y.proj.map2_id _).symm)⟩) =
            (Pullback2Cat (disc2Functor F) Y.proj).src1
              ((Pullback2Cat (disc2Functor F) Y.proj).src2 ⟨(f, γ), hf⟩) :=
          Subtype.ext (Prod.ext hmf ((congrArg Y.dom.tgt1 (Y.dom.src2_id _)).trans (Y.dom.tgt1_id _)))
        have hEq : (⟨(C.comp m f hmf, γ), hcomp⟩ : (Pullback2Cat (disc2Functor F) Y.proj).Cell2) =
            (Pullback2Cat (disc2Functor F) Y.proj).hcomp
              ⟨(m, Y.dom.id2 (Y.dom.id1 (Y.dom.src1 (Y.dom.src2 γ)))),
                hm.trans ((Y.proj.map1_id _).symm.trans (Y.proj.map2_id _).symm)⟩
              ⟨(f, γ), hf⟩ hPb :=
          Subtype.ext (Prod.ext rfl (Y.dom.id2_id1_hcomp γ ((congrArg Y.dom.tgt1 (Y.dom.src2_id _)).trans (Y.dom.tgt1_id _))).symm)
        have hId2 : G.functor.map2
            ⟨(m, Y.dom.id2 (Y.dom.id1 (Y.dom.src1 (Y.dom.src2 γ)))),
              hm.trans ((Y.proj.map1_id _).symm.trans (Y.proj.map2_id _).symm)⟩ =
            Q.dom.id2 (G.functor.map1 ⟨(m, Y.dom.id1 (Y.dom.src1 (Y.dom.src2 γ))),
              hm.trans (Y.proj.map1_id _).symm⟩) :=
          G.functor.map2_id ⟨(m, Y.dom.id1 (Y.dom.src1 (Y.dom.src2 γ))), hm.trans (Y.proj.map1_id _).symm⟩
        exact (congrArg G.functor.map2 hEq).trans
          ((G.functor.map2_hcomp _ _ hPb (by rw [hId2]; exact hX)).trans (hcomp_congr hId2 rfl _ hX))
      Φ_post := fun f n hfn hf hn hcomp hX => by
        have hPb : (Pullback2Cat (disc2Functor F) Y.proj).tgt1
            ((Pullback2Cat (disc2Functor F) Y.proj).src2 ⟨(f, γ), hf⟩) =
            (Pullback2Cat (disc2Functor F) Y.proj).src1
              ((Pullback2Cat (disc2Functor F) Y.proj).src2
                ⟨(n, Y.dom.id2 (Y.dom.id1 (Y.dom.tgt1 (Y.dom.src2 γ)))),
                  hn.trans ((Y.proj.map1_id _).symm.trans (Y.proj.map2_id _).symm)⟩) :=
          Subtype.ext (Prod.ext hfn ((congrArg Y.dom.src1 (Y.dom.src2_id _)).trans (Y.dom.src1_id _)).symm)
        have hEq : (⟨(C.comp f n hfn, γ), hcomp⟩ : (Pullback2Cat (disc2Functor F) Y.proj).Cell2) =
            (Pullback2Cat (disc2Functor F) Y.proj).hcomp
              ⟨(f, γ), hf⟩
              ⟨(n, Y.dom.id2 (Y.dom.id1 (Y.dom.tgt1 (Y.dom.src2 γ)))),
                hn.trans ((Y.proj.map1_id _).symm.trans (Y.proj.map2_id _).symm)⟩ hPb :=
          Subtype.ext (Prod.ext rfl (Y.dom.hcomp_id2_id1 γ ((congrArg Y.dom.src1 (Y.dom.src2_id _)).trans (Y.dom.src1_id _)).symm).symm)
        have hId2 : G.functor.map2
            ⟨(n, Y.dom.id2 (Y.dom.id1 (Y.dom.tgt1 (Y.dom.src2 γ)))),
              hn.trans ((Y.proj.map1_id _).symm.trans (Y.proj.map2_id _).symm)⟩ =
            Q.dom.id2 (G.functor.map1 ⟨(n, Y.dom.id1 (Y.dom.tgt1 (Y.dom.src2 γ))),
              hn.trans (Y.proj.map1_id _).symm⟩) :=
          G.functor.map2_id ⟨(n, Y.dom.id1 (Y.dom.tgt1 (Y.dom.src2 γ))), hn.trans (Y.proj.map1_id _).symm⟩
        exact (congrArg G.functor.map2 hEq).trans
          ((G.functor.map2_hcomp _ _ hPb (by rw [hId2]; exact hX)).trans (hcomp_congr rfl hId2 _ hX)) }
  { functor :=
      { mapObj := mapO
        map1 := map1
        map2 := map2
        map1_src := fun _ => rfl
        map1_tgt := fun _ => rfl
        map1_id := fun y => by
          refine DiscPiCell1.ext F Q (Y.proj.map1_id y) (congrArg mapO (Y.dom.src1_id y)) (congrArg mapO (Y.dom.tgt1_id y)) ?_
          intro f hf1 hf2; rfl
        map1_comp := fun k1 k2 h12 h' => by
          refine DiscPiCell1.ext F Q (Y.proj.map1_comp k1 k2 h12 _)
            (congrArg mapO (Y.dom.src1_comp k1 k2 h12)) (congrArg mapO (Y.dom.tgt1_comp k1 k2 h12)) ?_
          intro w hw1 hw2
          let F0 := Classical.choice (hC w (Y.proj.map1 k1) (Y.proj.map1 k2) _ hw2).1
          have hPb : (Pullback2Cat (disc2Functor F) Y.proj).tgt1 ⟨(F0.f, k1), F0.map_f⟩ =
              (Pullback2Cat (disc2Functor F) Y.proj).src1 ⟨(F0.g, k2), F0.map_g⟩ :=
            Subtype.ext (Prod.ext F0.comp_ok h12)
          have hEq : (⟨(w, Y.dom.comp1 k1 k2 h12), hw1⟩ : (Pullback2Cat (disc2Functor F) Y.proj).Cell1) =
              (Pullback2Cat (disc2Functor F) Y.proj).comp1 ⟨(F0.f, k1), F0.map_f⟩ ⟨(F0.g, k2), F0.map_g⟩ hPb :=
            Subtype.ext (Prod.ext F0.eq_w.symm rfl)
          exact ((congrArg G.functor.map1 hEq).trans (G.functor.map1_comp _ _ hPb _)).trans
            (discPiComp1_eval F Q hC (map1 k1) (map1 k2) h' hw2 F0).symm
        map2_src := fun _ => rfl
        map2_tgt := fun _ => rfl
        map2_id := fun k => by
          refine DiscPiCell2.ext F Q (Y.proj.map2_id k) (congrArg map1 (Y.dom.src2_id k)) (congrArg map1 (Y.dom.tgt2_id k)) ?_
          intro f hf1 hf2
          exact G.functor.map2_id ⟨(f, k), hf2⟩
        map2_vcomp := fun γ1 γ2 h12 h' => by
          refine DiscPiCell2.ext F Q (Y.proj.map2_vcomp γ1 γ2 h12 ((Y.proj.map2_tgt γ1).trans ((congrArg Y.proj.map1 h12).trans ((Y.proj.map2_src γ2).symm))))
            (congrArg map1 (Y.dom.src2_vcomp γ1 γ2 h12)) (congrArg map1 (Y.dom.tgt2_vcomp γ1 γ2 h12)) ?_
          intro f hf1 hf2
          have hPb : (Pullback2Cat (disc2Functor F) Y.proj).tgt2 ⟨(f, γ1), hf2⟩ =
              (Pullback2Cat (disc2Functor F) Y.proj).src2 ⟨(f, γ2), hf2.trans ((Y.proj.map2_tgt γ1).trans ((congrArg Y.proj.map1 h12).trans (Y.proj.map2_src γ2).symm))⟩ :=
            Subtype.ext (Prod.ext rfl h12)
          exact G.functor.map2_vcomp ⟨(f, γ1), hf2⟩ ⟨(f, γ2), _⟩ hPb _
        map2_hcomp := fun γ1 γ2 h12 h' => by
          refine DiscPiCell2.ext F Q (Y.proj.map2_hcomp γ1 γ2 h12 _)
            (by
              apply DiscPiCell1.ext F Q
              · exact (congrArg Y.proj.map1 (Y.dom.src2_hcomp γ1 γ2 h12)).trans (Y.proj.map1_comp _ _ h12 _)
              · exact congrArg mapO ((congrArg Y.dom.src1 (Y.dom.src2_hcomp γ1 γ2 h12)).trans (Y.dom.src1_comp _ _ h12))
              · exact congrArg mapO ((congrArg Y.dom.tgt1 (Y.dom.src2_hcomp γ1 γ2 h12)).trans (Y.dom.tgt1_comp _ _ h12))
              · intro w hw1 hw2
                let F0 := Classical.choice (hC w (Y.proj.map1 (Y.dom.src2 γ1)) (Y.proj.map1 (Y.dom.src2 γ2)) _ hw2).1
                have hPb : (Pullback2Cat (disc2Functor F) Y.proj).tgt1 ⟨(F0.f, Y.dom.src2 γ1), F0.map_f⟩ =
                    (Pullback2Cat (disc2Functor F) Y.proj).src1 ⟨(F0.g, Y.dom.src2 γ2), F0.map_g⟩ :=
                  Subtype.ext (Prod.ext F0.comp_ok h12)
                have hEq : (⟨(w, Y.dom.src2 (Y.dom.hcomp γ1 γ2 h12)), hw1⟩ : (Pullback2Cat (disc2Functor F) Y.proj).Cell1) =
                    (Pullback2Cat (disc2Functor F) Y.proj).comp1 ⟨(F0.f, Y.dom.src2 γ1), F0.map_f⟩ ⟨(F0.g, Y.dom.src2 γ2), F0.map_g⟩ hPb :=
                  Subtype.ext (Prod.ext F0.eq_w.symm (Y.dom.src2_hcomp γ1 γ2 h12))
                exact ((congrArg G.functor.map1 hEq).trans (G.functor.map1_comp _ _ hPb _)).trans
                  (discPiComp1_eval F Q hC (map1 (Y.dom.src2 γ1)) (map1 (Y.dom.src2 γ2)) h' hw2 F0).symm)
            (by
              have h12' : Y.dom.tgt1 (Y.dom.tgt2 γ1) = Y.dom.src1 (Y.dom.tgt2 γ2) :=
                (Y.dom.tgt1_src2_eq_tgt2 γ1).symm.trans (h12.trans (Y.dom.src1_src2_eq_tgt2 γ2))
              have ht_ok : (map1 (Y.dom.tgt2 γ1)).t = (map1 (Y.dom.tgt2 γ2)).s := congrArg mapO h12'
              apply DiscPiCell1.ext F Q
              · exact (congrArg Y.proj.map1 (Y.dom.tgt2_hcomp γ1 γ2 h12 h12')).trans (Y.proj.map1_comp _ _ h12' _)
              · exact congrArg mapO ((congrArg Y.dom.src1 (Y.dom.tgt2_hcomp γ1 γ2 h12 h12')).trans (Y.dom.src1_comp _ _ h12'))
              · exact congrArg mapO ((congrArg Y.dom.tgt1 (Y.dom.tgt2_hcomp γ1 γ2 h12 h12')).trans (Y.dom.tgt1_comp _ _ h12'))
              · intro w hw1 hw2
                let F0 := Classical.choice (hC w (Y.proj.map1 (Y.dom.tgt2 γ1)) (Y.proj.map1 (Y.dom.tgt2 γ2)) _ hw2).1
                have hPb : (Pullback2Cat (disc2Functor F) Y.proj).tgt1 ⟨(F0.f, Y.dom.tgt2 γ1), F0.map_f⟩ =
                    (Pullback2Cat (disc2Functor F) Y.proj).src1 ⟨(F0.g, Y.dom.tgt2 γ2), F0.map_g⟩ :=
                  Subtype.ext (Prod.ext F0.comp_ok h12')
                have hEq : (⟨(w, Y.dom.tgt2 (Y.dom.hcomp γ1 γ2 h12)), hw1⟩ : (Pullback2Cat (disc2Functor F) Y.proj).Cell1) =
                    (Pullback2Cat (disc2Functor F) Y.proj).comp1 ⟨(F0.f, Y.dom.tgt2 γ1), F0.map_f⟩ ⟨(F0.g, Y.dom.tgt2 γ2), F0.map_g⟩ hPb :=
                  Subtype.ext (Prod.ext F0.eq_w.symm (Y.dom.tgt2_hcomp γ1 γ2 h12 h12'))
                exact ((congrArg G.functor.map1 hEq).trans (G.functor.map1_comp _ _ hPb _)).trans
                  (discPiComp1_eval F Q hC (map1 (Y.dom.tgt2 γ1)) (map1 (Y.dom.tgt2 γ2)) ht_ok hw2 F0).symm) ?_
          intro w hw1 hw2
          let F0 := Classical.choice (hC w (Y.proj.map2 γ1) (Y.proj.map2 γ2) _ hw2).1
          have hPb : (Pullback2Cat (disc2Functor F) Y.proj).tgt1
              ((Pullback2Cat (disc2Functor F) Y.proj).src2 ⟨(F0.f, γ1), F0.map_f⟩) =
              (Pullback2Cat (disc2Functor F) Y.proj).src1
              ((Pullback2Cat (disc2Functor F) Y.proj).src2 ⟨(F0.g, γ2), F0.map_g⟩) :=
            Subtype.ext (Prod.ext F0.comp_ok h12)
          have hEq : (⟨(w, Y.dom.hcomp γ1 γ2 h12), hw1⟩ : (Pullback2Cat (disc2Functor F) Y.proj).Cell2) =
              (Pullback2Cat (disc2Functor F) Y.proj).hcomp ⟨(F0.f, γ1), F0.map_f⟩ ⟨(F0.g, γ2), F0.map_g⟩ hPb :=
            Subtype.ext (Prod.ext F0.eq_w.symm rfl)
          exact ((congrArg G.functor.map2 hEq).trans (G.functor.map2_hcomp _ _ hPb _)).trans
            (discPiHcomp_eval F Q hC (map2 γ1) (map2 γ2) h' hw2 F0).symm }
    comm := Strict2Functor.ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) }

/-- Part 4 (`←`): if `disc2Functor F` is 1-cell Conduché, it is exponentiable in `2-Cat`. -/
theorem conduche1_implies_disc2_exponentiable (hC : IsConduche1 (disc2Functor F)) :
    IsExponentiable2 (disc2Functor F) := by
  intro Q
  refine ⟨DiscPiSlice F Q hC, discPiCounit F Q hC, ?_⟩
  intro Y G
  refine ⟨discPiCurry F Q hC Y G, ?_, ?_⟩
  · apply Slice2Hom.ext
    apply Strict2Functor.ext <;> intro p <;> rfl
  · intro H' hH'
    apply Slice2Hom.ext
    have hO : ∀ y, H'.functor.mapObj y = (discPiCurry F Q hC Y G).functor.mapObj y := by
      intro y
      have hd : (H'.functor.mapObj y).d = Y.proj.mapObj y :=
        congrArg (fun T : Strict2Functor _ _ => T.mapObj y) H'.comm
      apply DiscPiObj.ext F Q hd
      · intro c hc1 hc2
        have h1 := congrArg (fun K : Slice2Hom (pullback2Obj (disc2Functor F) Y) Q => K.functor.mapObj ⟨(c, y), hc2⟩) hH'
        exact h1
      · intro m hm1 hm2
        have h1 := congrArg (fun K : Slice2Hom (pullback2Obj (disc2Functor F) Y) Q => K.functor.map1 ⟨(m, Y.dom.id1 y), hm2.trans (Y.proj.map1_id y).symm⟩) hH'
        have hId := H'.functor.map1_id y
        have h2 : (H'.functor.mapObj y).mor m hm1 =
            (H'.functor.map1 (Y.dom.id1 y)).η m (hm2.trans ((Y.proj.map1_id y).symm.trans (congrArg (fun T : Strict2Functor _ _ => T.map1 (Y.dom.id1 y)) H'.comm.symm))) :=
          discPiCell1_η_congr F Q hId.symm rfl hm1 _
        exact h2.trans h1
    have h1 : ∀ k, H'.functor.map1 k = (discPiCurry F Q hC Y G).functor.map1 k := by
      intro k
      have hu : (H'.functor.map1 k).u = Y.proj.map1 k :=
        congrArg (fun T : Strict2Functor _ _ => T.map1 k) H'.comm
      apply DiscPiCell1.ext F Q hu
        ((H'.functor.map1_src k).trans (hO (Y.dom.src1 k)))
        ((H'.functor.map1_tgt k).trans (hO (Y.dom.tgt1 k)))
      intro f hf1 hf2
      exact congrArg (fun K : Slice2Hom (pullback2Obj (disc2Functor F) Y) Q => K.functor.map1 ⟨(f, k), hf2⟩) hH'
    have h2 : ∀ γ, H'.functor.map2 γ = (discPiCurry F Q hC Y G).functor.map2 γ := by
      intro γ
      have hu : (H'.functor.map2 γ).u = Y.proj.map2 γ :=
        congrArg (fun T : Strict2Functor _ _ => T.map2 γ) H'.comm
      apply DiscPiCell2.ext F Q hu
        ((H'.functor.map2_src γ).trans (h1 (Y.dom.src2 γ)))
        ((H'.functor.map2_tgt γ).trans (h1 (Y.dom.tgt2 γ)))
      intro f hf1 hf2
      exact congrArg (fun K : Slice2Hom (pullback2Obj (disc2Functor F) Y) Q => K.functor.map2 ⟨(f, γ), hf2⟩) hH'
    exact Strict2Functor.ext hO h1 h2

end Part4

section Part5

variable {E B : Strict2Cat.{u}} (P : Strict2Functor E B)

/-- Unique 1-cell lift for a discrete 2-opfibration. -/
noncomputable def opfibLift1 (hOp : IsDiscrete2Opfib P) (e0 : E.Obj) (u : B.Cell1)
    (hu : B.src1 u = P.mapObj e0) : E.Cell1 :=
  Classical.choose (hOp.1 e0 u hu)

theorem opfibLift1_src (hOp : IsDiscrete2Opfib P) (e0 : E.Obj) (u : B.Cell1)
    (hu : B.src1 u = P.mapObj e0) : E.src1 (opfibLift1 P hOp e0 u hu) = e0 :=
  (Classical.choose_spec (hOp.1 e0 u hu)).1.1

theorem opfibLift1_map (hOp : IsDiscrete2Opfib P) (e0 : E.Obj) (u : B.Cell1)
    (hu : B.src1 u = P.mapObj e0) : P.map1 (opfibLift1 P hOp e0 u hu) = u :=
  (Classical.choose_spec (hOp.1 e0 u hu)).1.2

theorem opfibLift1_uniq (hOp : IsDiscrete2Opfib P) {f1 f2 : E.Cell1}
    (hsrc : E.src1 f1 = E.src1 f2) (hmap : P.map1 f1 = P.map1 f2) : f1 = f2 := by
  have hu : B.src1 (P.map1 f2) = P.mapObj (E.src1 f2) := P.map1_src f2
  have hU := (Classical.choose_spec (hOp.1 (E.src1 f2) (P.map1 f2) hu)).2
  exact (hU f1 ⟨hsrc, hmap⟩).trans (hU f2 ⟨rfl, rfl⟩).symm

/-- Unique 2-cell lift for a discrete 2-opfibration. -/
noncomputable def opfibLift2 (hOp : IsDiscrete2Opfib P) (f : E.Cell1) (θ : B.Cell2)
    (hθ : B.src2 θ = P.map1 f) : E.Cell2 :=
  Classical.choose (hOp.2 f θ hθ)

theorem opfibLift2_src (hOp : IsDiscrete2Opfib P) (f : E.Cell1) (θ : B.Cell2)
    (hθ : B.src2 θ = P.map1 f) : E.src2 (opfibLift2 P hOp f θ hθ) = f :=
  (Classical.choose_spec (hOp.2 f θ hθ)).1.1

theorem opfibLift2_map (hOp : IsDiscrete2Opfib P) (f : E.Cell1) (θ : B.Cell2)
    (hθ : B.src2 θ = P.map1 f) : P.map2 (opfibLift2 P hOp f θ hθ) = θ :=
  (Classical.choose_spec (hOp.2 f θ hθ)).1.2

theorem opfibLift2_uniq (hOp : IsDiscrete2Opfib P) {α1 α2 : E.Cell2}
    (hsrc : E.src2 α1 = E.src2 α2) (hmap : P.map2 α1 = P.map2 α2) : α1 = α2 := by
  have hθ : B.src2 (P.map2 α2) = P.map1 (E.src2 α2) := P.map2_src α2
  have hU := (Classical.choose_spec (hOp.2 (E.src2 α2) (P.map2 α2) hθ)).2
  exact (hU α1 ⟨hsrc, hmap⟩).trans (hU α2 ⟨rfl, rfl⟩).symm

/-- Any 1-cell over an identity 1-cell is an identity 1-cell. -/
theorem opfib_fiber1_eq_id (hOp : IsDiscrete2Opfib P) {f : E.Cell1} {b : B.Obj}
    (hf : P.map1 f = B.id1 b) : f = E.id1 (E.src1 f) := by
  have hb : P.mapObj (E.src1 f) = b :=
    (P.map1_src f).symm.trans ((congrArg B.src1 hf).trans (B.src1_id b))
  exact opfibLift1_uniq P hOp (E.src1_id (E.src1 f)).symm
    (hf.trans ((congrArg B.id1 hb.symm).trans (P.map1_id (E.src1 f)).symm))

/-- Any 2-cell over an identity 2-cell is an identity 2-cell. -/
theorem opfib_fiber2_eq_id (hOp : IsDiscrete2Opfib P) {α : E.Cell2} {u : B.Cell1}
    (hα : P.map2 α = B.id2 u) : α = E.id2 (E.src2 α) := by
  have hu : P.map1 (E.src2 α) = u :=
    (P.map2_src α).symm.trans ((congrArg B.src2 hα).trans (B.src2_id u))
  exact opfibLift2_uniq P hOp (E.src2_id (E.src2 α)).symm
    (hα.trans ((congrArg B.id2 hu.symm).trans (P.map2_id (E.src2 α)).symm))

/-- Unique 1-cell factorization in a discrete 2-opfibration. -/
noncomputable def opfibFact1 (hOp : IsDiscrete2Opfib P) (w : E.Cell1)
    (u v : B.Cell1) (huv : B.tgt1 u = B.src1 v) (hw : P.map1 w = B.comp1 u v huv) :
    Fact1 P w u v :=
  have hu : B.src1 u = P.mapObj (E.src1 w) :=
    (B.src1_comp u v huv).symm.trans ((congrArg B.src1 hw.symm).trans (P.map1_src w))
  let f := opfibLift1 P hOp (E.src1 w) u hu
  have hv : B.src1 v = P.mapObj (E.tgt1 f) :=
    huv.symm.trans ((congrArg B.tgt1 (opfibLift1_map P hOp (E.src1 w) u hu).symm).trans (P.map1_tgt f))
  let g := opfibLift1 P hOp (E.tgt1 f) v hv
  have hfg : E.tgt1 f = E.src1 g := (opfibLift1_src P hOp (E.tgt1 f) v hv).symm
  { f := f
    g := g
    comp_ok := hfg
    eq_w := opfibLift1_uniq P hOp
      ((E.src1_comp f g hfg).trans (opfibLift1_src P hOp (E.src1 w) u hu))
      ((P.map1_comp f g hfg (by rw [opfibLift1_map, opfibLift1_map]; exact huv)).trans
        ((comp1_congr (opfibLift1_map P hOp _ _ _) (opfibLift1_map P hOp _ _ _) _ huv).trans hw.symm))
    map_f := opfibLift1_map P hOp (E.src1 w) u hu
    map_g := opfibLift1_map P hOp (E.tgt1 f) v hv }

theorem opfibFact1_uniq (hOp : IsDiscrete2Opfib P) {w : E.Cell1} {u v : B.Cell1}
    (F1 F2 : Fact1 P w u v) : F1.f = F2.f ∧ F1.g = F2.g := by
  have hf : F1.f = F2.f := opfibLift1_uniq P hOp
    (((E.src1_comp F1.f F1.g F1.comp_ok).symm.trans (congrArg E.src1 F1.eq_w)).trans
      ((congrArg E.src1 F2.eq_w.symm).trans (E.src1_comp F2.f F2.g F2.comp_ok)))
    (F1.map_f.trans F2.map_f.symm)
  have hg : F1.g = F2.g := opfibLift1_uniq P hOp
    (F1.comp_ok.symm.trans ((congrArg E.tgt1 hf).trans F2.comp_ok))
    (F1.map_g.trans F2.map_g.symm)
  exact ⟨hf, hg⟩

/-- Unique vertical 2-cell factorization in a discrete 2-opfibration. -/
noncomputable def opfibFact2V (hOp : IsDiscrete2Opfib P) (γ : E.Cell2)
    (θ1 θ2 : B.Cell2) (h12 : B.tgt2 θ1 = B.src2 θ2) (hγ : P.map2 γ = B.vcomp θ1 θ2 h12) :
    Fact2Vert P γ θ1 θ2 :=
  have hθ1 : B.src2 θ1 = P.map1 (E.src2 γ) :=
    (B.src2_vcomp θ1 θ2 h12).symm.trans ((congrArg B.src2 hγ.symm).trans (P.map2_src γ))
  let α := opfibLift2 P hOp (E.src2 γ) θ1 hθ1
  have hθ2 : B.src2 θ2 = P.map1 (E.tgt2 α) :=
    h12.symm.trans ((congrArg B.tgt2 (opfibLift2_map P hOp (E.src2 γ) θ1 hθ1).symm).trans (P.map2_tgt α))
  let β := opfibLift2 P hOp (E.tgt2 α) θ2 hθ2
  have hαβ : E.tgt2 α = E.src2 β := (opfibLift2_src P hOp (E.tgt2 α) θ2 hθ2).symm
  { α := α
    β := β
    vcomp_ok := hαβ
    eq_γ := opfibLift2_uniq P hOp
      ((E.src2_vcomp α β hαβ).trans (opfibLift2_src P hOp (E.src2 γ) θ1 hθ1))
      ((P.map2_vcomp α β hαβ (by rw [opfibLift2_map, opfibLift2_map]; exact h12)).trans
        ((vcomp_congr (opfibLift2_map P hOp _ _ _) (opfibLift2_map P hOp _ _ _) _ h12).trans hγ.symm))
    map_α := opfibLift2_map P hOp (E.src2 γ) θ1 hθ1
    map_β := opfibLift2_map P hOp (E.tgt2 α) θ2 hθ2 }

theorem opfibFact2V_uniq (hOp : IsDiscrete2Opfib P) {γ : E.Cell2} {θ1 θ2 : B.Cell2}
    (F1 F2 : Fact2Vert P γ θ1 θ2) : F1.α = F2.α ∧ F1.β = F2.β := by
  have hα : F1.α = F2.α := opfibLift2_uniq P hOp
    (((E.src2_vcomp F1.α F1.β F1.vcomp_ok).symm.trans (congrArg E.src2 F1.eq_γ)).trans
      ((congrArg E.src2 F2.eq_γ.symm).trans (E.src2_vcomp F2.α F2.β F2.vcomp_ok)))
    (F1.map_α.trans F2.map_α.symm)
  have hβ : F1.β = F2.β := opfibLift2_uniq P hOp
    (F1.vcomp_ok.symm.trans ((congrArg E.tgt2 hα).trans F2.vcomp_ok))
    (F1.map_β.trans F2.map_β.symm)
  exact ⟨hα, hβ⟩

/-- A horizontal 2-cell factorization of `γ` over `(θ1, θ2)`. -/
structure Fact2H (γ : E.Cell2) (θ1 θ2 : B.Cell2) where
  α : E.Cell2
  β : E.Cell2
  hcomp_ok : E.tgt1 (E.src2 α) = E.src1 (E.src2 β)
  eq_γ : E.hcomp α β hcomp_ok = γ
  map_α : P.map2 α = θ1
  map_β : P.map2 β = θ2

/-- Unique horizontal 2-cell factorization in a discrete 2-opfibration. -/
noncomputable def opfibFact2H (hOp : IsDiscrete2Opfib P) (γ : E.Cell2)
    (θ1 θ2 : B.Cell2) (h12 : B.tgt1 (B.src2 θ1) = B.src1 (B.src2 θ2))
    (hγ : P.map2 γ = B.hcomp θ1 θ2 h12) : Fact2H P γ θ1 θ2 :=
  have hSrc : P.map1 (E.src2 γ) = B.comp1 (B.src2 θ1) (B.src2 θ2) h12 :=
    (P.map2_src γ).symm.trans ((congrArg B.src2 hγ).trans (B.src2_hcomp θ1 θ2 h12))
  let F1 := opfibFact1 P hOp (E.src2 γ) (B.src2 θ1) (B.src2 θ2) h12 hSrc
  let α := opfibLift2 P hOp F1.f θ1 F1.map_f.symm
  let β := opfibLift2 P hOp F1.g θ2 F1.map_g.symm
  have hαβ : E.tgt1 (E.src2 α) = E.src1 (E.src2 β) := by
    rw [opfibLift2_src, opfibLift2_src]; exact F1.comp_ok
  { α := α
    β := β
    hcomp_ok := hαβ
    eq_γ := opfibLift2_uniq P hOp
      ((E.src2_hcomp α β hαβ).trans
        ((comp1_congr (opfibLift2_src P hOp _ _ _) (opfibLift2_src P hOp _ _ _) hαβ F1.comp_ok).trans F1.eq_w))
      ((P.map2_hcomp α β hαβ (by rw [opfibLift2_map, opfibLift2_map]; exact h12)).trans
        ((hcomp_congr (opfibLift2_map P hOp _ _ _) (opfibLift2_map P hOp _ _ _) _ h12).trans hγ.symm))
    map_α := opfibLift2_map P hOp F1.f θ1 F1.map_f.symm
    map_β := opfibLift2_map P hOp F1.g θ2 F1.map_g.symm }

theorem opfibFact2H_uniq (hOp : IsDiscrete2Opfib P) {γ : E.Cell2} {θ1 θ2 : B.Cell2}
    (F1 F2 : Fact2H P γ θ1 θ2) : F1.α = F2.α ∧ F1.β = F2.β := by
  let h1 : Fact1 P (E.src2 γ) (B.src2 θ1) (B.src2 θ2) :=
    ⟨E.src2 F1.α, E.src2 F1.β, F1.hcomp_ok,
      (E.src2_hcomp F1.α F1.β F1.hcomp_ok).symm.trans (congrArg E.src2 F1.eq_γ),
      (P.map2_src F1.α).symm.trans (congrArg B.src2 F1.map_α),
      (P.map2_src F1.β).symm.trans (congrArg B.src2 F1.map_β)⟩
  let h2 : Fact1 P (E.src2 γ) (B.src2 θ1) (B.src2 θ2) :=
    ⟨E.src2 F2.α, E.src2 F2.β, F2.hcomp_ok,
      (E.src2_hcomp F2.α F2.β F2.hcomp_ok).symm.trans (congrArg E.src2 F2.eq_γ),
      (P.map2_src F2.α).symm.trans (congrArg B.src2 F2.map_α),
      (P.map2_src F2.β).symm.trans (congrArg B.src2 F2.map_β)⟩
  have hSrc := opfibFact1_uniq P hOp h1 h2
  exact ⟨opfibLift2_uniq P hOp hSrc.1 (F1.map_α.trans F2.map_α.symm),
    opfibLift2_uniq P hOp hSrc.2 (F1.map_β.trans F2.map_β.symm)⟩

variable (Q : Slice2Obj E)

/-- Object of `Π_P(Q)` for a discrete 2-opfibration `P`: a section over the fiber `P⁻¹(b)`. -/
structure OpfibPiObj where
  b : B.Obj
  obj : ∀ e : E.Obj, P.mapObj e = b → Q.dom.Obj
  obj_proj : ∀ e he, Q.proj.mapObj (obj e he) = e

theorem OpfibPiObj.ext {x y : OpfibPiObj P Q}
    (hb : x.b = y.b) (hObj : ∀ e he1 he2, x.obj e he1 = y.obj e he2) : x = y := by
  cases x; cases y; dsimp at hb; subst hb
  have h1 : _ = _ := funext fun e => funext fun he => hObj e he he
  subst h1; rfl

/-- 1-cell of `Π_P(Q)` over `u : B.Cell1` from `s` to `t`. -/
structure OpfibPiCell1 where
  u : B.Cell1
  s : OpfibPiObj P Q
  t : OpfibPiObj P Q
  s_b : s.b = B.src1 u
  t_b : t.b = B.tgt1 u
  η : ∀ f : E.Cell1, P.map1 f = u → Q.dom.Cell1
  η_proj : ∀ f hf, Q.proj.map1 (η f hf) = f
  η_src : ∀ f hf, Q.dom.src1 (η f hf) =
    s.obj (E.src1 f) ((P.map1_src f).symm.trans ((congrArg B.src1 hf).trans s_b.symm))
  η_tgt : ∀ f hf, Q.dom.tgt1 (η f hf) =
    t.obj (E.tgt1 f) ((P.map1_tgt f).symm.trans ((congrArg B.tgt1 hf).trans t_b.symm))

theorem OpfibPiCell1.ext {p q : OpfibPiCell1 P Q}
    (hu : p.u = q.u) (hs : p.s = q.s) (ht : p.t = q.t)
    (hη : ∀ f hf1 hf2, p.η f hf1 = q.η f hf2) : p = q := by
  cases p; cases q; dsimp at hu hs ht; subst hu; subst hs; subst ht
  have h1 : _ = _ := funext fun f => funext fun hf => hη f hf hf
  subst h1; rfl

/-- 2-cell of `Π_P(Q)` over `θ : B.Cell2` from `s1` to `t1`. -/
structure OpfibPiCell2 where
  θ : B.Cell2
  s1 : OpfibPiCell1 P Q
  t1 : OpfibPiCell1 P Q
  s1_u : s1.u = B.src2 θ
  t1_u : t1.u = B.tgt2 θ
  s1_s : s1.s = t1.s
  s1_t : s1.t = t1.t
  Φ : ∀ α : E.Cell2, P.map2 α = θ → Q.dom.Cell2
  Φ_proj : ∀ α hα, Q.proj.map2 (Φ α hα) = α
  Φ_src : ∀ α hα, Q.dom.src2 (Φ α hα) =
    s1.η (E.src2 α) ((P.map2_src α).symm.trans ((congrArg B.src2 hα).trans s1_u.symm))
  Φ_tgt : ∀ α hα, Q.dom.tgt2 (Φ α hα) =
    t1.η (E.tgt2 α) ((P.map2_tgt α).symm.trans ((congrArg B.tgt2 hα).trans t1_u.symm))

theorem OpfibPiCell2.ext {A C2 : OpfibPiCell2 P Q}
    (hθ : A.θ = C2.θ) (hs : A.s1 = C2.s1) (ht : A.t1 = C2.t1)
    (hΦ : ∀ α hα1 hα2, A.Φ α hα1 = C2.Φ α hα2) : A = C2 := by
  cases A; cases C2; dsimp at hθ hs ht; subst hθ; subst hs; subst ht
  have h1 : _ = _ := funext fun α => funext fun hα => hΦ α hα hα
  subst h1; rfl


theorem opfibPiObj_obj_congr {x y : OpfibPiObj P Q} {e1 e2 : E.Obj}
    (hxy : x = y) (he : e1 = e2) (h1 : P.mapObj e1 = x.b) (h2 : P.mapObj e2 = y.b) :
    x.obj e1 h1 = y.obj e2 h2 := by
  subst hxy; subst he; rfl

theorem opfibPiCell1_η_congr {p q : OpfibPiCell1 P Q} {f1 f2 : E.Cell1}
    (hpq : p = q) (hf : f1 = f2) (h1 : P.map1 f1 = p.u) (h2 : P.map1 f2 = q.u) :
    p.η f1 h1 = q.η f2 h2 := by
  subst hpq; subst hf; rfl

theorem opfibPiCell2_Φ_congr {A C2 : OpfibPiCell2 P Q} {α1 α2 : E.Cell2}
    (hAC : A = C2) (hα : α1 = α2) (h1 : P.map2 α1 = A.θ) (h2 : P.map2 α2 = C2.θ) :
    A.Φ α1 h1 = C2.Φ α2 h2 := by
  subst hAC; subst hα; rfl

/-- Identity 1-cell in `Π_P(Q)` for a discrete 2-opfibration. -/
def opfibPiId1 (hOp : IsDiscrete2Opfib P) (x : OpfibPiObj P Q) : OpfibPiCell1 P Q where
  u := B.id1 x.b
  s := x
  t := x
  s_b := (B.src1_id x.b).symm
  t_b := (B.tgt1_id x.b).symm
  η f hf := Q.dom.id1 (x.obj (E.src1 f) ((P.map1_src f).symm.trans ((congrArg B.src1 hf).trans (B.src1_id x.b))))
  η_proj _ hf :=
    (Q.proj.map1_id _).trans ((congrArg E.id1 (x.obj_proj _ _)).trans (opfib_fiber1_eq_id P hOp hf).symm)
  η_src _ _ := Q.dom.src1_id _
  η_tgt f hf :=
    (Q.dom.tgt1_id _).trans (opfibPiObj_obj_congr P Q rfl
      ((congrArg E.tgt1 (opfib_fiber1_eq_id P hOp hf)).trans (E.tgt1_id (E.src1 f))).symm _ _)

/-- Composition of 1-cells in `Π_P(Q)` for a discrete 2-opfibration. -/
noncomputable def opfibPiComp1 (hOp : IsDiscrete2Opfib P)
    (p q : OpfibPiCell1 P Q) (hpq : p.t = q.s) : OpfibPiCell1 P Q :=
  have huv : B.tgt1 p.u = B.src1 q.u := p.t_b.symm.trans ((congrArg OpfibPiObj.b hpq).trans q.s_b)
  { u := B.comp1 p.u q.u huv
    s := p.s
    t := q.t
    s_b := p.s_b.trans (B.src1_comp p.u q.u huv).symm
    t_b := q.t_b.trans (B.tgt1_comp p.u q.u huv).symm
    η := fun w hw =>
      let F0 := opfibFact1 P hOp w p.u q.u huv hw
      Q.dom.comp1 (p.η F0.f F0.map_f) (q.η F0.g F0.map_g)
        ((p.η_tgt F0.f F0.map_f).trans
          ((opfibPiObj_obj_congr P Q hpq F0.comp_ok _ _).trans (q.η_src F0.g F0.map_g).symm))
    η_proj := fun w hw => by
      let F0 := opfibFact1 P hOp w p.u q.u huv hw
      refine (Q.proj.map1_comp _ _ _ (by rw [p.η_proj, q.η_proj]; exact F0.comp_ok)).trans ?_
      exact (comp1_congr (p.η_proj F0.f F0.map_f) (q.η_proj F0.g F0.map_g) _ F0.comp_ok).trans F0.eq_w
    η_src := fun w hw => by
      let F0 := opfibFact1 P hOp w p.u q.u huv hw
      exact (Q.dom.src1_comp _ _ _).trans ((p.η_src F0.f F0.map_f).trans
        (opfibPiObj_obj_congr P Q rfl ((E.src1_comp F0.f F0.g F0.comp_ok).symm.trans (congrArg E.src1 F0.eq_w)) _ _))
    η_tgt := fun w hw => by
      let F0 := opfibFact1 P hOp w p.u q.u huv hw
      exact (Q.dom.tgt1_comp _ _ _).trans ((q.η_tgt F0.g F0.map_g).trans
        (opfibPiObj_obj_congr P Q rfl ((E.tgt1_comp F0.f F0.g F0.comp_ok).symm.trans (congrArg E.tgt1 F0.eq_w)) _ _)) }

theorem opfibPiComp1_eval (hOp : IsDiscrete2Opfib P)
    (p q : OpfibPiCell1 P Q) (hpq : p.t = q.s)
    {w : E.Cell1} (hw : P.map1 w = (opfibPiComp1 P Q hOp p q hpq).u)
    (F1 : Fact1 P w p.u q.u) :
    (opfibPiComp1 P Q hOp p q hpq).η w hw =
      Q.dom.comp1 (p.η F1.f F1.map_f) (q.η F1.g F1.map_g)
        ((p.η_tgt F1.f F1.map_f).trans
          ((opfibPiObj_obj_congr P Q hpq F1.comp_ok _ _).trans (q.η_src F1.g F1.map_g).symm)) := by
  have hU := opfibFact1_uniq P hOp (opfibFact1 P hOp w p.u q.u _ hw) F1
  exact comp1_congr (opfibPiCell1_η_congr P Q rfl hU.1 _ _) (opfibPiCell1_η_congr P Q rfl hU.2 _ _) _ _

/-- Identity 2-cell in `Π_P(Q)` for a discrete 2-opfibration. -/
def opfibPiId2 (hOp : IsDiscrete2Opfib P) (p : OpfibPiCell1 P Q) : OpfibPiCell2 P Q where
  θ := B.id2 p.u
  s1 := p
  t1 := p
  s1_u := (B.src2_id p.u).symm
  t1_u := (B.tgt2_id p.u).symm
  s1_s := rfl
  s1_t := rfl
  Φ α hα := Q.dom.id2 (p.η (E.src2 α) ((P.map2_src α).symm.trans ((congrArg B.src2 hα).trans (B.src2_id p.u))))
  Φ_proj _ hα :=
    (Q.proj.map2_id _).trans ((congrArg E.id2 (p.η_proj _ _)).trans (opfib_fiber2_eq_id P hOp hα).symm)
  Φ_src _ _ := Q.dom.src2_id _
  Φ_tgt α hα :=
    (Q.dom.tgt2_id _).trans (opfibPiCell1_η_congr P Q rfl
      ((congrArg E.tgt2 (opfib_fiber2_eq_id P hOp hα)).trans (E.tgt2_id (E.src2 α))).symm _ _)

/-- Vertical composition of 2-cells in `Π_P(Q)` for a discrete 2-opfibration. -/
noncomputable def opfibPiVcomp (hOp : IsDiscrete2Opfib P)
    (A C2 : OpfibPiCell2 P Q) (hAC : A.t1 = C2.s1) : OpfibPiCell2 P Q :=
  have h12 : B.tgt2 A.θ = B.src2 C2.θ := A.t1_u.symm.trans ((congrArg OpfibPiCell1.u hAC).trans C2.s1_u)
  { θ := B.vcomp A.θ C2.θ h12
    s1 := A.s1
    t1 := C2.t1
    s1_u := A.s1_u.trans (B.src2_vcomp A.θ C2.θ h12).symm
    t1_u := C2.t1_u.trans (B.tgt2_vcomp A.θ C2.θ h12).symm
    s1_s := A.s1_s.trans ((congrArg OpfibPiCell1.s hAC).trans C2.s1_s)
    s1_t := A.s1_t.trans ((congrArg OpfibPiCell1.t hAC).trans C2.s1_t)
    Φ := fun γ hγ =>
      let F0 := opfibFact2V P hOp γ A.θ C2.θ h12 hγ
      Q.dom.vcomp (A.Φ F0.α F0.map_α) (C2.Φ F0.β F0.map_β)
        ((A.Φ_tgt F0.α F0.map_α).trans
          ((opfibPiCell1_η_congr P Q hAC F0.vcomp_ok _ _).trans (C2.Φ_src F0.β F0.map_β).symm))
    Φ_proj := fun γ hγ => by
      let F0 := opfibFact2V P hOp γ A.θ C2.θ h12 hγ
      refine (Q.proj.map2_vcomp _ _ _ (by rw [A.Φ_proj, C2.Φ_proj]; exact F0.vcomp_ok)).trans ?_
      exact (vcomp_congr (A.Φ_proj F0.α F0.map_α) (C2.Φ_proj F0.β F0.map_β) _ F0.vcomp_ok).trans F0.eq_γ
    Φ_src := fun γ hγ => by
      let F0 := opfibFact2V P hOp γ A.θ C2.θ h12 hγ
      exact (Q.dom.src2_vcomp _ _ _).trans ((A.Φ_src F0.α F0.map_α).trans
        (opfibPiCell1_η_congr P Q rfl ((E.src2_vcomp F0.α F0.β F0.vcomp_ok).symm.trans (congrArg E.src2 F0.eq_γ)) _ _))
    Φ_tgt := fun γ hγ => by
      let F0 := opfibFact2V P hOp γ A.θ C2.θ h12 hγ
      exact (Q.dom.tgt2_vcomp _ _ _).trans ((C2.Φ_tgt F0.β F0.map_β).trans
        (opfibPiCell1_η_congr P Q rfl ((E.tgt2_vcomp F0.α F0.β F0.vcomp_ok).symm.trans (congrArg E.tgt2 F0.eq_γ)) _ _)) }

theorem opfibPiVcomp_eval (hOp : IsDiscrete2Opfib P)
    (A C2 : OpfibPiCell2 P Q) (hAC : A.t1 = C2.s1)
    {γ : E.Cell2} (hγ : P.map2 γ = (opfibPiVcomp P Q hOp A C2 hAC).θ)
    (F1 : Fact2Vert P γ A.θ C2.θ) :
    (opfibPiVcomp P Q hOp A C2 hAC).Φ γ hγ =
      Q.dom.vcomp (A.Φ F1.α F1.map_α) (C2.Φ F1.β F1.map_β)
        ((A.Φ_tgt F1.α F1.map_α).trans
          ((opfibPiCell1_η_congr P Q hAC F1.vcomp_ok _ _).trans (C2.Φ_src F1.β F1.map_β).symm)) := by
  have hU := opfibFact2V_uniq P hOp (opfibFact2V P hOp γ A.θ C2.θ _ hγ) F1
  exact vcomp_congr (opfibPiCell2_Φ_congr P Q rfl hU.1 _ _) (opfibPiCell2_Φ_congr P Q rfl hU.2 _ _) _ _

/-- Horizontal composition of 2-cells in `Π_P(Q)` for a discrete 2-opfibration. -/
noncomputable def opfibPiHcomp (hOp : IsDiscrete2Opfib P)
    (A C2 : OpfibPiCell2 P Q) (hAC : A.s1.t = C2.s1.s) : OpfibPiCell2 P Q :=
  have h12 : B.tgt1 (B.src2 A.θ) = B.src1 (B.src2 C2.θ) :=
    (congrArg B.tgt1 A.s1_u.symm).trans (A.s1.t_b.symm.trans ((congrArg OpfibPiObj.b hAC).trans (C2.s1.s_b.trans (congrArg B.src1 C2.s1_u))))
  have ht_ok : A.t1.t = C2.t1.s := A.s1_t.symm.trans (hAC.trans C2.s1_s)
  { θ := B.hcomp A.θ C2.θ h12
    s1 := opfibPiComp1 P Q hOp A.s1 C2.s1 hAC
    t1 := opfibPiComp1 P Q hOp A.t1 C2.t1 ht_ok
    s1_u := (comp1_congr A.s1_u C2.s1_u _ h12).trans (B.src2_hcomp A.θ C2.θ h12).symm
    t1_u := (comp1_congr A.t1_u C2.t1_u _ ((B.tgt1_src2_eq_tgt2 A.θ).symm.trans (h12.trans (B.src1_src2_eq_tgt2 C2.θ)))).trans (B.tgt2_hcomp A.θ C2.θ h12 ((B.tgt1_src2_eq_tgt2 A.θ).symm.trans (h12.trans (B.src1_src2_eq_tgt2 C2.θ)))).symm
    s1_s := A.s1_s
    s1_t := C2.s1_t
    Φ := fun γ hγ =>
      let F0 := opfibFact2H P hOp γ A.θ C2.θ h12 hγ
      Q.dom.hcomp (A.Φ F0.α F0.map_α) (C2.Φ F0.β F0.map_β)
        (by rw [A.Φ_src, C2.Φ_src, A.s1.η_tgt, C2.s1.η_src]; exact opfibPiObj_obj_congr P Q hAC F0.hcomp_ok _ _)
    Φ_proj := fun γ hγ => by
      let F0 := opfibFact2H P hOp γ A.θ C2.θ h12 hγ
      refine (Q.proj.map2_hcomp _ _ _ (by rw [A.Φ_proj, C2.Φ_proj]; exact F0.hcomp_ok)).trans ?_
      exact (hcomp_congr (A.Φ_proj F0.α F0.map_α) (C2.Φ_proj F0.β F0.map_β) _ F0.hcomp_ok).trans F0.eq_γ
    Φ_src := fun γ hγ => by
      let F0 := opfibFact2H P hOp γ A.θ C2.θ h12 hγ
      let hF1 : Fact1 P (E.src2 γ) A.s1.u C2.s1.u :=
        ⟨E.src2 F0.α, E.src2 F0.β, F0.hcomp_ok,
          (E.src2_hcomp F0.α F0.β F0.hcomp_ok).symm.trans (congrArg E.src2 F0.eq_γ),
          (P.map2_src F0.α).symm.trans ((congrArg B.src2 F0.map_α).trans A.s1_u.symm),
          (P.map2_src F0.β).symm.trans ((congrArg B.src2 F0.map_β).trans C2.s1_u.symm)⟩
      exact (Q.dom.src2_hcomp _ _ _).trans
        ((comp1_congr (A.Φ_src F0.α F0.map_α) (C2.Φ_src F0.β F0.map_β) _ _).trans
          (opfibPiComp1_eval P Q hOp A.s1 C2.s1 hAC _ hF1).symm)
    Φ_tgt := fun γ hγ => by
      let F0 := opfibFact2H P hOp γ A.θ C2.θ h12 hγ
      have hok_t : E.tgt1 (E.tgt2 F0.α) = E.src1 (E.tgt2 F0.β) :=
        (E.tgt1_src2_eq_tgt2 F0.α).symm.trans (F0.hcomp_ok.trans (E.src1_src2_eq_tgt2 F0.β))
      let hF1 : Fact1 P (E.tgt2 γ) A.t1.u C2.t1.u :=
        ⟨E.tgt2 F0.α, E.tgt2 F0.β, hok_t,
          (E.tgt2_hcomp F0.α F0.β F0.hcomp_ok hok_t).symm.trans (congrArg E.tgt2 F0.eq_γ),
          (P.map2_tgt F0.α).symm.trans ((congrArg B.tgt2 F0.map_α).trans A.t1_u.symm),
          (P.map2_tgt F0.β).symm.trans ((congrArg B.tgt2 F0.map_β).trans C2.t1_u.symm)⟩
      refine (Q.dom.tgt2_hcomp _ _ _ (by
        rw [A.Φ_tgt, C2.Φ_tgt, A.t1.η_tgt, C2.t1.η_src]; exact opfibPiObj_obj_congr P Q ht_ok hok_t _ _)).trans ?_
      exact (comp1_congr (A.Φ_tgt F0.α F0.map_α) (C2.Φ_tgt F0.β F0.map_β) _ _).trans
        (opfibPiComp1_eval P Q hOp A.t1 C2.t1 ht_ok _ hF1).symm }

theorem opfibPiHcomp_eval (hOp : IsDiscrete2Opfib P)
    (A C2 : OpfibPiCell2 P Q) (hAC : A.s1.t = C2.s1.s)
    {γ : E.Cell2} (hγ : P.map2 γ = (opfibPiHcomp P Q hOp A C2 hAC).θ)
    (F1 : Fact2H P γ A.θ C2.θ) :
    (opfibPiHcomp P Q hOp A C2 hAC).Φ γ hγ =
      Q.dom.hcomp (A.Φ F1.α F1.map_α) (C2.Φ F1.β F1.map_β)
        (by rw [A.Φ_src, C2.Φ_src, A.s1.η_tgt, C2.s1.η_src]; exact opfibPiObj_obj_congr P Q hAC F1.hcomp_ok _ _) := by
  have hU := opfibFact2H_uniq P hOp (opfibFact2H P hOp γ A.θ C2.θ _ hγ) F1
  exact hcomp_congr (opfibPiCell2_Φ_congr P Q rfl hU.1 _ _) (opfibPiCell2_Φ_congr P Q rfl hU.2 _ _) _ _

/-- The strict 2-category `Π_P(Q)` for a discrete 2-opfibration `P`. -/
noncomputable def OpfibPiCat (hOp : IsDiscrete2Opfib P) : Strict2Cat.{u} where
  Obj := OpfibPiObj P Q
  Cell1 := OpfibPiCell1 P Q
  Cell2 := OpfibPiCell2 P Q
  src1 p := p.s
  tgt1 p := p.t
  id1 := opfibPiId1 P Q hOp
  comp1 := opfibPiComp1 P Q hOp
  src1_id _ := rfl
  tgt1_id _ := rfl
  src1_comp _ _ _ := rfl
  tgt1_comp _ _ _ := rfl
  id1_comp p _ := by
    apply OpfibPiCell1.ext
    · exact comp1_id_left B p.u p.s.b p.s_b _
    · rfl
    · rfl
    · intro w hw1 hw2
      let hF1 : Fact1 P w (B.id1 p.s.b) p.u :=
        ⟨E.id1 (E.src1 w), w, E.tgt1_id (E.src1 w), E.id1_comp w (E.tgt1_id _),
          (P.map1_id (E.src1 w)).trans (congrArg B.id1 ((P.map1_src w).symm.trans ((congrArg B.src1 hw2).trans p.s_b.symm))),
          hw2⟩
      exact (opfibPiComp1_eval P Q hOp (opfibPiId1 P Q hOp p.s) p rfl hw1 hF1).trans
        (comp1_id_left Q.dom (p.η w hw2) _ ((opfibPiObj_obj_congr P Q rfl (E.src1_id _) _ _).trans (p.η_src w hw2).symm) _)
  comp1_id p _ := by
    apply OpfibPiCell1.ext
    · exact comp1_id_right B p.u p.t.b p.t_b _
    · rfl
    · rfl
    · intro w hw1 hw2
      let hF1 : Fact1 P w p.u (B.id1 p.t.b) :=
        ⟨w, E.id1 (E.tgt1 w), (E.src1_id (E.tgt1 w)).symm, E.comp1_id w (E.src1_id _).symm,
          hw2,
          (P.map1_id (E.tgt1 w)).trans (congrArg B.id1 ((P.map1_tgt w).symm.trans ((congrArg B.tgt1 hw2).trans p.t_b.symm)))⟩
      exact (opfibPiComp1_eval P Q hOp p (opfibPiId1 P Q hOp p.t) rfl hw1 hF1).trans
        (comp1_id_right Q.dom (p.η w hw2) _ ((opfibPiObj_obj_congr P Q rfl (E.src1_id _) _ _).trans (p.η_tgt w hw2).symm) _)
  comp1_assoc p q r hpq h2 hqr h4 := by
    refine OpfibPiCell1.ext P Q (B.comp1_assoc p.u q.u r.u _ _ _ _) rfl rfl ?_
    intro w hw1 hw2
    let F12 := opfibFact1 P hOp w (opfibPiComp1 P Q hOp p q hpq).u r.u _ hw1
    let F1 := opfibFact1 P hOp F12.f p.u q.u _ F12.map_f
    refine (opfibPiComp1_eval P Q hOp (opfibPiComp1 P Q hOp p q hpq) r h2 hw1 F12).trans ?_
    have h23_ok : E.tgt1 F1.g = E.src1 F12.g :=
      ((E.tgt1_comp F1.f F1.g F1.comp_ok).symm.trans (congrArg E.tgt1 F1.eq_w)).trans F12.comp_ok
    have hF23_map : P.map1 (E.comp1 F1.g F12.g h23_ok) = (opfibPiComp1 P Q hOp q r hqr).u :=
      (P.map1_comp F1.g F12.g h23_ok (by rw [F1.map_g, F12.map_g]; exact (q.t_b.symm.trans ((congrArg OpfibPiObj.b hqr).trans r.s_b)))).trans (comp1_congr F1.map_g F12.map_g _ _)
    let F_qr : Fact1 P (E.comp1 F1.g F12.g h23_ok) q.u r.u := ⟨F1.g, F12.g, h23_ok, rfl, F1.map_g, F12.map_g⟩
    have h1_23 : E.tgt1 F1.f = E.src1 (E.comp1 F1.g F12.g h23_ok) :=
      F1.comp_ok.trans (E.src1_comp F1.g F12.g h23_ok).symm
    let F_pqr : Fact1 P w p.u (opfibPiComp1 P Q hOp q r hqr).u :=
      ⟨F1.f, E.comp1 F1.g F12.g h23_ok, h1_23,
        (E.comp1_assoc F1.f F1.g F12.g F1.comp_ok (by rw [E.tgt1_comp]; exact h23_ok) h23_ok h1_23).symm.trans
          ((comp1_congr F1.eq_w rfl _ F12.comp_ok).trans F12.eq_w),
        F1.map_f, hF23_map⟩
    refine (comp1_congr (opfibPiComp1_eval P Q hOp p q hpq F12.map_f F1) rfl _ ?_).trans ?_
    · rw [Q.dom.tgt1_comp, q.η_tgt, r.η_src]; exact opfibPiObj_obj_congr P Q h2 h23_ok _ _
    refine (Q.dom.comp1_assoc _ _ _ _ _ ?_ ?_).trans ?_
    · rw [q.η_tgt, r.η_src]; exact opfibPiObj_obj_congr P Q h2 h23_ok _ _
    · rw [Q.dom.src1_comp, p.η_tgt, q.η_src]; exact opfibPiObj_obj_congr P Q hpq F1.comp_ok _ _
    exact (comp1_congr rfl (opfibPiComp1_eval P Q hOp q r hqr hF23_map F_qr).symm _ _).trans
      (opfibPiComp1_eval P Q hOp p (opfibPiComp1 P Q hOp q r hqr) h4 hw2 F_pqr).symm
  src2 A := A.s1
  tgt2 A := A.t1
  src1_src2_eq_tgt2 A := A.s1_s
  tgt1_src2_eq_tgt2 A := A.s1_t
  id2 := opfibPiId2 P Q hOp
  vcomp := opfibPiVcomp P Q hOp
  hcomp := opfibPiHcomp P Q hOp
  src2_id _ := rfl
  tgt2_id _ := rfl
  src2_vcomp _ _ _ := rfl
  tgt2_vcomp _ _ _ := rfl
  id2_vcomp A _ := by
    apply OpfibPiCell2.ext
    · exact vcomp_id_left B A.θ A.s1.u A.s1_u _
    · rfl
    · rfl
    · intro γ hγ1 hγ2
      let hF1 : Fact2Vert P γ (B.id2 A.s1.u) A.θ :=
        ⟨E.id2 (E.src2 γ), γ, E.tgt2_id (E.src2 γ), E.id2_vcomp γ (E.tgt2_id _),
          (P.map2_id (E.src2 γ)).trans (congrArg B.id2 ((P.map2_src γ).symm.trans ((congrArg B.src2 hγ2).trans A.s1_u.symm))),
          hγ2⟩
      exact (opfibPiVcomp_eval P Q hOp (opfibPiId2 P Q hOp A.s1) A rfl hγ1 hF1).trans
        (vcomp_id_left Q.dom (A.Φ γ hγ2) _ ((opfibPiCell1_η_congr P Q rfl (E.src2_id _) _ _).trans (A.Φ_src γ hγ2).symm) _)
  vcomp_id2 A _ := by
    apply OpfibPiCell2.ext
    · exact vcomp_id_right B A.θ A.t1.u A.t1_u _
    · rfl
    · rfl
    · intro γ hγ1 hγ2
      let hF1 : Fact2Vert P γ A.θ (B.id2 A.t1.u) :=
        ⟨γ, E.id2 (E.tgt2 γ), (E.src2_id (E.tgt2 γ)).symm, E.vcomp_id2 γ (E.src2_id _).symm,
          hγ2,
          (P.map2_id (E.tgt2 γ)).trans (congrArg B.id2 ((P.map2_tgt γ).symm.trans ((congrArg B.tgt2 hγ2).trans A.t1_u.symm)))⟩
      exact (opfibPiVcomp_eval P Q hOp A (opfibPiId2 P Q hOp A.t1) rfl hγ1 hF1).trans
        (vcomp_id_right Q.dom (A.Φ γ hγ2) _ ((opfibPiCell1_η_congr P Q rfl (E.src2_id _) _ _).trans (A.Φ_tgt γ hγ2).symm) _)
  vcomp_assoc A C2 G h1 h2 h3 h4 := by
    refine OpfibPiCell2.ext P Q (B.vcomp_assoc A.θ C2.θ G.θ _ _ _ _) rfl rfl ?_
    intro γ hγ1 hγ2
    let F12 := opfibFact2V P hOp γ (opfibPiVcomp P Q hOp A C2 h1).θ G.θ _ hγ1
    let F1 := opfibFact2V P hOp F12.α A.θ C2.θ _ F12.map_α
    refine (opfibPiVcomp_eval P Q hOp (opfibPiVcomp P Q hOp A C2 h1) G h2 hγ1 F12).trans ?_
    have h23_ok : E.tgt2 F1.β = E.src2 F12.β :=
      ((E.tgt2_vcomp F1.α F1.β F1.vcomp_ok).symm.trans (congrArg E.tgt2 F1.eq_γ)).trans F12.vcomp_ok
    have hF23_map : P.map2 (E.vcomp F1.β F12.β h23_ok) = (opfibPiVcomp P Q hOp C2 G h3).θ :=
      (P.map2_vcomp F1.β F12.β h23_ok (by rw [F1.map_β, F12.map_β]; exact (C2.t1_u.symm.trans ((congrArg OpfibPiCell1.u h3).trans G.s1_u)))).trans (vcomp_congr F1.map_β F12.map_β _ _)
    let F_cg : Fact2Vert P (E.vcomp F1.β F12.β h23_ok) C2.θ G.θ := ⟨F1.β, F12.β, h23_ok, rfl, F1.map_β, F12.map_β⟩
    have h1_23 : E.tgt2 F1.α = E.src2 (E.vcomp F1.β F12.β h23_ok) :=
      F1.vcomp_ok.trans (E.src2_vcomp F1.β F12.β h23_ok).symm
    let F_acg : Fact2Vert P γ A.θ (opfibPiVcomp P Q hOp C2 G h3).θ :=
      ⟨F1.α, E.vcomp F1.β F12.β h23_ok, h1_23,
        (E.vcomp_assoc F1.α F1.β F12.β F1.vcomp_ok (by rw [E.tgt2_vcomp]; exact h23_ok) h23_ok h1_23).symm.trans
          ((vcomp_congr F1.eq_γ rfl _ F12.vcomp_ok).trans F12.eq_γ),
        F1.map_α, hF23_map⟩
    refine (vcomp_congr (opfibPiVcomp_eval P Q hOp A C2 h1 F12.map_α F1) rfl _ ?_).trans ?_
    · rw [Q.dom.tgt2_vcomp, C2.Φ_tgt, G.Φ_src]; exact opfibPiCell1_η_congr P Q h2 h23_ok _ _
    refine (Q.dom.vcomp_assoc _ _ _ _ _ ?_ ?_).trans ?_
    · rw [C2.Φ_tgt, G.Φ_src]; exact opfibPiCell1_η_congr P Q h2 h23_ok _ _
    · rw [Q.dom.src2_vcomp, A.Φ_tgt, C2.Φ_src]; exact opfibPiCell1_η_congr P Q h1 F1.vcomp_ok _ _
    exact (vcomp_congr rfl (opfibPiVcomp_eval P Q hOp C2 G h3 hF23_map F_cg).symm _ _).trans
      (opfibPiVcomp_eval P Q hOp A (opfibPiVcomp P Q hOp C2 G h3) h4 hγ2 F_acg).symm
  src2_hcomp _ _ _ := rfl
  tgt2_hcomp _ _ _ _ := rfl
  hcomp_id2 p q hpq _ := by
    refine OpfibPiCell2.ext P Q (B.hcomp_id2 p.u q.u _ _) rfl rfl ?_
    intro γ hγ1 hγ2
    have hγ_id : γ = E.id2 (E.src2 γ) := opfib_fiber2_eq_id P hOp hγ2
    have hSrc : P.map1 (E.src2 γ) = B.comp1 p.u q.u _ :=
      (P.map2_src γ).symm.trans ((congrArg B.src2 hγ2).trans (B.src2_id _))
    let F1 := opfibFact1 P hOp (E.src2 γ) p.u q.u _ hSrc
    let hF2 : Fact2H P γ (B.id2 p.u) (B.id2 q.u) :=
      ⟨E.id2 F1.f, E.id2 F1.g, by rw [E.src2_id, E.src2_id]; exact F1.comp_ok,
        (E.hcomp_id2 F1.f F1.g (by rw [E.src2_id, E.src2_id]; exact F1.comp_ok) F1.comp_ok).trans ((congrArg E.id2 F1.eq_w).trans hγ_id.symm),
        (P.map2_id F1.f).trans (congrArg B.id2 F1.map_f),
        (P.map2_id F1.g).trans (congrArg B.id2 F1.map_g)⟩
    exact (opfibPiHcomp_eval P Q hOp (opfibPiId2 P Q hOp p) (opfibPiId2 P Q hOp q) hpq hγ1 hF2).trans
      ((hcomp_congr (congrArg Q.dom.id2 (opfibPiCell1_η_congr P Q rfl (E.src2_id _) _ _)) (congrArg Q.dom.id2 (opfibPiCell1_η_congr P Q rfl (E.src2_id _) _ _)) _ (by
        rw [Q.dom.src2_id, Q.dom.src2_id, p.η_tgt, q.η_src]; exact opfibPiObj_obj_congr P Q hpq F1.comp_ok _ _)).trans
        ((Q.dom.hcomp_id2 _ _ _ (by rw [p.η_tgt, q.η_src]; exact opfibPiObj_obj_congr P Q hpq F1.comp_ok _ _)).trans
          (congrArg Q.dom.id2 (opfibPiComp1_eval P Q hOp p q hpq hSrc F1).symm)))
  id2_id1_hcomp A _ := by
    apply OpfibPiCell2.ext
    · exact hcomp_id_left B A.θ A.s1.s.b (A.s1.s_b.trans (congrArg B.src1 A.s1_u)) _
    · dsimp [opfibPiHcomp, opfibPiId2]
      apply OpfibPiCell1.ext
      · exact comp1_id_left B A.s1.u A.s1.s.b A.s1.s_b _
      · rfl
      · rfl
      · intro w hw1 hw2
        let hF1 : Fact1 P w (B.id1 A.s1.s.b) A.s1.u :=
          ⟨E.id1 (E.src1 w), w, E.tgt1_id (E.src1 w), E.id1_comp w (E.tgt1_id _),
            (P.map1_id (E.src1 w)).trans (congrArg B.id1 ((P.map1_src w).symm.trans ((congrArg B.src1 hw2).trans A.s1.s_b.symm))),
            hw2⟩
        exact (opfibPiComp1_eval P Q hOp (opfibPiId1 P Q hOp A.s1.s) A.s1 rfl hw1 hF1).trans
          (comp1_id_left Q.dom (A.s1.η w hw2) _ ((opfibPiObj_obj_congr P Q rfl (E.src1_id _) _ _).trans (A.s1.η_src w hw2).symm) _)
    · dsimp [opfibPiHcomp, opfibPiId2]
      apply OpfibPiCell1.ext
      · exact comp1_id_left B A.t1.u A.s1.s.b ((congrArg OpfibPiObj.b A.s1_s).trans A.t1.s_b) _
      · exact A.s1_s
      · rfl
      · intro w hw1 hw2
        let hF1 : Fact1 P w (B.id1 A.s1.s.b) A.t1.u :=
          ⟨E.id1 (E.src1 w), w, E.tgt1_id (E.src1 w), E.id1_comp w (E.tgt1_id _),
            (P.map1_id (E.src1 w)).trans (congrArg B.id1 ((P.map1_src w).symm.trans ((congrArg B.src1 hw2).trans (A.t1.s_b.symm.trans (congrArg OpfibPiObj.b A.s1_s.symm))))),
            hw2⟩
        exact (opfibPiComp1_eval P Q hOp (opfibPiId1 P Q hOp A.s1.s) A.t1 A.s1_s hw1 hF1).trans
          (comp1_id_left Q.dom (A.t1.η w hw2) _ ((opfibPiObj_obj_congr P Q A.s1_s (E.src1_id _) _ _).trans (A.t1.η_src w hw2).symm) _)
    · intro γ hγ1 hγ2
      let hF2 : Fact2H P γ (B.id2 (B.id1 A.s1.s.b)) A.θ :=
        ⟨E.id2 (E.id1 (E.src1 (E.src2 γ))), γ, by rw [E.src2_id, E.tgt1_id], E.id2_id1_hcomp γ (by rw [E.src2_id, E.tgt1_id]),
          (P.map2_id _).trans (congrArg B.id2 ((P.map1_id _).trans
            (congrArg B.id1 ((P.map1_src _).symm.trans ((congrArg B.src1 ((P.map2_src γ).symm.trans (congrArg B.src2 hγ2))).trans ((congrArg B.src1 A.s1_u.symm).trans A.s1.s_b.symm)))))),
          hγ2⟩
      exact (opfibPiHcomp_eval P Q hOp (opfibPiId2 P Q hOp (opfibPiId1 P Q hOp A.s1.s)) A rfl hγ1 hF2).trans
        (hcomp_id_left Q.dom (A.Φ γ hγ2) _ ((opfibPiObj_obj_congr P Q rfl ((congrArg E.src1 (E.src2_id _)).trans (E.src1_id _)) _ _).trans ((A.s1.η_src _ _).symm.trans (congrArg Q.dom.src1 (A.Φ_src γ hγ2).symm))) _)
  hcomp_id2_id1 A _ := by
    apply OpfibPiCell2.ext
    · exact hcomp_id_right B A.θ A.s1.t.b (A.s1.t_b.trans (congrArg B.tgt1 A.s1_u)) _
    · dsimp [opfibPiHcomp, opfibPiId2]
      apply OpfibPiCell1.ext
      · exact comp1_id_right B A.s1.u A.s1.t.b A.s1.t_b _
      · rfl
      · rfl
      · intro w hw1 hw2
        let hF1 : Fact1 P w A.s1.u (B.id1 A.s1.t.b) :=
          ⟨w, E.id1 (E.tgt1 w), (E.src1_id (E.tgt1 w)).symm, E.comp1_id w (E.src1_id _).symm,
            hw2,
            (P.map1_id (E.tgt1 w)).trans (congrArg B.id1 ((P.map1_tgt w).symm.trans ((congrArg B.tgt1 hw2).trans A.s1.t_b.symm)))⟩
        exact (opfibPiComp1_eval P Q hOp A.s1 (opfibPiId1 P Q hOp A.s1.t) rfl hw1 hF1).trans
          (comp1_id_right Q.dom (A.s1.η w hw2) _ ((opfibPiObj_obj_congr P Q rfl (E.src1_id _) _ _).trans (A.s1.η_tgt w hw2).symm) _)
    · dsimp [opfibPiHcomp, opfibPiId2]
      apply OpfibPiCell1.ext
      · exact comp1_id_right B A.t1.u A.s1.t.b ((congrArg OpfibPiObj.b A.s1_t).trans A.t1.t_b) _
      · rfl
      · exact A.s1_t
      · intro w hw1 hw2
        let hF1 : Fact1 P w A.t1.u (B.id1 A.s1.t.b) :=
          ⟨w, E.id1 (E.tgt1 w), (E.src1_id (E.tgt1 w)).symm, E.comp1_id w (E.src1_id _).symm,
            hw2,
            (P.map1_id (E.tgt1 w)).trans (congrArg B.id1 ((P.map1_tgt w).symm.trans ((congrArg B.tgt1 hw2).trans (A.t1.t_b.symm.trans (congrArg OpfibPiObj.b A.s1_t.symm)))))⟩
        exact (opfibPiComp1_eval P Q hOp A.t1 (opfibPiId1 P Q hOp A.s1.t) A.s1_t.symm hw1 hF1).trans
          (comp1_id_right Q.dom (A.t1.η w hw2) _ ((opfibPiObj_obj_congr P Q A.s1_t (E.src1_id _) _ _).trans (A.t1.η_tgt w hw2).symm) _)
    · intro γ hγ1 hγ2
      let hF2 : Fact2H P γ A.θ (B.id2 (B.id1 A.s1.t.b)) :=
        ⟨γ, E.id2 (E.id1 (E.tgt1 (E.src2 γ))), by rw [E.src2_id, E.src1_id], E.hcomp_id2_id1 γ (by rw [E.src2_id, E.src1_id]),
          hγ2,
          (P.map2_id _).trans (congrArg B.id2 ((P.map1_id _).trans
            (congrArg B.id1 ((P.map1_tgt _).symm.trans ((congrArg B.tgt1 ((P.map2_src γ).symm.trans (congrArg B.src2 hγ2))).trans ((congrArg B.tgt1 A.s1_u.symm).trans A.s1.t_b.symm))))))⟩
      exact (opfibPiHcomp_eval P Q hOp A (opfibPiId2 P Q hOp (opfibPiId1 P Q hOp A.s1.t)) rfl hγ1 hF2).trans
        (hcomp_id_right Q.dom (A.Φ γ hγ2) _ ((opfibPiObj_obj_congr P Q rfl ((congrArg E.src1 (E.src2_id _)).trans (E.src1_id _)) _ _).trans ((A.s1.η_tgt _ _).symm.trans (congrArg Q.dom.tgt1 (A.Φ_src γ hγ2).symm))) _)
  hcomp_assoc A C2 G h1 h2 h3 h4 := by
    have hAssoc1 : ∀ (p q r : OpfibPiCell1 P Q) (h1' : p.t = q.s) (h2' : q.t = r.s),
        opfibPiComp1 P Q hOp (opfibPiComp1 P Q hOp p q h1') r h2' =
        opfibPiComp1 P Q hOp p (opfibPiComp1 P Q hOp q r h2') h1' := by
      intro p q r h1' h2'
      refine OpfibPiCell1.ext P Q (B.comp1_assoc p.u q.u r.u _ _ _ _) rfl rfl ?_
      intro w hw1 hw2
      let F12 := opfibFact1 P hOp w (opfibPiComp1 P Q hOp p q h1').u r.u _ hw1
      let F1 := opfibFact1 P hOp F12.f p.u q.u _ F12.map_f
      refine (opfibPiComp1_eval P Q hOp (opfibPiComp1 P Q hOp p q h1') r h2' hw1 F12).trans ?_
      have h23_ok : E.tgt1 F1.g = E.src1 F12.g :=
        ((E.tgt1_comp F1.f F1.g F1.comp_ok).symm.trans (congrArg E.tgt1 F1.eq_w)).trans F12.comp_ok
      have hF23_map : P.map1 (E.comp1 F1.g F12.g h23_ok) = (opfibPiComp1 P Q hOp q r h2').u :=
        (P.map1_comp F1.g F12.g h23_ok (by rw [F1.map_g, F12.map_g]; exact (q.t_b.symm.trans ((congrArg OpfibPiObj.b h2').trans r.s_b)))).trans (comp1_congr F1.map_g F12.map_g _ _)
      let F_qr : Fact1 P (E.comp1 F1.g F12.g h23_ok) q.u r.u := ⟨F1.g, F12.g, h23_ok, rfl, F1.map_g, F12.map_g⟩
      have h1_23 : E.tgt1 F1.f = E.src1 (E.comp1 F1.g F12.g h23_ok) :=
        F1.comp_ok.trans (E.src1_comp F1.g F12.g h23_ok).symm
      let F_pqr : Fact1 P w p.u (opfibPiComp1 P Q hOp q r h2').u :=
        ⟨F1.f, E.comp1 F1.g F12.g h23_ok, h1_23,
          (E.comp1_assoc F1.f F1.g F12.g F1.comp_ok (by rw [E.tgt1_comp]; exact h23_ok) h23_ok h1_23).symm.trans
            ((comp1_congr F1.eq_w rfl _ F12.comp_ok).trans F12.eq_w),
          F1.map_f, hF23_map⟩
      refine (comp1_congr (opfibPiComp1_eval P Q hOp p q h1' F12.map_f F1) rfl _ ?_).trans ?_
      · rw [Q.dom.tgt1_comp, q.η_tgt, r.η_src]; exact opfibPiObj_obj_congr P Q h2' h23_ok _ _
      refine (Q.dom.comp1_assoc _ _ _ _ _ ?_ ?_).trans ?_
      · rw [q.η_tgt, r.η_src]; exact opfibPiObj_obj_congr P Q h2' h23_ok _ _
      · rw [Q.dom.src1_comp, p.η_tgt, q.η_src]; exact opfibPiObj_obj_congr P Q h1' F1.comp_ok _ _
      exact (comp1_congr rfl (opfibPiComp1_eval P Q hOp q r h2' hF23_map F_qr).symm _ _).trans
        (opfibPiComp1_eval P Q hOp p (opfibPiComp1 P Q hOp q r h2') h1' hw2 F_pqr).symm
    apply OpfibPiCell2.ext
    · exact B.hcomp_assoc A.θ C2.θ G.θ _ _ _ _
    · exact hAssoc1 A.s1 C2.s1 G.s1 h1 h3
    · exact hAssoc1 A.t1 C2.t1 G.t1 (A.s1_t.symm.trans (h1.trans C2.s1_s)) (C2.s1_t.symm.trans (h3.trans G.s1_s))
    · intro γ hγ1 hγ2
      let F12 := opfibFact2H P hOp γ (opfibPiHcomp P Q hOp A C2 h1).θ G.θ _ hγ1
      let F1 := opfibFact2H P hOp F12.α A.θ C2.θ _ F12.map_α
      refine (opfibPiHcomp_eval P Q hOp (opfibPiHcomp P Q hOp A C2 h1) G h2 hγ1 F12).trans ?_
      have h23_ok : E.tgt1 (E.src2 F1.β) = E.src1 (E.src2 F12.β) :=
        ((E.tgt1_comp _ _ F1.hcomp_ok).symm.trans ((congrArg E.tgt1 ((E.src2_hcomp F1.α F1.β F1.hcomp_ok).symm.trans (congrArg E.src2 F1.eq_γ))))).trans F12.hcomp_ok
      have hF23_map : P.map2 (E.hcomp F1.β F12.β h23_ok) = (opfibPiHcomp P Q hOp C2 G h3).θ :=
        (P.map2_hcomp F1.β F12.β h23_ok (by rw [F1.map_β, F12.map_β]; exact ((congrArg B.tgt1 C2.s1_u.symm).trans (C2.s1.t_b.symm.trans ((congrArg OpfibPiObj.b h3).trans (G.s1.s_b.trans (congrArg B.src1 G.s1_u))))))).trans (hcomp_congr F1.map_β F12.map_β _ _)
      let F_cg : Fact2H P (E.hcomp F1.β F12.β h23_ok) C2.θ G.θ := ⟨F1.β, F12.β, h23_ok, rfl, F1.map_β, F12.map_β⟩
      have h1_23 : E.tgt1 (E.src2 F1.α) = E.src1 (E.src2 (E.hcomp F1.β F12.β h23_ok)) :=
        F1.hcomp_ok.trans ((E.src1_comp _ _ h23_ok).symm.trans (congrArg E.src1 (E.src2_hcomp F1.β F12.β h23_ok).symm))
      let F_acg : Fact2H P γ A.θ (opfibPiHcomp P Q hOp C2 G h3).θ :=
        ⟨F1.α, E.hcomp F1.β F12.β h23_ok, h1_23,
          (E.hcomp_assoc F1.α F1.β F12.β F1.hcomp_ok (by rw [E.src2_hcomp, E.tgt1_comp]; exact h23_ok) h23_ok h1_23).symm.trans
            ((hcomp_congr F1.eq_γ rfl _ F12.hcomp_ok).trans F12.eq_γ),
          F1.map_α, hF23_map⟩
      refine (hcomp_congr (opfibPiHcomp_eval P Q hOp A C2 h1 F12.map_α F1) rfl _ ?_).trans ?_
      · rw [Q.dom.src2_hcomp, Q.dom.tgt1_comp, C2.Φ_src, G.Φ_src, C2.s1.η_tgt, G.s1.η_src]; exact opfibPiObj_obj_congr P Q h2 h23_ok _ _
      refine (Q.dom.hcomp_assoc _ _ _ _ _ ?_ ?_).trans ?_
      · rw [C2.Φ_src, G.Φ_src, C2.s1.η_tgt, G.s1.η_src]; exact opfibPiObj_obj_congr P Q h2 h23_ok _ _
      · rw [Q.dom.src2_hcomp, Q.dom.src1_comp, A.Φ_src, C2.Φ_src, A.s1.η_tgt, C2.s1.η_src]; exact opfibPiObj_obj_congr P Q h1 F1.hcomp_ok _ _
      exact (hcomp_congr rfl (opfibPiHcomp_eval P Q hOp C2 G h3 hF23_map F_cg).symm _ _).trans
        (opfibPiHcomp_eval P Q hOp A (opfibPiHcomp P Q hOp C2 G h3) h4 hγ2 F_acg).symm
  interchange A1 A2 B1 B2 hA hB h1 h2 h3 h4 := by
    refine OpfibPiCell2.ext P Q (B.interchange A1.θ A2.θ B1.θ B2.θ _ _ _ _ _ _) rfl rfl ?_
    intro γ hγ1 hγ2
    let Fh := opfibFact2H P hOp γ (opfibPiVcomp P Q hOp A1 A2 hA).θ (opfibPiVcomp P Q hOp B1 B2 hB).θ _ hγ1
    let Fa := opfibFact2V P hOp Fh.α A1.θ A2.θ _ Fh.map_α
    let Fb := opfibFact2V P hOp Fh.β B1.θ B2.θ _ Fh.map_β
    refine (opfibPiHcomp_eval P Q hOp (opfibPiVcomp P Q hOp A1 A2 hA) (opfibPiVcomp P Q hOp B1 B2 hB) h1 hγ1 Fh).trans ?_
    have hok1 : E.tgt1 (E.src2 Fa.α) = E.src1 (E.src2 Fb.α) := by
      have h1' : E.src2 Fa.α = E.src2 Fh.α := (E.src2_vcomp Fa.α Fa.β Fa.vcomp_ok).symm.trans (congrArg E.src2 Fa.eq_γ)
      have h2' : E.src2 Fb.α = E.src2 Fh.β := (E.src2_vcomp Fb.α Fb.β Fb.vcomp_ok).symm.trans (congrArg E.src2 Fb.eq_γ)
      rw [h1', h2']; exact Fh.hcomp_ok
    have hok2 : E.tgt1 (E.src2 Fa.β) = E.src1 (E.src2 Fb.β) := by
      rw [← Fa.vcomp_ok, ← Fb.vcomp_ok, ← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hok1
    have hokV : E.tgt2 (E.hcomp Fa.α Fb.α hok1) = E.src2 (E.hcomp Fa.β Fb.β hok2) := by
      rw [E.tgt2_hcomp _ _ hok1 (by rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hok1), E.src2_hcomp]
      exact comp1_congr Fa.vcomp_ok Fb.vcomp_ok _ hok2
    have hF1_map : P.map2 (E.hcomp Fa.α Fb.α hok1) = (opfibPiHcomp P Q hOp A1 B1 h2).θ :=
      (P.map2_hcomp Fa.α Fb.α hok1 (by rw [Fa.map_α, Fb.map_α]; exact ((congrArg B.tgt1 A1.s1_u.symm).trans (A1.s1.t_b.symm.trans ((congrArg OpfibPiObj.b h2).trans (B1.s1.s_b.trans (congrArg B.src1 B1.s1_u))))))).trans (hcomp_congr Fa.map_α Fb.map_α _ _)
    have hF2_map : P.map2 (E.hcomp Fa.β Fb.β hok2) = (opfibPiHcomp P Q hOp A2 B2 h3).θ :=
      (P.map2_hcomp Fa.β Fb.β hok2 (by rw [Fa.map_β, Fb.map_β]; exact ((congrArg B.tgt1 A2.s1_u.symm).trans (A2.s1.t_b.symm.trans ((congrArg OpfibPiObj.b h3).trans (B2.s1.s_b.trans (congrArg B.src1 B2.s1_u))))))).trans (hcomp_congr Fa.map_β Fb.map_β _ _)
    let F_1 : Fact2H P (E.hcomp Fa.α Fb.α hok1) A1.θ B1.θ := ⟨Fa.α, Fb.α, hok1, rfl, Fa.map_α, Fb.map_α⟩
    let F_2 : Fact2H P (E.hcomp Fa.β Fb.β hok2) A2.θ B2.θ := ⟨Fa.β, Fb.β, hok2, rfl, Fa.map_β, Fb.map_β⟩
    let F_v : Fact2Vert P γ (opfibPiHcomp P Q hOp A1 B1 h2).θ (opfibPiHcomp P Q hOp A2 B2 h3).θ :=
      ⟨E.hcomp Fa.α Fb.α hok1, E.hcomp Fa.β Fb.β hok2, hokV,
        (E.interchange Fa.α Fa.β Fb.α Fb.β Fa.vcomp_ok Fb.vcomp_ok (by
          rw [Fa.eq_γ, Fb.eq_γ]; exact Fh.hcomp_ok) hok1 hok2 hokV).symm.trans
          ((hcomp_congr Fa.eq_γ Fb.eq_γ _ Fh.hcomp_ok).trans Fh.eq_γ),
        hF1_map, hF2_map⟩
    refine (hcomp_congr (opfibPiVcomp_eval P Q hOp A1 A2 hA Fh.map_α Fa) (opfibPiVcomp_eval P Q hOp B1 B2 hB Fh.map_β Fb) _ ?_).trans ?_
    · rw [Q.dom.src2_vcomp, Q.dom.src2_vcomp, A1.Φ_src, B1.Φ_src, A1.s1.η_tgt, B1.s1.η_src]; exact opfibPiObj_obj_congr P Q h2 hok1 _ _
    refine (Q.dom.interchange _ _ _ _ _ _ _ ?_ ?_ ?_).trans ?_
    · rw [A1.Φ_src, B1.Φ_src, A1.s1.η_tgt, B1.s1.η_src]; exact opfibPiObj_obj_congr P Q h2 hok1 _ _
    · rw [A2.Φ_src, B2.Φ_src, A2.s1.η_tgt, B2.s1.η_src]; exact opfibPiObj_obj_congr P Q h3 hok2 _ _
    · rw [Q.dom.tgt2_hcomp _ _ _ (by rw [A1.Φ_tgt, B1.Φ_tgt, A1.t1.η_tgt, B1.t1.η_src]; exact opfibPiObj_obj_congr P Q (A1.s1_t.symm.trans (h2.trans B1.s1_s)) (by rw [← E.tgt1_src2_eq_tgt2, ← E.src1_src2_eq_tgt2]; exact hok1) _ _), Q.dom.src2_hcomp]
      exact comp1_congr ((A1.Φ_tgt _ _).trans ((opfibPiCell1_η_congr P Q hA Fa.vcomp_ok _ _).trans (A2.Φ_src _ _).symm))
        ((B1.Φ_tgt _ _).trans ((opfibPiCell1_η_congr P Q hB Fb.vcomp_ok _ _).trans (B2.Φ_src _ _).symm)) _ _
    exact (vcomp_congr (opfibPiHcomp_eval P Q hOp A1 B1 h2 hF1_map F_1).symm (opfibPiHcomp_eval P Q hOp A2 B2 h3 hF2_map F_2).symm _ _).trans
      (opfibPiVcomp_eval P Q hOp (opfibPiHcomp P Q hOp A1 B1 h2) (opfibPiHcomp P Q hOp A2 B2 h3) h4 hγ2 F_v).symm

/-- Slice object `Π_P(Q)` over `B`. -/
noncomputable def OpfibPiSlice (hOp : IsDiscrete2Opfib P) : Slice2Obj B where
  dom := OpfibPiCat P Q hOp
  proj :=
    { mapObj := fun (x : OpfibPiObj P Q) => x.b
      map1 := fun (p : OpfibPiCell1 P Q) => p.u
      map2 := fun (A : OpfibPiCell2 P Q) => A.θ
      map1_src := fun (p : OpfibPiCell1 P Q) => p.s_b.symm
      map1_tgt := fun (p : OpfibPiCell1 P Q) => p.t_b.symm
      map1_id := fun _ => rfl
      map1_comp := fun _ _ _ _ => rfl
      map2_src := fun (A : OpfibPiCell2 P Q) => A.s1_u.symm
      map2_tgt := fun (A : OpfibPiCell2 P Q) => A.t1_u.symm
      map2_id := fun _ => rfl
      map2_vcomp := fun _ _ _ _ => rfl
      map2_hcomp := fun _ _ _ _ => rfl }

/-- Evaluation counit `ε : P^*(Π_P Q) → Q`. -/
noncomputable def opfibPiCounit (hOp : IsDiscrete2Opfib P) :
    Slice2Hom (pullback2Obj P (OpfibPiSlice P Q hOp)) Q where
  functor :=
    { mapObj := fun p => p.1.2.obj p.1.1 p.2
      map1 := fun p => p.1.2.η p.1.1 p.2
      map2 := fun p => p.1.2.Φ p.1.1 p.2
      map1_src := fun p => p.1.2.η_src p.1.1 p.2
      map1_tgt := fun p => p.1.2.η_tgt p.1.1 p.2
      map1_id := fun p => congrArg Q.dom.id1 (opfibPiObj_obj_congr P Q rfl (E.src1_id p.1.1) _ _)
      map1_comp := fun p q h _ => by
        let hF1 : Fact1 P (E.comp1 p.1.1 q.1.1 (congrArg Prod.fst (congrArg Subtype.val h))) p.1.2.u q.1.2.u :=
          ⟨p.1.1, q.1.1, congrArg Prod.fst (congrArg Subtype.val h), rfl, p.2, q.2⟩
        exact opfibPiComp1_eval P Q hOp p.1.2 q.1.2 (congrArg Prod.snd (congrArg Subtype.val h)) _ hF1
      map2_src := fun p => p.1.2.Φ_src p.1.1 p.2
      map2_tgt := fun p => p.1.2.Φ_tgt p.1.1 p.2
      map2_id := fun p => congrArg Q.dom.id2 (opfibPiCell1_η_congr P Q rfl (E.src2_id p.1.1) _ _)
      map2_vcomp := fun p q h _ => by
        let hF1 : Fact2Vert P (E.vcomp p.1.1 q.1.1 (congrArg Prod.fst (congrArg Subtype.val h))) p.1.2.θ q.1.2.θ :=
          ⟨p.1.1, q.1.1, congrArg Prod.fst (congrArg Subtype.val h), rfl, p.2, q.2⟩
        exact opfibPiVcomp_eval P Q hOp p.1.2 q.1.2 (congrArg Prod.snd (congrArg Subtype.val h)) _ hF1
      map2_hcomp := fun p q h _ => by
        let hF1 : Fact2H P (E.hcomp p.1.1 q.1.1 (congrArg Prod.fst (congrArg Subtype.val h))) p.1.2.θ q.1.2.θ :=
          ⟨p.1.1, q.1.1, congrArg Prod.fst (congrArg Subtype.val h), rfl, p.2, q.2⟩
        exact opfibPiHcomp_eval P Q hOp p.1.2 q.1.2 (congrArg Prod.snd (congrArg Subtype.val h)) _ hF1 }
  comm := by
    apply Strict2Functor.ext
    · intro p; exact p.1.2.obj_proj p.1.1 p.2
    · intro p; exact p.1.2.η_proj p.1.1 p.2
    · intro p; exact p.1.2.Φ_proj p.1.1 p.2

/-- Currying map `H : Y → Π_P Q` from `G : P^* Y → Q`. -/
def opfibPiCurry (hOp : IsDiscrete2Opfib P)
    (Y : Slice2Obj B) (G : Slice2Hom (pullback2Obj P Y) Q) :
    Slice2Hom Y (OpfibPiSlice P Q hOp) :=
  let hObjComm : ∀ p, Q.proj.mapObj (G.functor.mapObj p) = p.1.1 :=
    fun p => congrArg (fun T : Strict2Functor _ _ => T.mapObj p) G.comm
  let h1Comm : ∀ p, Q.proj.map1 (G.functor.map1 p) = p.1.1 :=
    fun p => congrArg (fun T : Strict2Functor _ _ => T.map1 p) G.comm
  let h2Comm : ∀ p, Q.proj.map2 (G.functor.map2 p) = p.1.1 :=
    fun p => congrArg (fun T : Strict2Functor _ _ => T.map2 p) G.comm
  let mapO : Y.dom.Obj → OpfibPiObj P Q := fun y =>
    { b := Y.proj.mapObj y
      obj := fun e he => G.functor.mapObj ⟨(e, y), he⟩
      obj_proj := fun e he => hObjComm ⟨(e, y), he⟩ }
  let map1 : Y.dom.Cell1 → OpfibPiCell1 P Q := fun k =>
    { u := Y.proj.map1 k
      s := mapO (Y.dom.src1 k)
      t := mapO (Y.dom.tgt1 k)
      s_b := (Y.proj.map1_src k).symm
      t_b := (Y.proj.map1_tgt k).symm
      η := fun f hf => G.functor.map1 ⟨(f, k), hf⟩
      η_proj := fun f hf => h1Comm ⟨(f, k), hf⟩
      η_src := fun f hf => G.functor.map1_src ⟨(f, k), hf⟩
      η_tgt := fun f hf => G.functor.map1_tgt ⟨(f, k), hf⟩ }
  let map2 : Y.dom.Cell2 → OpfibPiCell2 P Q := fun γ =>
    { θ := Y.proj.map2 γ
      s1 := map1 (Y.dom.src2 γ)
      t1 := map1 (Y.dom.tgt2 γ)
      s1_u := (Y.proj.map2_src γ).symm
      t1_u := (Y.proj.map2_tgt γ).symm
      s1_s := congrArg mapO (Y.dom.src1_src2_eq_tgt2 γ)
      s1_t := congrArg mapO (Y.dom.tgt1_src2_eq_tgt2 γ)
      Φ := fun α hα => G.functor.map2 ⟨(α, γ), hα⟩
      Φ_proj := fun α hα => h2Comm ⟨(α, γ), hα⟩
      Φ_src := fun α hα => G.functor.map2_src ⟨(α, γ), hα⟩
      Φ_tgt := fun α hα => G.functor.map2_tgt ⟨(α, γ), hα⟩ }
  { functor :=
      { mapObj := mapO
        map1 := map1
        map2 := map2
        map1_src := fun _ => rfl
        map1_tgt := fun _ => rfl
        map1_id := fun y => by
          apply OpfibPiCell1.ext P Q (Y.proj.map1_id y) (congrArg mapO (Y.dom.src1_id y)) (congrArg mapO (Y.dom.tgt1_id y))
          intro f hf1 hf2
          have hf_id : f = E.id1 (E.src1 f) := opfib_fiber1_eq_id P hOp hf2
          have hEq : (⟨(f, Y.dom.id1 y), hf1⟩ : (Pullback2Cat P Y.proj).Cell1) =
              (Pullback2Cat P Y.proj).id1 ⟨(E.src1 f, y), (P.map1_src f).symm.trans ((congrArg B.src1 hf2).trans (B.src1_id _))⟩ :=
            Subtype.ext (Prod.ext hf_id rfl)
          exact (congrArg G.functor.map1 hEq).trans (G.functor.map1_id _)
        map1_comp := fun k1 k2 h12 h' => by
          apply OpfibPiCell1.ext P Q (Y.proj.map1_comp k1 k2 h12 _)
            (congrArg mapO (Y.dom.src1_comp k1 k2 h12)) (congrArg mapO (Y.dom.tgt1_comp k1 k2 h12))
          intro w hw1 hw2
          let F0 := opfibFact1 P hOp w (Y.proj.map1 k1) (Y.proj.map1 k2) _ hw2
          have hPb : (Pullback2Cat P Y.proj).tgt1 ⟨(F0.f, k1), F0.map_f⟩ =
              (Pullback2Cat P Y.proj).src1 ⟨(F0.g, k2), F0.map_g⟩ :=
            Subtype.ext (Prod.ext F0.comp_ok h12)
          have hEq : (⟨(w, Y.dom.comp1 k1 k2 h12), hw1⟩ : (Pullback2Cat P Y.proj).Cell1) =
              (Pullback2Cat P Y.proj).comp1 ⟨(F0.f, k1), F0.map_f⟩ ⟨(F0.g, k2), F0.map_g⟩ hPb :=
            Subtype.ext (Prod.ext F0.eq_w.symm rfl)
          exact ((congrArg G.functor.map1 hEq).trans (G.functor.map1_comp _ _ hPb _)).trans
            (opfibPiComp1_eval P Q hOp (map1 k1) (map1 k2) h' hw2 F0).symm
        map2_src := fun _ => rfl
        map2_tgt := fun _ => rfl
        map2_id := fun k => by
          apply OpfibPiCell2.ext P Q (Y.proj.map2_id k) (congrArg map1 (Y.dom.src2_id k)) (congrArg map1 (Y.dom.tgt2_id k))
          intro α hα1 hα2
          have hα_id : α = E.id2 (E.src2 α) := opfib_fiber2_eq_id P hOp hα2
          have hEq : (⟨(α, Y.dom.id2 k), hα1⟩ : (Pullback2Cat P Y.proj).Cell2) =
              (Pullback2Cat P Y.proj).id2 ⟨(E.src2 α, k), (P.map2_src α).symm.trans ((congrArg B.src2 hα2).trans (B.src2_id _))⟩ :=
            Subtype.ext (Prod.ext hα_id rfl)
          exact (congrArg G.functor.map2 hEq).trans (G.functor.map2_id _)
        map2_vcomp := fun γ1 γ2 h12 h' => by
          apply OpfibPiCell2.ext P Q (Y.proj.map2_vcomp γ1 γ2 h12 _)
            (congrArg map1 (Y.dom.src2_vcomp γ1 γ2 h12)) (congrArg map1 (Y.dom.tgt2_vcomp γ1 γ2 h12))
          intro α hα1 hα2
          let F0 := opfibFact2V P hOp α (Y.proj.map2 γ1) (Y.proj.map2 γ2) _ hα2
          have hPb : (Pullback2Cat P Y.proj).tgt2 ⟨(F0.α, γ1), F0.map_α⟩ =
              (Pullback2Cat P Y.proj).src2 ⟨(F0.β, γ2), F0.map_β⟩ :=
            Subtype.ext (Prod.ext F0.vcomp_ok h12)
          have hEq : (⟨(α, Y.dom.vcomp γ1 γ2 h12), hα1⟩ : (Pullback2Cat P Y.proj).Cell2) =
              (Pullback2Cat P Y.proj).vcomp ⟨(F0.α, γ1), F0.map_α⟩ ⟨(F0.β, γ2), F0.map_β⟩ hPb :=
            Subtype.ext (Prod.ext F0.eq_γ.symm rfl)
          exact ((congrArg G.functor.map2 hEq).trans (G.functor.map2_vcomp _ _ hPb _)).trans
            (opfibPiVcomp_eval P Q hOp (map2 γ1) (map2 γ2) h' hα2 F0).symm
        map2_hcomp := fun γ1 γ2 h12 h' => by
          apply OpfibPiCell2.ext P Q (Y.proj.map2_hcomp γ1 γ2 h12 _)
            (by
              apply OpfibPiCell1.ext
              · exact (congrArg Y.proj.map1 (Y.dom.src2_hcomp γ1 γ2 h12)).trans (Y.proj.map1_comp _ _ h12 _)
              · exact congrArg mapO ((congrArg Y.dom.src1 (Y.dom.src2_hcomp γ1 γ2 h12)).trans (Y.dom.src1_comp _ _ h12))
              · exact congrArg mapO ((congrArg Y.dom.tgt1 (Y.dom.src2_hcomp γ1 γ2 h12)).trans (Y.dom.tgt1_comp _ _ h12))
              · intro w hw1 hw2
                let F0 := opfibFact1 P hOp w (Y.proj.map1 (Y.dom.src2 γ1)) (Y.proj.map1 (Y.dom.src2 γ2)) _ hw2
                have hPb : (Pullback2Cat P Y.proj).tgt1 ⟨(F0.f, Y.dom.src2 γ1), F0.map_f⟩ =
                    (Pullback2Cat P Y.proj).src1 ⟨(F0.g, Y.dom.src2 γ2), F0.map_g⟩ :=
                  Subtype.ext (Prod.ext F0.comp_ok h12)
                have hEq : (⟨(w, Y.dom.src2 (Y.dom.hcomp γ1 γ2 h12)), hw1⟩ : (Pullback2Cat P Y.proj).Cell1) =
                    (Pullback2Cat P Y.proj).comp1 ⟨(F0.f, Y.dom.src2 γ1), F0.map_f⟩ ⟨(F0.g, Y.dom.src2 γ2), F0.map_g⟩ hPb :=
                  Subtype.ext (Prod.ext F0.eq_w.symm (Y.dom.src2_hcomp γ1 γ2 h12))
                exact ((congrArg G.functor.map1 hEq).trans (G.functor.map1_comp _ _ hPb _)).trans
                  (opfibPiComp1_eval P Q hOp (map1 (Y.dom.src2 γ1)) (map1 (Y.dom.src2 γ2)) h' hw2 F0).symm)
            (by
              have h12' : Y.dom.tgt1 (Y.dom.tgt2 γ1) = Y.dom.src1 (Y.dom.tgt2 γ2) :=
                (Y.dom.tgt1_src2_eq_tgt2 γ1).symm.trans (h12.trans (Y.dom.src1_src2_eq_tgt2 γ2))
              have ht_ok : (map1 (Y.dom.tgt2 γ1)).t = (map1 (Y.dom.tgt2 γ2)).s := congrArg mapO h12'
              apply OpfibPiCell1.ext
              · exact (congrArg Y.proj.map1 (Y.dom.tgt2_hcomp γ1 γ2 h12 h12')).trans (Y.proj.map1_comp _ _ h12' _)
              · exact congrArg mapO ((congrArg Y.dom.src1 (Y.dom.tgt2_hcomp γ1 γ2 h12 h12')).trans (Y.dom.src1_comp _ _ h12'))
              · exact congrArg mapO ((congrArg Y.dom.tgt1 (Y.dom.tgt2_hcomp γ1 γ2 h12 h12')).trans (Y.dom.tgt1_comp _ _ h12'))
              · intro w hw1 hw2
                let F0 := opfibFact1 P hOp w (Y.proj.map1 (Y.dom.tgt2 γ1)) (Y.proj.map1 (Y.dom.tgt2 γ2)) _ hw2
                have hPb : (Pullback2Cat P Y.proj).tgt1 ⟨(F0.f, Y.dom.tgt2 γ1), F0.map_f⟩ =
                    (Pullback2Cat P Y.proj).src1 ⟨(F0.g, Y.dom.tgt2 γ2), F0.map_g⟩ :=
                  Subtype.ext (Prod.ext F0.comp_ok h12')
                have hEq : (⟨(w, Y.dom.tgt2 (Y.dom.hcomp γ1 γ2 h12)), hw1⟩ : (Pullback2Cat P Y.proj).Cell1) =
                    (Pullback2Cat P Y.proj).comp1 ⟨(F0.f, Y.dom.tgt2 γ1), F0.map_f⟩ ⟨(F0.g, Y.dom.tgt2 γ2), F0.map_g⟩ hPb :=
                  Subtype.ext (Prod.ext F0.eq_w.symm (Y.dom.tgt2_hcomp γ1 γ2 h12 h12'))
                exact ((congrArg G.functor.map1 hEq).trans (G.functor.map1_comp _ _ hPb _)).trans
                  (opfibPiComp1_eval P Q hOp (map1 (Y.dom.tgt2 γ1)) (map1 (Y.dom.tgt2 γ2)) ht_ok hw2 F0).symm)
          intro α hα1 hα2
          let F0 := opfibFact2H P hOp α (Y.proj.map2 γ1) (Y.proj.map2 γ2) _ hα2
          have hPb : (Pullback2Cat P Y.proj).tgt1 ((Pullback2Cat P Y.proj).src2 ⟨(F0.α, γ1), F0.map_α⟩) =
              (Pullback2Cat P Y.proj).src1 ((Pullback2Cat P Y.proj).src2 ⟨(F0.β, γ2), F0.map_β⟩) :=
            Subtype.ext (Prod.ext F0.hcomp_ok h12)
          have hEq : (⟨(α, Y.dom.hcomp γ1 γ2 h12), hα1⟩ : (Pullback2Cat P Y.proj).Cell2) =
              (Pullback2Cat P Y.proj).hcomp ⟨(F0.α, γ1), F0.map_α⟩ ⟨(F0.β, γ2), F0.map_β⟩ hPb :=
            Subtype.ext (Prod.ext F0.eq_γ.symm rfl)
          exact ((congrArg G.functor.map2 hEq).trans (G.functor.map2_hcomp _ _ hPb _)).trans
            (opfibPiHcomp_eval P Q hOp (map2 γ1) (map2 γ2) h' hα2 F0).symm }
    comm := Strict2Functor.ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) }

/-- Part 5: every discrete 2-opfibration is exponentiable in `2-Cat`. -/
theorem discrete2Opfib_implies_exponentiable (hOp : IsDiscrete2Opfib P) :
    IsExponentiable2 P := by
  intro Q
  refine ⟨OpfibPiSlice P Q hOp, opfibPiCounit P Q hOp, ?_⟩
  intro Y G
  refine ⟨opfibPiCurry P Q hOp Y G, ?_, ?_⟩
  · apply Slice2Hom.ext
    apply Strict2Functor.ext <;> intro p <;> rfl
  · intro H' hH'
    apply Slice2Hom.ext
    have hO : ∀ y, H'.functor.mapObj y = (opfibPiCurry P Q hOp Y G).functor.mapObj y := by
      intro y
      have hb : (H'.functor.mapObj y).b = Y.proj.mapObj y :=
        congrArg (fun T : Strict2Functor _ _ => T.mapObj y) H'.comm
      apply OpfibPiObj.ext P Q hb
      intro e he1 he2
      exact congrArg (fun K : Slice2Hom (pullback2Obj P Y) Q => K.functor.mapObj ⟨(e, y), he2⟩) hH'
    have h1 : ∀ k, H'.functor.map1 k = (opfibPiCurry P Q hOp Y G).functor.map1 k := by
      intro k
      have hu : (H'.functor.map1 k).u = Y.proj.map1 k :=
        congrArg (fun T : Strict2Functor _ _ => T.map1 k) H'.comm
      apply OpfibPiCell1.ext P Q hu
        ((H'.functor.map1_src k).trans (hO (Y.dom.src1 k)))
        ((H'.functor.map1_tgt k).trans (hO (Y.dom.tgt1 k)))
      intro f hf1 hf2
      exact congrArg (fun K : Slice2Hom (pullback2Obj P Y) Q => K.functor.map1 ⟨(f, k), hf2⟩) hH'
    have h2 : ∀ γ, H'.functor.map2 γ = (opfibPiCurry P Q hOp Y G).functor.map2 γ := by
      intro γ
      have hθ : (H'.functor.map2 γ).θ = Y.proj.map2 γ :=
        congrArg (fun T : Strict2Functor _ _ => T.map2 γ) H'.comm
      apply OpfibPiCell2.ext P Q hθ
        ((H'.functor.map2_src γ).trans (h1 (Y.dom.src2 γ)))
        ((H'.functor.map2_tgt γ).trans (h1 (Y.dom.tgt2 γ)))
      intro α hα1 hα2
      exact congrArg (fun K : Slice2Hom (pullback2Obj P Y) Q => K.functor.map2 ⟨(α, γ), hα2⟩) hH'
    exact Strict2Functor.ext hO h1 h2

end Part5

/-! ### Final Assembly: Part 4 Equivalence and `OMA.solution` -/

theorem disc2Functor_exponentiable_iff
    (C D : SmallCat.{u}) (F : SmallFunctor C D) :
    IsExponentiable2 (disc2Functor F) ↔ IsConduche1 (disc2Functor F) :=
  ⟨exponentiable_implies_conduche1 (disc2Cat C) (disc2Cat D) (disc2Functor F),
   conduche1_implies_disc2_exponentiable F⟩

end OMA.P_mo_247071

/-- Complete formal proof of `OMA.S_mo_247071.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_247071.main := by
  exact ⟨OMA.P_mo_247071.exponentiable_implies_conduche1,
    OMA.P_mo_247071.exponentiable_implies_localConduche2,
    OMA.P_mo_247071.counterexample_not_exponentiable,
    OMA.P_mo_247071.disc2Functor_exponentiable_iff,
    fun _ _ P h => OMA.P_mo_247071.discrete2Opfib_implies_exponentiable P h⟩
