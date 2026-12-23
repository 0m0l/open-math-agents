import OMAStatements.S_mo_477553

open OMA.S_mo_477553

namespace OMA.P_mo_477553

noncomputable section

/-! ### Basic extensionality and isomorphism helpers -/

lemma pshMor_ext {C : SmallCat} {P Q : PshObj C} {f g : PshMor P Q}
    (h : ∀ X x, f.app X x = g.app X x) : f = g := by
  cases f
  cases g
  congr
  funext X x
  exact h X x

lemma coPshMor_ext {C : SmallCat} {P Q : CoPshObj C} {f g : CoPshMor P Q}
    (h : ∀ X x, f.app X x = g.app X x) : f = g := by
  cases f
  cases g
  congr
  funext X x
  exact h X x

def coPshId {C : SmallCat} (P : CoPshObj C) : CoPshMor P P where
  app _ x := x
  nat _ _ := rfl

def coPshComp {C : SmallCat} {P Q R : CoPshObj C} (g : CoPshMor Q R) (f : CoPshMor P Q) :
    CoPshMor P R where
  app X x := g.app X (f.app X x)
  nat u x := by rw [f.nat, g.nat]

lemma pshId_comp {C : SmallCat} {P Q : PshObj C} (f : PshMor P Q) :
    pshComp (pshId Q) f = f := rfl

lemma pshComp_id {C : SmallCat} {P Q : PshObj C} (f : PshMor P Q) :
    pshComp f (pshId P) = f := rfl

lemma pshComp_assoc {C : SmallCat} {P Q R S : PshObj C}
    (h : PshMor R S) (g : PshMor Q R) (f : PshMor P Q) :
    pshComp (pshComp h g) f = pshComp h (pshComp g f) := rfl

def mkPshIso {C : SmallCat} {P Q : PshObj C}
    (hom : PshMor P Q) (inv : PshMor Q P)
    (hhi : ∀ X y, hom.app X (inv.app X y) = y)
    (hih : ∀ X x, inv.app X (hom.app X x) = x) : PshIso P Q where
  hom := hom
  inv := inv
  hom_inv := pshMor_ext hhi
  inv_hom := pshMor_ext hih

lemma pshIso_hom_inv_app {C : SmallCat} {P Q : PshObj C} (e : PshIso P Q) (X : C.Obj) (y : Q.val X) :
    e.hom.app X (e.inv.app X y) = y := by
  have h := congrArg (fun m => m.app X y) e.hom_inv
  exact h

lemma pshIso_inv_hom_app {C : SmallCat} {P Q : PshObj C} (e : PshIso P Q) (X : C.Obj) (x : P.val X) :
    e.inv.app X (e.hom.app X x) = x := by
  have h := congrArg (fun m => m.app X x) e.inv_hom
  exact h

def pshIsoRefl {C : SmallCat} (P : PshObj C) : PshIso P P :=
  mkPshIso (pshId P) (pshId P) (fun _ _ => rfl) (fun _ _ => rfl)

def pshIsoSymm {C : SmallCat} {P Q : PshObj C} (e : PshIso P Q) : PshIso Q P where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

def pshIsoTrans {C : SmallCat} {P Q R : PshObj C} (e₁ : PshIso P Q) (e₂ : PshIso Q R) :
    PshIso P R :=
  mkPshIso (pshComp e₂.hom e₁.hom) (pshComp e₁.inv e₂.inv)
    (fun X z => by dsimp [pshComp]; rw [pshIso_hom_inv_app e₁, pshIso_hom_inv_app e₂])
    (fun X x => by dsimp [pshComp]; rw [pshIso_inv_hom_app e₂, pshIso_inv_hom_app e₁])

def pshIsoOfBijective {C : SmallCat} {P Q : PshObj C} (f : PshMor P Q)
    (hinj : ∀ X x₁ x₂, f.app X x₁ = f.app X x₂ → x₁ = x₂)
    (hsurj : ∀ X y, ∃ x, f.app X x = y) : PshIso P Q :=
  let gApp : ∀ X, Q.val X → P.val X := fun X y => Classical.choose (hsurj X y)
  have hgApp : ∀ X y, f.app X (gApp X y) = y := fun X y => Classical.choose_spec (hsurj X y)
  let g : PshMor Q P := {
    app := gApp
    nat := fun u y => hinj _ _ _ (by rw [hgApp, f.nat, hgApp])
  }
  mkPshIso f g hgApp (fun X x => hinj X _ _ (hgApp X (f.app X x)))

def pshFuncMapIso {D S : SmallCat} (Φ : PshFunc D S) {P Q : PshObj D} (e : PshIso P Q) :
    PshIso (Φ.obj P) (Φ.obj Q) where
  hom := Φ.map e.hom
  inv := Φ.map e.inv
  hom_inv := by rw [← Φ.map_comp, e.hom_inv, Φ.map_id]
  inv_hom := by rw [← Φ.map_comp, e.inv_hom, Φ.map_id]

def diagNatIsoRefl {C S : SmallCat} (F : DiagFunc C S) : DiagNatIso F F where
  app X := pshIsoRefl (F.obj X)
  nat _ := rfl

def diagNatIsoSymm {C S : SmallCat} {F G : DiagFunc C S} (e : DiagNatIso F G) :
    DiagNatIso G F where
  app X := pshIsoSymm (e.app X)
  nat f := pshMor_ext (fun s y => by
    dsimp [pshComp, pshIsoSymm]
    have h := congrArg (fun m => m.app s ((e.app _).inv.app s y)) (e.nat f)
    dsimp [pshComp] at h
    rw [pshIso_hom_inv_app] at h
    have h2 := congrArg (fun z => (e.app _).inv.app s z) h
    rw [pshIso_inv_hom_app] at h2
    exact h2.symm)

def diagNatIsoTrans {C S : SmallCat} {F G H : DiagFunc C S}
    (e₁ : DiagNatIso F G) (e₂ : DiagNatIso G H) : DiagNatIso F H where
  app X := pshIsoTrans (e₁.app X) (e₂.app X)
  nat f := by
    change pshComp (pshComp (e₂.app _).hom (e₁.app _).hom) (F.map f) =
      pshComp (H.map f) (pshComp (e₂.app _).hom (e₁.app _).hom)
    rw [pshComp_assoc, e₁.nat f, ← pshComp_assoc, e₂.nat f, pshComp_assoc]

def diagNatIsoWhiskerRight {C D S : SmallCat} {F G : DiagFunc D S}
    (e : DiagNatIso F G) (J : SmallFunctor C D) :
    DiagNatIso (compDiagSmall F J) (compDiagSmall G J) where
  app X := e.app (J.obj X)
  nat f := e.nat (J.map f)

def pshNatIsoSymm {D S : SmallCat} {F G : PshFunc D S} (e : PshNatIso F G) :
    PshNatIso G F where
  app P := pshIsoSymm (e.app P)
  nat u := pshMor_ext (fun s y => by
    dsimp [pshComp, pshIsoSymm]
    have h := congrArg (fun m => m.app s ((e.app _).inv.app s y)) (e.nat u)
    dsimp [pshComp] at h
    rw [pshIso_hom_inv_app] at h
    have h2 := congrArg (fun z => (e.app _).inv.app s z) h
    rw [pshIso_inv_hom_app] at h2
    exact h2.symm)

def pshNatIsoTrans {D S : SmallCat} {F G H : PshFunc D S}
    (e₁ : PshNatIso F G) (e₂ : PshNatIso G H) : PshNatIso F H where
  app P := pshIsoTrans (e₁.app P) (e₂.app P)
  nat u := by
    change pshComp (pshComp (e₂.app _).hom (e₁.app _).hom) (F.map u) =
      pshComp (H.map u) (pshComp (e₂.app _).hom (e₁.app _).hom)
    rw [pshComp_assoc, e₁.nat u, ← pshComp_assoc, e₂.nat u, pshComp_assoc]

/-! ### Part 1: No right pseudoadjoint to topos forgetful functors -/

def emptyCat : SmallCat where
  Obj := PEmpty
  Hom _ _ := PEmpty
  id X := PEmpty.elim X
  comp {X} _ _ := PEmpty.elim X
  id_comp {X} _ := PEmpty.elim X
  comp_id {X} _ := PEmpty.elim X
  assoc {W} _ _ _ := PEmpty.elim W

theorem part1 :
    ∀ (T : Type 1) (Hom : T → T → Type 1) (idT : ∀ E, Hom E E)
      (UObj : T → Type 1) (hasTerm : ∀ E, UObj E)
      (R : SmallCat → T),
      (∀ (E : T) (C : SmallCat), Hom E (R C) → (UObj E → C.Obj)) → False := by
  intro T Hom idT UObj hasTerm R h
  exact PEmpty.elim (h (R emptyCat) emptyCat (idT (R emptyCat)) (hasTerm (R emptyCat)))

/-! ### Part 2a: coYoneda is fully faithful -/

def repDiagToHom {C : SmallCat} {c X : C.Obj} :
    (realize (repDiag C c)).val X → C.Hom c X :=
  Quot.lift (fun p => p.2) (fun _ _ h => match h with | RealizeRel.edge e _ => Fin.elim0 e)

def homToRepDiag {C : SmallCat} {c X : C.Obj} (f : C.Hom c X) :
    (realize (repDiag C c)).val X :=
  Quot.mk (RealizeRel (repDiag C c) X) ⟨⟨0, Nat.zero_lt_one⟩, f⟩

lemma repDiagToHom_homToRepDiag {C : SmallCat} {c X : C.Obj} (f : C.Hom c X) :
    repDiagToHom (homToRepDiag f) = f := rfl

lemma homToRepDiag_repDiagToHom {C : SmallCat} {c X : C.Obj}
    (x : (realize (repDiag C c)).val X) :
    homToRepDiag (repDiagToHom x) = x := by
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨⟨i, hi⟩, f⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    rfl

lemma repDiagToHom_map {C : SmallCat} {c X Y : C.Obj} (u : C.Hom X Y)
    (x : (realize (repDiag C c)).val X) :
    repDiagToHom ((realize (repDiag C c)).map u x) = C.comp u (repDiagToHom x) := by
  induction x using Quot.ind with
  | _ p => rfl

lemma coYoneda_ff (C : SmallCat) (X Y : C.Obj) :
    ∃ inv : (freeLexCat C).Hom ((coYoneda C).obj X) ((coYoneda C).obj Y) → C.Hom X Y,
      (∀ f, inv ((coYoneda C).map f) = f) ∧
      (∀ g, (coYoneda C).map (inv g) = g) := by
  refine ⟨fun g => repDiagToHom (g.app Y (homToRepDiag (C.id Y))), ?_, ?_⟩
  · intro f
    change C.comp (C.id Y) f = f
    exact C.id_comp f
  · intro g
    apply coPshMor_ext
    intro Z x
    induction x using Quot.ind with
    | _ p =>
      rcases p with ⟨⟨i, hi⟩, h⟩
      dsimp [coYoneda, repDiag] at hi h
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      have h1 : Quot.mk (RealizeRel (repDiag C Y) Z) ⟨⟨0, Nat.zero_lt_one⟩, h⟩ =
          (realize (repDiag C Y)).map h (homToRepDiag (C.id Y)) := by
        change _ = Quot.mk (RealizeRel (repDiag C Y) Z) ⟨⟨0, Nat.zero_lt_one⟩, C.comp h (C.id Y)⟩
        rw [C.comp_id]
      have h2 : g.app Z (Quot.mk (RealizeRel (repDiag C Y) Z) ⟨⟨0, Nat.zero_lt_one⟩, h⟩) =
          (realize (repDiag C X)).map h (g.app Y (homToRepDiag (C.id Y))) :=
        (congrArg (g.app Z) h1).trans (g.nat h (homToRepDiag (C.id Y)))
      change Quot.mk (RealizeRel (repDiag C X) Z)
          ⟨⟨0, Nat.zero_lt_one⟩, C.comp h (repDiagToHom (g.app Y (homToRepDiag (C.id Y))))⟩ =
        g.app Z (Quot.mk (RealizeRel (repDiag C Y) Z) ⟨⟨0, Nat.zero_lt_one⟩, h⟩)
      rw [h2]
      let y : (realize (repDiag C X)).val Y := g.app Y (homToRepDiag (C.id Y))
      exact (congrArg homToRepDiag (repDiagToHom_map h y).symm).trans (homToRepDiag_repDiagToHom _)

/-! ### Part 2b: Finite limits in freeLexCat C (colimits in CoPsh C) -/

def homCast {C : SmallCat} {X₁ X₂ Y₁ Y₂ : C.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (f : C.Hom X₁ Y₁) : C.Hom X₂ Y₂ :=
  hX ▸ hY ▸ f

lemma comp_homCast {C : SmallCat} {A₁ A₂ B₁ B₂ X : C.Obj}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (g : C.Hom B₁ X) (f : C.Hom A₁ B₁) :
    C.comp (hB ▸ g) (homCast hA hB f) = hA ▸ C.comp g f := by
  subst hA; subst hB; rfl

lemma homCast_id {C : SmallCat} {X Y : C.Obj} (f : C.Hom X Y) :
    homCast rfl rfl f = f := rfl

lemma quot_mk_eq_of_eq {C : SmallCat} {D : FinDiag C} {X : C.Obj}
    {v₁ v₂ : Fin D.n} (hv : v₁ = v₂) {f₁ : C.Hom (D.obj v₁) X} {f₂ : C.Hom (D.obj v₂) X}
    (hf : hv ▸ f₁ = f₂) :
    Quot.mk (RealizeRel D X) ⟨v₁, f₁⟩ = Quot.mk (RealizeRel D X) ⟨v₂, f₂⟩ := by
  subst hv; subst hf; rfl

lemma cast_comp_eq {C : SmallCat} {A B X Y : C.Obj} (h : A = B) (u : C.Hom X Y) (f : C.Hom A X) :
    h ▸ C.comp u f = C.comp u (h ▸ f) := by
  subst h; rfl

lemma quot_mk_cast_edge {C : SmallCat} {D : FinDiag C} {Z : C.Obj}
    {v₁ v₂ : Fin D.n} (hv : v₁ = v₂) {A B B₀ : C.Obj}
    (hA₁ : A = D.obj v₁) (hA₂ : D.obj v₂ = A) (hB : B₀ = B)
    (u : C.Hom B Z) (f : C.Hom (D.obj v₂) B₀) :
    Quot.mk (RealizeRel D Z) ⟨v₁, hA₁ ▸ C.comp u (homCast hA₂ hB f)⟩ =
    Quot.mk (RealizeRel D Z) ⟨v₂, C.comp (hB.symm ▸ u) f⟩ := by
  subst hv; subst hA₂; subst hB; rfl

lemma quot_mk_cast_tgt {C : SmallCat} {D : FinDiag C} {Z : C.Obj}
    {v₁ v₂ : Fin D.n} (hv : v₁ = v₂) {B : C.Obj}
    (hB₁ : B = D.obj v₁) (hB₂ : D.obj v₂ = B) (u : C.Hom B Z) :
    Quot.mk (RealizeRel D Z) ⟨v₁, hB₁ ▸ u⟩ =
    Quot.mk (RealizeRel D Z) ⟨v₂, hB₂.symm ▸ u⟩ := by
  subst hv; subst hB₂; rfl

lemma cast_cast_eq {C : SmallCat} {A B X : C.Obj} (h₁ : A = B) (h₂ : B = A) (f : C.Hom A X) :
    h₂ ▸ (h₁ ▸ f) = f := by
  subst h₁; rfl

lemma quot_mk_cast_eq {C : SmallCat} {D : FinDiag C} {X : C.Obj}
    {v₁ v₂ : Fin D.n} (hv : v₁ = v₂) {A : C.Obj} (h₁ : D.obj v₁ = A) (h₂ : A = D.obj v₂)
    (f : C.Hom (D.obj v₁) X) :
    Quot.mk (RealizeRel D X) ⟨v₂, h₂ ▸ (h₁ ▸ f)⟩ = Quot.mk (RealizeRel D X) ⟨v₁, f⟩ := by
  subst hv; subst h₁; rfl

lemma quot_mk_cast_fin {C : SmallCat} {D : FinDiag C} {X : C.Obj}
    {v₁ v₂ : Fin D.n} (hv : v₁ = v₂) {A : C.Obj} (h₁ : D.obj v₁ = A) (h₂ : A = D.obj v₂)
    (f : C.Hom (D.obj v₁) X) :
    Quot.mk (RealizeRel D X) ⟨v₁, f⟩ = Quot.mk (RealizeRel D X) ⟨v₂, h₂ ▸ (h₁ ▸ f)⟩ :=
  (quot_mk_cast_eq hv h₁ h₂ f).symm

-- Terminal object in freeLexCat C (empty diagram)

abbrev emptyDiag (C : SmallCat) : FinDiag C where
  n := 0
  m := 0
  src := Fin.elim0
  tgt := Fin.elim0
  obj := Fin.elim0
  edge := fun e => Fin.elim0 e

def emptyDiagDesc {C : SmallCat} (Q : CoPshObj C) : CoPshMor (realize (emptyDiag C)) Q where
  app X := Quot.lift (fun p => Fin.elim0 p.1) (fun _ _ h => match h with | RealizeRel.edge e _ => Fin.elim0 e)
  nat _ x := by
    induction x using Quot.ind with
    | _ p => exact Fin.elim0 p.1

lemma emptyDiagDesc_uniq {C : SmallCat} (Q : CoPshObj C) (f : CoPshMor (realize (emptyDiag C)) Q) :
    f = emptyDiagDesc Q := by
  apply coPshMor_ext
  intro X x
  induction x using Quot.ind with
  | _ p => exact Fin.elim0 p.1

-- Binary product in freeLexCat C (disjoint union of diagrams)

def inlFin {a b : Nat} (i : Fin a) : Fin (a + b) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩

def inrFin {a b : Nat} (j : Fin b) : Fin (a + b) :=
  ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩

def sumFun {α : Type} {a b : Nat} (f : Fin a → α) (g : Fin b → α) (v : Fin (a + b)) : α :=
  if h : v.val < a then f ⟨v.val, h⟩
  else g ⟨v.val - a, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) v.isLt⟩

lemma sumFun_inl {α : Type} {a b : Nat} (f : Fin a → α) (g : Fin b → α) (i : Fin a) :
    sumFun f g (inlFin i) = f i := by
  unfold sumFun inlFin
  simp [i.isLt]

lemma sumFun_inr {α : Type} {a b : Nat} (f : Fin a → α) (g : Fin b → α) (j : Fin b) :
    sumFun f g (inrFin j) = g j := by
  unfold sumFun inrFin
  have h : ¬ (a + j.val < a) := Nat.not_lt.mpr (Nat.le_add_right a j.val)
  simp [h, Nat.add_sub_cancel_left]

def sumDiag {C : SmallCat} (D₁ D₂ : FinDiag C) : FinDiag C where
  n := D₁.n + D₂.n
  m := D₁.m + D₂.m
  src e := sumFun (fun i => inlFin (D₁.src i)) (fun j => inrFin (D₂.src j)) e
  tgt e := sumFun (fun i => inlFin (D₁.tgt i)) (fun j => inrFin (D₂.tgt j)) e
  obj v := sumFun D₁.obj D₂.obj v
  edge e :=
    if h : e.val < D₁.m then
      let i : Fin D₁.m := ⟨e.val, h⟩
      have hsrc : sumFun D₁.obj D₂.obj (sumFun (fun i => inlFin (D₁.src i)) (fun j => inrFin (D₂.src j)) e) = D₁.obj (D₁.src i) := by
        dsimp [sumFun, inlFin]; rw [dif_pos h, dif_pos (D₁.src i).isLt]
      have htgt : sumFun D₁.obj D₂.obj (sumFun (fun i => inlFin (D₁.tgt i)) (fun j => inrFin (D₂.tgt j)) e) = D₁.obj (D₁.tgt i) := by
        dsimp [sumFun, inlFin]; rw [dif_pos h, dif_pos (D₁.tgt i).isLt]
      homCast hsrc.symm htgt.symm (D₁.edge i)
    else
      let j : Fin D₂.m := ⟨e.val - D₁.m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) e.isLt⟩
      have hsrc : sumFun D₁.obj D₂.obj (sumFun (fun i => inlFin (D₁.src i)) (fun j => inrFin (D₂.src j)) e) = D₂.obj (D₂.src j) := by
        have h1 : sumFun (fun i => inlFin (D₁.src i)) (fun j => inrFin (D₂.src j)) e = inrFin (D₂.src j) := by
          unfold sumFun; simp [h]; rfl
        rw [h1, sumFun_inr]
      have htgt : sumFun D₁.obj D₂.obj (sumFun (fun i => inlFin (D₁.tgt i)) (fun j => inrFin (D₂.tgt j)) e) = D₂.obj (D₂.tgt j) := by
        have h1 : sumFun (fun i => inlFin (D₁.tgt i)) (fun j => inrFin (D₂.tgt j)) e = inrFin (D₂.tgt j) := by
          unfold sumFun; simp [h]; rfl
        rw [h1, sumFun_inr]
      homCast hsrc.symm htgt.symm (D₂.edge j)

lemma realize_eq_of_edge {C : SmallCat} {D : FinDiag C} {X : C.Obj}
    (e : Fin D.m) {u v : Fin D.n} (hu : D.src e = u) (hv : D.tgt e = v)
    {A B : C.Obj} (hA : A = D.obj u) (hB : B = D.obj v)
    (g : C.Hom B X) (f : C.Hom A B)
    (hf : D.edge e = homCast (hA.trans (congrArg D.obj hu.symm)) (hB.trans (congrArg D.obj hv.symm)) f) :
    Quot.mk (RealizeRel D X) ⟨u, hA ▸ C.comp g f⟩ = Quot.mk (RealizeRel D X) ⟨v, hB ▸ g⟩ := by
  subst hu; subst hv; subst hA; subst hB
  dsimp [homCast] at hf
  rw [← hf]
  exact Quot.sound (RealizeRel.edge e g)

lemma homCast_congr {C : SmallCat} {α : Type} {F G : α → C.Obj} {A B : C.Obj}
    {x y : α} (hxy : x = y) (f : ∀ a, C.Hom (F a) (G a))
    (h1 : F x = A) (h2 : G x = B) (h3 : F y = A) (h4 : G y = B) :
    homCast h1 h2 (f x) = homCast h3 h4 (f y) := by
  subst hxy; rfl

lemma sumDiag_obj_inl {C : SmallCat} (D₁ D₂ : FinDiag C) (i : Fin D₁.n) :
    (sumDiag D₁ D₂).obj (inlFin i) = D₁.obj i :=
  sumFun_inl D₁.obj D₂.obj i

lemma sumDiag_obj_inr {C : SmallCat} (D₁ D₂ : FinDiag C) (j : Fin D₂.n) :
    (sumDiag D₁ D₂).obj (inrFin j) = D₂.obj j :=
  sumFun_inr D₁.obj D₂.obj j

def sumInl {C : SmallCat} (D₁ D₂ : FinDiag C) :
    CoPshMor (realize D₁) (realize (sumDiag D₁ D₂)) where
  app X := Quot.lift
    (fun p => Quot.mk (RealizeRel (sumDiag D₁ D₂) X)
      ⟨inlFin p.1, (sumDiag_obj_inl D₁ D₂ p.1).symm ▸ p.2⟩)
    (by
      intro a b h
      cases h with
      | edge e g =>
        have hsrc : (sumDiag D₁ D₂).src (inlFin e) = inlFin (D₁.src e) := by dsimp [sumDiag]; exact sumFun_inl _ _ e
        have htgt : (sumDiag D₁ D₂).tgt (inlFin e) = inlFin (D₁.tgt e) := by dsimp [sumDiag]; exact sumFun_inl _ _ e
        apply realize_eq_of_edge (inlFin e) hsrc htgt
          (sumDiag_obj_inl D₁ D₂ (D₁.src e)).symm (sumDiag_obj_inl D₁ D₂ (D₁.tgt e)).symm g (D₁.edge e)
        dsimp [sumDiag, inlFin]
        rw [dif_pos e.isLt])
  nat u x := by
    induction x using Quot.ind with
    | _ p =>
      change Quot.mk (RealizeRel (sumDiag D₁ D₂) _) ⟨inlFin p.1, (sumDiag_obj_inl D₁ D₂ p.1).symm ▸ C.comp u p.2⟩ =
        Quot.mk (RealizeRel (sumDiag D₁ D₂) _) ⟨inlFin p.1, C.comp u ((sumDiag_obj_inl D₁ D₂ p.1).symm ▸ p.2)⟩
      rw [cast_comp_eq]

def sumInr {C : SmallCat} (D₁ D₂ : FinDiag C) :
    CoPshMor (realize D₂) (realize (sumDiag D₁ D₂)) where
  app X := Quot.lift
    (fun p => Quot.mk (RealizeRel (sumDiag D₁ D₂) X)
      ⟨inrFin p.1, (sumDiag_obj_inr D₁ D₂ p.1).symm ▸ p.2⟩)
    (by
      intro a b h
      cases h with
      | edge e g =>
        have hsrc : (sumDiag D₁ D₂).src (inrFin e) = inrFin (D₂.src e) := by dsimp [sumDiag]; exact sumFun_inr _ _ e
        have htgt : (sumDiag D₁ D₂).tgt (inrFin e) = inrFin (D₂.tgt e) := by dsimp [sumDiag]; exact sumFun_inr _ _ e
        apply realize_eq_of_edge (inrFin e) hsrc htgt
          (sumDiag_obj_inr D₁ D₂ (D₂.src e)).symm (sumDiag_obj_inr D₁ D₂ (D₂.tgt e)).symm g (D₂.edge e)
        dsimp [sumDiag, inrFin]
        have hnot : ¬ (D₁.m + e.val < D₁.m) := Nat.not_lt.mpr (Nat.le_add_right D₁.m e.val)
        rw [dif_neg hnot]
        have heq : (⟨D₁.m + e.val - D₁.m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hnot) (Nat.add_lt_add_left e.isLt D₁.m)⟩ : Fin D₂.m) = e := by
          apply Fin.ext; dsimp only; exact Nat.add_sub_cancel_left D₁.m e.val
        exact homCast_congr heq D₂.edge _ _ _ _)
  nat u x := by
    induction x using Quot.ind with
    | _ p =>
      change Quot.mk (RealizeRel (sumDiag D₁ D₂) _) ⟨inrFin p.1, (sumDiag_obj_inr D₁ D₂ p.1).symm ▸ C.comp u p.2⟩ =
        Quot.mk (RealizeRel (sumDiag D₁ D₂) _) ⟨inrFin p.1, C.comp u ((sumDiag_obj_inr D₁ D₂ p.1).symm ▸ p.2)⟩
      rw [cast_comp_eq]

def sumDesc {C : SmallCat} {D₁ D₂ : FinDiag C} {Q : CoPshObj C}
    (f : CoPshMor (realize D₁) Q) (g : CoPshMor (realize D₂) Q) :
    CoPshMor (realize (sumDiag D₁ D₂)) Q where
  app X := Quot.lift
    (fun p =>
      if h : p.1.val < D₁.n then
        have hEq : (sumDiag D₁ D₂).obj p.1 = D₁.obj ⟨p.1.val, h⟩ := by
          dsimp [sumDiag, sumFun]; rw [dif_pos h]
        f.app X (Quot.mk (RealizeRel D₁ X) ⟨⟨p.1.val, h⟩, hEq ▸ p.2⟩)
      else
        have hEq : (sumDiag D₁ D₂).obj p.1 = D₂.obj ⟨p.1.val - D₁.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩ := by
          dsimp [sumDiag, sumFun]; rw [dif_neg h]
        g.app X (Quot.mk (RealizeRel D₂ X) ⟨⟨p.1.val - D₁.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩, hEq ▸ p.2⟩))
    (by
      intro a b hrel
      cases hrel with
      | edge e k =>
        dsimp only
        by_cases he : e.val < D₁.m
        · let i : Fin D₁.m := ⟨e.val, he⟩
          have hsrc_v : ((sumDiag D₁ D₂).src e).val < D₁.n := by
            dsimp [sumDiag, sumFun, inlFin]; rw [dif_pos he]; exact (D₁.src i).isLt
          have htgt_v : ((sumDiag D₁ D₂).tgt e).val < D₁.n := by
            dsimp [sumDiag, sumFun, inlFin]; rw [dif_pos he]; exact (D₁.tgt i).isLt
          rw [dif_pos hsrc_v, dif_pos htgt_v]
          have hsrc_fin : (⟨((sumDiag D₁ D₂).src e).val, hsrc_v⟩ : Fin D₁.n) = D₁.src i := by
            apply Fin.ext; dsimp [sumDiag, sumFun, inlFin]; rw [dif_pos he]
          have htgt_fin : (⟨((sumDiag D₁ D₂).tgt e).val, htgt_v⟩ : Fin D₁.n) = D₁.tgt i := by
            apply Fin.ext; dsimp [sumDiag, sumFun, inlFin]; rw [dif_pos he]
          congr 1
          have hX_eq : D₁.obj (D₁.src i) = (sumDiag D₁ D₂).obj ((sumDiag D₁ D₂).src e) := by
            dsimp [sumDiag, sumFun, inlFin]; rw [dif_pos he, dif_pos (D₁.src i).isLt]
          have hY_eq : D₁.obj (D₁.tgt i) = (sumDiag D₁ D₂).obj ((sumDiag D₁ D₂).tgt e) := by
            dsimp [sumDiag, sumFun, inlFin]; rw [dif_pos he, dif_pos (D₁.tgt i).isLt]
          have hedge : (sumDiag D₁ D₂).edge e = homCast hX_eq hY_eq (D₁.edge i) := by
            dsimp [sumDiag]; rw [dif_pos he]
          rw [hedge, quot_mk_cast_edge hsrc_fin _ hX_eq hY_eq k (D₁.edge i),
              quot_mk_cast_tgt htgt_fin _ hY_eq k]
          exact Quot.sound (RealizeRel.edge i (hY_eq.symm ▸ k))
        · let j : Fin D₂.m := ⟨e.val - D₁.m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt he) e.isLt⟩
          have hsrc_v : ¬ (((sumDiag D₁ D₂).src e).val < D₁.n) := by
            dsimp [sumDiag, sumFun, inrFin]; rw [dif_neg he]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
          have htgt_v : ¬ (((sumDiag D₁ D₂).tgt e).val < D₁.n) := by
            dsimp [sumDiag, sumFun, inrFin]; rw [dif_neg he]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
          rw [dif_neg hsrc_v, dif_neg htgt_v]
          have hsrc_fin : (⟨((sumDiag D₁ D₂).src e).val - D₁.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hsrc_v) ((sumDiag D₁ D₂).src e).isLt⟩ : Fin D₂.n) = D₂.src j := by
            apply Fin.ext; dsimp [sumDiag, sumFun, inrFin]; rw [dif_neg he]; exact Nat.add_sub_cancel_left _ _
          have htgt_fin : (⟨((sumDiag D₁ D₂).tgt e).val - D₁.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt htgt_v) ((sumDiag D₁ D₂).tgt e).isLt⟩ : Fin D₂.n) = D₂.tgt j := by
            apply Fin.ext; dsimp [sumDiag, sumFun, inrFin]; rw [dif_neg he]; exact Nat.add_sub_cancel_left _ _
          congr 1
          have hX_eq : D₂.obj (D₂.src j) = (sumDiag D₁ D₂).obj ((sumDiag D₁ D₂).src e) := by
            have hs : (sumDiag D₁ D₂).src e = inrFin (D₂.src j) := by dsimp [sumDiag, sumFun]; rw [dif_neg he]
            rw [hs]; exact (sumFun_inr D₁.obj D₂.obj (D₂.src j)).symm
          have hY_eq : D₂.obj (D₂.tgt j) = (sumDiag D₁ D₂).obj ((sumDiag D₁ D₂).tgt e) := by
            have ht : (sumDiag D₁ D₂).tgt e = inrFin (D₂.tgt j) := by dsimp [sumDiag, sumFun]; rw [dif_neg he]
            rw [ht]; exact (sumFun_inr D₁.obj D₂.obj (D₂.tgt j)).symm
          have hedge : (sumDiag D₁ D₂).edge e = homCast hX_eq hY_eq (D₂.edge j) := by
            dsimp [sumDiag]; rw [dif_neg he]
          rw [hedge, quot_mk_cast_edge hsrc_fin _ hX_eq hY_eq k (D₂.edge j),
              quot_mk_cast_tgt htgt_fin _ hY_eq k]
          exact Quot.sound (RealizeRel.edge j (hY_eq.symm ▸ k)))
  nat u x := by
    induction x using Quot.ind with
    | _ p =>
      by_cases h : p.1.val < D₁.n
      · have hEq : (sumDiag D₁ D₂).obj p.1 = D₁.obj ⟨p.1.val, h⟩ := by
          dsimp [sumDiag, sumFun]; rw [dif_pos h]
        change (if h : p.1.val < D₁.n then _ else _) = Q.map u (if h : p.1.val < D₁.n then _ else _)
        simp only [dif_pos h]
        have hcomp : Quot.mk (RealizeRel D₁ _) ⟨⟨p.1.val, h⟩, hEq ▸ C.comp u p.2⟩ =
            (realize D₁).map u (Quot.mk (RealizeRel D₁ _) ⟨⟨p.1.val, h⟩, hEq ▸ p.2⟩) := by
          change Quot.mk (RealizeRel D₁ _) ⟨⟨p.1.val, h⟩, hEq ▸ C.comp u p.2⟩ =
            Quot.mk (RealizeRel D₁ _) ⟨⟨p.1.val, h⟩, C.comp u (hEq ▸ p.2)⟩
          rw [cast_comp_eq]
        exact (congrArg (f.app _) hcomp).trans (f.nat u _)
      · have hEq : (sumDiag D₁ D₂).obj p.1 = D₂.obj ⟨p.1.val - D₁.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩ := by
          dsimp [sumDiag, sumFun]; rw [dif_neg h]
        change (if h : p.1.val < D₁.n then _ else _) = Q.map u (if h : p.1.val < D₁.n then _ else _)
        simp only [dif_neg h]
        have hcomp : Quot.mk (RealizeRel D₂ _) ⟨⟨p.1.val - D₁.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩, hEq ▸ C.comp u p.2⟩ =
            (realize D₂).map u (Quot.mk (RealizeRel D₂ _) ⟨⟨p.1.val - D₁.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩, hEq ▸ p.2⟩) := by
          change Quot.mk (RealizeRel D₂ _) ⟨⟨p.1.val - D₁.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩, hEq ▸ C.comp u p.2⟩ =
            Quot.mk (RealizeRel D₂ _) ⟨⟨p.1.val - D₁.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩, C.comp u (hEq ▸ p.2)⟩
          rw [cast_comp_eq]
        exact (congrArg (g.app _) hcomp).trans (g.nat u _)

lemma sumDesc_inl {C : SmallCat} {D₁ D₂ : FinDiag C} {Q : CoPshObj C}
    (f : CoPshMor (realize D₁) Q) (g : CoPshMor (realize D₂) Q) :
    coPshComp (sumDesc f g) (sumInl D₁ D₂) = f := by
  apply coPshMor_ext
  intro X x
  induction x using Quot.ind with
  | _ p =>
    dsimp [coPshComp, sumDesc, sumInl, inlFin]
    rw [dif_pos p.1.isLt]
    congr 1
    exact quot_mk_cast_eq rfl _ _ p.2

lemma sumDesc_inr {C : SmallCat} {D₁ D₂ : FinDiag C} {Q : CoPshObj C}
    (f : CoPshMor (realize D₁) Q) (g : CoPshMor (realize D₂) Q) :
    coPshComp (sumDesc f g) (sumInr D₁ D₂) = g := by
  apply coPshMor_ext
  intro X x
  induction x using Quot.ind with
  | _ p =>
    dsimp [coPshComp, sumDesc, sumInr, inrFin]
    have hnot : ¬ (D₁.n + p.1.val < D₁.n) := Nat.not_lt.mpr (Nat.le_add_right D₁.n p.1.val)
    rw [dif_neg hnot]
    have hp : (⟨D₁.n + p.1.val - D₁.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hnot) (Nat.add_lt_add_left p.1.isLt D₁.n)⟩ : Fin D₂.n) = p.1 := by
      apply Fin.ext; exact Nat.add_sub_cancel_left D₁.n p.1.val
    congr 1
    exact quot_mk_cast_eq hp.symm _ _ p.2

lemma sumDesc_uniq {C : SmallCat} {D₁ D₂ : FinDiag C} {Q : CoPshObj C}
    (k : CoPshMor (realize (sumDiag D₁ D₂)) Q) :
    k = sumDesc (coPshComp k (sumInl D₁ D₂)) (coPshComp k (sumInr D₁ D₂)) := by
  apply coPshMor_ext
  intro X x
  induction x using Quot.ind with
  | _ p =>
    dsimp [sumDesc, coPshComp, sumInl, sumInr]
    by_cases h : p.1.val < D₁.n
    · rw [dif_pos h]
      congr 1
      have hv : inlFin (⟨p.1.val, h⟩ : Fin D₁.n) = p.1 := by apply Fin.ext; rfl
      exact quot_mk_cast_fin hv.symm _ _ p.2
    · rw [dif_neg h]
      congr 1
      have hv : inrFin (⟨p.1.val - D₁.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩ : Fin D₂.n) = p.1 := by
        apply Fin.ext; dsimp [inrFin]; exact Nat.add_sub_of_le (Nat.le_of_not_lt h)
      exact quot_mk_cast_fin hv.symm _ _ p.2

-- Equalizer in freeLexCat C (coequalizer in CoPsh C)

def chooseRep {C : SmallCat} {X Y : FinDiag C} (f : CoPshMor (realize Y) (realize X))
    (v : Fin Y.n) : Σ u : Fin X.n, C.Hom (X.obj u) (Y.obj v) :=
  Classical.choose (Quot.exists_rep (f.app (Y.obj v) (Quot.mk (RealizeRel Y (Y.obj v)) ⟨v, C.id (Y.obj v)⟩)))

lemma chooseRep_spec {C : SmallCat} {X Y : FinDiag C} (f : CoPshMor (realize Y) (realize X))
    (v : Fin Y.n) :
    Quot.mk (RealizeRel X (Y.obj v)) (chooseRep f v) =
      f.app (Y.obj v) (Quot.mk (RealizeRel Y (Y.obj v)) ⟨v, C.id (Y.obj v)⟩) :=
  Classical.choose_spec (Quot.exists_rep (f.app (Y.obj v) (Quot.mk (RealizeRel Y (Y.obj v)) ⟨v, C.id (Y.obj v)⟩)))

lemma coPshMor_realize_apply {C : SmallCat} {X Y : FinDiag C}
    (f : CoPshMor (realize Y) (realize X)) {Z : C.Obj} (v : Fin Y.n) (h : C.Hom (Y.obj v) Z) :
    f.app Z (Quot.mk (RealizeRel Y Z) ⟨v, h⟩) =
      Quot.mk (RealizeRel X Z) ⟨(chooseRep f v).1, C.comp h (chooseRep f v).2⟩ := by
  have h1 : Quot.mk (RealizeRel Y Z) ⟨v, h⟩ =
      (realize Y).map h (Quot.mk (RealizeRel Y (Y.obj v)) ⟨v, C.id (Y.obj v)⟩) := by
    change _ = Quot.mk (RealizeRel Y Z) ⟨v, C.comp h (C.id (Y.obj v))⟩
    rw [C.comp_id]
  exact (congrArg (f.app Z) h1).trans ((f.nat h _).trans (congrArg ((realize X).map h) (chooseRep_spec f v).symm))

def coeqDiag {C : SmallCat} {X Y : FinDiag C}
    (f g : CoPshMor (realize Y) (realize X)) : FinDiag C where
  n := X.n + Y.n
  m := X.m + (Y.n + Y.n)
  src e :=
    sumFun (fun i => inlFin (X.src i))
      (sumFun (fun v => inlFin (chooseRep f v).1) (fun v => inlFin (chooseRep g v).1)) e
  tgt e :=
    sumFun (fun i => inlFin (X.tgt i))
      (sumFun (fun v => inrFin v) (fun v => inrFin v)) e
  obj v := sumFun X.obj Y.obj v
  edge e :=
    if h1 : e.val < X.m then
      let i : Fin X.m := ⟨e.val, h1⟩
      have hsrc : sumFun X.obj Y.obj (sumFun (fun i => inlFin (X.src i)) (sumFun (fun v => inlFin (chooseRep f v).1) (fun v => inlFin (chooseRep g v).1)) e) = X.obj (X.src i) := by
        dsimp [sumFun, inlFin]; rw [dif_pos h1, dif_pos (X.src i).isLt]
      have htgt : sumFun X.obj Y.obj (sumFun (fun i => inlFin (X.tgt i)) (sumFun (fun v => inrFin v) (fun v => inrFin v)) e) = X.obj (X.tgt i) := by
        dsimp [sumFun, inlFin]; rw [dif_pos h1, dif_pos (X.tgt i).isLt]
      homCast hsrc.symm htgt.symm (X.edge i)
    else
      let e' : Fin (Y.n + Y.n) := ⟨e.val - X.m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) e.isLt⟩
      if h2 : e'.val < Y.n then
        let v : Fin Y.n := ⟨e'.val, h2⟩
        have hsrc : sumFun X.obj Y.obj (sumFun (fun i => inlFin (X.src i)) (sumFun (fun v => inlFin (chooseRep f v).1) (fun v => inlFin (chooseRep g v).1)) e) = X.obj (chooseRep f v).1 := by
          dsimp [sumFun, inlFin]; rw [dif_neg h1, dif_pos h2, dif_pos (chooseRep f v).1.isLt]
        have htgt : sumFun X.obj Y.obj (sumFun (fun i => inlFin (X.tgt i)) (sumFun (fun v => inrFin v) (fun v => inrFin v)) e) = Y.obj v := by
          have ht : sumFun (fun i => inlFin (X.tgt i)) (sumFun (fun v => inrFin v) (fun v => inrFin v)) e = inrFin v := by
            dsimp [sumFun]; rw [dif_neg h1, dif_pos h2]
          rw [ht, sumFun_inr]
        homCast hsrc.symm htgt.symm (chooseRep f v).2
      else
        let v : Fin Y.n := ⟨e'.val - Y.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) e'.isLt⟩
        have hsrc : sumFun X.obj Y.obj (sumFun (fun i => inlFin (X.src i)) (sumFun (fun v => inlFin (chooseRep f v).1) (fun v => inlFin (chooseRep g v).1)) e) = X.obj (chooseRep g v).1 := by
          dsimp [sumFun, inlFin]; rw [dif_neg h1, dif_neg h2, dif_pos (chooseRep g v).1.isLt]
        have htgt : sumFun X.obj Y.obj (sumFun (fun i => inlFin (X.tgt i)) (sumFun (fun v => inrFin v) (fun v => inrFin v)) e) = Y.obj v := by
          have ht : sumFun (fun i => inlFin (X.tgt i)) (sumFun (fun v => inrFin v) (fun v => inrFin v)) e = inrFin v := by
            dsimp [sumFun]; rw [dif_neg h1, dif_neg h2]
          rw [ht, sumFun_inr]
        homCast hsrc.symm htgt.symm (chooseRep g v).2

lemma coeqDiag_obj_inl {C : SmallCat} {X Y : FinDiag C} (f g : CoPshMor (realize Y) (realize X))
    (u : Fin X.n) : (coeqDiag f g).obj (inlFin u) = X.obj u :=
  sumFun_inl X.obj Y.obj u

lemma coeqDiag_obj_inr {C : SmallCat} {X Y : FinDiag C} (f g : CoPshMor (realize Y) (realize X))
    (v : Fin Y.n) : (coeqDiag f g).obj (inrFin v) = Y.obj v :=
  sumFun_inr X.obj Y.obj v

def coeqIncl {C : SmallCat} {X Y : FinDiag C}
    (f g : CoPshMor (realize Y) (realize X)) :
    CoPshMor (realize X) (realize (coeqDiag f g)) where
  app Z := Quot.lift
    (fun p => Quot.mk (RealizeRel (coeqDiag f g) Z)
      ⟨inlFin p.1, (coeqDiag_obj_inl f g p.1).symm ▸ p.2⟩)
    (by
      intro a b h
      cases h with
      | edge e k =>
        have hsrc : (coeqDiag f g).src (inlFin e) = inlFin (X.src e) := by dsimp [coeqDiag]; exact sumFun_inl _ _ e
        have htgt : (coeqDiag f g).tgt (inlFin e) = inlFin (X.tgt e) := by dsimp [coeqDiag]; exact sumFun_inl _ _ e
        apply realize_eq_of_edge (inlFin e) hsrc htgt
          (coeqDiag_obj_inl f g (X.src e)).symm (coeqDiag_obj_inl f g (X.tgt e)).symm k (X.edge e)
        dsimp [coeqDiag, inlFin]
        rw [dif_pos e.isLt])
  nat u x := by
    induction x using Quot.ind with
    | _ p =>
      change Quot.mk (RealizeRel (coeqDiag f g) _) ⟨inlFin p.1, (coeqDiag_obj_inl f g p.1).symm ▸ C.comp u p.2⟩ =
        Quot.mk (RealizeRel (coeqDiag f g) _) ⟨inlFin p.1, C.comp u ((coeqDiag_obj_inl f g p.1).symm ▸ p.2)⟩
      rw [cast_comp_eq]

lemma coeq_edge_f {C : SmallCat} {X Y : FinDiag C}
    (f g : CoPshMor (realize Y) (realize X)) {Z : C.Obj} (v : Fin Y.n) (h : C.Hom (Y.obj v) Z) :
    Quot.mk (RealizeRel (coeqDiag f g) Z)
      ⟨inlFin (chooseRep f v).1, (coeqDiag_obj_inl f g (chooseRep f v).1).symm ▸ C.comp h (chooseRep f v).2⟩ =
    Quot.mk (RealizeRel (coeqDiag f g) Z)
      ⟨inrFin v, (coeqDiag_obj_inr f g v).symm ▸ h⟩ := by
  let e : Fin (X.m + (Y.n + Y.n)) := inrFin (inlFin v)
  have hsrc : (coeqDiag f g).src e = inlFin (chooseRep f v).1 := by
    dsimp [coeqDiag, e]; rw [sumFun_inr, sumFun_inl]
  have htgt : (coeqDiag f g).tgt e = inrFin v := by
    dsimp [coeqDiag, e]; rw [sumFun_inr, sumFun_inl]
  apply realize_eq_of_edge e hsrc htgt
    (coeqDiag_obj_inl f g (chooseRep f v).1).symm (coeqDiag_obj_inr f g v).symm h (chooseRep f v).2
  dsimp [coeqDiag, e, inrFin, inlFin]
  have h1 : ¬ (X.m + v.val < X.m) := Nat.not_lt.mpr (Nat.le_add_right X.m v.val)
  rw [dif_neg h1]
  have h2 : X.m + v.val - X.m < Y.n := by rw [Nat.add_sub_cancel_left]; exact v.isLt
  rw [dif_pos h2]
  have hv : (⟨X.m + v.val - X.m, h2⟩ : Fin Y.n) = v := by
    apply Fin.ext; dsimp only; exact Nat.add_sub_cancel_left X.m v.val
  exact homCast_congr hv (fun w => (chooseRep f w).2) _ _ _ _

lemma coeq_edge_g {C : SmallCat} {X Y : FinDiag C}
    (f g : CoPshMor (realize Y) (realize X)) {Z : C.Obj} (v : Fin Y.n) (h : C.Hom (Y.obj v) Z) :
    Quot.mk (RealizeRel (coeqDiag f g) Z)
      ⟨inlFin (chooseRep g v).1, (coeqDiag_obj_inl f g (chooseRep g v).1).symm ▸ C.comp h (chooseRep g v).2⟩ =
    Quot.mk (RealizeRel (coeqDiag f g) Z)
      ⟨inrFin v, (coeqDiag_obj_inr f g v).symm ▸ h⟩ := by
  let e : Fin (X.m + (Y.n + Y.n)) := inrFin (inrFin v)
  have hsrc : (coeqDiag f g).src e = inlFin (chooseRep g v).1 := by
    dsimp [coeqDiag, e]; rw [sumFun_inr, sumFun_inr]
  have htgt : (coeqDiag f g).tgt e = inrFin v := by
    dsimp [coeqDiag, e]; rw [sumFun_inr, sumFun_inr]
  apply realize_eq_of_edge e hsrc htgt
    (coeqDiag_obj_inl f g (chooseRep g v).1).symm (coeqDiag_obj_inr f g v).symm h (chooseRep g v).2
  dsimp [coeqDiag, e, inrFin]
  have h1 : ¬ (X.m + (Y.n + v.val) < X.m) := Nat.not_lt.mpr (Nat.le_add_right X.m _)
  rw [dif_neg h1]
  have h2 : ¬ (X.m + (Y.n + v.val) - X.m < Y.n) := by
    rw [Nat.add_sub_cancel_left]; exact Nat.not_lt.mpr (Nat.le_add_right Y.n v.val)
  rw [dif_neg h2]
  have hv : (⟨X.m + (Y.n + v.val) - X.m - Y.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) (Nat.add_lt_add_left (Nat.add_lt_add_left v.isLt Y.n) X.m))⟩ : Fin Y.n) = v := by
    apply Fin.ext; dsimp only; rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  exact homCast_congr hv (fun w => (chooseRep g w).2) _ _ _ _

lemma coeqIncl_cond {C : SmallCat} {X Y : FinDiag C}
    (f g : CoPshMor (realize Y) (realize X)) :
    coPshComp (coeqIncl f g) f = coPshComp (coeqIncl f g) g := by
  apply coPshMor_ext
  intro Z x
  induction x using Quot.ind with
  | _ p =>
    dsimp [coPshComp]
    rw [coPshMor_realize_apply f p.1 p.2, coPshMor_realize_apply g p.1 p.2]
    exact (coeq_edge_f f g p.1 p.2).trans (coeq_edge_g f g p.1 p.2).symm

def coeqDesc {C : SmallCat} {X Y : FinDiag C} {Q : CoPshObj C}
    (f g : CoPshMor (realize Y) (realize X))
    (k : CoPshMor (realize X) Q) (hk : coPshComp k f = coPshComp k g) :
    CoPshMor (realize (coeqDiag f g)) Q where
  app Z := Quot.lift
    (fun p =>
      if h : p.1.val < X.n then
        have hEq : (coeqDiag f g).obj p.1 = X.obj ⟨p.1.val, h⟩ := by
          dsimp [coeqDiag, sumFun]; rw [dif_pos h]
        k.app Z (Quot.mk (RealizeRel X Z) ⟨⟨p.1.val, h⟩, hEq ▸ p.2⟩)
      else
        have hEq : (coeqDiag f g).obj p.1 = Y.obj ⟨p.1.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩ := by
          dsimp [coeqDiag, sumFun]; rw [dif_neg h]
        k.app Z (f.app Z (Quot.mk (RealizeRel Y Z) ⟨⟨p.1.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩, hEq ▸ p.2⟩)))
    (by
      intro a b hrel
      cases hrel with
      | edge e u =>
        dsimp only
        by_cases h1 : e.val < X.m
        · let i : Fin X.m := ⟨e.val, h1⟩
          have hsrc_v : ((coeqDiag f g).src e).val < X.n := by
            dsimp [coeqDiag, sumFun, inlFin]; rw [dif_pos h1]; exact (X.src i).isLt
          have htgt_v : ((coeqDiag f g).tgt e).val < X.n := by
            dsimp [coeqDiag, sumFun, inlFin]; rw [dif_pos h1]; exact (X.tgt i).isLt
          rw [dif_pos hsrc_v, dif_pos htgt_v]
          have hsrc_fin : (⟨((coeqDiag f g).src e).val, hsrc_v⟩ : Fin X.n) = X.src i := by
            apply Fin.ext; dsimp [coeqDiag, sumFun, inlFin]; rw [dif_pos h1]
          have htgt_fin : (⟨((coeqDiag f g).tgt e).val, htgt_v⟩ : Fin X.n) = X.tgt i := by
            apply Fin.ext; dsimp [coeqDiag, sumFun, inlFin]; rw [dif_pos h1]
          congr 1
          have hX_eq : X.obj (X.src i) = (coeqDiag f g).obj ((coeqDiag f g).src e) := by
            dsimp [coeqDiag, sumFun, inlFin]; rw [dif_pos h1, dif_pos (X.src i).isLt]
          have hY_eq : X.obj (X.tgt i) = (coeqDiag f g).obj ((coeqDiag f g).tgt e) := by
            dsimp [coeqDiag, sumFun, inlFin]; rw [dif_pos h1, dif_pos (X.tgt i).isLt]
          have hedge : (coeqDiag f g).edge e = homCast hX_eq hY_eq (X.edge i) := by
            dsimp [coeqDiag]; rw [dif_pos h1]
          rw [hedge, quot_mk_cast_edge hsrc_fin _ hX_eq hY_eq u (X.edge i),
              quot_mk_cast_tgt htgt_fin _ hY_eq u]
          exact Quot.sound (RealizeRel.edge i (hY_eq.symm ▸ u))
        · let e' : Fin (Y.n + Y.n) := ⟨e.val - X.m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) e.isLt⟩
          by_cases h2 : e'.val < Y.n
          · let v : Fin Y.n := ⟨e'.val, h2⟩
            have hsrc_v : ((coeqDiag f g).src e).val < X.n := by
              dsimp [coeqDiag, sumFun, inlFin]; rw [dif_neg h1, dif_pos h2]; exact (chooseRep f v).1.isLt
            have htgt_v : ¬ (((coeqDiag f g).tgt e).val < X.n) := by
              dsimp [coeqDiag, sumFun, inrFin]; rw [dif_neg h1, dif_pos h2]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
            rw [dif_pos hsrc_v, dif_neg htgt_v]
            have hsrc_fin : (⟨((coeqDiag f g).src e).val, hsrc_v⟩ : Fin X.n) = (chooseRep f v).1 := by
              apply Fin.ext; dsimp [coeqDiag, sumFun, inlFin]; rw [dif_neg h1, dif_pos h2]
            have htgt_fin : (⟨((coeqDiag f g).tgt e).val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt htgt_v) ((coeqDiag f g).tgt e).isLt⟩ : Fin Y.n) = v := by
              apply Fin.ext; dsimp [coeqDiag, sumFun, inrFin]; rw [dif_neg h1, dif_pos h2]; exact Nat.add_sub_cancel_left _ _
            have hX_eq : X.obj (chooseRep f v).1 = (coeqDiag f g).obj ((coeqDiag f g).src e) := by
              have hs : (coeqDiag f g).src e = inlFin (chooseRep f v).1 := by
                dsimp [coeqDiag, sumFun]; rw [dif_neg h1, dif_pos h2]
              rw [hs]; exact (sumFun_inl X.obj Y.obj (chooseRep f v).1).symm
            have hY_eq : Y.obj v = (coeqDiag f g).obj ((coeqDiag f g).tgt e) := by
              have ht : (coeqDiag f g).tgt e = inrFin v := by
                dsimp [coeqDiag, sumFun]; rw [dif_neg h1, dif_pos h2]
              rw [ht]; exact (sumFun_inr X.obj Y.obj v).symm
            have hedge : (coeqDiag f g).edge e = homCast hX_eq hY_eq (chooseRep f v).2 := by
              dsimp [coeqDiag]; rw [dif_neg h1, dif_pos h2]
            rw [hedge, quot_mk_cast_edge hsrc_fin _ hX_eq hY_eq u (chooseRep f v).2,
                quot_mk_cast_tgt htgt_fin _ hY_eq u]
            exact congrArg (k.app Z) (coPshMor_realize_apply f v (hY_eq.symm ▸ u)).symm
          · let v : Fin Y.n := ⟨e'.val - Y.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) e'.isLt⟩
            have hsrc_v : ((coeqDiag f g).src e).val < X.n := by
              dsimp [coeqDiag, sumFun, inlFin]; rw [dif_neg h1, dif_neg h2]; exact (chooseRep g v).1.isLt
            have htgt_v : ¬ (((coeqDiag f g).tgt e).val < X.n) := by
              dsimp [coeqDiag, sumFun, inrFin]; rw [dif_neg h1, dif_neg h2]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
            rw [dif_pos hsrc_v, dif_neg htgt_v]
            have hsrc_fin : (⟨((coeqDiag f g).src e).val, hsrc_v⟩ : Fin X.n) = (chooseRep g v).1 := by
              apply Fin.ext; dsimp [coeqDiag, sumFun, inlFin]; rw [dif_neg h1, dif_neg h2]
            have htgt_fin : (⟨((coeqDiag f g).tgt e).val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt htgt_v) ((coeqDiag f g).tgt e).isLt⟩ : Fin Y.n) = v := by
              apply Fin.ext; dsimp [coeqDiag, sumFun, inrFin]; rw [dif_neg h1, dif_neg h2]; exact Nat.add_sub_cancel_left _ _
            have hX_eq : X.obj (chooseRep g v).1 = (coeqDiag f g).obj ((coeqDiag f g).src e) := by
              have hs : (coeqDiag f g).src e = inlFin (chooseRep g v).1 := by
                dsimp [coeqDiag, sumFun]; rw [dif_neg h1, dif_neg h2]
              rw [hs]; exact (sumFun_inl X.obj Y.obj (chooseRep g v).1).symm
            have hY_eq : Y.obj v = (coeqDiag f g).obj ((coeqDiag f g).tgt e) := by
              have ht : (coeqDiag f g).tgt e = inrFin v := by
                dsimp [coeqDiag, sumFun]; rw [dif_neg h1, dif_neg h2]
              rw [ht]; exact (sumFun_inr X.obj Y.obj v).symm
            have hedge : (coeqDiag f g).edge e = homCast hX_eq hY_eq (chooseRep g v).2 := by
              dsimp [coeqDiag]; rw [dif_neg h1, dif_neg h2]
            rw [hedge, quot_mk_cast_edge hsrc_fin _ hX_eq hY_eq u (chooseRep g v).2,
                quot_mk_cast_tgt htgt_fin _ hY_eq u]
            have hkf := congrArg (fun m => m.app Z (Quot.mk (RealizeRel Y Z) ⟨v, hY_eq.symm ▸ u⟩)) hk
            dsimp [coPshComp] at hkf
            exact (congrArg (k.app Z) (coPshMor_realize_apply g v (hY_eq.symm ▸ u)).symm).trans hkf.symm)
  nat u x := by
    induction x using Quot.ind with
    | _ p =>
      by_cases h : p.1.val < X.n
      · have hEq : (coeqDiag f g).obj p.1 = X.obj ⟨p.1.val, h⟩ := by
          dsimp [coeqDiag, sumFun]; rw [dif_pos h]
        change (if h : p.1.val < X.n then _ else _) = Q.map u (if h : p.1.val < X.n then _ else _)
        simp only [dif_pos h]
        have hcomp : Quot.mk (RealizeRel X _) ⟨⟨p.1.val, h⟩, hEq ▸ C.comp u p.2⟩ =
            (realize X).map u (Quot.mk (RealizeRel X _) ⟨⟨p.1.val, h⟩, hEq ▸ p.2⟩) := by
          change Quot.mk (RealizeRel X _) ⟨⟨p.1.val, h⟩, hEq ▸ C.comp u p.2⟩ =
            Quot.mk (RealizeRel X _) ⟨⟨p.1.val, h⟩, C.comp u (hEq ▸ p.2)⟩
          rw [cast_comp_eq]
        exact (congrArg (k.app _) hcomp).trans (k.nat u _)
      · have hEq : (coeqDiag f g).obj p.1 = Y.obj ⟨p.1.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩ := by
          dsimp [coeqDiag, sumFun]; rw [dif_neg h]
        change (if h : p.1.val < X.n then _ else _) = Q.map u (if h : p.1.val < X.n then _ else _)
        simp only [dif_neg h]
        have hcomp : Quot.mk (RealizeRel Y _) ⟨⟨p.1.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩, hEq ▸ C.comp u p.2⟩ =
            (realize Y).map u (Quot.mk (RealizeRel Y _) ⟨⟨p.1.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩, hEq ▸ p.2⟩) := by
          change Quot.mk (RealizeRel Y _) ⟨⟨p.1.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩, hEq ▸ C.comp u p.2⟩ =
            Quot.mk (RealizeRel Y _) ⟨⟨p.1.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩, C.comp u (hEq ▸ p.2)⟩
          rw [cast_comp_eq]
        exact (congrArg (fun z => k.app _ (f.app _ z)) hcomp).trans
          ((congrArg (k.app _) (f.nat u _)).trans (k.nat u _))

lemma coeqDesc_congr {C : SmallCat} {X Y : FinDiag C} {Q : CoPshObj C}
    (f g : CoPshMor (realize Y) (realize X))
    {k₁ k₂ : CoPshMor (realize X) Q} (h : k₁ = k₂)
    (hk₁ : coPshComp k₁ f = coPshComp k₁ g) (hk₂ : coPshComp k₂ f = coPshComp k₂ g) :
    coeqDesc f g k₁ hk₁ = coeqDesc f g k₂ hk₂ := by
  subst h; rfl

lemma coeqDesc_comp {C : SmallCat} {X Y : FinDiag C} {Q : CoPshObj C}
    (f g : CoPshMor (realize Y) (realize X))
    (k : CoPshMor (realize X) Q) (hk : coPshComp k f = coPshComp k g) :
    coPshComp (coeqDesc f g k hk) (coeqIncl f g) = k := by
  apply coPshMor_ext
  intro Z x
  induction x using Quot.ind with
  | _ p =>
    dsimp [coPshComp, coeqDesc, coeqIncl, inlFin]
    rw [dif_pos p.1.isLt]
    congr 1
    exact quot_mk_cast_eq rfl _ _ p.2

lemma coeqDesc_uniq {C : SmallCat} {X Y : FinDiag C} {Q : CoPshObj C}
    (f g : CoPshMor (realize Y) (realize X))
    (m : CoPshMor (realize (coeqDiag f g)) Q)
    (hk : coPshComp (coPshComp m (coeqIncl f g)) f = coPshComp (coPshComp m (coeqIncl f g)) g) :
    m = coeqDesc f g (coPshComp m (coeqIncl f g)) hk := by
  apply coPshMor_ext
  intro Z x
  induction x using Quot.ind with
  | _ p =>
    dsimp [coeqDesc, coPshComp, coeqIncl]
    by_cases h : p.1.val < X.n
    · rw [dif_pos h]
      congr 1
      have hv : inlFin (⟨p.1.val, h⟩ : Fin X.n) = p.1 := by apply Fin.ext; rfl
      exact quot_mk_cast_fin hv.symm _ _ p.2
    · rw [dif_neg h]
      let v : Fin Y.n := ⟨p.1.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.1.isLt⟩
      have hv : inrFin v = p.1 := by
        apply Fin.ext; dsimp [inrFin, v]; exact Nat.add_sub_of_le (Nat.le_of_not_lt h)
      have hEq : (coeqDiag f g).obj p.1 = Y.obj v := by
        dsimp [coeqDiag, sumFun]; rw [dif_neg h]
      have hf := coPshMor_realize_apply f v (hEq ▸ p.2)
      have hedge : (coeqIncl f g).app Z (Quot.mk (RealizeRel X Z) ⟨(chooseRep f v).1, C.comp (hEq ▸ p.2) (chooseRep f v).2⟩) =
          Quot.mk (RealizeRel (coeqDiag f g) Z) ⟨inrFin v, (coeqDiag_obj_inr f g v).symm ▸ (hEq ▸ p.2)⟩ := by
        dsimp [coeqIncl]
        exact coeq_edge_f f g v (hEq ▸ p.2)
      have h1 : (coeqIncl f g).app Z (f.app Z (Quot.mk (RealizeRel Y Z) ⟨v, hEq ▸ p.2⟩)) =
          Quot.mk (RealizeRel (coeqDiag f g) Z) p :=
        (congrArg ((coeqIncl f g).app Z) hf).trans
          (hedge.trans (quot_mk_cast_eq hv.symm hEq (coeqDiag_obj_inr f g v).symm p.2))
      exact (congrArg (m.app Z) h1).symm

def freeLexHasFinLim (C : SmallCat) : HasFinLim (freeLexCat C) where
  term := emptyDiag C
  isTerm := {
    to := fun D => emptyDiagDesc (realize D)
    uniq := fun D f => emptyDiagDesc_uniq (realize D) f
  }
  prod := sumDiag
  isProd := fun D₁ D₂ => {
    fst := sumInl D₁ D₂
    snd := sumInr D₁ D₂
    lift := fun f g => sumDesc f g
    fst_lift := fun f g => sumDesc_inl f g
    snd_lift := fun f g => sumDesc_inr f g
    uniq := fun h => sumDesc_uniq h
  }
  eqObj := fun f g => coeqDiag f g
  isEq := fun f g => {
    ι := coeqIncl f g
    cond := coeqIncl_cond f g
    lift := fun h hh => coeqDesc f g h hh
    ι_lift := fun h hh => coeqDesc_comp f g h hh
    uniq := fun k hh => coeqDesc_uniq f g k hh
  }

/-! ### Part 2c: lexExt G preserves finite limits and restricts to G -/

def evalCoPsh {C S : SmallCat} (G : DiagFunc C S) (s : S.Obj) : CoPshObj C where
  val c := (G.obj c).val s
  map f x := (G.map f).app s x
  map_id x := by rw [G.map_id]; rfl
  map_comp g f x := by rw [G.map_comp]; rfl

def lexExt_preservesFinLim {C S : SmallCat} (G : DiagFunc C S) :
    DiagPreservesFinLim (freeLexHasFinLim C) (lexExt G) where
  termIso := mkPshIso
    { app := fun _ _ => PUnit.unit, nat := fun _ _ => rfl }
    { app := fun s _ => emptyDiagDesc (evalCoPsh G s),
      nat := fun _ _ => (emptyDiagDesc_uniq _ _).symm }
    (fun _ y => by cases y; rfl)
    (fun s x => (emptyDiagDesc_uniq (evalCoPsh G s) x).symm)
  prodIso D₁ D₂ := by
    refine ⟨mkPshIso
      { app := fun s η => (coPshComp η (sumInl D₁ D₂), coPshComp η (sumInr D₁ D₂)),
        nat := fun _ _ => rfl }
      { app := fun s p => sumDesc p.1 p.2,
        nat := fun u p => by
          apply coPshMor_ext
          intro c z
          have h1 : ((lexExt G).obj (sumDiag D₁ D₂)).map u (sumDesc p.1 p.2) =
              sumDesc (coPshComp (((lexExt G).obj (sumDiag D₁ D₂)).map u (sumDesc p.1 p.2)) (sumInl D₁ D₂))
                      (coPshComp (((lexExt G).obj (sumDiag D₁ D₂)).map u (sumDesc p.1 p.2)) (sumInr D₁ D₂)) :=
            sumDesc_uniq _
          have hL : coPshComp (((lexExt G).obj (sumDiag D₁ D₂)).map u (sumDesc p.1 p.2)) (sumInl D₁ D₂) =
              ((lexExt G).obj D₁).map u p.1 := by
            apply coPshMor_ext; intro d w
            exact congrArg ((G.obj d).map u) (congrArg (fun m => m.app d w) (sumDesc_inl p.1 p.2))
          have hR : coPshComp (((lexExt G).obj (sumDiag D₁ D₂)).map u (sumDesc p.1 p.2)) (sumInr D₁ D₂) =
              ((lexExt G).obj D₂).map u p.2 := by
            apply coPshMor_ext; intro d w
            exact congrArg ((G.obj d).map u) (congrArg (fun m => m.app d w) (sumDesc_inr p.1 p.2))
          rw [hL, hR] at h1
          exact congrArg (fun m => m.app c z) h1.symm }
      (fun s p => by cases p; exact Prod.ext (sumDesc_inl _ _) (sumDesc_inr _ _))
      (fun s η => (sumDesc_uniq η).symm), fun _ _ => rfl⟩
  eqIso {X Y} f g := by
    let hom : PshMor ((lexExt G).obj (coeqDiag f g)) (pshEq ((lexExt G).map f) ((lexExt G).map g)) := {
      app := fun s η => ⟨coPshComp η (coeqIncl f g), by
        apply coPshMor_ext; intro c z
        exact congrArg (η.app c) (congrArg (fun m => m.app c z) (coeqIncl_cond f g))⟩
      nat := fun _ _ => rfl
    }
    let inv : PshMor (pshEq ((lexExt G).map f) ((lexExt G).map g)) ((lexExt G).obj (coeqDiag f g)) := {
      app := fun s p => coeqDesc f g p.1 p.2
      nat := fun u p => by
        have h1 := coeqDesc_uniq f g (((lexExt G).obj (coeqDiag f g)).map u (coeqDesc f g p.1 p.2))
          (by
            apply coPshMor_ext; intro d w
            have hcomp := congrArg (fun m => m.app d (f.app d w)) (coeqDesc_comp f g p.1 p.2)
            have hcomp2 := congrArg (fun m => m.app d (g.app d w)) (coeqDesc_comp f g p.1 p.2)
            exact (congrArg ((G.obj d).map u) hcomp).trans
              ((congrArg ((G.obj d).map u) (congrArg (fun m => m.app d w) p.2)).trans
                (congrArg ((G.obj d).map u) hcomp2).symm))
        have h2 : coPshComp (((lexExt G).obj (coeqDiag f g)).map u (coeqDesc f g p.1 p.2)) (coeqIncl f g) =
            ((lexExt G).obj X).map u p.1 := by
          apply coPshMor_ext; intro d w
          exact congrArg ((G.obj d).map u) (congrArg (fun m => m.app d w) (coeqDesc_comp f g p.1 p.2))
        have h3 : ((lexExt G).obj (coeqDiag f g)).map u (coeqDesc f g p.1 p.2) =
            coeqDesc f g (((lexExt G).obj X).map u p.1) ((pshEq ((lexExt G).map f) ((lexExt G).map g)).map u p).2 :=
          h1.trans (coeqDesc_congr f g h2 _ _)
        exact h3.symm
    }
    let iso : PshIso ((lexExt G).obj ((freeLexHasFinLim C).eqObj f g)) (pshEq ((lexExt G).map f) ((lexExt G).map g)) :=
      mkPshIso hom inv
        (fun s p => Subtype.ext (coeqDesc_comp f g p.1 p.2))
        (fun s η => (coeqDesc_uniq f g η (hom.app s η).2).symm)
    exact ⟨iso, fun _ _ => rfl⟩

def lexExt_comp_coYoneda {C S : SmallCat} (G : DiagFunc C S) :
    DiagNatIso (compDiagSmall (lexExt G) (coYoneda C)) G where
  app c := mkPshIso
    { app := fun s η => η.app c (homToRepDiag (C.id c)),
      nat := fun _ _ => rfl }
    { app := fun s x => {
        app := fun d z => (G.map (repDiagToHom z)).app s x
        nat := fun u z => by
          let z' : (realize (repDiag C c)).val _ := z
          change (G.map (repDiagToHom ((realize (repDiag C c)).map u z'))).app s x =
            (G.map u).app s ((G.map (repDiagToHom z')).app s x)
          rw [repDiagToHom_map, G.map_comp]; rfl
      },
      nat := fun u x => by
        apply coPshMor_ext; intro d z
        exact (G.map (repDiagToHom z)).nat u x }
    (fun s x => by
      change (G.map (C.id c)).app s x = x
      rw [G.map_id]; rfl)
    (fun s η => by
      apply coPshMor_ext; intro d z
      induction z using Quot.ind with
      | _ p =>
        rcases p with ⟨⟨i, hi⟩, h⟩
        dsimp [coYoneda, repDiag] at hi h
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0
        have h1 : Quot.mk (RealizeRel (repDiag C c) d) ⟨⟨0, Nat.zero_lt_one⟩, h⟩ =
            (realize (repDiag C c)).map h (homToRepDiag (C.id c)) := by
          change _ = Quot.mk (RealizeRel (repDiag C c) d) ⟨⟨0, Nat.zero_lt_one⟩, C.comp h (C.id c)⟩
          rw [C.comp_id]
        change (G.map h).app s (η.app c (homToRepDiag (C.id c))) =
          η.app d (Quot.mk (RealizeRel (repDiag C c) d) ⟨⟨0, Nat.zero_lt_one⟩, h⟩)
        rw [h1]
        exact (η.nat h (homToRepDiag (C.id c))).symm)
  nat {X Y} f := pshMor_ext (fun s η => by
    have h1 : Quot.mk (RealizeRel (repDiag C X) Y) ⟨⟨0, Nat.zero_lt_one⟩, C.comp (C.id Y) f⟩ =
        (realize (repDiag C X)).map f (homToRepDiag (C.id X)) := by
      change _ = Quot.mk (RealizeRel (repDiag C X) Y) ⟨⟨0, Nat.zero_lt_one⟩, C.comp f (C.id X)⟩
      rw [C.id_comp, C.comp_id]
    change η.app Y (Quot.mk (RealizeRel (repDiag C X) Y) ⟨⟨0, Nat.zero_lt_one⟩, C.comp (C.id Y) f⟩) =
      (G.map f).app s (η.app X (homToRepDiag (C.id X)))
    exact (congrArg (η.app Y) h1).trans (η.nat f (homToRepDiag (C.id X))))

/-! ### Part 2d: Uniqueness of finite-limit-preserving extension K ≅ lexExt G -/

def vertMor {C : SmallCat} (D : FinDiag C) (v : Fin D.n) :
    (freeLexCat C).Hom D (repDiag C (D.obj v)) where
  app X := Quot.lift
    (fun p => Quot.mk (RealizeRel D X) ⟨v, p.2⟩)
    (fun _ _ h => match h with | RealizeRel.edge e _ => Fin.elim0 e)
  nat u x := by
    induction x using Quot.ind with
    | _ p => rfl

lemma vertMor_edge {C : SmallCat} (D : FinDiag C) (e : Fin D.m) :
    (freeLexCat C).comp ((coYoneda C).map (D.edge e)) (vertMor D (D.src e)) =
      vertMor D (D.tgt e) := by
  apply coPshMor_ext
  intro X x
  induction x using Quot.ind with
  | _ p =>
    exact Quot.sound (RealizeRel.edge e p.2)

def canonNatToLexExt {C S : SmallCat} {G : DiagFunc C S}
    (K : DiagFunc (freeLexCat C) S)
    (e : DiagNatIso (compDiagSmall K (coYoneda C)) G)
    (D : FinDiag C) : PshMor (K.obj D) ((lexExt G).obj D) where
  app s x := {
    app := fun c => Quot.lift
      (fun p => (G.map p.2).app s ((e.app (D.obj p.1)).hom.app s ((K.map (vertMor D p.1)).app s x)))
      (by
        intro a b hrel
        cases hrel with
        | edge ed h =>
          dsimp only
          rw [G.map_comp]
          change (G.map h).app s ((pshComp (G.map (D.edge ed)) (e.app (D.obj (D.src ed))).hom).app s
            ((K.map (vertMor D (D.src ed))).app s x)) = _
          rw [← e.nat (D.edge ed)]
          change (G.map h).app s ((e.app (D.obj (D.tgt ed))).hom.app s
            ((pshComp (K.map ((coYoneda C).map (D.edge ed))) (K.map (vertMor D (D.src ed)))).app s x)) = _
          have hKc : pshComp (K.map ((coYoneda C).map (D.edge ed))) (K.map (vertMor D (D.src ed))) =
              K.map (vertMor D (D.tgt ed)) :=
            (K.map_comp ((coYoneda C).map (D.edge ed)) (vertMor D (D.src ed))).symm.trans (congrArg K.map (vertMor_edge D ed))
          exact congrArg (fun m => (G.map h).app s ((e.app (D.obj (D.tgt ed))).hom.app s (m.app s x))) hKc)
    nat := fun u z => by
      induction z using Quot.ind with
      | _ p =>
        dsimp [realize]
        rw [G.map_comp]; rfl
  }
  nat u x := by
    apply coPshMor_ext
    intro c z
    induction z using Quot.ind with
    | _ p =>
      dsimp [lexExt]
      have h1 := (K.map (vertMor D p.1)).nat u x
      have h2 := (e.app (D.obj p.1)).hom.nat u ((K.map (vertMor D p.1)).app _ x)
      have h3 := (G.map p.2).nat u ((e.app (D.obj p.1)).hom.app _ ((K.map (vertMor D p.1)).app _ x))
      exact (congrArg (fun z => (G.map p.2).app _ ((e.app (D.obj p.1)).hom.app _ z)) h1).trans
        ((congrArg ((G.map p.2).app _) h2).trans h3)

lemma canonNatToLexExt_nat {C S : SmallCat} {G : DiagFunc C S}
    (K : DiagFunc (freeLexCat C) S)
    (e : DiagNatIso (compDiagSmall K (coYoneda C)) G)
    {D₁ D₂ : FinDiag C} (φ : (freeLexCat C).Hom D₁ D₂) :
    pshComp (canonNatToLexExt K e D₂) (K.map φ) =
      pshComp ((lexExt G).map φ) (canonNatToLexExt K e D₁) := by
  apply pshMor_ext
  intro s x
  apply coPshMor_ext
  intro c z
  induction z using Quot.ind with
  | _ p =>
    dsimp [pshComp, canonNatToLexExt, lexExt]
    rw [coPshMor_realize_apply φ p.1 p.2]
    dsimp only
    rw [G.map_comp]
    change (G.map p.2).app s ((e.app (D₂.obj p.1)).hom.app s ((pshComp (K.map (vertMor D₂ p.1)) (K.map φ)).app s x)) =
      (G.map p.2).app s ((pshComp (G.map (chooseRep φ p.1).2) (e.app (D₁.obj (chooseRep φ p.1).1)).hom).app s
        ((K.map (vertMor D₁ (chooseRep φ p.1).1)).app s x))
    rw [← e.nat (chooseRep φ p.1).2]
    change (G.map p.2).app s ((e.app (D₂.obj p.1)).hom.app s ((pshComp (K.map (vertMor D₂ p.1)) (K.map φ)).app s x)) =
      (G.map p.2).app s ((e.app (D₂.obj p.1)).hom.app s
        ((pshComp (K.map ((coYoneda C).map (chooseRep φ p.1).2)) (K.map (vertMor D₁ (chooseRep φ p.1).1))).app s x))
    have hmor : (freeLexCat C).comp (vertMor D₂ p.1) φ =
        (freeLexCat C).comp ((coYoneda C).map (chooseRep φ p.1).2) (vertMor D₁ (chooseRep φ p.1).1) := by
      apply coPshMor_ext
      intro W w
      induction w using Quot.ind with
      | _ q =>
        change φ.app W (Quot.mk (RealizeRel D₂ W) ⟨p.1, q.2⟩) =
          Quot.mk (RealizeRel D₁ W) ⟨(chooseRep φ p.1).1, C.comp q.2 (chooseRep φ p.1).2⟩
        exact coPshMor_realize_apply φ p.1 q.2
    have hKc : pshComp (K.map (vertMor D₂ p.1)) (K.map φ) =
        pshComp (K.map ((coYoneda C).map (chooseRep φ p.1).2)) (K.map (vertMor D₁ (chooseRep φ p.1).1)) :=
      (K.map_comp (vertMor D₂ p.1) φ).symm.trans ((congrArg K.map hmor).trans (K.map_comp _ _))
    exact congrArg (fun m => (G.map p.2).app s ((e.app (D₂.obj p.1)).hom.app s (m.app s x))) hKc

def IsPshBij {S : SmallCat} {P Q : PshObj S} (f : PshMor P Q) : Prop :=
  (∀ s x₁ x₂, f.app s x₁ = f.app s x₂ → x₁ = x₂) ∧
  (∀ s y, ∃ x, f.app s x = y)

lemma isPshBij_of_iso {S : SmallCat} {P Q : PshObj S} (e : PshIso P Q) : IsPshBij e.hom :=
  ⟨fun s x₁ x₂ h => by
      have h' := congrArg (e.inv.app s) h
      rw [pshIso_inv_hom_app, pshIso_inv_hom_app] at h'
      exact h',
   fun s y => ⟨e.inv.app s y, pshIso_hom_inv_app e s y⟩⟩

lemma isPshBij_repDiag {C S : SmallCat} {G : DiagFunc C S}
    (K : DiagFunc (freeLexCat C) S)
    (e : DiagNatIso (compDiagSmall K (coYoneda C)) G) (c : C.Obj) :
    IsPshBij (canonNatToLexExt K e (repDiag C c)) := by
  have hcomp : pshComp ((lexExt_comp_coYoneda G).app c).hom (canonNatToLexExt K e (repDiag C c)) =
      (e.app c).hom := by
    apply pshMor_ext
    intro s x
    have hvid : vertMor (repDiag C c) ⟨0, Nat.zero_lt_one⟩ = (freeLexCat C).id (repDiag C c) := by
      apply coPshMor_ext; intro X z
      induction z using Quot.ind with
      | _ p =>
        rcases p with ⟨⟨i, hi⟩, h⟩
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0; rfl
    change (G.map (C.id c)).app s ((e.app c).hom.app s ((K.map (vertMor (repDiag C c) ⟨0, Nat.zero_lt_one⟩)).app s x)) =
      (e.app c).hom.app s x
    have hK : (K.map (vertMor (repDiag C c) ⟨0, Nat.zero_lt_one⟩)).app s x = x :=
      (congrArg (fun m => (K.map m).app s x) hvid).trans (congrArg (fun m => m.app s x) (K.map_id (repDiag C c)))
    rw [hK, G.map_id]; rfl
  have he := isPshBij_of_iso (e.app c)
  have hl := isPshBij_of_iso ((lexExt_comp_coYoneda G).app c)
  constructor
  · intro s x₁ x₂ h
    apply he.1 s x₁ x₂
    rw [← hcomp]
    dsimp [pshComp]
    rw [h]
  · intro s y
    rcases he.2 s (((lexExt_comp_coYoneda G).app c).hom.app s y) with ⟨x, hx⟩
    refine ⟨x, hl.1 s _ _ ?_⟩
    change (pshComp ((lexExt_comp_coYoneda G).app c).hom (canonNatToLexExt K e (repDiag C c))).app s x = _
    rw [hcomp, hx]

lemma isPshBij_emptyDiag {C S : SmallCat} {G : DiagFunc C S}
    (K : DiagFunc (freeLexCat C) S)
    (hK : DiagPreservesFinLim (freeLexHasFinLim C) K)
    (e : DiagNatIso (compDiagSmall K (coYoneda C)) G) :
    IsPshBij (canonNatToLexExt K e (emptyDiag C)) := by
  have hL := lexExt_preservesFinLim G
  constructor
  · intro s x₁ x₂ _
    have h1 := pshIso_inv_hom_app hK.termIso s x₁
    have h2 := pshIso_inv_hom_app hK.termIso s x₂
    have hp : hK.termIso.hom.app s x₁ = hK.termIso.hom.app s x₂ := by
      cases hK.termIso.hom.app s x₁; cases hK.termIso.hom.app s x₂; rfl
    exact h1.symm.trans ((congrArg (hK.termIso.inv.app s) hp).trans h2)
  · intro s y
    refine ⟨hK.termIso.inv.app s PUnit.unit, ?_⟩
    have h1 := pshIso_inv_hom_app hL.termIso s ((canonNatToLexExt K e (emptyDiag C)).app s (hK.termIso.inv.app s PUnit.unit))
    have h2 := pshIso_inv_hom_app hL.termIso s y
    have hp : hL.termIso.hom.app s ((canonNatToLexExt K e (emptyDiag C)).app s (hK.termIso.inv.app s PUnit.unit)) =
        hL.termIso.hom.app s y := by
      cases hL.termIso.hom.app s ((canonNatToLexExt K e (emptyDiag C)).app s (hK.termIso.inv.app s PUnit.unit))
      cases hL.termIso.hom.app s y
      rfl
    exact h1.symm.trans ((congrArg (hL.termIso.inv.app s) hp).trans h2)

lemma isPshBij_sumDiag {C S : SmallCat} {G : DiagFunc C S}
    (K : DiagFunc (freeLexCat C) S)
    (hK : DiagPreservesFinLim (freeLexHasFinLim C) K)
    (e : DiagNatIso (compDiagSmall K (coYoneda C)) G)
    {D₁ D₂ : (freeLexCat C).Obj}
    (h1 : IsPshBij (canonNatToLexExt K e D₁))
    (h2 : IsPshBij (canonNatToLexExt K e D₂)) :
    IsPshBij (canonNatToLexExt K e (sumDiag D₁ D₂)) := by
  rcases hK.prodIso D₁ D₂ with ⟨isoK, hisoK⟩
  rcases (lexExt_preservesFinLim G).prodIso D₁ D₂ with ⟨isoL, hisoL⟩
  have hcomm : ∀ s x,
      isoL.hom.app s ((canonNatToLexExt K e (sumDiag D₁ D₂)).app s x) =
        ((canonNatToLexExt K e D₁).app s (isoK.hom.app s x).1,
         (canonNatToLexExt K e D₂).app s (isoK.hom.app s x).2) := by
    intro s x
    have hf := congrArg (fun m => m.app s x) (canonNatToLexExt_nat K e (sumInl D₁ D₂))
    have hs := congrArg (fun m => m.app s x) (canonNatToLexExt_nat K e (sumInr D₁ D₂))
    have hK' := hisoK s x
    have hL' := hisoL s ((canonNatToLexExt K e (sumDiag D₁ D₂)).app s x)
    exact hL'.trans (Prod.ext (hf.symm.trans (congrArg ((canonNatToLexExt K e D₁).app s) (congrArg Prod.fst hK').symm))
                              (hs.symm.trans (congrArg ((canonNatToLexExt K e D₂).app s) (congrArg Prod.snd hK').symm)))
  constructor
  · intro s x₁ x₂ h
    have h' := (hcomm s x₁).symm.trans ((congrArg (isoL.hom.app s) h).trans (hcomm s x₂))
    have hp1 := h1.1 s _ _ (congrArg Prod.fst h')
    have hp2 := h2.1 s _ _ (congrArg Prod.snd h')
    have hpair : isoK.hom.app s x₁ = isoK.hom.app s x₂ := Prod.ext hp1 hp2
    have hinv := congrArg (isoK.inv.app s) hpair
    exact (pshIso_inv_hom_app isoK s x₁).symm.trans (hinv.trans (pshIso_inv_hom_app isoK s x₂))
  · intro s y
    rcases h1.2 s (isoL.hom.app s y).1 with ⟨x₁, hx₁⟩
    rcases h2.2 s (isoL.hom.app s y).2 with ⟨x₂, hx₂⟩
    refine ⟨isoK.inv.app s (x₁, x₂), ?_⟩
    have hhi := pshIso_hom_inv_app isoK s (x₁, x₂)
    have hpair : isoL.hom.app s ((canonNatToLexExt K e (sumDiag D₁ D₂)).app s (isoK.inv.app s (x₁, x₂))) =
        isoL.hom.app s y :=
      (hcomm s _).trans (Prod.ext
        ((congrArg (fun p => (canonNatToLexExt K e D₁).app s p.1) hhi).trans hx₁)
        ((congrArg (fun p => (canonNatToLexExt K e D₂).app s p.2) hhi).trans hx₂))
    have hinv := congrArg (isoL.inv.app s) hpair
    exact (pshIso_inv_hom_app isoL s _).symm.trans (hinv.trans (pshIso_inv_hom_app isoL s y))

lemma isPshBij_coeqDiag {C S : SmallCat} {G : DiagFunc C S}
    (K : DiagFunc (freeLexCat C) S)
    (hK : DiagPreservesFinLim (freeLexHasFinLim C) K)
    (e : DiagNatIso (compDiagSmall K (coYoneda C)) G)
    {X Y : (freeLexCat C).Obj} (f g : (freeLexCat C).Hom X Y)
    (hX : IsPshBij (canonNatToLexExt K e X))
    (hY : IsPshBij (canonNatToLexExt K e Y)) :
    IsPshBij (canonNatToLexExt K e (coeqDiag f g)) := by
  rcases hK.eqIso f g with ⟨isoK, hisoK⟩
  rcases (lexExt_preservesFinLim G).eqIso f g with ⟨isoL, hisoL⟩
  have hcomm : ∀ s x,
      (isoL.hom.app s ((canonNatToLexExt K e (coeqDiag f g)).app s x)).1 =
        (canonNatToLexExt K e X).app s (isoK.hom.app s x).1 := by
    intro s x
    have hnat := congrArg (fun m => m.app s x) (canonNatToLexExt_nat K e (coeqIncl f g))
    exact (hisoL s _).trans (hnat.symm.trans (congrArg ((canonNatToLexExt K e X).app s) (hisoK s x).symm))
  constructor
  · intro s x₁ x₂ h
    have h' := (hcomm s x₁).symm.trans ((congrArg (fun z => (isoL.hom.app s z).1) h).trans (hcomm s x₂))
    have hsub : isoK.hom.app s x₁ = isoK.hom.app s x₂ := Subtype.ext (hX.1 s _ _ h')
    have hinv := congrArg (isoK.inv.app s) hsub
    exact (pshIso_inv_hom_app isoK s x₁).symm.trans (hinv.trans (pshIso_inv_hom_app isoK s x₂))
  · intro s y
    rcases hX.2 s (isoL.hom.app s y).1 with ⟨x, hx⟩
    have hfg : (K.map f).app s x = (K.map g).app s x := by
      apply hY.1 s
      have hf := congrArg (fun m => m.app s x) (canonNatToLexExt_nat K e f)
      have hg := congrArg (fun m => m.app s x) (canonNatToLexExt_nat K e g)
      dsimp [pshComp] at hf hg
      rw [hf, hg, hx]
      exact (isoL.hom.app s y).2
    refine ⟨isoK.inv.app s ⟨x, hfg⟩, ?_⟩
    have hhi := pshIso_hom_inv_app isoK s ⟨x, hfg⟩
    have hsub : isoL.hom.app s ((canonNatToLexExt K e (coeqDiag f g)).app s (isoK.inv.app s ⟨x, hfg⟩)) =
        isoL.hom.app s y :=
      Subtype.ext ((hcomm s _).trans ((congrArg (fun z => (canonNatToLexExt K e X).app s z.1) hhi).trans hx))
    have hinv := congrArg (isoL.inv.app s) hsub
    exact (pshIso_inv_hom_app isoL s _).symm.trans (hinv.trans (pshIso_inv_hom_app isoL s y))

lemma isPshBij_of_freeLexIso {C S : SmallCat} {G : DiagFunc C S}
    (K : DiagFunc (freeLexCat C) S)
    (e : DiagNatIso (compDiagSmall K (coYoneda C)) G)
    {D₁ D₂ : (freeLexCat C).Obj}
    (u : (freeLexCat C).Hom D₁ D₂) (v : (freeLexCat C).Hom D₂ D₁)
    (huv : (freeLexCat C).comp u v = (freeLexCat C).id D₂)
    (hvu : (freeLexCat C).comp v u = (freeLexCat C).id D₁)
    (h2 : IsPshBij (canonNatToLexExt K e D₂)) :
    IsPshBij (canonNatToLexExt K e D₁) := by
  have hKuv : ∀ s y, (K.map u).app s ((K.map v).app s y) = y := fun s y => by
    change (pshComp (K.map u) (K.map v)).app s y = y
    rw [← K.map_comp, huv, K.map_id]; rfl
  have hKvu : ∀ s x, (K.map v).app s ((K.map u).app s x) = x := fun s x => by
    change (pshComp (K.map v) (K.map u)).app s x = x
    rw [← K.map_comp, hvu, K.map_id]; rfl
  have hLuv : ∀ s y, ((lexExt G).map u).app s (((lexExt G).map v).app s y) = y := fun s y => by
    change (pshComp ((lexExt G).map u) ((lexExt G).map v)).app s y = y
    rw [← (lexExt G).map_comp, huv, (lexExt G).map_id]; rfl
  have hLvu : ∀ s x, ((lexExt G).map v).app s (((lexExt G).map u).app s x) = x := fun s x => by
    change (pshComp ((lexExt G).map v) ((lexExt G).map u)).app s x = x
    rw [← (lexExt G).map_comp, hvu, (lexExt G).map_id]; rfl
  constructor
  · intro s x₁ x₂ h
    have h' := congrArg (((lexExt G).map u).app s) h
    have hn1 := congrArg (fun m => m.app s x₁) (canonNatToLexExt_nat K e u)
    have hn2 := congrArg (fun m => m.app s x₂) (canonNatToLexExt_nat K e u)
    dsimp [pshComp] at hn1 hn2
    rw [← hn1, ← hn2] at h'
    have hKu := h2.1 s _ _ h'
    have hKv := congrArg ((K.map v).app s) hKu
    rw [hKvu, hKvu] at hKv
    exact hKv
  · intro s y
    rcases h2.2 s (((lexExt G).map u).app s y) with ⟨z, hz⟩
    refine ⟨(K.map v).app s z, ?_⟩
    have hn := congrArg (fun m => m.app s z) (canonNatToLexExt_nat K e v)
    dsimp [pshComp] at hn
    rw [hn, hz, hLvu]

def finSumDiag (C : SmallCat) : (k : Nat) → (Fin k → FinDiag C) → FinDiag C
  | 0, _ => emptyDiag C
  | k + 1, F => sumDiag (finSumDiag C k (fun i => F i.castSucc)) (F (Fin.last k))

def finSumIn (C : SmallCat) : (k : Nat) → (F : Fin k → FinDiag C) → (i : Fin k) →
    CoPshMor (realize (F i)) (realize (finSumDiag C k F))
  | 0, _, i => Fin.elim0 i
  | k + 1, F, i =>
    if h : i.val < k then
      have hi : (⟨i.val, h⟩ : Fin k).castSucc = i := by apply Fin.ext; rfl
      hi ▸ coPshComp (sumInl _ _) (finSumIn C k (fun j => F j.castSucc) ⟨i.val, h⟩)
    else
      have hi : Fin.last k = i := by
        apply Fin.ext
        have h1 : i.val ≤ k := Nat.le_of_lt_succ i.isLt
        have h2 : k ≤ i.val := Nat.le_of_not_lt h
        exact Nat.le_antisymm h2 h1
      hi ▸ sumInr _ _

def finSumDesc (C : SmallCat) : (k : Nat) → (F : Fin k → FinDiag C) → {Q : CoPshObj C} →
    (∀ i, CoPshMor (realize (F i)) Q) → CoPshMor (realize (finSumDiag C k F)) Q
  | 0, _, Q, _ => emptyDiagDesc Q
  | k + 1, F, _, h => sumDesc (finSumDesc C k (fun j => F j.castSucc) (fun j => h j.castSucc)) (h (Fin.last k))

lemma finSumDesc_comp (C : SmallCat) : ∀ (k : Nat) (F : Fin k → FinDiag C) {Q : CoPshObj C}
    (h : ∀ i, CoPshMor (realize (F i)) Q) (i : Fin k),
    coPshComp (finSumDesc C k F h) (finSumIn C k F i) = h i
  | 0, _, _, _, i => Fin.elim0 i
  | k + 1, F, Q, h, i => by
    dsimp [finSumDesc, finSumIn]
    by_cases hi : i.val < k
    · rw [dif_pos hi]
      let j : Fin k := ⟨i.val, hi⟩
      have heq : j.castSucc = i := Fin.ext rfl
      change coPshComp (sumDesc _ _) (heq ▸ coPshComp (sumInl _ _) (finSumIn C k (fun j => F j.castSucc) j)) = h i
      clear_value j
      subst heq
      change coPshComp (sumDesc _ _) (coPshComp (sumInl _ _) _) = _
      have hassoc : coPshComp (sumDesc (finSumDesc C k (fun j => F j.castSucc) (fun j => h j.castSucc)) (h (Fin.last k)))
          (coPshComp (sumInl _ _) (finSumIn C k (fun j => F j.castSucc) j)) =
          coPshComp (coPshComp (sumDesc (finSumDesc C k (fun j => F j.castSucc) (fun j => h j.castSucc)) (h (Fin.last k))) (sumInl _ _))
            (finSumIn C k (fun j => F j.castSucc) j) := rfl
      rw [hassoc, sumDesc_inl, finSumDesc_comp C k]
    · rw [dif_neg hi]
      have heq : Fin.last k = i := by
        apply Fin.ext
        exact Nat.le_antisymm (Nat.le_of_not_lt hi) (Nat.le_of_lt_succ i.isLt)
      subst heq
      exact sumDesc_inr _ _

lemma finSumDesc_uniq (C : SmallCat) : ∀ (k : Nat) (F : Fin k → FinDiag C) {Q : CoPshObj C}
    (m : CoPshMor (realize (finSumDiag C k F)) Q),
    m = finSumDesc C k F (fun i => coPshComp m (finSumIn C k F i))
  | 0, _, Q, m => emptyDiagDesc_uniq Q m
  | k + 1, F, Q, m => by
    dsimp [finSumDiag] at m ⊢
    dsimp [finSumDesc]
    have h1 := sumDesc_uniq m
    have hL : coPshComp m (sumInl _ _) =
        finSumDesc C k (fun j => F j.castSucc) (fun j => coPshComp m (finSumIn C (k + 1) F j.castSucc)) := by
      have ih := finSumDesc_uniq C k (fun j => F j.castSucc) (coPshComp m (sumInl _ _))
      have harg : (fun j : Fin k => coPshComp (coPshComp m (sumInl _ _)) (finSumIn C k (fun j => F j.castSucc) j)) =
          (fun j : Fin k => coPshComp m (finSumIn C (k + 1) F j.castSucc)) := by
        funext j
        apply coPshMor_ext; intro X z
        dsimp [coPshComp, finSumIn]
        rw [dif_pos j.isLt]
      rw [← harg]
      exact ih
    have hR : coPshComp m (sumInr _ _) = coPshComp m (finSumIn C (k + 1) F (Fin.last k)) := by
      have hlast : finSumIn C (k + 1) F (Fin.last k) = sumInr _ _ := by
        dsimp [finSumIn]
        exact dif_neg (Nat.lt_irrefl k)
      rw [hlast]
    rw [← hL, ← hR]
    exact h1

lemma isPshBij_finSumDiag {C S : SmallCat} {G : DiagFunc C S}
    (K : DiagFunc (freeLexCat C) S)
    (hK : DiagPreservesFinLim (freeLexHasFinLim C) K)
    (e : DiagNatIso (compDiagSmall K (coYoneda C)) G) :
    ∀ (k : Nat) (F : Fin k → FinDiag C),
      (∀ i, IsPshBij (canonNatToLexExt K e (F i))) →
      IsPshBij (canonNatToLexExt K e (finSumDiag C k F))
  | 0, _, _ => isPshBij_emptyDiag K hK e
  | k + 1, F, hF =>
    isPshBij_sumDiag K hK e
      (isPshBij_finSumDiag K hK e k (fun j => F j.castSucc) (fun j => hF j.castSucc))
      (hF (Fin.last k))

lemma lexExt_uniq {C S : SmallCat} {G : DiagFunc C S}
    (K : DiagFunc (freeLexCat C) S)
    (hK : DiagPreservesFinLim (freeLexHasFinLim C) K)
    (e : DiagNatIso (compDiagSmall K (coYoneda C)) G) :
    Nonempty (DiagNatIso K (lexExt G)) := by
  have hbij : ∀ D : FinDiag C, IsPshBij (canonNatToLexExt K e D) := by
    intro D
    let VF : Fin D.n → FinDiag C := fun v => repDiag C (D.obj v)
    let EF : Fin D.m → FinDiag C := fun ed => repDiag C (D.obj (D.tgt ed))
    let V := finSumDiag C D.n VF
    let E := finSumDiag C D.m EF
    let f : CoPshMor (realize E) (realize V) :=
      finSumDesc C D.m EF (fun ed => coPshComp (finSumIn C D.n VF (D.src ed)) ((coYoneda C).map (D.edge ed)))
    let g : CoPshMor (realize E) (realize V) :=
      finSumDesc C D.m EF (fun ed => finSumIn C D.n VF (D.tgt ed))
    have hV : IsPshBij (canonNatToLexExt K e V) :=
      isPshBij_finSumDiag K hK e D.n VF (fun v => isPshBij_repDiag K e (D.obj v))
    have hE : IsPshBij (canonNatToLexExt K e E) :=
      isPshBij_finSumDiag K hK e D.m EF (fun ed => isPshBij_repDiag K e (D.obj (D.tgt ed)))
    have hCoeq : IsPshBij (canonNatToLexExt K e (coeqDiag f g)) :=
      isPshBij_coeqDiag K hK e f g hV hE
    -- Construct isomorphism between D and coeqDiag f g in freeLexCat C
    let vertMor' : ∀ i : Fin D.n, CoPshMor (realize (VF i)) (realize D) := fun i => vertMor D i
    let vToD : CoPshMor (realize V) (realize D) := finSumDesc C D.n VF vertMor'
    have hvToD_fg : coPshComp vToD f = coPshComp vToD g := by
      rw [finSumDesc_uniq C D.m EF (coPshComp vToD f), finSumDesc_uniq C D.m EF (coPshComp vToD g)]
      congr 1
      funext ed
      change coPshComp vToD (coPshComp f (finSumIn C D.m EF ed)) =
        coPshComp vToD (coPshComp g (finSumIn C D.m EF ed))
      dsimp [f, g]
      rw [finSumDesc_comp, finSumDesc_comp]
      change coPshComp (coPshComp vToD (finSumIn C D.n VF (D.src ed))) ((coYoneda C).map (D.edge ed)) =
        coPshComp vToD (finSumIn C D.n VF (D.tgt ed))
      dsimp [vToD]
      rw [finSumDesc_comp, finSumDesc_comp]
      exact vertMor_edge D ed
    let u : CoPshMor (realize (coeqDiag f g)) (realize D) := coeqDesc f g vToD hvToD_fg
    let v : CoPshMor (realize D) (realize (coeqDiag f g)) := {
      app := fun X => Quot.lift
        (fun p => (coeqIncl f g).app X ((finSumIn C D.n VF p.1).app X (homToRepDiag p.2)))
        (by
          intro a b hrel
          cases hrel with
          | edge ed h =>
            dsimp only
            have hf1 : (coeqIncl f g).app X ((finSumIn C D.n VF (D.src ed)).app X (homToRepDiag (C.comp h (D.edge ed)))) =
                (coPshComp (coeqIncl f g) f).app X ((finSumIn C D.m EF ed).app X (homToRepDiag h)) := by
              change _ = (coeqIncl f g).app X ((coPshComp f (finSumIn C D.m EF ed)).app X (homToRepDiag h))
              dsimp [f]
              rw [finSumDesc_comp]
              rfl
            have hg1 : (coeqIncl f g).app X ((finSumIn C D.n VF (D.tgt ed)).app X (homToRepDiag h)) =
                (coPshComp (coeqIncl f g) g).app X ((finSumIn C D.m EF ed).app X (homToRepDiag h)) := by
              change _ = (coeqIncl f g).app X ((coPshComp g (finSumIn C D.m EF ed)).app X (homToRepDiag h))
              dsimp [g]
              rw [finSumDesc_comp]
            rw [hf1, hg1, coeqIncl_cond])
      nat := fun w x => by
        induction x using Quot.ind with
        | _ p =>
          change (coeqIncl f g).app _ ((finSumIn C D.n VF p.1).app _ (homToRepDiag (C.comp w p.2))) =
            (realize (coeqDiag f g)).map w ((coeqIncl f g).app _ ((finSumIn C D.n VF p.1).app _ (homToRepDiag p.2)))
          rw [← (coeqIncl f g).nat, ← (finSumIn C D.n VF p.1).nat]
          rfl
    }
    have huv : (freeLexCat C).comp u v = (freeLexCat C).id (coeqDiag f g) := by
      change coPshComp v u = coPshId (realize (coeqDiag f g))
      have hcomp_incl : coPshComp (coPshComp v u) (coeqIncl f g) = coeqIncl f g := by
        change coPshComp v (coPshComp u (coeqIncl f g)) = coeqIncl f g
        dsimp [u]
        rw [coeqDesc_comp]
        rw [finSumDesc_uniq C D.n VF (coPshComp v vToD), finSumDesc_uniq C D.n VF (coeqIncl f g)]
        congr 1
        funext i
        change coPshComp v (coPshComp vToD (finSumIn C D.n VF i)) = coPshComp (coeqIncl f g) (finSumIn C D.n VF i)
        dsimp [vToD]
        rw [finSumDesc_comp]
        apply coPshMor_ext; intro X z
        induction z using Quot.ind with
        | _ p =>
          rcases p with ⟨⟨j, hj⟩, h⟩
          have hj0 : j = 0 := Nat.lt_one_iff.mp hj
          subst hj0
          rfl
      have huniq1 := coeqDesc_uniq f g (coPshComp v u) (by rw [hcomp_incl]; exact coeqIncl_cond f g)
      have huniq2 := coeqDesc_uniq f g (coPshId (realize (coeqDiag f g))) (by exact coeqIncl_cond f g)
      rw [huniq1, huniq2]
      congr 1
    have hvu : (freeLexCat C).comp v u = (freeLexCat C).id D := by
      change coPshComp u v = coPshId (realize D)
      apply coPshMor_ext; intro X x
      induction x using Quot.ind with
      | _ p =>
        change (coPshComp (coPshComp u (coeqIncl f g)) (finSumIn C D.n VF p.1)).app X (homToRepDiag p.2) = _
        dsimp [u]
        rw [coeqDesc_comp]
        dsimp [vToD]
        rw [finSumDesc_comp]
        rfl
    exact isPshBij_of_freeLexIso K e u v huv hvu hCoeq
  exact ⟨{
    app := fun D => pshIsoOfBijective (canonNatToLexExt K e D) (hbij D).1 (hbij D).2
    nat := fun φ => canonNatToLexExt_nat K e φ
  }⟩

/-! ### Part 3: Diaconescu's theorem -/

lemma yoneda_ff (D : SmallCat) (X Y : D.Obj) :
    ∃ inv : PshMor ((yoneda D).obj X) ((yoneda D).obj Y) → D.Hom X Y,
      (∀ f, inv ((yoneda D).map f) = f) ∧
      (∀ g, (yoneda D).map (inv g) = g) := by
  refine ⟨fun g => g.app X (D.id X), ?_, ?_⟩
  · intro f
    exact D.comp_id f
  · intro g
    apply pshMor_ext
    intro Z h
    have hnat := g.nat h (D.id X)
    have hid : ((yoneda D).obj X).map h (D.id X) = h := D.id_comp h
    rw [hid] at hnat
    exact hnat.symm

def yoneda_preservesFinLim (D : SmallCat) (hD : HasFinLim D) :
    DiagPreservesFinLim hD (yoneda D) where
  termIso := mkPshIso
    { app := fun _ _ => PUnit.unit, nat := fun _ _ => rfl }
    { app := fun Z _ => hD.isTerm.to Z,
      nat := fun _ _ => (hD.isTerm.uniq _ _).symm }
    (fun _ y => by cases y; rfl)
    (fun Z x => (hD.isTerm.uniq Z x).symm)
  prodIso X Y := by
    refine ⟨mkPshIso
      { app := fun _ h => (D.comp (hD.isProd X Y).fst h, D.comp (hD.isProd X Y).snd h),
        nat := fun u h => Prod.ext (D.assoc _ _ _).symm (D.assoc _ _ _).symm }
      { app := fun _ p => (hD.isProd X Y).lift p.1 p.2,
        nat := fun u p => by
          dsimp [pshProd, yoneda, yonedaObj] at p ⊢
          rw [(hD.isProd X Y).uniq (D.comp ((hD.isProd X Y).lift p.1 p.2) u)]
          rw [← D.assoc, (hD.isProd X Y).fst_lift, ← D.assoc, (hD.isProd X Y).snd_lift] }
      (fun _ p => Prod.ext ((hD.isProd X Y).fst_lift p.1 p.2) ((hD.isProd X Y).snd_lift p.1 p.2))
      (fun _ h => ((hD.isProd X Y).uniq h).symm), fun _ _ => rfl⟩
  eqIso {X Y} f g := by
    refine ⟨mkPshIso
      { app := fun _ h => ⟨D.comp (hD.isEq f g).ι h, by
          dsimp [yoneda, yonedaObj] at h ⊢
          rw [← D.assoc, ← D.assoc, (hD.isEq f g).cond]⟩,
        nat := fun u h => Subtype.ext (D.assoc _ _ _).symm }
      { app := fun _ p => (hD.isEq f g).lift p.1 p.2,
        nat := fun u p => by
          dsimp [pshEq, yoneda, yonedaObj] at p ⊢
          rw [(hD.isEq f g).uniq (D.comp ((hD.isEq f g).lift p.1 p.2) u) (by
            simp only [← D.assoc, (hD.isEq f g).cond])]
          congr 1
          rw [← D.assoc, (hD.isEq f g).ι_lift] }
      (fun _ p => Subtype.ext ((hD.isEq f g).ι_lift p.1 p.2))
      (fun _ h => ((hD.isEq f g).uniq h _).symm), fun _ _ => rfl⟩

-- Right adjoint to diaconescuInv F

def diaconescuDir {D S : SmallCat} (F : DiagFunc D S) : PshFunc S D where
  obj X := {
    val := fun d => PshMor (F.obj d) X
    map := fun f α => pshComp α (F.map f)
    map_id := fun α => by rw [F.map_id]; rfl
    map_comp := fun g f α => by rw [F.map_comp]; rfl
  }
  map {X Y} v := {
    app := fun _ α => pshComp v α
    nat := fun _ _ => rfl
  }
  map_id _ := rfl
  map_comp _ _ := rfl

def diaconescuAdjTo {D S : SmallCat} (F : DiagFunc D S) {P : PshObj D} {X : PshObj S}
    (φ : PshMor ((diaconescuInv F).obj P) X) : PshMor P ((diaconescuDir F).obj X) where
  app d x := {
    app := fun s y => φ.app s (Quot.mk (TensorRel P F s) ⟨d, x, y⟩)
    nat := fun u y => φ.nat u (Quot.mk (TensorRel P F _) ⟨d, x, y⟩)
  }
  nat f x := pshMor_ext (fun s y => by
    dsimp [diaconescuDir, pshComp]
    exact congrArg (φ.app s) (Quot.sound (TensorRel.step f x y)))

def diaconescuAdjFrom {D S : SmallCat} (F : DiagFunc D S) {P : PshObj D} {X : PshObj S}
    (ψ : PshMor P ((diaconescuDir F).obj X)) : PshMor ((diaconescuInv F).obj P) X where
  app s := Quot.lift
    (fun p => (ψ.app p.1 p.2.1).app s p.2.2)
    (by
      intro a b h
      cases h with
      | step f x y =>
        exact congrArg (fun m => m.app s y) (ψ.nat f x))
  nat u z := by
    induction z using Quot.ind with
    | _ p =>
      exact (ψ.app p.1 p.2.1).nat u p.2.2

lemma diaconescuAdj_left_inv {D S : SmallCat} (F : DiagFunc D S) {P : PshObj D} {X : PshObj S}
    (φ : PshMor ((diaconescuInv F).obj P) X) :
    diaconescuAdjFrom F (diaconescuAdjTo F φ) = φ := by
  apply pshMor_ext; intro s z
  induction z using Quot.ind with
  | _ p => rfl

lemma diaconescuAdj_right_inv {D S : SmallCat} (F : DiagFunc D S) {P : PshObj D} {X : PshObj S}
    (ψ : PshMor P ((diaconescuDir F).obj X)) :
    diaconescuAdjTo F (diaconescuAdjFrom F ψ) = ψ := rfl

-- diaconescuInv F ∘ yoneda D ≅ F

def diaconescuInv_comp_yoneda {D S : SmallCat} (F : DiagFunc D S) :
    DiagNatIso (compPshDiag (diaconescuInv F) (yoneda D)) F where
  app d := mkPshIso
    { app := fun s => Quot.lift
        (fun p => (F.map p.2.1).app s p.2.2)
        (by
          intro a b h
          cases h with
          | step f x y =>
            dsimp [yoneda, yonedaObj] at x ⊢
            rw [F.map_comp]; rfl),
      nat := fun u z => by
        induction z using Quot.ind with
        | _ p => exact (F.map p.2.1).nat u p.2.2 }
    { app := fun s y => Quot.mk (TensorRel (yonedaObj D d) F s) ⟨d, D.id d, y⟩,
      nat := fun _ _ => rfl }
    (fun s y => by dsimp; rw [F.map_id]; rfl)
    (fun s z => by
      induction z using Quot.ind with
      | _ p =>
        rcases p with ⟨d', f, y⟩
        dsimp [yoneda, yonedaObj] at f
        have h : Quot.mk (TensorRel (yonedaObj D d) F s) ⟨d', (yonedaObj D d).map f (D.id d), y⟩ =
            Quot.mk (TensorRel (yonedaObj D d) F s) ⟨d, D.id d, (F.map f).app s y⟩ :=
          Quot.sound (TensorRel.step (P := yonedaObj D d) (F := F) (s := s) f (D.id d) y)
        have hid : (yonedaObj D d).map f (D.id d) = f := D.id_comp f
        rw [hid] at h
        exact h.symm)
  nat {d₁ d₂} f := pshMor_ext (fun s z => by
    induction z using Quot.ind with
    | _ p =>
      rcases p with ⟨d', h, y⟩
      dsimp [yoneda, yonedaObj] at h
      change (F.map (D.comp f h)).app s y = (F.map f).app s ((F.map h).app s y)
      rw [F.map_comp]; rfl)

-- Filtered colimit characterization for diaconescuInv F when F preserves finite limits

def TensorEqv {D S : SmallCat} (P : PshObj D) (F : DiagFunc D S) (s : S.Obj)
    (a b : Σ d : D.Obj, P.val d × (F.obj d).val s) : Prop :=
  ∃ (e : D.Obj) (z : (F.obj e).val s) (u₁ : D.Hom e a.1) (u₂ : D.Hom e b.1),
    (F.map u₁).app s z = a.2.2 ∧
    (F.map u₂).app s z = b.2.2 ∧
    P.map u₁ a.2.1 = P.map u₂ b.2.1

lemma tensorEqv_refl {D S : SmallCat} (P : PshObj D) (F : DiagFunc D S) (s : S.Obj)
    (a : Σ d : D.Obj, P.val d × (F.obj d).val s) : TensorEqv P F s a a :=
  ⟨a.1, a.2.2, D.id a.1, D.id a.1, by rw [F.map_id]; rfl, by rw [F.map_id]; rfl, rfl⟩

lemma tensorEqv_symm {D S : SmallCat} {P : PshObj D} {F : DiagFunc D S} {s : S.Obj}
    {a b : Σ d : D.Obj, P.val d × (F.obj d).val s} (h : TensorEqv P F s a b) :
    TensorEqv P F s b a := by
  rcases h with ⟨e, z, u₁, u₂, h1, h2, h3⟩
  exact ⟨e, z, u₂, u₁, h2, h1, h3.symm⟩

lemma tensorEqv_trans {D S : SmallCat} (hD : HasFinLim D) {P : PshObj D} {F : DiagFunc D S}
    (hF : DiagPreservesFinLim hD F) (s : S.Obj)
    {a b c : Σ d : D.Obj, P.val d × (F.obj d).val s}
    (hab : TensorEqv P F s a b) (hbc : TensorEqv P F s b c) :
    TensorEqv P F s a c := by
  rcases hab with ⟨e₁, z₁, u₁, u₂, hu₁, hu₂, hPu⟩
  rcases hbc with ⟨e₂, z₂, v₁, v₂, hv₁, hv₂, hPv⟩
  rcases hF.prodIso e₁ e₂ with ⟨isoP, hisoP⟩
  let p := hD.prod e₁ e₂
  let zp := isoP.inv.app s (z₁, z₂)
  have hfst : (F.map (hD.isProd e₁ e₂).fst).app s zp = z₁ := by
    have h := congrArg Prod.fst ((hisoP s zp).symm.trans (pshIso_hom_inv_app isoP s (z₁, z₂)))
    exact h
  have hsnd : (F.map (hD.isProd e₁ e₂).snd).app s zp = z₂ := by
    have h := congrArg Prod.snd ((hisoP s zp).symm.trans (pshIso_hom_inv_app isoP s (z₁, z₂)))
    exact h
  let f₁ : D.Hom p b.1 := D.comp u₂ (hD.isProd e₁ e₂).fst
  let f₂ : D.Hom p b.1 := D.comp v₁ (hD.isProd e₁ e₂).snd
  have hf12 : (F.map f₁).app s zp = (F.map f₂).app s zp := by
    dsimp [f₁, f₂]
    rw [F.map_comp, F.map_comp]
    change (F.map u₂).app s ((F.map (hD.isProd e₁ e₂).fst).app s zp) =
      (F.map v₁).app s ((F.map (hD.isProd e₁ e₂).snd).app s zp)
    rw [hfst, hsnd, hu₂, hv₁]
  rcases hF.eqIso f₁ f₂ with ⟨isoE, hisoE⟩
  let e := hD.eqObj f₁ f₂
  let ze := isoE.inv.app s ⟨zp, hf12⟩
  have hiota : (F.map (hD.isEq f₁ f₂).ι).app s ze = zp := by
    have h := (hisoE s ze).symm.trans (congrArg Subtype.val (pshIso_hom_inv_app isoE s ⟨zp, hf12⟩))
    exact h
  let w₁ : D.Hom e a.1 := D.comp (D.comp u₁ (hD.isProd e₁ e₂).fst) (hD.isEq f₁ f₂).ι
  let w₂ : D.Hom e c.1 := D.comp (D.comp v₂ (hD.isProd e₁ e₂).snd) (hD.isEq f₁ f₂).ι
  refine ⟨e, ze, w₁, w₂, ?_, ?_, ?_⟩
  · dsimp [w₁]; rw [F.map_comp, F.map_comp]
    change (F.map u₁).app s ((F.map (hD.isProd e₁ e₂).fst).app s ((F.map (hD.isEq f₁ f₂).ι).app s ze)) = _
    rw [hiota, hfst, hu₁]
  · dsimp [w₂]; rw [F.map_comp, F.map_comp]
    change (F.map v₂).app s ((F.map (hD.isProd e₁ e₂).snd).app s ((F.map (hD.isEq f₁ f₂).ι).app s ze)) = _
    rw [hiota, hsnd, hv₂]
  · dsimp [w₁, w₂]
    have hcond' : P.map (D.comp f₁ (hD.isEq f₁ f₂).ι) b.2.1 = P.map (D.comp f₂ (hD.isEq f₁ f₂).ι) b.2.1 :=
      congrArg (fun m => P.map m b.2.1) (hD.isEq f₁ f₂).cond
    dsimp [f₁, f₂] at hcond'
    simp only [P.map_comp] at hcond' ⊢
    rw [hPu, hcond', hPv]

lemma tensorEqv_of_quot_eq {D S : SmallCat} (hD : HasFinLim D) {P : PshObj D} {F : DiagFunc D S}
    (hF : DiagPreservesFinLim hD F) (s : S.Obj)
    {a b : Σ d : D.Obj, P.val d × (F.obj d).val s}
    (h : Quot.mk (TensorRel P F s) a = Quot.mk (TensorRel P F s) b) :
    TensorEqv P F s a b := by
  let S_setoid : Setoid (Σ d : D.Obj, P.val d × (F.obj d).val s) := {
    r := TensorEqv P F s
    iseqv := ⟨tensorEqv_refl P F s, tensorEqv_symm, tensorEqv_trans hD hF s⟩
  }
  let qmap : Quot (TensorRel P F s) → @Quotient _ S_setoid :=
    Quot.lift (fun x => Quotient.mk S_setoid x) (by
      intro x y hrel
      apply Quotient.sound
      cases hrel with
      | step f x' y' =>
        exact ⟨_, y', D.id _, f, by rw [F.map_id]; rfl, rfl, by rw [P.map_id]⟩)
  exact Quotient.exact (congrArg qmap h)

lemma quot_eq_of_tensorEqv {D S : SmallCat} {P : PshObj D} {F : DiagFunc D S} {s : S.Obj}
    {a b : Σ d : D.Obj, P.val d × (F.obj d).val s} (h : TensorEqv P F s a b) :
    Quot.mk (TensorRel P F s) a = Quot.mk (TensorRel P F s) b := by
  rcases h with ⟨e, z, u₁, u₂, hu₁, hu₂, hP⟩
  have h1 : Quot.mk (TensorRel P F s) ⟨e, P.map u₁ a.2.1, z⟩ = Quot.mk (TensorRel P F s) a := by
    have hstep := Quot.sound (TensorRel.step (P := P) (F := F) (s := s) u₁ a.2.1 z)
    rw [hu₁] at hstep; exact hstep
  have h2 : Quot.mk (TensorRel P F s) ⟨e, P.map u₂ b.2.1, z⟩ = Quot.mk (TensorRel P F s) b := by
    have hstep := Quot.sound (TensorRel.step (P := P) (F := F) (s := s) u₂ b.2.1 z)
    rw [hu₂] at hstep; exact hstep
  rw [← h1, ← h2, hP]

def diaconescuInv_preservesFinLim {D S : SmallCat} (hD : HasFinLim D) (F : DiagFunc D S)
    (hF : DiagPreservesFinLim hD F) : PshPreservesFinLim (diaconescuInv F) where
  termIso := by
    let hom : PshMor ((diaconescuInv F).obj (pshTerm D)) (pshTerm S) :=
      { app := fun _ _ => PUnit.unit, nat := fun _ _ => rfl }
    refine pshIsoOfBijective hom ?_ ?_
    · intro s z₁ z₂ _
      induction z₁ using Quot.ind with
      | _ p₁ =>
        induction z₂ using Quot.ind with
        | _ p₂ =>
          apply quot_eq_of_tensorEqv
          rcases hF.prodIso p₁.1 p₂.1 with ⟨isoP, hisoP⟩
          let zp := isoP.inv.app s (p₁.2.2, p₂.2.2)
          refine ⟨hD.prod p₁.1 p₂.1, zp, (hD.isProd p₁.1 p₂.1).fst, (hD.isProd p₁.1 p₂.1).snd, ?_, ?_, rfl⟩
          · exact congrArg Prod.fst ((hisoP s zp).symm.trans (pshIso_hom_inv_app isoP s (p₁.2.2, p₂.2.2)))
          · exact congrArg Prod.snd ((hisoP s zp).symm.trans (pshIso_hom_inv_app isoP s (p₁.2.2, p₂.2.2)))
    · intro s y
      cases y
      exact ⟨Quot.mk (TensorRel (pshTerm D) F s) ⟨hD.term, PUnit.unit, hF.termIso.inv.app s PUnit.unit⟩, rfl⟩
  prodIso P Q := by
    let hom : PshMor ((diaconescuInv F).obj (pshProd P Q))
        (pshProd ((diaconescuInv F).obj P) ((diaconescuInv F).obj Q)) := {
      app := fun s z => (((diaconescuInv F).map (pshFst P Q)).app s z,
                         ((diaconescuInv F).map (pshSnd P Q)).app s z)
      nat := fun u z => Prod.ext (((diaconescuInv F).map (pshFst P Q)).nat u z)
                                 (((diaconescuInv F).map (pshSnd P Q)).nat u z)
    }
    refine ⟨pshIsoOfBijective hom ?_ ?_, fun _ _ => rfl⟩
    · intro s z₁ z₂ h
      induction z₁ using Quot.ind with
      | _ p₁ =>
        induction z₂ using Quot.ind with
        | _ p₂ =>
          have h1 := tensorEqv_of_quot_eq hD hF s (congrArg Prod.fst h)
          have h2 := tensorEqv_of_quot_eq hD hF s (congrArg Prod.snd h)
          rcases h1 with ⟨e₁, ze₁, u₁, u₂, hu₁, hu₂, hP⟩
          rcases h2 with ⟨e₂, ze₂, v₁, v₂, hv₁, hv₂, hQ⟩
          rcases hF.prodIso e₁ e₂ with ⟨isoP, hisoP⟩
          let prodE := hD.prod e₁ e₂
          let zp := isoP.inv.app s (ze₁, ze₂)
          have hfst : (F.map (hD.isProd e₁ e₂).fst).app s zp = ze₁ :=
            congrArg Prod.fst ((hisoP s zp).symm.trans (pshIso_hom_inv_app isoP s (ze₁, ze₂)))
          have hsnd : (F.map (hD.isProd e₁ e₂).snd).app s zp = ze₂ :=
            congrArg Prod.snd ((hisoP s zp).symm.trans (pshIso_hom_inv_app isoP s (ze₁, ze₂)))
          -- Equalize u₁ ∘ fst and v₁ ∘ snd
          let a₁ := D.comp u₁ (hD.isProd e₁ e₂).fst
          let b₁ := D.comp v₁ (hD.isProd e₁ e₂).snd
          have hab₁ : (F.map a₁).app s zp = (F.map b₁).app s zp := by
            dsimp [a₁, b₁]; rw [F.map_comp, F.map_comp]
            change (F.map u₁).app s ((F.map _).app s zp) = (F.map v₁).app s ((F.map _).app s zp)
            rw [hfst, hsnd, hu₁, hv₁]
          rcases hF.eqIso a₁ b₁ with ⟨isoE₁, hisoE₁⟩
          let eq₁ := hD.eqObj a₁ b₁
          let zq₁ := isoE₁.inv.app s ⟨zp, hab₁⟩
          have hi₁ : (F.map (hD.isEq a₁ b₁).ι).app s zq₁ = zp :=
            (hisoE₁ s zq₁).symm.trans (congrArg Subtype.val (pshIso_hom_inv_app isoE₁ s ⟨zp, hab₁⟩))
          -- Equalize u₂ ∘ fst ∘ ι₁ and v₂ ∘ snd ∘ ι₁
          let a₂ := D.comp (D.comp u₂ (hD.isProd e₁ e₂).fst) (hD.isEq a₁ b₁).ι
          let b₂ := D.comp (D.comp v₂ (hD.isProd e₁ e₂).snd) (hD.isEq a₁ b₁).ι
          have hab₂ : (F.map a₂).app s zq₁ = (F.map b₂).app s zq₁ := by
            dsimp [a₂, b₂]; rw [F.map_comp, F.map_comp, F.map_comp, F.map_comp]
            change (F.map u₂).app s ((F.map _).app s ((F.map _).app s zq₁)) =
              (F.map v₂).app s ((F.map _).app s ((F.map _).app s zq₁))
            rw [hi₁, hfst, hsnd, hu₂, hv₂]
          rcases hF.eqIso a₂ b₂ with ⟨isoE₂, hisoE₂⟩
          let eq₂ := hD.eqObj a₂ b₂
          let zq₂ := isoE₂.inv.app s ⟨zq₁, hab₂⟩
          have hi₂ : (F.map (hD.isEq a₂ b₂).ι).app s zq₂ = zq₁ :=
            (hisoE₂ s zq₂).symm.trans (congrArg Subtype.val (pshIso_hom_inv_app isoE₂ s ⟨zq₁, hab₂⟩))
          apply quot_eq_of_tensorEqv
          let w₁ := D.comp (D.comp a₁ (hD.isEq a₁ b₁).ι) (hD.isEq a₂ b₂).ι
          let w₂ := D.comp a₂ (hD.isEq a₂ b₂).ι
          refine ⟨eq₂, zq₂, w₁, w₂, ?_, ?_, ?_⟩
          · dsimp [w₁, a₁]; rw [F.map_comp, F.map_comp, F.map_comp]
            change (F.map u₁).app s ((F.map _).app s ((F.map _).app s ((F.map _).app s zq₂))) = _
            rw [hi₂, hi₁, hfst, hu₁]
          · dsimp [w₂, a₂]; rw [F.map_comp, F.map_comp, F.map_comp]
            change (F.map u₂).app s ((F.map _).app s ((F.map _).app s ((F.map _).app s zq₂))) = _
            rw [hi₂, hi₁, hfst, hu₂]
          · apply Prod.ext
            · have hP' : P.map u₁ p₁.2.1.1 = P.map u₂ p₂.2.1.1 := hP
              dsimp [pshProd, w₁, w₂, a₁, a₂]
              simp only [P.map_comp, hP']
            · have hQ' : Q.map v₁ p₁.2.1.2 = Q.map v₂ p₂.2.1.2 := hQ
              dsimp [pshProd, w₁, w₂]
              rw [(hD.isEq a₁ b₁).cond, (hD.isEq a₂ b₂).cond]
              dsimp [b₁, b₂]
              simp only [Q.map_comp, hQ']
    · intro s y
      rcases y with ⟨z₁, z₂⟩
      induction z₁ using Quot.ind with
      | _ p₁ =>
        induction z₂ using Quot.ind with
        | _ p₂ =>
          rcases hF.prodIso p₁.1 p₂.1 with ⟨isoP, hisoP⟩
          let zp := isoP.inv.app s (p₁.2.2, p₂.2.2)
          have hfst : (F.map (hD.isProd p₁.1 p₂.1).fst).app s zp = p₁.2.2 :=
            congrArg Prod.fst ((hisoP s zp).symm.trans (pshIso_hom_inv_app isoP s (p₁.2.2, p₂.2.2)))
          have hsnd : (F.map (hD.isProd p₁.1 p₂.1).snd).app s zp = p₂.2.2 :=
            congrArg Prod.snd ((hisoP s zp).symm.trans (pshIso_hom_inv_app isoP s (p₁.2.2, p₂.2.2)))
          refine ⟨Quot.mk (TensorRel (pshProd P Q) F s)
            ⟨hD.prod p₁.1 p₂.1, (P.map (hD.isProd p₁.1 p₂.1).fst p₁.2.1, Q.map (hD.isProd p₁.1 p₂.1).snd p₂.2.1), zp⟩, ?_⟩
          apply Prod.ext
          · have hstep := Quot.sound (TensorRel.step (P := P) (F := F) (s := s) (hD.isProd p₁.1 p₂.1).fst p₁.2.1 zp)
            rw [hfst] at hstep; exact hstep
          · have hstep := Quot.sound (TensorRel.step (P := Q) (F := F) (s := s) (hD.isProd p₁.1 p₂.1).snd p₂.2.1 zp)
            rw [hsnd] at hstep; exact hstep
  eqIso {P Q} α β := by
    let hom : PshMor ((diaconescuInv F).obj (pshEq α β))
        (pshEq ((diaconescuInv F).map α) ((diaconescuInv F).map β)) := {
      app := fun s z => ⟨((diaconescuInv F).map (pshEqIncl α β)).app s z, by
        induction z using Quot.ind with
        | _ p =>
          change Quot.mk (TensorRel Q F s) ⟨p.1, α.app p.1 p.2.1.1, p.2.2⟩ =
            Quot.mk (TensorRel Q F s) ⟨p.1, β.app p.1 p.2.1.1, p.2.2⟩
          rw [p.2.1.2]⟩
      nat := fun u z => Subtype.ext (((diaconescuInv F).map (pshEqIncl α β)).nat u z)
    }
    refine ⟨pshIsoOfBijective hom ?_ ?_, fun _ _ => rfl⟩
    · intro s z₁ z₂ h
      induction z₁ using Quot.ind with
      | _ p₁ =>
        induction z₂ using Quot.ind with
        | _ p₂ =>
          have heq := tensorEqv_of_quot_eq hD hF s (congrArg Subtype.val h)
          rcases heq with ⟨e, ze, u₁, u₂, hu₁, hu₂, hP⟩
          apply quot_eq_of_tensorEqv
          refine ⟨e, ze, u₁, u₂, hu₁, hu₂, Subtype.ext hP⟩
    · intro s y
      rcases y with ⟨z, hz⟩
      induction z using Quot.ind with
      | _ p =>
        have heq := tensorEqv_of_quot_eq hD hF s hz
        rcases heq with ⟨e, ze, u₁, u₂, hu₁, hu₂, hQ⟩
        have hf12 : (F.map u₁).app s ze = (F.map u₂).app s ze := hu₁.trans hu₂.symm
        rcases hF.eqIso u₁ u₂ with ⟨isoE, hisoE⟩
        let eqO := hD.eqObj u₁ u₂
        let zq := isoE.inv.app s ⟨ze, hf12⟩
        have hiota : (F.map (hD.isEq u₁ u₂).ι).app s zq = ze :=
          (hisoE s zq).symm.trans (congrArg Subtype.val (pshIso_hom_inv_app isoE s ⟨ze, hf12⟩))
        let w : D.Hom eqO p.1 := D.comp u₁ (hD.isEq u₁ u₂).ι
        have hw_eq : α.app eqO (P.map w p.2.1) = β.app eqO (P.map w p.2.1) := by
          rw [α.nat, β.nat]
          dsimp [w]
          rw [Q.map_comp, hQ, ← Q.map_comp, ← (hD.isEq u₁ u₂).cond]
        refine ⟨Quot.mk (TensorRel (pshEq α β) F s) ⟨eqO, ⟨P.map w p.2.1, hw_eq⟩, zq⟩, ?_⟩
        apply Subtype.ext
        have hstep := Quot.sound (TensorRel.step (P := P) (F := F) (s := s) w p.2.1 zq)
        have hFw : (F.map w).app s zq = p.2.2 := by
          dsimp [w]; rw [F.map_comp]
          change (F.map u₁).app s ((F.map (hD.isEq u₁ u₂).ι).app s zq) = _
          rw [hiota, hu₁]
        rw [hFw] at hstep
        exact hstep

def geomMorOfLex {D S : SmallCat} (hD : HasFinLim D) (F : DiagFunc D S)
    (hF : DiagPreservesFinLim hD F) : GeomMor S D where
  inv := diaconescuInv F
  dir := diaconescuDir F
  adjTo := diaconescuAdjTo F
  adjFrom := diaconescuAdjFrom F
  adj_left_inv := diaconescuAdj_left_inv F
  adj_right_inv := diaconescuAdj_right_inv F
  adj_nat_left _ _ := rfl
  adj_nat_right _ _ := rfl
  inv_finLim := diaconescuInv_preservesFinLim hD F hF

-- Converse part of Diaconescu's theorem

def compPshDiag_preservesFinLim {D S : SmallCat} (hD : HasFinLim D) (g : GeomMor S D) :
    DiagPreservesFinLim hD (compPshDiag g.inv (yoneda D)) :=
  let hY := yoneda_preservesFinLim D hD
  {
    termIso := pshIsoTrans (pshFuncMapIso g.inv hY.termIso) g.inv_finLim.termIso
    prodIso := fun X Y => by
      rcases hY.prodIso X Y with ⟨isoY, hisoY⟩
      rcases g.inv_finLim.prodIso ((yoneda D).obj X) ((yoneda D).obj Y) with ⟨isoG, hisoG⟩
      refine ⟨pshIsoTrans (pshFuncMapIso g.inv isoY) isoG, fun s x => ?_⟩
      change isoG.hom.app s ((g.inv.map isoY.hom).app s x) =
        ((g.inv.map ((yoneda D).map (hD.isProd X Y).fst)).app s x,
         (g.inv.map ((yoneda D).map (hD.isProd X Y).snd)).app s x)
      rw [hisoG]
      have h1 : pshComp (pshFst ((yoneda D).obj X) ((yoneda D).obj Y)) isoY.hom =
          (yoneda D).map (hD.isProd X Y).fst := pshMor_ext (fun d h => congrArg Prod.fst (hisoY d h))
      have h2 : pshComp (pshSnd ((yoneda D).obj X) ((yoneda D).obj Y)) isoY.hom =
          (yoneda D).map (hD.isProd X Y).snd := pshMor_ext (fun d h => congrArg Prod.snd (hisoY d h))
      apply Prod.ext
      · change (pshComp (g.inv.map (pshFst _ _)) (g.inv.map isoY.hom)).app s x = _
        rw [← g.inv.map_comp, h1]
      · change (pshComp (g.inv.map (pshSnd _ _)) (g.inv.map isoY.hom)).app s x = _
        rw [← g.inv.map_comp, h2]
    eqIso := fun {X Y} f g' => by
      rcases hY.eqIso f g' with ⟨isoY, hisoY⟩
      rcases g.inv_finLim.eqIso ((yoneda D).map f) ((yoneda D).map g') with ⟨isoG, hisoG⟩
      refine ⟨pshIsoTrans (pshFuncMapIso g.inv isoY) isoG, fun s x => ?_⟩
      change (isoG.hom.app s ((g.inv.map isoY.hom).app s x)).1 =
        (g.inv.map ((yoneda D).map (hD.isEq f g').ι)).app s x
      rw [hisoG]
      have h1 : pshComp (pshEqIncl ((yoneda D).map f) ((yoneda D).map g')) isoY.hom =
          (yoneda D).map (hD.isEq f g').ι := pshMor_ext (fun d h => hisoY d h)
      change (pshComp (g.inv.map (pshEqIncl _ _)) (g.inv.map isoY.hom)).app s x = _
      rw [← g.inv.map_comp, h1]
  }

-- Uniqueness of left adjoints: g.inv ≅ diaconescuInv (g.inv ∘ yoneda D)

def dirIsoGeom {D S : SmallCat} (g : GeomMor S D) :
    PshNatIso (diaconescuDir (compPshDiag g.inv (yoneda D))) g.dir where
  app X := mkPshIso
    { app := fun d α => (g.adjTo α).app d (D.id d),
      nat := fun {d₁ d₂} f α => by
        dsimp [diaconescuDir, compPshDiag] at α ⊢
        rw [g.adj_nat_left]
        change (g.adjTo α).app d₁ (D.comp f (D.id d₁)) = (g.dir.obj X).map f ((g.adjTo α).app d₂ (D.id d₂))
        have hnat := (g.adjTo α).nat f (D.id d₂)
        change (g.adjTo α).app d₁ (D.comp (D.id d₂) f) = (g.dir.obj X).map f ((g.adjTo α).app d₂ (D.id d₂)) at hnat
        rw [D.comp_id, ← hnat, D.id_comp] }
    { app := fun d x => g.adjFrom {
        app := fun d' h => (g.dir.obj X).map h x
        nat := fun u h => (g.dir.obj X).map_comp h u x
      },
      nat := fun {d₁ d₂} f x => by
        dsimp [diaconescuDir, compPshDiag]
        have h : g.adjTo (pshComp (g.adjFrom { app := fun d' h => (g.dir.obj X).map h x, nat := fun u h => (g.dir.obj X).map_comp h u x }) (g.inv.map ((yoneda D).map f))) =
            g.adjTo (g.adjFrom { app := fun d' h => (g.dir.obj X).map h ((g.dir.obj X).map f x), nat := fun u h => (g.dir.obj X).map_comp h u _ }) := by
          rw [g.adj_nat_left, g.adj_right_inv, g.adj_right_inv]
          apply pshMor_ext; intro d' h
          dsimp [pshComp, yoneda, yonedaObj] at h ⊢
          exact (g.dir.obj X).map_comp f h x
        have h2 := congrArg g.adjFrom h
        rw [g.adj_left_inv, g.adj_left_inv] at h2
        exact h2.symm }
    (fun d x => by
      dsimp
      rw [g.adj_right_inv]
      exact (g.dir.obj X).map_id x)
    (fun d α => by
      dsimp [diaconescuDir, compPshDiag] at α ⊢
      have h : g.adjTo (g.adjFrom { app := fun d' h => (g.dir.obj X).map h ((g.adjTo α).app d (D.id d)), nat := fun u h => (g.dir.obj X).map_comp h u _ }) =
          g.adjTo α := by
        rw [g.adj_right_inv]
        apply pshMor_ext; intro d' h
        have hnat := (g.adjTo α).nat h (D.id d)
        have hid : ((yoneda D).obj d).map h (D.id d) = h := D.id_comp h
        rw [hid] at hnat
        exact hnat.symm
      have h2 := congrArg g.adjFrom h
      rw [g.adj_left_inv, g.adj_left_inv] at h2
      exact h2)
  nat {X Y} v := pshMor_ext (fun d α =>
    let α' : PshMor (g.inv.obj ((yoneda D).obj d)) X := α
    congrArg (fun m => m.app d (D.id d)) (g.adj_nat_right α' v))

def geomMor_iso_diaconescu {D S : SmallCat} (g : GeomMor S D) :
    PshNatIso g.inv (diaconescuInv (compPshDiag g.inv (yoneda D))) :=
  let F := compPshDiag g.inv (yoneda D)
  let L := diaconescuInv F
  let eR := dirIsoGeom g
  let unitG (P : PshObj D) : PshMor P (g.dir.obj (g.inv.obj P)) := g.adjTo (pshId (g.inv.obj P))
  let unitL (P : PshObj D) : PshMor P ((diaconescuDir F).obj (L.obj P)) := diaconescuAdjTo F (pshId (L.obj P))
  let hom (P : PshObj D) : PshMor (g.inv.obj P) (L.obj P) :=
    g.adjFrom (pshComp (eR.app (L.obj P)).hom (unitL P))
  let inv (P : PshObj D) : PshMor (L.obj P) (g.inv.obj P) :=
    diaconescuAdjFrom F (pshComp (eR.app (g.inv.obj P)).inv (unitG P))
  {
    app := fun P => {
      hom := hom P
      inv := inv P
      hom_inv := by
        have h : diaconescuAdjTo F (pshComp (hom P) (inv P)) = diaconescuAdjTo F (pshId (L.obj P)) := by
          rw [show diaconescuAdjTo F (pshComp (hom P) (inv P)) =
              pshComp ((diaconescuDir F).map (hom P)) (diaconescuAdjTo F (inv P)) from rfl]
          dsimp [inv]
          rw [diaconescuAdj_right_inv]
          rw [← pshComp_assoc]
          have hnat : pshComp ((diaconescuDir F).map (hom P)) (eR.app (g.inv.obj P)).inv =
              pshComp (eR.app (L.obj P)).inv (g.dir.map (hom P)) :=
            ((pshNatIsoSymm eR).nat (hom P)).symm
          rw [hnat, pshComp_assoc]
          dsimp [unitG]
          rw [← g.adj_nat_right, pshComp_id]
          dsimp [hom]
          rw [g.adj_right_inv, ← pshComp_assoc, (eR.app (L.obj P)).inv_hom, pshId_comp]
        have h2 := congrArg (diaconescuAdjFrom F) h
        rw [diaconescuAdj_left_inv, diaconescuAdj_left_inv] at h2
        exact h2
      inv_hom := by
        have h : g.adjTo (pshComp (inv P) (hom P)) = g.adjTo (pshId (g.inv.obj P)) := by
          rw [g.adj_nat_right]
          dsimp [hom]
          rw [g.adj_right_inv, ← pshComp_assoc, ← eR.nat (inv P), pshComp_assoc]
          dsimp [unitL]
          change pshComp (eR.app (g.inv.obj P)).hom (diaconescuAdjTo F (pshComp (inv P) (pshId (L.obj P)))) = _
          rw [pshComp_id]
          dsimp [inv]
          rw [diaconescuAdj_right_inv, ← pshComp_assoc, (eR.app (g.inv.obj P)).hom_inv, pshId_comp]
        have h2 := congrArg g.adjFrom h
        rw [g.adj_left_inv, g.adj_left_inv] at h2
        exact h2
    }
    nat := fun {P Q} u => by
      have h : g.adjTo (pshComp (hom Q) (g.inv.map u)) = g.adjTo (pshComp (L.map u) (hom P)) := by
        rw [g.adj_nat_left, g.adj_nat_right]
        dsimp [hom]
        rw [g.adj_right_inv, g.adj_right_inv]
        rw [← pshComp_assoc, ← eR.nat (L.map u), pshComp_assoc, pshComp_assoc]
        congr 1
      have h2 := congrArg g.adjFrom h
      rw [g.adj_left_inv, g.adj_left_inv] at h2
      exact h2
  }

/-! ### Part 4: Partial left pseudoadjoint via double Yoneda -/

def diaconescuInv_mapIso {D S : SmallCat} {F₁ F₂ : DiagFunc D S} (e : DiagNatIso F₁ F₂) :
    PshNatIso (diaconescuInv F₁) (diaconescuInv F₂) where
  app P := mkPshIso
    { app := fun s => Quot.lift
        (fun p => Quot.mk (TensorRel P F₂ s) ⟨p.1, p.2.1, (e.app p.1).hom.app s p.2.2⟩)
        (by
          intro a b h
          cases h with
          | step f x y =>
            have hnat := congrArg (fun m => m.app s y) (e.nat f)
            dsimp [pshComp] at hnat
            rw [hnat]
            exact Quot.sound (TensorRel.step f x ((e.app _).hom.app s y))),
      nat := fun u z => by
        induction z using Quot.ind with
        | _ p =>
          change Quot.mk (TensorRel P F₂ _) ⟨p.1, p.2.1, (e.app p.1).hom.app _ ((F₁.obj p.1).map u p.2.2)⟩ =
            Quot.mk (TensorRel P F₂ _) ⟨p.1, p.2.1, (F₂.obj p.1).map u ((e.app p.1).hom.app _ p.2.2)⟩
          rw [(e.app p.1).hom.nat] }
    { app := fun s => Quot.lift
        (fun p => Quot.mk (TensorRel P F₁ s) ⟨p.1, p.2.1, (e.app p.1).inv.app s p.2.2⟩)
        (by
          intro a b h
          cases h with
          | step f x y =>
            have hnat := congrArg (fun m => m.app s y) ((diagNatIsoSymm e).nat f)
            dsimp [pshComp, diagNatIsoSymm, pshIsoSymm] at hnat
            rw [hnat]
            exact Quot.sound (TensorRel.step f x ((e.app _).inv.app s y))),
      nat := fun u z => by
        induction z using Quot.ind with
        | _ p =>
          change Quot.mk (TensorRel P F₁ _) ⟨p.1, p.2.1, (e.app p.1).inv.app _ ((F₂.obj p.1).map u p.2.2)⟩ =
            Quot.mk (TensorRel P F₁ _) ⟨p.1, p.2.1, (F₁.obj p.1).map u ((e.app p.1).inv.app _ p.2.2)⟩
          rw [(e.app p.1).inv.nat] }
    (fun s z => by
      induction z using Quot.ind with
      | _ p =>
        change Quot.mk (TensorRel P F₂ s) ⟨p.1, p.2.1, (e.app p.1).hom.app s ((e.app p.1).inv.app s p.2.2)⟩ = _
        rw [pshIso_hom_inv_app])
    (fun s z => by
      induction z using Quot.ind with
      | _ p =>
        change Quot.mk (TensorRel P F₁ s) ⟨p.1, p.2.1, (e.app p.1).inv.app s ((e.app p.1).hom.app s p.2.2)⟩ = _
        rw [pshIso_inv_hom_app])
  nat u := pshMor_ext (fun s z => by
    induction z using Quot.ind with
    | _ p => rfl)

end

end OMA.P_mo_477553

theorem OMA.solution : type_of% @OMA.S_mo_477553.main := by
  refine ⟨OMA.P_mo_477553.part1, ?_, ?_, ?_⟩
  · intro C
    refine ⟨OMA.P_mo_477553.coYoneda_ff C, OMA.P_mo_477553.freeLexHasFinLim C, ?_⟩
    intro S G
    exact ⟨⟨OMA.P_mo_477553.lexExt_preservesFinLim G⟩,
           ⟨OMA.P_mo_477553.lexExt_comp_coYoneda G⟩,
           fun K hK e => OMA.P_mo_477553.lexExt_uniq K hK e⟩
  · intro D hD
    refine ⟨OMA.P_mo_477553.yoneda_ff D, ⟨OMA.P_mo_477553.yoneda_preservesFinLim D hD⟩, ?_, ?_⟩
    · intro S F hF
      exact ⟨OMA.P_mo_477553.geomMorOfLex hD F hF, rfl, ⟨OMA.P_mo_477553.diaconescuInv_comp_yoneda F⟩⟩
    · intro S g
      exact ⟨⟨OMA.P_mo_477553.compPshDiag_preservesFinLim hD g⟩,
             ⟨OMA.P_mo_477553.geomMor_iso_diaconescu g⟩⟩
  · intro C S G
    let hLex := OMA.P_mo_477553.freeLexHasFinLim C
    constructor
    · let g := OMA.P_mo_477553.geomMorOfLex hLex (lexExt G) (OMA.P_mo_477553.lexExt_preservesFinLim G)
      refine ⟨g, ⟨OMA.P_mo_477553.diagNatIsoTrans
        (OMA.P_mo_477553.diagNatIsoWhiskerRight (OMA.P_mo_477553.diaconescuInv_comp_yoneda (lexExt G)) (coYoneda C))
        (OMA.P_mo_477553.lexExt_comp_coYoneda G)⟩⟩
    · intro g₁ g₂ e₁ e₂
      have hK₁ := OMA.P_mo_477553.compPshDiag_preservesFinLim hLex g₁
      have hK₂ := OMA.P_mo_477553.compPshDiag_preservesFinLim hLex g₂
      rcases OMA.P_mo_477553.lexExt_uniq (compPshDiag g₁.inv (yoneda (freeLexCat C))) hK₁ e₁ with ⟨u₁⟩
      rcases OMA.P_mo_477553.lexExt_uniq (compPshDiag g₂.inv (yoneda (freeLexCat C))) hK₂ e₂ with ⟨u₂⟩
      have hK12 : DiagNatIso (compPshDiag g₁.inv (yoneda (freeLexCat C))) (compPshDiag g₂.inv (yoneda (freeLexCat C))) :=
        OMA.P_mo_477553.diagNatIsoTrans u₁ (OMA.P_mo_477553.diagNatIsoSymm u₂)
      exact ⟨OMA.P_mo_477553.pshNatIsoTrans
        (OMA.P_mo_477553.geomMor_iso_diaconescu g₁)
        (OMA.P_mo_477553.pshNatIsoTrans
          (OMA.P_mo_477553.diaconescuInv_mapIso hK12)
          (OMA.P_mo_477553.pshNatIsoSymm (OMA.P_mo_477553.geomMor_iso_diaconescu g₂)))⟩
