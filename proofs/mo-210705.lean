import OMAStatements.S_mo_210705

namespace OMA.P_mo_210705

open OMA.S_mo_210705

/-! ### Part 1: Basic pointed category, isomorphism, and adjunction lemmas -/

private theorem zeroHom_comp {A : PointedCat} {X Y Z : A.toCat.Obj} (f : A.toCat.Hom Y Z) :
    A.toCat.comp f (zeroHom A X Y) = zeroHom A X Z := by
  unfold zeroHom
  rw [← A.toCat.assoc, A.fromZero_uniq (A.toCat.comp f (A.fromZero Y))]

private theorem comp_zeroHom {A : PointedCat} {X Y Z : A.toCat.Obj} (f : A.toCat.Hom X Y) :
    A.toCat.comp (zeroHom A Y Z) f = zeroHom A X Z := by
  unfold zeroHom
  rw [A.toCat.assoc, A.toZero_uniq (A.toCat.comp (A.toZero Y) f)]

private theorem isZeroObj_iff_id_eq_zero {A : PointedCat} {X : A.toCat.Obj} :
    IsZeroObj A X ↔ A.toCat.id X = zeroHom A X X := by
  constructor
  · rintro ⟨f, g, hgf, _⟩
    rw [A.toZero_uniq f, A.fromZero_uniq g] at hgf
    exact hgf.symm
  · intro hid
    refine ⟨A.toZero X, A.fromZero X, hid.symm, ?_⟩
    rw [A.toZero_uniq (A.toCat.comp (A.toZero X) (A.fromZero X)),
      A.toZero_uniq (A.toCat.id A.zeroObj)]

private theorem isZeroObj_hom_eq_zero_left {A : PointedCat} {X Y : A.toCat.Obj}
    (hX : IsZeroObj A X) (f : A.toCat.Hom X Y) : f = zeroHom A X Y := by
  rw [← A.toCat.comp_id f, isZeroObj_iff_id_eq_zero.mp hX, zeroHom_comp]

private theorem isZeroObj_hom_eq_zero_right {A : PointedCat} {X Y : A.toCat.Obj}
    (hY : IsZeroObj A Y) (f : A.toCat.Hom X Y) : f = zeroHom A X Y := by
  rw [← A.toCat.id_comp f, isZeroObj_iff_id_eq_zero.mp hY, comp_zeroHom]

private theorem isZeroObj_of_forall_hom_zero_left {A : PointedCat} {X : A.toCat.Obj}
    (h : ∀ Y : A.toCat.Obj, ∀ f : A.toCat.Hom X Y, f = zeroHom A X Y) : IsZeroObj A X :=
  isZeroObj_iff_id_eq_zero.mpr (h X (A.toCat.id X))

private theorem isZeroObj_of_forall_hom_zero_right {A : PointedCat} {X : A.toCat.Obj}
    (h : ∀ Y : A.toCat.Obj, ∀ f : A.toCat.Hom Y X, f = zeroHom A Y X) : IsZeroObj A X :=
  isZeroObj_iff_id_eq_zero.mpr (h X (A.toCat.id X))

private theorem isZeroObj_zeroObj (A : PointedCat) : IsZeroObj A A.zeroObj :=
  ⟨A.toCat.id A.zeroObj, A.toCat.id A.zeroObj, A.toCat.id_comp _, A.toCat.id_comp _⟩

private theorem isIso_id {C : Cat.{0, 0}} (X : C.Obj) : IsIso (C.id X) :=
  ⟨C.id X, C.id_comp _, C.id_comp _⟩

private theorem isIso_comp {C : Cat.{0, 0}} {X Y Z : C.Obj}
    {g : C.Hom Y Z} {f : C.Hom X Y} (hg : IsIso g) (hf : IsIso f) : IsIso (C.comp g f) := by
  rcases hf with ⟨fi, hfl, hfr⟩
  rcases hg with ⟨gi, hgl, hgr⟩
  refine ⟨C.comp fi gi, ?_, ?_⟩
  · rw [C.assoc, ← C.assoc gi g f, hgl, C.id_comp, hfl]
  · rw [C.assoc, ← C.assoc f fi gi, hfr, C.id_comp, hgr]

private theorem isIso_map {C D : Cat.{0, 0}} (F : Functor C D) {X Y : C.Obj}
    {f : C.Hom X Y} (hf : IsIso f) : IsIso (F.map f) := by
  rcases hf with ⟨g, h1, h2⟩
  refine ⟨F.map g, ?_, ?_⟩
  · rw [← F.map_comp, h1, F.map_id]
  · rw [← F.map_comp, h2, F.map_id]

private theorem isIso_cancel_left {C : Cat.{0, 0}} {X Y Z : C.Obj}
    {f : C.Hom Y Z} (hf : IsIso f) {g₁ g₂ : C.Hom X Y}
    (h : C.comp f g₁ = C.comp f g₂) : g₁ = g₂ := by
  rcases hf with ⟨fi, hfl, _⟩
  have h' := congrArg (C.comp fi) h
  rw [← C.assoc, ← C.assoc, hfl, C.id_comp, C.id_comp] at h'
  exact h'

private theorem isIso_cancel_right {C : Cat.{0, 0}} {X Y Z : C.Obj}
    {f : C.Hom X Y} (hf : IsIso f) {g₁ g₂ : C.Hom Y Z}
    (h : C.comp g₁ f = C.comp g₂ f) : g₁ = g₂ := by
  rcases hf with ⟨fi, _, hfr⟩
  have h' := congrArg (fun k => C.comp k fi) h
  rw [C.assoc, C.assoc, hfr, C.comp_id, C.comp_id] at h'
  exact h'

private theorem areIso_refl {C : Cat.{0, 0}} (X : C.Obj) : AreIso C X X :=
  ⟨C.id X, isIso_id X⟩

private theorem areIso_symm {C : Cat.{0, 0}} {X Y : C.Obj} (h : AreIso C X Y) : AreIso C Y X := by
  rcases h with ⟨f, g, h1, h2⟩
  exact ⟨g, f, h2, h1⟩

private theorem areIso_trans {C : Cat.{0, 0}} {X Y Z : C.Obj}
    (h1 : AreIso C X Y) (h2 : AreIso C Y Z) : AreIso C X Z := by
  rcases h1 with ⟨f, hf⟩
  rcases h2 with ⟨g, hg⟩
  exact ⟨C.comp g f, isIso_comp hg hf⟩

private theorem essIm_replete {C D : Cat.{0, 0}} (F : Functor C D) {a b : D.Obj}
    (hab : AreIso D a b) (ha : essIm F a) : essIm F b := by
  rcases ha with ⟨X, hX⟩
  exact ⟨X, areIso_trans (areIso_symm hab) hX⟩

private noncomputable def isIso_inv {C : Cat.{0, 0}} {X Y : C.Obj} {f : C.Hom X Y}
    (hf : IsIso f) : C.Hom Y X :=
  Classical.choose hf

private theorem isIso_inv_left {C : Cat.{0, 0}} {X Y : C.Obj} {f : C.Hom X Y}
    (hf : IsIso f) : C.comp (isIso_inv hf) f = C.id X :=
  (Classical.choose_spec hf).1

private theorem isIso_inv_right {C : Cat.{0, 0}} {X Y : C.Obj} {f : C.Hom X Y}
    (hf : IsIso f) : C.comp f (isIso_inv hf) = C.id Y :=
  (Classical.choose_spec hf).2

private def adj_toRight {C D : Cat.{0, 0}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (f : D.Hom (L.obj X) Y) :
    C.Hom X (R.obj Y) :=
  C.comp (R.map f) (adj.unit.app X)

private def adj_toLeft {C D : Cat.{0, 0}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (g : C.Hom X (R.obj Y)) :
    D.Hom (L.obj X) Y :=
  D.comp (adj.counit.app Y) (L.map g)

private theorem adj_toLeft_toRight {C D : Cat.{0, 0}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (f : D.Hom (L.obj X) Y) :
    adj_toLeft adj (adj_toRight adj f) = f := by
  unfold adj_toLeft adj_toRight
  rw [L.map_comp, ← D.assoc, ← adj.counit.naturality f, D.assoc,
    adj.left_triangle X, D.comp_id]

private theorem adj_toRight_toLeft {C D : Cat.{0, 0}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (g : C.Hom X (R.obj Y)) :
    adj_toRight adj (adj_toLeft adj g) = g := by
  unfold adj_toLeft adj_toRight
  rw [R.map_comp, C.assoc, adj.unit.naturality g, ← C.assoc,
    adj.right_triangle Y, C.id_comp]

private theorem adj_hom_inj_left {C D : Cat.{0, 0}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} {f₁ f₂ : D.Hom (L.obj X) Y}
    (h : adj_toRight adj f₁ = adj_toRight adj f₂) : f₁ = f₂ := by
  have := congrArg (adj_toLeft adj) h
  rw [adj_toLeft_toRight, adj_toLeft_toRight] at this
  exact this

private theorem adj_hom_inj_right {C D : Cat.{0, 0}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} {g₁ g₂ : C.Hom X (R.obj Y)}
    (h : adj_toLeft adj g₁ = adj_toLeft adj g₂) : g₁ = g₂ := by
  have := congrArg (adj_toRight adj) h
  rw [adj_toRight_toLeft, adj_toRight_toLeft] at this
  exact this

private theorem counit_iso_of_right_ff {C D : Cat.{0, 0}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) (hR : FullyFaithful R) (Y : D.Obj) :
    IsIso (adj.counit.app Y) := by
  rcases (hR Y (L.obj (R.obj Y))).2 (adj.unit.app (R.obj Y)) with ⟨u, hu⟩
  dsimp only at hu
  refine ⟨u, ?_, ?_⟩
  · apply adj_hom_inj_left adj
    unfold adj_toRight
    rw [R.map_comp, R.map_id, C.id_comp, hu, C.assoc, adj.right_triangle Y, C.comp_id]
  · apply (hR Y Y).1
    dsimp only
    rw [R.map_comp, R.map_id, hu, adj.right_triangle Y]

private theorem unit_iso_of_left_ff {C D : Cat.{0, 0}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) (hL : FullyFaithful L) (X : C.Obj) :
    IsIso (adj.unit.app X) := by
  rcases (hL (R.obj (L.obj X)) X).2 (adj.counit.app (L.obj X)) with ⟨u, hu⟩
  dsimp only at hu
  refine ⟨u, ?_, ?_⟩
  · apply (hL X X).1
    dsimp only
    rw [L.map_comp, L.map_id, hu, adj.left_triangle X]
  · apply adj_hom_inj_right adj
    unfold adj_toLeft
    rw [L.map_comp, L.map_id, D.comp_id, hu, ← D.assoc, adj.left_triangle X, D.id_comp]

private theorem unit_iso_on_essIm_right {C D : Cat.{0, 0}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) (hR : FullyFaithful R) {a : C.Obj} (ha : essIm R a) :
    IsIso (adj.unit.app a) := by
  rcases ha with ⟨Y, f, g, hgf, hfg⟩
  have hc : IsIso (adj.counit.app Y) := counit_iso_of_right_ff adj hR Y
  have huY : IsIso (adj.unit.app (R.obj Y)) := by
    rcases hc with ⟨u, h1, h2⟩
    refine ⟨R.map (adj.counit.app Y), adj.right_triangle Y, ?_⟩
    have hinv : R.map u = adj.unit.app (R.obj Y) := by
      have h' := congrArg (fun k => C.comp (R.map u) k) (adj.right_triangle Y)
      rw [← C.assoc, ← R.map_comp, h1, R.map_id, C.id_comp, C.comp_id] at h'
      exact h'.symm
    rw [← hinv, ← R.map_comp, h1, R.map_id]
  have hcomp : IsIso (C.comp (R.map (L.map g)) (C.comp (adj.unit.app (R.obj Y)) f)) :=
    isIso_comp (isIso_map R (isIso_map L ⟨f, hfg, hgf⟩)) (isIso_comp huY ⟨g, hgf, hfg⟩)
  have heq : C.comp (R.map (L.map g)) (C.comp (adj.unit.app (R.obj Y)) f) = adj.unit.app a := by
    rw [← adj.unit.naturality f, ← C.assoc, ← R.map_comp, ← L.map_comp, hgf,
      L.map_id, R.map_id, C.id_comp]
  rw [← heq]
  exact hcomp

private theorem counit_iso_on_essIm_left {C D : Cat.{0, 0}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) (hL : FullyFaithful L) {b : D.Obj} (hb : essIm L b) :
    IsIso (adj.counit.app b) := by
  rcases hb with ⟨X, f, g, hgf, hfg⟩
  have hu : IsIso (adj.unit.app X) := unit_iso_of_left_ff adj hL X
  have hcX : IsIso (adj.counit.app (L.obj X)) := by
    rcases hu with ⟨u, h1, h2⟩
    refine ⟨L.map (adj.unit.app X), ?_, adj.left_triangle X⟩
    have hinv : L.map u = adj.counit.app (L.obj X) := by
      have h' := congrArg (fun k => D.comp k (L.map u)) (adj.left_triangle X)
      rw [D.assoc, ← L.map_comp, h2, L.map_id, D.comp_id, D.id_comp] at h'
      exact h'.symm
    rw [← hinv, ← L.map_comp, h2, L.map_id]
  have hcomp : IsIso (D.comp g (D.comp (adj.counit.app (L.obj X)) (L.map (R.map f)))) :=
    isIso_comp ⟨f, hfg, hgf⟩ (isIso_comp hcX (isIso_map L (isIso_map R ⟨g, hgf, hfg⟩)))
  have heq : D.comp g (D.comp (adj.counit.app (L.obj X)) (L.map (R.map f))) = adj.counit.app b := by
    rw [← adj.counit.naturality f, ← D.assoc, hgf, D.id_comp]
  rw [← heq]
  exact hcomp

/-! ### Part 2: From a recollement to a TTF triple -/

private theorem recol_orth_XY {A : PointedCat} (R : Recollement A) {a b : A.toCat.Obj}
    (ha : essIm R.jL a) (hb : essIm R.iM b) (f : A.toCat.Hom a b) : f = zeroHom A a b := by
  rcases ha with ⟨B, fa, ga, hgfa, hfga⟩
  have hzero : IsZeroObj R.A'' (R.jM.obj b) := (R.ker_jM_eq_essIm_iM b).mpr hb
  have h1 : adj_toRight R.adj_jLM (A.toCat.comp f ga) =
      adj_toRight R.adj_jLM (A.toCat.comp (zeroHom A a b) ga) := by
    exact (isZeroObj_hom_eq_zero_right hzero _).trans (isZeroObj_hom_eq_zero_right hzero _).symm
  have h2 : A.toCat.comp f ga = A.toCat.comp (zeroHom A a b) ga :=
    adj_hom_inj_left R.adj_jLM h1
  exact isIso_cancel_right ⟨fa, hfga, hgfa⟩ h2

private theorem recol_orth_YZ {A : PointedCat} (R : Recollement A) {a b : A.toCat.Obj}
    (ha : essIm R.iM a) (hb : essIm R.jR b) (f : A.toCat.Hom a b) : f = zeroHom A a b := by
  rcases hb with ⟨B, fb, gb, hgfb, hfgb⟩
  have hzero : IsZeroObj R.A'' (R.jM.obj a) := (R.ker_jM_eq_essIm_iM a).mpr ha
  have h1 : adj_toLeft R.adj_jMR (A.toCat.comp fb f) =
      adj_toLeft R.adj_jMR (A.toCat.comp fb (zeroHom A a b)) := by
    exact (isZeroObj_hom_eq_zero_left hzero _).trans (isZeroObj_hom_eq_zero_left hzero _).symm
  have h2 : A.toCat.comp fb f = A.toCat.comp fb (zeroHom A a b) :=
    adj_hom_inj_right R.adj_jMR h1
  exact isIso_cancel_left ⟨gb, hgfb, hfgb⟩ h2

private theorem recol_jM_counit_iso {A : PointedCat} (R : Recollement A) (a : A.toCat.Obj) :
    IsIso (R.jM.map (R.adj_jLM.counit.app a)) := by
  have hu : IsIso (R.adj_jLM.unit.app (R.jM.obj a)) :=
    unit_iso_of_left_ff R.adj_jLM R.jL_ff (R.jM.obj a)
  rcases hu with ⟨u, h1, h2⟩
  refine ⟨R.adj_jLM.unit.app (R.jM.obj a), ?_, R.adj_jLM.right_triangle a⟩
  have heq : R.jM.map (R.adj_jLM.counit.app a) = u := by
    have h' := congrArg (fun k => R.A''.toCat.comp k u) (R.adj_jLM.right_triangle a)
    rw [R.A''.toCat.assoc, h2, R.A''.toCat.comp_id, R.A''.toCat.id_comp] at h'
    exact h'
  rw [heq, h2]

private theorem recol_jM_unit_iso {A : PointedCat} (R : Recollement A) (a : A.toCat.Obj) :
    IsIso (R.jM.map (R.adj_jMR.unit.app a)) := by
  have hc : IsIso (R.adj_jMR.counit.app (R.jM.obj a)) :=
    counit_iso_of_right_ff R.adj_jMR R.jR_ff (R.jM.obj a)
  rcases hc with ⟨u, h1, h2⟩
  refine ⟨R.adj_jMR.counit.app (R.jM.obj a), R.adj_jMR.left_triangle a, ?_⟩
  have heq : R.jM.map (R.adj_jMR.unit.app a) = u := by
    have h' := congrArg (fun k => R.A''.toCat.comp u k) (R.adj_jMR.left_triangle a)
    rw [← R.A''.toCat.assoc, h1, R.A''.toCat.id_comp, R.A''.toCat.comp_id] at h'
    exact h'
  rw [heq, h1]

private noncomputable def recolToTTF {A : PointedCat} (R : Recollement A) : TTFTriple A where
  X := essIm R.jL
  Y := essIm R.iM
  Z := essIm R.jR
  X_replete := essIm_replete R.jL
  Y_replete := essIm_replete R.iM
  Z_replete := essIm_replete R.jR
  X_eq_leftOrth_Y := fun a => by
    constructor
    · intro ha b hb f
      exact recol_orth_XY R ha hb f
    · intro h
      have hzero : IsZeroObj R.A' (R.iL.obj a) := by
        apply isZeroObj_of_forall_hom_zero_left
        intro C g
        apply adj_hom_inj_left R.adj_iLM
        rw [h (R.iM.obj C) ⟨C, areIso_refl _⟩ (adj_toRight R.adj_iLM g),
          h (R.iM.obj C) ⟨C, areIso_refl _⟩ (adj_toRight R.adj_iLM (zeroHom R.A' (R.iL.obj a) C))]
      exact ⟨R.jM.obj a, areIso_symm ⟨R.adj_jLM.counit.app a, R.counit_j_iso_of_iL_zero a hzero⟩⟩
  Y_eq_rightOrth_X := fun b => by
    constructor
    · intro hb a ha f
      exact recol_orth_XY R ha hb f
    · intro h
      apply (R.ker_jM_eq_essIm_iM b).mp
      apply isZeroObj_of_forall_hom_zero_right
      intro B g
      apply adj_hom_inj_right R.adj_jLM
      rw [h (R.jL.obj B) ⟨B, areIso_refl _⟩ (adj_toLeft R.adj_jLM g),
        h (R.jL.obj B) ⟨B, areIso_refl _⟩ (adj_toLeft R.adj_jLM (zeroHom R.A'' B (R.jM.obj b)))]
  Y_eq_leftOrth_Z := fun a => by
    constructor
    · intro ha b hb f
      exact recol_orth_YZ R ha hb f
    · intro h
      apply (R.ker_jM_eq_essIm_iM a).mp
      apply isZeroObj_of_forall_hom_zero_left
      intro B g
      apply adj_hom_inj_left R.adj_jMR
      rw [h (R.jR.obj B) ⟨B, areIso_refl _⟩ (adj_toRight R.adj_jMR g),
        h (R.jR.obj B) ⟨B, areIso_refl _⟩ (adj_toRight R.adj_jMR (zeroHom R.A'' (R.jM.obj a) B))]
  Z_eq_rightOrth_Y := fun b => by
    constructor
    · intro hb a ha f
      exact recol_orth_YZ R ha hb f
    · intro h
      have hzero : IsZeroObj R.A' (R.iR.obj b) := by
        apply isZeroObj_of_forall_hom_zero_right
        intro C g
        apply adj_hom_inj_right R.adj_iMR
        rw [h (R.iM.obj C) ⟨C, areIso_refl _⟩ (adj_toLeft R.adj_iMR g),
          h (R.iM.obj C) ⟨C, areIso_refl _⟩ (adj_toLeft R.adj_iMR (zeroHom R.A' C (R.iR.obj b)))]
      exact ⟨R.jM.obj b, ⟨R.adj_jMR.unit.app b, R.unit_j_iso_of_iR_zero b hzero⟩⟩
  rY := fun a => R.iM.obj (R.iL.obj a)
  rY_mem := fun a => ⟨R.iL.obj a, areIso_refl _⟩
  ηY := R.adj_iLM.unit.app
  lift_rY := fun {_ b} hb f =>
    A.toCat.comp (isIso_inv (unit_iso_on_essIm_right R.adj_iLM R.iM_ff hb))
      (R.iM.map (R.iL.map f))
  lift_rY_comp := fun {a b} hb f => by
    have hiso := unit_iso_on_essIm_right R.adj_iLM R.iM_ff hb
    rw [A.toCat.assoc, R.adj_iLM.unit.naturality f, ← A.toCat.assoc,
      isIso_inv_left hiso, A.toCat.id_comp]
  lift_rY_uniq := fun {a b} hb g₁ g₂ h => by
    have hiso := unit_iso_on_essIm_right R.adj_iLM R.iM_ff hb
    apply isIso_cancel_left hiso
    rcases (R.iM_ff (R.iL.obj a) (R.iL.obj b)).2 (A.toCat.comp (R.adj_iLM.unit.app b) g₁) with ⟨u₁, hu₁⟩
    rcases (R.iM_ff (R.iL.obj a) (R.iL.obj b)).2 (A.toCat.comp (R.adj_iLM.unit.app b) g₂) with ⟨u₂, hu₂⟩
    dsimp only at hu₁ hu₂
    rw [← hu₁, ← hu₂]
    apply congrArg R.iM.map
    apply adj_hom_inj_left R.adj_iLM
    unfold adj_toRight
    rw [hu₁, hu₂, A.toCat.assoc, A.toCat.assoc, h]
  cY := fun a => R.iM.obj (R.iR.obj a)
  cY_mem := fun a => ⟨R.iR.obj a, areIso_refl _⟩
  εY := R.adj_iMR.counit.app
  lift_cY := fun {a _} ha f =>
    A.toCat.comp (R.iM.map (R.iR.map f))
      (isIso_inv (counit_iso_on_essIm_left R.adj_iMR R.iM_ff ha))
  lift_cY_comp := fun {a b} ha f => by
    have hiso := counit_iso_on_essIm_left R.adj_iMR R.iM_ff ha
    rw [← A.toCat.assoc, ← R.adj_iMR.counit.naturality f, A.toCat.assoc,
      isIso_inv_right hiso, A.toCat.comp_id]
  lift_cY_uniq := fun {a b} ha g₁ g₂ h => by
    have hiso := counit_iso_on_essIm_left R.adj_iMR R.iM_ff ha
    apply isIso_cancel_right hiso
    rcases (R.iM_ff (R.iR.obj a) (R.iR.obj b)).2 (A.toCat.comp g₁ (R.adj_iMR.counit.app a)) with ⟨u₁, hu₁⟩
    rcases (R.iM_ff (R.iR.obj a) (R.iR.obj b)).2 (A.toCat.comp g₂ (R.adj_iMR.counit.app a)) with ⟨u₂, hu₂⟩
    dsimp only at hu₁ hu₂
    rw [← hu₁, ← hu₂]
    apply congrArg R.iM.map
    apply adj_hom_inj_right R.adj_iMR
    unfold adj_toLeft
    rw [hu₁, hu₂, ← A.toCat.assoc, ← A.toCat.assoc, h]
  cX := fun a => R.jL.obj (R.jM.obj a)
  cX_mem := fun a => ⟨R.jM.obj a, areIso_refl _⟩
  εX := R.adj_jLM.counit.app
  lift_cX := fun {a _} ha f =>
    A.toCat.comp (R.jL.map (R.jM.map f))
      (isIso_inv (counit_iso_on_essIm_left R.adj_jLM R.jL_ff ha))
  lift_cX_comp := fun {a b} ha f => by
    have hiso := counit_iso_on_essIm_left R.adj_jLM R.jL_ff ha
    rw [← A.toCat.assoc, ← R.adj_jLM.counit.naturality f, A.toCat.assoc,
      isIso_inv_right hiso, A.toCat.comp_id]
  lift_cX_uniq := fun {a b} ha g₁ g₂ h => by
    have hiso := counit_iso_on_essIm_left R.adj_jLM R.jL_ff ha
    apply isIso_cancel_right hiso
    rcases (R.jL_ff (R.jM.obj a) (R.jM.obj b)).2 (A.toCat.comp g₁ (R.adj_jLM.counit.app a)) with ⟨u₁, hu₁⟩
    rcases (R.jL_ff (R.jM.obj a) (R.jM.obj b)).2 (A.toCat.comp g₂ (R.adj_jLM.counit.app a)) with ⟨u₂, hu₂⟩
    dsimp only at hu₁ hu₂
    rw [← hu₁, ← hu₂]
    apply congrArg R.jL.map
    apply adj_hom_inj_right R.adj_jLM
    unfold adj_toLeft
    rw [hu₁, hu₂, ← A.toCat.assoc, ← A.toCat.assoc, h]
  rZ := fun a => R.jR.obj (R.jM.obj a)
  rZ_mem := fun a => ⟨R.jM.obj a, areIso_refl _⟩
  ηZ := R.adj_jMR.unit.app
  lift_rZ := fun {_ b} hb f =>
    A.toCat.comp (isIso_inv (unit_iso_on_essIm_right R.adj_jMR R.jR_ff hb))
      (R.jR.map (R.jM.map f))
  lift_rZ_comp := fun {a b} hb f => by
    have hiso := unit_iso_on_essIm_right R.adj_jMR R.jR_ff hb
    rw [A.toCat.assoc, R.adj_jMR.unit.naturality f, ← A.toCat.assoc,
      isIso_inv_left hiso, A.toCat.id_comp]
  lift_rZ_uniq := fun {a b} hb g₁ g₂ h => by
    have hiso := unit_iso_on_essIm_right R.adj_jMR R.jR_ff hb
    apply isIso_cancel_left hiso
    rcases (R.jR_ff (R.jM.obj a) (R.jM.obj b)).2 (A.toCat.comp (R.adj_jMR.unit.app b) g₁) with ⟨u₁, hu₁⟩
    rcases (R.jR_ff (R.jM.obj a) (R.jM.obj b)).2 (A.toCat.comp (R.adj_jMR.unit.app b) g₂) with ⟨u₂, hu₂⟩
    dsimp only at hu₁ hu₂
    rw [← hu₁, ← hu₂]
    apply congrArg R.jR.map
    apply adj_hom_inj_left R.adj_jMR
    unfold adj_toRight
    rw [hu₁, hu₂, A.toCat.assoc, A.toCat.assoc, h]
  ext_X := fun {a z} hz f =>
    A.toCat.comp (isIso_inv (unit_iso_on_essIm_right R.adj_jMR R.jR_ff hz))
      (A.toCat.comp (R.jR.map (R.A''.toCat.comp (R.jM.map f) (R.adj_jLM.unit.app (R.jM.obj a))))
        (R.adj_jMR.unit.app a))
  ext_X_comp := fun {a z} hz f => by
    have hisoZ := unit_iso_on_essIm_right R.adj_jMR R.jR_ff hz
    have hinv : R.A''.toCat.comp (R.adj_jLM.unit.app (R.jM.obj a))
        (R.jM.map (R.adj_jLM.counit.app a)) = R.A''.toCat.id (R.jM.obj (R.jL.obj (R.jM.obj a))) := by
      have hc := recol_jM_counit_iso R a
      apply isIso_cancel_right (unit_iso_of_left_ff R.adj_jLM R.jL_ff (R.jM.obj a))
      rw [R.A''.toCat.assoc, R.adj_jLM.right_triangle a, R.A''.toCat.comp_id, R.A''.toCat.id_comp]
    rw [A.toCat.assoc, A.toCat.assoc, ← R.adj_jMR.unit.naturality (R.adj_jLM.counit.app a)]
    dsimp only [compFunctor]
    rw [← A.toCat.assoc (R.jR.map _), ← R.jR.map_comp, R.A''.toCat.assoc, hinv,
      R.A''.toCat.comp_id]
    have hnatf := R.adj_jMR.unit.naturality f
    dsimp only [compFunctor] at hnatf
    rw [hnatf, ← A.toCat.assoc, isIso_inv_left hisoZ, A.toCat.id_comp]
  ext_X_uniq := fun {a z} hz g₁ g₂ h => by
    have hisoZ := unit_iso_on_essIm_right R.adj_jMR R.jR_ff hz
    have hjm : R.jM.map g₁ = R.jM.map g₂ := by
      apply isIso_cancel_right (recol_jM_counit_iso R a)
      rw [← R.jM.map_comp, ← R.jM.map_comp, h]
    apply isIso_cancel_left hisoZ
    rw [← R.adj_jMR.unit.naturality g₁, ← R.adj_jMR.unit.naturality g₂]
    dsimp only [compFunctor]
    rw [hjm]
  lift_XZ := fun {x₁ x₂} h₁ h₂ f =>
    A.toCat.comp (R.adj_jLM.counit.app x₂)
      (A.toCat.comp (R.jL.map (R.A''.toCat.comp (R.adj_jMR.counit.app (R.jM.obj x₂)) (R.jM.map f)))
        (isIso_inv (counit_iso_on_essIm_left R.adj_jLM R.jL_ff h₁)))
  lift_XZ_comp := fun {x₁ x₂} h₁ h₂ f => by
    have hisoX := counit_iso_on_essIm_left R.adj_jLM R.jL_ff h₁
    have hinv : R.A''.toCat.comp (R.jM.map (R.adj_jMR.unit.app x₂))
        (R.adj_jMR.counit.app (R.jM.obj x₂)) = R.A''.toCat.id (R.jM.obj (R.jR.obj (R.jM.obj x₂))) := by
      apply isIso_cancel_left (counit_iso_of_right_ff R.adj_jMR R.jR_ff (R.jM.obj x₂))
      rw [← R.A''.toCat.assoc, R.adj_jMR.left_triangle x₂, R.A''.toCat.id_comp, R.A''.toCat.comp_id]
    rw [← A.toCat.assoc, ← A.toCat.assoc, R.adj_jLM.counit.naturality (R.adj_jMR.unit.app x₂)]
    dsimp only [compFunctor]
    rw [A.toCat.assoc (R.adj_jLM.counit.app _), ← R.jL.map_comp, ← R.A''.toCat.assoc, hinv,
      R.A''.toCat.id_comp]
    have hnatf := R.adj_jLM.counit.naturality f
    dsimp only [compFunctor] at hnatf
    rw [← hnatf, A.toCat.assoc, isIso_inv_right hisoX, A.toCat.comp_id]
  lift_XZ_uniq := fun {x₁ x₂} h₁ h₂ g₁ g₂ h => by
    have hisoX := counit_iso_on_essIm_left R.adj_jLM R.jL_ff h₁
    have hjm : R.jM.map g₁ = R.jM.map g₂ := by
      apply isIso_cancel_left (recol_jM_unit_iso R x₂)
      rw [← R.jM.map_comp, ← R.jM.map_comp, h]
    apply isIso_cancel_right hisoX
    rw [R.adj_jLM.counit.naturality g₁, R.adj_jLM.counit.naturality g₂]
    dsimp only [compFunctor]
    rw [hjm]

/-! ### Part 3: From a TTF triple to a recollement -/

private abbrev fullSubCat (A : PointedCat) (P : A.toCat.Obj → Prop) (h0 : P A.zeroObj) :
    PointedCat where
  toCat :=
    { Obj := { x : A.toCat.Obj // P x }
      Hom := fun x y => A.toCat.Hom x.1 y.1
      id := fun x => A.toCat.id x.1
      comp := fun g f => A.toCat.comp g f
      id_comp := fun f => A.toCat.id_comp f
      comp_id := fun f => A.toCat.comp_id f
      assoc := fun h g f => A.toCat.assoc h g f }
  zeroObj := ⟨A.zeroObj, h0⟩
  toZero := fun x => A.toZero x.1
  fromZero := fun x => A.fromZero x.1
  toZero_uniq := fun f => A.toZero_uniq f
  fromZero_uniq := fun f => A.fromZero_uniq f

private theorem ttf_zero_mem_Y {A : PointedCat} (T : TTFTriple A) : T.Y A.zeroObj :=
  (T.Y_eq_rightOrth_X A.zeroObj).mpr fun _ _ f =>
    isZeroObj_hom_eq_zero_right (isZeroObj_zeroObj A) f

private theorem ttf_zero_mem_X {A : PointedCat} (T : TTFTriple A) : T.X A.zeroObj :=
  (T.X_eq_leftOrth_Y A.zeroObj).mpr fun _ _ f =>
    isZeroObj_hom_eq_zero_left (isZeroObj_zeroObj A) f

private def ttfToRecol {A : PointedCat} (T : TTFTriple A) : Recollement A :=
  let A' := fullSubCat A T.Y (ttf_zero_mem_Y T)
  let A'' := fullSubCat A T.X (ttf_zero_mem_X T)
  let iM : Functor A'.toCat A.toCat :=
    { obj := fun y => y.1
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let iL : Functor A.toCat A'.toCat :=
    { obj := fun a => ⟨T.rY a, T.rY_mem a⟩
      map := fun {a b} f => T.lift_rY (T.rY_mem b) (A.toCat.comp (T.ηY b) f)
      map_id := fun a => T.lift_rY_uniq (T.rY_mem a) _ _ (by
        rw [T.lift_rY_comp, A.toCat.comp_id, A.toCat.id_comp])
      map_comp := fun {a b c} g f => T.lift_rY_uniq (T.rY_mem c) _ _ (by
        rw [T.lift_rY_comp, A.toCat.assoc, T.lift_rY_comp, ← A.toCat.assoc,
          ← A.toCat.assoc, T.lift_rY_comp]) }
  let iR : Functor A.toCat A'.toCat :=
    { obj := fun a => ⟨T.cY a, T.cY_mem a⟩
      map := fun {a b} f => T.lift_cY (T.cY_mem a) (A.toCat.comp f (T.εY a))
      map_id := fun a => T.lift_cY_uniq (T.cY_mem a) _ _ (by
        rw [T.lift_cY_comp, A.toCat.id_comp, A.toCat.comp_id])
      map_comp := fun {a b c} g f => T.lift_cY_uniq (T.cY_mem a) _ _ (by
        rw [T.lift_cY_comp, ← A.toCat.assoc, T.lift_cY_comp, A.toCat.assoc,
          A.toCat.assoc, T.lift_cY_comp]) }
  let jL : Functor A''.toCat A.toCat :=
    { obj := fun x => x.1
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let jM : Functor A.toCat A''.toCat :=
    { obj := fun a => ⟨T.cX a, T.cX_mem a⟩
      map := fun {a b} f => T.lift_cX (T.cX_mem a) (A.toCat.comp f (T.εX a))
      map_id := fun a => T.lift_cX_uniq (T.cX_mem a) _ _ (by
        rw [T.lift_cX_comp, A.toCat.id_comp, A.toCat.comp_id])
      map_comp := fun {a b c} g f => T.lift_cX_uniq (T.cX_mem a) _ _ (by
        rw [T.lift_cX_comp, ← A.toCat.assoc, T.lift_cX_comp, A.toCat.assoc,
          A.toCat.assoc, T.lift_cX_comp]) }
  let jR : Functor A''.toCat A.toCat :=
    { obj := fun x => T.rZ x.1
      map := fun {x₁ x₂} f => T.lift_rZ (T.rZ_mem x₂.1) (A.toCat.comp (T.ηZ x₂.1) f)
      map_id := fun x => T.lift_rZ_uniq (T.rZ_mem x.1) _ _ (by
        rw [T.lift_rZ_comp, A.toCat.comp_id, A.toCat.id_comp])
      map_comp := fun {x₁ x₂ x₃} g f => T.lift_rZ_uniq (T.rZ_mem x₃.1) _ _ (by
        rw [T.lift_rZ_comp, A.toCat.assoc, T.lift_rZ_comp, ← A.toCat.assoc,
          ← A.toCat.assoc, T.lift_rZ_comp]) }
  { A' := A'
    A'' := A''
    iL := iL
    iM := iM
    iR := iR
    jL := jL
    jM := jM
    jR := jR
    adj_iLM :=
      { unit :=
          { app := T.ηY
            naturality := fun f => T.lift_rY_comp (T.rY_mem _) _ }
        counit :=
          { app := fun y => T.lift_rY y.2 (A.toCat.id y.1)
            naturality := fun {y₁ y₂} f => T.lift_rY_uniq y₂.2 _ _ (by
              change A.toCat.comp (A.toCat.comp f (T.lift_rY y₁.2 (A.toCat.id y₁.1))) (T.ηY y₁.1) =
                A.toCat.comp (A.toCat.comp (T.lift_rY y₂.2 (A.toCat.id y₂.1))
                  (T.lift_rY (T.rY_mem y₂.1) (A.toCat.comp (T.ηY y₂.1) f))) (T.ηY y₁.1)
              rw [A.toCat.assoc, T.lift_rY_comp, A.toCat.comp_id,
                A.toCat.assoc, T.lift_rY_comp, ← A.toCat.assoc, T.lift_rY_comp, A.toCat.id_comp]) }
        left_triangle := fun a => T.lift_rY_uniq (T.rY_mem a) _ _ (by
          change A.toCat.comp (A.toCat.comp (T.lift_rY (T.rY_mem a) (A.toCat.id (T.rY a)))
              (T.lift_rY (T.rY_mem (T.rY a)) (A.toCat.comp (T.ηY (T.rY a)) (T.ηY a)))) (T.ηY a) =
            A.toCat.comp (A.toCat.id (T.rY a)) (T.ηY a)
          rw [A.toCat.assoc, T.lift_rY_comp, ← A.toCat.assoc, T.lift_rY_comp,
            A.toCat.id_comp])
        right_triangle := fun y => T.lift_rY_comp y.2 (A.toCat.id y.1) }
    adj_iMR :=
      { unit :=
          { app := fun y => T.lift_cY y.2 (A.toCat.id y.1)
            naturality := fun {y₁ y₂} f => T.lift_cY_uniq y₁.2 _ _ (by
              change A.toCat.comp (T.εY y₂.1) (A.toCat.comp
                  (T.lift_cY (T.cY_mem y₁.1) (A.toCat.comp f (T.εY y₁.1)))
                  (T.lift_cY y₁.2 (A.toCat.id y₁.1))) =
                A.toCat.comp (T.εY y₂.1) (A.toCat.comp (T.lift_cY y₂.2 (A.toCat.id y₂.1)) f)
              rw [← A.toCat.assoc, T.lift_cY_comp, A.toCat.assoc, T.lift_cY_comp, A.toCat.comp_id,
                ← A.toCat.assoc, T.lift_cY_comp, A.toCat.id_comp]) }
        counit :=
          { app := T.εY
            naturality := fun f => (T.lift_cY_comp (T.cY_mem _) _).symm }
        left_triangle := fun y => T.lift_cY_comp y.2 (A.toCat.id y.1)
        right_triangle := fun a => T.lift_cY_uniq (T.cY_mem a) _ _ (by
          change A.toCat.comp (T.εY a) (A.toCat.comp
              (T.lift_cY (T.cY_mem (T.cY a)) (A.toCat.comp (T.εY a) (T.εY (T.cY a))))
              (T.lift_cY (T.cY_mem a) (A.toCat.id (T.cY a)))) =
            A.toCat.comp (T.εY a) (A.toCat.id (T.cY a))
          rw [← A.toCat.assoc, T.lift_cY_comp, A.toCat.assoc, T.lift_cY_comp, A.toCat.comp_id]) }
    adj_jLM :=
      { unit :=
          { app := fun x => T.lift_cX x.2 (A.toCat.id x.1)
            naturality := fun {x₁ x₂} f => T.lift_cX_uniq x₁.2 _ _ (by
              change A.toCat.comp (T.εX x₂.1) (A.toCat.comp
                  (T.lift_cX (T.cX_mem x₁.1) (A.toCat.comp f (T.εX x₁.1)))
                  (T.lift_cX x₁.2 (A.toCat.id x₁.1))) =
                A.toCat.comp (T.εX x₂.1) (A.toCat.comp (T.lift_cX x₂.2 (A.toCat.id x₂.1)) f)
              rw [← A.toCat.assoc, T.lift_cX_comp, A.toCat.assoc, T.lift_cX_comp, A.toCat.comp_id,
                ← A.toCat.assoc, T.lift_cX_comp, A.toCat.id_comp]) }
        counit :=
          { app := T.εX
            naturality := fun f => (T.lift_cX_comp (T.cX_mem _) _).symm }
        left_triangle := fun x => T.lift_cX_comp x.2 (A.toCat.id x.1)
        right_triangle := fun a => T.lift_cX_uniq (T.cX_mem a) _ _ (by
          change A.toCat.comp (T.εX a) (A.toCat.comp
              (T.lift_cX (T.cX_mem (T.cX a)) (A.toCat.comp (T.εX a) (T.εX (T.cX a))))
              (T.lift_cX (T.cX_mem a) (A.toCat.id (T.cX a)))) =
            A.toCat.comp (T.εX a) (A.toCat.id (T.cX a))
          rw [← A.toCat.assoc, T.lift_cX_comp, A.toCat.assoc, T.lift_cX_comp, A.toCat.comp_id]) }
    adj_jMR :=
      { unit :=
          { app := fun a => T.ext_X (T.rZ_mem (T.cX a)) (T.ηZ (T.cX a))
            naturality := fun {a b} f => T.ext_X_uniq (T.rZ_mem (T.cX b)) _ _ (by
              change A.toCat.comp (A.toCat.comp
                  (T.lift_rZ (T.rZ_mem (T.cX b)) (A.toCat.comp (T.ηZ (T.cX b))
                    (T.lift_cX (T.cX_mem a) (A.toCat.comp f (T.εX a)))))
                  (T.ext_X (T.rZ_mem (T.cX a)) (T.ηZ (T.cX a)))) (T.εX a) =
                A.toCat.comp (A.toCat.comp (T.ext_X (T.rZ_mem (T.cX b)) (T.ηZ (T.cX b))) f) (T.εX a)
              rw [A.toCat.assoc, T.ext_X_comp, T.lift_rZ_comp,
                A.toCat.assoc, ← T.lift_cX_comp (T.cX_mem a) (A.toCat.comp f (T.εX a)),
                ← A.toCat.assoc, T.ext_X_comp, T.lift_cX_comp]) }
        counit :=
          { app := fun x => T.lift_XZ (T.cX_mem (T.rZ x.1)) x.2 (T.εX (T.rZ x.1))
            naturality := fun {x₁ x₂} f => T.lift_XZ_uniq (T.cX_mem (T.rZ x₁.1)) x₂.2 _ _ (by
              change A.toCat.comp (T.ηZ x₂.1) (A.toCat.comp f
                  (T.lift_XZ (T.cX_mem (T.rZ x₁.1)) x₁.2 (T.εX (T.rZ x₁.1)))) =
                A.toCat.comp (T.ηZ x₂.1) (A.toCat.comp
                  (T.lift_XZ (T.cX_mem (T.rZ x₂.1)) x₂.2 (T.εX (T.rZ x₂.1)))
                  (T.lift_cX (T.cX_mem (T.rZ x₁.1))
                    (A.toCat.comp (T.lift_rZ (T.rZ_mem x₂.1) (A.toCat.comp (T.ηZ x₂.1) f))
                      (T.εX (T.rZ x₁.1)))))
              rw [← A.toCat.assoc (T.ηZ x₂.1) (T.lift_XZ _ _ _), T.lift_XZ_comp, T.lift_cX_comp,
                ← A.toCat.assoc (T.ηZ x₂.1) f,
                ← T.lift_rZ_comp (T.rZ_mem x₂.1) (A.toCat.comp (T.ηZ x₂.1) f),
                A.toCat.assoc, T.lift_XZ_comp, T.lift_rZ_comp]) }
        left_triangle := fun a => T.lift_XZ_uniq (T.cX_mem a) (T.cX_mem a) _ _ (by
          change A.toCat.comp (T.ηZ (T.cX a)) (A.toCat.comp
              (T.lift_XZ (T.cX_mem (T.rZ (T.cX a))) (T.cX_mem a) (T.εX (T.rZ (T.cX a))))
              (T.lift_cX (T.cX_mem a)
                (A.toCat.comp (T.ext_X (T.rZ_mem (T.cX a)) (T.ηZ (T.cX a))) (T.εX a)))) =
            A.toCat.comp (T.ηZ (T.cX a)) (A.toCat.id (T.cX a))
          rw [← A.toCat.assoc, T.lift_XZ_comp, T.lift_cX_comp, T.ext_X_comp, A.toCat.comp_id])
        right_triangle := fun x => T.ext_X_uniq (T.rZ_mem x.1) _ _ (by
          change A.toCat.comp (A.toCat.comp
              (T.lift_rZ (T.rZ_mem x.1) (A.toCat.comp (T.ηZ x.1)
                (T.lift_XZ (T.cX_mem (T.rZ x.1)) x.2 (T.εX (T.rZ x.1)))))
              (T.ext_X (T.rZ_mem (T.cX (T.rZ x.1))) (T.ηZ (T.cX (T.rZ x.1))))) (T.εX (T.rZ x.1)) =
            A.toCat.comp (A.toCat.id (T.rZ x.1)) (T.εX (T.rZ x.1))
          rw [A.toCat.assoc, T.ext_X_comp, T.lift_rZ_comp, T.lift_XZ_comp, A.toCat.id_comp]) }
    iM_ff := fun _ _ => Function.bijective_id
    jL_ff := fun _ _ => Function.bijective_id
    jR_ff := fun x₁ x₂ => by
      constructor
      · intro f g h
        apply T.lift_XZ_uniq x₁.2 x₂.2
        have h' := congrArg (fun k => A.toCat.comp k (T.ηZ x₁.1)) h
        change A.toCat.comp (T.lift_rZ (T.rZ_mem x₂.1) (A.toCat.comp (T.ηZ x₂.1) f)) (T.ηZ x₁.1) =
          A.toCat.comp (T.lift_rZ (T.rZ_mem x₂.1) (A.toCat.comp (T.ηZ x₂.1) g)) (T.ηZ x₁.1) at h'
        rw [T.lift_rZ_comp, T.lift_rZ_comp] at h'
        exact h'
      · intro h
        refine ⟨T.lift_XZ x₁.2 x₂.2 (A.toCat.comp h (T.ηZ x₁.1)), ?_⟩
        apply T.lift_rZ_uniq (T.rZ_mem x₂.1)
        change A.toCat.comp (T.lift_rZ (T.rZ_mem x₂.1) (A.toCat.comp (T.ηZ x₂.1)
            (T.lift_XZ x₁.2 x₂.2 (A.toCat.comp h (T.ηZ x₁.1))))) (T.ηZ x₁.1) =
          A.toCat.comp h (T.ηZ x₁.1)
        rw [T.lift_rZ_comp, T.lift_XZ_comp]
    ker_jM_eq_essIm_iM := fun a => by
      constructor
      · intro hzero
        have hYa : T.Y a := by
          apply (T.Y_eq_rightOrth_X a).mpr
          intro x hx f
          have h1 : T.lift_cX hx f = zeroHom A x (T.cX a) :=
            isZeroObj_hom_eq_zero_right (A := A'') (X := ⟨x, hx⟩) (Y := ⟨T.cX a, T.cX_mem a⟩) hzero
              (T.lift_cX hx f)
          rw [← T.lift_cX_comp hx f, h1, zeroHom_comp]
        exact ⟨⟨a, hYa⟩, areIso_refl a⟩
      · rintro ⟨y, hya⟩
        have hYa : T.Y a := T.Y_replete (areIso_symm hya) y.2
        apply isZeroObj_of_forall_hom_zero_right (A := A'')
        intro x f
        apply T.lift_cX_uniq x.2
        have h1 := (T.Y_eq_rightOrth_X a).mp hYa x.1 x.2 (A.toCat.comp (T.εX a) f)
        have h2 := (T.Y_eq_rightOrth_X a).mp hYa x.1 x.2 (A.toCat.comp (T.εX a) (zeroHom A x.1 (T.cX a)))
        exact h1.trans h2.symm
    counit_j_iso_of_iL_zero := fun a hzero => by
      have hXa : T.X a := by
        apply (T.X_eq_leftOrth_Y a).mpr
        intro y hy f
        have h1 : T.lift_rY hy f = zeroHom A (T.rY a) y :=
          isZeroObj_hom_eq_zero_left (A := A') (X := ⟨T.rY a, T.rY_mem a⟩) (Y := ⟨y, hy⟩) hzero
            (T.lift_rY hy f)
        rw [← T.lift_rY_comp hy f, h1, comp_zeroHom]
      refine ⟨T.lift_cX hXa (A.toCat.id a), ?_, T.lift_cX_comp hXa (A.toCat.id a)⟩
      apply T.lift_cX_uniq (T.cX_mem a)
      rw [← A.toCat.assoc, T.lift_cX_comp, A.toCat.id_comp, A.toCat.comp_id]
    unit_j_iso_of_iR_zero := fun a hzero => by
      have hZa : T.Z a := by
        apply (T.Z_eq_rightOrth_Y a).mpr
        intro y hy f
        have h1 : T.lift_cY hy f = zeroHom A y (T.cY a) :=
          isZeroObj_hom_eq_zero_right (A := A') (X := ⟨y, hy⟩) (Y := ⟨T.cY a, T.cY_mem a⟩) hzero
            (T.lift_cY hy f)
        rw [← T.lift_cY_comp hy f, h1, zeroHom_comp]
      refine ⟨T.lift_rZ hZa (T.εX a), ?_, ?_⟩
      · apply T.ext_X_uniq hZa
        change A.toCat.comp (A.toCat.comp (T.lift_rZ hZa (T.εX a))
            (T.ext_X (T.rZ_mem (T.cX a)) (T.ηZ (T.cX a)))) (T.εX a) =
          A.toCat.comp (A.toCat.id a) (T.εX a)
        rw [A.toCat.assoc, T.ext_X_comp, T.lift_rZ_comp, A.toCat.id_comp]
      · apply T.lift_rZ_uniq (T.rZ_mem (T.cX a))
        change A.toCat.comp (A.toCat.comp (T.ext_X (T.rZ_mem (T.cX a)) (T.ηZ (T.cX a)))
            (T.lift_rZ hZa (T.εX a))) (T.ηZ (T.cX a)) =
          A.toCat.comp (A.toCat.id (T.rZ (T.cX a))) (T.ηZ (T.cX a))
        rw [A.toCat.assoc, T.lift_rZ_comp, T.ext_X_comp, A.toCat.id_comp] }

/-! ### Part 4: Equivalence of categories `RecolCat A ≃ TTFCat A` -/

private theorem recolHom_subsingleton {A : PointedCat} {R₁ R₂ : Recollement A}
    (q₁ q₂ : RecolHom R₁ R₂) : q₁ = q₂ := by
  refine Quotient.inductionOn₂ q₁ q₂ fun m₁ m₂ => Quotient.sound fun C => ?_
  rcases m₁.hα C with ⟨a1i, h1l, h1r⟩
  rcases m₂.hα C with ⟨a2i, h2l, h2r⟩
  rcases (R₂.iM_ff (m₁.F.obj C) (m₂.F.obj C)).2 (A.toCat.comp (m₂.α.app C) a1i) with ⟨g, hg⟩
  rcases (R₂.iM_ff (m₂.F.obj C) (m₁.F.obj C)).2 (A.toCat.comp (m₁.α.app C) a2i) with ⟨gi, hgi⟩
  dsimp only at hg hgi
  refine ⟨g, gi, ?_, ?_, ?_⟩
  · apply (R₂.iM_ff (m₁.F.obj C) (m₁.F.obj C)).1
    dsimp only
    rw [R₂.iM.map_comp, R₂.iM.map_id, hgi, hg, A.toCat.assoc,
      ← A.toCat.assoc a2i (m₂.α.app C) a1i, h2l, A.toCat.id_comp, h1r]
  · apply (R₂.iM_ff (m₂.F.obj C) (m₂.F.obj C)).1
    dsimp only
    rw [R₂.iM.map_comp, R₂.iM.map_id, hg, hgi, A.toCat.assoc,
      ← A.toCat.assoc a1i (m₁.α.app C) a2i, h1l, A.toCat.id_comp, h2r]
  · rw [hg, A.toCat.assoc, h1l, A.toCat.comp_id]

private noncomputable def phiFunctor (A : PointedCat) : Functor (RecolCat A) (TTFCat A) where
  obj := recolToTTF
  map := fun {R₁ R₂} q =>
    ⟨Quotient.liftOn q
      (fun m => fun x hx => by
        rcases hx with ⟨C, hC⟩
        exact ⟨m.F.obj C, areIso_trans hC ⟨m.α.app C, m.hα C⟩⟩)
      (fun _ _ _ => rfl)⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def psiFunctor (A : PointedCat) : Functor (TTFCat A) (RecolCat A) where
  obj := ttfToRecol
  map := fun {T₁ T₂} h =>
    Quotient.mk (preRecolMorSetoid (ttfToRecol T₁) (ttfToRecol T₂))
      { F :=
          { obj := fun y => ⟨y.1, h.down y.1 y.2⟩
            map := fun f => f
            map_id := fun _ => rfl
            map_comp := fun _ _ => rfl }
        α :=
          { app := fun y => A.toCat.id y.1
            naturality := fun f => (A.toCat.comp_id f).trans (A.toCat.id_comp f).symm }
        hα := fun y => isIso_id y.1 }
  map_id := fun _ => recolHom_subsingleton _ _
  map_comp := fun _ _ => recolHom_subsingleton _ _

private noncomputable def recolTTFEq (A : PointedCat) : CatEquiv (RecolCat A) (TTFCat A) where
  toFun := phiFunctor A
  invFun := psiFunctor A
  unitIso :=
    { hom :=
        { app := fun R =>
            Quotient.mk (preRecolMorSetoid R (ttfToRecol (recolToTTF R)))
              { F :=
                  { obj := fun C => ⟨R.iM.obj C, ⟨C, areIso_refl _⟩⟩
                    map := fun f => R.iM.map f
                    map_id := fun C => R.iM.map_id C
                    map_comp := fun g f => R.iM.map_comp g f }
                α :=
                  { app := fun C => A.toCat.id (R.iM.obj C)
                    naturality := fun f => by
                      change A.toCat.comp (R.iM.map f) (A.toCat.id _) =
                        A.toCat.comp (A.toCat.id _) (R.iM.map f)
                      rw [A.toCat.comp_id, A.toCat.id_comp] }
                hα := fun C => isIso_id (R.iM.obj C) }
          naturality := fun _ => recolHom_subsingleton _ _ }
      inv :=
        { app := fun R =>
            Quotient.mk (preRecolMorSetoid (ttfToRecol (recolToTTF R)) R)
              { F :=
                  { obj := fun y => R.iL.obj y.1
                    map := fun f => R.iL.map f
                    map_id := fun y => R.iL.map_id y.1
                    map_comp := fun g f => R.iL.map_comp g f }
                α :=
                  { app := fun y => R.adj_iLM.unit.app y.1
                    naturality := fun f => R.adj_iLM.unit.naturality f }
                hα := fun y => unit_iso_on_essIm_right R.adj_iLM R.iM_ff y.2 }
          naturality := fun _ => recolHom_subsingleton _ _ }
      hom_inv := fun _ => recolHom_subsingleton _ _
      inv_hom := fun _ => recolHom_subsingleton _ _ }
  counitIso :=
    { hom :=
        { app := fun T => ⟨fun x hx => by
            rcases hx with ⟨y, hy⟩
            exact T.Y_replete (areIso_symm hy) y.2⟩
          naturality := fun _ => rfl }
      inv :=
        { app := fun T => ⟨fun x hx => ⟨⟨x, hx⟩, areIso_refl x⟩⟩
          naturality := fun _ => rfl }
      hom_inv := fun _ => rfl
      inv_hom := fun _ => rfl }

/-! ### Part 5: Non-degeneracy witness with two incomparable non-trivial TTF triples -/

private def BPHom (p q : Bool × Bool) : Type :=
  { v : Bool × Bool //
    (v.1 = true → p.1 = true ∧ q.1 = true) ∧
    (v.2 = true → p.2 = true ∧ q.2 = true) }

private theorem bpHom_fst_false {p q : Bool × Bool} (f : BPHom p q)
    (h : p.1 = false ∨ q.1 = false) : f.1.1 = false := by
  rcases f with ⟨⟨f1, f2⟩, ⟨hf1, _⟩⟩
  cases f1
  · rfl
  · rcases h with h | h
    · exact False.elim (Bool.noConfusion (h.symm.trans (hf1 rfl).1))
    · exact False.elim (Bool.noConfusion (h.symm.trans (hf1 rfl).2))

private theorem bpHom_snd_false {p q : Bool × Bool} (f : BPHom p q)
    (h : p.2 = false ∨ q.2 = false) : f.1.2 = false := by
  rcases f with ⟨⟨f1, f2⟩, ⟨_, hf2⟩⟩
  cases f2
  · rfl
  · rcases h with h | h
    · exact False.elim (Bool.noConfusion (h.symm.trans (hf2 rfl).1))
    · exact False.elim (Bool.noConfusion (h.symm.trans (hf2 rfl).2))

private theorem bp_and_self_left {x a : Bool} (hx : x = true → a = true) : (a && x) = x := by
  cases x <;> cases a <;> simp_all

private theorem bp_and_self_right {x a : Bool} (hx : x = true → a = true) : (x && a) = x := by
  cases x <;> cases a <;> simp_all

private theorem bp_and_cancel_left {x y a : Bool}
    (hx : x = true → a = true) (hy : y = true → a = true)
    (h : (a && x) = (a && y)) : x = y := by
  rw [bp_and_self_left hx, bp_and_self_left hy] at h
  exact h

private theorem bp_and_cancel_right {x y a : Bool}
    (hx : x = true → a = true) (hy : y = true → a = true)
    (h : (x && a) = (y && a)) : x = y := by
  rw [bp_and_self_right hx, bp_and_self_right hy] at h
  exact h

private def boolProdCat : PointedCat where
  toCat :=
    { Obj := Bool × Bool
      Hom := BPHom
      id := fun p => ⟨p, ⟨fun h => ⟨h, h⟩, fun h => ⟨h, h⟩⟩⟩
      comp := fun g f =>
        ⟨(g.1.1 && f.1.1, g.1.2 && f.1.2),
          ⟨fun h => by
            rcases f with ⟨⟨f1, f2⟩, ⟨hf1, _⟩⟩
            rcases g with ⟨⟨g1, g2⟩, ⟨hg1, _⟩⟩
            cases g1 <;> cases f1 <;> simp_all,
           fun h => by
            rcases f with ⟨⟨f1, f2⟩, ⟨_, hf2⟩⟩
            rcases g with ⟨⟨g1, g2⟩, ⟨_, hg2⟩⟩
            cases g2 <;> cases f2 <;> simp_all⟩⟩
      id_comp := fun f =>
        Subtype.ext (Prod.ext
          (bp_and_self_left (fun h => (f.2.1 h).2))
          (bp_and_self_left (fun h => (f.2.2 h).2)))
      comp_id := fun f =>
        Subtype.ext (Prod.ext
          (bp_and_self_right (fun h => (f.2.1 h).1))
          (bp_and_self_right (fun h => (f.2.2 h).1)))
      assoc := fun h g f =>
        Subtype.ext (Prod.ext (Bool.and_assoc _ _ _) (Bool.and_assoc _ _ _)) }
  zeroObj := (false, false)
  toZero := fun _ => ⟨(false, false), ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩⟩
  fromZero := fun _ => ⟨(false, false), ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩⟩
  toZero_uniq := fun f =>
    Subtype.ext (Prod.ext (bpHom_fst_false f (Or.inr rfl)) (bpHom_snd_false f (Or.inr rfl)))
  fromZero_uniq := fun f =>
    Subtype.ext (Prod.ext (bpHom_fst_false f (Or.inl rfl)) (bpHom_snd_false f (Or.inl rfl)))

private theorem bp_areIso_eq {p q : Bool × Bool} (h : AreIso boolProdCat.toCat p q) : p = q := by
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  rcases h with ⟨⟨⟨f1, f2⟩, ⟨hf1, hf2⟩⟩, ⟨⟨g1, g2⟩, ⟨hg1, hg2⟩⟩, h1, h2⟩
  have h1' := congrArg Subtype.val h1
  have h2' := congrArg Subtype.val h2
  have e1 : (g1 && f1) = p1 := congrArg Prod.fst h1'
  have e2 : (g2 && f2) = p2 := congrArg Prod.snd h1'
  have e3 : (f1 && g1) = q1 := congrArg Prod.fst h2'
  have e4 : (f2 && g2) = q2 := congrArg Prod.snd h2'
  apply Prod.ext
  · cases p1 <;> cases q1 <;> cases f1 <;> cases g1 <;> simp_all
  · cases p2 <;> cases q2 <;> cases f2 <;> cases g2 <;> simp_all

private def bpTTF1 : TTFTriple boolProdCat where
  X := fun p => p.1 = false
  Y := fun p => p.2 = false
  Z := fun p => p.1 = false
  X_replete := fun hab ha => by rw [← bp_areIso_eq hab]; exact ha
  Y_replete := fun hab ha => by rw [← bp_areIso_eq hab]; exact ha
  Z_replete := fun hab ha => by rw [← bp_areIso_eq hab]; exact ha
  X_eq_leftOrth_Y := fun p => by
    constructor
    · intro hp q hq f
      exact Subtype.ext (Prod.ext (bpHom_fst_false f (Or.inl hp)) (bpHom_snd_false f (Or.inr hq)))
    · intro h
      have hid := h (p.1, false) rfl ⟨(p.1, false), ⟨fun hx => ⟨hx, hx⟩, fun hx => Bool.noConfusion hx⟩⟩
      exact congrArg (fun x => x.1.1) hid
  Y_eq_rightOrth_X := fun q => by
    constructor
    · intro hq p hp f
      exact Subtype.ext (Prod.ext (bpHom_fst_false f (Or.inl hp)) (bpHom_snd_false f (Or.inr hq)))
    · intro h
      have hid := h (false, q.2) rfl ⟨(false, q.2), ⟨fun hx => Bool.noConfusion hx, fun hx => ⟨hx, hx⟩⟩⟩
      exact congrArg (fun x => x.1.2) hid
  Y_eq_leftOrth_Z := fun p => by
    constructor
    · intro hp q hq f
      exact Subtype.ext (Prod.ext (bpHom_fst_false f (Or.inr hq)) (bpHom_snd_false f (Or.inl hp)))
    · intro h
      have hid := h (false, p.2) rfl ⟨(false, p.2), ⟨fun hx => Bool.noConfusion hx, fun hx => ⟨hx, hx⟩⟩⟩
      exact congrArg (fun x => x.1.2) hid
  Z_eq_rightOrth_Y := fun q => by
    constructor
    · intro hq p hp f
      exact Subtype.ext (Prod.ext (bpHom_fst_false f (Or.inr hq)) (bpHom_snd_false f (Or.inl hp)))
    · intro h
      have hid := h (q.1, false) rfl ⟨(q.1, false), ⟨fun hx => ⟨hx, hx⟩, fun hx => Bool.noConfusion hx⟩⟩
      exact congrArg (fun x => x.1.1) hid
  rY := fun p => (p.1, false)
  rY_mem := fun _ => rfl
  ηY := fun p => ⟨(p.1, false), ⟨fun hx => ⟨hx, hx⟩, fun hx => Bool.noConfusion hx⟩⟩
  lift_rY := fun _ f => ⟨(f.1.1, false), ⟨f.2.1, fun hx => Bool.noConfusion hx⟩⟩
  lift_rY_comp := fun hb f =>
    Subtype.ext (Prod.ext
      (bp_and_self_right (fun h => (f.2.1 h).1))
      (bpHom_snd_false f (Or.inr hb)).symm)
  lift_rY_uniq := fun hb g₁ g₂ h =>
    Subtype.ext (Prod.ext
      (bp_and_cancel_right (fun hx => (g₁.2.1 hx).1) (fun hx => (g₂.2.1 hx).1)
        (congrArg (fun x => x.1.1) h))
      ((bpHom_snd_false g₁ (Or.inr hb)).trans (bpHom_snd_false g₂ (Or.inr hb)).symm))
  cY := fun p => (p.1, false)
  cY_mem := fun _ => rfl
  εY := fun p => ⟨(p.1, false), ⟨fun hx => ⟨hx, hx⟩, fun hx => Bool.noConfusion hx⟩⟩
  lift_cY := fun _ f => ⟨(f.1.1, false), ⟨f.2.1, fun hx => Bool.noConfusion hx⟩⟩
  lift_cY_comp := fun ha f =>
    Subtype.ext (Prod.ext
      (bp_and_self_left (fun h => (f.2.1 h).2))
      (bpHom_snd_false f (Or.inl ha)).symm)
  lift_cY_uniq := fun ha g₁ g₂ h =>
    Subtype.ext (Prod.ext
      (bp_and_cancel_left (fun hx => (g₁.2.1 hx).2) (fun hx => (g₂.2.1 hx).2)
        (congrArg (fun x => x.1.1) h))
      ((bpHom_snd_false g₁ (Or.inl ha)).trans (bpHom_snd_false g₂ (Or.inl ha)).symm))
  cX := fun p => (false, p.2)
  cX_mem := fun _ => rfl
  εX := fun p => ⟨(false, p.2), ⟨fun hx => Bool.noConfusion hx, fun hx => ⟨hx, hx⟩⟩⟩
  lift_cX := fun _ f => ⟨(false, f.1.2), ⟨fun hx => Bool.noConfusion hx, f.2.2⟩⟩
  lift_cX_comp := fun ha f =>
    Subtype.ext (Prod.ext
      (bpHom_fst_false f (Or.inl ha)).symm
      (bp_and_self_left (fun h => (f.2.2 h).2)))
  lift_cX_uniq := fun ha g₁ g₂ h =>
    Subtype.ext (Prod.ext
      ((bpHom_fst_false g₁ (Or.inl ha)).trans (bpHom_fst_false g₂ (Or.inl ha)).symm)
      (bp_and_cancel_left (fun hx => (g₁.2.2 hx).2) (fun hx => (g₂.2.2 hx).2)
        (congrArg (fun x => x.1.2) h)))
  rZ := fun p => (false, p.2)
  rZ_mem := fun _ => rfl
  ηZ := fun p => ⟨(false, p.2), ⟨fun hx => Bool.noConfusion hx, fun hx => ⟨hx, hx⟩⟩⟩
  lift_rZ := fun _ f => ⟨(false, f.1.2), ⟨fun hx => Bool.noConfusion hx, f.2.2⟩⟩
  lift_rZ_comp := fun hb f =>
    Subtype.ext (Prod.ext
      (bpHom_fst_false f (Or.inr hb)).symm
      (bp_and_self_right (fun h => (f.2.2 h).1)))
  lift_rZ_uniq := fun hb g₁ g₂ h =>
    Subtype.ext (Prod.ext
      ((bpHom_fst_false g₁ (Or.inr hb)).trans (bpHom_fst_false g₂ (Or.inr hb)).symm)
      (bp_and_cancel_right (fun hx => (g₁.2.2 hx).1) (fun hx => (g₂.2.2 hx).1)
        (congrArg (fun x => x.1.2) h)))
  ext_X := fun _ f => ⟨(false, f.1.2), ⟨fun hx => Bool.noConfusion hx, f.2.2⟩⟩
  ext_X_comp := fun hz f =>
    Subtype.ext (Prod.ext
      (bpHom_fst_false f (Or.inr hz)).symm
      (bp_and_self_right (fun h => (f.2.2 h).1)))
  ext_X_uniq := fun hz g₁ g₂ h =>
    Subtype.ext (Prod.ext
      ((bpHom_fst_false g₁ (Or.inr hz)).trans (bpHom_fst_false g₂ (Or.inr hz)).symm)
      (bp_and_cancel_right (fun hx => (g₁.2.2 hx).1) (fun hx => (g₂.2.2 hx).1)
        (congrArg (fun x => x.1.2) h)))
  lift_XZ := fun _ _ f => ⟨(false, f.1.2), ⟨fun hx => Bool.noConfusion hx, f.2.2⟩⟩
  lift_XZ_comp := fun h₁ _ f =>
    Subtype.ext (Prod.ext
      (bpHom_fst_false f (Or.inl h₁)).symm
      (bp_and_self_left (fun h => (f.2.2 h).2)))
  lift_XZ_uniq := fun h₁ _ g₁ g₂ h =>
    Subtype.ext (Prod.ext
      ((bpHom_fst_false g₁ (Or.inl h₁)).trans (bpHom_fst_false g₂ (Or.inl h₁)).symm)
      (bp_and_cancel_left (fun hx => (g₁.2.2 hx).2) (fun hx => (g₂.2.2 hx).2)
        (congrArg (fun x => x.1.2) h)))

private def bpTTF2 : TTFTriple boolProdCat where
  X := fun p => p.2 = false
  Y := fun p => p.1 = false
  Z := fun p => p.2 = false
  X_replete := fun hab ha => by rw [← bp_areIso_eq hab]; exact ha
  Y_replete := fun hab ha => by rw [← bp_areIso_eq hab]; exact ha
  Z_replete := fun hab ha => by rw [← bp_areIso_eq hab]; exact ha
  X_eq_leftOrth_Y := bpTTF1.Y_eq_leftOrth_Z
  Y_eq_rightOrth_X := bpTTF1.Z_eq_rightOrth_Y
  Y_eq_leftOrth_Z := bpTTF1.X_eq_leftOrth_Y
  Z_eq_rightOrth_Y := bpTTF1.Y_eq_rightOrth_X
  rY := bpTTF1.rZ
  rY_mem := bpTTF1.rZ_mem
  ηY := bpTTF1.ηZ
  lift_rY := bpTTF1.lift_rZ
  lift_rY_comp := bpTTF1.lift_rZ_comp
  lift_rY_uniq := bpTTF1.lift_rZ_uniq
  cY := bpTTF1.cX
  cY_mem := bpTTF1.cX_mem
  εY := bpTTF1.εX
  lift_cY := bpTTF1.lift_cX
  lift_cY_comp := bpTTF1.lift_cX_comp
  lift_cY_uniq := bpTTF1.lift_cX_uniq
  cX := bpTTF1.cY
  cX_mem := bpTTF1.cY_mem
  εX := bpTTF1.εY
  lift_cX := bpTTF1.lift_cY
  lift_cX_comp := bpTTF1.lift_cY_comp
  lift_cX_uniq := bpTTF1.lift_cY_uniq
  rZ := bpTTF1.rY
  rZ_mem := bpTTF1.rY_mem
  ηZ := bpTTF1.ηY
  lift_rZ := bpTTF1.lift_rY
  lift_rZ_comp := bpTTF1.lift_rY_comp
  lift_rZ_uniq := bpTTF1.lift_rY_uniq
  ext_X := fun _ f => ⟨(f.1.1, false), ⟨f.2.1, fun hx => Bool.noConfusion hx⟩⟩
  ext_X_comp := fun hz f =>
    Subtype.ext (Prod.ext
      (bp_and_self_right (fun h => (f.2.1 h).1))
      (bpHom_snd_false f (Or.inr hz)).symm)
  ext_X_uniq := fun hz g₁ g₂ h =>
    Subtype.ext (Prod.ext
      (bp_and_cancel_right (fun hx => (g₁.2.1 hx).1) (fun hx => (g₂.2.1 hx).1)
        (congrArg (fun x => x.1.1) h))
      ((bpHom_snd_false g₁ (Or.inr hz)).trans (bpHom_snd_false g₂ (Or.inr hz)).symm))
  lift_XZ := fun _ _ f => ⟨(f.1.1, false), ⟨f.2.1, fun hx => Bool.noConfusion hx⟩⟩
  lift_XZ_comp := fun h₁ _ f =>
    Subtype.ext (Prod.ext
      (bp_and_self_left (fun h => (f.2.1 h).2))
      (bpHom_snd_false f (Or.inl h₁)).symm)
  lift_XZ_uniq := fun h₁ _ g₁ g₂ h =>
    Subtype.ext (Prod.ext
      (bp_and_cancel_left (fun hx => (g₁.2.1 hx).2) (fun hx => (g₂.2.1 hx).2)
        (congrArg (fun x => x.1.1) h))
      ((bpHom_snd_false g₁ (Or.inl h₁)).trans (bpHom_snd_false g₂ (Or.inl h₁)).symm))

private theorem main_proof :
    (∀ A : PointedCat,
      ∃ E : CatEquiv (RecolCat A) (TTFCat A),
        ∀ R : Recollement A,
          (E.toFun.obj R).X = essIm R.jL ∧
          (E.toFun.obj R).Y = essIm R.iM ∧
          (E.toFun.obj R).Z = essIm R.jR) ∧
    (∃ (A : PointedCat) (T₁ T₂ : TTFTriple A),
      (∃ x : A.toCat.Obj, T₁.Y x ∧ ¬ T₂.Y x) ∧
      (∃ x : A.toCat.Obj, T₂.Y x ∧ ¬ T₁.Y x) ∧
      (∃ x : A.toCat.Obj, T₁.X x ∧ ¬ IsZeroObj A x) ∧
      (∃ x : A.toCat.Obj, T₁.Y x ∧ ¬ IsZeroObj A x) ∧
      (∃ x : A.toCat.Obj, T₁.Z x ∧ ¬ IsZeroObj A x)) := by
  refine ⟨fun A => ⟨recolTTFEq A, fun _ => ⟨rfl, rfl, rfl⟩⟩,
    boolProdCat, bpTTF1, bpTTF2, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(true, false), rfl, fun h => Bool.noConfusion h⟩
  · exact ⟨(false, true), rfl, fun h => Bool.noConfusion h⟩
  · refine ⟨(false, true), rfl, fun h => ?_⟩
    have := bp_areIso_eq h
    exact Bool.noConfusion (congrArg Prod.snd this)
  · refine ⟨(true, false), rfl, fun h => ?_⟩
    have := bp_areIso_eq h
    exact Bool.noConfusion (congrArg Prod.fst this)
  · refine ⟨(false, true), rfl, fun h => ?_⟩
    have := bp_areIso_eq h
    exact Bool.noConfusion (congrArg Prod.snd this)

end OMA.P_mo_210705

theorem OMA.solution : type_of% @OMA.S_mo_210705.main :=
  OMA.P_mo_210705.main_proof
