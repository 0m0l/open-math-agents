import OMAStatements.S_mo_178744

namespace OMA.P_mo_178744

open OMA.S_mo_178744

universe u

/-! ### Part 0: Basic Helpers for `castHom` and `CatIso` -/

private lemma castHom_rfl (C : SmallCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) :
    castHom C rfl rfl f = f := rfl

private lemma castHom_trans (C : SmallCat.{u}) {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃) (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃) (f : C.Hom X₁ Y₁) :
    castHom C hX₂ hY₂ (castHom C hX₁ hY₁ f) = castHom C (hX₁.trans hX₂) (hY₁.trans hY₂) f := by
  cases hX₁; cases hX₂; cases hY₁; cases hY₂; rfl

private lemma castHom_id_comp (C : SmallCat.{u}) {X Y Z : C.Obj}
    (h : Y = Z) (f : C.Hom X Y) :
    C.comp (castHom C rfl h (C.id Y)) f = castHom C rfl h f := by
  cases h; exact C.id_comp f

private def catIso_id (C : SmallCat.{u}) (X : C.Obj) : CatIso C X X :=
  ⟨C.id X, C.id X, C.id_comp _, C.id_comp _⟩

private def catIso_symm {C : SmallCat.{u}} {X Y : C.Obj} (e : CatIso C X Y) : CatIso C Y X :=
  ⟨e.inv, e.hom, e.hom_inv, e.inv_hom⟩

private def catIso_comp {C : SmallCat.{u}} {X Y Z : C.Obj}
    (e₂ : CatIso C Y Z) (e₁ : CatIso C X Y) : CatIso C X Z :=
  ⟨C.comp e₂.hom e₁.hom, C.comp e₁.inv e₂.inv,
    by rw [C.comp_assoc, ← C.comp_assoc e₂.inv, e₂.inv_hom, C.id_comp, e₁.inv_hom],
    by rw [C.comp_assoc, ← C.comp_assoc e₁.hom, e₁.hom_inv, C.id_comp, e₂.hom_inv]⟩

private def catIso_cast (C : SmallCat.{u}) {X Y : C.Obj} (h : X = Y) : CatIso C X Y :=
  ⟨castHom C rfl h (C.id X), castHom C h rfl (C.id X),
    by cases h; exact C.id_comp _,
    by cases h; exact C.id_comp _⟩

private lemma catIso_cancel_left {C : SmallCat.{u}} {X Y Z : C.Obj}
    (e : CatIso C Y Z) {f g : C.Hom X Y} (h : C.comp e.hom f = C.comp e.hom g) : f = g := by
  calc
    f = C.comp (C.id Y) f := (C.id_comp f).symm
    _ = C.comp (C.comp e.inv e.hom) f := by rw [e.inv_hom]
    _ = C.comp e.inv (C.comp e.hom f) := C.comp_assoc _ _ _
    _ = C.comp e.inv (C.comp e.hom g) := by rw [h]
    _ = C.comp (C.comp e.inv e.hom) g := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.id Y) g := by rw [e.inv_hom]
    _ = g := C.id_comp g

private lemma catIso_cancel_right {C : SmallCat.{u}} {X Y Z : C.Obj}
    (e : CatIso C X Y) {f g : C.Hom Y Z} (h : C.comp f e.hom = C.comp g e.hom) : f = g := by
  calc
    f = C.comp f (C.id Y) := (C.comp_id f).symm
    _ = C.comp f (C.comp e.hom e.inv) := by rw [e.hom_inv]
    _ = C.comp (C.comp f e.hom) e.inv := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.comp g e.hom) e.inv := by rw [h]
    _ = C.comp g (C.comp e.hom e.inv) := C.comp_assoc _ _ _
    _ = C.comp g (C.id Y) := by rw [e.hom_inv]
    _ = g := C.comp_id g

private lemma catIso_inv_eq {C : SmallCat.{u}} {X Y : C.Obj}
    {e₁ e₂ : CatIso C X Y} (h : e₁.hom = e₂.hom) : e₁.inv = e₂.inv := by
  apply catIso_cancel_left e₁
  rw [e₁.hom_inv, h, e₂.hom_inv]

/-! ### Part 1: Kelly's Redundant Left Module Triangle -/

private lemma left_module_triangle (C : MonCat.{u}) (P : Pseudomodule C)
    (A : C.Obj) (X : P.M.Obj) :
    P.M.comp (P.mUnit (P.actObj A X)).hom (P.mAssoc C.unitObj A X).hom =
      P.actMap (C.leftUnitor A).hom (P.M.id X) := by
  have h1 : P.M.comp (P.actMap (C.id C.unitObj)
              (P.M.comp (P.mUnit (P.actObj A X)).hom (P.mAssoc C.unitObj A X).hom))
            (P.M.comp (P.mAssoc C.unitObj (C.tensorObj C.unitObj A) X).hom
              (P.actMap (C.assoc C.unitObj C.unitObj A).hom (P.M.id X))) =
            P.M.comp (P.actMap (C.id C.unitObj)
              (P.actMap (C.leftUnitor A).hom (P.M.id X)))
            (P.M.comp (P.mAssoc C.unitObj (C.tensorObj C.unitObj A) X).hom
              (P.actMap (C.assoc C.unitObj C.unitObj A).hom (P.M.id X))) := by
    have hL : P.M.comp (P.actMap (C.id C.unitObj)
                (P.M.comp (P.mUnit (P.actObj A X)).hom (P.mAssoc C.unitObj A X).hom))
              (P.M.comp (P.mAssoc C.unitObj (C.tensorObj C.unitObj A) X).hom
                (P.actMap (C.assoc C.unitObj C.unitObj A).hom (P.M.id X))) =
              P.M.comp (P.actMap (C.rightUnitor C.unitObj).hom (P.M.id (P.actObj A X)))
                (P.mAssoc (C.tensorObj C.unitObj C.unitObj) A X).hom := by
      have hsplit : P.actMap (C.id C.unitObj)
                      (P.M.comp (P.mUnit (P.actObj A X)).hom (P.mAssoc C.unitObj A X).hom) =
                    P.M.comp (P.actMap (C.id C.unitObj) (P.mUnit (P.actObj A X)).hom)
                      (P.actMap (C.id C.unitObj) (P.mAssoc C.unitObj A X).hom) := by
        rw [← P.act_comp, C.id_comp]
      rw [hsplit, P.M.comp_assoc, P.mPentagon, ← P.M.comp_assoc, P.mTriangle]
    have hR : P.M.comp (P.actMap (C.id C.unitObj)
                (P.actMap (C.leftUnitor A).hom (P.M.id X)))
              (P.M.comp (P.mAssoc C.unitObj (C.tensorObj C.unitObj A) X).hom
                (P.actMap (C.assoc C.unitObj C.unitObj A).hom (P.M.id X))) =
              P.M.comp (P.actMap (C.rightUnitor C.unitObj).hom (P.M.id (P.actObj A X)))
                (P.mAssoc (C.tensorObj C.unitObj C.unitObj) A X).hom := by
      rw [← P.M.comp_assoc, ← P.mAssoc_nat (C.id C.unitObj) (C.leftUnitor A).hom (P.M.id X),
          P.M.comp_assoc, ← P.act_comp, P.M.id_comp, C.triangle,
          P.mAssoc_nat (C.rightUnitor C.unitObj).hom (C.id A) (P.M.id X), P.act_id]
    exact hL.trans hR.symm
  let e1 : CatIso P.M
      (P.actObj (C.tensorObj (C.tensorObj C.unitObj C.unitObj) A) X)
      (P.actObj (C.tensorObj C.unitObj (C.tensorObj C.unitObj A)) X) :=
    ⟨P.actMap (C.assoc C.unitObj C.unitObj A).hom (P.M.id X),
     P.actMap (C.assoc C.unitObj C.unitObj A).inv (P.M.id X),
     by rw [← P.act_comp, (C.assoc _ _ _).inv_hom, P.M.id_comp, P.act_id],
     by rw [← P.act_comp, (C.assoc _ _ _).hom_inv, P.M.id_comp, P.act_id]⟩
  let e := catIso_comp (P.mAssoc C.unitObj (C.tensorObj C.unitObj A) X) e1
  have h2 : P.actMap (C.id C.unitObj)
              (P.M.comp (P.mUnit (P.actObj A X)).hom (P.mAssoc C.unitObj A X).hom) =
            P.actMap (C.id C.unitObj) (P.actMap (C.leftUnitor A).hom (P.M.id X)) :=
    catIso_cancel_right e h1
  have h3 : P.M.comp (P.M.comp (P.mUnit (P.actObj A X)).hom (P.mAssoc C.unitObj A X).hom)
              (P.mUnit (P.actObj (C.tensorObj C.unitObj A) X)).hom =
            P.M.comp (P.actMap (C.leftUnitor A).hom (P.M.id X))
              (P.mUnit (P.actObj (C.tensorObj C.unitObj A) X)).hom := by
    rw [← P.mUnit_nat, h2, P.mUnit_nat]
  exact catIso_cancel_right (P.mUnit (P.actObj (C.tensorObj C.unitObj A) X)) h3

/-! ### Part 2: Formal Coherence Theorem ("All Diagrams Commute") via `monActExpr` -/

private lemma actEq_cancel_left {ι : Type u} {T₁ T₂ T₃ : ActExpr ι}
    (e : ActPath T₂ T₃) {p q : ActPath T₁ T₂}
    (h : ActEq (.comp e p) (.comp e q)) : ActEq p q := by
  have h1 : ActEq (.comp (.inv e) (.comp e p)) (.comp (.inv e) (.comp e q)) :=
    .comp_congr (.refl _) h
  have hL : ActEq (.comp (.inv e) (.comp e p)) p :=
    .trans (.symm (.comp_assoc _ _ _)) (.trans (.comp_congr (.inv_comp e) (.refl p)) (.id_comp p))
  have hR : ActEq (.comp (.inv e) (.comp e q)) q :=
    .trans (.symm (.comp_assoc _ _ _)) (.trans (.comp_congr (.inv_comp e) (.refl q)) (.id_comp q))
  exact .trans (.symm hL) (.trans h1 hR)

private lemma actEq_cancel_right {ι : Type u} {T₁ T₂ T₃ : ActExpr ι}
    (e : ActPath T₁ T₂) {p q : ActPath T₂ T₃}
    (h : ActEq (.comp p e) (.comp q e)) : ActEq p q := by
  have h1 : ActEq (.comp (.comp p e) (.inv e)) (.comp (.comp q e) (.inv e)) :=
    .comp_congr h (.refl _)
  have hL : ActEq (.comp (.comp p e) (.inv e)) p :=
    .trans (.comp_assoc _ _ _) (.trans (.comp_congr (.refl p) (.comp_inv e)) (.comp_id p))
  have hR : ActEq (.comp (.comp q e) (.inv e)) q :=
    .trans (.comp_assoc _ _ _) (.trans (.comp_congr (.refl q) (.comp_inv e)) (.comp_id q))
  exact .trans (.symm hL) (.trans h1 hR)

private lemma actEq_left_triangle {ι : Type u} (E : MonExpr ι) (T : ActExpr ι) :
    ActEq (.comp (.mUnit (.act E T)) (.mAssoc .unit E T)) (.act (.leftUnitor E) (.id T)) := by
  let e : ActPath (.act (.tensor (.tensor .unit .unit) E) T)
                  (.act .unit (.act (.tensor .unit E) T)) :=
    .comp (.mAssoc .unit (.tensor .unit E) T) (.act (.assoc .unit .unit E) (.id T))
  have hL : ActEq (.comp (.act (.id .unit) (.comp (.mUnit (.act E T)) (.mAssoc .unit E T))) e)
                  (.comp (.act (.rightUnitor .unit) (.id (.act E T))) (.mAssoc (.tensor .unit .unit) E T)) := by
    have hsplit : ActEq (.act (.id .unit) (.comp (.mUnit (.act E T)) (.mAssoc .unit E T)))
                        (.comp (.act (.id .unit) (.mUnit (.act E T))) (.act (.id .unit) (.mAssoc .unit E T))) :=
      .trans (.act_congr (.symm (.id_comp (.id .unit))) (.refl _))
             (.act_comp (.id .unit) (.id .unit) (.mUnit (.act E T)) (.mAssoc .unit E T))
    refine .trans (.comp_congr hsplit (.refl e)) ?_
    refine .trans (.comp_assoc _ _ _) ?_
    refine .trans (.comp_congr (.refl _) (.mPentagon .unit .unit E T)) ?_
    refine .trans (.symm (.comp_assoc _ _ _)) ?_
    exact .comp_congr (.mTriangle .unit (.act E T)) (.refl _)
  have hR : ActEq (.comp (.act (.id .unit) (.act (.leftUnitor E) (.id T))) e)
                  (.comp (.act (.rightUnitor .unit) (.id (.act E T))) (.mAssoc (.tensor .unit .unit) E T)) := by
    refine .trans (.symm (.comp_assoc _ _ _)) ?_
    refine .trans (.comp_congr (.symm (.mAssoc_nat (.id .unit) (.leftUnitor E) (.id T))) (.refl _)) ?_
    refine .trans (.comp_assoc _ _ _) ?_
    have hcomp : ActEq (.comp (.act (.tensor (.id .unit) (.leftUnitor E)) (.id T))
                              (.act (.assoc .unit .unit E) (.id T)))
                       (.act (.tensor (.rightUnitor .unit) (.id E)) (.id T)) := by
      refine .trans (.symm (.act_comp _ _ _ _)) ?_
      exact .act_congr (.triangle .unit E) (.id_comp (.id T))
    refine .trans (.comp_congr (.refl _) hcomp) ?_
    refine .trans (.mAssoc_nat (.rightUnitor .unit) (.id E) (.id T)) ?_
    exact .comp_congr (.act_congr (.refl _) (.act_id E T)) (.refl _)
  have h2 : ActEq (.act (.id .unit) (.comp (.mUnit (.act E T)) (.mAssoc .unit E T)))
                  (.act (.id .unit) (.act (.leftUnitor E) (.id T))) :=
    actEq_cancel_right e (.trans hL (.symm hR))
  have h3 : ActEq (.comp (.comp (.mUnit (.act E T)) (.mAssoc .unit E T))
                         (.mUnit (.act (.tensor .unit E) T)))
                  (.comp (.act (.leftUnitor E) (.id T))
                         (.mUnit (.act (.tensor .unit E) T))) :=
    .trans (.symm (.mUnit_nat _)) (.trans (.comp_congr (.refl _) h2) (.mUnit_nat _))
  exact actEq_cancel_right (.mUnit (.act (.tensor .unit E) T)) h3

/-- Right-nested action of a formal monoidal expression on a formal action expression.
Definitionally associative and unital in `E`! -/
private def monActExpr {ι : Type u} : MonExpr ι → ActExpr ι → ActExpr ι
  | .unit, T => T
  | .gen i, T => .act (.gen i) T
  | .tensor E₁ E₂, T => monActExpr E₁ (monActExpr E₂ T)

/-- Normal form of a formal action expression. -/
private def normExpr {ι : Type u} : ActExpr ι → ActExpr ι
  | .var => .var
  | .act E T => monActExpr E (normExpr T)

private def actList {ι : Type u} : List ι → ActExpr ι → ActExpr ι
  | [], T => T
  | i :: L, T => .act (.gen i) (actList L T)

private lemma actList_append {ι : Type u} (L₁ L₂ : List ι) (T : ActExpr ι) :
    actList (L₁ ++ L₂) T = actList L₁ (actList L₂ T) := by
  induction L₁ with
  | nil => rfl
  | cons i L₁ ih => exact congrArg (ActExpr.act (.gen i)) ih

private lemma monActExpr_eq_actList {ι : Type u} (E : MonExpr ι) (T : ActExpr ι) :
    monActExpr E T = actList (normMon E) T := by
  induction E generalizing T with
  | unit => rfl
  | gen i => rfl
  | tensor E₁ E₂ ih₁ ih₂ =>
      dsimp [monActExpr, normMon]
      rw [ih₂, ih₁, actList_append]

private lemma normExpr_eq_actList {ι : Type u} (T : ActExpr ι) :
    normExpr T = actList (normAct T) .var := by
  induction T with
  | var => rfl
  | act E T ih =>
      dsimp [normExpr, normAct]
      rw [ih, monActExpr_eq_actList, actList_append]

private def castActPath {ι : Type u} {T₁ T₂ T₂' : ActExpr ι}
    (h : T₂ = T₂') (p : ActPath T₁ T₂) : ActPath T₁ T₂' :=
  h ▸ p

private lemma castActPath_rfl {ι : Type u} {T₁ T₂ : ActExpr ι} (p : ActPath T₁ T₂) :
    castActPath rfl p = p := rfl

private lemma castActPath_trans {ι : Type u} {T₁ T₂ T₃ T₄ : ActExpr ι}
    (h₁ : T₂ = T₃) (h₂ : T₃ = T₄) (p : ActPath T₁ T₂) :
    castActPath h₂ (castActPath h₁ p) = castActPath (h₁.trans h₂) p := by
  cases h₁; cases h₂; rfl

private lemma castActPath_congr {ι : Type u} {T₁ T₂ T₂' : ActExpr ι}
    (h : T₂ = T₂') {p q : ActPath T₁ T₂} (hpq : ActEq p q) :
    ActEq (castActPath h p) (castActPath h q) := by
  cases h; exact hpq

private lemma castActPath_comp_right {ι : Type u} {T₁ T₂ T₃ T₃' : ActExpr ι}
    (h : T₃ = T₃') (q : ActPath T₂ T₃) (p : ActPath T₁ T₂) :
    castActPath h (.comp q p) = .comp (castActPath h q) p := by
  cases h; rfl

private def monActCongr {ι : Type u} :
    (E : MonExpr ι) → {T₁ T₂ : ActExpr ι} → ActPath T₁ T₂ →
      ActPath (monActExpr E T₁) (monActExpr E T₂)
  | .unit, _, _, p => p
  | .gen i, _, _, p => .act (.id (.gen i)) p
  | .tensor E₁ E₂, _, _, p => monActCongr E₁ (monActCongr E₂ p)

private lemma monActCongr_congr {ι : Type u} (E : MonExpr ι) {T₁ T₂ : ActExpr ι}
    {p q : ActPath T₁ T₂} (h : ActEq p q) :
    ActEq (monActCongr E p) (monActCongr E q) := by
  induction E generalizing T₁ T₂ with
  | unit => exact h
  | gen i => exact .act_congr (.refl _) h
  | tensor E₁ E₂ ih₁ ih₂ => exact ih₁ (ih₂ h)

private lemma monActCongr_comp {ι : Type u} (E : MonExpr ι) {T₁ T₂ T₃ : ActExpr ι}
    (q : ActPath T₂ T₃) (p : ActPath T₁ T₂) :
    ActEq (monActCongr E (.comp q p)) (.comp (monActCongr E q) (monActCongr E p)) := by
  induction E generalizing T₁ T₂ T₃ with
  | unit => exact .refl _
  | gen i =>
      exact .trans (.act_congr (.symm (.id_comp (.id (.gen i)))) (.refl _))
        (.act_comp (.id (.gen i)) (.id (.gen i)) q p)
  | tensor E₁ E₂ ih₁ ih₂ =>
      dsimp [monActCongr]
      exact .trans (monActCongr_congr E₁ (ih₂ q p)) (ih₁ _ _)

private lemma monActCongr_cast {ι : Type u} (E : MonExpr ι) {T₁ T₂ T₂' : ActExpr ι}
    (h : T₂ = T₂') (p : ActPath T₁ T₂) :
    monActCongr E (castActPath h p) =
      castActPath (congrArg (monActExpr E) h) (monActCongr E p) := by
  cases h; rfl

private def monToAct {ι : Type u} : (E : MonExpr ι) → (T : ActExpr ι) →
    ActPath (.act E T) (monActExpr E T)
  | .unit, T => .mUnit T
  | .gen i, T => .id (.act (.gen i) T)
  | .tensor E₁ E₂, T =>
      .comp (monToAct E₁ (monActExpr E₂ T))
        (.comp (.act (.id E₁) (monToAct E₂ T)) (.mAssoc E₁ E₂ T))

private lemma monToAct_nat {ι : Type u} (E : MonExpr ι) {T₁ T₂ : ActExpr ι}
    (p : ActPath T₁ T₂) :
    ActEq (.comp (monToAct E T₂) (.act (.id E) p))
          (.comp (monActCongr E p) (monToAct E T₁)) := by
  induction E generalizing T₁ T₂ with
  | unit => exact .mUnit_nat p
  | gen i =>
      dsimp [monToAct, monActCongr]
      exact .trans (.id_comp _) (.symm (.comp_id _))
  | tensor E₁ E₂ ih₁ ih₂ =>
      dsimp [monToAct, monActCongr]
      have hnat1 : ActEq (.comp (.mAssoc E₁ E₂ T₂) (.act (.id (.tensor E₁ E₂)) p))
                         (.comp (.act (.id E₁) (.act (.id E₂) p)) (.mAssoc E₁ E₂ T₁)) :=
        .trans (.comp_congr (.refl _) (.act_congr (.symm (.tensor_id E₁ E₂)) (.refl p)))
               (.mAssoc_nat (.id E₁) (.id E₂) p)
      have hnat2 : ActEq (.comp (.act (.id E₁) (monToAct E₂ T₂)) (.act (.id E₁) (.act (.id E₂) p)))
                         (.comp (.act (.id E₁) (monActCongr E₂ p))
                                (.act (.id E₁) (monToAct E₂ T₁))) :=
        .trans (.symm (.act_comp (.id E₁) (.id E₁) _ _))
          (.trans (.act_congr (.refl _) (ih₂ p)) (.act_comp (.id E₁) (.id E₁) _ _))
      refine .trans (.comp_assoc _ _ _) ?_
      refine .trans (.comp_congr (.refl _) (.comp_assoc _ _ _)) ?_
      refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) hnat1)) ?_
      refine .trans (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _))) ?_
      refine .trans (.comp_congr (.refl _) (.comp_congr hnat2 (.refl _))) ?_
      refine .trans (.comp_congr (.refl _) (.comp_assoc _ _ _)) ?_
      refine .trans (.symm (.comp_assoc _ _ _)) ?_
      refine .trans (.comp_congr (ih₁ (monActCongr E₂ p)) (.refl _)) ?_
      exact .comp_assoc _ _ _

private lemma normMon_eq {ι : Type u} {E₁ E₂ : MonExpr ι} (m : MonPath E₁ E₂) :
    normMon E₁ = normMon E₂ := by
  induction m with
  | id _ => rfl
  | comp _ _ ihq ihp => exact ihp.trans ihq
  | inv _ ih => exact ih.symm
  | tensor _ _ ih₁ ih₂ => dsimp [normMon]; rw [ih₁, ih₂]
  | assoc E₁ E₂ E₃ => dsimp [normMon]; exact List.append_assoc _ _ _
  | leftUnitor E => rfl
  | rightUnitor E => dsimp [normMon]; exact List.append_nil _

private lemma monActExpr_eq {ι : Type u} {E₁ E₂ : MonExpr ι}
    (m : MonPath E₁ E₂) (T : ActExpr ι) :
    monActExpr E₁ T = monActExpr E₂ T := by
  rw [monActExpr_eq_actList, monActExpr_eq_actList, normMon_eq m]

private lemma monToAct_monPath {ι : Type u} {E₁ E₂ : MonExpr ι} (m : MonPath E₁ E₂) (T : ActExpr ι) :
    ActEq (.comp (monToAct E₂ T) (.act m (.id T)))
          (castActPath (monActExpr_eq m T) (monToAct E₁ T)) := by
  induction m generalizing T with
  | id E =>
      exact .trans (.comp_congr (.refl _) (.act_id E T)) (.comp_id _)
  | comp m₂ m₁ ih₂ ih₁ =>
      have hsplit : ActEq (.act (.comp m₂ m₁) (.id T))
                          (.comp (.act m₂ (.id T)) (.act m₁ (.id T))) :=
        .trans (.act_congr (.refl _) (.symm (.id_comp (.id T)))) (.act_comp _ _ _ _)
      refine .trans (.comp_congr (.refl _) hsplit) ?_
      refine .trans (.symm (.comp_assoc _ _ _)) ?_
      refine .trans (.comp_congr (ih₂ T) (.refl _)) ?_
      rw [← castActPath_comp_right]
      refine .trans (castActPath_congr _ (ih₁ T)) ?_
      rw [castActPath_trans]
      exact .refl _
  | inv m ih =>
      apply actEq_cancel_right (.act m (.id T))
      have hcancel : ActEq (.comp (.act (.inv m) (.id T)) (.act m (.id T))) (.id _) :=
        .trans (.symm (.act_comp _ _ _ _)) (.trans (.act_congr (.inv_comp m) (.id_comp _)) (.act_id _ _))
      refine .trans (.comp_assoc _ _ _) ?_
      refine .trans (.comp_congr (.refl _) hcancel) ?_
      refine .trans (.comp_id _) ?_
      rw [← castActPath_comp_right]
      have hback := castActPath_congr (monActExpr_eq m T).symm (ih T)
      rw [castActPath_trans] at hback
      exact .symm hback
  | leftUnitor E =>
      dsimp [monToAct, monActExpr, castActPath]
      refine .trans (.comp_congr (.refl _) (.symm (actEq_left_triangle E T))) ?_
      refine .trans (.symm (.comp_assoc _ _ _)) ?_
      refine .trans (.comp_congr (.symm (monToAct_nat .unit (monToAct E T))) (.refl _)) ?_
      exact .comp_assoc _ _ _
  | rightUnitor E =>
      dsimp [monToAct, monActExpr, castActPath]
      refine .trans (.comp_congr (.refl _) (.symm (.mTriangle E T))) ?_
      exact .refl _
  | assoc E₁ E₂ E₃ =>
      -- `monActExpr (.tensor (.tensor E₁ E₂) E₃) T` and `monActExpr (.tensor E₁ (.tensor E₂ E₃)) T`
      -- are DEFINITIONALLY EQUAL! Zero casts!
      dsimp [monToAct, monActExpr, castActPath]
      have hstep1 : ActEq
          (.act (.id E₁) (.comp (monToAct E₂ (monActExpr E₃ T))
            (.comp (.act (.id E₂) (monToAct E₃ T)) (.mAssoc E₂ E₃ T))))
          (.comp (.act (.id E₁) (monToAct E₂ (monActExpr E₃ T)))
            (.comp (.act (.id E₁) (.act (.id E₂) (monToAct E₃ T)))
              (.act (.id E₁) (.mAssoc E₂ E₃ T)))) := by
        have ha : ActEq (.act (.id E₁) (.comp (monToAct E₂ (monActExpr E₃ T))
                          (.comp (.act (.id E₂) (monToAct E₃ T)) (.mAssoc E₂ E₃ T))))
                        (.comp (.act (.id E₁) (monToAct E₂ (monActExpr E₃ T)))
                          (.act (.id E₁) (.comp (.act (.id E₂) (monToAct E₃ T)) (.mAssoc E₂ E₃ T)))) :=
          .trans (.act_congr (.symm (.id_comp _)) (.refl _)) (.act_comp _ _ _ _)
        have hb : ActEq (.act (.id E₁) (.comp (.act (.id E₂) (monToAct E₃ T)) (.mAssoc E₂ E₃ T)))
                        (.comp (.act (.id E₁) (.act (.id E₂) (monToAct E₃ T)))
                          (.act (.id E₁) (.mAssoc E₂ E₃ T))) :=
          .trans (.act_congr (.symm (.id_comp _)) (.refl _)) (.act_comp _ _ _ _)
        exact .trans ha (.comp_congr (.refl _) hb)
      have hstep2 : ActEq
          (.comp (.mAssoc E₁ E₂ (monActExpr E₃ T))
            (.act (.id (.tensor E₁ E₂)) (monToAct E₃ T)))
          (.comp (.act (.id E₁) (.act (.id E₂) (monToAct E₃ T)))
            (.mAssoc E₁ E₂ (.act E₃ T))) :=
        .trans (.comp_congr (.refl _) (.act_congr (.symm (.tensor_id E₁ E₂)) (.refl _)))
               (.mAssoc_nat (.id E₁) (.id E₂) (monToAct E₃ T))
      refine .trans (.comp_assoc _ _ _) ?_
      refine .trans (.comp_congr (.refl _) (.comp_assoc _ _ _)) ?_
      refine .trans (.comp_congr (.refl _) (.comp_congr hstep1 (.refl _))) ?_
      refine .trans (.comp_congr (.refl _) (.comp_assoc _ _ _)) ?_
      refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.comp_assoc _ _ _))) ?_
      refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.comp_congr (.refl _) (.mPentagon E₁ E₂ E₃ T)))) ?_
      refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _)))) ?_
      refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.comp_congr (.symm hstep2) (.refl _)))) ?_
      refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.comp_assoc _ _ _))) ?_
      refine .trans (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _))) ?_
      refine .trans (.symm (.comp_assoc _ _ _)) ?_
      exact .refl _
  | tensor m₁ m₂ ih₁ ih₂ =>
      dsimp [monToAct, monActExpr]
      have hnat : ActEq (.comp (.mAssoc _ _ T) (.act (.tensor m₁ m₂) (.id T)))
                        (.comp (.act m₁ (.act m₂ (.id T))) (.mAssoc _ _ T)) :=
        .mAssoc_nat m₁ m₂ (.id T)
      have hcomm : ActEq
          (.comp (.act (.id _) (monToAct _ T)) (.act m₁ (.act m₂ (.id T))))
          (.comp (.act m₁ (.id _)) (.act (.id _) (.comp (monToAct _ T) (.act m₂ (.id T))))) := by
        have ha : ActEq (.comp (.act (.id _) (monToAct _ T)) (.act m₁ (.act m₂ (.id T))))
                        (.act m₁ (.comp (monToAct _ T) (.act m₂ (.id T)))) :=
          .trans (.symm (.act_comp _ _ _ _)) (.act_congr (.id_comp m₁) (.refl _))
        have hb : ActEq (.comp (.act m₁ (.id _)) (.act (.id _) (.comp (monToAct _ T) (.act m₂ (.id T)))))
                        (.act m₁ (.comp (monToAct _ T) (.act m₂ (.id T)))) :=
          .trans (.symm (.act_comp _ _ _ _)) (.act_congr (.comp_id m₁) (.id_comp _))
        exact .trans ha (.symm hb)
      have hstep : ActEq
          (.comp (monToAct _ (monActExpr _ T))
            (.comp (.comp (.act (.id _) (monToAct _ T)) (.mAssoc _ _ T))
              (.act (.tensor m₁ m₂) (.id T))))
          (.comp (castActPath (monActExpr_eq m₁ (monActExpr _ T)) (monToAct _ (monActExpr _ T)))
            (.comp (.act (.id _) (castActPath (monActExpr_eq m₂ T) (monToAct _ T)))
              (.mAssoc _ _ T))) := by
        have h1 : ActEq
            (.comp (.comp (.act (.id _) (monToAct _ T)) (.mAssoc _ _ T))
              (.act (.tensor m₁ m₂) (.id T)))
            (.comp (.act m₁ (.id _))
              (.comp (.act (.id _) (castActPath (monActExpr_eq m₂ T) (monToAct _ T)))
                (.mAssoc _ _ T))) :=
          .trans (.comp_assoc _ _ _)
            (.trans (.comp_congr (.refl _) hnat)
              (.trans (.symm (.comp_assoc _ _ _))
                (.trans (.comp_congr hcomm (.refl _))
                  (.trans (.comp_assoc _ _ _)
                    (.comp_congr (.refl _) (.comp_congr (.act_congr (.refl _) (ih₂ T)) (.refl _)))))))
        refine .trans (.comp_congr (.refl _) h1) ?_
        refine .trans (.symm (.comp_assoc _ _ _)) ?_
        exact .comp_congr (ih₁ _) (.refl _)
      refine .trans (.comp_assoc _ _ _) ?_
      refine .trans hstep ?_
      -- Now both `monActExpr_eq m₁` and `monActExpr_eq m₂` are equalities of `ActExpr ι`!
      have hclean : ∀ {E₁ E₂ : MonExpr ι} {A B C : ActExpr ι}
          (hAB : A = B) (hBC : monActExpr E₁ B = C)
          (p : ActPath (.act E₂ T) A) (r : ActPath (.act (.tensor E₁ E₂) T) (.act E₁ (.act E₂ T))),
          ActEq
            (.comp (castActPath hBC (monToAct E₁ B))
              (.comp (.act (.id E₁) (castActPath hAB p)) r))
            (castActPath ((congrArg (monActExpr E₁) hAB).trans hBC)
              (.comp (monToAct E₁ A) (.comp (.act (.id E₁) p) r))) := by
        intro E₁ E₂ A B C hAB hBC p r
        cases hAB; cases hBC; exact .refl _
      exact hclean (monActExpr_eq m₂ T) (monActExpr_eq m₁ _) (monToAct _ T) (.mAssoc _ _ T)

private def normActPath {ι : Type u} : (T : ActExpr ι) → ActPath T (normExpr T)
  | .var => .id .var
  | .act E T => .comp (monActCongr E (normActPath T)) (monToAct E T)

private lemma normAct_eq {ι : Type u} {T₁ T₂ : ActExpr ι} (p : ActPath T₁ T₂) :
    normAct T₁ = normAct T₂ := by
  induction p with
  | id _ => rfl
  | comp _ _ ihq ihp => exact ihp.trans ihq
  | inv _ ih => exact ih.symm
  | act m _ ih => dsimp [normAct]; rw [normMon_eq m, ih]
  | mAssoc E₁ E₂ T => dsimp [normAct, normMon]; exact List.append_assoc _ _ _
  | mUnit T => rfl

private lemma normExpr_eq {ι : Type u} {T₁ T₂ : ActExpr ι} (p : ActPath T₁ T₂) :
    normExpr T₁ = normExpr T₂ := by
  rw [normExpr_eq_actList, normExpr_eq_actList, normAct_eq p]

/-! Let's prove `monActCongr` compatibility cleanly via `actListCongr` -/
private def actListCongr {ι : Type u} :
    (L : List ι) → {T₁ T₂ : ActExpr ι} → ActPath T₁ T₂ → ActPath (actList L T₁) (actList L T₂)
  | [], _, _, p => p
  | i :: L, _, _, p => .act (.id (.gen i)) (actListCongr L p)

private lemma heq_act_gen {ι : Type u} (i : ι) {A A' B B' : ActExpr ι}
    (hA : A = A') (hB : B = B') {p : ActPath A B} {q : ActPath A' B'} (hpq : HEq p q) :
    HEq (ActPath.act (.id (.gen i)) p) (ActPath.act (.id (.gen i)) q) := by
  cases hA; cases hB; cases hpq; exact HEq.rfl

private lemma heq_actListCongr {ι : Type u} (L : List ι) {A A' B B' : ActExpr ι}
    (hA : A = A') (hB : B = B') {p : ActPath A B} {q : ActPath A' B'} (hpq : HEq p q) :
    HEq (actListCongr L p) (actListCongr L q) := by
  cases hA; cases hB; cases hpq; exact HEq.rfl

private lemma monActCongr_eq_actListCongr {ι : Type u} (E : MonExpr ι) {T₁ T₂ : ActExpr ι}
    (p : ActPath T₁ T₂) :
    HEq (monActCongr E p) (actListCongr (normMon E) p) := by
  induction E generalizing T₁ T₂ with
  | unit => exact HEq.rfl
  | gen i => exact HEq.rfl
  | tensor E₁ E₂ ih₁ ih₂ =>
      dsimp [monActCongr, normMon]
      have h2 := ih₂ p
      have h1 := ih₁ (monActCongr E₂ p)
      have happ : ∀ (L₁ L₂ : List ι) {A B : ActExpr ι} (q : ActPath A B),
          HEq (actListCongr L₁ (actListCongr L₂ q)) (actListCongr (L₁ ++ L₂) q) := by
        intro L₁ L₂ A B q
        induction L₁ with
        | nil => exact HEq.rfl
        | cons i L₁ ih =>
            dsimp [actListCongr]
            exact heq_act_gen i (actList_append L₁ L₂ A).symm (actList_append L₁ L₂ B).symm ih
      have hstep : HEq (actListCongr (normMon E₁) (monActCongr E₂ p))
                       (actListCongr (normMon E₁) (actListCongr (normMon E₂) p)) :=
        heq_actListCongr (normMon E₁) (monActExpr_eq_actList E₂ T₁) (monActExpr_eq_actList E₂ T₂) h2
      exact h1.trans (hstep.trans (happ _ _ p))

private lemma monActCongr_congr_mon {ι : Type u} {E₁ E₂ : MonExpr ι}
    (h : normMon E₁ = normMon E₂) {T₁ T₂ : ActExpr ι} (p : ActPath T₁ T₂) :
    HEq (monActCongr E₁ p) (monActCongr E₂ p) := by
  have h1 := monActCongr_eq_actListCongr E₁ p
  have h2 := monActCongr_eq_actListCongr E₂ p
  have h3 : HEq (actListCongr (normMon E₁) p) (actListCongr (normMon E₂) p) := by
    rw [h]
  exact h1.trans (h3.trans h2.symm)

private lemma cast_comp_heq {ι : Type u} {X₁ X₂ Y₁ Y₂ D : ActExpr ι}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (q₁ : ActPath X₁ Y₁) (q₂ : ActPath X₂ Y₂) (hq : HEq q₁ q₂)
    (r : ActPath D X₁) :
    ActEq (.comp q₂ (castActPath hX r)) (castActPath hY (.comp q₁ r)) := by
  cases hX; cases hY; cases hq; exact .refl _

private lemma normActPath_natural_full {ι : Type u} {T₁ T₂ : ActExpr ι} (p : ActPath T₁ T₂) :
    ActEq (.comp (normActPath T₂) p)
          (castActPath (normExpr_eq p) (normActPath T₁)) := by
  induction p with
  | id T => exact .comp_id _
  | comp q p ihq ihp =>
      refine .trans (.symm (.comp_assoc _ _ _)) ?_
      refine .trans (.comp_congr ihq (.refl p)) ?_
      rw [← castActPath_comp_right]
      refine .trans (castActPath_congr _ ihp) ?_
      rw [castActPath_trans]
      exact .refl _
  | inv p ih =>
      apply actEq_cancel_right p
      refine .trans (.comp_assoc _ _ _) ?_
      refine .trans (.comp_congr (.refl _) (.inv_comp p)) ?_
      refine .trans (.comp_id _) ?_
      rw [← castActPath_comp_right]
      have hback := castActPath_congr (normExpr_eq p).symm ih
      rw [castActPath_trans] at hback
      exact .symm hback
  | mUnit T =>
      dsimp [normActPath, normExpr, monActCongr, monToAct, castActPath]
      exact .refl _
  | mAssoc E₁ E₂ T =>
      dsimp [normActPath, normExpr, monActExpr, monActCongr, monToAct, castActPath]
      refine .trans (.comp_assoc _ _ _) ?_
      refine .trans (.comp_congr (monActCongr_comp E₁ _ _) (.refl _)) ?_
      refine .trans (.comp_assoc _ _ _) ?_
      refine .comp_congr (.refl _) ?_
      refine .trans (.symm (.comp_assoc _ _ _)) ?_
      refine .trans (.comp_congr (.symm (monToAct_nat E₁ (monToAct E₂ T))) (.refl _)) ?_
      exact .comp_assoc _ _ _
  | act m p ih =>
      dsimp [normActPath, normExpr]
      have hsplit : ActEq (.act m p) (.comp (.act (.id _) p) (.act m (.id _))) :=
        .trans (.act_congr (.symm (.id_comp m)) (.symm (.comp_id p))) (.act_comp _ _ _ _)
      refine .trans (.comp_assoc _ _ _) ?_
      refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) hsplit)) ?_
      refine .trans (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _))) ?_
      refine .trans (.comp_congr (.refl _) (.comp_congr (monToAct_nat _ p) (.refl _))) ?_
      refine .trans (.comp_congr (.refl _) (.comp_assoc _ _ _)) ?_
      refine .trans (.symm (.comp_assoc _ _ _)) ?_
      refine .trans (.comp_congr (.symm (monActCongr_comp _ _ _)) (.refl _)) ?_
      refine .trans (.comp_congr (monActCongr_congr _ ih) (monToAct_monPath m _)) ?_
      have hclean : ∀ {E₁ E₂ : MonExpr ι} {A B C D : ActExpr ι}
          (hM : normMon E₁ = normMon E₂)
          (hAB : A = B)
          (hC : monActExpr E₁ C = monActExpr E₂ C)
          (hR : monActExpr E₁ A = monActExpr E₂ B)
          (q : ActPath C A) (r : ActPath D (monActExpr E₁ C)),
          ActEq
            (.comp (monActCongr E₂ (castActPath hAB q)) (castActPath hC r))
            (castActPath hR (.comp (monActCongr E₁ q) r)) := by
        intro E₁ E₂ A B C D hM hAB hC hR q r
        cases hAB
        exact cast_comp_heq hC hR (monActCongr E₁ q) (monActCongr E₂ q) (monActCongr_congr_mon hM q) r
      exact hclean (normMon_eq m) (normExpr_eq p) (monActExpr_eq m _) _ (normActPath _) (monToAct _ _)

private lemma actEq_all_diagrams {ι : Type u} {T₁ T₂ : ActExpr ι} (p q : ActPath T₁ T₂) :
    ActEq p q := by
  have hp := normActPath_natural_full p
  have hq := normActPath_natural_full q
  have heq : normExpr_eq p = normExpr_eq q := Subsingleton.elim _ _
  rw [heq] at hp
  exact actEq_cancel_left (normActPath T₂) (.trans hp (.symm hq))

/-! ### Part 3: Semantic Coherence -/

private lemma evalMonEq_sound {ι : Type u} (C : MonCat.{u}) (v : ι → C.Obj)
    {E₁ E₂ : MonExpr ι} {p q : MonPath E₁ E₂} (h : MonEq p q) :
    (evalMonIso C v p).hom = (evalMonIso C v q).hom := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_congr _ _ ihq ihp => dsimp [evalMonIso]; rw [ihq, ihp]
  | inv_congr _ ih => dsimp [evalMonIso]; exact catIso_inv_eq ih
  | tensor_congr _ _ ih₁ ih₂ => dsimp [evalMonIso]; rw [ih₁, ih₂]
  | id_comp _ => exact C.id_comp _
  | comp_id _ => exact C.comp_id _
  | comp_assoc _ _ _ => exact C.comp_assoc _ _ _
  | inv_comp p => exact (evalMonIso C v p).inv_hom
  | comp_inv p => exact (evalMonIso C v p).hom_inv
  | tensor_id _ _ => exact C.tensor_id _ _
  | tensor_comp _ _ _ _ => exact C.tensor_comp _ _ _ _
  | assoc_nat _ _ _ => exact C.assoc_nat _ _ _
  | leftUnitor_nat _ => exact C.leftUnitor_nat _
  | rightUnitor_nat _ => exact C.rightUnitor_nat _
  | pentagon _ _ _ _ => exact C.pentagon _ _ _ _
  | triangle _ _ => exact C.triangle _ _

private lemma evalActEq_sound {ι : Type u} {C : MonCat.{u}} (P : Pseudomodule C)
    (v : ι → C.Obj) (X : P.M.Obj)
    {T₁ T₂ : ActExpr ι} {p q : ActPath T₁ T₂} (h : ActEq p q) :
    (evalActIso P v X p).hom = (evalActIso P v X q).hom := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_congr _ _ ihq ihp => dsimp [evalActIso]; rw [ihq, ihp]
  | inv_congr _ ih => dsimp [evalActIso]; exact catIso_inv_eq ih
  | act_congr hm _ ih => dsimp [evalActIso]; rw [evalMonEq_sound C v hm, ih]
  | id_comp _ => exact P.M.id_comp _
  | comp_id _ => exact P.M.comp_id _
  | comp_assoc _ _ _ => exact P.M.comp_assoc _ _ _
  | inv_comp p => exact (evalActIso P v X p).inv_hom
  | comp_inv p => exact (evalActIso P v X p).hom_inv
  | act_id _ _ => exact P.act_id _ _
  | act_comp _ _ _ _ => exact P.act_comp _ _ _ _
  | mAssoc_nat _ _ _ => exact P.mAssoc_nat _ _ _
  | mUnit_nat _ => exact P.mUnit_nat _
  | mPentagon _ _ _ _ => exact P.mPentagon _ _ _ _
  | mTriangle _ _ => exact P.mTriangle _ _

private lemma semantic_coherence {ι : Type u} {C : MonCat.{u}} (P : Pseudomodule C)
    (v : ι → C.Obj) (X : P.M.Obj) {T₁ T₂ : ActExpr ι} (p q : ActPath T₁ T₂) :
    (evalActIso P v X p).hom = (evalActIso P v X q).hom :=
  evalActEq_sound P v X (actEq_all_diagrams p q)

private def selfPseudomodule (C : MonCat.{u}) : Pseudomodule C where
  M := C.toSmallCat
  actObj := C.tensorObj
  actMap := C.tensorMap
  act_id := C.tensor_id
  act_comp := C.tensor_comp
  mAssoc := C.assoc
  mAssoc_nat := C.assoc_nat
  mUnit := C.leftUnitor
  mUnit_nat := C.leftUnitor_nat
  mPentagon := C.pentagon
  mTriangle := C.triangle

private lemma mon_semantic_coherence {ι : Type u} (C : MonCat.{u}) (v : ι → C.Obj)
    {E₁ E₂ : MonExpr ι} (p q : MonPath E₁ E₂) :
    (evalMonIso C v p).hom = (evalMonIso C v q).hom := by
  have h2 : (evalActIso (selfPseudomodule C) v C.unitObj (.act p (.id .var))).hom =
            (evalActIso (selfPseudomodule C) v C.unitObj (.act q (.id .var))).hom :=
    semantic_coherence (selfPseudomodule C) v C.unitObj _ _
  dsimp [evalActIso, selfPseudomodule, evalActObj] at h2
  have h3 : C.comp (evalMonIso C v p).hom (C.rightUnitor (evalMonObj C v E₁)).hom =
            C.comp (evalMonIso C v q).hom (C.rightUnitor (evalMonObj C v E₁)).hom := by
    rw [← C.rightUnitor_nat, h2, C.rightUnitor_nat]
  exact catIso_cancel_right (C.rightUnitor (evalMonObj C v E₁)) h3

/-! ### Part 4: Strictification of Pseudomodules -/

private def evalList (C : MonCat.{u}) : List C.Obj → C.Obj
  | [] => C.unitObj
  | A :: L => C.tensorObj A (evalList C L)

private def muList (C : MonCat.{u}) :
    (L₁ L₂ : List C.Obj) →
      CatIso C.toSmallCat (C.tensorObj (evalList C L₁) (evalList C L₂))
        (evalList C (L₁ ++ L₂))
  | [], L₂ => C.leftUnitor (evalList C L₂)
  | A :: L₁, L₂ =>
      let m := muList C L₁ L₂
      let t : CatIso C.toSmallCat
          (C.tensorObj A (C.tensorObj (evalList C L₁) (evalList C L₂)))
          (C.tensorObj A (evalList C (L₁ ++ L₂))) :=
        ⟨C.tensorMap (C.id A) m.hom, C.tensorMap (C.id A) m.inv,
          by rw [← C.tensor_comp, C.id_comp, m.inv_hom, C.tensor_id],
          by rw [← C.tensor_comp, C.id_comp, m.hom_inv, C.tensor_id]⟩
      catIso_comp t (C.assoc A (evalList C L₁) (evalList C L₂))

private lemma muList_assoc (C : MonCat.{u}) (L₁ L₂ L₃ : List C.Obj) :
    C.comp (muList C (L₁ ++ L₂) L₃).hom
      (C.tensorMap (muList C L₁ L₂).hom (C.id (evalList C L₃))) =
      castHom C.toSmallCat rfl (congrArg (evalList C) (List.append_assoc L₁ L₂ L₃).symm)
        (C.comp (muList C L₁ (L₂ ++ L₃)).hom
          (C.comp (C.tensorMap (C.id (evalList C L₁)) (muList C L₂ L₃).hom)
            (C.assoc (evalList C L₁) (evalList C L₂) (evalList C L₃)).hom)) := by
  induction L₁ with
  | nil =>
      dsimp [muList, evalList, castHom]
      have h := left_module_triangle C (selfPseudomodule C) (evalList C L₂) (evalList C L₃)
      dsimp [selfPseudomodule] at h
      rw [← C.comp_assoc, C.leftUnitor_nat, C.comp_assoc, h]
  | cons A L₁ ih =>
      dsimp [muList, catIso_comp, evalList]
      have hcast_t : ∀ {X Y Z : C.Obj} (h : Y = Z) (f : C.Hom X Y),
          C.tensorMap (C.id A) (castHom C.toSmallCat rfl h f) =
            castHom C.toSmallCat rfl (congrArg (C.tensorObj A) h) (C.tensorMap (C.id A) f) := by
        intro _ _ _ h _; cases h; rfl
      have hcast_c : ∀ {X Y Z W : C.Obj} (h : Z = W) (g : C.Hom Y Z) (f : C.Hom X Y),
          C.comp (castHom C.toSmallCat rfl h g) f = castHom C.toSmallCat rfl h (C.comp g f) := by
        intro _ _ _ _ h _ _; cases h; rfl
      have hL : C.comp (C.comp (C.tensorMap (C.id A) (muList C (L₁ ++ L₂) L₃).hom)
                  (C.assoc A (evalList C (L₁ ++ L₂)) (evalList C L₃)).hom)
                  (C.tensorMap (C.comp (C.tensorMap (C.id A) (muList C L₁ L₂).hom)
                    (C.assoc A (evalList C L₁) (evalList C L₂)).hom) (C.id (evalList C L₃))) =
                C.comp (C.tensorMap (C.id A)
                  (C.comp (muList C (L₁ ++ L₂) L₃).hom
                    (C.tensorMap (muList C L₁ L₂).hom (C.id (evalList C L₃)))))
                  (C.comp (C.assoc A (C.tensorObj (evalList C L₁) (evalList C L₂)) (evalList C L₃)).hom
                    (C.tensorMap (C.assoc A (evalList C L₁) (evalList C L₂)).hom (C.id (evalList C L₃)))) := by
        have hsplit : C.tensorMap (C.comp (C.tensorMap (C.id A) (muList C L₁ L₂).hom)
                        (C.assoc A (evalList C L₁) (evalList C L₂)).hom) (C.id (evalList C L₃)) =
                      C.comp (C.tensorMap (C.tensorMap (C.id A) (muList C L₁ L₂).hom) (C.id (evalList C L₃)))
                        (C.tensorMap (C.assoc A (evalList C L₁) (evalList C L₂)).hom (C.id (evalList C L₃))) := by
          rw [← C.tensor_comp, C.id_comp]
        rw [hsplit, ← C.comp_assoc (C.comp _ _), C.comp_assoc (C.tensorMap (C.id A) _),
            C.assoc_nat, ← C.comp_assoc (C.tensorMap (C.id A) _), ← C.tensor_comp, C.id_comp,
            C.comp_assoc]
      rw [hL, ih, hcast_t, hcast_c]
      congr 1
      have hts : ∀ {X Y Z : C.Obj} (u : C.Hom Y Z) (v : C.Hom X Y),
          C.tensorMap (C.id A) (C.comp u v) = C.comp (C.tensorMap (C.id A) u) (C.tensorMap (C.id A) v) :=
        fun u v => by rw [← C.tensor_comp, C.id_comp]
      rw [hts, hts,
          C.comp_assoc, C.comp_assoc, C.pentagon,
          ← C.comp_assoc (C.tensorMap (C.id A) (C.tensorMap (C.id _) _)),
          ← C.comp_assoc (C.tensorMap (C.id A) (muList C L₁ (L₂ ++ L₃)).hom),
          C.comp_assoc (C.tensorMap (C.id A) _),
          ← C.assoc_nat (C.id A) (C.id (evalList C L₁)) (muList C L₂ L₃).hom,
          ← C.comp_assoc (C.tensorMap (C.id A) (muList C L₁ (L₂ ++ L₃)).hom),
          C.comp_assoc, C.comp_assoc, C.comp_assoc]
      rw [C.tensor_id A (evalList C L₁)]

private lemma leftUnitor_unit_eq_rightUnitor_unit (C : MonCat.{u}) :
    (C.leftUnitor C.unitObj).hom = (C.rightUnitor C.unitObj).hom := by
  exact mon_semantic_coherence C (fun (_ : PUnit) => C.unitObj)
    (.leftUnitor .unit) (.rightUnitor .unit)

private lemma muList_right_nil (C : MonCat.{u}) (L : List C.Obj) :
    (muList C L []).hom =
      castHom C.toSmallCat rfl (congrArg (evalList C) (List.append_nil L).symm)
        (C.rightUnitor (evalList C L)).hom := by
  induction L with
  | nil =>
      dsimp [muList, evalList, castHom]
      exact leftUnitor_unit_eq_rightUnitor_unit C
  | cons A L ih =>
      dsimp [muList, catIso_comp, evalList]
      have hcast_t : ∀ {X Y Z : C.Obj} (h : Y = Z) (f : C.Hom X Y),
          C.tensorMap (C.id A) (castHom C.toSmallCat rfl h f) =
            castHom C.toSmallCat rfl (congrArg (C.tensorObj A) h) (C.tensorMap (C.id A) f) := by
        intro _ _ _ h _; cases h; rfl
      have hcast_c : ∀ {X Y Z W : C.Obj} (h : Z = W) (g : C.Hom Y Z) (f : C.Hom X Y),
          C.comp (castHom C.toSmallCat rfl h g) f = castHom C.toSmallCat rfl h (C.comp g f) := by
        intro _ _ _ _ h _ _; cases h; rfl
      rw [ih, hcast_t, hcast_c]
      congr 1
      -- `C.comp (C.tensorMap (C.id A) (C.rightUnitor (evalList C L)).hom) (C.assoc A (evalList C L) C.unitObj).hom = (C.rightUnitor (C.tensorObj A (evalList C L))).hom`
      let v : ULift Bool → C.Obj := fun b => if b.down then A else evalList C L
      exact mon_semantic_coherence C v
        (.comp (.tensor (.id (.gen (ULift.up true))) (.rightUnitor (.gen (ULift.up false))))
          (.assoc (.gen (ULift.up true)) (.gen (ULift.up false)) .unit))
        (.rightUnitor (.tensor (.gen (ULift.up true)) (.gen (ULift.up false))))

private abbrev strictifyMonCat (C : MonCat.{u}) : StrictMonCat.{u} where
  Obj := List C.Obj
  Hom L₁ L₂ := C.Hom (evalList C L₁) (evalList C L₂)
  id L := C.id (evalList C L)
  comp g f := C.comp g f
  id_comp := C.id_comp
  comp_id := C.comp_id
  comp_assoc := C.comp_assoc
  tensorObj L₁ L₂ := L₁ ++ L₂
  tensorMap {L₁ L₁' L₂ L₂'} f g :=
    C.comp (muList C L₁' L₂').hom (C.comp (C.tensorMap f g) (muList C L₁ L₂).inv)
  tensor_id L₁ L₂ := by
    rw [C.tensor_id, C.id_comp, (muList C L₁ L₂).hom_inv]
  tensor_comp f' f g' g := by
    rw [C.tensor_comp, C.comp_assoc, C.comp_assoc,
        C.comp_assoc (C.tensorMap f' g'), ← C.comp_assoc (muList C _ _).inv,
        (muList C _ _).inv_hom, C.id_comp]
  unitObj := []
  assoc L₁ L₂ L₃ :=
    ⟨castHom C.toSmallCat rfl (congrArg (evalList C) (List.append_assoc L₁ L₂ L₃)) (C.id _),
     castHom C.toSmallCat rfl (congrArg (evalList C) (List.append_assoc L₁ L₂ L₃).symm) (C.id _),
     by rw [castHom_id_comp, castHom_trans]; rfl,
     by rw [castHom_id_comp, castHom_trans]; rfl⟩
  assoc_nat {L₁ L₁' L₂ L₂' L₃ L₃'} f g h := by
    dsimp [catIso_cast]
    have hL := muList_assoc C L₁ L₂ L₃
    have hR := muList_assoc C L₁' L₂' L₃'
    have hass := List.append_assoc L₁ L₂ L₃
    have hass' := List.append_assoc L₁' L₂' L₃'
    have hStep :
        C.comp (C.comp (muList C (L₁' ++ L₂') L₃').hom
          (C.tensorMap (muList C L₁' L₂').hom (C.id (evalList C L₃'))))
          (C.tensorMap (C.tensorMap f g) h) =
        C.comp (castHom C.toSmallCat rfl (congrArg (evalList C) hass'.symm)
          (C.comp (muList C L₁' (L₂' ++ L₃')).hom
            (C.tensorMap (C.id (evalList C L₁')) (muList C L₂' L₃').hom)))
          (C.comp (C.tensorMap f (C.tensorMap g h))
            (C.assoc (evalList C L₁) (evalList C L₂) (evalList C L₃)).hom) := by
      rw [hR]
      have hcast : ∀ (X Y Z W : C.Obj) (heq : Y = Z) (u : C.Hom X Y) (v : C.Hom W X),
          C.comp (castHom C.toSmallCat rfl heq u) v = castHom C.toSmallCat rfl heq (C.comp u v) := by
        intro _ _ _ _ heq _ _; cases heq; rfl
      rw [hcast, hcast]
      congr 1
      rw [C.comp_assoc, C.comp_assoc, C.assoc_nat]
      exact (C.comp_assoc _ _ _).symm
    have h1 : C.comp (C.comp (muList C (L₁' ++ L₂') L₃').hom
                (C.comp (C.tensorMap (C.comp (muList C L₁' L₂').hom
                  (C.comp (C.tensorMap f g) (muList C L₁ L₂).inv)) h)
                  (muList C (L₁ ++ L₂) L₃).inv))
                (C.comp (muList C (L₁ ++ L₂) L₃).hom
                  (C.tensorMap (muList C L₁ L₂).hom (C.id (evalList C L₃)))) =
              C.comp (C.comp (muList C (L₁' ++ L₂') L₃').hom
                (C.tensorMap (muList C L₁' L₂').hom (C.id (evalList C L₃'))))
                (C.tensorMap (C.tensorMap f g) h) := by
      rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (muList C (L₁ ++ L₂) L₃).inv,
          (muList C (L₁ ++ L₂) L₃).inv_hom, C.id_comp, ← C.tensor_comp, C.comp_id,
          C.comp_assoc (muList C L₁' L₂').hom, C.comp_assoc (C.tensorMap f g),
          (muList C L₁ L₂).inv_hom, C.comp_id,
          C.comp_assoc (muList C (L₁' ++ L₂') L₃').hom, ← C.tensor_comp, C.id_comp]
    have h2 : C.comp (C.comp (muList C L₁' (L₂' ++ L₃')).hom
                (C.comp (C.tensorMap f (C.comp (muList C L₂' L₃').hom
                  (C.comp (C.tensorMap g h) (muList C L₂ L₃).inv)))
                  (muList C L₁ (L₂ ++ L₃)).inv))
                (C.comp (muList C L₁ (L₂ ++ L₃)).hom
                  (C.comp (C.tensorMap (C.id (evalList C L₁)) (muList C L₂ L₃).hom)
                    (C.assoc (evalList C L₁) (evalList C L₂) (evalList C L₃)).hom)) =
              C.comp (C.comp (muList C L₁' (L₂' ++ L₃')).hom
                (C.tensorMap (C.id (evalList C L₁')) (muList C L₂' L₃').hom))
                (C.comp (C.tensorMap f (C.tensorMap g h))
                  (C.assoc (evalList C L₁) (evalList C L₂) (evalList C L₃)).hom) := by
      rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (muList C L₁ (L₂ ++ L₃)).inv,
          (muList C L₁ (L₂ ++ L₃)).inv_hom, C.id_comp,
          ← C.comp_assoc (C.tensorMap f _), ← C.tensor_comp,
          C.comp_id, C.comp_assoc (muList C L₂' L₃').hom, C.comp_assoc (C.tensorMap g h),
          (muList C L₂ L₃).inv_hom, C.comp_id,
          C.comp_assoc (muList C L₁' (L₂' ++ L₃')).hom,
          ← C.comp_assoc (C.tensorMap (C.id (evalList C L₁')) _), ← C.tensor_comp, C.id_comp]
    let eR := catIso_comp (muList C (L₁ ++ L₂) L₃)
      ⟨C.tensorMap (muList C L₁ L₂).hom (C.id (evalList C L₃)),
       C.tensorMap (muList C L₁ L₂).inv (C.id (evalList C L₃)),
       by rw [← C.tensor_comp, (muList C L₁ L₂).inv_hom, C.id_comp, C.tensor_id],
       by rw [← C.tensor_comp, (muList C L₁ L₂).hom_inv, C.id_comp, C.tensor_id]⟩
    apply catIso_cancel_right eR
    dsimp [eR, catIso_comp]
    rw [C.comp_assoc, h1, hStep, hL]
    have hXY : evalList C ((L₁ ++ L₂) ++ L₃) = evalList C (L₁ ++ (L₂ ++ L₃)) := congrArg (evalList C) hass
    have hXY' : evalList C ((L₁' ++ L₂') ++ L₃') = evalList C (L₁' ++ (L₂' ++ L₃')) := congrArg (evalList C) hass'
    have hfin : ∀ {A B A' B' W : C.Obj} (h1 : A = B) (h2 : A' = B')
        (u : C.Hom A A') (v : C.Hom B B') (w : C.Hom W B),
        C.comp u (castHom C.toSmallCat rfl h1.symm w) =
          castHom C.toSmallCat rfl h2.symm (C.comp v w) →
        C.comp (castHom C.toSmallCat rfl h2 (C.id A'))
          (C.comp u (castHom C.toSmallCat rfl h1.symm w)) =
        C.comp v (C.comp (castHom C.toSmallCat rfl h1 (C.id A))
          (castHom C.toSmallCat rfl h1.symm w)) := by
      intro _ _ _ _ _ h1 h2 _ _ _ heq
      cases h1; cases h2
      dsimp [castHom] at heq ⊢
      rw [C.id_comp, C.id_comp, heq]
    -- Wait: let's match directly using `h2`!
    have hmatch : ∀ {A B A' B' W : C.Obj} (h1 : A = B) (h2 : A' = B')
        (u : C.Hom B B') (w : C.Hom W B) (lhs : C.Hom W B'),
        C.comp u w = lhs →
        C.comp (castHom C.toSmallCat rfl h2 (C.id A')) (castHom C.toSmallCat rfl h2.symm lhs) =
        C.comp (C.comp u (castHom C.toSmallCat rfl h1 (C.id A))) (castHom C.toSmallCat rfl h1.symm w) := by
      intro _ _ _ _ _ h1 h2 _ _ _ heq
      cases h1; cases h2
      dsimp [castHom] at heq ⊢
      rw [C.id_comp, C.comp_id, heq]
    have hcastc : ∀ {X Y Z W : C.Obj} (heq : Y = Z) (u : C.Hom X Y) (v : C.Hom W X),
        C.comp (castHom C.toSmallCat rfl heq u) v = castHom C.toSmallCat rfl heq (C.comp u v) := by
      intro _ _ _ _ heq _ _; cases heq; rfl
    rw [hcastc (congrArg (evalList C) hass'.symm)]
    exact hmatch hXY hXY' _ _ _ (by rw [h2, C.comp_assoc])
  leftUnitor L := ⟨C.id (evalList C L), C.id (evalList C L), C.id_comp _, C.id_comp _⟩
  leftUnitor_nat {L L'} f := by
    dsimp [muList, evalList]
    rw [C.id_comp, C.comp_id, ← C.comp_assoc, C.leftUnitor_nat, C.comp_assoc,
        (C.leftUnitor (evalList C L)).hom_inv, C.comp_id]
  rightUnitor L :=
    ⟨castHom C.toSmallCat rfl (congrArg (evalList C) (List.append_nil L)) (C.id _),
     castHom C.toSmallCat rfl (congrArg (evalList C) (List.append_nil L).symm) (C.id _),
     by rw [castHom_id_comp, castHom_trans]; rfl,
     by rw [castHom_id_comp, castHom_trans]; rfl⟩
  rightUnitor_nat {L L'} f := by
    dsimp [catIso_cast]
    have h1 := muList_right_nil C L
    have h2 := muList_right_nil C L'
    have hnil := List.append_nil L
    have hnil' := List.append_nil L'
    have hstep : C.comp (C.rightUnitor (evalList C L')).hom
                   (C.comp (C.tensorMap f (C.id C.unitObj)) (C.rightUnitor (evalList C L)).inv) = f := by
      rw [← C.comp_assoc, C.rightUnitor_nat, C.comp_assoc,
          (C.rightUnitor (evalList C L)).hom_inv, C.comp_id]
    have h1inv : (muList C L []).inv =
        castHom C.toSmallCat (congrArg (evalList C) hnil.symm) rfl
          (C.rightUnitor (evalList C L)).inv := by
      apply catIso_cancel_left (muList C L [])
      rw [(muList C L []).hom_inv, h1]
      have hX : evalList C (L ++ []) = evalList C L := congrArg (evalList C) hnil
      have hgen : ∀ {A B : C.Obj} (h : A = B) (e : CatIso C.toSmallCat (C.tensorObj B C.unitObj) B),
          C.comp (castHom C.toSmallCat rfl h.symm e.hom) (castHom C.toSmallCat h.symm rfl e.inv) =
            C.id A := by
        intro _ _ h e; cases h; exact e.hom_inv
      exact (hgen hX (C.rightUnitor (evalList C L))).symm
    rw [h2, h1inv]
    have hgen2 : ∀ {A B A' B' : C.Obj} (h1 : A = B) (h2 : A' = B')
        (rinv : C.Hom B (C.tensorObj B C.unitObj))
        (r' : C.Hom (C.tensorObj B' C.unitObj) B') (f : C.Hom B B')
        (t : C.Hom (C.tensorObj B C.unitObj) (C.tensorObj B' C.unitObj)),
        C.comp r' (C.comp t rinv) = f →
        C.comp (castHom C.toSmallCat rfl h2 (C.id A'))
          (C.comp (castHom C.toSmallCat rfl h2.symm r')
            (C.comp t (castHom C.toSmallCat h1.symm rfl rinv))) =
        C.comp f (castHom C.toSmallCat rfl h1 (C.id A)) := by
      intro _ _ _ _ h1 h2 _ _ _ _ heq
      cases h1; cases h2
      dsimp [castHom] at heq ⊢
      rw [C.id_comp, C.comp_id, heq]
    dsimp [evalList]
    exact hgen2 (congrArg (evalList C) hnil) (congrArg (evalList C) hnil') _ _ _ _ hstep
  pentagon L₁ L₂ L₃ L₄ := by
    dsimp [catIso_cast]
    have h1 := congrArg (evalList C) (List.append_assoc L₁ L₂ L₃)
    have h2 := congrArg (evalList C) (List.append_assoc L₂ L₃ L₄)
    have hL : C.comp (muList C L₁ (L₂ ++ (L₃ ++ L₄))).hom
                (C.comp (C.tensorMap (C.id (evalList C L₁)) (castHom C.toSmallCat rfl h2 (C.id _)))
                  (muList C L₁ ((L₂ ++ L₃) ++ L₄)).inv) =
              castHom C.toSmallCat rfl (congrArg (evalList C) (congrArg (L₁ ++ ·) (List.append_assoc L₂ L₃ L₄)))
                (C.id (evalList C (L₁ ++ ((L₂ ++ L₃) ++ L₄)))) := by
      have ha := List.append_assoc L₂ L₃ L₄
      have hgen : ∀ {A B : List C.Obj} (h : A = B),
          C.comp (muList C L₁ B).hom
            (C.comp (C.tensorMap (C.id (evalList C L₁))
              (castHom C.toSmallCat rfl (congrArg (evalList C) h) (C.id (evalList C A))))
              (muList C L₁ A).inv) =
          castHom C.toSmallCat rfl (congrArg (evalList C) (congrArg (L₁ ++ ·) h))
            (C.id (evalList C (L₁ ++ A))) := by
        intro _ _ h; cases h; dsimp [castHom]; rw [C.tensor_id, C.id_comp, (muList C L₁ _).hom_inv]
      exact hgen ha
    have hR : C.comp (muList C (L₁ ++ (L₂ ++ L₃)) L₄).hom
                (C.comp (C.tensorMap (castHom C.toSmallCat rfl h1 (C.id _)) (C.id (evalList C L₄)))
                  (muList C ((L₁ ++ L₂) ++ L₃) L₄).inv) =
              castHom C.toSmallCat rfl (congrArg (evalList C) (congrArg (· ++ L₄) (List.append_assoc L₁ L₂ L₃)))
                (C.id (evalList C (((L₁ ++ L₂) ++ L₃) ++ L₄))) := by
      have ha := List.append_assoc L₁ L₂ L₃
      have hgen : ∀ {A B : List C.Obj} (h : A = B),
          C.comp (muList C B L₄).hom
            (C.comp (C.tensorMap (castHom C.toSmallCat rfl (congrArg (evalList C) h) (C.id (evalList C A)))
              (C.id (evalList C L₄)))
              (muList C A L₄).inv) =
          castHom C.toSmallCat rfl (congrArg (evalList C) (congrArg (· ++ L₄) h))
            (C.id (evalList C (A ++ L₄))) := by
        intro _ _ h; cases h; dsimp [castHom]; rw [C.tensor_id, C.id_comp, (muList C _ L₄).hom_inv]
      exact hgen ha
    rw [hL, hR, castHom_id_comp, castHom_id_comp, castHom_trans, castHom_id_comp, castHom_trans, castHom_trans]
  triangle L₁ L₂ := by
    dsimp [catIso_cast, catIso_id]
    rw [C.tensor_id, C.id_comp, (muList C L₁ L₂).hom_inv]
    have hgen : ∀ {A B : List C.Obj} (h : A = B),
        C.comp (muList C B L₂).hom
          (C.comp (C.tensorMap (castHom C.toSmallCat rfl (congrArg (evalList C) h) (C.id (evalList C A)))
            (C.id (evalList C L₂)))
            (muList C A L₂).inv) =
        castHom C.toSmallCat rfl (congrArg (evalList C) (congrArg (· ++ L₂) h))
          (C.id (evalList C (A ++ L₂))) := by
      intro _ _ h; cases h; dsimp [castHom]; rw [C.tensor_id, C.id_comp, (muList C _ L₂).hom_inv]
    rw [hgen (List.append_nil L₁), C.id_comp]
  tensor_assoc_strict := List.append_assoc
  unit_tensor_strict _ := rfl
  tensor_unit_strict := List.append_nil
  assoc_strict L₁ L₂ L₃ := by
    dsimp [catIso_cast]
    have hgen : ∀ {A B : List C.Obj} (h : A = B),
        castHom C.toSmallCat rfl (congrArg (evalList C) h) (C.id (evalList C A)) =
        @castHom { Obj := List C.Obj, Hom := fun X Y => C.Hom (evalList C X) (evalList C Y),
                   id := fun X => C.id (evalList C X), comp := fun g f => C.comp g f,
                   id_comp := C.id_comp, comp_id := C.comp_id, comp_assoc := C.comp_assoc }
          A A A B rfl h (C.id (evalList C A)) := by
      intro _ _ h; cases h; rfl
    exact hgen (List.append_assoc L₁ L₂ L₃)
  leftUnitor_strict _ := rfl
  rightUnitor_strict L := by
    dsimp [catIso_cast]
    have hgen : ∀ {A B : List C.Obj} (h : A = B),
        castHom C.toSmallCat rfl (congrArg (evalList C) h) (C.id (evalList C A)) =
        @castHom { Obj := List C.Obj, Hom := fun X Y => C.Hom (evalList C X) (evalList C Y),
                   id := fun X => C.id (evalList C X), comp := fun g f => C.comp g f,
                   id_comp := C.id_comp, comp_id := C.comp_id, comp_assoc := C.comp_assoc }
          A A A B rfl h (C.id (evalList C A)) := by
      intro _ _ h; cases h; rfl
    exact hgen (List.append_nil L)

-- Strictify the pseudomodule `P` over `strictifyMonCat C`
private def evalListAct {C : MonCat.{u}} (P : Pseudomodule C) : List C.Obj → P.M.Obj → P.M.Obj
  | [], X => X
  | A :: L, X => P.actObj A (evalListAct P L X)

private abbrev evalPair {C : MonCat.{u}} (P : Pseudomodule C) (p : List C.Obj × P.M.Obj) : P.M.Obj :=
  evalListAct P p.1 p.2

private def phiList {C : MonCat.{u}} (P : Pseudomodule C) :
    (L₁ L₂ : List C.Obj) → (X : P.M.Obj) →
      CatIso P.M (P.actObj (evalList C L₁) (evalPair P (L₂, X)))
        (evalPair P (L₁ ++ L₂, X))
  | [], L₂, X => P.mUnit (evalPair P (L₂, X))
  | A :: L₁, L₂, X =>
      let p := phiList P L₁ L₂ X
      let t : CatIso P.M
          (P.actObj A (P.actObj (evalList C L₁) (evalPair P (L₂, X))))
          (P.actObj A (evalPair P (L₁ ++ L₂, X))) :=
        ⟨P.actMap (C.id A) p.hom, P.actMap (C.id A) p.inv,
          by rw [← P.act_comp, C.id_comp, p.inv_hom, P.act_id],
          by rw [← P.act_comp, C.id_comp, p.hom_inv, P.act_id]⟩
      catIso_comp t (P.mAssoc A (evalList C L₁) (evalPair P (L₂, X)))

private lemma phiList_assoc {C : MonCat.{u}} (P : Pseudomodule C)
    (L₁ L₂ L₃ : List C.Obj) (X : P.M.Obj) :
    P.M.comp (phiList P (L₁ ++ L₂) L₃ X).hom
      (P.actMap (muList C L₁ L₂).hom (P.M.id (evalPair P (L₃, X)))) =
      castHom P.M rfl (congrArg (fun L => evalPair P (L, X)) (List.append_assoc L₁ L₂ L₃).symm)
        (P.M.comp (phiList P L₁ (L₂ ++ L₃) X).hom
          (P.M.comp (P.actMap (C.id (evalList C L₁)) (phiList P L₂ L₃ X).hom)
            (P.mAssoc (evalList C L₁) (evalList C L₂) (evalPair P (L₃, X))).hom)) := by
  induction L₁ with
  | nil =>
      dsimp [phiList, muList, evalList, castHom]
      rw [← P.M.comp_assoc, P.mUnit_nat, P.M.comp_assoc, left_module_triangle]
  | cons A L₁ ih =>
      dsimp [phiList, muList, catIso_comp, evalList, evalPair, evalListAct]
      have hcast_t : ∀ {Y Z W : P.M.Obj} (h : Z = W) (u : P.M.Hom Y Z),
          P.actMap (C.id A) (castHom P.M rfl h u) =
            castHom P.M rfl (congrArg (P.actObj A) h) (P.actMap (C.id A) u) := by
        intro _ _ _ h _; cases h; rfl
      have hcast_c : ∀ {Y Z W V : P.M.Obj} (h : W = V) (g : P.M.Hom Z W) (f : P.M.Hom Y Z),
          P.M.comp (castHom P.M rfl h g) f = castHom P.M rfl h (P.M.comp g f) := by
        intro _ _ _ _ h _ _; cases h; rfl
      have hL : P.M.comp (P.M.comp (P.actMap (C.id A) (phiList P (L₁ ++ L₂) L₃ X).hom)
                  (P.mAssoc A (evalList C (L₁ ++ L₂)) (evalPair P (L₃, X))).hom)
                  (P.actMap (C.comp (C.tensorMap (C.id A) (muList C L₁ L₂).hom)
                    (C.assoc A (evalList C L₁) (evalList C L₂)).hom) (P.M.id (evalPair P (L₃, X)))) =
                P.M.comp (P.actMap (C.id A)
                  (P.M.comp (phiList P (L₁ ++ L₂) L₃ X).hom
                    (P.actMap (muList C L₁ L₂).hom (P.M.id (evalPair P (L₃, X))))))
                  (P.M.comp (P.mAssoc A (C.tensorObj (evalList C L₁) (evalList C L₂)) (evalPair P (L₃, X))).hom
                    (P.actMap (C.assoc A (evalList C L₁) (evalList C L₂)).hom (P.M.id (evalPair P (L₃, X))))) := by
        have hsplit : P.actMap (C.comp (C.tensorMap (C.id A) (muList C L₁ L₂).hom)
                        (C.assoc A (evalList C L₁) (evalList C L₂)).hom) (P.M.id (evalPair P (L₃, X))) =
                      P.M.comp (P.actMap (C.tensorMap (C.id A) (muList C L₁ L₂).hom) (P.M.id (evalPair P (L₃, X))))
                        (P.actMap (C.assoc A (evalList C L₁) (evalList C L₂)).hom (P.M.id (evalPair P (L₃, X)))) := by
          rw [← P.act_comp, P.M.id_comp]
        rw [hsplit, ← P.M.comp_assoc (P.M.comp _ _), P.M.comp_assoc (P.actMap (C.id A) _),
            P.mAssoc_nat, ← P.M.comp_assoc (P.actMap (C.id A) _), ← P.act_comp, C.id_comp,
            P.M.comp_assoc]
      rw [hL, ih, hcast_t, hcast_c]
      congr 1
      have has : ∀ {Y Z W : P.M.Obj} (u : P.M.Hom Z W) (v : P.M.Hom Y Z),
          P.actMap (C.id A) (P.M.comp u v) = P.M.comp (P.actMap (C.id A) u) (P.actMap (C.id A) v) :=
        fun u v => by rw [← P.act_comp, C.id_comp]
      rw [has, has,
          P.M.comp_assoc, P.M.comp_assoc, P.mPentagon,
          ← P.M.comp_assoc (P.actMap (C.id A) (P.actMap (C.id _) _)),
          ← P.M.comp_assoc (P.actMap (C.id A) (phiList P L₁ (L₂ ++ L₃) X).hom),
          P.M.comp_assoc (P.actMap (C.id A) _),
          ← P.mAssoc_nat (C.id A) (C.id (evalList C L₁)) (phiList P L₂ L₃ X).hom,
          ← P.M.comp_assoc (P.actMap (C.id A) (phiList P L₁ (L₂ ++ L₃) X).hom),
          P.M.comp_assoc, P.M.comp_assoc, P.M.comp_assoc]
      rw [C.tensor_id A (evalList C L₁)]

private abbrev strictifyModule {C : MonCat.{u}} (P : Pseudomodule C) :
    StrictModule (strictifyMonCat C) where
  M :=
    { Obj := List C.Obj × P.M.Obj
      Hom p₁ p₂ := P.M.Hom (evalPair P p₁) (evalPair P p₂)
      id p := P.M.id (evalPair P p)
      comp g f := P.M.comp g f
      id_comp := P.M.id_comp
      comp_id := P.M.comp_id
      comp_assoc := P.M.comp_assoc }
  actObj L p := (L ++ p.1, p.2)
  actMap {L₁ L₁'} {p₁ p₂} f u :=
    P.M.comp (phiList P L₁' p₂.1 p₂.2).hom
      (P.M.comp (P.actMap f u) (phiList P L₁ p₁.1 p₁.2).inv)
  act_id L p := by
    rw [P.act_id, P.M.id_comp, (phiList P L p.1 p.2).hom_inv]
  act_comp f' f u' u := by
    rw [P.act_comp, P.M.comp_assoc, P.M.comp_assoc,
        P.M.comp_assoc (P.actMap f' u'), ← P.M.comp_assoc (phiList P _ _ _).inv,
        (phiList P _ _ _).inv_hom, P.M.id_comp]
  mAssoc L₁ L₂ p :=
    ⟨castHom P.M rfl (congrArg (fun L => evalPair P (L, p.2)) (List.append_assoc L₁ L₂ p.1)) (P.M.id _),
     castHom P.M rfl (congrArg (fun L => evalPair P (L, p.2)) (List.append_assoc L₁ L₂ p.1).symm) (P.M.id _),
     by rw [castHom_id_comp, castHom_trans]; rfl,
     by rw [castHom_id_comp, castHom_trans]; rfl⟩
  mAssoc_nat {L₁ L₁' L₂ L₂'} {p p'} f g u := by
    dsimp [catIso_cast]
    have hL := phiList_assoc P L₁ L₂ p.1 p.2
    have hR := phiList_assoc P L₁' L₂' p'.1 p'.2
    have hass := List.append_assoc L₁ L₂ p.1
    have hass' := List.append_assoc L₁' L₂' p'.1
    have hStep :
        P.M.comp (P.M.comp (phiList P (L₁' ++ L₂') p'.1 p'.2).hom
          (P.actMap (muList C L₁' L₂').hom (P.M.id (evalPair P (p'.1, p'.2)))))
          (P.actMap (C.tensorMap f g) u) =
        P.M.comp (castHom P.M rfl (congrArg (fun L => evalPair P (L, p'.2)) hass'.symm)
          (P.M.comp (phiList P L₁' (L₂' ++ p'.1) p'.2).hom
            (P.actMap (C.id (evalList C L₁')) (phiList P L₂' p'.1 p'.2).hom)))
          (P.M.comp (P.actMap f (P.actMap g u))
            (P.mAssoc (evalList C L₁) (evalList C L₂) (evalPair P (p.1, p.2))).hom) := by
      rw [hR]
      have hcast : ∀ (X Y Z W : P.M.Obj) (heq : Y = Z) (a : P.M.Hom X Y) (b : P.M.Hom W X),
          P.M.comp (castHom P.M rfl heq a) b = castHom P.M rfl heq (P.M.comp a b) := by
        intro _ _ _ _ heq _ _; cases heq; rfl
      rw [hcast, hcast]
      congr 1
      rw [P.M.comp_assoc, P.M.comp_assoc, P.mAssoc_nat]
      exact (P.M.comp_assoc _ _ _).symm
    have h1 : P.M.comp (P.M.comp (phiList P (L₁' ++ L₂') p'.1 p'.2).hom
                (P.M.comp (P.actMap (C.comp (muList C L₁' L₂').hom
                  (C.comp (C.tensorMap f g) (muList C L₁ L₂).inv)) u)
                  (phiList P (L₁ ++ L₂) p.1 p.2).inv))
                (P.M.comp (phiList P (L₁ ++ L₂) p.1 p.2).hom
                  (P.actMap (muList C L₁ L₂).hom (P.M.id (evalPair P (p.1, p.2))))) =
              P.M.comp (P.M.comp (phiList P (L₁' ++ L₂') p'.1 p'.2).hom
                (P.actMap (muList C L₁' L₂').hom (P.M.id (evalPair P (p'.1, p'.2)))))
                (P.actMap (C.tensorMap f g) u) := by
      rw [P.M.comp_assoc, P.M.comp_assoc, ← P.M.comp_assoc (phiList P (L₁ ++ L₂) p.1 p.2).inv,
          (phiList P (L₁ ++ L₂) p.1 p.2).inv_hom, P.M.id_comp, ← P.act_comp, P.M.comp_id,
          C.comp_assoc (muList C L₁' L₂').hom, C.comp_assoc (C.tensorMap f g),
          (muList C L₁ L₂).inv_hom, C.comp_id,
          P.M.comp_assoc (phiList P (L₁' ++ L₂') p'.1 p'.2).hom, ← P.act_comp, P.M.id_comp]
    have h2 : P.M.comp (P.M.comp (phiList P L₁' (L₂' ++ p'.1) p'.2).hom
                (P.M.comp (P.actMap f (P.M.comp (phiList P L₂' p'.1 p'.2).hom
                  (P.M.comp (P.actMap g u) (phiList P L₂ p.1 p.2).inv)))
                  (phiList P L₁ (L₂ ++ p.1) p.2).inv))
                (P.M.comp (phiList P L₁ (L₂ ++ p.1) p.2).hom
                  (P.M.comp (P.actMap (C.id (evalList C L₁)) (phiList P L₂ p.1 p.2).hom)
                    (P.mAssoc (evalList C L₁) (evalList C L₂) (evalPair P (p.1, p.2))).hom)) =
              P.M.comp (P.M.comp (phiList P L₁' (L₂' ++ p'.1) p'.2).hom
                (P.actMap (C.id (evalList C L₁')) (phiList P L₂' p'.1 p'.2).hom))
                (P.M.comp (P.actMap f (P.actMap g u))
                  (P.mAssoc (evalList C L₁) (evalList C L₂) (evalPair P (p.1, p.2))).hom) := by
      rw [P.M.comp_assoc, P.M.comp_assoc, ← P.M.comp_assoc (phiList P L₁ (L₂ ++ p.1) p.2).inv,
          (phiList P L₁ (L₂ ++ p.1) p.2).inv_hom, P.M.id_comp,
          ← P.M.comp_assoc (P.actMap f _), ← P.act_comp,
          C.comp_id, P.M.comp_assoc (phiList P L₂' p'.1 p'.2).hom, P.M.comp_assoc (P.actMap g u),
          (phiList P L₂ p.1 p.2).inv_hom, P.M.comp_id,
          P.M.comp_assoc (phiList P L₁' (L₂' ++ p'.1) p'.2).hom,
          ← P.M.comp_assoc (P.actMap (C.id (evalList C L₁')) _), ← P.act_comp, C.id_comp]
    let eR := catIso_comp (phiList P (L₁ ++ L₂) p.1 p.2)
      ⟨P.actMap (muList C L₁ L₂).hom (P.M.id (evalPair P (p.1, p.2))),
       P.actMap (muList C L₁ L₂).inv (P.M.id (evalPair P (p.1, p.2))),
       by rw [← P.act_comp, (muList C L₁ L₂).inv_hom, P.M.id_comp, P.act_id],
       by rw [← P.act_comp, (muList C L₁ L₂).hom_inv, P.M.id_comp, P.act_id]⟩
    apply catIso_cancel_right eR
    dsimp [eR, catIso_comp]
    rw [P.M.comp_assoc, h1, hStep, hL]
    have hXY : evalPair P ((L₁ ++ L₂) ++ p.1, p.2) = evalPair P (L₁ ++ (L₂ ++ p.1), p.2) :=
      congrArg (fun L => evalPair P (L, p.2)) hass
    have hXY' : evalPair P ((L₁' ++ L₂') ++ p'.1, p'.2) = evalPair P (L₁' ++ (L₂' ++ p'.1), p'.2) :=
      congrArg (fun L => evalPair P (L, p'.2)) hass'
    have hmatch : ∀ {A B A' B' W : P.M.Obj} (h1 : A = B) (h2 : A' = B')
        (u : P.M.Hom B B') (w : P.M.Hom W B) (lhs : P.M.Hom W B'),
        P.M.comp u w = lhs →
        P.M.comp (castHom P.M rfl h2 (P.M.id A')) (castHom P.M rfl h2.symm lhs) =
        P.M.comp (P.M.comp u (castHom P.M rfl h1 (P.M.id A))) (castHom P.M rfl h1.symm w) := by
      intro _ _ _ _ _ h1 h2 _ _ _ heq
      cases h1; cases h2
      dsimp [castHom] at heq ⊢
      rw [P.M.id_comp, P.M.comp_id, heq]
    have hcastc : ∀ {X Y Z W : P.M.Obj} (heq : Y = Z) (a : P.M.Hom X Y) (b : P.M.Hom W X),
        P.M.comp (castHom P.M rfl heq a) b = castHom P.M rfl heq (P.M.comp a b) := by
      intro _ _ _ _ heq _ _; cases heq; rfl
    rw [hcastc (congrArg (fun L => evalPair P (L, p'.2)) hass'.symm)]
    exact hmatch hXY hXY' _ _ _ (by rw [h2, P.M.comp_assoc])
  mUnit p := ⟨P.M.id (evalPair P p), P.M.id (evalPair P p), P.M.id_comp _, P.M.id_comp _⟩
  mUnit_nat {p p'} u := by
    dsimp [phiList, evalList]
    rw [P.M.id_comp, P.M.comp_id, ← P.M.comp_assoc, P.mUnit_nat, P.M.comp_assoc,
        (P.mUnit (evalPair P p)).hom_inv, P.M.comp_id]
  mPentagon L₁ L₂ L₃ p := by
    dsimp [catIso_cast]
    have hgenL : ∀ {A B : List C.Obj} (h : A = B),
        P.M.comp (phiList P L₁ B p.2).hom
          (P.M.comp (P.actMap (C.id (evalList C L₁))
            (castHom P.M rfl (congrArg (fun L => evalPair P (L, p.2)) h) (P.M.id (evalPair P (A, p.2)))))
            (phiList P L₁ A p.2).inv) =
        castHom P.M rfl (congrArg (fun L => evalPair P (L, p.2)) (congrArg (L₁ ++ ·) h))
          (P.M.id (evalPair P (L₁ ++ A, p.2))) := by
      intro _ _ h; cases h; dsimp [castHom]; rw [P.act_id, P.M.id_comp, (phiList P L₁ _ p.2).hom_inv]
    have hgenR : ∀ {A B : List C.Obj} (h : A = B),
        P.M.comp (phiList P B p.1 p.2).hom
          (P.M.comp (P.actMap (castHom C.toSmallCat rfl (congrArg (evalList C) h) (C.id (evalList C A)))
            (P.M.id (evalPair P p)))
            (phiList P A p.1 p.2).inv) =
        castHom P.M rfl (congrArg (fun L => evalPair P (L, p.2)) (congrArg (· ++ p.1) h))
          (P.M.id (evalPair P (A ++ p.1, p.2))) := by
      intro _ _ h; cases h; dsimp [castHom]; rw [P.act_id, P.M.id_comp, (phiList P _ p.1 p.2).hom_inv]
    rw [hgenL (List.append_assoc L₂ L₃ p.1), hgenR (List.append_assoc L₁ L₂ L₃),
        castHom_id_comp, castHom_id_comp, castHom_trans, castHom_id_comp, castHom_trans, castHom_trans]
  mTriangle L p := by
    dsimp [catIso_cast, catIso_id]
    rw [P.act_id, P.M.id_comp, (phiList P L p.1 p.2).hom_inv]
    have hgenR : ∀ {A B : List C.Obj} (h : A = B),
        P.M.comp (phiList P B p.1 p.2).hom
          (P.M.comp (P.actMap (castHom C.toSmallCat rfl (congrArg (evalList C) h) (C.id (evalList C A)))
            (P.M.id (evalPair P p)))
            (phiList P A p.1 p.2).inv) =
        castHom P.M rfl (congrArg (fun L => evalPair P (L, p.2)) (congrArg (· ++ p.1) h))
          (P.M.id (evalPair P (A ++ p.1, p.2))) := by
      intro _ _ h; cases h; dsimp [castHom]; rw [P.act_id, P.M.id_comp, (phiList P _ p.1 p.2).hom_inv]
    rw [hgenR (List.append_nil L), P.M.id_comp]
  act_assoc_strict L₁ L₂ p := by
    dsimp; rw [List.append_assoc]
  act_unit_strict _ := rfl
  mAssoc_strict L₁ L₂ p := by
    dsimp [catIso_cast]
    have hgen : ∀ {A B : List C.Obj} (h : A = B),
        castHom P.M rfl (congrArg (fun L => evalPair P (L, p.2)) h) (P.M.id (evalPair P (A, p.2))) =
        @castHom { Obj := List C.Obj × P.M.Obj, Hom := fun X Y => P.M.Hom (evalPair P X) (evalPair P Y),
                   id := fun X => P.M.id (evalPair P X), comp := fun g f => P.M.comp g f,
                   id_comp := P.M.id_comp, comp_id := P.M.comp_id, comp_assoc := P.M.comp_assoc }
          (A, p.2) (A, p.2) (A, p.2) (B, p.2) rfl (congrArg (fun L => (L, p.2)) h)
          (P.M.id (evalPair P (A, p.2))) := by
      intro _ _ h; cases h; rfl
    exact hgen (List.append_assoc L₁ L₂ p.1)
  mUnit_strict _ := rfl

private def strictifyMonEquiv (C : MonCat.{u}) :
    StrongMonEquiv C (strictifyMonCat C).toMonCat where
  toFun :=
    { obj A := [A]
      map {A A'} f := C.tensorMap f (C.id C.unitObj)
      map_id A := C.tensor_id A C.unitObj
      map_comp g f := by dsimp [evalList]; rw [← C.tensor_comp, C.id_comp] }
  invFun :=
    { obj L := evalList C L
      map f := f
      map_id _ := rfl
      map_comp _ _ := rfl }
  unitIso A := catIso_symm (C.rightUnitor A)
  unitIso_nat {A A'} f := by
    dsimp [catIso_symm, evalList]
    apply catIso_cancel_left (C.rightUnitor A')
    rw [← C.comp_assoc, (C.rightUnitor A').hom_inv, C.id_comp,
        ← C.comp_assoc, C.rightUnitor_nat, C.comp_assoc,
        (C.rightUnitor A).hom_inv, C.comp_id]
  counitIso L :=
    ⟨(C.rightUnitor (evalList C L)).hom, (C.rightUnitor (evalList C L)).inv,
     (C.rightUnitor (evalList C L)).inv_hom, (C.rightUnitor (evalList C L)).hom_inv⟩
  counitIso_nat {L L'} f := C.rightUnitor_nat f
  eps :=
    ⟨(C.rightUnitor C.unitObj).inv, (C.rightUnitor C.unitObj).hom,
     (C.rightUnitor C.unitObj).hom_inv, (C.rightUnitor C.unitObj).inv_hom⟩
  mu A B :=
    ⟨C.comp (C.rightUnitor (C.tensorObj A B)).inv (C.tensorMap (C.id A) (C.rightUnitor B).hom),
     C.comp (C.tensorMap (C.id A) (C.rightUnitor B).inv) (C.rightUnitor (C.tensorObj A B)).hom,
     by
       dsimp [evalList]
       rw [C.comp_assoc, ← C.comp_assoc (C.rightUnitor (C.tensorObj A B)).hom,
           (C.rightUnitor (C.tensorObj A B)).hom_inv, C.id_comp,
           ← C.tensor_comp, C.id_comp, (C.rightUnitor B).inv_hom, C.tensor_id],
     by
       dsimp [evalList]
       rw [C.comp_assoc, ← C.comp_assoc (C.tensorMap (C.id A) (C.rightUnitor B).hom),
           ← C.tensor_comp, C.id_comp, (C.rightUnitor B).hom_inv, C.tensor_id, C.id_comp,
           (C.rightUnitor (C.tensorObj A B)).inv_hom]⟩
  mu_nat {A A' B B'} f g := by
    dsimp [catIso_comp, catIso_symm, evalList]
    let eR : CatIso C.toSmallCat (C.tensorObj (C.tensorObj A C.unitObj) (C.tensorObj B C.unitObj))
        (C.tensorObj A (C.tensorObj B C.unitObj)) := muList C [A] [B]
    let eL : CatIso C.toSmallCat (C.tensorObj (C.tensorObj A' C.unitObj) (C.tensorObj B' C.unitObj))
        (C.tensorObj A' (C.tensorObj B' C.unitObj)) := muList C [A'] [B']
    apply catIso_cancel_left (C.rightUnitor (C.tensorObj A' B'))
    apply catIso_cancel_right eR
    change C.comp (C.comp (C.rightUnitor (C.tensorObj A' B')).hom
        (C.comp (C.comp (C.rightUnitor (C.tensorObj A' B')).inv (C.tensorMap (C.id A') (C.rightUnitor B').hom))
          (C.comp eL.hom (C.comp (C.tensorMap (C.tensorMap f (C.id C.unitObj)) (C.tensorMap g (C.id C.unitObj))) eR.inv))))
        eR.hom =
      C.comp (C.comp (C.rightUnitor (C.tensorObj A' B')).hom
        (C.comp (C.tensorMap (C.tensorMap f g) (C.id C.unitObj))
          (C.comp (C.rightUnitor (C.tensorObj A B)).inv (C.tensorMap (C.id A) (C.rightUnitor B).hom))))
        eR.hom
    rw [C.comp_assoc, C.comp_assoc, C.comp_assoc,
        ← C.comp_assoc (C.rightUnitor _).hom (C.rightUnitor _).inv,
        (C.rightUnitor _).hom_inv, C.id_comp,
        C.comp_assoc eL.hom,
        C.comp_assoc (C.tensorMap (C.tensorMap f (C.id C.unitObj)) (C.tensorMap g (C.id C.unitObj))),
        eR.inv_hom, C.comp_id]
    rw [← C.comp_assoc (C.rightUnitor _).hom (C.tensorMap (C.tensorMap f g) _),
        C.rightUnitor_nat, C.comp_assoc (C.tensorMap f g),
        ← C.comp_assoc (C.rightUnitor (C.tensorObj A B)).hom (C.rightUnitor (C.tensorObj A B)).inv,
        (C.rightUnitor (C.tensorObj A B)).hom_inv, C.id_comp]
    dsimp [eL, eR, muList, catIso_comp, evalList]
    rw [C.comp_assoc (C.tensorMap (C.id A') (C.leftUnitor _).hom), C.assoc_nat,
        ← C.comp_assoc (C.tensorMap (C.id A') (C.leftUnitor _).hom),
        ← C.tensor_comp, C.id_comp, C.leftUnitor_nat,
        ← C.comp_assoc (C.tensorMap (C.id A') (C.rightUnitor B').hom),
        ← C.tensor_comp, C.id_comp, ← C.comp_assoc (C.rightUnitor B').hom,
        C.rightUnitor_nat, C.comp_assoc g]
    rw [C.comp_assoc (C.tensorMap f g),
        ← C.comp_assoc (C.tensorMap (C.id A) (C.rightUnitor B).hom),
        ← C.tensor_comp, C.id_comp, ← C.comp_assoc (C.tensorMap f g),
        ← C.tensor_comp, C.comp_id]
  mu_assoc A B D := by
    dsimp [catIso_comp, catIso_symm, catIso_cast, muList, evalList, castHom]
    rw [C.comp_id]
    let v : ULift (Fin 3) → C.Obj := fun i =>
      match i.down with | ⟨0, _⟩ => A | ⟨1, _⟩ => B | ⟨2, _⟩ => D
    let eA : MonExpr (ULift (Fin 3)) := .gen ⟨⟨0, by decide⟩⟩
    let eB : MonExpr (ULift (Fin 3)) := .gen ⟨⟨1, by decide⟩⟩
    let eD : MonExpr (ULift (Fin 3)) := .gen ⟨⟨2, by decide⟩⟩
    let e1 : MonExpr (ULift (Fin 3)) := .tensor eA (.tensor eB (.tensor eD .unit))
    let e2 : MonExpr (ULift (Fin 3)) := .tensor (.tensor eA (.tensor eB eD)) .unit
    let pMu (X Y : MonExpr (ULift (Fin 3))) :
        MonPath (.tensor X (.tensor Y .unit)) (.tensor (.tensor X Y) .unit) :=
      .comp (.inv (.rightUnitor (.tensor X Y))) (.tensor (.id X) (.rightUnitor Y))
    let pMuList2 (X Y Z : MonExpr (ULift (Fin 3))) :
        MonPath (.tensor (.tensor X (.tensor Y .unit)) (.tensor Z .unit))
                (.tensor X (.tensor Y (.tensor Z .unit))) :=
      .comp (.tensor (.id X) (.comp (.tensor (.id Y) (.leftUnitor (.tensor Z .unit)))
        (.assoc Y .unit (.tensor Z .unit))))
        (.assoc X (.tensor Y .unit) (.tensor Z .unit))
    let pMuList1 (X Y : MonExpr (ULift (Fin 3))) :
        MonPath (.tensor (.tensor X .unit) Y) (.tensor X Y) :=
      .comp (.tensor (.id X) (.leftUnitor Y)) (.assoc X .unit Y)
    let pL : MonPath e1 e2 :=
      .comp (.tensor (.assoc eA eB eD) (.id .unit))
        (.comp (pMu (.tensor eA eB) eD)
          (.comp (pMuList1 (.tensor eA eB) (.tensor eD .unit))
            (.comp (.tensor (pMu eA eB) (.id (.tensor eD .unit)))
              (.inv (pMuList2 eA eB eD)))))
    let pR : MonPath e1 e2 :=
      .comp (pMu eA (.tensor eB eD))
        (.comp (pMuList1 eA (.tensor (.tensor eB eD) .unit))
          (.comp (.tensor (.id (.tensor eA .unit)) (pMu eB eD))
            (.inv (pMuList1 eA (.tensor eB (.tensor eD .unit))))))
    exact mon_semantic_coherence C v pL pR
  mu_left A := by
    dsimp [catIso_comp, catIso_symm, catIso_id, muList, evalList]
    let v : PUnit → C.Obj := fun _ => A
    let eA : MonExpr PUnit := .gen PUnit.unit
    let pL : MonPath (.tensor eA .unit) (.tensor eA .unit) :=
      .comp (.tensor (.leftUnitor eA) (.id .unit))
        (.comp (.comp (.inv (.rightUnitor (.tensor .unit eA))) (.tensor (.id .unit) (.rightUnitor eA)))
          (.comp (.comp (.tensor (.id .unit) (.leftUnitor (.tensor eA .unit)))
            (.assoc .unit .unit (.tensor eA .unit)))
            (.comp (.tensor (.inv (.rightUnitor .unit)) (.id (.tensor eA .unit)))
              (.inv (.leftUnitor (.tensor eA .unit))))))
    exact mon_semantic_coherence C v pL (.id (.tensor eA .unit))
  mu_right A := by
    dsimp [catIso_comp, catIso_symm, catIso_cast, muList, evalList, castHom]
    let v : PUnit → C.Obj := fun _ => A
    let eA : MonExpr PUnit := .gen PUnit.unit
    let pL : MonPath (.tensor eA .unit) (.tensor eA .unit) :=
      .comp (.tensor (.rightUnitor eA) (.id .unit))
        (.comp (.comp (.inv (.rightUnitor (.tensor eA .unit))) (.tensor (.id eA) (.rightUnitor .unit)))
          (.comp (.comp (.tensor (.id eA) (.leftUnitor (.tensor .unit .unit)))
            (.assoc eA .unit (.tensor .unit .unit)))
            (.comp (.tensor (.id (.tensor eA .unit)) (.inv (.rightUnitor .unit)))
              (.inv (.comp (.tensor (.id eA) (.leftUnitor .unit)) (.assoc eA .unit .unit))))))
    exact mon_semantic_coherence C v pL (.id (.tensor eA .unit))

private def strictifyModEquiv {C : MonCat.{u}} (P : Pseudomodule C) :
    StrongModEquiv P (strictifyModule P).toPseudomodule where
  monEquiv := strictifyMonEquiv C
  modEquiv :=
    { toFun :=
        { obj X := ([], X)
          map u := u
          map_id _ := rfl
          map_comp _ _ := rfl }
      invFun :=
        { obj p := evalPair P p
          map u := u
          map_id _ := rfl
          map_comp _ _ := rfl }
      unitIso X := ⟨P.M.id X, P.M.id X, P.M.id_comp _, P.M.id_comp _⟩
      unitIso_nat u := by dsimp [evalPair, evalListAct]; rw [P.M.id_comp, P.M.comp_id]
      counitIso p := ⟨P.M.id (evalPair P p), P.M.id (evalPair P p), P.M.id_comp _, P.M.id_comp _⟩
      counitIso_nat u := by dsimp [evalPair, evalListAct]; rw [P.M.id_comp, P.M.comp_id] }
  phi A X := ⟨P.M.id (P.actObj A X), P.M.id (P.actObj A X), P.M.id_comp _, P.M.id_comp _⟩
  phi_nat {A A'} {X X'} f u := by
    dsimp [strictifyMonEquiv, catIso_id, catIso_comp, phiList, evalPair, evalListAct, evalList]
    rw [P.M.id_comp, P.M.comp_id]
    have h1 : P.M.comp (P.actMap (C.id A') (P.mUnit X').hom)
                (P.M.comp (P.mAssoc A' C.unitObj X').hom
                  (P.actMap (C.tensorMap f (C.id C.unitObj)) u)) =
              P.M.comp (P.actMap f u)
                (P.M.comp (P.actMap (C.id A) (P.mUnit X).hom)
                  (P.mAssoc A C.unitObj X).hom) := by
      rw [← P.M.comp_assoc, P.mTriangle, ← P.act_comp, P.M.id_comp, C.rightUnitor_nat,
          ← P.M.comp_id u, P.act_comp, ← P.mTriangle, P.M.comp_id u]
    rw [P.M.comp_assoc, ← P.M.comp_assoc (P.mAssoc A' C.unitObj X').hom,
        ← P.M.comp_assoc (P.actMap (C.id A') _), h1, P.M.comp_assoc]
    have hinv : P.M.comp (P.M.comp (P.actMap (C.id A) (P.mUnit X).hom) (P.mAssoc A C.unitObj X).hom)
                  (P.M.comp (P.mAssoc A C.unitObj X).inv (P.actMap (C.id A) (P.mUnit X).inv)) =
                P.M.id (P.actObj A X) := by
      rw [P.M.comp_assoc, ← P.M.comp_assoc (P.mAssoc A C.unitObj X).hom,
          (P.mAssoc A C.unitObj X).hom_inv, P.M.id_comp,
          ← P.act_comp, C.id_comp, (P.mUnit X).hom_inv, P.act_id]
    rw [hinv, P.M.comp_id]
  phi_assoc A B X := by
    dsimp [strictifyMonEquiv, catIso_id, catIso_comp, catIso_symm, catIso_cast,
           phiList, evalPair, evalListAct, evalList, castHom]
    rw [P.M.id_comp, P.M.id_comp, P.M.comp_id]
    let v : ULift Bool → C.Obj := fun b => if b.down then A else B
    let eA : MonExpr (ULift Bool) := .gen ⟨true⟩
    let eB : MonExpr (ULift Bool) := .gen ⟨false⟩
    let pMu : MonPath (.tensor eA (.tensor eB .unit)) (.tensor (.tensor eA eB) .unit) :=
      .comp (.inv (.rightUnitor (.tensor eA eB))) (.tensor (.id eA) (.rightUnitor eB))
    let pPhi2 : ActPath (.act (.tensor eA (.tensor eB .unit)) .var) (.act eA (.act eB .var)) :=
      .comp (.act (.id eA) (.comp (.act (.id eB) (.mUnit .var)) (.mAssoc eB .unit .var)))
        (.mAssoc eA (.tensor eB .unit) .var)
    let pPhi1 (E : MonExpr (ULift Bool)) (T : ActExpr (ULift Bool)) :
        ActPath (.act (.tensor E .unit) T) (.act E T) :=
      .comp (.act (.id E) (.mUnit T)) (.mAssoc E .unit T)
    let pL : ActPath (.act eA (.act eB .var)) (.act eA (.act eB .var)) :=
      .comp (.mAssoc eA eB .var)
        (.comp (pPhi1 (.tensor eA eB) .var)
          (.comp (.act pMu (.id .var)) (.inv pPhi2)))
    let pR : ActPath (.act eA (.act eB .var)) (.act eA (.act eB .var)) :=
      .comp (pPhi1 eA (.act eB .var))
        (.comp (.act (.id (.tensor eA .unit)) (.id (.act eB .var))) (.inv (pPhi1 eA (.act eB .var))))
    exact semantic_coherence P v X pL pR
  phi_unit X := by
    dsimp [strictifyMonEquiv, catIso_id, catIso_comp, catIso_symm, phiList, evalPair, evalListAct, evalList]
    rw [P.M.id_comp]
    let v : PUnit.{u + 1} → C.Obj := fun _ => C.unitObj
    let pL : ActPath (ι := PUnit.{u + 1}) .var .var :=
      .comp (.mUnit .var)
        (.comp (.comp (.act (.id .unit) (.mUnit .var)) (.mAssoc .unit .unit .var))
          (.comp (.act (.inv (.rightUnitor .unit)) (.id .var)) (.inv (.mUnit .var))))
    exact semantic_coherence P v X pL (.id .var)

/-! ### Part 5: Non-Degenerate Positive and Negative Witnesses -/

private def nonStrictMonCat : MonCat.{0} where
  Obj := MonExpr PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  tensorObj := MonExpr.tensor
  tensorMap _ _ := PUnit.unit
  tensor_id _ _ := rfl
  tensor_comp _ _ _ _ := rfl
  unitObj := MonExpr.unit
  assoc _ _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  assoc_nat _ _ _ := rfl
  leftUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  leftUnitor_nat _ := rfl
  rightUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  rightUnitor_nat _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

private def nonStrictPseudomodule : Pseudomodule nonStrictMonCat where
  M :=
    { Obj := ActExpr PUnit
      Hom _ _ := PUnit
      id _ := PUnit.unit
      comp _ _ := PUnit.unit
      id_comp _ := rfl
      comp_id _ := rfl
      comp_assoc _ _ _ := rfl }
  actObj := ActExpr.act
  actMap _ _ := PUnit.unit
  act_id _ _ := rfl
  act_comp _ _ _ _ := rfl
  mAssoc _ _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  mAssoc_nat _ _ _ := rfl
  mUnit _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  mUnit_nat _ := rfl
  mPentagon _ _ _ _ := rfl
  mTriangle _ _ := rfl

private abbrev natAddMonCat : MonCat.{0} where
  Obj := Nat
  Hom m n := PLift (m = n)
  id _ := ⟨rfl⟩
  comp g f := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  tensorObj m n := m + n
  tensorMap f g := ⟨by rw [f.down, g.down]⟩
  tensor_id _ _ := rfl
  tensor_comp _ _ _ _ := rfl
  unitObj := 0
  assoc a b c := ⟨⟨Nat.add_assoc a b c⟩, ⟨(Nat.add_assoc a b c).symm⟩, rfl, rfl⟩
  assoc_nat _ _ _ := rfl
  leftUnitor a := ⟨⟨Nat.zero_add a⟩, ⟨(Nat.zero_add a).symm⟩, rfl, rfl⟩
  leftUnitor_nat _ := rfl
  rightUnitor a := ⟨⟨Nat.add_zero a⟩, ⟨(Nat.add_zero a).symm⟩, rfl, rfl⟩
  rightUnitor_nat _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

private def pentagonFailPreMod : PrePseudomodule natAddMonCat where
  M :=
    { Obj := PUnit
      Hom _ _ := Bool
      id _ := false
      comp b a := xor b a
      id_comp a := by cases a <;> rfl
      comp_id a := by cases a <;> rfl
      comp_assoc c b a := by cases c <;> cases b <;> cases a <;> rfl }
  actObj _ _ := PUnit.unit
  actMap _ u := u
  act_id _ _ := rfl
  act_comp _ _ _ _ := rfl
  mAssoc a b _ :=
    let c : Bool := (a == 1) && (b == 2)
    ⟨c, c, by cases c <;> rfl, by cases c <;> rfl⟩
  mAssoc_nat {a a' b b'} _ _ f g u := by
    cases f.down; cases g.down
    dsimp
    cases ((a == 1) && (b == 2)) <;> cases u <;> rfl
  mUnit _ := ⟨false, false, rfl, rfl⟩
  mUnit_nat u := by cases u <;> rfl
  mTriangle a _ := by
    dsimp [natAddMonCat]
    cases (a == 1) <;> rfl

end OMA.P_mo_178744

open OMA.S_mo_178744 OMA.P_mo_178744 in
theorem OMA.solution : type_of% @OMA.S_mo_178744.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) Redundant left module triangle
  · exact left_module_triangle
  -- (2) Formal Coherence Theorem ("All Diagrams Commute")
  · intro ι T₁ T₂
    refine ⟨⟨fun ⟨p⟩ => normAct_eq p, fun h => ?_⟩, fun p q => actEq_all_diagrams p q⟩
    have hnorm : normExpr T₁ = normExpr T₂ := by
      rw [normExpr_eq_actList, normExpr_eq_actList, h]
    exact ⟨.comp (.inv (normActPath T₂)) (castActPath hnorm (normActPath T₁))⟩
  -- (3) Semantic Coherence
  · intro ι C P v X T₁ T₂ p q
    exact semantic_coherence P v X p q
  -- (4) Strictification
  · intro C P
    exact ⟨strictifyMonCat C, strictifyModule P, ⟨strictifyModEquiv P⟩⟩
  -- (5a) Positive witness: genuinely non-strict pseudomodule
  · refine ⟨nonStrictMonCat, nonStrictPseudomodule, .gen PUnit.unit, .gen PUnit.unit, .var, ?_⟩
    intro h; cases h
  -- (5b) Negative witness: failure of coherence without module pentagon
  · refine ⟨natAddMonCat, pentagonFailPreMod, 1, 1, 1, PUnit.unit, ?_⟩
    intro h; cases h
