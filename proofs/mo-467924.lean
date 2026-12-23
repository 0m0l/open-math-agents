import OMAStatements.S_mo_467924

/-!
# Proof of MathOverflow 467924: Lax Boardman-Vogt Tensor Product and Duoidal Categories

All four parts of `OMA.S_mo_467924.main` are proved from first principles using only
`[propext, Quot.sound]` (zero `Classical.choice`).
-/

namespace OMA.S_mo_467924

/-! ### Section 1: Basic `eqToHom` and `SmallCat` Utilities -/

private theorem congrArg2 {α β γ : Type _} (f : α → β → γ)
    {a1 a2 : α} {b1 b2 : β} (ha : a1 = a2) (hb : b1 = b2) :
    f a1 b1 = f a2 b2 := by
  cases ha; cases hb; rfl

private theorem eqToHom_rfl {C : SmallCat} (X : C.Obj) :
    eqToHom (rfl : X = X) = C.id X := rfl

private theorem eqToHom_self {C : SmallCat} {X : C.Obj} (h : X = X) :
    eqToHom h = C.id X := rfl

private theorem eqToHom_tenMap_eq {C : SmallCat} (M : StrictMonStr C)
    {A A' B B' : C.Obj} (hA : A = A') (hB : B = B')
    (h : M.tenObj A B = M.tenObj A' B') :
    eqToHom h = M.tenMap (eqToHom hA) (eqToHom hB) := by
  cases hA; cases hB; exact (M.ten_id A B).symm

private theorem comp_eqToHom_sandwich {C : SmallCat} {A B X Y Z W : C.Obj}
    (h1 : Y = Z) (h2 : B = Y) (f : C.Hom A B) (h3 : X = A)
    (h4 : B = Z) (h5 : W = A) (h6 : X = W) :
    C.comp (eqToHom h1) (C.comp (eqToHom h2) (C.comp f (eqToHom h3))) =
    C.comp (C.comp (eqToHom h4) (C.comp f (eqToHom h5))) (eqToHom h6) := by
  cases h1; cases h2; cases h3; cases h5; cases h6
  simp only [eqToHom_self, C.id_comp, C.comp_id]

private theorem comp_eqToHom_right3 {C : SmallCat} {A B X Y Z W : C.Obj}
    (h1 : B = Y) (f : C.Hom A B) (h2 : W = A) (h3 : X = W)
    (h4 : Z = A) (h5 : X = Z) :
    C.comp (C.comp (C.comp (eqToHom h1) f) (eqToHom h2)) (eqToHom h3) =
    C.comp (C.comp (C.comp (eqToHom h1) f) (eqToHom h4)) (eqToHom h5) := by
  cases h1; cases h2; cases h3; cases h4; cases h5
  simp only [eqToHom_self, C.id_comp, C.comp_id]

private theorem eqToHom_trans {C : SmallCat} {X Y Z : C.Obj} (h1 : X = Y) (h2 : Y = Z) :
    C.comp (eqToHom h2) (eqToHom h1) = eqToHom (h1.trans h2) := by
  cases h1; cases h2; exact C.id_comp (C.id X)

private theorem comp_eqToHom_right3_id {C : SmallCat} {X Y Z W : C.Obj}
    (f : C.Hom X W) (h3 : Z = X) (h2 : Y = Z) (h1 : X = Y) :
    f = C.comp (C.comp (C.comp f (eqToHom h3)) (eqToHom h2)) (eqToHom h1) := by
  cases h1; cases h2; cases h3; simp only [eqToHom_self, C.comp_id]

private theorem eqToHom_symm_comp {C : SmallCat} {X Y : C.Obj} (h : X = Y) :
    C.comp (eqToHom h.symm) (eqToHom h) = C.id X := by
  cases h; exact C.id_comp (C.id X)

private theorem eqToHom_comp_symm {C : SmallCat} {X Y : C.Obj} (h : X = Y) :
    C.comp (eqToHom h) (eqToHom h.symm) = C.id Y := by
  cases h; exact C.id_comp (C.id X)

private theorem eqToHom_tenMap {C : SmallCat} (M : StrictMonStr C)
    {A A' B B' : C.Obj} (hA : A = A') (hB : B = B') :
    M.tenMap (eqToHom hA) (eqToHom hB) = eqToHom (congrArg2 M.tenObj hA hB) := by
  cases hA; cases hB; exact M.ten_id A B

private theorem eqToHom_prod_fst {C D : SmallCat} {X Y : C.Obj × D.Obj} (h : X = Y) :
    (@eqToHom (prodCat C D) X Y h).fst = eqToHom (congrArg Prod.fst h) := by
  cases h; rfl

private theorem eqToHom_prod_snd {C D : SmallCat} {X Y : C.Obj × D.Obj} (h : X = Y) :
    (@eqToHom (prodCat C D) X Y h).snd = eqToHom (congrArg Prod.snd h) := by
  cases h; rfl

private theorem eqToHom_comp_cancel_left {C : SmallCat} {X Y Z : C.Obj} (h : Y = Z)
    {f g : C.Hom X Y} (heq : C.comp (eqToHom h) f = C.comp (eqToHom h) g) : f = g := by
  cases h
  rw [eqToHom_rfl, C.id_comp, C.id_comp] at heq
  exact heq

private theorem eqToHom_comp_cancel_right {C : SmallCat} {X Y Z : C.Obj} (h : X = Y)
    {f g : C.Hom Y Z} (heq : C.comp f (eqToHom h) = C.comp g (eqToHom h)) : f = g := by
  cases h
  rw [eqToHom_rfl, C.comp_id, C.comp_id] at heq
  exact heq

private theorem eqToHom_move_left {C : SmallCat} {X Y Z : C.Obj} (h : Y = Z)
    {f : C.Hom X Y} {g : C.Hom X Z}
    (heq : C.comp (eqToHom h) f = g) : f = C.comp (eqToHom h.symm) g := by
  cases h
  rw [eqToHom_rfl, C.id_comp] at heq ⊢
  exact heq

private theorem eqToHom_nat_ten {C : SmallCat} (M : StrictMonStr C)
    {A A' B B' : C.Obj} (hA : A = A') (hB : B = B')
    {X Y : C.Obj} (f : C.Hom X A) (g : C.Hom Y B) :
    C.comp (eqToHom (congrArg2 M.tenObj hA hB)) (M.tenMap f g) =
    M.tenMap (C.comp (eqToHom hA) f) (C.comp (eqToHom hB) g) := by
  rw [← eqToHom_tenMap, M.ten_comp]

private theorem eqToHom_nat_ten_right {C : SmallCat} (M : StrictMonStr C)
    {A A' B B' : C.Obj} (hA : A = A') (hB : B = B')
    {X Y : C.Obj} (f : C.Hom A' X) (g : C.Hom B' Y) :
    C.comp (M.tenMap f g) (eqToHom (congrArg2 M.tenObj hA hB)) =
    M.tenMap (C.comp f (eqToHom hA)) (C.comp g (eqToHom hB)) := by
  rw [← eqToHom_tenMap, M.ten_comp]

/-! ### Section 2: Part 1 — `DuoidalStr C ≃ MonoidInLaxMonCat C ≃ MonoidInOplaxMonCat C` -/

private def duoidalToLax {C : SmallCat} (D : DuoidalStr C) : MonoidInLaxMonCat C where
  diam := D.diam
  star := D.star
  starLax := {
    mu := fun X Y => D.zeta X.1 X.2 Y.1 Y.2
    eps := D.deltaI
    mu_nat := fun f g => D.zeta_nat f.1 f.2 g.1 g.2
    mu_assoc := fun X Y Z => by
      dsimp only [StrictMonStr.tenFunctor]
      have h1 := eqToHom_prod_fst (C := C) (D := C) ((prodMonStr D.diam D.diam).assoc_obj X Y Z)
      have h2 := eqToHom_prod_snd (C := C) (D := C) ((prodMonStr D.diam D.diam).assoc_obj X Y Z)
      rw [h1, h2]
      exact D.zeta_assoc_diam X.1 X.2 Y.1 Y.2 Z.1 Z.2
    mu_unit_left := fun X => by
      dsimp only [StrictMonStr.tenFunctor]
      have h1 := eqToHom_prod_fst (C := C) (D := C) ((prodMonStr D.diam D.diam).unit_left_obj X)
      have h2 := eqToHom_prod_snd (C := C) (D := C) ((prodMonStr D.diam D.diam).unit_left_obj X)
      rw [h1, h2]
      exact D.zeta_unit_diam_left X.1 X.2
    mu_unit_right := fun X => by
      dsimp only [StrictMonStr.tenFunctor]
      have h1 := eqToHom_prod_fst (C := C) (D := C) ((prodMonStr D.diam D.diam).unit_right_obj X)
      have h2 := eqToHom_prod_snd (C := C) (D := C) ((prodMonStr D.diam D.diam).unit_right_obj X)
      rw [h1, h2]
      exact D.zeta_unit_diam_right X.1 X.2
  }
  jLax := {
    mu := fun _ _ => D.muJ
    eps := D.iota
    mu_nat := fun _ _ => by
      dsimp only [StrictMonStr.unitFunctor, unitMonStr]
      rw [D.diam.ten_id, C.id_comp, C.comp_id]
    mu_assoc := fun _ _ _ => by
      dsimp only [StrictMonStr.unitFunctor, unitMonStr]
      rw [C.id_comp]
      exact D.muJ_assoc
    mu_unit_left := fun _ => by
      dsimp only [StrictMonStr.unitFunctor, unitMonStr]
      rw [C.id_comp]
      exact D.muJ_unit_left
    mu_unit_right := fun _ => by
      dsimp only [StrictMonStr.unitFunctor, unitMonStr]
      rw [C.id_comp]
      exact D.muJ_unit_right
  }
  assoc_mu := D.zeta_assoc_star
  assoc_eps := D.deltaI_coassoc
  unit_left_mu := D.zeta_unit_star_left
  unit_left_eps := D.deltaI_counit_left
  unit_right_mu := D.zeta_unit_star_right
  unit_right_eps := D.deltaI_counit_right

private def laxToDuoidal {C : SmallCat} (L : MonoidInLaxMonCat C) : DuoidalStr C where
  diam := L.diam
  star := L.star
  zeta := fun A B D E => L.starLax.mu (A, B) (D, E)
  deltaI := L.starLax.eps
  muJ := L.jLax.mu PUnit.unit PUnit.unit
  iota := L.jLax.eps
  zeta_nat := fun {A B D E A' B' D' E'} f g h k =>
    L.starLax.mu_nat (X := (A, B)) (Y := (D, E)) (X' := (A', B')) (Y' := (D', E')) (f, g) (h, k)
  zeta_assoc_diam := fun A B D E F G => by
    have h := L.starLax.mu_assoc (A, B) (D, E) (F, G)
    dsimp only [StrictMonStr.tenFunctor] at h
    have h1 := eqToHom_prod_fst (C := C) (D := C) ((prodMonStr L.diam L.diam).assoc_obj (A, B) (D, E) (F, G))
    have h2 := eqToHom_prod_snd (C := C) (D := C) ((prodMonStr L.diam L.diam).assoc_obj (A, B) (D, E) (F, G))
    rw [h1, h2] at h
    exact h
  zeta_assoc_star := L.assoc_mu
  zeta_unit_diam_left := fun A B => by
    have h := L.starLax.mu_unit_left (A, B)
    dsimp only [StrictMonStr.tenFunctor] at h
    have h1 := eqToHom_prod_fst (C := C) (D := C) ((prodMonStr L.diam L.diam).unit_left_obj (A, B))
    have h2 := eqToHom_prod_snd (C := C) (D := C) ((prodMonStr L.diam L.diam).unit_left_obj (A, B))
    rw [h1, h2] at h
    exact h
  zeta_unit_diam_right := fun A B => by
    have h := L.starLax.mu_unit_right (A, B)
    dsimp only [StrictMonStr.tenFunctor] at h
    have h1 := eqToHom_prod_fst (C := C) (D := C) ((prodMonStr L.diam L.diam).unit_right_obj (A, B))
    have h2 := eqToHom_prod_snd (C := C) (D := C) ((prodMonStr L.diam L.diam).unit_right_obj (A, B))
    rw [h1, h2] at h
    exact h
  zeta_unit_star_left := L.unit_left_mu
  zeta_unit_star_right := L.unit_right_mu
  muJ_assoc := by
    have h := L.jLax.mu_assoc PUnit.unit PUnit.unit PUnit.unit
    dsimp only [StrictMonStr.unitFunctor, unitMonStr] at h
    rw [C.id_comp] at h
    exact h
  muJ_unit_left := by
    have h := L.jLax.mu_unit_left PUnit.unit
    dsimp only [StrictMonStr.unitFunctor, unitMonStr] at h
    rw [C.id_comp] at h
    exact h
  muJ_unit_right := by
    have h := L.jLax.mu_unit_right PUnit.unit
    dsimp only [StrictMonStr.unitFunctor, unitMonStr] at h
    rw [C.id_comp] at h
    exact h
  deltaI_coassoc := L.assoc_eps
  deltaI_counit_left := L.unit_left_eps
  deltaI_counit_right := L.unit_right_eps

private def duoidalLaxBijection (C : SmallCat) :
    Bijection (DuoidalStr C) (MonoidInLaxMonCat C) where
  toFun := duoidalToLax
  invFun := laxToDuoidal
  left_inv := fun D => by cases D; rfl
  right_inv := fun L => by
    cases L with
    | mk diam star starLax jLax _ _ _ _ _ _ =>
      cases starLax; cases jLax; rfl

private def duoidalToOplax {C : SmallCat} (D : DuoidalStr C) : MonoidInOplaxMonCat C where
  diam := D.diam
  star := D.star
  diamOplax := {
    delta := fun X Y => D.zeta X.1 Y.1 X.2 Y.2
    eta := D.muJ
    delta_nat := fun f g => D.zeta_nat f.1 g.1 f.2 g.2
    delta_coassoc := fun X Y Z => by
      dsimp only [StrictMonStr.tenFunctor]
      have h1 := eqToHom_prod_fst (C := C) (D := C) ((prodMonStr D.star D.star).assoc_obj X Y Z)
      have h2 := eqToHom_prod_snd (C := C) (D := C) ((prodMonStr D.star D.star).assoc_obj X Y Z)
      rw [h1, h2]
      exact D.zeta_assoc_star X.1 Y.1 Z.1 X.2 Y.2 Z.2
    delta_counit_left := fun X => by
      dsimp only [StrictMonStr.tenFunctor]
      have h1 := eqToHom_prod_fst (C := C) (D := C) ((prodMonStr D.star D.star).unit_left_obj X)
      have h2 := eqToHom_prod_snd (C := C) (D := C) ((prodMonStr D.star D.star).unit_left_obj X)
      rw [h1, h2]
      exact D.zeta_unit_star_left X.1 X.2
    delta_counit_right := fun X => by
      dsimp only [StrictMonStr.tenFunctor]
      have h1 := eqToHom_prod_fst (C := C) (D := C) ((prodMonStr D.star D.star).unit_right_obj X)
      have h2 := eqToHom_prod_snd (C := C) (D := C) ((prodMonStr D.star D.star).unit_right_obj X)
      rw [h1, h2]
      exact D.zeta_unit_star_right X.1 X.2
  }
  iOplax := {
    delta := fun _ _ => D.deltaI
    eta := D.iota
    delta_nat := fun _ _ => by
      dsimp only [StrictMonStr.unitFunctor, unitMonStr]
      rw [D.star.ten_id, C.id_comp, C.comp_id]
    delta_coassoc := fun _ _ _ => by
      dsimp only [StrictMonStr.unitFunctor, unitMonStr]
      rw [C.comp_id]
      exact D.deltaI_coassoc
    delta_counit_left := fun _ => by
      dsimp only [StrictMonStr.unitFunctor, unitMonStr]
      exact D.deltaI_counit_left
    delta_counit_right := fun _ => by
      dsimp only [StrictMonStr.unitFunctor, unitMonStr]
      exact D.deltaI_counit_right
  }
  assoc_delta := D.zeta_assoc_diam
  assoc_eta := D.muJ_assoc
  unit_left_delta := D.zeta_unit_diam_left
  unit_left_eta := D.muJ_unit_left
  unit_right_delta := D.zeta_unit_diam_right
  unit_right_eta := D.muJ_unit_right

private def oplaxToDuoidal {C : SmallCat} (O : MonoidInOplaxMonCat C) : DuoidalStr C where
  diam := O.diam
  star := O.star
  zeta := fun A B D E => O.diamOplax.delta (A, D) (B, E)
  deltaI := O.iOplax.delta PUnit.unit PUnit.unit
  muJ := O.diamOplax.eta
  iota := O.iOplax.eta
  zeta_nat := fun {A B D E A' B' D' E'} f g h k =>
    O.diamOplax.delta_nat (X := (A, D)) (Y := (B, E)) (X' := (A', D')) (Y' := (B', E')) (f, h) (g, k)
  zeta_assoc_diam := O.assoc_delta
  zeta_assoc_star := fun A B D A' B' D' => by
    have h := O.diamOplax.delta_coassoc (A, A') (B, B') (D, D')
    dsimp only [StrictMonStr.tenFunctor] at h
    have h1 := eqToHom_prod_fst (C := C) (D := C) ((prodMonStr O.star O.star).assoc_obj (A, A') (B, B') (D, D'))
    have h2 := eqToHom_prod_snd (C := C) (D := C) ((prodMonStr O.star O.star).assoc_obj (A, A') (B, B') (D, D'))
    rw [h1, h2] at h
    exact h
  zeta_unit_diam_left := O.unit_left_delta
  zeta_unit_diam_right := O.unit_right_delta
  zeta_unit_star_left := fun A B => by
    have h := O.diamOplax.delta_counit_left (A, B)
    dsimp only [StrictMonStr.tenFunctor] at h
    have h1 := eqToHom_prod_fst (C := C) (D := C) ((prodMonStr O.star O.star).unit_left_obj (A, B))
    have h2 := eqToHom_prod_snd (C := C) (D := C) ((prodMonStr O.star O.star).unit_left_obj (A, B))
    rw [h1, h2] at h
    exact h
  zeta_unit_star_right := fun A B => by
    have h := O.diamOplax.delta_counit_right (A, B)
    dsimp only [StrictMonStr.tenFunctor] at h
    have h1 := eqToHom_prod_fst (C := C) (D := C) ((prodMonStr O.star O.star).unit_right_obj (A, B))
    have h2 := eqToHom_prod_snd (C := C) (D := C) ((prodMonStr O.star O.star).unit_right_obj (A, B))
    rw [h1, h2] at h
    exact h
  muJ_assoc := O.assoc_eta
  muJ_unit_left := O.unit_left_eta
  muJ_unit_right := O.unit_right_eta
  deltaI_coassoc := by
    have h := O.iOplax.delta_coassoc PUnit.unit PUnit.unit PUnit.unit
    dsimp only [StrictMonStr.unitFunctor, unitMonStr] at h
    rw [C.comp_id] at h
    exact h
  deltaI_counit_left := O.iOplax.delta_counit_left PUnit.unit
  deltaI_counit_right := O.iOplax.delta_counit_right PUnit.unit

private def duoidalOplaxBijection (C : SmallCat) :
    Bijection (DuoidalStr C) (MonoidInOplaxMonCat C) where
  toFun := duoidalToOplax
  invFun := oplaxToDuoidal
  left_inv := fun D => by cases D; rfl
  right_inv := fun O => by
    cases O with
    | mk diam star diamOplax iOplax _ _ _ _ _ _ =>
      cases diamOplax; cases iOplax; rfl

/-! ### Section 3: Part 2 — Representing 2-Theory `Ass ⊗^→_BV Ass` -/

private def evalObjD {C : SmallCat} (D : DuoidalStr C) {n : Nat} :
    DuoidTerm n → (Fin n → C.Obj) → C.Obj
  | .var i, x => x i
  | .unitD, _ => D.diam.unit
  | .unitS, _ => D.star.unit
  | .diam a b, x => D.diam.tenObj (evalObjD D a x) (evalObjD D b x)
  | .star a b, x => D.star.tenObj (evalObjD D a x) (evalObjD D b x)

private def evalMapD {C : SmallCat} (D : DuoidalStr C) {n : Nat} :
    (t : DuoidTerm n) → {x y : Fin n → C.Obj} →
    (∀ i, C.Hom (x i) (y i)) → C.Hom (evalObjD D t x) (evalObjD D t y)
  | .var i, _, _, f => f i
  | .unitD, _, _, _ => C.id D.diam.unit
  | .unitS, _, _, _ => C.id D.star.unit
  | .diam a b, _, _, f => D.diam.tenMap (evalMapD D a f) (evalMapD D b f)
  | .star a b, _, _, f => D.star.tenMap (evalMapD D a f) (evalMapD D b f)

private theorem evalMapD_id {C : SmallCat} (D : DuoidalStr C) :
    ∀ {n} (t : DuoidTerm n) (x : Fin n → C.Obj),
      evalMapD D t (fun i => C.id (x i)) = C.id (evalObjD D t x)
  | _, .var _, _ => rfl
  | _, .unitD, _ => rfl
  | _, .unitS, _ => rfl
  | _, .diam a b, x => by
      dsimp only [evalMapD, evalObjD]
      rw [evalMapD_id D a x, evalMapD_id D b x, D.diam.ten_id]
  | _, .star a b, x => by
      dsimp only [evalMapD, evalObjD]
      rw [evalMapD_id D a x, evalMapD_id D b x, D.star.ten_id]

private theorem evalMapD_comp {C : SmallCat} (D : DuoidalStr C) :
    ∀ {n} (t : DuoidTerm n) {x y z : Fin n → C.Obj}
      (g : ∀ i, C.Hom (y i) (z i)) (f : ∀ i, C.Hom (x i) (y i)),
      evalMapD D t (fun i => C.comp (g i) (f i)) =
      C.comp (evalMapD D t g) (evalMapD D t f)
  | _, .var _, _, _, _, _, _ => rfl
  | _, .unitD, _, _, _, _, _ => (C.id_comp (C.id D.diam.unit)).symm
  | _, .unitS, _, _, _, _, _ => (C.id_comp (C.id D.star.unit)).symm
  | _, .diam a b, _, _, _, g, f => by
      dsimp only [evalMapD, evalObjD]
      rw [evalMapD_comp D a g f, evalMapD_comp D b g f, D.diam.ten_comp]
  | _, .star a b, _, _, _, g, f => by
      dsimp only [evalMapD, evalObjD]
      rw [evalMapD_comp D a g f, evalMapD_comp D b g f, D.star.ten_comp]

private theorem evalObjD_subst {C : SmallCat} (D : DuoidalStr C) :
    ∀ {k n} (t : DuoidTerm k) (σ : Fin k → DuoidTerm n) (x : Fin n → C.Obj),
      evalObjD D (t.subst σ) x = evalObjD D t (fun i => evalObjD D (σ i) x)
  | _, _, .var _, _, _ => rfl
  | _, _, .unitD, _, _ => rfl
  | _, _, .unitS, _, _ => rfl
  | _, _, .diam a b, σ, x => by
      dsimp only [DuoidTerm.subst, evalObjD]
      rw [evalObjD_subst D a σ x, evalObjD_subst D b σ x]
  | _, _, .star a b, σ, x => by
      dsimp only [DuoidTerm.subst, evalObjD]
      rw [evalObjD_subst D a σ x, evalObjD_subst D b σ x]

private theorem evalMapD_subst {C : SmallCat} (D : DuoidalStr C) :
    ∀ {k n} (t : DuoidTerm k) (σ : Fin k → DuoidTerm n)
      {x y : Fin n → C.Obj} (f : ∀ j, C.Hom (x j) (y j)),
      C.comp (eqToHom (evalObjD_subst D t σ y)) (evalMapD D (t.subst σ) f) =
      C.comp (evalMapD D t (fun i => evalMapD D (σ i) f)) (eqToHom (evalObjD_subst D t σ x))
  | _, _, .var i, σ, _, _, f => by
      change C.comp (C.id _) (evalMapD D (σ i) f) = C.comp (evalMapD D (σ i) f) (C.id _)
      rw [C.id_comp, C.comp_id]
  | _, _, .unitD, _, _, _, _ => by
      change C.comp (C.id _) (C.id _) = C.comp (C.id _) (C.id _)
      rfl
  | _, _, .unitS, _, _, _, _ => by
      change C.comp (C.id _) (C.id _) = C.comp (C.id _) (C.id _)
      rfl
  | _, _, .diam a b, σ, x, y, f => by
      have ha := evalMapD_subst D a σ f
      have hb := evalMapD_subst D b σ f
      have hLy : eqToHom (evalObjD_subst D (.diam a b) σ y) =
          D.diam.tenMap (eqToHom (evalObjD_subst D a σ y)) (eqToHom (evalObjD_subst D b σ y)) :=
        eqToHom_tenMap_eq D.diam (evalObjD_subst D a σ y) (evalObjD_subst D b σ y) _
      have hLx : eqToHom (evalObjD_subst D (.diam a b) σ x) =
          D.diam.tenMap (eqToHom (evalObjD_subst D a σ x)) (eqToHom (evalObjD_subst D b σ x)) :=
        eqToHom_tenMap_eq D.diam (evalObjD_subst D a σ x) (evalObjD_subst D b σ x) _
      rw [hLy, hLx]
      dsimp only [DuoidTerm.subst, evalMapD, evalObjD]
      rw [← D.diam.ten_comp, ← D.diam.ten_comp, ha, hb]
  | _, _, .star a b, σ, x, y, f => by
      have ha := evalMapD_subst D a σ f
      have hb := evalMapD_subst D b σ f
      have hLy : eqToHom (evalObjD_subst D (.star a b) σ y) =
          D.star.tenMap (eqToHom (evalObjD_subst D a σ y)) (eqToHom (evalObjD_subst D b σ y)) :=
        eqToHom_tenMap_eq D.star (evalObjD_subst D a σ y) (evalObjD_subst D b σ y) _
      have hLx : eqToHom (evalObjD_subst D (.star a b) σ x) =
          D.star.tenMap (eqToHom (evalObjD_subst D a σ x)) (eqToHom (evalObjD_subst D b σ x)) :=
        eqToHom_tenMap_eq D.star (evalObjD_subst D a σ x) (evalObjD_subst D b σ x) _
      rw [hLy, hLx]
      dsimp only [DuoidTerm.subst, evalMapD, evalObjD]
      rw [← D.star.ten_comp, ← D.star.ten_comp, ha, hb]

private def evalCellRawD {C : SmallCat} (D : DuoidalStr C) {n : Nat} :
    {t1 t2 : DuoidTerm n} → DuoidCell t1 t2 → (x : Fin n → C.Obj) →
    C.Hom (evalObjD D t1 x) (evalObjD D t2 x)
  | _, _, .id t, x => C.id (evalObjD D t x)
  | _, _, .comp β α, x => C.comp (evalCellRawD D β x) (evalCellRawD D α x)
  | _, _, .diamMap α β, x => D.diam.tenMap (evalCellRawD D α x) (evalCellRawD D β x)
  | _, _, .starMap α β, x => D.star.tenMap (evalCellRawD D α x) (evalCellRawD D β x)
  | _, _, .assocD a b c, x => eqToHom (D.diam.assoc_obj (evalObjD D a x) (evalObjD D b x) (evalObjD D c x))
  | _, _, .assocD_inv a b c, x => eqToHom (D.diam.assoc_obj (evalObjD D a x) (evalObjD D b x) (evalObjD D c x)).symm
  | _, _, .unitDL a, x => eqToHom (D.diam.unit_left_obj (evalObjD D a x))
  | _, _, .unitDL_inv a, x => eqToHom (D.diam.unit_left_obj (evalObjD D a x)).symm
  | _, _, .unitDR a, x => eqToHom (D.diam.unit_right_obj (evalObjD D a x))
  | _, _, .unitDR_inv a, x => eqToHom (D.diam.unit_right_obj (evalObjD D a x)).symm
  | _, _, .assocS a b c, x => eqToHom (D.star.assoc_obj (evalObjD D a x) (evalObjD D b x) (evalObjD D c x))
  | _, _, .assocS_inv a b c, x => eqToHom (D.star.assoc_obj (evalObjD D a x) (evalObjD D b x) (evalObjD D c x)).symm
  | _, _, .unitSL a, x => eqToHom (D.star.unit_left_obj (evalObjD D a x))
  | _, _, .unitSL_inv a, x => eqToHom (D.star.unit_left_obj (evalObjD D a x)).symm
  | _, _, .unitSR a, x => eqToHom (D.star.unit_right_obj (evalObjD D a x))
  | _, _, .unitSR_inv a, x => eqToHom (D.star.unit_right_obj (evalObjD D a x)).symm
  | _, _, .interchange a b c d, x =>
      D.zeta (evalObjD D a x) (evalObjD D b x) (evalObjD D c x) (evalObjD D d x)
  | _, _, .deltaI, _ => D.deltaI
  | _, _, .muJ, _ => D.muJ
  | _, _, .iota, _ => D.iota

private theorem evalCellRawD_resp_eq {C : SmallCat} (D : DuoidalStr C)
    {n : Nat} {t1 t2 : DuoidTerm n} {α β : DuoidCell t1 t2}
    (h : DuoidCellEq α β) (x : Fin n → C.Obj) :
    evalCellRawD D α x = evalCellRawD D β x := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2
  | comp_cong _ _ ih1 ih2 => dsimp only [evalCellRawD]; rw [ih1, ih2]
  | diam_cong _ _ ih1 ih2 => dsimp only [evalCellRawD]; rw [ih1, ih2]
  | star_cong _ _ ih1 ih2 => dsimp only [evalCellRawD]; rw [ih1, ih2]
  | id_comp α => exact C.id_comp (evalCellRawD D α x)
  | comp_id α => exact C.comp_id (evalCellRawD D α x)
  | comp_assoc γ β α =>
      exact C.comp_assoc (evalCellRawD D γ x) (evalCellRawD D β x) (evalCellRawD D α x)
  | diam_id a b => exact D.diam.ten_id (evalObjD D a x) (evalObjD D b x)
  | diam_comp α2 α1 β2 β1 =>
      exact D.diam.ten_comp (evalCellRawD D α2 x) (evalCellRawD D α1 x)
        (evalCellRawD D β2 x) (evalCellRawD D β1 x)
  | star_id a b => exact D.star.ten_id (evalObjD D a x) (evalObjD D b x)
  | star_comp α2 α1 β2 β1 =>
      exact D.star.ten_comp (evalCellRawD D α2 x) (evalCellRawD D α1 x)
        (evalCellRawD D β2 x) (evalCellRawD D β1 x)
  | interchange_nat f g h k =>
      exact D.zeta_nat (evalCellRawD D f x) (evalCellRawD D g x)
        (evalCellRawD D h x) (evalCellRawD D k x)
  | zeta_assoc_diam a b d e f g =>
      exact D.zeta_assoc_diam (evalObjD D a x) (evalObjD D b x) (evalObjD D d x)
        (evalObjD D e x) (evalObjD D f x) (evalObjD D g x)
  | zeta_assoc_star a b d a' b' d' =>
      exact D.zeta_assoc_star (evalObjD D a x) (evalObjD D b x) (evalObjD D d x)
        (evalObjD D a' x) (evalObjD D b' x) (evalObjD D d' x)
  | zeta_unit_diam_left a b =>
      exact D.zeta_unit_diam_left (evalObjD D a x) (evalObjD D b x)
  | zeta_unit_diam_right a b =>
      exact D.zeta_unit_diam_right (evalObjD D a x) (evalObjD D b x)
  | zeta_unit_star_left a b =>
      exact D.zeta_unit_star_left (evalObjD D a x) (evalObjD D b x)
  | zeta_unit_star_right a b =>
      exact D.zeta_unit_star_right (evalObjD D a x) (evalObjD D b x)
  | muJ_assoc => exact D.muJ_assoc
  | muJ_unit_left => exact D.muJ_unit_left
  | muJ_unit_right => exact D.muJ_unit_right
  | deltaI_coassoc => exact D.deltaI_coassoc
  | deltaI_counit_left => exact D.deltaI_counit_left
  | deltaI_counit_right => exact D.deltaI_counit_right

private theorem evalCellRawD_nat {C : SmallCat} (D : DuoidalStr C)
    {n : Nat} {t1 t2 : DuoidTerm n} (α : DuoidCell t1 t2)
    {x y : Fin n → C.Obj} (f : ∀ i, C.Hom (x i) (y i)) :
    C.comp (evalMapD D t2 f) (evalCellRawD D α x) =
    C.comp (evalCellRawD D α y) (evalMapD D t1 f) := by
  induction α with
  | id t => dsimp only [evalCellRawD]; rw [C.comp_id, C.id_comp]
  | comp β γ ihβ ihγ =>
      dsimp only [evalCellRawD]
      rw [C.comp_assoc, ihβ, ← C.comp_assoc, ihγ, C.comp_assoc]
  | diamMap γ δ ihγ ihδ =>
      dsimp only [evalCellRawD, evalMapD, evalObjD]
      rw [← D.diam.ten_comp, ← D.diam.ten_comp, ihγ, ihδ]
  | starMap γ δ ihγ ihδ =>
      dsimp only [evalCellRawD, evalMapD, evalObjD]
      rw [← D.star.ten_comp, ← D.star.ten_comp, ihγ, ihδ]
  | assocD a b c =>
      exact (D.diam.assoc_map (evalMapD D a f) (evalMapD D b f) (evalMapD D c f)).symm
  | assocD_inv a b c =>
      have h := D.diam.assoc_map (evalMapD D a f) (evalMapD D b f) (evalMapD D c f)
      apply eqToHom_comp_cancel_left (D.diam.assoc_obj (evalObjD D a y) (evalObjD D b y) (evalObjD D c y))
      dsimp only [evalCellRawD, evalMapD, evalObjD]
      rw [C.comp_assoc, h, ← C.comp_assoc, eqToHom_comp_symm, C.comp_id,
          C.comp_assoc, eqToHom_comp_symm, C.id_comp]
  | unitDL a =>
      exact (D.diam.unit_left_map (evalMapD D a f)).symm
  | unitDL_inv a =>
      have h := D.diam.unit_left_map (evalMapD D a f)
      apply eqToHom_comp_cancel_left (D.diam.unit_left_obj (evalObjD D a y))
      dsimp only [evalCellRawD, evalMapD, evalObjD]
      rw [C.comp_assoc, h, ← C.comp_assoc, eqToHom_comp_symm, C.comp_id,
          C.comp_assoc, eqToHom_comp_symm, C.id_comp]
  | unitDR a =>
      exact (D.diam.unit_right_map (evalMapD D a f)).symm
  | unitDR_inv a =>
      have h := D.diam.unit_right_map (evalMapD D a f)
      apply eqToHom_comp_cancel_left (D.diam.unit_right_obj (evalObjD D a y))
      dsimp only [evalCellRawD, evalMapD, evalObjD]
      rw [C.comp_assoc, h, ← C.comp_assoc, eqToHom_comp_symm, C.comp_id,
          C.comp_assoc, eqToHom_comp_symm, C.id_comp]
  | assocS a b c =>
      exact (D.star.assoc_map (evalMapD D a f) (evalMapD D b f) (evalMapD D c f)).symm
  | assocS_inv a b c =>
      have h := D.star.assoc_map (evalMapD D a f) (evalMapD D b f) (evalMapD D c f)
      apply eqToHom_comp_cancel_left (D.star.assoc_obj (evalObjD D a y) (evalObjD D b y) (evalObjD D c y))
      dsimp only [evalCellRawD, evalMapD, evalObjD]
      rw [C.comp_assoc, h, ← C.comp_assoc, eqToHom_comp_symm, C.comp_id,
          C.comp_assoc, eqToHom_comp_symm, C.id_comp]
  | unitSL a =>
      exact (D.star.unit_left_map (evalMapD D a f)).symm
  | unitSL_inv a =>
      have h := D.star.unit_left_map (evalMapD D a f)
      apply eqToHom_comp_cancel_left (D.star.unit_left_obj (evalObjD D a y))
      dsimp only [evalCellRawD, evalMapD, evalObjD]
      rw [C.comp_assoc, h, ← C.comp_assoc, eqToHom_comp_symm, C.comp_id,
          C.comp_assoc, eqToHom_comp_symm, C.id_comp]
  | unitSR a =>
      exact (D.star.unit_right_map (evalMapD D a f)).symm
  | unitSR_inv a =>
      have h := D.star.unit_right_map (evalMapD D a f)
      apply eqToHom_comp_cancel_left (D.star.unit_right_obj (evalObjD D a y))
      dsimp only [evalCellRawD, evalMapD, evalObjD]
      rw [C.comp_assoc, h, ← C.comp_assoc, eqToHom_comp_symm, C.comp_id,
          C.comp_assoc, eqToHom_comp_symm, C.id_comp]
  | interchange a b c d =>
      exact D.zeta_nat (evalMapD D a f) (evalMapD D b f) (evalMapD D c f) (evalMapD D d f)
  | deltaI => dsimp only [evalCellRawD, evalMapD, evalObjD]; rw [D.star.ten_id, C.id_comp, C.comp_id]
  | muJ => dsimp only [evalCellRawD, evalMapD, evalObjD]; rw [D.diam.ten_id, C.id_comp, C.comp_id]
  | iota => dsimp only [evalCellRawD, evalMapD, evalObjD]; rw [C.id_comp, C.comp_id]

private theorem evalCellRawD_subst {C : SmallCat} (D : DuoidalStr C)
    {k n : Nat} {t1 t2 : DuoidTerm k} (α : DuoidCell t1 t2)
    (σ : Fin k → DuoidTerm n) (x : Fin n → C.Obj) :
    C.comp (eqToHom (evalObjD_subst D t2 σ x)) (evalCellRawD D (α.subst σ) x) =
    C.comp (evalCellRawD D α (fun i => evalObjD D (σ i) x)) (eqToHom (evalObjD_subst D t1 σ x)) := by
  induction α with
  | id t => dsimp only [DuoidCell.subst, evalCellRawD]; rw [C.comp_id, C.id_comp]
  | comp β γ ihβ ihγ =>
      dsimp only [DuoidCell.subst, evalCellRawD]
      rw [C.comp_assoc, ihβ, ← C.comp_assoc, ihγ, C.comp_assoc]
  | @diamMap a1 a2 b1 b2 γ δ ihγ ihδ =>
      have hL : eqToHom (evalObjD_subst D (.diam a2 b2) σ x) =
          D.diam.tenMap (eqToHom (evalObjD_subst D a2 σ x)) (eqToHom (evalObjD_subst D b2 σ x)) :=
        eqToHom_tenMap_eq D.diam (evalObjD_subst D a2 σ x) (evalObjD_subst D b2 σ x) _
      have hR : eqToHom (evalObjD_subst D (.diam a1 b1) σ x) =
          D.diam.tenMap (eqToHom (evalObjD_subst D a1 σ x)) (eqToHom (evalObjD_subst D b1 σ x)) :=
        eqToHom_tenMap_eq D.diam (evalObjD_subst D a1 σ x) (evalObjD_subst D b1 σ x) _
      rw [hL, hR]
      dsimp only [DuoidCell.subst, DuoidTerm.subst, evalCellRawD, evalObjD]
      rw [← D.diam.ten_comp, ← D.diam.ten_comp, ihγ, ihδ]
  | @starMap a1 a2 b1 b2 γ δ ihγ ihδ =>
      have hL : eqToHom (evalObjD_subst D (.star a2 b2) σ x) =
          D.star.tenMap (eqToHom (evalObjD_subst D a2 σ x)) (eqToHom (evalObjD_subst D b2 σ x)) :=
        eqToHom_tenMap_eq D.star (evalObjD_subst D a2 σ x) (evalObjD_subst D b2 σ x) _
      have hR : eqToHom (evalObjD_subst D (.star a1 b1) σ x) =
          D.star.tenMap (eqToHom (evalObjD_subst D a1 σ x)) (eqToHom (evalObjD_subst D b1 σ x)) :=
        eqToHom_tenMap_eq D.star (evalObjD_subst D a1 σ x) (evalObjD_subst D b1 σ x) _
      rw [hL, hR]
      dsimp only [DuoidCell.subst, DuoidTerm.subst, evalCellRawD, evalObjD]
      rw [← D.star.ten_comp, ← D.star.ten_comp, ihγ, ihδ]
  | assocD a b c =>
      exact Eq.trans (eqToHom_trans _ _) (Eq.symm (eqToHom_trans _ _))
  | assocD_inv a b c =>
      exact Eq.trans (eqToHom_trans _ _) (Eq.symm (eqToHom_trans _ _))
  | unitDL a =>
      exact Eq.trans (eqToHom_trans _ _) (Eq.symm (eqToHom_trans _ _))
  | unitDL_inv a =>
      exact Eq.trans (eqToHom_trans _ _) (Eq.symm (eqToHom_trans _ _))
  | unitDR a =>
      exact Eq.trans (eqToHom_trans _ _) (Eq.symm (eqToHom_trans _ _))
  | unitDR_inv a =>
      exact Eq.trans (eqToHom_trans _ _) (Eq.symm (eqToHom_trans _ _))
  | assocS a b c =>
      exact Eq.trans (eqToHom_trans _ _) (Eq.symm (eqToHom_trans _ _))
  | assocS_inv a b c =>
      exact Eq.trans (eqToHom_trans _ _) (Eq.symm (eqToHom_trans _ _))
  | unitSL a =>
      exact Eq.trans (eqToHom_trans _ _) (Eq.symm (eqToHom_trans _ _))
  | unitSL_inv a =>
      exact Eq.trans (eqToHom_trans _ _) (Eq.symm (eqToHom_trans _ _))
  | unitSR a =>
      exact Eq.trans (eqToHom_trans _ _) (Eq.symm (eqToHom_trans _ _))
  | unitSR_inv a =>
      exact Eq.trans (eqToHom_trans _ _) (Eq.symm (eqToHom_trans _ _))
  | interchange a b c d =>
      dsimp only [DuoidCell.subst, evalCellRawD]
      have ha := evalObjD_subst D a σ x
      have hb := evalObjD_subst D b σ x
      have hc := evalObjD_subst D c σ x
      have hd := evalObjD_subst D d σ x
      have hnat := D.zeta_nat (eqToHom ha) (eqToHom hb) (eqToHom hc) (eqToHom hd)
      rw [eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap,
          eqToHom_tenMap, eqToHom_tenMap] at hnat
      exact hnat
  | deltaI => change C.comp (C.id _) D.deltaI = C.comp D.deltaI (C.id _); rw [C.id_comp, C.comp_id]
  | muJ => change C.comp (C.id _) D.muJ = C.comp D.muJ (C.id _); rw [C.id_comp, C.comp_id]
  | iota => change C.comp (C.id _) D.iota = C.comp D.iota (C.id _); rw [C.id_comp, C.comp_id]

private def duoidalToAlg {C : SmallCat} (D : DuoidalStr C) : StrictDuoidAlg C where
  evalObj := evalObjD D
  evalMap := evalMapD D
  evalCell := fun α x => Quot.lift (fun a => evalCellRawD D a x) (fun _ _ h => evalCellRawD_resp_eq D h x) α
  evalMap_id := evalMapD_id D
  evalMap_comp := evalMapD_comp D
  evalObj_var := fun _ _ => rfl
  evalMap_var := fun {_} i {_ _} f => by
    change C.comp (C.id _) (f i) = C.comp (f i) (C.id _)
    rw [C.id_comp, C.comp_id]
  evalObj_subst := evalObjD_subst D
  evalMap_subst := evalMapD_subst D
  evalCell_id := fun _ _ => rfl
  evalCell_comp := fun _ _ _ => rfl
  evalCell_nat := fun {_ _ _} α {_ _} f => by
    induction α using Quot.ind with
    | _ a => exact evalCellRawD_nat D a f
  evalCell_subst := evalCellRawD_subst D
  evalCell_diam := fun {_ _ _ _ _} α β x => by
    have h0 : (0 : Fin 2).val = 0 := rfl
    have h1 : ¬ (1 : Fin 2).val = 0 := by decide
    dsimp only [evalCellRawD, evalMapD, evalObjD, pairTerm]
    simp only [dif_pos h0, dif_neg h1]
    change C.comp (C.id _) (D.diam.tenMap (evalCellRawD D α x) (evalCellRawD D β x)) =
      C.comp (D.diam.tenMap (C.comp (C.id _) (C.comp (evalCellRawD D α x) (C.id _)))
        (C.comp (C.id _) (C.comp (evalCellRawD D β x) (C.id _)))) (C.id _)
    simp only [C.id_comp, C.comp_id]
  evalCell_star := fun {_ _ _ _ _} α β x => by
    have h0 : (0 : Fin 2).val = 0 := rfl
    have h1 : ¬ (1 : Fin 2).val = 0 := by decide
    dsimp only [evalCellRawD, evalMapD, evalObjD, pairTerm]
    simp only [dif_pos h0, dif_neg h1]
    change C.comp (C.id _) (D.star.tenMap (evalCellRawD D α x) (evalCellRawD D β x)) =
      C.comp (D.star.tenMap (C.comp (C.id _) (C.comp (evalCellRawD D α x) (C.id _)))
        (C.comp (C.id _) (C.comp (evalCellRawD D β x) (C.id _)))) (C.id _)
    simp only [C.id_comp, C.comp_id]
  strict_assocD_obj := fun a b c x => D.diam.assoc_obj (evalObjD D a x) (evalObjD D b x) (evalObjD D c x)
  strict_assocD_cell := fun _ _ _ _ => rfl
  strict_assocD_inv_cell := fun _ _ _ _ => rfl
  strict_unitDL_obj := fun a x => D.diam.unit_left_obj (evalObjD D a x)
  strict_unitDL_cell := fun _ _ => rfl
  strict_unitDL_inv_cell := fun _ _ => rfl
  strict_unitDR_obj := fun a x => D.diam.unit_right_obj (evalObjD D a x)
  strict_unitDR_cell := fun _ _ => rfl
  strict_unitDR_inv_cell := fun _ _ => rfl
  strict_assocS_obj := fun a b c x => D.star.assoc_obj (evalObjD D a x) (evalObjD D b x) (evalObjD D c x)
  strict_assocS_cell := fun _ _ _ _ => rfl
  strict_assocS_inv_cell := fun _ _ _ _ => rfl
  strict_unitSL_obj := fun a x => D.star.unit_left_obj (evalObjD D a x)
  strict_unitSL_cell := fun _ _ => rfl
  strict_unitSL_inv_cell := fun _ _ => rfl
  strict_unitSR_obj := fun a x => D.star.unit_right_obj (evalObjD D a x)
  strict_unitSR_cell := fun _ _ => rfl
  strict_unitSR_inv_cell := fun _ _ => rfl

private def pairObj {α : Type} (a b : α) : Fin 2 → α :=
  fun i => if i.val = 0 then a else b

private theorem pairObj_zero {α : Type} (a b : α) {i : Fin 2} (h : i.val = 0) :
    pairObj a b i = a := by simp only [pairObj, if_pos h]

private theorem pairObj_one {α : Type} (a b : α) {i : Fin 2} (h : ¬ i.val = 0) :
    pairObj a b i = b := by simp only [pairObj, if_neg h]

private def pairHom {C : SmallCat} {A A' B B' : C.Obj}
    (f : C.Hom A A') (g : C.Hom B B') :
    ∀ i : Fin 2, C.Hom (pairObj A B i) (pairObj A' B' i) :=
  fun i =>
    if h : i.val = 0 then
      C.comp (eqToHom (by simp only [pairObj, if_pos h]))
        (C.comp f (eqToHom (by simp only [pairObj, if_pos h])))
    else
      C.comp (eqToHom (by simp only [pairObj, if_neg h]))
        (C.comp g (eqToHom (by simp only [pairObj, if_neg h])))

private theorem pairHom_id {C : SmallCat} (A B : C.Obj) :
    pairHom (C.id A) (C.id B) = fun i => C.id (pairObj A B i) := by
  funext i
  dsimp only [pairHom]
  by_cases h : i.val = 0
  · simp only [dif_pos h, C.id_comp, eqToHom_trans]
    rfl
  · simp only [dif_neg h, C.id_comp, eqToHom_trans]
    rfl

private theorem pairHom_comp {C : SmallCat} {A A' A'' B B' B'' : C.Obj}
    (f2 : C.Hom A' A'') (f1 : C.Hom A A') (g2 : C.Hom B' B'') (g1 : C.Hom B B') :
    pairHom (C.comp f2 f1) (C.comp g2 g1) =
    fun i => C.comp (pairHom f2 g2 i) (pairHom f1 g1 i) := by
  funext i
  dsimp only [pairHom]
  by_cases h : i.val = 0
  · simp only [dif_pos h, ← C.comp_assoc]
    congr 1; congr 1
    rw [C.comp_assoc (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_self, C.id_comp]
  · simp only [dif_neg h, ← C.comp_assoc]
    congr 1; congr 1
    rw [C.comp_assoc (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_self, C.id_comp]

private def tripleObj {α : Type} (a b c : α) : Fin 3 → α :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c

private def quadObj {α : Type} (a b c d : α) : Fin 4 → α :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

private def hexObj {α : Type} (a b c d e f : α) : Fin 6 → α :=
  fun i =>
    if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c
    else if i.val = 3 then d else if i.val = 4 then e else f

private theorem evalObj_diam_eq {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} (a b : DuoidTerm n) (x : Fin n → C.Obj) :
    A.evalObj (.diam a b) x =
    A.evalObj (.diam (.var 0) (.var 1)) (pairObj (A.evalObj a x) (A.evalObj b x)) := by
  have hsub := A.evalObj_subst (.diam (.var 0) (.var 1)) (pairTerm a b) x
  have hfun : (fun i : Fin 2 => A.evalObj (pairTerm a b i) x) =
      pairObj (A.evalObj a x) (A.evalObj b x) := by
    funext i; dsimp only [pairTerm, pairObj]; split <;> rfl
  rw [hfun] at hsub
  exact hsub

private theorem evalObj_star_eq {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} (a b : DuoidTerm n) (x : Fin n → C.Obj) :
    A.evalObj (.star a b) x =
    A.evalObj (.star (.var 0) (.var 1)) (pairObj (A.evalObj a x) (A.evalObj b x)) := by
  have hsub := A.evalObj_subst (.star (.var 0) (.var 1)) (pairTerm a b) x
  have hfun : (fun i : Fin 2 => A.evalObj (pairTerm a b i) x) =
      pairObj (A.evalObj a x) (A.evalObj b x) := by
    funext i; dsimp only [pairTerm, pairObj]; split <;> rfl
  rw [hfun] at hsub
  exact hsub

private theorem evalObj_unitD_eq {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} (x : Fin n → C.Obj) :
    A.evalObj (.unitD : DuoidTerm n) x = A.evalObj (.unitD : DuoidTerm 0) Fin.elim0 := by
  have hsub := A.evalObj_subst (.unitD : DuoidTerm 0) (fun i => Fin.elim0 i) x
  have hfun : (fun i : Fin 0 => A.evalObj (Fin.elim0 i) x) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  rw [hfun] at hsub
  exact hsub

private theorem evalObj_unitS_eq {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} (x : Fin n → C.Obj) :
    A.evalObj (.unitS : DuoidTerm n) x = A.evalObj (.unitS : DuoidTerm 0) Fin.elim0 := by
  have hsub := A.evalObj_subst (.unitS : DuoidTerm 0) (fun i => Fin.elim0 i) x
  have hfun : (fun i : Fin 0 => A.evalObj (Fin.elim0 i) x) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  rw [hfun] at hsub
  exact hsub

private theorem evalMap_congr_fun {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} (t : DuoidTerm n) {x y x' y' : Fin n → C.Obj}
    (hx : x = x') (hy : y = y')
    (f : ∀ i, C.Hom (x i) (y i)) (g : ∀ i, C.Hom (x' i) (y' i))
    (hfg : ∀ i, C.comp (eqToHom (congrFun hy i)) (f i) =
                C.comp (g i) (eqToHom (congrFun hx i))) :
    C.comp (eqToHom (congrArg (A.evalObj t) hy)) (A.evalMap t f) =
    C.comp (A.evalMap t g) (eqToHom (congrArg (A.evalObj t) hx)) := by
  subst hx; subst hy
  rw [eqToHom_rfl, eqToHom_rfl, C.id_comp, C.comp_id]
  have hfg' : f = g := by
    funext i
    have hi := hfg i
    rw [eqToHom_rfl, eqToHom_rfl, C.id_comp, C.comp_id] at hi
    exact hi
  rw [hfg']

private theorem evalCell_congr_fun {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} {t1 t2 : DuoidTerm n} (α : DuoidHom t1 t2)
    {x x' : Fin n → C.Obj} (hx : x = x') :
    C.comp (eqToHom (congrArg (A.evalObj t2) hx)) (A.evalCell α x) =
    C.comp (A.evalCell α x') (eqToHom (congrArg (A.evalObj t1) hx)) := by
  subst hx
  rw [eqToHom_rfl, eqToHom_rfl, C.id_comp, C.comp_id]

private def algDiam {C : SmallCat} (A : StrictDuoidAlg C) : StrictMonStr C where
  tenObj := fun X Y => A.evalObj (.diam (.var 0) (.var 1)) (pairObj X Y)
  tenMap := fun f g => A.evalMap (.diam (.var 0) (.var 1)) (pairHom f g)
  unit := A.evalObj (.unitD : DuoidTerm 0) Fin.elim0
  ten_id := fun X Y => by
    rw [pairHom_id, A.evalMap_id]
  ten_comp := fun f2 f1 g2 g1 => by
    rw [pairHom_comp, A.evalMap_comp]
  assoc_obj := fun X Y Z => by
    let x := tripleObj X Y Z
    have hL : A.evalObj (.diam (.diam (.var 0) (.var 1)) (.var 2)) x =
        A.evalObj (.diam (.var 0) (.var 1))
          (pairObj (A.evalObj (.diam (.var 0) (.var 1)) (pairObj X Y)) Z) := by
      rw [evalObj_diam_eq A (.diam (.var 0) (.var 1)) (.var 2) x,
          evalObj_diam_eq A (.var 0) (.var 1) x,
          A.evalObj_var 0 x, A.evalObj_var 1 x, A.evalObj_var 2 x]
      rfl
    have hR : A.evalObj (.diam (.var 0) (.diam (.var 1) (.var 2))) x =
        A.evalObj (.diam (.var 0) (.var 1))
          (pairObj X (A.evalObj (.diam (.var 0) (.var 1)) (pairObj Y Z))) := by
      rw [evalObj_diam_eq A (.var 0) (.diam (.var 1) (.var 2)) x,
          evalObj_diam_eq A (.var 1) (.var 2) x,
          A.evalObj_var 0 x, A.evalObj_var 1 x, A.evalObj_var 2 x]
      rfl
    exact Eq.trans hL.symm (Eq.trans (A.strict_assocD_obj (.var 0) (.var 1) (.var 2) x) hR)
  unit_left_obj := fun X => by
    let x : Fin 1 → C.Obj := fun _ => X
    have hL : A.evalObj (.diam .unitD (.var 0)) x =
        A.evalObj (.diam (.var 0) (.var 1)) (pairObj (A.evalObj (.unitD : DuoidTerm 0) Fin.elim0) X) := by
      rw [evalObj_diam_eq A .unitD (.var 0) x, evalObj_unitD_eq A x, A.evalObj_var 0 x]
    exact Eq.trans hL.symm (Eq.trans (A.strict_unitDL_obj (.var 0) x) (A.evalObj_var 0 x))
  unit_right_obj := fun X => by
    let x : Fin 1 → C.Obj := fun _ => X
    have hL : A.evalObj (.diam (.var 0) .unitD) x =
        A.evalObj (.diam (.var 0) (.var 1)) (pairObj X (A.evalObj (.unitD : DuoidTerm 0) Fin.elim0)) := by
      rw [evalObj_diam_eq A (.var 0) .unitD x, evalObj_unitD_eq A x, A.evalObj_var 0 x]
    exact Eq.trans hL.symm (Eq.trans (A.strict_unitDR_obj (.var 0) x) (A.evalObj_var 0 x))
  assoc_map := fun {X Y Z X' Y' Z'} f g h => by
    let x := tripleObj X Y Z
    let y := tripleObj X' Y' Z'
    let m : ∀ i : Fin 3, C.Hom (x i) (y i) := fun i =>
      if h0 : i.val = 0 then
        C.comp (eqToHom (by simp only [y, tripleObj, if_pos h0]))
          (C.comp f (eqToHom (by simp only [x, tripleObj, if_pos h0])))
      else if h1 : i.val = 1 then
        C.comp (eqToHom (by simp only [y, tripleObj, if_neg h0, if_pos h1]))
          (C.comp g (eqToHom (by simp only [x, tripleObj, if_neg h0, if_pos h1])))
      else
        C.comp (eqToHom (by simp only [y, tripleObj, if_neg h0, if_neg h1]))
          (C.comp h (eqToHom (by simp only [x, tripleObj, if_neg h0, if_neg h1])))
    have hnat := A.evalCell_nat (Quot.mk _ (.assocD (.var 0) (.var 1) (.var 2))) m
    rw [A.strict_assocD_cell, A.strict_assocD_cell] at hnat
    have hL : C.comp (eqToHom (by
        rw [evalObj_diam_eq A (.diam (.var 0) (.var 1)) (.var 2) y,
            evalObj_diam_eq A (.var 0) (.var 1) y,
            A.evalObj_var 0 y, A.evalObj_var 1 y, A.evalObj_var 2 y]; rfl :
        A.evalObj (.diam (.diam (.var 0) (.var 1)) (.var 2)) y =
        A.evalObj (.diam (.var 0) (.var 1))
          (pairObj (A.evalObj (.diam (.var 0) (.var 1)) (pairObj X' Y')) Z')))
      (A.evalMap (.diam (.diam (.var 0) (.var 1)) (.var 2)) m) =
      C.comp (A.evalMap (.diam (.var 0) (.var 1))
        (pairHom (A.evalMap (.diam (.var 0) (.var 1)) (pairHom f g)) h))
        (eqToHom (by
        rw [evalObj_diam_eq A (.diam (.var 0) (.var 1)) (.var 2) x,
            evalObj_diam_eq A (.var 0) (.var 1) x,
            A.evalObj_var 0 x, A.evalObj_var 1 x, A.evalObj_var 2 x]; rfl :
        A.evalObj (.diam (.diam (.var 0) (.var 1)) (.var 2)) x =
        A.evalObj (.diam (.var 0) (.var 1))
          (pairObj (A.evalObj (.diam (.var 0) (.var 1)) (pairObj X Y)) Z))) := by
      have h1 := A.evalMap_subst (.diam (.var 0) (.var 1)) (pairTerm (.diam (.var 0) (.var 1)) (.var 2)) m
      have h2 := A.evalMap_subst (.diam (.var 0) (.var 1)) (pairTerm (.var 0) (.var 1)) m
      have hc := evalMap_congr_fun A (.diam (.var 0) (.var 1))
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · rw [evalObj_diam_eq A (.var 0) (.var 1) x, A.evalObj_var 0 x, A.evalObj_var 1 x]; rfl
            · exact A.evalObj_var 2 x)
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · rw [evalObj_diam_eq A (.var 0) (.var 1) y, A.evalObj_var 0 y, A.evalObj_var 1 y]; rfl
            · exact A.evalObj_var 2 y)
        (fun i => A.evalMap (pairTerm (.diam (.var 0) (.var 1)) (.var 2) i) m)
        (pairHom (A.evalMap (.diam (.var 0) (.var 1)) (pairHom f g)) h)
        (fun i => by
          by_cases hi : i.val = 0
          · dsimp only [pairTerm, pairHom]
            simp only [dif_pos hi]
            have hc2 := evalMap_congr_fun A (.diam (.var 0) (.var 1))
              (by funext j; dsimp only [pairTerm, pairObj]; split
                  · exact A.evalObj_var 0 x
                  · exact A.evalObj_var 1 x)
              (by funext j; dsimp only [pairTerm, pairObj]; split
                  · exact A.evalObj_var 0 y
                  · exact A.evalObj_var 1 y)
              (fun j => A.evalMap (pairTerm (.var 0) (.var 1) j) m)
              (pairHom f g)
              (fun j => by
                match j with
                | ⟨0, _⟩ =>
                  dsimp only [pairTerm, pairHom]
                  dsimp
                  have hv := A.evalMap_var (0 : Fin 3) m
                  have hm_i : m 0 = C.comp (eqToHom (rfl : tripleObj X' Y' Z' 0 = X').symm) (C.comp f (eqToHom (rfl : tripleObj X Y Z 0 = X))) := rfl
                  rw [hm_i] at hv
                  simp only [← C.comp_assoc] at hv ⊢
                  exact hv.trans (congrArg (C.comp _) (C.comp_assoc _ _ _).symm)
                | ⟨1, _⟩ =>
                  dsimp only [pairTerm, pairHom]
                  simp only [dif_neg (by decide : ¬ (1 : Nat) = 0)]
                  dsimp
                  have hv := A.evalMap_var (1 : Fin 3) m
                  have hm_i : m 1 = C.comp (eqToHom (rfl : tripleObj X' Y' Z' 1 = Y').symm) (C.comp g (eqToHom (rfl : tripleObj X Y Z 1 = Y))) := rfl
                  rw [hm_i] at hv
                  simp only [← C.comp_assoc] at hv ⊢
                  exact hv.trans (congrArg (C.comp _) (C.comp_assoc _ _ _).symm))
            have htot := Eq.trans (C.comp_assoc _ _ _).symm
              (Eq.trans (congrArg (C.comp _) h2) (Eq.trans (C.comp_assoc _ _ _)
                (Eq.trans (congrArg (fun u => C.comp u _) hc2) (C.comp_assoc _ _ _).symm)))
            rw [eqToHom_trans] at htot
            have hfin := congrArg (C.comp (eqToHom (pairObj_zero (A.evalObj (.diam (.var 0) (.var 1)) (pairObj X' Y')) Z' hi).symm)) htot
            cases i with
            | mk iv ilt =>
              cases iv with
              | zero =>
                change C.comp (eqToHom _) (A.evalMap (.diam (.var 0) (.var 1)) m) =
                  C.comp (C.comp (eqToHom _) (C.comp (A.evalMap (.diam (.var 0) (.var 1)) (pairHom f g)) (eqToHom _))) (eqToHom _)
                simp only [C.comp_assoc, eqToHom_trans] at hfin ⊢
                exact hfin.trans (Eq.trans (congrArg (C.comp _) (eqToHom_trans _ _).symm) (C.comp_assoc _ _ _))
              | succ _ => exact False.elim (Nat.succ_ne_zero _ hi)
          · match i with
            | ⟨0, _⟩ => exact False.elim (hi rfl)
            | ⟨1, _⟩ =>
              change C.comp (eqToHom _) (A.evalMap (.var 2) m) =
                C.comp (C.comp (eqToHom _) (C.comp h (eqToHom _))) (eqToHom _)
              have hv := A.evalMap_var (2 : Fin 3) m
              have hm2 : m 2 = C.comp (eqToHom (rfl : tripleObj X' Y' Z' 2 = Z').symm)
                  (C.comp h (eqToHom (rfl : tripleObj X Y Z 2 = Z))) := rfl
              rw [hm2] at hv
              have hfin := congrArg (C.comp (eqToHom (pairObj_one (A.evalObj (.diam (.var 0) (.var 1)) (pairObj X' Y')) Z' hi).symm)) hv
              have hfin' := Eq.trans (congrArg (fun u => C.comp u _) (eqToHom_trans _ _).symm)
                (Eq.trans (C.comp_assoc _ _ _).symm (Eq.trans hfin (C.comp_assoc _ _ _)))
              exact hfin'.trans (congrArg (fun u => C.comp u _)
                (Eq.trans (C.comp_assoc _ _ _) (congrArg (fun v => C.comp v _) (eqToHom_trans _ _)))))
      have htot := Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) h1) (Eq.trans (C.comp_assoc _ _ _)
          (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
      simp only [eqToHom_trans] at htot; exact htot
    have hR : C.comp (eqToHom (by
        rw [evalObj_diam_eq A (.var 0) (.diam (.var 1) (.var 2)) y,
            evalObj_diam_eq A (.var 1) (.var 2) y,
            A.evalObj_var 0 y, A.evalObj_var 1 y, A.evalObj_var 2 y]; rfl :
        A.evalObj (.diam (.var 0) (.diam (.var 1) (.var 2))) y =
        A.evalObj (.diam (.var 0) (.var 1))
          (pairObj X' (A.evalObj (.diam (.var 0) (.var 1)) (pairObj Y' Z')))))
      (A.evalMap (.diam (.var 0) (.diam (.var 1) (.var 2))) m) =
      C.comp (A.evalMap (.diam (.var 0) (.var 1))
        (pairHom f (A.evalMap (.diam (.var 0) (.var 1)) (pairHom g h))))
        (eqToHom (by
        rw [evalObj_diam_eq A (.var 0) (.diam (.var 1) (.var 2)) x,
            evalObj_diam_eq A (.var 1) (.var 2) x,
            A.evalObj_var 0 x, A.evalObj_var 1 x, A.evalObj_var 2 x]; rfl :
        A.evalObj (.diam (.var 0) (.diam (.var 1) (.var 2))) x =
        A.evalObj (.diam (.var 0) (.var 1))
          (pairObj X (A.evalObj (.diam (.var 0) (.var 1)) (pairObj Y Z))))) := by
      have h1 := A.evalMap_subst (.diam (.var 0) (.var 1)) (pairTerm (.var 0) (.diam (.var 1) (.var 2))) m
      have h2 := A.evalMap_subst (.diam (.var 0) (.var 1)) (pairTerm (.var 1) (.var 2)) m
      have hc := evalMap_congr_fun A (.diam (.var 0) (.var 1))
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · exact A.evalObj_var 0 x
            · rw [evalObj_diam_eq A (.var 1) (.var 2) x, A.evalObj_var 1 x, A.evalObj_var 2 x]; rfl)
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · exact A.evalObj_var 0 y
            · rw [evalObj_diam_eq A (.var 1) (.var 2) y, A.evalObj_var 1 y, A.evalObj_var 2 y]; rfl)
        (fun i => A.evalMap (pairTerm (.var 0) (.diam (.var 1) (.var 2)) i) m)
        (pairHom f (A.evalMap (.diam (.var 0) (.var 1)) (pairHom g h)))
        (fun i => by
          by_cases hi : i.val = 0
          · have hi0 : i = ⟨0, by decide⟩ := Fin.ext hi
            clear hi; subst hi0
            dsimp only [pairTerm, pairHom]
            change C.comp (eqToHom _) (A.evalMap (.var 0) m) =
              C.comp (C.comp (eqToHom _) (C.comp f (eqToHom _))) (eqToHom _)
            have hv := A.evalMap_var (0 : Fin 3) m
            have hm0 : m 0 = C.comp (eqToHom (rfl : tripleObj X' Y' Z' 0 = X').symm)
                (C.comp f (eqToHom (rfl : tripleObj X Y Z 0 = X))) := rfl
            rw [hm0] at hv
            have hfin := congrArg (C.comp (eqToHom (rfl : pairObj (y 0) (A.evalObj (.diam (.var 1) (.var 2)) y) ⟨0, by decide⟩ = y 0).symm)) hv
            have hfin' := Eq.trans (congrArg (fun u => C.comp u _) (eqToHom_trans _ _).symm)
              (Eq.trans (C.comp_assoc _ _ _).symm (Eq.trans hfin (C.comp_assoc _ _ _)))
            exact hfin'.trans (congrArg (fun u => C.comp u _)
              (Eq.trans (C.comp_assoc _ _ _) (congrArg (fun v => C.comp v _) (eqToHom_trans _ _))))
          · have hi1 : i = ⟨1, by decide⟩ := by cases i with | mk v hv => match v, hv with | 0, _ => exact absurd rfl hi | 1, _ => rfl
            subst hi1
            dsimp only [pairTerm, pairHom]
            simp only [dif_neg hi]
            have hc2 := evalMap_congr_fun A (.diam (.var 0) (.var 1))
              (by funext j; dsimp only [pairTerm, pairObj]; split
                  · exact A.evalObj_var 1 x
                  · exact A.evalObj_var 2 x)
              (by funext j; dsimp only [pairTerm, pairObj]; split
                  · exact A.evalObj_var 1 y
                  · exact A.evalObj_var 2 y)
              (fun j => A.evalMap (pairTerm (.var 1) (.var 2) j) m)
              (pairHom g h)
              (fun j => by
                match j with
                | ⟨0, _⟩ =>
                  dsimp only [pairTerm, pairHom]
                  dsimp
                  have hv := A.evalMap_var (1 : Fin 3) m
                  have hm_i : m 1 = C.comp (eqToHom (rfl : tripleObj X' Y' Z' 1 = Y').symm) (C.comp g (eqToHom (rfl : tripleObj X Y Z 1 = Y))) := rfl
                  rw [hm_i] at hv
                  simp only [← C.comp_assoc] at hv ⊢
                  exact hv.trans (congrArg (C.comp _) (C.comp_assoc _ _ _).symm)
                | ⟨1, _⟩ =>
                  dsimp only [pairTerm, pairHom]
                  simp only [dif_neg (by decide : ¬ (1 : Nat) = 0)]
                  dsimp
                  have hv := A.evalMap_var (2 : Fin 3) m
                  have hm_i : m 2 = C.comp (eqToHom (rfl : tripleObj X' Y' Z' 2 = Z').symm) (C.comp h (eqToHom (rfl : tripleObj X Y Z 2 = Z))) := rfl
                  rw [hm_i] at hv
                  simp only [← C.comp_assoc] at hv ⊢
                  exact hv.trans (congrArg (C.comp _) (C.comp_assoc _ _ _).symm))
            have htot := Eq.trans (C.comp_assoc _ _ _).symm
              (Eq.trans (congrArg (C.comp _) h2) (Eq.trans (C.comp_assoc _ _ _)
                (Eq.trans (congrArg (fun u => C.comp u _) hc2) (C.comp_assoc _ _ _).symm)))
            rw [eqToHom_trans] at htot
            have hfin := congrArg (C.comp (eqToHom (pairObj_one (y 0) (A.evalObj (.diam (.var 0) (.var 1)) (pairObj Y' Z')) hi).symm)) htot
            rw [C.comp_assoc, eqToHom_trans, C.comp_assoc, C.comp_assoc] at hfin
            simp only [C.comp_assoc]
            exact hfin.trans (comp_eqToHom_right3 _ _ _ _ _ _))
      have htot := Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) h1) (Eq.trans (C.comp_assoc _ _ _)
          (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
      simp only [eqToHom_trans] at htot; exact htot
    apply eqToHom_comp_cancel_right (by
      rw [evalObj_diam_eq A (.diam (.var 0) (.var 1)) (.var 2) x,
          evalObj_diam_eq A (.var 0) (.var 1) x,
          A.evalObj_var 0 x, A.evalObj_var 1 x, A.evalObj_var 2 x]; rfl :
      A.evalObj (.diam (.diam (.var 0) (.var 1)) (.var 2)) x =
      A.evalObj (.diam (.var 0) (.var 1))
        (pairObj (A.evalObj (.diam (.var 0) (.var 1)) (pairObj X Y)) Z))
    rw [← C.comp_assoc, ← hL, C.comp_assoc, eqToHom_trans,
        ← C.comp_assoc, eqToHom_trans]
    have hstep := congrArg (C.comp (eqToHom (by
        rw [evalObj_diam_eq A (.var 0) (.diam (.var 1) (.var 2)) y,
            evalObj_diam_eq A (.var 1) (.var 2) y,
            A.evalObj_var 0 y, A.evalObj_var 1 y, A.evalObj_var 2 y]; rfl :
        A.evalObj (.diam (.var 0) (.diam (.var 1) (.var 2))) y =
        A.evalObj (.diam (.var 0) (.var 1))
          (pairObj X' (A.evalObj (.diam (.var 0) (.var 1)) (pairObj Y' Z')))))) hnat
    rw [C.comp_assoc, hR, ← C.comp_assoc, eqToHom_trans, C.comp_assoc, eqToHom_trans] at hstep
    exact hstep.symm
  unit_left_map := fun {X X'} f => by
    let x : Fin 1 → C.Obj := fun _ => X
    let y : Fin 1 → C.Obj := fun _ => X'
    let m : ∀ i : Fin 1, C.Hom (x i) (y i) := fun _ => f
    have hnat := A.evalCell_nat (Quot.mk _ (.unitDL (.var 0))) m
    rw [A.strict_unitDL_cell, A.strict_unitDL_cell] at hnat
    have h1 := A.evalMap_subst (.diam (.var 0) (.var 1)) (pairTerm .unitD (.var 0)) m
    have hc := evalMap_congr_fun A (.diam (.var 0) (.var 1))
      (by funext i; dsimp only [pairTerm, pairObj]; split
          · exact evalObj_unitD_eq A x
          · exact A.evalObj_var 0 x)
      (by funext i; dsimp only [pairTerm, pairObj]; split
          · exact evalObj_unitD_eq A y
          · exact A.evalObj_var 0 y)
      (fun i => A.evalMap (pairTerm .unitD (.var 0) i) m)
      (pairHom (C.id (A.evalObj (.unitD : DuoidTerm 0) Fin.elim0)) f)
      (fun i => by
        match i with
        | ⟨0, _⟩ =>
          dsimp only [pairTerm, pairHom]
          change C.comp (eqToHom _) (A.evalMap ((.unitD : DuoidTerm 0).subst fun j => j.elim0) m) =
            C.comp (C.comp (eqToHom _) (C.comp (C.id _) (eqToHom _))) (eqToHom _)
          have hu := A.evalMap_subst (.unitD : DuoidTerm 0) (fun j => Fin.elim0 j) m
          have heq := evalMap_congr_fun A (.unitD : DuoidTerm 0)
            (funext fun j => Fin.elim0 j) (funext fun j => Fin.elim0 j)
            (fun j => A.evalMap (Fin.elim0 j) m) (fun j => C.id (Fin.elim0 j))
            (fun j => Fin.elim0 j)
          rw [A.evalMap_id, C.id_comp] at heq
          have hu2 := congrArg (C.comp (eqToHom (congrArg (A.evalObj (.unitD : DuoidTerm 0))
            (funext fun j => Fin.elim0 j : (fun k => A.evalObj (Fin.elim0 k) y) = Fin.elim0)))) hu
          rw [C.comp_assoc, C.comp_assoc, heq, eqToHom_trans, eqToHom_trans] at hu2
          rw [C.id_comp, eqToHom_trans]
          exact hu2.trans (eqToHom_trans _ _).symm
        | ⟨1, _⟩ =>
          dsimp only [pairTerm, pairHom]
          change C.comp (eqToHom _) (A.evalMap (.var 0) m) =
            C.comp (C.comp (eqToHom _) (C.comp f (eqToHom _))) (eqToHom _)
          have hv := A.evalMap_var (0 : Fin 1) m
          have hr : C.comp (C.comp (eqToHom (rfl : X' = X')) (C.comp f (eqToHom (rfl : X = X)))) (eqToHom (A.evalObj_var 0 x)) =
              C.comp f (eqToHom (A.evalObj_var 0 x)) := by
            rw [eqToHom_rfl, C.id_comp, eqToHom_rfl, C.comp_id]
          exact hv.trans hr.symm)
    have hL : C.comp (eqToHom (by
        rw [evalObj_diam_eq A .unitD (.var 0) y, evalObj_unitD_eq A y, A.evalObj_var 0 y] :
        A.evalObj (.diam .unitD (.var 0)) y =
        A.evalObj (.diam (.var 0) (.var 1)) (pairObj (A.evalObj (.unitD : DuoidTerm 0) Fin.elim0) X')))
      (A.evalMap (.diam .unitD (.var 0)) m) =
      C.comp (A.evalMap (.diam (.var 0) (.var 1)) (pairHom (C.id (A.evalObj (.unitD : DuoidTerm 0) Fin.elim0)) f))
        (eqToHom (by
        rw [evalObj_diam_eq A .unitD (.var 0) x, evalObj_unitD_eq A x, A.evalObj_var 0 x] :
        A.evalObj (.diam .unitD (.var 0)) x =
        A.evalObj (.diam (.var 0) (.var 1)) (pairObj (A.evalObj (.unitD : DuoidTerm 0) Fin.elim0) X))) := by
      have htot := Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) h1) (Eq.trans (C.comp_assoc _ _ _)
          (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
      simp only [eqToHom_trans] at htot; exact htot
    apply eqToHom_comp_cancel_right (by
      rw [evalObj_diam_eq A .unitD (.var 0) x, evalObj_unitD_eq A x, A.evalObj_var 0 x] :
      A.evalObj (.diam .unitD (.var 0)) x =
      A.evalObj (.diam (.var 0) (.var 1)) (pairObj (A.evalObj (.unitD : DuoidTerm 0) Fin.elim0) X))
    rw [← C.comp_assoc, ← hL, C.comp_assoc, eqToHom_trans, ← C.comp_assoc, eqToHom_trans]
    have hv := A.evalMap_var (0 : Fin 1) m
    have hstep := congrArg (C.comp (eqToHom (A.evalObj_var 0 y))) hnat
    rw [C.comp_assoc, hv, ← C.comp_assoc, eqToHom_trans, C.comp_assoc, eqToHom_trans] at hstep
    exact hstep.symm
  unit_right_map := fun {X X'} f => by
    let x : Fin 1 → C.Obj := fun _ => X
    let y : Fin 1 → C.Obj := fun _ => X'
    let m : ∀ i : Fin 1, C.Hom (x i) (y i) := fun _ => f
    have hnat := A.evalCell_nat (Quot.mk _ (.unitDR (.var 0))) m
    rw [A.strict_unitDR_cell, A.strict_unitDR_cell] at hnat
    have h1 := A.evalMap_subst (.diam (.var 0) (.var 1)) (pairTerm (.var 0) .unitD) m
    have hc := evalMap_congr_fun A (.diam (.var 0) (.var 1))
      (by funext i; dsimp only [pairTerm, pairObj]; split
          · exact A.evalObj_var 0 x
          · exact evalObj_unitD_eq A x)
      (by funext i; dsimp only [pairTerm, pairObj]; split
          · exact A.evalObj_var 0 y
          · exact evalObj_unitD_eq A y)
      (fun i => A.evalMap (pairTerm (.var 0) .unitD i) m)
      (pairHom f (C.id (A.evalObj (.unitD : DuoidTerm 0) Fin.elim0)))
      (fun i => by
        match i with
        | ⟨0, _⟩ =>
          dsimp only [pairTerm, pairHom]
          change C.comp (eqToHom _) (A.evalMap (.var 0) m) =
            C.comp (C.comp (eqToHom _) (C.comp f (eqToHom _))) (eqToHom _)
          have hv := A.evalMap_var (0 : Fin 1) m
          have hr : C.comp (C.comp (eqToHom (rfl : X' = X')) (C.comp f (eqToHom (rfl : X = X)))) (eqToHom (A.evalObj_var 0 x)) =
              C.comp f (eqToHom (A.evalObj_var 0 x)) := by
            rw [eqToHom_rfl, C.id_comp, eqToHom_rfl, C.comp_id]
          exact hv.trans hr.symm
        | ⟨1, _⟩ =>
          dsimp only [pairTerm, pairHom]
          change C.comp (eqToHom _) (A.evalMap ((.unitD : DuoidTerm 0).subst fun j => j.elim0) m) =
            C.comp (C.comp (eqToHom _) (C.comp (C.id _) (eqToHom _))) (eqToHom _)
          have hu := A.evalMap_subst (.unitD : DuoidTerm 0) (fun j => Fin.elim0 j) m
          have heq := evalMap_congr_fun A (.unitD : DuoidTerm 0)
            (funext fun j => Fin.elim0 j) (funext fun j => Fin.elim0 j)
            (fun j => A.evalMap (Fin.elim0 j) m) (fun j => C.id (Fin.elim0 j))
            (fun j => Fin.elim0 j)
          rw [A.evalMap_id, C.id_comp] at heq
          have hu2 := congrArg (C.comp (eqToHom (congrArg (A.evalObj (.unitD : DuoidTerm 0))
            (funext fun j => Fin.elim0 j : (fun k => A.evalObj (Fin.elim0 k) y) = Fin.elim0)))) hu
          rw [C.comp_assoc, C.comp_assoc, heq, eqToHom_trans, eqToHom_trans] at hu2
          rw [C.id_comp, eqToHom_trans]
          exact hu2.trans (eqToHom_trans _ _).symm)
    have hL : C.comp (eqToHom (by
        rw [evalObj_diam_eq A (.var 0) .unitD y, evalObj_unitD_eq A y, A.evalObj_var 0 y] :
        A.evalObj (.diam (.var 0) .unitD) y =
        A.evalObj (.diam (.var 0) (.var 1)) (pairObj X' (A.evalObj (.unitD : DuoidTerm 0) Fin.elim0))))
      (A.evalMap (.diam (.var 0) .unitD) m) =
      C.comp (A.evalMap (.diam (.var 0) (.var 1)) (pairHom f (C.id (A.evalObj (.unitD : DuoidTerm 0) Fin.elim0))))
        (eqToHom (by
        rw [evalObj_diam_eq A (.var 0) .unitD x, evalObj_unitD_eq A x, A.evalObj_var 0 x] :
        A.evalObj (.diam (.var 0) .unitD) x =
        A.evalObj (.diam (.var 0) (.var 1)) (pairObj X (A.evalObj (.unitD : DuoidTerm 0) Fin.elim0)))) := by
      have htot := Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) h1) (Eq.trans (C.comp_assoc _ _ _)
          (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
      simp only [eqToHom_trans] at htot; exact htot
    apply eqToHom_comp_cancel_right (by
      rw [evalObj_diam_eq A (.var 0) .unitD x, evalObj_unitD_eq A x, A.evalObj_var 0 x] :
      A.evalObj (.diam (.var 0) .unitD) x =
      A.evalObj (.diam (.var 0) (.var 1)) (pairObj X (A.evalObj (.unitD : DuoidTerm 0) Fin.elim0)))
    rw [← C.comp_assoc, ← hL, C.comp_assoc, eqToHom_trans, ← C.comp_assoc, eqToHom_trans]
    have hv := A.evalMap_var (0 : Fin 1) m
    have hstep := congrArg (C.comp (eqToHom (A.evalObj_var 0 y))) hnat
    rw [C.comp_assoc, hv, ← C.comp_assoc, eqToHom_trans, C.comp_assoc, eqToHom_trans] at hstep
    exact hstep.symm

private def algStar {C : SmallCat} (A : StrictDuoidAlg C) : StrictMonStr C where
  tenObj := fun X Y => A.evalObj (.star (.var 0) (.var 1)) (pairObj X Y)
  tenMap := fun f g => A.evalMap (.star (.var 0) (.var 1)) (pairHom f g)
  unit := A.evalObj (.unitS : DuoidTerm 0) Fin.elim0
  ten_id := fun X Y => by rw [pairHom_id, A.evalMap_id]
  ten_comp := fun f2 f1 g2 g1 => by rw [pairHom_comp, A.evalMap_comp]
  assoc_obj := fun X Y Z => by
    let x := tripleObj X Y Z
    have hL : A.evalObj (.star (.star (.var 0) (.var 1)) (.var 2)) x =
        A.evalObj (.star (.var 0) (.var 1))
          (pairObj (A.evalObj (.star (.var 0) (.var 1)) (pairObj X Y)) Z) := by
      rw [evalObj_star_eq A (.star (.var 0) (.var 1)) (.var 2) x,
          evalObj_star_eq A (.var 0) (.var 1) x,
          A.evalObj_var 0 x, A.evalObj_var 1 x, A.evalObj_var 2 x]
      rfl
    have hR : A.evalObj (.star (.var 0) (.star (.var 1) (.var 2))) x =
        A.evalObj (.star (.var 0) (.var 1))
          (pairObj X (A.evalObj (.star (.var 0) (.var 1)) (pairObj Y Z))) := by
      rw [evalObj_star_eq A (.var 0) (.star (.var 1) (.var 2)) x,
          evalObj_star_eq A (.var 1) (.var 2) x,
          A.evalObj_var 0 x, A.evalObj_var 1 x, A.evalObj_var 2 x]
      rfl
    exact Eq.trans hL.symm (Eq.trans (A.strict_assocS_obj (.var 0) (.var 1) (.var 2) x) hR)
  unit_left_obj := fun X => by
    let x : Fin 1 → C.Obj := fun _ => X
    have hL : A.evalObj (.star .unitS (.var 0)) x =
        A.evalObj (.star (.var 0) (.var 1)) (pairObj (A.evalObj (.unitS : DuoidTerm 0) Fin.elim0) X) := by
      rw [evalObj_star_eq A .unitS (.var 0) x, evalObj_unitS_eq A x, A.evalObj_var 0 x]
    exact Eq.trans hL.symm (Eq.trans (A.strict_unitSL_obj (.var 0) x) (A.evalObj_var 0 x))
  unit_right_obj := fun X => by
    let x : Fin 1 → C.Obj := fun _ => X
    have hL : A.evalObj (.star (.var 0) .unitS) x =
        A.evalObj (.star (.var 0) (.var 1)) (pairObj X (A.evalObj (.unitS : DuoidTerm 0) Fin.elim0)) := by
      rw [evalObj_star_eq A (.var 0) .unitS x, evalObj_unitS_eq A x, A.evalObj_var 0 x]
    exact Eq.trans hL.symm (Eq.trans (A.strict_unitSR_obj (.var 0) x) (A.evalObj_var 0 x))
  assoc_map := fun {X Y Z X' Y' Z'} f g h => by
    let x := tripleObj X Y Z
    let y := tripleObj X' Y' Z'
    let m : ∀ i : Fin 3, C.Hom (x i) (y i) := fun i =>
      if h0 : i.val = 0 then
        C.comp (eqToHom (by simp only [y, tripleObj, if_pos h0]))
          (C.comp f (eqToHom (by simp only [x, tripleObj, if_pos h0])))
      else if h1 : i.val = 1 then
        C.comp (eqToHom (by simp only [y, tripleObj, if_neg h0, if_pos h1]))
          (C.comp g (eqToHom (by simp only [x, tripleObj, if_neg h0, if_pos h1])))
      else
        C.comp (eqToHom (by simp only [y, tripleObj, if_neg h0, if_neg h1]))
          (C.comp h (eqToHom (by simp only [x, tripleObj, if_neg h0, if_neg h1])))
    have hnat := A.evalCell_nat (Quot.mk _ (.assocS (.var 0) (.var 1) (.var 2))) m
    rw [A.strict_assocS_cell, A.strict_assocS_cell] at hnat
    have hL : C.comp (eqToHom (by
        rw [evalObj_star_eq A (.star (.var 0) (.var 1)) (.var 2) y,
            evalObj_star_eq A (.var 0) (.var 1) y,
            A.evalObj_var 0 y, A.evalObj_var 1 y, A.evalObj_var 2 y]; rfl :
        A.evalObj (.star (.star (.var 0) (.var 1)) (.var 2)) y =
        A.evalObj (.star (.var 0) (.var 1))
          (pairObj (A.evalObj (.star (.var 0) (.var 1)) (pairObj X' Y')) Z')))
      (A.evalMap (.star (.star (.var 0) (.var 1)) (.var 2)) m) =
      C.comp (A.evalMap (.star (.var 0) (.var 1))
        (pairHom (A.evalMap (.star (.var 0) (.var 1)) (pairHom f g)) h))
        (eqToHom (by
        rw [evalObj_star_eq A (.star (.var 0) (.var 1)) (.var 2) x,
            evalObj_star_eq A (.var 0) (.var 1) x,
            A.evalObj_var 0 x, A.evalObj_var 1 x, A.evalObj_var 2 x]; rfl :
        A.evalObj (.star (.star (.var 0) (.var 1)) (.var 2)) x =
        A.evalObj (.star (.var 0) (.var 1))
          (pairObj (A.evalObj (.star (.var 0) (.var 1)) (pairObj X Y)) Z))) := by
      have h1 := A.evalMap_subst (.star (.var 0) (.var 1)) (pairTerm (.star (.var 0) (.var 1)) (.var 2)) m
      have h2 := A.evalMap_subst (.star (.var 0) (.var 1)) (pairTerm (.var 0) (.var 1)) m
      have hc := evalMap_congr_fun A (.star (.var 0) (.var 1))
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · rw [evalObj_star_eq A (.var 0) (.var 1) x, A.evalObj_var 0 x, A.evalObj_var 1 x]; rfl
            · exact A.evalObj_var 2 x)
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · rw [evalObj_star_eq A (.var 0) (.var 1) y, A.evalObj_var 0 y, A.evalObj_var 1 y]; rfl
            · exact A.evalObj_var 2 y)
        (fun i => A.evalMap (pairTerm (.star (.var 0) (.var 1)) (.var 2) i) m)
        (pairHom (A.evalMap (.star (.var 0) (.var 1)) (pairHom f g)) h)
        (fun i => by
          by_cases hi : i.val = 0
          · dsimp only [pairTerm, pairHom]
            simp only [dif_pos hi]
            have hc2 := evalMap_congr_fun A (.star (.var 0) (.var 1))
              (by funext j; dsimp only [pairTerm, pairObj]; split
                  · exact A.evalObj_var 0 x
                  · exact A.evalObj_var 1 x)
              (by funext j; dsimp only [pairTerm, pairObj]; split
                  · exact A.evalObj_var 0 y
                  · exact A.evalObj_var 1 y)
              (fun j => A.evalMap (pairTerm (.var 0) (.var 1) j) m)
              (pairHom f g)
              (fun j => by
                match j with
                | ⟨0, _⟩ =>
                  dsimp only [pairTerm, pairHom]
                  dsimp
                  have hv := A.evalMap_var (0 : Fin 3) m
                  have hm_i : m 0 = C.comp (eqToHom (rfl : tripleObj X' Y' Z' 0 = X').symm) (C.comp f (eqToHom (rfl : tripleObj X Y Z 0 = X))) := rfl
                  rw [hm_i] at hv
                  simp only [← C.comp_assoc] at hv ⊢
                  exact hv.trans (congrArg (C.comp _) (C.comp_assoc _ _ _).symm)
                | ⟨1, _⟩ =>
                  dsimp only [pairTerm, pairHom]
                  simp only [dif_neg (by decide : ¬ (1 : Nat) = 0)]
                  dsimp
                  have hv := A.evalMap_var (1 : Fin 3) m
                  have hm_i : m 1 = C.comp (eqToHom (rfl : tripleObj X' Y' Z' 1 = Y').symm) (C.comp g (eqToHom (rfl : tripleObj X Y Z 1 = Y))) := rfl
                  rw [hm_i] at hv
                  simp only [← C.comp_assoc] at hv ⊢
                  exact hv.trans (congrArg (C.comp _) (C.comp_assoc _ _ _).symm))
            have htot := Eq.trans (C.comp_assoc _ _ _).symm
              (Eq.trans (congrArg (C.comp _) h2) (Eq.trans (C.comp_assoc _ _ _)
                (Eq.trans (congrArg (fun u => C.comp u _) hc2) (C.comp_assoc _ _ _).symm)))
            rw [eqToHom_trans] at htot
            have hfin := congrArg (C.comp (eqToHom (pairObj_zero (A.evalObj (.star (.var 0) (.var 1)) (pairObj X' Y')) Z' hi).symm)) htot
            cases i with
            | mk iv ilt =>
              cases iv with
              | zero =>
                change C.comp (eqToHom _) (A.evalMap (.star (.var 0) (.var 1)) m) =
                  C.comp (C.comp (eqToHom _) (C.comp (A.evalMap (.star (.var 0) (.var 1)) (pairHom f g)) (eqToHom _))) (eqToHom _)
                simp only [C.comp_assoc, eqToHom_trans] at hfin ⊢
                exact hfin.trans (Eq.trans (congrArg (C.comp _) (eqToHom_trans _ _).symm) (C.comp_assoc _ _ _))
              | succ _ => exact False.elim (Nat.succ_ne_zero _ hi)
          · match i with
            | ⟨0, _⟩ => exact False.elim (hi rfl)
            | ⟨1, _⟩ =>
              change C.comp (eqToHom _) (A.evalMap (.var 2) m) =
                C.comp (C.comp (eqToHom _) (C.comp h (eqToHom _))) (eqToHom _)
              have hv := A.evalMap_var (2 : Fin 3) m
              have hm2 : m 2 = C.comp (eqToHom (rfl : tripleObj X' Y' Z' 2 = Z').symm)
                  (C.comp h (eqToHom (rfl : tripleObj X Y Z 2 = Z))) := rfl
              rw [hm2] at hv
              have hfin := congrArg (C.comp (eqToHom (pairObj_one (A.evalObj (.star (.var 0) (.var 1)) (pairObj X' Y')) Z' hi).symm)) hv
              have hfin' := Eq.trans (congrArg (fun u => C.comp u _) (eqToHom_trans _ _).symm)
                (Eq.trans (C.comp_assoc _ _ _).symm (Eq.trans hfin (C.comp_assoc _ _ _)))
              exact hfin'.trans (congrArg (fun u => C.comp u _)
                (Eq.trans (C.comp_assoc _ _ _) (congrArg (fun v => C.comp v _) (eqToHom_trans _ _)))))
      have htot := Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) h1) (Eq.trans (C.comp_assoc _ _ _)
          (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
      simp only [eqToHom_trans] at htot; exact htot
    have hR : C.comp (eqToHom (by
        rw [evalObj_star_eq A (.var 0) (.star (.var 1) (.var 2)) y,
            evalObj_star_eq A (.var 1) (.var 2) y,
            A.evalObj_var 0 y, A.evalObj_var 1 y, A.evalObj_var 2 y]; rfl :
        A.evalObj (.star (.var 0) (.star (.var 1) (.var 2))) y =
        A.evalObj (.star (.var 0) (.var 1))
          (pairObj X' (A.evalObj (.star (.var 0) (.var 1)) (pairObj Y' Z')))))
      (A.evalMap (.star (.var 0) (.star (.var 1) (.var 2))) m) =
      C.comp (A.evalMap (.star (.var 0) (.var 1))
        (pairHom f (A.evalMap (.star (.var 0) (.var 1)) (pairHom g h))))
        (eqToHom (by
        rw [evalObj_star_eq A (.var 0) (.star (.var 1) (.var 2)) x,
            evalObj_star_eq A (.var 1) (.var 2) x,
            A.evalObj_var 0 x, A.evalObj_var 1 x, A.evalObj_var 2 x]; rfl :
        A.evalObj (.star (.var 0) (.star (.var 1) (.var 2))) x =
        A.evalObj (.star (.var 0) (.var 1))
          (pairObj X (A.evalObj (.star (.var 0) (.var 1)) (pairObj Y Z))))) := by
      have h1 := A.evalMap_subst (.star (.var 0) (.var 1)) (pairTerm (.var 0) (.star (.var 1) (.var 2))) m
      have h2 := A.evalMap_subst (.star (.var 0) (.var 1)) (pairTerm (.var 1) (.var 2)) m
      have hc := evalMap_congr_fun A (.star (.var 0) (.var 1))
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · exact A.evalObj_var 0 x
            · rw [evalObj_star_eq A (.var 1) (.var 2) x, A.evalObj_var 1 x, A.evalObj_var 2 x]; rfl)
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · exact A.evalObj_var 0 y
            · rw [evalObj_star_eq A (.var 1) (.var 2) y, A.evalObj_var 1 y, A.evalObj_var 2 y]; rfl)
        (fun i => A.evalMap (pairTerm (.var 0) (.star (.var 1) (.var 2)) i) m)
        (pairHom f (A.evalMap (.star (.var 0) (.var 1)) (pairHom g h)))
        (fun i => by
          by_cases hi : i.val = 0
          · have hi0 : i = ⟨0, by decide⟩ := Fin.ext hi
            clear hi; subst hi0
            dsimp only [pairTerm, pairHom]
            change C.comp (eqToHom _) (A.evalMap (.var 0) m) =
              C.comp (C.comp (eqToHom _) (C.comp f (eqToHom _))) (eqToHom _)
            have hv := A.evalMap_var (0 : Fin 3) m
            have hm0 : m 0 = C.comp (eqToHom (rfl : tripleObj X' Y' Z' 0 = X').symm)
                (C.comp f (eqToHom (rfl : tripleObj X Y Z 0 = X))) := rfl
            rw [hm0] at hv
            have hfin := congrArg (C.comp (eqToHom (rfl : pairObj (y 0) (A.evalObj (.star (.var 1) (.var 2)) y) ⟨0, by decide⟩ = y 0).symm)) hv
            have hfin' := Eq.trans (congrArg (fun u => C.comp u _) (eqToHom_trans _ _).symm)
              (Eq.trans (C.comp_assoc _ _ _).symm (Eq.trans hfin (C.comp_assoc _ _ _)))
            exact hfin'.trans (congrArg (fun u => C.comp u _)
              (Eq.trans (C.comp_assoc _ _ _) (congrArg (fun v => C.comp v _) (eqToHom_trans _ _))))
          · have hi1 : i = ⟨1, by decide⟩ := by cases i with | mk v hv => match v, hv with | 0, _ => exact absurd rfl hi | 1, _ => rfl
            subst hi1
            dsimp only [pairTerm, pairHom]
            simp only [dif_neg hi]
            have hc2 := evalMap_congr_fun A (.star (.var 0) (.var 1))
              (by funext j; dsimp only [pairTerm, pairObj]; split
                  · exact A.evalObj_var 1 x
                  · exact A.evalObj_var 2 x)
              (by funext j; dsimp only [pairTerm, pairObj]; split
                  · exact A.evalObj_var 1 y
                  · exact A.evalObj_var 2 y)
              (fun j => A.evalMap (pairTerm (.var 1) (.var 2) j) m)
              (pairHom g h)
              (fun j => by
                match j with
                | ⟨0, _⟩ =>
                  dsimp only [pairTerm, pairHom]
                  dsimp
                  have hv := A.evalMap_var (1 : Fin 3) m
                  have hm_i : m 1 = C.comp (eqToHom (rfl : tripleObj X' Y' Z' 1 = Y').symm) (C.comp g (eqToHom (rfl : tripleObj X Y Z 1 = Y))) := rfl
                  rw [hm_i] at hv
                  simp only [← C.comp_assoc] at hv ⊢
                  exact hv.trans (congrArg (C.comp _) (C.comp_assoc _ _ _).symm)
                | ⟨1, _⟩ =>
                  dsimp only [pairTerm, pairHom]
                  simp only [dif_neg (by decide : ¬ (1 : Nat) = 0)]
                  dsimp
                  have hv := A.evalMap_var (2 : Fin 3) m
                  have hm_i : m 2 = C.comp (eqToHom (rfl : tripleObj X' Y' Z' 2 = Z').symm) (C.comp h (eqToHom (rfl : tripleObj X Y Z 2 = Z))) := rfl
                  rw [hm_i] at hv
                  simp only [← C.comp_assoc] at hv ⊢
                  exact hv.trans (congrArg (C.comp _) (C.comp_assoc _ _ _).symm))
            have htot := Eq.trans (C.comp_assoc _ _ _).symm
              (Eq.trans (congrArg (C.comp _) h2) (Eq.trans (C.comp_assoc _ _ _)
                (Eq.trans (congrArg (fun u => C.comp u _) hc2) (C.comp_assoc _ _ _).symm)))
            rw [eqToHom_trans] at htot
            have hfin := congrArg (C.comp (eqToHom (pairObj_one (y 0) (A.evalObj (.star (.var 0) (.var 1)) (pairObj Y' Z')) hi).symm)) htot
            rw [C.comp_assoc, eqToHom_trans, C.comp_assoc, C.comp_assoc] at hfin
            simp only [C.comp_assoc]
            exact hfin.trans (comp_eqToHom_right3 _ _ _ _ _ _))
      have htot := Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) h1) (Eq.trans (C.comp_assoc _ _ _)
          (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
      simp only [eqToHom_trans] at htot; exact htot
    apply eqToHom_comp_cancel_right (by
      rw [evalObj_star_eq A (.star (.var 0) (.var 1)) (.var 2) x,
          evalObj_star_eq A (.var 0) (.var 1) x,
          A.evalObj_var 0 x, A.evalObj_var 1 x, A.evalObj_var 2 x]; rfl :
      A.evalObj (.star (.star (.var 0) (.var 1)) (.var 2)) x =
      A.evalObj (.star (.var 0) (.var 1))
        (pairObj (A.evalObj (.star (.var 0) (.var 1)) (pairObj X Y)) Z))
    rw [← C.comp_assoc, ← hL, C.comp_assoc, eqToHom_trans,
        ← C.comp_assoc, eqToHom_trans]
    have hstep := congrArg (C.comp (eqToHom (by
        rw [evalObj_star_eq A (.var 0) (.star (.var 1) (.var 2)) y,
            evalObj_star_eq A (.var 1) (.var 2) y,
            A.evalObj_var 0 y, A.evalObj_var 1 y, A.evalObj_var 2 y]; rfl :
        A.evalObj (.star (.var 0) (.star (.var 1) (.var 2))) y =
        A.evalObj (.star (.var 0) (.var 1))
          (pairObj X' (A.evalObj (.star (.var 0) (.var 1)) (pairObj Y' Z')))))) hnat
    rw [C.comp_assoc, hR, ← C.comp_assoc, eqToHom_trans, C.comp_assoc, eqToHom_trans] at hstep
    exact hstep.symm
  unit_left_map := fun {X X'} f => by
    let x : Fin 1 → C.Obj := fun _ => X
    let y : Fin 1 → C.Obj := fun _ => X'
    let m : ∀ i : Fin 1, C.Hom (x i) (y i) := fun _ => f
    have hnat := A.evalCell_nat (Quot.mk _ (.unitSL (.var 0))) m
    rw [A.strict_unitSL_cell, A.strict_unitSL_cell] at hnat
    have h1 := A.evalMap_subst (.star (.var 0) (.var 1)) (pairTerm .unitS (.var 0)) m
    have hc := evalMap_congr_fun A (.star (.var 0) (.var 1))
      (by funext i; dsimp only [pairTerm, pairObj]; split
          · exact evalObj_unitS_eq A x
          · exact A.evalObj_var 0 x)
      (by funext i; dsimp only [pairTerm, pairObj]; split
          · exact evalObj_unitS_eq A y
          · exact A.evalObj_var 0 y)
      (fun i => A.evalMap (pairTerm .unitS (.var 0) i) m)
      (pairHom (C.id (A.evalObj (.unitS : DuoidTerm 0) Fin.elim0)) f)
      (fun i => by
        match i with
        | ⟨0, _⟩ =>
          dsimp only [pairTerm, pairHom]
          change C.comp (eqToHom _) (A.evalMap ((.unitS : DuoidTerm 0).subst fun j => j.elim0) m) =
            C.comp (C.comp (eqToHom _) (C.comp (C.id _) (eqToHom _))) (eqToHom _)
          have hu := A.evalMap_subst (.unitS : DuoidTerm 0) (fun j => Fin.elim0 j) m
          have heq := evalMap_congr_fun A (.unitS : DuoidTerm 0)
            (funext fun j => Fin.elim0 j) (funext fun j => Fin.elim0 j)
            (fun j => A.evalMap (Fin.elim0 j) m) (fun j => C.id (Fin.elim0 j))
            (fun j => Fin.elim0 j)
          rw [A.evalMap_id, C.id_comp] at heq
          have hu2 := congrArg (C.comp (eqToHom (congrArg (A.evalObj (.unitS : DuoidTerm 0))
            (funext fun j => Fin.elim0 j : (fun k => A.evalObj (Fin.elim0 k) y) = Fin.elim0)))) hu
          rw [C.comp_assoc, C.comp_assoc, heq, eqToHom_trans, eqToHom_trans] at hu2
          rw [C.id_comp, eqToHom_trans]
          exact hu2.trans (eqToHom_trans _ _).symm
        | ⟨1, _⟩ =>
          dsimp only [pairTerm, pairHom]
          change C.comp (eqToHom _) (A.evalMap (.var 0) m) =
            C.comp (C.comp (eqToHom _) (C.comp f (eqToHom _))) (eqToHom _)
          have hv := A.evalMap_var (0 : Fin 1) m
          have hr : C.comp (C.comp (eqToHom (rfl : X' = X')) (C.comp f (eqToHom (rfl : X = X)))) (eqToHom (A.evalObj_var 0 x)) =
              C.comp f (eqToHom (A.evalObj_var 0 x)) := by
            rw [eqToHom_rfl, C.id_comp, eqToHom_rfl, C.comp_id]
          exact hv.trans hr.symm)
    have hL : C.comp (eqToHom (by
        rw [evalObj_star_eq A .unitS (.var 0) y, evalObj_unitS_eq A y, A.evalObj_var 0 y] :
        A.evalObj (.star .unitS (.var 0)) y =
        A.evalObj (.star (.var 0) (.var 1)) (pairObj (A.evalObj (.unitS : DuoidTerm 0) Fin.elim0) X')))
      (A.evalMap (.star .unitS (.var 0)) m) =
      C.comp (A.evalMap (.star (.var 0) (.var 1)) (pairHom (C.id (A.evalObj (.unitS : DuoidTerm 0) Fin.elim0)) f))
        (eqToHom (by
        rw [evalObj_star_eq A .unitS (.var 0) x, evalObj_unitS_eq A x, A.evalObj_var 0 x] :
        A.evalObj (.star .unitS (.var 0)) x =
        A.evalObj (.star (.var 0) (.var 1)) (pairObj (A.evalObj (.unitS : DuoidTerm 0) Fin.elim0) X))) := by
      have htot := Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) h1) (Eq.trans (C.comp_assoc _ _ _)
          (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
      simp only [eqToHom_trans] at htot; exact htot
    apply eqToHom_comp_cancel_right (by
      rw [evalObj_star_eq A .unitS (.var 0) x, evalObj_unitS_eq A x, A.evalObj_var 0 x] :
      A.evalObj (.star .unitS (.var 0)) x =
      A.evalObj (.star (.var 0) (.var 1)) (pairObj (A.evalObj (.unitS : DuoidTerm 0) Fin.elim0) X))
    rw [← C.comp_assoc, ← hL, C.comp_assoc, eqToHom_trans, ← C.comp_assoc, eqToHom_trans]
    have hv := A.evalMap_var (0 : Fin 1) m
    have hstep := congrArg (C.comp (eqToHom (A.evalObj_var 0 y))) hnat
    rw [C.comp_assoc, hv, ← C.comp_assoc, eqToHom_trans, C.comp_assoc, eqToHom_trans] at hstep
    exact hstep.symm
  unit_right_map := fun {X X'} f => by
    let x : Fin 1 → C.Obj := fun _ => X
    let y : Fin 1 → C.Obj := fun _ => X'
    let m : ∀ i : Fin 1, C.Hom (x i) (y i) := fun _ => f
    have hnat := A.evalCell_nat (Quot.mk _ (.unitSR (.var 0))) m
    rw [A.strict_unitSR_cell, A.strict_unitSR_cell] at hnat
    have h1 := A.evalMap_subst (.star (.var 0) (.var 1)) (pairTerm (.var 0) .unitS) m
    have hc := evalMap_congr_fun A (.star (.var 0) (.var 1))
      (by funext i; dsimp only [pairTerm, pairObj]; split
          · exact A.evalObj_var 0 x
          · exact evalObj_unitS_eq A x)
      (by funext i; dsimp only [pairTerm, pairObj]; split
          · exact A.evalObj_var 0 y
          · exact evalObj_unitS_eq A y)
      (fun i => A.evalMap (pairTerm (.var 0) .unitS i) m)
      (pairHom f (C.id (A.evalObj (.unitS : DuoidTerm 0) Fin.elim0)))
      (fun i => by
        match i with
        | ⟨0, _⟩ =>
          dsimp only [pairTerm, pairHom]
          change C.comp (eqToHom _) (A.evalMap (.var 0) m) =
            C.comp (C.comp (eqToHom _) (C.comp f (eqToHom _))) (eqToHom _)
          have hv := A.evalMap_var (0 : Fin 1) m
          have hr : C.comp (C.comp (eqToHom (rfl : X' = X')) (C.comp f (eqToHom (rfl : X = X)))) (eqToHom (A.evalObj_var 0 x)) =
              C.comp f (eqToHom (A.evalObj_var 0 x)) := by
            rw [eqToHom_rfl, C.id_comp, eqToHom_rfl, C.comp_id]
          exact hv.trans hr.symm
        | ⟨1, _⟩ =>
          dsimp only [pairTerm, pairHom]
          change C.comp (eqToHom _) (A.evalMap ((.unitS : DuoidTerm 0).subst fun j => j.elim0) m) =
            C.comp (C.comp (eqToHom _) (C.comp (C.id _) (eqToHom _))) (eqToHom _)
          have hu := A.evalMap_subst (.unitS : DuoidTerm 0) (fun j => Fin.elim0 j) m
          have heq := evalMap_congr_fun A (.unitS : DuoidTerm 0)
            (funext fun j => Fin.elim0 j) (funext fun j => Fin.elim0 j)
            (fun j => A.evalMap (Fin.elim0 j) m) (fun j => C.id (Fin.elim0 j))
            (fun j => Fin.elim0 j)
          rw [A.evalMap_id, C.id_comp] at heq
          have hu2 := congrArg (C.comp (eqToHom (congrArg (A.evalObj (.unitS : DuoidTerm 0))
            (funext fun j => Fin.elim0 j : (fun k => A.evalObj (Fin.elim0 k) y) = Fin.elim0)))) hu
          rw [C.comp_assoc, C.comp_assoc, heq, eqToHom_trans, eqToHom_trans] at hu2
          rw [C.id_comp, eqToHom_trans]
          exact hu2.trans (eqToHom_trans _ _).symm)
    have hL : C.comp (eqToHom (by
        rw [evalObj_star_eq A (.var 0) .unitS y, evalObj_unitS_eq A y, A.evalObj_var 0 y] :
        A.evalObj (.star (.var 0) .unitS) y =
        A.evalObj (.star (.var 0) (.var 1)) (pairObj X' (A.evalObj (.unitS : DuoidTerm 0) Fin.elim0))))
      (A.evalMap (.star (.var 0) .unitS) m) =
      C.comp (A.evalMap (.star (.var 0) (.var 1)) (pairHom f (C.id (A.evalObj (.unitS : DuoidTerm 0) Fin.elim0))))
        (eqToHom (by
        rw [evalObj_star_eq A (.var 0) .unitS x, evalObj_unitS_eq A x, A.evalObj_var 0 x] :
        A.evalObj (.star (.var 0) .unitS) x =
        A.evalObj (.star (.var 0) (.var 1)) (pairObj X (A.evalObj (.unitS : DuoidTerm 0) Fin.elim0)))) := by
      have htot := Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) h1) (Eq.trans (C.comp_assoc _ _ _)
          (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
      simp only [eqToHom_trans] at htot; exact htot
    apply eqToHom_comp_cancel_right (by
      rw [evalObj_star_eq A (.var 0) .unitS x, evalObj_unitS_eq A x, A.evalObj_var 0 x] :
      A.evalObj (.star (.var 0) .unitS) x =
      A.evalObj (.star (.var 0) (.var 1)) (pairObj X (A.evalObj (.unitS : DuoidTerm 0) Fin.elim0)))
    rw [← C.comp_assoc, ← hL, C.comp_assoc, eqToHom_trans, ← C.comp_assoc, eqToHom_trans]
    have hv := A.evalMap_var (0 : Fin 1) m
    have hstep := congrArg (C.comp (eqToHom (A.evalObj_var 0 y))) hnat
    rw [C.comp_assoc, hv, ← C.comp_assoc, eqToHom_trans, C.comp_assoc, eqToHom_trans] at hstep
    exact hstep.symm

private def algZeta {C : SmallCat} (A : StrictDuoidAlg C) (X Y Z W : C.Obj) :
    C.Hom ((algDiam A).tenObj ((algStar A).tenObj X Y) ((algStar A).tenObj Z W))
          ((algStar A).tenObj ((algDiam A).tenObj X Z) ((algDiam A).tenObj Y W)) :=
  let x := quadObj X Y Z W
  let hL : A.evalObj (.diam (.star (.var 0) (.var 1)) (.star (.var 2) (.var 3))) x =
      (algDiam A).tenObj ((algStar A).tenObj X Y) ((algStar A).tenObj Z W) := by
    dsimp only [algDiam, algStar]
    rw [evalObj_diam_eq A _ _ x, evalObj_star_eq A _ _ x, evalObj_star_eq A _ _ x,
        A.evalObj_var 0 x, A.evalObj_var 1 x, A.evalObj_var 2 x, A.evalObj_var 3 x]
    rfl
  let hR : A.evalObj (.star (.diam (.var 0) (.var 2)) (.diam (.var 1) (.var 3))) x =
      (algStar A).tenObj ((algDiam A).tenObj X Z) ((algDiam A).tenObj Y W) := by
    dsimp only [algDiam, algStar]
    rw [evalObj_star_eq A _ _ x, evalObj_diam_eq A _ _ x, evalObj_diam_eq A _ _ x,
        A.evalObj_var 0 x, A.evalObj_var 1 x, A.evalObj_var 2 x, A.evalObj_var 3 x]
    rfl
  C.comp (eqToHom hR)
    (C.comp (A.evalCell (Quot.mk _ (.interchange (.var 0) (.var 1) (.var 2) (.var 3))) x)
      (eqToHom hL.symm))

private theorem algZeta_congr {C : SmallCat} (A : StrictDuoidAlg C)
    {X X' Y Y' Z Z' W W' : C.Obj}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hW : W = W')
    (hL : (algDiam A).tenObj ((algStar A).tenObj X Y) ((algStar A).tenObj Z W) =
          (algDiam A).tenObj ((algStar A).tenObj X' Y') ((algStar A).tenObj Z' W'))
    (hR : (algStar A).tenObj ((algDiam A).tenObj X Z) ((algDiam A).tenObj Y W) =
          (algStar A).tenObj ((algDiam A).tenObj X' Z') ((algDiam A).tenObj Y' W')) :
    C.comp (eqToHom hR) (algZeta A X Y Z W) = C.comp (algZeta A X' Y' Z' W') (eqToHom hL) := by
  cases hX; cases hY; cases hZ; cases hW
  simp only [eqToHom_self, C.id_comp, C.comp_id]

private def algDeltaI {C : SmallCat} (A : StrictDuoidAlg C) :
    C.Hom (algDiam A).unit ((algStar A).tenObj (algDiam A).unit (algDiam A).unit) :=
  let hR : A.evalObj (.star .unitD .unitD : DuoidTerm 0) Fin.elim0 =
      (algStar A).tenObj (algDiam A).unit (algDiam A).unit := by
    dsimp only [algDiam, algStar]
    rw [evalObj_star_eq A .unitD .unitD Fin.elim0]
  C.comp (eqToHom hR) (A.evalCell (Quot.mk _ (.deltaI : DuoidCell (.unitD : DuoidTerm 0) _)) Fin.elim0)

private def algMuJ {C : SmallCat} (A : StrictDuoidAlg C) :
    C.Hom ((algDiam A).tenObj (algStar A).unit (algStar A).unit) (algStar A).unit :=
  let hL : A.evalObj (.diam .unitS .unitS : DuoidTerm 0) Fin.elim0 =
      (algDiam A).tenObj (algStar A).unit (algStar A).unit := by
    dsimp only [algDiam, algStar]
    rw [evalObj_diam_eq A .unitS .unitS Fin.elim0]
  C.comp (A.evalCell (Quot.mk _ (.muJ : DuoidCell (.diam .unitS .unitS : DuoidTerm 0) _)) Fin.elim0)
    (eqToHom hL.symm)

private def algIota {C : SmallCat} (A : StrictDuoidAlg C) :
    C.Hom (algDiam A).unit (algStar A).unit :=
  A.evalCell (Quot.mk _ (.iota : DuoidCell (.unitD : DuoidTerm 0) .unitS)) Fin.elim0

private theorem alg_evalCell_diam_eq {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} {a1 a2 b1 b2 : DuoidTerm n}
    (α : DuoidCell a1 a2) (β : DuoidCell b1 b2) (x : Fin n → C.Obj) :
    C.comp (eqToHom (evalObj_diam_eq A a2 b2 x)) (A.evalCell (Quot.mk _ (.diamMap α β)) x) =
    C.comp ((algDiam A).tenMap (A.evalCell (Quot.mk _ α) x) (A.evalCell (Quot.mk _ β) x))
      (eqToHom (evalObj_diam_eq A a1 b1 x)) := by
  have hd := A.evalCell_diam α β x
  have hx : (fun i : Fin 2 => A.evalObj (pairTerm a1 b1 i) x) = pairObj (A.evalObj a1 x) (A.evalObj b1 x) := by
    funext i; dsimp only [pairTerm, pairObj]; split <;> rfl
  have hy : (fun i : Fin 2 => A.evalObj (pairTerm a2 b2 i) x) = pairObj (A.evalObj a2 x) (A.evalObj b2 x) := by
    funext i; dsimp only [pairTerm, pairObj]; split <;> rfl
  have hc := evalMap_congr_fun A (.diam (.var 0) (.var 1)) hx hy
    (fun i =>
      if h : i.val = 0 then
        C.comp (eqToHom (congrArg (fun t => A.evalObj t x) (if_pos h).symm))
          (C.comp (A.evalCell (Quot.mk _ α) x)
            (eqToHom (congrArg (fun t => A.evalObj t x) (if_pos h))))
      else
        C.comp (eqToHom (congrArg (fun t => A.evalObj t x) (if_neg h).symm))
          (C.comp (A.evalCell (Quot.mk _ β) x)
            (eqToHom (congrArg (fun t => A.evalObj t x) (if_neg h)))))
    (pairHom (A.evalCell (Quot.mk _ α) x) (A.evalCell (Quot.mk _ β) x))
    (fun i => by
      by_cases hi : i.val = 0
      · dsimp only [pairHom]; simp only [dif_pos hi]; apply comp_eqToHom_sandwich
      · dsimp only [pairHom]; simp only [dif_neg hi]; apply comp_eqToHom_sandwich)
  have htot := Eq.trans (C.comp_assoc _ _ _).symm
    (Eq.trans (congrArg (C.comp _) hd) (Eq.trans (C.comp_assoc _ _ _)
      (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
  rw [eqToHom_trans] at htot
  exact Eq.trans htot (congrArg (C.comp _) (eqToHom_trans _ _))

private theorem alg_evalCell_star_eq {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} {a1 a2 b1 b2 : DuoidTerm n}
    (α : DuoidCell a1 a2) (β : DuoidCell b1 b2) (x : Fin n → C.Obj) :
    C.comp (eqToHom (evalObj_star_eq A a2 b2 x)) (A.evalCell (Quot.mk _ (.starMap α β)) x) =
    C.comp ((algStar A).tenMap (A.evalCell (Quot.mk _ α) x) (A.evalCell (Quot.mk _ β) x))
      (eqToHom (evalObj_star_eq A a1 b1 x)) := by
  have hd := A.evalCell_star α β x
  have hx : (fun i : Fin 2 => A.evalObj (pairTerm a1 b1 i) x) = pairObj (A.evalObj a1 x) (A.evalObj b1 x) := by
    funext i; dsimp only [pairTerm, pairObj]; split <;> rfl
  have hy : (fun i : Fin 2 => A.evalObj (pairTerm a2 b2 i) x) = pairObj (A.evalObj a2 x) (A.evalObj b2 x) := by
    funext i; dsimp only [pairTerm, pairObj]; split <;> rfl
  have hc := evalMap_congr_fun A (.star (.var 0) (.var 1)) hx hy
    (fun i =>
      if h : i.val = 0 then
        C.comp (eqToHom (congrArg (fun t => A.evalObj t x) (if_pos h).symm))
          (C.comp (A.evalCell (Quot.mk _ α) x)
            (eqToHom (congrArg (fun t => A.evalObj t x) (if_pos h))))
      else
        C.comp (eqToHom (congrArg (fun t => A.evalObj t x) (if_neg h).symm))
          (C.comp (A.evalCell (Quot.mk _ β) x)
            (eqToHom (congrArg (fun t => A.evalObj t x) (if_neg h)))))
    (pairHom (A.evalCell (Quot.mk _ α) x) (A.evalCell (Quot.mk _ β) x))
    (fun i => by
      by_cases hi : i.val = 0
      · dsimp only [pairHom]; simp only [dif_pos hi]; apply comp_eqToHom_sandwich
      · dsimp only [pairHom]; simp only [dif_neg hi]; apply comp_eqToHom_sandwich)
  have htot := Eq.trans (C.comp_assoc _ _ _).symm
    (Eq.trans (congrArg (C.comp _) hd) (Eq.trans (C.comp_assoc _ _ _)
      (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
  rw [eqToHom_trans] at htot
  exact Eq.trans htot (congrArg (C.comp _) (eqToHom_trans _ _))

private theorem alg_evalCell_interchange {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} (a b c d : DuoidTerm n) (x : Fin n → C.Obj) :
    let hL : A.evalObj (.diam (.star a b) (.star c d)) x =
      (algDiam A).tenObj ((algStar A).tenObj (A.evalObj a x) (A.evalObj b x))
        ((algStar A).tenObj (A.evalObj c x) (A.evalObj d x)) := by
      rw [evalObj_diam_eq A _ _ x, evalObj_star_eq A _ _ x, evalObj_star_eq A _ _ x]; rfl
    let hR : A.evalObj (.star (.diam a c) (.diam b d)) x =
      (algStar A).tenObj ((algDiam A).tenObj (A.evalObj a x) (A.evalObj c x))
        ((algDiam A).tenObj (A.evalObj b x) (A.evalObj d x)) := by
      rw [evalObj_star_eq A _ _ x, evalObj_diam_eq A _ _ x, evalObj_diam_eq A _ _ x]; rfl
    C.comp (eqToHom hR) (A.evalCell (Quot.mk _ (.interchange a b c d)) x) =
    C.comp (algZeta A (A.evalObj a x) (A.evalObj b x) (A.evalObj c x) (A.evalObj d x))
      (eqToHom hL) := by
  intro hL hR
  let σ : Fin 4 → DuoidTerm n := quadObj a b c d
  have hsub := A.evalCell_subst (.interchange (.var 0) (.var 1) (.var 2) (.var 3)) σ x
  have hfun : (fun i : Fin 4 => A.evalObj (σ i) x) =
      quadObj (A.evalObj a x) (A.evalObj b x) (A.evalObj c x) (A.evalObj d x) := by
    funext i; dsimp only [σ, quadObj]; split <;> try rfl
    split <;> try rfl
    split <;> rfl
  have hc := evalCell_congr_fun A
    (Quot.mk _ (.interchange (.var 0) (.var 1) (.var 2) (.var 3))) hfun
  have htot := Eq.trans (C.comp_assoc _ _ _).symm
    (Eq.trans (congrArg (C.comp _) hsub) (Eq.trans (C.comp_assoc _ _ _)
      (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
  dsimp only [algZeta]
  have hR0 : A.evalObj (.star (.diam (.var 0) (.var 2)) (.diam (.var 1) (.var 3)))
      (quadObj (A.evalObj a x) (A.evalObj b x) (A.evalObj c x) (A.evalObj d x)) =
      (algStar A).tenObj ((algDiam A).tenObj (A.evalObj a x) (A.evalObj c x))
        ((algDiam A).tenObj (A.evalObj b x) (A.evalObj d x)) := by
    rw [evalObj_star_eq A _ _ (quadObj (A.evalObj a x) (A.evalObj b x) (A.evalObj c x) (A.evalObj d x)),
        evalObj_diam_eq A _ _ (quadObj (A.evalObj a x) (A.evalObj b x) (A.evalObj c x) (A.evalObj d x)),
        evalObj_diam_eq A _ _ (quadObj (A.evalObj a x) (A.evalObj b x) (A.evalObj c x) (A.evalObj d x)),
        A.evalObj_var 0, A.evalObj_var 1, A.evalObj_var 2, A.evalObj_var 3]; rfl
  have hfin := congrArg (C.comp (eqToHom hR0)) htot
  simp only [C.comp_assoc, eqToHom_trans] at hfin ⊢
  simp only [← C.comp_assoc, eqToHom_trans] at hfin ⊢
  exact hfin

private theorem alg_evalCell_deltaI {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} (x : Fin n → C.Obj) :
    let hR : A.evalObj (.star .unitD .unitD : DuoidTerm n) x =
      (algStar A).tenObj (algDiam A).unit (algDiam A).unit := by
      rw [evalObj_star_eq A .unitD .unitD x, evalObj_unitD_eq A x]; rfl
    C.comp (eqToHom hR) (A.evalCell (Quot.mk _ (.deltaI : DuoidCell (.unitD : DuoidTerm n) _)) x) =
    C.comp (algDeltaI A) (eqToHom (evalObj_unitD_eq A x)) := by
  intro hR
  have hsub := A.evalCell_subst (.deltaI : DuoidCell (.unitD : DuoidTerm 0) _) (fun i => Fin.elim0 i) x
  have hfun : (fun i : Fin 0 => A.evalObj (Fin.elim0 i) x) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  have hc := evalCell_congr_fun A (Quot.mk _ (.deltaI : DuoidCell (.unitD : DuoidTerm 0) _)) hfun
  have htot := Eq.trans (C.comp_assoc _ _ _).symm
    (Eq.trans (congrArg (C.comp _) hsub) (Eq.trans (C.comp_assoc _ _ _)
      (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
  dsimp only [algDeltaI]
  have hR0 : A.evalObj (.star .unitD .unitD : DuoidTerm 0) Fin.elim0 =
      (algStar A).tenObj (algDiam A).unit (algDiam A).unit := by
    rw [evalObj_star_eq A .unitD .unitD Fin.elim0]; rfl
  have hfin := congrArg (C.comp (eqToHom hR0)) htot
  simp only [C.comp_assoc, eqToHom_trans] at hfin ⊢
  exact hfin

private theorem alg_evalCell_muJ {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} (x : Fin n → C.Obj) :
    let hL : A.evalObj (.diam .unitS .unitS : DuoidTerm n) x =
      (algDiam A).tenObj (algStar A).unit (algStar A).unit := by
      rw [evalObj_diam_eq A .unitS .unitS x, evalObj_unitS_eq A x]; rfl
    C.comp (eqToHom (evalObj_unitS_eq A x))
      (A.evalCell (Quot.mk _ (.muJ : DuoidCell (.diam .unitS .unitS : DuoidTerm n) _)) x) =
    C.comp (algMuJ A) (eqToHom hL) := by
  intro hL
  have hsub := A.evalCell_subst (.muJ : DuoidCell (.diam .unitS .unitS : DuoidTerm 0) _) (fun i => Fin.elim0 i) x
  have hfun : (fun i : Fin 0 => A.evalObj (Fin.elim0 i) x) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  have hc := evalCell_congr_fun A (Quot.mk _ (.muJ : DuoidCell (.diam .unitS .unitS : DuoidTerm 0) _)) hfun
  have htot := Eq.trans (C.comp_assoc _ _ _).symm
    (Eq.trans (congrArg (C.comp _) hsub) (Eq.trans (C.comp_assoc _ _ _)
      (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
  dsimp only [algMuJ]
  refine Eq.trans ?_ (C.comp_assoc _ _ _)
  rw [eqToHom_trans]
  exact Eq.trans (by rw [eqToHom_trans] at htot; exact htot) (congrArg (C.comp _) (eqToHom_trans _ _))

private theorem alg_evalCell_iota {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} (x : Fin n → C.Obj) :
    C.comp (eqToHom (evalObj_unitS_eq A x))
      (A.evalCell (Quot.mk _ (.iota : DuoidCell (.unitD : DuoidTerm n) _)) x) =
    C.comp (algIota A) (eqToHom (evalObj_unitD_eq A x)) := by
  have hsub := A.evalCell_subst (.iota : DuoidCell (.unitD : DuoidTerm 0) _) (fun i => Fin.elim0 i) x
  have hfun : (fun i : Fin 0 => A.evalObj (Fin.elim0 i) x) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  have hc := evalCell_congr_fun A (Quot.mk _ (.iota : DuoidCell (.unitD : DuoidTerm 0) _)) hfun
  have htot := Eq.trans (C.comp_assoc _ _ _).symm
    (Eq.trans (congrArg (C.comp _) hsub) (Eq.trans (C.comp_assoc _ _ _)
      (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
  dsimp only [algIota]
  simp only [eqToHom_trans] at htot ⊢
  exact htot

private def evalObjA {C : SmallCat} (A : StrictDuoidAlg C) {n : Nat} :
    DuoidTerm n → (Fin n → C.Obj) → C.Obj
  | .var i, x => x i
  | .unitD, _ => (algDiam A).unit
  | .unitS, _ => (algStar A).unit
  | .diam a b, x => (algDiam A).tenObj (evalObjA A a x) (evalObjA A b x)
  | .star a b, x => (algStar A).tenObj (evalObjA A a x) (evalObjA A b x)

private theorem evalObjA_eq {C : SmallCat} (A : StrictDuoidAlg C) {n : Nat} :
    (t : DuoidTerm n) → (x : Fin n → C.Obj) → A.evalObj t x = evalObjA A t x
  | .var i, x => A.evalObj_var i x
  | .unitD, x => evalObj_unitD_eq A x
  | .unitS, x => evalObj_unitS_eq A x
  | .diam a b, x =>
      (evalObj_diam_eq A a b x).trans (congrArg2 (algDiam A).tenObj (evalObjA_eq A a x) (evalObjA_eq A b x))
  | .star a b, x =>
      (evalObj_star_eq A a b x).trans (congrArg2 (algStar A).tenObj (evalObjA_eq A a x) (evalObjA_eq A b x))

private def evalCellRawA {C : SmallCat} (A : StrictDuoidAlg C) {n : Nat} :
    {t1 t2 : DuoidTerm n} → DuoidCell t1 t2 → (x : Fin n → C.Obj) →
    C.Hom (evalObjA A t1 x) (evalObjA A t2 x)
  | _, _, .id t, x => C.id (evalObjA A t x)
  | _, _, .comp β α, x => C.comp (evalCellRawA A β x) (evalCellRawA A α x)
  | _, _, .diamMap α β, x => (algDiam A).tenMap (evalCellRawA A α x) (evalCellRawA A β x)
  | _, _, .starMap α β, x => (algStar A).tenMap (evalCellRawA A α x) (evalCellRawA A β x)
  | _, _, .assocD a b c, x => eqToHom ((algDiam A).assoc_obj (evalObjA A a x) (evalObjA A b x) (evalObjA A c x))
  | _, _, .assocD_inv a b c, x => eqToHom ((algDiam A).assoc_obj (evalObjA A a x) (evalObjA A b x) (evalObjA A c x)).symm
  | _, _, .unitDL a, x => eqToHom ((algDiam A).unit_left_obj (evalObjA A a x))
  | _, _, .unitDL_inv a, x => eqToHom ((algDiam A).unit_left_obj (evalObjA A a x)).symm
  | _, _, .unitDR a, x => eqToHom ((algDiam A).unit_right_obj (evalObjA A a x))
  | _, _, .unitDR_inv a, x => eqToHom ((algDiam A).unit_right_obj (evalObjA A a x)).symm
  | _, _, .assocS a b c, x => eqToHom ((algStar A).assoc_obj (evalObjA A a x) (evalObjA A b x) (evalObjA A c x))
  | _, _, .assocS_inv a b c, x => eqToHom ((algStar A).assoc_obj (evalObjA A a x) (evalObjA A b x) (evalObjA A c x)).symm
  | _, _, .unitSL a, x => eqToHom ((algStar A).unit_left_obj (evalObjA A a x))
  | _, _, .unitSL_inv a, x => eqToHom ((algStar A).unit_left_obj (evalObjA A a x)).symm
  | _, _, .unitSR a, x => eqToHom ((algStar A).unit_right_obj (evalObjA A a x))
  | _, _, .unitSR_inv a, x => eqToHom ((algStar A).unit_right_obj (evalObjA A a x)).symm
  | _, _, .interchange a b c d, x =>
      algZeta A (evalObjA A a x) (evalObjA A b x) (evalObjA A c x) (evalObjA A d x)
  | _, _, .deltaI, _ => algDeltaI A
  | _, _, .muJ, _ => algMuJ A
  | _, _, .iota, _ => algIota A

private theorem evalCell_eq_evalCellRawA {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} {t1 t2 : DuoidTerm n} (α : DuoidCell t1 t2) (x : Fin n → C.Obj) :
    C.comp (eqToHom (evalObjA_eq A t2 x)) (A.evalCell (Quot.mk _ α) x) =
    C.comp (evalCellRawA A α x) (eqToHom (evalObjA_eq A t1 x)) := by
  induction α with
  | id t =>
      rw [A.evalCell_id]; dsimp only [evalCellRawA]; rw [C.comp_id, C.id_comp]
  | comp β γ ihβ ihγ =>
      rw [A.evalCell_comp]; dsimp only [evalCellRawA]
      rw [C.comp_assoc, ihβ, ← C.comp_assoc, ihγ, C.comp_assoc]
  | @diamMap a1 a2 b1 b2 γ δ ihγ ihδ =>
      dsimp only [evalCellRawA]
      have hd := alg_evalCell_diam_eq A γ δ x
      have h2 : eqToHom (evalObjA_eq A (.diam a2 b2) x) =
          C.comp ((algDiam A).tenMap (eqToHom (evalObjA_eq A a2 x)) (eqToHom (evalObjA_eq A b2 x)))
            (eqToHom (evalObj_diam_eq A a2 b2 x)) := by
        rw [eqToHom_tenMap]; exact (eqToHom_trans _ _).symm
      have h1 : eqToHom (evalObjA_eq A (.diam a1 b1) x) =
          C.comp ((algDiam A).tenMap (eqToHom (evalObjA_eq A a1 x)) (eqToHom (evalObjA_eq A b1 x)))
            (eqToHom (evalObj_diam_eq A a1 b1 x)) := by
        rw [eqToHom_tenMap]; exact (eqToHom_trans _ _).symm
      rw [h2, h1]
      dsimp only [evalObjA]
      calc C.comp (C.comp ((algDiam A).tenMap (eqToHom (evalObjA_eq A a2 x)) (eqToHom (evalObjA_eq A b2 x)))
              (eqToHom (evalObj_diam_eq A a2 b2 x)))
              (A.evalCell (Quot.mk _ (.diamMap γ δ)) x)
          = C.comp ((algDiam A).tenMap (eqToHom (evalObjA_eq A a2 x)) (eqToHom (evalObjA_eq A b2 x)))
              (C.comp (eqToHom (evalObj_diam_eq A a2 b2 x)) (A.evalCell (Quot.mk _ (.diamMap γ δ)) x)) :=
            (C.comp_assoc _ _ _).symm
        _ = C.comp ((algDiam A).tenMap (eqToHom (evalObjA_eq A a2 x)) (eqToHom (evalObjA_eq A b2 x)))
              (C.comp ((algDiam A).tenMap (A.evalCell (Quot.mk _ γ) x) (A.evalCell (Quot.mk _ δ) x))
                (eqToHom (evalObj_diam_eq A a1 b1 x))) :=
            congrArg (C.comp _) hd
        _ = C.comp (C.comp ((algDiam A).tenMap (eqToHom (evalObjA_eq A a2 x)) (eqToHom (evalObjA_eq A b2 x)))
              ((algDiam A).tenMap (A.evalCell (Quot.mk _ γ) x) (A.evalCell (Quot.mk _ δ) x)))
              (eqToHom (evalObj_diam_eq A a1 b1 x)) :=
            C.comp_assoc _ _ _
        _ = C.comp ((algDiam A).tenMap
              (C.comp (eqToHom (evalObjA_eq A a2 x)) (A.evalCell (Quot.mk _ γ) x))
              (C.comp (eqToHom (evalObjA_eq A b2 x)) (A.evalCell (Quot.mk _ δ) x)))
              (eqToHom (evalObj_diam_eq A a1 b1 x)) :=
            congrArg (fun u => C.comp u _) ((algDiam A).ten_comp _ _ _ _).symm
        _ = C.comp ((algDiam A).tenMap
              (C.comp (evalCellRawA A γ x) (eqToHom (evalObjA_eq A a1 x)))
              (C.comp (evalCellRawA A δ x) (eqToHom (evalObjA_eq A b1 x))))
              (eqToHom (evalObj_diam_eq A a1 b1 x)) := by
            rw [ihγ, ihδ]
        _ = C.comp (C.comp ((algDiam A).tenMap (evalCellRawA A γ x) (evalCellRawA A δ x))
              ((algDiam A).tenMap (eqToHom (evalObjA_eq A a1 x)) (eqToHom (evalObjA_eq A b1 x))))
              (eqToHom (evalObj_diam_eq A a1 b1 x)) :=
            congrArg (fun u => C.comp u _) ((algDiam A).ten_comp _ _ _ _)
        _ = C.comp ((algDiam A).tenMap (evalCellRawA A γ x) (evalCellRawA A δ x))
              (C.comp ((algDiam A).tenMap (eqToHom (evalObjA_eq A a1 x)) (eqToHom (evalObjA_eq A b1 x)))
                (eqToHom (evalObj_diam_eq A a1 b1 x))) :=
            (C.comp_assoc _ _ _).symm
  | @starMap a1 a2 b1 b2 γ δ ihγ ihδ =>
      dsimp only [evalCellRawA]
      have hd := alg_evalCell_star_eq A γ δ x
      have h2 : eqToHom (evalObjA_eq A (.star a2 b2) x) =
          C.comp ((algStar A).tenMap (eqToHom (evalObjA_eq A a2 x)) (eqToHom (evalObjA_eq A b2 x)))
            (eqToHom (evalObj_star_eq A a2 b2 x)) := by
        rw [eqToHom_tenMap]; exact (eqToHom_trans _ _).symm
      have h1 : eqToHom (evalObjA_eq A (.star a1 b1) x) =
          C.comp ((algStar A).tenMap (eqToHom (evalObjA_eq A a1 x)) (eqToHom (evalObjA_eq A b1 x)))
            (eqToHom (evalObj_star_eq A a1 b1 x)) := by
        rw [eqToHom_tenMap]; exact (eqToHom_trans _ _).symm
      rw [h2, h1]
      dsimp only [evalObjA]
      calc C.comp (C.comp ((algStar A).tenMap (eqToHom (evalObjA_eq A a2 x)) (eqToHom (evalObjA_eq A b2 x)))
              (eqToHom (evalObj_star_eq A a2 b2 x)))
              (A.evalCell (Quot.mk _ (.starMap γ δ)) x)
          = C.comp ((algStar A).tenMap (eqToHom (evalObjA_eq A a2 x)) (eqToHom (evalObjA_eq A b2 x)))
              (C.comp (eqToHom (evalObj_star_eq A a2 b2 x)) (A.evalCell (Quot.mk _ (.starMap γ δ)) x)) :=
            (C.comp_assoc _ _ _).symm
        _ = C.comp ((algStar A).tenMap (eqToHom (evalObjA_eq A a2 x)) (eqToHom (evalObjA_eq A b2 x)))
              (C.comp ((algStar A).tenMap (A.evalCell (Quot.mk _ γ) x) (A.evalCell (Quot.mk _ δ) x))
                (eqToHom (evalObj_star_eq A a1 b1 x))) :=
            congrArg (C.comp _) hd
        _ = C.comp (C.comp ((algStar A).tenMap (eqToHom (evalObjA_eq A a2 x)) (eqToHom (evalObjA_eq A b2 x)))
              ((algStar A).tenMap (A.evalCell (Quot.mk _ γ) x) (A.evalCell (Quot.mk _ δ) x)))
              (eqToHom (evalObj_star_eq A a1 b1 x)) :=
            C.comp_assoc _ _ _
        _ = C.comp ((algStar A).tenMap
              (C.comp (eqToHom (evalObjA_eq A a2 x)) (A.evalCell (Quot.mk _ γ) x))
              (C.comp (eqToHom (evalObjA_eq A b2 x)) (A.evalCell (Quot.mk _ δ) x)))
              (eqToHom (evalObj_star_eq A a1 b1 x)) :=
            congrArg (fun u => C.comp u _) ((algStar A).ten_comp _ _ _ _).symm
        _ = C.comp ((algStar A).tenMap
              (C.comp (evalCellRawA A γ x) (eqToHom (evalObjA_eq A a1 x)))
              (C.comp (evalCellRawA A δ x) (eqToHom (evalObjA_eq A b1 x))))
              (eqToHom (evalObj_star_eq A a1 b1 x)) := by
            rw [ihγ, ihδ]
        _ = C.comp (C.comp ((algStar A).tenMap (evalCellRawA A γ x) (evalCellRawA A δ x))
              ((algStar A).tenMap (eqToHom (evalObjA_eq A a1 x)) (eqToHom (evalObjA_eq A b1 x))))
              (eqToHom (evalObj_star_eq A a1 b1 x)) :=
            congrArg (fun u => C.comp u _) ((algStar A).ten_comp _ _ _ _)
        _ = C.comp ((algStar A).tenMap (evalCellRawA A γ x) (evalCellRawA A δ x))
              (C.comp ((algStar A).tenMap (eqToHom (evalObjA_eq A a1 x)) (eqToHom (evalObjA_eq A b1 x)))
                (eqToHom (evalObj_star_eq A a1 b1 x))) :=
            (C.comp_assoc _ _ _).symm
  | assocD a b c =>
      rw [A.strict_assocD_cell]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | assocD_inv a b c =>
      rw [A.strict_assocD_inv_cell]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitDL a =>
      rw [A.strict_unitDL_cell]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitDL_inv a =>
      rw [A.strict_unitDL_inv_cell]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitDR a =>
      rw [A.strict_unitDR_cell]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitDR_inv a =>
      rw [A.strict_unitDR_inv_cell]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | assocS a b c =>
      rw [A.strict_assocS_cell]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | assocS_inv a b c =>
      rw [A.strict_assocS_inv_cell]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitSL a =>
      rw [A.strict_unitSL_cell]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitSL_inv a =>
      rw [A.strict_unitSL_inv_cell]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitSR a =>
      rw [A.strict_unitSR_cell]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitSR_inv a =>
      rw [A.strict_unitSR_inv_cell]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | interchange a b c d =>
      dsimp only [evalCellRawA]
      have hic := alg_evalCell_interchange A a b c d x
      have ha := evalObjA_eq A a x
      have hb := evalObjA_eq A b x
      have hc := evalObjA_eq A c x
      have hd := evalObjA_eq A d x
      have hcon := algZeta_congr A ha hb hc hd
        (congrArg2 (algDiam A).tenObj (congrArg2 (algStar A).tenObj ha hb) (congrArg2 (algStar A).tenObj hc hd))
        (congrArg2 (algStar A).tenObj (congrArg2 (algDiam A).tenObj ha hc) (congrArg2 (algDiam A).tenObj hb hd))
      have hstep := congrArg (C.comp (eqToHom (congrArg2 (algStar A).tenObj
        (congrArg2 (algDiam A).tenObj ha hc) (congrArg2 (algDiam A).tenObj hb hd)))) hic
      rw [C.comp_assoc, eqToHom_trans, C.comp_assoc, hcon, ← C.comp_assoc, eqToHom_trans] at hstep
      exact hstep
  | deltaI =>
      dsimp only [evalCellRawA]
      have hd := alg_evalCell_deltaI A x
      exact hd
  | muJ =>
      dsimp only [evalCellRawA]
      have hm := alg_evalCell_muJ A x
      exact hm
  | iota =>
      dsimp only [evalCellRawA]
      exact alg_evalCell_iota A x

private theorem evalCellRawA_resp_eq {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} {t1 t2 : DuoidTerm n} {α β : DuoidCell t1 t2}
    (h : DuoidCellEq α β) (x : Fin n → C.Obj) :
    evalCellRawA A α x = evalCellRawA A β x := by
  have hq : A.evalCell (Quot.mk _ α) x = A.evalCell (Quot.mk _ β) x :=
    congrArg (fun c => A.evalCell c x) (Quot.sound h)
  have h1 := evalCell_eq_evalCellRawA A α x
  have h2 := evalCell_eq_evalCellRawA A β x
  exact eqToHom_comp_cancel_right (evalObjA_eq A t1 x)
    (h1.symm.trans ((congrArg (C.comp (eqToHom (evalObjA_eq A t2 x))) hq).trans h2))

private def algToDuoidal {C : SmallCat} (A : StrictDuoidAlg C) : DuoidalStr C where
  diam := algDiam A
  star := algStar A
  zeta := algZeta A
  deltaI := algDeltaI A
  muJ := algMuJ A
  iota := algIota A
  zeta_nat := fun {X Y Z W X' Y' Z' W'} f g h k => by
    let x := quadObj X Y Z W
    let y := quadObj X' Y' Z' W'
    let m : ∀ i : Fin 4, C.Hom (x i) (y i) := fun i =>
      if h0 : i.val = 0 then
        C.comp (eqToHom (by simp only [y, quadObj, if_pos h0]))
          (C.comp f (eqToHom (by simp only [x, quadObj, if_pos h0])))
      else if h1 : i.val = 1 then
        C.comp (eqToHom (by simp only [y, quadObj, if_neg h0, if_pos h1]))
          (C.comp g (eqToHom (by simp only [x, quadObj, if_neg h0, if_pos h1])))
      else if h2 : i.val = 2 then
        C.comp (eqToHom (by simp only [y, quadObj, if_neg h0, if_neg h1, if_pos h2]))
          (C.comp h (eqToHom (by simp only [x, quadObj, if_neg h0, if_neg h1, if_pos h2])))
      else
        C.comp (eqToHom (by simp only [y, quadObj, if_neg h0, if_neg h1, if_neg h2]))
          (C.comp k (eqToHom (by simp only [x, quadObj, if_neg h0, if_neg h1, if_neg h2])))
    have hnat := A.evalCell_nat (Quot.mk _ (.interchange (.var 0) (.var 1) (.var 2) (.var 3))) m
    have hvar : ∀ (i : Fin 4) (u : C.Hom (x i) (y i)),
        m i = u →
        C.comp (eqToHom (A.evalObj_var i y)) (A.evalMap (.var i) m) =
        C.comp u (eqToHom (A.evalObj_var i x)) := by
      intro i u hu; rw [← hu]; exact A.evalMap_var i m
    have hD2 : ∀ (p q : Fin 4) {U V U' V' : C.Obj} (hp : x p = U) (hq : x q = V)
        (hp' : y p = U') (hq' : y q = V') (fu : C.Hom U U') (fv : C.Hom V V'),
        (C.comp (eqToHom hp') (C.comp (m p) (eqToHom hp.symm)) = fu) →
        (C.comp (eqToHom hq') (C.comp (m q) (eqToHom hq.symm)) = fv) →
        C.comp (eqToHom (by rw [evalObj_diam_eq A (.var p) (.var q) y, A.evalObj_var p y, A.evalObj_var q y, hp', hq']; rfl :
          A.evalObj (.diam (.var p) (.var q)) y = (algDiam A).tenObj U' V'))
          (A.evalMap (.diam (.var p) (.var q)) m) =
        C.comp ((algDiam A).tenMap fu fv)
          (eqToHom (by rw [evalObj_diam_eq A (.var p) (.var q) x, A.evalObj_var p x, A.evalObj_var q x, hp, hq]; rfl :
            A.evalObj (.diam (.var p) (.var q)) x = (algDiam A).tenObj U V)) := by
      intro p q U V U' V' hp hq hp' hq' fu fv hmp hmq
      have h1 := A.evalMap_subst (.diam (.var 0) (.var 1)) (pairTerm (.var p) (.var q)) m
      have hc := evalMap_congr_fun A (.diam (.var 0) (.var 1))
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · exact (A.evalObj_var p x).trans hp
            · exact (A.evalObj_var q x).trans hq)
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · exact (A.evalObj_var p y).trans hp'
            · exact (A.evalObj_var q y).trans hq')
        (fun i => A.evalMap (pairTerm (.var p) (.var q) i) m)
        (pairHom fu fv)
        (fun i => by
          match i with
          | ⟨0, _⟩ =>
            dsimp only [pairTerm, pairHom]
            dsimp
            have hv := A.evalMap_var p m
            have hstep := congrArg (C.comp (eqToHom hp')) hv
            rw [C.comp_assoc, eqToHom_trans] at hstep
            rw [← hmp]
            simp only [← C.comp_assoc, eqToHom_trans] at hstep ⊢
            rw [C.comp_assoc (eqToHom _), eqToHom_trans]
            exact hstep.trans (congrArg (C.comp _) (congrArg (C.comp _) (eqToHom_trans _ _).symm))
          | ⟨1, _⟩ =>
            dsimp only [pairTerm, pairHom]
            simp only [dif_neg (by decide : ¬ (1 : Nat) = 0)]
            dsimp
            have hv := A.evalMap_var q m
            have hstep := congrArg (C.comp (eqToHom hq')) hv
            rw [C.comp_assoc, eqToHom_trans] at hstep
            rw [← hmq]
            simp only [← C.comp_assoc, eqToHom_trans] at hstep ⊢
            rw [C.comp_assoc (eqToHom _), eqToHom_trans]
            exact hstep.trans (congrArg (C.comp _) (congrArg (C.comp _) (eqToHom_trans _ _).symm)))
      have htot := Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) h1) (Eq.trans (C.comp_assoc _ _ _)
          (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
      rw [eqToHom_trans] at htot
      exact Eq.trans htot (congrArg (C.comp _) (eqToHom_trans _ _))
    have hS2 : ∀ (p q : Fin 4) {U V U' V' : C.Obj} (hp : x p = U) (hq : x q = V)
        (hp' : y p = U') (hq' : y q = V') (fu : C.Hom U U') (fv : C.Hom V V'),
        (C.comp (eqToHom hp') (C.comp (m p) (eqToHom hp.symm)) = fu) →
        (C.comp (eqToHom hq') (C.comp (m q) (eqToHom hq.symm)) = fv) →
        C.comp (eqToHom (by rw [evalObj_star_eq A (.var p) (.var q) y, A.evalObj_var p y, A.evalObj_var q y, hp', hq']; rfl :
          A.evalObj (.star (.var p) (.var q)) y = (algStar A).tenObj U' V'))
          (A.evalMap (.star (.var p) (.var q)) m) =
        C.comp ((algStar A).tenMap fu fv)
          (eqToHom (by rw [evalObj_star_eq A (.var p) (.var q) x, A.evalObj_var p x, A.evalObj_var q x, hp, hq]; rfl :
            A.evalObj (.star (.var p) (.var q)) x = (algStar A).tenObj U V)) := by
      intro p q U V U' V' hp hq hp' hq' fu fv hmp hmq
      have h1 := A.evalMap_subst (.star (.var 0) (.var 1)) (pairTerm (.var p) (.var q)) m
      have hc := evalMap_congr_fun A (.star (.var 0) (.var 1))
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · exact (A.evalObj_var p x).trans hp
            · exact (A.evalObj_var q x).trans hq)
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · exact (A.evalObj_var p y).trans hp'
            · exact (A.evalObj_var q y).trans hq')
        (fun i => A.evalMap (pairTerm (.var p) (.var q) i) m)
        (pairHom fu fv)
        (fun i => by
          match i with
          | ⟨0, _⟩ =>
            dsimp only [pairTerm, pairHom]
            dsimp
            have hv := A.evalMap_var p m
            have hstep := congrArg (C.comp (eqToHom hp')) hv
            rw [C.comp_assoc, eqToHom_trans] at hstep
            rw [← hmp]
            simp only [← C.comp_assoc, eqToHom_trans] at hstep ⊢
            rw [C.comp_assoc (eqToHom _), eqToHom_trans]
            exact hstep.trans (congrArg (C.comp _) (congrArg (C.comp _) (eqToHom_trans _ _).symm))
          | ⟨1, _⟩ =>
            dsimp only [pairTerm, pairHom]
            simp only [dif_neg (by decide : ¬ (1 : Nat) = 0)]
            dsimp
            have hv := A.evalMap_var q m
            have hstep := congrArg (C.comp (eqToHom hq')) hv
            rw [C.comp_assoc, eqToHom_trans] at hstep
            rw [← hmq]
            simp only [← C.comp_assoc, eqToHom_trans] at hstep ⊢
            rw [C.comp_assoc (eqToHom _), eqToHom_trans]
            exact hstep.trans (congrArg (C.comp _) (congrArg (C.comp _) (eqToHom_trans _ _).symm)))
      have htot := Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) h1) (Eq.trans (C.comp_assoc _ _ _)
          (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
      rw [eqToHom_trans] at htot
      exact Eq.trans htot (congrArg (C.comp _) (eqToHom_trans _ _))
    have hm0 : C.comp (eqToHom (rfl : y 0 = X')) (C.comp (m 0) (eqToHom (rfl : X = x 0))) = f := by
      have h0 : (0 : Fin 4).val = 0 := rfl
      dsimp only [m]; rw [dif_pos h0]
      change C.comp (C.id _) (C.comp (C.comp (C.id _) (C.comp f (C.id _))) (C.id _)) = f
      simp only [C.id_comp, C.comp_id]
    have hm1 : C.comp (eqToHom (rfl : y 1 = Y')) (C.comp (m 1) (eqToHom (rfl : Y = x 1))) = g := by
      have h0 : ¬ (1 : Fin 4).val = 0 := by decide
      have h1 : (1 : Fin 4).val = 1 := rfl
      dsimp only [m]; rw [dif_neg h0, dif_pos h1]
      change C.comp (C.id _) (C.comp (C.comp (C.id _) (C.comp g (C.id _))) (C.id _)) = g
      simp only [C.id_comp, C.comp_id]
    have hm2 : C.comp (eqToHom (rfl : y 2 = Z')) (C.comp (m 2) (eqToHom (rfl : Z = x 2))) = h := by
      have h0 : ¬ (2 : Fin 4).val = 0 := by decide
      have h1 : ¬ (2 : Fin 4).val = 1 := by decide
      have h2 : (2 : Fin 4).val = 2 := rfl
      dsimp only [m]; rw [dif_neg h0, dif_neg h1, dif_pos h2]
      change C.comp (C.id _) (C.comp (C.comp (C.id _) (C.comp h (C.id _))) (C.id _)) = h
      simp only [C.id_comp, C.comp_id]
    have hm3 : C.comp (eqToHom (rfl : y 3 = W')) (C.comp (m 3) (eqToHom (rfl : W = x 3))) = k := by
      have h0 : ¬ (3 : Fin 4).val = 0 := by decide
      have h1 : ¬ (3 : Fin 4).val = 1 := by decide
      have h2 : ¬ (3 : Fin 4).val = 2 := by decide
      dsimp only [m]; rw [dif_neg h0, dif_neg h1, dif_neg h2]
      change C.comp (C.id _) (C.comp (C.comp (C.id _) (C.comp k (C.id _))) (C.id _)) = k
      simp only [C.id_comp, C.comp_id]
    have hL : C.comp (eqToHom (by
        dsimp only [algDiam, algStar]
        rw [evalObj_diam_eq A _ _ y, evalObj_star_eq A _ _ y, evalObj_star_eq A _ _ y,
            A.evalObj_var 0 y, A.evalObj_var 1 y, A.evalObj_var 2 y, A.evalObj_var 3 y]; rfl :
        A.evalObj (.diam (.star (.var 0) (.var 1)) (.star (.var 2) (.var 3))) y =
        (algDiam A).tenObj ((algStar A).tenObj X' Y') ((algStar A).tenObj Z' W')))
      (A.evalMap (.diam (.star (.var 0) (.var 1)) (.star (.var 2) (.var 3))) m) =
      C.comp ((algDiam A).tenMap ((algStar A).tenMap f g) ((algStar A).tenMap h k))
        (eqToHom (by
        dsimp only [algDiam, algStar]
        rw [evalObj_diam_eq A _ _ x, evalObj_star_eq A _ _ x, evalObj_star_eq A _ _ x,
            A.evalObj_var 0 x, A.evalObj_var 1 x, A.evalObj_var 2 x, A.evalObj_var 3 x]; rfl :
        A.evalObj (.diam (.star (.var 0) (.var 1)) (.star (.var 2) (.var 3))) x =
        (algDiam A).tenObj ((algStar A).tenObj X Y) ((algStar A).tenObj Z W))) := by
      have h1 := A.evalMap_subst (.diam (.var 0) (.var 1))
        (pairTerm (.star (.var 0) (.var 1)) (.star (.var 2) (.var 3))) m
      have h01 := hS2 0 1 rfl rfl rfl rfl f g hm0 hm1
      have h23 := hS2 2 3 rfl rfl rfl rfl h k hm2 hm3
      have hc := evalMap_congr_fun A (.diam (.var 0) (.var 1))
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · rw [evalObj_star_eq A _ _ x, A.evalObj_var 0 x, A.evalObj_var 1 x]; rfl
            · rw [evalObj_star_eq A _ _ x, A.evalObj_var 2 x, A.evalObj_var 3 x]; rfl)
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · rw [evalObj_star_eq A _ _ y, A.evalObj_var 0 y, A.evalObj_var 1 y]; rfl
            · rw [evalObj_star_eq A _ _ y, A.evalObj_var 2 y, A.evalObj_var 3 y]; rfl)
        (fun i => A.evalMap (pairTerm (.star (.var 0) (.var 1)) (.star (.var 2) (.var 3)) i) m)
        (pairHom ((algStar A).tenMap f g) ((algStar A).tenMap h k))
        (fun i => match i with
          | ⟨0, _⟩ => by
            change C.comp (eqToHom _) (A.evalMap (.star (.var 0) (.var 1)) m) =
              C.comp (C.comp (eqToHom _) (C.comp ((algStar A).tenMap f g) (eqToHom _))) (eqToHom _)
            have hf := congrArg (C.comp (eqToHom (pairObj_zero ((algStar A).tenObj X' Y') ((algStar A).tenObj Z' W') (i := ⟨0, by decide⟩) rfl).symm)) h01
            have hf' := Eq.trans (congrArg (fun u => C.comp u _) (eqToHom_trans _ _).symm)
              (Eq.trans (C.comp_assoc _ _ _).symm (Eq.trans hf (C.comp_assoc _ _ _)))
            exact hf'.trans (Eq.trans (congrArg (C.comp _) (eqToHom_trans _ _).symm)
              (Eq.trans (C.comp_assoc _ _ _) (congrArg (fun u => C.comp u _) (C.comp_assoc _ _ _).symm)))
          | ⟨1, _⟩ => by
            change C.comp (eqToHom _) (A.evalMap (.star (.var 2) (.var 3)) m) =
              C.comp (C.comp (eqToHom _) (C.comp ((algStar A).tenMap h k) (eqToHom _))) (eqToHom _)
            have hf := congrArg (C.comp (eqToHom (pairObj_one ((algStar A).tenObj X' Y') ((algStar A).tenObj Z' W') (i := ⟨1, by decide⟩) (by decide)).symm)) h23
            have hf' := Eq.trans (congrArg (fun u => C.comp u _) (eqToHom_trans _ _).symm)
              (Eq.trans (C.comp_assoc _ _ _).symm (Eq.trans hf (C.comp_assoc _ _ _)))
            exact hf'.trans (Eq.trans (congrArg (C.comp _) (eqToHom_trans _ _).symm)
              (Eq.trans (C.comp_assoc _ _ _) (congrArg (fun u => C.comp u _) (C.comp_assoc _ _ _).symm))))
      have htot := Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) h1) (Eq.trans (C.comp_assoc _ _ _)
          (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
      rw [eqToHom_trans] at htot
      exact Eq.trans htot (congrArg (C.comp _) (eqToHom_trans _ _))
    have hR : C.comp (eqToHom (by
        dsimp only [algDiam, algStar]
        rw [evalObj_star_eq A _ _ y, evalObj_diam_eq A _ _ y, evalObj_diam_eq A _ _ y,
            A.evalObj_var 0 y, A.evalObj_var 1 y, A.evalObj_var 2 y, A.evalObj_var 3 y]; rfl :
        A.evalObj (.star (.diam (.var 0) (.var 2)) (.diam (.var 1) (.var 3))) y =
        (algStar A).tenObj ((algDiam A).tenObj X' Z') ((algDiam A).tenObj Y' W')))
      (A.evalMap (.star (.diam (.var 0) (.var 2)) (.diam (.var 1) (.var 3))) m) =
      C.comp ((algStar A).tenMap ((algDiam A).tenMap f h) ((algDiam A).tenMap g k))
        (eqToHom (by
        dsimp only [algDiam, algStar]
        rw [evalObj_star_eq A _ _ x, evalObj_diam_eq A _ _ x, evalObj_diam_eq A _ _ x,
            A.evalObj_var 0 x, A.evalObj_var 1 x, A.evalObj_var 2 x, A.evalObj_var 3 x]; rfl :
        A.evalObj (.star (.diam (.var 0) (.var 2)) (.diam (.var 1) (.var 3))) x =
        (algStar A).tenObj ((algDiam A).tenObj X Z) ((algDiam A).tenObj Y W))) := by
      have h1 := A.evalMap_subst (.star (.var 0) (.var 1))
        (pairTerm (.diam (.var 0) (.var 2)) (.diam (.var 1) (.var 3))) m
      have h02 := hD2 0 2 rfl rfl rfl rfl f h hm0 hm2
      have h13 := hD2 1 3 rfl rfl rfl rfl g k hm1 hm3
      have hc := evalMap_congr_fun A (.star (.var 0) (.var 1))
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · rw [evalObj_diam_eq A _ _ x, A.evalObj_var 0 x, A.evalObj_var 2 x]; rfl
            · rw [evalObj_diam_eq A _ _ x, A.evalObj_var 1 x, A.evalObj_var 3 x]; rfl)
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · rw [evalObj_diam_eq A _ _ y, A.evalObj_var 0 y, A.evalObj_var 2 y]; rfl
            · rw [evalObj_diam_eq A _ _ y, A.evalObj_var 1 y, A.evalObj_var 3 y]; rfl)
        (fun i => A.evalMap (pairTerm (.diam (.var 0) (.var 2)) (.diam (.var 1) (.var 3)) i) m)
        (pairHom ((algDiam A).tenMap f h) ((algDiam A).tenMap g k))
        (fun i => match i with
          | ⟨0, _⟩ => by
            change C.comp (eqToHom _) (A.evalMap (.diam (.var 0) (.var 2)) m) =
              C.comp (C.comp (eqToHom _) (C.comp ((algDiam A).tenMap f h) (eqToHom _))) (eqToHom _)
            have hf := congrArg (C.comp (eqToHom (pairObj_zero ((algDiam A).tenObj X' Z') ((algDiam A).tenObj Y' W') (i := ⟨0, by decide⟩) rfl).symm)) h02
            have hf' := Eq.trans (congrArg (fun u => C.comp u _) (eqToHom_trans _ _).symm)
              (Eq.trans (C.comp_assoc _ _ _).symm (Eq.trans hf (C.comp_assoc _ _ _)))
            exact hf'.trans (Eq.trans (congrArg (C.comp _) (eqToHom_trans _ _).symm)
              (Eq.trans (C.comp_assoc _ _ _) (congrArg (fun u => C.comp u _) (C.comp_assoc _ _ _).symm)))
          | ⟨1, _⟩ => by
            change C.comp (eqToHom _) (A.evalMap (.diam (.var 1) (.var 3)) m) =
              C.comp (C.comp (eqToHom _) (C.comp ((algDiam A).tenMap g k) (eqToHom _))) (eqToHom _)
            have hf := congrArg (C.comp (eqToHom (pairObj_one ((algDiam A).tenObj X' Z') ((algDiam A).tenObj Y' W') (i := ⟨1, by decide⟩) (by decide)).symm)) h13
            have hf' := Eq.trans (congrArg (fun u => C.comp u _) (eqToHom_trans _ _).symm)
              (Eq.trans (C.comp_assoc _ _ _).symm (Eq.trans hf (C.comp_assoc _ _ _)))
            exact hf'.trans (Eq.trans (congrArg (C.comp _) (eqToHom_trans _ _).symm)
              (Eq.trans (C.comp_assoc _ _ _) (congrArg (fun u => C.comp u _) (C.comp_assoc _ _ _).symm))))
      have htot := Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) h1) (Eq.trans (C.comp_assoc _ _ _)
          (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
      rw [eqToHom_trans] at htot
      exact Eq.trans htot (congrArg (C.comp _) (eqToHom_trans _ _))
    dsimp only [algZeta]
    apply eqToHom_comp_cancel_right (by
      dsimp only [algDiam, algStar]
      rw [evalObj_diam_eq A _ _ x, evalObj_star_eq A _ _ x, evalObj_star_eq A _ _ x,
          A.evalObj_var 0 x, A.evalObj_var 1 x, A.evalObj_var 2 x, A.evalObj_var 3 x]; rfl :
      A.evalObj (.diam (.star (.var 0) (.var 1)) (.star (.var 2) (.var 3))) x =
      (algDiam A).tenObj ((algStar A).tenObj X Y) ((algStar A).tenObj Z W))
    symm
    rw [← C.comp_assoc, ← hL]
    simp only [← C.comp_assoc]
    rw [C.comp_assoc (eqToHom _) (eqToHom _), eqToHom_symm_comp, C.id_comp, ← hnat,
        C.comp_assoc (eqToHom _) (A.evalMap (.star (.diam (.var 0) (.var 2)) (.diam (.var 1) (.var 3))) m), hR]
    simp only [← C.comp_assoc]
    rw [eqToHom_symm_comp, C.comp_id]
  zeta_assoc_diam := fun X Y Z W U V => by
    have h := evalCellRawA_resp_eq A (DuoidCellEq.zeta_assoc_diam (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
      (hexObj X Y Z W U V)
    dsimp only [evalCellRawA, evalObjA, hexObj] at h; exact h
  zeta_assoc_star := fun X Y Z X' Y' Z' => by
    have h := evalCellRawA_resp_eq A (DuoidCellEq.zeta_assoc_star (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
      (hexObj X Y Z X' Y' Z')
    dsimp only [evalCellRawA, evalObjA, hexObj] at h; exact h
  zeta_unit_diam_left := fun X Y => by
    have h := evalCellRawA_resp_eq A (DuoidCellEq.zeta_unit_diam_left (.var 0) (.var 1)) (pairObj X Y)
    dsimp only [evalCellRawA, evalObjA, pairObj] at h; exact h
  zeta_unit_diam_right := fun X Y => by
    have h := evalCellRawA_resp_eq A (DuoidCellEq.zeta_unit_diam_right (.var 0) (.var 1)) (pairObj X Y)
    dsimp only [evalCellRawA, evalObjA, pairObj] at h; exact h
  zeta_unit_star_left := fun X Y => by
    have h := evalCellRawA_resp_eq A (DuoidCellEq.zeta_unit_star_left (.var 0) (.var 1)) (pairObj X Y)
    dsimp only [evalCellRawA, evalObjA, pairObj] at h; exact h
  zeta_unit_star_right := fun X Y => by
    have h := evalCellRawA_resp_eq A (DuoidCellEq.zeta_unit_star_right (.var 0) (.var 1)) (pairObj X Y)
    dsimp only [evalCellRawA, evalObjA, pairObj] at h; exact h
  muJ_assoc :=
    evalCellRawA_resp_eq A (DuoidCellEq.muJ_assoc (n := 0)) Fin.elim0
  muJ_unit_left :=
    evalCellRawA_resp_eq A (DuoidCellEq.muJ_unit_left (n := 0)) Fin.elim0
  muJ_unit_right :=
    evalCellRawA_resp_eq A (DuoidCellEq.muJ_unit_right (n := 0)) Fin.elim0
  deltaI_coassoc :=
    evalCellRawA_resp_eq A (DuoidCellEq.deltaI_coassoc (n := 0)) Fin.elim0
  deltaI_counit_left :=
    evalCellRawA_resp_eq A (DuoidCellEq.deltaI_counit_left (n := 0)) Fin.elim0
  deltaI_counit_right :=
    evalCellRawA_resp_eq A (DuoidCellEq.deltaI_counit_right (n := 0)) Fin.elim0

private theorem duoidalStr_eq {C : SmallCat} {D1 D2 : DuoidalStr C}
    (hd : D1.diam = D2.diam) (hs : D1.star = D2.star)
    (hz : HEq D1.zeta D2.zeta) (hdel : HEq D1.deltaI D2.deltaI)
    (hmu : HEq D1.muJ D2.muJ) (hi : HEq D1.iota D2.iota) : D1 = D2 := by
  cases D1; cases D2; cases hd; cases hs; cases hz; cases hdel; cases hmu; cases hi; rfl

private theorem algToDuoidal_duoidalToAlg {C : SmallCat} (D : DuoidalStr C) :
    algToDuoidal (duoidalToAlg D) = D := by
  have hdiam : algDiam (duoidalToAlg D) = D.diam := by
    cases D with
    | mk diam star zeta deltaI muJ iota _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      cases diam with
      | mk tenObj tenMap unit ten_id ten_comp assoc_obj ul ur am ulm urm =>
        dsimp only [algDiam, duoidalToAlg, evalObjD, evalMapD, pairObj]
        congr 1
        funext A B A' B' f g
        dsimp only [pairHom, pairObj]
        change tenMap (C.comp (eqToHom rfl) (C.comp f (eqToHom rfl)))
          (C.comp (eqToHom rfl) (C.comp g (eqToHom rfl))) = tenMap f g
        simp only [eqToHom_self, C.id_comp, C.comp_id]
  have hstar : algStar (duoidalToAlg D) = D.star := by
    cases D with
    | mk diam star zeta deltaI muJ iota _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      cases star with
      | mk tenObj tenMap unit ten_id ten_comp assoc_obj ul ur am ulm urm =>
        dsimp only [algStar, duoidalToAlg, evalObjD, evalMapD, pairObj]
        congr 1
        funext A B A' B' f g
        dsimp only [pairHom, pairObj]
        change tenMap (C.comp (eqToHom rfl) (C.comp f (eqToHom rfl)))
          (C.comp (eqToHom rfl) (C.comp g (eqToHom rfl))) = tenMap f g
        simp only [eqToHom_self, C.id_comp, C.comp_id]
  apply duoidalStr_eq hdiam hstar
  · apply heq_of_eq
    funext X Y Z W
    change C.comp (eqToHom rfl) (C.comp (D.zeta X Y Z W) (eqToHom rfl)) = D.zeta X Y Z W
    simp only [eqToHom_self, C.id_comp, C.comp_id]
  · apply heq_of_eq
    change C.comp (eqToHom rfl) D.deltaI = D.deltaI
    rw [eqToHom_rfl, C.id_comp]
  · apply heq_of_eq
    change C.comp D.muJ (eqToHom rfl) = D.muJ
    rw [eqToHom_rfl, C.comp_id]
  · exact HEq.rfl

private theorem duoidalToAlg_evalObj_eq {C : SmallCat} (A : StrictDuoidAlg C) :
    ∀ {n} (t : DuoidTerm n) (x : Fin n → C.Obj),
      evalObjD (algToDuoidal A) t x = A.evalObj t x
  | _, .var i, x => (A.evalObj_var i x).symm
  | _, .unitD, x => (evalObj_unitD_eq A x).symm
  | _, .unitS, x => (evalObj_unitS_eq A x).symm
  | _, .diam a b, x => by
      dsimp only [evalObjD]
      rw [duoidalToAlg_evalObj_eq A a x, duoidalToAlg_evalObj_eq A b x]
      exact (evalObj_diam_eq A a b x).symm
  | _, .star a b, x => by
      dsimp only [evalObjD]
      rw [duoidalToAlg_evalObj_eq A a x, duoidalToAlg_evalObj_eq A b x]
      exact (evalObj_star_eq A a b x).symm

private theorem duoidalToAlg_evalMap_eq {C : SmallCat} (A : StrictDuoidAlg C) :
    ∀ {n} (t : DuoidTerm n) {x y : Fin n → C.Obj} (f : ∀ i, C.Hom (x i) (y i)),
      C.comp (eqToHom (duoidalToAlg_evalObj_eq A t y)) (evalMapD (algToDuoidal A) t f) =
      C.comp (A.evalMap t f) (eqToHom (duoidalToAlg_evalObj_eq A t x))
  | _, .var i, x, y, f => by
      dsimp only [evalMapD, evalObjD]
      have hv := A.evalMap_var i f
      apply eqToHom_comp_cancel_left (A.evalObj_var i y)
      have hL : C.comp (eqToHom (A.evalObj_var i y))
          (C.comp (eqToHom (duoidalToAlg_evalObj_eq A (.var i) y)) (f i)) = f i := by
        have h1 : C.comp (eqToHom (A.evalObj_var i y))
            (eqToHom (duoidalToAlg_evalObj_eq A (.var i) y)) = C.id (y i) := by
          exact Eq.trans (eqToHom_trans _ _) (eqToHom_self (rfl : y i = y i))
        exact Eq.trans (C.comp_assoc _ _ _) (Eq.trans (congrArg (fun u => C.comp u (f i)) h1) (C.id_comp _))
      have hR : C.comp (eqToHom (A.evalObj_var i y))
          (C.comp (A.evalMap (.var i) f) (eqToHom (duoidalToAlg_evalObj_eq A (.var i) x))) = f i := by
        have h1 : C.comp (eqToHom (A.evalObj_var i x))
            (eqToHom (duoidalToAlg_evalObj_eq A (.var i) x)) = C.id (x i) :=
          Eq.trans (eqToHom_trans _ _) (eqToHom_self (rfl : x i = x i))
        exact Eq.trans (C.comp_assoc _ _ _)
          (Eq.trans (congrArg (fun u => C.comp u _) hv)
            (Eq.trans (C.comp_assoc _ _ _).symm
              (Eq.trans (congrArg (C.comp (f i)) h1) (C.comp_id _))))
      exact hL.trans hR.symm
  | _, .unitD, x, y, f => by
      dsimp only [evalMapD]
      have hu := A.evalMap_subst (.unitD : DuoidTerm 0) (fun j => Fin.elim0 j) f
      have hfx : (fun j : Fin 0 => A.evalObj (Fin.elim0 j) x) = Fin.elim0 := funext fun j => Fin.elim0 j
      have hfy : (fun j : Fin 0 => A.evalObj (Fin.elim0 j) y) = Fin.elim0 := funext fun j => Fin.elim0 j
      have heq := evalMap_congr_fun A (.unitD : DuoidTerm 0) hfx hfy
        (fun j => A.evalMap (Fin.elim0 j) f) (fun j => C.id (Fin.elim0 j))
        (fun j => Fin.elim0 j)
      rw [A.evalMap_id, C.id_comp] at heq
      have hsub : C.comp (eqToHom (evalObj_unitD_eq A y)) (A.evalMap .unitD f) =
          eqToHom (evalObj_unitD_eq A x) := by
        have h1 : C.comp (eqToHom (congrArg (A.evalObj .unitD) hfy))
            (C.comp (eqToHom (A.evalObj_subst (.unitD : DuoidTerm 0) (fun j => Fin.elim0 j) y))
              (A.evalMap (DuoidTerm.subst (.unitD : DuoidTerm 0) (fun j => Fin.elim0 j)) f)) =
            C.comp (eqToHom (congrArg (A.evalObj .unitD) hfx))
              (eqToHom (A.evalObj_subst (.unitD : DuoidTerm 0) (fun j => Fin.elim0 j) x)) := by
          rw [hu, C.comp_assoc, heq]
        simp only [C.comp_assoc, eqToHom_trans] at h1
        exact h1
      apply eqToHom_comp_cancel_left (evalObj_unitD_eq A y)
      have hL : C.comp (eqToHom (evalObj_unitD_eq A y))
          (C.comp (eqToHom (duoidalToAlg_evalObj_eq A .unitD y)) (C.id (algDiam A).unit)) =
          C.id (algDiam A).unit := by
        have h1 : C.comp (eqToHom (evalObj_unitD_eq A y))
            (eqToHom (duoidalToAlg_evalObj_eq A .unitD y)) = C.id (algDiam A).unit :=
          Eq.trans (eqToHom_trans _ _) (eqToHom_self (rfl : (algDiam A).unit = (algDiam A).unit))
        exact Eq.trans (C.comp_assoc _ _ _) (Eq.trans (congrArg (fun u => C.comp u _) h1) (C.id_comp _))
      have hR : C.comp (eqToHom (evalObj_unitD_eq A y))
          (C.comp (A.evalMap .unitD f) (eqToHom (duoidalToAlg_evalObj_eq A .unitD x))) =
          C.id (algDiam A).unit := by
        have h1 : C.comp (eqToHom (evalObj_unitD_eq A x))
            (eqToHom (duoidalToAlg_evalObj_eq A .unitD x)) = C.id (algDiam A).unit :=
          Eq.trans (eqToHom_trans _ _) (eqToHom_self (rfl : (algDiam A).unit = (algDiam A).unit))
        exact Eq.trans (C.comp_assoc _ _ _) (Eq.trans (congrArg (fun u => C.comp u _) hsub) h1)
      exact hL.trans hR.symm
  | _, .unitS, x, y, f => by
      dsimp only [evalMapD]
      have hu := A.evalMap_subst (.unitS : DuoidTerm 0) (fun j => Fin.elim0 j) f
      have hfx : (fun j : Fin 0 => A.evalObj (Fin.elim0 j) x) = Fin.elim0 := funext fun j => Fin.elim0 j
      have hfy : (fun j : Fin 0 => A.evalObj (Fin.elim0 j) y) = Fin.elim0 := funext fun j => Fin.elim0 j
      have heq := evalMap_congr_fun A (.unitS : DuoidTerm 0) hfx hfy
        (fun j => A.evalMap (Fin.elim0 j) f) (fun j => C.id (Fin.elim0 j))
        (fun j => Fin.elim0 j)
      rw [A.evalMap_id, C.id_comp] at heq
      have hsub : C.comp (eqToHom (evalObj_unitS_eq A y)) (A.evalMap .unitS f) =
          eqToHom (evalObj_unitS_eq A x) := by
        have h1 : C.comp (eqToHom (congrArg (A.evalObj .unitS) hfy))
            (C.comp (eqToHom (A.evalObj_subst (.unitS : DuoidTerm 0) (fun j => Fin.elim0 j) y))
              (A.evalMap (DuoidTerm.subst (.unitS : DuoidTerm 0) (fun j => Fin.elim0 j)) f)) =
            C.comp (eqToHom (congrArg (A.evalObj .unitS) hfx))
              (eqToHom (A.evalObj_subst (.unitS : DuoidTerm 0) (fun j => Fin.elim0 j) x)) := by
          rw [hu, C.comp_assoc, heq]
        simp only [C.comp_assoc, eqToHom_trans] at h1
        exact h1
      apply eqToHom_comp_cancel_left (evalObj_unitS_eq A y)
      have hL : C.comp (eqToHom (evalObj_unitS_eq A y))
          (C.comp (eqToHom (duoidalToAlg_evalObj_eq A .unitS y)) (C.id (algStar A).unit)) =
          C.id (algStar A).unit := by
        have h1 : C.comp (eqToHom (evalObj_unitS_eq A y))
            (eqToHom (duoidalToAlg_evalObj_eq A .unitS y)) = C.id (algStar A).unit :=
          Eq.trans (eqToHom_trans _ _) (eqToHom_self (rfl : (algStar A).unit = (algStar A).unit))
        exact Eq.trans (C.comp_assoc _ _ _) (Eq.trans (congrArg (fun u => C.comp u _) h1) (C.id_comp _))
      have hR : C.comp (eqToHom (evalObj_unitS_eq A y))
          (C.comp (A.evalMap .unitS f) (eqToHom (duoidalToAlg_evalObj_eq A .unitS x))) =
          C.id (algStar A).unit := by
        have h1 : C.comp (eqToHom (evalObj_unitS_eq A x))
            (eqToHom (duoidalToAlg_evalObj_eq A .unitS x)) = C.id (algStar A).unit :=
          Eq.trans (eqToHom_trans _ _) (eqToHom_self (rfl : (algStar A).unit = (algStar A).unit))
        exact Eq.trans (C.comp_assoc _ _ _) (Eq.trans (congrArg (fun u => C.comp u _) hsub) h1)
      exact hL.trans hR.symm
  | _, .diam a b, x, y, f => by
      dsimp only [evalMapD, algToDuoidal, algDiam]
      have iha := duoidalToAlg_evalMap_eq A a f
      have ihb := duoidalToAlg_evalMap_eq A b f
      have hsub := A.evalMap_subst (.diam (.var 0) (.var 1)) (pairTerm a b) f
      have hc := evalMap_congr_fun A (.diam (.var 0) (.var 1))
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · exact (duoidalToAlg_evalObj_eq A a x).symm
            · exact (duoidalToAlg_evalObj_eq A b x).symm)
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · exact (duoidalToAlg_evalObj_eq A a y).symm
            · exact (duoidalToAlg_evalObj_eq A b y).symm)
        (fun i => A.evalMap (pairTerm a b i) f)
        (pairHom (evalMapD (algToDuoidal A) a f) (evalMapD (algToDuoidal A) b f))
        (fun i => match i with
          | ⟨0, _⟩ => by
            change C.comp (eqToHom _) (A.evalMap a f) =
              C.comp (C.comp (eqToHom _) (C.comp (evalMapD (algToDuoidal A) a f) (eqToHom _))) (eqToHom _)
            have h1 := eqToHom_move_left (duoidalToAlg_evalObj_eq A a y) iha
            rw [h1]
            simp only [C.comp_assoc, eqToHom_trans]
            exact comp_eqToHom_right3_id _ _ _ _
          | ⟨1, _⟩ => by
            change C.comp (eqToHom _) (A.evalMap b f) =
              C.comp (C.comp (eqToHom _) (C.comp (evalMapD (algToDuoidal A) b f) (eqToHom _))) (eqToHom _)
            have h1 := eqToHom_move_left (duoidalToAlg_evalObj_eq A b y) ihb
            rw [h1]
            simp only [C.comp_assoc, eqToHom_trans]
            exact comp_eqToHom_right3_id _ _ _ _)
      have htot := Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) hsub) (Eq.trans (C.comp_assoc _ _ _)
          (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
      rw [eqToHom_trans] at htot
      have hfin := congrArg (fun u => C.comp u (eqToHom (duoidalToAlg_evalObj_eq A (.diam a b) x))) htot
      have hfin' := Eq.trans hfin (Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) (Eq.trans (congrArg (fun u => C.comp u _) (eqToHom_trans _ _)) (eqToHom_symm_comp _))) (C.comp_id _)))
      apply eqToHom_comp_cancel_left (duoidalToAlg_evalObj_eq A (.diam a b) y).symm
      exact Eq.trans (C.comp_assoc _ _ _) (Eq.trans (congrArg (fun u => C.comp u _) (eqToHom_symm_comp _))
        (Eq.trans (C.id_comp _) (Eq.trans hfin'.symm (C.comp_assoc _ _ _).symm)))
  | _, .star a b, x, y, f => by
      dsimp only [evalMapD, algToDuoidal, algStar]
      have iha := duoidalToAlg_evalMap_eq A a f
      have ihb := duoidalToAlg_evalMap_eq A b f
      have hsub := A.evalMap_subst (.star (.var 0) (.var 1)) (pairTerm a b) f
      have hc := evalMap_congr_fun A (.star (.var 0) (.var 1))
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · exact (duoidalToAlg_evalObj_eq A a x).symm
            · exact (duoidalToAlg_evalObj_eq A b x).symm)
        (by funext i; dsimp only [pairTerm, pairObj]; split
            · exact (duoidalToAlg_evalObj_eq A a y).symm
            · exact (duoidalToAlg_evalObj_eq A b y).symm)
        (fun i => A.evalMap (pairTerm a b i) f)
        (pairHom (evalMapD (algToDuoidal A) a f) (evalMapD (algToDuoidal A) b f))
        (fun i => match i with
          | ⟨0, _⟩ => by
            change C.comp (eqToHom _) (A.evalMap a f) =
              C.comp (C.comp (eqToHom _) (C.comp (evalMapD (algToDuoidal A) a f) (eqToHom _))) (eqToHom _)
            have h1 := eqToHom_move_left (duoidalToAlg_evalObj_eq A a y) iha
            rw [h1]
            simp only [C.comp_assoc, eqToHom_trans]
            exact comp_eqToHom_right3_id _ _ _ _
          | ⟨1, _⟩ => by
            change C.comp (eqToHom _) (A.evalMap b f) =
              C.comp (C.comp (eqToHom _) (C.comp (evalMapD (algToDuoidal A) b f) (eqToHom _))) (eqToHom _)
            have h1 := eqToHom_move_left (duoidalToAlg_evalObj_eq A b y) ihb
            rw [h1]
            simp only [C.comp_assoc, eqToHom_trans]
            exact comp_eqToHom_right3_id _ _ _ _)
      have htot := Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) hsub) (Eq.trans (C.comp_assoc _ _ _)
          (Eq.trans (congrArg (fun u => C.comp u _) hc) (C.comp_assoc _ _ _).symm)))
      rw [eqToHom_trans] at htot
      have hfin := congrArg (fun u => C.comp u (eqToHom (duoidalToAlg_evalObj_eq A (.star a b) x))) htot
      have hfin' := Eq.trans hfin (Eq.trans (C.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (C.comp _) (Eq.trans (congrArg (fun u => C.comp u _) (eqToHom_trans _ _)) (eqToHom_symm_comp _))) (C.comp_id _)))
      apply eqToHom_comp_cancel_left (duoidalToAlg_evalObj_eq A (.star a b) y).symm
      exact Eq.trans (C.comp_assoc _ _ _) (Eq.trans (congrArg (fun u => C.comp u _) (eqToHom_symm_comp _))
        (Eq.trans (C.id_comp _) (Eq.trans hfin'.symm (C.comp_assoc _ _ _).symm)))

private theorem evalObjD_algToDuoidal_eq {C : SmallCat} (A : StrictDuoidAlg C) {n : Nat} :
    ∀ (t : DuoidTerm n) (x : Fin n → C.Obj), evalObjD (algToDuoidal A) t x = evalObjA A t x
  | .var _, _ => rfl
  | .unitD, _ => rfl
  | .unitS, _ => rfl
  | .diam a b, x => congrArg2 (algDiam A).tenObj (evalObjD_algToDuoidal_eq A a x) (evalObjD_algToDuoidal_eq A b x)
  | .star a b, x => congrArg2 (algStar A).tenObj (evalObjD_algToDuoidal_eq A a x) (evalObjD_algToDuoidal_eq A b x)

private theorem evalCellRawD_algToDuoidal_eq {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} {t1 t2 : DuoidTerm n} (α : DuoidCell t1 t2) (x : Fin n → C.Obj) :
    C.comp (eqToHom (evalObjD_algToDuoidal_eq A t2 x)) (evalCellRawD (algToDuoidal A) α x) =
    C.comp (evalCellRawA A α x) (eqToHom (evalObjD_algToDuoidal_eq A t1 x)) := by
  induction α with
  | id t => dsimp only [evalCellRawD, evalCellRawA]; rw [C.comp_id, C.id_comp]
  | comp β γ ihβ ihγ =>
      dsimp only [evalCellRawD, evalCellRawA]
      rw [C.comp_assoc, ihβ, ← C.comp_assoc, ihγ, C.comp_assoc]
  | diamMap γ δ ihγ ihδ =>
      exact Eq.trans (eqToHom_nat_ten (algDiam A) (evalObjD_algToDuoidal_eq A _ x) (evalObjD_algToDuoidal_eq A _ x) _ _)
        (Eq.trans (congrArg2 (algDiam A).tenMap ihγ ihδ)
          (eqToHom_nat_ten_right (algDiam A) (evalObjD_algToDuoidal_eq A _ x) (evalObjD_algToDuoidal_eq A _ x) _ _).symm)
  | starMap γ δ ihγ ihδ =>
      exact Eq.trans (eqToHom_nat_ten (algStar A) (evalObjD_algToDuoidal_eq A _ x) (evalObjD_algToDuoidal_eq A _ x) _ _)
        (Eq.trans (congrArg2 (algStar A).tenMap ihγ ihδ)
          (eqToHom_nat_ten_right (algStar A) (evalObjD_algToDuoidal_eq A _ x) (evalObjD_algToDuoidal_eq A _ x) _ _).symm)
  | assocD _ _ _ => dsimp only [evalCellRawD, evalCellRawA]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | assocD_inv _ _ _ => dsimp only [evalCellRawD, evalCellRawA]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitDL _ => dsimp only [evalCellRawD, evalCellRawA]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitDL_inv _ => dsimp only [evalCellRawD, evalCellRawA]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitDR _ => dsimp only [evalCellRawD, evalCellRawA]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitDR_inv _ => dsimp only [evalCellRawD, evalCellRawA]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | assocS _ _ _ => dsimp only [evalCellRawD, evalCellRawA]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | assocS_inv _ _ _ => dsimp only [evalCellRawD, evalCellRawA]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitSL _ => dsimp only [evalCellRawD, evalCellRawA]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitSL_inv _ => dsimp only [evalCellRawD, evalCellRawA]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitSR _ => dsimp only [evalCellRawD, evalCellRawA]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | unitSR_inv _ => dsimp only [evalCellRawD, evalCellRawA]; exact Eq.trans (eqToHom_trans _ _) (eqToHom_trans _ _).symm
  | interchange a b c d =>
      dsimp only [evalCellRawD, evalCellRawA]
      exact algZeta_congr A (evalObjD_algToDuoidal_eq A a x) (evalObjD_algToDuoidal_eq A b x)
        (evalObjD_algToDuoidal_eq A c x) (evalObjD_algToDuoidal_eq A d x) _ _
  | deltaI =>
      change C.comp (eqToHom rfl) (algDeltaI A) = C.comp (algDeltaI A) (eqToHom rfl)
      rw [eqToHom_rfl, eqToHom_rfl, C.id_comp, C.comp_id]
  | muJ =>
      change C.comp (eqToHom rfl) (algMuJ A) = C.comp (algMuJ A) (eqToHom rfl)
      rw [eqToHom_rfl, eqToHom_rfl, C.id_comp, C.comp_id]
  | iota =>
      change C.comp (eqToHom rfl) (algIota A) = C.comp (algIota A) (eqToHom rfl)
      rw [eqToHom_rfl, eqToHom_rfl, C.id_comp, C.comp_id]

private theorem duoidalToAlg_evalCell_eq {C : SmallCat} (A : StrictDuoidAlg C)
    {n : Nat} {t1 t2 : DuoidTerm n} (α : DuoidCell t1 t2) (x : Fin n → C.Obj) :
    C.comp (eqToHom (duoidalToAlg_evalObj_eq A t2 x)) (evalCellRawD (algToDuoidal A) α x) =
    C.comp (A.evalCell (Quot.mk _ α) x) (eqToHom (duoidalToAlg_evalObj_eq A t1 x)) := by
  have h1 := evalCell_eq_evalCellRawA A α x
  have h2 := evalCellRawD_algToDuoidal_eq A α x
  apply eqToHom_comp_cancel_left (evalObjA_eq A t2 x)
  calc C.comp (eqToHom (evalObjA_eq A t2 x))
          (C.comp (eqToHom (duoidalToAlg_evalObj_eq A t2 x)) (evalCellRawD (algToDuoidal A) α x))
      = C.comp (eqToHom (evalObjD_algToDuoidal_eq A t2 x)) (evalCellRawD (algToDuoidal A) α x) := by
          rw [C.comp_assoc, eqToHom_trans]
    _ = C.comp (evalCellRawA A α x) (eqToHom (evalObjD_algToDuoidal_eq A t1 x)) := h2
    _ = C.comp (evalCellRawA A α x)
          (C.comp (eqToHom (evalObjA_eq A t1 x)) (eqToHom (duoidalToAlg_evalObj_eq A t1 x))) := by
          rw [eqToHom_trans]
    _ = C.comp (C.comp (evalCellRawA A α x) (eqToHom (evalObjA_eq A t1 x)))
          (eqToHom (duoidalToAlg_evalObj_eq A t1 x)) := C.comp_assoc _ _ _
    _ = C.comp (C.comp (eqToHom (evalObjA_eq A t2 x)) (A.evalCell (Quot.mk _ α) x))
          (eqToHom (duoidalToAlg_evalObj_eq A t1 x)) := congrArg (fun u => C.comp u _) h1.symm
    _ = C.comp (eqToHom (evalObjA_eq A t2 x))
          (C.comp (A.evalCell (Quot.mk _ α) x) (eqToHom (duoidalToAlg_evalObj_eq A t1 x))) :=
        (C.comp_assoc _ _ _).symm

private theorem strictDuoidAlg_eq {C : SmallCat} {A1 A2 : StrictDuoidAlg C}
    (hobj : @StrictDuoidAlg.evalObj C A1 = @StrictDuoidAlg.evalObj C A2)
    (hmap : ∀ {n} (t : DuoidTerm n) {x y : Fin n → C.Obj} (f : ∀ i, C.Hom (x i) (y i)),
      C.comp (eqToHom (congrFun (congrFun (congrFun hobj n) t) y)) (A1.evalMap t f) =
      C.comp (A2.evalMap t f) (eqToHom (congrFun (congrFun (congrFun hobj n) t) x)))
    (hcell : ∀ {n} {t1 t2 : DuoidTerm n} (α : DuoidHom t1 t2) (x : Fin n → C.Obj),
      C.comp (eqToHom (congrFun (congrFun (congrFun hobj n) t2) x)) (A1.evalCell α x) =
      C.comp (A2.evalCell α x) (eqToHom (congrFun (congrFun (congrFun hobj n) t1) x))) :
    A1 = A2 := by
  cases A1; cases A2
  dsimp only at hobj hmap hcell
  cases hobj
  congr 1
  · funext n t x y f
    have hm := hmap t f
    simp only [eqToHom_self, C.id_comp, C.comp_id] at hm
    exact hm
  · funext n t1 t2 α x
    have hc := hcell α x
    simp only [eqToHom_self, C.id_comp, C.comp_id] at hc
    exact hc

private theorem duoidalToAlg_algToDuoidal {C : SmallCat} (A : StrictDuoidAlg C) :
    duoidalToAlg (algToDuoidal A) = A := by
  apply strictDuoidAlg_eq (by funext n t x; exact duoidalToAlg_evalObj_eq A t x)
  · intro n t x y f
    exact duoidalToAlg_evalMap_eq A t f
  · intro n t1 t2 α x
    induction α using Quot.ind with
    | _ a => exact duoidalToAlg_evalCell_eq A a x

private def duoidalAlgBijection (C : SmallCat) :
    Bijection (DuoidalStr C) (StrictDuoidAlg C) where
  toFun := duoidalToAlg
  invFun := algToDuoidal
  left_inv := algToDuoidal_duoidalToAlg
  right_inv := duoidalToAlg_algToDuoidal

/-! ### Section 4: Part 3 — Eckmann-Hilton Dichotomy (Strict Collapse vs. Braiding) -/

private theorem strict_duoidal_collapse {C : SmallCat} (D : DuoidalStr C)
    (h : IsStrictDuoidal D) :
    (∀ A B, D.diam.tenObj A B = D.star.tenObj A B) ∧
    (∀ A B, D.diam.tenObj A B = D.diam.tenObj B A) := by
  have h1 : ∀ A B, D.diam.tenObj A B = D.star.tenObj A B := by
    intro A B
    have hz := h.zeta_obj A D.star.unit D.star.unit B
    rw [D.star.unit_right_obj A, D.star.unit_left_obj B,
        ← h.unit_eq, D.diam.unit_right_obj A, D.diam.unit_left_obj B] at hz
    exact hz
  refine ⟨h1, fun A B => ?_⟩
  have hz := h.zeta_obj D.star.unit A B D.star.unit
  rw [D.star.unit_left_obj A, D.star.unit_right_obj B,
      ← h.unit_eq, D.diam.unit_left_obj B, D.diam.unit_right_obj A, ← h1 B A] at hz
  exact hz

private theorem norm_diam_unit_left {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D) (X : C.Obj) :
    D.diam.tenObj D.star.unit X = X := by
  rw [← h.unit_eq, D.diam.unit_left_obj]

private theorem norm_diam_unit_right {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D) (X : C.Obj) :
    D.diam.tenObj X D.star.unit = X := by
  rw [← h.unit_eq, D.diam.unit_right_obj]

private def normalPhiHom {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    (A B : C.Obj) : C.Hom (D.diam.tenObj A B) (D.star.tenObj A B) :=
  C.comp
    (D.star.tenMap
      (eqToHom (by rw [← h.unit_eq, D.diam.unit_right_obj A]))
      (eqToHom (by rw [← h.unit_eq, D.diam.unit_left_obj B])))
    (C.comp (D.zeta A D.star.unit D.star.unit B)
      (D.diam.tenMap
        (eqToHom (D.star.unit_right_obj A).symm)
        (eqToHom (D.star.unit_left_obj B).symm)))

private def normalPhiInv {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    (A B : C.Obj) : C.Hom (D.star.tenObj A B) (D.diam.tenObj A B) :=
  C.comp
    (D.diam.tenMap
      (eqToHom (D.star.unit_right_obj A))
      (eqToHom (D.star.unit_left_obj B)))
    (C.comp (h.zeta_inv A D.star.unit D.star.unit B)
      (D.star.tenMap
        (eqToHom (by rw [← h.unit_eq, D.diam.unit_right_obj A] : A = D.diam.tenObj A D.star.unit))
        (eqToHom (by rw [← h.unit_eq, D.diam.unit_left_obj B] : B = D.diam.tenObj D.star.unit B))))

private def normalPhiIso {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    (A B : C.Obj) : Iso (D.diam.tenObj A B) (D.star.tenObj A B) where
  hom := normalPhiHom h A B
  inv := normalPhiInv h A B
  hom_inv := by
    dsimp only [normalPhiHom, normalPhiInv]
    simp only [← C.comp_assoc]
    rw [C.comp_assoc (D.diam.tenMap _ _) (D.diam.tenMap _ _), ← D.diam.ten_comp,
        eqToHom_symm_comp, eqToHom_symm_comp, D.diam.ten_id, C.id_comp,
        C.comp_assoc (D.zeta _ _ _ _) (h.zeta_inv _ _ _ _), h.zeta_hom_inv, C.id_comp,
        ← D.star.ten_comp, eqToHom_trans, eqToHom_trans, eqToHom_self, eqToHom_self, D.star.ten_id]
  inv_hom := by
    dsimp only [normalPhiHom, normalPhiInv]
    simp only [← C.comp_assoc]
    rw [C.comp_assoc (D.star.tenMap _ _) (D.star.tenMap _ _), ← D.star.ten_comp,
        eqToHom_trans, eqToHom_trans, eqToHom_self, eqToHom_self, D.star.ten_id, C.id_comp,
        C.comp_assoc (h.zeta_inv _ _ _ _) (D.zeta _ _ _ _), h.zeta_inv_hom, C.id_comp,
        ← D.diam.ten_comp, eqToHom_comp_symm, eqToHom_comp_symm, D.diam.ten_id]

private theorem normalPhi_hom_inv {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    (A B : C.Obj) : C.comp (normalPhiHom h A B) (normalPhiInv h A B) = C.id (D.star.tenObj A B) :=
  (normalPhiIso h A B).hom_inv

private theorem normalPhi_inv_hom {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    (A B : C.Obj) : C.comp (normalPhiInv h A B) (normalPhiHom h A B) = C.id (D.diam.tenObj A B) :=
  (normalPhiIso h A B).inv_hom

private def normalPsiHom {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    (A B : C.Obj) : C.Hom (D.diam.tenObj A B) (D.star.tenObj B A) :=
  C.comp
    (D.star.tenMap
      (eqToHom (by rw [← h.unit_eq, D.diam.unit_left_obj B]))
      (eqToHom (by rw [← h.unit_eq, D.diam.unit_right_obj A])))
    (C.comp (D.zeta D.star.unit A B D.star.unit)
      (D.diam.tenMap
        (eqToHom (D.star.unit_left_obj A).symm)
        (eqToHom (D.star.unit_right_obj B).symm)))

private def normalPsiInv {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    (A B : C.Obj) : C.Hom (D.star.tenObj B A) (D.diam.tenObj A B) :=
  C.comp
    (D.diam.tenMap
      (eqToHom (D.star.unit_left_obj A))
      (eqToHom (D.star.unit_right_obj B)))
    (C.comp (h.zeta_inv D.star.unit A B D.star.unit)
      (D.star.tenMap
        (eqToHom (by rw [← h.unit_eq, D.diam.unit_left_obj B] : B = D.diam.tenObj D.star.unit B))
        (eqToHom (by rw [← h.unit_eq, D.diam.unit_right_obj A] : A = D.diam.tenObj A D.star.unit))))

private def normalPsiIso {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    (A B : C.Obj) : Iso (D.diam.tenObj A B) (D.star.tenObj B A) where
  hom := normalPsiHom h A B
  inv := normalPsiInv h A B
  hom_inv := by
    dsimp only [normalPsiHom, normalPsiInv]
    simp only [← C.comp_assoc]
    rw [C.comp_assoc (D.diam.tenMap _ _) (D.diam.tenMap _ _), ← D.diam.ten_comp,
        eqToHom_symm_comp, eqToHom_symm_comp, D.diam.ten_id, C.id_comp,
        C.comp_assoc (D.zeta _ _ _ _) (h.zeta_inv _ _ _ _), h.zeta_hom_inv, C.id_comp,
        ← D.star.ten_comp, eqToHom_trans, eqToHom_trans, eqToHom_self, eqToHom_self, D.star.ten_id]
  inv_hom := by
    dsimp only [normalPsiHom, normalPsiInv]
    simp only [← C.comp_assoc]
    rw [C.comp_assoc (D.star.tenMap _ _) (D.star.tenMap _ _), ← D.star.ten_comp,
        eqToHom_trans, eqToHom_trans, eqToHom_self, eqToHom_self, D.star.ten_id, C.id_comp,
        C.comp_assoc (h.zeta_inv _ _ _ _) (D.zeta _ _ _ _), h.zeta_inv_hom, C.id_comp,
        ← D.diam.ten_comp, eqToHom_comp_symm, eqToHom_comp_symm, D.diam.ten_id]

private theorem normal_zeta_star_left {C : SmallCat} {D : DuoidalStr C}
    (h : IsNormalInvertible D) (A B : C.Obj) :
    D.zeta D.star.unit A D.star.unit B =
    C.comp (eqToHom (by rw [← h.unit_eq, D.diam.unit_left_obj D.diam.unit, h.unit_eq, D.star.unit_left_obj]))
      (D.diam.tenMap (eqToHom (D.star.unit_left_obj A)) (eqToHom (D.star.unit_left_obj B))) := by
  have hz := D.zeta_unit_star_left A B
  rw [h.muJ_id] at hz
  have ht : D.star.tenMap (eqToHom (by rw [← h.unit_eq, D.diam.unit_left_obj D.diam.unit, h.unit_eq] :
      D.diam.tenObj D.star.unit D.star.unit = D.star.unit)) (C.id (D.diam.tenObj A B)) =
      eqToHom (congrArg2 D.star.tenObj
        (by rw [← h.unit_eq, D.diam.unit_left_obj D.diam.unit, h.unit_eq] :
          D.diam.tenObj D.star.unit D.star.unit = D.star.unit) rfl) :=
    eqToHom_tenMap D.star _ rfl
  rw [ht, C.comp_assoc, eqToHom_trans] at hz
  exact eqToHom_move_left _ hz

private theorem normal_zeta_star_right {C : SmallCat} {D : DuoidalStr C}
    (h : IsNormalInvertible D) (A B : C.Obj) :
    D.zeta A D.star.unit B D.star.unit =
    C.comp (eqToHom (by rw [← h.unit_eq, D.diam.unit_right_obj D.diam.unit, h.unit_eq, D.star.unit_right_obj]))
      (D.diam.tenMap (eqToHom (D.star.unit_right_obj A)) (eqToHom (D.star.unit_right_obj B))) := by
  have hz := D.zeta_unit_star_right A B
  rw [h.muJ_id] at hz
  have ht : D.star.tenMap (C.id (D.diam.tenObj A B))
      (eqToHom (by rw [← h.unit_eq, D.diam.unit_right_obj D.diam.unit, h.unit_eq] :
        D.diam.tenObj D.star.unit D.star.unit = D.star.unit)) =
      eqToHom (congrArg2 D.star.tenObj rfl
        (by rw [← h.unit_eq, D.diam.unit_right_obj D.diam.unit, h.unit_eq] :
          D.diam.tenObj D.star.unit D.star.unit = D.star.unit)) :=
    eqToHom_tenMap D.star rfl _
  rw [ht, C.comp_assoc, eqToHom_trans] at hz
  exact eqToHom_move_left _ hz

private theorem normal_unit_right_nat {C : SmallCat} (M : StrictMonStr C)
    {U : C.Obj} (hU : M.unit = U) {A A' : C.Obj} (f : C.Hom A A') :
    C.comp f (eqToHom (by rw [← hU, M.unit_right_obj A] : M.tenObj A U = A)) =
    C.comp (eqToHom (by rw [← hU, M.unit_right_obj A'] : M.tenObj A' U = A'))
      (M.tenMap f (C.id U)) := by
  cases hU; exact (M.unit_right_map f).symm

private theorem normal_unit_left_nat {C : SmallCat} (M : StrictMonStr C)
    {U : C.Obj} (hU : M.unit = U) {B B' : C.Obj} (g : C.Hom B B') :
    C.comp g (eqToHom (by rw [← hU, M.unit_left_obj B] : M.tenObj U B = B)) =
    C.comp (eqToHom (by rw [← hU, M.unit_left_obj B'] : M.tenObj U B' = B'))
      (M.tenMap (C.id U) g) := by
  cases hU; exact (M.unit_left_map g).symm

private theorem normal_phi_nat {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    {A B A' B' : C.Obj} (f : C.Hom A A') (g : C.Hom B B') :
    C.comp (D.star.tenMap f g) (normalPhiHom h A B) =
    C.comp (normalPhiHom h A' B') (D.diam.tenMap f g) := by
  dsimp only [normalPhiHom]
  have hn := D.zeta_nat f (C.id D.star.unit) (C.id D.star.unit) g
  rw [C.comp_assoc, ← D.star.ten_comp]
  have h1 := normal_unit_right_nat D.diam h.unit_eq f
  have h2 := normal_unit_left_nat D.diam h.unit_eq g
  rw [h1, h2, D.star.ten_comp, ← C.comp_assoc, C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), hn,
      ← C.comp_assoc, ← D.diam.ten_comp]
  have h3 : C.comp (D.star.tenMap f (C.id D.star.unit)) (eqToHom (D.star.unit_right_obj A).symm) =
      C.comp (eqToHom (D.star.unit_right_obj A').symm) f := by
    have hu := D.star.unit_right_map f
    apply eqToHom_comp_cancel_left (D.star.unit_right_obj A')
    rw [C.comp_assoc, hu, ← C.comp_assoc, eqToHom_comp_symm, C.comp_id,
        C.comp_assoc, eqToHom_comp_symm, C.id_comp]
  have h4 : C.comp (D.star.tenMap (C.id D.star.unit) g) (eqToHom (D.star.unit_left_obj B).symm) =
      C.comp (eqToHom (D.star.unit_left_obj B').symm) g := by
    have hu := D.star.unit_left_map g
    apply eqToHom_comp_cancel_left (D.star.unit_left_obj B')
    rw [C.comp_assoc, hu, ← C.comp_assoc, eqToHom_comp_symm, C.comp_id,
        C.comp_assoc, eqToHom_comp_symm, C.id_comp]
  rw [h3, h4, D.diam.ten_comp]; simp only [C.comp_assoc]

private theorem normal_psi_nat {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    {A B A' B' : C.Obj} (f : C.Hom A A') (g : C.Hom B B') :
    C.comp (D.star.tenMap g f) (normalPsiHom h A B) =
    C.comp (normalPsiHom h A' B') (D.diam.tenMap f g) := by
  dsimp only [normalPsiHom]
  have hn := D.zeta_nat (C.id D.star.unit) f g (C.id D.star.unit)
  rw [C.comp_assoc, ← D.star.ten_comp]
  have h1 := normal_unit_left_nat D.diam h.unit_eq g
  have h2 := normal_unit_right_nat D.diam h.unit_eq f
  rw [h1, h2, D.star.ten_comp, ← C.comp_assoc, C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), hn,
      ← C.comp_assoc, ← D.diam.ten_comp]
  have h3 : C.comp (D.star.tenMap (C.id D.star.unit) f) (eqToHom (D.star.unit_left_obj A).symm) =
      C.comp (eqToHom (D.star.unit_left_obj A').symm) f := by
    have hu := D.star.unit_left_map f
    apply eqToHom_comp_cancel_left (D.star.unit_left_obj A')
    rw [C.comp_assoc, hu, ← C.comp_assoc, eqToHom_comp_symm, C.comp_id,
        C.comp_assoc, eqToHom_comp_symm, C.id_comp]
  have h4 : C.comp (D.star.tenMap g (C.id D.star.unit)) (eqToHom (D.star.unit_right_obj B).symm) =
      C.comp (eqToHom (D.star.unit_right_obj B').symm) g := by
    have hu := D.star.unit_right_map g
    apply eqToHom_comp_cancel_left (D.star.unit_right_obj B')
    rw [C.comp_assoc, hu, ← C.comp_assoc, eqToHom_comp_symm, C.comp_id,
        C.comp_assoc, eqToHom_comp_symm, C.id_comp]
  rw [h3, h4, D.diam.ten_comp]; simp only [C.comp_assoc]

private def normalBraidIso {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    (A B : C.Obj) : Iso (D.diam.tenObj A B) (D.diam.tenObj B A) where
  hom := C.comp (normalPhiInv h B A) (normalPsiHom h A B)
  inv := C.comp (normalPsiInv h A B) (normalPhiHom h B A)
  hom_inv := by
    rw [← C.comp_assoc, C.comp_assoc (normalPsiHom h A B)]
    change C.comp (normalPhiInv h B A) (C.comp (C.comp (normalPsiIso h A B).hom (normalPsiIso h A B).inv) (normalPhiHom h B A)) = _
    rw [(normalPsiIso h A B).hom_inv, C.id_comp]
    exact (normalPhiIso h B A).inv_hom
  inv_hom := by
    rw [← C.comp_assoc, C.comp_assoc (normalPhiHom h B A), normalPhi_hom_inv h B A, C.id_comp]
    exact (normalPsiIso h A B).inv_hom

private theorem normal_eq1 {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    (A B E : C.Obj) :
    C.comp (D.star.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)) (C.id (D.diam.tenObj B E)))
      (C.comp (D.zeta A B D.star.unit E)
        (D.diam.tenMap (normalPhiHom h A B) (eqToHom (D.star.unit_left_obj E).symm))) =
    C.comp (normalPhiHom h A (D.diam.tenObj B E)) (eqToHom (D.diam.assoc_obj A B E)) := by
  have hz := D.zeta_assoc_diam A D.star.unit D.star.unit B D.star.unit E
  rw [normal_zeta_star_left h B E] at hz
  have hStep := congrArg (fun u =>
    C.comp
      (D.star.tenMap
        (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
        (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
      (C.comp u
        (D.diam.tenMap
          (D.diam.tenMap (eqToHom (D.star.unit_right_obj A).symm) (eqToHom (D.star.unit_left_obj B).symm))
          (eqToHom (D.star.unit_left_obj E).symm)))) hz
  have hLHS :
      C.comp
        (D.star.tenMap
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp
          (C.comp (D.star.tenMap (eqToHom (D.diam.assoc_obj A D.star.unit D.star.unit))
              (eqToHom (D.diam.assoc_obj D.star.unit B E)))
            (C.comp (D.zeta (D.diam.tenObj A D.star.unit) (D.diam.tenObj D.star.unit B) D.star.unit E)
              (D.diam.tenMap (D.zeta A D.star.unit D.star.unit B) (C.id (D.star.tenObj D.star.unit E)))))
          (D.diam.tenMap
            (D.diam.tenMap (eqToHom (D.star.unit_right_obj A).symm) (eqToHom (D.star.unit_left_obj B).symm))
            (eqToHom (D.star.unit_left_obj E).symm))) =
      C.comp (D.star.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)) (C.id (D.diam.tenObj B E)))
        (C.comp (D.zeta A B D.star.unit E)
          (D.diam.tenMap (normalPhiHom h A B) (eqToHom (D.star.unit_left_obj E).symm))) := by
    have hn := D.zeta_nat
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A D.star.unit = A))
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit B = B))
      (C.id D.star.unit) (C.id E)
    dsimp only [normalPhiHom]
    rw [C.comp_assoc, C.comp_assoc, ← D.star.ten_comp, eqToHom_trans, eqToHom_trans]
    have hl1 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A D.star.unit = A))
        (D.diam.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A D.star.unit = A)) (C.id D.star.unit)) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj (D.diam.tenObj A D.star.unit) D.star.unit = A) := by
      rw [← eqToHom_rfl, eqToHom_tenMap, eqToHom_trans]
    have hl2 : C.comp (C.id (D.diam.tenObj B E))
        (D.diam.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit B = B)) (C.id E)) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj (D.diam.tenObj D.star.unit B) E = D.diam.tenObj B E) := by
      rw [C.id_comp, ← eqToHom_rfl, eqToHom_tenMap]
    rw [← hl1, ← hl2, D.star.ten_comp, ← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), hn,
        ← C.comp_assoc, ← C.comp_assoc, ← D.diam.ten_comp, ← D.diam.ten_comp,
        D.star.ten_id, C.id_comp, C.id_comp]
  have hRHS :
      C.comp
        (D.star.tenMap
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp
          (C.comp (D.zeta A D.star.unit (D.diam.tenObj D.star.unit D.star.unit) (D.diam.tenObj B E))
            (C.comp (D.diam.tenMap (C.id (D.star.tenObj A D.star.unit))
                (C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
                  (D.diam.tenMap (eqToHom (D.star.unit_left_obj B)) (eqToHom (D.star.unit_left_obj E)))))
              (eqToHom (D.diam.assoc_obj (D.star.tenObj A D.star.unit) (D.star.tenObj D.star.unit B) (D.star.tenObj D.star.unit E)))))
          (D.diam.tenMap
            (D.diam.tenMap (eqToHom (D.star.unit_right_obj A).symm) (eqToHom (D.star.unit_left_obj B).symm))
            (eqToHom (D.star.unit_left_obj E).symm))) =
      C.comp (normalPhiHom h A (D.diam.tenObj B E)) (eqToHom (D.diam.assoc_obj A B E)) := by
    have hn := D.zeta_nat (C.id A) (C.id D.star.unit)
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit D.star.unit = D.star.unit))
      (C.id (D.diam.tenObj B E))
    dsimp only [normalPhiHom]
    have hr1 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A D.star.unit = A))
        (D.diam.tenMap (C.id A) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit D.star.unit = D.star.unit))) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A (D.diam.tenObj D.star.unit D.star.unit) = A) := by
      rw [← eqToHom_rfl A, eqToHom_tenMap, eqToHom_trans]
    have hr2 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit (D.diam.tenObj B E) = D.diam.tenObj B E))
        (D.diam.tenMap (C.id D.star.unit) (C.id (D.diam.tenObj B E))) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit (D.diam.tenObj B E) = D.diam.tenObj B E) := by
      rw [D.diam.ten_id, C.comp_id]
    rw [← hr1, ← hr2, D.star.ten_comp, ← C.comp_assoc, C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), hn]
    rw [← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc (D.star.tenMap _ _), ← C.comp_assoc (D.zeta _ _ _ _)]
    congr 1
    · congr 1
      rw [D.diam.ten_id, C.comp_id]
    · congr 1
      rw [D.star.ten_id, ← eqToHom_rfl (D.star.tenObj A D.star.unit), ← eqToHom_rfl (D.diam.tenObj B E),
          eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap,
          eqToHom_tenMap, eqToHom_tenMap, eqToHom_trans, eqToHom_tenMap,
          eqToHom_trans, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  rw [hLHS, hRHS] at hStep
  exact hStep

private theorem normal_eq2 {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    (A B E : C.Obj) :
    C.comp (D.star.tenMap (C.id (D.diam.tenObj A B)) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
      (C.comp (D.zeta A D.star.unit B E)
        (D.diam.tenMap (eqToHom (D.star.unit_right_obj A).symm) (normalPhiHom h B E))) =
    C.comp (normalPhiHom h (D.diam.tenObj A B) E) (eqToHom (D.diam.assoc_obj A B E).symm) := by
  have hz := D.zeta_assoc_diam A D.star.unit B D.star.unit D.star.unit E
  rw [normal_zeta_star_right h A B] at hz
  have hStep := congrArg (fun u =>
    C.comp
      (D.star.tenMap
        (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
        (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
      (C.comp u
        (C.comp
          (D.diam.tenMap
            (D.diam.tenMap (eqToHom (D.star.unit_right_obj A).symm) (eqToHom (D.star.unit_right_obj B).symm))
            (eqToHom (D.star.unit_left_obj E).symm))
          (eqToHom (D.diam.assoc_obj A B E).symm)))) hz
  have hLHS :
      C.comp
        (D.star.tenMap
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp
          (C.comp (D.star.tenMap (eqToHom (D.diam.assoc_obj A B D.star.unit))
              (eqToHom (D.diam.assoc_obj D.star.unit D.star.unit E)))
            (C.comp (D.zeta (D.diam.tenObj A B) (D.diam.tenObj D.star.unit D.star.unit) D.star.unit E)
              (D.diam.tenMap
                (C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
                  (D.diam.tenMap (eqToHom (D.star.unit_right_obj A)) (eqToHom (D.star.unit_right_obj B))))
                (C.id (D.star.tenObj D.star.unit E)))))
          (C.comp
            (D.diam.tenMap
              (D.diam.tenMap (eqToHom (D.star.unit_right_obj A).symm) (eqToHom (D.star.unit_right_obj B).symm))
              (eqToHom (D.star.unit_left_obj E).symm))
            (eqToHom (D.diam.assoc_obj A B E).symm))) =
      C.comp (normalPhiHom h (D.diam.tenObj A B) E) (eqToHom (D.diam.assoc_obj A B E).symm) := by
    have hn := D.zeta_nat (C.id (D.diam.tenObj A B))
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit D.star.unit = D.star.unit))
      (C.id D.star.unit) (C.id E)
    dsimp only [normalPhiHom]
    rw [C.comp_assoc, C.comp_assoc (D.star.tenMap _ _), ← D.star.ten_comp, eqToHom_trans, eqToHom_trans]
    have hl1 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
        (D.diam.tenMap (C.id (D.diam.tenObj A B)) (C.id D.star.unit)) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl) := by
      rw [D.diam.ten_id, C.comp_id]
    have hl2 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit E = E))
        (D.diam.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit D.star.unit = D.star.unit)) (C.id E)) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj (D.diam.tenObj D.star.unit D.star.unit) E = E) := by
      rw [← eqToHom_rfl, eqToHom_tenMap, eqToHom_trans]
    rw [← hl1, ← hl2, D.star.ten_comp, ← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), hn]
    rw [← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc]
    rw [← C.comp_assoc (D.zeta _ _ _ _)]; congr 1
    · congr 1
      rw [D.diam.ten_id, C.comp_id]
    · congr 1
      rw [D.star.ten_id, ← eqToHom_rfl (D.diam.tenObj A B), ← eqToHom_rfl (D.star.tenObj D.star.unit E),
          eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap,
          eqToHom_tenMap, eqToHom_tenMap, eqToHom_trans, eqToHom_tenMap,
          eqToHom_trans, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  have hRHS :
      C.comp
        (D.star.tenMap
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp
          (C.comp (D.zeta A D.star.unit (D.diam.tenObj B D.star.unit) (D.diam.tenObj D.star.unit E))
            (C.comp (D.diam.tenMap (C.id (D.star.tenObj A D.star.unit)) (D.zeta B D.star.unit D.star.unit E))
              (eqToHom (D.diam.assoc_obj (D.star.tenObj A D.star.unit) (D.star.tenObj B D.star.unit) (D.star.tenObj D.star.unit E)))))
          (C.comp
            (D.diam.tenMap
              (D.diam.tenMap (eqToHom (D.star.unit_right_obj A).symm) (eqToHom (D.star.unit_right_obj B).symm))
              (eqToHom (D.star.unit_left_obj E).symm))
            (eqToHom (D.diam.assoc_obj A B E).symm))) =
      C.comp (D.star.tenMap (C.id (D.diam.tenObj A B)) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp (D.zeta A D.star.unit B E)
          (D.diam.tenMap (eqToHom (D.star.unit_right_obj A).symm) (normalPhiHom h B E))) := by
    have hn := D.zeta_nat (C.id A) (C.id D.star.unit)
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj B D.star.unit = B))
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit E = E))
    dsimp only [normalPhiHom]
    have hr1 : C.comp (C.id (D.diam.tenObj A B))
        (D.diam.tenMap (C.id A) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj B D.star.unit = B))) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A (D.diam.tenObj B D.star.unit) = D.diam.tenObj A B) := by
      rw [C.id_comp, ← eqToHom_rfl A, eqToHom_tenMap]
    have hr2 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit E = E))
        (D.diam.tenMap (C.id D.star.unit) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit E = E))) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit (D.diam.tenObj D.star.unit E) = E) := by
      rw [← eqToHom_rfl D.star.unit, eqToHom_tenMap, eqToHom_trans]
    rw [← hr1, ← hr2, D.star.ten_comp, ← C.comp_assoc, C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), hn,
        ← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc]
    congr 1; congr 1
    rw [D.star.ten_id]
    have hmid : C.comp (D.diam.tenMap (C.id (D.star.tenObj A D.star.unit)) (D.zeta B D.star.unit D.star.unit E))
        (C.comp (eqToHom (D.diam.assoc_obj (D.star.tenObj A D.star.unit) (D.star.tenObj B D.star.unit) (D.star.tenObj D.star.unit E)))
          (C.comp
            (D.diam.tenMap
              (D.diam.tenMap (eqToHom (D.star.unit_right_obj A).symm) (eqToHom (D.star.unit_right_obj B).symm))
              (eqToHom (D.star.unit_left_obj E).symm))
            (eqToHom (D.diam.assoc_obj A B E).symm))) =
      C.comp (D.diam.tenMap (C.id (D.star.tenObj A D.star.unit)) (D.zeta B D.star.unit D.star.unit E))
        (D.diam.tenMap (eqToHom (D.star.unit_right_obj A).symm)
          (D.diam.tenMap (eqToHom (D.star.unit_right_obj B).symm) (eqToHom (D.star.unit_left_obj E).symm))) := by
      congr 1
      rw [eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap,
          eqToHom_trans, eqToHom_trans]
    rw [hmid, ← D.diam.ten_comp, C.id_comp, ← D.diam.ten_comp, C.id_comp]
  rw [hLHS, hRHS] at hStep
  exact hStep.symm

private theorem normal_eq3 {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    (A B E : C.Obj) :
    C.comp (D.star.tenMap (C.id (D.diam.tenObj B E)) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
      (C.comp (D.zeta B A E D.star.unit)
        (D.diam.tenMap (normalPsiHom h A B) (eqToHom (D.star.unit_right_obj E).symm))) =
    C.comp (normalPsiHom h A (D.diam.tenObj B E)) (eqToHom (D.diam.assoc_obj A B E)) := by
  have hz := D.zeta_assoc_diam D.star.unit A B D.star.unit E D.star.unit
  rw [normal_zeta_star_right h B E] at hz
  have hStep := congrArg (fun u =>
    C.comp
      (D.star.tenMap
        (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
        (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
      (C.comp u
        (D.diam.tenMap
          (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (eqToHom (D.star.unit_right_obj B).symm))
          (eqToHom (D.star.unit_right_obj E).symm)))) hz
  have hLHS :
      C.comp
        (D.star.tenMap
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp
          (C.comp (D.star.tenMap (eqToHom (D.diam.assoc_obj D.star.unit B E))
              (eqToHom (D.diam.assoc_obj A D.star.unit D.star.unit)))
            (C.comp (D.zeta (D.diam.tenObj D.star.unit B) (D.diam.tenObj A D.star.unit) E D.star.unit)
              (D.diam.tenMap (D.zeta D.star.unit A B D.star.unit) (C.id (D.star.tenObj E D.star.unit)))))
          (D.diam.tenMap
            (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (eqToHom (D.star.unit_right_obj B).symm))
            (eqToHom (D.star.unit_right_obj E).symm))) =
      C.comp (D.star.tenMap (C.id (D.diam.tenObj B E)) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp (D.zeta B A E D.star.unit)
          (D.diam.tenMap (normalPsiHom h A B) (eqToHom (D.star.unit_right_obj E).symm))) := by
    have hn := D.zeta_nat
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit B = B))
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A D.star.unit = A))
      (C.id E) (C.id D.star.unit)
    dsimp only [normalPsiHom]
    rw [C.comp_assoc, C.comp_assoc, ← D.star.ten_comp, eqToHom_trans, eqToHom_trans]
    have hl1 : C.comp (C.id (D.diam.tenObj B E))
        (D.diam.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit B = B)) (C.id E)) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj (D.diam.tenObj D.star.unit B) E = D.diam.tenObj B E) := by
      rw [C.id_comp, ← eqToHom_rfl, eqToHom_tenMap]
    have hl2 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A D.star.unit = A))
        (D.diam.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A D.star.unit = A)) (C.id D.star.unit)) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj (D.diam.tenObj A D.star.unit) D.star.unit = A) := by
      rw [← eqToHom_rfl, eqToHom_tenMap, eqToHom_trans]
    rw [← hl1, ← hl2, D.star.ten_comp, ← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), hn,
        ← C.comp_assoc, ← C.comp_assoc, ← D.diam.ten_comp, ← D.diam.ten_comp,
        D.star.ten_id, C.id_comp, C.id_comp]
  have hRHS :
      C.comp
        (D.star.tenMap
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp
          (C.comp (D.zeta D.star.unit A (D.diam.tenObj B E) (D.diam.tenObj D.star.unit D.star.unit))
            (C.comp (D.diam.tenMap (C.id (D.star.tenObj D.star.unit A))
                (C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
                  (D.diam.tenMap (eqToHom (D.star.unit_right_obj B)) (eqToHom (D.star.unit_right_obj E)))))
              (eqToHom (D.diam.assoc_obj (D.star.tenObj D.star.unit A) (D.star.tenObj B D.star.unit) (D.star.tenObj E D.star.unit)))))
          (D.diam.tenMap
            (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (eqToHom (D.star.unit_right_obj B).symm))
            (eqToHom (D.star.unit_right_obj E).symm))) =
      C.comp (normalPsiHom h A (D.diam.tenObj B E)) (eqToHom (D.diam.assoc_obj A B E)) := by
    have hn := D.zeta_nat (C.id D.star.unit) (C.id A) (C.id (D.diam.tenObj B E))
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit D.star.unit = D.star.unit))
    dsimp only [normalPsiHom]
    have hr1 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit (D.diam.tenObj B E) = D.diam.tenObj B E))
        (D.diam.tenMap (C.id D.star.unit) (C.id (D.diam.tenObj B E))) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit (D.diam.tenObj B E) = D.diam.tenObj B E) := by
      rw [D.diam.ten_id, C.comp_id]
    have hr2 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A D.star.unit = A))
        (D.diam.tenMap (C.id A) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit D.star.unit = D.star.unit))) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A (D.diam.tenObj D.star.unit D.star.unit) = A) := by
      rw [← eqToHom_rfl A, eqToHom_tenMap, eqToHom_trans]
    rw [← hr1, ← hr2, D.star.ten_comp, ← C.comp_assoc, C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), hn]
    rw [← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc (D.star.tenMap _ _), ← C.comp_assoc (D.zeta _ _ _ _)]
    congr 1
    · congr 1
      rw [D.diam.ten_id, C.comp_id]
    · congr 1
      rw [D.star.ten_id, ← eqToHom_rfl (D.star.tenObj D.star.unit A), ← eqToHom_rfl (D.diam.tenObj B E),
          eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap,
          eqToHom_tenMap, eqToHom_tenMap, eqToHom_trans, eqToHom_tenMap,
          eqToHom_trans, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  rw [hLHS, hRHS] at hStep
  exact hStep

private theorem normal_eq4 {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    (B A E : C.Obj) :
    C.comp (D.star.tenMap (C.id (D.diam.tenObj B E)) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
      (C.comp (D.zeta B A E D.star.unit)
        (D.diam.tenMap (normalPhiHom h B A) (eqToHom (D.star.unit_right_obj E).symm))) =
    C.comp (D.star.tenMap (C.id (D.diam.tenObj B E)) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
      (C.comp (D.zeta B D.star.unit E A)
        (C.comp (D.diam.tenMap (eqToHom (D.star.unit_right_obj B).symm) (normalPsiHom h A E))
          (eqToHom (D.diam.assoc_obj B A E)))) := by
  have hz := D.zeta_assoc_diam B D.star.unit D.star.unit A E D.star.unit
  have hStep := congrArg (fun u =>
    C.comp
      (D.star.tenMap
        (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
        (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
      (C.comp u
        (D.diam.tenMap
          (D.diam.tenMap (eqToHom (D.star.unit_right_obj B).symm) (eqToHom (D.star.unit_left_obj A).symm))
          (eqToHom (D.star.unit_right_obj E).symm)))) hz
  have hLHS :
      C.comp
        (D.star.tenMap
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp
          (C.comp (D.star.tenMap (eqToHom (D.diam.assoc_obj B D.star.unit E))
              (eqToHom (D.diam.assoc_obj D.star.unit A D.star.unit)))
            (C.comp (D.zeta (D.diam.tenObj B D.star.unit) (D.diam.tenObj D.star.unit A) E D.star.unit)
              (D.diam.tenMap (D.zeta B D.star.unit D.star.unit A) (C.id (D.star.tenObj E D.star.unit)))))
          (D.diam.tenMap
            (D.diam.tenMap (eqToHom (D.star.unit_right_obj B).symm) (eqToHom (D.star.unit_left_obj A).symm))
            (eqToHom (D.star.unit_right_obj E).symm))) =
      C.comp (D.star.tenMap (C.id (D.diam.tenObj B E)) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp (D.zeta B A E D.star.unit)
          (D.diam.tenMap (normalPhiHom h B A) (eqToHom (D.star.unit_right_obj E).symm))) := by
    have hn := D.zeta_nat
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj B D.star.unit = B))
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit A = A))
      (C.id E) (C.id D.star.unit)
    dsimp only [normalPhiHom]
    rw [C.comp_assoc, C.comp_assoc, ← D.star.ten_comp, eqToHom_trans, eqToHom_trans]
    have hl1 : C.comp (C.id (D.diam.tenObj B E))
        (D.diam.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj B D.star.unit = B)) (C.id E)) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj (D.diam.tenObj B D.star.unit) E = D.diam.tenObj B E) := by
      rw [C.id_comp, ← eqToHom_rfl, eqToHom_tenMap]
    have hl2 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A D.star.unit = A))
        (D.diam.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit A = A)) (C.id D.star.unit)) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj (D.diam.tenObj D.star.unit A) D.star.unit = A) := by
      rw [← eqToHom_rfl, eqToHom_tenMap, eqToHom_trans]
    rw [← hl1, ← hl2, D.star.ten_comp, ← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), hn,
        ← C.comp_assoc, ← C.comp_assoc, ← D.diam.ten_comp, ← D.diam.ten_comp,
        D.star.ten_id, C.id_comp, C.id_comp]
  have hRHS :
      C.comp
        (D.star.tenMap
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp
          (C.comp (D.zeta B D.star.unit (D.diam.tenObj D.star.unit E) (D.diam.tenObj A D.star.unit))
            (C.comp (D.diam.tenMap (C.id (D.star.tenObj B D.star.unit)) (D.zeta D.star.unit A E D.star.unit))
              (eqToHom (D.diam.assoc_obj (D.star.tenObj B D.star.unit) (D.star.tenObj D.star.unit A) (D.star.tenObj E D.star.unit)))))
          (D.diam.tenMap
            (D.diam.tenMap (eqToHom (D.star.unit_right_obj B).symm) (eqToHom (D.star.unit_left_obj A).symm))
            (eqToHom (D.star.unit_right_obj E).symm))) =
      C.comp (D.star.tenMap (C.id (D.diam.tenObj B E)) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp (D.zeta B D.star.unit E A)
          (C.comp (D.diam.tenMap (eqToHom (D.star.unit_right_obj B).symm) (normalPsiHom h A E))
            (eqToHom (D.diam.assoc_obj B A E)))) := by
    have hn := D.zeta_nat (C.id B) (C.id D.star.unit)
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit E = E))
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A D.star.unit = A))
    dsimp only [normalPsiHom]
    have hr1 : C.comp (C.id (D.diam.tenObj B E))
        (D.diam.tenMap (C.id B) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit E = E))) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj B (D.diam.tenObj D.star.unit E) = D.diam.tenObj B E) := by
      rw [C.id_comp, ← eqToHom_rfl B, eqToHom_tenMap]
    have hr2 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit A = A))
        (D.diam.tenMap (C.id D.star.unit) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A D.star.unit = A))) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit (D.diam.tenObj A D.star.unit) = A) := by
      rw [← eqToHom_rfl D.star.unit, eqToHom_tenMap, eqToHom_trans]
    rw [← hr1, ← hr2, D.star.ten_comp, ← C.comp_assoc, C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), hn,
        ← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc]
    congr 1; congr 1
    rw [D.star.ten_id]
    have hmid : C.comp (D.diam.tenMap (C.id (D.star.tenObj B D.star.unit)) (D.zeta D.star.unit A E D.star.unit))
        (C.comp (eqToHom (D.diam.assoc_obj (D.star.tenObj B D.star.unit) (D.star.tenObj D.star.unit A) (D.star.tenObj E D.star.unit)))
          (D.diam.tenMap
            (D.diam.tenMap (eqToHom (D.star.unit_right_obj B).symm) (eqToHom (D.star.unit_left_obj A).symm))
            (eqToHom (D.star.unit_right_obj E).symm))) =
      C.comp (D.diam.tenMap (C.id (D.star.tenObj B D.star.unit)) (D.zeta D.star.unit A E D.star.unit))
        (C.comp (D.diam.tenMap (eqToHom (D.star.unit_right_obj B).symm)
            (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (eqToHom (D.star.unit_right_obj E).symm)))
          (eqToHom (D.diam.assoc_obj B A E))) := by
      congr 1
      rw [eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap,
          eqToHom_trans, eqToHom_trans]
    rw [hmid, C.comp_assoc (D.diam.tenMap (C.id _) (D.zeta _ _ _ _)), ← D.diam.ten_comp, C.id_comp, C.comp_assoc (D.diam.tenMap (C.id _) _), ← D.diam.ten_comp, C.id_comp]
  rw [hLHS, hRHS] at hStep
  exact hStep

private theorem normal_eq5 {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    (A B E : C.Obj) :
    C.comp (D.star.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)) (C.id (D.diam.tenObj A B)))
      (C.comp (D.zeta D.star.unit A E B)
        (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (normalPsiHom h B E))) =
    C.comp (normalPsiHom h (D.diam.tenObj A B) E) (eqToHom (D.diam.assoc_obj A B E).symm) := by
  have hz := D.zeta_assoc_diam D.star.unit A D.star.unit B E D.star.unit
  rw [normal_zeta_star_left h A B] at hz
  have hStep := congrArg (fun u =>
    C.comp
      (D.star.tenMap
        (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
        (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
      (C.comp u
        (C.comp
          (D.diam.tenMap
            (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (eqToHom (D.star.unit_left_obj B).symm))
            (eqToHom (D.star.unit_right_obj E).symm))
          (eqToHom (D.diam.assoc_obj A B E).symm)))) hz
  have hLHS :
      C.comp
        (D.star.tenMap
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp
          (C.comp (D.star.tenMap (eqToHom (D.diam.assoc_obj D.star.unit D.star.unit E))
              (eqToHom (D.diam.assoc_obj A B D.star.unit)))
            (C.comp (D.zeta (D.diam.tenObj D.star.unit D.star.unit) (D.diam.tenObj A B) E D.star.unit)
              (D.diam.tenMap
                (C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
                  (D.diam.tenMap (eqToHom (D.star.unit_left_obj A)) (eqToHom (D.star.unit_left_obj B))))
                (C.id (D.star.tenObj E D.star.unit)))))
          (C.comp
            (D.diam.tenMap
              (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (eqToHom (D.star.unit_left_obj B).symm))
              (eqToHom (D.star.unit_right_obj E).symm))
            (eqToHom (D.diam.assoc_obj A B E).symm))) =
      C.comp (normalPsiHom h (D.diam.tenObj A B) E) (eqToHom (D.diam.assoc_obj A B E).symm) := by
    have hn := D.zeta_nat
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit D.star.unit = D.star.unit))
      (C.id (D.diam.tenObj A B)) (C.id E) (C.id D.star.unit)
    dsimp only [normalPsiHom]
    rw [C.comp_assoc, C.comp_assoc (D.star.tenMap _ _), ← D.star.ten_comp, eqToHom_trans, eqToHom_trans]
    have hl1 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit E = E))
        (D.diam.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit D.star.unit = D.star.unit)) (C.id E)) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj (D.diam.tenObj D.star.unit D.star.unit) E = E) := by
      rw [← eqToHom_rfl, eqToHom_tenMap, eqToHom_trans]
    have hl2 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
        (D.diam.tenMap (C.id (D.diam.tenObj A B)) (C.id D.star.unit)) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl) := by
      rw [D.diam.ten_id, C.comp_id]
    rw [← hl1, ← hl2, D.star.ten_comp, ← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), hn]
    rw [← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc]
    rw [← C.comp_assoc (D.zeta _ _ _ _)]; congr 1
    · congr 1
      rw [D.diam.ten_id, C.comp_id]
    · congr 1
      rw [D.star.ten_id, ← eqToHom_rfl (D.diam.tenObj A B), ← eqToHom_rfl (D.star.tenObj E D.star.unit),
          eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap,
          eqToHom_tenMap, eqToHom_tenMap, eqToHom_trans, eqToHom_tenMap,
          eqToHom_trans, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  have hRHS :
      C.comp
        (D.star.tenMap
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp
          (C.comp (D.zeta D.star.unit A (D.diam.tenObj D.star.unit E) (D.diam.tenObj B D.star.unit))
            (C.comp (D.diam.tenMap (C.id (D.star.tenObj D.star.unit A)) (D.zeta D.star.unit B E D.star.unit))
              (eqToHom (D.diam.assoc_obj (D.star.tenObj D.star.unit A) (D.star.tenObj D.star.unit B) (D.star.tenObj E D.star.unit)))))
          (C.comp
            (D.diam.tenMap
              (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (eqToHom (D.star.unit_left_obj B).symm))
              (eqToHom (D.star.unit_right_obj E).symm))
            (eqToHom (D.diam.assoc_obj A B E).symm))) =
      C.comp (D.star.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)) (C.id (D.diam.tenObj A B)))
        (C.comp (D.zeta D.star.unit A E B)
          (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (normalPsiHom h B E))) := by
    have hn := D.zeta_nat (C.id D.star.unit) (C.id A)
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit E = E))
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj B D.star.unit = B))
    dsimp only [normalPsiHom]
    have hr1 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit E = E))
        (D.diam.tenMap (C.id D.star.unit) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit E = E))) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit (D.diam.tenObj D.star.unit E) = E) := by
      rw [← eqToHom_rfl D.star.unit, eqToHom_tenMap, eqToHom_trans]
    have hr2 : C.comp (C.id (D.diam.tenObj A B))
        (D.diam.tenMap (C.id A) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj B D.star.unit = B))) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A (D.diam.tenObj B D.star.unit) = D.diam.tenObj A B) := by
      rw [C.id_comp, ← eqToHom_rfl A, eqToHom_tenMap]
    rw [← hr1, ← hr2, D.star.ten_comp, ← C.comp_assoc, C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), hn,
        ← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc]
    congr 1; congr 1
    rw [D.star.ten_id]
    have hmid : C.comp (D.diam.tenMap (C.id (D.star.tenObj D.star.unit A)) (D.zeta D.star.unit B E D.star.unit))
        (C.comp (eqToHom (D.diam.assoc_obj (D.star.tenObj D.star.unit A) (D.star.tenObj D.star.unit B) (D.star.tenObj E D.star.unit)))
          (C.comp
            (D.diam.tenMap
              (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (eqToHom (D.star.unit_left_obj B).symm))
              (eqToHom (D.star.unit_right_obj E).symm))
            (eqToHom (D.diam.assoc_obj A B E).symm))) =
      C.comp (D.diam.tenMap (C.id (D.star.tenObj D.star.unit A)) (D.zeta D.star.unit B E D.star.unit))
        (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm)
          (D.diam.tenMap (eqToHom (D.star.unit_left_obj B).symm) (eqToHom (D.star.unit_right_obj E).symm))) := by
      congr 1
      rw [eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap,
          eqToHom_trans, eqToHom_trans]
    rw [hmid, ← D.diam.ten_comp, C.id_comp, ← D.diam.ten_comp, C.id_comp]
  rw [hLHS, hRHS] at hStep
  exact hStep.symm

private theorem normal_eq6 {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D)
    (A E B : C.Obj) :
    C.comp (D.star.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)) (C.id (D.diam.tenObj A B)))
      (C.comp (D.zeta E A D.star.unit B)
        (D.diam.tenMap (normalPsiHom h A E) (eqToHom (D.star.unit_left_obj B).symm))) =
    C.comp (D.star.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)) (C.id (D.diam.tenObj A B)))
      (C.comp (D.zeta D.star.unit A E B)
        (C.comp (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (normalPhiHom h E B))
          (eqToHom (D.diam.assoc_obj A E B)))) := by
  have hz := D.zeta_assoc_diam D.star.unit A E D.star.unit D.star.unit B
  have hStep := congrArg (fun u =>
    C.comp
      (D.star.tenMap
        (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
        (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
      (C.comp u
        (D.diam.tenMap
          (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (eqToHom (D.star.unit_right_obj E).symm))
          (eqToHom (D.star.unit_left_obj B).symm)))) hz
  have hLHS :
      C.comp
        (D.star.tenMap
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp
          (C.comp (D.star.tenMap (eqToHom (D.diam.assoc_obj D.star.unit E D.star.unit))
              (eqToHom (D.diam.assoc_obj A D.star.unit B)))
            (C.comp (D.zeta (D.diam.tenObj D.star.unit E) (D.diam.tenObj A D.star.unit) D.star.unit B)
              (D.diam.tenMap (D.zeta D.star.unit A E D.star.unit) (C.id (D.star.tenObj D.star.unit B)))))
          (D.diam.tenMap
            (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (eqToHom (D.star.unit_right_obj E).symm))
            (eqToHom (D.star.unit_left_obj B).symm))) =
      C.comp (D.star.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)) (C.id (D.diam.tenObj A B)))
        (C.comp (D.zeta E A D.star.unit B)
          (D.diam.tenMap (normalPsiHom h A E) (eqToHom (D.star.unit_left_obj B).symm))) := by
    have hn := D.zeta_nat
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit E = E))
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A D.star.unit = A))
      (C.id D.star.unit) (C.id B)
    dsimp only [normalPsiHom]
    rw [C.comp_assoc, C.comp_assoc, ← D.star.ten_comp, eqToHom_trans, eqToHom_trans]
    have hl1 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj E D.star.unit = E))
        (D.diam.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit E = E)) (C.id D.star.unit)) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj (D.diam.tenObj D.star.unit E) D.star.unit = E) := by
      rw [← eqToHom_rfl, eqToHom_tenMap, eqToHom_trans]
    have hl2 : C.comp (C.id (D.diam.tenObj A B))
        (D.diam.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A D.star.unit = A)) (C.id B)) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj (D.diam.tenObj A D.star.unit) B = D.diam.tenObj A B) := by
      rw [C.id_comp, ← eqToHom_rfl, eqToHom_tenMap]
    rw [← hl1, ← hl2, D.star.ten_comp, ← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), hn,
        ← C.comp_assoc, ← C.comp_assoc, ← D.diam.ten_comp, ← D.diam.ten_comp,
        D.star.ten_id, C.id_comp, C.id_comp]
  have hRHS :
      C.comp
        (D.star.tenMap
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl))
          (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)))
        (C.comp
          (C.comp (D.zeta D.star.unit A (D.diam.tenObj E D.star.unit) (D.diam.tenObj D.star.unit B))
            (C.comp (D.diam.tenMap (C.id (D.star.tenObj D.star.unit A)) (D.zeta E D.star.unit D.star.unit B))
              (eqToHom (D.diam.assoc_obj (D.star.tenObj D.star.unit A) (D.star.tenObj E D.star.unit) (D.star.tenObj D.star.unit B)))))
          (D.diam.tenMap
            (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (eqToHom (D.star.unit_right_obj E).symm))
            (eqToHom (D.star.unit_left_obj B).symm))) =
      C.comp (D.star.tenMap (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl)) (C.id (D.diam.tenObj A B)))
        (C.comp (D.zeta D.star.unit A E B)
          (C.comp (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (normalPhiHom h E B))
            (eqToHom (D.diam.assoc_obj A E B)))) := by
    have hn := D.zeta_nat (C.id D.star.unit) (C.id A)
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj E D.star.unit = E))
      (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit B = B))
    dsimp only [normalPhiHom]
    have hr1 : C.comp (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit E = E))
        (D.diam.tenMap (C.id D.star.unit) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj E D.star.unit = E))) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit (D.diam.tenObj E D.star.unit) = E) := by
      rw [← eqToHom_rfl D.star.unit, eqToHom_tenMap, eqToHom_trans]
    have hr2 : C.comp (C.id (D.diam.tenObj A B))
        (D.diam.tenMap (C.id A) (eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj D.star.unit B = B))) =
        eqToHom (by (repeat (first | rewrite [norm_diam_unit_left h] | rewrite [norm_diam_unit_right h] | rewrite [D.star.unit_left_obj] | rewrite [D.star.unit_right_obj] | rewrite [D.diam.assoc_obj] | rewrite [D.star.assoc_obj])); rfl : D.diam.tenObj A (D.diam.tenObj D.star.unit B) = D.diam.tenObj A B) := by
      rw [C.id_comp, ← eqToHom_rfl A, eqToHom_tenMap]
    rw [← hr1, ← hr2, D.star.ten_comp, ← C.comp_assoc, C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), C.comp_assoc (D.star.tenMap (D.diam.tenMap _ _) (D.diam.tenMap _ _)), hn,
        ← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc]
    congr 1; congr 1
    rw [D.star.ten_id]
    have hmid : C.comp (D.diam.tenMap (C.id (D.star.tenObj D.star.unit A)) (D.zeta E D.star.unit D.star.unit B))
        (C.comp (eqToHom (D.diam.assoc_obj (D.star.tenObj D.star.unit A) (D.star.tenObj E D.star.unit) (D.star.tenObj D.star.unit B)))
          (D.diam.tenMap
            (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm) (eqToHom (D.star.unit_right_obj E).symm))
            (eqToHom (D.star.unit_left_obj B).symm))) =
      C.comp (D.diam.tenMap (C.id (D.star.tenObj D.star.unit A)) (D.zeta E D.star.unit D.star.unit B))
        (C.comp (D.diam.tenMap (eqToHom (D.star.unit_left_obj A).symm)
            (D.diam.tenMap (eqToHom (D.star.unit_right_obj E).symm) (eqToHom (D.star.unit_left_obj B).symm)))
          (eqToHom (D.diam.assoc_obj A E B))) := by
      congr 1
      rw [eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap, eqToHom_tenMap,
          eqToHom_trans, eqToHom_trans]
    rw [hmid, C.comp_assoc (D.diam.tenMap (C.id _) (D.zeta _ _ _ _)), ← D.diam.ten_comp, C.id_comp, C.comp_assoc (D.diam.tenMap (C.id _) _), ← D.diam.ten_comp, C.id_comp]
  rw [hLHS, hRHS] at hStep
  exact hStep

private def normalBraiding {C : SmallCat} {D : DuoidalStr C} (h : IsNormalInvertible D) :
    Braiding D.diam where
  braid := normalBraidIso h
  braid_nat := fun f g => by
    dsimp only [normalBraidIso]
    have hphi := normal_phi_nat h g f
    have hpsi := normal_psi_nat h f g
    have hphi_inv : C.comp (D.diam.tenMap g f) (normalPhiInv h _ _) =
        C.comp (normalPhiInv h _ _) (D.star.tenMap g f) := by
      have h1 := congrArg (C.comp (normalPhiInv h _ _)) hphi
      have h2 := congrArg (fun u => C.comp u (normalPhiInv h _ _)) h1
      rw [← C.comp_assoc (normalPhiInv h _ _), ← C.comp_assoc (D.star.tenMap g f),
          normalPhi_hom_inv, C.comp_id,
          C.comp_assoc (normalPhiInv h _ _) (normalPhiHom h _ _), normalPhi_inv_hom, C.id_comp] at h2
      exact h2.symm
    rw [C.comp_assoc, hphi_inv, ← C.comp_assoc, hpsi, C.comp_assoc]
  hex1 := fun A B E => by
    dsimp only [normalBraidIso]
    have hstep1 :
        C.comp (normalPhiHom h (D.diam.tenObj B E) A)
          (C.comp (eqToHom (D.diam.assoc_obj B E A).symm)
            (C.comp (D.diam.tenMap (C.id B) (C.comp (normalPhiInv h E A) (normalPsiHom h A E)))
              (C.comp (eqToHom (D.diam.assoc_obj B A E))
                (C.comp (D.diam.tenMap (C.comp (normalPhiInv h B A) (normalPsiHom h A B)) (C.id E))
                  (eqToHom (D.diam.assoc_obj A B E).symm))))) =
        normalPsiHom h A (D.diam.tenObj B E) := by
      have e2 := normal_eq2 h B E A
      have e4 := normal_eq4 h B A E
      have e3 := normal_eq3 h A B E
      rw [C.comp_assoc, ← e2, ← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (D.diam.tenMap _ _),
          ← D.diam.ten_comp, C.comp_id, C.comp_assoc (normalPhiHom h E A), normalPhi_hom_inv h E A, C.id_comp,
          C.comp_assoc (D.diam.tenMap _ _), C.comp_assoc (D.zeta _ _ _ _), C.comp_assoc (D.star.tenMap _ _), ← e4]
      rw [← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (D.diam.tenMap _ _),
          ← D.diam.ten_comp, C.comp_id, C.comp_assoc (normalPhiHom h B A), normalPhi_hom_inv h B A, C.id_comp,
          C.comp_assoc (D.zeta _ _ _ _), C.comp_assoc (D.star.tenMap _ _), e3,
          ← C.comp_assoc, eqToHom_comp_symm, C.comp_id]
    have hfin := congrArg (C.comp (normalPhiInv h (D.diam.tenObj B E) A)) hstep1
    rw [C.comp_assoc, normalPhi_inv_hom h (D.diam.tenObj B E) A, C.id_comp] at hfin
    exact hfin
  hex2 := fun A B E => by
    dsimp only [normalBraidIso]
    have hstep1 :
        C.comp (normalPhiHom h E (D.diam.tenObj A B))
          (C.comp (eqToHom (D.diam.assoc_obj E A B))
            (C.comp (D.diam.tenMap (C.comp (normalPhiInv h E A) (normalPsiHom h A E)) (C.id B))
              (C.comp (eqToHom (D.diam.assoc_obj A E B).symm)
                (C.comp (D.diam.tenMap (C.id A) (C.comp (normalPhiInv h E B) (normalPsiHom h B E)))
                  (eqToHom (D.diam.assoc_obj A B E)))))) =
        normalPsiHom h (D.diam.tenObj A B) E := by
      have e1 := normal_eq1 h E A B
      have e6 := normal_eq6 h A E B
      have e5 := normal_eq5 h A B E
      rw [C.comp_assoc, ← e1, ← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (D.diam.tenMap _ _),
          ← D.diam.ten_comp, C.comp_id, C.comp_assoc (normalPhiHom h E A), normalPhi_hom_inv h E A, C.id_comp,
          C.comp_assoc (D.zeta _ _ _ _), C.comp_assoc (D.star.tenMap _ _), e6]
      rw [← C.comp_assoc (D.star.tenMap _ _), ← C.comp_assoc (D.zeta _ _ _ _), ← C.comp_assoc (D.diam.tenMap _ _), C.comp_assoc (eqToHom _), eqToHom_symm_comp, C.id_comp,
          C.comp_assoc (D.diam.tenMap _ _), ← D.diam.ten_comp, C.comp_id,
          C.comp_assoc (normalPhiHom h E B), normalPhi_hom_inv h E B, C.id_comp,
          C.comp_assoc (D.zeta _ _ _ _), C.comp_assoc (D.star.tenMap _ _), e5,
          ← C.comp_assoc, eqToHom_symm_comp, C.comp_id]
    have hfin := congrArg (C.comp (normalPhiInv h E (D.diam.tenObj A B))) hstep1
    rw [C.comp_assoc, normalPhi_inv_hom h E (D.diam.tenObj A B), C.id_comp] at hfin
    exact hfin

/-! ### Section 5: Part 4 — Concrete Non-Collapsing, Asymmetric Witness on `boolCat` -/

private def boolOrMon : StrictMonStr boolCat where
  tenObj := or
  tenMap := fun {A B A' B'} f g => ⟨by
    cases A <;> cases B <;> cases A' <;> cases B' <;>
      rcases f with ⟨hf⟩ <;> rcases g with ⟨hg⟩ <;> simp_all⟩
  unit := false
  ten_id := fun _ _ => rfl
  ten_comp := fun _ _ _ _ => rfl
  assoc_obj := fun A B D => by cases A <;> cases B <;> cases D <;> rfl
  unit_left_obj := fun A => by cases A <;> rfl
  unit_right_obj := fun A => by cases A <;> rfl
  assoc_map := fun _ _ _ => rfl
  unit_left_map := fun _ => rfl
  unit_right_map := fun _ => rfl

private def boolAndMon : StrictMonStr boolCat where
  tenObj := and
  tenMap := fun {A B A' B'} f g => ⟨by
    cases A <;> cases B <;> cases A' <;> cases B' <;>
      rcases f with ⟨hf⟩ <;> rcases g with ⟨hg⟩ <;> simp_all⟩
  unit := true
  ten_id := fun _ _ => rfl
  ten_comp := fun _ _ _ _ => rfl
  assoc_obj := fun A B D => by cases A <;> cases B <;> cases D <;> rfl
  unit_left_obj := fun A => by cases A <;> rfl
  unit_right_obj := fun A => by cases A <;> rfl
  assoc_map := fun _ _ _ => rfl
  unit_left_map := fun _ => rfl
  unit_right_map := fun _ => rfl

private def boolDuoidal : DuoidalStr boolCat where
  diam := boolOrMon
  star := boolAndMon
  zeta := fun A B D E => ⟨by dsimp only [boolOrMon, boolAndMon]; cases A <;> cases B <;> cases D <;> cases E <;> decide⟩
  deltaI := ⟨Or.inl rfl⟩
  muJ := ⟨Or.inr rfl⟩
  iota := ⟨Or.inl rfl⟩
  zeta_nat := fun _ _ _ _ => rfl
  zeta_assoc_diam := fun _ _ _ _ _ _ => rfl
  zeta_assoc_star := fun _ _ _ _ _ _ => rfl
  zeta_unit_diam_left := fun _ _ => rfl
  zeta_unit_diam_right := fun _ _ => rfl
  zeta_unit_star_left := fun _ _ => rfl
  zeta_unit_star_right := fun _ _ => rfl
  muJ_assoc := rfl
  muJ_unit_left := rfl
  muJ_unit_right := rfl
  deltaI_coassoc := rfl
  deltaI_counit_left := rfl
  deltaI_counit_right := rfl

private theorem main_proof :
    (∀ C : SmallCat,
      Nonempty (Bijection (DuoidalStr C) (MonoidInLaxMonCat C)) ∧
      Nonempty (Bijection (DuoidalStr C) (MonoidInOplaxMonCat C))) ∧
    ((DuoidTerm.diam (.star (.var (0 : Fin 4)) (.var 1)) (.star (.var 2) (.var 3))).IsLinear ∧
     (DuoidTerm.star (.diam (.var (0 : Fin 4)) (.var 2)) (.diam (.var 1) (.var 3))).IsLinear ∧
     (DuoidTerm.unitD : DuoidTerm 0).IsLinear ∧
     (DuoidTerm.star .unitD .unitD : DuoidTerm 0).IsLinear ∧
     (DuoidTerm.diam .unitS .unitS : DuoidTerm 0).IsLinear ∧
     (DuoidTerm.unitS : DuoidTerm 0).IsLinear ∧
     ∀ C : SmallCat, Nonempty (Bijection (DuoidalStr C) (StrictDuoidAlg C))) ∧
    ((∀ {C : SmallCat} (D : DuoidalStr C), IsStrictDuoidal D →
      (∀ A B, D.diam.tenObj A B = D.star.tenObj A B) ∧
      (∀ A B, D.diam.tenObj A B = D.diam.tenObj B A)) ∧
     (∀ {C : SmallCat} (D : DuoidalStr C), IsNormalInvertible D →
      (∀ A B, Nonempty (Iso (D.diam.tenObj A B) (D.star.tenObj A B))) ∧
      Nonempty (Braiding D.diam))) ∧
    (∃ D : DuoidalStr boolCat,
      D.diam.tenObj = or ∧ D.star.tenObj = and ∧
      D.diam.unit ≠ D.star.unit ∧
      (¬ ∃ inv : boolCat.Hom
          (D.star.tenObj (D.diam.tenObj false true) (D.diam.tenObj true false))
          (D.diam.tenObj (D.star.tenObj false true) (D.star.tenObj true false)),
        boolCat.comp (D.zeta false true true false) inv =
          boolCat.id (D.star.tenObj (D.diam.tenObj false true) (D.diam.tenObj true false))) ∧
      (¬ ∃ _ζ_rev : (a b c d : Bool) →
          boolCat.Hom (and (or a b) (or c d)) (or (and a c) (and b d)), True)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C
    exact ⟨⟨duoidalLaxBijection C⟩, ⟨duoidalOplaxBijection C⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun C => ⟨duoidalAlgBijection C⟩⟩
    · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  · refine ⟨fun D h => strict_duoidal_collapse D h, fun D h => ⟨fun A B => ⟨normalPhiIso h A B⟩, ⟨normalBraiding h⟩⟩⟩
  · refine ⟨boolDuoidal, rfl, rfl, (by dsimp only [boolDuoidal, boolOrMon, boolAndMon]; intro h; cases h), ?_, ?_⟩
    · rintro ⟨inv, _⟩
      rcases inv with ⟨hinv⟩
      rcases hinv with h1 | h2
      · exact Bool.noConfusion h1
      · exact Bool.noConfusion h2
    · rintro ⟨ζ_rev, _⟩
      have hbad := ζ_rev false true true false
      rcases hbad with ⟨hb⟩
      rcases hb with h1 | h2
      · exact Bool.noConfusion h1
      · exact Bool.noConfusion h2

end OMA.S_mo_467924

theorem OMA.solution : type_of% @OMA.S_mo_467924.main :=
  OMA.S_mo_467924.main_proof
