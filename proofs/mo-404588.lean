import OMAStatements.S_mo_404588

open OMA.S_mo_404588

/-! ### Part 1: General Braided Monoidal Structure on the Drinfeld Center `Z(C)` -/

section DrinfeldCenter

private theorem congrArg2 {α β γ : Sort _} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ := by
  cases ha; cases hb; rfl

private theorem castHom_rfl (C : StrictMonCat) {X Y : C.Obj} (f : C.Hom X Y) :
    castHom C rfl rfl f = f := rfl

private theorem castHom_castHom (C : StrictMonCat) {X X' X'' Y Y' Y'' : C.Obj}
    (hX : X = X') (hY : Y = Y') (hX' : X' = X'') (hY' : Y' = Y'') (f : C.Hom X Y) :
    castHom C hX' hY' (castHom C hX hY f) = castHom C (hX.trans hX') (hY.trans hY') f := by
  cases hX; cases hY; cases hX'; cases hY'; rfl

private theorem castHom_comp (C : StrictMonCat) {X X' Y Y' Z Z' : C.Obj}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (castHom C hY hZ g) (castHom C hX hY f) = castHom C hX hZ (C.comp g f) := by
  cases hX; cases hY; cases hZ; rfl

private theorem castHom_comp_l (C : StrictMonCat) {X X' Y Z : C.Obj}
    (hX : X = X') (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (castHom C hX rfl f) = castHom C hX rfl (C.comp g f) := by
  cases hX; rfl

private theorem castHom_comp_mid (C : StrictMonCat) {X Y Y' Z : C.Obj}
    (hY : Y = Y') (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (castHom C hY rfl g) (castHom C rfl hY f) = C.comp g f := by
  cases hY; rfl

private theorem castHom_id (C : StrictMonCat) {X X' : C.Obj} (hX : X = X') :
    castHom C hX hX (C.id X) = C.id X' := by
  cases hX; rfl

private theorem castHom_tensorHom (C : StrictMonCat)
    {X₁ X₁' Y₁ Y₁' X₂ X₂' Y₂ Y₂' : C.Obj}
    (hX₁ : X₁ = X₁') (hY₁ : Y₁ = Y₁') (hX₂ : X₂ = X₂') (hY₂ : Y₂ = Y₂')
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.tensorHom (castHom C hX₁ hY₁ f) (castHom C hX₂ hY₂ g) =
      castHom C (congrArg2 C.tensorObj hX₁ hX₂) (congrArg2 C.tensorObj hY₁ hY₂)
        (C.tensorHom f g) := by
  cases hX₁; cases hY₁; cases hX₂; cases hY₂; rfl

private theorem castHom_eq_of_heq (C : StrictMonCat) {X X' Y Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') {f : C.Hom X Y} {g : C.Hom X' Y'} (h : HEq f g) :
    castHom C hX hY f = g := by
  cases hX; cases hY; exact eq_of_heq h

private theorem tensorHom_assoc_cast (C : StrictMonCat)
    {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) (f₃ : C.Hom X₃ Y₃) :
    castHom C (C.tensor_assoc X₁ X₂ X₃) (C.tensor_assoc Y₁ Y₂ Y₃)
      (C.tensorHom (C.tensorHom f₁ f₂) f₃) =
    C.tensorHom f₁ (C.tensorHom f₂ f₃) :=
  castHom_eq_of_heq C (C.tensor_assoc X₁ X₂ X₃) (C.tensor_assoc Y₁ Y₂ Y₃)
    (C.tensorHom_assoc f₁ f₂ f₃)

private theorem tensorHom_assoc_cast_symm (C : StrictMonCat)
    {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) (f₃ : C.Hom X₃ Y₃) :
    castHom C (C.tensor_assoc X₁ X₂ X₃).symm (C.tensor_assoc Y₁ Y₂ Y₃).symm
      (C.tensorHom f₁ (C.tensorHom f₂ f₃)) =
    C.tensorHom (C.tensorHom f₁ f₂) f₃ := by
  rw [← tensorHom_assoc_cast C f₁ f₂ f₃, castHom_castHom]
  rfl

private theorem tensorHom_unit_left_cast (C : StrictMonCat) {X Y : C.Obj} (f : C.Hom X Y) :
    castHom C (C.tensor_unit_left X) (C.tensor_unit_left Y)
      (C.tensorHom (C.id C.unit) f) = f :=
  castHom_eq_of_heq C (C.tensor_unit_left X) (C.tensor_unit_left Y)
    (C.tensorHom_unit_left f)

private theorem tensorHom_unit_right_cast (C : StrictMonCat) {X Y : C.Obj} (f : C.Hom X Y) :
    castHom C (C.tensor_unit_right X) (C.tensor_unit_right Y)
      (C.tensorHom f (C.id C.unit)) = f :=
  castHom_eq_of_heq C (C.tensor_unit_right X) (C.tensor_unit_right Y)
    (C.tensorHom_unit_right f)

private theorem zHom_ext {C : StrictMonCat} {A B : ZObj C} {f g : ZHom C A B}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

private theorem tensor_interchange (C : StrictMonCat) {X₁ Y₁ X₂ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.comp (C.tensorHom (C.id Y₁) g) (C.tensorHom f (C.id X₂)) =
    C.comp (C.tensorHom f (C.id Y₂)) (C.tensorHom (C.id X₁) g) := by
  rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]

private theorem tensorHom_comp_left (C : StrictMonCat) {X Y Z W : C.Obj}
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.tensorHom (C.comp g f) (C.id W) =
    C.comp (C.tensorHom g (C.id W)) (C.tensorHom f (C.id W)) := by
  rw [← C.tensor_comp, C.id_comp]

private theorem tensorHom_comp_right (C : StrictMonCat) {W X Y Z : C.Obj}
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.tensorHom (C.id W) (C.comp g f) =
    C.comp (C.tensorHom (C.id W) g) (C.tensorHom (C.id W) f) := by
  rw [← C.tensor_comp, C.id_comp]

private def zId (C : StrictMonCat) (A : ZObj C) : ZHom C A A where
  hom := C.id A.obj
  comm Y := by
    rw [C.tensor_id, C.tensor_id, C.comp_id, C.id_comp]

private def zComp (C : StrictMonCat) {A B D : ZObj C}
    (g : ZHom C B D) (f : ZHom C A B) : ZHom C A D where
  hom := C.comp g.hom f.hom
  comm Y := by
    rw [tensorHom_comp_left, tensorHom_comp_right,
        ← C.comp_assoc, g.comm Y, C.comp_assoc, f.comm Y, ← C.comp_assoc]

private def zUnit (C : StrictMonCat) : ZObj C where
  obj := C.unit
  hb :=
    { braid := fun Y =>
        castHom C (C.tensor_unit_left Y).symm (C.tensor_unit_right Y).symm (C.id Y)
      inv := fun Y =>
        castHom C (C.tensor_unit_right Y).symm (C.tensor_unit_left Y).symm (C.id Y)
      left_inv := fun Y => by
        rw [castHom_comp, C.id_comp, castHom_id]
      right_inv := fun Y => by
        rw [castHom_comp, C.id_comp, castHom_id]
      natural := fun {Y Z} g => by
        have hR := congrArg (castHom C (C.tensor_unit_right Y).symm (C.tensor_unit_right Z).symm)
          (tensorHom_unit_right_cast C g)
        rw [castHom_castHom, castHom_rfl] at hR
        have hL := congrArg (castHom C (C.tensor_unit_left Y).symm (C.tensor_unit_left Z).symm)
          (tensorHom_unit_left_cast C g)
        rw [castHom_castHom, castHom_rfl] at hL
        have hR' : C.tensorHom g (C.id C.unit) =
            castHom C (C.tensor_unit_right Y).symm (C.tensor_unit_right Z).symm g := hR
        have hL' : C.tensorHom (C.id C.unit) g =
            castHom C (C.tensor_unit_left Y).symm (C.tensor_unit_left Z).symm g := hL
        rw [hR', hL', castHom_comp, castHom_comp, C.comp_id, C.id_comp]
      tensor_axiom := fun Y Z => by
        have h1 : C.tensorHom (C.id Y)
            (castHom C (C.tensor_unit_left Z).symm (C.tensor_unit_right Z).symm (C.id Z)) =
            castHom C (congrArg2 C.tensorObj rfl (C.tensor_unit_left Z).symm)
              (congrArg2 C.tensorObj rfl (C.tensor_unit_right Z).symm)
              (C.id (C.tensorObj Y Z)) := by
          have := castHom_tensorHom C rfl rfl (C.tensor_unit_left Z).symm
            (C.tensor_unit_right Z).symm (C.id Y) (C.id Z)
          rw [castHom_rfl, C.tensor_id] at this
          exact this
        have h2 : C.tensorHom
            (castHom C (C.tensor_unit_left Y).symm (C.tensor_unit_right Y).symm (C.id Y))
            (C.id Z) =
            castHom C (congrArg2 C.tensorObj (C.tensor_unit_left Y).symm rfl)
              (congrArg2 C.tensorObj (C.tensor_unit_right Y).symm rfl)
              (C.id (C.tensorObj Y Z)) := by
          have := castHom_tensorHom C (C.tensor_unit_left Y).symm
            (C.tensor_unit_right Y).symm rfl rfl (C.id Y) (C.id Z)
          rw [castHom_rfl, C.tensor_id] at this
          exact this
        rw [h1, h2, castHom_castHom, castHom_castHom, castHom_comp, C.id_comp] }

private def zTensorBraid (C : StrictMonCat) (A B : ZObj C) (Y : C.Obj) :
    C.Hom (C.tensorObj (C.tensorObj A.obj B.obj) Y)
          (C.tensorObj Y (C.tensorObj A.obj B.obj)) :=
  C.comp
    (castHom C (C.tensor_assoc A.obj Y B.obj) (C.tensor_assoc Y A.obj B.obj)
      (C.tensorHom (A.hb.braid Y) (C.id B.obj)))
    (castHom C (C.tensor_assoc A.obj B.obj Y).symm rfl
      (C.tensorHom (C.id A.obj) (B.hb.braid Y)))

private def zTensorInv (C : StrictMonCat) (A B : ZObj C) (Y : C.Obj) :
    C.Hom (C.tensorObj Y (C.tensorObj A.obj B.obj))
          (C.tensorObj (C.tensorObj A.obj B.obj) Y) :=
  C.comp
    (castHom C rfl (C.tensor_assoc A.obj B.obj Y).symm
      (C.tensorHom (C.id A.obj) (B.hb.inv Y)))
    (castHom C (C.tensor_assoc Y A.obj B.obj) (C.tensor_assoc A.obj Y B.obj)
      (C.tensorHom (A.hb.inv Y) (C.id B.obj)))

private theorem zTensor_left_inv (C : StrictMonCat) (A B : ZObj C) (Y : C.Obj) :
    C.comp (zTensorInv C A B Y) (zTensorBraid C A B Y) =
    C.id (C.tensorObj (C.tensorObj A.obj B.obj) Y) := by
  unfold zTensorInv zTensorBraid
  rw [C.comp_assoc, ← C.comp_assoc (castHom C (C.tensor_assoc Y A.obj B.obj) _ _)]
  rw [castHom_comp, ← C.tensor_comp, A.hb.left_inv Y, C.id_comp, C.tensor_id, castHom_id]
  rw [C.id_comp, castHom_comp, ← C.tensor_comp, C.id_comp, B.hb.left_inv Y,
      C.tensor_id, castHom_id]

private theorem zTensor_right_inv (C : StrictMonCat) (A B : ZObj C) (Y : C.Obj) :
    C.comp (zTensorBraid C A B Y) (zTensorInv C A B Y) =
    C.id (C.tensorObj Y (C.tensorObj A.obj B.obj)) := by
  unfold zTensorInv zTensorBraid
  rw [C.comp_assoc, ← C.comp_assoc (castHom C (C.tensor_assoc A.obj B.obj Y).symm _ _)]
  rw [castHom_comp, ← C.tensor_comp, C.id_comp, B.hb.right_inv Y, C.tensor_id, castHom_id]
  rw [C.id_comp, castHom_comp, ← C.tensor_comp, A.hb.right_inv Y, C.id_comp,
      C.tensor_id, castHom_id]

private theorem zTensor_natural (C : StrictMonCat) (A B : ZObj C)
    {Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp (C.tensorHom g (C.id (C.tensorObj A.obj B.obj))) (zTensorBraid C A B Y) =
    C.comp (zTensorBraid C A B Z) (C.tensorHom (C.id (C.tensorObj A.obj B.obj)) g) := by
  unfold zTensorBraid
  have hL : C.tensorHom g (C.id (C.tensorObj A.obj B.obj)) =
      castHom C (C.tensor_assoc Y A.obj B.obj) (C.tensor_assoc Z A.obj B.obj)
        (C.tensorHom (C.tensorHom g (C.id A.obj)) (C.id B.obj)) := by
    rw [tensorHom_assoc_cast, C.tensor_id]
  have hR : C.tensorHom (C.id (C.tensorObj A.obj B.obj)) g =
      castHom C (C.tensor_assoc A.obj B.obj Y).symm (C.tensor_assoc A.obj B.obj Z).symm
        (C.tensorHom (C.id A.obj) (C.tensorHom (C.id B.obj) g)) := by
    rw [tensorHom_assoc_cast_symm, C.tensor_id]
  rw [hL, hR, ← C.comp_assoc, castHom_comp, ← C.tensor_comp, A.hb.natural g, C.id_comp]
  rw [tensorHom_comp_left]
  rw [← castHom_comp C (C.tensor_assoc A.obj Y B.obj) (C.tensor_assoc A.obj Z B.obj)
        (C.tensor_assoc Z A.obj B.obj)]
  rw [tensorHom_assoc_cast, C.comp_assoc, castHom_comp_l, ← C.tensor_comp,
      C.id_comp, B.hb.natural g]
  rw [tensorHom_comp_right]
  rw [← castHom_comp C (C.tensor_assoc A.obj B.obj Y).symm
        (C.tensor_assoc A.obj B.obj Z).symm rfl]
  rw [← C.comp_assoc]

private theorem castHom_comp_right (C : StrictMonCat) {X X' Y Z Z' : C.Obj}
    (hX : X = X') (hZ : Z = Z') (g : C.Hom Y Z) (f : C.Hom X Y) :
    castHom C hX hZ (C.comp g f) = C.comp (castHom C rfl hZ g) (castHom C hX rfl f) := by
  rw [castHom_comp]

private theorem zTensor_axiom (C : StrictMonCat) (A B : ZObj C) (Y Z : C.Obj) :
    zTensorBraid C A B (C.tensorObj Y Z) =
      C.comp
        (castHom C rfl (C.tensor_assoc Y Z (C.tensorObj A.obj B.obj)).symm
          (C.tensorHom (C.id Y) (zTensorBraid C A B Z)))
        (castHom C (C.tensor_assoc (C.tensorObj A.obj B.obj) Y Z)
          (C.tensor_assoc Y (C.tensorObj A.obj B.obj) Z)
          (C.tensorHom (zTensorBraid C A B Y) (C.id Z))) := by
  -- 4-step factorization on common objects O0 → O1 → (O2 / O2') → O3 → O4
  have hF1 :
      castHom C
        (C.tensor_assoc A.obj B.obj (C.tensorObj Y Z)).symm
        (C.tensor_assoc A.obj Y (C.tensorObj B.obj Z)).symm
        (C.tensorHom (C.id A.obj)
          (castHom C (C.tensor_assoc B.obj Y Z) (C.tensor_assoc Y B.obj Z)
            (C.tensorHom (B.hb.braid Y) (C.id Z)))) =
      castHom C
        (C.tensor_assoc (C.tensorObj A.obj B.obj) Y Z)
        ((congrArg (fun W => C.tensorObj W Z) (C.tensor_assoc A.obj Y B.obj).symm).trans
          (C.tensor_assoc (C.tensorObj A.obj Y) B.obj Z))
        (C.tensorHom
          (castHom C (C.tensor_assoc A.obj B.obj Y).symm rfl
            (C.tensorHom (C.id A.obj) (B.hb.braid Y)))
          (C.id Z)) := by
    have hL1 := castHom_tensorHom C rfl rfl (C.tensor_assoc B.obj Y Z) (C.tensor_assoc Y B.obj Z)
      (C.id A.obj) (C.tensorHom (B.hb.braid Y) (C.id Z))
    rw [castHom_rfl] at hL1
    have hR1 := castHom_tensorHom C (C.tensor_assoc A.obj B.obj Y).symm rfl rfl rfl
      (C.tensorHom (C.id A.obj) (B.hb.braid Y)) (C.id Z)
    rw [castHom_rfl] at hR1
    rw [hL1, hR1, castHom_castHom, castHom_castHom,
        ← tensorHom_assoc_cast C (C.id A.obj) (B.hb.braid Y) (C.id Z),
        castHom_castHom]
  have hF2 :
      castHom C
        (C.tensor_assoc A.obj Y (C.tensorObj B.obj Z)).symm
        (C.tensor_assoc A.obj Y (C.tensorObj Z B.obj)).symm
        (C.tensorHom (C.id A.obj) (C.tensorHom (C.id Y) (B.hb.braid Z))) =
      C.tensorHom (C.id (C.tensorObj A.obj Y)) (B.hb.braid Z) := by
    rw [tensorHom_assoc_cast_symm, C.tensor_id]
  have hF3 :
      castHom C
        (C.tensor_assoc (C.tensorObj A.obj Y) Z B.obj)
        (C.tensor_assoc (C.tensorObj Y A.obj) Z B.obj)
        (C.tensorHom (C.tensorHom (A.hb.braid Y) (C.id Z)) (C.id B.obj)) =
      C.tensorHom (A.hb.braid Y) (C.id (C.tensorObj Z B.obj)) := by
    rw [tensorHom_assoc_cast, C.tensor_id]
  have hF2' :
      castHom C
        (C.tensor_assoc (C.tensorObj A.obj Y) B.obj Z)
        (C.tensor_assoc (C.tensorObj Y A.obj) B.obj Z)
        (C.tensorHom (C.tensorHom (A.hb.braid Y) (C.id B.obj)) (C.id Z)) =
      C.tensorHom (A.hb.braid Y) (C.id (C.tensorObj B.obj Z)) := by
    rw [tensorHom_assoc_cast, C.tensor_id]
  have hF3' :
      castHom C
        (C.tensor_assoc Y A.obj (C.tensorObj B.obj Z)).symm
        (C.tensor_assoc Y A.obj (C.tensorObj Z B.obj)).symm
        (C.tensorHom (C.id Y) (C.tensorHom (C.id A.obj) (B.hb.braid Z))) =
      C.tensorHom (C.id (C.tensorObj Y A.obj)) (B.hb.braid Z) := by
    rw [tensorHom_assoc_cast_symm, C.tensor_id]
  have hX4 :
      C.tensorObj (C.tensorObj Y (C.tensorObj A.obj Z)) B.obj =
      C.tensorObj (C.tensorObj Y A.obj) (C.tensorObj Z B.obj) :=
    (congrArg (fun W => C.tensorObj W B.obj) (C.tensor_assoc Y A.obj Z).symm).trans
      (C.tensor_assoc (C.tensorObj Y A.obj) Z B.obj)
  have hY4 :
      C.tensorObj (C.tensorObj Y (C.tensorObj Z A.obj)) B.obj =
      C.tensorObj (C.tensorObj Y Z) (C.tensorObj A.obj B.obj) :=
    (congrArg (fun W => C.tensorObj W B.obj) (C.tensor_assoc Y Z A.obj).symm).trans
      (C.tensor_assoc (C.tensorObj Y Z) A.obj B.obj)
  have hF4 :
      castHom C hX4 hY4
        (C.tensorHom (C.tensorHom (C.id Y) (A.hb.braid Z)) (C.id B.obj)) =
      castHom C
        (C.tensor_assoc Y A.obj (C.tensorObj Z B.obj)).symm
        (C.tensor_assoc Y Z (C.tensorObj A.obj B.obj)).symm
        (C.tensorHom (C.id Y)
          (castHom C (C.tensor_assoc A.obj Z B.obj) (C.tensor_assoc Z A.obj B.obj)
            (C.tensorHom (A.hb.braid Z) (C.id B.obj)))) := by
    have hR4 := castHom_tensorHom C rfl rfl (C.tensor_assoc A.obj Z B.obj) (C.tensor_assoc Z A.obj B.obj)
      (C.id Y) (C.tensorHom (A.hb.braid Z) (C.id B.obj))
    rw [castHom_rfl] at hR4
    rw [hR4, castHom_castHom,
        ← tensorHom_assoc_cast C (C.id Y) (A.hb.braid Z) (C.id B.obj),
        castHom_castHom]
  have hLHS :
      zTensorBraid C A B (C.tensorObj Y Z) =
      C.comp
        (castHom C hX4 hY4
          (C.tensorHom (C.tensorHom (C.id Y) (A.hb.braid Z)) (C.id B.obj)))
        (C.comp
          (C.tensorHom (A.hb.braid Y) (C.id (C.tensorObj Z B.obj)))
          (C.comp
            (C.tensorHom (C.id (C.tensorObj A.obj Y)) (B.hb.braid Z))
            (castHom C
              (C.tensor_assoc A.obj B.obj (C.tensorObj Y Z)).symm
              (C.tensor_assoc A.obj Y (C.tensorObj B.obj Z)).symm
              (C.tensorHom (C.id A.obj)
                (castHom C (C.tensor_assoc B.obj Y Z) (C.tensor_assoc Y B.obj Z)
                  (C.tensorHom (B.hb.braid Y) (C.id Z))))))) := by
    unfold zTensorBraid
    rw [A.hb.tensor_axiom Y Z, B.hb.tensor_axiom Y Z]
    rw [tensorHom_comp_left, tensorHom_comp_right]
    have hA1 := castHom_tensorHom C rfl (C.tensor_assoc Y Z A.obj).symm rfl rfl
      (C.tensorHom (C.id Y) (A.hb.braid Z)) (C.id B.obj)
    rw [castHom_rfl] at hA1
    have hA2 := castHom_tensorHom C (C.tensor_assoc A.obj Y Z) (C.tensor_assoc Y A.obj Z) rfl rfl
      (C.tensorHom (A.hb.braid Y) (C.id Z)) (C.id B.obj)
    rw [castHom_rfl] at hA2
    have hB1 := castHom_tensorHom C rfl rfl rfl (C.tensor_assoc Y Z B.obj).symm
      (C.id A.obj) (C.tensorHom (C.id Y) (B.hb.braid Z))
    rw [castHom_rfl] at hB1
    rw [hA1, hA2, hB1]
    rw [castHom_comp_right C (C.tensor_assoc A.obj (C.tensorObj Y Z) B.obj)
          (C.tensor_assoc (C.tensorObj Y Z) A.obj B.obj)]
    rw [castHom_comp_right C (C.tensor_assoc A.obj B.obj (C.tensorObj Y Z)).symm rfl]
    rw [castHom_castHom, castHom_castHom, castHom_castHom]
    -- Re-associate middle compositions cleanly
    have hMid1 :
        C.comp
          (castHom C ((congrArg2 C.tensorObj rfl rfl).trans rfl)
            ((congrArg2 C.tensorObj (C.tensor_assoc Y Z A.obj).symm rfl).trans
              (C.tensor_assoc (C.tensorObj Y Z) A.obj B.obj))
            (C.tensorHom (C.tensorHom (C.id Y) (A.hb.braid Z)) (C.id B.obj)))
          (castHom C ((congrArg2 C.tensorObj (C.tensor_assoc A.obj Y Z) rfl).trans
              (C.tensor_assoc A.obj (C.tensorObj Y Z) B.obj))
            ((congrArg2 C.tensorObj (C.tensor_assoc Y A.obj Z) rfl).trans rfl)
            (C.tensorHom (C.tensorHom (A.hb.braid Y) (C.id Z)) (C.id B.obj))) =
        C.comp
          (castHom C hX4 hY4
            (C.tensorHom (C.tensorHom (C.id Y) (A.hb.braid Z)) (C.id B.obj)))
          (castHom C ((congrArg2 C.tensorObj (C.tensor_assoc A.obj Y Z) rfl).trans
              (C.tensor_assoc A.obj (C.tensorObj Y Z) B.obj))
            (C.tensor_assoc (C.tensorObj Y A.obj) Z B.obj)
            (C.tensorHom (C.tensorHom (A.hb.braid Y) (C.id Z)) (C.id B.obj))) := by
      have := castHom_comp_mid C hX4
        (castHom C rfl hY4 (C.tensorHom (C.tensorHom (C.id Y) (A.hb.braid Z)) (C.id B.obj)))
        (castHom C ((congrArg2 C.tensorObj (C.tensor_assoc A.obj Y Z) rfl).trans
            (C.tensor_assoc A.obj (C.tensorObj Y Z) B.obj))
          (congrArg2 C.tensorObj (C.tensor_assoc Y A.obj Z) rfl)
          (C.tensorHom (C.tensorHom (A.hb.braid Y) (C.id Z)) (C.id B.obj)))
      rw [castHom_castHom, castHom_castHom] at this
      exact this.symm
    rw [hMid1, C.comp_assoc]
    congr 1
    rw [← C.comp_assoc]
    have hMid2 :
        C.comp
          (castHom C ((congrArg2 C.tensorObj (C.tensor_assoc A.obj Y Z) rfl).trans
              (C.tensor_assoc A.obj (C.tensorObj Y Z) B.obj))
            (C.tensor_assoc (C.tensorObj Y A.obj) Z B.obj)
            (C.tensorHom (C.tensorHom (A.hb.braid Y) (C.id Z)) (C.id B.obj)))
          (castHom C (congrArg2 C.tensorObj rfl rfl)
            ((congrArg2 C.tensorObj rfl (C.tensor_assoc Y Z B.obj).symm).trans rfl)
            (C.tensorHom (C.id A.obj) (C.tensorHom (C.id Y) (B.hb.braid Z)))) =
        C.comp
          (C.tensorHom (A.hb.braid Y) (C.id (C.tensorObj Z B.obj)))
          (castHom C rfl (C.tensor_assoc A.obj Y (C.tensorObj Z B.obj)).symm
            (C.tensorHom (C.id A.obj) (C.tensorHom (C.id Y) (B.hb.braid Z)))) := by
      rw [← hF3]
      have := castHom_comp_mid C
        (C.tensor_assoc (C.tensorObj A.obj Y) Z B.obj)
        (castHom C rfl (C.tensor_assoc (C.tensorObj Y A.obj) Z B.obj)
          (C.tensorHom (C.tensorHom (A.hb.braid Y) (C.id Z)) (C.id B.obj)))
        (castHom C rfl ((congrArg2 C.tensorObj rfl (C.tensor_assoc Y Z B.obj).symm).trans
            ((congrArg2 C.tensorObj (C.tensor_assoc A.obj Y Z) rfl).trans
              (C.tensor_assoc A.obj (C.tensorObj Y Z) B.obj)).symm)
          (C.tensorHom (C.id A.obj) (C.tensorHom (C.id Y) (B.hb.braid Z))))
      rw [castHom_castHom, castHom_castHom] at this
      have hMid2' := castHom_comp_mid C
        ((congrArg2 C.tensorObj (C.tensor_assoc A.obj Y Z) rfl).trans
          (C.tensor_assoc A.obj (C.tensorObj Y Z) B.obj))
        (castHom C rfl (C.tensor_assoc (C.tensorObj Y A.obj) Z B.obj)
          (C.tensorHom (C.tensorHom (A.hb.braid Y) (C.id Z)) (C.id B.obj)))
        (castHom C rfl ((congrArg2 C.tensorObj rfl (C.tensor_assoc Y Z B.obj).symm).trans
            ((congrArg2 C.tensorObj (C.tensor_assoc A.obj Y Z) rfl).trans
              (C.tensor_assoc A.obj (C.tensorObj Y Z) B.obj)).symm)
          (C.tensorHom (C.id A.obj) (C.tensorHom (C.id Y) (B.hb.braid Z))))
      rw [castHom_castHom, castHom_castHom] at hMid2'
      exact hMid2'.trans this.symm
    rw [hMid2, C.comp_assoc]
    congr 1
    rw [← hF2]
    have := castHom_comp_mid C (C.tensor_assoc A.obj Y (C.tensorObj B.obj Z)).symm
      (castHom C rfl (C.tensor_assoc A.obj Y (C.tensorObj Z B.obj)).symm
        (C.tensorHom (C.id A.obj) (C.tensorHom (C.id Y) (B.hb.braid Z))))
      (castHom C (C.tensor_assoc A.obj B.obj (C.tensorObj Y Z)).symm rfl
        (C.tensorHom (C.id A.obj)
          (castHom C (C.tensor_assoc B.obj Y Z) (C.tensor_assoc Y B.obj Z)
            (C.tensorHom (B.hb.braid Y) (C.id Z)))))
    rw [castHom_castHom, castHom_castHom] at this
    exact this.symm
  have hRHS :
      C.comp
        (castHom C rfl (C.tensor_assoc Y Z (C.tensorObj A.obj B.obj)).symm
          (C.tensorHom (C.id Y) (zTensorBraid C A B Z)))
        (castHom C (C.tensor_assoc (C.tensorObj A.obj B.obj) Y Z)
          (C.tensor_assoc Y (C.tensorObj A.obj B.obj) Z)
          (C.tensorHom (zTensorBraid C A B Y) (C.id Z))) =
      C.comp
        (castHom C
          (C.tensor_assoc Y A.obj (C.tensorObj Z B.obj)).symm
          (C.tensor_assoc Y Z (C.tensorObj A.obj B.obj)).symm
          (C.tensorHom (C.id Y)
            (castHom C (C.tensor_assoc A.obj Z B.obj) (C.tensor_assoc Z A.obj B.obj)
              (C.tensorHom (A.hb.braid Z) (C.id B.obj)))))
        (C.comp
          (C.tensorHom (C.id (C.tensorObj Y A.obj)) (B.hb.braid Z))
          (C.comp
            (C.tensorHom (A.hb.braid Y) (C.id (C.tensorObj B.obj Z)))
            (castHom C
              (C.tensor_assoc (C.tensorObj A.obj B.obj) Y Z)
              ((congrArg (fun W => C.tensorObj W Z) (C.tensor_assoc A.obj Y B.obj).symm).trans
                (C.tensor_assoc (C.tensorObj A.obj Y) B.obj Z))
              (C.tensorHom
                (castHom C (C.tensor_assoc A.obj B.obj Y).symm rfl
                  (C.tensorHom (C.id A.obj) (B.hb.braid Y)))
                (C.id Z))))) := by
    unfold zTensorBraid
    rw [tensorHom_comp_right, tensorHom_comp_left]
    have hR2 := castHom_tensorHom C rfl rfl (C.tensor_assoc A.obj B.obj Z).symm rfl
      (C.id Y) (C.tensorHom (C.id A.obj) (B.hb.braid Z))
    rw [castHom_rfl] at hR2
    have hR3 := castHom_tensorHom C (C.tensor_assoc A.obj Y B.obj) (C.tensor_assoc Y A.obj B.obj) rfl rfl
      (C.tensorHom (A.hb.braid Y) (C.id B.obj)) (C.id Z)
    rw [castHom_rfl] at hR3
    rw [hR2, hR3]
    rw [castHom_comp_right C rfl (C.tensor_assoc Y Z (C.tensorObj A.obj B.obj)).symm]
    rw [castHom_comp_right C (C.tensor_assoc (C.tensorObj A.obj B.obj) Y Z)
          (C.tensor_assoc Y (C.tensorObj A.obj B.obj) Z)]
    rw [castHom_castHom, castHom_castHom]
    have hRM1 :
        C.comp
          (castHom C rfl (C.tensor_assoc Y Z (C.tensorObj A.obj B.obj)).symm
            (C.tensorHom (C.id Y)
              (castHom C (C.tensor_assoc A.obj Z B.obj) (C.tensor_assoc Z A.obj B.obj)
                (C.tensorHom (A.hb.braid Z) (C.id B.obj)))))
          (castHom C ((congrArg2 C.tensorObj rfl (C.tensor_assoc A.obj B.obj Z).symm).trans rfl)
            (congrArg2 C.tensorObj rfl rfl)
            (C.tensorHom (C.id Y) (C.tensorHom (C.id A.obj) (B.hb.braid Z)))) =
        C.comp
          (castHom C
            (C.tensor_assoc Y A.obj (C.tensorObj Z B.obj)).symm
            (C.tensor_assoc Y Z (C.tensorObj A.obj B.obj)).symm
            (C.tensorHom (C.id Y)
              (castHom C (C.tensor_assoc A.obj Z B.obj) (C.tensor_assoc Z A.obj B.obj)
                (C.tensorHom (A.hb.braid Z) (C.id B.obj)))))
          (castHom C ((congrArg2 C.tensorObj rfl (C.tensor_assoc A.obj B.obj Z).symm).trans rfl)
            (C.tensor_assoc Y A.obj (C.tensorObj Z B.obj)).symm
            (C.tensorHom (C.id Y) (C.tensorHom (C.id A.obj) (B.hb.braid Z)))) := by
      have := castHom_comp_mid C (C.tensor_assoc Y A.obj (C.tensorObj Z B.obj)).symm
        (castHom C rfl (C.tensor_assoc Y Z (C.tensorObj A.obj B.obj)).symm
          (C.tensorHom (C.id Y)
            (castHom C (C.tensor_assoc A.obj Z B.obj) (C.tensor_assoc Z A.obj B.obj)
              (C.tensorHom (A.hb.braid Z) (C.id B.obj)))))
        (castHom C ((congrArg2 C.tensorObj rfl (C.tensor_assoc A.obj B.obj Z).symm).trans rfl) rfl
          (C.tensorHom (C.id Y) (C.tensorHom (C.id A.obj) (B.hb.braid Z))))
      rw [castHom_castHom, castHom_castHom] at this
      exact this.symm
    rw [hRM1, C.comp_assoc]
    congr 1
    rw [← C.comp_assoc]
    have hRM2 :
        C.comp
          (castHom C ((congrArg2 C.tensorObj rfl (C.tensor_assoc A.obj B.obj Z).symm).trans rfl)
            (C.tensor_assoc Y A.obj (C.tensorObj Z B.obj)).symm
            (C.tensorHom (C.id Y) (C.tensorHom (C.id A.obj) (B.hb.braid Z))))
          (castHom C (congrArg2 C.tensorObj (C.tensor_assoc A.obj Y B.obj) rfl)
            ((congrArg2 C.tensorObj (C.tensor_assoc Y A.obj B.obj) rfl).trans
              (C.tensor_assoc Y (C.tensorObj A.obj B.obj) Z))
            (C.tensorHom (C.tensorHom (A.hb.braid Y) (C.id B.obj)) (C.id Z))) =
        C.comp
          (C.tensorHom (C.id (C.tensorObj Y A.obj)) (B.hb.braid Z))
          (castHom C (congrArg2 C.tensorObj (C.tensor_assoc A.obj Y B.obj) rfl)
            (C.tensor_assoc (C.tensorObj Y A.obj) B.obj Z)
            (C.tensorHom (C.tensorHom (A.hb.braid Y) (C.id B.obj)) (C.id Z))) := by
      rw [← hF3']
      have h1 := castHom_comp_mid C (C.tensor_assoc Y A.obj (C.tensorObj B.obj Z)).symm
        (castHom C rfl (C.tensor_assoc Y A.obj (C.tensorObj Z B.obj)).symm
          (C.tensorHom (C.id Y) (C.tensorHom (C.id A.obj) (B.hb.braid Z))))
        (castHom C (congrArg2 C.tensorObj (C.tensor_assoc A.obj Y B.obj) rfl)
          (((congrArg2 C.tensorObj (C.tensor_assoc Y A.obj B.obj) rfl).trans
              (C.tensor_assoc Y (C.tensorObj A.obj B.obj) Z)).trans
            (congrArg2 C.tensorObj rfl (C.tensor_assoc A.obj B.obj Z).symm).symm)
          (C.tensorHom (C.tensorHom (A.hb.braid Y) (C.id B.obj)) (C.id Z)))
      rw [castHom_castHom, castHom_castHom] at h1
      have h2 := castHom_comp_mid C
        (congrArg2 C.tensorObj rfl (C.tensor_assoc A.obj B.obj Z).symm)
        (castHom C rfl (C.tensor_assoc Y A.obj (C.tensorObj Z B.obj)).symm
          (C.tensorHom (C.id Y) (C.tensorHom (C.id A.obj) (B.hb.braid Z))))
        (castHom C (congrArg2 C.tensorObj (C.tensor_assoc A.obj Y B.obj) rfl)
          (((congrArg2 C.tensorObj (C.tensor_assoc Y A.obj B.obj) rfl).trans
              (C.tensor_assoc Y (C.tensorObj A.obj B.obj) Z)).trans
            (congrArg2 C.tensorObj rfl (C.tensor_assoc A.obj B.obj Z).symm).symm)
          (C.tensorHom (C.tensorHom (A.hb.braid Y) (C.id B.obj)) (C.id Z)))
      rw [castHom_castHom, castHom_castHom] at h2
      exact h2.trans h1.symm
    rw [hRM2, C.comp_assoc]
    congr 1
    rw [← hF2']
    have := castHom_comp_mid C (C.tensor_assoc (C.tensorObj A.obj Y) B.obj Z)
      (castHom C rfl (C.tensor_assoc (C.tensorObj Y A.obj) B.obj Z)
        (C.tensorHom (C.tensorHom (A.hb.braid Y) (C.id B.obj)) (C.id Z)))
      (castHom C (C.tensor_assoc (C.tensorObj A.obj B.obj) Y Z)
        (congrArg2 C.tensorObj (C.tensor_assoc A.obj Y B.obj) rfl).symm
        (C.tensorHom
          (castHom C (C.tensor_assoc A.obj B.obj Y).symm rfl
            (C.tensorHom (C.id A.obj) (B.hb.braid Y)))
          (C.id Z)))
    rw [castHom_castHom, castHom_castHom] at this
    have h2 := castHom_comp_mid C (congrArg2 C.tensorObj (C.tensor_assoc A.obj Y B.obj) rfl)
      (castHom C rfl (C.tensor_assoc (C.tensorObj Y A.obj) B.obj Z)
        (C.tensorHom (C.tensorHom (A.hb.braid Y) (C.id B.obj)) (C.id Z)))
      (castHom C (C.tensor_assoc (C.tensorObj A.obj B.obj) Y Z)
        (congrArg2 C.tensorObj (C.tensor_assoc A.obj Y B.obj) rfl).symm
        (C.tensorHom
          (castHom C (C.tensor_assoc A.obj B.obj Y).symm rfl
            (C.tensorHom (C.id A.obj) (B.hb.braid Y)))
          (C.id Z)))
    rw [castHom_castHom, castHom_castHom] at h2
    exact h2.trans this.symm
  rw [hLHS, hRHS, hF1, hF4, ← C.comp_assoc (C.tensorHom (A.hb.braid Y) _), ← C.comp_assoc (C.tensorHom (C.id (C.tensorObj Y A.obj)) _), tensor_interchange C (A.hb.braid Y) (B.hb.braid Z)]

private def zTensorObj (C : StrictMonCat) (A B : ZObj C) : ZObj C where
  obj := C.tensorObj A.obj B.obj
  hb :=
    { braid := zTensorBraid C A B
      inv := zTensorInv C A B
      left_inv := zTensor_left_inv C A B
      right_inv := zTensor_right_inv C A B
      natural := zTensor_natural C A B
      tensor_axiom := zTensor_axiom C A B }

private def zTensorHom (C : StrictMonCat) {A₁ B₁ A₂ B₂ : ZObj C}
    (f₁ : ZHom C A₁ B₁) (f₂ : ZHom C A₂ B₂) :
    ZHom C (zTensorObj C A₁ A₂) (zTensorObj C B₁ B₂) where
  hom := C.tensorHom f₁.hom f₂.hom
  comm Y := by
    show C.comp (zTensorBraid C B₁ B₂ Y) (C.tensorHom (C.tensorHom f₁.hom f₂.hom) (C.id Y)) =
         C.comp (C.tensorHom (C.id Y) (C.tensorHom f₁.hom f₂.hom)) (zTensorBraid C A₁ A₂ Y)
    unfold zTensorBraid
    have hL : C.tensorHom (C.tensorHom f₁.hom f₂.hom) (C.id Y) =
        castHom C (C.tensor_assoc A₁.obj A₂.obj Y).symm (C.tensor_assoc B₁.obj B₂.obj Y).symm
          (C.tensorHom f₁.hom (C.tensorHom f₂.hom (C.id Y))) := by
      rw [tensorHom_assoc_cast_symm]
    have hR : C.tensorHom (C.id Y) (C.tensorHom f₁.hom f₂.hom) =
        castHom C (C.tensor_assoc Y A₁.obj A₂.obj) (C.tensor_assoc Y B₁.obj B₂.obj)
          (C.tensorHom (C.tensorHom (C.id Y) f₁.hom) f₂.hom) := by
      rw [tensorHom_assoc_cast]
    rw [hL, hR]
    rw [C.comp_assoc, castHom_comp, ← C.tensor_comp, C.id_comp, f₂.comm Y]
    have hStep :
        C.tensorHom f₁.hom (C.comp (C.tensorHom (C.id Y) f₂.hom) (A₂.hb.braid Y)) =
        C.comp (C.tensorHom f₁.hom (C.tensorHom (C.id Y) f₂.hom))
               (C.tensorHom (C.id A₁.obj) (A₂.hb.braid Y)) := by
      rw [← C.tensor_comp, C.comp_id]
    rw [hStep, ← castHom_comp C (C.tensor_assoc A₁.obj A₂.obj Y).symm rfl rfl]
    rw [← C.comp_assoc]
    have hSwap :
        C.tensorHom f₁.hom (C.tensorHom (C.id Y) f₂.hom) =
        castHom C (C.tensor_assoc A₁.obj Y A₂.obj) (C.tensor_assoc B₁.obj Y B₂.obj)
          (C.tensorHom (C.tensorHom f₁.hom (C.id Y)) f₂.hom) := by
      rw [tensorHom_assoc_cast]
    rw [hSwap, castHom_castHom, castHom_comp, ← C.tensor_comp, f₁.comm Y, C.id_comp]
    have hStep2 :
        C.tensorHom (C.comp (C.tensorHom (C.id Y) f₁.hom) (A₁.hb.braid Y)) f₂.hom =
        C.comp (C.tensorHom (C.tensorHom (C.id Y) f₁.hom) f₂.hom)
               (C.tensorHom (A₁.hb.braid Y) (C.id A₂.obj)) := by
      rw [← C.tensor_comp, C.comp_id]
    rw [hStep2, ← castHom_comp C (C.tensor_assoc A₁.obj Y A₂.obj)
          (C.tensor_assoc Y A₁.obj A₂.obj) (C.tensor_assoc Y B₁.obj B₂.obj)]
    rw [C.comp_assoc]

private def zBraid (C : StrictMonCat) (A B : ZObj C) :
    ZHom C (zTensorObj C A B) (zTensorObj C B A) where
  hom := A.hb.braid B.obj
  comm Y := by
    show C.comp (zTensorBraid C B A Y) (C.tensorHom (A.hb.braid B.obj) (C.id Y)) =
         C.comp (C.tensorHom (C.id Y) (A.hb.braid B.obj)) (zTensorBraid C A B Y)
    unfold zTensorBraid
    have hL1 :
        C.comp
          (castHom C (C.tensor_assoc B.obj A.obj Y).symm rfl
            (C.tensorHom (C.id B.obj) (A.hb.braid Y)))
          (C.tensorHom (A.hb.braid B.obj) (C.id Y)) =
        castHom C (C.tensor_assoc A.obj B.obj Y).symm (C.tensor_assoc B.obj Y A.obj)
          (A.hb.braid (C.tensorObj B.obj Y)) := by
      rw [A.hb.tensor_axiom B.obj Y,
          castHom_comp_right C (C.tensor_assoc A.obj B.obj Y).symm (C.tensor_assoc B.obj Y A.obj),
          castHom_castHom, castHom_castHom]
      have h1 :
          castHom C rfl ((C.tensor_assoc B.obj Y A.obj).symm.trans (C.tensor_assoc B.obj Y A.obj))
            (C.tensorHom (C.id B.obj) (A.hb.braid Y)) =
          C.tensorHom (C.id B.obj) (A.hb.braid Y) := rfl
      have h2 :
          castHom C ((C.tensor_assoc A.obj B.obj Y).trans (C.tensor_assoc A.obj B.obj Y).symm)
            (C.tensor_assoc B.obj A.obj Y)
            (C.tensorHom (A.hb.braid B.obj) (C.id Y)) =
          castHom C rfl (C.tensor_assoc B.obj A.obj Y)
            (C.tensorHom (A.hb.braid B.obj) (C.id Y)) := rfl
      rw [h1, h2]
      have h3 := castHom_comp_mid C (C.tensor_assoc B.obj A.obj Y)
        (castHom C (C.tensor_assoc B.obj A.obj Y).symm rfl
          (C.tensorHom (C.id B.obj) (A.hb.braid Y)))
        (C.tensorHom (A.hb.braid B.obj) (C.id Y))
      rw [castHom_castHom] at h3
      exact h3.symm
    rw [C.comp_assoc, hL1]
    have hL2 :
        C.comp
          (castHom C (C.tensor_assoc B.obj Y A.obj) (C.tensor_assoc Y B.obj A.obj)
            (C.tensorHom (B.hb.braid Y) (C.id A.obj)))
          (castHom C (C.tensor_assoc A.obj B.obj Y).symm (C.tensor_assoc B.obj Y A.obj)
            (A.hb.braid (C.tensorObj B.obj Y))) =
        castHom C (C.tensor_assoc A.obj B.obj Y).symm (C.tensor_assoc Y B.obj A.obj)
          (C.comp (C.tensorHom (B.hb.braid Y) (C.id A.obj)) (A.hb.braid (C.tensorObj B.obj Y))) := by
      rw [castHom_comp]
    rw [hL2, A.hb.natural (B.hb.braid Y)]
    rw [castHom_comp_right C (C.tensor_assoc A.obj B.obj Y).symm (C.tensor_assoc Y B.obj A.obj)]
    rw [A.hb.tensor_axiom Y B.obj]
    rw [castHom_comp_right C rfl (C.tensor_assoc Y B.obj A.obj), castHom_castHom, castHom_castHom]
    have hR1 :
        castHom C rfl ((C.tensor_assoc Y B.obj A.obj).symm.trans (C.tensor_assoc Y B.obj A.obj))
          (C.tensorHom (C.id Y) (A.hb.braid B.obj)) =
        C.tensorHom (C.id Y) (A.hb.braid B.obj) := rfl
    rw [hR1, C.comp_assoc]

private def zBraidInv (C : StrictMonCat) (A B : ZObj C) :
    ZHom C (zTensorObj C B A) (zTensorObj C A B) where
  hom := A.hb.inv B.obj
  comm Y := by
    show C.comp (zTensorBraid C A B Y) (C.tensorHom (A.hb.inv B.obj) (C.id Y)) =
         C.comp (C.tensorHom (C.id Y) (A.hb.inv B.obj)) (zTensorBraid C B A Y)
    have hBraid :
        C.comp (zTensorBraid C B A Y) (C.tensorHom (A.hb.braid B.obj) (C.id Y)) =
        C.comp (C.tensorHom (C.id Y) (A.hb.braid B.obj)) (zTensorBraid C A B Y) :=
      (zBraid C A B).comm Y
    have h1 := congrArg (fun f => C.comp (C.tensorHom (C.id Y) (A.hb.inv B.obj))
      (C.comp f (C.tensorHom (A.hb.inv B.obj) (C.id Y)))) hBraid
    rw [C.comp_assoc (zTensorBraid C B A Y), ← C.tensor_comp, A.hb.right_inv B.obj,
        C.id_comp, C.tensor_id, C.comp_id] at h1
    rw [← C.comp_assoc (C.tensorHom (C.id Y) (A.hb.inv B.obj)),
        ← C.comp_assoc (C.tensorHom (C.id Y) (A.hb.inv B.obj)),
        ← C.tensor_comp, C.id_comp, A.hb.left_inv B.obj, C.tensor_id, C.id_comp] at h1
    exact h1.symm

private def mkDrinfeldCenterBraiding (C : StrictMonCat) : DrinfeldCenterBraiding C where
  id := zId C
  id_hom _ := rfl
  comp := zComp C
  comp_hom _ _ := rfl
  id_comp f := zHom_ext (C.id_comp f.hom)
  comp_id f := zHom_ext (C.comp_id f.hom)
  comp_assoc h g f := zHom_ext (C.comp_assoc h.hom g.hom f.hom)
  unit := zUnit C
  unit_obj := rfl
  tensorObj := zTensorObj C
  tensorObj_obj _ _ := rfl
  tensorHom := zTensorHom C
  tensorHom_hom _ _ := HEq.rfl
  tensor_id A B := zHom_ext (C.tensor_id A.obj B.obj)
  tensor_comp g₁ f₁ g₂ f₂ := zHom_ext (C.tensor_comp g₁.hom f₁.hom g₂.hom f₂.hom)
  braid := zBraid C
  braid_hom _ _ := HEq.rfl
  braidInv := zBraidInv C
  left_inv A B := zHom_ext (A.hb.left_inv B.obj)
  right_inv A B := zHom_ext (A.hb.right_inv B.obj)
  natural {A₁ B₁ A₂ B₂} f g := zHom_ext (by
    show C.comp (C.tensorHom g.hom f.hom) (A₁.hb.braid A₂.obj) =
         C.comp (B₁.hb.braid B₂.obj) (C.tensorHom f.hom g.hom)
    have hL : C.tensorHom g.hom f.hom =
        C.comp (C.tensorHom (C.id B₂.obj) f.hom) (C.tensorHom g.hom (C.id A₁.obj)) := by
      rw [← C.tensor_comp, C.id_comp, C.comp_id]
    have hR : C.tensorHom f.hom g.hom =
        C.comp (C.tensorHom f.hom (C.id B₂.obj)) (C.tensorHom (C.id A₁.obj) g.hom) := by
      rw [← C.tensor_comp, C.comp_id, C.id_comp]
    rw [hL, hR, C.comp_assoc, A₁.hb.natural g.hom, ← C.comp_assoc,
        ← f.comm B₂.obj, C.comp_assoc])
  hexagon_right A B D := heq_of_eq (A.hb.tensor_axiom B.obj D.obj)
  hexagon_left _ _ _ := HEq.rfl

end DrinfeldCenter

/-! ### Part 2 & 3: Toric Code, 3-Cocycle Non-Triviality, and Double Semion -/

section ModularZ2

private theorem gMul_comm (a b : GaussInt) : gMul a b = gMul b a := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  unfold gMul
  have h1 : ar * br - ai * bi = br * ar - bi * ai := by
    rw [Int.mul_comm ar br, Int.mul_comm ai bi]
  have h2 : ar * bi + ai * br = br * ai + bi * ar := by
    rw [Int.mul_comm ar bi, Int.mul_comm ai br, Int.add_comm]
  rw [h1, h2]

private theorem gMul_assoc (a b c : GaussInt) :
    gMul (gMul a b) c = gMul a (gMul b c) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  cases c with | mk cr ci =>
  unfold gMul
  have h1 : (ar * br - ai * bi) * cr - (ar * bi + ai * br) * ci =
      ar * (br * cr - bi * ci) - ai * (br * ci + bi * cr) := by
    simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    omega
  have h2 : (ar * br - ai * bi) * ci + (ar * bi + ai * br) * cr =
      ar * (br * ci + bi * cr) + ai * (br * cr - bi * ci) := by
    simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    omega
  rw [h1, h2]

private theorem gMul_one_left (a : GaussInt) : gMul gOne a = a := by
  cases a with | mk ar ai =>
  unfold gMul gOne
  simp

private theorem gMul_one_right (a : GaussInt) : gMul a gOne = a := by
  rw [gMul_comm, gMul_one_left]

private theorem gMul_cancel_right {x y z : GaussInt}
    (hinv : ∃ inv : GaussInt, gMul z inv = gOne)
    (h : gMul x z = gMul y z) : x = y := by
  rcases hinv with ⟨inv, hi⟩
  have h1 := congrArg (fun w => gMul w inv) h
  rw [gMul_assoc, gMul_assoc, hi, gMul_one_right, gMul_one_right] at h1
  exact h1

private theorem dsCocycle_is_cocycle : IsZ2ThreeCocycle dsCocycle := by
  unfold IsZ2ThreeCocycle
  decide

private theorem dsCocycle_not_coboundary : ¬ IsZ2ThreeCoboundary dsCocycle := by
  rintro ⟨β, hinv, hcob⟩
  have h101 := hcob true false true
  have hw101 : dsCocycle true false true = gOne := rfl
  rw [hw101, gMul_one_left] at h101
  change gMul (β true true) (β true false) = gMul (β false true) (β true true) at h101
  rw [gMul_comm (β true true) (β true false)] at h101
  have hsym : β true false = β false true := gMul_cancel_right (hinv true true) h101
  have h111 := hcob true true true
  have hw111 : dsCocycle true true true = gNegOne := rfl
  rw [hw111] at h111
  change gMul (gMul gNegOne (β false true)) (β true true) =
         gMul (β true true) (β true false) at h111
  rw [hsym, gMul_comm (β true true) (β false true)] at h111
  have hstep1 : gMul gNegOne (β false true) = β false true :=
    gMul_cancel_right (hinv true true) h111
  have hstep2 : gMul gNegOne (β false true) = gMul gOne (β false true) := by
    rw [gMul_one_left]; exact hstep1
  have hcontra : gNegOne = gOne := gMul_cancel_right (hinv false true) hstep2
  exact absurd hcontra (by decide)

private theorem toric_ne_ds :
    ¬ ∃ (π : Fin 4 → Fin 4) (πinv : Fin 4 → Fin 4),
      (∀ a, πinv (π a) = a) ∧ (∀ a, π (πinv a) = a) ∧
      ∀ a : Fin 4, dsTwist (π a) = toricTwist a := by
  rintro ⟨π, _, _, _, hT⟩
  have h3 := hT ⟨3, by decide⟩
  have hval : toricTwist ⟨3, by decide⟩ = gNegOne := rfl
  rw [hval] at h3
  cases h : π ⟨3, by decide⟩ with
  | mk v hv =>
    rw [h] at h3
    match v with
    | 0 => simp [dsTwist, gOne, gNegOne] at h3
    | 1 => simp [dsTwist, gI, gNegOne] at h3
    | 2 => simp [dsTwist, gNegI, gNegOne] at h3
    | 3 => simp [dsTwist, gOne, gNegOne] at h3
    | _ + 4 => omega

end ModularZ2

/-! ### Part 4: Morita Non-Uniqueness (`Vec_{S_3}` vs. `Rep(S_3)`) -/

section MoritaS3

/-- Multiplication in `S_3 = Z/3 ⋊ Z/2` encoded as `k = 3 * s + r` (`s ∈ {0,1}`, `r ∈ {0,1,2}`):
    `(r1, s1) * (r2, s2) = (if s1 = 0 then (r1 + r2) % 3 else (r1 + (3 - r2) % 3) % 3, (s1 + s2) % 2)`. -/
private def s3Mul (a b : Fin 6) : Fin 6 :=
  let s1 := a.val / 3
  let r1 := a.val % 3
  let s2 := b.val / 3
  let r2 := b.val % 3
  let r := if s1 = 0 then (r1 + r2) % 3 else (r1 + (3 - r2) % 3) % 3
  let s := (s1 + s2) % 2
  ⟨3 * s + r, by
    have hr : r < 3 := by dsimp [r]; split <;> omega
    have hs : s < 2 := by dsimp [s]; omega
    omega⟩

private def vecS3Ring : FusionRing 6 where
  unit := ⟨0, by decide⟩
  mult a b c := if s3Mul a b = c then 1 else 0
  unit_left := by decide
  unit_right := by decide
  assoc := by decide
  fpDim _ := 1
  fpDim_pos := by decide
  fpDim_mult := by decide

private def repS3Mult (a b c : Fin 3) : Nat :=
  match a.val, b.val, c.val with
  | 0, x, y => if x = y then 1 else 0
  | x, 0, y => if x = y then 1 else 0
  | 1, 1, 0 => 1
  | 1, 2, 2 => 1
  | 2, 1, 2 => 1
  | 2, 2, _ => 1
  | _, _, _ => 0

private def repS3Ring : FusionRing 3 where
  unit := ⟨0, by decide⟩
  mult := repS3Mult
  unit_left := by decide
  unit_right := by decide
  assoc := by decide
  fpDim a := match a.val with | 0 => 1 | 1 => 1 | _ => 2
  fpDim_pos := by decide
  fpDim_mult := by decide

private theorem no_bij_fin6_fin3 :
    ¬ ∃ (f : Fin 6 → Fin 3) (g : Fin 3 → Fin 6),
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  rintro ⟨f, g, hgf, _⟩
  have hinj : ∀ x y : Fin 6, f x = f y → x = y := by
    intro x y h
    have := congrArg g h
    rw [hgf x, hgf y] at this
    exact this
  let a0 : Fin 6 := ⟨0, by decide⟩
  let a1 : Fin 6 := ⟨1, by decide⟩
  let a2 : Fin 6 := ⟨2, by decide⟩
  let a3 : Fin 6 := ⟨3, by decide⟩
  have h01 : f a0 ≠ f a1 := fun h => absurd (hinj a0 a1 h) (by decide)
  have h02 : f a0 ≠ f a2 := fun h => absurd (hinj a0 a2 h) (by decide)
  have h03 : f a0 ≠ f a3 := fun h => absurd (hinj a0 a3 h) (by decide)
  have h12 : f a1 ≠ f a2 := fun h => absurd (hinj a1 a2 h) (by decide)
  have h13 : f a1 ≠ f a3 := fun h => absurd (hinj a1 a3 h) (by decide)
  have h23 : f a2 ≠ f a3 := fun h => absurd (hinj a2 a3 h) (by decide)
  have ne01 : (f a0).val ≠ (f a1).val := fun h => h01 (Fin.ext h)
  have ne02 : (f a0).val ≠ (f a2).val := fun h => h02 (Fin.ext h)
  have ne03 : (f a0).val ≠ (f a3).val := fun h => h03 (Fin.ext h)
  have ne12 : (f a1).val ≠ (f a2).val := fun h => h12 (Fin.ext h)
  have ne13 : (f a1).val ≠ (f a3).val := fun h => h13 (Fin.ext h)
  have ne23 : (f a2).val ≠ (f a3).val := fun h => h23 (Fin.ext h)
  have hv0 : (f a0).val < 3 := (f a0).isLt
  have hv1 : (f a1).val < 3 := (f a1).isLt
  have hv2 : (f a2).val < 3 := (f a2).isLt
  have hv3 : (f a3).val < 3 := (f a3).isLt
  omega

end MoritaS3

/-! ### Main Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_404588.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C
    exact ⟨mkDrinfeldCenterBraiding C⟩
  · refine ⟨by decide, by decide, by decide⟩
  · refine ⟨dsCocycle_is_cocycle, dsCocycle_not_coboundary, by decide, by decide, toric_ne_ds⟩
  · exact ⟨vecS3Ring, repS3Ring, by decide, by decide, by decide, no_bij_fin6_fin3⟩
