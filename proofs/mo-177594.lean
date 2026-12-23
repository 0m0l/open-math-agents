import OMAStatements.S_mo_177594

namespace OMA.P_mo_177594

open OMA.S_mo_177594

/-! ### Part 1: Kelly Coherence Lemmas & Fox's Theorem (`CComon(C)` is Cartesian) -/

private theorem cancel_left_iso {C : SymMonCat} {X Y Z : C.Obj}
    (i : C.Hom X Y) (inv : C.Hom Y X) (hi : C.comp inv i = C.id Y)
    {f g : C.Hom Y Z} (h : C.comp i f = C.comp i g) : f = g := by
  calc f = C.comp (C.id Y) f := (C.id_comp f).symm
    _ = C.comp (C.comp inv i) f := by rw [hi]
    _ = C.comp inv (C.comp i f) := C.assoc inv i f
    _ = C.comp inv (C.comp i g) := by rw [h]
    _ = C.comp (C.comp inv i) g := (C.assoc inv i g).symm
    _ = C.comp (C.id Y) g := by rw [hi]
    _ = g := C.id_comp g

private theorem cancel_right_iso {C : SymMonCat} {X Y Z : C.Obj}
    (i : C.Hom Y Z) (inv : C.Hom Z Y) (hi : C.comp i inv = C.id Y)
    {f g : C.Hom X Y} (h : C.comp f i = C.comp g i) : f = g := by
  calc f = C.comp f (C.id Y) := (C.comp_id f).symm
    _ = C.comp f (C.comp i inv) := by rw [hi]
    _ = C.comp (C.comp f i) inv := (C.assoc f i inv).symm
    _ = C.comp (C.comp g i) inv := by rw [h]
    _ = C.comp g (C.comp i inv) := C.assoc g i inv
    _ = C.comp g (C.id Y) := by rw [hi]
    _ = g := C.comp_id g

private theorem cancel_tensor_unit_left {C : SymMonCat} {A B : C.Obj}
    {f g : C.Hom A B} (h : C.tensorHom (C.id C.unit) f = C.tensorHom (C.id C.unit) g) :
    f = g := by
  apply cancel_left_iso (C.leftUnitor A) (C.leftUnitorInv A) (C.leftUnitor_inv_left A)
  rw [← C.leftUnitor_nat f, ← C.leftUnitor_nat g, h]

private theorem cancel_tensor_unit_right {C : SymMonCat} {A B : C.Obj}
    {f g : C.Hom A B} (h : C.tensorHom f (C.id C.unit) = C.tensorHom g (C.id C.unit)) :
    f = g := by
  apply cancel_left_iso (C.rightUnitor A) (C.rightUnitorInv A) (C.rightUnitor_inv_left A)
  rw [← C.rightUnitor_nat f, ← C.rightUnitor_nat g, h]

private theorem assocInv_nat {C : SymMonCat} {A A' B B' C₀ C₀' : C.Obj}
    (f : C.Hom A A') (g : C.Hom B B') (h : C.Hom C₀ C₀') :
    C.comp (C.tensorHom f (C.tensorHom g h)) (C.assocInv A' B' C₀') =
      C.comp (C.assocInv A B C₀) (C.tensorHom (C.tensorHom f g) h) := by
  apply cancel_left_iso (C.assocIso A B C₀) (C.assocInv A B C₀) (C.assoc_inv_left A B C₀)
  rw [← C.assoc, ← C.assoc_nat, C.assoc, C.assoc_inv_right, C.comp_id,
      ← C.assoc, C.assoc_inv_right, C.id_comp]

private theorem leftUnitor_tensor_eq (C : SymMonCat) (B D : C.Obj) :
    C.comp (C.assocIso C.unit B D) (C.leftUnitor (C.tensorObj B D)) =
      C.tensorHom (C.leftUnitor B) (C.id D) := by
  apply cancel_tensor_unit_left
  apply cancel_left_iso (C.assocIso C.unit (C.tensorObj C.unit B) D)
    (C.assocInv C.unit (C.tensorObj C.unit B) D) (C.assoc_inv_left _ _ _)
  apply cancel_left_iso (C.tensorHom (C.assocIso C.unit C.unit B) (C.id D))
    (C.tensorHom (C.assocInv C.unit C.unit B) (C.id D))
    (by rw [← C.tensor_comp, C.assoc_inv_left, C.id_comp, C.tensor_id])
  have hp := C.pentagon C.unit C.unit B D
  calc C.comp (C.tensorHom (C.assocIso C.unit C.unit B) (C.id D))
        (C.comp (C.assocIso C.unit (C.tensorObj C.unit B) D)
          (C.tensorHom (C.id C.unit) (C.comp (C.assocIso C.unit B D) (C.leftUnitor (C.tensorObj B D)))))
      = C.comp (C.tensorHom (C.assocIso C.unit C.unit B) (C.id D))
          (C.comp (C.assocIso C.unit (C.tensorObj C.unit B) D)
            (C.comp (C.tensorHom (C.id C.unit) (C.assocIso C.unit B D))
              (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj B D))))) := by
        rw [← C.tensor_comp, C.id_comp]
    _ = C.comp (C.comp (C.tensorHom (C.assocIso C.unit C.unit B) (C.id D))
          (C.comp (C.assocIso C.unit (C.tensorObj C.unit B) D)
            (C.tensorHom (C.id C.unit) (C.assocIso C.unit B D))))
          (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj B D))) := by
        rw [C.assoc, C.assoc]
    _ = C.comp (C.comp (C.assocIso (C.tensorObj C.unit C.unit) B D)
          (C.assocIso C.unit C.unit (C.tensorObj B D)))
          (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj B D))) := by
        rw [hp]
    _ = C.comp (C.assocIso (C.tensorObj C.unit C.unit) B D)
          (C.comp (C.assocIso C.unit C.unit (C.tensorObj B D))
            (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj B D)))) := C.assoc _ _ _
    _ = C.comp (C.assocIso (C.tensorObj C.unit C.unit) B D)
          (C.tensorHom (C.rightUnitor C.unit) (C.id (C.tensorObj B D))) := by
        rw [C.triangle C.unit (C.tensorObj B D)]
    _ = C.comp (C.assocIso (C.tensorObj C.unit C.unit) B D)
          (C.tensorHom (C.rightUnitor C.unit) (C.tensorHom (C.id B) (C.id D))) := by
        rw [C.tensor_id]
    _ = C.comp (C.tensorHom (C.tensorHom (C.rightUnitor C.unit) (C.id B)) (C.id D))
          (C.assocIso C.unit B D) := (C.assoc_nat (C.rightUnitor C.unit) (C.id B) (C.id D)).symm
    _ = C.comp (C.tensorHom (C.comp (C.assocIso C.unit C.unit B)
          (C.tensorHom (C.id C.unit) (C.leftUnitor B))) (C.id D))
          (C.assocIso C.unit B D) := by
        rw [C.triangle C.unit B]
    _ = C.comp (C.comp (C.tensorHom (C.assocIso C.unit C.unit B) (C.id D))
          (C.tensorHom (C.tensorHom (C.id C.unit) (C.leftUnitor B)) (C.id D)))
          (C.assocIso C.unit B D) := by
        rw [← C.tensor_comp, C.id_comp]
    _ = C.comp (C.tensorHom (C.assocIso C.unit C.unit B) (C.id D))
          (C.comp (C.tensorHom (C.tensorHom (C.id C.unit) (C.leftUnitor B)) (C.id D))
            (C.assocIso C.unit B D)) := C.assoc _ _ _
    _ = C.comp (C.tensorHom (C.assocIso C.unit C.unit B) (C.id D))
          (C.comp (C.assocIso C.unit (C.tensorObj C.unit B) D)
            (C.tensorHom (C.id C.unit) (C.tensorHom (C.leftUnitor B) (C.id D)))) := by
        rw [C.assoc_nat (C.id C.unit) (C.leftUnitor B) (C.id D)]

private theorem rightUnitor_tensor_eq (C : SymMonCat) (A B : C.Obj) :
    C.comp (C.assocIso A B C.unit) (C.tensorHom (C.id A) (C.rightUnitor B)) =
      C.rightUnitor (C.tensorObj A B) := by
  apply cancel_tensor_unit_right
  apply cancel_right_iso (C.assocIso A B C.unit) (C.assocInv A B C.unit) (C.assoc_inv_right _ _ _)
  have hp := C.pentagon A B C.unit C.unit
  calc C.comp (C.tensorHom (C.comp (C.assocIso A B C.unit)
          (C.tensorHom (C.id A) (C.rightUnitor B))) (C.id C.unit))
        (C.assocIso A B C.unit)
      = C.comp (C.comp (C.tensorHom (C.assocIso A B C.unit) (C.id C.unit))
          (C.tensorHom (C.tensorHom (C.id A) (C.rightUnitor B)) (C.id C.unit)))
          (C.assocIso A B C.unit) := by
        rw [← C.tensor_comp, C.id_comp]
    _ = C.comp (C.tensorHom (C.assocIso A B C.unit) (C.id C.unit))
          (C.comp (C.tensorHom (C.tensorHom (C.id A) (C.rightUnitor B)) (C.id C.unit))
            (C.assocIso A B C.unit)) := C.assoc _ _ _
    _ = C.comp (C.tensorHom (C.assocIso A B C.unit) (C.id C.unit))
          (C.comp (C.assocIso A (C.tensorObj B C.unit) C.unit)
            (C.tensorHom (C.id A) (C.tensorHom (C.rightUnitor B) (C.id C.unit)))) := by
        rw [C.assoc_nat (C.id A) (C.rightUnitor B) (C.id C.unit)]
    _ = C.comp (C.tensorHom (C.assocIso A B C.unit) (C.id C.unit))
          (C.comp (C.assocIso A (C.tensorObj B C.unit) C.unit)
            (C.tensorHom (C.id A) (C.comp (C.assocIso B C.unit C.unit)
              (C.tensorHom (C.id B) (C.leftUnitor C.unit))))) := by
        rw [C.triangle B C.unit]
    _ = C.comp (C.comp (C.tensorHom (C.assocIso A B C.unit) (C.id C.unit))
          (C.comp (C.assocIso A (C.tensorObj B C.unit) C.unit)
            (C.tensorHom (C.id A) (C.assocIso B C.unit C.unit))))
          (C.tensorHom (C.id A) (C.tensorHom (C.id B) (C.leftUnitor C.unit))) := by
        rw [C.assoc, C.assoc, ← C.tensor_comp, C.id_comp]
    _ = C.comp (C.comp (C.assocIso (C.tensorObj A B) C.unit C.unit)
          (C.assocIso A B (C.tensorObj C.unit C.unit)))
          (C.tensorHom (C.id A) (C.tensorHom (C.id B) (C.leftUnitor C.unit))) := by
        rw [hp]
    _ = C.comp (C.assocIso (C.tensorObj A B) C.unit C.unit)
          (C.comp (C.assocIso A B (C.tensorObj C.unit C.unit))
            (C.tensorHom (C.id A) (C.tensorHom (C.id B) (C.leftUnitor C.unit)))) := C.assoc _ _ _
    _ = C.comp (C.assocIso (C.tensorObj A B) C.unit C.unit)
          (C.comp (C.tensorHom (C.tensorHom (C.id A) (C.id B)) (C.leftUnitor C.unit))
            (C.assocIso A B C.unit)) := by
        rw [← C.assoc_nat (C.id A) (C.id B) (C.leftUnitor C.unit)]
    _ = C.comp (C.comp (C.assocIso (C.tensorObj A B) C.unit C.unit)
          (C.tensorHom (C.id (C.tensorObj A B)) (C.leftUnitor C.unit)))
          (C.assocIso A B C.unit) := by
        rw [C.tensor_id, C.assoc]
    _ = C.comp (C.tensorHom (C.rightUnitor (C.tensorObj A B)) (C.id C.unit))
          (C.assocIso A B C.unit) := by
        rw [C.triangle (C.tensorObj A B) C.unit]

private theorem leftUnitor_unit_eq_rightUnitor_unit (C : SymMonCat) :
    C.leftUnitor C.unit = C.rightUnitor C.unit := by
  apply cancel_tensor_unit_right
  have h1 : C.tensorHom (C.id C.unit) (C.leftUnitor C.unit) =
      C.leftUnitor (C.tensorObj C.unit C.unit) := by
    apply cancel_right_iso (C.leftUnitor C.unit) (C.leftUnitorInv C.unit)
      (C.leftUnitor_inv_right C.unit)
    exact C.leftUnitor_nat (C.leftUnitor C.unit)
  calc C.tensorHom (C.leftUnitor C.unit) (C.id C.unit)
      = C.comp (C.assocIso C.unit C.unit C.unit) (C.leftUnitor (C.tensorObj C.unit C.unit)) :=
        (leftUnitor_tensor_eq C C.unit C.unit).symm
    _ = C.comp (C.assocIso C.unit C.unit C.unit)
          (C.tensorHom (C.id C.unit) (C.leftUnitor C.unit)) := by rw [h1]
    _ = C.tensorHom (C.rightUnitor C.unit) (C.id C.unit) := C.triangle C.unit C.unit

private theorem braid_leftUnitor (C : SymMonCat) (A : C.Obj) :
    C.comp (C.braid A C.unit) (C.leftUnitor A) = C.rightUnitor A := by
  apply cancel_tensor_unit_right
  apply cancel_right_iso (C.braid A C.unit) (C.braid C.unit A) (C.braid_inv A C.unit)
  have hh := C.hexagon A C.unit C.unit
  calc C.comp (C.tensorHom (C.comp (C.braid A C.unit) (C.leftUnitor A)) (C.id C.unit))
        (C.braid A C.unit)
      = C.comp (C.comp (C.tensorHom (C.braid A C.unit) (C.id C.unit))
          (C.tensorHom (C.leftUnitor A) (C.id C.unit))) (C.braid A C.unit) := by
        rw [← C.tensor_comp, C.id_comp]
    _ = C.comp (C.tensorHom (C.braid A C.unit) (C.id C.unit))
          (C.comp (C.assocIso C.unit A C.unit)
            (C.comp (C.leftUnitor (C.tensorObj A C.unit)) (C.braid A C.unit))) := by
        rw [← leftUnitor_tensor_eq C A C.unit, C.assoc, C.assoc]
    _ = C.comp (C.tensorHom (C.braid A C.unit) (C.id C.unit))
          (C.comp (C.assocIso C.unit A C.unit)
            (C.comp (C.tensorHom (C.id C.unit) (C.braid A C.unit))
              (C.leftUnitor (C.tensorObj C.unit A)))) := by
        rw [C.leftUnitor_nat (C.braid A C.unit)]
    _ = C.comp (C.comp (C.tensorHom (C.braid A C.unit) (C.id C.unit))
          (C.comp (C.assocIso C.unit A C.unit)
            (C.tensorHom (C.id C.unit) (C.braid A C.unit))))
          (C.leftUnitor (C.tensorObj C.unit A)) := by
        rw [C.assoc, C.assoc]
    _ = C.comp (C.comp (C.assocIso A C.unit C.unit)
          (C.comp (C.braid A (C.tensorObj C.unit C.unit)) (C.assocIso C.unit C.unit A)))
          (C.leftUnitor (C.tensorObj C.unit A)) := by
        rw [← hh]
    _ = C.comp (C.assocIso A C.unit C.unit)
          (C.comp (C.braid A (C.tensorObj C.unit C.unit))
            (C.comp (C.assocIso C.unit C.unit A) (C.leftUnitor (C.tensorObj C.unit A)))) := by
        rw [C.assoc, C.assoc]
    _ = C.comp (C.assocIso A C.unit C.unit)
          (C.comp (C.braid A (C.tensorObj C.unit C.unit))
            (C.tensorHom (C.leftUnitor C.unit) (C.id A))) := by
        rw [leftUnitor_tensor_eq C C.unit A]
    _ = C.comp (C.assocIso A C.unit C.unit)
          (C.comp (C.tensorHom (C.id A) (C.leftUnitor C.unit)) (C.braid A C.unit)) := by
        rw [← C.braid_nat (C.id A) (C.leftUnitor C.unit)]
    _ = C.comp (C.comp (C.assocIso A C.unit C.unit)
          (C.tensorHom (C.id A) (C.leftUnitor C.unit))) (C.braid A C.unit) :=
        (C.assoc _ _ _).symm
    _ = C.comp (C.tensorHom (C.rightUnitor A) (C.id C.unit)) (C.braid A C.unit) := by
        rw [C.triangle A C.unit]

private theorem braid_rightUnitor (C : SymMonCat) (A : C.Obj) :
    C.comp (C.braid C.unit A) (C.rightUnitor A) = C.leftUnitor A := by
  rw [← braid_leftUnitor C A, ← C.assoc, C.braid_inv, C.id_comp]

private theorem braid_unit_unit (C : SymMonCat) :
    C.braid C.unit C.unit = C.id (C.tensorObj C.unit C.unit) := by
  apply cancel_right_iso (C.leftUnitor C.unit) (C.leftUnitorInv C.unit)
    (C.leftUnitor_inv_right C.unit)
  rw [braid_leftUnitor C C.unit, C.id_comp, leftUnitor_unit_eq_rightUnitor_unit C]

private theorem hexagon_inv (C : SymMonCat) (A B D : C.Obj) :
    C.comp (C.assocInv A B D) (C.comp (C.braid (C.tensorObj A B) D) (C.assocInv D A B)) =
      C.comp (C.tensorHom (C.id A) (C.braid B D))
        (C.comp (C.assocInv A D B) (C.tensorHom (C.braid A D) (C.id B))) := by
  apply cancel_left_iso (C.assocIso A B D) (C.assocInv A B D) (C.assoc_inv_left A B D)
  apply cancel_left_iso (C.braid D (C.tensorObj A B)) (C.braid (C.tensorObj A B) D)
    (C.braid_inv (C.tensorObj A B) D)
  apply cancel_left_iso (C.assocIso D A B) (C.assocInv D A B) (C.assoc_inv_left D A B)
  have hL :
      C.comp (C.assocIso D A B)
        (C.comp (C.braid D (C.tensorObj A B))
          (C.comp (C.assocIso A B D)
            (C.comp (C.assocInv A B D)
              (C.comp (C.braid (C.tensorObj A B) D) (C.assocInv D A B))))) =
      C.id (C.tensorObj (C.tensorObj D A) B) := by
    rw [← C.assoc (C.assocIso A B D), C.assoc_inv_right, C.id_comp,
        ← C.assoc (C.braid D _), C.braid_inv, C.id_comp, C.assoc_inv_right]
  have hR :
      C.comp (C.assocIso D A B)
        (C.comp (C.braid D (C.tensorObj A B))
          (C.comp (C.assocIso A B D)
            (C.comp (C.tensorHom (C.id A) (C.braid B D))
              (C.comp (C.assocInv A D B) (C.tensorHom (C.braid A D) (C.id B)))))) =
      C.id (C.tensorObj (C.tensorObj D A) B) := by
    calc C.comp (C.assocIso D A B)
          (C.comp (C.braid D (C.tensorObj A B))
            (C.comp (C.assocIso A B D)
              (C.comp (C.tensorHom (C.id A) (C.braid B D))
                (C.comp (C.assocInv A D B) (C.tensorHom (C.braid A D) (C.id B))))))
        = C.comp (C.comp (C.assocIso D A B)
            (C.comp (C.braid D (C.tensorObj A B)) (C.assocIso A B D)))
            (C.comp (C.tensorHom (C.id A) (C.braid B D))
              (C.comp (C.assocInv A D B) (C.tensorHom (C.braid A D) (C.id B)))) := by
          rw [C.assoc, C.assoc]
      _ = C.comp (C.comp (C.tensorHom (C.braid D A) (C.id B))
            (C.comp (C.assocIso A D B) (C.tensorHom (C.id A) (C.braid D B))))
            (C.comp (C.tensorHom (C.id A) (C.braid B D))
              (C.comp (C.assocInv A D B) (C.tensorHom (C.braid A D) (C.id B)))) := by
          rw [C.hexagon D A B]
      _ = C.id (C.tensorObj (C.tensorObj D A) B) := by
          rw [C.assoc, C.assoc, ← C.assoc (C.tensorHom (C.id A) (C.braid D B)),
              ← C.tensor_comp, C.id_comp, C.braid_inv, C.tensor_id, C.id_comp,
              ← C.assoc (C.assocIso A D B), C.assoc_inv_right, C.id_comp,
              ← C.tensor_comp, C.braid_inv, C.id_comp, C.tensor_id]
  exact hL.trans hR.symm

private theorem pentagon_inv (C : SymMonCat) (A B D E : C.Obj) :
    C.comp (C.tensorHom (C.id A) (C.assocInv B D E))
      (C.comp (C.assocInv A (C.tensorObj B D) E) (C.tensorHom (C.assocInv A B D) (C.id E))) =
      C.comp (C.assocInv A B (C.tensorObj D E)) (C.assocInv (C.tensorObj A B) D E) := by
  apply cancel_left_iso (C.assocIso A B (C.tensorObj D E))
    (C.assocInv A B (C.tensorObj D E)) (C.assoc_inv_left _ _ _)
  apply cancel_left_iso (C.assocIso (C.tensorObj A B) D E)
    (C.assocInv (C.tensorObj A B) D E) (C.assoc_inv_left _ _ _)
  rw [← C.assoc, ← C.pentagon A B D E, C.assoc, C.assoc,
      ← C.assoc (C.tensorHom (C.id A) (C.assocIso B D E)), ← C.tensor_comp,
      C.id_comp, C.assoc_inv_right, C.tensor_id, C.id_comp,
      ← C.assoc (C.assocIso A (C.tensorObj B D) E), C.assoc_inv_right, C.id_comp,
      ← C.tensor_comp, C.assoc_inv_right, C.id_comp, C.tensor_id,
      ← C.assoc (C.assocIso A B (C.tensorObj D E)), C.assoc_inv_right, C.id_comp,
      C.assoc_inv_right]

/-- The middle-four interchange isomorphism `(W ⊗ X) ⊗ (Y ⊗ Z) ⟶ (W ⊗ Y) ⊗ (X ⊗ Z)`. -/
private def middleFour (C : SymMonCat) (W X Y Z : C.Obj) :
    C.Hom (C.tensorObj (C.tensorObj W X) (C.tensorObj Y Z))
          (C.tensorObj (C.tensorObj W Y) (C.tensorObj X Z)) :=
  C.comp (C.assocIso W X (C.tensorObj Y Z))
    (C.comp (C.tensorHom (C.id W)
      (C.comp (C.assocInv X Y Z)
        (C.comp (C.tensorHom (C.braid X Y) (C.id Z)) (C.assocIso Y X Z))))
      (C.assocInv W Y (C.tensorObj X Z)))

private theorem middleFour_nat (C : SymMonCat) {W W' X X' Y Y' Z Z' : C.Obj}
    (f : C.Hom W W') (g : C.Hom X X') (h : C.Hom Y Y') (k : C.Hom Z Z') :
    C.comp (C.tensorHom (C.tensorHom f g) (C.tensorHom h k)) (middleFour C W' X' Y' Z') =
      C.comp (middleFour C W X Y Z) (C.tensorHom (C.tensorHom f h) (C.tensorHom g k)) := by
  unfold middleFour
  rw [← C.assoc, C.assoc_nat f g (C.tensorHom h k), C.assoc, ← C.assoc (C.tensorHom f _),
      ← C.tensor_comp, C.comp_id]
  have hmid :
      C.comp (C.tensorHom g (C.tensorHom h k))
        (C.comp (C.assocInv X' Y' Z')
          (C.comp (C.tensorHom (C.braid X' Y') (C.id Z')) (C.assocIso Y' X' Z'))) =
      C.comp
        (C.comp (C.assocInv X Y Z)
          (C.comp (C.tensorHom (C.braid X Y) (C.id Z)) (C.assocIso Y X Z)))
        (C.tensorHom h (C.tensorHom g k)) := by
    rw [← C.assoc, assocInv_nat g h k, C.assoc, ← C.assoc (C.tensorHom (C.tensorHom g h) k),
        ← C.tensor_comp, C.braid_nat g h, C.comp_id, ← C.id_comp k, C.tensor_comp, C.assoc,
        C.assoc_nat h g k, ← C.assoc, ← C.assoc, C.assoc (C.assocInv X Y Z), C.id_comp]
  rw [hmid, ← C.id_comp f, C.tensor_comp, C.assoc, assocInv_nat f h (C.tensorHom g k),
      ← C.assoc, ← C.assoc, C.id_comp, C.assoc (C.assocIso W X (C.tensorObj Y Z))]

private theorem middleFour_proj_pair (C : SymMonCat) {W X Y Z : C.Obj}
    (εX : C.Hom X C.unit) (εY : C.Hom Y C.unit) :
    C.comp (middleFour C W X Y Z)
      (C.tensorHom
        (C.comp (C.tensorHom (C.id W) εY) (C.rightUnitor W))
        (C.comp (C.tensorHom εX (C.id Z)) (C.leftUnitor Z))) =
      C.tensorHom
        (C.comp (C.tensorHom (C.id W) εX) (C.rightUnitor W))
        (C.comp (C.tensorHom εY (C.id Z)) (C.leftUnitor Z)) := by
  have h1 := middleFour_nat C (C.id W) εX εY (C.id Z)
  have h2 :
      C.comp (middleFour C W C.unit C.unit Z)
        (C.tensorHom (C.rightUnitor W) (C.leftUnitor Z)) =
      C.tensorHom (C.rightUnitor W) (C.leftUnitor Z) := by
    unfold middleFour
    rw [braid_unit_unit C, C.tensor_id, C.id_comp, C.assoc_inv_left,
        C.tensor_id, C.id_comp, C.assoc, ← C.assoc, C.assoc_inv_right, C.id_comp]
  calc C.comp (middleFour C W X Y Z)
        (C.tensorHom
          (C.comp (C.tensorHom (C.id W) εY) (C.rightUnitor W))
          (C.comp (C.tensorHom εX (C.id Z)) (C.leftUnitor Z)))
      = C.comp (middleFour C W X Y Z)
          (C.comp (C.tensorHom (C.tensorHom (C.id W) εY) (C.tensorHom εX (C.id Z)))
            (C.tensorHom (C.rightUnitor W) (C.leftUnitor Z))) := by
        rw [C.tensor_comp]
    _ = C.comp (C.comp (middleFour C W X Y Z)
          (C.tensorHom (C.tensorHom (C.id W) εY) (C.tensorHom εX (C.id Z))))
          (C.tensorHom (C.rightUnitor W) (C.leftUnitor Z)) := (C.assoc _ _ _).symm
    _ = C.comp (C.comp (C.tensorHom (C.tensorHom (C.id W) εX) (C.tensorHom εY (C.id Z)))
          (middleFour C W C.unit C.unit Z))
          (C.tensorHom (C.rightUnitor W) (C.leftUnitor Z)) := by rw [← h1]
    _ = C.comp (C.tensorHom (C.tensorHom (C.id W) εX) (C.tensorHom εY (C.id Z)))
          (C.comp (middleFour C W C.unit C.unit Z)
            (C.tensorHom (C.rightUnitor W) (C.leftUnitor Z))) := C.assoc _ _ _
    _ = C.comp (C.tensorHom (C.tensorHom (C.id W) εX) (C.tensorHom εY (C.id Z)))
          (C.tensorHom (C.rightUnitor W) (C.leftUnitor Z)) := by rw [h2]
    _ = C.tensorHom
          (C.comp (C.tensorHom (C.id W) εX) (C.rightUnitor W))
          (C.comp (C.tensorHom εY (C.id Z)) (C.leftUnitor Z)) := (C.tensor_comp _ _ _ _).symm

private theorem middleFour_counit_left (C : SymMonCat) {W X Y Z : C.Obj}
    (εW : C.Hom W C.unit) (εY : C.Hom Y C.unit) :
    C.comp (middleFour C W X Y Z)
      (C.comp (C.tensorHom (C.comp (C.tensorHom εW εY) (C.leftUnitor C.unit))
        (C.id (C.tensorObj X Z))) (C.leftUnitor (C.tensorObj X Z))) =
      C.tensorHom
        (C.comp (C.tensorHom εW (C.id X)) (C.leftUnitor X))
        (C.comp (C.tensorHom εY (C.id Z)) (C.leftUnitor Z)) := by
  have h1 := middleFour_nat C εW (C.id X) εY (C.id Z)
  have h2 :
      C.comp (middleFour C C.unit X C.unit Z)
        (C.comp (C.tensorHom (C.leftUnitor C.unit) (C.id (C.tensorObj X Z)))
          (C.leftUnitor (C.tensorObj X Z))) =
      C.tensorHom (C.leftUnitor X) (C.leftUnitor Z) := by
    unfold middleFour
    rw [C.assoc, C.assoc]
    have hstep1 :
        C.comp (C.assocInv C.unit C.unit (C.tensorObj X Z))
          (C.comp (C.tensorHom (C.leftUnitor C.unit) (C.id (C.tensorObj X Z)))
            (C.leftUnitor (C.tensorObj X Z))) =
        C.comp (C.leftUnitor (C.tensorObj C.unit (C.tensorObj X Z)))
          (C.leftUnitor (C.tensorObj X Z)) := by
      rw [← leftUnitor_tensor_eq C C.unit (C.tensorObj X Z), C.assoc (C.assocIso C.unit C.unit _),
          ← C.assoc (C.assocInv C.unit C.unit _), C.assoc_inv_left, C.id_comp]
    rw [hstep1]
    rw [← C.assoc (C.tensorHom (C.id C.unit) _), C.leftUnitor_nat, C.assoc]
    have hstep2 :
        C.comp (C.tensorHom (C.braid X C.unit) (C.id Z))
          (C.comp (C.assocIso C.unit X Z) (C.leftUnitor (C.tensorObj X Z))) =
        C.tensorHom (C.rightUnitor X) (C.id Z) := by
      rw [leftUnitor_tensor_eq C X Z, ← C.tensor_comp, C.id_comp, braid_leftUnitor C X]
    rw [C.assoc (C.assocInv X C.unit Z), C.assoc (C.tensorHom (C.braid X C.unit) (C.id Z)), hstep2, ← C.triangle X Z,
        ← C.assoc (C.assocInv X C.unit Z), C.assoc_inv_left, C.id_comp]
    rw [← C.leftUnitor_nat (C.tensorHom (C.id X) (C.leftUnitor Z)), ← C.assoc]
    rw [← C.assoc_nat (C.id C.unit) (C.id X) (C.leftUnitor Z), C.assoc]
    rw [leftUnitor_tensor_eq C X Z, ← C.tensor_comp, C.tensor_id, C.id_comp, C.comp_id]
  calc C.comp (middleFour C W X Y Z)
        (C.comp (C.tensorHom (C.comp (C.tensorHom εW εY) (C.leftUnitor C.unit))
          (C.id (C.tensorObj X Z))) (C.leftUnitor (C.tensorObj X Z)))
      = C.comp (C.comp (middleFour C W X Y Z)
          (C.tensorHom (C.tensorHom εW εY) (C.tensorHom (C.id X) (C.id Z))))
          (C.comp (C.tensorHom (C.leftUnitor C.unit) (C.id (C.tensorObj X Z)))
            (C.leftUnitor (C.tensorObj X Z))) := by
        rw [C.tensor_id, C.assoc (middleFour C W X Y Z),
            ← C.assoc (C.tensorHom (C.tensorHom εW εY) _), ← C.tensor_comp, C.id_comp]
    _ = C.comp (C.tensorHom (C.tensorHom εW (C.id X)) (C.tensorHom εY (C.id Z)))
          (C.comp (middleFour C C.unit X C.unit Z)
            (C.comp (C.tensorHom (C.leftUnitor C.unit) (C.id (C.tensorObj X Z)))
              (C.leftUnitor (C.tensorObj X Z)))) := by
        rw [← h1, C.assoc]
    _ = C.comp (C.tensorHom (C.tensorHom εW (C.id X)) (C.tensorHom εY (C.id Z)))
          (C.tensorHom (C.leftUnitor X) (C.leftUnitor Z)) := by rw [h2]
    _ = C.tensorHom
          (C.comp (C.tensorHom εW (C.id X)) (C.leftUnitor X))
          (C.comp (C.tensorHom εY (C.id Z)) (C.leftUnitor Z)) := (C.tensor_comp _ _ _ _).symm

private theorem middleFour_counit_right (C : SymMonCat) {W X Y Z : C.Obj}
    (εX : C.Hom X C.unit) (εZ : C.Hom Z C.unit) :
    C.comp (middleFour C W X Y Z)
      (C.comp (C.tensorHom (C.id (C.tensorObj W Y))
        (C.comp (C.tensorHom εX εZ) (C.leftUnitor C.unit))) (C.rightUnitor (C.tensorObj W Y))) =
      C.tensorHom
        (C.comp (C.tensorHom (C.id W) εX) (C.rightUnitor W))
        (C.comp (C.tensorHom (C.id Y) εZ) (C.rightUnitor Y)) := by
  have h1 := middleFour_nat C (C.id W) εX (C.id Y) εZ
  have h2 :
      C.comp (middleFour C W C.unit Y C.unit)
        (C.comp (C.tensorHom (C.id (C.tensorObj W Y)) (C.leftUnitor C.unit))
          (C.rightUnitor (C.tensorObj W Y))) =
      C.tensorHom (C.rightUnitor W) (C.rightUnitor Y) := by
    unfold middleFour
    rw [C.assoc, C.assoc]
    have hstep1 :
        C.comp (C.assocInv W Y (C.tensorObj C.unit C.unit))
          (C.comp (C.tensorHom (C.id (C.tensorObj W Y)) (C.leftUnitor C.unit))
            (C.rightUnitor (C.tensorObj W Y))) =
        C.comp (C.tensorHom (C.id W) (C.tensorHom (C.id Y) (C.leftUnitor C.unit)))
          (C.comp (C.assocInv W Y C.unit) (C.rightUnitor (C.tensorObj W Y))) := by
      rw [← C.assoc, ← C.tensor_id W Y, ← assocInv_nat (C.id W) (C.id Y) (C.leftUnitor C.unit),
          C.assoc]
    rw [hstep1]
    have hstep2 :
        C.comp (C.assocInv W Y C.unit) (C.rightUnitor (C.tensorObj W Y)) =
        C.tensorHom (C.id W) (C.rightUnitor Y) := by
      rw [← rightUnitor_tensor_eq C W Y, ← C.assoc, C.assoc_inv_left, C.id_comp]
    rw [hstep2, ← C.assoc, ← C.tensor_comp, C.id_comp, C.assoc, ← C.tensor_comp, C.id_comp]
    have hstep3 :
        C.comp (C.assocIso Y C.unit C.unit)
          (C.comp (C.tensorHom (C.id Y) (C.leftUnitor C.unit)) (C.rightUnitor Y)) =
        C.comp (C.tensorHom (C.rightUnitor Y) (C.id C.unit)) (C.rightUnitor Y) := by
      rw [← C.assoc, C.triangle Y C.unit]
    rw [C.assoc, C.assoc, hstep3]
    have hstep4 :
        C.comp (C.tensorHom (C.braid C.unit Y) (C.id C.unit))
          (C.comp (C.tensorHom (C.rightUnitor Y) (C.id C.unit)) (C.rightUnitor Y)) =
        C.comp (C.tensorHom (C.leftUnitor Y) (C.id C.unit)) (C.rightUnitor Y) := by
      rw [← C.assoc, ← C.tensor_comp, C.id_comp, braid_rightUnitor C Y]
    rw [hstep4]
    rw [C.rightUnitor_nat (C.leftUnitor Y), ← C.assoc]
    have hstep5 :
        C.comp (C.assocInv C.unit Y C.unit) (C.rightUnitor (C.tensorObj C.unit Y)) =
        C.tensorHom (C.id C.unit) (C.rightUnitor Y) := by
      rw [← rightUnitor_tensor_eq C C.unit Y, ← C.assoc, C.assoc_inv_left, C.id_comp]
    rw [hstep5, C.leftUnitor_nat (C.rightUnitor Y)]
    rw [← C.id_comp (C.id W), C.tensor_comp, ← C.assoc, C.triangle W (C.tensorObj Y C.unit),
        ← C.tensor_comp, C.comp_id, C.id_comp]
  calc C.comp (middleFour C W X Y Z)
        (C.comp (C.tensorHom (C.id (C.tensorObj W Y))
          (C.comp (C.tensorHom εX εZ) (C.leftUnitor C.unit))) (C.rightUnitor (C.tensorObj W Y)))
      = C.comp (C.comp (middleFour C W X Y Z)
          (C.tensorHom (C.tensorHom (C.id W) (C.id Y)) (C.tensorHom εX εZ)))
          (C.comp (C.tensorHom (C.id (C.tensorObj W Y)) (C.leftUnitor C.unit))
            (C.rightUnitor (C.tensorObj W Y))) := by
        rw [C.tensor_id, C.assoc (middleFour C W X Y Z),
            ← C.assoc (C.tensorHom (C.id (C.tensorObj W Y)) _), ← C.tensor_comp, C.id_comp]
    _ = C.comp (C.tensorHom (C.tensorHom (C.id W) εX) (C.tensorHom (C.id Y) εZ))
          (C.comp (middleFour C W C.unit Y C.unit)
            (C.comp (C.tensorHom (C.id (C.tensorObj W Y)) (C.leftUnitor C.unit))
              (C.rightUnitor (C.tensorObj W Y)))) := by
        rw [← h1, C.assoc]
    _ = C.comp (C.tensorHom (C.tensorHom (C.id W) εX) (C.tensorHom (C.id Y) εZ))
          (C.tensorHom (C.rightUnitor W) (C.rightUnitor Y)) := by rw [h2]
    _ = C.tensorHom
          (C.comp (C.tensorHom (C.id W) εX) (C.rightUnitor W))
          (C.comp (C.tensorHom (C.id Y) εZ) (C.rightUnitor Y)) := (C.tensor_comp _ _ _ _).symm

private theorem middleFour_braid (C : SymMonCat) (W X Y Z : C.Obj) :
    C.comp (middleFour C W X Y Z) (C.braid (C.tensorObj W Y) (C.tensorObj X Z)) =
      C.comp (C.tensorHom (C.braid W X) (C.braid Y Z)) (middleFour C X W Z Y) := by
  have hhex1 :
      C.braid (C.tensorObj W Y) (C.tensorObj X Z) =
      C.comp (C.assocIso W Y (C.tensorObj X Z))
        (C.comp (C.tensorHom (C.id W) (C.braid Y (C.tensorObj X Z)))
          (C.comp (C.assocInv W (C.tensorObj X Z) Y)
            (C.comp (C.tensorHom (C.braid W (C.tensorObj X Z)) (C.id Y))
              (C.assocIso (C.tensorObj X Z) W Y)))) := by
    apply cancel_left_iso (C.assocInv W Y (C.tensorObj X Z))
      (C.assocIso W Y (C.tensorObj X Z)) (C.assoc_inv_right _ _ _)
    apply cancel_right_iso (C.assocInv (C.tensorObj X Z) W Y)
      (C.assocIso (C.tensorObj X Z) W Y) (C.assoc_inv_left _ _ _)
    rw [C.assoc, hexagon_inv C W Y (C.tensorObj X Z)]
    rw [← C.assoc (C.assocInv W Y _), C.assoc_inv_left, C.id_comp,
        C.assoc, C.assoc, C.assoc, C.assoc_inv_right, C.comp_id]
  have hhex2 :
      C.comp (C.assocIso Y X Z) (C.braid Y (C.tensorObj X Z)) =
      C.comp (C.tensorHom (C.braid Y X) (C.id Z))
        (C.comp (C.assocIso X Y Z)
          (C.comp (C.tensorHom (C.id X) (C.braid Y Z)) (C.assocInv X Z Y))) := by
    apply cancel_right_iso (C.assocIso X Z Y) (C.assocInv X Z Y) (C.assoc_inv_right _ _ _)
    rw [C.assoc, C.hexagon Y X Z, C.assoc, C.assoc, C.assoc, C.assoc_inv_left, C.comp_id]
  have hhex3 :
      C.comp (C.assocIso W X Z) (C.braid W (C.tensorObj X Z)) =
      C.comp (C.tensorHom (C.braid W X) (C.id Z))
        (C.comp (C.assocIso X W Z)
          (C.comp (C.tensorHom (C.id X) (C.braid W Z)) (C.assocInv X Z W))) := by
    apply cancel_right_iso (C.assocIso X Z W) (C.assocInv X Z W) (C.assoc_inv_right _ _ _)
    rw [C.assoc, C.hexagon W X Z, C.assoc, C.assoc, C.assoc, C.assoc_inv_left, C.comp_id]
  have hlhs1 :
      C.comp (middleFour C W X Y Z) (C.braid (C.tensorObj W Y) (C.tensorObj X Z)) =
      C.comp (C.assocIso W X (C.tensorObj Y Z))
        (C.comp (C.tensorHom (C.id W)
          (C.comp (C.tensorHom (C.id X) (C.braid Y Z)) (C.assocInv X Z Y)))
          (C.comp (C.assocInv W (C.tensorObj X Z) Y)
            (C.comp (C.tensorHom (C.braid W (C.tensorObj X Z)) (C.id Y))
              (C.assocIso (C.tensorObj X Z) W Y)))) := by
    unfold middleFour
    rw [hhex1, C.assoc, C.assoc, ← C.assoc (C.assocInv W Y _), C.assoc_inv_left, C.id_comp,
        ← C.assoc (C.tensorHom (C.id W) _), ← C.tensor_comp, C.id_comp,
        C.assoc, C.assoc, hhex2, ← C.assoc (C.tensorHom (C.braid X Y) _),
        ← C.tensor_comp, C.braid_inv, C.id_comp, C.tensor_id, C.id_comp,
        ← C.assoc (C.assocInv X Y Z), C.assoc_inv_left, C.id_comp]
  rw [hlhs1]
  have hpull1 :
      C.comp (C.assocIso W X (C.tensorObj Y Z))
        (C.tensorHom (C.id W) (C.tensorHom (C.id X) (C.braid Y Z))) =
      C.comp (C.tensorHom (C.id (C.tensorObj W X)) (C.braid Y Z))
        (C.assocIso W X (C.tensorObj Z Y)) := by
    rw [← C.tensor_id W X, ← C.assoc_nat (C.id W) (C.id X) (C.braid Y Z)]
  have hpent1 :
      C.comp (C.assocIso W X (C.tensorObj Z Y))
        (C.comp (C.tensorHom (C.id W) (C.assocInv X Z Y)) (C.assocInv W (C.tensorObj X Z) Y)) =
      C.comp (C.assocInv (C.tensorObj W X) Z Y) (C.tensorHom (C.assocIso W X Z) (C.id Y)) := by
    apply cancel_right_iso (C.tensorHom (C.assocInv W X Z) (C.id Y))
      (C.tensorHom (C.assocIso W X Z) (C.id Y))
      (by rw [← C.tensor_comp, C.assoc_inv_left, C.id_comp, C.tensor_id])
    rw [C.assoc (C.assocInv (C.tensorObj W X) Z Y), ← C.tensor_comp, C.assoc_inv_right,
        C.id_comp, C.tensor_id, C.comp_id,
        C.assoc, C.assoc, pentagon_inv C W X Z Y, ← C.assoc, C.assoc_inv_right, C.id_comp]
  rw [← C.id_comp (C.id W), C.tensor_comp, C.assoc, ← C.assoc (C.assocIso W X _), hpull1,
      C.assoc, ← C.assoc (C.tensorHom (C.id W) (C.assocInv X Z Y)),
      ← C.assoc (C.assocIso W X _), hpent1]
  rw [C.assoc, ← C.assoc (C.tensorHom (C.assocIso W X Z) _), ← C.tensor_comp, C.id_comp, hhex3]
  have hpull2 :
      C.comp (C.assocInv (C.tensorObj W X) Z Y)
        (C.tensorHom (C.tensorHom (C.braid W X) (C.id Z)) (C.id Y)) =
      C.comp (C.tensorHom (C.braid W X) (C.id (C.tensorObj Z Y)))
        (C.assocInv (C.tensorObj X W) Z Y) := by
    rw [← C.tensor_id Z Y, assocInv_nat (C.braid W X) (C.id Z) (C.id Y)]
  have hsplit :
      C.tensorHom
        (C.comp (C.tensorHom (C.braid W X) (C.id Z))
          (C.comp (C.assocIso X W Z)
            (C.comp (C.tensorHom (C.id X) (C.braid W Z)) (C.assocInv X Z W))))
        (C.id Y) =
      C.comp (C.tensorHom (C.tensorHom (C.braid W X) (C.id Z)) (C.id Y))
        (C.tensorHom
          (C.comp (C.assocIso X W Z)
            (C.comp (C.tensorHom (C.id X) (C.braid W Z)) (C.assocInv X Z W)))
          (C.id Y)) := by
    rw [← C.tensor_comp, C.id_comp]
  rw [hsplit, C.assoc (C.tensorHom (C.tensorHom (C.braid W X) (C.id Z)) (C.id Y)),
      ← C.assoc (C.assocInv (C.tensorObj W X) Z Y) (C.tensorHom (C.tensorHom (C.braid W X) (C.id Z)) (C.id Y)), hpull2,
      ← C.assoc, ← C.assoc (C.tensorHom (C.id (C.tensorObj W X)) (C.braid Y Z)), ← C.tensor_comp, C.id_comp, C.comp_id, C.assoc]
  congr 1
  unfold middleFour
  have hpentA :
      C.comp (C.assocInv (C.tensorObj X W) Z Y) (C.tensorHom (C.assocIso X W Z) (C.id Y)) =
      C.comp (C.assocIso X W (C.tensorObj Z Y))
        (C.comp (C.tensorHom (C.id X) (C.assocInv W Z Y)) (C.assocInv X (C.tensorObj W Z) Y)) := by
    apply cancel_right_iso (C.tensorHom (C.assocInv X W Z) (C.id Y))
      (C.tensorHom (C.assocIso X W Z) (C.id Y))
      (by rw [← C.tensor_comp, C.assoc_inv_left, C.id_comp, C.tensor_id])
    rw [C.assoc, ← C.tensor_comp, C.assoc_inv_right, C.id_comp, C.tensor_id, C.comp_id,
        C.assoc, C.assoc, pentagon_inv C X W Z Y, ← C.assoc, C.assoc_inv_right, C.id_comp]
  have hpentB :
      C.comp (C.assocInv X (C.tensorObj Z W) Y)
        (C.comp (C.tensorHom (C.assocInv X Z W) (C.id Y)) (C.assocIso (C.tensorObj X Z) W Y)) =
      C.comp (C.tensorHom (C.id X) (C.assocIso Z W Y)) (C.assocInv X Z (C.tensorObj W Y)) := by
    apply cancel_left_iso (C.tensorHom (C.id X) (C.assocInv Z W Y))
      (C.tensorHom (C.id X) (C.assocIso Z W Y))
      (by rw [← C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id])
    rw [← C.assoc (C.tensorHom (C.id X) (C.assocInv Z W Y)) (C.tensorHom (C.id X) (C.assocIso Z W Y)),
        ← C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id, C.id_comp]
    rw [← C.assoc, ← C.assoc, C.assoc (C.tensorHom (C.id X) (C.assocInv Z W Y)),
        pentagon_inv C X Z W Y, C.assoc, C.assoc_inv_left, C.comp_id]
  have hsplit2 :
      C.tensorHom
        (C.comp (C.assocIso X W Z)
          (C.comp (C.tensorHom (C.id X) (C.braid W Z)) (C.assocInv X Z W)))
        (C.id Y) =
      C.comp (C.tensorHom (C.assocIso X W Z) (C.id Y))
        (C.comp (C.tensorHom (C.tensorHom (C.id X) (C.braid W Z)) (C.id Y))
          (C.tensorHom (C.assocInv X Z W) (C.id Y))) := by
    rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp]
  rw [hsplit2, ← C.assoc, ← C.assoc, hpentA, C.assoc, C.assoc, C.assoc]
  congr 1
  rw [C.assoc (C.tensorHom (C.tensorHom (C.id X) (C.braid W Z)) (C.id Y)),
      ← C.assoc (C.assocInv X (C.tensorObj W Z) Y) (C.tensorHom (C.tensorHom (C.id X) (C.braid W Z)) (C.id Y)),
      ← assocInv_nat (C.id X) (C.braid W Z) (C.id Y), C.assoc,
      hpentB, ← C.assoc, ← C.assoc, ← C.tensor_comp, C.id_comp,
      ← C.tensor_comp, C.id_comp, C.assoc]

/-- Helper for 5-factor middle-four associativity after peeling off `A₁`. -/
private theorem middleFour_assoc_inner (C : SymMonCat) (A₂ A₃ B₁ B₂ B₃ : C.Obj) :
    C.comp (C.tensorHom (C.id A₂) (C.tensorHom (C.id A₃) (C.assocIso B₁ B₂ B₃)))
      (C.comp (C.assocInv A₂ A₃ (C.tensorObj B₁ (C.tensorObj B₂ B₃)))
        (C.comp (C.assocInv (C.tensorObj A₂ A₃) B₁ (C.tensorObj B₂ B₃))
          (C.comp (C.tensorHom (C.braid (C.tensorObj A₂ A₃) B₁) (C.id (C.tensorObj B₂ B₃)))
            (C.comp (C.assocIso B₁ (C.tensorObj A₂ A₃) (C.tensorObj B₂ B₃))
              (C.tensorHom (C.id B₁) (middleFour C A₂ A₃ B₂ B₃)))))) =
    C.comp (C.tensorHom (C.id A₂)
      (C.comp (C.assocInv A₃ (C.tensorObj B₁ B₂) B₃)
        (C.comp (C.tensorHom (C.braid A₃ (C.tensorObj B₁ B₂)) (C.id B₃))
          (C.assocIso (C.tensorObj B₁ B₂) A₃ B₃))))
      (C.comp (C.assocInv A₂ (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃))
        (C.comp (C.tensorHom
          (C.comp (C.assocInv A₂ B₁ B₂)
            (C.comp (C.tensorHom (C.braid A₂ B₁) (C.id B₂)) (C.assocIso B₁ A₂ B₂)))
          (C.id (C.tensorObj A₃ B₃)))
          (C.assocIso B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃)))) := by
  -- Expand `braid (A₂ ⊗ A₃) B₁` on LHS and `braid A₃ (B₁ ⊗ B₂)` on RHS
  have hhexL :
      C.braid (C.tensorObj A₂ A₃) B₁ =
      C.comp (C.assocIso A₂ A₃ B₁)
        (C.comp (C.tensorHom (C.id A₂) (C.braid A₃ B₁))
          (C.comp (C.assocInv A₂ B₁ A₃)
            (C.comp (C.tensorHom (C.braid A₂ B₁) (C.id A₃)) (C.assocIso B₁ A₂ A₃)))) := by
    apply cancel_left_iso (C.assocInv A₂ A₃ B₁) (C.assocIso A₂ A₃ B₁) (C.assoc_inv_right _ _ _)
    apply cancel_right_iso (C.assocInv B₁ A₂ A₃) (C.assocIso B₁ A₂ A₃) (C.assoc_inv_left _ _ _)
    rw [C.assoc, hexagon_inv C A₂ A₃ B₁, ← C.assoc (C.assocInv A₂ A₃ B₁),
        C.assoc_inv_left, C.id_comp, C.assoc, C.assoc, C.assoc, C.assoc_inv_right, C.comp_id]
  have hhexR :
      C.braid A₃ (C.tensorObj B₁ B₂) =
      C.comp (C.assocInv A₃ B₁ B₂)
        (C.comp (C.tensorHom (C.braid A₃ B₁) (C.id B₂))
          (C.comp (C.assocIso B₁ A₃ B₂)
            (C.comp (C.tensorHom (C.id B₁) (C.braid A₃ B₂)) (C.assocInv B₁ B₂ A₃)))) := by
    apply cancel_left_iso (C.assocIso A₃ B₁ B₂) (C.assocInv A₃ B₁ B₂) (C.assoc_inv_left _ _ _)
    apply cancel_right_iso (C.assocIso B₁ B₂ A₃) (C.assocInv B₁ B₂ A₃) (C.assoc_inv_right _ _ _)
    rw [C.assoc, C.hexagon A₃ B₁ B₂, ← C.assoc (C.assocIso A₃ B₁ B₂),
        C.assoc_inv_right, C.id_comp, C.assoc, C.assoc, C.assoc, C.assoc_inv_left, C.comp_id]
  -- Reduce LHS to a normal form in `A₂ ⊗ (A₃ ⊗ ((B₁ ⊗ B₂) ⊗ B₃)) ⟶ B₁ ⊗ ((A₂ ⊗ B₂) ⊗ (A₃ ⊗ B₃))`
  -- Step 1 on LHS: rewrite `assocInv A₂ A₃ (B₁⊗(B₂⊗B₃)) ≫ assocInv (A₂⊗A₃) B₁ (B₂⊗B₃)` by `pentagon_inv`
  have hL1 :
      C.comp (C.assocInv A₂ A₃ (C.tensorObj B₁ (C.tensorObj B₂ B₃)))
        (C.comp (C.assocInv (C.tensorObj A₂ A₃) B₁ (C.tensorObj B₂ B₃))
          (C.tensorHom (C.assocIso A₂ A₃ B₁) (C.id (C.tensorObj B₂ B₃)))) =
      C.comp (C.tensorHom (C.id A₂) (C.assocInv A₃ B₁ (C.tensorObj B₂ B₃)))
        (C.assocInv A₂ (C.tensorObj A₃ B₁) (C.tensorObj B₂ B₃)) := by
    rw [← C.assoc, ← pentagon_inv C A₂ A₃ B₁ (C.tensorObj B₂ B₃), C.assoc, C.assoc,
        ← C.tensor_comp, C.assoc_inv_left, C.id_comp, C.tensor_id, C.comp_id]
  have hL2 :
      C.comp (C.tensorHom (C.assocIso B₁ A₂ A₃) (C.id (C.tensorObj B₂ B₃)))
        (C.comp (C.assocIso B₁ (C.tensorObj A₂ A₃) (C.tensorObj B₂ B₃))
          (C.tensorHom (C.id B₁) (middleFour C A₂ A₃ B₂ B₃))) =
      C.comp (C.assocIso (C.tensorObj B₁ A₂) A₃ (C.tensorObj B₂ B₃))
        (C.comp (C.assocIso B₁ A₂ (C.tensorObj A₃ (C.tensorObj B₂ B₃)))
          (C.tensorHom (C.id B₁)
            (C.comp (C.tensorHom (C.id A₂)
              (C.comp (C.assocInv A₃ B₂ B₃)
                (C.comp (C.tensorHom (C.braid A₃ B₂) (C.id B₃)) (C.assocIso B₂ A₃ B₃))))
              (C.assocInv A₂ B₂ (C.tensorObj A₃ B₃))))) := by
    unfold middleFour
    rw [← C.id_comp (C.id B₁), C.tensor_comp, ← C.assoc (C.assocIso B₁ (C.tensorObj A₂ A₃) _),
        ← C.assoc, C.pentagon B₁ A₂ A₃ (C.tensorObj B₂ B₃), C.assoc, C.id_comp]
  -- Simplify LHS with `hhexL`, `hL1`, `hL2`
  have hLHS :
      C.comp (C.tensorHom (C.id A₂) (C.tensorHom (C.id A₃) (C.assocIso B₁ B₂ B₃)))
        (C.comp (C.assocInv A₂ A₃ (C.tensorObj B₁ (C.tensorObj B₂ B₃)))
          (C.comp (C.assocInv (C.tensorObj A₂ A₃) B₁ (C.tensorObj B₂ B₃))
            (C.comp (C.tensorHom (C.braid (C.tensorObj A₂ A₃) B₁) (C.id (C.tensorObj B₂ B₃)))
              (C.comp (C.assocIso B₁ (C.tensorObj A₂ A₃) (C.tensorObj B₂ B₃))
                (C.tensorHom (C.id B₁) (middleFour C A₂ A₃ B₂ B₃)))))) =
      C.comp (C.tensorHom (C.id A₂)
        (C.comp (C.tensorHom (C.id A₃) (C.assocIso B₁ B₂ B₃))
          (C.comp (C.assocInv A₃ B₁ (C.tensorObj B₂ B₃))
            (C.tensorHom (C.braid A₃ B₁) (C.id (C.tensorObj B₂ B₃))))))
        (C.comp (C.assocInv A₂ (C.tensorObj B₁ A₃) (C.tensorObj B₂ B₃))
          (C.comp (C.tensorHom (C.assocInv A₂ B₁ A₃) (C.id (C.tensorObj B₂ B₃)))
            (C.comp (C.tensorHom (C.tensorHom (C.braid A₂ B₁) (C.id A₃)) (C.id (C.tensorObj B₂ B₃)))
              (C.comp (C.assocIso (C.tensorObj B₁ A₂) A₃ (C.tensorObj B₂ B₃))
                (C.comp (C.assocIso B₁ A₂ (C.tensorObj A₃ (C.tensorObj B₂ B₃)))
                  (C.tensorHom (C.id B₁)
                    (C.comp (C.tensorHom (C.id A₂)
                      (C.comp (C.assocInv A₃ B₂ B₃)
                        (C.comp (C.tensorHom (C.braid A₃ B₂) (C.id B₃)) (C.assocIso B₂ A₃ B₃))))
                      (C.assocInv A₂ B₂ (C.tensorObj A₃ B₃))))))))) := by
    rw [hhexL]
    have hs :
        C.tensorHom
          (C.comp (C.assocIso A₂ A₃ B₁)
            (C.comp (C.tensorHom (C.id A₂) (C.braid A₃ B₁))
              (C.comp (C.assocInv A₂ B₁ A₃)
                (C.comp (C.tensorHom (C.braid A₂ B₁) (C.id A₃)) (C.assocIso B₁ A₂ A₃)))))
          (C.id (C.tensorObj B₂ B₃)) =
        C.comp (C.tensorHom (C.assocIso A₂ A₃ B₁) (C.id (C.tensorObj B₂ B₃)))
          (C.comp (C.tensorHom (C.tensorHom (C.id A₂) (C.braid A₃ B₁)) (C.id (C.tensorObj B₂ B₃)))
            (C.comp (C.tensorHom (C.assocInv A₂ B₁ A₃) (C.id (C.tensorObj B₂ B₃)))
              (C.comp (C.tensorHom (C.tensorHom (C.braid A₂ B₁) (C.id A₃)) (C.id (C.tensorObj B₂ B₃)))
                (C.tensorHom (C.assocIso B₁ A₂ A₃) (C.id (C.tensorObj B₂ B₃)))))) := by
      rw [← C.tensor_comp, ← C.tensor_comp, ← C.tensor_comp, ← C.tensor_comp,
          C.id_comp, C.id_comp, C.id_comp, C.id_comp]
    rw [hs, C.assoc (C.tensorHom (C.assocIso A₂ A₃ B₁) (C.id (C.tensorObj B₂ B₃))),
        ← C.assoc (C.assocInv (C.tensorObj A₂ A₃) B₁ _) (C.tensorHom (C.assocIso A₂ A₃ B₁) (C.id (C.tensorObj B₂ B₃))),
        ← C.assoc (C.assocInv A₂ A₃ _),
        hL1, C.assoc, C.assoc, C.assoc, C.assoc, hL2]
    rw [← C.assoc (C.assocInv A₂ (C.tensorObj A₃ B₁) _),
        ← assocInv_nat (C.id A₂) (C.braid A₃ B₁) (C.id (C.tensorObj B₂ B₃)),
        ← C.assoc, ← C.assoc, ← C.tensor_comp, C.id_comp,
        ← C.assoc (C.tensorHom (C.id A₂) _), ← C.tensor_comp, C.id_comp,
        C.assoc, C.assoc]
  -- Now simplify the tail of `hLHS`: pull `braid A₂ B₁` past `assocIso` and commute with `braid A₃ B₂`!
  have htailL :
      C.comp (C.assocInv A₂ (C.tensorObj B₁ A₃) (C.tensorObj B₂ B₃))
        (C.comp (C.tensorHom (C.assocInv A₂ B₁ A₃) (C.id (C.tensorObj B₂ B₃)))
          (C.comp (C.tensorHom (C.tensorHom (C.braid A₂ B₁) (C.id A₃)) (C.id (C.tensorObj B₂ B₃)))
            (C.comp (C.assocIso (C.tensorObj B₁ A₂) A₃ (C.tensorObj B₂ B₃))
              (C.comp (C.assocIso B₁ A₂ (C.tensorObj A₃ (C.tensorObj B₂ B₃)))
                (C.tensorHom (C.id B₁)
                  (C.comp (C.tensorHom (C.id A₂)
                    (C.comp (C.assocInv A₃ B₂ B₃)
                      (C.comp (C.tensorHom (C.braid A₃ B₂) (C.id B₃)) (C.assocIso B₂ A₃ B₃))))
                    (C.assocInv A₂ B₂ (C.tensorObj A₃ B₃)))))))) =
      C.comp (C.tensorHom (C.id A₂)
        (C.comp (C.assocIso B₁ A₃ (C.tensorObj B₂ B₃))
          (C.tensorHom (C.id B₁)
            (C.comp (C.assocInv A₃ B₂ B₃)
              (C.comp (C.tensorHom (C.braid A₃ B₂) (C.id B₃)) (C.assocIso B₂ A₃ B₃))))))
        (C.comp (C.assocInv A₂ B₁ (C.tensorObj B₂ (C.tensorObj A₃ B₃)))
          (C.comp (C.tensorHom (C.braid A₂ B₁) (C.id (C.tensorObj B₂ (C.tensorObj A₃ B₃))))
            (C.comp (C.assocIso B₁ A₂ (C.tensorObj B₂ (C.tensorObj A₃ B₃)))
              (C.tensorHom (C.id B₁) (C.assocInv A₂ B₂ (C.tensorObj A₃ B₃)))))) := by
    -- Let `m := assocInv A₃ B₂ B₃ ≫ (braid A₃ B₂ ⊗ 1) ≫ assocIso B₂ A₃ B₃`
    let m := C.comp (C.assocInv A₃ B₂ B₃)
      (C.comp (C.tensorHom (C.braid A₃ B₂) (C.id B₃)) (C.assocIso B₂ A₃ B₃))
    -- Pull `id B₁ ⊗ (id A₂ ⊗ m)` left across `assocIso B₁ A₂ _`, `assocIso (B₁⊗A₂) A₃ _`, `braid A₂ B₁`
    rw [← C.id_comp (C.id B₁), C.tensor_comp, ← C.assoc (C.assocIso B₁ A₂ _),
        ← C.assoc_nat (C.id B₁) (C.id A₂) m, C.assoc,
        ← C.assoc (C.assocIso (C.tensorObj B₁ A₂) A₃ _),
        C.assoc (C.assocIso (C.tensorObj B₁ A₂) A₃ _),
        ← C.assoc (C.tensorHom (C.tensorHom (C.braid A₂ B₁) (C.id A₃)) _) (C.assocIso (C.tensorObj B₁ A₂) A₃ _),
        C.assoc_nat (C.braid A₂ B₁) (C.id A₃) (C.id (C.tensorObj B₂ B₃)), C.assoc]
    -- Now `tensorHom (braid A₂ B₁) (id _) ≫ tensorHom (id (B₁⊗A₂)) m` commutes!
    have hcomm :
        C.comp (C.tensorHom (C.braid A₂ B₁) (C.id (C.tensorObj A₃ (C.tensorObj B₂ B₃))))
          (C.tensorHom (C.tensorHom (C.id B₁) (C.id A₂)) m) =
        C.comp (C.tensorHom (C.id (C.tensorObj A₂ B₁)) m)
          (C.tensorHom (C.braid A₂ B₁) (C.id (C.tensorObj B₂ (C.tensorObj A₃ B₃)))) := by
      rw [C.tensor_id, ← C.tensor_comp, ← C.tensor_comp, C.comp_id, C.id_comp, C.id_comp, C.comp_id]
    rw [← C.assoc (C.tensorHom (C.braid A₂ B₁) _), C.tensor_id A₃ (C.tensorObj B₂ B₃), hcomm, C.assoc]
    -- Now simplify `assocInv A₂ (B₁⊗A₃) (B₂⊗B₃) ≫ (assocInv A₂ B₁ A₃ ⊗ 1) ≫ assocIso (A₂⊗B₁) A₃ (B₂⊗B₃)` by `pentagon_inv`!
    have hp1 :
        C.comp (C.assocInv A₂ (C.tensorObj B₁ A₃) (C.tensorObj B₂ B₃))
          (C.comp (C.tensorHom (C.assocInv A₂ B₁ A₃) (C.id (C.tensorObj B₂ B₃)))
            (C.assocIso (C.tensorObj A₂ B₁) A₃ (C.tensorObj B₂ B₃))) =
        C.comp (C.tensorHom (C.id A₂) (C.assocIso B₁ A₃ (C.tensorObj B₂ B₃)))
          (C.assocInv A₂ B₁ (C.tensorObj A₃ (C.tensorObj B₂ B₃))) := by
      apply cancel_left_iso (C.tensorHom (C.id A₂) (C.assocInv B₁ A₃ (C.tensorObj B₂ B₃)))
        (C.tensorHom (C.id A₂) (C.assocIso B₁ A₃ (C.tensorObj B₂ B₃)))
        (by rw [← C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id])
      rw [← C.assoc (C.tensorHom (C.id A₂) (C.assocInv B₁ A₃ (C.tensorObj B₂ B₃))) (C.tensorHom (C.id A₂) (C.assocIso B₁ A₃ (C.tensorObj B₂ B₃))),
          ← C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id, C.id_comp,
          ← C.assoc, ← C.assoc, C.assoc (C.tensorHom (C.id A₂) (C.assocInv B₁ A₃ (C.tensorObj B₂ B₃))),
          pentagon_inv C A₂ B₁ A₃ (C.tensorObj B₂ B₃),
          C.assoc, C.assoc_inv_left, C.comp_id]
    rw [← C.assoc (C.tensorHom (C.assocInv A₂ B₁ A₃) _) (C.assocIso (C.tensorObj A₂ B₁) A₃ _),
        ← C.assoc (C.assocInv A₂ (C.tensorObj B₁ A₃) _),
        hp1, C.assoc]
    rw [← C.assoc (C.assocInv A₂ B₁ _),
        ← C.tensor_id A₂ B₁,
        ← assocInv_nat (C.id A₂) (C.id B₁) m,
        C.assoc (C.tensorHom (C.id A₂) (C.tensorHom (C.id B₁) m)),
        ← C.assoc (C.tensorHom (C.id A₂) (C.assocIso B₁ A₃ (C.tensorObj B₂ B₃))) (C.tensorHom (C.id A₂) (C.tensorHom (C.id B₁) m)),
        ← C.tensor_comp, C.id_comp, C.id_comp]
  -- Now simplify RHS to the EXACT same normal form!
  have hRfront :
      C.comp (C.assocInv A₃ (C.tensorObj B₁ B₂) B₃)
        (C.comp (C.tensorHom (C.braid A₃ (C.tensorObj B₁ B₂)) (C.id B₃))
          (C.assocIso (C.tensorObj B₁ B₂) A₃ B₃)) =
      C.comp (C.tensorHom (C.id A₃) (C.assocIso B₁ B₂ B₃))
        (C.comp (C.assocInv A₃ B₁ (C.tensorObj B₂ B₃))
          (C.comp (C.tensorHom (C.braid A₃ B₁) (C.id (C.tensorObj B₂ B₃)))
            (C.comp (C.assocIso B₁ A₃ (C.tensorObj B₂ B₃))
              (C.comp (C.tensorHom (C.id B₁)
                (C.comp (C.assocInv A₃ B₂ B₃)
                  (C.comp (C.tensorHom (C.braid A₃ B₂) (C.id B₃)) (C.assocIso B₂ A₃ B₃))))
                (C.assocInv B₁ B₂ (C.tensorObj A₃ B₃)))))) := by
    rw [hhexR]
    have hs :
        C.tensorHom
          (C.comp (C.assocInv A₃ B₁ B₂)
            (C.comp (C.tensorHom (C.braid A₃ B₁) (C.id B₂))
              (C.comp (C.assocIso B₁ A₃ B₂)
                (C.comp (C.tensorHom (C.id B₁) (C.braid A₃ B₂)) (C.assocInv B₁ B₂ A₃)))))
          (C.id B₃) =
        C.comp (C.tensorHom (C.assocInv A₃ B₁ B₂) (C.id B₃))
          (C.comp (C.tensorHom (C.tensorHom (C.braid A₃ B₁) (C.id B₂)) (C.id B₃))
            (C.comp (C.tensorHom (C.assocIso B₁ A₃ B₂) (C.id B₃))
              (C.comp (C.tensorHom (C.tensorHom (C.id B₁) (C.braid A₃ B₂)) (C.id B₃))
                (C.tensorHom (C.assocInv B₁ B₂ A₃) (C.id B₃))))) := by
      rw [← C.tensor_comp, ← C.tensor_comp, ← C.tensor_comp, ← C.tensor_comp,
          C.id_comp, C.id_comp, C.id_comp, C.id_comp]
    rw [hs]
    have hpA :
        C.comp (C.assocInv A₃ (C.tensorObj B₁ B₂) B₃) (C.tensorHom (C.assocInv A₃ B₁ B₂) (C.id B₃)) =
        C.comp (C.tensorHom (C.id A₃) (C.assocIso B₁ B₂ B₃))
          (C.comp (C.assocInv A₃ B₁ (C.tensorObj B₂ B₃))
            (C.assocInv (C.tensorObj A₃ B₁) B₂ B₃)) := by
      apply cancel_left_iso (C.tensorHom (C.id A₃) (C.assocInv B₁ B₂ B₃))
        (C.tensorHom (C.id A₃) (C.assocIso B₁ B₂ B₃))
        (by rw [← C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id])
      rw [← C.assoc (C.tensorHom (C.id A₃) (C.assocInv B₁ B₂ B₃)) (C.tensorHom (C.id A₃) (C.assocIso B₁ B₂ B₃)),
          ← C.tensor_comp, C.id_comp,
          C.assoc_inv_left, C.tensor_id, C.id_comp, pentagon_inv C A₃ B₁ B₂ B₃]
    have hpB :
        C.comp (C.assocInv (C.tensorObj B₁ A₃) B₂ B₃) (C.tensorHom (C.assocIso B₁ A₃ B₂) (C.id B₃)) =
        C.comp (C.assocIso B₁ A₃ (C.tensorObj B₂ B₃))
          (C.comp (C.tensorHom (C.id B₁) (C.assocInv A₃ B₂ B₃))
            (C.assocInv B₁ (C.tensorObj A₃ B₂) B₃)) := by
      apply cancel_right_iso (C.tensorHom (C.assocInv B₁ A₃ B₂) (C.id B₃))
        (C.tensorHom (C.assocIso B₁ A₃ B₂) (C.id B₃))
        (by rw [← C.tensor_comp, C.assoc_inv_left, C.id_comp, C.tensor_id])
      rw [C.assoc, ← C.tensor_comp, C.assoc_inv_right, C.id_comp, C.tensor_id, C.comp_id,
          C.assoc, C.assoc, pentagon_inv C B₁ A₃ B₂ B₃, ← C.assoc, C.assoc_inv_right, C.id_comp]
    have hpC :
        C.comp (C.assocInv B₁ (C.tensorObj B₂ A₃) B₃)
          (C.comp (C.tensorHom (C.assocInv B₁ B₂ A₃) (C.id B₃))
            (C.assocIso (C.tensorObj B₁ B₂) A₃ B₃)) =
        C.comp (C.tensorHom (C.id B₁) (C.assocIso B₂ A₃ B₃))
          (C.assocInv B₁ B₂ (C.tensorObj A₃ B₃)) := by
      apply cancel_left_iso (C.tensorHom (C.id B₁) (C.assocInv B₂ A₃ B₃))
        (C.tensorHom (C.id B₁) (C.assocIso B₂ A₃ B₃))
        (by rw [← C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id])
      rw [← C.assoc (C.tensorHom (C.id B₁) (C.assocInv B₂ A₃ B₃)) (C.tensorHom (C.id B₁) (C.assocIso B₂ A₃ B₃)),
          ← C.tensor_comp, C.id_comp,
          C.assoc_inv_left, C.tensor_id, C.id_comp,
          ← C.assoc, ← C.assoc, C.assoc (C.tensorHom (C.id B₁) (C.assocInv B₂ A₃ B₃)),
          pentagon_inv C B₁ B₂ A₃ B₃, C.assoc, C.assoc_inv_left, C.comp_id]
    rw [C.assoc (C.tensorHom (C.assocInv A₃ B₁ B₂) (C.id B₃)),
        ← C.assoc (C.assocInv A₃ (C.tensorObj B₁ B₂) B₃) (C.tensorHom (C.assocInv A₃ B₁ B₂) (C.id B₃)), hpA, C.assoc, C.assoc,
        C.assoc (C.tensorHom (C.tensorHom (C.braid A₃ B₁) (C.id B₂)) (C.id B₃)),
        ← C.assoc (C.assocInv (C.tensorObj A₃ B₁) B₂ B₃) (C.tensorHom (C.tensorHom (C.braid A₃ B₁) (C.id B₂)) (C.id B₃)),
        ← C.tensor_id B₂ B₃,
        ← assocInv_nat (C.braid A₃ B₁) (C.id B₂) (C.id B₃),
        C.assoc, C.assoc (C.tensorHom (C.assocIso B₁ A₃ B₂) (C.id B₃)),
        ← C.assoc (C.assocInv (C.tensorObj B₁ A₃) B₂ B₃) (C.tensorHom (C.assocIso B₁ A₃ B₂) (C.id B₃)), hpB,
        C.assoc, C.assoc,
        C.assoc (C.tensorHom (C.tensorHom (C.id B₁) (C.braid A₃ B₂)) (C.id B₃)),
        ← C.assoc (C.assocInv B₁ (C.tensorObj A₃ B₂) B₃) (C.tensorHom (C.tensorHom (C.id B₁) (C.braid A₃ B₂)) (C.id B₃)),
        ← assocInv_nat (C.id B₁) (C.braid A₃ B₂) (C.id B₃),
        C.assoc, hpC,
        ← C.assoc (C.tensorHom (C.id B₁) _), ← C.tensor_comp, C.id_comp,
        ← C.assoc (C.tensorHom (C.id B₁) _), ← C.tensor_comp, C.id_comp, C.assoc]
  have hRtail :
      C.comp (C.tensorHom (C.id A₂) (C.assocInv B₁ B₂ (C.tensorObj A₃ B₃)))
        (C.comp (C.assocInv A₂ (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃))
          (C.comp (C.tensorHom
            (C.comp (C.assocInv A₂ B₁ B₂)
              (C.comp (C.tensorHom (C.braid A₂ B₁) (C.id B₂)) (C.assocIso B₁ A₂ B₂)))
            (C.id (C.tensorObj A₃ B₃)))
            (C.assocIso B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃)))) =
      C.comp (C.assocInv A₂ B₁ (C.tensorObj B₂ (C.tensorObj A₃ B₃)))
        (C.comp (C.tensorHom (C.braid A₂ B₁) (C.id (C.tensorObj B₂ (C.tensorObj A₃ B₃))))
          (C.comp (C.assocIso B₁ A₂ (C.tensorObj B₂ (C.tensorObj A₃ B₃)))
            (C.tensorHom (C.id B₁) (C.assocInv A₂ B₂ (C.tensorObj A₃ B₃))))) := by
    have hs :
        C.tensorHom
          (C.comp (C.assocInv A₂ B₁ B₂)
            (C.comp (C.tensorHom (C.braid A₂ B₁) (C.id B₂)) (C.assocIso B₁ A₂ B₂)))
          (C.id (C.tensorObj A₃ B₃)) =
        C.comp (C.tensorHom (C.assocInv A₂ B₁ B₂) (C.id (C.tensorObj A₃ B₃)))
          (C.comp (C.tensorHom (C.tensorHom (C.braid A₂ B₁) (C.id B₂)) (C.id (C.tensorObj A₃ B₃)))
            (C.tensorHom (C.assocIso B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃)))) := by
      rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp]
    rw [hs, C.assoc (C.tensorHom (C.assocInv A₂ B₁ B₂) _),
        ← C.assoc (C.assocInv A₂ (C.tensorObj B₁ B₂) _) (C.tensorHom (C.assocInv A₂ B₁ B₂) _),
        ← C.assoc (C.tensorHom (C.id A₂) _),
        pentagon_inv C A₂ B₁ B₂ (C.tensorObj A₃ B₃), C.assoc,
        C.assoc (C.tensorHom (C.tensorHom (C.braid A₂ B₁) (C.id B₂)) _),
        ← C.assoc (C.assocInv (C.tensorObj A₂ B₁) B₂ _) (C.tensorHom (C.tensorHom (C.braid A₂ B₁) (C.id B₂)) _),
        ← C.tensor_id B₂ (C.tensorObj A₃ B₃),
        ← assocInv_nat (C.braid A₂ B₁) (C.id B₂) (C.id (C.tensorObj A₃ B₃)), C.assoc]
    have hpEnd :
        C.comp (C.assocInv (C.tensorObj B₁ A₂) B₂ (C.tensorObj A₃ B₃))
          (C.comp (C.tensorHom (C.assocIso B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃)))
            (C.assocIso B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))) =
        C.comp (C.assocIso B₁ A₂ (C.tensorObj B₂ (C.tensorObj A₃ B₃)))
          (C.tensorHom (C.id B₁) (C.assocInv A₂ B₂ (C.tensorObj A₃ B₃))) := by
      apply cancel_right_iso (C.tensorHom (C.id B₁) (C.assocIso A₂ B₂ (C.tensorObj A₃ B₃)))
        (C.tensorHom (C.id B₁) (C.assocInv A₂ B₂ (C.tensorObj A₃ B₃)))
        (by rw [← C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id])
      rw [C.assoc (C.assocIso B₁ A₂ _), ← C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id, C.comp_id,
          C.assoc, C.assoc, C.pentagon B₁ A₂ B₂ (C.tensorObj A₃ B₃),
          ← C.assoc, C.assoc_inv_left, C.id_comp]
    rw [hpEnd]
  rw [hLHS, htailL, hRfront]
  rw [← C.assoc, ← C.tensor_comp, C.id_comp, C.assoc, C.assoc]
  -- Split off the final `assocInv B₁ B₂ (A₃ ⊗ B₃)` from `tensorHom (id A₂) ...` and apply `hRtail`!
  have hsplitR :
      C.tensorHom (C.id A₂)
        (C.comp (C.tensorHom (C.id A₃) (C.assocIso B₁ B₂ B₃))
          (C.comp (C.assocInv A₃ B₁ (C.tensorObj B₂ B₃))
            (C.comp (C.tensorHom (C.braid A₃ B₁) (C.id (C.tensorObj B₂ B₃)))
              (C.comp (C.assocIso B₁ A₃ (C.tensorObj B₂ B₃))
                (C.comp (C.tensorHom (C.id B₁)
                  (C.comp (C.assocInv A₃ B₂ B₃)
                    (C.comp (C.tensorHom (C.braid A₃ B₂) (C.id B₃)) (C.assocIso B₂ A₃ B₃))))
                  (C.assocInv B₁ B₂ (C.tensorObj A₃ B₃))))))) =
      C.comp
        (C.tensorHom (C.id A₂)
          (C.comp (C.tensorHom (C.id A₃) (C.assocIso B₁ B₂ B₃))
            (C.comp (C.assocInv A₃ B₁ (C.tensorObj B₂ B₃))
              (C.comp (C.tensorHom (C.braid A₃ B₁) (C.id (C.tensorObj B₂ B₃)))
                (C.comp (C.assocIso B₁ A₃ (C.tensorObj B₂ B₃))
                  (C.tensorHom (C.id B₁)
                    (C.comp (C.assocInv A₃ B₂ B₃)
                      (C.comp (C.tensorHom (C.braid A₃ B₂) (C.id B₃)) (C.assocIso B₂ A₃ B₃)))))))))
        (C.tensorHom (C.id A₂) (C.assocInv B₁ B₂ (C.tensorObj A₃ B₃))) := by
    rw [← C.tensor_comp, C.id_comp, C.assoc, C.assoc, C.assoc, C.assoc]
  rw [hsplitR, C.assoc, hRtail]

private theorem middleFour_assoc (C : SymMonCat) (A₁ A₂ A₃ B₁ B₂ B₃ : C.Obj) :
    C.comp (C.tensorHom (C.assocIso A₁ A₂ A₃) (C.assocIso B₁ B₂ B₃))
      (C.comp (middleFour C A₁ (C.tensorObj A₂ A₃) B₁ (C.tensorObj B₂ B₃))
        (C.tensorHom (C.id (C.tensorObj A₁ B₁)) (middleFour C A₂ A₃ B₂ B₃))) =
      C.comp (middleFour C (C.tensorObj A₁ A₂) A₃ (C.tensorObj B₁ B₂) B₃)
        (C.comp (C.tensorHom (middleFour C A₁ A₂ B₁ B₂) (C.id (C.tensorObj A₃ B₃)))
          (C.assocIso (C.tensorObj A₁ B₁) (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))) := by
  apply cancel_right_iso (C.assocIso A₁ B₁ (C.tensorObj (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃)))
    (C.assocInv A₁ B₁ (C.tensorObj (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃)))
    (C.assoc_inv_right _ _ _)
  have hLHS :
      C.comp (C.tensorHom (C.assocIso A₁ A₂ A₃) (C.assocIso B₁ B₂ B₃))
        (C.comp (middleFour C A₁ (C.tensorObj A₂ A₃) B₁ (C.tensorObj B₂ B₃))
          (C.comp (C.tensorHom (C.id (C.tensorObj A₁ B₁)) (middleFour C A₂ A₃ B₂ B₃))
            (C.assocIso A₁ B₁ (C.tensorObj (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))))) =
      C.comp (C.assocIso (C.tensorObj A₁ A₂) A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃))
        (C.comp (C.assocIso A₁ A₂ (C.tensorObj A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃)))
          (C.tensorHom (C.id A₁)
            (C.comp (C.tensorHom (C.id A₂) (C.tensorHom (C.id A₃) (C.assocIso B₁ B₂ B₃)))
              (C.comp (C.assocInv A₂ A₃ (C.tensorObj B₁ (C.tensorObj B₂ B₃)))
                (C.comp (C.assocInv (C.tensorObj A₂ A₃) B₁ (C.tensorObj B₂ B₃))
                  (C.comp (C.tensorHom (C.braid (C.tensorObj A₂ A₃) B₁) (C.id (C.tensorObj B₂ B₃)))
                    (C.comp (C.assocIso B₁ (C.tensorObj A₂ A₃) (C.tensorObj B₂ B₃))
                      (C.tensorHom (C.id B₁) (middleFour C A₂ A₃ B₂ B₃))))))))) := by
    rw [← C.tensor_id A₁ B₁, C.assoc_nat (C.id A₁) (C.id B₁) (middleFour C A₂ A₃ B₂ B₃)]
    rw [show middleFour C A₁ (C.tensorObj A₂ A₃) B₁ (C.tensorObj B₂ B₃) =
        C.comp (C.assocIso A₁ (C.tensorObj A₂ A₃) (C.tensorObj B₁ (C.tensorObj B₂ B₃)))
          (C.comp (C.tensorHom (C.id A₁)
            (C.comp (C.assocInv (C.tensorObj A₂ A₃) B₁ (C.tensorObj B₂ B₃))
              (C.comp (C.tensorHom (C.braid (C.tensorObj A₂ A₃) B₁) (C.id (C.tensorObj B₂ B₃)))
                (C.assocIso B₁ (C.tensorObj A₂ A₃) (C.tensorObj B₂ B₃)))))
            (C.assocInv A₁ B₁ (C.tensorObj (C.tensorObj A₂ A₃) (C.tensorObj B₂ B₃)))) from rfl]
    rw [C.assoc, C.assoc, ← C.assoc (C.assocInv A₁ B₁ _), C.assoc_inv_left, C.id_comp,
        ← C.tensor_comp, C.id_comp]
    have hfront :
        C.comp (C.tensorHom (C.assocIso A₁ A₂ A₃) (C.assocIso B₁ B₂ B₃))
          (C.assocIso A₁ (C.tensorObj A₂ A₃) (C.tensorObj B₁ (C.tensorObj B₂ B₃))) =
        C.comp (C.assocIso (C.tensorObj A₁ A₂) A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃))
          (C.comp (C.assocIso A₁ A₂ (C.tensorObj A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃)))
            (C.tensorHom (C.id A₁)
              (C.comp (C.tensorHom (C.id A₂) (C.tensorHom (C.id A₃) (C.assocIso B₁ B₂ B₃)))
                (C.assocInv A₂ A₃ (C.tensorObj B₁ (C.tensorObj B₂ B₃)))))) := by
      have h1 :
          C.tensorHom (C.assocIso A₁ A₂ A₃) (C.assocIso B₁ B₂ B₃) =
          C.comp (C.tensorHom (C.id (C.tensorObj (C.tensorObj A₁ A₂) A₃)) (C.assocIso B₁ B₂ B₃))
            (C.tensorHom (C.assocIso A₁ A₂ A₃) (C.id (C.tensorObj B₁ (C.tensorObj B₂ B₃)))) := by
        rw [← C.tensor_comp, C.id_comp, C.comp_id]
      rw [h1, C.assoc]
      have h2 :
          C.comp (C.tensorHom (C.assocIso A₁ A₂ A₃) (C.id (C.tensorObj B₁ (C.tensorObj B₂ B₃))))
            (C.assocIso A₁ (C.tensorObj A₂ A₃) (C.tensorObj B₁ (C.tensorObj B₂ B₃))) =
          C.comp (C.assocIso (C.tensorObj A₁ A₂) A₃ (C.tensorObj B₁ (C.tensorObj B₂ B₃)))
            (C.comp (C.assocIso A₁ A₂ (C.tensorObj A₃ (C.tensorObj B₁ (C.tensorObj B₂ B₃))))
              (C.tensorHom (C.id A₁) (C.assocInv A₂ A₃ (C.tensorObj B₁ (C.tensorObj B₂ B₃))))) := by
        apply cancel_right_iso (C.tensorHom (C.id A₁) (C.assocIso A₂ A₃ (C.tensorObj B₁ (C.tensorObj B₂ B₃))))
          (C.tensorHom (C.id A₁) (C.assocInv A₂ A₃ (C.tensorObj B₁ (C.tensorObj B₂ B₃))))
          (by rw [← C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id])
        rw [C.assoc, C.assoc, C.assoc (C.assocIso A₁ A₂ _), ← C.tensor_comp, C.id_comp,
            C.assoc_inv_left, C.tensor_id, C.comp_id,
            C.pentagon A₁ A₂ A₃ (C.tensorObj B₁ (C.tensorObj B₂ B₃))]
      rw [h2, ← C.assoc, ← C.tensor_id (C.tensorObj A₁ A₂) A₃,
          C.assoc_nat (C.id (C.tensorObj A₁ A₂)) (C.id A₃) (C.assocIso B₁ B₂ B₃),
          C.assoc, ← C.assoc (C.tensorHom _ _), ← C.tensor_id A₁ A₂,
          C.assoc_nat (C.id A₁) (C.id A₂) (C.tensorHom (C.id A₃) (C.assocIso B₁ B₂ B₃)),
          C.assoc, ← C.tensor_comp, C.id_comp]
    rw [← C.assoc, hfront, C.assoc, C.assoc, ← C.tensor_comp, C.id_comp, C.assoc, C.assoc, C.assoc]
  have hRHS :
      C.comp (middleFour C (C.tensorObj A₁ A₂) A₃ (C.tensorObj B₁ B₂) B₃)
        (C.comp (C.tensorHom (middleFour C A₁ A₂ B₁ B₂) (C.id (C.tensorObj A₃ B₃)))
          (C.comp (C.assocIso (C.tensorObj A₁ B₁) (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))
            (C.assocIso A₁ B₁ (C.tensorObj (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))))) =
      C.comp (C.assocIso (C.tensorObj A₁ A₂) A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃))
        (C.comp (C.assocIso A₁ A₂ (C.tensorObj A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃)))
          (C.tensorHom (C.id A₁)
            (C.comp (C.tensorHom (C.id A₂)
              (C.comp (C.assocInv A₃ (C.tensorObj B₁ B₂) B₃)
                (C.comp (C.tensorHom (C.braid A₃ (C.tensorObj B₁ B₂)) (C.id B₃))
                  (C.assocIso (C.tensorObj B₁ B₂) A₃ B₃))))
              (C.comp (C.assocInv A₂ (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃))
                (C.comp (C.tensorHom
                  (C.comp (C.assocInv A₂ B₁ B₂)
                    (C.comp (C.tensorHom (C.braid A₂ B₁) (C.id B₂)) (C.assocIso B₁ A₂ B₂)))
                  (C.id (C.tensorObj A₃ B₃)))
                  (C.assocIso B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))))))) := by
    rw [← C.pentagon A₁ B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃)]
    let m1 := C.comp (C.assocInv A₃ (C.tensorObj B₁ B₂) B₃)
      (C.comp (C.tensorHom (C.braid A₃ (C.tensorObj B₁ B₂)) (C.id B₃))
        (C.assocIso (C.tensorObj B₁ B₂) A₃ B₃))
    let m2 := C.comp (C.assocInv A₂ B₁ B₂)
      (C.comp (C.tensorHom (C.braid A₂ B₁) (C.id B₂)) (C.assocIso B₁ A₂ B₂))
    have hmf2 :
        C.comp (C.tensorHom (middleFour C A₁ A₂ B₁ B₂) (C.id (C.tensorObj A₃ B₃)))
          (C.tensorHom (C.assocIso A₁ B₁ (C.tensorObj A₂ B₂)) (C.id (C.tensorObj A₃ B₃))) =
        C.comp (C.tensorHom (C.assocIso A₁ A₂ (C.tensorObj B₁ B₂)) (C.id (C.tensorObj A₃ B₃)))
          (C.tensorHom (C.tensorHom (C.id A₁) m2) (C.id (C.tensorObj A₃ B₃))) := by
      unfold middleFour
      rw [← C.tensor_comp, C.id_comp, C.assoc, C.assoc, C.assoc_inv_left, C.comp_id,
          ← C.tensor_comp, C.id_comp]
    rw [← C.assoc (C.tensorHom (middleFour C A₁ A₂ B₁ B₂) _), hmf2]
    unfold middleFour
    have hp1 :
        C.comp (C.assocInv (C.tensorObj A₁ A₂) (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃))
          (C.tensorHom (C.assocIso A₁ A₂ (C.tensorObj B₁ B₂)) (C.id (C.tensorObj A₃ B₃))) =
        C.comp (C.assocIso A₁ A₂ (C.tensorObj (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃)))
          (C.comp (C.tensorHom (C.id A₁) (C.assocInv A₂ (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃)))
            (C.assocInv A₁ (C.tensorObj A₂ (C.tensorObj B₁ B₂)) (C.tensorObj A₃ B₃))) := by
      apply cancel_right_iso
        (C.tensorHom (C.assocInv A₁ A₂ (C.tensorObj B₁ B₂)) (C.id (C.tensorObj A₃ B₃)))
        (C.tensorHom (C.assocIso A₁ A₂ (C.tensorObj B₁ B₂)) (C.id (C.tensorObj A₃ B₃)))
        (by rw [← C.tensor_comp, C.assoc_inv_left, C.id_comp, C.tensor_id])
      rw [C.assoc, ← C.tensor_comp, C.assoc_inv_right, C.id_comp, C.tensor_id, C.comp_id,
          C.assoc, C.assoc, pentagon_inv C A₁ A₂ (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃),
          ← C.assoc, C.assoc_inv_right, C.id_comp]
    rw [C.assoc, C.assoc, C.assoc,
        ← C.assoc (C.assocInv (C.tensorObj A₁ A₂) _ _), hp1, C.assoc, C.assoc,
        ← C.assoc (C.assocInv A₁ (C.tensorObj A₂ (C.tensorObj B₁ B₂)) _),
        ← assocInv_nat (C.id A₁) m2 (C.id (C.tensorObj A₃ B₃)),
        C.assoc, ← C.assoc (C.assocInv A₁ (C.tensorObj B₁ (C.tensorObj A₂ B₂)) _),
        C.assoc_inv_left, C.id_comp]
    rw [← C.assoc (C.tensorHom (C.id (C.tensorObj A₁ A₂)) m1),
        ← C.tensor_id A₁ A₂, C.assoc_nat (C.id A₁) (C.id A₂) m1,
        C.assoc, ← C.tensor_comp, C.id_comp, ← C.tensor_comp, C.id_comp,
        ← C.tensor_comp, C.id_comp]
  rw [C.assoc (C.tensorHom (C.assocIso A₁ A₂ A₃) (C.assocIso B₁ B₂ B₃)),
      C.assoc (middleFour C A₁ (C.tensorObj A₂ A₃) B₁ (C.tensorObj B₂ B₃)),
      C.assoc (middleFour C (C.tensorObj A₁ A₂) A₃ (C.tensorObj B₁ B₂) B₃),
      C.assoc (C.tensorHom (middleFour C A₁ A₂ B₁ B₂) (C.id (C.tensorObj A₃ B₃))),
      hLHS, hRHS, middleFour_assoc_inner C A₂ A₃ B₁ B₂ B₃]

/-- Terminal object `I` in `CComon(C)`. -/
private def ccomonTerminalObj (C : SymMonCat) : CComonObj C where
  obj := C.unit
  comult := C.leftUnitorInv C.unit
  counit := C.id C.unit
  coassoc := by
    apply cancel_left_iso (C.leftUnitor C.unit) (C.leftUnitorInv C.unit)
      (C.leftUnitor_inv_left C.unit)
    rw [← C.assoc, C.leftUnitor_inv_right, C.id_comp, ← C.assoc, C.leftUnitor_inv_right, C.id_comp]
    apply cancel_right_iso (C.leftUnitor (C.tensorObj C.unit C.unit))
      (C.leftUnitorInv (C.tensorObj C.unit C.unit)) (C.leftUnitor_inv_right _)
    rw [C.assoc, leftUnitor_tensor_eq C C.unit C.unit, ← C.tensor_comp,
        C.leftUnitor_inv_left, C.id_comp, C.tensor_id,
        C.leftUnitor_nat (C.leftUnitorInv C.unit),
        C.leftUnitor_inv_right]
  counit_left := by
    rw [C.tensor_id, C.id_comp, C.leftUnitor_inv_left]
  counit_right := by
    rw [C.tensor_id, C.id_comp, ← leftUnitor_unit_eq_rightUnitor_unit C, C.leftUnitor_inv_left]
  cocomm := by
    rw [braid_unit_unit C, C.comp_id]

private def ccomonTerminal (C : SymMonCat) : TerminalObj (ccomonCat C) where
  obj := ccomonTerminalObj C
  isTerminal :=
    { fromObj := fun (X : CComonObj C) =>
        { hom := X.counit
          hom_comult := by
            dsimp [ccomonTerminalObj]
            apply cancel_right_iso (C.leftUnitor C.unit) (C.leftUnitorInv C.unit)
              (C.leftUnitor_inv_right C.unit)
            have hsplit : C.tensorHom X.counit X.counit =
                C.comp (C.tensorHom X.counit (C.id X.obj)) (C.tensorHom (C.id C.unit) X.counit) := by
              rw [← C.tensor_comp, C.comp_id, C.id_comp]
            rw [C.assoc, C.leftUnitor_inv_left, C.comp_id, C.assoc, hsplit, C.assoc,
                C.leftUnitor_nat X.counit, ← C.assoc (C.tensorHom X.counit _),
                ← C.assoc, X.counit_left, C.id_comp]
          hom_counit := C.comp_id X.counit }
      uniq := fun {X : CComonObj C} f g => by
        cases f with | mk hf _ hfc =>
        cases g with | mk hg _ hgc =>
        dsimp [ccomonTerminalObj] at hfc hgc
        congr 1
        have h1 : hf = X.counit := by rw [← C.comp_id hf]; exact hfc
        have h2 : hg = X.counit := by rw [← C.comp_id hg]; exact hgc
        exact h1.trans h2.symm }

/-- Tensor product of two internal cocommutative comonoids. -/
private def ccomonTensorObj {C : SymMonCat} (A B : CComonObj C) : CComonObj C where
  obj := C.tensorObj A.obj B.obj
  comult := C.comp (C.tensorHom A.comult B.comult) (middleFour C A.obj A.obj B.obj B.obj)
  counit := C.comp (C.tensorHom A.counit B.counit) (C.leftUnitor C.unit)
  coassoc := by
    have hL :
        C.comp (C.comp (C.tensorHom A.comult B.comult) (middleFour C A.obj A.obj B.obj B.obj))
          (C.comp (C.tensorHom (C.comp (C.tensorHom A.comult B.comult) (middleFour C A.obj A.obj B.obj B.obj))
            (C.id (C.tensorObj A.obj B.obj)))
            (C.assocIso (C.tensorObj A.obj B.obj) (C.tensorObj A.obj B.obj) (C.tensorObj A.obj B.obj))) =
        C.comp (C.tensorHom (C.comp A.comult (C.tensorHom A.comult (C.id A.obj)))
          (C.comp B.comult (C.tensorHom B.comult (C.id B.obj))))
          (C.comp (middleFour C (C.tensorObj A.obj A.obj) A.obj (C.tensorObj B.obj B.obj) B.obj)
            (C.comp (C.tensorHom (middleFour C A.obj A.obj B.obj B.obj) (C.id (C.tensorObj A.obj B.obj)))
              (C.assocIso (C.tensorObj A.obj B.obj) (C.tensorObj A.obj B.obj) (C.tensorObj A.obj B.obj)))) := by
      have hsp :
          C.tensorHom (C.comp (C.tensorHom A.comult B.comult) (middleFour C A.obj A.obj B.obj B.obj))
            (C.id (C.tensorObj A.obj B.obj)) =
          C.comp (C.tensorHom (C.tensorHom A.comult B.comult) (C.tensorHom (C.id A.obj) (C.id B.obj)))
            (C.tensorHom (middleFour C A.obj A.obj B.obj B.obj) (C.id (C.tensorObj A.obj B.obj))) := by
        rw [C.tensor_id, ← C.tensor_comp, C.id_comp]
      rw [hsp, C.assoc, C.assoc, ← C.assoc (middleFour C A.obj A.obj B.obj B.obj),
          ← middleFour_nat C A.comult (C.id A.obj) B.comult (C.id B.obj),
          ← C.assoc (C.tensorHom A.comult B.comult),
          ← C.assoc (C.tensorHom A.comult B.comult), ← C.tensor_comp,
          C.assoc]
    have hR :
        C.comp (C.comp (C.tensorHom A.comult B.comult) (middleFour C A.obj A.obj B.obj B.obj))
          (C.tensorHom (C.id (C.tensorObj A.obj B.obj))
            (C.comp (C.tensorHom A.comult B.comult) (middleFour C A.obj A.obj B.obj B.obj))) =
        C.comp (C.tensorHom (C.comp A.comult (C.tensorHom (C.id A.obj) A.comult))
          (C.comp B.comult (C.tensorHom (C.id B.obj) B.comult)))
          (C.comp (middleFour C A.obj (C.tensorObj A.obj A.obj) B.obj (C.tensorObj B.obj B.obj))
            (C.tensorHom (C.id (C.tensorObj A.obj B.obj)) (middleFour C A.obj A.obj B.obj B.obj))) := by
      rw [← C.id_comp (C.id (C.tensorObj A.obj B.obj)), C.tensor_comp, C.assoc,
          ← C.assoc (middleFour C A.obj A.obj B.obj B.obj),
          ← C.tensor_id A.obj B.obj,
          ← middleFour_nat C (C.id A.obj) A.comult (C.id B.obj) B.comult,
          ← C.assoc, ← C.assoc, ← C.tensor_comp, C.assoc,
          C.tensor_id A.obj B.obj, C.id_comp]
    rw [hL, hR, ← middleFour_assoc C A.obj A.obj A.obj B.obj B.obj B.obj,
        ← C.assoc, ← C.tensor_comp, C.assoc, C.assoc, A.coassoc, B.coassoc]
  counit_left := by
    rw [C.assoc, middleFour_counit_left C A.counit B.counit, ← C.tensor_comp,
        A.counit_left, B.counit_left, C.tensor_id]
  counit_right := by
    rw [C.assoc, middleFour_counit_right C A.counit B.counit, ← C.tensor_comp,
        A.counit_right, B.counit_right, C.tensor_id]
  cocomm := by
    rw [C.assoc, middleFour_braid C A.obj A.obj B.obj B.obj, ← C.assoc, ← C.tensor_comp,
        A.cocomm, B.cocomm]

/-- First projection `A ⊗ B ⟶ A` in `CComon(C)`. -/
private def ccomonFst {C : SymMonCat} (A B : CComonObj C) :
    CComonHom (ccomonTensorObj A B) A where
  hom := C.comp (C.tensorHom (C.id A.obj) B.counit) (C.rightUnitor A.obj)
  hom_comult := by
    dsimp [ccomonTensorObj]
    have h1 :
        C.comp (C.comp (C.tensorHom (C.id A.obj) B.counit) (C.rightUnitor A.obj)) A.comult =
        C.comp (C.tensorHom A.comult B.counit) (C.rightUnitor (C.tensorObj A.obj A.obj)) := by
      rw [C.assoc, ← C.rightUnitor_nat A.comult, ← C.assoc, ← C.tensor_comp, C.id_comp, C.comp_id]
    have h2 :
        C.comp (middleFour C A.obj A.obj B.obj B.obj)
          (C.tensorHom
            (C.comp (C.tensorHom (C.id A.obj) B.counit) (C.rightUnitor A.obj))
            (C.comp (C.tensorHom (C.id A.obj) B.counit) (C.rightUnitor A.obj))) =
        C.comp (C.tensorHom (C.id (C.tensorObj A.obj A.obj))
          (C.comp (C.tensorHom B.counit B.counit) (C.leftUnitor C.unit)))
          (C.rightUnitor (C.tensorObj A.obj A.obj)) := by
      have h := middleFour_counit_right C (W := A.obj) (X := A.obj) (Y := B.obj) (Z := B.obj)
      -- Direct calculation via `middleFour_nat`
      have hnat := middleFour_nat C (C.id A.obj) (C.id A.obj) B.counit B.counit
      have hu :
          C.comp (middleFour C A.obj A.obj C.unit C.unit)
            (C.tensorHom (C.rightUnitor A.obj) (C.rightUnitor A.obj)) =
          C.comp (C.tensorHom (C.id (C.tensorObj A.obj A.obj)) (C.leftUnitor C.unit))
            (C.rightUnitor (C.tensorObj A.obj A.obj)) := by
        -- Compare with `middleFour_counit_right`? Wait: both sides are `(A⊗A)⊗(I⊗I) ⟶ A⊗A`
        unfold middleFour
        rw [C.assoc, C.assoc]
        have hs1 :
            C.comp (C.assocInv A.obj C.unit (C.tensorObj A.obj C.unit))
              (C.tensorHom (C.rightUnitor A.obj) (C.rightUnitor A.obj)) =
            C.comp (C.tensorHom (C.id A.obj) (C.tensorHom (C.id C.unit) (C.rightUnitor A.obj)))
              (C.comp (C.assocInv A.obj C.unit A.obj) (C.tensorHom (C.rightUnitor A.obj) (C.id A.obj))) := by
          rw [← C.assoc, assocInv_nat (C.id A.obj) (C.id C.unit) (C.rightUnitor A.obj),
              C.assoc, ← C.tensor_comp, C.tensor_id, C.id_comp, C.comp_id]
        rw [hs1, ← C.triangle A.obj A.obj, ← C.assoc (C.assocInv A.obj C.unit A.obj),
            C.assoc_inv_left, C.id_comp,
            ← C.tensor_comp, C.id_comp, ← C.tensor_comp, C.id_comp]
        have hs2 :
            C.comp (C.assocIso C.unit A.obj C.unit)
              (C.comp (C.tensorHom (C.id C.unit) (C.rightUnitor A.obj)) (C.leftUnitor A.obj)) =
            C.comp (C.tensorHom (C.leftUnitor A.obj) (C.id C.unit)) (C.rightUnitor A.obj) := by
          rw [C.leftUnitor_nat (C.rightUnitor A.obj), ← C.assoc,
              leftUnitor_tensor_eq C A.obj C.unit]
        have hs3 :
            C.comp (C.assocInv A.obj C.unit C.unit)
              (C.comp (C.tensorHom (C.braid A.obj C.unit) (C.id C.unit))
                (C.comp (C.tensorHom (C.leftUnitor A.obj) (C.id C.unit)) (C.rightUnitor A.obj))) =
            C.comp (C.tensorHom (C.id A.obj) (C.leftUnitor C.unit)) (C.rightUnitor A.obj) := by
          rw [← C.assoc (C.tensorHom (C.braid A.obj C.unit) _), ← C.tensor_comp, C.id_comp,
              braid_leftUnitor C A.obj, C.rightUnitor_nat (C.rightUnitor A.obj),
              ← rightUnitor_tensor_eq C A.obj C.unit, ← C.assoc, ← C.assoc,
              C.assoc_inv_left, C.id_comp, leftUnitor_unit_eq_rightUnitor_unit C]
        rw [C.assoc, C.assoc, hs2, hs3,
            ← C.id_comp (C.id A.obj), C.tensor_comp, C.id_comp, ← C.assoc,
            ← C.tensor_id A.obj A.obj,
            ← C.assoc_nat (C.id A.obj) (C.id A.obj) (C.leftUnitor C.unit),
            C.assoc, rightUnitor_tensor_eq C A.obj A.obj]
      calc C.comp (middleFour C A.obj A.obj B.obj B.obj)
            (C.tensorHom
              (C.comp (C.tensorHom (C.id A.obj) B.counit) (C.rightUnitor A.obj))
              (C.comp (C.tensorHom (C.id A.obj) B.counit) (C.rightUnitor A.obj)))
          = C.comp (C.comp (middleFour C A.obj A.obj B.obj B.obj)
              (C.tensorHom (C.tensorHom (C.id A.obj) B.counit) (C.tensorHom (C.id A.obj) B.counit)))
              (C.tensorHom (C.rightUnitor A.obj) (C.rightUnitor A.obj)) := by
            rw [C.tensor_comp, C.assoc]
        _ = C.comp (C.tensorHom (C.tensorHom (C.id A.obj) (C.id A.obj)) (C.tensorHom B.counit B.counit))
              (C.comp (middleFour C A.obj A.obj C.unit C.unit)
                (C.tensorHom (C.rightUnitor A.obj) (C.rightUnitor A.obj))) := by
            rw [← hnat, C.assoc]
        _ = C.comp (C.tensorHom (C.id (C.tensorObj A.obj A.obj))
              (C.comp (C.tensorHom B.counit B.counit) (C.leftUnitor C.unit)))
              (C.rightUnitor (C.tensorObj A.obj A.obj)) := by
            rw [hu, C.tensor_id, ← C.assoc, ← C.tensor_comp, C.id_comp]
    have hBc : C.comp B.comult (C.comp (C.tensorHom B.counit B.counit) (C.leftUnitor C.unit)) = B.counit := by
      have hs : C.tensorHom B.counit B.counit =
          C.comp (C.tensorHom B.counit (C.id B.obj)) (C.tensorHom (C.id C.unit) B.counit) := by
        rw [← C.tensor_comp, C.comp_id, C.id_comp]
      rw [hs, C.assoc, C.leftUnitor_nat B.counit, ← C.assoc (C.tensorHom B.counit _),
          ← C.assoc, B.counit_left, C.id_comp]
    rw [h1, C.assoc, h2, ← C.assoc, ← C.tensor_comp, C.comp_id, hBc]
  hom_counit := by
    dsimp [ccomonTensorObj]
    rw [C.assoc, ← C.rightUnitor_nat A.counit, ← C.assoc, ← C.tensor_comp,
        C.id_comp, C.comp_id, ← leftUnitor_unit_eq_rightUnitor_unit C]

/-- Second projection `A ⊗ B ⟶ B` in `CComon(C)`. -/
private def ccomonSnd {C : SymMonCat} (A B : CComonObj C) :
    CComonHom (ccomonTensorObj A B) B where
  hom := C.comp (C.tensorHom A.counit (C.id B.obj)) (C.leftUnitor B.obj)
  hom_comult := by
    dsimp [ccomonTensorObj]
    have h1 :
        C.comp (C.comp (C.tensorHom A.counit (C.id B.obj)) (C.leftUnitor B.obj)) B.comult =
        C.comp (C.tensorHom A.counit B.comult) (C.leftUnitor (C.tensorObj B.obj B.obj)) := by
      rw [C.assoc, ← C.leftUnitor_nat B.comult, ← C.assoc, ← C.tensor_comp, C.id_comp, C.comp_id]
    have h2 :
        C.comp (middleFour C A.obj A.obj B.obj B.obj)
          (C.tensorHom
            (C.comp (C.tensorHom A.counit (C.id B.obj)) (C.leftUnitor B.obj))
            (C.comp (C.tensorHom A.counit (C.id B.obj)) (C.leftUnitor B.obj))) =
        C.comp (C.tensorHom (C.comp (C.tensorHom A.counit A.counit) (C.leftUnitor C.unit))
          (C.id (C.tensorObj B.obj B.obj)))
          (C.leftUnitor (C.tensorObj B.obj B.obj)) := by
      have hnat := middleFour_nat C A.counit A.counit (C.id B.obj) (C.id B.obj)
      have hu :
          C.comp (middleFour C C.unit C.unit B.obj B.obj)
            (C.tensorHom (C.leftUnitor B.obj) (C.leftUnitor B.obj)) =
          C.comp (C.tensorHom (C.leftUnitor C.unit) (C.id (C.tensorObj B.obj B.obj)))
            (C.leftUnitor (C.tensorObj B.obj B.obj)) := by
        unfold middleFour
        rw [C.assoc, C.assoc]
        have hs1 :
            C.comp (C.assocInv C.unit B.obj (C.tensorObj C.unit B.obj))
              (C.tensorHom (C.leftUnitor B.obj) (C.leftUnitor B.obj)) =
            C.comp (C.tensorHom (C.id C.unit) (C.tensorHom (C.id B.obj) (C.leftUnitor B.obj)))
              (C.comp (C.assocInv C.unit B.obj B.obj) (C.tensorHom (C.leftUnitor B.obj) (C.id B.obj))) := by
          rw [← C.assoc, assocInv_nat (C.id C.unit) (C.id B.obj) (C.leftUnitor B.obj),
              C.assoc, ← C.tensor_comp, C.tensor_id, C.id_comp, C.comp_id]
        have hcan : C.comp (C.assocInv C.unit B.obj B.obj)
            (C.comp (C.assocIso C.unit B.obj B.obj) (C.leftUnitor (C.tensorObj B.obj B.obj))) =
            C.leftUnitor (C.tensorObj B.obj B.obj) := by
          rw [← C.assoc, C.assoc_inv_left, C.id_comp]
        rw [hs1, ← leftUnitor_tensor_eq C B.obj B.obj, hcan,
            ← C.assoc (C.tensorHom (C.id C.unit) _), ← C.tensor_comp, C.id_comp,
            C.leftUnitor_nat, C.assoc, C.assoc, C.triangle B.obj B.obj,
            ← C.tensor_comp, C.id_comp,
            braid_rightUnitor C B.obj, ← leftUnitor_tensor_eq C B.obj B.obj,
            hcan, ← C.assoc, leftUnitor_tensor_eq C C.unit (C.tensorObj B.obj B.obj)]
      calc C.comp (middleFour C A.obj A.obj B.obj B.obj)
            (C.tensorHom
              (C.comp (C.tensorHom A.counit (C.id B.obj)) (C.leftUnitor B.obj))
              (C.comp (C.tensorHom A.counit (C.id B.obj)) (C.leftUnitor B.obj)))
          = C.comp (C.comp (middleFour C A.obj A.obj B.obj B.obj)
              (C.tensorHom (C.tensorHom A.counit (C.id B.obj)) (C.tensorHom A.counit (C.id B.obj))))
              (C.tensorHom (C.leftUnitor B.obj) (C.leftUnitor B.obj)) := by
            rw [C.tensor_comp, C.assoc]
        _ = C.comp (C.tensorHom (C.tensorHom A.counit A.counit) (C.tensorHom (C.id B.obj) (C.id B.obj)))
              (C.comp (middleFour C C.unit C.unit B.obj B.obj)
                (C.tensorHom (C.leftUnitor B.obj) (C.leftUnitor B.obj))) := by
            rw [← hnat, C.assoc]
        _ = C.comp (C.tensorHom (C.comp (C.tensorHom A.counit A.counit) (C.leftUnitor C.unit))
              (C.id (C.tensorObj B.obj B.obj)))
              (C.leftUnitor (C.tensorObj B.obj B.obj)) := by
            rw [hu, C.tensor_id, ← C.assoc, ← C.tensor_comp, C.id_comp]
    have hAc : C.comp A.comult (C.comp (C.tensorHom A.counit A.counit) (C.leftUnitor C.unit)) = A.counit := by
      have hs : C.tensorHom A.counit A.counit =
          C.comp (C.tensorHom A.counit (C.id A.obj)) (C.tensorHom (C.id C.unit) A.counit) := by
        rw [← C.tensor_comp, C.comp_id, C.id_comp]
      rw [hs, C.assoc, C.leftUnitor_nat A.counit, ← C.assoc (C.tensorHom A.counit _),
          ← C.assoc, A.counit_left, C.id_comp]
    rw [h1, C.assoc, h2, ← C.assoc, ← C.tensor_comp, C.comp_id, hAc]
  hom_counit := by
    dsimp [ccomonTensorObj]
    rw [C.assoc, ← C.leftUnitor_nat B.counit, ← C.assoc, ← C.tensor_comp, C.comp_id, C.id_comp]

/-- Universal pairing `⟨f, g⟩ = Δ_X ≫ (f ⊗ g)` in `CComon(C)`. -/
private def ccomonPair {C : SymMonCat} {X A B : CComonObj C}
    (f : CComonHom X A) (g : CComonHom X B) :
    CComonHom X (ccomonTensorObj A B) where
  hom := C.comp X.comult (C.tensorHom f.hom g.hom)
  hom_comult := by
    dsimp [ccomonTensorObj]
    have hX4 :
        C.comp X.comult (C.tensorHom X.comult X.comult) =
        C.comp X.comult (C.comp (C.tensorHom X.comult X.comult)
          (middleFour C X.obj X.obj X.obj X.obj)) := by
      unfold middleFour
      have hstepA :
          C.comp (C.comp X.comult (C.tensorHom X.comult X.comult))
            (C.assocIso X.obj X.obj (C.tensorObj X.obj X.obj)) =
          C.comp X.comult (C.tensorHom (C.id X.obj)
            (C.comp X.comult (C.tensorHom (C.id X.obj) X.comult))) := by
        calc C.comp (C.comp X.comult (C.tensorHom X.comult X.comult))
              (C.assocIso X.obj X.obj (C.tensorObj X.obj X.obj))
            = C.comp (C.comp X.comult (C.tensorHom X.comult (C.id X.obj)))
                (C.comp (C.tensorHom (C.tensorHom (C.id X.obj) (C.id X.obj)) X.comult)
                  (C.assocIso X.obj X.obj (C.tensorObj X.obj X.obj))) := by
              have hs : C.tensorHom X.comult X.comult =
                  C.comp (C.tensorHom X.comult (C.id X.obj))
                    (C.tensorHom (C.tensorHom (C.id X.obj) (C.id X.obj)) X.comult) := by
                rw [C.tensor_id, ← C.tensor_comp, C.comp_id, C.id_comp]
              rw [hs, C.assoc, C.assoc, C.assoc]
          _ = C.comp (C.comp X.comult (C.comp (C.tensorHom X.comult (C.id X.obj))
                (C.assocIso X.obj X.obj X.obj)))
                (C.tensorHom (C.id X.obj) (C.tensorHom (C.id X.obj) X.comult)) := by
              rw [C.assoc_nat (C.id X.obj) (C.id X.obj) X.comult, ← C.assoc, C.assoc X.comult]
          _ = C.comp (C.comp X.comult (C.tensorHom (C.id X.obj) X.comult))
                (C.tensorHom (C.id X.obj) (C.tensorHom (C.id X.obj) X.comult)) := by
              rw [X.coassoc]
          _ = C.comp X.comult (C.tensorHom (C.id X.obj)
                (C.comp X.comult (C.tensorHom (C.id X.obj) X.comult))) := by
              rw [C.assoc, ← C.tensor_comp, C.id_comp]
      have hstepB :
          C.comp (C.comp X.comult (C.tensorHom (C.id X.obj) X.comult))
            (C.comp (C.assocInv X.obj X.obj X.obj)
              (C.comp (C.tensorHom (C.braid X.obj X.obj) (C.id X.obj))
                (C.assocIso X.obj X.obj X.obj))) =
          C.comp X.comult (C.tensorHom (C.id X.obj) X.comult) := by
        rw [← X.coassoc, C.assoc, C.assoc, ← C.assoc (C.assocIso X.obj X.obj X.obj),
            C.assoc_inv_right, C.id_comp, ← C.assoc (C.tensorHom X.comult _),
            ← C.tensor_comp, X.cocomm, C.id_comp]
      apply cancel_right_iso (C.assocIso X.obj X.obj (C.tensorObj X.obj X.obj))
        (C.assocInv X.obj X.obj (C.tensorObj X.obj X.obj)) (C.assoc_inv_right _ _ _)
      rw [hstepA, C.assoc, C.assoc, C.assoc, C.assoc, C.assoc_inv_left, C.comp_id,
          ← C.assoc X.comult, ← C.assoc (C.comp X.comult _), hstepA, C.assoc,
          ← C.tensor_comp, C.id_comp, hstepB]
    calc C.comp (C.comp X.comult (C.tensorHom f.hom g.hom))
          (C.comp (C.tensorHom A.comult B.comult) (middleFour C A.obj A.obj B.obj B.obj))
        = C.comp X.comult (C.comp (C.tensorHom (C.comp f.hom A.comult) (C.comp g.hom B.comult))
            (middleFour C A.obj A.obj B.obj B.obj)) := by
          rw [C.assoc, ← C.assoc (C.tensorHom f.hom g.hom), ← C.tensor_comp]
      _ = C.comp X.comult (C.comp (C.tensorHom (C.comp X.comult (C.tensorHom f.hom f.hom))
            (C.comp X.comult (C.tensorHom g.hom g.hom)))
            (middleFour C A.obj A.obj B.obj B.obj)) := by
          rw [f.hom_comult, g.hom_comult]
      _ = C.comp (C.comp X.comult (C.comp (C.tensorHom X.comult X.comult)
            (middleFour C X.obj X.obj X.obj X.obj)))
            (C.tensorHom (C.tensorHom f.hom g.hom) (C.tensorHom f.hom g.hom)) := by
          rw [C.tensor_comp, C.assoc, middleFour_nat C f.hom f.hom g.hom g.hom,
              ← C.assoc, ← C.assoc, C.assoc X.comult]
      _ = C.comp (C.comp X.comult (C.tensorHom X.comult X.comult))
            (C.tensorHom (C.tensorHom f.hom g.hom) (C.tensorHom f.hom g.hom)) := by
          rw [← hX4]
      _ = C.comp X.comult (C.tensorHom (C.comp X.comult (C.tensorHom f.hom g.hom))
            (C.comp X.comult (C.tensorHom f.hom g.hom))) := by
          rw [C.assoc, ← C.tensor_comp]
  hom_counit := by
    dsimp [ccomonTensorObj]
    have hsplit : C.tensorHom X.counit X.counit =
        C.comp (C.tensorHom X.counit (C.id X.obj)) (C.tensorHom (C.id C.unit) X.counit) := by
      rw [← C.tensor_comp, C.comp_id, C.id_comp]
    rw [C.assoc, ← C.assoc (C.tensorHom f.hom g.hom), ← C.tensor_comp,
        f.hom_counit, g.hom_counit, hsplit, C.assoc, C.leftUnitor_nat X.counit,
        ← C.assoc (C.tensorHom X.counit _), ← C.assoc, X.counit_left, C.id_comp]

private def ccomonBinaryProd (C : SymMonCat) (A B : CComonObj C) :
    BinaryProd (ccomonCat C) A B where
  obj := ccomonTensorObj A B
  fst := ccomonFst A B
  snd := ccomonSnd A B
  isProd :=
    { lift := fun f g => ccomonPair f g
      lift_fst := fun {X : CComonObj C} f g => by
        dsimp [ccomonCat, ccomonPair, ccomonFst, ccomonTensorObj]
        cases f with | mk hf _ _ =>
        cases g with | mk hg _ hgc =>
        congr 1
        dsimp
        rw [C.assoc, ← C.assoc (C.tensorHom hf hg), ← C.tensor_comp, C.comp_id, hgc]
        have h : C.comp (C.tensorHom hf X.counit) (C.rightUnitor A.obj) =
            C.comp (C.comp (C.tensorHom (C.id X.obj) X.counit) (C.rightUnitor X.obj)) hf := by
          rw [C.assoc, ← C.rightUnitor_nat hf, ← C.assoc, ← C.tensor_comp, C.id_comp, C.comp_id]
        rw [h, ← C.assoc, X.counit_right, C.id_comp]
      lift_snd := fun {X : CComonObj C} f g => by
        dsimp [ccomonCat, ccomonPair, ccomonSnd, ccomonTensorObj]
        cases f with | mk hf _ hfc =>
        cases g with | mk hg _ _ =>
        congr 1
        dsimp
        rw [C.assoc, ← C.assoc (C.tensorHom hf hg), ← C.tensor_comp, C.comp_id, hfc]
        have h : C.comp (C.tensorHom X.counit hg) (C.leftUnitor B.obj) =
            C.comp (C.comp (C.tensorHom X.counit (C.id X.obj)) (C.leftUnitor X.obj)) hg := by
          rw [C.assoc, ← C.leftUnitor_nat hg, ← C.assoc, ← C.tensor_comp, C.comp_id, C.id_comp]
        rw [h, ← C.assoc, X.counit_left, C.id_comp]
      lift_uniq := fun {X : CComonObj C} f g h hf hg => by
        have hf' : C.comp h.hom (ccomonFst A B).hom = f.hom := congrArg CComonHom.hom hf
        have hg' : C.comp h.hom (ccomonSnd A B).hom = g.hom := congrArg CComonHom.hom hg
        cases h with | mk hh hhm _ =>
        congr 1
        dsimp [ccomonPair, ccomonTensorObj] at hhm hf' hg' ⊢
        have hmid := middleFour_proj_pair C (W := A.obj) (X := A.obj) (Y := B.obj) (Z := B.obj)
          A.counit B.counit
        let hh' : C.Hom X.obj (C.tensorObj A.obj B.obj) := hh
        let p1 : C.Hom (C.tensorObj A.obj B.obj) A.obj := (ccomonFst A B).hom
        let p2 : C.Hom (C.tensorObj A.obj B.obj) B.obj := (ccomonSnd A B).hom
        have hhm' : C.comp hh' (C.comp (C.tensorHom A.comult B.comult)
            (middleFour C A.obj A.obj B.obj B.obj)) = C.comp X.comult (C.tensorHom hh' hh') := hhm
        have hf'' : C.comp hh' p1 = f.hom := hf'
        have hg'' : C.comp hh' p2 = g.hom := hg'
        calc hh' = C.comp hh' (C.id (C.tensorObj A.obj B.obj)) := (C.comp_id hh').symm
          _ = C.comp hh' (C.tensorHom (C.id A.obj) (C.id B.obj)) := by rw [C.tensor_id]
          _ = C.comp hh' (C.tensorHom
                (C.comp A.comult (C.comp (C.tensorHom (C.id A.obj) A.counit) (C.rightUnitor A.obj)))
                (C.comp B.comult (C.comp (C.tensorHom B.counit (C.id B.obj)) (C.leftUnitor B.obj)))) := by
              rw [A.counit_right, B.counit_left]
          _ = C.comp hh' (C.comp (C.tensorHom A.comult B.comult)
                (C.tensorHom
                  (C.comp (C.tensorHom (C.id A.obj) A.counit) (C.rightUnitor A.obj))
                  (C.comp (C.tensorHom B.counit (C.id B.obj)) (C.leftUnitor B.obj)))) := by
              rw [C.tensor_comp]
          _ = C.comp (C.comp hh' (C.comp (C.tensorHom A.comult B.comult)
                (middleFour C A.obj A.obj B.obj B.obj)))
                (C.tensorHom p1 p2) := by
              rw [← hmid, ← C.assoc, ← C.assoc, C.assoc hh']; rfl
          _ = C.comp (C.comp X.comult (C.tensorHom hh' hh')) (C.tensorHom p1 p2) := by
              rw [hhm']
          _ = C.comp X.comult (C.tensorHom f.hom g.hom) := by
              rw [C.assoc, ← C.tensor_comp, hf'', hg''] }

/-- Fox's Theorem: `ccomonCat C` is Cartesian for every symmetric monoidal category `C`. -/
private theorem fox_ccomon_cartesian (C : SymMonCat) : IsCartesian (ccomonCat C) :=
  ⟨⟨ccomonTerminal C⟩, fun A B => ⟨ccomonBinaryProd C A B⟩⟩

/-! ### Part 2: Negative Answer for Arbitrary Comonads (`coalgCat (idComonad C) ≅ C`) -/

private def idComonad_coalg_iso (C : SmallCat) : CatIso (coalgCat (idComonad C)) C where
  objEquiv :=
    { toFun := fun A => A.obj
      invFun := fun X =>
        { obj := X
          coalg := C.id X
          coalg_counit := C.id_comp (C.id X)
          coalg_coassoc := rfl }
      left_inv := fun A => by
        cases A with | mk obj coalg hcou hcoa =>
        have h : coalg = C.id obj := by
          dsimp [idComonad, idFunctor] at hcou
          exact (C.comp_id coalg).symm.trans hcou
        subst h; rfl
      right_inv := fun _ => rfl }
  homEquiv := fun A B =>
    { toFun := fun f => f.hom
      invFun := fun f =>
        { hom := f
          comm := by
            have hA : A.coalg = C.id A.obj := by
              rw [← C.comp_id A.coalg]; exact A.coalg_counit
            have hB : B.coalg = C.id B.obj := by
              rw [← C.comp_id B.coalg]; exact B.coalg_counit
            dsimp [idComonad, idFunctor]
            rw [hA, hB, C.comp_id, C.id_comp] }
      left_inv := fun f => by cases f; rfl
      right_inv := fun _ => rfl }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private theorem disc2_coalg_no_terminal : ¬ HasTerminal (coalgCat (idComonad disc2Cat)) := by
  rintro ⟨T⟩
  let A₀ : CoalgObj (idComonad disc2Cat) :=
    { obj := false, coalg := ⟨rfl⟩, coalg_counit := rfl, coalg_coassoc := rfl }
  let A₁ : CoalgObj (idComonad disc2Cat) :=
    { obj := true, coalg := ⟨rfl⟩, coalg_counit := rfl, coalg_coassoc := rfl }
  have h0 : false = T.obj.obj := (T.isTerminal.fromObj A₀).hom.down
  have h1 : true = T.obj.obj := (T.isTerminal.fromObj A₁).hom.down
  have h : false = true := h0.trans h1.symm
  exact Bool.noConfusion h

private theorem disc2_coalg_no_binary_products :
    ¬ HasBinaryProducts (coalgCat (idComonad disc2Cat)) := by
  intro hP
  let A₀ : CoalgObj (idComonad disc2Cat) :=
    { obj := false, coalg := ⟨rfl⟩, coalg_counit := rfl, coalg_coassoc := rfl }
  let A₁ : CoalgObj (idComonad disc2Cat) :=
    { obj := true, coalg := ⟨rfl⟩, coalg_counit := rfl, coalg_coassoc := rfl }
  obtain ⟨P⟩ := hP A₀ A₁
  have h0 : P.obj.obj = false := P.fst.hom.down
  have h1 : P.obj.obj = true := P.snd.hom.down
  have h : false = true := h0.symm.trans h1
  exact Bool.noConfusion h

/-! ### Part 3: Sufficient Condition (Product-Preserving Comonads Preserve Cartesian Structure) -/

private theorem prod_preserving_comonad_cartesian (C : SmallCat) (G : Comonad C)
    (hCart : IsCartesian C) (hPres : PreservesFiniteProducts G.F) :
    IsCartesian (coalgCat G) := by
  rcases hCart with ⟨⟨T⟩, hBin⟩
  rcases hPres with ⟨hPresT, hPresB⟩
  constructor
  · obtain ⟨GT⟩ := hPresT T
    let Tcoalg : CoalgObj G :=
      { obj := T.obj
        coalg := GT.fromObj T.obj
        coalg_counit := T.isTerminal.uniq _ _
        coalg_coassoc := by
          obtain ⟨GGT⟩ := hPresT ⟨G.F.obj T.obj, GT⟩
          exact GGT.uniq _ _ }
    exact ⟨{
      obj := Tcoalg
      isTerminal :=
        { fromObj := fun X =>
            { hom := T.isTerminal.fromObj X.obj
              comm := GT.uniq _ _ }
          uniq := fun f g => by
            cases f; cases g; congr 1; exact T.isTerminal.uniq _ _ }
    }⟩
  · intro (A : CoalgObj G) (B : CoalgObj G)
    obtain ⟨P⟩ := hBin A.obj B.obj
    obtain ⟨GP⟩ := hPresB P
    let GPprod : BinaryProd C (G.F.obj A.obj) (G.F.obj B.obj) :=
      { obj := G.F.obj P.obj
        fst := G.F.map P.fst
        snd := G.F.map P.snd
        isProd := GP }
    obtain ⟨GGP⟩ := hPresB GPprod
    let θP : C.Hom P.obj (G.F.obj P.obj) :=
      GP.lift (C.comp P.fst A.coalg) (C.comp P.snd B.coalg)
    have hθ_fst : C.comp θP (G.F.map P.fst) = C.comp P.fst A.coalg :=
      GP.lift_fst _ _
    have hθ_snd : C.comp θP (G.F.map P.snd) = C.comp P.snd B.coalg :=
      GP.lift_snd _ _
    let ε : ∀ X : C.Obj, C.Hom (G.F.obj X) X := fun X => G.counit.app X
    let δ : ∀ X : C.Obj, C.Hom (G.F.obj X) (G.F.obj (G.F.obj X)) := fun X => G.comult.app X
    have hε_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y), C.comp (G.F.map f) (ε Y) = C.comp (ε X) f :=
      fun f => G.counit.naturality f
    have hδ_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
        C.comp (G.F.map f) (δ Y) = C.comp (δ X) (G.F.map (G.F.map f)) :=
      fun f => G.comult.naturality f
    let Pcoalg : CoalgObj G :=
      { obj := P.obj
        coalg := θP
        coalg_counit := by
          have h1 : C.comp (C.comp θP (ε P.obj)) P.fst = P.fst := by
            rw [C.assoc, ← hε_nat P.fst, ← C.assoc, hθ_fst, C.assoc]
            exact (congrArg (C.comp P.fst) A.coalg_counit).trans (C.comp_id P.fst)
          have h2 : C.comp (C.comp θP (ε P.obj)) P.snd = P.snd := by
            rw [C.assoc, ← hε_nat P.snd, ← C.assoc, hθ_snd, C.assoc]
            exact (congrArg (C.comp P.snd) B.coalg_counit).trans (C.comp_id P.snd)
          have hid1 : C.comp (C.id P.obj) P.fst = P.fst := C.id_comp P.fst
          have hid2 : C.comp (C.id P.obj) P.snd = P.snd := C.id_comp P.snd
          exact (P.isProd.lift_uniq P.fst P.snd _ h1 h2).trans
            (P.isProd.lift_uniq P.fst P.snd _ hid1 hid2).symm
        coalg_coassoc := by
          have hA : C.comp A.coalg (G.F.map A.coalg) = C.comp A.coalg (δ A.obj) := A.coalg_coassoc
          have hB : C.comp B.coalg (G.F.map B.coalg) = C.comp B.coalg (δ B.obj) := B.coalg_coassoc
          have hL1 : C.comp (C.comp θP (G.F.map θP)) (G.F.map (G.F.map P.fst)) =
              C.comp P.fst (C.comp A.coalg (δ A.obj)) := by
            rw [C.assoc, ← G.F.map_comp, hθ_fst, G.F.map_comp, ← C.assoc, hθ_fst, C.assoc, hA]
          have hL2 : C.comp (C.comp θP (G.F.map θP)) (G.F.map (G.F.map P.snd)) =
              C.comp P.snd (C.comp B.coalg (δ B.obj)) := by
            rw [C.assoc, ← G.F.map_comp, hθ_snd, G.F.map_comp, ← C.assoc, hθ_snd, C.assoc, hB]
          have hR1 : C.comp (C.comp θP (δ P.obj)) (G.F.map (G.F.map P.fst)) =
              C.comp P.fst (C.comp A.coalg (δ A.obj)) := by
            rw [C.assoc, ← hδ_nat P.fst, ← C.assoc, hθ_fst, C.assoc]
          have hR2 : C.comp (C.comp θP (δ P.obj)) (G.F.map (G.F.map P.snd)) =
              C.comp P.snd (C.comp B.coalg (δ B.obj)) := by
            rw [C.assoc, ← hδ_nat P.snd, ← C.assoc, hθ_snd, C.assoc]
          exact (GGP.lift_uniq _ _ _ hL1 hL2).trans (GGP.lift_uniq _ _ _ hR1 hR2).symm }
    let fstC : CoalgHom Pcoalg A := { hom := P.fst, comm := hθ_fst.symm }
    let sndC : CoalgHom Pcoalg B := { hom := P.snd, comm := hθ_snd.symm }
    exact ⟨{
      obj := Pcoalg
      fst := fstC
      snd := sndC
      isProd :=
        { lift := fun {X} f g =>
            { hom := P.isProd.lift f.hom g.hom
              comm := by
                have hL1 : C.comp (C.comp (P.isProd.lift f.hom g.hom) θP) (G.F.map P.fst) =
                    C.comp f.hom A.coalg := by
                  rw [C.assoc, hθ_fst, ← C.assoc, P.isProd.lift_fst]
                have hL2 : C.comp (C.comp (P.isProd.lift f.hom g.hom) θP) (G.F.map P.snd) =
                    C.comp g.hom B.coalg := by
                  rw [C.assoc, hθ_snd, ← C.assoc, P.isProd.lift_snd]
                have hR1 : C.comp (C.comp X.coalg (G.F.map (P.isProd.lift f.hom g.hom))) (G.F.map P.fst) =
                    C.comp f.hom A.coalg := by
                  rw [C.assoc, ← G.F.map_comp, P.isProd.lift_fst, ← f.comm]
                have hR2 : C.comp (C.comp X.coalg (G.F.map (P.isProd.lift f.hom g.hom))) (G.F.map P.snd) =
                    C.comp g.hom B.coalg := by
                  rw [C.assoc, ← G.F.map_comp, P.isProd.lift_snd, ← g.comm]
                exact (GP.lift_uniq _ _ _ hL1 hL2).trans (GP.lift_uniq _ _ _ hR1 hR2).symm }
          lift_fst := fun f g => by dsimp [coalgCat, fstC]; cases f; congr 1; exact P.isProd.lift_fst _ _
          lift_snd := fun f g => by dsimp [coalgCat, sndC]; cases g; congr 1; exact P.isProd.lift_snd _ _
          lift_uniq := fun f g h hf hg => by
            cases h; congr 1
            exact P.isProd.lift_uniq f.hom g.hom _ (congrArg CoalgHom.hom hf)
              (congrArg CoalgHom.hom hg) }
    }⟩

/-! ### Part 4: Product Comonads `Set^{(- × S)} ≃ Set / S` & Concrete Non-Degenerate Witnesses -/

private def setProdComonad_iso_slice (S : Type) : SetCoalgSliceIso S where
  objEquiv :=
    { toFun := fun A => { carrier := A.carrier, proj := fun x => (A.coalg x).2 }
      invFun := fun B =>
        { carrier := B.carrier
          coalg := fun x => (x, B.proj x)
          coalg_counit := fun _ => rfl
          coalg_coassoc := fun _ => rfl }
      left_inv := fun A => by
        cases A with | mk carrier coalg hcou hcoa =>
        dsimp
        congr 1
        funext x
        exact Prod.ext (hcou x).symm rfl
      right_inv := fun _ => rfl }
  homEquiv := fun A B =>
    { toFun := fun f =>
        { toFun := f.toFun
          comm := fun x => congrArg Prod.snd (f.comm x) }
      invFun := fun f =>
        { toFun := f.toFun
          comm := fun x => Prod.ext (by rw [B.coalg_counit, A.coalg_counit]) (f.comm x) }
      left_inv := fun f => by cases f; rfl
      right_inv := fun f => by cases f; rfl }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private theorem boolGroupMonCat_witness :
    (∃ (f g : boolGroupMonCat.Hom false true), f ≠ g) ∧
    (∃ (A B : CComonObj boolGroupMonCat), A ≠ B ∧
      (∃ h : CComonHom A B, h.hom = true) ∧
      (∀ h : CComonHom A B, h.hom ≠ false)) := by
  refine ⟨⟨false, true, Bool.noConfusion⟩, ?_⟩
  let A : CComonObj boolGroupMonCat :=
    { obj := false, comult := true, counit := true
      coassoc := rfl, counit_left := rfl, counit_right := rfl, cocomm := rfl }
  let B : CComonObj boolGroupMonCat :=
    { obj := true, comult := true, counit := true
      coassoc := rfl, counit_left := rfl, counit_right := rfl, cocomm := rfl }
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro h
    exact Bool.noConfusion (congrArg CComonObj.obj h)
  · exact ⟨{ hom := true, hom_comult := rfl, hom_counit := rfl }, rfl⟩
  · intro h hf
    have hc := h.hom_counit
    dsimp [boolGroupMonCat, A, B] at hc
    rw [hf] at hc
    exact Bool.noConfusion hc

private theorem slice_fin2_witness :
    ∃ (X Y : SetSliceObj (Fin 2)),
      Nonempty X.carrier ∧ Nonempty Y.carrier ∧ (SetSliceHom X Y → False) := by
  let X : SetSliceObj (Fin 2) := { carrier := Unit, proj := fun _ => ⟨0, by decide⟩ }
  let Y : SetSliceObj (Fin 2) := { carrier := Unit, proj := fun _ => ⟨1, by decide⟩ }
  refine ⟨X, Y, ⟨()⟩, ⟨()⟩, ?_⟩
  intro f
  have hc := f.comm ()
  have hval : (1 : Nat) = 0 := congrArg Fin.val hc
  exact Nat.noConfusion hval

end OMA.P_mo_177594

theorem OMA.solution : type_of% @OMA.S_mo_177594.main :=
  ⟨OMA.P_mo_177594.fox_ccomon_cartesian,
   ⟨fun C => ⟨OMA.P_mo_177594.idComonad_coalg_iso C⟩,
    OMA.P_mo_177594.disc2_coalg_no_terminal,
    OMA.P_mo_177594.disc2_coalg_no_binary_products⟩,
   OMA.P_mo_177594.prod_preserving_comonad_cartesian,
   ⟨fun S => ⟨OMA.P_mo_177594.setProdComonad_iso_slice S⟩,
    OMA.P_mo_177594.boolGroupMonCat_witness.1,
    OMA.P_mo_177594.boolGroupMonCat_witness.2,
    OMA.P_mo_177594.slice_fin2_witness⟩⟩
