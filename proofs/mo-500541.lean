import OMAStatements.S_mo_500541
namespace OMA.P_mo_500541
open OMA.S_mo_500541
/-! ### Section 1: Monoidal Coherence Lemmas & Algebra Axioms -/
private theorem pb4 (C : BraidedMonoidalCat) {X Y Z : C.Obj}
    (e : C.Hom X Y) (eInv : C.Hom Y X) (h : C.comp eInv e = C.id Y)
    {f g : C.Hom Y Z} (heq : C.comp e f = C.comp e g) : f = g := by
  have h1 : C.comp eInv (C.comp e f) = C.comp eInv (C.comp e g) := congrArg (C.comp eInv) heq
  rw [<- C.comp_assoc, <- C.comp_assoc, h, C.id_comp, C.id_comp] at h1
  exact h1
private theorem pb0 (C : BraidedMonoidalCat) {X Y Z : C.Obj}
    (e : C.Hom Y Z) (eInv : C.Hom Z Y) (h : C.comp e eInv = C.id Y)
    {f g : C.Hom X Y} (heq : C.comp f e = C.comp g e) : f = g := by
  have h1 : C.comp (C.comp f e) eInv = C.comp (C.comp g e) eInv :=
    congrArg (fun k => C.comp k eInv) heq
  rw [C.comp_assoc, C.comp_assoc, h, C.comp_id, C.comp_id] at h1
  exact h1
private theorem pa0 (C : BraidedMonoidalCat) {X Y₁ Y₂ Y₃ : C.Obj}
    (f : C.Hom Y₁ Y₂) (g : C.Hom Y₂ Y₃) :
    C.tensorHom (C.id X) (C.comp f g) =
    C.comp (C.tensorHom (C.id X) f) (C.tensorHom (C.id X) g) := by
  rw [<- C.tensor_comp, C.id_comp]
private theorem pa1 (C : BraidedMonoidalCat) {X₁ X₂ X₃ Y : C.Obj}
    (f : C.Hom X₁ X₂) (g : C.Hom X₂ X₃) :
    C.tensorHom (C.comp f g) (C.id Y) =
    C.comp (C.tensorHom f (C.id Y)) (C.tensorHom g (C.id Y)) := by
  rw [<- C.tensor_comp, C.id_comp]
private theorem pv9 (C : BraidedMonoidalCat) {X₁ Y₁ X₂ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.comp (C.tensorHom (C.id X₁) g) (C.tensorHom f (C.id Y₂)) =
    C.comp (C.tensorHom f (C.id X₂)) (C.tensorHom (C.id Y₁) g) := by
  rw [<- C.tensor_comp, <- C.tensor_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]
private theorem pp1 (C : BraidedMonoidalCat) {X Y : C.Obj}
    {f g : C.Hom X Y}
    (h : C.tensorHom (C.id C.tensorUnit) f = C.tensorHom (C.id C.tensorUnit) g) : f = g := by
  have h1 : C.comp (C.leftUnitor X) f = C.comp (C.leftUnitor X) g := by
    rw [<- C.leftUnitor_nat f, <- C.leftUnitor_nat g, h]
  exact pb4 C (C.leftUnitor X) (C.leftUnitorInv X) (C.leftUnitor_inv_right X) h1
private theorem pm1 (C : BraidedMonoidalCat) {X Y : C.Obj}
    {f g : C.Hom X Y}
    (h : C.tensorHom f (C.id C.tensorUnit) = C.tensorHom g (C.id C.tensorUnit)) : f = g := by
  have h1 : C.comp (C.rightUnitor X) f = C.comp (C.rightUnitor X) g := by
    rw [<- C.rightUnitor_nat f, <- C.rightUnitor_nat g, h]
  exact pb4 C (C.rightUnitor X) (C.rightUnitorInv X) (C.rightUnitor_inv_right X) h1
private theorem pd6 (C : BraidedMonoidalCat) {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) (h : C.Hom X₃ Y₃) :
    C.comp (C.tensorHom f (C.tensorHom g h)) (C.assocInv Y₁ Y₂ Y₃) =
    C.comp (C.assocInv X₁ X₂ X₃) (C.tensorHom (C.tensorHom f g) h) := by
  apply pb4 C (C.assoc X₁ X₂ X₃) (C.assocInv X₁ X₂ X₃) (C.assoc_inv_right X₁ X₂ X₃)
  rw [<- C.comp_assoc, <- C.comp_assoc, C.assoc_inv_left, C.id_comp]
  rw [<- C.assoc_nat f g h, C.comp_assoc, C.assoc_inv_left, C.comp_id]
private theorem pw9 (C : BraidedMonoidalCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.leftUnitorInv Y) =
    C.comp (C.leftUnitorInv X) (C.tensorHom (C.id C.tensorUnit) f) := by
  apply pb4 C (C.leftUnitor X) (C.leftUnitorInv X) (C.leftUnitor_inv_right X)
  rw [<- C.comp_assoc, <- C.comp_assoc, C.leftUnitor_inv_left, C.id_comp]
  rw [<- C.leftUnitor_nat f, C.comp_assoc, C.leftUnitor_inv_left, C.comp_id]
private theorem py0 (C : BraidedMonoidalCat) {X₁ Y₁ X₂ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.comp (C.tensorHom g f) (C.braidInv Y₁ Y₂) =
    C.comp (C.braidInv X₁ X₂) (C.tensorHom f g) := by
  apply pb4 C (C.braid X₁ X₂) (C.braidInv X₁ X₂) (C.braid_inv_right X₁ X₂)
  rw [<- C.comp_assoc, <- C.comp_assoc, C.braid_inv_left, C.id_comp]
  rw [<- C.braid_nat f g, C.comp_assoc, C.braid_inv_left, C.comp_id]
private theorem pd2 (C : BraidedMonoidalCat) (X Y : C.Obj) :
    C.comp (C.assoc C.tensorUnit X Y) (C.leftUnitor (C.tensorObj X Y)) =
    C.tensorHom (C.leftUnitor X) (C.id Y) := by
  apply pp1 C
  have h :
      C.comp (C.tensorHom (C.assoc C.tensorUnit C.tensorUnit X) (C.id Y))
        (C.comp (C.assoc C.tensorUnit (C.tensorObj C.tensorUnit X) Y)
          (C.tensorHom (C.id C.tensorUnit)
            (C.comp (C.assoc C.tensorUnit X Y) (C.leftUnitor (C.tensorObj X Y))))) =
      C.comp (C.tensorHom (C.assoc C.tensorUnit C.tensorUnit X) (C.id Y))
        (C.comp (C.assoc C.tensorUnit (C.tensorObj C.tensorUnit X) Y)
          (C.tensorHom (C.id C.tensorUnit) (C.tensorHom (C.leftUnitor X) (C.id Y)))) := by
    calc
      C.comp (C.tensorHom (C.assoc C.tensorUnit C.tensorUnit X) (C.id Y))
          (C.comp (C.assoc C.tensorUnit (C.tensorObj C.tensorUnit X) Y)
            (C.tensorHom (C.id C.tensorUnit)
              (C.comp (C.assoc C.tensorUnit X Y) (C.leftUnitor (C.tensorObj X Y)))))
        = C.comp
            (C.comp (C.tensorHom (C.assoc C.tensorUnit C.tensorUnit X) (C.id Y))
              (C.comp (C.assoc C.tensorUnit (C.tensorObj C.tensorUnit X) Y)
                (C.tensorHom (C.id C.tensorUnit) (C.assoc C.tensorUnit X Y))))
            (C.tensorHom (C.id C.tensorUnit) (C.leftUnitor (C.tensorObj X Y))) := by
            rw [pa0]
            simp only [C.comp_assoc]
      _ = C.comp (C.assoc (C.tensorObj C.tensorUnit C.tensorUnit) X Y)
            (C.comp (C.assoc C.tensorUnit C.tensorUnit (C.tensorObj X Y))
              (C.tensorHom (C.id C.tensorUnit) (C.leftUnitor (C.tensorObj X Y)))) := by
            rw [C.pentagon C.tensorUnit C.tensorUnit X Y, C.comp_assoc]
      _ = C.comp (C.assoc (C.tensorObj C.tensorUnit C.tensorUnit) X Y)
            (C.tensorHom (C.rightUnitor C.tensorUnit) (C.id (C.tensorObj X Y))) := by
            rw [C.triangle C.tensorUnit (C.tensorObj X Y)]
      _ = C.comp (C.tensorHom (C.tensorHom (C.rightUnitor C.tensorUnit) (C.id X)) (C.id Y))
            (C.assoc C.tensorUnit X Y) := by
            have ha := C.assoc_nat (C.rightUnitor C.tensorUnit) (C.id X) (C.id Y)
            rw [C.tensor_id] at ha
            exact ha.symm
      _ = C.comp (C.tensorHom (C.comp (C.assoc C.tensorUnit C.tensorUnit X)
              (C.tensorHom (C.id C.tensorUnit) (C.leftUnitor X))) (C.id Y))
            (C.assoc C.tensorUnit X Y) := by
            rw [<- C.triangle C.tensorUnit X]
      _ = C.comp (C.tensorHom (C.assoc C.tensorUnit C.tensorUnit X) (C.id Y))
            (C.comp (C.tensorHom (C.tensorHom (C.id C.tensorUnit) (C.leftUnitor X)) (C.id Y))
              (C.assoc C.tensorUnit X Y)) := by
            rw [pa1, C.comp_assoc]
      _ = C.comp (C.tensorHom (C.assoc C.tensorUnit C.tensorUnit X) (C.id Y))
            (C.comp (C.assoc C.tensorUnit (C.tensorObj C.tensorUnit X) Y)
              (C.tensorHom (C.id C.tensorUnit) (C.tensorHom (C.leftUnitor X) (C.id Y)))) := by
            rw [C.assoc_nat (C.id C.tensorUnit) (C.leftUnitor X) (C.id Y)]
  have h1 := pb4 C
    (C.tensorHom (C.assoc C.tensorUnit C.tensorUnit X) (C.id Y))
    (C.tensorHom (C.assocInv C.tensorUnit C.tensorUnit X) (C.id Y))
    (by rw [<- C.tensor_comp, C.assoc_inv_right, C.id_comp, C.tensor_id])
    h
  exact pb4 C
    (C.assoc C.tensorUnit (C.tensorObj C.tensorUnit X) Y)
    (C.assocInv C.tensorUnit (C.tensorObj C.tensorUnit X) Y)
    (C.assoc_inv_right C.tensorUnit (C.tensorObj C.tensorUnit X) Y)
    h1
private theorem pi8 (C : BraidedMonoidalCat) (X Y : C.Obj) :
    C.comp (C.assoc X Y C.tensorUnit) (C.tensorHom (C.id X) (C.rightUnitor Y)) =
    C.rightUnitor (C.tensorObj X Y) := by
  apply pm1 C
  have h :
      C.comp (C.tensorHom (C.comp (C.assoc X Y C.tensorUnit)
        (C.tensorHom (C.id X) (C.rightUnitor Y))) (C.id C.tensorUnit))
        (C.assoc X Y C.tensorUnit) =
      C.comp (C.tensorHom (C.rightUnitor (C.tensorObj X Y)) (C.id C.tensorUnit))
        (C.assoc X Y C.tensorUnit) := by
    calc
      C.comp (C.tensorHom (C.comp (C.assoc X Y C.tensorUnit)
          (C.tensorHom (C.id X) (C.rightUnitor Y))) (C.id C.tensorUnit))
          (C.assoc X Y C.tensorUnit)
        = C.comp (C.tensorHom (C.assoc X Y C.tensorUnit) (C.id C.tensorUnit))
            (C.comp (C.tensorHom (C.tensorHom (C.id X) (C.rightUnitor Y)) (C.id C.tensorUnit))
              (C.assoc X Y C.tensorUnit)) := by
            rw [pa1, C.comp_assoc]
      _ = C.comp (C.tensorHom (C.assoc X Y C.tensorUnit) (C.id C.tensorUnit))
            (C.comp (C.assoc X (C.tensorObj Y C.tensorUnit) C.tensorUnit)
              (C.tensorHom (C.id X) (C.tensorHom (C.rightUnitor Y) (C.id C.tensorUnit)))) := by
            rw [C.assoc_nat (C.id X) (C.rightUnitor Y) (C.id C.tensorUnit)]
      _ = C.comp (C.tensorHom (C.assoc X Y C.tensorUnit) (C.id C.tensorUnit))
            (C.comp (C.assoc X (C.tensorObj Y C.tensorUnit) C.tensorUnit)
              (C.tensorHom (C.id X)
                (C.comp (C.assoc Y C.tensorUnit C.tensorUnit)
                  (C.tensorHom (C.id Y) (C.leftUnitor C.tensorUnit))))) := by
            rw [<- C.triangle Y C.tensorUnit]
      _ = C.comp
            (C.comp (C.tensorHom (C.assoc X Y C.tensorUnit) (C.id C.tensorUnit))
              (C.comp (C.assoc X (C.tensorObj Y C.tensorUnit) C.tensorUnit)
                (C.tensorHom (C.id X) (C.assoc Y C.tensorUnit C.tensorUnit))))
            (C.tensorHom (C.id X) (C.tensorHom (C.id Y) (C.leftUnitor C.tensorUnit))) := by
            rw [pa0]
            simp only [C.comp_assoc]
      _ = C.comp (C.assoc (C.tensorObj X Y) C.tensorUnit C.tensorUnit)
            (C.comp (C.assoc X Y (C.tensorObj C.tensorUnit C.tensorUnit))
              (C.tensorHom (C.id X) (C.tensorHom (C.id Y) (C.leftUnitor C.tensorUnit)))) := by
            rw [C.pentagon X Y C.tensorUnit C.tensorUnit, C.comp_assoc]
      _ = C.comp (C.assoc (C.tensorObj X Y) C.tensorUnit C.tensorUnit)
            (C.comp (C.tensorHom (C.id (C.tensorObj X Y)) (C.leftUnitor C.tensorUnit))
              (C.assoc X Y C.tensorUnit)) := by
            have ha := C.assoc_nat (C.id X) (C.id Y) (C.leftUnitor C.tensorUnit)
            rw [C.tensor_id] at ha
            rw [<- ha]
      _ = C.comp (C.tensorHom (C.rightUnitor (C.tensorObj X Y)) (C.id C.tensorUnit))
            (C.assoc X Y C.tensorUnit) := by
            rw [<- C.comp_assoc, C.triangle (C.tensorObj X Y) C.tensorUnit]
  exact pb0 C (C.assoc X Y C.tensorUnit) (C.assocInv X Y C.tensorUnit)
    (C.assoc_inv_left X Y C.tensorUnit) h
private theorem pc4 (C : BraidedMonoidalCat) :
    C.leftUnitor C.tensorUnit = C.rightUnitor C.tensorUnit := by
  apply pm1 C
  apply pb0 C (C.leftUnitor C.tensorUnit) (C.leftUnitorInv C.tensorUnit)
    (C.leftUnitor_inv_left C.tensorUnit)
  calc
    C.comp (C.tensorHom (C.leftUnitor C.tensorUnit) (C.id C.tensorUnit)) (C.leftUnitor C.tensorUnit)
      = C.comp (C.assoc C.tensorUnit C.tensorUnit C.tensorUnit)
          (C.comp (C.leftUnitor (C.tensorObj C.tensorUnit C.tensorUnit)) (C.leftUnitor C.tensorUnit)) := by
          rw [<- C.comp_assoc, pd2 C C.tensorUnit C.tensorUnit]
    _ = C.comp (C.assoc C.tensorUnit C.tensorUnit C.tensorUnit)
          (C.comp (C.tensorHom (C.id C.tensorUnit) (C.leftUnitor C.tensorUnit))
            (C.leftUnitor C.tensorUnit)) := by
          rw [C.leftUnitor_nat (C.leftUnitor C.tensorUnit)]
    _ = C.comp (C.tensorHom (C.rightUnitor C.tensorUnit) (C.id C.tensorUnit))
          (C.leftUnitor C.tensorUnit) := by
          rw [<- C.comp_assoc, C.triangle C.tensorUnit C.tensorUnit]
private theorem pp7 (C : BraidedMonoidalCat) (X Y : C.Obj) :
    C.comp (C.leftUnitorInv (C.tensorObj X Y)) (C.assocInv C.tensorUnit X Y) =
    C.tensorHom (C.leftUnitorInv X) (C.id Y) := by
  apply pb0 C (C.tensorHom (C.leftUnitor X) (C.id Y))
    (C.tensorHom (C.leftUnitorInv X) (C.id Y))
    (by rw [<- C.tensor_comp, C.leftUnitor_inv_left, C.id_comp, C.tensor_id])
  rw [<- C.tensor_comp, C.leftUnitor_inv_right, C.id_comp, C.tensor_id]
  rw [<- pd2 C X Y, C.comp_assoc, <- C.comp_assoc (C.assocInv _ _ _), C.assoc_inv_right, C.id_comp, C.leftUnitor_inv_right]
private theorem pp2 (C : BraidedMonoidalCat) (X Y : C.Obj) :
    C.comp (C.rightUnitorInv (C.tensorObj X Y)) (C.assoc X Y C.tensorUnit) =
    C.tensorHom (C.id X) (C.rightUnitorInv Y) := by
  apply pb0 C (C.tensorHom (C.id X) (C.rightUnitor Y))
    (C.tensorHom (C.id X) (C.rightUnitorInv Y))
    (by rw [<- C.tensor_comp, C.id_comp, C.rightUnitor_inv_left, C.tensor_id])
  rw [<- C.tensor_comp, C.id_comp, C.rightUnitor_inv_right, C.tensor_id]
  rw [C.comp_assoc, pi8 C X Y, C.rightUnitor_inv_right]
private theorem ps5 (C : BraidedMonoidalCat) : IsAlg C (unitAlgData C) where
  mul_assoc := by
    dsimp [unitAlgData]
    rw [C.leftUnitor_nat (C.leftUnitor C.tensorUnit)]
    rw [<- C.comp_assoc, pd2 C C.tensorUnit C.tensorUnit]
  unit_left := by
    dsimp [unitAlgData]
    rw [C.tensor_id, C.id_comp]
  unit_right := by
    dsimp [unitAlgData]
    rw [C.tensor_id, C.id_comp, pc4 C]
private theorem pA7 (C : BraidedMonoidalCat) (X : DualizableObj C) :
    IsAlg C (endAlgData C X) where
  mul_assoc := by
    dsimp [endAlgData]
    let m := C.comp (C.assocInv X.dual X.obj X.dual)
      (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual))
    have hm_eq :
        C.comp (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual))
          (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual)))
            (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual))) =
        C.tensorHom (C.id X.obj) m := by
      simp only [m, <- C.tensor_comp, C.id_comp]
    rw [hm_eq]
    have hmid :
        C.comp (C.assoc X.dual (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual))
          (C.comp (C.tensorHom (C.id X.dual) (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual))
            (C.tensorHom (C.id X.obj) m))) m) =
        C.comp (C.tensorHom m (C.id (C.tensorObj X.obj X.dual))) m := by
      calc
        C.comp (C.assoc X.dual (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual))
            (C.comp (C.tensorHom (C.id X.dual)
              (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual))
                (C.tensorHom (C.id X.obj) m))) m)
          = C.comp (C.assoc X.dual (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual))
              (C.comp (C.tensorHom (C.id X.dual) (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual)))
                (C.comp (C.comp (C.tensorHom (C.id X.dual) (C.tensorHom (C.id X.obj) m))
                    (C.assocInv X.dual X.obj X.dual))
                  (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual)))) := by
              rw [pa0]
              simp only [m, C.comp_assoc]
        _ = C.comp (C.assoc X.dual (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual))
              (C.comp (C.tensorHom (C.id X.dual) (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual)))
                (C.comp (C.assocInv X.dual X.obj (C.tensorObj X.dual (C.tensorObj X.obj X.dual)))
                  (C.comp (C.tensorHom (C.tensorHom (C.id X.dual) (C.id X.obj)) m)
                    (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual))))) := by
              rw [pd6 C (C.id X.dual) (C.id X.obj) m, C.comp_assoc]
        _ = C.comp (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id (C.tensorObj X.obj X.dual)))
              (C.comp (C.assoc (C.tensorObj X.dual X.obj) X.dual (C.tensorObj X.obj X.dual))
                (C.comp (C.tensorHom (C.id (C.tensorObj X.dual X.obj)) m)
                  (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual)))) := by
              rw [C.tensor_id]
              have hp :
                  C.comp (C.assoc X.dual (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual))
                    (C.comp (C.tensorHom (C.id X.dual) (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual)))
                      (C.assocInv X.dual X.obj (C.tensorObj X.dual (C.tensorObj X.obj X.dual)))) =
                  C.comp (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id (C.tensorObj X.obj X.dual)))
                    (C.assoc (C.tensorObj X.dual X.obj) X.dual (C.tensorObj X.obj X.dual)) := by
                apply pb4 C
                  (C.tensorHom (C.assoc X.dual X.obj X.dual) (C.id (C.tensorObj X.obj X.dual)))
                  (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id (C.tensorObj X.obj X.dual)))
                  (by rw [<- C.tensor_comp, C.assoc_inv_right, C.id_comp, C.tensor_id])
                calc
                  C.comp (C.tensorHom (C.assoc X.dual X.obj X.dual) (C.id (C.tensorObj X.obj X.dual)))
                      (C.comp (C.assoc X.dual (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual))
                        (C.comp (C.tensorHom (C.id X.dual) (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual)))
                          (C.assocInv X.dual X.obj (C.tensorObj X.dual (C.tensorObj X.obj X.dual)))))
                    = C.comp
                        (C.comp (C.tensorHom (C.assoc X.dual X.obj X.dual) (C.id (C.tensorObj X.obj X.dual)))
                          (C.comp (C.assoc X.dual (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual))
                            (C.tensorHom (C.id X.dual) (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual)))))
                        (C.assocInv X.dual X.obj (C.tensorObj X.dual (C.tensorObj X.obj X.dual))) := by
                        simp only [C.comp_assoc]
                  _ = C.comp (C.assoc (C.tensorObj X.dual X.obj) X.dual (C.tensorObj X.obj X.dual))
                        (C.comp (C.assoc X.dual X.obj (C.tensorObj X.dual (C.tensorObj X.obj X.dual)))
                          (C.assocInv X.dual X.obj (C.tensorObj X.dual (C.tensorObj X.obj X.dual)))) := by
                        rw [C.pentagon X.dual X.obj X.dual (C.tensorObj X.obj X.dual), C.comp_assoc]
                  _ = C.assoc (C.tensorObj X.dual X.obj) X.dual (C.tensorObj X.obj X.dual) := by
                        rw [C.assoc_inv_left, C.comp_id]
                  _ = C.comp (C.tensorHom (C.assoc X.dual X.obj X.dual) (C.id (C.tensorObj X.obj X.dual)))
                        (C.comp (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id (C.tensorObj X.obj X.dual)))
                          (C.assoc (C.tensorObj X.dual X.obj) X.dual (C.tensorObj X.obj X.dual))) := by
                        rw [<- C.comp_assoc, <- C.tensor_comp, C.assoc_inv_left, C.id_comp, C.tensor_id, C.id_comp]
              simp only [<- C.comp_assoc]
              rw [C.comp_assoc (C.assoc X.dual (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual)), hp]
        _ = C.comp (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id (C.tensorObj X.obj X.dual)))
              (C.comp (C.assoc (C.tensorObj X.dual X.obj) X.dual (C.tensorObj X.obj X.dual))
                (C.comp (C.tensorHom X.ev (C.id (C.tensorObj X.dual (C.tensorObj X.obj X.dual))))
                  (C.comp (C.tensorHom (C.id C.tensorUnit) m) (C.leftUnitor X.dual)))) := by
              rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj X.dual X.obj)) m), pv9 C X.ev m, C.comp_assoc]
        _ = C.comp (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id (C.tensorObj X.obj X.dual)))
              (C.comp (C.tensorHom (C.tensorHom X.ev (C.id X.dual)) (C.id (C.tensorObj X.obj X.dual)))
                (C.comp (C.assoc C.tensorUnit X.dual (C.tensorObj X.obj X.dual))
                  (C.comp (C.leftUnitor (C.tensorObj X.dual (C.tensorObj X.obj X.dual))) m))) := by
              rw [C.leftUnitor_nat m]
              have ha := C.assoc_nat X.ev (C.id X.dual) (C.id (C.tensorObj X.obj X.dual))
              rw [C.tensor_id] at ha
              rw [<- C.comp_assoc (C.assoc (C.tensorObj X.dual X.obj) X.dual (C.tensorObj X.obj X.dual)), <- ha]
              simp only [C.comp_assoc]
        _ = C.comp (C.tensorHom m (C.id (C.tensorObj X.obj X.dual))) m := by
              rw [<- C.comp_assoc (C.assoc C.tensorUnit X.dual (C.tensorObj X.obj X.dual)), pd2 C X.dual (C.tensorObj X.obj X.dual)]
              simp only [m, <- C.comp_assoc, <- C.tensor_comp, C.id_comp]
    calc
      C.comp (C.tensorHom (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual))
          (C.tensorHom (C.id X.obj) m)) (C.id (C.tensorObj X.obj X.dual)))
          (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual)) (C.tensorHom (C.id X.obj) m))
        = C.comp (C.tensorHom (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual)) (C.id (C.tensorObj X.obj X.dual)))
            (C.comp (C.tensorHom (C.tensorHom (C.id X.obj) m) (C.id (C.tensorObj X.obj X.dual)))
              (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual)) (C.tensorHom (C.id X.obj) m))) := by
            rw [pa1, C.comp_assoc]
      _ = C.comp (C.tensorHom (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual)) (C.id (C.tensorObj X.obj X.dual)))
            (C.comp (C.assoc X.obj (C.tensorObj X.dual (C.tensorObj X.obj X.dual)) (C.tensorObj X.obj X.dual))
              (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom m (C.id (C.tensorObj X.obj X.dual))))
                (C.tensorHom (C.id X.obj) m))) := by
            rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) m) (C.id (C.tensorObj X.obj X.dual))), C.assoc_nat (C.id X.obj) m (C.id (C.tensorObj X.obj X.dual)), C.comp_assoc]
      _ = C.comp (C.tensorHom (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual)) (C.id (C.tensorObj X.obj X.dual)))
            (C.comp (C.assoc X.obj (C.tensorObj X.dual (C.tensorObj X.obj X.dual)) (C.tensorObj X.obj X.dual))
              (C.tensorHom (C.id X.obj) (C.comp (C.tensorHom m (C.id (C.tensorObj X.obj X.dual))) m))) := by
            rw [<- pa0]
      _ = C.comp (C.tensorHom (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual)) (C.id (C.tensorObj X.obj X.dual)))
            (C.comp (C.assoc X.obj (C.tensorObj X.dual (C.tensorObj X.obj X.dual)) (C.tensorObj X.obj X.dual))
              (C.tensorHom (C.id X.obj)
                (C.comp (C.assoc X.dual (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual))
                  (C.comp (C.tensorHom (C.id X.dual)
                    (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual))
                      (C.tensorHom (C.id X.obj) m))) m)))) := by
            rw [hmid]
      _ = C.comp
            (C.comp (C.tensorHom (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual)) (C.id (C.tensorObj X.obj X.dual)))
              (C.comp (C.assoc X.obj (C.tensorObj X.dual (C.tensorObj X.obj X.dual)) (C.tensorObj X.obj X.dual))
                (C.tensorHom (C.id X.obj) (C.assoc X.dual (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual)))))
            (C.comp (C.tensorHom (C.id X.obj)
                (C.tensorHom (C.id X.dual)
                  (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual))
                    (C.tensorHom (C.id X.obj) m))))
              (C.tensorHom (C.id X.obj) m)) := by
            rw [pa0, pa0]
            simp only [C.comp_assoc]
      _ = C.comp (C.assoc (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual))
            (C.comp (C.assoc X.obj X.dual (C.tensorObj (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual)))
              (C.comp (C.tensorHom (C.id X.obj)
                (C.tensorHom (C.id X.dual)
                  (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual))
                    (C.tensorHom (C.id X.obj) m))))
                (C.tensorHom (C.id X.obj) m))) := by
            rw [C.pentagon X.obj X.dual (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual)]
            simp only [C.comp_assoc]
      _ = C.comp (C.assoc (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual) (C.tensorObj X.obj X.dual))
            (C.comp
              (C.tensorHom (C.id (C.tensorObj X.obj X.dual))
                (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual)) (C.tensorHom (C.id X.obj) m)))
              (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual)) (C.tensorHom (C.id X.obj) m))) := by
            have ha := C.assoc_nat (C.id X.obj) (C.id X.dual)
              (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual)) (C.tensorHom (C.id X.obj) m))
            rw [C.tensor_id] at ha
            rw [<- C.comp_assoc (C.assoc X.obj X.dual _), <- ha, C.comp_assoc]
  unit_left := by
    dsimp [endAlgData]
    apply pb4 C (C.leftUnitorInv (C.tensorObj X.obj X.dual))
      (C.leftUnitor (C.tensorObj X.obj X.dual)) (C.leftUnitor_inv_left (C.tensorObj X.obj X.dual))
    rw [C.leftUnitor_inv_right]
    calc
      C.comp (C.leftUnitorInv (C.tensorObj X.obj X.dual))
          (C.comp (C.tensorHom X.coev (C.id (C.tensorObj X.obj X.dual)))
            (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual))
              (C.comp (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual))
                (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual)))
                  (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual))))))
        = C.comp (C.tensorHom (C.leftUnitorInv X.obj) (C.id X.dual))
            (C.comp (C.assoc C.tensorUnit X.obj X.dual)
              (C.comp (C.tensorHom X.coev (C.id (C.tensorObj X.obj X.dual)))
                (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual))
                  (C.comp (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual))
                    (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual)))
                      (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual))))))) := by
            rw [<- pp7 C X.obj X.dual, C.comp_assoc, <- C.comp_assoc (C.assocInv _ _ _), C.assoc_inv_right, C.id_comp]
      _ = C.comp (C.tensorHom (C.leftUnitorInv X.obj) (C.id X.dual))
            (C.comp (C.tensorHom (C.tensorHom X.coev (C.id X.obj)) (C.id X.dual))
              (C.comp (C.assoc (C.tensorObj X.obj X.dual) X.obj X.dual)
                (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual))
                  (C.comp (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual))
                    (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual)))
                      (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual))))))) := by
            have ha := C.assoc_nat X.coev (C.id X.obj) (C.id X.dual)
            rw [C.tensor_id] at ha
            rw [<- C.comp_assoc (C.assoc C.tensorUnit X.obj X.dual), <- ha, C.comp_assoc]
      _ = C.comp (C.tensorHom (C.leftUnitorInv X.obj) (C.id X.dual))
            (C.comp (C.tensorHom (C.tensorHom X.coev (C.id X.obj)) (C.id X.dual))
              (C.comp (C.tensorHom (C.assoc X.obj X.dual X.obj) (C.id X.dual))
                (C.comp (C.assoc X.obj (C.tensorObj X.dual X.obj) X.dual)
                  (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual)))
                    (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual)))))) := by
            rw [<- C.comp_assoc (C.assoc (C.tensorObj X.obj X.dual) X.obj X.dual), <- C.pentagon X.obj X.dual X.obj X.dual]
            simp only [C.comp_assoc]
            rw [<- C.comp_assoc (C.tensorHom (C.id X.obj) (C.assoc X.dual X.obj X.dual)), <- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id, C.id_comp]
      _ = C.comp (C.tensorHom (C.leftUnitorInv X.obj) (C.id X.dual))
            (C.comp (C.tensorHom (C.tensorHom X.coev (C.id X.obj)) (C.id X.dual))
              (C.comp (C.tensorHom (C.assoc X.obj X.dual X.obj) (C.id X.dual))
                (C.comp (C.tensorHom (C.tensorHom (C.id X.obj) X.ev) (C.id X.dual))
                  (C.comp (C.assoc X.obj C.tensorUnit X.dual)
                    (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual)))))) := by
            rw [<- C.comp_assoc (C.assoc X.obj (C.tensorObj X.dual X.obj) X.dual), <- C.assoc_nat (C.id X.obj) X.ev (C.id X.dual), C.comp_assoc]
      _ = C.tensorHom
            (C.comp (C.leftUnitorInv X.obj)
              (C.comp (C.tensorHom X.coev (C.id X.obj))
                (C.comp (C.assoc X.obj X.dual X.obj)
                  (C.comp (C.tensorHom (C.id X.obj) X.ev) (C.rightUnitor X.obj)))))
            (C.id X.dual) := by
            rw [C.triangle X.obj X.dual]
            simp only [<- C.comp_assoc, <- C.tensor_comp, C.id_comp]
      _ = C.id (C.tensorObj X.obj X.dual) := by
            rw [X.zig, C.tensor_id]
  unit_right := by
    dsimp [endAlgData]
    apply pb4 C (C.rightUnitorInv (C.tensorObj X.obj X.dual))
      (C.rightUnitor (C.tensorObj X.obj X.dual)) (C.rightUnitor_inv_left (C.tensorObj X.obj X.dual))
    rw [C.rightUnitor_inv_right]
    calc
      C.comp (C.rightUnitorInv (C.tensorObj X.obj X.dual))
          (C.comp (C.tensorHom (C.id (C.tensorObj X.obj X.dual)) X.coev)
            (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual))
              (C.comp (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual))
                (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual)))
                  (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual))))))
        = C.comp (C.tensorHom (C.id X.obj) (C.rightUnitorInv X.dual))
            (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom (C.id X.dual) X.coev))
              (C.comp (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual))
                (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual)))
                  (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual))))) := by
            have ha := C.assoc_nat (C.id X.obj) (C.id X.dual) X.coev
            rw [C.tensor_id] at ha
            rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj X.obj X.dual)) X.coev), ha]
            rw [<- C.comp_assoc (C.rightUnitorInv _), <- C.comp_assoc (C.rightUnitorInv _), pp2 C X.obj X.dual]
            simp only [C.comp_assoc]
      _ = C.tensorHom (C.id X.obj)
            (C.comp (C.rightUnitorInv X.dual)
              (C.comp (C.tensorHom (C.id X.dual) X.coev)
                (C.comp (C.assocInv X.dual X.obj X.dual)
                  (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual))))) := by
            simp only [<- C.tensor_comp, C.id_comp]
      _ = C.id (C.tensorObj X.obj X.dual) := by
            rw [X.zag, C.tensor_id]
private theorem po1 (C : BraidedMonoidalCat) (X : C.Obj) :
    C.comp (C.braid C.tensorUnit X) (C.rightUnitor X) = C.leftUnitor X := by
  apply pp1 C
  apply pb4 C (C.assoc C.tensorUnit C.tensorUnit X)
    (C.assocInv C.tensorUnit C.tensorUnit X) (C.assoc_inv_right C.tensorUnit C.tensorUnit X)
  apply pb0 C (C.braid C.tensorUnit X) (C.braidInv C.tensorUnit X)
    (C.braid_inv_left C.tensorUnit X)
  calc
    C.comp (C.comp (C.assoc C.tensorUnit C.tensorUnit X)
        (C.tensorHom (C.id C.tensorUnit) (C.comp (C.braid C.tensorUnit X) (C.rightUnitor X))))
        (C.braid C.tensorUnit X)
      = C.comp (C.assoc C.tensorUnit C.tensorUnit X)
          (C.comp (C.tensorHom (C.id C.tensorUnit) (C.braid C.tensorUnit X))
            (C.comp (C.tensorHom (C.id C.tensorUnit) (C.rightUnitor X))
              (C.braid C.tensorUnit X))) := by
          rw [pa0]
          simp only [C.comp_assoc]
    _ = C.comp (C.assoc C.tensorUnit C.tensorUnit X)
          (C.comp (C.tensorHom (C.id C.tensorUnit) (C.braid C.tensorUnit X))
            (C.comp (C.assocInv C.tensorUnit X C.tensorUnit)
              (C.comp (C.rightUnitor (C.tensorObj C.tensorUnit X)) (C.braid C.tensorUnit X)))) := by
          rw [<- pi8 C C.tensorUnit X, <- C.comp_assoc (C.assocInv _ _ _), <- C.comp_assoc (C.assocInv _ _ _), C.assoc_inv_right, C.id_comp]
    _ = C.comp (C.assoc C.tensorUnit C.tensorUnit X)
          (C.comp (C.tensorHom (C.id C.tensorUnit) (C.braid C.tensorUnit X))
            (C.comp (C.assocInv C.tensorUnit X C.tensorUnit)
              (C.comp (C.tensorHom (C.braid C.tensorUnit X) (C.id C.tensorUnit))
                (C.rightUnitor (C.tensorObj X C.tensorUnit))))) := by
          rw [C.rightUnitor_nat (C.braid C.tensorUnit X)]
    _ = C.comp (C.assoc C.tensorUnit C.tensorUnit X)
          (C.comp (C.assocInv C.tensorUnit C.tensorUnit X)
            (C.comp (C.braid (C.tensorObj C.tensorUnit C.tensorUnit) X)
              (C.comp (C.assocInv X C.tensorUnit C.tensorUnit)
                (C.rightUnitor (C.tensorObj X C.tensorUnit))))) := by
          have hx := C.hexagon_right C.tensorUnit C.tensorUnit X
          calc
            C.comp (C.assoc C.tensorUnit C.tensorUnit X)
                (C.comp (C.tensorHom (C.id C.tensorUnit) (C.braid C.tensorUnit X))
                  (C.comp (C.assocInv C.tensorUnit X C.tensorUnit)
                    (C.comp (C.tensorHom (C.braid C.tensorUnit X) (C.id C.tensorUnit))
                      (C.rightUnitor (C.tensorObj X C.tensorUnit)))))
              = C.comp (C.assoc C.tensorUnit C.tensorUnit X)
                  (C.comp (C.comp (C.tensorHom (C.id C.tensorUnit) (C.braid C.tensorUnit X))
                    (C.comp (C.assocInv C.tensorUnit X C.tensorUnit)
                      (C.tensorHom (C.braid C.tensorUnit X) (C.id C.tensorUnit))))
                    (C.rightUnitor (C.tensorObj X C.tensorUnit))) := by
                  simp only [C.comp_assoc]
            _ = C.comp (C.assoc C.tensorUnit C.tensorUnit X)
                  (C.comp (C.assocInv C.tensorUnit C.tensorUnit X)
                    (C.comp (C.braid (C.tensorObj C.tensorUnit C.tensorUnit) X)
                      (C.comp (C.assocInv X C.tensorUnit C.tensorUnit)
                        (C.rightUnitor (C.tensorObj X C.tensorUnit))))) := by
                  rw [<- hx]; simp only [C.comp_assoc]
    _ = C.comp (C.braid (C.tensorObj C.tensorUnit C.tensorUnit) X)
          (C.tensorHom (C.id X) (C.rightUnitor C.tensorUnit)) := by
          rw [<- C.comp_assoc (C.assoc C.tensorUnit C.tensorUnit X), C.assoc_inv_left, C.id_comp]
          rw [<- pi8 C X C.tensorUnit, <- C.comp_assoc (C.assocInv _ _ _), C.assoc_inv_right, C.id_comp]
    _ = C.comp (C.braid (C.tensorObj C.tensorUnit C.tensorUnit) X)
          (C.tensorHom (C.id X) (C.leftUnitor C.tensorUnit)) := by
          rw [pc4 C]
    _ = C.comp (C.tensorHom (C.leftUnitor C.tensorUnit) (C.id X)) (C.braid C.tensorUnit X) := by
          rw [<- C.braid_nat (C.leftUnitor C.tensorUnit) (C.id X)]
    _ = C.comp (C.comp (C.assoc C.tensorUnit C.tensorUnit X)
          (C.tensorHom (C.id C.tensorUnit) (C.leftUnitor X))) (C.braid C.tensorUnit X) := by
          rw [C.triangle C.tensorUnit X, pc4 C]
private theorem pn5 (C : BraidedMonoidalCat) (X : C.Obj) :
    C.comp (C.braid X C.tensorUnit) (C.leftUnitor X) = C.rightUnitor X := by
  apply pm1 C
  apply pb4 C (C.assocInv X C.tensorUnit C.tensorUnit)
    (C.assoc X C.tensorUnit C.tensorUnit) (C.assoc_inv_left X C.tensorUnit C.tensorUnit)
  apply pb0 C (C.braid X C.tensorUnit) (C.braidInv X C.tensorUnit)
    (C.braid_inv_left X C.tensorUnit)
  calc
    C.comp (C.comp (C.assocInv X C.tensorUnit C.tensorUnit)
        (C.tensorHom (C.comp (C.braid X C.tensorUnit) (C.leftUnitor X)) (C.id C.tensorUnit)))
        (C.braid X C.tensorUnit)
      = C.comp (C.assocInv X C.tensorUnit C.tensorUnit)
          (C.comp (C.tensorHom (C.braid X C.tensorUnit) (C.id C.tensorUnit))
            (C.comp (C.tensorHom (C.leftUnitor X) (C.id C.tensorUnit))
              (C.braid X C.tensorUnit))) := by
          rw [pa1]
          simp only [C.comp_assoc]
    _ = C.comp (C.assocInv X C.tensorUnit C.tensorUnit)
          (C.comp (C.tensorHom (C.braid X C.tensorUnit) (C.id C.tensorUnit))
            (C.comp (C.assoc C.tensorUnit X C.tensorUnit)
              (C.comp (C.leftUnitor (C.tensorObj X C.tensorUnit)) (C.braid X C.tensorUnit)))) := by
          rw [<- pd2 C X C.tensorUnit, C.comp_assoc]
    _ = C.comp (C.assocInv X C.tensorUnit C.tensorUnit)
          (C.comp (C.tensorHom (C.braid X C.tensorUnit) (C.id C.tensorUnit))
            (C.comp (C.assoc C.tensorUnit X C.tensorUnit)
              (C.comp (C.tensorHom (C.id C.tensorUnit) (C.braid X C.tensorUnit))
                (C.leftUnitor (C.tensorObj C.tensorUnit X))))) := by
          rw [C.leftUnitor_nat (C.braid X C.tensorUnit)]
    _ = C.comp (C.assocInv X C.tensorUnit C.tensorUnit)
          (C.comp (C.assoc X C.tensorUnit C.tensorUnit)
            (C.comp (C.braid X (C.tensorObj C.tensorUnit C.tensorUnit))
              (C.comp (C.assoc C.tensorUnit C.tensorUnit X)
                (C.leftUnitor (C.tensorObj C.tensorUnit X))))) := by
          have hx := C.hexagon_left X C.tensorUnit C.tensorUnit
          calc
            C.comp (C.assocInv X C.tensorUnit C.tensorUnit)
                (C.comp (C.tensorHom (C.braid X C.tensorUnit) (C.id C.tensorUnit))
                  (C.comp (C.assoc C.tensorUnit X C.tensorUnit)
                    (C.comp (C.tensorHom (C.id C.tensorUnit) (C.braid X C.tensorUnit))
                      (C.leftUnitor (C.tensorObj C.tensorUnit X)))))
              = C.comp (C.assocInv X C.tensorUnit C.tensorUnit)
                  (C.comp (C.comp (C.tensorHom (C.braid X C.tensorUnit) (C.id C.tensorUnit))
                    (C.comp (C.assoc C.tensorUnit X C.tensorUnit)
                      (C.tensorHom (C.id C.tensorUnit) (C.braid X C.tensorUnit))))
                    (C.leftUnitor (C.tensorObj C.tensorUnit X))) := by
                  simp only [C.comp_assoc]
            _ = C.comp (C.assocInv X C.tensorUnit C.tensorUnit)
                  (C.comp (C.assoc X C.tensorUnit C.tensorUnit)
                    (C.comp (C.braid X (C.tensorObj C.tensorUnit C.tensorUnit))
                      (C.comp (C.assoc C.tensorUnit C.tensorUnit X)
                        (C.leftUnitor (C.tensorObj C.tensorUnit X))))) := by
                  rw [<- hx]; simp only [C.comp_assoc]
    _ = C.comp (C.braid X (C.tensorObj C.tensorUnit C.tensorUnit))
          (C.tensorHom (C.leftUnitor C.tensorUnit) (C.id X)) := by
          rw [<- C.comp_assoc (C.assocInv X C.tensorUnit C.tensorUnit), C.assoc_inv_right, C.id_comp]
          rw [pd2 C C.tensorUnit X]
    _ = C.comp (C.tensorHom (C.id X) (C.leftUnitor C.tensorUnit)) (C.braid X C.tensorUnit) := by
          rw [<- C.braid_nat (C.id X) (C.leftUnitor C.tensorUnit)]
    _ = C.comp (C.comp (C.assocInv X C.tensorUnit C.tensorUnit)
          (C.tensorHom (C.rightUnitor X) (C.id C.tensorUnit))) (C.braid X C.tensorUnit) := by
          rw [<- C.triangle X C.tensorUnit, <- C.comp_assoc (C.assocInv _ _ _), C.assoc_inv_right, C.id_comp]
private def pc3 (C : BraidedMonoidalCat) (A B A' B' : C.Obj) :
    C.Hom (C.tensorObj (C.tensorObj A B) (C.tensorObj A' B'))
          (C.tensorObj (C.tensorObj A A') (C.tensorObj B B')) :=
  C.comp (C.assoc A B (C.tensorObj A' B'))
    (C.comp (C.tensorHom (C.id A) (C.assocInv B A' B'))
      (C.comp (C.tensorHom (C.id A) (C.tensorHom (C.braid B A') (C.id B')))
        (C.comp (C.tensorHom (C.id A) (C.assoc A' B B'))
          (C.assocInv A A' (C.tensorObj B B')))))
private theorem pn3 (C : BraidedMonoidalCat)
    {A₁ A₂ B₁ B₂ A₁' A₂' B₁' B₂' : C.Obj}
    (f : C.Hom A₁ A₂) (g : C.Hom B₁ B₂) (f' : C.Hom A₁' A₂') (g' : C.Hom B₁' B₂') :
    C.comp (C.tensorHom (C.tensorHom f g) (C.tensorHom f' g')) (pc3 C A₂ B₂ A₂' B₂') =
    C.comp (pc3 C A₁ B₁ A₁' B₁') (C.tensorHom (C.tensorHom f f') (C.tensorHom g g')) := by
  dsimp [pc3]
  calc
    C.comp (C.tensorHom (C.tensorHom f g) (C.tensorHom f' g'))
        (C.comp (C.assoc A₂ B₂ (C.tensorObj A₂' B₂'))
          (C.comp (C.tensorHom (C.id A₂) (C.assocInv B₂ A₂' B₂'))
            (C.comp (C.tensorHom (C.id A₂) (C.tensorHom (C.braid B₂ A₂') (C.id B₂')))
              (C.comp (C.tensorHom (C.id A₂) (C.assoc A₂' B₂ B₂'))
                (C.assocInv A₂ A₂' (C.tensorObj B₂ B₂'))))))
      = C.comp (C.assoc A₁ B₁ (C.tensorObj A₁' B₁'))
          (C.comp (C.tensorHom f (C.tensorHom g (C.tensorHom f' g')))
            (C.comp (C.tensorHom (C.id A₂) (C.assocInv B₂ A₂' B₂'))
              (C.comp (C.tensorHom (C.id A₂) (C.tensorHom (C.braid B₂ A₂') (C.id B₂')))
                (C.comp (C.tensorHom (C.id A₂) (C.assoc A₂' B₂ B₂'))
                  (C.assocInv A₂ A₂' (C.tensorObj B₂ B₂')))))) := by
          rw [<- C.comp_assoc, C.assoc_nat f g (C.tensorHom f' g')]
          simp only [C.comp_assoc]
    _ = C.comp (C.assoc A₁ B₁ (C.tensorObj A₁' B₁'))
          (C.comp (C.tensorHom (C.id A₁) (C.assocInv B₁ A₁' B₁'))
            (C.comp (C.tensorHom (C.id A₁) (C.tensorHom (C.braid B₁ A₁') (C.id B₁')))
              (C.comp (C.tensorHom (C.id A₁) (C.assoc A₁' B₁ B₁'))
                (C.comp (C.tensorHom f (C.tensorHom f' (C.tensorHom g g')))
                  (C.assocInv A₂ A₂' (C.tensorObj B₂ B₂')))))) := by
          have h1 : C.comp (C.tensorHom f (C.tensorHom g (C.tensorHom f' g')))
              (C.tensorHom (C.id A₂) (C.assocInv B₂ A₂' B₂')) =
              C.comp (C.tensorHom (C.id A₁) (C.assocInv B₁ A₁' B₁'))
                (C.tensorHom f (C.tensorHom (C.tensorHom g f') g')) := by
            rw [<- C.tensor_comp, <- C.tensor_comp, C.comp_id, C.id_comp, pd6]
          have h2 : C.comp (C.tensorHom f (C.tensorHom (C.tensorHom g f') g'))
              (C.tensorHom (C.id A₂) (C.tensorHom (C.braid B₂ A₂') (C.id B₂'))) =
              C.comp (C.tensorHom (C.id A₁) (C.tensorHom (C.braid B₁ A₁') (C.id B₁')))
                (C.tensorHom f (C.tensorHom (C.tensorHom f' g) g')) := by
            rw [<- C.tensor_comp, C.comp_id, <- C.tensor_comp (C.id A₁) f, C.id_comp]
            congr 1
            rw [<- C.tensor_comp, C.comp_id, <- C.tensor_comp (C.braid B₁ A₁'), C.id_comp, C.braid_nat]
          have h3 : C.comp (C.tensorHom f (C.tensorHom (C.tensorHom f' g) g'))
              (C.tensorHom (C.id A₂) (C.assoc A₂' B₂ B₂')) =
              C.comp (C.tensorHom (C.id A₁) (C.assoc A₁' B₁ B₁'))
                (C.tensorHom f (C.tensorHom f' (C.tensorHom g g'))) := by
            rw [<- C.tensor_comp, <- C.tensor_comp, C.comp_id, C.id_comp, C.assoc_nat]
          rw [<- C.comp_assoc (C.tensorHom f _), h1, C.comp_assoc, <- C.comp_assoc (C.tensorHom f _), h2, C.comp_assoc, <- C.comp_assoc (C.tensorHom f _), h3, C.comp_assoc]
    _ = C.comp (C.assoc A₁ B₁ (C.tensorObj A₁' B₁'))
          (C.comp (C.tensorHom (C.id A₁) (C.assocInv B₁ A₁' B₁'))
            (C.comp (C.tensorHom (C.id A₁) (C.tensorHom (C.braid B₁ A₁') (C.id B₁')))
              (C.comp (C.tensorHom (C.id A₁) (C.assoc A₁' B₁ B₁'))
                (C.comp (C.assocInv A₁ A₁' (C.tensorObj B₁ B₁'))
                  (C.tensorHom (C.tensorHom f f') (C.tensorHom g g')))))) := by
          rw [pd6 C f f' (C.tensorHom g g')]
    _ = C.comp
          (C.comp (C.assoc A₁ B₁ (C.tensorObj A₁' B₁'))
            (C.comp (C.tensorHom (C.id A₁) (C.assocInv B₁ A₁' B₁'))
              (C.comp (C.tensorHom (C.id A₁) (C.tensorHom (C.braid B₁ A₁') (C.id B₁')))
                (C.comp (C.tensorHom (C.id A₁) (C.assoc A₁' B₁ B₁'))
                  (C.assocInv A₁ A₁' (C.tensorObj B₁ B₁'))))))
          (C.tensorHom (C.tensorHom f f') (C.tensorHom g g')) := by
          simp only [C.comp_assoc]
private theorem px8 {E C : BraidedMonoidalCat} (F : BraidedFunctor E C)
    (A : AlgData E) (hA : IsAlg E A) : IsAlg C (mapAlgData F A) where
  mul_assoc := by
    dsimp [mapAlgData]
    calc
      C.comp (C.tensorHom (C.comp (F.mu A.obj A.obj) (F.map A.mul)) (C.id (F.obj A.obj)))
          (C.comp (F.mu A.obj A.obj) (F.map A.mul))
        = C.comp (C.tensorHom (F.mu A.obj A.obj) (C.id (F.obj A.obj)))
            (C.comp (C.tensorHom (F.map A.mul) (F.map (E.id A.obj)))
              (C.comp (F.mu A.obj A.obj) (F.map A.mul))) := by
            rw [pa1, F.map_id, C.comp_assoc]
      _ = C.comp (C.tensorHom (F.mu A.obj A.obj) (C.id (F.obj A.obj)))
            (C.comp (F.mu (E.tensorObj A.obj A.obj) A.obj)
              (F.map (E.comp (E.tensorHom A.mul (E.id A.obj)) A.mul))) := by
            rw [<- C.comp_assoc (C.tensorHom (F.map A.mul) _), F.mu_nat, C.comp_assoc, <- F.map_comp]
      _ = C.comp (C.tensorHom (F.mu A.obj A.obj) (C.id (F.obj A.obj)))
            (C.comp (F.mu (E.tensorObj A.obj A.obj) A.obj)
              (C.comp (F.map (E.assoc A.obj A.obj A.obj))
                (C.comp (F.map (E.tensorHom (E.id A.obj) A.mul)) (F.map A.mul)))) := by
            rw [hA.mul_assoc, F.map_comp, F.map_comp]
      _ = C.comp (C.assoc (F.obj A.obj) (F.obj A.obj) (F.obj A.obj))
            (C.comp (C.tensorHom (C.id (F.obj A.obj)) (F.mu A.obj A.obj))
              (C.comp (F.mu A.obj (E.tensorObj A.obj A.obj))
                (C.comp (F.map (E.tensorHom (E.id A.obj) A.mul)) (F.map A.mul)))) := by
            have ha := F.map_assoc A.obj A.obj A.obj
            have h1 : C.comp (C.comp (C.tensorHom (F.mu A.obj A.obj) (C.id (F.obj A.obj)))
                (C.comp (F.mu (E.tensorObj A.obj A.obj) A.obj) (F.map (E.assoc A.obj A.obj A.obj))))
                (C.comp (F.map (E.tensorHom (E.id A.obj) A.mul)) (F.map A.mul)) =
                C.comp (C.comp (C.assoc (F.obj A.obj) (F.obj A.obj) (F.obj A.obj))
                  (C.comp (C.tensorHom (C.id (F.obj A.obj)) (F.mu A.obj A.obj))
                    (F.mu A.obj (E.tensorObj A.obj A.obj))))
                  (C.comp (F.map (E.tensorHom (E.id A.obj) A.mul)) (F.map A.mul)) := by
              rw [ha]
            simpa only [C.comp_assoc] using h1
      _ = C.comp (C.assoc (F.obj A.obj) (F.obj A.obj) (F.obj A.obj))
            (C.comp (C.tensorHom (C.id (F.obj A.obj)) (C.comp (F.mu A.obj A.obj) (F.map A.mul)))
              (C.comp (F.mu A.obj A.obj) (F.map A.mul))) := by
            rw [<- C.comp_assoc (F.mu A.obj (E.tensorObj A.obj A.obj)), <- F.mu_nat (E.id A.obj) A.mul, F.map_id, pa0]
            simp only [C.comp_assoc]
  unit_left := by
    dsimp [mapAlgData]
    calc
      C.comp (C.tensorHom (C.comp F.eps (F.map A.unit)) (C.id (F.obj A.obj)))
          (C.comp (F.mu A.obj A.obj) (F.map A.mul))
        = C.comp (C.tensorHom F.eps (C.id (F.obj A.obj)))
            (C.comp (C.tensorHom (F.map A.unit) (F.map (E.id A.obj)))
              (C.comp (F.mu A.obj A.obj) (F.map A.mul))) := by
            rw [pa1, F.map_id, C.comp_assoc]
      _ = C.comp (C.tensorHom F.eps (C.id (F.obj A.obj)))
            (C.comp (F.mu E.tensorUnit A.obj) (F.map (E.comp (E.tensorHom A.unit (E.id A.obj)) A.mul))) := by
            rw [<- C.comp_assoc (C.tensorHom (F.map A.unit) _), F.mu_nat, C.comp_assoc, <- F.map_comp]
      _ = C.leftUnitor (F.obj A.obj) := by
            rw [hA.unit_left, F.map_leftUnitor A.obj]
  unit_right := by
    dsimp [mapAlgData]
    calc
      C.comp (C.tensorHom (C.id (F.obj A.obj)) (C.comp F.eps (F.map A.unit)))
          (C.comp (F.mu A.obj A.obj) (F.map A.mul))
        = C.comp (C.tensorHom (C.id (F.obj A.obj)) F.eps)
            (C.comp (C.tensorHom (F.map (E.id A.obj)) (F.map A.unit))
              (C.comp (F.mu A.obj A.obj) (F.map A.mul))) := by
            rw [pa0, F.map_id, C.comp_assoc]
      _ = C.comp (C.tensorHom (C.id (F.obj A.obj)) F.eps)
            (C.comp (F.mu A.obj E.tensorUnit) (F.map (E.comp (E.tensorHom (E.id A.obj) A.unit) A.mul))) := by
            rw [<- C.comp_assoc (C.tensorHom (F.map (E.id A.obj)) _), F.mu_nat, C.comp_assoc, <- F.map_comp]
      _ = C.rightUnitor (F.obj A.obj) := by
            rw [hA.unit_right, F.map_rightUnitor A.obj]
private theorem pr9 (C : BraidedMonoidalCat) (W X Y Z : C.Obj) :
    C.comp (C.assoc (C.tensorObj W X) Y Z)
      (C.comp (C.assoc W X (C.tensorObj Y Z)) (C.tensorHom (C.id W) (C.assocInv X Y Z))) =
    C.comp (C.tensorHom (C.assoc W X Y) (C.id Z)) (C.assoc W (C.tensorObj X Y) Z) := by
  rw [<- C.comp_assoc, <- C.pentagon W X Y Z, C.comp_assoc, C.comp_assoc, <- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id, C.comp_id]
private theorem pw0 (C : BraidedMonoidalCat) (W X Y Z : C.Obj) :
    C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
      (C.comp (C.assoc (C.tensorObj W X) Y Z) (C.assoc W X (C.tensorObj Y Z))) =
    C.comp (C.assoc W (C.tensorObj X Y) Z) (C.tensorHom (C.id W) (C.assoc X Y Z)) := by
  rw [<- C.pentagon W X Y Z, <- C.comp_assoc, <- C.tensor_comp, C.assoc_inv_right, C.id_comp, C.tensor_id, C.id_comp]
private theorem pj2 (C : BraidedMonoidalCat) (W X Y Z : C.Obj) :
    C.comp (C.assoc W (C.tensorObj X Y) Z)
      (C.comp (C.tensorHom (C.id W) (C.assoc X Y Z)) (C.assocInv W X (C.tensorObj Y Z))) =
    C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z)) (C.assoc (C.tensorObj W X) Y Z) := by
  apply pb0 C (C.assoc W X (C.tensorObj Y Z)) (C.assocInv W X (C.tensorObj Y Z))
    (C.assoc_inv_left W X (C.tensorObj Y Z))
  rw [C.comp_assoc, C.comp_assoc, C.assoc_inv_right, C.comp_id, C.comp_assoc, pw0 C W X Y Z]
private theorem py3 (C : BraidedMonoidalCat) (X Y Z : C.Obj) :
    C.comp (C.braid X (C.tensorObj Y Z)) (C.assoc Y Z X) =
    C.comp (C.assocInv X Y Z)
      (C.comp (C.tensorHom (C.braid X Y) (C.id Z))
        (C.comp (C.assoc Y X Z) (C.tensorHom (C.id Y) (C.braid X Z)))) := by
  apply pb4 C (C.assoc X Y Z) (C.assocInv X Y Z) (C.assoc_inv_right X Y Z)
  rw [<- C.comp_assoc (C.assoc X Y Z) (C.assocInv X Y Z), C.assoc_inv_left, C.id_comp, C.hexagon_left X Y Z]
private theorem px0 (C : BraidedMonoidalCat) (X Y Z : C.Obj) :
    C.comp (C.braid (C.tensorObj X Y) Z) (C.assocInv Z X Y) =
    C.comp (C.assoc X Y Z)
      (C.comp (C.tensorHom (C.id X) (C.braid Y Z))
        (C.comp (C.assocInv X Z Y) (C.tensorHom (C.braid X Z) (C.id Y)))) := by
  apply pb4 C (C.assocInv X Y Z) (C.assoc X Y Z) (C.assoc_inv_left X Y Z)
  rw [<- C.comp_assoc (C.assocInv X Y Z) (C.assoc X Y Z), C.assoc_inv_right, C.id_comp, C.hexagon_right X Y Z]
private theorem ph9 (C : BraidedMonoidalCat) (A B : AlgData C) :
    (algTensorData C A B).mul =
    C.comp (pc3 C A.obj B.obj A.obj B.obj) (C.tensorHom A.mul B.mul) := by
  dsimp [algTensorData, pc3]
  simp only [C.comp_assoc]
private theorem pv6 (C : BraidedMonoidalCat) (A B : AlgData C)
    (hA : IsAlg C A) (hB : IsAlg C B) :
    C.comp (C.tensorHom (algTensorData C A B).unit (C.id (algTensorData C A B).obj))
      (algTensorData C A B).mul = C.leftUnitor (algTensorData C A B).obj := by
  rw [ph9]
  dsimp [algTensorData]
  have h1 :
      C.comp (C.tensorHom (C.comp (C.leftUnitorInv C.tensorUnit) (C.tensorHom A.unit B.unit))
        (C.id (C.tensorObj A.obj B.obj)))
        (C.comp (pc3 C A.obj B.obj A.obj B.obj) (C.tensorHom A.mul B.mul)) =
      C.comp (C.tensorHom (C.leftUnitorInv C.tensorUnit) (C.id (C.tensorObj A.obj B.obj)))
        (C.comp (pc3 C C.tensorUnit C.tensorUnit A.obj B.obj)
          (C.tensorHom (C.leftUnitor A.obj) (C.leftUnitor B.obj))) := by
    rw [pa1, C.comp_assoc]
    have hn := pn3 C A.unit B.unit (C.id A.obj) (C.id B.obj)
    rw [C.tensor_id] at hn
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom A.unit B.unit) _), hn, C.comp_assoc, <- C.tensor_comp, hA.unit_left, hB.unit_left]
  rw [h1]
  dsimp [pc3]
  calc
    C.comp (C.tensorHom (C.leftUnitorInv C.tensorUnit) (C.id (C.tensorObj A.obj B.obj)))
        (C.comp
          (C.comp (C.assoc C.tensorUnit C.tensorUnit (C.tensorObj A.obj B.obj))
            (C.comp (C.tensorHom (C.id C.tensorUnit) (C.assocInv C.tensorUnit A.obj B.obj))
              (C.comp (C.tensorHom (C.id C.tensorUnit) (C.tensorHom (C.braid C.tensorUnit A.obj) (C.id B.obj)))
                (C.comp (C.tensorHom (C.id C.tensorUnit) (C.assoc A.obj C.tensorUnit B.obj))
                  (C.assocInv C.tensorUnit A.obj (C.tensorObj C.tensorUnit B.obj))))))
          (C.tensorHom (C.leftUnitor A.obj) (C.leftUnitor B.obj)))
      = C.comp (C.tensorHom (C.leftUnitorInv C.tensorUnit) (C.id (C.tensorObj A.obj B.obj)))
          (C.comp (C.assoc C.tensorUnit C.tensorUnit (C.tensorObj A.obj B.obj))
            (C.comp (C.tensorHom (C.id C.tensorUnit) (C.assocInv C.tensorUnit A.obj B.obj))
              (C.comp (C.tensorHom (C.id C.tensorUnit) (C.tensorHom (C.braid C.tensorUnit A.obj) (C.id B.obj)))
                (C.comp (C.tensorHom (C.id C.tensorUnit) (C.assoc A.obj C.tensorUnit B.obj))
                  (C.comp (C.tensorHom (C.id C.tensorUnit) (C.tensorHom (C.id A.obj) (C.leftUnitor B.obj)))
                    (C.comp (C.assocInv C.tensorUnit A.obj B.obj)
                      (C.tensorHom (C.leftUnitor A.obj) (C.id B.obj)))))))) := by
          simp only [C.comp_assoc]
          have haux :
              C.comp (C.assocInv C.tensorUnit A.obj (C.tensorObj C.tensorUnit B.obj))
                (C.tensorHom (C.leftUnitor A.obj) (C.leftUnitor B.obj)) =
              C.comp (C.tensorHom (C.id C.tensorUnit) (C.tensorHom (C.id A.obj) (C.leftUnitor B.obj)))
                (C.comp (C.assocInv C.tensorUnit A.obj B.obj)
                  (C.tensorHom (C.leftUnitor A.obj) (C.id B.obj))) := by
            rw [<- C.comp_assoc, pd6 C (C.id C.tensorUnit) (C.id A.obj) (C.leftUnitor B.obj), C.comp_assoc, <- C.tensor_comp, C.tensor_id, C.id_comp, C.comp_id]
          rw [haux]
    _ = C.comp (C.tensorHom (C.leftUnitorInv C.tensorUnit) (C.id (C.tensorObj A.obj B.obj)))
          (C.comp (C.assoc C.tensorUnit C.tensorUnit (C.tensorObj A.obj B.obj))
            (C.comp (C.tensorHom (C.id C.tensorUnit) (C.assocInv C.tensorUnit A.obj B.obj))
              (C.comp (C.tensorHom (C.id C.tensorUnit) (C.tensorHom (C.leftUnitor A.obj) (C.id B.obj)))
                (C.leftUnitor (C.tensorObj A.obj B.obj))))) := by
          rw [<- C.comp_assoc (C.tensorHom (C.id C.tensorUnit) (C.assoc A.obj C.tensorUnit B.obj)), <- pa0, C.triangle A.obj B.obj]
          rw [<- C.comp_assoc (C.tensorHom (C.id C.tensorUnit) (C.tensorHom (C.braid C.tensorUnit A.obj) (C.id B.obj))), <- pa0, <- C.tensor_comp, C.id_comp, po1 C A.obj]
          rw [<- pd2 C A.obj B.obj, <- C.comp_assoc (C.assocInv _ _ _), C.assoc_inv_right, C.id_comp]
    _ = C.comp (C.tensorHom (C.leftUnitorInv C.tensorUnit) (C.id (C.tensorObj A.obj B.obj)))
          (C.comp (C.assoc C.tensorUnit C.tensorUnit (C.tensorObj A.obj B.obj))
            (C.comp (C.tensorHom (C.id C.tensorUnit) (C.leftUnitor (C.tensorObj A.obj B.obj)))
              (C.leftUnitor (C.tensorObj A.obj B.obj)))) := by
          rw [<- C.comp_assoc (C.tensorHom (C.id C.tensorUnit) (C.assocInv C.tensorUnit A.obj B.obj)), <- pa0, <- pd2 C A.obj B.obj, <- C.comp_assoc (C.assocInv C.tensorUnit A.obj B.obj), C.assoc_inv_right, C.id_comp]
    _ = C.leftUnitor (C.tensorObj A.obj B.obj) := by
          rw [<- C.comp_assoc (C.assoc C.tensorUnit C.tensorUnit (C.tensorObj A.obj B.obj)), C.triangle C.tensorUnit (C.tensorObj A.obj B.obj), <- pc4 C, <- C.comp_assoc, <- C.tensor_comp, C.leftUnitor_inv_right, C.id_comp,
            C.tensor_id, C.id_comp]
private theorem pu4 (C : BraidedMonoidalCat) (A B : AlgData C)
    (hA : IsAlg C A) (hB : IsAlg C B) :
    C.comp (C.tensorHom (C.id (algTensorData C A B).obj) (algTensorData C A B).unit)
      (algTensorData C A B).mul = C.rightUnitor (algTensorData C A B).obj := by
  rw [ph9]
  dsimp [algTensorData]
  have h1 :
      C.comp (C.tensorHom (C.id (C.tensorObj A.obj B.obj))
        (C.comp (C.leftUnitorInv C.tensorUnit) (C.tensorHom A.unit B.unit)))
        (C.comp (pc3 C A.obj B.obj A.obj B.obj) (C.tensorHom A.mul B.mul)) =
      C.comp (C.tensorHom (C.id (C.tensorObj A.obj B.obj)) (C.leftUnitorInv C.tensorUnit))
        (C.comp (pc3 C A.obj B.obj C.tensorUnit C.tensorUnit)
          (C.tensorHom (C.rightUnitor A.obj) (C.rightUnitor B.obj))) := by
    rw [pa0, C.comp_assoc]
    have hn := pn3 C (C.id A.obj) (C.id B.obj) A.unit B.unit
    rw [C.tensor_id] at hn
    rw [<- C.comp_assoc (C.tensorHom _ (C.tensorHom A.unit B.unit)), hn, C.comp_assoc, <- C.tensor_comp, hA.unit_right, hB.unit_right]
  rw [h1]
  dsimp [pc3]
  calc
    C.comp (C.tensorHom (C.id (C.tensorObj A.obj B.obj)) (C.leftUnitorInv C.tensorUnit))
        (C.comp
          (C.comp (C.assoc A.obj B.obj (C.tensorObj C.tensorUnit C.tensorUnit))
            (C.comp (C.tensorHom (C.id A.obj) (C.assocInv B.obj C.tensorUnit C.tensorUnit))
              (C.comp (C.tensorHom (C.id A.obj) (C.tensorHom (C.braid B.obj C.tensorUnit) (C.id C.tensorUnit)))
                (C.comp (C.tensorHom (C.id A.obj) (C.assoc C.tensorUnit B.obj C.tensorUnit))
                  (C.assocInv A.obj C.tensorUnit (C.tensorObj B.obj C.tensorUnit))))))
          (C.tensorHom (C.rightUnitor A.obj) (C.rightUnitor B.obj)))
      = C.comp (C.tensorHom (C.id (C.tensorObj A.obj B.obj)) (C.leftUnitorInv C.tensorUnit))
          (C.comp (C.assoc A.obj B.obj (C.tensorObj C.tensorUnit C.tensorUnit))
            (C.comp (C.tensorHom (C.id A.obj) (C.assocInv B.obj C.tensorUnit C.tensorUnit))
              (C.comp (C.tensorHom (C.id A.obj) (C.tensorHom (C.braid B.obj C.tensorUnit) (C.id C.tensorUnit)))
                (C.comp (C.tensorHom (C.id A.obj) (C.tensorHom (C.leftUnitor B.obj) (C.id C.tensorUnit)))
                  (C.comp (C.tensorHom (C.id A.obj) (C.rightUnitor B.obj))
                    (C.id (C.tensorObj A.obj B.obj))))))) := by
          simp only [C.comp_assoc, C.comp_id]
          have haux :
              C.comp (C.tensorHom (C.id A.obj) (C.assoc C.tensorUnit B.obj C.tensorUnit))
                (C.comp (C.assocInv A.obj C.tensorUnit (C.tensorObj B.obj C.tensorUnit))
                  (C.tensorHom (C.rightUnitor A.obj) (C.rightUnitor B.obj))) =
              C.comp (C.tensorHom (C.id A.obj) (C.tensorHom (C.leftUnitor B.obj) (C.id C.tensorUnit)))
                (C.tensorHom (C.id A.obj) (C.rightUnitor B.obj)) := by
            calc
              C.comp (C.tensorHom (C.id A.obj) (C.assoc C.tensorUnit B.obj C.tensorUnit))
                  (C.comp (C.assocInv A.obj C.tensorUnit (C.tensorObj B.obj C.tensorUnit))
                    (C.tensorHom (C.rightUnitor A.obj) (C.rightUnitor B.obj)))
                = C.comp (C.tensorHom (C.id A.obj) (C.assoc C.tensorUnit B.obj C.tensorUnit))
                    (C.comp (C.tensorHom (C.id A.obj) (C.tensorHom (C.id C.tensorUnit) (C.rightUnitor B.obj)))
                      (C.comp (C.assocInv A.obj C.tensorUnit B.obj)
                        (C.tensorHom (C.rightUnitor A.obj) (C.id B.obj)))) := by
                    rw [<- C.comp_assoc (C.tensorHom (C.id A.obj) (C.tensorHom (C.id C.tensorUnit) (C.rightUnitor B.obj))), pd6 C (C.id A.obj) (C.id C.tensorUnit) (C.rightUnitor B.obj),
                      C.comp_assoc, <- C.tensor_comp, C.tensor_id, C.id_comp, C.comp_id]
              _ = C.comp (C.tensorHom (C.id A.obj) (C.assoc C.tensorUnit B.obj C.tensorUnit))
                    (C.comp (C.tensorHom (C.id A.obj) (C.tensorHom (C.id C.tensorUnit) (C.rightUnitor B.obj)))
                      (C.tensorHom (C.id A.obj) (C.leftUnitor B.obj))) := by
                    rw [<- C.triangle A.obj B.obj, <- C.comp_assoc (C.assocInv A.obj C.tensorUnit B.obj), C.assoc_inv_right, C.id_comp]
              _ = C.tensorHom (C.id A.obj)
                    (C.comp (C.assoc C.tensorUnit B.obj C.tensorUnit)
                      (C.comp (C.tensorHom (C.id C.tensorUnit) (C.rightUnitor B.obj)) (C.leftUnitor B.obj))) := by
                    simp only [<- C.tensor_comp, C.id_comp]
              _ = C.tensorHom (C.id A.obj)
                    (C.comp (C.tensorHom (C.leftUnitor B.obj) (C.id C.tensorUnit)) (C.rightUnitor B.obj)) := by
                    rw [C.leftUnitor_nat (C.rightUnitor B.obj), <- C.comp_assoc, pd2 C B.obj C.tensorUnit]
              _ = C.comp (C.tensorHom (C.id A.obj) (C.tensorHom (C.leftUnitor B.obj) (C.id C.tensorUnit)))
                    (C.tensorHom (C.id A.obj) (C.rightUnitor B.obj)) := by
                    rw [pa0]
          rw [haux]
    _ = C.comp (C.tensorHom (C.id (C.tensorObj A.obj B.obj)) (C.leftUnitorInv C.tensorUnit))
          (C.comp (C.assoc A.obj B.obj (C.tensorObj C.tensorUnit C.tensorUnit))
            (C.comp (C.tensorHom (C.id A.obj) (C.tensorHom (C.id B.obj) (C.leftUnitor C.tensorUnit)))
              (C.tensorHom (C.id A.obj) (C.rightUnitor B.obj)))) := by
          rw [C.comp_id]
          rw [<- C.comp_assoc (C.tensorHom (C.id A.obj) (C.tensorHom (C.braid B.obj C.tensorUnit) (C.id C.tensorUnit))), <- pa0, <- pa1, pn5 C B.obj]
          rw [<- C.comp_assoc (C.tensorHom (C.id A.obj) (C.assocInv B.obj C.tensorUnit C.tensorUnit)), <- pa0, <- C.triangle B.obj C.tensorUnit, <- C.comp_assoc (C.assocInv B.obj C.tensorUnit C.tensorUnit), C.assoc_inv_right, C.id_comp]
    _ = C.rightUnitor (C.tensorObj A.obj B.obj) := by
          have ha := C.assoc_nat (C.id A.obj) (C.id B.obj) (C.leftUnitor C.tensorUnit)
          rw [C.tensor_id] at ha
          rw [<- C.comp_assoc (C.assoc A.obj B.obj _), <- ha, <- C.comp_assoc (C.tensorHom (C.id (C.tensorObj A.obj B.obj)) (C.leftUnitorInv C.tensorUnit)),
            <- C.comp_assoc (C.tensorHom (C.id (C.tensorObj A.obj B.obj)) (C.leftUnitorInv C.tensorUnit)), <- C.tensor_comp, C.id_comp, C.leftUnitor_inv_right, C.tensor_id, C.id_comp, pi8 C A.obj B.obj]
private def ph7 (C : BraidedMonoidalCat) (X Y Z : C.Obj) :
    C.Hom (C.tensorObj X (C.tensorObj Y Z)) (C.tensorObj Y (C.tensorObj X Z)) :=
  C.comp (C.assocInv X Y Z) (C.comp (C.tensorHom (C.braid X Y) (C.id Z)) (C.assoc Y X Z))
private theorem pi6 (C : BraidedMonoidalCat) (A B A' B' : C.Obj) :
    pc3 C A B A' B' =
    C.comp (C.assoc A B (C.tensorObj A' B'))
      (C.comp (C.tensorHom (C.id A) (ph7 C B A' B'))
        (C.assocInv A A' (C.tensorObj B B'))) := by
  dsimp [pc3, ph7]
  rw [pa0, pa0]
  simp only [C.comp_assoc]
private theorem pA6 (C : BraidedMonoidalCat) {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (f : C.Hom X₁ X₂) (g : C.Hom Y₁ Y₂) (h : C.Hom Z₁ Z₂) :
    C.comp (C.tensorHom f (C.tensorHom g h)) (ph7 C X₂ Y₂ Z₂) =
    C.comp (ph7 C X₁ Y₁ Z₁) (C.tensorHom g (C.tensorHom f h)) := by
  dsimp [ph7]
  rw [<- C.comp_assoc, pd6 C f g h, C.comp_assoc]
  rw [<- C.comp_assoc (C.tensorHom (C.tensorHom f g) h), <- C.tensor_comp, C.braid_nat f g, C.comp_id, <- C.id_comp h, C.tensor_comp (C.braid X₁ Y₁) (C.tensorHom g f) (C.id Z₁) h]
  rw [C.comp_assoc, C.assoc_nat g f h, C.id_comp]
  simp only [C.comp_assoc]
private theorem pr1 (C : BraidedMonoidalCat) (X Y Z W : C.Obj) :
    C.comp (C.tensorHom (C.id X) (C.assoc Y Z W))
      (C.comp (ph7 C X Y (C.tensorObj Z W)) (C.tensorHom (C.id Y) (ph7 C X Z W))) =
    C.comp (ph7 C X (C.tensorObj Y Z) W) (C.assoc Y Z (C.tensorObj X W)) := by
  apply pb4 C (C.assoc X (C.tensorObj Y Z) W) (C.assocInv X (C.tensorObj Y Z) W)
    (C.assoc_inv_right X (C.tensorObj Y Z) W)
  dsimp [ph7]
  calc
    C.comp (C.assoc X (C.tensorObj Y Z) W)
        (C.comp (C.tensorHom (C.id X) (C.assoc Y Z W))
          (C.comp (C.comp (C.assocInv X Y (C.tensorObj Z W))
              (C.comp (C.tensorHom (C.braid X Y) (C.id (C.tensorObj Z W))) (C.assoc Y X (C.tensorObj Z W))))
            (C.tensorHom (C.id Y)
              (C.comp (C.assocInv X Z W) (C.comp (C.tensorHom (C.braid X Z) (C.id W)) (C.assoc Z X W))))))
      = C.comp (C.tensorHom (C.assocInv X Y Z) (C.id W))
          (C.comp (C.assoc (C.tensorObj X Y) Z W)
            (C.comp (C.tensorHom (C.braid X Y) (C.id (C.tensorObj Z W)))
              (C.comp (C.assoc Y X (C.tensorObj Z W))
                (C.comp (C.tensorHom (C.id Y) (C.assocInv X Z W))
                  (C.comp (C.tensorHom (C.id Y) (C.tensorHom (C.braid X Z) (C.id W)))
                    (C.tensorHom (C.id Y) (C.assoc Z X W))))))) := by
          rw [pa0, pa0]
          simp only [<- C.comp_assoc]
          rw [C.comp_assoc (C.assoc X (C.tensorObj Y Z) W), pj2 C X Y Z W]
    _ = C.comp (C.tensorHom (C.assocInv X Y Z) (C.id W))
          (C.comp (C.tensorHom (C.tensorHom (C.braid X Y) (C.id Z)) (C.id W))
            (C.comp (C.tensorHom (C.assoc Y X Z) (C.id W))
              (C.comp (C.assoc Y (C.tensorObj X Z) W)
                (C.comp (C.tensorHom (C.id Y) (C.tensorHom (C.braid X Z) (C.id W)))
                  (C.tensorHom (C.id Y) (C.assoc Z X W)))))) := by
          have ha := C.assoc_nat (C.braid X Y) (C.id Z) (C.id W)
          rw [C.tensor_id] at ha
          rw [<- C.comp_assoc (C.assoc (C.tensorObj X Y) Z W), <- ha, C.comp_assoc]
          have hpi := pr9 C Y X Z W
          have hstep : C.comp (C.assoc (C.tensorObj Y X) Z W)
              (C.comp (C.assoc Y X (C.tensorObj Z W))
                (C.comp (C.tensorHom (C.id Y) (C.assocInv X Z W))
                  (C.comp (C.tensorHom (C.id Y) (C.tensorHom (C.braid X Z) (C.id W)))
                    (C.tensorHom (C.id Y) (C.assoc Z X W))))) =
              C.comp (C.tensorHom (C.assoc Y X Z) (C.id W))
                (C.comp (C.assoc Y (C.tensorObj X Z) W)
                  (C.comp (C.tensorHom (C.id Y) (C.tensorHom (C.braid X Z) (C.id W)))
                    (C.tensorHom (C.id Y) (C.assoc Z X W)))) := by
            rw [<- C.comp_assoc (C.assoc Y X (C.tensorObj Z W)), <- C.comp_assoc (C.assoc (C.tensorObj Y X) Z W), hpi, C.comp_assoc]
          rw [hstep]
    _ = C.comp (C.tensorHom (C.assocInv X Y Z) (C.id W))
          (C.comp (C.tensorHom (C.tensorHom (C.braid X Y) (C.id Z)) (C.id W))
            (C.comp (C.tensorHom (C.assoc Y X Z) (C.id W))
              (C.comp (C.tensorHom (C.tensorHom (C.id Y) (C.braid X Z)) (C.id W))
                (C.comp (C.assoc Y (C.tensorObj Z X) W)
                  (C.tensorHom (C.id Y) (C.assoc Z X W)))))) := by
          rw [<- C.comp_assoc (C.assoc Y (C.tensorObj X Z) W), <- C.assoc_nat (C.id Y) (C.braid X Z) (C.id W), C.comp_assoc]
    _ = C.comp (C.tensorHom (C.comp (C.braid X (C.tensorObj Y Z)) (C.assoc Y Z X)) (C.id W))
          (C.comp (C.assoc Y (C.tensorObj Z X) W) (C.tensorHom (C.id Y) (C.assoc Z X W))) := by
          simp only [<- C.comp_assoc, <- pa1]
          rw [C.comp_assoc (C.assocInv X Y Z), C.comp_assoc (C.assocInv X Y Z), C.comp_assoc (C.tensorHom (C.braid X Y) (C.id Z)), <- py3 C X Y Z]
    _ = C.comp (C.tensorHom (C.braid X (C.tensorObj Y Z)) (C.id W))
          (C.comp (C.assoc (C.tensorObj Y Z) X W) (C.assoc Y Z (C.tensorObj X W))) := by
          rw [pa1, C.comp_assoc, C.pentagon Y Z X W]
    _ = C.comp (C.assoc X (C.tensorObj Y Z) W)
          (C.comp (C.comp (C.assocInv X (C.tensorObj Y Z) W)
              (C.comp (C.tensorHom (C.braid X (C.tensorObj Y Z)) (C.id W))
                (C.assoc (C.tensorObj Y Z) X W)))
            (C.assoc Y Z (C.tensorObj X W))) := by
          simp only [<- C.comp_assoc]
          rw [C.assoc_inv_left, C.id_comp]
private theorem pr8 (C : BraidedMonoidalCat) (X Y Z W : C.Obj) :
    C.comp (C.assoc X Y (C.tensorObj Z W))
      (C.comp (C.tensorHom (C.id X) (ph7 C Y Z W))
        (C.comp (ph7 C X Z (C.tensorObj Y W)) (C.tensorHom (C.id Z) (C.assocInv X Y W)))) =
    ph7 C (C.tensorObj X Y) Z W := by
  apply pb4 C (C.assoc (C.tensorObj X Y) Z W) (C.assocInv (C.tensorObj X Y) Z W)
    (C.assoc_inv_right (C.tensorObj X Y) Z W)
  apply pb0 C (C.assocInv Z (C.tensorObj X Y) W) (C.assoc Z (C.tensorObj X Y) W)
    (C.assoc_inv_right Z (C.tensorObj X Y) W)
  dsimp [ph7]
  calc
    C.comp (C.comp (C.assoc (C.tensorObj X Y) Z W)
        (C.comp (C.assoc X Y (C.tensorObj Z W))
          (C.comp (C.tensorHom (C.id X) (C.comp (C.assocInv Y Z W) (C.comp (C.tensorHom (C.braid Y Z) (C.id W)) (C.assoc Z Y W))))
            (C.comp (C.comp (C.assocInv X Z (C.tensorObj Y W)) (C.comp (C.tensorHom (C.braid X Z) (C.id (C.tensorObj Y W))) (C.assoc Z X (C.tensorObj Y W))))
              (C.tensorHom (C.id Z) (C.assocInv X Y W))))))
        (C.assocInv Z (C.tensorObj X Y) W)
      = C.comp (C.tensorHom (C.assoc X Y Z) (C.id W))
          (C.comp (C.assoc X (C.tensorObj Y Z) W)
            (C.comp (C.tensorHom (C.id X) (C.tensorHom (C.braid Y Z) (C.id W)))
              (C.comp (C.tensorHom (C.id X) (C.assoc Z Y W))
                (C.comp (C.assocInv X Z (C.tensorObj Y W))
                  (C.comp (C.tensorHom (C.braid X Z) (C.id (C.tensorObj Y W)))
                    (C.comp (C.assoc Z X (C.tensorObj Y W))
                      (C.comp (C.tensorHom (C.id Z) (C.assocInv X Y W))
                        (C.assocInv Z (C.tensorObj X Y) W)))))))) := by
          rw [pa0, pa0]
          simp only [<- C.comp_assoc]
          rw [C.comp_assoc (C.assoc (C.tensorObj X Y) Z W), pr9 C X Y Z W]
    _ = C.comp (C.tensorHom (C.assoc X Y Z) (C.id W))
          (C.comp (C.tensorHom (C.tensorHom (C.id X) (C.braid Y Z)) (C.id W))
            (C.comp (C.tensorHom (C.assocInv X Z Y) (C.id W))
              (C.comp (C.tensorHom (C.tensorHom (C.braid X Z) (C.id Y)) (C.id W))
                (C.tensorHom (C.assoc Z X Y) (C.id W))))) := by
          have hp1 :
              C.comp (C.assoc X (C.tensorObj Y Z) W)
                (C.comp (C.tensorHom (C.id X) (C.tensorHom (C.braid Y Z) (C.id W)))
                  (C.comp (C.tensorHom (C.id X) (C.assoc Z Y W))
                    (C.assocInv X Z (C.tensorObj Y W)))) =
              C.comp (C.tensorHom (C.tensorHom (C.id X) (C.braid Y Z)) (C.id W))
                (C.comp (C.tensorHom (C.assocInv X Z Y) (C.id W))
                  (C.assoc (C.tensorObj X Z) Y W)) := by
            rw [<- C.comp_assoc (C.assoc X (C.tensorObj Y Z) W), <- C.assoc_nat (C.id X) (C.braid Y Z) (C.id W), C.comp_assoc, pj2 C X Z Y W]
          have hp2 :
              C.comp (C.assoc Z X (C.tensorObj Y W))
                (C.comp (C.tensorHom (C.id Z) (C.assocInv X Y W))
                  (C.assocInv Z (C.tensorObj X Y) W)) =
              C.comp (C.assocInv (C.tensorObj Z X) Y W) (C.tensorHom (C.assoc Z X Y) (C.id W)) := by
            apply pb4 C (C.assoc (C.tensorObj Z X) Y W) (C.assocInv (C.tensorObj Z X) Y W)
              (C.assoc_inv_right (C.tensorObj Z X) Y W)
            rw [<- C.comp_assoc (C.assoc (C.tensorObj Z X) Y W) (C.assocInv (C.tensorObj Z X) Y W), C.assoc_inv_left, C.id_comp]
            rw [<- C.comp_assoc (C.assoc (C.tensorObj Z X) Y W) (C.assoc Z X (C.tensorObj Y W)), <- C.pentagon Z X Y W, C.comp_assoc, C.comp_assoc, <- C.comp_assoc (C.tensorHom (C.id Z) (C.assoc X Y W)), <- C.tensor_comp, C.id_comp,
              C.assoc_inv_left, C.tensor_id, C.id_comp, C.assoc_inv_left, C.comp_id]
          rw [hp2]
          have hstep :
              C.comp (C.assoc X (C.tensorObj Y Z) W)
                (C.comp (C.tensorHom (C.id X) (C.tensorHom (C.braid Y Z) (C.id W)))
                  (C.comp (C.tensorHom (C.id X) (C.assoc Z Y W))
                    (C.assocInv X Z (C.tensorObj Y W)))) =
              C.comp (C.tensorHom (C.tensorHom (C.id X) (C.braid Y Z)) (C.id W))
                (C.comp (C.tensorHom (C.assocInv X Z Y) (C.id W))
                  (C.assoc (C.tensorObj X Z) Y W)) := hp1
          calc
            C.comp (C.tensorHom (C.assoc X Y Z) (C.id W))
                (C.comp (C.assoc X (C.tensorObj Y Z) W)
                  (C.comp (C.tensorHom (C.id X) (C.tensorHom (C.braid Y Z) (C.id W)))
                    (C.comp (C.tensorHom (C.id X) (C.assoc Z Y W))
                      (C.comp (C.assocInv X Z (C.tensorObj Y W))
                        (C.comp (C.tensorHom (C.braid X Z) (C.id (C.tensorObj Y W)))
                          (C.comp (C.assocInv (C.tensorObj Z X) Y W) (C.tensorHom (C.assoc Z X Y) (C.id W))))))))
              = C.comp (C.tensorHom (C.assoc X Y Z) (C.id W))
                  (C.comp (C.comp (C.assoc X (C.tensorObj Y Z) W)
                      (C.comp (C.tensorHom (C.id X) (C.tensorHom (C.braid Y Z) (C.id W)))
                        (C.comp (C.tensorHom (C.id X) (C.assoc Z Y W))
                          (C.assocInv X Z (C.tensorObj Y W)))))
                    (C.comp (C.tensorHom (C.braid X Z) (C.id (C.tensorObj Y W)))
                      (C.comp (C.assocInv (C.tensorObj Z X) Y W) (C.tensorHom (C.assoc Z X Y) (C.id W))))) := by
                  simp only [C.comp_assoc]
            _ = C.comp (C.tensorHom (C.assoc X Y Z) (C.id W))
                  (C.comp (C.tensorHom (C.tensorHom (C.id X) (C.braid Y Z)) (C.id W))
                    (C.comp (C.tensorHom (C.assocInv X Z Y) (C.id W))
                      (C.comp (C.assoc (C.tensorObj X Z) Y W)
                        (C.comp (C.tensorHom (C.braid X Z) (C.id (C.tensorObj Y W)))
                          (C.comp (C.assocInv (C.tensorObj Z X) Y W) (C.tensorHom (C.assoc Z X Y) (C.id W))))))) := by
                  rw [hstep]; simp only [C.comp_assoc]
            _ = C.comp (C.tensorHom (C.assoc X Y Z) (C.id W))
                  (C.comp (C.tensorHom (C.tensorHom (C.id X) (C.braid Y Z)) (C.id W))
                    (C.comp (C.tensorHom (C.assocInv X Z Y) (C.id W))
                      (C.comp (C.tensorHom (C.tensorHom (C.braid X Z) (C.id Y)) (C.id W))
                        (C.tensorHom (C.assoc Z X Y) (C.id W))))) := by
                  have ha := C.assoc_nat (C.braid X Z) (C.id Y) (C.id W)
                  rw [C.tensor_id] at ha
                  rw [<- C.comp_assoc (C.assoc (C.tensorObj X Z) Y W), <- ha, C.comp_assoc, <- C.comp_assoc (C.assoc (C.tensorObj Z X) Y W), C.assoc_inv_left, C.id_comp]
    _ = C.tensorHom (C.braid (C.tensorObj X Y) Z) (C.id W) := by
          simp only [<- C.comp_assoc, <- pa1]
          rw [C.comp_assoc (C.assoc X Y Z), C.comp_assoc (C.assoc X Y Z), C.comp_assoc (C.tensorHom (C.id X) (C.braid Y Z)), <- px0 C X Y Z, C.comp_assoc, C.assoc_inv_right, C.comp_id]
    _ = C.comp (C.comp (C.assoc (C.tensorObj X Y) Z W)
          (C.comp (C.assocInv (C.tensorObj X Y) Z W)
            (C.comp (C.tensorHom (C.braid (C.tensorObj X Y) Z) (C.id W))
              (C.assoc Z (C.tensorObj X Y) W))))
          (C.assocInv Z (C.tensorObj X Y) W) := by
          simp only [<- C.comp_assoc]
          rw [C.assoc_inv_left, C.id_comp, C.comp_assoc, C.assoc_inv_left, C.comp_id]
private theorem pi3 (C : BraidedMonoidalCat) (W X Y Z : C.Obj) :
    C.comp (C.assocInv W X (C.tensorObj Y Z)) (C.assocInv (C.tensorObj W X) Y Z) =
    C.comp (C.tensorHom (C.id W) (C.assocInv X Y Z))
      (C.comp (C.assocInv W (C.tensorObj X Y) Z) (C.tensorHom (C.assocInv W X Y) (C.id Z))) := by
  apply pb4 C
    (C.comp (C.assoc (C.tensorObj W X) Y Z) (C.assoc W X (C.tensorObj Y Z)))
    (C.comp (C.assocInv W X (C.tensorObj Y Z)) (C.assocInv (C.tensorObj W X) Y Z))
    (by
      rw [C.comp_assoc, <- C.comp_assoc (C.assocInv (C.tensorObj W X) Y Z), C.assoc_inv_right, C.id_comp, C.assoc_inv_right])
  rw [C.comp_assoc, <- C.comp_assoc (C.assoc W X (C.tensorObj Y Z)), C.assoc_inv_left, C.id_comp, C.assoc_inv_left, <- C.pentagon W X Y Z]
  simp only [C.comp_assoc]
  rw [<- C.comp_assoc (C.tensorHom (C.id W) (C.assoc X Y Z)), <- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id, C.id_comp, <- C.comp_assoc (C.assoc W (C.tensorObj X Y) Z),
    C.assoc_inv_left, C.id_comp, <- C.tensor_comp, C.assoc_inv_left, C.id_comp, C.tensor_id]
private theorem py2 (C : BraidedMonoidalCat) (A₁ B₁ A₂ B₂ A₃ B₃ : C.Obj) :
    C.comp (C.tensorHom (pc3 C A₁ B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃)))
      (pc3 C (C.tensorObj A₁ A₂) (C.tensorObj B₁ B₂) A₃ B₃) =
    C.comp (C.assoc (C.tensorObj A₁ B₁) (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))
      (C.comp (C.tensorHom (C.id (C.tensorObj A₁ B₁)) (pc3 C A₂ B₂ A₃ B₃))
        (C.comp (pc3 C A₁ B₁ (C.tensorObj A₂ A₃) (C.tensorObj B₂ B₃))
          (C.tensorHom (C.assocInv A₁ A₂ A₃) (C.assocInv B₁ B₂ B₃)))) := by
  have hInner :
      C.comp (C.tensorHom (ph7 C B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃)))
        (C.comp (C.assoc A₂ (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃))
          (C.comp (C.tensorHom (C.id A₂) (ph7 C (C.tensorObj B₁ B₂) A₃ B₃))
            (C.assocInv A₂ A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃)))) =
      C.comp (C.assoc B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))
        (C.comp (C.tensorHom (C.id B₁) (pc3 C A₂ B₂ A₃ B₃))
          (C.comp (ph7 C B₁ (C.tensorObj A₂ A₃) (C.tensorObj B₂ B₃))
            (C.tensorHom (C.id (C.tensorObj A₂ A₃)) (C.assocInv B₁ B₂ B₃)))) := by
    apply pb0 C (C.assoc A₂ A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃))
      (C.assocInv A₂ A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃))
      (C.assoc_inv_left A₂ A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃))
    rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.assoc_inv_right, C.comp_id]
    have hR1 :
        C.comp (C.tensorHom (C.id (C.tensorObj A₂ A₃)) (C.assocInv B₁ B₂ B₃))
          (C.assoc A₂ A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃)) =
        C.comp (C.assoc A₂ A₃ (C.tensorObj B₁ (C.tensorObj B₂ B₃)))
          (C.tensorHom (C.id A₂) (C.tensorHom (C.id A₃) (C.assocInv B₁ B₂ B₃))) := by
      have ha := C.assoc_nat (C.id A₂) (C.id A₃) (C.assocInv B₁ B₂ B₃)
      rw [C.tensor_id] at ha
      exact ha
    rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, hR1]
    rw [<- C.comp_assoc (ph7 C B₁ (C.tensorObj A₂ A₃) (C.tensorObj B₂ B₃)), <- pr1 C B₁ A₂ A₃ (C.tensorObj B₂ B₃)]
    rw [pi6]
    rw [<- pr8 C B₁ B₂ A₃ B₃]
    have hL1 :
        C.comp (C.tensorHom (ph7 C B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃)))
          (C.comp (C.assoc A₂ (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃))
            (C.tensorHom (C.id A₂) (C.assoc B₁ B₂ (C.tensorObj A₃ B₃)))) =
        C.comp (C.assoc B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))
          (C.comp (C.tensorHom (C.id B₁) (C.assoc A₂ B₂ (C.tensorObj A₃ B₃)))
            (ph7 C B₁ A₂ (C.tensorObj B₂ (C.tensorObj A₃ B₃)))) := by
      apply pb4 C (C.assocInv B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))
        (C.assoc B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))
        (C.assoc_inv_left B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))
      rw [<- C.comp_assoc (C.assocInv _ _ _) (C.assoc _ _ _), C.assoc_inv_right, C.id_comp]
      dsimp [ph7]
      rw [pa1, pa1]
      have hpb := C.pentagon A₂ B₁ B₂ (C.tensorObj A₃ B₃)
      have ha1 := C.assoc_nat (C.braid B₁ A₂) (C.id B₂) (C.id (C.tensorObj A₃ B₃))
      rw [C.tensor_id] at ha1
      calc
        C.comp (C.assocInv B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))
            (C.comp
              (C.comp (C.tensorHom (C.assocInv B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃)))
                (C.comp (C.tensorHom (C.tensorHom (C.braid B₁ A₂) (C.id B₂)) (C.id (C.tensorObj A₃ B₃)))
                  (C.tensorHom (C.assoc A₂ B₁ B₂) (C.id (C.tensorObj A₃ B₃)))))
              (C.comp (C.assoc A₂ (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃))
                (C.tensorHom (C.id A₂) (C.assoc B₁ B₂ (C.tensorObj A₃ B₃)))))
          = C.comp (C.assocInv B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))
              (C.comp (C.tensorHom (C.assocInv B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃)))
                (C.comp (C.tensorHom (C.tensorHom (C.braid B₁ A₂) (C.id B₂)) (C.id (C.tensorObj A₃ B₃)))
                  (C.comp (C.assoc (C.tensorObj A₂ B₁) B₂ (C.tensorObj A₃ B₃))
                    (C.assoc A₂ B₁ (C.tensorObj B₂ (C.tensorObj A₃ B₃)))))) := by
              simp only [C.comp_assoc]
              rw [hpb]
        _ = C.comp (C.assocInv B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))
              (C.comp (C.tensorHom (C.assocInv B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃)))
                (C.comp (C.assoc (C.tensorObj B₁ A₂) B₂ (C.tensorObj A₃ B₃))
                  (C.comp (C.tensorHom (C.braid B₁ A₂) (C.id (C.tensorObj B₂ (C.tensorObj A₃ B₃))))
                    (C.assoc A₂ B₁ (C.tensorObj B₂ (C.tensorObj A₃ B₃)))))) := by
              rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.braid B₁ A₂) (C.id B₂)) _), ha1, C.comp_assoc]
        _ = C.comp (C.tensorHom (C.id B₁) (C.assoc A₂ B₂ (C.tensorObj A₃ B₃)))
              (C.comp (C.assocInv B₁ A₂ (C.tensorObj B₂ (C.tensorObj A₃ B₃)))
                (C.comp (C.tensorHom (C.braid B₁ A₂) (C.id (C.tensorObj B₂ (C.tensorObj A₃ B₃))))
                  (C.assoc A₂ B₁ (C.tensorObj B₂ (C.tensorObj A₃ B₃))))) := by
              have hpm := pj2 C B₁ A₂ B₂ (C.tensorObj A₃ B₃)
              have hstep :
                  C.comp (C.assocInv B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))
                    (C.comp (C.tensorHom (C.assocInv B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃)))
                      (C.assoc (C.tensorObj B₁ A₂) B₂ (C.tensorObj A₃ B₃))) =
                  C.comp (C.tensorHom (C.id B₁) (C.assoc A₂ B₂ (C.tensorObj A₃ B₃)))
                    (C.assocInv B₁ A₂ (C.tensorObj B₂ (C.tensorObj A₃ B₃))) := by
                rw [<- hpm, <- C.comp_assoc (C.assocInv _ _ _), C.assoc_inv_right, C.id_comp]
              simp only [<- C.comp_assoc]
              rw [C.comp_assoc (C.assocInv B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃)), hstep]
    have hL2 :
        C.comp (C.tensorHom (C.id B₁) (C.assoc A₂ B₂ (C.tensorObj A₃ B₃)))
          (C.comp (ph7 C B₁ A₂ (C.tensorObj B₂ (C.tensorObj A₃ B₃)))
            (C.comp (C.tensorHom (C.id A₂) (C.tensorHom (C.id B₁) (ph7 C B₂ A₃ B₃)))
              (C.comp (C.tensorHom (C.id A₂) (ph7 C B₁ A₃ (C.tensorObj B₂ B₃)))
                (C.tensorHom (C.id A₂) (C.tensorHom (C.id A₃) (C.assocInv B₁ B₂ B₃)))))) =
        C.comp (C.tensorHom (C.id B₁)
            (C.comp (C.assoc A₂ B₂ (C.tensorObj A₃ B₃))
              (C.comp (C.tensorHom (C.id A₂) (ph7 C B₂ A₃ B₃))
                (C.assocInv A₂ A₃ (C.tensorObj B₂ B₃)))))
          (C.comp (C.tensorHom (C.id B₁) (C.assoc A₂ A₃ (C.tensorObj B₂ B₃)))
            (C.comp (ph7 C B₁ A₂ (C.tensorObj A₃ (C.tensorObj B₂ B₃)))
              (C.comp (C.tensorHom (C.id A₂) (ph7 C B₁ A₃ (C.tensorObj B₂ B₃)))
                (C.tensorHom (C.id A₂) (C.tensorHom (C.id A₃) (C.assocInv B₁ B₂ B₃)))))) := by
      rw [pa0, pa0]
      simp only [C.comp_assoc]
      rw [<- C.comp_assoc (C.tensorHom (C.id B₁) (C.assocInv A₂ A₃ (C.tensorObj B₂ B₃))), <- C.tensor_comp (C.id B₁) (C.id B₁) (C.assocInv A₂ A₃ (C.tensorObj B₂ B₃)), C.id_comp, C.assoc_inv_right, C.tensor_id, C.id_comp]
      have hsn := pA6 C (C.id B₁) (C.id A₂) (ph7 C B₂ A₃ B₃)
      rw [<- C.comp_assoc (ph7 C B₁ A₂ _), <- hsn, C.comp_assoc]
    calc
      C.comp (C.tensorHom (ph7 C B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃)))
          (C.comp (C.assoc A₂ (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃))
            (C.tensorHom (C.id A₂)
              (C.comp (C.assoc B₁ B₂ (C.tensorObj A₃ B₃))
                (C.comp (C.tensorHom (C.id B₁) (ph7 C B₂ A₃ B₃))
                  (C.comp (ph7 C B₁ A₃ (C.tensorObj B₂ B₃))
                    (C.tensorHom (C.id A₃) (C.assocInv B₁ B₂ B₃)))))))
        = C.comp (C.tensorHom (ph7 C B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃)))
            (C.comp (C.assoc A₂ (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃))
              (C.comp (C.tensorHom (C.id A₂) (C.assoc B₁ B₂ (C.tensorObj A₃ B₃)))
                (C.comp (C.tensorHom (C.id A₂) (C.tensorHom (C.id B₁) (ph7 C B₂ A₃ B₃)))
                  (C.comp (C.tensorHom (C.id A₂) (ph7 C B₁ A₃ (C.tensorObj B₂ B₃)))
                    (C.tensorHom (C.id A₂) (C.tensorHom (C.id A₃) (C.assocInv B₁ B₂ B₃))))))) := by
            rw [pa0, pa0, pa0]
      _ = C.comp (C.assoc B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))
            (C.comp (C.tensorHom (C.id B₁) (C.assoc A₂ B₂ (C.tensorObj A₃ B₃)))
              (C.comp (ph7 C B₁ A₂ (C.tensorObj B₂ (C.tensorObj A₃ B₃)))
                (C.comp (C.tensorHom (C.id A₂) (C.tensorHom (C.id B₁) (ph7 C B₂ A₃ B₃)))
                  (C.comp (C.tensorHom (C.id A₂) (ph7 C B₁ A₃ (C.tensorObj B₂ B₃)))
                    (C.tensorHom (C.id A₂) (C.tensorHom (C.id A₃) (C.assocInv B₁ B₂ B₃))))))) := by
            simp only [<- C.comp_assoc]
            rw [C.comp_assoc (C.tensorHom (ph7 C B₁ A₂ B₂) _), hL1]
            simp only [C.comp_assoc]
      _ = C.comp (C.assoc B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))
            (C.comp
              (C.tensorHom (C.id B₁)
                (C.comp (C.assoc A₂ B₂ (C.tensorObj A₃ B₃))
                  (C.comp (C.tensorHom (C.id A₂) (ph7 C B₂ A₃ B₃))
                    (C.assocInv A₂ A₃ (C.tensorObj B₂ B₃)))))
              (C.comp
                (C.comp (C.tensorHom (C.id B₁) (C.assoc A₂ A₃ (C.tensorObj B₂ B₃)))
                  (C.comp (ph7 C B₁ A₂ (C.tensorObj A₃ (C.tensorObj B₂ B₃)))
                    (C.tensorHom (C.id A₂) (ph7 C B₁ A₃ (C.tensorObj B₂ B₃)))))
                (C.tensorHom (C.id A₂) (C.tensorHom (C.id A₃) (C.assocInv B₁ B₂ B₃))))) := by
            rw [hL2]
            simp only [C.comp_assoc]
  have hL :
      C.comp (C.tensorHom (pc3 C A₁ B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃)))
        (pc3 C (C.tensorObj A₁ A₂) (C.tensorObj B₁ B₂) A₃ B₃) =
      C.comp (C.tensorHom (C.assoc A₁ B₁ (C.tensorObj A₂ B₂)) (C.id (C.tensorObj A₃ B₃)))
        (C.comp (C.assoc A₁ (C.tensorObj B₁ (C.tensorObj A₂ B₂)) (C.tensorObj A₃ B₃))
          (C.comp (C.tensorHom (C.id A₁)
            (C.comp (C.tensorHom (ph7 C B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃)))
              (C.comp (C.assoc A₂ (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃))
                (C.comp (C.tensorHom (C.id A₂) (ph7 C (C.tensorObj B₁ B₂) A₃ B₃))
                  (C.assocInv A₂ A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃))))))
            (C.comp (C.assocInv A₁ (C.tensorObj A₂ A₃) (C.tensorObj (C.tensorObj B₁ B₂) B₃))
              (C.tensorHom (C.assocInv A₁ A₂ A₃) (C.id (C.tensorObj (C.tensorObj B₁ B₂) B₃)))))) := by
    rw [pi6, pi6]
    calc
      C.comp
          (C.tensorHom
            (C.comp (C.assoc A₁ B₁ (C.tensorObj A₂ B₂))
              (C.comp (C.tensorHom (C.id A₁) (ph7 C B₁ A₂ B₂))
                (C.assocInv A₁ A₂ (C.tensorObj B₁ B₂))))
            (C.id (C.tensorObj A₃ B₃)))
          (C.comp (C.assoc (C.tensorObj A₁ A₂) (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃))
            (C.comp (C.tensorHom (C.id (C.tensorObj A₁ A₂)) (ph7 C (C.tensorObj B₁ B₂) A₃ B₃))
              (C.assocInv (C.tensorObj A₁ A₂) A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃))))
        = C.comp (C.tensorHom (C.assoc A₁ B₁ (C.tensorObj A₂ B₂)) (C.id (C.tensorObj A₃ B₃)))
            (C.comp (C.tensorHom (C.tensorHom (C.id A₁) (ph7 C B₁ A₂ B₂)) (C.id (C.tensorObj A₃ B₃)))
              (C.comp (C.assoc A₁ (C.tensorObj A₂ (C.tensorObj B₁ B₂)) (C.tensorObj A₃ B₃))
                (C.comp (C.tensorHom (C.id A₁) (C.assoc A₂ (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃)))
                  (C.comp (C.assocInv A₁ A₂ (C.tensorObj (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃)))
                    (C.comp (C.tensorHom (C.id (C.tensorObj A₁ A₂)) (ph7 C (C.tensorObj B₁ B₂) A₃ B₃))
                      (C.assocInv (C.tensorObj A₁ A₂) A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃))))))) := by
            rw [pa1, pa1]
            simp only [C.comp_assoc]
            rw [<- C.comp_assoc (C.tensorHom (C.assocInv A₁ A₂ (C.tensorObj B₁ B₂)) _), <- pj2 C A₁ A₂ (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃)]
            simp only [C.comp_assoc]
      _ = C.comp (C.tensorHom (C.assoc A₁ B₁ (C.tensorObj A₂ B₂)) (C.id (C.tensorObj A₃ B₃)))
            (C.comp (C.assoc A₁ (C.tensorObj B₁ (C.tensorObj A₂ B₂)) (C.tensorObj A₃ B₃))
              (C.comp (C.tensorHom (C.id A₁) (C.tensorHom (ph7 C B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃))))
                (C.comp (C.tensorHom (C.id A₁) (C.assoc A₂ (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃)))
                  (C.comp (C.tensorHom (C.id A₁) (C.tensorHom (C.id A₂) (ph7 C (C.tensorObj B₁ B₂) A₃ B₃)))
                    (C.comp (C.assocInv A₁ A₂ (C.tensorObj A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃)))
                      (C.assocInv (C.tensorObj A₁ A₂) A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃))))))) := by
            rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id A₁) (ph7 C B₁ A₂ B₂)) _), C.assoc_nat (C.id A₁) (ph7 C B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃)), C.comp_assoc]
            have ha := pd6 C (C.id A₁) (C.id A₂) (ph7 C (C.tensorObj B₁ B₂) A₃ B₃)
            rw [C.tensor_id] at ha
            rw [<- C.comp_assoc (C.assocInv A₁ A₂ _), <- ha, C.comp_assoc]
      _ = C.comp (C.tensorHom (C.assoc A₁ B₁ (C.tensorObj A₂ B₂)) (C.id (C.tensorObj A₃ B₃)))
            (C.comp (C.assoc A₁ (C.tensorObj B₁ (C.tensorObj A₂ B₂)) (C.tensorObj A₃ B₃))
              (C.comp (C.tensorHom (C.id A₁)
                (C.comp (C.tensorHom (ph7 C B₁ A₂ B₂) (C.id (C.tensorObj A₃ B₃)))
                  (C.comp (C.assoc A₂ (C.tensorObj B₁ B₂) (C.tensorObj A₃ B₃))
                    (C.comp (C.tensorHom (C.id A₂) (ph7 C (C.tensorObj B₁ B₂) A₃ B₃))
                      (C.assocInv A₂ A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃))))))
                (C.comp (C.assocInv A₁ (C.tensorObj A₂ A₃) (C.tensorObj (C.tensorObj B₁ B₂) B₃))
                  (C.tensorHom (C.assocInv A₁ A₂ A₃) (C.id (C.tensorObj (C.tensorObj B₁ B₂) B₃)))))) := by
            rw [pi3 C A₁ A₂ A₃ (C.tensorObj (C.tensorObj B₁ B₂) B₃)]
            rw [pa0, pa0, pa0]
            simp only [C.comp_assoc]
  rw [hL, hInner]
  rw [pa0, pa0, pa0]
  simp only [C.comp_assoc]
  have hp := C.pentagon A₁ B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃)
  have ha1 := C.assoc_nat (C.id A₁) (C.id B₁) (pc3 C A₂ B₂ A₃ B₃)
  rw [C.tensor_id] at ha1
  have ha2 := pd6 C (C.id A₁) (C.id (C.tensorObj A₂ A₃)) (C.assocInv B₁ B₂ B₃)
  rw [C.tensor_id] at ha2
  calc
    C.comp (C.tensorHom (C.assoc A₁ B₁ (C.tensorObj A₂ B₂)) (C.id (C.tensorObj A₃ B₃)))
        (C.comp (C.assoc A₁ (C.tensorObj B₁ (C.tensorObj A₂ B₂)) (C.tensorObj A₃ B₃))
          (C.comp (C.tensorHom (C.id A₁) (C.assoc B₁ (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃)))
            (C.comp (C.tensorHom (C.id A₁) (C.tensorHom (C.id B₁) (pc3 C A₂ B₂ A₃ B₃)))
              (C.comp (C.tensorHom (C.id A₁) (ph7 C B₁ (C.tensorObj A₂ A₃) (C.tensorObj B₂ B₃)))
                (C.comp (C.tensorHom (C.id A₁) (C.tensorHom (C.id (C.tensorObj A₂ A₃)) (C.assocInv B₁ B₂ B₃)))
                  (C.comp (C.assocInv A₁ (C.tensorObj A₂ A₃) (C.tensorObj (C.tensorObj B₁ B₂) B₃))
                    (C.tensorHom (C.assocInv A₁ A₂ A₃) (C.id (C.tensorObj (C.tensorObj B₁ B₂) B₃)))))))))
      = C.comp (C.assoc (C.tensorObj A₁ B₁) (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))
          (C.comp (C.assoc A₁ B₁ (C.tensorObj (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃)))
            (C.comp (C.tensorHom (C.id A₁) (C.tensorHom (C.id B₁) (pc3 C A₂ B₂ A₃ B₃)))
              (C.comp (C.tensorHom (C.id A₁) (ph7 C B₁ (C.tensorObj A₂ A₃) (C.tensorObj B₂ B₃)))
                (C.comp (C.assocInv A₁ (C.tensorObj A₂ A₃) (C.tensorObj B₁ (C.tensorObj B₂ B₃)))
                  (C.comp (C.tensorHom (C.id (C.tensorObj A₁ (C.tensorObj A₂ A₃))) (C.assocInv B₁ B₂ B₃))
                    (C.tensorHom (C.assocInv A₁ A₂ A₃) (C.id (C.tensorObj (C.tensorObj B₁ B₂) B₃)))))))) := by
          rw [<- C.comp_assoc (C.tensorHom (C.id A₁) (C.tensorHom (C.id (C.tensorObj A₂ A₃)) (C.assocInv B₁ B₂ B₃))), ha2, C.comp_assoc]
          simp only [<- C.comp_assoc]
          rw [C.comp_assoc (C.tensorHom (C.assoc A₁ B₁ (C.tensorObj A₂ B₂)) _), hp]
    _ = C.comp (C.assoc (C.tensorObj A₁ B₁) (C.tensorObj A₂ B₂) (C.tensorObj A₃ B₃))
          (C.comp (C.tensorHom (C.id (C.tensorObj A₁ B₁)) (pc3 C A₂ B₂ A₃ B₃))
            (C.comp (pc3 C A₁ B₁ (C.tensorObj A₂ A₃) (C.tensorObj B₂ B₃))
              (C.tensorHom (C.assocInv A₁ A₂ A₃) (C.assocInv B₁ B₂ B₃)))) := by
          rw [<- C.comp_assoc (C.assoc A₁ B₁ _), <- ha1, C.comp_assoc]
          rw [pi6 C A₁ B₁ (C.tensorObj A₂ A₃) (C.tensorObj B₂ B₃)]
          rw [<- C.tensor_comp, C.id_comp, C.comp_id]
          simp only [C.comp_assoc]
private theorem pq8 (C : BraidedMonoidalCat) (A B : AlgData C)
    (hA : IsAlg C A) (hB : IsAlg C B) : IsAlg C (algTensorData C A B) where
  mul_assoc := by
    rw [ph9]
    dsimp [algTensorData]
    calc
      C.comp
          (C.tensorHom (C.comp (pc3 C A.obj B.obj A.obj B.obj) (C.tensorHom A.mul B.mul))
            (C.id (C.tensorObj A.obj B.obj)))
          (C.comp (pc3 C A.obj B.obj A.obj B.obj) (C.tensorHom A.mul B.mul))
        = C.comp (C.tensorHom (pc3 C A.obj B.obj A.obj B.obj) (C.id (C.tensorObj A.obj B.obj)))
            (C.comp (pc3 C (C.tensorObj A.obj A.obj) (C.tensorObj B.obj B.obj) A.obj B.obj)
              (C.tensorHom (C.comp (C.tensorHom A.mul (C.id A.obj)) A.mul)
                (C.comp (C.tensorHom B.mul (C.id B.obj)) B.mul))) := by
            rw [pa1, C.comp_assoc]
            have hn := pn3 C A.mul B.mul (C.id A.obj) (C.id B.obj)
            rw [C.tensor_id] at hn
            rw [<- C.comp_assoc (C.tensorHom (C.tensorHom A.mul B.mul) _), hn, C.comp_assoc, <- C.tensor_comp]
      _ = C.comp (C.assoc (C.tensorObj A.obj B.obj) (C.tensorObj A.obj B.obj) (C.tensorObj A.obj B.obj))
            (C.comp (C.tensorHom (C.id (C.tensorObj A.obj B.obj)) (pc3 C A.obj B.obj A.obj B.obj))
              (C.comp (pc3 C A.obj B.obj (C.tensorObj A.obj A.obj) (C.tensorObj B.obj B.obj))
                (C.tensorHom (C.comp (C.tensorHom (C.id A.obj) A.mul) A.mul)
                  (C.comp (C.tensorHom (C.id B.obj) B.mul) B.mul)))) := by
            rw [hA.mul_assoc, hB.mul_assoc]
            rw [<- C.comp_assoc, py2 C A.obj B.obj A.obj B.obj A.obj B.obj]
            simp only [C.comp_assoc]
            rw [<- C.tensor_comp, <- C.comp_assoc (C.assocInv A.obj A.obj A.obj), C.assoc_inv_right, C.id_comp, <- C.comp_assoc (C.assocInv B.obj B.obj B.obj), C.assoc_inv_right, C.id_comp]
      _ = C.comp (C.assoc (C.tensorObj A.obj B.obj) (C.tensorObj A.obj B.obj) (C.tensorObj A.obj B.obj))
            (C.comp (C.tensorHom (C.id (C.tensorObj A.obj B.obj))
                (C.comp (pc3 C A.obj B.obj A.obj B.obj) (C.tensorHom A.mul B.mul)))
              (C.comp (pc3 C A.obj B.obj A.obj B.obj) (C.tensorHom A.mul B.mul))) := by
            rw [C.tensor_comp, <- C.comp_assoc (pc3 C A.obj B.obj _ _)]
            have hn := pn3 C (C.id A.obj) (C.id B.obj) A.mul B.mul
            rw [C.tensor_id] at hn
            rw [<- hn, C.comp_assoc, <- C.comp_assoc (C.tensorHom (C.id (C.tensorObj A.obj B.obj)) (pc3 _ _ _ _ _)), <- pa0]
  unit_left := pv6 C A B hA hB
  unit_right := pu4 C A B hA hB
/-! ## Section 2: Dualizable Objects, Algebra Isomorphisms, and Picard Group -/
private theorem pr4 (C : BraidedMonoidalCat) (X : C.Obj) :
    C.braid C.tensorUnit X = C.comp (C.leftUnitor X) (C.rightUnitorInv X) := by
  apply pb0 C (C.rightUnitor X) (C.rightUnitorInv X) (C.rightUnitor_inv_left X)
  rw [po1, C.comp_assoc, C.rightUnitor_inv_right, C.comp_id]
private theorem pv4 (C : BraidedMonoidalCat) (X : C.Obj) :
    C.braid X C.tensorUnit = C.comp (C.rightUnitor X) (C.leftUnitorInv X) := by
  apply pb0 C (C.leftUnitor X) (C.leftUnitorInv X) (C.leftUnitor_inv_left X)
  rw [pn5, C.comp_assoc, C.leftUnitor_inv_right, C.comp_id]
private theorem pw4 (C : BraidedMonoidalCat) (X : C.Obj) :
    C.braidInv C.tensorUnit X = C.comp (C.rightUnitor X) (C.leftUnitorInv X) := by
  apply pb4 C (C.braid C.tensorUnit X) (C.braidInv C.tensorUnit X) (C.braid_inv_right _ _)
  rw [C.braid_inv_left, <- C.comp_assoc, po1, C.leftUnitor_inv_left]
private theorem pv5 (C : BraidedMonoidalCat) (X : C.Obj) :
    C.braidInv X C.tensorUnit = C.comp (C.leftUnitor X) (C.rightUnitorInv X) := by
  apply pb4 C (C.braid X C.tensorUnit) (C.braidInv X C.tensorUnit) (C.braid_inv_right _ _)
  rw [C.braid_inv_left, <- C.comp_assoc, pn5, C.rightUnitor_inv_left]
private def pj8 (C : BraidedMonoidalCat) (A : AlgData C) : AlgIso C A A where
  hom := C.id A.obj
  inv := C.id A.obj
  hom_inv := C.id_comp _
  inv_hom := C.id_comp _
  map_mul := by rw [C.comp_id, C.tensor_id, C.id_comp]
  map_unit := C.comp_id _
private def pj4 {C : BraidedMonoidalCat} {A B : AlgData C} (e : AlgIso C A B) :
    AlgIso C B A where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv
  map_mul := by
    apply pb4 C (C.tensorHom e.hom e.hom) (C.tensorHom e.inv e.inv)
      (by rw [<- C.tensor_comp, e.inv_hom, C.tensor_id])
    rw [<- C.comp_assoc (C.tensorHom e.hom e.hom) B.mul, <- e.map_mul, C.comp_assoc, e.hom_inv, C.comp_id, <- C.comp_assoc, <- C.tensor_comp, e.hom_inv, C.tensor_id, C.id_comp]
  map_unit := by
    rw [<- e.map_unit, C.comp_assoc, e.hom_inv, C.comp_id]
private def pg0 {C : BraidedMonoidalCat} {A B D : AlgData C}
    (e₁ : AlgIso C A B) (e₂ : AlgIso C B D) : AlgIso C A D where
  hom := C.comp e₁.hom e₂.hom
  inv := C.comp e₂.inv e₁.inv
  hom_inv := by rw [C.comp_assoc, <- C.comp_assoc e₂.hom, e₂.hom_inv, C.id_comp, e₁.hom_inv]
  inv_hom := by rw [C.comp_assoc, <- C.comp_assoc e₁.inv, e₁.inv_hom, C.id_comp, e₂.inv_hom]
  map_mul := by
    rw [<- C.comp_assoc, e₁.map_mul, C.comp_assoc, e₂.map_mul, <- C.comp_assoc, <- C.tensor_comp]
  map_unit := by
    rw [<- C.comp_assoc, e₁.map_unit, e₂.map_unit]
private def ph5 {C : BraidedMonoidalCat} {A₁ B₁ A₂ B₂ : AlgData C}
    (e₁ : AlgIso C A₁ B₁) (e₂ : AlgIso C A₂ B₂) :
    AlgIso C (algTensorData C A₁ A₂) (algTensorData C B₁ B₂) where
  hom := C.tensorHom e₁.hom e₂.hom
  inv := C.tensorHom e₁.inv e₂.inv
  hom_inv := by dsimp [algTensorData]; rw [<- C.tensor_comp, e₁.hom_inv, e₂.hom_inv, C.tensor_id]
  inv_hom := by dsimp [algTensorData]; rw [<- C.tensor_comp, e₁.inv_hom, e₂.inv_hom, C.tensor_id]
  map_mul := by
    rw [ph9, ph9]
    dsimp [algTensorData]
    rw [C.comp_assoc, <- C.tensor_comp, e₁.map_mul, e₂.map_mul, C.tensor_comp, <- C.comp_assoc (pc3 C A₁.obj A₂.obj A₁.obj A₂.obj), <- pn3 C e₁.hom e₂.hom e₁.hom e₂.hom, C.comp_assoc]
  map_unit := by
    dsimp [algTensorData]
    rw [C.comp_assoc, <- C.tensor_comp, e₁.map_unit, e₂.map_unit]
private theorem ps6 (C : BraidedMonoidalCat) (A B D : C.Obj) :
    C.comp (pc3 C (C.tensorObj A B) D (C.tensorObj A B) D)
      (C.comp (C.tensorHom (pc3 C A B A B) (C.id (C.tensorObj D D)))
        (C.assoc (C.tensorObj A A) (C.tensorObj B B) (C.tensorObj D D))) =
    C.comp (C.tensorHom (C.assoc A B D) (C.assoc A B D))
      (C.comp (pc3 C A (C.tensorObj B D) A (C.tensorObj B D))
        (C.tensorHom (C.id (C.tensorObj A A)) (pc3 C B D B D))) := by
  have hInner :
      C.comp (C.assoc B D (C.tensorObj (C.tensorObj A B) D))
        (C.comp (C.tensorHom (C.id B) (ph7 C D (C.tensorObj A B) D))
          (C.comp (C.assocInv B (C.tensorObj A B) (C.tensorObj D D))
            (C.comp (C.tensorHom (ph7 C B A B) (C.id (C.tensorObj D D)))
              (C.assoc A (C.tensorObj B B) (C.tensorObj D D))))) =
      C.comp (C.tensorHom (C.id (C.tensorObj B D)) (C.assoc A B D))
        (C.comp (ph7 C (C.tensorObj B D) A (C.tensorObj B D))
          (C.tensorHom (C.id A) (pc3 C B D B D))) := by
    rw [<- pr8 C B D A (C.tensorObj B D)]
    rw [pi6 C B D B D]
    have hD' :
        ph7 C D (C.tensorObj A B) D =
        C.comp (C.tensorHom (C.id D) (C.assoc A B D))
          (C.comp (ph7 C D A (C.tensorObj B D))
            (C.comp (C.tensorHom (C.id A) (ph7 C D B D))
              (C.assocInv A B (C.tensorObj D D)))) := by
      apply pb0 C (C.assoc A B (C.tensorObj D D)) (C.assocInv A B (C.tensorObj D D))
        (C.assoc_inv_left A B (C.tensorObj D D))
      rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.assoc_inv_right, C.comp_id]
      exact (pr1 C D A B D).symm
    rw [hD']
    rw [pa0, pa0, pa0]
    rw [pa0, pa0]
    simp only [C.comp_assoc]
    have ha1 := C.assoc_nat (C.id B) (C.id D) (C.assoc A B D)
    rw [C.tensor_id] at ha1
    rw [<- C.comp_assoc (C.assoc B D _), <- ha1, C.comp_assoc]
    congr 1
    congr 1
    have hpa :
        C.comp (C.tensorHom (C.id B) (C.assocInv A B (C.tensorObj D D)))
          (C.comp (C.assocInv B (C.tensorObj A B) (C.tensorObj D D))
            (C.comp (C.tensorHom (ph7 C B A B) (C.id (C.tensorObj D D)))
              (C.assoc A (C.tensorObj B B) (C.tensorObj D D)))) =
        C.comp (ph7 C B A (C.tensorObj B (C.tensorObj D D)))
          (C.tensorHom (C.id A) (C.assocInv B B (C.tensorObj D D))) := by
      dsimp [ph7]
      rw [pa1, pa1]
      simp only [C.comp_assoc]
      have ha := C.assoc_nat (C.braid B A) (C.id B) (C.id (C.tensorObj D D))
      rw [C.tensor_id] at ha
      have hpb :
          C.comp (C.tensorHom (C.assoc A B B) (C.id (C.tensorObj D D)))
            (C.assoc A (C.tensorObj B B) (C.tensorObj D D)) =
          C.comp (C.assoc (C.tensorObj A B) B (C.tensorObj D D))
            (C.comp (C.assoc A B (C.tensorObj B (C.tensorObj D D)))
              (C.tensorHom (C.id A) (C.assocInv B B (C.tensorObj D D)))) := by
        apply pb0 C (C.tensorHom (C.id A) (C.assoc B B (C.tensorObj D D)))
          (C.tensorHom (C.id A) (C.assocInv B B (C.tensorObj D D)))
          (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
        rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, <- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
        exact C.pentagon A B B (C.tensorObj D D)
      rw [hpb]
      rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.braid B A) (C.id B)) _), ha, C.comp_assoc]
      have hpv :
          C.comp (C.tensorHom (C.id B) (C.assocInv A B (C.tensorObj D D)))
            (C.comp (C.assocInv B (C.tensorObj A B) (C.tensorObj D D))
              (C.comp (C.tensorHom (C.assocInv B A B) (C.id (C.tensorObj D D)))
                (C.assoc (C.tensorObj B A) B (C.tensorObj D D)))) =
          C.assocInv B A (C.tensorObj B (C.tensorObj D D)) := by
        rw [<- C.comp_assoc (C.assocInv B (C.tensorObj A B) _), <- C.comp_assoc (C.tensorHom (C.id B) _), <- pi3 C B A B (C.tensorObj D D), C.comp_assoc, C.assoc_inv_right, C.comp_id]
      rw [<- C.comp_assoc (C.tensorHom (C.assocInv B A B) _), <- C.comp_assoc (C.assocInv B (C.tensorObj A B) _), <- C.comp_assoc (C.tensorHom (C.id B) _), hpv]
    rw [hpa]
    have hsn := pA6 C (C.id B) (C.id A) (ph7 C D B D)
    rw [<- C.comp_assoc (C.tensorHom (C.id B) (C.tensorHom (C.id A) (ph7 C D B D))), hsn, C.comp_assoc]
    congr 1
    rw [<- C.comp_assoc (C.tensorHom (C.id A) (C.assocInv B D (C.tensorObj B D))), <- C.tensor_comp (C.id A) (C.id A) (C.assocInv B D (C.tensorObj B D)), C.id_comp, C.assoc_inv_right, C.tensor_id, C.id_comp]
  rw [pi6 C (C.tensorObj A B) D (C.tensorObj A B) D]
  rw [pi6 C A B A B]
  rw [pi6 C A (C.tensorObj B D) A (C.tensorObj B D)]
  calc
    C.comp
        (C.comp (C.assoc (C.tensorObj A B) D (C.tensorObj (C.tensorObj A B) D))
          (C.comp (C.tensorHom (C.id (C.tensorObj A B)) (ph7 C D (C.tensorObj A B) D))
            (C.assocInv (C.tensorObj A B) (C.tensorObj A B) (C.tensorObj D D))))
        (C.comp
          (C.tensorHom
            (C.comp (C.assoc A B (C.tensorObj A B))
              (C.comp (C.tensorHom (C.id A) (ph7 C B A B))
                (C.assocInv A A (C.tensorObj B B))))
            (C.id (C.tensorObj D D)))
          (C.assoc (C.tensorObj A A) (C.tensorObj B B) (C.tensorObj D D)))
      = C.comp (C.tensorHom (C.assoc A B D) (C.id (C.tensorObj (C.tensorObj A B) D)))
          (C.comp (C.assoc A (C.tensorObj B D) (C.tensorObj (C.tensorObj A B) D))
            (C.comp (C.tensorHom (C.id A) (C.assoc B D (C.tensorObj (C.tensorObj A B) D)))
              (C.comp (C.tensorHom (C.id A) (C.tensorHom (C.id B) (ph7 C D (C.tensorObj A B) D)))
                (C.comp (C.tensorHom (C.id A) (C.assocInv B (C.tensorObj A B) (C.tensorObj D D)))
                  (C.comp (C.tensorHom (C.id A) (C.tensorHom (ph7 C B A B) (C.id (C.tensorObj D D))))
                    (C.comp (C.tensorHom (C.id A) (C.assoc A (C.tensorObj B B) (C.tensorObj D D)))
                      (C.assocInv A A (C.tensorObj (C.tensorObj B B) (C.tensorObj D D))))))))) := by
          rw [pa1, pa1]
          simp only [C.comp_assoc]
          rw [<- pj2 C A A (C.tensorObj B B) (C.tensorObj D D)]
          have ha1 := C.assoc_nat (C.id A) (ph7 C B A B) (C.id (C.tensorObj D D))
          rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id A) (ph7 C B A B)) _), ha1, C.comp_assoc]
          have hp1 :
              C.comp (C.assocInv (C.tensorObj A B) (C.tensorObj A B) (C.tensorObj D D))
                (C.comp (C.tensorHom (C.assoc A B (C.tensorObj A B)) (C.id (C.tensorObj D D)))
                  (C.assoc A (C.tensorObj B (C.tensorObj A B)) (C.tensorObj D D))) =
              C.comp (C.assoc A B (C.tensorObj (C.tensorObj A B) (C.tensorObj D D)))
                (C.tensorHom (C.id A) (C.assocInv B (C.tensorObj A B) (C.tensorObj D D))) := by
            apply pb0 C (C.tensorHom (C.id A) (C.assoc B (C.tensorObj A B) (C.tensorObj D D)))
              (C.tensorHom (C.id A) (C.assocInv B (C.tensorObj A B) (C.tensorObj D D)))
              (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
            rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, <- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
            rw [C.pentagon A B (C.tensorObj A B) (C.tensorObj D D), <- C.comp_assoc (C.assocInv (C.tensorObj A B) _ _), C.assoc_inv_right, C.id_comp]
          rw [<- C.comp_assoc (C.tensorHom (C.assoc A B (C.tensorObj A B)) _), <- C.comp_assoc (C.assocInv (C.tensorObj A B) _ _), hp1]
          simp only [C.comp_assoc]
          have ha2 := C.assoc_nat (C.id A) (C.id B) (ph7 C D (C.tensorObj A B) D)
          rw [C.tensor_id] at ha2
          rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj A B)) _), ha2, C.comp_assoc]
          rw [<- C.comp_assoc (C.assoc (C.tensorObj A B) D _), <- C.pentagon A B D (C.tensorObj (C.tensorObj A B) D)]
          simp only [C.comp_assoc]
    _ = C.comp (C.tensorHom (C.assoc A B D) (C.id (C.tensorObj (C.tensorObj A B) D)))
          (C.comp (C.assoc A (C.tensorObj B D) (C.tensorObj (C.tensorObj A B) D))
            (C.comp (C.tensorHom (C.id A)
                (C.comp (C.tensorHom (C.id (C.tensorObj B D)) (C.assoc A B D))
                  (C.comp (ph7 C (C.tensorObj B D) A (C.tensorObj B D))
                    (C.tensorHom (C.id A) (pc3 C B D B D)))))
              (C.assocInv A A (C.tensorObj (C.tensorObj B B) (C.tensorObj D D))))) := by
          rw [<- hInner]
          rw [pa0, pa0, pa0, pa0]
          simp only [C.comp_assoc]
    _ = C.comp (C.tensorHom (C.assoc A B D) (C.assoc A B D))
          (C.comp
            (C.comp (C.assoc A (C.tensorObj B D) (C.tensorObj A (C.tensorObj B D)))
              (C.comp (C.tensorHom (C.id A) (ph7 C (C.tensorObj B D) A (C.tensorObj B D)))
                (C.assocInv A A (C.tensorObj (C.tensorObj B D) (C.tensorObj B D)))))
            (C.tensorHom (C.id (C.tensorObj A A)) (pc3 C B D B D))) := by
          rw [pa0, pa0]
          simp only [C.comp_assoc]
          have ha3 := C.assoc_nat (C.id A) (C.id (C.tensorObj B D)) (C.assoc A B D)
          rw [C.tensor_id] at ha3
          rw [<- C.comp_assoc (C.assoc A (C.tensorObj B D) _), <- ha3, C.comp_assoc]
          rw [<- C.comp_assoc (C.tensorHom (C.assoc A B D) _), <- C.tensor_comp, C.comp_id, C.id_comp]
          have ha4 := pd6 C (C.id A) (C.id A) (pc3 C B D B D)
          rw [C.tensor_id] at ha4
          rw [ha4]
private def ph4 (C : BraidedMonoidalCat) (A B D : AlgData C) :
    AlgIso C (algTensorData C (algTensorData C A B) D)
             (algTensorData C A (algTensorData C B D)) where
  hom := C.assoc A.obj B.obj D.obj
  inv := C.assocInv A.obj B.obj D.obj
  hom_inv := C.assoc_inv_left A.obj B.obj D.obj
  inv_hom := C.assoc_inv_right A.obj B.obj D.obj
  map_mul := by
    rw [ph9, ph9, ph9, ph9]
    dsimp [algTensorData]
    calc
      C.comp
          (C.comp (pc3 C (C.tensorObj A.obj B.obj) D.obj (C.tensorObj A.obj B.obj) D.obj)
            (C.tensorHom (C.comp (pc3 C A.obj B.obj A.obj B.obj) (C.tensorHom A.mul B.mul)) D.mul))
          (C.assoc A.obj B.obj D.obj)
        = C.comp (pc3 C (C.tensorObj A.obj B.obj) D.obj (C.tensorObj A.obj B.obj) D.obj)
            (C.comp (C.tensorHom (pc3 C A.obj B.obj A.obj B.obj) (C.id (C.tensorObj D.obj D.obj)))
              (C.comp (C.assoc (C.tensorObj A.obj A.obj) (C.tensorObj B.obj B.obj) (C.tensorObj D.obj D.obj))
                (C.tensorHom A.mul (C.tensorHom B.mul D.mul)))) := by
            have hsplit :
                C.tensorHom (C.comp (pc3 C A.obj B.obj A.obj B.obj) (C.tensorHom A.mul B.mul)) D.mul =
                C.comp (C.tensorHom (pc3 C A.obj B.obj A.obj B.obj) (C.id (C.tensorObj D.obj D.obj)))
                  (C.tensorHom (C.tensorHom A.mul B.mul) D.mul) := by
              rw [<- C.tensor_comp, C.id_comp]
            rw [hsplit, C.comp_assoc, C.comp_assoc, C.assoc_nat A.mul B.mul D.mul]
      _ = C.comp (C.tensorHom (C.assoc A.obj B.obj D.obj) (C.assoc A.obj B.obj D.obj))
            (C.comp (pc3 C A.obj (C.tensorObj B.obj D.obj) A.obj (C.tensorObj B.obj D.obj))
              (C.comp (C.tensorHom (C.id (C.tensorObj A.obj A.obj)) (pc3 C B.obj D.obj B.obj D.obj))
                (C.tensorHom A.mul (C.tensorHom B.mul D.mul)))) := by
            simp only [<- C.comp_assoc]
            rw [C.comp_assoc (pc3 C (C.tensorObj A.obj B.obj) _ _ _), ps6 C A.obj B.obj D.obj]
            simp only [C.comp_assoc]
      _ = C.comp (C.tensorHom (C.assoc A.obj B.obj D.obj) (C.assoc A.obj B.obj D.obj))
            (C.comp (pc3 C A.obj (C.tensorObj B.obj D.obj) A.obj (C.tensorObj B.obj D.obj))
              (C.tensorHom A.mul (C.comp (pc3 C B.obj D.obj B.obj D.obj) (C.tensorHom B.mul D.mul)))) := by
            rw [<- C.tensor_comp, C.id_comp]
  map_unit := by
    dsimp [algTensorData]
    have hsplitL :
        C.tensorHom (C.comp (C.leftUnitorInv C.tensorUnit) (C.tensorHom A.unit B.unit)) D.unit =
        C.comp (C.tensorHom (C.leftUnitorInv C.tensorUnit) (C.id C.tensorUnit))
          (C.tensorHom (C.tensorHom A.unit B.unit) D.unit) := by
      rw [<- C.tensor_comp, C.id_comp]
    have hsplitR :
        C.tensorHom A.unit (C.comp (C.leftUnitorInv C.tensorUnit) (C.tensorHom B.unit D.unit)) =
        C.comp (C.tensorHom (C.id C.tensorUnit) (C.leftUnitorInv C.tensorUnit))
          (C.tensorHom A.unit (C.tensorHom B.unit D.unit)) := by
      rw [<- C.tensor_comp, C.id_comp]
    rw [hsplitL, hsplitR, C.comp_assoc, C.comp_assoc, C.assoc_nat A.unit B.unit D.unit]
    have hunit :
        C.comp (C.leftUnitorInv C.tensorUnit)
          (C.comp (C.tensorHom (C.leftUnitorInv C.tensorUnit) (C.id C.tensorUnit))
            (C.assoc C.tensorUnit C.tensorUnit C.tensorUnit)) =
        C.comp (C.leftUnitorInv C.tensorUnit)
          (C.tensorHom (C.id C.tensorUnit) (C.leftUnitorInv C.tensorUnit)) := by
      apply pb0 C (C.tensorHom (C.id C.tensorUnit) (C.leftUnitor C.tensorUnit))
        (C.tensorHom (C.id C.tensorUnit) (C.leftUnitorInv C.tensorUnit))
        (by rw [<- C.tensor_comp, C.id_comp, C.leftUnitor_inv_left, C.tensor_id])
      rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, <- C.tensor_comp, C.id_comp, C.leftUnitor_inv_right, C.tensor_id, C.comp_id]
      rw [C.triangle C.tensorUnit C.tensorUnit, <- pc4 C, <- C.tensor_comp, C.leftUnitor_inv_right, C.id_comp, C.tensor_id, C.comp_id]
    simp only [<- C.comp_assoc]
    rw [C.comp_assoc (C.leftUnitorInv C.tensorUnit), hunit]
private def pj3 (C : BraidedMonoidalCat) (A : AlgData C) :
    AlgIso C (algTensorData C (unitAlgData C) A) A where
  hom := C.leftUnitor A.obj
  inv := C.leftUnitorInv A.obj
  hom_inv := C.leftUnitor_inv_left A.obj
  inv_hom := C.leftUnitor_inv_right A.obj
  map_mul := by
    rw [ph9]
    dsimp [algTensorData, unitAlgData]
    have hsplit :
        C.tensorHom (C.leftUnitor C.tensorUnit) A.mul =
        C.comp (C.tensorHom (C.leftUnitor C.tensorUnit) (C.id (C.tensorObj A.obj A.obj)))
          (C.tensorHom (C.id C.tensorUnit) A.mul) := by
      rw [<- C.tensor_comp, C.comp_id, C.id_comp]
    rw [hsplit, C.comp_assoc, C.comp_assoc, C.leftUnitor_nat A.mul, <- C.comp_assoc, <- C.comp_assoc]
    congr 1
    dsimp [pc3]
    rw [pv4 C A.obj, pa1, pa0]
    simp only [C.comp_assoc]
    have h1 :
        C.comp (C.tensorHom (C.leftUnitor C.tensorUnit) (C.id (C.tensorObj A.obj A.obj)))
          (C.leftUnitor (C.tensorObj A.obj A.obj)) =
        C.comp (C.assoc C.tensorUnit C.tensorUnit (C.tensorObj A.obj A.obj))
          (C.comp (C.tensorHom (C.id C.tensorUnit) (C.leftUnitor (C.tensorObj A.obj A.obj)))
            (C.leftUnitor (C.tensorObj A.obj A.obj))) := by
      rw [<- C.comp_assoc (C.assoc _ _ _), C.triangle C.tensorUnit (C.tensorObj A.obj A.obj), <- pc4 C]
    rw [h1, <- C.comp_assoc (C.assocInv C.tensorUnit C.tensorUnit _), C.assoc_inv_right, C.id_comp]
    rw [<- C.comp_assoc (C.tensorHom (C.id C.tensorUnit) (C.assoc C.tensorUnit A.obj A.obj)), <- C.tensor_comp, C.id_comp, pd2 C A.obj A.obj]
    rw [<- C.comp_assoc (C.tensorHom (C.id C.tensorUnit) (C.tensorHom (C.leftUnitorInv A.obj) (C.id A.obj))), <- C.tensor_comp, C.id_comp, <- C.tensor_comp, C.leftUnitor_inv_right, C.id_comp, C.tensor_id, C.tensor_id, C.id_comp]
    rw [<- C.triangle A.obj A.obj, <- C.comp_assoc (C.tensorHom (C.id C.tensorUnit) (C.assocInv A.obj C.tensorUnit A.obj)), <- C.tensor_comp, C.id_comp, <- C.comp_assoc (C.assocInv A.obj C.tensorUnit A.obj), C.assoc_inv_right, C.id_comp]
    rw [<- C.comp_assoc (C.assoc C.tensorUnit A.obj _), <- C.assoc_nat (C.id C.tensorUnit) (C.id A.obj) (C.leftUnitor A.obj), C.tensor_id, C.comp_assoc, pd2 C A.obj A.obj, <- C.tensor_comp, C.id_comp, C.comp_id]
  map_unit := by
    dsimp [algTensorData, unitAlgData]
    rw [C.comp_assoc, C.leftUnitor_nat A.unit, <- C.comp_assoc, C.leftUnitor_inv_right, C.id_comp]
private def po2 (C : BraidedMonoidalCat) (A : AlgData C) :
    AlgIso C (algTensorData C A (unitAlgData C)) A where
  hom := C.rightUnitor A.obj
  inv := C.rightUnitorInv A.obj
  hom_inv := C.rightUnitor_inv_left A.obj
  inv_hom := C.rightUnitor_inv_right A.obj
  map_mul := by
    rw [ph9]
    dsimp [algTensorData, unitAlgData]
    have hsplit :
        C.tensorHom A.mul (C.leftUnitor C.tensorUnit) =
        C.comp (C.tensorHom (C.id (C.tensorObj A.obj A.obj)) (C.leftUnitor C.tensorUnit))
          (C.tensorHom A.mul (C.id C.tensorUnit)) := by
      rw [<- C.tensor_comp, C.id_comp, C.comp_id]
    rw [hsplit, C.comp_assoc, C.comp_assoc, C.rightUnitor_nat A.mul, <- C.comp_assoc, <- C.comp_assoc]
    congr 1
    dsimp [pc3]
    rw [pr4 C A.obj, pa1, pa0]
    simp only [C.comp_assoc]
    have ha1 := pd6 C (C.id A.obj) (C.id A.obj) (C.leftUnitor C.tensorUnit)
    rw [C.tensor_id] at ha1
    rw [<- C.comp_assoc (C.assocInv A.obj A.obj (C.tensorObj C.tensorUnit C.tensorUnit)), <- ha1, C.comp_assoc]
    have hrt :
        C.comp (C.assocInv A.obj A.obj C.tensorUnit) (C.rightUnitor (C.tensorObj A.obj A.obj)) =
        C.tensorHom (C.id A.obj) (C.rightUnitor A.obj) := by
      apply pb4 C (C.assoc A.obj A.obj C.tensorUnit) (C.assocInv A.obj A.obj C.tensorUnit)
        (C.assoc_inv_right _ _ _)
      rw [<- C.comp_assoc, C.assoc_inv_left, C.id_comp, pi8 C A.obj A.obj]
    rw [hrt]
    rw [<- C.comp_assoc (C.tensorHom (C.id A.obj) (C.assoc A.obj C.tensorUnit C.tensorUnit)), <- C.tensor_comp, C.id_comp, C.triangle A.obj C.tensorUnit,
      <- C.comp_assoc (C.tensorHom (C.id A.obj) (C.tensorHom (C.rightUnitorInv A.obj) (C.id C.tensorUnit))), <- C.tensor_comp, C.id_comp, <- C.tensor_comp (C.rightUnitorInv A.obj), C.rightUnitor_inv_right, C.id_comp,
      C.tensor_id, C.tensor_id, C.id_comp]
    rw [<- C.comp_assoc (C.tensorHom (C.id A.obj) (C.assocInv C.tensorUnit A.obj C.tensorUnit)), <- C.tensor_comp, C.id_comp]
    have hlt :
        C.comp (C.assocInv C.tensorUnit A.obj C.tensorUnit)
          (C.tensorHom (C.leftUnitor A.obj) (C.id C.tensorUnit)) =
        C.leftUnitor (C.tensorObj A.obj C.tensorUnit) := by
      rw [<- pd2 C A.obj C.tensorUnit, <- C.comp_assoc, C.assoc_inv_right, C.id_comp]
    rw [hlt, <- C.comp_assoc (C.assoc A.obj C.tensorUnit _), C.triangle A.obj (C.tensorObj A.obj C.tensorUnit), <- C.tensor_comp, C.comp_id, C.id_comp]
  map_unit := by
    dsimp [algTensorData, unitAlgData]
    rw [C.comp_assoc, C.rightUnitor_nat A.unit, <- C.comp_assoc, <- pc4 C, C.leftUnitor_inv_right, C.id_comp]
private def ps4 (C : BraidedMonoidalCat) : DualizableObj C where
  obj := C.tensorUnit
  dual := C.tensorUnit
  ev := C.leftUnitor C.tensorUnit
  coev := C.leftUnitorInv C.tensorUnit
  zig := by
    rw [<- C.comp_assoc (C.assoc _ _ _), C.triangle C.tensorUnit C.tensorUnit, <- pc4 C, <- C.comp_assoc (C.tensorHom (C.leftUnitorInv C.tensorUnit) _), <- C.tensor_comp, C.leftUnitor_inv_right, C.id_comp, C.tensor_id, C.id_comp,
      C.leftUnitor_inv_right]
  zag := by
    have htri :
        C.comp (C.assocInv C.tensorUnit C.tensorUnit C.tensorUnit)
          (C.tensorHom (C.leftUnitor C.tensorUnit) (C.id C.tensorUnit)) =
        C.tensorHom (C.id C.tensorUnit) (C.leftUnitor C.tensorUnit) := by
      apply pb4 C (C.assoc C.tensorUnit C.tensorUnit C.tensorUnit)
        (C.assocInv C.tensorUnit C.tensorUnit C.tensorUnit) (C.assoc_inv_right _ _ _)
      rw [<- C.comp_assoc, C.assoc_inv_left, C.id_comp, C.triangle C.tensorUnit C.tensorUnit, pc4 C]
    rw [<- C.comp_assoc (C.assocInv _ _ _), htri, <- C.comp_assoc (C.tensorHom (C.id C.tensorUnit) (C.leftUnitorInv C.tensorUnit)), <- C.tensor_comp, C.id_comp, C.leftUnitor_inv_right, C.tensor_id, C.id_comp, pc4 C, C.rightUnitor_inv_right]
  retract := C.leftUnitor C.tensorUnit
  retract_coev := C.leftUnitor_inv_right C.tensorUnit
private theorem pp8 (C : BraidedMonoidalCat) (Z : C.Obj) (X : DualizableObj C) :
    C.comp (C.assocInv X.dual Z X.obj)
      (C.comp (C.tensorHom (C.braid X.dual Z) (C.id X.obj))
        (C.comp (C.assoc Z X.dual X.obj)
          (C.comp (C.tensorHom (C.id Z) X.ev) (C.rightUnitor Z)))) =
    C.comp (C.tensorHom (C.id X.dual) (C.braidInv X.obj Z))
      (C.comp (C.assocInv X.dual X.obj Z)
        (C.comp (C.tensorHom X.ev (C.id Z)) (C.leftUnitor Z))) := by
  have hhex := C.hexagon_right X.dual X.obj Z
  have hnat := C.braid_nat X.ev (C.id Z)
  have hnat' :
      C.comp (C.braid (C.tensorObj X.dual X.obj) Z) (C.comp (C.tensorHom (C.id Z) X.ev) (C.rightUnitor Z)) =
      C.comp (C.tensorHom X.ev (C.id Z)) (C.leftUnitor Z) := by
    rw [<- C.comp_assoc, <- hnat, C.comp_assoc, po1]
  apply pb4 C (C.tensorHom (C.id X.dual) (C.braid X.obj Z))
    (C.tensorHom (C.id X.dual) (C.braidInv X.obj Z))
    (by rw [<- C.tensor_comp, C.id_comp, C.braid_inv_right, C.tensor_id])
  rw [<- C.comp_assoc (C.tensorHom (C.id X.dual) (C.braid X.obj Z)) (C.tensorHom (C.id X.dual) (C.braidInv X.obj Z)), <- C.tensor_comp, C.id_comp, C.braid_inv_left, C.tensor_id, C.id_comp]
  rw [<- C.comp_assoc (C.assocInv X.dual Z X.obj), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.braid X.obj Z)), <- hhex]
  simp only [C.comp_assoc]
  rw [<- C.comp_assoc (C.assocInv Z X.dual X.obj), C.assoc_inv_right, C.id_comp, hnat']
private theorem pq6 (C : BraidedMonoidalCat) (Z : C.Obj) (X : DualizableObj C) :
    C.comp (C.tensorHom (C.id X.dual) (C.braid Z X.obj))
      (C.comp (C.assocInv X.dual X.obj Z)
        (C.comp (C.tensorHom X.ev (C.id Z)) (C.leftUnitor Z))) =
    C.comp (C.assocInv X.dual Z X.obj)
      (C.comp (C.tensorHom (C.braidInv Z X.dual) (C.id X.obj))
        (C.comp (C.assoc Z X.dual X.obj)
          (C.comp (C.tensorHom (C.id Z) X.ev) (C.rightUnitor Z)))) := by
  have hhex := C.hexagon_left Z X.dual X.obj
  have hnat := C.braid_nat (C.id Z) X.ev
  have hnat' :
      C.comp (C.braid Z (C.tensorObj X.dual X.obj)) (C.comp (C.tensorHom X.ev (C.id Z)) (C.leftUnitor Z)) =
      C.comp (C.tensorHom (C.id Z) X.ev) (C.rightUnitor Z) := by
    rw [<- C.comp_assoc, <- hnat, C.comp_assoc, pn5]
  have h1 :
      C.comp (C.tensorHom (C.braid Z X.dual) (C.id X.obj))
        (C.comp (C.assoc X.dual Z X.obj)
          (C.comp (C.tensorHom (C.id X.dual) (C.braid Z X.obj))
            (C.comp (C.assocInv X.dual X.obj Z)
              (C.comp (C.tensorHom X.ev (C.id Z)) (C.leftUnitor Z))))) =
      C.comp (C.assoc Z X.dual X.obj) (C.comp (C.tensorHom (C.id Z) X.ev) (C.rightUnitor Z)) := by
    rw [<- C.comp_assoc (C.assoc X.dual Z X.obj), <- C.comp_assoc (C.tensorHom (C.braid Z X.dual) _), <- hhex]
    simp only [C.comp_assoc]
    rw [<- C.comp_assoc (C.assoc X.dual X.obj Z), C.assoc_inv_left, C.id_comp, hnat']
  apply pb4 C (C.assoc X.dual Z X.obj) (C.assocInv X.dual Z X.obj) (C.assoc_inv_right _ _ _)
  rw [<- C.comp_assoc (C.assoc X.dual Z X.obj) (C.assocInv X.dual Z X.obj), C.assoc_inv_left, C.id_comp]
  apply pb4 C (C.tensorHom (C.braid Z X.dual) (C.id X.obj))
    (C.tensorHom (C.braidInv Z X.dual) (C.id X.obj))
    (by rw [<- C.tensor_comp, C.braid_inv_right, C.id_comp, C.tensor_id])
  rw [<- C.comp_assoc (C.tensorHom (C.braid Z X.dual) _) (C.tensorHom (C.braidInv Z X.dual) _), <- C.tensor_comp, C.braid_inv_left, C.id_comp, C.tensor_id, C.id_comp]
  exact h1
private theorem pz4 (C : BraidedMonoidalCat) (Z : C.Obj) (X : DualizableObj C) :
    C.comp (C.assocInv Z X.dual X.obj)
      (C.comp (C.tensorHom (C.braid Z X.dual) (C.id X.obj))
        (C.comp (C.assoc X.dual Z X.obj)
          (C.comp (C.tensorHom (C.id X.dual) (C.braid Z X.obj))
            (C.comp (C.assocInv X.dual X.obj Z)
              (C.comp (C.tensorHom X.ev (C.id Z)) (C.leftUnitor Z)))))) =
    C.comp (C.tensorHom (C.id Z) X.ev) (C.rightUnitor Z) := by
  rw [pq6 C Z X]
  rw [<- C.comp_assoc (C.assoc X.dual Z X.obj), C.assoc_inv_left, C.id_comp, <- C.comp_assoc (C.tensorHom (C.braid Z X.dual) _), <- C.tensor_comp, C.braid_inv_left, C.id_comp, C.tensor_id, C.id_comp,
    <- C.comp_assoc (C.assocInv Z X.dual X.obj), C.assoc_inv_right, C.id_comp]
private def pk1 (C : BraidedMonoidalCat) (X Y : DualizableObj C) : DualizableObj C where
  obj := C.tensorObj X.obj Y.obj
  dual := C.tensorObj Y.dual X.dual
  ev := C.comp (C.assoc Y.dual X.dual (C.tensorObj X.obj Y.obj))
    (C.comp (C.tensorHom (C.id Y.dual) (C.assocInv X.dual X.obj Y.obj))
      (C.comp (C.tensorHom (C.id Y.dual) (C.tensorHom X.ev (C.id Y.obj)))
        (C.comp (C.tensorHom (C.id Y.dual) (C.leftUnitor Y.obj)) Y.ev)))
  coev := C.comp X.coev
    (C.comp (C.tensorHom (C.id X.obj) (C.leftUnitorInv X.dual))
      (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom Y.coev (C.id X.dual)))
        (C.comp (C.tensorHom (C.id X.obj) (C.assoc Y.obj Y.dual X.dual))
          (C.assocInv X.obj Y.obj (C.tensorObj Y.dual X.dual)))))
  retract := C.comp (C.assoc X.obj Y.obj (C.tensorObj Y.dual X.dual))
    (C.comp (C.tensorHom (C.id X.obj) (C.assocInv Y.obj Y.dual X.dual))
      (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom Y.retract (C.id X.dual)))
        (C.comp (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual)) X.retract)))
  retract_coev := by
    simp only [C.comp_assoc]
    rw [<- C.comp_assoc (C.assocInv X.obj Y.obj _), C.assoc_inv_right, C.id_comp]
    rw [<- C.comp_assoc (C.tensorHom (C.id X.obj) (C.assoc Y.obj Y.dual X.dual)), <- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id, C.id_comp]
    rw [<- C.comp_assoc (C.tensorHom (C.id X.obj) (C.tensorHom Y.coev (C.id X.dual))), <- C.tensor_comp, C.id_comp, <- C.tensor_comp, Y.retract_coev, C.id_comp, C.tensor_id, C.tensor_id, C.id_comp]
    rw [<- C.comp_assoc (C.tensorHom (C.id X.obj) (C.leftUnitorInv X.dual)), <- C.tensor_comp, C.id_comp, C.leftUnitor_inv_right, C.tensor_id, C.id_comp, X.retract_coev]
  zig := by
    rw [pa1, pa1, pa1, pa1]
    simp only [C.comp_assoc]
    rw [<- C.comp_assoc (C.tensorHom (C.assocInv X.obj Y.obj _) _), <- pj2 C X.obj Y.obj (C.tensorObj Y.dual X.dual) (C.tensorObj X.obj Y.obj)]
    simp only [C.comp_assoc]
    have ha1 := pd6 C (C.id X.obj) (C.id Y.obj)
      (C.comp (C.assoc Y.dual X.dual (C.tensorObj X.obj Y.obj))
        (C.comp (C.tensorHom (C.id Y.dual) (C.assocInv X.dual X.obj Y.obj))
          (C.comp (C.tensorHom (C.id Y.dual) (C.tensorHom X.ev (C.id Y.obj)))
            (C.comp (C.tensorHom (C.id Y.dual) (C.leftUnitor Y.obj)) Y.ev))))
    rw [C.tensor_id] at ha1
    rw [<- C.comp_assoc (C.assocInv X.obj Y.obj _), <- ha1, C.comp_assoc]
    have hrt :
        C.comp (C.assocInv X.obj Y.obj C.tensorUnit) (C.rightUnitor (C.tensorObj X.obj Y.obj)) =
        C.tensorHom (C.id X.obj) (C.rightUnitor Y.obj) := by
      apply pb4 C (C.assoc X.obj Y.obj C.tensorUnit) (C.assocInv X.obj Y.obj C.tensorUnit)
        (C.assoc_inv_right _ _ _)
      rw [<- C.comp_assoc, C.assoc_inv_left, C.id_comp, pi8 C X.obj Y.obj]
    rw [hrt]
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) (C.assoc Y.obj Y.dual X.dual)) _), C.assoc_nat (C.id X.obj) (C.assoc Y.obj Y.dual X.dual) (C.id (C.tensorObj X.obj Y.obj)), C.comp_assoc]
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) (C.tensorHom Y.coev (C.id X.dual))) _), C.assoc_nat (C.id X.obj) (C.tensorHom Y.coev (C.id X.dual)) (C.id (C.tensorObj X.obj Y.obj)), C.comp_assoc]
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) (C.leftUnitorInv X.dual)) _), C.assoc_nat (C.id X.obj) (C.leftUnitorInv X.dual) (C.id (C.tensorObj X.obj Y.obj)), C.comp_assoc]
    have hInner :
        C.comp (C.tensorHom (C.leftUnitorInv X.dual) (C.id (C.tensorObj X.obj Y.obj)))
          (C.comp (C.tensorHom (C.tensorHom Y.coev (C.id X.dual)) (C.id (C.tensorObj X.obj Y.obj)))
            (C.comp (C.tensorHom (C.assoc Y.obj Y.dual X.dual) (C.id (C.tensorObj X.obj Y.obj)))
              (C.comp (C.assoc Y.obj (C.tensorObj Y.dual X.dual) (C.tensorObj X.obj Y.obj))
                (C.comp (C.tensorHom (C.id Y.obj)
                    (C.comp (C.assoc Y.dual X.dual (C.tensorObj X.obj Y.obj))
                      (C.comp (C.tensorHom (C.id Y.dual) (C.assocInv X.dual X.obj Y.obj))
                        (C.comp (C.tensorHom (C.id Y.dual) (C.tensorHom X.ev (C.id Y.obj)))
                          (C.comp (C.tensorHom (C.id Y.dual) (C.leftUnitor Y.obj)) Y.ev)))))
                  (C.rightUnitor Y.obj))))) =
        C.comp (C.assocInv X.dual X.obj Y.obj)
          (C.comp (C.tensorHom X.ev (C.id Y.obj)) (C.leftUnitor Y.obj)) := by
      rw [pa0, pa0, pa0, pa0]
      simp only [C.comp_assoc]
      rw [<- C.comp_assoc (C.assoc Y.obj (C.tensorObj Y.dual X.dual) _), <- C.comp_assoc (C.tensorHom (C.assoc Y.obj Y.dual X.dual) _), C.pentagon Y.obj Y.dual X.dual (C.tensorObj X.obj Y.obj)]
      simp only [C.comp_assoc]
      have hnat1 := C.assoc_nat (C.id Y.obj) (C.id Y.dual)
        (C.comp (C.assocInv X.dual X.obj Y.obj)
          (C.comp (C.tensorHom X.ev (C.id Y.obj)) (C.leftUnitor Y.obj)))
      rw [C.tensor_id] at hnat1
      have hf_eq :
          C.comp (C.tensorHom (C.id Y.obj) (C.tensorHom (C.id Y.dual) (C.assocInv X.dual X.obj Y.obj)))
            (C.comp (C.tensorHom (C.id Y.obj) (C.tensorHom (C.id Y.dual) (C.tensorHom X.ev (C.id Y.obj))))
              (C.tensorHom (C.id Y.obj) (C.tensorHom (C.id Y.dual) (C.leftUnitor Y.obj)))) =
          C.tensorHom (C.id Y.obj) (C.tensorHom (C.id Y.dual)
            (C.comp (C.assocInv X.dual X.obj Y.obj)
              (C.comp (C.tensorHom X.ev (C.id Y.obj)) (C.leftUnitor Y.obj)))) := by
        rw [pa0, pa0, pa0, pa0]
      rw [<- C.comp_assoc (C.tensorHom (C.id Y.obj) (C.tensorHom (C.id Y.dual) (C.tensorHom X.ev (C.id Y.obj)))), <- C.comp_assoc (C.tensorHom (C.id Y.obj) (C.tensorHom (C.id Y.dual) (C.assocInv X.dual X.obj Y.obj))), hf_eq]
      rw [<- C.comp_assoc (C.assoc Y.obj Y.dual _), <- hnat1, C.comp_assoc]
      have ha_coev := C.assoc_nat Y.coev (C.id X.dual) (C.id (C.tensorObj X.obj Y.obj))
      rw [C.tensor_id] at ha_coev
      rw [<- C.comp_assoc (C.tensorHom (C.tensorHom Y.coev (C.id X.dual)) _), ha_coev, C.comp_assoc]
      rw [<- C.comp_assoc (C.tensorHom Y.coev _), <- C.tensor_comp, C.comp_id, C.id_comp]
      have hl1 :
          C.comp (C.tensorHom (C.leftUnitorInv X.dual) (C.id (C.tensorObj X.obj Y.obj)))
            (C.assoc C.tensorUnit X.dual (C.tensorObj X.obj Y.obj)) =
          C.leftUnitorInv (C.tensorObj X.dual (C.tensorObj X.obj Y.obj)) := by
        apply pb0 C (C.leftUnitor (C.tensorObj X.dual (C.tensorObj X.obj Y.obj)))
          (C.leftUnitorInv (C.tensorObj X.dual (C.tensorObj X.obj Y.obj))) (C.leftUnitor_inv_left _)
        rw [C.leftUnitor_inv_right, C.comp_assoc, pd2 C X.dual (C.tensorObj X.obj Y.obj), <- C.tensor_comp, C.leftUnitor_inv_right, C.id_comp, C.tensor_id]
      rw [<- C.comp_assoc (C.tensorHom (C.leftUnitorInv X.dual) _), hl1]
      have hsplit :
          C.tensorHom Y.coev
            (C.comp (C.assocInv X.dual X.obj Y.obj)
              (C.comp (C.tensorHom X.ev (C.id Y.obj)) (C.leftUnitor Y.obj))) =
          C.comp (C.tensorHom (C.id C.tensorUnit)
              (C.comp (C.assocInv X.dual X.obj Y.obj)
                (C.comp (C.tensorHom X.ev (C.id Y.obj)) (C.leftUnitor Y.obj))))
            (C.tensorHom Y.coev (C.id Y.obj)) := by
        rw [<- C.tensor_comp, C.id_comp, C.comp_id]
      rw [hsplit, <- C.comp_assoc (C.leftUnitorInv _), <- C.comp_assoc (C.leftUnitorInv _), <- pw9 C _, C.comp_assoc, C.comp_assoc, C.comp_assoc, Y.zig, C.comp_id]
    have hInner_l :
        C.comp (C.tensorHom (C.id X.obj) (C.tensorHom (C.leftUnitorInv X.dual) (C.id (C.tensorObj X.obj Y.obj))))
          (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom (C.tensorHom Y.coev (C.id X.dual)) (C.id (C.tensorObj X.obj Y.obj))))
            (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom (C.assoc Y.obj Y.dual X.dual) (C.id (C.tensorObj X.obj Y.obj))))
              (C.comp (C.tensorHom (C.id X.obj) (C.assoc Y.obj (C.tensorObj Y.dual X.dual) (C.tensorObj X.obj Y.obj)))
                (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom (C.id Y.obj)
                    (C.comp (C.assoc Y.dual X.dual (C.tensorObj X.obj Y.obj))
                      (C.comp (C.tensorHom (C.id Y.dual) (C.assocInv X.dual X.obj Y.obj))
                        (C.comp (C.tensorHom (C.id Y.dual) (C.tensorHom X.ev (C.id Y.obj)))
                          (C.comp (C.tensorHom (C.id Y.dual) (C.leftUnitor Y.obj)) Y.ev))))))
                  (C.tensorHom (C.id X.obj) (C.rightUnitor Y.obj)))))) =
        C.tensorHom (C.id X.obj)
          (C.comp (C.assocInv X.dual X.obj Y.obj)
            (C.comp (C.tensorHom X.ev (C.id Y.obj)) (C.leftUnitor Y.obj))) := by
      rw [<- hInner]
      simp only [pa0, C.comp_assoc]
    rw [hInner_l]
    rw [pa0, pa0]
    have hl2 :
        C.comp (C.leftUnitorInv (C.tensorObj X.obj Y.obj))
          (C.tensorHom X.coev (C.id (C.tensorObj X.obj Y.obj))) =
        C.comp (C.tensorHom (C.comp (C.leftUnitorInv X.obj) (C.tensorHom X.coev (C.id X.obj))) (C.id Y.obj))
          (C.assoc (C.tensorObj X.obj X.dual) X.obj Y.obj) := by
      rw [pa1, C.comp_assoc]
      have ha := C.assoc_nat X.coev (C.id X.obj) (C.id Y.obj)
      rw [C.tensor_id] at ha
      rw [ha, <- C.comp_assoc, <- pp7 C X.obj Y.obj, C.comp_assoc (C.leftUnitorInv _), C.assoc_inv_right, C.comp_id]
    rw [<- C.comp_assoc (C.leftUnitorInv _), hl2]
    simp only [C.comp_assoc]
    have hp' :
        C.comp (C.assoc (C.tensorObj X.obj X.dual) X.obj Y.obj)
          (C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj Y.obj))
            (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj Y.obj))) =
        C.comp (C.tensorHom (C.assoc X.obj X.dual X.obj) (C.id Y.obj))
          (C.assoc X.obj (C.tensorObj X.dual X.obj) Y.obj) := by
      rw [<- C.comp_assoc (C.assoc (C.tensorObj X.obj X.dual) X.obj Y.obj), <- C.pentagon X.obj X.dual X.obj Y.obj, C.comp_assoc, C.comp_assoc, <- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id, C.comp_id]
    rw [<- C.comp_assoc (C.assoc X.obj X.dual (C.tensorObj X.obj Y.obj)), <- C.comp_assoc (C.assoc (C.tensorObj X.obj X.dual) X.obj Y.obj), hp']
    simp only [C.comp_assoc]
    rw [<- C.comp_assoc (C.assoc X.obj (C.tensorObj X.dual X.obj) Y.obj), <- C.assoc_nat (C.id X.obj) X.ev (C.id Y.obj), C.comp_assoc, C.triangle X.obj Y.obj]
    simp only [<- C.comp_assoc, <- pa1]
    simp only [C.comp_assoc]
    rw [X.zig, C.tensor_id]
  zag := by
    let f : C.Hom X.dual (C.tensorObj Y.obj (C.tensorObj Y.dual X.dual)) :=
      C.comp (C.leftUnitorInv X.dual)
        (C.comp (C.tensorHom Y.coev (C.id X.dual)) (C.assoc Y.obj Y.dual X.dual))
    have hcoev :
        C.comp X.coev
          (C.comp (C.tensorHom (C.id X.obj) (C.leftUnitorInv X.dual))
            (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom Y.coev (C.id X.dual)))
              (C.comp (C.tensorHom (C.id X.obj) (C.assoc Y.obj Y.dual X.dual))
                (C.assocInv X.obj Y.obj (C.tensorObj Y.dual X.dual))))) =
        C.comp (C.comp X.coev (C.tensorHom (C.id X.obj) f))
          (C.assocInv X.obj Y.obj (C.tensorObj Y.dual X.dual)) := by
      dsimp [f]
      rw [pa0, pa0]
      simp only [C.comp_assoc]
    rw [hcoev]
    rw [pa0, pa0]
    rw [pa1, pa1, pa1, pa1]
    simp only [C.comp_assoc]
    have hX :
        C.comp (C.rightUnitorInv (C.tensorObj Y.dual X.dual))
          (C.comp (C.tensorHom (C.id (C.tensorObj Y.dual X.dual)) X.coev)
            (C.comp (C.tensorHom (C.id (C.tensorObj Y.dual X.dual)) (C.tensorHom (C.id X.obj) f))
              (C.comp (C.tensorHom (C.id (C.tensorObj Y.dual X.dual)) (C.assocInv X.obj Y.obj (C.tensorObj Y.dual X.dual)))
                (C.comp (C.assocInv (C.tensorObj Y.dual X.dual) (C.tensorObj X.obj Y.obj) (C.tensorObj Y.dual X.dual))
                  (C.comp (C.tensorHom (C.assoc Y.dual X.dual (C.tensorObj X.obj Y.obj)) (C.id (C.tensorObj Y.dual X.dual)))
                    (C.comp (C.tensorHom (C.tensorHom (C.id Y.dual) (C.assocInv X.dual X.obj Y.obj)) (C.id (C.tensorObj Y.dual X.dual)))
                      (C.comp (C.tensorHom (C.tensorHom (C.id Y.dual) (C.tensorHom X.ev (C.id Y.obj))) (C.id (C.tensorObj Y.dual X.dual)))
                        (C.tensorHom (C.tensorHom (C.id Y.dual) (C.leftUnitor Y.obj)) (C.id (C.tensorObj Y.dual X.dual)))))))))) =
        C.comp (C.tensorHom (C.id Y.dual) f)
          (C.assocInv Y.dual Y.obj (C.tensorObj Y.dual X.dual)) := by
      have hmid :
          C.comp (C.tensorHom (C.id (C.tensorObj Y.dual X.dual)) (C.assocInv X.obj Y.obj (C.tensorObj Y.dual X.dual)))
            (C.comp (C.assocInv (C.tensorObj Y.dual X.dual) (C.tensorObj X.obj Y.obj) (C.tensorObj Y.dual X.dual))
              (C.comp (C.tensorHom (C.assoc Y.dual X.dual (C.tensorObj X.obj Y.obj)) (C.id (C.tensorObj Y.dual X.dual)))
                (C.comp (C.tensorHom (C.tensorHom (C.id Y.dual) (C.assocInv X.dual X.obj Y.obj)) (C.id (C.tensorObj Y.dual X.dual)))
                  (C.comp (C.tensorHom (C.tensorHom (C.id Y.dual) (C.tensorHom X.ev (C.id Y.obj))) (C.id (C.tensorObj Y.dual X.dual)))
                    (C.tensorHom (C.tensorHom (C.id Y.dual) (C.leftUnitor Y.obj)) (C.id (C.tensorObj Y.dual X.dual))))))) =
          C.comp (C.assoc Y.dual X.dual (C.tensorObj X.obj (C.tensorObj Y.obj (C.tensorObj Y.dual X.dual))))
            (C.comp (C.tensorHom (C.id Y.dual)
                (C.comp (C.assocInv X.dual X.obj (C.tensorObj Y.obj (C.tensorObj Y.dual X.dual)))
                  (C.comp (C.tensorHom X.ev (C.id (C.tensorObj Y.obj (C.tensorObj Y.dual X.dual))))
                    (C.leftUnitor (C.tensorObj Y.obj (C.tensorObj Y.dual X.dual))))))
              (C.assocInv Y.dual Y.obj (C.tensorObj Y.dual X.dual))) := by
        apply pb0 C (C.assoc Y.dual Y.obj (C.tensorObj Y.dual X.dual))
          (C.assocInv Y.dual Y.obj (C.tensorObj Y.dual X.dual)) (C.assoc_inv_left _ _ _)
        simp only [C.comp_assoc]
        rw [C.assoc_inv_right, C.comp_id]
        rw [C.assoc_nat (C.id Y.dual) (C.leftUnitor Y.obj) (C.id (C.tensorObj Y.dual X.dual))]
        rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id Y.dual) (C.tensorHom X.ev (C.id Y.obj))) _), C.assoc_nat (C.id Y.dual) (C.tensorHom X.ev (C.id Y.obj)) (C.id (C.tensorObj Y.dual X.dual)), C.comp_assoc]
        rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id Y.dual) (C.assocInv X.dual X.obj Y.obj)) _), C.assoc_nat (C.id Y.dual) (C.assocInv X.dual X.obj Y.obj) (C.id (C.tensorObj Y.dual X.dual)), C.comp_assoc]
        have hstep1 :
            C.comp (C.tensorHom (C.assoc Y.dual X.dual (C.tensorObj X.obj Y.obj)) (C.id (C.tensorObj Y.dual X.dual)))
              (C.assoc Y.dual (C.tensorObj X.dual (C.tensorObj X.obj Y.obj)) (C.tensorObj Y.dual X.dual)) =
            C.comp (C.assoc (C.tensorObj Y.dual X.dual) (C.tensorObj X.obj Y.obj) (C.tensorObj Y.dual X.dual))
              (C.comp (C.assoc Y.dual X.dual (C.tensorObj (C.tensorObj X.obj Y.obj) (C.tensorObj Y.dual X.dual)))
                (C.tensorHom (C.id Y.dual) (C.assocInv X.dual (C.tensorObj X.obj Y.obj) (C.tensorObj Y.dual X.dual)))) := by
          apply pb0 C (C.tensorHom (C.id Y.dual) (C.assoc X.dual (C.tensorObj X.obj Y.obj) (C.tensorObj Y.dual X.dual)))
            (C.tensorHom (C.id Y.dual) (C.assocInv X.dual (C.tensorObj X.obj Y.obj) (C.tensorObj Y.dual X.dual)))
            (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
          rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, <- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
          exact C.pentagon Y.dual X.dual (C.tensorObj X.obj Y.obj) (C.tensorObj Y.dual X.dual)
        rw [<- C.comp_assoc (C.tensorHom (C.assoc Y.dual X.dual _) _), hstep1]
        simp only [C.comp_assoc]
        rw [<- C.comp_assoc (C.assocInv (C.tensorObj Y.dual X.dual) _ _), C.assoc_inv_right, C.id_comp]
        have ha1 := C.assoc_nat (C.id Y.dual) (C.id X.dual) (C.assocInv X.obj Y.obj (C.tensorObj Y.dual X.dual))
        rw [C.tensor_id] at ha1
        rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj Y.dual X.dual)) _), ha1, C.comp_assoc]
        congr 1
        rw [pa0, pa0]
        simp only [<- C.tensor_comp, C.id_comp]
        congr 1
        rw [pa1, pa1]
        rw [<- C.comp_assoc (C.assocInv X.dual (C.tensorObj X.obj Y.obj) _), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assocInv X.obj Y.obj _)), <- pi3 C X.dual X.obj Y.obj (C.tensorObj Y.dual X.dual)]
        simp only [C.comp_assoc]
        rw [<- C.comp_assoc (C.assocInv (C.tensorObj X.dual X.obj) Y.obj _), <- pd6 C X.ev (C.id Y.obj) (C.id (C.tensorObj Y.dual X.dual)), C.tensor_id, C.comp_assoc]
        have hlt :
            C.comp (C.assocInv C.tensorUnit Y.obj (C.tensorObj Y.dual X.dual))
              (C.tensorHom (C.leftUnitor Y.obj) (C.id (C.tensorObj Y.dual X.dual))) =
            C.leftUnitor (C.tensorObj Y.obj (C.tensorObj Y.dual X.dual)) := by
          rw [<- pd2 C Y.obj (C.tensorObj Y.dual X.dual), <- C.comp_assoc, C.assoc_inv_right, C.id_comp]
        rw [hlt]
      rw [hmid]
      have ha2 := C.assoc_nat (C.id Y.dual) (C.id X.dual) (C.tensorHom (C.id X.obj) f)
      rw [C.tensor_id] at ha2
      have ha3 := C.assoc_nat (C.id Y.dual) (C.id X.dual) X.coev
      rw [C.tensor_id] at ha3
      rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj Y.dual X.dual)) (C.tensorHom (C.id X.obj) f)), ha2, C.comp_assoc]
      rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj Y.dual X.dual)) X.coev), ha3, C.comp_assoc]
      have hrt :
          C.comp (C.rightUnitorInv (C.tensorObj Y.dual X.dual)) (C.assoc Y.dual X.dual C.tensorUnit) =
          C.tensorHom (C.id Y.dual) (C.rightUnitorInv X.dual) := by
        apply pb0 C (C.tensorHom (C.id Y.dual) (C.rightUnitor X.dual))
          (C.tensorHom (C.id Y.dual) (C.rightUnitorInv X.dual))
          (by rw [<- C.tensor_comp, C.id_comp, C.rightUnitor_inv_left, C.tensor_id])
        rw [C.comp_assoc, pi8 C Y.dual X.dual, C.rightUnitor_inv_right, <- C.tensor_comp, C.id_comp, C.rightUnitor_inv_right, C.tensor_id]
      rw [<- C.comp_assoc (C.rightUnitorInv _), hrt]
      rw [<- C.comp_assoc (C.tensorHom (C.id Y.dual) (C.tensorHom (C.id X.dual) (C.tensorHom (C.id X.obj) f))), <- C.comp_assoc (C.tensorHom (C.id Y.dual) (C.tensorHom (C.id X.dual) X.coev)),
        <- C.comp_assoc (C.tensorHom (C.id Y.dual) (C.rightUnitorInv X.dual))]
      congr 1
      rw [<- C.tensor_comp, C.id_comp, <- C.tensor_comp, C.id_comp, <- C.tensor_comp, C.id_comp]
      congr 1
      rw [<- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.id X.obj) f)), pd6 C (C.id X.dual) (C.id X.obj) f, C.tensor_id, C.comp_assoc, <- C.comp_assoc (C.tensorHom (C.id (C.tensorObj X.dual X.obj)) f),
        <- C.tensor_comp, C.id_comp, C.comp_id]
      have hsplit :
          C.tensorHom X.ev f =
          C.comp (C.tensorHom X.ev (C.id X.dual)) (C.tensorHom (C.id C.tensorUnit) f) := by
        rw [<- C.tensor_comp, C.comp_id, C.id_comp]
      rw [hsplit, C.comp_assoc, C.leftUnitor_nat f]
      have hzag := congrArg (fun g => C.comp g f) X.zag
      simp only [C.comp_assoc] at hzag
      rw [hzag, C.id_comp]
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id Y.dual) (C.leftUnitor Y.obj)) _) (C.tensorHom Y.ev _)]
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id Y.dual) (C.tensorHom X.ev (C.id Y.obj))) _), <- C.comp_assoc (C.tensorHom (C.tensorHom (C.id Y.dual) (C.assocInv X.dual X.obj Y.obj)) _),
      <- C.comp_assoc (C.tensorHom (C.assoc Y.dual X.dual (C.tensorObj X.obj Y.obj)) _), <- C.comp_assoc (C.assocInv (C.tensorObj Y.dual X.dual) _ _),
      <- C.comp_assoc (C.tensorHom (C.id (C.tensorObj Y.dual X.dual)) (C.assocInv X.obj Y.obj _)), <- C.comp_assoc (C.tensorHom (C.id (C.tensorObj Y.dual X.dual)) (C.tensorHom (C.id X.obj) f)),
      <- C.comp_assoc (C.tensorHom (C.id (C.tensorObj Y.dual X.dual)) X.coev), <- C.comp_assoc (C.rightUnitorInv _)]
    have hX' :
        C.comp (C.rightUnitorInv (C.tensorObj Y.dual X.dual))
          (C.comp (C.tensorHom (C.id (C.tensorObj Y.dual X.dual)) X.coev)
            (C.comp (C.tensorHom (C.id (C.tensorObj Y.dual X.dual)) (C.tensorHom (C.id X.obj) f))
              (C.comp (C.tensorHom (C.id (C.tensorObj Y.dual X.dual)) (C.assocInv X.obj Y.obj (C.tensorObj Y.dual X.dual)))
                (C.comp (C.assocInv (C.tensorObj Y.dual X.dual) (C.tensorObj X.obj Y.obj) (C.tensorObj Y.dual X.dual))
                  (C.comp (C.tensorHom (C.assoc Y.dual X.dual (C.tensorObj X.obj Y.obj)) (C.id (C.tensorObj Y.dual X.dual)))
                    (C.comp (C.tensorHom (C.tensorHom (C.id Y.dual) (C.assocInv X.dual X.obj Y.obj)) (C.id (C.tensorObj Y.dual X.dual)))
                      (C.comp (C.tensorHom (C.tensorHom (C.id Y.dual) (C.tensorHom X.ev (C.id Y.obj))) (C.id (C.tensorObj Y.dual X.dual)))
                        (C.comp (C.tensorHom (C.tensorHom (C.id Y.dual) (C.leftUnitor Y.obj)) (C.id (C.tensorObj Y.dual X.dual)))
                          (C.comp (C.tensorHom Y.ev (C.id (C.tensorObj Y.dual X.dual)))
                            (C.leftUnitor (C.tensorObj Y.dual X.dual))))))))))) =
        C.comp (C.comp (C.tensorHom (C.id Y.dual) f) (C.assocInv Y.dual Y.obj (C.tensorObj Y.dual X.dual)))
          (C.comp (C.tensorHom Y.ev (C.id (C.tensorObj Y.dual X.dual))) (C.leftUnitor (C.tensorObj Y.dual X.dual))) := by
      rw [<- hX]; simp only [C.comp_assoc]
    simp only [C.comp_assoc]
    rw [hX']
    dsimp [f]
    rw [pa0, pa0]
    simp only [C.comp_assoc]
    have htri :
        C.tensorHom (C.id Y.dual) (C.leftUnitorInv X.dual) =
        C.comp (C.tensorHom (C.rightUnitorInv Y.dual) (C.id X.dual))
          (C.assoc Y.dual C.tensorUnit X.dual) := by
      apply pb0 C (C.tensorHom (C.id Y.dual) (C.leftUnitor X.dual))
        (C.tensorHom (C.id Y.dual) (C.leftUnitorInv X.dual))
        (by rw [<- C.tensor_comp, C.id_comp, C.leftUnitor_inv_left, C.tensor_id])
      rw [<- C.tensor_comp, C.id_comp, C.leftUnitor_inv_right, C.tensor_id, C.comp_assoc, C.triangle Y.dual X.dual, <- C.tensor_comp, C.rightUnitor_inv_right, C.id_comp, C.tensor_id]
    rw [htri, C.comp_assoc]
    have ha4 := C.assoc_nat (C.id Y.dual) Y.coev (C.id X.dual)
    rw [<- C.comp_assoc (C.assoc Y.dual C.tensorUnit X.dual), <- ha4, C.comp_assoc]
    have hp3 :
        C.comp (C.assoc Y.dual (C.tensorObj Y.obj Y.dual) X.dual)
          (C.comp (C.tensorHom (C.id Y.dual) (C.assoc Y.obj Y.dual X.dual))
            (C.assocInv Y.dual Y.obj (C.tensorObj Y.dual X.dual))) =
        C.comp (C.tensorHom (C.assocInv Y.dual Y.obj Y.dual) (C.id X.dual))
          (C.assoc (C.tensorObj Y.dual Y.obj) Y.dual X.dual) := by
      apply pb4 C (C.tensorHom (C.assoc Y.dual Y.obj Y.dual) (C.id X.dual))
        (C.tensorHom (C.assocInv Y.dual Y.obj Y.dual) (C.id X.dual))
        (by rw [<- C.tensor_comp, C.assoc_inv_right, C.id_comp, C.tensor_id])
      rw [<- C.comp_assoc (C.tensorHom (C.assoc Y.dual Y.obj Y.dual) _) (C.tensorHom (C.assocInv Y.dual Y.obj Y.dual) _), <- C.tensor_comp, C.assoc_inv_left, C.id_comp, C.tensor_id, C.id_comp]
      rw [<- C.comp_assoc (C.assoc Y.dual (C.tensorObj Y.obj Y.dual) X.dual), <- C.comp_assoc (C.tensorHom (C.assoc Y.dual Y.obj Y.dual) _), C.pentagon Y.dual Y.obj Y.dual X.dual, C.comp_assoc, C.assoc_inv_left, C.comp_id]
    rw [<- C.comp_assoc (C.tensorHom (C.id Y.dual) (C.assoc Y.obj Y.dual X.dual)), <- C.comp_assoc (C.assoc Y.dual (C.tensorObj Y.obj Y.dual) X.dual), hp3]
    simp only [C.comp_assoc]
    have ha5 := C.assoc_nat Y.ev (C.id Y.dual) (C.id X.dual)
    rw [C.tensor_id] at ha5
    rw [<- C.comp_assoc (C.assoc (C.tensorObj Y.dual Y.obj) Y.dual X.dual), <- ha5, C.comp_assoc, pd2 C Y.dual X.dual]
    simp only [<- C.comp_assoc, <- pa1]
    simp only [C.comp_assoc]
    rw [Y.zag, C.tensor_id]
private theorem pt3 (C : BraidedMonoidalCat) (X Y Z : C.Obj) :
    C.comp (C.assoc Z X Y)
      (C.comp (C.braidInv (C.tensorObj X Y) Z) (C.assoc X Y Z)) =
    C.comp (C.tensorHom (C.braidInv X Z) (C.id Y))
      (C.comp (C.assoc X Z Y) (C.tensorHom (C.id X) (C.braidInv Y Z))) := by
  apply pb4 C
    (C.comp (C.tensorHom (C.id X) (C.braid Y Z))
      (C.comp (C.assocInv X Z Y) (C.tensorHom (C.braid X Z) (C.id Y))))
    (C.comp (C.tensorHom (C.braidInv X Z) (C.id Y))
      (C.comp (C.assoc X Z Y) (C.tensorHom (C.id X) (C.braidInv Y Z))))
    (by
      simp only [C.comp_assoc]
      rw [<- C.comp_assoc (C.tensorHom (C.id X) (C.braidInv Y Z)), <- C.tensor_comp, C.id_comp, C.braid_inv_right, C.tensor_id, C.id_comp, <- C.comp_assoc (C.assoc X Z Y), C.assoc_inv_left, C.id_comp,
        <- C.tensor_comp, C.braid_inv_right, C.id_comp, C.tensor_id])
  have hL :
      C.comp (C.comp (C.tensorHom (C.id X) (C.braid Y Z))
          (C.comp (C.assocInv X Z Y) (C.tensorHom (C.braid X Z) (C.id Y))))
        (C.comp (C.assoc Z X Y)
          (C.comp (C.braidInv (C.tensorObj X Y) Z) (C.assoc X Y Z))) =
      C.id (C.tensorObj X (C.tensorObj Y Z)) := by
    rw [<- C.hexagon_right X Y Z]
    simp only [C.comp_assoc]
    rw [<- C.comp_assoc (C.assocInv Z X Y), C.assoc_inv_right, C.id_comp, <- C.comp_assoc (C.braid (C.tensorObj X Y) Z), C.braid_inv_left, C.id_comp, C.assoc_inv_right]
  rw [hL]
  symm
  simp only [C.comp_assoc]
  rw [<- C.comp_assoc (C.tensorHom (C.braid X Z) (C.id Y)), <- C.tensor_comp, C.braid_inv_left, C.id_comp, C.tensor_id, C.id_comp, <- C.comp_assoc (C.assocInv X Z Y), C.assoc_inv_right, C.id_comp,
    <- C.tensor_comp, C.id_comp, C.braid_inv_left, C.tensor_id]
private theorem pu0 (C : BraidedMonoidalCat) (X Y Z : C.Obj) :
    C.comp (C.assocInv Y Z X)
      (C.comp (C.braidInv X (C.tensorObj Y Z)) (C.assocInv X Y Z)) =
    C.comp (C.tensorHom (C.id Y) (C.braidInv X Z))
      (C.comp (C.assocInv Y X Z) (C.tensorHom (C.braidInv X Y) (C.id Z))) := by
  apply pb4 C
    (C.comp (C.tensorHom (C.braid X Y) (C.id Z))
      (C.comp (C.assoc Y X Z) (C.tensorHom (C.id Y) (C.braid X Z))))
    (C.comp (C.tensorHom (C.id Y) (C.braidInv X Z))
      (C.comp (C.assocInv Y X Z) (C.tensorHom (C.braidInv X Y) (C.id Z))))
    (by
      simp only [C.comp_assoc]
      rw [<- C.comp_assoc (C.tensorHom (C.braidInv X Y) (C.id Z)), <- C.tensor_comp, C.braid_inv_right, C.id_comp, C.tensor_id, C.id_comp, <- C.comp_assoc (C.assocInv Y X Z), C.assoc_inv_right, C.id_comp,
        <- C.tensor_comp, C.id_comp, C.braid_inv_right, C.tensor_id])
  have hL :
      C.comp (C.comp (C.tensorHom (C.braid X Y) (C.id Z))
          (C.comp (C.assoc Y X Z) (C.tensorHom (C.id Y) (C.braid X Z))))
        (C.comp (C.assocInv Y Z X)
          (C.comp (C.braidInv X (C.tensorObj Y Z)) (C.assocInv X Y Z))) =
      C.id (C.tensorObj (C.tensorObj X Y) Z) := by
    rw [<- C.hexagon_left X Y Z]
    simp only [C.comp_assoc]
    rw [<- C.comp_assoc (C.assoc Y Z X), C.assoc_inv_left, C.id_comp, <- C.comp_assoc (C.braid X (C.tensorObj Y Z)), C.braid_inv_left, C.id_comp, C.assoc_inv_left]
  rw [hL]
  symm
  simp only [C.comp_assoc]
  rw [<- C.comp_assoc (C.tensorHom (C.id Y) (C.braid X Z)), <- C.tensor_comp, C.id_comp, C.braid_inv_left, C.tensor_id, C.id_comp, <- C.comp_assoc (C.assoc Y X Z), C.assoc_inv_left, C.id_comp,
    <- C.tensor_comp, C.braid_inv_left, C.id_comp, C.tensor_id]
private theorem pz5 (C : BraidedMonoidalCat) (Z : C.Obj) (Y : DualizableObj C) :
    C.comp (C.assocInv (C.tensorObj Y.obj Y.dual) Z (C.tensorObj Y.obj Y.dual))
      (C.comp (C.tensorHom (C.braid (C.tensorObj Y.obj Y.dual) Z) (C.id (C.tensorObj Y.obj Y.dual)))
        (C.comp (C.assoc Z (C.tensorObj Y.obj Y.dual) (C.tensorObj Y.obj Y.dual))
          (C.comp (C.tensorHom (C.id Z) (endAlgData C Y).mul)
            (C.comp (C.braidInv (C.tensorObj Y.obj Y.dual) Z) (C.assoc Y.obj Y.dual Z))))) =
    C.comp (C.tensorHom (C.id (C.tensorObj Y.obj Y.dual))
        (C.comp (C.braidInv (C.tensorObj Y.obj Y.dual) Z) (C.assoc Y.obj Y.dual Z)))
      (C.comp (C.assoc Y.obj Y.dual (C.tensorObj Y.obj (C.tensorObj Y.dual Z)))
        (C.comp (C.tensorHom (C.id Y.obj) (C.assocInv Y.dual Y.obj (C.tensorObj Y.dual Z)))
          (C.comp (C.tensorHom (C.id Y.obj) (C.tensorHom Y.ev (C.id (C.tensorObj Y.dual Z))))
            (C.tensorHom (C.id Y.obj) (C.leftUnitor (C.tensorObj Y.dual Z)))))) := by
  dsimp [endAlgData]
  have hbr1 :
      C.braid (C.tensorObj Y.obj Y.dual) Z =
      C.comp (C.assoc Y.obj Y.dual Z)
        (C.comp (C.tensorHom (C.id Y.obj) (C.braid Y.dual Z))
          (C.comp (C.assocInv Y.obj Z Y.dual)
            (C.comp (C.tensorHom (C.braid Y.obj Z) (C.id Y.dual)) (C.assoc Z Y.obj Y.dual)))) := by
    apply pb4 C (C.assocInv Y.obj Y.dual Z) (C.assoc Y.obj Y.dual Z) (C.assoc_inv_left _ _ _)
    rw [<- C.comp_assoc (C.assocInv Y.obj Y.dual Z), C.assoc_inv_right, C.id_comp]
    apply pb0 C (C.assocInv Z Y.obj Y.dual) (C.assoc Z Y.obj Y.dual) (C.assoc_inv_right _ _ _)
    simp only [C.comp_assoc]
    rw [C.assoc_inv_left, C.comp_id]
    exact C.hexagon_right Y.obj Y.dual Z
  have hbr2 :
      C.comp (C.braidInv (C.tensorObj Y.obj Y.dual) Z) (C.assoc Y.obj Y.dual Z) =
      C.comp (C.assocInv Z Y.obj Y.dual)
        (C.comp (C.tensorHom (C.braidInv Y.obj Z) (C.id Y.dual))
          (C.comp (C.assoc Y.obj Z Y.dual) (C.tensorHom (C.id Y.obj) (C.braidInv Y.dual Z)))) := by
    apply pb4 C (C.assoc Z Y.obj Y.dual) (C.assocInv Z Y.obj Y.dual) (C.assoc_inv_right _ _ _)
    rw [<- C.comp_assoc (C.assoc Z Y.obj Y.dual) (C.assocInv Z Y.obj Y.dual), C.assoc_inv_left, C.id_comp]
    exact pt3 C Y.obj Y.dual Z
  rw [hbr1, hbr2]
  rw [pa1, pa1, pa1, pa1]
  simp only [C.comp_assoc]
  have ha1 := pd6 C (C.id Z) (C.id Y.obj)
    (C.comp (C.assocInv Y.dual Y.obj Y.dual)
      (C.comp (C.tensorHom Y.ev (C.id Y.dual)) (C.leftUnitor Y.dual)))
  rw [C.tensor_id] at ha1
  have hstep1 :
      C.comp (C.tensorHom (C.assoc Z Y.obj Y.dual) (C.id (C.tensorObj Y.obj Y.dual)))
        (C.comp (C.assoc Z (C.tensorObj Y.obj Y.dual) (C.tensorObj Y.obj Y.dual))
          (C.comp (C.tensorHom (C.id Z)
              (C.comp (C.assoc Y.obj Y.dual (C.tensorObj Y.obj Y.dual))
                (C.comp (C.tensorHom (C.id Y.obj) (C.assocInv Y.dual Y.obj Y.dual))
                  (C.comp (C.tensorHom (C.id Y.obj) (C.tensorHom Y.ev (C.id Y.dual)))
                    (C.tensorHom (C.id Y.obj) (C.leftUnitor Y.dual))))))
            (C.assocInv Z Y.obj Y.dual))) =
      C.comp (C.assoc (C.tensorObj Z Y.obj) Y.dual (C.tensorObj Y.obj Y.dual))
        (C.tensorHom (C.id (C.tensorObj Z Y.obj))
          (C.comp (C.assocInv Y.dual Y.obj Y.dual)
            (C.comp (C.tensorHom Y.ev (C.id Y.dual)) (C.leftUnitor Y.dual)))) := by
    rw [pa0, pa0, pa0]
    simp only [C.comp_assoc]
    rw [<- C.comp_assoc (C.assoc Z (C.tensorObj Y.obj Y.dual) _), <- C.comp_assoc (C.tensorHom (C.assoc Z Y.obj Y.dual) _), C.pentagon Z Y.obj Y.dual (C.tensorObj Y.obj Y.dual)]
    simp only [C.comp_assoc]
    have hf :
        C.comp (C.tensorHom (C.id Z) (C.tensorHom (C.id Y.obj) (C.assocInv Y.dual Y.obj Y.dual)))
          (C.comp (C.tensorHom (C.id Z) (C.tensorHom (C.id Y.obj) (C.tensorHom Y.ev (C.id Y.dual))))
            (C.tensorHom (C.id Z) (C.tensorHom (C.id Y.obj) (C.leftUnitor Y.dual)))) =
        C.tensorHom (C.id Z) (C.tensorHom (C.id Y.obj)
          (C.comp (C.assocInv Y.dual Y.obj Y.dual)
            (C.comp (C.tensorHom Y.ev (C.id Y.dual)) (C.leftUnitor Y.dual)))) := by
      simp only [pa0]
    rw [<- C.comp_assoc (C.tensorHom (C.id Z) (C.tensorHom (C.id Y.obj) (C.tensorHom Y.ev (C.id Y.dual)))), <- C.comp_assoc (C.tensorHom (C.id Z) (C.tensorHom (C.id Y.obj) (C.assocInv Y.dual Y.obj Y.dual))), hf]
    rw [ha1, <- C.comp_assoc (C.assoc Z Y.obj _), C.assoc_inv_left, C.id_comp]
  rw [<- C.comp_assoc (C.tensorHom (C.id Z) _), <- C.comp_assoc (C.assoc Z (C.tensorObj Y.obj Y.dual) _), <- C.comp_assoc (C.tensorHom (C.assoc Z Y.obj Y.dual) _), hstep1]
  simp only [C.comp_assoc]
  have ha2 := C.assoc_nat (C.braid Y.obj Z) (C.id Y.dual) (C.id (C.tensorObj Y.obj Y.dual))
  rw [C.tensor_id] at ha2
  rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.braid Y.obj Z) (C.id Y.dual)) _), ha2, C.comp_assoc]
  have hcomm :
      C.comp (C.tensorHom (C.braid Y.obj Z) (C.id (C.tensorObj Y.dual (C.tensorObj Y.obj Y.dual))))
        (C.comp (C.tensorHom (C.id (C.tensorObj Z Y.obj))
            (C.comp (C.assocInv Y.dual Y.obj Y.dual)
              (C.comp (C.tensorHom Y.ev (C.id Y.dual)) (C.leftUnitor Y.dual))))
          (C.tensorHom (C.braidInv Y.obj Z) (C.id Y.dual))) =
      C.tensorHom (C.id (C.tensorObj Y.obj Z))
        (C.comp (C.assocInv Y.dual Y.obj Y.dual)
          (C.comp (C.tensorHom Y.ev (C.id Y.dual)) (C.leftUnitor Y.dual))) := by
    rw [<- C.tensor_comp, C.comp_id, C.id_comp, <- C.tensor_comp, C.braid_inv_left, C.id_comp]
  rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj Z Y.obj)) _), <- C.comp_assoc (C.tensorHom (C.braid Y.obj Z) _), hcomm]
  have ha3 := C.assoc_nat (C.id Y.obj) (C.id Z)
    (C.comp (C.assocInv Y.dual Y.obj Y.dual)
      (C.comp (C.tensorHom Y.ev (C.id Y.dual)) (C.leftUnitor Y.dual)))
  rw [C.tensor_id] at ha3
  rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj Y.obj Z)) _), ha3, C.comp_assoc]
  have hp1 :
      C.comp (C.tensorHom (C.assocInv Y.obj Z Y.dual) (C.id (C.tensorObj Y.obj Y.dual)))
        (C.comp (C.assoc (C.tensorObj Y.obj Z) Y.dual (C.tensorObj Y.obj Y.dual))
          (C.assoc Y.obj Z (C.tensorObj Y.dual (C.tensorObj Y.obj Y.dual)))) =
      C.comp (C.assoc Y.obj (C.tensorObj Z Y.dual) (C.tensorObj Y.obj Y.dual))
        (C.tensorHom (C.id Y.obj) (C.assoc Z Y.dual (C.tensorObj Y.obj Y.dual))) := by
    rw [<- C.pentagon Y.obj Z Y.dual (C.tensorObj Y.obj Y.dual), <- C.comp_assoc (C.tensorHom (C.assocInv Y.obj Z Y.dual) _), <- C.tensor_comp, C.assoc_inv_right, C.id_comp, C.tensor_id, C.id_comp]
  rw [<- C.comp_assoc (C.assoc (C.tensorObj Y.obj Z) Y.dual _), <- C.comp_assoc (C.tensorHom (C.assocInv Y.obj Z Y.dual) _), hp1]
  simp only [C.comp_assoc]
  rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id Y.obj) (C.braid Y.dual Z)) _), C.assoc_nat (C.id Y.obj) (C.braid Y.dual Z) (C.id (C.tensorObj Y.obj Y.dual)), C.comp_assoc]
  have hp2 :
      C.comp (C.assocInv (C.tensorObj Y.obj Y.dual) Z (C.tensorObj Y.obj Y.dual))
        (C.comp (C.tensorHom (C.assoc Y.obj Y.dual Z) (C.id (C.tensorObj Y.obj Y.dual)))
          (C.assoc Y.obj (C.tensorObj Y.dual Z) (C.tensorObj Y.obj Y.dual))) =
      C.comp (C.assoc Y.obj Y.dual (C.tensorObj Z (C.tensorObj Y.obj Y.dual)))
        (C.tensorHom (C.id Y.obj) (C.assocInv Y.dual Z (C.tensorObj Y.obj Y.dual))) := by
    apply pb0 C (C.tensorHom (C.id Y.obj) (C.assoc Y.dual Z (C.tensorObj Y.obj Y.dual)))
      (C.tensorHom (C.id Y.obj) (C.assocInv Y.dual Z (C.tensorObj Y.obj Y.dual)))
      (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
    rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, <- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
    rw [C.pentagon Y.obj Y.dual Z (C.tensorObj Y.obj Y.dual), <- C.comp_assoc (C.assocInv (C.tensorObj Y.obj Y.dual) _ _), C.assoc_inv_right, C.id_comp]
  rw [<- C.comp_assoc (C.tensorHom (C.assoc Y.obj Y.dual Z) _), <- C.comp_assoc (C.assocInv (C.tensorObj Y.obj Y.dual) _ _), hp2]
  simp only [C.comp_assoc]
  have ha4 := C.assoc_nat (C.id Y.obj) (C.id Y.dual) (C.comp (C.braidInv (C.tensorObj Y.obj Y.dual) Z) (C.assoc Y.obj Y.dual Z))
  rw [C.tensor_id, hbr2] at ha4
  rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj Y.obj Y.dual)) _), ha4, C.comp_assoc]
  congr 1
  have hInner :
      C.comp (C.assocInv Y.dual Z (C.tensorObj Y.obj Y.dual))
        (C.comp (C.tensorHom (C.braid Y.dual Z) (C.id (C.tensorObj Y.obj Y.dual)))
          (C.comp (C.assoc Z Y.dual (C.tensorObj Y.obj Y.dual))
            (C.comp (C.tensorHom (C.id Z)
                (C.comp (C.assocInv Y.dual Y.obj Y.dual)
                  (C.comp (C.tensorHom Y.ev (C.id Y.dual)) (C.leftUnitor Y.dual))))
              (C.braidInv Y.dual Z)))) =
      C.comp (C.tensorHom (C.id Y.dual) (C.comp (C.braidInv (C.tensorObj Y.obj Y.dual) Z) (C.assoc Y.obj Y.dual Z)))
        (C.comp (C.assocInv Y.dual Y.obj (C.tensorObj Y.dual Z))
          (C.comp (C.tensorHom Y.ev (C.id (C.tensorObj Y.dual Z))) (C.leftUnitor (C.tensorObj Y.dual Z)))) := by
    rw [hbr2]
    rw [pa0, pa0, pa0, pa0]
    simp only [C.comp_assoc]
    have hL :
        C.comp (C.assocInv Y.dual Z (C.tensorObj Y.obj Y.dual))
          (C.comp (C.tensorHom (C.braid Y.dual Z) (C.id (C.tensorObj Y.obj Y.dual)))
            (C.comp (C.assoc Z Y.dual (C.tensorObj Y.obj Y.dual))
              (C.comp (C.tensorHom (C.id Z) (C.assocInv Y.dual Y.obj Y.dual))
                (C.comp (C.tensorHom (C.id Z) (C.tensorHom Y.ev (C.id Y.dual)))
                  (C.comp (C.tensorHom (C.id Z) (C.leftUnitor Y.dual)) (C.braidInv Y.dual Z)))))) =
        C.comp (C.tensorHom (C.id Y.dual) (C.assocInv Z Y.obj Y.dual))
          (C.comp (C.assocInv Y.dual (C.tensorObj Z Y.obj) Y.dual)
            (C.comp (C.tensorHom
                (C.comp (C.assocInv Y.dual Z Y.obj)
                  (C.comp (C.tensorHom (C.braid Y.dual Z) (C.id Y.obj))
                    (C.comp (C.assoc Z Y.dual Y.obj)
                      (C.comp (C.tensorHom (C.id Z) Y.ev) (C.rightUnitor Z)))))
                (C.id Y.dual))
              (C.braidInv Y.dual Z))) := by
      rw [pa1, pa1, pa1, pa1]
      simp only [C.comp_assoc]
      rw [<- C.triangle Z Y.dual]
      simp only [C.comp_assoc]
      rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id Z) Y.ev) _), C.assoc_nat (C.id Z) Y.ev (C.id Y.dual), C.comp_assoc]
      have hp_a :
          C.comp (C.tensorHom (C.assoc Z Y.dual Y.obj) (C.id Y.dual))
            (C.assoc Z (C.tensorObj Y.dual Y.obj) Y.dual) =
          C.comp (C.assoc (C.tensorObj Z Y.dual) Y.obj Y.dual)
            (C.comp (C.assoc Z Y.dual (C.tensorObj Y.obj Y.dual))
              (C.tensorHom (C.id Z) (C.assocInv Y.dual Y.obj Y.dual))) := by
        apply pb0 C (C.tensorHom (C.id Z) (C.assoc Y.dual Y.obj Y.dual))
          (C.tensorHom (C.id Z) (C.assocInv Y.dual Y.obj Y.dual))
          (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
        rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, <- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
        exact C.pentagon Z Y.dual Y.obj Y.dual
      rw [<- C.comp_assoc (C.tensorHom (C.assoc Z Y.dual Y.obj) _), hp_a]
      simp only [C.comp_assoc]
      have ha_b := C.assoc_nat (C.braid Y.dual Z) (C.id Y.obj) (C.id Y.dual)
      rw [C.tensor_id] at ha_b
      rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.braid Y.dual Z) (C.id Y.obj)) _), ha_b, C.comp_assoc]
      rw [<- C.comp_assoc (C.assocInv Y.dual (C.tensorObj Z Y.obj) Y.dual), <- C.comp_assoc (C.tensorHom (C.id Y.dual) (C.assocInv Z Y.obj Y.dual)), <- pi3 C Y.dual Z Y.obj Y.dual, C.comp_assoc,
        <- C.comp_assoc (C.assocInv (C.tensorObj Y.dual Z) Y.obj Y.dual), C.assoc_inv_right, C.id_comp]
    rw [hL, pp8 C Z Y]
    rw [pa1, pa1, pa1]
    simp only [C.comp_assoc]
    have hbn2 :
        C.comp (C.tensorHom (C.leftUnitor Z) (C.id Y.dual)) (C.braidInv Y.dual Z) =
        C.comp (C.assoc C.tensorUnit Z Y.dual)
          (C.comp (C.tensorHom (C.id C.tensorUnit) (C.braidInv Y.dual Z))
            (C.leftUnitor (C.tensorObj Y.dual Z))) := by
      rw [C.leftUnitor_nat (C.braidInv Y.dual Z), <- C.comp_assoc, <- pd2 C Z Y.dual]
    rw [hbn2]
    have ha_ev2 := C.assoc_nat Y.ev (C.id Z) (C.id Y.dual)
    rw [C.tensor_id] at ha_ev2
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom Y.ev (C.id Z)) _), ha_ev2, C.comp_assoc]
    have hcomm2 :
        C.comp (C.tensorHom Y.ev (C.id (C.tensorObj Z Y.dual)))
          (C.tensorHom (C.id C.tensorUnit) (C.braidInv Y.dual Z)) =
        C.comp (C.tensorHom (C.id (C.tensorObj Y.dual Y.obj)) (C.braidInv Y.dual Z))
          (C.tensorHom Y.ev (C.id (C.tensorObj Y.dual Z))) := by
      rw [<- C.tensor_comp, <- C.tensor_comp, C.comp_id, C.id_comp, C.id_comp, C.comp_id]
    rw [<- C.comp_assoc (C.tensorHom Y.ev _), hcomm2, C.comp_assoc]
    have hp_b :
        C.comp (C.tensorHom (C.assocInv Y.dual Y.obj Z) (C.id Y.dual))
          (C.assoc (C.tensorObj Y.dual Y.obj) Z Y.dual) =
        C.comp (C.assoc Y.dual (C.tensorObj Y.obj Z) Y.dual)
          (C.comp (C.tensorHom (C.id Y.dual) (C.assoc Y.obj Z Y.dual))
            (C.assocInv Y.dual Y.obj (C.tensorObj Z Y.dual))) := by
      rw [<- pj2 C Y.dual Y.obj Z Y.dual]
    rw [<- C.comp_assoc (C.tensorHom (C.assocInv Y.dual Y.obj Z) _), hp_b]
    simp only [C.comp_assoc]
    have ha_b2 := pd6 C (C.id Y.dual) (C.id Y.obj) (C.braidInv Y.dual Z)
    rw [C.tensor_id] at ha_b2
    rw [<- C.comp_assoc (C.assocInv Y.dual Y.obj (C.tensorObj Z Y.dual)), <- ha_b2, C.comp_assoc]
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id Y.dual) (C.braidInv Y.obj Z)) _), C.assoc_nat (C.id Y.dual) (C.braidInv Y.obj Z) (C.id Y.dual), C.comp_assoc]
    rw [<- C.comp_assoc (C.assocInv Y.dual (C.tensorObj Z Y.obj) Y.dual), C.assoc_inv_right, C.id_comp, pa0, C.comp_assoc]
  rw [<- hbr2]
  rw [<- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0, hInner]
private theorem pr7 (C : BraidedMonoidalCat) (X Y : DualizableObj C) :
    let U := C.tensorObj X.obj X.dual
    let V := C.tensorObj Y.obj Y.dual
    let W := C.tensorObj Y.dual X.dual
    let Z := C.tensorObj X.obj Y.obj
    C.comp (C.assoc X.dual V (C.tensorObj U V))
      (C.comp (C.tensorHom (C.id X.dual) (C.assocInv V U V))
        (C.comp (C.tensorHom (C.id X.dual) (C.tensorHom (C.braid V U) (C.id V)))
          (C.comp (C.tensorHom (C.id X.dual) (C.assoc U V V))
            (C.comp (C.assocInv X.dual U (C.tensorObj V V))
              (C.comp (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id (C.tensorObj V V)))
                (C.comp (C.tensorHom (C.tensorHom X.ev (C.id X.dual)) (C.id (C.tensorObj V V)))
                  (C.comp (C.tensorHom (C.leftUnitor X.dual) (C.id (C.tensorObj V V)))
                    (C.comp (C.tensorHom (C.id X.dual) (endAlgData C Y).mul)
                      (C.comp (C.braidInv V X.dual) (C.assoc Y.obj Y.dual X.dual)))))))))) =
    C.comp (C.tensorHom (C.braidInv V X.dual) (C.id (C.tensorObj U V)))
      (C.comp (C.tensorHom (C.assoc Y.obj Y.dual X.dual) (C.id (C.tensorObj U V)))
        (C.comp (C.assoc Y.obj W (C.tensorObj U V))
          (C.comp (C.tensorHom (C.id Y.obj)
              (C.tensorHom (C.id W)
                (C.comp (C.assoc X.obj X.dual V)
                  (C.comp (C.tensorHom (C.id X.obj) (C.braidInv V X.dual))
                    (C.comp (C.tensorHom (C.id X.obj) (C.assoc Y.obj Y.dual X.dual))
                      (C.assocInv X.obj Y.obj W))))))
            (C.comp (C.tensorHom (C.id Y.obj) (C.assocInv W Z W))
              (C.comp (C.tensorHom (C.id Y.obj) (C.tensorHom (pk1 C X Y).ev (C.id W)))
                (C.tensorHom (C.id Y.obj) (C.leftUnitor W))))))) := by
  intro U V W Z
  let fX := C.comp (C.tensorHom (C.id X.dual) (C.braid V X.obj))
    (C.comp (C.assocInv X.dual X.obj V) (C.comp (C.tensorHom X.ev (C.id V)) (C.leftUnitor V)))
  let fY := C.comp (C.assocInv V X.dual V)
    (C.comp (C.tensorHom (C.braid V X.dual) (C.id V))
      (C.comp (C.assoc X.dual V V)
        (C.comp (C.tensorHom (C.id X.dual) (endAlgData C Y).mul)
          (C.comp (C.braidInv V X.dual) (C.assoc Y.obj Y.dual X.dual)))))
  have hLHS :
      C.comp (C.assoc X.dual V (C.tensorObj U V))
        (C.comp (C.tensorHom (C.id X.dual) (C.assocInv V U V))
          (C.comp (C.tensorHom (C.id X.dual) (C.tensorHom (C.braid V U) (C.id V)))
            (C.comp (C.tensorHom (C.id X.dual) (C.assoc U V V))
              (C.comp (C.assocInv X.dual U (C.tensorObj V V))
                (C.comp (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id (C.tensorObj V V)))
                  (C.comp (C.tensorHom (C.tensorHom X.ev (C.id X.dual)) (C.id (C.tensorObj V V)))
                    (C.comp (C.tensorHom (C.leftUnitor X.dual) (C.id (C.tensorObj V V)))
                      (C.comp (C.tensorHom (C.id X.dual) (endAlgData C Y).mul)
                        (C.comp (C.braidInv V X.dual) (C.assoc Y.obj Y.dual X.dual)))))))))) =
      C.comp (C.assoc X.dual V (C.tensorObj U V))
        (C.comp (C.tensorHom (C.id X.dual) (C.tensorHom (C.id V) (C.assoc X.obj X.dual V)))
          (C.comp (C.tensorHom (C.id X.dual) (C.assocInv V X.obj (C.tensorObj X.dual V)))
            (C.comp (C.assocInv X.dual (C.tensorObj V X.obj) (C.tensorObj X.dual V))
              (C.comp (C.tensorHom fX (C.id (C.tensorObj X.dual V))) fY)))) := by
    have hbrV :
        C.braid V U =
        C.comp (C.assocInv V X.obj X.dual)
          (C.comp (C.tensorHom (C.braid V X.obj) (C.id X.dual))
            (C.comp (C.assoc X.obj V X.dual)
              (C.comp (C.tensorHom (C.id X.obj) (C.braid V X.dual)) (C.assocInv X.obj X.dual V)))) := by
      apply pb4 C (C.assoc V X.obj X.dual) (C.assocInv V X.obj X.dual) (C.assoc_inv_right _ _ _)
      rw [<- C.comp_assoc (C.assoc V X.obj X.dual) (C.assocInv V X.obj X.dual), C.assoc_inv_left, C.id_comp]
      apply pb0 C (C.assoc X.obj X.dual V) (C.assocInv X.obj X.dual V) (C.assoc_inv_left _ _ _)
      simp only [C.comp_assoc]
      rw [C.assoc_inv_right, C.comp_id]
      exact C.hexagon_left V X.obj X.dual
    have hev1 :
        C.comp (C.tensorHom (C.tensorHom X.ev (C.id X.dual)) (C.id (C.tensorObj V V)))
          (C.tensorHom (C.leftUnitor X.dual) (C.id (C.tensorObj V V))) =
        C.comp (C.assoc (C.tensorObj X.dual X.obj) X.dual (C.tensorObj V V))
          (C.comp (C.tensorHom X.ev (C.id (C.tensorObj X.dual (C.tensorObj V V))))
            (C.leftUnitor (C.tensorObj X.dual (C.tensorObj V V)))) := by
      rw [<- pd2 C X.dual (C.tensorObj V V), <- C.comp_assoc (C.tensorHom (C.tensorHom X.ev (C.id X.dual)) _), C.assoc_nat X.ev (C.id X.dual) (C.id (C.tensorObj V V)), C.tensor_id, C.comp_assoc]
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom X.ev (C.id X.dual)) (C.id (C.tensorObj V V))), hev1, hbrV]
    rw [pa1, pa1, pa1, pa1]
    rw [pa0, pa0, pa0, pa0]
    simp only [C.comp_assoc]
    have hp_ev :
        C.comp (C.tensorHom (C.id X.dual) (C.tensorHom (C.assocInv X.obj X.dual V) (C.id V)))
          (C.comp (C.tensorHom (C.id X.dual) (C.assoc U V V))
            (C.comp (C.assocInv X.dual U (C.tensorObj V V))
              (C.comp (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id (C.tensorObj V V)))
                (C.assoc (C.tensorObj X.dual X.obj) X.dual (C.tensorObj V V))))) =
        C.comp (C.tensorHom (C.id X.dual) (C.assoc X.obj (C.tensorObj X.dual V) V))
          (C.comp (C.assocInv X.dual X.obj (C.tensorObj (C.tensorObj X.dual V) V))
            (C.tensorHom (C.id (C.tensorObj X.dual X.obj)) (C.assoc X.dual V V))) := by
      have h1 :
          C.comp (C.tensorHom (C.assocInv X.obj X.dual V) (C.id V)) (C.assoc U V V) =
          C.comp (C.assoc X.obj (C.tensorObj X.dual V) V)
            (C.comp (C.tensorHom (C.id X.obj) (C.assoc X.dual V V)) (C.assocInv X.obj X.dual (C.tensorObj V V))) := by
        rw [<- pj2 C X.obj X.dual V V]
      rw [<- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.assocInv X.obj X.dual V) (C.id V))), <- pa0, h1, pa0, pa0]
      simp only [C.comp_assoc]
      have h2 :
          C.comp (C.tensorHom (C.id X.dual) (C.assocInv X.obj X.dual (C.tensorObj V V)))
            (C.comp (C.assocInv X.dual U (C.tensorObj V V))
              (C.comp (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id (C.tensorObj V V)))
                (C.assoc (C.tensorObj X.dual X.obj) X.dual (C.tensorObj V V)))) =
          C.assocInv X.dual X.obj (C.tensorObj X.dual (C.tensorObj V V)) := by
        apply pb0 C (C.assocInv (C.tensorObj X.dual X.obj) X.dual (C.tensorObj V V))
          (C.assoc (C.tensorObj X.dual X.obj) X.dual (C.tensorObj V V)) (C.assoc_inv_right _ _ _)
        simp only [C.comp_assoc]
        rw [C.assoc_inv_left, C.comp_id, <- pi3 C X.dual X.obj X.dual (C.tensorObj V V)]
      rw [h2]
      have ha := pd6 C (C.id X.dual) (C.id X.obj) (C.assoc X.dual V V)
      rw [C.tensor_id] at ha
      rw [ha]
    rw [<- C.comp_assoc (C.tensorHom (C.assocInv X.dual X.obj X.dual) _), <- C.comp_assoc (C.assocInv X.dual U (C.tensorObj V V)), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assoc U V V)),
      <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.assocInv X.obj X.dual V) (C.id V))), hp_ev]
    simp only [C.comp_assoc]
    dsimp only [fX, fY]
    rw [pa1, pa1, pa1]
    simp only [C.comp_assoc]
    have hR_tail :
        C.comp (C.tensorHom (C.tensorHom X.ev (C.id V)) (C.id (C.tensorObj X.dual V)))
          (C.comp (C.tensorHom (C.leftUnitor V) (C.id (C.tensorObj X.dual V)))
            (C.comp (C.assocInv V X.dual V)
              (C.comp (C.tensorHom (C.braid V X.dual) (C.id V)) (C.assoc X.dual V V)))) =
        C.comp (C.assoc (C.tensorObj X.dual X.obj) V (C.tensorObj X.dual V))
          (C.comp (C.tensorHom (C.id (C.tensorObj X.dual X.obj))
              (C.comp (C.assocInv V X.dual V)
                (C.comp (C.tensorHom (C.braid V X.dual) (C.id V)) (C.assoc X.dual V V))))
            (C.comp (C.tensorHom X.ev (C.id (C.tensorObj X.dual (C.tensorObj V V))))
              (C.leftUnitor (C.tensorObj X.dual (C.tensorObj V V))))) := by
      let g := C.comp (C.assocInv V X.dual V)
        (C.comp (C.tensorHom (C.braid V X.dual) (C.id V)) (C.assoc X.dual V V))
      change C.comp (C.tensorHom (C.tensorHom X.ev (C.id V)) (C.id (C.tensorObj X.dual V)))
          (C.comp (C.tensorHom (C.leftUnitor V) (C.id (C.tensorObj X.dual V))) g) =
        C.comp (C.assoc (C.tensorObj X.dual X.obj) V (C.tensorObj X.dual V))
          (C.comp (C.tensorHom (C.id (C.tensorObj X.dual X.obj)) g)
            (C.comp (C.tensorHom X.ev (C.id (C.tensorObj X.dual (C.tensorObj V V))))
              (C.leftUnitor (C.tensorObj X.dual (C.tensorObj V V)))))
      rw [<- pd2 C V (C.tensorObj X.dual V), C.comp_assoc, <- C.comp_assoc (C.tensorHom (C.tensorHom X.ev (C.id V)) _), C.assoc_nat X.ev (C.id V) (C.id (C.tensorObj X.dual V)), C.tensor_id, C.comp_assoc, <- C.leftUnitor_nat g]
      congr 1
      rw [<- C.comp_assoc (C.tensorHom X.ev _), <- C.tensor_comp, C.comp_id, C.id_comp, <- C.comp_assoc (C.tensorHom (C.id (C.tensorObj X.dual X.obj)) g), <- C.tensor_comp, C.id_comp, C.comp_id]
    rw [<- C.comp_assoc (C.tensorHom (C.braid V X.dual) (C.id V)), <- C.comp_assoc (C.assocInv V X.dual V), <- C.comp_assoc (C.tensorHom (C.leftUnitor V) _), <- C.comp_assoc (C.tensorHom (C.tensorHom X.ev (C.id V)) _), hR_tail]
    simp only [C.comp_assoc]
    congr 1
    have hpre :
        C.comp (C.tensorHom (C.id X.dual) (C.assocInv V U V))
          (C.comp (C.tensorHom (C.id X.dual) (C.tensorHom (C.assocInv V X.obj X.dual) (C.id V)))
            (C.comp (C.tensorHom (C.id X.dual) (C.tensorHom (C.tensorHom (C.braid V X.obj) (C.id X.dual)) (C.id V)))
              (C.comp (C.tensorHom (C.id X.dual) (C.tensorHom (C.assoc X.obj V X.dual) (C.id V)))
                (C.comp (C.tensorHom (C.id X.dual) (C.tensorHom (C.tensorHom (C.id X.obj) (C.braid V X.dual)) (C.id V)))
                  (C.comp (C.tensorHom (C.id X.dual) (C.assoc X.obj (C.tensorObj X.dual V) V))
                    (C.comp (C.assocInv X.dual X.obj (C.tensorObj (C.tensorObj X.dual V) V))
                      (C.tensorHom (C.id (C.tensorObj X.dual X.obj)) (C.assoc X.dual V V)))))))) =
        C.comp (C.tensorHom (C.id X.dual) (C.tensorHom (C.id V) (C.assoc X.obj X.dual V)))
          (C.comp (C.tensorHom (C.id X.dual) (C.assocInv V X.obj (C.tensorObj X.dual V)))
            (C.comp (C.assocInv X.dual (C.tensorObj V X.obj) (C.tensorObj X.dual V))
              (C.comp (C.tensorHom (C.tensorHom (C.id X.dual) (C.braid V X.obj)) (C.id (C.tensorObj X.dual V)))
                (C.comp (C.tensorHom (C.assocInv X.dual X.obj V) (C.id (C.tensorObj X.dual V)))
                  (C.comp (C.assoc (C.tensorObj X.dual X.obj) V (C.tensorObj X.dual V))
                    (C.tensorHom (C.id (C.tensorObj X.dual X.obj))
                      (C.comp (C.assocInv V X.dual V)
                        (C.comp (C.tensorHom (C.braid V X.dual) (C.id V)) (C.assoc X.dual V V))))))))) := by
      rw [<- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.tensorHom (C.id X.obj) (C.braid V X.dual)) (C.id V))), <- pa0, C.assoc_nat (C.id X.obj) (C.braid V X.dual) (C.id V), pa0, C.comp_assoc]
      have ha1 := pd6 C (C.id X.dual) (C.id X.obj) (C.tensorHom (C.braid V X.dual) (C.id V))
      rw [C.tensor_id] at ha1
      rw [<- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.id X.obj) (C.tensorHom (C.braid V X.dual) (C.id V)))), ha1, C.comp_assoc]
      have hp2 :
          C.comp (C.tensorHom (C.assoc X.obj V X.dual) (C.id V)) (C.assoc X.obj (C.tensorObj V X.dual) V) =
          C.comp (C.assoc (C.tensorObj X.obj V) X.dual V)
            (C.comp (C.assoc X.obj V (C.tensorObj X.dual V))
              (C.tensorHom (C.id X.obj) (C.assocInv V X.dual V))) := by
        apply pb0 C (C.tensorHom (C.id X.obj) (C.assoc V X.dual V))
          (C.tensorHom (C.id X.obj) (C.assocInv V X.dual V))
          (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
        rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, <- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
        exact C.pentagon X.obj V X.dual V
      rw [<- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.assoc X.obj V X.dual) (C.id V))), <- pa0, hp2, pa0, pa0]
      simp only [C.comp_assoc]
      have ha2 := pd6 C (C.id X.dual) (C.id X.obj) (C.assocInv V X.dual V)
      rw [C.tensor_id] at ha2
      rw [<- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.id X.obj) (C.assocInv V X.dual V))), ha2, C.comp_assoc]
      rw [<- pa0, <- pa0]
      rw [<- C.comp_assoc (C.tensorHom (C.assocInv X.dual X.obj V) (C.id (C.tensorObj X.dual V))), <- pj2 C X.dual X.obj V (C.tensorObj X.dual V)]
      simp only [C.comp_assoc]
      rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.dual) (C.braid V X.obj)) _), C.assoc_nat (C.id X.dual) (C.braid V X.obj) (C.id (C.tensorObj X.dual V)), C.comp_assoc]
      rw [<- C.comp_assoc (C.assocInv X.dual (C.tensorObj V X.obj) (C.tensorObj X.dual V)), C.assoc_inv_right, C.id_comp]
      rw [<- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.braid V X.obj) (C.id (C.tensorObj X.dual V)))), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assocInv V X.obj (C.tensorObj X.dual V))),
        <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.id V) (C.assoc X.obj X.dual V)))]
      rw [<- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assoc (C.tensorObj X.obj V) X.dual V)), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.tensorHom (C.braid V X.obj) (C.id X.dual)) (C.id V))),
        <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.assocInv V X.obj X.dual) (C.id V))), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assocInv V U V))]
      have hmid :
          C.comp (C.assocInv V U V)
            (C.comp (C.tensorHom (C.assocInv V X.obj X.dual) (C.id V))
              (C.comp (C.tensorHom (C.tensorHom (C.braid V X.obj) (C.id X.dual)) (C.id V))
                (C.assoc (C.tensorObj X.obj V) X.dual V))) =
          C.comp (C.tensorHom (C.id V) (C.assoc X.obj X.dual V))
            (C.comp (C.assocInv V X.obj (C.tensorObj X.dual V))
              (C.tensorHom (C.braid V X.obj) (C.id (C.tensorObj X.dual V)))) := by
        rw [C.assoc_nat (C.braid V X.obj) (C.id X.dual) (C.id V), C.tensor_id]
        rw [<- C.comp_assoc (C.tensorHom (C.assocInv V X.obj X.dual) (C.id V)), <- C.comp_assoc (C.assocInv V U V), <- C.comp_assoc (C.tensorHom (C.id V) (C.assoc X.obj X.dual V))]
        congr 1
        apply pb0 C (C.assocInv (C.tensorObj V X.obj) X.dual V)
          (C.assoc (C.tensorObj V X.obj) X.dual V) (C.assoc_inv_right _ _ _)
        apply pb4 C (C.tensorHom (C.id V) (C.assocInv X.obj X.dual V))
          (C.tensorHom (C.id V) (C.assoc X.obj X.dual V))
          (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
        simp only [C.comp_assoc]
        rw [C.assoc_inv_left, C.comp_id, <- C.comp_assoc (C.tensorHom (C.id V) (C.assocInv X.obj X.dual V)) (C.tensorHom (C.id V) (C.assoc X.obj X.dual V)), <- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.id_comp,
          pi3 C V X.obj X.dual V]
      congr 1
      rw [<- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0]
      congr 1
      rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.braid V X.obj) (C.id X.dual)) (C.id V)), <- C.comp_assoc (C.tensorHom (C.assocInv V X.obj X.dual) (C.id V)), <- C.comp_assoc (C.assocInv V U V), hmid]
      simp only [C.comp_assoc]
    rw [<- C.comp_assoc (C.assocInv X.dual X.obj (C.tensorObj (C.tensorObj X.dual V) V)), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assoc X.obj (C.tensorObj X.dual V) V)),
      <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.tensorHom (C.id X.obj) (C.braid V X.dual)) (C.id V))), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.assoc X.obj V X.dual) (C.id V))),
      <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.tensorHom (C.braid V X.obj) (C.id X.dual)) (C.id V))), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.assocInv V X.obj X.dual) (C.id V))),
      <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assocInv V U V)), hpre]
    simp only [C.comp_assoc]
  rw [hLHS]
  have hfX : fX =
      C.comp (C.assocInv X.dual V X.obj)
        (C.comp (C.tensorHom (C.braidInv V X.dual) (C.id X.obj))
          (C.comp (C.assoc V X.dual X.obj)
            (C.comp (C.tensorHom (C.id V) X.ev) (C.rightUnitor V)))) :=
    pq6 C V X
  have hfY : fY =
      C.comp (C.tensorHom (C.id V) (C.comp (C.braidInv V X.dual) (C.assoc Y.obj Y.dual X.dual)))
        (C.comp (C.assoc Y.obj Y.dual (C.tensorObj Y.obj W))
          (C.comp (C.tensorHom (C.id Y.obj) (C.assocInv Y.dual Y.obj W))
            (C.comp (C.tensorHom (C.id Y.obj) (C.tensorHom Y.ev (C.id W)))
              (C.tensorHom (C.id Y.obj) (C.leftUnitor W))))) :=
    pz5 C X.dual Y
  rw [hfX, hfY]
  let g := C.comp (C.braidInv V X.dual) (C.assoc Y.obj Y.dual X.dual)
  let hX := C.comp (C.assocInv X.dual V X.obj)
    (C.comp (C.tensorHom (C.braidInv V X.dual) (C.id X.obj))
      (C.comp (C.assoc V X.dual X.obj)
        (C.comp (C.tensorHom (C.id V) X.ev) (C.rightUnitor V))))
  have hswap_g :
      C.comp (C.tensorHom hX (C.id (C.tensorObj X.dual V))) (C.tensorHom (C.id V) g) =
      C.comp (C.tensorHom (C.id (C.tensorObj X.dual (C.tensorObj V X.obj))) g)
        (C.tensorHom hX (C.id (C.tensorObj Y.obj W))) := by
    rw [<- C.tensor_comp, <- C.tensor_comp, C.comp_id, C.id_comp, C.id_comp, C.comp_id]
  dsimp only [pk1]
  rw [<- C.comp_assoc (C.tensorHom hX (C.id (C.tensorObj X.dual V))), hswap_g]
  simp only [C.comp_assoc]
  have hg1 := pd6 C (C.id X.dual) (C.id (C.tensorObj V X.obj)) g
  rw [C.tensor_id] at hg1
  rw [<- C.comp_assoc (C.assocInv X.dual (C.tensorObj V X.obj) (C.tensorObj X.dual V)), <- hg1, C.comp_assoc]
  have hg2 := pd6 C (C.id V) (C.id X.obj) g
  rw [C.tensor_id] at hg2
  rw [<- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assocInv V X.obj (C.tensorObj X.dual V))), <- pa0, <- hg2, pa0, C.comp_assoc]
  have hg3 :
      C.comp (C.tensorHom (C.id V) (C.assoc X.obj X.dual V))
        (C.tensorHom (C.id V) (C.tensorHom (C.id X.obj) g)) =
      C.tensorHom (C.id V) (C.comp (C.assoc X.obj X.dual V) (C.tensorHom (C.id X.obj) g)) := by
    rw [<- pa0]
  rw [<- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.id V) (C.assoc X.obj X.dual V))), <- pa0, hg3]
  have hg4 := C.assoc_nat (C.id X.dual) (C.id V) (C.comp (C.assoc X.obj X.dual V) (C.tensorHom (C.id X.obj) g))
  rw [C.tensor_id] at hg4
  rw [<- C.comp_assoc (C.assoc X.dual V (C.tensorObj U V)), <- hg4, C.comp_assoc]
  let h2pre := C.comp (C.assoc X.obj X.dual V) (C.tensorHom (C.id X.obj) g)
  have hRHS_split :
      C.comp (C.assoc X.obj X.dual V)
        (C.comp (C.tensorHom (C.id X.obj) (C.braidInv V X.dual))
          (C.comp (C.tensorHom (C.id X.obj) (C.assoc Y.obj Y.dual X.dual))
            (C.assocInv X.obj Y.obj W))) =
      C.comp h2pre (C.assocInv X.obj Y.obj W) := by
    dsimp only [h2pre, g]
    rw [pa0]
    simp only [C.comp_assoc]
  rw [hRHS_split, pa0 (X := W) (f := h2pre), pa0 (X := Y.obj)]
  simp only [C.comp_assoc]
  have hr1 := C.assoc_nat (C.id Y.obj) (C.id W) h2pre
  rw [C.tensor_id] at hr1
  rw [<- C.comp_assoc (C.assoc Y.obj W (C.tensorObj U V)), <- hr1, C.comp_assoc]
  have hr2 :
      C.comp (C.tensorHom (C.braidInv V X.dual) (C.id (C.tensorObj U V)))
        (C.comp (C.tensorHom (C.assoc Y.obj Y.dual X.dual) (C.id (C.tensorObj U V)))
          (C.tensorHom (C.id (C.tensorObj Y.obj W)) h2pre)) =
      C.comp (C.tensorHom (C.id (C.tensorObj X.dual V)) h2pre)
        (C.comp (C.tensorHom (C.braidInv V X.dual) (C.id (C.tensorObj X.obj (C.tensorObj Y.obj W))))
          (C.tensorHom (C.assoc Y.obj Y.dual X.dual) (C.id (C.tensorObj X.obj (C.tensorObj Y.obj W))))) := by
    rw [<- C.comp_assoc (C.tensorHom (C.braidInv V X.dual) _), <- C.tensor_comp, C.id_comp, <- C.tensor_comp, C.comp_id, C.id_comp, <- C.comp_assoc (C.tensorHom (C.id (C.tensorObj X.dual V)) h2pre), <- C.tensor_comp,
      C.id_comp, C.comp_id, <- C.tensor_comp, C.comp_id]
  rw [<- C.comp_assoc (C.tensorHom (C.assoc Y.obj Y.dual X.dual) (C.id (C.tensorObj U V))), <- C.comp_assoc (C.tensorHom (C.braidInv V X.dual) (C.id (C.tensorObj U V))), hr2]
  simp only [C.comp_assoc]
  congr 1
  let T := C.tensorObj Y.obj W
  dsimp only [hX]
  rw [pa1, pa1, pa1, pa1]
  simp only [C.comp_assoc]
  have hfront :
      C.comp (C.assoc X.dual V (C.tensorObj X.obj T))
        (C.comp (C.tensorHom (C.id X.dual) (C.assocInv V X.obj T))
          (C.comp (C.assocInv X.dual (C.tensorObj V X.obj) T)
            (C.tensorHom (C.assocInv X.dual V X.obj) (C.id T)))) =
      C.assocInv (C.tensorObj X.dual V) X.obj T := by
    rw [<- pi3 C X.dual V X.obj T, <- C.comp_assoc, C.assoc_inv_left, C.id_comp]
  rw [<- C.comp_assoc (C.assocInv X.dual (C.tensorObj V X.obj) T), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assocInv V X.obj T)), <- C.comp_assoc (C.assoc X.dual V (C.tensorObj X.obj T)), hfront]
  have hab := pd6 C (C.braidInv V X.dual) (C.id X.obj) (C.id T)
  rw [C.tensor_id] at hab
  rw [<- C.comp_assoc (C.assocInv (C.tensorObj X.dual V) X.obj T), <- hab, C.comp_assoc]
  congr 1
  rw [<- C.comp_assoc (C.tensorHom (C.rightUnitor V) (C.id T)), <- C.triangle V T]
  simp only [C.comp_assoc]
  rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id V) X.ev) (C.id T)), C.assoc_nat (C.id V) X.ev (C.id T), C.comp_assoc]
  have hp_v :
      C.comp (C.assocInv (C.tensorObj V X.dual) X.obj T)
        (C.comp (C.tensorHom (C.assoc V X.dual X.obj) (C.id T))
          (C.assoc V (C.tensorObj X.dual X.obj) T)) =
      C.comp (C.assoc V X.dual (C.tensorObj X.obj T))
        (C.tensorHom (C.id V) (C.assocInv X.dual X.obj T)) := by
    apply pb0 C (C.tensorHom (C.id V) (C.assoc X.dual X.obj T))
      (C.tensorHom (C.id V) (C.assocInv X.dual X.obj T))
      (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
    rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, <- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
    rw [C.pentagon V X.dual X.obj T, <- C.comp_assoc (C.assocInv (C.tensorObj V X.dual) _ _), C.assoc_inv_right, C.id_comp]
  rw [<- C.comp_assoc (C.tensorHom (C.assoc V X.dual X.obj) (C.id T)), <- C.comp_assoc (C.assocInv (C.tensorObj V X.dual) X.obj T), hp_v]
  simp only [C.comp_assoc]
  let eX := C.comp (C.assocInv X.dual X.obj T)
    (C.comp (C.tensorHom X.ev (C.id T)) (C.leftUnitor T))
  have heX_eq :
      C.comp (C.tensorHom (C.id V) (C.assocInv X.dual X.obj T))
        (C.comp (C.tensorHom (C.id V) (C.tensorHom X.ev (C.id T)))
          (C.tensorHom (C.id V) (C.leftUnitor T))) =
      C.tensorHom (C.id V) eX := by
    dsimp only [eX]
    rw [pa0, pa0]
  rw [<- C.comp_assoc (C.tensorHom (C.id V) (C.tensorHom X.ev (C.id T))), <- C.comp_assoc (C.tensorHom (C.id V) (C.assocInv X.dual X.obj T)), heX_eq]
  have haY := C.assoc_nat (C.id Y.obj) (C.id Y.dual) eX
  rw [C.tensor_id] at haY
  rw [<- C.comp_assoc (C.tensorHom (C.id V) eX), haY, C.comp_assoc]
  rw [<- C.comp_assoc (C.assoc V X.dual (C.tensorObj X.obj T)), <- C.pentagon Y.obj Y.dual X.dual (C.tensorObj X.obj T)]
  simp only [C.comp_assoc]
  congr 1
  congr 1
  rw [<- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0]
  congr 1
  dsimp only [eX, T]
  rw [pa1, pa1, pa1, pa1]
  simp only [C.comp_assoc]
  have hp_w :
      C.comp (C.tensorHom (C.id W) (C.assocInv X.obj Y.obj W))
        (C.comp (C.assocInv W Z W) (C.tensorHom (C.assoc Y.dual X.dual Z) (C.id W))) =
      C.comp (C.assoc Y.dual X.dual (C.tensorObj X.obj (C.tensorObj Y.obj W)))
        (C.comp (C.tensorHom (C.id Y.dual) (C.tensorHom (C.id X.dual) (C.assocInv X.obj Y.obj W)))
          (C.comp (C.tensorHom (C.id Y.dual) (C.assocInv X.dual Z W))
            (C.assocInv Y.dual (C.tensorObj X.dual Z) W))) := by
    have h1 := C.assoc_nat (C.id Y.dual) (C.id X.dual) (C.assocInv X.obj Y.obj W)
    rw [C.tensor_id] at h1
    rw [<- C.comp_assoc (C.assoc Y.dual X.dual _), <- h1, C.comp_assoc]
    congr 1
    apply pb0 C (C.assoc Y.dual (C.tensorObj X.dual Z) W)
      (C.assocInv Y.dual (C.tensorObj X.dual Z) W) (C.assoc_inv_left _ _ _)
    simp only [C.comp_assoc]
    rw [C.assoc_inv_right, C.comp_id]
    apply pb0 C (C.tensorHom (C.id Y.dual) (C.assoc X.dual Z W))
      (C.tensorHom (C.id Y.dual) (C.assocInv X.dual Z W))
      (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
    simp only [C.comp_assoc]
    rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
    rw [C.pentagon Y.dual X.dual Z W, <- C.comp_assoc (C.assocInv W Z W), C.assoc_inv_right, C.id_comp]
  rw [<- C.comp_assoc (C.assocInv W Z W), <- C.comp_assoc (C.tensorHom (C.id W) (C.assocInv X.obj Y.obj W)), hp_w]
  simp only [C.comp_assoc]
  congr 1
  rw [<- C.comp_assoc (C.assocInv Y.dual (C.tensorObj X.dual Z) W), <- pd6 C (C.id Y.dual) (C.assocInv X.dual X.obj Y.obj) (C.id W), C.comp_assoc, <- C.comp_assoc (C.assocInv Y.dual (C.tensorObj (C.tensorObj X.dual X.obj) Y.obj) W),
    <- pd6 C (C.id Y.dual) (C.tensorHom X.ev (C.id Y.obj)) (C.id W), C.comp_assoc, <- C.comp_assoc (C.assocInv Y.dual (C.tensorObj C.tensorUnit Y.obj) W), <- pd6 C (C.id Y.dual) (C.leftUnitor Y.obj) (C.id W)]
  simp only [C.comp_assoc]
  rw [<- C.comp_assoc (C.tensorHom (C.id Y.dual) (C.tensorHom (C.tensorHom X.ev (C.id Y.obj)) (C.id W))), <- C.comp_assoc (C.tensorHom (C.id Y.dual) (C.tensorHom (C.assocInv X.dual X.obj Y.obj) (C.id W))),
    <- C.comp_assoc (C.tensorHom (C.id Y.dual) (C.assocInv X.dual Z W)), <- C.comp_assoc (C.tensorHom (C.id Y.dual) (C.tensorHom (C.id X.dual) (C.assocInv X.obj Y.obj W)))]
  congr 1
  rw [<- pa0, <- pa0, <- pa0, <- pa0]
  congr 1
  rw [<- pd2 C Y.obj W, <- C.comp_assoc (C.tensorHom (C.tensorHom X.ev (C.id Y.obj)) (C.id W)), C.assoc_nat X.ev (C.id Y.obj) (C.id W), C.tensor_id, C.comp_assoc]
  have hp_x :
      C.comp (C.tensorHom (C.id X.dual) (C.assocInv X.obj Y.obj W))
        (C.comp (C.assocInv X.dual Z W)
          (C.comp (C.tensorHom (C.assocInv X.dual X.obj Y.obj) (C.id W))
            (C.assoc (C.tensorObj X.dual X.obj) Y.obj W))) =
      C.assocInv X.dual X.obj (C.tensorObj Y.obj W) := by
    apply pb0 C (C.assocInv (C.tensorObj X.dual X.obj) Y.obj W)
      (C.assoc (C.tensorObj X.dual X.obj) Y.obj W) (C.assoc_inv_right _ _ _)
    simp only [C.comp_assoc]
    rw [C.assoc_inv_left, C.comp_id, <- pi3 C X.dual X.obj Y.obj W]
  rw [<- C.comp_assoc (C.tensorHom (C.assocInv X.dual X.obj Y.obj) (C.id W)), <- C.comp_assoc (C.assocInv X.dual Z W), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assocInv X.obj Y.obj W)), hp_x]
private def pq7 (C : BraidedMonoidalCat) (X Y : DualizableObj C) :
    AlgIso C (algTensorData C (endAlgData C X) (endAlgData C Y)) (endAlgData C (pk1 C X Y)) where
  hom := C.comp (C.assoc X.obj X.dual (C.tensorObj Y.obj Y.dual))
    (C.comp (C.tensorHom (C.id X.obj) (C.braidInv (C.tensorObj Y.obj Y.dual) X.dual))
      (C.comp (C.tensorHom (C.id X.obj) (C.assoc Y.obj Y.dual X.dual))
        (C.assocInv X.obj Y.obj (C.tensorObj Y.dual X.dual))))
  inv := C.comp (C.assoc X.obj Y.obj (C.tensorObj Y.dual X.dual))
    (C.comp (C.tensorHom (C.id X.obj) (C.assocInv Y.obj Y.dual X.dual))
      (C.comp (C.tensorHom (C.id X.obj) (C.braid (C.tensorObj Y.obj Y.dual) X.dual))
        (C.assocInv X.obj X.dual (C.tensorObj Y.obj Y.dual))))
  hom_inv := by
    dsimp [algTensorData, endAlgData, pk1]
    simp only [C.comp_assoc]
    rw [<- C.comp_assoc (C.assocInv X.obj Y.obj (C.tensorObj Y.dual X.dual)), C.assoc_inv_right, C.id_comp, <- C.comp_assoc (C.tensorHom (C.id X.obj) (C.assoc Y.obj Y.dual X.dual)), <- C.tensor_comp,
      C.id_comp, C.assoc_inv_left, C.tensor_id, C.id_comp, <- C.comp_assoc (C.tensorHom (C.id X.obj) (C.braidInv (C.tensorObj Y.obj Y.dual) X.dual)), <- C.tensor_comp, C.id_comp, C.braid_inv_right, C.tensor_id, C.id_comp, C.assoc_inv_left]
  inv_hom := by
    dsimp [algTensorData, endAlgData, pk1]
    simp only [C.comp_assoc]
    rw [<- C.comp_assoc (C.assocInv X.obj X.dual (C.tensorObj Y.obj Y.dual)), C.assoc_inv_right, C.id_comp, <- C.comp_assoc (C.tensorHom (C.id X.obj) (C.braid (C.tensorObj Y.obj Y.dual) X.dual)), <- C.tensor_comp,
      C.id_comp, C.braid_inv_left, C.tensor_id, C.id_comp, <- C.comp_assoc (C.tensorHom (C.id X.obj) (C.assocInv Y.obj Y.dual X.dual)), <- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.id_comp, C.assoc_inv_left]
  map_unit := by
    dsimp [algTensorData, endAlgData, pk1]
    have hsplit : C.tensorHom X.coev Y.coev =
        C.comp (C.tensorHom X.coev (C.id C.tensorUnit)) (C.tensorHom (C.id (C.tensorObj X.obj X.dual)) Y.coev) := by
      rw [<- C.tensor_comp, C.comp_id, C.id_comp]
    rw [hsplit]
    simp only [C.comp_assoc]
    have ha := C.assoc_nat (C.id X.obj) (C.id X.dual) Y.coev
    rw [C.tensor_id] at ha
    rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj X.obj X.dual)) Y.coev), ha, C.comp_assoc]
    rw [<- C.comp_assoc (C.tensorHom (C.id X.obj) (C.tensorHom (C.id X.dual) Y.coev)), <- C.tensor_comp, C.id_comp, py0 C Y.coev (C.id X.dual), pw4 C X.dual, pa0, pa0, C.comp_assoc, C.comp_assoc]
    rw [<- C.comp_assoc (C.assoc X.obj X.dual C.tensorUnit), pi8 C X.obj X.dual, <- C.comp_assoc (C.tensorHom X.coev (C.id C.tensorUnit)), C.rightUnitor_nat X.coev, <- C.comp_assoc (C.leftUnitorInv C.tensorUnit), <- pc4 C,
      <- C.comp_assoc (C.leftUnitorInv C.tensorUnit), C.leftUnitor_inv_right, C.id_comp]
  map_mul := by
    dsimp [algTensorData, endAlgData, pk1, pc3, ph7]
    let U := C.tensorObj X.obj X.dual
    let V := C.tensorObj Y.obj Y.dual
    let W := C.tensorObj Y.dual X.dual
    let Z := C.tensorObj X.obj Y.obj
    apply pb0 C (C.assoc X.obj Y.obj W) (C.assocInv X.obj Y.obj W) (C.assoc_inv_left _ _ _)
    simp only [C.comp_assoc]
    rw [C.assoc_inv_right, C.comp_id]
    let mX : C.Hom (C.tensorObj U U) U := (endAlgData C X).mul
    let mY : C.Hom (C.tensorObj V V) V := (endAlgData C Y).mul
    have hsplitM :
        C.tensorHom mX mY =
        C.comp (C.tensorHom mX (C.id (C.tensorObj V V)))
          (C.tensorHom (C.id U) mY) := by
      rw [<- C.tensor_comp, C.comp_id, C.id_comp]
    change C.comp (C.assoc U V (C.tensorObj U V))
        (C.comp (C.tensorHom (C.id U) (C.assocInv V U V))
          (C.comp (C.tensorHom (C.id U) (C.tensorHom (C.braid V U) (C.id V)))
            (C.comp (C.tensorHom (C.id U) (C.assoc U V V))
              (C.comp (C.assocInv U U (C.tensorObj V V))
                (C.comp (C.tensorHom mX mY)
                  (C.comp (C.assoc X.obj X.dual V)
                    (C.comp (C.tensorHom (C.id X.obj) (C.braidInv V X.dual))
                      (C.tensorHom (C.id X.obj) (C.assoc Y.obj Y.dual X.dual))))))))) = _
    rw [hsplitM]
    dsimp only [mX, endAlgData]
    rw [pa1, pa1, pa1]
    simp only [C.comp_assoc]
    have haY := C.assoc_nat (C.id X.obj) (C.id X.dual) mY
    rw [C.tensor_id] at haY
    rw [<- C.comp_assoc (C.tensorHom (C.id U) mY), haY, C.comp_assoc]
    have ha1 := C.assoc_nat (C.id X.obj) (C.leftUnitor X.dual) (C.id (C.tensorObj V V))
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual)) _), ha1, C.comp_assoc]
    have ha2 := C.assoc_nat (C.id X.obj) (C.tensorHom X.ev (C.id X.dual)) (C.id (C.tensorObj V V))
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual))) _), ha2, C.comp_assoc]
    have ha3 := C.assoc_nat (C.id X.obj) (C.assocInv X.dual X.obj X.dual) (C.id (C.tensorObj V V))
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual)) _), ha3, C.comp_assoc]
    have hp_L1 :
        C.comp (C.assocInv U U (C.tensorObj V V))
          (C.comp (C.tensorHom (C.assoc X.obj X.dual U) (C.id (C.tensorObj V V)))
            (C.assoc X.obj (C.tensorObj X.dual U) (C.tensorObj V V))) =
        C.comp (C.assoc X.obj X.dual (C.tensorObj U (C.tensorObj V V)))
          (C.tensorHom (C.id X.obj) (C.assocInv X.dual U (C.tensorObj V V))) := by
      apply pb0 C (C.tensorHom (C.id X.obj) (C.assoc X.dual U (C.tensorObj V V)))
        (C.tensorHom (C.id X.obj) (C.assocInv X.dual U (C.tensorObj V V)))
        (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
      simp only [C.comp_assoc]
      rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
      rw [C.pentagon X.obj X.dual U (C.tensorObj V V), <- C.comp_assoc (C.assocInv U _ _), C.assoc_inv_right, C.id_comp]
    rw [<- C.comp_assoc (C.tensorHom (C.assoc X.obj X.dual U) _), <- C.comp_assoc (C.assocInv U U (C.tensorObj V V)), hp_L1]
    simp only [C.comp_assoc]
    have ha4 := C.assoc_nat (C.id X.obj) (C.id X.dual) (C.assoc U V V)
    rw [C.tensor_id] at ha4
    rw [<- C.comp_assoc (C.tensorHom (C.id U) (C.assoc U V V)), ha4, C.comp_assoc]
    have ha5 := C.assoc_nat (C.id X.obj) (C.id X.dual) (C.tensorHom (C.braid V U) (C.id V))
    rw [C.tensor_id] at ha5
    rw [<- C.comp_assoc (C.tensorHom (C.id U) (C.tensorHom (C.braid V U) (C.id V))), ha5, C.comp_assoc]
    have ha6 := C.assoc_nat (C.id X.obj) (C.id X.dual) (C.assocInv V U V)
    rw [C.tensor_id] at ha6
    rw [<- C.comp_assoc (C.tensorHom (C.id U) (C.assocInv V U V)), ha6, C.comp_assoc]
    rw [<- C.comp_assoc (C.assoc U V (C.tensorObj U V)), <- C.pentagon X.obj X.dual V (C.tensorObj U V)]
    simp only [C.comp_assoc]
    let hom := C.comp (C.assoc X.obj X.dual V)
      (C.comp (C.tensorHom (C.id X.obj) (C.braidInv V X.dual))
        (C.comp (C.tensorHom (C.id X.obj) (C.assoc Y.obj Y.dual X.dual))
          (C.assocInv X.obj Y.obj W)))
    have hsplitH : C.tensorHom hom hom =
        C.comp (C.tensorHom hom (C.id (C.tensorObj U V))) (C.tensorHom (C.id (C.tensorObj Z W)) hom) := by
      rw [<- C.tensor_comp, C.comp_id, C.id_comp]
    let evXY : C.Hom (C.tensorObj W Z) C.tensorUnit := (pk1 C X Y).ev
    change _ = C.comp (C.tensorHom hom hom)
      (C.comp (C.assoc Z W (C.tensorObj Z W))
        (C.comp (C.tensorHom (C.id Z) (C.assocInv W Z W))
          (C.comp (C.tensorHom (C.id Z) (C.tensorHom evXY (C.id W)))
            (C.comp (C.tensorHom (C.id Z) (C.leftUnitor W)) (C.assoc X.obj Y.obj W)))))
    rw [hsplitH]
    simp only [C.comp_assoc]
    have hr1 := C.assoc_nat (C.id X.obj) (C.id Y.obj) (C.leftUnitor W)
    rw [C.tensor_id] at hr1
    rw [hr1]
    have hr2 := C.assoc_nat (C.id X.obj) (C.id Y.obj) (C.tensorHom evXY (C.id W))
    rw [C.tensor_id] at hr2
    rw [<- C.comp_assoc (C.tensorHom (C.id Z) (C.tensorHom evXY (C.id W))), hr2, C.comp_assoc]
    have hr3 := C.assoc_nat (C.id X.obj) (C.id Y.obj) (C.assocInv W Z W)
    rw [C.tensor_id] at hr3
    rw [<- C.comp_assoc (C.tensorHom (C.id Z) (C.assocInv W Z W)), hr3, C.comp_assoc]
    rw [<- C.comp_assoc (C.assoc Z W (C.tensorObj Z W)), <- C.pentagon X.obj Y.obj W (C.tensorObj Z W)]
    simp only [C.comp_assoc]
    have hr5 :
        C.comp (C.tensorHom (C.id (C.tensorObj Z W)) hom) (C.tensorHom (C.assoc X.obj Y.obj W) (C.id (C.tensorObj Z W))) =
        C.comp (C.tensorHom (C.assoc X.obj Y.obj W) (C.id (C.tensorObj U V)))
          (C.tensorHom (C.id (C.tensorObj X.obj (C.tensorObj Y.obj W))) hom) := by
      rw [<- C.tensor_comp, <- C.tensor_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]
    rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj Z W)) hom), hr5, C.comp_assoc]
    have hr6 := C.assoc_nat (C.id X.obj) (C.id (C.tensorObj Y.obj W)) hom
    rw [C.tensor_id] at hr6
    rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj X.obj (C.tensorObj Y.obj W))) hom), hr6, C.comp_assoc]
    dsimp only [hom]
    rw [pa1, pa1, pa1]
    simp only [C.comp_assoc]
    rw [<- C.comp_assoc (C.tensorHom (C.assocInv X.obj Y.obj W) (C.id (C.tensorObj U V))), <- pa1 (f := C.assocInv X.obj Y.obj W), C.assoc_inv_right, C.tensor_id, C.id_comp]
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) (C.assoc Y.obj Y.dual X.dual)) _), C.assoc_nat (C.id X.obj) (C.assoc Y.obj Y.dual X.dual) (C.id (C.tensorObj U V)), C.comp_assoc]
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) (C.braidInv V X.dual)) _), C.assoc_nat (C.id X.obj) (C.braidInv V X.dual) (C.id (C.tensorObj U V)), C.comp_assoc]
    congr 1
    congr 1
    rw [<- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0]
    rw [<- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0]
    congr 1
    have haH := C.assoc_nat (C.id Y.obj) (C.id W)
      (C.comp (C.assoc X.obj X.dual V)
        (C.comp (C.tensorHom (C.id X.obj) (C.braidInv V X.dual))
          (C.comp (C.tensorHom (C.id X.obj) (C.assoc Y.obj Y.dual X.dual)) (C.assocInv X.obj Y.obj W))))
    rw [C.tensor_id] at haH
    rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj Y.obj W)) _), haH, C.comp_assoc]
    exact pr7 C X Y
private def pe2 (C : BraidedMonoidalCat) (Z : C.Obj) (X : DualizableObj C) :
    C.Hom (C.tensorObj Z (C.tensorObj X.obj X.dual)) (C.tensorObj (C.tensorObj X.obj X.dual) Z) :=
  C.comp (C.assocInv Z X.obj X.dual)
    (C.comp (C.tensorHom (C.braidInv X.obj Z) (C.id X.dual))
      (C.comp (C.assoc X.obj Z X.dual)
        (C.comp (C.tensorHom (C.id X.obj) (C.braid Z X.dual))
          (C.assocInv X.obj X.dual Z))))
private def ps3 (C : BraidedMonoidalCat) (Z : C.Obj) (X : DualizableObj C) :
    C.Hom (C.tensorObj (C.tensorObj X.obj X.dual) Z) (C.tensorObj Z (C.tensorObj X.obj X.dual)) :=
  C.comp (C.assoc X.obj X.dual Z)
    (C.comp (C.tensorHom (C.id X.obj) (C.braidInv Z X.dual))
      (C.comp (C.assocInv X.obj Z X.dual)
        (C.comp (C.tensorHom (C.braid X.obj Z) (C.id X.dual))
          (C.assoc Z X.obj X.dual))))
private theorem pA1 (C : BraidedMonoidalCat) (Z : C.Obj) (X : DualizableObj C) :
    C.comp (pe2 C Z X) (ps3 C Z X) = C.id (C.tensorObj Z (C.tensorObj X.obj X.dual)) := by
  dsimp [pe2, ps3]
  simp only [C.comp_assoc]
  rw [<- C.comp_assoc (C.assocInv X.obj X.dual Z), C.assoc_inv_right, C.id_comp, <- C.comp_assoc (C.tensorHom (C.id X.obj) (C.braid Z X.dual)), <- C.tensor_comp, C.id_comp, C.braid_inv_left, C.tensor_id, C.id_comp,
    <- C.comp_assoc (C.assoc X.obj Z X.dual), C.assoc_inv_left, C.id_comp, <- C.comp_assoc (C.tensorHom (C.braidInv X.obj Z) (C.id X.dual)), <- C.tensor_comp, C.braid_inv_right, C.id_comp, C.tensor_id, C.id_comp, C.assoc_inv_right]
private theorem pA0 (C : BraidedMonoidalCat) (Z : C.Obj) (X : DualizableObj C) :
    C.comp (ps3 C Z X) (pe2 C Z X) = C.id (C.tensorObj (C.tensorObj X.obj X.dual) Z) := by
  dsimp [pe2, ps3]
  simp only [C.comp_assoc]
  rw [<- C.comp_assoc (C.assoc Z X.obj X.dual), C.assoc_inv_left, C.id_comp, <- C.comp_assoc (C.tensorHom (C.braid X.obj Z) (C.id X.dual)), <- C.tensor_comp, C.braid_inv_left, C.id_comp, C.tensor_id, C.id_comp,
    <- C.comp_assoc (C.assocInv X.obj Z X.dual), C.assoc_inv_right, C.id_comp, <- C.comp_assoc (C.tensorHom (C.id X.obj) (C.braidInv Z X.dual)), <- C.tensor_comp, C.id_comp, C.braid_inv_right, C.tensor_id, C.id_comp, C.assoc_inv_left]
private theorem pu9 (C : BraidedMonoidalCat) {Z W : C.Obj} (f : C.Hom Z W) (X : DualizableObj C) :
    C.comp (C.tensorHom f (C.id (C.tensorObj X.obj X.dual))) (pe2 C W X) =
    C.comp (pe2 C Z X) (C.tensorHom (C.id (C.tensorObj X.obj X.dual)) f) := by
  dsimp [pe2]
  have ha1 := pd6 C f (C.id X.obj) (C.id X.dual)
  rw [C.tensor_id] at ha1
  rw [<- C.comp_assoc (C.tensorHom f _), ha1, C.comp_assoc, <- C.comp_assoc (C.tensorHom (C.tensorHom f (C.id X.obj)) (C.id X.dual)), <- C.tensor_comp, C.id_comp, py0 C (C.id X.obj) f,
    <- C.comp_id (C.id X.dual), C.tensor_comp, C.comp_assoc, <- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) f) (C.id X.dual)), C.assoc_nat (C.id X.obj) f (C.id X.dual), C.comp_assoc,
    <- C.comp_assoc (C.tensorHom (C.id X.obj) (C.tensorHom f (C.id X.dual))), <- pa0, C.braid_nat f (C.id X.dual), pa0, C.comp_assoc, pd6 C (C.id X.obj) (C.id X.dual) f, C.tensor_id, C.id_comp]
  simp only [C.comp_assoc]
private theorem pz6 (C : BraidedMonoidalCat) (X : DualizableObj C) :
    pe2 C C.tensorUnit X =
    C.comp (C.leftUnitor (C.tensorObj X.obj X.dual)) (C.rightUnitorInv (C.tensorObj X.obj X.dual)) := by
  dsimp [pe2]
  rw [pv5 C X.obj, pr4 C X.dual]
  rw [pa1, pa0]
  simp only [C.comp_assoc]
  have hL :
      C.comp (C.assocInv C.tensorUnit X.obj X.dual) (C.tensorHom (C.leftUnitor X.obj) (C.id X.dual)) =
      C.leftUnitor (C.tensorObj X.obj X.dual) := by
    rw [<- pd2 C X.obj X.dual, <- C.comp_assoc, C.assoc_inv_right, C.id_comp]
  rw [<- C.comp_assoc (C.assocInv C.tensorUnit X.obj X.dual), hL]
  have hM :
      C.comp (C.tensorHom (C.rightUnitorInv X.obj) (C.id X.dual))
        (C.comp (C.assoc X.obj C.tensorUnit X.dual) (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual))) =
      C.id (C.tensorObj X.obj X.dual) := by
    rw [C.triangle X.obj X.dual, <- C.tensor_comp, C.rightUnitor_inv_right, C.id_comp, C.tensor_id]
  rw [<- C.comp_assoc (C.assoc X.obj C.tensorUnit X.dual), <- C.comp_assoc (C.tensorHom (C.rightUnitorInv X.obj) (C.id X.dual)), hM, C.id_comp]
  have hR :
      C.comp (C.tensorHom (C.id X.obj) (C.rightUnitorInv X.dual)) (C.assocInv X.obj X.dual C.tensorUnit) =
      C.rightUnitorInv (C.tensorObj X.obj X.dual) := by
    rw [<- pp2 C X.obj X.dual, C.comp_assoc, C.assoc_inv_left, C.comp_id]
  rw [hR]
private theorem pA3 (C : BraidedMonoidalCat) (Z : C.Obj) (X : DualizableObj C) :
    let U := C.tensorObj X.obj X.dual
    C.comp (C.tensorHom (C.id Z) (endAlgData C X).mul) (pe2 C Z X) =
    C.comp (C.assocInv Z U U)
      (C.comp (C.tensorHom (pe2 C Z X) (C.id U))
        (C.comp (C.assoc U Z U)
          (C.comp (C.tensorHom (C.id U) (C.braid Z U))
            (C.comp (C.assocInv U U Z)
              (C.tensorHom (endAlgData C X).mul (C.id Z)))))) := by
  intro U
  dsimp only [endAlgData, pe2]
  apply pb0 C (C.assoc X.obj X.dual Z) (C.assocInv X.obj X.dual Z) (C.assoc_inv_left _ _ _)
  simp only [C.comp_assoc]
  rw [C.assoc_inv_right, C.comp_id]
  have hbrZ :
      C.braid Z U =
      C.comp (C.assocInv Z X.obj X.dual)
        (C.comp (C.tensorHom (C.braid Z X.obj) (C.id X.dual))
          (C.comp (C.assoc X.obj Z X.dual)
            (C.comp (C.tensorHom (C.id X.obj) (C.braid Z X.dual)) (C.assocInv X.obj X.dual Z)))) := by
    apply pb4 C (C.assoc Z X.obj X.dual) (C.assocInv Z X.obj X.dual) (C.assoc_inv_right _ _ _)
    rw [<- C.comp_assoc (C.assoc Z X.obj X.dual) (C.assocInv Z X.obj X.dual), C.assoc_inv_left, C.id_comp]
    apply pb0 C (C.assoc X.obj X.dual Z) (C.assocInv X.obj X.dual Z) (C.assoc_inv_left _ _ _)
    simp only [C.comp_assoc]
    rw [C.assoc_inv_right, C.comp_id]
    exact C.hexagon_left Z X.obj X.dual
  rw [pa0, pa0, pa0]
  simp only [C.comp_assoc]
  have hL1 := pd6 C (C.id Z) (C.id X.obj)
    (C.comp (C.assocInv X.dual X.obj X.dual) (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual)))
  rw [C.tensor_id] at hL1
  have hfX :
      C.comp (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual)))
        (C.comp (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual))))
          (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual)))) =
      C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj)
        (C.comp (C.assocInv X.dual X.obj X.dual) (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual)))) := by
    simp only [pa0]
  rw [<- C.comp_assoc (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual)))), <- C.comp_assoc (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual))),
    hfX, <- C.comp_assoc (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) _)), hL1, C.comp_assoc]
  have hL2 :
      C.comp (C.tensorHom (C.id (C.tensorObj Z X.obj))
          (C.comp (C.assocInv X.dual X.obj X.dual) (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual))))
        (C.tensorHom (C.braidInv X.obj Z) (C.id X.dual)) =
      C.comp (C.tensorHom (C.braidInv X.obj Z) (C.id (C.tensorObj X.dual U)))
        (C.tensorHom (C.id (C.tensorObj X.obj Z))
          (C.comp (C.assocInv X.dual X.obj X.dual) (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual)))) := by
    rw [<- C.tensor_comp, <- C.tensor_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]
  rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj Z X.obj)) _), hL2, C.comp_assoc]
  have hL3 := C.assoc_nat (C.id X.obj) (C.id Z)
    (C.comp (C.assocInv X.dual X.obj X.dual) (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual)))
  rw [C.tensor_id] at hL3
  rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj X.obj Z)) _), hL3, C.comp_assoc]
  rw [pa1, pa1, pa1, pa1]
  rw [pa1, pa1, pa1]
  simp only [C.comp_assoc]
  rw [C.assoc_nat (C.id X.obj) (C.leftUnitor X.dual) (C.id Z), <- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual))) (C.id Z)),
    C.assoc_nat (C.id X.obj) (C.tensorHom X.ev (C.id X.dual)) (C.id Z), C.comp_assoc, <- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual)) (C.id Z)),
    C.assoc_nat (C.id X.obj) (C.assocInv X.dual X.obj X.dual) (C.id Z), C.comp_assoc]
  have hpR1 :
      C.comp (C.assocInv U U Z)
        (C.comp (C.tensorHom (C.assoc X.obj X.dual U) (C.id Z))
          (C.assoc X.obj (C.tensorObj X.dual U) Z)) =
      C.comp (C.assoc X.obj X.dual (C.tensorObj U Z))
        (C.tensorHom (C.id X.obj) (C.assocInv X.dual U Z)) := by
    apply pb0 C (C.tensorHom (C.id X.obj) (C.assoc X.dual U Z))
      (C.tensorHom (C.id X.obj) (C.assocInv X.dual U Z))
      (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
    simp only [C.comp_assoc]
    rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
    rw [C.pentagon X.obj X.dual U Z, <- C.comp_assoc (C.assocInv U U Z), C.assoc_inv_right, C.id_comp]
  rw [<- C.comp_assoc (C.tensorHom (C.assoc X.obj X.dual U) (C.id Z)), <- C.comp_assoc (C.assocInv U U Z), hpR1]
  simp only [C.comp_assoc]
  have haR2 := C.assoc_nat (C.id X.obj) (C.id X.dual) (C.braid Z U)
  rw [C.tensor_id] at haR2
  rw [<- C.comp_assoc (C.tensorHom (C.id U) (C.braid Z U)), haR2, C.comp_assoc]
  have hpR2 :
      C.comp (C.tensorHom (C.assocInv X.obj X.dual Z) (C.id U))
        (C.comp (C.assoc U Z U) (C.assoc X.obj X.dual (C.tensorObj Z U))) =
      C.comp (C.assoc X.obj (C.tensorObj X.dual Z) U)
        (C.tensorHom (C.id X.obj) (C.assoc X.dual Z U)) := by
    rw [<- C.pentagon X.obj X.dual Z U, <- C.comp_assoc (C.tensorHom (C.assocInv X.obj X.dual Z) (C.id U)), <- C.tensor_comp, C.assoc_inv_right, C.id_comp, C.tensor_id, C.id_comp]
  rw [<- C.comp_assoc (C.assoc U Z U), <- C.comp_assoc (C.tensorHom (C.assocInv X.obj X.dual Z) (C.id U)), hpR2]
  simp only [C.comp_assoc]
  rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) (C.braid Z X.dual)) (C.id U)), C.assoc_nat (C.id X.obj) (C.braid Z X.dual) (C.id U), C.comp_assoc]
  have hpR3 :
      C.comp (C.assocInv Z U U)
        (C.comp (C.tensorHom (C.assocInv Z X.obj X.dual) (C.id U))
          (C.comp (C.tensorHom (C.tensorHom (C.braidInv X.obj Z) (C.id X.dual)) (C.id U))
            (C.comp (C.tensorHom (C.assoc X.obj Z X.dual) (C.id U))
              (C.assoc X.obj (C.tensorObj Z X.dual) U)))) =
      C.comp (C.tensorHom (C.id Z) (C.assoc X.obj X.dual U))
        (C.comp (C.assocInv Z X.obj (C.tensorObj X.dual U))
          (C.comp (C.tensorHom (C.braidInv X.obj Z) (C.id (C.tensorObj X.dual U)))
            (C.comp (C.assoc X.obj Z (C.tensorObj X.dual U))
              (C.tensorHom (C.id X.obj) (C.assocInv Z X.dual U))))) := by
    have h1 :
        C.comp (C.tensorHom (C.assoc X.obj Z X.dual) (C.id U)) (C.assoc X.obj (C.tensorObj Z X.dual) U) =
        C.comp (C.assoc (C.tensorObj X.obj Z) X.dual U)
          (C.comp (C.assoc X.obj Z (C.tensorObj X.dual U)) (C.tensorHom (C.id X.obj) (C.assocInv Z X.dual U))) := by
      apply pb0 C (C.tensorHom (C.id X.obj) (C.assoc Z X.dual U))
        (C.tensorHom (C.id X.obj) (C.assocInv Z X.dual U))
        (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
      simp only [C.comp_assoc]
      rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
      exact C.pentagon X.obj Z X.dual U
    rw [h1]
    have h2 := C.assoc_nat (C.braidInv X.obj Z) (C.id X.dual) (C.id U)
    rw [C.tensor_id] at h2
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.braidInv X.obj Z) (C.id X.dual)) (C.id U)), h2, C.comp_assoc]
    have h3 :
        C.comp (C.assocInv Z U U)
          (C.comp (C.tensorHom (C.assocInv Z X.obj X.dual) (C.id U))
            (C.assoc (C.tensorObj Z X.obj) X.dual U)) =
        C.comp (C.tensorHom (C.id Z) (C.assoc X.obj X.dual U))
          (C.assocInv Z X.obj (C.tensorObj X.dual U)) := by
      apply pb0 C (C.assocInv (C.tensorObj Z X.obj) X.dual U)
        (C.assoc (C.tensorObj Z X.obj) X.dual U) (C.assoc_inv_right _ _ _)
      apply pb4 C (C.tensorHom (C.id Z) (C.assocInv X.obj X.dual U))
        (C.tensorHom (C.id Z) (C.assoc X.obj X.dual U))
        (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
      simp only [C.comp_assoc]
      rw [C.assoc_inv_left, C.comp_id, <- C.comp_assoc (C.tensorHom (C.id Z) (C.assocInv X.obj X.dual U)) (C.tensorHom (C.id Z) (C.assoc X.obj X.dual U)), <- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.id_comp,
        pi3 C Z X.obj X.dual U]
    rw [<- C.comp_assoc (C.tensorHom (C.assocInv Z X.obj X.dual) (C.id U)), <- C.comp_assoc (C.assocInv Z U U), h3]
    simp only [C.comp_assoc]
  rw [<- C.comp_assoc (C.tensorHom (C.assoc X.obj Z X.dual) (C.id U)), <- C.comp_assoc (C.tensorHom (C.tensorHom (C.braidInv X.obj Z) (C.id X.dual)) (C.id U)), <- C.comp_assoc (C.tensorHom (C.assocInv Z X.obj X.dual) (C.id U)),
    <- C.comp_assoc (C.assocInv Z U U), hpR3]
  simp only [C.comp_assoc]
  congr 1; congr 1; congr 1; congr 1
  rw [<- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0]
  congr 1
  rw [hbrZ]
  rw [pa0, pa0, pa0, pa0, pa0, pa0]
  simp only [C.comp_assoc]
  have hEvR :
      C.comp (C.tensorHom (C.id X.dual) (C.assocInv X.obj X.dual Z))
        (C.comp (C.assocInv X.dual U Z)
          (C.comp (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id Z))
            (C.comp (C.tensorHom (C.tensorHom X.ev (C.id X.dual)) (C.id Z))
              (C.tensorHom (C.leftUnitor X.dual) (C.id Z))))) =
      C.comp (C.assocInv X.dual X.obj (C.tensorObj X.dual Z))
        (C.comp (C.tensorHom X.ev (C.id (C.tensorObj X.dual Z))) (C.leftUnitor (C.tensorObj X.dual Z))) := by
    rw [<- pd2 C X.dual Z, <- C.comp_assoc (C.tensorHom (C.tensorHom X.ev (C.id X.dual)) (C.id Z)), C.assoc_nat X.ev (C.id X.dual) (C.id Z), C.tensor_id, C.comp_assoc]
    have hp :
        C.comp (C.tensorHom (C.id X.dual) (C.assocInv X.obj X.dual Z))
          (C.comp (C.assocInv X.dual U Z)
            (C.comp (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id Z))
              (C.assoc (C.tensorObj X.dual X.obj) X.dual Z))) =
        C.assocInv X.dual X.obj (C.tensorObj X.dual Z) := by
      apply pb0 C (C.assocInv (C.tensorObj X.dual X.obj) X.dual Z)
        (C.assoc (C.tensorObj X.dual X.obj) X.dual Z) (C.assoc_inv_right _ _ _)
      simp only [C.comp_assoc]
      rw [C.assoc_inv_left, C.comp_id, <- pi3 C X.dual X.obj X.dual Z]
    rw [<- C.comp_assoc (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id Z)), <- C.comp_assoc (C.assocInv X.dual U Z), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assocInv X.obj X.dual Z)), hp]
  rw [hEvR]
  have haB := pd6 C (C.id X.dual) (C.id X.obj) (C.braid Z X.dual)
  rw [C.tensor_id] at haB
  rw [<- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.id X.obj) (C.braid Z X.dual))), haB, C.comp_assoc]
  have hcommB :
      C.comp (C.tensorHom (C.id (C.tensorObj X.dual X.obj)) (C.braid Z X.dual))
        (C.comp (C.tensorHom X.ev (C.id (C.tensorObj X.dual Z))) (C.leftUnitor (C.tensorObj X.dual Z))) =
      C.comp (C.tensorHom X.ev (C.id (C.tensorObj Z X.dual)))
        (C.comp (C.leftUnitor (C.tensorObj Z X.dual)) (C.braid Z X.dual)) := by
    rw [<- C.leftUnitor_nat (C.braid Z X.dual), <- C.comp_assoc (C.tensorHom X.ev _), <- C.comp_assoc (C.tensorHom (C.id (C.tensorObj X.dual X.obj)) (C.braid Z X.dual)),
      <- C.tensor_comp, <- C.tensor_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]
  rw [hcommB]
  rw [<- C.comp_assoc (C.tensorHom X.ev (C.id (C.tensorObj Z X.dual))), <- C.comp_assoc (C.assocInv X.dual X.obj (C.tensorObj Z X.dual)), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assoc X.obj Z X.dual)),
    <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.braid Z X.obj) (C.id X.dual))), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assocInv Z X.obj X.dual)), <- C.comp_assoc (C.assoc X.dual Z U),
    <- C.comp_assoc (C.tensorHom (C.braid Z X.dual) (C.id U)), <- C.comp_assoc (C.assocInv Z X.dual U), <- C.comp_assoc (C.tensorHom (C.id Z) (C.tensorHom X.ev (C.id X.dual))),
    <- C.comp_assoc (C.tensorHom (C.id Z) (C.assocInv X.dual X.obj X.dual))]
  congr 1
  have hRHS_move :
      C.comp (C.assocInv Z X.dual U)
        (C.comp (C.tensorHom (C.braid Z X.dual) (C.id U))
          (C.comp (C.assoc X.dual Z U)
            (C.comp (C.tensorHom (C.id X.dual) (C.assocInv Z X.obj X.dual))
              (C.comp (C.tensorHom (C.id X.dual) (C.tensorHom (C.braid Z X.obj) (C.id X.dual)))
                (C.comp (C.tensorHom (C.id X.dual) (C.assoc X.obj Z X.dual))
                  (C.comp (C.assocInv X.dual X.obj (C.tensorObj Z X.dual))
                    (C.comp (C.tensorHom X.ev (C.id (C.tensorObj Z X.dual)))
                      (C.leftUnitor (C.tensorObj Z X.dual))))))))) =
      C.comp (C.tensorHom (C.id Z) (C.assocInv X.dual X.obj X.dual))
        (C.comp (C.assocInv Z (C.tensorObj X.dual X.obj) X.dual)
          (C.comp (C.tensorHom
              (C.comp (C.assocInv Z X.dual X.obj)
                (C.comp (C.tensorHom (C.braid Z X.dual) (C.id X.obj))
                  (C.comp (C.assoc X.dual Z X.obj)
                    (C.comp (C.tensorHom (C.id X.dual) (C.braid Z X.obj))
                      (C.comp (C.assocInv X.dual X.obj Z)
                        (C.comp (C.tensorHom X.ev (C.id Z)) (C.leftUnitor Z)))))))
              (C.id X.dual))
            (C.id (C.tensorObj Z X.dual)))) := by
    rw [C.comp_id, pa1, pa1, pa1, pa1, pa1, pa1]
    rw [<- pd2 C Z X.dual, <- C.comp_assoc (C.tensorHom (C.tensorHom X.ev (C.id Z)) (C.id X.dual)), C.assoc_nat X.ev (C.id Z) (C.id X.dual), C.tensor_id, C.comp_assoc]
    have hp1 :
        C.comp (C.tensorHom (C.assocInv X.dual X.obj Z) (C.id X.dual))
          (C.assoc (C.tensorObj X.dual X.obj) Z X.dual) =
        C.comp (C.assoc X.dual (C.tensorObj X.obj Z) X.dual)
          (C.comp (C.tensorHom (C.id X.dual) (C.assoc X.obj Z X.dual))
            (C.assocInv X.dual X.obj (C.tensorObj Z X.dual))) := by
      rw [<- pj2 C X.dual X.obj Z X.dual]
    rw [<- C.comp_assoc (C.tensorHom (C.assocInv X.dual X.obj Z) (C.id X.dual)), hp1]
    simp only [C.comp_assoc]
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.dual) (C.braid Z X.obj)) (C.id X.dual)), C.assoc_nat (C.id X.dual) (C.braid Z X.obj) (C.id X.dual), C.comp_assoc]
    have hp2 :
        C.comp (C.tensorHom (C.assoc X.dual Z X.obj) (C.id X.dual))
          (C.assoc X.dual (C.tensorObj Z X.obj) X.dual) =
        C.comp (C.assoc (C.tensorObj X.dual Z) X.obj X.dual)
          (C.comp (C.assoc X.dual Z U) (C.tensorHom (C.id X.dual) (C.assocInv Z X.obj X.dual))) := by
      apply pb0 C (C.tensorHom (C.id X.dual) (C.assoc Z X.obj X.dual))
        (C.tensorHom (C.id X.dual) (C.assocInv Z X.obj X.dual))
        (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
      simp only [C.comp_assoc]
      rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
      exact C.pentagon X.dual Z X.obj X.dual
    rw [<- C.comp_assoc (C.tensorHom (C.assoc X.dual Z X.obj) (C.id X.dual)), hp2]
    simp only [C.comp_assoc]
    have ha3 := C.assoc_nat (C.braid Z X.dual) (C.id X.obj) (C.id X.dual)
    rw [C.tensor_id] at ha3
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.braid Z X.dual) (C.id X.obj)) (C.id X.dual)), ha3, C.comp_assoc]
    rw [<- C.comp_assoc (C.assocInv Z (C.tensorObj X.dual X.obj) X.dual), <- C.comp_assoc (C.tensorHom (C.id Z) (C.assocInv X.dual X.obj X.dual)), <- pi3 C Z X.dual X.obj X.dual, C.comp_assoc,
      <- C.comp_assoc (C.assocInv (C.tensorObj Z X.dual) X.obj X.dual), C.assoc_inv_right, C.id_comp]
  rw [hRHS_move, C.comp_id, pz4 C Z X]
  rw [pa1, <- C.triangle Z X.dual, <- C.comp_assoc (C.tensorHom (C.tensorHom (C.id Z) X.ev) (C.id X.dual)), C.assoc_nat (C.id Z) X.ev (C.id X.dual)]
  simp only [C.comp_assoc]
  rw [<- C.comp_assoc (C.assocInv Z (C.tensorObj X.dual X.obj) X.dual), C.assoc_inv_right, C.id_comp]
private theorem px3 (C : BraidedMonoidalCat) (A B : C.Obj) (X : DualizableObj C) :
    let U := C.tensorObj X.obj X.dual
    pe2 C (C.tensorObj A B) X =
    C.comp (C.assoc A B U)
      (C.comp (C.tensorHom (C.id A) (pe2 C B X))
        (C.comp (C.assocInv A U B)
          (C.comp (C.tensorHom (pe2 C A X) (C.id B))
            (C.assoc U A B)))) := by
  intro U
  dsimp only [pe2]
  have hbi :
      C.braidInv X.obj (C.tensorObj A B) =
      C.comp (C.assoc A B X.obj)
        (C.comp (C.tensorHom (C.id A) (C.braidInv X.obj B))
          (C.comp (C.assocInv A X.obj B)
            (C.comp (C.tensorHom (C.braidInv X.obj A) (C.id B)) (C.assoc X.obj A B)))) := by
    apply pb4 C (C.assocInv A B X.obj) (C.assoc A B X.obj) (C.assoc_inv_left _ _ _)
    rw [<- C.comp_assoc (C.assocInv A B X.obj) (C.assoc A B X.obj), C.assoc_inv_right, C.id_comp]
    apply pb0 C (C.assocInv X.obj A B) (C.assoc X.obj A B) (C.assoc_inv_right _ _ _)
    simp only [C.comp_assoc]
    rw [C.assoc_inv_left, C.comp_id]
    exact pu0 C X.obj A B
  have hbr :
      C.braid (C.tensorObj A B) X.dual =
      C.comp (C.assoc A B X.dual)
        (C.comp (C.tensorHom (C.id A) (C.braid B X.dual))
          (C.comp (C.assocInv A X.dual B)
            (C.comp (C.tensorHom (C.braid A X.dual) (C.id B)) (C.assoc X.dual A B)))) := by
    apply pb4 C (C.assocInv A B X.dual) (C.assoc A B X.dual) (C.assoc_inv_left _ _ _)
    rw [<- C.comp_assoc (C.assocInv A B X.dual) (C.assoc A B X.dual), C.assoc_inv_right, C.id_comp]
    apply pb0 C (C.assocInv X.dual A B) (C.assoc X.dual A B) (C.assoc_inv_right _ _ _)
    simp only [C.comp_assoc]
    rw [C.assoc_inv_left, C.comp_id]
    exact C.hexagon_right A B X.dual
  rw [hbi, hbr]
  rw [pa1, pa1, pa1, pa1]
  rw [pa0, pa0, pa0, pa0]
  rw [pa0, pa0, pa0, pa0]
  rw [pa1, pa1, pa1, pa1]
  simp only [C.comp_assoc]
  rw [<- pj2 C X.obj X.dual A B]
  rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) (C.braid A X.dual)) (C.id B)), C.assoc_nat (C.id X.obj) (C.braid A X.dual) (C.id B), C.comp_assoc]
  have hpL :
      C.comp (C.assocInv (C.tensorObj A B) X.obj X.dual) (C.tensorHom (C.assoc A B X.obj) (C.id X.dual)) =
      C.comp (C.assoc A B U)
        (C.comp (C.tensorHom (C.id A) (C.assocInv B X.obj X.dual))
          (C.assocInv A (C.tensorObj B X.obj) X.dual)) := by
    apply pb0 C (C.assoc A (C.tensorObj B X.obj) X.dual)
      (C.assocInv A (C.tensorObj B X.obj) X.dual) (C.assoc_inv_left _ _ _)
    simp only [C.comp_assoc]
    rw [C.assoc_inv_right, C.comp_id]
    apply pb0 C (C.tensorHom (C.id A) (C.assoc B X.obj X.dual))
      (C.tensorHom (C.id A) (C.assocInv B X.obj X.dual))
      (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
    simp only [C.comp_assoc]
    rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
    rw [C.pentagon A B X.obj X.dual, <- C.comp_assoc (C.assocInv (C.tensorObj A B) X.obj X.dual), C.assoc_inv_right, C.id_comp]
  rw [<- C.comp_assoc (C.assocInv (C.tensorObj A B) X.obj X.dual), hpL]
  simp only [C.comp_assoc]
  congr 1; congr 1
  rw [<- C.comp_assoc (C.assocInv A (C.tensorObj B X.obj) X.dual), <- pd6 C (C.id A) (C.braidInv X.obj B) (C.id X.dual), C.comp_assoc]
  congr 1
  have hpR1 :
      C.comp (C.tensorHom (C.assoc X.obj A X.dual) (C.id B)) (C.assoc X.obj (C.tensorObj A X.dual) B) =
      C.comp (C.assoc (C.tensorObj X.obj A) X.dual B)
        (C.comp (C.assoc X.obj A (C.tensorObj X.dual B)) (C.tensorHom (C.id X.obj) (C.assocInv A X.dual B))) := by
    apply pb0 C (C.tensorHom (C.id X.obj) (C.assoc A X.dual B))
      (C.tensorHom (C.id X.obj) (C.assocInv A X.dual B))
      (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
    simp only [C.comp_assoc]
    rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
    exact C.pentagon X.obj A X.dual B
  rw [<- C.comp_assoc (C.tensorHom (C.assoc X.obj A X.dual) (C.id B)), hpR1]
  simp only [C.comp_assoc]
  have hpM1 :
      C.comp (C.tensorHom (C.assoc X.obj A B) (C.id X.dual))
        (C.comp (C.assoc X.obj (C.tensorObj A B) X.dual) (C.tensorHom (C.id X.obj) (C.assoc A B X.dual))) =
      C.comp (C.assoc (C.tensorObj X.obj A) B X.dual) (C.assoc X.obj A (C.tensorObj B X.dual)) := by
    exact C.pentagon X.obj A B X.dual
  rw [<- C.comp_assoc (C.assoc X.obj (C.tensorObj A B) X.dual), <- C.comp_assoc (C.tensorHom (C.assoc X.obj A B) (C.id X.dual)), hpM1]
  simp only [C.comp_assoc]
  have ha1 := C.assoc_nat (C.id X.obj) (C.id A) (C.braid B X.dual)
  rw [C.tensor_id] at ha1
  rw [<- C.comp_assoc (C.assoc X.obj A (C.tensorObj B X.dual)), <- ha1, C.comp_assoc]
  have ha2 := C.assoc_nat (C.braidInv X.obj A) (C.id B) (C.id X.dual)
  rw [C.tensor_id] at ha2
  rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.braidInv X.obj A) (C.id B)) (C.id X.dual)), ha2, C.comp_assoc]
  have hcomm :
      C.comp (C.tensorHom (C.braidInv X.obj A) (C.id (C.tensorObj B X.dual)))
        (C.tensorHom (C.id (C.tensorObj X.obj A)) (C.braid B X.dual)) =
      C.comp (C.tensorHom (C.id (C.tensorObj A X.obj)) (C.braid B X.dual))
        (C.tensorHom (C.braidInv X.obj A) (C.id (C.tensorObj X.dual B))) := by
    rw [<- C.tensor_comp, <- C.tensor_comp, C.comp_id, C.id_comp, C.id_comp, C.comp_id]
  rw [<- C.comp_assoc (C.tensorHom (C.braidInv X.obj A) (C.id (C.tensorObj B X.dual))), hcomm, C.comp_assoc]
  have ha3 := C.assoc_nat (C.braidInv X.obj A) (C.id X.dual) (C.id B)
  rw [C.tensor_id] at ha3
  rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.braidInv X.obj A) (C.id X.dual)) (C.id B)), ha3, C.comp_assoc]
  have hL_pre :
      C.comp (C.assocInv A (C.tensorObj X.obj B) X.dual)
        (C.comp (C.tensorHom (C.assocInv A X.obj B) (C.id X.dual))
          (C.comp (C.assoc (C.tensorObj A X.obj) B X.dual)
            (C.tensorHom (C.id (C.tensorObj A X.obj)) (C.braid B X.dual)))) =
      C.comp (C.tensorHom (C.id A) (C.assoc X.obj B X.dual))
        (C.comp (C.tensorHom (C.id A) (C.tensorHom (C.id X.obj) (C.braid B X.dual)))
          (C.assocInv A X.obj (C.tensorObj X.dual B))) := by
    have ha4 := pd6 C (C.id A) (C.id X.obj) (C.braid B X.dual)
    rw [C.tensor_id] at ha4
    have hp :
        C.comp (C.assocInv A (C.tensorObj X.obj B) X.dual)
          (C.comp (C.tensorHom (C.assocInv A X.obj B) (C.id X.dual))
            (C.assoc (C.tensorObj A X.obj) B X.dual)) =
        C.comp (C.tensorHom (C.id A) (C.assoc X.obj B X.dual))
          (C.assocInv A X.obj (C.tensorObj B X.dual)) := by
      apply pb0 C (C.assocInv (C.tensorObj A X.obj) B X.dual)
        (C.assoc (C.tensorObj A X.obj) B X.dual) (C.assoc_inv_right _ _ _)
      apply pb4 C (C.tensorHom (C.id A) (C.assocInv X.obj B X.dual))
        (C.tensorHom (C.id A) (C.assoc X.obj B X.dual))
        (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
      simp only [C.comp_assoc]
      rw [C.assoc_inv_left, C.comp_id, <- C.comp_assoc (C.tensorHom (C.id A) (C.assocInv X.obj B X.dual)) (C.tensorHom (C.id A) (C.assoc X.obj B X.dual)), <- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.id_comp,
        pi3 C A X.obj B X.dual]
    rw [<- C.comp_assoc (C.tensorHom (C.assocInv A X.obj B) (C.id X.dual)), <- C.comp_assoc (C.assocInv A (C.tensorObj X.obj B) X.dual), hp, C.comp_assoc, <- ha4]
  have hR_pre :
      C.comp (C.tensorHom (C.id A) (C.assocInv X.obj X.dual B))
        (C.comp (C.assocInv A U B)
          (C.comp (C.tensorHom (C.assocInv A X.obj X.dual) (C.id B))
            (C.assoc (C.tensorObj A X.obj) X.dual B))) =
      C.assocInv A X.obj (C.tensorObj X.dual B) := by
    apply pb0 C (C.assocInv (C.tensorObj A X.obj) X.dual B)
      (C.assoc (C.tensorObj A X.obj) X.dual B) (C.assoc_inv_right _ _ _)
    simp only [C.comp_assoc]
    rw [C.assoc_inv_left, C.comp_id, <- pi3 C A X.obj X.dual B]
  rw [<- C.comp_assoc (C.assoc (C.tensorObj A X.obj) B X.dual), <- C.comp_assoc (C.tensorHom (C.assocInv A X.obj B) (C.id X.dual)), <- C.comp_assoc (C.assocInv A (C.tensorObj X.obj B) X.dual), hL_pre]
  rw [<- C.comp_assoc (C.tensorHom (C.assocInv A X.obj X.dual) (C.id B)), <- C.comp_assoc (C.assocInv A U B), <- C.comp_assoc (C.tensorHom (C.id A) (C.assocInv X.obj X.dual B)), hR_pre]
  simp only [C.comp_assoc]
private theorem pz8 (C : BraidedMonoidalCat) (Z : C.Obj) (X : DualizableObj C) :
    let U := C.tensorObj X.obj X.dual
    C.comp (C.assocInv U Z U)
      (C.comp (C.tensorHom (C.braid U Z) (C.id U))
        (C.comp (C.assoc Z U U)
          (C.comp (C.tensorHom (C.id Z) (endAlgData C X).mul) (pe2 C Z X)))) =
    C.comp (C.tensorHom (C.id U) (pe2 C Z X))
      (C.comp (C.assocInv U U Z)
        (C.tensorHom (endAlgData C X).mul (C.id Z))) := by
  intro U
  dsimp only [endAlgData, pe2]
  apply pb0 C (C.assoc X.obj X.dual Z) (C.assocInv X.obj X.dual Z) (C.assoc_inv_left _ _ _)
  simp only [C.comp_assoc]
  rw [C.assoc_inv_right, C.comp_id]
  have hbrU :
      C.braid U Z =
      C.comp (C.assoc X.obj X.dual Z)
        (C.comp (C.tensorHom (C.id X.obj) (C.braid X.dual Z))
          (C.comp (C.assocInv X.obj Z X.dual)
            (C.comp (C.tensorHom (C.braid X.obj Z) (C.id X.dual)) (C.assoc Z X.obj X.dual)))) := by
    apply pb4 C (C.assocInv X.obj X.dual Z) (C.assoc X.obj X.dual Z) (C.assoc_inv_left _ _ _)
    rw [<- C.comp_assoc (C.assocInv X.obj X.dual Z) (C.assoc X.obj X.dual Z), C.assoc_inv_right, C.id_comp]
    apply pb0 C (C.assocInv Z X.obj X.dual) (C.assoc Z X.obj X.dual) (C.assoc_inv_right _ _ _)
    simp only [C.comp_assoc]
    rw [C.assoc_inv_left, C.comp_id]
    exact C.hexagon_right X.obj X.dual Z
  rw [hbrU]
  rw [pa1, pa1, pa1, pa1]
  rw [pa0, pa0, pa0]
  rw [pa1, pa1, pa1]
  simp only [C.comp_assoc]
  have ha1 := pd6 C (C.id Z) (C.id X.obj)
    (C.comp (C.assocInv X.dual X.obj X.dual) (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual)))
  rw [C.tensor_id] at ha1
  have hstep1 :
      C.comp (C.tensorHom (C.assoc Z X.obj X.dual) (C.id U))
        (C.comp (C.assoc Z U U)
          (C.comp (C.tensorHom (C.id Z) (C.assoc X.obj X.dual U))
            (C.comp (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual)))
              (C.comp (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual))))
                (C.comp (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual)))
                  (C.assocInv Z X.obj X.dual)))))) =
      C.comp (C.assoc (C.tensorObj Z X.obj) X.dual U)
        (C.tensorHom (C.id (C.tensorObj Z X.obj))
          (C.comp (C.assocInv X.dual X.obj X.dual) (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual)))) := by
    rw [<- C.comp_assoc (C.assoc Z U U), <- C.comp_assoc (C.tensorHom (C.assoc Z X.obj X.dual) (C.id U)), C.pentagon Z X.obj X.dual U]
    simp only [C.comp_assoc]
    have hf :
        C.comp (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual)))
          (C.comp (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual))))
            (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual)))) =
        C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj)
          (C.comp (C.assocInv X.dual X.obj X.dual) (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual)))) := by
      simp only [pa0]
    rw [<- C.comp_assoc (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual)))), <- C.comp_assoc (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual))),
      hf, ha1, <- C.comp_assoc (C.assoc Z X.obj _), C.assoc_inv_left, C.id_comp]
  rw [<- C.comp_assoc (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual))), <- C.comp_assoc (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual)))),
    <- C.comp_assoc (C.tensorHom (C.id Z) (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual))), <- C.comp_assoc (C.tensorHom (C.id Z) (C.assoc X.obj X.dual U)), <- C.comp_assoc (C.assoc Z U U),
    <- C.comp_assoc (C.tensorHom (C.assoc Z X.obj X.dual) (C.id U)), hstep1]
  simp only [C.comp_assoc]
  have ha2 := C.assoc_nat (C.braid X.obj Z) (C.id X.dual) (C.id U)
  rw [C.tensor_id] at ha2
  rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.braid X.obj Z) (C.id X.dual)) (C.id U)), ha2, C.comp_assoc]
  have hcomm :
      C.comp (C.tensorHom (C.braid X.obj Z) (C.id (C.tensorObj X.dual U)))
        (C.comp (C.tensorHom (C.id (C.tensorObj Z X.obj))
            (C.comp (C.assocInv X.dual X.obj X.dual) (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual))))
          (C.tensorHom (C.braidInv X.obj Z) (C.id X.dual))) =
      C.tensorHom (C.id (C.tensorObj X.obj Z))
        (C.comp (C.assocInv X.dual X.obj X.dual) (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual))) := by
    rw [<- C.tensor_comp, C.comp_id, C.id_comp, <- C.tensor_comp, C.braid_inv_left, C.id_comp]
  rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj Z X.obj)) _), <- C.comp_assoc (C.tensorHom (C.braid X.obj Z) _), hcomm]
  have ha3 := C.assoc_nat (C.id X.obj) (C.id Z)
    (C.comp (C.assocInv X.dual X.obj X.dual) (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual)))
  rw [C.tensor_id] at ha3
  rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj X.obj Z)) _), ha3, C.comp_assoc]
  have hp1 :
      C.comp (C.tensorHom (C.assocInv X.obj Z X.dual) (C.id U))
        (C.comp (C.assoc (C.tensorObj X.obj Z) X.dual U) (C.assoc X.obj Z (C.tensorObj X.dual U))) =
      C.comp (C.assoc X.obj (C.tensorObj Z X.dual) U) (C.tensorHom (C.id X.obj) (C.assoc Z X.dual U)) := by
    rw [<- C.pentagon X.obj Z X.dual U, <- C.comp_assoc (C.tensorHom (C.assocInv X.obj Z X.dual) (C.id U)), <- C.tensor_comp, C.assoc_inv_right, C.id_comp, C.tensor_id, C.id_comp]
  rw [<- C.comp_assoc (C.assoc (C.tensorObj X.obj Z) X.dual U), <- C.comp_assoc (C.tensorHom (C.assocInv X.obj Z X.dual) (C.id U)), hp1]
  simp only [C.comp_assoc]
  rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) (C.braid X.dual Z)) (C.id U)), C.assoc_nat (C.id X.obj) (C.braid X.dual Z) (C.id U), C.comp_assoc]
  have hp2 :
      C.comp (C.assocInv U Z U)
        (C.comp (C.tensorHom (C.assoc X.obj X.dual Z) (C.id U))
          (C.assoc X.obj (C.tensorObj X.dual Z) U)) =
      C.comp (C.assoc X.obj X.dual (C.tensorObj Z U))
        (C.tensorHom (C.id X.obj) (C.assocInv X.dual Z U)) := by
    apply pb0 C (C.tensorHom (C.id X.obj) (C.assoc X.dual Z U))
      (C.tensorHom (C.id X.obj) (C.assocInv X.dual Z U))
      (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
    simp only [C.comp_assoc]
    rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
    rw [C.pentagon X.obj X.dual Z U, <- C.comp_assoc (C.assocInv U Z U), C.assoc_inv_right, C.id_comp]
  rw [<- C.comp_assoc (C.tensorHom (C.assoc X.obj X.dual Z) (C.id U)), <- C.comp_assoc (C.assocInv U Z U), hp2]
  simp only [C.comp_assoc]
  rw [C.assoc_nat (C.id X.obj) (C.leftUnitor X.dual) (C.id Z), <- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual))) (C.id Z)),
    C.assoc_nat (C.id X.obj) (C.tensorHom X.ev (C.id X.dual)) (C.id Z), C.comp_assoc, <- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual)) (C.id Z)),
    C.assoc_nat (C.id X.obj) (C.assocInv X.dual X.obj X.dual) (C.id Z), C.comp_assoc]
  have hpR :
      C.comp (C.assocInv U U Z)
        (C.comp (C.tensorHom (C.assoc X.obj X.dual U) (C.id Z))
          (C.assoc X.obj (C.tensorObj X.dual U) Z)) =
      C.comp (C.assoc X.obj X.dual (C.tensorObj U Z))
        (C.tensorHom (C.id X.obj) (C.assocInv X.dual U Z)) := by
    apply pb0 C (C.tensorHom (C.id X.obj) (C.assoc X.dual U Z))
      (C.tensorHom (C.id X.obj) (C.assocInv X.dual U Z))
      (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
    simp only [C.comp_assoc]
    rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
    rw [C.pentagon X.obj X.dual U Z, <- C.comp_assoc (C.assocInv U U Z), C.assoc_inv_right, C.id_comp]
  rw [<- C.comp_assoc (C.tensorHom (C.assoc X.obj X.dual U) (C.id Z)), <- C.comp_assoc (C.assocInv U U Z), hpR]
  simp only [C.comp_assoc]
  have haR := C.assoc_nat (C.id X.obj) (C.id X.dual) (pe2 C Z X)
  dsimp only [pe2] at haR
  rw [C.tensor_id] at haR
  rw [<- C.comp_assoc (C.tensorHom (C.id U) _), haR, C.comp_assoc]
  congr 1
  rw [<- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0]
  congr 1
  rw [pa0, pa0, pa0, pa0, pa0, pa0]
  simp only [C.comp_assoc]
  have hEvR :
      C.comp (C.tensorHom (C.id X.dual) (C.assocInv X.obj X.dual Z))
        (C.comp (C.assocInv X.dual U Z)
          (C.comp (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id Z))
            (C.comp (C.tensorHom (C.tensorHom X.ev (C.id X.dual)) (C.id Z))
              (C.tensorHom (C.leftUnitor X.dual) (C.id Z))))) =
      C.comp (C.assocInv X.dual X.obj (C.tensorObj X.dual Z))
        (C.comp (C.tensorHom X.ev (C.id (C.tensorObj X.dual Z))) (C.leftUnitor (C.tensorObj X.dual Z))) := by
    rw [<- pd2 C X.dual Z, <- C.comp_assoc (C.tensorHom (C.tensorHom X.ev (C.id X.dual)) (C.id Z)), C.assoc_nat X.ev (C.id X.dual) (C.id Z), C.tensor_id, C.comp_assoc]
    have hp :
        C.comp (C.tensorHom (C.id X.dual) (C.assocInv X.obj X.dual Z))
          (C.comp (C.assocInv X.dual U Z)
            (C.comp (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id Z))
              (C.assoc (C.tensorObj X.dual X.obj) X.dual Z))) =
        C.assocInv X.dual X.obj (C.tensorObj X.dual Z) := by
      apply pb0 C (C.assocInv (C.tensorObj X.dual X.obj) X.dual Z)
        (C.assoc (C.tensorObj X.dual X.obj) X.dual Z) (C.assoc_inv_right _ _ _)
      simp only [C.comp_assoc]
      rw [C.assoc_inv_left, C.comp_id, <- pi3 C X.dual X.obj X.dual Z]
    rw [<- C.comp_assoc (C.tensorHom (C.assocInv X.dual X.obj X.dual) (C.id Z)), <- C.comp_assoc (C.assocInv X.dual U Z), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assocInv X.obj X.dual Z)), hp]
  rw [hEvR]
  have haB := pd6 C (C.id X.dual) (C.id X.obj) (C.braid Z X.dual)
  rw [C.tensor_id] at haB
  rw [<- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.id X.obj) (C.braid Z X.dual))), haB, C.comp_assoc]
  have hcommB :
      C.comp (C.tensorHom (C.id (C.tensorObj X.dual X.obj)) (C.braid Z X.dual))
        (C.comp (C.tensorHom X.ev (C.id (C.tensorObj X.dual Z))) (C.leftUnitor (C.tensorObj X.dual Z))) =
      C.comp (C.tensorHom X.ev (C.id (C.tensorObj Z X.dual)))
        (C.comp (C.leftUnitor (C.tensorObj Z X.dual)) (C.braid Z X.dual)) := by
    rw [<- C.leftUnitor_nat (C.braid Z X.dual), <- C.comp_assoc (C.tensorHom X.ev _), <- C.comp_assoc (C.tensorHom (C.id (C.tensorObj X.dual X.obj)) (C.braid Z X.dual)),
      <- C.tensor_comp, <- C.tensor_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]
  rw [hcommB]
  rw [<- C.comp_assoc (C.tensorHom X.ev (C.id (C.tensorObj Z X.dual))), <- C.comp_assoc (C.assocInv X.dual X.obj (C.tensorObj Z X.dual)), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assoc X.obj Z X.dual)),
    <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.tensorHom (C.braidInv X.obj Z) (C.id X.dual))), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assocInv Z X.obj X.dual)),
    <- C.comp_assoc (C.tensorHom (C.id Z) (C.tensorHom X.ev (C.id X.dual))), <- C.comp_assoc (C.tensorHom (C.id Z) (C.assocInv X.dual X.obj X.dual)), <- C.comp_assoc (C.assoc Z X.dual U),
    <- C.comp_assoc (C.tensorHom (C.braid X.dual Z) (C.id U)), <- C.comp_assoc (C.assocInv X.dual Z U)]
  congr 1
  rw [<- pa0, <- pa0]
  have hL_move :
      C.comp (C.assocInv X.dual Z U)
        (C.comp (C.tensorHom (C.braid X.dual Z) (C.id U))
          (C.comp (C.assoc Z X.dual U)
            (C.tensorHom (C.id Z)
              (C.comp (C.assocInv X.dual X.obj X.dual)
                (C.comp (C.tensorHom X.ev (C.id X.dual)) (C.leftUnitor X.dual)))))) =
      C.comp (C.tensorHom (C.id X.dual) (C.assocInv Z X.obj X.dual))
        (C.comp (C.assocInv X.dual (C.tensorObj Z X.obj) X.dual)
          (C.tensorHom
            (C.comp (C.assocInv X.dual Z X.obj)
              (C.comp (C.tensorHom (C.braid X.dual Z) (C.id X.obj))
                (C.comp (C.assoc Z X.dual X.obj)
                  (C.comp (C.tensorHom (C.id Z) X.ev) (C.rightUnitor Z)))))
            (C.id X.dual))) := by
    rw [pa0, pa0]
    rw [pa1, pa1, pa1, pa1]
    rw [<- C.triangle Z X.dual]
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id Z) X.ev) (C.id X.dual)), C.assoc_nat (C.id Z) X.ev (C.id X.dual), C.comp_assoc]
    have hp_a :
        C.comp (C.tensorHom (C.assoc Z X.dual X.obj) (C.id X.dual)) (C.assoc Z (C.tensorObj X.dual X.obj) X.dual) =
        C.comp (C.assoc (C.tensorObj Z X.dual) X.obj X.dual)
          (C.comp (C.assoc Z X.dual U) (C.tensorHom (C.id Z) (C.assocInv X.dual X.obj X.dual))) := by
      apply pb0 C (C.tensorHom (C.id Z) (C.assoc X.dual X.obj X.dual))
        (C.tensorHom (C.id Z) (C.assocInv X.dual X.obj X.dual))
        (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
      simp only [C.comp_assoc]
      rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
      exact C.pentagon Z X.dual X.obj X.dual
    rw [<- C.comp_assoc (C.tensorHom (C.assoc Z X.dual X.obj) (C.id X.dual)), hp_a]
    simp only [C.comp_assoc]
    have ha_b := C.assoc_nat (C.braid X.dual Z) (C.id X.obj) (C.id X.dual)
    rw [C.tensor_id] at ha_b
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.braid X.dual Z) (C.id X.obj)) (C.id X.dual)), ha_b, C.comp_assoc]
    rw [<- C.comp_assoc (C.assocInv X.dual (C.tensorObj Z X.obj) X.dual), <- C.comp_assoc (C.tensorHom (C.id X.dual) (C.assocInv Z X.obj X.dual)), <- pi3 C X.dual Z X.obj X.dual, C.comp_assoc,
      <- C.comp_assoc (C.assocInv (C.tensorObj X.dual Z) X.obj X.dual), C.assoc_inv_right, C.id_comp]
  rw [hL_move, pp8 C Z X]
  rw [pa1, pa1, pa1]
  rw [<- pd2 C Z X.dual, <- C.comp_assoc (C.tensorHom (C.tensorHom X.ev (C.id Z)) (C.id X.dual)), C.assoc_nat X.ev (C.id Z) (C.id X.dual), C.tensor_id, C.comp_assoc]
  have hp_b :
      C.comp (C.tensorHom (C.assocInv X.dual X.obj Z) (C.id X.dual))
        (C.assoc (C.tensorObj X.dual X.obj) Z X.dual) =
      C.comp (C.assoc X.dual (C.tensorObj X.obj Z) X.dual)
        (C.comp (C.tensorHom (C.id X.dual) (C.assoc X.obj Z X.dual))
          (C.assocInv X.dual X.obj (C.tensorObj Z X.dual))) := by
    rw [<- pj2 C X.dual X.obj Z X.dual]
  rw [<- C.comp_assoc (C.tensorHom (C.assocInv X.dual X.obj Z) (C.id X.dual)), hp_b]
  simp only [C.comp_assoc]
  rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id X.dual) (C.braidInv X.obj Z)) (C.id X.dual)), C.assoc_nat (C.id X.dual) (C.braidInv X.obj Z) (C.id X.dual), C.comp_assoc]
  rw [<- C.comp_assoc (C.assocInv X.dual (C.tensorObj Z X.obj) X.dual), C.assoc_inv_right, C.id_comp]
private def pw5 (C : BraidedMonoidalCat) (A : AlgData C) (X : DualizableObj C) :
    AlgIso C (algTensorData C A (endAlgData C X)) (algTensorData C (endAlgData C X) A) where
  hom := pe2 C A.obj X
  inv := ps3 C A.obj X
  hom_inv := pA1 C A.obj X
  inv_hom := pA0 C A.obj X
  map_unit := by
    dsimp [algTensorData, endAlgData]
    let U := C.tensorObj X.obj X.dual
    have hsplit1 : C.tensorHom A.unit X.coev =
        C.comp (C.tensorHom (C.id C.tensorUnit) X.coev) (C.tensorHom A.unit (C.id U)) := by
      rw [<- C.tensor_comp, C.id_comp, C.comp_id]
    have hsplit2 : C.tensorHom X.coev A.unit =
        C.comp (C.tensorHom X.coev (C.id C.tensorUnit)) (C.tensorHom (C.id U) A.unit) := by
      rw [<- C.tensor_comp, C.comp_id, C.id_comp]
    rw [hsplit1, hsplit2]
    simp only [C.comp_assoc]
    rw [pu9 C A.unit X, pz6 C X]
    simp only [C.comp_assoc]
    rw [<- C.comp_assoc (C.tensorHom (C.id C.tensorUnit) X.coev), C.leftUnitor_nat X.coev, <- C.comp_assoc (C.leftUnitorInv C.tensorUnit), <- C.comp_assoc (C.leftUnitorInv C.tensorUnit), C.leftUnitor_inv_right, C.id_comp]
    have hR : C.comp (C.leftUnitorInv C.tensorUnit) (C.tensorHom X.coev (C.id C.tensorUnit)) =
        C.comp X.coev (C.rightUnitorInv U) := by
      apply pb0 C (C.rightUnitor U) (C.rightUnitorInv U) (C.rightUnitor_inv_left U)
      rw [C.comp_assoc, C.comp_assoc, C.rightUnitor_inv_right, C.comp_id, C.rightUnitor_nat X.coev, <- C.comp_assoc, <- pc4 C, C.leftUnitor_inv_right, C.id_comp]
    rw [<- C.comp_assoc (C.leftUnitorInv C.tensorUnit), hR, C.comp_assoc]
  map_mul := by
    dsimp [algTensorData, pc3, ph7]
    let U := C.tensorObj X.obj X.dual
    let mU : C.Hom (C.tensorObj U U) U := (endAlgData C X).mul
    have hsplitL : C.tensorHom A.mul mU =
        C.comp (C.tensorHom (C.id (C.tensorObj A.obj A.obj)) mU) (C.tensorHom A.mul (C.id U)) := by
      rw [<- C.tensor_comp, C.id_comp, C.comp_id]
    have hsplitR : C.tensorHom mU A.mul =
        C.comp (C.tensorHom mU (C.id (C.tensorObj A.obj A.obj))) (C.tensorHom (C.id U) A.mul) := by
      rw [<- C.tensor_comp, C.comp_id, C.id_comp]
    change C.comp
        (C.comp (C.assoc A.obj U (C.tensorObj A.obj U))
          (C.comp (C.tensorHom (C.id A.obj) (C.assocInv U A.obj U))
            (C.comp (C.tensorHom (C.id A.obj) (C.tensorHom (C.braid U A.obj) (C.id U)))
              (C.comp (C.tensorHom (C.id A.obj) (C.assoc A.obj U U))
                (C.comp (C.assocInv A.obj A.obj (C.tensorObj U U)) (C.tensorHom A.mul mU))))))
        (pe2 C A.obj X) =
      C.comp (C.tensorHom (pe2 C A.obj X) (pe2 C A.obj X))
        (C.comp (C.assoc U A.obj (C.tensorObj U A.obj))
          (C.comp (C.tensorHom (C.id U) (C.assocInv A.obj U A.obj))
            (C.comp (C.tensorHom (C.id U) (C.tensorHom (C.braid A.obj U) (C.id A.obj)))
              (C.comp (C.tensorHom (C.id U) (C.assoc U A.obj A.obj))
                (C.comp (C.assocInv U U (C.tensorObj A.obj A.obj)) (C.tensorHom mU A.mul))))))
    rw [hsplitL, hsplitR]
    simp only [C.comp_assoc]
    rw [pu9 C A.mul X]
    rw [<- C.comp_assoc (C.tensorHom (C.id (C.tensorObj A.obj A.obj)) mU), <- C.comp_assoc (C.assocInv A.obj A.obj (C.tensorObj U U)), <- C.comp_assoc (C.tensorHom (C.id A.obj) (C.assoc A.obj U U)),
      <- C.comp_assoc (C.tensorHom (C.id A.obj) (C.tensorHom (C.braid U A.obj) (C.id U))), <- C.comp_assoc (C.tensorHom (C.id A.obj) (C.assocInv U A.obj U)), <- C.comp_assoc (C.assoc A.obj U (C.tensorObj A.obj U))]
    rw [<- C.comp_assoc (C.assocInv U U (C.tensorObj A.obj A.obj)), <- C.comp_assoc (C.tensorHom (C.id U) (C.assoc U A.obj A.obj)), <- C.comp_assoc (C.tensorHom (C.id U) (C.tensorHom (C.braid A.obj U) (C.id A.obj))),
      <- C.comp_assoc (C.tensorHom (C.id U) (C.assocInv A.obj U A.obj)), <- C.comp_assoc (C.assoc U A.obj (C.tensorObj U A.obj)), <- C.comp_assoc (C.tensorHom (pe2 C A.obj X) (pe2 C A.obj X))]
    congr 1
    rw [px3 C A.obj A.obj X]
    have ha1 := pd6 C (C.id A.obj) (C.id A.obj) mU
    rw [C.tensor_id] at ha1
    rw [<- C.comp_assoc (C.assocInv A.obj A.obj (C.tensorObj U U)), <- ha1, C.comp_assoc, <- C.comp_assoc (C.assocInv A.obj A.obj U), C.assoc_inv_right, C.id_comp]
    have hR2 :
        C.comp (C.tensorHom (C.id A.obj) (C.assocInv U A.obj U))
          (C.comp (C.tensorHom (C.id A.obj) (C.tensorHom (C.braid U A.obj) (C.id U)))
            (C.comp (C.tensorHom (C.id A.obj) (C.assoc A.obj U U))
              (C.comp (C.tensorHom (C.id A.obj) (C.tensorHom (C.id A.obj) mU))
                (C.tensorHom (C.id A.obj) (pe2 C A.obj X))))) =
        C.comp (C.tensorHom (C.id A.obj) (C.tensorHom (C.id U) (pe2 C A.obj X)))
          (C.comp (C.tensorHom (C.id A.obj) (C.assocInv U U A.obj))
            (C.tensorHom (C.id A.obj) (C.tensorHom mU (C.id A.obj)))) := by
      rw [<- pa0, <- pa0, <- pa0, <- pa0, <- pa0, <- pa0]
      congr 1
      exact pz8 C A.obj X
    rw [<- C.comp_assoc (C.tensorHom (C.id A.obj) (C.tensorHom (C.id A.obj) mU)), <- C.comp_assoc (C.tensorHom (C.id A.obj) (C.assoc A.obj U U)), <- C.comp_assoc (C.tensorHom (C.id A.obj) (C.tensorHom (C.braid U A.obj) (C.id U))),
      <- C.comp_assoc (C.tensorHom (C.id A.obj) (C.assocInv U A.obj U)), hR2]
    simp only [C.comp_assoc]
    have ha2 := C.assoc_nat (C.id A.obj) (C.id U) (pe2 C A.obj X)
    rw [C.tensor_id] at ha2
    rw [<- C.comp_assoc (C.assoc A.obj U (C.tensorObj A.obj U)), <- ha2, C.comp_assoc]
    have hsplitC :
        C.tensorHom (pe2 C A.obj X) (pe2 C A.obj X) =
        C.comp (C.tensorHom (C.id (C.tensorObj A.obj U)) (pe2 C A.obj X))
          (C.tensorHom (pe2 C A.obj X) (C.id (C.tensorObj U A.obj))) := by
      rw [<- C.tensor_comp, C.id_comp, C.comp_id]
    rw [hsplitC]
    simp only [C.comp_assoc]
    congr 1
    have ha3 := pd6 C (C.id A.obj) mU (C.id A.obj)
    rw [<- C.comp_assoc (C.tensorHom (C.id A.obj) (C.tensorHom mU (C.id A.obj))), ha3, C.comp_assoc]
    have hEL :
        C.comp (C.tensorHom (C.id A.obj) mU) (pe2 C A.obj X) =
        C.comp (C.assocInv A.obj U U)
          (C.comp (C.tensorHom (pe2 C A.obj X) (C.id U))
            (C.comp (C.assoc U A.obj U)
              (C.comp (C.tensorHom (C.id U) (C.braid A.obj U))
                (C.comp (C.assocInv U U A.obj) (C.tensorHom mU (C.id A.obj)))))) :=
      pA3 C A.obj X
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id A.obj) mU) (C.id A.obj)), <- pa1 (f := C.tensorHom (C.id A.obj) mU), hEL]
    rw [pa1, pa1, pa1, pa1, pa1]
    simp only [C.comp_assoc]
    have ha4 := C.assoc_nat mU (C.id A.obj) (C.id A.obj)
    rw [C.tensor_id] at ha4
    rw [ha4]
    have hp1 :
        C.comp (C.assoc A.obj U (C.tensorObj U A.obj))
          (C.comp (C.tensorHom (C.id A.obj) (C.assocInv U U A.obj))
            (C.comp (C.assocInv A.obj (C.tensorObj U U) A.obj)
              (C.tensorHom (C.assocInv A.obj U U) (C.id A.obj)))) =
        C.assocInv (C.tensorObj A.obj U) U A.obj := by
      rw [<- pi3 C A.obj U U A.obj, <- C.comp_assoc, C.assoc_inv_left, C.id_comp]
    rw [<- C.comp_assoc (C.assocInv A.obj (C.tensorObj U U) A.obj), <- C.comp_assoc (C.tensorHom (C.id A.obj) (C.assocInv U U A.obj)), <- C.comp_assoc (C.assoc A.obj U (C.tensorObj U A.obj)), hp1]
    have ha5 := pd6 C (pe2 C A.obj X) (C.id U) (C.id A.obj)
    rw [C.tensor_id] at ha5
    rw [<- C.comp_assoc (C.assocInv (C.tensorObj A.obj U) U A.obj), <- ha5, C.comp_assoc]
    congr 1
    have hp2 :
        C.comp (C.tensorHom (C.assocInv U U A.obj) (C.id A.obj))
          (C.assoc (C.tensorObj U U) A.obj A.obj) =
        C.comp (C.assoc U (C.tensorObj U A.obj) A.obj)
          (C.comp (C.tensorHom (C.id U) (C.assoc U A.obj A.obj))
            (C.assocInv U U (C.tensorObj A.obj A.obj))) := by
      rw [<- pj2 C U U A.obj A.obj]
    rw [<- C.comp_assoc (C.tensorHom (C.assocInv U U A.obj) (C.id A.obj)), hp2]
    simp only [C.comp_assoc]
    rw [<- C.comp_assoc (C.tensorHom (C.tensorHom (C.id U) (C.braid A.obj U)) (C.id A.obj)), C.assoc_nat (C.id U) (C.braid A.obj U) (C.id A.obj), C.comp_assoc]
    have hp3 :
        C.comp (C.assocInv (C.tensorObj U A.obj) U A.obj)
          (C.comp (C.tensorHom (C.assoc U A.obj U) (C.id A.obj))
            (C.assoc U (C.tensorObj A.obj U) A.obj)) =
        C.comp (C.assoc U A.obj (C.tensorObj U A.obj))
          (C.tensorHom (C.id U) (C.assocInv A.obj U A.obj)) := by
      apply pb0 C (C.tensorHom (C.id U) (C.assoc A.obj U A.obj))
        (C.tensorHom (C.id U) (C.assocInv A.obj U A.obj))
        (by rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_left, C.tensor_id])
      simp only [C.comp_assoc]
      rw [<- C.tensor_comp, C.id_comp, C.assoc_inv_right, C.tensor_id, C.comp_id]
      rw [C.pentagon U A.obj U A.obj, <- C.comp_assoc (C.assocInv (C.tensorObj U A.obj) U A.obj), C.assoc_inv_right, C.id_comp]
    rw [<- C.comp_assoc (C.tensorHom (C.assoc U A.obj U) (C.id A.obj)), <- C.comp_assoc (C.assocInv (C.tensorObj U A.obj) U A.obj), hp3]
    simp only [C.comp_assoc]
/-! ## Section 2C: Brauer Equivalence and Unique Brauer-Picard Group -/
private def pz9 (C : BraidedMonoidalCat) :
    AlgIso C (endAlgData C (ps4 C)) (unitAlgData C) where
  hom := C.leftUnitor C.tensorUnit
  inv := C.leftUnitorInv C.tensorUnit
  hom_inv := C.leftUnitor_inv_left C.tensorUnit
  inv_hom := C.leftUnitor_inv_right C.tensorUnit
  map_unit := by
    dsimp [endAlgData, ps4, unitAlgData]
    exact C.leftUnitor_inv_right C.tensorUnit
  map_mul := by
    dsimp [endAlgData, ps4, unitAlgData]
    have h1 :
        C.comp (C.assocInv C.tensorUnit C.tensorUnit C.tensorUnit)
          (C.tensorHom (C.leftUnitor C.tensorUnit) (C.id C.tensorUnit)) =
        C.leftUnitor (C.tensorObj C.tensorUnit C.tensorUnit) := by
      rw [<- pd2 C C.tensorUnit C.tensorUnit, <- C.comp_assoc, C.assoc_inv_right, C.id_comp]
    rw [<- pa0, <- pa0, <- C.comp_assoc (C.assocInv _ _ _), h1, pa0]
    rw [C.comp_assoc, C.comp_assoc, C.leftUnitor_nat (C.leftUnitor C.tensorUnit), <- C.comp_assoc (C.tensorHom (C.id C.tensorUnit) (C.leftUnitor (C.tensorObj C.tensorUnit C.tensorUnit))),
      C.leftUnitor_nat (C.leftUnitor (C.tensorObj C.tensorUnit C.tensorUnit)), <- C.comp_assoc (C.assoc C.tensorUnit C.tensorUnit (C.tensorObj C.tensorUnit C.tensorUnit)),
      <- C.comp_assoc (C.assoc C.tensorUnit C.tensorUnit (C.tensorObj C.tensorUnit C.tensorUnit)), pd2 C C.tensorUnit (C.tensorObj C.tensorUnit C.tensorUnit)]
    have hsplit : C.tensorHom (C.leftUnitor C.tensorUnit) (C.leftUnitor C.tensorUnit) =
        C.comp (C.tensorHom (C.leftUnitor C.tensorUnit) (C.id (C.tensorObj C.tensorUnit C.tensorUnit)))
          (C.tensorHom (C.id C.tensorUnit) (C.leftUnitor C.tensorUnit)) := by
      rw [<- C.tensor_comp, C.comp_id, C.id_comp]
    conv => rhs; rw [hsplit, C.comp_assoc, C.leftUnitor_nat (C.leftUnitor C.tensorUnit)]
    exact C.comp_assoc _ _ _
private theorem pd4 {C : BraidedMonoidalCat} {A B : AlgData C}
    (e : AlgIso C A B) : BrauerEquiv C A B :=
  ⟨ps4 C, ps4 C, ⟨ph5 e (pj8 C (endAlgData C (ps4 C)))⟩⟩
private theorem pc9 (C : BraidedMonoidalCat) (A : AlgData C) :
    BrauerEquiv C A A :=
  pd4 (pj8 C A)
private theorem pl1 {C : BraidedMonoidalCat} {A B : AlgData C}
    (h : BrauerEquiv C A B) : BrauerEquiv C B A := by
  rcases h with ⟨X, Y, ⟨e⟩⟩
  exact ⟨Y, X, ⟨pj4 e⟩⟩
private theorem pe3 {C : BraidedMonoidalCat} {A B D : AlgData C}
    (h1 : BrauerEquiv C A B) (h2 : BrauerEquiv C B D) : BrauerEquiv C A D := by
  rcases h1 with ⟨X1, Y1, ⟨e1⟩⟩
  rcases h2 with ⟨X2, Y2, ⟨e2⟩⟩
  refine ⟨pk1 C X1 X2, pk1 C Y2 Y1, ⟨?_⟩⟩
  have s1 : AlgIso C (algTensorData C A (endAlgData C (pk1 C X1 X2)))
      (algTensorData C (algTensorData C A (endAlgData C X1)) (endAlgData C X2)) :=
    pg0
      (ph5 (pj8 C A) (pj4 (pq7 C X1 X2)))
      (pj4 (ph4 C A (endAlgData C X1) (endAlgData C X2)))
  have s2 : AlgIso C (algTensorData C (algTensorData C A (endAlgData C X1)) (endAlgData C X2))
      (algTensorData C (algTensorData C B (endAlgData C Y1)) (endAlgData C X2)) :=
    ph5 e1 (pj8 C (endAlgData C X2))
  have s3 : AlgIso C (algTensorData C (algTensorData C B (endAlgData C Y1)) (endAlgData C X2))
      (algTensorData C (algTensorData C B (endAlgData C X2)) (endAlgData C Y1)) :=
    pg0 (ph4 C B (endAlgData C Y1) (endAlgData C X2))
      (pg0 (ph5 (pj8 C B) (pw5 C (endAlgData C Y1) X2))
        (pj4 (ph4 C B (endAlgData C X2) (endAlgData C Y1))))
  have s4 : AlgIso C (algTensorData C (algTensorData C B (endAlgData C X2)) (endAlgData C Y1))
      (algTensorData C (algTensorData C D (endAlgData C Y2)) (endAlgData C Y1)) :=
    ph5 e2 (pj8 C (endAlgData C Y1))
  have s5 : AlgIso C (algTensorData C (algTensorData C D (endAlgData C Y2)) (endAlgData C Y1))
      (algTensorData C D (endAlgData C (pk1 C Y2 Y1))) :=
    pg0 (ph4 C D (endAlgData C Y2) (endAlgData C Y1))
      (ph5 (pj8 C D) (pq7 C Y2 Y1))
  exact pg0 s1 (pg0 s2 (pg0 s3 (pg0 s4 s5)))
private theorem pg1 {C : BraidedMonoidalCat} {A1 B1 A2 B2 : AlgData C}
    (h1 : BrauerEquiv C A1 B1) (h2 : BrauerEquiv C A2 B2) :
    BrauerEquiv C (algTensorData C A1 A2) (algTensorData C B1 B2) := by
  rcases h1 with ⟨X1, Y1, ⟨e1⟩⟩
  rcases h2 with ⟨X2, Y2, ⟨e2⟩⟩
  refine ⟨pk1 C X1 X2, pk1 C Y1 Y2, ⟨?_⟩⟩
  have reorg : ∀ (P Q : AlgData C) (U V : DualizableObj C), AlgIso C (algTensorData C (algTensorData C P Q) (endAlgData C (pk1 C U V)))
        (algTensorData C (algTensorData C P (endAlgData C U)) (algTensorData C Q (endAlgData C V))) := by
    intro P Q U V
    exact pg0
      (ph5 (pj8 C (algTensorData C P Q)) (pj4 (pq7 C U V)))
      (pg0 (ph4 C P Q (algTensorData C (endAlgData C U) (endAlgData C V)))
        (pg0
          (ph5 (pj8 C P)
            (pg0 (pj4 (ph4 C Q (endAlgData C U) (endAlgData C V)))
              (pg0 (ph5 (pw5 C Q U) (pj8 C (endAlgData C V)))
                (ph4 C (endAlgData C U) Q (endAlgData C V)))))
          (pj4 (ph4 C P (endAlgData C U) (algTensorData C Q (endAlgData C V))))))
  exact pg0 (reorg A1 A2 X1 X2)
    (pg0 (ph5 e1 e2) (pj4 (reorg B1 B2 Y1 Y2)))
private theorem pl4 {C : BraidedMonoidalCat} {A : AlgData C}
    (h : SplitsIn C A) : BrauerEquiv C A (unitAlgData C) := by
  rcases h with ⟨X, ⟨e⟩⟩
  refine ⟨ps4 C, X, ⟨?_⟩⟩
  exact pg0 (ph5 e (pz9 C))
    (pg0 (po2 C (endAlgData C X))
      (pj4 (pj3 C (endAlgData C X))))
private theorem pB1 {α : Type} {r : α -> α -> Prop}
    (hrefl : ∀ x, r x x) (hsymm : ∀ {x y}, r x y -> r y x)
    (htrans : ∀ {x y z}, r x y -> r y z -> r x z)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r -> Prop := Quot.lift (fun x => r a x)
    (fun _ _ hxy => propext ⟨fun hax => htrans hax hxy, fun hay => htrans hay (hsymm hxy)⟩)
  have hP : r a a = r a b := congrArg P h
  exact Eq.mp hP (hrefl a)
private abbrev pf7 (C : BraidedMonoidalCat) : AzumayaObj C -> AzumayaObj C -> Prop :=
  fun a b => BrauerEquiv C a.alg b.alg
private theorem pi4 {C : BraidedMonoidalCat} {a b : AzumayaObj C}
    (h : BrauerEquiv C a.alg b.alg) :
    (Quot.mk (pf7 C) a : PicardCarrier C) = Quot.mk (pf7 C) b :=
  Quot.sound h
private theorem pk2 {C : BraidedMonoidalCat} {P : PicardCarrier C -> Prop}
    (h : ∀ a : AzumayaObj C, P (Quot.mk (pf7 C) a)) (x : PicardCarrier C) : P x :=
  Quot.ind h x
private theorem pl6 {C : BraidedMonoidalCat} {a b : AzumayaObj C}
    (h : (Quot.mk (pf7 C) a : PicardCarrier C) = Quot.mk (pf7 C) b) :
    BrauerEquiv C a.alg b.alg :=
  pB1 (r := pf7 C) (fun x => pc9 C x.alg) (fun h => pl1 h)
    (fun h1 h2 => pe3 h1 h2) h
private def pk0 (C : BraidedMonoidalCat) : AzumayaObj C where
  alg := unitAlgData C
  invAlg := unitAlgData C
  alg_isAlg := ps5 C
  inv_isAlg := ps5 C
  left_inv := pd4 (pj3 C (unitAlgData C))
  right_inv := pd4 (pj3 C (unitAlgData C))
private def pg8 (C : BraidedMonoidalCat) (a b : AzumayaObj C) : AzumayaObj C where
  alg := algTensorData C a.alg b.alg
  invAlg := algTensorData C b.invAlg a.invAlg
  alg_isAlg := pq8 C a.alg b.alg a.alg_isAlg b.alg_isAlg
  inv_isAlg := pq8 C b.invAlg a.invAlg b.inv_isAlg a.inv_isAlg
  left_inv := by
    have h1 : BrauerEquiv C (algTensorData C (algTensorData C b.invAlg a.invAlg) (algTensorData C a.alg b.alg))
        (algTensorData C b.invAlg (algTensorData C (algTensorData C a.invAlg a.alg) b.alg)) :=
      pd4
        (pg0 (ph4 C b.invAlg a.invAlg (algTensorData C a.alg b.alg))
          (ph5 (pj8 C b.invAlg) (pj4 (ph4 C a.invAlg a.alg b.alg))))
    have h2 : BrauerEquiv C (algTensorData C b.invAlg (algTensorData C (algTensorData C a.invAlg a.alg) b.alg))
        (algTensorData C b.invAlg (algTensorData C (unitAlgData C) b.alg)) :=
      pg1 (pc9 C b.invAlg) (pg1 a.left_inv (pc9 C b.alg))
    have h3 : BrauerEquiv C (algTensorData C b.invAlg (algTensorData C (unitAlgData C) b.alg))
        (algTensorData C b.invAlg b.alg) :=
      pd4 (ph5 (pj8 C b.invAlg) (pj3 C b.alg))
    exact pe3 h1 (pe3 h2 (pe3 h3 b.left_inv))
  right_inv := by
    have h1 : BrauerEquiv C (algTensorData C (algTensorData C a.alg b.alg) (algTensorData C b.invAlg a.invAlg))
        (algTensorData C a.alg (algTensorData C (algTensorData C b.alg b.invAlg) a.invAlg)) :=
      pd4
        (pg0 (ph4 C a.alg b.alg (algTensorData C b.invAlg a.invAlg))
          (ph5 (pj8 C a.alg) (pj4 (ph4 C b.alg b.invAlg a.invAlg))))
    have h2 : BrauerEquiv C (algTensorData C a.alg (algTensorData C (algTensorData C b.alg b.invAlg) a.invAlg))
        (algTensorData C a.alg (algTensorData C (unitAlgData C) a.invAlg)) :=
      pg1 (pc9 C a.alg) (pg1 b.right_inv (pc9 C a.invAlg))
    have h3 : BrauerEquiv C (algTensorData C a.alg (algTensorData C (unitAlgData C) a.invAlg))
        (algTensorData C a.alg a.invAlg) :=
      pd4 (ph5 (pj8 C a.alg) (pj3 C a.invAlg))
    exact pe3 h1 (pe3 h2 (pe3 h3 a.right_inv))
private def pq0 (C : BraidedMonoidalCat) (a : AzumayaObj C) : AzumayaObj C where
  alg := a.invAlg
  invAlg := a.alg
  alg_isAlg := a.inv_isAlg
  inv_isAlg := a.alg_isAlg
  left_inv := a.right_inv
  right_inv := a.left_inv
private theorem pz2 {C : BraidedMonoidalCat} {a b : AzumayaObj C}
    (h : BrauerEquiv C a.alg b.alg) : BrauerEquiv C a.invAlg b.invAlg := by
  have h1 : BrauerEquiv C a.invAlg (algTensorData C a.invAlg (unitAlgData C)) :=
    pd4 (pj4 (po2 C a.invAlg))
  have h2 : BrauerEquiv C (algTensorData C a.invAlg (unitAlgData C))
      (algTensorData C a.invAlg (algTensorData C b.alg b.invAlg)) :=
    pg1 (pc9 C a.invAlg) (pl1 b.right_inv)
  have h3 : BrauerEquiv C (algTensorData C a.invAlg (algTensorData C b.alg b.invAlg))
      (algTensorData C (algTensorData C a.invAlg a.alg) b.invAlg) :=
    pe3
      (pd4 (pj4 (ph4 C a.invAlg b.alg b.invAlg)))
      (pg1 (pg1 (pc9 C a.invAlg) (pl1 h))
        (pc9 C b.invAlg))
  have h4 : BrauerEquiv C (algTensorData C (algTensorData C a.invAlg a.alg) b.invAlg)
      (algTensorData C (unitAlgData C) b.invAlg) :=
    pg1 a.left_inv (pc9 C b.invAlg)
  have h5 : BrauerEquiv C (algTensorData C (unitAlgData C) b.invAlg) b.invAlg :=
    pd4 (pj3 C b.invAlg)
  exact pe3 h1 (pe3 h2 (pe3 h3 (pe3 h4 h5)))
private def ph8 (C : BraidedMonoidalCat) : GroupData (PicardCarrier C) where
  mul := fun x y =>
    Quot.lift (r := pf7 C)
      (fun a =>
        Quot.lift (r := pf7 C)
          (fun b => (Quot.mk (pf7 C) (pg8 C a b) : PicardCarrier C))
          (fun _ _ hb => pi4 (pg1 (pc9 C a.alg) hb)) y)
      (fun a1 a2 ha =>
        pk2 (P := fun z =>
          Quot.lift (r := pf7 C)
            (fun b => (Quot.mk (pf7 C) (pg8 C a1 b) : PicardCarrier C))
            (fun _ _ hb => pi4 (pg1 (pc9 C a1.alg) hb)) z =
          Quot.lift (r := pf7 C)
            (fun b => (Quot.mk (pf7 C) (pg8 C a2 b) : PicardCarrier C))
            (fun _ _ hb => pi4 (pg1 (pc9 C a2.alg) hb)) z)
          (fun b => pi4 (pg1 ha (pc9 C b.alg))) y) x
  one := Quot.mk (pf7 C) (pk0 C)
  inv := Quot.lift (r := pf7 C)
    (fun a => (Quot.mk (pf7 C) (pq0 C a) : PicardCarrier C))
    (fun _ _ h => pi4 (pz2 h))
  mul_assoc := fun x y z => by
    revert x y z
    refine pk2 fun a => pk2 fun b => pk2 fun c => ?_
    exact pi4 (a := pg8 C (pg8 C a b) c)
      (b := pg8 C a (pg8 C b c))
      (pd4 (ph4 C a.alg b.alg c.alg))
  one_mul := fun x => by
    revert x
    refine pk2 fun a => ?_
    exact pi4 (a := pg8 C (pk0 C) a) (b := a)
      (pd4 (pj3 C a.alg))
  mul_one := fun x => by
    revert x
    refine pk2 fun a => ?_
    exact pi4 (a := pg8 C a (pk0 C)) (b := a)
      (pd4 (po2 C a.alg))
  inv_mul := fun x => by
    revert x
    refine pk2 fun a => ?_
    exact pi4 (a := pg8 C (pq0 C a) a) (b := pk0 C) a.left_inv
  mul_inv := fun x => by
    revert x
    refine pk2 fun a => ?_
    exact pi4 (a := pg8 C a (pq0 C a)) (b := pk0 C) a.right_inv
private theorem pf0 (C : BraidedMonoidalCat) :
    IsPicardGroup C (ph8 C) := by
  refine ⟨?_, ?_, ?_⟩
  . intro a h
    dsimp [ph8]
    exact pi4 (b := pk0 C) h
  . intro a b c h
    dsimp [ph8]
    exact pi4 (a := pg8 C a b) (b := c) (pl1 h)
  . intro a b h
    dsimp [ph8]
    exact pi4 (a := pq0 C a) (b := b) (pl1 h)
private theorem pu3 (C : BraidedMonoidalCat)
    (G G' : GroupData (PicardCarrier C)) (hG : IsPicardGroup C G) (hG' : IsPicardGroup C G') :
    (∀ x y, G'.mul x y = G.mul x y) /\ G'.one = G.one /\ (∀ x, G'.inv x = G.inv x) := by
  refine ⟨?_, ?_, ?_⟩
  . refine pk2 fun a => pk2 fun b => ?_
    rw [hG'.2.1 a b (pg8 C a b) (pc9 C _), hG.2.1 a b (pg8 C a b) (pc9 C _)]
  . rw [<- hG'.1 (pk0 C) (pc9 C _), hG.1 (pk0 C) (pc9 C _)]
  . refine pk2 fun a => ?_
    rw [hG'.2.2 a (pq0 C a) (pc9 C _), hG.2.2 a (pq0 C a) (pc9 C _)]
/-! ## Section 3: Base Change, Picard Induction, Center Compatibility, Retractions, and Towers -/
private theorem pt7 {E C : BraidedMonoidalCat} (F : BraidedFunctor E C)
    {X₁ Y₁ X₂ Y₂ : E.Obj} (f : E.Hom X₁ Y₁) (g : E.Hom X₂ Y₂) :
    C.comp (F.map (E.tensorHom f g)) (F.muInv Y₁ Y₂) =
    C.comp (F.muInv X₁ X₂) (C.tensorHom (F.map f) (F.map g)) := by
  calc C.comp (F.map (E.tensorHom f g)) (F.muInv Y₁ Y₂)
      = C.comp (C.id (F.obj (E.tensorObj X₁ X₂)))
          (C.comp (F.map (E.tensorHom f g)) (F.muInv Y₁ Y₂)) := (C.id_comp _).symm
    _ = C.comp (C.comp (F.muInv X₁ X₂) (F.mu X₁ X₂))
          (C.comp (F.map (E.tensorHom f g)) (F.muInv Y₁ Y₂)) := by rw [F.mu_inv_right]
    _ = C.comp (F.muInv X₁ X₂)
          (C.comp (C.comp (F.mu X₁ X₂) (F.map (E.tensorHom f g))) (F.muInv Y₁ Y₂)) := by
        simp only [C.comp_assoc]
    _ = C.comp (F.muInv X₁ X₂)
          (C.comp (C.comp (C.tensorHom (F.map f) (F.map g)) (F.mu Y₁ Y₂)) (F.muInv Y₁ Y₂)) := by
        rw [<- F.mu_nat]
    _ = C.comp (F.muInv X₁ X₂) (C.tensorHom (F.map f) (F.map g)) := by
        rw [C.comp_assoc, F.mu_inv_left, C.comp_id]
private theorem pr2 {E C : BraidedMonoidalCat} (F : BraidedFunctor E C)
    (X Y Z : E.Obj) :
    C.comp (C.tensorHom (C.id (F.obj X)) (F.mu Y Z))
      (C.comp (F.mu X (E.tensorObj Y Z)) (F.map (E.assocInv X Y Z))) =
    C.comp (C.assocInv (F.obj X) (F.obj Y) (F.obj Z))
      (C.comp (C.tensorHom (F.mu X Y) (C.id (F.obj Z))) (F.mu (E.tensorObj X Y) Z)) := by
  have h1 := F.map_assoc X Y Z
  calc C.comp (C.tensorHom (C.id (F.obj X)) (F.mu Y Z))
        (C.comp (F.mu X (E.tensorObj Y Z)) (F.map (E.assocInv X Y Z)))
      = C.comp (C.assocInv (F.obj X) (F.obj Y) (F.obj Z))
          (C.comp (C.assoc (F.obj X) (F.obj Y) (F.obj Z))
            (C.comp (C.tensorHom (C.id (F.obj X)) (F.mu Y Z))
              (C.comp (F.mu X (E.tensorObj Y Z)) (F.map (E.assocInv X Y Z))))) := by
        rw [<- C.comp_assoc (C.assocInv _ _ _), C.assoc_inv_right, C.id_comp]
    _ = C.comp (C.assocInv (F.obj X) (F.obj Y) (F.obj Z))
          (C.comp (C.comp (C.assoc (F.obj X) (F.obj Y) (F.obj Z))
            (C.comp (C.tensorHom (C.id (F.obj X)) (F.mu Y Z)) (F.mu X (E.tensorObj Y Z))))
            (F.map (E.assocInv X Y Z))) := by
        simp only [C.comp_assoc]
    _ = C.comp (C.assocInv (F.obj X) (F.obj Y) (F.obj Z))
          (C.comp (C.comp (C.tensorHom (F.mu X Y) (C.id (F.obj Z)))
            (C.comp (F.mu (E.tensorObj X Y) Z) (F.map (E.assoc X Y Z))))
            (F.map (E.assocInv X Y Z))) := by
        rw [<- h1]
    _ = C.comp (C.assocInv (F.obj X) (F.obj Y) (F.obj Z))
          (C.comp (C.tensorHom (F.mu X Y) (C.id (F.obj Z))) (F.mu (E.tensorObj X Y) Z)) := by
        rw [C.comp_assoc, C.comp_assoc, <- F.map_comp, E.assoc_inv_left, F.map_id, C.comp_id]
private theorem ps1 {E C : BraidedMonoidalCat} (F : BraidedFunctor E C)
    (X : E.Obj) :
    C.comp (F.map (E.leftUnitorInv X)) (F.muInv E.tensorUnit X) =
    C.comp (C.leftUnitorInv (F.obj X)) (C.tensorHom F.eps (C.id (F.obj X))) := by
  have h1 := F.map_leftUnitor X
  calc C.comp (F.map (E.leftUnitorInv X)) (F.muInv E.tensorUnit X)
      = C.comp (C.leftUnitorInv (F.obj X))
          (C.comp (C.leftUnitor (F.obj X))
            (C.comp (F.map (E.leftUnitorInv X)) (F.muInv E.tensorUnit X))) := by
        rw [<- C.comp_assoc (C.leftUnitorInv _), C.leftUnitor_inv_right, C.id_comp]
    _ = C.comp (C.leftUnitorInv (F.obj X))
          (C.comp (C.tensorHom F.eps (C.id (F.obj X)))
            (C.comp (F.mu E.tensorUnit X)
              (C.comp (F.map (E.leftUnitor X))
                (C.comp (F.map (E.leftUnitorInv X)) (F.muInv E.tensorUnit X))))) := by
        rw [<- h1]; simp only [C.comp_assoc]
    _ = C.comp (C.leftUnitorInv (F.obj X)) (C.tensorHom F.eps (C.id (F.obj X))) := by
        rw [<- C.comp_assoc (F.map (E.leftUnitor X)), <- F.map_comp, E.leftUnitor_inv_left, F.map_id, C.id_comp, F.mu_inv_left, C.comp_id]
private theorem pw2 {E C : BraidedMonoidalCat} (F : BraidedFunctor E C)
    (X : E.Obj) :
    C.comp (F.map (E.rightUnitorInv X)) (F.muInv X E.tensorUnit) =
    C.comp (C.rightUnitorInv (F.obj X)) (C.tensorHom (C.id (F.obj X)) F.eps) := by
  have h1 := F.map_rightUnitor X
  calc C.comp (F.map (E.rightUnitorInv X)) (F.muInv X E.tensorUnit)
      = C.comp (C.rightUnitorInv (F.obj X))
          (C.comp (C.rightUnitor (F.obj X))
            (C.comp (F.map (E.rightUnitorInv X)) (F.muInv X E.tensorUnit))) := by
        rw [<- C.comp_assoc (C.rightUnitorInv _), C.rightUnitor_inv_right, C.id_comp]
    _ = C.comp (C.rightUnitorInv (F.obj X))
          (C.comp (C.tensorHom (C.id (F.obj X)) F.eps)
            (C.comp (F.mu X E.tensorUnit)
              (C.comp (F.map (E.rightUnitor X))
                (C.comp (F.map (E.rightUnitorInv X)) (F.muInv X E.tensorUnit))))) := by
        rw [<- h1]; simp only [C.comp_assoc]
    _ = C.comp (C.rightUnitorInv (F.obj X)) (C.tensorHom (C.id (F.obj X)) F.eps) := by
        rw [<- C.comp_assoc (F.map (E.rightUnitor X)), <- F.map_comp, E.rightUnitor_inv_left, F.map_id, C.id_comp, F.mu_inv_left, C.comp_id]
private def pv3 {E C : BraidedMonoidalCat} (F : BraidedFunctor E C)
    (X : DualizableObj E) : DualizableObj C where
  obj := F.obj X.obj
  dual := F.obj X.dual
  ev := C.comp (F.mu X.dual X.obj) (C.comp (F.map X.ev) F.epsInv)
  coev := C.comp F.eps (C.comp (F.map X.coev) (F.muInv X.obj X.dual))
  retract := C.comp (F.mu X.obj X.dual) (C.comp (F.map X.retract) F.epsInv)
  retract_coev := by
    calc C.comp (C.comp F.eps (C.comp (F.map X.coev) (F.muInv X.obj X.dual)))
          (C.comp (F.mu X.obj X.dual) (C.comp (F.map X.retract) F.epsInv))
        = C.comp F.eps (C.comp (F.map X.coev)
            (C.comp (C.comp (F.muInv X.obj X.dual) (F.mu X.obj X.dual))
              (C.comp (F.map X.retract) F.epsInv))) := by simp only [C.comp_assoc]
      _ = C.comp F.eps (C.comp (F.map (E.comp X.coev X.retract)) F.epsInv) := by
          rw [F.mu_inv_right, C.id_comp, <- C.comp_assoc (F.map X.coev), <- F.map_comp]
      _ = C.id C.tensorUnit := by
          rw [X.retract_coev, F.map_id, C.id_comp, F.eps_inv_left]
  zig := by
    have hstep1 :
        C.comp (C.leftUnitorInv (F.obj X.obj))
          (C.tensorHom (C.comp F.eps (C.comp (F.map X.coev) (F.muInv X.obj X.dual))) (C.id (F.obj X.obj))) =
        C.comp (F.map (E.leftUnitorInv X.obj))
          (C.comp (F.map (E.tensorHom X.coev (E.id X.obj)))
            (C.comp (F.muInv (E.tensorObj X.obj X.dual) X.obj)
              (C.tensorHom (F.muInv X.obj X.dual) (C.id (F.obj X.obj))))) := by
      rw [pa1, pa1, <- C.comp_assoc (C.leftUnitorInv _), <- ps1 F X.obj, C.comp_assoc, <- C.comp_assoc (F.muInv E.tensorUnit X.obj)]
      have hn := pt7 F X.coev (E.id X.obj)
      rw [F.map_id] at hn
      rw [<- hn]; simp only [C.comp_assoc]
    have hstep2 :
        C.comp (C.tensorHom (C.id (F.obj X.obj)) (C.comp (F.mu X.dual X.obj) (C.comp (F.map X.ev) F.epsInv)))
          (C.rightUnitor (F.obj X.obj)) =
        C.comp (C.tensorHom (C.id (F.obj X.obj)) (F.mu X.dual X.obj))
          (C.comp (F.mu X.obj (E.tensorObj X.dual X.obj))
            (C.comp (F.map (E.tensorHom (E.id X.obj) X.ev)) (F.map (E.rightUnitor X.obj)))) := by
      rw [pa0, pa0, C.comp_assoc, C.comp_assoc, <- F.map_rightUnitor X.obj, <- C.comp_assoc (C.tensorHom (C.id (F.obj X.obj)) F.epsInv), <- pa0, F.eps_inv_right, C.tensor_id, C.id_comp,
        <- C.comp_assoc (C.tensorHom (C.id (F.obj X.obj)) (F.map X.ev))]
      have hn := F.mu_nat (E.id X.obj) X.ev
      rw [F.map_id] at hn
      rw [hn]; simp only [C.comp_assoc]
    have hstep3 :
        C.comp (F.muInv (E.tensorObj X.obj X.dual) X.obj)
          (C.comp (C.tensorHom (F.muInv X.obj X.dual) (C.id (F.obj X.obj)))
            (C.comp (C.assoc (F.obj X.obj) (F.obj X.dual) (F.obj X.obj))
              (C.comp (C.tensorHom (C.id (F.obj X.obj)) (F.mu X.dual X.obj))
                (F.mu X.obj (E.tensorObj X.dual X.obj))))) =
        F.map (E.assoc X.obj X.dual X.obj) := by
      rw [<- F.map_assoc X.obj X.dual X.obj, <- C.comp_assoc (C.tensorHom (F.muInv X.obj X.dual) (C.id (F.obj X.obj))), <- pa1, F.mu_inv_right, C.tensor_id, C.id_comp, <- C.comp_assoc (F.muInv _ _), F.mu_inv_right, C.id_comp]
    calc C.comp (C.leftUnitorInv (F.obj X.obj))
          (C.comp (C.tensorHom (C.comp F.eps (C.comp (F.map X.coev) (F.muInv X.obj X.dual))) (C.id (F.obj X.obj)))
            (C.comp (C.assoc (F.obj X.obj) (F.obj X.dual) (F.obj X.obj))
              (C.comp (C.tensorHom (C.id (F.obj X.obj)) (C.comp (F.mu X.dual X.obj) (C.comp (F.map X.ev) F.epsInv)))
                (C.rightUnitor (F.obj X.obj)))))
        = C.comp (C.comp (C.leftUnitorInv (F.obj X.obj))
            (C.tensorHom (C.comp F.eps (C.comp (F.map X.coev) (F.muInv X.obj X.dual))) (C.id (F.obj X.obj))))
            (C.comp (C.assoc (F.obj X.obj) (F.obj X.dual) (F.obj X.obj))
              (C.comp (C.tensorHom (C.id (F.obj X.obj)) (C.comp (F.mu X.dual X.obj) (C.comp (F.map X.ev) F.epsInv)))
                (C.rightUnitor (F.obj X.obj)))) := by simp only [C.comp_assoc]
      _ = C.comp (F.map (E.leftUnitorInv X.obj))
            (C.comp (F.map (E.tensorHom X.coev (E.id X.obj)))
              (C.comp (C.comp (F.muInv (E.tensorObj X.obj X.dual) X.obj)
                (C.comp (C.tensorHom (F.muInv X.obj X.dual) (C.id (F.obj X.obj)))
                  (C.comp (C.assoc (F.obj X.obj) (F.obj X.dual) (F.obj X.obj))
                    (C.comp (C.tensorHom (C.id (F.obj X.obj)) (F.mu X.dual X.obj))
                      (F.mu X.obj (E.tensorObj X.dual X.obj))))))
                (C.comp (F.map (E.tensorHom (E.id X.obj) X.ev)) (F.map (E.rightUnitor X.obj))))) := by
          rw [hstep1, hstep2]; simp only [C.comp_assoc]
      _ = F.map (E.comp (E.leftUnitorInv X.obj)
            (E.comp (E.tensorHom X.coev (E.id X.obj))
              (E.comp (E.assoc X.obj X.dual X.obj)
                (E.comp (E.tensorHom (E.id X.obj) X.ev) (E.rightUnitor X.obj))))) := by
          rw [hstep3]; simp only [F.map_comp]
      _ = C.id (F.obj X.obj) := by rw [X.zig, F.map_id]
  zag := by
    have hstep1 :
        C.comp (C.rightUnitorInv (F.obj X.dual))
          (C.tensorHom (C.id (F.obj X.dual)) (C.comp F.eps (C.comp (F.map X.coev) (F.muInv X.obj X.dual)))) =
        C.comp (F.map (E.rightUnitorInv X.dual))
          (C.comp (F.map (E.tensorHom (E.id X.dual) X.coev))
            (C.comp (F.muInv X.dual (E.tensorObj X.obj X.dual))
              (C.tensorHom (C.id (F.obj X.dual)) (F.muInv X.obj X.dual)))) := by
      rw [pa0, pa0, <- C.comp_assoc (C.rightUnitorInv _), <- pw2 F X.dual, C.comp_assoc, <- C.comp_assoc (F.muInv X.dual E.tensorUnit)]
      have hn := pt7 F (E.id X.dual) X.coev
      rw [F.map_id] at hn
      rw [<- hn]; simp only [C.comp_assoc]
    have hstep2 :
        C.comp (C.tensorHom (C.comp (F.mu X.dual X.obj) (C.comp (F.map X.ev) F.epsInv)) (C.id (F.obj X.dual)))
          (C.leftUnitor (F.obj X.dual)) =
        C.comp (C.tensorHom (F.mu X.dual X.obj) (C.id (F.obj X.dual)))
          (C.comp (F.mu (E.tensorObj X.dual X.obj) X.dual)
            (C.comp (F.map (E.tensorHom X.ev (E.id X.dual))) (F.map (E.leftUnitor X.dual)))) := by
      rw [pa1, pa1, C.comp_assoc, C.comp_assoc, <- F.map_leftUnitor X.dual, <- C.comp_assoc (C.tensorHom F.epsInv (C.id (F.obj X.dual))), <- pa1, F.eps_inv_right, C.tensor_id, C.id_comp,
        <- C.comp_assoc (C.tensorHom (F.map X.ev) (C.id (F.obj X.dual)))]
      have hn := F.mu_nat X.ev (E.id X.dual)
      rw [F.map_id] at hn
      rw [hn]; simp only [C.comp_assoc]
    have hstep3 :
        C.comp (F.muInv X.dual (E.tensorObj X.obj X.dual))
          (C.comp (C.tensorHom (C.id (F.obj X.dual)) (F.muInv X.obj X.dual))
            (C.comp (C.assocInv (F.obj X.dual) (F.obj X.obj) (F.obj X.dual))
              (C.comp (C.tensorHom (F.mu X.dual X.obj) (C.id (F.obj X.dual)))
                (F.mu (E.tensorObj X.dual X.obj) X.dual)))) =
        F.map (E.assocInv X.dual X.obj X.dual) := by
      rw [<- pr2 F X.dual X.obj X.dual, <- C.comp_assoc (C.tensorHom (C.id (F.obj X.dual)) (F.muInv X.obj X.dual)), <- pa0, F.mu_inv_right, C.tensor_id, C.id_comp, <- C.comp_assoc (F.muInv _ _), F.mu_inv_right, C.id_comp]
    calc C.comp (C.rightUnitorInv (F.obj X.dual))
          (C.comp (C.tensorHom (C.id (F.obj X.dual)) (C.comp F.eps (C.comp (F.map X.coev) (F.muInv X.obj X.dual))))
            (C.comp (C.assocInv (F.obj X.dual) (F.obj X.obj) (F.obj X.dual))
              (C.comp (C.tensorHom (C.comp (F.mu X.dual X.obj) (C.comp (F.map X.ev) F.epsInv)) (C.id (F.obj X.dual)))
                (C.leftUnitor (F.obj X.dual)))))
        = C.comp (C.comp (C.rightUnitorInv (F.obj X.dual))
            (C.tensorHom (C.id (F.obj X.dual)) (C.comp F.eps (C.comp (F.map X.coev) (F.muInv X.obj X.dual)))))
            (C.comp (C.assocInv (F.obj X.dual) (F.obj X.obj) (F.obj X.dual))
              (C.comp (C.tensorHom (C.comp (F.mu X.dual X.obj) (C.comp (F.map X.ev) F.epsInv)) (C.id (F.obj X.dual)))
                (C.leftUnitor (F.obj X.dual)))) := by simp only [C.comp_assoc]
      _ = C.comp (F.map (E.rightUnitorInv X.dual))
            (C.comp (F.map (E.tensorHom (E.id X.dual) X.coev))
              (C.comp (C.comp (F.muInv X.dual (E.tensorObj X.obj X.dual))
                (C.comp (C.tensorHom (C.id (F.obj X.dual)) (F.muInv X.obj X.dual))
                  (C.comp (C.assocInv (F.obj X.dual) (F.obj X.obj) (F.obj X.dual))
                    (C.comp (C.tensorHom (F.mu X.dual X.obj) (C.id (F.obj X.dual)))
                      (F.mu (E.tensorObj X.dual X.obj) X.dual)))))
                (C.comp (F.map (E.tensorHom X.ev (E.id X.dual))) (F.map (E.leftUnitor X.dual))))) := by
          rw [hstep1, hstep2]; simp only [C.comp_assoc]
      _ = F.map (E.comp (E.rightUnitorInv X.dual)
            (E.comp (E.tensorHom (E.id X.dual) X.coev)
              (E.comp (E.assocInv X.dual X.obj X.dual)
                (E.comp (E.tensorHom X.ev (E.id X.dual)) (E.leftUnitor X.dual))))) := by
          rw [hstep3]; simp only [F.map_comp]
      _ = C.id (F.obj X.dual) := by rw [X.zag, F.map_id]
private def px7 {E C : BraidedMonoidalCat} (F : BraidedFunctor E C)
    (X : DualizableObj E) :
    AlgIso C (mapAlgData F (endAlgData E X)) (endAlgData C (pv3 F X)) where
  hom := F.muInv X.obj X.dual
  inv := F.mu X.obj X.dual
  hom_inv := F.mu_inv_right X.obj X.dual
  inv_hom := F.mu_inv_left X.obj X.dual
  map_unit := by
    dsimp [mapAlgData, endAlgData, pv3]
    exact C.comp_assoc _ _ _
  map_mul := by
    dsimp [mapAlgData, endAlgData, pv3]
    have htail :
        C.comp (C.tensorHom (F.mu X.dual X.obj) (C.id (F.obj X.dual)))
          (C.comp (C.tensorHom (F.map X.ev) (C.id (F.obj X.dual)))
            (C.comp (C.tensorHom F.epsInv (C.id (F.obj X.dual))) (C.leftUnitor (F.obj X.dual)))) =
        C.comp (C.tensorHom (F.mu X.dual X.obj) (C.id (F.obj X.dual)))
          (C.comp (F.mu (E.tensorObj X.dual X.obj) X.dual)
            (C.comp (F.map (E.tensorHom X.ev (E.id X.dual))) (F.map (E.leftUnitor X.dual)))) := by
      rw [<- F.map_leftUnitor X.dual, <- C.comp_assoc (C.tensorHom F.epsInv (C.id (F.obj X.dual))), <- pa1, F.eps_inv_right, C.tensor_id, C.id_comp, <- C.comp_assoc (C.tensorHom (F.map X.ev) (C.id (F.obj X.dual)))]
      have hn := F.mu_nat X.ev (E.id X.dual)
      rw [F.map_id] at hn
      rw [hn]; simp only [C.comp_assoc]
    have hinner :
        C.comp (C.assocInv (F.obj X.dual) (F.obj X.obj) (F.obj X.dual))
          (C.comp (C.tensorHom (C.comp (F.mu X.dual X.obj) (C.comp (F.map X.ev) F.epsInv)) (C.id (F.obj X.dual)))
            (C.leftUnitor (F.obj X.dual))) =
        C.comp (C.tensorHom (C.id (F.obj X.dual)) (F.mu X.obj X.dual))
          (C.comp (F.mu X.dual (E.tensorObj X.obj X.dual))
            (C.comp (F.map (E.assocInv X.dual X.obj X.dual))
              (C.comp (F.map (E.tensorHom X.ev (E.id X.dual))) (F.map (E.leftUnitor X.dual))))) := by
      rw [pa1, pa1, C.comp_assoc, C.comp_assoc, htail]
      calc C.comp (C.assocInv (F.obj X.dual) (F.obj X.obj) (F.obj X.dual))
            (C.comp (C.tensorHom (F.mu X.dual X.obj) (C.id (F.obj X.dual)))
              (C.comp (F.mu (E.tensorObj X.dual X.obj) X.dual)
                (C.comp (F.map (E.tensorHom X.ev (E.id X.dual))) (F.map (E.leftUnitor X.dual)))))
          = C.comp (C.comp (C.assocInv (F.obj X.dual) (F.obj X.obj) (F.obj X.dual))
              (C.comp (C.tensorHom (F.mu X.dual X.obj) (C.id (F.obj X.dual)))
                (F.mu (E.tensorObj X.dual X.obj) X.dual)))
              (C.comp (F.map (E.tensorHom X.ev (E.id X.dual))) (F.map (E.leftUnitor X.dual))) := by
            simp only [C.comp_assoc]
        _ = C.comp (C.tensorHom (C.id (F.obj X.dual)) (F.mu X.obj X.dual))
              (C.comp (F.mu X.dual (E.tensorObj X.obj X.dual))
                (C.comp (F.map (E.assocInv X.dual X.obj X.dual))
                  (C.comp (F.map (E.tensorHom X.ev (E.id X.dual))) (F.map (E.leftUnitor X.dual))))) := by
            rw [<- pr2 F X.dual X.obj X.dual]
            simp only [C.comp_assoc]
    calc C.comp (C.comp (F.mu (E.tensorObj X.obj X.dual) (E.tensorObj X.obj X.dual))
            (F.map (E.comp (E.assoc X.obj X.dual (E.tensorObj X.obj X.dual))
              (E.comp (E.tensorHom (E.id X.obj) (E.assocInv X.dual X.obj X.dual))
                (E.comp (E.tensorHom (E.id X.obj) (E.tensorHom X.ev (E.id X.dual)))
                  (E.tensorHom (E.id X.obj) (E.leftUnitor X.dual)))))))
            (F.muInv X.obj X.dual)
        = C.comp (C.tensorHom (F.muInv X.obj X.dual) (C.id (F.obj (E.tensorObj X.obj X.dual))))
            (C.comp (C.tensorHom (F.mu X.obj X.dual) (C.id (F.obj (E.tensorObj X.obj X.dual))))
              (C.comp (F.mu (E.tensorObj X.obj X.dual) (E.tensorObj X.obj X.dual))
                (C.comp (F.map (E.assoc X.obj X.dual (E.tensorObj X.obj X.dual)))
                  (C.comp (F.map (E.tensorHom (E.id X.obj)
                    (E.comp (E.assocInv X.dual X.obj X.dual)
                      (E.comp (E.tensorHom X.ev (E.id X.dual)) (E.leftUnitor X.dual)))))
                    (F.muInv X.obj X.dual))))) := by
          rw [<- C.comp_assoc (C.tensorHom (F.muInv X.obj X.dual) _), <- pa1, F.mu_inv_right, C.tensor_id, C.id_comp]
          have hmerge :
              E.comp (E.tensorHom (E.id X.obj) (E.assocInv X.dual X.obj X.dual))
                (E.comp (E.tensorHom (E.id X.obj) (E.tensorHom X.ev (E.id X.dual)))
                  (E.tensorHom (E.id X.obj) (E.leftUnitor X.dual))) =
              E.tensorHom (E.id X.obj)
                (E.comp (E.assocInv X.dual X.obj X.dual)
                  (E.comp (E.tensorHom X.ev (E.id X.dual)) (E.leftUnitor X.dual))) := by
            rw [<- pa0, <- pa0]
          rw [hmerge]
          simp only [F.map_comp, C.comp_assoc]
      _ = C.comp (C.tensorHom (F.muInv X.obj X.dual) (C.id (F.obj (E.tensorObj X.obj X.dual))))
            (C.comp (C.assoc (F.obj X.obj) (F.obj X.dual) (F.obj (E.tensorObj X.obj X.dual)))
              (C.comp (C.tensorHom (C.id (F.obj X.obj)) (F.mu X.dual (E.tensorObj X.obj X.dual)))
                (C.comp (F.mu X.obj (E.tensorObj X.dual (E.tensorObj X.obj X.dual)))
                  (C.comp (F.map (E.tensorHom (E.id X.obj)
                    (E.comp (E.assocInv X.dual X.obj X.dual)
                      (E.comp (E.tensorHom X.ev (E.id X.dual)) (E.leftUnitor X.dual)))))
                    (F.muInv X.obj X.dual))))) := by
          rw [<- C.comp_assoc (F.mu (E.tensorObj X.obj X.dual) _), <- C.comp_assoc (C.tensorHom (F.mu X.obj X.dual) _), F.map_assoc X.obj X.dual (E.tensorObj X.obj X.dual)]
          simp only [C.comp_assoc]
      _ = C.comp (C.tensorHom (F.muInv X.obj X.dual) (C.id (F.obj (E.tensorObj X.obj X.dual))))
            (C.comp (C.assoc (F.obj X.obj) (F.obj X.dual) (F.obj (E.tensorObj X.obj X.dual)))
              (C.comp (C.tensorHom (C.id (F.obj X.obj)) (F.mu X.dual (E.tensorObj X.obj X.dual)))
                (C.tensorHom (C.id (F.obj X.obj))
                  (F.map (E.comp (E.assocInv X.dual X.obj X.dual)
                    (E.comp (E.tensorHom X.ev (E.id X.dual)) (E.leftUnitor X.dual))))))) := by
          have hn := pt7 F (E.id X.obj)
            (E.comp (E.assocInv X.dual X.obj X.dual)
              (E.comp (E.tensorHom X.ev (E.id X.dual)) (E.leftUnitor X.dual)))
          rw [F.map_id] at hn
          rw [hn, <- C.comp_assoc (F.mu _ _), F.mu_inv_left, C.id_comp]
      _ = C.comp (C.tensorHom (F.muInv X.obj X.dual) (F.muInv X.obj X.dual))
            (C.comp (C.assoc (F.obj X.obj) (F.obj X.dual) (C.tensorObj (F.obj X.obj) (F.obj X.dual)))
              (C.comp (C.tensorHom (C.id (F.obj X.obj)) (C.assocInv (F.obj X.dual) (F.obj X.obj) (F.obj X.dual)))
                (C.comp (C.tensorHom (C.id (F.obj X.obj)) (C.tensorHom (C.comp (F.mu X.dual X.obj) (C.comp (F.map X.ev) F.epsInv)) (C.id (F.obj X.dual))))
                  (C.tensorHom (C.id (F.obj X.obj)) (C.leftUnitor (F.obj X.dual)))))) := by
          conv => rhs; rw [<- pa0, <- pa0, hinner]
          conv => rhs; rw [pa0, pa0, <- C.comp_assoc (C.assoc _ _ _), <- C.assoc_nat (C.id (F.obj X.obj)) (C.id (F.obj X.dual)) (F.mu X.obj X.dual),
            C.tensor_id, C.comp_assoc, <- C.comp_assoc (C.tensorHom (F.muInv X.obj X.dual) (F.muInv X.obj X.dual)), <- C.tensor_comp, C.comp_id, F.mu_inv_right]
          simp only [F.map_comp]
private def pm6 {E C : BraidedMonoidalCat} (F : BraidedFunctor E C)
    (A B : AlgData E) :
    AlgIso C (mapAlgData F (algTensorData E A B))
      (algTensorData C (mapAlgData F A) (mapAlgData F B)) where
  hom := F.muInv A.obj B.obj
  inv := F.mu A.obj B.obj
  hom_inv := F.mu_inv_right A.obj B.obj
  inv_hom := F.mu_inv_left A.obj B.obj
  map_unit := by
    dsimp [mapAlgData, algTensorData]
    have hluInv : C.comp F.eps (C.leftUnitorInv (F.obj E.tensorUnit)) =
        C.comp (C.leftUnitorInv C.tensorUnit) (C.tensorHom (C.id C.tensorUnit) F.eps) := by
      calc C.comp F.eps (C.leftUnitorInv (F.obj E.tensorUnit))
          = C.comp (C.leftUnitorInv C.tensorUnit)
              (C.comp (C.leftUnitor C.tensorUnit) (C.comp F.eps (C.leftUnitorInv (F.obj E.tensorUnit)))) := by
            rw [<- C.comp_assoc (C.leftUnitorInv _), C.leftUnitor_inv_right, C.id_comp]
        _ = C.comp (C.leftUnitorInv C.tensorUnit)
              (C.comp (C.tensorHom (C.id C.tensorUnit) F.eps)
                (C.comp (C.leftUnitor (F.obj E.tensorUnit)) (C.leftUnitorInv (F.obj E.tensorUnit)))) := by
            rw [<- C.comp_assoc (C.leftUnitor C.tensorUnit), <- C.leftUnitor_nat F.eps, C.comp_assoc]
        _ = C.comp (C.leftUnitorInv C.tensorUnit) (C.tensorHom (C.id C.tensorUnit) F.eps) := by
            rw [C.leftUnitor_inv_left, C.comp_id]
    rw [C.comp_assoc, F.map_comp, C.comp_assoc, pt7 F A.unit B.unit, <- C.comp_assoc (F.map (E.leftUnitorInv E.tensorUnit)), ps1 F E.tensorUnit, <- C.comp_assoc F.eps, <- C.comp_assoc F.eps, hluInv,
      C.comp_assoc (C.leftUnitorInv C.tensorUnit), <- C.tensor_comp, C.id_comp, C.comp_id, C.comp_assoc, <- C.tensor_comp]
  map_mul := by
    dsimp [mapAlgData, algTensorData]
    have hmid :
        C.comp (C.tensorHom (C.id (F.obj A.obj)) (C.assocInv (F.obj B.obj) (F.obj A.obj) (F.obj B.obj)))
          (C.comp (C.tensorHom (C.id (F.obj A.obj)) (C.tensorHom (C.braid (F.obj B.obj) (F.obj A.obj)) (C.id (F.obj B.obj))))
            (C.comp (C.tensorHom (C.id (F.obj A.obj)) (C.assoc (F.obj A.obj) (F.obj B.obj) (F.obj B.obj)))
              (C.comp (C.assocInv (F.obj A.obj) (F.obj A.obj) (C.tensorObj (F.obj B.obj) (F.obj B.obj)))
                (C.tensorHom (C.comp (F.mu A.obj A.obj) (F.map A.mul)) (C.comp (F.mu B.obj B.obj) (F.map B.mul)))))) =
        C.comp (C.tensorHom (C.id (F.obj A.obj)) (C.tensorHom (C.id (F.obj B.obj)) (F.mu A.obj B.obj)))
          (C.comp (C.tensorHom (C.id (F.obj A.obj)) (F.mu B.obj (E.tensorObj A.obj B.obj)))
            (C.comp (F.mu A.obj (E.tensorObj B.obj (E.tensorObj A.obj B.obj)))
              (C.comp (F.map (E.tensorHom (E.id A.obj) (E.assocInv B.obj A.obj B.obj)))
                (C.comp (F.map (E.tensorHom (E.id A.obj) (E.tensorHom (E.braid B.obj A.obj) (E.id B.obj))))
                  (C.comp (F.map (E.tensorHom (E.id A.obj) (E.assoc A.obj B.obj B.obj)))
                    (C.comp (F.map (E.assocInv A.obj A.obj (E.tensorObj B.obj B.obj)))
                      (C.comp (F.map (E.tensorHom A.mul B.mul)) (F.muInv A.obj B.obj)))))))) := by
      rw [pt7 F A.mul B.mul]
      have h_a1 := pr2 F A.obj A.obj (E.tensorObj B.obj B.obj)
      have h_a2 :
          C.comp (F.mu A.obj (E.tensorObj A.obj (E.tensorObj B.obj B.obj)))
            (C.comp (F.map (E.assocInv A.obj A.obj (E.tensorObj B.obj B.obj)))
              (F.muInv (E.tensorObj A.obj A.obj) (E.tensorObj B.obj B.obj))) =
          C.comp (C.tensorHom (C.id (F.obj A.obj)) (F.muInv A.obj (E.tensorObj B.obj B.obj)))
            (C.comp (C.assocInv (F.obj A.obj) (F.obj A.obj) (F.obj (E.tensorObj B.obj B.obj)))
              (C.tensorHom (F.mu A.obj A.obj) (C.id (F.obj (E.tensorObj B.obj B.obj))))) := by
        calc C.comp (F.mu A.obj (E.tensorObj A.obj (E.tensorObj B.obj B.obj)))
              (C.comp (F.map (E.assocInv A.obj A.obj (E.tensorObj B.obj B.obj)))
                (F.muInv (E.tensorObj A.obj A.obj) (E.tensorObj B.obj B.obj)))
            = C.comp (C.tensorHom (C.id (F.obj A.obj)) (F.muInv A.obj (E.tensorObj B.obj B.obj)))
                (C.comp (C.comp (C.tensorHom (C.id (F.obj A.obj)) (F.mu A.obj (E.tensorObj B.obj B.obj)))
                  (C.comp (F.mu A.obj (E.tensorObj A.obj (E.tensorObj B.obj B.obj)))
                    (F.map (E.assocInv A.obj A.obj (E.tensorObj B.obj B.obj)))))
                  (F.muInv (E.tensorObj A.obj A.obj) (E.tensorObj B.obj B.obj))) := by
              rw [<- C.comp_assoc (C.tensorHom (C.id _) (F.muInv _ _)), <- C.comp_assoc (C.tensorHom (C.id _) (F.muInv _ _)), <- pa0, F.mu_inv_right, C.tensor_id, C.id_comp]
              simp only [C.comp_assoc]
          _ = C.comp (C.tensorHom (C.id (F.obj A.obj)) (F.muInv A.obj (E.tensorObj B.obj B.obj)))
                (C.comp (C.assocInv (F.obj A.obj) (F.obj A.obj) (F.obj (E.tensorObj B.obj B.obj)))
                  (C.tensorHom (F.mu A.obj A.obj) (C.id (F.obj (E.tensorObj B.obj B.obj))))) := by
              rw [h_a1]; simp only [C.comp_assoc, F.mu_inv_left, C.comp_id]
      have h_inner_E :
          C.comp (C.tensorHom (C.id (F.obj B.obj)) (F.mu A.obj B.obj))
            (C.comp (F.mu B.obj (E.tensorObj A.obj B.obj))
              (C.comp (F.map (E.assocInv B.obj A.obj B.obj))
                (C.comp (F.map (E.tensorHom (E.braid B.obj A.obj) (E.id B.obj)))
                  (C.comp (F.map (E.assoc A.obj B.obj B.obj))
                    (F.muInv A.obj (E.tensorObj B.obj B.obj)))))) =
          C.comp (C.assocInv (F.obj B.obj) (F.obj A.obj) (F.obj B.obj))
            (C.comp (C.tensorHom (C.braid (F.obj B.obj) (F.obj A.obj)) (C.id (F.obj B.obj)))
              (C.comp (C.assoc (F.obj A.obj) (F.obj B.obj) (F.obj B.obj))
                (C.tensorHom (C.id (F.obj A.obj)) (F.mu B.obj B.obj)))) := by
        rw [<- C.comp_assoc (F.mu B.obj _), <- C.comp_assoc (C.tensorHom (C.id (F.obj B.obj)) _), pr2 F B.obj A.obj B.obj, C.comp_assoc, C.comp_assoc,
          <- C.comp_assoc (F.mu (E.tensorObj B.obj A.obj) B.obj), <- F.mu_nat (E.braid B.obj A.obj) (E.id B.obj), F.map_id, <- C.comp_assoc (C.tensorHom (F.mu B.obj A.obj) _), <- C.comp_assoc (C.tensorHom (F.mu B.obj A.obj) _), <- pa1,
          F.map_braid B.obj A.obj, pa1, C.comp_assoc, C.comp_assoc, <- C.comp_assoc (F.mu (E.tensorObj A.obj B.obj) B.obj), <- C.comp_assoc (C.tensorHom (F.mu A.obj B.obj) _), F.map_assoc A.obj B.obj B.obj, C.comp_assoc, C.comp_assoc,
          F.mu_inv_left, C.comp_id]
      have h_pull :
          C.comp (F.mu A.obj (E.tensorObj B.obj (E.tensorObj A.obj B.obj)))
            (C.comp (F.map (E.tensorHom (E.id A.obj) (E.assocInv B.obj A.obj B.obj)))
              (C.comp (F.map (E.tensorHom (E.id A.obj) (E.tensorHom (E.braid B.obj A.obj) (E.id B.obj))))
                (F.map (E.tensorHom (E.id A.obj) (E.assoc A.obj B.obj B.obj))))) =
          C.comp (C.tensorHom (C.id (F.obj A.obj))
            (C.comp (F.map (E.assocInv B.obj A.obj B.obj))
              (C.comp (F.map (E.tensorHom (E.braid B.obj A.obj) (E.id B.obj)))
                (F.map (E.assoc A.obj B.obj B.obj)))))
            (F.mu A.obj (E.tensorObj A.obj (E.tensorObj B.obj B.obj))) := by
        have hn := F.mu_nat (E.id A.obj)
          (E.comp (E.assocInv B.obj A.obj B.obj)
            (E.comp (E.tensorHom (E.braid B.obj A.obj) (E.id B.obj))
              (E.assoc A.obj B.obj B.obj)))
        rw [F.map_id] at hn
        have hmerge :
            E.comp (E.tensorHom (E.id A.obj) (E.assocInv B.obj A.obj B.obj))
              (E.comp (E.tensorHom (E.id A.obj) (E.tensorHom (E.braid B.obj A.obj) (E.id B.obj)))
                (E.tensorHom (E.id A.obj) (E.assoc A.obj B.obj B.obj))) =
            E.tensorHom (E.id A.obj)
              (E.comp (E.assocInv B.obj A.obj B.obj)
                (E.comp (E.tensorHom (E.braid B.obj A.obj) (E.id B.obj))
                  (E.assoc A.obj B.obj B.obj))) := by
          rw [<- pa0, <- pa0]
        rw [<- F.map_comp, <- F.map_comp, hmerge, <- hn]
        simp only [F.map_comp]
      have h_pull_ext :
          C.comp (F.mu A.obj (E.tensorObj B.obj (E.tensorObj A.obj B.obj)))
            (C.comp (F.map (E.tensorHom (E.id A.obj) (E.assocInv B.obj A.obj B.obj)))
              (C.comp (F.map (E.tensorHom (E.id A.obj) (E.tensorHom (E.braid B.obj A.obj) (E.id B.obj))))
                (C.comp (F.map (E.tensorHom (E.id A.obj) (E.assoc A.obj B.obj B.obj)))
                  (C.comp (F.map (E.assocInv A.obj A.obj (E.tensorObj B.obj B.obj)))
                    (C.comp (F.muInv (E.tensorObj A.obj A.obj) (E.tensorObj B.obj B.obj))
                      (C.tensorHom (F.map A.mul) (F.map B.mul))))))) =
          C.comp
            (C.tensorHom (C.id (F.obj A.obj))
              (C.comp (F.map (E.assocInv B.obj A.obj B.obj))
                (C.comp (F.map (E.tensorHom (E.braid B.obj A.obj) (E.id B.obj)))
                  (F.map (E.assoc A.obj B.obj B.obj)))))
            (C.comp (C.tensorHom (C.id (F.obj A.obj)) (F.muInv A.obj (E.tensorObj B.obj B.obj)))
              (C.comp (C.assocInv (F.obj A.obj) (F.obj A.obj) (F.obj (E.tensorObj B.obj B.obj)))
                (C.comp (C.tensorHom (F.mu A.obj A.obj) (C.id (F.obj (E.tensorObj B.obj B.obj))))
                  (C.tensorHom (F.map A.mul) (F.map B.mul))))) := by
        calc _ = C.comp
              (C.comp (F.mu A.obj (E.tensorObj B.obj (E.tensorObj A.obj B.obj)))
                (C.comp (F.map (E.tensorHom (E.id A.obj) (E.assocInv B.obj A.obj B.obj)))
                  (C.comp (F.map (E.tensorHom (E.id A.obj) (E.tensorHom (E.braid B.obj A.obj) (E.id B.obj))))
                    (F.map (E.tensorHom (E.id A.obj) (E.assoc A.obj B.obj B.obj))))))
              (C.comp (F.map (E.assocInv A.obj A.obj (E.tensorObj B.obj B.obj)))
                (C.comp (F.muInv (E.tensorObj A.obj A.obj) (E.tensorObj B.obj B.obj))
                  (C.tensorHom (F.map A.mul) (F.map B.mul)))) := by simp only [C.comp_assoc]
          _ = C.comp
              (C.tensorHom (C.id (F.obj A.obj))
                (C.comp (F.map (E.assocInv B.obj A.obj B.obj))
                  (C.comp (F.map (E.tensorHom (E.braid B.obj A.obj) (E.id B.obj)))
                    (F.map (E.assoc A.obj B.obj B.obj)))))
              (C.comp (C.comp (F.mu A.obj (E.tensorObj A.obj (E.tensorObj B.obj B.obj)))
                (C.comp (F.map (E.assocInv A.obj A.obj (E.tensorObj B.obj B.obj)))
                  (F.muInv (E.tensorObj A.obj A.obj) (E.tensorObj B.obj B.obj))))
                (C.tensorHom (F.map A.mul) (F.map B.mul))) := by
              rw [h_pull]; simp only [C.comp_assoc]
          _ = _ := by rw [h_a2]; simp only [C.comp_assoc]
      rw [h_pull_ext]
      rw [<- C.comp_assoc (C.tensorHom (C.id (F.obj A.obj)) (C.comp _ _)), <- pa0, <- C.comp_assoc (C.tensorHom (C.id (F.obj A.obj)) (F.mu B.obj _)),
        <- pa0, <- C.comp_assoc (C.tensorHom (C.id (F.obj A.obj)) (C.tensorHom (C.id (F.obj B.obj)) _)), <- pa0]
      simp only [C.comp_assoc]
      rw [h_inner_E, pa0, pa0, pa0]
      simp only [C.comp_assoc]
      rw [<- C.comp_assoc (C.tensorHom (C.id (F.obj A.obj)) (C.tensorHom (C.id (F.obj A.obj)) (F.mu B.obj B.obj))), pd6 C (C.id (F.obj A.obj)) (C.id (F.obj A.obj)) (F.mu B.obj B.obj),
        C.tensor_id, C.comp_assoc, <- C.comp_assoc (C.tensorHom (C.id _) (F.mu B.obj B.obj)), <- C.tensor_comp, C.id_comp, C.comp_id, <- C.tensor_comp]
    calc C.comp (C.comp (F.mu (E.tensorObj A.obj B.obj) (E.tensorObj A.obj B.obj))
            (F.map (E.comp (E.assoc A.obj B.obj (E.tensorObj A.obj B.obj))
              (E.comp (E.tensorHom (E.id A.obj) (E.assocInv B.obj A.obj B.obj))
                (E.comp (E.tensorHom (E.id A.obj) (E.tensorHom (E.braid B.obj A.obj) (E.id B.obj)))
                  (E.comp (E.tensorHom (E.id A.obj) (E.assoc A.obj B.obj B.obj))
                    (E.comp (E.assocInv A.obj A.obj (E.tensorObj B.obj B.obj))
                      (E.tensorHom A.mul B.mul))))))))
            (F.muInv A.obj B.obj)
        = C.comp (C.tensorHom (F.muInv A.obj B.obj) (C.id (F.obj (E.tensorObj A.obj B.obj))))
            (C.comp (C.comp (C.tensorHom (F.mu A.obj B.obj) (C.id (F.obj (E.tensorObj A.obj B.obj))))
              (C.comp (F.mu (E.tensorObj A.obj B.obj) (E.tensorObj A.obj B.obj))
                (F.map (E.assoc A.obj B.obj (E.tensorObj A.obj B.obj)))))
              (C.comp (F.map (E.tensorHom (E.id A.obj) (E.assocInv B.obj A.obj B.obj)))
                (C.comp (F.map (E.tensorHom (E.id A.obj) (E.tensorHom (E.braid B.obj A.obj) (E.id B.obj))))
                  (C.comp (F.map (E.tensorHom (E.id A.obj) (E.assoc A.obj B.obj B.obj)))
                    (C.comp (F.map (E.assocInv A.obj A.obj (E.tensorObj B.obj B.obj)))
                      (C.comp (F.map (E.tensorHom A.mul B.mul)) (F.muInv A.obj B.obj))))))) := by
          rw [<- C.comp_assoc (C.tensorHom (F.muInv A.obj B.obj) _), <- C.comp_assoc (C.tensorHom (F.muInv A.obj B.obj) _), <- pa1, F.mu_inv_right, C.tensor_id, C.id_comp]
          simp only [F.map_comp, C.comp_assoc]
      _ = C.comp (C.tensorHom (F.muInv A.obj B.obj) (F.muInv A.obj B.obj))
            (C.comp (C.assoc (F.obj A.obj) (F.obj B.obj) (C.tensorObj (F.obj A.obj) (F.obj B.obj)))
              (C.comp (C.tensorHom (C.id (F.obj A.obj)) (C.assocInv (F.obj B.obj) (F.obj A.obj) (F.obj B.obj)))
                (C.comp (C.tensorHom (C.id (F.obj A.obj)) (C.tensorHom (C.braid (F.obj B.obj) (F.obj A.obj)) (C.id (F.obj B.obj))))
                  (C.comp (C.tensorHom (C.id (F.obj A.obj)) (C.assoc (F.obj A.obj) (F.obj B.obj) (F.obj B.obj)))
                    (C.comp (C.assocInv (F.obj A.obj) (F.obj A.obj) (C.tensorObj (F.obj B.obj) (F.obj B.obj)))
                      (C.tensorHom (C.comp (F.mu A.obj A.obj) (F.map A.mul)) (C.comp (F.mu B.obj B.obj) (F.map B.mul)))))))) := by
          rw [F.map_assoc A.obj B.obj (E.tensorObj A.obj B.obj), hmid]
          simp only [C.comp_assoc]
          rw [<- C.comp_assoc (C.assoc (F.obj A.obj) (F.obj B.obj) (C.tensorObj (F.obj A.obj) (F.obj B.obj))), <- C.assoc_nat (C.id (F.obj A.obj)) (C.id (F.obj B.obj)) (F.mu A.obj B.obj),
            C.tensor_id, C.comp_assoc, <- C.comp_assoc (C.tensorHom (F.muInv A.obj B.obj) (F.muInv A.obj B.obj)), <- C.tensor_comp, C.comp_id, F.mu_inv_right]
private def pp9 {E C : BraidedMonoidalCat} (F : BraidedFunctor E C) :
    AlgIso C (mapAlgData F (unitAlgData E)) (unitAlgData C) where
  hom := F.epsInv
  inv := F.eps
  hom_inv := F.eps_inv_right
  inv_hom := F.eps_inv_left
  map_unit := by
    dsimp [mapAlgData, unitAlgData]
    rw [F.map_id, C.comp_id, F.eps_inv_left]
  map_mul := by
    dsimp [mapAlgData, unitAlgData]
    calc C.comp (C.comp (F.mu E.tensorUnit E.tensorUnit) (F.map (E.leftUnitor E.tensorUnit))) F.epsInv
        = C.comp (C.tensorHom F.epsInv (C.id (F.obj E.tensorUnit)))
            (C.comp (C.comp (C.tensorHom F.eps (C.id (F.obj E.tensorUnit)))
              (C.comp (F.mu E.tensorUnit E.tensorUnit) (F.map (E.leftUnitor E.tensorUnit)))) F.epsInv) := by
          rw [<- C.comp_assoc (C.tensorHom F.epsInv _), <- C.comp_assoc (C.tensorHom F.epsInv _), <- pa1, F.eps_inv_right, C.tensor_id, C.id_comp]
      _ = C.comp (C.tensorHom F.epsInv (C.id (F.obj E.tensorUnit)))
            (C.comp (C.leftUnitor (F.obj E.tensorUnit)) F.epsInv) := by
          rw [F.map_leftUnitor E.tensorUnit]
      _ = C.comp (C.tensorHom F.epsInv F.epsInv) (C.leftUnitor C.tensorUnit) := by
          rw [<- C.leftUnitor_nat F.epsInv, <- C.comp_assoc, <- C.tensor_comp, C.comp_id, C.id_comp]
private def pB5 {E C : BraidedMonoidalCat} (F : BraidedFunctor E C)
    {A B : AlgData E} (e : AlgIso E A B) :
    AlgIso C (mapAlgData F A) (mapAlgData F B) where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv := by dsimp [mapAlgData]; rw [<- F.map_comp, e.hom_inv, F.map_id]
  inv_hom := by dsimp [mapAlgData]; rw [<- F.map_comp, e.inv_hom, F.map_id]
  map_mul := by
    dsimp [mapAlgData]
    rw [C.comp_assoc, <- F.map_comp, e.map_mul, F.map_comp, <- C.comp_assoc, <- F.mu_nat, C.comp_assoc]
  map_unit := by
    dsimp [mapAlgData]
    rw [C.comp_assoc, <- F.map_comp, e.map_unit]
private theorem po0 {E C : BraidedMonoidalCat} (F : BraidedFunctor E C)
    {A B : AlgData E} (h : BrauerEquiv E A B) :
    BrauerEquiv C (mapAlgData F A) (mapAlgData F B) := by
  rcases h with ⟨X, Y, ⟨e⟩⟩
  refine ⟨pv3 F X, pv3 F Y, ⟨?_⟩⟩
  have hL : AlgIso C (algTensorData C (mapAlgData F A) (endAlgData C (pv3 F X)))
      (mapAlgData F (algTensorData E A (endAlgData E X))) :=
    pg0
      (ph5 (pj8 C (mapAlgData F A)) (pj4 (px7 F X)))
      (pj4 (pm6 F A (endAlgData E X)))
  have hR : AlgIso C (mapAlgData F (algTensorData E B (endAlgData E Y)))
      (algTensorData C (mapAlgData F B) (endAlgData C (pv3 F Y))) :=
    pg0
      (pm6 F B (endAlgData E Y))
      (ph5 (pj8 C (mapAlgData F B)) (px7 F Y))
  exact pg0 hL (pg0 (pB5 F e) hR)
private def pf8 {E C : BraidedMonoidalCat} (F : BraidedFunctor E C)
    (a : AzumayaObj E) : AzumayaObj C where
  alg := mapAlgData F a.alg
  invAlg := mapAlgData F a.invAlg
  alg_isAlg := px8 F a.alg a.alg_isAlg
  inv_isAlg := px8 F a.invAlg a.inv_isAlg
  left_inv :=
    pe3 (pd4 (pj4 (pm6 F a.invAlg a.alg)))
      (pe3 (po0 F a.left_inv) (pd4 (pp9 F)))
  right_inv :=
    pe3 (pd4 (pj4 (pm6 F a.alg a.invAlg)))
      (pe3 (po0 F a.right_inv) (pd4 (pp9 F)))
private def pg6 {E C : BraidedMonoidalCat} (F : BraidedFunctor E C)
    (gE : GroupData (PicardCarrier E)) (gC : GroupData (PicardCarrier C))
    (hgE : IsPicardGroup E gE) (hgC : IsPicardGroup C gC) :
    GroupHom gE gC where
  toFun := Quot.lift (r := pf7 E)
    (fun a => (Quot.mk (pf7 C) (pf8 F a) : PicardCarrier C))
    (fun _ _ h => pi4 (po0 F h))
  map_mul := fun x y => by
    revert x y
    refine pk2 fun a => pk2 fun b => ?_
    rw [hgE.2.1 a b (pg8 E a b) (pc9 E _)]
    rw [hgC.2.1 (pf8 F a) (pf8 F b) (pf8 F (pg8 E a b))
      (pd4 (pm6 F a.alg b.alg))]
  map_one := by
    rw [<- hgE.1 (pk0 E) (pc9 E _)]
    exact hgC.1 (pf8 F (pk0 E)) (pd4 (pp9 F))
private theorem pj5 {E C : BraidedMonoidalCat} (F : BraidedFunctor E C)
    (gE : GroupData (PicardCarrier E)) (gC : GroupData (PicardCarrier C))
    (hgE : IsPicardGroup E gE) (hgC : IsPicardGroup C gC) :
    IsPicardInduction F gE gC (pg6 F gE gC hgE hgC) := by
  intro a b h
  exact pi4 (a := pf8 F a) (b := b) (pl1 h)
private theorem pm2 {E C : BraidedMonoidalCat} (F : BraidedFunctor E C)
    (gE : GroupData (PicardCarrier E)) (gC : GroupData (PicardCarrier C))
    (hgE : IsPicardGroup E gE) (hgC : IsPicardGroup C gC)
    (a : AzumayaObj E) :
    ((pg6 F gE gC hgE hgC).InKernel (Quot.mk _ a) ↔
      BrauerEquiv C (mapAlgData F a.alg) (unitAlgData C)) ∧
    (SplitsIn C (mapAlgData F a.alg) →
      (pg6 F gE gC hgE hgC).InKernel (Quot.mk _ a)) := by
  have hiff : (pg6 F gE gC hgE hgC).InKernel (Quot.mk _ a) ↔
      BrauerEquiv C (mapAlgData F a.alg) (unitAlgData C) := by
    constructor
    . intro hk
      have h1 : (Quot.mk (pf7 C) (pf8 F a) : PicardCarrier C) =
          Quot.mk (pf7 C) (pk0 C) := by
        rw [hgC.1 (pk0 C) (pc9 C _)]
        exact hk
      exact pl6 h1
    . intro hb
      exact hgC.1 (pf8 F a) hb
  exact ⟨hiff, fun hs => hiff.mpr (pl4 hs)⟩
private def px9 {A B D : Type} {gA : GroupData A} {gB : GroupData B} {gD : GroupData D}
    (f : GroupHom gA gB) (g : GroupHom gB gD) : GroupHom gA gD where
  toFun := fun x => g.toFun (f.toFun x)
  map_mul := fun x y => by rw [f.map_mul, g.map_mul]
  map_one := by rw [f.map_one, g.map_one]
private theorem px4 {E C : BraidedMonoidalCat}
    {gE : GroupData (PicardCarrier E)} {gC : GroupData (PicardCarrier C)}
    (Phi : GroupHom gE gC)
    (GE GC : Type) (gGE : GroupData GE) (gGC : GroupData GC)
    (alphaE : GroupIso gE gGE) (alphaC : GroupIso gC gGC) :
    ∃ Psi : GroupHom gGE gGC, (∀ x : PicardCarrier E, Psi.toFun (alphaE.toHom.toFun x) = alphaC.toHom.toFun (Phi.toFun x)) ∧
      (∀ x : PicardCarrier E, Phi.InKernel x ↔ Psi.InKernel (alphaE.toHom.toFun x)) ∧
      (∀ Psi' : GroupHom gGE gGC, (∀ x : PicardCarrier E, Psi'.toFun (alphaE.toHom.toFun x) = alphaC.toHom.toFun (Phi.toFun x)) →
        ∀ y : GE, Psi'.toFun y = Psi.toFun y) := by
  let Psi : GroupHom gGE gGC := px9 (px9 alphaE.invHom Phi) alphaC.toHom
  refine ⟨Psi, ?_, ?_, ?_⟩
  . intro x
    change alphaC.toHom.toFun (Phi.toFun (alphaE.invHom.toFun (alphaE.toHom.toFun x))) =
      alphaC.toHom.toFun (Phi.toFun x)
    rw [alphaE.left_inv x]
  . intro x
    change Phi.toFun x = gC.one ↔
      alphaC.toHom.toFun (Phi.toFun (alphaE.invHom.toFun (alphaE.toHom.toFun x))) = gGC.one
    rw [alphaE.left_inv x]
    constructor
    . intro h
      rw [h, alphaC.toHom.map_one]
    . intro h
      have h1 := congrArg alphaC.invHom.toFun h
      rw [alphaC.left_inv, alphaC.invHom.map_one] at h1
      exact h1
  . intro Psi' hcomm y
    have hy : alphaE.toHom.toFun (alphaE.invHom.toFun y) = y := alphaE.right_inv y
    rw [<- hy, hcomm (alphaE.invHom.toFun y)]
    change alphaC.toHom.toFun (Phi.toFun (alphaE.invHom.toFun y)) =
      alphaC.toHom.toFun (Phi.toFun (alphaE.invHom.toFun (alphaE.toHom.toFun (alphaE.invHom.toFun y))))
    rw [alphaE.left_inv]
private def ps9 {E C : BraidedMonoidalCat}
    {F : BraidedFunctor E C} {R : BraidedFunctor C E}
    (ret : BraidedRetraction F R) (A : AlgData E) :
    AlgIso E (mapAlgData R (mapAlgData F A)) A where
  hom := (ret.eta A.obj).hom
  inv := (ret.eta A.obj).inv
  hom_inv := (ret.eta A.obj).hom_inv
  inv_hom := (ret.eta A.obj).inv_hom
  map_mul := by
    dsimp [mapAlgData]
    rw [R.map_comp, E.comp_assoc, E.comp_assoc, ret.eta_nat A.mul, <- E.comp_assoc (R.map (F.mu A.obj A.obj)), <- E.comp_assoc (R.mu (F.obj A.obj) (F.obj A.obj)), ret.eta_tensor A.obj A.obj]
  map_unit := by
    dsimp [mapAlgData]
    rw [R.map_comp, E.comp_assoc, E.comp_assoc, ret.eta_nat A.unit, <- E.comp_assoc (R.map F.eps), <- E.comp_assoc R.eps, ret.eta_unit, E.id_comp]
private theorem pn0 {E C : BraidedMonoidalCat}
    (F : BraidedFunctor E C)
    (gE : GroupData (PicardCarrier E)) (gC : GroupData (PicardCarrier C))
    (hgE : IsPicardGroup E gE) (hgC : IsPicardGroup C gC)
    (R : BraidedFunctor C E) (ret : BraidedRetraction F R) :
    let Phi := pg6 F gE gC hgE hgC
    Phi.HasLeftInverse /\ Phi.Injective /\ ∀ x : PicardCarrier E, Phi.InKernel x -> x = gE.one := by
  intro Phi
  let Psi : GroupHom gC gE := pg6 R gC gE hgC hgE
  have hleft : ∀ x : PicardCarrier E, Psi.toFun (Phi.toFun x) = x := by
    refine pk2 fun a => ?_
    exact pi4 (a := pf8 R (pf8 F a)) (b := a)
      (pd4 (ps9 ret a.alg))
  have hinj : Phi.Injective := by
    intro x y hxy
    have h1 := congrArg Psi.toFun hxy
    rw [hleft x, hleft y] at h1
    exact h1
  have hker : ∀ x : PicardCarrier E, Phi.InKernel x -> x = gE.one := by
    intro x hx
    apply hinj
    rw [Phi.map_one]
    exact hx
  exact ⟨⟨Psi, hleft⟩, hinj, hker⟩
private theorem pv0 {E C1 C2 : BraidedMonoidalCat}
    (F1 : BraidedFunctor E C1) (F2 : BraidedFunctor C1 C2)
    (gE : GroupData (PicardCarrier E)) (g1 : GroupData (PicardCarrier C1))
    (g2 : GroupData (PicardCarrier C2))
    (Phi1 : GroupHom gE g1) (Phi2 : GroupHom g1 g2) (Phi12 : GroupHom gE g2)
    (hPhi1 : IsPicardInduction F1 gE g1 Phi1)
    (hPhi2 : IsPicardInduction F2 g1 g2 Phi2)
    (hPhi12 : ∀ (a : AzumayaObj E) (c : AzumayaObj C2), BrauerEquiv C2 c.alg (mapAlgData F2 (mapAlgData F1 a.alg)) →
      Phi12.toFun (Quot.mk _ a) = Quot.mk _ c) :
    ∀ x : PicardCarrier E, Phi12.toFun x = Phi2.toFun (Phi1.toFun x) := by
  refine pk2 fun a => ?_
  let b : AzumayaObj C1 := pf8 F1 a
  let c : AzumayaObj C2 := pf8 F2 b
  rw [hPhi12 a c (pc9 C2 _), hPhi1 a b (pc9 C1 _), hPhi2 b c (pc9 C2 _)]
/-! ## Section 4A: Finite Field F3, Matrices, and Representation Categories Rep_{F3}(G) -/
private inductive F3 : Type
  | z0 | z1 | z2
  deriving DecidableEq
private def pk8 : F3 -> F3 -> F3
  | .z0, b => b
  | a, .z0 => a
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1
private def pa9 : F3 -> F3 -> F3
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, b => b
  | a, .z1 => a
  | .z2, .z2 => .z1
private theorem pq5 (a b c : F3) : pk8 (pk8 a b) c = pk8 a (pk8 b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem pB3 (a b : F3) : pk8 a b = pk8 b a := by
  cases a <;> cases b <;> rfl
private theorem pn8 (a : F3) : pk8 .z0 a = a := by cases a <;> rfl
private theorem pp0 (a : F3) : pk8 a .z0 = a := by cases a <;> rfl
private theorem pc0 (a b c : F3) : pa9 (pa9 a b) c = pa9 a (pa9 b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem pi5 (a b : F3) : pa9 a b = pa9 b a := by
  cases a <;> cases b <;> rfl
private theorem pg4 (a : F3) : pa9 .z1 a = a := by cases a <;> rfl
private theorem pk3 (a : F3) : pa9 a .z1 = a := by cases a <;> rfl
private theorem pc5 (a : F3) : pa9 .z0 a = .z0 := by cases a <;> rfl
private theorem pc6 (a : F3) : pa9 a .z0 = .z0 := by cases a <;> rfl
private theorem pz7 (a b c : F3) :
    pa9 a (pk8 b c) = pk8 (pa9 a b) (pa9 a c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem pz3 (a b c : F3) :
    pa9 (pk8 a b) c = pk8 (pa9 a c) (pa9 b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private def pb1 : Nat -> (Nat -> F3) -> F3
  | 0, _ => .z0
  | n + 1, f => pk8 (pb1 n f) (f n)
private theorem pa3 {n : Nat} {f g : Nat -> F3} (h : ∀ i, i < n -> f i = g i) :
    pb1 n f = pb1 n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pb1]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
private theorem pd5 {n : Nat} {f : Nat -> F3} (h : ∀ i, i < n -> f i = .z0) :
    pb1 n f = .z0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pb1]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
    rfl
private theorem pB4 (n : Nat) (f g : Nat -> F3) :
    pb1 n (fun i => pk8 (f i) (g i)) = pk8 (pb1 n f) (pb1 n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pb1, ih]
    rw [pq5, pq5]
    congr 1
    rw [<- pq5, pB3 (pb1 k g) (f k), pq5]
private theorem pc2 (n : Nat) (c : F3) (f : Nat -> F3) :
    pb1 n (fun i => pa9 c (f i)) = pa9 c (pb1 n f) := by
  induction n with
  | zero => exact (pc6 c).symm
  | succ k ih =>
    simp only [pb1, ih, pz7]
private theorem pd7 (n : Nat) (f : Nat -> F3) (c : F3) :
    pb1 n (fun i => pa9 (f i) c) = pa9 (pb1 n f) c := by
  induction n with
  | zero => exact (pc5 c).symm
  | succ k ih =>
    simp only [pb1, ih, pz3]
private theorem pf1 (m n : Nat) (f : Nat -> Nat -> F3) :
    pb1 m (fun i => pb1 n (fun j => f i j)) =
    pb1 n (fun j => pb1 m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [pb1]
    exact (pd5 (fun _ _ => rfl)).symm
  | succ k ih =>
    simp only [pb1, ih, <- pB4]
private theorem pe5 (n k : Nat) (hk : k < n) (c : F3) :
    pb1 n (fun i => if i == k then c else .z0) = c := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    simp only [pb1]
    by_cases hkm : k = m
    . subst hkm
      have h0 : pb1 k (fun i => if i == k then c else .z0) = .z0 :=
        pd5 (fun i hi => by
          have hne : (i == k) = false := beq_false_of_ne (Nat.ne_of_lt hi)
          simp [hne])
      rw [h0, pn8]
      simp
    . have hklt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm
      have hne : (m == k) = false := beq_false_of_ne (fun h => hkm h.symm)
      rw [ih hklt]
      simp [hne, pp0]
private theorem py1 (n k : Nat) (hk : k < n) (c : F3) :
    pb1 n (fun i => if k == i then c else .z0) = c := by
  have hc : ∀ i, i < n -> (if k == i then c else .z0) = (if i == k then c else .z0) := by
    intro i _
    by_cases h : k = i
    . subst h; simp
    . simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  rw [pa3 hc]
  exact pe5 n k hk c
private theorem py5 (a b : Nat) (f : Nat -> F3) :
    pb1 (a + b) f = pk8 (pb1 a f) (pb1 b (fun j => f (a + j))) := by
  induction b with
  | zero => simp only [Nat.add_zero, pb1, pp0]
  | succ k ih =>
    rw [Nat.add_succ, pb1, ih, pb1, pq5]
private theorem ph0 (m n : Nat) (f : Nat -> F3) :
    pb1 (m * n) f = pb1 m (fun i => pb1 n (fun j => f (i * n + j))) := by
  induction m with
  | zero => simp [pb1]
  | succ k ih =>
    rw [Nat.succ_mul, py5, ih, pb1]
/-! ### Matrices over F3 -/
private abbrev Mat := Nat -> Nat -> F3
private def pd1 (n : Nat) : Mat := fun i j => if i < n /\ i == j then .z1 else .z0
private def pb2 (n : Nat) (A B : Mat) : Mat :=
  fun i k => pb1 n (fun j => pa9 (A i j) (B j k))
private def pc8 (c : F3) (A : Mat) : Mat := fun i j => pa9 c (A i j)
private def pb9 (m1 n1 m2 n2 : Nat) (A B : Mat) : Mat :=
  fun i k =>
    if i < m1 * m2 /\ k < n1 * n2 then
      pa9 (A (i / m2) (k / n2)) (B (i % m2) (k % n2))
    else .z0
private def pd8 (m n : Nat) : Mat :=
  fun i k =>
    if i < m * n /\ k < n * m then
      if (i / n == k % m) && (i % n == k / m) then .z1 else .z0
    else .z0
private def pd3 (m n : Nat) (A : Mat) : Prop :=
  ∀ i j, (m <= i ∨ n <= j) -> A i j = .z0
private theorem pa6 (n : Nat) : pd3 n n (pd1 n) := by
  intro i j h
  unfold pd1
  rcases h with hi | hj
  . have hlt : ¬ i < n := Nat.not_lt.mpr hi
    simp [hlt]
  . by_cases hlt : i < n
    . have hne : (i == j) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hj))
      simp [hlt, hne]
    . simp [hlt]
private theorem pa4 {m n p : Nat} {A B : Mat}
    (hA : pd3 m n A) (hB : pd3 n p B) :
    pd3 m p (pb2 n A B) := by
  intro i k h
  unfold pb2
  apply pd5
  intro j _
  rcases h with hi | hk
  . rw [hA i j (Or.inl hi), pc5]
  . rw [hB j k (Or.inr hk), pc6]
private theorem pg5 {m n : Nat} (c : F3) {A : Mat} (hA : pd3 m n A) :
    pd3 m n (pc8 c A) := by
  intro i j h
  unfold pc8
  rw [hA i j h, pc6]
private theorem pa8 (m1 n1 m2 n2 : Nat) (A B : Mat) :
    pd3 (m1 * m2) (n1 * n2) (pb9 m1 n1 m2 n2 A B) := by
  intro i k h
  unfold pb9
  rcases h with hi | hk
  . have hlt : ¬ i < m1 * m2 := Nat.not_lt.mpr hi
    simp [hlt]
  . have hlt : ¬ k < n1 * n2 := Nat.not_lt.mpr hk
    simp [hlt]
private theorem ph2 (m n : Nat) :
    pd3 (m * n) (n * m) (pd8 m n) := by
  intro i k h
  unfold pd8
  rcases h with hi | hk
  . have hlt : ¬ i < m * n := Nat.not_lt.mpr hi
    simp [hlt]
  . have hlt : ¬ k < n * m := Nat.not_lt.mpr hk
    simp [hlt]
private theorem pa7 {m n : Nat} {A : Mat} (hA : pd3 m n A) :
    pb2 m (pd1 m) A = A := by
  funext i k
  unfold pb2 pd1
  by_cases hi : i < m
  . calc pb1 m (fun j => pa9 (if i < m /\ i == j then .z1 else .z0) (A j k))
        = pb1 m (fun j => if i == j then A i k else .z0) := by
          apply pa3
          intro j _
          by_cases hij : i = j
          . subst hij; simp [hi, pg4]
          . have hne : (i == j) = false := beq_false_of_ne hij
            simp [hi, hne, pc5]
      _ = A i k := py1 m i hi (A i k)
  . rw [hA i k (Or.inl (Nat.not_lt.mp hi))]
    apply pd5
    intro j _
    simp [hi, pc5]
private theorem pb7 {m n : Nat} {A : Mat} (hA : pd3 m n A) :
    pb2 n A (pd1 n) = A := by
  funext i k
  unfold pb2 pd1
  by_cases hk : k < n
  . calc pb1 n (fun j => pa9 (A i j) (if j < n /\ j == k then .z1 else .z0))
        = pb1 n (fun j => if j == k then A i k else .z0) := by
          apply pa3
          intro j hj
          by_cases hjk : j = k
          . subst hjk; simp [hj, pk3]
          . have hne : (j == k) = false := beq_false_of_ne hjk
            simp [hj, hne, pc6]
      _ = A i k := pe5 n k hk (A i k)
  . rw [hA i k (Or.inr (Nat.not_lt.mp hk))]
    apply pd5
    intro j hj
    have hne : (j == k) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj (Nat.not_lt.mp hk)))
    simp [hj, hne, pc6]
private theorem pj0 (n p : Nat) (A B C : Mat) :
    pb2 p (pb2 n A B) C = pb2 n A (pb2 p B C) := by
  funext i l
  unfold pb2
  calc pb1 p (fun k => pa9 (pb1 n (fun j => pa9 (A i j) (B j k))) (C k l))
      = pb1 p (fun k => pb1 n (fun j => pa9 (pa9 (A i j) (B j k)) (C k l))) := by
        apply pa3; intro k _; exact (pd7 n _ _).symm
    _ = pb1 n (fun j => pb1 p (fun k => pa9 (A i j) (pa9 (B j k) (C k l)))) := by
        rw [pf1]
        apply pa3; intro j _; apply pa3; intro k _; exact pc0 _ _ _
    _ = pb1 n (fun j => pa9 (A i j) (pb1 p (fun k => pa9 (B j k) (C k l)))) := by
        apply pa3; intro j _; exact pc2 p _ _
private theorem pf3 (n : Nat) (c : F3) (A B : Mat) :
    pb2 n (pc8 c A) B = pc8 c (pb2 n A B) := by
  funext i k
  unfold pb2 pc8
  rw [<- pc2]
  apply pa3; intro j _; exact pc0 _ _ _
private theorem pe7 (n : Nat) (c : F3) (A B : Mat) :
    pb2 n A (pc8 c B) = pc8 c (pb2 n A B) := by
  funext i k
  unfold pb2 pc8
  rw [<- pc2]
  apply pa3; intro j _
  rw [<- pc0, pi5 (A i j) c, pc0]
private theorem pm5 (c d : F3) (A : Mat) :
    pc8 c (pc8 d A) = pc8 (pa9 c d) A := by
  funext i j; exact (pc0 c d (A i j)).symm
private theorem pg2 (m n : Nat) :
    pb9 m m n n (pd1 m) (pd1 n) = pd1 (m * n) := by
  funext i k
  unfold pb9 pd1
  by_cases hi : i < m * n
  . have hn : 0 < n := by
      cases n with
      | zero => simp at hi
      | succ _ => exact Nat.succ_pos _
    have hi1 : i / n < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ hi)
    by_cases hk : k < m * n
    . have hi2 : i % n < n := Nat.mod_lt i hn
      by_cases hik : i = k
      . subst hik; simp [hi, hi1, hi2, pg4]
      . have hne : ¬ (i / n = k / n /\ i % n = k % n) := by
          intro ⟨hq, hr⟩
          apply hik
          have h1 := Nat.div_add_mod i n
          have h2 := Nat.div_add_mod k n
          rw [hq, hr] at h1
          omega
        simp only [hi, hk, and_self, ↓reduceIte, hi1, hi2, true_and]
        have hik_b : (i == k) = false := beq_false_of_ne hik
        simp only [hik_b]
        by_cases hq : i / n = k / n
        . have hr : i % n ≠ k % n := fun h => hne ⟨hq, h⟩
          simp [hq, beq_false_of_ne hr, pc6]
        . simp [beq_false_of_ne hq, pc5]
    . have hik : i ≠ k := fun h => hk (h ▸ hi)
      simp [hi, hk, beq_false_of_ne hik]
  . simp [hi]
private theorem po9 {m1 n1 p1 m2 n2 p2 : Nat}
    (hn2 : 0 < n2) (A1 B1 A2 B2 : Mat) :
    pb2 (n1 * n2) (pb9 m1 n1 m2 n2 A1 A2) (pb9 n1 p1 n2 p2 B1 B2) =
    pb9 m1 p1 m2 p2 (pb2 n1 A1 B1) (pb2 n2 A2 B2) := by
  funext i k
  unfold pb2 pb9
  by_cases hi : i < m1 * m2
  . by_cases hk : k < p1 * p2
    . simp only [hi, hk, and_self, ↓reduceIte, true_and, and_true]
      rw [ph0 n1 n2]
      have hsub : ∀ j1 j2, j1 < n1 -> j2 < n2 →
          (j1 * n2 + j2 < n1 * n2) /\ (j1 * n2 + j2) / n2 = j1 /\ (j1 * n2 + j2) % n2 = j2 := by
        intro j1 j2 hj1 hj2
        refine ⟨?_, ?_, ?_⟩
        . calc j1 * n2 + j2 < j1 * n2 + n2 := Nat.add_lt_add_left hj2 _
            _ = (j1 + 1) * n2 := (Nat.succ_mul j1 n2).symm
            _ <= n1 * n2 := Nat.mul_le_mul_right n2 hj1
        . rw [Nat.mul_comm j1 n2, Nat.mul_add_div hn2, Nat.div_eq_of_lt hj2, Nat.add_zero]
        . rw [Nat.mul_comm j1 n2, Nat.mul_add_mod, Nat.mod_eq_of_lt hj2]
      calc pb1 n1 (fun j1 => pb1 n2 (fun j2 =>
            pa9 (if j1 * n2 + j2 < n1 * n2 then pa9 (A1 (i / m2) ((j1 * n2 + j2) / n2)) (A2 (i % m2) ((j1 * n2 + j2) % n2)) else .z0)
              (if j1 * n2 + j2 < n1 * n2 then pa9 (B1 ((j1 * n2 + j2) / n2) (k / p2)) (B2 ((j1 * n2 + j2) % n2) (k % p2)) else .z0)))
          = pb1 n1 (fun j1 => pb1 n2 (fun j2 =>
              pa9 (pa9 (A1 (i / m2) j1) (B1 j1 (k / p2)))
                (pa9 (A2 (i % m2) j2) (B2 j2 (k % p2))))) := by
            apply pa3; intro j1 hj1
            apply pa3; intro j2 hj2
            obtain ⟨hlt, hdiv, hmod⟩ := hsub j1 j2 hj1 hj2
            simp only [hlt, ↓reduceIte, hdiv, hmod]
            rw [pc0, <- pc0 (A2 (i % m2) j2), pi5 (A2 (i % m2) j2) (B1 j1 (k / p2)), pc0, <- pc0]
        _ = pb1 n1 (fun j1 => pa9 (pa9 (A1 (i / m2) j1) (B1 j1 (k / p2)))
              (pb1 n2 (fun j2 => pa9 (A2 (i % m2) j2) (B2 j2 (k % p2))))) := by
            apply pa3; intro j1 _; exact pc2 n2 _ _
        _ = pa9 (pb1 n1 (fun j1 => pa9 (A1 (i / m2) j1) (B1 j1 (k / p2))))
              (pb1 n2 (fun j2 => pa9 (A2 (i % m2) j2) (B2 j2 (k % p2)))) :=
            pd7 n1 _ _
    . simp only [hi, hk, and_false, ↓reduceIte]
      apply pd5; intro j _; simp [pc6]
  . simp only [hi, false_and, ↓reduceIte]
    apply pd5; intro j _; simp [pc5]
private theorem ps8 (m1 n1 m2 n2 m3 n3 : Nat)
    (hm2 : 0 < m2) (hn2 : 0 < n2) (hm3 : 0 < m3) (hn3 : 0 < n3) (A B C : Mat) :
    pb9 (m1 * m2) (n1 * n2) m3 n3 (pb9 m1 n1 m2 n2 A B) C =
    pb9 m1 n1 (m2 * m3) (n2 * n3) A (pb9 m2 n2 m3 n3 B C) := by
  funext i k
  unfold pb9
  have h1 : (m1 * m2) * m3 = m1 * (m2 * m3) := Nat.mul_assoc m1 m2 m3
  have h2 : (n1 * n2) * n3 = n1 * (n2 * n3) := Nat.mul_assoc n1 n2 n3
  rw [h1, h2]
  by_cases hi : i < m1 * (m2 * m3)
  . by_cases hk : k < n1 * (n2 * n3)
    . have hi3 : i / m3 < m1 * m2 := by
        rw [<- h1] at hi; exact Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hi)
      have hk3 : k / n3 < n1 * n2 := by
        rw [<- h2] at hk; exact Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hk)
      have hi23 : i % (m2 * m3) < m2 * m3 := Nat.mod_lt i (Nat.mul_pos hm2 hm3)
      have hk23 : k % (n2 * n3) < n2 * n3 := Nat.mod_lt k (Nat.mul_pos hn2 hn3)
      simp only [hi, hk, and_self, ↓reduceIte, hi3, hk3, hi23, hk23]
      have hd1 : (i / m3) / m2 = i / (m2 * m3) := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm m3 m2]
      have hd2 : (k / n3) / n2 = k / (n2 * n3) := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm n3 n2]
      have hm_mid : (i / m3) % m2 = (i % (m2 * m3)) / m3 := by
        have hdecomp : i = (i / (m2 * m3)) * (m2 * m3) + i % (m2 * m3) := by
          rw [Nat.mul_comm (i / (m2 * m3)), Nat.div_add_mod]
        have hdiv : i / m3 = (i / (m2 * m3)) * m2 + (i % (m2 * m3)) / m3 := by
          conv => lhs; rw [hdecomp]
          rw [<- Nat.mul_assoc, Nat.mul_comm ((i / (m2 * m3)) * m2) m3, Nat.mul_add_div hm3]
        rw [hdiv, Nat.mul_comm (i / (m2 * m3)) m2, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_comm m2 m3 ▸ hi23))
      have hn_mid : (k / n3) % n2 = (k % (n2 * n3)) / n3 := by
        have hdecomp : k = (k / (n2 * n3)) * (n2 * n3) + k % (n2 * n3) := by
          rw [Nat.mul_comm (k / (n2 * n3)), Nat.div_add_mod]
        have hdiv : k / n3 = (k / (n2 * n3)) * n2 + (k % (n2 * n3)) / n3 := by
          conv => lhs; rw [hdecomp]
          rw [<- Nat.mul_assoc, Nat.mul_comm ((k / (n2 * n3)) * n2) n3, Nat.mul_add_div hn3]
        rw [hdiv, Nat.mul_comm (k / (n2 * n3)) n2, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_comm n2 n3 ▸ hk23))
      have hm_rem : i % m3 = (i % (m2 * m3)) % m3 := by
        rw [Nat.mul_comm m2 m3, Nat.mod_mul_right_mod]
      have hn_rem : k % n3 = (k % (n2 * n3)) % n3 := by
        rw [Nat.mul_comm n2 n3, Nat.mod_mul_right_mod]
      rw [hd1, hd2, hm_mid, hn_mid, hm_rem, hn_rem, pc0]
    . simp [hi, hk]
  . simp [hi]
private theorem po8 {m n : Nat} {A : Mat} (hA : pd3 m n A) :
    pb9 1 1 m n (pd1 1) A = A := by
  funext i k
  unfold pb9 pd1
  rw [Nat.one_mul, Nat.one_mul]
  by_cases hi : i < m
  . by_cases hk : k < n
    . simp [hi, hk, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk, pg4]
    . rw [hA i k (Or.inr (Nat.not_lt.mp hk))]; simp [hi, hk]
  . rw [hA i k (Or.inl (Nat.not_lt.mp hi))]; simp [hi]
private theorem pn9 {m n : Nat} {A : Mat} (hA : pd3 m n A) :
    pb9 m n 1 1 A (pd1 1) = A := by
  funext i k
  unfold pb9 pd1
  rw [Nat.mul_one, Nat.mul_one]
  by_cases hi : i < m
  . by_cases hk : k < n
    . simp [hi, hk, Nat.mod_one, pk3]
    . rw [hA i k (Or.inr (Nat.not_lt.mp hk))]; simp [hi, hk]
  . rw [hA i k (Or.inl (Nat.not_lt.mp hi))]; simp [hi]
private theorem pm9 (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    pb2 (n * m) (pd8 m n) (pd8 n m) = pd1 (m * n) := by
  funext i k
  unfold pb2 pd8 pd1
  by_cases hi : i < m * n
  . have hi1 : i / n < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ hi)
    have hi2 : i % n < n := Nat.mod_lt i hn
    let target := (i % n) * m + (i / n)
    have ht : target < n * m := by
      calc (i % n) * m + (i / n) < (i % n) * m + m := Nat.add_lt_add_left hi1 _
        _ = (i % n + 1) * m := (Nat.succ_mul _ _).symm
        _ <= n * m := Nat.mul_le_mul_right m hi2
    have ht_div : target / m = i % n := by
      dsimp only [target]; rw [Nat.mul_comm (i % n) m, Nat.mul_add_div hm, Nat.div_eq_of_lt hi1, Nat.add_zero]
    have ht_mod : target % m = i / n := by
      dsimp only [target]; rw [Nat.mul_comm (i % n) m, Nat.mul_add_mod, Nat.mod_eq_of_lt hi1]
    calc pb1 (n * m) (fun j =>
          pa9 (if i < m * n /\ j < n * m then if (i / n == j % m) && (i % n == j / m) then .z1 else .z0 else .z0)
            (if j < n * m /\ k < m * n then if (j / m == k % n) && (j % m == k / n) then .z1 else .z0 else .z0))
        = pb1 (n * m) (fun j => if j == target then (if i < m * n /\ i == k then .z1 else .z0) else .z0) := by
          apply pa3; intro j hj
          by_cases hjt : j = target
          . subst hjt
            simp only [hi, ht, and_self, ↓reduceIte, ht_div, ht_mod, beq_self_eq_true, Bool.and_self, pg4, true_and]
            by_cases hk : k < m * n
            . simp only [hk, ↓reduceIte]
              by_cases hik : i = k
              . subst hik; simp
              . have hik_b : (i == k) = false := beq_false_of_ne hik
                have hne : ¬ (i % n = k % n /\ i / n = k / n) := by
                  intro ⟨hr, hq⟩; apply hik
                  have h1 := Nat.div_add_mod i n; have h2 := Nat.div_add_mod k n; rw [hq, hr] at h1; omega
                by_cases hr : i % n = k % n
                . have hq : i / n ≠ k / n := fun h => hne ⟨hr, h⟩
                  simp [hik_b, hr, beq_false_of_ne hq]
                . simp [hik_b, beq_false_of_ne hr]
            . have hik : i ≠ k := fun h => hk (h ▸ hi)
              simp [hk, beq_false_of_ne hik]
          . have hne_b : (j == target) = false := beq_false_of_ne hjt
            have hne : ¬ (i / n = j % m /\ i % n = j / m) := by
              intro ⟨h1, h2⟩; apply hjt
              have := Nat.div_add_mod j m
              change j = (i % n) * m + i / n
              rw [h1, h2, Nat.mul_comm]
              omega
            simp only [hi, hj, and_self, ↓reduceIte, hne_b]
            by_cases h1 : i / n = j % m
            . have h2 : i % n ≠ j / m := fun h => hne ⟨h1, h⟩
              simp [h1, beq_false_of_ne h2, pc5]
            . simp [beq_false_of_ne h1, pc5]
      _ = (if i < m * n /\ i == k then .z1 else .z0) := pe5 (n * m) target ht _
  . simp only [hi, false_and, ↓reduceIte]
    apply pd5; intro j _; simp [pc5]
private theorem pv2 {m1 n1 m2 n2 : Nat} (hm2 : 0 < m2) (hn1 : 0 < n1) (hn2 : 0 < n2)
    (A B : Mat) :
    pb2 (n1 * n2) (pb9 m1 n1 m2 n2 A B) (pd8 n1 n2) =
    pb2 (m2 * m1) (pd8 m1 m2) (pb9 m2 n2 m1 n1 B A) := by
  funext i k
  unfold pb2 pb9 pd8
  by_cases hi : i < m1 * m2
  . by_cases hk : k < n2 * n1
    . have hk1 : k % n1 < n1 := Nat.mod_lt k hn1
      have hk2 : k / n1 < n2 := Nat.div_lt_of_lt_mul (Nat.mul_comm n2 n1 ▸ hk)
      let jL := (k % n1) * n2 + (k / n1)
      have hjL : jL < n1 * n2 := by
        calc (k % n1) * n2 + (k / n1) < (k % n1) * n2 + n2 := Nat.add_lt_add_left hk2 _
          _ = (k % n1 + 1) * n2 := (Nat.succ_mul _ _).symm
          _ <= n1 * n2 := Nat.mul_le_mul_right n2 hk1
      have hjL_div : jL / n2 = k % n1 := by
        dsimp only [jL]; rw [Nat.mul_comm (k % n1) n2, Nat.mul_add_div hn2, Nat.div_eq_of_lt hk2, Nat.add_zero]
      have hjL_mod : jL % n2 = k / n1 := by
        dsimp only [jL]; rw [Nat.mul_comm (k % n1) n2, Nat.mul_add_mod, Nat.mod_eq_of_lt hk2]
      have hLHS :
          pb1 (n1 * n2) (fun j =>
            pa9 (if i < m1 * m2 /\ j < n1 * n2 then pa9 (A (i / m2) (j / n2)) (B (i % m2) (j % n2)) else .z0)
              (if j < n1 * n2 /\ k < n2 * n1 then if (j / n2 == k % n1) && (j % n2 == k / n1) then .z1 else .z0 else .z0)) =
          pa9 (A (i / m2) (k % n1)) (B (i % m2) (k / n1)) := by
        calc _ = pb1 (n1 * n2) (fun j => if j == jL then pa9 (A (i / m2) (k % n1)) (B (i % m2) (k / n1)) else .z0) := by
              apply pa3; intro j hj
              by_cases hjeq : j = jL
              . subst hjeq; simp [hi, hjL, hk, hjL_div, hjL_mod, pk3]
              . have hne_b : (j == jL) = false := beq_false_of_ne hjeq
                have hne : ¬ (j / n2 = k % n1 /\ j % n2 = k / n1) := by
                  intro ⟨h1, h2⟩; apply hjeq
                  have := Nat.div_add_mod j n2
                  change j = (k % n1) * n2 + k / n1
                  rw [<- h1, <- h2, Nat.mul_comm]; omega
                simp only [hi, hj, hk, and_self, ↓reduceIte, hne_b]
                by_cases h1 : j / n2 = k % n1
                . have h2 : j % n2 ≠ k / n1 := fun h => hne ⟨h1, h⟩
                  simp [h1, beq_false_of_ne h2, pc6]
                . simp [beq_false_of_ne h1, pc6]
          _ = pa9 (A (i / m2) (k % n1)) (B (i % m2) (k / n1)) := pe5 (n1 * n2) jL hjL _
      have hi1 : i / m2 < m1 := Nat.div_lt_of_lt_mul (Nat.mul_comm m1 m2 ▸ hi)
      have hi2 : i % m2 < m2 := Nat.mod_lt i hm2
      have hm1 : 0 < m1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hi1
      let jR := (i % m2) * m1 + (i / m2)
      have hjR : jR < m2 * m1 := by
        calc (i % m2) * m1 + (i / m2) < (i % m2) * m1 + m1 := Nat.add_lt_add_left hi1 _
          _ = (i % m2 + 1) * m1 := (Nat.succ_mul _ _).symm
          _ <= m2 * m1 := Nat.mul_le_mul_right m1 hi2
      have hjR_div : jR / m1 = i % m2 := by
        dsimp only [jR]; rw [Nat.mul_comm (i % m2) m1, Nat.mul_add_div hm1, Nat.div_eq_of_lt hi1, Nat.add_zero]
      have hjR_mod : jR % m1 = i / m2 := by
        dsimp only [jR]; rw [Nat.mul_comm (i % m2) m1, Nat.mul_add_mod, Nat.mod_eq_of_lt hi1]
      have hRHS :
          pb1 (m2 * m1) (fun j =>
            pa9 (if i < m1 * m2 /\ j < m2 * m1 then if (i / m2 == j % m1) && (i % m2 == j / m1) then .z1 else .z0 else .z0)
              (if j < m2 * m1 /\ k < n2 * n1 then pa9 (B (j / m1) (k / n1)) (A (j % m1) (k % n1)) else .z0)) =
          pa9 (B (i % m2) (k / n1)) (A (i / m2) (k % n1)) := by
        calc _ = pb1 (m2 * m1) (fun j => if j == jR then pa9 (B (i % m2) (k / n1)) (A (i / m2) (k % n1)) else .z0) := by
              apply pa3; intro j hj
              by_cases hjeq : j = jR
              . subst hjeq; simp [hi, hjR, hk, hjR_div, hjR_mod, pg4]
              . have hne_b : (j == jR) = false := beq_false_of_ne hjeq
                have hne : ¬ (i / m2 = j % m1 /\ i % m2 = j / m1) := by
                  intro ⟨h1, h2⟩; apply hjeq
                  have := Nat.div_add_mod j m1
                  change j = (i % m2) * m1 + i / m2
                  rw [h1, h2, Nat.mul_comm]; omega
                simp only [hi, hj, hk, and_self, ↓reduceIte, hne_b]
                by_cases h1 : i / m2 = j % m1
                . have h2 : i % m2 ≠ j / m1 := fun h => hne ⟨h1, h⟩
                  simp [h1, beq_false_of_ne h2, pc5]
                . simp [beq_false_of_ne h1, pc5]
          _ = pa9 (B (i % m2) (k / n1)) (A (i / m2) (k % n1)) := pe5 (m2 * m1) jR hjR _
      rw [hLHS, hRHS, pi5]
    . have hL : pb1 (n1 * n2) (fun j =>
          pa9 (if i < m1 * m2 /\ j < n1 * n2 then pa9 (A (i / m2) (j / n2)) (B (i % m2) (j % n2)) else .z0)
            (if j < n1 * n2 /\ k < n2 * n1 then if (j / n2 == k % n1) && (j % n2 == k / n1) then .z1 else .z0 else .z0)) = .z0 :=
        pd5 (fun j _ => by simp [hk, pc6])
      have hR : pb1 (m2 * m1) (fun j =>
          pa9 (if i < m1 * m2 /\ j < m2 * m1 then if (i / m2 == j % m1) && (i % m2 == j / m1) then .z1 else .z0 else .z0)
            (if j < m2 * m1 /\ k < n2 * n1 then pa9 (B (j / m1) (k / n1)) (A (j % m1) (k % n1)) else .z0)) = .z0 :=
        pd5 (fun j _ => by simp [hk, pc6])
      rw [hL, hR]
  . have hL : pb1 (n1 * n2) (fun j =>
        pa9 (if i < m1 * m2 /\ j < n1 * n2 then pa9 (A (i / m2) (j / n2)) (B (i % m2) (j % n2)) else .z0)
          (if j < n1 * n2 /\ k < n2 * n1 then if (j / n2 == k % n1) && (j % n2 == k / n1) then .z1 else .z0 else .z0)) = .z0 :=
      pd5 (fun j _ => by simp [hi, pc5])
    have hR : pb1 (m2 * m1) (fun j =>
        pa9 (if i < m1 * m2 /\ j < m2 * m1 then if (i / m2 == j % m1) && (i % m2 == j / m1) then .z1 else .z0 else .z0)
          (if j < m2 * m1 /\ k < n2 * n1 then pa9 (B (j / m1) (k / n1)) (A (j % m1) (k % n1)) else .z0)) = .z0 :=
      pd5 (fun j _ => by simp [hi, pc5])
    rw [hL, hR]
private theorem pt0 (a b c : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    pd8 a (b * c) =
    pb2 (b * a * c) (pb9 (a * b) (b * a) c c (pd8 a b) (pd1 c))
      (pb9 b b (a * c) (c * a) (pd1 b) (pd8 a c)) := by
  funext i k
  unfold pb2 pb9 pd8 pd1
  have h1 : a * (b * c) = a * b * c := (Nat.mul_assoc a b c).symm
  have h2 : b * c * a = b * (c * a) := Nat.mul_assoc b c a
  have h3 : b * a * c = b * (a * c) := Nat.mul_assoc b a c
  by_cases hi : i < a * (b * c)
  . by_cases hk : k < b * c * a
    . have hi_ab : i / c < a * b := by
        rw [h1] at hi; exact Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hi)
      have hi_c : i % c < c := Nat.mod_lt i hc
      have hi_a : (i / c) / b < a := Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ hi_ab)
      have hi_b : (i / c) % b < b := Nat.mod_lt (i / c) hb
      let j0 := ((i / c) % b * a + (i / c) / b) * c + i % c
      have hj0_ba : (i / c) % b * a + (i / c) / b < b * a := by
        calc _ < (i / c) % b * a + a := Nat.add_lt_add_left hi_a _
          _ = ((i / c) % b + 1) * a := (Nat.succ_mul _ _).symm
          _ <= b * a := Nat.mul_le_mul_right a hi_b
      have hj0 : j0 < b * a * c := by
        calc _ < ((i / c) % b * a + (i / c) / b) * c + c := Nat.add_lt_add_left hi_c _
          _ = (((i / c) % b * a + (i / c) / b) + 1) * c := (Nat.succ_mul _ _).symm
          _ <= b * a * c := Nat.mul_le_mul_right c hj0_ba
      have hj0_divc : j0 / c = (i / c) % b * a + (i / c) / b := by
        dsimp only [j0]; rw [Nat.mul_comm _ c, Nat.mul_add_div hc, Nat.div_eq_of_lt hi_c, Nat.add_zero]
      have hj0_modc : j0 % c = i % c := by
        dsimp only [j0]; rw [Nat.mul_comm _ c, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_c]
      have hj0_ac : (i / c) / b * c + i % c < a * c := by
        calc _ < (i / c) / b * c + c := Nat.add_lt_add_left hi_c _
          _ = ((i / c) / b + 1) * c := (Nat.succ_mul _ _).symm
          _ <= a * c := Nat.mul_le_mul_right c hi_a
      have hj0_eq : j0 = (i / c) % b * (a * c) + ((i / c) / b * c + i % c) := by
        change ((i / c) % b * a + (i / c) / b) * c + i % c = _
        rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      have hj0_divac : j0 / (a * c) = (i / c) % b := by
        rw [hj0_eq, Nat.mul_comm ((i / c) % b) (a * c), Nat.mul_add_div (Nat.mul_pos ha hc), Nat.div_eq_of_lt hj0_ac, Nat.add_zero]
      have hj0_modac : j0 % (a * c) = (i / c) / b * c + i % c := by
        rw [hj0_eq, Nat.mul_comm ((i / c) % b) (a * c), Nat.mul_add_mod, Nat.mod_eq_of_lt hj0_ac]
      have hLHS_simp :
          (if i < a * (b * c) /\ k < b * c * a then
            if (i / (b * c) == k % a) && (i % (b * c) == k / a) then F3.z1 else F3.z0 else F3.z0) =
          (if ((i / c) % b == k / (c * a)) && ((i / c) / b == (k % (c * a)) % a) && (i % c == (k % (c * a)) / a) then F3.z1 else F3.z0) := by
        simp only [hi, hk, and_self, ↓reduceIte]
        have hi_bc_div : i / (b * c) = (i / c) / b := by
          rw [Nat.div_div_eq_div_mul, Nat.mul_comm c b]
        have hi_bc_mod : i % (b * c) = (i / c) % b * c + i % c := by
          have hd1 := Nat.div_add_mod i (b * c)
          have hd2 := Nat.div_add_mod i c
          have hd3 := Nat.div_add_mod (i / c) b
          have h1' : (b * c) * ((i / c) / b) + i % (b * c) = c * (b * ((i / c) / b) + (i / c) % b) + i % c := by
            rw [hd3, <- hi_bc_div, hd1, hd2]
          have h2' : (b * c) * ((i / c) / b) = c * (b * ((i / c) / b)) := by
            rw [Nat.mul_comm b c, Nat.mul_assoc]
          rw [Nat.mul_add, <- h2', Nat.mul_comm c ((i / c) % b)] at h1'
          omega
        have hk_ca : k % (c * a) < c * a := Nat.mod_lt k (Nat.mul_pos hc ha)
        have hk_mod : k % a = (k % (c * a)) % a := by rw [Nat.mul_comm c a, Nat.mod_mul_right_mod]
        have hk_div : k / a = k / (c * a) * c + (k % (c * a)) / a := by
          have hkd := Nat.div_add_mod k (c * a)
          have h1' : k = k / (c * a) * c * a + k % (c * a) := by
            rw [Nat.mul_assoc, Nat.mul_comm (k / (c * a)) (c * a)]; omega
          conv => lhs; rw [h1']
          rw [Nat.mul_comm (k / (c * a) * c) a, Nat.mul_add_div ha]
        rw [hi_bc_div, hi_bc_mod, hk_mod, hk_div]
        have hk_r : (k % (c * a)) / a < c := Nat.div_lt_of_lt_mul (Nat.mul_comm c a ▸ hk_ca)
        by_cases hq1 : (i / c) / b = (k % (c * a)) % a
        . by_cases hq2 : (i / c) % b = k / (c * a)
          . by_cases hq3 : i % c = (k % (c * a)) / a
            . simp [hq1, hq2, hq3]
            . simp [hq1, hq2, hq3]
          . have hne : (i / c) % b * c + i % c ≠ k / (c * a) * c + (k % (c * a)) / a := by
              intro heq
              have hdiv1 : ((i / c) % b * c + i % c) / c = (i / c) % b := by
                rw [Nat.mul_comm _ c, Nat.mul_add_div hc, Nat.div_eq_of_lt hi_c, Nat.add_zero]
              have hdiv2 : (k / (c * a) * c + (k % (c * a)) / a) / c = k / (c * a) := by
                rw [Nat.mul_comm _ c, Nat.mul_add_div hc, Nat.div_eq_of_lt hk_r, Nat.add_zero]
              exact hq2 (by rw [<- hdiv1, heq, hdiv2])
            simp [hq1, hq2, hne]
        . rw [<- hk_mod] at hq1; simp [hq1]
      rw [hLHS_simp]
      symm
      calc pb1 (b * a * c) (fun j => _)
          = pb1 (b * a * c) (fun j =>
              if j == j0 then
                (if ((i / c) % b == k / (c * a)) && ((i / c) / b == (k % (c * a)) % a) && (i % c == (k % (c * a)) / a) then .z1 else .z0)
              else .z0) := by
            apply pa3; intro j hj
            by_cases hjeq : j = j0
            . subst hjeq
              have hj0_ba_div : (j0 / c) / a = (i / c) % b := by
                rw [hj0_divc, Nat.mul_comm ((i / c) % b) a, Nat.mul_add_div ha, Nat.div_eq_of_lt hi_a, Nat.add_zero]
              have hj0_ba_mod : (j0 / c) % a = (i / c) / b := by
                rw [hj0_divc, Nat.mul_comm ((i / c) % b) a, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_a]
              have hj0_modac_div : (j0 % (a * c)) / c = (i / c) / b := by
                rw [hj0_modac, Nat.mul_comm _ c, Nat.mul_add_div hc, Nat.div_eq_of_lt hi_c, Nat.add_zero]
              have hj0_modac_mod : (j0 % (a * c)) % c = i % c := by
                rw [hj0_modac, Nat.mul_comm _ c, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_c]
              have hi' : i < a * b * c := h1 ▸ hi
              have hk' : k < b * (c * a) := h2 ▸ hk
              have hj0' : j0 < b * (a * c) := h3 ▸ hj0
              have hk_ca : k % (c * a) < c * a := Nat.mod_lt k (Nat.mul_pos hc ha)
              rw [hj0_ba_div, hj0_ba_mod, hj0_modac_div, hj0_modac_mod]
              simp only [hi', hj0, hj0', hk', and_self, ↓reduceIte, hi_ab, hj0_ba, hi_c, hj0_divc, hj0_modc, hj0_divac, hj0_modac, hj0_ac, hk_ca, hi_b, beq_self_eq_true]
              by_cases hq2 : (i / c) % b = k / (c * a)
              . simp [hq2, pg4]
              . simp [hq2, pc5, pc6]
            . have hne_b : (j == j0) = false := beq_false_of_ne hjeq
              simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
              have hL0 : (if i < a * b * c /\ j < b * a * c then
                  pa9 (if i / c < a * b /\ j / c < b * a then
                      if ((i / c) / b == (j / c) % a) && ((i / c) % b == (j / c) / a) then .z1 else .z0 else .z0)
                    (if i % c < c /\ i % c == j % c then .z1 else .z0) else .z0) = .z0 := by
                have hne : ¬ ((i / c) / b = (j / c) % a /\ (i / c) % b = (j / c) / a /\ i % c = j % c) := by
                  intro ⟨hA, hB, hC⟩; apply hjeq
                  have hd1 := Nat.div_add_mod j c
                  have hd2 := Nat.div_add_mod (j / c) a
                  change j = ((i / c) % b * a + (i / c) / b) * c + i % c
                  rw [hA, hB, hC, Nat.mul_comm ((j / c) / a) a, hd2, Nat.mul_comm (j / c) c, hd1]
                by_cases hC : i % c = j % c
                . by_cases hA : (i / c) / b = (j / c) % a
                  . have hB : (i / c) % b ≠ (j / c) / a := fun h => hne ⟨hA, h, hC⟩
                    simp [hA, beq_false_of_ne hB, pc5]
                  . simp [beq_false_of_ne hA, pc5]
                . simp [beq_false_of_ne hC, pc6]
              rw [hL0, pc5]
        _ = _ := pe5 (b * a * c) j0 hj0 _
    . have hk' : ¬ k < b * (c * a) := by rw [<- h2]; exact hk
      simp only [hi, hk, and_false, ↓reduceIte]
      symm; apply pd5; intro j _; simp [hk', pc6]
  . have hi' : ¬ i < a * b * c := by rw [<- h1]; exact hi
    simp only [hi, false_and, ↓reduceIte]
    symm; apply pd5; intro j _; simp [hi', pc5]
private theorem pw8 (a b c : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    pd8 (a * b) c =
    pb2 (a * c * b) (pb9 a a (b * c) (c * b) (pd1 a) (pd8 b c))
      (pb9 (a * c) (c * a) b b (pd8 a c) (pd1 b)) := by
  have h1 := pt0 c a b hc ha hb
  have h_inv_step :
      pb2 (c * a * b) (pd8 (a * b) c) (pd8 c (a * b)) = pd1 (a * b * c) := by
    rw [Nat.mul_assoc c a b]
    exact pm9 (a * b) c (Nat.mul_pos ha hb) hc
  calc pd8 (a * b) c
      = pb2 (c * a * b) (pd8 (a * b) c) (pd1 (c * a * b)) :=
        (pb7 (by rw [Nat.mul_assoc c a b]; exact ph2 (a * b) c)).symm
    _ = pb2 (c * a * b) (pd8 (a * b) c)
          (pb2 (a * b * c) (pd8 c (a * b))
            (pb2 (a * c * b) (pb9 a a (b * c) (c * b) (pd1 a) (pd8 b c))
              (pb9 (a * c) (c * a) b b (pd8 a c) (pd1 b)))) := by
        congr 1
        rw [h1, pj0 (a * c * b) (a * b * c)]
        have hmid :
            pb2 (a * b * c) (pb9 a a (c * b) (b * c) (pd1 a) (pd8 c b))
              (pb2 (a * c * b) (pb9 a a (b * c) (c * b) (pd1 a) (pd8 b c))
                (pb9 (a * c) (c * a) b b (pd8 a c) (pd1 b))) =
            pb9 (a * c) (c * a) b b (pd8 a c) (pd1 b) := by
          rw [<- pj0 (a * b * c) (a * c * b)]
          rw [Nat.mul_assoc a b c]
          rw [po9 (Nat.mul_pos hb hc) (pd1 a) (pd1 a) (pd8 c b) (pd8 b c)]
          rw [pa7 (pa6 a), pm9 c b hc hb, pg2 a (c * b), <- Nat.mul_assoc]
          exact pa7 (pa8 (a * c) (c * a) b b (pd8 a c) (pd1 b))
        rw [hmid]
        rw [po9 hb (pd8 c a) (pd8 a c) (pd1 b) (pd1 b)]
        rw [pm9 c a hc ha, pa7 (pa6 b), pg2 (c * a) b]
    _ = pb2 (a * b * c) (pb2 (c * a * b) (pd8 (a * b) c) (pd8 c (a * b)))
          (pb2 (a * c * b) (pb9 a a (b * c) (c * b) (pd1 a) (pd8 b c))
            (pb9 (a * c) (c * a) b b (pd8 a c) (pd1 b))) := by
        rw [pj0]
    _ = pb2 (a * c * b) (pb9 a a (b * c) (c * b) (pd1 a) (pd8 b c))
          (pb9 (a * c) (c * a) b b (pd8 a c) (pd1 b)) := by
        rw [h_inv_step]
        exact pa7 (pa4
          (by rw [Nat.mul_assoc a b c, Nat.mul_assoc a c b]; exact pa8 a a (b * c) (c * b) (pd1 a) (pd8 b c))
          (pa8 (a * c) (c * a) b b (pd8 a c) (pd1 b)))
/-! ### Finite Group Representation Categories Rep_{F3}(G) -/
private structure FinGroup where
  Carrier : Type
  mul : Carrier -> Carrier -> Carrier
  one : Carrier
  inv : Carrier -> Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one
private structure RepObj (G : FinGroup) where
  dim : Nat
  pos : 0 < dim
  act : G.Carrier -> Mat
  act_bounded : ∀ g, pd3 dim dim (act g)
  act_one : act G.one = pd1 dim
  act_mul : ∀ g h, act (G.mul g h) = pb2 dim (act g) (act h)
private structure RepHom (G : FinGroup) (X Y : RepObj G) where
  mat : Mat
  bounded : pd3 X.dim Y.dim mat
  equiv : ∀ g, pb2 X.dim (X.act g) mat = pb2 Y.dim mat (Y.act g)
private theorem pb5 {G : FinGroup} {X Y : RepObj G} {f g : RepHom G X Y}
    (h : f.mat = g.mat) : f = g := by
  cases f; cases g; cases h; rfl
private def pg3 (G : FinGroup) : RepObj G where
  dim := 1
  pos := Nat.zero_lt_one
  act := fun _ => pd1 1
  act_bounded := fun _ => pa6 1
  act_one := rfl
  act_mul := fun _ _ => (pa7 (pa6 1)).symm
private def pb8 {G : FinGroup} (X Y : RepObj G) : RepObj G where
  dim := X.dim * Y.dim
  pos := Nat.mul_pos X.pos Y.pos
  act := fun g => pb9 X.dim X.dim Y.dim Y.dim (X.act g) (Y.act g)
  act_bounded := fun g => pa8 X.dim X.dim Y.dim Y.dim (X.act g) (Y.act g)
  act_one := by rw [X.act_one, Y.act_one, pg2]
  act_mul := fun g h => by
    rw [X.act_mul g h, Y.act_mul g h, <- po9 Y.pos]
private def pa5 (G : FinGroup) : BraidedMonoidalCat where
  Obj := RepObj G
  Hom := RepHom G
  id := fun X => ⟨pd1 X.dim, pa6 X.dim, fun g => by
    rw [pb7 (X.act_bounded g), pa7 (X.act_bounded g)]⟩
  comp := fun {X Y Z} f g => ⟨pb2 Y.dim f.mat g.mat, pa4 f.bounded g.bounded, fun s => by
    rw [<- pj0 X.dim Y.dim, f.equiv s, pj0 Y.dim Y.dim, g.equiv s, <- pj0 Y.dim Z.dim]⟩
  id_comp := fun {X Y} f => pb5 (pa7 f.bounded)
  comp_id := fun {X Y} f => pb5 (pb7 f.bounded)
  comp_assoc := fun {W X Y Z} f g h => pb5 (pj0 X.dim Y.dim f.mat g.mat h.mat)
  tensorObj := pb8
  tensorUnit := pg3 G
  tensorHom := fun {X1 Y1 X2 Y2} f g =>
    ⟨pb9 X1.dim Y1.dim X2.dim Y2.dim f.mat g.mat, pa8 X1.dim Y1.dim X2.dim Y2.dim f.mat g.mat, fun s => by
       dsimp [pb8]
       rw [po9 X2.pos, f.equiv s, g.equiv s, <- po9 Y2.pos]⟩
  tensor_id := fun X Y => pb5 (pg2 X.dim Y.dim)
  tensor_comp := fun {X1 Y1 Z1 X2 Y2 Z2} f1 g1 f2 g2 =>
    pb5 (po9 Y2.pos f1.mat g1.mat f2.mat g2.mat).symm
  assoc := fun X Y Z =>
    ⟨pd1 (X.dim * Y.dim * Z.dim), by dsimp [pb8]; rw [<- Nat.mul_assoc]; exact pa6 _, fun s => by
       dsimp [pb8]
       have ha := ps8 X.dim X.dim Y.dim Y.dim Z.dim Z.dim Y.pos Y.pos Z.pos Z.pos (X.act s) (Y.act s) (Z.act s)
       rw [pb7 (pa8 _ _ _ _ _ _), ha, <- Nat.mul_assoc]
       exact (pa7 (by rw [Nat.mul_assoc]; exact pa8 _ _ _ _ _ _)).symm⟩
  assocInv := fun X Y Z =>
    ⟨pd1 (X.dim * (Y.dim * Z.dim)), by dsimp [pb8]; rw [Nat.mul_assoc]; exact pa6 _, fun s => by
       dsimp [pb8]
       have ha := (ps8 X.dim X.dim Y.dim Y.dim Z.dim Z.dim Y.pos Y.pos Z.pos Z.pos (X.act s) (Y.act s) (Z.act s)).symm
       rw [pb7 (pa8 _ _ _ _ _ _), ha, Nat.mul_assoc]
       exact (pa7 (by rw [<- Nat.mul_assoc]; exact pa8 _ _ _ _ _ _)).symm⟩
  assoc_inv_left := fun X Y Z => pb5 (by
    dsimp [pb8]; rw [<- Nat.mul_assoc]; exact pa7 (pa6 _))
  assoc_inv_right := fun X Y Z => pb5 (by
    dsimp [pb8]; rw [Nat.mul_assoc]; exact pa7 (pa6 _))
  assoc_nat := fun {X1 Y1 X2 Y2 X3 Y3} f g h => pb5 (by
    dsimp [pb8]
    rw [pb7 (pa8 _ _ _ _ _ _), ps8 X1.dim Y1.dim X2.dim Y2.dim X3.dim Y3.dim X2.pos Y2.pos X3.pos Y3.pos f.mat g.mat h.mat, <- Nat.mul_assoc]
    exact (pa7 (by rw [Nat.mul_assoc]; exact pa8 _ _ _ _ _ _)).symm)
  leftUnitor := fun X =>
    ⟨pd1 X.dim, by dsimp [pb8, pg3]; rw [Nat.one_mul]; exact pa6 X.dim, fun s => by
       dsimp [pb8, pg3]
       rw [Nat.one_mul, po8 (X.act_bounded s), pb7 (X.act_bounded s), pa7 (X.act_bounded s)]⟩
  leftUnitorInv := fun X =>
    ⟨pd1 X.dim, by dsimp [pb8, pg3]; rw [Nat.one_mul]; exact pa6 X.dim, fun s => by
       dsimp [pb8, pg3]
       rw [Nat.one_mul, po8 (X.act_bounded s), pb7 (X.act_bounded s), pa7 (X.act_bounded s)]⟩
  leftUnitor_inv_left := fun X => pb5 (by
    dsimp [pb8, pg3]; rw [Nat.one_mul]; exact pa7 (pa6 X.dim))
  leftUnitor_inv_right := fun X => pb5 (by
    dsimp [pb8, pg3]; rw [Nat.one_mul]; exact pa7 (pa6 X.dim))
  leftUnitor_nat := fun {X Y} f => pb5 (by
    dsimp [pb8, pg3]
    rw [Nat.one_mul, po8 f.bounded, pb7 f.bounded, pa7 f.bounded])
  rightUnitor := fun X =>
    ⟨pd1 X.dim, by dsimp [pb8, pg3]; rw [Nat.mul_one]; exact pa6 X.dim, fun s => by
       dsimp [pb8, pg3]
       rw [Nat.mul_one, pn9 (X.act_bounded s), pb7 (X.act_bounded s), pa7 (X.act_bounded s)]⟩
  rightUnitorInv := fun X =>
    ⟨pd1 X.dim, by dsimp [pb8, pg3]; rw [Nat.mul_one]; exact pa6 X.dim, fun s => by
       dsimp [pb8, pg3]
       rw [Nat.mul_one, pn9 (X.act_bounded s), pb7 (X.act_bounded s), pa7 (X.act_bounded s)]⟩
  rightUnitor_inv_left := fun X => pb5 (by
    dsimp [pb8, pg3]; rw [Nat.mul_one]; exact pa7 (pa6 X.dim))
  rightUnitor_inv_right := fun X => pb5 (by
    dsimp [pb8, pg3]; rw [Nat.mul_one]; exact pa7 (pa6 X.dim))
  rightUnitor_nat := fun {X Y} f => pb5 (by
    dsimp [pb8, pg3]
    rw [Nat.mul_one, pn9 f.bounded, pb7 f.bounded, pa7 f.bounded])
  pentagon := fun W X Y Z => pb5 (by
    dsimp [pb8]
    rw [<- Nat.mul_assoc W.dim X.dim Y.dim, <- Nat.mul_assoc X.dim Y.dim Z.dim, pg2, pg2, <- Nat.mul_assoc, <- Nat.mul_assoc, <- Nat.mul_assoc]
    simp only [pa7 (pa6 _)])
  triangle := fun X Y => pb5 (by
    dsimp [pb8, pg3]
    rw [Nat.mul_one, Nat.one_mul, pg2]
    exact pa7 (pa6 _))
  braid := fun X Y =>
    ⟨pd8 X.dim Y.dim, ph2 X.dim Y.dim, fun s => by dsimp [pb8]; exact pv2 Y.pos X.pos Y.pos (X.act s) (Y.act s)⟩
  braidInv := fun X Y =>
    ⟨pd8 Y.dim X.dim, ph2 Y.dim X.dim, fun s => by dsimp [pb8]; exact pv2 X.pos Y.pos X.pos (Y.act s) (X.act s)⟩
  braid_inv_left := fun X Y => pb5 (pm9 X.dim Y.dim X.pos Y.pos)
  braid_inv_right := fun X Y => pb5 (pm9 Y.dim X.dim Y.pos X.pos)
  braid_nat := fun {X1 Y1 X2 Y2} f g =>
    pb5 (pv2 X2.pos Y1.pos Y2.pos f.mat g.mat)
  hexagon_left := fun X Y Z => pb5 (by
    dsimp [pb8]
    rw [pb7 (ph2 X.dim (Y.dim * Z.dim)), <- Nat.mul_assoc, pa7 (by rw [Nat.mul_assoc]; exact ph2 X.dim (Y.dim * Z.dim)), Nat.mul_assoc Y.dim X.dim Z.dim, pa7 (pa8 Y.dim Y.dim (X.dim * Z.dim) (Z.dim * X.dim) _ _),
      <- Nat.mul_assoc Y.dim X.dim Z.dim]
    exact pt0 X.dim Y.dim Z.dim X.pos Y.pos Z.pos)
  hexagon_right := fun X Y Z => pb5 (by
    dsimp [pb8]
    rw [pb7 (ph2 (X.dim * Y.dim) Z.dim), Nat.mul_assoc, pa7 (by rw [<- Nat.mul_assoc]; exact ph2 (X.dim * Y.dim) Z.dim), <- Nat.mul_assoc X.dim Z.dim Y.dim, pa7 (pa8 (X.dim * Z.dim) (Z.dim * X.dim) Y.dim Y.dim _ _)]
    exact pw8 X.dim Y.dim Z.dim X.pos Y.pos Z.pos)
private theorem pl3 (G : FinGroup) : IsSymmetric (pa5 G) := by
  intro Y X
  exact pb5 (pm9 X.dim Y.dim X.pos Y.pos)
private def ph1 {H G : FinGroup} (q : G.Carrier -> H.Carrier)
    (hq1 : q G.one = H.one) (hqm : ∀ a b, q (G.mul a b) = H.mul (q a) (q b))
    (X : RepObj H) : RepObj G where
  dim := X.dim
  pos := X.pos
  act := fun g => X.act (q g)
  act_bounded := fun g => X.act_bounded (q g)
  act_one := by rw [hq1, X.act_one]
  act_mul := fun a b => by rw [hqm a b, X.act_mul]
private def pf6 {H G : FinGroup} (q : G.Carrier -> H.Carrier)
    (hq1 : q G.one = H.one) (hqm : ∀ a b, q (G.mul a b) = H.mul (q a) (q b)) :
    BraidedFunctor (pa5 H) (pa5 G) where
  obj := ph1 q hq1 hqm
  map := fun {X Y} f => ⟨f.mat, f.bounded, fun g => f.equiv (q g)⟩
  map_id := fun _ => pb5 rfl
  map_comp := fun _ _ => pb5 rfl
  mu := fun X Y => (pa5 G).id (pb8 (ph1 q hq1 hqm X) (ph1 q hq1 hqm Y))
  muInv := fun X Y => (pa5 G).id (pb8 (ph1 q hq1 hqm X) (ph1 q hq1 hqm Y))
  mu_inv_left := fun X Y => pb5 (pa7 (pa6 _))
  mu_inv_right := fun X Y => pb5 (pa7 (pa6 _))
  mu_nat := fun {X1 Y1 X2 Y2} f g => pb5 (by
    dsimp [pa5, pb8, ph1]
    rw [pb7 (pa8 _ _ _ _ _ _), pa7 (pa8 _ _ _ _ _ _)])
  eps := (pa5 G).id (pg3 G)
  epsInv := (pa5 G).id (pg3 G)
  eps_inv_left := pb5 (pa7 (pa6 1))
  eps_inv_right := pb5 (pa7 (pa6 1))
  map_assoc := fun X Y Z => pb5 (by
    dsimp [pa5, pb8, ph1]
    rw [pg2, pg2, <- Nat.mul_assoc, pa7 (pa6 _), pa7 (pa6 _)])
  map_leftUnitor := fun X => pb5 (by
    dsimp [pa5, pb8, pg3, ph1]
    rw [Nat.one_mul, pg2, Nat.one_mul]
    simp only [pa7 (pa6 _)])
  map_rightUnitor := fun X => pb5 (by
    dsimp [pa5, pb8, pg3, ph1]
    rw [Nat.mul_one, pg2, Nat.mul_one]
    simp only [pa7 (pa6 _)])
  map_braid := fun X Y => pb5 (by
    dsimp [pa5, pb8, ph1]
    rw [pa7 (ph2 X.dim Y.dim), pb7 (ph2 X.dim Y.dim)])
private theorem pt1 {H G : FinGroup} (q : G.Carrier -> H.Carrier)
    (hq1 : q G.one = H.one) (hqm : ∀ a b, q (G.mul a b) = H.mul (q a) (q b))
    (hsurj : ∀ h : H.Carrier, ∃ g : G.Carrier, q g = h) :
    FullyFaithful (pf6 q hq1 hqm) := by
  intro X Y
  refine ⟨fun f => ⟨f.mat, f.bounded, fun h => ?_⟩, fun _ => pb5 rfl, fun _ => pb5 rfl⟩
  rcases hsurj h with ⟨g, rfl⟩
  exact f.equiv g
private def pm3 {H G : FinGroup} (q : G.Carrier -> H.Carrier)
    (hq1 : q G.one = H.one) (hqm : ∀ a b, q (G.mul a b) = H.mul (q a) (q b))
    (hsurj : ∀ h : H.Carrier, ∃ g : G.Carrier, q g = h) :
    BfcOver (pa5 H) (pa5 G) where
  symmE := pl3 H
  functor := pf6 q hq1 hqm
  fullyFaithful := pt1 q hq1 hqm hsurj
  intoCenter := fun X => pl3 G (ph1 q hq1 hqm X)
/-! ### Concrete Finite Groups: V4, D8, V4 x V4 -/
private def pb3 : FinGroup where
  Carrier := Bool × Bool
  mul := fun a b => (xor a.1 b.1, xor a.2 b.2)
  one := (false, false)
  inv := fun a => a
  mul_assoc := fun a b c => by cases a; cases b; cases c; simp
  one_mul := fun a => by cases a; simp
  mul_one := fun a => by cases a; simp
  inv_mul := fun a => by cases a; simp
  mul_inv := fun a => by cases a; simp
private def pt8 : FinGroup where
  Carrier := Fin 4 × Bool
  mul := fun a b => (if a.2 then a.1 - b.1 else a.1 + b.1, xor a.2 b.2)
  one := (0, false)
  inv := fun a => (if a.2 then a.1 else -a.1, a.2)
  mul_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    revert a1 b1 c1 a2 b2 c2; decide
  one_mul := fun ⟨a1, a2⟩ => by revert a1 a2; decide
  mul_one := fun ⟨a1, a2⟩ => by revert a1 a2; decide
  inv_mul := fun ⟨a1, a2⟩ => by revert a1 a2; decide
  mul_inv := fun ⟨a1, a2⟩ => by revert a1 a2; decide
private def py8 (g : pt8.Carrier) : pb3.Carrier :=
  (g.1.val % 2 == 1, g.2)
private theorem py6 : py8 pt8.one = pb3.one := rfl
private theorem py7 (a b : pt8.Carrier) :
    py8 (pt8.mul a b) = pb3.mul (py8 a) (py8 b) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  dsimp only [py8, pt8, pb3]
  revert a1 a2 b1 b2; decide
private theorem pB2 (h : pb3.Carrier) : ∃ g : pt8.Carrier, py8 g = h := by
  rcases h with ⟨h1, h2⟩
  exact ⟨(if h1 then 1 else 0, h2), by cases h1 <;> cases h2 <;> rfl⟩
private def pu1 : FinGroup where
  Carrier := pb3.Carrier × pb3.Carrier
  mul := fun a b => (pb3.mul a.1 b.1, pb3.mul a.2 b.2)
  one := (pb3.one, pb3.one)
  inv := fun a => a
  mul_assoc := fun a b c => by
    simp only [Prod.mk.injEq]
    exact ⟨pb3.mul_assoc a.1 b.1 c.1, pb3.mul_assoc a.2 b.2 c.2⟩
  one_mul := fun a => by
    rcases a with ⟨a1, a2⟩
    simp only [Prod.mk.injEq]
    exact ⟨pb3.one_mul a1, pb3.one_mul a2⟩
  mul_one := fun a => by
    rcases a with ⟨a1, a2⟩
    simp only [Prod.mk.injEq]
    exact ⟨pb3.mul_one a1, pb3.mul_one a2⟩
  inv_mul := fun a => by
    rcases a with ⟨a1, a2⟩
    simp only [Prod.mk.injEq]
    exact ⟨pb3.inv_mul a1, pb3.inv_mul a2⟩
  mul_inv := fun a => by
    rcases a with ⟨a1, a2⟩
    simp only [Prod.mk.injEq]
    exact ⟨pb3.mul_inv a1, pb3.mul_inv a2⟩
/-! ## Section 4B: Entry Formulas, Pauli Azumaya Algebra, and D8 Splitting -/
private theorem pb6 {m n : Nat} {A B : Mat}
    (hA : pd3 m n A) (hB : pd3 m n B)
    (h : ∀ i : Fin m, ∀ j : Fin n, A i.val j.val = B i.val j.val) : A = B := by
  funext i j
  by_cases hi : i < m
  . by_cases hj : j < n
    . exact h ⟨i, hi⟩ ⟨j, hj⟩
    . rw [hA i j (Or.inr (Nat.not_lt.mp hj)), hB i j (Or.inr (Nat.not_lt.mp hj))]
  . rw [hA i j (Or.inl (Nat.not_lt.mp hi)), hB i j (Or.inl (Nat.not_lt.mp hi))]
private theorem pn1 {G : FinGroup} (A B : AlgData (pa5 G))
    {a1 b1 a2 b2 a b : Nat}
    (ha1 : a1 < A.obj.dim) (hb1 : b1 < B.obj.dim)
    (ha2 : a2 < A.obj.dim) (hb2 : b2 < B.obj.dim)
    (ha : a < A.obj.dim) (hb : b < B.obj.dim) :
    (algTensorData (pa5 G) A B).mul.mat
      ((a1 * B.obj.dim + b1) * (A.obj.dim * B.obj.dim) + (a2 * B.obj.dim + b2))
      (a * B.obj.dim + b) =
    pa9 (A.mul.mat (a1 * A.obj.dim + a2) a) (B.mul.mat (b1 * B.obj.dim + b2) b) := by
  have hA := A.obj.pos
  have hB := B.obj.pos
  have hsimp :
      (algTensorData (pa5 G) A B).mul.mat =
      pb2 (A.obj.dim * A.obj.dim * (B.obj.dim * B.obj.dim))
        (pb9 A.obj.dim A.obj.dim (B.obj.dim * A.obj.dim * B.obj.dim) (A.obj.dim * B.obj.dim * B.obj.dim)
          (pd1 A.obj.dim)
          (pb9 (B.obj.dim * A.obj.dim) (A.obj.dim * B.obj.dim) B.obj.dim B.obj.dim
            (pd8 B.obj.dim A.obj.dim) (pd1 B.obj.dim)))
        (pb9 (A.obj.dim * A.obj.dim) A.obj.dim (B.obj.dim * B.obj.dim) B.obj.dim A.mul.mat B.mul.mat) := by
    dsimp [algTensorData, pa5, pb8]
    have hK : pd3 (A.obj.dim * (A.obj.dim * B.obj.dim * B.obj.dim)) (A.obj.dim * B.obj.dim)
        (pb9 (A.obj.dim * A.obj.dim) A.obj.dim (B.obj.dim * B.obj.dim) B.obj.dim A.mul.mat B.mul.mat) := by
      rw [Nat.mul_assoc A.obj.dim B.obj.dim B.obj.dim, <- Nat.mul_assoc A.obj.dim A.obj.dim]
      exact pa8 _ _ _ _ _ _
    have h1 : pb2 (A.obj.dim * (A.obj.dim * (B.obj.dim * B.obj.dim)))
        (pb9 A.obj.dim A.obj.dim (A.obj.dim * B.obj.dim * B.obj.dim) (A.obj.dim * (B.obj.dim * B.obj.dim))
          (pd1 A.obj.dim) (pd1 (A.obj.dim * B.obj.dim * B.obj.dim)))
        (pb2 (A.obj.dim * A.obj.dim * (B.obj.dim * B.obj.dim))
          (pd1 (A.obj.dim * (A.obj.dim * (B.obj.dim * B.obj.dim))))
          (pb9 (A.obj.dim * A.obj.dim) A.obj.dim (B.obj.dim * B.obj.dim) B.obj.dim A.mul.mat B.mul.mat)) =
      pb9 (A.obj.dim * A.obj.dim) A.obj.dim (B.obj.dim * B.obj.dim) B.obj.dim A.mul.mat B.mul.mat := by
      rw [<- Nat.mul_assoc A.obj.dim A.obj.dim (B.obj.dim * B.obj.dim)]
      rw [pa7 (pa8 _ _ _ _ _ _)]
      rw [Nat.mul_assoc A.obj.dim B.obj.dim B.obj.dim, pg2]
      rw [<- Nat.mul_assoc A.obj.dim A.obj.dim (B.obj.dim * B.obj.dim)]
      exact pa7 (pa8 _ _ _ _ _ _)
    rw [h1]
    have h2 : pb2 (A.obj.dim * (B.obj.dim * A.obj.dim * B.obj.dim))
        (pb9 A.obj.dim A.obj.dim (B.obj.dim * (A.obj.dim * B.obj.dim)) (B.obj.dim * A.obj.dim * B.obj.dim)
          (pd1 A.obj.dim) (pd1 (B.obj.dim * (A.obj.dim * B.obj.dim))))
        (pb2 (A.obj.dim * (A.obj.dim * B.obj.dim * B.obj.dim))
          (pb9 A.obj.dim A.obj.dim (B.obj.dim * A.obj.dim * B.obj.dim) (A.obj.dim * B.obj.dim * B.obj.dim)
            (pd1 A.obj.dim)
            (pb9 (B.obj.dim * A.obj.dim) (A.obj.dim * B.obj.dim) B.obj.dim B.obj.dim
              (pd8 B.obj.dim A.obj.dim) (pd1 B.obj.dim)))
          (pb9 (A.obj.dim * A.obj.dim) A.obj.dim (B.obj.dim * B.obj.dim) B.obj.dim A.mul.mat B.mul.mat)) =
      pb2 (A.obj.dim * (A.obj.dim * B.obj.dim * B.obj.dim))
        (pb9 A.obj.dim A.obj.dim (B.obj.dim * A.obj.dim * B.obj.dim) (A.obj.dim * B.obj.dim * B.obj.dim)
          (pd1 A.obj.dim)
          (pb9 (B.obj.dim * A.obj.dim) (A.obj.dim * B.obj.dim) B.obj.dim B.obj.dim
            (pd8 B.obj.dim A.obj.dim) (pd1 B.obj.dim)))
        (pb9 (A.obj.dim * A.obj.dim) A.obj.dim (B.obj.dim * B.obj.dim) B.obj.dim A.mul.mat B.mul.mat) := by
      rw [<- Nat.mul_assoc B.obj.dim A.obj.dim B.obj.dim, pg2]
      exact pa7 (pa4 (pa8 _ _ _ _ _ _) hK)
    rw [h2]
    rw [Nat.mul_assoc A.obj.dim B.obj.dim (A.obj.dim * B.obj.dim), <- Nat.mul_assoc B.obj.dim A.obj.dim B.obj.dim]
    rw [pa7 (pa4 (pa8 _ _ _ _ _ _) hK)]
    congr 1
    rw [Nat.mul_assoc A.obj.dim A.obj.dim, <- Nat.mul_assoc A.obj.dim B.obj.dim B.obj.dim]
  rw [hsimp]
  unfold pb2
  let i := (a1 * B.obj.dim + b1) * (A.obj.dim * B.obj.dim) + (a2 * B.obj.dim + b2)
  let j0 := (a1 * A.obj.dim + a2) * (B.obj.dim * B.obj.dim) + (b1 * B.obj.dim + b2)
  let k := a * B.obj.dim + b
  have hk_lt : k < A.obj.dim * B.obj.dim := by
    calc _ < a * B.obj.dim + B.obj.dim := Nat.add_lt_add_left hb _
      _ = (a + 1) * B.obj.dim := (Nat.succ_mul _ _).symm
      _ <= A.obj.dim * B.obj.dim := Nat.mul_le_mul_right _ ha
  have ha12 : a1 * A.obj.dim + a2 < A.obj.dim * A.obj.dim := by
    calc _ < a1 * A.obj.dim + A.obj.dim := Nat.add_lt_add_left ha2 _
      _ = (a1 + 1) * A.obj.dim := (Nat.succ_mul _ _).symm
      _ <= A.obj.dim * A.obj.dim := Nat.mul_le_mul_right _ ha1
  have hb12 : b1 * B.obj.dim + b2 < B.obj.dim * B.obj.dim := by
    calc _ < b1 * B.obj.dim + B.obj.dim := Nat.add_lt_add_left hb2 _
      _ = (b1 + 1) * B.obj.dim := (Nat.succ_mul _ _).symm
      _ <= B.obj.dim * B.obj.dim := Nat.mul_le_mul_right _ hb1
  have hj0_lt : j0 < A.obj.dim * A.obj.dim * (B.obj.dim * B.obj.dim) := by
    calc _ < (a1 * A.obj.dim + a2) * (B.obj.dim * B.obj.dim) + (B.obj.dim * B.obj.dim) :=
          Nat.add_lt_add_left hb12 _
      _ = (a1 * A.obj.dim + a2 + 1) * (B.obj.dim * B.obj.dim) := (Nat.succ_mul _ _).symm
      _ <= A.obj.dim * A.obj.dim * (B.obj.dim * B.obj.dim) := Nat.mul_le_mul_right _ ha12
  have hi_eq : i = a1 * (B.obj.dim * A.obj.dim * B.obj.dim) + ((b1 * A.obj.dim + a2) * B.obj.dim + b2) := by
    dsimp only [i]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc a1 B.obj.dim (A.obj.dim * B.obj.dim), <- Nat.mul_assoc B.obj.dim A.obj.dim B.obj.dim, <- Nat.mul_assoc b1 A.obj.dim B.obj.dim, Nat.add_assoc, Nat.add_assoc]
  have hba1 : b1 * A.obj.dim + a2 < B.obj.dim * A.obj.dim := by
    calc _ < b1 * A.obj.dim + A.obj.dim := Nat.add_lt_add_left ha2 _
      _ = (b1 + 1) * A.obj.dim := (Nat.succ_mul _ _).symm
      _ <= B.obj.dim * A.obj.dim := Nat.mul_le_mul_right _ hb1
  have hmid_i : (b1 * A.obj.dim + a2) * B.obj.dim + b2 < B.obj.dim * A.obj.dim * B.obj.dim := by
    calc _ < (b1 * A.obj.dim + a2) * B.obj.dim + B.obj.dim := Nat.add_lt_add_left hb2 _
      _ = (b1 * A.obj.dim + a2 + 1) * B.obj.dim := (Nat.succ_mul _ _).symm
      _ <= B.obj.dim * A.obj.dim * B.obj.dim := Nat.mul_le_mul_right _ hba1
  have hi_lt : i < A.obj.dim * (B.obj.dim * A.obj.dim * B.obj.dim) := by
    rw [hi_eq]
    calc _ < a1 * (B.obj.dim * A.obj.dim * B.obj.dim) + (B.obj.dim * A.obj.dim * B.obj.dim) :=
          Nat.add_lt_add_left hmid_i _
      _ = (a1 + 1) * (B.obj.dim * A.obj.dim * B.obj.dim) := (Nat.succ_mul _ _).symm
      _ <= A.obj.dim * (B.obj.dim * A.obj.dim * B.obj.dim) := Nat.mul_le_mul_right _ ha1
  have hi_div : i / (B.obj.dim * A.obj.dim * B.obj.dim) = a1 := by
    rw [hi_eq, Nat.mul_comm a1 _, Nat.mul_add_div (Nat.mul_pos (Nat.mul_pos hB hA) hB), Nat.div_eq_of_lt hmid_i, Nat.add_zero]
  have hi_mod : i % (B.obj.dim * A.obj.dim * B.obj.dim) = (b1 * A.obj.dim + a2) * B.obj.dim + b2 := by
    rw [hi_eq, Nat.mul_comm a1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt hmid_i]
  have hi_mod_div : (i % (B.obj.dim * A.obj.dim * B.obj.dim)) / B.obj.dim = b1 * A.obj.dim + a2 := by
    rw [hi_mod, Nat.mul_comm _ B.obj.dim, Nat.mul_add_div hB, Nat.div_eq_of_lt hb2, Nat.add_zero]
  have hi_mod_mod : (i % (B.obj.dim * A.obj.dim * B.obj.dim)) % B.obj.dim = b2 := by
    rw [hi_mod, Nat.mul_comm _ B.obj.dim, Nat.mul_add_mod, Nat.mod_eq_of_lt hb2]
  have hi_b1 : (b1 * A.obj.dim + a2) / A.obj.dim = b1 := by
    rw [Nat.mul_comm b1 A.obj.dim, Nat.mul_add_div hA, Nat.div_eq_of_lt ha2, Nat.add_zero]
  have hi_a2 : (b1 * A.obj.dim + a2) % A.obj.dim = a2 := by
    rw [Nat.mul_comm b1 A.obj.dim, Nat.mul_add_mod, Nat.mod_eq_of_lt ha2]
  have hj0_eq : j0 = a1 * (A.obj.dim * B.obj.dim * B.obj.dim) + ((a2 * B.obj.dim + b1) * B.obj.dim + b2) := by
    dsimp only [j0]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc a1 A.obj.dim (B.obj.dim * B.obj.dim), <- Nat.mul_assoc A.obj.dim B.obj.dim B.obj.dim, <- Nat.mul_assoc a2 B.obj.dim B.obj.dim, Nat.add_assoc, Nat.add_assoc]
  have hab_mid : a2 * B.obj.dim + b1 < A.obj.dim * B.obj.dim := by
    calc _ < a2 * B.obj.dim + B.obj.dim := Nat.add_lt_add_left hb1 _
      _ = (a2 + 1) * B.obj.dim := (Nat.succ_mul _ _).symm
      _ <= A.obj.dim * B.obj.dim := Nat.mul_le_mul_right _ ha2
  have hmid_j0 : (a2 * B.obj.dim + b1) * B.obj.dim + b2 < A.obj.dim * B.obj.dim * B.obj.dim := by
    calc _ < (a2 * B.obj.dim + b1) * B.obj.dim + B.obj.dim := Nat.add_lt_add_left hb2 _
      _ = (a2 * B.obj.dim + b1 + 1) * B.obj.dim := (Nat.succ_mul _ _).symm
      _ <= A.obj.dim * B.obj.dim * B.obj.dim := Nat.mul_le_mul_right _ hab_mid
  have hdim_eq : A.obj.dim * A.obj.dim * (B.obj.dim * B.obj.dim) = A.obj.dim * (A.obj.dim * B.obj.dim * B.obj.dim) := by
    rw [Nat.mul_assoc A.obj.dim A.obj.dim (B.obj.dim * B.obj.dim), <- Nat.mul_assoc A.obj.dim B.obj.dim B.obj.dim]
  calc pb1 (A.obj.dim * A.obj.dim * (B.obj.dim * B.obj.dim)) (fun j => _)
      = pb1 (A.obj.dim * A.obj.dim * (B.obj.dim * B.obj.dim))
          (fun j => if j == j0 then pa9 (A.mul.mat (a1 * A.obj.dim + a2) a) (B.mul.mat (b1 * B.obj.dim + b2) b) else .z0) := by
        apply pa3; intro j hj
        have hj' : j < A.obj.dim * (A.obj.dim * B.obj.dim * B.obj.dim) := hdim_eq ▸ hj
        by_cases hjeq : j = j0
        . subst hjeq
          have hj0_div : j0 / (A.obj.dim * B.obj.dim * B.obj.dim) = a1 := by
            rw [hj0_eq, Nat.mul_comm a1 _, Nat.mul_add_div (Nat.mul_pos (Nat.mul_pos hA hB) hB), Nat.div_eq_of_lt hmid_j0, Nat.add_zero]
          have hj0_mod : j0 % (A.obj.dim * B.obj.dim * B.obj.dim) = (a2 * B.obj.dim + b1) * B.obj.dim + b2 := by
            rw [hj0_eq, Nat.mul_comm a1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt hmid_j0]
          have hj0_md : (j0 % (A.obj.dim * B.obj.dim * B.obj.dim)) / B.obj.dim = a2 * B.obj.dim + b1 := by
            rw [hj0_mod, Nat.mul_comm _ B.obj.dim, Nat.mul_add_div hB, Nat.div_eq_of_lt hb2, Nat.add_zero]
          have hj0_mm : (j0 % (A.obj.dim * B.obj.dim * B.obj.dim)) % B.obj.dim = b2 := by
            rw [hj0_mod, Nat.mul_comm _ B.obj.dim, Nat.mul_add_mod, Nat.mod_eq_of_lt hb2]
          have hj0_a2 : (a2 * B.obj.dim + b1) / B.obj.dim = a2 := by
            rw [Nat.mul_comm a2 B.obj.dim, Nat.mul_add_div hB, Nat.div_eq_of_lt hb1, Nat.add_zero]
          have hj0_b1 : (a2 * B.obj.dim + b1) % B.obj.dim = b1 := by
            rw [Nat.mul_comm a2 B.obj.dim, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1]
          have hj0_dBB : j0 / (B.obj.dim * B.obj.dim) = a1 * A.obj.dim + a2 := by
            dsimp only [j0]
            rw [Nat.mul_comm _ (B.obj.dim * B.obj.dim), Nat.mul_add_div (Nat.mul_pos hB hB), Nat.div_eq_of_lt hb12, Nat.add_zero]
          have hj0_mBB : j0 % (B.obj.dim * B.obj.dim) = b1 * B.obj.dim + b2 := by
            dsimp only [j0]
            rw [Nat.mul_comm _ (B.obj.dim * B.obj.dim), Nat.mul_add_mod, Nat.mod_eq_of_lt hb12]
          have hk_d : k / B.obj.dim = a := by
            dsimp only [k]; rw [Nat.mul_comm a B.obj.dim, Nat.mul_add_div hB, Nat.div_eq_of_lt hb, Nat.add_zero]
          have hk_m : k % B.obj.dim = b := by
            dsimp only [k]; rw [Nat.mul_comm a B.obj.dim, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
          change pa9
              (pb9 A.obj.dim A.obj.dim (B.obj.dim * A.obj.dim * B.obj.dim) (A.obj.dim * B.obj.dim * B.obj.dim)
                (pd1 A.obj.dim)
                (pb9 (B.obj.dim * A.obj.dim) (A.obj.dim * B.obj.dim) B.obj.dim B.obj.dim
                  (pd8 B.obj.dim A.obj.dim) (pd1 B.obj.dim)) i j0)
              (pb9 (A.obj.dim * A.obj.dim) A.obj.dim (B.obj.dim * B.obj.dim) B.obj.dim A.mul.mat B.mul.mat j0 k) = _
          unfold pb9 pd1 pd8
          rw [hi_div, hj0_div, hi_mod_div, hj0_md, hi_mod_mod, hj0_mm, hi_mod, hj0_mod, hi_b1, hi_a2, hj0_a2, hj0_b1, hj0_dBB, hj0_mBB, hk_d, hk_m]
          simp only [hi_lt, hj', hj0_lt, hk_lt, hmid_i, hmid_j0, hba1, hab_mid, ha1, hb2, and_self, beq_self_eq_true, Bool.and_self, ↓reduceIte, pg4]
        . have hne_b : (j == j0) = false := beq_false_of_ne hjeq
          simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
          have hL0 : pb9 A.obj.dim A.obj.dim (B.obj.dim * A.obj.dim * B.obj.dim) (A.obj.dim * B.obj.dim * B.obj.dim)
              (pd1 A.obj.dim)
              (pb9 (B.obj.dim * A.obj.dim) (A.obj.dim * B.obj.dim) B.obj.dim B.obj.dim
                (pd8 B.obj.dim A.obj.dim) (pd1 B.obj.dim)) i j = .z0 := by
            unfold pb9 pd1 pd8
            simp only [hi_lt, hj', and_self, ↓reduceIte, hi_div, ha1, true_and, hi_mod_div, hi_mod_mod, hba1, hi_b1, hi_a2, hb2]
            have hmodj : j % (A.obj.dim * B.obj.dim * B.obj.dim) < A.obj.dim * B.obj.dim * B.obj.dim :=
              Nat.mod_lt j (Nat.mul_pos (Nat.mul_pos hA hB) hB)
            simp only [hmodj]
            have hnot : ¬ (a1 = j / (A.obj.dim * B.obj.dim * B.obj.dim) ∧
                b1 = ((j % (A.obj.dim * B.obj.dim * B.obj.dim)) / B.obj.dim) % B.obj.dim ∧
                a2 = ((j % (A.obj.dim * B.obj.dim * B.obj.dim)) / B.obj.dim) / B.obj.dim ∧
                b2 = (j % (A.obj.dim * B.obj.dim * B.obj.dim)) % B.obj.dim) := by
              intro ⟨h1, h2, h3, h4⟩; apply hjeq
              have hd1 := Nat.div_add_mod j (A.obj.dim * B.obj.dim * B.obj.dim)
              have hd2 := Nat.div_add_mod (j % (A.obj.dim * B.obj.dim * B.obj.dim)) B.obj.dim
              have hd3 := Nat.div_add_mod ((j % (A.obj.dim * B.obj.dim * B.obj.dim)) / B.obj.dim) B.obj.dim
              rw [hj0_eq, h1, h2, h3, h4]
              rw [Nat.mul_comm ((j % (A.obj.dim * B.obj.dim * B.obj.dim)) / B.obj.dim / B.obj.dim) B.obj.dim, hd3]
              rw [Nat.mul_comm ((j % (A.obj.dim * B.obj.dim * B.obj.dim)) / B.obj.dim) B.obj.dim, hd2]
              rw [Nat.mul_comm (j / (A.obj.dim * B.obj.dim * B.obj.dim)) (A.obj.dim * B.obj.dim * B.obj.dim), hd1]
            by_cases h1 : a1 = j / (A.obj.dim * B.obj.dim * B.obj.dim)
            . by_cases h4 : b2 = (j % (A.obj.dim * B.obj.dim * B.obj.dim)) % B.obj.dim
              . by_cases h2 : b1 = ((j % (A.obj.dim * B.obj.dim * B.obj.dim)) / B.obj.dim) % B.obj.dim
                . have h3 : a2 ≠ ((j % (A.obj.dim * B.obj.dim * B.obj.dim)) / B.obj.dim) / B.obj.dim :=
                    fun h => hnot ⟨h1, h2, h, h4⟩
                  simp only [h1, h2, beq_self_eq_true, beq_false_of_ne h3, h4, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pc5, pc6, ite_self]
                . simp only [h1, beq_self_eq_true, beq_false_of_ne h2, h4, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pc5, pc6, ite_self]
              . simp only [h1, beq_self_eq_true, beq_false_of_ne h4, Bool.false_eq_true, ↓reduceIte, pc6, ite_self]
            . simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, pc5]
          rw [hL0, pc5]
    _ = pa9 (A.mul.mat (a1 * A.obj.dim + a2) a) (B.mul.mat (b1 * B.obj.dim + b2) b) :=
        pe5 _ j0 hj0_lt _
private theorem pk7 {G : FinGroup} (X : DualizableObj (pa5 G))
    {c1 d1 c2 d2 c d : Nat}
    (hc1 : c1 < X.obj.dim) (hd1 : d1 < X.dual.dim)
    (hc2 : c2 < X.obj.dim) (hd2 : d2 < X.dual.dim)
    (hc : c < X.obj.dim) (hd : d < X.dual.dim) :
    (endAlgData (pa5 G) X).mul.mat
      ((c1 * X.dual.dim + d1) * (X.obj.dim * X.dual.dim) + (c2 * X.dual.dim + d2))
      (c * X.dual.dim + d) =
    if c1 == c /\ d2 == d then X.ev.mat (d1 * X.obj.dim + c2) 0 else .z0 := by
  have hO := X.obj.pos
  have hD := X.dual.pos
  have hsimp :
      (endAlgData (pa5 G) X).mul.mat =
      pb9 X.obj.dim X.obj.dim (X.dual.dim * X.obj.dim * X.dual.dim) X.dual.dim
        (pd1 X.obj.dim)
        (pb9 (X.dual.dim * X.obj.dim) 1 X.dual.dim X.dual.dim X.ev.mat (pd1 X.dual.dim)) := by
    dsimp [endAlgData, pa5, pb8, pg3]
    rw [Nat.one_mul, pg2, pb7 (pa8 _ _ _ _ _ _)]
    rw [<- Nat.mul_assoc X.dual.dim X.obj.dim X.dual.dim, pg2, pa7 (pa8 _ _ _ _ _ _)]
    rw [Nat.mul_assoc X.obj.dim X.dual.dim (X.obj.dim * X.dual.dim), <- Nat.mul_assoc X.dual.dim X.obj.dim X.dual.dim]
    exact pa7 (pa8 _ _ _ _ _ _)
  rw [hsimp]
  let i := (c1 * X.dual.dim + d1) * (X.obj.dim * X.dual.dim) + (c2 * X.dual.dim + d2)
  let k := c * X.dual.dim + d
  have hi_eq : i = c1 * (X.dual.dim * X.obj.dim * X.dual.dim) + ((d1 * X.obj.dim + c2) * X.dual.dim + d2) := by
    dsimp only [i]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc c1 X.dual.dim (X.obj.dim * X.dual.dim), <- Nat.mul_assoc X.dual.dim X.obj.dim X.dual.dim, <- Nat.mul_assoc d1 X.obj.dim X.dual.dim, Nat.add_assoc, Nat.add_assoc]
  have hdo : d1 * X.obj.dim + c2 < X.dual.dim * X.obj.dim := by
    calc _ < d1 * X.obj.dim + X.obj.dim := Nat.add_lt_add_left hc2 _
      _ = (d1 + 1) * X.obj.dim := (Nat.succ_mul _ _).symm
      _ <= X.dual.dim * X.obj.dim := Nat.mul_le_mul_right _ hd1
  have hmid : (d1 * X.obj.dim + c2) * X.dual.dim + d2 < X.dual.dim * X.obj.dim * X.dual.dim := by
    calc _ < (d1 * X.obj.dim + c2) * X.dual.dim + X.dual.dim := Nat.add_lt_add_left hd2 _
      _ = (d1 * X.obj.dim + c2 + 1) * X.dual.dim := (Nat.succ_mul _ _).symm
      _ <= X.dual.dim * X.obj.dim * X.dual.dim := Nat.mul_le_mul_right _ hdo
  have hi_lt : i < X.obj.dim * (X.dual.dim * X.obj.dim * X.dual.dim) := by
    rw [hi_eq]
    calc _ < c1 * (X.dual.dim * X.obj.dim * X.dual.dim) + (X.dual.dim * X.obj.dim * X.dual.dim) :=
          Nat.add_lt_add_left hmid _
      _ = (c1 + 1) * (X.dual.dim * X.obj.dim * X.dual.dim) := (Nat.succ_mul _ _).symm
      _ <= X.obj.dim * (X.dual.dim * X.obj.dim * X.dual.dim) := Nat.mul_le_mul_right _ hc1
  have hk_lt : k < X.obj.dim * X.dual.dim := by
    calc _ < c * X.dual.dim + X.dual.dim := Nat.add_lt_add_left hd _
      _ = (c + 1) * X.dual.dim := (Nat.succ_mul _ _).symm
      _ <= X.obj.dim * X.dual.dim := Nat.mul_le_mul_right _ hc
  have hi_div : i / (X.dual.dim * X.obj.dim * X.dual.dim) = c1 := by
    rw [hi_eq, Nat.mul_comm c1 _, Nat.mul_add_div (Nat.mul_pos (Nat.mul_pos hD hO) hD), Nat.div_eq_of_lt hmid, Nat.add_zero]
  have hi_mod : i % (X.dual.dim * X.obj.dim * X.dual.dim) = (d1 * X.obj.dim + c2) * X.dual.dim + d2 := by
    rw [hi_eq, Nat.mul_comm c1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt hmid]
  have hi_md : (i % (X.dual.dim * X.obj.dim * X.dual.dim)) / X.dual.dim = d1 * X.obj.dim + c2 := by
    rw [hi_mod, Nat.mul_comm _ X.dual.dim, Nat.mul_add_div hD, Nat.div_eq_of_lt hd2, Nat.add_zero]
  have hi_mm : (i % (X.dual.dim * X.obj.dim * X.dual.dim)) % X.dual.dim = d2 := by
    rw [hi_mod, Nat.mul_comm _ X.dual.dim, Nat.mul_add_mod, Nat.mod_eq_of_lt hd2]
  have hk_div : k / X.dual.dim = c := by
    dsimp only [k]; rw [Nat.mul_comm c X.dual.dim, Nat.mul_add_div hD, Nat.div_eq_of_lt hd, Nat.add_zero]
  have hk_mod : k % X.dual.dim = d := by
    dsimp only [k]; rw [Nat.mul_comm c X.dual.dim, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  change pb9 X.obj.dim X.obj.dim (X.dual.dim * X.obj.dim * X.dual.dim) X.dual.dim
      (pd1 X.obj.dim)
      (pb9 (X.dual.dim * X.obj.dim) 1 X.dual.dim X.dual.dim X.ev.mat (pd1 X.dual.dim)) i k = _
  unfold pb9 pd1
  rw [hi_div, hk_div, hi_md, hi_mm, hi_mod, hk_mod]
  simp only [hi_lt, hk_lt, hmid, hc1, hd, hd2, Nat.one_mul, Nat.div_eq_of_lt hd, Nat.mod_eq_of_lt hd, and_self, true_and, ↓reduceIte]
  by_cases h1 : c1 = c
  . by_cases h2 : d2 = d
    . simp [h1, h2, pg4, pk3]
    . simp [h1, h2, pc6]
  . simp [h1, pc5]
/-! ### The Pauli Azumaya Algebra in Rep_{F3}(V4) -/
private def pn2 (g : pb3.Carrier) : Nat -> F3
  | 0 => .z1
  | 1 => if g.1 then .z2 else .z1
  | 2 => if xor g.1 g.2 then .z2 else .z1
  | 3 => if g.2 then .z2 else .z1
  | _ => .z0
private def po7 (g : pb3.Carrier) : Mat :=
  fun i j => if i < 4 /\ i == j then pn2 g i else .z0
private theorem ph6 (g : pb3.Carrier) : pd3 4 4 (po7 g) := by
  intro i j h; unfold po7
  rcases h with hi | hj
  . simp [Nat.not_lt.mpr hi]
  . by_cases hlt : i < 4
    . simp [hlt, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hj))]
    . simp [hlt]
private def pm7 : RepObj pb3 where
  dim := 4
  pos := by decide
  act := po7
  act_bounded := ph6
  act_one := by
    apply pb6 (ph6 pb3.one) (pa6 4)
    intro i j; revert i j; decide
  act_mul := fun g h => by
    apply pb6 (ph6 _) (pa4 (ph6 g) (ph6 h))
    intro i j; rcases g with ⟨g1, g2⟩; rcases h with ⟨h1, h2⟩
    dsimp only [pb3]; revert g1 g2 h1 h2 i j; decide
private def pa2 : Nat -> Nat -> Nat -> F3
  | 0, b, c => if b < 4 /\ b == c then .z1 else .z0
  | a, 0, c => if a < 4 /\ a == c then .z1 else .z0
  | 1, 1, 0 => .z1
  | 2, 2, 0 => .z1
  | 3, 3, 0 => .z2
  | 1, 2, 3 => .z2
  | 2, 1, 3 => .z1
  | 2, 3, 1 => .z1
  | 3, 2, 1 => .z2
  | 3, 1, 2 => .z1
  | 1, 3, 2 => .z2
  | _, _, _ => .z0
private def pj6 : Mat :=
  fun i c => if i < 16 /\ c < 4 then pa2 (i / 4) (i % 4) c else .z0
private def pm4 : Mat :=
  fun i c => if i == 0 /\ c == 0 then .z1 else .z0
private theorem pe6 : pd3 16 4 pj6 := by
  intro i c h; unfold pj6
  rcases h with hi | hc
  . simp [Nat.not_lt.mpr hi]
  . simp [Nat.not_lt.mpr hc]
private theorem pg9 : pd3 1 4 pm4 := by
  intro i c h; unfold pm4
  rcases h with hi | hc
  . simp [beq_false_of_ne (show i ≠ 0 by omega)]
  . simp [beq_false_of_ne (show c ≠ 0 by omega)]
private def pd0 : AlgData (pa5 pb3) where
  obj := pm7
  mul :=
    ⟨pj6, pe6, fun g => by
       apply pb6 (m := 16) (n := 4)
         (pa4 (pa8 4 4 4 4 _ _) pe6)
         (pa4 pe6 (ph6 g))
       intro i c; rcases g with ⟨g1, g2⟩; revert g1 g2 i c; decide⟩
  unit :=
    ⟨pm4, pg9, fun g => by
       apply pb6 (m := 1) (n := 4)
         (pa4 (pa6 1) pg9)
         (pa4 pg9 (ph6 g))
       intro i c; rcases g with ⟨g1, g2⟩; revert g1 g2 i c; decide⟩
private theorem pl5 (a b c d : Fin 4) :
    pb1 4 (fun k => pa9 (pa2 a.val b.val k) (pa2 k c.val d.val)) =
    pb1 4 (fun k => pa9 (pa2 a.val k d.val) (pa2 b.val c.val k)) := by
  revert a b c d; decide
private theorem pu8 : IsAlg (pa5 pb3) pd0 where
  mul_assoc := pb5 (by
    dsimp [pa5, pb8, pd0, pm7]
    rw [pa7 (pa4 (pa8 4 4 16 4 _ _) pe6)]
    apply pb6 (m := 64) (n := 4)
      (pa4 (pa8 16 4 4 4 _ _) pe6)
      (pa4 (pa8 4 4 16 4 _ _) pe6)
    intro i d
    let a : Fin 4 := ⟨i.val / 16, by omega⟩
    let b : Fin 4 := ⟨i.val % 16 / 4, by omega⟩
    let c : Fin 4 := ⟨i.val % 16 % 4, by omega⟩
    have hieq : i.val = (a.val * 4 + b.val) * 4 + c.val := by dsimp only [a, b, c]; omega
    have hL : pb2 16 (pb9 16 4 4 4 pj6 (pd1 4)) pj6 i.val d.val =
        pb1 4 (fun k => pa9 (pa2 a.val b.val k) (pa2 k c.val d.val)) := by
      unfold pb2
      rw [show (16 : Nat) = 4 * 4 from rfl, ph0 4 4]
      apply pa3; intro k hk
      calc pb1 4 (fun c' => _)
          = pb1 4 (fun c' => if c' == c.val then pa9 (pa2 a.val b.val k) (pa2 k c.val d.val) else .z0) := by
            apply pa3; intro c' hc'
            unfold pb9 pd1 pj6
            have h1 : i.val < 16 * 4 := i.isLt
            have h2 : k * 4 + c' < 4 * 4 := by omega
            have h3 : i.val / 4 = a.val * 4 + b.val := by omega
            have h4 : i.val % 4 = c.val := by omega
            have h5 : (k * 4 + c') / 4 = k := by omega
            have h6 : (k * 4 + c') % 4 = c' := by omega
            have h7 : a.val * 4 + b.val < 16 := by omega
            simp only [h1, h2, h3, h4, h5, h6, h7, hk, c.isLt, d.isLt, and_self, ↓reduceIte, show (a.val * 4 + b.val) / 4 = a.val by omega, show (a.val * 4 + b.val) % 4 = b.val by omega]
            by_cases hcc : c' = c.val
            . subst hcc; simp [pk3]
            . simp [beq_false_of_ne hcc, beq_false_of_ne (Ne.symm hcc), pc6, pc5]
        _ = _ := pe5 4 c.val c.isLt _
    have hR : pb2 16 (pb9 4 4 16 4 (pd1 4) pj6) pj6 i.val d.val =
        pb1 4 (fun k => pa9 (pa2 a.val k d.val) (pa2 b.val c.val k)) := by
      unfold pb2
      rw [show (16 : Nat) = 4 * 4 from rfl, ph0 4 4]
      calc pb1 4 (fun a' => pb1 4 (fun k => _))
          = pb1 4 (fun a' => if a' == a.val then
              pb1 4 (fun k => pa9 (pa2 a.val k d.val) (pa2 b.val c.val k)) else .z0) := by
            apply pa3; intro a' ha'
            by_cases haa : a' = a.val
            . subst haa
              simp only [beq_self_eq_true, ↓reduceIte]
              apply pa3; intro k hk
              unfold pb9 pd1 pj6
              have h1 : i.val < 4 * 16 := i.isLt
              have h2 : a.val * 4 + k < 4 * 4 := by omega
              have h3 : i.val / 16 = a.val := by omega
              have h4 : i.val % 16 = b.val * 4 + c.val := by omega
              have h5 : (a.val * 4 + k) / 4 = a.val := by omega
              have h6 : (a.val * 4 + k) % 4 = k := by omega
              have h7 : b.val * 4 + c.val < 16 := by omega
              simp only [h1, h2, h3, h4, h5, h6, h7, hk, a.isLt, d.isLt, beq_self_eq_true, and_self, ↓reduceIte, show (b.val * 4 + c.val) / 4 = b.val by omega, show (b.val * 4 + c.val) % 4 = c.val by omega, pg4, pi5]
            . simp only [beq_false_of_ne haa, Bool.false_eq_true, ↓reduceIte]
              apply pd5; intro k hk
              unfold pb9 pd1 pj6
              have h1 : i.val < 4 * 16 := i.isLt
              have h2 : a' * 4 + k < 4 * 4 := by omega
              have h3 : i.val / 16 = a.val := by omega
              have h5 : (a' * 4 + k) / 4 = a' := by omega
              simp only [h1, h2, h3, h5, a.isLt, beq_false_of_ne (Ne.symm haa), and_self, Bool.false_eq_true, and_false, ↓reduceIte, pc5]
        _ = _ := pe5 4 a.val a.isLt _
    rw [hL, hR]
    exact pl5 a b c d)
  unit_left := pb5 (by
    apply pb6 (m := 4) (n := 4)
      (pa4 (pa8 1 4 4 4 _ _) pe6)
      (pa6 4)
    intro i c; revert i c; decide)
  unit_right := pb5 (by
    apply pb6 (m := 4) (n := 4)
      (pa4 (pa8 4 4 1 4 _ _) pe6)
      (pa6 4)
    intro i c; revert i c; decide)
private def pm0 : Mat :=
  fun i k => if i < 16 /\ k == 0 /\ (i / 4 == i % 4) then .z1 else .z0
private def pn7 : Mat :=
  fun i k => if i == 0 /\ k < 16 /\ (k / 4 == k % 4) then .z1 else .z0
private theorem pj7 : pd3 16 1 pm0 := by
  intro i k h; unfold pm0
  rcases h with hi | hk
  . simp [Nat.not_lt.mpr hi]
  . simp [beq_false_of_ne (show k ≠ 0 by omega)]
private theorem pk5 : pd3 1 16 pn7 := by
  intro i k h; unfold pn7
  rcases h with hi | hk
  . simp [beq_false_of_ne (show i ≠ 0 by omega)]
  . simp [Nat.not_lt.mpr hk]
private def pj9 : DualizableObj (pa5 pb3) where
  obj := pm7
  dual := pm7
  ev := ⟨pm0, pj7, fun g => by
    apply pb6 (m := 16) (n := 1)
      (pa4 (pa8 4 4 4 4 _ _) pj7)
      (pa4 pj7 (pa6 1))
    intro i k; rcases g with ⟨g1, g2⟩; revert g1 g2 i k; decide⟩
  coev := ⟨pn7, pk5, fun g => by
    apply pb6 (m := 1) (n := 16)
      (pa4 (pa6 1) pk5)
      (pa4 pk5 (pa8 4 4 4 4 _ _))
    intro i k; rcases g with ⟨g1, g2⟩; revert g1 g2 i k; decide⟩
  retract := ⟨pm0, pj7, fun g => by
    apply pb6 (m := 16) (n := 1)
      (pa4 (pa8 4 4 4 4 _ _) pj7)
      (pa4 pj7 (pa6 1))
    intro i k; rcases g with ⟨g1, g2⟩; revert g1 g2 i k; decide⟩
  zig := pb5 (by
    dsimp [pa5, pb8, pg3, pm7]
    rw [pa7 (pa4 (pa8 1 16 4 4 _ _)
          (pa4 (pa6 64) (pa4 (pa8 4 4 16 1 _ _) (pa6 4))))]
    rw [pa7 (pa4 (pa8 4 4 16 1 _ _) (pa6 4))]
    rw [pb7 (pa8 4 4 16 1 _ _)]
    apply pb6 (m := 4) (n := 4)
      (pa4 (pa8 1 16 4 4 _ _) (pa8 4 4 16 1 _ _))
      (pa6 4)
    intro i k
    unfold pb2
    rw [ph0 16 4]
    calc pb1 16 (fun p => pb1 4 (fun q => _))
        = pb1 16 (fun p => if p == k.val * 4 + k.val then (if i.val == k.val then .z1 else .z0) else .z0) := by
          apply pa3; intro p hp
          calc pb1 4 (fun q => _)
              = pb1 4 (fun q => if q == i.val then
                  (if p == k.val * 4 + k.val then (if i.val == k.val then .z1 else .z0) else .z0) else .z0) := by
                apply pa3; intro q hq
                unfold pb9 pd1 pn7 pm0
                have h1 : p * 4 + q < 16 * 4 := by omega
                have h3 : (p * 4 + q) / 4 = p := by omega
                have h4 : (p * 4 + q) % 4 = q := by omega
                have h5 : (p * 4 + q) / 16 = p / 4 := by omega
                have h6 : (p * 4 + q) % 16 = p % 4 * 4 + q := by omega
                have h7 : p % 4 * 4 + q < 16 := by omega
                have h8 : (p % 4 * 4 + q) / 4 = p % 4 := by omega
                have h9 : (p % 4 * 4 + q) % 4 = q := by omega
                rw [h3, h4, h5, h6, h8, h9, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]
                simp only [Nat.one_mul, Nat.mul_one, Nat.div_one, Nat.mod_one, i.isLt, k.isLt, h1, h7, hp, beq_self_eq_true, and_self, ↓reduceIte, show p / 4 < 4 by omega]
                by_cases hqi : q = i.val
                . subst hqi
                  simp only [beq_self_eq_true, ↓reduceIte]
                  by_cases hp1 : p / 4 = p % 4
                  . by_cases hp2 : p / 4 = k.val
                    . have hpeq : p = k.val * 4 + k.val := by omega
                      have hpm : p % 4 = k.val := by omega
                      rw [hp1, hpm, hpeq]
                      simp only [beq_self_eq_true, ↓reduceIte]
                      by_cases hik : i.val = k.val
                      . rw [hik]; simp only [beq_self_eq_true, ↓reduceIte]; rfl
                      . simp only [beq_false_of_ne hik, beq_false_of_ne (Ne.symm hik), Bool.false_eq_true, ↓reduceIte]; rfl
                    . have hpne : p ≠ k.val * 4 + k.val := by omega
                      simp [beq_false_of_ne hp2, beq_false_of_ne hpne, pc5, pc6]
                  . have hpne : p ≠ k.val * 4 + k.val := by omega
                    simp [beq_false_of_ne hp1, beq_false_of_ne hpne, pc5]
                . simp [beq_false_of_ne hqi, beq_false_of_ne (Ne.symm hqi), pc6, pc5]
            _ = _ := pe5 4 i.val i.isLt _
      _ = if i.val == k.val then .z1 else .z0 := pe5 16 (k.val * 4 + k.val) (by omega) _
      _ = pd1 4 i.val k.val := by unfold pd1; simp [i.isLt])
  zag := pb5 (by
    dsimp [pa5, pb8, pg3, pm7]
    rw [pa7 (pa4 (pa8 4 4 1 16 _ _)
          (pa4 (pa6 64) (pa4 (pa8 16 1 4 4 _ _) (pa6 4))))]
    rw [pa7 (pa4 (pa8 16 1 4 4 _ _) (pa6 4))]
    rw [pb7 (pa8 16 1 4 4 _ _)]
    apply pb6 (m := 4) (n := 4)
      (pa4 (pa8 4 4 1 16 _ _) (pa8 16 1 4 4 _ _))
      (pa6 4)
    intro i k
    unfold pb2
    rw [ph0 4 16]
    calc pb1 4 (fun a => pb1 16 (fun p => _))
        = pb1 4 (fun a => if a == i.val then (if i.val == k.val then .z1 else .z0) else .z0) := by
          apply pa3; intro a ha
          by_cases hai : a = i.val
          . subst hai
            simp only [beq_self_eq_true, ↓reduceIte]
            calc pb1 16 (fun p => _)
                = pb1 16 (fun p => if p == k.val * 4 + k.val then (if i.val == k.val then .z1 else .z0) else .z0) := by
                  apply pa3; intro p hp
                  unfold pb9 pd1 pn7 pm0
                  have h1 : i.val * 16 + p < 4 * 16 := by omega
                  have h3 : (i.val * 16 + p) / 16 = i.val := by omega
                  have h4 : (i.val * 16 + p) % 16 = p := by omega
                  have h5 : (i.val * 16 + p) / 4 = i.val * 4 + p / 4 := by omega
                  have h6 : (i.val * 16 + p) % 4 = p % 4 := by omega
                  have h7 : i.val * 4 + p / 4 < 16 := by omega
                  have h8 : (i.val * 4 + p / 4) / 4 = i.val := by omega
                  have h9 : (i.val * 4 + p / 4) % 4 = p / 4 := by omega
                  rw [h3, h4, h5, h6, h8, h9, Nat.div_eq_of_lt k.isLt, Nat.mod_eq_of_lt k.isLt]
                  simp only [Nat.one_mul, Nat.mul_one, Nat.div_one, Nat.mod_one, i.isLt, k.isLt, h1, h7, hp, beq_self_eq_true, and_self, ↓reduceIte, show p % 4 < 4 by omega, pg4]
                  by_cases hp1 : p / 4 = p % 4
                  . by_cases hp2 : p % 4 = k.val
                    . have hpeq : p = k.val * 4 + k.val := by omega
                      have hpd : p / 4 = k.val := by omega
                      rw [hp1, hp2, hpeq]
                      simp only [and_self, true_and, beq_self_eq_true, ↓reduceIte, pg4, pk3]
                    . have hpne : p ≠ k.val * 4 + k.val := by omega
                      simp [beq_false_of_ne hp2, beq_false_of_ne hpne, pc6]
                  . have hpne : p ≠ k.val * 4 + k.val := by omega
                    simp [beq_false_of_ne hp1, beq_false_of_ne hpne, pc5]
              _ = _ := pe5 16 (k.val * 4 + k.val) (by omega) _
          . simp only [beq_false_of_ne hai, Bool.false_eq_true, ↓reduceIte]
            apply pd5; intro p hp
            unfold pb9 pd1 pn7 pm0
            have h1 : a * 16 + p < 4 * 16 := by omega
            have h3 : (a * 16 + p) / 16 = a := by omega
            rw [h3]
            simp only [Nat.mul_one, Nat.div_one, i.isLt, h1, beq_false_of_ne (Ne.symm hai), Bool.false_eq_true, and_false, ↓reduceIte, ite_self, pc5]
      _ = if i.val == k.val then .z1 else .z0 := pe5 4 i.val i.isLt _
      _ = pd1 4 i.val k.val := by unfold pd1; simp [i.isLt])
  retract_coev := pb5 (by
    apply pb6 (m := 1) (n := 1)
      (pa4 pk5 pj7)
      (pa6 1)
    intro i k; revert i k; decide)
private def pe1 : Nat -> F3
  | 3 => .z2
  | _ => .z1
private def pe8 (a b c d : Nat) : F3 :=
  pa9 (pe1 b)
    (pb1 4 (fun k => pa9 (pa2 b c k) (pa2 k a d)))
private def pf2 : Mat :=
  fun i j => if i < 16 /\ j < 16 then pe8 (i / 4) (i % 4) (j / 4) (j % 4) else .z0
private def po6 : Mat :=
  fun i j => pf2 j i
private theorem pi1 : pd3 16 16 pf2 := by
  intro i j h; unfold pf2
  rcases h with hi | hj
  . simp [Nat.not_lt.mpr hi]
  . simp [Nat.not_lt.mpr hj]
private theorem pj1 : pd3 16 16 po6 := by
  intro i j h; unfold po6 pf2
  rcases h with hi | hj
  . simp [Nat.not_lt.mpr hi]
  . simp [Nat.not_lt.mpr hj]
private theorem py9 (b1 b2 b : Fin 4) :
    pa9 (pe1 b.val) (pa2 b1.val b2.val b.val) =
    pa9 (pa9 (pe1 b1.val) (pe1 b2.val)) (pa2 b2.val b1.val b.val) := by
  revert b1 b2 b; decide
private theorem pB0 (x y z w : F3) :
    pa9 x (pa9 y (pa9 z w)) = pa9 (pa9 x z) (pa9 w y) := by
  cases x <;> cases y <;> cases z <;> cases w <;> rfl
private theorem pA9 (a b c d e f : F3) :
    pa9 a (pa9 (pa9 b c) (pa9 d (pa9 e f))) =
    pa9 a (pa9 d (pa9 (pa9 b f) (pa9 e c))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
private theorem ps0 (a1 b1 a2 b2 c d : Fin 4) :
    pb1 4 (fun a => pb1 4 (fun b =>
      pa9 (pa9 (pa2 a1.val a2.val a) (pa2 b1.val b2.val b))
        (pe8 a b c.val d.val))) =
    pb1 4 (fun k =>
      pa9 (pe8 a1.val b1.val c.val k) (pe8 a2.val b2.val k d.val)) := by
  unfold pe8
  have hL :
      pb1 4 (fun a => pb1 4 (fun b =>
        pa9 (pa9 (pa2 a1.val a2.val a) (pa2 b1.val b2.val b))
          (pa9 (pe1 b) (pb1 4 (fun m => pa9 (pa2 b c.val m) (pa2 m a d.val)))))) =
      pa9 (pa9 (pe1 b1.val) (pe1 b2.val))
        (pb1 4 (fun b => pb1 4 (fun m =>
          pa9 (pa9 (pa2 b2.val b1.val b) (pa2 b c.val m))
            (pb1 4 (fun a => pa9 (pa2 m a d.val) (pa2 a1.val a2.val a)))))) := by
    rw [<- pc2, pf1 4 4]
    apply pa3; intro b hb
    rw [<- pc2]
    calc pb1 4 (fun a =>
          pa9 (pa9 (pa2 a1.val a2.val a) (pa2 b1.val b2.val b))
            (pa9 (pe1 b) (pb1 4 (fun m => pa9 (pa2 b c.val m) (pa2 m a d.val)))))
        = pb1 4 (fun a => pb1 4 (fun m =>
            pa9 (pa9 (pe1 b1.val) (pe1 b2.val))
              (pa9 (pa9 (pa2 b2.val b1.val b) (pa2 b c.val m))
                (pa9 (pa2 m a d.val) (pa2 a1.val a2.val a))))) := by
          apply pa3; intro a _
          rw [<- pc2, <- pc2]
          apply pa3; intro m _
          have ht := py9 b1 b2 ⟨b, hb⟩
          rw [<- pc0, pc0 (pa2 a1.val a2.val a), pi5 (pa2 b1.val b2.val b) (pe1 b), ht]
          rw [pi5 (pa2 a1.val a2.val a) _, pc0, pc0]
          congr 1
          exact pB0 _ _ _ _
      _ = pb1 4 (fun m => pa9 (pa9 (pe1 b1.val) (pe1 b2.val))
            (pa9 (pa9 (pa2 b2.val b1.val b) (pa2 b c.val m))
              (pb1 4 (fun a => pa9 (pa2 m a d.val) (pa2 a1.val a2.val a))))) := by
          rw [pf1]
          apply pa3; intro m _
          rw [pc2, pc2]
  rw [hL]
  have hR :
      pb1 4 (fun k =>
        pa9 (pa9 (pe1 b1.val) (pb1 4 (fun p => pa9 (pa2 b1.val c.val p) (pa2 p a1.val k))))
          (pa9 (pe1 b2.val) (pb1 4 (fun q => pa9 (pa2 b2.val k q) (pa2 q a2.val d.val))))) =
      pa9 (pa9 (pe1 b1.val) (pe1 b2.val))
        (pb1 4 (fun p => pb1 4 (fun q =>
          pa9 (pa9 (pa2 b1.val c.val p) (pa2 q a2.val d.val))
            (pb1 4 (fun k => pa9 (pa2 b2.val k q) (pa2 p a1.val k)))))) := by
    rw [<- pc2]
    calc pb1 4 (fun k => _)
        = pb1 4 (fun k => pb1 4 (fun p => pb1 4 (fun q =>
            pa9 (pa9 (pe1 b1.val) (pe1 b2.val))
              (pa9 (pa9 (pa2 b1.val c.val p) (pa2 q a2.val d.val))
                (pa9 (pa2 b2.val k q) (pa2 p a1.val k)))))) := by
          apply pa3; intro k _
          rw [<- pc2, <- pc2, <- pd7]
          apply pa3; intro p _
          rw [<- pc2]
          apply pa3; intro q _
          rw [pc0 (pe1 b1.val) (pe1 b2.val), pc0 (pe1 b1.val)]
          exact pA9 _ _ _ _ _ _
      _ = pb1 4 (fun p => pa9 (pa9 (pe1 b1.val) (pe1 b2.val))
            (pb1 4 (fun q =>
              pa9 (pa9 (pa2 b1.val c.val p) (pa2 q a2.val d.val))
                (pb1 4 (fun k => pa9 (pa2 b2.val k q) (pa2 p a1.val k)))))) := by
          rw [pf1 4 4]
          apply pa3; intro p _
          rw [pf1 4 4, <- pc2]
          apply pa3; intro q _
          rw [pc2, pc2]
  rw [hR]
  congr 1
  have hL2 :
      pb1 4 (fun b => pb1 4 (fun m =>
        pa9 (pa9 (pa2 b2.val b1.val b) (pa2 b c.val m))
          (pb1 4 (fun a => pa9 (pa2 m a d.val) (pa2 a1.val a2.val a))))) =
      pb1 4 (fun m => pb1 4 (fun q =>
        pa9 (pa9 (pb1 4 (fun p => pa9 (pa2 b1.val c.val p) (pa2 b2.val p m)))
          (pa2 m a1.val q)) (pa2 q a2.val d.val))) := by
    rw [pf1 4 4]
    apply pa3; intro m hm
    rw [pd7]
    have h1 := pl5 b2 b1 c ⟨m, hm⟩
    have h2 := (pl5 ⟨m, hm⟩ a1 a2 d).symm
    rw [h1, h2, <- pc2]
    apply pa3; intro q _
    rw [<- pc0]
    congr 1
    rw [pa3 (fun p _ => pi5 _ _)]
  have hR2 :
      pb1 4 (fun p => pb1 4 (fun q =>
        pa9 (pa9 (pa2 b1.val c.val p) (pa2 q a2.val d.val))
          (pb1 4 (fun k => pa9 (pa2 b2.val k q) (pa2 p a1.val k))))) =
      pb1 4 (fun m => pb1 4 (fun q =>
        pa9 (pa9 (pb1 4 (fun p => pa9 (pa2 b1.val c.val p) (pa2 b2.val p m)))
          (pa2 m a1.val q)) (pa2 q a2.val d.val))) := by
    calc pb1 4 (fun p => pb1 4 (fun q =>
          pa9 (pa9 (pa2 b1.val c.val p) (pa2 q a2.val d.val))
            (pb1 4 (fun k => pa9 (pa2 b2.val k q) (pa2 p a1.val k)))))
        = pb1 4 (fun p => pb1 4 (fun q => pb1 4 (fun m =>
            pa9 (pa9 (pa9 (pa2 b1.val c.val p) (pa2 b2.val p m))
              (pa2 m a1.val q)) (pa2 q a2.val d.val)))) := by
          apply pa3; intro p hp
          apply pa3; intro q hq
          rw [(pl5 b2 ⟨p, hp⟩ a1 ⟨q, hq⟩).symm, <- pc2]
          apply pa3; intro m _
          rw [pc0, <- pc0 (pa2 q a2.val d.val), pi5 (pa2 q a2.val d.val) (pa2 b2.val p m), pc0, pi5 (pa2 q a2.val d.val) (pa2 m a1.val q), <- pc0, <- pc0]
      _ = pb1 4 (fun p => pb1 4 (fun m => pb1 4 (fun q =>
            pa9 (pa9 (pa9 (pa2 b1.val c.val p) (pa2 b2.val p m))
              (pa2 m a1.val q)) (pa2 q a2.val d.val)))) := by
          apply pa3; intro p _; exact pf1 4 4 _
      _ = pb1 4 (fun m => pb1 4 (fun q =>
            pa9 (pa9 (pb1 4 (fun p => pa9 (pa2 b1.val c.val p) (pa2 b2.val p m)))
              (pa2 m a1.val q)) (pa2 q a2.val d.val))) := by
          rw [pf1 4 4]
          apply pa3; intro m _
          rw [pf1 4 4]
          apply pa3; intro q _
          rw [pd7, pd7]
  rw [hL2, hR2]
private def pi2 :
    (pa5 pb3).Hom (algTensorData (pa5 pb3) pd0 pd0).obj
      (endAlgData (pa5 pb3) pj9).obj :=
  ⟨pf2, pi1, fun g => by
    apply pb6 (m := 16) (n := 16)
      (pa4 (pa8 4 4 4 4 _ _) pi1)
      (pa4 pi1 (pa8 4 4 4 4 _ _))
    intro i j; rcases g with ⟨g1, g2⟩; revert g1 g2 i j; decide⟩
private theorem pt6 {G : FinGroup} {X Y Z : (pa5 G).Obj}
    (f : (pa5 G).Hom X Y) (g : (pa5 G).Hom Y Z) :
    ((pa5 G).comp f g).mat = pb2 Y.dim f.mat g.mat := rfl
private theorem pu2 {G : FinGroup} {X1 Y1 X2 Y2 : (pa5 G).Obj}
    (f : (pa5 G).Hom X1 Y1) (g : (pa5 G).Hom X2 Y2) :
    ((pa5 G).tensorHom f g).mat = pb9 X1.dim Y1.dim X2.dim Y2.dim f.mat g.mat := rfl
private theorem pt2 :
    (pa5 pb3).comp (algTensorData (pa5 pb3) pd0 pd0).mul pi2 =
    (pa5 pb3).comp ((pa5 pb3).tensorHom pi2 pi2)
      (endAlgData (pa5 pb3) pj9).mul := by
  apply pb5
  have h16a : (algTensorData (pa5 pb3) pd0 pd0).obj.dim = 16 := rfl
  have h16e : (endAlgData (pa5 pb3) pj9).obj.dim = 16 := rfl
  have h256 : ((pa5 pb3).tensorObj (endAlgData (pa5 pb3) pj9).obj
      (endAlgData (pa5 pb3) pj9).obj).dim = 256 := rfl
  have hL_bnd : pd3 256 16
      ((pa5 pb3).comp (algTensorData (pa5 pb3) pd0 pd0).mul pi2).mat :=
    ((pa5 pb3).comp (algTensorData (pa5 pb3) pd0 pd0).mul pi2).bounded
  have hR_bnd : pd3 256 16
      ((pa5 pb3).comp ((pa5 pb3).tensorHom pi2 pi2)
        (endAlgData (pa5 pb3) pj9).mul).mat :=
    ((pa5 pb3).comp ((pa5 pb3).tensorHom pi2 pi2)
      (endAlgData (pa5 pb3) pj9).mul).bounded
  apply pb6 (m := 256) (n := 16) hL_bnd hR_bnd
  intro i j
  let a1 : Fin 4 := ⟨i.val / 16 / 4, by omega⟩
  let b1 : Fin 4 := ⟨i.val / 16 % 4, by omega⟩
  let a2 : Fin 4 := ⟨i.val % 16 / 4, by omega⟩
  let b2 : Fin 4 := ⟨i.val % 16 % 4, by omega⟩
  let c : Fin 4 := ⟨j.val / 4, by omega⟩
  let d : Fin 4 := ⟨j.val % 4, by omega⟩
  have hieq : i.val = (a1.val * 4 + b1.val) * 16 + (a2.val * 4 + b2.val) := by
    dsimp only [a1, b1, a2, b2]; omega
  have hjeq : j.val = c.val * 4 + d.val := by dsimp only [c, d]; omega
  have hL_eq : ((pa5 pb3).comp (algTensorData (pa5 pb3) pd0 pd0).mul pi2).mat i.val j.val =
      pb2 16 (algTensorData (pa5 pb3) pd0 pd0).mul.mat pf2
        ((a1.val * 4 + b1.val) * 16 + (a2.val * 4 + b2.val)) (c.val * 4 + d.val) := by
    rw [<- hieq, <- hjeq, pt6, h16a]; rfl
  have hR_eq : ((pa5 pb3).comp ((pa5 pb3).tensorHom pi2 pi2)
        (endAlgData (pa5 pb3) pj9).mul).mat i.val j.val =
      pb2 256 (pb9 16 16 16 16 pf2 pf2)
        (endAlgData (pa5 pb3) pj9).mul.mat
        ((a1.val * 4 + b1.val) * 16 + (a2.val * 4 + b2.val)) (c.val * 4 + d.val) := by
    rw [<- hieq, <- hjeq, pt6, pu2, h256, h16a, h16e]; rfl
  rw [hL_eq, hR_eq]
  have hL :
      pb2 16 (algTensorData (pa5 pb3) pd0 pd0).mul.mat pf2
        ((a1.val * 4 + b1.val) * 16 + (a2.val * 4 + b2.val)) (c.val * 4 + d.val) =
      pb1 4 (fun a => pb1 4 (fun b =>
        pa9 (pa9 (pa2 a1.val a2.val a) (pa2 b1.val b2.val b))
          (pe8 a b c.val d.val))) := by
    unfold pb2
    rw [show (16 : Nat) = 4 * 4 from rfl, ph0 4 4]
    apply pa3; intro a ha
    apply pa3; intro b hb
    have he := pn1 pd0 pd0 a1.isLt b1.isLt a2.isLt b2.isLt ha hb
    rw [show (algTensorData (pa5 pb3) pd0 pd0).mul.mat
        ((a1.val * 4 + b1.val) * 16 + (a2.val * 4 + b2.val)) (a * 4 + b) =
      pa9 (pj6 (a1.val * 4 + a2.val) a) (pj6 (b1.val * 4 + b2.val) b) from he]
    have hab : a * 4 + b < 16 := by omega
    have hcd : c.val * 4 + d.val < 16 := by omega
    have ha12 : a1.val * 4 + a2.val < 16 := by omega
    have hb12 : b1.val * 4 + b2.val < 16 := by omega
    unfold pj6 pf2
    simp only [ha12, hb12, hab, hcd, ha, hb, and_self, ↓reduceIte, show (a1.val * 4 + a2.val) / 4 = a1.val by omega, show (a1.val * 4 + a2.val) % 4 = a2.val by omega, show (b1.val * 4 + b2.val) / 4 = b1.val by omega,
      show (b1.val * 4 + b2.val) % 4 = b2.val by omega, show (a * 4 + b) / 4 = a by omega, show (a * 4 + b) % 4 = b by omega, show (c.val * 4 + d.val) / 4 = c.val by omega, show (c.val * 4 + d.val) % 4 = d.val by omega]
  have hR :
      pb2 256 (pb9 16 16 16 16 pf2 pf2)
        (endAlgData (pa5 pb3) pj9).mul.mat
        ((a1.val * 4 + b1.val) * 16 + (a2.val * 4 + b2.val)) (c.val * 4 + d.val) =
      pb1 4 (fun k =>
        pa9 (pe8 a1.val b1.val c.val k) (pe8 a2.val b2.val k d.val)) := by
    unfold pb2
    rw [show (256 : Nat) = 16 * 16 from rfl, ph0 16 16]
    rw [show (16 : Nat) = 4 * 4 from rfl, ph0 4 4]
    have houter : ∀ c1, c1 < 4 →
        pb1 4 (fun d1 => pb1 (4 * 4) (fun q =>
          pa9 (pb9 16 16 16 16 pf2 pf2
              ((a1.val * 4 + b1.val) * 16 + (a2.val * 4 + b2.val)) ((c1 * 4 + d1) * 16 + q))
            ((endAlgData (pa5 pb3) pj9).mul.mat ((c1 * 4 + d1) * 16 + q) (c.val * 4 + d.val)))) =
        if c1 == c.val then
          pb1 4 (fun k => pa9 (pe8 a1.val b1.val c.val k) (pe8 a2.val b2.val k d.val))
        else .z0 := by
      intro c1 hc1
      by_cases hc1c : c1 = c.val
      . subst hc1c
        simp only [beq_self_eq_true, ↓reduceIte]
        apply pa3; intro k hk
        rw [ph0 4 4]
        calc pb1 4 (fun c2 => pb1 4 (fun d2 => _))
            = pb1 4 (fun c2 => if c2 == k then
                pa9 (pe8 a1.val b1.val c.val k) (pe8 a2.val b2.val k d.val)
              else .z0) := by
              apply pa3; intro c2 hc2
              calc pb1 4 (fun d2 => _)
                  = pb1 4 (fun d2 => if d2 == d.val then
                      (if c2 == k then pa9 (pe8 a1.val b1.val c.val k) (pe8 a2.val b2.val k d.val) else .z0)
                    else .z0) := by
                    apply pa3; intro d2 hd2
                    have he := pk7 pj9 c.isLt hk hc2 hd2 c.isLt d.isLt
                    rw [show (endAlgData (pa5 pb3) pj9).mul.mat
                        ((c.val * 4 + k) * 16 + (c2 * 4 + d2)) (c.val * 4 + d.val) =
                      (if c.val == c.val /\ d2 == d.val then pm0 (k * 4 + c2) 0 else .z0) from he]
                    by_cases hd2d : d2 = d.val
                    . subst hd2d
                      unfold pm0 pb9 pf2
                      have h1 : (a1.val * 4 + b1.val) * 16 + (a2.val * 4 + b2.val) < 16 * 16 := by omega
                      have h2 : (c.val * 4 + k) * 16 + (c2 * 4 + d.val) < 16 * 16 := by omega
                      have h3 : k * 4 + c2 < 16 := by omega
                      have h4 : a1.val * 4 + b1.val < 16 := by omega
                      have h5 : a2.val * 4 + b2.val < 16 := by omega
                      have h6 : c.val * 4 + k < 16 := by omega
                      have h7 : c2 * 4 + d.val < 16 := by omega
                      simp only [beq_self_eq_true, ↓reduceIte, h1, h2, h3, h4, h5, h6, h7, and_self, show (k * 4 + c2) / 4 = k by omega, show (k * 4 + c2) % 4 = c2 by omega,
                        show ((a1.val * 4 + b1.val) * 16 + (a2.val * 4 + b2.val)) / 16 = a1.val * 4 + b1.val by omega, show ((a1.val * 4 + b1.val) * 16 + (a2.val * 4 + b2.val)) % 16 = a2.val * 4 + b2.val by omega,
                        show ((c.val * 4 + k) * 16 + (c2 * 4 + d.val)) / 16 = c.val * 4 + k by omega, show ((c.val * 4 + k) * 16 + (c2 * 4 + d.val)) % 16 = c2 * 4 + d.val by omega,
                        show (a1.val * 4 + b1.val) / 4 = a1.val by omega, show (a1.val * 4 + b1.val) % 4 = b1.val by omega, show (a2.val * 4 + b2.val) / 4 = a2.val by omega, show (a2.val * 4 + b2.val) % 4 = b2.val by omega,
                        show (c.val * 4 + k) / 4 = c.val by omega, show (c.val * 4 + k) % 4 = k by omega, show (c2 * 4 + d.val) / 4 = c2 by omega, show (c2 * 4 + d.val) % 4 = d.val by omega]
                      by_cases hc2k : c2 = k
                      . subst hc2k; simp [pk3]
                      . simp [beq_false_of_ne hc2k, beq_false_of_ne (Ne.symm hc2k), pc6]
                    . simp [beq_false_of_ne hd2d, pc6]
                _ = _ := pe5 4 d.val d.isLt _
          _ = _ := pe5 4 k hk _
      . simp only [beq_false_of_ne hc1c, Bool.false_eq_true, ↓reduceIte]
        apply pd5; intro d1 hd1
        rw [ph0 4 4]
        apply pd5; intro c2 hc2
        apply pd5; intro d2 hd2
        have he := pk7 pj9 hc1 hd1 hc2 hd2 c.isLt d.isLt
        rw [show (endAlgData (pa5 pb3) pj9).mul.mat
            ((c1 * 4 + d1) * 16 + (c2 * 4 + d2)) (c.val * 4 + d.val) =
          (if c1 == c.val /\ d2 == d.val then pm0 (d1 * 4 + c2) 0 else .z0) from he]
        simp [beq_false_of_ne hc1c, pc6]
    rw [pa3 houter, pe5 4 c.val c.isLt _]
  rw [hL, hR]
  exact ps0 a1 b1 a2 b2 c d
private def pu7 :
    AlgIso (pa5 pb3) (algTensorData (pa5 pb3) pd0 pd0)
      (endAlgData (pa5 pb3) pj9) where
  hom := pi2
  inv := ⟨po6, pj1, fun g => by
    apply pb6 (m := 16) (n := 16)
      (pa4 (pa8 4 4 4 4 _ _) pj1)
      (pa4 pj1 (pa8 4 4 4 4 _ _))
    intro i j; rcases g with ⟨g1, g2⟩; revert g1 g2 i j; decide⟩
  hom_inv := pb5 (by
    apply pb6 (m := 16) (n := 16)
      (pa4 pi1 pj1)
      (pa6 16)
    intro i j; revert i j; decide)
  inv_hom := pb5 (by
    apply pb6 (m := 16) (n := 16)
      (pa4 pj1 pi1)
      (pa6 16)
    intro i j; revert i j; decide)
  map_unit := pb5 (by
    apply pb6 (m := 1) (n := 16)
      (pa4 (pa4 (pa6 1) (pa8 1 4 1 4 _ _)) pi1)
      pk5
    intro i j; revert i j; decide)
  map_mul := pt2
private def pi9 : AzumayaObj (pa5 pb3) where
  alg := pd0
  invAlg := pd0
  alg_isAlg := pu8
  inv_isAlg := pu8
  left_inv := pl4 ⟨pj9, ⟨pu7⟩⟩
  right_inv := pl4 ⟨pj9, ⟨pu7⟩⟩
/-! ### Splitting of pd0 in Rep_{F3}(D8) via the 2D Faithful Representation -/
private def pB6 (g : pt8.Carrier) : Mat :=
  fun i j =>
    if i < 2 /\ j < 2 then
      match g.1.val, g.2, i, j with
      | 0, false, 0, 0 => .z1 | 0, false, 1, 1 => .z1
      | 1, false, 0, 1 => .z2 | 1, false, 1, 0 => .z1
      | 2, false, 0, 0 => .z2 | 2, false, 1, 1 => .z2
      | 3, false, 0, 1 => .z1 | 3, false, 1, 0 => .z2
      | 0, true, 0, 0 => .z1  | 0, true, 1, 1 => .z2
      | 1, true, 0, 1 => .z1  | 1, true, 1, 0 => .z1
      | 2, true, 0, 0 => .z2  | 2, true, 1, 1 => .z1
      | 3, true, 0, 1 => .z2  | 3, true, 1, 0 => .z2
      | _, _, _, _ => .z0
    else .z0
private theorem pn4 (g : pt8.Carrier) : pd3 2 2 (pB6 g) := by
  intro i j h; unfold pB6
  rcases h with hi | hj
  . simp [Nat.not_lt.mpr hi]
  . simp [Nat.not_lt.mpr hj]
private def pB7 : RepObj pt8 where
  dim := 2
  pos := by decide
  act := pB6
  act_bounded := pn4
  act_one := by
    apply pb6 (pn4 pt8.one) (pa6 2)
    intro i j; revert i j; decide
  act_mul := fun g h => by
    apply pb6 (pn4 _) (pa4 (pn4 g) (pn4 h))
    intro i j; rcases g with ⟨g1, g2⟩; rcases h with ⟨h1, h2⟩
    dsimp only [pt8]; revert g1 g2 h1 h2 i j; decide
private def pA2 : Mat :=
  fun i k => if i < 4 /\ k == 0 /\ (i / 2 == i % 2) then .z1 else .z0
private def py4 : Mat :=
  fun i k => if i == 0 /\ k < 4 /\ (k / 2 == k % 2) then .z1 else .z0
private theorem ph3 : pd3 4 1 pA2 := by
  intro i k h; unfold pA2
  rcases h with hi | hk
  . simp [Nat.not_lt.mpr hi]
  . simp [beq_false_of_ne (show k ≠ 0 by omega)]
private theorem pi7 : pd3 1 4 py4 := by
  intro i k h; unfold py4
  rcases h with hi | hk
  . simp [beq_false_of_ne (show i ≠ 0 by omega)]
  . simp [Nat.not_lt.mpr hk]
private def px1 : DualizableObj (pa5 pt8) where
  obj := pB7
  dual := pB7
  ev := ⟨pA2, ph3, fun g => by
    apply pb6 (m := 4) (n := 1)
      (pa4 (pa8 2 2 2 2 _ _) ph3)
      (pa4 ph3 (pa6 1))
    intro i k; rcases g with ⟨g1, g2⟩; revert g1 g2 i k; decide⟩
  coev := ⟨py4, pi7, fun g => by
    apply pb6 (m := 1) (n := 4)
      (pa4 (pa6 1) pi7)
      (pa4 pi7 (pa8 2 2 2 2 _ _))
    intro i k; rcases g with ⟨g1, g2⟩; revert g1 g2 i k; decide⟩
  retract := ⟨pc8 .z2 pA2, pg5 .z2 ph3, fun g => by
    apply pb6 (m := 4) (n := 1)
      (pa4 (pa8 2 2 2 2 _ _) (pg5 .z2 ph3))
      (pa4 (pg5 .z2 ph3) (pa6 1))
    intro i k; rcases g with ⟨g1, g2⟩; revert g1 g2 i k; decide⟩
  zig := pb5 (by
    apply pb6 (m := 2) (n := 2)
      (pa4 (pa6 2) (pa4 (pa8 1 4 2 2 _ _)
        (pa4 (pa6 8) (pa4 (pa8 2 2 4 1 _ _) (pa6 2)))))
      (pa6 2)
    intro i k; revert i k; decide)
  zag := pb5 (by
    apply pb6 (m := 2) (n := 2)
      (pa4 (pa6 2) (pa4 (pa8 2 2 1 4 _ _)
        (pa4 (pa6 8) (pa4 (pa8 4 1 2 2 _ _) (pa6 2)))))
      (pa6 2)
    intro i k; revert i k; decide)
  retract_coev := pb5 (by
    apply pb6 (m := 1) (n := 1)
      (pa4 pi7 (pg5 .z2 ph3))
      (pa6 1)
    intro i k; revert i k; decide)
private def pl9 : Mat :=
  fun a j =>
    if a < 4 /\ j < 4 then
      match a, j with
      | 0, 0 => .z1 | 0, 3 => .z1
      | 1, 0 => .z1 | 1, 3 => .z2
      | 2, 1 => .z1 | 2, 2 => .z1
      | 3, 1 => .z2 | 3, 2 => .z1
      | _, _ => .z0
    else .z0
private def pl7 : Mat :=
  fun j a => pa9 .z2 (pl9 a j)
private theorem pe0 : pd3 4 4 pl9 := by
  intro a j h; unfold pl9
  rcases h with ha | hj
  . simp [Nat.not_lt.mpr ha]
  . simp [Nat.not_lt.mpr hj]
private theorem pf4 : pd3 4 4 pl7 := by
  intro j a h; unfold pl7
  rw [pe0 a j (Or.symm h), pc6]
private def pz0 :
    AlgIso (pa5 pt8)
      (mapAlgData (pf6 py8 py6 py7) pd0)
      (endAlgData (pa5 pt8) px1) where
  hom := ⟨pl9, pe0, fun g => by
    apply pb6 (m := 4) (n := 4)
      (pa4 (ph6 (py8 g)) pe0)
      (pa4 pe0 (pa8 2 2 2 2 _ _))
    intro i j; rcases g with ⟨g1, g2⟩; revert g1 g2 i j; decide⟩
  inv := ⟨pl7, pf4, fun g => by
    apply pb6 (m := 4) (n := 4)
      (pa4 (pa8 2 2 2 2 _ _) pf4)
      (pa4 pf4 (ph6 (py8 g)))
    intro i j; rcases g with ⟨g1, g2⟩; revert g1 g2 i j; decide⟩
  hom_inv := pb5 (by
    apply pb6 (m := 4) (n := 4)
      (pa4 pe0 pf4)
      (pa6 4)
    intro i j; revert i j; decide)
  inv_hom := pb5 (by
    apply pb6 (m := 4) (n := 4)
      (pa4 pf4 pe0)
      (pa6 4)
    intro i j; revert i j; decide)
  map_unit := pb5 (by
    apply pb6 (m := 1) (n := 4)
      (pa4 (pa4 (pa6 1) pg9) pe0)
      pi7
    intro i j; revert i j; decide)
  map_mul := pb5 (by
    apply pb6 (m := 16) (n := 4)
      (pa4 (pa4 (pa6 16) pe6) pe0)
      (pa4 (pa8 4 4 4 4 _ _) (endAlgData (pa5 pt8) px1).mul.bounded)
    intro i j; revert i j; decide)
private theorem pw1 :
    SplitsIn (pa5 pt8) (mapAlgData (pf6 py8 py6 py7) pd0) :=
  ⟨px1, ⟨pz0⟩⟩
/-! ### Section 4B-2: Non-triviality of pd0 in Pic(Rep_{F3}(V4)) -/
private def ps7 (n p q : Nat) : Mat :=
  fun r c => if r < n /\ c < n /\ r == p /\ c == q then .z1 else .z0
private theorem pz1 (n p q : Nat) : pd3 n n (ps7 n p q) := by
  intro r c h; unfold ps7
  rcases h with hr | hc
  . simp [Nat.not_lt.mpr hr]
  . simp [Nat.not_lt.mpr hc]
private theorem pp6 {n p q r c : Nat} (M : Mat)
    (hp : p < n) (_hr : r < n) (hc : c < n) :
    pb2 n M (ps7 n p q) r c = if c == q then M r p else .z0 := by
  unfold pb2 ps7
  calc pb1 n (fun k => pa9 (M r k) (if k < n /\ c < n /\ k == p /\ c == q then .z1 else .z0))
      = pb1 n (fun k => if k == p then (if c == q then M r p else .z0) else .z0) := by
        apply pa3; intro k hk
        by_cases hkp : k = p
        . subst hkp; simp only [hk, hc, beq_self_eq_true, true_and, ↓reduceIte]
          by_cases hcq : c = q
          . subst hcq; simp [pk3]
          . simp [beq_false_of_ne hcq, pc6]
        . simp [beq_false_of_ne hkp, pc6]
    _ = if c == q then M r p else .z0 := pe5 n p hp _
private theorem pq4 {n p q r c : Nat} (M : Mat)
    (hq : q < n) (hr : r < n) (_hc : c < n) :
    pb2 n (ps7 n p q) M r c = if r == p then M q c else .z0 := by
  unfold pb2 ps7
  calc pb1 n (fun k => pa9 (if r < n /\ k < n /\ r == p /\ k == q then .z1 else .z0) (M k c))
      = pb1 n (fun k => if k == q then (if r == p then M q c else .z0) else .z0) := by
        apply pa3; intro k hk
        by_cases hkq : k = q
        . subst hkq; simp only [hr, hk, beq_self_eq_true, true_and, and_true, ↓reduceIte]
          by_cases hrp : r = p
          . subst hrp; simp [pg4]
          . simp [beq_false_of_ne hrp, pc5]
        . simp [beq_false_of_ne hkq, pc5]
    _ = if r == p then M q c else .z0 := pe5 n q hq _
private theorem pw7 (n : Nat) (hn : 0 < n) (M : Mat) (hM : pd3 n n M)
    (hcomm : ∀ p q, p < n -> q < n -> pb2 n M (ps7 n p q) = pb2 n (ps7 n p q) M) :
    M = pc8 (M 0 0) (pd1 n) := by
  apply pb6 hM (pg5 (M 0 0) (pa6 n))
  intro i j
  unfold pc8 pd1
  simp only [i.isLt, true_and]
  by_cases hij : i.val = j.val
  . simp only [hij, beq_self_eq_true, ↓reduceIte, pk3]
    have hc := congrFun (congrFun (hcomm 0 j.val hn j.isLt) 0) j.val
    rw [pp6 M hn hn j.isLt, pq4 M j.isLt hn j.isLt] at hc
    simp only [beq_self_eq_true, ↓reduceIte] at hc
    exact hc.symm
  . simp only [beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte, pc6]
    have hc := congrFun (congrFun (hcomm j.val j.val j.isLt j.isLt) i.val) j.val
    rw [pp6 M j.isLt i.isLt j.isLt, pq4 M j.isLt i.isLt j.isLt] at hc
    simp only [beq_self_eq_true, beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte] at hc
    exact hc
private theorem pp3 {G : FinGroup} (Y : DualizableObj (pa5 G))
    {i k : Nat} (hi : i < Y.obj.dim) (hk : k < Y.obj.dim) :
    pb1 Y.dual.dim (fun l => pa9 (Y.coev.mat 0 (k * Y.dual.dim + l)) (Y.ev.mat (l * Y.obj.dim + i) 0)) =
    pd1 Y.obj.dim i k := by
  have hO := Y.obj.pos
  have hD := Y.dual.pos
  have hzig := congrFun (congrFun (congrArg RepHom.mat Y.zig) i) k
  dsimp [pa5, pb8, pg3] at hzig
  rw [Nat.one_mul, Nat.mul_one] at hzig
  have hK1 : pd3 Y.obj.dim (Y.obj.dim * Y.dual.dim * Y.obj.dim)
      (pb9 1 (Y.obj.dim * Y.dual.dim) Y.obj.dim Y.obj.dim Y.coev.mat (pd1 Y.obj.dim)) := by
    have h := pa8 1 (Y.obj.dim * Y.dual.dim) Y.obj.dim Y.obj.dim Y.coev.mat (pd1 Y.obj.dim)
    rw [Nat.one_mul] at h; exact h
  have hK2 : pd3 (Y.obj.dim * (Y.dual.dim * Y.obj.dim)) Y.obj.dim
      (pb9 Y.obj.dim Y.obj.dim (Y.dual.dim * Y.obj.dim) 1 (pd1 Y.obj.dim) Y.ev.mat) := by
    have h := pa8 Y.obj.dim Y.obj.dim (Y.dual.dim * Y.obj.dim) 1 (pd1 Y.obj.dim) Y.ev.mat
    rw [Nat.mul_one] at h; exact h
  rw [pa7 (pa4 hK1
        (pa4 (by rw [<- Nat.mul_assoc]; exact pa6 _)
          (pa4 hK2 (pa6 Y.obj.dim))))] at hzig
  rw [Nat.mul_assoc Y.obj.dim Y.dual.dim Y.obj.dim] at hzig
  rw [pa7 (pa4 hK2 (pa6 Y.obj.dim))] at hzig
  rw [pb7 hK2] at hzig
  rw [<- Nat.mul_assoc Y.obj.dim Y.dual.dim Y.obj.dim] at hzig
  rw [<- hzig]
  unfold pb2
  rw [ph0 (Y.obj.dim * Y.dual.dim) Y.obj.dim, ph0 Y.obj.dim Y.dual.dim]
  symm
  calc pb1 Y.obj.dim (fun a => pb1 Y.dual.dim (fun l => pb1 Y.obj.dim (fun b => _)))
      = pb1 Y.obj.dim (fun a => if a == k then
          pb1 Y.dual.dim (fun l => pa9 (Y.coev.mat 0 (k * Y.dual.dim + l)) (Y.ev.mat (l * Y.obj.dim + i) 0))
        else .z0) := by
        apply pa3; intro a ha
        by_cases hak : a = k
        . subst hak
          simp only [beq_self_eq_true, ↓reduceIte]
          apply pa3; intro l hl
          calc pb1 Y.obj.dim (fun b => _)
              = pb1 Y.obj.dim (fun b => if b == i then
                  pa9 (Y.coev.mat 0 (a * Y.dual.dim + l)) (Y.ev.mat (l * Y.obj.dim + i) 0) else .z0) := by
                apply pa3; intro b hb
                have hal : a * Y.dual.dim + l < Y.obj.dim * Y.dual.dim := by
                  calc _ < a * Y.dual.dim + Y.dual.dim := Nat.add_lt_add_left hl _
                    _ = (a + 1) * Y.dual.dim := (Nat.succ_mul _ _).symm
                    _ <= Y.obj.dim * Y.dual.dim := Nat.mul_le_mul_right _ ha
                have hlb : l * Y.obj.dim + b < Y.dual.dim * Y.obj.dim := by
                  calc _ < l * Y.obj.dim + Y.obj.dim := Nat.add_lt_add_left hb _
                    _ = (l + 1) * Y.obj.dim := (Nat.succ_mul _ _).symm
                    _ <= Y.dual.dim * Y.obj.dim := Nat.mul_le_mul_right _ hl
                have hj1 : (a * Y.dual.dim + l) * Y.obj.dim + b < Y.obj.dim * Y.dual.dim * Y.obj.dim := by
                  calc _ < (a * Y.dual.dim + l) * Y.obj.dim + Y.obj.dim := Nat.add_lt_add_left hb _
                    _ = (a * Y.dual.dim + l + 1) * Y.obj.dim := (Nat.succ_mul _ _).symm
                    _ <= Y.obj.dim * Y.dual.dim * Y.obj.dim := Nat.mul_le_mul_right _ hal
                have hjeq : (a * Y.dual.dim + l) * Y.obj.dim + b = a * (Y.dual.dim * Y.obj.dim) + (l * Y.obj.dim + b) := by
                  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
                have hj2 : (a * Y.dual.dim + l) * Y.obj.dim + b < Y.obj.dim * (Y.dual.dim * Y.obj.dim) := by
                  rw [<- Nat.mul_assoc]; exact hj1
                have hd1 : ((a * Y.dual.dim + l) * Y.obj.dim + b) / Y.obj.dim = a * Y.dual.dim + l := by
                  rw [Nat.mul_comm _ Y.obj.dim, Nat.mul_add_div hO, Nat.div_eq_of_lt hb, Nat.add_zero]
                have hm1 : ((a * Y.dual.dim + l) * Y.obj.dim + b) % Y.obj.dim = b := by
                  rw [Nat.mul_comm _ Y.obj.dim, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
                have hd2 : ((a * Y.dual.dim + l) * Y.obj.dim + b) / (Y.dual.dim * Y.obj.dim) = a := by
                  rw [hjeq, Nat.mul_comm a _, Nat.mul_add_div (Nat.mul_pos hD hO), Nat.div_eq_of_lt hlb, Nat.add_zero]
                have hm2 : ((a * Y.dual.dim + l) * Y.obj.dim + b) % (Y.dual.dim * Y.obj.dim) = l * Y.obj.dim + b := by
                  rw [hjeq, Nat.mul_comm a _, Nat.mul_add_mod, Nat.mod_eq_of_lt hlb]
                unfold pb9 pd1
                rw [hd1, hm1, hd2, hm2, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.div_one, Nat.mod_one]
                simp only [Nat.one_mul, Nat.mul_one, hi, ha, hj1, hj2, beq_self_eq_true, and_self, ↓reduceIte, pg4]
                by_cases hbi : b = i
                . subst hbi; simp [pk3]
                . simp [beq_false_of_ne hbi, beq_false_of_ne (Ne.symm hbi), pc6, pc5]
            _ = _ := pe5 Y.obj.dim i hi _
        . simp only [beq_false_of_ne hak, Bool.false_eq_true, ↓reduceIte]
          apply pd5; intro l hl
          apply pd5; intro b hb
          have hal : a * Y.dual.dim + l < Y.obj.dim * Y.dual.dim := by
            calc _ < a * Y.dual.dim + Y.dual.dim := Nat.add_lt_add_left hl _
              _ = (a + 1) * Y.dual.dim := (Nat.succ_mul _ _).symm
              _ <= Y.obj.dim * Y.dual.dim := Nat.mul_le_mul_right _ ha
          have hlb : l * Y.obj.dim + b < Y.dual.dim * Y.obj.dim := by
            calc _ < l * Y.obj.dim + Y.obj.dim := Nat.add_lt_add_left hb _
              _ = (l + 1) * Y.obj.dim := (Nat.succ_mul _ _).symm
              _ <= Y.dual.dim * Y.obj.dim := Nat.mul_le_mul_right _ hl
          have hj1 : (a * Y.dual.dim + l) * Y.obj.dim + b < Y.obj.dim * Y.dual.dim * Y.obj.dim := by
            calc _ < (a * Y.dual.dim + l) * Y.obj.dim + Y.obj.dim := Nat.add_lt_add_left hb _
              _ = (a * Y.dual.dim + l + 1) * Y.obj.dim := (Nat.succ_mul _ _).symm
              _ <= Y.obj.dim * Y.dual.dim * Y.obj.dim := Nat.mul_le_mul_right _ hal
          have hjeq : (a * Y.dual.dim + l) * Y.obj.dim + b = a * (Y.dual.dim * Y.obj.dim) + (l * Y.obj.dim + b) := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          have hj2 : (a * Y.dual.dim + l) * Y.obj.dim + b < Y.obj.dim * (Y.dual.dim * Y.obj.dim) := by
            rw [<- Nat.mul_assoc]; exact hj1
          have hd2 : ((a * Y.dual.dim + l) * Y.obj.dim + b) / (Y.dual.dim * Y.obj.dim) = a := by
            rw [hjeq, Nat.mul_comm a _, Nat.mul_add_div (Nat.mul_pos hD hO), Nat.div_eq_of_lt hlb, Nat.add_zero]
          unfold pb9 pd1
          rw [hd2, Nat.div_one]
          simp only [Nat.mul_one, ha, hk, hj2, beq_false_of_ne hak, Bool.false_eq_true, and_self, and_false, ↓reduceIte, pc5, pc6]
    _ = _ := pe5 Y.obj.dim k hk _
private theorem pt5 {G : FinGroup} (Y : DualizableObj (pa5 G))
    {l1 l3 : Nat} (hl1 : l1 < Y.dual.dim) (hl3 : l3 < Y.dual.dim) :
    pb1 Y.obj.dim (fun a => pa9 (Y.coev.mat 0 (a * Y.dual.dim + l3)) (Y.ev.mat (l1 * Y.obj.dim + a) 0)) =
    pd1 Y.dual.dim l1 l3 := by
  have hO := Y.obj.pos
  have hD := Y.dual.pos
  have hzag := congrFun (congrFun (congrArg RepHom.mat Y.zag) l1) l3
  dsimp [pa5, pb8, pg3] at hzag
  rw [Nat.one_mul, Nat.mul_one] at hzag
  have hK1 : pd3 Y.dual.dim (Y.dual.dim * (Y.obj.dim * Y.dual.dim))
      (pb9 Y.dual.dim Y.dual.dim 1 (Y.obj.dim * Y.dual.dim) (pd1 Y.dual.dim) Y.coev.mat) := by
    have h := pa8 Y.dual.dim Y.dual.dim 1 (Y.obj.dim * Y.dual.dim) (pd1 Y.dual.dim) Y.coev.mat
    rw [Nat.mul_one] at h; exact h
  have hK2 : pd3 (Y.dual.dim * Y.obj.dim * Y.dual.dim) Y.dual.dim
      (pb9 (Y.dual.dim * Y.obj.dim) 1 Y.dual.dim Y.dual.dim Y.ev.mat (pd1 Y.dual.dim)) := by
    have h := pa8 (Y.dual.dim * Y.obj.dim) 1 Y.dual.dim Y.dual.dim Y.ev.mat (pd1 Y.dual.dim)
    rw [Nat.one_mul] at h; exact h
  rw [pa7 (pa4 hK1
        (pa4 (by rw [Nat.mul_assoc]; exact pa6 _)
          (pa4 hK2 (pa6 Y.dual.dim))))] at hzag
  rw [<- Nat.mul_assoc Y.dual.dim Y.obj.dim Y.dual.dim] at hzag
  rw [pa7 (pa4 hK2 (pa6 Y.dual.dim))] at hzag
  rw [pb7 hK2] at hzag
  rw [Nat.mul_assoc Y.dual.dim Y.obj.dim Y.dual.dim] at hzag
  rw [<- hzag]
  unfold pb2
  rw [ph0 Y.dual.dim (Y.obj.dim * Y.dual.dim)]
  symm
  calc pb1 Y.dual.dim (fun l' => pb1 (Y.obj.dim * Y.dual.dim) (fun p => _))
      = pb1 Y.dual.dim (fun l' => pb1 Y.obj.dim (fun a => pb1 Y.dual.dim (fun l2 =>
          pa9 (pb9 Y.dual.dim Y.dual.dim 1 (Y.obj.dim * Y.dual.dim) (pd1 Y.dual.dim) Y.coev.mat l1 (l' * (Y.obj.dim * Y.dual.dim) + (a * Y.dual.dim + l2)))
            (pb9 (Y.dual.dim * Y.obj.dim) 1 Y.dual.dim Y.dual.dim Y.ev.mat (pd1 Y.dual.dim) (l' * (Y.obj.dim * Y.dual.dim) + (a * Y.dual.dim + l2)) l3)))) := by
        apply pa3; intro l' _; exact ph0 Y.obj.dim Y.dual.dim _
    _ = pb1 Y.dual.dim (fun l' => if l' == l1 then
          pb1 Y.obj.dim (fun a => pa9 (Y.coev.mat 0 (a * Y.dual.dim + l3)) (Y.ev.mat (l1 * Y.obj.dim + a) 0))
        else .z0) := by
        apply pa3; intro l' hl'
        by_cases hll : l' = l1
        . subst hll
          simp only [beq_self_eq_true, ↓reduceIte]
          apply pa3; intro a ha
          calc pb1 Y.dual.dim (fun l2 => _)
              = pb1 Y.dual.dim (fun l2 => if l2 == l3 then
                  pa9 (Y.coev.mat 0 (a * Y.dual.dim + l3)) (Y.ev.mat (l' * Y.obj.dim + a) 0) else .z0) := by
                apply pa3; intro l2 hl2
                have ha2 : a * Y.dual.dim + l2 < Y.obj.dim * Y.dual.dim := by
                  calc _ < a * Y.dual.dim + Y.dual.dim := Nat.add_lt_add_left hl2 _
                    _ = (a + 1) * Y.dual.dim := (Nat.succ_mul _ _).symm
                    _ <= Y.obj.dim * Y.dual.dim := Nat.mul_le_mul_right _ ha
                have h1a : l' * Y.obj.dim + a < Y.dual.dim * Y.obj.dim := by
                  calc _ < l' * Y.obj.dim + Y.obj.dim := Nat.add_lt_add_left ha _
                    _ = (l' + 1) * Y.obj.dim := (Nat.succ_mul _ _).symm
                    _ <= Y.dual.dim * Y.obj.dim := Nat.mul_le_mul_right _ hl'
                have hj1 : l' * (Y.obj.dim * Y.dual.dim) + (a * Y.dual.dim + l2) < Y.dual.dim * (Y.obj.dim * Y.dual.dim) := by
                  calc _ < l' * (Y.obj.dim * Y.dual.dim) + (Y.obj.dim * Y.dual.dim) := Nat.add_lt_add_left ha2 _
                    _ = (l' + 1) * (Y.obj.dim * Y.dual.dim) := (Nat.succ_mul _ _).symm
                    _ <= Y.dual.dim * (Y.obj.dim * Y.dual.dim) := Nat.mul_le_mul_right _ hl'
                have hjeq : l' * (Y.obj.dim * Y.dual.dim) + (a * Y.dual.dim + l2) = (l' * Y.obj.dim + a) * Y.dual.dim + l2 := by
                  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
                have hj2 : l' * (Y.obj.dim * Y.dual.dim) + (a * Y.dual.dim + l2) < Y.dual.dim * Y.obj.dim * Y.dual.dim := by
                  rw [Nat.mul_assoc]; exact hj1
                have hd1 : (l' * (Y.obj.dim * Y.dual.dim) + (a * Y.dual.dim + l2)) / (Y.obj.dim * Y.dual.dim) = l' := by
                  rw [Nat.mul_comm l' _, Nat.mul_add_div (Nat.mul_pos hO hD), Nat.div_eq_of_lt ha2, Nat.add_zero]
                have hm1 : (l' * (Y.obj.dim * Y.dual.dim) + (a * Y.dual.dim + l2)) % (Y.obj.dim * Y.dual.dim) = a * Y.dual.dim + l2 := by
                  rw [Nat.mul_comm l' _, Nat.mul_add_mod, Nat.mod_eq_of_lt ha2]
                have hd2 : (l' * (Y.obj.dim * Y.dual.dim) + (a * Y.dual.dim + l2)) / Y.dual.dim = l' * Y.obj.dim + a := by
                  rw [hjeq, Nat.mul_comm _ Y.dual.dim, Nat.mul_add_div hD, Nat.div_eq_of_lt hl2, Nat.add_zero]
                have hm2 : (l' * (Y.obj.dim * Y.dual.dim) + (a * Y.dual.dim + l2)) % Y.dual.dim = l2 := by
                  rw [hjeq, Nat.mul_comm _ Y.dual.dim, Nat.mul_add_mod, Nat.mod_eq_of_lt hl2]
                unfold pb9 pd1
                rw [hd1, hm1, hd2, hm2, Nat.div_eq_of_lt hl3, Nat.mod_eq_of_lt hl3, Nat.div_one, Nat.mod_one]
                simp only [Nat.one_mul, Nat.mul_one, hl', hl2, hl3, hj1, hj2, beq_self_eq_true, and_self, ↓reduceIte, pg4]
                by_cases h23 : l2 = l3
                . subst h23; simp [pk3]
                . simp [beq_false_of_ne h23, pc6]
            _ = _ := pe5 Y.dual.dim l3 hl3 _
        . simp only [beq_false_of_ne hll, Bool.false_eq_true, ↓reduceIte]
          apply pd5; intro a ha
          apply pd5; intro l2 hl2
          have ha2 : a * Y.dual.dim + l2 < Y.obj.dim * Y.dual.dim := by
            calc _ < a * Y.dual.dim + Y.dual.dim := Nat.add_lt_add_left hl2 _
              _ = (a + 1) * Y.dual.dim := (Nat.succ_mul _ _).symm
              _ <= Y.obj.dim * Y.dual.dim := Nat.mul_le_mul_right _ ha
          have hj1 : l' * (Y.obj.dim * Y.dual.dim) + (a * Y.dual.dim + l2) < Y.dual.dim * (Y.obj.dim * Y.dual.dim) := by
            calc _ < l' * (Y.obj.dim * Y.dual.dim) + (Y.obj.dim * Y.dual.dim) := Nat.add_lt_add_left ha2 _
              _ = (l' + 1) * (Y.obj.dim * Y.dual.dim) := (Nat.succ_mul _ _).symm
              _ <= Y.dual.dim * (Y.obj.dim * Y.dual.dim) := Nat.mul_le_mul_right _ hl'
          have hd1 : (l' * (Y.obj.dim * Y.dual.dim) + (a * Y.dual.dim + l2)) / (Y.obj.dim * Y.dual.dim) = l' := by
            rw [Nat.mul_comm l' _, Nat.mul_add_div (Nat.mul_pos hO hD), Nat.div_eq_of_lt ha2, Nat.add_zero]
          unfold pb9 pd1
          rw [hd1, Nat.div_one]
          simp only [Nat.mul_one, hl1, hj1, beq_false_of_ne (Ne.symm hll), Bool.false_eq_true, and_self, and_false, ↓reduceIte, pc5]
    _ = _ := pe5 Y.dual.dim l1 hl1 _
private def pg7 {G : FinGroup} (Y : DualizableObj (pa5 G)) (v : Nat -> F3) : Mat :=
  fun i j =>
    if i < Y.obj.dim /\ j < Y.obj.dim then
      pb1 Y.dual.dim (fun l => pa9 (v (i * Y.dual.dim + l)) (Y.ev.mat (l * Y.obj.dim + j) 0))
    else .z0
private theorem pd9 {G : FinGroup} (Y : DualizableObj (pa5 G)) (v : Nat -> F3) :
    pd3 Y.obj.dim Y.obj.dim (pg7 Y v) := by
  intro i j h; unfold pg7
  rcases h with hi | hj
  . simp [Nat.not_lt.mpr hi]
  . simp [Nat.not_lt.mpr hj]
private def pm8 {G : FinGroup} (Y : DualizableObj (pa5 G)) (M : Mat) : Nat -> F3 :=
  fun p =>
    if p < Y.obj.dim * Y.dual.dim then
      pb1 Y.obj.dim (fun j => pa9 (M (p / Y.dual.dim) j) (Y.coev.mat 0 (j * Y.dual.dim + p % Y.dual.dim)))
    else .z0
private theorem ps2 {G : FinGroup} (Y : DualizableObj (pa5 G))
    (M : Mat) (hM : pd3 Y.obj.dim Y.obj.dim M) :
    pg7 Y (pm8 Y M) = M := by
  have hD := Y.dual.pos
  apply pb6 (pd9 Y _) hM
  intro i j
  unfold pg7 pm8
  simp only [i.isLt, j.isLt, and_self, ↓reduceIte]
  calc pb1 Y.dual.dim (fun l => pa9 (if i.val * Y.dual.dim + l < Y.obj.dim * Y.dual.dim then
        pb1 Y.obj.dim (fun p => pa9 (M ((i.val * Y.dual.dim + l) / Y.dual.dim) p)
          (Y.coev.mat 0 (p * Y.dual.dim + (i.val * Y.dual.dim + l) % Y.dual.dim))) else .z0)
        (Y.ev.mat (l * Y.obj.dim + j.val) 0))
      = pb1 Y.dual.dim (fun l => pb1 Y.obj.dim (fun p =>
          pa9 (M i.val p) (pa9 (Y.coev.mat 0 (p * Y.dual.dim + l)) (Y.ev.mat (l * Y.obj.dim + j.val) 0)))) := by
        apply pa3; intro l hl
        have hil : i.val * Y.dual.dim + l < Y.obj.dim * Y.dual.dim := by
          calc _ < i.val * Y.dual.dim + Y.dual.dim := Nat.add_lt_add_left hl _
            _ = (i.val + 1) * Y.dual.dim := (Nat.succ_mul _ _).symm
            _ <= Y.obj.dim * Y.dual.dim := Nat.mul_le_mul_right _ i.isLt
        have hd : (i.val * Y.dual.dim + l) / Y.dual.dim = i.val := by
          rw [Nat.mul_comm i.val _, Nat.mul_add_div hD, Nat.div_eq_of_lt hl, Nat.add_zero]
        have hm : (i.val * Y.dual.dim + l) % Y.dual.dim = l := by
          rw [Nat.mul_comm i.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
        simp only [hil, ↓reduceIte, hd, hm]
        rw [<- pd7]
        apply pa3; intro p _; exact pc0 _ _ _
    _ = pb1 Y.obj.dim (fun p => pa9 (M i.val p)
          (pb1 Y.dual.dim (fun l => pa9 (Y.coev.mat 0 (p * Y.dual.dim + l)) (Y.ev.mat (l * Y.obj.dim + j.val) 0)))) := by
        rw [pf1]
        apply pa3; intro p _; rw [pc2]
    _ = pb1 Y.obj.dim (fun p => if p == j.val then M i.val j.val else .z0) := by
        apply pa3; intro p hp
        rw [pp3 Y j.isLt hp]
        unfold pd1; simp only [j.isLt, true_and]
        by_cases hpj : p = j.val
        . subst hpj; simp [pk3]
        . simp [beq_false_of_ne hpj, beq_false_of_ne (Ne.symm hpj), pc6]
    _ = M i.val j.val := pe5 Y.obj.dim j.val j.isLt _
private theorem pl8 {G : FinGroup} (Y : DualizableObj (pa5 G))
    (v : Nat -> F3) {p : Nat} (hp : p < Y.obj.dim * Y.dual.dim) :
    pm8 Y (pg7 Y v) p = v p := by
  have hD := Y.dual.pos
  have hc : p / Y.dual.dim < Y.obj.dim := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hp)
  have hd : p % Y.dual.dim < Y.dual.dim := Nat.mod_lt p hD
  unfold pm8 pg7
  simp only [hp, ↓reduceIte]
  calc pb1 Y.obj.dim (fun j => pa9 (if p / Y.dual.dim < Y.obj.dim /\ j < Y.obj.dim then
        pb1 Y.dual.dim (fun l => pa9 (v (p / Y.dual.dim * Y.dual.dim + l)) (Y.ev.mat (l * Y.obj.dim + j) 0))
        else .z0) (Y.coev.mat 0 (j * Y.dual.dim + p % Y.dual.dim)))
      = pb1 Y.obj.dim (fun j => pb1 Y.dual.dim (fun l =>
          pa9 (v (p / Y.dual.dim * Y.dual.dim + l))
            (pa9 (Y.coev.mat 0 (j * Y.dual.dim + p % Y.dual.dim)) (Y.ev.mat (l * Y.obj.dim + j) 0)))) := by
        apply pa3; intro j hj
        simp only [hc, hj, and_self, ↓reduceIte]
        rw [<- pd7]
        apply pa3; intro l _
        rw [pc0, pi5 (Y.ev.mat _ 0)]
    _ = pb1 Y.dual.dim (fun l => pa9 (v (p / Y.dual.dim * Y.dual.dim + l))
          (pb1 Y.obj.dim (fun j => pa9 (Y.coev.mat 0 (j * Y.dual.dim + p % Y.dual.dim)) (Y.ev.mat (l * Y.obj.dim + j) 0)))) := by
        rw [pf1]
        apply pa3; intro l _; rw [pc2]
    _ = pb1 Y.dual.dim (fun l => if l == p % Y.dual.dim then v p else .z0) := by
        apply pa3; intro l hl
        rw [pt5 Y hl hd]
        unfold pd1; simp only [hl, true_and]
        by_cases hld : l = p % Y.dual.dim
        . subst hld
          have hpeq : p / Y.dual.dim * Y.dual.dim + p % Y.dual.dim = p := by
            rw [Nat.mul_comm, Nat.div_add_mod]
          rw [hpeq]; simp [pk3]
        . simp [beq_false_of_ne hld, pc6]
    _ = v p := pe5 Y.dual.dim (p % Y.dual.dim) hd _
private def pl2 {G : FinGroup} (A : AlgData (pa5 G)) (v w : Nat -> F3) : Nat -> F3 :=
  fun k => pb1 A.obj.dim (fun a => pb1 A.obj.dim (fun b =>
    pa9 (pa9 (v a) (w b)) (A.mul.mat (a * A.obj.dim + b) k)))
private def pp4 {G : FinGroup} (V : RepObj G) (g : G.Carrier) (v : Nat -> F3) : Nat -> F3 :=
  fun k => pb1 V.dim (fun a => pa9 (v a) (V.act g a k))
private def pk4 {G : FinGroup} {V W : RepObj G} (f : RepHom G V W) (v : Nat -> F3) : Nat -> F3 :=
  fun k => pb1 V.dim (fun a => pa9 (v a) (f.mat a k))
private theorem pq1 {G : FinGroup} {U V W : RepObj G}
    (f : RepHom G U V) (g : RepHom G V W) (v : Nat -> F3) (k : Nat) :
    pk4 g (pk4 f v) k = pk4 ((pa5 G).comp f g) v k := by
  unfold pk4 pa5; dsimp only; unfold pb2
  calc pb1 V.dim (fun b => pa9 (pb1 U.dim (fun a => pa9 (v a) (f.mat a b))) (g.mat b k))
      = pb1 V.dim (fun b => pb1 U.dim (fun a => pa9 (v a) (pa9 (f.mat a b) (g.mat b k)))) := by
        apply pa3; intro b _
        rw [<- pd7]; apply pa3; intro a _; exact pc0 _ _ _
    _ = pb1 U.dim (fun a => pa9 (v a) (pb1 V.dim (fun b => pa9 (f.mat a b) (g.mat b k)))) := by
        rw [pf1]; apply pa3; intro a _; rw [pc2]
private theorem pt4 {G : FinGroup} (V : RepObj G) (v : Nat -> F3) {k : Nat} (hk : k < V.dim) :
    pk4 ((pa5 G).id V) v k = v k := by
  unfold pk4 pa5; dsimp only; unfold pd1
  calc pb1 V.dim (fun a => pa9 (v a) (if a < V.dim /\ (a == k) = true then .z1 else .z0))
      = pb1 V.dim (fun a => if a == k then v k else .z0) := by
        apply pa3; intro a ha
        by_cases hak : a = k
        . subst hak; simp [ha, pk3]
        . simp [beq_false_of_ne hak, pc6]
    _ = v k := pe5 V.dim k hk _
private theorem pA4 {G : FinGroup} {V W : RepObj G} (f : RepHom G V W)
    (g : G.Carrier) (v : Nat -> F3) (k : Nat) :
    pk4 f (pp4 V g v) k = pp4 W g (pk4 f v) k := by
  have heq : ∀ a, pb2 V.dim (V.act g) f.mat a k = pb2 W.dim f.mat (W.act g) a k :=
    fun a => congrFun (congrFun (f.equiv g) a) k
  unfold pk4 pp4
  calc pb1 V.dim (fun b => pa9 (pb1 V.dim (fun a => pa9 (v a) (V.act g a b))) (f.mat b k))
      = pb1 V.dim (fun b => pb1 V.dim (fun a => pa9 (v a) (pa9 (V.act g a b) (f.mat b k)))) := by
        apply pa3; intro b _
        rw [<- pd7]; apply pa3; intro a _; exact pc0 _ _ _
    _ = pb1 V.dim (fun a => pa9 (v a) (pb2 V.dim (V.act g) f.mat a k)) := by
        rw [pf1]; apply pa3; intro a _; unfold pb2; rw [pc2]
    _ = pb1 V.dim (fun a => pa9 (v a) (pb2 W.dim f.mat (W.act g) a k)) := by
        apply pa3; intro a _; rw [heq a]
    _ = pb1 V.dim (fun a => pb1 W.dim (fun b => pa9 (v a) (pa9 (f.mat a b) (W.act g b k)))) := by
        apply pa3; intro a _; unfold pb2; rw [<- pc2]
    _ = pb1 W.dim (fun b => pa9 (pb1 V.dim (fun a => pa9 (v a) (f.mat a b))) (W.act g b k)) := by
        rw [pf1]; apply pa3; intro b _
        rw [<- pd7]; apply pa3; intro a _; exact (pc0 _ _ _).symm
private theorem pw6 {G : FinGroup} {A B : AlgData (pa5 G)}
    (e : AlgIso (pa5 G) A B) (v w : Nat -> F3) (k : Nat) :
    pk4 e.hom (pl2 A v w) k = pl2 B (pk4 e.hom v) (pk4 e.hom w) k := by
  have hmm := congrArg RepHom.mat e.map_mul
  dsimp [pa5, pb8] at hmm
  unfold pk4 pl2
  have hL : pb1 A.obj.dim (fun c => pa9 (pb1 A.obj.dim (fun a => pb1 A.obj.dim (fun b =>
      pa9 (pa9 (v a) (w b)) (A.mul.mat (a * A.obj.dim + b) c)))) (e.hom.mat c k)) =
      pb1 A.obj.dim (fun a => pb1 A.obj.dim (fun b =>
        pa9 (pa9 (v a) (w b)) (pb2 A.obj.dim A.mul.mat e.hom.mat (a * A.obj.dim + b) k))) := by
    calc pb1 A.obj.dim (fun c => pa9 (pb1 A.obj.dim (fun a => pb1 A.obj.dim (fun b => _))) (e.hom.mat c k))
        = pb1 A.obj.dim (fun c => pb1 A.obj.dim (fun a => pb1 A.obj.dim (fun b =>
            pa9 (pa9 (v a) (w b)) (pa9 (A.mul.mat (a * A.obj.dim + b) c) (e.hom.mat c k))))) := by
          apply pa3; intro c _
          rw [<- pd7]; apply pa3; intro a _
          rw [<- pd7]; apply pa3; intro b _; exact pc0 _ _ _
      _ = pb1 A.obj.dim (fun a => pb1 A.obj.dim (fun b =>
            pa9 (pa9 (v a) (w b)) (pb1 A.obj.dim (fun c => pa9 (A.mul.mat (a * A.obj.dim + b) c) (e.hom.mat c k))))) := by
          rw [pf1]; apply pa3; intro a _
          rw [pf1]; apply pa3; intro b _; rw [pc2]
  have hR : pb1 B.obj.dim (fun a' => pb1 B.obj.dim (fun b' =>
      pa9 (pa9 (pb1 A.obj.dim (fun a => pa9 (v a) (e.hom.mat a a')))
        (pb1 A.obj.dim (fun b => pa9 (w b) (e.hom.mat b b')))) (B.mul.mat (a' * B.obj.dim + b') k))) =
      pb1 A.obj.dim (fun a => pb1 A.obj.dim (fun b =>
        pa9 (pa9 (v a) (w b))
          (pb2 (B.obj.dim * B.obj.dim) (pb9 A.obj.dim B.obj.dim A.obj.dim B.obj.dim e.hom.mat e.hom.mat)
            B.mul.mat (a * A.obj.dim + b) k))) := by
    have hA := A.obj.pos
    have hB := B.obj.pos
    calc pb1 B.obj.dim (fun a' => pb1 B.obj.dim (fun b' => _))
        = pb1 B.obj.dim (fun a' => pb1 B.obj.dim (fun b' => pb1 A.obj.dim (fun a => pb1 A.obj.dim (fun b =>
            pa9 (pa9 (v a) (w b)) (pa9 (pa9 (e.hom.mat a a') (e.hom.mat b b')) (B.mul.mat (a' * B.obj.dim + b') k)))))) := by
          apply pa3; intro a' _; apply pa3; intro b' _
          rw [<- pd7, <- pd7]; apply pa3; intro a _
          rw [<- pc2, <- pd7]; apply pa3; intro b _
          calc pa9 (pa9 (pa9 (v a) (e.hom.mat a a')) (pa9 (w b) (e.hom.mat b b'))) (B.mul.mat (a' * B.obj.dim + b') k)
              = pa9 (pa9 (v a) (pa9 (e.hom.mat a a') (pa9 (w b) (e.hom.mat b b')))) (B.mul.mat (a' * B.obj.dim + b') k) := by
                rw [pc0 (v a)]
            _ = pa9 (pa9 (v a) (pa9 (w b) (pa9 (e.hom.mat a a') (e.hom.mat b b')))) (B.mul.mat (a' * B.obj.dim + b') k) := by
                rw [<- pc0 (e.hom.mat a a') (w b), pi5 (e.hom.mat a a') (w b), pc0 (w b)]
            _ = pa9 (pa9 (v a) (w b)) (pa9 (pa9 (e.hom.mat a a') (e.hom.mat b b')) (B.mul.mat (a' * B.obj.dim + b') k)) := by
                rw [<- pc0 (v a) (w b), pc0]
      _ = pb1 B.obj.dim (fun a' => pb1 A.obj.dim (fun a => pb1 B.obj.dim (fun b' => pb1 A.obj.dim (fun b =>
            pa9 (pa9 (v a) (w b)) (pa9 (pa9 (e.hom.mat a a') (e.hom.mat b b')) (B.mul.mat (a' * B.obj.dim + b') k)))))) := by
          apply pa3; intro a' _; exact pf1 _ _ _
      _ = pb1 A.obj.dim (fun a => pb1 B.obj.dim (fun a' => pb1 A.obj.dim (fun b => pb1 B.obj.dim (fun b' =>
            pa9 (pa9 (v a) (w b)) (pa9 (pa9 (e.hom.mat a a') (e.hom.mat b b')) (B.mul.mat (a' * B.obj.dim + b') k)))))) := by
          rw [pf1]; apply pa3; intro a _
          apply pa3; intro a' _; exact pf1 _ _ _
      _ = pb1 A.obj.dim (fun a => pb1 A.obj.dim (fun b =>
            pa9 (pa9 (v a) (w b)) (pb1 B.obj.dim (fun a' => pb1 B.obj.dim (fun b' =>
              pa9 (pa9 (e.hom.mat a a') (e.hom.mat b b')) (B.mul.mat (a' * B.obj.dim + b') k)))))) := by
          apply pa3; intro a _
          rw [pf1]; apply pa3; intro b _
          rw [<- pc2]; apply pa3; intro a' _; rw [<- pc2]
      _ = _ := by
          apply pa3; intro a ha; apply pa3; intro b hb
          congr 1; unfold pb2; rw [ph0 B.obj.dim B.obj.dim]
          apply pa3; intro a' ha'; apply pa3; intro b' hb'
          have hab : a * A.obj.dim + b < A.obj.dim * A.obj.dim := by
            calc _ < a * A.obj.dim + A.obj.dim := Nat.add_lt_add_left hb _
              _ = (a + 1) * A.obj.dim := (Nat.succ_mul _ _).symm
              _ <= A.obj.dim * A.obj.dim := Nat.mul_le_mul_right _ ha
          have hab' : a' * B.obj.dim + b' < B.obj.dim * B.obj.dim := by
            calc _ < a' * B.obj.dim + B.obj.dim := Nat.add_lt_add_left hb' _
              _ = (a' + 1) * B.obj.dim := (Nat.succ_mul _ _).symm
              _ <= B.obj.dim * B.obj.dim := Nat.mul_le_mul_right _ ha'
          have hd1 : (a * A.obj.dim + b) / A.obj.dim = a := by
            rw [Nat.mul_comm a _, Nat.mul_add_div hA, Nat.div_eq_of_lt hb, Nat.add_zero]
          have hm1 : (a * A.obj.dim + b) % A.obj.dim = b := by
            rw [Nat.mul_comm a _, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
          have hd2 : (a' * B.obj.dim + b') / B.obj.dim = a' := by
            rw [Nat.mul_comm a' _, Nat.mul_add_div hB, Nat.div_eq_of_lt hb', Nat.add_zero]
          have hm2 : (a' * B.obj.dim + b') % B.obj.dim = b' := by
            rw [Nat.mul_comm a' _, Nat.mul_add_mod, Nat.mod_eq_of_lt hb']
          unfold pb9; simp only [hab, hab', and_self, ↓reduceIte, hd1, hm1, hd2, hm2]
  rw [hL, hR, hmm]
private theorem pA8 {G : FinGroup} {A B : AlgData (pa5 G)}
    (e : AlgIso (pa5 G) A B) (k : Nat) :
    pk4 e.hom (fun a => A.unit.mat 0 a) k = B.unit.mat 0 k := by
  have hmu := congrFun (congrFun (congrArg RepHom.mat e.map_unit) 0) k
  dsimp [pa5] at hmu; exact hmu
private theorem pr3 {G : FinGroup} (Y : DualizableObj (pa5 G)) (v w : Nat -> F3) :
    pg7 Y (pl2 (endAlgData (pa5 G) Y) v w) =
    pb2 Y.obj.dim (pg7 Y v) (pg7 Y w) := by
  apply pb6 (pd9 Y _) (pa4 (pd9 Y v) (pd9 Y w))
  intro i j
  unfold pg7 pl2 pb2
  simp only [i.isLt, j.isLt, and_self, ↓reduceIte]
  have hO := Y.obj.pos; have hD := Y.dual.pos
  change pb1 Y.dual.dim (fun d => pa9
      (pb1 (Y.obj.dim * Y.dual.dim) (fun p => pb1 (Y.obj.dim * Y.dual.dim) (fun q =>
        pa9 (pa9 (v p) (w q)) ((endAlgData (pa5 G) Y).mul.mat (p * (Y.obj.dim * Y.dual.dim) + q) (i.val * Y.dual.dim + d)))))
      (Y.ev.mat (d * Y.obj.dim + j.val) 0)) = _
  calc pb1 Y.dual.dim (fun d => pa9 (pb1 (Y.obj.dim * Y.dual.dim) (fun p => pb1 (Y.obj.dim * Y.dual.dim) (fun q => _))) _)
      = pb1 Y.dual.dim (fun d => pa9
          (pb1 Y.obj.dim (fun c2 => pa9
            (pb1 Y.dual.dim (fun d1 => pa9 (v (i.val * Y.dual.dim + d1)) (Y.ev.mat (d1 * Y.obj.dim + c2) 0)))
            (w (c2 * Y.dual.dim + d))))
          (Y.ev.mat (d * Y.obj.dim + j.val) 0)) := by
        apply pa3; intro d hd; congr 1
        rw [ph0 Y.obj.dim Y.dual.dim]
        calc pb1 Y.obj.dim (fun c1 => pb1 Y.dual.dim (fun d1 => pb1 (Y.obj.dim * Y.dual.dim) (fun q => _)))
            = pb1 Y.obj.dim (fun c1 => if c1 == i.val then
                pb1 Y.obj.dim (fun c2 => pa9
                  (pb1 Y.dual.dim (fun d1 => pa9 (v (i.val * Y.dual.dim + d1)) (Y.ev.mat (d1 * Y.obj.dim + c2) 0)))
                  (w (c2 * Y.dual.dim + d))) else .z0) := by
              apply pa3; intro c1 hc1
              by_cases h1 : c1 = i.val
              . subst h1; simp only [beq_self_eq_true, ↓reduceIte]
                calc pb1 Y.dual.dim (fun d1 => pb1 (Y.obj.dim * Y.dual.dim) (fun q => _))
                    = pb1 Y.dual.dim (fun d1 => pb1 Y.obj.dim (fun c2 =>
                        pa9 (pa9 (v (i.val * Y.dual.dim + d1)) (Y.ev.mat (d1 * Y.obj.dim + c2) 0)) (w (c2 * Y.dual.dim + d)))) := by
                      apply pa3; intro d1 hd1
                      rw [ph0 Y.obj.dim Y.dual.dim]
                      apply pa3; intro c2 hc2
                      calc pb1 Y.dual.dim (fun d2 => _)
                          = pb1 Y.dual.dim (fun d2 => if d2 == d then
                              pa9 (pa9 (v (i.val * Y.dual.dim + d1)) (Y.ev.mat (d1 * Y.obj.dim + c2) 0)) (w (c2 * Y.dual.dim + d)) else .z0) := by
                            apply pa3; intro d2 hd2
                            rw [pk7 Y hc1 hd1 hc2 hd2 hc1 hd]
                            by_cases h2 : d2 = d
                            . subst h2; simp only [beq_self_eq_true, and_self, ↓reduceIte]
                              rw [pc0, pi5 (w _), <- pc0]
                            . simp [beq_false_of_ne h2, pc6]
                        _ = _ := pe5 Y.dual.dim d hd _
                  _ = _ := by
                      rw [pf1]; apply pa3; intro c2 _; rw [pd7]
              . simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
                apply pd5; intro d1 hd1
                rw [ph0 Y.obj.dim Y.dual.dim]
                apply pd5; intro c2 hc2; apply pd5; intro d2 hd2
                rw [pk7 Y hc1 hd1 hc2 hd2 i.isLt hd]
                simp [beq_false_of_ne h1, pc6]
          _ = _ := pe5 Y.obj.dim i.val i.isLt _
    _ = pb1 Y.obj.dim (fun c2 => pa9
          (if i.val < Y.obj.dim /\ c2 < Y.obj.dim then
            pb1 Y.dual.dim (fun d1 => pa9 (v (i.val * Y.dual.dim + d1)) (Y.ev.mat (d1 * Y.obj.dim + c2) 0)) else .z0)
          (if c2 < Y.obj.dim /\ j.val < Y.obj.dim then
            pb1 Y.dual.dim (fun d => pa9 (w (c2 * Y.dual.dim + d)) (Y.ev.mat (d * Y.obj.dim + j.val) 0)) else .z0)) := by
        calc _ = pb1 Y.dual.dim (fun d => pb1 Y.obj.dim (fun c2 =>
            pa9 (pb1 Y.dual.dim (fun d1 => pa9 (v (i.val * Y.dual.dim + d1)) (Y.ev.mat (d1 * Y.obj.dim + c2) 0)))
              (pa9 (w (c2 * Y.dual.dim + d)) (Y.ev.mat (d * Y.obj.dim + j.val) 0)))) := by
              apply pa3; intro d _
              rw [<- pd7]; apply pa3; intro c2 _; exact pc0 _ _ _
          _ = _ := by
              rw [pf1]; apply pa3; intro c2 hc2
              simp only [i.isLt, hc2, j.isLt, and_self, ↓reduceIte]; rw [<- pc2]
    _ = _ := by simp only [i.isLt, j.isLt]
private theorem pw3 {G : FinGroup} (Y : DualizableObj (pa5 G)) :
    pg7 Y (fun p => (endAlgData (pa5 G) Y).unit.mat 0 p) = pd1 Y.obj.dim := by
  apply pb6 (pd9 Y _) (pa6 Y.obj.dim)
  intro i j
  unfold pg7; dsimp only [endAlgData]; simp only [i.isLt, j.isLt, and_self, ↓reduceIte]
  have h := pp3 Y j.isLt i.isLt
  rw [h]; unfold pd1; simp only [i.isLt, j.isLt, true_and]
  by_cases hij : i.val = j.val
  . rw [hij]
  . simp [beq_false_of_ne hij, beq_false_of_ne (Ne.symm hij)]
private def pc7 (M : Mat) : Mat := fun i j => M j i
private theorem pl0 {m n : Nat} {M : Mat} (hM : pd3 m n M) :
    pd3 n m (pc7 M) := fun i j h => hM j i (Or.symm h)
private theorem pA5 (V : RepObj pb3) (g : pb3.Carrier) :
    pb2 V.dim (V.act g) (V.act g) = pd1 V.dim := by
  have hg : pb3.mul g g = pb3.one := by rcases g with ⟨a, b⟩; cases a <;> cases b <;> rfl
  rw [<- V.act_mul g g, hg, V.act_one]
private theorem pu5 (V : RepObj pb3) (g : pb3.Carrier) :
    pb2 V.dim (pc7 (V.act g)) (pc7 (V.act g)) = pd1 V.dim := by
  apply pb6 (pa4 (pl0 (V.act_bounded g)) (pl0 (V.act_bounded g)))
    (pa6 V.dim)
  intro i k
  have hsq := congrFun (congrFun (pA5 V g) k.val) i.val
  unfold pb2 at hsq; unfold pb2 pc7
  calc pb1 V.dim (fun j => pa9 (V.act g j i.val) (V.act g k.val j))
      = pb1 V.dim (fun j => pa9 (V.act g k.val j) (V.act g j i.val)) :=
        pa3 (fun j _ => pi5 _ _)
    _ = pd1 V.dim k.val i.val := hsq
    _ = pd1 V.dim i.val k.val := by
        unfold pd1; simp only [i.isLt, k.isLt, true_and]
        by_cases h : i.val = k.val
        . rw [h]
        . simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
private theorem pt9 (Y : DualizableObj (pa5 pb3)) (g : pb3.Carrier) (v : Nat -> F3) :
    pg7 Y (pp4 (endAlgData (pa5 pb3) Y).obj g v) =
    pb2 Y.obj.dim (pb2 Y.obj.dim (pc7 (Y.obj.act g)) (pg7 Y v)) (pc7 (Y.obj.act g)) := by
  have hO := Y.obj.pos; have hD := Y.dual.pos
  have hev_step : ∀ d' j, d' < Y.dual.dim -> j < Y.obj.dim →
      pb1 Y.dual.dim (fun l => pa9 (Y.dual.act g d' l) (Y.ev.mat (l * Y.obj.dim + j) 0)) =
      pb1 Y.obj.dim (fun j' => pa9 (Y.ev.mat (d' * Y.obj.dim + j') 0) (pc7 (Y.obj.act g) j' j)) := by
    intro d' j hd' hj
    have hev := Y.ev.equiv g
    have hstep : ∀ l, l < Y.dual.dim →
        pb1 Y.dual.dim (fun l' => pb1 Y.obj.dim (fun j' =>
          pa9 (pa9 (Y.dual.act g l l') (Y.obj.act g j j')) (Y.ev.mat (l' * Y.obj.dim + j') 0))) =
        Y.ev.mat (l * Y.obj.dim + j) 0 := by
      intro l hl
      have hlj : l * Y.obj.dim + j < Y.dual.dim * Y.obj.dim := by
        calc _ < l * Y.obj.dim + Y.obj.dim := Nat.add_lt_add_left hj _
          _ = (l + 1) * Y.obj.dim := (Nat.succ_mul _ _).symm
          _ <= Y.dual.dim * Y.obj.dim := Nat.mul_le_mul_right _ hl
      have he := congrFun (congrFun hev (l * Y.obj.dim + j)) 0
      dsimp [pa5, pb8, pg3] at he
      rw [pb7 (m := Y.dual.dim * Y.obj.dim) (n := 1) Y.ev.bounded] at he
      rw [<- he]; unfold pb2; rw [ph0 Y.dual.dim Y.obj.dim]
      apply pa3; intro l' hl'; apply pa3; intro j' hj'
      have hlj' : l' * Y.obj.dim + j' < Y.dual.dim * Y.obj.dim := by
        calc _ < l' * Y.obj.dim + Y.obj.dim := Nat.add_lt_add_left hj' _
          _ = (l' + 1) * Y.obj.dim := (Nat.succ_mul _ _).symm
          _ <= Y.dual.dim * Y.obj.dim := Nat.mul_le_mul_right _ hl'
      have hd1 : (l * Y.obj.dim + j) / Y.obj.dim = l := by
        rw [Nat.mul_comm l _, Nat.mul_add_div hO, Nat.div_eq_of_lt hj, Nat.add_zero]
      have hm1 : (l * Y.obj.dim + j) % Y.obj.dim = j := by
        rw [Nat.mul_comm l _, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      have hd2 : (l' * Y.obj.dim + j') / Y.obj.dim = l' := by
        rw [Nat.mul_comm l' _, Nat.mul_add_div hO, Nat.div_eq_of_lt hj', Nat.add_zero]
      have hm2 : (l' * Y.obj.dim + j') % Y.obj.dim = j' := by
        rw [Nat.mul_comm l' _, Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
      unfold pb9; simp only [hlj, hlj', and_self, ↓reduceIte, hd1, hm1, hd2, hm2]
    calc pb1 Y.dual.dim (fun l => pa9 (Y.dual.act g d' l) (Y.ev.mat (l * Y.obj.dim + j) 0))
        = pb1 Y.dual.dim (fun l => pa9 (Y.dual.act g d' l)
            (pb1 Y.dual.dim (fun l' => pb1 Y.obj.dim (fun j' =>
              pa9 (pa9 (Y.dual.act g l l') (Y.obj.act g j j')) (Y.ev.mat (l' * Y.obj.dim + j') 0))))) :=
          pa3 (fun l hl => by rw [hstep l hl])
      _ = pb1 Y.dual.dim (fun l => pb1 Y.dual.dim (fun l' => pb1 Y.obj.dim (fun j' =>
            pa9 (pa9 (Y.dual.act g d' l) (Y.dual.act g l l'))
              (pa9 (Y.ev.mat (l' * Y.obj.dim + j') 0) (pc7 (Y.obj.act g) j' j))))) := by
          apply pa3; intro l _
          rw [<- pc2]; apply pa3; intro l' _
          rw [<- pc2]; apply pa3; intro j' _
          unfold pc7
          calc pa9 (Y.dual.act g d' l) (pa9 (pa9 (Y.dual.act g l l') (Y.obj.act g j j')) (Y.ev.mat (l' * Y.obj.dim + j') 0))
              = pa9 (Y.dual.act g d' l) (pa9 (Y.dual.act g l l') (pa9 (Y.obj.act g j j') (Y.ev.mat (l' * Y.obj.dim + j') 0))) := by rw [pc0]
            _ = pa9 (pa9 (Y.dual.act g d' l) (Y.dual.act g l l')) (pa9 (Y.ev.mat (l' * Y.obj.dim + j') 0) (Y.obj.act g j j')) := by
                rw [<- pc0, pi5 (Y.obj.act g j j')]
      _ = pb1 Y.dual.dim (fun l' => pb1 Y.obj.dim (fun j' =>
            pa9 (pb2 Y.dual.dim (Y.dual.act g) (Y.dual.act g) d' l')
              (pa9 (Y.ev.mat (l' * Y.obj.dim + j') 0) (pc7 (Y.obj.act g) j' j)))) := by
          rw [pf1]; apply pa3; intro l' _
          rw [pf1]; apply pa3; intro j' _
          unfold pb2; rw [pd7]
      _ = pb1 Y.dual.dim (fun l' => if l' == d' then
            pb1 Y.obj.dim (fun j' => pa9 (Y.ev.mat (d' * Y.obj.dim + j') 0) (pc7 (Y.obj.act g) j' j)) else .z0) := by
          apply pa3; intro l' hl'
          rw [pA5 Y.dual g]; unfold pd1; simp only [hd', true_and]
          by_cases h : l' = d'
          . subst h; simp only [beq_self_eq_true, ↓reduceIte]
            apply pa3; intro j' _; exact pg4 _
          . simp only [beq_false_of_ne h, beq_false_of_ne (Ne.symm h), Bool.false_eq_true, ↓reduceIte]
            apply pd5; intro j' _; exact pc5 _
      _ = _ := pe5 Y.dual.dim d' hd' _
  apply pb6 (pd9 Y _)
    (pa4 (pa4 (pl0 (Y.obj.act_bounded g)) (pd9 Y v))
      (pl0 (Y.obj.act_bounded g)))
  intro i j
  unfold pg7 pp4 pb2
  simp only [i.isLt, j.isLt, and_self, ↓reduceIte]
  change pb1 Y.dual.dim (fun l => pa9 (pb1 (Y.obj.dim * Y.dual.dim) (fun p =>
      pa9 (v p) (pb9 Y.obj.dim Y.obj.dim Y.dual.dim Y.dual.dim (Y.obj.act g) (Y.dual.act g) p (i.val * Y.dual.dim + l))))
      (Y.ev.mat (l * Y.obj.dim + j.val) 0)) = _
  calc pb1 Y.dual.dim (fun l => pa9 (pb1 (Y.obj.dim * Y.dual.dim) (fun p => _)) _)
      = pb1 Y.dual.dim (fun l => pb1 Y.obj.dim (fun c' => pb1 Y.dual.dim (fun d' =>
          pa9 (pa9 (pc7 (Y.obj.act g) i.val c') (v (c' * Y.dual.dim + d')))
            (pa9 (Y.dual.act g d' l) (Y.ev.mat (l * Y.obj.dim + j.val) 0))))) := by
        apply pa3; intro l hl
        rw [ph0 Y.obj.dim Y.dual.dim, <- pd7]
        apply pa3; intro c' hc'
        rw [<- pd7]; apply pa3; intro d' hd'
        have hp1 : c' * Y.dual.dim + d' < Y.obj.dim * Y.dual.dim := by
          calc _ < c' * Y.dual.dim + Y.dual.dim := Nat.add_lt_add_left hd' _
            _ = (c' + 1) * Y.dual.dim := (Nat.succ_mul _ _).symm
            _ <= Y.obj.dim * Y.dual.dim := Nat.mul_le_mul_right _ hc'
        have hp2 : i.val * Y.dual.dim + l < Y.obj.dim * Y.dual.dim := by
          calc _ < i.val * Y.dual.dim + Y.dual.dim := Nat.add_lt_add_left hl _
            _ = (i.val + 1) * Y.dual.dim := (Nat.succ_mul _ _).symm
            _ <= Y.obj.dim * Y.dual.dim := Nat.mul_le_mul_right _ i.isLt
        have hd1 : (c' * Y.dual.dim + d') / Y.dual.dim = c' := by
          rw [Nat.mul_comm c' _, Nat.mul_add_div hD, Nat.div_eq_of_lt hd', Nat.add_zero]
        have hm1 : (c' * Y.dual.dim + d') % Y.dual.dim = d' := by
          rw [Nat.mul_comm c' _, Nat.mul_add_mod, Nat.mod_eq_of_lt hd']
        have hd2 : (i.val * Y.dual.dim + l) / Y.dual.dim = i.val := by
          rw [Nat.mul_comm i.val _, Nat.mul_add_div hD, Nat.div_eq_of_lt hl, Nat.add_zero]
        have hm2 : (i.val * Y.dual.dim + l) % Y.dual.dim = l := by
          rw [Nat.mul_comm i.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
        unfold pb9 pc7; simp only [hp1, hp2, and_self, ↓reduceIte, hd1, hm1, hd2, hm2]
        calc pa9 (pa9 (v (c' * Y.dual.dim + d')) (pa9 (Y.obj.act g c' i.val) (Y.dual.act g d' l))) (Y.ev.mat (l * Y.obj.dim + j.val) 0)
            = pa9 (pa9 (pa9 (v (c' * Y.dual.dim + d')) (Y.obj.act g c' i.val)) (Y.dual.act g d' l)) (Y.ev.mat (l * Y.obj.dim + j.val) 0) := by
              rw [<- pc0 (v _)]
          _ = pa9 (pa9 (Y.obj.act g c' i.val) (v (c' * Y.dual.dim + d'))) (pa9 (Y.dual.act g d' l) (Y.ev.mat (l * Y.obj.dim + j.val) 0)) := by
              rw [pi5 (v _) (Y.obj.act g c' i.val), pc0]
    _ = pb1 Y.obj.dim (fun c' => pb1 Y.dual.dim (fun d' =>
          pa9 (pa9 (pc7 (Y.obj.act g) i.val c') (v (c' * Y.dual.dim + d')))
            (pb1 Y.dual.dim (fun l => pa9 (Y.dual.act g d' l) (Y.ev.mat (l * Y.obj.dim + j.val) 0))))) := by
        rw [pf1]; apply pa3; intro c' _
        rw [pf1]; apply pa3; intro d' _; rw [pc2]
    _ = pb1 Y.obj.dim (fun c' => pb1 Y.dual.dim (fun d' => pb1 Y.obj.dim (fun j' =>
          pa9 (pa9 (pc7 (Y.obj.act g) i.val c') (pa9 (v (c' * Y.dual.dim + d')) (Y.ev.mat (d' * Y.obj.dim + j') 0)))
            (pc7 (Y.obj.act g) j' j.val)))) := by
        apply pa3; intro c' _; apply pa3; intro d' hd'
        rw [hev_step d' j.val hd' j.isLt, <- pc2]
        apply pa3; intro j' _
        rw [<- pc0, pc0 (pc7 _ _ _)]
    _ = pb1 Y.obj.dim (fun c' => pb1 Y.obj.dim (fun j' => pb1 Y.dual.dim (fun d' =>
          pa9 (pa9 (pc7 (Y.obj.act g) i.val c') (pa9 (v (c' * Y.dual.dim + d')) (Y.ev.mat (d' * Y.obj.dim + j') 0)))
            (pc7 (Y.obj.act g) j' j.val)))) := by
        apply pa3; intro c' _; exact pf1 _ _ _
    _ = pb1 Y.obj.dim (fun j' => pa9
          (pb1 Y.obj.dim (fun c' => pa9 (pc7 (Y.obj.act g) i.val c')
            (if c' < Y.obj.dim /\ j' < Y.obj.dim then
              pb1 Y.dual.dim (fun d' => pa9 (v (c' * Y.dual.dim + d')) (Y.ev.mat (d' * Y.obj.dim + j') 0)) else .z0)))
          (pc7 (Y.obj.act g) j' j.val)) := by
        rw [pf1]; apply pa3; intro j' hj'
        rw [<- pd7]; apply pa3; intro c' hc'
        simp only [hc', hj', and_self, ↓reduceIte]
        rw [pd7, pc2]
private theorem pk9 :
    ¬ BrauerEquiv (pa5 pb3) pd0 (unitAlgData (pa5 pb3)) := by
  intro ⟨X, Y, ⟨e0⟩⟩
  let e : AlgIso (pa5 pb3) (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X))
      (endAlgData (pa5 pb3) Y) :=
    pg0 e0 (pj3 (pa5 pb3) (endAlgData (pa5 pb3) Y))
  let n := X.obj.dim
  let m := Y.obj.dim
  let dX := X.obj.dim * X.dual.dim
  have hn : 0 < n := X.obj.pos
  have hdX : 0 < dX := Nat.mul_pos X.obj.pos X.dual.pos
  let encQ (q : Fin 4 -> Mat) : Nat -> F3 :=
    fun p => if hp : p < 4 * dX then
      pm8 X (q ⟨p / dX, Nat.div_lt_of_lt_mul (Nat.mul_comm 4 dX ▸ hp)⟩) (p % dX)
    else .z0
  let decQ (v : Nat -> F3) (a : Fin 4) : Mat :=
    pg7 X (fun r => v (a.val * dX + r))
  have hdec_bnd : ∀ v a, pd3 n n (decQ v a) := fun v a => pd9 X _
  have hdec_enc : ∀ (q : Fin 4 -> Mat) (hq : ∀ a, pd3 n n (q a)) (a : Fin 4), decQ (encQ q) a = q a := by
    intro q hq a
    have hfun : ∀ r, r < dX -> encQ q (a.val * dX + r) = pm8 X (q a) r := by
      intro r hr
      have hlt : a.val * dX + r < 4 * dX := by
        calc _ < a.val * dX + dX := Nat.add_lt_add_left hr _
          _ = (a.val + 1) * dX := (Nat.succ_mul _ _).symm
          _ <= 4 * dX := Nat.mul_le_mul_right _ a.isLt
      have hd : (a.val * dX + r) / dX = a.val := by
        rw [Nat.mul_comm a.val _, Nat.mul_add_div hdX, Nat.div_eq_of_lt hr, Nat.add_zero]
      have hm : (a.val * dX + r) % dX = r := by
        rw [Nat.mul_comm a.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      dsimp only [encQ]; rw [dif_pos hlt]
      have hfin : (⟨(a.val * dX + r) / dX, Nat.div_lt_of_lt_mul (Nat.mul_comm 4 dX ▸ hlt)⟩ : Fin 4) = a :=
        Fin.ext hd
      rw [hfin, hm]
    dsimp only [decQ]
    have hcongr : pg7 X (fun r => encQ q (a.val * dX + r)) = pg7 X (pm8 X (q a)) := by
      apply pb6 (pd9 X _) (pd9 X _)
      intro i j; unfold pg7; simp only [i.isLt, j.isLt, and_self, ↓reduceIte]
      apply pa3; intro l hl
      have hlt : i.val * X.dual.dim + l < dX := by
        calc _ < i.val * X.dual.dim + X.dual.dim := Nat.add_lt_add_left hl _
          _ = (i.val + 1) * X.dual.dim := (Nat.succ_mul _ _).symm
          _ <= X.obj.dim * X.dual.dim := Nat.mul_le_mul_right _ i.isLt
      rw [hfun _ hlt]
    rw [hcongr, ps2 X (q a) (hq a)]
  have henc_dec : ∀ (v : Nat -> F3) (p : Nat), p < 4 * dX -> encQ (decQ v) p = v p := by
    intro v p hp
    dsimp only [encQ, decQ]; rw [dif_pos hp]
    rw [pl8 X _ (Nat.mod_lt p hdX)]
    congr 1; rw [Nat.mul_comm (p / dX), Nat.div_add_mod]
  let qMul (q r : Fin 4 -> Mat) (c : Fin 4) : Mat :=
    fun i j => pb1 4 (fun a => pb1 4 (fun b =>
      pa9 (pa2 a b c.val)
        (if ha : a < 4 then if hb : b < 4 then pb2 n (q ⟨a, ha⟩) (r ⟨b, hb⟩) i j else .z0 else .z0)))
  have hdec_mul : ∀ (v w : Nat -> F3) (c : Fin 4), decQ (pl2 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)) v w) c =
      qMul (decQ v) (decQ w) c := by
    intro v w c
    apply pb6 (hdec_bnd _ c) (by
      intro i j h; dsimp only [qMul]
      apply pd5; intro a ha; apply pd5; intro b hb
      rw [dif_pos ha, dif_pos hb, pa4 (hdec_bnd v ⟨a, ha⟩) (hdec_bnd w ⟨b, hb⟩) i j h, pc6])
    intro i j
    dsimp only [decQ, qMul]
    have hmul_c : ∀ p, p < dX →
        pl2 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)) v w (c.val * dX + p) =
        pb1 4 (fun a => pb1 4 (fun b =>
          pa9 (pa2 a b c.val)
            (pl2 (endAlgData (pa5 pb3) X) (fun r => v (a * dX + r)) (fun s => w (b * dX + s)) p))) := by
      intro p hp
      unfold pl2
      change pb1 (4 * dX) (fun x => pb1 (4 * dX) (fun y =>
        pa9 (pa9 (v x) (w y))
          ((algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).mul.mat (x * (4 * dX) + y) (c.val * dX + p)))) = _
      rw [ph0 4 dX]
      apply pa3; intro a ha
      calc _ = pb1 dX (fun r => pb1 4 (fun b => pb1 dX (fun s =>
          pa9 (pa2 a b c.val)
            (pa9 (pa9 (v (a * dX + r)) (w (b * dX + s))) ((endAlgData (pa5 pb3) X).mul.mat (r * dX + s) p))))) := by
            apply pa3; intro r hr
            rw [ph0 4 dX]
            apply pa3; intro b hb
            apply pa3; intro s hs
            have he := pn1 pd0 (endAlgData (pa5 pb3) X) ha hr hb hs c.isLt hp
            dsimp only [pd0, pm7, pj6] at he
            have hab16 : a * 4 + b < 16 := by omega
            have hd4 : (a * 4 + b) / 4 = a := by omega
            have hm4 : (a * 4 + b) % 4 = b := by omega
            simp only [hab16, c.isLt, and_self, ↓reduceIte, hd4, hm4] at he
            rw [show (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).mul.mat
                ((a * dX + r) * (4 * dX) + (b * dX + s)) (c.val * dX + p) =
                pa9 (pa2 a b c.val) ((endAlgData (pa5 pb3) X).mul.mat (r * dX + s) p) from he]
            rw [<- pc0, pi5 (pa9 _ _) (pa2 a b c.val), pc0]
        _ = _ := by
            rw [pf1]; apply pa3; intro b _
            change pb1 dX (fun r => pb1 dX (fun s => pa9 (pa2 a b c.val) _)) =
              pa9 (pa2 a b c.val) (pb1 dX (fun r => pb1 dX (fun s => _)))
            rw [<- pc2]; apply pa3; intro r _; rw [<- pc2]; rfl
    unfold pg7
    change (if i.val < X.obj.dim /\ j.val < X.obj.dim then _ else F3.z0) = _
    rw [if_pos ⟨i.isLt, j.isLt⟩]
    calc pb1 X.dual.dim (fun l => pa9
          (pl2 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)) v w (c.val * dX + (i.val * X.dual.dim + l)))
          (X.ev.mat (l * X.obj.dim + j.val) 0))
        = pb1 X.dual.dim (fun l => pa9
            (pb1 4 (fun a => pb1 4 (fun b => pa9 (pa2 a b c.val)
              (pl2 (endAlgData (pa5 pb3) X) (fun r => v (a * dX + r)) (fun s => w (b * dX + s)) (i.val * X.dual.dim + l)))))
            (X.ev.mat (l * X.obj.dim + j.val) 0)) := by
          apply pa3; intro l hl
          have hlt : i.val * X.dual.dim + l < dX := by
            calc _ < i.val * X.dual.dim + X.dual.dim := Nat.add_lt_add_left hl _
              _ = (i.val + 1) * X.dual.dim := (Nat.succ_mul _ _).symm
              _ <= X.obj.dim * X.dual.dim := Nat.mul_le_mul_right _ i.isLt
          rw [hmul_c _ hlt]
      _ = pb1 X.dual.dim (fun l => pb1 4 (fun a => pb1 4 (fun b =>
            pa9 (pa2 a b c.val)
              (pa9 (pl2 (endAlgData (pa5 pb3) X) (fun r => v (a * dX + r)) (fun s => w (b * dX + s)) (i.val * X.dual.dim + l))
                (X.ev.mat (l * X.obj.dim + j.val) 0))))) := by
          apply pa3; intro l _
          rw [<- pd7]; apply pa3; intro a _
          rw [<- pd7]; apply pa3; intro b _; exact pc0 _ _ _
      _ = pb1 4 (fun a => pb1 4 (fun b => pa9 (pa2 a b c.val)
            (pg7 X (pl2 (endAlgData (pa5 pb3) X) (fun r => v (a * dX + r)) (fun s => w (b * dX + s))) i.val j.val))) := by
          rw [pf1]; apply pa3; intro a _
          rw [pf1]; apply pa3; intro b _
          unfold pg7
          have hif : (if i.val < X.obj.dim /\ j.val < X.obj.dim then
              pb1 X.dual.dim (fun l => pa9 (pl2 (endAlgData (pa5 pb3) X) (fun r => v (a * dX + r)) (fun s => w (b * dX + s)) (i.val * X.dual.dim + l))
                (X.ev.mat (l * X.obj.dim + j.val) 0)) else .z0) =
              pb1 X.dual.dim (fun l => pa9 (pl2 (endAlgData (pa5 pb3) X) (fun r => v (a * dX + r)) (fun s => w (b * dX + s)) (i.val * X.dual.dim + l))
                (X.ev.mat (l * X.obj.dim + j.val) 0)) := if_pos ⟨i.isLt, j.isLt⟩
          rw [hif, <- pc2]
      _ = _ := by
          apply pa3; intro a ha; apply pa3; intro b hb
          rw [dif_pos ha, dif_pos hb, pr3 X]; rfl
  have hdec_act : ∀ (g : pb3.Carrier) (v : Nat -> F3) (a : Fin 4), decQ (pp4 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).obj g v) a =
      pc8 (pn2 g a.val) (pb2 n (pb2 n (pc7 (X.obj.act g)) (decQ v a)) (pc7 (X.obj.act g))) := by
    intro g v a
    have hact_a : ∀ r, r < dX →
        pp4 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).obj g v (a.val * dX + r) =
        pa9 (pn2 g a.val) (pp4 (endAlgData (pa5 pb3) X).obj g (fun s => v (a.val * dX + s)) r) := by
      intro r hr
      unfold pp4
      change pb1 (4 * dX) (fun p => pa9 (v p)
        (pb9 4 4 dX dX (po7 g) ((endAlgData (pa5 pb3) X).obj.act g) p (a.val * dX + r))) = _
      rw [ph0 4 dX]
      calc pb1 4 (fun a' => pb1 dX (fun s => _))
          = pb1 4 (fun a' => if a' == a.val then
              pa9 (pn2 g a.val) (pb1 dX (fun s => pa9 (v (a.val * dX + s)) ((endAlgData (pa5 pb3) X).obj.act g s r)))
            else .z0) := by
            apply pa3; intro a' ha'
            have har : a.val * dX + r < 4 * dX := by
              calc _ < a.val * dX + dX := Nat.add_lt_add_left hr _
                _ = (a.val + 1) * dX := (Nat.succ_mul _ _).symm
                _ <= 4 * dX := Nat.mul_le_mul_right _ a.isLt
            have hda : (a.val * dX + r) / dX = a.val := by
              rw [Nat.mul_comm a.val _, Nat.mul_add_div hdX, Nat.div_eq_of_lt hr, Nat.add_zero]
            have hma : (a.val * dX + r) % dX = r := by
              rw [Nat.mul_comm a.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
            by_cases haa : a' = a.val
            . subst haa; simp only [beq_self_eq_true, ↓reduceIte, <- pc2]
              apply pa3; intro s hs
              have has : a.val * dX + s < 4 * dX := by
                calc _ < a.val * dX + dX := Nat.add_lt_add_left hs _
                  _ = (a.val + 1) * dX := (Nat.succ_mul _ _).symm
                  _ <= 4 * dX := Nat.mul_le_mul_right _ ha'
              have hds : (a.val * dX + s) / dX = a.val := by
                rw [Nat.mul_comm a.val _, Nat.mul_add_div hdX, Nat.div_eq_of_lt hs, Nat.add_zero]
              have hms : (a.val * dX + s) % dX = s := by
                rw [Nat.mul_comm a.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
              unfold pb9 po7
              rw [if_pos ⟨has, har⟩, hds, hms, hda, hma, if_pos ⟨ha', beq_self_eq_true _⟩]
              rw [<- pc0, pi5 (v _) (pn2 g _), pc0]
            . simp only [beq_false_of_ne haa, Bool.false_eq_true, ↓reduceIte]
              apply pd5; intro s hs
              have has : a' * dX + s < 4 * dX := by
                calc _ < a' * dX + dX := Nat.add_lt_add_left hs _
                  _ = (a' + 1) * dX := (Nat.succ_mul _ _).symm
                  _ <= 4 * dX := Nat.mul_le_mul_right _ ha'
              have hds : (a' * dX + s) / dX = a' := by
                rw [Nat.mul_comm a' _, Nat.mul_add_div hdX, Nat.div_eq_of_lt hs, Nat.add_zero]
              unfold pb9 po7
              rw [if_pos ⟨has, har⟩, hds, hda, if_neg (fun h => haa (beq_iff_eq.mp h.2)), pc5, pc6]
        _ = _ := pe5 4 a.val a.isLt _
    dsimp only [decQ]
    rw [<- pt9 X g (fun s => v (a.val * dX + s))]
    apply pb6 (pd9 X _) (pg5 _ (pd9 X _))
    intro i j; unfold pg7 pc8; simp only [i.isLt, j.isLt, and_self, ↓reduceIte, <- pc2]
    apply pa3; intro l hl
    have hlt : i.val * X.dual.dim + l < dX := by
      calc _ < i.val * X.dual.dim + X.dual.dim := Nat.add_lt_add_left hl _
        _ = (i.val + 1) * X.dual.dim := (Nat.succ_mul _ _).symm
        _ <= X.obj.dim * X.dual.dim := Nat.mul_le_mul_right _ i.isLt
    rw [hact_a _ hlt, pc0]
  have hdec_unit : ∀ a : Fin 4, decQ (fun p => (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).unit.mat 0 p) a =
      if a.val == 0 then pd1 n else fun _ _ => .z0 := by
    intro a
    dsimp only [decQ]
    have hu_a : ∀ r, r < dX →
        (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).unit.mat 0 (a.val * dX + r) =
        if a.val == 0 then (endAlgData (pa5 pb3) X).unit.mat 0 r else .z0 := by
      intro r hr
      change pb2 1 (pd1 1) (pb9 1 4 1 dX pm4 (endAlgData (pa5 pb3) X).unit.mat) 0 (a.val * dX + r) = _
      have hK : pd3 1 (4 * dX) (pb9 1 4 1 dX pm4 (endAlgData (pa5 pb3) X).unit.mat) :=
        pa8 1 4 1 dX pm4 (endAlgData (pa5 pb3) X).unit.mat
      rw [pa7 hK]
      have har : a.val * dX + r < 4 * dX := by
        calc _ < a.val * dX + dX := Nat.add_lt_add_left hr _
          _ = (a.val + 1) * dX := (Nat.succ_mul _ _).symm
          _ <= 4 * dX := Nat.mul_le_mul_right _ a.isLt
      have hda : (a.val * dX + r) / dX = a.val := by
        rw [Nat.mul_comm a.val _, Nat.mul_add_div hdX, Nat.div_eq_of_lt hr, Nat.add_zero]
      have hma : (a.val * dX + r) % dX = r := by
        rw [Nat.mul_comm a.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      unfold pb9 pm4
      rw [if_pos ⟨Nat.zero_lt_one, har⟩, Nat.zero_div, Nat.zero_mod, hda, hma]
      by_cases ha0 : a.val = 0
      . rw [ha0]; simp only [beq_self_eq_true, and_self, ↓reduceIte, pg4]
      . simp only [beq_false_of_ne ha0, Bool.false_eq_true, and_false, ↓reduceIte, pc5]
    by_cases ha0 : a.val = 0
    . rw [if_pos (beq_iff_eq.mpr ha0)]
      rw [<- pw3 X]
      apply pb6 (pd9 X _) (pd9 X _)
      intro i j; unfold pg7; simp only [i.isLt, j.isLt, and_self, ↓reduceIte]
      apply pa3; intro l hl
      have hlt : i.val * X.dual.dim + l < dX := by
        calc _ < i.val * X.dual.dim + X.dual.dim := Nat.add_lt_add_left hl _
          _ = (i.val + 1) * X.dual.dim := (Nat.succ_mul _ _).symm
          _ <= X.obj.dim * X.dual.dim := Nat.mul_le_mul_right _ i.isLt
      rw [hu_a _ hlt, ha0]; rfl
    . simp only [beq_false_of_ne ha0, Bool.false_eq_true, ↓reduceIte]
      apply pb6 (pd9 X _) (fun _ _ _ => rfl)
      intro i j; unfold pg7; simp only [i.isLt, j.isLt, and_self, ↓reduceIte]
      apply pd5; intro l hl
      have hlt : i.val * X.dual.dim + l < dX := by
        calc _ < i.val * X.dual.dim + X.dual.dim := Nat.add_lt_add_left hl _
          _ = (i.val + 1) * X.dual.dim := (Nat.succ_mul _ _).symm
          _ <= X.obj.dim * X.dual.dim := Nat.mul_le_mul_right _ i.isLt
      rw [hu_a _ hlt]; simp [beq_false_of_ne ha0, pc5]
  let g1 : pb3.Carrier := (true, false)
  let A1 : Mat := pc7 (Y.obj.act g1)
  have hA1_bnd : pd3 m m A1 := pl0 (Y.obj.act_bounded g1)
  have hA1_sq : pb2 m A1 A1 = pd1 m := pu5 Y.obj g1
  let uVec : Nat -> F3 := pk4 e.inv (pm8 Y A1)
  let u : Fin 4 -> Mat := decQ uVec
  have hu_bnd : ∀ a, pd3 n n (u a) := fun a => hdec_bnd uVec a
  have he_uVec : ∀ p, p < Y.obj.dim * Y.dual.dim -> pk4 e.hom uVec p = pm8 Y A1 p := by
    intro p hp; dsimp only [uVec]
    rw [pq1 (f := e.inv) (g := e.hom), e.inv_hom]
    exact pt4 (endAlgData (pa5 pb3) Y).obj (pm8 Y A1) hp
  have hend_uVec : pg7 Y (pk4 e.hom uVec) = A1 := by
    have hc : pg7 Y (pk4 e.hom uVec) = pg7 Y (pm8 Y A1) := by
      apply pb6 (pd9 Y _) (pd9 Y _)
      intro i j; unfold pg7; simp only [i.isLt, j.isLt, and_self, ↓reduceIte]
      apply pa3; intro l hl
      have hlt : i.val * Y.dual.dim + l < Y.obj.dim * Y.dual.dim := by
        calc _ < i.val * Y.dual.dim + Y.dual.dim := Nat.add_lt_add_left hl _
          _ = (i.val + 1) * Y.dual.dim := (Nat.succ_mul _ _).symm
          _ <= Y.obj.dim * Y.dual.dim := Nat.mul_le_mul_right _ i.isLt
      rw [he_uVec _ hlt]
    rw [hc, ps2 Y A1 hA1_bnd]
  have hu_sq : ∀ c : Fin 4, qMul u u c = if c.val == 0 then pd1 n else fun _ _ => .z0 := by
    intro c
    rw [<- hdec_mul uVec uVec c, <- hdec_unit c]
    have hv_eq : ∀ p, p < 4 * dX →
        pl2 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)) uVec uVec p =
        (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).unit.mat 0 p := by
      intro p hp
      have h1 : pk4 e.inv (pk4 e.hom (pl2 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)) uVec uVec)) p =
          pl2 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)) uVec uVec p := by
        rw [pq1 (f := e.hom) (g := e.inv), e.hom_inv]
        exact pt4 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).obj _ hp
      have h2 : pk4 e.inv (pk4 e.hom (fun a => (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).unit.mat 0 a)) p =
          (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).unit.mat 0 p := by
        rw [pq1 (f := e.hom) (g := e.inv), e.hom_inv]
        exact pt4 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).obj _ hp
      rw [<- h1, <- h2]
      apply pa3; intro q hq
      congr 1
      rw [pw6 e uVec uVec q, pA8 e q]
      have hEm : pg7 Y (pl2 (endAlgData (pa5 pb3) Y) (pk4 e.hom uVec) (pk4 e.hom uVec)) =
          pg7 Y (fun r => (endAlgData (pa5 pb3) Y).unit.mat 0 r) := by
        rw [pr3 Y, hend_uVec, hA1_sq, pw3 Y]
      have hmt := congrFun (congrArg (pm8 Y) hEm) q
      rw [pl8 Y _ hq, pl8 Y _ hq] at hmt
      exact hmt
    dsimp only [decQ]
    apply pb6 (pd9 X _) (pd9 X _)
    intro i j; unfold pg7; simp only [i.isLt, j.isLt, and_self, ↓reduceIte]
    apply pa3; intro l hl
    have hlt : c.val * dX + (i.val * X.dual.dim + l) < 4 * dX := by
      have h1 : i.val * X.dual.dim + l < dX := by
        calc _ < i.val * X.dual.dim + X.dual.dim := Nat.add_lt_add_left hl _
          _ = (i.val + 1) * X.dual.dim := (Nat.succ_mul _ _).symm
          _ <= X.obj.dim * X.dual.dim := Nat.mul_le_mul_right _ i.isLt
      calc _ < c.val * dX + dX := Nat.add_lt_add_left h1 _
        _ = (c.val + 1) * dX := (Nat.succ_mul _ _).symm
        _ <= 4 * dX := Nat.mul_le_mul_right _ c.isLt
    rw [hv_eq _ hlt]
  have hu_conj : ∀ (q : Fin 4 -> Mat) (hq : ∀ a, pd3 n n (q a)) (c : Fin 4), qMul u q c =
      qMul (fun a => pc8 (pn2 g1 a.val)
        (pb2 n (pb2 n (pc7 (X.obj.act g1)) (q a)) (pc7 (X.obj.act g1)))) u c := by
    intro q hq c
    let v := encQ q
    have hdv : ∀ a, decQ v a = q a := fun a => hdec_enc q hq a
    have hL : qMul u q c = decQ (pl2 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)) uVec v) c := by
      rw [hdec_mul uVec v c]; dsimp only [qMul]; funext i j
      apply pa3; intro a ha; apply pa3; intro b hb
      rw [dif_pos ha, dif_pos hb, dif_pos ha, dif_pos hb, hdv ⟨b, hb⟩]
    have hR : qMul (fun a => pc8 (pn2 g1 a.val)
          (pb2 n (pb2 n (pc7 (X.obj.act g1)) (q a)) (pc7 (X.obj.act g1)))) u c =
        decQ (pl2 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X))
          (pp4 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).obj g1 v) uVec) c := by
      rw [hdec_mul _ uVec c]; dsimp only [qMul]; funext i j
      apply pa3; intro a ha; apply pa3; intro b hb
      rw [dif_pos ha, dif_pos hb, dif_pos ha, dif_pos hb, hdec_act g1 v ⟨a, ha⟩, hdv ⟨a, ha⟩]
    rw [hL, hR]
    have hv_eq : ∀ p, p < 4 * dX →
        pl2 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)) uVec v p =
        pl2 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X))
          (pp4 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).obj g1 v) uVec p := by
      intro p hp
      have h1 : pk4 e.inv (pk4 e.hom (pl2 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)) uVec v)) p =
          pl2 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)) uVec v p := by
        rw [pq1 (f := e.hom) (g := e.inv), e.hom_inv]
        exact pt4 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).obj _ hp
      have h2 : pk4 e.inv (pk4 e.hom (pl2 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X))
            (pp4 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).obj g1 v) uVec)) p =
          pl2 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X))
            (pp4 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).obj g1 v) uVec p := by
        rw [pq1 (f := e.hom) (g := e.inv), e.hom_inv]
        exact pt4 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).obj _ hp
      rw [<- h1, <- h2]
      apply pa3; intro r hr
      congr 1
      rw [pw6 e uVec v r, pw6 e _ uVec r]
      have heqv : pk4 e.hom (pp4 (algTensorData (pa5 pb3) pd0 (endAlgData (pa5 pb3) X)).obj g1 v) =
          pp4 (endAlgData (pa5 pb3) Y).obj g1 (pk4 e.hom v) :=
        funext fun s => pA4 e.hom g1 v s
      rw [heqv]
      have hEm : pg7 Y (pl2 (endAlgData (pa5 pb3) Y) (pk4 e.hom uVec) (pk4 e.hom v)) =
          pg7 Y (pl2 (endAlgData (pa5 pb3) Y) (pp4 (endAlgData (pa5 pb3) Y).obj g1 (pk4 e.hom v)) (pk4 e.hom uVec)) := by
        rw [pr3 Y, pr3 Y, pt9 Y g1, hend_uVec]
        rw [pj0 m m, hA1_sq, pb7 (pa4 hA1_bnd (pd9 Y _))]
      have hmt := congrFun (congrArg (pm8 Y) hEm) r
      rw [pl8 Y _ hr, pl8 Y _ hr] at hmt
      exact hmt
    dsimp only [decQ]
    apply pb6 (pd9 X _) (pd9 X _)
    intro i j; unfold pg7; simp only [i.isLt, j.isLt, and_self, ↓reduceIte]
    apply pa3; intro l hl
    have hlt : c.val * dX + (i.val * X.dual.dim + l) < 4 * dX := by
      have h1 : i.val * X.dual.dim + l < dX := by
        calc _ < i.val * X.dual.dim + X.dual.dim := Nat.add_lt_add_left hl _
          _ = (i.val + 1) * X.dual.dim := (Nat.succ_mul _ _).symm
          _ <= X.obj.dim * X.dual.dim := Nat.mul_le_mul_right _ i.isLt
      calc _ < c.val * dX + dX := Nat.add_lt_add_left h1 _
        _ = (c.val + 1) * dX := (Nat.succ_mul _ _).symm
        _ <= 4 * dX := Nat.mul_le_mul_right _ c.isLt
    rw [hv_eq _ hlt]
  let bas (k : Fin 4) (M : Mat) : Fin 4 -> Mat := fun a => if a == k then M else fun _ _ => .z0
  have hbas_bnd : ∀ k M, pd3 n n M -> ∀ a, pd3 n n (bas k M a) := by
    intro k M hM a; dsimp only [bas]; split
    . exact hM
    . intro _ _ _; rfl
  have hqMul_right_bas : ∀ (q : Fin 4 -> Mat) (k : Fin 4) (M : Mat) (c : Fin 4), qMul q (bas k M) c =
      fun i j => pb1 4 (fun a => pa9 (pa2 a k.val c.val)
        (if ha : a < 4 then pb2 n (q ⟨a, ha⟩) M i j else .z0)) := by
    intro q k M c; funext i j; dsimp only [qMul, bas]
    apply pa3; intro a ha
    rw [dif_pos ha]
    calc pb1 4 (fun b => _)
        = pb1 4 (fun b => if b == k.val then pa9 (pa2 a k.val c.val) (pb2 n (q ⟨a, ha⟩) M i j) else .z0) := by
          apply pa3; intro b hb
          rw [dif_pos ha, dif_pos hb]
          by_cases hbk : b = k.val
          . subst hbk
            have hfe : (⟨k.val, hb⟩ : Fin 4) = k := Fin.ext rfl
            rw [hfe]; simp
          . have hne : (⟨b, hb⟩ : Fin 4) ≠ k := fun h => hbk (congrArg Fin.val h)
            simp only [beq_false_of_ne hne, beq_false_of_ne hbk, Bool.false_eq_true, ↓reduceIte]
            have hz : pb2 n (q ⟨a, ha⟩) (fun _ _ => .z0) i j = .z0 := by
              unfold pb2; apply pd5; intro r _; exact pc6 _
            rw [hz, pc6]
      _ = _ := pe5 4 k.val k.isLt _
  have hqMul_left_bas : ∀ (k : Fin 4) (M : Mat) (q : Fin 4 -> Mat) (c : Fin 4), qMul (bas k M) q c =
      fun i j => pb1 4 (fun b => pa9 (pa2 k.val b c.val)
        (if hb : b < 4 then pb2 n M (q ⟨b, hb⟩) i j else .z0)) := by
    intro k M q c; funext i j; dsimp only [qMul, bas]
    calc pb1 4 (fun a => pb1 4 (fun b => _))
        = pb1 4 (fun a => if a == k.val then
            pb1 4 (fun b => pa9 (pa2 k.val b c.val)
              (if hb : b < 4 then pb2 n M (q ⟨b, hb⟩) i j else .z0)) else .z0) := by
          apply pa3; intro a ha
          by_cases hak : a = k.val
          . subst hak
            simp only [beq_self_eq_true, ↓reduceIte]
            apply pa3; intro b hb; rw [dif_pos ha, dif_pos hb]
          . have hne : (⟨a, ha⟩ : Fin 4) ≠ k := fun h => hak (congrArg Fin.val h)
            simp only [beq_false_of_ne hak, Bool.false_eq_true, ↓reduceIte]
            apply pd5; intro b hb; rw [dif_pos ha, dif_pos hb, if_neg (fun h => hne (beq_iff_eq.mp h))]
            have hz : pb2 n (fun _ _ => .z0) (q ⟨b, hb⟩) i j = .z0 := by
              unfold pb2; apply pd5; intro r _; exact pc5 _
            rw [hz, pc6]
      _ = _ := pe5 4 k.val k.isLt _
  have hX1_sq : pb2 n (pc7 (X.obj.act g1)) (pc7 (X.obj.act g1)) = pd1 n :=
    pu5 X.obj g1
  have hX1_bnd : pd3 n n (pc7 (X.obj.act g1)) := pl0 (X.obj.act_bounded g1)
  have htest1 : ∀ c : Fin 4, qMul u (bas 1 (pd1 n)) c = qMul (bas 1 (pc8 .z2 (pd1 n))) u c := by
    intro c
    have hc := hu_conj (bas 1 (pd1 n)) (hbas_bnd 1 _ (pa6 n)) c
    have hact1 : (fun a => pc8 (pn2 g1 a.val)
        (pb2 n (pb2 n (pc7 (X.obj.act g1)) (bas 1 (pd1 n) a)) (pc7 (X.obj.act g1)))) =
        bas 1 (pc8 .z2 (pd1 n)) := by
      funext a; dsimp only [bas]
      by_cases ha : a = 1
      . subst ha
        simp only [beq_self_eq_true, ↓reduceIte, pb7 hX1_bnd, hX1_sq]; rfl
      . simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte]
        funext i j; unfold pc8 pb2
        have hz : pb1 n (fun k => pa9 (pb1 n (fun r => pa9 (pc7 (X.obj.act g1) i r) .z0))
            (pc7 (X.obj.act g1) k j)) = .z0 := by
          apply pd5; intro k _
          rw [pd5 (fun r _ => pc6 _), pc5]
        rw [hz, pc6]
    rw [hact1] at hc; exact hc
  have hsum4 : ∀ f : Nat -> F3, pb1 4 f = pk8 (pk8 (pk8 (f 0) (f 1)) (f 2)) (f 3) := fun _ => rfl
  let pmv (a b c : Nat) : F3 :=
      match a, b, c with
      | 0, 0, 0 | 0, 1, 1 | 0, 2, 2 | 0, 3, 3
      | 1, 0, 1 | 1, 1, 0 | 2, 0, 2 | 2, 1, 3 | 2, 2, 0 | 2, 3, 1 | 3, 0, 3 | 3, 1, 2 => .z1
      | 1, 2, 3 | 1, 3, 2 | 3, 2, 1 | 3, 3, 0 => .z2
      | _, _, _ => .z0
  let hpe (a b c : Nat) (ha : a < 4 := by decide) (hb : b < 4 := by decide) (hc : c < 4 := by decide) :
      pa2 a b c = pmv a b c := by
    have hfin : ∀ (x y z : Fin 4), pa2 x.val y.val z.val = pmv x.val y.val z.val := by decide
    exact hfin ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
  have hu1_zero : u 1 = fun _ _ => .z0 := by
    have h0 := htest1 0
    rw [hqMul_right_bas, hqMul_left_bas] at h0
    funext i j
    have hij := congrFun (congrFun h0 i) j
    rw [hsum4, hsum4] at hij
    change pk8 (pk8 (pk8 (pa9 (pa2 0 1 0) (if h : 0 < 4 then pb2 n (u ⟨0, h⟩) (pd1 n) i j else .z0))
        (pa9 (pa2 1 1 0) (if h : 1 < 4 then pb2 n (u ⟨1, h⟩) (pd1 n) i j else .z0)))
        (pa9 (pa2 2 1 0) (if h : 2 < 4 then pb2 n (u ⟨2, h⟩) (pd1 n) i j else .z0)))
        (pa9 (pa2 3 1 0) (if h : 3 < 4 then pb2 n (u ⟨3, h⟩) (pd1 n) i j else .z0)) =
      pk8 (pk8 (pk8 (pa9 (pa2 1 0 0) (if h : 0 < 4 then pb2 n (pc8 .z2 (pd1 n)) (u ⟨0, h⟩) i j else .z0))
        (pa9 (pa2 1 1 0) (if h : 1 < 4 then pb2 n (pc8 .z2 (pd1 n)) (u ⟨1, h⟩) i j else .z0)))
        (pa9 (pa2 1 2 0) (if h : 2 < 4 then pb2 n (pc8 .z2 (pd1 n)) (u ⟨2, h⟩) i j else .z0)))
        (pa9 (pa2 1 3 0) (if h : 3 < 4 then pb2 n (pc8 .z2 (pd1 n)) (u ⟨3, h⟩) i j else .z0)) at hij
    rw [hpe 0 1 0, hpe 1 1 0, hpe 2 1 0, hpe 3 1 0, hpe 1 0 0, hpe 1 2 0, hpe 1 3 0] at hij
    simp only [pmv, pc5, pg4, pp0, pn8, show (1 : Nat) < 4 by decide, ↓reduceDIte] at hij
    change pb2 n (u 1) (pd1 n) i j = pb2 n (pc8 .z2 (pd1 n)) (u 1) i j at hij
    rw [pb7 (hu_bnd 1), pf3, pa7 (hu_bnd 1)] at hij
    unfold pc8 at hij
    cases hval : u 1 i j <;> rw [hval] at hij <;> cases hij
  have hu0_zero : u 0 = fun _ _ => .z0 := by
    have h1 := htest1 1
    rw [hqMul_right_bas, hqMul_left_bas] at h1
    funext i j
    have hij := congrFun (congrFun h1 i) j
    rw [hsum4, hsum4] at hij
    change pk8 (pk8 (pk8 (pa9 (pa2 0 1 1) (if h : 0 < 4 then pb2 n (u ⟨0, h⟩) (pd1 n) i j else .z0))
        (pa9 (pa2 1 1 1) (if h : 1 < 4 then pb2 n (u ⟨1, h⟩) (pd1 n) i j else .z0)))
        (pa9 (pa2 2 1 1) (if h : 2 < 4 then pb2 n (u ⟨2, h⟩) (pd1 n) i j else .z0)))
        (pa9 (pa2 3 1 1) (if h : 3 < 4 then pb2 n (u ⟨3, h⟩) (pd1 n) i j else .z0)) =
      pk8 (pk8 (pk8 (pa9 (pa2 1 0 1) (if h : 0 < 4 then pb2 n (pc8 .z2 (pd1 n)) (u ⟨0, h⟩) i j else .z0))
        (pa9 (pa2 1 1 1) (if h : 1 < 4 then pb2 n (pc8 .z2 (pd1 n)) (u ⟨1, h⟩) i j else .z0)))
        (pa9 (pa2 1 2 1) (if h : 2 < 4 then pb2 n (pc8 .z2 (pd1 n)) (u ⟨2, h⟩) i j else .z0)))
        (pa9 (pa2 1 3 1) (if h : 3 < 4 then pb2 n (pc8 .z2 (pd1 n)) (u ⟨3, h⟩) i j else .z0)) at hij
    rw [hpe 0 1 1, hpe 1 1 1, hpe 2 1 1, hpe 3 1 1, hpe 1 0 1, hpe 1 2 1, hpe 1 3 1] at hij
    simp only [pmv, pc5, pg4, pp0, show (0 : Nat) < 4 by decide, ↓reduceDIte] at hij
    change pb2 n (u 0) (pd1 n) i j = pb2 n (pc8 .z2 (pd1 n)) (u 0) i j at hij
    rw [pb7 (hu_bnd 0), pf3, pa7 (hu_bnd 0)] at hij
    unfold pc8 at hij
    cases hval : u 0 i j <;> rw [hval] at hij <;> cases hij
  have htest3 : ∀ c : Fin 4, qMul u (bas 3 (pd1 n)) c = qMul (bas 3 (pd1 n)) u c := by
    intro c
    have hc := hu_conj (bas 3 (pd1 n)) (hbas_bnd 3 _ (pa6 n)) c
    have hact3 : (fun a => pc8 (pn2 g1 a.val)
        (pb2 n (pb2 n (pc7 (X.obj.act g1)) (bas 3 (pd1 n) a)) (pc7 (X.obj.act g1)))) =
        bas 3 (pd1 n) := by
      funext a; dsimp only [bas]
      by_cases ha : a = 3
      . subst ha
        simp only [beq_self_eq_true, ↓reduceIte, pb7 hX1_bnd, hX1_sq]
        funext i j; unfold pc8; exact pg4 _
      . simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte]
        funext i j; unfold pc8 pb2
        have hz : pb1 n (fun k => pa9 (pb1 n (fun r => pa9 (pc7 (X.obj.act g1) i r) .z0))
            (pc7 (X.obj.act g1) k j)) = .z0 := by
          apply pd5; intro k _
          rw [pd5 (fun r _ => pc6 _), pc5]
        rw [hz, pc6]
    rw [hact3] at hc; exact hc
  have hu2_zero : u 2 = fun _ _ => .z0 := by
    have h1 := htest3 1
    rw [hqMul_right_bas, hqMul_left_bas] at h1
    funext i j
    have hij := congrFun (congrFun h1 i) j
    rw [hsum4, hsum4] at hij
    change pk8 (pk8 (pk8 (pa9 (pa2 0 3 1) (if h : 0 < 4 then pb2 n (u ⟨0, h⟩) (pd1 n) i j else .z0))
        (pa9 (pa2 1 3 1) (if h : 1 < 4 then pb2 n (u ⟨1, h⟩) (pd1 n) i j else .z0)))
        (pa9 (pa2 2 3 1) (if h : 2 < 4 then pb2 n (u ⟨2, h⟩) (pd1 n) i j else .z0)))
        (pa9 (pa2 3 3 1) (if h : 3 < 4 then pb2 n (u ⟨3, h⟩) (pd1 n) i j else .z0)) =
      pk8 (pk8 (pk8 (pa9 (pa2 3 0 1) (if h : 0 < 4 then pb2 n (pd1 n) (u ⟨0, h⟩) i j else .z0))
        (pa9 (pa2 3 1 1) (if h : 1 < 4 then pb2 n (pd1 n) (u ⟨1, h⟩) i j else .z0)))
        (pa9 (pa2 3 2 1) (if h : 2 < 4 then pb2 n (pd1 n) (u ⟨2, h⟩) i j else .z0)))
        (pa9 (pa2 3 3 1) (if h : 3 < 4 then pb2 n (pd1 n) (u ⟨3, h⟩) i j else .z0)) at hij
    rw [hpe 0 3 1, hpe 1 3 1, hpe 2 3 1, hpe 3 3 1, hpe 3 0 1, hpe 3 1 1, hpe 3 2 1] at hij
    simp only [pmv, pc5, pg4, pp0, pn8, show (2 : Nat) < 4 by decide, ↓reduceDIte] at hij
    change pb2 n (u 2) (pd1 n) i j = pa9 .z2 (pb2 n (pd1 n) (u 2) i j) at hij
    rw [pb7 (hu_bnd 2), pa7 (hu_bnd 2)] at hij
    cases hval : u 2 i j <;> rw [hval] at hij <;> cases hij
  let B : Mat := u 3
  have hB_bnd : pd3 n n B := hu_bnd 3
  have hB_sq : pb2 n B B = pc8 .z2 (pd1 n) := by
    have h0 := hu_sq 0
    funext i j
    have hij := congrFun (congrFun h0 i) j
    dsimp only [qMul] at hij
    have hq0 : pb1 4 (fun a => pb1 4 (fun b =>
        pa9 (pa2 a b 0) (if ha : a < 4 then if hb : b < 4 then pb2 n (u ⟨a, ha⟩) (u ⟨b, hb⟩) i j else .z0 else .z0))) =
        pa9 .z2 (pb2 n B B i j) := by
      have hz0 : pb2 n (u 0) (u 0) i j = .z0 := by
        rw [hu0_zero]; unfold pb2; apply pd5; intro _ _; exact pc5 _
      have hz1 : pb2 n (u 1) (u 1) i j = .z0 := by
        rw [hu1_zero]; unfold pb2; apply pd5; intro _ _; exact pc5 _
      have hz2 : pb2 n (u 2) (u 2) i j = .z0 := by
        rw [hu2_zero]; unfold pb2; apply pd5; intro _ _; exact pc5 _
      rw [hsum4]; simp only [hsum4]
      rw [hpe 0 0 0, hpe 0 1 0, hpe 0 2 0, hpe 0 3 0, hpe 1 0 0, hpe 1 1 0, hpe 1 2 0, hpe 1 3 0, hpe 2 0 0, hpe 2 1 0, hpe 2 2 0, hpe 2 3 0, hpe 3 0 0, hpe 3 1 0, hpe 3 2 0, hpe 3 3 0]
      simp only [pmv, pc5, pg4, pp0, pn8, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide, show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceDIte]
      change pk8 (pk8 (pk8 (pb2 n (u 0) (u 0) i j) (pb2 n (u 1) (u 1) i j))
        (pb2 n (u 2) (u 2) i j)) (pa9 .z2 (pb2 n B B i j)) = _
      rw [hz0, hz1, hz2, pn8, pn8, pn8]
    change pb1 4 (fun a => pb1 4 (fun b =>
      pa9 (pa2 a b 0) (if ha : a < 4 then if hb : b < 4 then pb2 n (u ⟨a, ha⟩) (u ⟨b, hb⟩) i j else .z0 else .z0))) = pd1 n i j at hij
    rw [hq0] at hij
    unfold pc8
    have hmul2 := congrArg (pa9 .z2) hij
    rw [<- pc0, show pa9 .z2 .z2 = .z1 from rfl, pg4] at hmul2
    exact hmul2
  have hXB_comm : ∀ M, pd3 n n M →
      pb2 n (pb2 n (pc7 (X.obj.act g1)) B) M =
      pb2 n M (pb2 n (pc7 (X.obj.act g1)) B) := by
    intro M hM
    have hc := hu_conj (bas 0 M) (hbas_bnd 0 M hM) 3
    have hact0 : (fun a => pc8 (pn2 g1 a.val)
        (pb2 n (pb2 n (pc7 (X.obj.act g1)) (bas 0 M a)) (pc7 (X.obj.act g1)))) =
        bas 0 (pb2 n (pb2 n (pc7 (X.obj.act g1)) M) (pc7 (X.obj.act g1))) := by
      funext a; dsimp only [bas]
      by_cases ha : a = 0
      . subst ha; simp only [beq_self_eq_true, ↓reduceIte]
        funext i j; unfold pc8; exact pg4 _
      . simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte]
        funext i j; unfold pc8 pb2
        have hz : pb1 n (fun k => pa9 (pb1 n (fun r => pa9 (pc7 (X.obj.act g1) i r) .z0))
            (pc7 (X.obj.act g1) k j)) = .z0 := by
          apply pd5; intro k _
          rw [pd5 (fun r _ => pc6 _), pc5]
        rw [hz, pc6]
    rw [hact0, hqMul_right_bas, hqMul_left_bas] at hc
    have hBM : pb2 n B M = pb2 n (pb2 n (pb2 n (pc7 (X.obj.act g1)) M) (pc7 (X.obj.act g1))) B := by
      funext i j
      have hij := congrFun (congrFun hc i) j
      rw [hsum4, hsum4] at hij
      change pk8 (pk8 (pk8 (pa9 (pa2 0 0 3) (if ha : 0 < 4 then pb2 n (u ⟨0, ha⟩) M i j else .z0))
          (pa9 (pa2 1 0 3) (if ha : 1 < 4 then pb2 n (u ⟨1, ha⟩) M i j else .z0)))
          (pa9 (pa2 2 0 3) (if ha : 2 < 4 then pb2 n (u ⟨2, ha⟩) M i j else .z0)))
          (pa9 (pa2 3 0 3) (if ha : 3 < 4 then pb2 n (u ⟨3, ha⟩) M i j else .z0)) =
        pk8 (pk8 (pk8 (pa9 (pa2 0 0 3) (if hb : 0 < 4 then pb2 n (pb2 n (pb2 n (pc7 (X.obj.act g1)) M) (pc7 (X.obj.act g1))) (u ⟨0, hb⟩) i j else .z0))
          (pa9 (pa2 0 1 3) (if hb : 1 < 4 then pb2 n (pb2 n (pb2 n (pc7 (X.obj.act g1)) M) (pc7 (X.obj.act g1))) (u ⟨1, hb⟩) i j else .z0)))
          (pa9 (pa2 0 2 3) (if hb : 2 < 4 then pb2 n (pb2 n (pb2 n (pc7 (X.obj.act g1)) M) (pc7 (X.obj.act g1))) (u ⟨2, hb⟩) i j else .z0)))
          (pa9 (pa2 0 3 3) (if hb : 3 < 4 then pb2 n (pb2 n (pb2 n (pc7 (X.obj.act g1)) M) (pc7 (X.obj.act g1))) (u ⟨3, hb⟩) i j else .z0)) at hij
      rw [hpe 0 0 3, hpe 1 0 3, hpe 2 0 3, hpe 3 0 3, hpe 0 1 3, hpe 0 2 3, hpe 0 3 3] at hij
      simp only [pmv, pc5, pg4, pp0, pn8, show (3 : Nat) < 4 by decide, ↓reduceDIte] at hij
      exact hij
    calc pb2 n (pb2 n (pc7 (X.obj.act g1)) B) M
        = pb2 n (pc7 (X.obj.act g1)) (pb2 n B M) :=
          pj0 n n _ _ _
      _ = pb2 n (pc7 (X.obj.act g1))
            (pb2 n (pb2 n (pb2 n (pc7 (X.obj.act g1)) M) (pc7 (X.obj.act g1))) B) := by
          rw [hBM]
      _ = pb2 n (pb2 n (pc7 (X.obj.act g1)) (pb2 n (pc7 (X.obj.act g1)) M))
            (pb2 n (pc7 (X.obj.act g1)) B) := by
          rw [<- pj0 n n, <- pj0 n n, pj0 n n]
      _ = pb2 n M (pb2 n (pc7 (X.obj.act g1)) B) := by
          rw [<- pj0 n n (pc7 (X.obj.act g1)) (pc7 (X.obj.act g1)) M, hX1_sq, pa7 hM]
  have hXB_sc := pw7 n hn (pb2 n (pc7 (X.obj.act g1)) B)
    (pa4 hX1_bnd hB_bnd) (fun p q _ _ => hXB_comm (ps7 n p q) (pz1 n p q))
  let lam := pb2 n (pc7 (X.obj.act g1)) B 0 0
  have hB_eq : B = pc8 lam (pc7 (X.obj.act g1)) := by
    calc B = pb2 n (pd1 n) B := (pa7 hB_bnd).symm
      _ = pb2 n (pb2 n (pc7 (X.obj.act g1)) (pc7 (X.obj.act g1))) B := by rw [hX1_sq]
      _ = pb2 n (pc7 (X.obj.act g1)) (pb2 n (pc7 (X.obj.act g1)) B) :=
          pj0 n n _ _ _
      _ = pb2 n (pc7 (X.obj.act g1)) (pc8 lam (pd1 n)) := by rw [hXB_sc]
      _ = pc8 lam (pb2 n (pc7 (X.obj.act g1)) (pd1 n)) := pe7 n _ _ _
      _ = pc8 lam (pc7 (X.obj.act g1)) := by rw [pb7 hX1_bnd]
  have hcontra : pa9 lam lam = .z2 := by
    have h00 := congrFun (congrFun hB_sq 0) 0
    rw [hB_eq, pf3, pe7, hX1_sq] at h00
    unfold pc8 pd1 at h00
    simp only [hn, beq_self_eq_true, and_self, ↓reduceIte, pk3] at h00
    exact h00
  generalize lam = l at hcontra
  cases l <;> cases hcontra
/-! ### Section 4B-3: Realizations (4), (5), and (6) -/
private theorem po5 :
    ∃ (E C : BraidedMonoidalCat) (h : BfcOver E C)
      (gE : GroupData (PicardCarrier E)) (gC : GroupData (PicardCarrier C))
      (Phi : GroupHom gE gC) (a : AzumayaObj E), IsPicardGroup E gE /\ IsPicardGroup C gC /\ IsPicardInduction h.functor gE gC Phi ∧
    Quot.mk _ a ≠ gE.one /\ SplitsIn C (mapAlgData h.functor a.alg) ∧
    Phi.InKernel (Quot.mk _ a) /\ ¬ Phi.Injective := by
  let E := pa5 pb3
  let C := pa5 pt8
  let h := pm3 py8 py6 py7 pB2
  let gE := ph8 E
  let gC := ph8 C
  have hgE : IsPicardGroup E gE := pf0 E
  have hgC : IsPicardGroup C gC := pf0 C
  let Phi := pg6 h.functor gE gC hgE hgC
  have hPhi : IsPicardInduction h.functor gE gC Phi := pj5 h.functor gE gC hgE hgC
  have hne : Quot.mk (pf7 E) pi9 ≠ gE.one := by
    intro heq
    have hbe : BrauerEquiv E pi9.alg (pk0 E).alg :=
      pl6 heq
    exact pk9 hbe
  have hsplit : SplitsIn C (mapAlgData h.functor pi9.alg) := pw1
  have hker : Phi.InKernel (Quot.mk (pf7 E) pi9) :=
    (pm2 h.functor gE gC hgE hgC pi9).2 hsplit
  have hnotinj : ¬ Phi.Injective := by
    intro hinj
    have heq : Quot.mk (pf7 E) pi9 = gE.one :=
      hinj _ _ (hker.trans Phi.map_one.symm)
    exact hne heq
  exact ⟨E, C, h, gE, gC, Phi, pi9, hgE, hgC, hPhi, hne, hsplit, hker, hnotinj⟩
private def po4 : RepObj pb3 where
  dim := 2
  pos := by decide
  act := fun _ => pd1 2
  act_bounded := fun _ => pa6 2
  act_one := rfl
  act_mul := fun _ _ => (pa7 (pa6 2)).symm
private def pq2 : DualizableObj (pa5 pb3) where
  obj := po4
  dual := po4
  ev := ⟨pA2, ph3, fun _ => by
    dsimp [pa5, pb8, pg3, po4]
    rw [pg2, pa7 ph3, pb7 ph3]⟩
  coev := ⟨py4, pi7, fun _ => by
    dsimp [pa5, pb8, pg3, po4]
    rw [pg2, pa7 pi7, pb7 pi7]⟩
  retract := ⟨pc8 .z2 pA2, pg5 .z2 ph3, fun _ => by
    dsimp [pa5, pb8, pg3, po4]
    rw [pg2, pa7 (pg5 .z2 ph3), pb7 (pg5 .z2 ph3)]⟩
  zig := pb5 (by
    apply pb6 (m := 2) (n := 2)
      (pa4 (pa6 2) (pa4 (pa8 1 4 2 2 _ _)
        (pa4 (pa6 8) (pa4 (pa8 2 2 4 1 _ _) (pa6 2)))))
      (pa6 2)
    intro i k; revert i k; decide)
  zag := pb5 (by
    apply pb6 (m := 2) (n := 2)
      (pa4 (pa6 2) (pa4 (pa8 2 2 1 4 _ _)
        (pa4 (pa6 8) (pa4 (pa8 4 1 2 2 _ _) (pa6 2)))))
      (pa6 2)
    intro i k; revert i k; decide)
  retract_coev := pb5 (by
    apply pb6 (m := 1) (n := 1)
      (pa4 pi7 (pg5 .z2 ph3))
      (pa6 1)
    intro i k; revert i k; decide)
private def px2 : pb3.Carrier -> pb3.Carrier := fun _ => pb3.one
private def pi0 :
    AlgIso (pa5 pb3)
      (mapAlgData (pf6 px2 rfl (fun _ _ => rfl)) pd0)
      (endAlgData (pa5 pb3) pq2) where
  hom := ⟨pl9, pe0, fun _ => by
    dsimp [mapAlgData, endAlgData, pf6, ph1, px2, pa5, pb8, pq2, po4, pd0]
    rw [pm7.act_one, pg2]
    change pb2 4 (pd1 4) pl9 = pb2 4 pl9 (pd1 4)
    rw [pa7 pe0, pb7 pe0]⟩
  inv := ⟨pl7, pf4, fun _ => by
    dsimp [mapAlgData, endAlgData, pf6, ph1, px2, pa5, pb8, pq2, po4, pd0]
    rw [pm7.act_one, pg2]
    change pb2 4 (pd1 4) pl7 = pb2 4 pl7 (pd1 4)
    rw [pa7 pf4, pb7 pf4]⟩
  hom_inv := pb5 (by
    apply pb6 (m := 4) (n := 4)
      (pa4 pe0 pf4)
      (pa6 4)
    intro i j; revert i j; decide)
  inv_hom := pb5 (by
    apply pb6 (m := 4) (n := 4)
      (pa4 pf4 pe0)
      (pa6 4)
    intro i j; revert i j; decide)
  map_unit := pb5 (by
    apply pb6 (m := 1) (n := 4)
      (pa4 (pa4 (pa6 1) pg9) pe0)
      pi7
    intro i j; revert i j; decide)
  map_mul := pb5 (by
    apply pb6 (m := 16) (n := 4)
      (pa4 (pa4 (pa6 16) pe6) pe0)
      (pa4 (pa8 4 4 4 4 _ _) (endAlgData (pa5 pb3) pq2).mul.bounded)
    intro i j; revert i j; decide)
private theorem po3 :
    ∃ (E C : BraidedMonoidalCat) (h : BfcOver E C)
      (gE : GroupData (PicardCarrier E)) (gC : GroupData (PicardCarrier C))
      (Phi : GroupHom gE gC), IsPicardGroup E gE /\ IsPicardGroup C gC /\ IsPicardInduction h.functor gE gC Phi ∧
    Phi.HasLeftInverse /\ Phi.Injective /\ ¬ Phi.Surjective := by
  let E := pa5 pb3
  let C := pa5 pu1
  let p1 : pu1.Carrier -> pb3.Carrier := Prod.fst
  let p2 : pu1.Carrier -> pb3.Carrier := Prod.snd
  let i1 : pb3.Carrier -> pu1.Carrier := fun g => (g, pb3.one)
  let i2 : pb3.Carrier -> pu1.Carrier := fun g => (pb3.one, g)
  have hp1_surj : ∀ g : pb3.Carrier, ∃ x : pu1.Carrier, p1 x = g := fun g => ⟨(g, pb3.one), rfl⟩
  let h : BfcOver E C := pm3 p1 rfl (fun _ _ => rfl) hp1_surj
  let F := h.functor
  let R : BraidedFunctor C E := pf6 i1 rfl (fun _ _ => rfl)
  let F2 : BraidedFunctor E C := pf6 p2 rfl (fun _ _ => rfl)
  let R2 : BraidedFunctor C E := pf6 i2 rfl (fun _ _ => rfl)
  let ret : BraidedRetraction F R := {
    eta := fun X => ⟨E.id X, E.id X, E.id_comp _, E.id_comp _⟩
    eta_nat := fun f => pb5 (by
      dsimp [E, F, h, pm3, pf6, ph1, R, pa5]
      rw [pb7 f.bounded, pa7 f.bounded])
    eta_tensor := fun X Y => pb5 (by
      dsimp [E, F, h, pm3, pf6, ph1, R, C, pa5, pb8]
      rw [pa7 (pa6 _), pa7 (pa6 _), pg2])
    eta_unit := pb5 (by
      dsimp [E, F, h, pm3, pf6, ph1, R, C, pa5, pg3]
      rw [pa7 (pa6 _), pa7 (pa6 _)])
  }
  let gE := ph8 E
  let gC := ph8 C
  have hgE : IsPicardGroup E gE := pf0 E
  have hgC : IsPicardGroup C gC := pf0 C
  let Phi := pg6 F gE gC hgE hgC
  have hPhi : IsPicardInduction F gE gC Phi := pj5 F gE gC hgE hgC
  have hsplit := pn0 F gE gC hgE hgC R ret
  have hnotsurj : ¬ Phi.Surjective := by
    intro hsurj
    let pauli2 : AzumayaObj C := pf8 F2 pi9
    rcases hsurj (Quot.mk (pf7 C) pauli2) with ⟨x, hx⟩
    let Psi : GroupHom gC gE := pg6 R gC gE hgC hgE
    have hPsi : IsPicardInduction R gC gE Psi := pj5 R gC gE hgC hgE
    have hleft : Psi.toFun (Phi.toFun x) = x := by
      refine Quot.inductionOn x (fun a => ?_)
      have h1 : Phi.toFun (Quot.mk (pf7 E) a) = Quot.mk (pf7 C) (pf8 F a) :=
        hPhi a (pf8 F a) (pc9 C _)
      have h2 : Psi.toFun (Quot.mk (pf7 C) (pf8 F a)) =
          Quot.mk (pf7 E) (pf8 R (pf8 F a)) :=
        hPsi (pf8 F a) (pf8 R (pf8 F a)) (pc9 E _)
      rw [h1, h2]
      exact pi4 (pd4 (ps9 ret a.alg))
    have hRpauli2 : Psi.toFun (Quot.mk (pf7 C) pauli2) = gE.one := by
      have hker := (pm2 R gC gE hgC hgE pauli2).2
      apply hker
      refine ⟨pq2, ⟨{
        hom := ⟨pi0.hom.mat, pi0.hom.bounded, pi0.hom.equiv⟩
        inv := ⟨pi0.inv.mat, pi0.inv.bounded, pi0.inv.equiv⟩
        hom_inv := pb5 (congrArg RepHom.mat pi0.hom_inv)
        inv_hom := pb5 (congrArg RepHom.mat pi0.inv_hom)
        map_unit := pb5 (by
          have hmu := congrArg RepHom.mat pi0.map_unit
          dsimp [mapAlgData, pf6, ph1, pa5, pg3, pauli2, pf8, R, F2, E, C, pi9, pd0, pm7] at hmu ⊢
          rw [pa7 (pa4 (pa6 1) pg9)]
          exact hmu)
        map_mul := pb5 (by
          have hmm := congrArg RepHom.mat pi0.map_mul
          dsimp [mapAlgData, pf6, ph1, pa5, pb8, pauli2, pf8, R, F2, E, C, pi9, pd0, pm7] at hmm ⊢
          rw [pa7 (pa4 (pa6 16) pe6)]
          exact hmm)
      }⟩⟩
    have hx1 : x = gE.one := by rw [<- hleft, hx, hRpauli2]
    have hp2_one : Quot.mk (pf7 C) pauli2 = gC.one := by
      rw [<- hx, hx1, Phi.map_one]
    have hbeC : BrauerEquiv C pauli2.alg (unitAlgData C) := pl6 hp2_one
    have hbeE : BrauerEquiv E (mapAlgData R2 pauli2.alg) (unitAlgData E) :=
      pe3 (po0 R2 hbeC) (pd4 (pp9 R2))
    have hpauli_eq : AlgIso E pd0 (mapAlgData R2 pauli2.alg) := {
      hom := E.id pd0.obj
      inv := E.id pd0.obj
      hom_inv := E.id_comp _
      inv_hom := E.id_comp _
      map_unit := pb5 (by
        dsimp [mapAlgData, pf6, ph1, pa5, pg3, pauli2, pf8, R2, F2, E, C, pi9, pd0, pm7]
        rw [pb7 pg9, pa7 pg9, pa7 pg9])
      map_mul := pb5 (by
        dsimp [mapAlgData, pf6, ph1, pa5, pb8, pauli2, pf8, R2, F2, E, C, pi9, pd0, pm7]
        rw [pb7 pe6, pg2, pa7 (pa4 (pa6 16) (pa4 (pa6 16) pe6)), pa7 (pa4 (pa6 16) pe6), pa7 pe6])
    }
    exact pk9 (pe3 (pd4 hpauli_eq) hbeE)
  exact ⟨E, C, h, gE, gC, Phi, hgE, hgC, hPhi, hsplit.1, hsplit.2.1, hnotsurj⟩
/-! ### Section 4B-4: Realization (6) — Genuinely Non-Symmetric, Nondegenerate BFC/E (Toric Code over Rep_{F3}(V4)) -/
private def pk6 (a b : Bool × Bool) : Bool × Bool := (xor a.1 b.1, xor a.2 b.2)
private def pe9 (a b : Bool × Bool) : F3 :=
  if a.1 && b.2 then .z2 else .z1
private theorem px5 (a b : Bool × Bool) : pa9 (pe9 a b) (pe9 a b) = .z1 := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
private theorem pv7 (a b c : Bool × Bool) :
    pe9 (pk6 a b) c = pa9 (pe9 a c) (pe9 b c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  cases a1 <;> cases b1 <;> cases c2 <;> rfl
private theorem pv1 (a b c : Bool × Bool) :
    pe9 a (pk6 b c) = pa9 (pe9 a b) (pe9 a c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  cases a1 <;> cases b2 <;> cases c2 <;> rfl
private theorem pu6 (a b c : Bool × Bool) :
    pk6 (pk6 a b) c = pk6 a (pk6 b c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
private theorem pv8 (a b : Bool × Bool) : pk6 a b = pk6 b a := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
private theorem pr0 (a : Bool × Bool) : pk6 (false, false) a = a := by
  rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
private theorem pq3 (a : Bool × Bool) : pk6 a (false, false) = a := by
  rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
private structure ToricHom (X Y : (Bool × Bool) × RepObj pb3) where
  rep : RepHom pb3 X.2 Y.2
  grade : X.1 ≠ Y.1 -> rep.mat = fun _ _ => .z0
private theorem pe4 {X Y : (Bool × Bool) × RepObj pb3} {f g : ToricHom X Y}
    (h : f.rep.mat = g.rep.mat) : f = g := by
  cases f; cases g; simp only [ToricHom.mk.injEq]; exact pb5 h
private def pc1 : BraidedMonoidalCat where
  Obj := (Bool × Bool) × RepObj pb3
  Hom := ToricHom
  id := fun X => ⟨(pa5 pb3).id X.2, fun h => (h rfl).elim⟩
  comp := fun {X Y Z} f g =>
    ⟨(pa5 pb3).comp f.rep g.rep, fun hxz => by
      by_cases hxy : X.1 = Y.1
      . have hyz : Y.1 ≠ Z.1 := fun h => hxz (hxy.trans h)
        dsimp [pa5]; rw [g.grade hyz]
        funext i j; unfold pb2; apply pd5; intro _ _; exact pc6 _
      . dsimp [pa5]; rw [f.grade hxy]
        funext i j; unfold pb2; apply pd5; intro _ _; exact pc5 _⟩
  comp_assoc := fun f g h => pe4 (congrArg RepHom.mat ((pa5 pb3).comp_assoc f.rep g.rep h.rep))
  id_comp := fun f => pe4 (congrArg RepHom.mat ((pa5 pb3).id_comp f.rep))
  comp_id := fun f => pe4 (congrArg RepHom.mat ((pa5 pb3).comp_id f.rep))
  tensorObj := fun X Y => (pk6 X.1 Y.1, pb8 X.2 Y.2)
  tensorUnit := ((false, false), pg3 pb3)
  tensorHom := fun {X1 Y1 X2 Y2} f g =>
    ⟨(pa5 pb3).tensorHom f.rep g.rep, fun hne => by
      by_cases h1 : X1.1 = Y1.1
      . have h2 : X2.1 ≠ Y2.1 := fun h => hne (by rw [h1, h])
        dsimp [pa5]; rw [g.grade h2]
        funext i j; unfold pb9; split
        . exact pc6 _
        . rfl
      . dsimp [pa5]; rw [f.grade h1]
        funext i j; unfold pb9; split
        . exact pc5 _
        . rfl⟩
  tensor_id := fun X Y => pe4 (congrArg RepHom.mat ((pa5 pb3).tensor_id X.2 Y.2))
  tensor_comp := fun f1 g1 f2 g2 =>
    pe4 (congrArg RepHom.mat ((pa5 pb3).tensor_comp f1.rep g1.rep f2.rep g2.rep))
  assoc := fun X Y Z => ⟨(pa5 pb3).assoc X.2 Y.2 Z.2, fun h => (h (pu6 X.1 Y.1 Z.1)).elim⟩
  assocInv := fun X Y Z => ⟨(pa5 pb3).assocInv X.2 Y.2 Z.2, fun h => (h (pu6 X.1 Y.1 Z.1).symm).elim⟩
  assoc_inv_left := fun X Y Z => pe4 (congrArg RepHom.mat ((pa5 pb3).assoc_inv_left X.2 Y.2 Z.2))
  assoc_inv_right := fun X Y Z => pe4 (congrArg RepHom.mat ((pa5 pb3).assoc_inv_right X.2 Y.2 Z.2))
  assoc_nat := fun f g h => pe4 (congrArg RepHom.mat ((pa5 pb3).assoc_nat f.rep g.rep h.rep))
  leftUnitor := fun X => ⟨(pa5 pb3).leftUnitor X.2, fun h => (h (pr0 X.1)).elim⟩
  leftUnitorInv := fun X => ⟨(pa5 pb3).leftUnitorInv X.2, fun h => (h (pr0 X.1).symm).elim⟩
  leftUnitor_inv_left := fun X => pe4 (congrArg RepHom.mat ((pa5 pb3).leftUnitor_inv_left X.2))
  leftUnitor_inv_right := fun X => pe4 (congrArg RepHom.mat ((pa5 pb3).leftUnitor_inv_right X.2))
  leftUnitor_nat := fun f => pe4 (congrArg RepHom.mat ((pa5 pb3).leftUnitor_nat f.rep))
  rightUnitor := fun X => ⟨(pa5 pb3).rightUnitor X.2, fun h => (h (pq3 X.1)).elim⟩
  rightUnitorInv := fun X => ⟨(pa5 pb3).rightUnitorInv X.2, fun h => (h (pq3 X.1).symm).elim⟩
  rightUnitor_inv_left := fun X => pe4 (congrArg RepHom.mat ((pa5 pb3).rightUnitor_inv_left X.2))
  rightUnitor_inv_right := fun X => pe4 (congrArg RepHom.mat ((pa5 pb3).rightUnitor_inv_right X.2))
  rightUnitor_nat := fun f => pe4 (congrArg RepHom.mat ((pa5 pb3).rightUnitor_nat f.rep))
  pentagon := fun W X Y Z => pe4 (congrArg RepHom.mat ((pa5 pb3).pentagon W.2 X.2 Y.2 Z.2))
  triangle := fun X Y => pe4 (congrArg RepHom.mat ((pa5 pb3).triangle X.2 Y.2))
  braid := fun X Y =>
    ⟨⟨pc8 (pe9 X.1 Y.1) (pd8 X.2.dim Y.2.dim), pg5 _ (ph2 _ _), fun g => by
        dsimp [pb8]
        rw [pe7, pf3]
        congr 1; exact ((pa5 pb3).braid X.2 Y.2).equiv g⟩, fun h => (h (pv8 X.1 Y.1)).elim⟩
  braidInv := fun X Y =>
    ⟨⟨pc8 (pe9 X.1 Y.1) (pd8 Y.2.dim X.2.dim), pg5 _ (ph2 _ _), fun g => by
        dsimp [pb8]
        rw [pe7, pf3]
        congr 1; exact ((pa5 pb3).braidInv X.2 Y.2).equiv g⟩, fun h => (h (pv8 X.1 Y.1).symm).elim⟩
  braid_inv_left := fun X Y => pe4 (by
    dsimp [pa5, pb8]
    rw [pf3, pe7, pm5, px5]
    have hsw := congrArg RepHom.mat ((pa5 pb3).braid_inv_left X.2 Y.2)
    dsimp [pa5, pb8] at hsw
    rw [hsw]; funext i j; unfold pc8; exact pg4 _)
  braid_inv_right := fun X Y => pe4 (by
    dsimp [pa5, pb8]
    rw [pf3, pe7, pm5, px5]
    have hsw := congrArg RepHom.mat ((pa5 pb3).braid_inv_right X.2 Y.2)
    dsimp [pa5, pb8] at hsw
    rw [hsw]; funext i j; unfold pc8; exact pg4 _)
  braid_nat := fun {X1 Y1 X2 Y2} f g => pe4 (by
    by_cases h1 : X1.1 = Y1.1
    . by_cases h2 : X2.1 = Y2.1
      . dsimp [pa5, pb8]
        rw [pe7, pf3, h1, h2]
        congr 1; exact congrArg RepHom.mat ((pa5 pb3).braid_nat f.rep g.rep)
      . dsimp [pa5, pb8]; rw [g.grade h2]
        funext i j; unfold pb2 pb9 pc8
        have hL : pb1 (Y1.2.dim * Y2.2.dim) (fun k => pa9 (if i < X1.2.dim * X2.2.dim /\ k < Y1.2.dim * Y2.2.dim then
            pa9 (f.rep.mat (i / X2.2.dim) (k / Y2.2.dim)) .z0 else .z0) (pa9 (pe9 Y1.1 Y2.1) (pd8 Y1.2.dim Y2.2.dim k j))) = .z0 := by
          apply pd5; intro k _; split <;> simp [pc6, pc5]
        have hR : pb1 (X2.2.dim * X1.2.dim) (fun k => pa9 (pa9 (pe9 X1.1 X2.1) (pd8 X1.2.dim X2.2.dim i k))
            (if k < X2.2.dim * X1.2.dim /\ j < Y2.2.dim * Y1.2.dim then
              pa9 .z0 (f.rep.mat (k % X1.2.dim) (j % Y1.2.dim)) else .z0)) = .z0 := by
          apply pd5; intro k _; split <;> simp [pc5, pc6]
        rw [hL, hR]
    . dsimp [pa5, pb8]; rw [f.grade h1]
      funext i j; unfold pb2 pb9 pc8
      have hL : pb1 (Y1.2.dim * Y2.2.dim) (fun k => pa9 (if i < X1.2.dim * X2.2.dim /\ k < Y1.2.dim * Y2.2.dim then
          pa9 .z0 (g.rep.mat (i % X2.2.dim) (k % Y2.2.dim)) else .z0) (pa9 (pe9 Y1.1 Y2.1) (pd8 Y1.2.dim Y2.2.dim k j))) = .z0 := by
        apply pd5; intro k _; split <;> simp [pc5]
      have hR : pb1 (X2.2.dim * X1.2.dim) (fun k => pa9 (pa9 (pe9 X1.1 X2.1) (pd8 X1.2.dim X2.2.dim i k))
          (if k < X2.2.dim * X1.2.dim /\ j < Y2.2.dim * Y1.2.dim then
            pa9 (g.rep.mat (k / X1.2.dim) (j / Y1.2.dim)) .z0 else .z0)) = .z0 := by
        apply pd5; intro k _; split <;> simp [pc6]
      rw [hL, hR])
  hexagon_left := fun X Y Z => pe4 (by
    dsimp [pa5, pb8]
    have hhex := congrArg RepHom.mat ((pa5 pb3).hexagon_left X.2 Y.2 Z.2)
    dsimp [pa5, pb8] at hhex
    rw [pf3, pe7]
    rw [show pb9 (X.2.dim * Y.2.dim) (Y.2.dim * X.2.dim) Z.2.dim Z.2.dim
          (pc8 (pe9 X.1 Y.1) (pd8 X.2.dim Y.2.dim)) (pd1 Z.2.dim) =
        pc8 (pe9 X.1 Y.1) (pb9 (X.2.dim * Y.2.dim) (Y.2.dim * X.2.dim) Z.2.dim Z.2.dim
          (pd8 X.2.dim Y.2.dim) (pd1 Z.2.dim)) by
      funext i j; unfold pb9 pc8; dsimp only; split
      . exact pc0 _ _ _
      . exact (pc6 _).symm]
    rw [show pb9 Y.2.dim Y.2.dim (X.2.dim * Z.2.dim) (Z.2.dim * X.2.dim)
          (pd1 Y.2.dim) (pc8 (pe9 X.1 Z.1) (pd8 X.2.dim Z.2.dim)) =
        pc8 (pe9 X.1 Z.1) (pb9 Y.2.dim Y.2.dim (X.2.dim * Z.2.dim) (Z.2.dim * X.2.dim)
          (pd1 Y.2.dim) (pd8 X.2.dim Z.2.dim)) by
      funext i j; unfold pb9 pc8; dsimp only; split
      . rw [<- pc0, pi5 (pd1 _ _ _) (pe9 _ _), pc0]
      . exact (pc6 _).symm]
    rw [pf3, pe7, pe7, pm5, <- pv1, hhex])
  hexagon_right := fun X Y Z => pe4 (by
    dsimp [pa5, pb8]
    have hhex := congrArg RepHom.mat ((pa5 pb3).hexagon_right X.2 Y.2 Z.2)
    dsimp [pa5, pb8] at hhex
    rw [pf3, pe7]
    rw [show pb9 X.2.dim X.2.dim (Y.2.dim * Z.2.dim) (Z.2.dim * Y.2.dim)
          (pd1 X.2.dim) (pc8 (pe9 Y.1 Z.1) (pd8 Y.2.dim Z.2.dim)) =
        pc8 (pe9 Y.1 Z.1) (pb9 X.2.dim X.2.dim (Y.2.dim * Z.2.dim) (Z.2.dim * Y.2.dim)
          (pd1 X.2.dim) (pd8 Y.2.dim Z.2.dim)) by
      funext i j; unfold pb9 pc8; dsimp only; split
      . rw [<- pc0, pi5 (pd1 _ _ _) (pe9 _ _), pc0]
      . exact (pc6 _).symm]
    rw [show pb9 (X.2.dim * Z.2.dim) (Z.2.dim * X.2.dim) Y.2.dim Y.2.dim
          (pc8 (pe9 X.1 Z.1) (pd8 X.2.dim Z.2.dim)) (pd1 Y.2.dim) =
        pc8 (pe9 X.1 Z.1) (pb9 (X.2.dim * Z.2.dim) (Z.2.dim * X.2.dim) Y.2.dim Y.2.dim
          (pd8 X.2.dim Z.2.dim) (pd1 Y.2.dim)) by
      funext i j; unfold pb9 pc8; dsimp only; split
      . exact pc0 _ _ _
      . exact (pc6 _).symm]
    rw [pf3, pe7, pe7, pm5, pi5 (pe9 Y.1 Z.1), <- pv7, hhex])
private def pf5 : BraidedFunctor (pa5 pb3) pc1 where
  obj := fun V => ((false, false), V)
  map := fun f => ⟨f, fun h => (h rfl).elim⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  mu := fun X Y => pc1.id ((false, false), pb8 X Y)
  muInv := fun X Y => pc1.id ((false, false), pb8 X Y)
  mu_inv_left := fun X Y => pc1.id_comp _
  mu_inv_right := fun X Y => pc1.id_comp _
  mu_nat := fun f g => pe4 (by
    dsimp [pc1, pa5, pb8]
    rw [pb7 (pa8 _ _ _ _ f.mat g.mat), pa7 (pa8 _ _ _ _ f.mat g.mat)])
  eps := pc1.id ((false, false), pg3 pb3)
  epsInv := pc1.id ((false, false), pg3 pb3)
  eps_inv_left := pc1.id_comp _
  eps_inv_right := pc1.id_comp _
  map_assoc := fun X Y Z => pe4 (by
    dsimp [pc1, pa5, pb8]
    rw [pg2, pg2, pa7 (pa6 _), pa7 (pa6 _), pa7 (pa6 _), Nat.mul_assoc, pa7 (pa6 _)])
  map_leftUnitor := fun X => pe4 (by
    dsimp [pc1, pa5, pb8, pg3]
    rw [pg2, Nat.one_mul, pa7 (pa6 _), pa7 (pa6 _)])
  map_rightUnitor := fun X => pe4 (by
    dsimp [pc1, pa5, pb8, pg3]
    rw [pg2, Nat.mul_one, pa7 (pa6 _), pa7 (pa6 _)])
  map_braid := fun X Y => pe4 (by
    dsimp [pc1, pa5, pb8, pe9]
    rw [pa7 (ph2 _ _), pb7 (pg5 _ (ph2 _ _))]
    funext i j; unfold pc8; exact (pg4 _).symm)
private def px6 : BfcOver (pa5 pb3) pc1 where
  symmE := pl3 pb3
  functor := pf5
  fullyFaithful := fun _ _ => ⟨fun g => g.rep, fun _ => rfl, fun g => pe4 rfl⟩
  intoCenter := fun V Y => pe4 (by
    have hsw := congrArg RepHom.mat (pl3 pb3 V Y.2)
    change pb2 (V.dim * Y.2.dim) (pd8 Y.2.dim V.dim) (pd8 V.dim Y.2.dim) = pd1 (Y.2.dim * V.dim) at hsw
    change pb2 (V.dim * Y.2.dim) (pc8 (pe9 Y.1 (false, false)) (pd8 Y.2.dim V.dim))
      (pc8 (pe9 (false, false) Y.1) (pd8 V.dim Y.2.dim)) = pd1 (Y.2.dim * V.dim)
    have ht1 : pe9 (false, false) Y.1 = .z1 := rfl
    have ht2 : pe9 Y.1 (false, false) = .z1 := by
      unfold pe9; rw [Bool.and_false]; rfl
    rw [ht1, ht2, pf3, pe7, pm5, hsw]
    funext i j; unfold pc8; exact pg4 _)
private theorem pr6 : ¬ IsSymmetric pc1 := by
  intro hsym
  let X : pc1.Obj := ((true, false), pg3 pb3)
  let Y : pc1.Obj := ((false, true), pg3 pb3)
  have h00 := congrFun (congrFun (congrArg (fun f => f.rep.mat) (hsym Y X)) 0) 0
  dsimp [pc1, pa5, pb8, pg3, pe9, X, Y] at h00
  have hval : pb2 1 (pc8 .z2 (pd8 1 1)) (pc8 .z1 (pd8 1 1)) 0 0 = .z2 := by decide
  rw [hval] at h00
  have hid : pd1 1 0 0 = .z1 := by decide
  rw [hid] at h00
  cases h00
private theorem pq9 : IsNondegenerateOver px6 := by
  intro Y hY
  rcases Y with ⟨⟨a, b⟩, V⟩
  have hsw' : pb2 (V.dim * 1) (pd8 1 V.dim) (pd8 V.dim 1) 0 0 = .z1 := by
    have hm := congrFun (congrFun (congrArg RepHom.mat (pl3 pb3 V (pg3 pb3))) 0) 0
    change pb2 (V.dim * 1) (pd8 1 V.dim) (pd8 V.dim 1) 0 0 = pd1 (1 * V.dim) 0 0 at hm
    rw [hm]; unfold pd1; simp [Nat.ne_of_gt V.pos]
  have ha : a = false := by
    have h := congrFun (congrFun (congrArg (fun f => f.rep.mat) (hY ((false, true), pg3 pb3))) 0) 0
    dsimp [pc1, pa5, pb8, pg3, pe9] at h
    rw [pf3, pe7, pm5] at h
    unfold pc8 at h
    rw [hsw', pk3] at h
    have hid : pd1 (1 * V.dim) 0 0 = .z1 := by unfold pd1; simp [V.pos]
    rw [hid] at h
    cases a
    . rfl
    . cases h
  have hb : b = false := by
    have h := congrFun (congrFun (congrArg (fun f => f.rep.mat) (hY ((true, false), pg3 pb3))) 0) 0
    dsimp [pc1, pa5, pb8, pg3, pe9] at h
    rw [Bool.and_false, Bool.true_and] at h
    rw [pf3, pe7, pm5] at h
    unfold pc8 at h
    rw [hsw', pk3] at h
    have hid : pd1 (1 * V.dim) 0 0 = .z1 := by unfold pd1; simp [V.pos]
    rw [hid] at h
    cases b
    . rfl
    . cases h
  subst ha; subst hb
  exact ⟨V, ⟨⟨pc1.id ((false, false), V), pc1.id ((false, false), V), pc1.id_comp _, pc1.id_comp _⟩⟩⟩
private theorem pp5 (X : DualizableObj pc1) :
    X.obj.1 = X.dual.1 := by
  by_cases hne : X.obj.1 = X.dual.1
  . exact hne
  . exfalso
    have hrc := congrFun (congrFun (congrArg (fun f => f.rep.mat) X.retract_coev) 0) 0
    have hadd : (false, false) ≠ pk6 X.obj.1 X.dual.1 := by
      rcases hX : X.obj.1 with ⟨a1, a2⟩; rcases hD : X.dual.1 with ⟨b1, b2⟩
      intro heq; apply hne; rw [hX, hD]
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp [pk6] at h1 h2
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases h1 <;> cases h2 <;> rfl
    have hcz : X.coev.rep.mat = fun _ _ => .z0 := X.coev.grade hadd
    dsimp [pc1, pa5, pb8, pg3] at hrc
    rw [hcz] at hrc
    have hz : pb2 (X.obj.2.dim * X.dual.2.dim) (fun _ _ => .z0) X.retract.rep.mat 0 0 = .z0 := by
      unfold pb2; apply pd5; intro _ _; exact pc5 _
    rw [hz] at hrc
    have hid : pd1 1 0 0 = .z1 := by decide
    rw [hid] at hrc
    cases hrc
private def pf9 (X : DualizableObj pc1) : DualizableObj (pa5 pb3) where
  obj := X.obj.2
  dual := X.dual.2
  ev := X.ev.rep
  coev := X.coev.rep
  zig := congrArg ToricHom.rep X.zig
  zag := congrArg ToricHom.rep X.zag
  retract := X.retract.rep
  retract_coev := congrArg ToricHom.rep X.retract_coev
private theorem pr5 {A B : AlgData (pa5 pb3)}
    (h : BrauerEquiv pc1 (mapAlgData pf5 A) (mapAlgData pf5 B)) :
    BrauerEquiv (pa5 pb3) A B := by
  rcases h with ⟨X, Y, ⟨e⟩⟩
  have hXg : pk6 X.obj.1 X.dual.1 = (false, false) := by
    rw [pp5 X]; rcases X.dual.1 with ⟨a, b⟩; cases a <;> cases b <;> rfl
  have hYg : pk6 Y.obj.1 Y.dual.1 = (false, false) := by
    rw [pp5 Y]; rcases Y.dual.1 with ⟨a, b⟩; cases a <;> cases b <;> rfl
  let homR : (pa5 pb3).Hom
      (algTensorData (pa5 pb3) A (endAlgData (pa5 pb3) (pf9 X))).obj
      (algTensorData (pa5 pb3) B (endAlgData (pa5 pb3) (pf9 Y))).obj :=
    ⟨e.hom.rep.mat, e.hom.rep.bounded, e.hom.rep.equiv⟩
  let invR : (pa5 pb3).Hom
      (algTensorData (pa5 pb3) B (endAlgData (pa5 pb3) (pf9 Y))).obj
      (algTensorData (pa5 pb3) A (endAlgData (pa5 pb3) (pf9 X))).obj :=
    ⟨e.inv.rep.mat, e.inv.rep.bounded, e.inv.rep.equiv⟩
  refine ⟨pf9 X, pf9 Y, ⟨{
    hom := homR
    inv := invR
    hom_inv := pb5 (congrArg (fun f => f.rep.mat) e.hom_inv)
    inv_hom := pb5 (congrArg (fun f => f.rep.mat) e.inv_hom)
    map_unit := by
      have hmu := congrArg ToricHom.rep e.map_unit
      have huA : (mapAlgData pf5 A).unit.rep = A.unit := (pa5 pb3).id_comp A.unit
      have huB : (mapAlgData pf5 B).unit.rep = B.unit := (pa5 pb3).id_comp B.unit
      have hunitL : (algTensorData pc1 (mapAlgData pf5 A) (endAlgData pc1 X)).unit.rep =
          (algTensorData (pa5 pb3) A (endAlgData (pa5 pb3) (pf9 X))).unit := by
        change (pa5 pb3).comp ((pa5 pb3).leftUnitorInv (pa5 pb3).tensorUnit)
          ((pa5 pb3).tensorHom (mapAlgData pf5 A).unit.rep X.coev.rep) = _
        rw [huA]; rfl
      have hunitR : (algTensorData pc1 (mapAlgData pf5 B) (endAlgData pc1 Y)).unit.rep =
          (algTensorData (pa5 pb3) B (endAlgData (pa5 pb3) (pf9 Y))).unit := by
        change (pa5 pb3).comp ((pa5 pb3).leftUnitorInv (pa5 pb3).tensorUnit)
          ((pa5 pb3).tensorHom (mapAlgData pf5 B).unit.rep Y.coev.rep) = _
        rw [huB]; rfl
      change (pa5 pb3).comp (algTensorData pc1 (mapAlgData pf5 A) (endAlgData pc1 X)).unit.rep e.hom.rep =
        (algTensorData pc1 (mapAlgData pf5 B) (endAlgData pc1 Y)).unit.rep at hmu
      rw [hunitL, hunitR] at hmu
      exact hmu
    map_mul := by
      have hmm := congrArg ToricHom.rep e.map_mul
      have hmA : (mapAlgData pf5 A).mul.rep = A.mul := (pa5 pb3).id_comp A.mul
      have hmB : (mapAlgData pf5 B).mul.rep = B.mul := (pa5 pb3).id_comp B.mul
      have hbrX : (pc1.braid (endAlgData pc1 X).obj (mapAlgData pf5 A).obj).rep =
          (pa5 pb3).braid (endAlgData (pa5 pb3) (pf9 X)).obj A.obj := by
        apply pb5
        have hsc : pe9 (pk6 X.obj.1 X.dual.1) (false, false) = .z1 := by rw [hXg]; rfl
        change pc8 (pe9 (pk6 X.obj.1 X.dual.1) (false, false))
          (pd8 (X.obj.2.dim * X.dual.2.dim) A.obj.dim) = pd8 (X.obj.2.dim * X.dual.2.dim) A.obj.dim
        rw [hsc]; funext i j; unfold pc8; exact pg4 _
      have hbrY : (pc1.braid (endAlgData pc1 Y).obj (mapAlgData pf5 B).obj).rep =
          (pa5 pb3).braid (endAlgData (pa5 pb3) (pf9 Y)).obj B.obj := by
        apply pb5
        have hsc : pe9 (pk6 Y.obj.1 Y.dual.1) (false, false) = .z1 := by rw [hYg]; rfl
        change pc8 (pe9 (pk6 Y.obj.1 Y.dual.1) (false, false))
          (pd8 (Y.obj.2.dim * Y.dual.2.dim) B.obj.dim) = pd8 (Y.obj.2.dim * Y.dual.2.dim) B.obj.dim
        rw [hsc]; funext i j; unfold pc8; exact pg4 _
      have hmulL : (algTensorData pc1 (mapAlgData pf5 A) (endAlgData pc1 X)).mul.rep =
          (algTensorData (pa5 pb3) A (endAlgData (pa5 pb3) (pf9 X))).mul := by
        change (pa5 pb3).comp ((pa5 pb3).assoc A.obj (endAlgData (pa5 pb3) (pf9 X)).obj _)
          ((pa5 pb3).comp ((pa5 pb3).tensorHom ((pa5 pb3).id A.obj) ((pa5 pb3).assocInv _ A.obj _))
            ((pa5 pb3).comp ((pa5 pb3).tensorHom ((pa5 pb3).id A.obj)
                ((pa5 pb3).tensorHom (pc1.braid (endAlgData pc1 X).obj (mapAlgData pf5 A).obj).rep ((pa5 pb3).id _)))
              ((pa5 pb3).comp ((pa5 pb3).tensorHom ((pa5 pb3).id A.obj) ((pa5 pb3).assoc A.obj _ _))
                ((pa5 pb3).comp ((pa5 pb3).assocInv A.obj A.obj _)
                  ((pa5 pb3).tensorHom (mapAlgData pf5 A).mul.rep (endAlgData (pa5 pb3) (pf9 X)).mul))))) = _
        rw [hbrX, hmA]; rfl
      have hmulR : (algTensorData pc1 (mapAlgData pf5 B) (endAlgData pc1 Y)).mul.rep =
          (algTensorData (pa5 pb3) B (endAlgData (pa5 pb3) (pf9 Y))).mul := by
        change (pa5 pb3).comp ((pa5 pb3).assoc B.obj (endAlgData (pa5 pb3) (pf9 Y)).obj _)
          ((pa5 pb3).comp ((pa5 pb3).tensorHom ((pa5 pb3).id B.obj) ((pa5 pb3).assocInv _ B.obj _))
            ((pa5 pb3).comp ((pa5 pb3).tensorHom ((pa5 pb3).id B.obj)
                ((pa5 pb3).tensorHom (pc1.braid (endAlgData pc1 Y).obj (mapAlgData pf5 B).obj).rep ((pa5 pb3).id _)))
              ((pa5 pb3).comp ((pa5 pb3).tensorHom ((pa5 pb3).id B.obj) ((pa5 pb3).assoc B.obj _ _))
                ((pa5 pb3).comp ((pa5 pb3).assocInv B.obj B.obj _)
                  ((pa5 pb3).tensorHom (mapAlgData pf5 B).mul.rep (endAlgData (pa5 pb3) (pf9 Y)).mul))))) = _
        rw [hbrY, hmB]; rfl
      change (pa5 pb3).comp (algTensorData pc1 (mapAlgData pf5 A) (endAlgData pc1 X)).mul.rep e.hom.rep =
        (pa5 pb3).comp ((pa5 pb3).tensorHom e.hom.rep e.hom.rep)
          (algTensorData pc1 (mapAlgData pf5 B) (endAlgData pc1 Y)).mul.rep at hmm
      rw [hmulL, hmulR] at hmm
      exact hmm
  }⟩⟩
private theorem pn6 :
    ∃ (E C : BraidedMonoidalCat) (h : BfcOver E C)
      (gE : GroupData (PicardCarrier E)) (gC : GroupData (PicardCarrier C))
      (Phi : GroupHom gE gC) (a : AzumayaObj E), IsNondegenerateOver h /\ ¬ IsSymmetric C ∧
    IsPicardGroup E gE /\ IsPicardGroup C gC /\ IsPicardInduction h.functor gE gC Phi ∧
    Quot.mk _ a ≠ gE.one /\ Phi.Injective := by
  let E := pa5 pb3
  let C := pc1
  let h := px6
  let gE := ph8 E
  let gC := ph8 C
  have hgE : IsPicardGroup E gE := pf0 E
  have hgC : IsPicardGroup C gC := pf0 C
  let Phi := pg6 h.functor gE gC hgE hgC
  have hPhi : IsPicardInduction h.functor gE gC Phi := pj5 h.functor gE gC hgE hgC
  have hne : Quot.mk (pf7 E) pi9 ≠ gE.one := by
    intro heq
    exact pk9 (pl6 heq)
  have hinj : Phi.Injective := by
    intro x y
    revert x y
    refine pk2 fun a => pk2 fun b heq => ?_
    have ha : Phi.toFun (Quot.mk (pf7 E) a) = Quot.mk (pf7 C) (pf8 h.functor a) :=
      hPhi a (pf8 h.functor a) (pc9 C _)
    have hb : Phi.toFun (Quot.mk (pf7 E) b) = Quot.mk (pf7 C) (pf8 h.functor b) :=
      hPhi b (pf8 h.functor b) (pc9 C _)
    rw [ha, hb] at heq
    exact pi4 (pr5 (pl6 heq))
  exact ⟨E, C, h, gE, gC, Phi, pi9, pq9, pr6, hgE, hgC, hPhi, hne, hinj⟩
end OMA.P_mo_500541
open OMA.S_mo_500541 OMA.P_mo_500541
theorem OMA.solution : type_of% @OMA.S_mo_500541.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro C
    exact ⟨ps5 C, fun X => pA7 C X, fun A B hA hB => pq8 C A B hA hB, ⟨ph8 C, pf0 C, fun G' hG' => pu3 C (ph8 C) G' (pf0 C) hG'⟩⟩
  ·
    intro E C h gE gC hgE hgC
    let Phi := pg6 h.functor gE gC hgE hgC
    have hPhi : IsPicardInduction h.functor gE gC Phi := pj5 h.functor gE gC hgE hgC
    refine ⟨Phi, hPhi, ?_, ?_, ?_⟩
    . intro a
      exact pm2 h.functor gE gC hgE hgC a
    . intro GE GC gGE gGC alphaE alphaC
      exact px4 Phi GE GC gGE gGC alphaE alphaC
    . rintro ⟨R, ⟨ret⟩⟩
      exact pn0 h.functor gE gC hgE hgC R ret
  ·
    intro E C1 C2 F1 F2 gE g1 g2 Phi1 Phi2 Phi12 _hgE _hg1 _hg2 h1 h2 h12 x
    exact pv0 F1 F2 gE g1 g2 Phi1 Phi2 Phi12 h1 h2 h12 x
  ·
    exact po5
  ·
    exact po3
  ·
    exact pn6
