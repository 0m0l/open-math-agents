import OMAStatements.S_mo_486899

namespace OMA.P_mo_486899

open OMA.S_mo_486899

/-! ## Part A: General Markov Category Algebra -/

section MarkovAlgebra

variable {Obj : Type} {Hom : Obj → Obj → Type}
variable {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
variable (C : MarkovCat Obj Hom unitObj tensorObj)

/-- General middle-four interchange `((A ⊗ B) ⊗ (X ⊗ D)) → ((A ⊗ X) ⊗ (B ⊗ D))`. -/
private def midSwap4 (A B X D : Obj) :
    Hom (tensorObj (tensorObj A B) (tensorObj X D))
        (tensorObj (tensorObj A X) (tensorObj B D)) :=
  C.comp (C.assocInv A X (tensorObj B D))
    (C.comp (C.tensorHom (C.id A) (C.assoc X B D))
      (C.comp (C.tensorHom (C.id A) (C.tensorHom (C.swap B X) (C.id D)))
        (C.comp (C.tensorHom (C.id A) (C.assocInv B X D))
          (C.assoc A B (tensorObj X D)))))

private theorem del_unique {X : Obj} (f : Hom X unitObj) : f = C.del X := by
  calc f = C.comp (C.id unitObj) f := (C.id_comp f).symm
    _ = C.comp (C.del unitObj) f := by rw [← C.del_unit]
    _ = C.del X := C.del_natural f

private theorem lunit_eq_runit_unit : C.lunit unitObj = C.runit unitObj := by
  rw [del_unique C (C.lunit unitObj), del_unique C (C.runit unitObj)]

private theorem swap_unit_unit : C.swap unitObj unitObj = C.id (tensorObj unitObj unitObj) := by
  have h : C.comp (C.lunit unitObj) (C.swap unitObj unitObj) = C.lunit unitObj := by
    rw [C.lunit_swap, ← lunit_eq_runit_unit]
  calc C.swap unitObj unitObj
      = C.comp (C.comp (C.lunitInv unitObj) (C.lunit unitObj)) (C.swap unitObj unitObj) := by
          rw [C.inv_lunit, C.id_comp]
    _ = C.comp (C.lunitInv unitObj) (C.comp (C.lunit unitObj) (C.swap unitObj unitObj)) := by
          rw [C.comp_assoc]
    _ = C.comp (C.lunitInv unitObj) (C.lunit unitObj) := by rw [h]
    _ = C.id (tensorObj unitObj unitObj) := C.inv_lunit unitObj

private theorem assocInv_nat {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Obj}
    (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂) (f₃ : Hom X₃ Y₃) :
    C.comp (C.assocInv Y₁ Y₂ Y₃) (C.tensorHom f₁ (C.tensorHom f₂ f₃)) =
    C.comp (C.tensorHom (C.tensorHom f₁ f₂) f₃) (C.assocInv X₁ X₂ X₃) := by
  calc C.comp (C.assocInv Y₁ Y₂ Y₃) (C.tensorHom f₁ (C.tensorHom f₂ f₃))
      = C.comp (C.comp (C.assocInv Y₁ Y₂ Y₃) (C.tensorHom f₁ (C.tensorHom f₂ f₃)))
          (C.comp (C.assoc X₁ X₂ X₃) (C.assocInv X₁ X₂ X₃)) := by
            rw [C.assoc_inv, C.comp_id]
    _ = C.comp (C.assocInv Y₁ Y₂ Y₃)
          (C.comp (C.comp (C.tensorHom f₁ (C.tensorHom f₂ f₃)) (C.assoc X₁ X₂ X₃))
            (C.assocInv X₁ X₂ X₃)) := by
            rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.assocInv Y₁ Y₂ Y₃)
          (C.comp (C.comp (C.assoc Y₁ Y₂ Y₃) (C.tensorHom (C.tensorHom f₁ f₂) f₃))
            (C.assocInv X₁ X₂ X₃)) := by
            rw [← C.assoc_nat]
    _ = C.comp (C.comp (C.assocInv Y₁ Y₂ Y₃) (C.assoc Y₁ Y₂ Y₃))
          (C.comp (C.tensorHom (C.tensorHom f₁ f₂) f₃) (C.assocInv X₁ X₂ X₃)) := by
            rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.assocInv Y₁ Y₂ Y₃)]
    _ = C.comp (C.tensorHom (C.tensorHom f₁ f₂) f₃) (C.assocInv X₁ X₂ X₃) := by
            rw [C.inv_assoc, C.id_comp]

private theorem runit_swap (X : Obj) : C.comp (C.runit X) (C.swap unitObj X) = C.lunit X := by
  calc C.comp (C.runit X) (C.swap unitObj X)
      = C.comp (C.comp (C.lunit X) (C.swap X unitObj)) (C.swap unitObj X) := by
          rw [C.lunit_swap]
    _ = C.comp (C.lunit X) (C.comp (C.swap X unitObj) (C.swap unitObj X)) := by
          rw [C.comp_assoc]
    _ = C.lunit X := by rw [C.swap_swap, C.comp_id]

private theorem cancel_tensor_lunit {X Y : Obj} {f g : Hom X Y}
    (h : C.tensorHom (C.id unitObj) f = C.tensorHom (C.id unitObj) g) : f = g := by
  calc f = C.comp f (C.comp (C.lunit X) (C.lunitInv X)) := by rw [C.lunit_inv, C.comp_id]
    _ = C.comp (C.comp (C.lunit Y) (C.tensorHom (C.id unitObj) f)) (C.lunitInv X) := by
          rw [← C.comp_assoc, ← C.lunit_nat]
    _ = C.comp (C.comp (C.lunit Y) (C.tensorHom (C.id unitObj) g)) (C.lunitInv X) := by
          rw [h]
    _ = C.comp g (C.comp (C.lunit X) (C.lunitInv X)) := by
          rw [C.lunit_nat, C.comp_assoc]
    _ = g := by rw [C.lunit_inv, C.comp_id]

private theorem cancel_tensor_runit {X Y : Obj} {f g : Hom X Y}
    (h : C.tensorHom f (C.id unitObj) = C.tensorHom g (C.id unitObj)) : f = g := by
  calc f = C.comp f (C.comp (C.runit X) (C.runitInv X)) := by rw [C.runit_inv, C.comp_id]
    _ = C.comp (C.comp (C.runit Y) (C.tensorHom f (C.id unitObj))) (C.runitInv X) := by
          rw [← C.comp_assoc, ← C.runit_nat]
    _ = C.comp (C.comp (C.runit Y) (C.tensorHom g (C.id unitObj))) (C.runitInv X) := by
          rw [h]
    _ = C.comp g (C.comp (C.runit X) (C.runitInv X)) := by
          rw [C.runit_nat, C.comp_assoc]
    _ = g := by rw [C.runit_inv, C.comp_id]

/-- Kelly's lemma 1: `lunit (X ⊗ Y) ∘ assoc I X Y = lunit X ⊗ id Y`. -/
private theorem lunit_tensor (X Y : Obj) :
    C.comp (C.lunit (tensorObj X Y)) (C.assoc unitObj X Y) = C.tensorHom (C.lunit X) (C.id Y) := by
  apply cancel_tensor_lunit C
  have h :
      C.comp (C.tensorHom (C.id unitObj) (C.comp (C.lunit (tensorObj X Y)) (C.assoc unitObj X Y)))
        (C.comp (C.assoc unitObj (tensorObj unitObj X) Y) (C.tensorHom (C.assoc unitObj unitObj X) (C.id Y))) =
      C.comp (C.tensorHom (C.id unitObj) (C.tensorHom (C.lunit X) (C.id Y)))
        (C.comp (C.assoc unitObj (tensorObj unitObj X) Y) (C.tensorHom (C.assoc unitObj unitObj X) (C.id Y))) := by
    calc C.comp (C.tensorHom (C.id unitObj) (C.comp (C.lunit (tensorObj X Y)) (C.assoc unitObj X Y)))
            (C.comp (C.assoc unitObj (tensorObj unitObj X) Y) (C.tensorHom (C.assoc unitObj unitObj X) (C.id Y)))
        = C.comp (C.tensorHom (C.id unitObj) (C.lunit (tensorObj X Y)))
            (C.comp (C.tensorHom (C.id unitObj) (C.assoc unitObj X Y))
              (C.comp (C.assoc unitObj (tensorObj unitObj X) Y) (C.tensorHom (C.assoc unitObj unitObj X) (C.id Y)))) := by
            rw [← C.comp_assoc (C.tensorHom (C.id unitObj) (C.lunit (tensorObj X Y))), C.tensor_comp, C.id_comp]
      _ = C.comp (C.tensorHom (C.id unitObj) (C.lunit (tensorObj X Y)))
            (C.comp (C.assoc unitObj unitObj (tensorObj X Y)) (C.assoc (tensorObj unitObj unitObj) X Y)) := by
            rw [C.pentagon]
      _ = C.comp (C.tensorHom (C.runit unitObj) (C.id (tensorObj X Y)))
            (C.assoc (tensorObj unitObj unitObj) X Y) := by
            rw [← C.comp_assoc, C.triangle]
      _ = C.comp (C.assoc unitObj X Y)
            (C.tensorHom (C.tensorHom (C.runit unitObj) (C.id X)) (C.id Y)) := by
            rw [← C.tensor_id X Y, ← C.assoc_nat]
      _ = C.comp (C.assoc unitObj X Y)
            (C.tensorHom (C.comp (C.tensorHom (C.id unitObj) (C.lunit X)) (C.assoc unitObj unitObj X)) (C.id Y)) := by
            rw [← C.triangle]
      _ = C.comp (C.comp (C.assoc unitObj X Y)
              (C.tensorHom (C.tensorHom (C.id unitObj) (C.lunit X)) (C.id Y)))
            (C.tensorHom (C.assoc unitObj unitObj X) (C.id Y)) := by
            rw [← C.comp_id (C.id Y), ← C.tensor_comp, C.comp_id, ← C.comp_assoc]
      _ = C.comp (C.tensorHom (C.id unitObj) (C.tensorHom (C.lunit X) (C.id Y)))
            (C.comp (C.assoc unitObj (tensorObj unitObj X) Y) (C.tensorHom (C.assoc unitObj unitObj X) (C.id Y))) := by
            rw [C.assoc_nat, C.comp_assoc]
  have h1 := congrArg (fun k => C.comp k (C.tensorHom (C.assocInv unitObj unitObj X) (C.id Y))) h
  simp only [C.comp_assoc, C.tensor_comp, C.assoc_inv, C.id_comp, C.tensor_id, C.comp_id] at h1
  have h2 := congrArg (fun k => C.comp k (C.assocInv unitObj (tensorObj unitObj X) Y)) h1
  simp only [C.comp_assoc, C.assoc_inv, C.comp_id] at h2
  exact h2

/-- Kelly's lemma 2: `(id X ⊗ runit Y) ∘ assoc X Y I = runit (X ⊗ Y)`. -/
private theorem runit_tensor (X Y : Obj) :
    C.comp (C.tensorHom (C.id X) (C.runit Y)) (C.assoc X Y unitObj) = C.runit (tensorObj X Y) := by
  apply cancel_tensor_runit C
  calc C.tensorHom (C.comp (C.tensorHom (C.id X) (C.runit Y)) (C.assoc X Y unitObj)) (C.id unitObj)
      = C.comp (C.tensorHom (C.tensorHom (C.id X) (C.runit Y)) (C.id unitObj))
          (C.tensorHom (C.assoc X Y unitObj) (C.id unitObj)) := by
          rw [C.tensor_comp, C.id_comp]
    _ = C.comp (C.assocInv X Y unitObj)
          (C.comp (C.tensorHom (C.id X) (C.tensorHom (C.runit Y) (C.id unitObj)))
            (C.comp (C.assoc X (tensorObj Y unitObj) unitObj)
              (C.tensorHom (C.assoc X Y unitObj) (C.id unitObj)))) := by
          rw [← C.comp_assoc (C.tensorHom (C.id X) (C.tensorHom (C.runit Y) (C.id unitObj))),
              ← C.assoc_nat, ← C.comp_assoc (C.assocInv X Y unitObj),
              ← C.comp_assoc (C.assocInv X Y unitObj), C.inv_assoc, C.id_comp]
    _ = C.comp (C.assocInv X Y unitObj)
          (C.comp (C.tensorHom (C.id X) (C.comp (C.tensorHom (C.id Y) (C.lunit unitObj)) (C.assoc Y unitObj unitObj)))
            (C.comp (C.assoc X (tensorObj Y unitObj) unitObj)
              (C.tensorHom (C.assoc X Y unitObj) (C.id unitObj)))) := by
          rw [C.triangle]
    _ = C.comp (C.assocInv X Y unitObj)
          (C.comp (C.tensorHom (C.id X) (C.tensorHom (C.id Y) (C.lunit unitObj)))
            (C.comp (C.tensorHom (C.id X) (C.assoc Y unitObj unitObj))
              (C.comp (C.assoc X (tensorObj Y unitObj) unitObj)
                (C.tensorHom (C.assoc X Y unitObj) (C.id unitObj))))) := by
          rw [← C.comp_assoc (C.tensorHom (C.id X) (C.tensorHom (C.id Y) (C.lunit unitObj))),
              C.tensor_comp, C.id_comp]
    _ = C.comp (C.assocInv X Y unitObj)
          (C.comp (C.tensorHom (C.id X) (C.tensorHom (C.id Y) (C.lunit unitObj)))
            (C.comp (C.assoc X Y (tensorObj unitObj unitObj))
              (C.assoc (tensorObj X Y) unitObj unitObj))) := by
          rw [C.pentagon]
    _ = C.comp (C.tensorHom (C.id (tensorObj X Y)) (C.lunit unitObj))
          (C.assoc (tensorObj X Y) unitObj unitObj) := by
          rw [← C.comp_assoc (C.tensorHom (C.id X) (C.tensorHom (C.id Y) (C.lunit unitObj))),
              ← C.assoc_nat, ← C.comp_assoc (C.assocInv X Y unitObj),
              ← C.comp_assoc (C.assocInv X Y unitObj), C.inv_assoc, C.id_comp, C.tensor_id]
    _ = C.tensorHom (C.runit (tensorObj X Y)) (C.id unitObj) := by
          rw [C.triangle]

private theorem fstProj_tensor {X₁ X₂ Y₁ Y₂ : Obj} (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂) :
    C.comp (fstProj C Y₁ Y₂) (C.tensorHom f₁ f₂) = C.comp f₁ (fstProj C X₁ X₂) := by
  unfold fstProj
  calc C.comp (C.comp (C.runit Y₁) (C.tensorHom (C.id Y₁) (C.del Y₂))) (C.tensorHom f₁ f₂)
      = C.comp (C.runit Y₁) (C.tensorHom (C.comp (C.id Y₁) f₁) (C.comp (C.del Y₂) f₂)) := by
          rw [C.comp_assoc, C.tensor_comp]
    _ = C.comp (C.runit Y₁) (C.tensorHom (C.comp f₁ (C.id X₁)) (C.comp (C.id unitObj) (C.del X₂))) := by
          rw [C.id_comp, C.comp_id, C.del_natural, C.id_comp]
    _ = C.comp (C.comp (C.runit Y₁) (C.tensorHom f₁ (C.id unitObj)))
          (C.tensorHom (C.id X₁) (C.del X₂)) := by
          rw [← C.tensor_comp, C.comp_assoc]
    _ = C.comp f₁ (C.comp (C.runit X₁) (C.tensorHom (C.id X₁) (C.del X₂))) := by
          rw [C.runit_nat, C.comp_assoc]

private theorem sndProj_tensor {X₁ X₂ Y₁ Y₂ : Obj} (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂) :
    C.comp (sndProj C Y₁ Y₂) (C.tensorHom f₁ f₂) = C.comp f₂ (sndProj C X₁ X₂) := by
  unfold sndProj
  calc C.comp (C.comp (C.lunit Y₂) (C.tensorHom (C.del Y₁) (C.id Y₂))) (C.tensorHom f₁ f₂)
      = C.comp (C.lunit Y₂) (C.tensorHom (C.comp (C.del Y₁) f₁) (C.comp (C.id Y₂) f₂)) := by
          rw [C.comp_assoc, C.tensor_comp]
    _ = C.comp (C.lunit Y₂) (C.tensorHom (C.comp (C.id unitObj) (C.del X₁)) (C.comp f₂ (C.id X₂))) := by
          rw [C.id_comp, C.comp_id, C.del_natural, C.id_comp]
    _ = C.comp (C.comp (C.lunit Y₂) (C.tensorHom (C.id unitObj) f₂))
          (C.tensorHom (C.del X₁) (C.id X₂)) := by
          rw [← C.tensor_comp, C.comp_assoc]
    _ = C.comp f₂ (C.comp (C.lunit X₂) (C.tensorHom (C.del X₁) (C.id X₂))) := by
          rw [C.lunit_nat, C.comp_assoc]

private theorem fstProj_copy (X : Obj) : C.comp (fstProj C X X) (C.copy X) = C.id X := by
  unfold fstProj
  rw [C.comp_assoc, C.copy_del_right]

private theorem sndProj_copy (X : Obj) : C.comp (sndProj C X X) (C.copy X) = C.id X := by
  unfold sndProj
  rw [C.comp_assoc, C.copy_del_left]

private theorem fstProj_pair {X Y₁ Y₂ : Obj} (f₁ : Hom X Y₁) (f₂ : Hom X Y₂) :
    C.comp (fstProj C Y₁ Y₂) (C.comp (C.tensorHom f₁ f₂) (C.copy X)) = f₁ := by
  rw [← C.comp_assoc, fstProj_tensor, C.comp_assoc, fstProj_copy, C.comp_id]

private theorem sndProj_pair {X Y₁ Y₂ : Obj} (f₁ : Hom X Y₁) (f₂ : Hom X Y₂) :
    C.comp (sndProj C Y₁ Y₂) (C.comp (C.tensorHom f₁ f₂) (C.copy X)) = f₂ := by
  rw [← C.comp_assoc, sndProj_tensor, C.comp_assoc, sndProj_copy, C.comp_id]

private theorem copy_tensor_eq_midSwap4 (X Y : Obj) :
    C.copy (tensorObj X Y) =
    C.comp (midSwap4 C X X Y Y) (C.tensorHom (C.copy X) (C.copy Y)) := by
  rw [C.copy_tensor]; unfold midSwap4; simp only [C.comp_assoc]

private theorem midSwap4_nat {A₁ B₁ X₁ D₁ A₂ B₂ X₂ D₂ : Obj}
    (fA : Hom A₁ A₂) (fB : Hom B₁ B₂) (fX : Hom X₁ X₂) (fD : Hom D₁ D₂) :
    C.comp (midSwap4 C A₂ B₂ X₂ D₂) (C.tensorHom (C.tensorHom fA fB) (C.tensorHom fX fD)) =
    C.comp (C.tensorHom (C.tensorHom fA fX) (C.tensorHom fB fD)) (midSwap4 C A₁ B₁ X₁ D₁) := by
  have hstep1 :
      C.comp (C.tensorHom (C.id A₂) (C.assocInv B₂ X₂ D₂))
        (C.tensorHom fA (C.tensorHom fB (C.tensorHom fX fD))) =
      C.comp (C.tensorHom fA (C.tensorHom (C.tensorHom fB fX) fD))
        (C.tensorHom (C.id A₁) (C.assocInv B₁ X₁ D₁)) := by
    rw [C.tensor_comp, C.tensor_comp, C.id_comp, C.comp_id, assocInv_nat]
  have hstep2 :
      C.comp (C.tensorHom (C.id A₂) (C.tensorHom (C.swap B₂ X₂) (C.id D₂)))
        (C.tensorHom fA (C.tensorHom (C.tensorHom fB fX) fD)) =
      C.comp (C.tensorHom fA (C.tensorHom (C.tensorHom fX fB) fD))
        (C.tensorHom (C.id A₁) (C.tensorHom (C.swap B₁ X₁) (C.id D₁))) := by
    simp only [C.tensor_comp, C.id_comp, C.comp_id, C.swap_nat]
  have hstep3 :
      C.comp (C.tensorHom (C.id A₂) (C.assoc X₂ B₂ D₂))
        (C.tensorHom fA (C.tensorHom (C.tensorHom fX fB) fD)) =
      C.comp (C.tensorHom fA (C.tensorHom fX (C.tensorHom fB fD)))
        (C.tensorHom (C.id A₁) (C.assoc X₁ B₁ D₁)) := by
    rw [C.tensor_comp, C.tensor_comp, C.id_comp, C.comp_id, C.assoc_nat]
  unfold midSwap4
  simp only [C.comp_assoc]
  rw [C.assoc_nat]
  rw [← C.comp_assoc (C.tensorHom (C.id A₂) (C.assocInv B₂ X₂ D₂)), hstep1]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.tensorHom (C.id A₂) (C.tensorHom (C.swap B₂ X₂) (C.id D₂))), hstep2]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.tensorHom (C.id A₂) (C.assoc X₂ B₂ D₂)), hstep3]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.assocInv A₂ X₂ (tensorObj B₂ D₂)), assocInv_nat]
  simp only [C.comp_assoc]

private theorem isDet_id (X : Obj) : IsDet C (C.id X) := by
  unfold IsDet
  rw [C.comp_id, C.tensor_id, C.id_comp]

private theorem isDet_comp {X Y Z : Obj} {g : Hom Y Z} {f : Hom X Y}
    (hg : IsDet C g) (hf : IsDet C f) : IsDet C (C.comp g f) := by
  unfold IsDet at *
  calc C.comp (C.copy Z) (C.comp g f)
      = C.comp (C.comp (C.copy Z) g) f := by rw [← C.comp_assoc]
    _ = C.comp (C.comp (C.tensorHom g g) (C.copy Y)) f := by rw [hg]
    _ = C.comp (C.tensorHom g g) (C.comp (C.copy Y) f) := by rw [C.comp_assoc]
    _ = C.comp (C.tensorHom g g) (C.comp (C.tensorHom f f) (C.copy X)) := by rw [hf]
    _ = C.comp (C.tensorHom (C.comp g f) (C.comp g f)) (C.copy X) := by
          rw [← C.comp_assoc, C.tensor_comp]

private theorem isDet_tensor {X₁ X₂ Y₁ Y₂ : Obj} {f₁ : Hom X₁ Y₁} {f₂ : Hom X₂ Y₂}
    (h₁ : IsDet C f₁) (h₂ : IsDet C f₂) : IsDet C (C.tensorHom f₁ f₂) := by
  unfold IsDet at *
  calc C.comp (C.copy (tensorObj Y₁ Y₂)) (C.tensorHom f₁ f₂)
      = C.comp (midSwap4 C Y₁ Y₁ Y₂ Y₂) (C.comp (C.tensorHom (C.copy Y₁) (C.copy Y₂)) (C.tensorHom f₁ f₂)) := by
          rw [C.copy_tensor]; unfold midSwap4; simp only [C.comp_assoc]
    _ = C.comp (midSwap4 C Y₁ Y₁ Y₂ Y₂) (C.tensorHom (C.comp (C.copy Y₁) f₁) (C.comp (C.copy Y₂) f₂)) := by
          rw [C.tensor_comp]
    _ = C.comp (midSwap4 C Y₁ Y₁ Y₂ Y₂)
          (C.comp (C.tensorHom (C.tensorHom f₁ f₁) (C.tensorHom f₂ f₂))
            (C.tensorHom (C.copy X₁) (C.copy X₂))) := by
          rw [h₁, h₂, C.tensor_comp]
    _ = C.comp (C.tensorHom (C.tensorHom f₁ f₂) (C.tensorHom f₁ f₂))
          (C.comp (midSwap4 C X₁ X₁ X₂ X₂) (C.tensorHom (C.copy X₁) (C.copy X₂))) := by
          rw [← C.comp_assoc, midSwap4_nat, C.comp_assoc]
    _ = C.comp (C.tensorHom (C.tensorHom f₁ f₂) (C.tensorHom f₁ f₂)) (C.copy (tensorObj X₁ X₂)) := by
          rw [C.copy_tensor]; unfold midSwap4; simp only [C.comp_assoc]

private theorem isDet_del (X : Obj) : IsDet C (C.del X) := by
  unfold IsDet
  have h : C.comp (C.lunit unitObj) (C.comp (C.copy unitObj) (C.del X)) =
           C.comp (C.lunit unitObj) (C.comp (C.tensorHom (C.del X) (C.del X)) (C.copy X)) := by
    rw [C.copy_unit, ← C.comp_assoc, C.lunit_inv, C.id_comp, ← C.comp_assoc,
        ← C.del_tensor, C.del_natural]
  calc C.comp (C.copy unitObj) (C.del X)
      = C.comp (C.comp (C.lunitInv unitObj) (C.lunit unitObj)) (C.comp (C.copy unitObj) (C.del X)) := by
          rw [C.inv_lunit, C.id_comp]
    _ = C.comp (C.lunitInv unitObj) (C.comp (C.lunit unitObj) (C.comp (C.copy unitObj) (C.del X))) := by
          rw [C.comp_assoc]
    _ = C.comp (C.lunitInv unitObj) (C.comp (C.lunit unitObj) (C.comp (C.tensorHom (C.del X) (C.del X)) (C.copy X))) := by
          rw [h]
    _ = C.comp (C.tensorHom (C.del X) (C.del X)) (C.copy X) := by
          rw [← C.comp_assoc, C.inv_lunit, C.id_comp]

private theorem isDet_copy (X : Obj) : IsDet C (C.copy X) := by
  unfold IsDet
  rw [copy_tensor_eq_midSwap4, C.comp_assoc]
  have hstep :
      C.comp (C.assoc X X (tensorObj X X)) (C.comp (C.tensorHom (C.copy X) (C.copy X)) (C.copy X)) =
      C.comp (C.tensorHom (C.id X) (C.tensorHom (C.id X) (C.copy X)))
        (C.comp (C.tensorHom (C.id X) (C.copy X)) (C.copy X)) := by
    calc C.comp (C.assoc X X (tensorObj X X)) (C.comp (C.tensorHom (C.copy X) (C.copy X)) (C.copy X))
        = C.comp (C.assoc X X (tensorObj X X))
            (C.comp (C.tensorHom (C.id (tensorObj X X)) (C.copy X))
              (C.comp (C.tensorHom (C.copy X) (C.id X)) (C.copy X))) := by
            rw [← C.comp_assoc (C.tensorHom (C.id (tensorObj X X)) (C.copy X)),
                C.tensor_comp, C.id_comp, C.comp_id]
      _ = C.comp (C.tensorHom (C.id X) (C.tensorHom (C.id X) (C.copy X)))
            (C.comp (C.assoc X X X) (C.comp (C.tensorHom (C.copy X) (C.id X)) (C.copy X))) := by
            rw [← C.comp_assoc, ← C.tensor_id X X, C.assoc_nat, C.comp_assoc]
      _ = C.comp (C.tensorHom (C.id X) (C.tensorHom (C.id X) (C.copy X)))
            (C.comp (C.tensorHom (C.id X) (C.copy X)) (C.copy X)) := by
            rw [C.copy_assoc]
  unfold midSwap4
  simp only [C.comp_assoc]
  rw [hstep]
  rw [← C.comp_assoc (C.tensorHom (C.id X) (C.assocInv X X X)),
      C.tensor_comp, C.id_comp,
      ← C.comp_assoc (C.tensorHom (C.id X) (C.comp (C.assocInv X X X) (C.tensorHom (C.id X) (C.copy X)))),
      C.tensor_comp, C.id_comp]
  have hinner :
      C.comp (C.assocInv X X X) (C.comp (C.tensorHom (C.id X) (C.copy X)) (C.copy X)) =
      C.comp (C.tensorHom (C.copy X) (C.id X)) (C.copy X) := by
    rw [← C.copy_assoc, ← C.comp_assoc, C.inv_assoc, C.id_comp]
  rw [C.comp_assoc (C.assocInv X X X), hinner]
  rw [← C.comp_assoc (C.tensorHom (C.id X) (C.tensorHom (C.swap X X) (C.id X))),
      C.tensor_comp, C.id_comp, ← C.comp_assoc (C.tensorHom (C.swap X X) (C.id X)),
      C.tensor_comp, C.copy_comm, C.id_comp]
  rw [← C.comp_assoc (C.tensorHom (C.id X) (C.assoc X X X)),
      C.tensor_comp, C.id_comp, C.copy_assoc]
  have hsplit : C.tensorHom (C.id X) (C.comp (C.tensorHom (C.id X) (C.copy X)) (C.copy X)) =
      C.comp (C.tensorHom (C.id X) (C.tensorHom (C.id X) (C.copy X))) (C.tensorHom (C.id X) (C.copy X)) := by
    rw [C.tensor_comp, C.id_comp]
  rw [hsplit]
  rw [C.comp_assoc (C.tensorHom (C.id X) (C.tensorHom (C.id X) (C.copy X))), ← hstep]
  rw [← C.comp_assoc, C.inv_assoc, C.id_comp]

private theorem isDet_runit (X : Obj) : IsDet C (C.runit X) := by
  unfold IsDet
  rw [copy_tensor_eq_midSwap4]
  symm
  unfold midSwap4
  rw [C.copy_unit]
  have hstep1 :
      C.comp (C.tensorHom (C.runit X) (C.runit X)) (C.assocInv X unitObj (tensorObj X unitObj)) =
      C.tensorHom (C.id X) (C.comp (C.lunit X) (C.tensorHom (C.id unitObj) (C.runit X))) := by
    calc C.comp (C.tensorHom (C.runit X) (C.runit X)) (C.assocInv X unitObj (tensorObj X unitObj))
        = C.comp (C.comp (C.tensorHom (C.runit X) (C.id X)) (C.tensorHom (C.id (tensorObj X unitObj)) (C.runit X)))
            (C.assocInv X unitObj (tensorObj X unitObj)) := by
            rw [C.tensor_comp, C.comp_id, C.id_comp]
      _ = C.comp (C.comp (C.tensorHom (C.id X) (C.lunit X)) (C.assoc X unitObj X))
            (C.comp (C.tensorHom (C.id (tensorObj X unitObj)) (C.runit X)) (C.assocInv X unitObj (tensorObj X unitObj))) := by
            rw [C.triangle, C.comp_assoc]
      _ = C.comp (C.tensorHom (C.id X) (C.lunit X))
            (C.comp (C.assoc X unitObj X)
              (C.comp (C.tensorHom (C.tensorHom (C.id X) (C.id unitObj)) (C.runit X)) (C.assocInv X unitObj (tensorObj X unitObj)))) := by
            rw [C.tensor_id, C.comp_assoc]
      _ = C.comp (C.tensorHom (C.id X) (C.lunit X))
            (C.comp (C.tensorHom (C.id X) (C.tensorHom (C.id unitObj) (C.runit X)))
              (C.comp (C.assoc X unitObj (tensorObj X unitObj)) (C.assocInv X unitObj (tensorObj X unitObj)))) := by
            rw [← C.comp_assoc (C.assoc X unitObj X), C.assoc_nat, C.comp_assoc]
      _ = C.tensorHom (C.id X) (C.comp (C.lunit X) (C.tensorHom (C.id unitObj) (C.runit X))) := by
            rw [C.assoc_inv, C.comp_id, C.tensor_comp, C.id_comp]
  have hmid :
      C.comp (C.comp (C.comp (C.comp (C.lunit X) (C.tensorHom (C.id unitObj) (C.runit X)))
        (C.assoc unitObj X unitObj))
        (C.tensorHom (C.swap X unitObj) (C.id unitObj)))
        (C.assocInv X unitObj unitObj) =
      C.comp (C.runit X) (C.tensorHom (C.id X) (C.lunit unitObj)) := by
    calc C.comp (C.comp (C.comp (C.comp (C.lunit X) (C.tensorHom (C.id unitObj) (C.runit X)))
            (C.assoc unitObj X unitObj))
            (C.tensorHom (C.swap X unitObj) (C.id unitObj)))
            (C.assocInv X unitObj unitObj)
        = C.comp (C.comp (C.comp (C.comp (C.runit X) (C.lunit (tensorObj X unitObj)))
            (C.assoc unitObj X unitObj))
            (C.tensorHom (C.swap X unitObj) (C.id unitObj)))
            (C.assocInv X unitObj unitObj) := by
            rw [C.lunit_nat]
      _ = C.comp (C.runit X)
            (C.comp (C.comp (C.lunit (tensorObj X unitObj)) (C.assoc unitObj X unitObj))
              (C.comp (C.tensorHom (C.swap X unitObj) (C.id unitObj)) (C.assocInv X unitObj unitObj))) := by
            simp only [C.comp_assoc]
      _ = C.comp (C.runit X)
            (C.comp (C.tensorHom (C.lunit X) (C.id unitObj))
              (C.comp (C.tensorHom (C.swap X unitObj) (C.id unitObj)) (C.assocInv X unitObj unitObj))) := by
            rw [lunit_tensor]
      _ = C.comp (C.runit X)
            (C.comp (C.tensorHom (C.runit X) (C.id unitObj)) (C.assocInv X unitObj unitObj)) := by
            rw [← C.comp_assoc (C.tensorHom (C.lunit X) (C.id unitObj)), C.tensor_comp, C.lunit_swap, C.id_comp]
      _ = C.comp (C.runit X) (C.tensorHom (C.id X) (C.lunit unitObj)) := by
            rw [← C.triangle, C.comp_assoc, C.assoc_inv, C.comp_id]
  simp only [← C.comp_assoc]
  rw [hstep1]
  rw [C.tensor_comp, C.id_comp, C.tensor_comp, C.id_comp, C.tensor_comp, C.id_comp, hmid]
  calc C.comp (C.comp (C.tensorHom (C.id X) (C.comp (C.runit X) (C.tensorHom (C.id X) (C.lunit unitObj))))
          (C.assoc X X (tensorObj unitObj unitObj)))
          (C.tensorHom (C.copy X) (C.lunitInv unitObj))
      = C.comp (C.tensorHom (C.id X) (C.runit X))
          (C.comp (C.tensorHom (C.id X) (C.tensorHom (C.id X) (C.lunit unitObj)))
            (C.comp (C.assoc X X (tensorObj unitObj unitObj)) (C.tensorHom (C.copy X) (C.lunitInv unitObj)))) := by
          simp only [C.comp_assoc]
          rw [← C.comp_assoc (C.tensorHom (C.id X) (C.runit X)), C.tensor_comp, C.id_comp]
    _ = C.comp (C.tensorHom (C.id X) (C.runit X))
          (C.comp (C.assoc X X unitObj)
            (C.comp (C.tensorHom (C.tensorHom (C.id X) (C.id X)) (C.lunit unitObj))
              (C.tensorHom (C.copy X) (C.lunitInv unitObj)))) := by
          rw [← C.comp_assoc (C.tensorHom (C.id X) (C.tensorHom (C.id X) (C.lunit unitObj))),
              ← C.assoc_nat, C.comp_assoc]
    _ = C.comp (C.comp (C.tensorHom (C.id X) (C.runit X)) (C.assoc X X unitObj))
          (C.tensorHom (C.copy X) (C.id unitObj)) := by
          rw [C.tensor_comp, C.tensor_id, C.id_comp, C.lunit_inv, ← C.comp_assoc]
    _ = C.comp (C.runit (tensorObj X X)) (C.tensorHom (C.copy X) (C.id unitObj)) := by
          rw [runit_tensor]
    _ = C.comp (C.copy X) (C.runit X) := C.runit_nat (C.copy X)

private theorem isDet_lunit (X : Obj) : IsDet C (C.lunit X) := by
  unfold IsDet
  rw [copy_tensor_eq_midSwap4]
  symm
  unfold midSwap4
  rw [C.copy_unit]
  have hstep1 :
      C.comp (C.tensorHom (C.lunit X) (C.lunit X)) (C.assocInv unitObj X (tensorObj unitObj X)) =
      C.comp (C.lunit (tensorObj X X)) (C.tensorHom (C.id unitObj) (C.tensorHom (C.id X) (C.lunit X))) := by
    calc C.comp (C.tensorHom (C.lunit X) (C.lunit X)) (C.assocInv unitObj X (tensorObj unitObj X))
        = C.comp (C.comp (C.tensorHom (C.id X) (C.lunit X)) (C.tensorHom (C.lunit X) (C.id (tensorObj unitObj X))))
            (C.assocInv unitObj X (tensorObj unitObj X)) := by
            rw [C.tensor_comp, C.id_comp, C.comp_id]
      _ = C.comp (C.tensorHom (C.id X) (C.lunit X))
            (C.comp (C.lunit (tensorObj X (tensorObj unitObj X)))
              (C.comp (C.assoc unitObj X (tensorObj unitObj X)) (C.assocInv unitObj X (tensorObj unitObj X)))) := by
            rw [← lunit_tensor, C.comp_assoc, C.comp_assoc]
      _ = C.comp (C.lunit (tensorObj X X)) (C.tensorHom (C.id unitObj) (C.tensorHom (C.id X) (C.lunit X))) := by
            rw [C.assoc_inv, C.comp_id, ← C.lunit_nat]
  have hmid :
      C.comp (C.comp (C.comp (C.tensorHom (C.id X) (C.lunit X))
        (C.assoc X unitObj X))
        (C.tensorHom (C.swap unitObj X) (C.id X)))
        (C.assocInv unitObj X X) =
      C.lunit (tensorObj X X) := by
    rw [C.triangle, C.tensor_comp, runit_swap, C.id_comp, ← lunit_tensor, C.comp_assoc, C.assoc_inv, C.comp_id]
  simp only [← C.comp_assoc]
  rw [hstep1]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.tensorHom (C.id unitObj) (C.tensorHom (C.id X) (C.lunit X))),
      C.tensor_comp, C.id_comp]
  rw [← C.comp_assoc (C.tensorHom (C.id unitObj) _), C.tensor_comp, C.id_comp]
  rw [← C.comp_assoc (C.tensorHom (C.id unitObj) _), C.tensor_comp, C.id_comp, hmid]
  rw [← C.comp_assoc (C.lunit (tensorObj X X)), C.lunit_nat, C.comp_assoc,
      ← C.comp_assoc (C.lunit (tensorObj unitObj (tensorObj X X))),
      lunit_tensor, C.tensor_comp, C.lunit_inv, C.id_comp, C.lunit_nat]

private theorem isDet_fstProj (X Y : Obj) : IsDet C (fstProj C X Y) :=
  isDet_comp C (isDet_runit C X) (isDet_tensor C (isDet_id C X) (isDet_del C Y))

private theorem isDet_sndProj (X Y : Obj) : IsDet C (sndProj C X Y) :=
  isDet_comp C (isDet_lunit C Y) (isDet_tensor C (isDet_del C X) (isDet_id C Y))

private theorem copy_del_right_inv (X : Obj) :
    C.comp (C.tensorHom (C.id X) (C.del X)) (C.copy X) = C.runitInv X := by
  calc C.comp (C.tensorHom (C.id X) (C.del X)) (C.copy X)
      = C.comp (C.comp (C.runitInv X) (C.runit X)) (C.comp (C.tensorHom (C.id X) (C.del X)) (C.copy X)) := by
          rw [C.inv_runit, C.id_comp]
    _ = C.comp (C.runitInv X) (C.comp (C.runit X) (C.comp (C.tensorHom (C.id X) (C.del X)) (C.copy X))) := by
          rw [C.comp_assoc]
    _ = C.runitInv X := by rw [C.copy_del_right, C.comp_id]

private theorem copy_del_left_inv (X : Obj) :
    C.comp (C.tensorHom (C.del X) (C.id X)) (C.copy X) = C.lunitInv X := by
  calc C.comp (C.tensorHom (C.del X) (C.id X)) (C.copy X)
      = C.comp (C.comp (C.lunitInv X) (C.lunit X)) (C.comp (C.tensorHom (C.del X) (C.id X)) (C.copy X)) := by
          rw [C.inv_lunit, C.id_comp]
    _ = C.comp (C.lunitInv X) (C.comp (C.lunit X) (C.comp (C.tensorHom (C.del X) (C.id X)) (C.copy X))) := by
          rw [C.comp_assoc]
    _ = C.lunitInv X := by rw [C.copy_del_left, C.comp_id]

private theorem pair_fst_snd (X Y : Obj) :
    C.comp (C.tensorHom (fstProj C X Y) (sndProj C X Y)) (C.copy (tensorObj X Y)) =
    C.id (tensorObj X Y) := by
  rw [copy_tensor_eq_midSwap4]
  have h1 : C.tensorHom (fstProj C X Y) (sndProj C X Y) =
      C.comp (C.tensorHom (C.runit X) (C.lunit Y))
        (C.tensorHom (C.tensorHom (C.id X) (C.del Y)) (C.tensorHom (C.del X) (C.id Y))) := by
    unfold fstProj sndProj
    rw [C.tensor_comp]
  rw [h1, C.comp_assoc, ← C.comp_assoc (C.tensorHom (C.tensorHom (C.id X) (C.del Y)) _),
      ← midSwap4_nat, C.comp_assoc, C.tensor_comp, copy_del_right_inv, copy_del_left_inv]
  have hmidId : midSwap4 C X unitObj unitObj Y =
      C.id (tensorObj (tensorObj X unitObj) (tensorObj unitObj Y)) := by
    unfold midSwap4
    rw [swap_unit_unit, C.tensor_id, C.tensor_id, C.id_comp,
        ← C.comp_assoc (C.tensorHom (C.id X) (C.assoc unitObj unitObj Y)),
        C.tensor_comp, C.id_comp, C.assoc_inv, C.tensor_id, C.id_comp, C.inv_assoc]
  rw [hmidId, C.id_comp, C.tensor_comp, C.runit_inv, C.lunit_inv, C.tensor_id]

private theorem pair_fst_snd_comp {X Y A B : Obj} (f : Hom X A) (g : Hom Y B) :
    C.comp (C.tensorHom (C.comp f (fstProj C X Y)) (C.comp g (sndProj C X Y)))
      (C.copy (tensorObj X Y)) = C.tensorHom f g := by
  calc C.comp (C.tensorHom (C.comp f (fstProj C X Y)) (C.comp g (sndProj C X Y))) (C.copy (tensorObj X Y))
      = C.comp (C.tensorHom f g)
          (C.comp (C.tensorHom (fstProj C X Y) (sndProj C X Y)) (C.copy (tensorObj X Y))) := by
          rw [← C.comp_assoc, C.tensor_comp]
    _ = C.tensorHom f g := by rw [pair_fst_snd, C.comp_id]

private theorem lunit_midSwap4 (B X D : Obj) :
    C.comp (C.tensorHom (C.lunit X) (C.id (tensorObj B D))) (midSwap4 C unitObj B X D) =
    C.comp (C.assoc X B D)
      (C.comp (C.tensorHom (C.swap B X) (C.id D))
        (C.comp (C.assocInv B X D) (C.tensorHom (C.lunit B) (C.id (tensorObj X D))))) := by
  unfold midSwap4
  simp only [← C.comp_assoc]
  have h1 : C.comp (C.tensorHom (C.lunit X) (C.id (tensorObj B D)))
      (C.assocInv unitObj X (tensorObj B D)) = C.lunit (tensorObj X (tensorObj B D)) := by
    rw [← lunit_tensor, C.comp_assoc, C.assoc_inv, C.comp_id]
  rw [h1, C.lunit_nat]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.lunit (tensorObj (tensorObj X B) D)), C.lunit_nat, C.comp_assoc,
      ← C.comp_assoc (C.lunit (tensorObj (tensorObj B X) D)), C.lunit_nat, C.comp_assoc,
      lunit_tensor]

private theorem midSwap4_runit_lunit (A X D : Obj) :
    C.comp (C.tensorHom (C.id (tensorObj A X)) (C.lunit D)) (midSwap4 C A unitObj X D) =
    C.comp (C.assocInv A X D) (C.tensorHom (C.runit A) (C.id (tensorObj X D))) := by
  unfold midSwap4
  simp only [← C.comp_assoc]
  have h1 : C.comp (C.tensorHom (C.id (tensorObj A X)) (C.lunit D)) (C.assocInv A X (tensorObj unitObj D)) =
      C.comp (C.assocInv A X D) (C.tensorHom (C.id A) (C.tensorHom (C.id X) (C.lunit D))) := by
    rw [← C.tensor_id A X, ← assocInv_nat]
  rw [h1]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.tensorHom (C.id A) (C.tensorHom (C.id X) (C.lunit D))),
      C.tensor_comp, C.id_comp, C.triangle]
  rw [← C.comp_assoc (C.tensorHom (C.id A) (C.tensorHom (C.runit X) (C.id D))),
      C.tensor_comp, C.id_comp, C.tensor_comp, runit_swap, C.id_comp]
  rw [← C.comp_assoc (C.tensorHom (C.id A) (C.tensorHom (C.lunit X) (C.id D))),
      C.tensor_comp, C.id_comp, ← lunit_tensor, C.comp_assoc, C.assoc_inv, C.comp_id]
  rw [C.triangle]

private theorem sndProj_copy_let {Γ A : Obj} (f : Hom Γ A) :
    C.comp (C.tensorHom (sndProj C A Γ) (C.id (tensorObj A Γ)))
      (C.comp (C.copy (tensorObj A Γ)) (C.comp (C.tensorHom f (C.id Γ)) (C.copy Γ))) =
    C.comp (C.tensorHom (C.id Γ) (C.tensorHom f (C.id Γ)))
      (C.comp (C.tensorHom (C.id Γ) (C.copy Γ)) (C.copy Γ)) := by
  rw [copy_tensor_eq_midSwap4, C.comp_assoc (midSwap4 C A A Γ Γ)]
  rw [← C.comp_assoc (C.tensorHom (C.copy A) (C.copy Γ)), C.tensor_comp, C.comp_id]
  have h1 : C.tensorHom (sndProj C A Γ) (C.id (tensorObj A Γ)) =
      C.comp (C.tensorHom (C.lunit Γ) (C.id (tensorObj A Γ)))
        (C.tensorHom (C.tensorHom (C.del A) (C.id Γ)) (C.tensorHom (C.id A) (C.id Γ))) := by
    unfold sndProj
    rw [C.tensor_id, C.tensor_comp, C.id_comp]
  rw [h1, C.comp_assoc, ← C.comp_assoc (C.tensorHom (C.tensorHom (C.del A) (C.id Γ)) _),
      ← midSwap4_nat, C.comp_assoc, ← C.comp_assoc (C.tensorHom (C.tensorHom (C.del A) (C.id A)) _),
      C.tensor_comp, C.tensor_id, C.id_comp, ← C.comp_assoc (C.tensorHom (C.del A) (C.id A)),
      copy_del_left_inv]
  rw [← C.comp_assoc (C.tensorHom (C.lunit Γ) (C.id (tensorObj A Γ))), lunit_midSwap4]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.tensorHom (C.lunit A) (C.id (tensorObj Γ Γ))),
      C.tensor_comp, ← C.comp_assoc (C.lunit A), C.lunit_inv, C.id_comp, C.id_comp]
  have h2 : C.comp (C.tensorHom f (C.copy Γ)) (C.copy Γ) =
      C.comp (C.tensorHom f (C.tensorHom (C.id Γ) (C.id Γ)))
        (C.comp (C.tensorHom (C.id Γ) (C.copy Γ)) (C.copy Γ)) := by
    rw [← C.comp_assoc, C.tensor_comp, C.comp_id, C.tensor_id, C.id_comp]
  have hswap : C.tensorHom (C.comp (C.tensorHom (C.id Γ) f) (C.swap Γ Γ)) (C.id Γ) =
      C.comp (C.tensorHom (C.tensorHom (C.id Γ) f) (C.id Γ)) (C.tensorHom (C.swap Γ Γ) (C.id Γ)) := by
    rw [C.tensor_comp, C.comp_id]
  rw [h2, ← C.comp_assoc (C.assocInv A Γ Γ), assocInv_nat, C.comp_assoc,
      ← C.comp_assoc (C.tensorHom (C.swap A Γ) (C.id Γ)), C.tensor_comp, C.swap_nat, C.id_comp,
      hswap, C.comp_assoc, ← C.comp_assoc (C.assoc Γ A Γ), C.assoc_nat, C.comp_assoc]
  have h3 :
      C.comp (C.assoc Γ Γ Γ)
        (C.comp (C.tensorHom (C.swap Γ Γ) (C.id Γ))
          (C.comp (C.assocInv Γ Γ Γ) (C.comp (C.tensorHom (C.id Γ) (C.copy Γ)) (C.copy Γ)))) =
      C.comp (C.tensorHom (C.id Γ) (C.copy Γ)) (C.copy Γ) := by
    have hinv : C.comp (C.assocInv Γ Γ Γ) (C.comp (C.tensorHom (C.id Γ) (C.copy Γ)) (C.copy Γ)) =
        C.comp (C.tensorHom (C.copy Γ) (C.id Γ)) (C.copy Γ) := by
      rw [← C.copy_assoc, ← C.comp_assoc, C.inv_assoc, C.id_comp]
    rw [hinv, ← C.comp_assoc (C.tensorHom (C.swap Γ Γ) (C.id Γ)),
        C.tensor_comp, C.copy_comm, C.id_comp, C.copy_assoc]
  rw [h3]

private theorem id_sndProj_copy_let {Γ A : Obj} (f : Hom Γ A) :
    C.comp (C.tensorHom (C.id (tensorObj A Γ)) (sndProj C A Γ))
      (C.comp (C.copy (tensorObj A Γ)) (C.comp (C.tensorHom f (C.id Γ)) (C.copy Γ))) =
    C.comp (C.tensorHom (C.comp (C.tensorHom f (C.id Γ)) (C.copy Γ)) (C.id Γ)) (C.copy Γ) := by
  rw [copy_tensor_eq_midSwap4, C.comp_assoc (midSwap4 C A A Γ Γ)]
  rw [← C.comp_assoc (C.tensorHom (C.copy A) (C.copy Γ)), C.tensor_comp, C.comp_id]
  have h1 : C.tensorHom (C.id (tensorObj A Γ)) (sndProj C A Γ) =
      C.comp (C.tensorHom (C.id (tensorObj A Γ)) (C.lunit Γ))
        (C.tensorHom (C.tensorHom (C.id A) (C.id Γ)) (C.tensorHom (C.del A) (C.id Γ))) := by
    unfold sndProj
    rw [C.tensor_id, C.tensor_comp, C.id_comp]
  rw [h1, C.comp_assoc, ← C.comp_assoc (C.tensorHom (C.tensorHom (C.id A) (C.id Γ)) _),
      ← midSwap4_nat, C.comp_assoc, ← C.comp_assoc (C.tensorHom (C.tensorHom (C.id A) (C.del A)) _),
      C.tensor_comp, C.tensor_id, C.id_comp, ← C.comp_assoc (C.tensorHom (C.id A) (C.del A)),
      copy_del_right_inv]
  rw [← C.comp_assoc (C.tensorHom (C.id (tensorObj A Γ)) (C.lunit Γ)), midSwap4_runit_lunit]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.tensorHom (C.runit A) (C.id (tensorObj Γ Γ))),
      C.tensor_comp, ← C.comp_assoc (C.runit A), C.runit_inv, C.id_comp, C.id_comp]
  have h2 : C.comp (C.tensorHom f (C.copy Γ)) (C.copy Γ) =
      C.comp (C.tensorHom f (C.tensorHom (C.id Γ) (C.id Γ)))
        (C.comp (C.tensorHom (C.id Γ) (C.copy Γ)) (C.copy Γ)) := by
    rw [← C.comp_assoc, C.tensor_comp, C.comp_id, C.tensor_id, C.id_comp]
  rw [h2, ← C.comp_assoc (C.assocInv A Γ Γ), assocInv_nat, C.comp_assoc,
      ← C.copy_assoc, ← C.comp_assoc (C.assocInv Γ Γ Γ), C.inv_assoc, C.id_comp,
      ← C.comp_assoc, C.tensor_comp, C.id_comp]

/-- Swap top two factors `A₁ ⊗ (A₂ ⊗ Γ) → A₂ ⊗ (A₁ ⊗ Γ)`. -/
private def swapTopHom (A₁ A₂ Γ : Obj) :
    Hom (tensorObj A₁ (tensorObj A₂ Γ)) (tensorObj A₂ (tensorObj A₁ Γ)) :=
  C.comp (C.assoc A₂ A₁ Γ)
    (C.comp (C.tensorHom (C.swap A₁ A₂) (C.id Γ)) (C.assocInv A₁ A₂ Γ))

private theorem swapTopHom_eq_pair (A₁ A₂ Γ : Obj) :
    C.comp (C.tensorHom (C.comp (fstProj C A₂ Γ) (sndProj C A₁ (tensorObj A₂ Γ)))
      (C.tensorHom (C.id A₁) (sndProj C A₂ Γ))) (C.copy (tensorObj A₁ (tensorObj A₂ Γ))) =
    swapTopHom C A₁ A₂ Γ := by
  rw [copy_tensor_eq_midSwap4]
  have h1 :
      C.tensorHom (C.comp (fstProj C A₂ Γ) (sndProj C A₁ (tensorObj A₂ Γ)))
        (C.tensorHom (C.id A₁) (sndProj C A₂ Γ)) =
      C.comp (C.tensorHom (C.lunit A₂) (C.id (tensorObj A₁ Γ)))
        (C.tensorHom (C.tensorHom (C.del A₁) (fstProj C A₂ Γ))
          (C.tensorHom (C.id A₁) (sndProj C A₂ Γ))) := by
    rw [C.tensor_comp, C.id_comp]
    congr 1
    unfold sndProj
    rw [← C.comp_assoc, ← C.lunit_nat, C.comp_assoc, C.tensor_comp, C.comp_id, C.id_comp]
  rw [h1, C.comp_assoc, ← C.comp_assoc (C.tensorHom (C.tensorHom (C.del A₁) (fstProj C A₂ Γ)) _),
      ← midSwap4_nat, C.comp_assoc,
      C.tensor_comp, copy_del_left_inv, pair_fst_snd]
  rw [← C.comp_assoc (C.tensorHom (C.lunit A₂) (C.id (tensorObj A₁ Γ))), lunit_midSwap4]
  simp only [C.comp_assoc]
  rw [C.tensor_comp, C.lunit_inv, C.id_comp, C.tensor_id, C.comp_id]
  rfl

end MarkovAlgebra

/-! ## Part B: Renamings, Universal Soundness (Part 1), and Determinism Characterization (Part 2) -/

section Soundness

variable {Obj : Type} {Hom : Obj → Obj → Type}
variable {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
variable {C : MarkovCat Obj Hom unitObj tensorObj}
variable {S : Sig} (I : Interp S C)

private def denoteRen : ∀ {Γ Δ : Ctx S.Base}, Ren Γ Δ → Hom (denoteCtx I Δ) (denoteCtx I Γ)
  | [], _, _ => C.del _
  | _ :: _, _, ρ =>
      C.comp (C.tensorHom (denoteVar I (ρ .here)) (denoteRen (fun v => ρ (.there v)))) (C.copy _)

private theorem isDet_var : ∀ {Γ : Ctx S.Base} {A : Ty S.Base} (v : Var Γ A),
    IsDet C (denoteVar I v)
  | _ :: _, _, .here => isDet_fstProj C _ _
  | _ :: _, _, .there v => isDet_comp C (isDet_var v) (isDet_sndProj C _ _)

private theorem isDet_ren : ∀ {Γ Δ : Ctx S.Base} (ρ : Ren Γ Δ),
    IsDet C (denoteRen I ρ)
  | [], _, _ => isDet_del C _
  | _ :: _, _, ρ =>
      isDet_comp C
        (isDet_tensor C (isDet_var I (ρ .here)) (isDet_ren (fun v => ρ (.there v))))
        (isDet_copy C _)

private theorem denoteRen_var : ∀ {Γ Δ : Ctx S.Base} {A : Ty S.Base}
    (ρ : Ren Γ Δ) (v : Var Γ A),
    denoteVar I (ρ v) = C.comp (denoteVar I v) (denoteRen I ρ)
  | _ :: _, _, _, _, .here => (fstProj_pair C _ _).symm
  | _ :: _, _, _, ρ, .there v =>
      (denoteRen_var (fun w => ρ (.there w)) v).trans <|
      (congrArg (C.comp (denoteVar I v))
        (sndProj_pair C (denoteVar I (ρ .here)) (denoteRen I (fun w => ρ (.there w)))).symm).trans
      (C.comp_assoc (denoteVar I v) _ _).symm

private theorem denoteRen_comp_there : ∀ {Γ Δ : Ctx S.Base} {D : Ty S.Base} (ρ : Ren Γ Δ),
    denoteRen I (fun {A} (v : Var Γ A) => Var.there (C := D) (ρ v)) =
    C.comp (denoteRen I ρ) (sndProj C (denoteTy I D) (denoteCtx I Δ))
  | [], _, _, _ => (C.del_natural _).symm
  | _ :: _, _, _, ρ => by
      dsimp [denoteRen, denoteVar]
      rw [denoteRen_comp_there (fun v => ρ (.there v))]
      calc C.comp (C.tensorHom (C.comp (denoteVar I (ρ .here)) (sndProj C _ _))
              (C.comp (denoteRen I (fun v => ρ (.there v))) (sndProj C _ _))) (C.copy _)
          = C.comp (C.tensorHom (denoteVar I (ρ .here)) (denoteRen I (fun v => ρ (.there v))))
              (C.comp (C.tensorHom (sndProj C _ _) (sndProj C _ _)) (C.copy _)) := by
              rw [← C.comp_assoc, C.tensor_comp]
        _ = C.comp (C.tensorHom (denoteVar I (ρ .here)) (denoteRen I (fun v => ρ (.there v))))
              (C.comp (C.copy _) (sndProj C _ _)) := by
              rw [← isDet_sndProj C _ _]
        _ = C.comp (C.comp (C.tensorHom (denoteVar I (ρ .here)) (denoteRen I (fun v => ρ (.there v)))) (C.copy _))
              (sndProj C _ _) := by
              rw [C.comp_assoc]

private theorem denoteRen_id : ∀ {Γ : Ctx S.Base},
    denoteRen I (fun {A} (v : Var Γ A) => v) = C.id (denoteCtx I Γ)
  | [] => C.del_unit
  | A :: Γ =>
      (congrArg (fun k => C.comp (C.tensorHom (fstProj C (denoteTy I A) (denoteCtx I Γ)) k)
          (C.copy (tensorObj (denoteTy I A) (denoteCtx I Γ))))
        ((denoteRen_comp_there I (fun v => v)).trans <|
         (congrArg (fun f => C.comp f _) (denoteRen_id (Γ := Γ))).trans
         (C.id_comp _))).trans
      (pair_fst_snd C (denoteTy I A) (denoteCtx I Γ))

private theorem denoteRen_wk {Γ : Ctx S.Base} {D : Ty S.Base} :
    denoteRen I (fun {A} (v : Var Γ A) => Var.there (C := D) v) =
    sndProj C (denoteTy I D) (denoteCtx I Γ) := by
  rw [denoteRen_comp_there I (fun v => v), denoteRen_id, C.id_comp]

private theorem denoteRen_lift {Γ Δ : Ctx S.Base} {D : Ty S.Base} (ρ : Ren Γ Δ) :
    denoteRen I (liftRen (C := D) ρ) = C.tensorHom (C.id (denoteTy I D)) (denoteRen I ρ) :=
  (congrArg (fun k => C.comp (C.tensorHom (fstProj C (denoteTy I D) (denoteCtx I Δ)) k)
      (C.copy (tensorObj (denoteTy I D) (denoteCtx I Δ))))
    (denoteRen_comp_there I ρ)).trans <|
  (congrArg (fun k => C.comp (C.tensorHom k _) (C.copy _))
    (C.id_comp (fstProj C (denoteTy I D) (denoteCtx I Δ))).symm).trans <|
  pair_fst_snd_comp C (C.id (denoteTy I D)) (denoteRen I ρ)

private theorem denoteRen_wk2 {Γ : Ctx S.Base} {A B : Ty S.Base} :
    denoteRen I (liftRen (C := B) (fun {D} (v : Var Γ D) => Var.there (C := A) v)) =
    C.tensorHom (C.id (denoteTy I B)) (sndProj C (denoteTy I A) (denoteCtx I Γ)) :=
  (denoteRen_lift I (fun v => Var.there v)).trans
    (congrArg (C.tensorHom (C.id (denoteTy I B))) (denoteRen_wk I))

private theorem denoteRen_substTopVar {Γ : Ctx S.Base} {A : Ty S.Base} (v : Var Γ A) :
    denoteRen I (substTopVarRen v) =
    C.comp (C.tensorHom (denoteVar I v) (C.id (denoteCtx I Γ))) (C.copy (denoteCtx I Γ)) :=
  congrArg (fun k => C.comp (C.tensorHom (denoteVar I v) k) (C.copy (denoteCtx I Γ))) (denoteRen_id I)

private theorem denoteRen_swapTop {Γ : Ctx S.Base} {A₁ A₂ : Ty S.Base} :
    denoteRen I (swapTopRen (Γ := Γ) (A₁ := A₁) (A₂ := A₂)) =
    swapTopHom C (denoteTy I A₁) (denoteTy I A₂) (denoteCtx I Γ) := by
  let X₁ := denoteTy I A₁
  let X₂ := denoteTy I A₂
  let G := denoteCtx I Γ
  have htail :
      denoteRen I (fun {D} (v : Var Γ D) => Var.there (C := A₁) (Var.there (C := A₂) v)) =
      C.comp (sndProj C X₂ G) (sndProj C X₁ (tensorObj X₂ G)) := by
    rw [denoteRen_comp_there I (fun v => Var.there v), denoteRen_wk]; rfl
  have hinner :
      C.comp (C.tensorHom (fstProj C X₁ (tensorObj X₂ G))
        (C.comp (sndProj C X₂ G) (sndProj C X₁ (tensorObj X₂ G))))
        (C.copy (tensorObj X₁ (tensorObj X₂ G))) =
      C.tensorHom (C.id X₁) (sndProj C X₂ G) := by
    rw [← C.id_comp (fstProj C X₁ (tensorObj X₂ G)), pair_fst_snd_comp]
  exact (congrArg (fun k =>
      C.comp (C.tensorHom (C.comp (fstProj C X₂ G) (sndProj C X₁ (tensorObj X₂ G)))
        (C.comp (C.tensorHom (fstProj C X₁ (tensorObj X₂ G)) k) (C.copy (tensorObj X₁ (tensorObj X₂ G)))))
        (C.copy (tensorObj X₁ (tensorObj X₂ G)))) htail).trans <|
    (congrArg (fun k =>
      C.comp (C.tensorHom (C.comp (fstProj C X₂ G) (sndProj C X₁ (tensorObj X₂ G))) k)
        (C.copy (tensorObj X₁ (tensorObj X₂ G)))) hinner).trans <|
    swapTopHom_eq_pair C X₁ X₂ G

private theorem denote_renTerm : ∀ {Γ Δ : Ctx S.Base} (ρ : Ren Γ Δ) {A : Ty S.Base} (t : Term S Γ A),
    denoteTerm I (renTerm ρ t) = C.comp (denoteTerm I t) (denoteRen I ρ)
  | _, _, ρ, _, .var v => denoteRen_var I ρ v
  | _, _, ρ, _, .tt => (C.del_natural _).symm
  | _, _, ρ, _, .op f t =>
      (congrArg (C.comp _) (denote_renTerm ρ t)).trans (C.comp_assoc _ _ _).symm
  | _, _, ρ, _, .pair t u =>
      (congrArg (fun k => C.comp k (C.copy _))
        ((congrArg (fun f => C.tensorHom f _) (denote_renTerm ρ t)).trans <|
         (congrArg (C.tensorHom _) (denote_renTerm ρ u)).trans <|
         (C.tensor_comp (denoteTerm I t) (denoteTerm I u) (denoteRen I ρ) (denoteRen I ρ)).symm)).trans <|
      (C.comp_assoc _ _ _).trans <|
      (congrArg (C.comp _) (isDet_ren I ρ).symm).trans (C.comp_assoc _ _ _).symm
  | _, _, ρ, _, .fst t =>
      (congrArg (C.comp _) (denote_renTerm ρ t)).trans (C.comp_assoc _ _ _).symm
  | _, _, ρ, _, .snd t =>
      (congrArg (C.comp _) (denote_renTerm ρ t)).trans (C.comp_assoc _ _ _).symm
  | _, _, ρ, _, .letIn t u => by
      dsimp [renTerm, denoteTerm]
      rw [denote_renTerm ρ t, denote_renTerm (liftRen ρ) u, denoteRen_lift]
      let hu : Hom (tensorObj (denoteTy I _) (denoteCtx I _)) (denoteTy I _) := denoteTerm I u
      change C.comp (C.comp hu (C.tensorHom (C.id _) (denoteRen I ρ)))
          (C.comp (C.tensorHom (C.comp (denoteTerm I t) (denoteRen I ρ)) (C.id _)) (C.copy _)) =
        C.comp (C.comp hu (C.comp (C.tensorHom (denoteTerm I t) (C.id _)) (C.copy _))) (denoteRen I ρ)
      calc C.comp (C.comp hu (C.tensorHom (C.id _) (denoteRen I ρ)))
              (C.comp (C.tensorHom (C.comp (denoteTerm I t) (denoteRen I ρ)) (C.id _)) (C.copy _))
          = C.comp hu
              (C.comp (C.tensorHom (C.comp (denoteTerm I t) (denoteRen I ρ)) (denoteRen I ρ)) (C.copy _)) := by
              rw [C.comp_assoc, ← C.comp_assoc (C.tensorHom (C.id _) (denoteRen I ρ)),
                  C.tensor_comp, C.id_comp, C.comp_id]
        _ = C.comp hu
              (C.comp (C.tensorHom (denoteTerm I t) (C.id _))
                (C.comp (C.tensorHom (denoteRen I ρ) (denoteRen I ρ)) (C.copy _))) := by
              rw [← C.comp_assoc (C.tensorHom (denoteTerm I t) (C.id _)), C.tensor_comp, C.id_comp]
        _ = C.comp hu
              (C.comp (C.tensorHom (denoteTerm I t) (C.id _)) (C.comp (C.copy _) (denoteRen I ρ))) := by
              rw [← isDet_ren I ρ]
        _ = C.comp (C.comp hu (C.comp (C.tensorHom (denoteTerm I t) (C.id _)) (C.copy _)))
              (denoteRen I ρ) := by
              simp only [C.comp_assoc]

/-- Part 1: Universal soundness of `MarkovEquiv` in any Markov category `C`. -/
private theorem soundness {Γ : Ctx S.Base} {A : Ty S.Base} {t₁ t₂ : Term S Γ A}
    (h : MarkovEquiv t₁ t₂) : denoteTerm I t₁ = denoteTerm I t₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cong_op _ _ ih => dsimp [denoteTerm]; rw [ih]
  | cong_pair _ _ ih₁ ih₂ => dsimp [denoteTerm]; rw [ih₁, ih₂]
  | cong_fst _ ih => dsimp [denoteTerm]; rw [ih]
  | cong_snd _ ih => dsimp [denoteTerm]; rw [ih]
  | cong_letIn _ _ ih₁ ih₂ => dsimp [denoteTerm]; rw [ih₁, ih₂]
  | unit_eta t => exact del_unique C (denoteTerm I t)
  | let_discard t u =>
      dsimp [denoteTerm, wkTerm]
      rw [denote_renTerm I (fun v => .there v) u, denoteRen_wk]
      exact (C.comp_assoc (denoteTerm I u) (sndProj C (denoteTy I _) (denoteCtx I _)) _).trans <|
        (congrArg (C.comp (denoteTerm I u)) (sndProj_pair C (denoteTerm I t) (C.id (denoteCtx I _)))).trans
          (C.comp_id _)
  | let_id t =>
      exact fstProj_pair C (denoteTerm I t) (C.id (denoteCtx I _))
  | fst_pair t u => exact fstProj_pair C (denoteTerm I t) (denoteTerm I u)
  | snd_pair t u => exact sndProj_pair C (denoteTerm I t) (denoteTerm I u)
  | @let_pair_eta Γ' A' B' t =>
      let X := denoteTy I A'
      let Y := denoteTy I B'
      let G := denoteCtx I Γ'
      have h1 :
          C.comp (C.tensorHom (C.comp (fstProj C X Y) (fstProj C (tensorObj X Y) G))
            (C.comp (sndProj C X Y) (fstProj C (tensorObj X Y) G))) (C.copy (tensorObj (tensorObj X Y) G)) =
          fstProj C (tensorObj X Y) G := by
        calc C.comp (C.tensorHom (C.comp (fstProj C X Y) (fstProj C (tensorObj X Y) G))
                (C.comp (sndProj C X Y) (fstProj C (tensorObj X Y) G))) (C.copy (tensorObj (tensorObj X Y) G))
            = C.comp (C.tensorHom (fstProj C X Y) (sndProj C X Y))
                (C.comp (C.tensorHom (fstProj C (tensorObj X Y) G) (fstProj C (tensorObj X Y) G))
                  (C.copy (tensorObj (tensorObj X Y) G))) := by
                rw [← C.comp_assoc, C.tensor_comp]
          _ = C.comp (C.tensorHom (fstProj C X Y) (sndProj C X Y))
                (C.comp (C.copy (tensorObj X Y)) (fstProj C (tensorObj X Y) G)) := by
                rw [← isDet_fstProj C (tensorObj X Y) G]
          _ = fstProj C (tensorObj X Y) G := by
                rw [← C.comp_assoc, pair_fst_snd, C.id_comp]
      let ht : Hom G (tensorObj X Y) := denoteTerm I t
      change C.comp (C.comp (C.tensorHom (C.comp (fstProj C X Y) (fstProj C (tensorObj X Y) G))
          (C.comp (sndProj C X Y) (fstProj C (tensorObj X Y) G))) (C.copy (tensorObj (tensorObj X Y) G)))
          (C.comp (C.tensorHom ht (C.id G)) (C.copy G)) = ht
      rw [h1, fstProj_pair]
  | let_var v u =>
      dsimp [denoteTerm, substTopVar]
      rw [denote_renTerm I (substTopVarRen v) u, denoteRen_substTopVar]
      rfl
  | @let_comm Γ' A₁' A₂' B' t₁ t₂ u =>
      dsimp [denoteTerm, wkTerm, swapTopTerm]
      rw [denote_renTerm I (fun v => .there v) t₂, denoteRen_wk,
          denote_renTerm I (fun v => .there v) t₁, denoteRen_wk,
          denote_renTerm I swapTopRen u, denoteRen_swapTop]
      dsimp only [denoteCtx]
      have hLHS :
          C.comp (C.tensorHom (C.comp (denoteTerm I t₂) (sndProj C _ _)) (C.id _))
            (C.comp (C.copy _) (C.comp (C.tensorHom (denoteTerm I t₁) (C.id _)) (C.copy _))) =
          C.comp (C.tensorHom (denoteTerm I t₂) (C.tensorHom (denoteTerm I t₁) (C.id _)))
            (C.comp (C.tensorHom (C.id _) (C.copy _)) (C.copy _)) := by
        calc C.comp (C.tensorHom (C.comp (denoteTerm I t₂) (sndProj C _ _)) (C.id _))
                (C.comp (C.copy _) (C.comp (C.tensorHom (denoteTerm I t₁) (C.id _)) (C.copy _)))
            = C.comp (C.tensorHom (denoteTerm I t₂) (C.id _))
                (C.comp (C.tensorHom (sndProj C _ _) (C.id _))
                  (C.comp (C.copy _) (C.comp (C.tensorHom (denoteTerm I t₁) (C.id _)) (C.copy _)))) := by
                rw [← C.comp_assoc (C.tensorHom (denoteTerm I t₂) (C.id _)), C.tensor_comp, C.id_comp]
          _ = C.comp (C.tensorHom (denoteTerm I t₂) (C.id _))
                (C.comp (C.tensorHom (C.id _) (C.tensorHom (denoteTerm I t₁) (C.id _)))
                  (C.comp (C.tensorHom (C.id _) (C.copy _)) (C.copy _))) := by
                rw [sndProj_copy_let]
          _ = C.comp (C.tensorHom (denoteTerm I t₂) (C.tensorHom (denoteTerm I t₁) (C.id _)))
                (C.comp (C.tensorHom (C.id _) (C.copy _)) (C.copy _)) := by
                rw [← C.comp_assoc (C.tensorHom (denoteTerm I t₂) (C.id _)),
                    C.tensor_comp, C.comp_id, C.id_comp]
      have hRHS :
          C.comp (C.tensorHom (C.comp (denoteTerm I t₁) (sndProj C _ _)) (C.id _))
            (C.comp (C.copy _) (C.comp (C.tensorHom (denoteTerm I t₂) (C.id _)) (C.copy _))) =
          C.comp (C.tensorHom (denoteTerm I t₁) (C.tensorHom (denoteTerm I t₂) (C.id _)))
            (C.comp (C.tensorHom (C.id _) (C.copy _)) (C.copy _)) := by
        calc C.comp (C.tensorHom (C.comp (denoteTerm I t₁) (sndProj C _ _)) (C.id _))
                (C.comp (C.copy _) (C.comp (C.tensorHom (denoteTerm I t₂) (C.id _)) (C.copy _)))
            = C.comp (C.tensorHom (denoteTerm I t₁) (C.id _))
                (C.comp (C.tensorHom (sndProj C _ _) (C.id _))
                  (C.comp (C.copy _) (C.comp (C.tensorHom (denoteTerm I t₂) (C.id _)) (C.copy _)))) := by
                rw [← C.comp_assoc (C.tensorHom (denoteTerm I t₁) (C.id _)), C.tensor_comp, C.id_comp]
          _ = C.comp (C.tensorHom (denoteTerm I t₁) (C.id _))
                (C.comp (C.tensorHom (C.id _) (C.tensorHom (denoteTerm I t₂) (C.id _)))
                  (C.comp (C.tensorHom (C.id _) (C.copy _)) (C.copy _))) := by
                rw [sndProj_copy_let]
          _ = C.comp (C.tensorHom (denoteTerm I t₁) (C.tensorHom (denoteTerm I t₂) (C.id _)))
                (C.comp (C.tensorHom (C.id _) (C.copy _)) (C.copy _)) := by
                rw [← C.comp_assoc (C.tensorHom (denoteTerm I t₁) (C.id _)),
                    C.tensor_comp, C.comp_id, C.id_comp]
      let hu : Hom (tensorObj (denoteTy I _) (tensorObj (denoteTy I _) (denoteCtx I _))) (denoteTy I _) := denoteTerm I u
      change C.comp (C.comp hu _) _ = C.comp (C.comp (C.comp hu _) _) _
      simp only [C.comp_assoc]
      rw [hLHS, hRHS]
      apply congrArg (C.comp hu)
      unfold swapTopHom
      simp only [C.comp_assoc]
      rw [← C.comp_assoc (C.assocInv _ _ _), assocInv_nat, C.comp_assoc,
          ← C.comp_assoc (C.tensorHom (C.swap _ _) (C.id _)), C.tensor_comp, C.swap_nat, C.id_comp,
          ← C.comp_id (C.id _), ← C.tensor_comp (C.tensorHom (denoteTerm I t₂) (denoteTerm I t₁)) (C.id _),
          C.comp_id, C.comp_assoc, ← C.comp_assoc (C.assoc _ _ _), C.assoc_nat, C.comp_assoc]
      have hinv : C.comp (C.assocInv (denoteCtx I Γ') (denoteCtx I Γ') (denoteCtx I Γ'))
            (C.comp (C.tensorHom (C.id (denoteCtx I Γ')) (C.copy (denoteCtx I Γ'))) (C.copy (denoteCtx I Γ'))) =
          C.comp (C.tensorHom (C.copy (denoteCtx I Γ')) (C.id (denoteCtx I Γ'))) (C.copy (denoteCtx I Γ')) := by
        rw [← C.copy_assoc, ← C.comp_assoc, C.inv_assoc, C.id_comp]
      rw [hinv, ← C.comp_assoc (C.tensorHom (C.swap _ _) (C.id _)),
          C.tensor_comp, C.copy_comm, C.id_comp, C.copy_assoc]
  | let_assoc t u v =>
      dsimp [denoteTerm, wk2Term]
      rw [denote_renTerm I _ v, denoteRen_wk2]
      dsimp only [denoteCtx]
      let hv : Hom (tensorObj (denoteTy I _) (denoteCtx I _)) (denoteTy I _) := denoteTerm I v
      let hu : Hom (tensorObj (denoteTy I _) (denoteCtx I _)) (denoteTy I _) := denoteTerm I u
      change C.comp hv (C.comp (C.tensorHom (C.comp hu _) _) _) =
        C.comp (C.comp (C.comp hv _) (C.comp (C.tensorHom hu _) _)) _
      rw [C.comp_assoc hv, C.comp_assoc hv, C.comp_assoc (C.tensorHom (C.id _) (sndProj C _ _))]
      apply congrArg (C.comp hv)
      calc C.comp (C.tensorHom (C.comp hu
                (C.comp (C.tensorHom (denoteTerm I t) (C.id _)) (C.copy _))) (C.id _)) (C.copy _)
          = C.comp (C.tensorHom hu (C.id _))
              (C.comp (C.tensorHom (C.comp (C.tensorHom (denoteTerm I t) (C.id _)) (C.copy _)) (C.id _))
                (C.copy _)) := by
              rw [← C.comp_assoc (C.tensorHom hu (C.id _)), C.tensor_comp, C.id_comp]
        _ = C.comp (C.tensorHom hu (C.id _))
              (C.comp (C.tensorHom (C.id _) (sndProj C _ _))
                (C.comp (C.copy _) (C.comp (C.tensorHom (denoteTerm I t) (C.id _)) (C.copy _)))) := by
              rw [← id_sndProj_copy_let]
        _ = C.comp (C.tensorHom (C.id _) (sndProj C _ _))
              (C.comp (C.tensorHom hu (C.id _))
                (C.comp (C.copy _) (C.comp (C.tensorHom (denoteTerm I t) (C.id _)) (C.copy _)))) := by
              rw [← C.comp_assoc (C.tensorHom hu (C.id _)),
                  ← C.comp_assoc (C.tensorHom (C.id _) (sndProj C _ _)),
                  C.tensor_comp, C.tensor_comp, C.comp_id, C.id_comp, C.comp_id, C.id_comp]
        _ = C.comp (C.tensorHom (C.id _) (sndProj C _ _))
              (C.comp (C.comp (C.tensorHom hu (C.id _)) (C.copy _))
                (C.comp (C.tensorHom (denoteTerm I t) (C.id _)) (C.copy _))) := by
              rw [C.comp_assoc (C.tensorHom hu (C.id _))]

/-- Part 2: Exact characterization of determinism via `let`-duplication. -/
private theorem isDet_iff_let_dup {Γ : Ctx S.Base} {A : Ty S.Base} (t : Term S Γ A) :
    IsDet C (denoteTerm I t) ↔
    denoteTerm I (.letIn t (.pair (.var .here) (.var .here))) =
    denoteTerm I (.pair t t) := by
  have hLHS :
      denoteTerm I (.letIn t (.pair (.var .here) (.var .here))) =
      C.comp (C.copy (denoteTy I A)) (denoteTerm I t) := by
    dsimp [denoteTerm, denoteVar, denoteCtx]
    change C.comp (C.comp (C.tensorHom (fstProj C (denoteTy I A) (denoteCtx I Γ)) (fstProj C (denoteTy I A) (denoteCtx I Γ)))
        (C.copy (tensorObj (denoteTy I A) (denoteCtx I Γ))))
        (C.comp (C.tensorHom (denoteTerm I t) (C.id (denoteCtx I Γ))) (C.copy (denoteCtx I Γ))) =
      C.comp (C.copy (denoteTy I A)) (denoteTerm I t)
    rw [← isDet_fstProj C (denoteTy I A) (denoteCtx I Γ), C.comp_assoc, fstProj_pair]
  rw [hLHS]
  rfl

end Soundness

/-! ## Part C: Finite Rational Distribution Monad Kleisli Category (`FinStoch`) -/

section ProbAlgebra

private theorem probAdd_comm (a b : Prob) : probAdd a b = probAdd b a := by
  refine Quotient.inductionOn₂ a b (fun x y => ?_)
  apply Quotient.sound
  change (x.num * y.den + y.num * x.den) * (y.den * x.den) =
         (y.num * x.den + x.num * y.den) * (x.den * y.den)
  rw [Nat.add_comm (x.num * y.den), Nat.mul_comm y.den x.den]

private theorem probAdd_assoc (a b c : Prob) :
    probAdd (probAdd a b) c = probAdd a (probAdd b c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
  apply Quotient.sound
  change ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) * (x.den * (y.den * z.den)) =
         (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) * ((x.den * y.den) * z.den)
  have h1 : (x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den) =
            x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    congr 1
    · rw [Nat.mul_assoc]
    · congr 1
      · simp only [Nat.mul_left_comm, Nat.mul_comm]
      · simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [h1, Nat.mul_assoc]

private theorem probZero_add (a : Prob) : probAdd probZero a = a := by
  refine Quotient.inductionOn a (fun x => ?_)
  apply Quotient.sound
  change (0 * x.den + x.num * 1) * x.den = x.num * (1 * x.den)
  simp only [Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul]

private theorem probAdd_zero (a : Prob) : probAdd a probZero = a := by
  rw [probAdd_comm, probZero_add]

private theorem probMul_comm (a b : Prob) : probMul a b = probMul b a := by
  refine Quotient.inductionOn₂ a b (fun x y => ?_)
  apply Quotient.sound
  change (x.num * y.num) * (y.den * x.den) = (y.num * x.num) * (x.den * y.den)
  rw [Nat.mul_comm x.num y.num, Nat.mul_comm y.den x.den]

private theorem probMul_assoc (a b c : Prob) :
    probMul (probMul a b) c = probMul a (probMul b c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
  apply Quotient.sound
  change ((x.num * y.num) * z.num) * (x.den * (y.den * z.den)) =
         (x.num * (y.num * z.num)) * ((x.den * y.den) * z.den)
  rw [Nat.mul_assoc x.num y.num z.num, Nat.mul_assoc x.den y.den z.den]

private theorem probOne_mul (a : Prob) : probMul probOne a = a := by
  refine Quotient.inductionOn a (fun x => ?_)
  apply Quotient.sound
  change (1 * x.num) * x.den = x.num * (1 * x.den)
  simp only [Nat.one_mul]

private theorem probMul_one (a : Prob) : probMul a probOne = a := by
  rw [probMul_comm, probOne_mul]

private theorem probZero_mul (a : Prob) : probMul probZero a = probZero := by
  refine Quotient.inductionOn a (fun x => ?_)
  apply Quotient.sound
  change (0 * x.num) * 1 = 0 * (1 * x.den)
  simp only [Nat.zero_mul]

private theorem probMul_zero (a : Prob) : probMul a probZero = probZero := by
  rw [probMul_comm, probZero_mul]

private theorem probMul_add (a b c : Prob) :
    probMul a (probAdd b c) = probAdd (probMul a b) (probMul a c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
  apply Quotient.sound
  change (x.num * (y.num * z.den + z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) =
         ((x.num * y.num) * (x.den * z.den) + (x.num * z.num) * (x.den * y.den)) * (x.den * (y.den * z.den))
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  congr 1
  · simp only [Nat.mul_left_comm, Nat.mul_comm]
  · simp only [Nat.mul_left_comm, Nat.mul_comm]

private theorem probAdd_mul (a b c : Prob) :
    probMul (probAdd a b) c = probAdd (probMul a c) (probMul b c) := by
  rw [probMul_comm, probMul_add, probMul_comm c a, probMul_comm c b]

private theorem probSum_congr {α : Type} (l : List α) {f g : α → Prob}
    (h : ∀ x ∈ l, f x = g x) : probSum l f = probSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      dsimp [probSum]
      rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem probSum_zero {α : Type} (l : List α) :
    probSum l (fun _ => probZero) = probZero := by
  induction l with
  | nil => rfl
  | cons _ xs ih => dsimp [probSum]; rw [ih, probZero_add]

private theorem probSum_add {α : Type} (l : List α) (f g : α → Prob) :
    probSum l (fun x => probAdd (f x) (g x)) = probAdd (probSum l f) (probSum l g) := by
  induction l with
  | nil => exact (probZero_add probZero).symm
  | cons x xs ih =>
      dsimp [probSum]
      rw [ih]
      calc probAdd (probAdd (f x) (g x)) (probAdd (probSum xs f) (probSum xs g))
          = probAdd (f x) (probAdd (g x) (probAdd (probSum xs f) (probSum xs g))) := by
              rw [probAdd_assoc]
        _ = probAdd (f x) (probAdd (probSum xs f) (probAdd (g x) (probSum xs g))) := by
              rw [← probAdd_assoc (g x), probAdd_comm (g x) (probSum xs f), probAdd_assoc]
        _ = probAdd (probAdd (f x) (probSum xs f)) (probAdd (g x) (probSum xs g)) := by
              rw [← probAdd_assoc]

private theorem probSum_mul_left {α : Type} (l : List α) (c : Prob) (f : α → Prob) :
    probSum l (fun x => probMul c (f x)) = probMul c (probSum l f) := by
  induction l with
  | nil => exact (probMul_zero c).symm
  | cons x xs ih =>
      dsimp [probSum]
      rw [ih, ← probMul_add]

private theorem probSum_mul_right {α : Type} (l : List α) (f : α → Prob) (c : Prob) :
    probSum l (fun x => probMul (f x) c) = probMul (probSum l f) c := by
  induction l with
  | nil => exact (probZero_mul c).symm
  | cons x xs ih =>
      dsimp [probSum]
      rw [ih, ← probAdd_mul]

private theorem probSum_append {α : Type} (l₁ l₂ : List α) (f : α → Prob) :
    probSum (l₁ ++ l₂) f = probAdd (probSum l₁ f) (probSum l₂ f) := by
  induction l₁ with
  | nil => exact (probZero_add _).symm
  | cons x xs ih =>
      dsimp [probSum]
      rw [ih, probAdd_assoc]

private theorem probSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Prob) :
    probSum (l.map g) f = probSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => dsimp [List.map, probSum]; rw [ih]

private theorem probSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Prob) :
    probSum (l.flatMap g) f = probSum l (fun x => probSum (g x) f) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      change probSum (g x ++ xs.flatMap g) f = probAdd (probSum (g x) f) (probSum xs (fun x => probSum (g x) f))
      rw [probSum_append, ih]

private theorem probSum_comm {α β : Type} (la : List α) (lb : List β) (f : α → β → Prob) :
    probSum la (fun a => probSum lb (fun b => f a b)) =
    probSum lb (fun b => probSum la (fun a => f a b)) := by
  induction la with
  | nil => exact (probSum_zero lb).symm
  | cons a as ih =>
      dsimp [probSum]
      rw [ih, ← probSum_add]

/-- Exact-once count of `x` in a list using a decidable equality `dec`. -/
private def countEqGen {α : Type} (dec : ∀ x y : α, Decidable (x = y)) (x : α) : List α → Nat
  | [] => 0
  | y :: ys => (if (dec x y).decide then 1 else 0) + countEqGen dec x ys

private theorem countEqGen_append {α : Type} (dec : ∀ x y : α, Decidable (x = y))
    (x : α) (l₁ l₂ : List α) :
    countEqGen dec x (l₁ ++ l₂) = countEqGen dec x l₁ + countEqGen dec x l₂ := by
  induction l₁ with
  | nil => simp [countEqGen]
  | cons y ys ih => simp [countEqGen, ih, Nat.add_assoc]

private theorem countEqGen_zero_sum {α : Type} (dec : ∀ x y : α, Decidable (x = y))
    (x : α) (l : List α) (hc : countEqGen dec x l = 0) (v : α → Prob) :
    probSum l (fun y => if (dec x y).decide then v y else probZero) = probZero := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      dsimp [countEqGen] at hc
      dsimp [probSum]
      cases hdec : (dec x y).decide with
      | true => rw [hdec] at hc; simp at hc
      | false =>
          rw [hdec] at hc
          change 0 + countEqGen dec x ys = 0 at hc
          rw [Nat.zero_add] at hc
          change probAdd probZero (probSum ys _) = probZero
          rw [ih hc, probZero_add]

private theorem probSum_delta (A : FinObj) (x : FinEl A) (l : List (FinEl A))
    (hc : countEqGen (finElDecEq A) x l = 1) (v : FinEl A → Prob) :
    probSum l (fun y => if (finElDecEq A x y).decide then v y else probZero) = v x := by
  induction l with
  | nil => simp [countEqGen] at hc
  | cons y ys ih =>
      dsimp [countEqGen] at hc
      dsimp [probSum]
      cases hdec : (finElDecEq A x y).decide with
      | true =>
          rw [hdec] at hc
          change 1 + countEqGen (finElDecEq A) x ys = 1 at hc
          have hys : countEqGen (finElDecEq A) x ys = 0 := by omega
          have hxy : x = y := @of_decide_eq_true (x = y) (finElDecEq A x y) hdec
          change probAdd (v y) (probSum ys _) = v x
          rw [countEqGen_zero_sum (finElDecEq A) x ys hys v, probAdd_zero, hxy]
      | false =>
          rw [hdec] at hc
          change 0 + countEqGen (finElDecEq A) x ys = 1 at hc
          rw [Nat.zero_add] at hc
          change probAdd probZero (probSum ys _) = v x
          rw [ih hc, probZero_add]

private def finDecEq (n : Nat) (x y : Fin n) : Decidable (x = y) :=
  match Nat.decEq x.val y.val with
  | isTrue h => isTrue (Fin.ext h)
  | isFalse h => isFalse (fun heq => h (congrArg Fin.val heq))

private theorem countEq_finRange_aux (n : Nat) (k : Nat) (hk : k < n) :
    ∀ (m : Nat) (hm : m ≤ n),
      countEqGen (finDecEq n) (⟨k, hk⟩ : Fin n)
        ((List.finRange m).map (fun i => (⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ : Fin n))) =
      if k < m then 1 else 0 := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro hm
      have hm' : m ≤ n := Nat.le_of_succ_le hm
      rw [List.finRange_succ_last, List.map_append, countEqGen_append]
      have hmap :
          ((List.finRange m).map Fin.castSucc).map (fun i => (⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ : Fin n)) =
          (List.finRange m).map (fun i => (⟨i.val, Nat.lt_of_lt_of_le i.isLt hm'⟩ : Fin n)) := by
        rw [List.map_map]; rfl
      rw [hmap, ih hm']
      dsimp [List.map, countEqGen, Fin.last]
      cases hdec : finDecEq n ⟨k, hk⟩ ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ with
      | isTrue heq =>
          have hkm : k = m := congrArg Fin.val heq
          subst hkm
          have hlt1 : ¬ (k < k) := Nat.lt_irrefl k
          have hlt2 : k < k + 1 := Nat.lt_succ_self k
          simp [hlt1, hlt2]
      | isFalse hne =>
          have hkm : k ≠ m := fun h => hne (Fin.ext h)
          match Nat.decLt k m with
          | isTrue hlt =>
              have hlt' : k < m + 1 := Nat.lt_succ_of_lt hlt
              simp [hlt, hlt', hkm]
          | isFalse hlt =>
              have hlt' : ¬ (k < m + 1) := by omega
              simp [hlt, hlt', hkm]

private theorem finElDecEq_prod_decide (A B : FinObj) (a a' : FinEl A) (b b' : FinEl B) :
    (finElDecEq (.prod A B) (a, b) (a', b')).decide =
    ((finElDecEq A a a').decide && (finElDecEq B b b').decide) := by
  cases h : finElDecEq (.prod A B) (a, b) (a', b') with
  | isTrue hab =>
      have ha : a = a' := congrArg Prod.fst hab
      have hb : b = b' := congrArg Prod.snd hab
      cases h₁ : finElDecEq A a a' with
      | isFalse hna => exact absurd ha hna
      | isTrue _ =>
          cases h₂ : finElDecEq B b b' with
          | isFalse hnb => exact absurd hb hnb
          | isTrue _ => rfl
  | isFalse hnab =>
      cases h₁ : finElDecEq A a a' with
      | isFalse _ => rfl
      | isTrue ha =>
          cases h₂ : finElDecEq B b b' with
          | isFalse _ => rfl
          | isTrue hb => exact absurd (Prod.ext ha hb) hnab

private theorem finEnum_countEq : ∀ (A : FinObj) (x : FinEl A),
    countEqGen (finElDecEq A) x (finEnum A) = 1
  | .unit, () => rfl
  | .fin n, ⟨k, hk⟩ => by
      have h := countEq_finRange_aux n k hk n (Nat.le_refl n)
      have hmap : (List.finRange n).map (fun i => (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_refl n)⟩ : Fin n)) =
          List.finRange n := by
        have hid : (fun i : Fin n => (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_refl n)⟩ : Fin n)) = id := by
          funext ⟨v, hv⟩; rfl
        rw [hid, List.map_id]
      exact (congrArg (countEqGen (finElDecEq (.fin n)) (⟨k, hk⟩ : Fin n)) hmap.symm).trans (h.trans (if_pos hk))
  | .prod A B, (a, b) => by
      have ihA := finEnum_countEq A a
      have ihB := finEnum_countEq B b
      let decP : ∀ x y : FinEl A × FinEl B, Decidable (x = y) := finElDecEq (.prod A B)
      have hflat : ∀ (la : List (FinEl A)),
          countEqGen decP (a, b) (la.flatMap (fun a' => (finEnum B).map (fun b' => (a', b')))) =
          countEqGen (finElDecEq A) a la * countEqGen (finElDecEq B) b (finEnum B) := by
        intro la
        induction la with
        | nil => simp [countEqGen]
        | cons a' as iha =>
            change countEqGen decP (a, b)
              ((finEnum B).map (fun b' => (a', b')) ++ as.flatMap (fun a' => (finEnum B).map (fun b' => (a', b')))) =
              ((if (finElDecEq A a a').decide then 1 else 0) + countEqGen (finElDecEq A) a as) *
                countEqGen (finElDecEq B) b (finEnum B)
            rw [countEqGen_append, iha]
            have hinner : ∀ (lb : List (FinEl B)),
                countEqGen decP (a, b) (lb.map (fun b' => (a', b'))) =
                (if (finElDecEq A a a').decide then 1 else 0) * countEqGen (finElDecEq B) b lb := by
              intro lb
              induction lb with
              | nil => simp [countEqGen]
              | cons b' bs ihb =>
                  dsimp [List.map, countEqGen]
                  have hdec : (decP (a, b) (a', b')).decide =
                      ((finElDecEq A a a').decide && (finElDecEq B b b').decide) :=
                    finElDecEq_prod_decide A B a a' b b'
                  rw [ihb, hdec]
                  cases (finElDecEq A a a').decide <;> cases (finElDecEq B b b').decide <;> simp
            rw [hinner (finEnum B), Nat.add_mul]
      change countEqGen decP (a, b) ((finEnum A).flatMap (fun a' => (finEnum B).map (fun b' => (a', b')))) = 1
      rw [hflat (finEnum A), ihA, ihB]

private theorem finKernel_ext {A B : FinObj} {f g : FinKernel A B}
    (h : ∀ a b, f.prob a b = g.prob a b) : f = g := by
  cases f; cases g
  congr
  funext a b
  exact h a b

/-- Deterministic (Dirac) kernel induced by a function `f : FinEl A → FinEl B`. -/
private def detKernel {A B : FinObj} (f : FinEl A → FinEl B) : FinKernel A B where
  prob := fun a b => if (finElDecEq B (f a) b).decide then probOne else probZero
  sum_one := fun a => probSum_delta B (f a) (finEnum B) (finEnum_countEq B (f a)) (fun _ => probOne)

private def kernelComp {A B C : FinObj} (g : FinKernel B C) (f : FinKernel A B) :
    FinKernel A C where
  prob := kernelCompFn g f
  sum_one := fun a => by
    dsimp [kernelCompFn]
    rw [probSum_comm]
    calc probSum (finEnum B) (fun b => probSum (finEnum C) (fun c => probMul (f.prob a b) (g.prob b c)))
        = probSum (finEnum B) (fun b => probMul (f.prob a b) (probSum (finEnum C) (fun c => g.prob b c))) := by
            apply probSum_congr; intro b _; exact probSum_mul_left (finEnum C) (f.prob a b) (fun c => g.prob b c)
      _ = probSum (finEnum B) (fun b => f.prob a b) := by
            apply probSum_congr; intro b _; rw [g.sum_one b, probMul_one]
      _ = probOne := f.sum_one a

private def kernelTensor {A₁ A₂ B₁ B₂ : FinObj} (f₁ : FinKernel A₁ B₁) (f₂ : FinKernel A₂ B₂) :
    FinKernel (.prod A₁ A₂) (.prod B₁ B₂) where
  prob := kernelTensorFn f₁ f₂
  sum_one := fun p => by
    dsimp [kernelTensorFn, finEnum]
    rw [probSum_flatMap]
    calc probSum (finEnum B₁) (fun b₁ => probSum ((finEnum B₂).map (fun b₂ => (b₁, b₂)))
            (fun q => probMul (f₁.prob p.1 q.1) (f₂.prob p.2 q.2)))
        = probSum (finEnum B₁) (fun b₁ => probSum (finEnum B₂) (fun b₂ => probMul (f₁.prob p.1 b₁) (f₂.prob p.2 b₂))) := by
            apply probSum_congr; intro b₁ _; exact probSum_map (finEnum B₂) (fun b₂ => (b₁, b₂)) _
      _ = probSum (finEnum B₁) (fun b₁ => probMul (f₁.prob p.1 b₁) (probSum (finEnum B₂) (fun b₂ => f₂.prob p.2 b₂))) := by
            apply probSum_congr; intro b₁ _; exact probSum_mul_left (finEnum B₂) (f₁.prob p.1 b₁) _
      _ = probSum (finEnum B₁) (fun b₁ => f₁.prob p.1 b₁) := by
            apply probSum_congr; intro b₁ _; rw [f₂.sum_one p.2, probMul_one]
      _ = probOne := f₁.sum_one p.1

private theorem kernelComp_det_right {A B C : FinObj} (g : FinKernel B C) (f : FinEl A → FinEl B)
    (a : FinEl A) (c : FinEl C) :
    (kernelComp g (detKernel f)).prob a c = g.prob (f a) c := by
  dsimp [kernelComp, kernelCompFn, detKernel]
  have hcongr :
      probSum (finEnum B) (fun b => probMul (if (finElDecEq B (f a) b).decide then probOne else probZero) (g.prob b c)) =
      probSum (finEnum B) (fun b => if (finElDecEq B (f a) b).decide then g.prob b c else probZero) := by
    apply probSum_congr; intro b _
    cases (finElDecEq B (f a) b).decide
    · exact probZero_mul _
    · exact probOne_mul _
  rw [hcongr]
  exact probSum_delta B (f a) (finEnum B) (finEnum_countEq B (f a)) (fun b => g.prob b c)

private theorem kernelComp_det_det {A B C : FinObj} (g : FinEl B → FinEl C) (f : FinEl A → FinEl B) :
    kernelComp (detKernel g) (detKernel f) = detKernel (fun a => g (f a)) := by
  apply finKernel_ext; intro a c
  rw [kernelComp_det_right]
  rfl

private theorem kernelTensor_det_det {A₁ A₂ B₁ B₂ : FinObj}
    (f₁ : FinEl A₁ → FinEl B₁) (f₂ : FinEl A₂ → FinEl B₂) :
    kernelTensor (detKernel f₁) (detKernel f₂) =
    detKernel (A := .prod A₁ A₂) (B := .prod B₁ B₂) (fun p => (f₁ p.1, f₂ p.2)) := by
  apply finKernel_ext; intro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  change probMul (if (finElDecEq B₁ (f₁ p₁) q₁).decide then probOne else probZero)
                 (if (finElDecEq B₂ (f₂ p₂) q₂).decide then probOne else probZero) =
         if (finElDecEq (.prod B₁ B₂) (f₁ p₁, f₂ p₂) (q₁, q₂)).decide then probOne else probZero
  rw [finElDecEq_prod_decide]
  cases (finElDecEq B₁ (f₁ p₁) q₁).decide <;> cases (finElDecEq B₂ (f₂ p₂) q₂).decide
  · exact probZero_mul probZero
  · exact probZero_mul probOne
  · exact probOne_mul probZero
  · exact probOne_mul probOne

private theorem kernelComp_assoc {W X Y Z : FinObj}
    (h : FinKernel Y Z) (g : FinKernel X Y) (f : FinKernel W X) :
    kernelComp (kernelComp h g) f = kernelComp h (kernelComp g f) := by
  apply finKernel_ext; intro w z
  dsimp [kernelComp, kernelCompFn]
  calc probSum (finEnum X) (fun x => probMul (f.prob w x) (probSum (finEnum Y) (fun y => probMul (g.prob x y) (h.prob y z))))
      = probSum (finEnum X) (fun x => probSum (finEnum Y) (fun y => probMul (f.prob w x) (probMul (g.prob x y) (h.prob y z)))) := by
          apply probSum_congr; intro x _; exact (probSum_mul_left (finEnum Y) _ _).symm
    _ = probSum (finEnum Y) (fun y => probSum (finEnum X) (fun x => probMul (probMul (f.prob w x) (g.prob x y)) (h.prob y z))) := by
          rw [probSum_comm]
          apply probSum_congr; intro y _
          apply probSum_congr; intro x _
          exact (probMul_assoc _ _ _).symm
    _ = probSum (finEnum Y) (fun y => probMul (probSum (finEnum X) (fun x => probMul (f.prob w x) (g.prob x y))) (h.prob y z)) := by
          apply probSum_congr; intro y _; exact probSum_mul_right (finEnum X) _ _

private theorem kernelComp_id_left {X Y : FinObj} (f : FinKernel X Y) :
    kernelComp (detKernel (fun y : FinEl Y => y)) f = f := by
  apply finKernel_ext; intro x y
  dsimp [kernelComp, kernelCompFn, detKernel]
  have hcongr :
      probSum (finEnum Y) (fun b => probMul (f.prob x b) (if (finElDecEq Y b y).decide then probOne else probZero)) =
      probSum (finEnum Y) (fun b => if (finElDecEq Y y b).decide then f.prob x b else probZero) := by
    apply probSum_congr; intro b _
    cases h1 : finElDecEq Y b y with
    | isTrue hby =>
        cases h2 : finElDecEq Y y b with
        | isTrue _ => exact probMul_one _
        | isFalse hne => exact absurd hby.symm hne
    | isFalse hne =>
        cases h2 : finElDecEq Y y b with
        | isTrue hyb => exact absurd hyb.symm hne
        | isFalse _ => exact probMul_zero _
  rw [hcongr]
  exact probSum_delta Y y (finEnum Y) (finEnum_countEq Y y) (fun b => f.prob x b)

private theorem kernelComp_id_right {X Y : FinObj} (f : FinKernel X Y) :
    kernelComp f (detKernel (fun x : FinEl X => x)) = f := by
  apply finKernel_ext; intro x y
  exact kernelComp_det_right f (fun x => x) x y

private theorem kernelTensor_comp {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : FinObj}
    (g₁ : FinKernel Y₁ Z₁) (g₂ : FinKernel Y₂ Z₂)
    (f₁ : FinKernel X₁ Y₁) (f₂ : FinKernel X₂ Y₂) :
    kernelComp (kernelTensor g₁ g₂) (kernelTensor f₁ f₂) =
    kernelTensor (kernelComp g₁ f₁) (kernelComp g₂ f₂) := by
  apply finKernel_ext; intro x z
  dsimp [kernelComp, kernelCompFn, kernelTensor, kernelTensorFn, finEnum]
  rw [probSum_flatMap]
  calc probSum (finEnum Y₁) (fun y₁ =>
          probSum ((finEnum Y₂).map (fun y₂ => (y₁, y₂)))
            (fun y => probMul (probMul (f₁.prob x.1 y.1) (f₂.prob x.2 y.2)) (probMul (g₁.prob y.1 z.1) (g₂.prob y.2 z.2))))
      = probSum (finEnum Y₁) (fun y₁ =>
          probSum (finEnum Y₂)
            (fun y₂ => probMul (probMul (f₁.prob x.1 y₁) (g₁.prob y₁ z.1)) (probMul (f₂.prob x.2 y₂) (g₂.prob y₂ z.2)))) := by
          apply probSum_congr; intro y₁ _
          rw [probSum_map]
          apply probSum_congr; intro y₂ _
          calc probMul (probMul (f₁.prob x.1 y₁) (f₂.prob x.2 y₂)) (probMul (g₁.prob y₁ z.1) (g₂.prob y₂ z.2))
              = probMul (f₁.prob x.1 y₁) (probMul (f₂.prob x.2 y₂) (probMul (g₁.prob y₁ z.1) (g₂.prob y₂ z.2))) := by
                  rw [probMul_assoc]
            _ = probMul (f₁.prob x.1 y₁) (probMul (g₁.prob y₁ z.1) (probMul (f₂.prob x.2 y₂) (g₂.prob y₂ z.2))) := by
                  rw [← probMul_assoc (f₂.prob x.2 y₂), probMul_comm (f₂.prob x.2 y₂) (g₁.prob y₁ z.1), probMul_assoc]
            _ = probMul (probMul (f₁.prob x.1 y₁) (g₁.prob y₁ z.1)) (probMul (f₂.prob x.2 y₂) (g₂.prob y₂ z.2)) := by
                  rw [← probMul_assoc]
    _ = probSum (finEnum Y₁) (fun y₁ =>
          probMul (probMul (f₁.prob x.1 y₁) (g₁.prob y₁ z.1)) (probSum (finEnum Y₂) (fun y₂ => probMul (f₂.prob x.2 y₂) (g₂.prob y₂ z.2)))) := by
          apply probSum_congr; intro y₁ _; exact probSum_mul_left (finEnum Y₂) _ _
    _ = probMul (probSum (finEnum Y₁) (fun y₁ => probMul (f₁.prob x.1 y₁) (g₁.prob y₁ z.1)))
          (probSum (finEnum Y₂) (fun y₂ => probMul (f₂.prob x.2 y₂) (g₂.prob y₂ z.2))) := by
          exact probSum_mul_right (finEnum Y₁) _ _

/-- Naturality of a bijective deterministic kernel against any kernel `f`. -/
private theorem kernelComp_det_bij_left {A B C : FinObj}
    (g : FinEl B → FinEl C) (gInv : FinEl C → FinEl B)
    (h1 : ∀ b, gInv (g b) = b) (h2 : ∀ c, g (gInv c) = c)
    (f : FinKernel A B) (a : FinEl A) (c : FinEl C) :
    (kernelComp (detKernel g) f).prob a c = f.prob a (gInv c) := by
  dsimp [kernelComp, kernelCompFn, detKernel]
  have hcongr :
      probSum (finEnum B) (fun b => probMul (f.prob a b) (if (finElDecEq C (g b) c).decide then probOne else probZero)) =
      probSum (finEnum B) (fun b => if (finElDecEq B (gInv c) b).decide then f.prob a b else probZero) := by
    apply probSum_congr; intro b _
    cases hc1 : finElDecEq C (g b) c with
    | isTrue hgb =>
        have hEq : gInv c = b := by rw [← hgb, h1 b]
        cases hc2 : finElDecEq B (gInv c) b with
        | isTrue _ => exact probMul_one _
        | isFalse hne => exact absurd hEq hne
    | isFalse hne =>
        cases hc2 : finElDecEq B (gInv c) b with
        | isTrue hEq =>
            have : g b = c := by rw [← hEq, h2 c]
            exact absurd this hne
        | isFalse _ => exact probMul_zero _
  rw [hcongr]
  exact probSum_delta B (gInv c) (finEnum B) (finEnum_countEq B (gInv c)) (fun b => f.prob a b)

/-- The canonical Markov category `FinStoch` (Kleisli category of the finite rational distribution monad). -/
private def finStoch : MarkovCat FinObj FinKernel .unit .prod where
  id := fun X => detKernel (fun x : FinEl X => x)
  comp := kernelComp
  id_comp := kernelComp_id_left
  comp_id := kernelComp_id_right
  comp_assoc := kernelComp_assoc
  tensorHom := kernelTensor
  tensor_id := fun X Y => kernelTensor_det_det _ _
  tensor_comp := kernelTensor_comp
  assoc := fun X Y Z => detKernel (A := .prod (.prod X Y) Z) (B := .prod X (.prod Y Z))
    (fun p => (p.1.1, (p.1.2, p.2)))
  assocInv := fun X Y Z => detKernel (A := .prod X (.prod Y Z)) (B := .prod (.prod X Y) Z)
    (fun p => ((p.1, p.2.1), p.2.2))
  assoc_inv := fun X Y Z => kernelComp_det_det _ _
  inv_assoc := fun X Y Z => kernelComp_det_det _ _
  assoc_nat := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ =>
    finKernel_ext (fun p q =>
      (kernelComp_det_bij_left
        (B := .prod (.prod Y₁ Y₂) Y₃) (C := .prod Y₁ (.prod Y₂ Y₃))
        (fun r => (r.1.1, (r.1.2, r.2)))
        (fun r => ((r.1, r.2.1), r.2.2))
        (fun _ => rfl) (fun _ => rfl)
        (kernelTensor (kernelTensor f₁ f₂) f₃) p q).trans <|
      (probMul_assoc _ _ _).trans <|
      (kernelComp_det_right
        (kernelTensor f₁ (kernelTensor f₂ f₃))
        (A := .prod (.prod X₁ X₂) X₃) (B := .prod X₁ (.prod X₂ X₃))
        (fun r => (r.1.1, (r.1.2, r.2))) p q).symm)
  lunit := fun X => detKernel (A := .prod .unit X) (B := X) (fun p => p.2)
  lunitInv := fun X => detKernel (A := X) (B := .prod .unit X) (fun x => ((), x))
  lunit_inv := fun X => kernelComp_det_det _ _
  inv_lunit := fun X =>
    (kernelComp_det_det _ _).trans (finKernel_ext (fun ⟨(), _⟩ _ => rfl))
  lunit_nat := fun {X Y} f =>
    finKernel_ext (fun ⟨(), x⟩ y =>
      (kernelComp_det_bij_left (B := .prod .unit Y) (C := Y)
        (fun r => r.2) (fun y => ((), y))
        (fun ⟨(), _⟩ => rfl) (fun _ => rfl)
        (kernelTensor (detKernel (A := .unit) (B := .unit) (fun u => u)) f) ((), x) y).trans <|
      (probOne_mul _).trans <|
      (kernelComp_det_right f (A := .prod .unit X) (B := X) (fun r => r.2) ((), x) y).symm)
  runit := fun X => detKernel (A := .prod X .unit) (B := X) (fun p => p.1)
  runitInv := fun X => detKernel (A := X) (B := .prod X .unit) (fun x => (x, ()))
  runit_inv := fun X => kernelComp_det_det _ _
  inv_runit := fun X =>
    (kernelComp_det_det _ _).trans (finKernel_ext (fun ⟨_, ()⟩ _ => rfl))
  runit_nat := fun {X Y} f =>
    finKernel_ext (fun ⟨x, ()⟩ y =>
      (kernelComp_det_bij_left (B := .prod Y .unit) (C := Y)
        (fun r => r.1) (fun y => (y, ()))
        (fun ⟨_, ()⟩ => rfl) (fun _ => rfl)
        (kernelTensor f (detKernel (A := .unit) (B := .unit) (fun u => u))) (x, ()) y).trans <|
      (probMul_one _).trans <|
      (kernelComp_det_right f (A := .prod X .unit) (B := X) (fun r => r.1) (x, ()) y).symm)
  swap := fun X Y => detKernel (A := .prod X Y) (B := .prod Y X) (fun p => (p.2, p.1))
  swap_swap := fun X Y => kernelComp_det_det _ _
  swap_nat := fun {X₁ X₂ Y₁ Y₂} f₁ f₂ =>
    finKernel_ext (fun p q =>
      (kernelComp_det_bij_left (B := .prod Y₁ Y₂) (C := .prod Y₂ Y₁)
        (fun r => (r.2, r.1)) (fun r => (r.2, r.1))
        (fun _ => rfl) (fun _ => rfl)
        (kernelTensor f₁ f₂) p q).trans <|
      (probMul_comm _ _).trans <|
      (kernelComp_det_right (kernelTensor f₂ f₁)
        (A := .prod X₁ X₂) (B := .prod X₂ X₁) (fun r => (r.2, r.1)) p q).symm)
  lunit_swap := fun X => kernelComp_det_det _ _
  triangle := fun X Y =>
    ((congrArg (fun k => kernelComp k _) (kernelTensor_det_det _ _)).trans
      (kernelComp_det_det _ _)).trans
      (kernelTensor_det_det (A₁ := .prod X .unit) (A₂ := Y) (B₁ := X) (B₂ := Y) (fun p => p.1) (fun y => y)).symm
  pentagon := fun W X Y Z =>
    let lhs :
        kernelComp
          (kernelTensor
            (detKernel (A := W) (B := W) (fun w => w))
            (detKernel (A := .prod (.prod X Y) Z) (B := .prod X (.prod Y Z)) (fun p => (p.1.1, (p.1.2, p.2)))))
          (kernelComp
            (detKernel (A := .prod (.prod W (.prod X Y)) Z) (B := .prod W (.prod (.prod X Y) Z)) (fun p => (p.1.1, (p.1.2, p.2))))
            (kernelTensor
              (detKernel (A := .prod (.prod W X) Y) (B := .prod W (.prod X Y)) (fun p => (p.1.1, (p.1.2, p.2))))
              (detKernel (A := Z) (B := Z) (fun z => z)))) =
        detKernel (A := .prod (.prod (.prod W X) Y) Z) (B := .prod W (.prod X (.prod Y Z)))
          (fun p => (p.1.1.1, (p.1.1.2, (p.1.2, p.2)))) :=
      (congrArg (fun k => kernelComp k _) (kernelTensor_det_det _ _)).trans <|
      (congrArg (kernelComp _) ((congrArg (kernelComp _) (kernelTensor_det_det _ _)).trans (kernelComp_det_det _ _))).trans <|
      kernelComp_det_det _ _
    let rhs :
        kernelComp
          (detKernel (A := .prod (.prod W X) (.prod Y Z)) (B := .prod W (.prod X (.prod Y Z))) (fun p => (p.1.1, (p.1.2, p.2))))
          (detKernel (A := .prod (.prod (.prod W X) Y) Z) (B := .prod (.prod W X) (.prod Y Z)) (fun p => (p.1.1, (p.1.2, p.2)))) =
        detKernel (A := .prod (.prod (.prod W X) Y) Z) (B := .prod W (.prod X (.prod Y Z)))
          (fun p => (p.1.1.1, (p.1.1.2, (p.1.2, p.2)))) :=
      kernelComp_det_det _ _
    lhs.trans rhs.symm
  hexagon := fun X Y Z =>
    let lhs :
        kernelComp
          (detKernel (A := .prod (.prod Y Z) X) (B := .prod Y (.prod Z X)) (fun p => (p.1.1, (p.1.2, p.2))))
          (kernelComp
            (detKernel (A := .prod X (.prod Y Z)) (B := .prod (.prod Y Z) X) (fun p => (p.2, p.1)))
            (detKernel (A := .prod (.prod X Y) Z) (B := .prod X (.prod Y Z)) (fun p => (p.1.1, (p.1.2, p.2))))) =
        detKernel (A := .prod (.prod X Y) Z) (B := .prod Y (.prod Z X)) (fun p => (p.1.2, (p.2, p.1.1))) :=
      (congrArg (kernelComp _) (kernelComp_det_det _ _)).trans (kernelComp_det_det _ _)
    let rhs :
        kernelComp
          (kernelTensor
            (detKernel (A := Y) (B := Y) (fun y => y))
            (detKernel (A := .prod X Z) (B := .prod Z X) (fun p => (p.2, p.1))))
          (kernelComp
            (detKernel (A := .prod (.prod Y X) Z) (B := .prod Y (.prod X Z)) (fun p => (p.1.1, (p.1.2, p.2))))
            (kernelTensor
              (detKernel (A := .prod X Y) (B := .prod Y X) (fun p => (p.2, p.1)))
              (detKernel (A := Z) (B := Z) (fun z => z)))) =
        detKernel (A := .prod (.prod X Y) Z) (B := .prod Y (.prod Z X)) (fun p => (p.1.2, (p.2, p.1.1))) :=
      (congrArg (fun k => kernelComp k _) (kernelTensor_det_det _ _)).trans <|
      (congrArg (kernelComp _) ((congrArg (kernelComp _) (kernelTensor_det_det _ _)).trans (kernelComp_det_det _ _))).trans <|
      kernelComp_det_det _ _
    lhs.trans rhs.symm
  copy := fun X => detKernel (A := X) (B := .prod X X) (fun x => (x, x))
  del := fun X => detKernel (A := X) (B := .unit) (fun _ => ())
  del_natural := fun {X Y} f => by
    apply finKernel_ext; intro x u
    cases u
    change probSum (finEnum Y) (fun b => probMul (f.prob x b) probOne) = probOne
    have hcongr : probSum (finEnum Y) (fun b => probMul (f.prob x b) probOne) =
        probSum (finEnum Y) (fun b => f.prob x b) := by
      apply probSum_congr; intro b _; exact probMul_one _
    rw [hcongr, f.sum_one x]
  del_unit := by apply finKernel_ext; intro x y; cases x; cases y; rfl
  del_tensor := fun X Y =>
    ((congrArg (kernelComp _) (kernelTensor_det_det _ _)).trans (kernelComp_det_det _ _)).symm
  copy_assoc := fun X =>
    let lhs : kernelComp
        (detKernel (A := .prod (.prod X X) X) (B := .prod X (.prod X X)) (fun p => (p.1.1, (p.1.2, p.2))))
        (kernelComp
          (kernelTensor (detKernel (A := X) (B := .prod X X) (fun x => (x, x))) (detKernel (A := X) (B := X) (fun x => x)))
          (detKernel (A := X) (B := .prod X X) (fun x => (x, x)))) =
        detKernel (A := X) (B := .prod X (.prod X X)) (fun x => (x, (x, x))) :=
      (congrArg (kernelComp _)
        ((congrArg (fun k => kernelComp k _) (kernelTensor_det_det _ _)).trans
          (kernelComp_det_det _ _))).trans (kernelComp_det_det _ _)
    let rhs : kernelComp
        (kernelTensor (detKernel (A := X) (B := X) (fun x => x)) (detKernel (A := X) (B := .prod X X) (fun x => (x, x))))
        (detKernel (A := X) (B := .prod X X) (fun x => (x, x))) =
        detKernel (A := X) (B := .prod X (.prod X X)) (fun x => (x, (x, x))) :=
      (congrArg (fun k => kernelComp k _) (kernelTensor_det_det _ _)).trans
        (kernelComp_det_det _ _)
    lhs.trans rhs.symm
  copy_comm := fun X => kernelComp_det_det _ _
  copy_del_left := fun X =>
    (congrArg (kernelComp _)
      ((congrArg (fun k => kernelComp k _) (kernelTensor_det_det _ _)).trans
        (kernelComp_det_det _ _))).trans (kernelComp_det_det _ _)
  copy_del_right := fun X =>
    (congrArg (kernelComp _)
      ((congrArg (fun k => kernelComp k _) (kernelTensor_det_det _ _)).trans
        (kernelComp_det_det _ _))).trans (kernelComp_det_det _ _)
  copy_unit := by apply finKernel_ext; intro x y; cases x; cases y; rfl
  copy_tensor := fun X Y =>
    let s1 : kernelComp
        (detKernel (A := .prod (.prod X X) (.prod Y Y)) (B := .prod X (.prod X (.prod Y Y))) (fun p => (p.1.1, (p.1.2, p.2))))
        (kernelTensor (detKernel (A := X) (B := .prod X X) (fun x => (x, x)))
                      (detKernel (A := Y) (B := .prod Y Y) (fun y => (y, y)))) =
        detKernel (A := .prod X Y) (B := .prod X (.prod X (.prod Y Y))) (fun p => (p.1, (p.1, (p.2, p.2)))) :=
      (congrArg (kernelComp _) (kernelTensor_det_det _ _)).trans (kernelComp_det_det _ _)
    let s2 : kernelComp
        (kernelTensor (detKernel (A := X) (B := X) (fun x => x))
          (detKernel (A := .prod X (.prod Y Y)) (B := .prod (.prod X Y) Y) (fun p => ((p.1, p.2.1), p.2.2))))
        (kernelComp
          (detKernel (A := .prod (.prod X X) (.prod Y Y)) (B := .prod X (.prod X (.prod Y Y))) (fun p => (p.1.1, (p.1.2, p.2))))
          (kernelTensor (detKernel (A := X) (B := .prod X X) (fun x => (x, x)))
                        (detKernel (A := Y) (B := .prod Y Y) (fun y => (y, y))))) =
        detKernel (A := .prod X Y) (B := .prod X (.prod (.prod X Y) Y)) (fun p => (p.1, ((p.1, p.2), p.2))) :=
      (congrArg (fun k => kernelComp k _) (kernelTensor_det_det _ _)).trans
        ((congrArg (kernelComp _) s1).trans (kernelComp_det_det _ _))
    let s3 : kernelComp
        (kernelTensor (detKernel (A := X) (B := X) (fun x => x))
          (kernelTensor (detKernel (A := .prod X Y) (B := .prod Y X) (fun p => (p.2, p.1)))
                        (detKernel (A := Y) (B := Y) (fun y => y))))
        _ =
        detKernel (A := .prod X Y) (B := .prod X (.prod (.prod Y X) Y)) (fun p => (p.1, ((p.2, p.1), p.2))) :=
      (congrArg (fun k => kernelComp k _)
        ((congrArg (kernelTensor _) (kernelTensor_det_det _ _)).trans (kernelTensor_det_det _ _))).trans
        ((congrArg (kernelComp _) s2).trans (kernelComp_det_det _ _))
    let s4 : kernelComp
        (kernelTensor (detKernel (A := X) (B := X) (fun x => x))
          (detKernel (A := .prod (.prod Y X) Y) (B := .prod Y (.prod X Y)) (fun p => (p.1.1, (p.1.2, p.2)))))
        _ =
        detKernel (A := .prod X Y) (B := .prod X (.prod Y (.prod X Y))) (fun p => (p.1, (p.2, (p.1, p.2)))) :=
      (congrArg (fun k => kernelComp k _) (kernelTensor_det_det _ _)).trans
        ((congrArg (kernelComp _) s3).trans (kernelComp_det_det _ _))
    let s5 : kernelComp
        (detKernel (A := .prod X (.prod Y (.prod X Y))) (B := .prod (.prod X Y) (.prod X Y)) (fun p => ((p.1, p.2.1), p.2.2)))
        _ =
        detKernel (A := .prod X Y) (B := .prod (.prod X Y) (.prod X Y)) (fun p => ((p.1, p.2), (p.1, p.2))) :=
      (congrArg (kernelComp _) s4).trans (kernelComp_det_det _ _)
    (finKernel_ext (A := .prod X Y) (B := .prod (.prod X Y) (.prod X Y)) (fun ⟨_, _⟩ _ => rfl)).trans s5.symm

private theorem finStoch_isDet_detKernel {A B : FinObj} (f : FinEl A → FinEl B) :
    IsDet finStoch (detKernel f) := by
  unfold IsDet
  have h1 := kernelComp_det_det (A := A) (B := B) (C := .prod B B) (fun b => (b, b)) f
  have h2 := (congrArg (fun k => kernelComp k (detKernel (A := A) (B := .prod A A) (fun a => (a, a))))
    (kernelTensor_det_det f f)).trans (kernelComp_det_det _ _)
  exact h1.trans h2.symm

/-! ## Part D: Concrete Positive & Negative Witnesses in `FinStoch` -/

private theorem probZero_ne_half_mul_half : probZero ≠ probMul probHalf probHalf := by
  intro h
  have hrel : PreProb.equiv ⟨0, 1, Nat.zero_lt_one⟩ ⟨1 * 1, 2 * 2, by decide⟩ :=
    Quotient.exact h
  dsimp [PreProb.equiv] at hrel
  omega

private theorem denote_let_dup_general {Obj : Type} {Hom : Obj → Obj → Type}
    {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
    {C : MarkovCat Obj Hom unitObj tensorObj}
    {S : Sig} (I : Interp S C) {Γ : Ctx S.Base} {A : Ty S.Base} (t : Term S Γ A) :
    denoteTerm I (.letIn t (.pair (.var .here) (.var .here))) =
    C.comp (C.copy (denoteTy I A)) (denoteTerm I t) := by
  change C.comp
      (C.comp (C.tensorHom (fstProj C (denoteTy I A) (denoteCtx I Γ))
        (fstProj C (denoteTy I A) (denoteCtx I Γ)))
        (C.copy (tensorObj (denoteTy I A) (denoteCtx I Γ))))
      (C.comp (C.tensorHom (denoteTerm I t) (C.id (denoteCtx I Γ))) (C.copy (denoteCtx I Γ))) =
    C.comp (C.copy (denoteTy I A)) (denoteTerm I t)
  rw [← isDet_fstProj C (denoteTy I A) (denoteCtx I Γ), C.comp_assoc, fstProj_pair]

private theorem denote_fst_let_dup {Obj : Type} {Hom : Obj → Obj → Type}
    {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
    {C : MarkovCat Obj Hom unitObj tensorObj}
    {S : Sig} (I : Interp S C) {Γ : Ctx S.Base} {A : Ty S.Base} (t : Term S Γ A) :
    denoteTerm I (.fst (.letIn t (.pair (.var .here) (.var .here)))) = denoteTerm I t := by
  calc denoteTerm I (.fst (.letIn t (.pair (.var .here) (.var .here))))
      = C.comp (fstProj C (denoteTy I A) (denoteTy I A))
          (denoteTerm I (.letIn t (.pair (.var .here) (.var .here)))) := rfl
    _ = C.comp (fstProj C (denoteTy I A) (denoteTy I A))
          (C.comp (C.copy (denoteTy I A)) (denoteTerm I t)) := by
          rw [denote_let_dup_general]
    _ = denoteTerm I t := by rw [← C.comp_assoc, fstProj_copy, C.id_comp]

private theorem denote_snd_let_dup {Obj : Type} {Hom : Obj → Obj → Type}
    {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
    {C : MarkovCat Obj Hom unitObj tensorObj}
    {S : Sig} (I : Interp S C) {Γ : Ctx S.Base} {A : Ty S.Base} (t : Term S Γ A) :
    denoteTerm I (.snd (.letIn t (.pair (.var .here) (.var .here)))) = denoteTerm I t := by
  calc denoteTerm I (.snd (.letIn t (.pair (.var .here) (.var .here))))
      = C.comp (sndProj C (denoteTy I A) (denoteTy I A))
          (denoteTerm I (.letIn t (.pair (.var .here) (.var .here)))) := rfl
    _ = C.comp (sndProj C (denoteTy I A) (denoteTy I A))
          (C.comp (C.copy (denoteTy I A)) (denoteTerm I t)) := by
          rw [denote_let_dup_general]
    _ = denoteTerm I t := by rw [← C.comp_assoc, sndProj_copy, C.id_comp]

private theorem denote_pair_congr {Obj : Type} {Hom : Obj → Obj → Type}
    {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
    {C : MarkovCat Obj Hom unitObj tensorObj}
    {S : Sig} (I : Interp S C) {Γ : Ctx S.Base} {A B : Ty S.Base}
    {t₁ t₂ : Term S Γ A} {u₁ u₂ : Term S Γ B}
    (ht : denoteTerm I t₁ = denoteTerm I t₂) (hu : denoteTerm I u₁ = denoteTerm I u₂) :
    denoteTerm I (.pair t₁ u₁) = denoteTerm I (.pair t₂ u₂) := by
  dsimp only [denoteTerm]
  rw [ht, hu]

private theorem witness_corr_ne_indep :
    denoteTerm (bitInterp finStoch) corrCoinPair ≠
    denoteTerm (bitInterp finStoch) indepCoinPair := by
  intro heq
  have hval := congrArg (fun k => k.prob () (⟨0, by decide⟩, ⟨1, by decide⟩)) heq
  have hL : (denoteTerm (bitInterp finStoch) corrCoinPair).prob () (⟨0, by decide⟩, ⟨1, by decide⟩) =
      probZero := by
    have hsimp := denote_let_dup_general (bitInterp finStoch) (coinTerm (Γ := []))
    change (denoteTerm (bitInterp finStoch) (.letIn (coinTerm (Γ := [])) (.pair (.var .here) (.var .here)))).prob
      () (⟨0, by decide⟩, ⟨1, by decide⟩) = probZero
    rw [hsimp]
    dsimp [coinTerm, denoteTerm, bitInterp, finStoch, kernelComp, kernelCompFn, detKernel,
           fairCoinKernel, finEnum]
    apply Quotient.sound
    rfl
  have hR : (denoteTerm (bitInterp finStoch) indepCoinPair).prob () (⟨0, by decide⟩, ⟨1, by decide⟩) =
      probMul probHalf probHalf := by
    dsimp [indepCoinPair, coinTerm, denoteTerm, bitInterp, finStoch, kernelComp, kernelCompFn,
           kernelTensor, kernelTensorFn, detKernel, fairCoinKernel, finEnum]
    apply Quotient.sound
    rfl
  rw [hL, hR] at hval
  exact probZero_ne_half_mul_half hval

private theorem witness_cartesian_eta_fails :
    denoteTerm (bitInterp finStoch) (.pair (.fst corrCoinPair) (.snd corrCoinPair)) ≠
    denoteTerm (bitInterp finStoch) corrCoinPair := by
  intro heq
  have hfst := denote_fst_let_dup (bitInterp finStoch) (coinTerm (Γ := []))
  have hsnd := denote_snd_let_dup (bitInterp finStoch) (coinTerm (Γ := []))
  have hpair := denote_pair_congr (bitInterp finStoch) hfst hsnd
  exact witness_corr_ne_indep (heq.symm.trans hpair)

end ProbAlgebra

end OMA.P_mo_486899

theorem OMA.solution : type_of% @OMA.S_mo_486899.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ C S I _ _ _ _ h
    exact OMA.P_mo_486899.soundness I h
  · intro _ _ _ _ C S I _ _ t
    exact OMA.P_mo_486899.isDet_iff_let_dup I t
  · refine ⟨OMA.P_mo_486899.finStoch, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _; rfl
    · intro _ _ _ _ _ _; rfl
    · exact OMA.S_mo_486899.MarkovEquiv.let_comm
        (OMA.S_mo_486899.coinTerm (Γ := []))
        (OMA.S_mo_486899.coinTerm (Γ := []))
        (.pair (.var (.there .here)) (.var .here))
    · exact OMA.S_mo_486899.MarkovEquiv.let_discard
        (OMA.S_mo_486899.coinTerm (Γ := [.base .bit]))
        (.var .here)
    · exact OMA.P_mo_486899.witness_corr_ne_indep
    · intro hdet
      exact OMA.P_mo_486899.witness_corr_ne_indep
        ((OMA.P_mo_486899.isDet_iff_let_dup
          (OMA.S_mo_486899.bitInterp OMA.P_mo_486899.finStoch)
          (OMA.S_mo_486899.coinTerm (Γ := []))).mp hdet)
    · exact OMA.S_mo_486899.MarkovEquiv.let_pair_eta OMA.S_mo_486899.corrCoinPair
    · exact OMA.P_mo_486899.witness_cartesian_eta_fails
    · dsimp [OMA.S_mo_486899.denoteTerm, OMA.S_mo_486899.denoteVar, OMA.S_mo_486899.bitInterp]
      exact OMA.P_mo_486899.isDet_comp OMA.P_mo_486899.finStoch
        (OMA.P_mo_486899.finStoch_isDet_detKernel (A := .fin 2) (B := .fin 2) OMA.S_mo_486899.bitNotFn)
        (OMA.P_mo_486899.isDet_fstProj OMA.P_mo_486899.finStoch (.fin 2) .unit)
    · exact (OMA.P_mo_486899.isDet_iff_let_dup
        (OMA.S_mo_486899.bitInterp OMA.P_mo_486899.finStoch)
        (.op .notOp (.var (.here (Γ := []))))).mp (by
          dsimp [OMA.S_mo_486899.denoteTerm, OMA.S_mo_486899.denoteVar, OMA.S_mo_486899.bitInterp]
          exact OMA.P_mo_486899.isDet_comp OMA.P_mo_486899.finStoch
            (OMA.P_mo_486899.finStoch_isDet_detKernel (A := .fin 2) (B := .fin 2) OMA.S_mo_486899.bitNotFn)
            (OMA.P_mo_486899.isDet_fstProj OMA.P_mo_486899.finStoch (.fin 2) .unit))
