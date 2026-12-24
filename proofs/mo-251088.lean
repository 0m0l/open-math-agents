import OMAStatements.S_mo_251088
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_251088
namespace X155w8
variable {Obj : Type} (C : StrictDiagramCat Obj)

theorem ic1 {L1 M1 L2 M2 : List Obj} (f : C.Hom L1 M1) (g : C.Hom L2 M2) :
    C.comp (C.tensor f (C.id L2)) (C.tensor (C.id M1) g) = C.tensor f g := by
  rw [C.tensor_comp, C.comp_id, C.id_comp]

theorem ic2 {L1 M1 L2 M2 : List Obj} (f : C.Hom L1 M1) (g : C.Hom L2 M2) :
    C.comp (C.tensor (C.id L1) g) (C.tensor f (C.id M2)) = C.tensor f g := by
  rw [C.tensor_comp, C.comp_id, C.id_comp]

theorem tcr {L M N : List Obj} (f : C.Hom L M) (g : C.Hom M N) (K : List Obj) :
    C.tensor (C.comp f g) (C.id K) = C.comp (C.tensor f (C.id K)) (C.tensor g (C.id K)) := by
  rw [C.tensor_comp, C.comp_id]

theorem tcl {L M N : List Obj} (f : C.Hom L M) (g : C.Hom M N) (K : List Obj) :
    C.tensor (C.id K) (C.comp f g) = C.comp (C.tensor (C.id K) f) (C.tensor (C.id K) g) := by
  rw [C.tensor_comp, C.comp_id]

theorem smash_mul_unit {A B : Obj} (MA : MonoidObj C [A]) (MB : MonoidObj C [B]) (D : AlgDistLaw C MA MB) :
    C.comp (C.tensor (C.id [A, B]) (smashUnit C MA MB)) (smashMul C MA MB D.ψ) = C.id [A, B] := by
  unfold smashUnit smashMul
  have e1 : C.tensor (C.id [A, B]) (C.tensor MA.unit MB.unit) =
      C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) MA.unit) MB.unit) := by
    exact (congrArg (fun t => C.tensor t (C.tensor MA.unit MB.unit)) (C.tensor_id [A] [B])).symm.trans <| (C.tensor_assoc (C.id [A]) (C.id [B]) (C.tensor MA.unit MB.unit)).trans
      (congrArg (C.tensor (C.id [A])) (C.tensor_assoc (C.id [B]) MA.unit MB.unit).symm)
  rw [e1, ← C.comp_assoc, C.tensor_comp, C.tensor_comp, D.unit_right, C.comp_id, C.comp_id]
  have e2 : C.tensor (C.id [A]) (C.tensor (C.tensor MA.unit (C.id [B])) MB.unit) =
      C.tensor (C.tensor (C.id [A]) MA.unit) (C.tensor (C.id [B]) MB.unit) :=
    (congrArg (C.tensor (C.id [A])) (C.tensor_assoc MA.unit (C.id [B]) MB.unit)).trans
      (C.tensor_assoc (C.id [A]) MA.unit (C.tensor (C.id [B]) MB.unit)).symm
  rw [e2, C.tensor_comp]
  have h1 := MA.mul_unit
  have h2 := MB.mul_unit
  unfold castHom at h1 h2
  erw [h1, h2, C.tensor_id]
  rfl

theorem smash_unit_mul {A B : Obj} (MA : MonoidObj C [A]) (MB : MonoidObj C [B]) (D : AlgDistLaw C MA MB) :
    C.comp (C.tensor (smashUnit C MA MB) (C.id [A, B])) (smashMul C MA MB D.ψ) = C.id [A, B] := by
  unfold smashUnit smashMul
  have e1 : C.tensor (C.tensor MA.unit MB.unit) (C.id [A, B]) =
      C.tensor MA.unit (C.tensor (C.tensor MB.unit (C.id [A])) (C.id [B])) :=
    (C.tensor_assoc MA.unit MB.unit (C.id [A, B])).trans <|
      (congrArg (fun t => C.tensor MA.unit (C.tensor MB.unit t)) (C.tensor_id [A] [B]).symm).trans
      (congrArg (C.tensor MA.unit) (C.tensor_assoc MB.unit (C.id [A]) (C.id [B])).symm)
  rw [e1, ← C.comp_assoc, C.tensor_comp, C.tensor_comp, D.unit_left, C.comp_id, C.comp_id]
  have e2 : C.tensor MA.unit (C.tensor (C.tensor (C.id [A]) MB.unit) (C.id [B])) =
      C.tensor (C.tensor MA.unit (C.id [A])) (C.tensor MB.unit (C.id [B])) :=
    (congrArg (C.tensor MA.unit) (C.tensor_assoc (C.id [A]) MB.unit (C.id [B]))).trans
      (C.tensor_assoc MA.unit (C.id [A]) (C.tensor MB.unit (C.id [B]))).symm
  rw [e2, C.tensor_comp, MA.unit_mul, MB.unit_mul]
  exact C.tensor_id [A] [B]

theorem smash_mul_assoc {A B : Obj} (MA : MonoidObj C [A]) (MB : MonoidObj C [B]) (D : AlgDistLaw C MA MB) :
    C.comp (C.tensor (smashMul C MA MB D.ψ) (C.id [A, B])) (smashMul C MA MB D.ψ) =
      C.comp (C.tensor (C.id [A, B]) (smashMul C MA MB D.ψ)) (smashMul C MA MB D.ψ) := by
  unfold smashMul
  -- names
  have hA := MA.mul_assoc
  have hB := MB.mul_assoc
  unfold castHom at hA hB
  -- normal form pieces
  have eL1 : C.tensor (C.tensor MA.mul MB.mul) (C.id [A, B]) =
      C.tensor MA.mul (C.tensor (C.tensor MB.mul (C.id [A])) (C.id [B])) :=
    (congrArg (C.tensor (C.tensor MA.mul MB.mul)) (C.tensor_id [A] [B]).symm).trans <|
      (C.tensor_assoc MA.mul MB.mul (C.tensor (C.id [A]) (C.id [B]))).trans
      (congrArg (C.tensor MA.mul) (C.tensor_assoc MB.mul (C.id [A]) (C.id [B])).symm)
  have eL2 : C.comp (C.tensor MA.mul (C.tensor (C.tensor MB.mul (C.id [A])) (C.id [B])))
      (C.tensor (C.id [A]) (C.tensor D.ψ (C.id [B]))) =
      C.tensor MA.mul (C.tensor (C.comp (C.tensor (C.id [B]) D.ψ : C.Hom [B, B, A] [B, A, B])
        (C.comp (C.tensor D.ψ (C.id [B]) : C.Hom [B, A, B] [A, B, B])
          (C.tensor (C.id [A]) MB.mul : C.Hom [A, B, B] [A, B]))) (C.id [B])) := by
    rw [C.tensor_comp, C.tensor_comp, C.comp_id, C.comp_id]
    exact congrArg (fun t => C.tensor MA.mul (C.tensor t (C.id [B]))) D.mul_left
  have eL3 : C.tensor MA.mul (C.tensor (C.comp (C.tensor (C.id [B]) D.ψ : C.Hom [B, B, A] [B, A, B])
        (C.comp (C.tensor D.ψ (C.id [B]) : C.Hom [B, A, B] [A, B, B])
          (C.tensor (C.id [A]) MB.mul : C.Hom [A, B, B] [A, B]))) (C.id [B])) =
      C.comp (C.tensor (C.id [A, A]) (C.tensor (C.comp (C.tensor (C.id [B]) D.ψ : C.Hom [B, B, A] [B, A, B])
        (C.comp (C.tensor D.ψ (C.id [B]) : C.Hom [B, A, B] [A, B, B])
          (C.tensor (C.id [A]) MB.mul : C.Hom [A, B, B] [A, B]))) (C.id [B])))
        (C.tensor MA.mul (C.id [A, B, B])) := (ic2 C _ _).symm
  have eL4 : C.comp (C.tensor MA.mul (C.id [A, B, B])) (C.tensor MA.mul MB.mul :) =
      C.tensor (C.comp (C.tensor MA.mul (C.id [A])) MA.mul) MB.mul := by
    have : C.tensor MA.mul (C.id [A, B, B]) = C.tensor (C.tensor MA.mul (C.id [A])) (C.id [B, B]) :=
      (congrArg (C.tensor MA.mul) (C.tensor_id [A] [B, B]).symm).trans
        (C.tensor_assoc MA.mul (C.id [A]) (C.id [B, B])).symm
    rw [this, C.tensor_comp, C.id_comp]
  have eL5a : C.tensor (C.comp (C.tensor (C.id [B]) D.ψ : C.Hom [B, B, A] [B, A, B])
        (C.comp (C.tensor D.ψ (C.id [B]) : C.Hom [B, A, B] [A, B, B])
          (C.tensor (C.id [A]) MB.mul : C.Hom [A, B, B] [A, B]))) (C.id [B]) =
      C.comp (C.tensor (C.tensor (C.id [B]) D.ψ) (C.id [B])) (C.comp (C.tensor (C.tensor D.ψ (C.id [B])) (C.id [B]) :)
        (C.tensor (C.tensor (C.id [A]) MB.mul) (C.id [B]) :)) := by
    rw [C.tensor_comp, C.tensor_comp, C.comp_id, C.comp_id]
  have eL5 : C.tensor (C.id [A, A]) (C.comp (C.tensor (C.tensor (C.id [B]) D.ψ) (C.id [B])) (C.comp (C.tensor (C.tensor D.ψ (C.id [B])) (C.id [B]) :)
        (C.tensor (C.tensor (C.id [A]) MB.mul) (C.id [B]) :))) =
      C.comp (C.tensor (C.id [A, A]) (C.tensor (C.id [B]) (C.tensor D.ψ (C.id [B]))))
        (C.comp (C.tensor (C.id [A, A]) (C.tensor D.ψ (C.id [B, B])) :)
          (C.tensor (C.id [A, A, A]) (C.tensor MB.mul (C.id [B])) :)) := by
    have h1 : C.tensor (C.tensor (C.id [B]) D.ψ) (C.id [B]) = C.tensor (C.id [B]) (C.tensor D.ψ (C.id [B])) :=
      C.tensor_assoc (C.id [B]) D.ψ (C.id [B])
    have h2 : C.tensor (C.tensor D.ψ (C.id [B])) (C.id [B]) = C.tensor D.ψ (C.id [B, B]) :=
      (C.tensor_assoc D.ψ (C.id [B]) (C.id [B])).trans (congrArg (C.tensor D.ψ) (C.tensor_id [B] [B]))
    have h3 : C.tensor (C.id [A, A]) (C.tensor (C.tensor (C.id [A]) MB.mul) (C.id [B])) =
        C.tensor (C.id [A, A, A]) (C.tensor MB.mul (C.id [B])) :=
      (congrArg (C.tensor (C.id [A, A])) (C.tensor_assoc (C.id [A]) MB.mul (C.id [B]))).trans <|
        (C.tensor_assoc (C.id [A, A]) (C.id [A]) (C.tensor MB.mul (C.id [B]))).symm.trans
        (congrArg (fun t => C.tensor t (C.tensor MB.mul (C.id [B]))) (C.tensor_id [A, A] [A]))
    conv_rhs => rw [← h1, ← h2, ← h3, C.tensor_comp, C.tensor_comp, C.comp_id, C.comp_id]
  have eL6 : C.comp (C.tensor (C.id [A, A, A]) (C.tensor MB.mul (C.id [B])))
      (C.tensor (C.comp (C.tensor MA.mul (C.id [A])) MA.mul) MB.mul :) =
      C.tensor (C.comp (C.tensor MA.mul (C.id [A])) MA.mul) (C.comp (C.tensor MB.mul (C.id [B])) MB.mul) := by
    rw [C.tensor_comp, C.id_comp]
  have starL : C.comp (C.tensor (C.tensor MA.mul MB.mul) (C.id [A, B]))
      (C.comp (C.tensor (C.id [A]) (C.tensor D.ψ (C.id [B])) :) (C.tensor MA.mul MB.mul :)) =
      C.comp (C.tensor (C.id [A, A]) (C.tensor (C.id [B]) (C.tensor D.ψ (C.id [B]))))
        (C.comp (C.tensor (C.id [A, A]) (C.tensor D.ψ (C.id [B, B])) :)
          (C.tensor (C.comp (C.tensor MA.mul (C.id [A])) MA.mul) (C.comp (C.tensor MB.mul (C.id [B])) MB.mul) :)) := by
    rw [← C.comp_assoc, eL1, eL2, eL3, C.comp_assoc, eL4, eL5a, eL5, C.comp_assoc, C.comp_assoc, eL6]
  have eR1 : C.tensor (C.id [A, B]) (C.tensor MA.mul MB.mul) =
      C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) MA.mul) MB.mul) :=
    (congrArg (fun t => C.tensor t (C.tensor MA.mul MB.mul)) (C.tensor_id [A] [B]).symm).trans <|
      (C.tensor_assoc (C.id [A]) (C.id [B]) (C.tensor MA.mul MB.mul)).trans
      (congrArg (C.tensor (C.id [A])) (C.tensor_assoc (C.id [B]) MA.mul MB.mul).symm)
  have eR2 : C.comp (C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) MA.mul) MB.mul))
      (C.tensor (C.id [A]) (C.tensor D.ψ (C.id [B])) :) =
      C.tensor (C.id [A]) (C.tensor (C.comp (C.tensor D.ψ (C.id [A]) : C.Hom [B, A, A] [A, B, A])
        (C.comp (C.tensor (C.id [A]) D.ψ : C.Hom [A, B, A] [A, A, B])
          (C.tensor MA.mul (C.id [B]) : C.Hom [A, A, B] [A, B]))) MB.mul) := by
    rw [C.tensor_comp, C.tensor_comp, C.comp_id, C.comp_id]
    exact congrArg (fun t => C.tensor (C.id [A]) (C.tensor t MB.mul)) D.mul_right
  have k1 : C.tensor (C.id [A]) (C.tensor (C.tensor D.ψ (C.id [A])) (C.id [B, B])) =
      C.tensor (C.id [A]) (C.tensor D.ψ (C.id [A, B, B])) :=
    congrArg (C.tensor (C.id [A])) ((C.tensor_assoc D.ψ (C.id [A]) (C.id [B, B])).trans
      (congrArg (C.tensor D.ψ) (C.tensor_id [A] [B, B])))
  have k2 : C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [A]) D.ψ) (C.id [B, B])) =
      C.tensor (C.id [A, A]) (C.tensor D.ψ (C.id [B, B])) :=
    (congrArg (C.tensor (C.id [A])) (C.tensor_assoc (C.id [A]) D.ψ (C.id [B, B]))).trans <|
      (C.tensor_assoc (C.id [A]) (C.id [A]) (C.tensor D.ψ (C.id [B, B]))).symm.trans
      (congrArg (fun t => C.tensor t (C.tensor D.ψ (C.id [B, B]))) (C.tensor_id [A] [A]))
  have eR4 : C.tensor (C.id [A]) (C.tensor (C.comp (C.tensor D.ψ (C.id [A]) : C.Hom [B, A, A] [A, B, A])
        (C.comp (C.tensor (C.id [A]) D.ψ : C.Hom [A, B, A] [A, A, B])
          (C.tensor MA.mul (C.id [B]) : C.Hom [A, A, B] [A, B]))) MB.mul) =
      C.comp (C.tensor (C.id [A]) (C.tensor D.ψ (C.id [A, B, B])))
        (C.comp (C.tensor (C.id [A, A]) (C.tensor D.ψ (C.id [B, B])) :)
          (C.comp (C.tensor (C.id [A]) (C.tensor (C.tensor MA.mul (C.id [B])) (C.id [B, B])) :)
            (C.tensor (C.id [A]) (C.tensor (C.id [A, B]) MB.mul) :))) := by
    conv_lhs => rw [← ic1 C _ MB.mul, tcl, tcr, tcr, tcl, tcl]
    erw [k1, k2]
    simp only [C.comp_assoc]
    rfl
  have hA' : C.comp (C.tensor (C.id [A]) MA.mul) MA.mul = C.comp (C.tensor MA.mul (C.id [A])) MA.mul :=
    MA.mul_assoc.symm
  have hB' : C.comp (C.tensor (C.id [B]) MB.mul) MB.mul = C.comp (C.tensor MB.mul (C.id [B])) MB.mul :=
    MB.mul_assoc.symm
  have eR5 : C.comp (C.tensor (C.id [A]) (C.tensor (C.tensor MA.mul (C.id [B])) (C.id [B, B])))
      (C.comp (C.tensor (C.id [A]) (C.tensor (C.id [A, B]) MB.mul) :) (C.tensor MA.mul MB.mul :)) =
      C.tensor (C.comp (C.tensor MA.mul (C.id [A])) MA.mul) (C.comp (C.tensor MB.mul (C.id [B])) MB.mul) := by
    have j1 : C.tensor (C.id [A]) (C.tensor (C.tensor MA.mul (C.id [B])) (C.id [B, B])) =
        C.tensor (C.id [A]) (C.tensor MA.mul (C.id [B, B, B])) :=
      congrArg (C.tensor (C.id [A])) ((C.tensor_assoc MA.mul (C.id [B]) (C.id [B, B])).trans
        (congrArg (C.tensor MA.mul) (C.tensor_id [B] [B, B])))
    have j2 : C.tensor (C.id [A]) (C.tensor (C.id [A, B]) MB.mul) =
        C.tensor (C.id [A]) (C.tensor (C.id [A]) (C.tensor (C.id [B]) MB.mul)) :=
      congrArg (C.tensor (C.id [A])) ((congrArg (fun t => C.tensor t MB.mul) (C.tensor_id [A] [B]).symm).trans
        (C.tensor_assoc (C.id [A]) (C.id [B]) MB.mul))
    have j3 : C.tensor (C.id [A]) (C.tensor MA.mul (C.tensor (C.id [B]) MB.mul)) =
        C.tensor (C.tensor (C.id [A]) MA.mul) (C.tensor (C.id [B]) MB.mul) :=
      (C.tensor_assoc (C.id [A]) MA.mul (C.tensor (C.id [B]) MB.mul)).symm
    rw [j1, j2, ← C.comp_assoc, C.tensor_comp, C.tensor_comp, C.comp_id, C.comp_id, C.id_comp, j3,
      C.tensor_comp, hA', hB']
  have starR : C.comp (C.tensor (C.id [A, B]) (C.tensor MA.mul MB.mul))
      (C.comp (C.tensor (C.id [A]) (C.tensor D.ψ (C.id [B])) :) (C.tensor MA.mul MB.mul :)) =
      C.comp (C.tensor (C.id [A]) (C.tensor D.ψ (C.id [A, B, B])))
        (C.comp (C.tensor (C.id [A, A]) (C.tensor D.ψ (C.id [B, B])) :)
          (C.tensor (C.comp (C.tensor MA.mul (C.id [A])) MA.mul) (C.comp (C.tensor MB.mul (C.id [B])) MB.mul) :)) := by
    rw [← C.comp_assoc, eR1, eR2, eR4]
    simp only [C.comp_assoc]
    rw [eR5]
  have starC : C.comp (C.tensor (C.tensor (C.id [A]) (C.tensor D.ψ (C.id [B]))) (C.id [A, B]))
      (C.tensor (C.id [A, A]) (C.tensor (C.id [B]) (C.tensor D.ψ (C.id [B]))) :) =
      C.comp (C.tensor (C.id [A, B]) (C.tensor (C.id [A]) (C.tensor D.ψ (C.id [B]))))
        (C.tensor (C.id [A]) (C.tensor D.ψ (C.id [A, B, B])) :) := by
    have p1 : C.tensor (C.tensor (C.id [A]) (C.tensor D.ψ (C.id [B]))) (C.id [A, B]) =
        C.tensor (C.id [A]) (C.tensor D.ψ (C.id [B, A, B])) :=
      (C.tensor_assoc (C.id [A]) (C.tensor D.ψ (C.id [B])) (C.id [A, B])).trans
        (congrArg (C.tensor (C.id [A])) ((C.tensor_assoc D.ψ (C.id [B]) (C.id [A, B])).trans
          (congrArg (C.tensor D.ψ) (C.tensor_id [B] [A, B]))))
    have p2 : C.tensor (C.id [A, A]) (C.tensor (C.id [B]) (C.tensor D.ψ (C.id [B]))) =
        C.tensor (C.id [A]) (C.tensor (C.id [A, B]) (C.tensor D.ψ (C.id [B]))) :=
      (congrArg (fun t => C.tensor t (C.tensor (C.id [B]) (C.tensor D.ψ (C.id [B])))) (C.tensor_id [A] [A]).symm).trans <|
        (C.tensor_assoc (C.id [A]) (C.id [A]) (C.tensor (C.id [B]) (C.tensor D.ψ (C.id [B])))).trans
        (congrArg (C.tensor (C.id [A])) ((C.tensor_assoc (C.id [A]) (C.id [B]) (C.tensor D.ψ (C.id [B]))).symm.trans
          (congrArg (fun t => C.tensor t (C.tensor D.ψ (C.id [B]))) (C.tensor_id [A] [B]))))
    have q2 : C.tensor (C.id [A, B]) (C.tensor (C.id [A]) (C.tensor D.ψ (C.id [B]))) =
        C.tensor (C.id [A]) (C.tensor (C.id [B, A]) (C.tensor D.ψ (C.id [B]))) :=
      (congrArg (fun t => C.tensor t (C.tensor (C.id [A]) (C.tensor D.ψ (C.id [B])))) (C.tensor_id [A] [B]).symm).trans <|
        (C.tensor_assoc (C.id [A]) (C.id [B]) (C.tensor (C.id [A]) (C.tensor D.ψ (C.id [B])))).trans
        (congrArg (C.tensor (C.id [A])) ((C.tensor_assoc (C.id [B]) (C.id [A]) (C.tensor D.ψ (C.id [B]))).symm.trans
          (congrArg (fun t => C.tensor t (C.tensor D.ψ (C.id [B]))) (C.tensor_id [B] [A]))))
    rw [p1, p2, q2]
    conv_lhs => rw [C.tensor_comp, C.comp_id]; erw [ic1]
    conv_rhs => rw [C.tensor_comp, C.comp_id]; erw [ic2]
  rw [tcr, tcl, C.comp_assoc, C.comp_assoc, starL, starR, ← C.comp_assoc, ← C.comp_assoc, starC]
  simp only [C.comp_assoc]
def smashMon {A B : Obj} (MA : MonoidObj C [A]) (MB : MonoidObj C [B]) (D : AlgDistLaw C MA MB) :
    MonoidObj C [A, B] where
  mul := smashMul C MA MB D.ψ
  unit := smashUnit C MA MB
  mul_assoc := smash_mul_assoc C MA MB D
  unit_mul := smash_unit_mul C MA MB D
  mul_unit := smash_mul_unit C MA MB D

theorem heq_tensor_assoc {L1 M1 L2 M2 L3 M3 : List Obj} (f : C.Hom L1 M1) (g : C.Hom L2 M2) (h : C.Hom L3 M3) :
    HEq (C.tensor (C.tensor f g) h) (C.tensor f (C.tensor g h)) := by
  have := C.tensor_assoc f g h
  rw [← this]
  simp only [heq_eqRec_iff, heq_iff_eq]

theorem heq_tensor_empty_right {L M : List Obj} (f : C.Hom L M) :
    HEq (C.tensor f (C.id [])) f := by
  have := C.tensor_empty_right f
  conv_rhs => rw [← this]
  simp only [heq_eqRec_iff, heq_iff_eq]

def opC : StrictDiagramCat Obj where
  Hom L M := C.Hom M L
  id L := C.id L
  comp f g := C.comp g f
  tensor f g := C.tensor f g
  id_comp f := C.comp_id f
  comp_id f := C.id_comp f
  comp_assoc f g h := (C.comp_assoc h g f).symm
  tensor_id := C.tensor_id
  tensor_comp f1 g1 f2 g2 := C.tensor_comp g1 f1 g2 f2
  tensor_assoc f g h := by
    apply eq_of_heq
    simp only [eqRec_heq_iff]
    exact heq_tensor_assoc C f g h
  tensor_empty_left f := C.tensor_empty_left f
  tensor_empty_right f := by
    apply eq_of_heq
    simp only [eqRec_heq_iff]
    exact heq_tensor_empty_right C f

def monOp {A : Obj} (K : ComonoidObj C [A]) : MonoidObj (opC C) [A] where
  mul := K.comul
  unit := K.counit
  mul_assoc := K.comul_assoc
  unit_mul := K.counit_comul
  mul_unit := K.comul_counit

def comonOfOp {A B : Obj} (M : MonoidObj (opC C) [A, B]) : ComonoidObj C [A, B] where
  comul := M.mul
  counit := M.unit
  comul_assoc := M.mul_assoc
  counit_comul := M.unit_mul
  comul_counit := M.mul_unit

def algOp {A B : Obj} {CA : ComonoidObj C [A]} {CB : ComonoidObj C [B]} (D : CoalgDistLaw C CA CB) :
    AlgDistLaw (opC C) (monOp C CA) (monOp C CB) where
  ψ := D.φ
  unit_left := D.counit_left
  unit_right := D.counit_right
  mul_right := D.comul_left.trans (C.comp_assoc _ _ _).symm
  mul_left := D.comul_right.trans (C.comp_assoc _ _ _).symm

def smashComon {A B : Obj} (CA : ComonoidObj C [A]) (CB : ComonoidObj C [B]) (D : CoalgDistLaw C CA CB) :
    ComonoidObj C [A, B] := comonOfOp C (smashMon (opC C) (monOp C CA) (monOp C CB) (algOp C D))

theorem part1a : ∀ (Obj : Type) (C : StrictDiagramCat Obj) (A B : Obj)
       (MA : MonoidObj C [A]) (MB : MonoidObj C [B]) (Dψ : AlgDistLaw C MA MB),
      ∃ M : MonoidObj C [A, B],
        M.mul = smashMul C MA MB Dψ.ψ ∧ M.unit = smashUnit C MA MB :=
  fun _ C _ _ MA MB D => ⟨smashMon C MA MB D, rfl, rfl⟩

theorem part1b : ∀ (Obj : Type) (C : StrictDiagramCat Obj) (A B : Obj)
       (CA : ComonoidObj C [A]) (CB : ComonoidObj C [B]) (Dφ : CoalgDistLaw C CA CB),
      ∃ K : ComonoidObj C [A, B],
        K.comul = smashComul C CA CB Dφ.φ ∧ K.counit = smashCounit C CA CB :=
  fun _ C _ _ CA CB D => ⟨smashComon C CA CB D, rfl, rfl⟩

section FL
variable {A B : Obj} (mA : C.Hom [A, A] [A]) (dA : C.Hom [A] [A, A]) (mB : C.Hom [B, B] [B])
  (dB : C.Hom [B] [B, B]) (ψ : C.Hom [B, A] [A, B]) (φ : C.Hom [A, B] [B, A])

def Wm (Z : C.Hom [B, A, B] [A, B, A]) : C.Hom [A, B, A, B] [A, B, A, B] :=
  C.comp (C.tensor (C.id [A, B, A]) dB)
    (C.comp (C.tensor (C.id [A]) (C.tensor Z (C.id [B])) :) (C.tensor mA (C.id [B, A, B]) :))

theorem idABA : C.id [A, B, A] = C.tensor (C.id [A]) (C.tensor (C.id [B]) (C.id [A])) :=
  ((congrArg (C.tensor (C.id [A])) (C.tensor_id [B] [A])).trans (C.tensor_id [A] [B, A])).symm

theorem fl_lhs :
    C.comp (C.tensor (C.id [A, B]) (C.comp (C.tensor dA dB) (C.tensor (C.id [A]) (C.tensor φ (C.id [B])) :)))
      (C.tensor (C.comp (C.tensor (C.id [A]) (C.tensor ψ (C.id [B]))) (C.tensor mA mB :)) (C.id [A, B]) :) =
    Wm C mA dB (C.comp (C.tensor (C.id [B]) (C.tensor dA (C.id [B])))
      (C.comp (C.tensor ψ φ :) (C.tensor (C.id [A]) (C.tensor mB (C.id [A])) :))) := by
  rw [tcl, tcr]
  -- L1 = M1 ; M2
  have a1 : C.tensor (C.id [A, B]) (C.tensor dA dB) =
      C.comp (C.tensor (C.id [A, B, A]) dB) (C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) (C.tensor dA (C.id [B]))) (C.id [B])) :) := by
    have u1 : C.tensor (C.id [A, B]) (C.tensor dA dB) = C.tensor (C.id [A]) (C.tensor (C.id [B]) (C.tensor dA dB)) :=
      (congrArg (fun t => C.tensor t (C.tensor dA dB)) (C.tensor_id [A] [B]).symm).trans
        (C.tensor_assoc (C.id [A]) (C.id [B]) (C.tensor dA dB))
    have u2 : C.tensor (C.id [A, B, A]) dB = C.tensor (C.id [A]) (C.tensor (C.id [B]) (C.tensor (C.id [A]) dB)) :=
      (congrArg (fun t => C.tensor t dB) (idABA C)).trans <|
        (C.tensor_assoc (C.id [A]) (C.tensor (C.id [B]) (C.id [A])) dB).trans
        (congrArg (C.tensor (C.id [A])) (C.tensor_assoc (C.id [B]) (C.id [A]) dB))
    have u3 : C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) (C.tensor dA (C.id [B]))) (C.id [B])) =
        C.tensor (C.id [A]) (C.tensor (C.id [B]) (C.tensor dA (C.id [B, B]))) :=
      congrArg (C.tensor (C.id [A])) ((C.tensor_assoc (C.id [B]) (C.tensor dA (C.id [B])) (C.id [B])).trans
        (congrArg (C.tensor (C.id [B])) ((C.tensor_assoc dA (C.id [B]) (C.id [B])).trans
          (congrArg (C.tensor dA) (C.tensor_id [B] [B])))))
    rw [u1, u2, u3, C.tensor_comp, C.tensor_comp, C.comp_id, C.comp_id, ic2]
  -- L2 ; L3 = M3
  have a2 : C.comp (C.tensor (C.id [A, B]) (C.tensor (C.id [A]) (C.tensor φ (C.id [B]))))
      (C.tensor (C.tensor (C.id [A]) (C.tensor ψ (C.id [B]))) (C.id [A, B]) :) =
      C.tensor (C.id [A]) (C.tensor (C.tensor ψ φ) (C.id [B])) := by
    have u1 : C.tensor (C.id [A, B]) (C.tensor (C.id [A]) (C.tensor φ (C.id [B]))) =
        C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B, A]) φ) (C.id [B])) :=
      (congrArg (fun t => C.tensor t (C.tensor (C.id [A]) (C.tensor φ (C.id [B])))) (C.tensor_id [A] [B]).symm).trans <|
        (C.tensor_assoc (C.id [A]) (C.id [B]) (C.tensor (C.id [A]) (C.tensor φ (C.id [B])))).trans
        (congrArg (C.tensor (C.id [A])) ((C.tensor_assoc (C.id [B]) (C.id [A]) (C.tensor φ (C.id [B]))).symm.trans <|
          (congrArg (fun t => C.tensor t (C.tensor φ (C.id [B]))) (C.tensor_id [B] [A])).trans
          (C.tensor_assoc (C.id [B, A]) φ (C.id [B])).symm))
    have u2 : C.tensor (C.tensor (C.id [A]) (C.tensor ψ (C.id [B]))) (C.id [A, B]) =
        C.tensor (C.id [A]) (C.tensor (C.tensor ψ (C.id [B, A])) (C.id [B])) :=
      (C.tensor_assoc (C.id [A]) (C.tensor ψ (C.id [B])) (C.id [A, B])).trans
        (congrArg (C.tensor (C.id [A])) ((C.tensor_assoc ψ (C.id [B]) (C.id [A, B])).trans <|
          (congrArg (C.tensor ψ) (C.tensor_id [B] [A, B])).trans <|
          (congrArg (C.tensor ψ) (C.tensor_id [B, A] [B]).symm).trans
          (C.tensor_assoc ψ (C.id [B, A]) (C.id [B])).symm))
    rw [u1, u2, C.tensor_comp, C.tensor_comp, C.comp_id, C.comp_id, ic2]
  -- L4 = M4 ; M5
  have a3 : C.tensor (C.tensor mA mB) (C.id [A, B]) =
      C.comp (C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [A]) (C.tensor mB (C.id [A]))) (C.id [B])))
        (C.tensor mA (C.id [B, A, B]) :) := by
    have u1 : C.tensor (C.tensor mA mB) (C.id [A, B]) = C.tensor mA (C.tensor mB (C.id [A, B])) :=
      C.tensor_assoc mA mB (C.id [A, B])
    have u2 : C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [A]) (C.tensor mB (C.id [A]))) (C.id [B])) =
        C.tensor (C.id [A, A]) (C.tensor mB (C.id [A, B])) :=
      (congrArg (C.tensor (C.id [A])) ((C.tensor_assoc (C.id [A]) (C.tensor mB (C.id [A])) (C.id [B])).trans
        (congrArg (C.tensor (C.id [A])) ((C.tensor_assoc mB (C.id [A]) (C.id [B])).trans
          (congrArg (C.tensor mB) (C.tensor_id [A] [B])))))).trans <|
        (C.tensor_assoc (C.id [A]) (C.id [A]) (C.tensor mB (C.id [A, B]))).symm.trans
        (congrArg (fun t => C.tensor t (C.tensor mB (C.id [A, B]))) (C.tensor_id [A] [A]))
    rw [u1, u2]
    exact (ic2 C mA (C.tensor mB (C.id [A, B]))).symm
  unfold Wm
  conv_rhs => rw [tcr, tcr, tcl, tcl]
  rw [a1, a3, ← a2]
  simp only [C.comp_assoc]

theorem fl_rhs (hA : C.comp mA dA = C.comp (C.tensor (C.id [A]) dA) (C.tensor mA (C.id [A]) :))
    (hB : C.comp mB dB = C.comp (C.tensor (C.id [B]) dB) (C.tensor mB (C.id [B]) :)) :
    C.comp (C.comp (C.tensor (C.id [A]) (C.tensor ψ (C.id [B]))) (C.tensor mA mB :))
      (C.comp (C.tensor dA dB) (C.tensor (C.id [A]) (C.tensor φ (C.id [B])) :) :) =
    Wm C mA dB (C.comp (C.tensor ψ (C.id [B])) (C.comp (C.tensor dA mB :) (C.tensor (C.id [A]) φ :))) := by
  have b1 : ∀ {K : List Obj} (Y : C.Hom [A, A, B, B, B] K),
      C.comp (C.tensor (C.id [A]) (C.tensor ψ (C.id [B]))) (C.comp (C.tensor (C.id [A, A, B]) dB) Y :) =
      C.comp (C.tensor (C.id [A, B, A]) dB)
        (C.comp (C.tensor (C.id [A]) (C.tensor (C.tensor ψ (C.id [B])) (C.id [B])) :) Y :) := by
    intro K Y
    rw [← C.comp_assoc, ← C.comp_assoc]
    congr 1
    have u1 : C.tensor (C.id [A, B, A]) dB = C.tensor (C.id [A]) (C.tensor (C.id [B, A]) dB) :=
      (congrArg (fun t => C.tensor t dB) (C.tensor_id [A] [B, A]).symm).trans
        (C.tensor_assoc (C.id [A]) (C.id [B, A]) dB)
    have u2 : C.tensor (C.id [A]) (C.tensor (C.tensor ψ (C.id [B])) (C.id [B])) =
        C.tensor (C.id [A]) (C.tensor ψ (C.id [B, B])) :=
      congrArg (C.tensor (C.id [A])) ((C.tensor_assoc ψ (C.id [B]) (C.id [B])).trans
        (congrArg (C.tensor ψ) (C.tensor_id [B] [B])))
    have u3 : C.tensor (C.id [A, A, B]) dB = C.tensor (C.id [A]) (C.tensor (C.id [A, B]) dB) :=
      (congrArg (fun t => C.tensor t dB) (C.tensor_id [A] [A, B]).symm).trans
        (C.tensor_assoc (C.id [A]) (C.id [A, B]) dB)
    rw [u1, u2, u3]
    conv_lhs => rw [C.tensor_comp, C.comp_id]; erw [ic1]
    conv_rhs => rw [C.tensor_comp, C.comp_id]; erw [ic2]
  have b2 : ∀ {K : List Obj} (Y : C.Hom [A, A, B, B] K),
      C.comp (C.tensor mA mB) (C.comp (C.tensor dA dB) Y :) =
      C.comp (C.tensor (C.tensor (C.id [A]) dA) (C.tensor (C.id [B]) dB))
        (C.comp (C.tensor (C.tensor mA (C.id [A])) (C.tensor mB (C.id [B])) :) Y :) := by
    intro K Y
    rw [← C.comp_assoc, ← C.comp_assoc, C.tensor_comp, C.tensor_comp, hA, hB]
  have b3 : C.tensor (C.tensor (C.id [A]) dA) (C.tensor (C.id [B]) dB) =
      C.comp (C.tensor (C.id [A, A, B]) dB) (C.tensor (C.tensor (C.id [A]) dA) (C.id [B, B, B]) :) := by
    have u : C.tensor (C.id [A, A, B]) dB = C.tensor (C.id [A, A]) (C.tensor (C.id [B]) dB) :=
      (congrArg (fun t => C.tensor t dB) (C.tensor_id [A, A] [B]).symm).trans
        (C.tensor_assoc (C.id [A, A]) (C.id [B]) dB)
    rw [u]
    exact (ic2 C _ _).symm
  have b4 : ∀ {K : List Obj} (Y : C.Hom [A, A, B, B] K),
      C.comp (C.tensor (C.tensor (C.id [A]) dA) (C.id [B, B, B]))
        (C.comp (C.tensor (C.tensor mA (C.id [A])) (C.tensor mB (C.id [B])) :) Y :) =
      C.comp (C.tensor (C.tensor (C.id [A]) dA) (C.tensor mB (C.id [B])))
        (C.comp (C.tensor (C.tensor mA (C.id [A])) (C.id [B, B]) :) Y :) := by
    intro K Y
    rw [← C.comp_assoc, ← C.comp_assoc, C.tensor_comp, C.tensor_comp, C.id_comp]
    erw [C.comp_id]
  have b5 : C.comp (C.tensor (C.tensor mA (C.id [A])) (C.id [B, B]))
      (C.tensor (C.id [A]) (C.tensor φ (C.id [B])) :) =
      C.comp (C.tensor (C.id [A, A]) (C.tensor φ (C.id [B]))) (C.tensor mA (C.id [B, A, B]) :) := by
    have u : C.tensor (C.tensor mA (C.id [A])) (C.id [B, B]) = C.tensor mA (C.id [A, B, B]) :=
      (C.tensor_assoc mA (C.id [A]) (C.id [B, B])).trans (congrArg (C.tensor mA) (C.tensor_id [A] [B, B]))
    rw [u, ic1]
    exact (ic2 C _ _).symm
  have b6 : C.tensor (C.id [A]) (C.tensor (C.tensor dA mB) (C.id [B])) =
      C.tensor (C.tensor (C.id [A]) dA) (C.tensor mB (C.id [B])) :=
    (congrArg (C.tensor (C.id [A])) (C.tensor_assoc dA mB (C.id [B]))).trans
      (C.tensor_assoc (C.id [A]) dA (C.tensor mB (C.id [B]))).symm
  have b7 : C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [A]) φ) (C.id [B])) =
      C.tensor (C.id [A, A]) (C.tensor φ (C.id [B])) :=
    (congrArg (C.tensor (C.id [A])) (C.tensor_assoc (C.id [A]) φ (C.id [B]))).trans <|
      (C.tensor_assoc (C.id [A]) (C.id [A]) (C.tensor φ (C.id [B]))).symm.trans
      (congrArg (fun t => C.tensor t (C.tensor φ (C.id [B]))) (C.tensor_id [A] [A]))
  unfold Wm
  conv_rhs => rw [tcr, tcr, tcl, tcl]
  simp only [C.comp_assoc]
  rw [b2, b3]
  simp only [C.comp_assoc]
  erw [b1, b4, b5, b6, b7]

theorem recover (eA : C.Hom [] [A]) (eB : C.Hom [B] [])
    (hu : C.comp (C.tensor eA (C.id [A])) mA = C.id [A])
    (hc : C.comp dB (C.tensor (C.id [B]) eB) = C.id [B]) (Z : C.Hom [B, A, B] [A, B, A]) :
    Z = C.comp (C.tensor eA (C.id [B, A, B])) (C.comp (Wm C mA dB Z) (C.tensor (C.id [A, B, A]) eB :)) := by
  have s1 : C.comp (C.tensor eA (C.id [B, A, B])) (C.tensor (C.id [A, B, A]) dB :) =
      C.tensor eA (C.tensor (C.id [B, A]) dB) := by
    have u1 : C.tensor (C.id [A, B, A]) dB = C.tensor (C.id [A]) (C.tensor (C.id [B, A]) dB) :=
      (congrArg (fun t => C.tensor t dB) (C.tensor_id [A] [B, A]).symm).trans
        (C.tensor_assoc (C.id [A]) (C.id [B, A]) dB)
    rw [u1, C.tensor_comp, C.comp_id, C.id_comp]
  have s2 : C.comp (C.tensor eA (C.tensor (C.id [B, A]) dB)) (C.tensor (C.id [A]) (C.tensor Z (C.id [B])) :) =
      C.tensor eA (C.comp (C.tensor (C.id [B, A]) dB) (C.tensor Z (C.id [B]) :) :) := by
    rw [C.tensor_comp, C.comp_id]
  have s3 : ∀ Y : C.Hom [B, A, B] [A, B, A, B],
      C.comp (C.tensor eA Y) (C.tensor mA (C.id [B, A, B]) :) = Y := by
    intro Y
    have v1 : C.tensor eA Y = C.comp (C.tensor (C.id []) Y) (C.tensor eA (C.id [A, B, A, B]) :) :=
      (ic2 C eA Y).symm
    have v2 : C.tensor eA (C.id [A, B, A, B]) = C.tensor (C.tensor eA (C.id [A])) (C.id [B, A, B]) :=
      (congrArg (C.tensor eA) (C.tensor_id [A] [B, A, B]).symm).trans
        (C.tensor_assoc eA (C.id [A]) (C.id [B, A, B])).symm
    rw [v1, C.tensor_empty_left, v2, C.comp_assoc, C.tensor_comp, hu, C.comp_id]
    erw [C.tensor_id, C.comp_id]
  have s4 : C.comp (C.comp (C.tensor (C.id [B, A]) dB) (C.tensor Z (C.id [B]) :) :)
      (C.tensor (C.id [A, B, A]) eB :) = Z := by
    have w1 : C.comp (C.tensor Z (C.id [B])) (C.tensor (C.id [A, B, A]) eB :) =
        C.comp (C.tensor (C.id [B, A, B]) eB) (C.tensor Z (C.id []) :) :=
      (ic1 C Z eB).trans (ic2 C Z eB).symm
    have w2 : C.tensor (C.id [B, A, B]) eB = C.tensor (C.id [B, A]) (C.tensor (C.id [B]) eB) :=
      (congrArg (fun t => C.tensor t eB) (C.tensor_id [B, A] [B]).symm).trans
        (C.tensor_assoc (C.id [B, A]) (C.id [B]) eB)
    have w3 : C.tensor Z (C.id []) = Z := C.tensor_empty_right Z
    rw [C.comp_assoc, w1, ← C.comp_assoc, w2, C.tensor_comp, C.comp_id, hc]
    erw [C.tensor_id, C.id_comp, w3]
  unfold Wm
  simp only [← C.comp_assoc]
  rw [s1, s2]
  exact ((congrArg (fun t => C.comp t (C.tensor (C.id [A, B, A]) eB :))
    (s3 (C.comp (C.tensor (C.id [B, A]) dB) (C.tensor Z (C.id [B]) :) :))).trans s4).symm

theorem FLiff (hA : C.comp mA dA = C.comp (C.tensor (C.id [A]) dA) (C.tensor mA (C.id [A]) :))
    (hB : C.comp mB dB = C.comp (C.tensor (C.id [B]) dB) (C.tensor mB (C.id [B]) :))
    (eA : C.Hom [] [A]) (eB : C.Hom [B] [])
    (hu : C.comp (C.tensor eA (C.id [A])) mA = C.id [A])
    (hc : C.comp dB (C.tensor (C.id [B]) eB) = C.id [B]) :
    (C.comp (C.tensor (C.id [A, B]) (C.comp (C.tensor dA dB) (C.tensor (C.id [A]) (C.tensor φ (C.id [B])) :)))
      (C.tensor (C.comp (C.tensor (C.id [A]) (C.tensor ψ (C.id [B]))) (C.tensor mA mB :)) (C.id [A, B]) :) =
    C.comp (C.comp (C.tensor (C.id [A]) (C.tensor ψ (C.id [B]))) (C.tensor mA mB :))
      (C.comp (C.tensor dA dB) (C.tensor (C.id [A]) (C.tensor φ (C.id [B])) :) :)) ↔
    (C.comp (C.tensor (C.id [B]) (C.tensor dA (C.id [B])))
      (C.comp (C.tensor ψ φ :) (C.tensor (C.id [A]) (C.tensor mB (C.id [A])) :)) =
     C.comp (C.tensor ψ (C.id [B])) (C.comp (C.tensor dA mB :) (C.tensor (C.id [A]) φ :))) := by
  rw [fl_lhs, fl_rhs C mA dA mB dB ψ φ hA hB]
  constructor
  · intro h
    rw [recover C mA dB eA eB hu hc (C.comp (C.tensor (C.id [B]) (C.tensor dA (C.id [B])))
      (C.comp (C.tensor ψ φ :) (C.tensor (C.id [A]) (C.tensor mB (C.id [A])) :))), h, ← recover C mA dB eA eB hu hc]
  · intro h
    rw [h]

end FL


theorem FLF {A B : Obj} (FA : FrobeniusObj C [A]) (FB : FrobeniusObj C [B])
    (ψ : C.Hom [B, A] [A, B]) (φ : C.Hom [A, B] [B, A]) :
    (C.comp (C.tensor (C.id [A, B]) (smashComul C FA.comon FB.comon φ))
      (C.tensor (smashMul C FA.mon FB.mon ψ) (C.id [A, B]) :) =
      C.comp (smashMul C FA.mon FB.mon ψ) (smashComul C FA.comon FB.comon φ)) ↔
    LeftFrobBeck C FA FB ψ φ :=
  FLiff C FA.mon.mul FA.comon.comul FB.mon.mul FB.comon.comul ψ φ FA.frob_left.symm FB.frob_left.symm
    FA.mon.unit FB.comon.counit FA.mon.unit_mul FB.comon.comul_counit

def comonOp {A : Obj} (M : MonoidObj C [A]) : ComonoidObj (opC C) [A] where
  comul := M.mul
  counit := M.unit
  comul_assoc := M.mul_assoc
  counit_comul := M.unit_mul
  comul_counit := M.mul_unit

def frobOp {A : Obj} (F : FrobeniusObj C [A]) : FrobeniusObj (opC C) [A] where
  mon := monOp C F.comon
  comon := comonOp C F.mon
  frob_left := F.frob_right
  frob_right := F.frob_left

theorem FRF {A B : Obj} (FA : FrobeniusObj C [A]) (FB : FrobeniusObj C [B])
    (ψ : C.Hom [B, A] [A, B]) (φ : C.Hom [A, B] [B, A]) :
    (C.comp (C.tensor (smashComul C FA.comon FB.comon φ) (C.id [A, B]))
      (C.tensor (C.id [A, B]) (smashMul C FA.mon FB.mon ψ) :) =
      C.comp (smashMul C FA.mon FB.mon ψ) (smashComul C FA.comon FB.comon φ)) ↔
    RightFrobBeck C FA FB ψ φ := by
  refine (FLF (opC C) (frobOp C FA) (frobOp C FB) φ ψ).trans ?_
  unfold LeftFrobBeck RightFrobBeck
  simp only [opC, frobOp, monOp, comonOp]
  rw [C.comp_assoc, C.comp_assoc]

theorem part2a : ∀ (Obj : Type) (C : StrictDiagramCat Obj) (A B : Obj)
       (FA : FrobeniusObj C [A]) (FB : FrobeniusObj C [B])
       (Dψ : AlgDistLaw C FA.mon FB.mon) (Dφ : CoalgDistLaw C FA.comon FB.comon),
      (∃ F : FrobeniusObj C [A, B],
        F.mon.mul = smashMul C FA.mon FB.mon Dψ.ψ ∧
        F.mon.unit = smashUnit C FA.mon FB.mon ∧
        F.comon.comul = smashComul C FA.comon FB.comon Dφ.φ ∧
        F.comon.counit = smashCounit C FA.comon FB.comon) ↔
      (LeftFrobBeck C FA FB Dψ.ψ Dφ.φ ∧ RightFrobBeck C FA FB Dψ.ψ Dφ.φ) := by
  intro Obj C A B FA FB Dψ Dφ
  constructor
  · rintro ⟨F, h1, _, h3, _⟩
    have hl := F.frob_left
    have hr := F.frob_right
    rw [h1, h3] at hl hr
    exact ⟨(FLF C FA FB _ _).mp hl, (FRF C FA FB _ _).mp hr⟩
  · rintro ⟨hl, hr⟩
    exact ⟨⟨smashMon C FA.mon FB.mon Dψ, smashComon C FA.comon FB.comon Dφ,
      (FLF C FA FB _ _).mpr hl, (FRF C FA FB _ _).mpr hr⟩, rfl, rfl, rfl, rfl⟩

theorem snakeA {A : Obj} (F : FrobeniusObj C [A]) :
    C.comp (C.tensor (C.id [A]) (C.comp F.mon.unit F.comon.comul))
      (C.tensor (C.comp F.mon.mul F.comon.counit) (C.id [A]) :) = C.id [A] := by
  have hf : C.comp (C.tensor (C.id [A]) F.comon.comul) (C.tensor F.mon.mul (C.id [A]) :) =
      C.comp F.mon.mul F.comon.comul := F.frob_left
  have hmu : C.comp (C.tensor (C.id [A]) F.mon.unit) F.mon.mul = C.id [A] := F.mon.mul_unit
  have hd : F.comon.comul = C.comp (C.tensor (C.id [A]) (C.comp F.mon.unit F.comon.comul))
      (C.tensor F.mon.mul (C.id [A]) :) := by
    have : C.tensor (C.id [A]) (C.comp F.mon.unit F.comon.comul) =
        C.comp (C.tensor (C.id [A]) F.mon.unit) (C.tensor (C.id [A]) F.comon.comul :) := by
      rw [C.tensor_comp, C.comp_id]
    rw [this, C.comp_assoc, hf, ← C.comp_assoc, hmu]
    exact (C.id_comp _).symm
  have hc : C.comp F.comon.comul (C.tensor F.comon.counit (C.id [A]) :) = C.id [A] := F.comon.counit_comul
  rw [hd, C.comp_assoc, ← tcr] at hc
  exact hc
theorem snakeX {A B : Obj} (F : FrobeniusObj C [A, B]) :
    C.comp (C.tensor (C.id [A, B]) (C.comp F.mon.unit F.comon.comul))
      (C.tensor (C.comp F.mon.mul F.comon.counit) (C.id [A, B]) :) = C.id [A, B] := by
  have hf : C.comp (C.tensor (C.id [A, B]) F.comon.comul) (C.tensor F.mon.mul (C.id [A, B]) :) =
      C.comp F.mon.mul F.comon.comul := F.frob_left
  have hmu : C.comp (C.tensor (C.id [A, B]) F.mon.unit) F.mon.mul = C.id [A, B] := F.mon.mul_unit
  have hd : F.comon.comul = C.comp (C.tensor (C.id [A, B]) (C.comp F.mon.unit F.comon.comul))
      (C.tensor F.mon.mul (C.id [A, B]) :) := by
    have : C.tensor (C.id [A, B]) (C.comp F.mon.unit F.comon.comul) =
        C.comp (C.tensor (C.id [A, B]) F.mon.unit) (C.tensor (C.id [A, B]) F.comon.comul :) := by
      rw [C.tensor_comp, C.comp_id]
    rw [this, C.comp_assoc, hf, ← C.comp_assoc, hmu]
    exact (C.id_comp _).symm
  have hc : C.comp F.comon.comul (C.tensor F.comon.counit (C.id [A, B]) :) = C.id [A, B] := F.comon.counit_comul
  rw [hd, C.comp_assoc, ← tcr] at hc
  exact hc


theorem vlem {A B : Obj} (F : FrobeniusObj C [A, B]) (v : C.Hom [] [A, B]) :
    v = C.comp (C.comp F.mon.unit F.comon.comul)
      (C.tensor (C.comp (C.tensor v (C.id [A, B])) (C.comp F.mon.mul F.comon.counit) :) (C.id [A, B]) :) := by
  have hs := snakeX C F
  have a1 : C.comp v (C.tensor (C.id [A, B]) (C.comp F.mon.unit F.comon.comul) :) =
      C.comp (C.comp F.mon.unit F.comon.comul) (C.tensor (C.tensor v (C.id [A, B])) (C.id [A, B]) :) := by
    have w : C.tensor v (C.id []) = v := C.tensor_empty_right v
    have w2 : C.tensor (C.id []) (C.comp F.mon.unit F.comon.comul) = C.comp F.mon.unit F.comon.comul :=
      C.tensor_empty_left _
    have t1 := ic1 C v (C.comp F.mon.unit F.comon.comul)
    have t2 := ic2 C v (C.comp F.mon.unit F.comon.comul)
    rw [w] at t1
    rw [w2] at t2
    rw [t1, ← t2]
    exact congrArg (C.comp (C.comp F.mon.unit F.comon.comul))
      ((congrArg (C.tensor v) (C.tensor_id [A, B] [A, B]).symm).trans
        (C.tensor_assoc v (C.id [A, B]) (C.id [A, B])).symm)
  conv_lhs => rw [← C.comp_id v, ← hs]
  rw [← C.comp_assoc, a1, C.comp_assoc, C.tensor_comp, C.comp_id]

theorem part2b : ∀ (Obj : Type) (C : StrictDiagramCat Obj) (A B : Obj)
       (FA : FrobeniusObj C [A]) (FB : FrobeniusObj C [B])
       (Dψ : AlgDistLaw C FA.mon FB.mon) (Dφ : CoalgDistLaw C FA.comon FB.comon),
      LeftFrobBeck C FA FB Dψ.ψ Dφ.φ →
      C.comp (C.tensor (C.id [A]) FB.mon.unit) Dφ.φ = C.tensor FB.mon.unit (C.id [A]) →
      Dφ.φ = frobMate C FA Dψ.ψ := by
  intro Obj C A B FA FB Dψ Dφ hL hη

  have hηA : C.comp (C.tensor (C.id [B]) FA.mon.unit) Dψ.ψ = C.tensor FA.mon.unit (C.id [B]) := Dψ.unit_right
  have hmBu : C.comp (C.tensor (C.id [B]) FB.mon.unit) FB.mon.mul = C.id [B] := FB.mon.mul_unit
  have hL' : C.comp (C.tensor (C.id [B]) (C.tensor FA.comon.comul (C.id [B])))
      (C.comp (C.tensor Dψ.ψ Dφ.φ :) (C.tensor (C.id [A]) (C.tensor FB.mon.mul (C.id [A])) :)) =
      C.comp (C.tensor Dψ.ψ (C.id [B])) (C.comp (C.tensor FA.comon.comul FB.mon.mul :) (C.tensor (C.id [A]) Dφ.φ :)) := hL
  have e1 : C.comp (C.tensor (C.id [B]) (C.tensor FA.mon.unit FB.mon.unit)) (C.comp (C.tensor (C.id [B]) (C.tensor FA.comon.comul (C.id [B])))
      (C.comp (C.tensor Dψ.ψ Dφ.φ :) (C.tensor (C.id [A]) (C.tensor FB.mon.mul (C.id [A])) :)) :) =
      C.comp (C.tensor (C.id [B]) (C.comp FA.mon.unit FA.comon.comul)) (C.tensor Dψ.ψ (C.id [A]) :) := by
    have f1 : C.comp (C.tensor (C.id [B]) (C.tensor FA.mon.unit FB.mon.unit)) (C.tensor (C.id [B]) (C.tensor FA.comon.comul (C.id [B])) :) =
        C.tensor (C.id [B]) (C.tensor (C.comp FA.mon.unit FA.comon.comul) FB.mon.unit) := by
      rw [C.tensor_comp, C.tensor_comp, C.comp_id, C.comp_id]
    have f2 : C.tensor (C.id [B]) (C.tensor (C.comp FA.mon.unit FA.comon.comul) FB.mon.unit) =
        C.comp (C.tensor (C.id [B]) (C.comp FA.mon.unit FA.comon.comul)) (C.tensor (C.id [B, A, A]) FB.mon.unit :) := by
      have w : C.tensor (C.tensor (C.id [B]) (C.comp FA.mon.unit FA.comon.comul)) (C.id []) = C.tensor (C.id [B]) (C.comp FA.mon.unit FA.comon.comul) :=
        C.tensor_empty_right (C.tensor (C.id [B]) (C.comp FA.mon.unit FA.comon.comul))
      have := (ic1 C (C.tensor (C.id [B]) (C.comp FA.mon.unit FA.comon.comul)) FB.mon.unit).symm
      rw [w] at this
      exact (C.tensor_assoc (C.id [B]) (C.comp FA.mon.unit FA.comon.comul) FB.mon.unit).symm.trans this
    have f3 : ∀ Y : C.Hom [A, B, B, A] [A, B, A],
        C.comp (C.tensor (C.id [B, A, A]) FB.mon.unit) (C.comp (C.tensor Dψ.ψ Dφ.φ :) Y :) =
        C.comp (C.tensor Dψ.ψ (C.tensor FB.mon.unit (C.id [A]))) Y := by
      intro Y
      have u : C.tensor (C.id [B, A, A]) FB.mon.unit = C.tensor (C.id [B, A]) (C.tensor (C.id [A]) FB.mon.unit) :=
        (congrArg (fun t => C.tensor t FB.mon.unit) (C.tensor_id [B, A] [A]).symm).trans
          (C.tensor_assoc (C.id [B, A]) (C.id [A]) FB.mon.unit)
      rw [u, ← C.comp_assoc, C.tensor_comp, C.id_comp, hη]
    have f4 : C.comp (C.tensor Dψ.ψ (C.tensor FB.mon.unit (C.id [A]))) (C.tensor (C.id [A]) (C.tensor FB.mon.mul (C.id [A])) :) =
        C.tensor Dψ.ψ (C.id [A]) := by
      have u1 : C.tensor Dψ.ψ (C.tensor FB.mon.unit (C.id [A])) =
          C.comp (C.tensor Dψ.ψ (C.id [A])) (C.tensor (C.id [A, B]) (C.tensor FB.mon.unit (C.id [A])) :) := (ic1 C _ _).symm
      have u2 : C.tensor (C.id [A, B]) (C.tensor FB.mon.unit (C.id [A])) =
          C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) FB.mon.unit) (C.id [A])) :=
        (congrArg (fun t => C.tensor t (C.tensor FB.mon.unit (C.id [A]))) (C.tensor_id [A] [B]).symm).trans <|
          (C.tensor_assoc (C.id [A]) (C.id [B]) (C.tensor FB.mon.unit (C.id [A]))).trans
          (congrArg (C.tensor (C.id [A])) (C.tensor_assoc (C.id [B]) FB.mon.unit (C.id [A])).symm)
      rw [u1, u2, C.comp_assoc, C.tensor_comp, C.tensor_comp, hmBu]
      simp only [C.comp_id]
      erw [C.tensor_id, C.tensor_id, C.comp_id]
    rw [← C.comp_assoc, f1, f2, C.comp_assoc, f3, f4]
  have e2 : C.comp (C.tensor (C.id [B]) (C.tensor FA.mon.unit FB.mon.unit)) (C.comp (C.tensor Dψ.ψ (C.id [B]))
      (C.comp (C.tensor FA.comon.comul FB.mon.mul :) (C.tensor (C.id [A]) Dφ.φ :)) :) =
      C.comp (C.tensor (C.comp FA.mon.unit FA.comon.comul) (C.id [B])) (C.tensor (C.id [A]) Dφ.φ :) := by
    have g1 : C.tensor (C.id [B]) (C.tensor FA.mon.unit FB.mon.unit) = C.tensor (C.tensor (C.id [B]) FA.mon.unit) FB.mon.unit :=
      (C.tensor_assoc (C.id [B]) FA.mon.unit FB.mon.unit).symm
    have g3 : C.tensor (C.tensor FA.mon.unit (C.id [B])) FB.mon.unit = C.tensor FA.mon.unit (C.tensor (C.id [B]) FB.mon.unit) :=
      C.tensor_assoc FA.mon.unit (C.id [B]) FB.mon.unit
    rw [g1, ← C.comp_assoc, C.tensor_comp, hηA, C.comp_id, g3, ← C.comp_assoc, C.tensor_comp, hmBu]
  have key : C.comp (C.tensor (C.id [B]) (C.comp FA.mon.unit FA.comon.comul)) (C.tensor Dψ.ψ (C.id [A]) :) =
      C.comp (C.tensor (C.comp FA.mon.unit FA.comon.comul) (C.id [B])) (C.tensor (C.id [A]) Dφ.φ :) :=
    e1.symm.trans ((congrArg (fun t => C.comp (C.tensor (C.id [B]) (C.tensor FA.mon.unit FB.mon.unit)) t) hL').trans e2)
  have hs := snakeA C FA
  have h1 : C.comp (C.tensor (C.tensor (C.comp FA.mon.mul FA.comon.counit) (C.id [A])) (C.id [B])) Dφ.φ =
      C.comp (C.tensor (C.id [A, A]) Dφ.φ) (C.tensor (C.comp FA.mon.mul FA.comon.counit) (C.id [B, A]) :) := by
    have v1 : C.tensor (C.tensor (C.comp FA.mon.mul FA.comon.counit) (C.id [A])) (C.id [B]) = C.tensor (C.comp FA.mon.mul FA.comon.counit) (C.id [A, B]) :=
      (C.tensor_assoc (C.comp FA.mon.mul FA.comon.counit) (C.id [A]) (C.id [B])).trans
        (congrArg (C.tensor (C.comp FA.mon.mul FA.comon.counit)) (C.tensor_id [A] [B]))
    have v2 : Dφ.φ = C.tensor (C.id []) Dφ.φ := (C.tensor_empty_left Dφ.φ).symm
    rw [v1]
    conv_lhs => rw [v2]
    rw [ic1]
    exact (ic2 C _ _).symm
  have h2 : C.comp (C.tensor (C.tensor (C.id [A]) (C.comp FA.mon.unit FA.comon.comul)) (C.id [B])) (C.tensor (C.id [A, A]) Dφ.φ :) =
      C.comp (C.tensor (C.id [A, B]) (C.comp FA.mon.unit FA.comon.comul)) (C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.id [A])) :) := by
    have v1 : C.tensor (C.tensor (C.id [A]) (C.comp FA.mon.unit FA.comon.comul)) (C.id [B]) =
        C.tensor (C.id [A]) (C.tensor (C.comp FA.mon.unit FA.comon.comul) (C.id [B])) :=
      C.tensor_assoc (C.id [A]) (C.comp FA.mon.unit FA.comon.comul) (C.id [B])
    have v2 : C.tensor (C.id [A, A]) Dφ.φ = C.tensor (C.id [A]) (C.tensor (C.id [A]) Dφ.φ) :=
      (congrArg (fun t => C.tensor t Dφ.φ) (C.tensor_id [A] [A]).symm).trans
        (C.tensor_assoc (C.id [A]) (C.id [A]) Dφ.φ)
    have v3 : C.tensor (C.id [A, B]) (C.comp FA.mon.unit FA.comon.comul) = C.tensor (C.id [A]) (C.tensor (C.id [B]) (C.comp FA.mon.unit FA.comon.comul)) :=
      (congrArg (fun t => C.tensor t (C.comp FA.mon.unit FA.comon.comul)) (C.tensor_id [A] [B]).symm).trans
        (C.tensor_assoc (C.id [A]) (C.id [B]) (C.comp FA.mon.unit FA.comon.comul))
    rw [v1, v2, v3, C.tensor_comp, C.comp_id, ← key, tcl]
  have h0 : Dφ.φ = C.comp (C.tensor (C.tensor (C.id [A]) (C.comp FA.mon.unit FA.comon.comul)) (C.id [B]))
      (C.comp (C.tensor (C.tensor (C.comp FA.mon.mul FA.comon.counit) (C.id [A])) (C.id [B])) Dφ.φ :) := by
    rw [← C.comp_assoc, ← tcr, hs]
    erw [C.tensor_id, C.id_comp]
  rw [h0, h1, ← C.comp_assoc, h2]
  unfold frobMate
  simp only [C.comp_assoc]
end X155w8

namespace X155w8M

theorem f3Add_eq (a b : Fin 3) : f3Add a b = a + b := rfl
theorem f3Mul_eq (a b : Fin 3) : f3Mul a b = a * b := rfl

theorem f3Sum_eq : ∀ {n : Nat} (f : Fin n → Fin 3), f3Sum f = ∑ i, f i
  | 0, f => by simp [f3Sum]
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, f3Sum, f3Add_eq, f3Sum_eq]
    rfl

theorem listDim_append : ∀ L1 L2 : List Nat, listDim (L1 ++ L2) = listDim L1 * listDim L2
  | [], L2 => by simp [listDim]
  | n :: ns, L2 => by
    simp only [List.cons_append, listDim, listDim_append ns L2, Nat.mul_assoc]

theorem split_val : ∀ (L1 L2 : List Nat) (i : Fin (listDim (L1 ++ L2))),
    (splitListDim L1 L2 i).1.val = i.val / listDim L2 ∧ (splitListDim L1 L2 i).2.val = i.val % listDim L2
  | [], L2, i => by
    have := i.isLt
    simp only [List.nil_append] at this
    simp [splitListDim, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
  | n :: ns, L2, i => by
    have hd : listDim (ns ++ L2) ≠ 0 := by
      intro h0
      have := i.isLt
      simp only [List.cons_append, listDim, h0, Nat.mul_zero] at this
      omega
    have ih := split_val ns L2
    simp only [splitListDim, finSplit, hd, dite_false]
    rw [(ih _).1, (ih _).2]
    show i.val / listDim (ns ++ L2) * listDim ns + (i.val % listDim (ns ++ L2)) / listDim L2 = i.val / listDim L2 ∧
      (i.val % listDim (ns ++ L2)) % listDim L2 = i.val % listDim L2
    generalize (i : Nat) = k
    rw [listDim_append] at hd ⊢
    have hpos : 0 < listDim L2 := Nat.pos_of_ne_zero (fun h => hd (by rw [h, Nat.mul_zero]))
    constructor
    · rw [Nat.mul_comm (listDim ns) (listDim L2)]
      conv_rhs => rw [← Nat.div_add_mod k (listDim L2 * listDim ns)]
      rw [show listDim L2 * listDim ns * (k / (listDim L2 * listDim ns)) =
        listDim L2 * (k / (listDim L2 * listDim ns) * listDim ns) by ring, Nat.mul_add_div hpos]
    · rw [Nat.mod_mul_left_mod]

theorem split_eq (L1 L2 : List Nat) (i : Fin (listDim (L1 ++ L2))) :
    splitListDim L1 L2 i = ((finCongr (listDim_append L1 L2)).trans finProdFinEquiv.symm) i := by
  have h := split_val L1 L2 i
  ext
  · rw [h.1]; simp [Fin.divNat]
  · rw [h.2]; simp [Fin.modNat]

theorem sum_split (L1 L2 : List Nat) (F : Fin (listDim L1) × Fin (listDim L2) → Fin 3) :
    ∑ j : Fin (listDim (L1 ++ L2)), F (splitListDim L1 L2 j) = ∑ p, F p := by
  simp only [split_eq]
  exact Equiv.sum_comp _ F

theorem split_inj (L1 L2 : List Nat) {i j : Fin (listDim (L1 ++ L2))}
    (h : splitListDim L1 L2 i = splitListDim L1 L2 j) : i = j := by
  rw [split_eq, split_eq] at h
  exact Equiv.injective _ h

theorem comp_eq {L M N : List Nat} (f : Fin (listDim L) → Fin (listDim M) → Fin 3)
    (g : Fin (listDim M) → Fin (listDim N) → Fin 3) :
    matF3Comp f g = fun i k => ∑ j, f i j * g j k := by
  funext i k
  simp only [matF3Comp, f3Sum_eq, f3Mul_eq]

theorem heq2 {a a' b b' : Nat} (ha : a = a') (hb : b = b') (F : Fin a → Fin b → Fin 3)
    (G : Fin a' → Fin b' → Fin 3) (h : ∀ i j, F i j = G (Fin.cast ha i) (Fin.cast hb j)) : HEq F G := by
  subst ha; subst hb
  exact heq_of_eq (funext fun i => funext fun j => by simpa using h i j)

theorem split3 (L1 L2 L3 : List Nat) (i : Fin (listDim (L1 ++ L2 ++ L3)))
    (h : listDim (L1 ++ L2 ++ L3) = listDim (L1 ++ (L2 ++ L3))) :
    (splitListDim L1 L2 (splitListDim (L1 ++ L2) L3 i).1).1 = (splitListDim L1 (L2 ++ L3) (Fin.cast h i)).1 ∧
    (splitListDim L1 L2 (splitListDim (L1 ++ L2) L3 i).1).2 =
      (splitListDim L2 L3 (splitListDim L1 (L2 ++ L3) (Fin.cast h i)).2).1 ∧
    (splitListDim (L1 ++ L2) L3 i).2 = (splitListDim L2 L3 (splitListDim L1 (L2 ++ L3) (Fin.cast h i)).2).2 := by
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · rw [(split_val _ _ _).1, (split_val _ _ _).1, (split_val _ _ _).1, Fin.val_cast, listDim_append L2 L3,
      Nat.div_div_eq_div_mul, Nat.mul_comm]
  · rw [(split_val _ _ _).2, (split_val _ _ _).1, (split_val _ _ _).1, (split_val _ _ _).2, Fin.val_cast,
      listDim_append L2 L3, Nat.mul_comm (listDim L2), Nat.mod_mul_right_div_self]
  · rw [(split_val _ _ _).2, (split_val _ _ _).2, (split_val _ _ _).2, Fin.val_cast, listDim_append L2 L3,
      Nat.mod_mul_left_mod]

abbrev MatCat : StrictDiagramCat Nat where
  Hom L M := Fin (listDim L) → Fin (listDim M) → Fin 3
  id L := matF3Id L
  comp f g := matF3Comp f g
  tensor f g := matF3Tensor f g
  id_comp f := by
    rw [comp_eq]; funext i k
    simp [matF3Id]
  comp_id f := by
    rw [comp_eq]; funext i k
    simp [matF3Id]
  comp_assoc f g h := by
    simp only [comp_eq]; funext i k
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  tensor_id L1 L2 := by
    funext i j
    simp only [matF3Tensor, matF3Id, f3Mul_eq]
    by_cases hij : i = j
    · subst hij; simp
    · have : splitListDim L1 L2 i ≠ splitListDim L1 L2 j := fun h => hij (split_inj L1 L2 h)
      rw [if_neg hij]
      by_cases h1 : (splitListDim L1 L2 i).1 = (splitListDim L1 L2 j).1
      · have h2 : (splitListDim L1 L2 i).2 ≠ (splitListDim L1 L2 j).2 := fun h2 => this (Prod.ext h1 h2)
        simp [h2]
      · simp [h1]
  tensor_comp f1 g1 f2 g2 := by
    simp only [comp_eq]; funext i k
    simp only [matF3Tensor, f3Mul_eq]
    rw [sum_split _ _ (fun p => f1 (splitListDim _ _ i).1 p.1 * f2 (splitListDim _ _ i).2 p.2 *
      (g1 p.1 (splitListDim _ _ k).1 * g2 p.2 (splitListDim _ _ k).2)), Fintype.sum_prod_type,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    exact mul_mul_mul_comm _ _ _ _
  tensor_assoc f g h := by
    apply eq_of_heq
    simp only [eqRec_heq_iff]
    refine heq2 (congrArg listDim (List.append_assoc _ _ _)) (congrArg listDim (List.append_assoc _ _ _)) _ _ ?_
    intro i j
    obtain ⟨a1, a2, a3⟩ := split3 _ _ _ i (congrArg listDim (List.append_assoc _ _ _))
    obtain ⟨b1, b2, b3⟩ := split3 _ _ _ j (congrArg listDim (List.append_assoc _ _ _))
    simp only [matF3Tensor, f3Mul_eq]
    rw [a1, a2, a3, b1, b2, b3, mul_assoc]
  tensor_empty_left f := by
    funext i j
    simp [matF3Tensor, splitListDim, matF3Id, f3Mul_eq]
  tensor_empty_right f := by
    apply eq_of_heq
    simp only [eqRec_heq_iff]
    refine heq2 (congrArg listDim (List.append_nil _)) (congrArg listDim (List.append_nil _)) _ _ ?_
    intro i j
    have e1 : ∀ {L : List Nat} (i : Fin (listDim (L ++ []))) (h : listDim (L ++ []) = listDim L),
        (splitListDim L [] i).1 = Fin.cast h i ∧ (splitListDim L [] i).2 = ⟨0, by decide⟩ := by
      intro L i h
      refine ⟨Fin.ext ?_, Fin.ext ?_⟩
      · rw [(split_val _ _ _).1]; simp [listDim]
      · rw [(split_val _ _ _).2]; simp [listDim, Nat.mod_one]
    simp only [matF3Tensor, f3Mul_eq]
    rw [(e1 i (congrArg listDim (List.append_nil _))).1, (e1 i (congrArg listDim (List.append_nil _))).2,
      (e1 j (congrArg listDim (List.append_nil _))).1, (e1 j (congrArg listDim (List.append_nil _))).2]
    simp [matF3Id]

end X155w8M

namespace X155w8M

theorem hx {L M : List Nat} {f g : Fin (listDim L) → Fin (listDim M) → Fin 3} (h : ∀ i j, f i j = g i j) : f = g :=
  funext fun i => funext (h i)

def tbl (l : List (List Nat)) (n m : Nat) : Fin n → Fin m → Fin 3 :=
  fun i j => ⟨((l.getD i.val []).getD j.val 0) % 3, Nat.mod_lt _ (by decide)⟩

def mulN : MatCat.Hom [2, 2] [2] := tbl [[1, 0], [0, 1], [0, 1], [0, 0]] 4 2
def mulG : MatCat.Hom [2, 2] [2] := tbl [[1, 0], [0, 1], [0, 1], [1, 0]] 4 2
def unit1 : MatCat.Hom [] [2] := tbl [[1, 0]] 1 2
def counN : MatCat.Hom [2] [] := tbl [[0], [1]] 2 1
def counG : MatCat.Hom [2] [] := tbl [[1], [0]] 2 1
def comN : MatCat.Hom [2] [2, 2] := tbl [[0, 1, 1, 0], [0, 0, 0, 1]] 2 4
def comG : MatCat.Hom [2] [2, 2] := tbl [[1, 0, 0, 1], [0, 1, 1, 0]] 2 4
def psi3 : MatCat.Hom [2, 2] [2, 2] := tbl [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 2]] 4 4
def phi3 : MatCat.Hom [2, 2] [2, 2] := tbl [[1, 0, 0, 0], [0, 0, 2, 0], [0, 1, 0, 0], [0, 0, 0, 1]] 4 4
def psi4 : MatCat.Hom [2, 2] [2, 2] := tbl [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 0]] 4 4

def MN : MonoidObj MatCat [2] where
  mul := mulN
  unit := unit1
  mul_assoc := hx (by decide +kernel)
  unit_mul := hx (by decide +kernel)
  mul_unit := hx (by decide +kernel)

def KN : ComonoidObj MatCat [2] where
  comul := comN
  counit := counN
  comul_assoc := hx (by decide +kernel)
  counit_comul := hx (by decide +kernel)
  comul_counit := hx (by decide +kernel)

def FN : FrobeniusObj MatCat [2] where
  mon := MN
  comon := KN
  frob_left := hx (by decide +kernel)
  frob_right := hx (by decide +kernel)

def MG : MonoidObj MatCat [2] where
  mul := mulG
  unit := unit1
  mul_assoc := hx (by decide +kernel)
  unit_mul := hx (by decide +kernel)
  mul_unit := hx (by decide +kernel)

def KG : ComonoidObj MatCat [2] where
  comul := comG
  counit := counG
  comul_assoc := hx (by decide +kernel)
  counit_comul := hx (by decide +kernel)
  comul_counit := hx (by decide +kernel)

def FG : FrobeniusObj MatCat [2] where
  mon := MG
  comon := KG
  frob_left := hx (by decide +kernel)
  frob_right := hx (by decide +kernel)

def D3 : AlgDistLaw MatCat FN.mon FG.mon where
  ψ := psi3
  unit_left := hx (by decide +kernel)
  unit_right := hx (by decide +kernel)
  mul_right := hx (by decide +kernel)
  mul_left := hx (by decide +kernel)

def E3 : CoalgDistLaw MatCat FN.comon FG.comon where
  φ := phi3
  counit_left := hx (by decide +kernel)
  counit_right := hx (by decide +kernel)
  comul_left := hx (by decide +kernel)
  comul_right := hx (by decide +kernel)

def D4 : AlgDistLaw MatCat FN.mon FN.mon where
  ψ := psi4
  unit_left := hx (by decide +kernel)
  unit_right := hx (by decide +kernel)
  mul_right := hx (by decide +kernel)
  mul_left := hx (by decide +kernel)

theorem lfb3 : LeftFrobBeck MatCat FN FG psi3 phi3 := hx (by decide +kernel)
theorem rfb3 : RightFrobBeck MatCat FN FG psi3 phi3 := hx (by decide +kernel)


def epsOf (c0 c1 c2 c3 : Fin 3) : MatCat.Hom [2, 2] [] :=
  fun i _ => if i.val = 0 then c0 else if i.val = 1 then c1 else if i.val = 2 then c2 else c3

def vv (a b : Fin 3) : MatCat.Hom [] [2, 2] :=
  fun _ k => if a = 0 ∧ b = 0 then (if k.val = 1 then 1 else 0)
    else (if k.val = 1 then b else if k.val = 3 then -a else 0)

theorem key4 : ∀ c0 c1 c2 c3 : Fin 3,
    (∀ x y, MatCat.comp (MatCat.tensor (vv c1 c3) (MatCat.id [2, 2]))
      (MatCat.comp (smashMul MatCat MN MN psi4) (epsOf c0 c1 c2 c3)) x y = 0) ∧
    ¬ (∀ k, vv c1 c3 ⟨0, by decide⟩ k = 0) := by
  decide +kernel

theorem eps_eta (ε : MatCat.Hom [2, 2] []) :
    ε = epsOf (ε ⟨0, by decide⟩ ⟨0, by decide⟩) (ε ⟨1, by decide⟩ ⟨0, by decide⟩)
      (ε ⟨2, by decide⟩ ⟨0, by decide⟩) (ε ⟨3, by decide⟩ ⟨0, by decide⟩) := by
  funext i j
  have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; change j.val < 1 at this; change j.val = 0; omega)
  subst hj
  rcases i with ⟨_ | _ | _ | _ | n, hi⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · exfalso
    change n + 4 < 4 at hi
    omega

theorem zero_comp_tensor (γ : MatCat.Hom [] [2, 2, 2, 2]) :
    MatCat.comp γ (MatCat.tensor (fun _ _ => (0 : Fin 3) : MatCat.Hom [2, 2] []) (MatCat.id [2, 2]) :) =
      fun _ _ => 0 := by
  show matF3Comp _ _ = _
  rw [comp_eq]
  funext i k
  simp [matF3Tensor, f3Mul_eq]

theorem part34 : ∃ (C : StrictDiagramCat Nat)
       (eHom : ∀ L M : List Nat, C.Hom L M ≃ (Fin (listDim L) → Fin (listDim M) → Fin 3)),
      (∀ L : List Nat, eHom L L (C.id L) = matF3Id L) ∧
      (∀ (L M N : List Nat) (f : C.Hom L M) (g : C.Hom M N),
        eHom L N (C.comp f g) = matF3Comp (eHom L M f) (eHom M N g)) ∧
      (∀ (L1 M1 L2 M2 : List Nat) (f : C.Hom L1 M1) (g : C.Hom L2 M2),
        eHom (L1 ++ L2) (M1 ++ M2) (C.tensor f g) = matF3Tensor (eHom L1 M1 f) (eHom L2 M2 g)) ∧
      (∃ (FA : FrobeniusObj C [2]) (FB : FrobeniusObj C [2])
         (Dψ : AlgDistLaw C FA.mon FB.mon) (Dφ : CoalgDistLaw C FA.comon FB.comon)
         (F : FrobeniusObj C [2, 2]),
        F.mon.mul = smashMul C FA.mon FB.mon Dψ.ψ ∧
        F.mon.unit = smashUnit C FA.mon FB.mon ∧
        F.comon.comul = smashComul C FA.comon FB.comon Dφ.φ ∧
        F.comon.counit = smashCounit C FA.comon FB.comon ∧
        Dφ.φ = frobMate C FA Dψ.ψ ∧
        C.comp Dψ.ψ Dφ.φ ≠ C.id [2, 2] ∧
        IsCommMatF3 (eHom [2, 2] [2] FA.mon.mul) ∧
        IsCommMatF3 (eHom [2, 2] [2] FB.mon.mul) ∧
        ¬ IsComm2WireMatF3 (eHom [2, 2, 2, 2] [2, 2] F.mon.mul)) ∧
      (∃ (FA : FrobeniusObj C [2]) (FB : FrobeniusObj C [2])
         (Dψ : AlgDistLaw C FA.mon FB.mon) (Mψ : MonoidObj C [2, 2]),
        Mψ.mul = smashMul C FA.mon FB.mon Dψ.ψ ∧
        Mψ.unit = smashUnit C FA.mon FB.mon ∧
        IsCommMatF3 (eHom [2, 2] [2] FA.mon.mul) ∧
        IsCommMatF3 (eHom [2, 2] [2] FB.mon.mul) ∧
        (∀ F : FrobeniusObj C [2, 2], F.mon ≠ Mψ)) := by
  refine ⟨MatCat, fun L M => Equiv.refl _, fun L => rfl, fun L M N f g => rfl, fun L1 M1 L2 M2 f g => rfl, ?_, ?_⟩
  · refine ⟨FN, FG, D3, E3, ⟨X155w8.smashMon MatCat MN MG D3, X155w8.smashComon MatCat KN KG E3,
      (X155w8.FLF MatCat FN FG psi3 phi3).mpr lfb3, (X155w8.FRF MatCat FN FG psi3 phi3).mpr rfb3⟩,
      rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact hx (by decide +kernel)
    · intro h
      have := congrFun (congrFun h ⟨2, by decide⟩) ⟨2, by decide⟩
      revert this
      decide +kernel
    · unfold IsCommMatF3
      exact hx (by decide +kernel)
    · unfold IsCommMatF3
      exact hx (by decide +kernel)
    · unfold IsComm2WireMatF3
      intro h
      have := congrFun (congrFun h ⟨6, by decide⟩) ⟨3, by decide⟩
      revert this
      decide +kernel
  · refine ⟨FN, FN, D4, X155w8.smashMon MatCat MN MN D4, rfl, rfl, ?_, ?_, ?_⟩
    · unfold IsCommMatF3
      exact hx (by decide +kernel)
    · unfold IsCommMatF3
      exact hx (by decide +kernel)
    · intro F hF
      have hmul : F.mon.mul = smashMul MatCat MN MN psi4 := by rw [hF]; rfl
      have he := eps_eta F.comon.counit
      generalize F.comon.counit ⟨0, by decide⟩ ⟨0, by decide⟩ = c0 at he
      generalize F.comon.counit ⟨1, by decide⟩ ⟨0, by decide⟩ = c1 at he
      generalize F.comon.counit ⟨2, by decide⟩ ⟨0, by decide⟩ = c2 at he
      generalize F.comon.counit ⟨3, by decide⟩ ⟨0, by decide⟩ = c3 at he
      obtain ⟨hz, hnz⟩ := key4 c0 c1 c2 c3
      have hv := X155w8.vlem MatCat F (vv c1 c3)
      rw [hmul, he] at hv
      erw [hx hz] at hv
      apply hnz
      intro k
      have := congrFun (congrFun hv ⟨0, by decide⟩) k
      rw [this]
      exact congrFun (congrFun (zero_comp_tensor (MatCat.comp F.mon.unit F.comon.comul)) _) k

end X155w8M

theorem OMA.solution : type_of% @OMA.S_mo_251088.main :=
  ⟨X155w8.part1a, X155w8.part1b, X155w8.part2a, X155w8.part2b, X155w8M.part34⟩
