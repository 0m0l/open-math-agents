import OMAReductions.R_mo_108852_R1
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin

-- Credit: @KOTATOYADA
open OMA.S_mo_108852 Polynomial

namespace MinorAction
noncomputable section
variable {R : Type} [CommRing R] {n : ℕ} (k : ℕ)

def minor (A : Matrix (Fin n) (Fin n) R) : Matrix (Subsets n k) (Subsets n k) R :=
  Matrix.of fun S T => (Matrix.of fun i j : Fin k =>
    A (S.val.orderIsoOfFin S.property i).val (T.val.orderIsoOfFin T.property j).val).det

lemma exterior (A : Matrix (Fin n) (Fin n) R) :
    minor k A = LinearMap.toMatrix ((Pi.basisFun R (Fin n)).exteriorPower k)
      ((Pi.basisFun R (Fin n)).exteriorPower k) (exteriorPower.map k A.toLin') := by
  classical
  ext S T
  erw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family]
  unfold exteriorPower.ιMulti_family
  erw [exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  unfold minor
  rw [Matrix.of_apply]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, Function.comp_apply,
    Module.Basis.coord_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply,
    Matrix.mulVec_single_one]
  rfl

lemma mult (A B : Matrix (Fin n) (Fin n) R) :
    minor k (A * B) = minor k A * minor k B := by
  classical
  rw [exterior, exterior, exterior, Matrix.toLin'_mul, exteriorPower.map_comp,
    LinearMap.toMatrix_comp _ ((Pi.basisFun R (Fin n)).exteriorPower k) _]
  have hi : Set.powersetCard.instFintypeElemFinset (Fin n) k =
      inferInstanceAs (Fintype (Subsets n k)) := Subsingleton.elim _ _
  erw [hi]
  all_goals rfl

lemma identity : minor k (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  rw [exterior, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]
  all_goals rfl

lemma constant (A : Matrix (Fin n) (Fin n) R) :
    minor k (A.map C) = (minor k A).map C := by
  ext S T
  simp only [minor, Matrix.map_apply, Matrix.of_apply, RingHom.map_det]
  rfl

def pencil (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R[X] :=
  1 + (X : R[X]) • A.map C

lemma linear (A : Matrix (Fin n) (Fin n) R) (S T : Subsets n k) :
    (minor k (pencil A) S T).coeff 1 = additiveCompound k A S T := by
  simp only [minor, pencil, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, additiveCompound]
  all_goals rfl

end
end MinorAction

open MinorAction

theorem OMA.solution : OMA.R_mo_108852_R1.H1 := by
  classical
  intro R _ n k A B P h
  let U : (Matrix (Subsets n k) (Subsets n k) R)ˣ :=
    ⟨minor k P.val, minor k P.inv,
      by rw [← mult, P.val_inv, identity],
      by rw [← mult, P.inv_val, identity]⟩
  refine ⟨U, ?_⟩
  have hc := congrArg (fun D : Matrix (Fin n) (Fin n) R => D.map C) h
  simp only [Matrix.map_mul] at hc
  have hp : pencil A * P.val.map C = P.val.map C * pencil B := by
    unfold pencil
    rw [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hc]
  have hm := congrArg (minor k) hp
  rw [mult, mult, constant] at hm
  ext S T
  have he := congrArg (fun D => (D S T).coeff 1) hm
  simp only [Matrix.mul_apply, finsetSum_coeff, Matrix.map_apply, coeff_mul_C, coeff_C_mul,
    linear] at he
  exact he




