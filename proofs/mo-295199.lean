import OMAStatements.S_mo_295199
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

open OMA.S_mo_295199

namespace OMA.P_mo_295199

def matrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, b; -star b, star a]

lemma row_sum (a b : ℂ) :
    a * star a + b * star b = ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj, Complex.ofReal_add]

def toSU (z : S3) : SU 2 := by
  let A := matrix z.val.1 z.val.2
  have hz : Complex.normSq z.val.1 + Complex.normSq z.val.2 = 1 := z.property
  have hd : A.det = 1 := by
    change (matrix z.val.1 z.val.2).det = 1
    rw [matrix, Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add, row_sum, hz]
    exact Complex.ofReal_one
  have hs : star A = A.adjugate := by
    change star (matrix z.val.1 z.val.2) = (matrix z.val.1 z.val.2).adjugate
    rw [matrix, Matrix.adjugate_fin_two_of, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  refine ⟨A, Matrix.mem_unitaryGroup_iff.mpr ?_, hd⟩
  rw [hs, Matrix.mul_adjugate, hd, one_smul]

def toSphere (A : SU 2) : S3 := by
  refine ⟨(A.val 0 0, A.val 0 1), ?_⟩
  have hu := Matrix.mem_unitaryGroup_iff.mp A.property.1
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hu
  change Complex.normSq (A.val 0 0) + Complex.normSq (A.val 0 1) = 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.one_apply_eq, row_sum] at h
  simpa using congrArg Complex.re h

lemma recover (A : SU 2) : toSU (toSphere A) = A := by
  have hu := Matrix.mem_unitaryGroup_iff.mp A.property.1
  have hd : A.val.det = 1 := A.property.2
  have ha : A.val.adjugate * A.val = 1 := by
    rw [Matrix.adjugate_mul, hd, one_smul]
  have hs : star A.val = A.val.adjugate := by
    calc
      star A.val = (A.val.adjugate * A.val) * star A.val := by rw [ha, one_mul]
      _ = A.val.adjugate := by rw [mul_assoc, hu, mul_one]
  rw [Matrix.star_eq_conjTranspose, Matrix.adjugate_fin_two] at hs
  have h₁ : star (A.val 0 0) = A.val 1 1 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hs
  have h₂ : star (A.val 0 1) = -A.val 1 0 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hs
  apply Subtype.ext
  change matrix (A.val 0 0) (A.val 0 1) = A.val
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · change -star (A.val 0 1) = A.val 1 0
    rw [h₂, neg_neg]
  · exact h₁

end OMA.P_mo_295199

open OMA.P_mo_295199

theorem OMA.solution : type_of% @OMA.S_mo_295199.main := by
  constructor
  · constructor
    intro A B
    apply Subtype.ext
    ext i j
    have ha : A.val 0 0 = 1 := (Matrix.det_fin_one A.val).symm.trans A.property.2
    have hb : B.val 0 0 = 1 := (Matrix.det_fin_one B.val).symm.trans B.property.2
    fin_cases i <;> fin_cases j
    exact ha.trans hb.symm
  · exact ⟨⟨toSU, toSphere, fun z => Subtype.ext (Prod.eta _), recover⟩⟩
