import OMAStatements.S_mo_69591
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic

open Matrix OMA.S_mo_69591

namespace Cayley69591

abbrev M := Matrix (Fin 3) (Fin 3) ℝ
abbrev V := Fin 3 → ℝ
abbrev G := Matrix.specialOrthogonalGroup (Fin 3) ℝ
abbrev U := { A : G // A ∉ branchCut }

lemma orth (A : G) : A.valᵀ * A.val = 1 := by
  rw [← mem_orthogonalGroup_iff']
  exact (mem_specialOrthogonalGroup_iff.mp A.property).1

lemma cut (A : G) : A ∈ branchCut ↔ (1 + A.val).det = 0 := by
  have hd : A.val.det = 1 := (mem_specialOrthogonalGroup_iff.mp A.property).2
  have ha : A.val.adjugate = A.valᵀ := by
    calc
      _ = (A.valᵀ * A.val) * A.val.adjugate := by rw [orth, one_mul]
      _ = _ := by rw [Matrix.mul_assoc, mul_adjugate, hd, one_smul, mul_one]
  have h (B : M) : (1 + B).det = 1 + B.trace + B.adjugate.trace + B.det := by
    simp [det_fin_three, trace_fin_three, adjugate_fin_three]
    ring
  change A.val.trace = -1 ↔ _
  rw [h, ha, trace_transpose, hd]
  constructor <;> intro he <;> linarith

lemma eigen (A : G) : A ∈ branchCut ↔ ∃ v : V, v ≠ 0 ∧ A.val *ᵥ v = -v := by
  rw [cut, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [add_mulVec, one_mulVec, add_eq_zero_iff_neg_eq]
  exact exists_congr fun v => and_congr_right fun _ => eq_comm

noncomputable def F (X : M) : M := (1 - X) * (1 + X)⁻¹

variable {X : M}

lemma cancel (h : (1 + X).det ≠ 0) : IsUnit (1 + X) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)

lemma prod (h : (1 + X).det ≠ 0) : F X * (1 + X) = 1 - X := by
  rw [F, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), mul_one]

lemma plus (h : (1 + X).det ≠ 0) : (1 + F X) * (1 + X) = 1 + 1 := by
  rw [add_mul, one_mul, prod h]
  abel

lemma good (h : (1 + X).det ≠ 0) : (1 + F X).det ≠ 0 := by
  have e := congrArg Matrix.det (plus h)
  rw [det_mul] at e
  intro hz
  rw [hz, zero_mul] at e
  rw [← two_smul ℝ (1 : M), det_smul, det_one] at e
  norm_num at e

lemma invol (h : (1 + X).det ≠ 0) : F (F X) = X := by
  apply (cancel (good h)).mul_left_inj.mp
  rw [prod (good h)]
  apply (cancel h).mul_left_inj.mp
  rw [Matrix.mul_assoc, plus h, sub_mul, one_mul, prod h, mul_add, mul_one]
  abel

lemma continuousF (h : (1 + X).det ≠ 0) : ContinuousAt F X := by
  have hi := continuousAt_matrix_inv (1 + X) (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h)
  unfold F
  exact (continuous_const.sub continuous_id).continuousAt.mul
    (hi.comp (continuous_const.add continuous_id).continuousAt)

lemma sandwich (h : (1 + X).det ≠ 0) {Y Z : M}
    (e : (1 + X)ᵀ * Y * (1 + X) = (1 + X)ᵀ * Z * (1 + X)) : Y = Z := by
  have ht : IsUnit (1 + X)ᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]
    exact isUnit_iff_ne_zero.mpr h
  exact ht.mul_right_inj.mp ((cancel h).mul_left_inj.mp e)

lemma tprod (h : (1 + X).det ≠ 0) : (1 + X)ᵀ * (F X)ᵀ = (1 - X)ᵀ := by
  rw [← transpose_mul, prod h]

lemma skew (h : (1 + X).det ≠ 0) (ho : Xᵀ * X = 1) : (F X)ᵀ = -F X := by
  apply sandwich h
  rw [tprod h, mul_neg, neg_mul, Matrix.mul_assoc, prod h,
    transpose_sub, transpose_add, transpose_one]
  simp only [sub_mul, add_mul, one_mul, mul_add, mul_sub, mul_one, ho]
  abel

lemma rotation (h : (1 + X).det ≠ 0) (hs : Xᵀ = -X) : F X ∈ G := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  constructor
  · apply sandwich h
    rw [← Matrix.mul_assoc, tprod h, Matrix.mul_assoc, prod h, mul_one,
      transpose_sub, transpose_add, transpose_one, hs, sub_neg_eq_add, ← sub_eq_add_neg]
    noncomm_ring
  · have e := congrArg Matrix.det (prod h)
    rw [det_mul, ← det_transpose (1 - X), transpose_sub, transpose_one, hs, sub_neg_eq_add] at e
    exact mul_right_cancel₀ h (e.trans (one_mul _).symm)

def mat (v : V) : M :=
  !![0, v 0, v 1; -v 0, 0, v 2; -v 1, -v 2, 0]

def vec (B : M) : V := ![B 0 1, B 0 2, B 1 2]

lemma mat_skew (v : V) : (mat v)ᵀ = -mat v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

lemma vec_mat (v : V) : vec (mat v) = v := by
  funext i
  fin_cases i <;> rfl

lemma mat_vec (hs : Xᵀ = -X) : mat (vec X) = X := by
  have ht (i j : Fin 3) : X j i = -X i j := congrFun (congrFun hs i) j
  have hd (i : Fin 3) : X i i = 0 := by linarith [ht i i]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, vec, hd, ht 0 1, ht 0 2, ht 1 2]

lemma mat_good (v : V) : (1 + mat v).det ≠ 0 := by
  have e : (1 + mat v).det = 1 + (v 0)^2 + (v 1)^2 + (v 2)^2 := by
    simp [det_fin_three, mat]
    ring
  rw [e]
  positivity

lemma cont_vec : Continuous vec := by
  apply continuous_pi
  intro i
  fin_cases i <;> exact continuous_id.matrix_elem _ _

lemma cont_mat : Continuous mat := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mat] <;> fun_prop

lemma in_domain (A : U) : (1 + A.val.val).det ≠ 0 :=
  mt (cut A.val).mpr A.property

noncomputable def back (v : V) : U :=
  ⟨⟨F (mat v), rotation (mat_good v) (mat_skew v)⟩,
    fun hc => good (mat_good v) ((cut
      ⟨F (mat v), rotation (mat_good v) (mat_skew v)⟩).mp hc)⟩

noncomputable def chart : U ≃ₜ V where
  toFun A := vec (F A.val.val)
  invFun := back
  left_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    change F (mat (vec (F A.val.val))) = A.val.val
    rw [mat_vec (skew (in_domain A) (orth A.val)), invol (in_domain A)]
  right_inv v := by
    change vec (F (F (mat v))) = v
    rw [invol (mat_good v), vec_mat]
  continuous_toFun := by
    refine cont_vec.comp (f := fun B : U => F B.val.val) ?_
    refine continuous_iff_continuousAt.mpr fun A => ?_
    have hc : Continuous (fun B : U => B.val.val) := continuous_subtype_val.subtype_val
    exact (continuousF (in_domain A)).comp (f := fun B : U => B.val.val) hc.continuousAt
  continuous_invFun := by
    have hc : Continuous (fun v => F (mat v)) :=
      continuous_iff_continuousAt.mpr fun v =>
        (continuousF (mat_good v)).comp cont_mat.continuousAt
    exact (hc.subtype_mk fun v => rotation (mat_good v) (mat_skew v)).subtype_mk
      (fun v => (back v).property)

end Cayley69591

open Cayley69591

theorem OMA.solution : type_of% @OMA.S_mo_69591.main := by
  refine ⟨?_, eigen, ⟨chart⟩⟩
  exact isClosed_eq (continuous_subtype_val.matrix_trace) continuous_const
