import OMAStatements.S_mo_69591
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

open Matrix OMA.S_mo_69591

namespace OMA.P_mo_69591

abbrev M := Matrix (Fin 3) (Fin 3) ℝ
abbrev SO := Matrix.specialOrthogonalGroup (Fin 3) ℝ
abbrev D := { A : SO // A ∉ branchCut }

lemma det_branch (A : SO) : (1 + A.val).det = 2 * (1 + A.val.trace) := by
  have h := mem_specialOrthogonalGroup_iff.mp A.property
  have ho := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp h.1
  have ha : A.val.adjugate = A.valᵀ := by
    rw [← Matrix.inv_eq_left_inv ho, Matrix.inv_def, h.2]
    simp
  have he (X : M) : (1 + X).det = 1 + X.det + X.trace + X.adjugate.trace := by
    simp [Matrix.det_fin_three, Matrix.trace, Fin.sum_univ_three, Matrix.adjugate_fin_three,
      Matrix.add_apply, Matrix.one_apply, Matrix.cons_val]
    <;> ring
  rw [he, ha, Matrix.trace_transpose, h.2]
  ring

lemma unit_add (A : D) : IsUnit ((1 + A.val.val).det) := by
  rw [isUnit_iff_ne_zero, det_branch]
  have h : A.val.val.trace ≠ -1 := A.property
  intro hz
  apply h
  linarith

noncomputable def cay (A : M) : M := (1 - A) * (1 + A)⁻¹

lemma cay_mul (A : M) (h : IsUnit (1 + A).det) : cay A * (1 + A) = 1 - A :=
  Matrix.nonsing_inv_mul_cancel_right _ _ h

lemma unit_cay (A : M) (h : IsUnit (1 + A).det) : IsUnit (1 + cay A).det := by
  have hm : (1 + cay A) * (1 + A) = 1 + 1 := by
    rw [add_mul, one_mul, cay_mul A h]
    abel
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul] at hd
  have ht : Matrix.det ((1 : M) + 1) ≠ 0 := by
    simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.one_apply]
    norm_num [Fin.ext_iff]
  exact isUnit_iff_ne_zero.mpr fun hz => ht (by simpa [hz] using hd.symm)

lemma cay_cay (A : M) (h : IsUnit (1 + A).det) : cay (cay A) = A := by
  have hm : (1 + A) * (1 + cay A) = 1 + 1 := by
    unfold cay
    rw [mul_add, mul_one, ← Matrix.mul_assoc]
    have he : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by noncomm_ring
    rw [he, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.mul_one]
    abel
  have he : A * (1 + cay A) = 1 - cay A := by
    rw [add_mul, one_mul] at hm
    apply add_left_cancel (a := 1 + cay A)
    rw [hm]
    abel
  rw [cay, ← he, Matrix.mul_nonsing_inv_cancel_right _ _ (unit_cay A h)]

lemma cancel_sandwich {P X : M} (h : IsUnit P.det)
    (hx : Pᵀ * (X * P) = 0) : X = 0 := by
  have ht : IsUnit Pᵀ.det := by simpa using h
  have hy := congrArg (fun Y : M => Pᵀ⁻¹ * Y) hx
  simp only [Matrix.nonsing_inv_mul_cancel_left _ _ ht, mul_zero] at hy
  have hz := congrArg (fun Y : M => Y * P⁻¹) hy
  simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ h, zero_mul] using hz

lemma cay_skew (A : M) (h : IsUnit (1 + A).det) (ho : Aᵀ * A = 1) :
    (cay A)ᵀ = -cay A := by
  have ht : (1 + A)ᵀ * (cay A)ᵀ = (1 - A)ᵀ := by
    simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose (cay_mul A h)
  apply eq_neg_of_add_eq_zero_left
  apply cancel_sandwich h
  rw [add_mul, mul_add, ← Matrix.mul_assoc (1 + A)ᵀ (cay A)ᵀ, ht, cay_mul A h]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one]
  rw [show (1 - Aᵀ) * (1 + A) + (1 + Aᵀ) * (1 - A) =
      (1 - Aᵀ * A) + (1 - Aᵀ * A) by noncomm_ring, ho]
  simp

lemma cay_special (S : M) (h : IsUnit (1 + S).det) (hs : Sᵀ = -S) :
    cay S ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have ht : (1 + S)ᵀ = 1 - S := by
    simp [hs, sub_eq_add_neg]
  have hd := congrArg Matrix.det (cay_mul S h)
  rw [← ht, Matrix.det_transpose, Matrix.det_mul] at hd
  refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, ?_⟩
  · apply sub_eq_zero.mp
    apply cancel_sandwich h
    calc
      _ = (cay S * (1 + S))ᵀ * (cay S * (1 + S)) - (1 + S)ᵀ * (1 + S) := by
        rw [Matrix.transpose_mul]
        noncomm_ring
      _ = 0 := by
        rw [cay_mul S h, Matrix.transpose_sub, Matrix.transpose_one, hs, ht, sub_neg_eq_add]
        noncomm_ring
  · exact mul_right_cancel₀ (isUnit_iff_ne_zero.mp h) (hd.trans (one_mul _).symm)

def skew (v : Fin 3 → ℝ) : M :=
  !![0, v 0, v 1; -v 0, 0, v 2; -v 1, -v 2, 0]

def coords (S : M) : Fin 3 → ℝ := ![S 0 1, S 0 2, S 1 2]

lemma skew_transpose (v : Fin 3 → ℝ) : (skew v)ᵀ = -skew v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew, Matrix.cons_val]

lemma unit_skew (v : Fin 3 → ℝ) : IsUnit (1 + skew v).det := by
  rw [isUnit_iff_ne_zero]
  have he : (1 + skew v).det = 1 + (v 0)^2 + (v 1)^2 + (v 2)^2 := by
    simp [skew, Matrix.det_fin_three, Matrix.add_apply, Matrix.one_apply, Matrix.cons_val]
    <;> ring
  rw [he]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

lemma skew_coords (S : M) (h : Sᵀ = -S) : skew (coords S) = S := by
  have hij (i j : Fin 3) : S j i = -S i j := congrFun (congrFun h i) j
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew, coords, Matrix.cons_val] <;>
    first | exact (hij _ _).symm | linarith [hij 0 0, hij 1 1, hij 2 2]

lemma coords_skew (v : Fin 3 → ℝ) : coords (skew v) = v := by
  funext i
  fin_cases i <;> simp [coords, skew, Matrix.cons_val]

lemma continuous_cay {X : Type*} [TopologicalSpace X] {f : X → M}
    (hf : Continuous f) (h : ∀ x, IsUnit (1 + f x).det) :
    Continuous (fun x => cay (f x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hi : ContinuousAt (Ring.inverse : ℝ → ℝ) (1 + f x).det := by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (isUnit_iff_ne_zero.mp (h x))
  have ha : Continuous (fun y => (1 : M) + f y) := continuous_const.add hf
  have hb : ContinuousAt (fun y => ((1 : M) + f y)⁻¹) x :=
    ContinuousAt.comp' (f := fun y => (1 : M) + f y)
      (continuousAt_matrix_inv ((1 : M) + f x) hi) ha.continuousAt
  exact (continuous_const.sub hf).continuousAt.mul hb

noncomputable def back (v : Fin 3 → ℝ) : D :=
  ⟨⟨cay (skew v), cay_special _ (unit_skew v) (skew_transpose v)⟩, by
    intro hv
    have hu := isUnit_iff_ne_zero.mp (unit_cay _ (unit_skew v))
    apply hu
    change (1 + (⟨cay (skew v), cay_special _ (unit_skew v) (skew_transpose v)⟩ : SO).val).det = 0
    rw [det_branch]
    change (cay (skew v)).trace = -1 at hv
    simp [hv]⟩

lemma continuous_skew : Continuous skew := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [skew, Matrix.cons_val] <;> fun_prop

noncomputable def chart : D ≃ₜ (Fin 3 → ℝ) where
  toFun A := coords (cay A.val.val)
  invFun := back
  left_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    change cay (skew (coords (cay A.val.val))) = A.val.val
    have ho := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (mem_specialOrthogonalGroup_iff.mp A.val.property).1
    rw [skew_coords _ (cay_skew _ (unit_add A) ho), cay_cay _ (unit_add A)]
  right_inv v := by
    change coords (cay (cay (skew v))) = v
    rw [cay_cay _ (unit_skew v), coords_skew]
  continuous_toFun := by
    have hc := continuous_cay (continuous_subtype_val.comp continuous_subtype_val) unit_add
    apply continuous_pi
    intro i
    fin_cases i <;> simpa [coords] using
      (by first | exact hc.matrix_elem 0 1 | exact hc.matrix_elem 0 2 | exact hc.matrix_elem 1 2)
  continuous_invFun := (continuous_cay continuous_skew unit_skew).subtype_mk _ |>.subtype_mk _

end OMA.P_mo_69591

open OMA.P_mo_69591

theorem OMA.solution : type_of% @OMA.S_mo_69591.main := by
  refine ⟨?_, ?_, ⟨chart⟩⟩
  · have hc : Continuous (fun A : SO => A.val.trace) := by
      simp only [Matrix.trace, Fin.sum_univ_three]
      fun_prop
    exact isClosed_singleton.preimage hc
  · intro A
    have he : ((1 + A.val).det = 0) ↔ A.val.trace = -1 := by
      rw [det_branch]
      constructor <;> intro h <;> linarith
    change A.val.trace = -1 ↔ _
    rw [← he, ← Matrix.exists_mulVec_eq_zero_iff]
    simp only [add_mulVec, one_mulVec, add_eq_zero_iff_neg_eq]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
