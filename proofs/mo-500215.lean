import OMAStatements.S_mo_500215
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

open Matrix OMA.S_mo_500215

namespace OMA.P_mo_500215

abbrev SO := Matrix.specialOrthogonalGroup (Fin 3) ℝ

lemma orth (A : SO) : A.valᵀ * A.val = 1 :=
  (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (mem_specialOrthogonalGroup_iff.mp A.property).1

lemma preserve (A : SO) (u v : Fin 3 → ℝ) :
    (A.val *ᵥ u) ⬝ᵥ (A.val *ᵥ v) = u ⬝ᵥ v := by
  rw [← dotProduct_transpose_mulVec, mulVec_mulVec, orth, one_mulVec, dotProduct_comm v u]

lemma tangent_dot (x : UnitTangentS2) :
    x.val.1 ⬝ᵥ x.val.1 = 1 ∧ x.val.2 ⬝ᵥ x.val.2 = 1 ∧
      x.val.1 ⬝ᵥ x.val.2 = 0 := by
  simpa [dotProduct, pow_two] using x.property

def action (A : SO) (x : UnitTangentS2) : UnitTangentS2 :=
  ⟨(A.val *ᵥ x.val.1, A.val *ᵥ x.val.2), by
    have h := tangent_dot x
    simpa only [dotProduct, pow_two] using
      (show (A.val *ᵥ x.val.1) ⬝ᵥ (A.val *ᵥ x.val.1) = 1 ∧
        (A.val *ᵥ x.val.2) ⬝ᵥ (A.val *ᵥ x.val.2) = 1 ∧
        (A.val *ᵥ x.val.1) ⬝ᵥ (A.val *ᵥ x.val.2) = 0 by
          simpa only [preserve] using h)⟩

lemma action_cont : Continuous (fun p : SO × UnitTangentS2 => action p.1 p.2) := by
  have hA : Continuous (fun p : SO × UnitTangentS2 => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun p : SO × UnitTangentS2 => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact ((hA.matrix_mulVec hx.fst).prodMk (hA.matrix_mulVec hx.snd)).subtype_mk _

def rows (x : UnitTangentS2) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![x.val.1, x.val.2, x.val.1 ⨯₃ x.val.2]

def frame (x : UnitTangentS2) : SO := by
  have hp := (tangent_dot x).1
  have hv := (tangent_dot x).2.1
  have hpv := (tangent_dot x).2.2
  refine ⟨(rows x)ᵀ, mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩⟩
  · apply (mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr
    rw [transpose_transpose]
    have hvp := (dotProduct_comm x.val.2 x.val.1).trans hpv
    ext i j
    change rows x i ⬝ᵥ rows x j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    fin_cases i <;> fin_cases j <;>
      simp [rows, hp, hv, hpv, hvp,
        cross_dot_cross, dotProduct_comm (x.val.1 ⨯₃ x.val.2)]
  · rw [det_transpose, rows, ← triple_product_eq_det, triple_product_permutation x.val.1,
      triple_product_permutation x.val.2]
    simp [cross_dot_cross, hp, hv, hpv]

def e (j : Fin 3) : Fin 3 → ℝ := Pi.single j 1

lemma frame_zero (x : UnitTangentS2) : (frame x).val *ᵥ e 0 = x.val.1 := by
  rw [e, mulVec_single_one]
  rfl

lemma frame_one (x : UnitTangentS2) : (frame x).val *ᵥ e 1 = x.val.2 := by
  rw [e, mulVec_single_one]
  rfl

lemma val_mulVec (A B : SO) (u : Fin 3 → ℝ) :
    (A * B).val *ᵥ u = A.val *ᵥ (B.val *ᵥ u) :=
  (mulVec_mulVec u A.val B.val).symm

lemma fixed (A : SO) (h0 : A.val *ᵥ e 0 = e 0) (h1 : A.val *ᵥ e 1 = e 1) :
    A = 1 := by
  simp only [e, mulVec_single_one] at h0 h1
  have col0 (i : Fin 3) : A.val i 0 = (Pi.single 0 1 : Fin 3 → ℝ) i := congrFun h0 i
  have col1 (i : Fin 3) : A.val i 1 = (Pi.single 1 1 : Fin 3 → ℝ) i := congrFun h1 i
  have a02 := congrFun (congrFun (orth A) 0) 2
  have a12 := congrFun (congrFun (orth A) 1) 2
  have a22 := (mem_specialOrthogonalGroup_iff.mp A.property).2
  simp [Matrix.mul_apply, Fin.sum_univ_three, col0, Matrix.one_apply] at a02
  simp [Matrix.mul_apply, Fin.sum_univ_three, col1, Matrix.one_apply] at a12
  simp [det_fin_three, col0, col1] at a22
  apply Subtype.ext
  ext i j
  fin_cases j
  · simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using col0 i
  · simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using col1 i
  · fin_cases i <;> simp [Matrix.one_apply, a02, a12, a22]

lemma columns_injective (A B : SO)
    (h0 : A.val *ᵥ e 0 = B.val *ᵥ e 0) (h1 : A.val *ᵥ e 1 = B.val *ᵥ e 1) :
    A = B := by
  have h : B⁻¹ * A = 1 := fixed _ (by rw [val_mulVec, h0, ← val_mulVec]; simp)
    (by rw [val_mulVec, h1, ← val_mulVec]; simp)
  exact (inv_mul_eq_one.mp h).symm

def pairOf (A : SO) : UnitTangentS2 := by
  refine action A ⟨(e 0, e 1), ?_⟩
  simp [e, Fin.sum_univ_three]

lemma pair_frame (x : UnitTangentS2) : pairOf (frame x) = x := by
  apply Subtype.ext
  exact Prod.ext (frame_zero x) (frame_one x)

lemma frame_pair (A : SO) : frame (pairOf A) = A :=
  columns_injective _ _ (frame_zero _) (frame_one _)

lemma frame_cont : Continuous frame := by
  apply Continuous.subtype_mk
  change Continuous (fun x : UnitTangentS2 => (rows x)ᵀ)
  apply Continuous.matrix_transpose
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [rows, cross_apply, Matrix.cons_val] <;> fun_prop

lemma compact_tangent : CompactSpace UnitTangentS2 := by
  apply isCompact_iff_compactSpace.mp
  let box : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1) 1)
  have hb : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  refine (hb.prod hb).of_isClosed_subset ?_ ?_
  · change IsClosed
      ({p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∑ i, p.1 i ^ 2 = 1} ∩
       ({p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∑ i, p.2 i ^ 2 = 1} ∩
       {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∑ i, p.1 i * p.2 i = 0}))
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
  · intro p hp
    change (_ ∧ _ ∧ _) at hp
    have bound (v : Fin 3 → ℝ) (h : ∑ i, v i ^ 2 = 1) : v ∈ box := by
      intro i _
      rw [Set.mem_Icc, ← abs_le]
      apply (sq_le_one_iff_abs_le_one _).mp
      rw [← h]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    exact ⟨bound p.1 hp.1, bound p.2 hp.2.1⟩

end OMA.P_mo_500215

open OMA.P_mo_500215

theorem OMA.solution : type_of% @OMA.S_mo_500215.main := by
  refine ⟨compact_tangent, action, fun _ _ => rfl, action_cont, ?_, ?_⟩
  · intro x y
    have uniq (A : SO) (h : action A x = y) : A * frame x = frame y := by
      apply columns_injective
      · simpa only [val_mulVec, frame_zero, action] using congrArg (fun z : UnitTangentS2 => z.val.1) h
      · simpa only [val_mulVec, frame_one, action] using congrArg (fun z : UnitTangentS2 => z.val.2) h
    refine ⟨frame y * (frame x)⁻¹, ?_, fun A h => ?_⟩
    · apply Subtype.ext
      apply Prod.ext
      · change (frame y * (frame x)⁻¹).val *ᵥ x.val.1 = y.val.1
        rw [← frame_zero x, ← val_mulVec, mul_assoc, inv_mul_cancel, mul_one, frame_zero]
      · change (frame y * (frame x)⁻¹).val *ᵥ x.val.2 = y.val.2
        rw [← frame_one x, ← val_mulVec, mul_assoc, inv_mul_cancel, mul_one, frame_one]
    · rw [← uniq A h, mul_assoc, mul_inv_cancel, mul_one]
  · exact ⟨{ toFun := pairOf
             invFun := frame
             left_inv := frame_pair
             right_inv := pair_frame
             continuous_toFun := action_cont.comp (continuous_id.prodMk continuous_const)
             continuous_invFun := frame_cont }⟩
