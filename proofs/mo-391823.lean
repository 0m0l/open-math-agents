import OMAStatements.S_mo_391823
import Mathlib

/-!
MathOverflow 391823. The rows of the matrix are the vectors of a basis, so a vanishing determinant
would give a nontrivial linear relation between them. Writing a vector in the basis and replacing
row l of the matrix by it multiplies the determinant by the l-th coordinate, which is Cramer's
rule. The pairing of the skew with a weight w is, by linearity of the coordinates, the l-th
coordinate of the replacement vector, and the value of the skew at t is its pairing with the unit
weight at t.
-/

namespace OMA.MO391823

open OMA.S_mo_391823 Finset

lemma det_rows_ne_zero {n : ℕ} (Z : Module.Basis (Nat.Partition n) ℚ (Profile n)) :
    (rows Z).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  apply hc
  refine funext (Fintype.linearIndependent_iff.1 Z.linearIndependent c ?_)
  funext j
  have h1 : (Matrix.vecMul c (rows Z)) j = 0 := by rw [hcM]; rfl
  simp only [Matrix.vecMul, dotProduct, rows] at h1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact h1

/-- Cramer's rule for the coordinates in the basis. -/
lemma repr_eq {n : ℕ} (Z : Module.Basis (Nat.Partition n) ℚ (Profile n)) (v : Profile n)
    (l : Nat.Partition n) :
    Z.repr v l = ((rows Z).updateRow l v).det / (rows Z).det := by
  have hv : ∑ k, (Z.repr v : Nat.Partition n → ℚ) k • rows Z k = v := Z.sum_repr v
  have h := Matrix.det_updateRow_sum (rows Z) l (Z.repr v : Nat.Partition n → ℚ)
  rw [hv] at h
  rw [h, smul_eq_mul, mul_div_assoc, div_self (det_rows_ne_zero Z), mul_one]

lemma evaluation_skew {m d : ℕ} (Z : Module.Basis (Nat.Partition (m + d)) ℚ (Profile (m + d)))
    (f : Profile m) (V : Nat.Partition d → Profile d) (l : Nat.Partition (m + d))
    (w : Profile d) :
    evaluation (skew Z f V l) w = Z.repr (replacement f V w) l := by
  have h1 : Z.repr (replacement f V w) l =
      ∑ j, evaluation (V j) w * Z.repr (productProfile f (V j)) l := by
    unfold replacement
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [h1]
  unfold evaluation skew
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  ring

lemma evaluation_unit {d : ℕ} (v : Profile d) (t : Nat.Partition d) :
    evaluation v (unitWeight t) = v t := by
  unfold evaluation unitWeight
  simp

end OMA.MO391823

open OMA.S_mo_391823 OMA.MO391823 in
theorem OMA.solution : type_of% @OMA.S_mo_391823.main := by
  intro m d Z f V l
  refine ⟨det_rows_ne_zero Z, fun w => ?_, fun t => ?_, fun N => ?_⟩
  · rw [evaluation_skew, repr_eq]
  · rw [← evaluation_unit (skew Z f V l) t, evaluation_skew, repr_eq]
  · rw [evaluation_skew, repr_eq]
