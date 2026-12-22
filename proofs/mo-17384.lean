import OMAStatements.S_mo_17384
import Mathlib

open scoped BigOperators
open OMA.S_mo_17384

namespace OMA.P_mo_17384

private def signedBasis (n : ℕ) : Set (Fin n → ℝ) :=
  insert 0 (Set.range (fun i => Pi.single i 1) ∪ Set.range (fun i => -Pi.single i 1))

private theorem convex_unitL1Ball (n : ℕ) : Convex ℝ (unitL1Ball n) := by
  intro x hx y hy a b ha hb hab
  change (∑ i, |x i|) ≤ 1 at hx
  change (∑ i, |y i|) ≤ 1 at hy
  change (∑ i, |a * x i + b * y i|) ≤ 1
  calc
    _ ≤ ∑ i, (a * |x i| + b * |y i|) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x i) (b * y i)
    _ = a * (∑ i, |x i|) + b * (∑ i, |y i|) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by simpa using hab

private theorem unitL1Ball_eq_convexHull (n : ℕ) :
    unitL1Ball n = convexHull ℝ (signedBasis n) := by
  apply Set.Subset.antisymm
  · intro x hx
    change (∑ i, |x i|) ≤ 1 at hx
    let weight : Option (Fin n) → ℝ
      | none => 1 - ∑ i, |x i|
      | some i => |x i|
    let point : Option (Fin n) → (Fin n → ℝ)
      | none => 0
      | some i => if 0 ≤ x i then Pi.single i 1 else -Pi.single i 1
    have hnonneg (i : Option (Fin n)) : 0 ≤ weight i := by
      cases i with
      | none => exact sub_nonneg.mpr hx
      | some i => exact abs_nonneg (x i)
    have htotal : ∑ i, weight i = 1 := by
      rw [Fintype.sum_option]
      dsimp [weight]
      ring
    have hpoint (i : Option (Fin n)) : point i ∈ signedBasis n := by
      cases i with
      | none => exact Set.mem_insert _ _
      | some i =>
        change (if 0 ≤ x i then Pi.single i 1 else -Pi.single i 1) ∈ signedBasis n
        split_ifs
        · exact Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)
        · exact Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)
    have hsum : ∑ i, weight i • point i = x := by
      rw [Fintype.sum_option]
      simp only [weight, point, smul_zero, zero_add]
      calc
        _ = ∑ i, Pi.single i (x i) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : 0 ≤ x i
          · rw [if_pos hi, abs_of_nonneg hi, ← Pi.single_smul', smul_eq_mul, mul_one]
          · rw [if_neg hi, abs_of_neg (lt_of_not_ge hi), smul_neg, ← Pi.single_smul',
              smul_eq_mul, mul_one, ← Pi.single_neg, neg_neg]
        _ = x := by
          funext j
          rw [Finset.sum_apply]
          exact Fintype.sum_pi_single j x
    rw [← hsum]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hnonneg i) htotal
      (fun i _ => subset_convexHull ℝ _ (hpoint i))
  · refine convexHull_min ?_ (convex_unitL1Ball n)
    have hsingle (i : Fin n) : (∑ j, |Pi.single i (1 : ℝ) j|) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · simp [unitL1Ball]
    · rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (hsingle i).le
      · change (∑ j, |-Pi.single i (1 : ℝ) j|) ≤ 1
        simpa only [abs_neg] using (hsingle i).le

theorem image_unitL1Ball (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.mulVec A '' unitL1Ball n = convexHull ℝ (signedColumns A) := by
  change (A.mulVecLin : (Fin n → ℝ) → (Fin m → ℝ)) '' unitL1Ball n = _
  rw [unitL1Ball_eq_convexHull, LinearMap.image_convexHull]
  congr 1
  have hcolumn (i : Fin n) : A.mulVecLin (Pi.single i 1) = fun j => A j i :=
    Matrix.mulVec_single_one A i
  simp only [signedBasis, signedColumns, Set.image_insert_eq, Set.image_union, ← Set.range_comp,
    Function.comp_def, map_zero, map_neg, hcolumn] <;> rfl

end OMA.P_mo_17384

theorem OMA.solution : type_of% @OMA.S_mo_17384.main := by
  exact OMA.P_mo_17384.image_unitL1Ball
