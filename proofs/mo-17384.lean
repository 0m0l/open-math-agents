import OMAStatements.S_mo_17384

open OMA.S_mo_17384
open scoped BigOperators

namespace OMA.P_mo_17384

lemma ball_convex (n : ℕ) : Convex ℝ (unitL1Ball n) := by
  intro x hx y hy a b ha hb hab
  change (∑ i, |x i|) ≤ 1 at hx
  change (∑ i, |y i|) ≤ 1 at hy
  change (∑ i, |a * x i + b * y i|) ≤ 1
  calc
    _ ≤ ∑ i, (|a * x i| + |b * y i|) :=
      Finset.sum_le_sum fun i _ => abs_add_le _ _
    _ = a * (∑ i, |x i|) + b * (∑ i, |y i|) := by
      simp_rw [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, Finset.sum_add_distrib,
        Finset.mul_sum]
    _ ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by simpa using hab

lemma single_mem (n : ℕ) (j : Fin n) (c : ℝ) (hc : |c| ≤ 1) :
    Pi.single j c ∈ unitL1Ball n := by
  classical
  change (∑ i, |Pi.single j c i|) ≤ 1
  rw [Finset.sum_eq_single j]
  · simpa using hc
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

end OMA.P_mo_17384

open OMA.P_mo_17384

theorem OMA.solution : type_of% @OMA.S_mo_17384.main := by
  intro m n A
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change (∑ i, |x i|) ≤ 1 at hx
    let w : Option (Fin n) → ℝ
      | none => 1 - ∑ i, |x i|
      | some j => |x j|
    let z : Option (Fin n) → (Fin m → ℝ)
      | none => 0
      | some j => if 0 ≤ x j then (fun i => A i j) else (fun i => -A i j)
    have hmem : (∑ k, w k • z k) ∈ convexHull ℝ (signedColumns A) := by
      apply (convex_convexHull ℝ (signedColumns A)).sum_mem
      · intro k _
        cases k with
        | none => exact sub_nonneg.mpr hx
        | some j => exact abs_nonneg _
      · rw [Fintype.sum_option]
        change 1 - (∑ i, |x i|) + (∑ i, |x i|) = 1
        ring
      · intro k _
        apply subset_convexHull ℝ
        cases k with
        | none => exact Set.mem_insert _ _
        | some j =>
          change (if 0 ≤ x j then (fun i => A i j) else (fun i => -A i j)) ∈ signedColumns A
          split
          · exact Set.mem_insert_of_mem _ (Or.inl ⟨j, rfl⟩)
          · exact Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)
    have heq : (∑ k, w k • z k) = A.mulVec x := by
      rw [Fintype.sum_option]
      change w none • (0 : Fin m → ℝ) + (∑ j : Fin n, w (some j) • z (some j)) = _
      rw [smul_zero, zero_add]
      funext i
      rw [Finset.sum_apply, Matrix.mulVec_apply_eq_sum]
      apply Finset.sum_congr rfl
      intro j _
      change |x j| * (if 0 ≤ x j then (fun i => A i j) else (fun i => -A i j)) i = A i j * x j
      split_ifs with h
      · rw [abs_of_nonneg h, mul_comm]
      · rw [abs_of_neg (lt_of_not_ge h)]
        ring
    exact heq ▸ hmem
  · apply convexHull_min
    · intro y hy
      change y ∈ insert 0 (Set.range (fun j i => A i j) ∪ Set.range (fun j i => -A i j)) at hy
      rcases hy with rfl | hy
      · exact ⟨0, by simp [unitL1Ball], by simp⟩
      rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨Pi.single j 1, single_mem n j 1 (by norm_num), ?_⟩
        exact Matrix.mulVec_single_one A j
      · refine ⟨Pi.single j (-1), single_mem n j (-1) (by norm_num), ?_⟩
        funext i
        rw [Matrix.mulVec_apply_eq_sum, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          simp [Pi.single_eq_of_ne hkj]
        · simp
    · exact (ball_convex n).linear_image A.mulVecLin
