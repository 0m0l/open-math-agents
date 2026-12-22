import OMAStatements.S_mo_361610

open OMA.S_mo_361610
open scoped BigOperators

namespace OMA.P_mo_361610
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

lemma scale_first (U : Tensor I J K) (a : I → ℝ) (i i' : I) :
    firstGram (fun i j k => a i * U i j k) i i' =
      (a i * a i') * firstGram U i i' := by
  unfold firstGram
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

lemma scale_second (U : Tensor I J K) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (j j' : J) :
    secondGram (fromFrame U w) j j' =
      ∑ i, w i * (∑ k, U i j k * U i j' k) := by
  unfold secondGram fromFrame
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    _ = (Real.sqrt (w i))^2 * (U i j k * U i j' k) := by ring
    _ = _ := by rw [Real.sq_sqrt (hw i)]

lemma scale_third (U : Tensor I J K) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (k k' : K) :
    thirdGram (fromFrame U w) k k' =
      ∑ i, w i * (∑ j, U i j k * U i j k') := by
  unfold thirdGram fromFrame
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    _ = (Real.sqrt (w i))^2 * (U i j k * U i j k') := by ring
    _ = _ := by rw [Real.sq_sqrt (hw i)]

lemma diag_nonneg (T : Tensor I J K) (i : I) : 0 ≤ firstGram T i i := by
  unfold firstGram
  exact Finset.sum_nonneg fun p _ => mul_self_nonneg _

lemma diag_zero (T : Tensor I J K) (i : I) (h : firstGram T i i = 0)
    (j : J) (k : K) : T i j k = 0 := by
  classical
  have hn : ∀ p : J × K, 0 ≤ T i p.1 p.2 * T i p.1 p.2 :=
    fun p => mul_self_nonneg _
  have hb : T i j k * T i j k ≤ firstGram T i i := by
    unfold firstGram
    exact Finset.single_le_sum (f := fun p : J × K => T i p.1 p.2 * T i p.1 p.2)
      (fun p _ => hn p) (Finset.mem_univ (j,k))
  rw [h] at hb
  nlinarith

end OMA.P_mo_361610

open OMA.P_mo_361610

theorem OMA.solution : type_of% @OMA.S_mo_361610.main := by
  classical
  intro I J K _ _ _ T
  constructor
  · constructor
    · intro hT
      let w : I → ℝ := fun i => firstGram T i i
      let a : I → ℝ := fun i => (Real.sqrt (w i))⁻¹
      let U : Tensor I J K := fun i j k => a i * T i j k
      have hw : ∀ i, 0 ≤ w i := diag_nonneg T
      have hd (i : I) : firstGram U i i = (a i * a i) * w i :=
        scale_first T a i i
      have hd1 (i : I) (hn : w i ≠ 0) : firstGram U i i = 1 := by
        rw [hd]
        have hs : Real.sqrt (w i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (lt_of_le_of_ne (hw i) (Ne.symm hn)))
        have he := Real.sq_sqrt (hw i)
        change ((Real.sqrt (w i))⁻¹ * (Real.sqrt (w i))⁻¹) * w i = 1
        calc
          _ = ((Real.sqrt (w i))⁻¹ * (Real.sqrt (w i))⁻¹) * (Real.sqrt (w i))^2 :=
            congrArg (fun x => ((Real.sqrt (w i))⁻¹ * (Real.sqrt (w i))⁻¹) * x) he.symm
          _ = 1 := by field_simp
      have hr : fromFrame U w = T := by
        funext i j k
        change Real.sqrt (w i) * ((Real.sqrt (w i))⁻¹ * T i j k) = T i j k
        by_cases hn : w i = 0
        · have hz := diag_zero T i hn j k
          rw [hz, mul_zero, mul_zero]
        · have hs : Real.sqrt (w i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (lt_of_le_of_ne (hw i) (Ne.symm hn)))
          rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
      refine ⟨U, w, ⟨?_, ?_⟩, ⟨hw, ?_, ?_, ?_⟩, hr⟩
      · intro i i' hij
        change firstGram (fun i j k => a i * T i j k) i i' = 0
        rw [scale_first, hT.1 i i' hij, mul_zero]
      · intro i
        by_cases hn : w i = 0
        · exact Or.inl (by rw [hd, hn, mul_zero])
        · exact Or.inr (hd1 i hn)
      · intro i hi
        by_contra hn
        have he := hd1 i hn
        linarith
      · intro j j' hj
        rw [← scale_second U w hw, hr]
        exact hT.2.1 j j' hj
      · intro k k' hk
        rw [← scale_third U w hw, hr]
        exact hT.2.2 k k' hk
    · rintro ⟨U, w, hU, hw, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i i' hij
        unfold fromFrame
        rw [scale_first, hU.1 i i' hij, mul_zero]
      · intro j j' hj
        rw [scale_second U w hw.1]
        exact hw.2.2.1 j j' hj
      · intro k k' hk
        rw [scale_third U w hw.1]
        exact hw.2.2.2 k k' hk
  · intro U w hU hw hr i
    rw [← hr]
    unfold fromFrame
    rw [scale_first, ← pow_two, Real.sq_sqrt (hw.1 i)]
    rcases hU.2 i with h | h
    · rw [h, mul_zero, hw.2.1 i h]
    · rw [h, mul_one]
