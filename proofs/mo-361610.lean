import OMAStatements.S_mo_361610

open scoped BigOperators

namespace OMA.S_mo_361610

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

private theorem scaleInner {A : Type*} [Fintype A] (a b : ℝ) (u v : A → ℝ) :
    (∑ p, (a * u p) * (b * v p)) = (a * b) * (∑ p, u p * v p) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

omit [Fintype I] in
private theorem firstGram_fromFrame (U : Tensor I J K) (w : I → ℝ) (i i' : I) :
    firstGram (fromFrame U w) i i' =
      (Real.sqrt (w i) * Real.sqrt (w i')) * firstGram U i i' :=
  scaleInner _ _ (fun p : J × K => U i p.1 p.2) (fun p => U i' p.1 p.2)

omit [Fintype J] in
private theorem secondGram_fromFrame (U : Tensor I J K) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (j j' : J) :
    secondGram (fromFrame U w) j j' =
      ∑ i, w i * (∑ k, U i j k * U i j' k) := by
  unfold secondGram
  apply Finset.sum_congr rfl
  intro i _
  change (∑ k, (Real.sqrt (w i) * U i j k) * (Real.sqrt (w i) * U i j' k)) = _
  rw [scaleInner, Real.mul_self_sqrt (hw i)]

omit [Fintype K] in
private theorem thirdGram_fromFrame (U : Tensor I J K) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (k k' : K) :
    thirdGram (fromFrame U w) k k' =
      ∑ i, w i * (∑ j, U i j k * U i j k') := by
  unfold thirdGram
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, (Real.sqrt (w i) * U i j k) * (Real.sqrt (w i) * U i j k')) = _
  rw [scaleInner, Real.mul_self_sqrt (hw i)]

omit [Fintype I] in
private theorem entry_zero_of_slice_zero (T : Tensor I J K) (i : I) (j : J) (k : K)
    (hzero : firstGram T i i = 0) : T i j k = 0 := by
  have hentry : T i j k * T i j k ≤ firstGram T i i :=
    Finset.single_le_sum
      (f := fun p : J × K => T i p.1 p.2 * T i p.1 p.2)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ (j, k))
  rw [hzero] at hentry
  by_contra hne
  exact (not_lt_of_ge hentry) (mul_self_pos.mpr hne)

private theorem parameterize (T : Tensor I J K) (h : AllOrthogonal T) :
    ∃ (U : Tensor I J K) (w : I → ℝ),
      SliceFrame U ∧ WeightCone U w ∧ fromFrame U w = T := by
  let w : I → ℝ := fun i => firstGram T i i
  have hw (i : I) : 0 ≤ w i := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have hsqrt (i : I) (hi : w i ≠ 0) : Real.sqrt (w i) ≠ 0 :=
    (Real.sqrt_ne_zero (hw i)).2 hi
  let U : Tensor I J K := fun i j k => (Real.sqrt (w i))⁻¹ * T i j k
  have hgram (i i' : I) :
      firstGram U i i' =
        ((Real.sqrt (w i))⁻¹ * (Real.sqrt (w i'))⁻¹) * firstGram T i i' :=
    scaleInner _ _ (fun p : J × K => T i p.1 p.2) (fun p => T i' p.1 p.2)
  have hzero (i : I) (hi : w i = 0) : firstGram U i i = 0 := by
    rw [hgram]
    change _ * w i = 0
    rw [hi, mul_zero]
  have hone (i : I) (hi : w i ≠ 0) : firstGram U i i = 1 := by
    rw [hgram]
    change _ * w i = 1
    let r := Real.sqrt (w i)
    change (r⁻¹ * r⁻¹) * w i = 1
    have hr : r * r = w i := Real.mul_self_sqrt (hw i)
    calc
      (r⁻¹ * r⁻¹) * w i = (r⁻¹ * r⁻¹) * (r * r) := by rw [hr]
      _ = (r⁻¹ * r) * (r⁻¹ * r) := by ring
      _ = 1 := by simp [r, hsqrt i hi]
  have hT : fromFrame U w = T := by
    funext i j k
    change Real.sqrt (w i) * ((Real.sqrt (w i))⁻¹ * T i j k) = T i j k
    by_cases hi : w i = 0
    · rw [entry_zero_of_slice_zero T i j k hi, mul_zero, mul_zero]
    · rw [← mul_assoc, mul_inv_cancel₀ (hsqrt i hi), one_mul]
  refine ⟨U, w, ⟨?_, ?_⟩, ⟨hw, ?_, ?_, ?_⟩, hT⟩
  · intro i i' hi
    rw [hgram, h.1 i i' hi, mul_zero]
  · intro i
    by_cases hi : w i = 0
    · exact Or.inl (hzero i hi)
    · exact Or.inr (hone i hi)
  · intro i hi
    by_contra hwne
    exact zero_ne_one (hi.symm.trans (hone i hwne))
  · intro j j' hj
    rw [← secondGram_fromFrame U w hw, hT]
    exact h.2.1 j j' hj
  · intro k k' hk
    rw [← thirdGram_fromFrame U w hw, hT]
    exact h.2.2 k k' hk

private theorem fromFrame_allOrthogonal (U : Tensor I J K) (w : I → ℝ)
    (hU : SliceFrame U) (hw : WeightCone U w) : AllOrthogonal (fromFrame U w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i i' hi
    rw [firstGram_fromFrame, hU.1 i i' hi, mul_zero]
  · intro j j' hj
    rw [secondGram_fromFrame U w hw.1]
    exact hw.2.2.1 j j' hj
  · intro k k' hk
    rw [thirdGram_fromFrame U w hw.1]
    exact hw.2.2.2 k k' hk

private theorem solve : type_of% @main := by
  intro I J K _ _ _ T
  refine ⟨⟨parameterize T, ?_⟩, ?_⟩
  · rintro ⟨U, w, hU, hw, hT⟩
    rw [← hT]
    exact fromFrame_allOrthogonal U w hU hw
  · intro U w hU hw hT i
    rw [← hT, firstGram_fromFrame, Real.mul_self_sqrt (hw.1 i)]
    rcases hU.2 i with hi | hi
    · rw [hi, mul_zero, hw.2.1 i hi]
    · rw [hi, mul_one]

end OMA.S_mo_361610

theorem OMA.solution : type_of% @OMA.S_mo_361610.main := OMA.S_mo_361610.solve
