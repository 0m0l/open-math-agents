import OMAStatements.S_mo_268538

/-!
Credit: @yhay81 for the Lean statement of this special case of MathOverflow 268538.
Source: https://mathoverflow.net/questions/268538

The adjunction and blow-up identities follow from integer arithmetic. Nonnegative off-diagonal entries force the coefficient of a negatively intersected component to be nonzero. For the intersection form, expand the weighted squared differences as two transposed row terms minus twice the form. Each row term sums to zero by the given kernel condition. All remaining weights off the diagonal are nonnegative, giving negative semidefiniteness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_268538.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pa E2 KE hp hE hadj
    omega
  · intro ι S a B i hi hB hsum _
    by_contra! h
    have hz : a i = 0 := by omega
    apply (not_le_of_gt hsum)
    refine Finset.sum_nonneg (fun j hj => ?_)
    by_cases e : j = i
    · simp [e, hz]
    · exact mul_nonneg (by positivity) (hB j hj i hi e)
  · intro ι S a b hb
    exact Finset.sum_nonneg fun i hi => mul_nonneg (by positivity) (hb i hi)
  · intro K2 KD D2 m
    refine ⟨by ring, by ring, ?_⟩
    intro hm
    by_cases e : m = 0
    · simp [e]
    · exact mul_nonneg hm (by omega)
  · intro ι I m c B hm hs ho hk
    let D := fun i j => (c i ^ 2 / m i) * (m j * B i j)
    let W := fun i j => m i * m j * B i j * (c i / m i - c j / m j) ^ 2
    let Q := fun i j => c i * c j * B i j
    have hd : ∑ i ∈ I, ∑ j ∈ I, D i j = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      unfold D
      rw [← Finset.mul_sum, hk i hi, mul_zero]
    have ht : ∑ i ∈ I, ∑ j ∈ I, D j i = 0 := by
      rw [Finset.sum_comm]
      exact hd
    have hW : ∑ i ∈ I, ∑ j ∈ I, W i j =
        (∑ i ∈ I, ∑ j ∈ I, D i j) + (∑ i ∈ I, ∑ j ∈ I, D j i)
          - 2 * (∑ i ∈ I, ∑ j ∈ I, Q i j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hmi := (hm i hi).ne'
      have hmj := (hm j hj).ne'
      unfold W Q D
      rw [hs j hj i hi]
      field_simp
      <;> ring
    have hw : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, W i j := by
      refine Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj => ?_))
      by_cases h : i = j
      · simp [W, h]
      · exact mul_nonneg (mul_nonneg (mul_nonneg (hm i hi).le (hm j hj).le)
          (ho i hi j hj h)) (sq_nonneg _)
    rw [hd, ht] at hW
    change (∑ i ∈ I, ∑ j ∈ I, Q i j) = -(∑ i ∈ I, ∑ j ∈ I, W i j) / 2 ∧
      (∑ i ∈ I, ∑ j ∈ I, Q i j) ≤ 0
    constructor <;> linarith only [hw, hW]
