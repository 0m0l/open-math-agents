import OMAStatements.S_mo_406409
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406409.main := by
  intro n X v lam t hX hv ht0 ht1 heq
  classical
  set p : Fin n → ℝ := fun i => inner ℝ v (X i) with hp
  have hlam : lam = ∑ i, p i ^ 2 := by
    have h := congrArg (fun w => inner ℝ v w) heq
    simp only [inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq, hv] at h
    simp only [hp, sq]
    linarith
  have hp1 : ∀ i, p i ^ 2 ≤ 1 := by
    intro i
    have h := abs_real_inner_le_norm v (X i)
    rw [hv, hX, one_mul] at h
    have h2 := abs_le.1 h
    simp only [hp]
    nlinarith
  set A := Finset.univ.filter (fun i => t ≤ |p i|) with hA
  set B := Finset.univ.filter (fun i => ¬ t ≤ |p i|) with hB
  have hcard : (A.card : ℝ) + B.card = n := by
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => t ≤ |p i|)
      (fun _ => (1:ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at this
    exact this
  refine ⟨A.card, ?_, ?_, ?_⟩
  · rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [A, p]
  · rw [hlam]
    calc t ^ 2 * (A.card : ℝ) = ∑ i ∈ A, t ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ A, p i ^ 2 := Finset.sum_le_sum (fun i hi => by
          have h := (Finset.mem_filter.1 hi).2
          have := sq_abs (p i)
          nlinarith [abs_nonneg (p i)])
      _ ≤ ∑ i, p i ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)
  · rw [hlam, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => t ≤ |p i|)]
    have h1 : ∑ i ∈ A, p i ^ 2 ≤ A.card := by
      calc ∑ i ∈ A, p i ^ 2 ≤ ∑ i ∈ A, (1:ℝ) := Finset.sum_le_sum (fun i _ => hp1 i)
        _ = A.card := by simp
    have h2 : ∑ i ∈ B, p i ^ 2 ≤ t ^ 2 * B.card := by
      calc ∑ i ∈ B, p i ^ 2 ≤ ∑ i ∈ B, t ^ 2 := Finset.sum_le_sum (fun i hi => by
            have h := (Finset.mem_filter.1 hi).2
            push Not at h
            have := sq_abs (p i)
            nlinarith [abs_nonneg (p i)])
        _ = t ^ 2 * B.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hBc : (B.card : ℝ) = n - A.card := by linarith
    rw [hBc] at h2
    show ∑ i ∈ A, p i ^ 2 + ∑ i ∈ B, p i ^ 2 ≤ _
    linarith
