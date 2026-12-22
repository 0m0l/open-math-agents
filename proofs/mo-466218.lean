import OMAStatements.S_mo_466218

-- Problem: A stochastic matrix $B = \lambda(\lambda I - A)^{-1}$ such that $B-B^2$ has a non-negative diagonal
-- Upstream: formal-conjectures statements/mo-466218.lean:0 (declaration OMA.S_mo_466218.main)
-- Credit: @amtamaddon (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_466218.main := by
  intro n A hoff hrow t ht i
  unfold OMA.S_mo_466218.resolvent
  by_cases hdet : IsUnit (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det
  swap
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet]
    simp [sq]
  set B := t • (1 : Matrix (Fin n) (Fin n) ℝ) - A with hB
  set R := t • B⁻¹
  have hE : ∀ j k, t * R j k = t * (if j = k then 1 else 0) + ∑ l, A j l * (R l k - R j k) := by
    intro j k
    have h := congrFun (congrFun (show B * R = t • 1 by
      rw [Matrix.mul_smul, Matrix.mul_nonsing_inv _ hdet]) j) k
    simp [hB, sub_mul, Finset.sum_sub_distrib, Matrix.mul_apply, Matrix.one_apply] at h
    simp [mul_sub, ← Finset.sum_mul, hrow]
    linarith
  have hnn : ∀ k j, 0 ≤ R j k := by
    intro k j
    obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ (R · k) ⟨j, Finset.mem_univ j⟩
    have hs : 0 ≤ ∑ l, A m l * (R l k - R m k) := Finset.sum_nonneg fun l _ => by
      obtain rfl | hl := eq_or_ne m l
      · simp
      · exact mul_nonneg (hoff m l hl).le (sub_nonneg.2 (hm l (by simp)))
    have := hE m k
    split_ifs at this <;> nlinarith [hm j (by simp)]
  have hmax : ∀ k j, R j k ≤ R k k := by
    intro k j
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (R · k) ⟨j, Finset.mem_univ j⟩
    have hs : ∑ l, A m l * (R l k - R m k) ≤ 0 := Finset.sum_nonpos fun l _ => by
      obtain rfl | hl := eq_or_ne m l
      · simp
      · exact mul_nonpos_of_nonneg_of_nonpos (hoff m l hl).le (sub_nonpos.2 (hm l (by simp)))
    have := hE m k
    split_ifs at this with h
    · exact h ▸ hm j (by simp)
    · nlinarith [hm j (by simp), hnn k k]
  have hsum : ∑ j, R i j = 1 := by
    have h : ∑ k, (R * B) i k = ∑ k, (t • (1 : Matrix (Fin n) (Fin n) ℝ)) i k := by
      rw [Matrix.smul_mul, Matrix.nonsing_inv_mul _ hdet]
    simp only [Matrix.mul_apply] at h
    rw [Finset.sum_comm] at h
    simp [← Finset.mul_sum, hB, Matrix.one_apply, Finset.sum_sub_distrib, hrow] at h
    rwa [← Finset.sum_mul, mul_eq_right₀ ht.ne'] at h
  have : ∑ j, R i j * R j i ≤ ∑ j, R i j * R i i :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmax i j) (hnn j i)
  rw [← Finset.sum_mul, hsum] at this
  simp [sq, Matrix.mul_apply]
  linarith
