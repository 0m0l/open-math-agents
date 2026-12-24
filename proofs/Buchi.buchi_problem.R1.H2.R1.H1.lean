import OMAReductions.R_Buchi_buchi_problem_R1_H2_R1

/-! Nonnegative square roots in a negative-shift run grow by integer
increments of at least two. The increments are strictly decreasing,
so the first increment is at least the run length. -/

theorem OMA.solution : OMA.R_Buchi_buchi_problem_R1_H2_R1.H1 := by
  intro M hM x a hx ha hall
  classical
  have roots : ∀ i : ℕ, ∃ y : ℤ, 0 ≤ y ∧ (i < M → y^2 = (x+(i:ℤ))^2+a) := by
    intro i
    by_cases hi : i < M
    · obtain ⟨r, hr⟩ := hall i (Finset.mem_range.mpr hi)
      refine ⟨|r|, abs_nonneg r, fun _ => ?_⟩
      rw [sq_abs]
      nlinarith
    · exact ⟨0, by omega, fun h => (hi h).elim⟩
  choose y yn ye using roots
  let d := fun i : ℕ => y (i+1) - y i
  have below (i : ℕ) (hi : i < M) : y i < x+(i:ℤ) := by
    by_contra! h
    have hsq := (sq_le_sq₀ (show 0 ≤ x+(i:ℤ) by positivity) (yn i)).2 h
    linarith [ye i hi]
  have diff_eq (i : ℕ) (hi : i+1 < M) :
      y (i+1)^2-y i^2 = 2*(x+(i:ℤ))+1 := by
    rw [ye (i+1) hi, ye i (by omega)]
    push_cast
    ring
  have diff_two (i : ℕ) (hi : i+1 < M) : 2 ≤ d i := by
    have hg : y i < y (i+1) := by
      by_contra! h
      have hsq := (sq_le_sq₀ (yn (i+1)) (yn i)).2 h
      have he := diff_eq i hi
      linarith [show (0 : ℤ) ≤ i by positivity]
    by_contra! h
    have he : y (i+1) = y i+1 := by dsimp [d] at h; omega
    have heq := diff_eq i hi
    rw [he] at heq
    nlinarith [below i (by omega)]
  have diff_decreases (i : ℕ) (hi : i+2 < M) : d (i+1) < d i := by
    by_contra! hh
    have hdi : 2 ≤ d i := diff_two i (by omega)
    have hle : y (i+1) + d i ≤ y (i+2) := by
      change y (i+1) - y i ≤ y (i+2) - y (i+1) at hh
      dsimp [d]
      omega
    have hsq := (sq_le_sq₀ (show 0 ≤ y (i+1)+d i by linarith [yn (i+1)]) (yn (i+2))).2 hle
    have h4 := (sq_le_sq₀ (show (0 : ℤ) ≤ 2 by norm_num) (show 0 ≤ d i by omega)).2 hdi
    have h0 := diff_eq i (by omega)
    have h1 := diff_eq (i+1) (by omega)
    push_cast at h1
    dsimp [d] at hsq h4
    nlinarith only [hsq, h4, h0, h1]
  have gap (j : ℕ) (hj : j+1 < M) : d j + (j:ℤ) ≤ d 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := diff_decreases j (by omega)
      have hprev := ih (by omega)
      push_cast
      omega
  have dlarge : (M:ℤ) ≤ d 0 := by
    have hj : M-2+1 < M := by omega
    have hg := gap (M-2) hj
    have ht := diff_two (M-2) hj
    omega
  have eq0 := diff_eq 0 (by omega)
  have hd0 : y 1 = y 0+d 0 := by simp [d]
  rw [hd0] at eq0
  push_cast at eq0
  have hmul := mul_nonneg (yn 0) (show 0 ≤ d 0 - ((M:ℤ)-1) by omega)
  have hdsq : 1 ≤ d 0 ^ 2 := by
    have h := (sq_le_sq₀ (show (0 : ℤ) ≤ 1 by norm_num) (show 0 ≤ d 0 by omega)).2 (show 1 ≤ d 0 by omega)
    simpa using h
  have hbound : ((M:ℤ)-1)*y 0 ≤ x := by nlinarith only [hmul, eq0, hdsq]
  have hnn : 0 ≤ ((M:ℤ)-1)*y 0 := mul_nonneg (by omega) (yn 0)
  have hh := (sq_le_sq₀ hnn hx.le).2 hbound
  rw [mul_pow, ye 0 (by omega)] at hh
  simpa using hh
