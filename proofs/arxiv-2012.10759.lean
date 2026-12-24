import OMAStatements.S_arxiv_2012_10759

open OMA.S_arxiv_2012_10759

lemma key_deriv (c v : ℝ) (hc : 0 < c) (N : ℝ → ℝ) (N' : ℝ) (hN : HasDerivAt N N' 0) :
    HasDerivAt (fun a => N a / Real.sqrt (c^2 + (a*v)^2)^3) (N' / c^3) 0 := by
  have h1 : HasDerivAt (fun a : ℝ => c^2 + (a*v)^2) 0 0 := by
    have := (((hasDerivAt_id (0:ℝ)).mul_const v).pow 2).const_add (c^2)
    exact this.congr_deriv (by simp)
  have hne : (c^2 + ((0:ℝ)*v)^2) ≠ 0 := by positivity
  have h2 := (h1.sqrt hne).pow 3
  have hs : Real.sqrt (c^2 + ((0:ℝ)*v)^2) = c := by
    simp [Real.sqrt_sq hc.le]
  have hne2 : Real.sqrt (c^2 + ((0:ℝ)*v)^2) ^ 3 ≠ 0 := by rw [hs]; positivity
  have h3 := hN.div h2 hne2
  refine h3.congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [hs]
  field_simp
  ring

lemma sum_sin_zero (n k : ℕ) :
    ∑ j ∈ Finset.Ico 1 n, Real.sin (2 * k * halfAngle n j) / (2 * Real.sin (halfAngle n j))^3 = 0 := by
  set f : ℕ → ℝ := fun j => Real.sin (2 * k * halfAngle n j) / (2 * Real.sin (halfAngle n j))^3 with hf
  have h := Finset.sum_Ico_reflect f 1 (m := n) (n := n) (by omega)
  have e1 : n + 1 - n = 1 := by omega
  have e2 : n + 1 - 1 = n := by omega
  rw [e1, e2] at h
  have h2 : ∑ j ∈ Finset.Ico 1 n, f (n - j) = ∑ j ∈ Finset.Ico 1 n, -f j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hn : (n:ℝ) ≠ 0 := by
      have : 0 < n := by omega
      positivity
    have ha : halfAngle n (n - j) = Real.pi - halfAngle n j := by
      unfold halfAngle
      rw [Nat.cast_sub (by omega)]
      field_simp
    simp only [hf, ha, Real.sin_pi_sub]
    have : 2 * (k:ℝ) * (Real.pi - halfAngle n j) = (k:ℝ) * (2 * Real.pi) - 2 * k * halfAngle n j := by ring
    rw [this, Real.sin_nat_mul_two_pi_sub]
    ring
  rw [h2, Finset.sum_neg_distrib] at h
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_10759.main := by
  intro n k t i hn
  have hpos : ∀ j ∈ Finset.Ico 1 n, 0 < chord n j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    unfold chord halfAngle
    have : 0 < (n:ℝ) := by
      have : 0 < n := by omega
      positivity
    apply mul_pos two_pos
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (1:ℝ) ≤ j := by exact_mod_cast hj.1
      positivity
    · rw [div_lt_iff₀ this]
      have : (j:ℝ) < n := by exact_mod_cast hj.2
      nlinarith [Real.pi_pos]
  have hsum := HasDerivAt.fun_sum (u := Finset.Ico 1 n) (x := (0:ℝ))
    (A := fun j a => numerator n k j t a i /
      Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3)
    (A' := fun j => (if i = 2 then verticalDifference n k j t else 0) / chord n j ^ 3)
    (fun j hj => by
      apply key_deriv _ _ (hpos j hj)
      fin_cases i
      · simp [numerator]; exact hasDerivAt_const _ _
      · simp [numerator]; exact hasDerivAt_const _ _
      · simp [numerator]; exact (hasDerivAt_id 0).mul_const _ |>.congr_deriv (by simp))
  unfold verticalForce
  refine hsum.congr_deriv ?_
  fin_cases i
  · simp
  · simp
  · simp only [Fin.reduceFinMk, Fin.isValue, if_true]
    have hz := sum_sin_zero n k
    unfold sk
    rw [Finset.mul_sum, Finset.sum_mul]
    have : ∀ j ∈ Finset.Ico 1 n, verticalDifference n k j t / chord n j ^ 3 =
        1 / 4 * (Real.sin (k * halfAngle n j) ^ 2 / Real.sin (halfAngle n j) ^ 3) * Real.sin t
        - Real.cos t * (Real.sin (2 * k * halfAngle n j) / (2 * Real.sin (halfAngle n j))^3) := by
      intro j hj
      have hc := hpos j hj
      unfold chord at hc ⊢
      have hs : Real.sin (halfAngle n j) ≠ 0 := by intro h; rw [h] at hc; simp at hc
      unfold verticalDifference delay
      have e : 2 * (k:ℝ) * halfAngle n j = 2 * (k * halfAngle n j) := by ring
      rw [e, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul, Real.cos_sq']
      field_simp
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, hz]
    simp
