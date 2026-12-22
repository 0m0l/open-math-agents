import OMAStatements.S_mo_153567

section

private lemma hasDerivAt_coord {u : ℝ → Fin 3 → ℝ} {u' : Fin 3 → ℝ} {s : ℝ}
    (hu : HasDerivAt u u' s) (i : Fin 3) :
    HasDerivAt (fun t => u t i) (u' i) s := by
  simpa using (hasDerivAt_pi.mp hu i)

private lemma hasDerivAt_dot3 {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t => OMA.S_mo_153567.dot3 (u t) (v t))
      (OMA.S_mo_153567.dot3 u' (v s) + OMA.S_mo_153567.dot3 (u s) v') s := by
  unfold OMA.S_mo_153567.dot3
  have h0 := (hasDerivAt_coord hu 0).mul (hasDerivAt_coord hv 0)
  have h1 := (hasDerivAt_coord hu 1).mul (hasDerivAt_coord hv 1)
  have h2 := (hasDerivAt_coord hu 2).mul (hasDerivAt_coord hv 2)
  have hsum := (h0.add h1).add h2
  have heq :
      (u' 0 * v s 0 + u' 1 * v s 1 + u' 2 * v s 2) +
        (u s 0 * v' 0 + u s 1 * v' 1 + u s 2 * v' 2) =
      (u' 0 * v s 0 + u s 0 * v' 0 + (u' 1 * v s 1 + u s 1 * v' 1)) +
        (u' 2 * v s 2 + u s 2 * v' 2) := by ring
  rw [heq]
  exact hsum

private lemma dot3_comm (u v : Fin 3 → ℝ) :
    OMA.S_mo_153567.dot3 u v = OMA.S_mo_153567.dot3 v u := by
  unfold OMA.S_mo_153567.dot3
  ring

private lemma dot3_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    OMA.S_mo_153567.dot3 (c • u) v = c * OMA.S_mo_153567.dot3 u v := by
  unfold OMA.S_mo_153567.dot3
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma dot3_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    OMA.S_mo_153567.dot3 u (c • v) = c * OMA.S_mo_153567.dot3 u v := by
  unfold OMA.S_mo_153567.dot3
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma dot3_add_left (u v w : Fin 3 → ℝ) :
    OMA.S_mo_153567.dot3 (u + v) w = OMA.S_mo_153567.dot3 u w + OMA.S_mo_153567.dot3 v w := by
  unfold OMA.S_mo_153567.dot3
  simp only [Pi.add_apply]
  ring

private lemma dot3_add_right (u v w : Fin 3 → ℝ) :
    OMA.S_mo_153567.dot3 u (v + w) = OMA.S_mo_153567.dot3 u v + OMA.S_mo_153567.dot3 u w := by
  unfold OMA.S_mo_153567.dot3
  simp only [Pi.add_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_153567.main := by
  intro κ τ T N B hT hN hB hTT0 hNN0 hBB0 hTN0 hTB0 hNB0
  let f1 : ℝ → ℝ := fun t => OMA.S_mo_153567.dot3 (T t) (T t) - 1
  let f2 : ℝ → ℝ := fun t => OMA.S_mo_153567.dot3 (N t) (N t) - 1
  let f3 : ℝ → ℝ := fun t => OMA.S_mo_153567.dot3 (B t) (B t) - 1
  let f4 : ℝ → ℝ := fun t => OMA.S_mo_153567.dot3 (T t) (N t)
  let f5 : ℝ → ℝ := fun t => OMA.S_mo_153567.dot3 (T t) (B t)
  let f6 : ℝ → ℝ := fun t => OMA.S_mo_153567.dot3 (N t) (B t)
  let E : ℝ → ℝ := fun t =>
    f1 t * f1 t + f2 t * f2 t + f3 t * f3 t +
    2 * (f4 t * f4 t) + 2 * (f5 t * f5 t) + 2 * (f6 t * f6 t)
  have hE_deriv : ∀ t, HasDerivAt E 0 t := by
    intro t
    have hf1 : HasDerivAt f1 (2 * κ t * f4 t) t := by
      have h := (hasDerivAt_dot3 (hT t) (hT t)).sub_const 1
      have heq : 2 * κ t * f4 t =
          OMA.S_mo_153567.dot3 (κ t • N t) (T t) + OMA.S_mo_153567.dot3 (T t) (κ t • N t) := by
        dsimp only [f4]
        rw [dot3_smul_left, dot3_smul_right, dot3_comm (N t) (T t)]
        ring
      rw [heq]
      exact h
    have hf2 : HasDerivAt f2 (-2 * κ t * f4 t + 2 * τ t * f6 t) t := by
      have h := (hasDerivAt_dot3 (hN t) (hN t)).sub_const 1
      have heq : -2 * κ t * f4 t + 2 * τ t * f6 t =
          OMA.S_mo_153567.dot3 (-(κ t) • T t + τ t • B t) (N t) +
            OMA.S_mo_153567.dot3 (N t) (-(κ t) • T t + τ t • B t) := by
        dsimp only [f4, f6]
        rw [dot3_add_left, dot3_add_right, dot3_smul_left, dot3_smul_left,
          dot3_smul_right, dot3_smul_right, dot3_comm (N t) (T t), dot3_comm (B t) (N t)]
        ring
      rw [heq]
      exact h
    have hf3 : HasDerivAt f3 (-2 * τ t * f6 t) t := by
      have h := (hasDerivAt_dot3 (hB t) (hB t)).sub_const 1
      have heq : -2 * τ t * f6 t =
          OMA.S_mo_153567.dot3 (-(τ t) • N t) (B t) + OMA.S_mo_153567.dot3 (B t) (-(τ t) • N t) := by
        dsimp only [f6]
        rw [dot3_smul_left, dot3_smul_right, dot3_comm (B t) (N t)]
        ring
      rw [heq]
      exact h
    have hf4 : HasDerivAt f4 (κ t * (f2 t - f1 t) + τ t * f5 t) t := by
      have h := hasDerivAt_dot3 (hT t) (hN t)
      convert h using 1
      dsimp only [f1, f2, f5]
      rw [dot3_add_right, dot3_smul_left, dot3_smul_right, dot3_smul_right]
      ring
    have hf5 : HasDerivAt f5 (κ t * f6 t - τ t * f4 t) t := by
      have h := hasDerivAt_dot3 (hT t) (hB t)
      convert h using 1
      dsimp only [f4, f6]
      rw [dot3_smul_left, dot3_smul_right]
      ring
    have hf6 : HasDerivAt f6 (-κ t * f5 t + τ t * (f3 t - f2 t)) t := by
      have h := hasDerivAt_dot3 (hN t) (hB t)
      convert h using 1
      dsimp only [f2, f3, f5]
      rw [dot3_add_left, dot3_smul_left, dot3_smul_left, dot3_smul_right]
      ring
    have hsq1 := hf1.mul hf1
    have hsq2 := hf2.mul hf2
    have hsq3 := hf3.mul hf3
    have hsq4 := (hf4.mul hf4).const_mul 2
    have hsq5 := (hf5.mul hf5).const_mul 2
    have hsq6 := (hf6.mul hf6).const_mul 2
    have htot := ((((hsq1.add hsq2).add hsq3).add hsq4).add hsq5).add hsq6
    have heq : (0 : ℝ) =
        (((((2 * κ t * f4 t * f1 t + f1 t * (2 * κ t * f4 t)) +
          ((-2 * κ t * f4 t + 2 * τ t * f6 t) * f2 t + f2 t * (-2 * κ t * f4 t + 2 * τ t * f6 t))) +
          ((-2 * τ t * f6 t) * f3 t + f3 t * (-2 * τ t * f6 t))) +
          2 * ((κ t * (f2 t - f1 t) + τ t * f5 t) * f4 t + f4 t * (κ t * (f2 t - f1 t) + τ t * f5 t))) +
          2 * ((κ t * f6 t - τ t * f4 t) * f5 t + f5 t * (κ t * f6 t - τ t * f4 t))) +
          2 * ((-κ t * f5 t + τ t * (f3 t - f2 t)) * f6 t + f6 t * (-κ t * f5 t + τ t * (f3 t - f2 t))) := by
      ring
    rw [heq]
    exact htot
  have hE_const : ∀ s, E s = E 0 := by
    intro s
    exact is_const_of_deriv_eq_zero (fun t => (hE_deriv t).differentiableAt)
      (fun t => (hE_deriv t).deriv) s 0
  have hE0 : E 0 = 0 := by
    simp only [E, f1, f2, f3, f4, f5, f6, hTT0, hNN0, hBB0, hTN0, hTB0, hNB0]
    norm_num
  intro s
  have hEs : E s = 0 := by rw [hE_const s, hE0]
  have h1 : f1 s = 0 := by
    nlinarith [sq_nonneg (f1 s), sq_nonneg (f2 s), sq_nonneg (f3 s),
      sq_nonneg (f4 s), sq_nonneg (f5 s), sq_nonneg (f6 s)]
  have h2 : f2 s = 0 := by
    nlinarith [sq_nonneg (f1 s), sq_nonneg (f2 s), sq_nonneg (f3 s),
      sq_nonneg (f4 s), sq_nonneg (f5 s), sq_nonneg (f6 s)]
  have h3 : f3 s = 0 := by
    nlinarith [sq_nonneg (f1 s), sq_nonneg (f2 s), sq_nonneg (f3 s),
      sq_nonneg (f4 s), sq_nonneg (f5 s), sq_nonneg (f6 s)]
  have h4 : f4 s = 0 := by
    nlinarith [sq_nonneg (f1 s), sq_nonneg (f2 s), sq_nonneg (f3 s),
      sq_nonneg (f4 s), sq_nonneg (f5 s), sq_nonneg (f6 s)]
  have h5 : f5 s = 0 := by
    nlinarith [sq_nonneg (f1 s), sq_nonneg (f2 s), sq_nonneg (f3 s),
      sq_nonneg (f4 s), sq_nonneg (f5 s), sq_nonneg (f6 s)]
  have h6 : f6 s = 0 := by
    nlinarith [sq_nonneg (f1 s), sq_nonneg (f2 s), sq_nonneg (f3 s),
      sq_nonneg (f4 s), sq_nonneg (f5 s), sq_nonneg (f6 s)]
  refine ⟨?_, ?_, ?_, h4, h5, h6⟩
  · linarith [h1]
  · linarith [h2]
  · linarith [h3]

end
