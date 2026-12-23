import OMAStatements.S_mo_159493

namespace OMA_mo_159493_proof

private lemma deriv_sin_mul (c x : ℝ) :
    deriv (fun t : ℝ => Real.sin (c * t)) x = c * Real.cos (c * x) := by
  have h1 : HasDerivAt (fun t : ℝ => c * t) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (c * t)) (Real.cos (c * x) * c) x :=
    (Real.hasDerivAt_sin (c * x)).comp x h1
  simpa [mul_comm] using h2.deriv

private lemma deriv_cos_mul (c x : ℝ) :
    deriv (fun t : ℝ => Real.cos (c * t)) x = -(c * Real.sin (c * x)) := by
  have h1 : HasDerivAt (fun t : ℝ => c * t) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  have h2 : HasDerivAt (fun t : ℝ => Real.cos (c * t)) (-Real.sin (c * x) * c) x :=
    (Real.hasDerivAt_cos (c * x)).comp x h1
  simpa [mul_comm, neg_mul] using h2.deriv

private lemma deriv2_sin_mul_const (c C x : ℝ) :
    deriv (fun t : ℝ => deriv (fun t' : ℝ => Real.sin (c * t') * C) t) x =
      -(c ^ 2) * (Real.sin (c * x) * C) := by
  have h1 : (fun t : ℝ => deriv (fun t' : ℝ => Real.sin (c * t') * C) t) =
      fun t => (c * C) * Real.cos (c * t) := by
    ext t
    have hd : HasDerivAt (fun t' : ℝ => Real.sin (c * t') * C)
        ((Real.cos (c * t) * c) * C) t :=
      ((Real.hasDerivAt_sin (c * t)).comp t (by simpa using (hasDerivAt_id t).const_mul c)).mul_const C
    rw [hd.deriv]
    ring
  rw [h1]
  have hd2 : HasDerivAt (fun t : ℝ => (c * C) * Real.cos (c * t))
      ((c * C) * (-Real.sin (c * x) * c)) x :=
    ((Real.hasDerivAt_cos (c * x)).comp x (by simpa using (hasDerivAt_id x).const_mul c)).const_mul (c * C)
  rw [hd2.deriv]
  ring

private lemma deriv2_const_mul_sin (C d y : ℝ) :
    deriv (fun t : ℝ => deriv (fun t' : ℝ => C * Real.sin (d * t')) t) y =
      -(d ^ 2) * (C * Real.sin (d * y)) := by
  have h1 : (fun t : ℝ => deriv (fun t' : ℝ => C * Real.sin (d * t')) t) =
      fun t => (C * d) * Real.cos (d * t) := by
    ext t
    have hd : HasDerivAt (fun t' : ℝ => C * Real.sin (d * t'))
        (C * (Real.cos (d * t) * d)) t :=
      ((Real.hasDerivAt_sin (d * t)).comp t (by simpa using (hasDerivAt_id t).const_mul d)).const_mul C
    rw [hd.deriv]
    ring
  rw [h1]
  have hd2 : HasDerivAt (fun t : ℝ => (C * d) * Real.cos (d * t))
      ((C * d) * (-Real.sin (d * y) * d)) y :=
    ((Real.hasDerivAt_cos (d * y)).comp y (by simpa using (hasDerivAt_id y).const_mul d)).const_mul (C * d)
  rw [hd2.deriv]
  ring

end OMA_mo_159493_proof

theorem OMA.solution : type_of% @OMA.S_mo_159493.main := by
  intro a b ha hb
  let lam : ℕ → ℝ := fun k => (((k + 1 : ℕ) : ℝ) * Real.pi / a) ^ 2 + (Real.pi / b) ^ 2
  let u : ℕ → ℝ × ℝ → ℝ := fun k p =>
    Real.sin ((((k + 1 : ℕ) : ℝ) * Real.pi / a) * p.1) * Real.sin ((Real.pi / b) * p.2)
  refine ⟨lam, u, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [lam]
    have hlt : (((i + 1 : ℕ) : ℝ) * Real.pi / a) < (((j + 1 : ℕ) : ℝ) * Real.pi / a) := by
      have h1 : ((i + 1 : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_lt_add_right hij 1
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h1 Real.pi_pos) ha
    have hnn : 0 ≤ (((i + 1 : ℕ) : ℝ) * Real.pi / a) := by positivity
    have hsq : (((i + 1 : ℕ) : ℝ) * Real.pi / a) ^ 2 < (((j + 1 : ℕ) : ℝ) * Real.pi / a) ^ 2 :=
      pow_lt_pow_left₀ hlt hnn (by norm_num)
    linarith
  · intro M
    have hpos : 0 < Real.pi / a := div_pos Real.pi_pos ha
    obtain ⟨k, hk⟩ := exists_nat_gt (max M 1 / (Real.pi / a))
    refine ⟨k, ?_⟩
    dsimp only [lam]
    have hk1 : max M 1 / (Real.pi / a) < ((k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hmul : max M 1 < ((k + 1 : ℕ) : ℝ) * Real.pi / a := by
      have h := (div_lt_iff₀ hpos).mp hk1
      linarith [mul_div_assoc ((k + 1 : ℕ) : ℝ) Real.pi a]
    have hge1 : 1 < ((k + 1 : ℕ) : ℝ) * Real.pi / a := lt_of_le_of_lt (le_max_right M 1) hmul
    have hgeM : M < ((k + 1 : ℕ) : ℝ) * Real.pi / a := lt_of_le_of_lt (le_max_left M 1) hmul
    have hsq : ((k + 1 : ℕ) : ℝ) * Real.pi / a < (((k + 1 : ℕ) : ℝ) * Real.pi / a) ^ 2 := by
      nlinarith
    have hnn : 0 ≤ (Real.pi / b) ^ 2 := sq_nonneg _
    linarith
  · intro k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [lam]
      positivity
    · dsimp only [u]
      fun_prop
    · refine ⟨a / (2 * ((k + 1 : ℕ) : ℝ)), ⟨?_, ?_⟩, b / 2, ⟨by linarith, by linarith⟩, ?_⟩
      · positivity
      · have hgt : (1 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          linarith
        exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      · dsimp only [u]
        have hx : (((k + 1 : ℕ) : ℝ) * Real.pi / a) * (a / (2 * ((k + 1 : ℕ) : ℝ))) = Real.pi / 2 := by
          have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [ha.ne', hk0]
        have hy : (Real.pi / b) * (b / 2) = Real.pi / 2 := by
          field_simp [hb.ne']
        rw [hx, hy, Real.sin_pi_div_two]
        norm_num
    · intro y _
      dsimp only [u]
      constructor
      · simp
      · have hx : (((k + 1 : ℕ) : ℝ) * Real.pi / a) * a = ((k + 1 : ℕ) : ℝ) * Real.pi := by
          field_simp [ha.ne']
        rw [hx, Real.sin_nat_mul_pi, zero_mul]
    · intro x _
      dsimp only [u]
      constructor
      · simp
      · have hy : (Real.pi / b) * b = Real.pi := by
          field_simp [hb.ne']
        rw [hy, Real.sin_pi, mul_zero]
    · intro ⟨x, y⟩
      dsimp only [OMA.S_mo_159493.laplacian, u, lam]
      rw [OMA_mo_159493_proof.deriv2_sin_mul_const, OMA_mo_159493_proof.deriv2_const_mul_sin]
      ring
