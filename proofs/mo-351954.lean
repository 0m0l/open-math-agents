import OMAStatements.S_mo_351954

open OMA.S_mo_351954 Metric Real

lemma m351954_const_reg (c : ℝ) : TorusCoeff (fun _ : P => c) := by
  exact ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩

def m351954_flat : Metric where
  E := fun _ => 1
  F := fun _ => 0
  G := fun _ => 1
  regE := m351954_const_reg 1
  regF := m351954_const_reg 0
  regG := m351954_const_reg 1
  pos := by
    intro p
    norm_num
  detPos := by
    intro p
    norm_num

noncomputable def m351954_wave (p : P) : ℝ :=
  2 + sin (2 * Real.pi * p.1)

lemma m351954_wave_reg : TorusCoeff m351954_wave := by
  refine ⟨?_, ?_, ?_⟩
  · unfold m351954_wave
    fun_prop
  · intro x y
    change 2 + sin (2 * Real.pi * (x + 1)) =
      2 + sin (2 * Real.pi * x)
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      sin_add_two_pi]
  · intro x y
    rfl

lemma m351954_wave_pos (p : P) : 0 < m351954_wave p := by
  have h := Real.neg_one_le_sin (2 * Real.pi * p.1)
  dsimp [m351954_wave]
  linarith

noncomputable def m351954_wave_metric : Metric where
  E := m351954_wave
  F := fun _ => 0
  G := m351954_wave
  regE := m351954_wave_reg
  regF := m351954_const_reg 0
  regG := m351954_wave_reg
  pos := m351954_wave_pos
  detPos := by
    intro p
    simpa using mul_pos (m351954_wave_pos p) (m351954_wave_pos p)

lemma m351954_dx_const (c : ℝ) (p : P) :
    dx (fun _ : P => c) p = 0 := by
  simp [dx]

lemma m351954_dy_const (c : ℝ) (p : P) :
    dy (fun _ : P => c) p = 0 := by
  simp [dy]

lemma m351954_wave_dx (p : P) :
    dx m351954_wave p = 2 * Real.pi * cos (2 * Real.pi * p.1) := by
  unfold dx m351954_wave
  change deriv (fun x : ℝ => 2 + sin (2 * Real.pi * x)) p.1 = _
  have h : HasDerivAt (fun x : ℝ => 2 + sin (2 * Real.pi * x))
      (cos (2 * Real.pi * p.1) * (2 * Real.pi)) p.1 := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id p.1).const_mul (2 * Real.pi)).sin).const_add 2
  rw [h.deriv]
  ring

lemma m351954_wave_dy (p : P) : dy m351954_wave p = 0 := by
  simp [dy, m351954_wave]

lemma m351954_flat_number : m351954_flat.number = 0 := by
  simp [number, density, XX, YY, XY,
    sharp, pair, m351954_flat, m351954_dx_const, m351954_dy_const]

lemma m351954_wave_density (p : P) :
    m351954_wave_metric.density p =
      -2 * Real.pi ^ 2 * (cos (2 * Real.pi * p.1)) ^ 2 := by
  simp [density, XX, YY, XY, sharp, pair,
    m351954_wave_metric, m351954_wave_dx, m351954_wave_dy,
    m351954_dx_const, m351954_dy_const,
    sqrt_mul_self (m351954_wave_pos p).le]
  field_simp [ne_of_gt (m351954_wave_pos p)]
  ring

lemma m351954_integral_cos_sq :
    (∫ x in (0 : ℝ)..1, (cos (2 * Real.pi * x)) ^ 2) = (1 : ℝ) / 2 := by
  let F : ℝ → ℝ := fun x =>
    x / 2 + sin (4 * Real.pi * x) / (8 * Real.pi)
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((cos (2 * Real.pi * x)) ^ 2) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => 4 * Real.pi * t) (4 * Real.pi) x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (4 * Real.pi)
    have hmain := ((hasDerivAt_id x).div_const 2).add
      (hlin.sin.div_const (8 * Real.pi))
    have hcoef :
        1 / 2 + cos (4 * Real.pi * x) * (4 * Real.pi) / (8 * Real.pi) =
          (cos (2 * Real.pi * x)) ^ 2 := by
      rw [show 4 * Real.pi * x = 2 * (2 * Real.pi * x) by ring,
        cos_two_mul]
      field_simp [ne_of_gt Real.pi_pos]
      ring
    rw [hcoef] at hmain
    have hfun :
        (fun t : ℝ => id t / 2) +
            (fun t : ℝ => sin (4 * Real.pi * t) / (8 * Real.pi)) = F := by
      funext t
      rfl
    rw [hfun] at hmain
    exact hmain
  have hInt : IntervalIntegrable (fun x => (cos (2 * Real.pi * x)) ^ 2)
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hInt
  rw [h]
  have hs : sin (4 * Real.pi) = 0 := by
    rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring,
      sin_add_two_pi, sin_two_pi]
  simp [F, hs]

lemma m351954_wave_number : m351954_wave_metric.number = -Real.pi ^ 2 := by
  rw [number]
  simp_rw [m351954_wave_density]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  rw [intervalIntegral.integral_const_mul, m351954_integral_cos_sq]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_351954.main := by
  refine ⟨m351954_flat, m351954_wave_metric, m351954_flat_number, ?_⟩
  rw [m351954_wave_number]
  exact neg_lt_zero.mpr (sq_pos_of_pos Real.pi_pos)
