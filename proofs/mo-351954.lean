import OMAStatements.S_mo_351954

open OMA.S_mo_351954

namespace OMA.P_mo_351954

noncomputable def gg (x : ℝ) : ℝ := 2 + Real.sin (2 * Real.pi * x)

lemma gg_pos (x : ℝ) : 0 < gg x := by
  unfold gg
  have := Real.neg_one_le_sin (2 * Real.pi * x)
  linarith

lemma gg_cd : ContDiff ℝ ⊤ gg := by
  unfold gg
  fun_prop

lemma gg_per (x : ℝ) : gg (x + 1) = gg x := by
  unfold gg
  rw [mul_add, mul_one, Real.sin_add_two_pi]

lemma gg_deriv0 : deriv gg 0 = 2 * Real.pi := by
  have h : HasDerivAt gg (Real.cos (2 * Real.pi * 0) * (2 * Real.pi * 1)) 0 := by
    unfold gg
    exact ((hasDerivAt_id 0).const_mul (2 * Real.pi)).sin.const_add 2
  rw [h.deriv]
  simp

lemma const_coeff (c : ℝ) : TorusCoeff (fun _ => c) :=
  ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩

noncomputable def flat : Metric where
  E := fun _ => 1
  F := fun _ => 0
  G := fun _ => 1
  regE := const_coeff 1
  regF := const_coeff 0
  regG := const_coeff 1
  pos := fun _ => one_pos
  detPos := fun _ => by norm_num

noncomputable def bent : Metric where
  E := fun _ => 1
  F := fun _ => 0
  G := fun p => gg p.1
  regE := const_coeff 1
  regF := const_coeff 0
  regG := ⟨gg_cd.comp contDiff_fst, fun x _ => gg_per x, fun _ _ => rfl⟩
  pos := fun _ => one_pos
  detPos := fun p => by simpa using gg_pos p.1

lemma flat_density (p : P) : flat.density p = 0 := by
  simp [Metric.density, flat, Metric.XX, Metric.YY, Metric.XY, Metric.sharp, Metric.pair, dx, dy]

noncomputable def phi (x : ℝ) : ℝ := -(deriv gg x) ^ 2 / (4 * gg x) * Real.sqrt (gg x)

lemma bent_density (x y : ℝ) : bent.density (x, y) = phi x := by
  have h1 := (gg_pos x).ne'
  simp [Metric.density, bent, Metric.XX, Metric.YY, Metric.XY, Metric.sharp, Metric.pair, dx, dy, phi]
  field_simp
  ring

lemma phi_cont : Continuous phi := by
  have hd : Continuous (deriv gg) := gg_cd.continuous_deriv (by simp)
  have hg : Continuous gg := gg_cd.continuous
  unfold phi
  refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) ?_) (by fun_prop)
  intro x
  have := gg_pos x
  positivity

lemma phi_nonpos (x : ℝ) : phi x ≤ 0 := by
  unfold phi
  have := gg_pos x
  have : 0 ≤ (deriv gg x) ^ 2 / (4 * gg x) * Real.sqrt (gg x) := by positivity
  rw [neg_div, neg_mul]
  linarith

lemma phi_zero : phi 0 < 0 := by
  unfold phi
  rw [gg_deriv0]
  have := gg_pos 0
  have := Real.pi_pos
  have : 0 < (2 * Real.pi) ^ 2 / (4 * gg 0) * Real.sqrt (gg 0) := by
    have := Real.sqrt_pos.mpr (gg_pos 0)
    positivity
  rw [neg_div, neg_mul]
  linarith

end OMA.P_mo_351954

open OMA.P_mo_351954 in
theorem OMA.solution : type_of% @OMA.S_mo_351954.main := by
  refine ⟨flat, bent, ?_, ?_⟩
  · simp [Metric.number, flat_density]
  · have : bent.number = ∫ x in (0:ℝ)..1, phi x := by
      simp [Metric.number, bent_density]
    rw [this]
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := phi) (g := fun _ => (0:ℝ)) (a := 0) (b := 1) one_pos phi_cont.continuousOn
      continuousOn_const (fun x _ => phi_nonpos x) ⟨0, by simp, phi_zero⟩
    simpa using h
