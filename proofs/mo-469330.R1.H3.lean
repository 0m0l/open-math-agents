import OMAReductions.R_mo_469330_R1

open scoped BigOperators InnerProductSpace Matrix
open MeasureTheory Set

namespace MO469330H3Proof

open OMA.S_mo_469330

local instance : TopologicalSpace SL2 :=
  TopologicalSpace.induced (fun A : SL2 => (A : Matrix (Fin 2) (Fin 2) ℝ)) inferInstance

private noncomputable abbrev rot (t : ℝ) : SL2 := OMA.S_mo_469330.rotation t

/-! ### Section 1: Elementary `SL(2, ℝ)` Cartan decomposition and anti-involution `sigma` -/

private noncomputable def diagSL (r : ℝ) (hr : 0 < r) : SL2 :=
  ⟨!![r, 0; 0, r⁻¹], by
    rw [Matrix.det_fin_two]
    simp [mul_inv_cancel₀ hr.ne']⟩

private noncomputable def sigma (g : SL2) : SL2 :=
  ⟨!![g.1 0 0, -(g.1 1 0); -(g.1 0 1), g.1 1 1], by
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g.2
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith⟩

private lemma sl2_ext {g h : SL2}
    (h00 : g.1 0 0 = h.1 0 0) (h01 : g.1 0 1 = h.1 0 1)
    (h10 : g.1 1 0 = h.1 1 0) (h11 : g.1 1 1 = h.1 1 1) : g = h := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

private lemma sl2_mul_val (A B : SL2) (i j : Fin 2) :
    (A * B).1 i j = A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j := by
  change (A.1 * B.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sigma_mul (g h : SL2) : sigma (g * h) = sigma h * sigma g := by
  apply sl2_ext <;>
  · rw [sl2_mul_val]
    simp only [sigma, sl2_mul_val, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

private lemma sigma_rot (t : ℝ) : sigma (rot t) = rot t := by
  apply sl2_ext <;>
  · simp [sigma, rot, OMA.S_mo_469330.rotation]

private lemma sigma_diagSL (r : ℝ) (hr : 0 < r) : sigma (diagSL r hr) = diagSL r hr := by
  apply sl2_ext <;>
  · simp [sigma, diagSL]

private lemma rot_add (s t : ℝ) : rot (s + t) = rot s * rot t := by
  apply sl2_ext <;>
  · rw [sl2_mul_val]
    simp only [rot, OMA.S_mo_469330.rotation, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.cos_add, Real.sin_add]
    try ring

private lemma rot_zero : rot 0 = 1 := by
  apply sl2_ext <;> simp [rot, OMA.S_mo_469330.rotation]

private lemma rot_neg (t : ℝ) : rot (-t) = (rot t)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← rot_add, add_neg_cancel, rot_zero]

private lemma continuous_rot : Continuous rot := by
  rw [continuous_induced_rng]
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [Function.comp_def, rot, OMA.S_mo_469330.rotation, Matrix.SpecialLinearGroup.coe_mk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  · exact Real.continuous_cos
  · exact Real.continuous_sin.neg
  · exact Real.continuous_sin
  · exact Real.continuous_cos

private lemma cartan_decomp (g : SL2) :
    ∃ (α β r : ℝ) (hr : 0 < r), g = rot α * diagSL r hr * rot β := by
  set a := g.1 0 0
  set b := g.1 0 1
  set c := g.1 1 0
  set d := g.1 1 1
  have hdet : a * d - b * c = 1 := by
    change g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1
    rw [← Matrix.det_fin_two]
    exact g.2
  set u : ℂ := ⟨(a + d) / 2, (c - b) / 2⟩
  set v : ℂ := ⟨(a - d) / 2, (c + b) / 2⟩
  have hu_sq : ‖u‖ ^ 2 = ((a + d) / 2) ^ 2 + ((c - b) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [u, sq]
  have hv_sq : ‖v‖ ^ 2 = ((a - d) / 2) ^ 2 + ((c + b) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [v, sq]
  have hdiff : ‖u‖ ^ 2 - ‖v‖ ^ 2 = 1 := by
    rw [hu_sq, hv_sq]
    nlinarith [hdet]
  have hu_ge : 1 ≤ ‖u‖ := by
    nlinarith [norm_nonneg u, norm_nonneg v, hdiff]
  have hr : 0 < ‖u‖ + ‖v‖ := by linarith [norm_nonneg v]
  set r := ‖u‖ + ‖v‖
  have hr_def : r = ‖u‖ + ‖v‖ := rfl
  have hr_inv : (‖u‖ + ‖v‖)⁻¹ = ‖u‖ - ‖v‖ := by
    apply inv_eq_of_mul_eq_one_right
    have hmul : (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) = ‖u‖ ^ 2 - ‖v‖ ^ 2 := by ring
    exact hmul.trans hdiff
  set θ := u.arg
  set φ := v.arg
  set α := (θ + φ) / 2
  set β := (θ - φ) / 2
  have hab : α + β = θ := by ring
  have hsub : α - β = φ := by ring
  have huc : ‖u‖ * Real.cos θ = (a + d) / 2 := by
    have h := Complex.norm_mul_cos_arg u
    simp only [u] at h
    exact h
  have hus : ‖u‖ * Real.sin θ = (c - b) / 2 := by
    have h := Complex.norm_mul_sin_arg u
    simp only [u] at h
    exact h
  have hvc : ‖v‖ * Real.cos φ = (a - d) / 2 := by
    have h := Complex.norm_mul_cos_arg v
    simp only [v] at h
    exact h
  have hvs : ‖v‖ * Real.sin φ = (c + b) / 2 := by
    have h := Complex.norm_mul_sin_arg v
    simp only [v] at h
    exact h
  refine ⟨α, β, r, hr, ?_⟩
  apply sl2_ext
  · rw [sl2_mul_val, sl2_mul_val, sl2_mul_val]
    simp only [rot, OMA.S_mo_469330.rotation, diagSL, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hr_def, hr_inv, mul_zero, add_zero, zero_add]
    have h1 := Real.cos_add α β
    have h2 := Real.cos_sub α β
    rw [hab] at h1; rw [hsub] at h2
    change a = _
    linear_combination -huc - hvc + ‖u‖ * h1 + ‖v‖ * h2
  · rw [sl2_mul_val, sl2_mul_val, sl2_mul_val]
    simp only [rot, OMA.S_mo_469330.rotation, diagSL, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hr_def, hr_inv, mul_zero, add_zero, zero_add]
    have h1 := Real.sin_add α β
    have h2 := Real.sin_sub α β
    rw [hab] at h1; rw [hsub] at h2
    change b = _
    linear_combination hus - hvs - ‖u‖ * h1 + ‖v‖ * h2
  · rw [sl2_mul_val, sl2_mul_val, sl2_mul_val]
    simp only [rot, OMA.S_mo_469330.rotation, diagSL, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hr_def, hr_inv, mul_zero, add_zero, zero_add]
    have h1 := Real.sin_add α β
    have h2 := Real.sin_sub α β
    rw [hab] at h1; rw [hsub] at h2
    change c = _
    linear_combination -hus - hvs + ‖u‖ * h1 + ‖v‖ * h2
  · rw [sl2_mul_val, sl2_mul_val, sl2_mul_val]
    simp only [rot, OMA.S_mo_469330.rotation, diagSL, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hr_def, hr_inv, mul_zero, add_zero, zero_add]
    have h1 := Real.cos_add α β
    have h2 := Real.cos_sub α β
    rw [hab] at h1; rw [hsub] at h2
    change d = _
    linear_combination -huc + hvc + ‖u‖ * h1 - ‖v‖ * h2

/-! ### Section 2: Unitary action helpers, weight subspace `Wm`, and 1D projection `Pm` -/

section Rep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (ρ : SL2 →* (H ≃L[ℂ] H))

private lemma rho_mul (g h : SL2) (v : H) : ρ (g * h) v = ρ g (ρ h v) := by
  rw [map_mul]; rfl

private lemma rho_one (v : H) : ρ 1 v = v := by
  rw [map_one]; rfl

private lemma rho_apply_inv (g : SL2) (v : H) : ρ g (ρ g⁻¹ v) = v := by
  rw [← rho_mul, mul_inv_cancel, rho_one]

private lemma norm_rho (hiso : ∀ g, Isometry (ρ g)) (g : SL2) (v : H) :
    ‖ρ g v‖ = ‖v‖ := by
  have h := (hiso g).dist_eq v 0
  simpa [dist_zero_right] using h

private lemma inner_rho_rho (hiso : ∀ g, Isometry (ρ g)) (g : SL2) (u v : H) :
    ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ := by
  let L : H →ₗᵢ[ℂ] H :=
    { toLinearMap := (ρ g).toLinearMap
      norm_map' := fun x => norm_rho ρ hiso g x }
  exact L.inner_map_map u v

private lemma inner_rho_left (hiso : ∀ g, Isometry (ρ g)) (g : SL2) (u v : H) :
    ⟪ρ g u, v⟫_ℂ = ⟪u, ρ g⁻¹ v⟫_ℂ := by
  conv_lhs => rw [← rho_apply_inv ρ g v]
  exact inner_rho_rho ρ hiso g u (ρ g⁻¹ v)

private def Wm (m : ℤ) : Submodule ℂ H where
  carrier := {v : H | hasWeight ρ m v}
  zero_mem' := fun t => by simp
  add_mem' := fun {u v} hu hv t => by simp [hu t, hv t, smul_add]
  smul_mem' := fun c {v} hv t => by
    simp only [map_smul, hv t, smul_comm c]

private lemma isClosed_Wm (m : ℤ) : IsClosed (Wm ρ m : Set H) := by
  have hEq : (Wm ρ m : Set H) = ⋂ t : ℝ,
      {v : H | ρ (rot t) v = Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) • v} := by
    ext v; simp [Wm, hasWeight, rot]
  rw [hEq]
  refine isClosed_iInter fun t => ?_
  exact isClosed_eq (ρ (rot t)).continuous (continuous_const.smul continuous_id)

private lemma continuous_rot_orbit (hcont : Continuous fun p : SL2 × H => ρ p.1 p.2)
    (m : ℤ) (v : H) :
    Continuous fun t : ℝ =>
      Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) • ρ (rot t) v := by
  have hc1 : Continuous fun t : ℝ => Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) := by
    fun_prop
  have hc2 : Continuous fun t : ℝ => ρ (rot t) v :=
    hcont.comp (continuous_rot.prodMk continuous_const)
  exact hc1.smul hc2

private lemma intervalIntegrable_rot_orbit (hcont : Continuous fun p : SL2 × H => ρ p.1 p.2)
    (m : ℤ) (v : H) :
    IntervalIntegrable
      (fun t : ℝ => Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) • ρ (rot t) v)
      volume (0 : ℝ) (2 * Real.pi) :=
  (continuous_rot_orbit ρ hcont m v).intervalIntegrable 0 (2 * Real.pi)

private lemma periodic_rot_orbit (m : ℤ) (v : H) :
    Function.Periodic
      (fun t : ℝ => Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) • ρ (rot t) v)
      (2 * Real.pi) := by
  intro t
  dsimp only
  have hrot : rot (t + 2 * Real.pi) = rot t := by
    apply sl2_ext <;>
      simp [rot, OMA.S_mo_469330.rotation, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hexp : Complex.exp (-(m : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) := by
    push_cast
    have hsplit : -(m : ℂ) * (↑t + 2 * ↑Real.pi) * Complex.I =
        (-(m : ℂ) * ↑t * Complex.I) + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hrot, hexp]

variable [CompleteSpace H]

local instance completeSpace_Wm (m : ℤ) : CompleteSpace (Wm ρ m) :=
  (isClosed_Wm ρ m).completeSpace_coe

private noncomputable def projVal (m : ℤ) (v : H) : H :=
  ((2 * Real.pi : ℂ)⁻¹) •
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) • ρ (rot t) v

private lemma norm_exp_neg_mul_I (m : ℤ) (t : ℝ) :
    ‖Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
  have h : -(m : ℂ) * (t : ℂ) * Complex.I = ((-(m : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

omit [CompleteSpace H] in
private lemma norm_projVal_le (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (v : H) :
    ‖projVal ρ m v‖ ≤ ‖v‖ := by
  unfold projVal
  rw [norm_smul]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnorm_inv : ‖((2 * Real.pi : ℂ)⁻¹)‖ = (2 * Real.pi)⁻¹ := by
    have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [this, norm_inv, Complex.norm_real, Real.norm_of_nonneg h2pi.le]
  rw [hnorm_inv]
  have hint_le : ‖∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) • ρ (rot t) v‖ ≤
      ‖v‖ * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_
    rw [norm_smul, norm_exp_neg_mul_I, one_mul, norm_rho ρ hiso]
  rw [sub_zero, abs_of_pos h2pi] at hint_le
  calc (2 * Real.pi)⁻¹ *
        ‖∫ t in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) • ρ (rot t) v‖
      ≤ (2 * Real.pi)⁻¹ * (‖v‖ * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h2pi.le)
    _ = ‖v‖ := by field_simp [h2pi.ne']

private noncomputable def Pm (hcont : Continuous fun p : SL2 × H => ρ p.1 p.2)
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := projVal ρ m
      map_add' := fun u v => by
        unfold projVal
        have hu := intervalIntegrable_rot_orbit ρ hcont m u
        have hv := intervalIntegrable_rot_orbit ρ hcont m v
        simp_rw [map_add, smul_add]
        rw [intervalIntegral.integral_add hu hv, smul_add]
      map_smul' := fun c v => by
        unfold projVal
        simp_rw [map_smul, smul_comm _ c]
        rw [intervalIntegral.integral_smul, smul_comm]
        rfl }
    1 (fun v => by simpa using norm_projVal_le ρ hiso m v)

omit [CompleteSpace H] in
private lemma Pm_comp_rot (hcont : Continuous fun p : SL2 × H => ρ p.1 p.2)
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (s : ℝ) (v : H) :
    Pm ρ hcont hiso m (ρ (rot s) v) =
      Complex.exp ((m : ℂ) * (s : ℂ) * Complex.I) • Pm ρ hcont hiso m v := by
  change projVal ρ m (ρ (rot s) v) = Complex.exp ((m : ℂ) * (s : ℂ) * Complex.I) • projVal ρ m v
  unfold projVal
  have hper := periodic_rot_orbit ρ m v
  have hshift := hper.intervalIntegral_add_eq (t := s) (s := 0)
  rw [zero_add] at hshift
  have hcomp := intervalIntegral.integral_comp_add_right
    (f := fun t : ℝ => Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) • ρ (rot t) v)
    (a := 0) (b := 2 * Real.pi) s
  rw [zero_add, add_comm (2 * Real.pi) s, hshift] at hcomp
  have hrew : (fun t : ℝ =>
      Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) • ρ (rot t) (ρ (rot s) v)) =
      (fun t : ℝ => Complex.exp ((m : ℂ) * (s : ℂ) * Complex.I) •
        (Complex.exp (-(m : ℂ) * ((t + s : ℝ) : ℂ) * Complex.I) •
          ρ (rot (t + s)) v)) := by
    funext t
    rw [← rho_mul, ← rot_add, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [hrew, intervalIntegral.integral_smul, hcomp, smul_comm]

private lemma Pm_mem_Wm (hcont : Continuous fun p : SL2 × H => ρ p.1 p.2)
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (v : H) :
    Pm ρ hcont hiso m v ∈ Wm ρ m := by
  intro s
  have hint := intervalIntegrable_rot_orbit ρ hcont m v
  have hpull : ρ (rot s) (Pm ρ hcont hiso m v) =
      Pm ρ hcont hiso m (ρ (rot s) v) := by
    change ρ (rot s) (projVal ρ m v) = projVal ρ m (ρ (rot s) v)
    unfold projVal
    rw [map_smul]
    change ((2 * Real.pi : ℂ)⁻¹) • (ρ (rot s)).toContinuousLinearMap _ = _
    rw [← (ρ (rot s)).toContinuousLinearMap.intervalIntegral_comp_comm hint]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    change ρ (rot s) (Complex.exp _ • ρ (rot t) v) = _
    rw [map_smul, ← rho_mul, ← rot_add, add_comm s t, rot_add, rho_mul]
  exact hpull.trans (Pm_comp_rot ρ hcont hiso m s v)

private lemma inner_Pm_right (hcont : Continuous fun p : SL2 × H => ρ p.1 p.2)
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) {v : H} (hv : v ∈ Wm ρ m) (u : H) :
    ⟪v, Pm ρ hcont hiso m u⟫_ℂ = ⟪v, u⟫_ℂ := by
  change ⟪v, projVal ρ m u⟫_ℂ = ⟪v, u⟫_ℂ
  unfold projVal
  rw [inner_smul_right]
  have hint := intervalIntegrable_rot_orbit ρ hcont m u
  have hpull := (innerSL ℂ v).intervalIntegral_comp_comm hint
  change ((2 * Real.pi : ℂ)⁻¹) * innerSL ℂ v _ = _
  rw [← hpull]
  have hconst : (fun t : ℝ =>
      innerSL ℂ v (Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) • ρ (rot t) u)) =
      fun _ => ⟪v, u⟫_ℂ := by
    funext t
    change ⟪v, Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) • ρ (rot t) u⟫_ℂ = _
    rw [inner_smul_right]
    have hrot : ⟪v, ρ (rot t) u⟫_ℂ = ⟪ρ (rot (-t)) v, u⟫_ℂ := by
      have h1 := inner_rho_left ρ hiso (rot (-t)) v u
      conv_rhs at h1 => rw [rot_neg, inv_inv]
      exact h1.symm
    rw [hrot, hv (-t), inner_smul_left]
    have hconj : (starRingEnd ℂ) (Complex.exp ((m : ℂ) * ((-t : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]
      congr 1
      simp
    rw [hconj, ← mul_assoc, ← Complex.exp_add]
    have h0 : -(m : ℂ) * (t : ℂ) * Complex.I + (m : ℂ) * (t : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  rw [hconst, intervalIntegral.integral_const, sub_zero]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
  rw [Complex.real_smul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]

private lemma inner_Pm_left (hcont : Continuous fun p : SL2 × H => ρ p.1 p.2)
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (u : H) {v : H} (hv : v ∈ Wm ρ m) :
    ⟪Pm ρ hcont hiso m u, v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [← inner_conj_symm, inner_Pm_right ρ hcont hiso m hv u, inner_conj_symm]

/-! ### Section 3: Compressed operators `Tg` on `Wm ρ m` — commutative, `*`-closed, irreducible -/

private noncomputable def Tg (hcont : Continuous fun p : SL2 × H => ρ p.1 p.2)
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (g : SL2) :
    Wm ρ m →L[ℂ] Wm ρ m :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨Pm ρ hcont hiso m (ρ g u.1), Pm_mem_Wm ρ hcont hiso m _⟩
      map_add' := fun u v => Subtype.ext (by simp [map_add])
      map_smul' := fun c u => Subtype.ext (by simp [map_smul]) }
    1 (fun u => by
      change ‖Pm ρ hcont hiso m (ρ g u.1)‖ ≤ 1 * ‖u.1‖
      rw [one_mul]
      calc ‖Pm ρ hcont hiso m (ρ g u.1)‖
          ≤ ‖ρ g u.1‖ := norm_projVal_le ρ hiso m _
        _ = ‖u.1‖ := norm_rho ρ hiso g u.1)

private lemma Tg_sigma (hcont : Continuous fun p : SL2 × H => ρ p.1 p.2)
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (g : SL2) :
    Tg ρ hcont hiso m (sigma g) = Tg ρ hcont hiso m g := by
  obtain ⟨α, β, r, hr, rfl⟩ := cartan_decomp g
  ext u
  have hsig : sigma (rot α * diagSL r hr * rot β) =
      rot β * diagSL r hr * rot α := by
    rw [sigma_mul, sigma_mul, sigma_rot, sigma_rot, sigma_diagSL, mul_assoc]
  change Pm ρ hcont hiso m (ρ (sigma (rot α * diagSL r hr * rot β)) u.1) =
    Pm ρ hcont hiso m (ρ (rot α * diagSL r hr * rot β) u.1)
  rw [hsig, rho_mul, rho_mul, rho_mul, rho_mul,
    u.2 α, u.2 β, map_smul, map_smul, map_smul, map_smul,
    Pm_comp_rot ρ hcont hiso m β, Pm_comp_rot ρ hcont hiso m α,
    map_smul, smul_smul, mul_comm]

private lemma Tg_mul_comm (hcont : Continuous fun p : SL2 × H => ρ p.1 p.2)
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (g h : SL2) :
    Commute (Tg ρ hcont hiso m g) (Tg ρ hcont hiso m h) := by
  have expand : ∀ (a b : SL2) (u : Wm ρ m),
      (Tg ρ hcont hiso m a (Tg ρ hcont hiso m b u)).1 =
      ((2 * Real.pi : ℂ)⁻¹) •
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) •
            (Tg ρ hcont hiso m (a * rot t * b) u).1 := by
    intro a b u
    let L : H →L[ℂ] H := (Pm ρ hcont hiso m).comp (ρ a).toContinuousLinearMap
    have hint := intervalIntegrable_rot_orbit ρ hcont m (ρ b u.1)
    change L (projVal ρ m (ρ b u.1)) = _
    unfold projVal
    rw [map_smul, ← L.intervalIntegral_comp_comm hint]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    change Pm ρ hcont hiso m (ρ a (Complex.exp _ • ρ (rot t) (ρ b u.1))) =
      Complex.exp _ • Pm ρ hcont hiso m (ρ (a * rot t * b) u.1)
    rw [map_smul, map_smul, mul_assoc, rho_mul, rho_mul]
  change Tg ρ hcont hiso m g * Tg ρ hcont hiso m h =
    Tg ρ hcont hiso m h * Tg ρ hcont hiso m g
  ext u
  change (Tg ρ hcont hiso m g (Tg ρ hcont hiso m h u)).1 =
    (Tg ρ hcont hiso m h (Tg ρ hcont hiso m g u)).1
  rw [expand g h u]
  have hcongr : (fun t : ℝ =>
      Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) •
        (Tg ρ hcont hiso m (g * rot t * h) u).1) =
      (fun t : ℝ =>
      Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) •
        (Tg ρ hcont hiso m (sigma h * rot t * sigma g) u).1) := by
    funext t
    have hsig : sigma (g * rot t * h) = sigma h * rot t * sigma g := by
      rw [sigma_mul, sigma_mul, sigma_rot, mul_assoc]
    have hEq := congrArg (fun T : Wm ρ m →L[ℂ] Wm ρ m => (T u).1)
      (Tg_sigma ρ hcont hiso m (g * rot t * h))
    rw [hsig] at hEq
    rw [hEq]
  rw [hcongr, ← expand (sigma h) (sigma g) u,
    Tg_sigma ρ hcont hiso m h, Tg_sigma ρ hcont hiso m g]

private lemma star_Tg (hcont : Continuous fun p : SL2 × H => ρ p.1 p.2)
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (g : SL2) :
    star (Tg ρ hcont hiso m g) = Tg ρ hcont hiso m g⁻¹ := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  change ⟪(ContinuousLinearMap.adjoint (Tg ρ hcont hiso m g)) u, v⟫_ℂ =
    ⟪Tg ρ hcont hiso m g⁻¹ u, v⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪u.1, Pm ρ hcont hiso m (ρ g v.1)⟫_ℂ = ⟪Pm ρ hcont hiso m (ρ g⁻¹ u.1), v.1⟫_ℂ
  rw [inner_Pm_right ρ hcont hiso m u.2, inner_Pm_left ρ hcont hiso m _ v.2]
  have h1 := inner_rho_left ρ hiso g⁻¹ u.1 v.1
  rw [inv_inv] at h1
  exact h1.symm

private lemma irred_Wm (hcont : Continuous fun p : SL2 × H => ρ p.1 p.2)
    (hirr : irreducible ρ) (hiso : ∀ g, Isometry (ρ g)) (m : ℤ)
    (W : Submodule ℂ (Wm ρ m)) (hWclosed : IsClosed (W : Set (Wm ρ m)))
    (hWinv : ∀ g : SL2, ∀ u ∈ W, Tg ρ hcont hiso m g u ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  have : CompleteSpace W := hWclosed.completeSpace_coe
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [Submodule.eq_top_iff']
    have hne : ∃ u : Wm ρ m, u ∈ W ∧ u ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      ext u
      simp only [Submodule.mem_bot]
      exact ⟨h u, fun hu => hu ▸ W.zero_mem⟩
    rcases hne with ⟨u₀, hu₀W, hu₀ne⟩
    have hOrth : Wᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hperp_orbit : ∀ g : SL2, ⟪v.1, ρ g u₀.1⟫_ℂ = 0 := by
        intro g
        have h1 : ⟪v, Tg ρ hcont hiso m g u₀⟫_ℂ = 0 := by
          have := (Submodule.mem_orthogonal W v).mp hv (Tg ρ hcont hiso m g u₀) (hWinv g u₀ hu₀W)
          rw [← inner_conj_symm, this, map_zero]
        change ⟪v.1, Pm ρ hcont hiso m (ρ g u₀.1)⟫_ℂ = 0 at h1
        rwa [inner_Pm_right ρ hcont hiso m v.2] at h1
      let U : Submodule ℂ H :=
        (Submodule.span ℂ (Set.range fun g : SL2 => ρ g u₀.1)).topologicalClosure
      have hUclosed : IsClosed (U : Set H) := Submodule.isClosed_topologicalClosure _
      have hUinv : ∀ g : SL2, ∀ x ∈ U, ρ g x ∈ U := by
        intro g
        have hspan : Submodule.span ℂ (Set.range fun h : SL2 => ρ h u₀.1) ≤
            U.comap (ρ g).toLinearMap := by
          rw [Submodule.span_le]
          rintro _ ⟨h, rfl⟩
          change ρ g (ρ h u₀.1) ∈ U
          rw [← rho_mul]
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g * h, rfl⟩)
        have hcl : IsClosed ((U.comap (ρ g).toLinearMap : Submodule ℂ H) : Set H) :=
          hUclosed.preimage (ρ g).continuous
        have hle : U ≤ U.comap (ρ g).toLinearMap :=
          Submodule.topologicalClosure_minimal _ hspan hcl
        exact fun x hx => hle hx
      have hUne : U ≠ ⊥ := by
        intro hUbot
        have hmem : u₀.1 ∈ U := by
          have : u₀.1 = ρ 1 u₀.1 := (rho_one ρ u₀.1).symm
          rw [this]
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, rfl⟩)
        rw [hUbot, Submodule.mem_bot] at hmem
        exact hu₀ne (Subtype.ext hmem)
      have hUtop : U = ⊤ := (hirr U hUclosed hUinv).resolve_left hUne
      have hker : U ≤ (innerSL ℂ v.1).ker := by
        apply Submodule.topologicalClosure_minimal
        · rw [Submodule.span_le]
          rintro _ ⟨g, rfl⟩
          exact hperp_orbit g
        · exact (innerSL ℂ v.1).isClosed_ker
      have hv_mem : v.1 ∈ (innerSL ℂ v.1).ker := hker (hUtop.symm ▸ Submodule.mem_top)
      have hv0 : ⟪v.1, v.1⟫_ℂ = 0 := hv_mem
      exact Subtype.ext (inner_self_eq_zero.mp hv0)
    intro x
    have hxx : x ∈ Wᗮᗮ := by
      rw [hOrth]
      intro y hy
      rw [Submodule.mem_bot] at hy
      simp [hy]
    rwa [Submodule.orthogonal_orthogonal] at hxx

/-! ### Section 4: `cfc` bump-function Schur lemma on an abstract Hilbert space → `dim Wm ≤ 1` -/

section AbstractSchur

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]

private lemma scalar_of_selfAdjoint_comm_gen
    (F : SL2 → (E →L[ℂ] E))
    (hirrE : ∀ W : Submodule ℂ E, IsClosed (W : Set E) →
      (∀ g : SL2, ∀ u ∈ W, F g u ∈ W) → W = ⊥ ∨ W = ⊤)
    (B : E →L[ℂ] E) (hsa : IsSelfAdjoint B)
    (hcomm : ∀ g : SL2, Commute B (F g)) :
    ∃ c : ℝ, B = algebraMap ℝ (E →L[ℂ] E) c := by
  have hne : (spectrum ℝ B).Nonempty :=
    ContinuousFunctionalCalculus.spectrum_nonempty B hsa
  rcases hne with ⟨mu1, hmu1⟩
  refine ⟨mu1, ?_⟩
  have hsing : ∀ mu2 ∈ spectrum ℝ B, mu2 = mu1 := by
    intro mu2 hmu2
    by_contra hne12
    set δ : ℝ := |mu2 - mu1| / 2
    have hδ_def : δ = |mu2 - mu1| / 2 := rfl
    have hδ : 0 < δ := by
      have : 0 < |mu2 - mu1| := abs_pos.mpr (sub_ne_zero.mpr hne12)
      linarith
    let φ₁ : ℝ → ℝ := fun t => max 0 (1 - |t - mu1| / δ)
    let φ₂ : ℝ → ℝ := fun t => max 0 (1 - |t - mu2| / δ)
    have hc₁ : Continuous φ₁ := by fun_prop
    have hc₂ : Continuous φ₂ := by fun_prop
    have hφ₁_val : φ₁ mu1 = 1 := by simp [φ₁]
    have hφ₂_val : φ₂ mu2 = 1 := by simp [φ₂]
    have hprod0 : (fun t => φ₁ t * φ₂ t) = 0 := by
      funext t
      change max 0 (1 - |t - mu1| / δ) * max 0 (1 - |t - mu2| / δ) = 0
      by_cases h1 : |t - mu1| < δ
      · have h2 : δ ≤ |t - mu2| := by
          have htri : |mu2 - mu1| ≤ |mu2 - t| + |t - mu1| := by
            simpa [sub_add_sub_cancel] using abs_add_le (mu2 - t) (t - mu1)
          rw [abs_sub_comm mu2 t] at htri
          linarith
        have hdiv : 1 ≤ |t - mu2| / δ := (one_le_div hδ).mpr h2
        have hle : 1 - |t - mu2| / δ ≤ 0 := by linarith
        simp [max_eq_left hle]
      · push Not at h1
        have hdiv : 1 ≤ |t - mu1| / δ := (one_le_div hδ).mpr h1
        have hle : 1 - |t - mu1| / δ ≤ 0 := by linarith
        simp [max_eq_left hle]
    let Q₁ : E →L[ℂ] E := cfc φ₁ B
    let Q₂ : E →L[ℂ] E := cfc φ₂ B
    have hQ₁_ne : Q₁ ≠ 0 := by
      intro h0
      have hspec := cfc_map_spectrum φ₁ B hsa hc₁.continuousOn
      rw [show cfc φ₁ B = Q₁ from rfl, h0, spectrum.zero_eq] at hspec
      have hmem : (1 : ℝ) ∈ ({0} : Set ℝ) := by
        rw [hspec]
        exact ⟨mu1, hmu1, hφ₁_val⟩
      simp at hmem
    have hQ₂_ne : Q₂ ≠ 0 := by
      intro h0
      have hspec := cfc_map_spectrum φ₂ B hsa hc₂.continuousOn
      rw [show cfc φ₂ B = Q₂ from rfl, h0, spectrum.zero_eq] at hspec
      have hmem : (1 : ℝ) ∈ ({0} : Set ℝ) := by
        rw [hspec]
        exact ⟨mu2, hmu2, hφ₂_val⟩
      simp at hmem
    have hQ₁Q₂ : Q₁ * Q₂ = 0 := by
      change cfc φ₁ B * cfc φ₂ B = 0
      rw [← cfc_mul φ₁ φ₂ B hc₁.continuousOn hc₂.continuousOn, hprod0, cfc_zero]
    have hQ₁_comm : ∀ g : SL2, Commute Q₁ (F g) := fun g =>
      Commute.cfc (hcomm g) (by rw [hsa.star_eq]; exact hcomm g) φ₁
    have hker_inv : ∀ g : SL2, ∀ u ∈ Q₁.ker, F g u ∈ Q₁.ker := by
      intro g u hu
      change Q₁ (F g u) = 0
      have hcg := congrArg (fun T : E →L[ℂ] E => T u) (hQ₁_comm g)
      change Q₁ (F g u) = F g (Q₁ u) at hcg
      rw [hcg, show Q₁ u = 0 from hu, map_zero]
    rcases hirrE Q₁.ker Q₁.isClosed_ker hker_inv with hbot | htop
    · apply hQ₂_ne
      apply ContinuousLinearMap.ext
      intro x
      have hmem : Q₂ x ∈ Q₁.ker := by
        change Q₁ (Q₂ x) = 0
        exact congrArg (fun T : E →L[ℂ] E => T x) hQ₁Q₂
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    · apply hQ₁_ne
      apply ContinuousLinearMap.ext
      intro x
      have hmem : x ∈ Q₁.ker := htop.symm ▸ Submodule.mem_top
      exact hmem
  have heq : Set.EqOn id (fun _ => mu1) (spectrum ℝ B) := fun t ht => hsing t ht
  calc B = cfc id B := (cfc_id ℝ B hsa).symm
    _ = cfc (fun _ => mu1) B := cfc_congr heq
    _ = algebraMap ℝ (E →L[ℂ] E) mu1 := cfc_const mu1 B hsa

private lemma eq_smul_one_gen
    (F : SL2 → (E →L[ℂ] E))
    (hirrE : ∀ W : Submodule ℂ E, IsClosed (W : Set E) →
      (∀ g : SL2, ∀ u ∈ W, F g u ∈ W) → W = ⊥ ∨ W = ⊤)
    (hcommF : ∀ g h : SL2, Commute (F g) (F h))
    (hstarF : ∀ g : SL2, star (F g) = F g⁻¹)
    (g : SL2) :
    ∃ z : ℂ, F g = z • (1 : E →L[ℂ] E) := by
  let T := F g
  let T' := F g⁻¹
  have hstarT : star T = T' := hstarF g
  have hstarT' : star T' = T := by
    simpa [T, T'] using hstarF g⁻¹
  let S : E →L[ℂ] E := ((2 : ℂ)⁻¹) • (T + T')
  let A : E →L[ℂ] E := (-(Complex.I / 2)) • (T - T')
  have hS_sa : IsSelfAdjoint S := by
    change star (((2 : ℂ)⁻¹) • (T + T')) = ((2 : ℂ)⁻¹) • (T + T')
    rw [star_smul, star_add, hstarT, hstarT', add_comm T' T]
    congr 1
    simp
  have hA_sa : IsSelfAdjoint A := by
    change star ((-(Complex.I / 2)) • (T - T')) = (-(Complex.I / 2)) • (T - T')
    rw [star_smul, star_sub, hstarT, hstarT']
    rw [show star (-(Complex.I / 2)) = Complex.I / 2 by simp; ring]
    rw [← neg_sub T T', smul_neg, neg_smul]
  have hS_comm : ∀ h : SL2, Commute S (F h) := fun h => by
    have c1 := hcommF g h
    have c2 := hcommF g⁻¹ h
    exact (c1.add_left c2).smul_left _
  have hA_comm : ∀ h : SL2, Commute A (F h) := fun h => by
    have c1 := hcommF g h
    have c2 := hcommF g⁻¹ h
    exact (c1.sub_left c2).smul_left _
  obtain ⟨α, hα⟩ := scalar_of_selfAdjoint_comm_gen F hirrE S hS_sa hS_comm
  obtain ⟨β, hβ⟩ := scalar_of_selfAdjoint_comm_gen F hirrE A hA_sa hA_comm
  refine ⟨(α : ℂ) + Complex.I * (β : ℂ), ?_⟩
  have hdecomp : T = S + Complex.I • A := by
    apply ContinuousLinearMap.ext
    intro x
    change T x = (2 : ℂ)⁻¹ • (T x + T' x) + Complex.I • (-(Complex.I / 2)) • (T x - T' x)
    rw [smul_smul]
    have hcoeff : Complex.I * -(Complex.I / 2) = (2 : ℂ)⁻¹ := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(1 / 2 : ℂ) * hI
    rw [hcoeff, smul_add, smul_sub]
    have hhalf : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
    calc T x = ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • T x := by rw [hhalf, one_smul]
      _ = (2 : ℂ)⁻¹ • T x + (2 : ℂ)⁻¹ • T x := add_smul _ _ _
      _ = (2 : ℂ)⁻¹ • T x + (2 : ℂ)⁻¹ • T' x + ((2 : ℂ)⁻¹ • T x - (2 : ℂ)⁻¹ • T' x) := by abel
  change T = ((α : ℂ) + Complex.I * (β : ℂ)) • (1 : E →L[ℂ] E)
  rw [hdecomp, hα, hβ]
  apply ContinuousLinearMap.ext
  intro x
  simp [Algebra.algebraMap_eq_smul_one, Complex.coe_smul, add_smul, mul_smul]

end AbstractSchur

private lemma Tg_eq_smul_one
    (hcont : Continuous fun p : SL2 × H => ρ p.1 p.2)
    (hirr : irreducible ρ) (hiso : ∀ g, Isometry (ρ g)) (m : ℤ)
    [Nontrivial (Wm ρ m)] (g : SL2) :
    ∃ z : ℂ, Tg ρ hcont hiso m g = z • (1 : Wm ρ m →L[ℂ] Wm ρ m) :=
  eq_smul_one_gen (E := Wm ρ m) (Tg ρ hcont hiso m)
    (irred_Wm ρ hcont hirr hiso m) (Tg_mul_comm ρ hcont hiso m) (star_Tg ρ hcont hiso m) g

end Rep

end MO469330H3Proof

theorem OMA.solution : OMA.R_mo_469330_R1.H3 := by
  intro H _ _ _ ρ hcont hirr hiso m _
  refine ⟨2, ?_⟩
  rintro ⟨v, hv_li, hv_wt⟩
  let u₀ : MO469330H3Proof.Wm ρ m := ⟨v 0, hv_wt 0⟩
  let u₁ : MO469330H3Proof.Wm ρ m := ⟨v 1, hv_wt 1⟩
  have hu₀_ne : u₀ ≠ 0 := fun h => hv_li.ne_zero 0 (congrArg Subtype.val h)
  have : Nontrivial (MO469330H3Proof.Wm ρ m) := ⟨⟨u₀, 0, hu₀_ne⟩⟩
  let L : Submodule ℂ (MO469330H3Proof.Wm ρ m) := Submodule.span ℂ {u₀}
  have : CompleteSpace (MO469330H3Proof.Wm ρ m) :=
    (MO469330H3Proof.isClosed_Wm ρ m).completeSpace_coe
  have hLclosed : IsClosed (L : Set (MO469330H3Proof.Wm ρ m)) :=
    L.closed_of_finiteDimensional
  have hLinv : ∀ g : OMA.S_mo_469330.SL2, ∀ u ∈ L,
      MO469330H3Proof.Tg ρ hcont hiso m g u ∈ L := by
    intro g u hu
    obtain ⟨z, hz⟩ := MO469330H3Proof.Tg_eq_smul_one ρ hcont hirr hiso m g
    rw [hz]
    exact L.smul_mem z hu
  have hLne : L ≠ ⊥ := by
    intro hbot
    have hmem : u₀ ∈ L := Submodule.subset_span (Set.mem_singleton u₀)
    rw [hbot, Submodule.mem_bot] at hmem
    exact hu₀_ne hmem
  have hLtop : L = ⊤ :=
    (MO469330H3Proof.irred_Wm ρ hcont hirr hiso m L hLclosed hLinv).resolve_left hLne
  have hu₁_mem : u₁ ∈ L := hLtop.symm ▸ Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hu₁_mem
  rcases hu₁_mem with ⟨c, hc⟩
  have hval : c • v 0 = v 1 := congrArg Subtype.val hc
  have hlin : ∑ i : Fin 2, (![c, -1] i) • v i = 0 := by
    rw [Fin.sum_univ_two]
    simp [hval]
  have hzero := Fintype.linearIndependent_iff.mp hv_li ![c, -1] hlin 1
  simp at hzero
