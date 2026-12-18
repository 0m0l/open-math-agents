import OMAStatements.S_mo_375398

open Complex Filter Finset MeasureTheory Metric Set OMA.S_mo_375398
open scoped Real Interval ENNReal Topology

namespace OMA.P_mo_375398

private theorem angular_univ : angular univ = 1 := by
  rw [angular, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  change ENNReal.ofReal ((2*Real.pi)⁻¹) * ENNReal.ofReal (2*Real.pi) = 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le), inv_mul_cancel₀ Real.two_pi_pos.ne',
    ENNReal.ofReal_one]

instance : IsProbabilityMeasure angular := ⟨angular_univ⟩

theorem angular_eq_average (r : ℝ) (f : ℂ → ℂ) :
    (∫ t, f (circleMap 0 r t) ∂angular) = Real.circleAverage f 0 r := by
  rw [angular, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.two_pi_pos.le),
    Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]

theorem moment_eq (n : ℕ) {r : ℝ} (hr : 0 < r) (c : ℂ) :
    moment n r c = c ^ n / n.factorial := by
  rw [moment, angular_eq_average r (fun z => exp (c*z) / z^n), Real.circleAverage_eq_circleIntegral hr.ne']
  have hD : DifferentiableOn ℂ (fun z => exp (c*z)) (closedBall 0 r) := by fun_prop
  have hh := hD.circleIntegral_one_div_sub_center_pow_smul hr n
  simp only [sub_zero, iteratedDeriv_cexp_const_mul, mul_zero, exp_zero, mul_one] at hh
  have eqInt : (∮ z in C(0,r), z⁻¹ • (exp (c*z) / z^n)) =
      ∮ z in C(0,r), (1 / z^(n+1)) • exp (c*z) := by
    apply circleIntegral.integral_congr hr.le
    intro z _
    simp only [smul_eq_mul, pow_succ, mul_inv_rev, div_eq_mul_inv]
    ring
  simp only [sub_zero] 
  change (2 * (Real.pi : ℂ) * I)⁻¹ • (∮ z in C(0,r), z⁻¹ • (exp (c*z) / z^n)) = _
  rw [eqInt,hh]
  simp only [smul_eq_mul]
  have hπ : (2 * (Real.pi : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  field_simp

private theorem norm_q (t : ℝ) : ‖q t‖ = 1 := by simp [q, norm_circleMap_zero]

private theorem q_ne (t : ℝ) : q t ≠ 0 := by
  intro h
  simpa [h] using norm_q t

private noncomputable def kernel (n : ℕ) (r : ℝ) (w : Fin n → ℝ) (t : ℝ) : ℂ :=
  (∏ j, (q (w j))⁻¹) * (exp ((∑ j, q (w j)) * circleMap 0 r t) / circleMap 0 r t ^ n)

private theorem kernel_integrable (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (Function.uncurry (kernel n r))
      ((Measure.pi (fun _ => angular)).prod angular) := by
  have hz (t : ℝ) : circleMap 0 r t ≠ 0 := by
    intro h
    have hn : ‖circleMap 0 r t‖ = r := by simp [norm_circleMap_zero, abs_of_pos hr]
    exact hr.ne' (by simpa [h] using hn.symm)
  have hq : Continuous q := by unfold q; exact continuous_circleMap _ _
  have hcont : Continuous (Function.uncurry (kernel n r)) := by
    unfold Function.uncurry kernel
    have hq' (i : Fin n) : Continuous (fun a : (Fin n → ℝ) × ℝ => q (a.1 i)) :=
      hq.comp ((continuous_apply i).comp continuous_fst)
    refine (continuous_finsetProd _ fun i _ => (hq' i).inv₀
      (fun a => q_ne (a.1 i))).mul ?_
    have h₁ : Continuous (fun a : (Fin n → ℝ) × ℝ => ∑ j, q (a.1 j)) :=
      continuous_finsetSum _ fun j _ => hq.comp ((continuous_apply j).comp continuous_fst)
    have h₂ : Continuous (fun a : (Fin n → ℝ) × ℝ => circleMap 0 r a.2) :=
      (continuous_circleMap 0 r).comp continuous_snd
    exact (Complex.continuous_exp.comp (h₁.mul h₂)).div (h₂.pow _) (fun a => pow_ne_zero _ (hz a.2))
  have hm : Integrable (fun _ : (Fin n → ℝ) × ℝ => Real.exp (n*r) / r^n)
      ((Measure.pi (fun _ => angular)).prod angular) := integrable_const _
  refine hm.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  rintro ⟨w,t⟩
  have hs : ‖∑ j, q (w j)‖ ≤ (n : ℝ) := by
    exact (norm_sum_le _ _).trans_eq (by simp [norm_q])
  have hp : (((∑ j : Fin n, q (w j)) * circleMap 0 r t).re) ≤ n*r := by
    -- The real part of the exponent is bounded by its norm.
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, norm_circleMap_zero, abs_of_pos hr]
    gcongr
  simp only [kernel, Function.uncurry_apply_pair, norm_mul, norm_prod, norm_inv, norm_q, inv_one,
    prod_const_one, one_mul, norm_div, norm_exp, norm_pow, norm_circleMap_zero, abs_of_pos hr]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hp) (by positivity)

theorem contour_mul_moment (n : ℕ) {r : ℝ} (hr : 0 < r) :
    contour n * moment n r 1 = 1 := by
  let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ => angular)
  have innerQ (t : ℝ) :
      (∫ w : Fin n → ℝ, kernel n r w t ∂μ) = 1 := by
    let z := circleMap 0 r t
    have hnz : z ≠ 0 := by
      intro h
      have hn : ‖z‖ = r := by simp [z, norm_circleMap_zero, abs_of_pos hr]
      exact hr.ne' (by simpa [h] using hn.symm)
    have he (w : Fin n → ℝ) : kernel n r w t =
        (∏ j, (exp (z * q (w j)) / q (w j))) * (z^n)⁻¹ := by
      rw [kernel, div_eq_mul_inv, ← mul_assoc, Finset.sum_mul, Complex.exp_sum,
        ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [div_eq_mul_inv, mul_comm (q (w j))⁻¹, mul_comm (q (w j)) z]
    simp_rw [he, integral_mul_const]
    dsimp only [μ]
    rw [MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin n) (μ := angular)
      (fun a : ℝ => exp (z * q a) / q a)]
    have hzInt : (∫ x, exp (z * q x) / q x ∂angular) = moment 1 1 z := by
      simp [moment, q]
    rw [hzInt, Fintype.card_fin, moment_eq 1 (by norm_num)]
    simp [hnz]
  have innerT (w : Fin n → ℝ) :
      (∫ t, kernel n r w t ∂angular) = ((∑ j, q (w j)) ^ n * ∏ j, (q (w j))⁻¹) * moment n r 1 := by
    simp_rw [kernel, integral_const_mul]
    change (∏ j, (q (w j))⁻¹) * moment n r (∑ j, q (w j)) = _
    rw [moment_eq _ hr, moment_eq _ hr, one_pow]
    ring
  calc
    contour n * moment n r 1 = ∫ w : Fin n → ℝ, ∫ t, kernel n r w t ∂angular ∂μ := by
      simp_rw [innerT, integral_mul_const]
      rfl
    _ = ∫ t, ∫ w : Fin n → ℝ, kernel n r w t ∂μ ∂angular :=
      integral_integral_swap (kernel_integrable n hr)
    _ = 1 := by simp [innerQ, measureReal_def]

noncomputable def rootN (n : ℕ) : ℝ := Real.sqrt ((n : ℝ)+1)

private theorem rootN_pos (n : ℕ) : 0 < rootN n := by
  unfold rootN
  positivity

private theorem rootN_sq (n : ℕ) : rootN n ^ 2 = (n : ℝ) + 1 :=
  Real.sq_sqrt (by positivity)

private theorem rootN_one_le (n : ℕ) : 1 ≤ rootN n := by
  unfold rootN
  exact Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem tends_rootN : Tendsto rootN atTop atTop := by
  apply Real.tendsto_sqrt_atTop.comp
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).mpr hn

noncomputable def axis (n : ℕ) (x : ℝ) : ℂ := ((x / rootN n : ℝ) : ℂ) * I

noncomputable def phase (n : ℕ) (x : ℝ) : ℂ :=
  ((n : ℂ)+1) * (Complex.exp (axis n x) - 1 - axis n x)

noncomputable def cutoff (n : ℕ) : Set ℝ := Icc (-Real.pi * rootN n) (Real.pi * rootN n)

private lemma exponential_error (z : ℂ) :
    ‖Complex.exp z - 1 - z - z^2/2‖ ≤ ‖z‖^3 * Real.exp ‖z‖ := by
  convert Complex.norm_exp_sub_sum_le_norm_mul_exp z 3 using 1
  congr 1
  norm_num [Finset.sum_range_succ]
  ring

private theorem norm_axis (n : ℕ) (x : ℝ) : ‖axis n x‖ = |x| / rootN n := by
  simp [axis, abs_of_pos (rootN_pos n)]

private theorem phase_limit (x : ℝ) :
    Tendsto (fun n => phase n x) atTop (𝓝 (-(x : ℂ)^2 / 2)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsmall : Tendsto (fun n : ℕ => |x|^3 * Real.exp |x| / rootN n) atTop (𝓝 0) :=
    tends_rootN.const_div_atTop _
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hsmall
  have hroot := rootN_pos n
  have hrootC : (rootN n : ℂ) ≠ 0 := by exact_mod_cast hroot.ne'
  have hc : (rootN n : ℂ)^2 = (n : ℂ)+1 := by exact_mod_cast rootN_sq n
  have hcq : ((n : ℂ)+1) * axis n x ^ 2 = -(x : ℂ)^2 := by
    rw [← hc, axis, mul_pow, I_sq]
    push_cast
    field_simp
  have hcalc :
      phase n x - (-(x : ℂ)^2/2) =
        ((n : ℂ)+1) * (Complex.exp (axis n x) - 1 - axis n x - axis n x ^ 2/2) := by
    rw [phase, ← hcq]
    ring
  rw [hcalc, norm_mul]
  have he : ‖(n : ℂ)+1‖ = (n : ℝ)+1 := by
    have hn : 0 ≤ (n : ℝ)+1 := by positivity
    simpa [Complex.ofReal_add, Real.norm_eq_abs] using
      (Complex.norm_real ((n : ℝ)+1)).trans (Real.norm_of_nonneg hn)
  rw [he]
  refine (mul_le_mul_of_nonneg_left (exponential_error (axis n x)) (by positivity)).trans ?_
  rw [norm_axis]
  calc
    _ = (|x| ^ 3 / rootN n) * Real.exp (|x| / rootN n) := by
      rw [← rootN_sq n]
      field_simp
    _ ≤ (|x| ^ 3 / rootN n) * Real.exp |x| := by
      gcongr
      exact div_le_self (abs_nonneg x) (rootN_one_le n)
    _ = _ := div_mul_eq_mul_div₀ _ _ _

private theorem cutoff_eventually (x : ℝ) : ∀ᶠ n in atTop, x ∈ cutoff n := by
  filter_upwards [tends_rootN.eventually_ge_atTop (|x| / Real.pi)] with n hn
  have h : |x| ≤ Real.pi * rootN n := by
    rwa [div_le_iff₀ Real.pi_pos, mul_comm] at hn
  have h' := abs_le.mp h
  exact ⟨by simpa [neg_mul] using h'.1, h'.2⟩

noncomputable def torus (n : ℕ) (f : (Fin n → ℂ) → ℂ) : ℂ :=
  ∫ t : Fin n → ℝ, f (fun j => q (t j)) * ∏ j, (q (t j))⁻¹
    ∂(Measure.pi fun _ => angular)

private theorem torus_integrable {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Continuous f) {B : ℝ}
    (hB : ∀ w : Fin n → ℂ, (∀ j, ‖w j‖ = 1) → ‖f w‖ ≤ B) :
    Integrable (fun t : Fin n → ℝ => f (fun j => q (t j)) * ∏ j, (q (t j))⁻¹)
      (Measure.pi fun _ => angular) := by
  have hq : Continuous q := continuous_circleMap _ _
  have hq' (j : Fin n) : Continuous (fun t : Fin n → ℝ => q (t j)) :=
    hq.comp (continuous_apply j)
  have hc := (hf.comp (continuous_pi hq')).mul
    (continuous_finsetProd univ (fun j _ => (hq' j).inv₀ (fun t => q_ne (t j))))
  refine (integrable_const B).mono' hc.aestronglyMeasurable (Eventually.of_forall ?_)
  intro t
  simpa [norm_mul, norm_prod, norm_inv, norm_q] using
    (hB (fun j => q (t j)) (fun j => norm_q (t j)))

private theorem continuous_cons_const {n : ℕ} (z : ℂ) :
    Continuous (fun w : Fin n → ℂ => (Fin.cons z w : Fin (n+1) → ℂ)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using (continuous_const (y := z))
  | succ j => simpa only [Fin.cons_succ] using (continuous_apply j)

private theorem torus_step {n : ℕ} {f : (Fin (n+1) → ℂ) → ℂ}
    (hf : Continuous f) {B : ℝ}
    (hB : ∀ w : Fin (n+1) → ℂ, (∀ j, ‖w j‖ = 1) → ‖f w‖ ≤ B) :
    torus (n+1) f =
      ∫ x, (q x)⁻¹ * torus n (fun w => f (Fin.cons (q x) w)) ∂angular := by
  let g (t : Fin (n+1) → ℝ) := f (fun j => q (t j)) * ∏ j, (q (t j))⁻¹
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => angular) 0).symm
  have hG : Integrable (g ∘ e) (angular.prod (Measure.pi (fun _ : Fin n => angular))) :=
    he.integrable_comp_of_integrable (torus_integrable hf hB)
  change (∫ t, g t ∂(Measure.pi fun _ => angular)) = _
  rw [← he.integral_comp']
  change (∫ a, (g ∘ e) a ∂(angular.prod (Measure.pi (fun _ : Fin n => angular)))) = _
  rw [integral_prod (g ∘ e) hG]
  apply integral_congr_ae (Eventually.of_forall (fun x => ?_))
  rw [torus, ← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall (fun w => ?_))
  change g (e (x,w)) = _
  have hcons : (fun i => q (e (x,w) i)) = Fin.cons (q x) (fun i => q (w i)) := by
    funext i
    cases i using Fin.cases <;>
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.zero_succAbove]
  dsimp only [g]
  rw [hcons, Fin.prod_univ_succ]
  have hzero : q (e (x,w) 0) = q x := congrFun hcons 0
  have hsucc (i : Fin n) : q (e (x,w) i.succ) = q (w i) := congrFun hcons i.succ
  simp_rw [hzero, hsucc]
  ring

theorem iteratedCircle_eq_torus {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ w : Fin n → ℂ, (∀ j, ‖w j‖ = 1) → ‖f w‖ ≤ B) :
    iteratedCircle n f = torus n f := by
  induction n with
  | zero =>
    simp only [iteratedCircle, torus]
    have he (t : Fin 0 → ℝ) : (fun j => q (t j)) = (Fin.elim0 : Fin 0 → ℂ) :=
      Subsingleton.elim _ _
    simp_rw [he]
    simp
  | succ n ih =>
    rw [torus_step hf hB]
    change (2 * (Real.pi : ℂ) * I)⁻¹ •
      (∮ z in C(0,1), z⁻¹ • (z⁻¹ * iteratedCircle n (fun w => f (Fin.cons z w)))) = _
    simp only [q]
    rw [angular_eq_average 1 (fun z => z⁻¹ * torus n (fun w => f (Fin.cons z w))),
      Real.circleAverage_eq_circleIntegral one_ne_zero]
    simp only [sub_zero]
    congr 1
    apply circleIntegral.integral_congr (by norm_num)
    intro z hz
    have hnorm : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
    have hcont : Continuous (fun w : Fin n → ℂ => f (Fin.cons z w)) :=
      hf.comp (continuous_cons_const z)
    have hsmall : ∀ w : Fin n → ℂ, (∀ j : Fin n, ‖w j‖ = 1) →
        ‖f (Fin.cons z w)‖ ≤ B := by
      intro w hw
      apply hB
      intro j
      cases j using Fin.cases
      · exact hnorm
      · exact hw _
    simp only [ih hcont hsmall]

theorem original_contour_eq (n : ℕ) :
    iteratedCircle n (fun w => (∑ j, w j)^n) = contour n := by
  change iteratedCircle n (fun w => (∑ j, w j)^n) = torus n (fun w => (∑ j, w j)^n)
  refine iteratedCircle_eq_torus (by fun_prop) (B := (n : ℝ)^n) ?_
  intro w hw
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans_eq (by simp [hw])

private theorem contour_eq_factorial (n : ℕ) : contour n = n.factorial := by
  have h := contour_mul_moment n (r := 1) (by norm_num)
  rw [moment_eq _ (by norm_num), one_pow, mul_one_div, div_eq_iff] at h
  · simpa using h
  · exact_mod_cast Nat.factorial_ne_zero n

private theorem polynomial_average (N k : ℕ) (c : ℂ) :
    (∫ t, (q t + c)^N / q t ^ k ∂angular) =
      (N.choose k : ℂ) * c^(N-k) := by
  change (∫ t, (circleMap 0 1 t + c)^N / circleMap 0 1 t ^ k ∂angular) = _
  rw [angular_eq_average 1 (fun z => (z + c)^N / z^k),
    Real.circleAverage_eq_circleIntegral one_ne_zero]
  have hD : DifferentiableOn ℂ (fun z => (z+c)^N) (closedBall 0 1) := by fun_prop
  have hh := hD.circleIntegral_one_div_sub_center_pow_smul (by norm_num) k
  simp only [sub_zero, iteratedDeriv_comp_add_const k (fun z : ℂ => z^N), zero_add,
    iteratedDeriv_pow, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hh
  have eqInt : (∮ z in C(0,1), z⁻¹ • ((z + c)^N / z^k)) =
      ∮ z in C(0,1), (1 / z^(k+1)) • (z+c)^N := by
    apply circleIntegral.integral_congr (by norm_num)
    intro z _
    simp only [smul_eq_mul, pow_succ, mul_inv_rev, div_eq_mul_inv]
    ring
  simp only [sub_zero]
  change (2 * (Real.pi : ℂ) * I)⁻¹ • (∮ z in C(0,1), z⁻¹ • ((z+c)^N / z^k)) = _
  rw [eqInt, hh]
  simp only [smul_eq_mul]
  have hπ : (2 * (Real.pi : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

private theorem balanced_eq (m : ℕ) :
    balanced m = ((3*m).factorial : ℂ) / (3^(3*m) * (m.factorial : ℂ)^3) := by
  have he (x y : ℝ) : balanceKernel m x y =
      (3 : ℂ)⁻¹ ^ (3*m) * (q y ^ m)⁻¹ * ((q x + (1+q y))^(3*m) / q x^m) := by
    rw [balanceKernel, div_pow, mul_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    rw [← inv_pow]
    rw [show q x + q y + 1 = q x + (1+q y) by ring]
    ring
  have hsub : 3*m-m = 2*m := by omega
  have hsub' : 2*m-m = m := by omega
  have h1 (N : ℕ) (hk : m ≤ N) :
      (N.choose m : ℂ) * (m.factorial : ℂ) * ((N-m).factorial : ℂ) =
        (N.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have h₃ := h1 (3*m) (by omega)
  have h₂ := h1 (2*m) (by omega)
  rw [hsub] at h₃
  rw [hsub'] at h₂
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hmul : (↑((3*m).choose m) * ↑((2*m).choose m) : ℂ) * (m.factorial : ℂ)^3 =
      ↑((3*m).factorial) := by linear_combination (↑((3*m).choose m) * ↑m.factorial) * h₂ + h₃
  have hinner (y : ℝ) : (∫ x, balanceKernel m x y ∂angular) =
      (3 : ℂ)⁻¹ ^ (3*m) *
        ((q y ^ m)⁻¹ * (↑((3*m).choose m) * (1+q y)^(2*m))) := by
    simp_rw [he]
    rw [integral_const_mul, polynomial_average, hsub]
    ring
  simp_rw [balanced, hinner]
  rw [integral_const_mul]
  have houter (y : ℝ) :
      (q y ^ m)⁻¹ * (↑((3*m).choose m) * (1 + q y)^(2*m)) =
        ↑((3*m).choose m) * ((q y + 1)^(2*m) / q y^m) := by
    rw [add_comm 1, div_eq_mul_inv]
    ring
  simp_rw [houter, integral_const_mul, polynomial_average, hsub', one_pow, mul_one, inv_pow]
  field_simp
  linear_combination hmul

private theorem balanced_stirling_ratio (m : ℕ) (hm : m ≠ 0) :
    (m : ℂ) * balanced m =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
        ((Stirling.stirlingSeq (3*m) / Stirling.stirlingSeq m ^ 3 : ℝ) : ℂ) := by
  rw [balanced_eq, Stirling.stirlingSeq, Stirling.stirlingSeq]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have he := Real.exp_ne_zero 1
  have hs := Real.sqrt_ne_zero'.mpr (show (0 : ℝ) < 2 * m by positivity)
  have hd := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * m by positivity)
  push_cast at *
  rw [show (2 : ℝ) * (3 * (m : ℝ)) = 3 * (2 * m) by ring, Real.sqrt_mul (by norm_num)]
  push_cast
  simp only [div_pow, mul_pow]
  simp only [← pow_mul, Nat.mul_comm m 3]
  have hsc : (Real.sqrt (2 * (m : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hs
  have h3c : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3))
  have hdc : (Real.sqrt (2 * (m : ℝ)) : ℂ)^2 = 2 * (m : ℂ) := by exact_mod_cast hd
  field_simp [Complex.exp_ne_zero, hmC, hsc, h3c, hm, Nat.factorial_ne_zero]
  rw [hdc]
  <;> ring

noncomputable def centered (u v : ℝ) : ℂ :=
  (Complex.exp ((((2 * u - v) / 3 : ℝ) : ℂ) * I) +
    Complex.exp ((((2 * v - u) / 3 : ℝ) : ℂ) * I) +
    Complex.exp ((((-u - v) / 3 : ℝ) : ℂ) * I)) / 3

private theorem centered_pow_limit (x y : ℝ) :
    Tendsto (fun n : ℕ => centered (x / rootN n) (y / rootN n) ^ (3 * (n + 1)))
      atTop (𝓝 (Complex.exp (-((x : ℂ)^2 + (y : ℂ)^2 - (x : ℂ) * (y : ℂ)) / 3))) := by
  let a : ℝ := (2 * x - y) / 3
  let b : ℝ := (2 * y - x) / 3
  let c : ℝ := (-x - y) / 3
  let t : ℂ := -((x : ℂ)^2 + (y : ℂ)^2 - (x : ℂ) * (y : ℂ)) / 3
  have hscaled (n : ℕ) :
      3 * ((n : ℂ) + 1) * (centered (x / rootN n) (y / rootN n) - 1) =
        phase n a + phase n b + phase n c := by
    have ha : (2 * (x / rootN n) - y / rootN n) / 3 = a / rootN n := by
      dsimp [a]
      ring
    have hb : (2 * (y / rootN n) - x / rootN n) / 3 = b / rootN n := by
      dsimp [b]
      ring
    have hc : (-(x / rootN n) - y / rootN n) / 3 = c / rootN n := by
      dsimp [c]
      ring
    have haxis : axis n a + axis n b + axis n c = 0 := by
      dsimp [axis, a, b, c]
      push_cast
      ring
    rw [centered, ha, hb, hc]
    simp only [phase]
    change
      3 * ((n : ℂ) + 1) *
        ((Complex.exp (axis n a) + Complex.exp (axis n b) + Complex.exp (axis n c)) / 3 - 1) =
      _
    linear_combination ((n : ℂ) + 1) * haxis
  have hlim : Tendsto (fun n : ℕ => phase n a + phase n b + phase n c) atTop (𝓝 t) := by
    have ht : -(a : ℂ)^2 / 2 + -(b : ℂ)^2 / 2 + -(c : ℂ)^2 / 2 = t := by
      dsimp [a, b, c, t]
      push_cast
      ring
    rw [← ht]
    exact ((phase_limit a).add (phase_limit b)).add (phase_limit c)
  let idx (k : ℕ) := k / 3 - 1
  let g (k : ℕ) : ℂ := (phase (idx k) a + phase (idx k) b + phase (idx k) c) / (k : ℂ)
  have hidx : Tendsto idx atTop atTop := by
    refine tendsto_atTop_atTop.2 (fun m => ⟨3 * (m + 1), ?_⟩)
    intro k hk
    dsimp [idx]
    omega
  have hg : Tendsto (fun k : ℕ => (k : ℂ) * g k) atTop (𝓝 t) := by
    apply (hlim.comp hidx).congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    exact (mul_div_cancel₀ _ hkC).symm
  have hshift : Tendsto (fun n : ℕ => 3 * (n + 1)) atTop atTop := by
    refine tendsto_atTop_atTop.2 (fun m => ⟨m, ?_⟩)
    intro n hn
    omega
  change Tendsto _ atTop (𝓝 (Complex.exp t))
  apply ((Complex.tendsto_one_add_pow_exp_of_tendsto hg).comp hshift).congr
  intro n
  change (1 + g (3 * (n + 1))) ^ (3 * (n + 1)) =
    centered (x / rootN n) (y / rootN n) ^ (3 * (n + 1))
  have hn : idx (3 * (n + 1)) = n := by
    dsimp [idx]
    omega
  have hnC : (3 : ℂ) * ((n : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show 3 * (n + 1) ≠ 0 by omega)
  have hbase : 1 + g (3 * (n + 1)) = centered (x / rootN n) (y / rootN n) := by
    dsimp only [g]
    rw [hn, ← hscaled]
    push_cast
    rw [mul_comm ((3 : ℂ) * ((n : ℂ) + 1)), mul_div_cancel_right₀ _ hnC]
    ring
  rw [hbase]

private theorem centered_norm_sq (u v : ℝ) :
    ‖centered u v‖ ^ 2 =
      1 - (2 / 9) * ((1 - Real.cos u) + (1 - Real.cos v) + (1 - Real.cos (u - v))) := by
  let a : ℝ := (2 * u - v) / 3
  let b : ℝ := (2 * v - u) / 3
  let c : ℝ := (-u - v) / 3
  have hac : a - c = u := by dsimp [a, c]; ring
  have hbc : b - c = v := by dsimp [b, c]; ring
  have hab : a - b = u - v := by dsimp [a, b]; ring
  have hthree : ‖(3 : ℂ)‖ = (3 : ℝ) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real] <;> norm_num
  have hsum :
      ‖(Complex.exp ((a : ℂ) * I) + Complex.exp ((b : ℂ) * I) +
        Complex.exp ((c : ℂ) * I)) / 3‖ ^ 2 =
        1 - (2 / 9) * ((1 - Real.cos (a - c)) + (1 - Real.cos (b - c)) +
          (1 - Real.cos (a - b))) := by
    rw [norm_div, hthree, div_pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_add, add_zero, Real.cos_sub]
    linear_combination (1 / 9 : ℝ) * Real.sin_sq_add_cos_sq a +
      (1 / 9 : ℝ) * Real.sin_sq_add_cos_sq b +
      (1 / 9 : ℝ) * Real.sin_sq_add_cos_sq c
  rw [hac, hbc, hab] at hsum
  simpa only [centered, a, b, c] using hsum

private theorem centered_exponential_domination (n : ℕ) (x y : ℝ)
    (hx : x ∈ cutoff n) (hy : y ∈ cutoff n) :
    ‖centered (x / rootN n) (y / rootN n) ^ (3 * (n + 1))‖ ≤
      Real.exp (-(2 / (3 * Real.pi ^ 2)) * (x ^ 2 + y ^ 2)) := by
  let u : ℝ := x / rootN n
  let v : ℝ := y / rootN n
  let t : ℝ := -(2 / 9) * ((2 / Real.pi ^ 2) * u ^ 2 + (2 / Real.pi ^ 2) * v ^ 2)
  have hroot := rootN_pos n
  have habs (z : ℝ) (hz : z ∈ cutoff n) : |z / rootN n| ≤ Real.pi := by
    rw [abs_div, abs_of_pos hroot, div_le_iff₀ hroot, abs_le]
    exact ⟨by simpa [neg_mul] using hz.1, hz.2⟩
  have hcosu : Real.cos u ≤ 1 - (2 / Real.pi ^ 2) * u ^ 2 := by
    nlinarith only [Real.cos_le_one_sub_mul_cos_sq (show |u| ≤ Real.pi from habs x hx)]
  have hcosv : Real.cos v ≤ 1 - (2 / Real.pi ^ 2) * v ^ 2 := by
    nlinarith only [Real.cos_le_one_sub_mul_cos_sq (show |v| ≤ Real.pi from habs y hy)]
  have hcross := Real.cos_le_one (u - v)
  have hsq : ‖centered u v‖ ^ 2 ≤ t + 1 := by
    rw [centered_norm_sq]
    dsimp only [t]
    nlinarith only [hcosu, hcosv, hcross]
  have hbase : ‖centered u v‖ ^ 2 ≤ Real.exp t :=
    hsq.trans (Real.add_one_le_exp t)
  change ‖centered u v ^ (3 * (n + 1))‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  calc
    ‖centered u v ^ (3 * (n + 1))‖ ^ 2 =
        (‖centered u v‖ ^ 2) ^ (3 * (n + 1)) := by
      rw [norm_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (3 * (n + 1)) 2]
    _ ≤ (Real.exp t) ^ (3 * (n + 1)) :=
      pow_le_pow_left₀ (sq_nonneg _) hbase _
    _ = (Real.exp (-(2 / (3 * Real.pi ^ 2)) * (x ^ 2 + y ^ 2))) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      dsimp only [t, u, v]
      push_cast
      rw [← rootN_sq n]
      field_simp [hroot.ne', Real.pi_pos.ne'] <;> ring

private noncomputable def joint (n : ℕ) (z : ℝ × ℝ) : ℂ :=
  ((cutoff n) ×ˢ (cutoff n)).indicator
    (fun z => centered (z.1 / rootN n) (z.2 / rootN n) ^ (3*(n+1))) z

private noncomputable def gaussian (z : ℝ × ℝ) : ℂ :=
  Complex.exp (-(↑z.1^2+↑z.2^2-↑z.1*↑z.2)/3)

private noncomputable def pairVolume : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod volume

private noncomputable def envelope (x : ℝ) : ℝ :=
  Real.exp (-(2/(3*Real.pi^2))*x^2)

private theorem envelope_integrable : Integrable envelope := by
  exact integrable_exp_neg_mul_sq (by positivity : 0 < 2 / (3*Real.pi^2))

private theorem joint_measurable (n : ℕ) : Measurable (joint n) := by
  apply Measurable.indicator _ (measurableSet_Icc.prod measurableSet_Icc)
  fun_prop [centered]

private theorem joint_dom (n : ℕ) (z : ℝ × ℝ) :
    ‖joint n z‖ ≤ envelope z.1 * envelope z.2 := by
  by_cases h : z ∈ (cutoff n ×ˢ cutoff n)
  · rw [joint, indicator_of_mem h, envelope, envelope, ← Real.exp_add]
    convert centered_exponential_domination n z.1 z.2 h.1 h.2 using 1 <;> ring
  · rw [joint, indicator_of_notMem h, norm_zero]
    exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)

private theorem joint_integrable (n : ℕ) : Integrable (joint n) pairVolume :=
  (envelope_integrable.mul_prod envelope_integrable).mono'
    (joint_measurable n).aestronglyMeasurable (Eventually.of_forall (joint_dom n))

private theorem gaussian_integral :
    (∫ z, gaussian z ∂pairVolume) = (2*Real.pi*Real.sqrt 3 : ℝ) := by
  let h (z : ℝ × ℝ) : ℝ := Real.exp (-(z.1^2+z.2^2-z.1*z.2)/3)
  have hh : ∀ z, gaussian z = (h z : ℂ) := by
    intro z
    rw [gaussian, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hi : Integrable h pairVolume := by
    refine (envelope_integrable.mul_prod envelope_integrable).mono' ?_ (Eventually.of_forall ?_)
    · exact (show Measurable h by dsimp [h]; fun_prop).aestronglyMeasurable
    · intro z
      dsimp [h]
      rw [abs_of_nonneg (Real.exp_nonneg _), envelope, envelope, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hπ := Real.pi_gt_three
      have hb : 2 / (3 * Real.pi^2) ≤ 1/6 := by
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith
      nlinarith [sq_nonneg (z.1-z.2), mul_le_mul_of_nonneg_right hb
        (show 0 ≤ z.1^2+z.2^2 by positivity)]
  unfold pairVolume at hi ⊢
  simp_rw [hh]
  rw [integral_complex_ofReal, integral_prod _ hi]
  have hin (x : ℝ) : (∫ y, h (x,y)) = Real.exp (-(1/4 : ℝ)*x^2) * Real.sqrt (3*Real.pi) := by
    have hs (y : ℝ) : h (x,y) =
        Real.exp (-(1/4 : ℝ)*x^2) * Real.exp (-(1/3 : ℝ)*(y-x/2)^2) := by
      dsimp [h]
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [hs, integral_const_mul]
    rw [integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(1/3 : ℝ)*y^2)) (x/2),
      integral_gaussian, show Real.pi / (1/3 : ℝ) = 3 * Real.pi by ring]
  simp_rw [hin, integral_mul_const, integral_gaussian]
  congr 1
  rw [show Real.pi / (1/4 : ℝ) = 4 * Real.pi by ring, Real.sqrt_mul (by norm_num),
    show 3 * Real.pi = Real.pi * 3 by ring, Real.sqrt_mul Real.pi_pos.le]
  norm_num
  rw [show 2 * Real.sqrt Real.pi * (Real.sqrt Real.pi * Real.sqrt 3) =
      2 * (Real.sqrt Real.pi)^2 * Real.sqrt 3 by ring, Real.sq_sqrt Real.pi_pos.le]

private theorem joint_limit :
    Tendsto (fun n => ∫ z, joint n z ∂pairVolume) atTop
      (𝓝 ((2*Real.pi*Real.sqrt 3 : ℝ) : ℂ)) := by
  rw [← gaussian_integral]
  apply tendsto_integral_of_dominated_convergence (fun z => envelope z.1 * envelope z.2)
  · exact fun n => (joint_measurable n).aestronglyMeasurable
  · exact envelope_integrable.mul_prod envelope_integrable
  · exact fun n => Eventually.of_forall (joint_dom n)
  · filter_upwards with z
    apply (centered_pow_limit z.1 z.2).congr'
    filter_upwards [cutoff_eventually z.1, cutoff_eventually z.2] with n h₁ h₂
    exact (show joint n z = centered (z.1 / rootN n) (z.2 / rootN n) ^ (3*(n+1)) from
      indicator_of_mem (show z ∈ cutoff n ×ˢ cutoff n from ⟨h₁,h₂⟩) _).symm

private theorem centered_eq_kernel (m : ℕ) (u v : ℝ) :
    centered u v ^ (3*m) = balanceKernel m u v := by
  let t : ℂ := -(((u : ℂ) + v) / 3) * I
  have h (s : ℝ) : exp ((s : ℂ)*I+t) = exp ((s : ℂ)*I) * exp t := Complex.exp_add _ _
  have h₁ : ((((2*u-v)/3 : ℝ) : ℂ)*I) = (u : ℂ)*I+t := by dsimp [t]; push_cast; ring
  have h₂ : ((((2*v-u)/3 : ℝ) : ℂ)*I) = (v : ℂ)*I+t := by dsimp [t]; push_cast; ring
  have h₃ : ((((-u-v)/3 : ℝ) : ℂ)*I) = t := by dsimp [t]; push_cast; ring
  rw [centered, h₁, h₂, h₃, h u, h v]
  simp only [balanceKernel, q, circleMap_zero, ofReal_one, one_mul]
  rw [show (exp ((u : ℂ)*I)*exp t + exp ((v : ℂ)*I)*exp t + exp t)/3 =
      ((exp ((u : ℂ)*I) + exp ((v : ℂ)*I)+1)/3)*exp t by ring, mul_pow]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_nat_mul]
  simp only [div_eq_mul_inv, ← Complex.exp_neg]
  congr 2
  dsimp [t]
  push_cast
  ring

private theorem angular_symmetric (f : ℂ → ℂ) :
    (∫ t, f (q t) ∂angular) =
      ((2 * Real.pi : ℝ)⁻¹ : ℝ) • ∫ t in -Real.pi..Real.pi, f (q t) := by
  simp only [q]
  rw [angular_eq_average 1 f, Real.circleAverage_eq_integral_add (η := -Real.pi),
    intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 1 θ))]
  rw [zero_add, show 2*Real.pi + -Real.pi = Real.pi by ring]

private theorem balanced_symmetric (m : ℕ) :
    balanced m =
      (((2*Real.pi)⁻¹)^2 : ℝ) •
        ∫ v in -Real.pi..Real.pi, ∫ u in -Real.pi..Real.pi, balanceKernel m u v := by
  let f (z w : ℂ) := ((z+w+1)/3)^(3*m) / (z*w)^m
  change (∫ v, ∫ u, f (q u) (q v) ∂angular ∂angular) = _
  have hinner (v : ℝ) := angular_symmetric (fun z => f z (q v))
  simp_rw [hinner]
  rw [integral_smul, angular_symmetric (fun w => ∫ u in -Real.pi..Real.pi, f (q u) w),
    smul_smul, pow_two]
  rfl

private theorem scale (n : ℕ) (f : ℝ → ℂ) :
    (∫ x, (cutoff n).indicator (fun x => f (x / rootN n)) x) =
      rootN n • ∫ x in -Real.pi..Real.pi, f x := by
  have hd := rootN_pos n
  have hends : -Real.pi * rootN n ≤ Real.pi * rootN n := by
    nlinarith [mul_pos Real.pi_pos hd]
  rw [integral_indicator (show MeasurableSet (cutoff n) from measurableSet_Icc)]
  unfold cutoff
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hends,
    intervalIntegral.integral_comp_div f hd.ne',
    mul_div_cancel_right₀ _ hd.ne', mul_div_cancel_right₀ _ hd.ne']

private theorem joint_eq (n : ℕ) :
    (∫ z, joint n z ∂pairVolume) = ((2*Real.pi : ℝ)^2 : ℂ) * ((n+1 : ℕ) : ℂ) * balanced (n+1) := by
  let f := balanceKernel (n+1)
  change (∫ z, joint n z ∂(volume.prod volume)) = _
  rw [integral_prod_symm _ (joint_integrable n)]
  have hin (y : ℝ) : (∫ x, joint n (x,y)) =
      (cutoff n).indicator (fun y => rootN n • ∫ u in -Real.pi..Real.pi, f u (y / rootN n)) y := by
    by_cases hy : y ∈ cutoff n
    · rw [indicator_of_mem hy]
      have hx (x : ℝ) : joint n (x,y) =
          (cutoff n).indicator (fun x => f (x / rootN n) (y / rootN n)) x := by
        by_cases hx : x ∈ cutoff n
        · rw [joint, indicator_of_mem (show (x,y) ∈ cutoff n ×ˢ cutoff n from ⟨hx,hy⟩), indicator_of_mem hx, centered_eq_kernel]
        · have hxy : (x,y) ∉ cutoff n ×ˢ cutoff n := fun hz => hx hz.1
          rw [joint, indicator_of_notMem hxy, indicator_of_notMem hx]
      simp_rw [hx]
      exact scale n (fun u => f u (y/rootN n))
    · rw [indicator_of_notMem hy]
      have hx (x : ℝ) : joint n (x,y) = 0 := indicator_of_notMem (show (x,y) ∉ cutoff n ×ˢ cutoff n from fun hz => hy hz.2) _
      simp_rw [hx, integral_zero]
  simp_rw [hin]
  rw [scale n (fun v => rootN n • ∫ u in -Real.pi..Real.pi, f u v), intervalIntegral.integral_smul,
    smul_smul, ← pow_two, rootN_sq, balanced_symmetric, Complex.real_smul, Complex.real_smul]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp
  <;> ring

private theorem balanced_limit :
    Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℂ) * balanced (n+1)) atTop
      (𝓝 ((Real.sqrt 3 / (2*Real.pi) : ℝ) : ℂ)) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hq : ((2*Real.pi : ℝ)^2 : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero 2 Real.two_pi_pos.ne')
  have h := joint_limit.div_const ((2*Real.pi : ℝ)^2 : ℂ)
  simp_rw [joint_eq] at h
  convert h using 1
  · ext n
    field_simp
  · congr 1
    push_cast
    field_simp

private theorem stirlingSeq_from_joint :
    Tendsto Stirling.stirlingSeq atTop (𝓝 (Real.sqrt Real.pi)) := by
  obtain ⟨a, ha, hlim⟩ := Stirling.stirlingSeq_has_pos_limit_a
  have hs : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).2 tendsto_id
  have ht : Tendsto (fun n : ℕ => 3*(n+1)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by decide : (0 : ℕ) < 3)).comp hs
  have hr := ((hlim.comp ht).div ((hlim.comp hs).pow 3) (pow_ne_zero 3 ha.ne')).const_mul
    (Real.sqrt 3 / 2)
  have hc := (Complex.continuous_ofReal.tendsto _).comp hr
  have ht' : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℂ) * balanced (n+1)) atTop
      (𝓝 ((Real.sqrt 3 / 2 * (a / a^3) : ℝ) : ℂ)) := by
    apply hc.congr
    intro n
    simpa only [Pi.div_apply, Function.comp_apply, Complex.ofReal_mul] using
      (balanced_stirling_ratio (n+1) (by omega)).symm
  have heq := tendsto_nhds_unique balanced_limit ht'
  have heq' : Real.sqrt 3 / (2*Real.pi) = Real.sqrt 3 / 2 * (a / a^3) := by exact_mod_cast heq
  have hn : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [ha.ne', Real.pi_ne_zero, hn] at heq'
  have hsquare : a^2 = Real.pi := by
    apply (mul_left_cancel₀ (show a ≠ 0 from ha.ne'))
    have hp : a^3 = Real.pi*a := by nlinarith
    nlinarith
  have hroot := Real.sq_sqrt Real.pi_pos.le
  have hsame : Real.sqrt Real.pi = a := by nlinarith [Real.sqrt_nonneg Real.pi]
  rwa [hsame]

theorem original_contour_stirling_from_joint :
    Tendsto (fun n => iteratedCircle n (fun w => (∑ j, w j)^n) /
      (stirlingTerm n : ℂ)) atTop (𝓝 1) := by
  have hc : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr Real.pi_pos
  have ht := ((Complex.continuous_ofReal.tendsto _).comp stirlingSeq_from_joint).div_const
    (Real.sqrt Real.pi : ℂ)
  rw [div_self hc] at ht
  apply ht.congr
  intro n
  change (Stirling.stirlingSeq n : ℂ) / (Real.sqrt Real.pi : ℂ) = _
  have h : Real.sqrt (2*Real.pi*n) = Real.sqrt Real.pi * Real.sqrt (2*n) := by
    rw [show (2*Real.pi*n : ℝ) = Real.pi*(2*n) by ring, Real.sqrt_mul Real.pi_pos.le]
  rw [original_contour_eq, contour_eq_factorial, stirlingTerm, h, Stirling.stirlingSeq]
  push_cast
  simp only [div_div]
  ring

theorem three_block_identity (m : ℕ) :
    iteratedCircle (3*m) (fun w => (∑ j, w j)^(3*m)) =
      (3 : ℂ)^(3*m) * balanced m * (iteratedCircle m (fun w => (∑ j, w j)^m))^3 := by
  rw [original_contour_eq, original_contour_eq, contour_eq_factorial,
    contour_eq_factorial, balanced_eq]
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp

theorem answer : type_of% @OMA.S_mo_375398.main := by
  exact ⟨three_block_identity, balanced_limit, original_contour_stirling_from_joint⟩

end OMA.P_mo_375398

theorem OMA.solution : type_of% @OMA.S_mo_375398.main := OMA.P_mo_375398.answer
