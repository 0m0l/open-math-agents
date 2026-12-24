import OMAStatements.S_mo_16456
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_16456

/-- Generic physicists' Hermite polynomials over a normed field. -/
noncomputable def x16456hg {𝕜 : Type*} [NontriviallyNormedField 𝕜] : ℕ → 𝕜 → 𝕜
  | 0, _ => 1
  | 1, w => 2 * w
  | m + 2, w => 2 * w * x16456hg (m + 1) w - 2 * ((m + 1 : ℕ) : 𝕜) * x16456hg m w

theorem x16456hg_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] (w : 𝕜) :
    x16456hg 0 w = 1 := by simp [x16456hg]

theorem x16456hg_one {𝕜 : Type*} [NontriviallyNormedField 𝕜] (w : 𝕜) :
    x16456hg 1 w = 2 * w := by simp [x16456hg]

theorem x16456hg_two {𝕜 : Type*} [NontriviallyNormedField 𝕜] (m : ℕ) (w : 𝕜) :
    x16456hg (m + 2) w = 2 * w * x16456hg (m + 1) w - 2 * ((m + 1 : ℕ) : 𝕜) * x16456hg m w := by
  simp [x16456hg]

/-- Uniform recurrence with `m - 1`. -/
theorem x16456hg_succ {𝕜 : Type*} [NontriviallyNormedField 𝕜] (m : ℕ) (w : 𝕜) :
    x16456hg (m + 1) w = 2 * w * x16456hg m w - 2 * (m : 𝕜) * x16456hg (m - 1) w := by
  rcases m with _ | m
  · simp [x16456hg_one, x16456hg_zero]
  · rw [x16456hg_two]; simp

theorem x16456hg_deriv_pair {𝕜 : Type*} [NontriviallyNormedField 𝕜] (m : ℕ) :
    (∀ w : 𝕜, HasDerivAt (x16456hg (m + 1)) (2 * ((m + 1 : ℕ) : 𝕜) * x16456hg m w) w) ∧
    (∀ w : 𝕜, HasDerivAt (x16456hg (m + 2)) (2 * ((m + 2 : ℕ) : 𝕜) * x16456hg (m + 1) w) w) := by
  have e1 : (x16456hg 1 : 𝕜 → 𝕜) = fun w => 2 * w := funext fun w => x16456hg_one w
  have estep : ∀ j : ℕ, (x16456hg (j + 2) : 𝕜 → 𝕜) =
      fun w => 2 * w * x16456hg (j + 1) w - 2 * ((j + 1 : ℕ) : 𝕜) * x16456hg j w :=
    fun j => funext fun w => x16456hg_two j w
  have e0 : (x16456hg 0 : 𝕜 → 𝕜) = fun _ => 1 := funext fun w => x16456hg_zero w
  have d1 : ∀ w : 𝕜, HasDerivAt (x16456hg 1) (2 * ((0 + 1 : ℕ) : 𝕜) * x16456hg 0 w) w := by
    intro w
    rw [e1, x16456hg_zero]
    simpa using (hasDerivAt_id w).const_mul (2 : 𝕜)
  induction m with
  | zero =>
    refine ⟨d1, fun w => ?_⟩
    rw [estep 0]
    have h := (((hasDerivAt_id w).const_mul (2 : 𝕜)).mul (d1 w)).sub
      ((hasDerivAt_const w (1 : 𝕜)).const_mul (2 * ((0 + 1 : ℕ) : 𝕜)))
    rw [e0] 
    refine h.congr_deriv ?_
    simp [x16456hg_one, x16456hg_zero]
    ring
  | succ m ih =>
    refine ⟨ih.2, fun w => ?_⟩
    rw [estep (m + 1)]
    have h := (((hasDerivAt_id w).const_mul (2 : 𝕜)).mul (ih.2 w)).sub
      ((ih.1 w).const_mul (2 * ((m + 1 + 1 : ℕ) : 𝕜)))
    refine h.congr_deriv ?_
    simp only [show m + 1 + 1 = m + 2 from rfl, id]
    rw [x16456hg_two m w]
    push_cast
    ring

theorem x16456hg_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] (m : ℕ) (w : 𝕜) :
    HasDerivAt (x16456hg m) (2 * (m : 𝕜) * x16456hg (m - 1) w) w := by
  rcases m with _ | m
  · have e0 : (x16456hg 0 : 𝕜 → 𝕜) = fun _ => 1 := funext fun w => x16456hg_zero w
    rw [e0]; simpa using hasDerivAt_const w (1 : 𝕜)
  · simpa using (x16456hg_deriv_pair (𝕜 := 𝕜) m).1 w

theorem x16456_real (m : ℕ) (x : ℝ) : hermitePoly m x = x16456hg m x := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp [hermitePoly, x16456hg_zero]
    | 1, _ => simp [hermitePoly, x16456hg_one]
    | m + 2, ih =>
      rw [x16456hg_two, hermitePoly, ih (m + 1) (by omega), ih m (by omega)]

theorem x16456_cplx (m : ℕ) (x : ℝ) : ((hermitePoly m x : ℝ) : ℂ) = x16456hg m (x : ℂ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp [hermitePoly, x16456hg_zero]
    | 1, _ => simp [hermitePoly, x16456hg_one]
    | m + 2, ih =>
      rw [x16456hg_two, hermitePoly, ← ih (m + 1) (by omega), ← ih m (by omega)]
      push_cast; ring

theorem x16456_partA : ∀ (m : ℕ) (x : ℝ),
      HasDerivAt (hermitePoly (m + 1)) (2 * ((m + 1 : ℕ) : ℝ) * hermitePoly m x) x ∧
      4 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * hermitePoly m x -
        2 * x * (2 * ((m + 2 : ℕ) : ℝ) * hermitePoly (m + 1) x) +
        2 * ((m + 2 : ℕ) : ℝ) * hermitePoly (m + 2) x = 0 := by
  intro m x
  have hf : hermitePoly (m + 1) = x16456hg (m + 1) := funext fun y => x16456_real _ y
  refine ⟨?_, ?_⟩
  · rw [hf, x16456_real]
    exact (x16456hg_deriv_pair (𝕜 := ℝ) m).1 x
  · rw [hermitePoly]
    ring

theorem x16456_partB : ∀ k : ℕ,
      hermitePoly (2 * k + 1) 0 = 0 ∧
      hermitePoly (2 * k) 0 =
        (-1 : ℝ) ^ k * ((Nat.factorial (2 * k) : ℝ) / (Nat.factorial k : ℝ)) := by
  intro k
  induction k with
  | zero => simp [hermitePoly]
  | succ k ih =>
    have a1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    have a2 : 2 * (k + 1) = (2 * k) + 2 := by ring
    refine ⟨?_, ?_⟩
    · rw [a1, hermitePoly, ih.1]; ring
    · rw [a2, hermitePoly, ih.2]
      have f1 : (Nat.factorial (2 * k + 2) : ℝ) =
          ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have f2 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [f1, f2]
      have hk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast
      ring

theorem x16456_iter (x : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z : ℂ => Complex.exp (2 * x * z - z ^ 2)) =
      fun z => x16456hg m (x - z) * Complex.exp (2 * x * z - z ^ 2) := by
  induction m with
  | zero => funext z; simp [x16456hg_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have h1 : HasDerivAt (fun z : ℂ => x16456hg m (x - z)) (2 * (m : ℂ) * x16456hg (m - 1) (x - z) * (-1)) z :=
      (x16456hg_deriv m (x - z)).comp z ((hasDerivAt_id z).const_sub x)
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp (2 * x * z - z ^ 2))
        (Complex.exp (2 * x * z - z ^ 2) * (2 * x - 2 * z)) z := by
      have := ((((hasDerivAt_id z).const_mul (2 * x)).sub ((hasDerivAt_id z).pow 2))).cexp
      refine this.congr_deriv ?_
      simp
    have h3 : HasDerivAt (fun z : ℂ => x16456hg m (x - z) * Complex.exp (2 * x * z - z ^ 2)) _ z :=
      h1.mul h2
    rw [h3.deriv, x16456hg_succ]
    ring

theorem x16456_gen (x : ℝ) (z : ℂ) :
    HasSum (fun m : ℕ => (z ^ m / (Nat.factorial m : ℂ)) * (hermitePoly m x : ℂ))
      (Complex.exp (2 * (x : ℂ) * z - z ^ 2)) := by
  have hd : Differentiable ℂ (fun z : ℂ => Complex.exp (2 * (x : ℂ) * z - z ^ 2)) := by fun_prop
  have h := Complex.hasSum_taylorSeries_of_entire hd 0 z
  simp only [x16456_iter, sub_zero, smul_eq_mul, mul_zero, zero_pow two_ne_zero,
    Complex.exp_zero, mul_one] at h
  have e : (fun m : ℕ => (z ^ m / (Nat.factorial m : ℂ)) * (hermitePoly m x : ℂ)) =
      (fun n : ℕ => ((Nat.factorial n : ℂ))⁻¹ * (z ^ n * x16456hg n (x : ℂ))) := by
    funext m
    rw [x16456_cplx]
    ring
  rw [e]
  exact h

theorem x16456_crit (sigma x : ℝ) (n : ℕ) :
    HasSum (fun m : ℕ => critTerm sigma x n m)
      (Complex.exp (-(sigma : ℂ) * (Real.log (n + 1 : ℝ) : ℂ) -
        Complex.I * (x : ℂ) * (Real.log (n + 1 : ℝ) : ℂ))) := by
  set L := Real.log (n + 1 : ℝ) with hLdef
  have h := (x16456_gen x ((-Complex.I * (L : ℂ)) / 2)).mul_left
    ((Real.exp (-(sigma * L) - L ^ 2 / 4) : ℝ) : ℂ)
  have e : (fun m : ℕ => critTerm sigma x n m) = fun m : ℕ =>
      ((Real.exp (-(sigma * L) - L ^ 2 / 4) : ℝ) : ℂ) *
        ((((-Complex.I * (L : ℂ)) / 2) ^ m / (Nat.factorial m : ℂ)) * (hermitePoly m x : ℂ)) := by
    funext m
    unfold critTerm
    push_cast
    ring
  rw [e]
  have v : ((Real.exp (-(sigma * L) - L ^ 2 / 4) : ℝ) : ℂ) *
      Complex.exp (2 * (x : ℂ) * ((-Complex.I * (L : ℂ)) / 2) - ((-Complex.I * (L : ℂ)) / 2) ^ 2) =
      Complex.exp (-(sigma : ℂ) * (L : ℂ) - Complex.I * (x : ℂ) * (L : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-(L : ℂ) ^ 2 / 4) * Complex.I_sq
  rw [← v]
  exact h

theorem x16456_L_nonneg (n : ℕ) : 0 ≤ Real.log (n + 1 : ℝ) :=
  Real.log_nonneg (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)

theorem x16456_exp_L (n : ℕ) : Real.exp (Real.log (n + 1 : ℝ)) = (n : ℝ) + 1 :=
  Real.exp_log (by positivity)

theorem x16456_sum2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  simpa using this

theorem x16456_rp (p : ℝ) : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) ↔ p < -1 := by
  have := summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ p) 1
  rw [← Real.summable_nat_rpow, ← this]
  simp only [Nat.cast_add, Nat.cast_one]

theorem x16456_normterm (sigma : ℝ) (n m : ℕ) :
    ‖((Real.exp (-(sigma * Real.log (n + 1 : ℝ)) - (Real.log (n + 1 : ℝ)) ^ 2 / 4) : ℝ) : ℂ) *
        (((-Complex.I * (Real.log (n + 1 : ℝ) : ℂ)) / 2) ^ m)‖ =
      Real.exp (-(sigma * Real.log (n + 1 : ℝ)) - (Real.log (n + 1 : ℝ)) ^ 2 / 4) *
        (Real.log (n + 1 : ℝ) / 2) ^ m := by
  have hL := x16456_L_nonneg n
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  congr 2
  rw [norm_div, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hL]
  simp

theorem x16456_partD (sigma : ℝ) (m : ℕ) (hs : 0 ≤ sigma) :
    Summable (fun n : ℕ =>
        ‖((Real.exp (-(sigma * Real.log (n + 1 : ℝ)) -
            (Real.log (n + 1 : ℝ)) ^ 2 / 4) : ℝ) : ℂ) *
          (((-Complex.I * (Real.log (n + 1 : ℝ) : ℂ)) / 2) ^ m)‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (x16456_sum2.mul_left ((Nat.factorial m : ℝ) * Real.exp 9))
  rw [x16456_normterm]
  set L := Real.log (n + 1 : ℝ) with hLdef
  have hL : 0 ≤ L := x16456_L_nonneg n
  have hfac : (0 : ℝ) < Nat.factorial m := by positivity
  have h1 : Real.exp (-(sigma * L) - L ^ 2 / 4) ≤ Real.exp (-(L ^ 2 / 4)) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hs hL])
  have h2 : (L / 2) ^ m ≤ L ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
  have h3 : L ^ m ≤ (Nat.factorial m : ℝ) * Real.exp L := by
    have := Real.pow_div_factorial_le_exp L hL m
    rw [div_le_iff₀ hfac] at this
    linarith
  have h4 : Real.exp (-(L ^ 2 / 4)) * Real.exp L ≤ Real.exp 9 * (Real.exp L)⁻¹ ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    push_cast
    nlinarith [sq_nonneg (L / 2 - 3)]
  have hEL : Real.exp L = (n : ℝ) + 1 := x16456_exp_L n
  have hE0 : 0 ≤ Real.exp (-(sigma * L) - L ^ 2 / 4) := (Real.exp_pos _).le
  calc Real.exp (-(sigma * L) - L ^ 2 / 4) * (L / 2) ^ m
      ≤ Real.exp (-(L ^ 2 / 4)) * ((Nat.factorial m : ℝ) * Real.exp L) := by
        apply mul_le_mul h1 (h2.trans h3) (by positivity) (Real.exp_pos _).le
    _ = (Nat.factorial m : ℝ) * (Real.exp (-(L ^ 2 / 4)) * Real.exp L) := by ring
    _ ≤ (Nat.factorial m : ℝ) * (Real.exp 9 * (Real.exp L)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left h4 hfac.le
    _ = (Nat.factorial m : ℝ) * Real.exp 9 * (1 / ((n : ℝ) + 1) ^ 2) := by
        rw [hEL, inv_pow]; ring

theorem x16456_normE (sigma : ℝ) (n : ℕ) :
    HasSum (fun m : ℕ => ‖critTerm sigma 0 n m‖) (Real.exp (-(sigma * Real.log (n + 1 : ℝ)))) := by
  set L := Real.log (n + 1 : ℝ) with hLdef
  have hL : 0 ≤ L := x16456_L_nonneg n
  have hnorm : ∀ m, ‖critTerm sigma 0 n m‖ =
      Real.exp (-(sigma * L) - L ^ 2 / 4) * (L / 2) ^ m * |hermitePoly m 0 / (Nat.factorial m : ℝ)| := by
    intro m
    unfold critTerm
    rw [norm_mul, x16456_normterm, Complex.norm_real, Real.norm_eq_abs]
  have hodd : HasSum (fun k : ℕ => ‖critTerm sigma 0 n (2 * k + 1)‖) 0 := by
    have : (fun k : ℕ => ‖critTerm sigma 0 n (2 * k + 1)‖) = fun _ => 0 := by
      funext k
      rw [hnorm, (x16456_partB k).1]
      simp
    rw [this]; exact hasSum_zero
  have hexp : HasSum (fun k : ℕ => (L ^ 2 / 4) ^ k / (Nat.factorial k : ℝ)) (Real.exp (L ^ 2 / 4)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (L ^ 2 / 4)
  have heven : HasSum (fun k : ℕ => ‖critTerm sigma 0 n (2 * k)‖)
      (Real.exp (-(sigma * L) - L ^ 2 / 4) * Real.exp (L ^ 2 / 4)) := by
    have e : (fun k : ℕ => ‖critTerm sigma 0 n (2 * k)‖) = fun k : ℕ =>
        Real.exp (-(sigma * L) - L ^ 2 / 4) * ((L ^ 2 / 4) ^ k / (Nat.factorial k : ℝ)) := by
      funext k
      rw [hnorm, (x16456_partB k).2]
      have hk : (0 : ℝ) < Nat.factorial k := by positivity
      have hk2 : (0 : ℝ) < Nat.factorial (2 * k) := by positivity
      have e2 : (-1 : ℝ) ^ k * ((Nat.factorial (2 * k) : ℝ) / (Nat.factorial k : ℝ)) /
          (Nat.factorial (2 * k) : ℝ) = (-1 : ℝ) ^ k * (1 / (Nat.factorial k : ℝ)) := by
        rw [mul_div_assoc, div_div_cancel_left' hk2.ne', one_div]
      rw [e2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (Nat.factorial k : ℝ)), pow_mul]
      ring
    rw [e]
    exact hexp.mul_left _
  have := HasSum.even_add_odd (f := fun m : ℕ => ‖critTerm sigma 0 n m‖) heven hodd
  rw [add_zero, ← Real.exp_add] at this
  have e3 : -(sigma * L) - L ^ 2 / 4 + L ^ 2 / 4 = -(sigma * L) := by ring
  rw [e3] at this
  exact this

theorem x16456_tsum (sigma : ℝ) (n : ℕ) :
    ∑' m : ℕ, ‖critTerm sigma 0 n m‖ = ((n : ℝ) + 1) ^ (-sigma) := by
  rw [(x16456_normE sigma n).tsum_eq, Real.rpow_def_of_pos (by positivity)]
  congr 1
  ring

theorem x16456_partF (d : ℕ) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ((k + 1 : ℝ) ^ d) < Real.exp ((Real.log (k + 1 : ℝ)) ^ 2 / 4) := by
  refine ⟨⌈Real.exp (4 * d + 1)⌉₊, fun k hk => ?_⟩
  have hk' : Real.exp (4 * d + 1) < (k : ℝ) + 1 := by
    have := Nat.le_of_ceil_le hk
    linarith
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hL : 4 * (d : ℝ) + 1 < Real.log ((k : ℝ) + 1) := (Real.lt_log_iff_exp_lt hpos).2 hk'
  set L := Real.log ((k : ℝ) + 1)
  have e : ((k : ℝ) + 1) ^ d = Real.exp (d * L) := by
    rw [Real.exp_nat_mul, Real.exp_log hpos]
  rw [e]
  apply Real.exp_lt_exp.2
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_16456.main := by
  refine ⟨x16456_partA, x16456_partB, ⟨x16456_gen, x16456_crit⟩,
    fun sigma m hs => x16456_partD sigma m hs, ⟨x16456_normE, ?_, ?_⟩, x16456_partF⟩
  · rw [funext (x16456_tsum (1 / 2)), x16456_rp]
    norm_num
  · intro sigma hs
    rw [funext (x16456_tsum sigma), x16456_rp]
    linarith
