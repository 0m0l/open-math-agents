import OMAStatements.S_mo_432901

open OMA.S_mo_432901
open scoped ContDiff


private noncomputable def s : ℝ → ℝ := profile 1 1

private lemma s_formula (x : ℝ) : s x = 1 / Real.cosh x ^ 2 := by
  simp [s, profile]

private lemma tanh_sq (x : ℝ) : Real.tanh x ^ 2 = 1 - s x := by
  rw [Real.tanh_eq_sinh_div_cosh, s_formula, div_pow]
  have hc : Real.cosh x ^ 2 ≠ 0 := pow_ne_zero _ (Real.cosh_pos x).ne'
  apply (div_eq_iff hc).mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hc]
  linarith [Real.cosh_sq_sub_sinh_sq x]

private lemma hasDeriv_tanh (x : ℝ) : HasDerivAt Real.tanh (s x) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hf : Real.sinh / Real.cosh = Real.tanh := funext fun y =>
    (Real.tanh_eq_sinh_div_cosh (x := y)).symm
  rw [hf] at h
  apply h.congr_deriv
  simp only [← pow_two, Real.cosh_sq_sub_sinh_sq, s_formula]

private lemma hasDeriv_s (x : ℝ) : HasDerivAt s (-2 * s x * Real.tanh x) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub ((hasDeriv_tanh x).pow 2)
  have hf : (fun _ : ℝ => (1 : ℝ)) - Real.tanh ^ 2 = s := by
    funext y
    change 1 - Real.tanh y ^ 2 = s y
    rw [tanh_sq]
    ring
  rw [hf] at h
  apply h.congr_deriv
  norm_num
  ring

private lemma hasDeriv_s₂ (x : ℝ) :
    HasDerivAt (fun y => -2 * s y * Real.tanh y) (4 * s x - 6 * s x ^ 2) x := by
  have h := ((hasDeriv_s x).const_mul (-2)).mul (hasDeriv_tanh x)
  apply h.congr_deriv
  linear_combination 4 * s x * (tanh_sq x)

private lemma hasDeriv_s₃ (x : ℝ) :
    HasDerivAt (fun y => 4 * s y - 6 * s y ^ 2) ((-8 * s x + 24 * s x ^ 2) * Real.tanh x) x := by
  have h := ((hasDeriv_s x).const_mul 4).sub (((hasDeriv_s x).pow 2).const_mul 6)
  apply h.congr_deriv
  norm_num
  ring

private lemma hasDeriv_s₄ (x : ℝ) :
    HasDerivAt (fun y => (-8 * s y + 24 * s y ^ 2) * Real.tanh y)
      (16 * s x - 120 * s x ^ 2 + 120 * s x ^ 3) x := by
  have h := (((hasDeriv_s x).const_mul (-8)).add (((hasDeriv_s x).pow 2).const_mul 24)).mul
    (hasDeriv_tanh x)
  apply h.congr_deriv
  simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linear_combination (16 * s x - 96 * s x ^ 2) * (tanh_sq x)

private lemma hasDeriv_s₅ (x : ℝ) :
    HasDerivAt (fun y => 16 * s y - 120 * s y ^ 2 + 120 * s y ^ 3)
      ((16 - 240 * s x + 360 * s x ^ 2) * (-2 * s x * Real.tanh x)) x := by
  have h := (((hasDeriv_s x).const_mul 16).sub (((hasDeriv_s x).pow 2).const_mul 120)).add
    (((hasDeriv_s x).pow 3).const_mul 120)
  apply h.congr_deriv
  norm_num
  ring

private lemma diff_s : ContDiff ℝ ∞ s := by
  have he : s = fun x => 1 / Real.cosh x ^ 2 := funext s_formula
  rw [he]
  exact contDiff_const.div (Real.contDiff_cosh.pow 2)
    (fun x => pow_ne_zero _ (Real.cosh_pos x).ne')

private lemma diff_ds : ContDiff ℝ ∞ (deriv s) := by
  exact contDiff_infty_iff_deriv.mp diff_s |>.2

private lemma s_abs_le (x : ℝ) : |s x| ≤ 1 := by
  rw [s_formula, abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity : 0 < Real.cosh x ^ 2)).mpr
  nlinarith [Real.one_le_cosh x]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432901.main) := by
  intro h
  have d₁ : deriv s = fun x => -2 * s x * Real.tanh x :=
    funext fun x => (hasDeriv_s x).deriv
  have d₂ : iteratedDeriv 2 s = fun x => 4 * s x - 6 * s x ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, d₁]
    exact funext fun x => (hasDeriv_s₂ x).deriv
  have d₃ : iteratedDeriv 3 s = fun x => (-8 * s x + 24 * s x ^ 2) * Real.tanh x := by
    rw [iteratedDeriv_succ, d₂]
    exact funext fun x => (hasDeriv_s₃ x).deriv
  have d₄ : iteratedDeriv 4 s = fun x => 16 * s x - 120 * s x ^ 2 + 120 * s x ^ 3 := by
    rw [iteratedDeriv_succ, d₃]
    exact funext fun x => (hasDeriv_s₄ x).deriv
  have d₅ : iteratedDeriv 5 s =
      fun x => (16 - 240 * s x + 360 * s x ^ 2) * (-2 * s x * Real.tanh x) := by
    rw [iteratedDeriv_succ, d₄]
    exact funext fun x => (hasDeriv_s₅ x).deriv
  have s_zero : s 0 = 1 := by simp [s_formula]
  have ds_zero : deriv s 0 = 0 := by simp [d₁]
  have hfar : ∃ l r : ℝ, 0 < l ∧ l < r ∧ ∀ z : ℝ,
      1 * z ^ 4 - 20 * z ^ 2 + 64 = 1 * (z ^ 2 - l ^ 2) * (z ^ 2 - r ^ 2) := by
    refine ⟨2, 4, by norm_num, by norm_num, ?_⟩
    intro z
    ring
  -- This is the nonlinear profile equation whose first variation is the posted operator.
  have profile_solves (x : ℝ) :
      1 * iteratedDeriv 4 s x - 20 * iteratedDeriv 2 s x
        + 64 * s x + 120 * s x ^ 3 - 2 * (-60) * s x * iteratedDeriv 2 s x
        + 2 * (-60) * (deriv s x) ^ 2 = 0 := by
    rw [d₄, d₂, d₁]
    dsimp
    linear_combination -480 * s x ^ 2 * (tanh_sq x)
  have htranslation : IsBoundedSolution 1 20 (-60) 64 120 s (deriv s) := by
    refine ⟨diff_ds.of_le (WithTop.coe_le_coe.mpr le_top), ⟨2, ?_⟩, ?_⟩
    · intro x
      rw [d₁, abs_mul, abs_mul, abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0)]
      nlinarith [s_abs_le x, (Real.abs_tanh_lt_one x).le,
        mul_le_mul (s_abs_le x) (Real.abs_tanh_lt_one x).le (abs_nonneg _) zero_le_one]
    · intro x
      have dd₁ : deriv (deriv s) = iteratedDeriv 2 s := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      have dd₂ : iteratedDeriv 2 (deriv s) = iteratedDeriv 3 s := iteratedDeriv_succ'.symm
      have dd₄ : iteratedDeriv 4 (deriv s) = iteratedDeriv 5 s := iteratedDeriv_succ'.symm
      rw [dd₄, dd₂, dd₁, d₅, d₃, d₂, d₁]
      dsimp
      ring
  have hamplitude : IsBoundedSolution 1 20 (-60) 64 120 s s := by
    refine ⟨diff_s.of_le (WithTop.coe_le_coe.mpr le_top), ⟨1, s_abs_le⟩, ?_⟩
    intro x
    have hx := profile_solves x
    rw [d₄, d₂, d₁] at hx ⊢
    dsimp at hx ⊢
    linear_combination 2 * hx
  have hh := h 1 20 (-60) 64 120 1 1 (by norm_num) (by norm_num) (by norm_num)
    hfar htranslation s hamplitude
  change (∃ c : ℝ, s = fun x => c * deriv s x) ∨
    (s 0 = 0 ∧ iteratedDeriv 2 s 0 = 0) at hh
  rcases hh with ⟨c, hc⟩ | ⟨hzero, _⟩
  · have hz := congrFun hc 0
    simp [s_zero, ds_zero] at hz
  · simp [s_zero] at hzero
