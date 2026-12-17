import OMAStatements.S_mo_426112

open OMA.S_mo_426112

private lemma norm_iteratedDeriv_mul_le (K : Set ℝ) :
    ∀ (k : ℕ) (f φ : ℝ → ℂ) (B M : ℝ),
      0 ≤ B → 0 ≤ M →
      ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) φ →
      (∀ j ≤ k, ∀ x ∈ K, ‖iteratedDeriv j f x‖ ≤ B) →
      (∀ j ≤ k, ∀ x ∈ K, ‖iteratedDeriv j φ x‖ ≤ M) →
      ∀ x ∈ K, ‖iteratedDeriv k (fun y => f y * φ y) x‖ ≤ 2 ^ k * B * M := by
  intro k
  induction k with
  | zero =>
    intro f φ B M hB hM _ _ hfB hφM x hx
    simp only [iteratedDeriv_zero, pow_zero, one_mul, norm_mul]
    exact mul_le_mul (hfB 0 le_rfl x hx) (hφM 0 le_rfl x hx) (norm_nonneg _) hB
  | succ k ih =>
    intro f φ B M hB hM hf hφ hfB hφM x hx
    rw [iteratedDeriv_succ']
    have hderiv_eq : deriv (fun y => f y * φ y) = fun y => deriv f y * φ y + f y * deriv φ y := by
      ext y
      exact deriv_mul (hf.differentiable (by simp) y) (hφ.differentiable (by simp) y)
    rw [hderiv_eq]
    have hdf : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := ContDiff.deriv' (by simpa using hf)
    have hdφ : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := ContDiff.deriv' (by simpa using hφ)
    have hadd : iteratedDeriv k (fun y => deriv f y * φ y + f y * deriv φ y) x =
        iteratedDeriv k (fun y => deriv f y * φ y) x +
        iteratedDeriv k (fun y => f y * deriv φ y) x := by
      exact iteratedDeriv_fun_add ((hdf.mul hφ).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        ((hf.mul hdφ).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    rw [hadd]
    have h1 : ‖iteratedDeriv k (fun y => deriv f y * φ y) x‖ ≤ 2 ^ k * B * M := by
      apply ih (deriv f) φ B M hB hM hdf hφ _ _ x hx
      · intro j hj y hy
        rw [← iteratedDeriv_succ']
        exact hfB (j + 1) (Nat.succ_le_succ hj) y hy
      · intro j hj y hy
        exact hφM j (hj.trans (Nat.le_succ k)) y hy
    have h2 : ‖iteratedDeriv k (fun y => f y * deriv φ y) x‖ ≤ 2 ^ k * B * M := by
      apply ih f (deriv φ) B M hB hM hf hdφ _ _ x hx
      · intro j hj y hy
        exact hfB j (hj.trans (Nat.le_succ k)) y hy
      · intro j hj y hy
        rw [← iteratedDeriv_succ']
        exact hφM (j + 1) (Nat.succ_le_succ hj) y hy
    calc ‖iteratedDeriv k (fun y => deriv f y * φ y) x +
            iteratedDeriv k (fun y => f y * deriv φ y) x‖
        ≤ ‖iteratedDeriv k (fun y => deriv f y * φ y) x‖ +
          ‖iteratedDeriv k (fun y => f y * deriv φ y) x‖ := norm_add_le _ _
      _ ≤ 2 ^ k * B * M + 2 ^ k * B * M := add_le_add h1 h2
      _ = 2 ^ (k + 1) * B * M := by ring

private lemma iteratedDeriv_exp_linear (c : ℂ) :
    ∀ (k : ℕ) (x : ℝ),
      iteratedDeriv k (fun y : ℝ => Complex.exp (c * (y : ℂ))) x =
        c ^ k * Complex.exp (c * (x : ℂ)) := by
  intro k
  induction k with
  | zero =>
    intro x; simp
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun y : ℝ => Complex.exp (c * (y : ℂ))) =
        fun y : ℝ => c * Complex.exp (c * (y : ℂ)) := by
      ext y
      have hlin : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c y := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
        simpa using h1.const_mul c
      simpa [mul_comm] using hlin.cexp.deriv
    have hexp_cd : ContDiffAt ℝ k (fun y : ℝ => Complex.exp (c * (y : ℂ))) x :=
      ((Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffAt).of_le
        (WithTop.coe_le_coe.mpr le_top)
    rw [hderiv, iteratedDeriv_const_mul c hexp_cd, ih x]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_426112.main := by
  intro K m C B T f hC hB hf hsupp hfB hT
  have h_part1 : ∀ φ : ℝ → ℂ, (∀ x ∈ K, φ x = 0) → T (fun x => f x * φ x) = 0 := by
    intro φ hφ
    have hzero : (fun x => f x * φ x) = 0 := by
      ext x
      by_cases hx : x ∈ K
      · simp [hφ x hx]
      · simp [hsupp x hx]
    rw [hzero, map_zero]
  have h_part2 : ∀ (φ : ℝ → ℂ) (M : ℝ), 0 ≤ M → ContDiff ℝ (⊤ : ℕ∞) φ →
      (∀ k ≤ m, ∀ x ∈ K, ‖iteratedDeriv k φ x‖ ≤ M) →
      ‖T (fun x => f x * φ x)‖ ≤ (C * 2 ^ m * B) * M := by
    intro φ M hM hφ hφM
    have hbound := hT (fun x => f x * φ x) (2 ^ m * B * M)
      (by positivity)
      (hf.mul hφ)
      (fun x hx => by simp [hsupp x hx])
      (fun k hk x hx => by
        have h1 := norm_iteratedDeriv_mul_le K k f φ B M hB hM hf hφ
          (fun j hj y hy => hfB j (hj.trans hk) y hy)
          (fun j hj y hy => hφM j (hj.trans hk) y hy) x hx
        have hpow : (2 : ℝ) ^ k ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hk
        have hBM : 0 ≤ B * M := mul_nonneg hB hM
        calc ‖iteratedDeriv k (fun y => f y * φ y) x‖
            ≤ 2 ^ k * B * M := h1
          _ = 2 ^ k * (B * M) := by ring
          _ ≤ 2 ^ m * (B * M) := mul_le_mul_of_nonneg_right hpow hBM
          _ = 2 ^ m * B * M := by ring)
    linarith
  refine ⟨h_part1, h_part2, ?_⟩
  intro ξ
  let c : ℂ := -Complex.I * (ξ : ℂ)
  have heq : (fun x : ℝ => f x * Complex.exp (-Complex.I * ((x : ℂ) * (ξ : ℂ)))) =
      (fun x : ℝ => f x * Complex.exp (c * (x : ℂ))) := by
    ext x
    congr 2
    simp only [c]; ring
  rw [heq]
  have hexp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => Complex.exp (c * (y : ℂ))) := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => c * (y : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    exact Complex.contDiff_exp.comp hlin
  apply h_part2 (fun y : ℝ => Complex.exp (c * (y : ℂ))) ((1 + |ξ|) ^ m)
    (by positivity) hexp_cd
  intro k hk x _
  rw [iteratedDeriv_exp_linear c k x, norm_mul, norm_pow]
  have hc_norm : ‖c‖ = |ξ| := by
    simp only [c, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp_norm : ‖Complex.exp (c * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (c * (x : ℂ)).re = 0 := by
      simp [c]
    rw [hre, Real.exp_zero]
  rw [hc_norm, hexp_norm, mul_one]
  calc |ξ| ^ k ≤ (1 + |ξ|) ^ k := pow_le_pow_left₀ (abs_nonneg _) (by linarith) k
    _ ≤ (1 + |ξ|) ^ m := pow_le_pow_right₀ (by linarith [abs_nonneg ξ]) hk
