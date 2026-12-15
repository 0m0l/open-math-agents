import OMAStatements.S_mo_269433

/-!
# Disproof of `mo-269433` (Unbounded-gradient counterexample for Δ_A ρ)

We disprove `OMA.S_mo_269433.main` at `n = 1`, `lam = 1`, `Lam = 3`.
Since the theorem imposes no bound on the derivatives of `A`, we choose the smooth, symmetric,
uniformly elliptic `1 × 1` matrix field
`A(y)_{0,0} = 2 + sin (2 * π * (y 0)^2)`,
which satisfies `1 ≤ A(y)_{0,0} ≤ 3` everywhere. At `x = (k : ℝ) • e₀` with `k : ℕ`, `k ≥ 1`,
the Euclidean norm agrees with `y ↦ y 0` on a neighborhood of `x`, so
`divAGradDist 1 A x = 4 * π * k`, contradicting `≤ K₁ / k + K₂` for sufficiently large `k`.
-/

open OMA.S_mo_269433

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269433.main) := by
  intro hmain
  obtain ⟨K₁, K₂, hK⟩ := hmain 1 1 3 (by norm_num) (by norm_num) (by norm_num)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ => ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
  have hcoord_apply : ∀ y : EuclideanSpace ℝ (Fin 1), coord y = y 0 := fun _ => rfl
  have he₀_apply : e₀ 0 = 1 := by
    simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  let A : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun y _ _ => 2 + Real.sin (2 * Real.pi * (coord y) ^ 2)
  have hA_smooth : ∀ i j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => A x i j) := by
    intro i j
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (coord x) ^ 2) :=
      coord.contDiff.pow 2
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => 2 * Real.pi * (coord x) ^ 2) :=
      contDiff_const.mul h1
    exact contDiff_const.add (Real.contDiff_sin.comp h2)
  have hA_symm : ∀ x, (A x).IsSymm := by
    intro x
    ext i j
    rfl
  have hA_upper : ∀ x (v w : EuclideanSpace ℝ (Fin 1)),
      ∑ i, ∑ j, v i * A x i j * w j ≤ 3 * ‖v‖ * ‖w‖ := by
    intro x v w
    simp only [Fin.sum_univ_one]
    have hsin : |2 + Real.sin (2 * Real.pi * (coord x) ^ 2)| ≤ 3 := by
      have hle := Real.abs_sin_le_one (2 * Real.pi * (coord x) ^ 2)
      rw [abs_le] at hle ⊢
      constructor <;> linarith
    have hv : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
    have hw : |w 0| ≤ ‖w‖ := PiLp.norm_apply_le w 0
    have hmul : |v 0 * A x 0 0 * w 0| ≤ 3 * ‖v‖ * ‖w‖ := by
      rw [abs_mul, abs_mul]
      calc |v 0| * |A x 0 0| * |w 0|
        _ ≤ ‖v‖ * 3 * ‖w‖ := by gcongr
        _ = 3 * ‖v‖ * ‖w‖ := by ring
    exact (le_abs_self _).trans hmul
  have hA_lower : ∀ x (v : EuclideanSpace ℝ (Fin 1)),
      1 * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, v i * A x i j * v j := by
    intro x v
    simp only [Fin.sum_univ_one]
    have hnorm : ‖v‖ ^ 2 = (v 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hsin : 1 ≤ A x 0 0 := by
      have hge := Real.neg_one_le_sin (2 * Real.pi * (coord x) ^ 2)
      dsimp [A]
      linarith
    rw [hnorm, one_mul]
    calc (v 0) ^ 2 = v 0 * 1 * v 0 := by ring
      _ ≤ v 0 * A x 0 0 * v 0 := by
        have hsq : 0 ≤ v 0 * v 0 := mul_self_nonneg (v 0)
        nlinarith
  let k : ℕ := Nat.ceil ((|K₁| + |K₂| + 1) / (4 * Real.pi)) + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
  let x : EuclideanSpace ℝ (Fin 1) := (k : ℝ) • e₀
  have hx_coord : x 0 = (k : ℝ) := by
    simp [x, he₀_apply]
  have hx_norm : ‖x‖ = (k : ℝ) := by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hk_pos.le]
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx_norm
    linarith
  have hbound := hK A hA_smooth hA_symm hA_upper hA_lower x hx_ne
  have hball_pos : ∀ y ∈ Metric.ball x (1 / 2 : ℝ), 0 < y 0 := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hdiff : |y 0 - x 0| ≤ ‖y - x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0
    have hlt : |y 0 - (k : ℝ)| < 1 / 2 := by
      rw [← hx_coord]
      exact hdiff.trans_lt hy
    rw [abs_lt] at hlt
    linarith
  have hnorm_eq_coord : ∀ y ∈ Metric.ball x (1 / 2 : ℝ), ‖y‖ = y 0 := by
    intro y hy
    have hy0 := hball_pos y hy
    have hsq : ‖y‖ ^ 2 = (y 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg y]
  have hinner_eq : ∀ y ∈ Metric.ball x (1 / 2 : ℝ),
      (∑ j, A y 0 j * fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) => ‖z‖) y (EuclideanSpace.single j 1)) =
        2 + Real.sin (2 * Real.pi * (coord y) ^ 2) := by
    intro y hy
    have hev : (fun z : EuclideanSpace ℝ (Fin 1) => ‖z‖) =ᶠ[nhds y] coord := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      exact hnorm_eq_coord z hz
    have hf : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) => ‖z‖) y = coord := by
      rw [hev.fderiv_eq]
      exact coord.hasFDerivAt.fderiv
    simp only [Fin.sum_univ_one]
    change A y 0 0 * fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) => ‖z‖) y e₀ = _
    rw [hf, hcoord_apply, he₀_apply, mul_one]
  have hdiv_eq : divAGradDist 1 A x = 4 * Real.pi * (k : ℝ) := by
    dsimp [divAGradDist]
    simp only [Fin.sum_univ_one]
    have hev : (fun y : EuclideanSpace ℝ (Fin 1) =>
        A y 0 0 * fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) => ‖z‖) y (EuclideanSpace.single 0 1))
        =ᶠ[nhds x] (fun y => 2 + Real.sin (2 * Real.pi * (coord y) ^ 2)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with y hy
      simpa only [Fin.sum_univ_one] using hinner_eq y hy
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) =>
        A y 0 0 * fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) => ‖z‖) y (EuclideanSpace.single 0 1)) x e₀ = _
    rw [hev.fderiv_eq]
    have hg : HasDerivAt (fun t : ℝ => 2 + Real.sin (2 * Real.pi * t ^ 2))
        (4 * Real.pi * (k : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) ^ 2)) (coord x) := by
      rw [hcoord_apply, hx_coord]
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (k : ℝ)) (k : ℝ) := by
        simpa using hasDerivAt_pow 2 (k : ℝ)
      have hmul : HasDerivAt (fun t : ℝ => 2 * Real.pi * t ^ 2)
          (2 * Real.pi * (2 * (k : ℝ))) (k : ℝ) :=
        hsq.const_mul (2 * Real.pi)
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t ^ 2))
          (Real.cos (2 * Real.pi * (k : ℝ) ^ 2) * (2 * Real.pi * (2 * (k : ℝ)))) (k : ℝ) :=
        hmul.sin
      have hconst := hsin.const_add 2
      have hderiv_eq : Real.cos (2 * Real.pi * (k : ℝ) ^ 2) * (2 * Real.pi * (2 * (k : ℝ))) =
          4 * Real.pi * (k : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) ^ 2) := by ring
      simpa only [hderiv_eq] using hconst
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => 2 + Real.sin (2 * Real.pi * (coord y) ^ 2))
        ((4 * Real.pi * (k : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) ^ 2)) • coord) x :=
      hg.comp_hasFDerivAt x coord.hasFDerivAt
    rw [hcomp.fderiv]
    simp only [smul_apply, smul_eq_mul, hcoord_apply, he₀_apply, mul_one]
    have hcos : Real.cos (2 * Real.pi * (k : ℝ) ^ 2) = 1 := by
      have harg : 2 * Real.pi * (k : ℝ) ^ 2 = ((k ^ 2 : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast
        ring
      rw [harg, Real.cos_nat_mul_two_pi]
    rw [hcos, mul_one]
  rw [hdiv_eq, hx_norm] at hbound
  have hceil : (|K₁| + |K₂| + 1) / (4 * Real.pi) < (k : ℝ) := by
    have hc : (|K₁| + |K₂| + 1) / (4 * Real.pi) ≤ (Nat.ceil ((|K₁| + |K₂| + 1) / (4 * Real.pi)) : ℝ) :=
      Nat.le_ceil _
    have hk_def : (k : ℝ) = (Nat.ceil ((|K₁| + |K₂| + 1) / (4 * Real.pi)) : ℝ) + 1 := by
      push_cast [k]
      rfl
    linarith
  have hpi : 0 < 4 * Real.pi := by positivity
  have hmul_k : |K₁| + |K₂| + 1 < 4 * Real.pi * (k : ℝ) := by
    exact (div_lt_iff₀' hpi).mp hceil
  have hK_ub : K₁ / (k : ℝ) + K₂ ≤ |K₁| + |K₂| := by
    have h1 : K₁ / (k : ℝ) ≤ |K₁| / (k : ℝ) := div_le_div_of_nonneg_right (le_abs_self K₁) hk_pos.le
    have h2 : |K₁| / (k : ℝ) ≤ |K₁| := div_le_self (abs_nonneg K₁) hk_ge_one
    linarith [le_abs_self K₂]
  linarith
