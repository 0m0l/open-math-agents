import OMAStatements.S_mo_393913

open MeasureTheory Filter
open scoped BigOperators Topology FourierTransform RealInnerProductSpace

namespace TaskAux

noncomputable section

-- We will work in dimension one.
abbrev E := OMA.S_mo_393913.Space 1

/-- Telescoping sums over integer intervals. -/
lemma sum_Icc_telescope (S : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc a (a + (n : ℤ)), (S (j + 1) - S j) = S (a + (n : ℤ) + 1) - S a := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h : a + ((n + 1 : ℕ) : ℤ) = (a + (n : ℤ)) + 1 := by push_cast; ring
      rw [h]
      have hins := Finset.insert_Icc_right_eq_Icc_succ (a := a) (b := a + (n : ℤ)) (by
        exact le_trans (le_add_of_nonneg_right (by positivity : (0:ℤ) ≤ n)) (Order.le_succ _))
      rw [Order.succ_eq_add_one] at hins
      rw [← hins, Finset.sum_insert (by simp), ih]
      ring

lemma sum_Icc_telescope' (S : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, (S (j + 1) - S j) = S (b + 1) - S a := by
  let n := (b - a).toNat
  have hn : (n : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.2 hab)
  have hb : a + (n : ℤ) = b := by rw [hn]; ring
  rw [← hb]
  exact sum_Icc_telescope S a n


/-- Dilation of a Schwartz function. -/
noncomputable def compSmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) (ha : a ≠ 0) (ψ : SchwartzMap E F) : SchwartzMap E F where
  toFun x := ψ (a • x)
  smooth' := (ψ.smooth _).comp (contDiff_const_smul (n := (⊤ : ℕ∞)) a)
  decay' k n := by
    obtain ⟨C, hC⟩ := ψ.decay' k n
    refine ⟨(|a| ^ n / |a| ^ k) * |C|, ?_⟩
    intro x
    have hn := congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := n) (f := ψ) a (ψ.smooth _)) x
    have hax : ‖a • x‖ = |a| * ‖x‖ := norm_smul a x
    have hak : |a| ^ k ≠ 0 := pow_ne_zero _ (abs_ne_zero.mpr ha)
    calc
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun z => ψ (a • z)) x‖
          = ‖x‖ ^ k * (|a| ^ n * ‖iteratedFDeriv ℝ n ψ (a • x)‖) := by
              rw [hn, norm_smul, norm_pow, Real.norm_eq_abs]
      _ = (|a| ^ n / |a| ^ k) * (‖a • x‖ ^ k * ‖iteratedFDeriv ℝ n ψ (a • x)‖) := by
              rw [hax, mul_pow]
              field_simp [hak]
      _ ≤ (|a| ^ n / |a| ^ k) * |C| := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact (hC (a • x)).trans (le_abs_self C)

/-- The radius where the basic cutoff reaches zero. -/
def r0 : ℝ := 5 / 4
/-- The radius where the basic cutoff is one. -/
def a0 : ℝ := 6 / 5
/-- The denominator in the transition function. -/
def den : ℝ := r0 ^ 2 - a0 ^ 2

theorem den_pos : 0 < den := by norm_num [den, r0, a0]

/-- A radial cutoff which is one on the ball of radius `6/5` and zero outside
the ball of radius `5/4`. -/
def chi0fun (ξ : E) : ℝ :=
  Real.smoothTransition ((r0 ^ 2 - ‖ξ‖ ^ 2) / den)

theorem chi0fun_contDiff : ContDiff ℝ (⊤ : ℕ∞) chi0fun := by
  unfold chi0fun
  apply Real.smoothTransition.contDiff.comp
  exact (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _

theorem chi0fun_eq_one {ξ : E} (h : ‖ξ‖ ≤ a0) : chi0fun ξ = 1 := by
  unfold chi0fun
  apply Real.smoothTransition.one_of_one_le
  have hs : ‖ξ‖ ^ 2 ≤ a0 ^ 2 := by gcongr
  have hd := den_pos
  rw [le_div_iff₀ hd]
  unfold den
  nlinarith

theorem chi0fun_eq_zero {ξ : E} (h : r0 ≤ ‖ξ‖) : chi0fun ξ = 0 := by
  unfold chi0fun
  apply Real.smoothTransition.zero_of_nonpos
  have hr0 : 0 ≤ r0 := by norm_num [r0]
  have hs : r0 ^ 2 ≤ ‖ξ‖ ^ 2 := by gcongr
  have hd := den_pos
  apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hd)
  nlinarith

theorem chi0fun_nonneg (ξ : E) : 0 ≤ chi0fun ξ := Real.smoothTransition.nonneg _
theorem chi0fun_le_one (ξ : E) : chi0fun ξ ≤ 1 := Real.smoothTransition.le_one _

theorem chi0fun_anti {ξ η : E} (h : ‖ξ‖ ≤ ‖η‖) : chi0fun η ≤ chi0fun ξ := by
  unfold chi0fun
  apply Real.smoothTransition.monotone
  apply div_le_div_of_nonneg_right _ (le_of_lt den_pos)
  have : ‖ξ‖ ^ 2 ≤ ‖η‖ ^ 2 := by gcongr
  linarith

theorem chi0fun_support_subset : Function.support chi0fun ⊆ Metric.closedBall (0 : E) r0 := by
  intro ξ hξ
  simp only [Function.mem_support, ne_eq] at hξ
  by_contra hc
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hc
  exact hξ (chi0fun_eq_zero (le_of_lt hc))

theorem chi0fun_hasCompactSupport : HasCompactSupport chi0fun := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) r0)
  exact chi0fun_support_subset

/-- The basic cutoff as a Schwartz function. -/
noncomputable def χ : SchwartzMap E ℝ := chi0fun_hasCompactSupport.toSchwartzMap chi0fun_contDiff

theorem χ_apply (ξ : E) : χ ξ = chi0fun ξ := rfl

theorem χ_tsupport_subset : tsupport (χ : E → ℝ) ⊆ Metric.ball (0 : E) (4 / 3 : ℝ) := by
  have h : tsupport (χ : E → ℝ) ⊆ Metric.closedBall (0 : E) r0 := by
    apply closure_minimal _ (Metric.isClosed_closedBall)
    exact chi0fun_support_subset
  exact h.trans (Metric.closedBall_subset_ball (by norm_num [r0]))



/-- The Littlewood-Paley bump function, as the difference of two dilates of the cutoff. -/
noncomputable def φ : SchwartzMap E ℝ := compSmul (1 / 2) (by norm_num) χ - χ

theorem φ_apply (ξ : E) : φ ξ = χ ((1 / 2 : ℝ) • ξ) - χ ξ := rfl

theorem χ_anti {ξ η : E} (h : ‖ξ‖ ≤ ‖η‖) : χ η ≤ χ ξ := chi0fun_anti h

theorem chi0fun_congr_norm {ξ η : E} (h : ‖ξ‖ = ‖η‖) : chi0fun ξ = chi0fun η := by
  unfold chi0fun
  rw [h]

theorem φ_nonneg (ξ : E) : 0 ≤ φ ξ := by
  rw [φ_apply, sub_nonneg]
  apply χ_anti
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  nlinarith [norm_nonneg ξ]

theorem φ_le_one (ξ : E) : φ ξ ≤ 1 := by
  rw [φ_apply]
  have h1 := chi0fun_le_one ((1 / 2 : ℝ) • ξ)
  have h2 := chi0fun_nonneg ξ
  change chi0fun ((1 / 2 : ℝ) • ξ) - chi0fun ξ ≤ 1
  linarith

theorem φ_radial {ξ η : E} (h : ‖ξ‖ = ‖η‖) : φ ξ = φ η := by
  rw [φ_apply, φ_apply]
  have hn : ‖(1 / 2 : ℝ) • ξ‖ = ‖(1 / 2 : ℝ) • η‖ := by
    rw [norm_smul, norm_smul, h]
  have hχ : χ ((1 / 2 : ℝ) • ξ) = χ ((1 / 2 : ℝ) • η) := chi0fun_congr_norm hn
  have hχ2 : χ ξ = χ η := chi0fun_congr_norm h
  rw [hχ, hχ2]

theorem φ_support_subset : Function.support φ ⊆ {ξ : E | (3 / 4 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (8 / 3 : ℝ)} := by
  intro ξ hξ
  simp only [Function.mem_support, ne_eq, φ_apply, sub_ne_zero] at hξ
  constructor
  · by_contra hc
    simp only [not_le] at hc
    apply hξ
    have h1 : ‖ξ‖ ≤ a0 := by norm_num [a0] at *; linarith
    have h2 : ‖(1 / 2 : ℝ) • ξ‖ ≤ a0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      nlinarith [norm_nonneg ξ]
    rw [χ_apply, χ_apply, chi0fun_eq_one h2, chi0fun_eq_one h1]
  · by_contra hc
    simp only [not_le] at hc
    apply hξ
    have h1 : r0 ≤ ‖ξ‖ := by norm_num [r0] at *; linarith
    have h2 : r0 ≤ ‖(1 / 2 : ℝ) • ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      norm_num [r0] at hc ⊢
      linarith
    rw [χ_apply, χ_apply, chi0fun_eq_zero h2, chi0fun_eq_zero h1]

theorem φ_tsupport_subset : tsupport (φ : E → ℝ) ⊆ {ξ : E | (3 / 4 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (8 / 3 : ℝ)} := by
  apply closure_minimal φ_support_subset
  have : {ξ : E | (3 / 4 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (8 / 3 : ℝ)} = norm ⁻¹' Set.Icc (3 / 4 : ℝ) (8 / 3 : ℝ) := rfl
  rw [this]
  exact isClosed_Icc.preimage continuous_norm

/-- The cutoff is one on its plateau. -/
theorem χ_eq_one {ξ : E} (h : ‖ξ‖ ≤ a0) : χ ξ = 1 := chi0fun_eq_one h

/-- The cutoff is zero outside its support. -/
theorem χ_eq_zero {ξ : E} (h : r0 ≤ ‖ξ‖) : χ ξ = 0 := chi0fun_eq_zero h

/-- The dilation identity for the bump. -/
theorem scaledSymbol_φ (j : ℤ) (ξ : E) :
    OMA.S_mo_393913.scaledSymbol φ j ξ = χ ((2 : ℝ) ^ (-(j + 1)) • ξ) - χ ((2 : ℝ) ^ (-j) • ξ) := by
  unfold OMA.S_mo_393913.scaledSymbol
  rw [φ_apply]
  congr 2
  rw [smul_smul]
  congr 1
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h3 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
  rw [h3, ← zpow_add₀ h2]
  congr 1
  ring


/-- The value of the basic cutoff at the origin is one. -/
theorem χ_zero : χ (0 : E) = 1 := by
  apply chi0fun_eq_one
  simp [a0]
  norm_num [a0]

theorem tendsto_χ_neg_pow (ξ : E) :
    Tendsto (fun n : ℕ => χ ((2 : ℝ) ^ (-(n : ℤ)) • ξ)) atTop (𝓝 1) := by
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) = fun n : ℕ => (1 / 2 : ℝ) ^ n := by
      ext n
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      norm_num
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hv : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ)) • ξ) atTop (𝓝 (0 : E)) := by
    simpa using hpow.smul_const ξ
  have hc := (χ.continuous.tendsto (0 : E)).comp hv
  simpa only [Function.comp_def, χ_zero] using hc

theorem tendsto_χ_pos_pow {ξ : E} (hξ : ξ ≠ 0) :
    Tendsto (fun n : ℕ => χ ((2 : ℝ) ^ (n : ℤ) • ξ)) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun n : ℕ => ‖(2 : ℝ) ^ (n : ℤ) • ξ‖) atTop atTop := by
    have heq : (fun n : ℕ => ‖(2 : ℝ) ^ (n : ℤ) • ξ‖) = fun n : ℕ => (2 : ℝ) ^ n * ‖ξ‖ := by
      ext n
      rw [norm_smul, norm_zpow, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      norm_cast
    rw [heq]
    exact Tendsto.atTop_mul_const (norm_pos_iff.mpr hξ) (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hnorm.eventually_ge_atTop r0] with n hn
  exact chi0fun_eq_zero hn

theorem sum_range_scaled_φ (ξ : E) (n : ℕ) :
    ∑ j ∈ Finset.range n, OMA.S_mo_393913.scaledSymbol φ (j : ℤ) ξ =
      χ ((2 : ℝ) ^ (-(n : ℤ)) • ξ) - χ ξ := by
  have hf0 : χ ((2 : ℝ) ^ (-((0 : ℕ) : ℤ)) • ξ) = χ ξ := by
    norm_num
  rw [← hf0]
  rw [← Finset.sum_range_sub (fun j : ℕ => χ ((2 : ℝ) ^ (-(j : ℤ)) • ξ)) n]
  apply Finset.sum_congr rfl
  intro j _
  exact scaledSymbol_φ j ξ

theorem hasSum_nonneg_φ (ξ : E) :
    HasSum (fun j : ℕ => OMA.S_mo_393913.scaledSymbol φ (j : ℤ) ξ) (1 - χ ξ) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => φ_nonneg _) _).2
  have h := (tendsto_χ_neg_pow ξ).sub_const (χ ξ)
  exact h.congr (fun n => (sum_range_scaled_φ ξ n).symm)

theorem summable_scaled_φ (ξ : E) :
    Summable (fun j : ℤ => OMA.S_mo_393913.scaledSymbol φ j ξ) := by
  apply summable_of_sum_le (c := 1) (fun j => φ_nonneg _)
  intro u
  by_cases hu : u.Nonempty
  · let a := u.min' hu
    let b := u.max' hu
    have hsub : u ⊆ Finset.Icc a b := by
      intro j hj
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le u j hj, Finset.le_max' u j hj⟩
    have hle : ∑ j ∈ u, OMA.S_mo_393913.scaledSymbol φ j ξ ≤ ∑ j ∈ Finset.Icc a b, OMA.S_mo_393913.scaledSymbol φ j ξ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro j _ _
      exact φ_nonneg _
    refine hle.trans ?_
    have htel : ∑ j ∈ Finset.Icc a b, OMA.S_mo_393913.scaledSymbol φ j ξ =
        χ ((2 : ℝ) ^ (-(b + 1)) • ξ) - χ ((2 : ℝ) ^ (-a) • ξ) := by
      rw [← sum_Icc_telescope' (fun j => χ ((2 : ℝ) ^ (-j) • ξ)) (Finset.min'_le u _ (Finset.max'_mem u hu))]
      apply Finset.sum_congr rfl
      intro j hj
      exact scaledSymbol_φ j ξ
    rw [htel]
    have h1 : χ ((2 : ℝ) ^ (-(b + 1)) • ξ) ≤ 1 := chi0fun_le_one _
    have h2 : 0 ≤ χ ((2 : ℝ) ^ (-a) • ξ) := chi0fun_nonneg _
    linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hu]

theorem hasSum_scaled_φ {ξ : E} (hξ : ξ ≠ 0) :
    HasSum (fun j : ℤ => OMA.S_mo_393913.scaledSymbol φ j ξ) 1 := by
  have hsum := summable_scaled_φ ξ
  refine hasSum_of_subseq_of_summable hsum.norm (Finset.tendsto_Icc_neg (R := ℤ)) ?_
  have htel : ∀ n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) n, OMA.S_mo_393913.scaledSymbol φ j ξ =
        χ ((2 : ℝ) ^ (-((n : ℤ) + 1)) • ξ) - χ ((2 : ℝ) ^ (-(-(n : ℤ))) • ξ) := by
    intro n
    have hab : (-(n : ℤ)) ≤ n := by omega
    rw [← sum_Icc_telescope' (fun j => χ ((2 : ℝ) ^ (-j) • ξ)) hab]
    apply Finset.sum_congr rfl
    intro j _
    exact scaledSymbol_φ j ξ
  have h1 : Tendsto (fun n : ℕ => χ ((2 : ℝ) ^ (-((n : ℤ) + 1)) • ξ)) atTop (𝓝 1) := by
    have h := tendsto_χ_neg_pow ξ
    have hshift := (tendsto_add_atTop_iff_nat 1).mpr h
    simpa only [Nat.cast_add, Nat.cast_one] using hshift
  have h2 := tendsto_χ_pos_pow hξ
  have h := h1.sub h2
  simpa only [htel, neg_neg, sub_zero] using h

/-- The bump is one on the plateau between the two scales. -/
theorem φ_eq_one {ξ : E} (hlo : (5 / 4 : ℝ) ≤ ‖ξ‖) (hhi : ‖ξ‖ ≤ (12 / 5 : ℝ)) : φ ξ = 1 := by
  rw [φ_apply]
  have h2 : χ ((1 / 2 : ℝ) • ξ) = 1 := by
    apply chi0fun_eq_one
    have hn : ‖(1 / 2 : ℝ) • ξ‖ = (1 / 2) * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
    rw [hn]
    have ha0 : a0 = 6 / 5 := rfl
    rw [ha0]
    linarith
  have h3 : χ ξ = 0 := by
    apply chi0fun_eq_zero
    have hr0 : r0 = 5 / 4 := rfl
    rw [hr0]
    exact hlo
  linarith

/-- The centre of the bump, in Mathlib Fourier coordinates. -/
noncomputable def ξ0 : E := EuclideanSpace.single 0 ((17 / 12 : ℝ) / (2 * Real.pi))

theorem ξ0_norm : ‖ξ0‖ = (17 / 12 : ℝ) / (2 * Real.pi) := by
  unfold ξ0 EuclideanSpace.single
  rw [PiLp.norm_single]
  exact abs_of_nonneg (by positivity)

theorem two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

/-- A small bump around the centre. -/
noncomputable def bumpPos : ContDiffBump ξ0 :=
  ⟨(1 / 48 : ℝ) / (2 * Real.pi), (1 / 24 : ℝ) / (2 * Real.pi),
    div_pos (by norm_num) two_pi_pos,
    div_lt_div_of_pos_right (by norm_num) two_pi_pos⟩

/-- The symmetrised bump function. -/
noncomputable def ηfun : E → ℝ := fun ξ => bumpPos ξ + bumpPos (-ξ)

theorem ηfun_contDiff : ContDiff ℝ (⊤ : ℕ∞) ηfun := by
  unfold ηfun
  exact bumpPos.contDiff.add (bumpPos.contDiff.comp contDiff_neg)

theorem ηfun_hasCompactSupport : HasCompactSupport ηfun := by
  unfold ηfun
  exact bumpPos.hasCompactSupport.add (bumpPos.hasCompactSupport.comp_homeomorph (Homeomorph.neg E))

/-- The bump as a Schwartz function. -/
noncomputable def η : SchwartzMap E ℝ :=
  ηfun_hasCompactSupport.toSchwartzMap ηfun_contDiff

theorem η_apply (ξ : E) : η ξ = ηfun ξ := rfl

theorem η_nonneg (ξ : E) : 0 ≤ η ξ := by
  rw [η_apply, ηfun]
  exact add_nonneg bumpPos.nonneg bumpPos.nonneg

theorem η_even (ξ : E) : η (-ξ) = η ξ := by
  rw [η_apply, η_apply, ηfun, ηfun, neg_neg]
  exact add_comm _ _

/-- The angular-frequency support of the bump lies in a small interval
inside the plateau where φ equals one. -/
theorem η_support {ξ : E} (h : η ξ ≠ 0) :
    (11 / 8 : ℝ) < 2 * Real.pi * ‖ξ‖ ∧ 2 * Real.pi * ‖ξ‖ < (35 / 24 : ℝ) := by
  rw [η_apply, ηfun] at h
  have hne : bumpPos ξ ≠ 0 ∨ bumpPos (-ξ) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h (by rw [hc.1, hc.2, add_zero])
  have hball : ξ ∈ Metric.ball ξ0 bumpPos.rOut ∨ (-ξ) ∈ Metric.ball ξ0 bumpPos.rOut := by
    rcases hne with hne | hne
    · left
      have : ξ ∈ Function.support bumpPos := hne
      rwa [bumpPos.support_eq] at this
    · right
      have : (-ξ) ∈ Function.support bumpPos := hne
      rwa [bumpPos.support_eq] at this
  have hdist : ‖ξ - ξ0‖ < bumpPos.rOut ∨ ‖-ξ - ξ0‖ < bumpPos.rOut := by
    rcases hball with hball | hball
    · left
      simpa only [dist_eq_norm] using Metric.mem_ball.mp hball
    · right
      simpa only [dist_eq_norm] using Metric.mem_ball.mp hball
  have hnorm : |‖ξ‖ - ‖ξ0‖| < bumpPos.rOut := by
    rcases hdist with hdist | hdist
    · exact (abs_norm_sub_norm_le _ _).trans_lt hdist
    · have : |‖-ξ‖ - ‖ξ0‖| < bumpPos.rOut := (abs_norm_sub_norm_le _ _).trans_lt hdist
      rwa [norm_neg] at this
  have hr : bumpPos.rOut = (1 / 24 : ℝ) / (2 * Real.pi) := rfl
  have h2 := mul_lt_mul_of_pos_left hnorm two_pi_pos
  rw [hr, mul_div_cancel₀ _ (ne_of_gt two_pi_pos)] at h2
  have hnorm0 : 2 * Real.pi * ‖ξ0‖ = 17 / 12 := by
    rw [ξ0_norm, mul_div_cancel₀ _ (ne_of_gt two_pi_pos)]
  have habs : |2 * Real.pi * ‖ξ‖ - 17 / 12| < 1 / 24 := by
    have heq : 2 * Real.pi * ‖ξ‖ - 17 / 12 = 2 * Real.pi * (‖ξ‖ - ‖ξ0‖) := by
      rw [mul_sub, hnorm0]
    rw [heq, abs_mul, abs_of_pos two_pi_pos]
    exact h2
  have h1 := abs_lt.mp habs
  constructor <;> linarith

/-- The bump is strictly positive on a small ball around its centre. -/
theorem η_pos_of_mem_ball {ξ : E} (h : ξ ∈ Metric.ball ξ0 bumpPos.rOut) : 0 < η ξ := by
  rw [η_apply, ηfun]
  exact add_pos_of_pos_of_nonneg (bumpPos.pos_of_mem_ball h) bumpPos.nonneg

/-- The bump has positive integral. -/
theorem η_integral_pos : 0 < ∫ ξ, η ξ ∂volume := by
  apply (integral_pos_iff_support_of_nonneg η_nonneg η.integrable).2
  have hsub : Metric.ball ξ0 bumpPos.rOut ⊆ Function.support η := by
    intro ξ hξ
    exact ne_of_gt (η_pos_of_mem_ball hξ)
  exact (Metric.measure_ball_pos volume _ bumpPos.rOut_pos).trans_le (measure_mono hsub)

/-- The angular frequency support lies in the plateau where φ is one. -/
theorem φ_one_of_η_support {ξ : E} (h : η ξ ≠ 0) : φ ((2 * Real.pi) • ξ) = 1 := by
  have hs := η_support h
  apply φ_eq_one
  · have hn : ‖(2 * Real.pi) • ξ‖ = 2 * Real.pi * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pi_pos]
    rw [hn]
    linarith
  · have hn : ‖(2 * Real.pi) • ξ‖ = 2 * Real.pi * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pi_pos]
    rw [hn]
    linarith

/-- The complexification of the bump. -/
noncomputable def ηℂ : SchwartzMap E ℂ := η.postcompCLM Complex.ofRealCLM

theorem ηℂ_apply (ξ : E) : ηℂ ξ = (η ξ : ℂ) := rfl

theorem ηℂ_even (ξ : E) : ηℂ (-ξ) = ηℂ ξ := by
  rw [ηℂ_apply, ηℂ_apply, η_even]

/-- The real-valued wavelet, obtained as the inverse Fourier transform of the bump. -/
noncomputable def ψ : SchwartzMap E ℝ := (𝓕⁻ ηℂ).postcompCLM Complex.reCLM

theorem ψ_apply (x : E) : ψ x = (𝓕⁻ ηℂ x).re := rfl

/-- The bump is even, so its Fourier transform is even. -/
theorem fourier_ηℂ_even (y : E) : 𝓕 ηℂ (-y) = 𝓕 ηℂ y := by
  have hcomp : (ηℂ : E → ℂ) ∘ (LinearIsometryEquiv.neg ℝ (E := E)) = ηℂ := by
    ext v
    exact ηℂ_even v
  have h := Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ (E := E)) (ηℂ : E → ℂ) y
  rw [hcomp] at h
  exact h.symm

/-- The inverse Fourier transform of the real even bump is real-valued. -/
theorem fourierInv_ηℂ_real (x : E) : (𝓕⁻ ηℂ x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have hz : 𝓕⁻ ηℂ x = 𝓕 ηℂ x := by
    have h := Real.fourierInv_eq_fourier_neg (ηℂ : E → ℂ) x
    rw [← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe] at h
    exact h.trans (fourier_ηℂ_even x)
  have hconj : (starRingEnd ℂ) (𝓕 ηℂ x) = 𝓕⁻ ηℂ x := by
    have hfc := congrFun (SchwartzMap.fourier_coe ηℂ) x
    have hic := congrFun (SchwartzMap.fourierInv_coe ηℂ) x
    rw [hfc, hic, Real.fourier_eq, Real.fourierInv_eq, ← integral_conj]
    apply integral_congr_ae
    filter_upwards with v
    simp only [Circle.smul_def, Real.fourierChar_apply, ηℂ_apply, smul_eq_mul]
    simp [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [hz]
  exact hconj.trans hz

/-- The complexification of ψ is the inverse Fourier transform of the bump. -/
theorem ψℂ_eq : ψ.postcompCLM Complex.ofRealCLM = 𝓕⁻ ηℂ := by
  ext x
  apply Complex.ext <;> simp [ψ_apply, fourierInv_ηℂ_real x]

/-- The Fourier transform of ψ is the bump. -/
theorem fourier_ψℂ_eq : 𝓕 (ψ.postcompCLM Complex.ofRealCLM) = ηℂ := by
  rw [ψℂ_eq]
  exact FourierTransform.fourier_fourierInv_eq ηℂ

/-- The wavelet has positive value at the origin. -/
theorem ψ_zero : ψ 0 = ∫ ξ, η ξ ∂volume := by
  have h0 := congrFun (SchwartzMap.fourierInv_coe ηℂ) 0
  rw [ψ_apply, h0, Real.fourierInv_eq]
  have hint : (∫ v : E, 𝐞 (⟪v, (0 : E)⟫ : ℝ) • ηℂ v ∂volume) = ∫ v : E, ηℂ v ∂volume := by
    apply integral_congr_ae
    filter_upwards with v
    simp
  rw [hint]
  have hre : (∫ v : E, ηℂ v ∂volume).re = ∫ v : E, (ηℂ v).re ∂volume := by
    simpa using (integral_re (μ := volume) ηℂ.integrable).symm
  rw [hre]
  apply integral_congr_ae
  filter_upwards with v
  rfl

theorem ψ_zero_pos : 0 < ψ 0 := by
  rw [ψ_zero]
  exact η_integral_pos

/-- The dyadic scale. -/
noncomputable def r : ℕ → ℝ := fun k => (2 : ℝ) ^ k

theorem r_pos (k : ℕ) : 0 < r k := by
  exact pow_pos (by norm_num) k

theorem r_ne_zero (k : ℕ) : r k ≠ 0 := ne_of_gt (r_pos k)

/-- A finite sum of small powers is bounded by the next power. -/
theorem sum_r_le (s : Finset ℕ) (K : ℕ) (hs : ∀ k ∈ s, k < K) :
    ∑ k ∈ s, r k ≤ r K := by
  have hsub : s ⊆ Finset.range K := by
    intro k hk
    exact Finset.mem_range.mpr (hs k hk)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => (r_pos k).le)
  refine hle.trans ?_
  unfold r
  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) K]
  have h2 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h2, div_one]
  exact sub_le_self _ (by positivity)

/-- A finite sum of inverse powers starting at `K` is bounded by twice the first term. -/
theorem sum_inv_r_le (s : Finset ℕ) (K : ℕ) (hs : ∀ k ∈ s, K ≤ k) :
    ∑ k ∈ s, (r k)⁻¹ ≤ 2 * (r K)⁻¹ := by
  by_cases hne : s.Nonempty
  · let N := s.max' hne
    have hsub : s ⊆ Finset.Icc K N := by
      intro k hk
      exact Finset.mem_Icc.mpr ⟨hs k hk, Finset.le_max' s k hk⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => inv_nonneg.mpr (r_pos k).le)
    refine hle.trans ?_
    have hIcc : Finset.Icc K N = Finset.Ico K (N + 1) := (Finset.Ico_add_one_right_eq_Icc K N).symm
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have hN : K ≤ N := hs _ (Finset.max'_mem s hne)
    have heq : ∀ i ∈ Finset.range (N + 1 - K), (r (K + i))⁻¹ = (r K)⁻¹ * (1 / 2 : ℝ) ^ i := by
      intro i _
      simp [r, pow_add, inv_pow, one_div, mul_comm]
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    calc
      (r K)⁻¹ * ∑ i ∈ Finset.range (N + 1 - K), (1 / 2 : ℝ) ^ i
          ≤ (r K)⁻¹ * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _)
            (inv_nonneg.mpr (r_pos K).le)
      _ = 2 * (r K)⁻¹ := mul_comm _ _
  · have hpos : (0 : ℝ) ≤ 2 * (r K)⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.mpr (r_pos K).le)
    simpa [Finset.not_nonempty_iff_eq_empty.mp hne] using hpos


/-- A dyadic scale adapted to a positive radius. -/
theorem exists_nat_pow_split {R : ℝ} (hR : 0 < R) :
    ∃ K : ℕ, R < r K ∧ (K = 0 ∨ r K ≤ 2 * R) := by
  have hex : ∃ n : ℕ, R < r n := pow_unbounded_of_one_lt R (by norm_num)
  let K := Nat.find hex
  refine ⟨K, Nat.find_spec hex, ?_⟩
  by_cases hK : K = 0
  · exact Or.inl hK
  · right
    have hKm : K - 1 < K := Nat.sub_one_lt hK
    have hmin := Nat.find_min hex hKm
    have hle : r (K - 1) ≤ R := le_of_not_gt hmin
    have hr : r K = 2 * r (K - 1) := by
      unfold r
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hK)]
      rw [pow_succ]
      ring
    rw [hr]
    linarith

/-- The alternating envelope of the coefficients. -/
noncomputable def A (k : ℕ) : ℝ := (-1 : ℝ) ^ k / Real.sqrt (k + 1)

/-- The coefficient of the wavelet. -/
noncomputable def a (k : ℕ) : ℝ := A k - A (k + 1)

theorem A_abs (k : ℕ) : |A k| = 1 / Real.sqrt (k + 1) := by
  unfold A
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem a_eq (k : ℕ) :
    a k = (-1 : ℝ) ^ k * (1 / Real.sqrt (k + 1) + 1 / Real.sqrt (k + 2)) := by
  unfold a A
  have hpow : (-1 : ℝ) ^ (k + 1) = -(-1 : ℝ) ^ k := by
    rw [pow_succ]
    ring
  rw [hpow]
  push_cast
  ring

/-- The product of the tail envelope and the wavelet coefficient is bounded below by a
harmonic term. -/
theorem A_add_two_mul_a_lower (m : ℕ) :
    1 / ((m : ℝ) + 3) ≤ A (m + 2) * a m := by
  have hcast : ((m + 2 : ℕ) : ℝ) + 1 = (m : ℝ) + 3 := by push_cast; ring
  have hA2 : A (m + 2) = (-1 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 3) := by
    unfold A
    have hpow : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by
      rw [pow_add]
      norm_num
    rw [hpow, hcast]
  have hsign : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm]
    simp
  have hsqrt1 : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt2 : 0 < Real.sqrt ((m : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt3 : 0 < Real.sqrt ((m : ℝ) + 3) := Real.sqrt_pos.mpr (by positivity)
  have hprod : A (m + 2) * a m =
      (1 / Real.sqrt ((m : ℝ) + 3)) *
        (1 / Real.sqrt ((m : ℝ) + 1) + 1 / Real.sqrt ((m : ℝ) + 2)) := by
    rw [hA2, a_eq]
    calc (-1 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 3) *
          ((-1 : ℝ) ^ m * (1 / Real.sqrt ((m : ℝ) + 1) + 1 / Real.sqrt ((m : ℝ) + 2)))
        = ((-1 : ℝ) ^ m) ^ 2 *
            (1 / Real.sqrt ((m : ℝ) + 1) + 1 / Real.sqrt ((m : ℝ) + 2)) /
              Real.sqrt ((m : ℝ) + 3) := by ring
      _ = (1 / Real.sqrt ((m : ℝ) + 1) + 1 / Real.sqrt ((m : ℝ) + 2)) /
              Real.sqrt ((m : ℝ) + 3) := by rw [hsign, one_mul]
      _ = (1 / Real.sqrt ((m : ℝ) + 3)) *
            (1 / Real.sqrt ((m : ℝ) + 1) + 1 / Real.sqrt ((m : ℝ) + 2)) := by ring
  have hsumge : 1 / Real.sqrt ((m : ℝ) + 2) ≤
      1 / Real.sqrt ((m : ℝ) + 1) + 1 / Real.sqrt ((m : ℝ) + 2) :=
    le_add_of_nonneg_left (one_div_nonneg.mpr hsqrt1.le)
  have hmain : (1 / Real.sqrt ((m : ℝ) + 3)) * (1 / Real.sqrt ((m : ℝ) + 2)) ≤
      A (m + 2) * a m := by
    rw [hprod]
    exact mul_le_mul_of_nonneg_left hsumge (one_div_nonneg.mpr hsqrt3.le)
  have hsqrt23 : Real.sqrt ((m : ℝ) + 2) ≤ Real.sqrt ((m : ℝ) + 3) :=
    Real.sqrt_le_sqrt (by linarith)
  have hprod2 : Real.sqrt ((m : ℝ) + 3) * Real.sqrt ((m : ℝ) + 2) ≤ (m : ℝ) + 3 := by
    calc Real.sqrt ((m : ℝ) + 3) * Real.sqrt ((m : ℝ) + 2)
        ≤ Real.sqrt ((m : ℝ) + 3) * Real.sqrt ((m : ℝ) + 3) :=
          mul_le_mul_of_nonneg_left hsqrt23 (Real.sqrt_nonneg _)
      _ = (m : ℝ) + 3 := Real.mul_self_sqrt (by positivity)
  have hposprod : 0 < Real.sqrt ((m : ℝ) + 3) * Real.sqrt ((m : ℝ) + 2) :=
    mul_pos hsqrt3 hsqrt2
  have hdiv := one_div_le_one_div_of_le hposprod hprod2
  have hsplit : 1 / (Real.sqrt ((m : ℝ) + 3) * Real.sqrt ((m : ℝ) + 2)) =
      (1 / Real.sqrt ((m : ℝ) + 3)) * (1 / Real.sqrt ((m : ℝ) + 2)) := by
    rw [div_mul_div_comm, one_mul]
  exact hdiv.trans_eq hsplit |>.trans hmain

/-- The dyadic wavelet. -/
noncomputable def wavelet (k : ℕ) : SchwartzMap E ℝ :=
  compSmul (r k)⁻¹ (inv_ne_zero (r_ne_zero k)) ψ

theorem wavelet_apply (k : ℕ) (x : E) : wavelet k x = ψ ((r k)⁻¹ • x) := rfl

/-- The wavelet is Lipschitz. -/
theorem ψ_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E, ‖ψ y - ψ x‖ ≤ L * ‖y - x‖ := by
  obtain ⟨L0, hL0⟩ := ψ.decay' 0 1
  have hnn : 0 ≤ L0 := by
    have h := hL0 0
    have hp : 0 ≤ ‖(0 : E)‖ ^ 0 * ‖iteratedFDeriv ℝ 1 ψ 0‖ := by positivity
    exact hp.trans h
  refine ⟨L0, hnn, fun x y => ?_⟩
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ) (C := L0)
  · intro x _
    exact ψ.differentiableAt
  · intro x _
    have h := hL0 x
    simp only [pow_zero, one_mul] at h
    rwa [← norm_iteratedFDeriv_one]
  · exact convex_univ
  · trivial
  · trivial

/-- The wavelet has first-order decay. -/
theorem ψ_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖x‖ * ‖ψ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ψ.decay' 1 0
  have hnn : 0 ≤ C := by
    have h := hC 0
    have hp : 0 ≤ ‖(0 : E)‖ ^ 1 * ‖iteratedFDeriv ℝ 0 ψ 0‖ := by positivity
    exact hp.trans h
  exact ⟨C, hnn, fun x => by
    have h := hC x
    rw [pow_one, norm_iteratedFDeriv_zero] at h
    exact h⟩

/-- The wavelet is bounded. -/
theorem ψ_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ‖ψ x‖ ≤ B := by
  obtain ⟨B, hB⟩ := ψ.decay' 0 0
  have hnn : 0 ≤ B := by
    have h := hB 0
    have hp : 0 ≤ ‖(0 : E)‖ ^ 0 * ‖iteratedFDeriv ℝ 0 ψ 0‖ := by positivity
    exact hp.trans h
  exact ⟨B, hnn, fun x => by
    have h := hB x
    simp only [pow_zero, one_mul] at h
    rwa [norm_iteratedFDeriv_zero] at h⟩

/-- A global Lipschitz constant for the wavelet. -/
noncomputable def Lψ : ℝ := Classical.choose ψ_lipschitz

theorem Lψ_spec : 0 ≤ Lψ ∧ ∀ x y : E, ‖ψ y - ψ x‖ ≤ Lψ * ‖y - x‖ :=
  Classical.choose_spec ψ_lipschitz

/-- A first-order decay constant for the wavelet. -/
noncomputable def Cψ : ℝ := Classical.choose ψ_decay

theorem Cψ_spec : 0 ≤ Cψ ∧ ∀ x : E, ‖x‖ * ‖ψ x‖ ≤ Cψ :=
  Classical.choose_spec ψ_decay

/-- A uniform bound for the wavelet. -/
noncomputable def Bψ : ℝ := Classical.choose ψ_bdd

theorem Bψ_spec : 0 ≤ Bψ ∧ ∀ x : E, ‖ψ x‖ ≤ Bψ :=
  Classical.choose_spec ψ_bdd

/-- The constant in the interval estimate. -/
noncomputable def Kψ : ℝ := 2 * Bψ + (6 * Cψ + 2 * Lψ)

theorem Kψ_nonneg : 0 ≤ Kψ := by
  unfold Kψ
  have := Bψ_spec.1
  have := Cψ_spec.1
  have := Lψ_spec.1
  positivity

/-- Difference of consecutive wavelets, Lipschitz bound. -/
theorem wavelet_diff_lip {L : ℝ} (hLnn : 0 ≤ L) (hL : ∀ x y : E, ‖ψ y - ψ x‖ ≤ L * ‖y - x‖)
    (k : ℕ) (x : E) :
    ‖wavelet (k + 1) x - wavelet k x‖ ≤ L * (r k)⁻¹ * ‖x‖ := by
  have hr : r (k + 1) = 2 * r k := by
    unfold r
    rw [pow_succ]
    ring
  have ha : (r (k + 1))⁻¹ = (r k)⁻¹ / 2 := by
    rw [hr]
    field_simp [r_ne_zero k]
  have hdist : (r (k + 1))⁻¹ • x - (r k)⁻¹ • x = -((r (k + 1))⁻¹ • x) := by
    rw [ha]
    have : (r k)⁻¹ / 2 - (r k)⁻¹ = -((r k)⁻¹ / 2) := by ring
    rw [← sub_smul, this, neg_smul]
  have hnorm : ‖(r (k + 1))⁻¹ • x - (r k)⁻¹ • x‖ = (r (k + 1))⁻¹ * ‖x‖ := by
    rw [hdist, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (r_pos _))]
  have hle : (r (k + 1))⁻¹ ≤ (r k)⁻¹ := by
    apply (inv_le_inv₀ (r_pos (k + 1)) (r_pos k)).mpr
    unfold r
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
  calc
    ‖wavelet (k + 1) x - wavelet k x‖
        = ‖ψ ((r (k + 1))⁻¹ • x) - ψ ((r k)⁻¹ • x)‖ := rfl
    _ ≤ L * ‖(r (k + 1))⁻¹ • x - (r k)⁻¹ • x‖ := hL _ _
    _ = L * ((r (k + 1))⁻¹ * ‖x‖) := by rw [hnorm]
    _ ≤ L * ((r k)⁻¹ * ‖x‖) := by
        apply mul_le_mul_of_nonneg_left _ hLnn
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = L * (r k)⁻¹ * ‖x‖ := by ring

/-- Difference of consecutive wavelets, decay bound. -/
theorem wavelet_diff_decay {C : ℝ} (hC : ∀ x : E, ‖x‖ * ‖ψ x‖ ≤ C)
    (k : ℕ) {x : E} (hx : x ≠ 0) :
    ‖wavelet (k + 1) x - wavelet k x‖ ≤ 3 * C * r k / ‖x‖ := by
  have hR : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hbd : ∀ j : ℕ, ‖ψ ((r j)⁻¹ • x)‖ ≤ C * r j / ‖x‖ := by
    intro j
    have h := hC ((r j)⁻¹ • x)
    have hnorm : ‖(r j)⁻¹ • x‖ = (r j)⁻¹ * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (r_pos j))]
    rw [hnorm] at h
    have hmul := mul_le_mul_of_nonneg_left h (r_pos j).le
    have hcancel : r j * ((r j)⁻¹ * ‖x‖ * ‖ψ ((r j)⁻¹ • x)‖) = ‖x‖ * ‖ψ ((r j)⁻¹ • x)‖ := by
      calc
        r j * ((r j)⁻¹ * ‖x‖ * ‖ψ ((r j)⁻¹ • x)‖)
            = (r j * (r j)⁻¹) * (‖x‖ * ‖ψ ((r j)⁻¹ • x)‖) := by ring
        _ = ‖x‖ * ‖ψ ((r j)⁻¹ • x)‖ := by rw [mul_inv_cancel₀ (r_ne_zero j), one_mul]
    rw [hcancel] at hmul
    rw [le_div_iff₀ hR]
    calc
      ‖ψ ((r j)⁻¹ • x)‖ * ‖x‖ = ‖x‖ * ‖ψ ((r j)⁻¹ • x)‖ := mul_comm _ _
      _ ≤ r j * C := hmul
      _ = C * r j := mul_comm _ _
  calc
    ‖wavelet (k + 1) x - wavelet k x‖
        ≤ ‖wavelet (k + 1) x‖ + ‖wavelet k x‖ := norm_sub_le _ _
    _ ≤ C * r (k + 1) / ‖x‖ + C * r k / ‖x‖ := add_le_add (hbd _) (hbd _)
    _ = 3 * C * r k / ‖x‖ := by
        have hr : r (k + 1) = 2 * r k := by
          unfold r
          rw [pow_succ]
          ring
        rw [hr]
        field_simp [hR.ne']
        ring

/-- The scale-splitting bound for a finite collection of consecutive wavelet differences. -/
theorem sum_wavelet_diff_le {L C : ℝ} (hLnn : 0 ≤ L)
    (hL : ∀ x y : E, ‖ψ y - ψ x‖ ≤ L * ‖y - x‖)
    (hC : ∀ x : E, ‖x‖ * ‖ψ x‖ ≤ C) (s : Finset ℕ) (x : E) :
    ∑ k ∈ s, ‖wavelet (k + 1) x - wavelet k x‖ ≤ 6 * C + 2 * L := by
  have hCnn : 0 ≤ C := by
    have h := hC 0
    simpa using h
  by_cases hx : x = 0
  · have hzero : ∑ k ∈ s, ‖wavelet (k + 1) x - wavelet k x‖ = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      simp [wavelet_apply, hx]
    rw [hzero]
    exact add_nonneg (mul_nonneg (by norm_num) hCnn) (mul_nonneg (by norm_num) hLnn)
  · have hR : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨K, hK, hsplit⟩ := exists_nat_pow_split hR
    let s1 := s.filter (· < K)
    let s2 := s.filter (K ≤ ·)
    have hs2 : s.filter (fun k => ¬ k < K) = s2 := by
      ext k
      simp [s2, not_lt]
    have hsplitSum := Finset.sum_filter_add_sum_filter_not s (· < K)
      (fun k => ‖wavelet (k + 1) x - wavelet k x‖)
    rw [hs2] at hsplitSum
    have hlow_sum : ∑ k ∈ s1, r k ≤ 2 * ‖x‖ := by
      rcases hsplit with hK0 | hK2
      · have he : s1 = ∅ := by
          ext k
          simp [s1, hK0]
        rw [he]
        simp [hR.le]
      · exact (sum_r_le s1 K (fun k hk => (Finset.mem_filter.mp hk).2)).trans hK2
    have hlow : ∑ k ∈ s1, ‖wavelet (k + 1) x - wavelet k x‖ ≤ 6 * C := by
      have h3C : 0 ≤ 3 * C / ‖x‖ := div_nonneg (mul_nonneg (by norm_num) hCnn) hR.le
      calc
        ∑ k ∈ s1, ‖wavelet (k + 1) x - wavelet k x‖
            ≤ ∑ k ∈ s1, 3 * C * r k / ‖x‖ := by
              apply Finset.sum_le_sum
              intro k _
              exact wavelet_diff_decay hC k hx
        _ = (3 * C / ‖x‖) * ∑ k ∈ s1, r k := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              ring
        _ ≤ (3 * C / ‖x‖) * (2 * ‖x‖) := mul_le_mul_of_nonneg_left hlow_sum h3C
        _ = 6 * C := by
          field_simp [hR.ne']
          ring
    have hhigh : ∑ k ∈ s2, ‖wavelet (k + 1) x - wavelet k x‖ ≤ 2 * L := by
      have h2L : 0 ≤ 2 * L := mul_nonneg (by norm_num) hLnn
      have hle : ‖x‖ * (r K)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (r_pos K)]
        exact hK.le
      calc
        ∑ k ∈ s2, ‖wavelet (k + 1) x - wavelet k x‖
            ≤ ∑ k ∈ s2, L * (r k)⁻¹ * ‖x‖ := by
              apply Finset.sum_le_sum
              intro k _
              exact wavelet_diff_lip hLnn hL k x
        _ = L * ‖x‖ * ∑ k ∈ s2, (r k)⁻¹ := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              ring
        _ ≤ L * ‖x‖ * (2 * (r K)⁻¹) := by
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg hLnn hR.le)
              exact sum_inv_r_le s2 K (fun k hk => (Finset.mem_filter.mp hk).2)
        _ = 2 * L * (‖x‖ * (r K)⁻¹) := by ring
        _ ≤ 2 * L * 1 := mul_le_mul_of_nonneg_left hle h2L
        _ = 2 * L := mul_one _
    calc
      ∑ k ∈ s, ‖wavelet (k + 1) x - wavelet k x‖
          = ∑ k ∈ s1, ‖wavelet (k + 1) x - wavelet k x‖ +
              ∑ k ∈ s2, ‖wavelet (k + 1) x - wavelet k x‖ := hsplitSum.symm
      _ ≤ 6 * C + 2 * L := add_le_add hlow hhigh

/-- Abel summation for a finite range of wavelet coefficients. -/
theorem abel_range (M n : ℕ) (x : E) :
    ∑ k ∈ Finset.range (n + 1), a (M + k) * wavelet (M + k) x =
      A M * wavelet M x - A (M + n + 1) * wavelet (M + n) x +
        ∑ k ∈ Finset.range n,
          A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x) := by
  induction n with
  | zero =>
      simp [a]
      ring
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      unfold a
      ring

/-- A uniform bound for a finite interval of the wavelet series. -/
theorem interval_bound {L C B : ℝ} (hLnn : 0 ≤ L)
    (hL : ∀ x y : E, ‖ψ y - ψ x‖ ≤ L * ‖y - x‖)
    (hC : ∀ x : E, ‖x‖ * ‖ψ x‖ ≤ C)
    (hB : ∀ x : E, ‖ψ x‖ ≤ B) (M n : ℕ) (x : E) :
    ‖∑ k ∈ Finset.range (n + 1), a (M + k) * wavelet (M + k) x‖ ≤
      (2 * B + (6 * C + 2 * L)) / Real.sqrt (M + 1) := by
  have hBnn : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  have hB' : ∀ k : ℕ, ‖wavelet k x‖ ≤ B := by
    intro k
    rw [wavelet_apply]
    exact hB _
  have hMpos : 0 < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hb1 : ‖A M * wavelet M x‖ ≤ B / Real.sqrt (M + 1) := by
    have h := mul_le_mul_of_nonneg_left (hB' M)
      (one_div_nonneg.mpr (Real.sqrt_nonneg ((M : ℝ) + 1)))
    rw [norm_mul, Real.norm_eq_abs, A_abs]
    calc
      1 / Real.sqrt (M + 1) * ‖wavelet M x‖ ≤ 1 / Real.sqrt (M + 1) * B := h
      _ = B / Real.sqrt (M + 1) := by ring
  have hb2 : ‖A (M + n + 1) * wavelet (M + n) x‖ ≤ B / Real.sqrt (M + 1) := by
    have hmono : Real.sqrt ((M : ℝ) + 1) ≤ Real.sqrt (M + n + 2) := by
      apply Real.sqrt_le_sqrt
      have : (0 : ℝ) ≤ n := by positivity
      push_cast
      linarith
    have hinv : 1 / Real.sqrt ((M : ℝ) + n + 2) ≤ 1 / Real.sqrt (M + 1) :=
      one_div_le_one_div_of_le hMpos hmono
    have h := mul_le_mul_of_nonneg_left (hB' (M + n))
      (one_div_nonneg.mpr (Real.sqrt_nonneg ((M : ℝ) + n + 2)))
    rw [norm_mul, Real.norm_eq_abs, A_abs]
    rw [show ((↑(M + n + 1) : ℝ) + 1) = (M : ℝ) + n + 2 by push_cast; ring]
    calc
      1 / Real.sqrt ((M : ℝ) + n + 2) * ‖wavelet (M + n) x‖
          ≤ 1 / Real.sqrt ((M : ℝ) + n + 2) * B := h
      _ ≤ 1 / Real.sqrt (M + 1) * B := mul_le_mul_of_nonneg_right hinv hBnn
      _ = B / Real.sqrt (M + 1) := by ring
  have hmid : ‖∑ k ∈ Finset.range n,
        A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x)‖ ≤
      (6 * C + 2 * L) / Real.sqrt (M + 1) := by
    have hAle : ∀ k ∈ Finset.range n, |A (M + k + 1)| ≤ 1 / Real.sqrt (M + 1) := by
      intro k _
      rw [A_abs]
      apply one_div_le_one_div_of_le hMpos
      apply Real.sqrt_le_sqrt
      have : (0 : ℝ) ≤ k := by positivity
      push_cast
      linarith
    calc
      ‖∑ k ∈ Finset.range n,
            A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x)‖
          ≤ ∑ k ∈ Finset.range n,
              ‖A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x)‖ :=
            norm_sum_le _ _
      _ = ∑ k ∈ Finset.range n,
              |A (M + k + 1)| * ‖wavelet (M + k + 1) x - wavelet (M + k) x‖ := by
            apply Finset.sum_congr rfl
            intro k _
            rw [norm_mul, Real.norm_eq_abs]
      _ ≤ ∑ k ∈ Finset.range n,
              (1 / Real.sqrt (M + 1)) * ‖wavelet (M + k + 1) x - wavelet (M + k) x‖ := by
            apply Finset.sum_le_sum
            intro k hk
            exact mul_le_mul_of_nonneg_right (hAle k hk) (norm_nonneg _)
      _ = (1 / Real.sqrt (M + 1)) *
              ∑ k ∈ Finset.range n, ‖wavelet (M + k + 1) x - wavelet (M + k) x‖ := by
            rw [Finset.mul_sum]
      _ ≤ (1 / Real.sqrt (M + 1)) * (6 * C + 2 * L) := by
            apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (Real.sqrt_nonneg _))
            -- scale splitting for consecutive differences, reindexed to start at M
            have h := sum_wavelet_diff_le hLnn hL hC (Finset.range n |>.image (M + ·)) x
            rw [Finset.sum_image (fun i _ j _ hij => by omega)] at h
            exact h
      _ = (6 * C + 2 * L) / Real.sqrt (M + 1) := by ring
  rw [abel_range]
  calc
    ‖A M * wavelet M x - A (M + n + 1) * wavelet (M + n) x +
          ∑ k ∈ Finset.range n,
            A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x)‖
        ≤ ‖A M * wavelet M x - A (M + n + 1) * wavelet (M + n) x‖ +
            ‖∑ k ∈ Finset.range n,
              A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x)‖ := norm_add_le _ _
    _ ≤ (‖A M * wavelet M x‖ + ‖A (M + n + 1) * wavelet (M + n) x‖) +
            ‖∑ k ∈ Finset.range n,
              A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (B / Real.sqrt (M + 1) + B / Real.sqrt (M + 1)) +
            (6 * C + 2 * L) / Real.sqrt (M + 1) :=
          add_le_add (add_le_add hb1 hb2) hmid
    _ = (2 * B + (6 * C + 2 * L)) / Real.sqrt (M + 1) := by ring

/-- The interval estimate with the fixed constants. -/
theorem interval_bound' (M n : ℕ) (x : E) :
    ‖∑ k ∈ Finset.range (n + 1), a (M + k) * wavelet (M + k) x‖ ≤
      Kψ / Real.sqrt (M + 1) :=
  interval_bound Lψ_spec.1 Lψ_spec.2 Cψ_spec.2 Bψ_spec.2 M n x

/-- Any constant divided by the square root tends to zero. -/
theorem tendsto_div_sqrt_atTop (c : ℝ) :
    Filter.Tendsto (fun M : ℕ => c / Real.sqrt ((M : ℝ) + 1)) Filter.atTop (𝓝 0) := by
  have h1 : Filter.Tendsto (fun M : ℕ => (M : ℝ) + 1) Filter.atTop Filter.atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := Real.tendsto_sqrt_atTop.comp h1
  have h3 := tendsto_inv_atTop_zero.comp h2
  have h4 := h3.const_mul c
  simpa [div_eq_mul_inv] using h4

/-- The interval constant tends to zero. -/
theorem tendsto_Kψ_div_sqrt :
    Filter.Tendsto (fun M : ℕ => Kψ / Real.sqrt ((M : ℝ) + 1)) Filter.atTop (𝓝 0) :=
  tendsto_div_sqrt_atTop Kψ

/-- On the unit ball, a shifted finite sum is the value at the origin up to a
small Lipschitz error and a terminal envelope term. -/
theorem shifted_waveletSum_sub_zero_bound (M N : ℕ) (x : E) (hx : ‖x‖ ≤ 1) :
    ‖∑ k ∈ Finset.range N, a (M + k) * wavelet (M + k) x - ψ 0 * A M‖ ≤
      (3 * Lψ) * (r M)⁻¹ / Real.sqrt ((M : ℝ) + 1) +
        Bψ / Real.sqrt ((M + N : ℕ) + 1) := by
  have hLnn := Lψ_spec.1
  have hBnn := Bψ_spec.1
  have hrM := r_pos M
  have hsM : 0 < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  cases N with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_sub, norm_neg, Nat.add_zero]
      have hA := A_abs M
      have hB := Bψ_spec.2 0
      have hAnorm : ‖A M‖ = 1 / Real.sqrt ((M : ℝ) + 1) := by
        rw [Real.norm_eq_abs, hA]
      have hnorm : ‖ψ 0 * A M‖ = ‖ψ 0‖ * (1 / Real.sqrt ((M : ℝ) + 1)) := by
        rw [norm_mul, hAnorm]
      have hfirst : 0 ≤ (3 * Lψ) * (r M)⁻¹ / Real.sqrt ((M : ℝ) + 1) := by
        apply div_nonneg _ hsM.le
        exact mul_nonneg (mul_nonneg (by norm_num) hLnn) (inv_nonneg.mpr hrM.le)
      have hle : ‖ψ 0‖ * (1 / Real.sqrt ((M : ℝ) + 1)) ≤ Bψ / Real.sqrt ((M : ℝ) + 1) := by
        rw [div_eq_mul_inv, one_mul]
        exact mul_le_mul_of_nonneg_right hB (inv_nonneg.mpr hsM.le)
      rw [hnorm]
      exact hle.trans (le_add_of_nonneg_left hfirst)
  | succ n =>
      have abel := abel_range M n x
      have heq : (∑ k ∈ Finset.range (n + 1), a (M + k) * wavelet (M + k) x) - ψ 0 * A M =
          A M * (wavelet M x - ψ 0) - A (M + n + 1) * wavelet (M + n) x +
            ∑ k ∈ Finset.range n,
              A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x) := by
        rw [abel]
        ring
      have hψdiff : ‖wavelet M x - ψ 0‖ ≤ Lψ * (r M)⁻¹ * ‖x‖ := by
        have h := Lψ_spec.2 0 ((r M)⁻¹ • x)
        have hnorm : ‖(r M)⁻¹ • x - 0‖ = (r M)⁻¹ * ‖x‖ := by
          rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrM)]
        rw [wavelet_apply]
        exact h.trans_eq (by rw [hnorm]; ring)
      have hX : ‖A M * (wavelet M x - ψ 0)‖ ≤ Lψ * (r M)⁻¹ / Real.sqrt ((M : ℝ) + 1) := by
        rw [norm_mul, Real.norm_eq_abs, A_abs]
        have h1 : ‖wavelet M x - ψ 0‖ ≤ Lψ * (r M)⁻¹ := by
          refine hψdiff.trans ?_
          have hnn : 0 ≤ Lψ * (r M)⁻¹ := mul_nonneg hLnn (inv_nonneg.mpr hrM.le)
          calc Lψ * (r M)⁻¹ * ‖x‖ ≤ Lψ * (r M)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hx hnn
            _ = Lψ * (r M)⁻¹ := mul_one _
        calc (1 / Real.sqrt ((M : ℝ) + 1)) * ‖wavelet M x - ψ 0‖
            ≤ (1 / Real.sqrt ((M : ℝ) + 1)) * (Lψ * (r M)⁻¹) :=
              mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hsM.le)
          _ = Lψ * (r M)⁻¹ / Real.sqrt ((M : ℝ) + 1) := by ring
      have hY : ‖A (M + n + 1) * wavelet (M + n) x‖ ≤
          Bψ / Real.sqrt ((M + (n + 1) : ℕ) + 1) := by
        rw [norm_mul, Real.norm_eq_abs, A_abs]
        have hidx : M + n + 1 = M + (n + 1) := by omega
        have hw : ‖wavelet (M + n) x‖ ≤ Bψ := by
          rw [wavelet_apply]
          exact Bψ_spec.2 _
        calc (1 / Real.sqrt ((M + n + 1 : ℕ) + 1)) * ‖wavelet (M + n) x‖
            ≤ (1 / Real.sqrt ((M + n + 1 : ℕ) + 1)) * Bψ :=
              mul_le_mul_of_nonneg_left hw (one_div_nonneg.mpr (Real.sqrt_nonneg _))
          _ = Bψ / Real.sqrt ((M + (n + 1) : ℕ) + 1) := by rw [hidx]; ring
      have hS : ‖∑ k ∈ Finset.range n,
              A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x)‖ ≤
            2 * Lψ * (r M)⁻¹ / Real.sqrt ((M : ℝ) + 1) := by
        have hterm : ∀ k ∈ Finset.range n,
            ‖A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x)‖ ≤
              (1 / Real.sqrt ((M : ℝ) + 1)) * (Lψ * (r (M + k))⁻¹) := by
          intro k _
          rw [norm_mul, Real.norm_eq_abs, A_abs]
          have hsqrt : Real.sqrt ((M : ℝ) + 1) ≤ Real.sqrt ((M + k + 1 : ℕ) + 1) := by
            apply Real.sqrt_le_sqrt
            exact_mod_cast (by omega : M + 1 ≤ M + k + 1 + 1)
          have hinv : 1 / Real.sqrt ((M + k + 1 : ℕ) + 1) ≤ 1 / Real.sqrt ((M : ℝ) + 1) :=
            one_div_le_one_div_of_le hsM hsqrt
          have hdiff := wavelet_diff_lip hLnn Lψ_spec.2 (M + k) x
          have hdiff' : ‖wavelet (M + k + 1) x - wavelet (M + k) x‖ ≤ Lψ * (r (M + k))⁻¹ := by
            refine hdiff.trans ?_
            have hnn : 0 ≤ Lψ * (r (M + k))⁻¹ := mul_nonneg hLnn (inv_nonneg.mpr (r_pos _).le)
            calc Lψ * (r (M + k))⁻¹ * ‖x‖ ≤ Lψ * (r (M + k))⁻¹ * 1 :=
                  mul_le_mul_of_nonneg_left hx hnn
              _ = Lψ * (r (M + k))⁻¹ := mul_one _
          have hdiffnn : 0 ≤ ‖wavelet (M + k + 1) x - wavelet (M + k) x‖ := norm_nonneg _
          have hLnn' : 0 ≤ Lψ * (r (M + k))⁻¹ := mul_nonneg hLnn (inv_nonneg.mpr (r_pos _).le)
          exact (mul_le_mul hinv hdiff' hdiffnn (one_div_nonneg.mpr hsM.le)).trans_eq (by ring)
        have hsum := norm_sum_le (Finset.range n)
          (fun k => A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x))
        have hsum2 := Finset.sum_le_sum hterm
        have hfac : ∑ k ∈ Finset.range n, (1 / Real.sqrt ((M : ℝ) + 1)) * (Lψ * (r (M + k))⁻¹) =
            (Lψ / Real.sqrt ((M : ℝ) + 1)) * ∑ k ∈ Finset.range n, (r (M + k))⁻¹ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        have hinvbound : ∑ k ∈ Finset.range n, (r (M + k))⁻¹ ≤ 2 * (r M)⁻¹ := by
          have heq2 : ∀ k ∈ Finset.range n, (r (M + k))⁻¹ = (r M)⁻¹ * (r k)⁻¹ := by
            intro k _
            have hr : r (M + k) = r M * r k := by
              unfold r
              rw [pow_add]
            rw [hr, mul_inv]
          rw [Finset.sum_congr rfl heq2, ← Finset.mul_sum]
          have h := sum_inv_r_le (Finset.range n) 0 (fun k _ => Nat.zero_le k)
          have hr0 : r 0 = 1 := by simp [r]
          calc (r M)⁻¹ * ∑ k ∈ Finset.range n, (r k)⁻¹
              ≤ (r M)⁻¹ * (2 * (r 0)⁻¹) :=
                mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hrM.le)
            _ = 2 * (r M)⁻¹ := by rw [hr0]; ring
        calc ‖∑ k ∈ Finset.range n,
                A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x)‖
            ≤ ∑ k ∈ Finset.range n,
                ‖A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x)‖ := hsum
          _ ≤ ∑ k ∈ Finset.range n, (1 / Real.sqrt ((M : ℝ) + 1)) * (Lψ * (r (M + k))⁻¹) := hsum2
          _ = (Lψ / Real.sqrt ((M : ℝ) + 1)) * ∑ k ∈ Finset.range n, (r (M + k))⁻¹ := hfac
          _ ≤ (Lψ / Real.sqrt ((M : ℝ) + 1)) * (2 * (r M)⁻¹) :=
                mul_le_mul_of_nonneg_left hinvbound (div_nonneg hLnn hsM.le)
          _ = 2 * Lψ * (r M)⁻¹ / Real.sqrt ((M : ℝ) + 1) := by ring
      rw [heq]
      calc ‖A M * (wavelet M x - ψ 0) - A (M + n + 1) * wavelet (M + n) x +
              ∑ k ∈ Finset.range n,
                A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x)‖
          ≤ ‖A M * (wavelet M x - ψ 0) - A (M + n + 1) * wavelet (M + n) x‖ +
              ‖∑ k ∈ Finset.range n,
                A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x)‖ :=
            norm_add_le _ _
        _ ≤ (‖A M * (wavelet M x - ψ 0)‖ + ‖A (M + n + 1) * wavelet (M + n) x‖) +
              ‖∑ k ∈ Finset.range n,
                A (M + k + 1) * (wavelet (M + k + 1) x - wavelet (M + k) x)‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ (Lψ * (r M)⁻¹ / Real.sqrt ((M : ℝ) + 1) +
                Bψ / Real.sqrt ((M + (n + 1) : ℕ) + 1)) +
              2 * Lψ * (r M)⁻¹ / Real.sqrt ((M : ℝ) + 1) :=
            add_le_add (add_le_add hX hY) hS
        _ = (3 * Lψ) * (r M)⁻¹ / Real.sqrt ((M : ℝ) + 1) +
              Bψ / Real.sqrt ((M + (n + 1) : ℕ) + 1) := by ring

/-- The finite sums of the wavelet series. -/
noncomputable def waveletSum (N : ℕ) (x : E) : ℝ :=
  ∑ k ∈ Finset.range N, a k * wavelet k x

/-- The finite sums are uniformly Cauchy in the index. -/
theorem waveletSum_cauchy (x : E) : CauchySeq (fun N => waveletSum N x) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := (tendsto_Kψ_div_sqrt.eventually (eventually_lt_nhds hε)).exists
  refine ⟨N, fun n hn => ?_⟩
  rcases eq_or_lt_of_le hn with heq | hlt
  · subst heq
    simpa using hε
  · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hlt).ne'
    have hsplit : waveletSum n x =
        waveletSum N x + ∑ k ∈ Finset.range (n - N), a (N + k) * wavelet (N + k) x := by
      unfold waveletSum
      conv_lhs => rw [← Nat.add_sub_cancel' hn]
      rw [Finset.sum_range_add]
    have hdist : dist (waveletSum n x) (waveletSum N x) =
        ‖∑ k ∈ Finset.range (n - N), a (N + k) * wavelet (N + k) x‖ := by
      rw [dist_eq_norm, hsplit]
      congr 1
      exact add_sub_cancel_left _ _
    rw [hdist]
    calc
      ‖∑ k ∈ Finset.range (n - N), a (N + k) * wavelet (N + k) x‖
          ≤ Kψ / Real.sqrt ((N : ℝ) + 1) := by
            rw [hp]
            exact interval_bound' N p x
      _ < ε := hN

/-- The finite sums converge pointwise. -/
theorem waveletSum_tendsto (x : E) :
    ∃ l : ℝ, Filter.Tendsto (fun N => waveletSum N x) Filter.atTop (𝓝 l) :=
  cauchySeq_tendsto_of_complete (waveletSum_cauchy x)

/-- The pointwise limit of the wavelet series. -/
noncomputable def uFun (x : E) : ℝ := Classical.choose (waveletSum_tendsto x)

theorem uFun_tendsto (x : E) :
    Filter.Tendsto (fun N => waveletSum N x) Filter.atTop (𝓝 (uFun x)) :=
  Classical.choose_spec (waveletSum_tendsto x)

/-- The finite sums are uniformly bounded. -/
theorem waveletSum_bound (N : ℕ) (x : E) : ‖waveletSum N x‖ ≤ Kψ := by
  cases N with
  | zero =>
      simp only [waveletSum, Finset.range_zero, Finset.sum_empty, norm_zero]
      exact Kψ_nonneg
  | succ n =>
      have h := interval_bound' 0 n x
      simpa [waveletSum, Nat.zero_add] using h

/-- The limit is uniformly bounded. -/
theorem uFun_bound (x : E) : ‖uFun x‖ ≤ Kψ :=
  le_of_tendsto' (tendsto_norm.comp (uFun_tendsto x)) (fun N => waveletSum_bound N x)

/-- The shifted finite sums converge to the tail of the series. -/
theorem shifted_waveletSum_tendsto (M : ℕ) (x : E) :
    Filter.Tendsto
      (fun N => ∑ k ∈ Finset.range N, a (M + k) * wavelet (M + k) x)
      Filter.atTop (𝓝 (uFun x - waveletSum M x)) := by
  have hcomp : Filter.Tendsto (fun N => waveletSum (N + M) x)
      Filter.atTop (𝓝 (uFun x)) :=
    (uFun_tendsto x).comp (tendsto_add_atTop_nat M)
  have hlim : Filter.Tendsto (fun N => waveletSum (N + M) x - waveletSum M x)
      Filter.atTop (𝓝 (uFun x - waveletSum M x)) :=
    hcomp.sub tendsto_const_nhds
  refine hlim.congr (fun N => ?_)
  have hsplit : waveletSum (N + M) x =
      waveletSum M x + ∑ k ∈ Finset.range N, a (M + k) * wavelet (M + k) x := by
    unfold waveletSum
    rw [Nat.add_comm N M, Finset.sum_range_add]
  rw [hsplit]
  ring

/-- The tail of the wavelet series. -/
noncomputable def tailFun (M : ℕ) (x : E) : ℝ := uFun x - waveletSum M x

/-- The shifted finite sums converge to the tail. -/
theorem tailFun_tendsto (M : ℕ) (x : E) :
    Filter.Tendsto
      (fun N => ∑ k ∈ Finset.range N, a (M + k) * wavelet (M + k) x)
      Filter.atTop (𝓝 (tailFun M x)) :=
  shifted_waveletSum_tendsto M x

/-- The tail is small when its starting index is large. -/
theorem tailFun_bound (M : ℕ) (x : E) :
    ‖tailFun M x‖ ≤ Kψ / Real.sqrt ((M : ℝ) + 1) := by
  apply le_of_tendsto' (tendsto_norm.comp (tailFun_tendsto M x))
  intro N
  cases N with
  | zero =>
      simpa using div_nonneg Kψ_nonneg (Real.sqrt_nonneg ((M : ℝ) + 1))
  | succ n =>
      exact interval_bound' M n x

/-- On the unit ball, the tail is the value at the origin up to an exponentially
small Lipschitz error. -/
theorem tailFun_sub_zero_bound (M : ℕ) (x : E) (hx : ‖x‖ ≤ 1) :
    ‖tailFun M x - ψ 0 * A M‖ ≤ (3 * Lψ) * (r M)⁻¹ / Real.sqrt ((M : ℝ) + 1) := by
  have hMN : Filter.Tendsto (fun N : ℕ => M + N) Filter.atTop Filter.atTop :=
    tendsto_atTop_mono (fun N => Nat.le_add_left N M) tendsto_id
  have hdiv := (tendsto_div_sqrt_atTop Bψ).comp hMN
  have hupper : Filter.Tendsto
      (fun N : ℕ => (3 * Lψ) * (r M)⁻¹ / Real.sqrt ((M : ℝ) + 1) +
        Bψ / Real.sqrt ((M + N : ℕ) + 1))
      Filter.atTop (𝓝 ((3 * Lψ) * (r M)⁻¹ / Real.sqrt ((M : ℝ) + 1))) := by
    simpa using tendsto_const_nhds.add hdiv
  have hlim : Filter.Tendsto
      (fun N : ℕ => ‖∑ k ∈ Finset.range N, a (M + k) * wavelet (M + k) x - ψ 0 * A M‖)
      Filter.atTop (𝓝 ‖tailFun M x - ψ 0 * A M‖) :=
    ((tailFun_tendsto M x).sub tendsto_const_nhds).norm
  exact le_of_tendsto_of_tendsto' hlim hupper (fun N => shifted_waveletSum_sub_zero_bound M N x hx)

/-- The finite sums are continuous. -/
theorem waveletSum_continuous (N : ℕ) : Continuous (waveletSum N) := by
  unfold waveletSum
  apply continuous_finset_sum
  intro k _
  exact (wavelet k).continuous.const_mul _

/-- The finite sums converge uniformly to the limit function. -/
theorem waveletSum_tendstoUniformly :
    TendstoUniformly (fun N => waveletSum N) uFun Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := (tendsto_Kψ_div_sqrt.eventually (eventually_lt_nhds hε)).exists
  filter_upwards [eventually_ge_atTop M] with N hN x
  have hsqrt : Real.sqrt ((M : ℝ) + 1) ≤ Real.sqrt ((N : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt
    exact add_le_add_left (by exact_mod_cast hN) 1
  have hpos : 0 < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [dist_comm, dist_eq_norm]
  calc
    ‖waveletSum N x - uFun x‖ = ‖tailFun N x‖ := by
      unfold tailFun
      rw [norm_sub_rev]
    _ ≤ Kψ / Real.sqrt ((N : ℝ) + 1) := tailFun_bound N x
    _ ≤ Kψ / Real.sqrt ((M : ℝ) + 1) :=
      div_le_div_of_nonneg_left Kψ_nonneg hpos hsqrt
    _ < ε := hM

/-- The limit function is continuous. -/
theorem uFun_continuous : Continuous uFun :=
  waveletSum_tendstoUniformly.continuous
    (Filter.Frequently.of_forall (fun N => waveletSum_continuous N))

/-- The tail functions are continuous. -/
theorem tailFun_continuous (M : ℕ) : Continuous (tailFun M) :=
  uFun_continuous.sub (waveletSum_continuous M)

/-- The limit function is measurable. -/
theorem uFun_measurable : Measurable uFun := by
  apply measurable_of_tendsto_metrizable (fun N => (waveletSum_continuous N).measurable)
  rw [tendsto_pi_nhds]
  exact fun x => uFun_tendsto x

/-- A finite sum times a Schwartz function is integrable. -/
theorem waveletSum_integrable_mul (N : ℕ) (f : SchwartzMap E ℂ) :
    Integrable (fun x => (waveletSum N x : ℂ) * f x) volume := by
  apply f.integrable.bdd_mul
    (Complex.measurable_ofReal.comp (waveletSum_continuous N).measurable).aestronglyMeasurable
  exact Eventually.of_forall (fun x => by
    simpa using waveletSum_bound N x)

/-- The tail functions are measurable. -/
theorem tailFun_measurable (M : ℕ) : Measurable (tailFun M) :=
  uFun_measurable.sub (waveletSum_continuous M).measurable

/-- The limit function times a Schwartz function is integrable. -/
theorem uFun_integrable_mul (f : SchwartzMap E ℂ) :
    Integrable (fun x => (uFun x : ℂ) * f x) volume := by
  apply f.integrable.bdd_mul
    (Complex.measurable_ofReal.comp uFun_measurable).aestronglyMeasurable
  exact Eventually.of_forall (fun x => by
    simpa using uFun_bound x)

/-- A tail times a Schwartz function is integrable. -/
theorem tailFun_integrable_mul (M : ℕ) (f : SchwartzMap E ℂ) :
    Integrable (fun x => (tailFun M x : ℂ) * f x) volume := by
  apply f.integrable.bdd_mul
    (Complex.measurable_ofReal.comp (tailFun_measurable M)).aestronglyMeasurable
  refine Eventually.of_forall (fun x => ?_)
  calc
    ‖(tailFun M x : ℂ)‖ = ‖tailFun M x‖ := Complex.norm_real _
    _ ≤ Kψ / Real.sqrt ((M : ℝ) + 1) := tailFun_bound M x

/-- The distribution associated to the bounded limit function. -/
noncomputable def uFunCLM : SchwartzMap E ℂ →L[ℂ] ℂ := by
  refine SchwartzMap.mkCLMtoNormedSpace
    (fun f => ∫ x, (uFun x : ℂ) * f x ∂volume) ?_ ?_ ?_
  · intro f g
    rw [← integral_add (uFun_integrable_mul f) (uFun_integrable_mul g)]
    apply integral_congr_ae
    filter_upwards with x
    simp [Pi.add_apply, mul_add]
  · intro a f
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  · rcases (inferInstance : Measure.HasTemperateGrowth (volume : Measure E)).exists_integrable with ⟨n, h⟩
    let m := (n, 0)
    refine ⟨Finset.Iic m, Kψ * (2 ^ n * ∫ x : E, (1 + ‖x‖) ^ (- (n : ℝ)) ∂volume), ?_, fun f ↦ ?_⟩
    · exact mul_nonneg Kψ_nonneg
        (mul_nonneg (by positivity) (integral_nonneg (fun x => by positivity)))
    · refine (norm_integral_le_integral_norm _).trans ?_
      have h' : ∀ x, ‖(uFun x : ℂ) * f x‖ ≤ (1 + ‖x‖) ^ (-(n : ℝ)) *
          (Kψ * (2 ^ n * ((Finset.Iic m).sup (fun m' => SchwartzMap.seminorm ℂ m'.1 m'.2) f))) := by
        intro x
        rw [norm_mul]
        have hu : ‖(uFun x : ℂ)‖ ≤ Kψ := by
          simpa using uFun_bound x
        have hf : ‖f x‖ ≤ (1 + ‖x‖) ^ (-(n : ℝ)) *
            (2 ^ n * ((Finset.Iic m).sup (fun m' => SchwartzMap.seminorm ℂ m'.1 m'.2) f)) := by
          rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, le_div_iff₀' (by positivity), Real.rpow_natCast]
          simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
            (m := m) (k := n) (n := 0) le_rfl le_rfl f x
        calc
          ‖(uFun x : ℂ)‖ * ‖f x‖ ≤ Kψ * ((1 + ‖x‖) ^ (-(n : ℝ)) *
              (2 ^ n * ((Finset.Iic m).sup (fun m' => SchwartzMap.seminorm ℂ m'.1 m'.2) f))) :=
            mul_le_mul hu hf (norm_nonneg _) Kψ_nonneg
          _ = (1 + ‖x‖) ^ (-(n : ℝ)) *
              (Kψ * (2 ^ n * ((Finset.Iic m).sup (fun m' => SchwartzMap.seminorm ℂ m'.1 m'.2) f))) := by
            ring
      have hint := integral_mono (uFun_integrable_mul f).norm (h.mul_const _) h'
      refine hint.trans_eq ?_
      unfold schwartzSeminormFamily
      rw [integral_mul_const]
      ring

/-- The distribution associated to the limit function, as a tempered distribution. -/
noncomputable def uDist : TemperedDistribution E ℂ := uFunCLM

theorem uDist_apply (f : SchwartzMap E ℂ) :
    uDist f = ∫ x, (uFun x : ℂ) * f x ∂volume := rfl

/-- The distribution is real on real-valued tests. -/
theorem uDist_real : OMA.S_mo_393913.IsRealDistribution uDist := by
  intro f hf
  rw [uDist_apply]
  have him : (∫ x, (uFun x : ℂ) * f x ∂volume).im = ∫ x, ((uFun x : ℂ) * f x).im ∂volume := by
    exact (integral_im (uFun_integrable_mul f)).symm
  rw [him]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  simp [Complex.mul_im, hf x]

/-- The complexification of a wavelet. -/
noncomputable def waveletℂ (k : ℕ) : SchwartzMap E ℂ :=
  (wavelet k).postcompCLM Complex.ofRealCLM

theorem waveletℂ_apply (k : ℕ) (x : E) : waveletℂ k x = (wavelet k x : ℂ) := rfl

/-- The Fourier transform of a dilated Schwartz function. -/
theorem fourier_compSmul_ψℂ (a : ℝ) (ha : a ≠ 0) (ξ : E) :
    𝓕 (compSmul a ha (ψ.postcompCLM Complex.ofRealCLM)) ξ =
      |a|⁻¹ • 𝓕 (ψ.postcompCLM Complex.ofRealCLM) (a⁻¹ • ξ) := by
  have hd : Module.finrank ℝ E = 1 := by simp [E]
  let g : E → ℂ := fun y => 𝐞 (-⟪y, a⁻¹ • ξ⟫) • (ψ.postcompCLM Complex.ofRealCLM) y
  have hintegrand : ∀ x : E,
      𝐞 (-⟪x, ξ⟫) • (ψ.postcompCLM Complex.ofRealCLM) (a • x) = g (a • x) := by
    intro x
    dsimp [g]
    congr 2
    congr 1
    have h : ⟪a • x, a⁻¹ • ξ⟫ = ⟪x, ξ⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    rw [h]
  have hfun : (𝓕 (compSmul a ha (ψ.postcompCLM Complex.ofRealCLM))) ξ =
      𝓕 ((compSmul a ha (ψ.postcompCLM Complex.ofRealCLM)) : E → ℂ) ξ := rfl
  rw [hfun, Real.fourier_eq]
  calc
    ∫ x, 𝐞 (-⟪x, ξ⟫) • (compSmul a ha (ψ.postcompCLM Complex.ofRealCLM)) x ∂volume
        = ∫ x, g (a • x) ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          exact hintegrand x
    _ = |(a ^ Module.finrank ℝ E)⁻¹| • ∫ y, g y ∂volume :=
          Measure.integral_comp_smul volume g a
    _ = |a|⁻¹ • 𝓕 (ψ.postcompCLM Complex.ofRealCLM) (a⁻¹ • ξ) := by
          rw [hd, pow_one, abs_inv]
          apply congrArg (fun z : ℂ => |a|⁻¹ • z)
          have hfun2 : (𝓕 (ψ.postcompCLM Complex.ofRealCLM)) (a⁻¹ • ξ) =
              𝓕 ((ψ.postcompCLM Complex.ofRealCLM) : E → ℂ) (a⁻¹ • ξ) := rfl
          rw [hfun2, Real.fourier_eq]

/-- The Fourier supports of the bump and of a dilated bump force the scales to match. -/
theorem η_φ_index {k : ℕ} {j : ℤ} {ξ : E}
    (hη : η (r k • ξ) ≠ 0)
    (hφ : φ ((2 : ℝ) ^ (-j) • ((2 * Real.pi) • ξ)) ≠ 0) :
    j = -(k : ℤ) := by
  have hη' := η_support hη
  have hφ' := φ_support_subset (Function.mem_support.mpr hφ)
  have hR : ‖r k • ξ‖ = r k * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt (r_pos k))]
  have hηθ : (11 / 8 : ℝ) < r k * (2 * Real.pi * ‖ξ‖) ∧
      r k * (2 * Real.pi * ‖ξ‖) < (35 / 24 : ℝ) := by
    rw [hR] at hη'
    constructor <;> linarith [hη'.1, hη'.2]
  have hθnorm : ‖(2 : ℝ) ^ (-j) • ((2 * Real.pi) • ξ)‖ =
      (2 : ℝ) ^ (-j) * (2 * Real.pi * ‖ξ‖) := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt (zpow_pos (by norm_num) _)),
      Real.norm_of_nonneg (le_of_lt two_pi_pos)]
  simp only [Set.mem_setOf_eq] at hφ'
  rw [hθnorm] at hφ'
  set p : ℤ := j + (k : ℤ)
  have hfactor : (2 : ℝ) ^ (-j) = (2 : ℝ) ^ (-p) * r k := by
    have hp : -j = -p + (k : ℤ) := by omega
    rw [hp, zpow_add₀ (by norm_num), zpow_natCast]
    rfl
  have hprod : (2 : ℝ) ^ (-j) * (2 * Real.pi * ‖ξ‖) =
      (2 : ℝ) ^ (-p) * (r k * (2 * Real.pi * ‖ξ‖)) := by
    rw [hfactor]
    ring
  rcases lt_trichotomy p 0 with hp | hp | hp
  · have hle : (2 : ℝ) ≤ (2 : ℝ) ^ (-p) := by
      have h1 : (1 : ℤ) ≤ -p := by omega
      calc
        (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-p) := zpow_le_zpow_right₀ (by norm_num) h1
    have hθpos : (0 : ℝ) < r k * (2 * Real.pi * ‖ξ‖) :=
      lt_trans (by norm_num) hηθ.1
    have hlower : (2 : ℝ) * (11 / 8) <
        (2 : ℝ) ^ (-p) * (r k * (2 * Real.pi * ‖ξ‖)) := by
      have h2 := mul_lt_mul_of_pos_left hηθ.1 (zpow_pos (show (0:ℝ)<2 by norm_num) (-p))
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (by norm_num)) h2
    rw [← hprod] at hlower
    linarith [hφ'.2, hlower]
  · omega
  · have hle : (2 : ℝ) ^ (-p) ≤ (1 / 2 : ℝ) := by
      have h1 : -p ≤ (-1 : ℤ) := by omega
      calc
        (2 : ℝ) ^ (-p) ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h1
        _ = (1 / 2 : ℝ) := by norm_num
    have hupper : (2 : ℝ) ^ (-p) * (r k * (2 * Real.pi * ‖ξ‖)) <
        (1 / 2 : ℝ) * (35 / 24) := by
      have h2 := mul_lt_mul_of_pos_left hηθ.2 (zpow_pos (show (0:ℝ)<2 by norm_num) (-p))
      exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right hle (by positivity))
    rw [← hprod] at hupper
    linarith [hφ'.1, hupper]

theorem waveletℂ_eq_compSmul (k : ℕ) :
    waveletℂ k = compSmul (r k)⁻¹ (inv_ne_zero (r_ne_zero k))
      (ψ.postcompCLM Complex.ofRealCLM) := by
  ext x
  rfl

/-- The Fourier transform of a wavelet. -/
theorem fourier_waveletℂ (k : ℕ) (ξ : E) :
    𝓕 (waveletℂ k) ξ = (r k) • ηℂ (r k • ξ) := by
  rw [waveletℂ_eq_compSmul, fourier_compSmul_ψℂ, fourier_ψℂ_eq, inv_inv,
    abs_of_pos (inv_pos.mpr (r_pos k)), inv_inv]

/-- The scaled Littlewood--Paley symbol, as a Schwartz function. -/
noncomputable def gSchwartz (j : ℤ) : SchwartzMap E ℂ :=
  (compSmul ((2 : ℝ) ^ (-j)) (zpow_ne_zero _ (by norm_num))
    (compSmul (2 * Real.pi) two_pi_pos.ne' φ)).postcompCLM Complex.ofRealCLM

theorem gSchwartz_apply (j : ℤ) (ξ : E) :
    gSchwartz j ξ = (OMA.S_mo_393913.scaledSymbol φ j ((2 * Real.pi) • ξ) : ℂ) := by
  unfold gSchwartz OMA.S_mo_393913.scaledSymbol
  show (φ ((2 * Real.pi) • ((2 : ℝ) ^ (-j) • ξ)) : ℂ) =
    (φ ((2 : ℝ) ^ (-j) • ((2 * Real.pi) • ξ)) : ℂ)
  congr 2
  rw [smul_smul, smul_smul]
  congr 1
  ring

theorem gSchwartz_hasTemperateGrowth (j : ℤ) :
    (fun ξ => (OMA.S_mo_393913.scaledSymbol φ j ((2 * Real.pi) • ξ) : ℂ)).HasTemperateGrowth := by
  have h := (gSchwartz j).hasTemperateGrowth
  have heq : (fun ξ => (OMA.S_mo_393913.scaledSymbol φ j ((2 * Real.pi) • ξ) : ℂ)) =
      (gSchwartz j : E → ℂ) := by
    funext ξ
    exact (gSchwartz_apply j ξ).symm
  rw [heq]
  exact h

/-- The Littlewood--Paley symbol cuts out exactly the matching wavelet scale. -/
theorem scaledSymbol_mul_fourier_waveletℂ (k : ℕ) (j : ℤ) (ξ : E) :
    (OMA.S_mo_393913.scaledSymbol φ j ((2 * Real.pi) • ξ) : ℂ) * 𝓕 (waveletℂ k) ξ =
      if j = -(k : ℤ) then 𝓕 (waveletℂ k) ξ else 0 := by
  rw [fourier_waveletℂ]
  by_cases hj : j = -(k : ℤ)
  · rw [if_pos hj]
    by_cases hη : η (r k • ξ) = 0
    · have hηℂ : ηℂ (r k • ξ) = 0 := by
        rw [ηℂ_apply, hη]
        simp
      simp [hηℂ]
    · have hpow : (2 : ℝ) ^ (-j) = r k := by
        rw [hj, neg_neg, zpow_natCast]
        rfl
      have harg : r k • ((2 * Real.pi) • ξ) = (2 * Real.pi) • (r k • ξ) := by
        rw [smul_smul, smul_smul]
        congr 1
        ring
      have hφone : φ ((2 : ℝ) ^ (-j) • ((2 * Real.pi) • ξ)) = 1 := by
        rw [hpow, harg]
        exact φ_one_of_η_support hη
      unfold OMA.S_mo_393913.scaledSymbol
      rw [hφone]
      simp
  · rw [if_neg hj]
    by_cases hη : η (r k • ξ) = 0
    · have hηℂ : ηℂ (r k • ξ) = 0 := by
        rw [ηℂ_apply, hη]
        simp
      simp [hηℂ]
    · have hφzero : φ ((2 : ℝ) ^ (-j) • ((2 * Real.pi) • ξ)) = 0 := by
        by_contra hφ
        exact hj (η_φ_index hη hφ)
      unfold OMA.S_mo_393913.scaledSymbol
      rw [hφzero]
      simp

/-- The low-pass cutoff selects exactly the sufficiently fine wavelet scales. -/
theorem scaledSymbol_mul_fourier_waveletℂ_χ (k : ℕ) (J : ℤ) (ξ : E) :
    (OMA.S_mo_393913.scaledSymbol χ J ((2 * Real.pi) • ξ) : ℂ) * 𝓕 (waveletℂ k) ξ =
      if (k : ℤ) ≥ 1 - J then 𝓕 (waveletℂ k) ξ else 0 := by
  rw [fourier_waveletℂ]
  by_cases hη : η (r k • ξ) = 0
  · have hηℂ : ηℂ (r k • ξ) = 0 := by
      rw [ηℂ_apply, hη]
      simp
    simp [hηℂ]
  · have hη' := η_support hη
    have hRnorm : ‖r k • ξ‖ = r k * ‖ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt (r_pos k))]
    rw [hRnorm] at hη'
    have hηθ : (11 / 8 : ℝ) < r k * (2 * Real.pi * ‖ξ‖) ∧
        r k * (2 * Real.pi * ‖ξ‖) < (35 / 24 : ℝ) := by
      constructor <;> linarith [hη'.1, hη'.2]
    set p : ℤ := -J - (k : ℤ)
    have hfactor : (2 : ℝ) ^ (-J) * (r k)⁻¹ = (2 : ℝ) ^ p := by
      rw [r, ← zpow_natCast (2 : ℝ) k, ← zpow_neg, ← zpow_add₀ (by norm_num)]
      congr 1
    have hnorm : ‖(2 : ℝ) ^ (-J) • ((2 * Real.pi) • ξ)‖ =
        (2 : ℝ) ^ p * (r k * (2 * Real.pi * ‖ξ‖)) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt (zpow_pos (show (0:ℝ)<2 by norm_num) _)),
        Real.norm_of_nonneg (le_of_lt two_pi_pos), ← hfactor]
      field_simp [r_ne_zero k]
    by_cases hp : (k : ℤ) ≥ 1 - J
    · rw [if_pos hp]
      have hle : p ≤ (-1 : ℤ) := by omega
      have h2 : (2 : ℝ) ^ p ≤ (1 / 2 : ℝ) := by
        calc
          (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hle
          _ = (1 / 2 : ℝ) := by norm_num
      have hupper : (2 : ℝ) ^ p * (r k * (2 * Real.pi * ‖ξ‖)) < (6 / 5 : ℝ) := by
        have h3 := mul_lt_mul_of_pos_left hηθ.2 (zpow_pos (show (0:ℝ)<2 by norm_num) p)
        have h4 := mul_le_mul_of_nonneg_right h2 (le_of_lt (lt_trans (by norm_num) hηθ.1))
        linarith [h3, h4]
      have hχ : χ ((2 : ℝ) ^ (-J) • ((2 * Real.pi) • ξ)) = 1 := by
        apply χ_eq_one
        rw [hnorm]
        exact le_of_lt (by simpa [a0] using hupper)
      unfold OMA.S_mo_393913.scaledSymbol
      rw [hχ]
      simp
    · rw [if_neg hp]
      have hle : (0 : ℤ) ≤ p := by omega
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ p := by
        calc
          (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by norm_num
          _ ≤ (2 : ℝ) ^ p := zpow_le_zpow_right₀ (by norm_num) hle
      have hlower : (5 / 4 : ℝ) ≤ (2 : ℝ) ^ p * (r k * (2 * Real.pi * ‖ξ‖)) := by
        have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt (lt_trans (by norm_num) hηθ.1))
        linarith [h3, hηθ.1]
      have hχ : χ ((2 : ℝ) ^ (-J) • ((2 * Real.pi) • ξ)) = 0 := by
        apply χ_eq_zero
        rw [hnorm]
        simpa [r0] using hlower
      unfold OMA.S_mo_393913.scaledSymbol
      rw [hχ]
      simp

/-- A scaled real Schwartz symbol, as a complex Schwartz function. -/
noncomputable def mSchwartz (m : SchwartzMap E ℝ) (J : ℤ) : SchwartzMap E ℂ :=
  (compSmul ((2 : ℝ) ^ (-J)) (zpow_ne_zero _ (by norm_num))
    (compSmul (2 * Real.pi) two_pi_pos.ne' m)).postcompCLM Complex.ofRealCLM

theorem mSchwartz_apply (m : SchwartzMap E ℝ) (J : ℤ) (ξ : E) :
    mSchwartz m J ξ = (OMA.S_mo_393913.scaledSymbol m J ((2 * Real.pi) • ξ) : ℂ) := by
  unfold mSchwartz OMA.S_mo_393913.scaledSymbol
  show (m ((2 * Real.pi) • ((2 : ℝ) ^ (-J) • ξ)) : ℂ) =
    (m ((2 : ℝ) ^ (-J) • ((2 * Real.pi) • ξ)) : ℂ)
  congr 2
  rw [smul_smul, smul_smul]
  congr 1
  ring

theorem mSchwartz_hasTemperateGrowth (m : SchwartzMap E ℝ) (J : ℤ) :
    (fun ξ => (OMA.S_mo_393913.scaledSymbol m J ((2 * Real.pi) • ξ) : ℂ)).HasTemperateGrowth := by
  have h := (mSchwartz m J).hasTemperateGrowth
  have heq : (fun ξ => (OMA.S_mo_393913.scaledSymbol m J ((2 * Real.pi) • ξ) : ℂ)) =
      (mSchwartz m J : E → ℂ) := by
    funext ξ
    exact (mSchwartz_apply m J ξ).symm
  rw [heq]
  exact h

/-- A multiplier is determined by its action on the Fourier transform of a wavelet. -/
theorem multiplier_wavelet_of_fourier (k : ℕ) (g : E → ℂ) (hg : g.HasTemperateGrowth)
    (target : SchwartzMap E ℂ)
    (hprod : ∀ ξ, g ξ * 𝓕 (waveletℂ k) ξ = 𝓕 target ξ) :
    SchwartzMap.fourierMultiplierCLM ℂ g (waveletℂ k) = target := by
  have h : 𝓕 (SchwartzMap.fourierMultiplierCLM ℂ g (waveletℂ k)) = 𝓕 target := by
    rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
    exact hprod ξ
  have h2 := congrArg (fun h => 𝓕⁻ h) h
  simpa using h2

/-- The low-pass cutoff keeps a sufficiently fine wavelet unchanged. -/
theorem multiplier_wavelet_χ_match (k : ℕ) (J : ℤ) (hj : (k : ℤ) ≥ 1 - J) :
    SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol χ J ((2 * Real.pi) • ξ) : ℂ))
      (waveletℂ k) = waveletℂ k := by
  apply multiplier_wavelet_of_fourier k _ (mSchwartz_hasTemperateGrowth χ J) _
  intro ξ
  have := scaledSymbol_mul_fourier_waveletℂ_χ k J ξ
  rwa [if_pos hj] at this

/-- The low-pass cutoff kills a wavelet that is too coarse. -/
theorem multiplier_wavelet_χ_mismatch (k : ℕ) (J : ℤ) (hj : ¬ (k : ℤ) ≥ 1 - J) :
    SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol χ J ((2 * Real.pi) • ξ) : ℂ))
      (waveletℂ k) = 0 := by
  apply multiplier_wavelet_of_fourier k _ (mSchwartz_hasTemperateGrowth χ J) _
  intro ξ
  have := scaledSymbol_mul_fourier_waveletℂ_χ k J ξ
  rw [if_neg hj] at this
  simpa using this

/-- A matching Littlewood--Paley cutoff does not change a wavelet. -/
theorem multiplier_wavelet_match (k : ℕ) (j : ℤ) (hj : j = -(k : ℤ)) :
    SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol φ j ((2 * Real.pi) • ξ) : ℂ))
      (waveletℂ k) = waveletℂ k := by
  have hg := gSchwartz_hasTemperateGrowth j
  have h : 𝓕 (SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol φ j ((2 * Real.pi) • ξ) : ℂ))
      (waveletℂ k)) = 𝓕 (waveletℂ k) := by
    rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
    have := scaledSymbol_mul_fourier_waveletℂ k j ξ
    rwa [if_pos hj] at this
  have h2 := congrArg (fun h => 𝓕⁻ h) h
  simpa using h2

/-- A nonmatching Littlewood--Paley cutoff kills a wavelet. -/
theorem multiplier_wavelet_mismatch (k : ℕ) (j : ℤ) (hj : j ≠ -(k : ℤ)) :
    SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol φ j ((2 * Real.pi) • ξ) : ℂ))
      (waveletℂ k) = 0 := by
  have hg := gSchwartz_hasTemperateGrowth j
  have h : 𝓕 (SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol φ j ((2 * Real.pi) • ξ) : ℂ))
      (waveletℂ k)) = 𝓕 (0 : SchwartzMap E ℂ) := by
    rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
    have := scaledSymbol_mul_fourier_waveletℂ k j ξ
    rw [if_neg hj] at this
    simpa using this
  have h2 := congrArg (fun h => 𝓕⁻ h) h
  simpa using h2

/-- The wavelets are uniformly bounded. -/
theorem wavelet_bound (k : ℕ) (x : E) : ‖wavelet k x‖ ≤ Bψ := by
  rw [wavelet_apply]
  exact Bψ_spec.2 _

/-- A wavelet times a Schwartz function is integrable. -/
theorem waveletℂ_integrable_mul (k : ℕ) (f : SchwartzMap E ℂ) :
    Integrable (fun x => (waveletℂ k x) * f x) volume := by
  apply f.integrable.bdd_mul
    (Complex.measurable_ofReal.comp (wavelet k).continuous.measurable).aestronglyMeasurable
  exact Eventually.of_forall (fun x => by
    simpa using wavelet_bound k x)

/-- Continuous representatives of a tempered distribution are unique. -/
theorem represents_unique {w : TemperedDistribution E ℂ} {g1 g2 : E → ℝ}
    (h1 : OMA.S_mo_393913.Represents w g1) (h2 : OMA.S_mo_393913.Represents w g2) :
    g1 = g2 := by
  by_contra hne
  obtain ⟨x, hx⟩ := not_forall.mp (fun h => hne (funext h))
  have key : ∀ {g1 g2 : E → ℝ}, OMA.S_mo_393913.Represents w g1 →
      OMA.S_mo_393913.Represents w g2 → g2 x < g1 x → False := by
    intro g1 g2 h1 h2 hlt
    let d : E → ℝ := fun y => g1 y - g2 y
    have hdx : 0 < d x := sub_pos.mpr hlt
    have hcont : Continuous d := h1.1.sub h2.1
    have hca : ContinuousAt d x := hcont.continuousAt
    rw [Metric.continuousAt_iff] at hca
    obtain ⟨δ, hδ, hball⟩ := hca (d x / 2) (half_pos hdx)
    have hdy : ∀ y ∈ Metric.ball x δ, d x / 2 < d y := by
      intro y hy
      have h := hball (Metric.mem_ball.mp hy)
      rw [Real.dist_eq] at h
      have h2 := abs_lt.mp h
      linarith
    let bump : ContDiffBump x := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
    let bS : SchwartzMap E ℝ := bump.hasCompactSupport.toSchwartzMap bump.contDiff
    have hbS : ∀ y, bS y = bump y := fun y => rfl
    let fℂ : SchwartzMap E ℂ := bS.postcompCLM Complex.ofRealCLM
    have hfℂ : ∀ y, fℂ y = (bS y : ℂ) := fun y => rfl
    have hsubC : Integrable (fun y => (g1 y : ℂ) * fℂ y - (g2 y : ℂ) * fℂ y) volume :=
      (h1.2 fℂ).1.sub (h2.2 fℂ).1
    have hsubR : Integrable (fun y => d y * bS y) volume := by
      have hre := hsubC.re
      convert hre using 1
      ext y
      simp [d, hfℂ, Complex.mul_re, Complex.sub_re, sub_mul]
    have hzeroC : ∫ y, ((d y * bS y : ℝ) : ℂ) ∂volume = 0 := by
      have h1eq := (h1.2 fℂ).2
      have h2eq := (h2.2 fℂ).2
      have hsubint := integral_sub (h1.2 fℂ).1 (h2.2 fℂ).1
      have h0 : ∫ y, ((g1 y : ℂ) * fℂ y - (g2 y : ℂ) * fℂ y) ∂volume = 0 := by
        rw [hsubint, ← h1eq, ← h2eq, sub_self]
      convert h0 using 1
      apply integral_congr_ae
      filter_upwards with y
      simp [d, hfℂ]
      ring
    have hzero : ∫ y, d y * bS y ∂volume = 0 := by
      rw [integral_complex_ofReal] at hzeroC
      exact Complex.ofReal_eq_zero.mp hzeroC
    have hnonneg : 0 ≤ fun y => d y * bS y := by
      intro y
      by_cases hy : y ∈ Metric.ball x δ
      · exact mul_nonneg (le_of_lt (lt_trans (half_pos hdx) (hdy y hy))) bump.nonneg
      · have hby : bS y = 0 := by
          have : y ∉ Function.support bump := by
            rwa [bump.support_eq]
          exact Function.notMem_support.mp this
        simp [hby]
    have hsupp : Function.support (fun y => d y * bS y) = Metric.ball x δ := by
      have hsub : Metric.ball x δ ⊆ Function.support d := by
        intro y hy
        exact ne_of_gt (lt_trans (half_pos hdx) (hdy y hy))
      rw [Function.support_mul, show Function.support bS = Metric.ball x δ from bump.support_eq,
        Set.inter_eq_right.mpr hsub]
    have hpos : 0 < ∫ y, d y * bS y ∂volume :=
      (integral_pos_iff_support_of_nonneg hnonneg hsubR).mpr (by
        rw [hsupp]
        exact Metric.measure_ball_pos volume x hδ)
    exact ne_of_gt hpos hzero
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact key h2 h1 hlt
  · exact key h1 h2 hgt

/-- If a cutoff output is represented by a continuous function, the cutoff selects it. -/
theorem dyadicCutoff_eq_of_represents (m : SchwartzMap E ℝ) (j : ℤ)
    (u : TemperedDistribution E ℂ) (g : E → ℝ)
    (hrep : OMA.S_mo_393913.Represents
      (TemperedDistribution.fourierMultiplierCLM ℂ
        (fun ξ => (OMA.S_mo_393913.scaledSymbol m j ((2 * Real.pi) • ξ) : ℂ)) u) g) :
    OMA.S_mo_393913.dyadicCutoff m j u = g := by
  unfold OMA.S_mo_393913.dyadicCutoff
  dsimp
  have h : ∃ g' : E → ℝ, OMA.S_mo_393913.Represents
      (TemperedDistribution.fourierMultiplierCLM ℂ
        (fun ξ => (OMA.S_mo_393913.scaledSymbol m j ((2 * Real.pi) • ξ) : ℂ)) u) g' :=
    ⟨g, hrep⟩
  rw [dif_pos h]
  exact represents_unique (Classical.choose_spec h) hrep

/-- The distribution associated to a wavelet. -/
noncomputable def waveletTD (k : ℕ) : TemperedDistribution E ℂ :=
  (waveletℂ k : TemperedDistribution E ℂ)

theorem waveletTD_apply (k : ℕ) (f : SchwartzMap E ℂ) :
    waveletTD k f = ∫ x, f x • waveletℂ k x ∂volume :=
  SchwartzMap.coe_apply (waveletℂ k) f

/-- A Fourier multiplier acting on a wavelet distribution is the distribution of the
corresponding Schwartz multiplier output. -/
theorem cutoff_wavelet_of_multiplier (k : ℕ) (m : SchwartzMap E ℝ) (J : ℤ)
    (target : SchwartzMap E ℂ)
    (h : SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol m J ((2 * Real.pi) • ξ) : ℂ))
      (waveletℂ k) = target) :
    TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol m J ((2 * Real.pi) • ξ) : ℂ))
      (waveletTD k) = (target : TemperedDistribution E ℂ) := by
  have hg := mSchwartz_hasTemperateGrowth m J
  change TemperedDistribution.fourierMultiplierCLM ℂ _
    ((waveletℂ k : TemperedDistribution E ℂ)) = _
  rw [TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hg, h]

/-- The zero distribution is represented by the zero function. -/
theorem represents_zero :
    OMA.S_mo_393913.Represents (0 : TemperedDistribution E ℂ) (0 : E → ℝ) := by
  refine ⟨continuous_const, fun f => ⟨?_, ?_⟩⟩
  · simp
  · simp

/-- The distribution associated to a finite finite sum. -/
noncomputable def Pdist (N : ℕ) : TemperedDistribution E ℂ :=
  ∑ k ∈ Finset.range N, (a k : ℂ) • waveletTD k

theorem Pdist_apply (N : ℕ) (f : SchwartzMap E ℂ) :
    Pdist N f = ∑ k ∈ Finset.range N, (a k : ℂ) • waveletTD k f := by
  unfold Pdist
  induction (Finset.range N) using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      have hadd : ((a k : ℂ) • waveletTD k + ∑ j ∈ s, (a j : ℂ) • waveletTD j) f =
          ((a k : ℂ) • waveletTD k) f + (∑ j ∈ s, (a j : ℂ) • waveletTD j) f := rfl
      rw [hadd, ih]
      rfl

/-- A Fourier multiplier distributes over a finite finite sum. -/
theorem multiplier_Pdist (N : ℕ) (g : E → ℂ) :
    TemperedDistribution.fourierMultiplierCLM ℂ g (Pdist N) =
      ∑ k ∈ Finset.range N,
        (a k : ℂ) • TemperedDistribution.fourierMultiplierCLM ℂ g (waveletTD k) := by
  unfold Pdist
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]

/-- A bump cutoff acts on a wavelet distribution by selecting the matching scale. -/
theorem multiplier_waveletTD_φ (k : ℕ) (j : ℤ) :
    TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol φ j ((2 * Real.pi) • ξ) : ℂ))
      (waveletTD k) =
      if j = -(k : ℤ) then waveletTD k else 0 := by
  by_cases hj : j = -(k : ℤ)
  · rw [if_pos hj]
    exact cutoff_wavelet_of_multiplier k φ j (waveletℂ k)
      (multiplier_wavelet_match k j hj)
  · rw [if_neg hj]
    have h := cutoff_wavelet_of_multiplier k φ j (0 : SchwartzMap E ℂ)
      (multiplier_wavelet_mismatch k j hj)
    simpa using h

/-- A low-pass cutoff acts on a wavelet distribution by selecting fine scales. -/
theorem multiplier_waveletTD_χ (k : ℕ) (J : ℤ) :
    TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol χ J ((2 * Real.pi) • ξ) : ℂ))
      (waveletTD k) =
      if (k : ℤ) ≥ 1 - J then waveletTD k else 0 := by
  by_cases hj : (k : ℤ) ≥ 1 - J
  · rw [if_pos hj]
    exact cutoff_wavelet_of_multiplier k χ J (waveletℂ k)
      (multiplier_wavelet_χ_match k J hj)
  · rw [if_neg hj]
    have h := cutoff_wavelet_of_multiplier k χ J (0 : SchwartzMap E ℂ)
      (multiplier_wavelet_χ_mismatch k J hj)
    simpa using h

/-- A low-pass cutoff of a finite finite sum is the corresponding tail of that sum. -/
theorem multiplier_Pdist_χ (J : ℤ) (N : ℕ) :
    TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol χ J ((2 * Real.pi) • ξ) : ℂ))
      (Pdist N) =
      ∑ k ∈ Finset.range N,
        (if (k : ℤ) ≥ 1 - J then (a k : ℂ) • waveletTD k else 0) := by
  rw [multiplier_Pdist]
  apply Finset.sum_congr rfl
  intro k _
  rw [multiplier_waveletTD_χ]
  by_cases h : (k : ℤ) ≥ 1 - J
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, smul_zero]

/-- The tail of a finite finite sum is the difference of two finite sums. -/
theorem multiplier_Pdist_χ_sub (J : ℤ) (N : ℕ) (hMN : (1 - J).toNat ≤ N) :
    TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol χ J ((2 * Real.pi) • ξ) : ℂ))
      (Pdist N) = Pdist N - Pdist (1 - J).toNat := by
  rw [multiplier_Pdist_χ]
  have hfilter : (Finset.range N).filter (fun k : ℕ => (k : ℤ) ≥ 1 - J) =
      (Finset.range N).filter (fun k : ℕ => (1 - J).toNat ≤ k) := by
    apply Finset.filter_congr
    intro k _
    exact Int.toNat_le.symm
  rw [← Finset.sum_filter, hfilter, ← Finset.sum_range_sub_sum_range hMN]
  rfl

/-- A matching bump cutoff of a long finite sum leaves only the matching wavelet. -/
theorem multiplier_Pdist_φ (m N : ℕ) (hm : m < N) :
    TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol φ (-(m : ℤ)) ((2 * Real.pi) • ξ) : ℂ))
      (Pdist N) = (a m : ℂ) • waveletTD m := by
  rw [multiplier_Pdist]
  rw [Finset.sum_congr rfl (fun k _ => by rw [multiplier_waveletTD_φ])]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hm)]
  · rw [if_pos rfl]
  · intro k _ hkm
    have hne : ¬ (-(m : ℤ)) = -(k : ℤ) := by
      intro h
      apply hkm
      have hmk : (m : ℤ) = (k : ℤ) := neg_inj.mp h
      exact_mod_cast hmk.symm
    simp [hne]

/-- The finite-sum distribution acts by integration against the finite sum. -/
theorem Pdist_apply' (N : ℕ) (f : SchwartzMap E ℂ) :
    Pdist N f = ∫ x, (waveletSum N x : ℂ) * f x ∂volume := by
  rw [Pdist_apply]
  have hterm : ∀ k : ℕ, (a k : ℂ) • waveletTD k f =
      ∫ x, (a k : ℂ) * ((waveletℂ k x) * f x) ∂volume := by
    intro k
    rw [waveletTD_apply, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    simp [smul_eq_mul, mul_comm, mul_left_comm]
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  rw [← integral_finsetSum (Finset.range N) (fun k _ => (waveletℂ_integrable_mul k f).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  unfold waveletSum
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [waveletℂ_apply]
  ring

/-- The tail of the limit distribution is represented by the tail function. -/
theorem represents_tailFun (M : ℕ) :
    OMA.S_mo_393913.Represents (uDist - Pdist M) (tailFun M) := by
  refine ⟨tailFun_continuous M, fun f => ⟨tailFun_integrable_mul M f, ?_⟩⟩
  have hsub : (uDist - Pdist M) f = uDist f - Pdist M f := rfl
  rw [hsub, uDist_apply, Pdist_apply',
    ← integral_sub (uFun_integrable_mul f) (waveletSum_integrable_mul M f)]
  apply integral_congr_ae
  filter_upwards with x
  simp [tailFun, sub_mul]

/-- A scalar multiple of a wavelet distribution is represented by the scaled wavelet. -/
theorem represents_smul_waveletTD (m : ℕ) (c : ℝ) :
    OMA.S_mo_393913.Represents ((c : ℂ) • waveletTD m) (fun x => c * wavelet m x) := by
  refine ⟨(wavelet m).continuous.const_mul c, fun f => ⟨?_, ?_⟩⟩
  · apply f.integrable.bdd_mul
      (Complex.measurable_ofReal.comp ((wavelet m).continuous.const_mul c).measurable).aestronglyMeasurable
    exact Eventually.of_forall (fun x => by
      have h := mul_le_mul_of_nonneg_left (wavelet_bound m x) (abs_nonneg c)
      simpa [Complex.norm_real, norm_mul, abs_mul] using h)
  · have hsmul : ((c : ℂ) • waveletTD m) f = (c : ℂ) • waveletTD m f := rfl
    rw [hsmul, waveletTD_apply, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    simp [smul_eq_mul, waveletℂ_apply]
    ring

/-- The finite-sum distributions converge pointwise to the limit distribution. -/
theorem Pdist_tendsto (f : SchwartzMap E ℂ) :
    Filter.Tendsto (fun N => Pdist N f) Filter.atTop (𝓝 (uDist f)) := by
  rw [uDist_apply]
  have h := tendsto_integral_of_dominated_convergence (μ := volume)
    (fun x => Kψ * ‖f x‖)
    (fun N => ((Complex.measurable_ofReal.comp (waveletSum_continuous N).measurable).mul
      f.continuous.measurable).aestronglyMeasurable)
    (f.integrable.norm.const_mul Kψ)
    (fun N => Eventually.of_forall (fun x => by
      have hb := mul_le_mul_of_nonneg_right
        (show ‖(waveletSum N x : ℂ)‖ ≤ Kψ by simpa using waveletSum_bound N x)
        (norm_nonneg (f x))
      rw [← norm_mul] at hb
      simpa using hb))
    (Eventually.of_forall (fun x =>
      ((Complex.continuous_ofReal.tendsto (uFun x)).comp (uFun_tendsto x)).mul tendsto_const_nhds))
  exact h.congr (fun N => (Pdist_apply' N f).symm)

/-- The finite-sum distributions converge to the limit distribution. -/
theorem Pdist_tendsto_TD :
    Filter.Tendsto Pdist Filter.atTop (𝓝 uDist) :=
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr (fun f => Pdist_tendsto f)

/-- Fourier multipliers preserve the convergence of the finite-sum distributions. -/
theorem multiplier_Pdist_tendsto (g : E → ℂ) :
    Filter.Tendsto (fun N => TemperedDistribution.fourierMultiplierCLM ℂ g (Pdist N))
      Filter.atTop (𝓝 (TemperedDistribution.fourierMultiplierCLM ℂ g uDist)) :=
  ((TemperedDistribution.fourierMultiplierCLM ℂ g).continuous.tendsto uDist).comp
    Pdist_tendsto_TD

/-- A matching bump cutoff of the limit distribution leaves the matching wavelet term. -/
theorem multiplier_φ_uDist_neg (m : ℕ) :
    TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol φ (-(m : ℤ)) ((2 * Real.pi) • ξ) : ℂ))
      uDist = (a m : ℂ) • waveletTD m := by
  have hlim1 := multiplier_Pdist_tendsto
    (fun ξ => (OMA.S_mo_393913.scaledSymbol φ (-(m : ℤ)) ((2 * Real.pi) • ξ) : ℂ))
  have hconst : Filter.Tendsto (fun _ : ℕ => (a m : ℂ) • waveletTD m)
      Filter.atTop (𝓝 ((a m : ℂ) • waveletTD m)) := tendsto_const_nhds
  have heq : (fun N => TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol φ (-(m : ℤ)) ((2 * Real.pi) • ξ) : ℂ))
      (Pdist N)) =ᶠ[Filter.atTop] (fun _ : ℕ => (a m : ℂ) • waveletTD m) := by
    filter_upwards [eventually_ge_atTop (m + 1)] with N hN
    exact multiplier_Pdist_φ m N (lt_of_lt_of_le (Nat.lt_succ_self m) hN)
  have hlim1' := hlim1.congr' heq
  exact tendsto_nhds_unique hlim1' hconst

/-- A positive-index bump cutoff kills the limit distribution. -/
theorem multiplier_φ_uDist_pos (j : ℤ) (hj : 0 < j) :
    TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol φ j ((2 * Real.pi) • ξ) : ℂ))
      uDist = 0 := by
  have hlim1 := multiplier_Pdist_tendsto
    (fun ξ => (OMA.S_mo_393913.scaledSymbol φ j ((2 * Real.pi) • ξ) : ℂ))
  have heq : (fun N => TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol φ j ((2 * Real.pi) • ξ) : ℂ))
      (Pdist N)) =ᶠ[Filter.atTop] (fun _ : ℕ => (0 : TemperedDistribution E ℂ)) := by
    filter_upwards with N
    rw [multiplier_Pdist]
    apply Finset.sum_eq_zero
    intro k _
    rw [multiplier_waveletTD_φ]
    have hne : j ≠ -(k : ℤ) := by
      intro h
      have : (k : ℤ) ≤ 0 := by omega
      have hk : (0 : ℤ) ≤ k := by positivity
      omega
    rw [if_neg hne, smul_zero]
  have hlim1' := hlim1.congr' heq
  exact tendsto_nhds_unique hlim1' tendsto_const_nhds

/-- The bump cutoff of the limit distribution at a matching scale is the scaled wavelet. -/
theorem dyadicCutoff_φ_uDist (m : ℕ) :
    OMA.S_mo_393913.dyadicCutoff φ (-(m : ℤ)) uDist = fun x => a m * wavelet m x := by
  apply dyadicCutoff_eq_of_represents
  rw [multiplier_φ_uDist_neg]
  exact represents_smul_waveletTD m (a m)

/-- A positive-index bump cutoff of the limit distribution is zero. -/
theorem dyadicCutoff_φ_uDist_pos (j : ℤ) (hj : 0 < j) :
    OMA.S_mo_393913.dyadicCutoff φ j uDist = 0 := by
  apply dyadicCutoff_eq_of_represents
  rw [multiplier_φ_uDist_pos j hj]
  exact represents_zero

/-- The low-pass cutoff of the limit distribution is the corresponding tail distribution. -/
theorem multiplier_χ_uDist (J : ℤ) :
    TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol χ J ((2 * Real.pi) • ξ) : ℂ))
      uDist = uDist - Pdist (1 - J).toNat := by
  let M := (1 - J).toNat
  have hlim1 := multiplier_Pdist_tendsto
    (fun ξ => (OMA.S_mo_393913.scaledSymbol χ J ((2 * Real.pi) • ξ) : ℂ))
  have hlim2 : Filter.Tendsto (fun N => Pdist N - Pdist M)
      Filter.atTop (𝓝 (uDist - Pdist M)) :=
    Pdist_tendsto_TD.sub tendsto_const_nhds
  have heq : (fun N => TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ => (OMA.S_mo_393913.scaledSymbol χ J ((2 * Real.pi) • ξ) : ℂ))
      (Pdist N)) =ᶠ[Filter.atTop] (fun N => Pdist N - Pdist M) := by
    filter_upwards [eventually_ge_atTop M] with N hN
    exact multiplier_Pdist_χ_sub J N hN
  have hlim1' := hlim1.congr' heq
  exact tendsto_nhds_unique hlim1' hlim2

/-- The low-pass cutoff of the limit distribution is the tail function. -/
theorem dyadicCutoff_χ_uDist (J : ℤ) :
    OMA.S_mo_393913.dyadicCutoff χ J uDist = tailFun (1 - J).toNat := by
  apply dyadicCutoff_eq_of_represents
  rw [multiplier_χ_uDist J]
  exact represents_tailFun _

/-- The tail cutoff tends to zero in the essential supremum norm. -/
theorem inSh_uDist : OMA.S_mo_393913.InSh χ uDist := by
  unfold OMA.S_mo_393913.InSh
  have hM : Filter.Tendsto (fun j : ℤ => (1 - j).toNat) Filter.atBot Filter.atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [Iic_mem_atBot (1 - (b : ℤ))] with j hj
    have hj' : j ≤ 1 - (b : ℤ) := hj
    have hb : (b : ℤ) ≤ 1 - j := by omega
    have hnn : 0 ≤ 1 - j := le_trans (Int.natCast_nonneg b) hb
    have hcast : ((1 - j).toNat : ℤ) = 1 - j := Int.toNat_of_nonneg hnn
    have hbt : (b : ℤ) ≤ ((1 - j).toNat : ℤ) := by rw [hcast]; exact hb
    exact_mod_cast hbt
  have hreal : Filter.Tendsto
      (fun j : ℤ => Kψ / Real.sqrt (((1 - j).toNat : ℝ) + 1)) Filter.atBot (𝓝 0) :=
    (tendsto_div_sqrt_atTop Kψ).comp hM
  have hofReal : Filter.Tendsto
      (fun j : ℤ => ENNReal.ofReal (Kψ / Real.sqrt (((1 - j).toNat : ℝ) + 1)))
      Filter.atBot (𝓝 (ENNReal.ofReal 0)) := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at hofReal
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal
    (fun j => bot_le)
  intro j
  dsimp
  rw [dyadicCutoff_χ_uDist j, eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ (tailFun_bound _))

/-- A compactly supported bump used as the test function. -/
noncomputable def fBump : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The test function, supported in the unit ball. -/
noncomputable def fTest : SchwartzMap E ℝ :=
  fBump.hasCompactSupport.toSchwartzMap fBump.contDiff

/-- The test function is nonnegative. -/
theorem fTest_nonneg (x : E) : 0 ≤ fTest x := fBump.nonneg

/-- The support of the test function is the unit ball. -/
theorem fTest_support : Function.support fTest = Metric.ball (0 : E) 1 :=
  fBump.support_eq

/-- Points in the support of the test function lie in the unit ball. -/
theorem fTest_norm_le_one {x : E} (hx : fTest x ≠ 0) : ‖x‖ ≤ 1 := by
  have hmem : x ∈ Metric.ball (0 : E) 1 := by
    have : x ∈ Function.support fTest := hx
    rwa [fTest_support] at this
  exact (mem_ball_zero_iff.mp hmem).le

/-- The test function has positive integral. -/
theorem fTest_integral_pos : 0 < ∫ x, fTest x ∂volume := by
  apply (integral_pos_iff_support_of_nonneg fTest_nonneg fTest.integrable).mpr
  rw [fTest_support]
  exact Metric.measure_ball_pos volume (0 : E) (by norm_num)

/-- A bounded continuous function times the test function is integrable. -/
theorem integrable_mul_fTest {g : E → ℝ} (hg : Continuous g) (C : ℝ)
    (hC : ∀ x, ‖g x‖ ≤ C) :
    Integrable (fun x => g x * fTest x) volume := by
  apply fTest.integrable.bdd_mul hg.measurable.aestronglyMeasurable
  exact Eventually.of_forall hC

/-- The integral of the test function. -/
noncomputable def Itest : ℝ := ∫ x, fTest x ∂volume

/-- The integral of the test function is positive. -/
theorem Itest_pos : 0 < Itest := fTest_integral_pos

/-- The integral of a wavelet against the test function is close to the value at the origin. -/
theorem wavelet_integral_bound (m : ℕ) :
    ‖(∫ x, wavelet m x * fTest x ∂volume) - ψ 0 * Itest‖ ≤
      Lψ * (r m)⁻¹ * Itest := by
  have hdiffcont : Continuous (fun x => wavelet m x - ψ 0) :=
    (wavelet m).continuous.sub continuous_const
  have hC : ∀ x, ‖wavelet m x - ψ 0‖ ≤ Bψ + ‖ψ 0‖ := by
    intro x
    exact (norm_sub_le _ _).trans (add_le_add (wavelet_bound m x) le_rfl)
  have hginteg := integrable_mul_fTest hdiffcont (Bψ + ‖ψ 0‖) hC
  have hwint := integrable_mul_fTest (wavelet m).continuous Bψ (wavelet_bound m)
  have hsplit : (∫ x, wavelet m x * fTest x ∂volume) =
      (∫ x, (wavelet m x - ψ 0) * fTest x ∂volume) + ψ 0 * Itest := by
    have hI : ψ 0 * Itest = ∫ x, ψ 0 * fTest x ∂volume := by
      rw [Itest, ← integral_const_mul]
    rw [hI, ← integral_add hginteg (fTest.integrable.const_mul (ψ 0))]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have hsub : (∫ x, wavelet m x * fTest x ∂volume) - ψ 0 * Itest =
      ∫ x, (wavelet m x - ψ 0) * fTest x ∂volume := by
    rw [hsplit]
    ring
  have hpoint : ∀ x, ‖(wavelet m x - ψ 0) * fTest x‖ ≤ Lψ * (r m)⁻¹ * fTest x := by
    intro x
    rw [wavelet_apply, norm_mul, Real.norm_eq_abs (fTest x),
      abs_of_nonneg (fTest_nonneg x)]
    by_cases hf0 : fTest x = 0
    · simp [hf0]
    · have hx := fTest_norm_le_one hf0
      have h := Lψ_spec.2 0 ((r m)⁻¹ • x)
      have hnorm : ‖(r m)⁻¹ • x - 0‖ = (r m)⁻¹ * ‖x‖ := by
        rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (r_pos m))]
      have habs : ‖ψ ((r m)⁻¹ • x) - ψ 0‖ ≤ Lψ * (r m)⁻¹ * ‖x‖ :=
        h.trans_eq (by rw [hnorm]; ring)
      have hnn : 0 ≤ Lψ * (r m)⁻¹ := mul_nonneg Lψ_spec.1 (inv_nonneg.mpr (r_pos m).le)
      calc ‖ψ ((r m)⁻¹ • x) - ψ 0‖ * fTest x
          ≤ (Lψ * (r m)⁻¹ * ‖x‖) * fTest x :=
            mul_le_mul_of_nonneg_right habs (fTest_nonneg x)
        _ ≤ (Lψ * (r m)⁻¹ * 1) * fTest x := by
            apply mul_le_mul_of_nonneg_right _ (fTest_nonneg x)
            exact mul_le_mul_of_nonneg_left hx hnn
        _ = Lψ * (r m)⁻¹ * fTest x := by ring
  rw [hsub]
  calc ‖∫ x, (wavelet m x - ψ 0) * fTest x ∂volume‖
      ≤ ∫ x, ‖(wavelet m x - ψ 0) * fTest x‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, Lψ * (r m)⁻¹ * fTest x ∂volume :=
        integral_mono hginteg.norm (fTest.integrable.const_mul _) hpoint
    _ = Lψ * (r m)⁻¹ * Itest := by rw [integral_const_mul]; rfl

/-- Eventually, the integral of a wavelet against the test function is at least half its
limiting value. -/
theorem wavelet_integral_eventually_lower :
    ∀ᶠ m in Filter.atTop, ψ 0 * Itest / 2 ≤ ∫ x, wavelet m x * fTest x ∂volume := by
  have hr0 : Filter.Tendsto (fun m => (2 : ℝ) ^ m) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hr : Filter.Tendsto r Filter.atTop Filter.atTop := hr0
  have hinv : Filter.Tendsto (fun m => (r m)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hr
  have hprod : Filter.Tendsto (fun m => Lψ * Itest * (r m)⁻¹) Filter.atTop (𝓝 0) := by
    simpa using hinv.const_mul (Lψ * Itest)
  have hpos : 0 < ψ 0 * Itest / 2 := half_pos (mul_pos ψ_zero_pos Itest_pos)
  have hev := hprod.eventually (eventually_lt_nhds hpos)
  filter_upwards [hev] with m hm
  have hb := wavelet_integral_bound m
  have hnormlt : ‖(∫ x, wavelet m x * fTest x ∂volume) - ψ 0 * Itest‖ < ψ 0 * Itest / 2 := by
    apply lt_of_le_of_lt hb
    have heq : Lψ * (r m)⁻¹ * Itest = Lψ * Itest * (r m)⁻¹ := by ring
    rwa [heq]
  have habs := abs_lt.mp (by simpa [Real.norm_eq_abs] using hnormlt)
  linarith [habs.1]

/-- The tail is uniformly bounded by the interval constant. -/
theorem tailFun_norm_le_Kψ (M : ℕ) (x : E) : ‖tailFun M x‖ ≤ Kψ := by
  have hsqrt : 1 ≤ Real.sqrt ((M : ℝ) + 1) := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast Nat.le_add_left 1 M
  exact (tailFun_bound M x).trans (div_le_self Kψ_nonneg hsqrt)

/-- The error made by replacing the tail by its value at the origin is exponentially small. -/
theorem pairingError_bound (m : ℕ) :
    ‖∫ x, (tailFun (m + 2) x - ψ 0 * A (m + 2)) * (a m * wavelet m x) * fTest x ∂volume‖ ≤
      ((3 * Lψ) * (r (m + 2))⁻¹ / Real.sqrt (((m + 2 : ℕ) : ℝ) + 1)) * |a m| * Bψ * Itest := by
  have hsqrt : 1 ≤ Real.sqrt (((m + 2 : ℕ) : ℝ) + 1) := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast Nat.le_add_left 1 (m + 2)
  have htail : ∀ x, ‖tailFun (m + 2) x‖ ≤ Kψ := by
    intro x
    exact (tailFun_bound (m + 2) x).trans (div_le_self Kψ_nonneg hsqrt)
  have hA1 : |A (m + 2)| ≤ 1 := by
    rw [A_abs]
    exact div_le_self zero_le_one hsqrt
  have hdiffglobal : ∀ x, ‖tailFun (m + 2) x - ψ 0 * A (m + 2)‖ ≤ Kψ + Bψ := by
    intro x
    have hmul : ‖ψ 0 * A (m + 2)‖ ≤ Bψ * 1 := by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (Bψ_spec.2 0) hA1 (abs_nonneg _) Bψ_spec.1
    calc ‖tailFun (m + 2) x - ψ 0 * A (m + 2)‖
        ≤ ‖tailFun (m + 2) x‖ + ‖ψ 0 * A (m + 2)‖ := norm_sub_le _ _
      _ ≤ Kψ + Bψ * 1 := add_le_add (htail x) hmul
      _ = Kψ + Bψ := by ring
  have hgcont : Continuous (fun x => (tailFun (m + 2) x - ψ 0 * A (m + 2)) * (a m * wavelet m x)) :=
    ((tailFun_continuous (m + 2)).sub continuous_const).mul
      (continuous_const.mul (wavelet m).continuous)
  have hg : ∀ x, ‖(tailFun (m + 2) x - ψ 0 * A (m + 2)) * (a m * wavelet m x)‖ ≤
      (Kψ + Bψ) * (|a m| * Bψ) := by
    intro x
    rw [norm_mul, norm_mul, Real.norm_eq_abs (a m)]
    apply mul_le_mul (hdiffglobal x) _
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (add_nonneg Kψ_nonneg Bψ_spec.1)
    exact mul_le_mul_of_nonneg_left (wavelet_bound m x) (abs_nonneg _)
  have ginteg := integrable_mul_fTest hgcont ((Kψ + Bψ) * (|a m| * Bψ)) hg
  have hδnn : 0 ≤ (3 * Lψ) * (r (m + 2))⁻¹ / Real.sqrt (((m + 2 : ℕ) : ℝ) + 1) := by
    apply div_nonneg _ (Real.sqrt_nonneg _)
    exact mul_nonneg (mul_nonneg (by norm_num) Lψ_spec.1) (inv_nonneg.mpr (r_pos _).le)
  have hpoint : ∀ x, ‖(tailFun (m + 2) x - ψ 0 * A (m + 2)) * (a m * wavelet m x) * fTest x‖ ≤
      ((3 * Lψ) * (r (m + 2))⁻¹ / Real.sqrt (((m + 2 : ℕ) : ℝ) + 1)) * |a m| * Bψ * fTest x := by
    intro x
    rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (a m), Real.norm_eq_abs (fTest x),
      abs_of_nonneg (fTest_nonneg x)]
    by_cases hf0 : fTest x = 0
    · simp [hf0]
    · have hx := fTest_norm_le_one hf0
      have hd := tailFun_sub_zero_bound (m + 2) x hx
      have hw := wavelet_bound m x
      have h1 : ‖tailFun (m + 2) x - ψ 0 * A (m + 2)‖ * (|a m| * ‖wavelet m x‖) ≤
          ((3 * Lψ) * (r (m + 2))⁻¹ / Real.sqrt (((m + 2 : ℕ) : ℝ) + 1)) * (|a m| * Bψ) := by
        apply mul_le_mul hd _ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hδnn
        exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_right h1 (fTest_nonneg x)).trans_eq (by ring)
  calc ‖∫ x, (tailFun (m + 2) x - ψ 0 * A (m + 2)) * (a m * wavelet m x) * fTest x ∂volume‖
      ≤ ∫ x, ‖(tailFun (m + 2) x - ψ 0 * A (m + 2)) * (a m * wavelet m x) * fTest x‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, ((3 * Lψ) * (r (m + 2))⁻¹ / Real.sqrt (((m + 2 : ℕ) : ℝ) + 1)) * |a m| * Bψ *
          fTest x ∂volume :=
        integral_mono ginteg.norm (fTest.integrable.const_mul _) hpoint
    _ = ((3 * Lψ) * (r (m + 2))⁻¹ / Real.sqrt (((m + 2 : ℕ) : ℝ) + 1)) * |a m| * Bψ * Itest := by
        rw [integral_const_mul]; rfl

/-- The integrand of the pairing at a negative scale. -/
noncomputable def pairingTerm (m : ℕ) : ℝ :=
  ∫ x, tailFun (m + 2) x * (a m * wavelet m x) * fTest x ∂volume

/-- The pairing integrand at a negative scale is the product of the two cutoffs. -/
theorem dyadicCutoff_product_integral (m : ℕ) :
    (∫ x, OMA.S_mo_393913.dyadicCutoff χ (-(m : ℤ) - 1) uDist x *
        OMA.S_mo_393913.dyadicCutoff φ (-(m : ℤ)) uDist x * fTest x ∂volume) =
      pairingTerm m := by
  have hJ : (1 - (-(m : ℤ) - 1)).toNat = m + 2 := by
    have h : 1 - (-(m : ℤ) - 1) = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h, Int.toNat_natCast]
  rw [dyadicCutoff_χ_uDist (-(m : ℤ) - 1), hJ, dyadicCutoff_φ_uDist m]
  rfl

/-- The pairing term splits into a main term and an exponentially small error. -/
theorem pairingTerm_eq (m : ℕ) :
    pairingTerm m = ψ 0 * A (m + 2) * a m * (∫ x, wavelet m x * fTest x ∂volume) +
      ∫ x, (tailFun (m + 2) x - ψ 0 * A (m + 2)) * (a m * wavelet m x) * fTest x ∂volume := by
  have hpint : Integrable (fun x => tailFun (m + 2) x * (a m * wavelet m x) * fTest x) volume := by
    have hgcont : Continuous (fun x => tailFun (m + 2) x * (a m * wavelet m x)) :=
      (tailFun_continuous (m + 2)).mul (continuous_const.mul (wavelet m).continuous)
    apply integrable_mul_fTest hgcont (Kψ * (|a m| * Bψ))
    intro x
    rw [norm_mul, norm_mul, Real.norm_eq_abs (a m)]
    exact mul_le_mul (tailFun_norm_le_Kψ (m + 2) x)
      (mul_le_mul_of_nonneg_left (wavelet_bound m x) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)) Kψ_nonneg
  have hmainint : Integrable
      (fun x => (ψ 0 * A (m + 2)) * (a m * wavelet m x) * fTest x) volume := by
    have hgcont : Continuous (fun x => (ψ 0 * A (m + 2)) * (a m * wavelet m x)) :=
      continuous_const.mul (continuous_const.mul (wavelet m).continuous)
    apply integrable_mul_fTest hgcont (‖ψ 0 * A (m + 2)‖ * (|a m| * Bψ))
    intro x
    rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (a m)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (wavelet_bound m x) (abs_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have herrint : Integrable
      (fun x => (tailFun (m + 2) x - ψ 0 * A (m + 2)) * (a m * wavelet m x) * fTest x) volume := by
    have hsub := hpint.sub hmainint
    apply hsub.congr
    filter_upwards with x
    simp only [Pi.sub_apply]
    ring
  have hsplitint : pairingTerm m =
      (∫ x, (ψ 0 * A (m + 2)) * (a m * wavelet m x) * fTest x ∂volume) +
        ∫ x, (tailFun (m + 2) x - ψ 0 * A (m + 2)) * (a m * wavelet m x) * fTest x ∂volume := by
    unfold pairingTerm
    rw [← integral_add hmainint herrint]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have hmain : (∫ x, (ψ 0 * A (m + 2)) * (a m * wavelet m x) * fTest x ∂volume) =
      ψ 0 * A (m + 2) * a m * (∫ x, wavelet m x * fTest x ∂volume) := by
    have hfun : (fun x => (ψ 0 * A (m + 2)) * (a m * wavelet m x) * fTest x) =
        fun x => (ψ 0 * A (m + 2) * a m) * (wavelet m x * fTest x) := by
      funext x
      ring
    rw [hfun, ← integral_const_mul]
  rw [hsplitint, hmain]

/-- Eventually, the pairing term is bounded below by a positive harmonic term. -/
theorem pairingTerm_eventually_lower :
    ∃ m0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, m0 ≤ m →
      c / ((m : ℝ) + 1) ≤ pairingTerm m := by
  set C := ψ 0 * (ψ 0 * Itest / 2) with hCdef
  set D := 6 * Lψ * Bψ * Itest with hDdef
  have hψ := ψ_zero_pos
  have hI := Itest_pos
  have hc0pos : 0 < ψ 0 * Itest / 2 := half_pos (mul_pos hψ hI)
  have hCpos : 0 < C := mul_pos hψ hc0pos
  have hDnn : 0 ≤ D := by
    apply mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Lψ_spec.1) Bψ_spec.1) hI.le
  -- The polynomially weighted inverse dyadic scale tends to zero.
  have hshift : Filter.Tendsto (fun m : ℕ => m + 2) Filter.atTop Filter.atTop :=
    tendsto_add_atTop_nat 2
  have h1 := (tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).comp hshift
  have h1' := h1.const_mul D
  have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).comp hshift).const_mul D
  have hsum := h1'.add h2
  have heq : (fun m : ℕ => D * ((m : ℝ) + 3) * (r (m + 2))⁻¹) =
      (fun m : ℕ => D * (((m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 2)) +
        D * (1 / 2 : ℝ) ^ (m + 2)) := by
    funext m
    have hinv : (r (m + 2))⁻¹ = (1 / 2 : ℝ) ^ (m + 2) := by
      rw [r, ← inv_pow]
      norm_num
    have hcast : (m : ℝ) + 3 = ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hinv, hcast]
    ring
  have hD : Filter.Tendsto (fun m : ℕ => D * ((m : ℝ) + 3) * (r (m + 2))⁻¹)
      Filter.atTop (𝓝 0) := by
    rw [heq]
    simpa using hsum
  have hC2 : 0 < C / 2 := half_pos hCpos
  have hevD := hD.eventually (eventually_lt_nhds hC2)
  obtain ⟨mI, hmI⟩ := eventually_atTop.1 wavelet_integral_eventually_lower
  obtain ⟨mD, hmD⟩ := eventually_atTop.1 hevD
  refine ⟨max mI mD, C / 6, by positivity, fun m hm => ?_⟩
  have hmI' := hmI m (le_trans (le_max_left _ _) hm)
  have hmD' := hmD m (le_trans (le_max_right _ _) hm)
  have hposm : 0 < (m : ℝ) + 3 := by positivity
  have hA := A_add_two_mul_a_lower m
  have hAa_nn : 0 ≤ A (m + 2) * a m :=
    le_trans (one_div_nonneg.mpr hposm.le) hA
  have h1m : ψ 0 * (1 / ((m : ℝ) + 3)) ≤ ψ 0 * (A (m + 2) * a m) :=
    mul_le_mul_of_nonneg_left hA hψ.le
  have hmainlower : C / ((m : ℝ) + 3) ≤ ψ 0 * A (m + 2) * a m *
      (∫ x, wavelet m x * fTest x ∂volume) := by
    have h := mul_le_mul h1m hmI' hc0pos.le (mul_nonneg hψ.le hAa_nn)
    have heq1 : ψ 0 * (1 / ((m : ℝ) + 3)) * (ψ 0 * Itest / 2) = C / ((m : ℝ) + 3) := by
      rw [hCdef]
      ring
    have heq2 : ψ 0 * (A (m + 2) * a m) * (∫ x, wavelet m x * fTest x ∂volume) =
        ψ 0 * A (m + 2) * a m * (∫ x, wavelet m x * fTest x ∂volume) := by ring
    rwa [heq1, heq2] at h
  -- The error is smaller than half the main term.
  have hsqrt1 : 1 ≤ Real.sqrt ((m : ℝ) + 1) := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast Nat.le_add_left 1 m
  have hsqrt2 : 1 ≤ Real.sqrt ((m : ℝ) + 2) := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast Nat.le_add_left 1 (m + 1)
  have hsqrt3 : 1 ≤ Real.sqrt (((m + 2 : ℕ) : ℝ) + 1) := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast Nat.le_add_left 1 (m + 2)
  have habs_a : |a m| ≤ 2 := by
    rw [a_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (add_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))
        (one_div_nonneg.mpr (Real.sqrt_nonneg _)))]
    have h1a : 1 / Real.sqrt ((m : ℝ) + 1) ≤ 1 := div_le_self zero_le_one hsqrt1
    have h2a : 1 / Real.sqrt ((m : ℝ) + 2) ≤ 1 := div_le_self zero_le_one hsqrt2
    linarith
  have hδnn : 0 ≤ (3 * Lψ) * (r (m + 2))⁻¹ :=
    mul_nonneg (mul_nonneg (by norm_num) Lψ_spec.1) (inv_nonneg.mpr (r_pos _).le)
  have hδle : (3 * Lψ) * (r (m + 2))⁻¹ / Real.sqrt (((m + 2 : ℕ) : ℝ) + 1) ≤
      (3 * Lψ) * (r (m + 2))⁻¹ := div_le_self hδnn hsqrt3
  have hηle : ((3 * Lψ) * (r (m + 2))⁻¹ / Real.sqrt (((m + 2 : ℕ) : ℝ) + 1)) * |a m| * Bψ * Itest ≤
      D * (r (m + 2))⁻¹ := by
    have h1e : ((3 * Lψ) * (r (m + 2))⁻¹ / Real.sqrt (((m + 2 : ℕ) : ℝ) + 1)) * |a m| ≤
        ((3 * Lψ) * (r (m + 2))⁻¹) * 2 :=
      mul_le_mul hδle habs_a (abs_nonneg _) hδnn
    have h2e : ((3 * Lψ) * (r (m + 2))⁻¹ / Real.sqrt (((m + 2 : ℕ) : ℝ) + 1)) * |a m| * Bψ ≤
        ((3 * Lψ) * (r (m + 2))⁻¹) * 2 * Bψ :=
      mul_le_mul_of_nonneg_right h1e Bψ_spec.1
    have h3e : ((3 * Lψ) * (r (m + 2))⁻¹ / Real.sqrt (((m + 2 : ℕ) : ℝ) + 1)) * |a m| * Bψ * Itest ≤
        ((3 * Lψ) * (r (m + 2))⁻¹) * 2 * Bψ * Itest :=
      mul_le_mul_of_nonneg_right h2e hI.le
    refine h3e.trans_eq ?_
    rw [hDdef]
    ring
  have hlt : ((3 * Lψ) * (r (m + 2))⁻¹ / Real.sqrt (((m + 2 : ℕ) : ℝ) + 1)) * |a m| * Bψ * Itest <
      C / (2 * ((m : ℝ) + 3)) := by
    have hltD : D * (r (m + 2))⁻¹ < (C / 2) / ((m : ℝ) + 3) := by
      rw [lt_div_iff₀ hposm]
      have heqD : D * (r (m + 2))⁻¹ * ((m : ℝ) + 3) = D * ((m : ℝ) + 3) * (r (m + 2))⁻¹ := by ring
      rwa [heqD]
    have hhalf : (C / 2) / ((m : ℝ) + 3) = C / (2 * ((m : ℝ) + 3)) := by rw [div_div]
    exact hηle.trans_lt (hhalf ▸ hltD)
  have hE := pairingError_bound m
  have hElower : -(((3 * Lψ) * (r (m + 2))⁻¹ / Real.sqrt (((m + 2 : ℕ) : ℝ) + 1)) * |a m| * Bψ * Itest) ≤
      ∫ x, (tailFun (m + 2) x - ψ 0 * A (m + 2)) * (a m * wavelet m x) * fTest x ∂volume := by
    have habsE : |∫ x, (tailFun (m + 2) x - ψ 0 * A (m + 2)) * (a m * wavelet m x) * fTest x ∂volume| ≤
        ((3 * Lψ) * (r (m + 2))⁻¹ / Real.sqrt (((m + 2 : ℕ) : ℝ) + 1)) * |a m| * Bψ * Itest := by
      simpa [Real.norm_eq_abs] using hE
    linarith [neg_abs_le (∫ x, (tailFun (m + 2) x - ψ 0 * A (m + 2)) * (a m * wavelet m x) * fTest x ∂volume)]
  have hpair : C / (2 * ((m : ℝ) + 3)) ≤ pairingTerm m := by
    have hmain := hmainlower
    have hE' := hElower
    have hlt' := hlt
    have h1p := add_le_add hmain hE'
    have heqC : C / ((m : ℝ) + 3) - C / (2 * ((m : ℝ) + 3)) = C / (2 * ((m : ℝ) + 3)) := by
      field_simp [hposm.ne']
      ring
    have hlt'' : C / ((m : ℝ) + 3) +
        -(C / (2 * ((m : ℝ) + 3))) <
          ψ 0 * A (m + 2) * a m * (∫ x, wavelet m x * fTest x ∂volume) +
            ∫ x, (tailFun (m + 2) x - ψ 0 * A (m + 2)) * (a m * wavelet m x) * fTest x ∂volume := by
      linarith
    have hpt := pairingTerm_eq m
    rw [hpt]
    have heqC' : C / ((m : ℝ) + 3) + -(C / (2 * ((m : ℝ) + 3))) = C / (2 * ((m : ℝ) + 3)) := by
      linarith [heqC]
    exact heqC'.symm.trans_le hlt''.le
  have hcomp : C / (6 * ((m : ℝ) + 1)) ≤ C / (2 * ((m : ℝ) + 3)) := by
    apply div_le_div_of_nonneg_left hCpos.le (by positivity)
    have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
    linarith
  have hcc : C / 6 / ((m : ℝ) + 1) = C / (6 * ((m : ℝ) + 1)) := by rw [div_div]
  rw [hcc]
  exact hcomp.trans hpair

/-- The finite sums of the pairing terms diverge to infinity. -/
theorem sum_pairingTerm_tendsto_atTop :
    Filter.Tendsto (fun N => ∑ m ∈ Finset.range N, pairingTerm m) Filter.atTop Filter.atTop := by
  obtain ⟨m0, c, hc, hbound⟩ := pairingTerm_eventually_lower
  have hharmonic : Filter.Tendsto (fun N => ∑ m ∈ Finset.range N, c / ((m : ℝ) + 1))
      Filter.atTop Filter.atTop := by
    have hsum_eq : (fun N => ∑ m ∈ Finset.range N, c / ((m : ℝ) + 1)) =
        (fun N => c * ∑ m ∈ Finset.range N, 1 / ((m : ℝ) + 1)) := by
      funext N
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring
    rw [hsum_eq]
    exact (Real.tendsto_sum_range_one_div_nat_succ_atTop).const_mul_atTop hc
  have hRHS : Filter.Tendsto
      (fun N => ((∑ m ∈ Finset.range m0, pairingTerm m) -
        (∑ m ∈ Finset.range m0, c / ((m : ℝ) + 1))) +
        ∑ m ∈ Finset.range N, c / ((m : ℝ) + 1))
      Filter.atTop Filter.atTop :=
    tendsto_atTop_add_const_left atTop _ hharmonic
  apply tendsto_atTop_mono' atTop _ hRHS
  filter_upwards [eventually_ge_atTop m0] with N hN
  have hsum_pair := (Finset.sum_range_add_sum_Ico pairingTerm hN).symm
  have hsum_c := (Finset.sum_range_add_sum_Ico (fun m => c / ((m : ℝ) + 1)) hN).symm
  have hbound_tail : ∑ m ∈ Finset.Ico m0 N, c / ((m : ℝ) + 1) ≤
      ∑ m ∈ Finset.Ico m0 N, pairingTerm m := by
    apply Finset.sum_le_sum
    intro m hm
    exact hbound m (Finset.mem_Ico.mp hm).1
  rw [hsum_pair, hsum_c]
  linarith

/-- A symmetric rectangular finite sum is a finite sum of the pairing terms. -/
theorem rectangular_sum_eq_sum_pairingTerm (n : ℕ) :
    (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      ∫ x, OMA.S_mo_393913.dyadicCutoff χ (j - 1) uDist x *
        OMA.S_mo_393913.dyadicCutoff φ j uDist x * fTest x ∂volume) =
      ∑ m ∈ Finset.range (n + 1), pairingTerm m := by
  have hsmall : (∑ j ∈ Finset.Icc (-(n : ℤ)) 0,
      ∫ x, OMA.S_mo_393913.dyadicCutoff χ (j - 1) uDist x *
        OMA.S_mo_393913.dyadicCutoff φ j uDist x * fTest x ∂volume) =
      ∑ m ∈ Finset.range (n + 1), pairingTerm m := by
    symm
    apply Finset.sum_nbij (fun m : ℕ => -(m : ℤ))
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Icc]
      have hmn : m ≤ n := Nat.lt_succ_iff.mp hm
      constructor
      · exact neg_le_neg (by exact_mod_cast hmn)
      · exact neg_nonpos.mpr (by positivity)
    · intro a _ b _ h
      exact_mod_cast neg_injective h
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_Icc] at hj
      have hnn : 0 ≤ -j := by linarith [hj.2]
      have hle : -j ≤ (n : ℤ) := by linarith [hj.1]
      have hmcast : ((-j).toNat : ℤ) = -j := Int.toNat_of_nonneg hnn
      refine ⟨(-j).toNat, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_range]
        have hle' : ((-j).toNat : ℤ) ≤ n := by rwa [hmcast]
        have hmn : (-j).toNat ≤ n := by exact_mod_cast hle'
        exact Nat.lt_succ_of_le hmn
      · change -(((-j).toNat : ℤ)) = j
        rw [hmcast, neg_neg]
    · intro m _
      exact (dyadicCutoff_product_integral m).symm
  have hbig : (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      ∫ x, OMA.S_mo_393913.dyadicCutoff χ (j - 1) uDist x *
        OMA.S_mo_393913.dyadicCutoff φ j uDist x * fTest x ∂volume) =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) 0,
      ∫ x, OMA.S_mo_393913.dyadicCutoff χ (j - 1) uDist x *
        OMA.S_mo_393913.dyadicCutoff φ j uDist x * fTest x ∂volume := by
    apply (Finset.sum_subset (Finset.Icc_subset_Icc_right
      (by exact_mod_cast Nat.zero_le n : (0 : ℤ) ≤ (n : ℤ))) ?_).symm
    intro j hj hjnot
    have hjgt : 0 < j := by
      by_contra hle
      apply hjnot
      rw [Finset.mem_Icc]
      rw [Finset.mem_Icc] at hj
      exact ⟨hj.1, le_of_not_gt hle⟩
    have hzero : OMA.S_mo_393913.dyadicCutoff φ j uDist = 0 :=
      dyadicCutoff_φ_uDist_pos j hjgt
    rw [hzero]
    simp
  rw [hbig, hsmall]

/-- The constructed pair is an admissible Littlewood--Paley decomposition. -/
theorem isLittlewoodPaley_χ_φ : OMA.S_mo_393913.IsLittlewoodPaley χ φ := by
  refine ⟨χ_tsupport_subset, φ_tsupport_subset, ?_, ?_, hasSum_nonneg_φ, fun ξ hξ => hasSum_scaled_φ hξ⟩
  · intro ξ η h
    exact ⟨chi0fun_congr_norm h, φ_radial h⟩
  · intro ξ
    exact ⟨⟨chi0fun_nonneg ξ, chi0fun_le_one ξ⟩, ⟨φ_nonneg ξ, φ_le_one ξ⟩⟩

end

end TaskAux


/-- The claimed convergence fails: there is a pair of real tempered distributions in the
low-frequency subspace whose paraproduct finite sums diverge on a fixed test function. -/
theorem Task.claim_fails : ¬ OMA.S_mo_393913.Claim := by
  intro hClaim
  obtain ⟨L, hL⟩ := hClaim 1 (by norm_num) TaskAux.χ TaskAux.φ TaskAux.isLittlewoodPaley_χ_φ
    TaskAux.uDist TaskAux.uDist TaskAux.uDist_real TaskAux.uDist_real
    TaskAux.inSh_uDist TaskAux.inSh_uDist TaskAux.fTest
  have hqp : Filter.Tendsto (fun n : ℕ => (-(n : ℤ), (n : ℤ))) Filter.atTop
      ((Filter.atBot : Filter ℤ) ×ˢ (Filter.atTop : Filter ℤ)) := by
    apply Filter.Tendsto.prodMk
    · exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    · exact tendsto_natCast_atTop_atTop
  have hLcomp : Filter.Tendsto
      (fun n : ℕ => ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        ∫ x, OMA.S_mo_393913.dyadicCutoff TaskAux.χ (j - 1) TaskAux.uDist x *
          OMA.S_mo_393913.dyadicCutoff TaskAux.φ j TaskAux.uDist x * TaskAux.fTest x ∂volume)
      Filter.atTop (𝓝 L) := by
    exact (hL.comp hqp).congr (fun n => rfl)
  have hS : Filter.Tendsto
      (fun n : ℕ => ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        ∫ x, OMA.S_mo_393913.dyadicCutoff TaskAux.χ (j - 1) TaskAux.uDist x *
          OMA.S_mo_393913.dyadicCutoff TaskAux.φ j TaskAux.uDist x * TaskAux.fTest x ∂volume)
      Filter.atTop Filter.atTop := by
    apply ((TaskAux.sum_pairingTerm_tendsto_atTop).comp (tendsto_add_atTop_nat 1)).congr
    intro n
    exact (TaskAux.rectangular_sum_eq_sum_pairingTerm n).symm
  exact not_tendsto_atTop_of_tendsto_nhds hLcomp hS

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393913.main) := Task.claim_fails
