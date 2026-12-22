import OMAStatements.S_mo_504412

/-! Proof sketch. Put `w(x) = exp(-(β/2)‖x‖²)`, so that `Δu - β x·∇u = w⁻¹ div(w ∇u)` and the
equation reads `div(w ∇u) = α w u`. Test it against `ψ² u` for a compactly supported cutoff
`ψ`: integrating by parts in each coordinate direction gives
`α ∫ ψ² w u² + ∫ ψ² w |∇u|² = -2 ∫ ψ w u ∇ψ·∇u ≤ ∫ ψ² w |∇u|² + ∫ w u² |∇ψ|²`,
hence `α ∫ ψ² w u² ≤ ∫ w u² |∇ψ|²`. With `ψ = χ(x/(k+1))` the right side is `O(1/k²) ∫ u²`,
and dominated convergence gives `α ∫ w u² ≤ 0`, so `u = 0`. -/

open MeasureTheory InnerProductSpace Filter Topology

namespace OMA.Sol504412

variable {n : ℕ}

/-- Gaussian weight. -/
noncomputable def wt (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-(β / 2) * ‖x‖ ^ 2)

lemma wt_pos (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) : 0 < wt β x := Real.exp_pos _

lemma wt_le_one {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin n)) : wt β x ≤ 1 := by
  unfold wt
  rw [Real.exp_le_one_iff]
  have : 0 ≤ β / 2 * ‖x‖ ^ 2 := by positivity
  nlinarith

lemma contDiff_wt (β : ℝ) : ContDiff ℝ 1 (wt (n := n) β) := by
  unfold wt
  exact (contDiff_const.mul (contDiff_norm_sq ℝ)).exp

lemma hasFDerivAt_wt (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (wt β)
      (Real.exp (-(β / 2) * ‖x‖ ^ 2) • (-(β / 2)) • (2 • innerSL ℝ x)) x :=
  ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(β / 2))).exp

lemma fderiv_f_apply (β : ℝ) (ψ u : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : Differentiable ℝ ψ) (hu : Differentiable ℝ u) (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => ψ y * ψ y * wt β y * u y) x v =
      (2 * ψ x * fderiv ℝ ψ x v * wt β x + ψ x * ψ x * (-β * ⟪x, v⟫_ℝ * wt β x)) * u x
        + ψ x * ψ x * wt β x * fderiv ℝ u x v := by
  have h := ((((hψ x).hasFDerivAt).mul (hψ x).hasFDerivAt).mul (hasFDerivAt_wt β x)).mul
    (hu x).hasFDerivAt
  have h' : HasFDerivAt (fun y => ψ y * ψ y * wt β y * u y) _ x := h
  rw [h'.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    innerSL_apply_apply, nsmul_eq_mul, Pi.mul_apply]
  unfold wt
  ring

lemma key {α β : ℝ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x, Laplacian.laplacian u x = α * u x + β * fderiv ℝ u x x)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    α * ∫ x, ψ x * ψ x * wt β x * u x ^ 2 ≤
      ∫ x, ∑ i, wt β x * u x ^ 2 * (fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin n) ℝ i)) ^ 2 := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ with hb
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ψ x * ψ x * wt β x * u x with hf_def
  set g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x => fderiv ℝ u x (b i) with hg_def
  have hw : ContDiff ℝ 1 (wt (n := n) β) := contDiff_wt β
  have hu1' : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hf : ContDiff ℝ 1 f := ((hψ.mul hψ).mul hw).mul hu1'
  have hfc : HasCompactSupport f := (hψc.mul_right.mul_right).mul_right
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hg : ∀ i, ContDiff ℝ 1 (g i) := fun i => hu1.clm_apply contDiff_const
  have hI1 : ∀ i, Integrable (fun x => fderiv ℝ f x (b i) * g i x) := by
    intro i
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (hg i).continuous
    · exact ((hfc.fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (b i)) (by simp)).mul_right
  have hI2 : ∀ i, Integrable (fun x => f x * fderiv ℝ (g i) x (b i)) := by
    intro i
    apply Continuous.integrable_of_hasCompactSupport
    · exact hf.continuous.mul (((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    · exact hfc.mul_right
  have hI3 : ∀ i, Integrable (fun x => f x * g i x) := by
    intro i
    apply Continuous.integrable_of_hasCompactSupport
    · exact hf.continuous.mul (hg i).continuous
    · exact hfc.mul_right
  have ibp : ∀ i, ∫ x, (f x * fderiv ℝ (g i) x (b i) + fderiv ℝ f x (b i) * g i x) = 0 := by
    intro i
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (hI1 i) (hI2 i)
      (hI3 i) (fun x _ => hf.differentiable one_ne_zero x)
      (fun x _ => (hg i).differentiable one_ne_zero x)
    rw [integral_add (hI2 i) (hI1 i), this]
    ring
  have hHi : Integrable
      (fun x => ∑ i, (f x * fderiv ℝ (g i) x (b i) + fderiv ℝ f x (b i) * g i x)) :=
    integrable_finsetSum _ (fun i _ => (hI2 i).add (hI1 i))
  have hH0 : ∫ x, ∑ i, (f x * fderiv ℝ (g i) x (b i) + fderiv ℝ f x (b i) * g i x) = 0 := by
    rw [integral_finsetSum (f := fun i x => f x * fderiv ℝ (g i) x (b i)
      + fderiv ℝ f x (b i) * g i x) _ (fun i _ => (hI2 i).add (hI1 i))]
    simp [ibp]
  have hJ : Integrable (fun x => ∑ i, wt β x * u x ^ 2 * (fderiv ℝ ψ x (b i)) ^ 2) := by
    refine integrable_finsetSum _ (fun i _ => ?_)
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hw.continuous.mul (hu1'.continuous.pow 2)).mul
        (((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2)
    · exact HasCompactSupport.mul_left ((hψc.fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => (L (b i)) ^ 2) (by simp))
  have hL : Integrable (fun x => α * (ψ x * ψ x * wt β x * u x ^ 2)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_const.mul (((hψ.continuous.mul hψ.continuous).mul hw.continuous).mul
        (hu1'.continuous.pow 2))
    · exact (hψc.mul_right.mul_right.mul_right).mul_left
  -- pointwise inequality
  have hpt : ∀ x, α * (ψ x * ψ x * wt β x * u x ^ 2) ≤
      (∑ i, (f x * fderiv ℝ (g i) x (b i) + fderiv ℝ f x (b i) * g i x))
        + ∑ i, wt β x * u x ^ 2 * (fderiv ℝ ψ x (b i)) ^ 2 := by
    intro x
    have hdf : ∀ i, fderiv ℝ f x (b i) =
        (2 * ψ x * fderiv ℝ ψ x (b i) * wt β x + ψ x * ψ x * (-β * ⟪x, b i⟫_ℝ * wt β x)) * u x
          + ψ x * ψ x * wt β x * fderiv ℝ u x (b i) :=
      fun i => fderiv_f_apply β ψ u (hψ.differentiable one_ne_zero)
        (hu1'.differentiable one_ne_zero) x (b i)
    have hdg : ∀ i, fderiv ℝ (g i) x (b i) = fderiv ℝ (fderiv ℝ u) x (b i) (b i) := by
      intro i
      simp only [hg_def]
      rw [fderiv_clm_apply (c := fderiv ℝ u) (u := fun _ => b i)
        (hu1.differentiable one_ne_zero x) (differentiableAt_const _)]
      simp
    have hlap : Laplacian.laplacian u x = ∑ i, fderiv ℝ (fderiv ℝ u) x (b i) (b i) := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
      simp [iteratedFDeriv_two_apply]
    have hdir : fderiv ℝ u x x = ∑ i, ⟪x, b i⟫_ℝ * fderiv ℝ u x (b i) := by
      calc fderiv ℝ u x x = fderiv ℝ u x (∑ i, ⟪b i, x⟫_ℝ • b i) := by rw [b.sum_repr' x]
        _ = ∑ i, ⟪x, b i⟫_ℝ * fderiv ℝ u x (b i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [map_smul, smul_eq_mul, real_inner_comm]
    have hS := hpde x
    rw [hlap, hdir] at hS
    have hW : 0 < wt β x := wt_pos β x
    have hY : 0 ≤ ∑ i, wt β x * (ψ x * fderiv ℝ u x (b i) + u x * fderiv ℝ ψ x (b i)) ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg hW.le (sq_nonneg _))
    have e1 : (∑ i, (f x * fderiv ℝ (g i) x (b i) + fderiv ℝ f x (b i) * g i x))
          + ∑ i, wt β x * u x ^ 2 * (fderiv ℝ ψ x (b i)) ^ 2 =
        ψ x * ψ x * wt β x * u x * (∑ i, fderiv ℝ (fderiv ℝ u) x (b i) (b i))
          - β * ψ x * ψ x * wt β x * u x * (∑ i, ⟪x, b i⟫_ℝ * fderiv ℝ u x (b i))
          + ∑ i, wt β x * (ψ x * fderiv ℝ u x (b i) + u x * fderiv ℝ ψ x (b i)) ^ 2 := by
      simp only [hdf, hdg]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [hf_def, hg_def]
      ring
    rw [e1, hS]
    nlinarith
  calc α * ∫ x, ψ x * ψ x * wt β x * u x ^ 2
      = ∫ x, α * (ψ x * ψ x * wt β x * u x ^ 2) := (integral_const_mul _ _).symm
    _ ≤ ∫ x, ((∑ i, (f x * fderiv ℝ (g i) x (b i) + fderiv ℝ f x (b i) * g i x))
          + ∑ i, wt β x * u x ^ 2 * (fderiv ℝ ψ x (b i)) ^ 2) :=
        integral_mono hL (hHi.add hJ) hpt
    _ = ∫ x, ∑ i, wt β x * u x ^ 2 * (fderiv ℝ ψ x (b i)) ^ 2 := by
        rw [integral_add hHi hJ, hH0, zero_add]

theorem main' (n : ℕ) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : ContDiff ℝ 2 u) (hL2 : MemLp u 2)
    (hpde : ∀ x, -(Laplacian.laplacian u x) + α * u x + β * fderiv ℝ u x x = 0) :
    u = 0 := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ with hb
  have hpde' : ∀ x, Laplacian.laplacian u x = α * u x + β * fderiv ℝ u x x :=
    fun x => by linarith [hpde x]
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hk : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  set ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x => χ ((1 / ((k : ℝ) + 1)) • x) with hψ_def
  have hψ : ∀ k, ContDiff ℝ 1 (ψ k) := fun k => (χ.contDiff (n := 1)).comp (contDiff_const_smul _)
  have hψc : ∀ k, HasCompactSupport (ψ k) := fun k => χ.hasCompactSupport.comp_smul (hk k).ne'
  have hdψ : ∀ k x v, fderiv ℝ (ψ k) x v =
      (1 / ((k : ℝ) + 1)) * fderiv ℝ χ ((1 / ((k : ℝ) + 1)) • x) v := by
    intro k x v
    have h := ((χ.contDiff (n := 1)).differentiable one_ne_zero
      ((1 / ((k : ℝ) + 1)) • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (1 / ((k : ℝ) + 1)))
    have h' : HasFDerivAt (ψ k) _ x := h
    rw [h'.fderiv]
    simp
  have hbound : ∀ k x i, (fderiv ℝ (ψ k) x (b i)) ^ 2 ≤ (C * (1 / ((k : ℝ) + 1))) ^ 2 := by
    intro k x i
    rw [hdψ]
    have h1 : |fderiv ℝ χ ((1 / ((k : ℝ) + 1)) • x) (b i)| ≤ C := by
      have := (fderiv ℝ χ ((1 / ((k : ℝ) + 1)) • x)).le_opNorm (b i)
      rw [b.orthonormal.1 i, mul_one, Real.norm_eq_abs] at this
      exact this.trans (hC _)
    have h2 := abs_le.mp h1
    have h4 : (fderiv ℝ χ ((1 / ((k : ℝ) + 1)) • x) (b i)) ^ 2 ≤ C ^ 2 := sq_le_sq' h2.1 h2.2
    calc ((1 / ((k : ℝ) + 1)) * fderiv ℝ χ ((1 / ((k : ℝ) + 1)) • x) (b i)) ^ 2
        = (1 / ((k : ℝ) + 1)) ^ 2 * (fderiv ℝ χ ((1 / ((k : ℝ) + 1)) • x) (b i)) ^ 2 := by ring
      _ ≤ (1 / ((k : ℝ) + 1)) ^ 2 * C ^ 2 := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = (C * (1 / ((k : ℝ) + 1))) ^ 2 := by ring
  have hu2 : Integrable (fun x => u x ^ 2) := hL2.integrable_sq
  have hucont : Continuous u := hu.continuous
  have hwcont : Continuous (wt (n := n) β) := (contDiff_wt β).continuous
  have hwu : Integrable (fun x => wt β x * u x ^ 2) := by
    refine hu2.mono' ((hwcont.mul (hucont.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt_pos β x).le (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (wt_le_one hβ.le x)
  have hstep : ∀ k : ℕ, α * ∫ x, ψ k x * ψ k x * wt β x * u x ^ 2 ≤
      (n : ℝ) * (C * (1 / ((k : ℝ) + 1))) ^ 2 * ∫ x, u x ^ 2 := by
    intro k
    refine (key u hu hpde' (ψ k) (hψ k) (hψc k)).trans ?_
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall fun x => Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (wt_pos β x).le (sq_nonneg _)) (sq_nonneg _)
    · exact hu2.const_mul _
    · refine Eventually.of_forall fun x => ?_
      calc ∑ i, wt β x * u x ^ 2 * (fderiv ℝ (ψ k) x (b i)) ^ 2
          ≤ ∑ _i : Fin n, u x ^ 2 * (C * (1 / ((k : ℝ) + 1))) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h5 := hbound k x i
            have hw1 := wt_le_one hβ.le x
            have hw0 := (wt_pos β x).le
            calc wt β x * u x ^ 2 * (fderiv ℝ (ψ k) x (b i)) ^ 2
                ≤ 1 * u x ^ 2 * (fderiv ℝ (ψ k) x (b i)) ^ 2 := by gcongr
              _ ≤ u x ^ 2 * (C * (1 / ((k : ℝ) + 1))) ^ 2 := by rw [one_mul]; gcongr
        _ = (n : ℝ) * (C * (1 / ((k : ℝ) + 1))) ^ 2 * u x ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  have hlim : Tendsto (fun k : ℕ => ∫ x, ψ k x * ψ k x * wt β x * u x ^ 2) atTop
      (𝓝 (∫ x, wt β x * u x ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => wt β x * u x ^ 2)
      (fun k => ?_) hwu (fun k => ?_) ?_
    · exact ((((hψ k).continuous.mul (hψ k).continuous).mul hwcont).mul
        (hucont.pow 2)).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      have h0 : 0 ≤ ψ k x := χ.nonneg
      have h1 : ψ k x ≤ 1 := χ.le_one
      have hw0 := (wt_pos β x).le
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg h0 h0) hw0) (sq_nonneg _))]
      calc ψ k x * ψ k x * wt β x * u x ^ 2 ≤ 1 * 1 * wt β x * u x ^ 2 := by gcongr
        _ = wt β x * u x ^ 2 := by ring
    · refine Eventually.of_forall fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      filter_upwards [eventually_ge_atTop N] with k hk'
      have h1 : ψ k x = 1 := by
        show χ ((1 / ((k : ℝ) + 1)) • x) = 1
        apply χ.one_of_mem_closedBall
        rw [mem_closedBall_zero_iff]
        show ‖(1 / ((k : ℝ) + 1)) • x‖ ≤ 1
        have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk'
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hk k), one_div,
          inv_mul_le_iff₀ (by positivity)]
        linarith
      simp [h1]
  have hlim2 : Tendsto (fun k : ℕ => (n : ℝ) * (C * (1 / ((k : ℝ) + 1))) ^ 2 * ∫ x, u x ^ 2)
      atTop (𝓝 0) := by
    have := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).pow 2).const_mul
      (n : ℝ) |>.mul_const (∫ x, u x ^ 2)
    simpa using this
  have hle : α * ∫ x, wt β x * u x ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto' (hlim.const_mul α) hlim2 hstep
  have hnn : 0 ≤ ∫ x, wt β x * u x ^ 2 :=
    integral_nonneg fun x => mul_nonneg (wt_pos β x).le (sq_nonneg _)
  have hz : ∫ x, wt β x * u x ^ 2 = 0 := by
    refine le_antisymm ?_ hnn
    by_contra hcon
    have := mul_pos hα (not_le.mp hcon)
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (wt_pos β x).le (sq_nonneg (u x))) hwu).1 hz
  have hcont : Continuous (fun x => wt β x * u x ^ 2) := hwcont.mul (hucont.pow 2)
  have heq := (Continuous.ae_eq_iff_eq volume hcont continuous_zero).1 hae
  funext x
  have h1 := congr_fun heq x
  simp only [Pi.zero_apply] at h1
  have hw := wt_pos β x
  have h2 : u x ^ 2 = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · exact h
  simpa using h2

end OMA.Sol504412

theorem OMA.solution : type_of% @OMA.S_mo_504412.main := OMA.Sol504412.main'
