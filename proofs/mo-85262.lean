import OMAStatements.S_mo_85262

/-!
# MathOverflow 85262: proof, and what it shows beyond `main`

`OMA.solution` proves `main`; the answer is **yes**. `main` is the bare question. The theorem
`solution_conformal` below proves more, for **one** sequence `f n`, **one** limit `g` and **one** real
`p` with `0 < p < 1`. The deduction is `solution_conformal` → `solution_embedded` → `solution_aux` →
`OMA.solution`, so everything listed here holds for the sequence that proves `main`.

## Exact extra conclusions of `solution_conformal`

1. *Surfaces.* Every `f n` is `C^∞` up to the boundary (`SmoothOnDisc`), is a conformal immersion at
   every point of the closed disc (`ConformalImmersedAt`), and has mean curvature `1` there.
2. *Limit.* `g` is `C^∞` up to the boundary. At every point of the closed disc except `p` and `-p` it
   is a conformal immersion of mean curvature `1`.
3. *Conformal branch points.* At `q = p` and `q = -p` (`IsConformalBranchPoint g q 3`):
   `g z = g q + L ((z - q) ^ 3) + o(|z - q| ^ 3)`, and the differentials agree up to `o(|z - q| ^ 2)`,
   with `L` a conformal linear map. The coordinate is `z - q`, not some unspecified one. The leading
   map `z ↦ L ((z - q) ^ 3)` is therefore a conformal immersion off `q` (`leading_conformal`).
4. *Convergence.* `f n → g` in `C²` on the closed disc (`TendstoC2`), and in `C²_loc` on the open disc
   (`TendstoC2Loc`: uniformly on compact subsets, with ordinary derivatives).
5. *Curvature.* For every `f n` and for `g`: `∫ κ dσ < 4π` for the curvature in three-space, and
   `∫ κ_g dσ < 4π` and `∫ |κ_g| dσ < 4π` for the geodesic curvature in the surface.
6. *Boundary.* Every `f n` and `g` are injective on the unit circle.

Not claimed: that the surfaces themselves are embedded, or that `4π` is optimal.

## Conventions

* *Branched immersion.* `main` allows any injective linear `L` and any `C¹` coordinate. If one asks
  for conformal branch behaviour instead, 1-3 give it; `IsConformalBranchPoint.isBranchPoint` shows
  that this is the stronger condition.
* *`C²` or `C²_loc`.* `main` uses `C²` on the closed disc. This implies `C²_loc` on the open disc
  (`tendstoC2_loc`), so the same construction answers the question for both. The author is reported to
  distinguish the two in the earlier question https://mathoverflow.net/questions/81325/degenerating-surface
  (link supplied with the task, page not consulted).
* *Extrinsic or intrinsic curvature.* `main` uses the curvature in three-space, as the asker explains
  in a comment. Since `|κ_g| ≤ κ` pointwise (`geodesic_le`), the bound for the geodesic curvature
  follows (`geodesic_total_le`), signed or absolute.
* *Embedded boundary.* Not a condition in `main`; it holds by 6.

## Helper lemmas for these points

* conformality: `ConformalImmersedAt.immersed`, `conformalImmersedAt_iff` (`E = G > 0`, `F = 0`),
  `om_conformal`, `Prim.conformal`, `branch_at_conformal`, `leading_conformal`,
  `IsConformalBranchPoint.isBranchPoint`;
* convergence: `tendstoC2_loc`;
* geodesic curvature: `cross_triple`, `unitNormal_le`, `geodesic_le`, `geodesic_total_le`;
* the curvature integrals are genuine, with continuous integrands: `cross_continuous`,
  `boundary_regular`, `curvature_continuous`, `geodesic_continuous`;
* injectivity on the circle: `W_inj`, `sph_inj` for `g`, and `embedded_stable` for `f n`;
* checks of the definitions: `geodesic_flat` (`κ_g = 1` for the flat disc),
  `IsBranchPoint.not_immersed`, `IsBranchPoint.isolated`, `power_branch`, `power_curvature`.
-/

open Filter Topology Asymptotics MeasureTheory
open scoped BoundedContinuousFunction ContDiff
open OMA.S_mo_85262

namespace OMA.Proof85262

abbrev Cb := ℂ →ᵇ ℂ

/-- the pointwise nonlinearity -/
noncomputable def q (u v : ℂ) : ℂ :=
  (1 / 2 : ℝ) • (u * (starRingEnd ℂ) u + v * (starRingEnd ℂ) v)

/-- twice the Cauchy-Riemann operator -/
noncomputable def dbar (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ u z 1 + Complex.I * fderiv ℝ u z Complex.I

def IsFam (ρ : ℝ) (φ : ℂ × ℂ → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∀ a z : ℂ, ρ < ‖z + a‖ → φ (a, z) = 0

lemma IsFam.fderiv_zero {ρ : ℝ} {φ : ℂ × ℂ → ℂ} (h : IsFam ρ φ) {a z : ℂ} (hz : ρ < ‖z + a‖) :
    fderiv ℝ φ (a, z) = 0 := by
  have : φ =ᶠ[𝓝 (a, z)] fun _ => 0 := by
    have hc : Continuous fun p : ℂ × ℂ => ‖p.2 + p.1‖ := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hz)] with p hp
    exact h.2 p.1 p.2 hp
  rw [this.fderiv_eq]; simp

lemma IsFam.exists_bound {ρ : ℝ} {φ : ℂ × ℂ → ℂ} (h : IsFam ρ φ) (a : ℂ) :
    ∃ C, ∀ z, ‖φ (a, z)‖ ≤ C := by
  have hc : Continuous fun z => φ (a, z) := h.1.continuous.comp (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (-a) ρ).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, fun z => ?_⟩
  by_cases hz : z ∈ Metric.closedBall (-a) ρ
  · exact (hC z hz).trans (le_max_left _ _)
  · have : ρ < ‖z + a‖ := by simpa [dist_eq_norm] using hz
    rw [h.2 a z this]; simp

noncomputable def IsFam.toA {ρ : ℝ} {φ : ℂ × ℂ → ℂ} (h : IsFam ρ φ) (a : ℂ) : Cb :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => φ (a, z))
    (h.1.continuous.comp (by fun_prop)) (h.exists_bound a).choose (h.exists_bound a).choose_spec

@[simp] lemma IsFam.toA_apply {ρ : ℝ} {φ : ℂ × ℂ → ℂ} (h : IsFam ρ φ) (a z : ℂ) :
    h.toA a z = φ (a, z) := rfl

lemma IsFam.deriv {ρ : ℝ} {φ : ℂ × ℂ → ℂ} (h : IsFam ρ φ) (v : ℂ) :
    IsFam ρ (fun p => fderiv ℝ φ p (v, 0)) := by
  refine ⟨?_, fun a z hz => ?_⟩
  · exact (h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · simp [h.fderiv_zero hz]

lemma IsFam.hasFDerivAt {ρ : ℝ} {φ : ℂ × ℂ → ℂ} (h : IsFam ρ φ) (a : ℂ) :
    HasFDerivAt h.toA (Complex.reCLM.smulRight ((h.deriv 1).toA a)
      + Complex.imCLM.smulRight ((h.deriv Complex.I).toA a)) a := by
  rw [hasFDerivAt_iff_isLittleO]
  rw [isLittleO_iff]
  intro c hc
  have hK : IsCompact (Metric.closedBall a 1 ×ˢ Metric.closedBall (-a) (ρ + 1)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcont : Continuous (fderiv ℝ φ) := h.1.continuous_fderiv (by simp)
  have huc := hK.uniformContinuousOn_of_continuous hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, H⟩ := huc c hc
  filter_upwards [Metric.ball_mem_nhds a (lt_min hδ one_pos)] with b hb
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro z
  have hb1 : dist b a < 1 := lt_of_lt_of_le hb (min_le_right _ _)
  have e1 : (h.toA b - h.toA a - (Complex.reCLM.smulRight ((h.deriv 1).toA a)
      + Complex.imCLM.smulRight ((h.deriv Complex.I).toA a)) (b - a)) z
      = φ (b, z) - φ (a, z) - (fderiv ℝ φ (a, z)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ) (b - a) := by
    have : ((b - a, 0) : ℂ × ℂ) = (b - a).re • ((1 : ℂ), (0 : ℂ)) + (b - a).im • (Complex.I, (0 : ℂ)) := by
      refine Prod.ext ?_ ?_
      · apply Complex.ext <;> simp
      · simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    rw [this, map_add, map_smul, map_smul]
    simp
  rw [e1]
  by_cases hz : z ∈ Metric.closedBall (-a) (ρ + 1)
  · refine (convex_ball a (min δ 1)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun b => φ (b, z))
      (f' := fun b => (fderiv ℝ φ (b, z)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) ?_ ?_
      (Metric.mem_ball_self (lt_min hδ one_pos)) hb
    · intro x _
      have h1 : HasFDerivAt φ (fderiv ℝ φ (x, z)) (x, z) :=
        (h.1.differentiable (by simp) _).hasFDerivAt
      have h2 : HasFDerivAt (fun b : ℂ => (b, z)) (ContinuousLinearMap.inl ℝ ℂ ℂ) x :=
        hasFDerivAt_prodMk_left x z
      exact (h1.comp x h2).hasFDerivWithinAt
    · intro x hx
      have hx1 : dist x a < min δ 1 := hx
      have := H (x, z) ⟨(hx1.le.trans (min_le_right _ _)), hz⟩ (a, z)
        ⟨Metric.mem_closedBall_self zero_le_one, hz⟩
        (by rw [Prod.dist_eq]; exact max_lt (hx1.trans_le (min_le_left _ _)) (by simpa using hδ))
      rw [← ContinuousLinearMap.sub_comp]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h3 := ContinuousLinearMap.norm_inl_le_one ℝ ℂ ℂ
      rw [dist_eq_norm] at this
      nlinarith [norm_nonneg (fderiv ℝ φ (x, z) - fderiv ℝ φ (a, z)),
        norm_nonneg (ContinuousLinearMap.inl ℝ ℂ ℂ)]
  · have hz' : ρ + 1 < ‖z + a‖ := by simpa [dist_eq_norm] using hz
    have hzb : ρ < ‖z + b‖ := by
      have : ‖z + a‖ ≤ ‖z + b‖ + ‖b - a‖ := by
        have := norm_sub_le (z + b) (b - a)
        rwa [show z + b - (b - a) = z + a by ring] at this
      rw [dist_eq_norm] at hb1; linarith
    rw [h.2 b z hzb, h.2 a z (by linarith), h.fderiv_zero (by linarith)]
    simp; positivity

lemma IsFam.contDiff_nat (n : ℕ) : ∀ {ρ : ℝ} {φ : ℂ × ℂ → ℂ} (h : IsFam ρ φ),
    ContDiff ℝ n h.toA := by
  induction n with
  | zero =>
    intro ρ φ h
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun a => (h.hasFDerivAt a).continuousAt)
  | succ n ih =>
    intro ρ φ h
    have : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [this, contDiff_succ_iff_hasFDerivAt]
    exact ⟨_, (contDiff_const.smulRight (ih (h.deriv 1))).add
      (contDiff_const.smulRight (ih (h.deriv Complex.I))), h.hasFDerivAt⟩

lemma IsFam.contDiff {ρ : ℝ} {φ : ℂ × ℂ → ℂ} (h : IsFam ρ φ) : ContDiff ℝ ∞ h.toA :=
  contDiff_infty.2 fun n => IsFam.contDiff_nat n h

noncomputable def wker (t : ℝ) (ζ : ℂ) : ℝ :=
  Real.pi⁻¹ * (‖ζ‖ ^ (-1 : ℝ) * Real.exp (-(t / 2) * ‖ζ‖ ^ (2 : ℝ)))

lemma wker_integral {t : ℝ} (ht : 0 < t) :
    ∫ ζ, wker t ζ = (t / 2) ^ (-(1 / 2) : ℝ) * Real.Gamma (1 / 2) := by
  unfold wker
  rw [integral_const_mul, Complex.integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num)
    (by positivity)]
  have := Real.pi_pos.ne'
  norm_num
  field_simp

lemma wker_integrable {t : ℝ} (ht : 0 < t) : Integrable (wker t) := by
  by_contra h
  have h1 := wker_integral ht
  rw [integral_undef h] at h1
  have : 0 < (t / 2) ^ (-(1 / 2) : ℝ) * Real.Gamma (1 / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by norm_num))
  linarith

noncomputable def ker (t : ℝ) (z ζ : ℂ) : ℂ :=
  (Real.exp (-(t / 2) * ‖ζ‖ ^ 2) : ℂ) *
    Complex.exp (((t * ((starRingEnd ℂ) z * ζ).im : ℝ) : ℂ) * Complex.I) / (Real.pi * ζ)

lemma norm_ker (t : ℝ) (z ζ : ℂ) : ‖ker t z ζ‖ = wker t ζ := by
  unfold ker wker
  rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg Real.pi_pos.le,
    Real.rpow_neg_one, Real.rpow_two]
  field_simp

lemma ker_meas (t : ℝ) (z : ℂ) : Measurable (ker t z) := by
  unfold ker
  refine Measurable.div (Continuous.measurable ?_) (by fun_prop)
  have : Continuous fun ζ : ℂ => ((starRingEnd ℂ) z * ζ).im := by fun_prop
  fun_prop

lemma ker_cont (t : ℝ) (ζ : ℂ) : Continuous fun z => ker t z ζ := by
  unfold ker
  have : Continuous fun z : ℂ => ((starRingEnd ℂ) z * ζ).im := by fun_prop
  fun_prop

noncomputable def Tf (t : ℝ) (γ : Cb) (z : ℂ) : ℂ := ∫ ζ, ker t z ζ * γ (z - ζ)

lemma T_bound (t : ℝ) (γ : Cb) (z ζ : ℂ) : ‖ker t z ζ * γ (z - ζ)‖ ≤ wker t ζ * ‖γ‖ := by
  rw [norm_mul, norm_ker]
  exact mul_le_mul_of_nonneg_left (γ.norm_coe_le_norm _) (norm_ker t z ζ ▸ norm_nonneg _)

lemma T_meas (t : ℝ) (γ : Cb) (z : ℂ) :
    AEStronglyMeasurable (fun ζ => ker t z ζ * γ (z - ζ)) volume :=
  ((ker_meas t z).mul (γ.continuous.comp (by fun_prop : Continuous fun ζ => z - ζ)).measurable
    ).aestronglyMeasurable

lemma T_integrable {t : ℝ} (ht : 0 < t) (γ : Cb) (z : ℂ) :
    Integrable fun ζ => ker t z ζ * γ (z - ζ) :=
  ((wker_integrable ht).mul_const ‖γ‖).mono' (T_meas t γ z) (ae_of_all _ (T_bound t γ z))

lemma T_cont {t : ℝ} (ht : 0 < t) (γ : Cb) : Continuous (Tf t γ) :=
  continuous_of_dominated (T_meas t γ) (fun z => ae_of_all _ (T_bound t γ z))
    ((wker_integrable ht).mul_const ‖γ‖)
    (ae_of_all _ fun ζ => (ker_cont t ζ).mul (γ.continuous.comp (by fun_prop)))

lemma T_norm (t : ℝ) (ht : 0 < t) (γ : Cb) (z : ℂ) : ‖Tf t γ z‖ ≤ (∫ ζ, wker t ζ) * ‖γ‖ := by
  unfold Tf
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le ((wker_integrable ht).mul_const ‖γ‖)
    (ae_of_all _ (T_bound t γ z))

noncomputable def T (t : ℝ) (ht : 0 < t) : Cb →L[ℝ] Cb :=
  LinearMap.mkContinuous
    { toFun := fun γ => BoundedContinuousFunction.ofNormedAddCommGroup (Tf t γ) (T_cont ht γ) _
        (T_norm t ht γ)
      map_add' := fun γ γ' => by
        ext z
        simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, Tf,
          BoundedContinuousFunction.coe_add, Pi.add_apply, mul_add]
        exact integral_add (T_integrable ht γ z) (T_integrable ht γ' z)
      map_smul' := fun c γ => by
        ext z
        simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, Tf,
          BoundedContinuousFunction.coe_smul, RingHom.id_apply, mul_smul_comm]
        exact integral_smul c _ }
    (∫ ζ, wker t ζ) (fun γ => by
      rw [BoundedContinuousFunction.norm_le (mul_nonneg (integral_nonneg fun ζ =>
        norm_ker t 0 ζ ▸ norm_nonneg _) (norm_nonneg _))]
      exact T_norm t ht γ)

lemma T_apply (t : ℝ) (ht : 0 < t) (γ : Cb) (z : ℂ) :
    T t ht γ z = ∫ ζ, ker t z ζ * γ (z - ζ) := rfl

lemma T_small (η : ℝ) (hη : 0 < η) : ∃ (t : ℝ) (ht : 0 < t), ‖T t ht‖ ≤ η := by
  have h1 : Tendsto (fun t : ℝ => (t / 2) ^ (-(1 / 2) : ℝ) * Real.Gamma (1 / 2)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    simpa using this.mul_const (Real.Gamma (1 / 2))
  obtain ⟨t, h2, ht⟩ := ((h1.eventually (gt_mem_nhds hη)).and (eventually_gt_atTop 0)).exists
  refine ⟨t, ht, ?_⟩
  refine (LinearMap.mkContinuous_norm_le _ (integral_nonneg fun ζ =>
        norm_ker t 0 ζ ▸ norm_nonneg _) _).trans ?_
  rw [wker_integral ht]; exact h2.le

/-- magnetic phase -/
noncomputable def ph (t : ℝ) (a z : ℂ) : ℂ :=
  Complex.exp (((-t * ((starRingEnd ℂ) a * z).im : ℝ) : ℂ) * Complex.I)

lemma norm_ph (t : ℝ) (a z : ℂ) : ‖ph t a z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma ker_ph (t : ℝ) (a z ζ : ℂ) : ker t z ζ * ph t a (z - ζ) = ph t a z * ker t (z + a) ζ := by
  unfold ker ph
  rw [div_mul_eq_mul_div, mul_assoc, ← Complex.exp_add, mul_div_assoc', mul_left_comm (Complex.exp _),
    ← Complex.exp_add]
  congr 3
  rw [← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
  congr 2
  simp; ring

lemma T_cov (t : ℝ) (ht : 0 < t) (a : ℂ) (γ γ' : Cb) (h : ∀ z, γ' z = ph t a z * γ (z + a))
    (z : ℂ) : T t ht γ' z = ph t a z * T t ht γ (z + a) := by
  rw [T_apply, T_apply, ← integral_const_mul]
  congr 1; ext ζ
  rw [h, ← mul_assoc, ker_ph, mul_assoc]
  congr 3; ring

noncomputable def Wt (t : ℝ) (z : ℂ) : ℝ := Real.exp (-(t / 2) * ‖z‖ ^ 2)

lemma ker_Wt (t : ℝ) (z ζ : ℂ) : ker t z ζ * (Wt t (z - ζ) : ℂ) =
    Wt t z * (Complex.exp (t * ((starRingEnd ℂ) z * ζ - ζ * (starRingEnd ℂ) ζ)) / (Real.pi * ζ)) := by
  unfold ker Wt
  rw [div_mul_eq_mul_div, mul_div_assoc']
  congr 1
  rw [Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  apply Complex.ext <;> simp [Complex.normSq_apply] <;> first | (ring; done) | (left; ring)

/-- magnetic translation -/
noncomputable def U (t : ℝ) (a : ℂ) (γ : Cb) : Cb :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => ph t a z * γ (z + a))
    (by
      have : Continuous fun z : ℂ => ((starRingEnd ℂ) a * z).im := by fun_prop
      unfold ph; fun_prop) ‖γ‖
    (fun z => by rw [norm_mul, norm_ph, one_mul]; exact γ.norm_coe_le_norm _)

@[simp] lemma U_apply (t : ℝ) (a : ℂ) (γ : Cb) (z : ℂ) : U t a γ z = ph t a z * γ (z + a) := rfl

lemma ph_zero_right (t : ℝ) (a : ℂ) : ph t a 0 = 1 := by simp [ph]
lemma ph_zero_left (t : ℝ) (z : ℂ) : ph t 0 z = 1 := by simp [ph]

lemma U_norm (t : ℝ) (a : ℂ) (γ : Cb) : ‖U t a γ‖ ≤ ‖γ‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
  intro z; rw [U_apply, norm_mul, norm_ph, one_mul]; exact γ.norm_coe_le_norm _

lemma U_sub (t : ℝ) (a : ℂ) (γ γ' : Cb) : U t a (γ - γ') = U t a γ - U t a γ' := by
  ext z; simp [mul_sub]

lemma U_T (t : ℝ) (ht : 0 < t) (a : ℂ) (γ : Cb) : U t a (T t ht γ) = T t ht (U t a γ) := by
  ext z; rw [T_cov t ht a γ (U t a γ) (fun z => rfl)]; rfl

lemma ph_contDiff (t : ℝ) : ContDiff ℝ ∞ (fun p : ℂ × ℂ => ph t p.1 p.2) := by
  unfold ph
  have h1 : ContDiff ℝ ∞ (fun p : ℂ × ℂ => ((starRingEnd ℂ) p.1 * p.2).im) :=
    Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp contDiff_fst).mul contDiff_snd)
  exact Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h1)).mul contDiff_const)

lemma U_cont (t : ℝ) (κ : Cb) (ρ : ℝ) (hκ : ∀ z, ρ < ‖z‖ → κ z = 0) :
    Continuous fun a => U t a κ := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [Metric.continuousAt_iff]
  intro c hc
  have hK : IsCompact (Metric.closedBall a 1 ×ˢ Metric.closedBall (-a) (ρ + 1)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcont : Continuous (fun p : ℂ × ℂ => ph t p.1 p.2 * κ (p.2 + p.1)) :=
    (ph_contDiff t).continuous.mul (κ.continuous.comp (by fun_prop))
  have huc := hK.uniformContinuousOn_of_continuous hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, H⟩ := huc (c / 2) (by positivity)
  refine ⟨min δ 1, lt_min hδ one_pos, fun {b} hb => ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hc)
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro z
  have hb1 : dist b a < 1 := lt_of_lt_of_le hb (min_le_right _ _)
  by_cases hz : z ∈ Metric.closedBall (-a) (ρ + 1)
  · exact (H (b, z) ⟨hb1.le, hz⟩ (a, z) ⟨Metric.mem_closedBall_self zero_le_one, hz⟩
      (by rw [Prod.dist_eq]; exact max_lt (hb.trans_le (min_le_left _ _)) (by simpa using hδ))).le
  · have hz' : ρ + 1 < ‖z + a‖ := by simpa [dist_eq_norm] using hz
    have hzb : ρ < ‖z + b‖ := by
      have : ‖z + a‖ ≤ ‖z + b‖ + ‖b - a‖ := by
        have := norm_sub_le (z + b) (b - a)
        rwa [show z + b - (b - a) = z + a by ring] at this
      rw [dist_eq_norm] at hb1; linarith
    rw [U_apply, U_apply, hκ _ hzb, hκ (z + a) (by linarith)]
    simp; positivity

/-- cut-off smooth functions -/
def Cut (ρ : ℝ) (F : ℂ → ℂ) : Prop := ContDiff ℝ ∞ F ∧ ∀ z, ρ < ‖z‖ → F z = 0

lemma Cut.fam {ρ : ℝ} {F : ℂ → ℂ} (h : Cut ρ F) (t : ℝ) :
    IsFam ρ (fun p => ph t p.1 p.2 * F (p.2 + p.1)) :=
  ⟨(ph_contDiff t).mul (h.1.comp (contDiff_snd.add contDiff_fst)),
    fun a z hz => by simp [h.2 _ hz]⟩

lemma Cut.fam2 {ρ : ℝ} {F : ℂ → ℂ} (h : Cut ρ F) (t : ℝ) :
    IsFam ρ (fun p => ph t p.1 p.2 * ph t p.1 p.2 * F (p.2 + p.1)) :=
  ⟨((ph_contDiff t).mul (ph_contDiff t)).mul (h.1.comp (contDiff_snd.add contDiff_fst)),
    fun a z hz => by simp [h.2 _ hz]⟩

lemma Wt_contDiff (t : ℝ) : ContDiff ℝ ∞ (fun z => (Wt t z : ℂ)) := by
  unfold Wt
  exact Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))

lemma Wt_ne (t : ℝ) (z : ℂ) : (Wt t z : ℂ) ≠ 0 := by
  unfold Wt; exact_mod_cast (Real.exp_pos _).ne'

lemma Cut.mulW {ρ : ℝ} {F : ℂ → ℂ} (h : Cut ρ F) (t : ℝ) : Cut ρ (fun z => Wt t z * F z) :=
  ⟨(Wt_contDiff t).mul h.1, fun z hz => by simp [h.2 z hz]⟩

lemma Cut.divW {ρ : ℝ} {F : ℂ → ℂ} (h : Cut ρ F) (t : ℝ) :
    Cut ρ (fun z => F z * ((Wt t z : ℂ)⁻¹ * (Wt t z : ℂ)⁻¹)) :=
  ⟨h.1.mul (((Wt_contDiff t).inv (Wt_ne t)).mul ((Wt_contDiff t).inv (Wt_ne t))),
    fun z hz => by simp [h.2 z hz]⟩

noncomputable def Q (σ : Cb × Cb) : Cb := (1 / 2 : ℝ) • (σ.1 * star σ.1 + σ.2 * star σ.2)
noncomputable def N1 (σ : Cb × Cb) : Cb := Q σ * star σ.2
noncomputable def N2 (σ : Cb × Cb) : Cb := -(Q σ * star σ.1)


lemma N1_apply (σ : Cb × Cb) (z : ℂ) :
    N1 σ z = q (σ.1 z) (σ.2 z) * (starRingEnd ℂ) (σ.2 z) := rfl
lemma N2_apply (σ : Cb × Cb) (z : ℂ) :
    N2 σ z = -(q (σ.1 z) (σ.2 z) * (starRingEnd ℂ) (σ.1 z)) := rfl

lemma star_cd : ContDiff ℝ ∞ (fun σ : Cb => star σ) := (starL' ℝ : Cb ≃L[ℝ] Cb).contDiff

lemma Q_cd : ContDiff ℝ ∞ Q :=
  ContDiff.const_smul (1 / 2 : ℝ) ((contDiff_fst.mul (star_cd.comp contDiff_fst)).add
    (contDiff_snd.mul (star_cd.comp contDiff_snd)))
lemma N1_cd : ContDiff ℝ ∞ N1 := Q_cd.mul (star_cd.comp contDiff_snd)
lemma N2_cd : ContDiff ℝ ∞ N2 := (Q_cd.mul (star_cd.comp contDiff_fst)).neg

lemma nlip {u v w u0 v0 w0 : ℂ} {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (h1 : ‖u0‖ ≤ m) (h2 : ‖v0‖ ≤ m) (h3 : ‖w0‖ ≤ m)
    (d1 : ‖u - u0‖ ≤ d) (d2 : ‖v - v0‖ ≤ d) (d3 : ‖w - w0‖ ≤ d) :
    ‖q u v * (starRingEnd ℂ) w - q u0 v0 * (starRingEnd ℂ) w0‖ ≤ 6 * (m ^ 2 + d ^ 2) * d := by
  have hu : ‖u‖ ≤ m + d := by linarith [norm_le_norm_add_norm_sub' u u0]
  have hv : ‖v‖ ≤ m + d := by linarith [norm_le_norm_add_norm_sub' v v0]
  have hw : ‖w‖ ≤ m + d := by linarith [norm_le_norm_add_norm_sub' w w0]
  have e : q u v * (starRingEnd ℂ) w - q u0 v0 * (starRingEnd ℂ) w0 =
      (1 / 2 : ℝ) • ((u * (starRingEnd ℂ) (u - u0) + (u - u0) * (starRingEnd ℂ) u0
        + v * (starRingEnd ℂ) (v - v0) + (v - v0) * (starRingEnd ℂ) v0) * (starRingEnd ℂ) w
        + (u0 * (starRingEnd ℂ) u0 + v0 * (starRingEnd ℂ) v0) * (starRingEnd ℂ) (w - w0)) := by
    unfold q; simp only [Complex.real_smul, map_sub]; ring
  have hmd : 0 ≤ m + d := by positivity
  have b1 : ‖u * (starRingEnd ℂ) (u - u0)‖ ≤ (m + d) * d := by
    rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul hu d1 (norm_nonneg _) hmd
  have b2 : ‖(u - u0) * (starRingEnd ℂ) u0‖ ≤ d * (m + d) := by
    rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul d1 (by linarith) (norm_nonneg _) hd
  have b3 : ‖v * (starRingEnd ℂ) (v - v0)‖ ≤ (m + d) * d := by
    rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul hv d2 (norm_nonneg _) hmd
  have b4 : ‖(v - v0) * (starRingEnd ℂ) v0‖ ≤ d * (m + d) := by
    rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul d2 (by linarith) (norm_nonneg _) hd
  have b5 : ‖u0 * (starRingEnd ℂ) u0‖ ≤ m * m := by
    rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul h1 h1 (norm_nonneg _) hm
  have b6 : ‖v0 * (starRingEnd ℂ) v0‖ ≤ m * m := by
    rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul h2 h2 (norm_nonneg _) hm
  have c1 : ‖(u * (starRingEnd ℂ) (u - u0) + (u - u0) * (starRingEnd ℂ) u0
        + v * (starRingEnd ℂ) (v - v0) + (v - v0) * (starRingEnd ℂ) v0) * (starRingEnd ℂ) w‖
        ≤ (4 * ((m + d) * d)) * (m + d) := by
    rw [norm_mul, RCLike.norm_conj]
    refine mul_le_mul ?_ hw (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (u * (starRingEnd ℂ) (u - u0) + (u - u0) * (starRingEnd ℂ) u0)
      (v * (starRingEnd ℂ) (v - v0))
    have := norm_add_le (u * (starRingEnd ℂ) (u - u0)) ((u - u0) * (starRingEnd ℂ) u0)
    linarith
  have c2 : ‖(u0 * (starRingEnd ℂ) u0 + v0 * (starRingEnd ℂ) v0) * (starRingEnd ℂ) (w - w0)‖
      ≤ (2 * (m * m)) * d := by
    rw [norm_mul, RCLike.norm_conj]
    refine mul_le_mul ?_ d3 (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ?_
    linarith
  rw [e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have := norm_add_le ((u * (starRingEnd ℂ) (u - u0) + (u - u0) * (starRingEnd ℂ) u0
        + v * (starRingEnd ℂ) (v - v0) + (v - v0) * (starRingEnd ℂ) v0) * (starRingEnd ℂ) w)
        ((u0 * (starRingEnd ℂ) u0 + v0 * (starRingEnd ℂ) v0) * (starRingEnd ℂ) (w - w0))
  nlinarith [mul_nonneg hd (sq_nonneg (m - d)), mul_nonneg hd (sq_nonneg m),
    mul_nonneg hd (sq_nonneg d)]

/-- the data: a cut-off approximate spinor and a cut-off function -/
structure Dat where
  ρ : ℝ
  A0 : ℂ → ℂ
  B0 : ℂ → ℂ
  X : ℂ → ℂ
  E : ℂ → ℂ
  hA : Cut ρ A0
  hB : Cut ρ B0
  hX : Cut ρ X
  hE : Cut ρ E
  t : ℝ
  ht : 0 < t

namespace Dat
variable (D : Dat)

noncomputable def ψ (a : ℂ) : Cb × Cb :=
  (((D.hA.mulW D.t).fam D.t).toA a, ((D.hB.mulW D.t).fam D.t).toA a)
noncomputable def ψ1 (a : ℂ) : Cb := ((D.hE.mulW D.t).fam D.t).toA a
noncomputable def C (a : ℂ) : Cb := ((D.hX.divW D.t).fam2 D.t).toA a

noncomputable def G (p : (ℂ × ℝ) × (Cb × Cb)) : Cb × Cb :=
  p.2 - D.ψ p.1.1 - p.1.2 • ((0 : Cb), D.ψ1 p.1.1)
    - (T D.t D.ht (D.C p.1.1 * (N1 p.2 - N1 (D.ψ p.1.1))),
       T D.t D.ht (D.C p.1.1 * (N2 p.2 - N2 (D.ψ p.1.1))))

lemma ψ_cd : ContDiff ℝ ∞ D.ψ :=
  (IsFam.contDiff _).prodMk (IsFam.contDiff _)

lemma G_cd : ContDiff ℝ ∞ D.G := by
  have ha : ContDiff ℝ ∞ (fun p : (ℂ × ℝ) × (Cb × Cb) => p.1.1) := contDiff_fst.fst
  have hψ := D.ψ_cd.comp ha
  have hC : ContDiff ℝ ∞ (fun p : (ℂ × ℝ) × (Cb × Cb) => D.C p.1.1) :=
    (IsFam.contDiff ((D.hX.divW D.t).fam2 D.t)).comp ha
  have h1 : ContDiff ℝ ∞ (fun p : (ℂ × ℝ) × (Cb × Cb) => D.ψ1 p.1.1) :=
    (IsFam.contDiff ((D.hE.mulW D.t).fam D.t)).comp ha
  exact ((contDiff_snd.sub hψ).sub ((contDiff_fst.snd).smul (contDiff_const.prodMk h1))).sub
    (((T D.t D.ht).contDiff.comp (hC.mul ((N1_cd.comp contDiff_snd).sub (N1_cd.comp hψ)))).prodMk
    ((T D.t D.ht).contDiff.comp (hC.mul ((N2_cd.comp contDiff_snd).sub (N2_cd.comp hψ)))))

/-- Lipschitz estimate -/
lemma lip (a : ℂ) (σ0 σ : Cb × Cb) (M : ℝ) (hM : 0 < M)
    (hC : ∀ z, ‖D.C a z‖ * (max ‖σ0.1 z‖ ‖σ0.2 z‖) ^ 2 ≤ M)
    (hT : ‖T D.t D.ht‖ ≤ 1 / (120 * M)) (hd : ‖D.C a‖ * ‖σ - σ0‖ ^ 2 ≤ M) :
    ‖((T D.t D.ht (D.C a * (N1 σ - N1 σ0)), T D.t D.ht (D.C a * (N2 σ - N2 σ0))) : Cb × Cb)‖
      ≤ 1 / 10 * ‖σ - σ0‖ := by
  set d := ‖σ - σ0‖ with hdd
  have hd0 : 0 ≤ d := norm_nonneg _
  have key : ∀ (z : ℂ) (x : ℂ), ‖x‖ ≤ 6 * ((max ‖σ0.1 z‖ ‖σ0.2 z‖) ^ 2 + d ^ 2) * d →
      ‖D.C a z * x‖ ≤ 12 * M * d := by
    intro z x hx
    rw [norm_mul]
    have h1 : ‖D.C a z‖ * d ^ 2 ≤ M :=
      (mul_le_mul_of_nonneg_right ((D.C a).norm_coe_le_norm z) (sq_nonneg _)).trans hd
    calc ‖D.C a z‖ * ‖x‖ ≤ ‖D.C a z‖ * (6 * ((max ‖σ0.1 z‖ ‖σ0.2 z‖) ^ 2 + d ^ 2) * d) :=
          mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = 6 * (‖D.C a z‖ * (max ‖σ0.1 z‖ ‖σ0.2 z‖) ^ 2 + ‖D.C a z‖ * d ^ 2) * d := by ring
      _ ≤ 12 * M * d := by
          refine mul_le_mul_of_nonneg_right ?_ hd0
          linarith [hC z]
  have e1 : ∀ z, ‖σ.1 z - σ0.1 z‖ ≤ d := fun z =>
    ((σ.1 - σ0.1).norm_coe_le_norm z).trans (norm_fst_le (σ - σ0))
  have e2 : ∀ z, ‖σ.2 z - σ0.2 z‖ ≤ d := fun z =>
    ((σ.2 - σ0.2).norm_coe_le_norm z).trans (norm_snd_le (σ - σ0))
  have n1 : ‖D.C a * (N1 σ - N1 σ0)‖ ≤ 12 * M * d := by
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro z
    refine key z (N1 σ z - N1 σ0 z) ?_
    rw [N1_apply, N1_apply]
    exact nlip (le_max_of_le_left (norm_nonneg _)) hd0 (le_max_left _ _) (le_max_right _ _)
      (le_max_right _ _) (e1 z) (e2 z) (e2 z)
  have n2 : ‖D.C a * (N2 σ - N2 σ0)‖ ≤ 12 * M * d := by
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro z
    refine key z (N2 σ z - N2 σ0 z) ?_
    rw [N2_apply, N2_apply, neg_sub_neg, norm_sub_rev]
    exact nlip (le_max_of_le_left (norm_nonneg _)) hd0 (le_max_left _ _) (le_max_right _ _)
      (le_max_left _ _) (e1 z) (e2 z) (e1 z)
  have fin : ∀ κ : Cb, ‖κ‖ ≤ 12 * M * d → ‖T D.t D.ht κ‖ ≤ 1 / 10 * d := by
    intro κ hκ
    refine ((T D.t D.ht).le_opNorm κ).trans ?_
    calc ‖T D.t D.ht‖ * ‖κ‖ ≤ 1 / (120 * M) * (12 * M * d) :=
          mul_le_mul hT hκ (norm_nonneg _) (by positivity)
      _ = 1 / 10 * d := by field_simp; ring
  exact max_le (fin _ n1) (fin _ n2)

lemma inv (a : ℂ) (ε : ℝ) (σ0 : Cb × Cb) (M : ℝ) (hM : 0 < M)
    (hC : ∀ z, ‖D.C a z‖ * (max ‖σ0.1 z‖ ‖σ0.2 z‖) ^ 2 ≤ M)
    (hT : ‖T D.t D.ht‖ ≤ 1 / (120 * M)) :
    (fderiv ℝ D.G ((a, ε), σ0) ∘L .inr ℝ (ℂ × ℝ) (Cb × Cb)).IsInvertible := by
  set L := fderiv ℝ D.G ((a, ε), σ0) ∘L .inr ℝ (ℂ × ℝ) (Cb × Cb) with hL
  have h1 : HasFDerivAt (fun σ => D.G ((a, ε), σ)) L σ0 :=
    ((D.G_cd.differentiable (by simp) ((a, ε), σ0)).hasFDerivAt).comp σ0
      (hasFDerivAt_prodMk_right (a, ε) σ0)
  have h2 : HasFDerivAt (fun σ => σ - D.G ((a, ε), σ)) (ContinuousLinearMap.id ℝ _ - L) σ0 :=
    (hasFDerivAt_id σ0).sub h1
  have h3 : ‖ContinuousLinearMap.id ℝ (Cb × Cb) - L‖ ≤ 1 / 10 := by
    refine h2.le_of_lip' (by norm_num) ?_
    have hc : Continuous fun σ : Cb × Cb => ‖D.C a‖ * ‖σ - σ0‖ ^ 2 := by fun_prop
    have : ∀ᶠ σ in 𝓝 σ0, ‖D.C a‖ * ‖σ - σ0‖ ^ 2 < M :=
      hc.continuousAt.eventually (gt_mem_nhds (by simpa using hM))
    filter_upwards [this] with σ hσ
    refine le_trans (le_of_eq ?_) (D.lip a σ0 σ M hM hC hT hσ.le)
    congr 1
    simp only [G]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, mul_sub, map_sub]; abel
    · simp only [Prod.snd_sub, mul_sub, map_sub]; abel
  let u : (Cb × Cb →L[ℝ] Cb × Cb)ˣ := Units.oneSub (ContinuousLinearMap.id ℝ (Cb × Cb) - L)
    (lt_of_le_of_lt h3 (by norm_num))
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ _ u, ?_⟩
  refine ContinuousLinearMap.ext fun x => ?_
  change (u : Cb × Cb →L[ℝ] Cb × Cb) x = L x
  simp [u, Units.val_oneSub]

end Dat

lemma U_add (t : ℝ) (a : ℂ) (γ γ' : Cb) : U t a (γ + γ') = U t a γ + U t a γ' := by
  ext z; simp [mul_add]

lemma U_smul (t : ℝ) (a : ℂ) (r : ℝ) (γ : Cb) : U t a (r • γ) = r • U t a γ := by
  ext z; simp [mul_left_comm]

lemma ph_conj (t : ℝ) (a z : ℂ) : ph t a z * (starRingEnd ℂ) (ph t a z) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ph]; simp

namespace Dat
variable (D : Dat)

noncomputable def UU (a : ℂ) (σ : Cb × Cb) : Cb × Cb := (U D.t a σ.1, U D.t a σ.2)

lemma UU_sub (a : ℂ) (σ σ' : Cb × Cb) : D.UU a (σ - σ') = D.UU a σ - D.UU a σ' := by
  simp [UU, U_sub]
lemma UU_add (a : ℂ) (σ σ' : Cb × Cb) : D.UU a (σ + σ') = D.UU a σ + D.UU a σ' := by
  simp [UU, U_add]
lemma UU_smul (a : ℂ) (r : ℝ) (σ : Cb × Cb) : D.UU a (r • σ) = r • D.UU a σ := by
  simp [UU, U_smul]
lemma UU_norm (a : ℂ) (σ : Cb × Cb) : ‖D.UU a σ‖ ≤ ‖σ‖ :=
  max_le_max (U_norm _ _ _) (U_norm _ _ _)

lemma ψ_U (a : ℂ) : D.ψ a = D.UU a (D.ψ 0) := by
  refine Prod.ext ?_ ?_ <;> ext z <;> simp [ψ, UU, ph_zero_left]

lemma ψ1_U (a : ℂ) : D.ψ1 a = U D.t a (D.ψ1 0) := by
  ext z; simp [ψ1, ph_zero_left]

lemma C_apply (a z : ℂ) : D.C a z = ph D.t a z * ph D.t a z * D.C 0 (z + a) := by
  simp [C, ph_zero_left]

lemma phq (c u v w : ℂ) (h : c * (starRingEnd ℂ) c = 1) :
    c * c * (q (c * u) (c * v) * (starRingEnd ℂ) (c * w)) = c * (q u v * (starRingEnd ℂ) w) := by
  have : c * c * (q (c * u) (c * v) * (starRingEnd ℂ) (c * w)) =
      (c * (starRingEnd ℂ) c) ^ 2 * (c * (q u v * (starRingEnd ℂ) w)) := by
    unfold q; simp only [Complex.real_smul, map_mul]; ring
  rw [this, h]; ring

lemma N1_U (a : ℂ) (σ σ' : Cb × Cb) : D.C a * (N1 (D.UU a σ) - N1 (D.UU a σ')) =
    U D.t a (D.C 0 * (N1 σ - N1 σ')) := by
  ext z
  have h := ph_conj D.t a z
  have e1 := phq _ (σ.1 (z + a)) (σ.2 (z + a)) (σ.2 (z + a)) h
  have e2 := phq _ (σ'.1 (z + a)) (σ'.2 (z + a)) (σ'.2 (z + a)) h
  simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, BoundedContinuousFunction.coe_sub,
    Pi.sub_apply, N1_apply, UU, U_apply]
  rw [C_apply]
  linear_combination D.C 0 (z + a) * (e1 - e2)

lemma N2_U (a : ℂ) (σ σ' : Cb × Cb) : D.C a * (N2 (D.UU a σ) - N2 (D.UU a σ')) =
    U D.t a (D.C 0 * (N2 σ - N2 σ')) := by
  ext z
  have h := ph_conj D.t a z
  have e1 := phq _ (σ.1 (z + a)) (σ.2 (z + a)) (σ.1 (z + a)) h
  have e2 := phq _ (σ'.1 (z + a)) (σ'.2 (z + a)) (σ'.1 (z + a)) h
  simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, BoundedContinuousFunction.coe_sub,
    Pi.sub_apply, N2_apply, UU, U_apply]
  rw [C_apply]
  linear_combination -D.C 0 (z + a) * (e1 - e2)

lemma G_U (a : ℂ) (ε : ℝ) (σ : Cb × Cb) : D.G ((a, ε), D.UU a σ) = D.UU a (D.G ((0, ε), σ)) := by
  simp only [G]
  rw [UU_sub, UU_sub, UU_sub, UU_smul, D.ψ_U a, N1_U, N2_U, D.ψ1_U a]
  congr 1
  · congr 2
    refine Prod.ext ?_ rfl
    ext z; simp [UU]
  · simp only [UU, U_T]

lemma C0_supp (z : ℂ) (hz : D.ρ < ‖z‖) : D.C 0 z = 0 := by
  simp [C, D.hX.2 z hz]

lemma C0_apply (z : ℂ) : D.C 0 z = D.X z * ((Wt D.t z : ℂ)⁻¹ * (Wt D.t z : ℂ)⁻¹) := by
  simp [C, ph_zero_left]
lemma ψ0_fst (z : ℂ) : (D.ψ 0).1 z = Wt D.t z * D.A0 z := by simp [ψ, ph_zero_left]
lemma ψ0_snd (z : ℂ) : (D.ψ 0).2 z = Wt D.t z * D.B0 z := by simp [ψ, ph_zero_left]
lemma ψ10_apply (z : ℂ) : D.ψ1 0 z = Wt D.t z * D.E z := by simp [ψ1, ph_zero_left]

lemma Cψ (z : ℂ) : ‖D.C 0 z‖ * (max ‖(D.ψ 0).1 z‖ ‖(D.ψ 0).2 z‖) ^ 2 =
    ‖D.X z‖ * (max ‖D.A0 z‖ ‖D.B0 z‖) ^ 2 := by
  have h : 0 < ‖(Wt D.t z : ℂ)‖ := norm_pos_iff.2 (Wt_ne _ _)
  rw [C0_apply, ψ0_fst, ψ0_snd, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv,
    ← mul_max_of_nonneg _ _ h.le]
  field_simp

theorem exists_sol (M : ℝ) (hM : 0 < M)
    (hb : ∀ z, ‖D.X z‖ * (max ‖D.A0 z‖ ‖D.B0 z‖) ^ 2 ≤ M / 4) (hE1 : ∀ z, Wt D.t z * ‖D.E z‖ ≤ 1)
    (hT : ‖T D.t D.ht‖ ≤ 1 / (120 * M)) :
    ∃ σ : ℝ → Cb × Cb, ∃ δ > 0, σ 0 = D.ψ 0 ∧ (∀ ε, |ε| < δ → D.G ((0, ε), σ ε) = 0) ∧
      (∀ ε, |ε| < δ → ‖σ ε - D.ψ 0 - ε • ((0 : Cb), D.ψ1 0)‖ ≤ |ε| / 9) ∧
      ∀ (a : ℂ) (ε : ℝ), |ε| < δ →
        ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ((σ p.2).1 p.1, (σ p.2).2 p.1)) (a, ε) := by
  have hCψ : ∀ z, ‖D.C 0 z‖ * (max ‖(D.ψ 0).1 z‖ ‖(D.ψ 0).2 z‖) ^ 2 ≤ M / 4 :=
    fun z => (D.Cψ z).trans_le (hb z)
  have hinv0 := D.inv 0 0 (D.ψ 0) M hM (fun z => (hCψ z).trans (by linarith)) hT
  have hcd : ∀ u, ContDiffAt ℝ ∞ D.G u := fun u => D.G_cd.contDiffAt
  have hG0 : D.G (((0 : ℂ), (0 : ℝ)), D.ψ 0) = 0 := by
    refine Prod.ext ?_ ?_ <;> simp [G]
  set imp := (hcd ((0, 0), D.ψ 0)).implicitFunction (by simp) hinv0 with himp
  set σ : ℝ → Cb × Cb := fun ε => imp (0, ε) with hσ
  have hσ0 : σ 0 = D.ψ 0 := (hcd ((0, 0), D.ψ 0)).implicitFunction_apply_self (by simp) hinv0
  have hj : Continuous fun ε : ℝ => ((0 : ℂ), ε) := by fun_prop
  have heq : ∀ᶠ ε in 𝓝 (0 : ℝ), D.G ((0, ε), σ ε) = 0 := by
    have := (hcd ((0, 0), D.ψ 0)).eventually_apply_implicitFunction (by simp) hinv0
    have := (hj.tendsto 0).eventually this
    filter_upwards [this] with ε h
    exact h.trans hG0
  have hσcont : ∀ᶠ ε in 𝓝 (0 : ℝ), ContinuousAt σ ε := by
    have h1 := (hcd ((0, 0), D.ψ 0)).contDiffAt_implicitFunction (by simp) hinv0
    have h2 : ContDiffAt ℝ 1 σ 0 :=
      (h1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp (0 : ℝ)
        (contDiffAt_const.prodMk contDiffAt_id)
    filter_upwards [h2.eventually (by simp)] with ε h
    exact h.continuousAt
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖D.C 0‖ * ‖σ ε - D.ψ 0‖ ^ 2 < M / 4 := by
    have hc : ContinuousAt (fun ε => ‖D.C 0‖ * ‖σ ε - D.ψ 0‖ ^ 2) 0 :=
      continuousAt_const.mul (((hσcont.self_of_nhds).sub continuousAt_const).norm.pow 2)
    exact hc.eventually (gt_mem_nhds (by simp [hσ0]; positivity))
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 (heq.and (hσcont.and hsmall))
  have H' : ∀ ε : ℝ, |ε| < δ → D.G ((0, ε), σ ε) = 0 ∧ ContinuousAt σ ε ∧
      ‖D.C 0‖ * ‖σ ε - D.ψ 0‖ ^ 2 < M / 4 := fun ε hε => H (by simpa using hε)
  refine ⟨σ, δ, hδ, hσ0, fun ε hε => (H' ε hε).1, ?_, ?_⟩
  · intro ε hε
    obtain ⟨h1, -, h3⟩ := H' ε hε
    have h4 := D.lip 0 (D.ψ 0) (σ ε) M hM (fun z => (hCψ z).trans (by linarith)) hT
      (h3.le.trans (by linarith))
    have h5 : σ ε - D.ψ 0 - ε • ((0 : Cb), D.ψ1 0) =
      (T D.t D.ht (D.C 0 * (N1 (σ ε) - N1 (D.ψ 0))),
        T D.t D.ht (D.C 0 * (N2 (σ ε) - N2 (D.ψ 0)))) := sub_eq_zero.1 h1
    rw [← h5] at h4
    have h6 : ‖ε • ((0 : Cb), D.ψ1 0)‖ ≤ |ε| := by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_right (abs_nonneg _) (max_le (by simp) ?_)
      rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro z
      rw [ψ10_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold Wt; positivity)]
      exact hE1 z
    have h7 := norm_sub_norm_le (σ ε - D.ψ 0) (ε • ((0 : Cb), D.ψ1 0))
    linarith
  · intro a ε hε
    obtain ⟨h1, h2, h3⟩ := H' ε hε
    have hCb : ∀ z, ‖D.C a z‖ * (max ‖(D.UU a (σ ε)).1 z‖ ‖(D.UU a (σ ε)).2 z‖) ^ 2 ≤ M := by
      intro z
      have e1 : ‖D.C a z‖ = ‖D.C 0 (z + a)‖ := by
        rw [C_apply, norm_mul, norm_mul, norm_ph]; ring
      have e2 : ‖(D.UU a (σ ε)).1 z‖ = ‖(σ ε).1 (z + a)‖ := by
        simp [UU, norm_ph]
      have e3 : ‖(D.UU a (σ ε)).2 z‖ = ‖(σ ε).2 (z + a)‖ := by
        simp [UU, norm_ph]
      rw [e1, e2, e3]
      set w := z + a
      set d := ‖σ ε - D.ψ 0‖ with hd
      set m := max ‖(D.ψ 0).1 w‖ ‖(D.ψ 0).2 w‖ with hm
      have f1 : ‖(σ ε).1 w - (D.ψ 0).1 w‖ ≤ d :=
        (((σ ε).1 - (D.ψ 0).1).norm_coe_le_norm w).trans (norm_fst_le (σ ε - D.ψ 0))
      have f2 : ‖(σ ε).2 w - (D.ψ 0).2 w‖ ≤ d :=
        (((σ ε).2 - (D.ψ 0).2).norm_coe_le_norm w).trans (norm_snd_le (σ ε - D.ψ 0))
      have f3 : max ‖(σ ε).1 w‖ ‖(σ ε).2 w‖ ≤ m + d := by
        refine max_le ?_ ?_
        · linarith [norm_le_norm_add_norm_sub' ((σ ε).1 w) ((D.ψ 0).1 w),
            le_max_left ‖(D.ψ 0).1 w‖ ‖(D.ψ 0).2 w‖]
        · linarith [norm_le_norm_add_norm_sub' ((σ ε).2 w) ((D.ψ 0).2 w),
            le_max_right ‖(D.ψ 0).1 w‖ ‖(D.ψ 0).2 w‖]
      have f4 : (max ‖(σ ε).1 w‖ ‖(σ ε).2 w‖) ^ 2 ≤ 2 * m ^ 2 + 2 * d ^ 2 := by
        have := pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) f3 2
        nlinarith [sq_nonneg (m - d)]
      have f5 : ‖D.C 0 w‖ * d ^ 2 ≤ M / 4 :=
        (mul_le_mul_of_nonneg_right ((D.C 0).norm_coe_le_norm w) (sq_nonneg _)).trans h3.le
      have f6 := mul_le_mul_of_nonneg_left f4 (norm_nonneg (D.C 0 w))
      have := hCψ w
      nlinarith
    have hinv := D.inv a ε (D.UU a (σ ε)) M hM hCb hT
    have hG : ∀ (b : ℂ) (η : ℝ), |η| < δ → D.G ((b, η), D.UU b (σ η)) = 0 := by
      intro b η hη
      rw [G_U, (H' η hη).1]; refine Prod.ext ?_ ?_ <;> ext z <;> simp [UU]
    have hcta : Continuous fun b => D.UU b (σ ε) := by
      have h5 : σ ε = D.ψ 0 + ε • ((0 : Cb), D.ψ1 0) +
        (T D.t D.ht (D.C 0 * (N1 (σ ε) - N1 (D.ψ 0))),
          T D.t D.ht (D.C 0 * (N2 (σ ε) - N2 (D.ψ 0)))) := by
        have := sub_eq_zero.1 h1
        simp only at this
        rw [← this]; abel
      have h6 : (fun b => D.UU b (σ ε)) = fun b => D.ψ b + ε • ((0 : Cb), D.ψ1 b) +
        (T D.t D.ht (U D.t b (D.C 0 * (N1 (σ ε) - N1 (D.ψ 0)))),
          T D.t D.ht (U D.t b (D.C 0 * (N2 (σ ε) - N2 (D.ψ 0))))) := by
        funext b
        conv_lhs => rw [h5]
        rw [UU_add, UU_add, UU_smul, ← ψ_U, ψ1_U D b]
        congr 1
        · congr 2
          refine Prod.ext ?_ rfl
          ext z; simp [UU]
        · simp only [UU, U_T]
      rw [h6]
      have k1 := U_cont D.t (D.C 0 * (N1 (σ ε) - N1 (D.ψ 0))) D.ρ
        (fun z hz => by simp [D.C0_supp z hz])
      have k2 := U_cont D.t (D.C 0 * (N2 (σ ε) - N2 (D.ψ 0))) D.ρ
        (fun z hz => by simp [D.C0_supp z hz])
      have k3 : Continuous D.ψ1 := (IsFam.contDiff ((D.hE.mulW D.t).fam D.t)).continuous
      exact (D.ψ_cd.continuous.add (((continuous_const : Continuous fun _ : ℂ => (0 : Cb)).prodMk k3).const_smul ε)).add
        (((T D.t D.ht).continuous.comp k1).prodMk ((T D.t D.ht).continuous.comp k2))
    have hct : ContinuousAt (fun p : ℂ × ℝ => D.UU p.1 (σ p.2)) (a, ε) := by
      have e : (fun p : ℂ × ℝ => D.UU p.1 (σ p.2)) =
          fun p => D.UU p.1 (σ p.2 - σ ε) + D.UU p.1 (σ ε) := by
        funext p; rw [UU_sub]; abel
      rw [e]
      have z1 : Tendsto (fun p : ℂ × ℝ => D.UU p.1 (σ p.2 - σ ε)) (𝓝 (a, ε)) (𝓝 0) := by
        refine squeeze_zero_norm (fun p => D.UU_norm _ _) ?_
        have : ContinuousAt (fun p : ℂ × ℝ => ‖σ p.2 - σ ε‖) (a, ε) :=
          ((ContinuousAt.comp (f := fun p : ℂ × ℝ => p.2) (g := σ) (x := (a, ε)) h2
            continuousAt_snd).sub continuousAt_const).norm
        simpa [ContinuousAt] using this
      have z2 : Tendsto (fun p : ℂ × ℝ => D.UU p.1 (σ ε)) (𝓝 (a, ε)) (𝓝 (D.UU a (σ ε))) :=
        (hcta.comp continuous_fst).tendsto (a, ε)
      have z3 := z1.add z2
      rw [zero_add] at z3
      have z4 : D.UU a (σ ε - σ ε) + D.UU a (σ ε) = D.UU a (σ ε) := by rw [UU_sub]; abel
      unfold ContinuousAt
      simp only [z4]
      exact z3
    set im2 := (hcd ((a, ε), D.UU a (σ ε))).implicitFunction (by simp) hinv with him2
    have hu := (hcd ((a, ε), D.UU a (σ ε))).eventually_apply_eq_iff_implicitFunction (by simp) hinv
    have hs := (hcd ((a, ε), D.UU a (σ ε))).contDiffAt_implicitFunction (by simp) hinv
    have ht : Tendsto (fun p : ℂ × ℝ => (p, D.UU p.1 (σ p.2))) (𝓝 (a, ε))
        (𝓝 ((a, ε), D.UU a (σ ε))) := by
      exact continuousAt_id.prodMk hct
    have hδ' : ∀ᶠ p : ℂ × ℝ in 𝓝 (a, ε), |p.2| < δ :=
      (continuous_snd.abs.continuousAt).eventually (gt_mem_nhds hε)
    have hfin : (fun p : ℂ × ℝ => ((σ p.2).1 p.1, (σ p.2).2 p.1)) =ᶠ[𝓝 (a, ε)]
        fun p => ((im2 p).1 0, (im2 p).2 0) := by
      filter_upwards [ht.eventually hu, hδ'] with p hp hp2
      have := hp.1 ((hG p.1 p.2 hp2).trans (hG a ε hε).symm)
      rw [him2, this]
      simp [UU, ph_zero_right]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hfin
    have ev : ContDiff ℝ ∞ (fun σ : Cb × Cb => (σ.1 0, σ.2 0)) :=
      ((BoundedContinuousFunction.evalCLM ℝ (0 : ℂ) : Cb →L[ℝ] ℂ).contDiff.comp
        (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Cb × Cb → Cb))).prodMk
        ((BoundedContinuousFunction.evalCLM ℝ (0 : ℂ) : Cb →L[ℝ] ℂ).contDiff.comp
          (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Cb × Cb → Cb)))
    exact ev.contDiffAt.comp (a, ε) hs

end Dat

lemma pompeiu (H : ℂ → ℂ) (hH : ContDiff ℝ 1 H) (R : ℝ) (hR : ∀ z, R < ‖z‖ → H z = 0) :
    ∫ ζ : ℂ, (fderiv ℝ H ζ 1 + Complex.I * fderiv ℝ H ζ Complex.I) / ζ = -(2 * Real.pi) * H 0 := by
  have hD : Continuous (fderiv ℝ H) := hH.continuous_fderiv (by simp)
  have hD0 : ∀ z, R < ‖z‖ → fderiv ℝ H z = 0 := by
    intro z hz
    have : H =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with w hw
      exact hR w hw
    rw [this.fderiv_eq]; simp
  let e : ℝ → ℂ := fun θ => Complex.exp (θ * Complex.I)
  have he : Continuous e := by fun_prop
  have hen : ∀ θ, ‖e θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
  let F1 : ℝ × ℝ → ℂ := fun p => fderiv ℝ H (p.1 * e p.2) (e p.2)
  let F2 : ℝ × ℝ → ℂ := fun p => fderiv ℝ H (p.1 * e p.2) (Complex.I * e p.2)
  have hF1 : Continuous F1 := (hD.comp (by fun_prop)).clm_apply (by fun_prop)
  have hF2 : Continuous F2 := (hD.comp (by fun_prop)).clm_apply (by fun_prop)
  have hz : ∀ p : ℝ × ℝ, R < p.1 → fderiv ℝ H (p.1 * e p.2) = 0 := by
    intro p hp
    apply hD0
    rw [norm_mul, hen, mul_one, Complex.norm_real]
    exact hp.trans_le (le_abs_self _)
  have hint : ∀ F : ℝ × ℝ → ℂ, Continuous F → (∀ p : ℝ × ℝ, R < p.1 → F p = 0) →
      IntegrableOn F (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    intro F hF h0
    refine IntegrableOn.of_forall_sdiff_eq_zero
      (s := Set.Icc 0 R ×ˢ Set.Icc (-Real.pi) Real.pi)
      (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
      (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hn⟩
    apply h0
    by_contra hc
    exact hn ⟨⟨le_of_lt hx, not_lt.1 hc⟩, ⟨hy.1.le, hy.2.le⟩⟩
  have i1 := hint F1 hF1 (fun p hp => by simp [F1, hz p hp])
  have i2 := hint F2 hF2 (fun p hp => by simp [F2, hz p hp])
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have e0 : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • ((fderiv ℝ H (Complex.polarCoord.symm p) 1 +
        Complex.I * fderiv ℝ H (Complex.polarCoord.symm p) Complex.I) /
          (Complex.polarCoord.symm p)) = F1 p + Complex.I * F2 p := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
    have hp : Complex.polarCoord.symm (r, θ) = r * e θ := by
      rw [Complex.polarCoord_symm_apply]; simp only [e]
      rw [Complex.exp_mul_I]; push_cast; ring
    rw [hp]
    have hee : e θ = (Real.cos θ : ℝ) • (1 : ℂ) + (Real.sin θ : ℝ) • Complex.I := by
      simp only [e]; rw [Complex.exp_mul_I]; simp
    have hee2 : Complex.I * e θ = (-Real.sin θ : ℝ) • (1 : ℂ) + (Real.cos θ : ℝ) • Complex.I := by
      rw [hee]; simp only [Complex.real_smul]; push_cast
      linear_combination (Complex.sin θ) * Complex.I_sq
    have hne : e θ ≠ 0 := Complex.exp_ne_zero _
    simp only [F1, F2]
    set L := fderiv ℝ H (r * e θ)
    have k1 : L (e θ) = Real.cos θ * L 1 + Real.sin θ * L Complex.I := by
      conv_lhs => rw [hee]
      rw [map_add, map_smul, map_smul]; simp only [Complex.real_smul]
    have k2 : L (Complex.I * e θ) = -Real.sin θ * L 1 + Real.cos θ * L Complex.I := by
      rw [hee2, map_add, map_smul, map_smul]; simp only [Complex.real_smul]; push_cast; ring
    rw [k1, k2, Complex.real_smul]
    have hsq : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have hee' : e θ = Real.cos θ + Real.sin θ * Complex.I := by
      simp only [e]; rw [Complex.exp_mul_I]; simp
    rw [mul_div_assoc', mul_div_mul_left _ _ hr', div_eq_iff hne, hee']
    linear_combination (-(L 1) - Complex.I * L Complex.I) * hsq +
      (Real.sin θ * Real.sin θ * L 1 - Real.sin θ * Real.cos θ * L Complex.I) * Complex.I_sq
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) e0]
  rw [integral_add i1 (i2.const_mul _), integral_const_mul]
  have j2 : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, F2 p = 0 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ i2]
    refine (setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℂ)) ?_).trans (by simp)
    intro r hr
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
    have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => (r : ℂ)⁻¹ * H (r * e θ)) (F2 (r, θ)) θ := by
      intro θ
      have h1 : HasDerivAt e (Complex.I * e θ) θ := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp
        refine this.congr_deriv ?_
        change Complex.exp ((θ : ℂ) * Complex.I) * (((1 : ℝ) : ℂ) * Complex.I) =
          Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
        push_cast; ring
      have h2 := ((hH.differentiable (by simp) (r * e θ)).hasFDerivAt).comp_hasDerivAt θ
        (h1.const_mul (r : ℂ))
      have h3 := h2.const_mul ((r : ℂ)⁻¹)
      refine h3.congr_deriv ?_
      symm
      have : (r : ℂ) * (Complex.I * e θ) = r • (Complex.I * e θ) := by simp
      rw [this, map_smul, Complex.real_smul, ← mul_assoc, inv_mul_cancel₀ hr', one_mul]
    simp only
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
        ((hF2.comp (by fun_prop : Continuous fun θ : ℝ => (r, θ))).intervalIntegrable _ _)]
    have : e Real.pi = e (-Real.pi) := by
      simp only [e]; push_cast; rw [Complex.exp_pi_mul_I, neg_mul, Complex.exp_neg,
        Complex.exp_pi_mul_I]; norm_num
    rw [this, sub_self]
  have j1 : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, F1 p = -(2 * Real.pi) * H 0 := by
    have i1' : Integrable F1 ((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]; exact i1
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ i1']
    have : ∀ θ : ℝ, ∫ r in Set.Ioi (0 : ℝ), F1 (r, θ) = -H 0 := by
      intro θ
      have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => H (r * e θ)) (F1 (r, θ)) r := by
        intro r
        have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * e θ) (e θ) r := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (e θ)
        exact ((hH.differentiable (by simp) (r * e θ)).hasFDerivAt).comp_hasDerivAt r h1
      have hio : IntegrableOn (fun r => F1 (r, θ)) (Set.Ioi 0) := by
        refine IntegrableOn.of_forall_sdiff_eq_zero (s := Set.Icc 0 R)
          ((hF1.comp (by fun_prop : Continuous fun r : ℝ => (r, θ))).continuousOn.integrableOn_compact
            isCompact_Icc) measurableSet_Ioi ?_
        rintro x ⟨hx, hn⟩
        have : R < x := by
          by_contra hc; exact hn ⟨le_of_lt hx, not_lt.1 hc⟩
        simp [F1, hz (x, θ) this]
      have ht : Tendsto (fun r : ℝ => H (r * e θ)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop R] with r hr
        rw [hR]
        rw [norm_mul, hen, mul_one, Complex.norm_real]
        exact hr.trans_le (le_abs_self _)
      rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt
        (fun x _ => hd x) hio ht]
      simp
    simp only [this]
    rw [setIntegral_const]
    have : volume.real (Set.Ioo (-Real.pi) Real.pi) = 2 * Real.pi := by
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
    rw [this, Complex.real_smul]; push_cast; ring
  rw [j1, j2]; ring

lemma dbar_S (t : ℝ) (g : ℂ → ℂ) (hg : ContDiff ℝ 1 g) (ρ : ℝ) (h0 : ∀ z, ρ < ‖z‖ → g z = 0)
    (z0 : ℂ) : ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => ∫ ζ : ℂ, g (z - ζ) *
        (Complex.exp (t * ((starRingEnd ℂ) z * ζ - ζ * (starRingEnd ℂ) ζ)) / (Real.pi * ζ))) L z0 ∧
      L 1 + Complex.I * L Complex.I = 2 * g z0 := by
  let E : ℂ × ℂ → ℂ := fun p =>
    Complex.exp (t * ((starRingEnd ℂ) p.1 * p.2 - p.2 * (starRingEnd ℂ) p.2))
  let K : ℂ × ℂ → ℂ := fun p => g (p.1 - p.2) * E p
  have hcj : ContDiff ℝ 1 (fun z : ℂ => (starRingEnd ℂ) z) := Complex.conjCLE.contDiff
  have hK : ContDiff ℝ 1 K := by
    refine (hg.comp (contDiff_fst.sub contDiff_snd)).mul ((Complex.contDiff_exp.of_le le_top).comp ?_)
    exact contDiff_const.mul (((hcj.comp contDiff_fst).mul contDiff_snd).sub
      (contDiff_snd.mul (hcj.comp contDiff_snd)))
  have hKd : ∀ (z ζ v w : ℂ), fderiv ℝ K (z, ζ) (v, w) =
      fderiv ℝ g (z - ζ) (v - w) * E (z, ζ) + g (z - ζ) * (E (z, ζ) * (t *
        ((starRingEnd ℂ) v * ζ + (starRingEnd ℂ) z * w - w * (starRingEnd ℂ) ζ
          - ζ * (starRingEnd ℂ) w))) := by
    intro z ζ v w
    have c1 : HasFDerivAt (fun p : ℂ × ℂ => p.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) (z, ζ) :=
      hasFDerivAt_fst
    have c2 : HasFDerivAt (fun p : ℂ × ℂ => p.2) (ContinuousLinearMap.snd ℝ ℂ ℂ) (z, ζ) :=
      hasFDerivAt_snd
    have d1 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := z)).comp (z, ζ) c1
    have d2 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := ζ)).comp (z, ζ) c2
    have e1 := (((d1.mul c2).sub (c2.mul d2)).const_mul (t : ℂ)).cexp
    have e2 := ((hg.differentiable (by simp) (z - ζ)).hasFDerivAt).comp (z, ζ) (c1.sub c2)
    have e3 := e2.mul e1
    have e4 : HasFDerivAt K _ (z, ζ) := e3
    rw [e4.fderiv]
    simp [E]
    ring
  let G' : ℂ → ℂ → ℂ →L[ℝ] ℂ := fun z ζ =>
    ((Real.pi * ζ : ℂ)⁻¹) • (fderiv ℝ K (z, ζ)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)
  have hK' : Continuous (fderiv ℝ K) := hK.continuous_fderiv (by simp)
  set R := |ρ| + ‖z0‖ + 1 with hR
  obtain ⟨B, hB⟩ := ((isCompact_closedBall z0 1).prod
    (isCompact_closedBall (0 : ℂ) R)).exists_bound_of_continuousOn hK'.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (z0, 0) ⟨Metric.mem_closedBall_self zero_le_one,
    Metric.mem_closedBall_self (by positivity)⟩)
  have hw : ∀ ζ : ℂ, ‖ζ‖ ≤ R → ‖(Real.pi * ζ : ℂ)⁻¹‖ ≤ Real.exp (R ^ 2 / 2) * wker 1 ζ := by
    intro ζ hζ
    unfold wker
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.rpow_neg_one, Real.rpow_two, mul_inv]
    have : 1 ≤ Real.exp (R ^ 2 / 2) * Real.exp (-(1 / 2) * ‖ζ‖ ^ 2) := by
      rw [← Real.exp_add]; apply Real.one_le_exp
      nlinarith [norm_nonneg ζ]
    calc Real.pi⁻¹ * ‖ζ‖⁻¹ = Real.pi⁻¹ * ‖ζ‖⁻¹ * 1 := by ring
      _ ≤ Real.pi⁻¹ * ‖ζ‖⁻¹ * (Real.exp (R ^ 2 / 2) * Real.exp (-(1 / 2) * ‖ζ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left this (by have := Real.pi_pos; positivity)
      _ = _ := by ring
  have hw0 : ∀ ζ : ℂ, 0 ≤ wker 1 ζ := fun ζ => norm_ker 1 0 ζ ▸ norm_nonneg _
  have far : ∀ z ∈ Metric.ball z0 1, ∀ ζ : ℂ, R < ‖ζ‖ → ρ < ‖z - ζ‖ := by
    intro z hz ζ hζ
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := norm_sub_norm_le ζ z
    rw [norm_sub_rev] at h1
    have h2 := norm_le_norm_add_norm_sub' z z0
    linarith [le_abs_self ρ]
  have hKcont := hK.continuous
  have mK : ∀ z, AEStronglyMeasurable (fun ζ : ℂ => K (z, ζ) * (Real.pi * ζ : ℂ)⁻¹) volume := by
    intro z
    exact ((hKcont.comp (by fun_prop : Continuous fun ζ : ℂ => (z, ζ))).measurable.mul
      (by fun_prop)).aestronglyMeasurable
  have hbd := (wker_integrable one_pos).const_mul (B * Real.exp (R ^ 2 / 2))
  have hintK : Integrable (fun ζ : ℂ => K (z0, ζ) * (Real.pi * ζ : ℂ)⁻¹) := by
    obtain ⟨B1, hB1⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      (hKcont.comp (by fun_prop : Continuous fun ζ : ℂ => (z0, ζ))).continuousOn
    have hB10 : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0 (Metric.mem_closedBall_self (by positivity)))
    refine ((wker_integrable one_pos).const_mul (B1 * Real.exp (R ^ 2 / 2))).mono' (mK z0)
      (ae_of_all _ fun ζ => ?_)
    by_cases hζ : ‖ζ‖ ≤ R
    · rw [norm_mul, mul_assoc]
      exact mul_le_mul (hB1 ζ (by simpa using hζ)) (hw ζ hζ) (norm_nonneg _) hB10
    · have : K (z0, ζ) = 0 := by
        simp only [K]
        rw [h0 _ (far z0 (Metric.mem_ball_self one_pos) ζ (not_le.1 hζ)), zero_mul]
      rw [this, zero_mul, norm_zero]
      exact mul_nonneg (by positivity) (hw0 ζ)
  have hGb : ∀ ζ : ℂ, ∀ z ∈ Metric.ball z0 1, ‖G' z ζ‖ ≤ B * Real.exp (R ^ 2 / 2) * wker 1 ζ := by
    intro ζ z hz
    by_cases hζ : ‖ζ‖ ≤ R
    · have h1 : ‖(fderiv ℝ K (z, ζ)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)‖ ≤ B := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _)
          (ContinuousLinearMap.norm_inl_le_one ℝ ℂ ℂ)).trans ?_
        exact hB (z, ζ) ⟨Metric.ball_subset_closedBall hz, by simpa using hζ⟩
      calc ‖G' z ζ‖ = ‖(Real.pi * ζ : ℂ)⁻¹‖ *
            ‖(fderiv ℝ K (z, ζ)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)‖ := norm_smul _ _
        _ ≤ (Real.exp (R ^ 2 / 2) * wker 1 ζ) * B :=
            mul_le_mul (hw ζ hζ) h1 (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (hw0 ζ))
        _ = _ := by ring
    · have hz' := far z hz ζ (not_le.1 hζ)
      have : K =ᶠ[𝓝 (z, ζ)] fun _ => 0 := by
        have hc : Continuous fun p : ℂ × ℂ => ‖p.1 - p.2‖ := by fun_prop
        filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hz')] with p hp
        simp only [K]; rw [h0 _ hp, zero_mul]
      have h2 : G' z ζ = 0 := by
        simp only [G']; rw [this.fderiv_eq]; simp
      rw [h2, norm_zero]
      exact mul_nonneg (by positivity) (hw0 ζ)
  have hG'm : AEStronglyMeasurable (G' z0) volume := by
    refine Measurable.aestronglyMeasurable ?_
    have m1 : Measurable fun ζ : ℂ => (Real.pi * ζ : ℂ)⁻¹ := by fun_prop
    have m2 : Measurable fun ζ : ℂ =>
        (fderiv ℝ K (z0, ζ)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ) :=
      (((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℂ).flip (ContinuousLinearMap.inl ℝ ℂ ℂ)
        ).continuous.comp (hK'.comp (by fun_prop : Continuous fun ζ : ℂ => (z0, ζ)))).measurable
    exact m1.smul m2
  have main := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun z ζ => K (z, ζ) * (Real.pi * ζ : ℂ)⁻¹) (F' := G') (x₀ := z0)
    (bound := fun ζ => B * Real.exp (R ^ 2 / 2) * wker 1 ζ)
    (Metric.ball_mem_nhds z0 one_pos) (Eventually.of_forall mK) hintK ?_ ?_ hbd ?_
  · refine ⟨∫ a, G' z0 a, ?_, ?_⟩
    · have e : (fun z => ∫ ζ : ℂ, g (z - ζ) * (Complex.exp (t * ((starRingEnd ℂ) z * ζ
          - ζ * (starRingEnd ℂ) ζ)) / (Real.pi * ζ))) =
          fun z => ∫ ζ : ℂ, K (z, ζ) * (Real.pi * ζ : ℂ)⁻¹ := by
        funext z; congr 1; funext ζ; simp only [K, E, div_eq_mul_inv]; ring
      rw [e]; exact main
    · have hG'int : Integrable (G' z0) := by
        exact hbd.mono' hG'm (ae_of_all _ fun ζ => hGb ζ z0 (Metric.mem_ball_self one_pos))
      rw [ContinuousLinearMap.integral_apply hG'int, ContinuousLinearMap.integral_apply hG'int,
        ← integral_const_mul, ← integral_add (hG'int.apply_continuousLinearMap _)
          ((hG'int.apply_continuousLinearMap _).const_mul _)]
      let H : ℂ → ℂ := fun ζ => K (z0, ζ)
      have hH : ContDiff ℝ 1 H := hK.comp (contDiff_const.prodMk contDiff_id)
      have hHd : ∀ ζ w, fderiv ℝ H ζ w = fderiv ℝ K (z0, ζ) (0, w) := by
        intro ζ w
        have := ((hK.differentiable (by simp) (z0, ζ)).hasFDerivAt).comp ζ
          (hasFDerivAt_prodMk_right z0 ζ)
        have h2 : HasFDerivAt H _ ζ := this
        rw [h2.fderiv]; simp
      have hp := pompeiu H hH R (fun ζ hζ => by
        simp only [H, K]
        rw [h0 _ (far z0 (Metric.mem_ball_self one_pos) ζ hζ), zero_mul])
      have : ∀ ζ : ℂ, G' z0 ζ 1 + Complex.I * G' z0 ζ Complex.I = -(Real.pi : ℂ)⁻¹ *
          ((fderiv ℝ H ζ 1 + Complex.I * fderiv ℝ H ζ Complex.I) / ζ) := by
        intro ζ
        rw [hHd, hHd]
        simp only [G', smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, hKd, smul_eq_mul, mul_inv, div_eq_mul_inv]
        simp only [zero_sub, map_neg, map_zero, sub_zero, map_one, Complex.conj_I]
        ring_nf
        simp only [Complex.I_sq]
        ring
      simp only [this]
      rw [integral_const_mul, hp]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have hH0 : H 0 = g z0 := by simp [H, K, E]
      rw [hH0]; field_simp
  · exact hG'm
  · exact ae_of_all _ hGb
  · refine ae_of_all _ fun ζ z hz => ?_
    have h1 := ((hK.differentiable (by simp) (z, ζ)).hasFDerivAt).comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z ζ)
    have h2 := h1.mul_const ((Real.pi * ζ : ℂ)⁻¹)
    exact h2


lemma T_repr (t : ℝ) (ht : 0 < t) (κ : Cb) (g : ℂ → ℂ) (h : ∀ z, κ z = Wt t z * g z) (z : ℂ) :
    T t ht κ z = Wt t z * ∫ ζ : ℂ, g (z - ζ) *
      (Complex.exp (t * ((starRingEnd ℂ) z * ζ - ζ * (starRingEnd ℂ) ζ)) / (Real.pi * ζ)) := by
  rw [T_apply, ← integral_const_mul]
  congr 1; funext ζ
  rw [h, ← mul_assoc, ker_Wt]; ring

lemma conj_Wt (t : ℝ) (z : ℂ) : (starRingEnd ℂ) (Wt t z : ℂ) = Wt t z := Complex.conj_ofReal _

lemma q_scale (c : ℝ) (u v w : ℂ) : q (c * u) (c * v) * (starRingEnd ℂ) (c * w) =
    c ^ 3 * (q u v * (starRingEnd ℂ) w) := by
  unfold q; simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]; ring

lemma q_contDiff {u v : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun z => q (u z) (v z)) := by
  have hcj : ContDiff ℝ ∞ (fun z : ℂ => (starRingEnd ℂ) z) := Complex.conjCLE.contDiff
  unfold q
  exact ContDiff.const_smul (1 / 2 : ℝ) ((hu.mul (hcj.comp hu)).add (hv.mul (hcj.comp hv)))

/-- Perturbation of a spinor in the direction of a given family of functions `β t`. -/
theorem spinor_family_gen (a0 b0 : ℂ → ℂ) (r1 r2 : ℝ) (hr1 : 0 < r1) (hr : r1 < r2)
    (ha : ContDiffOn ℝ ∞ a0 (Metric.ball 0 r2)) (hb : ContDiffOn ℝ ∞ b0 (Metric.ball 0 r2))
    (pa : ∀ z ∈ Metric.ball (0 : ℂ) r1, dbar a0 z = 2 * (q (a0 z) (b0 z) * (starRingEnd ℂ) (b0 z)))
    (pb : ∀ z ∈ Metric.ball (0 : ℂ) r1,
      dbar b0 z = -(2 * (q (a0 z) (b0 z) * (starRingEnd ℂ) (a0 z))))
    (β : ℝ → ℂ → ℂ) (hβs : ∀ t, ContDiff ℝ ∞ (β t)) (hβd : ∀ t z, dbar (β t) z = 0)
    (hβ1 : ∀ t, 0 < t → ∀ z, Wt t z * ‖β t z‖ ≤ 1) :
    ∃ t > 0, ∃ δ > 0, ∃ u v : ℝ → ℂ → ℂ,
      (∀ z ∈ Metric.ball (0 : ℂ) r1, u 0 z = a0 z ∧ v 0 z = b0 z) ∧
      ∀ ε, |ε| < δ →
        (∀ z, ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => (u p.2 p.1, v p.2 p.1)) (z, ε)) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) r1,
          dbar (u ε) z = 2 * (q (u ε z) (v ε z) * (starRingEnd ℂ) (v ε z)) ∧
          dbar (v ε) z = -(2 * (q (u ε z) (v ε z) * (starRingEnd ℂ) (u ε z)))) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) r1, Wt t z * ‖u ε z - a0 z‖ ≤ |ε| / 9 ∧
          Wt t z * ‖v ε z - b0 z - ε * β t z‖ ≤ |ε| / 9 := by
  -- cut-offs
  set rm := (r1 + r2) / 2 with hrm
  let χ : ContDiffBump (0 : ℂ) := ⟨r1, rm, hr1, by linarith⟩
  have χ1 : ∀ z ∈ Metric.ball (0 : ℂ) r1, χ z = 1 := fun z hz =>
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  have χ0 : ∀ z : ℂ, rm < ‖z‖ → χ z = 0 := fun z hz =>
    χ.zero_of_le_dist (by simpa using hz.le)
  have χs : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have cut : ∀ f : ℂ → ℂ, ContDiffOn ℝ ∞ f (Metric.ball 0 r2) → Cut rm (fun z => χ z * f z) := by
    intro f hf
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, fun z hz => by simp [χ0 z hz]⟩
    by_cases hz : ‖z‖ < r2
    · exact χs.contDiffAt.mul (hf.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hz)))
    · have hz' : rm < ‖z‖ := by linarith [not_lt.1 hz]
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz')] with w hw
      simp [χ0 w hw]
  have hcX : Cut rm (fun z => (χ z : ℂ)) := ⟨χs, fun z hz => by simp [χ0 z hz]⟩
  have hcA := cut a0 ha
  have hcB := cut b0 hb
  have bdd : ∀ f : ℂ → ℂ, Cut rm f → ∃ C, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C := by
    intro f hf
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) rm).exists_bound_of_continuousOn
      hf.1.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
    by_cases hz : ‖z‖ ≤ rm
    · exact (hC z (by simpa using hz)).trans (le_max_left _ _)
    · rw [hf.2 z (not_le.1 hz)]; simp
  obtain ⟨CA, hCA0, hCA⟩ := bdd _ hcA
  obtain ⟨CB, hCB0, hCB⟩ := bdd _ hcB
  set M := 4 * (CA + CB) ^ 2 + 1 with hM
  have hMpos : 0 < M := by positivity
  obtain ⟨t, ht, hT⟩ := T_small (1 / (120 * M)) (by positivity)
  have hcE := cut (β t) (hβs t).contDiffOn
  let D : Dat := ⟨rm, _, _, _, _, hcA, hcB, hcX, hcE, t, ht⟩
  have hX1 : ∀ z, ‖D.X z‖ ≤ 1 := by
    intro z
    change ‖((χ z : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
  have hbb : ∀ z, ‖D.X z‖ * (max ‖D.A0 z‖ ‖D.B0 z‖) ^ 2 ≤ M / 4 := by
    intro z
    have h1 : max ‖D.A0 z‖ ‖D.B0 z‖ ≤ CA + CB :=
      max_le ((hCA z).trans (by linarith)) ((hCB z).trans (by linarith))
    have h2 := pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) h1 2
    have h3 := mul_le_mul (hX1 z) h2 (by positivity) zero_le_one
    linarith
  have hE1 : ∀ z, Wt D.t z * ‖D.E z‖ ≤ 1 := by
    intro z
    change Wt t z * ‖((χ z : ℝ) : ℂ) * β t z‖ ≤ 1
    have hw : 0 ≤ Wt t z := by unfold Wt; positivity
    have h1 : ‖((χ z : ℝ) : ℂ)‖ ≤ 1 := hX1 z
    rw [norm_mul]
    calc Wt t z * (‖((χ z : ℝ) : ℂ)‖ * ‖β t z‖) ≤ Wt t z * (1 * ‖β t z‖) := by gcongr
      _ ≤ 1 := by rw [one_mul]; exact hβ1 t ht z
  obtain ⟨σ, δ, hδ, hσ0, hG, hder, hsm⟩ := D.exists_sol M hMpos hbb hE1 hT
  have hWn : ∀ z, (Wt t z : ℂ) ≠ 0 := Wt_ne t
  let u : ℝ → ℂ → ℂ := fun ε z => (Wt t z : ℂ)⁻¹ * (σ ε).1 z
  let v : ℝ → ℂ → ℂ := fun ε z => (Wt t z : ℂ)⁻¹ * (σ ε).2 z
  have hu : ∀ ε z, (σ ε).1 z = Wt t z * u ε z := fun ε z => by
    simp only [u]; rw [mul_inv_cancel_left₀ (hWn z)]
  have hv : ∀ ε z, (σ ε).2 z = Wt t z * v ε z := fun ε z => by
    simp only [v]; rw [mul_inv_cancel_left₀ (hWn z)]
  have hjoint : ∀ ε, |ε| < δ → ∀ z,
      ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => (u p.2 p.1, v p.2 p.1)) (z, ε) := by
    intro ε hε z
    have h1 := hsm z ε hε
    have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => (Wt t p.1 : ℂ)⁻¹) (z, ε) :=
      (((Wt_contDiff t).inv hWn).comp contDiff_fst).contDiffAt
    exact (h2.mul h1.fst).prodMk (h2.mul h1.snd)
  refine ⟨t, ht, δ, hδ, u, v, ?_, fun ε hε => ⟨hjoint ε hε, ?_, ?_⟩⟩
  · intro z hz
    have hc := χ1 z hz
    simp only [u, v, hσ0]
    rw [Dat.ψ0_fst, Dat.ψ0_snd]
    change (Wt t z : ℂ)⁻¹ * (Wt t z * (χ z * a0 z)) = a0 z ∧
      (Wt t z : ℂ)⁻¹ * (Wt t z * (χ z * b0 z)) = b0 z
    rw [hc, inv_mul_cancel_left₀ (hWn z), inv_mul_cancel_left₀ (hWn z)]; simp
  · intro z hz
    have hj2 : ContDiff ℝ ∞ (fun z : ℂ => (z, ε)) := contDiff_id.prodMk contDiff_const
    have us : ContDiff ℝ ∞ (u ε) := contDiff_iff_contDiffAt.2 fun w =>
      (ContDiffAt.comp (g := fun p : ℂ × ℝ => (u p.2 p.1, v p.2 p.1)) w (hjoint ε hε w)
        hj2.contDiffAt).fst
    have vs : ContDiff ℝ ∞ (v ε) := contDiff_iff_contDiffAt.2 fun w =>
      (ContDiffAt.comp (g := fun p : ℂ × ℝ => (u p.2 p.1, v p.2 p.1)) w (hjoint ε hε w)
        hj2.contDiffAt).snd
    have hcj : ContDiff ℝ ∞ (fun z : ℂ => (starRingEnd ℂ) z) := Complex.conjCLE.contDiff
    let g1 : ℂ → ℂ := fun w => χ w * (q (u ε w) (v ε w) * (starRingEnd ℂ) (v ε w)
      - q (D.A0 w) (D.B0 w) * (starRingEnd ℂ) (D.B0 w))
    let g2 : ℂ → ℂ := fun w => χ w * (-(q (u ε w) (v ε w) * (starRingEnd ℂ) (u ε w))
      + q (D.A0 w) (D.B0 w) * (starRingEnd ℂ) (D.A0 w))
    have g1s : ContDiff ℝ ∞ g1 := χs.mul (((q_contDiff us vs).mul (hcj.comp vs)).sub
      ((q_contDiff hcA.1 hcB.1).mul (hcj.comp hcB.1)))
    have g2s : ContDiff ℝ ∞ g2 := χs.mul ((((q_contDiff us vs).mul (hcj.comp us)).neg).add
      ((q_contDiff hcA.1 hcB.1).mul (hcj.comp hcA.1)))
    have g10 : ∀ w, rm < ‖w‖ → g1 w = 0 := fun w hw => by simp [g1, χ0 w hw]
    have g20 : ∀ w, rm < ‖w‖ → g2 w = 0 := fun w hw => by simp [g2, χ0 w hw]
    have κ1 : ∀ w, (D.C 0 * (N1 (σ ε) - N1 (D.ψ 0))) w = Wt t w * g1 w := by
      intro w
      simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, BoundedContinuousFunction.coe_sub,
        Pi.sub_apply, N1_apply]
      rw [hu, hv, Dat.C0_apply, Dat.ψ0_fst, Dat.ψ0_snd]
      change (χ w : ℂ) * ((Wt t w : ℂ)⁻¹ * (Wt t w : ℂ)⁻¹) * (q (Wt t w * u ε w) (Wt t w * v ε w) *
        (starRingEnd ℂ) (Wt t w * v ε w) - q (Wt t w * D.A0 w) (Wt t w * D.B0 w) *
        (starRingEnd ℂ) (Wt t w * D.B0 w)) = _
      rw [q_scale, q_scale]; have := hWn w; simp only [g1]; field_simp
    have κ2 : ∀ w, (D.C 0 * (N2 (σ ε) - N2 (D.ψ 0))) w = Wt t w * g2 w := by
      intro w
      simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, BoundedContinuousFunction.coe_sub,
        Pi.sub_apply, N2_apply]
      rw [hu, hv, Dat.C0_apply, Dat.ψ0_fst, Dat.ψ0_snd]
      change (χ w : ℂ) * ((Wt t w : ℂ)⁻¹ * (Wt t w : ℂ)⁻¹) * (-(q (Wt t w * u ε w) (Wt t w * v ε w) *
        (starRingEnd ℂ) (Wt t w * u ε w)) - -(q (Wt t w * D.A0 w) (Wt t w * D.B0 w) *
        (starRingEnd ℂ) (Wt t w * D.A0 w))) = _
      rw [q_scale, q_scale]; have := hWn w; simp only [g2]; field_simp; ring
    have hGe := hG ε hε
    have hG1 : ∀ w, (σ ε).1 w - (D.ψ 0).1 w - (T t ht (D.C 0 * (N1 (σ ε) - N1 (D.ψ 0)))) w = 0 := by
      intro w
      have := congrArg (fun x : Cb × Cb => x.1 w) hGe
      simpa [Dat.G] using this
    have hG2 : ∀ w, (σ ε).2 w - (D.ψ 0).2 w - ε * D.ψ1 0 w
        - (T t ht (D.C 0 * (N2 (σ ε) - N2 (D.ψ 0)))) w = 0 := by
      intro w
      have := congrArg (fun x : Cb × Cb => x.2 w) hGe
      simpa [Dat.G] using this
    have ru : u ε = fun w => D.A0 w + ∫ ζ : ℂ, g1 (w - ζ) *
        (Complex.exp (t * ((starRingEnd ℂ) w * ζ - ζ * (starRingEnd ℂ) ζ)) / (Real.pi * ζ)) := by
      funext w
      have h := hG1 w
      rw [T_repr t ht _ g1 κ1, hu, Dat.ψ0_fst] at h
      apply mul_left_cancel₀ (hWn w)
      linear_combination h
    have rv : v ε = fun w => D.B0 w + ε * D.E w + ∫ ζ : ℂ, g2 (w - ζ) *
        (Complex.exp (t * ((starRingEnd ℂ) w * ζ - ζ * (starRingEnd ℂ) ζ)) / (Real.pi * ζ)) := by
      funext w
      have h := hG2 w
      rw [T_repr t ht _ g2 κ2, hv, Dat.ψ0_snd, Dat.ψ10_apply] at h
      apply mul_left_cancel₀ (hWn w)
      linear_combination h
    obtain ⟨L1, hL1, eL1⟩ := dbar_S t g1 (g1s.of_le (by simp)) rm g10 z
    obtain ⟨L2, hL2, eL2⟩ := dbar_S t g2 (g2s.of_le (by simp)) rm g20 z
    have hnear : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball (0 : ℂ) r1 := Metric.isOpen_ball.mem_nhds hz
    have dA : fderiv ℝ D.A0 z = fderiv ℝ a0 z := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hnear] with w hw
      change (χ w : ℂ) * a0 w = a0 w; rw [χ1 w hw]; simp
    have dB : fderiv ℝ D.B0 z = fderiv ℝ b0 z := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hnear] with w hw
      change (χ w : ℂ) * b0 w = b0 w; rw [χ1 w hw]; simp
    have dX : fderiv ℝ D.E z = fderiv ℝ (β t) z := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hnear] with w hw
      change (χ w : ℂ) * β t w = β t w; rw [χ1 w hw]; simp
    have eA : D.A0 z = a0 z := by change (χ z : ℂ) * a0 z = a0 z; rw [χ1 z hz]; simp
    have eB : D.B0 z = b0 z := by change (χ z : ℂ) * b0 z = b0 z; rw [χ1 z hz]; simp
    have hdA := (hcA.1.differentiable (by simp) z).hasFDerivAt
    have hdB := (hcB.1.differentiable (by simp) z).hasFDerivAt
    have hdX := (hcE.1.differentiable (by simp) z).hasFDerivAt
    have fu : fderiv ℝ (u ε) z = fderiv ℝ D.A0 z + L1 := by
      rw [ru]; exact (hdA.add hL1).fderiv
    have fv : fderiv ℝ (v ε) z = fderiv ℝ D.B0 z + (ε : ℂ) • fderiv ℝ D.E z + L2 := by
      rw [rv]; exact ((hdB.add (hdX.const_mul (ε : ℂ))).add hL2).fderiv
    have pa' := pa z hz
    have pb' := pb z hz
    have pe' := hβd t z
    unfold dbar at pa' pb' pe' ⊢
    have eg1 : g1 z = q (u ε z) (v ε z) * (starRingEnd ℂ) (v ε z)
      - q (a0 z) (b0 z) * (starRingEnd ℂ) (b0 z) := by
      simp only [g1]; rw [eA, eB, χ1 z hz]; simp
    have eg2 : g2 z = -(q (u ε z) (v ε z) * (starRingEnd ℂ) (u ε z))
      + q (a0 z) (b0 z) * (starRingEnd ℂ) (a0 z) := by
      simp only [g2]; rw [eA, eB, χ1 z hz]; simp
    rw [eg1] at eL1
    rw [eg2] at eL2
    constructor
    · rw [fu, dA]; simp only [add_apply]
      linear_combination pa' + eL1
    · rw [fv, dB, dX]; simp only [add_apply, smul_apply, smul_eq_mul]
      linear_combination pb' + eL2 + (ε : ℂ) * pe'
  · intro z hz
    have h1 := hder ε hε
    have hw : 0 ≤ Wt t z := by unfold Wt; positivity
    have nw : ‖(Wt t z : ℂ)‖ = Wt t z := by rw [Complex.norm_real, Real.norm_of_nonneg hw]
    have h2 : ‖(σ ε - D.ψ 0 - ε • ((0 : Cb), D.ψ1 0)).1 z‖ ≤ |ε| / 9 :=
      ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans (norm_fst_le _)).trans h1
    have h3 : ‖(σ ε - D.ψ 0 - ε • ((0 : Cb), D.ψ1 0)).2 z‖ ≤ |ε| / 9 :=
      ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans (norm_snd_le _)).trans h1
    have e1 : (σ ε - D.ψ 0 - ε • ((0 : Cb), D.ψ1 0)).1 z = Wt t z * (u ε z - a0 z) := by
      change (σ ε).1 z - (D.ψ 0).1 z - (ε : ℂ) * 0 = _
      rw [hu, Dat.ψ0_fst]
      change (Wt t z : ℂ) * u ε z - Wt t z * (χ z * a0 z) - ε * 0 = _
      rw [χ1 z hz]; push_cast; ring
    have e2 : (σ ε - D.ψ 0 - ε • ((0 : Cb), D.ψ1 0)).2 z =
        Wt t z * (v ε z - b0 z - ε * β t z) := by
      change (σ ε).2 z - (D.ψ 0).2 z - (ε : ℂ) * D.ψ1 0 z = _
      rw [hv, Dat.ψ0_snd, Dat.ψ10_apply]
      change (Wt t z : ℂ) * v ε z - Wt t z * (χ z * b0 z) - ε * (Wt t z * (χ z * β t z)) = _
      rw [χ1 z hz]; push_cast; ring
    rw [e1, norm_mul, nw] at h2
    rw [e2, norm_mul, nw] at h3
    exact ⟨h2, h3⟩

/-! ### Geometry of the immersion attached to a spinor -/

noncomputable def bas (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)

noncomputable def mm : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).comp (ContinuousLinearMap.mul ℝ ℂ)

@[simp] lemma mm_apply (P v : ℂ) : mm P v = (P * v).re := rfl

noncomputable def sr (i : Fin 3) : (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] E3) :=
  (ContinuousLinearMap.smulRightL ℝ ℂ E3).flip (bas i)

/-- vector-valued one-form with complex coefficients -/
noncomputable def Fo : (ℂ × ℂ × ℂ) →L[ℝ] (ℂ →L[ℝ] E3) :=
  (sr 0).comp (mm.comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))) +
  (sr 1).comp (mm.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
    (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)))) +
  (sr 2).comp (mm.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))))

noncomputable def fo (P1 P2 P3 : ℂ) : ℂ →L[ℝ] E3 := Fo (P1, P2, P3)

lemma fo_apply (P1 P2 P3 v : ℂ) :
    fo P1 P2 P3 v = WithLp.toLp 2 ![(P1 * v).re, (P2 * v).re, (P3 * v).re] := by
  ext i; fin_cases i <;> simp [fo, Fo, sr, bas]

noncomputable def om (a b : ℂ) : ℂ →L[ℝ] E3 :=
  fo (a ^ 2 - b ^ 2) (Complex.I * (a ^ 2 + b ^ 2)) (2 * a * b)

noncomputable def omd (a b a' b' : ℂ) : ℂ →L[ℝ] E3 :=
  fo (2 * a * a' - 2 * b * b') (Complex.I * (2 * a * a' + 2 * b * b')) (2 * (a' * b + a * b'))

lemma om_contDiff : ContDiff ℝ ∞ (fun p : ℂ × ℂ => om p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : ℂ × ℂ => ((p.1 ^ 2 - p.2 ^ 2,
      Complex.I * (p.1 ^ 2 + p.2 ^ 2), 2 * p.1 * p.2) : ℂ × ℂ × ℂ)) :=
    ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).prodMk
    ((contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).prodMk
      ((contDiff_const.mul contDiff_fst).mul contDiff_snd))
  exact Fo.contDiff.comp h

lemma om_deriv {a b : ℂ → ℂ} {A B : ℂ →L[ℝ] ℂ} {z : ℂ} (ha : HasFDerivAt a A z)
    (hb : HasFDerivAt b B z) : ∃ L : ℂ →L[ℝ] (ℂ →L[ℝ] E3),
      HasFDerivAt (fun z => om (a z) (b z)) L z ∧ ∀ v, L v = omd (a z) (b z) (A v) (B v) := by
  have h1 := (ha.pow 2).sub (hb.pow 2)
  have h2 := ((ha.pow 2).add (hb.pow 2)).const_mul Complex.I
  have h3 := (ha.const_mul 2).mul hb
  refine ⟨_, Fo.hasFDerivAt.comp z (h1.prodMk (h2.prodMk h3)), fun v => ?_⟩
  unfold omd fo
  rw [ContinuousLinearMap.comp_apply]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

lemma in3 (x y : E3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

lemma cr_apply (u v : E3) : cross u v = WithLp.toLp 2
    ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := by
  unfold cross; rw [_root_.cross_apply]

lemma norm_eq_of_inner {x : E3} {c : ℝ} (hc : 0 ≤ c) (h : inner ℝ x x = c ^ 2) : ‖x‖ = c := by
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) hc two_ne_zero).1 h

/-- squared length of a spinor -/
noncomputable def V (a b : ℂ) : ℝ := Complex.normSq a + Complex.normSq b

noncomputable def nu (a b : ℂ) : E3 := WithLp.toLp 2
  ![2 * (a * (starRingEnd ℂ) b).re, -2 * (a * (starRingEnd ℂ) b).im,
    -(Complex.normSq a - Complex.normSq b)]

lemma om_cross (a b : ℂ) : cross (om a b 1) (om a b Complex.I) = V a b • nu a b := by
  rw [cr_apply, om, fo_apply, fo_apply]
  ext i
  fin_cases i <;> simp [V, nu, Complex.normSq_apply, pow_two] <;> ring

lemma om_inner (a b v w : ℂ) : inner ℝ (om a b v) (om a b w) =
    V a b ^ 2 * (v * (starRingEnd ℂ) w).re := by
  rw [in3, om, fo_apply, fo_apply]
  simp [V, Complex.normSq_apply, pow_two]; ring

lemma nu_inner (a b : ℂ) : inner ℝ (nu a b) (nu a b) = V a b ^ 2 := by
  rw [in3]; simp [V, nu, Complex.normSq_apply, pow_two]; ring

lemma V_nonneg (a b : ℂ) : 0 ≤ V a b := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

lemma V_pos {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < V a b := by
  unfold V
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 h) (Complex.normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.2 h)

lemma om_norm (a b v : ℂ) : ‖om a b v‖ = V a b * ‖v‖ := by
  refine norm_eq_of_inner (mul_nonneg (V_nonneg _ _) (norm_nonneg _)) ?_
  rw [om_inner, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]; ring

lemma om_injective {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : Function.Injective (om a b) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 := om_norm a b v
  rw [hv, norm_zero] at h1
  have := V_pos h
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · linarith
  · exact norm_eq_zero.1 h2

lemma lap (a b a1 aI b1 bI : ℂ) (h1 : a1 + Complex.I * aI = 2 * (q a b * (starRingEnd ℂ) b))
    (h2 : b1 + Complex.I * bI = -(2 * (q a b * (starRingEnd ℂ) a))) :
    omd a b a1 b1 1 + omd a b aI bI Complex.I = (2 * V a b) • nu a b := by
  have k1 : aI = Complex.I * (a1 - 2 * (q a b * (starRingEnd ℂ) b)) := by
    linear_combination (-Complex.I) * h1 + aI * Complex.I_sq
  have k2 : bI = Complex.I * (b1 + 2 * (q a b * (starRingEnd ℂ) a)) := by
    linear_combination (-Complex.I) * h2 + bI * Complex.I_sq
  rw [k1, k2, omd, omd, fo_apply, fo_apply]
  ext i
  fin_cases i <;> simp [V, nu, q, Complex.normSq_apply] <;> ring

lemma mc_abstract (fx fy fxx fxy fyy n : E3) (E : ℝ) (hE : E ≠ 0) (h1 : inner ℝ fx fx = E)
    (h2 : inner ℝ fy fy = E) (h3 : inner ℝ fx fy = 0) (h4 : inner ℝ (fxx + fyy) n = 2 * E) :
    (inner ℝ fx fx * inner ℝ fyy n - 2 * inner ℝ fx fy * inner ℝ fxy n
      + inner ℝ fy fy * inner ℝ fxx n) / (2 * (inner ℝ fx fx * inner ℝ fy fy
        - inner ℝ fx fy ^ 2)) = 1 := by
  rw [inner_add_left] at h4
  rw [h1, h2, h3, div_eq_one_iff_eq (by simpa using hE)]
  linear_combination E * h4

lemma disc_unique : UniqueDiffOn ℝ disc :=
  uniqueDiffOn_convex (convex_closedBall 0 1) (by
    rw [disc, interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)

/-- `C^∞` up to the boundary. The statement only asks for `C²`; see `SmoothOnDisc.c2`. -/
def SmoothOnDisc (f : ℂ → E3) : Prop := ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f disc

/-- the regularity of the statement follows from smoothness -/
lemma SmoothOnDisc.c2 {f : ℂ → E3} (h : SmoothOnDisc f) : ContDiffOn ℝ 2 f disc :=
  contDiffOn_infty.1 h 2

/-- `f` is a primitive of the one-form of the spinor `(a, b)` near the closed disc. -/
structure Prim (r : ℝ) (a b : ℂ → ℂ) (f : ℂ → E3) : Prop where
  hr : 1 < r
  ha : ContDiffOn ℝ ∞ a (Metric.ball 0 r)
  hb : ContDiffOn ℝ ∞ b (Metric.ball 0 r)
  hf : ∀ z ∈ Metric.ball (0 : ℂ) r, HasFDerivAt f (om (a z) (b z)) z
  f0 : f 0 = 0

namespace Prim
variable {r : ℝ} {a b : ℂ → ℂ} {f : ℂ → E3}

lemma mem (h : Prim r a b f) {z : ℂ} (hz : z ∈ disc) : z ∈ Metric.ball (0 : ℂ) r :=
  Metric.closedBall_subset_ball h.hr hz

lemma da (h : Prim r a b f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    HasFDerivAt a (fderiv ℝ a z) z :=
  ((h.ha.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt

lemma db (h : Prim r a b f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    HasFDerivAt b (fderiv ℝ b z) z :=
  ((h.hb.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt

lemma smooth (h : Prim r a b f) : SmoothOnDisc f := by
  have h1 : ContDiffOn ℝ ∞ f (Metric.ball 0 r) := by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun z hz => (h.hf z hz).differentiableAt.differentiableWithinAt, ?_⟩
    have h3 : ContDiffOn ℝ ∞ (fun z => (a z, b z)) (Metric.ball 0 r) := h.ha.prodMk h.hb
    have h4 : ContDiffOn ℝ ∞ ((fun p : ℂ × ℂ => om p.1 p.2) ∘ fun z => (a z, b z))
        (Metric.ball 0 r) := om_contDiff.comp_contDiffOn h3
    have h2 : ContDiffOn ℝ ∞ (fun z => om (a z) (b z)) (Metric.ball 0 r) := h4
    exact h2.congr fun z hz => (h.hf z hz).fderiv
  exact h1.mono fun z hz => h.mem hz

lemma fw (h : Prim r a b f) {z : ℂ} (hz : z ∈ disc) :
    fderivWithin ℝ f disc z = om (a z) (b z) :=
  (h.hf z (h.mem hz)).hasFDerivWithinAt.fderivWithin (disc_unique z hz)

lemma d2_eq (h : Prim r a b f) {z : ℂ} (hz : z ∈ disc) (v w : ℂ) :
    d2 f v w z = omd (a z) (b z) (fderiv ℝ a z v) (fderiv ℝ b z v) w := by
  obtain ⟨L, hL, eL⟩ := om_deriv (h.da (h.mem hz)) (h.db (h.mem hz))
  have h1 : fderivWithin ℝ (fderivWithin ℝ f disc) disc z = L := by
    rw [fderivWithin_congr (fun w hw => h.fw hw) (h.fw hz)]
    exact hL.hasFDerivWithinAt.fderivWithin (disc_unique z hz)
  unfold d2
  rw [iteratedFDerivWithin_two_apply _ disc_unique hz, h1]
  simp [eL]

lemma immersed (h : Prim r a b f) {z : ℂ} (hz : z ∈ disc) (hs : a z ≠ 0 ∨ b z ≠ 0) :
    ImmersedAt f z := by
  unfold ImmersedAt; rw [h.fw hz]; exact om_injective hs

lemma mean (h : Prim r a b f) {z : ℂ} (hz : z ∈ disc) (hs : a z ≠ 0 ∨ b z ≠ 0)
    (h1 : dbar a z = 2 * (q (a z) (b z) * (starRingEnd ℂ) (b z)))
    (h2 : dbar b z = -(2 * (q (a z) (b z) * (starRingEnd ℂ) (a z)))) :
    meanCurvature f z = 1 := by
  have hV := V_pos hs
  have hn : unitNormal f z = (V (a z) (b z))⁻¹ • nu (a z) (b z) := by
    unfold unitNormal d1
    rw [h.fw hz, om_cross]
    have : ‖V (a z) (b z) • nu (a z) (b z)‖ = V (a z) (b z) ^ 2 := by
      refine norm_eq_of_inner (by positivity) ?_
      rw [real_inner_smul_left, real_inner_smul_right, nu_inner]; ring
    rw [this, smul_smul]; congr 1; field_simp
  unfold meanCurvature
  refine mc_abstract _ _ _ _ _ _ (V (a z) (b z) ^ 2) (by positivity) ?_ ?_ ?_ ?_
  · unfold d1; rw [h.fw hz, om_inner]; simp
  · unfold d1; rw [h.fw hz, om_inner]; simp
  · unfold d1; rw [h.fw hz, om_inner]; simp
  · rw [h.d2_eq hz, h.d2_eq hz, hn, lap _ _ _ _ _ _ h1 h2, real_inner_smul_left,
      real_inner_smul_right, nu_inner]
    field_simp

end Prim

theorem exists_prim (r : ℝ) (hr : 1 < r) (a b : ℂ → ℂ)
    (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 r)) (hb : ContDiffOn ℝ ∞ b (Metric.ball 0 r))
    (h1 : ∀ z ∈ Metric.ball (0 : ℂ) r, dbar a z = 2 * (q (a z) (b z) * (starRingEnd ℂ) (b z)))
    (h2 : ∀ z ∈ Metric.ball (0 : ℂ) r,
      dbar b z = -(2 * (q (a z) (b z) * (starRingEnd ℂ) (a z)))) :
    ∃ f, Prim r a b f := by
  have dA : ∀ z ∈ Metric.ball (0 : ℂ) r, HasFDerivAt a (fderiv ℝ a z) z := fun z hz =>
    ((ha.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have dB : ∀ z ∈ Metric.ball (0 : ℂ) r, HasFDerivAt b (fderiv ℝ b z) z := fun z hz =>
    ((hb.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have w1 : DifferentiableOn ℝ (fun z => om (a z) (b z)) (Metric.ball (0 : ℂ) r) := fun z hz => by
    obtain ⟨L, hL, -⟩ := om_deriv (dA z hz) (dB z hz)
    exact hL.differentiableAt.differentiableWithinAt
  obtain ⟨f, hf⟩ := (convex_ball (0 : ℂ) r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball w1 (fun z hz x y => by
      obtain ⟨L, hL, eL⟩ := om_deriv (dA z hz) (dB z hz)
      rw [hL.fderiv, eL, eL]
      have e1 := h1 z hz
      have e2 := h2 z hz
      unfold dbar at e1 e2
      have lin : ∀ (A : ℂ →L[ℝ] ℂ) (v : ℂ), A v = v.re * A 1 + v.im * A Complex.I := by
        intro A v
        have : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
        conv_lhs => rw [this]
        rw [map_add, map_smul, map_smul]; simp
      rw [lin (fderiv ℝ a z) x, lin (fderiv ℝ b z) x, lin (fderiv ℝ a z) y, lin (fderiv ℝ b z) y]
      set a1 := fderiv ℝ a z 1
      set aI := fderiv ℝ a z Complex.I
      set b1 := fderiv ℝ b z 1
      set bI := fderiv ℝ b z Complex.I
      have k1 : aI = Complex.I * (a1 - 2 * (q (a z) (b z) * (starRingEnd ℂ) (b z))) := by
        linear_combination (-Complex.I) * e1 + aI * Complex.I_sq
      have k2 : bI = Complex.I * (b1 + 2 * (q (a z) (b z) * (starRingEnd ℂ) (a z))) := by
        linear_combination (-Complex.I) * e2 + bI * Complex.I_sq
      rw [k1, k2, omd, omd, fo_apply, fo_apply]
      ext i
      fin_cases i <;> simp [q] <;> ring)
  refine ⟨fun z => f z - f 0, hr, ha, hb, fun z hz => (hf z hz).sub_const _, by simp⟩

lemma poly1 (X : ℝ) (h1 : -1 ≤ X) (h2 : X ≤ 1) : 0 ≤ (47 / 125 : ℝ) * X ^ 0 + (-279 / 250 : ℝ) * X ^ 1 + (36 / 125 : ℝ) * X ^ 2 + (156 / 125 : ℝ) * X ^ 3 + (-12 / 125 : ℝ) * X ^ 4 + (-84 / 125 : ℝ) * X ^ 5 := by
  have key : ∀ u v : ℝ, u ≤ X → X ≤ v → 0 ≤ X - u ∧ 0 ≤ v - X := fun u v a b => ⟨by linarith, by linarith⟩
  rcases le_total X (0 / 1 : ℝ) with h | h
  · obtain ⟨k1, k2⟩ := key (-1 / 1 : ℝ) (0 / 1 : ℝ) (by linarith) (by linarith)
    have e : (47 / 125 : ℝ) * X ^ 0 + (-279 / 250 : ℝ) * X ^ 1 + (36 / 125 : ℝ) * X ^ 2 + (156 / 125 : ℝ) * X ^ 3 + (-12 / 125 : ℝ) * X ^ 4 + (-84 / 125 : ℝ) * X ^ 5 = (277 / 250 : ℝ) * ((X - (-1 / 1 : ℝ)) ^ 0 * ((0 / 1 : ℝ) - X) ^ 5) + (577 / 125 : ℝ) * ((X - (-1 / 1 : ℝ)) ^ 1 * ((0 / 1 : ℝ) - X) ^ 4) + (1259 / 125 : ℝ) * ((X - (-1 / 1 : ℝ)) ^ 2 * ((0 / 1 : ℝ) - X) ^ 3) + (1064 / 125 : ℝ) * ((X - (-1 / 1 : ℝ)) ^ 3 * ((0 / 1 : ℝ) - X) ^ 2) + (749 / 250 : ℝ) * ((X - (-1 / 1 : ℝ)) ^ 4 * ((0 / 1 : ℝ) - X) ^ 1) + (47 / 125 : ℝ) * ((X - (-1 / 1 : ℝ)) ^ 5 * ((0 / 1 : ℝ) - X) ^ 0) := by ring
    rw [e]; positivity
  · skip
    rcases le_total X (1 / 2 : ℝ) with h | h
    · obtain ⟨k1, k2⟩ := key (0 / 1 : ℝ) (1 / 2 : ℝ) (by linarith) (by linarith)
      have e : (47 / 125 : ℝ) * X ^ 0 + (-279 / 250 : ℝ) * X ^ 1 + (36 / 125 : ℝ) * X ^ 2 + (156 / 125 : ℝ) * X ^ 3 + (-12 / 125 : ℝ) * X ^ 4 + (-84 / 125 : ℝ) * X ^ 5 = (1504 / 125 : ℝ) * ((X - (0 / 1 : ℝ)) ^ 0 * ((1 / 2 : ℝ) - X) ^ 5) + (5288 / 125 : ℝ) * ((X - (0 / 1 : ℝ)) ^ 1 * ((1 / 2 : ℝ) - X) ^ 4) + (256 / 5 : ℝ) * ((X - (0 / 1 : ℝ)) ^ 2 * ((1 / 2 : ℝ) - X) ^ 3) + (3136 / 125 : ℝ) * ((X - (0 / 1 : ℝ)) ^ 3 * ((1 / 2 : ℝ) - X) ^ 2) + (136 / 25 : ℝ) * ((X - (0 / 1 : ℝ)) ^ 4 * ((1 / 2 : ℝ) - X) ^ 1) + (76 / 125 : ℝ) * ((X - (0 / 1 : ℝ)) ^ 5 * ((1 / 2 : ℝ) - X) ^ 0) := by ring
      rw [e]; positivity
    · skip
      obtain ⟨k1, k2⟩ := key (1 / 2 : ℝ) (1 / 1 : ℝ) (by linarith) (by linarith)
      have e : (47 / 125 : ℝ) * X ^ 0 + (-279 / 250 : ℝ) * X ^ 1 + (36 / 125 : ℝ) * X ^ 2 + (156 / 125 : ℝ) * X ^ 3 + (-12 / 125 : ℝ) * X ^ 4 + (-84 / 125 : ℝ) * X ^ 5 = (76 / 125 : ℝ) * ((X - (1 / 2 : ℝ)) ^ 0 * ((1 / 1 : ℝ) - X) ^ 5) + (16 / 25 : ℝ) * ((X - (1 / 2 : ℝ)) ^ 1 * ((1 / 1 : ℝ) - X) ^ 4) + (736 / 125 : ℝ) * ((X - (1 / 2 : ℝ)) ^ 2 * ((1 / 1 : ℝ) - X) ^ 3) + (2176 / 125 : ℝ) * ((X - (1 / 2 : ℝ)) ^ 3 * ((1 / 1 : ℝ) - X) ^ 2) + (328 / 25 : ℝ) * ((X - (1 / 2 : ℝ)) ^ 4 * ((1 / 1 : ℝ) - X) ^ 1) + (112 / 125 : ℝ) * ((X - (1 / 2 : ℝ)) ^ 5 * ((1 / 1 : ℝ) - X) ^ 0) := by ring
      rw [e]; positivity

lemma poly2 (X : ℝ) (h1 : -1 ≤ X) (h2 : X ≤ 1) : 0 ≤ (1018 / 125 : ℝ) * X ^ 0 + (23209 / 250 : ℝ) * X ^ 1 + (233004 / 125 : ℝ) * X ^ 2 + (2004 / 125 : ℝ) * X ^ 3 + (-439788 / 125 : ℝ) * X ^ 4 + (74124 / 125 : ℝ) * X ^ 5 + (46848 / 25 : ℝ) * X ^ 6 + (-4032 / 5 : ℝ) * X ^ 7 := by
  have key : ∀ u v : ℝ, u ≤ X → X ≤ v → 0 ≤ X - u ∧ 0 ≤ v - X := fun u v a b => ⟨by linarith, by linarith⟩
  rcases le_total X (-1 / 2 : ℝ) with h | h
  · obtain ⟨k1, k2⟩ := key (-1 / 1 : ℝ) (-1 / 2 : ℝ) (by linarith) (by linarith)
    have e : (1018 / 125 : ℝ) * X ^ 0 + (23209 / 250 : ℝ) * X ^ 1 + (233004 / 125 : ℝ) * X ^ 2 + (2004 / 125 : ℝ) * X ^ 3 + (-439788 / 125 : ℝ) * X ^ 4 + (74124 / 125 : ℝ) * X ^ 5 + (46848 / 25 : ℝ) * X ^ 6 + (-4032 / 5 : ℝ) * X ^ 7 = (5317312 / 125 : ℝ) * ((X - (-1 / 1 : ℝ)) ^ 0 * ((-1 / 2 : ℝ) - X) ^ 7) + (9722976 / 125 : ℝ) * ((X - (-1 / 1 : ℝ)) ^ 1 * ((-1 / 2 : ℝ) - X) ^ 6) + (25951872 / 125 : ℝ) * ((X - (-1 / 1 : ℝ)) ^ 2 * ((-1 / 2 : ℝ) - X) ^ 5) + (78654176 / 125 : ℝ) * ((X - (-1 / 1 : ℝ)) ^ 3 * ((-1 / 2 : ℝ) - X) ^ 4) + (22660224 / 25 : ℝ) * ((X - (-1 / 1 : ℝ)) ^ 4 * ((-1 / 2 : ℝ) - X) ^ 3) + (79523472 / 125 : ℝ) * ((X - (-1 / 1 : ℝ)) ^ 5 * ((-1 / 2 : ℝ) - X) ^ 2) + (5399456 / 25 : ℝ) * ((X - (-1 / 1 : ℝ)) ^ 6 * ((-1 / 2 : ℝ) - X) ^ 1) + (713232 / 25 : ℝ) * ((X - (-1 / 1 : ℝ)) ^ 7 * ((-1 / 2 : ℝ) - X) ^ 0) := by ring
    rw [e]; positivity
  · skip
    rcases le_total X (0 / 1 : ℝ) with h | h
    · obtain ⟨k1, k2⟩ := key (-1 / 2 : ℝ) (0 / 1 : ℝ) (by linarith) (by linarith)
      have e : (1018 / 125 : ℝ) * X ^ 0 + (23209 / 250 : ℝ) * X ^ 1 + (233004 / 125 : ℝ) * X ^ 2 + (2004 / 125 : ℝ) * X ^ 3 + (-439788 / 125 : ℝ) * X ^ 4 + (74124 / 125 : ℝ) * X ^ 5 + (46848 / 25 : ℝ) * X ^ 6 + (-4032 / 5 : ℝ) * X ^ 7 = (713232 / 25 : ℝ) * ((X - (-1 / 2 : ℝ)) ^ 0 * ((0 / 1 : ℝ) - X) ^ 7) + (4585792 / 25 : ℝ) * ((X - (-1 / 2 : ℝ)) ^ 1 * ((0 / 1 : ℝ) - X) ^ 6) + (55113552 / 125 : ℝ) * ((X - (-1 / 2 : ℝ)) ^ 2 * ((0 / 1 : ℝ) - X) ^ 5) + (2424864 / 5 : ℝ) * ((X - (-1 / 2 : ℝ)) ^ 3 * ((0 / 1 : ℝ) - X) ^ 4) + (30668896 / 125 : ℝ) * ((X - (-1 / 2 : ℝ)) ^ 4 * ((0 / 1 : ℝ) - X) ^ 3) + (5736384 / 125 : ℝ) * ((X - (-1 / 2 : ℝ)) ^ 5 * ((0 / 1 : ℝ) - X) ^ 2) + (33888 / 25 : ℝ) * ((X - (-1 / 2 : ℝ)) ^ 6 * ((0 / 1 : ℝ) - X) ^ 1) + (130304 / 125 : ℝ) * ((X - (-1 / 2 : ℝ)) ^ 7 * ((0 / 1 : ℝ) - X) ^ 0) := by ring
      rw [e]; positivity
    · skip
      obtain ⟨k1, k2⟩ := key (0 / 1 : ℝ) (1 / 1 : ℝ) (by linarith) (by linarith)
      have e : (1018 / 125 : ℝ) * X ^ 0 + (23209 / 250 : ℝ) * X ^ 1 + (233004 / 125 : ℝ) * X ^ 2 + (2004 / 125 : ℝ) * X ^ 3 + (-439788 / 125 : ℝ) * X ^ 4 + (74124 / 125 : ℝ) * X ^ 5 + (46848 / 25 : ℝ) * X ^ 6 + (-4032 / 5 : ℝ) * X ^ 7 = (1018 / 125 : ℝ) * ((X - (0 / 1 : ℝ)) ^ 0 * ((1 / 1 : ℝ) - X) ^ 7) + (37461 / 250 : ℝ) * ((X - (0 / 1 : ℝ)) ^ 1 * ((1 / 1 : ℝ) - X) ^ 6) + (324009 / 125 : ℝ) * ((X - (0 / 1 : ℝ)) ^ 2 * ((1 / 1 : ℝ) - X) ^ 5) + (2753443 / 250 : ℝ) * ((X - (0 / 1 : ℝ)) ^ 3 * ((1 / 1 : ℝ) - X) ^ 4) + (2165988 / 125 : ℝ) * ((X - (0 / 1 : ℝ)) ^ 4 * ((1 / 1 : ℝ) - X) ^ 3) + (2584539 / 250 : ℝ) * ((X - (0 / 1 : ℝ)) ^ 5 * ((1 / 1 : ℝ) - X) ^ 2) + (312913 / 125 : ℝ) * ((X - (0 / 1 : ℝ)) ^ 6 * ((1 / 1 : ℝ) - X) ^ 1) + (30813 / 250 : ℝ) * ((X - (0 / 1 : ℝ)) ^ 7 * ((1 / 1 : ℝ) - X) ^ 0) := by ring
      rw [e]; positivity


/-! ### A first limit spinor: one branch point, boundary curve not embedded -/

noncomputable def aF (R P Q : ℂ → ℂ) (z : ℂ) : ℂ :=
  R z * (starRingEnd ℂ) (P z) * (P z * (starRingEnd ℂ) (P z) + Q z * (starRingEnd ℂ) (Q z))⁻¹

lemma aF_deriv {R P Q : ℂ → ℂ} {R' P' Q' z : ℂ} (hR : HasDerivAt R R' z) (hP : HasDerivAt P P' z)
    (hQ : HasDerivAt Q Q' z)
    (hD : P z * (starRingEnd ℂ) (P z) + Q z * (starRingEnd ℂ) (Q z) ≠ 0) :
    ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt (aF R P Q) A z ∧ ∀ v, A v =
      (R' * v * (starRingEnd ℂ) (P z) + R z * (starRingEnd ℂ) (P' * v)) *
        (P z * (starRingEnd ℂ) (P z) + Q z * (starRingEnd ℂ) (Q z))⁻¹ -
      R z * (starRingEnd ℂ) (P z) * (P' * v * (starRingEnd ℂ) (P z) + P z * (starRingEnd ℂ) (P' * v)
        + Q' * v * (starRingEnd ℂ) (Q z) + Q z * (starRingEnd ℂ) (Q' * v)) *
        ((P z * (starRingEnd ℂ) (P z) + Q z * (starRingEnd ℂ) (Q z))⁻¹) ^ 2 := by
  have r1 : HasFDerivAt R (((1 : ℂ →L[ℂ] ℂ).smulRight R').restrictScalars ℝ) z :=
    hR.hasFDerivAt.restrictScalars ℝ
  have p1 : HasFDerivAt P (((1 : ℂ →L[ℂ] ℂ).smulRight P').restrictScalars ℝ) z :=
    hP.hasFDerivAt.restrictScalars ℝ
  have q1 : HasFDerivAt Q (((1 : ℂ →L[ℂ] ℂ).smulRight Q').restrictScalars ℝ) z :=
    hQ.hasFDerivAt.restrictScalars ℝ
  have p2 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := P z)).comp z p1
  have q2 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := Q z)).comp z q1
  have d := (p1.mul p2).add (q1.mul q2)
  have hi := (hasDerivAt_inv (𝕜 := ℂ) hD).hasFDerivAt.restrictScalars ℝ
  have di := hi.comp z d
  have m := (r1.mul p2).mul di
  refine ⟨_, m, fun v => ?_⟩
  simp
  ring

lemma aF_pde {R P Q : ℂ → ℂ} {R' P' Q' z : ℂ} (hR : HasDerivAt R R' z) (hP : HasDerivAt P P' z)
    (hQ : HasDerivAt Q Q' z)
    (hD : P z * (starRingEnd ℂ) (P z) + Q z * (starRingEnd ℂ) (Q z) ≠ 0)
    (hW : R z ^ 2 = -2 * (P z * Q' - P' * Q z)) :
    dbar (aF R P Q) z = 2 * (q (aF R P Q z) (aF R Q P z) * (starRingEnd ℂ) (aF R Q P z)) ∧
    dbar (aF R Q P) z = -(2 * (q (aF R P Q z) (aF R Q P z) * (starRingEnd ℂ) (aF R P Q z))) := by
  have hD' : Q z * (starRingEnd ℂ) (Q z) + P z * (starRingEnd ℂ) (P z) ≠ 0 := by rwa [add_comm]
  obtain ⟨A, hA, eA⟩ := aF_deriv hR hP hQ hD
  obtain ⟨B, hB, eB⟩ := aF_deriv hR hQ hP hD'
  have hW' := congrArg (starRingEnd ℂ) hW
  simp only [map_pow, map_mul, map_neg, map_sub, map_ofNat] at hW'
  unfold dbar
  rw [hA.fderiv, hB.fderiv, eA, eA, eB, eB]
  unfold aF q
  simp only [map_mul, map_inv₀, map_add, Complex.conj_conj, map_one, Complex.conj_I,
    Complex.real_smul]
  push_cast
  rw [mul_comm ((starRingEnd ℂ) (P z)) (P z), mul_comm ((starRingEnd ℂ) (Q z)) (Q z)]
  rw [add_comm (Q z * (starRingEnd ℂ) (Q z))]
  generalize hDD : P z * (starRingEnd ℂ) (P z) + Q z * (starRingEnd ℂ) (Q z) = DD at hD ⊢
  generalize (starRingEnd ℂ) (P z) = p at *
  generalize (starRingEnd ℂ) (Q z) = s at *
  generalize (starRingEnd ℂ) (R z) = r at *
  generalize (starRingEnd ℂ) P' = p' at *
  generalize (starRingEnd ℂ) Q' = s' at *
  generalize P z = P0 at *
  generalize Q z = Q0 at *
  generalize R z = R0 at *
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi := mul_inv_cancel₀ hD
  generalize DD⁻¹ = i at hi ⊢
  subst hDD
  constructor
  · linear_combination (-(R0 * Q0 * i ^ 2)) * hW' +
      (R' * p * i - R0 * p' * i - R0 * p * (P' * p - P0 * p' + Q' * s - Q0 * s') * i ^ 2) * hI +
      (-(2 * R0 * p' * i) - R0 * r ^ 2 * Q0 * i ^ 2) * hi
  · linear_combination (R0 * P0 * i ^ 2) * hW' +
      (R' * s * i - R0 * s' * i - R0 * s * (Q' * s - Q0 * s' + P' * p - P0 * p') * i ^ 2) * hI +
      (-(2 * R0 * s' * i) + R0 * r ^ 2 * P0 * i ^ 2) * hi

noncomputable def Pf (z : ℂ) : ℂ := 1 - 5 / 2 * z ^ 2
noncomputable def Qf (z : ℂ) : ℂ := 1 / 1000 * z ^ 3
noncomputable def gf (z : ℂ) : ℂ := 1 / 500 * (3 - 5 / 2 * z ^ 2)
noncomputable def cs (z : ℂ) : ℂ := Complex.exp (Complex.log (gf z) / 2)
noncomputable def Rf (z : ℂ) : ℂ := Complex.I * z * cs z

lemma gf_re {z : ℂ} (hz : ‖z‖ < 27 / 25) : 0 < (gf z).re := by
  have h1 : (z ^ 2).re ≤ ‖z‖ ^ 2 := by rw [← norm_pow]; exact Complex.re_le_norm _
  have h2 : ‖z‖ ^ 2 < (27 / 25) ^ 2 := by gcongr
  have : (gf z).re = 1 / 500 * (3 - 5 / 2 * (z ^ 2).re) := by
    have : gf z = ((1 / 500 : ℝ) : ℂ) * (((3 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ) * z ^ 2) := by
      unfold gf; push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [this]; nlinarith

lemma gf_ne {z : ℂ} (hz : ‖z‖ < 27 / 25) : gf z ≠ 0 := by
  intro h; have := gf_re hz; rw [h] at this; simp at this

lemma cs_sq {z : ℂ} (hz : ‖z‖ < 27 / 25) : cs z ^ 2 = gf z := by
  unfold cs; rw [← Complex.exp_nat_mul]
  rw [show ((2 : ℕ) : ℂ) * (Complex.log (gf z) / 2) = Complex.log (gf z) by push_cast; ring]
  exact Complex.exp_log (gf_ne hz)

lemma cs_ne (z : ℂ) : cs z ≠ 0 := Complex.exp_ne_zero _

lemma Pf_deriv (z : ℂ) : HasDerivAt Pf (-5 * z) z := by
  have := (((hasDerivAt_id z).pow 2).const_mul (5 / 2 : ℂ)).const_sub 1
  refine (this.congr_deriv ?_)
  simp; ring

lemma Qf_deriv (z : ℂ) : HasDerivAt Qf (3 / 1000 * z ^ 2) z := by
  have := ((hasDerivAt_id z).pow 3).const_mul (1 / 1000 : ℂ)
  refine (this.congr_deriv ?_)
  simp; ring

lemma gf_deriv (z : ℂ) : HasDerivAt gf (-1 / 100 * z) z := by
  have := ((((hasDerivAt_id z).pow 2).const_mul (5 / 2 : ℂ)).const_sub 3).const_mul (1 / 500 : ℂ)
  refine (this.congr_deriv ?_)
  simp; ring

lemma Rf_deriv {z : ℂ} (hz : ‖z‖ < 27 / 25) :
    HasDerivAt Rf (Complex.I * cs z * (1 - 5 / 2 * z ^ 2 / (3 - 5 / 2 * z ^ 2))) z := by
  have h1 := ((gf_deriv z).clog (Or.inl (gf_re hz))).div_const 2
  have h2 := h1.cexp
  have h3 := (((hasDerivAt_id z).const_mul Complex.I)).mul h2
  refine h3.congr_deriv ?_
  have hg := gf_ne hz
  have hg' : (3 - 5 / 2 * z ^ 2 : ℂ) ≠ 0 := by
    intro h; apply hg; unfold gf; rw [h]; ring
  have hc : Complex.exp (Complex.log (gf z) / 2) = cs z := rfl
  simp only [id, hc]
  unfold gf
  field_simp
  ring

lemma PQ_ne (z : ℂ) : Pf z * (starRingEnd ℂ) (Pf z) + Qf z * (starRingEnd ℂ) (Qf z) ≠ 0 := by
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
  intro h
  have h1 : Complex.normSq (Pf z) + Complex.normSq (Qf z) = 0 := by exact_mod_cast h
  have h2 : Pf z = 0 := Complex.normSq_eq_zero.1 (by
    linarith [Complex.normSq_nonneg (Pf z), Complex.normSq_nonneg (Qf z)])
  have h3 : Qf z = 0 := Complex.normSq_eq_zero.1 (by
    linarith [Complex.normSq_nonneg (Pf z), Complex.normSq_nonneg (Qf z)])
  have h4 : z = 0 := by simpa [Qf] using h3
  rw [h4] at h2; simp [Pf] at h2

noncomputable def a0 : ℂ → ℂ := aF Rf Pf Qf
noncomputable def b0 : ℂ → ℂ := aF Rf Qf Pf

lemma Rf_W {z : ℂ} (hz : ‖z‖ < 27 / 25) :
    Rf z ^ 2 = -2 * (Pf z * (3 / 1000 * z ^ 2) - -5 * z * Qf z) := by
  unfold Rf
  rw [mul_pow, mul_pow, cs_sq hz, Complex.I_sq]
  unfold gf Pf Qf; ring

lemma lim_pde {z : ℂ} (hz : ‖z‖ < 27 / 25) :
    dbar a0 z = 2 * (q (a0 z) (b0 z) * (starRingEnd ℂ) (b0 z)) ∧
    dbar b0 z = -(2 * (q (a0 z) (b0 z) * (starRingEnd ℂ) (a0 z))) :=
  aF_pde (Rf_deriv hz) (Pf_deriv z) (Qf_deriv z) (PQ_ne z) (Rf_W hz)

lemma aF_smooth {P Q : ℂ → ℂ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hD : ∀ z, P z * (starRingEnd ℂ) (P z) + Q z * (starRingEnd ℂ) (Q z) ≠ 0) :
    ContDiffOn ℝ ∞ (aF Rf P Q) (Metric.ball 0 (27 / 25)) := by
  have hcj : ContDiff ℝ ∞ (fun z : ℂ => (starRingEnd ℂ) z) := Complex.conjCLE.contDiff
  have hR : ContDiffOn ℝ ∞ Rf (Metric.ball 0 (27 / 25)) := by
    have h1 : DifferentiableOn ℂ Rf (Metric.ball 0 (27 / 25)) := fun z hz =>
      (Rf_deriv (by simpa using hz)).differentiableAt.differentiableWithinAt
    exact (h1.contDiffOn Metric.isOpen_ball).restrict_scalars ℝ
  have h2 : ContDiff ℝ ∞ (fun z => (P z * (starRingEnd ℂ) (P z) + Q z * (starRingEnd ℂ) (Q z))⁻¹) :=
    ((hP.mul (hcj.comp hP)).add (hQ.mul (hcj.comp hQ))).inv hD
  exact (hR.mul (hcj.comp hP).contDiffOn).mul h2.contDiffOn

lemma Pf_smooth : ContDiff ℝ ∞ Pf := by unfold Pf; fun_prop
lemma Qf_smooth : ContDiff ℝ ∞ Qf := by unfold Qf; fun_prop

lemma a0_smooth : ContDiffOn ℝ ∞ a0 (Metric.ball 0 (27 / 25)) :=
  aF_smooth Pf_smooth Qf_smooth PQ_ne
lemma b0_smooth : ContDiffOn ℝ ∞ b0 (Metric.ball 0 (27 / 25)) :=
  aF_smooth Qf_smooth Pf_smooth (fun z => by rw [add_comm]; exact PQ_ne z)

lemma lim_ne {z : ℂ} (h0 : z ≠ 0) : a0 z ≠ 0 ∨ b0 z ≠ 0 := by
  have hR : Rf z ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero h0) (cs_ne z)
  by_cases hP : Pf z = 0
  · right
    have hQ : Qf z ≠ 0 := by unfold Qf; exact mul_ne_zero (by norm_num) (pow_ne_zero _ h0)
    unfold b0 aF
    refine mul_ne_zero (mul_ne_zero hR ((map_ne_zero _).2 hQ)) (inv_ne_zero ?_)
    rw [add_comm]; exact PQ_ne z
  · left
    exact mul_ne_zero (mul_ne_zero hR ((map_ne_zero _).2 hP)) (inv_ne_zero (PQ_ne z))

lemma lim_zero : a0 0 = 0 ∧ b0 0 = 0 := by simp [a0, b0, aF, Rf]

lemma a0_deriv0 : ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt a0 A 0 ∧ ∀ v, A v = Complex.I * cs 0 * v := by
  obtain ⟨A, hA, eA⟩ := aF_deriv (Rf_deriv (z := 0) (by simp)) (Pf_deriv 0) (Qf_deriv 0) (PQ_ne 0)
  refine ⟨A, hA, fun v => ?_⟩
  rw [eA]; simp [Rf, Pf, Qf]

lemma b0_deriv0 : ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt b0 A 0 ∧ ∀ v, A v = 0 := by
  obtain ⟨A, hA, eA⟩ := aF_deriv (Rf_deriv (z := 0) (by simp)) (Qf_deriv 0) (Pf_deriv 0)
    (by rw [add_comm]; exact PQ_ne 0)
  refine ⟨A, hA, fun v => ?_⟩
  rw [eA]; simp [Rf, Pf, Qf]

/-! ### Boundary curvature of the limit -/

noncomputable def KK (a b a' b' : ℂ) : ℝ :=
  V a b + 2 * ((starRingEnd ℂ) a * a' + (starRingEnd ℂ) b * b').im
noncomputable def NN (a b a' b' e : ℂ) : ℝ := 2 * (Complex.I * e * (a * b' - b * a')).re

lemma cross_id (a b a' b' e : ℂ) :
    inner ℝ (cross (om a b (Complex.I * e)) (omd a b a' b' (Complex.I * e) + om a b (-e)))
      (cross (om a b (Complex.I * e)) (omd a b a' b' (Complex.I * e) + om a b (-e))) =
    V a b ^ 2 * ((Complex.normSq e * KK a b a' b') ^ 2 + Complex.normSq e * NN a b a' b' e ^ 2) := by
  rw [in3, cr_apply, om, omd, fo_apply, fo_apply, fo_apply]
  simp [V, KK, NN, Complex.normSq_apply, pow_two]
  ring

lemma curv_le {a b a' b' e : ℂ} (he : ‖e‖ = 1) (hV : 0 < V a b) :
    ‖cross (om a b (Complex.I * e)) (omd a b a' b' (Complex.I * e) + om a b (-e))‖ /
      ‖om a b (Complex.I * e)‖ ^ 3 * ‖om a b (Complex.I * e)‖ ≤
      (|KK a b a' b'| + |NN a b a' b' e|) / V a b := by
  have h1 : ‖om a b (Complex.I * e)‖ = V a b := by rw [om_norm, norm_mul, he]; simp
  have hn : Complex.normSq e = 1 := by rw [Complex.normSq_eq_norm_sq, he]; norm_num
  have h2 : ‖cross (om a b (Complex.I * e)) (omd a b a' b' (Complex.I * e) + om a b (-e))‖ ≤
      V a b * (|KK a b a' b'| + |NN a b a' b' e|) := by
    have hnn : 0 ≤ V a b * (|KK a b a' b'| + |NN a b a' b' e|) := by positivity
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hnn two_ne_zero).1 ?_
    rw [← real_inner_self_eq_norm_sq, cross_id, hn]
    have := mul_nonneg (abs_nonneg (KK a b a' b')) (abs_nonneg (NN a b a' b' e))
    rw [mul_pow (V a b)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (V a b))
    have s1 := sq_abs (KK a b a' b')
    have s2 := sq_abs (NN a b a' b' e)
    nlinarith
  rw [h1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hV]
  calc _ ≤ V a b * (|KK a b a' b'| + |NN a b a' b' e|) * V a b * V a b := by gcongr
    _ = _ := by ring

noncomputable def Mx (X : ℝ) : ℝ :=
  193 / 500 - 279 / 250 * X + 36 / 125 * X ^ 2 + 156 / 125 * X ^ 3 - 12 / 125 * X ^ 4
    - 84 / 125 * X ^ 5
noncomputable def k0 (X : ℝ) : ℝ :=
  3 - 2 * (30 * X - 25) / (61 - 60 * X) + 4 * (10 * X - 25) / (29 - 20 * X)
noncomputable def kl (X : ℝ) : ℝ :=
  3 - 2 * (30 * X - 25) / (61 - 60 * X) -
    2 * (25 / 2 - 5 * X + 3 / 1000000) / ((29 - 20 * X) / 4 + 1 / 1000000)

lemma kl_bound {X : ℝ} (h1 : -1 ≤ X) (h2 : X ≤ 1) : |kl X| ≤ -k0 X + 2 * Mx X - 1 / 200 := by
  have d1 : 0 < 61 - 60 * X := by linarith
  have d2 : 0 < 29 - 20 * X := by linarith
  have d3 : 0 < (29 - 20 * X) / 4 + 1 / 1000000 := by linarith
  have d1' := d1.ne'
  have d2' := d2.ne'
  have p1 := poly1 X h1 h2
  have p2 := poly2 X h1 h2
  have m1 : 1 / 100 ≤ Mx X := by unfold Mx; linarith
  have m2 : k0 X + 1 / 100 ≤ Mx X := by
    have e : (Mx X - 1 / 100 - k0 X) * ((61 - 60 * X) * (29 - 20 * X)) =
        (Mx X - 1 / 100) * ((61 - 60 * X) * (29 - 20 * X)) - (3 * ((61 - 60 * X) * (29 - 20 * X))
          - 2 * (30 * X - 25) * (29 - 20 * X) + 4 * (10 * X - 25) * (61 - 60 * X)) := by
      have i1 := mul_inv_cancel₀ d1'
      have i2 := mul_inv_cancel₀ d2'
      unfold k0
      rw [div_eq_mul_inv (2 * (30 * X - 25)), div_eq_mul_inv (4 * (10 * X - 25))]
      linear_combination (2 * (30 * X - 25) * (29 - 20 * X)) * i1 -
        (4 * (10 * X - 25) * (61 - 60 * X)) * i2
    have : 0 ≤ (Mx X - 1 / 100 - k0 X) * ((61 - 60 * X) * (29 - 20 * X)) := by
      rw [e]; unfold Mx; linarith
    have := nonneg_of_mul_nonneg_left this (by positivity)
    linarith
  have m3 : |kl X - k0 X| ≤ 1 / 100 := by
    have i2 := mul_inv_cancel₀ d2'
    have i3 := mul_inv_cancel₀ d3.ne'
    have p2' : 0 < (29 - 20 * X)⁻¹ := inv_pos.2 d2
    have p3' : 0 < ((29 - 20 * X) / 4 + 1 / 1000000)⁻¹ := inv_pos.2 d3
    have l2 : (29 - 20 * X)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have l3 : ((29 - 20 * X) / 4 + 1 / 1000000)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have e : kl X - k0 X = 8 / 1000000 * (25 / 2 - 5 * X - 3 * (29 - 20 * X) / 4) *
        ((29 - 20 * X)⁻¹ * ((29 - 20 * X) / 4 + 1 / 1000000)⁻¹) := by
      unfold kl k0
      rw [div_eq_mul_inv (2 * (25 / 2 - 5 * X + 3 / 1000000)), div_eq_mul_inv (4 * (10 * X - 25))]
      generalize (29 - 20 * X)⁻¹ = j2 at *
      generalize ((29 - 20 * X) / 4 + 1 / 1000000)⁻¹ = j3 at *
      linear_combination (-8 * (25 / 2 - 5 * X) * j2) * i3 +
        (2 * (25 / 2 - 5 * X) * j3 + 6 / 1000000 * j3) * i2
    rw [e, abs_mul, abs_of_pos (mul_pos p2' p3')]
    have b1 : |8 / 1000000 * (25 / 2 - 5 * X - 3 * (29 - 20 * X) / 4)| ≤ 1 / 100 := by
      rw [abs_le]; constructor <;> linarith
    exact (mul_le_mul b1 (mul_le_one₀ l2 p3'.le l3) (mul_pos p2' p3').le (by norm_num)).trans
      (by norm_num)
  rw [abs_le] at m3 ⊢
  constructor <;> linarith [m3.1, m3.2]

noncomputable def Hf (z : ℂ) : ℂ :=
  1 + 10 * z ^ 2 / (6 - 5 * z ^ 2) + 8 * z ^ 2 / (5 - 2 * z ^ 2) +
    2 * (247 / 500 - 3 / 5 * z ^ 2 + 12 / 125 * (z ^ 2) ^ 2 + 51 / 500 * (z ^ 2) ^ 3
      - 3 / 250 * (z ^ 2) ^ 4 - 21 / 500 * (z ^ 2) ^ 5)

lemma Hf_den {z : ℂ} (hz : ‖z‖ ≤ 1) : (6 - 5 * z ^ 2 : ℂ) ≠ 0 ∧ (5 - 2 * z ^ 2 : ℂ) ≠ 0 := by
  have h : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  constructor <;> intro h1
  · have : (5 * z ^ 2 : ℂ) = 6 := by linear_combination -h1
    have := congrArg norm this
    rw [norm_mul] at this; norm_num at this; linarith
  · have : (2 * z ^ 2 : ℂ) = 5 := by linear_combination -h1
    have := congrArg norm this
    rw [norm_mul] at this; norm_num at this; linarith

lemma Hf_diff {z : ℂ} (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ Hf z := by
  obtain ⟨h1, h2⟩ := Hf_den hz
  unfold Hf
  have e1 : DifferentiableAt ℂ (fun z : ℂ => 10 * z ^ 2 / (6 - 5 * z ^ 2)) z :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) h1
  have e2 : DifferentiableAt ℂ (fun z : ℂ => 8 * z ^ 2 / (5 - 2 * z ^ 2)) z :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) h2
  fun_prop

lemma Hf_zero : (Hf 0).re = 497 / 250 := by
  have : Hf 0 = ((497 / 250 : ℝ) : ℂ) := by unfold Hf; push_cast; norm_num
  rw [this, Complex.ofReal_re]

lemma re_div_aux (z w : ℂ) : (z / w).re = (z.re * w.re + z.im * w.im) / Complex.normSq w := by
  rw [Complex.div_re]; ring

lemma Hf_re {z : ℂ} (hz : ‖z‖ = 1) : (Hf z).re = -k0 (z ^ 2).re + 2 * Mx (z ^ 2).re := by
  have hn : Complex.normSq (z ^ 2) = 1 := by rw [Complex.normSq_eq_norm_sq, norm_pow, hz]; norm_num
  unfold Hf
  generalize z ^ 2 = ζ at *
  have hXY : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by rw [← hn, Complex.normSq_apply]; ring
  have hX1 : ζ.re ≤ 1 := by nlinarith [sq_nonneg ζ.im]
  have d1 : 0 < 61 - 60 * ζ.re := by linarith
  have d2 : 0 < 29 - 20 * ζ.re := by linarith
  have d1' := d1.ne'
  have d2' := d2.ne'
  have n1 : Complex.normSq (6 - 5 * ζ) = 61 - 60 * ζ.re := by
    rw [Complex.normSq_apply]; simp; linear_combination 25 * hXY
  have n2 : Complex.normSq (5 - 2 * ζ) = 29 - 20 * ζ.re := by
    rw [Complex.normSq_apply]; simp; linear_combination 4 * hXY
  have t1 : (10 * ζ / (6 - 5 * ζ)).re = (60 * ζ.re - 50) / (61 - 60 * ζ.re) := by
    rw [re_div_aux, n1]; congr 1; simp; linear_combination (-50) * hXY
  have t2 : (8 * ζ / (5 - 2 * ζ)).re = (40 * ζ.re - 16) / (29 - 20 * ζ.re) := by
    rw [re_div_aux, n2]; congr 1; simp; linear_combination (-16) * hXY
  have hY : ζ.im ^ 2 = 1 - ζ.re ^ 2 := by linarith
  have r2 : (ζ ^ 2).re = 2 * ζ.re ^ 2 - 1 := by
    have : (ζ ^ 2).re = ζ.re ^ 2 - ζ.im ^ 2 := by simp [pow_succ]
    rw [this, hY]; ring
  have r3 : (ζ ^ 3).re = 4 * ζ.re ^ 3 - 3 * ζ.re := by
    have : (ζ ^ 3).re = ζ.re ^ 3 - 3 * ζ.re * ζ.im ^ 2 := by simp [pow_succ]; ring
    rw [this, hY]; ring
  have r4 : (ζ ^ 4).re = 8 * ζ.re ^ 4 - 8 * ζ.re ^ 2 + 1 := by
    have : (ζ ^ 4).re = ζ.re ^ 4 - 6 * ζ.re ^ 2 * ζ.im ^ 2 + (ζ.im ^ 2) ^ 2 := by
      simp [pow_succ]; ring
    rw [this, hY]; ring
  have r5 : (ζ ^ 5).re = 16 * ζ.re ^ 5 - 20 * ζ.re ^ 3 + 5 * ζ.re := by
    have : (ζ ^ 5).re = ζ.re ^ 5 - 10 * ζ.re ^ 3 * ζ.im ^ 2 + 5 * ζ.re * (ζ.im ^ 2) ^ 2 := by
      simp [pow_succ]; ring
    rw [this, hY]; ring
  have m : (2 * (247 / 500 - 3 / 5 * ζ + 12 / 125 * ζ ^ 2 + 51 / 500 * ζ ^ 3
      - 3 / 250 * ζ ^ 4 - 21 / 500 * ζ ^ 5) : ℂ).re = 2 * Mx ζ.re := by
    have : (2 * (247 / 500 - 3 / 5 * ζ + 12 / 125 * ζ ^ 2 + 51 / 500 * ζ ^ 3
      - 3 / 250 * ζ ^ 4 - 21 / 500 * ζ ^ 5) : ℂ) = ((247 / 250 : ℝ) : ℂ) - ((6 / 5 : ℝ) : ℂ) * ζ
        + ((24 / 125 : ℝ) : ℂ) * ζ ^ 2 + ((51 / 250 : ℝ) : ℂ) * ζ ^ 3
        - ((3 / 125 : ℝ) : ℂ) * ζ ^ 4 - ((21 / 250 : ℝ) : ℂ) * ζ ^ 5 := by push_cast; ring
    rw [this]
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [r2, r3, r4, r5]; unfold Mx; ring
  rw [Complex.add_re, Complex.add_re, Complex.add_re, m, t1, t2, Complex.one_re]
  have i2 := mul_inv_cancel₀ d2'
  unfold k0
  simp only [div_eq_mul_inv]
  linear_combination (-4) * i2

lemma lim_curv {z : ℂ} (hz : ‖z‖ = 1) {A B : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt a0 A z)
    (hB : HasFDerivAt b0 B z) :
    (|KK (a0 z) (b0 z) (A (Complex.I * z)) (B (Complex.I * z))| +
      |NN (a0 z) (b0 z) (A (Complex.I * z)) (B (Complex.I * z)) z|) / V (a0 z) (b0 z)
      ≤ (Hf z).re := by
  have hz' : ‖z‖ < 27 / 25 := by rw [hz]; norm_num
  have z0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hD := PQ_ne z
  obtain ⟨A', hA', eA⟩ := aF_deriv (Rf_deriv hz') (Pf_deriv z) (Qf_deriv z) hD
  obtain ⟨B', hB', eB⟩ := aF_deriv (Rf_deriv hz') (Qf_deriv z) (Pf_deriv z)
    (by rw [add_comm]; exact hD)
  have eAA : A = A' := hA.unique hA'
  have eBB : B = B' := hB.unique hB'
  have hV := V_pos (lim_ne z0)
  set DR : ℝ := Complex.normSq (Pf z) + Complex.normSq (Qf z) with hDR
  have hDc : Pf z * (starRingEnd ℂ) (Pf z) + Qf z * (starRingEnd ℂ) (Qf z) = (DR : ℂ) := by
    rw [Complex.mul_conj, Complex.mul_conj, hDR]; push_cast; ring
  have hDc' : Qf z * (starRingEnd ℂ) (Qf z) + Pf z * (starRingEnd ℂ) (Pf z) = (DR : ℂ) := by
    rw [add_comm]; exact hDc
  have hDRne : DR ≠ 0 := by intro h; apply hD; rw [hDc, h]; simp
  have hDR0 : 0 < DR := lt_of_le_of_ne
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) hDRne.symm
  -- size of the conformal factor
  have hVR : V (a0 z) (b0 z) = Complex.normSq (Rf z) / DR := by
    unfold V a0 b0 aF
    rw [hDc, hDc']
    simp only [Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_inv, Complex.normSq_ofReal]
    field_simp
    rw [hDR]
  set μ : ℂ := 1 - 5 / 2 * z ^ 2 / (3 - 5 / 2 * z ^ 2) with hμ
  set T1 : ℂ := (starRingEnd ℂ) (Pf z) * (-5 * z * z) +
    (starRingEnd ℂ) (Qf z) * (3 / 1000 * z ^ 2 * z) with hT1
  have a1 : A (Complex.I * z) = Complex.I * ((Rf z * μ * (starRingEnd ℂ) (Pf z)
      - Rf z * (starRingEnd ℂ) (-5 * z * z)) * (DR : ℂ)⁻¹ -
      Rf z * (starRingEnd ℂ) (Pf z) * (T1 - (starRingEnd ℂ) T1) * ((DR : ℂ)⁻¹) ^ 2) := by
    rw [eAA, eA, hDc, hT1]
    simp only [Rf, map_mul, map_neg, map_ofNat, Complex.conj_I, map_add, map_div₀, map_pow, map_one,
      Complex.conj_conj]
    ring
  have b1 : B (Complex.I * z) = Complex.I * ((Rf z * μ * (starRingEnd ℂ) (Qf z)
      - Rf z * (starRingEnd ℂ) (3 / 1000 * z ^ 2 * z)) * (DR : ℂ)⁻¹ -
      Rf z * (starRingEnd ℂ) (Qf z) * (T1 - (starRingEnd ℂ) T1) * ((DR : ℂ)⁻¹) ^ 2) := by
    rw [eBB, eB, hDc', hT1]
    simp only [Rf, map_mul, map_neg, map_ofNat, Complex.conj_I, map_add, map_div₀, map_pow, map_one,
      Complex.conj_conj]
    ring
  have hi : (DR : ℂ) * (DR : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hDRne)
  have va : a0 z = Rf z * (starRingEnd ℂ) (Pf z) * (DR : ℂ)⁻¹ := by unfold a0 aF; rw [hDc]
  have vb : b0 z = Rf z * (starRingEnd ℂ) (Qf z) * (DR : ℂ)⁻¹ := by unfold b0 aF; rw [hDc']
  have hVc : (V (a0 z) (b0 z) : ℂ) = Rf z * (starRingEnd ℂ) (Rf z) * (DR : ℂ)⁻¹ := by
    rw [hVR, Complex.mul_conj]; push_cast; rw [div_eq_mul_inv]
  have hK : KK (a0 z) (b0 z) (A (Complex.I * z)) (B (Complex.I * z)) =
      V (a0 z) (b0 z) * (1 + 2 * μ.re - 2 * T1.re / DR) := by
    have e : (starRingEnd ℂ) (a0 z) * A (Complex.I * z) + (starRingEnd ℂ) (b0 z) * B (Complex.I * z)
        = (V (a0 z) (b0 z) : ℂ) * (Complex.I * (μ - T1 * (DR : ℂ)⁻¹)) := by
      have hTc : (starRingEnd ℂ) T1 = Pf z * (starRingEnd ℂ) (-5 * z * z) +
          Qf z * (starRingEnd ℂ) (3 / 1000 * z ^ 2 * z) := by
        rw [hT1]; simp only [map_add, map_mul, Complex.conj_conj]
      have a1' := a1
      have b1' := b1
      generalize (starRingEnd ℂ) (-5 * z * z) = c1 at a1' hTc
      generalize (starRingEnd ℂ) (3 / 1000 * z ^ 2 * z) = c2 at b1' hTc
      rw [hVc, a1', b1', va, vb]
      simp only [map_mul, map_inv₀, Complex.conj_conj, Complex.conj_ofReal]
      rw [hTc]
      generalize (DR : ℂ)⁻¹ = i at hi ⊢
      rw [← hDc] at hi
      linear_combination (Complex.I * (starRingEnd ℂ) (Rf z) * Rf z * i * (μ
        - (T1 - (Pf z * c1 + Qf z * c2)) * i)) * hi
    unfold KK
    rw [e, Complex.im_ofReal_mul]
    have : (Complex.I * (μ - T1 * (DR : ℂ)⁻¹)).im = μ.re - T1.re / DR := by
      rw [Complex.I_mul_im, Complex.sub_re, ← Complex.ofReal_inv, Complex.re_mul_ofReal]
      rw [div_eq_mul_inv]
    rw [this]; ring
  have hN : |NN (a0 z) (b0 z) (A (Complex.I * z)) (B (Complex.I * z)) z| ≤ V (a0 z) (b0 z) ^ 2 := by
    have hWc := congrArg (starRingEnd ℂ) (Rf_W hz')
    simp only [map_pow, map_mul, map_neg, map_sub, map_ofNat, map_div₀, map_one] at hWc
    have e : a0 z * B (Complex.I * z) - b0 z * A (Complex.I * z) =
        Complex.I * (starRingEnd ℂ) z / 2 * (V (a0 z) (b0 z) : ℂ) ^ 2 := by
      rw [hVc, a1, b1, va, vb]
      simp only [map_mul, map_neg, map_ofNat, map_div₀, map_pow, map_one]
      linear_combination (-(Complex.I * (starRingEnd ℂ) z / 2 * Rf z ^ 2 * ((DR : ℂ)⁻¹) ^ 2)) * hWc
    unfold NN
    rw [e, abs_mul, abs_two]
    have h1 := Complex.abs_re_le_norm (Complex.I * z * (Complex.I * (starRingEnd ℂ) z / 2 *
      (V (a0 z) (b0 z) : ℂ) ^ 2))
    have h2 : ‖Complex.I * z * (Complex.I * (starRingEnd ℂ) z / 2 * (V (a0 z) (b0 z) : ℂ) ^ 2)‖ =
        V (a0 z) (b0 z) ^ 2 / 2 := by
      simp [hz, abs_of_pos hV]; ring
    linarith
  -- numerical part
  set X := (z ^ 2).re with hX
  have hn : Complex.normSq (z ^ 2) = 1 := by rw [Complex.normSq_eq_norm_sq, norm_pow, hz]; norm_num
  have hXY : (z ^ 2).re ^ 2 + (z ^ 2).im ^ 2 = 1 := by rw [← hn, Complex.normSq_apply]; ring
  have hX1 : X ≤ 1 := by nlinarith [sq_nonneg (z ^ 2).im]
  have hX2 : -1 ≤ X := by nlinarith [sq_nonneg (z ^ 2).im]
  have cQ : (starRingEnd ℂ) z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have eDR : DR = (29 - 20 * X) / 4 + 1 / 1000000 := by
    have q1 : Complex.normSq (Qf z) = 1 / 1000000 := by
      unfold Qf; rw [Complex.normSq_eq_norm_sq, norm_mul, norm_pow, hz]; norm_num
    have q2 : Complex.normSq (Pf z) = (29 - 20 * X) / 4 := by
      have e : Pf z = 1 - ((5 / 2 : ℝ) : ℂ) * z ^ 2 := by unfold Pf; push_cast; ring
      rw [e, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.one_re, Complex.one_im]
      linear_combination 25 / 4 * hXY
    rw [hDR, q1, q2]
  have eT : T1.re = 25 / 2 - 5 * X + 3 / 1000000 := by
    have e : T1 = ((25 / 2 + 3 / 1000000 : ℝ) : ℂ) - ((5 : ℝ) : ℂ) * z ^ 2 := by
      rw [hT1]; unfold Pf Qf
      simp only [map_sub, map_mul, map_div₀, map_ofNat, map_one, map_pow]
      push_cast
      linear_combination (25 / 2 * ((starRingEnd ℂ) z * z + 1) + 3 / 1000000 *
        (((starRingEnd ℂ) z * z) ^ 2 + (starRingEnd ℂ) z * z + 1)) * cQ
    rw [e, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]; ring
  have eμ : μ.re = 1 - (30 * X - 25) / (61 - 60 * X) := by
    have h0 := (Hf_den hz.le).1
    have h3 : (3 - 5 / 2 * z ^ 2 : ℂ) ≠ 0 := by
      intro h; apply h0; linear_combination 2 * h
    have e : μ = 1 - 5 * z ^ 2 / (6 - 5 * z ^ 2) := by
      rw [hμ]; congr 1; rw [div_eq_div_iff h3 h0]; ring
    have n1 : Complex.normSq (6 - 5 * z ^ 2) = 61 - 60 * X := by
      have e : (6 - 5 * z ^ 2 : ℂ) = ((6 : ℝ) : ℂ) - ((5 : ℝ) : ℂ) * z ^ 2 := by push_cast; ring
      rw [e, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination 25 * hXY
    rw [e, Complex.sub_re, Complex.one_re, re_div_aux, n1]
    congr 2
    have e1 : (6 - 5 * z ^ 2 : ℂ) = ((6 : ℝ) : ℂ) - ((5 : ℝ) : ℂ) * z ^ 2 := by push_cast; ring
    have e2 : (5 * z ^ 2 : ℂ) = ((5 : ℝ) : ℂ) * z ^ 2 := by push_cast; ring
    rw [e1, e2, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (-25) * hXY
  have ek : 1 + 2 * μ.re - 2 * T1.re / DR = kl X := by
    rw [eμ, eT, eDR]; unfold kl; ring
  have hVs : V (a0 z) (b0 z) ≤ 1 / 200 := by
    have r1 : Complex.normSq (Rf z) = ‖gf z‖ := by
      rw [← cs_sq hz', norm_pow, Complex.normSq_eq_norm_sq]; unfold Rf
      rw [norm_mul, norm_mul, hz]; simp
    have r2 : ‖gf z‖ ≤ 11 / 1000 := by
      unfold gf
      have := norm_sub_le (3 : ℂ) (5 / 2 * z ^ 2)
      rw [norm_mul (5 / 2 : ℂ), norm_pow, hz] at this
      rw [norm_mul]; norm_num at this ⊢; linarith
    rw [hVR, r1, div_le_iff₀ hDR0, eDR]; linarith
  rw [hK, ek, abs_mul, abs_of_pos hV, Hf_re hz]
  have := kl_bound hX2 hX1
  rw [div_le_iff₀ hV]
  nlinarith

/-! ### Uniformity in the parameter -/

lemma unif {Y : Type*} [PseudoMetricSpace Y] (Φ : ℂ × ℝ → Y)
    (hc : ∀ z ∈ disc, ContinuousAt Φ (z, 0)) {c : ℝ} (hcpos : 0 < c) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ disc, dist (Φ (z, 0)) (Φ (z, ε)) < c := by
  refine (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
    (P := fun ε z => dist (Φ (z, 0)) (Φ (z, ε)) < c) ?_
  intro z hz
  have c1 : ContinuousAt (fun p : ℝ × ℂ => Φ (p.2, p.1)) (0, z) :=
    ContinuousAt.comp (g := Φ) (f := fun p : ℝ × ℂ => (p.2, p.1)) (hc z hz)
      (by fun_prop)
  have c2 : ContinuousAt (fun p : ℝ × ℂ => Φ (p.2, 0)) (0, z) :=
    ContinuousAt.comp (g := Φ) (f := fun p : ℝ × ℂ => (p.2, (0 : ℝ))) (hc z hz)
      (by fun_prop)
  have c3 : ContinuousAt (fun p : ℝ × ℂ => dist (Φ (p.2, 0)) (Φ (p.2, p.1))) (0, z) := c2.dist c1
  exact c3.eventually (gt_mem_nhds (by simpa using hcpos))

/-! ### Conformal immersions and conformal branch points -/

/-- `f` is a conformal immersion at `z`: the differential is a nonzero multiple of a linear isometry.
In classical terms `E = G > 0` and `F = 0`, see `conformalImmersedAt_iff`. -/
def ConformalImmersedAt (f : ℂ → E3) (z : ℂ) : Prop := IsConformalMap (fderivWithin ℝ f disc z)

lemma ConformalImmersedAt.immersed {f : ℂ → E3} {z : ℂ} (h : ConformalImmersedAt f z) :
    ImmersedAt f z := h.injective

/-- Check of the definition: `f` is a conformal immersion at `z` if and only if `E = G`, `F = 0` and
`E > 0` for the coefficients of the first fundamental form in the statement. -/
lemma conformalImmersedAt_iff {f : ℂ → E3} {z : ℂ} : ConformalImmersedAt f z ↔
    inner ℝ (d1 f 1 z) (d1 f 1 z) = inner ℝ (d1 f Complex.I z) (d1 f Complex.I z) ∧
      inner ℝ (d1 f 1 z) (d1 f Complex.I z) = 0 ∧ 0 < inner ℝ (d1 f 1 z) (d1 f 1 z) := by
  unfold ConformalImmersedAt d1
  rw [isConformalMap_iff]
  set T := fderivWithin ℝ f disc z
  constructor
  · rintro ⟨c, hc, h⟩
    rw [h, h, h]
    simp [Complex.inner, hc]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨_, h3, fun u v => ?_⟩
    have e : ∀ w : ℂ, T w = w.re • T 1 + w.im • T Complex.I := fun w => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      apply Complex.ext <;> simp
    have h2' : inner ℝ (T Complex.I) (T 1) = 0 := by rw [real_inner_comm]; exact h2
    rw [e u, e v]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h2, h2',
      ← h1, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

lemma om_conformal {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : IsConformalMap (om a b) :=
  (isConformalMap_iff _).2 ⟨V a b ^ 2, pow_pos (V_pos h) 2, fun v w => by
    rw [om_inner, Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring⟩

lemma Prim.conformal {r : ℝ} {a b : ℂ → ℂ} {f : ℂ → E3} (h : Prim r a b f) {z : ℂ} (hz : z ∈ disc)
    (hs : a z ≠ 0 ∨ b z ≠ 0) : ConformalImmersedAt f z := by
  unfold ConformalImmersedAt; rw [h.fw hz]; exact om_conformal hs

/-- `p` is a conformal branch point of `g` with exponent `m`: as in `IsBranchPoint`, but the linear
map `L` of the leading term is conformal and the coordinate is `z - p` itself, so that no change of
parameter is hidden in the definition. -/
def IsConformalBranchPoint (g : ℂ → E3) (p : ℂ) (m : ℕ) : Prop :=
  p ∈ disc ∧ 2 ≤ m ∧ ∃ L : ℂ →L[ℝ] E3, IsConformalMap L ∧
    (fun z => g z - g p - L ((z - p) ^ m)) =o[𝓝[disc] p] (fun z => ‖z - p‖ ^ m) ∧
    (fun z => fderivWithin ℝ g disc z - L.comp (fderiv ℝ (fun w => (w - p) ^ m) z))
      =o[𝓝[disc] p] (fun z => ‖z - p‖ ^ (m - 1))

/-- A conformal branch point is a branch point in the sense of the statement. -/
lemma IsConformalBranchPoint.isBranchPoint {g : ℂ → E3} {p : ℂ} {m : ℕ}
    (h : IsConformalBranchPoint g p m) : IsBranchPoint g p := by
  obtain ⟨hp, hm, L, hL, h1, h2⟩ := h
  refine ⟨hp, m, hm, L, hL.injective, (Homeomorph.subRight p).toOpenPartialHomeomorph, by simp,
    by simp, ?_, ?_, h1, h2⟩
  · exact (contDiff_id.sub contDiff_const).contDiffOn
  · exact (contDiff_id.add contDiff_const).contDiffOn

/-- The leading map `z ↦ L ((z - p) ^ m)` is itself a conformal immersion away from `p`. -/
lemma leading_conformal {L : ℂ →L[ℝ] E3} (hL : IsConformalMap L) {m : ℕ} (hm : 1 ≤ m) {p z : ℂ}
    (hz : z ≠ p) : IsConformalMap (fderiv ℝ (fun w => L ((w - p) ^ m)) z) := by
  have h1 : HasDerivAt (fun w : ℂ => (w - p) ^ m) (m * (z - p) ^ (m - 1)) z :=
    (((hasDerivAt_id z).sub_const p).pow m).congr_deriv (by simp)
  have h2 := (L.hasFDerivAt (x := (z - p) ^ m)).comp z (h1.hasFDerivAt.restrictScalars ℝ)
  have h3 : fderiv ℝ (fun w => L ((w - p) ^ m)) z = _ := h2.fderiv
  rw [h3]
  refine hL.comp ((isConformalMap_iff _).2 ⟨Complex.normSq (m * (z - p) ^ (m - 1)),
    Complex.normSq_pos.2 (mul_ne_zero (by exact_mod_cast (by omega : m ≠ 0))
      (pow_ne_zero _ (sub_ne_zero.2 hz))), fun u v => ?_⟩)
  generalize (m * (z - p) ^ (m - 1) : ℂ) = k
  change inner ℝ (u * k) (v * k) = _
  rw [Complex.inner, Complex.inner, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-! ### Convergence in `C²` on compact subsets of the open disc -/

/-- Convergence in `C²_loc` on the open disc: the derivatives of order 0, 1, 2 (ordinary ones, no
boundary is involved) converge uniformly on every compact subset of the open disc. -/
def TendstoC2Loc (f : ℕ → ℂ → E3) (g : ℂ → E3) : Prop :=
  ∀ K ⊆ Metric.ball (0 : ℂ) 1, IsCompact K → ∀ k ≤ 2,
    TendstoUniformlyOn (fun n z => iteratedFDeriv ℝ k (f n) z) (fun z => iteratedFDeriv ℝ k g z)
      atTop K

/-- `C²` convergence on the closed disc implies `C²_loc` convergence on the open disc. -/
lemma tendstoC2_loc {f : ℕ → ℂ → E3} {g : ℂ → E3} (h : TendstoC2 f g) : TendstoC2Loc f g := by
  intro K hK _ k hk
  have e : ∀ (F : ℂ → E3), ∀ z ∈ K, iteratedFDerivWithin ℝ k F disc z = iteratedFDeriv ℝ k F z := by
    intro F z hz
    have hd : disc ∈ 𝓝 z := mem_of_superset (Metric.isOpen_ball.mem_nhds (hK hz))
      Metric.ball_subset_closedBall
    rw [← iteratedFDerivWithin_univ]
    exact iteratedFDerivWithin_congr_set (eventuallyEq_univ.2 hd) k
  exact (((h k hk).mono (hK.trans Metric.ball_subset_closedBall)).congr
    (Eventually.of_forall fun n z hz => e (f n) z hz)).congr_right fun z hz => e g z hz

/-! ### Geodesic curvature of the boundary -/

/-- The geodesic curvature `κ_g = ⟨γ'', N × γ'⟩ / ‖γ'‖ ^ 3` of the boundary curve in the surface, with
the unit normal `N` of the statement. It is `1` for the flat unit disc, see `geodesic_flat`. -/
noncomputable def geodesicCurvature (f : ℂ → E3) (θ : ℝ) : ℝ :=
  inner ℝ (deriv (deriv (boundaryCurve f)) θ)
    (cross (unitNormal f (circleMap 0 1 θ)) (deriv (boundaryCurve f) θ)) /
      ‖deriv (boundaryCurve f) θ‖ ^ 3

/-- `∫ κ_g dσ` over the boundary curve -/
noncomputable def boundaryGeodesicCurvature (f : ℂ → E3) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), geodesicCurvature f θ * ‖deriv (boundaryCurve f) θ‖

/-- `∫ |κ_g| dσ` over the boundary curve -/
noncomputable def boundaryAbsGeodesicCurvature (f : ℂ → E3) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), |geodesicCurvature f θ| * ‖deriv (boundaryCurve f) θ‖

lemma cross_triple (a c n : E3) : inner ℝ c (cross n a) = inner ℝ n (cross a c) := by
  rw [in3, in3, cr_apply, cr_apply]; simp; ring

lemma unitNormal_le (f : ℂ → E3) (z : ℂ) : ‖unitNormal f z‖ ≤ 1 := by
  unfold unitNormal
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

/-- Pointwise `|κ_g| ≤ κ`: the geodesic curvature is at most the curvature in three-space. -/
lemma geodesic_le (f : ℂ → E3) (θ : ℝ) : |geodesicCurvature f θ| ≤
    ‖cross (deriv (boundaryCurve f) θ) (deriv (deriv (boundaryCurve f)) θ)‖ /
      ‖deriv (boundaryCurve f) θ‖ ^ 3 := by
  unfold geodesicCurvature
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ ‖deriv (boundaryCurve f) θ‖ ^ 3), cross_triple]
  gcongr
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (unitNormal_le _ _)

lemma cross_continuous : Continuous fun p : E3 × E3 => cross p.1 p.2 := by
  have : (fun p : E3 × E3 => cross p.1 p.2) = fun p => WithLp.toLp 2
      ![p.1 1 * p.2 2 - p.1 2 * p.2 1, p.1 2 * p.2 0 - p.1 0 * p.2 2,
        p.1 0 * p.2 1 - p.1 1 * p.2 0] := by
    funext p; exact cr_apply _ _
  rw [this]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The boundary curve of a map that is `C²` up to the boundary and immersed along it is a regular
`C²` curve. -/
lemma boundary_regular {f : ℂ → E3} (h : ContDiffOn ℝ 2 f disc)
    (hi : ∀ z : ℂ, ‖z‖ = 1 → ImmersedAt f z) :
    Continuous (deriv (boundaryCurve f)) ∧ Continuous (deriv (deriv (boundaryCurve f))) ∧
      ∀ θ, deriv (boundaryCurve f) θ ≠ 0 := by
  have cm : ∀ θ, circleMap 0 1 θ ∈ disc := fun θ => circleMap_mem_closedBall 0 zero_le_one θ
  have dcm : ∀ θ : ℝ, HasDerivAt (circleMap 0 1) (Complex.I * circleMap 0 1 θ) θ := fun θ => by
    have := hasDerivAt_circleMap 0 1 θ; rwa [mul_comm] at this
  have cc : Continuous (circleMap 0 1) := continuous_circleMap 0 1
  have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ f disc) disc :=
    h.fderivWithin disc_unique (by norm_num)
  have c1 : Continuous fun θ => fderivWithin ℝ f disc (circleMap 0 1 θ) :=
    h1.continuousOn.comp_continuous cc cm
  have c2 : Continuous fun θ => fderivWithin ℝ (fderivWithin ℝ f disc) disc (circleMap 0 1 θ) :=
    (h1.continuousOn_fderivWithin disc_unique le_rfl).comp_continuous cc cm
  have D1 : ∀ θ, HasDerivAt (boundaryCurve f)
      (fderivWithin ℝ f disc (circleMap 0 1 θ) (Complex.I * circleMap 0 1 θ)) θ := fun θ =>
    ((h.differentiableOn (by simp) _ (cm θ)).hasFDerivWithinAt).comp_hasDerivAt θ (dcm θ)
      (Eventually.of_forall cm)
  have D1' : deriv (boundaryCurve f) =
      fun θ => fderivWithin ℝ f disc (circleMap 0 1 θ) (Complex.I * circleMap 0 1 θ) :=
    funext fun θ => (D1 θ).deriv
  have D2 : ∀ θ, HasDerivAt
      (fun θ => fderivWithin ℝ f disc (circleMap 0 1 θ) (Complex.I * circleMap 0 1 θ))
      (fderivWithin ℝ (fderivWithin ℝ f disc) disc (circleMap 0 1 θ) (Complex.I * circleMap 0 1 θ)
        (Complex.I * circleMap 0 1 θ) +
        fderivWithin ℝ f disc (circleMap 0 1 θ) (Complex.I * (Complex.I * circleMap 0 1 θ))) θ :=
    fun θ => (((h1.differentiableOn (by simp) _ (cm θ)).hasFDerivWithinAt).comp_hasDerivAt θ (dcm θ)
      (Eventually.of_forall cm)).clm_apply ((dcm θ).const_mul Complex.I)
  rw [D1']
  refine ⟨c1.clm_apply (continuous_const.mul cc), ?_, fun θ h0 => ?_⟩
  · rw [funext fun θ => (D2 θ).deriv]
    exact ((c2.clm_apply (continuous_const.mul cc)).clm_apply (continuous_const.mul cc)).add
      (c1.clm_apply (continuous_const.mul (continuous_const.mul cc)))
  · have hz : ‖circleMap 0 1 θ‖ = 1 := by simp
    have h2 := hi _ hz (h0.trans (map_zero _).symm)
    have h3 : circleMap 0 1 θ = 0 := (mul_eq_zero.1 h2).resolve_left Complex.I_ne_zero
    rw [h3, norm_zero] at hz
    exact zero_ne_one hz

/-- The integrand of `boundaryTotalCurvature` is continuous, so the integral is a genuine one. -/
lemma curvature_continuous {f : ℂ → E3} (h : ContDiffOn ℝ 2 f disc)
    (hi : ∀ z : ℂ, ‖z‖ = 1 → ImmersedAt f z) : Continuous fun θ =>
      ‖cross (deriv (boundaryCurve f) θ) (deriv (deriv (boundaryCurve f)) θ)‖ /
        ‖deriv (boundaryCurve f) θ‖ ^ 3 * ‖deriv (boundaryCurve f) θ‖ := by
  obtain ⟨c1, c2, ne⟩ := boundary_regular h hi
  exact ((cross_continuous.comp (c1.prodMk c2)).norm.div (c1.norm.pow 3)
    fun θ => pow_ne_zero 3 (norm_ne_zero_iff.2 (ne θ))).mul c1.norm

/-- `κ_g` is continuous if the map is conformal along the boundary, so the integrals of `κ_g` and
`|κ_g|` are genuine ones too. -/
lemma geodesic_continuous {f : ℂ → E3} (h : ContDiffOn ℝ 2 f disc)
    (hi : ∀ z : ℂ, ‖z‖ = 1 → ConformalImmersedAt f z) : Continuous (geodesicCurvature f) := by
  obtain ⟨c1, c2, ne⟩ := boundary_regular h fun z hz => (hi z hz).immersed
  have cd : ∀ v : ℂ, Continuous fun θ => d1 f v (circleMap 0 1 θ) := fun v =>
    ((h.fderivWithin (m := 1) disc_unique (by norm_num)).continuousOn.comp_continuous
      (continuous_circleMap 0 1) fun θ => circleMap_mem_closedBall 0 zero_le_one θ).clm_apply
      continuous_const
  have cx := cross_continuous.comp ((cd 1).prodMk (cd Complex.I))
  have cn : Continuous fun θ => unitNormal f (circleMap 0 1 θ) := by
    refine (cx.norm.inv₀ fun θ => norm_ne_zero_iff.2 fun h0 => ?_).smul cx
    obtain ⟨e1, e2, e3⟩ := conformalImmersedAt_iff.1 (hi (circleMap 0 1 θ) (by simp))
    have h0' : cross (d1 f 1 (circleMap 0 1 θ)) (d1 f Complex.I (circleMap 0 1 θ)) = 0 := h0
    have lag : ∀ x y : E3, inner ℝ (cross x y) (cross x y) =
        inner ℝ x x * inner ℝ y y - inner ℝ x y ^ 2 := fun x y => by
      rw [cr_apply, in3, in3, in3, in3]; simp; ring
    have := lag (d1 f 1 (circleMap 0 1 θ)) (d1 f Complex.I (circleMap 0 1 θ))
    rw [h0', inner_zero_left, e2, ← e1] at this
    nlinarith
  exact (c2.inner (cross_continuous.comp (cn.prodMk c1))).div (c1.norm.pow 3)
    fun θ => pow_ne_zero 3 (norm_ne_zero_iff.2 (ne θ))

/-- The total geodesic curvature, signed or absolute, is at most the total curvature in three-space.
-/
lemma geodesic_total_le {f : ℂ → E3} (h : ContDiffOn ℝ 2 f disc)
    (hi : ∀ z : ℂ, ‖z‖ = 1 → ImmersedAt f z) :
    boundaryGeodesicCurvature f ≤ boundaryTotalCurvature f ∧
      boundaryAbsGeodesicCurvature f ≤ boundaryTotalCurvature f := by
  have hint := (curvature_continuous h hi).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  unfold boundaryGeodesicCurvature boundaryAbsGeodesicCurvature boundaryTotalCurvature
  constructor
  · refine (Real.le_norm_self _).trans (intervalIntegral.norm_integral_le_of_norm_le (by positivity)
      (Eventually.of_forall fun θ _ => ?_) hint)
    rw [norm_mul, norm_norm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (geodesic_le f θ) (norm_nonneg _)
  · refine (Real.le_norm_self _).trans (intervalIntegral.norm_integral_le_of_norm_le (by positivity)
      (Eventually.of_forall fun θ _ => ?_) hint)
    rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_abs]
    exact mul_le_mul_of_nonneg_right (geodesic_le f θ) (norm_nonneg _)

/-! ### Branch points away from the origin, and embeddedness -/

lemma Prim.congr {r : ℝ} {a b a' b' : ℂ → ℂ} {f : ℂ → E3} (h : Prim r a b f)
    (e : ∀ z ∈ Metric.ball (0 : ℂ) r, a' z = a z ∧ b' z = b z) : Prim r a' b' f where
  hr := h.hr
  ha := h.ha.congr fun z hz => (e z hz).1
  hb := h.hb.congr fun z hz => (e z hz).2
  hf := fun z hz => by rw [(e z hz).1, (e z hz).2]; exact h.hf z hz
  f0 := h.f0

set_option maxHeartbeats 1000000 in
/-- A simple zero of the spinor, with complex linear differential, is a conformal branch point with
exponent 3. The leading map is `L ((z - p) ^ 3)` with `L = om κ1 κ2 / 3`. -/
lemma branch_at_conformal {f : ℂ → E3} {a b : ℂ → ℂ} {r : ℝ} (h : Prim r a b f) {p : ℂ} (hp : p ∈ disc)
    {A B : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt a A p) (hB : HasFDerivAt b B p) {κ1 κ2 : ℂ} (hκ : κ1 ≠ 0)
    (eA : ∀ v, A v = κ1 * v) (eB : ∀ v, B v = κ2 * v) (a00 : a p = 0) (b00 : b p = 0) :
    IsConformalBranchPoint f p 3 := by
  have oa : (fun z => a z - κ1 * (z - p)) =o[𝓝 p] (fun z : ℂ => z - p) := by
    have := hA.isLittleO; simpa [a00, eA] using this
  have ob : (fun z => b z - κ2 * (z - p)) =o[𝓝 p] (fun z : ℂ => z - p) := by
    have := hB.isLittleO; simpa [b00, eB] using this
  have O1 : (fun z : ℂ => κ1 * (z - p)) =O[𝓝 p] (fun z : ℂ => z - p) := isBigO_const_mul_self κ1 _ _
  have O2 : (fun z : ℂ => κ2 * (z - p)) =O[𝓝 p] (fun z : ℂ => z - p) := isBigO_const_mul_self κ2 _ _
  have Oa : a =O[𝓝 p] (fun z : ℂ => z - p) := by
    have := oa.isBigO.add O1; simpa using this
  have Ob : b =O[𝓝 p] (fun z : ℂ => z - p) := by
    have := ob.isBigO.add O2; simpa using this
  have oa2 : (fun z => a z ^ 2 - (κ1 * (z - p)) ^ 2) =o[𝓝 p] (fun z : ℂ => (z - p) * (z - p)) := by
    refine (oa.mul_isBigO (Oa.add O1)).congr_left fun z => ?_
    ring
  have ob2 : (fun z => b z ^ 2 - (κ2 * (z - p)) ^ 2) =o[𝓝 p] (fun z : ℂ => (z - p) * (z - p)) := by
    refine (ob.mul_isBigO (Ob.add O2)).congr_left fun z => ?_
    ring
  have oab : (fun z => 2 * a z * b z - 2 * (κ1 * (z - p)) * (κ2 * (z - p))) =o[𝓝 p]
      (fun z : ℂ => (z - p) * (z - p)) := by
    refine (((oa.mul_isBigO Ob).add (O1.mul_isLittleO ob)).const_mul_left 2).congr_left fun z => ?_
    ring
  let L : ℂ →L[ℝ] E3 := (1 / 3 : ℝ) • om κ1 κ2
  let M : ℂ → (ℂ →L[ℝ] E3) := fun z =>
    om (a z) (b z) - L.comp (fderiv ℝ (fun w : ℂ => (w - p) ^ 3) z)
  have cube : ∀ z : ℂ, HasFDerivAt (fun w : ℂ => (w - p) ^ 3)
      ((ContinuousLinearMap.toSpanSingleton ℂ (3 * (z - p) ^ 2)).restrictScalars ℝ) z := by
    intro z
    have h1 : HasDerivAt (fun w : ℂ => (w - p) ^ 3) (3 * (z - p) ^ 2) z := by
      have := ((hasDerivAt_id z).sub_const p).pow 3
      refine this.congr_deriv ?_
      simp
    exact h1.hasFDerivAt.restrictScalars ℝ
  have eM : ∀ z, M z = Fo (((a z ^ 2 - (κ1 * (z - p)) ^ 2) - (b z ^ 2 - (κ2 * (z - p)) ^ 2)),
      (Complex.I * ((a z ^ 2 - (κ1 * (z - p)) ^ 2) + (b z ^ 2 - (κ2 * (z - p)) ^ 2))),
      (2 * a z * b z - 2 * (κ1 * (z - p)) * (κ2 * (z - p)))) := by
    intro z
    refine ContinuousLinearMap.ext fun v => ?_
    have e1 : M z v = om (a z) (b z) v - (1 / 3 : ℝ) • om κ1 κ2 (v * (3 * (z - p) ^ 2)) := by
      simp only [M, sub_apply, ContinuousLinearMap.comp_apply]
      rw [(cube z).fderiv]; rfl
    have e2 : (1 / 3 : ℝ) • om κ1 κ2 (v * (3 * (z - p) ^ 2)) =
        om (κ1 * (z - p)) (κ2 * (z - p)) v := by
      rw [← map_smul]
      rw [om, om, fo_apply, fo_apply]
      have c : (1 / 3 : ℝ) • (v * (3 * (z - p) ^ 2)) = v * (z - p) ^ 2 := by
        rw [Complex.real_smul]; push_cast; ring
      have c1 : (κ1 ^ 2 - κ2 ^ 2) * (v * (z - p) ^ 2) =
          ((κ1 * (z - p)) ^ 2 - (κ2 * (z - p)) ^ 2) * v := by ring
      have c2 : Complex.I * (κ1 ^ 2 + κ2 ^ 2) * (v * (z - p) ^ 2) =
          Complex.I * ((κ1 * (z - p)) ^ 2 + (κ2 * (z - p)) ^ 2) * v := by ring
      have c3 : 2 * κ1 * κ2 * (v * (z - p) ^ 2) =
          2 * (κ1 * (z - p)) * (κ2 * (z - p)) * v := by ring
      rw [c, c1, c2, c3]
    rw [e1, e2]
    change _ = fo _ _ _ v
    rw [om, om, fo_apply, fo_apply, fo_apply]
    have c1 : (a z ^ 2 - (κ1 * (z - p)) ^ 2 - (b z ^ 2 - (κ2 * (z - p)) ^ 2)) * v =
        (a z ^ 2 - b z ^ 2) * v - ((κ1 * (z - p)) ^ 2 - (κ2 * (z - p)) ^ 2) * v := by ring
    have c2 : Complex.I * (a z ^ 2 - (κ1 * (z - p)) ^ 2 + (b z ^ 2 - (κ2 * (z - p)) ^ 2)) * v =
        Complex.I * (a z ^ 2 + b z ^ 2) * v -
          Complex.I * ((κ1 * (z - p)) ^ 2 + (κ2 * (z - p)) ^ 2) * v := by ring
    have c3 : (2 * a z * b z - 2 * (κ1 * (z - p)) * (κ2 * (z - p))) * v =
        2 * a z * b z * v - 2 * (κ1 * (z - p)) * (κ2 * (z - p)) * v := by ring
    rw [c1, c2, c3, Complex.sub_re, Complex.sub_re, Complex.sub_re]
    ext i; fin_cases i <;> rfl
  have oM : M =o[𝓝 p] (fun z : ℂ => ‖z - p‖ ^ 2) := by
    have o1 := (oa2.sub ob2).prod_left (((oa2.add ob2).const_mul_left Complex.I).prod_left oab)
    have o2 := (Fo.isBigO_comp _ (𝓝 p)).trans_isLittleO o1
    have o3 : M =o[𝓝 p] (fun z : ℂ => (z - p) * (z - p)) := o2.congr_left fun z => (eM z).symm
    refine o3.norm_right.congr_right fun z => ?_
    rw [norm_mul]; ring
  have hball : ∀ᶠ z in 𝓝 p, z ∈ Metric.ball (0 : ℂ) r := Metric.isOpen_ball.mem_nhds (h.mem hp)
  have hg : ∀ z ∈ Metric.ball (0 : ℂ) r,
      HasFDerivAt (fun z => f z - f p - L ((z - p) ^ 3)) (M z) z := by
    intro z hz
    have h1 := (h.hf z hz).sub_const (f p)
    have h2 := (L.hasFDerivAt (x := (z - p) ^ 3)).comp z (cube z)
    have h3 := h1.sub h2
    simp only [M]; rw [(cube z).fderiv]; exact h3
  refine ⟨hp, by norm_num, L, (om_conformal (Or.inl hκ)).smul (by norm_num),
    IsLittleO.mono ?_ nhdsWithin_le_nhds, ?_⟩
  · rw [isLittleO_iff]
    intro c hc
    obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff_ball.1 (((isLittleO_iff.1 oM) hc).and hball)
    filter_upwards [Metric.ball_mem_nhds p hη] with z hz
    have hzη : ‖z - p‖ < η := by simpa [dist_eq_norm] using hz
    have hsub : ∀ w ∈ Metric.closedBall p ‖z - p‖, w ∈ Metric.ball p η := by
      intro w hw
      have : ‖w - p‖ ≤ ‖z - p‖ := by simpa [dist_eq_norm] using hw
      simpa [dist_eq_norm] using this.trans_lt hzη
    have := (convex_closedBall p ‖z - p‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => f z - f p - L ((z - p) ^ 3)) (f' := M) (C := c * ‖z - p‖ ^ 2) (x := p) (y := z)
      (fun w hw => (hg w (H w (hsub w hw)).2).hasFDerivWithinAt)
      (fun w hw => by
        refine (H w (hsub w hw)).1.trans ?_
        have hw' : ‖w - p‖ ≤ ‖z - p‖ := by simpa [dist_eq_norm] using hw
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr)
      (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])
    simp only [sub_self, zero_sub] at this
    rw [Real.norm_of_nonneg (by positivity)]
    have e0 : L ((0 : ℂ) ^ 3) = 0 := by simp
    rw [e0] at this
    simp only [neg_zero, sub_zero] at this
    calc _ ≤ c * ‖z - p‖ ^ 2 * ‖z - p‖ := this
      _ = _ := by ring
  · refine (oM.mono (nhdsWithin_le_nhds (s := disc))).congr' ?_ (by rfl)
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [M]
    rw [h.fw hz]

/-- A simple zero of the spinor, with complex linear differential, is a branch point of order 3. -/
lemma branch_at {f : ℂ → E3} {a b : ℂ → ℂ} {r : ℝ} (h : Prim r a b f) {p : ℂ} (hp : p ∈ disc)
    {A B : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt a A p) (hB : HasFDerivAt b B p) {κ1 κ2 : ℂ} (hκ : κ1 ≠ 0)
    (eA : ∀ v, A v = κ1 * v) (eB : ∀ v, B v = κ2 * v) (a00 : a p = 0) (b00 : b p = 0) :
    IsBranchPoint f p :=
  (branch_at_conformal h hp hA hB hκ eA eB a00 b00).isBranchPoint

/-- Injectivity on the unit circle is stable in a `C¹` family of maps that are immersions there. -/
lemma embedded_stable (F : ℝ → ℂ → E3) (Ω : ℂ × ℝ → (ℂ →L[ℝ] E3)) {δ r : ℝ} (hδ : 0 < δ)
    (hr : 1 < r) (hF : ∀ ε, |ε| < δ → ∀ z ∈ Metric.ball (0 : ℂ) r, HasFDerivAt (F ε) (Ω (z, ε)) z)
    (hF0 : ∀ ε, |ε| < δ → F ε 0 = 0) (hΩ : ∀ z, ContinuousAt Ω (z, 0))
    (hc : ∀ z, ‖z‖ = 1 → ∃ c > 0, ∀ v, ‖Ω (z, 0) v‖ = c * ‖v‖)
    (hinj : Set.InjOn (F 0) (Metric.sphere 0 1)) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), Set.InjOn (F ε) (Metric.sphere 0 1) := by
  have hδ0 : |(0 : ℝ)| < δ := by simpa using hδ
  have hdisc : ∀ z ∈ disc, z ∈ Metric.ball (0 : ℂ) r := fun z hz =>
    Metric.closedBall_subset_ball hr hz
  have hsd : ∀ z ∈ Metric.sphere (0 : ℂ) 1, z ∈ disc := fun z hz =>
    Metric.sphere_subset_closedBall hz
  have nδ : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε using by simpa using hε
  -- uniform convergence of the maps on the disc
  have hunif : ∀ c > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ disc, ‖F 0 z - F ε z‖ ≤ c := by
    intro c hc'
    filter_upwards [unif Ω (fun z _ => hΩ z) hc', nδ] with ε h1 h2 z hz
    have := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => F 0 z - F ε z) (f' := fun z => Ω (z, 0) - Ω (z, ε)) (C := c)
      (x := 0) (y := z)
      (fun w hw => ((hF 0 hδ0 w (hdisc w hw)).sub (hF ε h2 w (hdisc w hw))).hasFDerivWithinAt)
      (fun w hw => by rw [← dist_eq_norm]; exact (h1 w hw).le)
      (Metric.mem_closedBall_self zero_le_one) hz
    rw [hF0 0 hδ0, hF0 ε h2] at this
    have hz1 : ‖z‖ ≤ 1 := by simpa [disc] using hz
    simp only [sub_zero] at this
    exact this.trans (mul_le_of_le_one_right hc'.le hz1)
  have key : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ Metric.sphere (0 : ℂ) 1 ×ˢ Metric.sphere (0 : ℂ) 1,
      p.1 ∈ Metric.sphere (0 : ℂ) 1 → p.2 ∈ Metric.sphere (0 : ℂ) 1 → F ε p.1 = F ε p.2 →
        p.1 = p.2 := by
    refine ((isCompact_sphere (0 : ℂ) 1).prod
      (isCompact_sphere (0 : ℂ) 1)).eventually_forall_of_forall_eventually
      (P := fun ε p => p.1 ∈ Metric.sphere (0 : ℂ) 1 → p.2 ∈ Metric.sphere (0 : ℂ) 1 →
        F ε p.1 = F ε p.2 → p.1 = p.2) ?_
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have t1 : Tendsto (fun p : ℝ × ℂ × ℂ => p.2.1) (𝓝 (0, z, w)) (𝓝 z) :=
      (continuous_snd.fst).tendsto (0, z, w)
    have t2 : Tendsto (fun p : ℝ × ℂ × ℂ => p.2.2) (𝓝 (0, z, w)) (𝓝 w) :=
      (continuous_snd.snd).tendsto (0, z, w)
    have t0 : Tendsto (fun p : ℝ × ℂ × ℂ => p.1) (𝓝 (0, z, w)) (𝓝 0) :=
      continuous_fst.tendsto (0, z, w)
    by_cases hzw : z = w
    · -- near the diagonal: local injectivity, uniform in the parameter
      subst hzw
      obtain ⟨c, hc0, hcv⟩ := hc z (by simpa using hz)
      have h1 : ∀ᶠ p in 𝓝 (z, (0 : ℝ)), dist (Ω p) (Ω (z, 0)) < c / 2 :=
        (hΩ z).eventually (Metric.ball_mem_nhds _ (half_pos hc0))
      have h2 : ∀ᶠ p in 𝓝 (z, (0 : ℝ)), p.1 ∈ Metric.ball (0 : ℂ) r ∧ |p.2| < δ :=
        ((continuous_fst.tendsto (z, (0 : ℝ))).eventually
          (Metric.isOpen_ball.mem_nhds (hdisc z (hsd z hz)))).and
          ((continuous_snd.tendsto (z, (0 : ℝ))).eventually nδ)
      obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
      filter_upwards [t0.eventually (Metric.ball_mem_nhds _ hη),
        t1.eventually (Metric.ball_mem_nhds _ hη), t2.eventually (Metric.ball_mem_nhds _ hη)]
        with p p0 p1 p2 _ _ he
      have hmem : ∀ x ∈ Metric.ball z η, (x, p.1) ∈ Metric.ball (z, (0 : ℝ)) η := fun x hx => by
        rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hx p0
      have := (convex_ball z η).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun x => F p.1 x - Ω (z, 0) x) (f' := fun x => Ω (x, p.1) - Ω (z, 0)) (C := c / 2)
        (x := p.2.2) (y := p.2.1)
        (fun x hx => ((hF p.1 (H _ (hmem x hx)).2.2 x (H _ (hmem x hx)).2.1).sub
          (Ω (z, 0)).hasFDerivAt).hasFDerivWithinAt)
        (fun x hx => by rw [← dist_eq_norm]; exact (H _ (hmem x hx)).1.le) p2 p1
      rw [he] at this
      have e : F p.1 p.2.2 - Ω (z, 0) p.2.1 - (F p.1 p.2.2 - Ω (z, 0) p.2.2) =
          -(Ω (z, 0) (p.2.1 - p.2.2)) := by rw [map_sub]; abel
      rw [e, norm_neg, hcv] at this
      have h3 : ‖p.2.1 - p.2.2‖ = 0 := by nlinarith [norm_nonneg (p.2.1 - p.2.2)]
      exact sub_eq_zero.1 (norm_eq_zero.1 h3)
    · -- away from the diagonal: convergence
      have h0 : F 0 z ≠ F 0 w := fun h => hzw (hinj hz hw h)
      have cF : ∀ x ∈ Metric.sphere (0 : ℂ) 1, ContinuousAt (F 0) x := fun x hx =>
        (hF 0 hδ0 x (hdisc x (hsd x hx))).continuousAt
      set d := ‖F 0 z - F 0 w‖ with hd
      have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 h0)
      have hd5 : 0 < d / 5 := by positivity
      filter_upwards [t0.eventually (hunif (d / 5) hd5),
        t1.eventually ((cF z hz).eventually (Metric.ball_mem_nhds _ hd5)),
        t2.eventually ((cF w hw).eventually (Metric.ball_mem_nhds _ hd5))]
        with p p0 p1 p2 s1 s2 he
      exfalso
      have q1 := p0 _ (hsd _ s1)
      have q2 := p0 _ (hsd _ s2)
      rw [dist_eq_norm, norm_sub_rev] at p1
      rw [dist_eq_norm] at p2
      have e : F 0 z - F 0 w = (F 0 z - F 0 p.2.1) + (F 0 p.2.1 - F p.1 p.2.1) +
          -(F 0 p.2.2 - F p.1 p.2.2) + (F 0 p.2.2 - F 0 w) := by rw [he]; abel
      have q3 : d ≤ ‖F 0 z - F 0 p.2.1‖ + ‖F 0 p.2.1 - F p.1 p.2.1‖ +
          ‖F 0 p.2.2 - F p.1 p.2.2‖ + ‖F 0 p.2.2 - F 0 w‖ := by
        rw [hd, e]
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg]
        gcongr
        exact norm_add_le _ _
      linarith
  filter_upwards [key] with ε h z hz w hw he using h (z, w) ⟨hz, hw⟩ hz hw he

/-! ### Assembly for a general limit spinor -/

lemma mean_re (Hf : ℂ → ℂ) (hHd : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ Hf z) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Hf (circleMap 0 1 θ)).re = 2 * Real.pi * (Hf 0).re := by
  have hd : DifferentiableOn ℂ Hf (Metric.closedBall 0 1) := fun z hz =>
    (hHd z (by simpa using hz)).differentiableWithinAt
  have hcl : DiffContOnCl ℂ Hf (Metric.ball 0 |1|) := by
    rw [abs_one]
    refine DifferentiableOn.diffContOnCl ?_
    rwa [closure_ball _ one_ne_zero]
  have h := hcl.circleAverage
  rw [Real.circleAverage] at h
  have hc : Continuous fun θ : ℝ => Hf (circleMap 0 1 θ) :=
    hd.continuousOn.comp_continuous (continuous_circleMap 0 1)
      (fun θ => circleMap_mem_closedBall 0 zero_le_one θ)
  have h2 := Complex.reCLM.intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  simp only [Complex.reCLM_apply] at h2
  rw [h2]
  have h3 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Hf (circleMap 0 1 θ) = ((2 * Real.pi : ℝ)) • Hf 0 := by
    rw [← h, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [h3, Complex.smul_re, smul_eq_mul]

set_option maxHeartbeats 4000000 in
/-- A spinor `(a0, b0)` whose zeros on the closed disc are simple, interior and moved by the
perturbation `β`, and whose boundary curvature is bounded by the real part of a holomorphic function
of mean below 2, is a limit of conformal immersions of mean curvature one with total boundary
curvature below `4π`. If the boundary curve of the limit is embedded, so are the approximating ones. -/
theorem assembly (a0 b0 : ℂ → ℂ) (a0s : ContDiffOn ℝ ∞ a0 (Metric.ball 0 (27 / 25)))
    (b0s : ContDiffOn ℝ ∞ b0 (Metric.ball 0 (27 / 25)))
    (pde : ∀ z : ℂ, ‖z‖ < 27 / 25 →
      dbar a0 z = 2 * (q (a0 z) (b0 z) * (starRingEnd ℂ) (b0 z)) ∧
      dbar b0 z = -(2 * (q (a0 z) (b0 z) * (starRingEnd ℂ) (a0 z))))
    (β : ℝ → ℂ → ℂ) (hβs : ∀ t, ContDiff ℝ ∞ (β t)) (hβd : ∀ t z, dbar (β t) z = 0)
    (hβ1 : ∀ t, 0 < t → ∀ z, Wt t z * ‖β t z‖ ≤ 1)
    (hzero : ∀ z ∈ disc, a0 z = 0 → b0 z = 0 → ‖z‖ < 1 ∧ ∃ κ1 κ2 : ℂ, κ1 ≠ 0 ∧ ‖κ2‖ ≤ ‖κ1‖ ∧
      (∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt a0 A z ∧ ∀ v, A v = κ1 * v) ∧
      (∃ B : ℂ →L[ℝ] ℂ, HasFDerivAt b0 B z ∧ ∀ v, B v = κ2 * v) ∧
      ∀ t, 0 < t → 1 / 2 ≤ Wt t z * ‖β t z‖)
    (Hf : ℂ → ℂ) (hHd : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ Hf z) (hH0 : (Hf 0).re ≤ 199 / 100)
    (hcurv : ∀ z : ℂ, ‖z‖ = 1 → ∀ A B : ℂ →L[ℝ] ℂ, HasFDerivAt a0 A z → HasFDerivAt b0 B z →
      (|KK (a0 z) (b0 z) (A (Complex.I * z)) (B (Complex.I * z))| +
        |NN (a0 z) (b0 z) (A (Complex.I * z)) (B (Complex.I * z)) z|) / V (a0 z) (b0 z)
        ≤ (Hf z).re) :
    ∃ (f : ℕ → ℂ → E3) (g : ℂ → E3), Prim (21 / 20) a0 b0 g ∧
      (∀ n, SmoothOnDisc (f n) ∧ ∀ z ∈ disc, ImmersedAt (f n) z) ∧
      (∀ n, ∀ z ∈ disc, meanCurvature (f n) z = 1) ∧
      TendstoC2 f g ∧
      (∀ n, boundaryTotalCurvature (f n) < 4 * Real.pi) ∧
      boundaryTotalCurvature g < 4 * Real.pi ∧
      (Set.InjOn g (Metric.sphere 0 1) → ∀ n, Set.InjOn (f n) (Metric.sphere 0 1)) ∧
      (∀ n, ∀ z ∈ disc, ConformalImmersedAt (f n) z) := by
  obtain ⟨t, ht, δ, hδ, u, v, h0, hfam⟩ := spinor_family_gen a0 b0 (21 / 20) (27 / 25) (by norm_num)
    (by norm_num) a0s b0s
    (fun z hz => (pde z (lt_trans (by simpa using hz) (by norm_num))).1)
    (fun z hz => (pde z (lt_trans (by simpa using hz) (by norm_num))).2) β hβs hβd hβ1
  have lim_ne : ∀ z : ℂ, ‖z‖ = 1 → a0 z ≠ 0 ∨ b0 z ≠ 0 := by
    intro z hz
    by_contra hc
    push Not at hc
    have := (hzero z (by simp [disc, hz]) hc.1 hc.2).1
    linarith
  let S : ℂ × ℝ → ℂ × ℂ := fun p => (u p.2 p.1, v p.2 p.1)
  have hS : ∀ z ε, |ε| < δ → ContDiffAt ℝ ∞ S (z, ε) := fun z ε hε => (hfam ε hε).1 z
  have hδ0 : |(0 : ℝ)| < δ := by simpa using hδ
  have sm : ∀ ε, |ε| < δ → ContDiff ℝ ∞ (u ε) ∧ ContDiff ℝ ∞ (v ε) := by
    intro ε hε
    have hj2 : ContDiff ℝ ∞ (fun z : ℂ => (z, ε)) := contDiff_id.prodMk contDiff_const
    have h1 : ∀ w, ContDiffAt ℝ ∞ (S ∘ fun z : ℂ => (z, ε)) w := fun w =>
      ContDiffAt.comp (g := S) w (hS w ε hε) hj2.contDiffAt
    exact ⟨contDiff_iff_contDiffAt.2 fun w => (h1 w).fst,
      contDiff_iff_contDiffAt.2 fun w => (h1 w).snd⟩
  have hex : ∀ ε, ∃ f, |ε| < δ → Prim (21 / 20) (u ε) (v ε) f := by
    intro ε
    by_cases hε : |ε| < δ
    · obtain ⟨f, hf⟩ := exists_prim (21 / 20) (by norm_num) (u ε) (v ε)
        (sm ε hε).1.contDiffOn (sm ε hε).2.contDiffOn
        (fun z hz => ((hfam ε hε).2.1 z hz).1) (fun z hz => ((hfam ε hε).2.1 z hz).2)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h hε⟩
  choose F hF using hex
  have dsub : ∀ z ∈ disc, z ∈ Metric.ball (0 : ℂ) (21 / 20) := fun z hz =>
    Metric.closedBall_subset_ball (by norm_num) hz
  -- the one-form and its derivative, jointly in the parameter
  let Ω : ℂ × ℝ → (ℂ →L[ℝ] E3) := fun p => om (u p.2 p.1) (v p.2 p.1)
  let Ω' : ℂ × ℝ → (ℂ →L[ℝ] (ℂ →L[ℝ] E3)) := fun p =>
    (fderiv ℝ Ω p).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)
  have hΩ : ∀ z ε, |ε| < δ → ContDiffAt ℝ ∞ Ω (z, ε) := fun z ε hε =>
    ContDiffAt.comp (g := fun p : ℂ × ℂ => om p.1 p.2) (f := S) (z, ε) om_contDiff.contDiffAt
      (hS z ε hε)
  have hΩ'c : ∀ z ε, |ε| < δ → ContinuousAt Ω' (z, ε) := by
    intro z ε hε
    have h1 : ContinuousAt (fderiv ℝ Ω) (z, ε) :=
      ((hΩ z ε hε).fderiv_right (m := 0) (by simp)).continuousAt
    exact (((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℝ) (ℂ →L[ℝ] E3)).flip
      (ContinuousLinearMap.inl ℝ ℂ ℝ)).continuous.continuousAt).comp h1
  have hΩd : ∀ z ε, |ε| < δ → HasFDerivAt (fun z => Ω (z, ε)) (Ω' (z, ε)) z := by
    intro z ε hε
    exact ((hΩ z ε hε).differentiableAt (by simp)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z ε)
  have fw1 : ∀ ε, |ε| < δ → ∀ z ∈ disc, fderivWithin ℝ (F ε) disc z = Ω (z, ε) :=
    fun ε hε z hz => (hF ε hε).fw hz
  have fw2 : ∀ ε, |ε| < δ → ∀ z ∈ disc,
      fderivWithin ℝ (fderivWithin ℝ (F ε) disc) disc z = Ω' (z, ε) := by
    intro ε hε z hz
    rw [fderivWithin_congr (fun w hw => fw1 ε hε w hw) (fw1 ε hε z hz)]
    exact (hΩd z ε hε).hasFDerivWithinAt.fderivWithin (disc_unique z hz)
  -- nonvanishing of the perturbed spinors
  have near0 : ∀ z ∈ Metric.ball (0 : ℂ) (21 / 20), S (z, 0) = (a0 z, b0 z) := fun z hz =>
    Prod.ext (h0 z hz).1 (h0 z hz).2
  have hloc : ∀ z0 ∈ disc, a0 z0 = 0 → b0 z0 = 0 →
      ∀ᶠ p in 𝓝[≠] (z0, (0 : ℝ)), S p ≠ (0, 0) := by
    intro z0 hz0 az bz
    obtain ⟨-, κ1, κ2, hκ1, hκ, ⟨A, hA, eA⟩, ⟨B, hB, eB⟩, hβ2⟩ := hzero z0 hz0 az bz
    have hz0b := dsub z0 hz0
    have hd := ((hS z0 0 hδ0).differentiableAt (by simp)).hasFDerivAt
    set L := fderiv ℝ S (z0, 0) with hL
    have p1 : ∀ w : ℂ, L (w, 0) = (κ1 * w, κ2 * w) := by
      have k1 : HasFDerivAt (fun z : ℂ => S (z, 0)) (L.comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) z0 :=
        HasFDerivAt.comp (g := S) (f := fun z : ℂ => (z, (0 : ℝ))) z0 hd
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) z0 (0 : ℝ))
      have k2 : HasFDerivAt (fun z : ℂ => S (z, 0)) (A.prod B) z0 := by
        refine (hA.prodMk hB).congr_of_eventuallyEq ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hz0b] with z hz
        exact near0 z hz
      intro w
      have := congrArg (fun T : ℂ →L[ℝ] ℂ × ℂ => T w) (k1.unique k2)
      simpa [eA, eB] using this
    have hw : 0 < Wt t z0 := by unfold Wt; positivity
    have dS : HasDerivAt (fun ε : ℝ => S (z0, ε)) (L (0, 1)) 0 := by
      have k0 : HasDerivAt (fun ε : ℝ => (z0, ε)) ((0 : ℂ), (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) z0).prodMk (hasDerivAt_id (0 : ℝ))
      exact HasFDerivAt.comp_hasDerivAt (l := S) (0 : ℝ) hd k0
    have nδ : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < δ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε using by simpa using hε
    have q1 : Wt t z0 * ‖(L (0, 1)).1‖ ≤ 1 / 9 := by
      have k1 : HasDerivAt (fun ε : ℝ => u ε z0) (L (0, 1)).1 0 :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ)).comp_hasDerivAt (0 : ℝ) dS
      have k2 := k1.le_of_lip' (C := 1 / 9 / Wt t z0) (by positivity) (by
        filter_upwards [nδ] with ε h1
        have h2 := ((hfam ε h1).2.2 z0 hz0b).1
        rw [(h0 z0 hz0b).1, sub_zero, Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hw]
        linarith)
      rw [le_div_iff₀ hw] at k2
      linarith
    have q2 : Wt t z0 * ‖(L (0, 1)).2 - β t z0‖ ≤ 1 / 9 := by
      have k1 : HasDerivAt (fun ε : ℝ => v ε z0) (L (0, 1)).2 0 :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ)).comp_hasDerivAt (0 : ℝ) dS
      have k3 : HasDerivAt (fun ε : ℝ => (ε : ℂ) * β t z0) (1 * β t z0) 0 :=
        (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (β t z0)
      have k2 := (k1.sub k3).le_of_lip' (C := 1 / 9 / Wt t z0) (by positivity) (by
        filter_upwards [nδ] with ε h1
        have h2 := ((hfam ε h1).2.2 z0 hz0b).2
        have e : ((fun ε : ℝ => v ε z0) - fun ε : ℝ => (ε : ℂ) * β t z0) ε -
            ((fun ε : ℝ => v ε z0) - fun ε : ℝ => (ε : ℂ) * β t z0) 0 =
            v ε z0 - b0 z0 - ε * β t z0 := by
          simp only [Pi.sub_apply]
          rw [(h0 z0 hz0b).2]; push_cast; ring
        rw [e, sub_zero, Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hw]
        linarith)
      rw [le_div_iff₀ hw, one_mul] at k2
      linarith
    have hlt : ‖(L (0, 1)).1‖ < ‖(L (0, 1)).2‖ := by
      have h1 := hβ2 t ht
      have h2 : ‖β t z0‖ ≤ ‖(L (0, 1)).2‖ + ‖(L (0, 1)).2 - β t z0‖ := by
        have := norm_sub_le (L (0, 1)).2 ((L (0, 1)).2 - β t z0)
        rwa [sub_sub_cancel] at this
      have h3 := mul_le_mul_of_nonneg_left h2 hw.le
      rw [mul_add] at h3
      refine lt_of_mul_lt_mul_left (a := Wt t z0) ?_ hw.le
      linarith
    have hinj : LinearMap.ker (L : ℂ × ℝ →ₗ[ℝ] ℂ × ℂ) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      rintro ⟨w, e⟩ hw
      have hw' : L (w, e) = 0 := hw
      have e1 : ((w, e) : ℂ × ℝ) = (w, 0) + e • ((0 : ℂ), (1 : ℝ)) := by
        ext <;> simp
      rw [e1, map_add, map_smul, p1] at hw'
      have s1 : κ1 * w + (e : ℂ) * (L (0, 1)).1 = 0 := by
        have := congrArg Prod.fst hw'; simpa using this
      have s2 : κ2 * w + (e : ℂ) * (L (0, 1)).2 = 0 := by
        have := congrArg Prod.snd hw'; simpa using this
      have he : e = 0 := by
        by_contra hne
        have hne' : (e : ℂ) ≠ 0 := by exact_mod_cast hne
        have s3 : κ1 * (L (0, 1)).2 = κ2 * (L (0, 1)).1 := by
          apply mul_left_cancel₀ hne'
          linear_combination κ1 * s2 - κ2 * s1
        have s4 := congrArg norm s3
        rw [norm_mul, norm_mul] at s4
        have s5 := mul_le_mul_of_nonneg_right hκ (norm_nonneg (L (0, 1)).1)
        have s6 := mul_lt_mul_of_pos_left hlt (norm_pos_iff.2 hκ1)
        linarith
      have hw0 : w = 0 := by
        rw [he] at s1
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at s1
        exact (mul_eq_zero.1 s1).resolve_left hκ1
      simp [he, hw0]
    obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (L : ℂ × ℝ →ₗ[ℝ] ℂ × ℂ) hinj
    exact hd.eventually_ne ⟨K, hK⟩
  have hne : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ disc, ε ≠ 0 → S (z, ε) ≠ (0, 0) := by
    refine (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
      (P := fun ε z => ε ≠ 0 → S (z, ε) ≠ (0, 0)) ?_
    intro z hz
    have sw : Tendsto (fun p : ℝ × ℂ => (p.2, p.1)) (𝓝 (0, z)) (𝓝 (z, 0)) :=
      (continuous_swap.tendsto ((0 : ℝ), z))
    by_cases hz0 : a0 z = 0 ∧ b0 z = 0
    · have := sw.eventually (eventually_nhdsWithin_iff.1 (hloc z hz hz0.1 hz0.2))
      filter_upwards [this] with p hp hp0
      apply hp
      intro h
      exact hp0 (congrArg Prod.snd h)
    · have h1 : S (z, 0) ≠ (0, 0) := by
        rw [near0 z (dsub z hz)]
        intro h
        exact hz0 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      have h2 := (hS z 0 hδ0).continuousAt.eventually_ne h1
      filter_upwards [sw.eventually h2] with p hp _
      exact hp
  have or_of : ∀ z ε, S (z, ε) ≠ (0, 0) → u ε z ≠ 0 ∨ v ε z ≠ 0 := by
    intro z ε h
    by_contra hc
    push Not at hc
    exact h (Prod.ext hc.1 hc.2)
  -- boundary curvature
  let Ψ : ℂ × ℝ → ℝ := fun p =>
    ‖cross (Ω p (Complex.I * p.1)) (Ω' p (Complex.I * p.1) (Complex.I * p.1) + Ω p (-p.1))‖ /
      ‖Ω p (Complex.I * p.1)‖ ^ 3 * ‖Ω p (Complex.I * p.1)‖
  have hcross : Continuous fun p : E3 × E3 => cross p.1 p.2 := by
    have : (fun p : E3 × E3 => cross p.1 p.2) = fun p => WithLp.toLp 2
      ![p.1 1 * p.2 2 - p.1 2 * p.2 1, p.1 2 * p.2 0 - p.1 0 * p.2 2,
        p.1 0 * p.2 1 - p.1 1 * p.2 0] := by
      funext p; exact cr_apply _ _
    rw [this]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hΨc : ∀ z, ‖z‖ = 1 → ContinuousAt Ψ (z, 0) := by
    intro z hz
    have c1 : ContinuousAt (fun p : ℂ × ℝ => Complex.I * p.1) (z, 0) := by fun_prop
    have c2 : ContinuousAt (fun p : ℂ × ℝ => -p.1) (z, 0) := by fun_prop
    have o := (hΩ z 0 hδ0).continuousAt
    have o' := hΩ'c z 0 hδ0
    have x1 := o.clm_apply c1
    have x2 := ((o'.clm_apply c1).clm_apply c1).add (o.clm_apply c2)
    have x3 : ContinuousAt (fun p : ℂ × ℝ => cross (Ω p (Complex.I * p.1))
        (Ω' p (Complex.I * p.1) (Complex.I * p.1) + Ω p (-p.1))) (z, 0) :=
      ContinuousAt.comp (g := fun p : E3 × E3 => cross p.1 p.2) hcross.continuousAt (x1.prodMk x2)
    refine (x3.norm.div (x1.norm.pow 3) ?_).mul x1.norm
    have hzd : z ∈ disc := by simp [disc, hz]
    have e : ‖Ω (z, 0) (Complex.I * z)‖ = V (a0 z) (b0 z) := by
      change ‖om (u 0 z) (v 0 z) (Complex.I * z)‖ = _
      rw [(h0 z (dsub z hzd)).1, (h0 z (dsub z hzd)).2, om_norm, norm_mul, hz]; simp
    change ‖Ω (z, 0) (Complex.I * z)‖ ^ 3 ≠ 0
    rw [e]
    exact pow_ne_zero _ (V_pos (lim_ne z hz)).ne'
  have hΨ0 : ∀ z, ‖z‖ = 1 → Ψ (z, 0) ≤ (Hf z).re := by
    intro z hz
    have hzd : z ∈ disc := by simp [disc, hz]
    have hzb := dsub z hzd
    have hzb' : z ∈ Metric.ball (0 : ℂ) (27 / 25) :=
      Metric.ball_subset_ball (by norm_num) hzb
    have hA := ((a0s.contDiffAt (Metric.isOpen_ball.mem_nhds hzb')).differentiableAt
      (by simp)).hasFDerivAt
    have hB := ((b0s.contDiffAt (Metric.isOpen_ball.mem_nhds hzb')).differentiableAt
      (by simp)).hasFDerivAt
    obtain ⟨L, hL, eL⟩ := om_deriv hA hB
    have hL' : HasFDerivAt (fun z => Ω (z, 0)) L z := by
      refine hL.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hzb] with w hw
      change om (u 0 w) (v 0 w) = _
      rw [(h0 w hw).1, (h0 w hw).2]
    have eΩ' : Ω' (z, 0) = L := (hΩd z 0 hδ0).unique hL'
    have eΩ : Ω (z, 0) = om (a0 z) (b0 z) := by
      change om (u 0 z) (v 0 z) = _
      rw [(h0 z hzb).1, (h0 z hzb).2]
    simp only [Ψ]
    rw [eΩ', eΩ, eL]
    exact (curv_le hz (V_pos (lim_ne z hz))).trans (hcurv z hz _ _ hA hB)
  have hΨ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      Ψ (z, ε) < (Hf z).re + 1 / 1000 := by
    refine (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually
      (P := fun ε z => Ψ (z, ε) < (Hf z).re + 1 / 1000) ?_
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have c1 : ContinuousAt (fun p : ℝ × ℂ => Ψ (p.2, p.1)) (0, z) :=
      ContinuousAt.comp (g := Ψ) (f := fun p : ℝ × ℂ => (p.2, p.1)) (hΨc z hz1) (by fun_prop)
    have c2 : ContinuousAt (fun p : ℝ × ℂ => (Hf p.2).re + 1 / 1000) (0, z) := by
      have : ContinuousAt (fun p : ℝ × ℂ => Hf p.2) (0, z) :=
        ContinuousAt.comp (g := Hf) (f := fun p : ℝ × ℂ => p.2) (hHd _ hz1.le).continuousAt
          continuousAt_snd
      exact (Complex.continuous_re.continuousAt.comp this).add continuousAt_const
    exact c1.eventually_lt c2 (by have := hΨ0 z hz1; simp only; linarith)
  have hHc : Continuous fun θ : ℝ => (Hf (circleMap 0 1 θ)).re + 1 / 1000 := by
    have : Continuous fun θ : ℝ => Hf (circleMap 0 1 θ) :=
      ContinuousOn.comp_continuous (s := Metric.closedBall 0 1)
        (fun z hz => (hHd _ (by simpa using hz)).continuousAt.continuousWithinAt)
        (continuous_circleMap 0 1) (fun θ => circleMap_mem_closedBall 0 zero_le_one θ)
    exact (Complex.continuous_re.comp this).add continuous_const
  have hbtc : ∀ ε, |ε| < δ → (∀ z ∈ Metric.sphere (0 : ℂ) 1, Ψ (z, ε) < (Hf z).re + 1 / 1000) →
      boundaryTotalCurvature (F ε) < 4 * Real.pi := by
    intro ε hε hb
    have cm : ∀ θ, circleMap 0 1 θ ∈ disc := fun θ => circleMap_mem_closedBall 0 zero_le_one θ
    have dcm : ∀ θ : ℝ, HasDerivAt (circleMap 0 1) (Complex.I * circleMap 0 1 θ) θ := fun θ => by
      have := hasDerivAt_circleMap 0 1 θ; rwa [mul_comm] at this
    have D1 : ∀ θ, HasDerivAt (boundaryCurve (F ε))
        (Ω (circleMap 0 1 θ, ε) (Complex.I * circleMap 0 1 θ)) θ := fun θ =>
      ((hF ε hε).hf _ (dsub _ (cm θ))).comp_hasDerivAt θ (dcm θ)
    have D1' : deriv (boundaryCurve (F ε)) =
        fun θ => Ω (circleMap 0 1 θ, ε) (Complex.I * circleMap 0 1 θ) :=
      funext fun θ => (D1 θ).deriv
    have D2 : ∀ θ, HasDerivAt (fun θ => Ω (circleMap 0 1 θ, ε) (Complex.I * circleMap 0 1 θ))
        (Ω' (circleMap 0 1 θ, ε) (Complex.I * circleMap 0 1 θ) (Complex.I * circleMap 0 1 θ) +
          Ω (circleMap 0 1 θ, ε) (-circleMap 0 1 θ)) θ := by
      intro θ
      have k1 : HasDerivAt (fun θ => Ω (circleMap 0 1 θ, ε))
          (Ω' (circleMap 0 1 θ, ε) (Complex.I * circleMap 0 1 θ)) θ :=
        (hΩd (circleMap 0 1 θ) ε hε).comp_hasDerivAt θ (dcm θ)
      have k2 := k1.clm_apply ((dcm θ).const_mul Complex.I)
      refine k2.congr_deriv ?_
      congr 2
      rw [← mul_assoc, Complex.I_mul_I]; ring
    have eI : boundaryTotalCurvature (F ε) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ (circleMap 0 1 θ, ε) := by
      unfold boundaryTotalCurvature
      rw [D1']
      congr 1; funext θ
      rw [(D2 θ).deriv]
    rw [eI]
    have hpi := Real.pi_pos
    by_cases hint : IntervalIntegrable (fun θ => Ψ (circleMap 0 1 θ, ε)) volume 0 (2 * Real.pi)
    · have m := intervalIntegral.integral_mono_on (by positivity) hint
        (hHc.intervalIntegrable 0 (2 * Real.pi))
        (fun θ _ => (hb _ (circleMap_mem_sphere 0 zero_le_one θ)).le)
      have i2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ((Hf (circleMap 0 1 θ)).re + 1 / 1000) =
          2 * Real.pi * (Hf 0).re + 2 * Real.pi * (1 / 1000) := by
        have hHc' : Continuous fun θ : ℝ => (Hf (circleMap 0 1 θ)).re :=
          (hHc.sub (continuous_const (y := (1 / 1000 : ℝ)))).congr fun θ => by simp
        rw [intervalIntegral.integral_add (hHc'.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _), mean_re Hf hHd, intervalIntegral.integral_const]
        simp
      rw [i2] at m
      nlinarith
    · rw [intervalIntegral.integral_undef hint]; positivity
  -- choice of the sequence
  have hemb : ∀ᶠ ε in 𝓝 (0 : ℝ), Set.InjOn (F 0) (Metric.sphere 0 1) →
      Set.InjOn (F ε) (Metric.sphere 0 1) := by
    by_cases hi : Set.InjOn (F 0) (Metric.sphere 0 1)
    · refine (embedded_stable F Ω hδ (by norm_num : (1 : ℝ) < 21 / 20) (fun ε hε => (hF ε hε).hf)
        (fun ε hε => (hF ε hε).f0) (fun z => (hΩ z 0 hδ0).continuousAt) (fun z hz => ?_) hi).mono
        fun ε h _ => h
      refine ⟨V (a0 z) (b0 z), V_pos (lim_ne z hz), fun w => ?_⟩
      change ‖om (u 0 z) (v 0 z) w‖ = _
      have hzb := dsub z (by simp [disc, hz])
      rw [(h0 z hzb).1, (h0 z hzb).2, om_norm]
    · exact Eventually.of_forall fun ε h => absurd h hi
  obtain ⟨η, hη, Hη⟩ := Metric.eventually_nhds_iff.1 (hne.and (hΨ.and hemb))
  set η' := min η δ with hη'
  have hη'0 : 0 < η' := lt_min hη hδ
  let e : ℕ → ℝ := fun n => η' / (n + 2)
  have e_pos : ∀ n, 0 < e n := fun n => by positivity
  have e_lt : ∀ n, |e n| < η' := fun n => by
    rw [abs_of_pos (e_pos n)]
    exact div_lt_self hη'0 (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  have e_δ : ∀ n, |e n| < δ := fun n => (e_lt n).trans_le (min_le_right _ _)
  have e_η : ∀ n, dist (e n) 0 < η := fun n => by
    simpa using (e_lt n).trans_le (min_le_left _ _)
  have e_lim : Tendsto e atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have nz : ∀ n, ∀ z ∈ disc, u (e n) z ≠ 0 ∨ v (e n) z ≠ 0 := fun n z hz =>
    or_of z (e n) ((Hη (e_η n)).1 z hz (e_pos n).ne')
  refine ⟨fun n => F (e n), F 0, (hF 0 hδ0).congr fun z hz => ⟨(h0 z hz).1.symm, (h0 z hz).2.symm⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, fun n z hz => (hF _ (e_δ n)).conformal hz (nz n z hz)⟩
  · exact fun n => ⟨(hF _ (e_δ n)).smooth, fun z hz => (hF _ (e_δ n)).immersed hz (nz n z hz)⟩
  · intro n z hz
    have hp := (hfam _ (e_δ n)).2.1 z (dsub z hz)
    exact (hF _ (e_δ n)).mean hz (nz n z hz) hp.1 hp.2
  · intro k hk
    rw [Metric.tendstoUniformlyOn_iff]
    intro c hc
    have U1 := e_lim.eventually (unif Ω (fun z _ => (hΩ z 0 hδ0).continuousAt) (half_pos hc))
    have U2 := e_lim.eventually (unif Ω' (fun z _ => hΩ'c z 0 hδ0) (half_pos hc))
    filter_upwards [U1, U2] with n h1 h2 z hz
    refine lt_of_le_of_lt ?_ (half_lt_self hc)
    rw [dist_eq_norm]
    refine ContinuousMultilinearMap.opNorm_le_bound (half_pos hc).le fun m => ?_
    rw [sub_apply]
    interval_cases k
    · rw [iteratedFDerivWithin_zero_apply, iteratedFDerivWithin_zero_apply]
      have := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun z => F 0 z - F (e n) z) (f' := fun z => Ω (z, 0) - Ω (z, e n)) (C := c / 2)
        (x := 0) (y := z)
        (fun w hw => (((hF 0 hδ0).hf w (dsub w hw)).sub
          ((hF _ (e_δ n)).hf w (dsub w hw))).hasFDerivWithinAt)
        (fun w hw => by rw [← dist_eq_norm]; exact (h1 w hw).le)
        (Metric.mem_closedBall_self zero_le_one) hz
      rw [(hF 0 hδ0).f0, (hF _ (e_δ n)).f0] at this
      have hz1 : ‖z‖ ≤ 1 := by simpa [disc] using hz
      simp only [sub_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this ⊢
      exact this.trans (mul_le_of_le_one_right (half_pos hc).le hz1)
    · rw [iteratedFDerivWithin_one_apply (disc_unique z hz),
        iteratedFDerivWithin_one_apply (disc_unique z hz), fw1 0 hδ0 z hz, fw1 _ (e_δ n) z hz,
        ← sub_apply]
      simp only [Finset.univ_unique, Finset.prod_singleton]
      refine ContinuousLinearMap.le_of_opNorm_le _ ?_ _
      rw [← dist_eq_norm]; exact (h1 z hz).le
    · rw [iteratedFDerivWithin_two_apply _ disc_unique hz,
        iteratedFDerivWithin_two_apply _ disc_unique hz, fw2 0 hδ0 z hz, fw2 _ (e_δ n) z hz,
        ← sub_apply, ← sub_apply, Fin.prod_univ_two, ← mul_assoc]
      refine ContinuousLinearMap.le_of_opNorm_le _ ?_ _
      refine ContinuousLinearMap.le_of_opNorm_le _ ?_ _
      rw [← dist_eq_norm]; exact (h2 z hz).le
  · exact fun n => hbtc _ (e_δ n) (Hη (e_η n)).2.1
  · exact hbtc 0 hδ0 (Hη (by simpa using hη)).2.1
  · exact fun hi n => (Hη (e_η n)).2.2 hi

/-- Stronger than `main` in another direction than `solution_embedded`: the limit has only one branch
point, `0`. Its boundary curve is not embedded. Not used for `main`. -/
private theorem solution_strong :
    ∃ (f : ℕ → ℂ → E3) (H : ℕ → ℝ) (g : ℂ → E3),
      (∀ n, SmoothOnDisc (f n) ∧ ∀ z ∈ disc, ImmersedAt (f n) z) ∧
      (∀ n, H n ≠ 0 ∧ ∀ z ∈ disc, meanCurvature (f n) z = H n) ∧
      (SmoothOnDisc g ∧ (∀ z ∈ disc, z ≠ 0 → ImmersedAt g z) ∧ IsBranchPoint g 0) ∧
      TendstoC2 f g ∧
      (∀ n, boundaryTotalCurvature (f n) < 4 * Real.pi) ∧
      boundaryTotalCurvature g < 4 * Real.pi := by
  obtain ⟨f, g, hg, h1, h2, h3, h4, h5, -⟩ := assembly a0 b0 a0_smooth b0_smooth
    (fun z hz => lim_pde hz) (fun _ _ => 1) (fun _ => contDiff_const) (fun _ z => by simp [dbar])
    (fun t ht z => by
      rw [norm_one, mul_one, Wt, Real.exp_le_one_iff]
      have := mul_nonneg ht.le (sq_nonneg ‖z‖)
      linarith)
    (fun z hz az bz => by
      have z0 : z = 0 := by
        by_contra h
        rcases lim_ne h with h1 | h1
        · exact h1 az
        · exact h1 bz
      subst z0
      obtain ⟨A, hA, eA⟩ := a0_deriv0
      obtain ⟨B, hB, eB⟩ := b0_deriv0
      exact ⟨by simp, Complex.I * cs 0, 0, mul_ne_zero Complex.I_ne_zero (cs_ne 0), by simp,
        ⟨A, hA, eA⟩, ⟨B, hB, fun v => by rw [eB, zero_mul]⟩, fun t _ => by simp [Wt]; norm_num⟩)
    Hf (fun z hz => Hf_diff hz) (by rw [Hf_zero]; norm_num) (fun z hz A B => lim_curv hz)
  refine ⟨f, fun _ => 1, g, h1, fun n => ⟨one_ne_zero, h2 n⟩, ⟨hg.smooth, fun z hz hz0 =>
    hg.immersed hz (lim_ne hz0), ?_⟩, h3, h4, h5⟩
  obtain ⟨A, hA, eA⟩ := a0_deriv0
  obtain ⟨B, hB, eB⟩ := b0_deriv0
  exact branch_at hg (by simp [disc]) hA hB (mul_ne_zero Complex.I_ne_zero (cs_ne 0)) eA
    (κ2 := 0) (fun v => by rw [eB, zero_mul]) lim_zero.1 lim_zero.2

/-! ### A limit whose boundary is a great circle run once

`W = Qe / Pe` has degree five, `|W| = 1` on the unit circle with winding number one, and two double
critical points `± pe` in the disc. -/

noncomputable def be : ℝ := Real.sqrt 58

lemma be_sq : be ^ 2 = 58 := Real.sq_sqrt (by norm_num)
lemma be_lo : 76 / 10 < be := by
  unfold be; rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma be_hi : be < 762 / 100 := by
  unfold be; rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma be_sqC : (be : ℂ) ^ 2 = 58 := by exact_mod_cast be_sq

noncomputable def Pe (z : ℂ) : ℂ := 8 * z ^ 4 + 4 * be * z ^ 2 + 1
noncomputable def Qe (z : ℂ) : ℂ := z ^ 5 + 4 * be * z ^ 3 + 8 * z
noncomputable def Re' (z : ℂ) : ℂ := Complex.I * (4 * z ^ 4 - 5 * be * z ^ 2 + 4)

lemma Pe_deriv (z : ℂ) : HasDerivAt Pe (32 * z ^ 3 + 8 * be * z) z := by
  have := ((((hasDerivAt_id z).pow 4).const_mul (8 : ℂ)).add
    (((hasDerivAt_id z).pow 2).const_mul (4 * be : ℂ))).add_const 1
  refine (this.congr_deriv ?_)
  simp; ring

lemma Qe_deriv (z : ℂ) : HasDerivAt Qe (5 * z ^ 4 + 12 * be * z ^ 2 + 8) z := by
  have := (((hasDerivAt_id z).pow 5).add
    (((hasDerivAt_id z).pow 3).const_mul (4 * be : ℂ))).add ((hasDerivAt_id z).const_mul (8 : ℂ))
  refine (this.congr_deriv ?_)
  simp; ring

lemma Re_deriv (z : ℂ) : HasDerivAt Re' (Complex.I * (16 * z ^ 3 - 10 * be * z)) z := by
  have := ((((((hasDerivAt_id z).pow 4).const_mul (4 : ℂ)).sub
    (((hasDerivAt_id z).pow 2).const_mul (5 * be : ℂ))).add_const 4)).const_mul Complex.I
  refine (this.congr_deriv ?_)
  simp; ring

lemma Re_W (z : ℂ) : Re' z ^ 2 = -2 * (Pe z * (5 * z ^ 4 + 12 * be * z ^ 2 + 8) -
    (32 * z ^ 3 + 8 * be * z) * Qe z) := by
  unfold Re' Pe Qe
  linear_combination (4 * z ^ 4 - 5 * be * z ^ 2 + 4) ^ 2 * Complex.I_sq + 7 * z ^ 4 * be_sqC

lemma PQe_ne (z : ℂ) : Pe z * (starRingEnd ℂ) (Pe z) + Qe z * (starRingEnd ℂ) (Qe z) ≠ 0 := by
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
  intro h
  have h1 : Complex.normSq (Pe z) + Complex.normSq (Qe z) = 0 := by exact_mod_cast h
  have h2 : Pe z = 0 := Complex.normSq_eq_zero.1 (by
    linarith [Complex.normSq_nonneg (Pe z), Complex.normSq_nonneg (Qe z)])
  have h3 : Qe z = 0 := Complex.normSq_eq_zero.1 (by
    linarith [Complex.normSq_nonneg (Pe z), Complex.normSq_nonneg (Qe z)])
  have z0 : z ≠ 0 := by
    intro h4; rw [h4] at h2; simp [Pe] at h2
  have h5 : z ^ 4 + 4 * be * z ^ 2 + 8 = 0 := by
    have : z * (z ^ 4 + 4 * be * z ^ 2 + 8) = 0 := by rw [← h3]; unfold Qe; ring
    exact (mul_eq_zero.1 this).resolve_left z0
  unfold Pe at h2
  have h6 : (z ^ 2) ^ 2 = 1 := by linear_combination (1 / 7 : ℂ) * h2 - (1 / 7 : ℂ) * h5
  have h7 : 4 * be * z ^ 2 = (-9 : ℂ) := by linear_combination h5 - h6
  have h8 : (16 * 58 : ℂ) = 81 := by
    linear_combination (4 * be * z ^ 2 - 9) * h7 - 16 * be ^ 2 * h6 - 16 * be_sqC
  norm_num at h8

lemma QPe_ne (z : ℂ) : Qe z * (starRingEnd ℂ) (Qe z) + Pe z * (starRingEnd ℂ) (Pe z) ≠ 0 := by
  rw [add_comm]; exact PQe_ne z

noncomputable def ae : ℂ → ℂ := aF Re' Pe Qe
noncomputable def ce : ℂ → ℂ := aF Re' Qe Pe

lemma e_pde (z : ℂ) :
    dbar ae z = 2 * (q (ae z) (ce z) * (starRingEnd ℂ) (ce z)) ∧
    dbar ce z = -(2 * (q (ae z) (ce z) * (starRingEnd ℂ) (ae z))) :=
  aF_pde (Re_deriv z) (Pe_deriv z) (Qe_deriv z) (PQe_ne z) (Re_W z)

lemma aFe_smooth {R P Q : ℂ → ℂ} (hR : ContDiff ℝ ∞ R) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hD : ∀ z, P z * (starRingEnd ℂ) (P z) + Q z * (starRingEnd ℂ) (Q z) ≠ 0) :
    ContDiff ℝ ∞ (aF R P Q) := by
  have hcj : ContDiff ℝ ∞ (fun z : ℂ => (starRingEnd ℂ) z) := Complex.conjCLE.contDiff
  exact (hR.mul (hcj.comp hP)).mul
    (((hP.mul (hcj.comp hP)).add (hQ.mul (hcj.comp hQ))).inv hD)

lemma Pe_smooth : ContDiff ℝ ∞ Pe := by unfold Pe; fun_prop
lemma Qe_smooth : ContDiff ℝ ∞ Qe := by unfold Qe; fun_prop
lemma Re_smooth : ContDiff ℝ ∞ Re' := by unfold Re'; fun_prop

lemma ae_smooth : ContDiff ℝ ∞ ae := aFe_smooth Re_smooth Pe_smooth Qe_smooth PQe_ne
lemma ce_smooth : ContDiff ℝ ∞ ce := aFe_smooth Re_smooth Qe_smooth Pe_smooth QPe_ne

/-! ### Zeros of the limit spinor -/

noncomputable def pe : ℝ := Real.sqrt ((5 * be - Real.sqrt 1386) / 8)

lemma sr_lo : 372 / 10 < Real.sqrt 1386 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sr_hi : Real.sqrt 1386 < 3723 / 100 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma pe_sq : pe ^ 2 = (5 * be - Real.sqrt 1386) / 8 :=
  Real.sq_sqrt (by linarith [be_lo, sr_hi])

lemma pe_sq_lo : 9 / 100 < pe ^ 2 := by rw [pe_sq]; linarith [be_lo, sr_hi]
lemma pe_sq_hi : pe ^ 2 < 12 / 100 := by rw [pe_sq]; linarith [be_hi, sr_lo]
lemma pe_pos : 0 < pe := by
  have h : 0 ≤ pe := Real.sqrt_nonneg _
  have := pe_sq_lo
  exact lt_of_le_of_ne h (by rintro h; rw [← h] at this; norm_num at this)
lemma pe_hi : pe < 35 / 100 := by
  have := pe_sq_hi; have := pe_pos; nlinarith

lemma pe_eq : 4 * pe ^ 4 - 5 * be * pe ^ 2 + 4 = 0 := by
  have h1 : pe ^ 4 = ((5 * be - Real.sqrt 1386) / 8) ^ 2 := by rw [← pe_sq]; ring
  have h2 : Real.sqrt 1386 ^ 2 = 1386 := Real.sq_sqrt (by norm_num)
  rw [h1, pe_sq]
  linear_combination (1 / 16 : ℝ) * h2 - (25 / 16 : ℝ) * be_sq

lemma Re_zero {z : ℂ} (hz : ‖z‖ ≤ 1) (h : Re' z = 0) : z = pe ∨ z = -pe := by
  have h1 : 4 * z ^ 4 - 5 * be * z ^ 2 + 4 = 0 :=
    (mul_eq_zero.1 h).resolve_left Complex.I_ne_zero
  have h2 : (4 * pe ^ 4 - 5 * be * pe ^ 2 + 4 : ℂ) = 0 := by exact_mod_cast pe_eq
  have h3 : (z ^ 2 - pe ^ 2) * ((pe : ℂ) ^ 2 * z ^ 2 - 1) = 0 := by
    linear_combination (pe : ℂ) ^ 2 / 4 * h1 - z ^ 2 / 4 * h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · have : (z - pe) * (z + pe) = 0 := by linear_combination h4
    rcases mul_eq_zero.1 this with h5 | h5
    · left; linear_combination h5
    · right; linear_combination h5
  · exfalso
    have h5 : ((pe ^ 2 : ℝ) : ℂ) * z ^ 2 = 1 := by push_cast; linear_combination h4
    have h6 := congrArg norm h5
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_one] at h6
    have h7 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    have := pe_sq_hi
    nlinarith [sq_nonneg ‖z‖]

lemma e_ne {z : ℂ} (hR : Re' z ≠ 0) : ae z ≠ 0 ∨ ce z ≠ 0 := by
  by_cases hP : Pe z = 0
  · right
    have hQ : Qe z ≠ 0 := by
      intro hQ; apply PQe_ne z; rw [hP, hQ]; simp
    exact mul_ne_zero (mul_ne_zero hR ((map_ne_zero _).2 hQ)) (inv_ne_zero (QPe_ne z))
  · left
    exact mul_ne_zero (mul_ne_zero hR ((map_ne_zero _).2 hP)) (inv_ne_zero (PQe_ne z))

lemma e_zero {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : ae z = 0) (h2 : ce z = 0) : z = pe ∨ z = -pe := by
  apply Re_zero hz
  by_contra hR
  rcases e_ne hR with h | h
  · exact h h1
  · exact h h2

/-- At the zeros the spinor is `(z - p)` times a vector whose first entry is the larger one. -/
lemma e_lin {z : ℂ} (h : z = pe ∨ z = -pe) : ae z = 0 ∧ ce z = 0 ∧ ∃ κ1 κ2 : ℂ, κ1 ≠ 0 ∧
    ‖κ2‖ ≤ ‖κ1‖ ∧ (∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt ae A z ∧ ∀ v, A v = κ1 * v) ∧
    ∃ B : ℂ →L[ℝ] ℂ, HasFDerivAt ce B z ∧ ∀ v, B v = κ2 * v := by
  have hs : z ^ 2 = (pe : ℂ) ^ 2 := by rcases h with h | h <;> rw [h] <;> ring
  have hz2 : z ^ 2 = ((pe ^ 2 : ℝ) : ℂ) := by rw [hs]; push_cast; ring
  have hnz : ‖z‖ = pe := by
    rcases h with h | h <;> rw [h] <;> simp [abs_of_pos pe_pos]
  have hR0 : Re' z = 0 := by
    have h2 : (4 * pe ^ 4 - 5 * be * pe ^ 2 + 4 : ℂ) = 0 := by exact_mod_cast pe_eq
    have h4 : z ^ 4 = (pe : ℂ) ^ 4 := by
      calc z ^ 4 = (z ^ 2) ^ 2 := by ring
        _ = _ := by rw [hs]; ring
    unfold Re'; rw [h4, hs, h2, mul_zero]
  have b1 := be_lo
  have b2 := be_hi
  have s1 := pe_sq_lo
  have s2 := pe_sq_hi
  have p1 := pe_pos
  have p2 := pe_hi
  have nP : ‖Pe z‖ = 8 * (pe ^ 2) ^ 2 + 4 * be * pe ^ 2 + 1 := by
    have : Pe z = ((8 * (pe ^ 2) ^ 2 + 4 * be * pe ^ 2 + 1 : ℝ) : ℂ) := by
      unfold Pe
      rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz2]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have nQ : ‖Qe z‖ = pe * ((pe ^ 2) ^ 2 + 4 * be * pe ^ 2 + 8) := by
    have : Qe z = z * (((pe ^ 2) ^ 2 + 4 * be * pe ^ 2 + 8 : ℝ) : ℂ) := by
      unfold Qe
      rw [show z ^ 5 = z * (z ^ 2) ^ 2 by ring, show z ^ 3 = z * z ^ 2 by ring, hz2]
      push_cast; ring
    rw [this, norm_mul, hnz, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hQP : ‖Qe z‖ ≤ ‖Pe z‖ := by
    rw [nP, nQ]
    set s := pe ^ 2
    have : 0 ≤ be * s := by positivity
    have h9 : pe * (s ^ 2 + 4 * be * s + 8) ≤ 35 / 100 * (s ^ 2 + 4 * be * s + 8) := by gcongr
    nlinarith
  have hP0 : 0 < ‖Pe z‖ := by rw [nP]; positivity
  have hdR : Complex.I * (16 * z ^ 3 - 10 * be * z) ≠ 0 := by
    refine mul_ne_zero Complex.I_ne_zero ?_
    have e : 16 * z ^ 3 - 10 * be * z = z * ((16 * pe ^ 2 - 10 * be : ℝ) : ℂ) := by
      rw [show z ^ 3 = z * z ^ 2 by ring, hz2]; push_cast; ring
    rw [e]
    refine mul_ne_zero ?_ ?_
    · rw [← norm_pos_iff, hnz]; exact p1
    · have : (16 * pe ^ 2 - 10 * be : ℝ) ≠ 0 := by linarith
      exact_mod_cast this
  obtain ⟨A, hA, eA⟩ := aF_deriv (Re_deriv z) (Pe_deriv z) (Qe_deriv z) (PQe_ne z)
  obtain ⟨B, hB, eB⟩ := aF_deriv (Re_deriv z) (Qe_deriv z) (Pe_deriv z) (QPe_ne z)
  set D := (Pe z * (starRingEnd ℂ) (Pe z) + Qe z * (starRingEnd ℂ) (Qe z))⁻¹ with hD
  have hD' : (Qe z * (starRingEnd ℂ) (Qe z) + Pe z * (starRingEnd ℂ) (Pe z))⁻¹ = D := by
    rw [hD, add_comm]
  have hD0 : D ≠ 0 := inv_ne_zero (PQe_ne z)
  refine ⟨by simp [ae, aF, hR0], by simp [ce, aF, hR0],
    Complex.I * (16 * z ^ 3 - 10 * be * z) * (starRingEnd ℂ) (Pe z) * D,
    Complex.I * (16 * z ^ 3 - 10 * be * z) * (starRingEnd ℂ) (Qe z) * D, ?_, ?_,
    ⟨A, hA, fun v => ?_⟩, ⟨B, hB, fun v => ?_⟩⟩
  · exact mul_ne_zero (mul_ne_zero hdR ((map_ne_zero _).2 (norm_pos_iff.1 hP0))) hD0
  · rw [norm_mul, norm_mul, norm_mul _ D, norm_mul _ ((starRingEnd ℂ) (Pe z)), RCLike.norm_conj,
      RCLike.norm_conj]
    gcongr
  · rw [eA, hR0]; ring
  · rw [eB, hR0, hD']; ring

/-! ### The boundary of the new limit: embedded, total curvature below `4π` -/

lemma circ_conj {z : ℂ} (hz : ‖z‖ = 1) : z * (starRingEnd ℂ) z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp

lemma Pe_conj (z : ℂ) : (starRingEnd ℂ) (Pe z) =
    8 * (starRingEnd ℂ) z ^ 4 + 4 * be * (starRingEnd ℂ) z ^ 2 + 1 := by
  simp only [Pe, map_add, map_mul, map_pow, map_ofNat, map_one, Complex.conj_ofReal]
lemma Qe_conj (z : ℂ) : (starRingEnd ℂ) (Qe z) =
    (starRingEnd ℂ) z ^ 5 + 4 * be * (starRingEnd ℂ) z ^ 3 + 8 * (starRingEnd ℂ) z := by
  simp only [Qe, map_add, map_mul, map_pow, map_ofNat, Complex.conj_ofReal]

/-- on the unit circle `Q = z⁵ conj P` -/
lemma Qe_circ {z : ℂ} (hz : ‖z‖ = 1) : Qe z = z ^ 5 * (starRingEnd ℂ) (Pe z) := by
  have h := circ_conj hz
  rw [Pe_conj]
  generalize (starRingEnd ℂ) z = y at h
  unfold Qe
  linear_combination (-(8 * z * ((z * y) ^ 3 + (z * y) ^ 2 + z * y + 1)) -
    4 * be * z ^ 3 * (z * y + 1)) * h

lemma PQ_circ {z : ℂ} (hz : ‖z‖ = 1) : Qe z * (starRingEnd ℂ) (Qe z) =
    Pe z * (starRingEnd ℂ) (Pe z) := by
  have h : Complex.normSq (Qe z) = Complex.normSq (Pe z) := by
    rw [Qe_circ hz]; simp [Complex.normSq_eq_norm_sq, hz]
  rw [Complex.mul_conj, Complex.mul_conj, h]

lemma Pe_circ_ne {z : ℂ} (hz : ‖z‖ = 1) : Pe z ≠ 0 := by
  intro h
  apply PQe_ne z
  rw [PQ_circ hz, h]; simp

/-- `W` is injective on the unit circle. -/
lemma W_inj {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : Qe z * Pe w = Qe w * Pe z) : z = w := by
  have cz := circ_conj hz
  have cw := circ_conj hw
  have z0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have w0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  have ez : (starRingEnd ℂ) z = z⁻¹ := eq_inv_of_mul_eq_one_right cz
  have ew : (starRingEnd ℂ) w = w⁻¹ := eq_inv_of_mul_eq_one_right cw
  set X : ℝ := (z * w).re with hX
  set Y : ℝ := (z * (starRingEnd ℂ) w).re with hY
  have nX : |X| ≤ 1 := by
    have := Complex.abs_re_le_norm (z * w); rwa [norm_mul, hz, hw, one_mul] at this
  have nY : |Y| ≤ 1 := by
    have := Complex.abs_re_le_norm (z * (starRingEnd ℂ) w)
    rwa [norm_mul, RCLike.norm_conj, hz, hw, one_mul] at this
  have eX : (X : ℂ) = (z * w + z⁻¹ * w⁻¹) / 2 := by
    rw [hX, Complex.re_eq_add_conj, map_mul, ez, ew]
  have eY : (Y : ℂ) = (z * w⁻¹ + z⁻¹ * w) / 2 := by
    rw [hY, Complex.re_eq_add_conj, map_mul, Complex.conj_conj, ez, ew]
  by_contra hne
  have hzw : z - w ≠ 0 := sub_ne_zero.2 hne
  have e : (z - w) * (z ^ 2 * w ^ 2) * ((32 * X ^ 2 + 8 * be * (2 * Y - 7) * X + 4 * Y ^ 2 - 126 * Y
      + 16 * be ^ 2 - 81 : ℝ) : ℂ) = Qe z * Pe w - Qe w * Pe z := by
    push_cast
    rw [eX, eY]
    unfold Qe Pe
    field_simp
    ring
  rw [h, sub_self] at e
  have h0 := (mul_eq_zero.1 e).resolve_left
    (mul_ne_zero hzw (mul_ne_zero (pow_ne_zero _ z0) (pow_ne_zero _ w0)))
  have h1 : 32 * X ^ 2 + 8 * be * (2 * Y - 7) * X + 4 * Y ^ 2 - 126 * Y + 16 * be ^ 2 - 81 = 0 := by
    exact_mod_cast h0
  rw [abs_le] at nX nY
  have b1 := be_lo
  have b2 := be_hi
  have h2 : be * (7 - 2 * Y) * X ≤ be * (7 - 2 * Y) * 1 :=
    mul_le_mul_of_nonneg_left nX.2 (mul_nonneg (by linarith) (by linarith))
  have h3 : be * (7 - 2 * Y) ≤ 762 / 100 * (7 - 2 * Y) :=
    mul_le_mul_of_nonneg_right b2.le (by linarith)
  nlinarith [be_sq, sq_nonneg X, sq_nonneg Y]

/-- a map to the sphere with differential `om ae ce` -/
noncomputable def sph (z : ℂ) : E3 := WithLp.toLp 2
  ![-2 * (aF Qe Pe Qe z).re, 2 * (aF Qe Pe Qe z).im, 2 * (aF Pe Pe Qe z).re]

lemma sph_deriv (z : ℂ) : HasFDerivAt sph (om (ae z) (ce z)) z := by
  have hD := PQe_ne z
  obtain ⟨A, hA, eA⟩ := aF_deriv (Qe_deriv z) (Pe_deriv z) (Qe_deriv z) hD
  obtain ⟨B, hB, eB⟩ := aF_deriv (Pe_deriv z) (Pe_deriv z) (Qe_deriv z) hD
  have hi := mul_inv_cancel₀ hD
  have hW := Re_W z
  set i := (Pe z * (starRingEnd ℂ) (Pe z) + Qe z * (starRingEnd ℂ) (Qe z))⁻¹ with hidef
  have ci : (starRingEnd ℂ) i = i := by
    rw [hidef]; simp only [map_inv₀, map_add, map_mul, Complex.conj_conj]
    rw [mul_comm ((starRingEnd ℂ) (Pe z)), mul_comm ((starRingEnd ℂ) (Qe z))]
  have va : ae z = Re' z * (starRingEnd ℂ) (Pe z) * i := rfl
  have vb : ce z = Re' z * (starRingEnd ℂ) (Qe z) * i := by
    unfold ce aF; rw [add_comm (Qe z * _)]
  set P1 : ℂ := 32 * z ^ 3 + 8 * be * z
  set Q1 : ℂ := 5 * z ^ 4 + 12 * be * z ^ 2 + 8
  set w : ℂ := Pe z * Q1 - P1 * Qe z with hw
  have kA : ∀ v, A v = (starRingEnd ℂ) (Pe z) ^ 2 * w * v * i ^ 2 -
      (starRingEnd ℂ) ((starRingEnd ℂ) (Qe z) ^ 2 * w * v * i ^ 2) := by
    intro v
    rw [eA, hw]
    simp only [map_mul, map_pow, map_sub, Complex.conj_conj, ci]
    linear_combination (-(Q1 * v * (starRingEnd ℂ) (Pe z) +
      Qe z * ((starRingEnd ℂ) P1 * (starRingEnd ℂ) v)) * i) * hi
  have kB : ∀ v, B v = -((starRingEnd ℂ) (Pe z) * (starRingEnd ℂ) (Qe z) * w * v * i ^ 2) -
      (starRingEnd ℂ) ((starRingEnd ℂ) (Pe z) * (starRingEnd ℂ) (Qe z) * w * v * i ^ 2) := by
    intro v
    rw [eB, hw]
    simp only [map_mul, map_pow, map_sub, Complex.conj_conj, ci]
    linear_combination (-(P1 * v * (starRingEnd ℂ) (Pe z) +
      Pe z * ((starRingEnd ℂ) P1 * (starRingEnd ℂ) v)) * i) * hi
  have h1 := (((Complex.reCLM.hasFDerivAt.comp z hA).const_mul (-2)).smul_const (bas 0)).add
    (((Complex.imCLM.hasFDerivAt.comp z hA).const_mul 2).smul_const (bas 1))
  have h2 := h1.add (((Complex.reCLM.hasFDerivAt.comp z hB).const_mul 2).smul_const (bas 2))
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · refine ContinuousLinearMap.ext fun v => ?_
    have c1 : (ae z ^ 2 - ce z ^ 2) * v = -2 * ((starRingEnd ℂ) (Pe z) ^ 2 * w * v * i ^ 2) +
        2 * ((starRingEnd ℂ) (Qe z) ^ 2 * w * v * i ^ 2) := by
      rw [va, vb]
      linear_combination ((starRingEnd ℂ) (Pe z) ^ 2 - (starRingEnd ℂ) (Qe z) ^ 2) * i ^ 2 * v * hW
    have c2 : Complex.I * (ae z ^ 2 + ce z ^ 2) * v = Complex.I *
        (-2 * ((starRingEnd ℂ) (Pe z) ^ 2 * w * v * i ^ 2) -
        2 * ((starRingEnd ℂ) (Qe z) ^ 2 * w * v * i ^ 2)) := by
      rw [va, vb]
      linear_combination Complex.I * ((starRingEnd ℂ) (Pe z) ^ 2 + (starRingEnd ℂ) (Qe z) ^ 2) *
        i ^ 2 * v * hW
    have c3 : 2 * ae z * ce z * v = -4 *
        ((starRingEnd ℂ) (Pe z) * (starRingEnd ℂ) (Qe z) * w * v * i ^ 2) := by
      rw [va, vb]
      linear_combination 2 * (starRingEnd ℂ) (Pe z) * (starRingEnd ℂ) (Qe z) * i ^ 2 * v * hW
    rw [om, fo_apply, c1, c2, c3]
    have kAv := kA v
    have kBv := kB v
    generalize (starRingEnd ℂ) (Pe z) ^ 2 * w * v * i ^ 2 = G at *
    generalize (starRingEnd ℂ) (Qe z) ^ 2 * w * v * i ^ 2 = K at *
    generalize (starRingEnd ℂ) (Pe z) * (starRingEnd ℂ) (Qe z) * w * v * i ^ 2 = J at *
    ext j
    fin_cases j <;> simp [bas, kAv, kBv] <;> ring
  · ext j
    fin_cases j <;> simp [sph, bas]

lemma sph_inj {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : sph z = sph w) : z = w := by
  have c0 : -2 * (aF Qe Pe Qe z).re = -2 * (aF Qe Pe Qe w).re := congrArg (fun x : E3 => x 0) h
  have c1 : 2 * (aF Qe Pe Qe z).im = 2 * (aF Qe Pe Qe w).im := congrArg (fun x : E3 => x 1) h
  have hX : aF Qe Pe Qe z = aF Qe Pe Qe w := Complex.ext (by linarith) (by linarith)
  have val : ∀ x : ℂ, ‖x‖ = 1 → aF Qe Pe Qe x * (2 * Pe x) = Qe x := by
    intro x hx
    have hP := Pe_circ_ne hx
    have hP' : (starRingEnd ℂ) (Pe x) ≠ 0 := (map_ne_zero _).2 hP
    unfold aF
    rw [PQ_circ hx]
    field_simp
    ring
  apply W_inj hz hw
  rw [← val z hz, ← val w hw, hX]; ring

/-! ### Boundary curvature of the new limit -/

/-- The boundary of the new limit is a unit circle, so its geodesic curvature vanishes and its
curvature density is its speed `V`, which is below `3/2 - Re z²`. -/
lemma e_curv {z : ℂ} (hz : ‖z‖ = 1) (A B : ℂ →L[ℝ] ℂ) (hA : HasFDerivAt ae A z)
    (hB : HasFDerivAt ce B z) :
    (|KK (ae z) (ce z) (A (Complex.I * z)) (B (Complex.I * z))| +
      |NN (ae z) (ce z) (A (Complex.I * z)) (B (Complex.I * z)) z|) / V (ae z) (ce z)
      ≤ (3 / 2 - z ^ 2 : ℂ).re := by
  have cz := circ_conj hz
  have z0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hD := PQe_ne z
  have hP := Pe_circ_ne hz
  have hP' : (starRingEnd ℂ) (Pe z) ≠ 0 := (map_ne_zero _).2 hP
  -- the numbers x = Re z², y = Im z²
  set x := (z ^ 2).re with hx
  set y := (z ^ 2).im with hy
  have hn : Complex.normSq (z ^ 2) = 1 := by rw [Complex.normSq_eq_norm_sq, norm_pow, hz]; norm_num
  have hxy : x ^ 2 + y ^ 2 = 1 := by rw [← hn, Complex.normSq_apply]; ring
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hx2 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have b1 := be_lo
  have b2 := be_hi
  have cz2 : z ^ 2 * (starRingEnd ℂ) z ^ 2 = 1 := by rw [← mul_pow, cz, one_pow]
  have ex : 2 * (x : ℂ) = z ^ 2 + (starRingEnd ℂ) z ^ 2 := by
    rw [hx, Complex.re_eq_add_conj, map_pow]; ring
  have eR : Re' z = Complex.I * z ^ 2 * ((8 * x - 5 * be : ℝ) : ℂ) := by
    push_cast; unfold Re'
    linear_combination (-4 * Complex.I * z ^ 2) * ex - 4 * Complex.I * cz2
  have nR : Complex.normSq (Re' z) = (8 * x - 5 * be) ^ 2 := by
    rw [eR, Complex.normSq_mul, Complex.normSq_mul, hn, Complex.normSq_ofReal, Complex.normSq_I]
    ring
  have nP : Complex.normSq (Pe z) = 977 + 72 * be * x + 32 * x ^ 2 := by
    have e : Pe z = z ^ 2 * (8 * z ^ 2 + ((4 * be : ℝ) : ℂ) + (starRingEnd ℂ) (z ^ 2)) := by
      rw [map_pow]; push_cast; unfold Pe; linear_combination -cz2
    rw [e, Complex.normSq_mul, hn, Complex.normSq_apply]
    have r1 : (8 * z ^ 2 + ((4 * be : ℝ) : ℂ) + (starRingEnd ℂ) (z ^ 2)).re = 9 * x + 4 * be := by
      rw [Complex.add_re, Complex.add_re, Complex.conj_re, Complex.ofReal_re,
        show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      ring
    have r2 : (8 * z ^ 2 + ((4 * be : ℝ) : ℂ) + (starRingEnd ℂ) (z ^ 2)).im = 7 * y := by
      rw [Complex.add_im, Complex.add_im, Complex.conj_im, Complex.ofReal_im,
        show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]
      ring
    rw [r1, r2]
    linear_combination 49 * hxy + 16 * be_sq
  have hRne : Re' z ≠ 0 := by
    rw [← Complex.normSq_pos, nR]
    have : 8 * x - 5 * be ≠ 0 := by linarith
    positivity
  have hV := V_pos (e_ne hRne)
  have nQ : Complex.normSq (Qe z) = Complex.normSq (Pe z) := by
    have := PQ_circ hz
    rw [Complex.mul_conj, Complex.mul_conj] at this
    exact_mod_cast this
  have hP0 : 0 < Complex.normSq (Pe z) := Complex.normSq_pos.2 hP
  -- the conformal factor
  have va : ae z = Re' z * (2 * Pe z)⁻¹ := by
    unfold ae aF; rw [PQ_circ hz]; field_simp; ring
  have hQ : Qe z ≠ 0 := by rw [← Complex.normSq_pos, nQ]; exact hP0
  have hQ' : (starRingEnd ℂ) (Qe z) ≠ 0 := (map_ne_zero _).2 hQ
  have vb : ce z = Re' z * (2 * Qe z)⁻¹ := by
    unfold ce aF; rw [← PQ_circ hz]; field_simp; ring
  have eV : V (ae z) (ce z) = (8 * x - 5 * be) ^ 2 / (2 * (977 + 72 * be * x + 32 * x ^ 2)) := by
    unfold V
    rw [va, vb]
    simp only [Complex.normSq_mul, Complex.normSq_inv, nQ, nR, ← nP]
    rw [show Complex.normSq (2 : ℂ) = 4 by rw [Complex.normSq_eq_norm_sq]; norm_num]
    field_simp
    ring
  -- derivatives along the circle
  obtain ⟨A', hA', eA⟩ := aF_deriv (Re_deriv z) (Pe_deriv z) (Qe_deriv z) hD
  obtain ⟨B', hB', eB⟩ := aF_deriv (Re_deriv z) (Qe_deriv z) (Pe_deriv z) (QPe_ne z)
  have eAA : A = A' := hA.unique hA'
  have eBB : B = B' := hB.unique hB'
  have hi := mul_inv_cancel₀ hD
  have hWc := congrArg (starRingEnd ℂ) (Re_W z)
  have z1 : (starRingEnd ℂ) z = z⁻¹ := eq_inv_of_mul_eq_one_right cz
  have k1 : (starRingEnd ℂ) (Re' z) * (Complex.I * (16 * z ^ 3 - 10 * be * z) * z) +
      Re' z * ((starRingEnd ℂ) (Complex.I * (16 * z ^ 3 - 10 * be * z)) * (starRingEnd ℂ) z) =
      4 * (Re' z * (starRingEnd ℂ) (Re' z)) := by
    unfold Re'
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      z1]
    field_simp
    ring
  have k2 : ((starRingEnd ℂ) (Pe z) * ((32 * z ^ 3 + 8 * be * z) * z) +
      (starRingEnd ℂ) (Qe z) * ((5 * z ^ 4 + 12 * be * z ^ 2 + 8) * z)) +
      (Pe z * ((starRingEnd ℂ) (32 * z ^ 3 + 8 * be * z) * (starRingEnd ℂ) z) +
      Qe z * ((starRingEnd ℂ) (5 * z ^ 4 + 12 * be * z ^ 2 + 8) * (starRingEnd ℂ) z)) =
      5 * (Pe z * (starRingEnd ℂ) (Pe z) + Qe z * (starRingEnd ℂ) (Qe z)) := by
    unfold Pe Qe
    simp only [map_mul, map_add, map_pow, map_ofNat, map_one, Complex.conj_ofReal, z1]
    field_simp
    ring
  have hD' : (Qe z * (starRingEnd ℂ) (Qe z) + Pe z * (starRingEnd ℂ) (Pe z))⁻¹ =
      (Pe z * (starRingEnd ℂ) (Pe z) + Qe z * (starRingEnd ℂ) (Qe z))⁻¹ := by rw [add_comm]
  have wa : ae z = Re' z * (starRingEnd ℂ) (Pe z) *
      (Pe z * (starRingEnd ℂ) (Pe z) + Qe z * (starRingEnd ℂ) (Qe z))⁻¹ := rfl
  have wb : ce z = Re' z * (starRingEnd ℂ) (Qe z) *
      (Pe z * (starRingEnd ℂ) (Pe z) + Qe z * (starRingEnd ℂ) (Qe z))⁻¹ := by
    rw [← hD']; rfl
  have a1 := eA (Complex.I * z)
  have b1' := eB (Complex.I * z)
  rw [← eAA] at a1
  rw [← eBB, hD'] at b1'
  have ci : (starRingEnd ℂ) (Pe z * (starRingEnd ℂ) (Pe z) + Qe z * (starRingEnd ℂ) (Qe z))⁻¹ =
      (Pe z * (starRingEnd ℂ) (Pe z) + Qe z * (starRingEnd ℂ) (Qe z))⁻¹ := by
    simp only [map_inv₀, map_add, map_mul, Complex.conj_conj]
    rw [mul_comm ((starRingEnd ℂ) (Pe z)), mul_comm ((starRingEnd ℂ) (Qe z))]
  have hVc : (V (ae z) (ce z) : ℂ) = Re' z * (starRingEnd ℂ) (Re' z) *
      (Pe z * (starRingEnd ℂ) (Pe z) + Qe z * (starRingEnd ℂ) (Qe z))⁻¹ := by
    unfold V
    push_cast
    rw [← Complex.mul_conj, ← Complex.mul_conj, wa, wb]
    simp only [map_mul, Complex.conj_conj, ci]
    linear_combination (Re' z * (starRingEnd ℂ) (Re' z) *
      (Pe z * (starRingEnd ℂ) (Pe z) + Qe z * (starRingEnd ℂ) (Qe z))⁻¹) * hi
  simp only [map_mul, map_pow, map_neg, map_sub, map_ofNat, Complex.conj_I] at a1 b1' hWc
  generalize (Pe z * (starRingEnd ℂ) (Pe z) + Qe z * (starRingEnd ℂ) (Qe z))⁻¹ = i at *
  generalize Complex.I * (16 * z ^ 3 - 10 * be * z) = R1 at *
  generalize 32 * z ^ 3 + 8 * be * z = P1 at *
  generalize 5 * z ^ 4 + 12 * be * z ^ 2 + 8 = Q1 at *
  have hK : KK (ae z) (ce z) (A (Complex.I * z)) (B (Complex.I * z)) = 0 := by
    have e : (starRingEnd ℂ) (ae z) * A (Complex.I * z) + (starRingEnd ℂ) (ce z) *
        B (Complex.I * z) = Complex.I * ((starRingEnd ℂ) (Re' z) * (R1 * z) * i -
          Re' z * (starRingEnd ℂ) (Re' z) * ((starRingEnd ℂ) (Pe z) * (P1 * z) +
            (starRingEnd ℂ) (Qe z) * (Q1 * z)) * i ^ 2) := by
      rw [a1, b1', wa, wb]
      simp only [map_mul, Complex.conj_conj, ci]
      linear_combination (Complex.I * (starRingEnd ℂ) (Re' z) * (R1 * z) * i -
        Complex.I * (starRingEnd ℂ) (Re' z) * Re' z * ((starRingEnd ℂ) (Pe z) * (P1 * z) +
          (starRingEnd ℂ) (Qe z) * (Q1 * z) - (Pe z * ((starRingEnd ℂ) P1 * (starRingEnd ℂ) z) +
          Qe z * ((starRingEnd ℂ) Q1 * (starRingEnd ℂ) z))) * i ^ 2) * hi
    have e2 := Complex.sub_conj ((starRingEnd ℂ) (ae z) * A (Complex.I * z) +
      (starRingEnd ℂ) (ce z) * B (Complex.I * z))
    have e4 : (((2 * ((starRingEnd ℂ) (ae z) * A (Complex.I * z) +
        (starRingEnd ℂ) (ce z) * B (Complex.I * z)).im : ℝ) : ℂ) + V (ae z) (ce z)) * Complex.I
        = 0 := by
      rw [add_mul, ← e2, e, hVc]
      simp only [map_mul, map_sub, map_add, map_pow, Complex.conj_conj, Complex.conj_I, ci]
      linear_combination Complex.I * i * k1 - Complex.I * Re' z * (starRingEnd ℂ) (Re' z) * i ^ 2 * k2
        - 5 * Complex.I * Re' z * (starRingEnd ℂ) (Re' z) * i * hi
    have e5 := (mul_eq_zero.1 e4).resolve_right Complex.I_ne_zero
    have e6 : 2 * ((starRingEnd ℂ) (ae z) * A (Complex.I * z) +
        (starRingEnd ℂ) (ce z) * B (Complex.I * z)).im + V (ae z) (ce z) = 0 := by exact_mod_cast e5
    unfold KK; linarith
  have hN : |NN (ae z) (ce z) (A (Complex.I * z)) (B (Complex.I * z)) z| ≤ V (ae z) (ce z) ^ 2 := by
    have e : ae z * B (Complex.I * z) - ce z * A (Complex.I * z) =
        Complex.I * (starRingEnd ℂ) z / 2 * (V (ae z) (ce z) : ℂ) ^ 2 := by
      rw [hVc, a1, b1', wa, wb]
      linear_combination (-(Complex.I * (starRingEnd ℂ) z / 2 * Re' z ^ 2 * i ^ 2)) * hWc
    unfold NN
    rw [e, abs_mul, abs_two]
    have h1 := Complex.abs_re_le_norm (Complex.I * z * (Complex.I * (starRingEnd ℂ) z / 2 *
      (V (ae z) (ce z) : ℂ) ^ 2))
    have h2 : ‖Complex.I * z * (Complex.I * (starRingEnd ℂ) z / 2 * (V (ae z) (ce z) : ℂ) ^ 2)‖ =
        V (ae z) (ce z) ^ 2 / 2 := by
      simp [hz, abs_of_pos hV]; ring
    linarith
  have e3 : (3 / 2 - z ^ 2 : ℂ).re = 3 / 2 - x := by
    rw [Complex.sub_re, ← hx]; norm_num
  have hbd : V (ae z) (ce z) ≤ 3 / 2 - x := by
    have hden : 0 < 977 + 72 * be * x + 32 * x ^ 2 := by rw [← nP]; exact hP0
    rw [eV, div_le_iff₀ (by positivity)]
    have t1 : 0 ≤ (296 * be - 1954) * (1 + x) := mul_nonneg (by linarith) (by linarith)
    have t2 : 0 ≤ (144 * be - 32) * (1 - x ^ 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    have t3 : x ^ 3 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (x + 1)]
    nlinarith [be_sq]
  rw [hK, abs_zero, zero_add, e3, div_le_iff₀ hV]
  nlinarith

/-! ### The direction of the perturbation -/

lemma dbar_hol {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) : dbar f z = 0 := by
  unfold dbar
  rw [h.fderiv_restrictScalars ℝ]
  change fderiv ℂ f z 1 + Complex.I * fderiv ℂ f z Complex.I = 0
  have : fderiv ℂ f z Complex.I = Complex.I * fderiv ℂ f z 1 := by
    rw [← smul_eq_mul, ← map_smul]; simp
  rw [this, ← mul_assoc, Complex.I_mul_I]; ring

/-- two magnetic translates of the Gaussian, centred at the zeros `± pe` -/
noncomputable def bet (t : ℝ) (z : ℂ) : ℂ :=
  ((Real.exp (-(t / 2) * pe ^ 2) / 2 : ℝ) : ℂ) *
    (Complex.exp (((t * pe : ℝ) : ℂ) * z) + Complex.exp (((-(t * pe) : ℝ) : ℂ) * z))

lemma bet_hol (t : ℝ) : Differentiable ℂ (bet t) := by unfold bet; fun_prop

lemma bet_smooth (t : ℝ) : ContDiff ℝ ∞ (bet t) := by unfold bet; fun_prop

lemma bet_le (t : ℝ) (ht : 0 < t) (z : ℂ) : Wt t z * ‖bet t z‖ ≤ 1 := by
  have hsq : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← sq_abs z.re]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
  have key : ∀ s : ℝ, s ^ 2 = 1 → Real.exp (-(t / 2) * ‖z‖ ^ 2) * Real.exp (-(t / 2) * pe ^ 2) *
      ‖Complex.exp (((s * (t * pe) : ℝ) : ℂ) * z)‖ ≤ 1 := by
    intro s hs
    rw [Complex.norm_exp, Complex.re_ofReal_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    have h1 : 0 ≤ t / 2 * ((s * z.re - pe) ^ 2 + (‖z‖ ^ 2 - z.re ^ 2)) :=
      mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (by linarith))
    have h2 : (s * z.re - pe) ^ 2 = z.re ^ 2 - 2 * s * z.re * pe + pe ^ 2 := by
      linear_combination z.re ^ 2 * hs
    rw [h2] at h1
    linarith
  have k1 := key 1 (by norm_num)
  have k2 := key (-1) (by norm_num)
  rw [one_mul] at k1
  rw [neg_one_mul] at k2
  unfold bet Wt
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h3 := norm_add_le (Complex.exp (((t * pe : ℝ) : ℂ) * z))
    (Complex.exp (((-(t * pe) : ℝ) : ℂ) * z))
  have h4 : 0 ≤ Real.exp (-(t / 2) * ‖z‖ ^ 2) * Real.exp (-(t / 2) * pe ^ 2) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  rw [mul_add] at h5
  linarith

lemma bet_ge (t : ℝ) {z : ℂ} (h : z = pe ∨ z = -pe) : 1 / 2 ≤ Wt t z * ‖bet t z‖ := by
  have hnz : ‖z‖ = pe := by
    rcases h with h | h <;> rw [h] <;> simp [abs_of_pos pe_pos]
  have e : bet t z = ((Real.exp (-(t / 2) * pe ^ 2) / 2 *
      (Real.exp (t * pe * pe) + Real.exp (-(t * pe * pe))) : ℝ) : ℂ) := by
    unfold bet
    rcases h with h | h
    · rw [h]; push_cast; congr 3; ring_nf
    · rw [h]; push_cast; rw [add_comm]; congr 3 <;> ring_nf
  unfold Wt
  rw [e, hnz, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : Real.exp (-(t / 2) * pe ^ 2) * (Real.exp (-(t / 2) * pe ^ 2) * Real.exp (t * pe * pe))
      = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; ring
  have h2 : 0 ≤ Real.exp (-(t / 2) * pe ^ 2) * (Real.exp (-(t / 2) * pe ^ 2) *
      Real.exp (-(t * pe * pe))) := by positivity
  linarith

/-! ### The strong form: embedded boundary curves -/

/-- The simultaneous witness: one sequence `f n`, one limit `g` and one real `p` with all of the
stronger properties at once, in this order.
* surfaces: `C^∞` up to the boundary, conformal immersions of the closed disc, mean curvature 1;
* limit: `C^∞` up to the boundary; off `± p` a conformal immersion of mean curvature 1; at `± p` a
  conformal branch point with exponent 3;
* convergence: `C²` on the closed disc, and `C²_loc` on the open disc;
* `∫ κ dσ < 4π` for the curvature in three-space, for all surfaces and for the limit;
* `∫ κ_g dσ < 4π` and `∫ |κ_g| dσ < 4π` for the geodesic curvature, for all surfaces and the limit;
* all boundary curves are injective.
`solution_embedded` and `main` are deduced from this theorem, so they are about the same sequence. -/
private theorem solution_conformal :
    ∃ (f : ℕ → ℂ → E3) (g : ℂ → E3) (p : ℝ), 0 < p ∧ p < 1 ∧
      (∀ n, SmoothOnDisc (f n)) ∧
      (∀ n, ∀ z ∈ disc, ConformalImmersedAt (f n) z) ∧
      (∀ n, ∀ z ∈ disc, meanCurvature (f n) z = 1) ∧
      SmoothOnDisc g ∧
      (∀ z ∈ disc, z ≠ p → z ≠ -p → ConformalImmersedAt g z ∧ meanCurvature g z = 1) ∧
      IsConformalBranchPoint g p 3 ∧ IsConformalBranchPoint g (-p) 3 ∧
      TendstoC2 f g ∧ TendstoC2Loc f g ∧
      (∀ n, boundaryTotalCurvature (f n) < 4 * Real.pi) ∧
      boundaryTotalCurvature g < 4 * Real.pi ∧
      (∀ n, boundaryGeodesicCurvature (f n) < 4 * Real.pi ∧
        boundaryAbsGeodesicCurvature (f n) < 4 * Real.pi) ∧
      (boundaryGeodesicCurvature g < 4 * Real.pi ∧
        boundaryAbsGeodesicCurvature g < 4 * Real.pi) ∧
      (∀ n, Set.InjOn (f n) (Metric.sphere 0 1)) ∧ Set.InjOn g (Metric.sphere 0 1) := by
  have hpn : ∀ z : ℂ, (z = pe ∨ z = -pe) → ‖z‖ < 1 := by
    intro z h
    have : ‖z‖ = pe := by rcases h with h | h <;> rw [h] <;> simp [abs_of_pos pe_pos]
    rw [this]; linarith [pe_hi]
  obtain ⟨f, g, hg, h1, h2, h3, h4, h5, h6, h7⟩ := assembly ae ce ae_smooth.contDiffOn
    ce_smooth.contDiffOn (fun z _ => e_pde z) bet bet_smooth (fun t z => dbar_hol (bet_hol t z))
    bet_le (fun z hz az cz => by
      have hz1 : ‖z‖ ≤ 1 := by simpa [disc] using hz
      have hp := e_zero hz1 az cz
      obtain ⟨-, -, κ1, κ2, k1, k2, k3, k4⟩ := e_lin hp
      exact ⟨hpn z hp, κ1, κ2, k1, k2, k3, k4, fun t _ => bet_ge t hp⟩)
    (fun z => 3 / 2 - z ^ 2) (fun z _ => by fun_prop) (by norm_num) (fun z hz A B => e_curv hz A B)
  have hbr : ∀ z : ℂ, (z = pe ∨ z = -pe) → IsConformalBranchPoint g z 3 := by
    intro z h
    obtain ⟨a00, c00, κ1, κ2, k1, -, ⟨A, hA, eA⟩, ⟨B, hB, eB⟩⟩ := e_lin h
    exact branch_at_conformal hg (by simpa [disc] using (hpn z h).le) hA hB k1 eA eB a00 c00
  have hgi : Set.InjOn g (Metric.sphere 0 1) := by
    intro z hz w hw he
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have hw1 : ‖w‖ = 1 := by simpa using hw
    have := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x => g x - sph x) (f' := fun x => om (ae x) (ce x) - om (ae x) (ce x)) (C := 0)
      (x := w) (y := z)
      (fun x hx => ((hg.hf x (hg.mem hx)).sub (sph_deriv x)).hasFDerivWithinAt)
      (fun x _ => by simp) (Metric.sphere_subset_closedBall hw) (Metric.sphere_subset_closedBall hz)
    rw [zero_mul] at this
    have e := norm_le_zero_iff.1 this
    refine sph_inj hz1 hw1 ?_
    rw [he] at e
    have e' : g w - sph z - (g w - sph w) = sph w - sph z := by abel
    rw [e'] at e
    exact (sub_eq_zero.1 e).symm
  have hne : ∀ z ∈ disc, z ≠ pe → z ≠ -pe → ae z ≠ 0 ∨ ce z ≠ 0 := by
    intro z hz z1 z2
    by_contra hc
    push Not at hc
    rcases e_zero (by simpa [disc] using hz) hc.1 hc.2 with h | h
    · exact z1 h
    · exact z2 h
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → z ∈ disc := fun z hz => by simp [disc, hz]
  have hgc : ∀ z : ℂ, ‖z‖ = 1 → ConformalImmersedAt g z := by
    intro z hz
    refine hg.conformal (hcirc z hz) (hne z (hcirc z hz) ?_ ?_)
    · intro h; have := hpn z (Or.inl h); linarith
    · intro h; have := hpn z (Or.inr h); linarith
  have geo : ∀ F : ℂ → E3, SmoothOnDisc F → (∀ z : ℂ, ‖z‖ = 1 → ConformalImmersedAt F z) →
      boundaryTotalCurvature F < 4 * Real.pi →
      boundaryGeodesicCurvature F < 4 * Real.pi ∧ boundaryAbsGeodesicCurvature F < 4 * Real.pi := by
    intro F hF1 hF2 hF3
    obtain ⟨k1, k2⟩ := geodesic_total_le hF1.c2 fun z hz => (hF2 z hz).immersed
    exact ⟨k1.trans_lt hF3, k2.trans_lt hF3⟩
  exact ⟨f, g, pe, pe_pos, by linarith [pe_hi], fun n => (h1 n).1, h7, h2, hg.smooth,
    fun z hz z1 z2 => ⟨hg.conformal hz (hne z hz z1 z2),
      hg.mean hz (hne z hz z1 z2) (e_pde z).1 (e_pde z).2⟩,
    hbr _ (Or.inl rfl), hbr _ (Or.inr rfl), h3, tendstoC2_loc h3, h4, h5,
    fun n => geo (f n) (h1 n).1 (fun z hz => h7 n z (hcirc z hz)) (h4 n),
    geo g hg.smooth hgc h5, h6 hgi, hgi⟩

/-- Stronger than `main`: all maps are `C^∞` up to the boundary, the limit is immersed on the closed
disc except at two interior branch points `± p`, it satisfies the strict curvature bound as well, and
all boundary curves, those of the surfaces `f n` and that of the limit, are embedded. -/
private theorem solution_embedded :
    ∃ (f : ℕ → ℂ → E3) (H : ℕ → ℝ) (g : ℂ → E3) (p : ℝ), 0 < p ∧ p < 1 ∧
      (∀ n, SmoothOnDisc (f n) ∧ ∀ z ∈ disc, ImmersedAt (f n) z) ∧
      (∀ n, H n ≠ 0 ∧ ∀ z ∈ disc, meanCurvature (f n) z = H n) ∧
      (SmoothOnDisc g ∧ (∀ z ∈ disc, z ≠ p → z ≠ -p → ImmersedAt g z) ∧
        IsBranchPoint g p ∧ IsBranchPoint g (-p)) ∧
      TendstoC2 f g ∧
      (∀ n, boundaryTotalCurvature (f n) < 4 * Real.pi) ∧
      boundaryTotalCurvature g < 4 * Real.pi ∧
      (∀ n, Set.InjOn (f n) (Metric.sphere 0 1)) ∧ Set.InjOn g (Metric.sphere 0 1) := by
  obtain ⟨f, g, p, hp0, hp1, f1, f2, f3, g1, g2, b1, b2, c1, -, k1, k2, -, -, i1, i2⟩ :=
    solution_conformal
  exact ⟨f, fun _ => 1, g, p, hp0, hp1, fun n => ⟨f1 n, fun z hz => (f2 n z hz).immersed⟩,
    fun n => ⟨one_ne_zero, f3 n⟩, ⟨g1, fun z hz z1 z2 => (g2 z hz z1 z2).1.immersed,
      b1.isBranchPoint, b2.isBranchPoint⟩, c1, k1, k2, i1, i2⟩

/-! ### Checks of the definitions (not used for the result) -/

/-- The differential vanishes at a branch point, so a branch point is not an immersed point. -/
private lemma IsBranchPoint.not_immersed {g : ℂ → E3} {p : ℂ} (h : IsBranchPoint g p) :
    fderivWithin ℝ g disc p = 0 ∧ ¬ ImmersedAt g p := by
  obtain ⟨hp, m, hm, L, -, φ, hs, h0, h1, -, -, ho⟩ := h
  have hd : HasFDerivAt φ (fderiv ℝ φ p) p :=
    ((h1.contDiffAt (φ.open_source.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
  have hpow : fderiv ℝ (fun w => φ w ^ m) p = 0 := by
    rw [(hd.pow m).fderiv, h0, zero_pow (by omega)]; simp
  have h2 := (isLittleO_iff.1 ho one_pos).self_of_nhdsWithin hp
  rw [hpow] at h2
  have h3 : fderivWithin ℝ g disc p = 0 := by
    have : m - 1 ≠ 0 := by omega
    simpa [this] using h2
  refine ⟨h3, fun hi => ?_⟩
  unfold ImmersedAt at hi
  rw [h3] at hi
  exact one_ne_zero (hi (a₁ := 1) (a₂ := 0) (by simp))

/-- A branch point is isolated: all other points nearby are immersed points. -/
private lemma IsBranchPoint.isolated {g : ℂ → E3} {p : ℂ} (h : IsBranchPoint g p) :
    ∀ᶠ z in 𝓝[disc] p, z ≠ p → ImmersedAt g z := by
  obtain ⟨hp, m, hm, L, hL, φ, hs, h0, h1, h2, -, ho⟩ := h
  have ht : φ p ∈ φ.target := φ.map_source hs
  obtain ⟨K, s, hsn, hK⟩ :=
    (h2.contDiffAt (φ.open_target.mem_nhds ht)).exists_lipschitzOnWith
  obtain ⟨c, -, hc⟩ := LinearMap.exists_antilipschitzWith (L : ℂ →ₗ[ℝ] E3)
    (LinearMap.ker_eq_bot.2 hL)
  have hc' : ∀ x, ‖x‖ ≤ c * ‖L x‖ := fun x => by
    have := hc.le_mul_dist x 0
    simpa using this
  have hφc : ContinuousAt φ p := φ.continuousAt hs
  have n1 : ∀ᶠ z in 𝓝 p, s ∈ 𝓝 (φ z) := hφc.eventually (eventually_mem_nhds_iff.2 hsn)
  have n2 : ∀ᶠ z in 𝓝 p, z ∈ φ.source := φ.open_source.mem_nhds hs
  have hε : (0 : ℝ) < 1 / (2 * (c + 1) * (K + 1) ^ m) := by positivity
  filter_upwards [nhdsWithin_le_nhds n1, nhdsWithin_le_nhds n2, isLittleO_iff.1 ho hε]
    with z z1 z2 z3 hzp
  unfold ImmersedAt
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hd : HasFDerivAt φ (fderiv ℝ φ z) z :=
    ((h1.contDiffAt (φ.open_source.mem_nhds z2)).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ z)) (φ z) :=
    ((h2.contDiffAt (φ.open_target.mem_nhds (φ.map_source z2))).differentiableAt
      (by simp)).hasFDerivAt
  have hid : fderiv ℝ φ.symm (φ z) (fderiv ℝ φ z v) = v := by
    have e1 : HasFDerivAt (fun w : ℂ => w)
        ((fderiv ℝ φ.symm (φ z)).comp (fderiv ℝ φ z)) z := by
      refine (hd'.comp z hd).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds z2] with w hw
      exact (φ.left_inv hw).symm
    have := congrArg (fun T : ℂ →L[ℝ] ℂ => T v) (e1.unique (hasFDerivAt_id z))
    simpa using this
  have a1 : ‖v‖ ≤ (K + 1) * ‖fderiv ℝ φ z v‖ := by
    have b1 := ContinuousLinearMap.le_of_opNorm_le _
      (norm_fderiv_le_of_lipschitzOn ℝ z1 hK) (fderiv ℝ φ z v)
    rw [hid] at b1
    exact b1.trans (by gcongr; linarith)
  have a2 : ‖z - p‖ ≤ (K + 1) * ‖φ z‖ := by
    have b1 := hK.dist_le_mul (φ z) (mem_of_mem_nhds z1) (φ p) (mem_of_mem_nhds hsn)
    rw [φ.left_inv z2, φ.left_inv hs, h0, dist_eq_norm, dist_zero_right] at b1
    exact b1.trans (by gcongr; linarith)
  have hpow : fderiv ℝ (fun w => φ w ^ m) z v = m * φ z ^ (m - 1) * fderiv ℝ φ z v := by
    rw [(hd.pow m).fderiv]; simp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have a3 : ‖φ z‖ ^ (m - 1) * ‖fderiv ℝ φ z v‖ ≤ ‖fderiv ℝ (fun w => φ w ^ m) z v‖ := by
    rw [hpow, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hm1
  have a4 : ‖L (fderiv ℝ (fun w => φ w ^ m) z v)‖ ≤
      1 / (2 * (c + 1) * (K + 1) ^ m) * ‖z - p‖ ^ (m - 1) * ‖v‖ := by
    have b1 := ContinuousLinearMap.le_of_opNorm_le _ z3 v
    rw [sub_apply, hv, zero_sub, norm_neg] at b1
    simpa using b1
  have ht0 : 0 < ‖z - p‖ ^ (m - 1) := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hzp)) _
  have hKm : ((K : ℝ) + 1) ^ m = (K + 1) ^ (m - 1) * (K + 1) := by
    rw [← pow_succ]; congr 1; omega
  have a5 : ‖z - p‖ ^ (m - 1) * ‖v‖ ≤ 1 / 2 * (‖z - p‖ ^ (m - 1) * ‖v‖) := by
    calc ‖z - p‖ ^ (m - 1) * ‖v‖
        ≤ ((K + 1) * ‖φ z‖) ^ (m - 1) * ((K + 1) * ‖fderiv ℝ φ z v‖) := by gcongr
      _ = (K + 1) ^ m * (‖φ z‖ ^ (m - 1) * ‖fderiv ℝ φ z v‖) := by rw [hKm, mul_pow]; ring
      _ ≤ (K + 1) ^ m * ((c + 1) * ‖L (fderiv ℝ (fun w => φ w ^ m) z v)‖) := by
          refine mul_le_mul_of_nonneg_left (a3.trans ((hc' _).trans ?_)) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (K + 1) ^ m * ((c + 1) *
          (1 / (2 * (c + 1) * (K + 1) ^ m) * ‖z - p‖ ^ (m - 1) * ‖v‖)) := by gcongr
      _ = _ := by field_simp
  have a6 : ‖z - p‖ ^ (m - 1) * ‖v‖ ≤ 0 := by linarith
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right a6 ht0)

/-- `x + i y ↦ (x, y, 0)` -/
private noncomputable def plane : ℂ →L[ℝ] E3 := fo 1 (-Complex.I) 0

private lemma plane_apply (v : ℂ) : plane v = WithLp.toLp 2 ![v.re, v.im, 0] := by
  unfold plane; rw [fo_apply]; ext i; fin_cases i <;> simp

private lemma plane_injective : Function.Injective plane := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [plane_apply] at hv
  exact Complex.ext (congrArg (fun x : E3 => x 0) hv) (congrArg (fun x : E3 => x 1) hv)

/-- The boundary of the flat unit disc has geodesic curvature 1, so the sign in the definition of
`geodesicCurvature` is the usual one. -/
private lemma geodesic_flat (θ : ℝ) : geodesicCurvature plane θ = 1 := by
  have d1' : deriv (boundaryCurve plane) = fun θ => plane (circleMap 0 1 θ * Complex.I) :=
    funext fun θ => ((plane.hasFDerivAt (x := circleMap 0 1 θ)).comp_hasDerivAt θ
      (hasDerivAt_circleMap 0 1 θ)).deriv
  have d2' : deriv (fun θ => plane (circleMap 0 1 θ * Complex.I)) θ =
      plane (circleMap 0 1 θ * Complex.I * Complex.I) :=
    ((plane.hasFDerivAt (x := circleMap 0 1 θ * Complex.I)).comp_hasDerivAt θ
      ((hasDerivAt_circleMap 0 1 θ).mul_const Complex.I)).deriv
  have hN : unitNormal plane (circleMap 0 1 θ) = WithLp.toLp 2 ![0, 0, 1] := by
    have hf : ∀ v, d1 plane v (circleMap 0 1 θ) = plane v := fun v => by
      unfold d1
      rw [plane.hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (disc_unique _ (circleMap_mem_closedBall 0 zero_le_one θ))]
    have hc : cross (plane 1) (plane Complex.I) = WithLp.toLp 2 ![0, 0, 1] := by
      rw [plane_apply, plane_apply, cr_apply]; ext i; fin_cases i <;> simp
    have hn : ‖(WithLp.toLp 2 ![0, 0, 1] : E3)‖ = 1 := norm_eq_of_inner zero_le_one (by
      rw [in3]; simp)
    unfold unitNormal
    rw [hf, hf, hc, hn, inv_one, one_smul]
  have ne : (circleMap 0 1 θ).re ^ 2 + (circleMap 0 1 θ).im ^ 2 = 1 := by
    have h2 := Complex.normSq_eq_norm_sq (circleMap 0 1 θ)
    rw [norm_circleMap_zero, Complex.normSq_apply] at h2
    simp only [abs_one, one_pow] at h2
    linear_combination h2
  unfold geodesicCurvature
  rw [hN, d1', d2']
  have hn : ‖plane (circleMap 0 1 θ * Complex.I)‖ = 1 := by
    refine norm_eq_of_inner zero_le_one ?_
    rw [plane_apply, in3]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    simp
    linear_combination ne
  simp only [hn]
  rw [plane_apply, plane_apply, cr_apply, in3]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  simp
  linear_combination ne

/-- The source's example, the power map, has a branch point at `0` in the sense of the statement. -/
private lemma power_branch (m : ℕ) (hm : 2 ≤ m) : IsBranchPoint (fun z => plane (z ^ m)) 0 := by
  refine ⟨by simp [disc], m, hm, plane, plane_injective, OpenPartialHomeomorph.refl ℂ, by simp,
    by simp, contDiffOn_id, contDiffOn_id, ?_, ?_⟩
  · have : m ≠ 0 := by omega
    simp [this]
  · refine (isLittleO_zero _ _).congr' ?_ (by rfl)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h1 : DifferentiableAt ℝ (fun w : ℂ => w ^ m) z := by fun_prop
    have h2 := (plane.hasFDerivAt (x := z ^ m)).comp z h1.hasFDerivAt
    have h3 : fderivWithin ℝ (fun z => plane (z ^ m)) disc z =
        plane.comp (fderiv ℝ (fun w : ℂ => w ^ m) z) :=
      h2.hasFDerivWithinAt.fderivWithin (disc_unique z hz)
    rw [h3]; exact (sub_self _).symm

/-- The curvature integral of the source's example is `2πm`, the value in the asker's comment. For
`m ≥ 2` it is not below `4π`. -/
private lemma power_curvature (m : ℕ) (hm : 1 ≤ m) :
    boundaryTotalCurvature (fun z => plane (z ^ m)) = 2 * Real.pi * m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  let e : ℝ → ℂ := fun θ => circleMap 0 1 θ ^ m
  have he : ∀ θ, HasDerivAt e (m * Complex.I * e θ) θ := by
    intro θ
    refine ((hasDerivAt_circleMap 0 1 θ).pow m).congr_deriv ?_
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [e, Nat.add_sub_cancel]; ring
  have d1 : ∀ θ, HasDerivAt (boundaryCurve fun z => plane (z ^ m))
      (plane (m * Complex.I * e θ)) θ := fun θ =>
    (plane.hasFDerivAt (x := e θ)).comp_hasDerivAt θ (he θ)
  have d1' : deriv (boundaryCurve fun z => plane (z ^ m)) = fun θ => plane (m * Complex.I * e θ) :=
    funext fun θ => (d1 θ).deriv
  have d2 : ∀ θ, HasDerivAt (fun θ => plane (m * Complex.I * e θ))
      (plane (m * Complex.I * (m * Complex.I * e θ))) θ := fun θ =>
    (plane.hasFDerivAt (x := m * Complex.I * e θ)).comp_hasDerivAt θ
      ((he θ).const_mul (m * Complex.I))
  have ne : ∀ θ, (e θ).re ^ 2 + (e θ).im ^ 2 = 1 := by
    intro θ
    have h1 : ‖e θ‖ = 1 := by simp [e]
    have h2 := Complex.normSq_eq_norm_sq (e θ)
    rw [h1, Complex.normSq_apply] at h2
    linear_combination h2
  have n1 : ∀ θ, ‖plane (m * Complex.I * e θ)‖ = m := by
    intro θ
    refine norm_eq_of_inner hm0.le ?_
    rw [plane_apply, in3]
    simp
    linear_combination (m : ℝ) ^ 2 * ne θ
  have n2 : ∀ θ, ‖cross (plane (m * Complex.I * e θ))
      (plane (m * Complex.I * (m * Complex.I * e θ)))‖ = m ^ 3 := by
    intro θ
    refine norm_eq_of_inner (by positivity) ?_
    rw [plane_apply, plane_apply, cr_apply, in3]
    simp
    linear_combination (m : ℝ) ^ 6 * ((e θ).re ^ 2 + (e θ).im ^ 2 + 1) * ne θ
  have key : ∀ θ : ℝ, ‖cross (deriv (boundaryCurve fun z => plane (z ^ m)) θ)
      (deriv (deriv (boundaryCurve fun z => plane (z ^ m))) θ)‖ /
      ‖deriv (boundaryCurve fun z => plane (z ^ m)) θ‖ ^ 3 *
      ‖deriv (boundaryCurve fun z => plane (z ^ m)) θ‖ = m := by
    intro θ
    rw [d1', (d2 θ).deriv, n1, n2]
    field_simp
  unfold boundaryTotalCurvature
  simp only [key]
  simp

/-- The statement: `C²` regularity comes from smoothness, and the extra information, in particular
that the boundary curves are embedded, is dropped. -/
theorem solution_aux : type_of% @OMA.S_mo_85262.main := by
  obtain ⟨f, H, g, p, hp0, hp1, h1, h2, ⟨g1, g2, g3, g4⟩, h4, h5, -⟩ := solution_embedded
  refine ⟨f, H, g, fun n => ⟨(h1 n).1.c2, (h1 n).2⟩, h2,
    ⟨g1.c2, fun z hz => ?_, p, by simpa [abs_of_pos hp0] using hp1, g3⟩, h4, h5⟩
  by_cases hz1 : z = p
  · right; rw [hz1]; exact g3
  by_cases hz2 : z = -p
  · right; rw [hz2]; exact g4
  · exact Or.inl (g2 z hz hz1 hz2)

end OMA.Proof85262

theorem OMA.solution : type_of% @OMA.S_mo_85262.main := by
  exact OMA.Proof85262.solution_aux
