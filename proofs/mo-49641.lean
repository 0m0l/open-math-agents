import OMAStatements.S_mo_49641

/-!
Refutation of the first question. Let `lam = (3 + √5) / 2` and `mu = lam⁻¹`. The base `X` is the
quotient of `ℂ³` with coordinates `(t, x, y)` by the group of maps
`(t + k, lam ^ k * x + a + b * lam, mu ^ k * y + a + b * mu)`, `k a b : ℤ`, with
`a = 4 * Im t - 1` and `b = -4 * Im t - 1`, so the strip is `|Im z - 4 * Im t| < 1`.
* The strip is Stein: in `s = t - z / 4` one has `|Im s| < 1 / 4`, so sums over the deck group
  weighted by `exp (-(lam ^ (2 s) + lam ^ (-2 s)))` converge and separate everything.
* `X` is Hausdorff but not holomorphically separable: along `t`, a maximum principle on strips of
  height `π / log lam` and the Liouville theorem force functions to be constant on complex lines.
-/
open Set Metric Filter Topology
open scoped Manifold ContDiff
open OMA.S_mo_49641 (Plurisubharmonic SteinOn)

namespace OMA.CE
universe u

abbrev V := Fin 3 → ℂ

noncomputable def lam : ℝ := (3 + √5) / 2
noncomputable def mu : ℝ := (3 - √5) / 2

lemma lam_mul_mu : lam * mu = 1 := by
  have h : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  unfold lam mu; nlinarith
lemma lam_add_mu : lam + mu = 3 := by unfold lam mu; ring
lemma two_lt_lam : 2 < lam := by
  have : (2:ℝ) < √5 := by rw [Real.lt_sqrt] <;> norm_num
  unfold lam; linarith
lemma lam_lt : lam < 27/10 := by
  have : √5 < 24/10 := by rw [Real.sqrt_lt'] <;> norm_num
  unfold lam; linarith
lemma lam_pos : 0 < lam := by linarith [two_lt_lam]
lemma mu_pos : 0 < mu := by
  have h := lam_mul_mu
  by_contra hc
  nlinarith [lam_pos]
lemma mu_eq : mu = lam⁻¹ := eq_inv_of_mul_eq_one_right lam_mul_mu

/-- The deck transformations. -/
noncomputable def act (k a b : ℤ) (p : V) : V :=
  ![p 0 + k, (lam:ℂ)^k * p 1 + (a + b * lam), (mu:ℂ)^k * p 2 + (a + b * mu)]

@[simp] lemma act_0 (k a b : ℤ) (p : V) : act k a b p 0 = p 0 + k := rfl
@[simp] lemma act_1 (k a b : ℤ) (p : V) : act k a b p 1 = (lam:ℂ)^k * p 1 + (a + b * lam) := rfl
@[simp] lemma act_2 (k a b : ℤ) (p : V) : act k a b p 2 = (mu:ℂ)^k * p 2 + (a + b * mu) := rfl


lemma lam_ne : (lam:ℂ) ≠ 0 := by exact_mod_cast lam_pos.ne'
lemma mu_ne : (mu:ℂ) ≠ 0 := by exact_mod_cast mu_pos.ne'
lemma lam_inv : (lam:ℂ)⁻¹ = mu := by rw [mu_eq]; push_cast; rfl
lemma mu_inv : (mu:ℂ)⁻¹ = lam := by rw [← lam_inv, inv_inv]
lemma addC : (lam:ℂ) + mu = 3 := by exact_mod_cast lam_add_mu
lemma mulC : (lam:ℂ) * mu = 1 := by exact_mod_cast lam_mul_mu

lemma mul_lat (k : ℤ) : ∀ a b : ℤ, ∃ a' b' : ℤ,
    (lam:ℂ)^k * (a + b * lam) = a' + b' * lam ∧ (mu:ℂ)^k * (a + b * mu) = a' + b' * mu := by
  have h1 := addC
  have h2 := mulC
  induction k using Int.induction_on with
  | zero => intro a b; exact ⟨a, b, by simp, by simp⟩
  | succ i ih =>
    intro a b
    obtain ⟨a', b', e1, e2⟩ := ih (-b) (a + 3 * b)
    refine ⟨a', b', ?_, ?_⟩
    · rw [← e1, zpow_add_one₀ lam_ne]; push_cast
      linear_combination (lam:ℂ)^(i:ℤ) * b * (lam * h1 - h2)
    · rw [← e2, zpow_add_one₀ mu_ne]; push_cast
      linear_combination (mu:ℂ)^(i:ℤ) * b * (mu * h1 - h2)
  | pred i ih =>
    intro a b
    obtain ⟨a', b', e1, e2⟩ := ih (3 * a + b) (-a)
    refine ⟨a', b', ?_, ?_⟩
    · rw [← e1, zpow_sub_one₀ lam_ne, lam_inv]; push_cast
      linear_combination (lam:ℂ)^(-(i:ℤ)) * (a * h1 + b * h2)
    · rw [← e2, zpow_sub_one₀ mu_ne, mu_inv]; push_cast
      linear_combination (mu:ℂ)^(-(i:ℤ)) * (a * h1 + b * h2)

lemma act_zero (p : V) : act 0 0 0 p = p := by
  ext i; fin_cases i <;> simp [act]

lemma act_comp (k a b k' a' b' : ℤ) (p : V) :
    ∃ c d : ℤ, act k a b (act k' a' b' p) = act (k + k') c d p := by
  obtain ⟨c, d, e1, e2⟩ := mul_lat k a' b'
  refine ⟨a + c, b + d, ?_⟩
  ext i
  fin_cases i
  · change p 0 + k' + k = p 0 + ((k + k' : ℤ) : ℂ)
    push_cast; ring
  · change (lam:ℂ)^k * ((lam:ℂ)^k' * p 1 + (a' + b' * lam)) + (a + b * lam) =
      (lam:ℂ)^(k + k') * p 1 + (((a + c : ℤ) : ℂ) + ((b + d : ℤ) : ℂ) * lam)
    rw [zpow_add₀ lam_ne]; push_cast
    linear_combination e1
  · change (mu:ℂ)^k * ((mu:ℂ)^k' * p 2 + (a' + b' * mu)) + (a + b * mu) =
      (mu:ℂ)^(k + k') * p 2 + (((a + c : ℤ) : ℂ) + ((b + d : ℤ) : ℂ) * mu)
    rw [zpow_add₀ mu_ne]; push_cast
    linear_combination e2

lemma act_inv (k a b : ℤ) (p : V) : ∃ c d : ℤ, p = act (-k) c d (act k a b p) := by
  obtain ⟨c, d, e1, e2⟩ := mul_lat (-k) a b
  refine ⟨-c, -d, ?_⟩
  ext i
  fin_cases i
  · change p 0 = p 0 + k + ((-k : ℤ) : ℂ)
    push_cast; ring
  · change p 1 = (lam:ℂ)^(-k) * ((lam:ℂ)^k * p 1 + (a + b * lam)) +
      (((-c : ℤ) : ℂ) + ((-d : ℤ) : ℂ) * lam)
    have h : (lam:ℂ)^(-k) * (lam:ℂ)^k = 1 := by rw [← zpow_add₀ lam_ne]; simp
    push_cast
    linear_combination (-p 1) * h - e1
  · change p 2 = (mu:ℂ)^(-k) * ((mu:ℂ)^k * p 2 + (a + b * mu)) +
      (((-c : ℤ) : ℂ) + ((-d : ℤ) : ℂ) * mu)
    have h : (mu:ℂ)^(-k) * (mu:ℂ)^k = 1 := by rw [← zpow_add₀ mu_ne]; simp
    push_cast
    linear_combination (-p 2) * h - e2

lemma contDiff_act (k a b : ℤ) : ContDiff ℂ ∞ (act k a b) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_apply ℂ ℂ (0 : Fin 3)).add contDiff_const
  · exact (contDiff_const.mul (contDiff_apply ℂ ℂ (1 : Fin 3))).add contDiff_const
  · exact (contDiff_const.mul (contDiff_apply ℂ ℂ (2 : Fin 3))).add contDiff_const

lemma act_continuous (k a b : ℤ) : Continuous (act k a b) := (contDiff_act k a b).continuous

/-- Orbit relation of the deck group. -/
def rel : Setoid V where
  r p q := ∃ k a b : ℤ, q = act k a b p
  iseqv := by
    refine ⟨fun p => ⟨0, 0, 0, (act_zero p).symm⟩, ?_, ?_⟩
    · rintro p q ⟨k, a, b, rfl⟩
      obtain ⟨c, d, h⟩ := act_inv k a b p
      exact ⟨-k, c, d, h⟩
    · rintro p q r ⟨k, a, b, rfl⟩ ⟨k', a', b', rfl⟩
      obtain ⟨c, d, h⟩ := act_comp k' a' b' k a b p
      exact ⟨k' + k, c, d, h⟩

/-- The base, in an arbitrary universe. -/
def X : Type u := ULift.{u} (Quotient rel)

/-- The projection from `V`. -/
noncomputable def pr (p : V) : X.{u} := ⟨Quotient.mk rel p⟩

noncomputable instance : TopologicalSpace X.{u} := TopologicalSpace.coinduced pr inferInstance

lemma pr_surj : Function.Surjective pr.{u} := by
  rintro ⟨x⟩; obtain ⟨p, rfl⟩ := Quotient.exists_rep x; exact ⟨p, rfl⟩

lemma pr_eq_iff (p q : V) : pr.{u} p = pr q ↔ ∃ k a b : ℤ, q = act k a b p := by
  constructor
  · intro h; exact Quotient.exact (congrArg ULift.down h)
  · intro h; exact congrArg ULift.up (Quotient.sound h)

lemma pr_act (k a b : ℤ) (p : V) : pr.{u} (act k a b p) = pr p :=
  ((pr_eq_iff p _).2 ⟨k, a, b, rfl⟩).symm

section Hol
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Directional derivatives of a holomorphic function are holomorphic. -/
lemma diff_dir {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : DifferentiableOn ℂ f U) (v : E) :
    DifferentiableOn ℂ (fun x => fderiv ℂ f x v) U := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have := FiniteDimensional.proper ℂ E
  have := FiniteDimensional.proper ℂ (E →L[ℂ] ℂ)
  intro x0 hx0
  apply DifferentiableAt.differentiableWithinAt
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx0)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x0 R).exists_bound_of_continuousOn
    (hf.continuousOn.mono hRU)
  have hbd : ∀ y ∈ ball x0 (R/2), ‖fderiv ℂ f y‖ ≤ (2*M)/(R/2) := by
    intro y hy
    have hsub : ball y (R/2) ⊆ closedBall x0 R := by
      intro z hz
      rw [mem_ball] at hy hz
      rw [mem_closedBall]
      linarith [dist_triangle z y x0]
    refine Complex.norm_fderiv_le_div_of_mapsTo_ball (hf.mono (hsub.trans hRU)) ?_ (by positivity)
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hM z (hsub hz)
    have h2 := hM y (hsub (mem_ball_self (by positivity)))
    linarith [norm_sub_le (f z) (f y)]
  have hv := norm_nonneg v
  obtain ⟨ρ, hρ0, hρv⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ * ‖v‖ ≤ R/4 := by
    refine ⟨R / (4 * (‖v‖ + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hmem : ∀ x ∈ ball x0 (R/4), ∀ z : ℂ, ‖z‖ ≤ ρ → x + z • v ∈ ball x0 (R/2) := by
    intro x hx z hz
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have h1 : ‖z • v‖ ≤ ρ * ‖v‖ := by rw [norm_smul]; gcongr
    have h2 : x + z • v - x0 = (x - x0) + z • v := by abel
    rw [h2]
    linarith [norm_add_le (x - x0) (z • v)]
  have hdiff : ∀ y ∈ ball x0 (R/2), DifferentiableAt ℂ f y := fun y hy =>
    hf.differentiableAt (hU.mem_nhds (hRU (ball_subset_closedBall
      (ball_subset_ball (by linarith) hy))))
  have hform : ∀ x ∈ ball x0 (R/4), fderiv ℂ f x v =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, ρ), ((z - 0)^2)⁻¹ • f (x + z • v) := by
    intro x hx
    have hO : IsOpen ((fun z : ℂ => x + z • v) ⁻¹' ball x0 (R/2)) :=
      isOpen_ball.preimage (by fun_prop)
    have hg : DifferentiableOn ℂ (fun z : ℂ => f (x + z • v))
        ((fun z : ℂ => x + z • v) ⁻¹' ball x0 (R/2)) := fun z hz =>
      (DifferentiableAt.comp z (hdiff _ hz) (by fun_prop)).differentiableWithinAt
    have h1 := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable hO
      (fun z hz => hmem x hx z (mem_closedBall_zero_iff.1 hz)) hg (mem_ball_self hρ0)
    rw [h1]
    have h3 : HasDerivAt (fun z : ℂ => x + z • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).smul_const v).const_add x
    have h4 : HasFDerivAt f (fderiv ℂ f x) (x + (0:ℂ) • v) := by
      simpa using (hdiff x (by simpa using hmem x hx 0 (by simpa using hρ0.le))).hasFDerivAt
    exact (h4.comp_hasDerivAt (0:ℂ) h3).deriv.symm
  have hR4 : 0 < R/4 := by positivity
  refine DifferentiableAt.congr_of_eventuallyEq ?_
    (Filter.eventuallyEq_of_mem (ball_mem_nhds x0 hR4) hform)
  refine DifferentiableAt.fun_const_smul ?_ _
  simp only [circleIntegral]
  have hn : ∀ θ, ‖circleMap 0 ρ θ‖ = ρ := by intro θ; simp [abs_of_pos hρ0]
  have hc1 : Continuous (deriv (circleMap 0 ρ)) := by
    have : deriv (circleMap 0 ρ) = fun θ => circleMap 0 ρ θ * Complex.I := by
      ext θ; exact deriv_circleMap 0 ρ θ
    rw [this]; exact (continuous_circleMap 0 ρ).mul continuous_const
  have hc2 : Continuous (fun θ => ((circleMap 0 ρ θ - 0)^2)⁻¹) := by
    refine Continuous.inv₀ (((continuous_circleMap 0 ρ).sub continuous_const).pow 2) ?_
    intro θ h
    have := hn θ
    rw [sub_zero, pow_eq_zero_iff two_ne_zero] at h
    rw [h, norm_zero] at this
    exact hρ0.ne this
  have hF : ∀ x ∈ ball x0 (R/4), Continuous (fun θ : ℝ => deriv (circleMap 0 ρ) θ •
      ((circleMap 0 ρ θ - 0)^2)⁻¹ • f (x + circleMap 0 ρ θ • v)) := by
    intro x hx
    refine hc1.smul (hc2.smul (continuous_iff_continuousAt.2 fun θ => ?_))
    have h5 : Continuous (fun θ : ℝ => x + circleMap 0 ρ θ • v) :=
      continuous_const.add ((continuous_circleMap 0 ρ).smul continuous_const)
    exact ContinuousAt.comp (f := fun θ : ℝ => x + circleMap 0 ρ θ • v)
      (hdiff _ (hmem x hx _ (hn θ).le)).continuousAt h5.continuousAt
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi) (𝕜 := ℂ)
    (F := fun x (θ : ℝ) => deriv (circleMap 0 ρ) θ •
      ((circleMap 0 ρ θ - 0)^2)⁻¹ • f (x + circleMap 0 ρ θ • v))
    (F' := fun x (θ : ℝ) => deriv (circleMap 0 ρ) θ •
      ((circleMap 0 ρ θ - 0)^2)⁻¹ • fderiv ℂ f (x + circleMap 0 ρ θ • v))
    (x₀ := x0) (bound := fun _ => ρ * ((ρ^2)⁻¹ * ((2*M)/(R/2))))
    (ball_mem_nhds x0 hR4)
    (Filter.eventually_of_mem (ball_mem_nhds x0 hR4) fun x hx =>
      (hF x hx).aestronglyMeasurable)
    ((hF x0 (mem_ball_self hR4)).intervalIntegrable _ _)
    (by
      refine hc1.aestronglyMeasurable.smul (hc2.aestronglyMeasurable.smul ?_)
      have h5 : Continuous (fun θ : ℝ => x0 + circleMap 0 ρ θ • v) :=
        continuous_const.add ((continuous_circleMap 0 ρ).smul continuous_const)
      exact ((measurable_fderiv ℂ f).comp h5.measurable).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun θ _ x hx => by
      have h6 := hbd _ (hmem x hx _ (hn θ).le)
      rw [norm_smul, norm_smul, norm_inv, norm_pow, sub_zero, hn, deriv_circleMap, norm_mul, hn,
        Complex.norm_I, mul_one]
      gcongr)
    (by simp)
    (Filter.Eventually.of_forall fun θ _ x hx => by
      have h6 := (hdiff _ (hmem x hx _ (hn θ).le)).hasFDerivAt
      have h7 : HasFDerivAt (fun y => f (y + circleMap 0 ρ θ • v))
          (fderiv ℂ f (x + circleMap 0 ρ θ • v)) x := by
        have h8 := HasFDerivAt.comp x h6 ((hasFDerivAt_id x).add_const (circleMap 0 ρ θ • v))
        rw [ContinuousLinearMap.comp_id] at h8
        exact h8
      exact (h7.fun_const_smul _).fun_const_smul _)
  exact key.differentiableAt

/-- Holomorphic functions of several variables are smooth. -/
lemma diffOn_contDiffOn {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ ∞ f U := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing f with
  | zero => simpa using hf.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hf, fun h => absurd h (by simp), contDiffOn_clm_apply.2 fun y => ih (diff_dir hU hf y)⟩

end Hol

/- PART A (helper 1): manifold structure -/
lemma pr_continuous : Continuous pr.{u} := continuous_coinduced_rng

lemma pr_isOpenMap : IsOpenMap pr.{u} := by
  intro U hU
  refine isOpen_coinduced.2 ?_
  have : pr.{u} ⁻¹' (pr '' U) = ⋃ (k : ℤ) (a : ℤ) (b : ℤ), act k a b ⁻¹' U := by
    ext q
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨k, a, b, rfl⟩ := (pr_eq_iff q p).1 h.symm
      exact ⟨k, a, b, hp⟩
    · rintro ⟨k, a, b, h⟩
      exact ⟨_, h, pr_act k a b q⟩
  rw [this]
  exact isOpen_iUnion fun k => isOpen_iUnion fun a => isOpen_iUnion fun b =>
    hU.preimage (act_continuous k a b)

lemma int_zero_of_abs {k : ℤ} (h : |(k:ℝ)| < 1) : k = 0 := by
  have : |k| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.1 this

lemma pr_injOn (p : V) : InjOn pr.{u} (ball p (1/4)) := by
  intro x hx y hy hxy
  obtain ⟨k, a, b, rfl⟩ := (pr_eq_iff x y).1 hxy
  have hd : dist (act k a b x) x < 1/2 := by
    rw [mem_ball] at hx hy
    linarith [dist_triangle_right (act k a b x) x p]
  have hi : ∀ i, ‖act k a b x i - x i‖ < 1/2 := fun i => by
    rw [← dist_eq_norm]; exact (dist_le_pi_dist _ _ i).trans_lt hd
  have h0 := hi 0
  have hk : k = 0 := by
    apply int_zero_of_abs
    rw [act_0, add_sub_cancel_left, Complex.norm_intCast] at h0
    linarith
  subst hk
  have h1 := hi 1
  have h2 := hi 2
  rw [act_1, zpow_zero, one_mul, add_sub_cancel_left] at h1
  rw [act_2, zpow_zero, one_mul, add_sub_cancel_left] at h2
  have h1' : |(a:ℝ) + b * lam| < 1/2 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; exact h1
  have h2' : |(a:ℝ) + b * mu| < 1/2 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; exact h2
  have hb : b = 0 := by
    apply int_zero_of_abs
    have h3 : |(b:ℝ) * (lam - mu)| < 1 := by
      have : (b:ℝ) * (lam - mu) = (a + b * lam) - (a + b * mu) := by ring
      rw [this]
      linarith [abs_sub (a + b * lam) (a + b * mu)]
    have h4 : 1 ≤ lam - mu := by linarith [two_lt_lam, lam_add_mu]
    rw [abs_mul, abs_of_pos (by linarith : 0 < lam - mu)] at h3
    nlinarith [abs_nonneg (b:ℝ)]
  subst hb
  have ha : a = 0 := by
    apply int_zero_of_abs
    simp only [Int.cast_zero, zero_mul, add_zero] at h1'
    linarith
  subst ha
  exact (act_zero x).symm

lemma pr_isLocalHomeomorph : IsLocalHomeomorph pr.{u} := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro p
  refine ⟨ball p (1/4), ball_mem_nhds p (by norm_num), ?_⟩
  exact .of_continuous_injective_isOpenMap (pr_continuous.comp continuous_subtype_val)
    (injOn_iff_injective.1 (pr_injOn p)) (pr_isOpenMap.domRestrict isOpen_ball)

instance : SecondCountableTopology X.{u} :=
  Topology.IsQuotientMap.secondCountableTopology
    (pr_isOpenMap.isQuotientMap pr_continuous pr_surj) pr_isOpenMap

noncomputable instance : ChartedSpace V X.{u} :=
  pr_isLocalHomeomorph.chartedSpace pr_surj

lemma chart_sect {e : OpenPartialHomeomorph X.{u} V} (he : e ∈ atlas V X.{u}) {x : X.{u}}
    (hx : x ∈ e.source) : pr (e x) = x := by
  obtain ⟨q, rfl⟩ := he
  simp only [chartAt_self_eq, OpenPartialHomeomorph.trans_refl] at hx ⊢
  exact pr_isLocalHomeomorph.apply_localInverseAt_of_mem hx

lemma chart_symm {e : OpenPartialHomeomorph X.{u} V} (he : e ∈ atlas V X.{u}) {v : V}
    (hv : v ∈ e.target) : e.symm v = pr v := by
  have h := chart_sect he (e.map_target hv)
  rwa [e.right_inv hv, eq_comm] at h

/-- Two lifts of the same map differ locally by a fixed deck transformation. -/
lemma lift_eq {T : Type*} [TopologicalSpace T] {g h : T → V} {t0 : T} (hg : ContinuousAt g t0)
    (hh : ContinuousAt h t0) (hgh : ∀ᶠ t in 𝓝 t0, pr.{u} (g t) = pr (h t)) :
    ∃ k a b : ℤ, g =ᶠ[𝓝 t0] fun t => act k a b (h t) := by
  obtain ⟨k, a, b, h0⟩ := (pr_eq_iff (h t0) (g t0)).1 hgh.self_of_nhds.symm
  refine ⟨k, a, b, ?_⟩
  have h1 : ∀ᶠ t in 𝓝 t0, g t ∈ ball (g t0) (1/4) :=
    hg.eventually_mem (ball_mem_nhds _ (by norm_num))
  have h2 : ∀ᶠ t in 𝓝 t0, act k a b (h t) ∈ ball (g t0) (1/4) := by
    have h3 : ContinuousAt (fun t => act k a b (h t)) t0 :=
      (act_continuous k a b).continuousAt.comp hh
    refine h3.eventually_mem ?_
    rw [← h0]
    exact ball_mem_nhds _ (by norm_num)
  filter_upwards [h1, h2, hgh] with t t1 t2 t3
  exact pr_injOn.{u} (g t0) t1 t2 (t3.trans (pr_act k a b (h t)).symm)

instance : IsManifold 𝓘(ℂ, V) ∞ X.{u} := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  intro v hv
  have hs := (e.symm ≫ₕ e').open_source.mem_nhds hv
  obtain ⟨k, a, b, h⟩ := lift_eq.{u} (g := e.symm ≫ₕ e') (h := fun w => w) (t0 := v)
    ((e.symm ≫ₕ e').continuousAt hv) continuousAt_id (by
      filter_upwards [hs] with w hw
      rw [OpenPartialHomeomorph.trans_source] at hw
      exact (chart_sect he' hw.2).trans (chart_symm he hw.1))
  exact ((contDiff_act k a b).contDiffAt.congr_of_eventuallyEq h).contDiffWithinAt

lemma contMDiff_pr : ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ∞ pr.{u} := by
  intro p
  rw [contMDiffAt_iff_target]
  refine ⟨pr_continuous.continuousAt, ?_⟩
  rw [contMDiffAt_iff_contDiffAt]
  have hs := mem_chart_source V (pr.{u} p)
  obtain ⟨k, a, b, h⟩ := lift_eq.{u} (g := fun q => chartAt V (pr.{u} p) (pr q))
    (h := fun w => w) (t0 := p)
    (((chartAt V (pr.{u} p)).continuousAt hs).comp pr_continuous.continuousAt) continuousAt_id (by
      filter_upwards [pr_continuous.continuousAt.eventually_mem
        ((chartAt V (pr.{u} p)).open_source.mem_nhds hs)] with w hw
      exact chart_sect (chart_mem_atlas V _) hw)
  refine (contDiff_act k a b).contDiffAt.congr_of_eventuallyEq ?_
  simpa [Function.comp_def] using h

lemma descend (f : X.{u} → ℂ) (hf : Differentiable ℂ (fun p : V => f (pr p))) :
    ContMDiff 𝓘(ℂ, V) 𝓘(ℂ) ∞ f := by
  intro x
  have h1 : ContDiff ℂ ∞ (fun p : V => f (pr p)) :=
    contDiffOn_univ.1 (diffOn_contDiffOn isOpen_univ hf.differentiableOn)
  have h2 : ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, V) ∞ (extChartAt 𝓘(ℂ, V) x) x := contMDiffAt_extChartAt
  refine (ContMDiffAt.comp x h1.contMDiff.contMDiffAt h2).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt V x).open_source.mem_nhds (mem_chart_source V x)] with y hy
  have := chart_sect (chart_mem_atlas V x) hy
  simp [this]

lemma descendOn (s : Set (ℂ × X.{u})) (hs : IsOpen s) (f : ℂ × X.{u} → ℂ)
    (hf : DifferentiableOn ℂ (fun q : ℂ × V => f (q.1, pr q.2)) {q | (q.1, pr q.2) ∈ s}) :
    ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, V)) 𝓘(ℂ) ∞ f s := by
  rintro ⟨z, x⟩ hx
  apply ContMDiffAt.contMDiffWithinAt
  have ho : IsOpen {q : ℂ × V | (q.1, pr.{u} q.2) ∈ s} :=
    hs.preimage (continuous_fst.prodMk (pr_continuous.comp continuous_snd))
  have hxe : pr (chartAt V x x) = x := chart_sect (chart_mem_atlas V x) (mem_chart_source V x)
  have h1 : ContDiffAt ℂ ∞ (fun q : ℂ × V => f (q.1, pr q.2)) (z, extChartAt 𝓘(ℂ, V) x x) :=
    (diffOn_contDiffOn ho hf).contDiffAt (ho.mem_nhds (by simpa [hxe] using hx))
  have h2 : ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, V) ∞ (extChartAt 𝓘(ℂ, V) x) x := contMDiffAt_extChartAt
  have h3 : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ, V)) 𝓘(ℂ, ℂ × V) ∞
      (fun q : ℂ × X.{u} => (q.1, extChartAt 𝓘(ℂ, V) x q.2)) (z, x) :=
    contMDiffAt_fst.prodMk_space (ContMDiffAt.comp (z, x) h2 contMDiffAt_snd)
  refine (ContMDiffAt.comp (z, x) h1.contMDiffAt h3).congr_of_eventuallyEq ?_
  have hc : ∀ᶠ q : ℂ × X.{u} in 𝓝 (z, x), q.2 ∈ (chartAt V x).source :=
    continuousAt_snd.eventually_mem
      ((chartAt V x).open_source.mem_nhds (mem_chart_source V x))
  filter_upwards [hc] with q hq
  have := chart_sect (chart_mem_atlas V x) hq
  simp [this]


/- PART B: non-separation, psh, holomorphic sums -/

/-- Uniform bound at real points over a strip in the first coordinate. -/
lemma bound_real (f : V → ℂ) (hf : Continuous f)
    (hinv : ∀ (k a b : ℤ) (p : V), f (act k a b p) = f p) (R : ℝ) :
    ∃ C : ℝ, ∀ (t : ℂ) (y : ℝ), 0 ≤ t.im → t.im ≤ R → ‖f ![t, 0, (y:ℂ)]‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:V) (R + 5)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨C, fun t y h0 hR => ?_⟩
  have hl := two_lt_lam
  have hl' := lam_lt
  have hm := mu_pos
  have hm' : mu < 1 := by linarith [lam_add_mu]
  have hne : mu - lam ≠ 0 := by linarith
  set k : ℤ := -⌊t.re⌋ with hk
  set Y : ℝ := mu ^ k * y with hY
  set B : ℝ := Y / (mu - lam) with hB
  set A : ℝ := -(B * lam) with hA
  have hBY : A + B * mu = Y := by
    have : B * (mu - lam) = Y := div_mul_cancel₀ _ hne
    rw [hA]; linarith
  have e1 : ((-⌊A⌋ : ℤ) : ℝ) + ((-⌊B⌋ : ℤ) : ℝ) * lam = Int.fract A + Int.fract B * lam := by
    unfold Int.fract; push_cast; rw [hA]; ring
  have e2 : Y + (((-⌊A⌋ : ℤ) : ℝ) + ((-⌊B⌋ : ℤ) : ℝ) * mu) = Int.fract A + Int.fract B * mu := by
    unfold Int.fract; push_cast; linarith
  have key : act k (-⌊A⌋) (-⌊B⌋) ![t, 0, (y:ℂ)] =
      ![t + k, ((Int.fract A + Int.fract B * lam : ℝ) : ℂ),
        ((Int.fract A + Int.fract B * mu : ℝ) : ℂ)] := by
    ext i
    fin_cases i
    · rfl
    · show (lam:ℂ)^k * 0 + (((-⌊A⌋ : ℤ) : ℂ) + ((-⌊B⌋ : ℤ) : ℂ) * lam) = 
        ((Int.fract A + Int.fract B * lam : ℝ) : ℂ)
      rw [← e1]; push_cast; ring
    · show (mu:ℂ)^k * (y:ℂ) + (((-⌊A⌋ : ℤ) : ℂ) + ((-⌊B⌋ : ℤ) : ℂ) * mu) = 
        ((Int.fract A + Int.fract B * mu : ℝ) : ℂ)
      rw [← e2, hY]; push_cast; ring
  rw [← hinv k (-⌊A⌋) (-⌊B⌋), key]
  apply hC
  have a0 := Int.fract_nonneg A
  have a1 := (Int.fract_lt_one A).le
  have b0 := Int.fract_nonneg B
  have b1 := (Int.fract_lt_one B).le
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
  intro i
  fin_cases i
  · show ‖t + (k:ℂ)‖ ≤ R + 5
    have h1 : (t + (k:ℂ)).re = Int.fract t.re := by
      have h3 : (t + (k:ℂ)).re = t.re + (k:ℝ) := by simp
      rw [h3, hk, ← Int.self_sub_floor]; push_cast; ring
    have h2 : (t + (k:ℂ)).im = t.im := by simp
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [h1, h2, abs_of_nonneg (Int.fract_nonneg _), abs_of_nonneg h0]
    linarith [Int.fract_lt_one t.re]
  · show ‖((Int.fract A + Int.fract B * lam : ℝ) : ℂ)‖ ≤ R + 5
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith
  · show ‖((Int.fract A + Int.fract B * mu : ℝ) : ℂ)‖ ≤ R + 5
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith

/-- A continuous function with period one is bounded on horizontal strips. -/
lemma bound_strip (F : ℂ → ℂ) (hF : Continuous F) (hp : Function.Periodic F 1) (a b : ℝ) :
    ∃ B : ℝ, ∀ z : ℂ, a ≤ z.im → z.im ≤ b → ‖F z‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0:ℂ) (|a| + |b| + 1)).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨B, fun z ha hb => ?_⟩
  rw [← hp.sub_zsmul_eq ⌊z.re⌋]
  apply hB
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : (z - ⌊z.re⌋ • (1:ℂ)).re = Int.fract z.re := by
    unfold Int.fract; simp
  have h2 : (z - ⌊z.re⌋ • (1:ℂ)).im = z.im := by simp
  rw [h1, h2, abs_of_nonneg (Int.fract_nonneg _)]
  have h3 : |z.im| ≤ |a| + |b| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a, abs_nonneg b]
    · linarith [le_abs_self b, abs_nonneg a]
  linarith [Int.fract_lt_one z.re]

/-- Every complex number is a real multiple of a unit of argument in `[0, π]`. -/
lemma exists_theta (w : ℂ) : ∃ θ r : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi ∧
    w = (r:ℂ) * Complex.exp (θ * Complex.I) := by
  rcases le_or_gt 0 w.arg with h | h
  · exact ⟨w.arg, ‖w‖, h, Complex.arg_le_pi w, (Complex.norm_mul_exp_arg_mul_I w).symm⟩
  · refine ⟨w.arg + Real.pi, -‖w‖, by linarith [Complex.neg_pi_lt_arg w], by linarith, ?_⟩
    have : ((w.arg + Real.pi : ℝ) : ℂ) * Complex.I = w.arg * Complex.I + Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_add_pi_mul_I]
    push_cast
    rw [neg_mul_neg]
    exact (Complex.norm_mul_exp_arg_mul_I w).symm

lemma real_line_one (l θ r : ℝ) (t : ℂ) (h : l * t.im = θ) :
    Complex.exp (-(l:ℂ) * t) * ((r:ℂ) * Complex.exp (θ * Complex.I)) =
      ((r * Real.exp (-l * t.re) : ℝ) : ℂ) := by
  have e : -(l:ℂ) * t + θ * Complex.I = ((-l * t.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp; linarith
  calc _ = (r:ℂ) * (Complex.exp (-(l:ℂ) * t) * Complex.exp (θ * Complex.I)) := by ring
    _ = _ := by rw [← Complex.exp_add, e, Complex.ofReal_mul r, Complex.ofReal_exp]

lemma real_line_two (l θ r : ℝ) (t : ℂ) (h : l * t.im = θ + Real.pi) :
    Complex.exp (-(l:ℂ) * t) * ((r:ℂ) * Complex.exp (θ * Complex.I)) =
      ((-(r * Real.exp (-l * t.re)) : ℝ) : ℂ) := by
  have e : -(l:ℂ) * t + θ * Complex.I = ((-l * t.re : ℝ) : ℂ) - Real.pi * Complex.I := by
    apply Complex.ext
    · simp
    · simp; linarith
  calc _ = (r:ℂ) * (Complex.exp (-(l:ℂ) * t) * Complex.exp (θ * Complex.I)) := by ring
    _ = _ := by
      rw [← Complex.exp_add, e, Complex.exp_sub_pi_mul_I, Complex.ofReal_neg, Complex.ofReal_mul r,
        Complex.ofReal_exp, mul_neg]

lemma not_separated (f : V → ℂ) (hf : Differentiable ℂ f)
    (hinv : ∀ (k a b : ℤ) (p : V), f (act k a b p) = f p) :
    f ![((Real.pi / Real.log lam : ℝ) : ℂ) * Complex.I, 0, 0] =
      f ![((Real.pi / Real.log lam : ℝ) : ℂ) * Complex.I, 0, Complex.I] := by
  have hl : 0 < Real.log lam := Real.log_pos (by linarith [two_lt_lam])
  have hexp : Real.exp (-Real.log lam) = mu := by
    rw [Real.exp_neg, Real.exp_log lam_pos, mu_eq]
  generalize Real.log lam = l at hl hexp ⊢
  have hpi := Real.pi_pos
  have hpl : 0 < Real.pi / l := div_pos hpi hl
  obtain ⟨C, hC⟩ := bound_real f hf.continuous hinv (2 * (Real.pi / l))
  have hdiff : ∀ w : ℂ, Differentiable ℂ (fun t : ℂ => f ![t, 0, Complex.exp (-(l:ℂ) * t) * w]) := by
    intro w
    refine hf.comp (differentiable_pi.2 fun i => ?_)
    fin_cases i
    · exact differentiable_id
    · exact differentiable_const _
    · show Differentiable ℂ (fun t : ℂ => Complex.exp (-(l:ℂ) * t) * w)
      fun_prop
  have hper : ∀ w : ℂ, Function.Periodic
      (fun t : ℂ => f ![t, 0, Complex.exp (-(l:ℂ) * t) * w]) 1 := by
    intro w t
    show f ![t + 1, 0, Complex.exp (-(l:ℂ) * (t + 1)) * w] =
      f ![t, 0, Complex.exp (-(l:ℂ) * t) * w]
    rw [← hinv 1 0 0 ![t, 0, Complex.exp (-(l:ℂ) * t) * w]]
    congr 1
    ext i
    fin_cases i
    · show t + 1 = t + ((1:ℤ):ℂ)
      simp
    · show (0:ℂ) = (lam:ℂ)^(1:ℤ) * 0 + (((0:ℤ):ℂ) + ((0:ℤ):ℂ) * lam)
      simp
    · show Complex.exp (-(l:ℂ) * (t + 1)) * w =
        (mu:ℂ)^(1:ℤ) * (Complex.exp (-(l:ℂ) * t) * w) + (((0:ℤ):ℂ) + ((0:ℤ):ℂ) * mu)
      have : -(l:ℂ) * (t + 1) = ((-l : ℝ) : ℂ) + -(l:ℂ) * t := by push_cast; ring
      rw [this, Complex.exp_add, ← Complex.ofReal_exp, hexp]
      simp [mul_assoc]
  set t₀ : ℂ := ((Real.pi / l : ℝ) : ℂ) * Complex.I with ht₀
  have ht₀im : t₀.im = Real.pi / l := by rw [ht₀]; simp
  have hbd : ∀ w : ℂ, ‖f ![t₀, 0, Complex.exp (-(l:ℂ) * t₀) * w]‖ ≤ C := by
    intro w
    obtain ⟨θ, r, h0, h1, hw⟩ := exists_theta w
    have hθ : θ / l ≤ Real.pi / l := by gcongr
    have hθ0 : 0 ≤ θ / l := by positivity
    obtain ⟨B, hB⟩ := bound_strip _ (hdiff w).continuous (hper w) (θ / l) (θ / l + Real.pi / l)
    refine PhragmenLindelof.horizontal_strip (a := θ / l) (b := θ / l + Real.pi / l)
      (f := fun t : ℂ => f ![t, 0, Complex.exp (-(l:ℂ) * t) * w])
      (hdiff w).diffContOnCl ⟨0, ?_, 0, ?_⟩ ?_ ?_ ?_ ?_
    · rw [add_sub_cancel_left]; positivity
    · refine Asymptotics.IsBigO.of_bound B ?_
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      simpa using hB z hz.1.le hz.2.le
    · intro t ht
      have h : l * t.im = θ := by rw [ht]; field_simp
      show ‖f ![t, 0, Complex.exp (-(l:ℂ) * t) * w]‖ ≤ C
      rw [hw, real_line_one l θ r t h]
      exact hC _ _ (by rw [ht]; exact hθ0) (by rw [ht]; linarith)
    · intro t ht
      have h : l * t.im = θ + Real.pi := by rw [ht]; field_simp
      show ‖f ![t, 0, Complex.exp (-(l:ℂ) * t) * w]‖ ≤ C
      rw [hw, real_line_two l θ r t h]
      exact hC _ _ (by rw [ht]; positivity) (by rw [ht]; linarith)
    · rw [ht₀im]; exact hθ
    · rw [ht₀im]; linarith
  have hd2 : Differentiable ℂ (fun w : ℂ => f ![t₀, 0, Complex.exp (-(l:ℂ) * t₀) * w]) := by
    refine hf.comp (differentiable_pi.2 fun i => ?_)
    fin_cases i
    · exact differentiable_const _
    · exact differentiable_const _
    · show Differentiable ℂ (fun w : ℂ => Complex.exp (-(l:ℂ) * t₀) * w)
      fun_prop
  have hb2 : Bornology.IsBounded
      (range (fun w : ℂ => f ![t₀, 0, Complex.exp (-(l:ℂ) * t₀) * w])) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hbd w
  have hfin := hd2.apply_eq_apply_of_bounded hb2 0 (Complex.exp ((l:ℂ) * t₀) * Complex.I)
  have e : Complex.exp (-(l:ℂ) * t₀) * (Complex.exp ((l:ℂ) * t₀) * Complex.I) = Complex.I := by
    rw [← mul_assoc, ← Complex.exp_add]; simp
  simp only [mul_zero, e] at hfin
  exact hfin

lemma psh_log {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
    [ChartedSpace E M] (G : M → ℂ) (hG : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ G) (h0 : ∀ p, G p ≠ 0)
    (c d : ℝ) (hc : 0 < c) :
    Plurisubharmonic (E := E) (fun p => ((c * Real.log ‖G p‖ + d : ℝ) : EReal)) := by
  refine ⟨fun p => EReal.coe_ne_top _, ?_, ?_⟩
  · have h : Continuous fun p => c * Real.log ‖G p‖ + d :=
      ((hG.continuous.norm.log fun p => norm_ne_zero_iff.2 (h0 p)).const_mul c).add
        continuous_const
    exact (continuous_coe_real_ereal.comp h).upperSemicontinuous
  · intro δ hδc hδd h hhc hh hb z hz
    have hgc : ContinuousOn (fun z => G (δ z)) (closedBall 0 1) :=
      hG.continuous.comp_continuousOn hδc
    have hgd : DifferentiableOn ℂ (fun z => G (δ z)) (ball 0 1) :=
      (contMDiffOn_iff_contDiffOn.1 (hG.comp_contMDiffOn hδd)).differentiableOn (by simp)
    obtain ⟨F, hF, hFre⟩ := hh.exists_analyticOnNhd_ball_re_eq
    set N : ℂ → ℝ := fun z => ‖G (δ z)‖ * Real.exp (-(h z - d) / c) with hN
    have hNiff : ∀ z, N z ≤ 1 ↔ c * Real.log ‖G (δ z)‖ + d ≤ h z := by
      intro z
      have h1 : N z = Real.exp ((c * Real.log ‖G (δ z)‖ + d - h z) / c) := by
        have h2 : (c * Real.log ‖G (δ z)‖ + d - h z) / c =
            Real.log ‖G (δ z)‖ + -(h z - d) / c := by field_simp; ring
        rw [h2, Real.exp_add, Real.exp_log (norm_pos_iff.2 (h0 _))]
      rw [h1, Real.exp_le_one_iff, div_le_iff₀ hc, zero_mul, sub_nonpos]
    have hNc : ContinuousOn N (closedBall 0 1) :=
      hgc.norm.mul (((hhc.sub continuousOn_const).neg.div_const c).rexp)
    set K : ℂ → ℂ := fun z => G (δ z) * Complex.exp (-(F z - d) / c) with hK
    have hKd : DifferentiableOn ℂ K (ball 0 1) :=
      hgd.mul (((hF.differentiableOn.sub_const _).neg.div_const _).cexp)
    have hKN : ∀ z ∈ ball (0:ℂ) 1, ‖K z‖ = N z := by
      intro z hz
      have h1 : (-(F z - (d:ℂ)) / (c:ℂ)).re = -(h z - d) / c := by
        rw [Complex.div_ofReal_re, ← hFre hz]; simp
      rw [hK, hN]
      simp only [norm_mul, Complex.norm_exp, h1]
    have hsph : ∀ z ∈ sphere (0:ℂ) 1, N z ≤ 1 := fun z hz =>
      (hNiff z).2 (EReal.coe_le_coe_iff.1 (hb z hz))
    obtain ⟨z₁, hz₁, hmax⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn ⟨0, by simp⟩ hNc
    have hle : N z₁ ≤ 1 := by
      rcases (mem_closedBall.1 hz₁).lt_or_eq with hlt | heq
      · have hzb : z₁ ∈ ball (0:ℂ) 1 := hlt
        have hE := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
          (convex_ball (0:ℂ) 1).isPreconnected isOpen_ball hKd hzb (by
            intro w hw
            show ‖K w‖ ≤ ‖K z₁‖
            rw [hKN w hw, hKN z₁ hzb]
            exact hmax (ball_subset_closedBall hw))
        have hE' : EqOn N (fun _ => N z₁) (ball 0 1) := by
          intro w hw
          have := hE hw
          simp only [Function.comp, Function.const] at this
          rwa [hKN w hw, hKN z₁ hzb] at this
        have hE'' := hE'.of_subset_closure hNc continuousOn_const ball_subset_closedBall
          (closure_ball (0:ℂ) one_ne_zero).ge
        have h1 := hE'' (show (1:ℂ) ∈ closedBall (0:ℂ) 1 by simp)
        have h2 := hsph 1 (by simp)
        simp only at h1
        rwa [h1] at h2
      · exact hsph z₁ heq
    exact EReal.coe_le_coe_iff.2 ((hNiff z).1 ((hmax (ball_subset_closedBall hz)).trans hle))

lemma differentiableOn_tsum_loc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {s : Set E} (hs : IsOpen s) (g : ℤ → E → ℂ)
    (hg : ∀ k, DifferentiableOn ℂ (g k) s)
    (hb : ∀ x ∈ s, ∃ t ∈ 𝓝 x, ∃ v : ℤ → ℝ, Summable v ∧ ∀ k, ∀ y ∈ t, ‖g k y‖ ≤ v k) :
    DifferentiableOn ℂ (fun x => ∑' k, g k x) s := by
  intro x hx
  obtain ⟨t, ht, v, hv, hvb⟩ := hb x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hs.mem_nhds hx) ht)
  have hr : 0 < ε / 2 := by positivity
  have hsub : ∀ y ∈ ball x (ε / 2), ball y (ε / 2) ⊆ s ∩ t := by
    intro y hy
    refine (ball_subset_ball' ?_).trans hball
    linarith [mem_ball.1 hy]
  refine (hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (f := g) (f' := fun k y => fderiv ℂ (g k) y)
    (u := fun k => 2 * v k / (ε / 2)) (s := ball x (ε / 2)) (x₀ := x)
    ((hv.mul_left 2).div_const _) isOpen_ball (convex_ball x (ε / 2)).isPreconnected
    ?_ ?_ (mem_ball_self hr) ?_ (mem_ball_self hr)).differentiableAt.differentiableWithinAt
  · intro k y hy
    have hy' : y ∈ s := (hsub y hy (mem_ball_self hr)).1
    exact ((hg k).differentiableAt (hs.mem_nhds hy')).hasFDerivAt
  · intro k y hy
    refine Complex.norm_fderiv_le_div_of_mapsTo_ball
      ((hg k).mono fun z hz => (hsub y hy hz).1) ?_ hr
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hvb k z (hsub y hy hz).2
    have h2 := hvb k y (hsub y hy (mem_ball_self hr)).2
    linarith [norm_sub_le (g k z) (g k y)]
  · exact Summable.of_norm_bounded hv fun k => hvb k x (mem_of_mem_nhds ht)


/-- Coefficients of the integral linear form taking values `m`, `n` on the lattice basis. -/
noncomputable def al (m n : ℤ) : ℝ := (n - m * mu) / (lam - mu)
noncomputable def be (m n : ℤ) : ℝ := (m * lam - n) / (lam - mu)

/-- Characters of the torus fibres. -/
noncomputable def chi (m n : ℤ) (x y : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (al m n * x + be m n * y))

noncomputable def W (s : ℂ) : ℂ :=
  Complex.exp (-(Complex.exp (2 * Real.log lam * s) + Complex.exp (-(2 * Real.log lam * s))))

/-- The strip upstairs. -/
def D0 : Set (ℂ × V) := {q | |q.1.im - 4 * (q.2 0).im| < 1}

/- The sinc function. -/
noncomputable def Sf (u : ℂ) : ℂ := Complex.sin (Real.pi * u) / Real.pi
noncomputable def Sc : ℂ → ℂ := dslope Sf 0

lemma Sf_diff : Differentiable ℂ Sf := by
  show Differentiable ℂ (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi)
  fun_prop

lemma Sc_diff : Differentiable ℂ Sc := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).2 Sf_diff.differentiableOn

lemma pi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero

lemma Sc_zero : Sc 0 = 1 := by
  have h : HasDerivAt Sf (Complex.cos (Real.pi * 0) * (Real.pi * 1) / Real.pi) 0 :=
    (((hasDerivAt_id' (0:ℂ)).const_mul (Real.pi:ℂ)).csin).div_const _
  rw [Sc, dslope_same, h.deriv]
  simp

lemma Sc_of_ne (u : ℂ) (hu : u ≠ 0) : Sc u = u⁻¹ * (Complex.sin (Real.pi * u) / Real.pi) := by
  rw [Sc, dslope_of_ne _ hu, slope_def_field]
  simp only [Sf, mul_zero, Complex.sin_zero, zero_div, sub_zero]
  ring

lemma Sc_int (k : ℤ) (hk : k ≠ 0) : Sc k = 0 := by
  rw [Sc_of_ne _ (by exact_mod_cast hk), mul_comm (Real.pi : ℂ) k, Complex.sin_int_mul_pi]
  simp

lemma norm_sin_le (w : ℂ) (c : ℝ) (h : |w.im| ≤ c) : ‖Complex.sin w‖ ≤ Real.exp c := by
  have h' := abs_le.1 h
  have h1 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp c := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    simp
    linarith
  have h2 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp c := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    simp
    linarith
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  have h3 := norm_sub_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))
  have h4 : ‖(2:ℂ)‖ = 2 := by simp
  rw [h4]
  linarith

lemma Sc_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℂ, |u.im| ≤ 1/2 → ‖Sc u‖ ≤ A := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    Sc_diff.continuous.continuousOn
  refine ⟨max A (Real.exp Real.pi), le_max_of_le_right (Real.exp_pos _).le, fun u hu => ?_⟩
  by_cases h : ‖u‖ ≤ 1
  · exact (hA u (by simpa using h)).trans (le_max_left _ _)
  · push Not at h
    refine le_trans ?_ (le_max_right _ _)
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at h
      linarith
    rw [Sc_of_ne u hu0, norm_mul, norm_div, norm_inv]
    have hpi := Real.pi_gt_three
    have h1 : ‖Complex.sin (Real.pi * u)‖ ≤ Real.exp Real.pi := by
      apply norm_sin_le
      have : ((Real.pi : ℂ) * u).im = Real.pi * u.im := by simp
      rw [this, abs_mul, abs_of_pos Real.pi_pos]
      nlinarith
    have h2 : 1 ≤ ‖(Real.pi : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      linarith
    have h3 : ‖u‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.le
    have h4 : ‖Complex.sin (Real.pi * u)‖ / ‖(Real.pi : ℂ)‖ ≤ Real.exp Real.pi :=
      (div_le_self (norm_nonneg _) h2).trans h1
    calc _ ≤ 1 * Real.exp Real.pi := by
          apply mul_le_mul h3 h4 (by positivity) (by norm_num)
      _ = _ := one_mul _

/- Lattice and characters. -/
lemma lam_sub_mu_ne : lam - mu ≠ 0 := by
  have h1 := lam_add_mu
  have h2 := two_lt_lam
  intro h
  linarith

lemma al_add_be (m n : ℤ) : al m n + be m n = m := by
  unfold al be
  have := lam_sub_mu_ne
  field_simp
  ring

lemma al_be_lam (m n : ℤ) : al m n * lam + be m n * mu = n := by
  unfold al be
  have := lam_sub_mu_ne
  field_simp
  ring

lemma chi_add (m n a b : ℤ) (x y : ℂ) :
    chi m n (x + (a + b * lam)) (y + (a + b * mu)) = chi m n x y := by
  have h1 : (al m n : ℂ) + be m n = m := by exact_mod_cast al_add_be m n
  have h2 : (al m n : ℂ) * lam + be m n * mu = n := by exact_mod_cast al_be_lam m n
  unfold chi
  have h : 2 * Real.pi * Complex.I *
      (al m n * (x + (a + b * lam)) + be m n * (y + (a + b * mu))) =
      2 * Real.pi * Complex.I * (al m n * x + be m n * y) +
        ((m * a + n * b : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    linear_combination (2 * Real.pi * Complex.I) * (a * h1 + b * h2)
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma lattice_real (k a b : ℤ) : ∃ a' b' : ℤ,
    lam ^ k * (a + b * lam) = a' + b' * lam ∧ mu ^ k * (a + b * mu) = a' + b' * mu := by
  have hl := lam_pos.ne'
  have hm := mu_pos.ne'
  have h1 := lam_mul_mu
  have h2 := lam_add_mu
  induction k using Int.induction_on with
  | zero => exact ⟨a, b, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨c, d, hc, hd⟩ := ih
    refine ⟨-d, c + 3 * d, ?_, ?_⟩
    · rw [zpow_add_one₀ hl]
      push_cast
      linear_combination lam * hc - d * h1 + d * lam * h2
    · rw [zpow_add_one₀ hm]
      push_cast
      linear_combination mu * hd - d * h1 + d * mu * h2
  | pred i ih =>
    obtain ⟨c, d, hc, hd⟩ := ih
    refine ⟨3 * c + d, -c, ?_, ?_⟩
    · rw [zpow_sub_one₀ hl, ← mu_eq]
      push_cast
      linear_combination mu * hc + d * h1 + c * h2
    · rw [zpow_sub_one₀ hm, inv_eq_of_mul_eq_one_left h1]
      push_cast
      linear_combination lam * hd + d * h1 + c * h2

lemma chi_shift (m n k k' a b : ℤ) (x y : ℂ) :
    chi m n ((lam:ℂ) ^ k * ((lam:ℂ) ^ k' * x + (a + b * lam)))
      ((mu:ℂ) ^ k * ((mu:ℂ) ^ k' * y + (a + b * mu))) =
    chi m n ((lam:ℂ) ^ (k + k') * x) ((mu:ℂ) ^ (k + k') * y) := by
  obtain ⟨c, d, hc, hd⟩ := lattice_real k a b
  have hc' : (lam:ℂ) ^ k * (a + b * lam) = c + d * lam := by exact_mod_cast hc
  have hd' : (mu:ℂ) ^ k * (a + b * mu) = c + d * mu := by exact_mod_cast hd
  have hl : (lam:ℂ) ≠ 0 := by exact_mod_cast lam_pos.ne'
  have hm : (mu:ℂ) ≠ 0 := by exact_mod_cast mu_pos.ne'
  rw [mul_add _ (_ * x), mul_add _ (_ * y), hc', hd', chi_add, zpow_add₀ hl, zpow_add₀ hm, mul_assoc, mul_assoc]

/- Bounds. -/
lemma W_bound {R' : ℝ} (s : ℂ) (hs : |s.im| ≤ 1/4) (hr : |s.re| ≤ R') (k : ℤ) :
    ‖W (s + k)‖ ≤
      Real.exp (-(Real.exp (-(2 * Real.log lam * R')) / 4 * (lam ^ k + mu ^ k) ^ 2)) := by
  have hl0 : 0 < Real.log lam := Real.log_pos (by linarith [two_lt_lam])
  have hl1 : Real.log lam < 1 := by
    rw [Real.log_lt_iff_lt_exp lam_pos]
    linarith [lam_lt, Real.exp_one_gt_d9]
  have hlk : lam ^ k = Real.exp (k * Real.log lam) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log lam_pos, Real.rpow_intCast]
  have hmk : mu ^ k = Real.exp (-(k * Real.log lam)) := by
    rw [Real.exp_neg, ← hlk, mu_eq, inv_zpow]
  unfold W
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  generalize Real.log lam = l at *
  have a1 : (2 * (l:ℂ) * (s + k)).re = 2 * l * (s.re + k) := by simp
  have a2 : (2 * (l:ℂ) * (s + k)).im = 2 * l * s.im := by simp
  rw [Complex.neg_re, Complex.add_re, Complex.exp_re, Complex.exp_re, Complex.neg_re,
    Complex.neg_im, a1, a2, Real.cos_neg]
  have hs' := abs_le.1 hs
  have hr' := abs_le.1 hr
  have hcos : 1/2 ≤ Real.cos (2 * l * s.im) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * l * s.im)
    have h2 : |2 * l * s.im| ≤ 1/2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * l)]
      nlinarith [abs_nonneg s.im]
    have h3 := abs_le.1 h2
    nlinarith
  have e1 : Real.exp (2 * l * (s.re + k)) = Real.exp (2 * l * s.re) * (lam ^ k) ^ 2 := by
    rw [hlk, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (-(2 * l * (s.re + k))) = Real.exp (-(2 * l * s.re)) * (mu ^ k) ^ 2 := by
    rw [hmk, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have f1 : Real.exp (-(2 * l * R')) ≤ Real.exp (2 * l * s.re) :=
    Real.exp_le_exp.2 (by nlinarith)
  have f2 : Real.exp (-(2 * l * R')) ≤ Real.exp (-(2 * l * s.re)) :=
    Real.exp_le_exp.2 (by nlinarith)
  rw [e1, e2]
  have he := Real.exp_pos (-(2 * l * R'))
  generalize Real.exp (-(2 * l * R')) = e at *
  generalize Real.exp (2 * l * s.re) = g1 at *
  generalize Real.exp (-(2 * l * s.re)) = g2 at *
  generalize Real.cos (2 * l * s.im) = c at *
  generalize lam ^ k = p at *
  generalize mu ^ k = q at *
  have i1 : e * p ^ 2 ≤ g1 * p ^ 2 := mul_le_mul_of_nonneg_right f1 (sq_nonneg _)
  have i2 : e * q ^ 2 ≤ g2 * q ^ 2 := mul_le_mul_of_nonneg_right f2 (sq_nonneg _)
  have i3 : 0 ≤ e * p ^ 2 := by positivity
  have i4 : 0 ≤ e * q ^ 2 := by positivity
  have i5 : 0 ≤ e * (p - q) ^ 2 := by positivity
  have i6 : (g1 * p ^ 2 + g2 * q ^ 2) * (1/2) ≤ (g1 * p ^ 2 + g2 * q ^ 2) * c :=
    mul_le_mul_of_nonneg_left hcos (by linarith)
  nlinarith

lemma chi_bound (m n : ℤ) {R : ℝ} (x y : ℂ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (k : ℤ) :
    ‖chi m n ((lam:ℂ) ^ k * x) ((mu:ℂ) ^ k * y)‖ ≤
      Real.exp (2 * Real.pi * (|al m n| + |be m n|) * R * (lam ^ k + mu ^ k)) := by
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have hp : 0 < lam ^ k := zpow_pos lam_pos k
  have hq : 0 < mu ^ k := zpow_pos mu_pos k
  unfold chi
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  refine (Complex.re_le_norm _).trans ?_
  have n1 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  have n2 : ‖(al m n : ℂ) * ((lam:ℂ) ^ k * x)‖ ≤ |al m n| * (lam ^ k * R) := by
    rw [norm_mul, norm_mul, norm_zpow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg lam_pos.le]
    gcongr
  have n3 : ‖(be m n : ℂ) * ((mu:ℂ) ^ k * y)‖ ≤ |be m n| * (mu ^ k * R) := by
    rw [norm_mul, norm_mul, norm_zpow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg mu_pos.le]
    gcongr
  rw [norm_mul, n1]
  have n4 := (norm_add_le ((al m n : ℂ) * ((lam:ℂ) ^ k * x)) ((be m n : ℂ) * ((mu:ℂ) ^ k * y)))
  have ha := abs_nonneg (al m n)
  have hb := abs_nonneg (be m n)
  have n5 : 0 ≤ |al m n| * (mu ^ k * R) := by positivity
  have n6 : 0 ≤ |be m n| * (lam ^ k * R) := by positivity
  calc _ ≤ 2 * Real.pi * ((|al m n| + |be m n|) * R * (lam ^ k + mu ^ k)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = _ := by ring

lemma summable_v (K : ℝ) : Summable (fun k : ℤ => Real.exp (K - (lam ^ k + mu ^ k))) := by
  have h0 : ∀ i : ℕ, (i : ℝ) ≤ lam ^ i := fun i =>
    calc (i : ℝ) ≤ 2 ^ i := by exact_mod_cast Nat.lt_two_pow_self.le
      _ ≤ lam ^ i := pow_le_pow_left₀ (by norm_num) two_lt_lam.le i
  have hs : Summable (fun i : ℕ => Real.exp K * Real.exp (-(i:ℝ))) :=
    Real.summable_exp_neg_nat.mul_left _
  apply Summable.of_nat_of_neg
  · refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun i => ?_) hs
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 := h0 i
    have h2 : 0 < mu ^ (i:ℤ) := zpow_pos mu_pos _
    simp only [zpow_natCast] at h2 ⊢
    linarith
  · refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun i => ?_) hs
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 := h0 i
    have h2 : 0 < lam ^ (-(i:ℤ)) := zpow_pos lam_pos _
    have h3 : mu ^ (-(i:ℤ)) = lam ^ i := by
      rw [mu_eq, inv_zpow, zpow_neg, inv_inv, zpow_natCast]
    rw [h3]
    linarith

lemma term_bound (m n : ℤ) (R R' : ℝ) : ∃ v : ℤ → ℝ, Summable v ∧
    ∀ (k : ℤ) (s x y : ℂ), |s.im| ≤ 1/4 → |s.re| ≤ R' → ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖W (s + k) * chi m n ((lam:ℂ) ^ k * x) ((mu:ℂ) ^ k * y)‖ ≤ v k := by
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(2 * Real.log lam * R')) / 4 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * Real.pi * (|al m n| + |be m n|) * R := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨_, summable_v ((L + 1) ^ 2 / (4 * c)), fun k s x y h1 h2 h3 h4 => ?_⟩
  have w1 := W_bound s h1 h2 k
  have w2 := chi_bound m n x y h3 h4 k
  rw [← hc] at w1
  rw [← hL] at w2
  rw [norm_mul]
  refine (mul_le_mul w1 w2 (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  generalize lam ^ k + mu ^ k = T
  have h5 : (L + 1) * T - c * T ^ 2 ≤ (L + 1) ^ 2 / (4 * c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * c * T - (L + 1))]
  linarith

/- Assembly. -/
noncomputable def tm (m n : ℤ) (s₀ : ℂ) (k : ℤ) (q : ℂ × V) : ℂ :=
  Sc (q.2 0 - q.1 / 4 + k - s₀) *
    (W (q.2 0 - q.1 / 4 + k) * chi m n ((lam:ℂ) ^ k * q.2 1) ((mu:ℂ) ^ k * q.2 2))

lemma tm_diff (m n : ℤ) (s₀ : ℂ) (k : ℤ) : Differentiable ℂ (tm m n s₀ k) := by
  have h0 : ∀ i : Fin 3, Differentiable ℂ (fun q : ℂ × V => q.2 i) := fun i => by fun_prop
  have h1 : Differentiable ℂ (fun q : ℂ × V => Sc (q.2 0 - q.1 / 4 + k - s₀)) :=
    Sc_diff.comp (by fun_prop)
  unfold tm W chi
  fun_prop

lemma D0_open : IsOpen D0 := by
  unfold D0
  apply isOpen_lt _ continuous_const
  fun_prop

lemma D0_im {q : ℂ × V} (hq : q ∈ D0) : |(q.2 0 - q.1 / 4).im| ≤ 1/4 := by
  have h := abs_lt.1 (show |q.1.im - 4 * (q.2 0).im| < 1 from hq)
  have h1 : (q.2 0 - q.1 / 4).im = (q.2 0).im - q.1.im / 4 := by simp
  rw [h1, abs_le]
  constructor <;> linarith

lemma tm_bound (m n : ℤ) (R : ℝ) : ∃ v : ℤ → ℝ, Summable v ∧ ∀ s₀ : ℂ, |s₀.im| ≤ 1/4 →
    ∀ (k : ℤ), ∀ q ∈ D0, ‖q‖ ≤ R → ‖tm m n s₀ k q‖ ≤ v k := by
  obtain ⟨A, hA0, hA⟩ := Sc_bound
  obtain ⟨v, hv, hb⟩ := term_bound m n R (2 * R)
  refine ⟨fun k => A * v k, hv.mul_left A, fun s₀ hs k q hq hR => ?_⟩
  have h1 : ‖q.1‖ ≤ R := (norm_fst_le q).trans hR
  have h2 : ∀ i, ‖q.2 i‖ ≤ R := fun i => (norm_le_pi_norm q.2 i).trans ((norm_snd_le q).trans hR)
  have h3 := D0_im hq
  have h4 : |(q.2 0 - q.1 / 4).re| ≤ 2 * R := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have : ‖q.1 / 4‖ = ‖q.1‖ / 4 := by simp
    rw [this]
    linarith [h2 0, norm_nonneg q.1]
  have h5 : |(q.2 0 - q.1 / 4 + k - s₀).im| ≤ 1/2 := by
    have : (q.2 0 - q.1 / 4 + k - s₀).im = (q.2 0 - q.1 / 4).im - s₀.im := by simp
    rw [this]
    refine (abs_sub _ _).trans ?_
    linarith
  unfold tm
  rw [norm_mul]
  exact mul_le_mul (hA _ h5) (hb k _ _ _ h3 h4 (h2 1) (h2 2)) (norm_nonneg _) hA0

lemma tm_act (m n : ℤ) (s₀ : ℂ) (k k' a b : ℤ) (z : ℂ) (p : V) :
    tm m n s₀ k (z, act k' a b p) = tm m n s₀ (k + k') (z, p) := by
  unfold tm
  simp only [act_0, act_1, act_2, chi_shift]
  have h : p 0 + k' - z / 4 + k = p 0 - z / 4 + ((k + k' : ℤ) : ℂ) := by
    push_cast
    ring
  rw [h]

lemma key_series (m n : ℤ) (C : Set (ℂ × V)) (hC : IsCompact C) (hCD : C ⊆ D0) :
    ∃ B : ℝ, ∀ q₀ ∈ D0, ∃ F : ℂ × V → ℂ, DifferentiableOn ℂ F D0 ∧
      (∀ (k a b : ℤ) (z : ℂ) (p : V), F (z, act k a b p) = F (z, p)) ∧
      (∀ q ∈ C, ‖F q‖ ≤ B) ∧
      ∀ x y : ℂ, F (q₀.1, ![q₀.2 0, x, y]) = W (q₀.2 0 - q₀.1 / 4) * chi m n x y := by
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  obtain ⟨v, hv, hb⟩ := tm_bound m n R
  refine ⟨∑' k, v k, fun q₀ hq₀ => ?_⟩
  have hs := D0_im hq₀
  refine ⟨fun q => ∑' k, tm m n (q₀.2 0 - q₀.1 / 4) k q, ?_, ?_, ?_, ?_⟩
  · apply differentiableOn_tsum_loc D0_open _ (fun k => (tm_diff m n _ k).differentiableOn)
    intro q hq
    obtain ⟨w, hw, hwb⟩ := tm_bound m n (‖q‖ + 1)
    refine ⟨ball q 1 ∩ D0, inter_mem (ball_mem_nhds q one_pos) (D0_open.mem_nhds hq), w, hw,
      fun k y hy => hwb _ hs k y hy.2 ?_⟩
    have h1 := mem_ball_iff_norm.1 hy.1
    have h2 := norm_le_norm_add_norm_sub' y q
    linarith
  · intro k a b z p
    simp only [tm_act]
    exact (Equiv.addRight k).tsum_eq (fun j => tm m n (q₀.2 0 - q₀.1 / 4) j (z, p))
  · intro q hq
    exact tsum_of_norm_bounded hv.hasSum (fun k => hb _ hs k q (hCD hq) (hR q hq))
  · intro x y
    have h0 : ∀ k : ℤ, k ≠ 0 →
        tm m n (q₀.2 0 - q₀.1 / 4) k (q₀.1, ![q₀.2 0, x, y]) = 0 := by
      intro k hk
      have h : q₀.2 0 - q₀.1 / 4 + k - (q₀.2 0 - q₀.1 / 4) = k := by ring
      simp only [tm, Matrix.cons_val_zero]
      rw [h, Sc_int k hk, zero_mul]
    show ∑' k, tm m n (q₀.2 0 - q₀.1 / 4) k (q₀.1, ![q₀.2 0, x, y]) = _
    rw [tsum_eq_single 0 h0]
    simp [tm, Sc_zero]



/- PART D: the strip is Stein, the base is not -/
noncomputable def P (q : ℂ × V) : ℂ × X.{u} := (q.1, pr q.2)

lemma P_open : IsOpenMap P.{u} := IsOpenMap.id.prodMap pr_isOpenMap
lemma P_cont : Continuous P.{u} := continuous_fst.prodMk (pr_continuous.comp continuous_snd)
lemma P_surj : Function.Surjective P.{u} := by
  rintro ⟨z, x⟩; obtain ⟨p, rfl⟩ := pr_surj x; exact ⟨(z, p), rfl⟩
lemma P_act (k a b : ℤ) (z : ℂ) (p : V) : P.{u} (z, act k a b p) = P (z, p) :=
  Prod.ext rfl (pr_act k a b p)

/-- `exp (c * 2 pi i t)` on the base, `c` an integer. -/
noncomputable def G (c : ℤ) (x : X.{u}) : ℂ :=
  Complex.exp (c * (2 * Real.pi * Complex.I * (Function.surjInv pr_surj x) 0))

lemma exp_shift (c k : ℤ) (t : ℂ) : Complex.exp (c * (2 * Real.pi * Complex.I * (t + k))) =
    Complex.exp (c * (2 * Real.pi * Complex.I * t)) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨c * k, by push_cast; ring⟩

lemma G_pr (c : ℤ) (p : V) : G.{u} c (pr p) = Complex.exp (c * (2 * Real.pi * Complex.I * p 0)) := by
  obtain ⟨k, a, b, h⟩ := (pr_eq_iff _ _).1 (Function.surjInv_eq pr_surj (pr.{u} p))
  have h0 : p 0 = Function.surjInv pr_surj (pr.{u} p) 0 + k := congrFun h 0
  rw [G, ← exp_shift c k, h0]

lemma G_smooth (c : ℤ) : ContMDiff 𝓘(ℂ, V) 𝓘(ℂ) ∞ (G.{u} c) := by
  apply descend
  simp only [G_pr]
  fun_prop

lemma G_ne (c : ℤ) (x : X.{u}) : G c x ≠ 0 := Complex.exp_ne_zero _

lemma log_G (c : ℤ) (p : V) : Real.log ‖G.{u} c (pr p)‖ = -(c * (2 * Real.pi * (p 0).im)) := by
  rw [G_pr, Complex.norm_exp, Real.log_exp]
  simp [Complex.mul_re, Complex.mul_im]

noncomputable def aa (x : X.{u}) : EReal := ((2 / Real.pi * Real.log ‖G (-1) x‖ + (-1) : ℝ) : EReal)
noncomputable def bb (x : X.{u}) : EReal := ((2 / Real.pi * Real.log ‖G 1 x‖ + (-1) : ℝ) : EReal)

lemma aa_pr (p : V) : aa.{u} (pr p) = ((4 * (p 0).im - 1 : ℝ) : EReal) := by
  have := Real.pi_ne_zero
  rw [aa, log_G]; congr 1; push_cast; field_simp; ring
lemma bb_pr (p : V) : bb.{u} (pr p) = ((-(4 * (p 0).im) - 1 : ℝ) : EReal) := by
  have := Real.pi_ne_zero
  rw [bb, log_G]; congr 1; push_cast; field_simp; ring

lemma aa_psh : Plurisubharmonic (E := V) aa.{u} :=
  psh_log _ (G_smooth _) (G_ne _) _ _ (by positivity)
lemma bb_psh : Plurisubharmonic (E := V) bb.{u} :=
  psh_log _ (G_smooth _) (G_ne _) _ _ (by positivity)

lemma aa_lt (x : X.{u}) : aa x < -bb x := by
  obtain ⟨p, rfl⟩ := pr_surj x
  rw [aa_pr, bb_pr, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith

/-- The strip. -/
def Om : Set (ℂ × X.{u}) := {q | aa q.2 < (q.1.im : EReal) ∧ (q.1.im : EReal) < -bb q.2}

lemma mem_Om (q : ℂ × V) : P.{u} q ∈ Om ↔ q ∈ D0 := by
  change aa (pr q.2) < (q.1.im : EReal) ∧ (q.1.im : EReal) < -bb (pr q.2) ↔ _
  rw [aa_pr, bb_pr, ← EReal.coe_neg, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, D0, mem_ofPred_eq, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma D0_open' : IsOpen D0 := by
  have : Continuous (fun q : ℂ × V => |q.1.im - 4 * (q.2 0).im|) := by fun_prop
  exact isOpen_lt this continuous_const

lemma Om_eq : Om.{u} = P '' D0 := by
  ext x; constructor
  · intro hx; obtain ⟨q, rfl⟩ := P_surj x; exact ⟨q, (mem_Om q).1 hx, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact (mem_Om q).2 hq

lemma Om_open : IsOpen Om.{u} := by rw [Om_eq]; exact P_open _ D0_open'

/-- Deck invariance of a function on `ℂ × V`. -/
def Inv (F : ℂ × V → ℂ) : Prop := ∀ (k a b : ℤ) (z : ℂ) (p : V), F (z, act k a b p) = F (z, p)

lemma lift_fun (F : ℂ × V → ℂ) (hF : DifferentiableOn ℂ F D0) (hi : Inv F) :
    ∃ f : ℂ × X.{u} → ℂ, ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, V)) 𝓘(ℂ) ∞ f Om ∧ ∀ q, f (P q) = F q := by
  have key : ∀ q : ℂ × V, F (q.1, Function.surjInv pr_surj (pr.{u} q.2)) = F q := by
    intro q
    obtain ⟨k, a, b, h⟩ := (pr_eq_iff _ _).1 (Function.surjInv_eq pr_surj (pr.{u} q.2))
    rw [← hi k a b, ← h]
  refine ⟨fun q => F (q.1, Function.surjInv pr_surj q.2), ?_, key⟩
  apply descendOn _ Om_open
  have hs : {q : ℂ × V | (q.1, pr.{u} q.2) ∈ Om} = D0 := by ext q; exact mem_Om q
  rw [hs]
  exact hF.congr fun q _ => key q

/- D1 (helper 4) -/
lemma chi_lattice (x y x' y' : ℂ) (h1 : chi 1 0 x y = chi 1 0 x' y')
    (h2 : chi 0 1 x y = chi 0 1 x' y') :
    ∃ a b : ℤ, x = x' + (a + b * lam) ∧ y = y' + (a + b * mu) := by
  have hd : (lam : ℂ) - mu ≠ 0 := by
    have : lam - mu ≠ 0 := ne_of_gt (by linarith [two_lt_lam, lam_add_mu])
    exact_mod_cast this
  have hA : (al 1 0 : ℂ) * (lam - mu) = -mu := by rw [al]; push_cast; field_simp; ring
  have hB : (be 1 0 : ℂ) * (lam - mu) = lam := by rw [be]; push_cast; field_simp; ring
  have hA' : (al 0 1 : ℂ) * (lam - mu) = 1 := by rw [al]; push_cast; field_simp; ring
  have hB' : (be 0 1 : ℂ) * (lam - mu) = -1 := by rw [be]; push_cast; field_simp; ring
  rw [chi, chi, Complex.exp_eq_exp_iff_exists_int] at h1 h2
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have ha' : (al 1 0 : ℂ) * x + be 1 0 * y = al 1 0 * x' + be 1 0 * y' + a :=
    mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [ha]; ring)
  have hb' : (al 0 1 : ℂ) * x + be 0 1 * y = al 0 1 * x' + be 0 1 * y' + b :=
    mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [hb]; ring)
  have ea : -(mu : ℂ) * (x - x') + lam * (y - y') = a * (lam - mu) := by
    linear_combination (lam - mu : ℂ) * ha' - (x - x') * hA - (y - y') * hB
  have eb : (x - x') - (y - y') = b * (lam - mu) := by
    linear_combination (lam - mu : ℂ) * hb' - (x - x') * hA' - (y - y') * hB'
  exact ⟨a, b, mul_left_cancel₀ hd (by linear_combination ea + (lam : ℂ) * eb),
    mul_left_cancel₀ hd (by linear_combination ea + (mu : ℂ) * eb)⟩

lemma sep_up (q q' : ℂ × V) (hq : q ∈ D0) (hq' : q' ∈ D0) (hne : P.{u} q ≠ P q') :
    ∃ F : ℂ × V → ℂ, DifferentiableOn ℂ F D0 ∧ Inv F ∧ F q ≠ F q' := by
  obtain ⟨z, p⟩ := q
  obtain ⟨z', p'⟩ := q'
  by_cases hz : z = z'
  swap
  · exact ⟨Prod.fst, differentiable_fst.differentiableOn, fun _ _ _ _ _ => rfl, hz⟩
  subst hz
  by_cases he : Complex.exp (2 * Real.pi * Complex.I * p 0) =
      Complex.exp (2 * Real.pi * Complex.I * p' 0)
  swap
  · refine ⟨fun q => Complex.exp (2 * Real.pi * Complex.I * q.2 0), by fun_prop, ?_, he⟩
    intro k a b z p
    simpa using exp_shift 1 k (p 0)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have h0 : p 0 = p' 0 + n := mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [hn]; ring)
  obtain ⟨r, hr⟩ : ∃ r, r = act (-n) 0 0 p := ⟨_, rfl⟩
  have hr0 : r 0 = p' 0 := by rw [hr, act_0, h0]; push_cast; ring
  have er : r = ![p' 0, r 1, r 2] := by
    ext i; fin_cases i
    · exact hr0
    · rfl
    · rfl
  have ep : p' = ![p' 0, p' 1, p' 2] := by ext i; fin_cases i <;> rfl
  have main : ∀ m l : ℤ, chi m l (r 1) (r 2) ≠ chi m l (p' 1) (p' 2) →
      ∃ F : ℂ × V → ℂ, DifferentiableOn ℂ F D0 ∧ Inv F ∧ F (z, p) ≠ F (z, p') := by
    intro m l hc
    obtain ⟨B, hB⟩ := key_series m l ∅ isCompact_empty (empty_subset _)
    obtain ⟨F, hF, hi, -, hv⟩ := hB (z, p') hq'
    refine ⟨F, hF, hi, fun h => hc ?_⟩
    have e1 : F (z, r) = W (p' 0 - z / 4) * chi m l (r 1) (r 2) :=
      (congrArg (fun v => F (z, v)) er).trans (hv (r 1) (r 2))
    have e2 : F (z, p') = W (p' 0 - z / 4) * chi m l (p' 1) (p' 2) :=
      (congrArg (fun v => F (z, v)) ep).trans (hv (p' 1) (p' 2))
    have e3 : F (z, r) = F (z, p) := by rw [hr]; exact hi _ _ _ _ _
    have hW : W (p' 0 - z / 4) ≠ 0 := Complex.exp_ne_zero _
    exact mul_left_cancel₀ hW (e1.symm.trans (e3.trans (h.trans e2)))
  by_cases c1 : chi 1 0 (r 1) (r 2) = chi 1 0 (p' 1) (p' 2)
  swap
  · exact main 1 0 c1
  by_cases c2 : chi 0 1 (r 1) (r 2) = chi 0 1 (p' 1) (p' 2)
  swap
  · exact main 0 1 c2
  obtain ⟨a, b, h1, h2⟩ := chi_lattice _ _ _ _ c1 c2
  have hact : r = act 0 a b p' := by
    ext i; fin_cases i
    · simpa using hr0
    · simpa using h1
    · simpa using h2
  exact absurd ((P_act (-n) 0 0 z p).symm.trans (by rw [← hr, hact]; exact P_act 0 a b z p')) hne


/- D2 (helper 5) -/
/-- `q` satisfies every bound that invariant functions satisfy on `C`. -/
def Dom (C : Set (ℂ × V)) (q : ℂ × V) : Prop :=
  ∀ F : ℂ × V → ℂ, DifferentiableOn ℂ F D0 → Inv F → ∀ B : ℝ, (∀ c ∈ C, ‖F c‖ ≤ B) → ‖F q‖ ≤ B

lemma dom_act {C : Set (ℂ × V)} {z : ℂ} {p : V} (h : Dom C (z, p)) (k a b : ℤ) :
    Dom C (z, act k a b p) := fun F hF hi B hB => by rw [hi]; exact h F hF hi B hB

lemma dom_lin {C : Set (ℂ × V)} {q : ℂ × V} (h : Dom C q) (e : ℤ) (g M : ℝ)
    (hM : ∀ c ∈ C, -(e * ((c.2 0).im - g * c.1.im)) ≤ M) :
    -(e * ((q.2 0).im - g * q.1.im)) ≤ M := by
  have n : ∀ q : ℂ × V, ‖Complex.exp (e * (2 * Real.pi * Complex.I * q.2 0)) *
      Complex.exp (-(e * (2 * Real.pi * Complex.I * (g * q.1))))‖ =
      Real.exp (2 * Real.pi * -(e * ((q.2 0).im - g * q.1.im))) := by
    intro q
    rw [← Complex.exp_add, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have := h (fun q => Complex.exp (e * (2 * Real.pi * Complex.I * q.2 0)) *
      Complex.exp (-(e * (2 * Real.pi * Complex.I * (g * q.1))))) (by fun_prop)
    (fun k a b z p => by simp only [act_0, exp_shift])
    (Real.exp (2 * Real.pi * M)) (fun c hc => by
      rw [n]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM c hc) (by positivity)))
  rw [n, Real.exp_le_exp] at this
  exact le_of_mul_le_mul_left this (by positivity)

lemma dom_abs {C : Set (ℂ × V)} {q : ℂ × V} (h : Dom C q) (g M : ℝ)
    (hM : ∀ c ∈ C, |(c.2 0).im - g * c.1.im| ≤ M) : |(q.2 0).im - g * q.1.im| ≤ M := by
  have h1 := dom_lin h 1 g M (fun c hc => by
    have := (abs_le.1 (hM c hc)).1; push_cast; linarith)
  have h2 := dom_lin h (-1) g M (fun c hc => by
    have := (abs_le.1 (hM c hc)).2; push_cast; linarith)
  push_cast at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma W_lower (S : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, ‖s‖ ≤ S → c ≤ ‖W s‖ := by
  have hc : Continuous (fun s : ℂ => ‖W s‖) := by unfold W; fun_prop
  obtain ⟨s₀, -, hs⟩ := (isCompact_closedBall (0:ℂ) |S|).exists_isMinOn
    ⟨0, by simp⟩ hc.continuousOn
  refine ⟨‖W s₀‖, norm_pos_iff.2 (Complex.exp_ne_zero _), fun s h => hs ?_⟩
  simpa using h.trans (le_abs_self S)

lemma dom_chi (C : Set (ℂ × V)) (hC : IsCompact C) (hCD : C ⊆ D0) (S : ℝ) (m n : ℤ) :
    ∃ L : ℝ, ∀ q ∈ D0, Dom C q → ‖q.2 0 - q.1 / 4‖ ≤ S →
      -(al m n * (q.2 1).im + be m n * (q.2 2).im) ≤ L := by
  obtain ⟨B, hB⟩ := key_series m n C hC hCD
  obtain ⟨c, hc, hW⟩ := W_lower S
  refine ⟨B / c, fun q hq h hS => ?_⟩
  obtain ⟨F, hF, hi, hb, he⟩ := hB q hq
  have h1 := h F hF hi B hb
  have h2 : ![q.2 0, q.2 1, q.2 2] = q.2 := by ext i; fin_cases i <;> rfl
  have h3 := he (q.2 1) (q.2 2)
  rw [h2] at h3
  have h4 : ‖chi m n (q.2 1) (q.2 2)‖ =
      Real.exp (2 * Real.pi * -(al m n * (q.2 1).im + be m n * (q.2 2).im)) := by
    rw [chi, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [show F q = _ from h3, norm_mul, h4] at h1
  generalize -(al m n * (q.2 1).im + be m n * (q.2 2).im) = v at h1 ⊢
  have h5 : Real.exp (2 * Real.pi * v) ≤ B / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hW _ hS) (Real.exp_pos _).le).trans h1
  refine le_trans ?_ h5
  rcases le_total v 0 with hv | hv
  · exact hv.trans (Real.exp_pos _).le
  · nlinarith [Real.add_one_le_exp (2 * Real.pi * v), Real.pi_gt_three]

lemma solve_1 (x y : ℝ) :
    x = (al 1 0 * x + be 1 0 * y) + (al 0 1 * x + be 0 1 * y) * lam := by
  have : lam - mu ≠ 0 := by linarith [two_lt_lam, lam_add_mu]
  unfold al be; push_cast; field_simp; ring

lemma solve_2 (x y : ℝ) :
    y = (al 1 0 * x + be 1 0 * y) + (al 0 1 * x + be 0 1 * y) * mu := by
  have : lam - mu ≠ 0 := by linarith [two_lt_lam, lam_add_mu]
  unfold al be; push_cast; field_simp; ring

lemma comb_abs {u v L s : ℝ} (hu : |u| ≤ L) (hv : |v| ≤ L) (hs : 0 < s) (hs' : s < 3) :
    |u + v * s| ≤ 4 * L := by
  have h0 : 0 ≤ L := (abs_nonneg u).trans hu
  calc |u + v * s| ≤ |u| + |v * s| := abs_add_le _ _
    _ = |u| + |v| * s := by rw [abs_mul, abs_of_pos hs]
    _ ≤ L + L * 3 := add_le_add hu (mul_le_mul hv hs'.le hs.le h0)
    _ = 4 * L := by ring

lemma comb_pos {u v s : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hs : 0 < s) (hs' : s < 3) : |u + v * s| ≤ 4 := by
  rw [abs_of_nonneg (by positivity)]; nlinarith

lemma exists_shift (x : ℝ) : ∃ k : ℤ, 0 ≤ x + k ∧ x + k ≤ 1 :=
  ⟨-⌊x⌋, by push_cast; linarith [Int.floor_le x], by push_cast; linarith [Int.lt_floor_add_one x]⟩

lemma normal_bound (C : Set (ℂ × V)) (hC : IsCompact C) (hCD : C ⊆ D0) :
    ∃ R m : ℝ, m < 1 ∧ ∀ q ∈ D0,
      (∀ F : ℂ × V → ℂ, DifferentiableOn ℂ F D0 → Inv F → ∀ B : ℝ, (∀ c ∈ C, ‖F c‖ ≤ B) → ‖F q‖ ≤ B) →
      ∃ q' : ℂ × V, P.{u} q' = P q ∧ ‖q'‖ ≤ R ∧ |q'.1.im - 4 * (q'.2 0).im| ≤ m := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, 0, zero_lt_one, fun q hq h => ?_⟩
    have := h (fun _ => 1) (differentiableOn_const _) (fun _ _ _ _ _ => rfl) 0 (by simp)
    norm_num at this
  obtain ⟨c, hc, hmax⟩ := hC.exists_isMaxOn hne
    (f := fun c : ℂ × V => |c.1.im - 4 * (c.2 0).im|) (by fun_prop)
  obtain ⟨R1, hR1⟩ := hC.exists_bound_of_continuousOn (f := fun c : ℂ × V => c.1) (by fun_prop)
  obtain ⟨T, hT⟩ := hC.exists_bound_of_continuousOn (f := fun c : ℂ × V => c.2 0) (by fun_prop)
  obtain ⟨L1, h1⟩ := dom_chi C hC hCD (1 + T + R1) 1 0
  obtain ⟨L2, h2⟩ := dom_chi C hC hCD (1 + T + R1) (-1) 0
  obtain ⟨L3, h3⟩ := dom_chi C hC hCD (1 + T + R1) 0 1
  obtain ⟨L4, h4⟩ := dom_chi C hC hCD (1 + T + R1) 0 (-1)
  obtain ⟨L, l1, l2, l3, l4⟩ : ∃ L, L1 ≤ L ∧ L2 ≤ L ∧ L3 ≤ L ∧ L4 ≤ L :=
    ⟨max (max L1 L2) (max L3 L4), by simp, by simp, by simp, by simp⟩
  refine ⟨R1 + (1 + T) + (4 + 4 * L), |c.1.im - 4 * (c.2 0).im|, hCD hc, ?_⟩
  rintro ⟨z, p⟩ hq h
  have hz : ‖z‖ ≤ R1 := h (fun q => q.1) (by fun_prop) (fun _ _ _ _ _ => rfl) R1 hR1
  have ht : |(p 0).im| ≤ T := by
    have := dom_abs h 0 T (fun c hc => by
      simpa using (Complex.abs_im_le_norm _).trans (hT c hc))
    simpa using this
  have hm : |z.im - 4 * (p 0).im| ≤ |c.1.im - 4 * (c.2 0).im| := by
    have e : ∀ s t : ℝ, |t - 1 / 4 * s| = |s - 4 * t| / 4 := by
      intro s t
      rw [show t - 1 / 4 * s = -((s - 4 * t) / 4) by ring, abs_neg, abs_div]
      norm_num
    have := dom_abs h (1 / 4) (|c.1.im - 4 * (c.2 0).im| / 4) (fun d hd => by
      have h5 : |d.1.im - 4 * (d.2 0).im| ≤ |c.1.im - 4 * (c.2 0).im| := hmax hd
      rw [e]; linarith)
    rw [e] at this
    simp only at this
    linarith
  obtain ⟨k, hk0, hk1⟩ := exists_shift (p 0).re
  obtain ⟨p1, hp1⟩ : ∃ p1, p1 = act k 0 0 p := ⟨_, rfl⟩
  have h10 : p1 0 = p 0 + k := by rw [hp1]; rfl
  have him : (p1 0).im = (p 0).im := by rw [h10]; simp
  have hre : (p1 0).re = (p 0).re + k := by rw [h10]; simp
  have hd1 : Dom C (z, p1) := by rw [hp1]; exact dom_act h k 0 0
  have hq1 : (z, p1) ∈ D0 := by
    change |z.im - 4 * (p1 0).im| < 1
    rw [him]; exact hq
  have hP1 : P.{u} (z, p1) = P (z, p) := by rw [hp1, P_act]
  have hn0 : ‖p1 0‖ ≤ 1 + T := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [him, hre, abs_of_nonneg hk0]; linarith
  have hs : ‖p1 0 - z / 4‖ ≤ 1 + T + R1 := by
    have h5 : ‖z / 4‖ ≤ R1 := by
      rw [norm_div]; norm_num; linarith [norm_nonneg z]
    linarith [norm_sub_le (p1 0) (z / 4)]
  have a1 := h1 _ hq1 hd1 hs
  have a2 := h2 _ hq1 hd1 hs
  have a3 := h3 _ hq1 hd1 hs
  have a4 := h4 _ hq1 hd1 hs
  have n1 : al (-1) 0 = -al 1 0 := by unfold al; push_cast; ring
  have n2 : be (-1) 0 = -be 1 0 := by unfold be; push_cast; ring
  have n3 : al 0 (-1) = -al 0 1 := by unfold al; push_cast; ring
  have n4 : be 0 (-1) = -be 0 1 := by unfold be; push_cast; ring
  rw [n1, n2] at a2
  rw [n3, n4] at a4
  simp only at a1 a2 a3 a4
  have w1 : |al 1 0 * (p1 1).im + be 1 0 * (p1 2).im| ≤ L :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have w2 : |al 0 1 * (p1 1).im + be 0 1 * (p1 2).im| ≤ L :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hl3 : lam < 3 := by linarith [lam_lt]
  have hm3 : mu < 3 := by linarith [lam_pos, lam_add_mu]
  have ix := comb_abs w1 w2 lam_pos hl3
  have iy := comb_abs w1 w2 mu_pos hm3
  rw [← solve_1] at ix
  rw [← solve_2] at iy
  obtain ⟨a, ha0, ha1⟩ := exists_shift (al 1 0 * (p1 1).re + be 1 0 * (p1 2).re)
  obtain ⟨b, hb0, hb1⟩ := exists_shift (al 0 1 * (p1 1).re + be 0 1 * (p1 2).re)
  have rx := comb_pos ha0 ha1 hb0 hb1 lam_pos hl3
  have ry := comb_pos ha0 ha1 hb0 hb1 mu_pos hm3
  have ex : ((act 0 a b p1) 1).re = (al 1 0 * (p1 1).re + be 1 0 * (p1 2).re + a) +
      (al 0 1 * (p1 1).re + be 0 1 * (p1 2).re + b) * lam := by
    have := solve_1 (p1 1).re (p1 2).re
    simp; linarith
  have ey : ((act 0 a b p1) 2).re = (al 1 0 * (p1 1).re + be 1 0 * (p1 2).re + a) +
      (al 0 1 * (p1 1).re + be 0 1 * (p1 2).re + b) * mu := by
    have := solve_2 (p1 1).re (p1 2).re
    simp; linarith
  rw [← ex] at rx
  rw [← ey] at ry
  have jx : ((act 0 a b p1) 1).im = (p1 1).im := by simp
  have jy : ((act 0 a b p1) 2).im = (p1 2).im := by simp
  have j0 : (act 0 a b p1) 0 = p1 0 := by simp
  have hR0 : 0 ≤ R1 := (norm_nonneg z).trans hz
  have hT0 : 0 ≤ T := (abs_nonneg _).trans ht
  have hL0 : 0 ≤ L := (abs_nonneg _).trans w1
  refine ⟨(z, act 0 a b p1), (P_act 0 a b z p1).trans hP1, ?_, ?_⟩
  · refine norm_prod_le_iff.2 ⟨by change ‖z‖ ≤ _; linarith, ?_⟩
    change ‖act 0 a b p1‖ ≤ _
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    have b0 : ‖(act 0 a b p1) 0‖ ≤ R1 + (1 + T) + (4 + 4 * L) := by rw [j0]; linarith
    have b1 : ‖(act 0 a b p1) 1‖ ≤ R1 + (1 + T) + (4 + 4 * L) := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [jx]; linarith
    have b2 : ‖(act 0 a b p1) 2‖ ≤ R1 + (1 + T) + (4 + 4 * L) := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [jy]; linarith
    intro i
    fin_cases i
    · exact b0
    · exact b1
    · exact b2
  · change |z.im - 4 * ((act 0 a b p1) 0).im| ≤ _
    rw [j0, him]; exact hm


/- D3 (helper 3) -/
lemma lift_compact (K : Set (ℂ × X.{u})) (hK : K ⊆ Om) (hc : IsCompact K) :
    ∃ C : Set (ℂ × V), IsCompact C ∧ C ⊆ D0 ∧ K ⊆ P '' C := by
  refine hc.induction_on (p := fun s => ∃ C : Set (ℂ × V), IsCompact C ∧ C ⊆ D0 ∧ s ⊆ P '' C)
    ⟨∅, isCompact_empty, empty_subset _, empty_subset _⟩ ?_ ?_ ?_
  · rintro s t hst ⟨C, h1, h2, h3⟩
    exact ⟨C, h1, h2, hst.trans h3⟩
  · rintro s t ⟨C, h1, h2, h3⟩ ⟨C', h1', h2', h3'⟩
    refine ⟨C ∪ C', h1.union h1', union_subset h2 h2', ?_⟩
    rw [image_union]
    exact union_subset_union h3 h3'
  · intro x hx
    obtain ⟨q, rfl⟩ := P_surj x
    obtain ⟨N, hN, hqN, hND⟩ := exists_compact_subset D0_open' ((mem_Om q).1 (hK hx))
    exact ⟨P '' N, mem_nhdsWithin_of_mem_nhds
      (P_open.image_mem_nhds (mem_interior_iff_mem_nhds.1 hqN)), N, hN, hND, Subset.rfl⟩

lemma hull_closed (K : Set (ℂ × X.{u})) (hK : K ⊆ Om) (hc : IsCompact K)
    (Q : Set (ℂ × V)) (hQ : IsCompact Q) (hQD : Q ⊆ D0) :
    IsCompact {q ∈ Q | ∀ f : ℂ × X.{u} → ℂ, ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, V)) 𝓘(ℂ) ∞ f Om →
      ∃ y ∈ K, ‖f (P q)‖ ≤ ‖f y‖} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · convert isCompact_empty (X := ℂ × V)
    refine eq_empty_of_forall_notMem ?_
    rintro q ⟨-, h⟩
    obtain ⟨y, hy, -⟩ := h (fun _ => 0) contMDiffOn_const
    exact hy
  · have hmax : ∀ f : ℂ × X.{u} → ℂ, ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, V)) 𝓘(ℂ) ∞ f Om →
        IsClosed {q ∈ Q | ∃ y ∈ K, ‖f (P q)‖ ≤ ‖f y‖} := by
      intro f hf
      obtain ⟨y, hy, hm⟩ := hc.exists_isMaxOn hne (hf.continuousOn.mono hK).norm
      have hs : {q ∈ Q | ∃ y ∈ K, ‖f (P q)‖ ≤ ‖f y‖} = {q ∈ Q | ‖f (P q)‖ ≤ ‖f y‖} := by
        ext q
        exact and_congr_right fun _ => ⟨fun ⟨z, hz, h⟩ => h.trans (hm hz), fun h => ⟨y, hy, h⟩⟩
      rw [hs]
      have hcont : ContinuousOn (fun q => ‖f (P q)‖) Q :=
        (hf.continuousOn.comp P_cont.continuousOn fun q hq => (mem_Om q).2 (hQD hq)).norm
      exact hcont.preimage_isClosed_of_isClosed hQ.isClosed isClosed_Iic
    refine hQ.of_isClosed_subset ?_ fun q hq => hq.1
    have he : {q ∈ Q | ∀ f : ℂ × X.{u} → ℂ, ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, V)) 𝓘(ℂ) ∞ f Om →
        ∃ y ∈ K, ‖f (P q)‖ ≤ ‖f y‖} = Q ∩ ⋂ (f : ℂ × X.{u} → ℂ)
          (_ : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, V)) 𝓘(ℂ) ∞ f Om), {q ∈ Q | ∃ y ∈ K, ‖f (P q)‖ ≤ ‖f y‖} := by
      ext q
      simp only [mem_inter_iff, mem_iInter]
      exact and_congr_right fun hq => forall₂_congr fun f hf => ⟨fun h => ⟨hq, h⟩, fun h => h.2⟩
    rw [he]
    exact hQ.isClosed.inter (isClosed_iInter fun f => isClosed_iInter fun hf => hmax f hf)


lemma stein_Om : SteinOn (𝓘(ℂ).prod 𝓘(ℂ, V)) Om.{u} := by
  have hsep : ∀ x ∈ Om.{u}, ∀ y ∈ Om.{u}, x ≠ y →
      ∃ f : ℂ × X.{u} → ℂ, ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, V)) 𝓘(ℂ) ∞ f Om ∧ f x ≠ f y := by
    intro x hx y hy hxy
    obtain ⟨q, rfl⟩ := P_surj x
    obtain ⟨q', rfl⟩ := P_surj y
    obtain ⟨F, hF, hi, hne⟩ := sep_up q q' ((mem_Om q).1 hx) ((mem_Om q').1 hy) hxy
    obtain ⟨f, hf, hfF⟩ := lift_fun F hF hi
    exact ⟨f, hf, by rwa [hfF, hfF]⟩
  refine ⟨Om_open, ?_, hsep, ?_⟩
  · refine ⟨fun x y hxy => ?_⟩
    obtain ⟨f, hf, hne⟩ := hsep x x.2 y y.2 (fun h => hxy (Subtype.ext h))
    exact separated_by_continuous (f := fun z : Om.{u} => f z)
      (continuousOn_iff_continuous_domRestrict.1 hf.continuousOn) hne
  · intro K hK hc
    obtain ⟨C, hC, hCD, hKC⟩ := lift_compact K hK hc
    obtain ⟨R, m, hm, hb⟩ := normal_bound.{u} C hC hCD
    let Q : Set (ℂ × V) := closedBall 0 R ∩ {q | |q.1.im - 4 * (q.2 0).im| ≤ m}
    have hcont : Continuous (fun q : ℂ × V => |q.1.im - 4 * (q.2 0).im|) := by fun_prop
    have hQ : IsCompact Q := (isCompact_closedBall 0 R).inter_right (isClosed_le hcont continuous_const)
    have hQD : Q ⊆ D0 := fun q hq => lt_of_le_of_lt hq.2 hm
    have hcl := (hull_closed K hK hc Q hQ hQD).image P_cont.{u}
    convert hcl using 1
    ext x
    constructor
    · rintro ⟨hx, hxf⟩
      obtain ⟨q, rfl⟩ := P_surj x
      obtain ⟨q', hq', hR, hm'⟩ := hb q ((mem_Om q).1 hx) (by
        intro F hF hi B hB
        obtain ⟨f, hf, hfF⟩ := lift_fun.{u} F hF hi
        obtain ⟨y, hy, hle⟩ := hxf f hf
        obtain ⟨c, hc', rfl⟩ := hKC hy
        rw [hfF, hfF] at hle
        exact hle.trans (hB c hc'))
      refine ⟨q', ⟨⟨by simpa using hR, hm'⟩, ?_⟩, hq'⟩
      rw [hq']; exact hxf
    · rintro ⟨q, ⟨hq, hf⟩, rfl⟩
      exact ⟨(mem_Om q).2 (hQD hq), hf⟩

/-- The base is Hausdorff: it embeds continuously in the strip by `x ↦ (4 i Im t, x)`.
So the refutation concerns the first question, for honest Hausdorff manifolds. -/
lemma X_t2 : T2Space X.{u} := by
  let g : X.{u} → ℂ × X.{u} :=
    fun x => (((2 / Real.pi * Real.log ‖G (-1) x‖ : ℝ) : ℂ) * Complex.I, x)
  have hg : Continuous g := by
    refine Continuous.prodMk ?_ continuous_id
    refine (Complex.continuous_ofReal.comp (continuous_const.mul ?_)).mul continuous_const
    exact (G_smooth.{u} (-1)).continuous.norm.log fun x => norm_ne_zero_iff.2 (G_ne _ x)
  have hm : ∀ x, g x ∈ Om := by
    intro x
    obtain ⟨p, rfl⟩ := pr_surj x
    have h4 : 2 / Real.pi * Real.log ‖G.{u} (-1) (pr p)‖ = 4 * (p 0).im := by
      have := Real.pi_ne_zero
      rw [log_G]; push_cast; field_simp; ring
    refine (mem_Om (((2 / Real.pi * Real.log ‖G.{u} (-1) (pr p)‖ : ℝ) : ℂ) * Complex.I, p)).2 ?_
    rw [D0, mem_ofPred_eq, h4]
    simp
  have : T2Space Om.{u} := stein_Om.2.1
  exact T2Space.of_injective_continuous (f := fun x => (⟨g x, hm x⟩ : Om.{u}))
    (fun _ _ h => congrArg (fun q : Om.{u} => q.1.2) h) (hg.subtype_mk hm)

lemma not_stein_X : ¬ SteinOn 𝓘(ℂ, V) (univ : Set X.{u}) := by
  rintro ⟨-, -, hsep, -⟩
  set t : ℂ := ((Real.pi / Real.log lam : ℝ) : ℂ) * Complex.I
  have hne : pr.{u} ![t, 0, 0] ≠ pr ![t, 0, Complex.I] := by
    intro h
    obtain ⟨k, a, b, h⟩ := (pr_eq_iff _ _).1 h
    have h2 := congrArg Complex.im (congrFun h 2)
    simp at h2
  obtain ⟨f, hf, hfne⟩ := hsep _ (mem_univ _) _ (mem_univ _) hne
  apply hfne
  have hd : ContMDiff 𝓘(ℂ, V) 𝓘(ℂ) ∞ (f ∘ pr) := (contMDiffOn_univ.1 hf).comp contMDiff_pr
  exact not_separated (f ∘ pr) (hd.contDiff.differentiable (by simp))
    (fun k a b p => congrArg f (pr_act k a b p))

end OMA.CE

open OMA.S_mo_49641 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_49641.main) := by
  intro h
  have := h 3 OMA.CE.X OMA.CE.aa OMA.CE.bb OMA.CE.aa_psh OMA.CE.bb_psh OMA.CE.aa_lt OMA.CE.stein_Om
  exact OMA.CE.not_stein_X (this.1 OMA.CE.X_t2)
