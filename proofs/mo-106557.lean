import OMAStatements.S_mo_106557
open OMA.S_mo_106557
open scoped BoundedContinuousFunction
open MeasureTheory SchwartzMap Laplacian LineDeriv Filter Set
open scoped Topology RealInnerProductSpace
noncomputable section
variable {n : ℕ}

private lemma secondMax {a : ℝ → ℝ} (h : IsLocalMax a 0) (hc : ContinuousAt a 0) :
    deriv (deriv a) 0 ≤ 0 := by
  by_contra! hp
  have hm := isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hc
  have he : a =ᶠ[𝓝 0] fun _ => a 0 := by
    filter_upwards [h, hm] with t ht ht' using le_antisymm ht ht'
  have hz := he.deriv.deriv_eq
  simp at hz
  exact hp.ne' hz

private lemma along (φ : 𝓢(SpaceD n, ℝ)) (x v : (SpaceD n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (x + s • v)) (∂_{v} φ (x + t • v)) t := by
  have h : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact (φ.hasFDerivAt _).comp_hasDerivAt t h

private lemma curvature (φ : 𝓢(SpaceD n, ℝ)) (x v : (SpaceD n)) (hv : ‖v‖ = 1) (c : ℝ)
    (hm : IsLocalMax (fun y => φ y + c * ‖y‖ ^ 2) x) :
    ∂_{v} (∂_{v} φ) x + 2 * c ≤ 0 := by
  let a := fun t : ℝ => φ (x + t • v) + c * ‖x + t • v‖ ^ 2
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt] using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).continuousAt (x := 0)
  have ha : IsLocalMax a 0 := by
    filter_upwards [ht.eventually hm] with t h using by simpa [a] using h
  have hd (t : ℝ) : HasDerivAt a
      (∂_{v} φ (x + t • v) + c * (2 * (⟪x, v⟫ + t))) t := by
    have h : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    simpa [a, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
      using (along φ x v t).fun_add (h.norm_sq.const_mul c)
  have h := secondMax ha (hd 0).continuousAt
  rw [show deriv a = _ from funext (fun t => (hd t).deriv),
    ((along (∂_{v} φ) x v 0).fun_add ((((hasDerivAt_id' (0 : ℝ)).const_add
      ⟪x, v⟫).const_mul 2).const_mul c)).deriv] at h
  simpa [mul_comm c] using h

/-- A positive quadratic perturbation forces the maximum onto the frontier. -/
private lemma upperD {Ω : Set (SpaceD n)} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {R : ℝ} (hr : ∀ x ∈ closure Ω, ‖x‖ ≤ R) (φ : 𝓢(SpaceD n, ℝ))
    (hz : ∀ x ∈ frontier Ω, φ x = 0) (z : (SpaceD n)) (hz' : z ∈ Ω) :
    φ z ≤ (R^2 + 1) * ‖restrictD Ω (Δ φ)‖ := by
  by_contra! bad
  obtain ⟨c, hc, hc'⟩ := exists_between
    ((lt_div_iff₀' (by positivity : 0 < R^2 + 1)).mpr bad)
  have cp := lt_of_le_of_lt (norm_nonneg _) hc
  let a := fun x : (SpaceD n) => φ x + c * ‖x‖ ^ 2
  have ha : Continuous a := φ.continuous.add (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨x, hx, hmax⟩ := hb.isCompact_closure.exists_isMaxOn
    ⟨z, subset_closure hz'⟩ ha.continuousOn
  have xi : x ∈ Ω := by
    by_contra hn
    have hx0 := hz x (by rw [frontier, ho.interior_eq]; exact ⟨hx,hn⟩)
    have h := hmax (subset_closure hz')
    change φ z + c * ‖z‖ ^ 2 ≤ φ x + c * ‖x‖ ^ 2 at h
    have hsq := pow_le_pow_left₀ (norm_nonneg x) (hr x hx) 2
    nlinarith [(lt_div_iff₀' (by positivity : 0 < R^2 + 1)).mp hc',
      mul_le_mul_of_nonneg_left hsq cp.le, mul_nonneg cp.le (sq_nonneg ‖z‖)]
  have hm : IsLocalMax a x := by
    filter_upwards [ho.mem_nhds xi] with y hy using hmax (subset_closure hy)
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have hi (i : Fin (n+1)) := curvature φ x (b i) (b.norm_eq_one i) c hm
  have hl : Δ φ x ≤ -2 * c := by
    rw [SchwartzMap.laplacian_eq_sum b, sum_apply]
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => -(∂_{b i} (∂_{b i} φ) x))
      (fun i _ => by linarith [hi i]) (Finset.mem_univ (0 : Fin (n+1)))
    rw [Finset.sum_neg_distrib] at hs
    linarith [hi 0]
  have hn : ‖Δ φ x‖ ≤ ‖restrictD Ω (Δ φ)‖ :=
    (restrictD Ω (Δ φ)).norm_coe_le_norm ⟨x, xi⟩
  rw [Real.norm_eq_abs] at hn
  linarith [(abs_le.mp hn).1]

/-- Descend B to the image of A by the estimate, then extend by Hahn–Banach. -/
private lemma factorD {X Y : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →ₗ[ℝ] Y)
    (B : X →ₗ[ℝ] ℝ) (C : ℝ) (h : ∀ x, ‖B x‖ ≤ C * ‖A x‖) :
    ∃ U : Y →L[ℝ] ℝ, ∀ x, U (A x) = B x := by
  obtain ⟨s, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have he (y : A.range) : A (s y) = y.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  let L := (B.comp s).mkContinuous C (fun y => by
    change ‖B (s y)‖ ≤ C * ‖y.val‖
    simpa only [he] using h (s y))
  obtain ⟨U, hu, _⟩ := exists_extension_norm_eq A.range L
  refine ⟨U, fun x => ?_⟩
  refine (hu (A.rangeRestrict x)).trans ?_
  change B (s (A.rangeRestrict x)) = B x
  have ht := h (s (A.rangeRestrict x) - x)
  rw [map_sub, map_sub, he, show (A.rangeRestrict x).val = A x from rfl, sub_self, norm_zero, mul_zero] at ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ht)

private lemma densityD {Ω : Set (SpaceD n)} (hb : Bornology.IsBounded Ω) (G : 𝓢(SpaceD n, ℝ)) :
    ∃ U : (Ω →ᵇ ℝ) →L[ℝ] ℝ, ∀ φ : 𝓢(SpaceD n, ℝ), U (restrictD Ω φ) = ∫ x in Ω, G x * φ x := by
  have hi (φ : 𝓢(SpaceD n, ℝ)) : IntegrableOn (fun x => G x * φ x) Ω volume :=
    ((G.continuous.mul φ.continuous).continuousOn.integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure
  let B : 𝓢(SpaceD n, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∫ x in Ω, G x * φ x
      map_add' := fun φ ψ => by
        simp only [add_apply, mul_add]
        exact integral_add (hi φ) (hi ψ)
      map_smul' := fun c φ => by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm (G _) c, integral_const_mul] }
  apply factorD (restrictD Ω).toLinearMap B (‖restrictD Ω G‖ * volume.real Ω)
  intro φ
  change ‖∫ x in Ω, G x * φ x‖ ≤ _ * ‖restrictD Ω φ‖
  rw [mul_right_comm]
  apply norm_setIntegral_le_of_norm_le_const hb.measure_lt_top
  intro x hx
  rw [norm_mul]
  exact mul_le_mul ((restrictD Ω G).norm_coe_le_norm ⟨x,hx⟩)
    ((restrictD Ω φ).norm_coe_le_norm ⟨x,hx⟩) (norm_nonneg _) (norm_nonneg _)
open MeasureTheory
open scoped SchwartzMap Laplacian Topology

lemma MO106557.interior {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n+1)))) (ho : IsOpen Ω)
    (G φ : 𝓢(EuclideanSpace ℝ (Fin (n+1)), ℝ)) (hs : tsupport φ ⊆ Ω) :
    (∀ x ∈ frontier Ω, φ x = 0 ∧ Δ φ x = 0) ∧
    (∫ x in Ω, G x * Δ φ x) = ∫ x in Ω, Δ G x * φ x := by
  have hz : ∀ x ∉ Ω, φ x = 0 ∧ Δ φ x = 0 := by
    intro x hx
    have h : x ∉ tsupport φ := fun ht => hx (hs ht)
    have he : (φ : EuclideanSpace ℝ (Fin (n+1)) → ℝ) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp h
    refine ⟨he.eq_of_nhds, ?_⟩
    rw [SchwartzMap.laplacian_apply, (InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,
      InnerProductSpace.laplacian_const]; rfl
  constructor
  · intro x hx
    rw [frontier, ho.interior_eq] at hx
    exact hz x hx.2
  · calc
      _ = ∫ x, G x * Δ φ x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        exact (congrArg (G x * ·) (hz x hx).2).trans (mul_zero _)
      _ = ∫ x, Δ G x * φ x := SchwartzMap.integral_mul_laplacian_right_eq_left G φ
      _ = _ := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        exact (congrArg (Δ G x * ·) (hz x hx).1).trans (mul_zero _)


private def zeroTraceD (Ω : Set (SpaceD n)) : Submodule ℝ 𝓢(SpaceD n, ℝ) where
  carrier := {φ | ∀ x ∈ frontier Ω, φ x = 0}
  zero_mem' := by intro x _; rfl
  add_mem' := by
    intro φ ψ hφ hψ x hx
    simp [hφ x hx, hψ x hx]
  smul_mem' := by
    intro c φ hφ x hx
    simp [hφ x hx]

/-- Solve the zero Dirichlet problem by transposing the restricted Laplacian. -/
private lemma homogeneousD {Ω : Set (SpaceD n)} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (F : (Ω →ᵇ ℝ) →L[ℝ] ℝ) :
    ∃ V : (Ω →ᵇ ℝ) →L[ℝ] ℝ, ∀ φ : 𝓢(SpaceD n, ℝ), (∀ x ∈ frontier Ω, φ x = 0) →
      V (restrictD Ω (Δ φ)) = F (restrictD Ω φ) := by
  obtain ⟨R, hr⟩ := isBounded_iff_forall_norm_le.mp hb.closure
  let A := ((restrictD Ω).comp (LineDeriv.laplacianCLM ℝ (SpaceD n) 𝓢(SpaceD n, ℝ))).toLinearMap.comp
    (zeroTraceD Ω).subtype
  let B := (F.comp (restrictD Ω)).toLinearMap.comp (zeroTraceD Ω).subtype
  have bound (φ : zeroTraceD Ω) : ‖B φ‖ ≤ (‖F‖ * (R^2 + 1)) * ‖A φ‖ := by
    change ‖F (restrictD Ω φ.val)‖ ≤ _ * ‖restrictD Ω (Δ φ.val)‖
    rw [mul_assoc]
    refine (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro z
    change ‖φ.val z.val‖ ≤ _
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, upperD ho hb hr φ.val φ.property z.val z.property⟩
    have hh := upperD ho hb hr (-φ.val) ((zeroTraceD Ω).neg_mem φ.property) z.val z.property
    rw [show Δ (-φ.val) = -(Δ φ.val) from
      map_neg (LineDeriv.laplacianCLM ℝ (SpaceD n) 𝓢(SpaceD n, ℝ)) φ.val, map_neg, norm_neg,
      neg_apply] at hh
    exact neg_le.mp hh
  obtain ⟨V, hv⟩ := factorD A B _ bound
  exact ⟨V, fun φ hφ => hv ⟨φ, hφ⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_106557.main := by
  intro n Ω ho hb f G
  obtain ⟨P, hp⟩ := densityD hb G
  obtain ⟨Q, hq⟩ := densityD hb (Δ G)
  obtain ⟨V, hv⟩ := homogeneousD ho hb (f - Q)
  let u := (V + P).comp (restrictD Ω)
  have hu (φ : 𝓢(SpaceD n, ℝ)) (hz : ∀ x ∈ frontier Ω, φ x = 0 ∧ Δ φ x = 0) :
      u (Δ φ) = f (restrictD Ω φ) + (∫ x in Ω, G x * Δ φ x) -
          (∫ x in Ω, Δ G x * φ x) := by
    change V (restrictD Ω (Δ φ)) + P (restrictD Ω (Δ φ)) = _
    rw [hv φ (fun x hx => (hz x hx).1), sub_apply, hp, hq]
    ring
  refine ⟨u, ⟨V + P, rfl⟩, ?_, hu⟩
  intro φ hs
  obtain ⟨hz, he⟩ := MO106557.interior Ω ho G φ hs
  rw [hu φ hz, he, add_sub_cancel_right]
