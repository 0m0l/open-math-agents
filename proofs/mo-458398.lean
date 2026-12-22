import OMAStatements.S_mo_458398

open Set Filter Metric Topology
open scoped ContDiff InnerProductSpace BigOperators

namespace OMA.S_mo_458398

private noncomputable def slope (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  1 + ∑' n : ℕ, a n * Real.smoothTransition (t + 1 - n)

private theorem slope_fin (a : ℕ → ℝ) {t : ℝ} (N : ℕ) (hN : t + 1 ≤ N) :
    slope a t = 1 + ∑ n ∈ Finset.range N, a n * Real.smoothTransition (t + 1 - n) := by
  unfold slope
  congr 1
  apply tsum_eq_sum
  intro n hn
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_lt (by simpa using hn)
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hN.trans hcast)), mul_zero]

private theorem slope_smooth (a : ℕ → ℝ) : ContDiff ℝ ∞ (slope a) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  obtain ⟨N, hN⟩ := exists_nat_gt (t + 1)
  have hterm (n : ℕ) : ContDiff ℝ ∞
      (fun s : ℝ => a n * Real.smoothTransition (s + 1 - n)) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).sub contDiff_const))
  have hfin : ContDiff ℝ ∞
      (fun s : ℝ => 1 + ∑ n ∈ Finset.range N, a n * Real.smoothTransition (s + 1 - n)) := by
    refine contDiff_const.add ?_
    exact ContDiff.sum (fun n _ => hterm n)
  refine hfin.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds (show t < (N : ℝ) - 1 by linarith)] with s hs
  exact slope_fin a N (by linarith [mem_Iio.mp hs])

private theorem slope_mono (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    Monotone (slope a) := by
  intro s t hst
  obtain ⟨N, hN⟩ := exists_nat_gt (t + 1)
  rw [slope_fin a N (by linarith), slope_fin a N hN.le]
  refine add_le_add_right (Finset.sum_le_sum fun n _ => ?_) 1
  exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) (ha n)

private theorem slope_one (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (t : ℝ) :
    1 ≤ slope a t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t + 1)
  rw [slope_fin a N hN.le]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun n _ =>
    mul_nonneg (ha n) (Real.smoothTransition.nonneg _))

private theorem le_slope (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) {t : ℝ} (n : ℕ)
    (hnt : (n : ℝ) ≤ t) : a n ≤ slope a t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t + 1)
  have hn : n ∈ Finset.range N := Finset.mem_range.mpr (by
    exact_mod_cast (show (n : ℝ) < N by linarith))
  have hh := Finset.single_le_sum
    (f := fun i : ℕ => a i * Real.smoothTransition (t + 1 - i))
    (fun i _ => mul_nonneg (ha i) (Real.smoothTransition.nonneg _)) hn
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one] at hh
  rw [slope_fin a N hN.le]
  linarith

/-- The derivative of a holomorphic germ along a real ray. -/
private theorem ray_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {γ : ℂ → E} {t : ℝ} (a : ℂ) (hγ : DifferentiableAt ℂ γ ((t : ℂ) * a)) :
    HasDerivAt (fun s : ℝ => γ ((s : ℂ) * a)) (a • deriv γ ((t : ℂ) * a)) t := by
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  simpa [Function.comp_def] using hγ.hasDerivAt.scomp t (hc.mul_const a)

/-- The radial Hessian formula along a holomorphic germ, before summing the two rays. -/
private theorem ray_second {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (h g : ℝ → ℝ) (hd : ∀ t, HasDerivAt h (g t) t)
    (hg : Differentiable ℝ g) {γ : ℂ → E} (hγ : AnalyticAt ℂ γ 0) (a : ℂ) :
    letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
    deriv (deriv (fun t : ℝ => h (‖γ ((t : ℂ) * a)‖ ^ 2))) 0 =
      deriv g (‖γ 0‖ ^ 2) * (2 * ⟪γ 0, a • deriv γ 0⟫_ℝ) ^ 2 +
        g (‖γ 0‖ ^ 2) *
          (2 * (⟪γ 0, (a * a) • deriv (deriv γ) 0⟫_ℝ + ‖a • deriv γ 0‖ ^ 2)) := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let c : ℝ → E := fun t => γ ((t : ℂ) * a)
  let d : ℝ → E := fun t => a • deriv γ ((t : ℂ) * a)
  let b : E := (a * a) • deriv (deriv γ) 0
  have hc : HasDerivAt c (d 0) 0 := ray_deriv a (by simpa using hγ.differentiableAt)
  have hd' : HasDerivAt d b 0 := by
    have hr : HasDerivAt (fun s : ℝ => deriv γ ((s : ℂ) * a))
        (a • deriv (deriv γ) ((0 : ℂ) * a)) 0 :=
      ray_deriv a (by simpa using hγ.deriv.differentiableAt)
    change HasDerivAt (a • fun s : ℝ => deriv γ ((s : ℂ) * a)) b 0
    simpa [b, smul_smul] using hr.const_smul a
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, AnalyticAt ℂ γ ((t : ℂ) * a) := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ) * a) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ => (t : ℂ) * a) :=
        Complex.continuous_ofReal.mul continuous_const
      simpa only [Complex.ofReal_zero, zero_mul] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto
    exact ht.eventually hγ.eventually_analyticAt
  have hfirst : deriv (fun t : ℝ => h (‖c t‖ ^ 2)) =ᶠ[𝓝 0]
      (fun t => g (‖c t‖ ^ 2) * (2 * ⟪c t, d t⟫_ℝ)) := by
    filter_upwards [hnear] with t ht
    have hc' : HasDerivAt c (d t) t := ray_deriv a ht.differentiableAt
    exact ((hd _).comp t hc'.norm_sq).deriv
  have hg' := (hg (‖c 0‖ ^ 2)).hasDerivAt.comp 0 hc.norm_sq
  have hi := ((hc.inner ℝ hd').const_mul 2)
  have hp := (hg'.mul hi).congr_of_eventuallyEq hfirst
  change deriv (deriv (fun t : ℝ => h (‖c t‖ ^ 2))) 0 = _
  rw [hp.deriv]
  simp [c, d, b, pow_two, mul_assoc]

private theorem disk_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (h g : ℝ → ℝ) (hd : ∀ t, HasDerivAt h (g t) t)
    (hg : Differentiable ℝ g) (hm : Monotone g)
    {γ : ℂ → E} (hγ : AnalyticAt ℂ γ 0) :
    g (‖γ 0‖ ^ 2) * ‖deriv γ 0‖ ^ 2 ≤ diskLevi (fun z => h (‖z‖ ^ 2)) γ := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  unfold diskLevi
  have hreal := ray_second h g hd hg hγ 1
  have himag := ray_second h g hd hg hγ Complex.I
  simp only [mul_one, one_smul] at hreal
  simp only [Complex.I_mul_I, neg_smul, one_smul, inner_neg_right, norm_smul,
    Complex.norm_I, one_mul] at himag
  rw [hreal, himag]
  have hnon : 0 ≤ deriv g (‖γ 0‖ ^ 2) := hm.deriv_nonneg
  nlinarith only [mul_nonneg hnon (sq_nonneg (2 * ⟪γ 0, deriv γ 0⟫_ℝ)),
    mul_nonneg hnon (sq_nonneg (2 * ⟪γ 0, Complex.I • deriv γ 0⟫_ℝ))]

private theorem diskTangents_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} (v : diskTangents S) (r : ℝ) :
    (v.val.1, r • v.val.2) ∈ diskTangents S := by
  rcases v.property with ⟨γ, ha, hx, hs, hv⟩
  let m : ℂ → ℂ := fun z => z * (r : ℂ)
  have hm (z : ℂ) : HasDerivAt m (r : ℂ) z := hasDerivAt_mul_const _
  have h0 : m 0 = 0 := by simp [m]
  have hma : AnalyticAt ℂ m 0 := analyticAt_id.mul analyticAt_const
  have hderiv := ha.differentiableAt.hasDerivAt.scomp_of_eq 0 (hm 0) h0.symm
  refine ⟨γ ∘ m, ha.comp_of_eq hma h0, ?_, ?_, ?_⟩
  · simpa [Function.comp_def, h0] using hx
  · have hmt : Tendsto m (𝓝 0) (𝓝 0) := by
      simpa only [h0] using (hm 0).continuousAt.tendsto
    exact hmt.eventually hs
  · simpa [hv] using hderiv.deriv

private theorem solve
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [ProperSpace E]
    (S : Set E) (q : diskTangents S → ℝ) (hS : IsClosed S)
    (hT : IsClosed (diskTangents S)) (hq : Continuous q)
    (hhom : ∀ (v w : diskTangents S) (r : ℝ), w.val = (v.val.1, r • v.val.2) →
      q w = r ^ 2 * q v) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ a : ℝ, IsCompact {x : S | φ x.val ≤ a}) ∧
      (∀ (γ : ℂ → E) (hγ : AnalyticAt ℂ γ 0) (x : S) (hx : γ 0 = x.val)
        (hs : ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ S),
          q ⟨(x, deriv γ 0), γ, hγ, hx, hs, rfl⟩ ≤ diskLevi φ γ) := by
  let K (R : ℝ) : Set S := Subtype.val ⁻¹' closedBall (0 : E) R
  have hK (R : ℝ) : IsCompact (K R) :=
    hS.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
  have bound (n : ℕ) : ∃ A : ℝ, 1 ≤ A ∧
      ∀ v : diskTangents S, ‖v.val.1.val‖ ≤ (n : ℝ) + 1 → ‖v.val.2‖ = 1 → q v ≤ A := by
    let D : Set (diskTangents S) :=
      Subtype.val ⁻¹' (K ((n : ℝ) + 1) ×ˢ sphere (0 : E) 1)
    have hD : IsCompact D :=
      hT.isClosedEmbedding_subtypeVal.isCompact_preimage ((hK _).prod (isCompact_sphere _ _))
    obtain ⟨A, hA⟩ := hD.bddAbove_image hq.continuousOn
    refine ⟨max 1 A, le_max_left _ _, fun v hx hv => ?_⟩
    have hvD : v ∈ D := by simpa [D, K, dist_zero_right] using And.intro hx hv
    exact (hA ⟨v, hvD, rfl⟩).trans (le_max_right _ _)
  choose a ha hqa using bound
  have ha0 (n : ℕ) : 0 ≤ a n := zero_le_one.trans (ha n)
  let g := slope a
  have hg : ContDiff ℝ ∞ g := slope_smooth a
  have hgm : Monotone g := slope_mono a ha0
  have hgo (t : ℝ) : 1 ≤ g t := slope_one a ha0 t
  let h : ℝ → ℝ := fun t => ∫ s in 0..t, g s
  have hd (t : ℝ) : HasDerivAt h (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have hds : deriv h = g := funext fun t => (hd t).deriv
  have hh : ContDiff ℝ ∞ h :=
    contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, hds ▸ hg⟩
  let φ : E → ℝ := fun z => h (‖z‖ ^ 2)
  have hφ : ContDiff ℝ ∞ φ := hh.comp (contDiff_norm_sq ℂ)
  have hgrowth {t : ℝ} (ht : 0 ≤ t) : t ≤ h t := by
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht
      ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).intervalIntegrable 0 t)
      (hg.continuous.intervalIntegrable 0 t) (fun s _ => hgo s)
    simpa [h] using this
  refine ⟨φ, hφ, ?_, ?_⟩
  · intro A
    apply (hK (max 0 A + 1)).of_isClosed_subset
    · exact isClosed_le (hφ.continuous.comp continuous_subtype_val) continuous_const
    · intro x hx
      change φ x.val ≤ A at hx
      change dist x.val 0 ≤ max 0 A + 1
      rw [dist_zero_right]
      have hs : ‖x.val‖ ^ 2 ≤ max 0 A := (hgrowth (sq_nonneg _)).trans (hx.trans (le_max_right _ _))
      nlinarith [sq_nonneg (‖x.val‖ - 1), le_max_left (0 : ℝ) A]
  · intro γ hγ x hx hγS
    let v : diskTangents S := ⟨(x, deriv γ 0), γ, hγ, hx, hγS, rfl⟩
    change q v ≤ diskLevi φ γ
    refine le_trans ?_ (disk_lower h g hd (hg.differentiable (by simp)) hgm hγ)
    rw [hx]
    change q v ≤ g (‖x.val‖ ^ 2) * ‖v.val.2‖ ^ 2
    by_cases hv : v.val.2 = 0
    · have hv0 : v.val = (v.val.1, (0 : ℝ) • v.val.2) :=
        Prod.ext rfl (by simpa only [zero_smul] using hv)
      simpa [hv] using (hhom v v 0 hv0).le
    · let t := ‖x.val‖ ^ 2
      let n := ⌊t⌋₊
      have hnt : (n : ℝ) ≤ t := Nat.floor_le (sq_nonneg _)
      have htn : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
      have hx' : ‖x.val‖ ≤ (n : ℝ) + 1 := by
        change ‖x.val‖ ^ 2 < (n : ℝ) + 1 at htn
        nlinarith [sq_nonneg (‖x.val‖ - 1), Nat.cast_nonneg (α := ℝ) n]
      let w : diskTangents S :=
        ⟨(v.val.1, ‖v.val.2‖⁻¹ • v.val.2), diskTangents_smul v _⟩
      have hnv : 0 < ‖v.val.2‖ := norm_pos_iff.mpr hv
      have hw : ‖w.val.2‖ = 1 := by
        change ‖‖v.val.2‖⁻¹ • v.val.2‖ = 1
        simp [norm_smul, hnv.ne']
      have hvw : v.val = (w.val.1, ‖v.val.2‖ • w.val.2) := by
        change v.val = (v.val.1, ‖v.val.2‖ • (‖v.val.2‖⁻¹ • v.val.2))
        simp [smul_smul, hnv.ne']
      have hqg : q w ≤ g t := (hqa n w hx' hw).trans (le_slope a ha0 n hnt)
      rw [hhom w v _ hvw, mul_comm (g _)]
      exact mul_le_mul_of_nonneg_left hqg (sq_nonneg _)

end OMA.S_mo_458398

theorem OMA.solution : type_of% @OMA.S_mo_458398.main :=
  @OMA.S_mo_458398.solve
