import OMAStatements.S_mo_476915

open Filter MeasureTheory Set
open scoped Topology ContDiff BigOperators ENNReal
open OMA.S_mo_476915

namespace Heat476915

abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def pd {n : ℕ} (i : Fin n) (f : X n → ℝ) (x : X n) :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

lemma smooth_pd {n : ℕ} (i : Fin n) {f : X n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pd i f) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma compact_pd {n : ℕ} (i : Fin n) {f : X n → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (pd i f) := by
  exact hf.fderiv_apply ℝ _

lemma int_mul {n : ℕ} {f g : X n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hgc : HasCompactSupport g) : Integrable (fun x => f x * g x) := by
  exact (hf.mul hg).integrable_of_hasCompactSupport hgc.mul_left

lemma ibp_pd {n : ℕ} (i : Fin n) {f g : X n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∫ x, f x * pd i g x = -(∫ x, pd i f x * g x) := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (int_mul (smooth_pd i hf).continuous hg.continuous hc)
    (int_mul hf.continuous (smooth_pd i hg).continuous (compact_pd i hc))
    (int_mul hf.continuous hg.continuous hc)
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)

lemma ibp_lap {n : ℕ} {f g : X n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∫ x, f x * laplacian g x = ∫ x, laplacian f x * g x := by
  change (∫ x, f x * ∑ i, pd i (pd i g) x) = ∫ x, (∑ i, pd i (pd i f) x) * g x
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [ibp_pd i hf (smooth_pd i hg) (compact_pd i hc),
      ibp_pd i (smooth_pd i hf) hg hc, neg_neg]
  · intro i _
    exact int_mul (smooth_pd i (smooth_pd i hf)).continuous hg.continuous hc
  · intro i _
    exact int_mul hf.continuous (smooth_pd i (smooth_pd i hg)).continuous
      (compact_pd i (compact_pd i hc))

lemma pd_mul {n : ℕ} (i : Fin n) {f g : X n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : X n) :
    pd i (f * g) x = f x * pd i g x + pd i f x * g x := by
  simp [pd, fderiv_mul (hf x) (hg x), mul_comm]

lemma pd_add {n : ℕ} (i : Fin n) {f g : X n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : X n) :
    pd i (f + g) x = pd i f x + pd i g x := by
  simp [pd, fderiv_add (hf x) (hg x)]

lemma lap_mul {n : ℕ} {f g : X n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : X n) :
    laplacian (f * g) x = f x * laplacian g x +
      (∑ i, 2 * pd i f x * pd i g x) + laplacian f x * g x := by
  have hd {h : X n → ℝ} (hh : ContDiff ℝ ∞ h) := hh.differentiable (by simp)
  have he (i : Fin n) : pd i (f * g) = f * pd i g + pd i f * g :=
    funext (pd_mul i (hd hf) (hd hg))
  change (∑ i, pd i (pd i (f * g)) x) = f x * (∑ i, pd i (pd i g) x) +
    (∑ i, 2 * pd i f x * pd i g x) + (∑ i, pd i (pd i f) x) * g x
  simp only [he]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pd_add i ((hd hf).mul (hd (smooth_pd i hg))) ((hd (smooth_pd i hf)).mul (hd hg)),
    pd_mul i (hd hf) (hd (smooth_pd i hg)), pd_mul i (hd (smooth_pd i hf)) (hd hg)]
  ring

lemma smooth_slice {n : ℕ} {T : ℝ} {u : ℝ → X n → ℝ} {s : ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × X n => u p.1 p.2)
      (Ioo 0 T ×ˢ univ)) (hs : s ∈ Ioo 0 T) :
    ContDiff ℝ ∞ (u s) := by
  rw [← contDiffOn_univ]
  exact hu.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
    (fun x _ => ⟨hs, mem_univ x⟩)

lemma boundary_of_linear_bound {n : ℕ} {u : ℝ → X n → ℝ} (x₀ : X n)
    {r C : ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Ioo 0 r, ∀ x ∈ Metric.ball x₀ 1, |u t x| ≤ C * t) :
    Tendsto (fun p : ℝ × X n => u p.1 p.2)
      (𝓝[Set.Ioi 0 ×ˢ Set.univ] (0, x₀)) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (min r 1) (ε / (|C| + 1)), by positivity, ?_⟩
  intro p hp hdist
  rw [Prod.dist_eq] at hdist
  have hd := max_lt_iff.mp hdist
  have h₁ : |p.1| < min (min r 1) (ε / (|C| + 1)) := by
    simpa [Real.dist_eq] using hd.1
  have h₂ := hd.2
  have ht : 0 < p.1 := hp.1
  rw [abs_of_pos ht] at h₁
  rw [Real.dist_eq, sub_zero]
  calc
    |u p.1 p.2| ≤ C * p.1 :=
      h _ ⟨ht, h₁.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩ _
        (h₂.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    _ ≤ (|C| + 1) * p.1 := by gcongr; linarith [le_abs_self C]
    _ < ε := by
      have hh := h₁.trans_le (min_le_right (min r 1) (ε / (|C| + 1)))
      have hp : 0 < |C| + 1 := by positivity
      have := (lt_div_iff₀ hp).mp hh
      simpa [mul_comm] using this

lemma compact_integral_hasDeriv {n : ℕ} {a b s : ℝ} {K : Set (X n)}
    (hK : IsCompact K) (hs : s ∈ Ioo a b)
    {F F' : ℝ → X n → ℝ}
    (hF : ∀ t ∈ Ioo a b, Continuous (F t))
    (hF' : ContinuousOn (fun p : ℝ × X n => F' p.1 p.2) (Ioo a b ×ˢ univ))
    (h0 : ∀ t ∈ Ioo a b, ∀ x ∉ K, F t x = 0)
    (h0' : ∀ t ∈ Ioo a b, ∀ x ∉ K, F' t x = 0)
    (hD : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => F r x) (F' t x) t) :
    HasDerivAt (fun t => ∫ x, F t x) (∫ x, F' s x) s := by
  obtain ⟨l, hl, hr⟩ : ∃ l, a < l ∧ l < s := exists_between hs.1
  obtain ⟨r, hr', hb⟩ : ∃ r, s < r ∧ r < b := exists_between hs.2
  have hsub : Icc l r ⊆ Ioo a b :=
    fun _ hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hb⟩
  have hn : Icc l r ∈ 𝓝 s := mem_of_superset (Ioo_mem_nhds hr hr') Ioo_subset_Icc_self
  have hsub' : Icc l r ×ˢ K ⊆ Ioo a b ×ˢ (univ : Set (X n)) :=
    prod_mono hsub (subset_univ _)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).bddAbove_image (hF'.norm.mono hsub')
  have hsm : Continuous (F' s) := by
    rw [← continuousOn_univ]
    exact hF'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨hs, mem_univ x⟩)
  have hc : HasCompactSupport (F s) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by
      by_contra h
      exact hx (h0 s hs x h)) hK.isClosed)
  have hbnd : Integrable (K.indicator fun _ => M) :=
    (integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_const hK.measure_lt_top.ne)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn
    (Filter.mem_of_superset hn fun t ht => (hF t (hsub ht)).aestronglyMeasurable)
    ((hF s hs).integrable_of_hasCompactSupport hc) hsm.aestronglyMeasurable
    (ae_of_all _ fun x t ht => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact hM ⟨(t, x), ⟨ht, hx⟩, rfl⟩
      · simp [indicator_of_notMem hx, h0' t (hsub ht) x hx])
    hbnd (ae_of_all _ fun x t ht => hD t (hsub ht) x)).2


-- Absolutely summable combinations give a Banach space on which to test the pairings.
abbrev Coeff := ↥(lp (fun _ : ℕ => ℝ) 1)

lemma series_uniform {n : ℕ} {u : ℕ → X n → ℝ} (hu : ∀ j, Continuous (u j))
    (hweak : ∀ φ : X n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun j => ∫ y, u j y * φ y) atTop (𝓝 0))
    {K : Set (X n)} (hK : IsCompact K) {φ : ℕ → X n → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hφK : ∀ i y, y ∉ K → φ i y = 0)
    (hC : ∀ k : ℕ, ∃ C : ℝ, ∀ i y, ‖iteratedFDeriv ℝ k (φ i) y‖ ≤ C) :
    ∃ C : ℝ, ∀ i, ‖∫ y, u i y * φ i y‖ ≤ C := by
  choose C hC using hC
  let f (a : Coeff) (y : X n) := ∑' i : ℕ, a i * φ i y
  have ha (a : Coeff) : Summable (fun i => ‖a i‖) := by
    simpa using Memℓp.summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
      (lp.memℓp (p := 1) a)
  have han (a : Coeff) : ‖a‖ = ∑' i : ℕ, ‖a i‖ := by
    simpa using lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) a
  have hb₀ (i : ℕ) (y : X n) : ‖φ i y‖ ≤ C 0 := by
    simpa using hC 0 i y
  have hb (a : Coeff) (i : ℕ) (y : X n) : ‖a i * φ i y‖ ≤ ‖a i‖ * C 0 := by
    rw [norm_mul]
    gcongr
    exact hb₀ i y
  have hsum (a : Coeff) (y : X n) : Summable (fun i => ‖a i * φ i y‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hb a i y)
      (Summable.mul_right (C 0) (ha a))
  have hnorm (a : Coeff) (y : X n) : ‖f a y‖ ≤ ‖a‖ * C 0 := by
    calc
      _ ≤ ∑' i : ℕ, ‖a i * φ i y‖ := norm_tsum_le_tsum_norm (hsum a y)
      _ ≤ ∑' i : ℕ, ‖a i‖ * C 0 :=
        (hsum a y).tsum_le_tsum (fun i => hb a i y) (Summable.mul_right _ (ha a))
      _ = _ := by rw [tsum_mul_right, han]
  have hf (a : Coeff) : ContDiff ℝ ∞ (f a) := by
    apply contDiff_tsum (v := fun k i => ‖a i‖ * C k)
    · exact fun i => contDiff_const.mul (hφ i)
    · exact fun k _ => Summable.mul_right _ (ha a)
    · intro k i y _
      change ‖iteratedFDeriv ℝ k (a i • φ i) y‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply ((hφ i).contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤)))]
      exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hC k i y) (norm_nonneg _))
  have hfK (a : Coeff) (y : X n) (hy : y ∉ K) : f a y = 0 := by
    simp [f, hφK _ _ hy]
  have hfc (a : Coeff) : HasCompactSupport (f a) :=
    hK.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun y hy => by_contra fun h => hy (hfK a y h)) hK.isClosed)
  have hi (j : ℕ) (a : Coeff) : Integrable (fun y => u j y * f a y) :=
    ((hu j).mul (hf a).continuous).integrable_of_hasCompactSupport (hfc a).mul_left
  let L (j : ℕ) : Coeff →ₗ[ℝ] ℝ :=
    { toFun := fun a => ∫ y, u j y * f a y
      map_add' := by
        intro a b
        have h (y : X n) : f (a + b) y = f a y + f b y := by
          change (∑' i, (a + b : Coeff) i * φ i y) = _
          simp only [lp.coeFn_add, Pi.add_apply, add_mul, f]
          exact ((hsum a y).of_norm).tsum_add ((hsum b y).of_norm)
        simp only [h, mul_add]
        exact integral_add (hi j a) (hi j b)
      map_smul' := by
        intro c a
        have h (y : X n) : f (c • a) y = c * f a y := by
          change (∑' i, (c • a : Coeff) i * φ i y) = _
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, f]
          exact tsum_mul_left
        simp only [h, smul_eq_mul, RingHom.id_apply, mul_left_comm (u j _) c]
        exact integral_const_mul c _ }
  let U (j : ℕ) := K.indicator (fun y => ‖u j y‖)
  have hU (j : ℕ) : Integrable (U j) :=
    (ContinuousOn.integrableOn_compact hK (hu j).norm.continuousOn).integrable_indicator hK.measurableSet
  have hL (j : ℕ) (a : Coeff) : ‖L j a‖ ≤ (C 0 * ∫ y, U j y) * ‖a‖ := by
    change ‖∫ y, u j y * f a y‖ ≤ _
    calc
      _ ≤ ∫ y, (‖a‖ * C 0) * U j y := by
        apply norm_integral_le_of_norm_le ((hU j).const_mul _)
        filter_upwards with y
        by_cases hy : y ∈ K
        · rw [norm_mul, show U j y = ‖u j y‖ from indicator_of_mem hy _,
            mul_comm (‖a‖ * C 0)]
          exact mul_le_mul_of_nonneg_left (hnorm a y) (norm_nonneg _)
        · simp [hfK a y hy, U, hy]
      _ = _ := by rw [integral_const_mul]; ring
  let Lc (j : ℕ) := (L j).mkContinuous _ (hL j)
  have hpt (a : Coeff) : ∃ D, ∀ j, ‖Lc j a‖ ≤ D := by
    have H := hweak _ (hf a) (hfc a)
    obtain ⟨D, hD⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
      (Metric.isBounded_range_of_tendsto _ H)
    refine ⟨D, fun j => ?_⟩
    have he := hD (mem_range_self j)
    change dist (Lc j a) 0 ≤ D at he
    simpa only [dist_zero_right] using he
  obtain ⟨D, hD⟩ := banach_steinhaus (g := Lc) hpt
  refine ⟨D, fun i => ?_⟩
  let a : Coeff := lp.single 1 i (1 : ℝ)
  have hai : ‖a‖ = 1 := by
    rw [show a = lp.single 1 i (1 : ℝ) from rfl, lp.norm_single zero_lt_one, norm_one]
  have hfa (y : X n) : f a y = φ i y := by
    change (∑' k, a k * φ k y) = φ i y
    rw [tsum_eq_single i]
    · simp [a, lp.single_apply]
    · intro b hb
      simp [a, lp.single_apply, Ne.symm hb]
  have hh : ‖Lc i a‖ ≤ D := by
    simpa [hai] using (Lc i).le_of_opNorm_le (hD i) a
  change ‖∫ y, u i y * f a y‖ ≤ D at hh
  simpa only [hfa] using hh

lemma weak_uniform {n : ℕ} {u : ℝ → X n → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ∀ s ∈ Ioo 0 T, Continuous (u s))
    (hweak : ∀ φ : X n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun s => ∫ y, u s y * φ y) (𝓝[>] 0) (𝓝 0))
    {K : Set (X n)} (hK : IsCompact K) {ι : Type*} (φ : ι → X n → ℝ)
    (hs : ∀ a, ContDiff ℝ ∞ (φ a))
    (hKφ : ∀ a y, y ∉ K → φ a y = 0)
    (hC : ∀ k : ℕ, ∃ C : ℝ, ∀ a y, ‖iteratedFDeriv ℝ k (φ a) y‖ ≤ C) :
    ∃ δ > 0, ∃ M : ℝ, ∀ s ∈ Ioo 0 δ, ∀ a, ‖∫ y, u s y * φ a y‖ ≤ M := by
  by_contra! H
  let d (j : ℕ) := min T (1 / ((j : ℝ) + 1))
  have hd (j : ℕ) : 0 < d j := by dsimp [d]; positivity
  choose s hs₀ a ha using fun j : ℕ => H (d j) (hd j) (j : ℝ)
  have st : ∀ j, s j ∈ Ioo 0 T :=
    fun j => ⟨(hs₀ j).1, (hs₀ j).2.trans_le (min_le_left _ _)⟩
  have ht : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun j => (hs₀ j).1⟩
    exact squeeze_zero (fun j => (hs₀ j).1.le)
      (fun j => (hs₀ j).2.le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨M, hM⟩ := series_uniform (u := u ∘ s) (φ := φ ∘ a)
    (fun j => hu _ (st j)) (fun f hf hc => (hweak f hf hc).comp ht) hK
    (fun j => hs (a j)) (fun j => hKφ (a j))
    (fun k => by obtain ⟨C, hC⟩ := hC k; exact ⟨C, fun j => hC (a j)⟩)
  obtain ⟨j, hj⟩ := exists_nat_gt M
  exact (not_lt_of_ge (hM j)) (hj.trans (ha j))


noncomputable def kernel {n : ℕ} (r : ℝ) (z : X n) :=
  (r ^ n)⁻¹ * Real.exp (-‖z‖ ^ 2 / (4 * r ^ 2))

lemma kernel_smoothAt {n : ℕ} (p : ℝ × X n) (hr : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × X n => kernel q.1 q.2) p := by
  have ha : (p.1 ^ n : ℝ) ≠ 0 := pow_ne_zero _ hr
  have hb : (4 * p.1 ^ 2 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hr)
  have hfst : ContDiffAt ℝ ∞ (fun q : ℝ × X n => q.1) p := contDiffAt_fst
  have hsnd : ContDiffAt ℝ ∞ (fun q : ℝ × X n => q.2) p := contDiffAt_snd
  exact ((hfst.pow n).inv ha).mul
    (Real.contDiff_exp.contDiffAt.comp p
      ((hsnd.norm_sq ℝ).neg.div (contDiffAt_const.mul (hfst.pow 2)) hb))

lemma kernel_spatial {n : ℕ} (r : ℝ) {x : X n} :
    ContDiff ℝ ∞ (fun y : X n => kernel r (y - x)) := by
  have hc : ContDiff ℝ ∞ (fun y : X n => ‖y - x‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact (contDiff_const : ContDiff ℝ ∞ (fun _ : X n => (r ^ n)⁻¹)).mul
    (Real.contDiff_exp.comp (hc.neg.div_const _))

lemma pd_kernel {n : ℕ} (r : ℝ) (i : Fin n) (x y : X n) :
    pd i (fun z => kernel r (z - x)) y =
      (-((y - x).ofLp i) / (2 * r ^ 2)) * kernel r (y - x) := by
  have hd := ((hasFDerivAt_id y).sub_const x).norm_sq
  have he := (((hd.neg).const_mul ((4 * r ^ 2)⁻¹)).exp).const_mul ((r ^ n)⁻¹)
  unfold pd
  have hh : (fun z => kernel r (z - x)) =
      (fun z : X n => (r ^ n)⁻¹ * Real.exp ((4 * r ^ 2)⁻¹ * -‖id z - x‖ ^ 2)) := by
    funext z
    simp [kernel, div_eq_mul_inv, mul_comm]
  have hder := he.fderiv
  change fderiv ℝ (fun z : X n => (r ^ n)⁻¹ * Real.exp ((4 * r ^ 2)⁻¹ * -‖id z - x‖ ^ 2)) y = _ at hder
  rw [hh, hder]
  simp [EuclideanSpace.inner_single_right, kernel, div_eq_mul_inv, mul_comm, mul_left_comm]
  ring

lemma pd_coord {n : ℕ} (i : Fin n) (x y : X n) (c : ℝ) :
    pd i (fun z => c * (z - x).ofLp i) y = c := by
  have h := (((EuclideanSpace.proj i : X n →L[ℝ] ℝ).hasFDerivAt.comp y
    ((hasFDerivAt_id y).sub_const x)).const_mul c)
  change fderiv ℝ (fun z => c * (EuclideanSpace.proj i) (id z - x)) y _ = c
  have hder := h.fderiv
  change fderiv ℝ (fun z : X n => c * (EuclideanSpace.proj i) (id z - x)) y = _ at hder
  rw [hder]
  simp [EuclideanSpace.proj]

lemma lap_kernel {n : ℕ} {r : ℝ} (hr : 0 < r) (x y : X n) :
    laplacian (fun z => kernel r (z - x)) y =
      (‖y - x‖ ^ 2 / (4 * r ^ 4) - (n : ℝ) / (2 * r ^ 2)) * kernel r (y - x) := by
  let G : X n → ℝ := fun z => kernel r (z - x)
  let c : ℝ := -(2 * r ^ 2)⁻¹
  have hG : Differentiable ℝ G := (kernel_spatial r).differentiable (by simp)
  have he (i : Fin n) : pd i G = (fun z => c * (z - x).ofLp i) * G := by
    funext z
    simp only [pd_kernel, G, c, Pi.mul_apply, div_eq_mul_inv]
    ring
  change (∑ i, pd i (pd i G) y) = _
  calc
    (∑ i, pd i (pd i G) y) =
        ∑ i, (c ^ 2 * ((y - x).ofLp i) ^ 2 + c) * G y := by
      apply Finset.sum_congr rfl
      intro i _
      have hcoord : Differentiable ℝ (fun z : X n => c * (z - x).ofLp i) :=
        (differentiable_const (c := c)).mul ((EuclideanSpace.proj i : X n →L[ℝ] ℝ).differentiable.comp
          (differentiable_id.sub_const x))
      rw [he i, pd_mul i hcoord hG, pd_coord, he i]
      simp only [Pi.mul_apply]
      ring
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      change _ * kernel r (y - x) = _
      congr 1
      dsimp [c]
      field_simp [hr.ne']
      <;> ring

lemma deriv_kernel_r {n : ℕ} {r : ℝ} (hr : 0 < r) (z : X n) :
    HasDerivAt (fun s => kernel s z)
      ((‖z‖ ^ 2 / (2 * r ^ 3) - (n : ℝ) / r) * kernel r z) r := by
  have hi := ((hasDerivAt_id r).pow n).inv (pow_ne_zero _ hr.ne')
  have he := ((hasDerivAt_const r (-‖z‖ ^ 2)).div
    (((hasDerivAt_id r).pow 2).const_mul 4) (show (4 : ℝ) * (id r) ^ 2 ≠ 0 by simpa using mul_ne_zero (show (4 : ℝ) ≠ 0 by norm_num) (pow_ne_zero 2 hr.ne'))).exp
  convert hi.mul he using 1 <;> try rfl
  · simp only [kernel, id_eq, mul_one, Pi.inv_apply, Pi.pow_apply, Pi.div_apply, zero_mul, zero_sub, Nat.reduceSub, Nat.cast_ofNat]
    rw [show (n : ℝ) * r ^ (n - 1) = (n : ℝ) * r ^ n / r by
      cases n with
      | zero => simp
      | succ k =>
        rw [pow_succ, Nat.add_sub_cancel]
        field_simp [hr.ne']]
    field_simp [hr.ne']
    <;> ring

lemma deriv_kernel_time {n : ℕ} {A s : ℝ} (hs : s < A) (x y : X n) :
    HasDerivAt (fun t => kernel (Real.sqrt (A - t)) (y - x))
      (-laplacian (fun z => kernel (Real.sqrt (A - s)) (z - x)) y) s := by
  have hg := ((hasDerivAt_const s A).sub (hasDerivAt_id s)).sqrt
    (sub_ne_zero.mpr hs.ne')
  have hr : 0 < Real.sqrt (A - s) := Real.sqrt_pos.2 (sub_pos.2 hs)
  rw [lap_kernel hr]
  convert (deriv_kernel_r hr (y - x)).comp s hg using 1 <;> try rfl
  · simp only [Pi.sub_apply, id_eq, zero_sub, Function.comp_apply]
    field_simp [hr.ne']
    <;> ring


lemma bounded_derivatives {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {S : Set P} {K : Set (X n)} {F : P × X n → ℝ}
    (hS : IsCompact S) (hK : IsCompact K) (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ a ∈ S, ∀ y ∉ K, F (a, y) = 0) :
    ∀ k : ℕ, ∃ C : ℝ, ∀ (a : S) y, ‖iteratedFDeriv ℝ k (fun z => F (a, z)) y‖ ≤ C := by
  intro k
  have hk : Continuous (iteratedFDeriv ℝ k F) :=
    hF.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
  obtain ⟨C, hC⟩ := (hS.prod hK).bddAbove_image hk.norm.continuousOn
  refine ⟨max C 0, fun a y => ?_⟩
  let L : X n →L[ℝ] P × X n := (0 : X n →L[ℝ] P).prod (ContinuousLinearMap.id ℝ (X n))
  have hL (z : X n) : L z = (0, z) := rfl
  have hLn : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simp [hL, Prod.norm_def, norm_nonneg]
  by_cases hy : y ∈ K
  · have he : (fun z => F ((a : P), z)) = (fun q => F (q + ((a : P), 0))) ∘ L := by
      funext z
      simp [Function.comp_def, hL]
    have hFc : ContDiff ℝ ∞ (fun q => F (q + ((a : P), 0))) :=
      hF.comp (contDiff_id.add contDiff_const)
    rw [he, L.iteratedFDeriv_comp_right hFc y
      (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤)), iteratedFDeriv_comp_add_right]
    simp only [hL, Prod.mk_add_mk, zero_add, add_zero]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : (∏ _ : Fin k, ‖L‖) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg L) (fun _ _ => hLn)
    exact (mul_le_of_le_one_right (norm_nonneg _) hprod).trans
      ((hC ⟨((a : P), y), ⟨a.property, hy⟩, rfl⟩).trans (le_max_left _ _))
  · have hsub : tsupport (fun z => F ((a : P), z)) ⊆ K :=
      closure_minimal (fun z hz => by_contra fun h => hz (h0 a a.property z h)) hK.isClosed
    have hz : iteratedFDeriv ℝ k (fun z => F ((a : P), z)) y = 0 :=
      Function.notMem_support.mp (fun h => hy (hsub (tsupport_iteratedFDeriv_subset k (subset_closure h))))
    rw [hz, norm_zero]
    exact le_max_right _ _

lemma pd_locally_const {n : ℕ} {f : X n → ℝ} {a : X n} {c : ℝ}
    (h : f =ᶠ[𝓝 a] fun _ => c) (i : Fin n) : pd i f a = 0 := by
  simp [pd, h.fderiv_eq (𝕜 := ℝ)]

lemma lap_locally_const {n : ℕ} {f : X n → ℝ} {a : X n} {c : ℝ}
    (h : f =ᶠ[𝓝 a] fun _ => c) : laplacian f a = 0 := by
  have e (i : Fin n) : pd i f =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [h.eventuallyEq_nhds] with z hz using pd_locally_const hz i
  exact Finset.sum_eq_zero fun i _ => pd_locally_const (e i) i

lemma smooth_lap {n : ℕ} {f : X n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (laplacian f) := by
  change ContDiff ℝ ∞ (fun x => ∑ i, pd i (pd i f) x)
  exact ContDiff.sum (fun i _ => smooth_pd i (smooth_pd i hf))

lemma compact_lap {n : ℕ} {K : Set (X n)} (hK : IsCompact K)
    {f : X n → ℝ} (h : ∀ y ∉ K, f y = 0) : HasCompactSupport (laplacian f) := by
  refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun y hy => ?_) hK.isClosed)
  by_contra hyK
  apply hy
  exact lap_locally_const (Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hyK) h)

-- The flat exponential extends the kernel smoothly in the scale away from its center.
noncomputable def offKernel {n : ℕ} (m : ℕ) (b : ContDiffBump (0 : X n))
    (p : ℝ × X n) :=
  let D := ‖p.2‖ ^ 2 / 4 + b p.2
  (p.1 / D) ^ m * ((p.1 ^ 2 / D)⁻¹ ^ m * expNegInvGlue (p.1 ^ 2 / D))

lemma smooth_off {n : ℕ} (m : ℕ) (b : ContDiffBump (0 : X n)) :
    ContDiff ℝ ∞ (offKernel m b) := by
  let D (p : ℝ × X n) := ‖p.2‖ ^ 2 / 4 + b p.2
  have hD : ContDiff ℝ ∞ D :=
    ((contDiff_snd.norm_sq ℝ).div_const _).add (b.contDiff.comp contDiff_snd)
  have hDpos (p : ℝ × X n) : 0 < D p := by
    by_cases h : p.2 = 0
    · have h1 : b (0 : X n) = 1 := b.one_of_mem_closedBall (by
        simpa [Metric.mem_closedBall] using b.rIn_pos.le)
      simp [D, h, h1]
    · have h' : 0 < ‖p.2‖ := norm_pos_iff.mpr h
      exact add_pos_of_pos_of_nonneg (by positivity) b.nonneg
  have hh : ContDiff ℝ ∞ (fun q : ℝ => q⁻¹ ^ m * expNegInvGlue q) := by
    simpa using expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := (⊤ : ℕ∞))
      (Polynomial.X ^ m)
  exact ((contDiff_fst.div hD (fun p => (hDpos p).ne')).pow m).mul
    (hh.comp ((contDiff_fst.pow 2).div hD (fun p => (hDpos p).ne')))

lemma off_eq {n : ℕ} (m : ℕ) (b : ContDiffBump (0 : X n)) {r : ℝ} (hr : 0 < r)
    {z : X n} (hz : z ≠ 0) (hb : b z = 0) :
    offKernel m b (r, z) = (r ^ m)⁻¹ * Real.exp (-‖z‖ ^ 2 / (4 * r ^ 2)) := by
  have hD : 0 < ‖z‖ ^ 2 / 4 := by have := norm_pos_iff.mpr hz; positivity
  unfold offKernel
  dsimp only
  rw [hb, add_zero, expNegInvGlue, if_neg (not_le_of_gt (div_pos (sq_pos_of_pos hr) hD)),
    ← mul_assoc, ← mul_pow]
  congr 1
  · rw [← inv_pow]
    congr 1
    field_simp [hr.ne', hD.ne']
  · congr 1
    field_simp [hr.ne', hD.ne']
    <;> ring

noncomputable def comm {n : ℕ} (χ : X n → ℝ) (b : ContDiffBump (0 : X n))
    (p : (ℝ × X n) × X n) :=
  laplacian χ p.2 * offKernel n b (p.1.1, p.2 - p.1.2) +
    ∑ i, 2 * pd i χ p.2 * (-((p.2 - p.1.2).ofLp i) / 2 * offKernel (n + 2) b (p.1.1, p.2 - p.1.2))

lemma smooth_comm {n : ℕ} {χ : X n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (b : ContDiffBump (0 : X n)) : ContDiff ℝ ∞ (comm χ b) := by
  have hp : ContDiff ℝ ∞ (fun p : (ℝ × X n) × X n => p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hq : ContDiff ℝ ∞ (fun p : (ℝ × X n) × X n => p.2 - p.1.2) :=
    contDiff_snd.sub (contDiff_snd.comp contDiff_fst)
  have h (m : ℕ) := (smooth_off m b).comp (hp.prodMk hq)
  exact ((smooth_lap hχ).comp contDiff_snd |>.mul (h n)).add
    (ContDiff.sum fun i _ => (contDiff_const.mul ((smooth_pd i hχ).comp contDiff_snd)).mul
      (((((EuclideanSpace.proj i : X n →L[ℝ] ℝ).contDiff.comp hq).neg).div_const 2).mul (h (n + 2))))

lemma comm_eq {n : ℕ} {χ : X n → ℝ} (b : ContDiffBump (0 : X n)) {r : ℝ}
    (hr : 0 < r) (x y : X n)
    (h : (y - x ≠ 0 ∧ b (y - x) = 0) ∨ ∃ c : ℝ, χ =ᶠ[𝓝 y] fun _ => c) :
    comm χ b ((r, x), y) =
      laplacian χ y * kernel r (y - x) +
        ∑ i, 2 * pd i χ y * pd i (fun z => kernel r (z - x)) y := by
  rcases h with ⟨hn, hb⟩ | ⟨c, hc⟩
  · unfold comm
    rw [off_eq n b hr hn hb]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [off_eq (n + 2) b hr hn hb, pd_kernel]
    simp only [kernel, pow_add, mul_inv_rev, div_eq_mul_inv]
    ring
  · simp [comm, lap_locally_const hc, pd_locally_const hc]

noncomputable def timePD {n : ℕ} (f : ℝ × X n → ℝ) (p : ℝ × X n) :=
  fderiv ℝ f p (1, 0)

lemma timePD_hasDeriv {n : ℕ} {f : ℝ × X n → ℝ} {t : ℝ} {x : X n}
    (h : DifferentiableAt ℝ f (t, x)) : HasDerivAt (fun s => f (s, x)) (timePD f (t, x)) t := by
  have H := (h.hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk
    ((hasDerivAt_const t x).hasFDerivAt))).hasDerivAt
  simpa [timePD, Function.comp_def] using H

lemma timePD_zero {n : ℕ} {f : ℝ × X n → ℝ} {t : ℝ} {x : X n}
    (h : DifferentiableAt ℝ f (t, x)) (h0 : (fun s => f (s, x)) =ᶠ[𝓝 t] 0) :
    timePD f (t, x) = 0 := by
  rw [← (timePD_hasDeriv h).deriv,
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h0).deriv]

lemma integral_timePD {n : ℕ} {a b t : ℝ} (ht : t ∈ Ioo a b)
    {K : Set (X n)} (hK : IsCompact K) {f : ℝ × X n → ℝ}
    (h : ContDiffOn ℝ ∞ f (Ioo a b ×ˢ univ))
    (h0 : ∀ s ∈ Ioo a b, ∀ y ∉ K, f (s, y) = 0) :
    HasDerivAt (fun s => ∫ y, f (s, y)) (∫ y, timePD f (t, y)) t := by
  have O : IsOpen (Ioo a b ×ˢ (univ : Set (X n))) := isOpen_Ioo.prod isOpen_univ
  have H (s : ℝ) (hs : s ∈ Ioo a b) (y : X n) : DifferentiableAt ℝ f (s, y) :=
    ((h.contDiffAt (O.mem_nhds ⟨hs, mem_univ y⟩))).differentiableAt (by simp)
  apply compact_integral_hasDeriv hK ht
  · intro s hs
    rw [← continuousOn_univ]
    exact h.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨hs, mem_univ y⟩)
  · exact (h.continuousOn_fderiv_of_isOpen O (by simp)).clm_apply continuousOn_const
  · exact h0
  · intro s hs y hy
    exact timePD_zero (H s hs y) (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs)
      (fun z hz => h0 z hz y hy))
  · exact fun s hs y => timePD_hasDeriv (H s hs y)

lemma weak_moving {n : ℕ} {u : ℝ → X n → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ∀ s ∈ Ioo 0 T, ContDiff ℝ ∞ (u s))
    (hweak : ∀ φ : X n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun s => ∫ y, u s y * φ y) (𝓝[>] 0) (𝓝 0))
    {K : Set (X n)} (hK : IsCompact K) {F : ℝ × X n → ℝ}
    (hF : ContDiff ℝ ∞ F) (h0 : ∀ s y, y ∉ K → F (s, y) = 0) :
    Tendsto (fun s => ∫ y, u s y * F (s, y)) (𝓝[>] 0) (𝓝 0) := by
  let S := Icc (0 : ℝ) 1
  have hD : ContDiff ℝ ∞ (timePD F) :=
    (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hD0 (s : ℝ) (y : X n) (hy : y ∉ K) : timePD F (s, y) = 0 :=
    timePD_zero (hF.differentiable (by simp) (s, y)) (Eventually.of_forall fun z => h0 z y hy)
  have he (b : ℝ) : ContDiff ℝ ∞ (fun y => F (b, y)) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨δ, hδ, M, hM⟩ := weak_uniform hT (fun s hs => (hu s hs).continuous)
    hweak hK (fun b : S => fun y => timePD F (b, y))
    (fun b => hD.comp (contDiff_const.prodMk contDiff_id))
    (fun b => hD0 b) (bounded_derivatives isCompact_Icc hK hD (fun b _ => hD0 b))
  have hbd : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖(∫ y, u s y * F (s, y)) - (∫ y, u s y * F (0, y))‖ ≤ M * s := by
    have hh : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < min δ (min T 1) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < min δ (min T 1) by positivity))
    filter_upwards [eventually_mem_nhdsWithin, hh] with s hpos hs
    have hsD : s < δ := hs.trans_le (min_le_left _ _)
    have hsT : s < T := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hs1 : s < 1 := hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hs0 : 0 < s := hpos
    let Z (b : ℝ) := ∫ y, u s y * F (b, y)
    let W (p : ℝ × X n) := u s p.2 * F p
    have hW : ContDiff ℝ ∞ W := ((hu s ⟨hs0, hsT⟩).comp contDiff_snd).mul hF
    have hd (b : ℝ) (hb : b ∈ Icc 0 s) :
        HasDerivAt Z (∫ y, u s y * timePD F (b, y)) b := by
      have hb' : b ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have H := integral_timePD hb' hK hW.contDiffOn
        (fun v _ y hy => show u s y * F (v, y) = 0 by rw [h0 v y hy, mul_zero])
      have eqD (y : X n) : timePD W (b, y) = u s y * timePD F (b, y) :=
        (timePD_hasDeriv (hW.differentiable (by simp) (b, y))).deriv.symm.trans
          (((timePD_hasDeriv (hF.differentiable (by simp) (b, y))).const_mul (u s y)).deriv)
      simpa only [eqD, Z, W] using H
    have HB (b : ℝ) (hb : b ∈ Icc 0 s) : ‖deriv Z b‖ ≤ M := by
      rw [(hd b hb).deriv]
      exact hM s ⟨hs0, hsD⟩ ⟨b, ⟨hb.1, hb.2.trans hs1.le⟩⟩
    simpa [Z, abs_of_nonneg hs0.le] using
      (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_deriv_le
        (fun b hb => (hd b hb).differentiableAt) HB
        (left_mem_Icc.mpr hs0.le) (right_mem_Icc.mpr hs0.le)
  have hdiff : Tendsto (fun s => (∫ y, u s y * F (s, y)) - (∫ y, u s y * F (0, y)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd
    have hId : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := M)).mul hId
  have hc : HasCompactSupport (fun y => F ((0 : ℝ), y)) :=
    hK.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun y hy => by_contra fun h => hy (h0 0 y h)) hK.isClosed)
  simpa only [sub_add_cancel, zero_add] using hdiff.add (hweak _ (he 0) hc)

lemma heat_pairing_deriv {n : ℕ} {T A : ℝ} {u g : ℝ → X n → ℝ} {χ : X n → ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × X n => u p.1 p.2) (Ioo 0 T ×ˢ univ))
    (hheat : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s => u s x) t = laplacian (u t) x)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × X n => g p.1 p.2) (Ioo 0 A ×ˢ univ))
    (hback : ∀ t ∈ Ioo 0 A, ∀ x, HasDerivAt (fun s => g s x) (-laplacian (g t) x) t)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {t : ℝ} (ht : t ∈ Ioo 0 (min T A)) :
    HasDerivAt (fun s => ∫ y, u s y * (χ y * g s y))
      (∫ y, u t y * (laplacian χ y * g t y + ∑ i, 2 * pd i χ y * pd i (g t) y)) t := by
  have hsubT : Ioo 0 (min T A) ⊆ Ioo 0 T :=
    fun s hs => ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hsubA : Ioo 0 (min T A) ⊆ Ioo 0 A :=
    fun s hs => ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
  let W (p : ℝ × X n) := u p.1 p.2 * (χ p.2 * g p.1 p.2)
  have hW : ContDiffOn ℝ ∞ W (Ioo 0 (min T A) ×ˢ univ) :=
    (hu.mono (prod_mono hsubT subset_rfl)).mul
      (((hχ.comp contDiff_snd).contDiffOn).mul (hg.mono (prod_mono hsubA subset_rfl)))
  let K := tsupport χ
  have hW0 (s : ℝ) (_ : s ∈ Ioo 0 (min T A)) (y : X n) (hy : y ∉ K) :
      W (s, y) = 0 := by simp [W, image_eq_zero_of_notMem_tsupport hy]
  have H := integral_timePD ht hχc hW hW0
  have huS := smooth_slice hu (hsubT ht)
  have hgS := smooth_slice hg (hsubA ht)
  have hD (y : X n) : timePD W (t, y) =
      laplacian (u t) y * (χ y * g t y) - u t y * (χ y * laplacian (g t) y) := by
    have hWn : Ioo 0 (min T A) ×ˢ (univ : Set (X n)) ∈ 𝓝 (t, y) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩
    have hUn : Ioo 0 T ×ˢ (univ : Set (X n)) ∈ 𝓝 (t, y) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hsubT ht, mem_univ y⟩
    have hWt := (hW.contDiffAt hWn).differentiableAt (by simp)
    have hUt := (hu.contDiffAt hUn).differentiableAt (by simp)
    have hut := timePD_hasDeriv hUt
    have hud : HasDerivAt (fun s => u s y) (laplacian (u t) y) t := by
      rw [← hheat t (hsubT ht) y, hut.deriv]
      exact hut
    have h := (hud.mul ((hback t (hsubA ht) y).const_mul (χ y))).deriv
    rw [← (timePD_hasDeriv hWt).deriv]
    change deriv ((fun s => u s y) * fun s => χ y * g s y) t = _
    rw [h]
    ring
  have h₁ : Integrable (fun y => laplacian (u t) y * (χ y * g t y)) :=
    int_mul (smooth_lap huS).continuous (hχ.mul hgS).continuous hχc.mul_right
  have h₂ : Integrable (fun y => u t y * (χ y * laplacian (g t) y)) :=
    int_mul huS.continuous (hχ.mul (smooth_lap hgS)).continuous hχc.mul_right
  have h₃ : Integrable (fun y => u t y * laplacian (χ * g t) y) :=
    int_mul huS.continuous (smooth_lap (hχ.mul hgS)).continuous
      (compact_lap hχc fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
  have he : (∫ y, timePD W (t, y)) =
      ∫ y, u t y * (laplacian χ y * g t y + ∑ i, 2 * pd i χ y * pd i (g t) y) := by
    simp only [hD]
    rw [integral_sub h₁ h₂]
    rw [← ibp_lap huS (hχ.mul hgS) (show HasCompactSupport (χ * g t) from hχc.mul_right)]
    change (∫ y, u t y * laplacian (χ * g t) y) -
      (∫ y, u t y * (χ y * laplacian (g t) y)) = _
    rw [← integral_sub h₃ h₂]
    apply integral_congr_ae
    filter_upwards with y
    rw [lap_mul hχ hgS]
    ring
  rwa [he] at H

noncomputable def gauss {n : ℕ} (y : X n) := Real.exp (-‖y‖ ^ 2 / 4)

lemma gauss_integrable (n : ℕ) : Integrable (@gauss n) := by
  have H := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := ((1 / 4 : ℝ) : ℂ)) (by norm_num) (0 : ℂ) (0 : X n)
  convert Complex.reCLM.integrable_comp H using 1
  funext y
  have he : -((↑(1 / 4 : ℝ)) : ℂ) * (↑‖y‖ : ℂ) ^ 2 =
      (↑(-‖y‖ ^ 2 / 4 : ℝ) : ℂ) := by push_cast; ring
  change gauss y = (Complex.exp (_ + 0 * _)).re
  rw [zero_mul, add_zero, he, ← Complex.ofReal_exp]
  rfl

lemma gauss_mass_pos (n : ℕ) : 0 < ∫ y, @gauss n y := by
  rw [integral_pos_iff_support_of_nonneg (f := @gauss n)
    (fun _ => (Real.exp_pos _).le) (gauss_integrable n)]
  have he : Function.support (@gauss n) = univ := by
    ext y
    simp [gauss, (Real.exp_pos _).ne']
  rw [he]
  exact isOpen_univ.measure_pos (μ := (volume : Measure (X n))) univ_nonempty

lemma kernel_rescale {n : ℕ} {r : ℝ} (hr : 0 < r) (g : X n → ℝ) (x : X n) :
    (∫ y, g y * kernel r (y - x)) = ∫ y, g (x + r • y) * gauss y := by
  let f (z : X n) := g (x + z) * kernel r z
  have h₁ : ∫ y, f y = ∫ y, g y * kernel r (y - x) := by
    simpa [f] using integral_add_left_eq_self (fun y => g y * kernel r (y - x)) x
  have h₂ := (volume : Measure (X n)).integral_comp_smul f r
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity : 0 < (r ^ n)⁻¹),
    smul_eq_mul, h₁] at h₂
  have he (y : X n) : f (r • y) = (r ^ n)⁻¹ * (g (x + r • y) * gauss y) := by
    unfold f kernel gauss
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have he : -(r * ‖y‖) ^ 2 / (4 * r ^ 2) = -‖y‖ ^ 2 / 4 := by
      field_simp [hr.ne']
      <;> ring
    rw [he]
    ring
  simp only [he, integral_const_mul] at h₂
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hr.ne')) h₂).symm

set_option maxHeartbeats 800000 in
lemma kernel_limit {n : ℕ} {g : X n → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (x : X n) :
    Tendsto (fun r => ∫ y, g y * kernel r (y - x)) (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ y, @gauss n y) * g x)) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg
  have hL : Tendsto (fun r : ℝ => ∫ y, g (x + r • y) * gauss y) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y : X n, g x * gauss y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun (r : ℝ) (y : X n) => g (x + r • y) * gauss y)
      (f := fun y : X n => g x * gauss y) (fun y => C * gauss y) ?_ ?_ ?_ ?_
    · apply Eventually.of_forall
      intro r
      have ha : Continuous (fun y : X n => x + r • y) :=
        (continuous_const : Continuous (fun _ : X n => x)).add (continuous_const_smul r)
      have hb : Continuous (@gauss n) :=
        Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 4)
      exact ((hg.comp ha).mul hb).aestronglyMeasurable
    · exact Eventually.of_forall fun r => ae_of_all _ fun y => by
        have hy : 0 < gauss y := Real.exp_pos _
        rw [norm_mul, Real.norm_eq_abs (gauss y), abs_of_pos hy]
        exact mul_le_mul_of_nonneg_right (hC _) hy.le
    · exact (gauss_integrable n).const_mul C
    · apply ae_of_all
      intro y
      have hh : ContinuousAt (fun r : ℝ => g (x + r • y) * gauss y) 0 :=
        ((hg.comp (continuous_const.add (continuous_id.smul continuous_const))).mul
          continuous_const).continuousAt
      simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
  rw [integral_const_mul, mul_comm (g x)] at hL
  exact hL.congr' (eventually_mem_nhdsWithin.mono fun r hr => (kernel_rescale hr g x).symm)

lemma kernel_moving_trace {n : ℕ} {T A : ℝ} {u : ℝ → X n → ℝ}
    (hT : 0 < T) (hA : 0 < A) (hu : ∀ s ∈ Ioo 0 T, ContDiff ℝ ∞ (u s))
    (hweak : ∀ φ : X n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun s => ∫ y, u s y * φ y) (𝓝[>] 0) (𝓝 0))
    {χ : X n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (x : X n) :
    Tendsto (fun s => ∫ y, u s y * (χ y * kernel (Real.sqrt (A - s)) (y - x)))
      (𝓝[>] 0) (𝓝 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨A / 4, A / 2, by positivity, by linarith⟩
  let q (s : ℝ) := A - s * b s
  have hq : ContDiff ℝ ∞ q := contDiff_const.sub (contDiff_id.mul b.contDiff)
  have hp (s : ℝ) : 0 < q s := by
    by_cases h : s ∈ Metric.closedBall (0 : ℝ) (A / 2)
    · have h' : |s| ≤ A / 2 := by simpa [Metric.mem_closedBall, Real.dist_eq] using h
      have hl : s * b s ≤ |s| :=
        (mul_le_mul_of_nonneg_right (le_abs_self s) b.nonneg).trans
          (mul_le_of_le_one_right (abs_nonneg s) b.le_one)
      dsimp [q]
      linarith
    · have hb : b s = 0 := b.zero_of_le_dist (le_of_lt (lt_of_not_ge h))
      simpa [q, hb] using hA
  let F (p : ℝ × X n) := χ p.2 * kernel (Real.sqrt (q p.1)) (p.2 - x)
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro p
    have Q : ContDiffAt ℝ ∞ (fun w : ℝ × X n => q w.1) p :=
      (hq.comp contDiff_fst).contDiffAt
    have M : ContDiffAt ℝ ∞ (fun w : ℝ × X n => (Real.sqrt (q w.1), w.2 - x)) p :=
      (Q.sqrt (hp p.1).ne').prodMk (contDiffAt_snd.sub contDiffAt_const)
    exact (hχ.comp contDiff_snd).contDiffAt.mul
      ((kernel_smoothAt _ (Real.sqrt_pos.2 (hp p.1)).ne').comp p M)
  have he (s : ℝ) (y : X n) (hy : y ∉ tsupport χ) : F (s, y) = 0 := by
    simp [F, image_eq_zero_of_notMem_tsupport hy]
  have H := weak_moving hT hu hweak hχc hF he
  apply H.congr'
  have hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), b s = 1 :=
    b.eventuallyEq_one.filter_mono nhdsWithin_le_nhds
  filter_upwards [hb] with s hs
  simp [F, q, hs]

end Heat476915

open Filter MeasureTheory Set
open scoped Topology ContDiff
open OMA.S_mo_476915 Heat476915

theorem OMA.solution : type_of% @OMA.S_mo_476915.main := by
  intro n T u hT hu hheat hweak x₀
  let χ : ContDiffBump x₀ := ⟨2, 3, by norm_num, by norm_num⟩
  let b : ContDiffBump (0 : X n) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let K := Metric.closedBall x₀ 3
  let S := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall x₀ 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : ContDiff ℝ ∞ (χ : X n → ℝ) := χ.contDiff
  have hcc : HasCompactSupport (χ : X n → ℝ) := χ.hasCompactSupport
  have hs (t) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (u t) := smooth_slice hu ht
  have hzero (y : X n) (hy : y ∉ K) : (χ : X n → ℝ) =ᶠ[𝓝 y] fun _ => 0 := by
    have H : ∀ᶠ z in 𝓝 y, z ∈ Kᶜ := hK.isClosed.isOpen_compl.mem_nhds hy
    filter_upwards [H] with z hz
    exact χ.zero_of_le_dist (le_of_lt (lt_of_not_ge hz))
  have hone (y : X n) (hy : y ∈ Metric.ball x₀ 2) :
      (χ : X n → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
    have H : ∀ᶠ z in 𝓝 y, z ∈ Metric.ball x₀ 2 := Metric.isOpen_ball.mem_nhds hy
    filter_upwards [H] with z hz
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  have hC := smooth_comm hc b
  have hC0 (p : ℝ × X n) (_ : p ∈ S) (y : X n) (hy : y ∉ K) :
      comm χ b (p, y) = 0 := by
    unfold Heat476915.comm
    dsimp only
    rw [lap_locally_const (hzero y hy), zero_mul, zero_add]
    apply Finset.sum_eq_zero
    intro i _
    rw [pd_locally_const (hzero y hy) i, mul_zero, zero_mul]
  obtain ⟨δ, hδ, M, hM⟩ := weak_uniform hT (fun t ht => (hs t ht).continuous) hweak hK
    (fun p : S => fun y => comm χ b (p, y))
    (fun p => hC.comp (contDiff_const.prodMk contDiff_id))
    (fun p => hC0 p p.property) (bounded_derivatives hS hK hC hC0)
  let d := min δ (min T (1 / 2))
  refine boundary_of_linear_bound x₀ (r := d) (C := M / (∫ y, @gauss n y))
    (by dsimp [d]; positivity) ?_
  intro t ht x hx
  have htT : t < T := ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htδ : t < δ := ht.2.trans_le (min_le_left _ _)
  have ht₁ : t < 1 / 2 := ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hx₁ : x ∈ Metric.closedBall x₀ 1 := Metric.ball_subset_closedBall hx
  have hxχ : χ x = 1 := χ.one_of_mem_closedBall (show dist x x₀ ≤ 2 from
    (show dist x x₀ ≤ 1 from hx₁).trans (by norm_num))
  have hsep (y : X n) : (y - x ≠ 0 ∧ b (y - x) = 0) ∨
      ∃ c : ℝ, (χ : X n → ℝ) =ᶠ[𝓝 y] fun _ => c := by
    by_cases hy : y ∈ Metric.ball x₀ 2
    · exact Or.inr ⟨1, hone y hy⟩
    · left
      have hy' : 2 ≤ dist y x₀ := le_of_not_gt hy
      have hx' : dist x x₀ ≤ 1 := hx₁
      have hxy : 1 ≤ dist y x := by linarith [dist_triangle y x x₀]
      have hnorm : 1 ≤ ‖y - x‖ := by simpa [dist_eq_norm] using hxy
      refine ⟨?_, b.zero_of_le_dist ?_⟩
      · intro he
        norm_num [he] at hnorm
      · simpa [dist_eq_norm] using hnorm
  -- Use a positive terminal scale first, then recover the point value as the scale tends to zero.
  have hbound (r : ℝ) (hr : 0 < r) (hr₁ : r < 1 / 2) :
      ‖∫ y, (u t y * χ y) * kernel r (y - x)‖ ≤ M * t := by
    let A := t + r ^ 2
    have htA : t < A := lt_add_of_pos_right _ (sq_pos_of_pos hr)
    have hA : 0 < A := ht.1.trans htA
    have hA₁ : A < 1 := by dsimp [A]; nlinarith
    let g (s : ℝ) (y : X n) := kernel (Real.sqrt (A - s)) (y - x)
    let F (s : ℝ) := ∫ y, u s y * (χ y * g s y)
    have hg : ContDiffOn ℝ ∞ (fun p : ℝ × X n => g p.1 p.2) (Ioo 0 A ×ˢ univ) := by
      intro p hp
      have hp₁ : 0 < A - p.1 := sub_pos.mpr hp.1.2
      have hrp : 0 < Real.sqrt (A - p.1) := Real.sqrt_pos.2 hp₁
      have H : ContDiffAt ℝ ∞ (fun q : ℝ × X n => (Real.sqrt (A - q.1), q.2 - x)) p :=
        ((contDiffAt_const.sub contDiffAt_fst).sqrt hp₁.ne').prodMk
          (contDiffAt_snd.sub contDiffAt_const)
      exact ((kernel_smoothAt _ hrp.ne').comp p H).contDiffWithinAt
    have hd (s : ℝ) (hs₀ : 0 < s) (hst : s ≤ t) :
        HasDerivAt F (∫ y, u s y * comm χ b ((Real.sqrt (A - s), x), y)) s := by
      have H := heat_pairing_deriv hu hheat hg
        (fun v hv y => deriv_kernel_time hv.2 x y) hc hcc
        (show s ∈ Ioo 0 (min T A) from ⟨hs₀, lt_min (hst.trans_lt htT) (hst.trans_lt htA)⟩)
      simpa only [comm_eq b (Real.sqrt_pos.2 (sub_pos.mpr (hst.trans_lt htA))) x _ (hsep _)]
        using H
    have hb (s : ℝ) (hs₀ : 0 < s) (hst : s ≤ t) : ‖deriv F s‖ ≤ M := by
      rw [(hd s hs₀ hst).deriv]
      have hrpos : 0 < Real.sqrt (A - s) := Real.sqrt_pos.2 (sub_pos.mpr (hst.trans_lt htA))
      have hrlt : Real.sqrt (A - s) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt (show A - s ≤ (1 : ℝ) from by linarith)
      exact hM s ⟨hs₀, hst.trans_lt htδ⟩ ⟨(Real.sqrt (A - s), x), ⟨⟨hrpos.le, hrlt⟩, hx₁⟩⟩
    have hlim : Tendsto F (𝓝[>] 0) (𝓝 0) := kernel_moving_trace hT hA hs hweak hc hcc x
    have hft : ‖F t‖ ≤ M * t := by
      have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖F t - F s‖ ≤ M * (t - s) := by
        have hst : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < t :=
          nhdsWithin_le_nhds (Iio_mem_nhds ht.1)
        filter_upwards [eventually_mem_nhdsWithin, hst] with s hs₀ hst
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst.le)] using
          (convex_Icc s t).norm_image_sub_le_of_norm_deriv_le
            (fun v hv => (hd v (lt_of_lt_of_le hs₀ hv.1) hv.2).differentiableAt)
            (fun v hv => hb v (lt_of_lt_of_le hs₀ hv.1) hv.2)
            (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le)
      have hId : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have hR : Tendsto (fun s : ℝ => M * (t - s)) (𝓝[>] 0) (𝓝 (M * t)) := by
        simpa using (tendsto_const_nhds (x := M)).mul (hId.const_sub t)
      simpa using le_of_tendsto_of_tendsto ((hlim.const_sub (F t)).norm) hR hle
    have hr' : Real.sqrt (A - t) = r := by
      rw [show A - t = r ^ 2 by dsimp [A]; ring, Real.sqrt_sq hr.le]
    simpa [F, g, hr', mul_assoc] using hft
  have hp := gauss_mass_pos n
  let f (y : X n) := u t y * χ y
  have hf : Continuous f := (hs t ⟨ht.1, htT⟩).continuous.mul hc.continuous
  have hfc : HasCompactSupport f := hcc.mul_left
  have hlimit := (kernel_limit hf hfc x).norm
  have hlast : ‖(∫ y, @gauss n y) * f x‖ ≤ M * t := by
    apply le_of_tendsto hlimit
    have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 / 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_mem_nhdsWithin, he] with r hr hsmall
    exact hbound r hr hsmall
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos hp, show f x = u t x by simp [f, hxχ],
    Real.norm_eq_abs] at hlast
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  simpa only [mul_comm] using hlast
