import OMAStatements.S_mo_447313

/-!
# Proof of MO 447313: Joint smoothness from spatial smoothness, temporal absolute continuity, and 1D viscous Burgers PDE

We prove both conclusions affirmatively:
1. Using the continuous version `h` of `∂_t ∂_x f` and Fubini + FTC for absolutely continuous
   functions, `∂_x f(t, x) = ∂_x f(0, x) + ∫_0^t h(s, x) ds` everywhere on `[0, 1]^2`, so
   `∂_x f` and `f` are jointly continuous, and `∂_t f(t, x) = ∂_t f(t, 0) + ∫_0^x h(t, y) dy`.
   Evaluating the a.e. PDE along a single Fubini-generic slice `x₀ ∈ [0, 1]` and using continuity
   of `t ↦ ∂_x^2 f(t, x₀)` (from absolute continuity) shows `∂_t f(t, 0)` has a continuous version,
   whence `∂_t f` exists everywhere on `[0, 1]^2` and is jointly continuous, and the PDE
   `∂_t f = -∂_x^2 f + 3 f ∂_x f` holds everywhere on `[0, 1]^2`.
2. Applying the exact Cole–Hopf transformation
   `w(t, x) = exp(-(3/2) ∫_0^x f(t, y) dy + (3/2) ∫_0^t (∂_x f(s, 0) - (3/2) f(s, 0)^2) ds) > 0`
   and reversing time `u(s, x) = w(1 - s, x)` produces a strictly positive solution of the 1D
   forward heat equation `∂_s u = ∂_x^2 u` everywhere on `[0, 1]^2`, which is `C^∞` in `x` and
   whose `x`-derivatives of all orders are absolutely continuous in `s`.
3. Expanding `u(s, ·)` in Fourier sine coefficients `c_m(n, s) = 2 ∫_0^1 ∂_x^{2m} u(s, x) sin(nπx) dx`
   and proving simultaneously by induction on `m` the Duhamel representation for `c_m(n, s)` and
   the boundary derivative identities `a_m' = a_{m+1}`, `b_m' = b_{m+1}` (via the 1D exponential
   approximate identity `-λ^2 ∫_0^s e^{-λ(s-τ)} (A(τ) - A(s)) dτ → A'(s)` at points of
   differentiability) shows `a_m, b_m ∈ C^∞([0, 1])` and `(d/ds)^j c_m(n, s) = c_{m+j}(n, s)` with
   uniform-in-`(n, s)` bounds.
4. Subtracting the smooth boundary-matching polynomial `P_N(s, x)` yields a remainder `r_N` whose
   Fourier sine series `∑_{n ≥ 1} ((-1)^{N+1} / (nπ)^{2N+2}) c_{N+1}(n, s) sin(nπx)` converges
   in `C^{2N}([0, 1]^2)` for every `N`, proving `u ∈ C^∞([0, 1]^2)` and hence
   `f = -(2/3) (∂_x w / w) ∈ C^∞([0, 1]^2)`.
-/

open MeasureTheory Set Filter Topology

namespace OMA.P_mo_447313

abbrev I01 : Set ℝ := Icc (0 : ℝ) 1
abbrev Q01 : Set (ℝ × ℝ) := I01 ×ˢ I01

lemma hUI : UniqueDiffOn ℝ I01 := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)

lemma hUQ : UniqueDiffOn ℝ Q01 := hUI.prod hUI

lemma convex_I01 : Convex ℝ I01 := convex_Icc 0 1

lemma convex_Q01 : Convex ℝ Q01 := convex_I01.prod convex_I01

lemma isCompact_I01 : IsCompact I01 := isCompact_Icc

lemma isCompact_Q01 : IsCompact Q01 := isCompact_I01.prod isCompact_I01

lemma volume_I01_ne_zero : volume I01 ≠ 0 := by
  rw [Real.volume_Icc]
  norm_num

/-! ## Section 1: Elementary Analysis, Calculus, and Measure Helpers -/

/-- `iteratedDerivWithin k g I01` is `C^∞` on `I01` whenever `g` is `C^∞` on `I01`. -/
lemma contDiffOn_iteratedDerivWithin_I01 {g : ℝ → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g I01) :
    ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDerivWithin k g I01) I01 := by
  intro k
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have h := (contDiffOn_infty_iff_derivWithin hUI).mp ih
    simpa [iteratedDerivWithin_succ] using h.2

/-- FTC on any subinterval `[a, b] ⊆ I01` for functions with `HasDerivWithinAt` on `I01`. -/
lemma integral_eq_sub_of_hasDerivWithinAt_I01 {g g' : ℝ → ℝ}
    (hd : ∀ x ∈ I01, HasDerivWithinAt g (g' x) I01 x)
    (hcont' : ContinuousOn g' I01) {a b : ℝ} (ha : a ∈ I01) (hb : b ∈ I01) :
    ∫ x in a..b, g' x = g b - g a := by
  have hsub : uIcc a b ⊆ I01 := uIcc_subset_Icc ha hb
  have hcont0 : ContinuousOn g I01 := fun x hx => (hd x hx).continuousWithinAt
  have hcont : ContinuousOn g (uIcc a b) := hcont0.mono hsub
  have hint : IntervalIntegrable g' volume a b :=
    (hcont'.intervalIntegrable_of_Icc zero_le_one).mono_set
      (by rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont _ hint
  intro x hx
  have hx0 : 0 < x := lt_of_le_of_lt (le_min ha.1 hb.1) hx.1
  have hx1 : x < 1 := lt_of_lt_of_le hx.2 (max_le ha.2 hb.2)
  exact ((hd x ⟨hx0.le, hx1.le⟩).hasDerivAt (Icc_mem_nhds hx0 hx1)).hasDerivWithinAt

/-- Derivative of `s ↦ ∫_0^s c r dr` within `I01` for `c` continuous on `I01`. -/
lemma integral_hasDerivWithinAt_I01 {c : ℝ → ℝ} (hc : ContinuousOn c I01)
    {t : ℝ} (ht : t ∈ I01) :
    HasDerivWithinAt (fun s => ∫ r in (0 : ℝ)..s, c r) (c t) I01 t := by
  have hint0 : IntervalIntegrable c volume 0 1 := hc.intervalIntegrable_of_Icc zero_le_one
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hc t ht ε hε
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ), self_mem_nhdsWithin] with s hs_ball hsI
  have hs_dist : |s - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs_ball
  have hsub_t : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2
  have hsub_ts : uIcc t s ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ht hsI
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hint0.mono_set hsub_t) (hint0.mono_set hsub_ts)
  have hdiff : (∫ r in (0 : ℝ)..s, c r) - (∫ r in (0 : ℝ)..t, c r) - (s - t) • c t =
      ∫ r in t..s, (c r - c t) := by
    rw [intervalIntegral.integral_sub (hint0.mono_set hsub_ts) intervalIntegrable_const,
        intervalIntegral.integral_const]
    linarith
  rw [hdiff]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε)
    (f := fun r => c r - c t) (a := t) (b := s) (fun r hr => by
      have hr' := uIoc_subset_uIcc hr
      have hrI : r ∈ I01 := uIcc_subset_Icc ht hsI hr'
      have hrd : dist r t < δ := by
        rw [Real.dist_eq]
        rcases le_total t s with hts | hst
        · rw [uIcc_of_le hts] at hr'
          rw [abs_of_nonneg (sub_nonneg.mpr hr'.1)]
          rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hs_dist
          linarith [hr'.2]
        · rw [uIcc_comm, uIcc_of_le hst] at hr'
          rw [abs_of_nonpos (sub_nonpos.mpr hr'.2)]
          rw [abs_of_nonpos (sub_nonpos.mpr hst)] at hs_dist
          linarith [hr'.1]
      have := hball r hrI hrd
      rw [Real.dist_eq] at this
      simpa [Real.norm_eq_abs] using this.le)
  simpa [Real.norm_eq_abs] using hbd

/-- Classical integration by parts on `[a, b] ⊆ I01` from `HasDerivWithinAt` on `I01`. -/
lemma integral_mul_deriv_I01 {u u' v v' : ℝ → ℝ}
    (hu : ∀ x ∈ I01, HasDerivWithinAt u (u' x) I01 x)
    (hv : ∀ x ∈ I01, HasDerivWithinAt v (v' x) I01 x)
    (hu' : ContinuousOn u' I01) (hv' : ContinuousOn v' I01)
    {a b : ℝ} (ha : a ∈ I01) (hb : b ∈ I01) :
    ∫ x in a..b, u x * v' x = u b * v b - u a * v a - ∫ x in a..b, u' x * v x := by
  have huc : ContinuousOn u I01 := fun x hx => (hu x hx).continuousWithinAt
  have hvc : ContinuousOn v I01 := fun x hx => (hv x hx).continuousWithinAt
  have hprod : ∀ x ∈ I01, HasDerivWithinAt (fun y => u y * v y) (u' x * v x + u x * v' x) I01 x :=
    fun x hx => (hu x hx).mul (hv x hx)
  have hftc := integral_eq_sub_of_hasDerivWithinAt_I01 hprod
    ((hu'.mul hvc).add (huc.mul hv')) ha hb
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb
  have hi1 : IntervalIntegrable (fun x => u' x * v x) volume a b :=
    ((hu'.mul hvc).intervalIntegrable_of_Icc zero_le_one).mono_set hsub
  have hi2 : IntervalIntegrable (fun x => u x * v' x) volume a b :=
    ((huc.mul hv').intervalIntegrable_of_Icc zero_le_one).mono_set hsub
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  linarith

/-- Two continuous functions on `[0, 1]` that agree a.e. on `[0, 1]` agree everywhere on `[0, 1]`. -/
lemma eqOn_I01_of_ae_eq {g₁ g₂ : ℝ → ℝ} (hg₁ : ContinuousOn g₁ I01) (hg₂ : ContinuousOn g₂ I01)
    (hae : ∀ᵐ x ∂(volume.restrict I01), g₁ x = g₂ x) :
    ∀ x ∈ I01, g₁ x = g₂ x := by
  intro x hx
  by_contra hne
  have hcont : ContinuousOn (fun y => g₁ y - g₂ y) I01 := hg₁.sub hg₂
  have hpos : 0 < |g₁ x - g₂ x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont x hx (|g₁ x - g₂ x| / 2) (by linarith)
  let a := max 0 (x - δ / 2)
  let b := min 1 (x + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨by norm_num, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hsub : Icc a b ⊆ I01 := fun y hy => ⟨le_trans (le_max_left _ _) hy.1, le_trans hy.2 (min_le_left _ _)⟩
  have hneq_on : ∀ y ∈ Icc a b, g₁ y ≠ g₂ y := by
    intro y hy
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : x - δ / 2 ≤ y := le_trans (le_max_right _ _) hy.1
      have h2 : y ≤ x + δ / 2 := le_trans hy.2 (min_le_right _ _)
      constructor <;> linarith
    have hlt := hball y (hsub hy) hdist
    rw [Real.dist_eq] at hlt
    intro heq
    rw [heq, sub_self, zero_sub, abs_neg] at hlt
    linarith
  have hmeas_pos : 0 < volume (Icc a b) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hmeas_zero : volume (Icc a b) = 0 := by
    have h1 : volume.restrict I01 {y | g₁ y ≠ g₂ y} = 0 := ae_iff.mp hae
    have h3 : volume.restrict I01 (Icc a b) = 0 := measure_mono_null hneq_on h1
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub] at h3
    exact h3
  exact hmeas_pos.ne' hmeas_zero

lemma volume_restrict_Q01 :
    volume.restrict Q01 = (volume.restrict I01).prod (volume.restrict I01) := by
  have : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [this, Q01, ← Measure.prod_restrict]

lemma ae_x_ae_t_of_ae_Q01 {P : ℝ → ℝ → Prop}
    (h : ∀ᵐ p ∂(volume.restrict Q01), P p.1 p.2) :
    ∀ᵐ x ∂(volume.restrict I01), ∀ᵐ t ∂(volume.restrict I01), P t x := by
  rw [volume_restrict_Q01] at h
  have hswap : ((volume.restrict I01).prod (volume.restrict I01)).map Prod.swap =
      (volume.restrict I01).prod (volume.restrict I01) := Measure.prod_swap
  have h' : ∀ᵐ p ∂(((volume.restrict I01).prod (volume.restrict I01)).map Prod.swap), P p.1 p.2 := by
    rwa [hswap]
  have h'' : ∀ᵐ p ∂((volume.restrict I01).prod (volume.restrict I01)), P p.2 p.1 :=
    ae_of_ae_map measurable_swap.aemeasurable h'
  exact Measure.ae_ae_of_ae_prod h''

lemma ae_t_ae_x_of_ae_Q01 {P : ℝ → ℝ → Prop}
    (h : ∀ᵐ p ∂(volume.restrict Q01), P p.1 p.2) :
    ∀ᵐ t ∂(volume.restrict I01), ∀ᵐ x ∂(volume.restrict I01), P t x := by
  rw [volume_restrict_Q01] at h
  exact Measure.ae_ae_of_ae_prod h

lemma exists_mem_I01_of_ae {P : ℝ → Prop} (h : ∀ᵐ x ∂(volume.restrict I01), P x) :
    ∃ x ∈ I01, P x := by
  have hne : (volume.restrict I01) ≠ 0 := by
    intro h0
    have : volume I01 = 0 := by
      have := congrArg (fun μ : Measure ℝ => μ univ) h0
      simp at this
    exact volume_I01_ne_zero this
  have h' : ∀ᵐ x ∂(volume.restrict I01), x ∈ I01 ∧ P x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, h] with x hx1 hx2 using ⟨hx1, hx2⟩
  have : NeZero (volume.restrict I01) := ⟨hne⟩
  exact h'.exists

lemma ae_mem_Ioo_of_restrict_I01 : ∀ᵐ t ∂(volume.restrict I01), t ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have h01 : volume ({(0 : ℝ), 1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
  have hae : ∀ᵐ t ∂volume, t ∉ ({(0 : ℝ), 1} : Set ℝ) := by
    rw [ae_iff]
    convert h01 using 2
    ext t; simp; tauto
  filter_upwards [hae] with t ht htI
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
  exact ⟨lt_of_le_of_ne htI.1 (Ne.symm ht.1), lt_of_le_of_ne htI.2 ht.2⟩

/-- An AC function on `[0, 1]` whose `deriv` agrees a.e. with a continuous function `c` on `[0, 1]`
equals `g 0 + ∫_0^t c` and has `HasDerivWithinAt g (c t) I01 t` everywhere on `[0, 1]`. -/
lemma ac_eq_integral_of_ae_deriv_eq_cont {g c : ℝ → ℝ}
    (hg : AbsolutelyContinuousOnInterval g 0 1) (hc : ContinuousOn c I01)
    (hae : ∀ᵐ t ∂(volume.restrict I01), deriv g t = c t) :
    (∀ t ∈ I01, g t = g 0 + ∫ s in (0 : ℝ)..t, c s) ∧
    (∀ t ∈ I01, HasDerivWithinAt g (c t) I01 t) := by
  have h_eq : ∀ t ∈ I01, g t = g 0 + ∫ s in (0 : ℝ)..t, c s := by
    intro t ht
    have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right ht.2
    have hftc := (hg.mono hsub).integral_deriv_eq_sub
    have hcongr : ∫ s in (0 : ℝ)..t, deriv g s = ∫ s in (0 : ℝ)..t, c s := by
      apply intervalIntegral.integral_congr_ae
      have hae' : ∀ᵐ s ∂volume, s ∈ I01 → deriv g s = c s :=
        (ae_restrict_iff' measurableSet_Icc).mp hae
      filter_upwards [hae'] with s hs hst
      rw [uIoc_of_le ht.1] at hst
      exact hs ⟨hst.1.le, le_trans hst.2 ht.2⟩
    linarith
  refine ⟨h_eq, fun t ht => ?_⟩
  have hhd : HasDerivWithinAt (fun s => g 0 + ∫ r in (0 : ℝ)..s, c r) (c t) I01 t := by
    simpa using (integral_hasDerivWithinAt_I01 hc ht).const_add (g 0)
  exact hhd.congr (fun s hs => h_eq s hs) (h_eq t ht)

/-- Joint continuity of `(t, x) ↦ ∫_0^t K(s, x) ds` for `K` continuous on `Q01`. -/
lemma continuousOn_integral_fst {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K Q01) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.1, K (s, p.2)) Q01 := by
  obtain ⟨M, hM⟩ := isCompact_Q01.exists_bound_of_continuousOn hK
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩)
  have huc : UniformContinuousOn K Q01 := isCompact_Q01.uniformContinuousOn_of_continuous hK
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨δ₁, hδ₁, hKδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by linarith)
  let δ := min δ₁ (ε / (2 * (M + 1)))
  have hδ : 0 < δ := lt_min hδ₁ (div_pos hε (by linarith))
  refine ⟨δ, hδ, fun q hq hdist => ?_⟩
  rw [Prod.dist_eq] at hdist
  have hdist1 : |q.1 - p.1| < δ := by
    have := lt_of_le_of_lt (le_max_left (dist q.1 p.1) (dist q.2 p.2)) hdist
    rwa [Real.dist_eq] at this
  have hdist2 : |q.2 - p.2| < δ := by
    have := lt_of_le_of_lt (le_max_right (dist q.1 p.1) (dist q.2 p.2)) hdist
    rwa [Real.dist_eq] at this
  have hint_qp : IntervalIntegrable (fun s => K (s, q.2)) volume 0 p.1 :=
    (hK.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => ⟨hs, hq.2⟩)).intervalIntegrable_of_Icc zero_le_one |>.mono_set
      (by rw [uIcc_of_le hp.1.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hp.1.2)
  have hint_p : IntervalIntegrable (fun s => K (s, p.2)) volume 0 p.1 :=
    (hK.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => ⟨hs, hp.2⟩)).intervalIntegrable_of_Icc zero_le_one |>.mono_set
      (by rw [uIcc_of_le hp.1.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hp.1.2)
  have hint_pq : IntervalIntegrable (fun s => K (s, q.2)) volume p.1 q.1 :=
    (hK.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => ⟨hs, hq.2⟩)).intervalIntegrable_of_Icc zero_le_one |>.mono_set
      (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hp.1 hq.1)
  have hsplit : (∫ s in (0 : ℝ)..q.1, K (s, q.2)) - (∫ s in (0 : ℝ)..p.1, K (s, p.2)) =
      (∫ s in p.1..q.1, K (s, q.2)) + (∫ s in (0 : ℝ)..p.1, (K (s, q.2) - K (s, p.2))) := by
    rw [intervalIntegral.integral_sub hint_qp hint_p]
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_qp hint_pq
    linarith
  rw [Real.dist_eq, hsplit]
  have h1 : |∫ s in p.1..q.1, K (s, q.2)| ≤ M * |q.1 - p.1| := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (f := fun s => K (s, q.2)) (a := p.1) (b := q.1)
      (fun s hs => hM (s, q.2) ⟨uIcc_subset_Icc hp.1 hq.1 (uIoc_subset_uIcc hs), hq.2⟩)
    simpa [Real.norm_eq_abs] using hb
  have h2 : |∫ s in (0 : ℝ)..p.1, (K (s, q.2) - K (s, p.2))| ≤ (ε / 2) * |p.1 - 0| := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
      (f := fun s => K (s, q.2) - K (s, p.2)) (a := 0) (b := p.1) (fun s hs => by
        rw [uIoc_of_le hp.1.1] at hs
        have hsI : s ∈ I01 := ⟨hs.1.le, le_trans hs.2 hp.1.2⟩
        have hd : dist (s, q.2) (s, p.2) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact lt_of_lt_of_le hdist2 (min_le_left _ _)
        have := hKδ (s, q.2) ⟨hsI, hq.2⟩ (s, p.2) ⟨hsI, hp.2⟩ hd
        rw [Real.dist_eq] at this
        simpa [Real.norm_eq_abs] using this.le)
    simpa [Real.norm_eq_abs] using hb
  have hp1_le : |p.1 - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg hp.1.1]; exact hp.1.2
  have h1' : M * |q.1 - p.1| < ε / 2 := by
    have hlt1 : |q.1 - p.1| < ε / (2 * (M + 1)) := lt_of_lt_of_le hdist1 (min_le_right _ _)
    have hlt2 : M * |q.1 - p.1| ≤ (M + 1) * |q.1 - p.1| := by nlinarith [abs_nonneg (q.1 - p.1)]
    have hlt3 : (M + 1) * |q.1 - p.1| < (M + 1) * (ε / (2 * (M + 1))) :=
      mul_lt_mul_of_pos_left hlt1 (by linarith)
    have h4 : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by field_simp
    linarith
  have h2' : (ε / 2) * |p.1 - 0| ≤ ε / 2 := by nlinarith
  calc |((∫ s in p.1..q.1, K (s, q.2)) + ∫ s in (0 : ℝ)..p.1, (K (s, q.2) - K (s, p.2)))|
      ≤ |∫ s in p.1..q.1, K (s, q.2)| + |∫ s in (0 : ℝ)..p.1, (K (s, q.2) - K (s, p.2))| :=
        abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- Joint continuity of `(t, x) ↦ ∫_0^x K(t, y) dy` for `K` continuous on `Q01`. -/
lemma continuousOn_integral_snd {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K Q01) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ y in (0 : ℝ)..p.2, K (p.1, y)) Q01 := by
  have hK' : ContinuousOn (fun p : ℝ × ℝ => K (p.2, p.1)) Q01 :=
    hK.comp continuous_swap.continuousOn (fun (p : ℝ × ℝ) hp => ⟨hp.2, hp.1⟩)
  have hc := continuousOn_integral_fst hK'
  exact hc.comp continuous_swap.continuousOn (fun (p : ℝ × ℝ) hp => ⟨hp.2, hp.1⟩)

/-- Leibniz differentiation under the integral sign on `[0, 1]`. -/
lemma hasDerivWithinAt_integral_param {F Ft : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F Q01) (hFt : ContinuousOn Ft Q01)
    (hderiv : ∀ x ∈ I01, ∀ t ∈ I01, HasDerivWithinAt (fun s => F (s, x)) (Ft (t, x)) I01 t)
    {a b : ℝ} (ha : a ∈ I01) (hb : b ∈ I01) {t : ℝ} (ht : t ∈ I01) :
    HasDerivWithinAt (fun s => ∫ x in a..b, F (s, x)) (∫ x in a..b, Ft (t, x)) I01 t := by
  have huc : UniformContinuousOn Ft Q01 := isCompact_Q01.uniformContinuousOn_of_continuous hFt
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hFtδ⟩ := Metric.uniformContinuousOn_iff.mp huc c hc
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ), self_mem_nhdsWithin] with s hs_ball hsI
  have hs_dist : |s - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs_ball
  have hsub_ab : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb
  have hiFs : IntervalIntegrable (fun x => F (s, x)) volume a b :=
    ((hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨hsI, hx⟩)).intervalIntegrable_of_Icc zero_le_one).mono_set hsub_ab
  have hiFt0 : IntervalIntegrable (fun x => F (t, x)) volume a b :=
    ((hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨ht, hx⟩)).intervalIntegrable_of_Icc zero_le_one).mono_set hsub_ab
  have hiFtd : IntervalIntegrable (fun x => Ft (t, x)) volume a b :=
    ((hFt.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨ht, hx⟩)).intervalIntegrable_of_Icc zero_le_one).mono_set hsub_ab
  have hcomb : (∫ x in a..b, F (s, x)) - (∫ x in a..b, F (t, x)) -
      (s - t) * (∫ x in a..b, Ft (t, x)) =
      ∫ x in a..b, (F (s, x) - F (t, x) - (s - t) * Ft (t, x)) := by
    rw [intervalIntegral.integral_sub (hiFs.sub hiFt0) (hiFtd.const_mul (s - t)),
        intervalIntegral.integral_sub hiFs hiFt0, intervalIntegral.integral_const_mul]
  have hpt : ∀ x ∈ uIoc a b, ‖F (s, x) - F (t, x) - (s - t) * Ft (t, x)‖ ≤ c * |s - t| := by
    intro x hx
    have hxI : x ∈ I01 := uIcc_subset_Icc ha hb (uIoc_subset_uIcc hx)
    have hFtx : ContinuousOn (fun r => Ft (r, x)) I01 :=
      hFt.comp (continuousOn_id.prodMk continuousOn_const) (fun r hr => ⟨hr, hxI⟩)
    have hftc := integral_eq_sub_of_hasDerivWithinAt_I01 (hderiv x hxI) hFtx ht hsI
    have hsub_ts : uIcc t s ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ht hsI
    have hconst : ∫ _r in t..s, Ft (t, x) = (s - t) * Ft (t, x) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff : F (s, x) - F (t, x) - (s - t) * Ft (t, x) =
        ∫ r in t..s, (Ft (r, x) - Ft (t, x)) := by
      rw [intervalIntegral.integral_sub
        ((hFtx.intervalIntegrable_of_Icc zero_le_one).mono_set hsub_ts)
        intervalIntegrable_const, hftc, hconst]
    rw [hdiff]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    have hrI : r ∈ I01 := uIcc_subset_Icc ht hsI (uIoc_subset_uIcc hr)
    have hr_dist : |r - t| ≤ |s - t| := by
      have hr' := uIoc_subset_uIcc hr
      rcases le_total t s with hts | hst
      · rw [uIcc_of_le hts] at hr'
        rw [abs_of_nonneg (sub_nonneg.mpr hr'.1), abs_of_nonneg (sub_nonneg.mpr hts)]
        linarith [hr'.2]
      · rw [uIcc_comm, uIcc_of_le hst] at hr'
        rw [abs_of_nonpos (sub_nonpos.mpr hr'.2), abs_of_nonpos (sub_nonpos.mpr hst)]
        linarith [hr'.1]
    have hdp : dist (r, x) (t, x) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      exact lt_of_le_of_lt hr_dist hs_dist
    have hbd := hFtδ (r, x) ⟨hrI, hxI⟩ (t, x) ⟨ht, hxI⟩ hdp
    rw [Real.dist_eq] at hbd
    simpa [Real.norm_eq_abs] using hbd.le
  have hab_le : |b - a| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [show (∫ x in a..b, F (s, x)) - (∫ x in a..b, F (t, x)) - (s - t) • (∫ x in a..b, Ft (t, x)) =
      (∫ x in a..b, F (s, x)) - (∫ x in a..b, F (t, x)) - (s - t) * (∫ x in a..b, Ft (t, x)) from rfl]
  rw [hcomb]
  have h1 : ‖∫ x in a..b, (F (s, x) - F (t, x) - (s - t) * Ft (t, x))‖ ≤ c * |s - t| * |b - a| := hnorm
  have h2 : c * |s - t| * |b - a| ≤ c * |s - t| := by
    have hcs : 0 ≤ c * |s - t| := mul_nonneg hc.le (abs_nonneg _)
    nlinarith
  simpa [Real.norm_eq_abs] using le_trans h1 h2

/-- Reversing `t ↦ 1 - t` preserves `AbsolutelyContinuousOnInterval` on `[0, 1]`. -/
lemma ac_comp_one_sub {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 1) :
    AbsolutelyContinuousOnInterval (fun s => g (1 - s)) 0 1 := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hg ε hε
  refine ⟨δ, hδ, fun ⟨n, I⟩ hdisj hsum => ?_⟩
  let J : ℕ → ℝ × ℝ := fun i => (1 - (I i).2, 1 - (I i).1)
  have hJ_disj : (n, J) ∈ AbsolutelyContinuousOnInterval.disjWithin (0 : ℝ) 1 := by
    rcases hdisj with ⟨hsub, hpd⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      have hIi := hsub i hi
      rw [uIcc_of_le zero_le_one] at hIi ⊢
      exact ⟨⟨by linarith [hIi.2.2], by linarith [hIi.2.1]⟩,
             ⟨by linarith [hIi.1.2], by linarith [hIi.1.1]⟩⟩
    · intro i hi j hj hij
      have hdis : Disjoint (uIoc (I i).1 (I i).2) (uIoc (I j).1 (I j).2) := hpd hi hj hij
      change Disjoint (uIoc (1 - (I i).2) (1 - (I i).1)) (uIoc (1 - (I j).2) (1 - (I j).1))
      rw [Set.disjoint_left] at hdis ⊢
      intro y hyi hyj
      simp only [uIoc, mem_Ioc] at hyi hyj
      have hmi : min (1 - (I i).2) (1 - (I i).1) = 1 - max (I i).1 (I i).2 := by
        rcases le_total (I i).1 (I i).2 with h | h
        · rw [max_eq_right h, min_eq_left (by linarith)]
        · rw [max_eq_left h, min_eq_right (by linarith)]
      have hMi : max (1 - (I i).2) (1 - (I i).1) = 1 - min (I i).1 (I i).2 := by
        rcases le_total (I i).1 (I i).2 with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]
        · rw [min_eq_right h, max_eq_left (by linarith)]
      have hmj : min (1 - (I j).2) (1 - (I j).1) = 1 - max (I j).1 (I j).2 := by
        rcases le_total (I j).1 (I j).2 with h | h
        · rw [max_eq_right h, min_eq_left (by linarith)]
        · rw [max_eq_left h, min_eq_right (by linarith)]
      have hMj : max (1 - (I j).2) (1 - (I j).1) = 1 - min (I j).1 (I j).2 := by
        rcases le_total (I j).1 (I j).2 with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]
        · rw [min_eq_right h, max_eq_left (by linarith)]
      rw [hmi, hMi] at hyi
      rw [hmj, hMj] at hyj
      -- Now `min_i ≤ 1 - y < max_i` and `min_j ≤ 1 - y < max_j`, so `min(max_i, max_j) ∈ uIoc i ∩ uIoc j`!
      let z := min (max (I i).1 (I i).2) (max (I j).1 (I j).2)
      have hzi : z ∈ uIoc (I i).1 (I i).2 := by
        simp only [uIoc, mem_Ioc, z, lt_min_iff]
        exact ⟨⟨by linarith [hyi.1, hyi.2], by linarith [hyi.2, hyj.1]⟩, min_le_left _ _⟩
      have hzj : z ∈ uIoc (I j).1 (I j).2 := by
        simp only [uIoc, mem_Ioc, z, lt_min_iff]
        exact ⟨⟨by linarith [hyj.2, hyi.1], by linarith [hyj.1, hyj.2]⟩, min_le_right _ _⟩
      exact hdis hzi hzj
  have hJ_sum : ∑ i ∈ Finset.range n, dist (J i).1 (J i).2 < δ := by
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [J, Real.dist_eq]
    rw [show (1 - (I i).2) - (1 - (I i).1) = (I i).1 - (I i).2 by ring]
  have hres := h (n, J) hJ_disj hJ_sum
  convert hres using 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [J, dist_comm]

/-- Key 1D exponential approximate identity at a point of differentiability `s ∈ (0, 1)`:
`-(λ^2) * ∫_0^s exp(-λ(s - τ)) * (A τ - A s) dτ → d` as `λ → +∞` when `HasDerivAt A d s`. -/
lemma exp_approx_identity_deriv {A : ℝ → ℝ} {s d : ℝ}
    (hA : ContinuousOn A I01) (hs : s ∈ Ioo (0 : ℝ) 1) (hd : HasDerivAt A d s) :
    Tendsto (fun lam : ℝ => -(lam ^ 2) * ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * (A τ - A s))
      atTop (𝓝 d) := by
  have hs0 : 0 < s := hs.1
  have hs1 : s ≤ 1 := hs.2.le
  -- Explicit exact integral: lam^2 * ∫_0^s exp(-lam*(s-τ))*(s-τ) dτ = 1 - (1 + lam*s)*exp(-lam*s).
  have h_exact : ∀ lam : ℝ, 0 < lam →
      lam ^ 2 * ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * (s - τ) =
        1 - (1 + lam * s) * Real.exp (-lam * s) := by
    intro lam _
    let F : ℝ → ℝ := fun τ => (1 + lam * (s - τ)) * Real.exp (-lam * (s - τ))
    have hF : ∀ τ ∈ uIcc 0 s, HasDerivAt F (lam ^ 2 * (Real.exp (-lam * (s - τ)) * (s - τ))) τ := by
      intro τ _
      have hsub_d : HasDerivAt (fun τ : ℝ => s - τ) (-1) τ := (hasDerivAt_id τ).const_sub s
      have h1 : HasDerivAt (fun τ : ℝ => 1 + lam * (s - τ)) (-lam) τ := by
        simpa using (hsub_d.const_mul lam).const_add (1 : ℝ)
      have hlin : HasDerivAt (fun τ : ℝ => -lam * (s - τ)) lam τ := by
        simpa using hsub_d.const_mul (-lam)
      have h2 : HasDerivAt (fun τ : ℝ => Real.exp (-lam * (s - τ))) (Real.exp (-lam * (s - τ)) * lam) τ :=
        hlin.exp
      have hmul := h1.mul h2
      have hval : (-lam) * Real.exp (-lam * (s - τ)) + (1 + lam * (s - τ)) * (Real.exp (-lam * (s - τ)) * lam) =
          lam ^ 2 * (Real.exp (-lam * (s - τ)) * (s - τ)) := by ring
      rwa [hval] at hmul
    have hint : IntervalIntegrable (fun τ => lam ^ 2 * (Real.exp (-lam * (s - τ)) * (s - τ))) volume 0 s :=
      (Continuous.intervalIntegrable (by fun_prop) 0 s)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
    rw [intervalIntegral.integral_const_mul] at hftc
    rw [hftc]
    simp only [F, sub_self, mul_zero, add_zero, Real.exp_zero, one_mul, sub_zero]
  -- Show `d * (1 - (1 + lam*s)*exp(-lam*s)) → d`.
  have hmain_tendsto : Tendsto (fun lam : ℝ => d * (1 - (1 + lam * s) * Real.exp (-lam * s)))
      atTop (𝓝 d) := by
    have h_exp : Tendsto (fun lam : ℝ => (1 + lam * s) * Real.exp (-lam * s)) atTop (𝓝 0) := by
      have h_lin : Tendsto (fun lam : ℝ => lam * s) atTop atTop :=
        Tendsto.atTop_mul_const hs0 tendsto_id
      have h1 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero
      have h2 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h3 : Tendsto (fun u : ℝ => (1 + u) * Real.exp (-u)) atTop (𝓝 0) := by
        simpa [add_mul, one_mul] using h1.add h2
      exact (h3.comp h_lin).congr (fun lam => by simp [Function.comp_apply, neg_mul])
    have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub h_exp).const_mul d
    simpa using h1
  suffices hR : Tendsto (fun lam : ℝ =>
      (-(lam ^ 2) * ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * (A τ - A s)) -
      d * (1 - (1 + lam * s) * Real.exp (-lam * s))) atTop (𝓝 0) by
    simpa using hR.add hmain_tendsto
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont_rem : ContinuousOn (fun τ => A τ - A s - d * (τ - s)) I01 :=
    (hA.sub continuousOn_const).sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  obtain ⟨M1, hM1⟩ := isCompact_I01.exists_bound_of_continuousOn hcont_rem
  have hM1_0 : 0 ≤ M1 := le_trans (norm_nonneg _) (hM1 0 ⟨le_rfl, zero_le_one⟩)
  have hlo := (hasDerivAt_iff_isLittleO.mp hd).bound (show 0 < ε / 2 by linarith)
  rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨δ₀, hδ₀, hδ_bound⟩ := hlo
  let δ := min (s / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_lt_s : δ < s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_lt_δ0 : δ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have htail_zero : Tendsto (fun lam : ℝ => M1 * lam * Real.exp (-lam * δ)) atTop (𝓝 0) := by
    have h_lin : Tendsto (fun lam : ℝ => lam * δ) atTop atTop :=
      Tendsto.atTop_mul_const hδ_pos tendsto_id
    have h2 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h3 := (h2.comp h_lin).const_mul (M1 / δ)
    have h3' : Tendsto (fun lam : ℝ => M1 * lam * Real.exp (-lam * δ)) atTop (𝓝 (M1 / δ * 0)) := by
      refine h3.congr (fun lam => ?_)
      have hδne : δ ≠ 0 := hδ_pos.ne'
      simp only [Function.comp_apply, neg_mul]
      field_simp [hδne]
    simpa using h3'
  rw [Metric.tendsto_atTop] at htail_zero
  obtain ⟨L₀, hL₀⟩ := htail_zero (ε / 2) (by linarith)
  refine ⟨max L₀ 1, fun lam hlam => ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hlam)
  have hlam_L0 : L₀ ≤ lam := le_trans (le_max_left _ _) hlam
  rw [Real.dist_eq, sub_zero]
  have h_sub_s : uIcc 0 s ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hs0.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hs1
  have hcont_exp : ContinuousOn (fun τ : ℝ => Real.exp (-lam * (s - τ))) I01 :=
    (Continuous.continuousOn (by fun_prop))
  have hi_rem : IntervalIntegrable (fun τ => Real.exp (-lam * (s - τ)) * (A τ - A s - d * (τ - s))) volume 0 s :=
    ((hcont_exp.mul hcont_rem).intervalIntegrable_of_Icc zero_le_one).mono_set h_sub_s
  have hi_A : IntervalIntegrable (fun τ => Real.exp (-lam * (s - τ)) * (A τ - A s)) volume 0 s :=
    ((hcont_exp.mul (hA.sub continuousOn_const)).intervalIntegrable_of_Icc zero_le_one).mono_set h_sub_s
  have hi_lin : IntervalIntegrable (fun τ => Real.exp (-lam * (s - τ)) * (d * (τ - s))) volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) 0 s
  have hrew : (-(lam ^ 2) * ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * (A τ - A s)) -
      d * (1 - (1 + lam * s) * Real.exp (-lam * s)) =
      -(lam ^ 2) * ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * (A τ - A s - d * (τ - s)) := by
    rw [← h_exact lam hlam_pos]
    have h1 : ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * (A τ - A s - d * (τ - s)) =
        (∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * (A τ - A s)) -
        (∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * (d * (τ - s))) := by
      rw [← intervalIntegral.integral_sub hi_A hi_lin]
      apply intervalIntegral.integral_congr
      intro τ _; ring
    have h2 : ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * (d * (τ - s)) =
        -d * ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * (s - τ) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro τ _; ring
    rw [h1, h2]; ring
  rw [hrew, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hlam_pos)]
  have hsub1 : uIcc 0 (s - δ) ⊆ uIcc 0 s := by
    rw [uIcc_of_le (by linarith), uIcc_of_le hs0.le]; exact Icc_subset_Icc_right (by linarith)
  have hsub2 : uIcc (s - δ) s ⊆ uIcc 0 s := by
    rw [uIcc_of_le (by linarith), uIcc_of_le hs0.le]; exact Icc_subset_Icc_left (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi_rem.mono_set hsub1) (hi_rem.mono_set hsub2)]
  have hI1 : lam ^ 2 * |∫ τ in (0 : ℝ)..(s - δ), Real.exp (-lam * (s - τ)) * (A τ - A s - d * (τ - s))| ≤
      M1 * lam * Real.exp (-lam * δ) := by
    have hle : |∫ τ in (0 : ℝ)..(s - δ), Real.exp (-lam * (s - τ)) * (A τ - A s - d * (τ - s))| ≤
        ∫ τ in (0 : ℝ)..(s - δ), M1 * Real.exp (-lam * (s - τ)) := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := (0 : ℝ)) (b := s - δ) (by linarith)
        (f := fun τ => Real.exp (-lam * (s - τ)) * (A τ - A s - d * (τ - s)))
      refine le_trans h1 ?_
      apply intervalIntegral.integral_mono_on (by linarith)
        ((hi_rem.mono_set hsub1).abs) (Continuous.intervalIntegrable (by fun_prop) 0 (s - δ))
      intro τ hτ
      have hτI : τ ∈ I01 := ⟨hτ.1, by linarith [hτ.2]⟩
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hbd := hM1 τ hτI
      rw [Real.norm_eq_abs] at hbd
      nlinarith [Real.exp_pos (-lam * (s - τ))]
    have hexp_int : ∫ τ in (0 : ℝ)..(s - δ), M1 * Real.exp (-lam * (s - τ)) =
        (M1 / lam) * (Real.exp (-lam * δ) - Real.exp (-lam * s)) := by
      let G : ℝ → ℝ := fun τ => (M1 / lam) * Real.exp (-lam * (s - τ))
      have hG : ∀ τ ∈ uIcc 0 (s - δ), HasDerivAt G (M1 * Real.exp (-lam * (s - τ))) τ := by
        intro τ _
        have hsub_d : HasDerivAt (fun τ : ℝ => s - τ) (-1) τ := (hasDerivAt_id τ).const_sub s
        have hlin : HasDerivAt (fun τ : ℝ => -lam * (s - τ)) lam τ := by
          simpa using hsub_d.const_mul (-lam)
        have h := (hlin.exp).const_mul (M1 / lam)
        have hval : (M1 / lam) * (Real.exp (-lam * (s - τ)) * lam) = M1 * Real.exp (-lam * (s - τ)) := by
          field_simp [hlam_pos.ne']
        rwa [hval] at h
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        (Continuous.intervalIntegrable (by fun_prop) 0 (s - δ))
      rw [hftc]
      simp only [G, sub_sub_cancel, sub_zero]
      ring
    rw [hexp_int] at hle
    have hpos_e : 0 < Real.exp (-lam * s) := Real.exp_pos _
    have hstep : lam ^ 2 * ((M1 / lam) * (Real.exp (-lam * δ) - Real.exp (-lam * s))) ≤
        M1 * lam * Real.exp (-lam * δ) := by
      have hne : lam ≠ 0 := hlam_pos.ne'
      have : lam ^ 2 * ((M1 / lam) * (Real.exp (-lam * δ) - Real.exp (-lam * s))) =
          M1 * lam * Real.exp (-lam * δ) - M1 * lam * Real.exp (-lam * s) := by field_simp [hne]
      rw [this]
      nlinarith [mul_nonneg hM1_0 hlam_pos.le]
    exact le_trans (mul_le_mul_of_nonneg_left hle (sq_nonneg lam)) hstep
  have hI2 : lam ^ 2 * |∫ τ in (s - δ)..s, Real.exp (-lam * (s - τ)) * (A τ - A s - d * (τ - s))| ≤ ε / 2 := by
    have hle : |∫ τ in (s - δ)..s, Real.exp (-lam * (s - τ)) * (A τ - A s - d * (τ - s))| ≤
        ∫ τ in (s - δ)..s, (ε / 2) * (Real.exp (-lam * (s - τ)) * (s - τ)) := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := s - δ) (b := s) (by linarith)
        (f := fun τ => Real.exp (-lam * (s - τ)) * (A τ - A s - d * (τ - s)))
      refine le_trans h1 ?_
      apply intervalIntegral.integral_mono_on (by linarith)
        ((hi_rem.mono_set hsub2).abs) (Continuous.intervalIntegrable (by fun_prop) (s - δ) s)
      intro τ hτ
      have hdist : dist τ s < δ₀ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hτ.2])]
        linarith [hτ.1]
      have hbd := hδ_bound hdist
      simp only [Real.norm_eq_abs, smul_eq_mul] at hbd
      rw [abs_of_nonpos (a := τ - s) (by linarith [hτ.2])] at hbd
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hbd' : |A τ - A s - d * (τ - s)| ≤ (ε / 2) * (s - τ) := by
        rw [show (τ - s) * d = d * (τ - s) by ring, show -(τ - s) = s - τ by ring] at hbd
        exact hbd
      nlinarith [Real.exp_pos (-lam * (s - τ))]
    have hle2 : ∫ τ in (s - δ)..s, (ε / 2) * (Real.exp (-lam * (s - τ)) * (s - τ)) ≤
        (ε / 2) * ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * (s - τ) := by
      rw [intervalIntegral.integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have hc_ker : Continuous (fun τ : ℝ => Real.exp (-lam * (s - τ)) * (s - τ)) := by fun_prop
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hc_ker.intervalIntegrable (μ := volume) 0 (s - δ)) (hc_ker.intervalIntegrable (μ := volume) (s - δ) s)
      have hnn : 0 ≤ ∫ τ in (0 : ℝ)..(s - δ), Real.exp (-lam * (s - τ)) * (s - τ) := by
        apply intervalIntegral.integral_nonneg (by linarith)
        intro τ hτ
        exact mul_nonneg (Real.exp_pos _).le (by linarith [hτ.2])
      linarith
    have hle3 : lam ^ 2 * ((ε / 2) * ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * (s - τ)) =
        (ε / 2) * (1 - (1 + lam * s) * Real.exp (-lam * s)) := by
      rw [← mul_left_comm, h_exact lam hlam_pos]
    have hle4 : (ε / 2) * (1 - (1 + lam * s) * Real.exp (-lam * s)) ≤ ε / 2 := by
      have hnn : 0 ≤ (1 + lam * s) * Real.exp (-lam * s) :=
        mul_nonneg (by nlinarith) (Real.exp_pos _).le
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans hle hle2) (sq_nonneg lam)) (by linarith)
  have htail_lt : M1 * lam * Real.exp (-lam * δ) < ε / 2 := by
    have h := hL₀ lam hlam_L0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg hM1_0 hlam_pos.le) (Real.exp_pos _).le)] at h
    exact h
  calc lam ^ 2 * |(∫ τ in (0 : ℝ)..(s - δ), Real.exp (-lam * (s - τ)) * (A τ - A s - d * (τ - s))) +
        ∫ τ in (s - δ)..s, Real.exp (-lam * (s - τ)) * (A τ - A s - d * (τ - s))|
      ≤ lam ^ 2 * (|∫ τ in (0 : ℝ)..(s - δ), Real.exp (-lam * (s - τ)) * (A τ - A s - d * (τ - s))| +
        |∫ τ in (s - δ)..s, Real.exp (-lam * (s - τ)) * (A τ - A s - d * (τ - s))|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg lam)
    _ = lam ^ 2 * |∫ τ in (0 : ℝ)..(s - δ), Real.exp (-lam * (s - τ)) * (A τ - A s - d * (τ - s))| +
        lam ^ 2 * |∫ τ in (s - δ)..s, Real.exp (-lam * (s - τ)) * (A τ - A s - d * (τ - s))| := by ring
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-! ## Section 2: `ContDiffOn` for Smooth Series on Convex `Q01` -/

/-- Derivative of a uniformly convergent series of differentiable functions on convex `Q01`. -/
lemma hasFDerivWithinAt_tsum_Q01 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℕ → ℝ × ℝ → E} {F' : ℕ → ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] E)} {v : ℕ → ℝ}
    (hv : Summable v)
    (hF : ∀ n, ∀ p ∈ Q01, HasFDerivWithinAt (F n) (F' n p) Q01 p)
    (hbound : ∀ n, ∀ p ∈ Q01, ‖F' n p‖ ≤ v n)
    (hsum : ∀ p ∈ Q01, Summable (fun n => F n p))
    {p : ℝ × ℝ} (hp : p ∈ Q01) :
    HasFDerivWithinAt (fun q => ∑' n, F n q) (∑' n, F' n p) Q01 p := by
  have hv_nn : ∀ n, 0 ≤ v n := fun n => le_trans (norm_nonneg _) (hbound n p hp)
  have hsum' : Summable (fun n => F' n p) :=
    Summable.of_norm_bounded hv (fun n => hbound n p hp)
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hhasSum : HasSum v (∑' n, v n) := hv.hasSum
  have hlim := (Metric.tendsto_atTop.mp hhasSum.tendsto_sum_nat) (c / 4) (by linarith)
  obtain ⟨N, hN⟩ := hlim
  let C : Set ℕ := ((Finset.range N : Set ℕ)ᶜ)
  have htail_bound : ∑' n : C, v n.1 ≤ c / 4 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, abs_of_nonpos] at h1
    · have hsum_split := hv.sum_add_tsum_compl (s := Finset.range N)
      change ∑ x ∈ Finset.range N, v x + ∑' n : C, v n.1 = ∑' x, v x at hsum_split
      linarith
    · have := hv.sum_le_tsum (Finset.range N) (fun k _ => hv_nn k)
      linarith
  have hfin : HasFDerivWithinAt (fun q => ∑ n ∈ Finset.range N, F n q)
      (∑ n ∈ Finset.range N, F' n p) Q01 p :=
    HasFDerivWithinAt.fun_sum (u := Finset.range N) (fun n _ => hF n p hp)
  have hfin_lo := (hasFDerivWithinAt_iff_isLittleO.mp hfin).bound (show 0 < c / 2 by linarith)
  filter_upwards [hfin_lo, self_mem_nhdsWithin] with q hq_fin hqQ
  have hEq1 : (∑' n, F n q) - (∑' n, F n p) - (∑' n, F' n p) (q - p) =
      ((∑ n ∈ Finset.range N, F n q) - (∑ n ∈ Finset.range N, F n p) -
        (∑ n ∈ Finset.range N, F' n p) (q - p)) +
      ((∑' n : C, (F n.1 q - F n.1 p)) -
        (∑' n : C, F' n.1 p (q - p))) := by
    have hs1 : ∑ n ∈ Finset.range N, F n q + ∑' n : C, F n.1 q = ∑' n, F n q :=
      (hsum q hqQ).sum_add_tsum_compl (s := Finset.range N)
    have hs2 : ∑ n ∈ Finset.range N, F n p + ∑' n : C, F n.1 p = ∑' n, F n p :=
      (hsum p hp).sum_add_tsum_compl (s := Finset.range N)
    have hs3 : ∑ n ∈ Finset.range N, F' n p + ∑' n : C, F' n.1 p = ∑' n, F' n p :=
      hsum'.sum_add_tsum_compl (s := Finset.range N)
    have heval : (∑' n, F' n p) (q - p) =
        (∑ n ∈ Finset.range N, F' n p) (q - p) + ∑' n : C, F' n.1 p (q - p) := by
      rw [← hs3, add_apply]
      congr 1
      have hsub_sum : Summable (fun n : C => F' n.1 p) := hsum'.subtype C
      exact (ContinuousLinearMap.apply ℝ E (q - p)).map_tsum hsub_sum
    have hdiff_tsum : (∑' n : C, F n.1 q) - (∑' n : C, F n.1 p) =
        ∑' n : C, (F n.1 q - F n.1 p) :=
      ((hsum q hqQ).subtype C).tsum_sub ((hsum p hp).subtype C) |>.symm
    rw [← hs1, ← hs2, heval, ← hdiff_tsum]
    abel
  rw [hEq1]
  have hmvt : ∀ n : C, ‖F n.1 q - F n.1 p‖ ≤ v n.1 * ‖q - p‖ := fun n =>
    convex_Q01.norm_image_sub_le_of_norm_hasFDerivWithin_le (hF n.1) (hbound n.1) hp hqQ
  have hlin : ∀ n : C, ‖F' n.1 p (q - p)‖ ≤ v n.1 * ‖q - p‖ := fun n =>
    le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right (hbound n.1 p hp) (norm_nonneg _))
  have hv_sub : Summable (fun n : C => v n.1 * ‖q - p‖) :=
    (hv.subtype C).mul_right ‖q - p‖
  have hb1 : ‖∑' n : C, (F n.1 q - F n.1 p)‖ ≤ (c / 4) * ‖q - p‖ := by
    calc ‖∑' n : C, (F n.1 q - F n.1 p)‖
        ≤ ∑' n : C, ‖F n.1 q - F n.1 p‖ :=
          norm_tsum_le_tsum_norm (hv_sub.of_nonneg_of_le (fun _ => norm_nonneg _) hmvt)
      _ ≤ ∑' n : C, v n.1 * ‖q - p‖ :=
          (hv_sub.of_nonneg_of_le (fun _ => norm_nonneg _) hmvt).tsum_le_tsum hmvt hv_sub
      _ = (∑' n : C, v n.1) * ‖q - p‖ := tsum_mul_right
      _ ≤ (c / 4) * ‖q - p‖ := mul_le_mul_of_nonneg_right htail_bound (norm_nonneg _)
  have hb2 : ‖∑' n : C, F' n.1 p (q - p)‖ ≤ (c / 4) * ‖q - p‖ := by
    calc ‖∑' n : C, F' n.1 p (q - p)‖
        ≤ ∑' n : C, ‖F' n.1 p (q - p)‖ :=
          norm_tsum_le_tsum_norm (hv_sub.of_nonneg_of_le (fun _ => norm_nonneg _) hlin)
      _ ≤ ∑' n : C, v n.1 * ‖q - p‖ :=
          (hv_sub.of_nonneg_of_le (fun _ => norm_nonneg _) hlin).tsum_le_tsum hlin hv_sub
      _ = (∑' n : C, v n.1) * ‖q - p‖ := tsum_mul_right
      _ ≤ (c / 4) * ‖q - p‖ := mul_le_mul_of_nonneg_right htail_bound (norm_nonneg _)
  have htri1 := norm_add_le ((∑ n ∈ Finset.range N, F n q) - (∑ n ∈ Finset.range N, F n p) -
      (∑ n ∈ Finset.range N, F' n p) (q - p))
      ((∑' n : C, (F n.1 q - F n.1 p)) - (∑' n : C, F' n.1 p (q - p)))
  have htri2 := norm_sub_le (∑' n : C, (F n.1 q - F n.1 p)) (∑' n : C, F' n.1 p (q - p))
  linarith

/-- Uniformly convergent series of `C^N` functions on `Q01` is `C^N` on `Q01`. -/
lemma contDiffOn_tsum_Q01 {f : ℕ → ℝ × ℝ → ℝ} {v : ℕ → ℕ → ℝ} {N : ℕ}
    (hf : ∀ n, ContDiffOn ℝ (N : ℕ∞) (f n) Q01)
    (hv : ∀ k ≤ N, Summable (v k))
    (hbound : ∀ k ≤ N, ∀ n, ∀ p ∈ Q01, ‖iteratedFDerivWithin ℝ k (f n) Q01 p‖ ≤ v k n) :
    ContDiffOn ℝ (N : ℕ∞) (fun p => ∑' n, f n p) Q01 := by
  have h_eq : ∀ k ≤ N, ∀ p ∈ Q01,
      iteratedFDerivWithin ℝ k (fun q => ∑' n, f n q) Q01 p =
        ∑' n, iteratedFDerivWithin ℝ k (f n) Q01 p := by
    intro k
    induction k with
    | zero =>
      intro _ p hp
      simp_rw [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply]
      exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ).symm.toContinuousLinearEquiv.map_tsum
    | succ k ih =>
      intro hkN p hp
      have hk_lt : k < N := Nat.lt_of_succ_le hkN
      have hih := ih hk_lt.le
      have hstep : ∀ n, ∀ q ∈ Q01,
          HasFDerivWithinAt (iteratedFDerivWithin ℝ k (f n) Q01)
            (fderivWithin ℝ (iteratedFDerivWithin ℝ k (f n) Q01) Q01 q) Q01 q := by
        intro n q hq
        exact (((hf n).differentiableOn_iteratedFDerivWithin (by exact_mod_cast hk_lt) hUQ) q hq).hasFDerivWithinAt
      have hbd_step : ∀ n, ∀ q ∈ Q01,
          ‖fderivWithin ℝ (iteratedFDerivWithin ℝ k (f n) Q01) Q01 q‖ ≤ v (k + 1) n := by
        intro n q hq
        have hfd_eq := congrFun (fderivWithin_iteratedFDerivWithin (𝕜 := ℝ) (f := f n) (s := Q01) (n := k)) q
        rw [hfd_eq, Function.comp_apply, LinearIsometryEquiv.norm_map]
        exact hbound (k + 1) hkN n q hq
      have hsum_k : ∀ q ∈ Q01, Summable (fun n => iteratedFDerivWithin ℝ k (f n) Q01 q) :=
        fun q hq => Summable.of_norm_bounded (hv k hk_lt.le) (fun n => hbound k hk_lt.le n q hq)
      have hfd := hasFDerivWithinAt_tsum_Q01 (hv (k + 1) hkN) hstep hbd_step hsum_k hp
      have hfd' : HasFDerivWithinAt (iteratedFDerivWithin ℝ k (fun q => ∑' n, f n q) Q01)
          (∑' n, fderivWithin ℝ (iteratedFDerivWithin ℝ k (f n) Q01) Q01 p) Q01 p :=
        hfd.congr (fun q hq => hih q hq) (hih p hp)
      have hfderiv_eq : fderivWithin ℝ (iteratedFDerivWithin ℝ k (fun q => ∑' n, f n q) Q01) Q01 p =
          ∑' n, fderivWithin ℝ (iteratedFDerivWithin ℝ k (f n) Q01) Q01 p :=
        hfd'.fderivWithin (hUQ p hp)
      simp_rw [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply]
      rw [hfderiv_eq]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℝ).symm.toContinuousLinearEquiv.map_tsum
  rw [contDiffOn_iff_continuousOn_differentiableOn hUQ]
  constructor
  · intro m hm
    have hmN : m ≤ N := by exact_mod_cast hm
    have hcont_tsum : ContinuousOn (fun p => ∑' n, iteratedFDerivWithin ℝ m (f n) Q01 p) Q01 := by
      have hcu : Continuous (fun p : Q01 => ∑' n, iteratedFDerivWithin ℝ m (f n) Q01 p.1) := by
        apply continuous_tsum (u := v m)
        · intro n
          exact continuousOn_iff_continuous_domRestrict.mp
            ((hf n).continuousOn_iteratedFDerivWithin (by exact_mod_cast hmN) hUQ)
        · exact hv m hmN
        · intro n p
          exact hbound m hmN n p.1 p.2
      exact continuousOn_iff_continuous_domRestrict.mpr hcu
    exact hcont_tsum.congr (fun p hp => h_eq m hmN p hp)
  · intro m hm
    have hmN : m < N := by exact_mod_cast hm
    intro p hp
    have hstep : ∀ n, ∀ q ∈ Q01,
        HasFDerivWithinAt (iteratedFDerivWithin ℝ m (f n) Q01)
          (fderivWithin ℝ (iteratedFDerivWithin ℝ m (f n) Q01) Q01 q) Q01 q := by
      intro n q hq
      exact (((hf n).differentiableOn_iteratedFDerivWithin (by exact_mod_cast hmN) hUQ) q hq).hasFDerivWithinAt
    have hbd_step : ∀ n, ∀ q ∈ Q01,
        ‖fderivWithin ℝ (iteratedFDerivWithin ℝ m (f n) Q01) Q01 q‖ ≤ v (m + 1) n := by
      intro n q hq
      have hfd_eq := congrFun (fderivWithin_iteratedFDerivWithin (𝕜 := ℝ) (f := f n) (s := Q01) (n := m)) q
      rw [hfd_eq, Function.comp_apply, LinearIsometryEquiv.norm_map]
      exact hbound (m + 1) hmN n q hq
    have hsum_m : ∀ q ∈ Q01, Summable (fun n => iteratedFDerivWithin ℝ m (f n) Q01 q) :=
      fun q hq => Summable.of_norm_bounded (hv m hmN.le) (fun n => hbound m hmN.le n q hq)
    have hfd := hasFDerivWithinAt_tsum_Q01 (hv (m + 1) hmN) hstep hbd_step hsum_m hp
    exact (hfd.congr (fun q hq => h_eq m hmN.le q hq) (h_eq m hmN.le p hp)).differentiableWithinAt

/-! ## Section 3: Exact Fourier Sine Inversion on `[0, 1]` via `AddCircle 2` -/

/-- Split a summable `ℤ`-indexed series into its `ℕ` and `-ℕ` parts (subtracting the doubled `0` term). -/
lemma tsum_int_split {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℤ → E}
    (hf : Summable f) :
    ∑' k : ℤ, f k = (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (-(n : ℤ))) - f 0 := by
  have hpos : Summable (fun n : ℕ => f (n : ℤ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hf).1
  have hneg : Summable (fun n : ℕ => f (-(n : ℤ))) :=
    (summable_int_iff_summable_nat_and_neg.mp hf).2
  have hneg_succ : Summable (fun n : ℕ => f (-(n + 1 : ℕ))) := by
    have := (summable_nat_add_iff (f := fun n : ℕ => f (-(n : ℤ))) 1).mpr hneg
    simpa [Int.negSucc_eq] using this
  -- Partition `ℤ` into `{k // 0 ≤ k}` and `{k // ¬ 0 ≤ k}`.
  let S : Set ℤ := {k : ℤ | 0 ≤ k}
  have hsplit : ∑' k : ℤ, f k = (∑' k : S, f k.1) + (∑' k : (Sᶜ : Set ℤ), f k.1) :=
    ((hf.subtype S).tsum_add_tsum_compl (hf.subtype Sᶜ)).symm
  let e1 : ℕ ≃ S :=
    { toFun := fun n => ⟨(n : ℤ), Int.natCast_nonneg n⟩
      invFun := fun k => k.1.toNat
      left_inv := fun n => Int.toNat_natCast n
      right_inv := fun k => Subtype.ext (Int.toNat_of_nonneg k.2) }
  let e2 : ℕ ≃ (Sᶜ : Set ℤ) :=
    { toFun := fun n => ⟨-((n + 1 : ℕ) : ℤ), by simp [S]; omega⟩
      invFun := fun k => (-k.1 - 1).toNat
      left_inv := fun n => by dsimp; omega
      right_inv := fun k => by
        apply Subtype.ext
        have hk : k.1 < 0 := by
          have := k.2; simp only [S, mem_compl_iff, Set.mem_ofPred_eq, not_le] at this; exact this
        dsimp; omega }
  have h1 : ∑' k : S, f k.1 = ∑' n : ℕ, f (n : ℤ) := (Equiv.tsum_eq e1 (fun k : S => f k.1)).symm
  have h2 : ∑' k : (Sᶜ : Set ℤ), f k.1 = ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) :=
    (Equiv.tsum_eq e2 (fun k : (Sᶜ : Set ℤ) => f k.1)).symm
  have h3 : ∑' n : ℕ, f (-(n : ℤ)) = f 0 + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
    have := hneg.tsum_eq_zero_add
    simpa using this
  rw [hsplit, h1, h2]
  have : ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) = (∑' n : ℕ, f (-(n : ℤ))) - f 0 :=
    eq_sub_of_add_eq' h3.symm
  rw [this]
  abel

/-- Any `φ : ℝ → ℝ` continuous on `[0, 1]` with `φ 0 = 0`, `φ 1 = 0`, and summable Fourier sine
coefficients `d n = 2 * ∫_0^1 φ x * sin(nπx) dx` equals its Fourier sine series everywhere on `[0, 1]`. -/
lemma fourier_sine_eq {φ : ℝ → ℝ} {d : ℕ → ℝ}
    (hφ : ContinuousOn φ I01) (h0 : φ 0 = 0) (h1 : φ 1 = 0)
    (hd : ∀ n : ℕ, 1 ≤ n → d n = 2 * ∫ x in (0 : ℝ)..1, φ x * Real.sin ((n : ℝ) * Real.pi * x))
    (hsum : Summable (fun n : ℕ => ‖d n‖)) :
    ∀ x ∈ I01, φ x = ∑' n : ℕ, if n = 0 then 0 else d n * Real.sin ((n : ℝ) * Real.pi * x) := by
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  let ψ : ℝ → ℂ := fun x => if 0 ≤ x then (φ x : ℂ) else (-(φ (-x)) : ℂ)
  have hψ_cont : ContinuousOn ψ (Icc (-1 : ℝ) 1) := by
    have hpos : ContinuousOn ψ (Icc (0 : ℝ) 1) := by
      refine (Complex.continuous_ofReal.comp_continuousOn hφ).congr (fun x hx => ?_)
      simp [ψ, hx.1]
    have hneg : ContinuousOn ψ (Icc (-1 : ℝ) 0) := by
      have hneg_r : ContinuousOn (fun x : ℝ => -(φ (-x))) (Icc (-1 : ℝ) 0) :=
        (hφ.comp continuousOn_neg (fun (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 0) =>
          ⟨by linarith [hx.2], by linarith [hx.1]⟩)).neg
      have hc : ContinuousOn (fun x : ℝ => (-(φ (-x)) : ℂ)) (Icc (-1 : ℝ) 0) :=
        (Complex.continuous_ofReal.comp_continuousOn hneg_r).congr (fun x _ => by simp)
      refine hc.congr (fun x hx => ?_)
      by_cases hx0 : 0 ≤ x
      · have hxeq : x = 0 := le_antisymm hx.2 hx0
        simp [ψ, hxeq, h0]
      · simp [ψ, hx0]
    have hunion : Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 0 ∪ Icc (0 : ℝ) 1 := by
      ext x; simp only [mem_Icc, mem_union]; constructor <;> intro hx
      · rcases le_total x 0 with h | h
        · left; exact ⟨hx.1, h⟩
        · right; exact ⟨h, hx.2⟩
      · rcases hx with h | h <;> constructor <;> linarith [h.1, h.2]
    rw [hunion]
    exact ContinuousOn.union_of_isClosed hneg hpos isClosed_Icc isClosed_Icc
  have hψ_end : ψ (-1) = ψ (-1 + 2) := by
    have h1' : (-1 : ℝ) + 2 = 1 := by norm_num
    rw [h1']
    simp [ψ, h1]
  let F : C(AddCircle (2 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (2 : ℝ) (-1) ψ,
      AddCircle.liftIco_continuous hψ_end (by rwa [show (-1 : ℝ) + 2 = 1 by norm_num])⟩
  have hcoeff : ∀ k : ℤ, fourierCoeff F k =
      if k = 0 then 0 else
      if 0 < k then -(Complex.I / 2) * (d k.natAbs : ℂ) else
      (Complex.I / 2) * (d k.natAbs : ℂ) := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral F k (-1 : ℝ)]
    have h2 : (-1 : ℝ) + 2 = 1 := by norm_num
    rw [h2]
    have hcongr : ∫ x in (-1 : ℝ)..1, @fourier (2 : ℝ) (-k) (x : AddCircle (2 : ℝ)) • F x =
        ∫ x in (-1 : ℝ)..1, Complex.exp (-(Complex.I * ((k : ℝ) * Real.pi * x))) * ψ x := by
      apply intervalIntegral.integral_congr_ae
      have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hne1] with x hx1 hx_mem
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx_mem
      have hxIco : x ∈ Ico (-1 : ℝ) (-1 + 2) := ⟨hx_mem.1.le, by linarith [lt_of_le_of_ne hx_mem.2 hx1]⟩
      have hFx : F (x : AddCircle (2 : ℝ)) = ψ x := by
        change AddCircle.liftIco (2 : ℝ) (-1) ψ ↑x = ψ x
        exact AddCircle.liftIco_coe_apply hxIco
      rw [hFx, smul_eq_mul, fourier_coe_apply]
      congr 2
      push_cast
      ring
    rw [hcongr]
    have hi_neg : IntervalIntegrable (fun x : ℝ => Complex.exp (-(Complex.I * ((k : ℝ) * Real.pi * x))) * ψ x) volume (-1) 0 :=
      (((Continuous.continuousOn (by fun_prop)).mul hψ_cont).intervalIntegrable_of_Icc (by norm_num)).mono_set
        (by rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact Icc_subset_Icc_right (by norm_num))
    have hi_pos : IntervalIntegrable (fun x : ℝ => Complex.exp (-(Complex.I * ((k : ℝ) * Real.pi * x))) * ψ x) volume 0 1 :=
      (((Continuous.continuousOn (by fun_prop)).mul hψ_cont).intervalIntegrable_of_Icc (by norm_num)).mono_set
        (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact Icc_subset_Icc_left (by norm_num))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_neg hi_pos]
    have hneg_eq : ∫ x in (-1 : ℝ)..0, Complex.exp (-(Complex.I * ((k : ℝ) * Real.pi * x))) * ψ x =
        ∫ x in (0 : ℝ)..1, -(Complex.exp (Complex.I * ((k : ℝ) * Real.pi * x)) * (φ x : ℂ)) := by
      have hsub := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
        (f := fun x : ℝ => Complex.exp (-(Complex.I * ((k : ℝ) * Real.pi * x))) * ψ x)
      rw [neg_zero] at hsub
      rw [← hsub]
      apply intervalIntegral.integral_congr_ae
      have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hne0] with x hx0 hxm
      rw [uIoc_of_le zero_le_one] at hxm
      have hx_pos : 0 < x := hxm.1
      have hneg_lt : ¬ (0 ≤ -x) := by linarith
      simp only [ψ, hneg_lt, ↓reduceIte, neg_neg, Complex.ofReal_neg, mul_neg]
    have hpos_eq : ∫ x in (0 : ℝ)..1, Complex.exp (-(Complex.I * ((k : ℝ) * Real.pi * x))) * ψ x =
        ∫ x in (0 : ℝ)..1, Complex.exp (-(Complex.I * ((k : ℝ) * Real.pi * x))) * (φ x : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      simp [ψ, hx.1]
    rw [hneg_eq, hpos_eq]
    have hi1 : IntervalIntegrable (fun x : ℝ => -(Complex.exp (Complex.I * ((k : ℝ) * Real.pi * x)) * (φ x : ℂ))) volume 0 1 :=
      ((Continuous.continuousOn (by fun_prop)).mul (Complex.continuous_ofReal.comp_continuousOn hφ)).neg.intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun x : ℝ => Complex.exp (-(Complex.I * ((k : ℝ) * Real.pi * x))) * (φ x : ℂ)) volume 0 1 :=
      ((Continuous.continuousOn (by fun_prop)).mul (Complex.continuous_ofReal.comp_continuousOn hφ)).intervalIntegrable_of_Icc zero_le_one
    rw [← intervalIntegral.integral_add hi1 hi2]
    have hcomb : ∀ x : ℝ, -(Complex.exp (Complex.I * ((k : ℝ) * Real.pi * x)) * (φ x : ℂ)) +
        Complex.exp (-(Complex.I * ((k : ℝ) * Real.pi * x))) * (φ x : ℂ) =
        (-2 * Complex.I) * ((φ x * Real.sin ((k : ℝ) * Real.pi * x) : ℝ) : ℂ) := by
      intro x
      rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin]
      push_cast
      rw [show -(Complex.I * (↑k * ↑Real.pi * ↑x)) = -(↑k * ↑Real.pi * ↑x * Complex.I) by ring,
          show Complex.I * (↑k * ↑Real.pi * ↑x) = ↑k * ↑Real.pi * ↑x * Complex.I by ring,
          show -(↑k * ↑Real.pi * ↑x) * Complex.I = -(↑k * ↑Real.pi * ↑x * Complex.I) by ring]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (φ x : ℂ) * (Complex.exp (-(↑k * ↑Real.pi * ↑x * Complex.I)) -
        Complex.exp (↑k * ↑Real.pi * ↑x * Complex.I)) * hI2
    simp_rw [hcomb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, Complex.real_smul]
    by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hkpos : 0 < k
      · simp only [hk0, ↓reduceIte, hkpos]
        have hkcast : (k : ℝ) = (k.natAbs : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hkpos.le]
        rw [hkcast]
        have hd_eq := hd k.natAbs (by omega)
        have h1 : (∫ x in (0 : ℝ)..1, φ x * Real.sin ((k.natAbs : ℝ) * Real.pi * x)) = d k.natAbs / 2 := by linarith
        rw [h1]
        push_cast; ring
      · simp only [hk0, ↓reduceIte, hkpos]
        have hkneg : k < 0 := lt_of_le_of_ne (not_lt.mp hkpos) hk0
        have hkcast : (k : ℝ) = -(k.natAbs : ℝ) := by
          have : -(k.natAbs : ℤ) = k := by omega
          exact_mod_cast this.symm
        rw [hkcast]
        have hsin_neg : ∫ x in (0 : ℝ)..1, φ x * Real.sin (-(k.natAbs : ℝ) * Real.pi * x) =
            -(∫ x in (0 : ℝ)..1, φ x * Real.sin ((k.natAbs : ℝ) * Real.pi * x)) := by
          rw [← intervalIntegral.integral_neg]
          apply intervalIntegral.integral_congr
          intro x _
          dsimp only
          rw [show -(k.natAbs : ℝ) * Real.pi * x = -((k.natAbs : ℝ) * Real.pi * x) by ring,
              Real.sin_neg]; ring
        rw [hsin_neg]
        have hd_eq := hd k.natAbs (by omega)
        have h1 : (∫ x in (0 : ℝ)..1, φ x * Real.sin ((k.natAbs : ℝ) * Real.pi * x)) = d k.natAbs / 2 := by linarith
        rw [h1]
        push_cast; ring
  have hsum_Z : Summable (fourierCoeff F) := by
    apply Summable.of_norm
    have hnorm_le : ∀ k : ℤ, ‖fourierCoeff F k‖ ≤ ‖d k.natAbs‖ := by
      intro k
      rw [hcoeff k]
      split_ifs
      · simp
      · rw [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real]
        norm_num
        linarith [abs_nonneg (d k.natAbs)]
      · rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real]
        norm_num
        linarith [abs_nonneg (d k.natAbs)]
    have hsum_natAbs : Summable (fun k : ℤ => ‖d k.natAbs‖) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hsum, by simpa using hsum⟩
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hsum_natAbs
  intro x hx
  by_cases hx1 : x = 1
  · subst hx1
    rw [h1]
    symm
    convert tsum_zero with n
    split_ifs with hn
    · rfl
    · rw [mul_one, Real.sin_nat_mul_pi, mul_zero]
  · have hxIco : x ∈ Ico (-1 : ℝ) (-1 + 2) := ⟨by linarith [hx.1], by linarith [lt_of_le_of_ne hx.2 hx1]⟩
    have hFx : F (x : AddCircle (2 : ℝ)) = (φ x : ℂ) := by
      change AddCircle.liftIco (2 : ℝ) (-1) ψ (x : AddCircle (2 : ℝ)) = (φ x : ℂ)
      rw [AddCircle.liftIco_coe_apply hxIco]
      simp [ψ, hx.1]
    have hhs := has_pointwise_sum_fourier_series_of_summable hsum_Z (x : AddCircle (2 : ℝ))
    rw [hFx] at hhs
    have hpair : HasSum (fun n : ℕ =>
        (if n = 0 then (0 : ℂ) else ((d n * Real.sin ((n : ℝ) * Real.pi * x) : ℝ) : ℂ))) (φ x : ℂ) := by
      have hsplit := hhs.tsum_eq
      have hsummable_term : Summable (fun k : ℤ => fourierCoeff F k • @fourier (2 : ℝ) k (x : AddCircle (2 : ℝ))) :=
        hhs.summable
      have hnat_pos : Summable (fun n : ℕ => fourierCoeff F (n : ℤ) • @fourier (2 : ℝ) (n : ℤ) (x : AddCircle (2 : ℝ))) :=
        (summable_int_iff_summable_nat_and_neg.mp hsummable_term).1
      have hnat_neg : Summable (fun n : ℕ => fourierCoeff F (-(n : ℤ)) • @fourier (2 : ℝ) (-(n : ℤ)) (x : AddCircle (2 : ℝ))) :=
        (summable_int_iff_summable_nat_and_neg.mp hsummable_term).2
      have htsum_int := tsum_int_split hsummable_term
      have h0coeff : fourierCoeff F 0 = 0 := by simp [hcoeff 0]
      rw [h0coeff, zero_smul, sub_zero, ← hnat_pos.tsum_add hnat_neg] at htsum_int
      have hterm_eq : ∀ n : ℕ,
          fourierCoeff F (n : ℤ) • @fourier (2 : ℝ) (n : ℤ) (x : AddCircle (2 : ℝ)) +
          fourierCoeff F (-(n : ℤ)) • @fourier (2 : ℝ) (-(n : ℤ)) (x : AddCircle (2 : ℝ)) =
          if n = 0 then (0 : ℂ) else ((d n * Real.sin ((n : ℝ) * Real.pi * x) : ℝ) : ℂ) := by
        intro n
        by_cases hn : n = 0
        · simp [hn, hcoeff 0]
        · have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
          have hneg_ne : (-(n : ℤ)) ≠ 0 := by omega
          have hneg_not_pos : ¬ ((0 : ℤ) < -(n : ℤ)) := by omega
          simp only [hn, ↓reduceIte, hcoeff (n : ℤ), hcoeff (-(n : ℤ)),
            Int.natCast_eq_zero.not.mpr hn, hn_pos, hneg_ne, hneg_not_pos,
            Int.natAbs_natCast, Int.natAbs_neg, smul_eq_mul, fourier_coe_apply]
          rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin]
          have h1' : 2 * ↑Real.pi * Complex.I * ↑(n : ℤ) * ↑x / ↑(2 : ℝ) =
              ↑(n : ℝ) * ↑Real.pi * ↑x * Complex.I := by push_cast; ring
          have h2' : 2 * ↑Real.pi * Complex.I * ↑(-(n : ℤ)) * ↑x / ↑(2 : ℝ) =
              -(↑(n : ℝ) * ↑Real.pi * ↑x * Complex.I) := by push_cast; ring
          rw [h1', h2']
          push_cast
          field_simp [Complex.I_ne_zero]
          ring
      have hsum_fin : Summable (fun n : ℕ =>
          if n = 0 then (0 : ℂ) else ((d n * Real.sin ((n : ℝ) * Real.pi * x) : ℝ) : ℂ)) := by
        simpa only [hterm_eq] using hnat_pos.add hnat_neg
      have heq_sum : ∑' n : ℕ, (if n = 0 then (0 : ℂ) else ((d n * Real.sin ((n : ℝ) * Real.pi * x) : ℝ) : ℂ)) = (φ x : ℂ) := by
        rw [← hsplit, htsum_int]
        congr 1; ext n; exact (hterm_eq n).symm
      exact heq_sum ▸ hsum_fin.hasSum
    have hre := Complex.reCLM.hasSum hpair
    have hre_eq : (fun n : ℕ => Complex.reCLM (if n = 0 then (0 : ℂ) else ((d n * Real.sin ((n : ℝ) * Real.pi * x) : ℝ) : ℂ))) =
        (fun n : ℕ => if n = 0 then (0 : ℝ) else d n * Real.sin ((n : ℝ) * Real.pi * x)) := by
      ext n
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte, Complex.reCLM_apply, Complex.ofReal_re]
    rw [hre_eq] at hre
    simpa [Complex.reCLM_apply, Complex.ofReal_re] using hre.tsum_eq.symm

/-! ## Section 4: Boundary-Matching Polynomials `p_m, q_m` -/

noncomputable def bdryP : ℕ → ℝ → ℝ
  | 0, x => 1 - x
  | m + 1, x =>
    (∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..y, bdryP m z) -
      x * (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..y, bdryP m z)

noncomputable def bdryQ (m : ℕ) (x : ℝ) : ℝ := bdryP m (1 - x)

lemma contDiff_integral_right_zero {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => ∫ t in (0 : ℝ)..x, g t) := by
  rw [contDiff_infty_iff_deriv]
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, g t) (g x) x :=
    fun x => intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable 0 x)
      (hg.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuous.continuousAt
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  have hdeq : deriv (fun y : ℝ => ∫ t in (0 : ℝ)..y, g t) = g := by ext x; exact (hd x).deriv
  rwa [hdeq]

lemma bdryP_contDiff : ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (bdryP m) := by
  intro m
  induction m with
  | zero =>
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => 1 - x)
    fun_prop
  | succ m ih =>
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ =>
      (∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..y, bdryP m z) -
        x * (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..y, bdryP m z))
    have h1 := contDiff_integral_right_zero ih
    have h2 := contDiff_integral_right_zero h1
    exact h2.sub (contDiff_id.mul contDiff_const)

lemma bdryQ_contDiff (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bdryQ m) :=
  (bdryP_contDiff m).comp (contDiff_const.sub contDiff_id)

lemma bdryP_succ_zero (m : ℕ) : bdryP (m + 1) 0 = 0 := by simp [bdryP]

lemma bdryP_succ_one (m : ℕ) : bdryP (m + 1) 1 = 0 := by simp [bdryP]

lemma bdryP_succ_deriv2 (m : ℕ) (x : ℝ) :
    HasDerivAt (deriv (bdryP (m + 1))) (bdryP m x) x := by
  have hc0 : Continuous (bdryP m) := (bdryP_contDiff m).continuous
  have h1 : ∀ y, HasDerivAt (fun t => ∫ z in (0 : ℝ)..t, bdryP m z) (bdryP m y) y :=
    fun y => intervalIntegral.integral_hasDerivAt_right (hc0.intervalIntegrable 0 y)
      (hc0.stronglyMeasurableAtFilter volume (𝓝 y)) hc0.continuousAt
  have hc1 : Continuous (fun y => ∫ z in (0 : ℝ)..y, bdryP m z) :=
    continuous_iff_continuousAt.mpr (fun y => (h1 y).continuousAt)
  let C := ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..y, bdryP m z
  have hd1 : ∀ y, HasDerivAt (bdryP (m + 1)) ((∫ z in (0 : ℝ)..y, bdryP m z) - C) y := by
    intro y
    have ha := intervalIntegral.integral_hasDerivAt_right (hc1.intervalIntegrable 0 y)
      (hc1.stronglyMeasurableAtFilter volume (𝓝 y)) hc1.continuousAt
    have hb : HasDerivAt (fun t : ℝ => t * C) C y := by simpa using (hasDerivAt_id y).mul_const C
    exact ha.sub hb
  have hdeq : deriv (bdryP (m + 1)) = fun y => (∫ z in (0 : ℝ)..y, bdryP m z) - C := by
    ext y; exact (hd1 y).deriv
  rw [hdeq]
  exact (h1 x).sub_const C

/-- Exact Fourier sine integral of `bdryP m`: `2 * ∫_0^1 bdryP m x * sin(nπx) dx = (-1)^m * 2 / (nπ)^{2m+1}`. -/
lemma bdryP_sine_integral (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    2 * ∫ x in (0 : ℝ)..1, bdryP m x * Real.sin ((n : ℝ) * Real.pi * x) =
      (-1 : ℝ) ^ m * 2 / ((n : ℝ) * Real.pi) ^ (2 * m + 1) := by
  have hnp : (n : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
  induction m with
  | zero =>
    simp only [bdryP, pow_zero, one_mul, Nat.mul_zero, zero_add, pow_one]
    have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun x => -((1 - x) * Real.cos ((n : ℝ) * Real.pi * x) / ((n : ℝ) * Real.pi)) -
          Real.sin ((n : ℝ) * Real.pi * x) / ((n : ℝ) * Real.pi) ^ 2)
        ((1 - x) * Real.sin ((n : ℝ) * Real.pi * x)) x := by
      intro x _
      have hcos : HasDerivAt (fun x => Real.cos ((n : ℝ) * Real.pi * x))
          (-Real.sin ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi)) x := by
        simpa [mul_comm] using (((hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)).cos)
      have hsin : HasDerivAt (fun x => Real.sin ((n : ℝ) * Real.pi * x))
          (Real.cos ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi)) x := by
        simpa [mul_comm] using (((hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)).sin)
      have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
      have h1 := ((hlin.mul hcos).div_const ((n : ℝ) * Real.pi)).neg
      have h2 := hsin.div_const (((n : ℝ) * Real.pi) ^ 2)
      have hsub := h1.sub h2
      have hval : -((-1 * Real.cos ((n : ℝ) * Real.pi * x) +
          (1 - x) * (-Real.sin ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi))) / ((n : ℝ) * Real.pi)) -
          Real.cos ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi) / ((n : ℝ) * Real.pi) ^ 2 =
          (1 - x) * Real.sin ((n : ℝ) * Real.pi * x) := by
        field_simp [hnp]; ring
      rwa [hval] at hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [hftc]
    simp only [sub_self, zero_mul, zero_div, neg_zero, mul_one, Real.sin_nat_mul_pi, sub_zero,
      mul_zero, Real.cos_zero, Real.sin_zero]
    field_simp [hnp]
    ring
  | succ m ih =>
    have hd1 : ∀ x ∈ I01, HasDerivWithinAt (bdryP (m + 1)) (deriv (bdryP (m + 1)) x) I01 x :=
      fun x _ => ((bdryP_contDiff (m + 1)).differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
    have hd2 : ∀ x ∈ I01, HasDerivWithinAt (deriv (bdryP (m + 1))) (bdryP m x) I01 x :=
      fun x _ => (bdryP_succ_deriv2 m x).hasDerivWithinAt
    have hcos_d : ∀ x ∈ I01, HasDerivWithinAt (fun y => -Real.cos ((n : ℝ) * Real.pi * y) / ((n : ℝ) * Real.pi))
        (Real.sin ((n : ℝ) * Real.pi * x)) I01 x := by
      intro x _
      have hmul : HasDerivAt (fun y : ℝ => (n : ℝ) * Real.pi * y) ((n : ℝ) * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)
      have h : HasDerivAt (fun y => -Real.cos ((n : ℝ) * Real.pi * y) / ((n : ℝ) * Real.pi))
          (-(-Real.sin ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi)) / ((n : ℝ) * Real.pi)) x :=
        (hmul.cos).neg.div_const ((n : ℝ) * Real.pi)
      have hval : -(-Real.sin ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi)) / ((n : ℝ) * Real.pi) =
          Real.sin ((n : ℝ) * Real.pi * x) := by field_simp [hnp]
      rw [hval] at h
      exact h.hasDerivWithinAt
    have hsin_d : ∀ x ∈ I01, HasDerivWithinAt (fun y => Real.sin ((n : ℝ) * Real.pi * y) / ((n : ℝ) * Real.pi))
        (Real.cos ((n : ℝ) * Real.pi * x)) I01 x := by
      intro x _
      have hmul : HasDerivAt (fun y : ℝ => (n : ℝ) * Real.pi * y) ((n : ℝ) * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)
      have h : HasDerivAt (fun y => Real.sin ((n : ℝ) * Real.pi * y) / ((n : ℝ) * Real.pi))
          (Real.cos ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi) / ((n : ℝ) * Real.pi)) x :=
        (hmul.sin).div_const ((n : ℝ) * Real.pi)
      have hval : Real.cos ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi) / ((n : ℝ) * Real.pi) =
          Real.cos ((n : ℝ) * Real.pi * x) := by field_simp [hnp]
      rw [hval] at h
      exact h.hasDerivWithinAt
    have hcd1 : ContinuousOn (deriv (bdryP (m + 1))) I01 :=
      ((bdryP_contDiff (m + 1)).continuous_deriv (by simp)).continuousOn
    have hibp1 := integral_mul_deriv_I01 hd1 hcos_d hcd1
      (Continuous.continuousOn (by fun_prop)) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [bdryP_succ_one, bdryP_succ_zero] at hibp1
    simp only [zero_mul, sub_zero, zero_sub] at hibp1
    have hibp2 := integral_mul_deriv_I01 hd2 hsin_d
      (bdryP_contDiff m).continuous.continuousOn (Continuous.continuousOn (by fun_prop))
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simp only [mul_one, Real.sin_nat_mul_pi, zero_div, mul_zero, Real.sin_zero, sub_zero, zero_sub] at hibp2
    have hrel1 : ∫ x in (0 : ℝ)..1, deriv (bdryP (m + 1)) x * (-Real.cos ((n : ℝ) * Real.pi * x) / ((n : ℝ) * Real.pi)) =
        -(1 / ((n : ℝ) * Real.pi)) * ∫ x in (0 : ℝ)..1, deriv (bdryP (m + 1)) x * Real.cos ((n : ℝ) * Real.pi * x) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro x _; ring
    have hrel2 : ∫ x in (0 : ℝ)..1, bdryP m x * (Real.sin ((n : ℝ) * Real.pi * x) / ((n : ℝ) * Real.pi)) =
        (1 / ((n : ℝ) * Real.pi)) * ∫ x in (0 : ℝ)..1, bdryP m x * Real.sin ((n : ℝ) * Real.pi * x) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro x _; ring
    rw [hibp1, hrel1, hibp2, hrel2]
    have hstep : 2 * (-( -(1 / ((n : ℝ) * Real.pi)) * -((1 / ((n : ℝ) * Real.pi)) *
        ∫ x in (0 : ℝ)..1, bdryP m x * Real.sin ((n : ℝ) * Real.pi * x)))) =
        -(1 / ((n : ℝ) * Real.pi) ^ 2) * (2 * ∫ x in (0 : ℝ)..1, bdryP m x * Real.sin ((n : ℝ) * Real.pi * x)) := by
      ring
    rw [hstep, ih]
    rw [pow_succ, show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
    field_simp [hnp]
    ring

/-- Exact Fourier sine integral of `bdryQ m`: `2 * ∫_0^1 bdryQ m x * sin(nπx) dx = (-1)^{m+1} * (-1)^n * 2 / (nπ)^{2m+1}`. -/
lemma bdryQ_sine_integral (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    2 * ∫ x in (0 : ℝ)..1, bdryQ m x * Real.sin ((n : ℝ) * Real.pi * x) =
      (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ n * 2 / ((n : ℝ) * Real.pi) ^ (2 * m + 1) := by
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun y => bdryP m y * Real.sin ((n : ℝ) * Real.pi * (1 - y))) 1
  simp only [sub_zero, sub_self] at hsub
  have heq : ∫ x in (0 : ℝ)..1, bdryQ m x * Real.sin ((n : ℝ) * Real.pi * x) =
      ∫ y in (0 : ℝ)..1, bdryP m y * Real.sin ((n : ℝ) * Real.pi * (1 - y)) := by
    rw [← hsub]
    apply intervalIntegral.integral_congr
    intro x _
    simp [bdryQ, sub_sub_cancel]
  rw [heq]
  have hsin_ref : ∀ y : ℝ, Real.sin ((n : ℝ) * Real.pi * (1 - y)) =
      -((-1 : ℝ) ^ n) * Real.sin ((n : ℝ) * Real.pi * y) := by
    intro y
    rw [show (n : ℝ) * Real.pi * (1 - y) = (n : ℝ) * Real.pi - (n : ℝ) * Real.pi * y by ring,
        Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    ring
  simp_rw [hsin_ref]
  have hpull : ∫ y in (0 : ℝ)..1, bdryP m y * (-((-1 : ℝ) ^ n) * Real.sin ((n : ℝ) * Real.pi * y)) =
      -((-1 : ℝ) ^ n) * ∫ y in (0 : ℝ)..1, bdryP m y * Real.sin ((n : ℝ) * Real.pi * y) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro y _; ring
  rw [hpull, show 2 * (-((-1 : ℝ) ^ n) * ∫ y in (0 : ℝ)..1, bdryP m y * Real.sin ((n : ℝ) * Real.pi * y)) =
      -((-1 : ℝ) ^ n) * (2 * ∫ y in (0 : ℝ)..1, bdryP m y * Real.sin ((n : ℝ) * Real.pi * y)) by ring]
  rw [bdryP_sine_integral m hn, pow_succ]
  ring

/-! ## Section 5: 1D Heat Equation Regularity Theorem on `[0, 1]^2` -/

/-- Any solution `u` of `∂_s u = ∂_x^2 u` everywhere on `[0, 1]^2` which is `C^∞` in `x` for each
fixed `s`, has `∂_x^2 u` jointly continuous on `[0, 1]^2`, and has all `∂_x^k u(·, x)` absolutely
continuous on `[0, 1]`, is jointly `C^∞` on `[0, 1]^2`. -/
theorem heat_smooth_on_Q01 (u : ℝ → ℝ → ℝ)
    (hu_smooth_x : ∀ s ∈ I01, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => u s x) I01)
    (hu_ac_s : ∀ (k : ℕ), ∀ x ∈ I01,
      AbsolutelyContinuousOnInterval (fun s => iteratedDerivWithin k (u s) I01 x) 0 1)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) Q01)
    (hu2_cont : ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin 2 (u p.1) I01 p.2) Q01)
    (hu_pde : ∀ s ∈ I01, ∀ x ∈ I01,
      HasDerivWithinAt (fun r => u r x) (iteratedDerivWithin 2 (u s) I01 x) I01 s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => u p.1 p.2) Q01 := by
  let ux : ℕ → ℝ → ℝ → ℝ := fun k s x => iteratedDerivWithin k (u s) I01 x
  let a : ℕ → ℝ → ℝ := fun m s => ux (2 * m) s 0
  let b : ℕ → ℝ → ℝ := fun m s => ux (2 * m) s 1
  let c : ℕ → ℕ → ℝ → ℝ := fun m n s => 2 * ∫ x in (0 : ℝ)..1, ux (2 * m) s x * Real.sin ((n : ℝ) * Real.pi * x)
  have hux_smooth : ∀ k s, s ∈ I01 → ContDiffOn ℝ (⊤ : ℕ∞) (ux k s) I01 :=
    fun k s hs => contDiffOn_iteratedDerivWithin_I01 (hu_smooth_x s hs) k
  have hux_deriv : ∀ k s, s ∈ I01 → ∀ x ∈ I01, HasDerivWithinAt (ux k s) (ux (k + 1) s x) I01 x := by
    intro k s hs x hx
    have hdiff := (hux_smooth k s hs).differentiableOn (by simp) x hx
    have hhd := hdiff.hasDerivWithinAt
    rw [← iteratedDerivWithin_succ] at hhd
    exact hhd
  have ha_ac : ∀ m, AbsolutelyContinuousOnInterval (a m) 0 1 :=
    fun m => hu_ac_s (2 * m) 0 ⟨le_rfl, zero_le_one⟩
  have hb_ac : ∀ m, AbsolutelyContinuousOnInterval (b m) 0 1 :=
    fun m => hu_ac_s (2 * m) 1 ⟨zero_le_one, le_rfl⟩
  have ha_cont : ∀ m, ContinuousOn (a m) I01 := fun m => by
    simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using (ha_ac m).continuousOn
  have hb_cont : ∀ m, ContinuousOn (b m) I01 := fun m => by
    simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using (hb_ac m).continuousOn
  -- Spatial 2-step IBP identity: `c m n s = (2/(nπ))(a m s - (-1)^n b m s) - (1/(nπ)^2) c (m+1) n s`.
  have hc_ibp : ∀ (m n : ℕ), 1 ≤ n → ∀ s ∈ I01,
      c m n s = (2 / ((n : ℝ) * Real.pi)) * (a m s - (-1 : ℝ) ^ n * b m s) -
        (1 / ((n : ℝ) * Real.pi) ^ 2) * c (m + 1) n s := by
    intro m n hn s hs
    have hnp : (n : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
    have hcos_d : ∀ x ∈ I01, HasDerivWithinAt (fun y => -Real.cos ((n : ℝ) * Real.pi * y) / ((n : ℝ) * Real.pi))
        (Real.sin ((n : ℝ) * Real.pi * x)) I01 x := by
      intro x _
      have hmul : HasDerivAt (fun y : ℝ => (n : ℝ) * Real.pi * y) ((n : ℝ) * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)
      have h : HasDerivAt (fun y => -Real.cos ((n : ℝ) * Real.pi * y) / ((n : ℝ) * Real.pi))
          (-(-Real.sin ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi)) / ((n : ℝ) * Real.pi)) x :=
        (hmul.cos).neg.div_const ((n : ℝ) * Real.pi)
      have hval : -(-Real.sin ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi)) / ((n : ℝ) * Real.pi) =
          Real.sin ((n : ℝ) * Real.pi * x) := by field_simp [hnp]
      rw [hval] at h
      exact h.hasDerivWithinAt
    have hsin_d : ∀ x ∈ I01, HasDerivWithinAt (fun y => Real.sin ((n : ℝ) * Real.pi * y) / ((n : ℝ) * Real.pi))
        (Real.cos ((n : ℝ) * Real.pi * x)) I01 x := by
      intro x _
      have hmul : HasDerivAt (fun y : ℝ => (n : ℝ) * Real.pi * y) ((n : ℝ) * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)
      have h : HasDerivAt (fun y => Real.sin ((n : ℝ) * Real.pi * y) / ((n : ℝ) * Real.pi))
          (Real.cos ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi) / ((n : ℝ) * Real.pi)) x :=
        (hmul.sin).div_const ((n : ℝ) * Real.pi)
      have hval : Real.cos ((n : ℝ) * Real.pi * x) * ((n : ℝ) * Real.pi) / ((n : ℝ) * Real.pi) =
          Real.cos ((n : ℝ) * Real.pi * x) := by field_simp [hnp]
      rw [hval] at h
      exact h.hasDerivWithinAt
    have hibp1 := integral_mul_deriv_I01 (hux_deriv (2 * m) s hs) hcos_d
      (hux_smooth (2 * m + 1) s hs).continuousOn (Continuous.continuousOn (by fun_prop))
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simp only [mul_one, Real.cos_nat_mul_pi, mul_zero, Real.cos_zero] at hibp1
    have hibp2 := integral_mul_deriv_I01 (hux_deriv (2 * m + 1) s hs) hsin_d
      (hux_smooth (2 * m + 2) s hs).continuousOn (Continuous.continuousOn (by fun_prop))
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simp only [mul_one, Real.sin_nat_mul_pi, zero_div, mul_zero, Real.sin_zero, sub_zero, zero_sub] at hibp2
    have hpull1 : ∫ x in (0 : ℝ)..1, ux (2 * m + 1) s x * (-Real.cos ((n : ℝ) * Real.pi * x) / ((n : ℝ) * Real.pi)) =
        -(1 / ((n : ℝ) * Real.pi)) * ∫ x in (0 : ℝ)..1, ux (2 * m + 1) s x * Real.cos ((n : ℝ) * Real.pi * x) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro x _; ring
    have hpull2 : ∫ x in (0 : ℝ)..1, ux (2 * m + 2) s x * (Real.sin ((n : ℝ) * Real.pi * x) / ((n : ℝ) * Real.pi)) =
        (1 / ((n : ℝ) * Real.pi)) * ∫ x in (0 : ℝ)..1, ux (2 * (m + 1)) s x * Real.sin ((n : ℝ) * Real.pi * x) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]; ring
    dsimp only [c, a, b]
    rw [hibp1, hpull1, hibp2, hpull2]
    field_simp [hnp]
    ring
  have hc_ibp' : ∀ (m n : ℕ), 1 ≤ n → ∀ s ∈ I01,
      c (m + 1) n s = -(((n : ℝ) * Real.pi) ^ 2) * c m n s +
        2 * ((n : ℝ) * Real.pi) * (a m s - (-1 : ℝ) ^ n * b m s) := by
    intro m n hn s hs
    have hnp : (n : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
    have h := hc_ibp m n hn s hs
    have h1 : c m n s * ((n : ℝ) * Real.pi) ^ 2 =
        2 * ((n : ℝ) * Real.pi) * (a m s - (-1 : ℝ) ^ n * b m s) - c (m + 1) n s := by
      rw [h]; field_simp [hnp]
    linarith
  -- Base case `m = 0`: Duhamel formula for `c 0 n s`.
  have hc_duhamel_zero : ∀ (n : ℕ), 1 ≤ n → ∀ s ∈ I01,
      c 0 n s = Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * s) * c 0 n 0 +
        2 * ((n : ℝ) * Real.pi) * ∫ τ in (0 : ℝ)..s,
          Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * (s - τ)) * (a 0 τ - (-1 : ℝ) ^ n * b 0 τ) := by
    intro n hn s hs
    let lam : ℝ := ((n : ℝ) * Real.pi) ^ 2
    have hderiv_c0 : ∀ r ∈ I01, HasDerivWithinAt (c 0 n) (c 1 n r) I01 r := by
      intro r hr
      have hF : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2 * Real.sin ((n : ℝ) * Real.pi * p.2)) Q01 :=
        hu_cont.mul (Continuous.continuousOn (by fun_prop))
      have hFt : ContinuousOn (fun p : ℝ × ℝ => ux 2 p.1 p.2 * Real.sin ((n : ℝ) * Real.pi * p.2)) Q01 :=
        hu2_cont.mul (Continuous.continuousOn (by fun_prop))
      have hder := hasDerivWithinAt_integral_param hF hFt
        (fun x hx t ht => (hu_pde t ht x hx).mul_const (Real.sin ((n : ℝ) * Real.pi * x)))
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hr
      have h2 := hder.const_mul (2 : ℝ)
      simpa [c, ux] using h2
    have hprod_d : ∀ r ∈ I01, HasDerivWithinAt (fun r => Real.exp (lam * r) * c 0 n r)
        (2 * ((n : ℝ) * Real.pi) * (Real.exp (lam * r) * (a 0 r - (-1 : ℝ) ^ n * b 0 r))) I01 r := by
      intro r hr
      have hexp : HasDerivWithinAt (fun r => Real.exp (lam * r)) (lam * Real.exp (lam * r)) I01 r := by
        have h := (((hasDerivAt_id r).const_mul lam).exp).hasDerivWithinAt (s := I01)
        simpa [mul_comm] using h
      have hmul := hexp.mul (hderiv_c0 r hr)
      have hval : lam * Real.exp (lam * r) * c 0 n r + Real.exp (lam * r) * c 1 n r =
          2 * ((n : ℝ) * Real.pi) * (Real.exp (lam * r) * (a 0 r - (-1 : ℝ) ^ n * b 0 r)) := by
        rw [hc_ibp' 0 n hn r hr]; dsimp only [lam]; ring
      rwa [hval] at hmul
    have hcont_rhs : ContinuousOn (fun r => 2 * ((n : ℝ) * Real.pi) *
        (Real.exp (lam * r) * (a 0 r - (-1 : ℝ) ^ n * b 0 r))) I01 :=
      continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).mul
        ((ha_cont 0).sub (continuousOn_const.mul (hb_cont 0))))
    have hftc := integral_eq_sub_of_hasDerivWithinAt_I01 hprod_d hcont_rhs ⟨le_rfl, zero_le_one⟩ hs
    simp only [mul_zero, Real.exp_zero, one_mul] at hftc
    have hmul_exp : c 0 n s = Real.exp (-(lam * s)) * (Real.exp (lam * s) * c 0 n s) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hmul_exp, show Real.exp (lam * s) * c 0 n s = c 0 n 0 +
        ∫ τ in (0 : ℝ)..s, 2 * ((n : ℝ) * Real.pi) * (Real.exp (lam * τ) * (a 0 τ - (-1 : ℝ) ^ n * b 0 τ)) by linarith]
    rw [mul_add]
    congr 1
    · simp only [lam, neg_mul]
    · rw [intervalIntegral.integral_const_mul, ← mul_left_comm, ← intervalIntegral.integral_const_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro τ _
      dsimp only
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; dsimp only [lam]; ring
  -- Main induction on `m`: Duhamel formula for `c m n s` + exact derivatives `a m' = a (m+1)`, `b m' = b (m+1)`!
  have h_ind : ∀ m : ℕ,
      (∀ (n : ℕ), 1 ≤ n → ∀ s ∈ I01,
        c m n s = Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * s) * c m n 0 +
          2 * ((n : ℝ) * Real.pi) * ∫ τ in (0 : ℝ)..s,
            Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * (s - τ)) * (a m τ - (-1 : ℝ) ^ n * b m τ)) ∧
      (∀ s ∈ I01, HasDerivWithinAt (a m) (a (m + 1) s) I01 s) ∧
      (∀ s ∈ I01, HasDerivWithinAt (b m) (b (m + 1) s) I01 s) := by
    have step_bdry : ∀ m : ℕ,
        (∀ (n : ℕ), 1 ≤ n → ∀ s ∈ I01,
          c m n s = Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * s) * c m n 0 +
            2 * ((n : ℝ) * Real.pi) * ∫ τ in (0 : ℝ)..s,
              Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * (s - τ)) * (a m τ - (-1 : ℝ) ^ n * b m τ)) →
        (∀ s ∈ I01, HasDerivWithinAt (a m) (a (m + 1) s) I01 s) ∧
        (∀ s ∈ I01, HasDerivWithinAt (b m) (b (m + 1) s) I01 s) := by
      intro m hduh
      have hae_ab : ∀ᵐ s ∂(volume.restrict I01), deriv (a m) s = a (m + 1) s ∧ deriv (b m) s = b (m + 1) s := by
        have hda : ∀ᵐ s ∂(volume.restrict I01), DifferentiableAt ℝ (a m) s := by
          rw [ae_restrict_iff' measurableSet_Icc]
          filter_upwards [(ha_ac m).ae_differentiableAt] with s hs hsI
          exact hs (by rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])
        have hdb : ∀ᵐ s ∂(volume.restrict I01), DifferentiableAt ℝ (b m) s := by
          rw [ae_restrict_iff' measurableSet_Icc]
          filter_upwards [(hb_ac m).ae_differentiableAt] with s hs hsI
          exact hs (by rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])
        filter_upwards [ae_mem_Ioo_of_restrict_I01, hda, hdb] with s hs hda_s hdb_s
        have hsI : s ∈ I01 := ⟨hs.1.le, hs.2.le⟩
        obtain ⟨Ms, hMs⟩ := isCompact_I01.exists_bound_of_continuousOn (hux_smooth (2 * (m + 2)) s hsI).continuousOn
        have hMs0 : 0 ≤ Ms := le_trans (norm_nonneg _) (hMs 0 ⟨le_rfl, zero_le_one⟩)
        have hc2_bound : ∀ n : ℕ, |c (m + 2) n s| ≤ 2 * Ms := by
          intro n
          dsimp only [c]
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := Ms)
            (f := fun x => ux (2 * (m + 2)) s x * Real.sin ((n : ℝ) * Real.pi * x)) (a := 0) (b := 1)
            (fun x hx => by
              rw [uIoc_of_le zero_le_one] at hx
              have hxI : x ∈ I01 := ⟨hx.1.le, hx.2⟩
              rw [Real.norm_eq_abs, abs_mul]
              have h1 := hMs x hxI
              rw [Real.norm_eq_abs] at h1
              calc |ux (2 * (m + 2)) s x| * |Real.sin ((n : ℝ) * Real.pi * x)|
                  ≤ Ms * 1 := mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) hMs0
                _ = Ms := mul_one _)
          simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hb
          linarith
        obtain ⟨M0, hM0⟩ := isCompact_I01.exists_bound_of_continuousOn
          (hux_smooth (2 * (m + 1)) 0 ⟨le_rfl, zero_le_one⟩).continuousOn
        have hM0_0 : 0 ≤ M0 := le_trans (norm_nonneg _) (hM0 0 ⟨le_rfl, zero_le_one⟩)
        have hc10_bound : ∀ n : ℕ, |c (m + 1) n 0| ≤ 2 * M0 := by
          intro n
          dsimp only [c]
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M0)
            (f := fun x => ux (2 * (m + 1)) 0 x * Real.sin ((n : ℝ) * Real.pi * x)) (a := 0) (b := 1)
            (fun x hx => by
              rw [uIoc_of_le zero_le_one] at hx
              have hxI : x ∈ I01 := ⟨hx.1.le, hx.2⟩
              rw [Real.norm_eq_abs, abs_mul]
              have h1 := hM0 x hxI
              rw [Real.norm_eq_abs] at h1
              calc |ux (2 * (m + 1)) 0 x| * |Real.sin ((n : ℝ) * Real.pi * x)|
                  ≤ M0 * 1 := mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) hM0_0
                _ = M0 := mul_one _)
          simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hb
          linarith
        have h_sign_eq : ∀ (σ : ℝ) (seq : ℕ → ℕ),
            (∀ k, 1 ≤ seq k) →
            (∀ k, (-1 : ℝ) ^ (seq k) = σ) →
            Tendsto (fun k => ((seq k : ℝ) * Real.pi) ^ 2) atTop atTop →
            Tendsto (fun k => ((seq k : ℝ) * Real.pi)) atTop atTop →
            deriv (a m) s - σ * deriv (b m) s = a (m + 1) s - σ * b (m + 1) s := by
          intro σ seq hseq1 hseqσ hlam_top hnp_top
          let A : ℝ → ℝ := fun τ => a m τ - σ * b m τ
          have hA_cont : ContinuousOn A I01 := (ha_cont m).sub (continuousOn_const.mul (hb_cont m))
          have hA_deriv : HasDerivAt A (deriv (a m) s - σ * deriv (b m) s) s :=
            hda_s.hasDerivAt.sub (hdb_s.hasDerivAt.const_mul σ)
          have hid : ∀ k, ((seq k : ℝ) * Real.pi / 2) * c (m + 1) (seq k) s =
              ((seq k : ℝ) * Real.pi / 2) * Real.exp (-(((seq k : ℝ) * Real.pi) ^ 2) * s) * c (m + 1) (seq k) 0 +
              (((seq k : ℝ) * Real.pi) ^ 2) * Real.exp (-(((seq k : ℝ) * Real.pi) ^ 2) * s) * (A s - A 0) -
              ((((seq k : ℝ) * Real.pi) ^ 2) ^ 2) * ∫ τ in (0 : ℝ)..s,
                Real.exp (-(((seq k : ℝ) * Real.pi) ^ 2) * (s - τ)) * (A τ - A s) := by
            intro k
            let n := seq k
            let np := (n : ℝ) * Real.pi
            let lam := np ^ 2
            have h1 := hc_ibp' m n (hseq1 k) s hsI
            have h2 := hc_ibp' m n (hseq1 k) 0 ⟨le_rfl, zero_le_one⟩
            have h3 := hduh n (hseq1 k) s hsI
            have hA_eq : ∀ τ, a m τ - (-1 : ℝ) ^ n * b m τ = A τ := fun τ => by
              simp only [A, n, hseqσ k]
            simp_rw [hA_eq] at h1 h2 h3
            have hint1 : lam * ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) = 1 - Real.exp (-lam * s) := by
              have hG : ∀ τ ∈ uIcc 0 s, HasDerivAt (fun τ => Real.exp (-lam * (s - τ)))
                  (lam * Real.exp (-lam * (s - τ))) τ := by
                intro τ _
                have hsub_d : HasDerivAt (fun τ : ℝ => s - τ) (-1) τ := (hasDerivAt_id τ).const_sub s
                have hlin : HasDerivAt (fun τ : ℝ => -lam * (s - τ)) lam τ := by
                  simpa using hsub_d.const_mul (-lam)
                simpa [mul_comm] using hlin.exp
              have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
                (Continuous.intervalIntegrable (by fun_prop) 0 s)
              rw [intervalIntegral.integral_const_mul] at hftc
              simpa using hftc
            have hsub_s : uIcc 0 s ⊆ uIcc (0 : ℝ) 1 := by
              rw [uIcc_of_le hs.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hs.2.le
            have hi_A : IntervalIntegrable (fun τ => Real.exp (-lam * (s - τ)) * A τ) volume 0 s :=
              (((Continuous.continuousOn (by fun_prop)).mul hA_cont).intervalIntegrable_of_Icc zero_le_one).mono_set hsub_s
            have hsplit : ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * (A τ - A s) =
                (∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * A τ) -
                A s * (∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ))) := by
              rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi_A
                (Continuous.intervalIntegrable (by fun_prop) 0 s)]
              apply intervalIntegral.integral_congr; intro τ _; ring
            have hAs_int : lam * (A s * ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ))) =
                A s * (1 - Real.exp (-lam * s)) := by
              rw [← mul_left_comm, hint1]
            dsimp only [n, np, lam] at h1 h2 h3 hsplit hAs_int ⊢
            rw [h1, h3, hsplit, h2]
            linear_combination -(((seq k : ℝ) * Real.pi) ^ 2) * hAs_int
          have hLHS_lim : Tendsto (fun k => ((seq k : ℝ) * Real.pi / 2) * c (m + 1) (seq k) s)
              atTop (𝓝 (a (m + 1) s - σ * b (m + 1) s)) := by
            have hrew : ∀ k, ((seq k : ℝ) * Real.pi / 2) * c (m + 1) (seq k) s =
                (a (m + 1) s - σ * b (m + 1) s) - c (m + 2) (seq k) s / (2 * ((seq k : ℝ) * Real.pi)) := by
              intro k
              have hseq_ne : (seq k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hseq1 k; omega)
              have h := hc_ibp (m + 1) (seq k) (hseq1 k) s hsI
              rw [hseqσ k] at h
              rw [h]; field_simp [hseq_ne, Real.pi_ne_zero]
            simp_rw [hrew]
            have herr : Tendsto (fun k => c (m + 2) (seq k) s / (2 * ((seq k : ℝ) * Real.pi))) atTop (𝓝 0) := by
              rw [tendsto_zero_iff_norm_tendsto_zero]
              refine squeeze_zero (g := fun k => (2 * Ms) / (2 * ((seq k : ℝ) * Real.pi)))
                (fun _ => norm_nonneg _) (fun k => ?_) ?_
              · have hpos_denom : 0 < 2 * ((seq k : ℝ) * Real.pi) := by
                  have hseq_pos : (0 : ℝ) < (seq k : ℝ) := Nat.cast_pos.mpr (by have := hseq1 k; omega)
                  positivity
                rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos_denom]
                exact div_le_div_of_nonneg_right (hc2_bound (seq k)) hpos_denom.le
              · have h1 : Tendsto (fun k => 2 * ((seq k : ℝ) * Real.pi)) atTop atTop :=
                  Tendsto.const_mul_atTop zero_lt_two hnp_top
                exact tendsto_const_nhds.div_atTop h1
            simpa using tendsto_const_nhds.sub herr
          have hRHS_lim : Tendsto (fun k => ((seq k : ℝ) * Real.pi / 2) * c (m + 1) (seq k) s)
              atTop (𝓝 (deriv (a m) s - σ * deriv (b m) s)) := by
            simp_rw [hid]
            have hT1 : Tendsto (fun k => ((seq k : ℝ) * Real.pi / 2) *
                Real.exp (-(((seq k : ℝ) * Real.pi) ^ 2) * s) * c (m + 1) (seq k) 0) atTop (𝓝 0) := by
              rw [tendsto_zero_iff_norm_tendsto_zero]
              have hbd : ∀ k, ‖((seq k : ℝ) * Real.pi / 2) * Real.exp (-(((seq k : ℝ) * Real.pi) ^ 2) * s) *
                  c (m + 1) (seq k) 0‖ ≤
                  M0 * (((seq k : ℝ) * Real.pi) ^ 2 * Real.exp (-(((seq k : ℝ) * Real.pi) ^ 2) * s)) := by
                intro k
                have hnp_ge : 1 ≤ (seq k : ℝ) * Real.pi := by
                  have hk1 : (1 : ℝ) ≤ (seq k : ℝ) := by exact_mod_cast hseq1 k
                  nlinarith [Real.pi_gt_three]
                have hnp_sq : (seq k : ℝ) * Real.pi ≤ ((seq k : ℝ) * Real.pi) ^ 2 := by nlinarith
                rw [Real.norm_eq_abs, abs_mul, abs_mul,
                    abs_of_pos (by linarith : (0 : ℝ) < (seq k : ℝ) * Real.pi / 2),
                    abs_of_pos (Real.exp_pos _)]
                have hc10 := hc10_bound (seq k)
                have hstep1 : (seq k : ℝ) * Real.pi / 2 * Real.exp (-((seq k : ℝ) * Real.pi) ^ 2 * s) *
                    |c (m + 1) (seq k) 0| ≤
                    (seq k : ℝ) * Real.pi / 2 * Real.exp (-((seq k : ℝ) * Real.pi) ^ 2 * s) * (2 * M0) :=
                  mul_le_mul_of_nonneg_left hc10 (mul_nonneg (by linarith) (Real.exp_pos _).le)
                have hstep2 : (seq k : ℝ) * Real.pi / 2 * Real.exp (-((seq k : ℝ) * Real.pi) ^ 2 * s) * (2 * M0) =
                    M0 * ((seq k : ℝ) * Real.pi * Real.exp (-((seq k : ℝ) * Real.pi) ^ 2 * s)) := by ring
                rw [hstep2] at hstep1
                exact le_trans hstep1 (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hnp_sq (Real.exp_pos _).le) hM0_0)
              have hlim0 : Tendsto (fun k => M0 * (((seq k : ℝ) * Real.pi) ^ 2 *
                  Real.exp (-(((seq k : ℝ) * Real.pi) ^ 2) * s))) atTop (𝓝 0) := by
                have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
                  simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
                have h2 : Tendsto (fun k => ((seq k : ℝ) * Real.pi) ^ 2 * s) atTop atTop :=
                  Tendsto.atTop_mul_const hs.1 hlam_top
                have h3 := (h1.comp h2).const_mul (M0 / s)
                have h3' : Tendsto (fun k => M0 * (((seq k : ℝ) * Real.pi) ^ 2 *
                    Real.exp (-(((seq k : ℝ) * Real.pi) ^ 2) * s))) atTop (𝓝 (M0 / s * 0)) := by
                  refine h3.congr (fun k => ?_)
                  dsimp only [Function.comp_apply]
                  have hsne : s ≠ 0 := hs.1.ne'
                  rw [neg_mul]
                  field_simp [hsne]
                simpa using h3'
              exact squeeze_zero (fun _ => norm_nonneg _) hbd hlim0
            have hT2 : Tendsto (fun k => (((seq k : ℝ) * Real.pi) ^ 2) *
                Real.exp (-(((seq k : ℝ) * Real.pi) ^ 2) * s) * (A s - A 0)) atTop (𝓝 0) := by
              have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
                simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
              have h2 : Tendsto (fun k => ((seq k : ℝ) * Real.pi) ^ 2 * s) atTop atTop :=
                Tendsto.atTop_mul_const hs.1 hlam_top
              have h3 := (h1.comp h2).const_mul ((A s - A 0) / s)
              have h3' : Tendsto (fun k => (((seq k : ℝ) * Real.pi) ^ 2) *
                  Real.exp (-(((seq k : ℝ) * Real.pi) ^ 2) * s) * (A s - A 0)) atTop (𝓝 ((A s - A 0) / s * 0)) := by
                refine h3.congr (fun k => ?_)
                dsimp only [Function.comp_apply]
                have hsne : s ≠ 0 := hs.1.ne'
                rw [neg_mul]
                field_simp [hsne]
              simpa using h3'
            have hT3 : Tendsto (fun k => -((((seq k : ℝ) * Real.pi) ^ 2) ^ 2) * ∫ τ in (0 : ℝ)..s,
                Real.exp (-(((seq k : ℝ) * Real.pi) ^ 2) * (s - τ)) * (A τ - A s))
                atTop (𝓝 (deriv (a m) s - σ * deriv (b m) s)) :=
              (exp_approx_identity_deriv hA_cont hs hA_deriv).comp hlam_top
            have hsum := (hT1.add hT2).add hT3
            have hsum' : Tendsto (fun k =>
                ((seq k : ℝ) * Real.pi / 2) * Real.exp (-(((seq k : ℝ) * Real.pi) ^ 2) * s) * c (m + 1) (seq k) 0 +
                (((seq k : ℝ) * Real.pi) ^ 2) * Real.exp (-(((seq k : ℝ) * Real.pi) ^ 2) * s) * (A s - A 0) -
                ((((seq k : ℝ) * Real.pi) ^ 2) ^ 2) * ∫ τ in (0 : ℝ)..s,
                  Real.exp (-(((seq k : ℝ) * Real.pi) ^ 2) * (s - τ)) * (A τ - A s))
                atTop (𝓝 (0 + 0 + (deriv (a m) s - σ * deriv (b m) s))) := by
              refine hsum.congr (fun k => ?_); ring
            simpa using hsum'
          exact tendsto_nhds_unique hRHS_lim hLHS_lim
        have heven_np : Tendsto (fun k : ℕ => ((2 * (k + 1) : ℕ) : ℝ) * Real.pi) atTop atTop := by
          have h1 : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
          have h2 : Tendsto (fun k : ℕ => (2 * ((k : ℝ) + 1)) * Real.pi) atTop atTop :=
            ((h1.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two).atTop_mul_const Real.pi_pos
          exact h2.congr (fun k => by push_cast; ring)
        have hodd_np : Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) * Real.pi) atTop atTop := by
          have h1 : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
          have h2 : Tendsto (fun k : ℕ => (2 * (k : ℝ) + 1) * Real.pi) atTop atTop :=
            ((h1.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos
          exact h2.congr (fun k => by push_cast; ring)
        have hsq_top : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
        have heq1 := h_sign_eq 1 (fun k => 2 * (k + 1)) (fun k => by omega)
          (fun k => by rw [pow_mul]; norm_num) (hsq_top.comp heven_np) heven_np
        have heq2 := h_sign_eq (-1) (fun k => 2 * k + 1) (fun k => by omega)
          (fun k => by rw [pow_succ, pow_mul]; norm_num) (hsq_top.comp hodd_np) hodd_np
        constructor <;> linarith
      exact ⟨(ac_eq_integral_of_ae_deriv_eq_cont (ha_ac m) (ha_cont (m + 1))
          (hae_ab.mono fun _ h => h.1)).2,
        (ac_eq_integral_of_ae_deriv_eq_cont (hb_ac m) (hb_cont (m + 1))
          (hae_ab.mono fun _ h => h.2)).2⟩
    intro m
    induction m with
    | zero =>
      exact ⟨hc_duhamel_zero, step_bdry 0 hc_duhamel_zero⟩
    | succ m ih =>
      rcases ih with ⟨hduh_m, hda_m, hdb_m⟩
      have hduh_succ : ∀ (n : ℕ), 1 ≤ n → ∀ s ∈ I01,
          c (m + 1) n s = Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * s) * c (m + 1) n 0 +
            2 * ((n : ℝ) * Real.pi) * ∫ τ in (0 : ℝ)..s,
              Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * (s - τ)) * (a (m + 1) τ - (-1 : ℝ) ^ n * b (m + 1) τ) := by
        intro n hn s hs
        let np : ℝ := (n : ℝ) * Real.pi
        let lam : ℝ := np ^ 2
        have hnp_ne : np ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
        have hlam_ne : lam ≠ 0 := pow_ne_zero 2 hnp_ne
        let A : ℝ → ℝ := fun τ => a m τ - (-1 : ℝ) ^ n * b m τ
        let A' : ℝ → ℝ := fun τ => a (m + 1) τ - (-1 : ℝ) ^ n * b (m + 1) τ
        have hA_d : ∀ τ ∈ I01, HasDerivWithinAt A (A' τ) I01 τ :=
          fun τ hτ => (hda_m τ hτ).sub ((hdb_m τ hτ).const_mul ((-1 : ℝ) ^ n))
        have hA'_cont : ContinuousOn A' I01 := (ha_cont (m + 1)).sub (continuousOn_const.mul (hb_cont (m + 1)))
        have hexp_d : ∀ τ ∈ I01, HasDerivWithinAt (fun τ => Real.exp (-lam * (s - τ)) / lam)
            (Real.exp (-lam * (s - τ))) I01 τ := by
          intro τ _
          have hsub_d : HasDerivAt (fun τ : ℝ => s - τ) (-1) τ := (hasDerivAt_id τ).const_sub s
          have hlin : HasDerivAt (fun τ : ℝ => -lam * (s - τ)) lam τ := by
            simpa using hsub_d.const_mul (-lam)
          have h := (hlin.exp).div_const lam
          have hval : Real.exp (-lam * (s - τ)) * lam / lam = Real.exp (-lam * (s - τ)) := by
            field_simp [hlam_ne]
          rw [hval] at h
          exact h.hasDerivWithinAt
        have hibp := integral_mul_deriv_I01 hA_d hexp_d hA'_cont
          (Continuous.continuousOn (by fun_prop)) ⟨le_rfl, zero_le_one⟩ hs
        simp only [sub_self, mul_zero, Real.exp_zero, sub_zero] at hibp
        have hcomm : ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * A τ =
            ∫ τ in (0 : ℝ)..s, A τ * Real.exp (-lam * (s - τ)) := by
          apply intervalIntegral.integral_congr; intro τ _; ring
        have hpull : ∫ τ in (0 : ℝ)..s, A' τ * (Real.exp (-lam * (s - τ)) / lam) =
            (1 / lam) * ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * A' τ := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr; intro τ _; ring
        have h1 := hc_ibp' m n hn s hs
        have h2 := hc_ibp' m n hn 0 ⟨le_rfl, zero_le_one⟩
        have h3 := hduh_m n hn s hs
        change c (m + 1) n s = -lam * c m n s + 2 * np * A s at h1
        change c (m + 1) n 0 = -lam * c m n 0 + 2 * np * A 0 at h2
        change c m n s = Real.exp (-lam * s) * c m n 0 + 2 * np * ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * A τ at h3
        change c (m + 1) n s = Real.exp (-lam * s) * c (m + 1) n 0 +
          2 * np * ∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * A' τ
        rw [h1, h3, hcomm, hibp, hpull, h2]
        field_simp [hlam_ne]
        ring
      exact ⟨hduh_succ, step_bdry (m + 1) hduh_succ⟩
  have ha_smooth : ∀ m, ContDiffOn ℝ (⊤ : ℕ∞) (a m) I01 := by
    have h_all : ∀ (k : ℕ), ∀ m : ℕ, ContDiffOn ℝ (k : ℕ∞) (a m) I01 := by
      intro k
      induction k with
      | zero =>
        intro m
        exact contDiffOn_zero.mpr (ha_cont m)
      | succ k ih =>
        intro m
        change ContDiffOn ℝ ((((k : ℕ) : ℕ∞) : WithTop ℕ∞) + 1) (a m) I01
        rw [contDiffOn_succ_iff_derivWithin hUI]
        refine ⟨fun s hs => ((h_ind m).2.1 s hs).differentiableWithinAt,
          fun h => absurd h WithTop.coe_ne_top, ?_⟩
        exact (ih (m + 1)).congr (fun s hs => ((h_ind m).2.1 s hs).derivWithin (hUI s hs))
    intro m
    exact contDiffOn_infty.mpr (fun k => h_all k m)
  have hb_smooth : ∀ m, ContDiffOn ℝ (⊤ : ℕ∞) (b m) I01 := by
    have h_all : ∀ (k : ℕ), ∀ m : ℕ, ContDiffOn ℝ (k : ℕ∞) (b m) I01 := by
      intro k
      induction k with
      | zero =>
        intro m
        exact contDiffOn_zero.mpr (hb_cont m)
      | succ k ih =>
        intro m
        change ContDiffOn ℝ ((((k : ℕ) : ℕ∞) : WithTop ℕ∞) + 1) (b m) I01
        rw [contDiffOn_succ_iff_derivWithin hUI]
        refine ⟨fun s hs => ((h_ind m).2.2 s hs).differentiableWithinAt,
          fun h => absurd h WithTop.coe_ne_top, ?_⟩
        exact (ih (m + 1)).congr (fun s hs => ((h_ind m).2.2 s hs).derivWithin (hUI s hs))
    intro m
    exact contDiffOn_infty.mpr (fun k => h_all k m)
  have hc_deriv : ∀ m n, 1 ≤ n → ∀ s ∈ I01, HasDerivWithinAt (c m n) (c (m + 1) n s) I01 s := by
    intro m n hn s hs
    let np : ℝ := (n : ℝ) * Real.pi
    let lam : ℝ := np ^ 2
    let A : ℝ → ℝ := fun τ => a m τ - (-1 : ℝ) ^ n * b m τ
    have hA_cont : ContinuousOn A I01 := (ha_cont m).sub (continuousOn_const.mul (hb_cont m))
    have hrew : ∀ r ∈ I01, c m n r = Real.exp (-lam * r) * (c m n 0 +
        2 * np * ∫ τ in (0 : ℝ)..r, Real.exp (lam * τ) * A τ) := by
      intro r hr
      rw [(h_ind m).1 n hn r hr, mul_add]
      congr 1
      have hmove : Real.exp (-lam * r) * (2 * np * ∫ τ in (0 : ℝ)..r, Real.exp (lam * τ) * A τ) =
          2 * np * (Real.exp (-lam * r) * ∫ τ in (0 : ℝ)..r, Real.exp (lam * τ) * A τ) := by ring
      rw [hmove]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro τ _
      dsimp only [np, lam, A]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hcont_int : ContinuousOn (fun τ => Real.exp (lam * τ) * A τ) I01 :=
      (Continuous.continuousOn (by fun_prop)).mul hA_cont
    have hd_int : HasDerivWithinAt (fun r => ∫ τ in (0 : ℝ)..r, Real.exp (lam * τ) * A τ)
        (Real.exp (lam * s) * A s) I01 s :=
      integral_hasDerivWithinAt_I01 hcont_int hs
    have hd_exp : HasDerivWithinAt (fun r => Real.exp (-lam * r)) (-lam * Real.exp (-lam * s)) I01 s := by
      have h := (((hasDerivAt_id s).const_mul (-lam)).exp).hasDerivWithinAt (s := I01)
      simpa [mul_comm] using h
    have hd_prod := hd_exp.mul ((hd_int.const_mul (2 * np)).const_add (c m n 0))
    have hval : (-lam * Real.exp (-lam * s)) * (c m n 0 + 2 * np * ∫ τ in (0 : ℝ)..s, Real.exp (lam * τ) * A τ) +
        Real.exp (-lam * s) * (2 * np * (Real.exp (lam * s) * A s)) = c (m + 1) n s := by
      rw [hc_ibp' m n hn s hs]
      have h3 := hrew s hs
      have he : Real.exp (-lam * s) * Real.exp (lam * s) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      change (-lam * Real.exp (-lam * s)) * (c m n 0 + 2 * np * ∫ τ in (0 : ℝ)..s, Real.exp (lam * τ) * A τ) +
        Real.exp (-lam * s) * (2 * np * (Real.exp (lam * s) * A s)) = -lam * c m n s + 2 * np * A s
      rw [h3]
      linear_combination 2 * np * A s * he
    rw [hval] at hd_prod
    exact hd_prod.congr hrew (hrew s hs)
  have hc_smooth : ∀ m n, 1 ≤ n → ContDiffOn ℝ (⊤ : ℕ∞) (c m n) I01 := by
    have h_all : ∀ (k : ℕ), ∀ m n, 1 ≤ n → ContDiffOn ℝ (k : ℕ∞) (c m n) I01 := by
      intro k
      induction k with
      | zero =>
        intro m n hn
        exact contDiffOn_zero.mpr (fun s hs => (hc_deriv m n hn s hs).continuousWithinAt)
      | succ k ih =>
        intro m n hn
        change ContDiffOn ℝ ((((k : ℕ) : ℕ∞) : WithTop ℕ∞) + 1) (c m n) I01
        rw [contDiffOn_succ_iff_derivWithin hUI]
        refine ⟨fun s hs => (hc_deriv m n hn s hs).differentiableWithinAt,
          fun h => absurd h WithTop.coe_ne_top, ?_⟩
        exact (ih (m + 1) n hn).congr (fun s hs => (hc_deriv m n hn s hs).derivWithin (hUI s hs))
    intro m n hn
    exact contDiffOn_infty.mpr (fun k => h_all k m n hn)
  have hc_iterDeriv : ∀ j m n, 1 ≤ n → ∀ s ∈ I01, iteratedDerivWithin j (c m n) I01 s = c (m + j) n s := by
    intro j
    induction j with
    | zero => intro m n _ s _; simp
    | succ j ih =>
      intro m n hn s hs
      rw [iteratedDerivWithin_succ]
      have hcongr : derivWithin (iteratedDerivWithin j (c m n) I01) I01 s = derivWithin (c (m + j) n) I01 s :=
        derivWithin_congr (fun r hr => ih m n hn r hr) (ih m n hn s hs)
      rw [hcongr, (hc_deriv (m + j) n hn s hs).derivWithin (hUI s hs), Nat.add_assoc]
  have hc_bound : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → ∀ s ∈ I01, |c m n s| ≤ M := by
    intro m
    obtain ⟨M0, hM0⟩ := isCompact_I01.exists_bound_of_continuousOn
      (hux_smooth (2 * m) 0 ⟨le_rfl, zero_le_one⟩).continuousOn
    obtain ⟨Ma, hMa⟩ := isCompact_I01.exists_bound_of_continuousOn (ha_cont m)
    obtain ⟨Mb, hMb⟩ := isCompact_I01.exists_bound_of_continuousOn (hb_cont m)
    have hM0_0 : 0 ≤ M0 := le_trans (norm_nonneg _) (hM0 0 ⟨le_rfl, zero_le_one⟩)
    have hMa_0 : 0 ≤ Ma := le_trans (norm_nonneg _) (hMa 0 ⟨le_rfl, zero_le_one⟩)
    have hMb_0 : 0 ≤ Mb := le_trans (norm_nonneg _) (hMb 0 ⟨le_rfl, zero_le_one⟩)
    refine ⟨2 * M0 + 2 * (Ma + Mb), by linarith, fun n hn s hs => ?_⟩
    have hnp_pos : 0 < (n : ℝ) * Real.pi := mul_pos (by exact_mod_cast hn) Real.pi_pos
    have hnp_ge1 : 1 ≤ (n : ℝ) * Real.pi := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_gt_three]
    rw [(h_ind m).1 n hn s hs]
    have hterm1 : |Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * s) * c m n 0| ≤ 2 * M0 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.1, sq_nonneg ((n : ℝ) * Real.pi)])
      have hc0_le : |c m n 0| ≤ 2 * M0 := by
        dsimp only [c]
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M0)
          (f := fun x => ux (2 * m) 0 x * Real.sin ((n : ℝ) * Real.pi * x)) (a := 0) (b := 1)
          (fun x hx => by
            rw [uIoc_of_le zero_le_one] at hx
            have h1 := hM0 x ⟨hx.1.le, hx.2⟩
            rw [Real.norm_eq_abs] at h1 ⊢
            rw [abs_mul]
            exact le_trans (mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) hM0_0) (by linarith))
        simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hb
        linarith
      calc Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * s) * |c m n 0|
          ≤ 1 * (2 * M0) := mul_le_mul hexp_le hc0_le (abs_nonneg _) zero_le_one
        _ = 2 * M0 := one_mul _
    have hterm2 : |2 * ((n : ℝ) * Real.pi) * ∫ τ in (0 : ℝ)..s,
        Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * (s - τ)) * (a m τ - (-1 : ℝ) ^ n * b m τ)| ≤ 2 * (Ma + Mb) := by
      let lam := ((n : ℝ) * Real.pi) ^ 2
      have hlam_pos : 0 < lam := sq_pos_of_pos hnp_pos
      rw [abs_mul, abs_of_pos (by linarith)]
      have hsub_s : uIcc 0 s ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le hs.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hs.2
      have hi : IntervalIntegrable (fun τ => Real.exp (-lam * (s - τ)) * (a m τ - (-1 : ℝ) ^ n * b m τ)) volume 0 s :=
        (((Continuous.continuousOn (by fun_prop)).mul ((ha_cont m).sub (continuousOn_const.mul (hb_cont m)))).intervalIntegrable_of_Icc
          zero_le_one).mono_set hsub_s
      have hle1 : |∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * (a m τ - (-1 : ℝ) ^ n * b m τ)| ≤
          ∫ τ in (0 : ℝ)..s, (Ma + Mb) * Real.exp (-lam * (s - τ)) := by
        refine le_trans (intervalIntegral.abs_integral_le_integral_abs hs.1) ?_
        apply intervalIntegral.integral_mono_on hs.1 hi.abs (Continuous.intervalIntegrable (by fun_prop) 0 s)
        intro τ hτ
        have hτI : τ ∈ I01 := ⟨hτ.1, le_trans hτ.2 hs.2⟩
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have ha1 := hMa τ hτI; have hb1 := hMb τ hτI
        rw [Real.norm_eq_abs] at ha1 hb1
        have hA : |a m τ - (-1 : ℝ) ^ n * b m τ| ≤ Ma + Mb := by
          calc |a m τ - (-1 : ℝ) ^ n * b m τ|
              ≤ |a m τ| + |(-1 : ℝ) ^ n * b m τ| := abs_sub _ _
            _ = |a m τ| + |b m τ| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            _ ≤ Ma + Mb := add_le_add ha1 hb1
        nlinarith [Real.exp_pos (-lam * (s - τ))]
      have hint_exp : ∫ τ in (0 : ℝ)..s, (Ma + Mb) * Real.exp (-lam * (s - τ)) =
          ((Ma + Mb) / lam) * (1 - Real.exp (-lam * s)) := by
        have hG : ∀ τ ∈ uIcc 0 s, HasDerivAt (fun τ => ((Ma + Mb) / lam) * Real.exp (-lam * (s - τ)))
            ((Ma + Mb) * Real.exp (-lam * (s - τ))) τ := by
          intro τ _
          have hsub_d : HasDerivAt (fun τ : ℝ => s - τ) (-1) τ := (hasDerivAt_id τ).const_sub s
          have hlin : HasDerivAt (fun τ : ℝ => -lam * (s - τ)) lam τ := by
            simpa using hsub_d.const_mul (-lam)
          have h := (hlin.exp).const_mul ((Ma + Mb) / lam)
          have hval : (Ma + Mb) / lam * (Real.exp (-lam * (s - τ)) * lam) = (Ma + Mb) * Real.exp (-lam * (s - τ)) := by
            field_simp [hlam_pos.ne']
          rwa [hval] at h
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
          (Continuous.intervalIntegrable (by fun_prop) 0 s)
        rw [hftc]; simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]; ring
      rw [hint_exp] at hle1
      have h1e : 1 - Real.exp (-lam * s) ≤ 1 := by linarith [Real.exp_pos (-lam * s)]
      have hle2 : ((Ma + Mb) / lam) * (1 - Real.exp (-lam * s)) ≤ (Ma + Mb) / lam :=
        mul_le_of_le_one_right (div_nonneg (by linarith) hlam_pos.le) h1e
      have hle3 : 2 * ((n : ℝ) * Real.pi) * ((Ma + Mb) / lam) = 2 * (Ma + Mb) / ((n : ℝ) * Real.pi) := by
        dsimp only [lam]; field_simp [hnp_pos.ne']
      have hle4 : 2 * (Ma + Mb) / ((n : ℝ) * Real.pi) ≤ 2 * (Ma + Mb) :=
        div_le_self (by linarith) hnp_ge1
      calc 2 * ((n : ℝ) * Real.pi) * |∫ τ in (0 : ℝ)..s, Real.exp (-lam * (s - τ)) * (a m τ - (-1 : ℝ) ^ n * b m τ)|
          ≤ 2 * ((n : ℝ) * Real.pi) * ((Ma + Mb) / lam) :=
            mul_le_mul_of_nonneg_left (le_trans hle1 hle2) (by linarith)
        _ ≤ 2 * (Ma + Mb) := by linarith
    exact le_trans (abs_add_le _ _) (add_le_add hterm1 hterm2)
  rw [contDiffOn_infty]
  suffices h2N : ∀ N : ℕ, ContDiffOn ℝ ((2 * N : ℕ) : ℕ∞) (fun p : ℝ × ℝ => u p.1 p.2) Q01 by
    intro k
    exact (h2N k).of_le (by exact_mod_cast (show k ≤ 2 * k by omega))
  intro N
  let P : ℝ × ℝ → ℝ := fun p => ∑ m ∈ Finset.range (N + 1), (a m p.1 * bdryP m p.2 + b m p.1 * bdryQ m p.2)
  have hP_smooth : ContDiffOn ℝ (⊤ : ℕ∞) P Q01 := by
    refine ContDiffOn.sum (fun m _ => ?_)
    have ha1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => a m p.1) Q01 :=
      (ha_smooth m).comp contDiffOn_fst (fun p hp => hp.1)
    have hb1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => b m p.1) Q01 :=
      (hb_smooth m).comp contDiffOn_fst (fun p hp => hp.1)
    have hp1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => bdryP m p.2) Q01 :=
      (bdryP_contDiff m).contDiffOn.comp contDiffOn_snd (fun _ _ => mem_univ _)
    have hq1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => bdryQ m p.2) Q01 :=
      (bdryQ_contDiff m).contDiffOn.comp contDiffOn_snd (fun _ _ => mem_univ _)
    exact (ha1.mul hp1).add (hb1.mul hq1)
  let r : ℝ × ℝ → ℝ := fun p => u p.1 p.2 - P p
  have hr0 : ∀ s ∈ I01, r (s, 0) = 0 := by
    intro s _
    have hP0 : P (s, 0) = u s 0 := by
      dsimp only [P]
      rw [Finset.sum_range_succ']
      have hrest : ∑ m ∈ Finset.range N, (a (m + 1) s * bdryP (m + 1) 0 + b (m + 1) s * bdryQ (m + 1) 0) = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        simp [bdryQ, bdryP_succ_zero, bdryP_succ_one]
      rw [hrest, zero_add]
      simp [bdryQ, bdryP, a, ux]
    simp [r, hP0]
  have hr1 : ∀ s ∈ I01, r (s, 1) = 0 := by
    intro s _
    have hP1 : P (s, 1) = u s 1 := by
      dsimp only [P]
      rw [Finset.sum_range_succ']
      have hrest : ∑ m ∈ Finset.range N, (a (m + 1) s * bdryP (m + 1) 1 + b (m + 1) s * bdryQ (m + 1) 1) = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        simp [bdryQ, bdryP_succ_zero, bdryP_succ_one]
      rw [hrest, zero_add]
      simp [bdryQ, bdryP, b, ux]
    simp [r, hP1]
  have hr_coeff : ∀ s ∈ I01, ∀ n : ℕ, 1 ≤ n →
      2 * ∫ x in (0 : ℝ)..1, r (s, x) * Real.sin ((n : ℝ) * Real.pi * x) =
        ((-1 : ℝ) ^ (N + 1) / ((n : ℝ) * Real.pi) ^ (2 * N + 2)) * c (N + 1) n s := by
    intro s hs n hn
    have hnp : (n : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
    have hP_int : 2 * ∫ x in (0 : ℝ)..1, P (s, x) * Real.sin ((n : ℝ) * Real.pi * x) =
        ∑ m ∈ Finset.range (N + 1),
          ((-1 : ℝ) ^ m * 2 / ((n : ℝ) * Real.pi) ^ (2 * m + 1)) * (a m s - (-1 : ℝ) ^ n * b m s) := by
      dsimp only [P]
      simp_rw [Finset.sum_mul]
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [show (fun x => (a m s * bdryP m x + b m s * bdryQ m x) * Real.sin ((n : ℝ) * Real.pi * x)) =
            (fun x => a m s * (bdryP m x * Real.sin ((n : ℝ) * Real.pi * x)) +
              b m s * (bdryQ m x * Real.sin ((n : ℝ) * Real.pi * x))) by ext x; ring]
        have hcP : Continuous (fun x => a m s * (bdryP m x * Real.sin ((n : ℝ) * Real.pi * x))) :=
          continuous_const.mul ((bdryP_contDiff m).continuous.mul (by fun_prop))
        have hcQ : Continuous (fun x => b m s * (bdryQ m x * Real.sin ((n : ℝ) * Real.pi * x))) :=
          continuous_const.mul ((bdryQ_contDiff m).continuous.mul (by fun_prop))
        rw [intervalIntegral.integral_add (hcP.intervalIntegrable 0 1) (hcQ.intervalIntegrable 0 1),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hp := bdryP_sine_integral m hn
        have hq := bdryQ_sine_integral m hn
        have h1 : 2 * ((a m s * ∫ x in (0 : ℝ)..1, bdryP m x * Real.sin ((n : ℝ) * Real.pi * x)) +
            b m s * ∫ x in (0 : ℝ)..1, bdryQ m x * Real.sin ((n : ℝ) * Real.pi * x)) =
            a m s * (2 * ∫ x in (0 : ℝ)..1, bdryP m x * Real.sin ((n : ℝ) * Real.pi * x)) +
            b m s * (2 * ∫ x in (0 : ℝ)..1, bdryQ m x * Real.sin ((n : ℝ) * Real.pi * x)) := by ring
        rw [h1, hp, hq, pow_succ]
        field_simp [hnp]
        ring
      · intro m _
        exact Continuous.intervalIntegrable
          ((((bdryP_contDiff m).continuous.const_mul _).add
            ((bdryQ_contDiff m).continuous.const_mul _)).mul (by fun_prop)) 0 1
    have htele : ∀ K : ℕ,
        c 0 n s - ∑ m ∈ Finset.range K,
          ((-1 : ℝ) ^ m * 2 / ((n : ℝ) * Real.pi) ^ (2 * m + 1)) * (a m s - (-1 : ℝ) ^ n * b m s) =
        ((-1 : ℝ) ^ K / ((n : ℝ) * Real.pi) ^ (2 * K)) * c K n s := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ← sub_sub, ih, hc_ibp K n hn s hs]
        rw [pow_succ, show 2 * (K + 1) = 2 * K + 2 by omega, pow_add, pow_add, pow_one]
        field_simp [hnp]
        ring
    have hr_split : 2 * ∫ x in (0 : ℝ)..1, r (s, x) * Real.sin ((n : ℝ) * Real.pi * x) =
        c 0 n s - 2 * ∫ x in (0 : ℝ)..1, P (s, x) * Real.sin ((n : ℝ) * Real.pi * x) := by
      dsimp only [r, c, ux]
      have hi1 : IntervalIntegrable (fun x => u s x * Real.sin ((n : ℝ) * Real.pi * x)) volume 0 1 :=
        ((hu_smooth_x s hs).continuousOn.mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable_of_Icc zero_le_one
      have hi2 : IntervalIntegrable (fun x => P (s, x) * Real.sin ((n : ℝ) * Real.pi * x)) volume 0 1 :=
        ((hP_smooth.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          (fun x hx => ⟨hs, hx⟩)).mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable_of_Icc zero_le_one
      have hrew : (fun x => (u s x - P (s, x)) * Real.sin ((n : ℝ) * Real.pi * x)) =
          (fun x => u s x * Real.sin ((n : ℝ) * Real.pi * x) - P (s, x) * Real.sin ((n : ℝ) * Real.pi * x)) := by
        ext x; ring
      rw [hrew, intervalIntegral.integral_sub hi1 hi2]
      simp only [Nat.mul_zero, iteratedDerivWithin_zero]; ring
    rw [hr_split, hP_int, htele (N + 1)]
    rfl
  let coeff : ℕ → ℝ → ℝ := fun n s =>
    if n = 0 then 0 else ((-1 : ℝ) ^ (N + 1) / ((n : ℝ) * Real.pi) ^ (2 * N + 2)) * c (N + 1) n s
  let g : ℕ → ℝ × ℝ → ℝ := fun n p => coeff n p.1 * Real.sin ((n : ℝ) * Real.pi * p.2)
  have hr_eq_tsum : ∀ p ∈ Q01, r p = ∑' n, g n p := by
    intro p hp
    obtain ⟨M, hM0, hM⟩ := hc_bound (N + 1)
    have hsum_d : Summable (fun n : ℕ => ‖coeff n p.1‖) := by
      have hinv2 : Summable (fun n : ℕ => M / ((n : ℝ) ^ 2)) :=
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left M
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hinv2
      by_cases hn : n = 0
      · simp [coeff, hn]
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        have hnp_ge : (n : ℝ) ≤ (n : ℝ) * Real.pi := by
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith [Real.pi_gt_three]
        have hnp_ge1 : 1 ≤ (n : ℝ) * Real.pi := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          nlinarith [Real.pi_gt_three]
        have hpow_ge : (n : ℝ) ^ 2 ≤ ((n : ℝ) * Real.pi) ^ (2 * N + 2) := by
          calc (n : ℝ) ^ 2 ≤ ((n : ℝ) * Real.pi) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
            _ ≤ ((n : ℝ) * Real.pi) ^ (2 * N + 2) :=
              pow_le_pow_right₀ hnp_ge1 (by omega)
        simp only [coeff, hn, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg,
          abs_one, one_pow, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * Real.pi)]
        calc 1 / ((n : ℝ) * Real.pi) ^ (2 * N + 2) * |c (N + 1) n p.1|
            ≤ 1 / ((n : ℝ) ^ 2) * M := by
              apply mul_le_mul (one_div_le_one_div_of_le (by positivity) hpow_ge)
                (hM n hn1 p.1 hp.1) (abs_nonneg _) (by positivity)
          _ = M / (n : ℝ) ^ 2 := by ring
    have hr_cont_x : ContinuousOn (fun x => r (p.1, x)) I01 :=
      ((hu_smooth_x p.1 hp.1).continuousOn).sub
        (hP_smooth.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨hp.1, hx⟩))
    have hinv := fourier_sine_eq hr_cont_x (hr0 p.1 hp.1) (hr1 p.1 hp.1)
      (fun n hn => by
        have hn0 : n ≠ 0 := by omega
        simp only [coeff, hn0, ↓reduceIte]
        exact (hr_coeff p.1 hp.1 n hn).symm)
      hsum_d p.2 hp.2
    rw [hinv]
    congr 1; ext n
    by_cases hn : n = 0
    · simp [g, coeff, hn]
    · simp [g, hn]
  have hM_exists : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → ∀ s ∈ I01, |c (N + 1 + j) n s| ≤ M :=
    fun j => hc_bound (N + 1 + j)
  choose M_arr hM_nn hM_bd using hM_exists
  have h_fst_bound : ∀ {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ I01) (j : ℕ) (p : ℝ × ℝ),
      p ∈ Q01 → ‖iteratedFDerivWithin ℝ j (fun q : ℝ × ℝ => φ q.1) Q01 p‖ ≤ |iteratedDerivWithin j φ I01 p.1| := by
    intro φ hφ j p hp
    let L : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by
      simp [L, Prod.norm_def])
    have hle : ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hft := (((hφ.of_le hle).ftaylorSeriesWithin hUI).compContinuousLinearMap L).mono
      (show Q01 ⊆ L ⁻¹' I01 from fun q hq => hq.1)
    have heq := (hft.eq_iteratedFDerivWithin_of_uniqueDiffOn (n := j) le_rfl hUQ hp).symm
    change ‖iteratedFDerivWithin ℝ j (φ ∘ L) Q01 p‖ ≤ _
    rw [heq]
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDerivWithin ℝ j φ I01 p.1) (fun _ : Fin j => L)
    have hprod : ∏ _i : Fin j, ‖L‖ ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)
    have hnorm_id : ‖iteratedFDerivWithin ℝ j φ I01 p.1‖ = |iteratedDerivWithin j φ I01 p.1| := by
      rw [← Real.norm_eq_abs, norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    calc ‖(iteratedFDerivWithin ℝ j φ I01 p.1).compContinuousLinearMap fun _ => L‖
        ≤ ‖iteratedFDerivWithin ℝ j φ I01 p.1‖ * ∏ _i : Fin j, ‖L‖ := h1
      _ ≤ ‖iteratedFDerivWithin ℝ j φ I01 p.1‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = |iteratedDerivWithin j φ I01 p.1| := by rw [mul_one, hnorm_id]
  have h_sin_bound : ∀ (α : ℝ) (j : ℕ) (p : ℝ × ℝ), p ∈ Q01 →
      ‖iteratedFDerivWithin ℝ j (fun q : ℝ × ℝ => Real.sin (α * q.2)) Q01 p‖ ≤ |α| ^ j := by
    intro α j p hp
    let ψ : ℝ → ℝ := fun x => Real.sin (α * x)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by fun_prop
    let L : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by
      simp [L, Prod.norm_def])
    have hle : ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hft := ((((hψ.contDiffOn (s := univ)).of_le hle).ftaylorSeriesWithin uniqueDiffOn_univ).compContinuousLinearMap L).mono
      (subset_univ Q01)
    have heq := (hft.eq_iteratedFDerivWithin_of_uniqueDiffOn (n := j) le_rfl hUQ hp).symm
    change ‖iteratedFDerivWithin ℝ j (ψ ∘ L) Q01 p‖ ≤ _
    rw [heq]
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDerivWithin ℝ j ψ univ p.2) (fun _ : Fin j => L)
    have hprod : ∏ _i : Fin j, ‖L‖ ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)
    have hsin_iter : ∀ k : ℕ, ∀ x : ℝ, |iteratedDeriv k ψ x| ≤ |α| ^ k := by
      have hsc : ∀ k : ℕ, ∀ x : ℝ,
          |iteratedDeriv k (fun y => Real.sin (α * y)) x| ≤ |α| ^ k ∧
          |iteratedDeriv k (fun y => Real.cos (α * y)) x| ≤ |α| ^ k := by
        intro k
        induction k with
        | zero =>
          intro x; simp [Real.abs_sin_le_one, Real.abs_cos_le_one]
        | succ k ih =>
          intro x
          rw [iteratedDeriv_succ', iteratedDeriv_succ']
          have hds : deriv (fun y => Real.sin (α * y)) = fun y => α * Real.cos (α * y) := by
            ext y
            have hlin : HasDerivAt (fun z : ℝ => α * z) α y := by
              simpa using (hasDerivAt_id y).const_mul α
            simpa [mul_comm] using hlin.sin.deriv
          have hdc : deriv (fun y => Real.cos (α * y)) = fun y => -α * Real.sin (α * y) := by
            ext y
            have hlin : HasDerivAt (fun z : ℝ => α * z) α y := by
              simpa using (hasDerivAt_id y).const_mul α
            have h := hlin.cos.deriv
            rw [h]; ring
          rw [hds, hdc, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
              abs_mul, abs_mul, abs_neg, pow_succ']
          exact ⟨mul_le_mul_of_nonneg_left (ih x).2 (abs_nonneg α),
            mul_le_mul_of_nonneg_left (ih x).1 (abs_nonneg α)⟩
      exact fun k x => (hsc k x).1
    have hnorm_id : ‖iteratedFDerivWithin ℝ j ψ univ p.2‖ = |iteratedDeriv j ψ p.2| := by
      rw [iteratedFDerivWithin_univ, ← Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    calc ‖(iteratedFDerivWithin ℝ j ψ univ p.2).compContinuousLinearMap fun _ => L‖
        ≤ ‖iteratedFDerivWithin ℝ j ψ univ p.2‖ * ∏ _i : Fin j, ‖L‖ := h1
      _ ≤ ‖iteratedFDerivWithin ℝ j ψ univ p.2‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = |iteratedDeriv j ψ p.2| := by rw [mul_one, hnorm_id]
      _ ≤ |α| ^ j := hsin_iter j p.2
  let C_k : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * M_arr j
  let v : ℕ → ℕ → ℝ := fun k n => if n = 0 then 0 else C_k k / (n : ℝ) ^ 2
  have hv_sum : ∀ k ≤ 2 * N, Summable (v k) := by
    intro k _
    have hinv2 : Summable (fun n : ℕ => C_k k / (n : ℝ) ^ 2) :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (C_k k)
    refine hinv2.congr (fun n => ?_)
    by_cases hn : n = 0 <;> simp [v, hn]
  have hg_smooth : ∀ n, ContDiffOn ℝ ((2 * N : ℕ) : ℕ∞) (g n) Q01 := by
    intro n
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (coeff n) I01 := by
      by_cases hn : n = 0
      · simp only [coeff, hn, ↓reduceIte]; exact contDiffOn_const
      · simp only [coeff, hn, ↓reduceIte]
        exact contDiffOn_const.mul (hc_smooth (N + 1) n (Nat.pos_of_ne_zero hn))
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (g n) Q01 :=
      (h1.comp contDiffOn_fst (fun p hp => hp.1)).mul
        ((ContDiff.sin (contDiff_const.mul contDiff_snd)).contDiffOn)
    exact h2.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg_bound : ∀ k ≤ 2 * N, ∀ n, ∀ p ∈ Q01, ‖iteratedFDerivWithin ℝ k (g n) Q01 p‖ ≤ v k n := by
    intro k hk n p hp
    by_cases hn : n = 0
    · have hg0 : g 0 = fun _ => (0 : ℝ) := by ext q; simp [g, coeff]
      rw [hn, hg0, iteratedFDerivWithin_fun_zero]
      simp [v]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hcoeff_sm : ContDiffOn ℝ (⊤ : ℕ∞) (coeff n) I01 := by
        simp only [coeff, hn, ↓reduceIte]
        exact contDiffOn_const.mul (hc_smooth (N + 1) n hn1)
      have hA_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => coeff n q.1) Q01 :=
        hcoeff_sm.comp contDiffOn_fst (fun q hq => hq.1)
      have hB_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Real.sin ((n : ℝ) * Real.pi * q.2)) Q01 :=
        (ContDiff.sin (contDiff_const.mul contDiff_snd)).contDiffOn
      have hleib := norm_iteratedFDerivWithin_mul_le hA_sm hB_sm hUQ hp
        (WithTop.coe_le_coe.mpr le_top : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
      have hnp_pos : 0 < (n : ℝ) * Real.pi := mul_pos (by exact_mod_cast hn1) Real.pi_pos
      have hnp_ge1 : 1 ≤ (n : ℝ) * Real.pi := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith [Real.pi_gt_three]
      simp only [v, hn, ↓reduceIte, C_k]
      rw [Finset.sum_div]
      refine le_trans hleib (Finset.sum_le_sum fun j hj => ?_)
      have hb1 := h_fst_bound hcoeff_sm j p hp
      have hb2 := h_sin_bound ((n : ℝ) * Real.pi) (k - j) p hp
      rw [abs_of_pos hnp_pos] at hb2
      have hiter_c : |iteratedDerivWithin j (coeff n) I01 p.1| ≤
          M_arr j / ((n : ℝ) * Real.pi) ^ (2 * N + 2) := by
        have hconst_eq : coeff n = fun s => ((-1 : ℝ) ^ (N + 1) / ((n : ℝ) * Real.pi) ^ (2 * N + 2)) * c (N + 1) n s := by
          ext s; simp [coeff, hn]
        rw [hconst_eq, iteratedDerivWithin_const_mul_field (s := I01),
            hc_iterDeriv j (N + 1) n hn1 p.1 hp.1, abs_mul, abs_div]
        simp only [abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hnp_pos]
        have := hM_bd j n hn1 p.1 hp.1
        calc 1 / ((n : ℝ) * Real.pi) ^ (2 * N + 2) * |c (N + 1 + j) n p.1|
            ≤ 1 / ((n : ℝ) * Real.pi) ^ (2 * N + 2) * M_arr j :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = M_arr j / ((n : ℝ) * Real.pi) ^ (2 * N + 2) := by ring
      have hpow_ratio : ((n : ℝ) * Real.pi) ^ (k - j) / ((n : ℝ) * Real.pi) ^ (2 * N + 2) ≤ 1 / (n : ℝ) ^ 2 := by
        have hkj : k - j ≤ 2 * N := le_trans (Nat.sub_le k j) hk
        have h1 : ((n : ℝ) * Real.pi) ^ (k - j) * (n : ℝ) ^ 2 ≤ ((n : ℝ) * Real.pi) ^ (2 * N + 2) := by
          calc ((n : ℝ) * Real.pi) ^ (k - j) * (n : ℝ) ^ 2
              ≤ ((n : ℝ) * Real.pi) ^ (2 * N) * ((n : ℝ) * Real.pi) ^ 2 := by
                apply mul_le_mul (pow_le_pow_right₀ hnp_ge1 hkj)
                  (pow_le_pow_left₀ (Nat.cast_nonneg n) (by nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) n]) 2)
                  (sq_nonneg _) (by positivity)
            _ = ((n : ℝ) * Real.pi) ^ (2 * N + 2) := by rw [← pow_add]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc (k.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j (fun q : ℝ × ℝ => coeff n q.1) Q01 p‖ *
            ‖iteratedFDerivWithin ℝ (k - j) (fun q : ℝ × ℝ => Real.sin ((n : ℝ) * Real.pi * q.2)) Q01 p‖
          ≤ (k.choose j : ℝ) * (M_arr j / ((n : ℝ) * Real.pi) ^ (2 * N + 2)) * ((n : ℝ) * Real.pi) ^ (k - j) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left (le_trans hb1 hiter_c) (Nat.cast_nonneg _))
              hb2 (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hM_nn j) (by positivity)))
        _ = (k.choose j : ℝ) * M_arr j * (((n : ℝ) * Real.pi) ^ (k - j) / ((n : ℝ) * Real.pi) ^ (2 * N + 2)) := by ring
        _ ≤ (k.choose j : ℝ) * M_arr j * (1 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hpow_ratio (mul_nonneg (Nat.cast_nonneg _) (hM_nn j))
        _ = (k.choose j : ℝ) * M_arr j / (n : ℝ) ^ 2 := by ring
  have hr_smooth : ContDiffOn ℝ ((2 * N : ℕ) : ℕ∞) r Q01 :=
    (contDiffOn_tsum_Q01 hg_smooth hv_sum hg_bound).congr (fun p hp => hr_eq_tsum p hp)
  have hu_eq : ∀ p ∈ Q01, u p.1 p.2 = r p + P p := fun p _ => by simp [r]
  exact (hr_smooth.add (hP_smooth.of_le (WithTop.coe_le_coe.mpr le_top))).congr hu_eq

/-! ## Section 6: Main Proof of MO 447313 (Step A + Cole–Hopf + Heat Regularity) -/

private lemma main_stepA
    (f : ℝ → ℝ → ℝ)
    (hf_smooth_x : ∀ t ∈ I01, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f t x) I01)
    (hf_ac_t : ∀ k : ℕ, ∀ x ∈ I01,
      AbsolutelyContinuousOnInterval (fun t => iteratedDerivWithin k (f t) I01 x) 0 1)
    (h_mixed_cont : ∃ h : ℝ × ℝ → ℝ, ContinuousOn h Q01 ∧
      ∀ᵐ p ∂(volume.restrict Q01),
        deriv (fun t => iteratedDerivWithin 1 (f t) I01 p.2) p.1 = h p)
    (h_pde : ∀ᵐ p ∂(volume.restrict Q01),
      deriv (fun t => f t p.2) p.1 =
        -(iteratedDerivWithin 2 (f p.1) I01 p.2) +
          3 * f p.1 p.2 * iteratedDerivWithin 1 (f p.1) I01 p.2) :
    ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) Q01 ∧
    ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin 1 (f p.1) I01 p.2) Q01 ∧
    ∃ g : ℝ × ℝ → ℝ, ContinuousOn g Q01 ∧
      (∀ t ∈ I01, ∀ x ∈ I01, HasDerivWithinAt (fun s => f s x) (g (t, x)) I01 t) ∧
      (∀ᵐ p ∂(volume.restrict Q01), deriv (fun s => f s p.2) p.1 = g p) ∧
      (∀ t ∈ I01, ∀ x ∈ I01,
        g (t, x) = -(iteratedDerivWithin 2 (f t) I01 x) +
          3 * f t x * iteratedDerivWithin 1 (f t) I01 x) := by
  obtain ⟨h, hh_cont, hh_ae⟩ := h_mixed_cont
  let fx : ℕ → ℝ → ℝ → ℝ := fun k t x => iteratedDerivWithin k (f t) I01 x
  have hfx_smooth : ∀ k t, t ∈ I01 → ContDiffOn ℝ (⊤ : ℕ∞) (fx k t) I01 :=
    fun k t ht => contDiffOn_iteratedDerivWithin_I01 (hf_smooth_x t ht) k
  have hfx_deriv : ∀ k t, t ∈ I01 → ∀ x ∈ I01, HasDerivWithinAt (fx k t) (fx (k + 1) t x) I01 x := by
    intro k t ht x hx
    have hhd := ((hfx_smooth k t ht).differentiableOn (by simp) x hx).hasDerivWithinAt
    rw [← iteratedDerivWithin_succ] at hhd
    exact hhd
  have hfx_cont_t : ∀ k x, x ∈ I01 → ContinuousOn (fun t => fx k t x) I01 := fun k x hx => by
    simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using (hf_ac_t k x hx).continuousOn
  -- Step A.1: `fx 1 t x = fx 1 0 x + ∫_0^t h(s, x) ds` for ALL `(t, x) ∈ Q01`!
  have hfx1_eq : ∀ t ∈ I01, ∀ x ∈ I01, fx 1 t x = fx 1 0 x + ∫ s in (0 : ℝ)..t, h (s, x) := by
    have h_ae_x := ae_x_ae_t_of_ae_Q01 (P := fun t x => deriv (fun s => fx 1 s x) t = h (t, x)) hh_ae
    have h_for_ae_x : ∀ᵐ x ∂(volume.restrict I01), ∀ t ∈ I01, fx 1 t x = fx 1 0 x + ∫ s in (0 : ℝ)..t, h (s, x) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, h_ae_x] with x hx hxt
      have hhx : ContinuousOn (fun s => h (s, x)) I01 :=
        hh_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hx⟩)
      exact (ac_eq_integral_of_ae_deriv_eq_cont (hf_ac_t 1 x hx) hhx hxt).1
    intro t ht
    have hae_t : ∀ᵐ x ∂(volume.restrict I01), fx 1 t x = fx 1 0 x + ∫ s in (0 : ℝ)..t, h (s, x) :=
      h_for_ae_x.mono (fun x hx => hx t ht)
    have hc1 : ContinuousOn (fun x => fx 1 t x) I01 := (hfx_smooth 1 t ht).continuousOn
    have hc2 : ContinuousOn (fun x => fx 1 0 x + ∫ s in (0 : ℝ)..t, h (s, x)) I01 :=
      (hfx_smooth 1 0 ⟨le_rfl, zero_le_one⟩).continuousOn.add
        ((continuousOn_integral_fst hh_cont).comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht, hx⟩))
    exact eqOn_I01_of_ae_eq hc1 hc2 hae_t
  have hfx1_cont : ContinuousOn (fun p : ℝ × ℝ => fx 1 p.1 p.2) Q01 := by
    have h0 : ContinuousOn (fun p : ℝ × ℝ => fx 1 0 p.2 + ∫ s in (0 : ℝ)..p.1, h (s, p.2)) Q01 :=
      ((hfx_smooth 1 0 ⟨le_rfl, zero_le_one⟩).continuousOn.comp continuousOn_snd (fun p hp => hp.2)).add
        (continuousOn_integral_fst hh_cont)
    exact h0.congr (fun p hp => hfx1_eq p.1 hp.1 p.2 hp.2)
  have hfx1_deriv_t : ∀ x ∈ I01, ∀ t ∈ I01, HasDerivWithinAt (fun s => fx 1 s x) (h (t, x)) I01 t := by
    intro x hx t ht
    have hhx : ContinuousOn (fun s => h (s, x)) I01 :=
      hh_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hx⟩)
    have hhd : HasDerivWithinAt (fun s => fx 1 0 x + ∫ r in (0 : ℝ)..s, h (r, x)) (h (t, x)) I01 t := by
      simpa using (integral_hasDerivWithinAt_I01 hhx ht).const_add (fx 1 0 x)
    exact hhd.congr (fun s hs => hfx1_eq s hs x hx) (hfx1_eq t ht x hx)
  -- Step A.2: `f t x = f t 0 + ∫_0^x fx 1 t y dy` everywhere on `Q01`, so `f` is jointly continuous!
  have hf_eq_int : ∀ t ∈ I01, ∀ x ∈ I01, f t x = f t 0 + ∫ y in (0 : ℝ)..x, fx 1 t y := by
    intro t ht x hx
    have hftc := integral_eq_sub_of_hasDerivWithinAt_I01 (hfx_deriv 0 t ht)
      (hfx_smooth 1 t ht).continuousOn ⟨le_rfl, zero_le_one⟩ hx
    simp only [fx, iteratedDerivWithin_zero] at hftc
    linarith
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) Q01 := by
    have h0 : ContinuousOn (fun p : ℝ × ℝ => f p.1 0 + ∫ y in (0 : ℝ)..p.2, fx 1 p.1 y) Q01 :=
      ((hfx_cont_t 0 0 ⟨le_rfl, zero_le_one⟩).comp continuousOn_fst (fun p hp => hp.1)).add
        (continuousOn_integral_snd hfx1_cont)
    exact h0.congr (fun p hp => hf_eq_int p.1 hp.1 p.2 hp.2)
  let H : ℝ × ℝ → ℝ := fun p => ∫ y in (0 : ℝ)..p.2, h (p.1, y)
  have hH_cont : ContinuousOn H Q01 := continuousOn_integral_snd hh_cont
  have hInt_deriv_t : ∀ x ∈ I01, ∀ t ∈ I01,
      HasDerivWithinAt (fun s => ∫ y in (0 : ℝ)..x, fx 1 s y) (H (t, x)) I01 t :=
    fun x hx t ht => hasDerivWithinAt_integral_param hfx1_cont hh_cont hfx1_deriv_t ⟨le_rfl, zero_le_one⟩ hx ht
  -- Step A.3: Pick a Fubini-generic `x₀ ∈ I01` where the PDE holds for a.e. `t ∈ I01`!
  obtain ⟨x₀, hx₀, hx₀_ae⟩ := exists_mem_I01_of_ae
    (ae_x_ae_t_of_ae_Q01 (P := fun t x => deriv (fun s => f s x) t = -(fx 2 t x) + 3 * f t x * fx 1 t x) h_pde)
  let g₀ : ℝ → ℝ := fun t => -(fx 2 t x₀) + 3 * f t x₀ * fx 1 t x₀ - H (t, x₀)
  have hg₀_cont : ContinuousOn g₀ I01 :=
    (((hfx_cont_t 2 x₀ hx₀).neg).add
      ((continuousOn_const.mul (hfx_cont_t 0 x₀ hx₀)).mul (hfx_cont_t 1 x₀ hx₀))).sub
      (hH_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hx₀⟩))
  have hg₀_ae : ∀ᵐ t ∂(volume.restrict I01), deriv (fun s => f s 0) t = g₀ t := by
    have hd0 : ∀ᵐ t ∂(volume.restrict I01), DifferentiableAt ℝ (fun s => f s 0) t := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(hf_ac_t 0 0 ⟨le_rfl, zero_le_one⟩).ae_differentiableAt] with t ht htI
      exact ht (by rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])
    filter_upwards [ae_mem_Ioo_of_restrict_I01, hd0, hx₀_ae] with t ht hd0_t hpde_t
    have htI : t ∈ I01 := ⟨ht.1.le, ht.2.le⟩
    have h1 : HasDerivAt (fun s => f s 0) (deriv (fun s => f s 0) t) t := hd0_t.hasDerivAt
    have h2 : HasDerivAt (fun s => ∫ y in (0 : ℝ)..x₀, fx 1 s y) (H (t, x₀)) t :=
      (hInt_deriv_t x₀ hx₀ t htI).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hsum_d : HasDerivAt (fun s => f s x₀) (deriv (fun s => f s 0) t + H (t, x₀)) t := by
      refine (h1.add h2).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact hf_eq_int s hs x₀ hx₀
    have heq := hsum_d.deriv
    dsimp only [g₀]
    linarith
  have hf0_deriv := (ac_eq_integral_of_ae_deriv_eq_cont (hf_ac_t 0 0 ⟨le_rfl, zero_le_one⟩) hg₀_cont hg₀_ae).2
  let g : ℝ × ℝ → ℝ := fun p => g₀ p.1 + H p
  have hg_cont : ContinuousOn g Q01 :=
    (hg₀_cont.comp continuousOn_fst (fun p hp => hp.1)).add hH_cont
  have hf_deriv_t : ∀ t ∈ I01, ∀ x ∈ I01, HasDerivWithinAt (fun s => f s x) (g (t, x)) I01 t := by
    intro t ht x hx
    exact ((hf0_deriv t ht).add (hInt_deriv_t x hx t ht)).congr
      (fun s hs => hf_eq_int s hs x hx) (hf_eq_int t ht x hx)
  have hg_ae : ∀ᵐ p ∂(volume.restrict Q01), deriv (fun s => f s p.2) p.1 = g p := by
    have hbdry_zero : volume (({(0 : ℝ), 1} : Set ℝ) ×ˢ I01) = 0 := by
      have : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      rw [this, Measure.prod_prod]
      have h01 : volume ({(0 : ℝ), 1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
      simp [h01]
    have hae_int : ∀ᵐ p ∂(volume.restrict Q01), p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ I01 := by
      rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
      have hne_bdry : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∉ ({(0 : ℝ), 1} : Set ℝ) ×ˢ I01 := by
        rw [ae_iff]
        convert hbdry_zero using 2
        ext p; simp
      filter_upwards [hne_bdry] with p hp hpQ
      exact ⟨⟨lt_of_le_of_ne hpQ.1.1 (fun h => hp ⟨Or.inl h.symm, hpQ.2⟩),
              lt_of_le_of_ne hpQ.1.2 (fun h => hp ⟨Or.inr h, hpQ.2⟩)⟩, hpQ.2⟩
    filter_upwards [hae_int] with p ⟨hp1, hp2⟩
    exact ((hf_deriv_t p.1 ⟨hp1.1.le, hp1.2.le⟩ p.2 hp2).hasDerivAt (Icc_mem_nhds hp1.1 hp1.2)).deriv
  -- Pointwise PDE EVERYWHERE on `Q01`:
  have hpde_everywhere : ∀ t ∈ I01, ∀ x ∈ I01, g (t, x) = -(fx 2 t x) + 3 * f t x * fx 1 t x := by
    have h_ae_eq : ∀ᵐ p ∂(volume.restrict Q01), g p = -(fx 2 p.1 p.2) + 3 * f p.1 p.2 * fx 1 p.1 p.2 := by
      filter_upwards [hg_ae, h_pde] with p hp1 hp2
      rw [← hp1, hp2]
    have h_ae_t_x := ae_t_ae_x_of_ae_Q01 (P := fun t x => g (t, x) = -(fx 2 t x) + 3 * f t x * fx 1 t x) h_ae_eq
    have h_ae_t_all_x : ∀ᵐ t ∂(volume.restrict I01), ∀ x ∈ I01,
        g (t, x) = -(fx 2 t x) + 3 * f t x * fx 1 t x := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, h_ae_t_x] with t ht htx
      have hc1 : ContinuousOn (fun x => g (t, x)) I01 :=
        hg_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht, hx⟩)
      have hc2 : ContinuousOn (fun x => -(fx 2 t x) + 3 * f t x * fx 1 t x) I01 :=
        ((hfx_smooth 2 t ht).continuousOn.neg).add
          ((continuousOn_const.mul (hf_smooth_x t ht).continuousOn).mul (hfx_smooth 1 t ht).continuousOn)
      exact eqOn_I01_of_ae_eq hc1 hc2 htx
    intro t ht x hx
    have hae_t : ∀ᵐ s ∂(volume.restrict I01), g (s, x) = -(fx 2 s x) + 3 * f s x * fx 1 s x :=
      h_ae_t_all_x.mono (fun s hs => hs x hx)
    have hc1 : ContinuousOn (fun s => g (s, x)) I01 :=
      hg_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hx⟩)
    have hc2 : ContinuousOn (fun s => -(fx 2 s x) + 3 * f s x * fx 1 s x) I01 :=
      ((hfx_cont_t 2 x hx).neg).add
        ((continuousOn_const.mul (hfx_cont_t 0 x hx)).mul (hfx_cont_t 1 x hx))
    exact eqOn_I01_of_ae_eq hc1 hc2 hae_t t ht
  exact ⟨hf_cont, hfx1_cont, g, hg_cont, hf_deriv_t, hg_ae, hpde_everywhere⟩

private lemma cole_hopf_w_ac
    (f w : ℝ → ℝ → ℝ)
    (hf_smooth_x : ∀ t ∈ I01, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f t x) I01)
    (hf_ac_t : ∀ k : ℕ, ∀ x ∈ I01,
      AbsolutelyContinuousOnInterval (fun t => iteratedDerivWithin k (f t) I01 x) 0 1)
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) Q01)
    (hw_smooth_x : ∀ t ∈ I01, ContDiffOn ℝ (⊤ : ℕ∞) (w t) I01)
    (hw_dx1 : ∀ t ∈ I01, ∀ x ∈ I01, iteratedDerivWithin 1 (w t) I01 x = -(3 / 2 : ℝ) * f t x * w t x)
    (hw_dx2 : ∀ t ∈ I01, ∀ x ∈ I01,
      iteratedDerivWithin 2 (w t) I01 x =
        (-(3 / 2 : ℝ) * iteratedDerivWithin 1 (f t) I01 x + (9 / 4 : ℝ) * (f t x) ^ 2) * w t x)
    (hw_deriv_t : ∀ t ∈ I01, ∀ x ∈ I01,
      HasDerivWithinAt (fun s => w s x) (-(iteratedDerivWithin 2 (w t) I01 x)) I01 t) :
    ∀ k : ℕ, ∀ x ∈ I01,
      AbsolutelyContinuousOnInterval (fun t => iteratedDerivWithin k (w t) I01 x) 0 1 := by
  let fx : ℕ → ℝ → ℝ → ℝ := fun k t x => iteratedDerivWithin k (f t) I01 x
  have hfx_cont_t : ∀ k x, x ∈ I01 → ContinuousOn (fun t => fx k t x) I01 := fun k x hx => by
    simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using (hf_ac_t k x hx).continuousOn
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hx
    cases k with
    | zero =>
      simp only [iteratedDerivWithin_zero]
      have hC1 : ContDiffOn ℝ 1 (fun t => w t x) (uIcc 0 1) := by
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        rw [contDiffOn_one_iff_derivWithin hUI]
        refine ⟨fun t ht => (hw_deriv_t t ht x hx).differentiableWithinAt, ?_⟩
        have hc : ContinuousOn (fun t => -(iteratedDerivWithin 2 (w t) I01 x)) I01 := by
          have h0 : ContinuousOn (fun t =>
              -((-(3 / 2 : ℝ) * fx 1 t x + (9 / 4 : ℝ) * (f t x) ^ 2) * w t x)) I01 :=
            (((continuousOn_const.mul (hfx_cont_t 1 x hx)).add
              (continuousOn_const.mul ((hfx_cont_t 0 x hx).pow 2))).mul
              (hw_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hx⟩))).neg
          exact h0.congr (fun t ht => by rw [hw_dx2 t ht x hx])
        exact hc.congr (fun t ht => (hw_deriv_t t ht x hx).derivWithin (hUI t ht))
      exact hC1.absolutelyContinuousOnInterval
    | succ k =>
      have hleib : ∀ t ∈ I01, iteratedDerivWithin (k + 1) (w t) I01 x =
          -(3 / 2 : ℝ) * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
            fx j t x * iteratedDerivWithin (k - j) (w t) I01 x := by
        intro t ht
        have hstep1 : iteratedDerivWithin (k + 1) (w t) I01 x =
            iteratedDerivWithin k (fun y => -(3 / 2 : ℝ) * (f t * w t) y) I01 x := by
          rw [iteratedDerivWithin_succ']
          apply iteratedDerivWithin_congr _ hx
          intro y hy
          have := hw_dx1 t ht y hy
          rw [iteratedDerivWithin_one] at this
          simp only [Pi.mul_apply]
          linarith
        rw [hstep1, iteratedDerivWithin_const_mul_field (s := I01)]
        congr 1
        exact iteratedDerivWithin_mul hx hUI
          (((hf_smooth_x t ht).contDiffWithinAt hx).of_le (WithTop.coe_le_coe.mpr le_top))
          (((hw_smooth_x t ht).contDiffWithinAt hx).of_le (WithTop.coe_le_coe.mpr le_top))
      have hsum_ac : AbsolutelyContinuousOnInterval
          (fun t => -(3 / 2 : ℝ) * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
            fx j t x * iteratedDerivWithin (k - j) (w t) I01 x) 0 1 := by
        apply AbsolutelyContinuousOnInterval.const_mul
        have hterm : ∀ j ∈ Finset.range (k + 1),
            AbsolutelyContinuousOnInterval
              (fun t => (k.choose j : ℝ) * fx j t x * iteratedDerivWithin (k - j) (w t) I01 x) 0 1 := by
          intro j hj
          have hkj : k - j < k + 1 := by omega
          exact ((hf_ac_t j x hx).const_mul (k.choose j : ℝ)).mul (ih (k - j) hkj x hx)
        suffices ∀ S : Finset ℕ,
            (∀ j ∈ S, AbsolutelyContinuousOnInterval
              (fun t => (k.choose j : ℝ) * fx j t x * iteratedDerivWithin (k - j) (w t) I01 x) 0 1) →
            AbsolutelyContinuousOnInterval
              (fun t => ∑ j ∈ S, (k.choose j : ℝ) * fx j t x * iteratedDerivWithin (k - j) (w t) I01 x) 0 1 from
          this (Finset.range (k + 1)) hterm
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          simp only [Finset.sum_empty]
          exact (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval
        | @insert j s hjs ihs =>
          intro hS
          simp only [Finset.sum_insert hjs]
          exact (hS j (Finset.mem_insert_self j s)).add
            (ihs (fun i hi => hS i (Finset.mem_insert_of_mem hi)))
      rw [absolutelyContinuousOnInterval_iff] at hsum_ac ⊢
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := hsum_ac ε hε
      refine ⟨δ, hδ, fun ⟨n, I⟩ hdisj hsum => ?_⟩
      dsimp only
      have heq : ∑ i ∈ Finset.range n,
            dist (iteratedDerivWithin (k + 1) (w (I i).1) I01 x)
              (iteratedDerivWithin (k + 1) (w (I i).2) I01 x) =
          ∑ i ∈ Finset.range n,
            dist (-(3 / 2 : ℝ) * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
                fx j (I i).1 x * iteratedDerivWithin (k - j) (w (I i).1) I01 x)
              (-(3 / 2 : ℝ) * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
                fx j (I i).2 x * iteratedDerivWithin (k - j) (w (I i).2) I01 x) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hIi := hdisj.1 i hi
        rw [uIcc_of_le zero_le_one] at hIi
        rw [hleib (I i).1 hIi.1, hleib (I i).2 hIi.2]
      rw [heq]
      exact h (n, I) hdisj hsum

private lemma cole_hopf_to_smooth
    (f w : ℝ → ℝ → ℝ)
    (hf_smooth_x : ∀ t ∈ I01, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f t x) I01)
    (hf_ac_t : ∀ k : ℕ, ∀ x ∈ I01,
      AbsolutelyContinuousOnInterval (fun t => iteratedDerivWithin k (f t) I01 x) 0 1)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) Q01)
    (hfx1_cont : ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin 1 (f p.1) I01 p.2) Q01)
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) Q01)
    (hw_pos : ∀ p ∈ Q01, w p.1 p.2 ≠ 0)
    (hw_smooth_x : ∀ t ∈ I01, ContDiffOn ℝ (⊤ : ℕ∞) (w t) I01)
    (hw_dx1 : ∀ t ∈ I01, ∀ x ∈ I01, iteratedDerivWithin 1 (w t) I01 x = -(3 / 2 : ℝ) * f t x * w t x)
    (hw_dx2 : ∀ t ∈ I01, ∀ x ∈ I01,
      iteratedDerivWithin 2 (w t) I01 x =
        (-(3 / 2 : ℝ) * iteratedDerivWithin 1 (f t) I01 x + (9 / 4 : ℝ) * (f t x) ^ 2) * w t x)
    (hw_deriv_t : ∀ t ∈ I01, ∀ x ∈ I01,
      HasDerivWithinAt (fun s => w s x) (-(iteratedDerivWithin 2 (w t) I01 x)) I01 t) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => f p.1 p.2) Q01 := by
  let fx : ℕ → ℝ → ℝ → ℝ := fun k t x => iteratedDerivWithin k (f t) I01 x
  have hrev_cont : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1, p.2)) Q01 :=
    Continuous.continuousOn (by fun_prop)
  have hrev_maps : Set.MapsTo (fun p : ℝ × ℝ => (1 - p.1, p.2)) Q01 Q01 :=
    fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ => w (1 - p.1) p.2) Q01 :=
    hw_cont.comp hrev_cont hrev_maps
  have hu_smooth_x : ∀ s ∈ I01, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => w (1 - s) x) I01 :=
    fun s hs => hw_smooth_x (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hu_pde : ∀ s ∈ I01, ∀ x ∈ I01,
      HasDerivWithinAt (fun r => w (1 - r) x) (iteratedDerivWithin 2 (w (1 - s)) I01 x) I01 s := by
    intro s hs x hx
    have h1s : 1 - s ∈ I01 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hsub : HasDerivWithinAt (fun r : ℝ => 1 - r) (-1) I01 s :=
      (hasDerivWithinAt_id s I01).const_sub (1 : ℝ)
    have hcomp : HasDerivWithinAt (fun r => w (1 - r) x)
        (-(iteratedDerivWithin 2 (w (1 - s)) I01 x) * (-1)) I01 s :=
      (hw_deriv_t (1 - s) h1s x hx).comp s hsub (fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩)
    have hval : -(iteratedDerivWithin 2 (w (1 - s)) I01 x) * (-1) = iteratedDerivWithin 2 (w (1 - s)) I01 x := by
      ring
    rwa [hval] at hcomp
  have hu2_cont : ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin 2 (w (1 - p.1)) I01 p.2) Q01 := by
    have hw2_cont : ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin 2 (w p.1) I01 p.2) Q01 := by
      have hc : ContinuousOn (fun p : ℝ × ℝ =>
          (-(3 / 2 : ℝ) * fx 1 p.1 p.2 + (9 / 4 : ℝ) * (f p.1 p.2) ^ 2) * w p.1 p.2) Q01 :=
        ((continuousOn_const.mul hfx1_cont).add (continuousOn_const.mul (hf_cont.pow 2))).mul hw_cont
      exact hc.congr (fun p hp => hw_dx2 p.1 hp.1 p.2 hp.2)
    exact (hw2_cont.comp hrev_cont hrev_maps).congr (fun p _ => rfl)
  have hw_ac := cole_hopf_w_ac f w hf_smooth_x hf_ac_t hw_cont hw_smooth_x hw_dx1 hw_dx2 hw_deriv_t
  have hu_ac_s : ∀ k : ℕ, ∀ x ∈ I01,
      AbsolutelyContinuousOnInterval (fun s => iteratedDerivWithin k (w (1 - s)) I01 x) 0 1 :=
    fun k x hx => ac_comp_one_sub (g := fun t => iteratedDerivWithin k (w t) I01 x) (hw_ac k x hx)
  have hu_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => w (1 - p.1) p.2) Q01 :=
    heat_smooth_on_Q01 (fun s => w (1 - s)) hu_smooth_x hu_ac_s hu_cont hu2_cont hu_pde
  have hw_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => w p.1 p.2) Q01 := by
    have hrev_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (1 - p.1, p.2)) Q01 := by fun_prop
    have hcomp := hu_smooth.comp hrev_sm hrev_maps
    exact hcomp.congr (fun p _ => by simp)
  have hwdx_eq : ∀ p ∈ Q01, iteratedDerivWithin 1 (w p.1) I01 p.2 =
      fderivWithin ℝ (fun q : ℝ × ℝ => w q.1 q.2) Q01 p (0, 1) := by
    intro p hp
    have hhd_w := (hw_smooth.differentiableOn (by simp) p hp).hasFDerivWithinAt
    have hpath : HasDerivWithinAt (fun y : ℝ => (p.1, y)) (0, (1 : ℝ)) I01 p.2 :=
      (hasDerivWithinAt_const p.2 I01 p.1).prodMk (hasDerivWithinAt_id p.2 I01)
    have hcomp := hhd_w.comp_hasDerivWithinAt p.2 hpath
      (show Set.MapsTo (fun y : ℝ => (p.1, y)) I01 Q01 from fun y hy => ⟨hp.1, hy⟩)
    rw [iteratedDerivWithin_one]
    exact hcomp.derivWithin (hUI p.2 hp.2)
  have hwdx_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => iteratedDerivWithin 1 (w p.1) I01 p.2) Q01 := by
    have hfd := (hw_smooth.fderivWithin hUQ (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))
    exact hfd.congr (fun p hp => hwdx_eq p hp)
  have hquot : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => -(2 / 3 : ℝ) * (iteratedDerivWithin 1 (w p.1) I01 p.2 / w p.1 p.2)) Q01 :=
    contDiffOn_const.mul (hwdx_smooth.div hw_smooth hw_pos)
  refine hquot.congr (fun p hp => ?_)
  rw [hw_dx1 p.1 hp.1 p.2 hp.2]
  have hne : w p.1 p.2 ≠ 0 := hw_pos p hp
  field_simp [hne]

theorem main_proof : type_of% @OMA.S_mo_447313.main := by
  intro f hf_smooth_x hf_ac_t h_mixed_cont h_pde
  obtain ⟨hf_cont, hfx1_cont, g, hg_cont, hf_deriv_t, hg_ae, hpde_everywhere⟩ :=
    main_stepA f hf_smooth_x hf_ac_t h_mixed_cont h_pde
  let fx : ℕ → ℝ → ℝ → ℝ := fun k t x => iteratedDerivWithin k (f t) I01 x
  have hfx_smooth : ∀ k t, t ∈ I01 → ContDiffOn ℝ (⊤ : ℕ∞) (fx k t) I01 :=
    fun k t ht => contDiffOn_iteratedDerivWithin_I01 (hf_smooth_x t ht) k
  have hfx_deriv : ∀ k t, t ∈ I01 → ∀ x ∈ I01, HasDerivWithinAt (fx k t) (fx (k + 1) t x) I01 x := by
    intro k t ht x hx
    have hhd := ((hfx_smooth k t ht).differentiableOn (by simp) x hx).hasDerivWithinAt
    rw [← iteratedDerivWithin_succ] at hhd
    exact hhd
  have hfx_cont_t : ∀ k x, x ∈ I01 → ContinuousOn (fun t => fx k t x) I01 := fun k x hx => by
    simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using (hf_ac_t k x hx).continuousOn
  -- Step B: Exact Cole–Hopf transformation!
  let Φ : ℝ → ℝ → ℝ := fun t x =>
    -(3 / 2 : ℝ) * (∫ y in (0 : ℝ)..x, f t y) +
      (3 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, (fx 1 s 0 - (3 / 2 : ℝ) * (f s 0) ^ 2))
  let w : ℝ → ℝ → ℝ := fun t x => Real.exp (Φ t x)
  have hB_cont : ContinuousOn (fun s => fx 1 s 0 - (3 / 2 : ℝ) * (f s 0) ^ 2) I01 :=
    (hfx_cont_t 1 0 ⟨le_rfl, zero_le_one⟩).sub
      (continuousOn_const.mul ((hfx_cont_t 0 0 ⟨le_rfl, zero_le_one⟩).pow 2))
  have hΦ_cont : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) Q01 := by
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => -(3 / 2 : ℝ) * (∫ y in (0 : ℝ)..p.2, f p.1 y)) Q01 :=
      continuousOn_const.mul (continuousOn_integral_snd hf_cont)
    have hc2_1 : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, (fx 1 s 0 - (3 / 2 : ℝ) * (f s 0) ^ 2)) I01 :=
      fun t ht => (integral_hasDerivWithinAt_I01 hB_cont ht).continuousWithinAt
    exact hc1.add (continuousOn_const.mul (hc2_1.comp continuousOn_fst (fun p hp => hp.1)))
  have hw_cont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) Q01 :=
    Real.continuous_exp.comp_continuousOn hΦ_cont
  have hΦ_deriv_x : ∀ t ∈ I01, ∀ x ∈ I01, HasDerivWithinAt (Φ t) (-(3 / 2 : ℝ) * f t x) I01 x := by
    intro t ht x hx
    have hhd := integral_hasDerivWithinAt_I01 (hf_smooth_x t ht).continuousOn hx
    exact (hhd.const_mul (-(3 / 2 : ℝ))).add_const
      ((3 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, (fx 1 s 0 - (3 / 2 : ℝ) * (f s 0) ^ 2)))
  have hw_smooth_x : ∀ t ∈ I01, ContDiffOn ℝ (⊤ : ℕ∞) (w t) I01 := by
    intro t ht
    have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Φ t) I01 := by
      rw [contDiffOn_infty_iff_derivWithin hUI]
      refine ⟨fun x hx => (hΦ_deriv_x t ht x hx).differentiableWithinAt, ?_⟩
      exact (contDiffOn_const.mul (hf_smooth_x t ht)).congr
        (fun x hx => (hΦ_deriv_x t ht x hx).derivWithin (hUI x hx))
    exact hΦ_sm.exp
  have hw_dx1 : ∀ t ∈ I01, ∀ x ∈ I01, iteratedDerivWithin 1 (w t) I01 x = -(3 / 2 : ℝ) * f t x * w t x := by
    intro t ht x hx
    rw [iteratedDerivWithin_one]
    have hhd := (hΦ_deriv_x t ht x hx).exp
    have := hhd.derivWithin (hUI x hx)
    rw [this]; dsimp only [w]; ring
  have hw_dx2 : ∀ t ∈ I01, ∀ x ∈ I01,
      iteratedDerivWithin 2 (w t) I01 x =
        (-(3 / 2 : ℝ) * fx 1 t x + (9 / 4 : ℝ) * (f t x) ^ 2) * w t x := by
    intro t ht x hx
    rw [iteratedDerivWithin_succ]
    have hcongr : derivWithin (iteratedDerivWithin 1 (w t) I01) I01 x =
        derivWithin (fun y => -(3 / 2 : ℝ) * f t y * w t y) I01 x :=
      derivWithin_congr (fun y hy => hw_dx1 t ht y hy) (hw_dx1 t ht x hx)
    rw [hcongr]
    have hdw : HasDerivWithinAt (w t) (-(3 / 2 : ℝ) * f t x * w t x) I01 x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hΦ_deriv_x t ht x hx).exp
    have hdf : HasDerivWithinAt (f t) (fx 1 t x) I01 x := by
      simpa [fx] using hfx_deriv 0 t ht x hx
    have hmul : HasDerivWithinAt (fun y => -(3 / 2 : ℝ) * f t y * w t y)
        ((-(3 / 2 : ℝ) * fx 1 t x) * w t x + (-(3 / 2 : ℝ) * f t x) * (-(3 / 2 : ℝ) * f t x * w t x)) I01 x :=
      (hdf.const_mul (-(3 / 2 : ℝ))).mul hdw
    rw [hmul.derivWithin (hUI x hx)]
    ring
  have hw_deriv_t : ∀ t ∈ I01, ∀ x ∈ I01,
      HasDerivWithinAt (fun s => w s x) (-(iteratedDerivWithin 2 (w t) I01 x)) I01 t := by
    intro t ht x hx
    have h1 := hasDerivWithinAt_integral_param hf_cont hg_cont (fun y hy s hs => hf_deriv_t s hs y hy)
      ⟨le_rfl, zero_le_one⟩ hx ht
    have h2 := integral_hasDerivWithinAt_I01 hB_cont ht
    have hΦt0 : HasDerivWithinAt (fun s => Φ s x)
        (-(3 / 2 : ℝ) * (∫ y in (0 : ℝ)..x, g (t, y)) +
          (3 / 2 : ℝ) * (fx 1 t 0 - (3 / 2 : ℝ) * (f t 0) ^ 2)) I01 t :=
      (h1.const_mul (-(3 / 2 : ℝ))).add (h2.const_mul (3 / 2 : ℝ))
    have hanti : ∀ y ∈ I01, HasDerivWithinAt (fun z => -(fx 1 t z) + (3 / 2 : ℝ) * (f t z) ^ 2) (g (t, y)) I01 y := by
      intro y hy
      have hd1 : HasDerivWithinAt (fun z => -(fx 1 t z)) (-(fx 2 t y)) I01 y := (hfx_deriv 1 t ht y hy).neg
      have hd2 : HasDerivWithinAt (fun z => (3 / 2 : ℝ) * (f t z) ^ 2)
          ((3 / 2 : ℝ) * ((2 : ℕ) * (f t y) ^ (2 - 1) * fx 1 t y)) I01 y := by
        have h0 : HasDerivWithinAt (f t) (fx 1 t y) I01 y := by simpa [fx] using hfx_deriv 0 t ht y hy
        exact (h0.pow 2).const_mul (3 / 2 : ℝ)
      have hadd : HasDerivWithinAt (fun z => -(fx 1 t z) + (3 / 2 : ℝ) * (f t z) ^ 2)
          (-(fx 2 t y) + (3 / 2 : ℝ) * ((2 : ℕ) * (f t y) ^ (2 - 1) * fx 1 t y)) I01 y := hd1.add hd2
      have hval : -(fx 2 t y) + (3 / 2 : ℝ) * ((2 : ℕ) * (f t y) ^ (2 - 1) * fx 1 t y) = g (t, y) := by
        rw [hpde_everywhere t ht y hy]
        dsimp only [fx]
        norm_num
        ring
      rwa [hval] at hadd
    have hint_g := integral_eq_sub_of_hasDerivWithinAt_I01 hanti
      (hg_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨ht, hy⟩))
      ⟨le_rfl, zero_le_one⟩ hx
    have hΦt_val : -(3 / 2 : ℝ) * (∫ y in (0 : ℝ)..x, g (t, y)) +
        (3 / 2 : ℝ) * (fx 1 t 0 - (3 / 2 : ℝ) * (f t 0) ^ 2) =
        (3 / 2 : ℝ) * fx 1 t x - (9 / 4 : ℝ) * (f t x) ^ 2 := by
      rw [hint_g]; ring
    rw [hΦt_val] at hΦt0
    have hwt : HasDerivWithinAt (fun s => w s x) (w t x * ((3 / 2 : ℝ) * fx 1 t x - (9 / 4 : ℝ) * (f t x) ^ 2)) I01 t :=
      hΦt0.exp
    have hval : w t x * ((3 / 2 : ℝ) * fx 1 t x - (9 / 4 : ℝ) * (f t x) ^ 2) =
        -(iteratedDerivWithin 2 (w t) I01 x) := by
      rw [hw_dx2 t ht x hx]; ring
    rwa [hval] at hwt
  have hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => f p.1 p.2) Q01 :=
    cole_hopf_to_smooth f w hf_smooth_x hf_ac_t hf_cont hfx1_cont hw_cont
      (fun _ _ => (Real.exp_pos _).ne') hw_smooth_x hw_dx1 hw_dx2 hw_deriv_t
  exact ⟨⟨g, hg_cont, hg_ae⟩, hf_smooth⟩

end OMA.P_mo_447313

theorem OMA.solution : type_of% @OMA.S_mo_447313.main :=
  OMA.P_mo_447313.main_proof
