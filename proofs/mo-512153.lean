import OMAStatements.S_mo_512153

open OMA.S_mo_512153

namespace OMA.P_mo_512153

open scoped Manifold ContDiff Topology
open Set Metric Filter

section Analysis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma ev_snd {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω) {t : ℝ} {y : E} (h : (t, y) ∈ Ω) :
    ∀ᶠ z in 𝓝 y, (t, z) ∈ Ω := by
  have hc : Continuous (fun z : E => ((t, z) : ℝ × E)) := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (hΩ.mem_nhds h)

lemma ev_fst {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω) {t : ℝ} {y : E} (h : (t, y) ∈ Ω) :
    ∀ᶠ s in 𝓝 t, (s, y) ∈ Ω := by
  have hc : Continuous (fun s : ℝ => ((s, y) : ℝ × E)) := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (hΩ.mem_nhds h)

lemma cont0 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℝ → E → W}
    {K : Set (ℝ × E)}
    (h : ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ 0 (g p.1) p.2) K) :
    ContinuousOn (fun p : ℝ × E => g p.1 p.2) K := by
  have := (continuousMultilinearCurryFin0 ℝ E W).continuous.comp_continuousOn h
  refine this.congr fun p _ => ?_
  simp

lemma cont1 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℝ → E → W}
    {K : Set (ℝ × E)}
    (h : ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ 1 (g p.1) p.2) K) :
    ContinuousOn (fun p : ℝ × E => fderiv ℝ (g p.1) p.2) K := by
  have := (continuousMultilinearCurryFin1 ℝ E W).continuous.comp_continuousOn h
  refine this.congr fun p _ => ?_
  ext v
  simp

/-- Baire category: a jointly continuous family of `C^2` maps has, on some time
subinterval, uniformly Lipschitz derivatives. -/
lemma baire_lip {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ → E → W} {y₀ : E} {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    (hcont : ContinuousOn (fun p : ℝ × E => g p.1 p.2) (Icc a b ×ˢ closedBall y₀ r))
    (hcd : ∀ t ∈ Icc a b, ∀ y ∈ ball y₀ r, ContDiffAt ℝ 2 (g t) y) :
    ∃ a' b' N : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ 0 ≤ N ∧
      ∀ t ∈ Icc a' b', ∀ y ∈ ball y₀ (r / 2), ∀ z ∈ ball y₀ (r / 2),
        ‖fderiv ℝ (g t) y - fderiv ℝ (g t) z‖ ≤ N * ‖y - z‖ := by
  set B : Set E := ball y₀ (r / 2) with hB
  have hBsub : B ⊆ ball y₀ r := ball_subset_ball (by linarith)
  have hBsub' : B ⊆ closedBall y₀ r := hBsub.trans ball_subset_closedBall
  have hBc : Convex ℝ B := convex_ball y₀ (r / 2)
  have hct : ∀ x ∈ closedBall y₀ r, Continuous (fun t : Icc a b => g t.1 x) := fun x hx =>
    hcont.comp_continuous (continuous_subtype_val.prodMk continuous_const) fun t => ⟨t.2, hx⟩
  let S : ℕ → Set (Icc a b) := fun N => {t | ∀ y z w : E, y ∈ B → z ∈ B → y + w ∈ B → z + w ∈ B →
      ‖g t.1 (y + w) - g t.1 y - (g t.1 (z + w) - g t.1 z)‖ ≤ (N : ℝ) * ‖w‖ * ‖y - z‖}
  have hS_closed : ∀ N, IsClosed (S N) := by
    intro N
    simp only [S, Set.ofPred_forall]
    refine isClosed_iInter fun y => isClosed_iInter fun z => isClosed_iInter fun w =>
      isClosed_iInter fun hy => isClosed_iInter fun hz => isClosed_iInter fun hyw =>
      isClosed_iInter fun hzw => ?_
    exact isClosed_le ((((hct _ (hBsub' hyw)).sub (hct _ (hBsub' hy))).sub
      ((hct _ (hBsub' hzw)).sub (hct _ (hBsub' hz)))).norm) continuous_const
  have hS_cover : (⋃ N, S N) = univ := by
    refine eq_univ_of_forall fun t => ?_
    rw [mem_iUnion]
    have ht := t.2
    have hd1 : ∀ y ∈ ball y₀ r, DifferentiableAt ℝ (g t.1) y := fun y hy =>
      (hcd t.1 ht y hy).differentiableAt (by norm_num)
    have hd2 : ∀ y ∈ ball y₀ r, DifferentiableAt ℝ (fderiv ℝ (g t.1)) y := fun y hy =>
      ((hcd t.1 ht y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hc2 : ContinuousOn (fun y => ‖fderiv ℝ (fderiv ℝ (g t.1)) y‖)
        (closedBall y₀ (r / 2)) := fun y hy =>
      ((((hcd t.1 ht y (closedBall_subset_ball (by linarith) hy)).fderiv_right (m := 1)
        (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt.norm).continuousWithinAt
    obtain ⟨C, hC⟩ := (isCompact_closedBall y₀ (r / 2)).bddAbove_image hc2
    obtain ⟨N, hN⟩ := exists_nat_ge C
    refine ⟨N, fun y z w hy hz hyw hzw => ?_⟩
    have hlip : ∀ p ∈ B, ∀ q ∈ B,
        ‖fderiv ℝ (g t.1) p - fderiv ℝ (g t.1) q‖ ≤ C * ‖p - q‖ := fun p hp q hq =>
      hBc.norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => hd2 x (hBsub hx))
        (fun x hx => hC (mem_image_of_mem _ (ball_subset_closedBall hx))) hq hp
    let s' : Set E := B ∩ (fun x => x + w) ⁻¹' B
    have hs' : Convex ℝ s' := hBc.inter (hBc.translate_preimage_left w)
    have hψ : ∀ x ∈ s', HasFDerivAt (fun x => g t.1 (x + w) - g t.1 x)
        (fderiv ℝ (g t.1) (x + w) - fderiv ℝ (g t.1) x) x := by
      intro x hx
      have h1 : HasFDerivAt (fun x => g t.1 (x + w)) (fderiv ℝ (g t.1) (x + w)) x :=
        (hasFDerivAt_comp_add_right w).mpr (hd1 (x + w) (hBsub hx.2)).hasFDerivAt
      exact h1.sub (hd1 x (hBsub hx.1)).hasFDerivAt
    have hbound : ∀ x ∈ s', ‖fderiv ℝ (fun x => g t.1 (x + w) - g t.1 x) x‖ ≤ C * ‖w‖ := by
      intro x hx
      rw [(hψ x hx).fderiv]
      have := hlip (x + w) hx.2 x hx.1
      simpa using this
    have hmv := hs'.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hψ x hx).differentiableAt) hbound ⟨hz, hzw⟩ ⟨hy, hyw⟩
    have hCN : C * ‖w‖ * ‖y - z‖ ≤ N * ‖w‖ * ‖y - z‖ := by gcongr
    exact hmv.trans hCN
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab.le⟩⟩
  have : CompleteSpace (Icc a b) := isClosed_Icc.completeSpace_coe
  obtain ⟨N, t₁, ht₁⟩ := nonempty_interior_of_iUnion_of_closed hS_closed hS_cover
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht₁)
  have ht₁' := t₁.2
  refine ⟨max a (t₁.1 - ε / 2), min b (t₁.1 + ε / 2), N, le_max_left _ _, ?_, min_le_left _ _,
    Nat.cast_nonneg N, ?_⟩
  · rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [ht₁'.1]⟩, by linarith [ht₁'.2], by linarith⟩
  · intro t ht y hy z hz
    have hta : a ≤ t := (le_max_left _ _).trans ht.1
    have htb : t ≤ b := ht.2.trans (min_le_left _ _)
    have htS : (⟨t, hta, htb⟩ : Icc a b) ∈ S N := by
      apply hεs
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have h1 := (le_max_right a (t₁.1 - ε / 2)).trans ht.1
      have h2 := ht.2.trans (min_le_right b (t₁.1 + ε / 2))
      constructor <;> linarith
    have hd1 : ∀ x ∈ ball y₀ r, DifferentiableAt ℝ (g t) x := fun x hx =>
      (hcd t ⟨hta, htb⟩ x hx).differentiableAt (by norm_num)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hline : ∀ x ∈ B, Tendsto (fun h : ℝ => h⁻¹ • (g t (x + h • v) - g t x)) (𝓝[>] 0)
        (𝓝 (fderiv ℝ (g t) x v)) := by
      intro x hx
      have h0 : HasDerivAt (fun h : ℝ => x + h • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have h1 : HasDerivAt (fun h : ℝ => g t (x + h • v)) (fderiv ℝ (g t) x v) 0 :=
        (hd1 x (hBsub hx)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h0 (by simp)
      simpa using h1.tendsto_slope_zero_right
    have hlim := ((hline y hy).sub (hline z hz)).norm
    rw [sub_apply]
    refine le_of_tendsto hlim ?_
    have hev : ∀ x ∈ B, ∀ᶠ h : ℝ in 𝓝[>] 0, x + h • v ∈ B := fun x hx => by
      have hc : ContinuousAt (fun h : ℝ => x + h • v) 0 := by fun_prop
      have : (fun h : ℝ => x + h • v) ⁻¹' B ∈ 𝓝 (0 : ℝ) :=
        hc.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hx)
      exact nhdsWithin_le_nhds this
    filter_upwards [hev y hy, hev z hz, self_mem_nhdsWithin] with h hyh hzh hpos
    have hpos' : 0 < h := hpos
    have hP : ‖g t (y + h • v) - g t y - (g t (z + h • v) - g t z)‖ ≤
        (N : ℝ) * ‖h • v‖ * ‖y - z‖ := htS y z (h • v) hy hz hyh hzh
    rw [norm_smul, Real.norm_of_nonneg hpos'.le] at hP
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hpos'.le, inv_mul_le_iff₀ hpos']
    calc _ ≤ (N : ℝ) * (h * ‖v‖) * ‖y - z‖ := hP
      _ = h * (N * ‖y - z‖ * ‖v‖) := by ring

/-- If the derivatives are uniformly Lipschitz, joint continuity of the family
gives joint continuity of the derivative. -/
lemma cont_fderiv_of_lip {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ → E → W} {y₀ : E} {a b r N : ℝ} (hr : 0 < r) (hN : 0 ≤ N)
    (hcont : ContinuousOn (fun p : ℝ × E => g p.1 p.2) (Icc a b ×ˢ closedBall y₀ r))
    (hd : ∀ t ∈ Icc a b, ∀ y ∈ ball y₀ r, DifferentiableAt ℝ (g t) y)
    (hlip : ∀ t ∈ Icc a b, ∀ y ∈ ball y₀ r, ∀ z ∈ ball y₀ r,
        ‖fderiv ℝ (g t) y - fderiv ℝ (g t) z‖ ≤ N * ‖y - z‖) :
    ContinuousOn (fun p : ℝ × E => fderiv ℝ (g p.1) p.2)
      (Icc a b ×ˢ closedBall y₀ (r / 2)) := by
  rw [continuousOn_clm_apply]
  intro v
  have h2 : ∀ᶠ h : ℝ in 𝓝[>] 0, h * ‖v‖ < r / 2 := by
    have : Tendsto (fun h : ℝ => h * ‖v‖) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun h : ℝ => h * ‖v‖) := by fun_prop
      simpa using h.tendsto 0
    exact nhdsWithin_le_nhds (this.eventually (Iio_mem_nhds (half_pos hr)))
  have key : TendstoUniformlyOn
      (fun (h : ℝ) (p : ℝ × E) => h⁻¹ • (g p.1 (p.2 + h • v) - g p.1 p.2))
      (fun p => fderiv ℝ (g p.1) p.2 v) (𝓝[>] 0) (Icc a b ×ˢ closedBall y₀ (r / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : ∀ᶠ h : ℝ in 𝓝[>] 0, N * h * ‖v‖ ^ 2 < ε := by
      have : Tendsto (fun h : ℝ => N * h * ‖v‖ ^ 2) (𝓝 0) (𝓝 0) := by
        have h : Continuous (fun h : ℝ => N * h * ‖v‖ ^ 2) := by fun_prop
        simpa using h.tendsto 0
      exact nhdsWithin_le_nhds (this.eventually (Iio_mem_nhds hε))
    filter_upwards [h1, h2, self_mem_nhdsWithin] with h hh1 hh2 hpos p hp
    have hpos' : 0 < h := hpos
    obtain ⟨t, y⟩ := p
    have ht : t ∈ Icc a b := hp.1
    have hy : y ∈ closedBall y₀ (r / 2) := hp.2
    have hy' : ‖y - y₀‖ ≤ r / 2 := by rwa [mem_closedBall, dist_eq_norm] at hy
    have hmem : ∀ u ∈ Icc 0 h, y + u • v ∈ ball y₀ r := by
      intro u hu
      rw [mem_ball, dist_eq_norm]
      have hu1 : u * ‖v‖ ≤ h * ‖v‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg v)
      calc ‖y + u • v - y₀‖ = ‖(y - y₀) + u • v‖ := by congr 1; abel
        _ ≤ ‖y - y₀‖ + ‖u • v‖ := norm_add_le _ _
        _ = ‖y - y₀‖ + u * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hu.1]
        _ < r := by linarith
    let ψ : ℝ → W := fun u => g t (y + u • v) - u • fderiv ℝ (g t) y v
    have hψ : ∀ u ∈ Icc 0 h,
        HasDerivAt ψ (fderiv ℝ (g t) (y + u • v) v - fderiv ℝ (g t) y v) u := by
      intro u hu
      have hline : HasDerivAt (fun s : ℝ => y + s • v) v u := by
        simpa using ((hasDerivAt_id u).smul_const v).const_add y
      have h1 := (hd t ht _ (hmem u hu)).hasFDerivAt.comp_hasDerivAt u hline
      have h2 : HasDerivAt (fun s : ℝ => s • fderiv ℝ (g t) y v) (fderiv ℝ (g t) y v) u := by
        simpa using (hasDerivAt_id u).smul_const (fderiv ℝ (g t) y v)
      exact h1.sub h2
    have hy0 : y ∈ ball y₀ r := by simpa using hmem 0 ⟨le_rfl, hpos'.le⟩
    have hψb : ∀ u ∈ Icc 0 h, ‖deriv ψ u‖ ≤ N * h * ‖v‖ ^ 2 := by
      intro u hu
      rw [(hψ u hu).deriv, ← sub_apply]
      have hl := hlip t ht _ (hmem u hu) y hy0
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hu.1] at hl
      calc ‖(fderiv ℝ (g t) (y + u • v) - fderiv ℝ (g t) y) v‖
          ≤ ‖fderiv ℝ (g t) (y + u • v) - fderiv ℝ (g t) y‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (N * (u * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg v)
        _ = N * u * ‖v‖ ^ 2 := by ring
        _ ≤ N * h * ‖v‖ ^ 2 := by
            have := hu.2
            gcongr
    have hmv := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_deriv_le (f := ψ)
      (fun u hu => (hψ u hu).differentiableAt) hψb
      (left_mem_Icc.mpr hpos'.le) (right_mem_Icc.mpr hpos'.le)
    have hψd : ψ h - ψ 0 = (g t (y + h • v) - g t y) - h • fderiv ℝ (g t) y v := by
      simp [ψ]; abel
    rw [hψd, sub_zero, Real.norm_of_nonneg hpos'.le] at hmv
    rw [dist_eq_norm]
    have hrew : fderiv ℝ (g t) y v - h⁻¹ • (g t (y + h • v) - g t y) =
        -(h⁻¹ • ((g t (y + h • v) - g t y) - h • fderiv ℝ (g t) y v)) := by
      rw [smul_sub h⁻¹ (g t (y + h • v) - g t y), inv_smul_smul₀ hpos'.ne']; abel
    show ‖fderiv ℝ (g t) y v - h⁻¹ • (g t (y + h • v) - g t y)‖ < ε
    rw [hrew, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hpos'.le]
    calc h⁻¹ * ‖g t (y + h • v) - g t y - h • fderiv ℝ (g t) y v‖
        ≤ h⁻¹ * (N * h * ‖v‖ ^ 2 * h) :=
          mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr hpos'.le)
      _ = N * h * ‖v‖ ^ 2 := by field_simp
      _ < ε := hh1
  refine key.continuousOn (Eventually.frequently ?_)
  filter_upwards [h2, self_mem_nhdsWithin] with h hh hpos
  have hpos' : 0 < h := hpos
  have hshift : ContinuousOn (fun p : ℝ × E => g p.1 (p.2 + h • v))
      (Icc a b ×ˢ closedBall y₀ (r / 2)) := by
    have hc : ContinuousOn (fun p : ℝ × E => ((p.1, p.2 + h • v) : ℝ × E))
        (Icc a b ×ˢ closedBall y₀ (r / 2)) := by fun_prop
    refine hcont.comp hc ?_
    rintro ⟨t, y⟩ hp
    have ht : t ∈ Icc a b := hp.1
    have hy : y ∈ closedBall y₀ (r / 2) := hp.2
    refine ⟨ht, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    calc ‖y + h • v - y₀‖ = ‖(y - y₀) + h • v‖ := by congr 1; abel
      _ ≤ ‖y - y₀‖ + ‖h • v‖ := norm_add_le _ _
      _ = ‖y - y₀‖ + h * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hpos'.le]
      _ ≤ r := by linarith
  exact (hshift.sub (hcont.mono (prod_mono subset_rfl
    (closedBall_subset_closedBall (by linarith))))).const_smul _

/-- Joint continuity of all iterated derivatives on some time subinterval. -/
lemma joint_cont_iter {f : ℝ → E → E} {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (hcont : ContinuousOn (fun p : ℝ × E => f p.1 p.2) Ω)
    (hsm : ∀ t y, (t, y) ∈ Ω → ContDiffAt ℝ ∞ (f t) y)
    {y₀ : E} (hy₀ : ((0 : ℝ), y₀) ∈ Ω) (m : ℕ) :
    ∃ a b r : ℝ, a < b ∧ 0 < r ∧ Icc a b ×ˢ closedBall y₀ r ⊆ Ω ∧
      (∀ y ∈ closedBall y₀ r, ((0 : ℝ), y) ∈ Ω) ∧
      ∀ j ≤ m, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ j (f p.1) p.2)
        (Icc a b ×ˢ closedBall y₀ r) := by
  induction m with
  | zero =>
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.mp hΩ _ hy₀
    have hsub : Icc (-(ε / 2)) (ε / 2) ×ˢ closedBall y₀ (ε / 2) ⊆ Ω := by
      rintro ⟨t, y⟩ hp
      have ht : t ∈ Icc (-(ε / 2)) (ε / 2) := hp.1
      have hy : y ∈ closedBall y₀ (ε / 2) := hp.2
      apply hεs
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
        lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith)⟩
    refine ⟨-(ε / 2), ε / 2, ε / 2, by linarith, by linarith, hsub,
      fun y hy => hsub ⟨⟨by linarith, by linarith⟩, hy⟩, ?_⟩
    intro j hj
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    have hrw : (fun p : ℝ × E => iteratedFDeriv ℝ 0 (f p.1) p.2) =
        fun p => (continuousMultilinearCurryFin0 ℝ E E).symm (f p.1 p.2) := rfl
    rw [hrw]
    exact (continuousMultilinearCurryFin0 ℝ E E).symm.continuous.comp_continuousOn
      (hcont.mono hsub)
  | succ m ih =>
    obtain ⟨a, b, r, hab, hr, hsub, h0, hc⟩ := ih
    have hg : ∀ t ∈ Icc a b, ∀ y ∈ ball y₀ r,
        ContDiffAt ℝ 2 (iteratedFDeriv ℝ m (f t)) y := fun t ht y hy =>
      (contDiffAt_infty.mp (hsm t y (hsub ⟨ht, ball_subset_closedBall hy⟩))
        (m + 2)).iteratedFDeriv_right (by push_cast; exact (add_comm _ _).le)
    obtain ⟨a', b', N, haa, hab', hbb, hN, hlip⟩ := baire_lip hab hr (hc m le_rfl) hg
    have hIcc : Icc a' b' ⊆ Icc a b := Icc_subset_Icc haa hbb
    have hcf := cont_fderiv_of_lip (g := fun t y => iteratedFDeriv ℝ m (f t) y) (y₀ := y₀)
      (a := a') (b := b') (r := r / 2) (half_pos hr) hN
      ((hc m le_rfl).mono (prod_mono hIcc (closedBall_subset_closedBall (by linarith))))
      (fun t ht y hy => (hg t (hIcc ht) y (ball_subset_ball (by linarith) hy)).differentiableAt
        (by norm_num))
      (fun t ht y hy z hz => hlip t ht y hy z hz)
    have hK : Icc a' b' ×ˢ closedBall y₀ (r / 2 / 2) ⊆ Icc a b ×ˢ closedBall y₀ r :=
      prod_mono hIcc (closedBall_subset_closedBall (by linarith))
    refine ⟨a', b', r / 2 / 2, hab', by positivity, hK.trans hsub,
      fun y hy => h0 y (closedBall_subset_closedBall (by linarith) hy), ?_⟩
    intro j hj
    rcases Nat.lt_or_ge j (m + 1) with h | h
    · exact (hc j (Nat.lt_succ_iff.mp h)).mono hK
    · obtain rfl : j = m + 1 := le_antisymm hj h
      have hrw : (fun p : ℝ × E => iteratedFDeriv ℝ (m + 1) (f p.1) p.2) =
          fun p => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) E).symm
            (fderiv ℝ (iteratedFDeriv ℝ m (f p.1)) p.2) := rfl
      rw [hrw]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E)
        E).symm.continuous.comp_continuousOn hcf

lemma hasFDerivAt_param {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {g : ℝ → E → W} {a b : ℝ} (hab : a ≤ b) {y₀ : E} {r : ℝ}
    (hg : ContinuousOn (fun p : ℝ × E => g p.1 p.2) (Icc a b ×ˢ closedBall y₀ r))
    (hg' : ContinuousOn (fun p : ℝ × E => fderiv ℝ (g p.1) p.2) (Icc a b ×ˢ closedBall y₀ r))
    (hd : ∀ s ∈ Icc a b, ∀ y ∈ ball y₀ r, DifferentiableAt ℝ (g s) y) :
    ∀ y ∈ ball y₀ r,
      HasFDerivAt (fun z => ∫ s in a..b, g s z) (∫ s in a..b, fderiv ℝ (g s) y) y := by
  intro y hy
  have hcomp : IsCompact (Icc a b ×ˢ closedBall y₀ r) :=
    isCompact_Icc.prod (isCompact_closedBall y₀ r)
  obtain ⟨C, hC⟩ := hcomp.bddAbove_image hg'.norm
  have hsec : ∀ z ∈ closedBall y₀ r, ContinuousOn (fun s => g s z) (Icc a b) := fun z hz =>
    hg.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, hz⟩
  have hsec' : ∀ z ∈ closedBall y₀ r, ContinuousOn (fun s => fderiv ℝ (g s) z) (Icc a b) :=
    fun z hz =>
      hg'.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, hz⟩
  have hI : uIoc a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := MeasureTheory.volume) (s := ball y₀ r) (bound := fun _ => C)
    (F := fun z s => g s z) (F' := fun z s => fderiv ℝ (g s) z)
    (isOpen_ball.mem_nhds hy) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact ((hsec z (ball_subset_closedBall hz)).mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact ((hsec y (ball_subset_closedBall hy)).mono
      (by rw [uIcc_of_le hab])).intervalIntegrable
  · exact ((hsec' y (ball_subset_closedBall hy)).mono hI).aestronglyMeasurable
      measurableSet_uIoc
  · exact Eventually.of_forall fun s hs z hz =>
      hC ⟨(s, z), ⟨hI hs, ball_subset_closedBall hz⟩, rfl⟩
  · exact Eventually.of_forall fun s hs z hz => (hd s (hI hs) z hz).hasFDerivAt

lemma contDiffOn_param {a b : ℝ} (hab : a ≤ b) (y₀ : E) (r : ℝ) (k : ℕ) :
    ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (g : ℝ → E → W),
    (∀ j ≤ k, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ j (g p.1) p.2)
      (Icc a b ×ˢ closedBall y₀ r)) →
    (∀ s ∈ Icc a b, ∀ y ∈ ball y₀ r, ContDiffAt ℝ k (g s) y) →
    ContDiffOn ℝ k (fun y => ∫ s in a..b, g s y) (ball y₀ r) := by
  have hI : uIoc a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have hcomp : IsCompact (Icc a b ×ˢ closedBall y₀ r) :=
    isCompact_Icc.prod (isCompact_closedBall y₀ r)
  induction k with
  | zero =>
    intro W _ _ _ g hc _
    rw [Nat.cast_zero, contDiffOn_zero]
    have hg0 := cont0 (hc 0 le_rfl)
    obtain ⟨C, hC⟩ := hcomp.bddAbove_image hg0.norm
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C)
      (F := fun z s => g s z) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      have hsec : ContinuousOn (fun s => g s z) (Icc a b) :=
        hg0.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs => ⟨hs, ball_subset_closedBall hz⟩
      exact (hsec.mono hI).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact Eventually.of_forall fun s hs =>
        hC ⟨(s, z), ⟨hI hs, ball_subset_closedBall hz⟩, rfl⟩
    · refine Eventually.of_forall fun s hs => ?_
      have hz : ContinuousOn (fun z => g s z) (closedBall y₀ r) :=
        hg0.comp (continuous_const.prodMk continuous_id).continuousOn
          fun z hz => ⟨hI hs, hz⟩
      exact hz.continuousAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall)
  | succ k ih =>
    intro W _ _ _ g hc hs
    have hg0 := cont0 (hc 0 (Nat.zero_le _))
    have hg1 := cont1 (hc 1 (by omega))
    have hd : ∀ s ∈ Icc a b, ∀ y ∈ ball y₀ r, DifferentiableAt ℝ (g s) y :=
      fun s hs' y hy => (hs s hs' y hy).differentiableAt (by simp)
    have hF := hasFDerivAt_param hab hg0 hg1 hd
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun y hy => (hF y hy).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    have h_eq : EqOn (fderiv ℝ (fun y => ∫ s in a..b, g s y))
        (fun y => ∫ s in a..b, fderiv ℝ (g s) y) (ball y₀ r) :=
      fun y hy => (hF y hy).fderiv
    refine (ih (E →L[ℝ] W) (fun s y => fderiv ℝ (g s) y) ?_ ?_).congr h_eq
    · intro j hj
      refine ((continuousMultilinearCurryRightEquiv' ℝ j E W).continuous.comp_continuousOn
        (hc (j + 1) (by omega))).congr fun p _ => ?_
      simp only [Function.comp_apply, iteratedFDeriv_succ_eq_comp_right,
        LinearIsometryEquiv.apply_symm_apply]
    · intro s hs' y hy
      exact (hs s hs' y hy).fderiv_right (by push_cast; exact le_rfl)

/-- The core local statement. -/
lemma local_main {f : ℝ → E → E} {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (hcont : ContinuousOn (fun p : ℝ × E => f p.1 p.2) Ω)
    (hsm : ∀ t y, (t, y) ∈ Ω → ContDiffAt ℝ ∞ (f t) y)
    (h0 : ∀ y, ((0 : ℝ), y) ∈ Ω → f 0 y = y)
    (hgrp : ∀ s t y, (t, y) ∈ Ω → (s, f t y) ∈ Ω → f (s + t) y = f s (f t y))
    (hinv : ∀ t y, (t, y) ∈ Ω → (-t, f t y) ∈ Ω ∧ f (-t) (f t y) = y)
    {y₀ : E} (hy₀ : ((0 : ℝ), y₀) ∈ Ω) (k : ℕ) :
    ∃ w : E → E, ContDiffAt ℝ k w y₀ ∧
      ∀ᶠ y in 𝓝 y₀, HasDerivAt (fun t => f t y) (w y) 0 := by
  obtain ⟨a, b, r, hab, hr, hsub, hz, hc⟩ := joint_cont_iter hΩ hcont hsm hy₀ (k + 1)
  have hsmk : ∀ (j : ℕ) t y, (t, y) ∈ Ω → ContDiffAt ℝ j (f t) y :=
    fun j t y h => contDiffAt_infty.mp (hsm t y h) j
  have hy₀b : y₀ ∈ ball y₀ r := mem_ball_self hr
  have hy₀c : y₀ ∈ closedBall y₀ r := mem_closedBall_self hr.le
  have hg0 : ContinuousOn (fun p : ℝ × E => f p.1 p.2) (Icc a b ×ˢ closedBall y₀ r) :=
    hcont.mono hsub
  have hg1 : ContinuousOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)
      (Icc a b ×ˢ closedBall y₀ r) := cont1 (hc 1 (by omega))
  have haΩ : (a, y₀) ∈ Ω := hsub ⟨left_mem_Icc.mpr hab.le, hy₀c⟩
  -- the derivative of `f a` at `y₀` is invertible
  obtain ⟨A', hA'⟩ : ∃ A' : E ≃L[ℝ] E, (A' : E →L[ℝ] E) = fderiv ℝ (f a) y₀ := by
    have hi := hinv a y₀ haΩ
    have hB : HasFDerivAt (f (-a)) (fderiv ℝ (f (-a)) (f a y₀)) (f a y₀) :=
      ((hsmk 1 _ _ hi.1).differentiableAt (by simp)).hasFDerivAt
    have hAd : HasFDerivAt (f a) (fderiv ℝ (f a) y₀) y₀ :=
      ((hsmk 1 _ _ haΩ).differentiableAt (by simp)).hasFDerivAt
    have hcompd := hB.comp y₀ hAd
    have hev : (f (-a) ∘ f a) =ᶠ[𝓝 y₀] id := by
      filter_upwards [ev_snd hΩ haΩ] with y hy
      exact (hinv a y hy).2
    have hid : (fderiv ℝ (f (-a)) (f a y₀)).comp (fderiv ℝ (f a) y₀) =
        ContinuousLinearMap.id ℝ E :=
      (hcompd.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id y₀)
    have hinj : Function.Injective (fderiv ℝ (f a) y₀) := by
      refine Function.LeftInverse.injective (g := fderiv ℝ (f (-a)) (f a y₀)) fun x => ?_
      have := congrArg (fun L : E →L[ℝ] E => L x) hid
      simpa using this
    refine ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ (f a) y₀ : E →ₗ[ℝ] E)
      hinj).toContinuousLinearEquiv, ?_⟩
    ext x
    simp
  -- openness of the set of invertible maps
  obtain ⟨η, hη, hηs⟩ := Metric.isOpen_iff.mp
    (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := E)) (fderiv ℝ (f a) y₀) ⟨A', hA'⟩
  have hcs : ContinuousOn (fun s => fderiv ℝ (f s) y₀) (Icc a b) :=
    hg1.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, hy₀c⟩
  obtain ⟨ε, hε, hεb, hεA⟩ : ∃ ε > 0, a + ε ≤ b ∧
      ∀ s ∈ Icc a (a + ε), ‖fderiv ℝ (f s) y₀ - fderiv ℝ (f a) y₀‖ ≤ η / 2 := by
    have hca := hcs a (left_mem_Icc.mpr hab.le)
    rw [Metric.continuousWithinAt_iff] at hca
    obtain ⟨d, hd, hdd⟩ := hca (η / 2) (half_pos hη)
    have hm1 := min_le_left (d / 2) (b - a)
    have hm2 := min_le_right (d / 2) (b - a)
    refine ⟨min (d / 2) (b - a), lt_min (half_pos hd) (sub_pos.mpr hab), by linarith,
      fun s hs => ?_⟩
    have hsb : s ∈ Icc a b := ⟨hs.1, by linarith [hs.2]⟩
    have := hdd hsb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    rw [dist_eq_norm] at this
    exact this.le
  have hle : a ≤ a + ε := by linarith
  have hIε : Icc a (a + ε) ⊆ Icc a b := Icc_subset_Icc le_rfl hεb
  have hKε : Icc a (a + ε) ×ˢ closedBall y₀ r ⊆ Icc a b ×ˢ closedBall y₀ r :=
    prod_mono hIε subset_rfl
  obtain ⟨G, hG⟩ : ∃ G : E → E, G = fun y => ∫ s in a..(a + ε), f s y := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : E → E, F = fun y => ε⁻¹ • G y := ⟨_, rfl⟩
  have hGcd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) G (ball y₀ r) := by
    rw [hG]
    exact contDiffOn_param hle y₀ r (k + 1) E f (fun j hj => (hc j hj).mono hKε)
      (fun s hs y hy => hsmk (k + 1) s y (hsub ⟨hIε hs, ball_subset_closedBall hy⟩))
  have hGd : ∀ y ∈ ball y₀ r,
      HasFDerivAt G (∫ s in a..(a + ε), fderiv ℝ (f s) y) y := by
    rw [hG]
    exact hasFDerivAt_param hle (hg0.mono hKε) (hg1.mono hKε)
      (fun s hs y hy =>
        (hsmk 1 s y (hsub ⟨hIε hs, ball_subset_closedBall hy⟩)).differentiableAt (by simp))
  have hFcdy : ∀ y ∈ ball y₀ r, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F y := by
    intro y hy
    rw [hF]
    exact (hGcd.contDiffAt (isOpen_ball.mem_nhds hy)).const_smul ε⁻¹
  have hFd : ∀ y ∈ ball y₀ r,
      HasFDerivAt F (ε⁻¹ • ∫ s in a..(a + ε), fderiv ℝ (f s) y) y := by
    intro y hy
    rw [hF]
    exact (hGd y hy).const_smul ε⁻¹
  have hnear : ‖fderiv ℝ F y₀ - fderiv ℝ (f a) y₀‖ < η := by
    rw [(hFd y₀ hy₀b).fderiv]
    have hint : IntervalIntegrable (fun s => fderiv ℝ (f s) y₀) MeasureTheory.volume a (a + ε) :=
      (hcs.mono (by rw [uIcc_of_le hle]; exact hIε)).intervalIntegrable
    have h1 : ε⁻¹ • (∫ s in a..(a + ε), fderiv ℝ (f s) y₀) - fderiv ℝ (f a) y₀ =
        ε⁻¹ • ∫ s in a..(a + ε), (fderiv ℝ (f s) y₀ - fderiv ℝ (f a) y₀) := by
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
        intervalIntegral.integral_const, smul_sub, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hε.ne', one_smul]
    rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hε.le]
    have h2 : ‖∫ s in a..(a + ε), (fderiv ℝ (f s) y₀ - fderiv ℝ (f a) y₀)‖ ≤
        η / 2 * |a + ε - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
        hεA s (by rw [uIoc_of_le hle] at hs; exact Ioc_subset_Icc_self hs)
    rw [add_sub_cancel_left, abs_of_pos hε] at h2
    calc ε⁻¹ * ‖∫ s in a..(a + ε), (fderiv ℝ (f s) y₀ - fderiv ℝ (f a) y₀)‖
        ≤ ε⁻¹ * (η / 2 * ε) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε.le)
      _ = η / 2 := by field_simp
      _ < η := by linarith
  obtain ⟨e₀, he₀⟩ := hηs (mem_ball_iff_norm.mpr hnear)
  have hfd : ContDiffAt ℝ k (fderiv ℝ F) y₀ :=
    (hFcdy y₀ hy₀b).fderiv_right (by push_cast; exact le_rfl)
  have hinvc : ContDiffAt ℝ k (fun y => ContinuousLinearMap.inverse (fderiv ℝ F y)) y₀ := by
    have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := k) e₀
    rw [he₀] at h
    exact h.comp y₀ hfd
  have hbΩ : (a + ε, y₀) ∈ Ω := hsub ⟨⟨hle, hεb⟩, hy₀c⟩
  have hw2 : ContDiffAt ℝ k (fun y => ε⁻¹ • (f (a + ε) y - f a y)) y₀ :=
    ((hsmk k _ _ hbΩ).sub (hsmk k _ _ haΩ)).const_smul ε⁻¹
  refine ⟨fun y => ContinuousLinearMap.inverse (fderiv ℝ F y) (ε⁻¹ • (f (a + ε) y - f a y)),
    hinvc.clm_apply hw2, ?_⟩
  have hmem : fderiv ℝ F y₀ ∈ range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) := ⟨e₀, he₀⟩
  have hev1 := hfd.continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds hmem)
  filter_upwards [hev1, isOpen_ball.mem_nhds hy₀b] with y hy1 hyb
  obtain ⟨e, he⟩ := hy1
  have hyc : y ∈ closedBall y₀ r := ball_subset_closedBall hyb
  have hy0 : ((0 : ℝ), y) ∈ Ω := hz y hyc
  have hu0 : f 0 y = y := h0 y hy0
  have huc : ContinuousAt (fun t => f t y) 0 := by
    have h1 : ContinuousAt (fun t : ℝ => ((t, y) : ℝ × E)) 0 := by fun_prop
    exact ContinuousAt.comp_of_eq (g := fun p : ℝ × E => f p.1 p.2)
      (hcont.continuousAt (hΩ.mem_nhds hy0)) h1 rfl
  have hev_t1 : ∀ᶠ t : ℝ in 𝓝 0, (t, y) ∈ Ω := ev_fst hΩ hy0
  have hev_t2 : ∀ᶠ t : ℝ in 𝓝 0, f t y ∈ ball y₀ r :=
    huc.preimage_mem_nhds (by
      show ball y₀ r ∈ 𝓝 (f 0 y)
      rw [hu0]; exact isOpen_ball.mem_nhds hyb)
  have hFu : (fun t => F (f t y)) =ᶠ[𝓝 0]
      fun t => ε⁻¹ • ∫ s in (a + t)..(a + ε + t), f s y := by
    filter_upwards [hev_t1, hev_t2] with t ht1 ht2
    rw [hF, hG]
    show ε⁻¹ • (∫ s in a..(a + ε), f s (f t y)) = ε⁻¹ • ∫ s in (a + t)..(a + ε + t), f s y
    congr 1
    rw [← intervalIntegral.integral_comp_add_right (fun s => f s y) t]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hle] at hs
    exact (hgrp s t y ht1 (hsub ⟨hIε hs, ball_subset_closedBall ht2⟩)).symm
  have hΦ : HasDerivAt (fun t : ℝ => ε⁻¹ • ∫ s in (a + t)..(a + ε + t), f s y)
      (ε⁻¹ • (f (a + ε) y - f a y)) 0 := by
    have hya : (a, y) ∈ Ω := hsub ⟨left_mem_Icc.mpr hab.le, hyc⟩
    have hyb' : (a + ε, y) ∈ Ω := hsub ⟨⟨hle, hεb⟩, hyc⟩
    have hUo : IsOpen {s : ℝ | (s, y) ∈ Ω} :=
      hΩ.preimage (by fun_prop : Continuous fun s : ℝ => ((s, y) : ℝ × E))
    have hcU : ContinuousOn (fun s => f s y) {s : ℝ | (s, y) ∈ Ω} :=
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => hs
    have hint : IntervalIntegrable (fun s => f s y) MeasureTheory.volume a (a + ε) :=
      (hcU.mono (by
        rw [uIcc_of_le hle]
        exact fun s hs => hsub ⟨hIε hs, hyc⟩)).intervalIntegrable
    have hfd := intervalIntegral.integral_hasFDerivAt hint
      (hcU.stronglyMeasurableAtFilter hUo a hya) (hcU.stronglyMeasurableAtFilter hUo _ hyb')
      (hcU.continuousAt (hUo.mem_nhds hya)) (hcU.continuousAt (hUo.mem_nhds hyb'))
    have hcurve : HasDerivAt (fun t : ℝ => ((a + t, a + ε + t) : ℝ × ℝ)) ((1 : ℝ), (1 : ℝ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add a).prodMk ((hasDerivAt_id (0 : ℝ)).const_add (a + ε))
    have hd3 := hfd.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp)
    have hd4 : HasDerivAt (fun t : ℝ => ∫ s in (a + t)..(a + ε + t), f s y)
        (f (a + ε) y - f a y) 0 := by simpa [Function.comp_def] using hd3
    exact hd4.const_smul ε⁻¹
  have hFy : HasStrictFDerivAt F (e : E →L[ℝ] E) y := by
    have := (hFcdy y hyb).hasStrictFDerivAt (by simp)
    rwa [← he] at this
  have hloc : ∀ᶠ t in 𝓝 (0 : ℝ), hFy.localInverse F e y (F (f t y)) = f t y := by
    have huc' : Tendsto (fun t => f t y) (𝓝 0) (𝓝 y) := by
      have := huc.tendsto
      rwa [hu0] at this
    exact huc'.eventually hFy.eventually_left_inverse
  have hΦ' : HasDerivAt (fun t => F (f t y)) (ε⁻¹ • (f (a + ε) y - f a y)) 0 :=
    hΦ.congr_of_eventuallyEq hFu
  have hinvd : HasFDerivAt (hFy.localInverse F e y) (e.symm : E →L[ℝ] E) (F (f 0 y)) := by
    rw [hu0]; exact hFy.to_localInverse.hasFDerivAt
  have hcomp := hinvd.comp_hasDerivAt (0 : ℝ) hΦ'
  have hfin : HasDerivAt (fun t => f t y) (e.symm (ε⁻¹ • (f (a + ε) y - f a y))) 0 :=
    hcomp.congr_of_eventuallyEq (hloc.mono fun t ht => ht.symm)
  show HasDerivAt (fun t => f t y)
    (ContinuousLinearMap.inverse (fderiv ℝ F y) (ε⁻¹ • (f (a + ε) y - f a y))) 0
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact hfin

lemma local_cor {f : ℝ → E → E} {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (hcont : ContinuousOn (fun p : ℝ × E => f p.1 p.2) Ω)
    (hsm : ∀ t y, (t, y) ∈ Ω → ContDiffAt ℝ ∞ (f t) y)
    (h0 : ∀ y, ((0 : ℝ), y) ∈ Ω → f 0 y = y)
    (hgrp : ∀ s t y, (t, y) ∈ Ω → (s, f t y) ∈ Ω → f (s + t) y = f s (f t y))
    (hinv : ∀ t y, (t, y) ∈ Ω → (-t, f t y) ∈ Ω ∧ f (-t) (f t y) = y)
    {y₀ : E} (hy₀ : ((0 : ℝ), y₀) ∈ Ω) :
    HasDerivAt (fun t => f t y₀) (deriv (fun t => f t y₀) 0) 0 ∧
      ContDiffAt ℝ ∞ (fun y => deriv (fun t => f t y) 0) y₀ := by
  constructor
  · obtain ⟨w, -, hw⟩ := local_main hΩ hcont hsm h0 hgrp hinv hy₀ 0
    have := hw.self_of_nhds
    rw [this.deriv]
    exact this
  · rw [contDiffAt_infty]
    intro k
    obtain ⟨w, hwc, hw⟩ := local_main hΩ hcont hsm h0 hgrp hinv hy₀ k
    exact hwc.congr_of_eventuallyEq (hw.mono fun y hy => hy.deriv)

end Analysis

section GlobalFlow

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma main_proof
    (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (φ : ℝ → Diffeomorph (𝓡 n) (𝓡 n) M M ∞)
    (h0 : φ 0 = Diffeomorph.refl (𝓡 n) M ∞)
    (hadd : ∀ s t : ℝ, φ (s + t) = (φ t).trans (φ s))
    (hcont_map : Continuous (fun t : ℝ => (⟨φ t, (φ t).continuous⟩ : ContinuousMap M M))) :
    ∃ V : (x : M) → TangentSpace (𝓡 n) x,
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) ∧
      ∀ x : M, IsMIntegralCurve (fun t : ℝ => φ t x) V := by
  have hjoint : Continuous (fun p : ℝ × M => φ p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × M =>
        ((⟨φ p.1, (φ p.1).continuous⟩ : ContinuousMap M M), p.2)) :=
      (hcont_map.comp continuous_fst).prodMk continuous_snd
    exact continuous_eval.comp h1
  have hφ0 : ∀ x : M, φ 0 x = x := fun x => by rw [h0]; rfl
  have hφadd : ∀ s t : ℝ, ∀ x : M, φ (s + t) x = φ s (φ t x) := fun s t x => by
    rw [hadd s t]; rfl
  have hlocal : ∀ x₀ : M,
      (∀ x ∈ (extChartAt (𝓡 n) x₀).source, HasDerivAt (fun t => extChartAt (𝓡 n) x₀ (φ t x))
        (deriv (fun t => extChartAt (𝓡 n) x₀ (φ t x)) 0) 0) ∧
      ContDiffAt ℝ ∞ (fun y => deriv (fun t => extChartAt (𝓡 n) x₀
        (φ t ((extChartAt (𝓡 n) x₀).symm y))) 0) (extChartAt (𝓡 n) x₀ x₀) := by
    intro x₀
    obtain ⟨e, he⟩ : ∃ e : PartialEquiv M (Euc n), e = extChartAt (𝓡 n) x₀ := ⟨_, rfl⟩
    rw [← he]
    have htgt : IsOpen e.target := by rw [he]; exact isOpen_extChartAt_target (I := 𝓡 n) x₀
    have hsrc : IsOpen e.source := by rw [he]; exact isOpen_extChartAt_source (I := 𝓡 n) x₀
    have hesymm : ContinuousOn e.symm e.target := by
      rw [he]; exact continuousOn_extChartAt_symm (I := 𝓡 n) x₀
    have hecont : ContinuousOn e e.source := by
      rw [he]; exact continuousOn_extChartAt (I := 𝓡 n) x₀
    let f : ℝ → Euc n → Euc n := fun t y => e (φ t (e.symm y))
    let Ω : Set (ℝ × Euc n) := {p | p.2 ∈ e.target ∧ φ p.1 (e.symm p.2) ∈ e.source}
    have hcs : ContinuousOn (fun p : ℝ × Euc n => φ p.1 (e.symm p.2))
        (Prod.snd ⁻¹' e.target) := by
      have h1 : ContinuousOn (fun p : ℝ × Euc n => ((p.1, e.symm p.2) : ℝ × M))
          (Prod.snd ⁻¹' e.target) :=
        continuous_fst.continuousOn.prodMk
          (hesymm.comp continuous_snd.continuousOn fun p hp => hp)
      exact hjoint.comp_continuousOn h1
    have hΩ : IsOpen Ω := hcs.isOpen_inter_preimage (htgt.preimage continuous_snd) hsrc
    have hcontf : ContinuousOn (fun p : ℝ × Euc n => f p.1 p.2) Ω :=
      hecont.comp (hcs.mono fun p hp => hp.1) fun p hp => hp.2
    have hsm : ∀ t y, (t, y) ∈ Ω → ContDiffAt ℝ ∞ (f t) y := by
      intro t y hty
      have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (φ t) (e.symm y) := (φ t).contMDiff.contMDiffAt
      have h2 : ContMDiffAt 𝓘(ℝ, Euc n) (𝓡 n) ∞ e.symm y := by
        rw [he]
        exact (contMDiffOn_extChartAt_symm (I := 𝓡 n) x₀).contMDiffAt
          (by rw [← he]; exact htgt.mem_nhds hty.1)
      have h3 : ContMDiffAt (𝓡 n) 𝓘(ℝ, Euc n) ∞ e (φ t (e.symm y)) := by
        have hmem : φ t (e.symm y) ∈ (chartAt (Euc n) x₀).source := by
          have := hty.2
          rw [he, extChartAt_source] at this
          rw [he]
          exact this
        rw [he]
        rw [he] at hmem
        exact contMDiffAt_extChartAt' hmem
      have h4 : ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) ∞ (f t) y := h3.comp y (h1.comp y h2)
      exact contMDiffAt_iff_contDiffAt.mp h4
    have h0f : ∀ y, ((0 : ℝ), y) ∈ Ω → f 0 y = y := fun y hy => by
      show e (φ 0 (e.symm y)) = y
      rw [hφ0]; exact e.right_inv hy.1
    have hgrpf : ∀ s t y, (t, y) ∈ Ω → (s, f t y) ∈ Ω → f (s + t) y = f s (f t y) :=
      fun s t y hty _ => by
        show e (φ (s + t) (e.symm y)) = e (φ s (e.symm (e (φ t (e.symm y)))))
        rw [e.left_inv hty.2, hφadd]
    have hinvf : ∀ t y, (t, y) ∈ Ω → (-t, f t y) ∈ Ω ∧ f (-t) (f t y) = y := fun t y hty => by
      have h1 : e.symm (e (φ t (e.symm y))) = φ t (e.symm y) := e.left_inv hty.2
      have h2 : φ (-t) (φ t (e.symm y)) = e.symm y := by
        rw [← hφadd, neg_add_cancel, hφ0]
      refine ⟨⟨e.map_source hty.2, ?_⟩, ?_⟩
      · show φ (-t) (e.symm (e (φ t (e.symm y)))) ∈ e.source
        rw [h1, h2]; exact e.map_target hty.1
      · show e (φ (-t) (e.symm (e (φ t (e.symm y))))) = y
        rw [h1, h2]; exact e.right_inv hty.1
    have hΩ0 : ∀ y ∈ e.target, ((0 : ℝ), y) ∈ Ω := fun y hy =>
      ⟨hy, by show φ 0 (e.symm y) ∈ e.source; rw [hφ0]; exact e.map_target hy⟩
    have hx₀ : x₀ ∈ e.source := by rw [he]; exact mem_extChartAt_source (I := 𝓡 n) x₀
    constructor
    · intro x hx
      have := (local_cor hΩ hcontf hsm h0f hgrpf hinvf (hΩ0 (e x) (e.map_source hx))).1
      have heq : (fun t => f t (e x)) = fun t => e (φ t x) := by
        funext t
        show e (φ t (e.symm (e x))) = e (φ t x)
        rw [e.left_inv hx]
      rwa [heq] at this
    · exact (local_cor hΩ hcontf hsm h0f hgrpf hinvf (hΩ0 (e x₀) (e.map_source hx₀))).2
  -- the global vector field
  let V : (x : M) → TangentSpace (𝓡 n) x :=
    fun x => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => φ t x) 0 1
  have hmfderiv0 : ∀ x : M, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun t => φ t x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V x)) := by
    intro x
    have hd : HasDerivAt (fun t => extChartAt (𝓡 n) x (φ t x))
        (deriv (fun t => extChartAt (𝓡 n) x (φ t x)) 0) 0 :=
      (hlocal x).1 x (mem_extChartAt_source (I := 𝓡 n) x)
    have hmdiff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (fun t => φ t x) 0 := by
      rw [mdifferentiableAt_iff_of_mem_source (mem_chart_source ℝ 0)
        (by rw [hφ0]; exact mem_chart_source (Euc n) x)]
      refine ⟨(hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt, ?_⟩
      have hdw := hd.differentiableAt.differentiableWithinAt (s := (univ : Set ℝ))
      simpa [Function.comp_def, chartAt_self_eq] using hdw
    have hmf := hmdiff.hasMFDerivAt
    have heq : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => φ t x) 0 = (1 : ℝ →L[ℝ] ℝ).smulRight (V x) := by
      refine ContinuousLinearMap.ext fun (s : ℝ) => ?_
      have hs : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => φ t x) 0 (s • (1 : ℝ)) =
          s • mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => φ t x) 0 (1 : ℝ) :=
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => φ t x) 0).map_smul s (1 : ℝ)
      rw [smul_eq_mul, mul_one] at hs
      exact hs
    rwa [heq] at hmf
  refine ⟨V, ?_, ?_⟩
  · intro x₀
    rw [Bundle.contMDiffAt_section]
    obtain ⟨hU_deriv, hcd_v⟩ := hlocal x₀
    have hU : (extChartAt (𝓡 n) x₀).source ∈ 𝓝 x₀ := extChartAt_source_mem_nhds (I := 𝓡 n) x₀
    have hev : (fun x => (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀ ⟨x, V x⟩).2) =ᶠ[𝓝 x₀]
        (fun x => deriv (fun t => extChartAt (𝓡 n) x₀
          (φ t ((extChartAt (𝓡 n) x₀).symm (extChartAt (𝓡 n) x₀ x)))) 0) := by
      filter_upwards [hU] with x hx
      have hx_src : x ∈ (chartAt (Euc n) x₀).source := by
        simpa [extChartAt_source] using hx
      have htriv : (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀ ⟨x, V x⟩).2 =
          mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x₀) x (V x) := by
        have h1 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 n) hx_src
        have hx_base : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀).baseSet := hx_src
        have h2 : (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀).continuousLinearMapAt ℝ x (V x) =
            (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀ ⟨x, V x⟩).2 := by
          rw [Bundle.Trivialization.continuousLinearMapAt_apply,
            Bundle.Trivialization.linearMapAt_def_of_mem _ hx_base]
          rfl
        rw [← h2, h1]
        rfl
      rw [htriv]
      have he_mf : HasMFDerivAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x₀) (φ 0 x)
          (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x₀) x) := by
        rw [hφ0]
        exact (mdifferentiableAt_extChartAt hx_src).hasMFDerivAt
      have hcomp := he_mf.comp 0 (hmfderiv0 x)
      have hcomp2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (extChartAt (𝓡 n) x₀ ∘ fun t => φ t x) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv (fun t => extChartAt (𝓡 n) x₀ (φ t x)) 0)) :=
        hasMFDerivAt_iff_hasFDerivAt.mpr (hU_deriv x hx).hasFDerivAt
      have huniq := hcomp.mfderiv.symm.trans hcomp2.mfderiv
      have hval : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x₀) x (V x) =
          deriv (fun t => extChartAt (𝓡 n) x₀ (φ t x)) 0 := by
        have h := congrArg (fun L => L (1 : ℝ)) huniq
        change mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x₀) x ((1 : ℝ) • V x) =
          (1 : ℝ) • deriv (fun t => extChartAt (𝓡 n) x₀ (φ t x)) 0 at h
        rwa [one_smul, one_smul] at h
      rw [hval]
      congr 1; funext t; rw [(extChartAt (𝓡 n) x₀).left_inv hx]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have hcd_m : ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) ∞
        (fun y => deriv (fun t => extChartAt (𝓡 n) x₀
          (φ t ((extChartAt (𝓡 n) x₀).symm y))) 0) (extChartAt (𝓡 n) x₀ x₀) :=
      contMDiffAt_iff_contDiffAt.mpr hcd_v
    exact hcd_m.comp x₀ (contMDiffAt_extChartAt (I := 𝓡 n) (x := x₀))
  · intro x t
    have hshift : (fun s => φ s x) = (fun u => φ u (φ t x)) ∘ (fun s => s - t) := by
      ext s
      simp [← hφadd]
    have h1 := hmfderiv0 (φ t x)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - t) t (ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id t).sub_const t)
    have h1' : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun u => φ u (φ t x)) ((fun s => s - t) t)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (φ t x))) := by
      dsimp only
      rw [sub_self]
      exact h1
    have hcomp := HasMFDerivAt.comp (f := fun s => s - t) t h1' h2
    have hcomp' : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun s => φ s x) t
        (((1 : ℝ →L[ℝ] ℝ).smulRight (V (φ t x))).comp (ContinuousLinearMap.id ℝ ℝ)) := by
      rwa [← hshift] at hcomp
    refine ⟨hcomp'.1, Eq.mp (congrArg (fun L => HasFDerivWithinAt _ L _ _) ?_) hcomp'.2⟩
    exact ContinuousLinearMap.ext fun v => rfl

end GlobalFlow

end OMA.P_mo_512153

theorem OMA.solution : type_of% @OMA.S_mo_512153.main := by
  intro n M _ _ _ _ _ _ φ ⟨h0, hadd, hcont⟩
  exact OMA.P_mo_512153.main_proof n M φ h0 hadd hcont
