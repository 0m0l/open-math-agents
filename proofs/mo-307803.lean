import OMAStatements.S_mo_307803
import Mathlib

namespace OMA.P307803

noncomputable def σ (s : ℝ) : ℝ := max 0 (min s 1)

lemma σ_cont : Continuous σ := by unfold σ; fun_prop

lemma σ_mono : Monotone σ := fun a b h => max_le_max le_rfl (min_le_min h le_rfl)

lemma σ_nonneg (s : ℝ) : 0 ≤ σ s := le_max_left _ _

lemma σ_le_one (s : ℝ) : σ s ≤ 1 := max_le zero_le_one (min_le_right _ _)

noncomputable def ψ (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, σ u

lemma ψ_hasDerivAt (s : ℝ) : HasDerivAt ψ (σ s) s :=
  (σ_cont.integral_hasStrictDerivAt 0 s).hasDerivAt

lemma ψ_differentiable : Differentiable ℝ ψ := fun s => (ψ_hasDerivAt s).differentiableAt

lemma ψ_deriv : deriv ψ = σ := funext fun s => (ψ_hasDerivAt s).deriv

lemma ψ_contDiff : ContDiff ℝ 1 ψ := by
  rw [contDiff_one_iff_deriv]
  exact ⟨ψ_differentiable, ψ_deriv ▸ σ_cont⟩

lemma ψ_mono : Monotone ψ :=
  monotone_of_deriv_nonneg ψ_differentiable (fun s => ψ_deriv ▸ σ_nonneg s)

lemma ψ_convex : ConvexOn ℝ Set.univ ψ :=
  (ψ_deriv ▸ σ_mono : Monotone (deriv ψ)).convexOn_univ_of_deriv ψ_differentiable

lemma ψ_zero : ψ 0 = 0 := by simp [ψ]

lemma ψ_eq_zero {s : ℝ} (hs : s ≤ 0) : ψ s = 0 :=
  le_antisymm (ψ_zero ▸ ψ_mono hs) (by
    have : ∀ u ∈ Set.uIcc (0 : ℝ) s, σ u = 0 := by
      intro u hu
      rw [Set.uIcc_of_ge hs] at hu
      have hu0 : u ≤ 0 := hu.2
      simp only [σ]
      rw [min_eq_left (by linarith), max_eq_left hu0]
    rw [ψ, intervalIntegral.integral_congr this]; simp)

lemma ψ_nonneg (s : ℝ) : 0 ≤ ψ s := by
  rcases le_total s 0 with h | h
  · rw [ψ_eq_zero h]
  · exact ψ_zero ▸ ψ_mono h

lemma ψ_le {s : ℝ} (hs : 0 ≤ s) : ψ s ≤ s := by
  have : ψ s ≤ ∫ u in (0 : ℝ)..s, (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on hs (σ_cont.intervalIntegrable _ _)
      intervalIntegrable_const
    intro u _; exact σ_le_one u
  simpa using this

lemma ψ_ge (s : ℝ) : s - 1 ≤ ψ s := by
  rcases le_total s 1 with h | h
  · linarith [ψ_nonneg s]
  · have h1 : ψ s = ψ 1 + ∫ u in (1 : ℝ)..s, σ u := by
      rw [ψ, ψ, intervalIntegral.integral_add_adjacent_intervals (σ_cont.intervalIntegrable _ _)
        (σ_cont.intervalIntegrable _ _)]
    have h2 : ∫ u in (1 : ℝ)..s, σ u = ∫ u in (1 : ℝ)..s, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le h] at hu
      simp [σ, hu.1]
    rw [h1, h2]
    simp
    linarith [ψ_nonneg 1]

/-! The function Φ for a threshold sequence `M` with `k ≤ M k`. -/

noncomputable def Φ (M : ℕ → ℝ) (t : ℝ) : ℝ := t + ∑' k, ψ (t - M k)

section
variable {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k)
include hM

lemma term_zero {t : ℝ} {n : ℕ} (ht : t < n) {k : ℕ} (hk : n ≤ k) : ψ (t - M k) = 0 := by
  apply ψ_eq_zero
  have : (n : ℝ) ≤ k := by exact_mod_cast hk
  linarith [hM k]

lemma summable_terms (t : ℝ) : Summable fun k => ψ (t - M k) := by
  obtain ⟨n, hn⟩ := exists_nat_gt t
  apply summable_of_ne_finset_zero (s := Finset.range n)
  intro k hk
  exact term_zero hM hn (by simpa using hk)

lemma Φ_eq {t : ℝ} {n : ℕ} (ht : t < n) :
    Φ M t = t + ∑ k ∈ Finset.range n, ψ (t - M k) := by
  rw [Φ, tsum_eq_sum]
  intro k hk
  exact term_zero hM ht (by simpa using hk)

lemma Φ_contDiff : ContDiff ℝ 1 (Φ M) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt x
  have hfin : ContDiff ℝ 1 (fun t => t + ∑ k ∈ Finset.range n, ψ (t - M k)) := by
    apply contDiff_id.add
    apply ContDiff.sum
    intro k _
    exact ψ_contDiff.comp (contDiff_id.sub contDiff_const)
  apply hfin.contDiffAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hn] with t ht
  exact Φ_eq hM ht

lemma Φ_strictMono : StrictMono (Φ M) := by
  intro x y hxy
  unfold Φ
  have : ∑' k, ψ (x - M k) ≤ ∑' k, ψ (y - M k) :=
    Summable.tsum_le_tsum (fun k => ψ_mono (by linarith)) (summable_terms hM x) (summable_terms hM y)
  linarith

lemma Φ_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Φ M t := by
  unfold Φ
  have : (0 : ℝ) ≤ ∑' k, ψ (t - M k) := tsum_nonneg fun k => ψ_nonneg (t - M k)
  linarith

lemma Φ_convex : ConvexOn ℝ (Set.Ici 0) (Φ M) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max x y)
  have hx : x < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hy : y < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hxy : a • x + b • y < n := by
    have : a • x + b • y ≤ max x y := by
      simp only [smul_eq_mul]
      nlinarith [le_max_left x y, le_max_right x y]
    linarith
  rw [Φ_eq hM hx, Φ_eq hM hy, Φ_eq hM hxy]
  simp only [smul_eq_mul] at *
  have key : ∀ k ∈ Finset.range n, ψ (a * x + b * y - M k) ≤
      a * ψ (x - M k) + b * ψ (y - M k) := by
    intro k _
    have := ψ_convex.2 (Set.mem_univ (x - M k)) (Set.mem_univ (y - M k)) ha hb hab
    simp only [smul_eq_mul] at this
    have e : a * (x - M k) + b * (y - M k) = a * x + b * y - M k := by
      have : a * M k + b * M k = M k := by rw [← add_mul, hab, one_mul]
      linarith
    rwa [e] at this
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  nlinarith

lemma Φ_superlinear : Filter.Tendsto (fun t => Φ M t / t) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  obtain ⟨K, hK⟩ := exists_nat_gt B
  set S := ∑ k ∈ Finset.range K, (M k + 1)
  filter_upwards [Filter.eventually_ge_atTop (max 1 S)] with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have htS : S ≤ t := le_trans (le_max_right _ _) ht
  have hlow : ∑ k ∈ Finset.range K, ψ (t - M k) ≤ ∑' k, ψ (t - M k) :=
    Summable.sum_le_tsum _ (fun k _ => ψ_nonneg _) (summable_terms hM t)
  have hlow2 : ∑ k ∈ Finset.range K, (t - M k - 1) ≤ ∑ k ∈ Finset.range K, ψ (t - M k) :=
    Finset.sum_le_sum fun k _ => ψ_ge _
  have hsum : ∑ k ∈ Finset.range K, (t - M k - 1) = K * t - S := by
    simp only [S, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  have hΦ : (K : ℝ) * t ≤ Φ M t := by
    unfold Φ; nlinarith
  rw [le_div_iff₀ (by linarith)]
  nlinarith

end



open MeasureTheory

section integ
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {g : ι → Ω → ℝ}

noncomputable def T (g : ι → Ω → ℝ) (μ : Measure Ω) (i : ι) (R : ℝ) : ENNReal :=
  ∫⁻ x, {x | R ≤ |g i x|}.indicator (fun x => ENNReal.ofReal |g i x|) x ∂μ

lemma T_anti (i : ι) {R R' : ℝ} (h : R ≤ R') : T g μ i R' ≤ T g μ i R := by
  apply lintegral_mono
  intro x
  apply Set.indicator_le_indicator_of_subset
  · intro y hy; exact le_trans h hy
  · intro _; exact zero_le

lemma T_le_spec (i : ι) (C : NNReal) {R : ℝ} (hR : (C : ℝ) ≤ R) :
    T g μ i R ≤ eLpNorm ({x | C ≤ ‖g i x‖₊}.indicator (g i)) 1 μ := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases h : R ≤ |g i x|
  · have h' : C ≤ ‖g i x‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]; linarith
    rw [Set.indicator_of_mem (show x ∈ {x | R ≤ |g i x|} from h),
      Set.indicator_of_mem (show x ∈ {x | C ≤ ‖g i x‖₊} from h'), Real.enorm_eq_ofReal_abs]
  · rw [Set.indicator_of_notMem (show x ∉ {x | R ≤ |g i x|} from h)]
    exact zero_le

lemma T_zero (i : ι) : T g μ i 0 = eLpNorm (g i) 1 μ := by
  rw [eLpNorm_one_eq_lintegral_enorm, T]
  congr 1; funext x
  rw [Set.indicator_of_mem (show x ∈ {x | (0:ℝ) ≤ |g i x|} from abs_nonneg (g i x)),
    Real.enorm_eq_ofReal_abs]

variable {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k)
include hM

lemma pointwise {R a : ℝ} (hR : R ≤ a) (ha : 0 ≤ a) :
    ENNReal.ofReal (Φ M a) ≤ ENNReal.ofReal a +
      ∑' k, {b : ℝ | max R (M k) ≤ b}.indicator (fun b => ENNReal.ofReal b) a := by
  rw [Φ, ENNReal.ofReal_add ha (tsum_nonneg fun k => ψ_nonneg _),
    ENNReal.ofReal_tsum_of_nonneg (fun k => ψ_nonneg _) (summable_terms hM a)]
  gcongr with k
  by_cases h : M k ≤ a
  · rw [Set.indicator_of_mem (show a ∈ {b : ℝ | max R (M k) ≤ b} from max_le hR h)]
    apply ENNReal.ofReal_le_ofReal
    have hMk : 0 ≤ M k := le_trans (Nat.cast_nonneg k) (hM k)
    have := ψ_le (show 0 ≤ a - M k by linarith)
    linarith
  · rw [ψ_eq_zero (by linarith), ENNReal.ofReal_zero]
    exact zero_le

lemma integral_bound (hmeas : ∀ i, StronglyMeasurable (g i)) (i : ι) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ x, {x | R ≤ |g i x|}.indicator (fun x => ENNReal.ofReal (Φ M |g i x|)) x ∂μ ≤
      T g μ i R + ∑' k, T g μ i (max R (M k)) := by
  have hm : Measurable fun x => |g i x| := continuous_abs.measurable.comp (hmeas i).measurable
  calc ∫⁻ x, {x | R ≤ |g i x|}.indicator (fun x => ENNReal.ofReal (Φ M |g i x|)) x ∂μ
      ≤ ∫⁻ x, ({x | R ≤ |g i x|}.indicator (fun x => ENNReal.ofReal |g i x|) x +
          ∑' k, {x | max R (M k) ≤ |g i x|}.indicator (fun x => ENNReal.ofReal |g i x|) x) ∂μ := by
        apply lintegral_mono
        intro x
        dsimp only
        by_cases h : R ≤ |g i x|
        · rw [Set.indicator_of_mem (show x ∈ {x | R ≤ |g i x|} from h),
            Set.indicator_of_mem (show x ∈ {x | R ≤ |g i x|} from h)]
          refine le_trans (pointwise hM h (abs_nonneg _)) (le_of_eq ?_)
          congr 1
        · rw [Set.indicator_of_notMem (show x ∉ {x | R ≤ |g i x|} from h)]
          exact zero_le
    _ = T g μ i R + ∑' k, T g μ i (max R (M k)) := by
        rw [lintegral_add_left, lintegral_tsum]
        · rfl
        · intro k
          exact ((ENNReal.measurable_ofReal.comp hm).indicator
            (measurableSet_le measurable_const hm)).aemeasurable
        · exact (ENNReal.measurable_ofReal.comp hm).indicator (measurableSet_le measurable_const hm)

end integ


open MeasureTheory Filter

theorem core {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) (g : ι → Ω → ℝ)
    (hmeas : ∀ i, StronglyMeasurable (g i)) (hg : UniformIntegrable g 1 μ) :
    ∃ Φ : ℝ → ℝ,
        (∀ t, 0 ≤ t → 0 ≤ Φ t) ∧
        StrictMonoOn Φ (Set.Ici 0) ∧
        ConvexOn ℝ (Set.Ici 0) Φ ∧
        ContDiff ℝ 1 Φ ∧
        Filter.Tendsto (fun t => Φ t / t) Filter.atTop Filter.atTop ∧
        MeasureTheory.UniformIntegrable (fun i ω => Φ |g i ω|) 1 μ := by
  have hspec : ∀ k : ℕ, ∃ C : NNReal, ∀ i, eLpNorm ({x | C ≤ ‖g i x‖₊}.indicator (g i)) 1 μ ≤
      ENNReal.ofReal ((1/4 : ℝ) ^ k) := fun k =>
    hg.spec one_ne_zero ENNReal.one_ne_top (by positivity)
  choose C hC using hspec
  set M : ℕ → ℝ := fun k => max (C k : ℝ) k with hMdef
  have hM : ∀ k : ℕ, (k : ℝ) ≤ M k := fun k => le_max_right _ _
  have hM0 : ∀ k, 0 ≤ M k := fun k => le_trans (Nat.cast_nonneg k) (hM k)
  have hTk : ∀ i k, T g μ i (M k) ≤ ENNReal.ofReal ((1/4 : ℝ) ^ k) := fun i k =>
    (T_le_spec i (C k) (le_max_left _ _)).trans (hC k i)
  have hTKk : ∀ i K k, T g μ i (max (M K) (M k)) ≤ ENNReal.ofReal ((1/2 : ℝ) ^ K * (1/2) ^ k) := by
    intro i K k
    rcases le_total K k with h | h
    · refine (T_anti i (le_max_right _ _)).trans ((hTk i k).trans (ENNReal.ofReal_le_ofReal ?_))
      have e : (1/4 : ℝ) ^ k = (1/2) ^ k * (1/2) ^ k := by rw [← mul_pow]; norm_num
      rw [e]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
        (by positivity)
    · refine (T_anti i (le_max_left _ _)).trans ((hTk i K).trans (ENNReal.ofReal_le_ofReal ?_))
      have e : (1/4 : ℝ) ^ K = (1/2) ^ K * (1/2) ^ K := by rw [← mul_pow]; norm_num
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
        (by positivity)
  have hgeo : ∀ K : ℕ, ∑' k, ENNReal.ofReal ((1/2 : ℝ) ^ K * (1/2) ^ k) =
      ENNReal.ofReal ((1/2 : ℝ) ^ K * 2) := by
    intro K
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _), tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hmeasΦ : ∀ i, StronglyMeasurable (fun ω => Φ M |g i ω|) := fun i =>
    (Φ_contDiff hM).continuous.comp_stronglyMeasurable
      (continuous_abs.comp_stronglyMeasurable (hmeas i))
  have hnormΦ : ∀ i ω, ‖Φ M |g i ω|‖ₑ = ENNReal.ofReal (Φ M |g i ω|) := fun i ω =>
    Real.enorm_eq_ofReal (Φ_nonneg hM (abs_nonneg _))
  refine ⟨Φ M, fun t ht => Φ_nonneg hM ht, (Φ_strictMono hM).strictMonoOn _, Φ_convex hM,
    Φ_contDiff hM, Φ_superlinear hM, fun i => (hmeasΦ i).aestronglyMeasurable, ?_, ?_⟩
  · apply unifIntegrable_of le_rfl ENNReal.one_ne_top (fun i => (hmeasΦ i).aestronglyMeasurable)
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 3 by positivity)
      (show (1/2 : ℝ) < 1 by norm_num)
    refine ⟨(Φ M (M K)).toNNReal, fun i => ?_⟩
    rw [eLpNorm_one_eq_lintegral_enorm]
    calc ∫⁻ x, ‖{x | (Φ M (M K)).toNNReal ≤ ‖Φ M |g i x|‖₊}.indicator
          (fun ω => Φ M |g i ω|) x‖ₑ ∂μ
        ≤ ∫⁻ x, {x | M K ≤ |g i x|}.indicator (fun x => ENNReal.ofReal (Φ M |g i x|)) x ∂μ := by
          apply lintegral_mono
          intro x
          dsimp only
          rw [enorm_indicator_eq_indicator_enorm]
          by_cases h : M K ≤ |g i x|
          · rw [Set.indicator_of_mem (show x ∈ {x | M K ≤ |g i x|} from h), ← hnormΦ]
            exact Set.indicator_le_self _ _ x
          · have hx : x ∉ {x | (Φ M (M K)).toNNReal ≤ ‖Φ M |g i x|‖₊} := by
              intro hx
              simp only [Set.mem_setOf_eq] at hx
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Φ_nonneg hM (hM0 K)), coe_nnnorm,
                Real.norm_of_nonneg (Φ_nonneg hM (abs_nonneg _))] at hx
              exact h ((Φ_strictMono hM).le_iff_le.mp hx)
            rw [Set.indicator_of_notMem hx]
            exact zero_le
      _ ≤ T g μ i (M K) + ∑' k, T g μ i (max (M K) (M k)) := integral_bound hM hmeas i (hM0 K)
      _ ≤ ENNReal.ofReal ((1/4 : ℝ) ^ K) + ∑' k, ENNReal.ofReal ((1/2 : ℝ) ^ K * (1/2) ^ k) := by
          gcongr with k
          · exact hTk i K
          · exact hTKk i K k
      _ = ENNReal.ofReal ((1/4 : ℝ) ^ K + (1/2) ^ K * 2) := by
          rw [hgeo, ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ε := by
          apply ENNReal.ofReal_le_ofReal
          have : (1/4 : ℝ) ^ K ≤ (1/2) ^ K := pow_le_pow_left₀ (by norm_num) (by norm_num) K
          linarith
  · obtain ⟨C0, hC0⟩ := hg.2.2
    refine ⟨C0 + 2, fun i => ?_⟩
    rw [eLpNorm_one_eq_lintegral_enorm]
    calc ∫⁻ x, ‖Φ M |g i x|‖ₑ ∂μ
        = ∫⁻ x, {x | (0 : ℝ) ≤ |g i x|}.indicator
            (fun x => ENNReal.ofReal (Φ M |g i x|)) x ∂μ := by
          congr 1; funext x
          rw [Set.indicator_of_mem (show x ∈ {x | (0 : ℝ) ≤ |g i x|} from abs_nonneg (g i x)),
            hnormΦ]
      _ ≤ T g μ i 0 + ∑' k, T g μ i (max 0 (M k)) := integral_bound hM hmeas i le_rfl
      _ ≤ (C0 : ENNReal) + ∑' k, ENNReal.ofReal ((1/2 : ℝ) ^ 0 * (1/2) ^ k) := by
          gcongr with k
          · rw [T_zero]; exact hC0 i
          · rw [max_eq_right (hM0 k)]
            refine (hTk i k).trans (ENNReal.ofReal_le_ofReal ?_)
            rw [pow_zero, one_mul]
            exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ = ((C0 + 2 : NNReal) : ENNReal) := by
          rw [hgeo]; norm_num

end OMA.P307803

theorem OMA.solution : type_of% @OMA.S_mo_307803.main := by
  intro Ω ι _ μ f hf
  have hfg : ∀ i, f i =ᵐ[μ] (hf.1 i).mk (f i) := fun i => (hf.1 i).ae_eq_mk
  obtain ⟨Φ, h1, h2, h3, h4, h5, h6⟩ := OMA.P307803.core μ (fun i => (hf.1 i).mk (f i))
    (fun i => (hf.1 i).stronglyMeasurable_mk) (hf.ae_eq hfg)
  refine ⟨Φ, h1, h2, h3, h4, h5, h6.ae_eq fun i => ?_⟩
  filter_upwards [hfg i] with x hx
  rw [hx]
