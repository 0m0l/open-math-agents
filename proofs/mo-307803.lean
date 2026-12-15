import OMAStatements.S_mo_307803
import Mathlib

namespace OMA307803

open MeasureTheory Filter Topology

noncomputable def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

lemma clamp_nonneg (x : ℝ) : 0 ≤ clamp x := le_max_left _ _

lemma clamp_le_one (x : ℝ) : clamp x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma clamp_mono : Monotone clamp := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

lemma clamp_continuous : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clamp_eq_zero {x : ℝ} (h : x ≤ 0) : clamp x = 0 := by
  unfold clamp
  rw [min_eq_right (h.trans zero_le_one), max_eq_left h]

lemma clamp_eq_one {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by
  unfold clamp
  rw [min_eq_left h, max_eq_right zero_le_one]

noncomputable def thetaN (M : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.range n, clamp (t - M k)

noncomputable def theta (M : ℕ → ℝ) (t : ℝ) : ℝ := thetaN M ⌈t⌉₊ t

noncomputable def Phi (M : ℕ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, theta M s

lemma thetaN_continuous (M : ℕ → ℝ) (n : ℕ) : Continuous (thetaN M n) := by
  unfold thetaN
  refine continuous_const.add (continuous_finsetSum _ fun k _ => ?_)
  exact clamp_continuous.comp (continuous_id.sub continuous_const)

lemma thetaN_mono (M : ℕ → ℝ) (n : ℕ) : Monotone (thetaN M n) := by
  intro s t hst
  unfold thetaN
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => clamp_mono ?_)
  linarith

lemma theta_eq {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) {n : ℕ} {t : ℝ} (ht : t ≤ n) :
    theta M t = thetaN M n t := by
  unfold theta thetaN
  congr 1
  refine Finset.sum_subset (Finset.range_mono (Nat.ceil_le.mpr ht)) ?_
  intro k _ hk
  rw [Finset.mem_range, not_lt, Nat.ceil_le] at hk
  exact clamp_eq_zero (by linarith [hM k])

lemma theta_continuous {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) : Continuous (theta M) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hlt : t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil t]
  have hev : thetaN M (⌈t⌉₊ + 1) =ᶠ[𝓝 t] theta M := by
    filter_upwards [Iio_mem_nhds hlt] with s hs
    exact (theta_eq hM (le_of_lt hs)).symm
  exact (thetaN_continuous M _).continuousAt.congr hev

lemma theta_mono {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) : Monotone (theta M) := by
  intro s t hst
  have ht : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
  rw [theta_eq hM ht, theta_eq hM (hst.trans ht)]
  exact thetaN_mono M _ hst

lemma one_le_theta (M : ℕ → ℝ) (t : ℝ) : 1 ≤ theta M t := by
  unfold theta thetaN
  have : 0 ≤ ∑ k ∈ Finset.range ⌈t⌉₊, clamp (t - M k) :=
    Finset.sum_nonneg fun k _ => clamp_nonneg _
  linarith

lemma theta_large {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) (hmono : Monotone M) (n : ℕ) :
    (n : ℝ) ≤ theta M (M n + 1) := by
  have h1 : M n + 1 ≤ ((⌈M n + 1⌉₊ + n : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (M n + 1), (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [theta_eq hM h1]
  unfold thetaN
  have h2 : ∑ k ∈ Finset.range n, clamp (M n + 1 - M k)
      ≤ ∑ k ∈ Finset.range (⌈M n + 1⌉₊ + n), clamp (M n + 1 - M k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left _ _))
      fun k _ _ => clamp_nonneg _
  have h3 : ∑ k ∈ Finset.range n, clamp (M n + 1 - M k) = n := by
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
    · simp
    · intro k hk
      rw [Finset.mem_range] at hk
      exact clamp_eq_one (by linarith [hmono hk.le])
  linarith

lemma Phi_hasDerivAt {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) (t : ℝ) :
    HasDerivAt (Phi M) (theta M t) t :=
  ((theta_continuous hM).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma Phi_deriv {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) : deriv (Phi M) = theta M :=
  funext fun t => (Phi_hasDerivAt hM t).deriv

lemma Phi_differentiable {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) :
    Differentiable ℝ (Phi M) := fun t => (Phi_hasDerivAt hM t).differentiableAt

lemma Phi_contDiff {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) : ContDiff ℝ 1 (Phi M) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨Phi_differentiable hM, ?_⟩
  rw [Phi_deriv hM]
  exact theta_continuous hM

lemma Phi_strictMono {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) : StrictMono (Phi M) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [Phi_deriv hM]
  linarith [one_le_theta M t]

lemma Phi_convex {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) :
    ConvexOn ℝ (Set.Ici 0) (Phi M) := by
  have h : ConvexOn ℝ Set.univ (Phi M) := by
    apply Monotone.convexOn_univ_of_deriv (Phi_differentiable hM)
    rw [Phi_deriv hM]
    exact theta_mono hM
  exact h.subset (Set.subset_univ _) (convex_Ici 0)

lemma Phi_zero (M : ℕ → ℝ) : Phi M 0 = 0 := by
  unfold Phi
  exact intervalIntegral.integral_same

lemma Phi_nonneg {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Phi M t := by
  have := (Phi_strictMono hM).monotone ht
  rwa [Phi_zero] at this

lemma Phi_le {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) {t : ℝ} (ht : 0 ≤ t) :
    Phi M t ≤ t * theta M t := by
  have h1 : ∫ s in (0:ℝ)..t, theta M s ≤ ∫ _s in (0:ℝ)..t, theta M t := by
    apply intervalIntegral.integral_mono_on ht
      ((theta_continuous hM).intervalIntegrable _ _) intervalIntegrable_const
    intro x hx
    exact theta_mono hM hx.2
  rw [intervalIntegral.integral_const] at h1
  simpa [Phi] using h1

lemma Phi_ge {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    (t - a) * theta M a ≤ Phi M t := by
  have h1 : ∫ _s in a..t, theta M a ≤ ∫ s in a..t, theta M s := by
    apply intervalIntegral.integral_mono_on hat intervalIntegrable_const
      ((theta_continuous hM).intervalIntegrable _ _)
    intro x hx
    exact theta_mono hM hx.1
  rw [intervalIntegral.integral_const] at h1
  have h2 : Phi M a + ∫ s in a..t, theta M s = Phi M t :=
    intervalIntegral.integral_add_adjacent_intervals
      ((theta_continuous hM).intervalIntegrable _ _) ((theta_continuous hM).intervalIntegrable _ _)
  have h3 := Phi_nonneg hM ha
  simp only [smul_eq_mul] at h1
  linarith

lemma Phi_superlinear {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) (hmono : Monotone M) :
    Tendsto (fun t => Phi M t / t) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  set n : ℕ := ⌈2 * b⌉₊ with hn
  have hb : 2 * b ≤ theta M (M n + 1) := (Nat.le_ceil _).trans (theta_large hM hmono n)
  have ha : 0 ≤ M n + 1 := by linarith [hM n, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  filter_upwards [eventually_ge_atTop (2 * (M n + 1) + 1)] with t ht
  have htpos : 0 < t := by linarith
  rw [le_div_iff₀ htpos]
  have h1 := Phi_ge hM ha (by linarith : M n + 1 ≤ t)
  have h2 : 0 ≤ theta M (M n + 1) := by linarith [one_le_theta M (M n + 1)]
  nlinarith

lemma clamp_le_ite (t m : ℝ) : clamp (t - m) ≤ if m ≤ t then 1 else 0 := by
  split_ifs with h
  · exact clamp_le_one _
  · exact (clamp_eq_zero (by linarith)).le

lemma Phi_bound_real {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) (K n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (htn : t ≤ ((K + n : ℕ) : ℝ)) :
    Phi M t ≤ (K + 1) * t + ∑ k ∈ Finset.range n, (if M (K + k) ≤ t then t else 0) := by
  have h1 := Phi_le hM ht
  rw [theta_eq hM htn] at h1
  unfold thetaN at h1
  rw [Finset.sum_range_add] at h1
  have h2 : ∑ k ∈ Finset.range K, clamp (t - M k) ≤ K := by
    calc ∑ k ∈ Finset.range K, clamp (t - M k) ≤ ∑ _k ∈ Finset.range K, (1:ℝ) :=
          Finset.sum_le_sum fun k _ => clamp_le_one _
      _ = K := by simp
  have h3 : t * ∑ k ∈ Finset.range n, clamp (t - M (K + k))
      ≤ ∑ k ∈ Finset.range n, (if M (K + k) ≤ t then t else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := clamp_le_ite t (M (K + k))
    split_ifs with h
    · rw [if_pos h] at this
      nlinarith
    · rw [if_neg h] at this
      nlinarith [clamp_nonneg (t - M (K + k))]
  nlinarith


open scoped NNReal ENNReal

lemma Phi_bound_enorm {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) (K : ℕ) (x : ℝ) :
    ‖Phi M |x|‖ₑ ≤ ((K : ℝ≥0∞) + 1) * ‖x‖ₑ
      + ∑' k : ℕ, (if M (K + k) ≤ |x| then ‖x‖ₑ else 0) := by
  have hx : 0 ≤ |x| := abs_nonneg x
  have h1 := Phi_bound_real hM K ⌈|x|⌉₊ hx
    (by push_cast; linarith [Nat.le_ceil |x|, (Nat.cast_nonneg K : (0:ℝ) ≤ K)])
  rw [Real.enorm_eq_ofReal (Phi_nonneg hM hx)]
  calc ENNReal.ofReal (Phi M |x|)
      ≤ ENNReal.ofReal ((K + 1) * |x|
          + ∑ k ∈ Finset.range ⌈|x|⌉₊, (if M (K + k) ≤ |x| then |x| else 0)) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ((K : ℝ≥0∞) + 1) * ‖x‖ₑ
          + ∑ k ∈ Finset.range ⌈|x|⌉₊, (if M (K + k) ≤ |x| then ‖x‖ₑ else 0) := by
        rw [ENNReal.ofReal_add (by positivity)
            (Finset.sum_nonneg fun k _ => by split_ifs <;> positivity),
          ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun k _ => by split_ifs <;> positivity),
          Real.enorm_eq_ofReal_abs]
        congr 1
        · congr 1
          rw [ENNReal.ofReal_add (by positivity) zero_le_one]
          simp
        · refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
    _ ≤ _ := by
        gcongr
        exact ENNReal.sum_le_tsum _

lemma integral_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {M : ℕ → ℝ}
    (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ)
    (htail : ∀ k, ∫⁻ ω, (if M k ≤ |g ω| then ‖g ω‖ₑ else 0) ∂μ ≤ (2⁻¹ : ℝ≥0∞) ^ k)
    (s : Set Ω) (K : ℕ) :
    ∫⁻ ω, s.indicator (fun ω => ‖Phi M |g ω|‖ₑ) ω ∂μ
      ≤ ((K : ℝ≥0∞) + 1) * ∫⁻ ω, s.indicator (fun ω => ‖g ω‖ₑ) ω ∂μ
        + 2 * (2⁻¹ : ℝ≥0∞) ^ K := by
  have hmeas : ∀ k, AEMeasurable (fun ω => if M (K + k) ≤ |g ω| then ‖g ω‖ₑ else 0) μ := by
    intro k
    have : Measurable (fun x : ℝ => if M (K + k) ≤ |x| then ‖x‖ₑ else 0) :=
      Measurable.ite (measurableSet_le measurable_const measurable_norm) measurable_enorm
        measurable_const
    exact this.comp_aemeasurable hg.aemeasurable
  calc ∫⁻ ω, s.indicator (fun ω => ‖Phi M |g ω|‖ₑ) ω ∂μ
      ≤ ∫⁻ ω, (((K : ℝ≥0∞) + 1) * s.indicator (fun ω => ‖g ω‖ₑ) ω
          + ∑' k : ℕ, (if M (K + k) ≤ |g ω| then ‖g ω‖ₑ else 0)) ∂μ := by
        apply lintegral_mono
        intro ω
        by_cases hω : ω ∈ s
        · simp only [Set.indicator_of_mem hω]
          exact Phi_bound_enorm hM K (g ω)
        · simp only [Set.indicator_of_notMem hω]
          exact zero_le
    _ = ((K : ℝ≥0∞) + 1) * ∫⁻ ω, s.indicator (fun ω => ‖g ω‖ₑ) ω ∂μ
          + ∑' k : ℕ, ∫⁻ ω, (if M (K + k) ≤ |g ω| then ‖g ω‖ₑ else 0) ∂μ := by
        rw [lintegral_add_right' _ (AEMeasurable.tsum hmeas),
          lintegral_const_mul' _ _ (by finiteness), lintegral_tsum hmeas]
    _ ≤ ((K : ℝ≥0∞) + 1) * ∫⁻ ω, s.indicator (fun ω => ‖g ω‖ₑ) ω ∂μ
          + ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (K + k) := by
        gcongr with k
        exact htail (K + k)
    _ = _ := by
        congr 1
        simp_rw [pow_add]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          mul_comm]

end OMA307803

open OMA307803 MeasureTheory

open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_307803.main := by
  intro Ω ι _ μ f hf
  have htail0 : ∀ k : ℕ, ∃ C : ℝ≥0, ∀ i,
      eLpNorm ({x | C ≤ ‖f i x‖₊}.indicator (f i)) 1 μ ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) :=
    fun k => hf.spec one_ne_zero ENNReal.one_ne_top (by positivity)
  choose C hC using htail0
  set M : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (k + 1), ((C j : ℝ) + j) with hMdef
  have hMle : ∀ k : ℕ, (C k : ℝ) + k ≤ M k := fun k =>
    Finset.single_le_sum (f := fun j : ℕ => (C j : ℝ) + j) (fun j _ => by positivity)
      (Finset.self_mem_range_succ k)
  have hM : ∀ k : ℕ, (k : ℝ) ≤ M k := fun k => by
    linarith [hMle k, (C k).coe_nonneg]
  have hMC : ∀ k : ℕ, (C k : ℝ) ≤ M k := fun k => by
    linarith [hMle k, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hmono : Monotone M := by
    apply monotone_nat_of_le_succ
    intro k
    simp only [hMdef]
    rw [Finset.sum_range_succ _ (k + 1)]
    have : (0:ℝ) ≤ (C (k + 1) : ℝ) + ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  have htail : ∀ i k, ∫⁻ ω, (if M k ≤ |f i ω| then ‖f i ω‖ₑ else 0) ∂μ ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro i k
    have h := hC k i
    rw [eLpNorm_one_eq_lintegral_enorm] at h
    have h2 : ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) = (2⁻¹ : ℝ≥0∞) ^ k := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    rw [h2] at h
    refine le_trans (lintegral_mono fun ω => ?_) h
    split_ifs with hω
    · have hmem : ω ∈ {x | C k ≤ ‖f i x‖₊} := by
        show C k ≤ ‖f i ω‖₊
        rw [← NNReal.coe_le_coe]
        simpa using (hMC k).trans hω
      rw [Set.indicator_of_mem hmem]
    · exact zero_le
  refine ⟨Phi M, fun t ht => Phi_nonneg hM ht, (Phi_strictMono hM).strictMonoOn _,
    Phi_convex hM, Phi_contDiff hM, Phi_superlinear hM hmono, ?_, ?_, ?_⟩
  · intro i
    exact (Phi_contDiff hM).continuous.comp_aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable (hf.1 i))
  · intro ε hε
    obtain ⟨K, hK⟩ := ENNReal.exists_inv_two_pow_lt (a := ENNReal.ofReal (ε / 4))
      (by simpa using hε)
    obtain ⟨δ, hδ, hδ'⟩ := hf.2.1 (ε := ε / (2 * (K + 1))) (by positivity)
    refine ⟨δ, hδ, fun i s hs hμs => ?_⟩
    have h1 := hδ' i s hs hμs
    rw [eLpNorm_one_eq_lintegral_enorm] at h1 ⊢
    simp_rw [enorm_indicator_eq_indicator_enorm] at h1 ⊢
    refine (integral_bound hM (hf.1 i) (htail i) s K).trans ?_
    calc ((K : ℝ≥0∞) + 1) * ∫⁻ ω, s.indicator (fun ω => ‖f i ω‖ₑ) ω ∂μ + 2 * (2⁻¹ : ℝ≥0∞) ^ K
        ≤ ((K : ℝ≥0∞) + 1) * ENNReal.ofReal (ε / (2 * (K + 1)))
          + 2 * ENNReal.ofReal (ε / 4) := by
          gcongr
      _ = ENNReal.ofReal ε := by
          have e1 : ((K : ℝ≥0∞) + 1) = ENNReal.ofReal ((K : ℝ) + 1) := by
            rw [ENNReal.ofReal_add (by positivity) zero_le_one]
            simp
          have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
          rw [e1, e2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp
          ring
  · obtain ⟨C0, hC0⟩ := hf.2.2
    refine ⟨C0 + 2, fun i => ?_⟩
    have h1 := hC0 i
    rw [eLpNorm_one_eq_lintegral_enorm] at h1 ⊢
    have h2 := integral_bound hM (hf.1 i) (htail i) Set.univ 0
    simp only [Set.indicator_univ, Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one] at h2
    calc ∫⁻ ω, ‖Phi M |f i ω|‖ₑ ∂μ ≤ ∫⁻ ω, ‖f i ω‖ₑ ∂μ + 2 := h2
      _ ≤ (C0 : ℝ≥0∞) + 2 := by gcongr
      _ = ((C0 + 2 : ℝ≥0) : ℝ≥0∞) := by
          push_cast
          rfl
