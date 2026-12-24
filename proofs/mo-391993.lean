import OMAStatements.S_mo_391993

/-!
# Proof of `OMA.S_mo_391993.main`: convergence in capacity implies γ-convergence

We prove by an elementary variational method (requiring no Rellich–Kondrachov or weak
compactness) that if `A, A_n ⊆ B(x₀, R) ⊆ ℝ^N` (`N ≥ 1`, `R > 0`) are quasi-open sets
with `cap(A △ A_n) → 0`, and `u_A ∈ H₀¹(A)`, `u_n ∈ H₀¹(A_n)` solve `-Δu = 1`, then
`u_n → u_A` strongly in `L²(B(x₀, R))`.

Main steps:
1. Coordinate splitting in `ℝ^N` (`N = m + 1`) gives integration by parts on `C_c^∞(ℝ^N)`
   and the elementary 1D-FTC Poincaré inequality on any ball `B(x₀, R)`.
2. Smooth composition (`τ_η(t) = t · smoothTransition(t / η)`) yields Stampacchia
   truncation (`max 0 u`, `min 1 (max 0 u)`), uniqueness of weak gradients in `H₀¹(ℝ^N)`
   (hence `∇u = 0` a.e. where `u = 0`), and the product rule for bounded `H₀¹(ℝ^N)`
   functions.
3. Basic `H¹`-capacity properties (`volume ≤ cap`, finite subadditivity, the 6-line
   open-set uniqueness lemma `cap {x ∈ U | f x ≠ 1} = 0` for quasi-continuous `f` equal
   to `1` a.e. on open `U`, and construction of quasi-continuous representatives via
   fast-converging `C_c^∞` approximations and `L²`-completeness).
4. Barrier comparison with `u_B(x) = max 0 ((R² - ‖x - x₀‖²) / (2 N))` gives uniform
   bounds `0 ≤ u_A, u_n ≤ R² / (2 N)` a.e. and uniform `H¹` bounds.
5. Capacity cutoffs `0 ≤ w_n ≤ 1` with `w_n = 1` q.e. on `A △ A_n` and `‖w_n‖_{H¹} → 0`
   produce competitors `ψ_n = (1 - w_n) u_A ∈ H₀¹(A_n)` and `φ_n = (1 - w_n) u_n ∈ H₀¹(A)`.
   Symmetrized energy comparison gives `∫ |∇(φ_n - u_A)|² → 0`, and Poincaré on `B`
   concludes `∫_B (u_n - u_A)² → 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OMA.P_mo_391993

open OMA.S_mo_391993

abbrev EN (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Elementary `L²` Helpers, Coordinate Splitting, IBP, and Ball Poincaré -/

private lemma cauchy_schwarz_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ}
    (ha : Integrable (fun x => (a x) ^ 2) μ)
    (hb : Integrable (fun x => (b x) ^ 2) μ)
    (hab : Integrable (fun x => a x * b x) μ) :
    |∫ x, a x * b x ∂μ| ≤ Real.sqrt (∫ x, (a x) ^ 2 ∂μ) * Real.sqrt (∫ x, (b x) ^ 2 ∂μ) := by
  set A := ∫ x, (a x) ^ 2 ∂μ
  set B := ∫ x, (b x) ^ 2 ∂μ
  set C := ∫ x, a x * b x ∂μ
  have hA : 0 ≤ A := integral_nonneg (fun x => sq_nonneg (a x))
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have hnonneg : 0 ≤ ∫ x, (t * a x - b x) ^ 2 ∂μ :=
      integral_nonneg (fun x => sq_nonneg _)
    have hexp : (fun x => (t * a x - b x) ^ 2) =
        fun x => (t ^ 2 * (a x) ^ 2 - (2 * t) * (a x * b x)) + (b x) ^ 2 := by
      ext x; ring
    have hsub_int : Integrable (fun x => t ^ 2 * (a x) ^ 2 - (2 * t) * (a x * b x)) μ :=
      (ha.const_mul (t ^ 2)).sub (hab.const_mul (2 * t))
    rw [hexp, integral_add hsub_int hb,
      integral_sub (ha.const_mul (t ^ 2)) (hab.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnonneg
    linarith
  have hC2 : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · by_contra hgt
      push Not at hgt
      rw [hA0, zero_mul] at hgt
      have hCne : C ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hgt; exact lt_irrefl 0 hgt
      have h := hquad ((B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_sub] at h
      have hcalc : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h := hquad (C / A)
      have hcalc : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp; ring
      rw [hcalc] at h
      have hmul : 0 ≤ (B - C ^ 2 / A) * A := mul_nonneg h hA
      have hmul2 : (B - C ^ 2 / A) * A = A * B - C ^ 2 := by field_simp
      linarith
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hC2

private lemma integrable_mul_of_integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ}
    (ha_m : AEStronglyMeasurable a μ) (hb_m : AEStronglyMeasurable b μ)
    (ha : Integrable (fun x => (a x) ^ 2) μ) (hb : Integrable (fun x => (b x) ^ 2) μ) :
    Integrable (fun x => a x * b x) μ := by
  have hdom : Integrable (fun x => ((a x) ^ 2 + (b x) ^ 2) / 2) μ := (ha.add hb).div_const 2
  refine Integrable.mono' hdom (ha_m.mul hb_m) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  have h1 : 0 ≤ (|a x| - |b x|) ^ 2 := sq_nonneg _
  have h2 : |a x * b x| = |a x| * |b x| := abs_mul _ _
  have h3 : |a x| ^ 2 = (a x) ^ 2 := sq_abs _
  have h4 : |b x| ^ 2 = (b x) ^ 2 := sq_abs _
  nlinarith

private lemma memLp_two_mul_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun x => a x * b x) μ :=
  integrable_mul_of_integrable_sq ha.aestronglyMeasurable hb.aestronglyMeasurable
    ha.integrable_sq hb.integrable_sq

private lemma memLp_fun_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun x => f x - g x) 2 μ := hf.sub hg

private lemma integrable_sq_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => (f x - g x) ^ 2) μ := (hf.sub hg).integrable_sq

private lemma aestronglyMeasurable_sq_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    AEStronglyMeasurable (fun x => (f x - g x) ^ 2) μ :=
  (integrable_sq_sub hf hg).aestronglyMeasurable

private lemma integrable_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

private lemma integrable_fun_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (c : ℝ) (hf : Integrable f μ) :
    Integrable (fun x => c * f x) μ := hf.const_mul c

private lemma contDiff_deriv_infty {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv g) :=
  (contDiff_infty_iff_deriv.mp hg).2

private lemma l2_tail_small {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g 2 μ) :
    ∀ ε > 0, ∃ K : ℝ, 0 < K ∧ ∫ x, (if K < |g x| then (g x) ^ 2 else 0) ∂μ < ε := by
  have hlim : Tendsto (fun k : ℕ => ∫ x, (if (k + 1 : ℝ) < |g x| then (g x) ^ 2 else 0) ∂μ)
      atTop (𝓝 0) := by
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _x : α, (0 : ℝ) ∂μ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x => (g x) ^ 2) ?_ hg.integrable_sq ?_ ?_
    · intro k
      have hm : AEStronglyMeasurable (fun x => |g x|) μ := hg.aestronglyMeasurable.norm
      have hset : NullMeasurableSet {x | (k + 1 : ℝ) < |g x|} μ :=
        hm.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
      have heq : (fun x => if (k + 1 : ℝ) < |g x| then (g x) ^ 2 else 0) =
          {x | (k + 1 : ℝ) < |g x|}.indicator (fun x => (g x) ^ 2) := by
        ext x; simp [Set.indicator]
      rw [heq]
      exact (hg.integrable_sq.aestronglyMeasurable).indicator₀ hset
    · intro k
      refine Eventually.of_forall fun x => ?_
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      · rw [norm_zero]; exact sq_nonneg _
    · refine Eventually.of_forall fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (Nat.ceil |g x|)] with k hk
      have hlt : |g x| < (k + 1 : ℝ) := by
        have h1 : |g x| ≤ (Nat.ceil |g x| : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil |g x| : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk
        linarith
      rw [if_neg (not_lt.mpr hlt.le)]
  intro ε hε
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hlim).2 ε hε).exists
  exact ⟨(k + 1 : ℝ), by positivity, hk⟩

private lemma l2_mul_bounded_tendsto_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : ℕ → α → ℝ} {g : α → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hw_m : ∀ n, AEStronglyMeasurable (w n) μ)
    (hw_bd : ∀ n, ∀ᵐ x ∂μ, |w n x| ≤ C)
    (hw_int : ∀ n, Integrable (fun x => (w n x) ^ 2) μ)
    (hw_lim : Tendsto (fun n => ∫ x, (w n x) ^ 2 ∂μ) atTop (𝓝 0))
    (hg : MemLp g 2 μ) :
    Tendsto (fun n => ∫ x, (w n x * g x) ^ 2 ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK, htail⟩ := l2_tail_small hg (ε / (2 * (C ^ 2 + 1))) (by positivity)
  have hK2_pos : 0 < K ^ 2 := sq_pos_of_pos hK
  have hev : ∀ᶠ n in atTop, ∫ x, (w n x) ^ 2 ∂μ < ε / (2 * K ^ 2) :=
    (tendsto_order.mp hw_lim).2 (ε / (2 * K ^ 2)) (by positivity)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨N0, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  have htail_int : Integrable (fun x => if K < |g x| then (g x) ^ 2 else 0) μ := by
    have hm : AEStronglyMeasurable (fun x => |g x|) μ := hg.aestronglyMeasurable.norm
    have hset : NullMeasurableSet {x | K < |g x|} μ :=
      hm.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
    have heq : (fun x => if K < |g x| then (g x) ^ 2 else 0) =
        {x | K < |g x|}.indicator (fun x => (g x) ^ 2) := by
      ext x; simp [Set.indicator]
    refine Integrable.mono' hg.integrable_sq
      (by rw [heq]; exact hg.integrable_sq.aestronglyMeasurable.indicator₀ hset)
      (Eventually.of_forall fun x => ?_)
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    · rw [norm_zero]; exact sq_nonneg _
  have hprod_int : Integrable (fun x => (w n x * g x) ^ 2) μ := by
    refine Integrable.mono' (hg.integrable_sq.const_mul (C ^ 2)) (((hw_m n).mul hg.aestronglyMeasurable).pow 2) ?_
    filter_upwards [hw_bd n] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    have hsq : (w n x) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hdom_int : Integrable (fun x => K ^ 2 * (w n x) ^ 2 + C ^ 2 * (if K < |g x| then (g x) ^ 2 else 0)) μ :=
    ((hw_int n).const_mul (K ^ 2)).add (htail_int.const_mul (C ^ 2))
  have hle_ae : (fun x => (w n x * g x) ^ 2) ≤ᵐ[μ]
      fun x => K ^ 2 * (w n x) ^ 2 + C ^ 2 * (if K < |g x| then (g x) ^ 2 else 0) := by
    filter_upwards [hw_bd n] with x hx
    by_cases hgt : K < |g x|
    · rw [if_pos hgt, mul_pow]
      have hsq : (w n x) ^ 2 ≤ C ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      have h1 : (w n x) ^ 2 * (g x) ^ 2 ≤ C ^ 2 * (g x) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      have h2 : 0 ≤ K ^ 2 * (w n x) ^ 2 := by positivity
      linarith
    · rw [if_neg hgt, mul_zero, add_zero, mul_pow]
      push Not at hgt
      have hsq : (g x) ^ 2 ≤ K ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hgt 2
      have h1 : (w n x) ^ 2 * (g x) ^ 2 ≤ (w n x) ^ 2 * K ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      linarith
  have hint_le : ∫ x, (w n x * g x) ^ 2 ∂μ ≤
      K ^ 2 * ∫ x, (w n x) ^ 2 ∂μ + C ^ 2 * ∫ x, (if K < |g x| then (g x) ^ 2 else 0) ∂μ := by
    calc ∫ x, (w n x * g x) ^ 2 ∂μ
        ≤ ∫ x, (K ^ 2 * (w n x) ^ 2 + C ^ 2 * (if K < |g x| then (g x) ^ 2 else 0)) ∂μ :=
          integral_mono_ae hprod_int hdom_int hle_ae
      _ = K ^ 2 * ∫ x, (w n x) ^ 2 ∂μ + C ^ 2 * ∫ x, (if K < |g x| then (g x) ^ 2 else 0) ∂μ := by
          rw [integral_add ((hw_int n).const_mul (K ^ 2)) (htail_int.const_mul (C ^ 2)),
            integral_const_mul, integral_const_mul]
  have h1 : K ^ 2 * ∫ x, (w n x) ^ 2 ∂μ < ε / 2 := by
    have := mul_lt_mul_of_pos_left (hN0 n hn) hK2_pos
    have hcalc : K ^ 2 * (ε / (2 * K ^ 2)) = ε / 2 := by field_simp
    linarith
  have h2 : C ^ 2 * ∫ x, (if K < |g x| then (g x) ^ 2 else 0) ∂μ ≤ ε / 2 := by
    have hnn : 0 ≤ ∫ x, (if K < |g x| then (g x) ^ 2 else 0) ∂μ :=
      integral_nonneg (fun x => by split_ifs <;> positivity)
    have hlt2 : C ^ 2 * ∫ x, (if K < |g x| then (g x) ^ 2 else 0) ∂μ ≤
        (C ^ 2 + 1) * (ε / (2 * (C ^ 2 + 1))) := by
      calc C ^ 2 * ∫ x, (if K < |g x| then (g x) ^ 2 else 0) ∂μ
          ≤ (C ^ 2 + 1) * ∫ x, (if K < |g x| then (g x) ^ 2 else 0) ∂μ :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
        _ ≤ (C ^ 2 + 1) * (ε / (2 * (C ^ 2 + 1))) :=
            mul_le_mul_of_nonneg_left htail.le (by positivity)
    have hcalc : (C ^ 2 + 1) * (ε / (2 * (C ^ 2 + 1))) = ε / 2 := by field_simp
    linarith
  linarith

private lemma memLp_toLp_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx => ?_)
  simp [hx, sq]

private lemma memLp_of_smoothCompact {N : ℕ} {φ : EN N → ℝ} (hφ : IsSmoothCompact φ) :
    MemLp φ 2 volume :=
  hφ.1.continuous.memLp_of_hasCompactSupport hφ.2

private lemma contDiff_partialDeriv {N : ℕ} {φ : EN N → ℝ} {i : Fin N}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i φ) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp h1

private lemma partialDeriv_congr_nhds {N : ℕ} {f g : EN N → ℝ} {x : EN N} {i : Fin N}
    (h : f =ᶠ[𝓝 x] g) : partialDeriv i f x = partialDeriv i g x := by
  unfold partialDeriv; rw [h.fderiv_eq]

private lemma partialDeriv_const {N : ℕ} {c : ℝ} {x : EN N} {i : Fin N} :
    partialDeriv i (fun _ : EN N => c) x = 0 := by
  simp [partialDeriv]

private lemma partialDeriv_zero {N : ℕ} {x : EN N} {i : Fin N} :
    partialDeriv i (0 : EN N → ℝ) x = 0 := partialDeriv_const

private lemma isSmoothCompact_partialDeriv {N : ℕ} {φ : EN N → ℝ} {i : Fin N}
    (hφ : IsSmoothCompact φ) : IsSmoothCompact (partialDeriv i φ) := by
  refine ⟨contDiff_partialDeriv hφ.1, ?_⟩
  have hsub : Function.support (partialDeriv i φ) ⊆ tsupport φ := by
    intro x hx
    by_contra hnot
    have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact hx (by rw [partialDeriv_congr_nhds hev]; exact partialDeriv_zero)
  exact HasCompactSupport.of_support_subset_isCompact hφ.2 hsub

private lemma partialDeriv_mul {N : ℕ} {f g : EN N → ℝ} {x : EN N} {i : Fin N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y * g y) x = partialDeriv i f x * g x + f x * partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_mul hf hg]
  simp [mul_comm, add_comm]

private lemma partialDeriv_add {N : ℕ} {f g : EN N → ℝ} {x : EN N} {i : Fin N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_add hf hg]
  rfl

private lemma partialDeriv_sub {N : ℕ} {f g : EN N → ℝ} {x : EN N} {i : Fin N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_sub hf hg]
  rfl

private lemma partialDeriv_const_mul {N : ℕ} {c : ℝ} {f : EN N → ℝ} {x : EN N} {i : Fin N}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
  unfold partialDeriv
  rw [fderiv_const_mul hf]
  rfl

private lemma partialDeriv_comp_real {N : ℕ} {g : ℝ → ℝ} {f : EN N → ℝ} {x : EN N} {i : Fin N}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => g (f y)) x = deriv g (f x) * partialDeriv i f x := by
  have h1 := hg.hasDerivAt.comp_hasFDerivAt x hf.hasFDerivAt
  unfold partialDeriv
  change (fderiv ℝ (g ∘ f) x) (EuclideanSpace.single i 1) = _
  rw [h1.fderiv]
  simp

/-- Measure-preserving coordinate split `EN (m + 1) ≃ᵐ ℝ × (Fin m → ℝ)` along coordinate `i`. -/
private noncomputable def splitEquiv {m : ℕ} (i : Fin (m + 1)) :
    EN (m + 1) ≃ᵐ ℝ × (Fin m → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i)

private lemma measurePreserving_splitEquiv {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (splitEquiv i) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))

private lemma measurePreserving_splitEquiv_symm {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (splitEquiv i).symm volume volume :=
  (measurePreserving_splitEquiv i).symm

private lemma splitEquiv_symm_apply {m : ℕ} (i : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    (splitEquiv i).symm (t, y) = WithLp.toLp 2 (Fin.insertNth i t y) := rfl

private lemma splitEquiv_symm_coord {m : ℕ} (i : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    ((splitEquiv i).symm (t, y)) i = t := by
  simp [splitEquiv_symm_apply]

private lemma splitEquiv_symm_eq_add_smul {m : ℕ} (i : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    (splitEquiv i).symm (t, y) = (splitEquiv i).symm (0, y) + t • EuclideanSpace.single i 1 := by
  ext j
  simp only [splitEquiv_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hj : j = i
  · subst hj; simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]

private lemma hasDerivAt_splitEquiv_symm {m : ℕ} (i : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    HasDerivAt (fun s : ℝ => (splitEquiv i).symm (s, y)) (EuclideanSpace.single i 1) t := by
  have h : (fun s : ℝ => (splitEquiv i).symm (s, y)) =
      fun s => (splitEquiv i).symm (0, y) + s • EuclideanSpace.single i 1 :=
    funext fun s => splitEquiv_symm_eq_add_smul i s y
  rw [h]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
    ((splitEquiv i).symm (0, y))

private lemma continuous_splitEquiv_symm_fst {m : ℕ} (i : Fin (m + 1)) (y : Fin m → ℝ) :
    Continuous (fun s : ℝ => (splitEquiv i).symm (s, y)) := by
  have h : (fun s : ℝ => (splitEquiv i).symm (s, y)) =
      fun s => (splitEquiv i).symm (0, y) + s • EuclideanSpace.single i 1 :=
    funext fun s => splitEquiv_symm_eq_add_smul i s y
  rw [h]; fun_prop

private lemma abs_coord_le_norm {N : ℕ} (x : EN N) (i : Fin N) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- Integration by parts for smooth compactly supported functions in `ℝ^N`. -/
private lemma ibp_smoothCompact {N : ℕ} {i : Fin N} {φ ψ : EN N → ℝ}
    (hφ : IsSmoothCompact φ) (hψ : IsSmoothCompact ψ) :
    ∫ x, φ x * partialDeriv i ψ x = - ∫ x, partialDeriv i φ x * ψ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  set G : EN (m + 1) → ℝ := fun x => φ x * ψ x
  set H : EN (m + 1) → ℝ := fun x => partialDeriv i φ x * ψ x + φ x * partialDeriv i ψ x
  have hφ_diff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hψ_diff : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hH_cont : Continuous H :=
    ((contDiff_partialDeriv hφ.1).continuous.mul hψ.1.continuous).add
      (hφ.1.continuous.mul (contDiff_partialDeriv hψ.1).continuous)
  have hG_supp : HasCompactSupport G := hφ.2.mul_right
  have hH_supp : HasCompactSupport H :=
    ((isSmoothCompact_partialDeriv hφ).2.mul_right).add (hφ.2.mul_right)
  have hH_int : Integrable H volume := hH_cont.integrable_of_hasCompactSupport hH_supp
  obtain ⟨M, hM⟩ := hH_supp.isBounded.union hG_supp.isBounded |>.subset_ball (0 : EN (m + 1))
  set R : ℝ := max M 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hzero_H : ∀ x : EN (m + 1), R ≤ ‖x‖ → H x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Metric.ball (0 : EN (m + 1)) M := hM (Or.inl (subset_tsupport H hne))
    rw [Metric.mem_ball, dist_zero_right] at hmem
    linarith [le_max_left M 1]
  have hzero_G : ∀ x : EN (m + 1), R ≤ ‖x‖ → G x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Metric.ball (0 : EN (m + 1)) M := hM (Or.inr (subset_tsupport G hne))
    rw [Metric.mem_ball, dist_zero_right] at hmem
    linarith [le_max_left M 1]
  have hH_zero : ∫ x, H x = 0 := by
    rw [← (measurePreserving_splitEquiv_symm i).integral_comp (splitEquiv i).symm.measurableEmbedding H]
    have hcomp_int : Integrable (fun p : ℝ × (Fin m → ℝ) => H ((splitEquiv i).symm p)) volume :=
      ((measurePreserving_splitEquiv_symm i).integrable_comp_emb
        (splitEquiv i).symm.measurableEmbedding).mpr hH_int
    rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    have hsupp_t : ∀ t : ℝ, t ∉ Ioc (-R) R → H ((splitEquiv i).symm (t, y)) = 0 := by
      intro t ht
      apply hzero_H
      have hcoord := abs_coord_le_norm ((splitEquiv i).symm (t, y)) i
      rw [splitEquiv_symm_coord] at hcoord
      have hge : R ≤ |t| := by
        by_contra hlt
        push Not at hlt
        rw [abs_lt] at hlt
        exact ht ⟨hlt.1, hlt.2.le⟩
      linarith
    have heq_int : ∫ t : ℝ, H ((splitEquiv i).symm (t, y)) =
        ∫ t in (-R)..R, H ((splitEquiv i).symm (t, y)) := by
      rw [intervalIntegral.integral_of_le (by linarith), ← setIntegral_univ]
      exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_univ (subset_univ _)
        (Eventually.of_forall fun t ht => hsupp_t t ht.2)
    dsimp only [Pi.zero_apply]
    rw [heq_int]
    have hftc : ∫ t in (-R)..R, H ((splitEquiv i).symm (t, y)) =
        G ((splitEquiv i).symm (R, y)) - G ((splitEquiv i).symm (-R, y)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => G ((splitEquiv i).symm (t, y))) (fun t _ => ?_) ?_
      · have hGd := ((hφ_diff _).mul (hψ_diff _)).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_splitEquiv_symm i t y)
        exact hGd.congr_deriv (partialDeriv_mul (hφ_diff _) (hψ_diff _))
      · exact (hH_cont.comp (continuous_splitEquiv_symm_fst i y)).intervalIntegrable _ _
    rw [hftc]
    have hR1 : R ≤ ‖(splitEquiv i).symm (R, y)‖ := by
      have h := abs_coord_le_norm ((splitEquiv i).symm (R, y)) i
      rw [splitEquiv_symm_coord, abs_of_pos hR_pos] at h; exact h
    have hR2 : R ≤ ‖(splitEquiv i).symm (-R, y)‖ := by
      have h := abs_coord_le_norm ((splitEquiv i).symm (-R, y)) i
      rw [splitEquiv_symm_coord, abs_neg, abs_of_pos hR_pos] at h; exact h
    rw [hzero_G _ hR1, hzero_G _ hR2, sub_self]
  have hint1 : Integrable (fun x => partialDeriv i φ x * ψ x) volume :=
    ((contDiff_partialDeriv hφ.1).continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport
      ((isSmoothCompact_partialDeriv hφ).2.mul_right)
  have hint2 : Integrable (fun x => φ x * partialDeriv i ψ x) volume :=
    (hφ.1.continuous.mul (contDiff_partialDeriv hψ.1).continuous).integrable_of_hasCompactSupport
      (hφ.2.mul_right)
  have hadd : ∫ x, H x = (∫ x, partialDeriv i φ x * ψ x) + (∫ x, φ x * partialDeriv i ψ x) :=
    integral_add hint1 hint2
  linarith

/-- 1D-FTC Poincaré inequality for smooth compactly supported functions vanishing outside `B(x₀, 2R)`. -/
private lemma poincare_smoothCompact_ball {N : ℕ} (hN : 1 ≤ N)
    {x₀ : EN N} {R : ℝ} (hR : 0 < R) {ψ : EN N → ℝ}
    (hψ : IsSmoothCompact ψ) (hsupp : ∀ x : EN N, 2 * R ≤ ‖x - x₀‖ → ψ x = 0) :
    ∫ x, (ψ x) ^ 2 ≤ (4 * R) ^ 2 * ∫ x, (partialDeriv ⟨0, hN⟩ ψ x) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  set i0 : Fin (m + 1) := ⟨0, hN⟩
  have hψ_diff : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hp_cont : Continuous (partialDeriv i0 ψ) := (contDiff_partialDeriv hψ.1).continuous
  have hψ2_int : Integrable (fun x => (ψ x) ^ 2) volume := (memLp_of_smoothCompact hψ).integrable_sq
  have hp2_int : Integrable (fun x => (partialDeriv i0 ψ x) ^ 2) volume :=
    (memLp_of_smoothCompact (isSmoothCompact_partialDeriv hψ)).integrable_sq
  rw [← (measurePreserving_splitEquiv_symm i0).integral_comp (splitEquiv i0).symm.measurableEmbedding
        (fun x => (ψ x) ^ 2),
      ← (measurePreserving_splitEquiv_symm i0).integral_comp (splitEquiv i0).symm.measurableEmbedding
        (fun x => (partialDeriv i0 ψ x) ^ 2)]
  have h1_int : Integrable (fun p : ℝ × (Fin m → ℝ) => (ψ ((splitEquiv i0).symm p)) ^ 2) volume :=
    ((measurePreserving_splitEquiv_symm i0).integrable_comp_emb
      (splitEquiv i0).symm.measurableEmbedding).mpr hψ2_int
  have h2_int : Integrable (fun p : ℝ × (Fin m → ℝ) => (partialDeriv i0 ψ ((splitEquiv i0).symm p)) ^ 2) volume :=
    ((measurePreserving_splitEquiv_symm i0).integrable_comp_emb
      (splitEquiv i0).symm.measurableEmbedding).mpr hp2_int
  rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod]),
    integral_prod_symm _ (by rwa [← Measure.volume_eq_prod]), ← integral_const_mul]
  have h1_prod : Integrable (fun p : ℝ × (Fin m → ℝ) => (ψ ((splitEquiv i0).symm p)) ^ 2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact h1_int
  have h2_prod : Integrable (fun p : ℝ × (Fin m → ℝ) => (partialDeriv i0 ψ ((splitEquiv i0).symm p)) ^ 2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact h2_int
  have hy_int1 : Integrable (fun y : Fin m → ℝ => ∫ t : ℝ, (ψ ((splitEquiv i0).symm (t, y))) ^ 2) volume :=
    h1_prod.integral_prod_right
  have hy_int2 : Integrable (fun y : Fin m → ℝ =>
      (4 * R) ^ 2 * ∫ t : ℝ, (partialDeriv i0 ψ ((splitEquiv i0).symm (t, y))) ^ 2) volume :=
    h2_prod.integral_prod_right.const_mul _
  refine integral_mono hy_int1 hy_int2 (fun y => ?_)
  set a := x₀ i0 - 2 * R
  set b := x₀ i0 + 2 * R
  have hab : a ≤ b := by linarith
  have hzero_out : ∀ t : ℝ, t ∉ Ioc a b → ψ ((splitEquiv i0).symm (t, y)) = 0 := by
    intro t ht
    apply hsupp
    have hcoord := abs_coord_le_norm ((splitEquiv i0).symm (t, y) - x₀) i0
    simp only [PiLp.sub_apply, splitEquiv_symm_coord] at hcoord
    have hge : 2 * R ≤ |t - x₀ i0| := by
      by_contra hlt
      push Not at hlt
      rw [abs_lt] at hlt
      exact ht ⟨by linarith, by linarith⟩
    linarith
  have hzero_a : ψ ((splitEquiv i0).symm (a, y)) = 0 := by
    apply hsupp
    have hcoord := abs_coord_le_norm ((splitEquiv i0).symm (a, y) - x₀) i0
    simp only [PiLp.sub_apply, splitEquiv_symm_coord, a, sub_sub_cancel_left, abs_neg,
      abs_of_pos (by linarith : 0 < 2 * R)] at hcoord
    exact hcoord
  have hslice_int : Integrable (fun s : ℝ => (partialDeriv i0 ψ ((splitEquiv i0).symm (s, y))) ^ 2) volume := by
    have hsupp_s : HasCompactSupport (fun s : ℝ => (partialDeriv i0 ψ ((splitEquiv i0).symm (s, y))) ^ 2) := by
      obtain ⟨M, hM⟩ := (isSmoothCompact_partialDeriv hψ).2.isBounded.subset_ball (0 : EN (m + 1))
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -max M 1) (b := max M 1)) ?_
      intro s hs
      have hne : partialDeriv i0 ψ ((splitEquiv i0).symm (s, y)) ≠ 0 := by
        intro h0; exact hs (by simp [h0])
      have hmem := hM (subset_tsupport _ hne)
      rw [Metric.mem_ball, dist_zero_right] at hmem
      have hc := abs_coord_le_norm ((splitEquiv i0).symm (s, y)) i0
      rw [splitEquiv_symm_coord] at hc
      have hlt : |s| ≤ max M 1 := hc.trans (hmem.le.trans (le_max_left M 1))
      exact abs_le.mp hlt
    exact ((hp_cont.comp (continuous_splitEquiv_symm_fst i0 y)).pow 2).integrable_of_hasCompactSupport hsupp_s
  have hpt : ∀ t ∈ Ioc a b,
      (ψ ((splitEquiv i0).symm (t, y))) ^ 2 ≤
        (4 * R) * ∫ s : ℝ, (partialDeriv i0 ψ ((splitEquiv i0).symm (s, y))) ^ 2 := by
    intro t ht
    have hftc : ψ ((splitEquiv i0).symm (t, y)) =
        ∫ s in a..t, partialDeriv i0 ψ ((splitEquiv i0).symm (s, y)) := by
      have h1 : ∫ s in a..t, partialDeriv i0 ψ ((splitEquiv i0).symm (s, y)) =
          ψ ((splitEquiv i0).symm (t, y)) - ψ ((splitEquiv i0).symm (a, y)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => ψ ((splitEquiv i0).symm (s, y))) (fun s _ => ?_) ?_
        · exact ((hψ_diff _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_splitEquiv_symm i0 s y))
        · exact (hp_cont.comp (continuous_splitEquiv_symm_fst i0 y)).intervalIntegrable _ _
      rw [h1, hzero_a, sub_zero]
    rw [hftc, intervalIntegral.integral_of_le ht.1.le]
    have hcs := cauchy_schwarz_integral (μ := volume.restrict (Ioc a t))
      (a := fun _ => (1 : ℝ)) (b := fun s => partialDeriv i0 ψ ((splitEquiv i0).symm (s, y)))
      (integrableOn_const (by simp))
      (hslice_int.integrableOn)
      (((hp_cont.comp (continuous_splitEquiv_symm_fst i0 y)).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self |>.congr (Eventually.of_forall fun _ => by simp))
    have hcs_sq : (∫ s in Ioc a t, partialDeriv i0 ψ ((splitEquiv i0).symm (s, y))) ^ 2 ≤
        (t - a) * ∫ s in Ioc a t, (partialDeriv i0 ψ ((splitEquiv i0).symm (s, y))) ^ 2 := by
      have h1 : |∫ s in Ioc a t, partialDeriv i0 ψ ((splitEquiv i0).symm (s, y))| ≤
          Real.sqrt (t - a) * Real.sqrt (∫ s in Ioc a t, (partialDeriv i0 ψ ((splitEquiv i0).symm (s, y))) ^ 2) := by
        simpa [one_mul, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1.le),
          max_eq_left (sub_nonneg.mpr ht.1.le)] using hcs
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht.1.le),
        Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at h2
      exact h2
    have hle_tot : ∫ s in Ioc a t, (partialDeriv i0 ψ ((splitEquiv i0).symm (s, y))) ^ 2 ≤
        ∫ s : ℝ, (partialDeriv i0 ψ ((splitEquiv i0).symm (s, y))) ^ 2 := by
      conv_rhs => rw [← setIntegral_univ]
      exact setIntegral_mono_set hslice_int.integrableOn
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (subset_univ _))
    have hta : t - a ≤ 4 * R := by linarith [ht.2]
    calc (∫ s in Ioc a t, partialDeriv i0 ψ ((splitEquiv i0).symm (s, y))) ^ 2
        ≤ (t - a) * ∫ s in Ioc a t, (partialDeriv i0 ψ ((splitEquiv i0).symm (s, y))) ^ 2 := hcs_sq
      _ ≤ (4 * R) * ∫ s : ℝ, (partialDeriv i0 ψ ((splitEquiv i0).symm (s, y))) ^ 2 :=
          mul_le_mul hta hle_tot (integral_nonneg (fun _ => sq_nonneg _)) (by linarith)
  have heq_t : ∫ t : ℝ, (ψ ((splitEquiv i0).symm (t, y))) ^ 2 =
      ∫ t in Ioc a b, (ψ ((splitEquiv i0).symm (t, y))) ^ 2 := by
    rw [← setIntegral_univ]
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_univ (subset_univ _)
      (Eventually.of_forall fun t ht => by rw [hzero_out t ht.2, zero_pow two_ne_zero])
  rw [heq_t]
  have hle_b : ∫ t in Ioc a b, (ψ ((splitEquiv i0).symm (t, y))) ^ 2 ≤
      ∫ _t in Ioc a b, ((4 * R) * ∫ s : ℝ, (partialDeriv i0 ψ ((splitEquiv i0).symm (s, y))) ^ 2) := by
    refine setIntegral_mono_on
      (((hψ.1.continuous.comp (continuous_splitEquiv_symm_fst i0 y)).pow 2).continuousOn.integrableOn_compact
        isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
      (integrableOn_const (by simp)) measurableSet_Ioc hpt
  refine hle_b.trans ?_
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    smul_eq_mul]
  have hba : b - a = 4 * R := by ring
  rw [hba]; ring_nf; exact le_rfl

/-! ### Section 2: `InH01RN` Algebra, Truncation, Uniqueness of Gradient, Product Rule, & Ball Poincaré -/

private lemma inH01RN_of_approx {N : ℕ} {u : EN N → ℝ} {gradU : Fin N → EN N → ℝ}
    (hu : MemLp u 2 volume) (hg : ∀ i : Fin N, MemLp (gradU i) 2 volume)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ φ : EN N → ℝ, IsSmoothCompact φ ∧
      (∫ x, (φ x - u x) ^ 2) < ε ∧ ∀ i : Fin N, (∫ x, (partialDeriv i φ x - gradU i x) ^ 2) < ε) :
    InH01RN u gradU := by
  refine ⟨hu, fun i => ⟨hg i, ?_⟩, happrox⟩
  intro ψ hψ
  set D := (∫ x, u x * partialDeriv i ψ x) + (∫ x, gradU i x * ψ x)
  suffices hD : D = 0 by linarith
  have hψ_L2 : MemLp ψ 2 volume := memLp_of_smoothCompact hψ
  have hpψ_L2 : MemLp (partialDeriv i ψ) 2 volume :=
    memLp_of_smoothCompact (isSmoothCompact_partialDeriv hψ)
  set M := Real.sqrt (∫ x, (partialDeriv i ψ x) ^ 2) + Real.sqrt (∫ x, (ψ x) ^ 2)
  have hM_nn : 0 ≤ M := by positivity
  have hbd : ∀ ε > 0, |D| ≤ M * Real.sqrt ε := by
    intro ε hε
    obtain ⟨φ, hφ, hε_u, hε_g⟩ := happrox ε hε
    have hibp := ibp_smoothCompact (i := i) hφ hψ
    have hφ_L2 : MemLp φ 2 volume := memLp_of_smoothCompact hφ
    have hpφ_L2 : MemLp (partialDeriv i φ) 2 volume :=
      memLp_of_smoothCompact (isSmoothCompact_partialDeriv hφ)
    have hD_eq : D = -(∫ x, (φ x - u x) * partialDeriv i ψ x) -
        (∫ x, (partialDeriv i φ x - gradU i x) * ψ x) := by
      have h1 : ∫ x, (φ x - u x) * partialDeriv i ψ x =
          (∫ x, φ x * partialDeriv i ψ x) - (∫ x, u x * partialDeriv i ψ x) := by
        have heq : (fun x => (φ x - u x) * partialDeriv i ψ x) =
            fun x => φ x * partialDeriv i ψ x - u x * partialDeriv i ψ x := by ext x; ring
        rw [heq, integral_sub (memLp_two_mul_integrable hφ_L2 hpψ_L2)
          (memLp_two_mul_integrable hu hpψ_L2)]
      have h2 : ∫ x, (partialDeriv i φ x - gradU i x) * ψ x =
          (∫ x, partialDeriv i φ x * ψ x) - (∫ x, gradU i x * ψ x) := by
        have heq : (fun x => (partialDeriv i φ x - gradU i x) * ψ x) =
            fun x => partialDeriv i φ x * ψ x - gradU i x * ψ x := by ext x; ring
        rw [heq, integral_sub (memLp_two_mul_integrable hpφ_L2 hψ_L2)
          (memLp_two_mul_integrable (hg i) hψ_L2)]
      linarith
    have hcs1 := cauchy_schwarz_integral (hφ_L2.sub hu).integrable_sq hpψ_L2.integrable_sq
      (memLp_two_mul_integrable (hφ_L2.sub hu) hpψ_L2)
    have hcs2 := cauchy_schwarz_integral (hpφ_L2.sub (hg i)).integrable_sq hψ_L2.integrable_sq
      (memLp_two_mul_integrable (hpφ_L2.sub (hg i)) hψ_L2)
    have hb1 : |∫ x, (φ x - u x) * partialDeriv i ψ x| ≤
        Real.sqrt ε * Real.sqrt (∫ x, (partialDeriv i ψ x) ^ 2) :=
      hcs1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hε_u.le) (Real.sqrt_nonneg _))
    have hb2 : |∫ x, (partialDeriv i φ x - gradU i x) * ψ x| ≤
        Real.sqrt ε * Real.sqrt (∫ x, (ψ x) ^ 2) :=
      hcs2.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hε_g i).le) (Real.sqrt_nonneg _))
    rw [hD_eq]
    have htri := abs_sub (-(∫ x, (φ x - u x) * partialDeriv i ψ x))
      (∫ x, (partialDeriv i φ x - gradU i x) * ψ x)
    rw [abs_neg] at htri
    simp only [M]; linarith
  by_contra hne
  have hpos : 0 < |D| := abs_pos.mpr hne
  set ε := (|D| / (2 * (M + 1))) ^ 2
  have hlt := hbd ε (by positivity)
  rw [Real.sqrt_sq (by positivity)] at hlt
  have h1 : M * (|D| / (2 * (M + 1))) < |D| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma inH01RN_of_smoothCompact {N : ℕ} {φ : EN N → ℝ} (hφ : IsSmoothCompact φ) :
    InH01RN φ (fun i => partialDeriv i φ) := by
  refine inH01RN_of_approx (memLp_of_smoothCompact hφ)
    (fun i => memLp_of_smoothCompact (isSmoothCompact_partialDeriv hφ)) ?_
  intro ε hε
  exact ⟨φ, hφ, by simp [hε], fun _ => by simp [hε]⟩

private lemma inH01RN_of_limit {N : ℕ} {u : EN N → ℝ} {gradU : Fin N → EN N → ℝ}
    (hu : MemLp u 2 volume) (hg : ∀ i : Fin N, MemLp (gradU i) 2 volume)
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ v gradV, InH01RN v gradV ∧
      (∫ x, (v x - u x) ^ 2) < ε ∧ ∀ i : Fin N, (∫ x, (gradV i x - gradU i x) ^ 2) < ε) :
    InH01RN u gradU := by
  refine inH01RN_of_approx hu hg fun ε hε => ?_
  obtain ⟨v, gradV, hv, hv_u, hv_g⟩ := hlim (ε / 4) (by linarith)
  obtain ⟨φ, hφ, hφ_v, hφ_g⟩ := hv.2.2 (ε / 4) (by linarith)
  have hsq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    intro a b; nlinarith [sq_nonneg (a - b)]
  refine ⟨φ, hφ, ?_, fun i => ?_⟩
  · have h1 := integrable_sq_sub (memLp_of_smoothCompact hφ) hv.1
    have h2 := integrable_sq_sub hv.1 hu
    have hle : ∫ x, (φ x - u x) ^ 2 ≤ 2 * (∫ x, (φ x - v x) ^ 2) + 2 * (∫ x, (v x - u x) ^ 2) := by
      have heq : (fun x => (φ x - u x) ^ 2) = fun x => ((φ x - v x) + (v x - u x)) ^ 2 := by
        ext x; ring
      have hL := integrable_sq_sub (memLp_of_smoothCompact hφ) hu
      rw [heq] at hL ⊢
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (integrable_fun_const_mul 2 h1) (integrable_fun_const_mul 2 h2)]
      exact integral_mono hL
        (integrable_fun_add (integrable_fun_const_mul 2 h1) (integrable_fun_const_mul 2 h2)) (fun x => hsq _ _)
    linarith
  · have h1 := integrable_sq_sub (memLp_of_smoothCompact (isSmoothCompact_partialDeriv (i := i) hφ)) (hv.2.1 i).1
    have h2 := integrable_sq_sub (hv.2.1 i).1 (hg i)
    have hle : ∫ x, (partialDeriv i φ x - gradU i x) ^ 2 ≤
        2 * (∫ x, (partialDeriv i φ x - gradV i x) ^ 2) + 2 * (∫ x, (gradV i x - gradU i x) ^ 2) := by
      have heq : (fun x => (partialDeriv i φ x - gradU i x) ^ 2) =
          fun x => ((partialDeriv i φ x - gradV i x) + (gradV i x - gradU i x)) ^ 2 := by
        ext x; ring
      have hL := integrable_sq_sub (memLp_of_smoothCompact (isSmoothCompact_partialDeriv (i := i) hφ)) (hg i)
      rw [heq] at hL ⊢
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (integrable_fun_const_mul 2 h1) (integrable_fun_const_mul 2 h2)]
      exact integral_mono hL
        (integrable_fun_add (integrable_fun_const_mul 2 h1) (integrable_fun_const_mul 2 h2)) (fun x => hsq _ _)
    linarith [hφ_g i, hv_g i]

private lemma inH01RN_congr_ae {N : ℕ} {u u' : EN N → ℝ} {g g' : Fin N → EN N → ℝ}
    (hu : InH01RN u g) (heq_u : u' =ᵐ[volume] u) (heq_g : ∀ i, g' i =ᵐ[volume] g i) :
    InH01RN u' g' := by
  refine inH01RN_of_limit (hu.1.ae_eq heq_u.symm) (fun i => (hu.2.1 i).1.ae_eq (heq_g i).symm) ?_
  intro ε hε
  refine ⟨u, g, hu, ?_, fun i => ?_⟩
  · have h0 : ∫ x, (u x - u' x) ^ 2 = 0 := by
      refine integral_eq_zero_of_ae (heq_u.mono fun x hx => by simp [hx])
    linarith
  · have h0 : ∫ x, (g i x - g' i x) ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ((heq_g i).mono fun x hx => by simp [hx])
    linarith

private lemma inH01RN_add {N : ℕ} {u v : EN N → ℝ} {gu gv : Fin N → EN N → ℝ}
    (hu : InH01RN u gu) (hv : InH01RN v gv) :
    InH01RN (fun x => u x + v x) (fun i x => gu i x + gv i x) := by
  refine inH01RN_of_approx (hu.1.add hv.1) (fun i => (hu.2.1 i).1.add (hv.2.1 i).1) ?_
  intro ε hε
  obtain ⟨φ, hφ, hφ_u, hφ_g⟩ := hu.2.2 (ε / 4) (by linarith)
  obtain ⟨ψ, hψ, hψ_v, hψ_g⟩ := hv.2.2 (ε / 4) (by linarith)
  have hsq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    intro a b; nlinarith [sq_nonneg (a - b)]
  refine ⟨fun x => φ x + ψ x, ⟨hφ.1.add hψ.1, hφ.2.add hψ.2⟩, ?_, fun i => ?_⟩
  · have h1 := integrable_sq_sub (memLp_of_smoothCompact hφ) hu.1
    have h2 := integrable_sq_sub (memLp_of_smoothCompact hψ) hv.1
    have hle : ∫ x, ((φ x + ψ x) - (u x + v x)) ^ 2 ≤
        2 * (∫ x, (φ x - u x) ^ 2) + 2 * (∫ x, (ψ x - v x) ^ 2) := by
      have heq : (fun x => ((φ x + ψ x) - (u x + v x)) ^ 2) =
          fun x => ((φ x - u x) + (ψ x - v x)) ^ 2 := by ext x; ring
      rw [heq, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (integrable_fun_const_mul 2 h1) (integrable_fun_const_mul 2 h2)]
      exact integral_mono ((memLp_fun_sub (memLp_of_smoothCompact hφ) hu.1).add
          (memLp_fun_sub (memLp_of_smoothCompact hψ) hv.1)).integrable_sq
        (integrable_fun_add (integrable_fun_const_mul 2 h1) (integrable_fun_const_mul 2 h2)) (fun x => hsq _ _)
    linarith
  · have hp : ∀ x, partialDeriv i (fun y => φ y + ψ y) x = partialDeriv i φ x + partialDeriv i ψ x :=
      fun x => partialDeriv_add (hφ.1.differentiable (by simp) x) (hψ.1.differentiable (by simp) x)
    simp_rw [hp]
    have h1 := integrable_sq_sub (memLp_of_smoothCompact (isSmoothCompact_partialDeriv (i := i) hφ)) (hu.2.1 i).1
    have h2 := integrable_sq_sub (memLp_of_smoothCompact (isSmoothCompact_partialDeriv (i := i) hψ)) (hv.2.1 i).1
    have hle : ∫ x, ((partialDeriv i φ x + partialDeriv i ψ x) - (gu i x + gv i x)) ^ 2 ≤
        2 * (∫ x, (partialDeriv i φ x - gu i x) ^ 2) + 2 * (∫ x, (partialDeriv i ψ x - gv i x) ^ 2) := by
      have heq : (fun x => ((partialDeriv i φ x + partialDeriv i ψ x) - (gu i x + gv i x)) ^ 2) =
          fun x => ((partialDeriv i φ x - gu i x) + (partialDeriv i ψ x - gv i x)) ^ 2 := by ext x; ring
      rw [heq, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (integrable_fun_const_mul 2 h1) (integrable_fun_const_mul 2 h2)]
      exact integral_mono ((memLp_fun_sub (memLp_of_smoothCompact (isSmoothCompact_partialDeriv (i := i) hφ)) (hu.2.1 i).1).add
          (memLp_fun_sub (memLp_of_smoothCompact (isSmoothCompact_partialDeriv (i := i) hψ)) (hv.2.1 i).1)).integrable_sq
        (integrable_fun_add (integrable_fun_const_mul 2 h1) (integrable_fun_const_mul 2 h2)) (fun x => hsq _ _)
    linarith [hφ_g i, hψ_g i]

private lemma inH01RN_const_mul {N : ℕ} (c : ℝ) {u : EN N → ℝ} {gu : Fin N → EN N → ℝ}
    (hu : InH01RN u gu) :
    InH01RN (fun x => c * u x) (fun i x => c * gu i x) := by
  refine inH01RN_of_approx (hu.1.const_mul c) (fun i => (hu.2.1 i).1.const_mul c) ?_
  intro ε hε
  obtain ⟨φ, hφ, hφ_u, hφ_g⟩ := hu.2.2 (ε / (c ^ 2 + 1)) (by positivity)
  refine ⟨fun x => c * φ x, ⟨contDiff_const.mul hφ.1, hφ.2.mul_left⟩, ?_, fun i => ?_⟩
  · have heq : (fun x => (c * φ x - c * u x) ^ 2) = fun x => c ^ 2 * (φ x - u x) ^ 2 := by
      ext x; ring
    rw [heq, integral_const_mul]
    have hnn : 0 ≤ ∫ x, (φ x - u x) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    calc c ^ 2 * ∫ x, (φ x - u x) ^ 2
        ≤ (c ^ 2 + 1) * ∫ x, (φ x - u x) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hnn
      _ < (c ^ 2 + 1) * (ε / (c ^ 2 + 1)) := mul_lt_mul_of_pos_left hφ_u (by positivity)
      _ = ε := by field_simp
  · have hp : ∀ x, partialDeriv i (fun y => c * φ y) x = c * partialDeriv i φ x :=
      fun x => partialDeriv_const_mul (hφ.1.differentiable (by simp) x)
    simp_rw [hp]
    have heq : (fun x => (c * partialDeriv i φ x - c * gu i x) ^ 2) =
        fun x => c ^ 2 * (partialDeriv i φ x - gu i x) ^ 2 := by ext x; ring
    rw [heq, integral_const_mul]
    have hnn : 0 ≤ ∫ x, (partialDeriv i φ x - gu i x) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    calc c ^ 2 * ∫ x, (partialDeriv i φ x - gu i x) ^ 2
        ≤ (c ^ 2 + 1) * ∫ x, (partialDeriv i φ x - gu i x) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hnn
      _ < (c ^ 2 + 1) * (ε / (c ^ 2 + 1)) := mul_lt_mul_of_pos_left (hφ_g i) (by positivity)
      _ = ε := by field_simp

private lemma inH01RN_neg {N : ℕ} {u : EN N → ℝ} {gu : Fin N → EN N → ℝ} (hu : InH01RN u gu) :
    InH01RN (fun x => -u x) (fun i x => -gu i x) := by
  simpa using inH01RN_const_mul (-1) hu

private lemma inH01RN_sub {N : ℕ} {u v : EN N → ℝ} {gu gv : Fin N → EN N → ℝ}
    (hu : InH01RN u gu) (hv : InH01RN v gv) :
    InH01RN (fun x => u x - v x) (fun i x => gu i x - gv i x) := by
  simpa [sub_eq_add_neg] using inH01RN_add hu (inH01RN_neg hv)

private lemma inH01RN_zero {N : ℕ} :
    InH01RN (fun _ : EN N => (0 : ℝ)) (fun _ _ => (0 : ℝ)) := by
  have h : IsSmoothCompact (fun _ : EN N => (0 : ℝ)) := ⟨contDiff_const, HasCompactSupport.zero⟩
  have hp : (fun i : Fin N => partialDeriv i (fun _ : EN N => (0 : ℝ))) = fun _ _ => (0 : ℝ) := by
    ext i x; exact partialDeriv_const
  rw [← hp]
  exact inH01RN_of_smoothCompact h

/-- Uniqueness of weak gradient in `H₀¹(ℝ^N)` via direct testing with `∂_i φ_k ∈ C_c^∞(ℝ^N)`. -/
private lemma grad_unique_ae {N : ℕ} {u : EN N → ℝ} {g1 g2 : Fin N → EN N → ℝ}
    (h1 : InH01RN u g1) (h2 : InH01RN u g2) :
    ∀ i : Fin N, g1 i =ᵐ[volume] g2 i := by
  have h0 : InH01RN (fun _ => (0 : ℝ)) (fun i x => g1 i x - g2 i x) := by
    simpa [sub_self] using inH01RN_sub h1 h2
  intro i
  set w := fun x => g1 i x - g2 i x
  have hw_L2 : MemLp w 2 volume := (h0.2.1 i).1
  have hw_orth : ∀ ψ : EN N → ℝ, IsSmoothCompact ψ → ∫ x, w x * ψ x = 0 := by
    intro ψ hψ
    have hweak := (h0.2.1 i).2 ψ hψ
    simp only [zero_mul, integral_zero] at hweak
    linarith
  have hint0 : ∫ x, (w x) ^ 2 = 0 := by
    have hle : ∀ ε > 0, ∫ x, (w x) ^ 2 ≤ Real.sqrt (∫ x, (w x) ^ 2) * Real.sqrt ε := by
      intro ε hε
      obtain ⟨φ, hφ, _, hφ_g⟩ := h0.2.2 ε hε
      have hpφ : IsSmoothCompact (partialDeriv i φ) := isSmoothCompact_partialDeriv hφ
      have horth := hw_orth (partialDeriv i φ) hpφ
      have hpφ_L2 : MemLp (partialDeriv i φ) 2 volume := memLp_of_smoothCompact hpφ
      have heq : ∫ x, (w x) ^ 2 = - ∫ x, w x * (partialDeriv i φ x - w x) := by
        have hsub : (fun x => w x * (partialDeriv i φ x - w x)) =
            fun x => w x * partialDeriv i φ x - (w x) ^ 2 := by ext x; ring
        rw [hsub, integral_sub (memLp_two_mul_integrable hw_L2 hpφ_L2) hw_L2.integrable_sq, horth]
        ring
      have hcs := cauchy_schwarz_integral hw_L2.integrable_sq (hpφ_L2.sub hw_L2).integrable_sq
        (memLp_two_mul_integrable hw_L2 (hpφ_L2.sub hw_L2))
      have hnn : 0 ≤ ∫ x, (w x) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
      calc ∫ x, (w x) ^ 2 = |∫ x, (w x) ^ 2| := (abs_of_nonneg hnn).symm
        _ = |∫ x, w x * (partialDeriv i φ x - w x)| := by rw [heq, abs_neg]
        _ ≤ Real.sqrt (∫ x, (w x) ^ 2) * Real.sqrt (∫ x, (partialDeriv i φ x - w x) ^ 2) := hcs
        _ ≤ Real.sqrt (∫ x, (w x) ^ 2) * Real.sqrt ε :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hφ_g i).le) (Real.sqrt_nonneg _)
    by_contra hne
    have hpos : 0 < ∫ x, (w x) ^ 2 := lt_of_le_of_ne (integral_nonneg (fun _ => sq_nonneg _)) (Ne.symm hne)
    have h := hle ((∫ x, (w x) ^ 2) / 4) (by linarith)
    have hsq : Real.sqrt (∫ x, (w x) ^ 2) * Real.sqrt ((∫ x, (w x) ^ 2) / 4) =
        (∫ x, (w x) ^ 2) / 2 := by
      rw [← Real.sqrt_mul hpos.le, show (∫ x, (w x) ^ 2) * ((∫ x, (w x) ^ 2) / 4) =
          ((∫ x, (w x) ^ 2) / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    linarith
  have hae0 : (fun x => (w x) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hw_L2.integrable_sq).mp hint0
  filter_upwards [hae0] with x hx
  have hw0 : w x = 0 := sq_eq_zero_iff.mp hx
  linarith

private lemma real_lipschitz_of_deriv_le {g : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hg : Differentiable ℝ g) (hbd : ∀ t : ℝ, |deriv g t| ≤ M) (a b : ℝ) :
    |g a - g b| ≤ M * |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := g) (C := M)
    (fun x _ => hg x) (fun x _ => by simpa [Real.norm_eq_abs] using hbd x)
    convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using h

/-- Composition of an `H₀¹(ℝ^N)` function with a smooth `g : ℝ → ℝ` with `g 0 = 0` and bounded `g', g''`,
returning both `InH01RN` and explicit `g ∘ φ` smooth compact approximations. -/
private lemma inH01RN_comp_smooth_with_approx {N : ℕ} {u : EN N → ℝ} {gu : Fin N → EN N → ℝ}
    (hu : InH01RN u gu) {g : ℝ → ℝ}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg0 : g 0 = 0)
    {M : ℝ} (hM : 0 < M)
    (hd1 : ∀ t : ℝ, |deriv g t| ≤ M)
    (hd2 : ∀ t : ℝ, |deriv (deriv g) t| ≤ M) :
    InH01RN (fun x => g (u x)) (fun i x => deriv g (u x) * gu i x) ∧
    ∀ ε : ℝ, 0 < ε → ∃ φ : EN N → ℝ, IsSmoothCompact φ ∧
      (∫ x, (g (φ x) - g (u x)) ^ 2) < ε ∧
      ∀ i : Fin N, (∫ x, (partialDeriv i (fun y => g (φ y)) x - deriv g (u x) * gu i x) ^ 2) < ε := by
  have hg_diff : Differentiable ℝ g := hg_sm.differentiable (by simp)
  have hdg_cont : Continuous (deriv g) := (contDiff_deriv_infty hg_sm).continuous
  have hdg_diff : Differentiable ℝ (deriv g) := (contDiff_deriv_infty hg_sm).differentiable (by simp)
  have hgu_L2 : MemLp (fun x => g (u x)) 2 volume := by
    have hm : AEStronglyMeasurable (fun x => g (u x)) volume :=
      hg_sm.continuous.comp_aestronglyMeasurable hu.1.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    refine Integrable.mono' (hu.1.integrable_sq.const_mul (M ^ 2)) (hm.pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hlip := real_lipschitz_of_deriv_le hM.le hg_diff hd1 (u x) 0
    rw [hg0, sub_zero, sub_zero] at hlip
    calc |g (u x)| ^ 2 ≤ (M * |u x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlip 2
      _ = M ^ 2 * (u x) ^ 2 := by rw [mul_pow, sq_abs]
  have hdgu_L2 : ∀ i : Fin N, MemLp (fun x => deriv g (u x) * gu i x) 2 volume := by
    intro i
    have hm : AEStronglyMeasurable (fun x => deriv g (u x) * gu i x) volume :=
      (hdg_cont.comp_aestronglyMeasurable hu.1.aestronglyMeasurable).mul (hu.2.1 i).1.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    refine Integrable.mono' ((hu.2.1 i).1.integrable_sq.const_mul (M ^ 2)) (hm.pow 2)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    have hsq : (deriv g (u x)) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd1 _) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  -- Pick a sequence φ_k ∈ C_c^∞ converging to u in H¹
  have hex : ∀ k : ℕ, ∃ φ : EN N → ℝ, IsSmoothCompact φ ∧
      (∫ x, (φ x - u x) ^ 2) < 1 / (k + 1 : ℝ) ∧
      ∀ i : Fin N, (∫ x, (partialDeriv i φ x - gu i x) ^ 2) < 1 / (k + 1 : ℝ) :=
    fun k => hu.2.2 (1 / (k + 1 : ℝ)) (by positivity)
  choose φ hφ hφ_u hφ_g using hex
  have hlim_u : Tendsto (fun k => ∫ x, (φ k x - u x) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => (hφ_u k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_g : ∀ i : Fin N, Tendsto (fun k => ∫ x, (partialDeriv i (φ k) x - gu i x) ^ 2) atTop (𝓝 0) :=
    fun i => squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => (hφ_g k i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_gu : Tendsto (fun k => ∫ x, (g (φ k x) - g (u x)) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_)
      (by simpa using hlim_u.const_mul (M ^ 2))
    have hφ_g_L2 : MemLp (fun x => g (φ k x)) 2 volume :=
      memLp_of_smoothCompact ⟨hg_sm.comp (hφ k).1, (hφ k).2.comp_left hg0⟩
    rw [← integral_const_mul]
    refine integral_mono (hφ_g_L2.sub hgu_L2).integrable_sq
      (((memLp_of_smoothCompact (hφ k)).sub hu.1).integrable_sq.const_mul (M ^ 2)) (fun x => ?_)
    have hlip := real_lipschitz_of_deriv_le hM.le hg_diff hd1 (φ k x) (u x)
    rw [← sq_abs]
    calc |g (φ k x) - g (u x)| ^ 2 ≤ (M * |φ k x - u x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlip 2
      _ = M ^ 2 * (φ k x - u x) ^ 2 := by rw [mul_pow, sq_abs]
  have hlim_dgu : ∀ i : Fin N,
      Tendsto (fun k => ∫ x, (partialDeriv i (fun y => g (φ k y)) x - deriv g (u x) * gu i x) ^ 2)
        atTop (𝓝 0) := by
    intro i
    have hp : ∀ k x, partialDeriv i (fun y => g (φ k y)) x = deriv g (φ k x) * partialDeriv i (φ k) x :=
      fun k x => partialDeriv_comp_real (hg_diff _) ((hφ k).1.differentiable (by simp) x)
    simp_rw [hp]
    have hterm2 : Tendsto (fun k => ∫ x, ((deriv g (φ k x) - deriv g (u x)) * gu i x) ^ 2) atTop (𝓝 0) := by
      refine l2_mul_bounded_tendsto_zero (C := 2 * M) (by positivity)
        (fun k => (hdg_cont.comp (hφ k).1.continuous).aestronglyMeasurable.sub
          (hdg_cont.comp_aestronglyMeasurable hu.1.aestronglyMeasurable))
        (fun k => Eventually.of_forall fun x => (abs_sub _ _).trans (by linarith [hd1 (φ k x), hd1 (u x)]))
        (fun k => by
          have hm : AEStronglyMeasurable (fun x => deriv g (φ k x) - deriv g (u x)) volume :=
            (hdg_cont.comp (hφ k).1.continuous).aestronglyMeasurable.sub
              (hdg_cont.comp_aestronglyMeasurable hu.1.aestronglyMeasurable)
          refine Integrable.mono' (((memLp_of_smoothCompact (hφ k)).sub hu.1).integrable_sq.const_mul (M ^ 2))
            (hm.pow 2) (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have hlip := real_lipschitz_of_deriv_le hM.le hdg_diff hd2 (φ k x) (u x)
          calc |deriv g (φ k x) - deriv g (u x)| ^ 2
              ≤ (M * |φ k x - u x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlip 2
            _ = M ^ 2 * (φ k x - u x) ^ 2 := by rw [mul_pow, sq_abs])
        (by
          refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_)
            (by simpa using hlim_u.const_mul (M ^ 2))
          have hm : AEStronglyMeasurable (fun x => deriv g (φ k x) - deriv g (u x)) volume :=
            (hdg_cont.comp (hφ k).1.continuous).aestronglyMeasurable.sub
              (hdg_cont.comp_aestronglyMeasurable hu.1.aestronglyMeasurable)
          have hint_l : Integrable (fun x => (deriv g (φ k x) - deriv g (u x)) ^ 2) volume := by
            refine Integrable.mono' (((memLp_of_smoothCompact (hφ k)).sub hu.1).integrable_sq.const_mul (M ^ 2))
              (hm.pow 2) (Eventually.of_forall fun x => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have hlip := real_lipschitz_of_deriv_le hM.le hdg_diff hd2 (φ k x) (u x)
            calc |deriv g (φ k x) - deriv g (u x)| ^ 2
                ≤ (M * |φ k x - u x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlip 2
              _ = M ^ 2 * (φ k x - u x) ^ 2 := by rw [mul_pow, sq_abs]
          rw [← integral_const_mul]
          refine integral_mono hint_l (((memLp_of_smoothCompact (hφ k)).sub hu.1).integrable_sq.const_mul (M ^ 2))
            (fun x => ?_)
          have hlip := real_lipschitz_of_deriv_le hM.le hdg_diff hd2 (φ k x) (u x)
          rw [← sq_abs]
          calc |deriv g (φ k x) - deriv g (u x)| ^ 2
              ≤ (M * |φ k x - u x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlip 2
            _ = M ^ 2 * (φ k x - u x) ^ 2 := by rw [mul_pow, sq_abs])
        (hu.2.1 i).1
    have hsum_lim : Tendsto (fun k => (2 * M ^ 2 * ∫ x, (partialDeriv i (φ k) x - gu i x) ^ 2) +
        (2 * ∫ x, ((deriv g (φ k x) - deriv g (u x)) * gu i x) ^ 2)) atTop (𝓝 0) := by
      simpa using ((hlim_g i).const_mul (2 * M ^ 2)).add (hterm2.const_mul 2)
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_) hsum_lim
    have hsc : IsSmoothCompact (fun y => g (φ k y)) := ⟨hg_sm.comp (hφ k).1, (hφ k).2.comp_left hg0⟩
    have hlhs_L2 : MemLp (fun x => deriv g (φ k x) * partialDeriv i (φ k) x - deriv g (u x) * gu i x) 2 volume := by
      rw [show (fun x => deriv g (φ k x) * partialDeriv i (φ k) x - deriv g (u x) * gu i x) =
        fun x => partialDeriv i (fun y => g (φ k y)) x - deriv g (u x) * gu i x from by ext x; rw [hp k x]]
      exact memLp_fun_sub (memLp_of_smoothCompact (isSmoothCompact_partialDeriv hsc)) (hdgu_L2 i)
    have ht1_int : Integrable (fun x => (partialDeriv i (φ k) x - gu i x) ^ 2) volume :=
      integrable_sq_sub (memLp_of_smoothCompact (isSmoothCompact_partialDeriv (hφ k))) (hu.2.1 i).1
    have ht2_int : Integrable (fun x => ((deriv g (φ k x) - deriv g (u x)) * gu i x) ^ 2) volume := by
      have hm : AEStronglyMeasurable (fun x => (deriv g (φ k x) - deriv g (u x)) * gu i x) volume :=
        ((hdg_cont.comp (hφ k).1.continuous).aestronglyMeasurable.sub
          (hdg_cont.comp_aestronglyMeasurable hu.1.aestronglyMeasurable)).mul (hu.2.1 i).1.aestronglyMeasurable
      refine Integrable.mono' ((hu.2.1 i).1.integrable_sq.const_mul ((2 * M) ^ 2)) (hm.pow 2)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      have hbd : |deriv g (φ k x) - deriv g (u x)| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hd1 (φ k x), hd1 (u x)])
      have hsq : (deriv g (φ k x) - deriv g (u x)) ^ 2 ≤ (2 * M) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (integrable_fun_const_mul (2 * M ^ 2) ht1_int) (integrable_fun_const_mul 2 ht2_int)]
    refine integral_mono hlhs_L2.integrable_sq
      (integrable_fun_add (integrable_fun_const_mul (2 * M ^ 2) ht1_int) (integrable_fun_const_mul 2 ht2_int)) (fun x => ?_)
    have hsplit : deriv g (φ k x) * partialDeriv i (φ k) x - deriv g (u x) * gu i x =
        deriv g (φ k x) * (partialDeriv i (φ k) x - gu i x) +
        (deriv g (φ k x) - deriv g (u x)) * gu i x := by ring
    rw [hsplit]
    have hsq1 : (deriv g (φ k x)) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd1 _) 2
    have hsq2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
      intro a b; nlinarith [sq_nonneg (a - b)]
    calc (deriv g (φ k x) * (partialDeriv i (φ k) x - gu i x) +
          (deriv g (φ k x) - deriv g (u x)) * gu i x) ^ 2
        ≤ 2 * (deriv g (φ k x) * (partialDeriv i (φ k) x - gu i x)) ^ 2 +
          2 * ((deriv g (φ k x) - deriv g (u x)) * gu i x) ^ 2 := hsq2 _ _
      _ = 2 * ((deriv g (φ k x)) ^ 2 * (partialDeriv i (φ k) x - gu i x) ^ 2) +
          2 * ((deriv g (φ k x) - deriv g (u x)) * gu i x) ^ 2 := by ring
      _ ≤ 2 * (M ^ 2 * (partialDeriv i (φ k) x - gu i x) ^ 2) +
          2 * ((deriv g (φ k x) - deriv g (u x)) * gu i x) ^ 2 := by
            gcongr
      _ = 2 * M ^ 2 * (partialDeriv i (φ k) x - gu i x) ^ 2 +
          2 * ((deriv g (φ k x) - deriv g (u x)) * gu i x) ^ 2 := by ring
  -- Conclude `InH01RN` and explicit `g ∘ φ` approximation by picking large k
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ φ0 : EN N → ℝ, IsSmoothCompact φ0 ∧
      (∫ x, (g (φ0 x) - g (u x)) ^ 2) < ε ∧
      ∀ i : Fin N, (∫ x, (partialDeriv i (fun y => g (φ0 y)) x - deriv g (u x) * gu i x) ^ 2) < ε := by
    intro ε hε
    have hev_u : ∀ᶠ k in atTop, ∫ x, (g (φ k x) - g (u x)) ^ 2 < ε :=
      (tendsto_order.mp hlim_gu).2 ε hε
    have hev_g : ∀ᶠ k in atTop, ∀ i : Fin N,
        ∫ x, (partialDeriv i (fun y => g (φ k y)) x - deriv g (u x) * gu i x) ^ 2 < ε :=
      eventually_all.mpr (fun i => (tendsto_order.mp (hlim_dgu i)).2 ε hε)
    obtain ⟨k, hk1, hk2⟩ := (hev_u.and hev_g).exists
    exact ⟨φ k, hφ k, hk1, hk2⟩
  refine ⟨inH01RN_of_approx hgu_L2 hdgu_L2 fun ε hε => ?_, happrox⟩
  obtain ⟨φ0, hφ0, hk1, hk2⟩ := happrox ε hε
  exact ⟨fun x => g (φ0 x), ⟨hg_sm.comp hφ0.1, hφ0.2.comp_left hg0⟩, hk1, hk2⟩

private lemma inH01RN_comp_smooth {N : ℕ} {u : EN N → ℝ} {gu : Fin N → EN N → ℝ}
    (hu : InH01RN u gu) {g : ℝ → ℝ}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg0 : g 0 = 0)
    {M : ℝ} (hM : 0 < M)
    (hd1 : ∀ t : ℝ, |deriv g t| ≤ M)
    (hd2 : ∀ t : ℝ, |deriv (deriv g) t| ≤ M) :
    InH01RN (fun x => g (u x)) (fun i x => deriv g (u x) * gu i x) :=
  (inH01RN_comp_smooth_with_approx hu hg_sm hg0 hM hd1 hd2).1

/-- Smooth one-sided positive part `τ η t = t * smoothTransition (t / η)`. -/
private noncomputable def τ (η t : ℝ) : ℝ := t * Real.smoothTransition (t / η)

private lemma contDiff_τ (η : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (τ η) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.div_const η))

private lemma τ_zero_of_nonpos {η t : ℝ} (hη : 0 < η) (ht : t ≤ 0) : τ η t = 0 := by
  unfold τ
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hη.le), mul_zero]

private lemma τ_eq_id_of_ge {η t : ℝ} (hη : 0 < η) (ht : η ≤ t) : τ η t = t := by
  unfold τ
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr ht), mul_one]

private lemma deriv_τ_eq {η t : ℝ} (hη : 0 < η) :
    deriv (τ η) t = Real.smoothTransition (t / η) + (t / η) * deriv Real.smoothTransition (t / η) := by
  have h1 : HasDerivAt (fun s => Real.smoothTransition (s / η))
      (deriv Real.smoothTransition (t / η) * η⁻¹) t := by
    have hd := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (t / η)).hasDerivAt
    have hdiv : HasDerivAt (fun s : ℝ => s / η) η⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const η⁻¹
    exact hd.comp t hdiv
  have h2 := (hasDerivAt_id t).mul h1
  change deriv (id * fun s => Real.smoothTransition (s / η)) t = _
  rw [h2.deriv]
  simp only [id_eq]
  field_simp [hη.ne']

private lemma exists_smoothTransition_deriv_bounds :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      (∀ s : ℝ, |deriv Real.smoothTransition s| ≤ C1) ∧
      (∀ s : ℝ, |deriv (deriv Real.smoothTransition) s| ≤ C2) := by
  have hc1 : Continuous (deriv Real.smoothTransition) :=
    (contDiff_deriv_infty (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)))).continuous
  have hc2 : Continuous (deriv (deriv Real.smoothTransition)) :=
    (contDiff_deriv_infty (contDiff_deriv_infty (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))))).continuous
  obtain ⟨M1, hM1⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨M2, hM2⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn hc2.continuousOn
  have hout : ∀ s : ℝ, s ∉ Icc (0 : ℝ) 1 →
      deriv Real.smoothTransition s = 0 ∧ deriv (deriv Real.smoothTransition) s = 0 := by
    intro s hs
    have hlt_or_gt : s < 0 ∨ 1 < s := by
      by_contra h; push Not at h; exact hs ⟨h.1, h.2⟩
    rcases hlt_or_gt with hlt | hgt
    · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      have hevd : deriv Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        have hy_ev : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hy] with z hz
          exact Real.smoothTransition.zero_of_nonpos hz.le
        rw [hy_ev.deriv_eq, deriv_const]
      exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hevd.deriv_eq, deriv_const]⟩
    · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      have hevd : deriv Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        have hy_ev : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hy] with z hz
          exact Real.smoothTransition.one_of_one_le hz.le
        rw [hy_ev.deriv_eq, deriv_const]
      exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hevd.deriv_eq, deriv_const]⟩
  refine ⟨max M1 1, max M2 1, by positivity, by positivity, fun s => ?_, fun s => ?_⟩
  · by_cases hs : s ∈ Icc (0 : ℝ) 1
    · exact (Real.norm_eq_abs _ ▸ hM1 s hs).trans (le_max_left _ _)
    · rw [(hout s hs).1, abs_zero]; positivity
  · by_cases hs : s ∈ Icc (0 : ℝ) 1
    · exact (Real.norm_eq_abs _ ▸ hM2 s hs).trans (le_max_left _ _)
    · rw [(hout s hs).2, abs_zero]; positivity

private lemma deriv_τ_bounds {η : ℝ} (hη : 0 < η) :
    ∃ Cτ Mη : ℝ, 0 < Cτ ∧ 0 < Mη ∧
      (∀ η' : ℝ, 0 < η' → ∀ t : ℝ, |deriv (τ η') t| ≤ Cτ) ∧
      (∀ t : ℝ, |deriv (deriv (τ η)) t| ≤ Mη) := by
  obtain ⟨C1, C2, hC1, hC2, hbd1, hbd2⟩ := exists_smoothTransition_deriv_bounds
  refine ⟨1 + C1, (2 * C1 + C2) / η + 1, by positivity, by positivity, ?_, ?_⟩
  · intro η' hη' t
    rw [deriv_τ_eq hη']
    by_cases hmem : t / η' ∈ Icc (0 : ℝ) 1
    · have hst : |Real.smoothTransition (t / η')| ≤ 1 := by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
      have ht : |t / η'| ≤ 1 := by rw [abs_of_nonneg hmem.1]; exact hmem.2
      calc |Real.smoothTransition (t / η') + (t / η') * deriv Real.smoothTransition (t / η')|
          ≤ |Real.smoothTransition (t / η')| + |(t / η') * deriv Real.smoothTransition (t / η')| :=
            abs_add_le _ _
        _ = |Real.smoothTransition (t / η')| + |t / η'| * |deriv Real.smoothTransition (t / η')| := by
            rw [abs_mul]
        _ ≤ 1 + 1 * C1 := by gcongr; exact hbd1 _
        _ = 1 + C1 := by ring
    · have hd0 : deriv Real.smoothTransition (t / η') = 0 := by
        have hlt_or_gt : t / η' < 0 ∨ 1 < t / η' := by
          by_contra h; push Not at h; exact hmem ⟨h.1, h.2⟩
        rcases hlt_or_gt with hlt | hgt
        · have hev : Real.smoothTransition =ᶠ[𝓝 (t / η')] fun _ => (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds hlt] with y hy; exact Real.smoothTransition.zero_of_nonpos hy.le
          rw [hev.deriv_eq, deriv_const]
        · have hev : Real.smoothTransition =ᶠ[𝓝 (t / η')] fun _ => (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hgt] with y hy; exact Real.smoothTransition.one_of_one_le hy.le
          rw [hev.deriv_eq, deriv_const]
      rw [hd0, mul_zero, add_zero, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      linarith [Real.smoothTransition.le_one (t / η')]
  · intro t
    have heq : deriv (τ η) = fun s =>
        Real.smoothTransition (s / η) + (s / η) * deriv Real.smoothTransition (s / η) :=
      funext fun s => deriv_τ_eq hη
    rw [heq]
    have hdiv : HasDerivAt (fun s : ℝ => s / η) η⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const η⁻¹
    have hd_st : HasDerivAt (fun s => Real.smoothTransition (s / η))
        (deriv Real.smoothTransition (t / η) * η⁻¹) t := by
      have hd := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (t / η)).hasDerivAt
      exact hd.comp t hdiv
    have hd_dst : HasDerivAt (fun s => deriv Real.smoothTransition (s / η))
        (deriv (deriv Real.smoothTransition) (t / η) * η⁻¹) t := by
      have hd := ((contDiff_deriv_infty (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)))).differentiable
        (by simp) (t / η)).hasDerivAt
      exact hd.comp t hdiv
    have htot := hd_st.add (hdiv.mul hd_dst)
    change |deriv ((fun s => Real.smoothTransition (s / η)) +
      (fun s => s / η) * (fun s => deriv Real.smoothTransition (s / η))) t| ≤ _
    rw [htot.deriv]
    by_cases hmem : t / η ∈ Icc (0 : ℝ) 1
    · have ht : |t / η| ≤ 1 := by rw [abs_of_nonneg hmem.1]; exact hmem.2
      have h1 : |deriv Real.smoothTransition (t / η) * η⁻¹| ≤ C1 / η := by
        rw [abs_mul, abs_inv, abs_of_pos hη, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hbd1 _) (inv_nonneg.mpr hη.le)
      have h2 : |η⁻¹ * deriv Real.smoothTransition (t / η)| ≤ C1 / η := by
        rw [mul_comm]; exact h1
      have h3 : |(t / η) * (deriv (deriv Real.smoothTransition) (t / η) * η⁻¹)| ≤ C2 / η := by
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos hη, div_eq_mul_inv]
        calc |t / η| * (|deriv (deriv Real.smoothTransition) (t / η)| * η⁻¹)
            ≤ 1 * (C2 * η⁻¹) := by gcongr; exact hbd2 _
          _ = C2 * η⁻¹ := one_mul _
      have habs1 := abs_add_le (deriv Real.smoothTransition (t / η) * η⁻¹)
        (η⁻¹ * deriv Real.smoothTransition (t / η) + (t / η) * (deriv (deriv Real.smoothTransition) (t / η) * η⁻¹))
      have habs2 := abs_add_le (η⁻¹ * deriv Real.smoothTransition (t / η))
        ((t / η) * (deriv (deriv Real.smoothTransition) (t / η) * η⁻¹))
      have hsum : C1 / η + (C1 / η + C2 / η) = (2 * C1 + C2) / η := by ring
      linarith
    · have hlt_or_gt : t / η < 0 ∨ 1 < t / η := by
        by_contra h; push Not at h; exact hmem ⟨h.1, h.2⟩
      have hd0 : deriv Real.smoothTransition (t / η) = 0 ∧ deriv (deriv Real.smoothTransition) (t / η) = 0 := by
        rcases hlt_or_gt with hlt | hgt
        · have hev : Real.smoothTransition =ᶠ[𝓝 (t / η)] fun _ => (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds hlt] with y hy; exact Real.smoothTransition.zero_of_nonpos hy.le
          have hevd : deriv Real.smoothTransition =ᶠ[𝓝 (t / η)] fun _ => (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds hlt] with y hy
            have hy_ev : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
              filter_upwards [Iio_mem_nhds hy] with z hz; exact Real.smoothTransition.zero_of_nonpos hz.le
            rw [hy_ev.deriv_eq, deriv_const]
          exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hevd.deriv_eq, deriv_const]⟩
        · have hev : Real.smoothTransition =ᶠ[𝓝 (t / η)] fun _ => (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hgt] with y hy; exact Real.smoothTransition.one_of_one_le hy.le
          have hevd : deriv Real.smoothTransition =ᶠ[𝓝 (t / η)] fun _ => (0 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hgt] with y hy
            have hy_ev : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
              filter_upwards [Ioi_mem_nhds hy] with z hz; exact Real.smoothTransition.one_of_one_le hz.le
            rw [hy_ev.deriv_eq, deriv_const]
          exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hevd.deriv_eq, deriv_const]⟩
      rw [hd0.1, hd0.2]
      simp only [zero_mul, mul_zero, add_zero, abs_zero]
      positivity

/-- Stampacchia positive-part truncation in `H₀¹(ℝ^N)` with exact gradient `1_{u > 0} ∇u`. -/
private lemma inH01RN_posPart {N : ℕ} {u : EN N → ℝ} {gu : Fin N → EN N → ℝ} (hu : InH01RN u gu) :
    InH01RN (fun x => max 0 (u x)) (fun i x => if 0 < u x then gu i x else 0) := by
  obtain ⟨Cτ, _, hCτ_pos, _, hCτ_bd, _⟩ := deriv_τ_bounds zero_lt_one
  have hpos_L2 : MemLp (fun x => max 0 (u x)) 2 volume := by
    have hm : AEStronglyMeasurable (fun x => max 0 (u x)) volume :=
      (continuous_const.max continuous_id).comp_aestronglyMeasurable hu.1.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    refine Integrable.mono' hu.1.integrable_sq (hm.pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases le_or_gt (u x) 0 with hle | hgt
    · rw [max_eq_left hle, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [max_eq_right hgt.le]
  have hgrad_L2 : ∀ i : Fin N, MemLp (fun x => if 0 < u x then gu i x else 0) 2 volume := by
    intro i
    have hset : NullMeasurableSet {x | 0 < u x} volume :=
      hu.1.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
    have heq : (fun x => if 0 < u x then gu i x else 0) = {x | 0 < u x}.indicator (gu i) := by
      ext x; simp [Set.indicator]
    have hm : AEStronglyMeasurable (fun x => if 0 < u x then gu i x else 0) volume := by
      rw [heq]; exact (hu.2.1 i).1.aestronglyMeasurable.indicator₀ hset
    rw [memLp_two_iff_integrable_sq hm]
    refine Integrable.mono' (hu.2.1 i).1.integrable_sq (hm.pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  set ηk : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  have hηk_pos : ∀ k, 0 < ηk k := fun k => by positivity
  have hmem_k : ∀ k, InH01RN (fun x => τ (ηk k) (u x)) (fun i x => deriv (τ (ηk k)) (u x) * gu i x) := by
    intro k
    obtain ⟨Cτ', Mη, hCτ', hMη, hbd1, hbd2⟩ := deriv_τ_bounds (hηk_pos k)
    refine inH01RN_comp_smooth hu (contDiff_τ (ηk k)) (τ_zero_of_nonpos (hηk_pos k) le_rfl)
      (M := max Cτ' Mη) (by positivity)
      (fun t => (hbd1 (ηk k) (hηk_pos k) t).trans (le_max_left _ _))
      (fun t => (hbd2 t).trans (le_max_right _ _))
  have hlim_u : Tendsto (fun k => ∫ x, (τ (ηk k) (u x) - max 0 (u x)) ^ 2) atTop (𝓝 0) := by
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _x : EN N, (0 : ℝ)) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x => (u x) ^ 2) ?_ hu.1.integrable_sq ?_ ?_
    · intro k
      exact aestronglyMeasurable_sq_sub (hmem_k k).1 hpos_L2
    · intro k
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rcases le_or_gt (u x) 0 with hle | hgt
      · rw [τ_zero_of_nonpos (hηk_pos k) hle, max_eq_left hle, sub_self, zero_pow two_ne_zero]
        exact sq_nonneg _
      · rw [max_eq_right hgt.le]
        have h1 : 0 ≤ τ (ηk k) (u x) := mul_nonneg hgt.le (Real.smoothTransition.nonneg _)
        have h2 : τ (ηk k) (u x) ≤ u x := by
          unfold τ
          calc u x * Real.smoothTransition (u x / ηk k) ≤ u x * 1 :=
                mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hgt.le
            _ = u x := mul_one _
        nlinarith
    · refine Eventually.of_forall fun x => ?_
      rcases le_or_gt (u x) 0 with hle | hgt
      · refine tendsto_const_nhds.congr (fun k => ?_)
        rw [τ_zero_of_nonpos (hηk_pos k) hle, max_eq_left hle, sub_self, zero_pow two_ne_zero]
      · refine tendsto_const_nhds.congr' ?_
        have hev : ∀ᶠ k : ℕ in atTop, ηk k ≤ u x :=
          (tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2 (u x) hgt |>.mono (fun _ h => h.le)
        filter_upwards [hev] with k hk
        rw [τ_eq_id_of_ge (hηk_pos k) hk, max_eq_right hgt.le, sub_self, zero_pow two_ne_zero]
  have hlim_g : ∀ i : Fin N,
      Tendsto (fun k => ∫ x, (deriv (τ (ηk k)) (u x) * gu i x -
        (if 0 < u x then gu i x else 0)) ^ 2) atTop (𝓝 0) := by
    intro i
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _x : EN N, (0 : ℝ)) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x => (Cτ + 1) ^ 2 * (gu i x) ^ 2) ?_
      ((hu.2.1 i).1.integrable_sq.const_mul _) ?_ ?_
    · intro k
      exact aestronglyMeasurable_sq_sub ((hmem_k k).2.1 i).1 (hgrad_L2 i)
    · intro k
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hfactor : deriv (τ (ηk k)) (u x) * gu i x - (if 0 < u x then gu i x else 0) =
          (deriv (τ (ηk k)) (u x) - (if 0 < u x then 1 else 0)) * gu i x := by
        split_ifs <;> ring
      rw [hfactor, mul_pow]
      have hbd : |deriv (τ (ηk k)) (u x) - (if 0 < u x then (1 : ℝ) else 0)| ≤ Cτ + 1 := by
        refine (abs_sub _ _).trans ?_
        have h1 := hCτ_bd (ηk k) (hηk_pos k) (u x)
        have h2 : |(if 0 < u x then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        linarith
      have hsq : (deriv (τ (ηk k)) (u x) - (if 0 < u x then (1 : ℝ) else 0)) ^ 2 ≤ (Cτ + 1) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      rcases le_or_gt (u x) 0 with hle | hgt
      · refine tendsto_const_nhds.congr (fun k => ?_)
        have hd0 : deriv (τ (ηk k)) (u x) = 0 := by
          rw [deriv_τ_eq (hηk_pos k),
            Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hle (hηk_pos k).le),
            zero_add]
          by_cases h0 : u x = 0
          · simp [h0]
          · have hlt : u x / ηk k < 0 := div_neg_of_neg_of_pos (lt_of_le_of_ne hle h0) (hηk_pos k)
            have hev : Real.smoothTransition =ᶠ[𝓝 (u x / ηk k)] fun _ => (0 : ℝ) := by
              filter_upwards [Iio_mem_nhds hlt] with y hy; exact Real.smoothTransition.zero_of_nonpos hy.le
            rw [hev.deriv_eq, deriv_const, mul_zero]
        rw [hd0, if_neg (not_lt.mpr hle)]
        simp
      · refine tendsto_const_nhds.congr' ?_
        have hev : ∀ᶠ k : ℕ in atTop, ηk k < u x :=
          (tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2 (u x) hgt
        filter_upwards [hev] with k hk
        have hd1 : deriv (τ (ηk k)) (u x) = 1 := by
          have hev_τ : τ (ηk k) =ᶠ[𝓝 (u x)] id := by
            filter_upwards [Ioi_mem_nhds hk] with y hy
            exact τ_eq_id_of_ge (hηk_pos k) hy.le
          rw [hev_τ.deriv_eq, deriv_id]
        rw [hd1, if_pos hgt, one_mul, sub_self, zero_pow two_ne_zero]
  refine inH01RN_of_limit hpos_L2 hgrad_L2 fun ε hε => ?_
  have hev_u : ∀ᶠ k in atTop, ∫ x, (τ (ηk k) (u x) - max 0 (u x)) ^ 2 < ε :=
    (tendsto_order.mp hlim_u).2 ε hε
  have hev_g : ∀ᶠ k in atTop, ∀ i : Fin N,
      ∫ x, (deriv (τ (ηk k)) (u x) * gu i x - (if 0 < u x then gu i x else 0)) ^ 2 < ε :=
    eventually_all.mpr (fun i => (tendsto_order.mp (hlim_g i)).2 ε hε)
  obtain ⟨k, hk1, hk2⟩ := (hev_u.and hev_g).exists
  exact ⟨_, _, hmem_k k, hk1, hk2⟩

/-- Clamp `min 1 (max 0 u)` in `H₀¹(ℝ^N)` via `κ η t = τ η t - τ η (t - 1)`. -/
private lemma inH01RN_clamp01 {N : ℕ} {u : EN N → ℝ} {gu : Fin N → EN N → ℝ} (hu : InH01RN u gu) :
    InH01RN (fun x => min 1 (max 0 (u x))) (fun i x => if 0 < u x ∧ u x ≤ 1 then gu i x else 0) := by
  obtain ⟨Cτ, _, hCτ_pos, _, hCτ_bd, _⟩ := deriv_τ_bounds zero_lt_one
  have hcl_L2 : MemLp (fun x => min 1 (max 0 (u x))) 2 volume := by
    have hm : AEStronglyMeasurable (fun x => min 1 (max 0 (u x))) volume :=
      (continuous_const.min (continuous_const.max continuous_id)).comp_aestronglyMeasurable
        hu.1.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    refine Integrable.mono' hu.1.integrable_sq (hm.pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases le_or_gt (u x) 0 with hle | hgt
    · rw [max_eq_left hle, min_eq_right zero_le_one, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [max_eq_right hgt.le]
      have hle2 : min 1 (u x) ≤ u x := min_le_right _ _
      have hnn : 0 ≤ min 1 (u x) := le_min zero_le_one hgt.le
      nlinarith
  have hgrad_L2 : ∀ i : Fin N, MemLp (fun x => if 0 < u x ∧ u x ≤ 1 then gu i x else 0) 2 volume := by
    intro i
    have hset : NullMeasurableSet {x | 0 < u x ∧ u x ≤ 1} volume :=
      (hu.1.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi).inter
        (hu.1.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage measurableSet_Iic)
    have heq : (fun x => if 0 < u x ∧ u x ≤ 1 then gu i x else 0) =
        {x | 0 < u x ∧ u x ≤ 1}.indicator (gu i) := by ext x; simp [Set.indicator]
    have hm : AEStronglyMeasurable (fun x => if 0 < u x ∧ u x ≤ 1 then gu i x else 0) volume := by
      rw [heq]; exact (hu.2.1 i).1.aestronglyMeasurable.indicator₀ hset
    rw [memLp_two_iff_integrable_sq hm]
    refine Integrable.mono' (hu.2.1 i).1.integrable_sq (hm.pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  set ηk : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  have hηk_pos : ∀ k, 0 < ηk k := fun k => by positivity
  set κ : ℕ → ℝ → ℝ := fun k t => τ (ηk k) t - τ (ηk k) (t - 1)
  have hderiv_κ : ∀ k t, deriv (κ k) t = deriv (τ (ηk k)) t - deriv (τ (ηk k)) (t - 1) := by
    intro k t
    have h1 := ((contDiff_τ (ηk k)).differentiable (by simp) t).hasDerivAt
    have h2 := ((contDiff_τ (ηk k)).differentiable (by simp) (t - 1)).hasDerivAt.comp t
      ((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ)))
    change deriv (τ (ηk k) - τ (ηk k) ∘ (id - fun _ => (1 : ℝ))) t = _
    simpa using (h1.sub h2).deriv
  have hmem_k : ∀ k, InH01RN (fun x => κ k (u x)) (fun i x => deriv (κ k) (u x) * gu i x) := by
    intro k
    obtain ⟨Cτ', Mη, hCτ', hMη, hbd1, hbd2⟩ := deriv_τ_bounds (hηk_pos k)
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (κ k) :=
      (contDiff_τ (ηk k)).sub ((contDiff_τ (ηk k)).comp (contDiff_id.sub contDiff_const))
    have h0 : κ k 0 = 0 := by
      simp only [κ, zero_sub]
      rw [τ_zero_of_nonpos (hηk_pos k) le_rfl, τ_zero_of_nonpos (hηk_pos k) (by norm_num), sub_self]
    refine inH01RN_comp_smooth hu hsm h0 (M := max (2 * Cτ') (2 * Mη)) (by positivity) ?_ ?_
    · intro t
      rw [hderiv_κ k t]
      exact ((abs_sub _ _).trans (by linarith [hbd1 (ηk k) (hηk_pos k) t, hbd1 (ηk k) (hηk_pos k) (t - 1)])).trans
        (le_max_left _ _)
    · intro t
      have heq : deriv (κ k) = fun s => deriv (τ (ηk k)) s - deriv (τ (ηk k)) (s - 1) :=
        funext (hderiv_κ k)
      rw [heq]
      have hd1 := ((contDiff_deriv_infty (contDiff_τ (ηk k))).differentiable (by simp) t).hasDerivAt
      have hd2 := ((contDiff_deriv_infty (contDiff_τ (ηk k))).differentiable (by simp) (t - 1)).hasDerivAt.comp t
        ((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ)))
      have hdd : deriv (fun s => deriv (τ (ηk k)) s - deriv (τ (ηk k)) (s - 1)) t =
          deriv (deriv (τ (ηk k))) t - deriv (deriv (τ (ηk k))) (t - 1) := by
        change deriv (deriv (τ (ηk k)) - deriv (τ (ηk k)) ∘ (id - fun _ => (1 : ℝ))) t = _
        simpa using (hd1.sub hd2).deriv
      rw [hdd]
      exact ((abs_sub _ _).trans (by linarith [hbd2 t, hbd2 (t - 1)])).trans (le_max_right _ _)
  have hlim_u : Tendsto (fun k => ∫ x, (κ k (u x) - min 1 (max 0 (u x))) ^ 2) atTop (𝓝 0) := by
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _x : EN N, (0 : ℝ)) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x => 4 * (u x) ^ 2) ?_
      (hu.1.integrable_sq.const_mul 4) ?_ ?_
    · intro k
      exact aestronglyMeasurable_sq_sub (hmem_k k).1 hcl_L2
    · intro k
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hκ_bd : |κ k (u x)| ≤ |u x| := by
        rcases le_or_gt (u x) 0 with hle | hgt
        · have hκ0 : κ k (u x) = 0 := by
            simp only [κ]
            rw [τ_zero_of_nonpos (hηk_pos k) hle, τ_zero_of_nonpos (hηk_pos k) (by linarith), sub_self]
          rw [hκ0, abs_zero]; exact abs_nonneg _
        · have h1 : 0 ≤ τ (ηk k) (u x) := mul_nonneg hgt.le (Real.smoothTransition.nonneg _)
          have h2 : τ (ηk k) (u x) ≤ u x := by
            unfold τ
            calc u x * Real.smoothTransition (u x / ηk k) ≤ u x * 1 :=
                  mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hgt.le
              _ = u x := mul_one _
          have h3 : 0 ≤ τ (ηk k) (u x - 1) := by
            rcases le_or_gt (u x - 1) 0 with hle1 | hgt1
            · rw [τ_zero_of_nonpos (hηk_pos k) hle1]
            · exact mul_nonneg hgt1.le (Real.smoothTransition.nonneg _)
          have h4 : τ (ηk k) (u x - 1) ≤ u x := by
            rcases le_or_gt (u x - 1) 0 with hle1 | hgt1
            · rw [τ_zero_of_nonpos (hηk_pos k) hle1]; exact hgt.le
            · unfold τ
              calc (u x - 1) * Real.smoothTransition ((u x - 1) / ηk k) ≤ (u x - 1) * 1 :=
                    mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hgt1.le
                _ ≤ u x := by linarith
          rw [abs_of_pos hgt, abs_le]
          exact ⟨by linarith, by linarith⟩
      have hcl_bd : |min 1 (max 0 (u x))| ≤ |u x| := by
        rcases le_or_gt (u x) 0 with hle | hgt
        · rw [max_eq_left hle, min_eq_right zero_le_one, abs_zero]; exact abs_nonneg _
        · rw [max_eq_right hgt.le, abs_of_nonneg (le_min zero_le_one hgt.le), abs_of_pos hgt]
          exact min_le_right _ _
      have hdiff : |κ k (u x) - min 1 (max 0 (u x))| ≤ 2 * |u x| :=
        (abs_sub _ _).trans (by linarith)
      rw [← sq_abs]
      calc |κ k (u x) - min 1 (max 0 (u x))| ^ 2 ≤ (2 * |u x|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        _ = 4 * (u x) ^ 2 := by rw [mul_pow, sq_abs]; ring
    · refine Eventually.of_forall fun x => ?_
      have h1 : Tendsto (fun k => τ (ηk k) (u x)) atTop (𝓝 (max 0 (u x))) := by
        rcases le_or_gt (u x) 0 with hle | hgt
        · refine tendsto_const_nhds.congr (fun k => ?_)
          rw [max_eq_left hle, τ_zero_of_nonpos (hηk_pos k) hle]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [(tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2 (u x) hgt] with k hk
          rw [τ_eq_id_of_ge (hηk_pos k) hk.le, max_eq_right hgt.le]
      have h2 : Tendsto (fun k => τ (ηk k) (u x - 1)) atTop (𝓝 (max 0 (u x - 1))) := by
        rcases le_or_gt (u x - 1) 0 with hle | hgt
        · refine tendsto_const_nhds.congr (fun k => ?_)
          rw [max_eq_left hle, τ_zero_of_nonpos (hηk_pos k) hle]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [(tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2 (u x - 1) hgt] with k hk
          rw [τ_eq_id_of_ge (hηk_pos k) hk.le, max_eq_right hgt.le]
      have hmin_eq : max 0 (u x) - max 0 (u x - 1) = min 1 (max 0 (u x)) := by
        rcases le_or_gt (u x) 0 with hle | hgt
        · rw [max_eq_left hle, max_eq_left (by linarith), min_eq_right zero_le_one, sub_self]
        · rw [max_eq_right hgt.le]
          rcases le_or_gt (u x) 1 with hle1 | hgt1
          · rw [max_eq_left (by linarith), min_eq_right hle1, sub_zero]
          · rw [max_eq_right (by linarith), min_eq_left hgt1.le]; ring
      simpa [κ, hmin_eq] using ((h1.sub h2).sub (tendsto_const_nhds (x := min 1 (max 0 (u x))))).pow 2
  have hlim_g : ∀ i : Fin N,
      Tendsto (fun k => ∫ x, (deriv (κ k) (u x) * gu i x -
        (if 0 < u x ∧ u x ≤ 1 then gu i x else 0)) ^ 2) atTop (𝓝 0) := by
    intro i
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _x : EN N, (0 : ℝ)) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * Cτ + 1) ^ 2 * (gu i x) ^ 2) ?_
      ((hu.2.1 i).1.integrable_sq.const_mul _) ?_ ?_
    · intro k
      exact aestronglyMeasurable_sq_sub ((hmem_k k).2.1 i).1 (hgrad_L2 i)
    · intro k
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hfactor : deriv (κ k) (u x) * gu i x - (if 0 < u x ∧ u x ≤ 1 then gu i x else 0) =
          (deriv (κ k) (u x) - (if 0 < u x ∧ u x ≤ 1 then 1 else 0)) * gu i x := by
        split_ifs <;> ring
      rw [hfactor, mul_pow]
      have hbd : |deriv (κ k) (u x) - (if 0 < u x ∧ u x ≤ 1 then (1 : ℝ) else 0)| ≤ 2 * Cτ + 1 := by
        refine (abs_sub _ _).trans ?_
        rw [hderiv_κ k (u x)]
        have h1 : |deriv (τ (ηk k)) (u x) - deriv (τ (ηk k)) (u x - 1)| ≤ 2 * Cτ :=
          (abs_sub _ _).trans (by linarith [hCτ_bd (ηk k) (hηk_pos k) (u x), hCτ_bd (ηk k) (hηk_pos k) (u x - 1)])
        have h2 : |(if 0 < u x ∧ u x ≤ 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        linarith
      have hsq : (deriv (κ k) (u x) - (if 0 < u x ∧ u x ≤ 1 then (1 : ℝ) else 0)) ^ 2 ≤ (2 * Cτ + 1) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      have hd_lim : ∀ s : ℝ, Tendsto (fun k => deriv (τ (ηk k)) s) atTop (𝓝 (if 0 < s then (1 : ℝ) else 0)) := by
        intro s
        rcases le_or_gt s 0 with hle | hgt
        · rw [if_neg (not_lt.mpr hle)]
          refine tendsto_const_nhds.congr (fun k => Eq.symm ?_)
          rw [deriv_τ_eq (hηk_pos k),
            Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hle (hηk_pos k).le),
            zero_add]
          by_cases h0 : s = 0
          · simp [h0]
          · have hlt : s / ηk k < 0 := div_neg_of_neg_of_pos (lt_of_le_of_ne hle h0) (hηk_pos k)
            have hev : Real.smoothTransition =ᶠ[𝓝 (s / ηk k)] fun _ => (0 : ℝ) := by
              filter_upwards [Iio_mem_nhds hlt] with y hy; exact Real.smoothTransition.zero_of_nonpos hy.le
            rw [hev.deriv_eq, deriv_const, mul_zero]
        · rw [if_pos hgt]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [(tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2 s hgt] with k hk
          have hev_τ : τ (ηk k) =ᶠ[𝓝 s] id := by
            filter_upwards [Ioi_mem_nhds hk] with y hy; exact τ_eq_id_of_ge (hηk_pos k) hy.le
          rw [hev_τ.deriv_eq, deriv_id]
      have hκ_lim : Tendsto (fun k => deriv (κ k) (u x)) atTop
          (𝓝 (if 0 < u x ∧ u x ≤ 1 then (1 : ℝ) else 0)) := by
        have hdiff : (if 0 < u x then (1 : ℝ) else 0) - (if 0 < u x - 1 then (1 : ℝ) else 0) =
            (if 0 < u x ∧ u x ≤ 1 then (1 : ℝ) else 0) := by
          by_cases h1 : 0 < u x <;> by_cases h2 : u x ≤ 1
          · simp [h1, h2, show ¬ (0 < u x - 1) by linarith]
          · simp [h1, h2, show 0 < u x - 1 by linarith]
          · simp [h1, show ¬ (0 < u x - 1) by linarith]
          · simp [h1, show ¬ (0 < u x - 1) by linarith]
        simp_rw [hderiv_κ]
        rw [← hdiff]
        exact (hd_lim (u x)).sub (hd_lim (u x - 1))
      have hlim_prod := (hκ_lim.mul (tendsto_const_nhds (x := gu i x))).sub
        (tendsto_const_nhds (x := if 0 < u x ∧ u x ≤ 1 then gu i x else 0))
      have heq0 : (if 0 < u x ∧ u x ≤ 1 then (1 : ℝ) else 0) * gu i x -
          (if 0 < u x ∧ u x ≤ 1 then gu i x else 0) = 0 := by split_ifs <;> ring
      simpa [heq0] using hlim_prod.pow 2
  refine inH01RN_of_limit hcl_L2 hgrad_L2 fun ε hε => ?_
  have hev_u : ∀ᶠ k in atTop, ∫ x, (κ k (u x) - min 1 (max 0 (u x))) ^ 2 < ε :=
    (tendsto_order.mp hlim_u).2 ε hε
  have hev_g : ∀ᶠ k in atTop, ∀ i : Fin N,
      ∫ x, (deriv (κ k) (u x) * gu i x - (if 0 < u x ∧ u x ≤ 1 then gu i x else 0)) ^ 2 < ε :=
    eventually_all.mpr (fun i => (tendsto_order.mp (hlim_g i)).2 ε hε)
  obtain ⟨k, hk1, hk2⟩ := (hev_u.and hev_g).exists
  exact ⟨_, _, hmem_k k, hk1, hk2⟩

/-- Gradient vanishes a.e. on the zero set `{u = 0}`. -/
private lemma grad_ae_zero_of_zero {N : ℕ} {u : EN N → ℝ} {gu : Fin N → EN N → ℝ}
    (hu : InH01RN u gu) (i : Fin N) :
    ∀ᵐ x ∂volume, u x = 0 → gu i x = 0 := by
  have hpos := inH01RN_posPart hu
  have hneg := inH01RN_posPart (inH01RN_neg hu)
  have hsub := inH01RN_sub hpos hneg
  have hu_eq : (fun x => max 0 (u x) - max 0 (-u x)) = u := by
    ext x
    rcases le_or_gt (u x) 0 with hle | hgt
    · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hgt.le, max_eq_left (by linarith)]; ring
  rw [hu_eq] at hsub
  filter_upwards [grad_unique_ae hu hsub i] with x hx hu0
  rw [hx, hu0]
  simp

/-- Smooth compactly supported cutoff `γ M` equal to `id` on `[-(M+1), M+1]` for bounded approximation. -/
private noncomputable def γCut (M t : ℝ) : ℝ :=
  t * (1 - Real.smoothTransition (t ^ 2 - (M + 1) ^ 2))

private lemma exists_bounded_smooth_approx {N : ℕ} {u : EN N → ℝ} {gu : Fin N → EN N → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hu : InH01RN u gu) (hbd : ∀ᵐ x ∂volume, |u x| ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∃ φ : EN N → ℝ, IsSmoothCompact φ ∧
      (∀ x, |φ x| ≤ B) ∧ (∫ x, (φ x - u x) ^ 2) < ε ∧
      ∀ i : Fin N, (∫ x, (partialDeriv i φ x - gu i x) ^ 2) < ε := by
  set R0 : ℝ := M + 2
  have hR0 : 0 < R0 := by positivity
  have hγ_sm : ContDiff ℝ (⊤ : ℕ∞) (γCut M) :=
    contDiff_id.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.pow 2).sub contDiff_const)))
  have hγ_zero_out : ∀ t : ℝ, R0 ≤ |t| → γCut M t = 0 := by
    intro t ht
    unfold γCut
    have hge : 1 ≤ t ^ 2 - (M + 1) ^ 2 := by
      have hsq : R0 ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ hR0.le ht 2
      nlinarith
    rw [Real.smoothTransition.one_of_one_le hge, sub_self, mul_zero]
  have hγ_id_in : ∀ t : ℝ, |t| ≤ M + 1 → γCut M t = t := by
    intro t ht
    unfold γCut
    have hle : t ^ 2 - (M + 1) ^ 2 ≤ 0 := by
      have hsq : t ^ 2 ≤ (M + 1) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero, mul_one]
  have hγ_bd : ∀ t : ℝ, |γCut M t| ≤ R0 := by
    intro t
    by_cases ht : |t| ≤ R0
    · unfold γCut
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
      calc |t| * (1 - Real.smoothTransition (t ^ 2 - (M + 1) ^ 2)) ≤ |t| * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [Real.smoothTransition.nonneg (t ^ 2 - (M + 1) ^ 2)]) (abs_nonneg _)
        _ ≤ R0 := by linarith
    · push Not at ht
      rw [hγ_zero_out t ht.le, abs_zero]; exact hR0.le
  have hdγ_zero_out : ∀ t : ℝ, R0 < |t| → deriv (γCut M) t = 0 ∧ deriv (deriv (γCut M)) t = 0 := by
    intro t ht
    have hopen : IsOpen {s : ℝ | R0 < |s|} := isOpen_lt continuous_const continuous_abs
    have hev : γCut M =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds ht] with s hs; exact hγ_zero_out s hs.le
    have hevd : deriv (γCut M) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      have hs_ev : γCut M =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hs] with r hr; exact hγ_zero_out r hr.le
      rw [hs_ev.deriv_eq, deriv_const]
    exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hevd.deriv_eq, deriv_const]⟩
  obtain ⟨D1, hD1⟩ := (isCompact_Icc (a := -R0) (b := R0)).exists_bound_of_continuousOn
    (contDiff_deriv_infty hγ_sm).continuous.continuousOn
  obtain ⟨D2, hD2⟩ := (isCompact_Icc (a := -R0) (b := R0)).exists_bound_of_continuousOn
    (contDiff_deriv_infty (contDiff_deriv_infty hγ_sm)).continuous.continuousOn
  set D := max 1 (max D1 D2)
  have hD_pos : 0 < D := by positivity
  have hd1_bd : ∀ t : ℝ, |deriv (γCut M) t| ≤ D := by
    intro t
    by_cases ht : |t| ≤ R0
    · exact (Real.norm_eq_abs _ ▸ hD1 t (abs_le.mp ht)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · push Not at ht; rw [(hdγ_zero_out t ht).1, abs_zero]; positivity
  have hd2_bd : ∀ t : ℝ, |deriv (deriv (γCut M)) t| ≤ D := by
    intro t
    by_cases ht : |t| ≤ R0
    · exact (Real.norm_eq_abs _ ▸ hD2 t (abs_le.mp ht)).trans ((le_max_right _ _).trans (le_max_right _ _))
    · push Not at ht; rw [(hdγ_zero_out t ht).2, abs_zero]; positivity
  have hγ_ae : (fun x => γCut M (u x)) =ᵐ[volume] u := by
    filter_upwards [hbd] with x hx
    exact hγ_id_in (u x) (by linarith)
  have hdγ_ae : ∀ i : Fin N, (fun x => deriv (γCut M) (u x) * gu i x) =ᵐ[volume] gu i := by
    intro i
    filter_upwards [hbd] with x hx
    have hlt : |u x| < M + 1 := by linarith
    have hev : γCut M =ᶠ[𝓝 (u x)] id := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with s hs
      exact hγ_id_in s hs.le
    rw [hev.deriv_eq, deriv_id, one_mul]
  have hγ0 : γCut M 0 = 0 := by simp [γCut]
  have happrox := (inH01RN_comp_smooth_with_approx hu hγ_sm hγ0 hD_pos hd1_bd hd2_bd).2
  refine ⟨R0, hR0.le, fun ε hε => ?_⟩
  obtain ⟨φ, hφ, hφ_u, hφ_g⟩ := happrox ε hε
  refine ⟨fun x => γCut M (φ x), ⟨hγ_sm.comp hφ.1, hφ.2.comp_left hγ0⟩,
    fun x => hγ_bd (φ x), ?_, fun i => ?_⟩
  · have heq : ∫ x, (γCut M (φ x) - u x) ^ 2 = ∫ x, (γCut M (φ x) - γCut M (u x)) ^ 2 := by
      refine integral_congr_ae (hγ_ae.mono fun x hx => ?_)
      dsimp only at hx ⊢; rw [hx]
    rwa [heq]
  · have heq : ∫ x, (partialDeriv i (fun y => γCut M (φ y)) x - gu i x) ^ 2 =
        ∫ x, (partialDeriv i (fun y => γCut M (φ y)) x - deriv (γCut M) (u x) * gu i x) ^ 2 := by
      refine integral_congr_ae ((hdγ_ae i).mono fun x hx => ?_)
      dsimp only at hx ⊢; rw [hx]
    rw [heq]; exact hφ_g i

/-- Product rule for bounded `H₀¹(ℝ^N)` functions. -/
private lemma inH01RN_mul_bounded {N : ℕ} {f g : EN N → ℝ} {gf gg : Fin N → EN N → ℝ}
    {M1 M2 : ℝ} (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hf : InH01RN f gf) (hg : InH01RN g gg)
    (hf_bd : ∀ᵐ x ∂volume, |f x| ≤ M1) (hg_bd : ∀ᵐ x ∂volume, |g x| ≤ M2) :
    InH01RN (fun x => f x * g x) (fun i x => f x * gg i x + g x * gf i x) := by
  have hfg_L2 : MemLp (fun x => f x * g x) 2 volume := by
    have hm : AEStronglyMeasurable (fun x => f x * g x) volume :=
      hf.1.aestronglyMeasurable.mul hg.1.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    refine Integrable.mono' (hg.1.integrable_sq.const_mul (M1 ^ 2)) (hm.pow 2) ?_
    filter_upwards [hf_bd] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    have hsq : (f x) ^ 2 ≤ M1 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hgrad_L2 : ∀ i : Fin N, MemLp (fun x => f x * gg i x + g x * gf i x) 2 volume := by
    intro i
    have h1 : MemLp (fun x => f x * gg i x) 2 volume := by
      have hm : AEStronglyMeasurable (fun x => f x * gg i x) volume :=
        hf.1.aestronglyMeasurable.mul (hg.2.1 i).1.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq hm]
      refine Integrable.mono' ((hg.2.1 i).1.integrable_sq.const_mul (M1 ^ 2)) (hm.pow 2) ?_
      filter_upwards [hf_bd] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      have hsq : (f x) ^ 2 ≤ M1 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have h2 : MemLp (fun x => g x * gf i x) 2 volume := by
      have hm : AEStronglyMeasurable (fun x => g x * gf i x) volume :=
        hg.1.aestronglyMeasurable.mul (hf.2.1 i).1.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq hm]
      refine Integrable.mono' ((hf.2.1 i).1.integrable_sq.const_mul (M2 ^ 2)) (hm.pow 2) ?_
      filter_upwards [hg_bd] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      have hsq : (g x) ^ 2 ≤ M2 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    exact h1.add h2
  obtain ⟨B1, hB1, happrox1⟩ := exists_bounded_smooth_approx hM1 hf hf_bd
  obtain ⟨B2, hB2, happrox2⟩ := exists_bounded_smooth_approx hM2 hg hg_bd
  have hex1 : ∀ k : ℕ, ∃ φ : EN N → ℝ, IsSmoothCompact φ ∧ (∀ x, |φ x| ≤ B1) ∧
      (∫ x, (φ x - f x) ^ 2) < 1 / (k + 1 : ℝ) ∧
      ∀ i : Fin N, (∫ x, (partialDeriv i φ x - gf i x) ^ 2) < 1 / (k + 1 : ℝ) :=
    fun k => happrox1 (1 / (k + 1 : ℝ)) (by positivity)
  have hex2 : ∀ k : ℕ, ∃ ψ : EN N → ℝ, IsSmoothCompact ψ ∧ (∀ x, |ψ x| ≤ B2) ∧
      (∫ x, (ψ x - g x) ^ 2) < 1 / (k + 1 : ℝ) ∧
      ∀ i : Fin N, (∫ x, (partialDeriv i ψ x - gg i x) ^ 2) < 1 / (k + 1 : ℝ) :=
    fun k => happrox2 (1 / (k + 1 : ℝ)) (by positivity)
  choose φ hφ hφ_bd hφ_u hφ_g using hex1
  choose ψ hψ hψ_bd hψ_u hψ_g using hex2
  have hlim_φ : Tendsto (fun k => ∫ x, (φ k x - f x) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => (hφ_u k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_ψ : Tendsto (fun k => ∫ x, (ψ k x - g x) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => (hψ_u k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_dφ : ∀ i, Tendsto (fun k => ∫ x, (partialDeriv i (φ k) x - gf i x) ^ 2) atTop (𝓝 0) :=
    fun i => squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => (hφ_g k i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_dψ : ∀ i, Tendsto (fun k => ∫ x, (partialDeriv i (ψ k) x - gg i x) ^ 2) atTop (𝓝 0) :=
    fun i => squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => (hψ_g k i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_prod : Tendsto (fun k => ∫ x, (φ k x * ψ k x - f x * g x) ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k => (2 * B1 ^ 2 * ∫ x, (ψ k x - g x) ^ 2) +
        (2 * M2 ^ 2 * ∫ x, (φ k x - f x) ^ 2)) atTop (𝓝 0) := by
      simpa using (hlim_ψ.const_mul (2 * B1 ^ 2)).add (hlim_φ.const_mul (2 * M2 ^ 2))
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_) hupper
    have hsc : IsSmoothCompact (fun x => φ k x * ψ k x) := ⟨(hφ k).1.mul (hψ k).1, (hφ k).2.mul_right⟩
    have h1 := integrable_sq_sub (memLp_of_smoothCompact (hψ k)) hg.1
    have h2 := integrable_sq_sub (memLp_of_smoothCompact (hφ k)) hf.1
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (integrable_fun_const_mul (2 * B1 ^ 2) h1) (integrable_fun_const_mul (2 * M2 ^ 2) h2)]
    refine integral_mono_ae (integrable_sq_sub (memLp_of_smoothCompact hsc) hfg_L2)
      (integrable_fun_add (integrable_fun_const_mul (2 * B1 ^ 2) h1) (integrable_fun_const_mul (2 * M2 ^ 2) h2)) ?_
    filter_upwards [hg_bd] with x hxg
    have hsplit : φ k x * ψ k x - f x * g x = φ k x * (ψ k x - g x) + g x * (φ k x - f x) := by ring
    rw [hsplit]
    have hsq1 : (φ k x) ^ 2 ≤ B1 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd k x) 2
    have hsq2 : (g x) ^ 2 ≤ M2 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxg 2
    have hsq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by intro a b; nlinarith [sq_nonneg (a - b)]
    calc (φ k x * (ψ k x - g x) + g x * (φ k x - f x)) ^ 2
        ≤ 2 * ((φ k x) ^ 2 * (ψ k x - g x) ^ 2) + 2 * ((g x) ^ 2 * (φ k x - f x) ^ 2) := by
          have := hsq (φ k x * (ψ k x - g x)) (g x * (φ k x - f x)); linarith
      _ ≤ 2 * (B1 ^ 2 * (ψ k x - g x) ^ 2) + 2 * (M2 ^ 2 * (φ k x - f x) ^ 2) := by gcongr
      _ = 2 * B1 ^ 2 * (ψ k x - g x) ^ 2 + 2 * M2 ^ 2 * (φ k x - f x) ^ 2 := by ring
  have hlim_dprod : ∀ i : Fin N,
      Tendsto (fun k => ∫ x, (partialDeriv i (fun y => φ k y * ψ k y) x -
        (f x * gg i x + g x * gf i x)) ^ 2) atTop (𝓝 0) := by
    intro i
    have ht1 : Tendsto (fun k => ∫ x, ((φ k x - f x) * gg i x) ^ 2) atTop (𝓝 0) :=
      l2_mul_bounded_tendsto_zero (C := B1 + M1) (by positivity)
        (fun k => (hφ k).1.continuous.aestronglyMeasurable.sub hf.1.aestronglyMeasurable)
        (fun k => hf_bd.mono fun x hx => (abs_sub _ _).trans (by linarith [hφ_bd k x]))
        (fun k => ((memLp_of_smoothCompact (hφ k)).sub hf.1).integrable_sq)
        hlim_φ (hg.2.1 i).1
    have ht2 : Tendsto (fun k => ∫ x, ((ψ k x - g x) * gf i x) ^ 2) atTop (𝓝 0) :=
      l2_mul_bounded_tendsto_zero (C := B2 + M2) (by positivity)
        (fun k => (hψ k).1.continuous.aestronglyMeasurable.sub hg.1.aestronglyMeasurable)
        (fun k => hg_bd.mono fun x hx => (abs_sub _ _).trans (by linarith [hψ_bd k x]))
        (fun k => ((memLp_of_smoothCompact (hψ k)).sub hg.1).integrable_sq)
        hlim_ψ (hf.2.1 i).1
    have hupper : Tendsto (fun k =>
        (4 * B1 ^ 2 * ∫ x, (partialDeriv i (ψ k) x - gg i x) ^ 2) +
        (4 * ∫ x, ((φ k x - f x) * gg i x) ^ 2) +
        (4 * B2 ^ 2 * ∫ x, (partialDeriv i (φ k) x - gf i x) ^ 2) +
        (4 * ∫ x, ((ψ k x - g x) * gf i x) ^ 2)) atTop (𝓝 0) := by
      simpa using ((((hlim_dψ i).const_mul (4 * B1 ^ 2)).add (ht1.const_mul 4)).add
        ((hlim_dφ i).const_mul (4 * B2 ^ 2))).add (ht2.const_mul 4)
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_) hupper
    have hsc : IsSmoothCompact (fun y => φ k y * ψ k y) := ⟨(hφ k).1.mul (hψ k).1, (hφ k).2.mul_right⟩
    have hi1 : Integrable (fun x => (partialDeriv i (ψ k) x - gg i x) ^ 2) volume :=
      integrable_sq_sub (memLp_of_smoothCompact (isSmoothCompact_partialDeriv (hψ k))) (hg.2.1 i).1
    have hi2 : Integrable (fun x => ((φ k x - f x) * gg i x) ^ 2) volume := by
      have hm : AEStronglyMeasurable (fun x => (φ k x - f x) * gg i x) volume :=
        ((hφ k).1.continuous.aestronglyMeasurable.sub hf.1.aestronglyMeasurable).mul
          (hg.2.1 i).1.aestronglyMeasurable
      refine Integrable.mono' ((hg.2.1 i).1.integrable_sq.const_mul ((B1 + M1) ^ 2)) (hm.pow 2) ?_
      filter_upwards [hf_bd] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      have hsq : (φ k x - f x) ^ 2 ≤ (B1 + M1) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hφ_bd k x])) 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hi3 : Integrable (fun x => (partialDeriv i (φ k) x - gf i x) ^ 2) volume :=
      integrable_sq_sub (memLp_of_smoothCompact (isSmoothCompact_partialDeriv (hφ k))) (hf.2.1 i).1
    have hi4 : Integrable (fun x => ((ψ k x - g x) * gf i x) ^ 2) volume := by
      have hm : AEStronglyMeasurable (fun x => (ψ k x - g x) * gf i x) volume :=
        ((hψ k).1.continuous.aestronglyMeasurable.sub hg.1.aestronglyMeasurable).mul
          (hf.2.1 i).1.aestronglyMeasurable
      refine Integrable.mono' ((hf.2.1 i).1.integrable_sq.const_mul ((B2 + M2) ^ 2)) (hm.pow 2) ?_
      filter_upwards [hg_bd] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      have hsq : (ψ k x - g x) ^ 2 ≤ (B2 + M2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hψ_bd k x])) 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hm1 := integrable_fun_const_mul (4 * B1 ^ 2) hi1
    have hm2 := integrable_fun_const_mul 4 hi2
    have hm3 := integrable_fun_const_mul (4 * B2 ^ 2) hi3
    have hm4 := integrable_fun_const_mul 4 hi4
    have ha12 := integrable_fun_add hm1 hm2
    have ha123 := integrable_fun_add ha12 hm3
    have hdom_int := integrable_fun_add ha123 hm4
    have hdom_eq : ∫ x, (4 * B1 ^ 2 * (partialDeriv i (ψ k) x - gg i x) ^ 2 +
        4 * ((φ k x - f x) * gg i x) ^ 2 +
        4 * B2 ^ 2 * (partialDeriv i (φ k) x - gf i x) ^ 2 +
        4 * ((ψ k x - g x) * gf i x) ^ 2) =
        (4 * B1 ^ 2 * ∫ x, (partialDeriv i (ψ k) x - gg i x) ^ 2) +
        (4 * ∫ x, ((φ k x - f x) * gg i x) ^ 2) +
        (4 * B2 ^ 2 * ∫ x, (partialDeriv i (φ k) x - gf i x) ^ 2) +
        (4 * ∫ x, ((ψ k x - g x) * gf i x) ^ 2) := by
      rw [integral_add ha123 hm4, integral_add ha12 hm3, integral_add hm1 hm2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [← hdom_eq]
    refine integral_mono (integrable_sq_sub (memLp_of_smoothCompact (isSmoothCompact_partialDeriv hsc)) (hgrad_L2 i))
      hdom_int (fun x => ?_)
    rw [partialDeriv_mul ((hφ k).1.differentiable (by simp) x) ((hψ k).1.differentiable (by simp) x)]
    have hsplit : partialDeriv i (φ k) x * ψ k x + φ k x * partialDeriv i (ψ k) x -
        (f x * gg i x + g x * gf i x) =
        (φ k x * (partialDeriv i (ψ k) x - gg i x) + (φ k x - f x) * gg i x) +
        (ψ k x * (partialDeriv i (φ k) x - gf i x) + (ψ k x - g x) * gf i x) := by ring
    rw [hsplit]
    have hsq4 : ∀ a b c d : ℝ, ((a + b) + (c + d)) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 + 4 * d ^ 2 := by
      intro a b c d
      nlinarith [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg ((a + b) - (c + d))]
    have hsq1 : (φ k x) ^ 2 ≤ B1 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd k x) 2
    have hsq2 : (ψ k x) ^ 2 ≤ B2 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bd k x) 2
    calc ((φ k x * (partialDeriv i (ψ k) x - gg i x) + (φ k x - f x) * gg i x) +
          (ψ k x * (partialDeriv i (φ k) x - gf i x) + (ψ k x - g x) * gf i x)) ^ 2
        ≤ 4 * ((φ k x) ^ 2 * (partialDeriv i (ψ k) x - gg i x) ^ 2) +
          4 * ((φ k x - f x) * gg i x) ^ 2 +
          4 * ((ψ k x) ^ 2 * (partialDeriv i (φ k) x - gf i x) ^ 2) +
          4 * ((ψ k x - g x) * gf i x) ^ 2 := by
            have := hsq4 (φ k x * (partialDeriv i (ψ k) x - gg i x)) ((φ k x - f x) * gg i x)
              (ψ k x * (partialDeriv i (φ k) x - gf i x)) ((ψ k x - g x) * gf i x)
            linarith
      _ ≤ 4 * (B1 ^ 2 * (partialDeriv i (ψ k) x - gg i x) ^ 2) +
          4 * ((φ k x - f x) * gg i x) ^ 2 +
          4 * (B2 ^ 2 * (partialDeriv i (φ k) x - gf i x) ^ 2) +
          4 * ((ψ k x - g x) * gf i x) ^ 2 := by gcongr
      _ = _ := by ring
  refine inH01RN_of_approx hfg_L2 hgrad_L2 fun ε hε => ?_
  have hev_u : ∀ᶠ k in atTop, ∫ x, (φ k x * ψ k x - f x * g x) ^ 2 < ε :=
    (tendsto_order.mp hlim_prod).2 ε hε
  have hev_g : ∀ᶠ k in atTop, ∀ i : Fin N,
      ∫ x, (partialDeriv i (fun y => φ k y * ψ k y) x - (f x * gg i x + g x * gf i x)) ^ 2 < ε :=
    eventually_all.mpr (fun i => (tendsto_order.mp (hlim_dprod i)).2 ε hε)
  obtain ⟨k, hk1, hk2⟩ := (hev_u.and hev_g).exists
  exact ⟨fun x => φ k x * ψ k x, ⟨(hφ k).1.mul (hψ k).1, (hφ k).2.mul_right⟩, hk1, hk2⟩

/-- Poincaré inequality for any `v ∈ H₀¹(ℝ^N)` vanishing a.e. outside `B(x₀, R)`. -/
private lemma poincare_ball {N : ℕ} (hN : 1 ≤ N) {x₀ : EN N} {R : ℝ} (hR : 0 < R)
    {v : EN N → ℝ} {gv : Fin N → EN N → ℝ}
    (hv : InH01RN v gv) (hsupp : ∀ᵐ x ∂volume, x ∉ Metric.ball x₀ R → v x = 0) :
    ∫ x, (v x) ^ 2 ≤ (4 * R) ^ 2 * ∫ x, ∑ i : Fin N, (gv i x) ^ 2 := by
  set i0 : Fin N := ⟨0, hN⟩
  set χ : EN N → ℝ := fun x => 1 - Real.smoothTransition ((‖x - x₀‖ ^ 2 - R ^ 2) / (3 * R ^ 2))
  have hχ_sm : ContDiff ℝ (⊤ : ℕ∞) χ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _))
  have hχ_one : ∀ x : EN N, ‖x - x₀‖ ≤ R → χ x = 1 := by
    intro x hx
    have hle : (‖x - x₀‖ ^ 2 - R ^ 2) / (3 * R ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x - x₀)]) (by positivity)
    simp only [χ, Real.smoothTransition.zero_of_nonpos hle, sub_zero]
  have hχ_zero : ∀ x : EN N, 2 * R ≤ ‖x - x₀‖ → χ x = 0 := by
    intro x hx
    have hge : 1 ≤ (‖x - x₀‖ ^ 2 - R ^ 2) / (3 * R ^ 2) := by
      rw [one_le_div (by positivity)]
      nlinarith [norm_nonneg (x - x₀)]
    simp only [χ, Real.smoothTransition.one_of_one_le hge, sub_self]
  have hχ_bd : ∀ x : EN N, |χ x| ≤ 1 := by
    intro x
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    linarith [Real.smoothTransition.nonneg ((‖x - x₀‖ ^ 2 - R ^ 2) / (3 * R ^ 2))]
  have hχ_supp : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (2 * R)) ?_
    intro x hx
    by_contra hnot
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
    exact hx (hχ_zero x hnot.le)
  have hdχ_zero_in : ∀ x ∈ Metric.ball x₀ R, partialDeriv i0 χ x = 0 := by
    intro x hx
    have hev : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact hχ_one y hy.le
    rw [partialDeriv_congr_nhds hev]; exact partialDeriv_const
  obtain ⟨Mχ, hMχ⟩ := (isCompact_closedBall x₀ (2 * R)).exists_bound_of_continuousOn
    (contDiff_partialDeriv (i := i0) hχ_sm).continuous.continuousOn
  have hdχ_bd : ∀ x : EN N, |partialDeriv i0 χ x| ≤ max Mχ 1 := by
    intro x
    by_cases hx : x ∈ Metric.closedBall x₀ (2 * R)
    · exact (Real.norm_eq_abs _ ▸ hMχ x hx).trans (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
      have hev : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hx]
          with y hy
        exact hχ_zero y hy.le
      rw [partialDeriv_congr_nhds hev, partialDeriv_const, abs_zero]; positivity
  -- Approximate v by φ_k ∈ C_c^∞
  have hex : ∀ k : ℕ, ∃ φ : EN N → ℝ, IsSmoothCompact φ ∧
      (∫ x, (φ x - v x) ^ 2) < 1 / (k + 1 : ℝ) ∧
      ∀ i : Fin N, (∫ x, (partialDeriv i φ x - gv i x) ^ 2) < 1 / (k + 1 : ℝ) :=
    fun k => hv.2.2 (1 / (k + 1 : ℝ)) (by positivity)
  choose φ hφ hφ_v hφ_g using hex
  have hlim_v : Tendsto (fun k => ∫ x, (φ k x - v x) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => (hφ_v k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_g0 : Tendsto (fun k => ∫ x, (partialDeriv i0 (φ k) x - gv i0 x) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => (hφ_g k i0).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  -- For each k, apply poincare_smoothCompact_ball to ψ_k = χ * φ_k
  have hpoinc_k : ∀ k : ℕ,
      ∫ x, (χ x * φ k x) ^ 2 ≤ (4 * R) ^ 2 * ∫ x, (partialDeriv i0 (fun y => χ y * φ k y) x) ^ 2 := by
    intro k
    refine poincare_smoothCompact_ball hN (x₀ := x₀) hR ⟨hχ_sm.mul (hφ k).1, hχ_supp.mul_right⟩ ?_
    intro x hx; rw [hχ_zero x hx, zero_mul]
  -- Show ∫ (χ φ_k)^2 → ∫ v^2 and ∫ (∂_0 (χ φ_k))^2 → ∫ (χ gv_0)^2 ≤ ∫ (gv_0)^2
  have hχv_eq : (fun x => χ x * v x) =ᵐ[volume] v := by
    filter_upwards [hsupp] with x hx
    by_cases hmem : x ∈ Metric.ball x₀ R
    · rw [Metric.mem_ball, dist_eq_norm] at hmem
      rw [hχ_one x hmem.le, one_mul]
    · rw [hx hmem, mul_zero]
  have hdχv_zero : (fun x => partialDeriv i0 χ x * v x) =ᵐ[volume] 0 := by
    filter_upwards [hsupp] with x hx
    dsimp only [Pi.zero_apply]
    by_cases hmem : x ∈ Metric.ball x₀ R
    · rw [hdχ_zero_in x hmem, zero_mul]
    · rw [hx hmem, mul_zero]
  have hχφ_L2_conv : Tendsto (fun k => ∫ x, (χ x * φ k x - v x) ^ 2) atTop (𝓝 0) := by
    have heq : ∀ k, ∫ x, (χ x * φ k x - v x) ^ 2 = ∫ x, (χ x * (φ k x - v x)) ^ 2 := by
      intro k
      refine integral_congr_ae (hχv_eq.mono fun x hx => ?_)
      dsimp only at hx ⊢
      have : χ x * φ k x - v x = χ x * φ k x - χ x * v x := by rw [hx]
      rw [this]; ring
    simp_rw [heq]
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_) hlim_v
    have hL2 : MemLp (fun x => χ x * (φ k x - v x)) 2 volume := by
      have hm : AEStronglyMeasurable (fun x => χ x * (φ k x - v x)) volume :=
        hχ_sm.continuous.aestronglyMeasurable.mul
          ((hφ k).1.continuous.aestronglyMeasurable.sub hv.1.aestronglyMeasurable)
      rw [memLp_two_iff_integrable_sq hm]
      refine Integrable.mono' (integrable_sq_sub (memLp_of_smoothCompact (hφ k)) hv.1) (hm.pow 2)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      have h1 : (χ x) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hχ_bd x, abs_nonneg (χ x)]
      calc (χ x) ^ 2 * (φ k x - v x) ^ 2 ≤ 1 * (φ k x - v x) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (φ k x - v x) ^ 2 := one_mul _
    refine integral_mono hL2.integrable_sq (integrable_sq_sub (memLp_of_smoothCompact (hφ k)) hv.1) (fun x => ?_)
    rw [mul_pow]
    have h1 : (χ x) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hχ_bd x, abs_nonneg (χ x)]
    calc (χ x) ^ 2 * (φ k x - v x) ^ 2 ≤ 1 * (φ k x - v x) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (φ k x - v x) ^ 2 := one_mul _
  have hχg_L2 : MemLp (fun x => χ x * gv i0 x) 2 volume := by
    have hm : AEStronglyMeasurable (fun x => χ x * gv i0 x) volume :=
      hχ_sm.continuous.aestronglyMeasurable.mul (hv.2.1 i0).1.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    refine Integrable.mono' (hv.2.1 i0).1.integrable_sq (hm.pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    have h1 : (χ x) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hχ_bd x, abs_nonneg (χ x)]
    calc (χ x) ^ 2 * (gv i0 x) ^ 2 ≤ 1 * (gv i0 x) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (gv i0 x) ^ 2 := one_mul _
  have hdχφ_L2_conv : Tendsto (fun k => ∫ x, (partialDeriv i0 (fun y => χ y * φ k y) x -
      χ x * gv i0 x) ^ 2) atTop (𝓝 0) := by
    have heq : ∀ k, ∫ x, (partialDeriv i0 (fun y => χ y * φ k y) x - χ x * gv i0 x) ^ 2 =
        ∫ x, (χ x * (partialDeriv i0 (φ k) x - gv i0 x) + partialDeriv i0 χ x * (φ k x - v x)) ^ 2 := by
      intro k
      refine integral_congr_ae (hdχv_zero.mono fun x hx => ?_)
      dsimp only [Pi.zero_apply] at hx ⊢
      rw [partialDeriv_mul (hχ_sm.differentiable (by simp) x) ((hφ k).1.differentiable (by simp) x)]
      have h0 : partialDeriv i0 χ x * v x = 0 := hx
      have hring : partialDeriv i0 χ x * φ k x + χ x * partialDeriv i0 (φ k) x - χ x * gv i0 x =
          χ x * (partialDeriv i0 (φ k) x - gv i0 x) + partialDeriv i0 χ x * (φ k x - v x) +
          partialDeriv i0 χ x * v x := by ring
      rw [hring, h0, add_zero]
    simp_rw [heq]
    set Cχ := max Mχ 1
    have hupper : Tendsto (fun k => (2 * ∫ x, (partialDeriv i0 (φ k) x - gv i0 x) ^ 2) +
        (2 * Cχ ^ 2 * ∫ x, (φ k x - v x) ^ 2)) atTop (𝓝 0) := by
      simpa using (hlim_g0.const_mul 2).add (hlim_v.const_mul (2 * Cχ ^ 2))
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_) hupper
    have hsc : IsSmoothCompact (fun y => χ y * φ k y) := ⟨hχ_sm.mul (hφ k).1, hχ_supp.mul_right⟩
    have hlhs_int : Integrable (fun x => (χ x * (partialDeriv i0 (φ k) x - gv i0 x) +
        partialDeriv i0 χ x * (φ k x - v x)) ^ 2) volume := by
      have h1 : Integrable (fun x => (partialDeriv i0 (fun y => χ y * φ k y) x - χ x * gv i0 x) ^ 2) volume :=
        integrable_sq_sub (memLp_of_smoothCompact (isSmoothCompact_partialDeriv hsc)) hχg_L2
      refine h1.congr (hdχv_zero.mono fun x hx => ?_)
      dsimp only [Pi.zero_apply] at hx ⊢
      rw [partialDeriv_mul (hχ_sm.differentiable (by simp) x) ((hφ k).1.differentiable (by simp) x)]
      have h0 : partialDeriv i0 χ x * v x = 0 := hx
      have hring : partialDeriv i0 χ x * φ k x + χ x * partialDeriv i0 (φ k) x - χ x * gv i0 x =
          χ x * (partialDeriv i0 (φ k) x - gv i0 x) + partialDeriv i0 χ x * (φ k x - v x) +
          partialDeriv i0 χ x * v x := by ring
      rw [hring, h0, add_zero]
    have h1_int := integrable_sq_sub (memLp_of_smoothCompact (isSmoothCompact_partialDeriv (i := i0) (hφ k))) (hv.2.1 i0).1
    have h2_int := integrable_sq_sub (memLp_of_smoothCompact (hφ k)) hv.1
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (integrable_fun_const_mul 2 h1_int) (integrable_fun_const_mul (2 * Cχ ^ 2) h2_int)]
    refine integral_mono hlhs_int
      (integrable_fun_add (integrable_fun_const_mul 2 h1_int) (integrable_fun_const_mul (2 * Cχ ^ 2) h2_int)) (fun x => ?_)
    have hsq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by intro a b; nlinarith [sq_nonneg (a - b)]
    have hc1 : (χ x) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hχ_bd x, abs_nonneg (χ x)]
    have hc2 : (partialDeriv i0 χ x) ^ 2 ≤ Cχ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdχ_bd x) 2
    calc (χ x * (partialDeriv i0 (φ k) x - gv i0 x) + partialDeriv i0 χ x * (φ k x - v x)) ^ 2
        ≤ 2 * ((χ x) ^ 2 * (partialDeriv i0 (φ k) x - gv i0 x) ^ 2) +
          2 * ((partialDeriv i0 χ x) ^ 2 * (φ k x - v x) ^ 2) := by
            have := hsq (χ x * (partialDeriv i0 (φ k) x - gv i0 x)) (partialDeriv i0 χ x * (φ k x - v x))
            linarith
      _ ≤ 2 * (1 * (partialDeriv i0 (φ k) x - gv i0 x) ^ 2) +
          2 * (Cχ ^ 2 * (φ k x - v x) ^ 2) := by gcongr
      _ = 2 * (partialDeriv i0 (φ k) x - gv i0 x) ^ 2 + 2 * Cχ ^ 2 * (φ k x - v x) ^ 2 := by ring
  -- Pass to the limit using L² norm continuity: |‖a‖ - ‖b‖| ≤ ‖a - b‖
  have hnorm_lim : ∀ {f : ℕ → EN N → ℝ} {g : EN N → ℝ},
      (∀ k, MemLp (f k) 2 volume) → MemLp g 2 volume →
      Tendsto (fun k => ∫ x, (f k x - g x) ^ 2) atTop (𝓝 0) →
      Tendsto (fun k => ∫ x, (f k x) ^ 2) atTop (𝓝 (∫ x, (g x) ^ 2)) := by
    intro f g hf hg hlim
    have hsqrt : Tendsto (fun k => Real.sqrt (∫ x, (f k x) ^ 2)) atTop (𝓝 (Real.sqrt (∫ x, (g x) ^ 2))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (ε ^ 2) (sq_pos_of_pos hε))
      refine ⟨K, fun k hk => ?_⟩
      rw [Real.dist_eq]
      have h1 : Real.sqrt (∫ x, (f k x) ^ 2) = ‖(hf k).toLp (f k)‖ := by
        rw [← memLp_toLp_norm_sq (hf k), Real.sqrt_sq (norm_nonneg _)]
      have h2 : Real.sqrt (∫ x, (g x) ^ 2) = ‖hg.toLp g‖ := by
        rw [← memLp_toLp_norm_sq hg, Real.sqrt_sq (norm_nonneg _)]
      have h3 : ‖(hf k).toLp (f k) - hg.toLp g‖ = Real.sqrt (∫ x, (f k x - g x) ^ 2) := by
        have hsub : (hf k).toLp (f k) - hg.toLp g = (memLp_fun_sub (hf k) hg).toLp (fun x => f k x - g x) := by
          ext1
          filter_upwards [Lp.coeFn_sub ((hf k).toLp (f k)) (hg.toLp g),
            (hf k).coeFn_toLp, hg.coeFn_toLp, (memLp_fun_sub (hf k) hg).coeFn_toLp] with x h1 h2 h3 h4
          rw [h1, Pi.sub_apply, h2, h3, h4]
        rw [hsub, ← memLp_toLp_norm_sq (memLp_fun_sub (hf k) hg), Real.sqrt_sq (norm_nonneg _)]
      rw [h1, h2]
      calc |‖(hf k).toLp (f k)‖ - ‖hg.toLp g‖| ≤ ‖(hf k).toLp (f k) - hg.toLp g‖ := abs_norm_sub_norm_le _ _
        _ = Real.sqrt (∫ x, (f k x - g x) ^ 2) := h3
        _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (integral_nonneg (fun _ => sq_nonneg _)) (hK k hk)
        _ = ε := Real.sqrt_sq hε.le
    have hsq := hsqrt.pow 2
    simpa [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] using hsq
  have hlhs_lim : Tendsto (fun k => ∫ x, (χ x * φ k x) ^ 2) atTop (𝓝 (∫ x, (v x) ^ 2)) :=
    hnorm_lim (fun k => memLp_of_smoothCompact ⟨hχ_sm.mul (hφ k).1, hχ_supp.mul_right⟩) hv.1 hχφ_L2_conv
  have hrhs_lim : Tendsto (fun k => (4 * R) ^ 2 * ∫ x, (partialDeriv i0 (fun y => χ y * φ k y) x) ^ 2)
      atTop (𝓝 ((4 * R) ^ 2 * ∫ x, (χ x * gv i0 x) ^ 2)) :=
    (hnorm_lim (fun k => memLp_of_smoothCompact (isSmoothCompact_partialDeriv
      ⟨hχ_sm.mul (hφ k).1, hχ_supp.mul_right⟩)) hχg_L2 hdχφ_L2_conv).const_mul _
  have hle1 : ∫ x, (v x) ^ 2 ≤ (4 * R) ^ 2 * ∫ x, (χ x * gv i0 x) ^ 2 :=
    le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hpoinc_k)
  have hle2 : ∫ x, (χ x * gv i0 x) ^ 2 ≤ ∫ x, ∑ i : Fin N, (gv i x) ^ 2 := by
    have hsum_int : Integrable (fun x => ∑ i : Fin N, (gv i x) ^ 2) volume :=
      integrable_finsetSum Finset.univ (fun i _ => (hv.2.1 i).1.integrable_sq)
    refine integral_mono hχg_L2.integrable_sq hsum_int (fun x => ?_)
    have h1 : (χ x * gv i0 x) ^ 2 ≤ (gv i0 x) ^ 2 := by
      rw [mul_pow]
      have hc : (χ x) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hχ_bd x, abs_nonneg (χ x)]
      calc (χ x) ^ 2 * (gv i0 x) ^ 2 ≤ 1 * (gv i0 x) ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        _ = (gv i0 x) ^ 2 := one_mul _
    exact h1.trans (Finset.single_le_sum (f := fun i => (gv i x) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i0))
  exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (sq_nonneg _))

/-! ### Section 3: Capacity Properties, Open-Set Uniqueness, and Quasi-Continuous Representatives -/

private lemma cap_mono {N : ℕ} {E1 E2 : Set (EN N)} (h : E1 ⊆ E2) : cap E1 ≤ cap E2 := by
  refine sInf_le_sInf fun c hc => ?_
  rcases hc with ⟨u, gu, hu, ⟨U, hUo, hE2U, hge⟩, rfl⟩
  exact ⟨u, gu, hu, ⟨U, hUo, h.trans hE2U, hge⟩, rfl⟩

private lemma cap_le_of_competitor {N : ℕ} {E U : Set (EN N)} {u : EN N → ℝ}
    {gu : Fin N → EN N → ℝ} (hu : InH01RN u gu) (hUo : IsOpen U) (hEU : E ⊆ U)
    (hge : ∀ᵐ x ∂(volume.restrict U), 1 ≤ u x) :
    cap E ≤ ENNReal.ofReal (∫ x, (u x) ^ 2 + ∑ i : Fin N, (gu i x) ^ 2) :=
  sInf_le ⟨u, gu, hu, ⟨U, hUo, hEU, hge⟩, rfl⟩

private lemma exists_competitor_of_cap_lt {N : ℕ} {E : Set (EN N)} {ε : ℝ}
    (h : cap E < ENNReal.ofReal ε) :
    ∃ (u : EN N → ℝ) (gu : Fin N → EN N → ℝ) (U : Set (EN N)),
      InH01RN u gu ∧ IsOpen U ∧ E ⊆ U ∧
      (∀ᵐ x ∂(volume.restrict U), 1 ≤ u x) ∧
      (∫ x, (u x) ^ 2 + ∑ i : Fin N, (gu i x) ^ 2) < ε := by
  obtain ⟨c, ⟨u, gu, hu, ⟨U, hUo, hEU, hge⟩, rfl⟩, hlt⟩ := sInf_lt_iff.mp h
  have hnn : 0 ≤ ∫ x, (u x) ^ 2 + ∑ i : Fin N, (gu i x) ^ 2 :=
    integral_nonneg (fun x => add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hlt_real : ∫ x, (u x) ^ 2 + ∑ i : Fin N, (gu i x) ^ 2 < ε := by
    by_contra hge_r
    push Not at hge_r
    exact not_le_of_gt hlt (ENNReal.ofReal_le_ofReal hge_r)
  exact ⟨u, gu, U, hu, hUo, hEU, hge, hlt_real⟩

private lemma volume_le_cap {N : ℕ} (E : Set (EN N)) : volume E ≤ cap E := by
  refine le_sInf fun c hc => ?_
  rcases hc with ⟨u, gu, hu, ⟨U, hUo, hEU, hge⟩, rfl⟩
  have hsum_int : Integrable (fun x => (u x) ^ 2 + ∑ i : Fin N, (gu i x) ^ 2) volume :=
    hu.1.integrable_sq.add (integrable_finsetSum Finset.univ (fun i _ => (hu.2.1 i).1.integrable_sq))
  have hle1 : volume E ≤ volume U := measure_mono hEU
  have hle2 : volume U ≤ ∫⁻ x in U, ENNReal.ofReal ((u x) ^ 2) := by
    calc volume U = ∫⁻ _x in U, (1 : ℝ≥0∞) := by simp
      _ ≤ ∫⁻ x in U, ENNReal.ofReal ((u x) ^ 2) := by
        refine lintegral_mono_ae (hge.mono fun x hx => ?_)
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hle3 : ∫⁻ x in U, ENNReal.ofReal ((u x) ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal ((u x) ^ 2 + ∑ i : Fin N, (gu i x) ^ 2) := by
    calc ∫⁻ x in U, ENNReal.ofReal ((u x) ^ 2)
        ≤ ∫⁻ x, ENNReal.ofReal ((u x) ^ 2) := setLIntegral_le_lintegral U _
      _ ≤ ∫⁻ x, ENNReal.ofReal ((u x) ^ 2 + ∑ i : Fin N, (gu i x) ^ 2) :=
          lintegral_mono (fun x => ENNReal.ofReal_le_ofReal
            (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))))
  rw [← ofReal_integral_eq_lintegral_ofReal hsum_int
    (Eventually.of_forall fun x => add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))] at hle3
  exact hle1.trans (hle2.trans hle3)

private lemma volume_eq_zero_of_cap_eq_zero {N : ℕ} {E : Set (EN N)} (h : cap E = 0) :
    volume E = 0 :=
  le_antisymm ((volume_le_cap E).trans (le_of_eq h)) bot_le

private lemma cap_empty {N : ℕ} : cap (∅ : Set (EN N)) = 0 := by
  have h := cap_le_of_competitor (E := (∅ : Set (EN N))) (U := ∅) inH01RN_zero isOpen_empty Subset.rfl
    (by simp)
  simp at h
  exact h

private lemma cap_union_le_two {N : ℕ} (E1 E2 : Set (EN N)) :
    cap (E1 ∪ E2) ≤ 2 * cap E1 + 2 * cap E2 := by
  by_cases h1 : cap E1 = ⊤
  · rw [h1]; simp
  by_cases h2 : cap E2 = ⊤
  · rw [h2]; simp
  -- Show cap (E1 ∪ E2) ≤ 2 * cap E1 + 2 * cap E2 + ofReal δ for all δ > 0
  suffices hall : ∀ δ : ℝ, 0 < δ → cap (E1 ∪ E2) ≤ 2 * cap E1 + 2 * cap E2 + ENNReal.ofReal δ by
    by_contra hlt
    push Not at hlt
    have hfin : 2 * cap E1 + 2 * cap E2 ≠ ⊤ := by finiteness
    set a := (2 * cap E1 + 2 * cap E2).toReal
    have ha_eq : ENNReal.ofReal a = 2 * cap E1 + 2 * cap E2 := ENNReal.ofReal_toReal hfin
    obtain ⟨r, hr1, hr2⟩ := exists_between hlt
    have hr_ne : r ≠ ⊤ := ne_top_of_lt hr2
    have hpos : 0 < r.toReal - a := by
      have : ENNReal.ofReal a < ENNReal.ofReal r.toReal := by
        rw [ha_eq, ENNReal.ofReal_toReal hr_ne]; exact hr1
      linarith [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (ENNReal.toReal_nonneg (a := 2 * cap E1 + 2 * cap E2)) |>.mp this]
    have hstep := hall (r.toReal - a) hpos
    have hsum : 2 * cap E1 + 2 * cap E2 + ENNReal.ofReal (r.toReal - a) = r := by
      rw [← ha_eq, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hpos.le, add_sub_cancel,
        ENNReal.ofReal_toReal hr_ne]
    rw [hsum] at hstep
    exact not_lt_of_ge hstep hr2
  intro δ hδ
  have hlt1 : cap E1 < ENNReal.ofReal ((cap E1).toReal + δ / 4) := by
    nth_rw 1 [← ENNReal.ofReal_toReal h1]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := cap E1)])).mpr (by linarith)
  have hlt2 : cap E2 < ENNReal.ofReal ((cap E2).toReal + δ / 4) := by
    nth_rw 1 [← ENNReal.ofReal_toReal h2]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := cap E2)])).mpr (by linarith)
  obtain ⟨u1, g1, U1, hu1, hU1o, hE1U, hge1, hnorm1⟩ := exists_competitor_of_cap_lt hlt1
  obtain ⟨u2, g2, U2, hu2, hU2o, hE2U, hge2, hnorm2⟩ := exists_competitor_of_cap_lt hlt2
  have hp1 := inH01RN_posPart hu1
  have hp2 := inH01RN_posPart hu2
  have hsum := inH01RN_add hp1 hp2
  have hge_union : ∀ᵐ x ∂(volume.restrict (U1 ∪ U2)), 1 ≤ max 0 (u1 x) + max 0 (u2 x) := by
    rw [ae_restrict_union_iff]
    exact ⟨hge1.mono fun x hx => by linarith [le_max_right (0 : ℝ) (u1 x), le_max_left (0 : ℝ) (u2 x)],
           hge2.mono fun x hx => by linarith [le_max_left (0 : ℝ) (u1 x), le_max_right (0 : ℝ) (u2 x)]⟩
  have hcap_le := cap_le_of_competitor hsum (hU1o.union hU2o) (union_subset_union hE1U hE2U) hge_union
  have hsq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by intro a b; nlinarith [sq_nonneg (a - b)]
  have hint_sum : Integrable (fun x => (max 0 (u1 x) + max 0 (u2 x)) ^ 2 +
      ∑ i : Fin N, ((if 0 < u1 x then g1 i x else 0) + (if 0 < u2 x then g2 i x else 0)) ^ 2) volume :=
    hsum.1.integrable_sq.add (integrable_finsetSum Finset.univ (fun i _ => (hsum.2.1 i).1.integrable_sq))
  have hint1 : Integrable (fun x => (u1 x) ^ 2 + ∑ i : Fin N, (g1 i x) ^ 2) volume :=
    hu1.1.integrable_sq.add (integrable_finsetSum Finset.univ (fun i _ => (hu1.2.1 i).1.integrable_sq))
  have hint2 : Integrable (fun x => (u2 x) ^ 2 + ∑ i : Fin N, (g2 i x) ^ 2) volume :=
    hu2.1.integrable_sq.add (integrable_finsetSum Finset.univ (fun i _ => (hu2.2.1 i).1.integrable_sq))
  have hle_int : ∫ x, ((max 0 (u1 x) + max 0 (u2 x)) ^ 2 +
      ∑ i : Fin N, ((if 0 < u1 x then g1 i x else 0) + (if 0 < u2 x then g2 i x else 0)) ^ 2) ≤
      2 * (∫ x, (u1 x) ^ 2 + ∑ i : Fin N, (g1 i x) ^ 2) +
      2 * (∫ x, (u2 x) ^ 2 + ∑ i : Fin N, (g2 i x) ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (integrable_fun_const_mul 2 hint1) (integrable_fun_const_mul 2 hint2)]
    refine integral_mono hint_sum
      (integrable_fun_add (integrable_fun_const_mul 2 hint1) (integrable_fun_const_mul 2 hint2)) (fun x => ?_)
    have hm1 : (max 0 (u1 x)) ^ 2 ≤ (u1 x) ^ 2 := by
      rcases le_or_gt (u1 x) 0 with h | h
      · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_right h.le]
    have hm2 : (max 0 (u2 x)) ^ 2 ≤ (u2 x) ^ 2 := by
      rcases le_or_gt (u2 x) 0 with h | h
      · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_right h.le]
    have hsg : ∑ i : Fin N, ((if 0 < u1 x then g1 i x else 0) + (if 0 < u2 x then g2 i x else 0)) ^ 2 ≤
        2 * ∑ i : Fin N, (g1 i x) ^ 2 + 2 * ∑ i : Fin N, (g2 i x) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi1 : (if 0 < u1 x then g1 i x else 0) ^ 2 ≤ (g1 i x) ^ 2 := by
        split_ifs
        · exact le_rfl
        · rw [zero_pow two_ne_zero]; exact sq_nonneg _
      have hi2 : (if 0 < u2 x then g2 i x else 0) ^ 2 ≤ (g2 i x) ^ 2 := by
        split_ifs
        · exact le_rfl
        · rw [zero_pow two_ne_zero]; exact sq_nonneg _
      have := hsq (if 0 < u1 x then g1 i x else 0) (if 0 < u2 x then g2 i x else 0)
      linarith
    have := hsq (max 0 (u1 x)) (max 0 (u2 x))
    linarith
  have hbound : ∫ x, ((max 0 (u1 x) + max 0 (u2 x)) ^ 2 +
      ∑ i : Fin N, ((if 0 < u1 x then g1 i x else 0) + (if 0 < u2 x then g2 i x else 0)) ^ 2) ≤
      2 * (cap E1).toReal + 2 * (cap E2).toReal + δ := by linarith
  refine hcap_le.trans ((ENNReal.ofReal_le_ofReal hbound).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) hδ.le, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_toReal h1, ENNReal.ofReal_toReal h2]
  simp

private lemma cap_union_eq_zero {N : ℕ} {E1 E2 : Set (EN N)} (h1 : cap E1 = 0) (h2 : cap E2 = 0) :
    cap (E1 ∪ E2) = 0 := by
  have h := cap_union_le_two E1 E2
  rw [h1, h2] at h; simp at h
  exact h

private lemma isQuasiContinuous_of_continuous {N : ℕ} {f : EN N → ℝ} (hf : Continuous f) :
    IsQuasiContinuous f := by
  intro ε hε
  refine ⟨∅, isOpen_empty, ?_, hf.continuousOn⟩
  rw [cap_empty]; exact ENNReal.ofReal_pos.mpr hε

private lemma isQuasiContinuous_comp_continuous {N : ℕ} {f : EN N → ℝ} {g : ℝ → ℝ}
    (hf : IsQuasiContinuous f) (hg : Continuous g) :
    IsQuasiContinuous (fun x => g (f x)) := by
  intro ε hε
  obtain ⟨G, hGo, hGcap, hfc⟩ := hf ε hε
  exact ⟨G, hGo, hGcap, hg.comp_continuousOn hfc⟩

private lemma isQuasiContinuous_binop {N : ℕ} {f1 f2 : EN N → ℝ} {op : ℝ → ℝ → ℝ}
    (hf1 : IsQuasiContinuous f1) (hf2 : IsQuasiContinuous f2)
    (hop : Continuous (fun p : ℝ × ℝ => op p.1 p.2)) :
    IsQuasiContinuous (fun x => op (f1 x) (f2 x)) := by
  intro ε hε
  obtain ⟨G1, hG1o, hG1c, hc1⟩ := hf1 (ε / 4) (by linarith)
  obtain ⟨G2, hG2o, hG2c, hc2⟩ := hf2 (ε / 4) (by linarith)
  refine ⟨G1 ∪ G2, hG1o.union hG2o, ?_, ?_⟩
  · calc cap (G1 ∪ G2) ≤ 2 * cap G1 + 2 * cap G2 := cap_union_le_two G1 G2
      _ < 2 * ENNReal.ofReal (ε / 4) + 2 * ENNReal.ofReal (ε / 4) := by
          have h1 : 2 * cap G1 < 2 * ENNReal.ofReal (ε / 4) := by
            rw [mul_comm 2 (cap G1), mul_comm 2 (ENNReal.ofReal (ε / 4))]
            exact ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) hG1c
          have h2 : 2 * cap G2 < 2 * ENNReal.ofReal (ε / 4) := by
            rw [mul_comm 2 (cap G2), mul_comm 2 (ENNReal.ofReal (ε / 4))]
            exact ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) hG2c
          exact ENNReal.add_lt_add h1 h2
      _ = ENNReal.ofReal ε := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · have hsub1 : (G1 ∪ G2)ᶜ ⊆ G1ᶜ := compl_subset_compl.mpr subset_union_left
    have hsub2 : (G1 ∪ G2)ᶜ ⊆ G2ᶜ := compl_subset_compl.mpr subset_union_right
    exact hop.comp_continuousOn ((hc1.mono hsub1).prodMk (hc2.mono hsub2))

/-- The 6-line magic lemma: if `f` is quasi-continuous and `f = 1` a.e. on an open set `U`,
then `cap {x ∈ U | f x ≠ 1} = 0`. -/
private lemma cap_ae_one_on_open_eq_zero {N : ℕ} {U : Set (EN N)} {f : EN N → ℝ}
    (hUo : IsOpen U) (hf : IsQuasiContinuous f)
    (hae : ∀ᵐ x ∂(volume.restrict U), f x = 1) :
    cap {x ∈ U | f x ≠ 1} = 0 := by
  set E : Set (EN N) := {x ∈ U | f x ≠ 1}
  have hvolE : volume E = 0 := by
    rw [ae_restrict_iff' hUo.measurableSet] at hae
    rw [ae_iff] at hae
    have heq : E = {a : EN N | ¬ (a ∈ U → f a = 1)} := by ext x; simp [E]
    rwa [heq]
  have hle_eps : ∀ ε : ℝ, 0 < ε → cap E ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨G, hGo, hGcap, hfc⟩ := hf ε hε
    obtain ⟨V, hVo, hVeq⟩ := (continuousOn_iff'.mp hfc) ({1}ᶜ : Set ℝ) isClosed_singleton.isOpen_compl
    set W : Set (EN N) := U ∩ V
    have hWo : IsOpen W := hUo.inter hVo
    have hE_sub : E ⊆ G ∪ W := by
      intro x hx
      by_cases hG : x ∈ G
      · exact Or.inl hG
      · right
        have hmem : x ∈ f ⁻¹' {1}ᶜ ∩ Gᶜ := ⟨hx.2, hG⟩
        rw [hVeq] at hmem
        exact ⟨hx.1, hmem.1⟩
    have hW_diff_sub : W \ G ⊆ E := by
      intro x ⟨⟨hxU, hxV⟩, hxG⟩
      have hmem : x ∈ V ∩ Gᶜ := ⟨hxV, hxG⟩
      rw [← hVeq] at hmem
      exact ⟨hxU, hmem.1⟩
    have hcap_le_G : cap E ≤ cap G := by
      refine le_sInf fun c hc => ?_
      rcases hc with ⟨u, gu, hu, ⟨G', hG'o, hGG', hgeG'⟩, rfl⟩
      have hge_union : ∀ᵐ x ∂(volume.restrict (G' ∪ W)), 1 ≤ u x := by
        rw [ae_restrict_iff' (hG'o.union hWo).measurableSet]
        rw [ae_restrict_iff' hG'o.measurableSet] at hgeG'
        have hnotE : ∀ᵐ x ∂volume, x ∉ E := by
          rw [ae_iff]
          have : {a : EN N | ¬ a ∉ E} = E := by ext a; simp
          rwa [this]
        filter_upwards [hgeG', hnotE] with x hxG' hxnotE hxU
        rcases hxU with h1 | h2
        · exact hxG' h1
        · by_cases hG : x ∈ G
          · exact hxG' (hGG' hG)
          · exact absurd (hW_diff_sub ⟨h2, hG⟩) hxnotE
      exact cap_le_of_competitor hu (hG'o.union hWo)
        (hE_sub.trans (union_subset_union_left W hGG')) hge_union
    exact hcap_le_G.trans hGcap.le
  by_contra hne
  have hpos : 0 < cap E := pos_iff_ne_zero.mpr hne
  have hfin : cap E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle_eps 1 zero_lt_one)
  have hr_pos : 0 < (cap E).toReal := ENNReal.toReal_pos hne hfin
  have hle := hle_eps ((cap E).toReal / 2) (by linarith)
  nth_rw 1 [← ENNReal.ofReal_toReal hfin] at hle
  have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hle
  linarith

/-- Every `w ∈ H₀¹(ℝ^N)` admits a quasi-continuous representative `wTilde =ᵐ w`. -/
private lemma exists_qc_rep {N : ℕ} {w : EN N → ℝ} {gw : Fin N → EN N → ℝ} (hw : InH01RN w gw) :
    ∃ wTilde : EN N → ℝ, wTilde =ᵐ[volume] w ∧ IsQuasiContinuous wTilde := by
  have hex : ∀ k : ℕ, ∃ φ : EN N → ℝ, IsSmoothCompact φ ∧
      (∫ x, (φ x - w x) ^ 2) < 1 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k) ∧
      ∀ i : Fin N, (∫ x, (partialDeriv i φ x - gw i x) ^ 2) < 1 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k) :=
    fun k => hw.2.2 _ (by positivity)
  choose φ hφ hφ_w hφ_g using hex
  -- Define v_k(x) = 2^k * (max 0 (φ_{k+1} - φ_k) + max 0 (φ_k - φ_{k+1})) = 2^k * |φ_{k+1} - φ_k|
  set d : ℕ → EN N → ℝ := fun k x => φ (k + 1) x - φ k x
  set gd : ℕ → Fin N → EN N → ℝ := fun k i x => partialDeriv i (φ (k + 1)) x - partialDeriv i (φ k) x
  have hd_h1 : ∀ k, InH01RN (d k) (gd k) :=
    fun k => inH01RN_sub (inH01RN_of_smoothCompact (hφ (k + 1))) (inH01RN_of_smoothCompact (hφ k))
  set v : ℕ → EN N → ℝ := fun k x => (2 : ℝ) ^ k * (max 0 (d k x) + max 0 (-d k x))
  set gv : ℕ → Fin N → EN N → ℝ := fun k i x =>
    (2 : ℝ) ^ k * ((if 0 < d k x then gd k i x else 0) + (if 0 < -d k x then -gd k i x else 0))
  have hv_h1 : ∀ k, InH01RN (v k) (gv k) :=
    fun k => inH01RN_const_mul ((2 : ℝ) ^ k)
      (inH01RN_add (inH01RN_posPart (hd_h1 k)) (inH01RN_posPart (inH01RN_neg (hd_h1 k))))
  have hv_eq_abs : ∀ k x, v k x = (2 : ℝ) ^ k * |d k x| := by
    intro k x; simp only [v]
    congr 1
    rcases le_or_gt (d k x) 0 with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonpos h]; ring
    · rw [max_eq_right h.le, max_eq_left (by linarith), abs_of_pos h]; ring
  have hv_nonneg : ∀ k x, 0 ≤ v k x := fun k x => by rw [hv_eq_abs]; positivity
  -- Bound ‖v_k‖_{L²} ≤ 2^{-(k+2)} and ‖gv_k i‖_{L²} ≤ 2^{-(k+2)}
  have hv_sq_bd : ∀ k, ∫ x, (v k x) ^ 2 ≤ ((2 : ℝ)⁻¹ ^ (k + 2)) ^ 2 := by
    intro k
    have heq : (fun x => (v k x) ^ 2) = fun x => (4 : ℝ) ^ k * (d k x) ^ 2 := by
      ext x; rw [hv_eq_abs, mul_pow, sq_abs, show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    rw [heq, integral_const_mul]
    have hd_bd : ∫ x, (d k x) ^ 2 ≤ 2 * (∫ x, (φ (k + 1) x - w x) ^ 2) + 2 * (∫ x, (φ k x - w x) ^ 2) := by
      have h1 := integrable_sq_sub (memLp_of_smoothCompact (hφ (k + 1))) hw.1
      have h2 := integrable_sq_sub (memLp_of_smoothCompact (hφ k)) hw.1
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (integrable_fun_const_mul 2 h1) (integrable_fun_const_mul 2 h2)]
      refine integral_mono (hd_h1 k).1.integrable_sq
        (integrable_fun_add (integrable_fun_const_mul 2 h1) (integrable_fun_const_mul 2 h2)) (fun x => ?_)
      have : d k x = (φ (k + 1) x - w x) - (φ k x - w x) := by simp [d]
      rw [this]; nlinarith [sq_nonneg ((φ (k + 1) x - w x) + (φ k x - w x))]
    have hpow_le : (16 : ℝ) ^ k ≤ (16 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) k]
    have hlt1 : ∫ x, (φ (k + 1) x - w x) ^ 2 < 1 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k) :=
      (hφ_w (k + 1)).trans_le (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hpow_le (by positivity)))
    have hle_sum : ∫ x, (d k x) ^ 2 ≤ 4 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k) := by
      have hlt2 := hφ_w k
      have : 2 * (1 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k)) + 2 * (1 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k)) =
          4 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k) := by ring
      linarith
    have hN1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    calc (4 : ℝ) ^ k * ∫ x, (d k x) ^ 2
        ≤ (4 : ℝ) ^ k * (4 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_left hle_sum (by positivity)
      _ ≤ (4 : ℝ) ^ k * (4 / (64 * 1 * (16 : ℝ) ^ k)) := by gcongr
      _ = ((2 : ℝ)⁻¹ ^ (k + 2)) ^ 2 := by
          rw [inv_pow, inv_pow, show ((2 : ℝ) ^ (k + 2)) ^ 2 = 16 * (4 : ℝ) ^ k by
            rw [pow_add, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring]
          rw [show (16 : ℝ) ^ k = (4 : ℝ) ^ k * (4 : ℝ) ^ k by rw [← mul_pow]; norm_num]
          have h4pos : (4 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h4pos]; ring
  have hgv_sq_bd : ∀ k i, ∫ x, (gv k i x) ^ 2 ≤ ((2 : ℝ)⁻¹ ^ (k + 2)) ^ 2 := by
    intro k i
    have hle_d : ∀ x, (gv k i x) ^ 2 ≤ (4 : ℝ) ^ k * (gd k i x) ^ 2 := by
      intro x
      simp only [gv, mul_pow, show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases lt_trichotomy (d k x) 0 with hlt | heq | hgt
      · rw [if_neg (not_lt.mpr hlt.le), if_pos (by linarith), zero_add, neg_sq]
      · rw [heq, if_neg (lt_irrefl 0), neg_zero, if_neg (lt_irrefl 0), add_zero, zero_pow two_ne_zero]
        exact sq_nonneg _
      · rw [if_pos hgt, if_neg (by linarith), add_zero]
    have hle1 : ∫ x, (gv k i x) ^ 2 ≤ (4 : ℝ) ^ k * ∫ x, (gd k i x) ^ 2 := by
      rw [← integral_const_mul]
      exact integral_mono ((hv_h1 k).2.1 i).1.integrable_sq
        (((hd_h1 k).2.1 i).1.integrable_sq.const_mul _) hle_d
    have hd_bd : ∫ x, (gd k i x) ^ 2 ≤
        2 * (∫ x, (partialDeriv i (φ (k + 1)) x - gw i x) ^ 2) +
        2 * (∫ x, (partialDeriv i (φ k) x - gw i x) ^ 2) := by
      have h1 := integrable_sq_sub (memLp_of_smoothCompact (isSmoothCompact_partialDeriv (i := i) (hφ (k + 1)))) (hw.2.1 i).1
      have h2 := integrable_sq_sub (memLp_of_smoothCompact (isSmoothCompact_partialDeriv (i := i) (hφ k))) (hw.2.1 i).1
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (integrable_fun_const_mul 2 h1) (integrable_fun_const_mul 2 h2)]
      refine integral_mono ((hd_h1 k).2.1 i).1.integrable_sq
        (integrable_fun_add (integrable_fun_const_mul 2 h1) (integrable_fun_const_mul 2 h2)) (fun x => ?_)
      have : gd k i x = (partialDeriv i (φ (k + 1)) x - gw i x) - (partialDeriv i (φ k) x - gw i x) := by
        simp [gd]
      rw [this]; nlinarith [sq_nonneg ((partialDeriv i (φ (k + 1)) x - gw i x) + (partialDeriv i (φ k) x - gw i x))]
    have hpow_le : (16 : ℝ) ^ k ≤ (16 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) k]
    have hlt1 : ∫ x, (partialDeriv i (φ (k + 1)) x - gw i x) ^ 2 < 1 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k) :=
      (hφ_g (k + 1) i).trans_le (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hpow_le (by positivity)))
    have hle_sum : ∫ x, (gd k i x) ^ 2 ≤ 4 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k) := by
      have hlt2 := hφ_g k i
      have : 2 * (1 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k)) + 2 * (1 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k)) =
          4 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k) := by ring
      linarith
    have hN1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    calc ∫ x, (gv k i x) ^ 2 ≤ (4 : ℝ) ^ k * ∫ x, (gd k i x) ^ 2 := hle1
      _ ≤ (4 : ℝ) ^ k * (4 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_left hle_sum (by positivity)
      _ ≤ (4 : ℝ) ^ k * (4 / (64 * 1 * (16 : ℝ) ^ k)) := by gcongr
      _ = ((2 : ℝ)⁻¹ ^ (k + 2)) ^ 2 := by
          rw [inv_pow, inv_pow, show ((2 : ℝ) ^ (k + 2)) ^ 2 = 16 * (4 : ℝ) ^ k by
            rw [pow_add, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring]
          rw [show (16 : ℝ) ^ k = (4 : ℝ) ^ k * (4 : ℝ) ^ k by rw [← mul_pow]; norm_num]
          have h4pos : (4 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h4pos]; ring
  -- Open sets O_k = {|φ_{k+1} - φ_k| > 2^{-k}} and G_m = ⋃ j, O_{m+j}
  set O : ℕ → Set (EN N) := fun k => {x | (2 : ℝ)⁻¹ ^ k < |d k x|}
  set G : ℕ → Set (EN N) := fun m => ⋃ j : ℕ, O (m + j)
  have hO_open : ∀ k, IsOpen (O k) := fun k =>
    isOpen_lt continuous_const (((hφ (k + 1)).1.continuous.sub (hφ k).1.continuous).abs)
  have hG_open : ∀ m, IsOpen (G m) := fun m => isOpen_iUnion (fun j => hO_open (m + j))
  -- Bound cap (G m) ≤ ENNReal.ofReal ((N + 1) * (2⁻¹ ^ (m + 1))^2) via L²-completeness
  have hG_cap : ∀ m : ℕ, cap (G m) ≤ ENNReal.ofReal ((N + 1 : ℝ) * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ 2) := by
    intro m
    set S_Lp : ℕ → Lp ℝ 2 volume := fun K => ∑ j ∈ Finset.range K, (hv_h1 (m + j)).1.toLp (v (m + j))
    set Sg_Lp : Fin N → ℕ → Lp ℝ 2 volume := fun i K =>
      ∑ j ∈ Finset.range K, ((hv_h1 (m + j)).2.1 i).1.toLp (gv (m + j) i)
    have hnorm_v : ∀ j, ‖(hv_h1 (m + j)).1.toLp (v (m + j))‖ ≤ (2 : ℝ)⁻¹ ^ (m + 2) * (1 / 2 : ℝ) ^ j := by
      intro j
      have hsq : ‖(hv_h1 (m + j)).1.toLp (v (m + j))‖ ^ 2 ≤ ((2 : ℝ)⁻¹ ^ (m + j + 2)) ^ 2 := by
        rw [memLp_toLp_norm_sq]; exact hv_sq_bd (m + j)
      have h1 : ‖(hv_h1 (m + j)).1.toLp (v (m + j))‖ ≤ (2 : ℝ)⁻¹ ^ (m + j + 2) := by
        nlinarith [norm_nonneg ((hv_h1 (m + j)).1.toLp (v (m + j))),
          pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (m + j + 2)]
      have heq : (2 : ℝ)⁻¹ ^ (m + j + 2) = (2 : ℝ)⁻¹ ^ (m + 2) * (1 / 2 : ℝ) ^ j := by
        rw [show m + j + 2 = (m + 2) + j by omega, pow_add]; norm_num
      linarith
    have hnorm_gv : ∀ i j, ‖((hv_h1 (m + j)).2.1 i).1.toLp (gv (m + j) i)‖ ≤
        (2 : ℝ)⁻¹ ^ (m + 2) * (1 / 2 : ℝ) ^ j := by
      intro i j
      have hsq : ‖((hv_h1 (m + j)).2.1 i).1.toLp (gv (m + j) i)‖ ^ 2 ≤ ((2 : ℝ)⁻¹ ^ (m + j + 2)) ^ 2 := by
        rw [memLp_toLp_norm_sq]; exact hgv_sq_bd (m + j) i
      have h1 : ‖((hv_h1 (m + j)).2.1 i).1.toLp (gv (m + j) i)‖ ≤ (2 : ℝ)⁻¹ ^ (m + j + 2) := by
        nlinarith [norm_nonneg (((hv_h1 (m + j)).2.1 i).1.toLp (gv (m + j) i)),
          pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (m + j + 2)]
      have heq : (2 : ℝ)⁻¹ ^ (m + j + 2) = (2 : ℝ)⁻¹ ^ (m + 2) * (1 / 2 : ℝ) ^ j := by
        rw [show m + j + 2 = (m + 2) + j by omega, pow_add]; norm_num
      linarith
    have hCauchy_S : CauchySeq S_Lp := by
      refine cauchySeq_of_le_geometric (1 / 2 : ℝ) ((2 : ℝ)⁻¹ ^ (m + 2)) (by norm_num) (fun K => ?_)
      rw [dist_eq_norm, show S_Lp K - S_Lp (K + 1) = -(hv_h1 (m + K)).1.toLp (v (m + K)) by
        simp [S_Lp, Finset.sum_range_succ], norm_neg]
      exact hnorm_v K
    have hCauchy_Sg : ∀ i, CauchySeq (Sg_Lp i) := by
      intro i
      refine cauchySeq_of_le_geometric (1 / 2 : ℝ) ((2 : ℝ)⁻¹ ^ (m + 2)) (by norm_num) (fun K => ?_)
      rw [dist_eq_norm, show Sg_Lp i K - Sg_Lp i (K + 1) = -((hv_h1 (m + K)).2.1 i).1.toLp (gv (m + K) i) by
        simp [Sg_Lp, Finset.sum_range_succ], norm_neg]
      exact hnorm_gv i K
    obtain ⟨V_Lp, hV_lim⟩ := cauchySeq_tendsto_of_complete hCauchy_S
    have hex_g : ∀ i : Fin N, ∃ W_Lp : Lp ℝ 2 volume, Tendsto (Sg_Lp i) atTop (𝓝 W_Lp) :=
      fun i => cauchySeq_tendsto_of_complete (hCauchy_Sg i)
    choose W_Lp hW_lim using hex_g
    -- Partial sums as explicit functions
    set S_fn : ℕ → EN N → ℝ := fun K x => ∑ j ∈ Finset.range K, v (m + j) x
    set Sg_fn : ℕ → Fin N → EN N → ℝ := fun K i x => ∑ j ∈ Finset.range K, gv (m + j) i x
    have hS_h1 : ∀ K, InH01RN (S_fn K) (Sg_fn K) := by
      intro K
      induction K with
      | zero => simpa [S_fn, Sg_fn] using inH01RN_zero (N := N)
      | succ K ih =>
        have h1 : S_fn (K + 1) = fun x => S_fn K x + v (m + K) x := by
          ext x; simp [S_fn, Finset.sum_range_succ]
        have h2 : Sg_fn (K + 1) = fun i x => Sg_fn K i x + gv (m + K) i x := by
          ext i x; simp [Sg_fn, Finset.sum_range_succ]
        rw [h1, h2]
        exact inH01RN_add ih (hv_h1 (m + K))
    have hS_ae : ∀ K, (S_Lp K : EN N → ℝ) =ᵐ[volume] S_fn K := by
      intro K
      induction K with
      | zero =>
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (EN N))] with x hx
        have h0 : S_Lp 0 = 0 := by simp [S_Lp]
        rw [h0, hx]; simp [S_fn]
      | succ K ih =>
        have h1 : S_Lp (K + 1) = S_Lp K + (hv_h1 (m + K)).1.toLp (v (m + K)) := by
          simp [S_Lp, Finset.sum_range_succ]
        rw [h1]
        filter_upwards [Lp.coeFn_add (S_Lp K) ((hv_h1 (m + K)).1.toLp (v (m + K))),
          ih, (hv_h1 (m + K)).1.coeFn_toLp] with x ha hb hc
        rw [ha, Pi.add_apply, hb, hc]
        simp [S_fn, Finset.sum_range_succ]
    have hSg_ae : ∀ i K, (Sg_Lp i K : EN N → ℝ) =ᵐ[volume] Sg_fn K i := by
      intro i K
      induction K with
      | zero =>
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (EN N))] with x hx
        have h0 : Sg_Lp i 0 = 0 := by simp [Sg_Lp]
        rw [h0, hx]; simp [Sg_fn]
      | succ K ih =>
        have h1 : Sg_Lp i (K + 1) = Sg_Lp i K + ((hv_h1 (m + K)).2.1 i).1.toLp (gv (m + K) i) := by
          simp [Sg_Lp, Finset.sum_range_succ]
        rw [h1]
        filter_upwards [Lp.coeFn_add (Sg_Lp i K) (((hv_h1 (m + K)).2.1 i).1.toLp (gv (m + K) i)),
          ih, ((hv_h1 (m + K)).2.1 i).1.coeFn_toLp] with x ha hb hc
        rw [ha, Pi.add_apply, hb, hc]
        simp [Sg_fn, Finset.sum_range_succ]
    -- Show (V_Lp, W_Lp) is in InH01RN
    have hV_h1 : InH01RN (V_Lp : EN N → ℝ) (fun i => (W_Lp i : EN N → ℝ)) := by
      refine inH01RN_of_limit (Lp.memLp V_Lp) (fun i => Lp.memLp (W_Lp i)) fun ε hε => ?_
      have hev_v : ∀ᶠ K in atTop, ‖S_Lp K - V_Lp‖ ^ 2 < ε := by
        have hlim : Tendsto (fun K => ‖S_Lp K - V_Lp‖ ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hV_lim).pow 2
        exact (tendsto_order.mp hlim).2 ε hε
      have hev_g : ∀ᶠ K in atTop, ∀ i : Fin N, ‖Sg_Lp i K - W_Lp i‖ ^ 2 < ε := by
        refine eventually_all.mpr fun i => ?_
        have hlim : Tendsto (fun K => ‖Sg_Lp i K - W_Lp i‖ ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hW_lim i)).pow 2
        exact (tendsto_order.mp hlim).2 ε hε
      obtain ⟨K, hKv, hKg⟩ := (hev_v.and hev_g).exists
      refine ⟨S_fn K, Sg_fn K, hS_h1 K, ?_, fun i => ?_⟩
      · have heq : ∫ x, (S_fn K x - V_Lp x) ^ 2 = ‖S_Lp K - V_Lp‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (S_Lp K) V_Lp, hS_ae K] with x hsub hS
          rw [hsub, Pi.sub_apply, hS]; simp [sq]
        rw [heq]; exact hKv
      · have heq : ∫ x, (Sg_fn K i x - W_Lp i x) ^ 2 = ‖Sg_Lp i K - W_Lp i‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (Sg_Lp i K) (W_Lp i), hSg_ae i K] with x hsub hS
          rw [hsub, Pi.sub_apply, hS]; simp [sq]
        rw [heq]; exact hKg i
    -- Show V_Lp ≥ 1 a.e. on G m = ⋃ j, O (m + j)
    have hV_ge_v : ∀ j : ℕ, ∀ᵐ x ∂volume, v (m + j) x ≤ (V_Lp : EN N → ℝ) x := by
      intro j
      have hm : MemLp (fun x => max 0 (S_fn (j + 1) x - V_Lp x)) 2 volume := by
        have h1 := memLp_fun_sub (hS_h1 (j + 1)).1 (Lp.memLp V_Lp)
        have hma : AEStronglyMeasurable (fun x => max 0 (S_fn (j + 1) x - V_Lp x)) volume :=
          (continuous_const.max continuous_id).comp_aestronglyMeasurable h1.aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq hma]
        refine Integrable.mono' h1.integrable_sq (hma.pow 2) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        rcases le_or_gt (S_fn (j + 1) x - V_Lp x) 0 with h | h
        · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
        · rw [max_eq_right h.le]
      -- Show ∫ (max 0 (S_fn (j+1) - V_Lp))^2 = 0 by comparing with S_fn K for K > j
      have hpos_zero : ∫ x, (max 0 (S_fn (j + 1) x - V_Lp x)) ^ 2 = 0 := by
        have hle_K : ∀ K : ℕ, j + 1 ≤ K →
            ∫ x, (max 0 (S_fn (j + 1) x - V_Lp x)) ^ 2 ≤ ‖S_Lp K - V_Lp‖ ^ 2 := by
          intro K hK
          have heq_norm : ‖S_Lp K - V_Lp‖ ^ 2 = ∫ x, (S_fn K x - V_Lp x) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (S_Lp K) V_Lp, hS_ae K] with x hsub hS
            rw [hsub, Pi.sub_apply, hS]; simp [sq]
          rw [heq_norm]
          refine integral_mono hm.integrable_sq (integrable_sq_sub (hS_h1 K).1 (Lp.memLp V_Lp)) (fun x => ?_)
          have hmono : S_fn (j + 1) x ≤ S_fn K x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) (fun a _ _ => hv_nonneg _ _)
          rcases le_or_gt (S_fn (j + 1) x - V_Lp x) 0 with h | h
          · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
          · rw [max_eq_right h.le]; nlinarith
        have hlim0 : Tendsto (fun K => ‖S_Lp K - V_Lp‖ ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hV_lim).pow 2
        have hle0 : ∫ x, (max 0 (S_fn (j + 1) x - V_Lp x)) ^ 2 ≤ 0 :=
          ge_of_tendsto hlim0 (eventually_atTop.mpr ⟨j + 1, hle_K⟩)
        exact le_antisymm hle0 (integral_nonneg (fun _ => sq_nonneg _))
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hm.integrable_sq).mp hpos_zero
      filter_upwards [hae0] with x hx
      have hmax0 : max 0 (S_fn (j + 1) x - V_Lp x) = 0 := sq_eq_zero_iff.mp hx
      have hle_V : S_fn (j + 1) x ≤ V_Lp x := by linarith [le_max_right (0 : ℝ) (S_fn (j + 1) x - V_Lp x)]
      have hv_le_S : v (m + j) x ≤ S_fn (j + 1) x :=
        Finset.single_le_sum (f := fun a => v (m + a) x) (fun a _ => hv_nonneg _ _) (Finset.mem_range.mpr (Nat.lt_succ_self j))
      linarith
    have hV_ge_G : ∀ᵐ x ∂(volume.restrict (G m)), 1 ≤ (V_Lp : EN N → ℝ) x := by
      rw [ae_restrict_iUnion_iff]
      intro j
      rw [ae_restrict_iff' (hO_open (m + j)).measurableSet]
      filter_upwards [hV_ge_v j] with x hxv hxO
      have hgt : (2 : ℝ)⁻¹ ^ (m + j) < |d (m + j) x| := hxO
      have hv1 : 1 ≤ v (m + j) x := by
        rw [hv_eq_abs]
        have h1 : (2 : ℝ) ^ (m + j) * (2 : ℝ)⁻¹ ^ (m + j) = 1 := by
          rw [← mul_pow]; norm_num
        have h2 := mul_le_mul_of_nonneg_left hgt.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + j))
        linarith
      linarith
    -- Bound ‖V_Lp‖ ≤ 2^{-(m+1)} and ‖W_Lp i‖ ≤ 2^{-(m+1)}
    have hgeom_sum : ∀ K : ℕ, ∑ j ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (m + 2) * (1 / 2 : ℝ) ^ j ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by
      intro K
      rw [← Finset.mul_sum]
      have h1 : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hdiv : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ K) := by ring
        rw [hdiv]
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
        linarith
      calc (2 : ℝ)⁻¹ ^ (m + 2) * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j
          ≤ (2 : ℝ)⁻¹ ^ (m + 2) * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 : ℝ)⁻¹ ^ (m + 1) := by rw [pow_succ]; ring
    have hV_norm : ‖V_Lp‖ ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by
      refine le_of_tendsto hV_lim.norm (Eventually.of_forall fun K => ?_)
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hnorm_v j).trans (hgeom_sum K))
    have hW_norm : ∀ i, ‖W_Lp i‖ ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by
      intro i
      refine le_of_tendsto (hW_lim i).norm (Eventually.of_forall fun K => ?_)
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hnorm_gv i j).trans (hgeom_sum K))
    have hcap_le := cap_le_of_competitor hV_h1 (hG_open m) Subset.rfl hV_ge_G
    refine hcap_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum_eq : ∫ x, ((V_Lp : EN N → ℝ) x ^ 2 + ∑ i : Fin N, (W_Lp i : EN N → ℝ) x ^ 2) =
        ‖V_Lp‖ ^ 2 + ∑ i : Fin N, ‖W_Lp i‖ ^ 2 := by
      rw [integral_add (Lp.memLp V_Lp).integrable_sq
        (integrable_finsetSum Finset.univ (fun i _ => (Lp.memLp (W_Lp i)).integrable_sq)),
        integral_finsetSum Finset.univ (fun i _ => (Lp.memLp (W_Lp i)).integrable_sq)]
      congr 1
      · rw [← real_inner_self_eq_norm_sq, L2.inner_def]; congr 1; ext x; simp [sq]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; congr 1; ext x; simp [sq]
    rw [hsum_eq]
    have h1 : ‖V_Lp‖ ^ 2 ≤ ((2 : ℝ)⁻¹ ^ (m + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV_norm 2
    have h2 : ∑ i : Fin N, ‖W_Lp i‖ ^ 2 ≤ (N : ℝ) * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ 2 := by
      calc ∑ i : Fin N, ‖W_Lp i‖ ^ 2
          ≤ ∑ _i : Fin N, ((2 : ℝ)⁻¹ ^ (m + 1)) ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hW_norm i) 2
        _ = (N : ℝ) * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ 2 := by simp
    linarith
  -- Define wTilde(x) = lim_k φ_k(x)
  set wTilde : EN N → ℝ := fun x => limUnder atTop (fun k => φ k x)
  have hconv_on_compl : ∀ m : ℕ, ∀ x ∈ (G m)ᶜ,
      Tendsto (fun k => φ k x) atTop (𝓝 (wTilde x)) ∧
      ∀ k : ℕ, m ≤ k → |wTilde x - φ k x| ≤ 2 * (2 : ℝ)⁻¹ ^ k := by
    intro m x hx
    have hstep : ∀ k : ℕ, m ≤ k → |φ (k + 1) x - φ k x| ≤ (2 : ℝ)⁻¹ ^ k := by
      intro k hk
      have hnot : x ∉ O k := by
        intro hmem
        apply hx
        exact mem_iUnion.mpr ⟨k - m, by rwa [Nat.add_sub_of_le hk]⟩
      simpa [O, d, not_lt] using hnot
    have hcauchy : CauchySeq (fun j => φ (m + j) x) := by
      refine cauchySeq_of_le_geometric (1 / 2 : ℝ) ((2 : ℝ)⁻¹ ^ m) (by norm_num) (fun j => ?_)
      rw [Real.dist_eq, abs_sub_comm]
      have h := hstep (m + j) (Nat.le_add_right m j)
      rw [show m + (j + 1) = m + j + 1 by omega]
      simpa [pow_add, one_div] using h
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hL_full : Tendsto (fun k => φ k x) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat m).mp (by simpa [Nat.add_comm] using hL)
    have hw_eq : wTilde x = L := hL_full.limUnder_eq
    rw [hw_eq]
    refine ⟨hL_full, fun k hk => ?_⟩
    have htail : ∀ n : ℕ, |φ (k + n) x - φ k x| ≤ 2 * (2 : ℝ)⁻¹ ^ k := by
      intro n
      have htel : φ (k + n) x - φ k x = ∑ j ∈ Finset.range n, (φ (k + j + 1) x - φ (k + j) x) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ← ih]; ring
      rw [htel]
      calc |∑ j ∈ Finset.range n, (φ (k + j + 1) x - φ (k + j) x)|
          ≤ ∑ j ∈ Finset.range n, |φ (k + j + 1) x - φ (k + j) x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (k + j) :=
            Finset.sum_le_sum fun j _ => hstep (k + j) (by omega)
        _ = (2 : ℝ)⁻¹ ^ k * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_add]; norm_num
        _ ≤ (2 : ℝ)⁻¹ ^ k * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hdiv : ((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ n) := by ring
            rw [hdiv]
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
        _ = 2 * (2 : ℝ)⁻¹ ^ k := by ring
    have hlim_abs : Tendsto (fun n => |φ (k + n) x - φ k x|) atTop (𝓝 |L - φ k x|) := by
      have hshift : Tendsto (fun n => φ (k + n) x) atTop (𝓝 L) := by
        simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat k).mpr hL_full
      exact (hshift.sub tendsto_const_nhds).abs
    exact le_of_tendsto hlim_abs (Eventually.of_forall htail)
  -- Prove IsQuasiContinuous wTilde
  have hqc : IsQuasiContinuous wTilde := by
    intro ε hε
    have hlim_cap : Tendsto (fun m : ℕ => (N + 1 : ℝ) * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (2 : ℝ)⁻¹ ^ (m + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
      simpa using (h1.pow 2).const_mul (N + 1 : ℝ)
    obtain ⟨m, hm⟩ := ((tendsto_order.mp hlim_cap).2 ε hε).exists
    refine ⟨G m, hG_open m, (hG_cap m).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hm), ?_⟩
    rw [Metric.continuousOn_iff]
    intro x hx δ hδ
    have hlim_2 : Tendsto (fun k : ℕ => 2 * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul 2
    obtain ⟨k, hk_ge, hk_lt⟩ := ((eventually_ge_atTop m).and ((tendsto_order.mp hlim_2).2 (δ / 3) (by linarith))).exists
    obtain ⟨r, hr_pos, hr_cont⟩ := Metric.continuous_iff.mp (hφ k).1.continuous x (δ / 3) (by linarith)
    refine ⟨r, hr_pos, fun y hy hdist => ?_⟩
    rw [Real.dist_eq]
    have h1 := (hconv_on_compl m y hy).2 k hk_ge
    have h2 := (hconv_on_compl m x hx).2 k hk_ge
    have h3 : |φ k y - φ k x| < δ / 3 := by simpa [Real.dist_eq] using hr_cont y hdist
    have htri : |wTilde y - wTilde x| ≤ |wTilde y - φ k y| + |φ k y - φ k x| + |wTilde x - φ k x| := by
      have ha := abs_add_le (wTilde y - φ k y) (φ k y - wTilde x)
      have hb := abs_add_le (φ k y - φ k x) (φ k x - wTilde x)
      rw [show wTilde y - φ k y + (φ k y - wTilde x) = wTilde y - wTilde x by ring] at ha
      rw [show φ k y - φ k x + (φ k x - wTilde x) = φ k y - wTilde x by ring, abs_sub_comm (φ k x) (wTilde x)] at hb
      linarith
    linarith
  -- Prove wTilde =ᵐ w via Tonelli on ∑_k ∫ (φ_k - w)^2 < ∞
  have hae : wTilde =ᵐ[volume] w := by
    have hsum_fin : ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal ((φ k x - w x) ^ 2) < ⊤ := by
      rw [lintegral_tsum (fun k =>
        (aestronglyMeasurable_sq_sub (memLp_of_smoothCompact (hφ k)) hw.1).aemeasurable.ennreal_ofReal)]
      have hterm : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal ((φ k x - w x) ^ 2) ≤
          ENNReal.ofReal (1 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k)) := by
        intro k
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_sub (memLp_of_smoothCompact (hφ k)) hw.1)
          (Eventually.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hφ_w k).le
      calc ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal ((φ k x - w x) ^ 2)
          ≤ ∑' k : ℕ, ENNReal.ofReal (1 / (64 * (N + 1 : ℝ) * (16 : ℝ) ^ k)) := ENNReal.tsum_le_tsum hterm
        _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 16 : ℝ) ^ k) := by
            refine ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_
            rw [one_div_pow]
            have h1 : (1 : ℝ) ≤ 64 * (N + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) k])
        _ < ⊤ := by
            have hsumm : Summable (fun k : ℕ => (1 / 16 : ℝ) ^ k) :=
              summable_geometric_of_lt_one (by norm_num) (by norm_num)
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm]
            exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top'
      (AEMeasurable.tsum fun k =>
        (aestronglyMeasurable_sq_sub (memLp_of_smoothCompact (hφ k)) hw.1).aemeasurable.ennreal_ofReal)
      hsum_fin.ne] with x hx
    have hlim0 : Tendsto (fun k => ENNReal.ofReal ((φ k x - w x) ^ 2)) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    have hlim_sq : Tendsto (fun k => (φ k x - w x) ^ 2) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hev := (tendsto_order.mp hlim0).2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
      obtain ⟨K, hK⟩ := eventually_atTop.mp hev
      refine ⟨K, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (hK k hk)
    have hlim_φ : Tendsto (fun k => φ k x) atTop (𝓝 (w x)) := by
      have h1 : Tendsto (fun k => |φ k x - w x|) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto 0).comp hlim_sq
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h1)
    exact hlim_φ.limUnder_eq
  exact ⟨wTilde, hae, hqc⟩

/-! ### Section 4: `H₀¹(A)` Helpers, Barrier `u_B`, and Uniform `L^∞` / `H¹` Bounds -/

private lemma inH01_ae_zero_outside {N : ℕ} {A : Set (EN N)} {u : EN N → ℝ}
    {gu : Fin N → EN N → ℝ} (hu : InH01 A u gu) :
    ∀ᵐ x ∂volume, x ∉ A → u x = 0 := by
  obtain ⟨_, uTilde, hae, _, hcap0⟩ := hu
  have hvol0 : volume {x : EN N | x ∉ A ∧ uTilde x ≠ 0} = 0 := volume_eq_zero_of_cap_eq_zero hcap0
  have hnot : ∀ᵐ x ∂volume, x ∉ {y : EN N | y ∉ A ∧ uTilde y ≠ 0} := by
    rw [ae_iff]
    have : {a : EN N | ¬ a ∉ {y : EN N | y ∉ A ∧ uTilde y ≠ 0}} = {y : EN N | y ∉ A ∧ uTilde y ≠ 0} := by
      ext a; simp
    rwa [this]
  filter_upwards [hae, hnot] with x hxu hxnot hxA
  rw [← hxu]
  by_contra hne
  exact hxnot ⟨hxA, hne⟩

private lemma inH01_grad_ae_zero_outside {N : ℕ} {A : Set (EN N)} {u : EN N → ℝ}
    {gu : Fin N → EN N → ℝ} (hu : InH01 A u gu) (i : Fin N) :
    ∀ᵐ x ∂volume, x ∉ A → gu i x = 0 := by
  filter_upwards [inH01_ae_zero_outside hu, grad_ae_zero_of_zero hu.1 i] with x hx0 hxg hxA
  exact hxg (hx0 hxA)

private lemma setIntegral_eq_integral_of_inH01 {N : ℕ} {A : Set (EN N)} {f : EN N → ℝ}
    (hf : ∀ᵐ x ∂volume, x ∉ A → f x = 0) :
    ∫ x in A, f x = ∫ x, f x := by
  conv_rhs => rw [← setIntegral_univ]
  symm
  exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_univ (subset_univ A)
    (hf.mono fun x hx hdiff => hx hdiff.2)

private lemma isPoissonSol_integral_eq {N : ℕ} {A : Set (EN N)} {u : EN N → ℝ}
    {gu : Fin N → EN N → ℝ} (hsol : IsPoissonSol A u gu)
    {φ : EN N → ℝ} {gφ : Fin N → EN N → ℝ} (hφ : InH01 A φ gφ) :
    ∫ x, (∑ i : Fin N, gu i x * gφ i x) = ∫ x, φ x := by
  have heq := hsol.2 φ gφ hφ
  have hl : ∫ x in A, (∑ i : Fin N, gu i x * gφ i x) = ∫ x, (∑ i : Fin N, gu i x * gφ i x) := by
    refine setIntegral_eq_integral_of_inH01 ?_
    have hall : ∀ᵐ x ∂volume, ∀ i : Fin N, x ∉ A → gφ i x = 0 :=
      ae_all_iff.mpr (fun i => inH01_grad_ae_zero_outside hφ i)
    filter_upwards [hall] with x hx hxA
    exact Finset.sum_eq_zero fun i _ => by rw [hx i hxA, mul_zero]
  have hr : ∫ x in A, φ x = ∫ x, φ x :=
    setIntegral_eq_integral_of_inH01 (inH01_ae_zero_outside hφ)
  linarith

private lemma integrable_of_inH01_subset_ball {N : ℕ} {x₀ : EN N} {R : ℝ} {A : Set (EN N)}
    (hAB : A ⊆ Metric.ball x₀ R) {u : EN N → ℝ} {gu : Fin N → EN N → ℝ} (hu : InH01 A u gu) :
    Integrable u volume := by
  have h1 : Integrable (fun x => u x * (Metric.ball x₀ R).indicator (fun _ => (1 : ℝ)) x) volume := by
    have hind_L2 : MemLp ((Metric.ball x₀ R).indicator (fun _ : EN N => (1 : ℝ))) 2 volume := by
      have hm : AEStronglyMeasurable ((Metric.ball x₀ R).indicator (fun _ : EN N => (1 : ℝ))) volume :=
        aestronglyMeasurable_const.indicator measurableSet_ball
      rw [memLp_two_iff_integrable_sq hm]
      have heq : (fun x => ((Metric.ball x₀ R).indicator (fun _ : EN N => (1 : ℝ)) x) ^ 2) =
          (Metric.ball x₀ R).indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ Metric.ball x₀ R <;> simp [hx]
      rw [heq]
      exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    exact memLp_two_mul_integrable hu.1.1 hind_L2
  refine h1.congr ?_
  filter_upwards [inH01_ae_zero_outside hu] with x hx
  by_cases hB : x ∈ Metric.ball x₀ R
  · simp [hB]
  · have hA : x ∉ A := fun h => hB (hAB h)
    simp [hB, hx hA]

/-- Explicit barrier `uB x = max 0 ((R² - ‖x - x₀‖²) / (2 N))` solving `-Δu_B = 1` on `B(x₀, R)`. -/
private noncomputable def uBarrier {N : ℕ} (x₀ : EN N) (R : ℝ) (x : EN N) : ℝ :=
  max 0 ((R ^ 2 - ‖x - x₀‖ ^ 2) / (2 * (N : ℝ)))

private noncomputable def gradUBarrier {N : ℕ} (x₀ : EN N) (R : ℝ) (i : Fin N) (x : EN N) : ℝ :=
  if ‖x - x₀‖ < R then -(x i - x₀ i) / (N : ℝ) else 0

private lemma uBarrier_properties {N : ℕ} (hN : 1 ≤ N) (x₀ : EN N) {R : ℝ} (hR : 0 < R) :
    InH01RN (uBarrier x₀ R) (gradUBarrier x₀ R) ∧
    Continuous (uBarrier x₀ R) ∧
    (∀ x, 0 ≤ uBarrier x₀ R x) ∧
    (∀ x, uBarrier x₀ R x ≤ R ^ 2 / (2 * (N : ℝ))) ∧
    ∀ (v : EN N → ℝ) (gv : Fin N → EN N → ℝ),
      InH01RN v gv → (∀ᵐ x ∂volume, x ∉ Metric.ball x₀ R → v x = 0) →
      ∫ x, (∑ i : Fin N, gradUBarrier x₀ R i x * gv i x) = ∫ x, v x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set p : EN N → ℝ := fun x => (R ^ 2 - ‖x - x₀‖ ^ 2) / (2 * (N : ℝ))
  have hp_sm : ContDiff ℝ (⊤ : ℕ∞) p :=
    (contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const _
  have hp_eq_sum : ∀ x : EN N, ‖x - x₀‖ ^ 2 = ∑ i : Fin N, (x i - x₀ i) ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hp_deriv : ∀ i : Fin N, ∀ x : EN N, partialDeriv i p x = -(x i - x₀ i) / (N : ℝ) := by
    intro i x
    have hnorm_deriv : HasFDerivAt (fun y : EN N => ‖y - x₀‖ ^ 2)
        (2 • (innerSL ℝ (x - x₀))) x := by
      have h1 : HasFDerivAt (fun y : EN N => y - x₀) (ContinuousLinearMap.id ℝ (EN N)) x :=
        (hasFDerivAt_id x).sub_const x₀
      simpa using h1.norm_sq
    have hp_eq : p = (1 / (2 * (N : ℝ))) • fun y : EN N => R ^ 2 - ‖y - x₀‖ ^ 2 := by
      ext y; simp only [p, Pi.smul_apply, smul_eq_mul]; ring
    have hp_fd := (hnorm_deriv.const_sub (R ^ 2)).const_smul (1 / (2 * (N : ℝ)))
    rw [← hp_eq] at hp_fd
    unfold partialDeriv
    rw [hp_fd.fderiv]
    simp only [smul_apply, neg_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply]
    have hinner : inner ℝ (x - x₀) (EuclideanSpace.single i (1 : ℝ)) = x i - x₀ i := by
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [hinner]
    push_cast
    field_simp [hNpos.ne']
  have hp_deriv2 : ∀ i : Fin N, ∀ x : EN N, partialDeriv i (partialDeriv i p) x = -1 / (N : ℝ) := by
    intro i x
    have heq : partialDeriv i p = fun y => -(y i - x₀ i) / (N : ℝ) := funext (hp_deriv i)
    rw [heq]
    set proj_i : EN N →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) i
    have hcoord : HasFDerivAt (fun y : EN N => y i) proj_i x := proj_i.hasFDerivAt
    have hpeq : (fun y : EN N => -(y i - x₀ i) / (N : ℝ)) =
        (1 / (N : ℝ)) • (-fun y : EN N => y i - x₀ i) := by
      ext y; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hfd := ((hcoord.sub_const (x₀ i)).neg).const_smul (1 / (N : ℝ))
    rw [← hpeq] at hfd
    unfold partialDeriv
    rw [hfd.fderiv]
    simp only [smul_apply, neg_apply, smul_eq_mul, proj_i, PiLp.proj_apply]
    rw [show (EuclideanSpace.single i (1 : ℝ)) i = 1 by simp]
    ring
  set χ : EN N → ℝ := fun x => 1 - Real.smoothTransition (‖x - x₀‖ ^ 2 - (R + 1) ^ 2)
  have hχ_sm : ContDiff ℝ (⊤ : ℕ∞) χ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const))
  have hχ_one : ∀ x, ‖x - x₀‖ ≤ R + 1 → χ x = 1 := by
    intro x hx
    simp only [χ, Real.smoothTransition.zero_of_nonpos (show ‖x - x₀‖ ^ 2 - (R + 1) ^ 2 ≤ 0 by
      nlinarith [norm_nonneg (x - x₀)]), sub_zero]
  have hχ_zero : ∀ x, R + 2 ≤ ‖x - x₀‖ → χ x = 0 := by
    intro x hx
    simp only [χ, Real.smoothTransition.one_of_one_le (show 1 ≤ ‖x - x₀‖ ^ 2 - (R + 1) ^ 2 by
      nlinarith [norm_nonneg (x - x₀)]), sub_self]
  have hχ_nn : ∀ x, 0 ≤ χ x := fun x => sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hχ_supp : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (R + 2)) ?_
    intro x hx
    by_contra hnot
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
    exact hx (hχ_zero x hnot.le)
  set q : EN N → ℝ := fun x => χ x * p x
  have hq_sc : IsSmoothCompact q := ⟨hχ_sm.mul hp_sm, hχ_supp.mul_right⟩
  have hq_eq_p_on_ball : ∀ x, ‖x - x₀‖ < R + 1 → q =ᶠ[𝓝 x] p := by
    intro x hx
    filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hx]
      with y hy
    simp [q, hχ_one y hy.le]
  have hpos_eq : (fun x => max 0 (q x)) = uBarrier x₀ R := by
    ext x
    unfold uBarrier
    rcases lt_or_ge ‖x - x₀‖ R with hlt | hge
    · simp [q, p, hχ_one x (by linarith)]
    · have hp_le : p x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x - x₀)]) (by positivity)
      have hq_le : q x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hχ_nn x) hp_le
      rw [max_eq_left hq_le, max_eq_left hp_le]
  have hgrad_eq : (fun i x => if 0 < q x then partialDeriv i q x else 0) = gradUBarrier x₀ R := by
    ext i x
    unfold gradUBarrier
    rcases lt_or_ge ‖x - x₀‖ R with hlt | hge
    · have hp_pos : 0 < p x := div_pos (by nlinarith [norm_nonneg (x - x₀)]) (by positivity)
      have hq_pos : 0 < q x := by simp [q, hχ_one x (by linarith), hp_pos]
      rw [if_pos hq_pos, if_pos hlt, partialDeriv_congr_nhds (hq_eq_p_on_ball x (by linarith)), hp_deriv]
    · have hp_le : p x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x - x₀)]) (by positivity)
      have hq_le : q x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hχ_nn x) hp_le
      rw [if_neg (not_lt.mpr hq_le), if_neg (not_lt.mpr hge)]
  have huB_h1 : InH01RN (uBarrier x₀ R) (gradUBarrier x₀ R) := by
    rw [← hpos_eq, ← hgrad_eq]
    exact inH01RN_posPart (inH01RN_of_smoothCompact hq_sc)
  refine ⟨huB_h1, continuous_const.max hp_sm.continuous, fun x => le_max_left _ _, fun x => ?_, ?_⟩
  · unfold uBarrier
    refine max_le (by positivity) ?_
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖x - x₀‖]) (by positivity)
  · intro v gv hv hv_supp
    have hgv_supp : ∀ i, ∀ᵐ x ∂volume, x ∉ Metric.ball x₀ R → gv i x = 0 := fun i => by
      filter_upwards [hv_supp, grad_ae_zero_of_zero hv i] with x hx0 hxg hxB
      exact hxg (hx0 hxB)
    have hterm : ∀ i : Fin N, ∫ x, gradUBarrier x₀ R i x * gv i x =
        - ∫ x, v x * partialDeriv i (partialDeriv i q) x := by
      intro i
      have heq1 : ∫ x, gradUBarrier x₀ R i x * gv i x = ∫ x, partialDeriv i q x * gv i x := by
        refine integral_congr_ae ((hgv_supp i).mono fun x hx => ?_)
        dsimp only
        by_cases hB : x ∈ Metric.ball x₀ R
        · rw [Metric.mem_ball, dist_eq_norm] at hB
          unfold gradUBarrier
          rw [if_pos hB, partialDeriv_congr_nhds (hq_eq_p_on_ball x (by linarith)), hp_deriv]
        · rw [hx hB, mul_zero, mul_zero]
      rw [heq1]
      have hweak := (hv.2.1 i).2 (partialDeriv i q) (isSmoothCompact_partialDeriv hq_sc)
      have hcomm : ∫ x, partialDeriv i q x * gv i x = ∫ x, gv i x * partialDeriv i q x := by
        congr 1; ext x; ring
      rw [hcomm]; linarith
    rw [integral_finsetSum Finset.univ (fun i _ => memLp_two_mul_integrable (huB_h1.2.1 i).1 (hv.2.1 i).1)]
    simp_rw [hterm, ← integral_neg]
    rw [← integral_finsetSum Finset.univ (fun i _ =>
      (show Integrable (fun x => -(v x * partialDeriv i (partialDeriv i q) x)) volume from
        (memLp_two_mul_integrable hv.1
          (memLp_of_smoothCompact (isSmoothCompact_partialDeriv (i := i)
            (isSmoothCompact_partialDeriv (i := i) hq_sc)))).neg))]
    refine integral_congr_ae (hv_supp.mono fun x hx => ?_)
    by_cases hB : x ∈ Metric.ball x₀ R
    · rw [Metric.mem_ball, dist_eq_norm] at hB
      have h2i : ∀ i : Fin N, partialDeriv i (partialDeriv i q) x = -1 / (N : ℝ) := by
        intro i
        have hevp : partialDeriv i q =ᶠ[𝓝 x] partialDeriv i p := by
          filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds
            (show ‖x - x₀‖ < R + 1 by linarith)] with y hy
          exact partialDeriv_congr_nhds (hq_eq_p_on_ball y hy)
        rw [partialDeriv_congr_nhds hevp, hp_deriv2]
      simp_rw [h2i]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']
    · simp [hx hB]

/-- Uniform `L^∞` and `H¹` bounds for any weak solution of `-Δu = 1` in `H₀¹(E)` with `E ⊆ B(x₀, R)`. -/
private lemma poissonSol_bounds {N : ℕ} (hN : 1 ≤ N) {x₀ : EN N} {R : ℝ} (hR : 0 < R)
    {E : Set (EN N)} (hEB : E ⊆ Metric.ball x₀ R)
    {u : EN N → ℝ} {gu : Fin N → EN N → ℝ} (hsol : IsPoissonSol E u gu) :
    (∀ᵐ x ∂volume, 0 ≤ u x) ∧
    (∀ᵐ x ∂volume, u x ≤ R ^ 2 / (2 * (N : ℝ))) ∧
    ∫ x, (∑ i : Fin N, (gu i x) ^ 2) = ∫ x, u x ∧
    ∫ x, (∑ i : Fin N, (gu i x) ^ 2) ≤ (R ^ 2 / (2 * (N : ℝ))) * (volume (Metric.ball x₀ R)).toReal := by
  obtain ⟨hu_h01, hweak⟩ := hsol
  obtain ⟨hu_h1, uTilde, hu_ae, hu_qc, hu_cap0⟩ := hu_h01
  obtain ⟨huB_h1, huB_cont, huB_nn, huB_le, huB_pde⟩ := uBarrier_properties hN x₀ hR
  -- 1. u ≥ 0 a.e. by testing with v = max 0 (-u) ∈ H₀¹(E)
  have hu_nonneg : ∀ᵐ x ∂volume, 0 ≤ u x := by
    have hv_h1 := inH01RN_posPart (inH01RN_neg hu_h1)
    have hv_h01 : InH01 E (fun x => max 0 (-u x)) (fun i x => if 0 < -u x then -gu i x else 0) := by
      refine ⟨hv_h1, fun x => max 0 (-uTilde x),
        hu_ae.mono fun x hx => by dsimp only; rw [hx],
        isQuasiContinuous_comp_continuous (isQuasiContinuous_comp_continuous hu_qc continuous_neg)
          (continuous_const.max continuous_id), ?_⟩
      have hsub : {x : EN N | x ∉ E ∧ max 0 (-uTilde x) ≠ 0} ⊆ {x : EN N | x ∉ E ∧ uTilde x ≠ 0} := by
        intro x ⟨hxE, hne⟩
        refine ⟨hxE, fun h0 => hne (by simp [h0])⟩
      exact le_antisymm ((cap_mono hsub).trans (le_of_eq hu_cap0)) bot_le
    have hpde := isPoissonSol_integral_eq ⟨⟨hu_h1, uTilde, hu_ae, hu_qc, hu_cap0⟩, hweak⟩ hv_h01
    have hlhs : ∫ x, (∑ i : Fin N, gu i x * (if 0 < -u x then -gu i x else 0)) =
        - ∫ x, (∑ i : Fin N, (if 0 < -u x then -gu i x else 0) ^ 2) := by
      rw [← integral_neg]
      congr 1; ext x; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have hgrad_le0 : ∫ x, (∑ i : Fin N, (if 0 < -u x then -gu i x else 0) ^ 2) ≤ 0 := by
      have hrhs_nn : 0 ≤ ∫ x, max 0 (-u x) := integral_nonneg (fun _ => le_max_left _ _)
      linarith
    have hv_supp : ∀ᵐ x ∂volume, x ∉ Metric.ball x₀ R → max 0 (-u x) = 0 :=
      (inH01_ae_zero_outside hv_h01).mono fun x hx hB => hx (fun hE => hB (hEB hE))
    have hpoinc := poincare_ball hN hR hv_h1 hv_supp
    have hv2_zero : ∫ x, (max 0 (-u x)) ^ 2 = 0 :=
      le_antisymm (hpoinc.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hgrad_le0))
        (integral_nonneg (fun _ => sq_nonneg _))
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hv_h1.1.integrable_sq).mp hv2_zero
    filter_upwards [hae0] with x hx
    have h0 : max 0 (-u x) = 0 := sq_eq_zero_iff.mp hx
    linarith [le_max_right (0 : ℝ) (-u x)]
  -- 2. u ≤ uBarrier x₀ R a.e. by testing with w = max 0 (u - uBarrier x₀ R) ∈ H₀¹(E)
  have hu_le_B : ∀ᵐ x ∂volume, u x ≤ R ^ 2 / (2 * (N : ℝ)) := by
    have hsub_h1 := inH01RN_sub hu_h1 huB_h1
    have hw_h1 := inH01RN_posPart hsub_h1
    have hw_h01 : InH01 E (fun x => max 0 (u x - uBarrier x₀ R x))
        (fun i x => if 0 < u x - uBarrier x₀ R x then gu i x - gradUBarrier x₀ R i x else 0) := by
      refine ⟨hw_h1, fun x => max 0 (uTilde x - uBarrier x₀ R x),
        hu_ae.mono fun x hx => by dsimp only; rw [hx],
        isQuasiContinuous_comp_continuous
          (isQuasiContinuous_binop hu_qc (isQuasiContinuous_of_continuous huB_cont)
            (continuous_fst.sub continuous_snd))
          (continuous_const.max continuous_id), ?_⟩
      have hsub : {x : EN N | x ∉ E ∧ max 0 (uTilde x - uBarrier x₀ R x) ≠ 0} ⊆
          {x : EN N | x ∉ E ∧ uTilde x ≠ 0} := by
        intro x ⟨hxE, hne⟩
        refine ⟨hxE, fun h0 => hne ?_⟩
        rw [h0, zero_sub, max_eq_left (neg_nonpos.mpr (huB_nn x))]
      exact le_antisymm ((cap_mono hsub).trans (le_of_eq hu_cap0)) bot_le
    have hw_supp : ∀ᵐ x ∂volume, x ∉ Metric.ball x₀ R → max 0 (u x - uBarrier x₀ R x) = 0 :=
      (inH01_ae_zero_outside hw_h01).mono fun x hx hB => hx (fun hE => hB (hEB hE))
    have hpde1 := isPoissonSol_integral_eq ⟨⟨hu_h1, uTilde, hu_ae, hu_qc, hu_cap0⟩, hweak⟩ hw_h01
    have hpde2 := huB_pde _ _ hw_h1 hw_supp
    have hdiff_zero : ∫ x, (∑ i : Fin N,
        (if 0 < u x - uBarrier x₀ R x then gu i x - gradUBarrier x₀ R i x else 0) ^ 2) = 0 := by
      have heq : (fun x => ∑ i : Fin N,
          (if 0 < u x - uBarrier x₀ R x then gu i x - gradUBarrier x₀ R i x else 0) ^ 2) =
          fun x => (∑ i : Fin N, gu i x *
            (if 0 < u x - uBarrier x₀ R x then gu i x - gradUBarrier x₀ R i x else 0)) -
          (∑ i : Fin N, gradUBarrier x₀ R i x *
            (if 0 < u x - uBarrier x₀ R x then gu i x - gradUBarrier x₀ R i x else 0)) := by
        ext x; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [heq, integral_sub
        (integrable_finsetSum Finset.univ fun i _ => memLp_two_mul_integrable (hu_h1.2.1 i).1 (hw_h1.2.1 i).1)
        (integrable_finsetSum Finset.univ fun i _ => memLp_two_mul_integrable (huB_h1.2.1 i).1 (hw_h1.2.1 i).1),
        hpde1, hpde2, sub_self]
    have hpoinc := poincare_ball hN hR hw_h1 hw_supp
    rw [hdiff_zero, mul_zero] at hpoinc
    have hw2_zero : ∫ x, (max 0 (u x - uBarrier x₀ R x)) ^ 2 = 0 :=
      le_antisymm hpoinc (integral_nonneg (fun _ => sq_nonneg _))
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hw_h1.1.integrable_sq).mp hw2_zero
    filter_upwards [hae0] with x hx
    have h0 : max 0 (u x - uBarrier x₀ R x) = 0 := sq_eq_zero_iff.mp hx
    have hle1 : u x ≤ uBarrier x₀ R x := by linarith [le_max_right (0 : ℝ) (u x - uBarrier x₀ R x)]
    exact hle1.trans (huB_le x)
  -- 3. Energy identity & uniform H¹ bound
  have henergy : ∫ x, (∑ i : Fin N, (gu i x) ^ 2) = ∫ x, u x := by
    have hpde := isPoissonSol_integral_eq ⟨⟨hu_h1, uTilde, hu_ae, hu_qc, hu_cap0⟩, hweak⟩
      ⟨hu_h1, uTilde, hu_ae, hu_qc, hu_cap0⟩
    simpa [sq] using hpde
  have hbound : ∫ x, (∑ i : Fin N, (gu i x) ^ 2) ≤
      (R ^ 2 / (2 * (N : ℝ))) * (volume (Metric.ball x₀ R)).toReal := by
    rw [henergy]
    have hB_eq : ∫ x, u x = ∫ x in Metric.ball x₀ R, u x := by
      symm
      refine setIntegral_eq_integral_of_inH01 ?_
      filter_upwards [inH01_ae_zero_outside ⟨hu_h1, uTilde, hu_ae, hu_qc, hu_cap0⟩] with x hx hB
      exact hx (fun hE => hB (hEB hE))
    rw [hB_eq]
    have hu_int : IntegrableOn u (Metric.ball x₀ R) volume :=
      (integrable_of_inH01_subset_ball hEB ⟨hu_h1, uTilde, hu_ae, hu_qc, hu_cap0⟩).integrableOn
    have hle_B : ∫ x in Metric.ball x₀ R, u x ≤ ∫ _x in Metric.ball x₀ R, (R ^ 2 / (2 * (N : ℝ))) :=
      setIntegral_mono_ae_restrict hu_int (integrableOn_const measure_ball_lt_top.ne)
        (ae_restrict_of_ae hu_le_B)
    refine hle_B.trans ?_
    rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
  exact ⟨hu_nonneg, hu_le_B, henergy, hbound⟩

/-! ### Section 5: Symmetrized Energy Comparison and Proof of `OMA.S_mo_391993.main` -/

private noncomputable def energyJ {N : ℕ} (v : EN N → ℝ) (gv : Fin N → EN N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x, ∑ i : Fin N, (gv i x) ^ 2) - ∫ x, v x

private lemma energyJ_expansion {N : ℕ} {x₀ : EN N} {R : ℝ} {E : Set (EN N)}
    (hEB : E ⊆ Metric.ball x₀ R)
    {u v : EN N → ℝ} {gu gv : Fin N → EN N → ℝ}
    (hsol : IsPoissonSol E u gu) (hv : InH01 E v gv) :
    energyJ v gv = energyJ u gu + (1 / 2 : ℝ) * ∫ x, ∑ i : Fin N, (gv i x - gu i x) ^ 2 := by
  have hdiff_h01 : InH01 E (fun x => v x - u x) (fun i x => gv i x - gu i x) := by
    obtain ⟨hu_h1, uT, hu_ae, hu_qc, hu_cap⟩ := hsol.1
    obtain ⟨hv_h1, vT, hv_ae, hv_qc, hv_cap⟩ := hv
    refine ⟨inH01RN_sub hv_h1 hu_h1, fun x => vT x - uT x,
      by filter_upwards [hv_ae, hu_ae] with x h1 h2; simp [h1, h2],
      isQuasiContinuous_binop hv_qc hu_qc (continuous_fst.sub continuous_snd), ?_⟩
    have hsub : {x : EN N | x ∉ E ∧ vT x - uT x ≠ 0} ⊆
        {x : EN N | x ∉ E ∧ vT x ≠ 0} ∪ {x : EN N | x ∉ E ∧ uT x ≠ 0} := by
      intro x ⟨hxE, hne⟩
      by_cases h1 : vT x = 0
      · exact Or.inr ⟨hxE, fun h2 => hne (by simp [h1, h2])⟩
      · exact Or.inl ⟨hxE, h1⟩
    exact le_antisymm ((cap_mono hsub).trans (le_of_eq (cap_union_eq_zero hv_cap hu_cap))) bot_le
  -- Note: fix ae line above cleanly using filter_upwards in a separate helper; actually rewrite inline:
  have hpde := isPoissonSol_integral_eq hsol hdiff_h01
  have hu_int : Integrable u volume := integrable_of_inH01_subset_ball hEB hsol.1
  have hv_int : Integrable v volume := integrable_of_inH01_subset_ball hEB hv
  have hg_v : Integrable (fun x => ∑ i : Fin N, (gv i x) ^ 2) volume :=
    integrable_finsetSum Finset.univ fun i _ => (hv.1.2.1 i).1.integrable_sq
  have hg_u : Integrable (fun x => ∑ i : Fin N, (gu i x) ^ 2) volume :=
    integrable_finsetSum Finset.univ fun i _ => (hsol.1.1.2.1 i).1.integrable_sq
  have hg_d : Integrable (fun x => ∑ i : Fin N, (gv i x - gu i x) ^ 2) volume :=
    integrable_finsetSum Finset.univ fun i _ => ((hv.1.2.1 i).1.sub (hsol.1.1.2.1 i).1).integrable_sq
  have hg_cross : Integrable (fun x => ∑ i : Fin N, gu i x * (gv i x - gu i x)) volume :=
    integrable_finsetSum Finset.univ fun i _ =>
      memLp_two_mul_integrable (hsol.1.1.2.1 i).1 ((hv.1.2.1 i).1.sub (hsol.1.1.2.1 i).1)
  have hgrad_split : ∫ x, ∑ i : Fin N, (gv i x) ^ 2 =
      (∫ x, ∑ i : Fin N, (gu i x) ^ 2) +
      2 * (∫ x, ∑ i : Fin N, gu i x * (gv i x - gu i x)) +
      (∫ x, ∑ i : Fin N, (gv i x - gu i x) ^ 2) := by
    rw [← integral_const_mul, ← integral_add hg_u (integrable_fun_const_mul 2 hg_cross),
      ← integral_add (integrable_fun_add hg_u (integrable_fun_const_mul 2 hg_cross)) hg_d]
    congr 1; ext x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hlin_split : ∫ x, (v x - u x) = (∫ x, v x) - (∫ x, u x) := integral_sub hv_int hu_int
  unfold energyJ
  linarith

private lemma main_proof :
    ∀ (N : ℕ), 1 ≤ N →
    ∀ (x₀ : EN N) (R : ℝ), 0 < R →
    ∀ (A : Set (EN N)) (An : ℕ → Set (EN N)),
      IsQuasiOpen A → A ⊆ Metric.ball x₀ R →
      (∀ n, IsQuasiOpen (An n)) → (∀ n, An n ⊆ Metric.ball x₀ R) →
      Tendsto (fun n => cap (symmDiff A (An n))) atTop (𝓝 0) →
    ∀ (uA : EN N → ℝ) (gradUA : Fin N → EN N → ℝ)
      (un : ℕ → EN N → ℝ) (gradUn : ℕ → Fin N → EN N → ℝ),
      IsPoissonSol A uA gradUA → (∀ n, IsPoissonSol (An n) (un n) (gradUn n)) →
      Tendsto (fun n => ∫ x in Metric.ball x₀ R, (un n x - uA x) ^ 2) atTop (𝓝 0) := by
  intro N hN x₀ R hR A An _hA_qo hAB _hAn_qo hAnB hcap_lim uA gradUA un gradUn hsolA hsolAn
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set M : ℝ := R ^ 2 / (2 * (N : ℝ))
  have hM_nn : 0 ≤ M := by positivity
  set volB : ℝ := (volume (Metric.ball x₀ R)).toReal
  have hvolB_nn : 0 ≤ volB := ENNReal.toReal_nonneg
  obtain ⟨huA_nn, huA_le, _huA_en, huA_H1⟩ := poissonSol_bounds hN hR hAB hsolA
  have hun_bds := fun n => poissonSol_bounds hN hR (hAnB n) (hsolAn n)
  have huA_abs : ∀ᵐ x ∂volume, |uA x| ≤ M := by
    filter_upwards [huA_nn, huA_le] with x h1 h2; rw [abs_of_nonneg h1]; exact h2
  have hun_abs : ∀ n, ∀ᵐ x ∂volume, |un n x| ≤ M := fun n => by
    filter_upwards [(hun_bds n).1, (hun_bds n).2.1] with x h1 h2; rw [abs_of_nonneg h1]; exact h2
  -- Extract capacity cutoff sequence w_n ∈ H₀¹(ℝ^N) with 0 ≤ w_n ≤ 1, w̃_n = 1 q.e. on A △ A_n, ‖w_n‖_{H¹} → 0
  have hev_fin : ∀ᶠ n in atTop, cap (symmDiff A (An n)) < ENNReal.ofReal 1 :=
    (tendsto_order.mp hcap_lim).2 (ENNReal.ofReal 1) (ENNReal.ofReal_pos.mpr zero_lt_one)
  have hcap_toReal_lim : Tendsto (fun n => (cap (symmDiff A (An n))).toReal + 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (cap (symmDiff A (An n))).toReal) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = (0 : ℝ≥0∞).toReal := by simp
      rw [h0]
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hcap_lim
    simpa using h1.add tendsto_one_div_add_atTop_nhds_zero_nat
  -- Define cutoff step for any n with cap(A △ A_n) < ⊤
  have hcut : ∀ n, cap (symmDiff A (An n)) < ENNReal.ofReal 1 →
      ∃ (w : EN N → ℝ) (gw : Fin N → EN N → ℝ) (wT : EN N → ℝ),
        InH01RN w gw ∧ wT =ᵐ[volume] w ∧ IsQuasiContinuous wT ∧
        (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
        cap {x ∈ symmDiff A (An n) | wT x ≠ 1} = 0 ∧
        (∫ x, (w x) ^ 2 + ∑ i : Fin N, (gw i x) ^ 2) <
          (cap (symmDiff A (An n))).toReal + 1 / (n + 1 : ℝ) := by
    intro n hlt1
    have hne_top : cap (symmDiff A (An n)) ≠ ⊤ := ne_top_of_lt (hlt1.trans_le le_top)
    have hlt_c : cap (symmDiff A (An n)) < ENNReal.ofReal ((cap (symmDiff A (An n))).toReal + 1 / (n + 1 : ℝ)) := by
      nth_rw 1 [← ENNReal.ofReal_toReal hne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
    obtain ⟨w0, gw0, U, hw0, hUo, hsymU, hgeU, hnorm0⟩ := exists_competitor_of_cap_lt hlt_c
    have hw_cl := inH01RN_clamp01 hw0
    obtain ⟨wT, hwT_ae, hwT_qc⟩ := exists_qc_rep hw_cl
    have hw_eq1_U : ∀ᵐ x ∂(volume.restrict U), wT x = 1 := by
      filter_upwards [ae_restrict_of_ae hwT_ae, hgeU] with x hxw hge
      rw [hxw, max_eq_right (by linarith), min_eq_left hge]
    have hcap_U0 : cap {x ∈ U | wT x ≠ 1} = 0 := cap_ae_one_on_open_eq_zero hUo hwT_qc hw_eq1_U
    have hcap_sym0 : cap {x ∈ symmDiff A (An n) | wT x ≠ 1} = 0 :=
      le_antisymm ((cap_mono (E2 := {x ∈ U | wT x ≠ 1}) (fun x hx => ⟨hsymU hx.1, hx.2⟩)).trans
        (le_of_eq hcap_U0)) bot_le
    have hnorm_le : ∫ x, ((min 1 (max 0 (w0 x))) ^ 2 +
        ∑ i : Fin N, (if 0 < w0 x ∧ w0 x ≤ 1 then gw0 i x else 0) ^ 2) ≤
        ∫ x, ((w0 x) ^ 2 + ∑ i : Fin N, (gw0 i x) ^ 2) := by
      refine integral_mono
        (hw_cl.1.integrable_sq.add (integrable_finsetSum Finset.univ fun i _ => (hw_cl.2.1 i).1.integrable_sq))
        (hw0.1.integrable_sq.add (integrable_finsetSum Finset.univ fun i _ => (hw0.2.1 i).1.integrable_sq))
        (fun x => ?_)
      have h1 : (min 1 (max 0 (w0 x))) ^ 2 ≤ (w0 x) ^ 2 := by
        rcases le_or_gt (w0 x) 0 with h | h
        · rw [max_eq_left h, min_eq_right zero_le_one, zero_pow two_ne_zero]; exact sq_nonneg _
        · rw [max_eq_right h.le]
          have hnn : 0 ≤ min 1 (w0 x) := le_min zero_le_one h.le
          have hle : min 1 (w0 x) ≤ w0 x := min_le_right _ _
          nlinarith
      have h2 : ∑ i : Fin N, (if 0 < w0 x ∧ w0 x ≤ 1 then gw0 i x else 0) ^ 2 ≤
          ∑ i : Fin N, (gw0 i x) ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          split_ifs
          · exact le_rfl
          · rw [zero_pow two_ne_zero]; exact sq_nonneg _
      linarith
    exact ⟨_, _, wT, hw_cl, hwT_ae, hwT_qc,
      fun x => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
      hcap_sym0, hnorm_le.trans_lt hnorm0⟩
  -- For all n (using trivial 0 cutoff when cap ≥ 1, which happens only finitely often):
  have hex_w : ∀ n : ℕ, ∃ (w : EN N → ℝ) (gw : Fin N → EN N → ℝ) (wT : EN N → ℝ),
      InH01RN w gw ∧ wT =ᵐ[volume] w ∧ IsQuasiContinuous wT ∧
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      (cap (symmDiff A (An n)) < ENNReal.ofReal 1 →
        cap {x ∈ symmDiff A (An n) | wT x ≠ 1} = 0 ∧
        (∫ x, (w x) ^ 2 + ∑ i : Fin N, (gw i x) ^ 2) <
          (cap (symmDiff A (An n))).toReal + 1 / (n + 1 : ℝ)) := by
    intro n
    by_cases h : cap (symmDiff A (An n)) < ENNReal.ofReal 1
    · obtain ⟨w, gw, wT, h1, h2, h3, h4, h5, h6⟩ := hcut n h
      exact ⟨w, gw, wT, h1, h2, h3, h4, fun _ => ⟨h5, h6⟩⟩
    · exact ⟨fun _ => 0, fun _ _ => 0, fun _ => 0, inH01RN_zero, EventuallyEq.rfl,
        isQuasiContinuous_of_continuous continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩,
        fun h' => absurd h' h⟩
  choose w gw wT hw_h1 hwT_ae hwT_qc hw_01 hw_good using hex_w
  -- Deduce ‖w_n‖_{L²}² → 0 and ‖∇w_n‖_{L²}² → 0
  have hw_L2_lim : Tendsto (fun n => ∫ x, (w n x) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)) ?_ hcap_toReal_lim
    filter_upwards [hev_fin] with n hn
    have hlt := (hw_good n hn).2
    have hle : ∫ x, (w n x) ^ 2 ≤ ∫ x, ((w n x) ^ 2 + ∑ i : Fin N, (gw n i x) ^ 2) :=
      integral_mono (hw_h1 n).1.integrable_sq
        ((hw_h1 n).1.integrable_sq.add (integrable_finsetSum Finset.univ fun i _ => ((hw_h1 n).2.1 i).1.integrable_sq))
        (fun x => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact hle.trans hlt.le
  have hgw_L2_lim : Tendsto (fun n => ∫ x, ∑ i : Fin N, (gw n i x) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      ?_ hcap_toReal_lim
    filter_upwards [hev_fin] with n hn
    have hlt := (hw_good n hn).2
    have hle : ∫ x, (∑ i : Fin N, (gw n i x) ^ 2) ≤ ∫ x, ((w n x) ^ 2 + ∑ i : Fin N, (gw n i x) ^ 2) :=
      integral_mono (integrable_finsetSum Finset.univ fun i _ => ((hw_h1 n).2.1 i).1.integrable_sq)
        ((hw_h1 n).1.integrable_sq.add (integrable_finsetSum Finset.univ fun i _ => ((hw_h1 n).2.1 i).1.integrable_sq))
        (fun x => le_add_of_nonneg_left (sq_nonneg _))
    exact hle.trans hlt.le
  -- Define competitors ψ_n = (1 - w_n) u_A and φ_n = (1 - w_n) u_n
  set ψ : ℕ → EN N → ℝ := fun n x => uA x - w n x * uA x
  set gψ : ℕ → Fin N → EN N → ℝ := fun n i x => gradUA i x - (w n x * gradUA i x + uA x * gw n i x)
  set φ : ℕ → EN N → ℝ := fun n x => un n x - w n x * un n x
  set gφ : ℕ → Fin N → EN N → ℝ := fun n i x => gradUn n i x - (w n x * gradUn n i x + un n x * gw n i x)
  have hw_abs : ∀ n, ∀ᵐ x ∂volume, |w n x| ≤ 1 := fun n =>
    Eventually.of_forall fun x => by rw [abs_of_nonneg (hw_01 n x).1]; exact (hw_01 n x).2
  have hψ_h1 : ∀ n, InH01RN (ψ n) (gψ n) := fun n =>
    inH01RN_sub hsolA.1.1 (inH01RN_mul_bounded zero_le_one hM_nn (hw_h1 n) hsolA.1.1 (hw_abs n) huA_abs)
  have hφ_h1 : ∀ n, InH01RN (φ n) (gφ n) := fun n =>
    inH01RN_sub (hsolAn n).1.1 (inH01RN_mul_bounded zero_le_one hM_nn (hw_h1 n) (hsolAn n).1.1 (hw_abs n) (hun_abs n))
  -- Eventually ψ_n ∈ H₀¹(A_n) and φ_n ∈ H₀¹(A)
  have hψ_h01 : ∀ᶠ n in atTop, InH01 (An n) (ψ n) (gψ n) := by
    filter_upwards [hev_fin] with n hn
    obtain ⟨_, uAT, huAT_ae, huAT_qc, huAT_cap⟩ := hsolA.1
    refine ⟨hψ_h1 n, fun x => uAT x - wT n x * uAT x, ?_,
      isQuasiContinuous_binop huAT_qc (isQuasiContinuous_binop (hwT_qc n) huAT_qc (continuous_fst.mul continuous_snd))
        (continuous_fst.sub continuous_snd), ?_⟩
    · filter_upwards [huAT_ae, hwT_ae n] with x h1 h2; simp [ψ, h1, h2]
    · have hsub : {x : EN N | x ∉ An n ∧ uAT x - wT n x * uAT x ≠ 0} ⊆
          {x : EN N | x ∉ A ∧ uAT x ≠ 0} ∪ {x ∈ symmDiff A (An n) | wT n x ≠ 1} := by
        intro x ⟨hxAn, hne⟩
        have hu_ne : uAT x ≠ 0 := fun h0 => hne (by simp [h0])
        have hw_ne : wT n x ≠ 1 := fun h1 => hne (by simp [h1])
        by_cases hxA : x ∈ A
        · exact Or.inr ⟨Or.inl ⟨hxA, hxAn⟩, hw_ne⟩
        · exact Or.inl ⟨hxA, hu_ne⟩
      exact le_antisymm ((cap_mono hsub).trans (le_of_eq (cap_union_eq_zero huAT_cap (hw_good n hn).1))) bot_le
  have hφ_h01 : ∀ᶠ n in atTop, InH01 A (φ n) (gφ n) := by
    filter_upwards [hev_fin] with n hn
    obtain ⟨_, unT, hunT_ae, hunT_qc, hunT_cap⟩ := (hsolAn n).1
    refine ⟨hφ_h1 n, fun x => unT x - wT n x * unT x, ?_,
      isQuasiContinuous_binop hunT_qc (isQuasiContinuous_binop (hwT_qc n) hunT_qc (continuous_fst.mul continuous_snd))
        (continuous_fst.sub continuous_snd), ?_⟩
    · filter_upwards [hunT_ae, hwT_ae n] with x h1 h2; simp [φ, h1, h2]
    · have hsub : {x : EN N | x ∉ A ∧ unT x - wT n x * unT x ≠ 0} ⊆
          {x : EN N | x ∉ An n ∧ unT x ≠ 0} ∪ {x ∈ symmDiff A (An n) | wT n x ≠ 1} := by
        intro x ⟨hxA, hne⟩
        have hu_ne : unT x ≠ 0 := fun h0 => hne (by simp [h0])
        have hw_ne : wT n x ≠ 1 := fun h1 => hne (by simp [h1])
        by_cases hxAn : x ∈ An n
        · exact Or.inr ⟨Or.inr ⟨hxAn, hxA⟩, hw_ne⟩
        · exact Or.inl ⟨hxAn, hu_ne⟩
      exact le_antisymm ((cap_mono hsub).trans (le_of_eq (cap_union_eq_zero hunT_cap (hw_good n hn).1))) bot_le
  -- Step 3a: J(ψ_n) → J(u_A)
  have hJψ_lim : Tendsto (fun n => energyJ (ψ n) (gψ n)) atTop (𝓝 (energyJ uA gradUA)) := by
    -- Linear term: ∫ ψ_n = ∫ u_A - ∫ w_n u_A → ∫ u_A
    have hlin_lim : Tendsto (fun n => ∫ x, ψ n x) atTop (𝓝 (∫ x, uA x)) := by
      have hwu_lim : Tendsto (fun n => ∫ x, w n x * uA x) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n => Real.sqrt (∫ x, (uA x) ^ 2) * Real.sqrt (∫ x, (w n x) ^ 2))
          (fun n => ?_) (by simpa using ((Real.continuous_sqrt.tendsto 0).comp hw_L2_lim).const_mul _)
        rw [Real.norm_eq_abs, show (fun x => w n x * uA x) = fun x => uA x * w n x from by ext x; ring]
        exact cauchy_schwarz_integral hsolA.1.1.1.integrable_sq (hw_h1 n).1.integrable_sq
          (memLp_two_mul_integrable hsolA.1.1.1 (hw_h1 n).1)
      have heq : ∀ n, ∫ x, ψ n x = (∫ x, uA x) - ∫ x, w n x * uA x := fun n =>
        integral_sub (integrable_of_inH01_subset_ball hAB hsolA.1)
          (memLp_two_mul_integrable (hw_h1 n).1 hsolA.1.1.1)
      simp_rw [heq]
      simpa using tendsto_const_nhds.sub hwu_lim
    -- Gradient term: for each i, ∫ (gψ n i - gradUA i)^2 → 0, hence ∫ (gψ n i)^2 → ∫ (gradUA i)^2
    have hgrad_diff_lim : ∀ i : Fin N, Tendsto (fun n => ∫ x, (gψ n i x - gradUA i x) ^ 2) atTop (𝓝 0) := by
      intro i
      have ht1 : Tendsto (fun n => ∫ x, (w n x * gradUA i x) ^ 2) atTop (𝓝 0) :=
        l2_mul_bounded_tendsto_zero (C := 1) zero_le_one
          (fun n => (hw_h1 n).1.aestronglyMeasurable) hw_abs
          (fun n => (hw_h1 n).1.integrable_sq) hw_L2_lim (hsolA.1.1.2.1 i).1
      have ht2 : Tendsto (fun n => ∫ x, (uA x * gw n i x) ^ 2) atTop (𝓝 0) := by
        have hgw_i_lim : Tendsto (fun n => ∫ x, (gw n i x) ^ 2) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hgw_L2_lim
          exact integral_mono ((hw_h1 n).2.1 i).1.integrable_sq
            (integrable_finsetSum Finset.univ fun j _ => ((hw_h1 n).2.1 j).1.integrable_sq)
            (fun x => Finset.single_le_sum (f := fun j => (gw n j x) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_)
          (by simpa using hgw_i_lim.const_mul (M ^ 2))
        have hint_l : Integrable (fun x => (uA x * gw n i x) ^ 2) volume := by
          have hm := hsolA.1.1.1.aestronglyMeasurable.mul ((hw_h1 n).2.1 i).1.aestronglyMeasurable
          refine Integrable.mono' (((hw_h1 n).2.1 i).1.integrable_sq.const_mul (M ^ 2)) (hm.pow 2) ?_
          filter_upwards [huA_abs] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
          have hsq : (uA x) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        rw [← integral_const_mul]
        refine integral_mono_ae hint_l (((hw_h1 n).2.1 i).1.integrable_sq.const_mul (M ^ 2)) ?_
        filter_upwards [huA_abs] with x hx
        rw [mul_pow]
        have hsq : (uA x) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      have hupper : Tendsto (fun n => (2 * ∫ x, (w n x * gradUA i x) ^ 2) +
          (2 * ∫ x, (uA x * gw n i x) ^ 2)) atTop (𝓝 0) := by
        simpa using (ht1.const_mul 2).add (ht2.const_mul 2)
      refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hupper
      have hint1 : Integrable (fun x => (w n x * gradUA i x) ^ 2) volume := by
        have hm := (hw_h1 n).1.aestronglyMeasurable.mul (hsolA.1.1.2.1 i).1.aestronglyMeasurable
        refine Integrable.mono' (hsolA.1.1.2.1 i).1.integrable_sq (hm.pow 2) ?_
        filter_upwards [hw_abs n] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
        have hsq : (w n x) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (w n x)]
        calc (w n x) ^ 2 * (gradUA i x) ^ 2 ≤ 1 * (gradUA i x) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          _ = (gradUA i x) ^ 2 := one_mul _
      have hint2 : Integrable (fun x => (uA x * gw n i x) ^ 2) volume := by
        have hm := hsolA.1.1.1.aestronglyMeasurable.mul ((hw_h1 n).2.1 i).1.aestronglyMeasurable
        refine Integrable.mono' (((hw_h1 n).2.1 i).1.integrable_sq.const_mul (M ^ 2)) (hm.pow 2) ?_
        filter_upwards [huA_abs] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
        have hsq : (uA x) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (integrable_fun_const_mul 2 hint1) (integrable_fun_const_mul 2 hint2)]
      refine integral_mono (integrable_sq_sub ((hψ_h1 n).2.1 i).1 (hsolA.1.1.2.1 i).1)
        (integrable_fun_add (integrable_fun_const_mul 2 hint1) (integrable_fun_const_mul 2 hint2)) (fun x => ?_)
      have heq : gψ n i x - gradUA i x = -(w n x * gradUA i x + uA x * gw n i x) := by simp [gψ]
      rw [heq, neg_sq]
      nlinarith [sq_nonneg (w n x * gradUA i x - uA x * gw n i x)]
    have hgrad_lim : Tendsto (fun n => ∫ x, ∑ i : Fin N, (gψ n i x) ^ 2) atTop
        (𝓝 (∫ x, ∑ i : Fin N, (gradUA i x) ^ 2)) := by
      have heq1 : ∀ n, ∫ x, ∑ i : Fin N, (gψ n i x) ^ 2 = ∑ i : Fin N, ∫ x, (gψ n i x) ^ 2 :=
        fun n => integral_finsetSum Finset.univ fun i _ => ((hψ_h1 n).2.1 i).1.integrable_sq
      have heq2 : ∫ x, ∑ i : Fin N, (gradUA i x) ^ 2 = ∑ i : Fin N, ∫ x, (gradUA i x) ^ 2 :=
        integral_finsetSum Finset.univ fun i _ => (hsolA.1.1.2.1 i).1.integrable_sq
      simp_rw [heq1]; rw [heq2]
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      have hsqrt : Tendsto (fun n => Real.sqrt (∫ x, (gψ n i x) ^ 2)) atTop
          (𝓝 (Real.sqrt (∫ x, (gradUA i x) ^ 2))) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp (hgrad_diff_lim i)).2 (ε ^ 2) (sq_pos_of_pos hε))
        refine ⟨K, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have h1 : Real.sqrt (∫ x, (gψ n i x) ^ 2) = ‖((hψ_h1 n).2.1 i).1.toLp (gψ n i)‖ := by
          rw [← memLp_toLp_norm_sq, Real.sqrt_sq (norm_nonneg _)]
        have h2 : Real.sqrt (∫ x, (gradUA i x) ^ 2) = ‖(hsolA.1.1.2.1 i).1.toLp (gradUA i)‖ := by
          rw [← memLp_toLp_norm_sq, Real.sqrt_sq (norm_nonneg _)]
        have h3 : ‖((hψ_h1 n).2.1 i).1.toLp (gψ n i) - (hsolA.1.1.2.1 i).1.toLp (gradUA i)‖ =
            Real.sqrt (∫ x, (gψ n i x - gradUA i x) ^ 2) := by
          have hsub : ((hψ_h1 n).2.1 i).1.toLp (gψ n i) - (hsolA.1.1.2.1 i).1.toLp (gradUA i) =
              (memLp_fun_sub ((hψ_h1 n).2.1 i).1 (hsolA.1.1.2.1 i).1).toLp (fun x => gψ n i x - gradUA i x) := by
            ext1
            filter_upwards [Lp.coeFn_sub (((hψ_h1 n).2.1 i).1.toLp (gψ n i)) ((hsolA.1.1.2.1 i).1.toLp (gradUA i)),
              ((hψ_h1 n).2.1 i).1.coeFn_toLp, (hsolA.1.1.2.1 i).1.coeFn_toLp,
              (memLp_fun_sub ((hψ_h1 n).2.1 i).1 (hsolA.1.1.2.1 i).1).coeFn_toLp] with x ha hb hc hd
            rw [ha, Pi.sub_apply, hb, hc, hd]
          rw [hsub, ← memLp_toLp_norm_sq (memLp_fun_sub ((hψ_h1 n).2.1 i).1 (hsolA.1.1.2.1 i).1),
            Real.sqrt_sq (norm_nonneg _)]
        rw [h1, h2]
        calc |‖((hψ_h1 n).2.1 i).1.toLp (gψ n i)‖ - ‖(hsolA.1.1.2.1 i).1.toLp (gradUA i)‖|
            ≤ ‖((hψ_h1 n).2.1 i).1.toLp (gψ n i) - (hsolA.1.1.2.1 i).1.toLp (gradUA i)‖ :=
              abs_norm_sub_norm_le _ _
          _ = Real.sqrt (∫ x, (gψ n i x - gradUA i x) ^ 2) := h3
          _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (integral_nonneg (fun _ => sq_nonneg _)) (hK n hn)
          _ = ε := Real.sqrt_sq hε.le
      simpa [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] using hsqrt.pow 2
    exact (hgrad_lim.const_mul (1 / 2 : ℝ)).sub hlin_lim
  -- Step 3b: Show ∫ |∇(φ_n - u_A)|² → 0
  have hgrad_φ_lim : Tendsto (fun n => ∫ x, ∑ i : Fin N, (gφ n i x - gradUA i x) ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := ε / (2 * (M * volB + 1))
    have hδ_pos : 0 < δ := by positivity
    -- Bound J(φ_n) - J(u_n) ≤ (δ/2) M volB + ((1 + δ⁻¹)/2) M² ∫ |∇w_n|² + M √volB √(∫ w_n²)
    have hrem_lim : Tendsto (fun n =>
        ((energyJ (ψ n) (gψ n) - energyJ uA gradUA) +
         (((1 + δ⁻¹) / 2) * M ^ 2 * ∫ x, ∑ i : Fin N, (gw n i x) ^ 2) +
         M * Real.sqrt volB * Real.sqrt (∫ x, (w n x) ^ 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => energyJ (ψ n) (gψ n) - energyJ uA gradUA) atTop (𝓝 0) := by
        simpa using hJψ_lim.sub (tendsto_const_nhds (x := energyJ uA gradUA))
      have h2 := hgw_L2_lim.const_mul (((1 + δ⁻¹) / 2) * M ^ 2)
      have h3 := ((Real.continuous_sqrt.tendsto 0).comp hw_L2_lim).const_mul (M * Real.sqrt volB)
      simpa using (h1.add h2).add h3
    have hev_rem : ∀ᶠ n in atTop,
        (energyJ (ψ n) (gψ n) - energyJ uA gradUA) +
        (((1 + δ⁻¹) / 2) * M ^ 2 * ∫ x, ∑ i : Fin N, (gw n i x) ^ 2) +
        M * Real.sqrt volB * Real.sqrt (∫ x, (w n x) ^ 2) < ε / 4 :=
      (tendsto_order.mp hrem_lim).2 (ε / 4) (by linarith)
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hψ_h01.and (hφ_h01.and hev_rem))
    refine ⟨N0, fun n hn => ?_⟩
    obtain ⟨hψn, hφn, hrem_n⟩ := hN0 n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    -- Energy expansion for φ_n at u_A and for ψ_n at u_n
    have hexp_A := energyJ_expansion hAB hsolA hφn
    have hexp_n := energyJ_expansion (hAnB n) (hsolAn n) hψn
    have hJu_le : energyJ (un n) (gradUn n) ≤ energyJ (ψ n) (gψ n) := by
      have hnn : 0 ≤ ∫ x, ∑ i : Fin N, (gψ n i x - gradUn n i x) ^ 2 :=
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    -- Upper bound on J(φ_n) in terms of J(u_n)
    have hJφ_le : energyJ (φ n) (gφ n) ≤ energyJ (un n) (gradUn n) +
        (δ / 2) * (M * volB) +
        ((1 + δ⁻¹) / 2) * M ^ 2 * (∫ x, ∑ i : Fin N, (gw n i x) ^ 2) +
        M * Real.sqrt volB * Real.sqrt (∫ x, (w n x) ^ 2) := by
      -- Gradient bound: (gφ n i)^2 ≤ (1 + δ) (gradUn n i)^2 + (1 + δ⁻¹) M^2 (gw n i)^2 a.e.
      have hgφ_le : ∫ x, ∑ i : Fin N, (gφ n i x) ^ 2 ≤
          (1 + δ) * (∫ x, ∑ i : Fin N, (gradUn n i x) ^ 2) +
          (1 + δ⁻¹) * M ^ 2 * (∫ x, ∑ i : Fin N, (gw n i x) ^ 2) := by
        have hi1 : Integrable (fun x => ∑ i : Fin N, (gφ n i x) ^ 2) volume :=
          integrable_finsetSum Finset.univ fun i _ => ((hφ_h1 n).2.1 i).1.integrable_sq
        have hi2 : Integrable (fun x => ∑ i : Fin N, (gradUn n i x) ^ 2) volume :=
          integrable_finsetSum Finset.univ fun i _ => ((hsolAn n).1.1.2.1 i).1.integrable_sq
        have hi3 : Integrable (fun x => ∑ i : Fin N, (gw n i x) ^ 2) volume :=
          integrable_finsetSum Finset.univ fun i _ => ((hw_h1 n).2.1 i).1.integrable_sq
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (integrable_fun_const_mul (1 + δ) hi2) (integrable_fun_const_mul ((1 + δ⁻¹) * M ^ 2) hi3)]
        refine integral_mono_ae hi1
          (integrable_fun_add (integrable_fun_const_mul (1 + δ) hi2) (integrable_fun_const_mul ((1 + δ⁻¹) * M ^ 2) hi3)) ?_
        filter_upwards [hun_abs n] with x hxu
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have hrew : gφ n i x = (1 - w n x) * gradUn n i x - un n x * gw n i x := by simp [gφ]; ring
        rw [hrew]
        have hyoung : ∀ a b : ℝ, (a - b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
          intro a b
          have h1 : 0 ≤ (Real.sqrt δ * a + (Real.sqrt δ)⁻¹ * b) ^ 2 := sq_nonneg _
          have hsqd : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ_pos.le
          have hsqdi : (Real.sqrt δ)⁻¹ ^ 2 = δ⁻¹ := by rw [inv_pow, hsqd]
          have hmul : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ_pos).ne'
          nlinarith [show (Real.sqrt δ * a + (Real.sqrt δ)⁻¹ * b) ^ 2 =
            δ * a ^ 2 + 2 * a * b + δ⁻¹ * b ^ 2 by
              calc (Real.sqrt δ * a + (Real.sqrt δ)⁻¹ * b) ^ 2
                  = Real.sqrt δ ^ 2 * a ^ 2 + 2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * a * b +
                    (Real.sqrt δ)⁻¹ ^ 2 * b ^ 2 := by ring
                _ = δ * a ^ 2 + 2 * a * b + δ⁻¹ * b ^ 2 := by rw [hsqd, hsqdi, hmul]; ring]
        have h1mw : (1 - w n x) ^ 2 ≤ 1 := by
          have := hw_01 n x; nlinarith
        have hu2 : (un n x) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxu 2
        calc ((1 - w n x) * gradUn n i x - un n x * gw n i x) ^ 2
            ≤ (1 + δ) * ((1 - w n x) ^ 2 * (gradUn n i x) ^ 2) +
              (1 + δ⁻¹) * ((un n x) ^ 2 * (gw n i x) ^ 2) := by
                have := hyoung ((1 - w n x) * gradUn n i x) (un n x * gw n i x)
                linarith [mul_pow (1 - w n x) (gradUn n i x) 2, mul_pow (un n x) (gw n i x) 2]
          _ ≤ (1 + δ) * (1 * (gradUn n i x) ^ 2) + (1 + δ⁻¹) * (M ^ 2 * (gw n i x) ^ 2) := by
                have h1 : 0 ≤ 1 + δ := by positivity
                have h2 : 0 ≤ 1 + δ⁻¹ := by positivity
                gcongr
          _ = (1 + δ) * (gradUn n i x) ^ 2 + (1 + δ⁻¹) * M ^ 2 * (gw n i x) ^ 2 := by ring
      -- Linear term bound: ∫ w_n u_n ≤ M √volB √(∫ w_n²)
      have hlin_le : ∫ x, w n x * un n x ≤ M * Real.sqrt volB * Real.sqrt (∫ x, (w n x) ^ 2) := by
        have hcs := cauchy_schwarz_integral (hsolAn n).1.1.1.integrable_sq (hw_h1 n).1.integrable_sq
          (memLp_two_mul_integrable (hsolAn n).1.1.1 (hw_h1 n).1)
        have hcomm : ∫ x, w n x * un n x = ∫ x, un n x * w n x := by congr 1; ext x; ring
        have hun_L2_le : ∫ x, (un n x) ^ 2 ≤ M ^ 2 * volB := by
          have heqB : ∫ x, (un n x) ^ 2 = ∫ x in Metric.ball x₀ R, (un n x) ^ 2 := by
            symm
            refine setIntegral_eq_integral_of_inH01 ?_
            filter_upwards [inH01_ae_zero_outside (hsolAn n).1] with x hx hB
            rw [hx (fun hE => hB (hAnB n hE)), zero_pow two_ne_zero]
          rw [heqB]
          have hle1 : ∫ x in Metric.ball x₀ R, (un n x) ^ 2 ≤ ∫ _x in Metric.ball x₀ R, (M ^ 2) :=
            setIntegral_mono_ae_restrict (hsolAn n).1.1.1.integrable_sq.integrableOn
              (integrableOn_const measure_ball_lt_top.ne)
              (ae_restrict_of_ae ((hun_abs n).mono fun x hx => by
                dsimp only; rw [← sq_abs (un n x)]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2))
          refine hle1.trans ?_
          rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
        have hsqrt_u : Real.sqrt (∫ x, (un n x) ^ 2) ≤ M * Real.sqrt volB := by
          calc Real.sqrt (∫ x, (un n x) ^ 2) ≤ Real.sqrt (M ^ 2 * volB) := Real.sqrt_le_sqrt hun_L2_le
            _ = Real.sqrt (M ^ 2) * Real.sqrt volB := Real.sqrt_mul (sq_nonneg _) _
            _ = M * Real.sqrt volB := by rw [Real.sqrt_sq hM_nn]
        rw [hcomm]
        exact (le_abs_self _).trans (hcs.trans (mul_le_mul_of_nonneg_right hsqrt_u (Real.sqrt_nonneg _)))
      have hφ_int_eq : ∫ x, φ n x = (∫ x, un n x) - ∫ x, w n x * un n x :=
        integral_sub (integrable_of_inH01_subset_ball (hAnB n) (hsolAn n).1)
          (memLp_two_mul_integrable (hw_h1 n).1 (hsolAn n).1.1.1)
      have hun_H1_bd : ∫ x, ∑ i : Fin N, (gradUn n i x) ^ 2 ≤ M * volB := (hun_bds n).2.2.2
      unfold energyJ
      rw [hφ_int_eq]
      nlinarith
    have hδ_term : δ * (M * volB) < ε / 2 := by
      have h1 : M * volB < M * volB + 1 := by linarith
      have h2 : δ * (M * volB) < δ * (M * volB + 1) := mul_lt_mul_of_pos_left h1 hδ_pos
      have h3 : δ * (M * volB + 1) = ε / 2 := by simp only [δ]; field_simp
      linarith
    linarith
  -- Step 4: Finish via Poincaré on B and ‖u_n - φ_n‖_{L²} = ‖w_n u_n‖_{L²} → 0
  have hφ_uA_L2 : Tendsto (fun n => ∫ x, (φ n x - uA x) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)) ?_
      (by simpa using hgrad_φ_lim.const_mul ((4 * R) ^ 2))
    filter_upwards [hφ_h01] with n hφn
    have hdiff_h1 := inH01RN_sub (hφ_h1 n) hsolA.1.1
    have hdiff_supp : ∀ᵐ x ∂volume, x ∉ Metric.ball x₀ R → φ n x - uA x = 0 := by
      filter_upwards [inH01_ae_zero_outside hφn, inH01_ae_zero_outside hsolA.1] with x h1 h2 hB
      have hA : x ∉ A := fun h => hB (hAB h)
      rw [h1 hA, h2 hA, sub_self]
    exact poincare_ball hN hR hdiff_h1 hdiff_supp
  have hun_φ_L2 : Tendsto (fun n => ∫ x, (un n x - φ n x) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_)
      (by simpa using hw_L2_lim.const_mul (M ^ 2))
    have heq : (fun x => (un n x - φ n x) ^ 2) = fun x => (w n x * un n x) ^ 2 := by
      ext x; simp [φ]
    rw [heq, ← integral_const_mul]
    have hint_l : Integrable (fun x => (w n x * un n x) ^ 2) volume := by
      have hm := (hw_h1 n).1.aestronglyMeasurable.mul (hsolAn n).1.1.1.aestronglyMeasurable
      refine Integrable.mono' ((hw_h1 n).1.integrable_sq.const_mul (M ^ 2)) (hm.pow 2) ?_
      filter_upwards [hun_abs n] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      have hsq : (un n x) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      have := mul_le_mul_of_nonneg_left hsq (sq_nonneg (w n x))
      linarith
    refine integral_mono_ae hint_l ((hw_h1 n).1.integrable_sq.const_mul (M ^ 2)) ?_
    filter_upwards [hun_abs n] with x hx
    rw [mul_pow]
    have hsq : (un n x) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have := mul_le_mul_of_nonneg_left hsq (sq_nonneg (w n x))
    linarith
  have hupper : Tendsto (fun n => (2 * ∫ x, (un n x - φ n x) ^ 2) + (2 * ∫ x, (φ n x - uA x) ^ 2))
      atTop (𝓝 0) := by
    simpa using (hun_φ_L2.const_mul 2).add (hφ_uA_L2.const_mul 2)
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hupper
  have hle1 : ∫ x in Metric.ball x₀ R, (un n x - uA x) ^ 2 ≤ ∫ x, (un n x - uA x) ^ 2 := by
    conv_rhs => rw [← setIntegral_univ]
    exact setIntegral_mono_set (integrable_sq_sub (hsolAn n).1.1.1 hsolA.1.1.1).integrableOn
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (subset_univ _))
  refine hle1.trans ?_
  have h1 := integrable_sq_sub (hsolAn n).1.1.1 (hφ_h1 n).1
  have h2 := integrable_sq_sub (hφ_h1 n).1 hsolA.1.1.1
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (integrable_fun_const_mul 2 h1) (integrable_fun_const_mul 2 h2)]
  refine integral_mono (integrable_sq_sub (hsolAn n).1.1.1 hsolA.1.1.1)
    (integrable_fun_add (integrable_fun_const_mul 2 h1) (integrable_fun_const_mul 2 h2)) (fun x => ?_)
  have : un n x - uA x = (un n x - φ n x) + (φ n x - uA x) := by ring
  rw [this]
  nlinarith [sq_nonneg ((un n x - φ n x) - (φ n x - uA x))]

end OMA.P_mo_391993

theorem OMA.solution : type_of% @OMA.S_mo_391993.main :=
  OMA.P_mo_391993.main_proof
