import OMAStatements.S_arxiv_2207_12812

/-!
# Proof of `arxiv-2207.12812` (Heinävaara, "Planes in Schatten-3", Conjecture 1.0.2)

We formalize the full resolution of Heinävaara's Conjecture 1.0.2 (originally proved by
Otte Heinävaara, *Tracial joint spectral measures*, arXiv:2310.03227, Inventiones Mathematicae 2025):
for any separable complex Hilbert space `H`, any `p ≥ 1`, and any two Schatten-`p` operators
`A, B : H →L[ℂ] H`, the 2-dimensional real subspace `span_ℝ(A, B)` embeds linearly isometrically
into `L^p(0, 1)`.

Our proof bypasses Schwartz functions, tempered distributions, 2D Fourier transforms, Kato
Puiseux eigenvalue expansions, singular lines, and Banach-space ultraproducts:
1. **Finite-rank approximation & non-singular perturbation**: On finite-dimensional subspaces
   `V_k` with orthogonal projections `P_k → I` strongly, `P_k T P_k → T` in operator norm for
   compact `T`, and `s_n(P_k T P_k) ≤ s_n(T)` yields `‖P_k(aA+bB)P_k‖_{S_p}^p → ‖aA+bB‖_{S_p}^p`
   by Tannery's dominated convergence theorem. Perturbing the finite matrices `M_k, N_k` by
   `M_k' = M_k + δ I`, `N_k' = N_k + i ε M_k'` ensures `b M_k' - a N_k'` is invertible for ALL
   `(a, b) ∈ ℝ² \ {(0, 0)}`, so the `2d × 2d` Hermitian dilations `A', B'` have **no singular
   lines** and symmetric spectrum `±σ_j`.
2. **Direct real-variable proof of the pure-density Heinävaara formula**: Define the explicit
   nonnegative compactly supported density
   `ρ(a, b) = (1 / (2 π)) ∑_i |Im λ_i((I - (a A' + b B') / (a² + b²)) (b A' - a B')⁻¹)|`.
   By rotational covariance and Remark 3.2, `Tr |x A' + y B'|^p = p(p+1) ∫∫ |a x + b y|^p ρ da db`
   reduces to the 1D Master Identity
   `(1 / (2 π)) ∫_ℝ ∑_i |Im λ_i((I - A')(u A' - B')⁻¹)| du = ∑_{α > 1} (1 - 1/α)`,
   which we prove directly via compact-rectangle Fubini on `[-U, U] × [0, R]` with
   `s = t u`, `w = t U`, telescoping in `s`, exact algebraic cancellation of `E = (1/U) A'⁻¹ B'`
   in `(1 - F - E)(1 - F + E) - (1 + F + E)(1 + F - E) = -4 F + 2(E F - F E)`, and two elementary
   1D integrals (`∫_0^∞ log(1 + 1/u²) du = π` and `∫_0^∞ (1/u) log((1+u)/|1-u|) du = π²/2`).
3. **Polar projection + Helly selection on `(0, 1)`**: Projecting `ρ` onto `S¹` via
   `integral_comp_polarCoord_symm`, discretizing into monotone step functions `θ_k : (0, 1) → [-π, π]`,
   and extracting a Helly diagonal subsequence yields `f(u) = M^{1/p} cos(θ(u))`,
   `g(u) = M^{1/p} sin(θ(u))` in `L^p(0, 1)`.
-/

namespace OMA.Arxiv220712812Proof

open MeasureTheory Filter Real Complex Polynomial Matrix
open scoped Classical Topology BigOperators InnerProductSpace ComplexConjugate

/-! ### Section 1: Elementary 1D real integrals -/

/-- Scaling integrability on `(0, ∞)` by a positive factor `c > 0`. -/
lemma integrableOn_Ioi_comp_mul_left {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn (fun w : ℝ => g (c * w)) (Set.Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi] at hg ⊢
  have h1 := hg.comp_mul_left' hc.ne'
  refine h1.congr (ae_of_all _ fun w => ?_)
  simp only [Set.indicator, Set.mem_Ioi, mul_pos_iff_of_pos_left hc]

/-- Sum of reciprocals of odd squares: `∑' k : ℕ, 1 / (2k + 1)² = π² / 8`. -/
lemma hasSum_odd_sq :
    HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 8) := by
  have hζ := hasSum_zeta_two
  have heven : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) (π ^ 2 / 24) := by
    have h1 := hζ.mul_left (1 / 4 : ℝ)
    have hf : (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) =
        fun i : ℕ => (1 / 4 : ℝ) * (1 / (i : ℝ) ^ 2) := by
      funext k; push_cast; ring
    have hv : π ^ 2 / 24 = (1 / 4 : ℝ) * (π ^ 2 / 6) := by ring
    rw [hf, hv]
    exact h1
  have hodd_sum : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    hζ.summable.comp_injective (fun a b h => by dsimp at h; omega : Function.Injective fun k : ℕ => 2 * k + 1)
  have hsplit : ∀ N : ℕ,
      ∑ n ∈ Finset.range (2 * N), (1 : ℝ) / (n : ℝ) ^ 2 =
        (∑ k ∈ Finset.range N, (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) +
        (∑ k ∈ Finset.range N, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have ht1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N), (1 : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (π ^ 2 / 6)) :=
    hζ.tendsto_sum_nat.comp (Filter.tendsto_atTop_mono (fun N => by dsimp; omega) tendsto_id)
  have ht2 : Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.range N, (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) +
      (∑ k ∈ Finset.range N, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2))
      atTop (𝓝 (π ^ 2 / 24 + ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2)) :=
    heven.tendsto_sum_nat.add hodd_sum.hasSum.tendsto_sum_nat
  have heq : π ^ 2 / 6 = π ^ 2 / 24 + ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
    simp_rw [hsplit] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hval : ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = π ^ 2 / 8 := by linarith
  rw [← hval]
  exact hodd_sum.hasSum

/-- Integrability and exact value of `∫_{0}^{1} (1/u) log((1+u)/(1-u)) du = π² / 4`. -/
lemma integral_log_one_add_div_one_sub_Ioo :
    IntegrableOn (fun u : ℝ => (1 / u) * Real.log ((1 + u) / (1 - u))) (Set.Ioo 0 1) ∧
    (∫ u in Set.Ioo (0 : ℝ) 1, (1 / u) * Real.log ((1 + u) / (1 - u))) = π ^ 2 / 4 := by
  let f : ℝ → ℝ := fun u => (1 / u) * Real.log ((1 + u) / (1 - u))
  let g : ℕ → ℝ → ℝ := fun k u => (2 / ((2 * k + 1 : ℕ) : ℝ)) * u ^ (2 * k)
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hf_meas : Measurable f := by
    unfold f; fun_prop
  have hf_eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (f u) = ∑' k : ℕ, ENNReal.ofReal (g k u) := by
    intro u hu
    have hu_abs : |u| < 1 := by rw [abs_of_pos hu.1]; exact hu.2
    have hhs := Real.hasSum_log_sub_log_of_abs_lt_one hu_abs
    have hlog : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
      Real.log_div (by linarith [hu.1]) (by linarith [hu.2])
    have hhs' : HasSum (fun k : ℕ => g k u) (f u) := by
      have hmul := hhs.mul_left (1 / u)
      have hf : (fun k : ℕ => g k u) =
          fun i : ℕ => 1 / u * (2 * (1 / (2 * (i : ℝ) + 1)) * u ^ (2 * i + 1)) := by
        funext k
        dsimp [g]
        have hu0 : u ≠ 0 := hu.1.ne'
        rw [pow_succ]
        push_cast
        field_simp
      have hv : f u = 1 / u * (Real.log (1 + u) - Real.log (1 - u)) := by
        dsimp [f]; rw [hlog]
      rw [hf, hv]
      exact hmul
    rw [← hhs'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by
      dsimp [g]; have := hu.1.le; positivity) hhs'.summable]
  have hterm : ∀ k : ℕ,
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (g k u) =
        ENNReal.ofReal (2 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
    intro k
    have hg_int : IntegrableOn (g k) (Set.Ioo 0 1) := by
      exact (Continuous.continuousOn (by dsimp [g]; fun_prop)).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hg_nn : 0 ≤ᵐ[μ₁] g k := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      dsimp [g]; have := hu.1.le; positivity
    have hval : ∫ u in Set.Ioo (0 : ℝ) 1, g k u = 2 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      dsimp [g]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      push_cast
      ring_nf
      field_simp
      ring
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, hval]
  have hlint : ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f u) = ENNReal.ofReal (π ^ 2 / 4) := by
    have hcongr : ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f u) =
        ∫⁻ u in Set.Ioo (0 : ℝ) 1, ∑' k : ℕ, ENNReal.ofReal (g k u) := by
      refine setLIntegral_congr_fun measurableSet_Ioo (fun u hu => hf_eq u hu)
    rw [hcongr, lintegral_tsum (fun k => (Measurable.ennreal_ofReal (by dsimp [g]; fun_prop)).aemeasurable)]
    simp_rw [hterm]
    have hsum2 : HasSum (fun k : ℕ => 2 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 4) := by
      have hf : (fun k : ℕ => (2 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) =
          fun k : ℕ => 2 * ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
        funext k; ring
      have hv : π ^ 2 / 4 = 2 * (π ^ 2 / 8) := by ring
      rw [hf, hv]
      exact hasSum_odd_sq.mul_left 2
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum2.summable, hsum2.tsum_eq]
  have hf_nn : 0 ≤ᵐ[μ₁] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    dsimp [f]
    have hu0 : 0 < u := hu.1
    have h1 : 1 ≤ (1 + u) / (1 - u) := by
      rw [one_le_div (by linarith [hu.2])]; linarith [hu.1]
    exact mul_nonneg (by positivity) (Real.log_nonneg h1)
  have hf_int : IntegrableOn f (Set.Ioo 0 1) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hf_nn]
    rw [hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas.aestronglyMeasurable, hlint,
    ENNReal.toReal_ofReal (by positivity)]

/-- Integrability and exact value of `∫_{0}^{∞} (1/u) log((1+u)/|1-u|) du = π² / 2`. -/
lemma integral_log_one_add_div_abs_one_sub_Ioi :
    IntegrableOn (fun u : ℝ => (1 / u) * Real.log ((1 + u) / |1 - u|)) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), (1 / u) * Real.log ((1 + u) / |1 - u|)) = π ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u => (1 / u) * Real.log ((1 + u) / |1 - u|)
  have h01 := integral_log_one_add_div_one_sub_Ioo
  have hIoo_eq : Set.EqOn f (fun u => (1 / u) * Real.log ((1 + u) / (1 - u))) (Set.Ioo 0 1) := by
    intro u hu
    dsimp [f]
    rw [abs_of_pos (by linarith [hu.2])]
  have hint_01 : IntegrableOn f (Set.Ioo 0 1) := h01.1.congr_fun hIoo_eq.symm measurableSet_Ioo
  have hval_01 : ∫ u in Set.Ioo (0 : ℝ) 1, f u = π ^ 2 / 4 := by
    rw [setIntegral_congr_fun measurableSet_Ioo hIoo_eq, h01.2]
  -- On `Ioi 1`, change variables `u ↦ u⁻¹` from `Ioo 0 1`
  have himg : Inv.inv '' Set.Ioo (0 : ℝ) 1 = Set.Ioi 1 := by
    ext v
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact one_lt_inv₀ hu0 |>.mpr hu1
    · intro hv
      refine ⟨v⁻¹, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hv⟩, inv_inv v⟩
  have hinj : Set.InjOn (fun u : ℝ => u⁻¹) (Set.Ioo 0 1) := fun _ _ _ _ h => inv_injective h
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) (Set.Ioo 0 1) u := fun u hu =>
    (hasDerivAt_inv hu.1.ne').hasDerivWithinAt
  have hcomp_eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      |-(u ^ 2)⁻¹| • f u⁻¹ = (1 / u) * Real.log ((1 + u) / (1 - u)) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hrat : (1 + u⁻¹) / |1 - u⁻¹| = (1 + u) / (1 - u) := by
      have h1 : 1 - u⁻¹ = -((1 - u) / u) := by field_simp; ring
      rw [h1, abs_neg, abs_of_pos (div_pos (by linarith) hu0)]
      field_simp
      ring
    rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity)]
    dsimp [f]
    rw [hrat]
    field_simp
  have hf_nn : ∀ u ∈ Set.Ioi (1 : ℝ), 0 ≤ f u := by
    intro u hu
    dsimp [f]
    have hu0 : 0 < u := lt_trans zero_lt_one hu.out
    have h1 : 1 ≤ (1 + u) / |1 - u| := by
      rw [abs_of_neg (by linarith [hu.out]), one_le_div (by linarith [hu.out])]
      linarith [hu.out]
    exact mul_nonneg (by positivity) (Real.log_nonneg h1)
  have hlint_1 : ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (f u) = ENNReal.ofReal (π ^ 2 / 4) := by
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
    have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal |-(u ^ 2)⁻¹| * ENNReal.ofReal (f u⁻¹) =
          ENNReal.ofReal ((1 / u) * Real.log ((1 + u) / (1 - u))) := by
      intro u hu
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← smul_eq_mul, hcomp_eq u hu]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
    have hnn01 : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun u : ℝ => (1 / u) * Real.log ((1 + u) / (1 - u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := hu.1
      exact mul_nonneg (by positivity) (Real.log_nonneg (by rw [one_le_div (by linarith [hu.2])]; linarith [hu.1]))
    rw [← ofReal_integral_eq_lintegral_ofReal h01.1 hnn01, h01.2]
  have hint_1 : IntegrableOn f (Set.Ioi 1) := by
    have hmeas : Measurable f := by unfold f; fun_prop
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have hnn1 : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hf_nn u hu
    rw [hasFiniteIntegral_iff_ofReal hnn1, hlint_1]
    exact ENNReal.ofReal_lt_top
  have hval_1 : ∫ u in Set.Ioi (1 : ℝ), f u = π ^ 2 / 4 := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    rw [setIntegral_congr_fun measurableSet_Ioo hcomp_eq, h01.2]
  have hae_union : (Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) : Set ℝ) := by
    have hdiff : (Set.Ioi (0 : ℝ) \ (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ))) ⊆ {(1 : ℝ)} := by
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, not_or, not_and,
        not_lt] at hx
      simp only [Set.mem_singleton_iff]
      linarith [hx.2.1 hx.1, hx.2.2]
    have hsub : Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := by
      intro x hx
      rcases hx with ⟨h0, _⟩ | h1
      · exact h0
      · exact lt_trans zero_lt_one (Set.mem_Ioi.mp h1)
    rw [ae_eq_set]
    refine ⟨measure_mono_null hdiff (measure_singleton 1), by simp [Set.sdiff_eq_empty.mpr hsub]⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
    rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.out]
  refine ⟨(hint_01.union hint_1).congr_set_ae hae_union, ?_⟩
  rw [setIntegral_congr_set hae_union, setIntegral_union hdisj measurableSet_Ioi hint_01 hint_1,
    hval_01, hval_1]
  ring

/-- Scaled version: `∫_{0}^{∞} (1/w) log(|1 - c w| / |1 + c w|) dw = -(π²/2) * sgn(c)`. -/
lemma integral_log_div_shift_Ioi {c : ℝ} (hc : c ≠ 0) :
    IntegrableOn (fun w : ℝ => (1 / w) * Real.log (|1 - c * w| / |1 + c * w|)) (Set.Ioi 0) ∧
    (∫ w in Set.Ioi (0 : ℝ), (1 / w) * Real.log (|1 - c * w| / |1 + c * w|)) =
      if 0 < c then -(π ^ 2 / 2) else π ^ 2 / 2 := by
  have hbase := integral_log_one_add_div_abs_one_sub_Ioi
  have hneg : IntegrableOn (fun u : ℝ => (1 / u) * Real.log (|1 - u| / (1 + u))) (Set.Ioi 0) ∧
      (∫ u in Set.Ioi (0 : ℝ), (1 / u) * Real.log (|1 - u| / (1 + u))) = -(π ^ 2 / 2) := by
    have heq : Set.EqOn (fun u : ℝ => (1 / u) * Real.log (|1 - u| / (1 + u)))
        (fun u : ℝ => -((1 / u) * Real.log ((1 + u) / |1 - u|))) (Set.Ioi 0) := by
      intro u _
      dsimp only
      rw [← mul_neg, ← Real.log_inv, inv_div]
    refine ⟨hbase.1.neg.congr_fun heq.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_neg, hbase.2]
  have habs_pos : 0 < |c| := abs_pos.mpr hc
  have hscale : ∀ g : ℝ → ℝ, IntegrableOn g (Set.Ioi 0) →
      IntegrableOn (fun w : ℝ => |c| * g (|c| * w)) (Set.Ioi 0) ∧
      (∫ w in Set.Ioi (0 : ℝ), |c| * g (|c| * w)) = ∫ u in Set.Ioi (0 : ℝ), g u := by
    intro g hg
    have hcomp_int : IntegrableOn (fun w : ℝ => g (|c| * w)) (Set.Ioi 0) :=
      integrableOn_Ioi_comp_mul_left habs_pos hg
    refine ⟨hcomp_int.const_mul |c|, ?_⟩
    rw [integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi g 0 habs_pos]
    simp [smul_eq_mul, mul_inv_cancel_left₀ habs_pos.ne']
  by_cases hcpos : 0 < c
  · have hsc := hscale (fun u => (1 / u) * Real.log (|1 - u| / (1 + u))) hneg.1
    have heq : Set.EqOn (fun w : ℝ => (1 / w) * Real.log (|1 - c * w| / |1 + c * w|))
        (fun w : ℝ => |c| * ((1 / (|c| * w)) * Real.log (|1 - |c| * w| / (1 + |c| * w))))
        (Set.Ioi 0) := by
      intro w hw
      dsimp only
      rw [abs_of_pos hcpos, abs_of_pos (by linarith [mul_pos hcpos hw.out] : 0 < 1 + c * w)]
      field_simp
    refine ⟨hsc.1.congr_fun heq.symm measurableSet_Ioi, ?_⟩
    rw [if_pos hcpos, setIntegral_congr_fun measurableSet_Ioi heq, hsc.2, hneg.2]
  · have hcneg : c < 0 := lt_of_le_of_ne (not_lt.mp hcpos) hc
    have hsc := hscale (fun u => (1 / u) * Real.log ((1 + u) / |1 - u|)) hbase.1
    have heq : Set.EqOn (fun w : ℝ => (1 / w) * Real.log (|1 - c * w| / |1 + c * w|))
        (fun w : ℝ => |c| * ((1 / (|c| * w)) * Real.log ((1 + |c| * w) / |1 - |c| * w|)))
        (Set.Ioi 0) := by
      intro w hw
      dsimp only
      have hcw : c * w = -(|c| * w) := by rw [abs_of_neg hcneg]; ring
      rw [hcw, sub_neg_eq_add, ← sub_eq_add_neg,
        abs_of_pos (by linarith [mul_pos habs_pos hw.out] : 0 < 1 + |c| * w)]
      field_simp
    refine ⟨hsc.1.congr_fun heq.symm measurableSet_Ioi, ?_⟩
    rw [if_neg hcpos, setIntegral_congr_fun measurableSet_Ioi heq, hsc.2, hbase.2]

/-- Key double-integral evaluation `I(α)` from the telescoping change of variables. -/
lemma I_alpha_eval {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    ∫ w in Set.Ioi (0 : ℝ), (2 / w) *
      (∫ θ in Set.Ioo (0 : ℝ) 1, Real.log (|1 - (w + θ) * α| / |1 - (-w + θ) * α|)) =
      2 * π ^ 2 * ((if 1 < α then 1 - 1 / α else 0) - (if 0 < α then (1 : ℝ) / 2 else -1 / 2)) := by
  let K : ℝ × ℝ → ℝ := fun p =>
    (1 / p.1) * Real.log (|1 - (p.1 + p.2) * α| / |1 - (-p.1 + p.2) * α|)
  let μw : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let μθ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hK_meas : Measurable K := by unfold K; fun_prop
  -- For fixed `θ` with `1 - θ * α ≠ 0`, `w ↦ K (w, θ)` integrates to `± π² / 2` and `|K|` to `π² / 2`
  have hslice : ∀ θ : ℝ, 1 - θ * α ≠ 0 →
      IntegrableOn (fun w : ℝ => K (w, θ)) (Set.Ioi 0) ∧
      (∫ w in Set.Ioi (0 : ℝ), K (w, θ)) =
        (if 0 < α / (1 - θ * α) then -(π ^ 2 / 2) else π ^ 2 / 2) ∧
      (∫⁻ w in Set.Ioi (0 : ℝ), ENNReal.ofReal |K (w, θ)|) = ENNReal.ofReal (π ^ 2 / 2) := by
    intro θ hθ
    let c := α / (1 - θ * α)
    have hc : c ≠ 0 := div_ne_zero hα0 hθ
    have hrew : ∀ w : ℝ, K (w, θ) = (1 / w) * Real.log (|1 - c * w| / |1 + c * w|) := by
      intro w
      dsimp [K, c]
      congr 2
      have h1 : 1 - (w + θ) * α = (1 - θ * α) * (1 - (α / (1 - θ * α)) * w) := by field_simp; ring
      have h2 : 1 - (-w + θ) * α = (1 - θ * α) * (1 + (α / (1 - θ * α)) * w) := by field_simp; ring
      rw [h1, h2, abs_mul, abs_mul, mul_div_mul_left _ _ (abs_pos.mpr hθ).ne']
    have hsh := integral_log_div_shift_Ioi hc
    have hint : IntegrableOn (fun w : ℝ => K (w, θ)) (Set.Ioi 0) := by
      simpa only [hrew] using hsh.1
    have hval : (∫ w in Set.Ioi (0 : ℝ), K (w, θ)) =
        if 0 < c then -(π ^ 2 / 2) else π ^ 2 / 2 := by
      simpa only [hrew] using hsh.2
    -- Note `K(w, θ)` has constant sign on `Ioi 0`, so `|K(w, θ)| = ± K(w, θ)`
    have hconst_sign : ∀ w ∈ Set.Ioi (0 : ℝ),
        |K (w, θ)| = if 0 < c then -K (w, θ) else K (w, θ) := by
      intro w hw
      rw [hrew w]
      have hw0 : 0 < w := hw.out
      by_cases hcpos : 0 < c
      · rw [if_pos hcpos]
        have hcw : 0 < c * w := mul_pos hcpos hw0
        have hle : |1 - c * w| ≤ |1 + c * w| := by
          rw [abs_of_pos (by linarith : 0 < 1 + c * w), abs_le]; constructor <;> linarith
        have hlog_np : Real.log (|1 - c * w| / |1 + c * w|) ≤ 0 := by
          by_cases h0 : |1 - c * w| = 0
          · simp [h0]
          · exact Real.log_nonpos (by positivity) (div_le_one_of_le₀ hle (abs_nonneg _))
        exact abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_np)
      · rw [if_neg hcpos]
        have hcneg : c < 0 := lt_of_le_of_ne (not_lt.mp hcpos) hc
        have hcw : c * w < 0 := mul_neg_of_neg_of_pos hcneg hw0
        have hge : |1 + c * w| ≤ |1 - c * w| := by
          rw [abs_of_pos (by linarith : 0 < 1 - c * w), abs_le]; constructor <;> linarith
        have hlog_nn : 0 ≤ Real.log (|1 - c * w| / |1 + c * w|) := by
          by_cases h0 : |1 + c * w| = 0
          · simp [h0]
          · exact Real.log_nonneg (one_le_div (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)) |>.mpr hge)
        exact abs_of_nonneg (mul_nonneg (by positivity) hlog_nn)
    have hlint_abs : (∫⁻ w in Set.Ioi (0 : ℝ), ENNReal.ofReal |K (w, θ)|) =
        ENNReal.ofReal (π ^ 2 / 2) := by
      have habs_int : IntegrableOn (fun w : ℝ => |K (w, θ)|) (Set.Ioi 0) := hint.abs
      have habs_val : (∫ w in Set.Ioi (0 : ℝ), |K (w, θ)|) = π ^ 2 / 2 := by
        rw [setIntegral_congr_fun measurableSet_Ioi hconst_sign]
        split_ifs with hcpos
        · rw [integral_neg, hval, if_pos hcpos]; ring
        · rw [hval, if_neg hcpos]
      rw [← ofReal_integral_eq_lintegral_ofReal habs_int (ae_of_all _ fun _ => abs_nonneg _),
        habs_val]
    exact ⟨hint, hval, hlint_abs⟩
  -- Product integrability of `K` on `Ioi 0 × Ioo 0 1` by Tonelli
  have hK_int : Integrable K (μw.prod μθ) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs]
    have hswap := lintegral_prod_symm (μ := μw) (ν := μθ)
      (fun p : ℝ × ℝ => ENNReal.ofReal |K p|)
      (Measurable.ennreal_ofReal hK_meas.abs).aemeasurable
    have hfin : (∫⁻ θ, (∫⁻ w, ENNReal.ofReal |K (w, θ)| ∂μw) ∂μθ) = ENNReal.ofReal (π ^ 2 / 2) := by
      have hae : (fun θ : ℝ => ∫⁻ w, ENNReal.ofReal |K (w, θ)| ∂μw) =ᵐ[μθ]
          fun _ => ENNReal.ofReal (π ^ 2 / 2) := by
        have hnull : μθ {1 / α} = 0 := by simp [μθ]
        filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ
        have hne : 1 - θ * α ≠ 0 := by
          intro h0
          apply hθ
          simp only [Set.mem_singleton_iff]
          have : θ * α = 1 := by linarith
          field_simp; linarith
        exact (hslice θ hne).2.2
      rw [lintegral_congr_ae hae, lintegral_const]
      simp [μθ, Real.volume_Ioo]
    calc
      ∫⁻ p, ENNReal.ofReal |K p| ∂(μw.prod μθ)
          = ∫⁻ θ, (∫⁻ w, ENNReal.ofReal |K (w, θ)| ∂μw) ∂μθ := hswap
      _ = ENNReal.ofReal (π ^ 2 / 2) := hfin
      _ < ⊤ := ENNReal.ofReal_lt_top
  -- Rewrite LHS using `2 / w = 2 * (1 / w)` and apply Fubini (`integral_integral_swap`)
  have hlhs_eq :
      (∫ w in Set.Ioi (0 : ℝ), (2 / w) *
        (∫ θ in Set.Ioo (0 : ℝ) 1, Real.log (|1 - (w + θ) * α| / |1 - (-w + θ) * α|))) =
      2 * ∫ w, (∫ θ, K (w, θ) ∂μθ) ∂μw := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    dsimp [K]; ring
  rw [hlhs_eq, integral_integral_swap hK_int]
  -- Evaluate the outer `θ`-integral explicitly
  have hae_θ : (fun θ : ℝ => ∫ w, K (w, θ) ∂μw) =ᵐ[μθ]
      fun θ : ℝ => if 0 < α / (1 - θ * α) then -(π ^ 2 / 2) else π ^ 2 / 2 := by
    have hnull : μθ {1 / α} = 0 := by simp [μθ]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ
    have hne : 1 - θ * α ≠ 0 := by
      intro h0; apply hθ; simp only [Set.mem_singleton_iff]; field_simp; linarith
    exact (hslice θ hne).2.1
  rw [integral_congr_ae hae_θ]
  by_cases hαpos : 0 < α
  · by_cases hαgt1 : 1 < α
    · -- Split `Ioo 0 1` at `1 / α ∈ (0, 1)`
      have h0_inv : 0 < 1 / α := div_pos zero_lt_one hαpos
      have hinv_1 : 1 / α < 1 := (div_lt_one hαpos).mpr hαgt1
      have hae_split : (Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
          (Set.Ioo (0 : ℝ) (1 / α) ∪ Set.Ioo (1 / α) 1 : Set ℝ) := by
        have hdiff : Set.Ioo (0 : ℝ) 1 \ (Set.Ioo (0 : ℝ) (1 / α) ∪ Set.Ioo (1 / α) 1) ⊆ {1 / α} := by
          intro x hx
          simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, not_or, not_and, not_lt] at hx
          simp only [Set.mem_singleton_iff]
          have h1 : 1 / α ≤ x := hx.2.1 hx.1.1
          have h2 : x ≤ 1 / α := by
            by_contra hlt; exact not_lt.mpr (hx.2.2 (lt_of_not_ge hlt)) hx.1.2
          linarith
        have hsub : Set.Ioo (0 : ℝ) (1 / α) ∪ Set.Ioo (1 / α) 1 ⊆ Set.Ioo (0 : ℝ) 1 := by
          intro x hx; rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, h2.trans hinv_1⟩
          · exact ⟨h0_inv.trans h1, h2⟩
        rw [ae_eq_set]
        exact ⟨measure_mono_null hdiff (measure_singleton _), by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩
      have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 / α)) (Set.Ioo (1 / α) 1) := by
        rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
      have h1 : Set.EqOn (fun θ : ℝ => if 0 < α / (1 - θ * α) then -(π ^ 2 / 2) else π ^ 2 / 2)
          (fun _ => -(π ^ 2 / 2)) (Set.Ioo 0 (1 / α)) := by
        intro θ hθ
        have hpos : 0 < 1 - θ * α := by
          have : θ * α < 1 := (lt_div_iff₀ hαpos).mp hθ.2
          linarith
        simp [div_pos hαpos hpos]
      have h2 : Set.EqOn (fun θ : ℝ => if 0 < α / (1 - θ * α) then -(π ^ 2 / 2) else π ^ 2 / 2)
          (fun _ => π ^ 2 / 2) (Set.Ioo (1 / α) 1) := by
        intro θ hθ
        have hneg : 1 - θ * α < 0 := by
          have : 1 < θ * α := (div_lt_iff₀ hαpos).mp hθ.1
          linarith
        have hdn : ¬ (0 < α / (1 - θ * α)) := not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hαpos.le hneg.le)
        simp [hdn]
      change 2 * ∫ θ in Set.Ioo (0 : ℝ) 1, _ = _
      rw [setIntegral_congr_set hae_split,
        setIntegral_union hdisj measurableSet_Ioo
          ((integrableOn_const (by simp [Real.volume_Ioo])).congr_fun h1.symm measurableSet_Ioo)
          ((integrableOn_const (by simp [Real.volume_Ioo])).congr_fun h2.symm measurableSet_Ioo),
        setIntegral_congr_fun measurableSet_Ioo h1, setIntegral_congr_fun measurableSet_Ioo h2]
      simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 / α - 0),
        ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - 1 / α), if_pos hαgt1, if_pos hαpos]
      ring
    · -- `0 < α < 1`: integrand is `-(π² / 2)` on all of `Ioo 0 1`
      have hαlt1 : α < 1 := lt_of_le_of_ne (not_lt.mp hαgt1) hα1
      have h1 : Set.EqOn (fun θ : ℝ => if 0 < α / (1 - θ * α) then -(π ^ 2 / 2) else π ^ 2 / 2)
          (fun _ => -(π ^ 2 / 2)) (Set.Ioo 0 1) := by
        intro θ hθ
        have hpos : 0 < 1 - θ * α := by nlinarith [hθ.1, hθ.2]
        simp [div_pos hαpos hpos]
      change 2 * ∫ θ in Set.Ioo (0 : ℝ) 1, _ = _
      rw [setIntegral_congr_fun measurableSet_Ioo h1]
      simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 0), if_neg hαgt1, if_pos hαpos]
      ring
  · -- `α < 0`: integrand is `+(π² / 2)` on all of `Ioo 0 1`
    have hαneg : α < 0 := lt_of_le_of_ne (not_lt.mp hαpos) hα0
    have hαgt1 : ¬ (1 < α) := by linarith
    have h1 : Set.EqOn (fun θ : ℝ => if 0 < α / (1 - θ * α) then -(π ^ 2 / 2) else π ^ 2 / 2)
        (fun _ => π ^ 2 / 2) (Set.Ioo 0 1) := by
      intro θ hθ
      have hpos : 0 < 1 - θ * α := by nlinarith [hθ.1, hθ.2]
      have hdn : ¬ (0 < α / (1 - θ * α)) := not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hαneg.le hpos.le)
      simp [hdn]
    change 2 * ∫ θ in Set.Ioo (0 : ℝ) 1, _ = _
    rw [setIntegral_congr_fun measurableSet_Ioo h1]
    simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 0), if_neg hαgt1, if_neg hαpos]
    ring

/-- Elementary integral `∫_{0}^{∞} log(1 + 1 / u²) du = π`. -/
lemma integral_log_one_add_inv_sq :
    IntegrableOn (fun u : ℝ => Real.log (1 + 1 / u ^ 2)) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), Real.log (1 + 1 / u ^ 2)) = π := by
  let G : ℝ → ℝ := fun u => u * Real.log (1 + 1 / u ^ 2) + 2 * Real.arctan u
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt G (Real.log (1 + 1 / u ^ 2)) u := by
    intro u hu
    have hu0 : u ≠ 0 := hu.out.ne'
    have hpos : 0 < 1 + 1 / u ^ 2 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ => 1 + 1 / x ^ 2) (-(2 / u ^ 3)) u := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      have hi : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * u) / (u ^ 2) ^ 2) u :=
        hp.inv (pow_ne_zero 2 hu0)
      have h1 := (hasDerivAt_const u (1 : ℝ)).add hi
      have hf : (fun x : ℝ => 1 + 1 / x ^ 2) = (fun _ : ℝ => (1 : ℝ)) + fun x : ℝ => (x ^ 2)⁻¹ := by
        funext x; simp [one_div]
      have hv : -(2 / u ^ 3) = 0 + -(2 * u) / (u ^ 2) ^ 2 := by field_simp; ring
      rw [hf, hv]
      exact h1
    have hdlog : HasDerivAt (fun x : ℝ => Real.log (1 + 1 / x ^ 2))
        ((-(2 / u ^ 3)) / (1 + 1 / u ^ 2)) u := hd1.log hpos.ne'
    have hdmul : HasDerivAt (fun x : ℝ => x * Real.log (1 + 1 / x ^ 2))
        (1 * Real.log (1 + 1 / u ^ 2) + u * ((-(2 / u ^ 3)) / (1 + 1 / u ^ 2))) u :=
      (hasDerivAt_id u).mul hdlog
    have hdatan : HasDerivAt (fun x : ℝ => 2 * Real.arctan x) (2 * (1 / (1 + u ^ 2))) u :=
      (Real.hasDerivAt_arctan u).const_mul 2
    have hadd := hdmul.add hdatan
    have hval : Real.log (1 + 1 / u ^ 2) =
        1 * Real.log (1 + 1 / u ^ 2) + u * (-(2 / u ^ 3) / (1 + 1 / u ^ 2)) + 2 * (1 / (1 + u ^ 2)) := by
      have hden : 1 + u ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + 1 / u ^ 2 ≠ 0 := hpos.ne'
      field_simp
      ring
    rw [hval]
    exact hadd
  have hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.log (1 + 1 / u ^ 2) := fun u _ =>
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / u ^ 2 by positivity])
  have hcont0 : ContinuousWithinAt G (Set.Ici 0) 0 := by
    have hG0 : G 0 = 0 := by simp [G]
    rw [ContinuousWithinAt, hG0]
    have hpart1 : Tendsto (fun u : ℝ => u * Real.log (1 + 1 / u ^ 2)) (𝓝[≥] 0) (𝓝 0) := by
      have heq : (fun u : ℝ => u * Real.log (1 + 1 / u ^ 2)) =ᶠ[𝓝[≥] 0]
          fun u : ℝ => u * Real.log (u ^ 2 + 1) - 2 * (u * Real.log u) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        by_cases hu0 : u = 0
        · simp [hu0]
        · have hupos : 0 < u := lt_of_le_of_ne hu.out (Ne.symm hu0)
          have h1 : 1 + 1 / u ^ 2 = (u ^ 2 + 1) / u ^ 2 := by field_simp
          rw [h1, Real.log_div (by positivity) (pow_ne_zero 2 hu0), Real.log_pow]
          push_cast; ring
      refine Filter.Tendsto.congr' heq.symm ?_
      have ht1 : Tendsto (fun u : ℝ => u * Real.log (u ^ 2 + 1)) (𝓝[≥] 0) (𝓝 0) := by
        have hcont : Continuous (fun u : ℝ => u * Real.log (u ^ 2 + 1)) :=
          continuous_id.mul (Continuous.log (by fun_prop) fun u => by positivity)
        have h0 := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
        simpa using h0
      have ht2 : Tendsto (fun u : ℝ => u * Real.log u) (𝓝[≥] 0) (𝓝 0) := by
        have h0 := (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ici 0))
        simpa using h0
      simpa using ht1.sub (ht2.const_mul 2)
    have hpart2 : Tendsto (fun u : ℝ => 2 * Real.arctan u) (𝓝[≥] 0) (𝓝 0) := by
      have hcont : Continuous (fun u : ℝ => 2 * Real.arctan u) := continuous_const.mul Real.continuous_arctan
      have h0 := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
      simpa using h0
    simpa [G] using hpart1.add hpart2
  have htend : Tendsto G atTop (𝓝 π) := by
    have ht1 : Tendsto (fun u : ℝ => u * Real.log (1 + 1 / u ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_
        (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun u : ℝ => (1 : ℝ) / u) atTop (𝓝 0))
      · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
        exact mul_nonneg hu (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / u ^ 2 by positivity]))
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
        have hlog : Real.log (1 + 1 / u ^ 2) ≤ 1 / u ^ 2 := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / u ^ 2)]
        calc
          u * Real.log (1 + 1 / u ^ 2) ≤ u * (1 / u ^ 2) := mul_le_mul_of_nonneg_left hlog hu.le
          _ = 1 / u := by field_simp
    have ht2 : Tendsto (fun u : ℝ => 2 * Real.arctan u) atTop (𝓝 π) := by
      have ha : Tendsto Real.arctan atTop (𝓝 (π / 2)) :=
        Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using ha.const_mul 2
    simpa [G] using ht1.add ht2
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont0 hderiv hnn htend
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hcont0 hderiv hnn htend
  simp only [G, Real.arctan_zero, zero_mul, mul_zero, add_zero, sub_zero] at hval
  exact ⟨hint, hval⟩

/-- Real case `∫_{0}^{∞} log(|t² - x²| / t²) dt = 0`. -/
lemma integral_log_abs_sq_sub_div_real (x : ℝ) :
    IntegrableOn (fun t : ℝ => Real.log (|t ^ 2 - x ^ 2| / t ^ 2)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.log (|t ^ 2 - x ^ 2| / t ^ 2)) = 0 := by
  by_cases hx0 : x = 0
  · subst hx0
    have heq : Set.EqOn (fun t : ℝ => Real.log (|t ^ 2 - 0 ^ 2| / t ^ 2)) (fun _ => 0) (Set.Ioi 0) := by
      intro t ht
      dsimp only
      have ht0 : 0 < t := ht.out
      rw [zero_pow (by norm_num), sub_zero, abs_of_pos (pow_pos ht0 2),
        div_self (pow_ne_zero 2 ht0.ne'), Real.log_one]
    exact ⟨(integrableOn_zero).congr_fun heq.symm measurableSet_Ioi,
      by rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_zero]⟩
  -- Reduce to `x = 1` by scaling `t = |x| * s`
  have h1 : IntegrableOn (fun s : ℝ => Real.log (|s ^ 2 - 1| / s ^ 2)) (Set.Ioi 0) ∧
      (∫ s in Set.Ioi (0 : ℝ), Real.log (|s ^ 2 - 1| / s ^ 2)) = 0 := by
    -- Part (a): on `Ioo 0 1`, `log((1 - s²)/s²) = log(1 - s) + log(1 + s) - 2 log s` integrates to `2 log 2`
    have hint_01 : IntegrableOn (fun s : ℝ => Real.log (|s ^ 2 - 1| / s ^ 2)) (Set.Ioo 0 1) := by
      have heq : Set.EqOn (fun s : ℝ => Real.log (|s ^ 2 - 1| / s ^ 2))
          (fun s : ℝ => Real.log (1 - s) + Real.log (1 + s) - 2 * Real.log s) (Set.Ioo 0 1) := by
        intro s hs
        dsimp only
        have h1s : 0 < 1 - s := by linarith [hs.2]
        have h1p : 0 < 1 + s := by linarith [hs.1]
        have hs0 : 0 < s := hs.1
        have habs : |s ^ 2 - 1| = (1 - s) * (1 + s) := by
          rw [show s ^ 2 - 1 = -((1 - s) * (1 + s)) by ring, abs_neg,
            abs_of_pos (mul_pos h1s h1p)]
        rw [habs, Real.log_div (mul_pos h1s h1p).ne' (pow_ne_zero 2 hs0.ne'),
          Real.log_mul h1s.ne' h1p.ne', Real.log_pow]
        push_cast; ring
      have hi1 : IntegrableOn (fun s : ℝ => Real.log (1 - s)) (Set.Ioo 0 1) := by
        have h := ((intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).comp_sub_left 1).symm
        have h2 : IntervalIntegrable (fun s : ℝ => Real.log (1 - s)) volume 0 1 := by
          simpa using h
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp h2
      have hi2 : IntegrableOn (fun s : ℝ => Real.log (1 + s)) (Set.Ioo 0 1) := by
        exact (ContinuousOn.integrableOn_Icc (by
          refine ContinuousOn.log (by fun_prop) fun s hs => by linarith [hs.1])).mono_set
            Set.Ioo_subset_Icc_self
      have hi3 : IntegrableOn (fun s : ℝ => 2 * Real.log s) (Set.Ioo 0 1) :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
          (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1))).const_mul 2
      exact ((hi1.add hi2).sub hi3).congr_fun heq.symm measurableSet_Ioo
    have hval_01 : ∫ s in Set.Ioo (0 : ℝ) 1, Real.log (|s ^ 2 - 1| / s ^ 2) = 2 * Real.log 2 := by
      have heq : Set.EqOn (fun s : ℝ => Real.log (|s ^ 2 - 1| / s ^ 2))
          (fun s : ℝ => Real.log (1 - s) + Real.log (1 + s) - 2 * Real.log s) (Set.Ioo 0 1) := by
        intro s hs
        dsimp only
        have h1s : 0 < 1 - s := by linarith [hs.2]
        have h1p : 0 < 1 + s := by linarith [hs.1]
        have hs0 : 0 < s := hs.1
        have habs : |s ^ 2 - 1| = (1 - s) * (1 + s) := by
          rw [show s ^ 2 - 1 = -((1 - s) * (1 + s)) by ring, abs_neg,
            abs_of_pos (mul_pos h1s h1p)]
        rw [habs, Real.log_div (mul_pos h1s h1p).ne' (pow_ne_zero 2 hs0.ne'),
          Real.log_mul h1s.ne' h1p.ne', Real.log_pow]
        push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioo heq, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num)]
      have hi1 : IntervalIntegrable (fun s : ℝ => Real.log (1 - s)) volume 0 1 := by
        simpa using ((intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).comp_sub_left 1).symm
      have hi2 : IntervalIntegrable (fun s : ℝ => Real.log (1 + s)) volume 0 1 := by
        have h := (intervalIntegral.intervalIntegrable_log' (a := (1 : ℝ)) (b := 2)).comp_add_right 1
        norm_num at h
        simpa [add_comm] using h
      have hi3 : IntervalIntegrable (fun s : ℝ => 2 * Real.log s) volume 0 1 :=
        (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).const_mul 2
      rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul]
      have hv1 : ∫ s in (0 : ℝ)..1, Real.log (1 - s) = -1 := by
        rw [intervalIntegral.integral_comp_sub_left Real.log 1]
        simp [integral_log]
      have hv2 : ∫ s in (0 : ℝ)..1, Real.log (1 + s) = 2 * Real.log 2 - 1 := by
        have : (fun s : ℝ => Real.log (1 + s)) = (fun s : ℝ => Real.log (s + 1)) := by
          funext s; ring_nf
        rw [this, intervalIntegral.integral_comp_add_right (f := Real.log) 1]
        simp [integral_log]; norm_num; ring
      have hv3 : ∫ s in (0 : ℝ)..1, Real.log s = -1 := by simp [integral_log]
      rw [hv1, hv2, hv3]; ring
    -- Part (b): on `Ioi 1`, `F(s) = (s-1) log(s-1) + (s+1) log(s+1) - 2s log s` has `F'(s) = log((s²-1)/s²) ≤ 0`
    let F : ℝ → ℝ := fun s => (s - 1) * Real.log (s - 1) + (s + 1) * Real.log (s + 1) - 2 * s * Real.log s
    have hF_deriv : ∀ s ∈ Set.Ioi (1 : ℝ), HasDerivAt F (Real.log ((s ^ 2 - 1) / s ^ 2)) s := by
      intro s hs
      have hs1 : 0 < s - 1 := by linarith [hs.out]
      have hs0 : 0 < s := by linarith [hs.out]
      have hsp : 0 < s + 1 := by linarith [hs.out]
      have hd1 : HasDerivAt (fun t : ℝ => (t - 1) * Real.log (t - 1)) (Real.log (s - 1) + 1) s := by
        have h := (Real.hasDerivAt_mul_log hs1.ne').comp s ((hasDerivAt_id s).sub_const 1)
        simpa only [Function.comp_def, id_eq, mul_one] using h
      have hd2 : HasDerivAt (fun t : ℝ => (t + 1) * Real.log (t + 1)) (Real.log (s + 1) + 1) s := by
        have h := (Real.hasDerivAt_mul_log hsp.ne').comp s ((hasDerivAt_id s).add_const 1)
        simpa only [Function.comp_def, id_eq, mul_one] using h
      have hd3 : HasDerivAt (fun t : ℝ => 2 * (t * Real.log t)) (2 * (Real.log s + 1)) s :=
        (Real.hasDerivAt_mul_log hs0.ne').const_mul 2
      have hsub := (hd1.add hd2).sub hd3
      have hfeq : F = ((fun t : ℝ => (t - 1) * Real.log (t - 1)) +
          fun t : ℝ => (t + 1) * Real.log (t + 1)) - fun t : ℝ => 2 * (t * Real.log t) := by
        funext t; dsimp [F]; ring
      have hdeq : Real.log ((s ^ 2 - 1) / s ^ 2) =
          Real.log (s - 1) + 1 + (Real.log (s + 1) + 1) - 2 * (Real.log s + 1) := by
        have hfac : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
        rw [hfac, Real.log_div (mul_pos hs1 hsp).ne' (pow_ne_zero 2 hs0.ne'),
          Real.log_mul hs1.ne' hsp.ne', Real.log_pow]
        push_cast; ring
      rw [hfeq, hdeq]
      exact hsub
    have hF_np : ∀ s ∈ Set.Ioi (1 : ℝ), Real.log ((s ^ 2 - 1) / s ^ 2) ≤ 0 := by
      intro s hs
      have hs0 : 0 < s := by linarith [hs.out]
      have hs1 : 0 < s ^ 2 - 1 := by nlinarith [hs.out]
      exact Real.log_nonpos (by positivity) (by rw [div_le_one (by positivity)]; nlinarith [hs.out])
    have hF_cont1 : ContinuousWithinAt F (Set.Ici 1) 1 := by
      have hF1 : F 1 = 2 * Real.log 2 := by simp [F]; norm_num
      rw [ContinuousWithinAt, hF1]
      have ht1 : Tendsto (fun s : ℝ => (s - 1) * Real.log (s - 1)) (𝓝[≥] 1) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ => (s - 1) * Real.log (s - 1)) :=
          Real.continuous_mul_log.comp (continuous_id.sub continuous_const)
        have h0 := (hc.continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ici 1))
        simpa using h0
      have ht2 : Tendsto (fun s : ℝ => (s + 1) * Real.log (s + 1) - 2 * s * Real.log s)
          (𝓝[≥] 1) (𝓝 (2 * Real.log 2)) := by
        have hc : ContinuousAt (fun s : ℝ => (s + 1) * Real.log (s + 1) - 2 * s * Real.log s) 1 := by
          refine ((continuousAt_id.add continuousAt_const).mul
            ((continuousAt_id.add continuousAt_const).log (by norm_num))).sub
            ((continuousAt_const.mul continuousAt_id).mul (continuousAt_id.log (by norm_num)))
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa [F, add_sub_assoc] using ht1.add ht2
    have hF_inf : Tendsto F atTop (𝓝 0) := by
      have heq : F =ᶠ[atTop] fun s : ℝ =>
          s * Real.log (1 - 1 / s ^ 2) + Real.log ((s + 1) / (s - 1)) := by
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with s hs
        have hs1 : 0 < s - 1 := by linarith
        have hs0 : 0 < s := by linarith
        have hsp : 0 < s + 1 := by linarith
        have h1 : 1 - 1 / s ^ 2 = ((s - 1) * (s + 1)) / s ^ 2 := by field_simp; ring
        rw [h1, Real.log_div (mul_pos hs1 hsp).ne' (pow_ne_zero 2 hs0.ne'),
          Real.log_mul hs1.ne' hsp.ne', Real.log_pow, Real.log_div hsp.ne' hs1.ne']
        dsimp [F]; ring
      refine Filter.Tendsto.congr' heq.symm ?_
      have ht1 : Tendsto (fun s : ℝ => s * Real.log (1 - 1 / s ^ 2)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun s : ℝ => (2 : ℝ) / s) atTop (𝓝 0))
        filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with s hs
        have h1 : 0 < 1 - 1 / s ^ 2 := by
          have : 1 / s ^ 2 < 1 / 4 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          linarith
        have hlog_np : Real.log (1 - 1 / s ^ 2) ≤ 0 :=
          Real.log_nonpos h1.le (by linarith [show (0 : ℝ) < 1 / s ^ 2 by positivity])
        have hlog_lb : -(2 / s ^ 2) ≤ Real.log (1 - 1 / s ^ 2) := by
          have hinv : (1 - 1 / s ^ 2)⁻¹ ≤ 1 + 2 / s ^ 2 := by
            rw [inv_le_iff_one_le_mul₀' h1]
            have hmul : (1 - 1 / s ^ 2) * (1 + 2 / s ^ 2) = 1 + (1 / s ^ 2) * (1 - 2 / s ^ 2) := by ring
            rw [hmul]
            have : 2 / s ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
            nlinarith [show (0 : ℝ) < 1 / s ^ 2 by positivity]
          have h2 : Real.log ((1 - 1 / s ^ 2)⁻¹) ≤ 2 / s ^ 2 :=
            (Real.log_le_log (inv_pos.mpr h1) hinv).trans
              (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / s ^ 2)])
          rw [Real.log_inv] at h2; linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith), abs_of_nonpos hlog_np]
        calc
          s * (-Real.log (1 - 1 / s ^ 2)) ≤ s * (2 / s ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = 2 / s := by field_simp
      have ht2 : Tendsto (fun s : ℝ => Real.log ((s + 1) / (s - 1))) atTop (𝓝 0) := by
        have hrat : Tendsto (fun s : ℝ => (s + 1) / (s - 1)) atTop (𝓝 1) := by
          have heq' : (fun s : ℝ => (s + 1) / (s - 1)) =ᶠ[atTop]
              fun s : ℝ => 1 + 2 / (s - 1) := by
            filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with s hs
            field_simp; ring
          refine Filter.Tendsto.congr' heq'.symm ?_
          have h0 : Tendsto (fun s : ℝ => (2 : ℝ) / (s - 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add h0
        have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
        simpa only [Function.comp_def, Real.log_one] using hcomp
      simpa using ht1.add ht2
    have hint_1' := integrableOn_Ioi_deriv_of_nonpos hF_cont1 hF_deriv hF_np hF_inf
    have hval_1' := integral_Ioi_of_hasDerivAt_of_nonpos hF_cont1 hF_deriv hF_np hF_inf
    have hEq1 : Set.EqOn (fun s : ℝ => Real.log (|s ^ 2 - 1| / s ^ 2))
        (fun s : ℝ => Real.log ((s ^ 2 - 1) / s ^ 2)) (Set.Ioi 1) := by
      intro s hs
      dsimp only
      rw [abs_of_pos (by nlinarith [hs.out] : 0 < s ^ 2 - 1)]
    have hint_1 := hint_1'.congr_fun hEq1.symm measurableSet_Ioi
    have hval_1 : ∫ s in Set.Ioi (1 : ℝ), Real.log (|s ^ 2 - 1| / s ^ 2) = -(2 * Real.log 2) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hEq1, hval_1']
      simp [F]; norm_num
    have hae_union : (Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) : Set ℝ) := by
      have hdiff : (Set.Ioi (0 : ℝ) \ (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ))) ⊆ {(1 : ℝ)} := by
        intro s hs
        simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, not_or, not_and,
          not_lt] at hs
        simp only [Set.mem_singleton_iff]
        linarith [hs.2.1 hs.1, hs.2.2]
      have hsub : Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := by
        intro s hs
        rcases hs with ⟨h0, _⟩ | h1
        · exact h0
        · exact lt_trans zero_lt_one (Set.mem_Ioi.mp h1)
      rw [ae_eq_set]
      exact ⟨measure_mono_null hdiff (measure_singleton 1), by simp [Set.sdiff_eq_empty.mpr hsub]⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
      rw [Set.disjoint_left]; intro s h1 h2; linarith [h1.2, h2.out]
    refine ⟨(hint_01.union hint_1).congr_set_ae hae_union, ?_⟩
    rw [setIntegral_congr_set hae_union, setIntegral_union hdisj measurableSet_Ioi hint_01 hint_1,
      hval_01, hval_1]
    ring
  -- Scale from `1` to `|x|`
  have habs_pos : 0 < |x| := abs_pos.mpr hx0
  have hcomp_eq : ∀ t : ℝ, Real.log (|t ^ 2 - x ^ 2| / t ^ 2) =
      Real.log (|(|x|⁻¹ * t) ^ 2 - 1| / (|x|⁻¹ * t) ^ 2) := by
    intro t
    congr 1
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rw [hsq]
    have h1 : (|x|⁻¹ * t) ^ 2 - 1 = (|x| ^ 2)⁻¹ * (t ^ 2 - |x| ^ 2) := by field_simp
    rw [h1, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos habs_pos 2)), mul_pow, inv_pow]
    field_simp
  have hint : IntegrableOn (fun t : ℝ => Real.log (|t ^ 2 - x ^ 2| / t ^ 2)) (Set.Ioi 0) := by
    simp_rw [hcomp_eq]
    exact integrableOn_Ioi_comp_mul_left (inv_pos.mpr habs_pos) h1.1
  refine ⟨hint, ?_⟩
  simp_rw [hcomp_eq]
  rw [MeasureTheory.integral_comp_mul_left_Ioi
    (fun s : ℝ => Real.log (|s ^ 2 - 1| / s ^ 2)) 0 (inv_pos.mpr habs_pos)]
  simp [h1.2]

/-- General complex log-norm integral: `∫_{0}^{∞} log(‖t² - z²‖ / t²) dt = π * |Im z|`. -/
lemma integral_log_norm_sq_sub_div (z : ℂ) :
    IntegrableOn (fun t : ℝ => Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)) = π * |z.im| := by
  let x := z.re
  let y := z.im
  have hreal := integral_log_abs_sq_sub_div_real x
  by_cases hy0 : y = 0
  · have hz : z = (x : ℂ) := Complex.ext rfl hy0
    have heq : ∀ t : ℝ, Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2) =
        Real.log (|t ^ 2 - x ^ 2| / t ^ 2) := by
      intro t
      rw [hz, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    simp_rw [heq]
    simpa [y, hy0] using hreal
  -- For `y ≠ 0`, split into the `y = 0` term plus `(1/2) * (log(1 + y²/(t-x)²) + log(1 + y²/(t+x)²))`
  have habsy : 0 < |y| := abs_pos.mpr hy0
  have hdiff_ae : ∀ t : ℝ, t ≠ x → t ≠ -x → t ≠ 0 →
      Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2) =
        Real.log (|t ^ 2 - x ^ 2| / t ^ 2) +
        (1 / 2 : ℝ) * (Real.log (1 + y ^ 2 / (t - x) ^ 2) + Real.log (1 + y ^ 2 / (t + x) ^ 2)) := by
    intro t htx htnx ht0
    have hfac : (t : ℂ) ^ 2 - z ^ 2 = ((t : ℂ) - z) * ((t : ℂ) + z) := by ring
    have hnorm1 : ‖(t : ℂ) - z‖ ^ 2 = (t - x) ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [x, y]; ring
    have hnorm2 : ‖(t : ℂ) + z‖ ^ 2 = (t + x) ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [x, y]; ring
    have htx2 : 0 < (t - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr htx)
    have htnx2 : 0 < (t + x) ^ 2 := sq_pos_of_ne_zero (by intro h; apply htnx; linarith)
    have hprod_pos : 0 < ((t - x) ^ 2 + y ^ 2) * ((t + x) ^ 2 + y ^ 2) := by positivity
    have hnorm_sq : (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2) ^ 2 =
        (|t ^ 2 - x ^ 2| / t ^ 2) ^ 2 * (1 + y ^ 2 / (t - x) ^ 2) * (1 + y ^ 2 / (t + x) ^ 2) := by
      rw [hfac, norm_mul, div_pow, mul_pow, hnorm1, hnorm2, div_pow, sq_abs]
      have h1 : (t ^ 2 - x ^ 2) ^ 2 = (t - x) ^ 2 * (t + x) ^ 2 := by ring
      have h2 : (t - x) ^ 2 * (1 + y ^ 2 / (t - x) ^ 2) = (t - x) ^ 2 + y ^ 2 := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ htx2.ne']
      have h3 : (t + x) ^ 2 * (1 + y ^ 2 / (t + x) ^ 2) = (t + x) ^ 2 + y ^ 2 := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ htnx2.ne']
      rw [h1]
      calc (((t - x) ^ 2 + y ^ 2) * ((t + x) ^ 2 + y ^ 2)) / (t ^ 2) ^ 2
          = (((t - x) ^ 2 * (1 + y ^ 2 / (t - x) ^ 2)) * ((t + x) ^ 2 * (1 + y ^ 2 / (t + x) ^ 2))) /
              (t ^ 2) ^ 2 := by rw [h2, h3]
        _ = ((t - x) ^ 2 * (t + x) ^ 2) / (t ^ 2) ^ 2 *
              (1 + y ^ 2 / (t - x) ^ 2) * (1 + y ^ 2 / (t + x) ^ 2) := by ring
    have h1_pos : 0 < ‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2 := by
      apply div_pos _ (sq_pos_of_ne_zero ht0)
      rw [hfac, norm_mul]
      have hne1 : (t : ℂ) - z ≠ 0 := by intro h; apply hy0; have := congrArg Complex.im h; simp at this; exact this
      have hne2 : (t : ℂ) + z ≠ 0 := by intro h; apply hy0; have := congrArg Complex.im h; simp at this; exact this
      exact mul_pos (norm_pos_iff.mpr hne1) (norm_pos_iff.mpr hne2)
    have h2_pos : 0 < |t ^ 2 - x ^ 2| / t ^ 2 := by
      apply div_pos _ (sq_pos_of_ne_zero ht0)
      rw [abs_pos]; intro h; have : (t - x) * (t + x) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact htx (sub_eq_zero.mp h')
      · exact htnx (by linarith)
    have hlog2 := congrArg Real.log hnorm_sq
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog2
    push_cast at hlog2
    linarith
  -- Compute `∫_ℝ log(1 + y² / s²) ds = 2 π |y|`
  have hbase_y : Integrable (fun s : ℝ => Real.log (1 + y ^ 2 / s ^ 2)) volume ∧
      (∫ s : ℝ, Real.log (1 + y ^ 2 / s ^ 2)) = 2 * π * |y| := by
    have h1 := integral_log_one_add_inv_sq
    have hrew : ∀ s : ℝ, Real.log (1 + y ^ 2 / s ^ 2) = Real.log (1 + 1 / (|y|⁻¹ * s) ^ 2) := by
      intro s; congr 2; rw [mul_pow, inv_pow, sq_abs]; field_simp
    have hint_pos : IntegrableOn (fun s : ℝ => Real.log (1 + y ^ 2 / s ^ 2)) (Set.Ioi 0) := by
      simp_rw [hrew]
      exact integrableOn_Ioi_comp_mul_left (inv_pos.mpr habsy) h1.1
    have hval_pos : ∫ s in Set.Ioi (0 : ℝ), Real.log (1 + y ^ 2 / s ^ 2) = π * |y| := by
      simp_rw [hrew]
      rw [MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ => Real.log (1 + 1 / u ^ 2)) 0 (inv_pos.mpr habsy),
        mul_zero, inv_inv, smul_eq_mul, h1.2, mul_comm]
    have hint_neg : IntegrableOn (fun s : ℝ => Real.log (1 + y ^ 2 / s ^ 2)) (Set.Iio 0) := by
      have h := hint_pos.comp_neg
      have hpre' : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext s; simp
      simpa [IntegrableOn, hpre', neg_sq] using h
    have hval_neg : ∫ s in Set.Iio (0 : ℝ), Real.log (1 + y ^ 2 / s ^ 2) = π * |y| := by
      rw [← integral_Iic_eq_integral_Iio]
      have h := integral_comp_neg_Ioi (0 : ℝ) (fun s : ℝ => Real.log (1 + y ^ 2 / s ^ 2))
      simpa [neg_sq, hval_pos] using h.symm
    have hae_univ : (Set.univ : Set ℝ) =ᵐ[volume] (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) := by
      have hdiff : Set.univ \ (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) ⊆ {(0 : ℝ)} := by
        intro s hs; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
          not_or, not_lt, true_and] at hs
        simp only [Set.mem_singleton_iff]; linarith [hs.1, hs.2]
      rw [ae_eq_set]
      exact ⟨measure_mono_null hdiff (measure_singleton 0), by simp⟩
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by
      rw [Set.disjoint_left]; intro s h1 h2; linarith [h1.out, h2.out]
    refine ⟨integrableOn_univ.mp ((hint_neg.union hint_pos).congr_set_ae hae_univ), ?_⟩
    rw [← setIntegral_univ, setIntegral_congr_set hae_univ,
      setIntegral_union hdisj measurableSet_Ioi hint_neg hint_pos, hval_neg, hval_pos]
    ring
  -- Shift by `± x` and combine `Ioi 0` integrals into full-line integral!
  have hint_sub : Integrable (fun t : ℝ => Real.log (1 + y ^ 2 / (t - x) ^ 2)) volume :=
    hbase_y.1.comp_sub_right x
  have hint_add : Integrable (fun t : ℝ => Real.log (1 + y ^ 2 / (t + x) ^ 2)) volume :=
    hbase_y.1.comp_add_right x
  have hsum_Ioi :
      ∫ t in Set.Ioi (0 : ℝ),
        (1 / 2 : ℝ) * (Real.log (1 + y ^ 2 / (t - x) ^ 2) + Real.log (1 + y ^ 2 / (t + x) ^ 2)) =
      π * |y| := by
    rw [integral_const_mul, integral_add hint_sub.integrableOn hint_add.integrableOn]
    have hneg_part : ∫ t in Set.Ioi (0 : ℝ), Real.log (1 + y ^ 2 / (t + x) ^ 2) =
        ∫ t in Set.Iio (0 : ℝ), Real.log (1 + y ^ 2 / (t - x) ^ 2) := by
      rw [← integral_Iic_eq_integral_Iio]
      have h := integral_comp_neg_Ioi (0 : ℝ) (fun t : ℝ => Real.log (1 + y ^ 2 / (t - x) ^ 2))
      simpa [show ∀ t : ℝ, (-t - x) ^ 2 = (t + x) ^ 2 by intro t; ring] using h
    rw [hneg_part]
    have hae_univ : (Set.univ : Set ℝ) =ᵐ[volume] (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) := by
      have hdiff : Set.univ \ (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) ⊆ {(0 : ℝ)} := by
        intro s hs; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
          not_or, not_lt, true_and] at hs
        simp only [Set.mem_singleton_iff]; linarith [hs.1, hs.2]
      rw [ae_eq_set]
      exact ⟨measure_mono_null hdiff (measure_singleton 0), by simp⟩
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by
      rw [Set.disjoint_left]; intro s h1 h2; linarith [h1.out, h2.out]
    rw [add_comm, ← setIntegral_union hdisj measurableSet_Ioi hint_sub.integrableOn hint_sub.integrableOn,
      ← setIntegral_congr_set hae_univ, setIntegral_univ,
      MeasureTheory.integral_sub_right_eq_self (fun s : ℝ => Real.log (1 + y ^ 2 / s ^ 2)) x,
      hbase_y.2]
    ring
  have hae_eq : (fun t : ℝ => Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)) =ᵐ[volume.restrict (Set.Ioi 0)]
      (fun t : ℝ => Real.log (|t ^ 2 - x ^ 2| / t ^ 2) +
        (1 / 2 : ℝ) * (Real.log (1 + y ^ 2 / (t - x) ^ 2) + Real.log (1 + y ^ 2 / (t + x) ^ 2))) := by
    have hnull : (volume.restrict (Set.Ioi (0 : ℝ))) ({x, -x, 0} : Set ℝ) = 0 := by
      have hfin : ({x, -x, 0} : Set ℝ).Finite := by simp
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hfin.measure_zero])) bot_le
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    exact hdiff_ae t ht.1 ht.2.1 ht.2.2
  have hint_half : IntegrableOn (fun t : ℝ =>
      (1 / 2 : ℝ) * (Real.log (1 + y ^ 2 / (t - x) ^ 2) + Real.log (1 + y ^ 2 / (t + x) ^ 2)))
      (Set.Ioi 0) :=
    (hint_sub.integrableOn.add hint_add.integrableOn).const_mul (1 / 2 : ℝ)
  have hint_rhs : IntegrableOn (fun t : ℝ => Real.log (|t ^ 2 - x ^ 2| / t ^ 2) +
      (1 / 2 : ℝ) * (Real.log (1 + y ^ 2 / (t - x) ^ 2) + Real.log (1 + y ^ 2 / (t + x) ^ 2)))
      (Set.Ioi 0) :=
    hreal.1.add hint_half
  refine ⟨hint_rhs.congr hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq, integral_add hreal.1 hint_half, hreal.2, hsum_Ioi, zero_add]

/-! ### Section 2: Matrix eigenvalue imaginary-part sum & Hermitian dilation algebra -/

/-- Sum of `|Im λ|` over all eigenvalues `λ` of a complex matrix `M` (counted with multiplicity). -/
noncomputable def sumAbsIm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  (M.charpoly.roots.map fun z : ℂ => |z.im|).sum

lemma sumAbsIm_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ sumAbsIm M := by
  unfold sumAbsIm
  exact Multiset.sum_nonneg fun r hr => by
    rcases Multiset.mem_map.mp hr with ⟨z, _, rfl⟩
    exact abs_nonneg _

lemma eval_charpoly_eq_det {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (t : ℂ) :
    M.charpoly.eval t = (t • (1 : Matrix (Fin m) (Fin m) ℂ) - M).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]

lemma det_sub_eq_prod_roots {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (t : ℂ) :
    (t • (1 : Matrix (Fin m) (Fin m) ℂ) - M).det =
      (M.charpoly.roots.map fun z : ℂ => t - z).prod := by
  rw [← eval_charpoly_eq_det]
  have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    M.charpoly_monic IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← hfac]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  simp

lemma sumAbsIm_eq_zero_of_isHermitian {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) : sumAbsIm M = 0 := by
  unfold sumAbsIm
  rw [hM.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin m)).val,
      |((RCLike.ofReal ∘ hM.eigenvalues) i : ℂ).im| = 0 := by
    intro i _; simp
  exact Multiset.sum_eq_zero fun r hr => by
    rcases Multiset.mem_map.mp hr with ⟨i, hi, rfl⟩
    exact hzero i hi

/-- Translation by a real scalar preserves `sumAbsIm`. -/
lemma sumAbsIm_sub_real_smul_one {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (c : ℝ) :
    sumAbsIm (M - (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) = sumAbsIm M := by
  have hchar : (M - (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).charpoly =
      M.charpoly.comp (Polynomial.X + Polynomial.C (c : ℂ)) := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      eval_charpoly_eq_det, eval_charpoly_eq_det]
    congr 1
    rw [add_smul]; abel
  have hroots : (M - (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).charpoly.roots =
      M.charpoly.roots.map (fun z : ℂ => z - (c : ℂ)) := by
    have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      M.charpoly_monic IsAlgClosed.card_roots_eq_natDegree
    have hprod : (M - (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).charpoly =
        ((M.charpoly.roots.map fun z : ℂ => z - (c : ℂ)).map fun a => Polynomial.X - Polynomial.C a).prod := by
      rw [hchar]
      conv_lhs => rw [← hfac]
      rw [Polynomial.multiset_prod_comp, Multiset.map_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun z _ => ?_
      simp [sub_eq_add_neg, add_assoc]
    rw [hprod, Polynomial.roots_multiset_prod]
    · rw [Multiset.bind_map]
      simp only [Polynomial.roots_X_sub_C]
      simpa using Multiset.bind_singleton (M.charpoly.roots.map fun z : ℂ => z - (c : ℂ)) id
    · intro h0
      rcases Multiset.mem_map.mp h0 with ⟨a, _, ha⟩
      exact Polynomial.X_sub_C_ne_zero a ha
  unfold sumAbsIm
  rw [hroots, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp

/-- If `P` is Hermitian positive definite (`∀ v ≠ 0, 0 < Re (vᴴ P v)`) and `Q` is Hermitian,
then `P * Q` has purely real spectrum (`sumAbsIm (P * Q) = 0`). -/
lemma sumAbsIm_mul_eq_zero_of_posDef_hermitian {m : ℕ}
    {P Q : Matrix (Fin m) (Fin m) ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hPpos : ∀ v : Fin m → ℂ, v ≠ 0 → 0 < (dotProduct (star v) (P *ᵥ v)).re) :
    sumAbsIm (P * Q) = 0 := by
  have hHerm_quad_im : ∀ (H : Matrix (Fin m) (Fin m) ℂ), H.IsHermitian →
      ∀ w : Fin m → ℂ, (dotProduct (star w) (H *ᵥ w)).im = 0 := by
    intro H hH w
    have hstar : star (dotProduct (star w) (H *ᵥ w)) = dotProduct (star w) (H *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hHji : star (H j i) = H i j := by
        have := congrFun (congrFun hH.eq i) j
        simpa [Matrix.conjTranspose_apply] using this
      rw [hHji]; ring
    simpa [Complex.conj_eq_iff_im] using hstar
  unfold sumAbsIm
  refine Multiset.sum_eq_zero fun r hr => ?_
  rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
  have hroot : (P * Q).charpoly.eval z = 0 := Polynomial.mem_roots (P * Q).charpoly_monic.ne_zero |>.mp hz
  have hdet0 : (z • (1 : Matrix (Fin m) (Fin m) ℂ) - P * Q).det = 0 := by
    rw [← eval_charpoly_eq_det, hroot]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have heig : (P * Q) *ᵥ v = z • v := by
    have h1 : z • v - (P * Q) *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv
    exact (sub_eq_zero.mp h1).symm
  by_cases hQv : Q *ᵥ v = 0
  · have hzv : z • v = 0 := by rw [← heig, ← Matrix.mulVec_mulVec, hQv, Matrix.mulVec_zero]
    have hz0 : z = 0 := (smul_eq_zero.mp hzv).resolve_right hv0
    simp [hz0]
  · have hinner_eq : dotProduct (star (Q *ᵥ v)) (P *ᵥ (Q *ᵥ v)) =
        z * dotProduct (star (Q *ᵥ v)) v := by
      rw [Matrix.mulVec_mulVec, heig, dotProduct_smul, smul_eq_mul]
    have hlhs_im : (dotProduct (star (Q *ᵥ v)) (P *ᵥ (Q *ᵥ v))).im = 0 :=
      hHerm_quad_im P hP (Q *ᵥ v)
    have hlhs_pos : 0 < (dotProduct (star (Q *ᵥ v)) (P *ᵥ (Q *ᵥ v))).re :=
      hPpos (Q *ᵥ v) hQv
    have hQv_im : (dotProduct (star (Q *ᵥ v)) v).im = 0 := by
      have hconj : star (dotProduct (star v) (Q *ᵥ v)) = dotProduct (star (Q *ᵥ v)) v := by
        rw [star_dotProduct, star_star, dotProduct_comm]
      rw [← hconj]
      simpa using hHerm_quad_im Q hQ v
    have hmul_im : z.im * (dotProduct (star (Q *ᵥ v)) v).re = 0 := by
      have him := congrArg Complex.im hinner_eq
      rw [hlhs_im, Complex.mul_im, hQv_im, mul_zero, zero_add] at him
      exact him.symm
    have hQv_re_ne : (dotProduct (star (Q *ᵥ v)) v).re ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re hinner_eq
      rw [Complex.mul_re, h0, hQv_im] at hre
      linarith
    have hzim : z.im = 0 := (mul_eq_zero.mp hmul_im).resolve_right hQv_re_ne
    simp [hzim]

/-- Integral representation of `π * sumAbsIm M` against any Hermitian comparison matrix `C₂`. -/
lemma integral_log_det_pair_eq_pi_sumAbsIm {m : ℕ}
    (M C₂ : Matrix (Fin m) (Fin m) ℂ) (hC₂ : C₂.IsHermitian) :
    IntegrableOn (fun t : ℝ =>
      Real.log (‖((t : ℂ) • 1 - M).det‖ / ‖((t : ℂ) • 1 - C₂).det‖) +
      Real.log (‖((-(t : ℂ)) • 1 - M).det‖ / ‖((-(t : ℂ)) • 1 - C₂).det‖)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ),
      (Real.log (‖((t : ℂ) • 1 - M).det‖ / ‖((t : ℂ) • 1 - C₂).det‖) +
       Real.log (‖((-(t : ℂ)) • 1 - M).det‖ / ‖((-(t : ℂ)) • 1 - C₂).det‖))) =
      π * sumAbsIm M := by
  let g : Matrix (Fin m) (Fin m) ℂ → ℝ → ℝ := fun X t =>
    (X.charpoly.roots.map fun z : ℂ => Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)).sum
  have hg_int : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      IntegrableOn (g X) (Set.Ioi 0) ∧ (∫ t in Set.Ioi (0 : ℝ), g X t) = π * sumAbsIm X := by
    intro X
    have hlist : ∀ s : Multiset ℂ,
        IntegrableOn (fun t : ℝ => (s.map fun z : ℂ => Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)).sum)
          (Set.Ioi 0) ∧
        (∫ t in Set.Ioi (0 : ℝ), (s.map fun z : ℂ => Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)).sum) =
          π * (s.map fun z : ℂ => |z.im|).sum := by
      intro s
      refine Multiset.induction_on s ?_ ?_
      · simp
      · intro z s ih
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have hz := integral_log_norm_sq_sub_div z
        refine ⟨hz.1.add ih.1, ?_⟩
        rw [integral_add hz.1 ih.1, hz.2, ih.2, mul_add]
    exact hlist X.charpoly.roots
  -- Pointwise equality outside the finitely many roots of `M` and `C₂`
  let bad : Set ℝ :=
    {0} ∪ (fun z : ℂ => z.re) '' (M.charpoly.roots.toFinset : Set ℂ) ∪
          (fun z : ℂ => -z.re) '' (M.charpoly.roots.toFinset : Set ℂ) ∪
          (fun z : ℂ => z.re) '' (C₂.charpoly.roots.toFinset : Set ℂ) ∪
          (fun z : ℂ => -z.re) '' (C₂.charpoly.roots.toFinset : Set ℂ)
  have hbad_null : (volume.restrict (Set.Ioi (0 : ℝ))) bad = 0 := by
    have hfin : bad.Finite := by
      refine ((((Set.finite_singleton 0).union ?_).union ?_).union ?_).union ?_
      all_goals exact (Finset.finite_toSet _).image _
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hfin.measure_zero])) bot_le
  have hae : (fun t : ℝ =>
      Real.log (‖((t : ℂ) • 1 - M).det‖ / ‖((t : ℂ) • 1 - C₂).det‖) +
      Real.log (‖((-(t : ℂ)) • 1 - M).det‖ / ‖((-(t : ℂ)) • 1 - C₂).det‖)) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun t : ℝ => g M t - g C₂ t := by
    filter_upwards [compl_mem_ae_iff.mpr hbad_null] with t ht
    have ht0 : t ≠ 0 := by
      intro h; apply ht; left; left; left; left; exact h
    have hne : ∀ X : Matrix (Fin m) (Fin m) ℂ,
        (∀ z ∈ X.charpoly.roots, t ≠ z.re ∧ t ≠ -z.re) →
        Real.log (‖((t : ℂ) • 1 - X).det‖ * ‖((-(t : ℂ)) • 1 - X).det‖ / (t ^ 2) ^ m) = g X t := by
      intro X hX
      rw [det_sub_eq_prod_roots, det_sub_eq_prod_roots]
      have hcard : X.charpoly.roots.card = m := by
        rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hprod : ∀ s : Multiset ℂ,
          (∀ z ∈ s, t ≠ z.re ∧ t ≠ -z.re) →
          Real.log (‖(s.map fun z => (t : ℂ) - z).prod‖ * ‖(s.map fun z => -(t : ℂ) - z).prod‖ /
            (t ^ 2) ^ s.card) =
          (s.map fun z : ℂ => Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)).sum := by
        intro s
        refine Multiset.induction_on s (by simp) fun z s ih hs => ?_
        have hz := hs z (Multiset.mem_cons_self z s)
        have hnz1 : (t : ℂ) - z ≠ 0 := by
          intro h; exact hz.1 (by have := congrArg Complex.re h; simp at this; linarith)
        have hnz2 : -(t : ℂ) - z ≠ 0 := by
          intro h; exact hz.2 (by have := congrArg Complex.re h; simp at this; linarith)
        have hsq : ‖(t : ℂ) - z‖ * ‖-(t : ℂ) - z‖ = ‖(t : ℂ) ^ 2 - z ^ 2‖ := by
          rw [← norm_mul]
          have : ((t : ℂ) - z) * (-(t : ℂ) - z) = -((t : ℂ) ^ 2 - z ^ 2) := by ring
          rw [this, norm_neg]
        have hs_pos : 0 < ‖(s.map fun w => (t : ℂ) - w).prod‖ *
            ‖(s.map fun w => -(t : ℂ) - w).prod‖ / (t ^ 2) ^ s.card := by
          have hp1 : (s.map fun w => (t : ℂ) - w).prod ≠ 0 := by
            intro h0; rcases Multiset.prod_eq_zero_iff.mp h0 with h0'
            rcases Multiset.mem_map.mp h0' with ⟨w, hw, hweq⟩
            exact (hs w (Multiset.mem_cons_of_mem hw)).1 (by have := congrArg Complex.re hweq; simp at this; linarith)
          have hp2 : (s.map fun w => -(t : ℂ) - w).prod ≠ 0 := by
            intro h0; rcases Multiset.prod_eq_zero_iff.mp h0 with h0'
            rcases Multiset.mem_map.mp h0' with ⟨w, hw, hweq⟩
            exact (hs w (Multiset.mem_cons_of_mem hw)).2 (by have := congrArg Complex.re hweq; simp at this; linarith)
          exact div_pos (mul_pos (norm_pos_iff.mpr hp1) (norm_pos_iff.mpr hp2))
            (pow_pos (sq_pos_of_ne_zero ht0) _)
        have hz_pos : 0 < ‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2 := by
          rw [← hsq]; exact div_pos (mul_pos (norm_pos_iff.mpr hnz1) (norm_pos_iff.mpr hnz2))
            (sq_pos_of_ne_zero ht0)
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons,
          norm_mul]
        rw [pow_succ (t ^ 2) s.card]
        have hrew :
            ‖(t : ℂ) - z‖ * ‖(s.map fun w => (t : ℂ) - w).prod‖ *
              (‖-(t : ℂ) - z‖ * ‖(s.map fun w => -(t : ℂ) - w).prod‖) /
              ((t ^ 2) ^ s.card * t ^ 2) =
            (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2) *
              (‖(s.map fun w => (t : ℂ) - w).prod‖ * ‖(s.map fun w => -(t : ℂ) - w).prod‖ /
                (t ^ 2) ^ s.card) := by
          rw [← hsq]; ring
        rw [hrew, Real.log_mul hz_pos.ne' hs_pos.ne', ih (fun w hw => hs w (Multiset.mem_cons_of_mem hw))]
      have hp := hprod X.charpoly.roots hX
      rwa [hcard] at hp
    have hM_ne : ∀ z ∈ M.charpoly.roots, t ≠ z.re ∧ t ≠ -z.re := by
      intro z hz
      constructor
      · intro heq; apply ht; left; left; left; right; exact ⟨z, Multiset.mem_toFinset.mpr hz, heq.symm⟩
      · intro heq; apply ht; left; left; right; exact ⟨z, Multiset.mem_toFinset.mpr hz, heq.symm⟩
    have hC_ne : ∀ z ∈ C₂.charpoly.roots, t ≠ z.re ∧ t ≠ -z.re := by
      intro z hz
      constructor
      · intro heq; apply ht; left; right; exact ⟨z, Multiset.mem_toFinset.mpr hz, heq.symm⟩
      · intro heq; apply ht; right; exact ⟨z, Multiset.mem_toFinset.mpr hz, heq.symm⟩
    have hdet_ne : ∀ X : Matrix (Fin m) (Fin m) ℂ,
        (∀ z ∈ X.charpoly.roots, t ≠ z.re ∧ t ≠ -z.re) →
        ‖((t : ℂ) • 1 - X).det‖ ≠ 0 ∧ ‖((-(t : ℂ)) • 1 - X).det‖ ≠ 0 := by
      intro X hX
      rw [det_sub_eq_prod_roots, det_sub_eq_prod_roots]
      constructor <;> rw [norm_ne_zero_iff] <;> intro h0 <;>
        rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨z, hz, hzeq⟩
      · exact (hX z hz).1 (by have := congrArg Complex.re hzeq; simp at this; linarith)
      · exact (hX z hz).2 (by have := congrArg Complex.re hzeq; simp at this; linarith)
    have hM0 := hdet_ne M hM_ne
    have hC0 := hdet_ne C₂ hC_ne
    rw [← hne M hM_ne, ← hne C₂ hC_ne,
      Real.log_div hM0.1 hC0.1, Real.log_div hM0.2 hC0.2,
      Real.log_div (mul_ne_zero hM0.1 hM0.2) (pow_ne_zero m (pow_ne_zero 2 ht0)),
      Real.log_div (mul_ne_zero hC0.1 hC0.2) (pow_ne_zero m (pow_ne_zero 2 ht0)),
      Real.log_mul hM0.1 hM0.2, Real.log_mul hC0.1 hC0.2]
    ring
  have hint_diff : IntegrableOn (fun t : ℝ => g M t - g C₂ t) (Set.Ioi 0) :=
    (hg_int M).1.sub (hg_int C₂).1
  refine ⟨hint_diff.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_sub (hg_int M).1 (hg_int C₂).1,
    (hg_int M).2, (hg_int C₂).2, sumAbsIm_eq_zero_of_isHermitian hC₂, mul_zero, sub_zero]

/-! ### Section 3: Master Identity via Fubini, telescoping, and dominated convergence -/

/-- Uniform integral bound on the lower logarithmic tail `max 0 (-log |s - r| - M)`:
for any `r ∈ ℝ` and `M ≥ 0`, its integral over all of `ℝ` is `2 * exp (-M)`. -/
lemma integrable_max_zero_neg_log_abs_sub (r : ℝ) {M : ℝ} (_hM : 0 ≤ M) :
    Integrable (fun s : ℝ => max 0 (-Real.log |s - r| - M)) volume ∧
    (∫ s : ℝ, max 0 (-Real.log |s - r| - M)) = 2 * Real.exp (-M) := by
  let δ : ℝ := Real.exp (-M)
  have hδ : 0 < δ := Real.exp_pos (-M)
  let φ : ℝ → ℝ := fun s => max 0 (-Real.log |s - r| - M)
  have hsupp : φ = (Set.Ioo (r - δ) (r + δ)).indicator φ := by
    funext s
    by_cases hs : s ∈ Set.Ioo (r - δ) (r + δ)
    · simp [Set.indicator_of_mem hs]
    · simp only [Set.indicator_of_notMem hs]
      have hge : δ ≤ |s - r| := by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hs
        rcases hs with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hlog : -M ≤ Real.log |s - r| := by
        have := Real.log_le_log hδ hge
        rwa [Real.log_exp] at this
      exact max_eq_left (by linarith)
  have hae_Ioo : φ =ᵐ[volume.restrict (Set.Ioo (r - δ) (r + δ))]
      fun s : ℝ => -Real.log (s - r) - M := by
    have hnull : (volume.restrict (Set.Ioo (r - δ) (r + δ))) ({r} : Set ℝ) = 0 := by
      simp
    filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hnull] with s hs hne
    have hne' : s - r ≠ 0 := sub_ne_zero.mpr (by simpa using hne)
    have hlt : |s - r| < δ := by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
    have hlog : Real.log |s - r| < -M := by
      have := Real.log_lt_log (abs_pos.mpr hne') hlt
      rwa [Real.log_exp] at this
    dsimp [φ]
    rw [max_eq_right (by linarith), Real.log_abs]
  have hint_lin : IntervalIntegrable (fun s : ℝ => -Real.log (s - r) - M) volume (r - δ) (r + δ) := by
    have hlog : IntervalIntegrable (fun s : ℝ => Real.log (s - r)) volume (r - δ) (r + δ) := by
      have h := (intervalIntegral.intervalIntegrable_log' (a := -δ) (b := δ)).comp_sub_right r
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
    exact hlog.neg.sub intervalIntegrable_const
  have hint_Ioo : IntegrableOn φ (Set.Ioo (r - δ) (r + δ)) := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : r - δ ≤ r + δ)).mp hint_lin
    exact h1.congr hae_Ioo.symm
  have hint_univ : Integrable φ volume := by
    rw [hsupp]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr hint_Ioo
  refine ⟨hint_univ, ?_⟩
  have hval_Ioo : ∫ s in Set.Ioo (r - δ) (r + δ), φ s = 2 * δ := by
    rw [integral_congr_ae hae_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : r - δ ≤ r + δ)]
    have hlog_int : IntervalIntegrable (fun s : ℝ => Real.log (s - r)) volume (r - δ) (r + δ) := by
      have h := (intervalIntegral.intervalIntegrable_log' (a := -δ) (b := δ)).comp_sub_right r
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
    have hlog_neg : IntervalIntegrable (fun s : ℝ => -Real.log (s - r)) volume (r - δ) (r + δ) :=
      hlog_int.neg
    rw [intervalIntegral.integral_sub hlog_neg intervalIntegrable_const,
      intervalIntegral.integral_neg, intervalIntegral.integral_const,
      intervalIntegral.integral_comp_sub_right Real.log r]
    simp only [show r - δ - r = -δ by ring, show r + δ - r = δ by ring,
      integral_log, Real.log_neg_eq_log, smul_eq_mul]
    have hlogδ : Real.log δ = -M := Real.log_exp (-M)
    rw [hlogδ]
    ring
  calc
    ∫ s : ℝ, φ s = ∫ s : ℝ, (Set.Ioo (r - δ) (r + δ)).indicator φ s := by rw [← hsupp]
    _ = ∫ s in Set.Ioo (r - δ) (r + δ), φ s := integral_indicator measurableSet_Ioo
    _ = 2 * Real.exp (-M) := hval_Ioo

/-- Subadditivity of `max 0 (∑ a_j - M)` over a finite multiset. -/
lemma max_zero_sum_sub_le (s : Multiset ℝ) (M : ℝ) (hs : s.card ≠ 0) :
    max 0 (s.sum - M) ≤ (s.map fun a => max 0 (a - M / (s.card : ℝ))).sum := by
  have hsum_nn : 0 ≤ (s.map fun a => max 0 (a - M / (s.card : ℝ))).sum :=
    Multiset.sum_nonneg fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨a, _, rfl⟩; exact le_max_left 0 _
  refine max_le hsum_nn ?_
  have hterm : s.sum - M = (s.map fun a => a - M / (s.card : ℝ)).sum := by
    have hconst : (s.map fun _ => M / (s.card : ℝ)).sum = M := by
      rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
      have hne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
      field_simp
    have hsub : ∀ t : Multiset ℝ, (t.map fun a => a - M / (s.card : ℝ)).sum =
        t.sum - (t.map fun _ => M / (s.card : ℝ)).sum := by
      intro t
      refine Multiset.induction_on t (by simp) fun a t ih => ?_
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
    rw [hsub s, hconst]
  rw [hterm]
  have hle : ∀ t : Multiset ℝ,
      (t.map fun a => a - M / (s.card : ℝ)).sum ≤
        (t.map fun a => max 0 (a - M / (s.card : ℝ))).sum := by
    intro t
    refine Multiset.induction_on t (by simp) fun a t ih => ?_
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (le_max_right 0 _) ih
  exact hle s

/-- Elementary eigenvalue norm bound: every root `z` of `M.charpoly` has `‖z‖ ≤ ∑ i j, ‖M i j‖`. -/
lemma root_norm_le_sum_entries {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) {z : ℂ}
    (hz : z ∈ M.charpoly.roots) :
    ‖z‖ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖M i j‖ := by
  have hroot : M.charpoly.eval z = 0 := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hz
  have hdet0 : (z • (1 : Matrix (Fin m) (Fin m) ℂ) - M).det = 0 := by
    rw [← eval_charpoly_eq_det, hroot]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have heig : M *ᵥ v = z • v := by
    have h1 : z • v - M *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv
    exact (sub_eq_zero.mp h1).symm
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv0; funext i
    have : i ∈ (∅ : Finset (Fin m)) := hemp ▸ Finset.mem_univ i
    exact absurd this (Finset.notMem_empty i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) (fun i => ‖v i‖) hne
  have hvpos : 0 < ‖v i₀‖ := by
    by_contra hle
    push Not at hle
    apply hv0; funext i
    have : ‖v i‖ ≤ 0 := (hi₀ i (Finset.mem_univ i)).trans hle
    exact norm_le_zero_iff.mp this
  have hbound : ‖z‖ * ‖v i₀‖ ≤ (∑ i : Fin m, ∑ j : Fin m, ‖M i j‖) * ‖v i₀‖ := by
    calc
      ‖z‖ * ‖v i₀‖ = ‖(z • v) i₀‖ := by simp
      _ = ‖(M *ᵥ v) i₀‖ := by rw [heig]
      _ = ‖∑ j : Fin m, M i₀ j * v j‖ := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin m, ‖M i₀ j * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, ‖M i₀ j‖ * ‖v j‖ := by simp_rw [norm_mul]
      _ ≤ ∑ j : Fin m, ‖M i₀ j‖ * ‖v i₀‖ :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j : Fin m, ‖M i₀ j‖) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i : Fin m, ∑ j : Fin m, ‖M i j‖) * ‖v i₀‖ :=
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i₀))
              hvpos.le
  exact le_of_mul_le_mul_right hbound hvpos

/-- Uniform `L¹` bound on `t ↦ log(‖t² - z²‖ / t²)` over `(0, ∞)` whenever `‖z‖ ≤ K` (`K ≥ 1`). -/
lemma lintegral_abs_log_norm_sq_sub_div_le {K : ℝ} (hK : 1 ≤ K) {z : ℂ} (hz : ‖z‖ ≤ K) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)|) ≤
      ENNReal.ofReal (8 * K * Real.log (3 * K) + K + 8) := by
  have hKpos : 0 < K := by linarith
  have hlog3K : 0 ≤ Real.log (3 * K) := Real.log_nonneg (by linarith)
  -- Split `Ioi 0` into `Ioo 0 (2*K)` and `Ioi (2*K)`
  have hae_split : (Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume]
      (Set.Ioo (0 : ℝ) (2 * K) ∪ Set.Ioi (2 * K) : Set ℝ) := by
    have hdiff : Set.Ioi (0 : ℝ) \ (Set.Ioo (0 : ℝ) (2 * K) ∪ Set.Ioi (2 * K)) ⊆ {2 * K} := by
      intro t ht
      simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, not_or, not_and,
        not_lt] at ht
      simp only [Set.mem_singleton_iff]
      linarith [ht.2.1 ht.1, ht.2.2]
    have hsub : Set.Ioo (0 : ℝ) (2 * K) ∪ Set.Ioi (2 * K) ⊆ Set.Ioi (0 : ℝ) := by
      intro t ht
      rcases ht with ⟨h0, _⟩ | h1
      · exact h0
      · exact lt_trans (by linarith) (Set.mem_Ioi.mp h1)
    rw [ae_eq_set]
    exact ⟨measure_mono_null hdiff (measure_singleton _), by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (2 * K)) (Set.Ioi (2 * K)) := by
    rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2, h2.out]
  -- Part 1: On `Ioi (2*K)`, `|log(‖t² - z²‖ / t²)| ≤ 2 K² / t²`, integral `= K`
  have htail : (∫⁻ t in Set.Ioi (2 * K), ENNReal.ofReal |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)|) ≤
      ENNReal.ofReal K := by
    have hle : ∀ t ∈ Set.Ioi (2 * K),
        |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)| ≤ 2 * K ^ 2 / t ^ 2 := by
      intro t ht
      have ht2K : 2 * K < t := ht.out
      have htpos : 0 < t := by linarith
      have hu_le : ‖z‖ ^ 2 / t ^ 2 ≤ K ^ 2 / t ^ 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz 2) (by positivity)
      have hK2t2 : K ^ 2 / t ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hrew : ‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2 = ‖(1 : ℂ) - z ^ 2 / (t : ℂ) ^ 2‖ := by
        have ht2 : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr htpos.ne')
        have h1 : ((t : ℂ) ^ 2 - z ^ 2) / (t : ℂ) ^ 2 = 1 - z ^ 2 / (t : ℂ) ^ 2 := by
          rw [sub_div, div_self ht2]
        rw [← h1, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
      have hznorm : ‖z ^ 2 / (t : ℂ) ^ 2‖ ≤ K ^ 2 / t ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
        exact hu_le
      have hlo : 1 - K ^ 2 / t ^ 2 ≤ ‖(1 : ℂ) - z ^ 2 / (t : ℂ) ^ 2‖ := by
        have := norm_sub_norm_le (1 : ℂ) (z ^ 2 / (t : ℂ) ^ 2)
        simp only [norm_one] at this
        linarith
      have hhi : ‖(1 : ℂ) - z ^ 2 / (t : ℂ) ^ 2‖ ≤ 1 + K ^ 2 / t ^ 2 := by
        have := norm_sub_le (1 : ℂ) (z ^ 2 / (t : ℂ) ^ 2)
        simp only [norm_one] at this
        linarith
      rw [hrew, abs_le]
      constructor
      · have hpos1 : 0 < 1 - K ^ 2 / t ^ 2 := by linarith
        have hpos2 : 0 < ‖(1 : ℂ) - z ^ 2 / (t : ℂ) ^ 2‖ := lt_of_lt_of_le hpos1 hlo
        have hlog1 : Real.log (1 - K ^ 2 / t ^ 2) ≤ Real.log ‖(1 : ℂ) - z ^ 2 / (t : ℂ) ^ 2‖ :=
          Real.log_le_log hpos1 hlo
        have hinv : (1 - K ^ 2 / t ^ 2)⁻¹ ≤ 1 + 2 * K ^ 2 / t ^ 2 := by
          rw [inv_le_iff_one_le_mul₀' hpos1]
          have hmul : (1 - K ^ 2 / t ^ 2) * (1 + 2 * K ^ 2 / t ^ 2) =
              1 + (K ^ 2 / t ^ 2) * (1 - 2 * (K ^ 2 / t ^ 2)) := by ring
          rw [hmul]
          nlinarith [show (0 : ℝ) ≤ K ^ 2 / t ^ 2 by positivity]
        have hlog2 : Real.log ((1 - K ^ 2 / t ^ 2)⁻¹) ≤ 2 * K ^ 2 / t ^ 2 :=
          (Real.log_le_log (inv_pos.mpr hpos1) hinv).trans
            (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * K ^ 2 / t ^ 2)])
        rw [Real.log_inv] at hlog2
        linarith
      · have hpos2 : 0 < ‖(1 : ℂ) - z ^ 2 / (t : ℂ) ^ 2‖ := lt_of_lt_of_le (by linarith) hlo
        have hlog1 : Real.log ‖(1 : ℂ) - z ^ 2 / (t : ℂ) ^ 2‖ ≤ Real.log (1 + K ^ 2 / t ^ 2) :=
          Real.log_le_log hpos2 hhi
        have hlog2 : Real.log (1 + K ^ 2 / t ^ 2) ≤ K ^ 2 / t ^ 2 := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + K ^ 2 / t ^ 2)]
        have h2eq : 2 * K ^ 2 / t ^ 2 = 2 * (K ^ 2 / t ^ 2) := by ring
        linarith [show (0 : ℝ) ≤ K ^ 2 / t ^ 2 by positivity]
    have hpow_int : IntegrableOn (fun t : ℝ => 2 * K ^ 2 / t ^ 2) (Set.Ioi (2 * K)) := by
      have h1 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi (2 * K)) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
      have h2 : IntegrableOn (fun t : ℝ => (2 * K ^ 2) * t ^ (-2 : ℝ)) (Set.Ioi (2 * K)) :=
        h1.const_mul (2 * K ^ 2)
      refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only
      have ht0 : 0 < t := lt_trans (by linarith) ht.out
      rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
    have hpow_val : ∫ t in Set.Ioi (2 * K), (2 * K ^ 2 / t ^ 2) = K := by
      have h1 : ∫ t in Set.Ioi (2 * K), t ^ (-2 : ℝ) = -(2 * K) ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) :=
        integral_Ioi_rpow_of_lt (by norm_num) (by linarith)
      have heq : Set.EqOn (fun t : ℝ => 2 * K ^ 2 / t ^ 2)
          (fun t : ℝ => (2 * K ^ 2) * t ^ (-2 : ℝ)) (Set.Ioi (2 * K)) := by
        intro t ht
        dsimp only
        have ht0 : 0 < t := lt_trans (by linarith) ht.out
        rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, h1]
      norm_num
      rw [Real.rpow_neg_one]
      field_simp
    calc
      ∫⁻ t in Set.Ioi (2 * K), ENNReal.ofReal |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)|
          ≤ ∫⁻ t in Set.Ioi (2 * K), ENNReal.ofReal (2 * K ^ 2 / t ^ 2) := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht => ENNReal.ofReal_le_ofReal (hle t ht)
      _ = ENNReal.ofReal (∫ t in Set.Ioi (2 * K), (2 * K ^ 2 / t ^ 2)) :=
            (ofReal_integral_eq_lintegral_ofReal hpow_int
              (ae_of_all _ fun _ => by positivity)).symm
      _ = ENNReal.ofReal K := by rw [hpow_val]
  -- Part 2: On `Ioo 0 (2*K)`, bound `|log(‖t² - z²‖ / t²)| ≤ 4 log(3K) + φ(t, z.re) + φ(t, -z.re) + 2 φ(t, 0)`
  have hhead : (∫⁻ t in Set.Ioo (0 : ℝ) (2 * K), ENNReal.ofReal |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)|) ≤
      ENNReal.ofReal (8 * K * Real.log (3 * K) + 8) := by
    let φ : ℝ → ℝ → ℝ := fun r t => max 0 (-Real.log |t - r|)
    let dom : ℝ → ℝ := fun t => 4 * Real.log (3 * K) + φ z.re t + φ (-z.re) t + 2 * φ 0 t
    have hφi : ∀ r : ℝ, IntegrableOn (φ r) (Set.Ioo 0 (2 * K)) := fun r => by
      have h := (integrable_max_zero_neg_log_abs_sub r le_rfl).1.integrableOn (s := Set.Ioo 0 (2 * K))
      simpa [φ] using h
    have hc : IntegrableOn (fun _ : ℝ => 4 * Real.log (3 * K)) (Set.Ioo 0 (2 * K)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have h12 : IntegrableOn (fun t : ℝ => 4 * Real.log (3 * K) + φ z.re t) (Set.Ioo 0 (2 * K)) :=
      hc.add (hφi z.re)
    have h123 : IntegrableOn (fun t : ℝ => 4 * Real.log (3 * K) + φ z.re t + φ (-z.re) t) (Set.Ioo 0 (2 * K)) :=
      h12.add (hφi (-z.re))
    have hdom_int : IntegrableOn dom (Set.Ioo 0 (2 * K)) := h123.add ((hφi 0).const_mul 2)
    have hdom_le : ∫ t in Set.Ioo (0 : ℝ) (2 * K), dom t ≤ 8 * K * Real.log (3 * K) + 8 := by
      have hφ_le : ∀ r : ℝ, ∫ t in Set.Ioo (0 : ℝ) (2 * K), φ r t ≤ 2 := by
        intro r
        have h := integrable_max_zero_neg_log_abs_sub r le_rfl
        have h1 : ∫ t in Set.Ioo (0 : ℝ) (2 * K), φ r t ≤ ∫ t : ℝ, φ r t :=
          setIntegral_le_integral (by simpa [φ] using h.1) (ae_of_all _ fun _ => le_max_left 0 _)
        have h2 : ∫ t : ℝ, φ r t = 2 := by simpa [φ] using h.2
        linarith
      dsimp only [dom]
      rw [integral_add h123 ((hφi 0).const_mul 2), integral_add h12 (hφi (-z.re)),
        integral_add hc (hφi z.re), integral_const_mul (2 : ℝ), setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 * K - 0)]
      linarith [hφ_le z.re, hφ_le (-z.re), hφ_le 0]
    have hae_le : (fun t : ℝ => ENNReal.ofReal |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)|)
        ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (2 * K))] fun t : ℝ => ENNReal.ofReal (dom t) := by
      have hnull : (volume.restrict (Set.Ioo (0 : ℝ) (2 * K))) ({z.re, -z.re} : Set ℝ) = 0 := by
        have hfin : ({z.re, -z.re} : Set ℝ).Finite := by simp
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hfin.measure_zero])) bot_le
      filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hnull] with t ht hne
      apply ENNReal.ofReal_le_ofReal
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
      have ht0 : 0 < t := ht.1
      have ht2K : t < 2 * K := ht.2
      have hterm : ∀ w : ℂ, ‖w‖ ≤ K → t ≠ w.re →
          |Real.log ‖(t : ℂ) - w‖| ≤ Real.log (3 * K) + φ w.re t := by
        intro w hw htw
        have hge : |t - w.re| ≤ ‖(t : ℂ) - w‖ := by
          have := Complex.abs_re_le_norm ((t : ℂ) - w)
          simpa using this
        have hpos : 0 < ‖(t : ℂ) - w‖ := lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr htw)) hge
        have hle : ‖(t : ℂ) - w‖ ≤ 3 * K := by
          calc ‖(t : ℂ) - w‖ ≤ ‖(t : ℂ)‖ + ‖w‖ := norm_sub_le _ _
          _ ≤ 2 * K + K := add_le_add (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht2K.le) hw
          _ = 3 * K := by ring
        rw [abs_le]
        constructor
        · have h1 : Real.log |t - w.re| ≤ Real.log ‖(t : ℂ) - w‖ :=
            Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr htw)) hge
          have h2 : -Real.log |t - w.re| ≤ φ w.re t := le_max_right 0 _
          linarith
        · have h1 : Real.log ‖(t : ℂ) - w‖ ≤ Real.log (3 * K) := Real.log_le_log hpos hle
          have h2 : 0 ≤ φ w.re t := le_max_left 0 _
          linarith
      have h1 := hterm z hz hne.1
      have h2 := hterm (-z) (by simpa using hz) (by simpa using hne.2)
      have h3 : |Real.log t| ≤ Real.log (3 * K) + φ 0 t := by
        have h := hterm 0 (by simp; linarith) ht0.ne'
        simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] using h
      have hfac : (t : ℂ) ^ 2 - z ^ 2 = ((t : ℂ) - z) * ((t : ℂ) - (-z)) := by ring
      have hne1 : ‖(t : ℂ) - z‖ ≠ 0 := (lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hne.1))
        (by simpa using Complex.abs_re_le_norm ((t : ℂ) - z))).ne'
      have hne2 : ‖(t : ℂ) - (-z)‖ ≠ 0 := (lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr (by simpa using hne.2)))
        (by simpa using Complex.abs_re_le_norm ((t : ℂ) - (-z)))).ne'
      have hlog_eq : Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2) =
          Real.log ‖(t : ℂ) - z‖ + Real.log ‖(t : ℂ) - (-z)‖ - 2 * Real.log t := by
        rw [hfac, norm_mul, Real.log_div (mul_ne_zero hne1 hne2) (pow_ne_zero 2 ht0.ne'),
          Real.log_mul hne1 hne2, Real.log_pow]
        push_cast; ring
      rw [hlog_eq]
      have habs : |Real.log ‖(t : ℂ) - z‖ + Real.log ‖(t : ℂ) - (-z)‖ - 2 * Real.log t| ≤
          |Real.log ‖(t : ℂ) - z‖| + |Real.log ‖(t : ℂ) - (-z)‖| + 2 * |Real.log t| := by
        calc
          |Real.log ‖(t : ℂ) - z‖ + Real.log ‖(t : ℂ) - (-z)‖ - 2 * Real.log t|
              ≤ |Real.log ‖(t : ℂ) - z‖ + Real.log ‖(t : ℂ) - (-z)‖| + |2 * Real.log t| := abs_sub _ _
          _ ≤ (|Real.log ‖(t : ℂ) - z‖| + |Real.log ‖(t : ℂ) - (-z)‖|) + 2 * |Real.log t| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                exact add_le_add (abs_add_le _ _) le_rfl
          _ = |Real.log ‖(t : ℂ) - z‖| + |Real.log ‖(t : ℂ) - (-z)‖| + 2 * |Real.log t| := by ring
      dsimp [dom]
      have hneg_re : (-z).re = -z.re := Complex.neg_re z
      rw [hneg_re] at h2
      linarith
    calc
      ∫⁻ t in Set.Ioo (0 : ℝ) (2 * K), ENNReal.ofReal |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)|
          ≤ ∫⁻ t in Set.Ioo (0 : ℝ) (2 * K), ENNReal.ofReal (dom t) := lintegral_mono_ae hae_le
      _ = ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) (2 * K), dom t) :=
            (ofReal_integral_eq_lintegral_ofReal hdom_int (ae_of_all _ fun t => by
              dsimp [dom, φ]; linarith [le_max_left 0 (-Real.log |t - z.re|),
                le_max_left 0 (-Real.log |t - (-z.re)|), le_max_left 0 (-Real.log |t - 0|)])).symm
      _ ≤ ENNReal.ofReal (8 * K * Real.log (3 * K) + 8) := ENNReal.ofReal_le_ofReal hdom_le
  -- Combine both pieces
  calc
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)|
        = ∫⁻ t in Set.Ioo (0 : ℝ) (2 * K) ∪ Set.Ioi (2 * K),
            ENNReal.ofReal |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)| :=
          setLIntegral_congr hae_split
    _ = (∫⁻ t in Set.Ioo (0 : ℝ) (2 * K), ENNReal.ofReal |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)|) +
        (∫⁻ t in Set.Ioi (2 * K), ENNReal.ofReal |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)|) :=
          lintegral_union measurableSet_Ioi hdisj
    _ ≤ ENNReal.ofReal (8 * K * Real.log (3 * K) + 8) + ENNReal.ofReal K := add_le_add hhead htail
    _ = ENNReal.ofReal (8 * K * Real.log (3 * K) + K + 8) := by
          rw [← ENNReal.ofReal_add (by positivity) hKpos.le]; congr 1; ring

/-- Perturbation bound for a finite product `∏ (a_i + z * b_i) - ∏ a_i`. -/
lemma norm_prod_add_smul_sub_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) {K : ℝ} (hK : 1 ≤ K)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ K) (hb : ∀ i ∈ s, ‖b i‖ ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(∏ i ∈ s, (a i + z * b i)) - ∏ i ∈ s, a i‖ ≤ (s.card : ℝ) * (2 * K) ^ s.card * ‖z‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have ha_s : ∀ j ∈ s, ‖a j‖ ≤ K := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hb_s : ∀ j ∈ s, ‖b j‖ ≤ K := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have hai : ‖a i‖ ≤ K := ha i (Finset.mem_insert_self i s)
    have hbi : ‖b i‖ ≤ K := hb i (Finset.mem_insert_self i s)
    have h1 : ‖a i + z * b i‖ ≤ 2 * K := by
      calc ‖a i + z * b i‖ ≤ ‖a i‖ + ‖z * b i‖ := norm_add_le _ _
      _ = ‖a i‖ + ‖z‖ * ‖b i‖ := by rw [norm_mul]
      _ ≤ K + 1 * K := add_le_add hai (mul_le_mul hz hbi (norm_nonneg _) zero_le_one)
      _ = 2 * K := by ring
    have hP : ‖∏ j ∈ s, a j‖ ≤ (2 * K) ^ s.card := by
      calc ‖∏ j ∈ s, a j‖ = ∏ j ∈ s, ‖a j‖ := norm_prod _ _
      _ ≤ ∏ _j ∈ s, (2 * K) := Finset.prod_le_prod (fun j _ => norm_nonneg _)
            (fun j hj => (ha_s j hj).trans (by linarith))
      _ = (2 * K) ^ s.card := by simp
    have hsplit : (a i + z * b i) * (∏ j ∈ s, (a j + z * b j)) - a i * (∏ j ∈ s, a j) =
        (a i + z * b i) * ((∏ j ∈ s, (a j + z * b j)) - ∏ j ∈ s, a j) +
        (z * b i) * (∏ j ∈ s, a j) := by ring
    rw [hsplit]
    calc
      ‖(a i + z * b i) * ((∏ j ∈ s, (a j + z * b j)) - ∏ j ∈ s, a j) +
          (z * b i) * (∏ j ∈ s, a j)‖
          ≤ ‖a i + z * b i‖ * ‖(∏ j ∈ s, (a j + z * b j)) - ∏ j ∈ s, a j‖ +
            ‖z‖ * ‖b i‖ * ‖∏ j ∈ s, a j‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_mul]
      _ ≤ (2 * K) * ((s.card : ℝ) * (2 * K) ^ s.card * ‖z‖) +
            ‖z‖ * (2 * K) * (2 * K) ^ s.card := by
            refine add_le_add
              (mul_le_mul h1 (ih ha_s hb_s) (norm_nonneg _) (by linarith))
              (mul_le_mul (mul_le_mul_of_nonneg_left (hbi.trans (by linarith)) (norm_nonneg z))
                hP (norm_nonneg _) (by positivity))
      _ = ((s.card + 1 : ℕ) : ℝ) * (2 * K) ^ (s.card + 1) * ‖z‖ := by
            push_cast; rw [pow_succ]; ring

/-- Perturbation bound for matrix determinants `‖det(X + z • Y) - det(X)‖ ≤ m! * m * (2K)^m * ‖z‖`. -/
lemma norm_det_add_smul_sub_le {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) {K : ℝ} (hK : 1 ≤ K)
    (hX : ∀ i j, ‖X i j‖ ≤ K) (hY : ∀ i j, ‖Y i j‖ ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(X + z • Y).det - X.det‖ ≤ (m.factorial : ℝ) * (m : ℝ) * (2 * K) ^ m * ‖z‖ := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  calc
    ‖∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin m, (X + z • Y) (σ i) i -
         (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin m, X (σ i) i)‖
        ≤ ∑ σ : Equiv.Perm (Fin m),
            ‖(Equiv.Perm.sign σ : ℤ) •
              ((∏ i : Fin m, (X (σ i) i + z * Y (σ i) i)) - ∏ i : Fin m, X (σ i) i)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← smul_sub, le_rfl]
    _ = ∑ σ : Equiv.Perm (Fin m),
            ‖(∏ i : Fin m, (X (σ i) i + z * Y (σ i) i)) - ∏ i : Fin m, X (σ i) i‖ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [zsmul_eq_mul, norm_mul]
          have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, one_mul]
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), (m : ℝ) * (2 * K) ^ m * ‖z‖ := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have h := norm_prod_add_smul_sub_le (Finset.univ : Finset (Fin m))
            (fun i => X (σ i) i) (fun i => Y (σ i) i) hK (fun i _ => hX (σ i) i)
            (fun i _ => hY (σ i) i) hz
          simpa [Fintype.card_fin] using h
    _ = (m.factorial : ℝ) * (m : ℝ) * (2 * K) ^ m * ‖z‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Uniform integrability and `L¹` bound of `s ↦ log ‖det(1 - s A + t B)‖` on `(a, b)`. -/
lemma integral_log_det_linear_int_L1 {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (hA_det : A.det ≠ 0)
    (a b : ℝ) (hab : a ≤ b) :
    (∀ t : ℝ, IntegrableOn (fun s : ℝ => Real.log ‖(1 - (s : ℂ) • A + (t : ℂ) • B).det‖) (Set.Ioo a b)) ∧
    (∃ C : ℝ, ∀ t : ℝ, |t| ≤ 1 →
      (∫ s in Set.Ioo a b, |Real.log ‖(1 - (s : ℂ) • A + (t : ℂ) • B).det‖|) ≤ C) := by
  let f : ℝ → ℝ → ℝ := fun t s => Real.log ‖(1 - (s : ℂ) • A + (t : ℂ) • B).det‖
  let M : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t => A⁻¹ + (t : ℂ) • (A⁻¹ * B)
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_det
  have hA_mul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_unit
  have hfactor : ∀ t s : ℝ,
      ‖(1 - (s : ℂ) • A + (t : ℂ) • B).det‖ = ‖A.det‖ * ‖((s : ℂ) • 1 - M t).det‖ := by
    intro t s
    have hmat : 1 - (s : ℂ) • A + (t : ℂ) • B = -(A * ((s : ℂ) • 1 - M t)) := by
      dsimp only [M]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_add, hA_mul_inv,
        Matrix.mul_smul, ← Matrix.mul_assoc, hA_mul_inv, Matrix.one_mul]
      abel
    rw [hmat, Matrix.det_neg, Matrix.det_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
  let R₀ : ℝ := (∑ i : Fin m, ∑ j : Fin m, ‖A⁻¹ i j‖) +
      (∑ i : Fin m, ∑ j : Fin m, ‖(A⁻¹ * B) i j‖) + 1
  have hR₀_pos : 1 ≤ R₀ := by
    dsimp only [R₀]
    have h1 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖A⁻¹ i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    have h2 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖(A⁻¹ * B) i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  have hroot_bdd : ∀ t : ℝ, |t| ≤ 1 → ∀ z ∈ (M t).charpoly.roots, ‖z‖ ≤ R₀ := by
    intro t ht z hz
    refine (root_norm_le_sum_entries (M t) hz).trans ?_
    have hle : ∑ i : Fin m, ∑ j : Fin m, ‖(M t) i j‖ ≤
        (∑ i : Fin m, ∑ j : Fin m, ‖A⁻¹ i j‖) +
        (∑ i : Fin m, ∑ j : Fin m, ‖(A⁻¹ * B) i j‖) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc ‖A⁻¹ i j + (t : ℂ) * (A⁻¹ * B) i j‖ ≤ ‖A⁻¹ i j‖ + ‖(t : ℂ) * (A⁻¹ * B) i j‖ := norm_add_le _ _
      _ = ‖A⁻¹ i j‖ + |t| * ‖(A⁻¹ * B) i j‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖A⁻¹ i j‖ + 1 * ‖(A⁻¹ * B) i j‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
      _ = ‖A⁻¹ i j‖ + ‖(A⁻¹ * B) i j‖ := by ring
    dsimp only [R₀]; linarith
  have hdecomp : ∀ t : ℝ,
      f t =ᵐ[volume.restrict (Set.Ioo a b)]
        fun s : ℝ => Real.log ‖A.det‖ +
          ((M t).charpoly.roots.map fun z : ℂ => Real.log ‖(s : ℂ) - z‖).sum := by
    intro t
    let bad : Set ℝ := (fun z : ℂ => z.re) '' ((M t).charpoly.roots.toFinset : Set ℂ)
    have hbad : (volume.restrict (Set.Ioo a b)) bad = 0 := by
      have hfin : bad.Finite := (Finset.finite_toSet _).image _
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hfin.measure_zero])) bot_le
    filter_upwards [compl_mem_ae_iff.mpr hbad] with s hs
    have hne : ∀ z ∈ (M t).charpoly.roots, (s : ℂ) - z ≠ 0 := by
      intro z hz h0
      apply hs
      refine ⟨z, Multiset.mem_toFinset.mpr hz, ?_⟩
      have := congrArg Complex.re h0; simp at this; linarith
    have hprod_log : ∀ r : Multiset ℂ, (∀ z ∈ r, (s : ℂ) - z ≠ 0) →
        Real.log ‖(r.map fun z : ℂ => (s : ℂ) - z).prod‖ =
          (r.map fun z : ℂ => Real.log ‖(s : ℂ) - z‖).sum := by
      intro r
      refine Multiset.induction_on r (by simp) fun z r ih hr => ?_
      have hz := hr z (Multiset.mem_cons_self z r)
      have hr' : ∀ w ∈ r, (s : ℂ) - w ≠ 0 := fun w hw => hr w (Multiset.mem_cons_of_mem hw)
      have hpne : (r.map fun w : ℂ => (s : ℂ) - w).prod ≠ 0 := by
        intro h0
        rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨w, hw, hweq⟩
        exact hr' w hw hweq
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul]
      rw [Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hpne), ih hr']
    have hdet_ne : ‖((s : ℂ) • 1 - M t).det‖ ≠ 0 := by
      rw [det_sub_eq_prod_roots, norm_ne_zero_iff]
      intro h0
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨z, hz, hzeq⟩
      exact hne z hz hzeq
    dsimp only [f]
    rw [hfactor t s, Real.log_mul (norm_ne_zero_iff.mpr hA_det) hdet_ne,
      det_sub_eq_prod_roots, hprod_log (M t).charpoly.roots hne]
  let L : ℝ := max (|a|) (|b|) + R₀ + 1
  have hL : 1 ≤ L := by dsimp only [L]; linarith [le_max_left |a| |b|, abs_nonneg a]
  have hterm_int : ∀ z : ℂ, IntegrableOn (fun s : ℝ => Real.log ‖(s : ℂ) - z‖) (Set.Ioo a b) := by
    intro z
    let Kz : ℝ := max (|a|) (|b|) + ‖z‖ + 1
    have hKz : 1 ≤ Kz := by dsimp only [Kz]; linarith [le_max_left |a| |b|, abs_nonneg a, norm_nonneg z]
    have hmeas : Measurable (fun s : ℝ => Real.log ‖(s : ℂ) - z‖) := by fun_prop
    have hc : IntegrableOn (fun _ : ℝ => Real.log Kz) (Set.Ioo a b) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hφz : IntegrableOn (fun s : ℝ => max 0 (-Real.log |s - z.re|)) (Set.Ioo a b) := by
      simpa using (integrable_max_zero_neg_log_abs_sub z.re le_rfl).1.integrableOn (s := Set.Ioo a b)
    refine (hc.add hφz).mono' hmeas.aestronglyMeasurable ?_
    have hnull : (volume.restrict (Set.Ioo a b)) ({z.re} : Set ℝ) = 0 := by simp
    filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hnull] with s hs hne
    rw [Real.norm_eq_abs, abs_le]
    have hne' : s - z.re ≠ 0 := sub_ne_zero.mpr (by simpa using hne)
    have hge : |s - z.re| ≤ ‖(s : ℂ) - z‖ := by simpa using Complex.abs_re_le_norm ((s : ℂ) - z)
    have hpos : 0 < ‖(s : ℂ) - z‖ := lt_of_lt_of_le (abs_pos.mpr hne') hge
    have hs_abs : |s| ≤ max |a| |b| := by
      rw [abs_le]; constructor <;>
        linarith [hs.1, hs.2, neg_abs_le a, le_abs_self b, le_max_left |a| |b|, le_max_right |a| |b|]
    have hle : ‖(s : ℂ) - z‖ ≤ Kz := by
      calc ‖(s : ℂ) - z‖ ≤ ‖(s : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ = |s| + ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ Kz := by dsimp only [Kz]; linarith
    have hlog_ge : Real.log |s - z.re| ≤ Real.log ‖(s : ℂ) - z‖ :=
      Real.log_le_log (abs_pos.mpr hne') hge
    have hlog_le : Real.log ‖(s : ℂ) - z‖ ≤ Real.log Kz := Real.log_le_log hpos hle
    have hlogKz : 0 ≤ Real.log Kz := Real.log_nonneg hKz
    simp only [Pi.add_apply]
    constructor <;> linarith [le_max_left 0 (-Real.log |s - z.re|), le_max_right 0 (-Real.log |s - z.re|)]
  have hf_int : ∀ t : ℝ, IntegrableOn (f t) (Set.Ioo a b) := by
    intro t
    have hsum_int : ∀ r : Multiset ℂ,
        IntegrableOn (fun s : ℝ => (r.map fun z : ℂ => Real.log ‖(s : ℂ) - z‖).sum) (Set.Ioo a b) := by
      intro r
      refine Multiset.induction_on r (by simp) fun z r ih => ?_
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (hterm_int z).add ih
    have hc : IntegrableOn (fun _ : ℝ => Real.log ‖A.det‖) (Set.Ioo a b) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    exact (hc.add (hsum_int (M t).charpoly.roots)).congr (hdecomp t).symm
  have hf_L1 : ∃ C : ℝ, ∀ t : ℝ, |t| ≤ 1 → (∫ s in Set.Ioo a b, |f t s|) ≤ C := by
    refine ⟨(b - a) * |Real.log ‖A.det‖| + (m : ℝ) * ((b - a) * Real.log L + 2), fun t ht => ?_⟩
    have hterm_L1 : ∀ z : ℂ, ‖z‖ ≤ R₀ →
        (∫ s in Set.Ioo a b, |Real.log ‖(s : ℂ) - z‖|) ≤ (b - a) * Real.log L + 2 := by
      intro z hz
      have hφ := integrable_max_zero_neg_log_abs_sub z.re le_rfl
      have hcL : IntegrableOn (fun _ : ℝ => Real.log L) (Set.Ioo a b) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hφz : IntegrableOn (fun s : ℝ => max 0 (-Real.log |s - z.re|)) (Set.Ioo a b) := by
        simpa using hφ.1.integrableOn (s := Set.Ioo a b)
      have hae : (fun s : ℝ => |Real.log ‖(s : ℂ) - z‖|) ≤ᵐ[volume.restrict (Set.Ioo a b)]
          fun s : ℝ => Real.log L + max 0 (-Real.log |s - z.re|) := by
        have hnull : (volume.restrict (Set.Ioo a b)) ({z.re} : Set ℝ) = 0 := by simp
        filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hnull] with s hs hne
        have hne' : s - z.re ≠ 0 := sub_ne_zero.mpr (by simpa using hne)
        have hge : |s - z.re| ≤ ‖(s : ℂ) - z‖ := by simpa using Complex.abs_re_le_norm ((s : ℂ) - z)
        have hpos : 0 < ‖(s : ℂ) - z‖ := lt_of_lt_of_le (abs_pos.mpr hne') hge
        have hs_abs : |s| ≤ max |a| |b| := by
          rw [abs_le]; constructor <;>
            linarith [hs.1, hs.2, neg_abs_le a, le_abs_self b, le_max_left |a| |b|, le_max_right |a| |b|]
        have hle : ‖(s : ℂ) - z‖ ≤ L := by
          calc ‖(s : ℂ) - z‖ ≤ ‖(s : ℂ)‖ + ‖z‖ := norm_sub_le _ _
          _ = |s| + ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ L := by dsimp only [L]; linarith
        have hlog_ge : Real.log |s - z.re| ≤ Real.log ‖(s : ℂ) - z‖ :=
          Real.log_le_log (abs_pos.mpr hne') hge
        have hlog_le : Real.log ‖(s : ℂ) - z‖ ≤ Real.log L := Real.log_le_log hpos hle
        have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
        rw [abs_le]
        constructor <;> linarith [le_max_left 0 (-Real.log |s - z.re|), le_max_right 0 (-Real.log |s - z.re|)]
      calc
        ∫ s in Set.Ioo a b, |Real.log ‖(s : ℂ) - z‖|
            ≤ ∫ s in Set.Ioo a b, (Real.log L + max 0 (-Real.log |s - z.re|)) :=
              integral_mono_ae (hterm_int z).abs (hcL.add hφz) hae
        _ = (b - a) * Real.log L + ∫ s in Set.Ioo a b, max 0 (-Real.log |s - z.re|) := by
              rw [integral_add hcL hφz, setIntegral_const, smul_eq_mul, Measure.real,
                Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
        _ ≤ (b - a) * Real.log L + 2 := by
              have hle2 : ∫ s in Set.Ioo a b, max 0 (-Real.log |s - z.re|) ≤
                  ∫ s : ℝ, max 0 (-Real.log |s - z.re|) :=
                setIntegral_le_integral (by simpa using hφ.1) (ae_of_all _ fun _ => le_max_left 0 _)
              have heq2 : ∫ s : ℝ, max 0 (-Real.log |s - z.re|) = 2 := by simpa using hφ.2
              linarith
    have hsum_L1 : ∀ r : Multiset ℂ, (∀ z ∈ r, ‖z‖ ≤ R₀) →
        (∫ s in Set.Ioo a b, |(r.map fun z : ℂ => Real.log ‖(s : ℂ) - z‖).sum|) ≤
          (r.card : ℝ) * ((b - a) * Real.log L + 2) := by
      intro r
      refine Multiset.induction_on r (by simp) fun z r ih hr => ?_
      have hri : IntegrableOn (fun s : ℝ => (r.map fun w : ℂ => Real.log ‖(s : ℂ) - w‖).sum) (Set.Ioo a b) := by
        clear ih hr
        refine Multiset.induction_on r (by simp) fun w r ih' => ?_
        simp only [Multiset.map_cons, Multiset.sum_cons]; exact (hterm_int w).add ih'
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      calc
        ∫ s in Set.Ioo a b, |Real.log ‖(s : ℂ) - z‖ + (r.map fun w : ℂ => Real.log ‖(s : ℂ) - w‖).sum|
            ≤ ∫ s in Set.Ioo a b, (|Real.log ‖(s : ℂ) - z‖| + |(r.map fun w : ℂ => Real.log ‖(s : ℂ) - w‖).sum|) :=
              integral_mono ((hterm_int z).add hri).abs ((hterm_int z).abs.add hri.abs)
                fun s => abs_add_le _ _
        _ = (∫ s in Set.Ioo a b, |Real.log ‖(s : ℂ) - z‖|) +
            (∫ s in Set.Ioo a b, |(r.map fun w : ℂ => Real.log ‖(s : ℂ) - w‖).sum|) :=
              integral_add (hterm_int z).abs hri.abs
        _ ≤ ((b - a) * Real.log L + 2) + (r.card : ℝ) * ((b - a) * Real.log L + 2) :=
              add_le_add (hterm_L1 z (hr z (Multiset.mem_cons_self z r)))
                (ih fun w hw => hr w (Multiset.mem_cons_of_mem hw))
        _ = ((r.card + 1 : ℕ) : ℝ) * ((b - a) * Real.log L + 2) := by push_cast; ring
    have hcard : (M t).charpoly.roots.card = m := by
      rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hri : IntegrableOn (fun s : ℝ => ((M t).charpoly.roots.map fun z : ℂ => Real.log ‖(s : ℂ) - z‖).sum)
        (Set.Ioo a b) := by
      have : ∀ r : Multiset ℂ, IntegrableOn (fun s : ℝ => (r.map fun w : ℂ => Real.log ‖(s : ℂ) - w‖).sum) (Set.Ioo a b) := by
        intro r; refine Multiset.induction_on r (by simp) fun w r ih' => ?_
        simp only [Multiset.map_cons, Multiset.sum_cons]; exact (hterm_int w).add ih'
      exact this _
    have hcA : IntegrableOn (fun _ : ℝ => Real.log ‖A.det‖) (Set.Ioo a b) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hcA_abs : IntegrableOn (fun _ : ℝ => |Real.log ‖A.det‖|) (Set.Ioo a b) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    calc
      ∫ s in Set.Ioo a b, |f t s|
          = ∫ s in Set.Ioo a b, |Real.log ‖A.det‖ +
              ((M t).charpoly.roots.map fun z : ℂ => Real.log ‖(s : ℂ) - z‖).sum| :=
            integral_congr_ae ((hdecomp t).mono fun s hs => by dsimp only; rw [hs])
      _ ≤ ∫ s in Set.Ioo a b, (|Real.log ‖A.det‖| +
              |((M t).charpoly.roots.map fun z : ℂ => Real.log ‖(s : ℂ) - z‖).sum|) :=
            integral_mono (hcA.add hri).abs (hcA_abs.add hri.abs) fun s => abs_add_le _ _
      _ = (b - a) * |Real.log ‖A.det‖| +
          ∫ s in Set.Ioo a b, |((M t).charpoly.roots.map fun z : ℂ => Real.log ‖(s : ℂ) - z‖).sum| := by
            rw [integral_add hcA_abs hri.abs, setIntegral_const, smul_eq_mul, Measure.real,
              Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      _ ≤ (b - a) * |Real.log ‖A.det‖| + (m : ℝ) * ((b - a) * Real.log L + 2) := by
            have := hsum_L1 (M t).charpoly.roots (hroot_bdd t ht)
            rw [hcard] at this
            linarith
  exact ⟨hf_int, hf_L1⟩

/-- Continuity at `t = 0` of `∫_a^b log ‖det(1 - s A + t B)‖ ds`. -/
lemma integral_log_det_linear_tendsto_zero {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (hA_det : A.det ≠ 0)
    (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun t : ℝ => ∫ s in Set.Ioo a b, Real.log ‖(1 - (s : ℂ) • A + (t : ℂ) • B).det‖)
      (𝓝 0) (𝓝 (∫ s in Set.Ioo a b, Real.log ‖(1 - (s : ℂ) • A).det‖)) := by
  let f : ℝ → ℝ → ℝ := fun t s => Real.log ‖(1 - (s : ℂ) • A + (t : ℂ) • B).det‖
  let M : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t => A⁻¹ + (t : ℂ) • (A⁻¹ * B)
  have hf_int : ∀ t : ℝ, IntegrableOn (f t) (Set.Ioo a b) :=
    (integral_log_det_linear_int_L1 A B hA_det a b hab).1
  have hA_mul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA_det)
  have hfactor : ∀ t s : ℝ,
      ‖(1 - (s : ℂ) • A + (t : ℂ) • B).det‖ = ‖A.det‖ * ‖((s : ℂ) • 1 - M t).det‖ := by
    intro t s
    have hmat : 1 - (s : ℂ) • A + (t : ℂ) • B = -(A * ((s : ℂ) • 1 - M t)) := by
      dsimp only [M]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_add, hA_mul_inv,
        Matrix.mul_smul, ← Matrix.mul_assoc, hA_mul_inv, Matrix.one_mul]
      abel
    rw [hmat, Matrix.det_neg, Matrix.det_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
  let R₀ : ℝ := (∑ i : Fin m, ∑ j : Fin m, ‖A⁻¹ i j‖) +
      (∑ i : Fin m, ∑ j : Fin m, ‖(A⁻¹ * B) i j‖) + 1
  have hR₀_pos : 1 ≤ R₀ := by
    dsimp only [R₀]
    have h1 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖A⁻¹ i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    have h2 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖(A⁻¹ * B) i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  have hroot_bdd : ∀ t : ℝ, |t| ≤ 1 → ∀ z ∈ (M t).charpoly.roots, ‖z‖ ≤ R₀ := by
    intro t ht z hz
    refine (root_norm_le_sum_entries (M t) hz).trans ?_
    have hle : ∑ i : Fin m, ∑ j : Fin m, ‖(M t) i j‖ ≤
        (∑ i : Fin m, ∑ j : Fin m, ‖A⁻¹ i j‖) +
        (∑ i : Fin m, ∑ j : Fin m, ‖(A⁻¹ * B) i j‖) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc ‖A⁻¹ i j + (t : ℂ) * (A⁻¹ * B) i j‖ ≤ ‖A⁻¹ i j‖ + ‖(t : ℂ) * (A⁻¹ * B) i j‖ := norm_add_le _ _
      _ = ‖A⁻¹ i j‖ + |t| * ‖(A⁻¹ * B) i j‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖A⁻¹ i j‖ + 1 * ‖(A⁻¹ * B) i j‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
      _ = ‖A⁻¹ i j‖ + ‖(A⁻¹ * B) i j‖ := by ring
    dsimp only [R₀]; linarith
  have hdecomp : ∀ t : ℝ,
      f t =ᵐ[volume.restrict (Set.Ioo a b)]
        fun s : ℝ => Real.log ‖A.det‖ +
          ((M t).charpoly.roots.map fun z : ℂ => Real.log ‖(s : ℂ) - z‖).sum := by
    intro t
    let bad : Set ℝ := (fun z : ℂ => z.re) '' ((M t).charpoly.roots.toFinset : Set ℂ)
    have hbad : (volume.restrict (Set.Ioo a b)) bad = 0 := by
      have hfin : bad.Finite := (Finset.finite_toSet _).image _
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hfin.measure_zero])) bot_le
    filter_upwards [compl_mem_ae_iff.mpr hbad] with s hs
    have hne : ∀ z ∈ (M t).charpoly.roots, (s : ℂ) - z ≠ 0 := by
      intro z hz h0; apply hs; refine ⟨z, Multiset.mem_toFinset.mpr hz, ?_⟩
      have := congrArg Complex.re h0; simp at this; linarith
    have hprod_log : ∀ r : Multiset ℂ, (∀ z ∈ r, (s : ℂ) - z ≠ 0) →
        Real.log ‖(r.map fun z : ℂ => (s : ℂ) - z).prod‖ =
          (r.map fun z : ℂ => Real.log ‖(s : ℂ) - z‖).sum := by
      intro r; refine Multiset.induction_on r (by simp) fun z r ih hr => ?_
      have hz := hr z (Multiset.mem_cons_self z r)
      have hr' : ∀ w ∈ r, (s : ℂ) - w ≠ 0 := fun w hw => hr w (Multiset.mem_cons_of_mem hw)
      have hpne : (r.map fun w : ℂ => (s : ℂ) - w).prod ≠ 0 := fun h0 => by
        rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨w, hw, hweq⟩
        exact hr' w hw hweq
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul]
      rw [Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hpne), ih hr']
    have hdet_ne : ‖((s : ℂ) • 1 - M t).det‖ ≠ 0 := by
      rw [det_sub_eq_prod_roots, norm_ne_zero_iff]; intro h0
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨z, hz, hzeq⟩
      exact hne z hz hzeq
    dsimp only [f]
    rw [hfactor t s, Real.log_mul (norm_ne_zero_iff.mpr hA_det) hdet_ne,
      det_sub_eq_prod_roots, hprod_log (M t).charpoly.roots hne]
  let L : ℝ := max (|a|) (|b|) + R₀ + 1
  have hL : 1 ≤ L := by dsimp only [L]; linarith [le_max_left |a| |b|, abs_nonneg a]
  have hf0 : ∀ s : ℝ, f 0 s = Real.log ‖(1 - (s : ℂ) • A).det‖ := fun s => by simp [f]
  change Tendsto (fun t : ℝ => ∫ s in Set.Ioo a b, f t s) (𝓝 0) (𝓝 (∫ s in Set.Ioo a b, Real.log ‖(1 - (s : ℂ) • A).det‖))
  simp_rw [← hf0]
  by_cases hm0 : m = 0
  · subst hm0
    have hconst : ∀ t : ℝ, (∫ s in Set.Ioo a b, f t s) = 0 := fun t => by
      simp [f, Matrix.det_isEmpty]
    simp_rw [hconst]; exact tendsto_const_nhds
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  let Ctop : ℝ := |Real.log ‖A.det‖| + (m : ℝ) * Real.log L + 1
  have hCtop_pos : 0 ≤ Ctop := by
    dsimp only [Ctop]; have := Real.log_nonneg hL; positivity
  have hf_upper : ∀ t : ℝ, |t| ≤ 1 → ∀ s ∈ Set.Ioo a b, f t s ≤ Ctop := by
    intro t ht s hs
    dsimp only [f]
    rw [hfactor t s]
    by_cases h0 : ‖((s : ℂ) • 1 - M t).det‖ = 0
    · rw [h0, mul_zero, Real.log_zero]; exact hCtop_pos
    · rw [Real.log_mul (norm_ne_zero_iff.mpr hA_det) h0, det_sub_eq_prod_roots]
      have hs_abs : |s| ≤ max |a| |b| := by
        rw [abs_le]; constructor <;>
          linarith [hs.1, hs.2, neg_abs_le a, le_abs_self b, le_max_left |a| |b|, le_max_right |a| |b|]
      have hprod_le : ‖((M t).charpoly.roots.map fun z : ℂ => (s : ℂ) - z).prod‖ ≤ L ^ m := by
        have hcard : (M t).charpoly.roots.card = m := by
          rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        have haux : ∀ r : Multiset ℂ, (∀ z ∈ r, ‖z‖ ≤ R₀) →
            ‖(r.map fun z : ℂ => (s : ℂ) - z).prod‖ ≤ L ^ r.card := by
          intro r
          refine Multiset.induction_on r (by simp) fun z r ih hr => ?_
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
          have hz : ‖(s : ℂ) - z‖ ≤ L := by
            calc ‖(s : ℂ) - z‖ ≤ ‖(s : ℂ)‖ + ‖z‖ := norm_sub_le _ _
            _ = |s| + ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
            _ ≤ L := by dsimp only [L]; linarith [hr z (Multiset.mem_cons_self z r)]
          exact mul_le_mul hz (ih fun w hw => hr w (Multiset.mem_cons_of_mem hw))
            (norm_nonneg _) (by linarith)
        have h := haux (M t).charpoly.roots (hroot_bdd t ht)
        rwa [hcard] at h
      have hlog_le : Real.log ‖((M t).charpoly.roots.map fun z : ℂ => (s : ℂ) - z).prod‖ ≤
          (m : ℝ) * Real.log L := by
        have hpos : 0 < ‖((M t).charpoly.roots.map fun z : ℂ => (s : ℂ) - z).prod‖ := by
          rw [← det_sub_eq_prod_roots]; exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        calc
          Real.log ‖((M t).charpoly.roots.map fun z : ℂ => (s : ℂ) - z).prod‖
              ≤ Real.log (L ^ m) := Real.log_le_log hpos hprod_le
          _ = (m : ℝ) * Real.log L := Real.log_pow L m
      dsimp only [Ctop]; linarith [le_abs_self (Real.log ‖A.det‖)]
  have htrunc_err : ∀ K : ℝ, |Real.log ‖A.det‖| ≤ K → ∀ t : ℝ, |t| ≤ 1 →
      |(∫ s in Set.Ioo a b, max (-K) (f t s)) - (∫ s in Set.Ioo a b, f t s)| ≤
        2 * (m : ℝ) * Real.exp (-((K - |Real.log ‖A.det‖|) / (m : ℝ))) := by
    intro K hK t ht
    have hK' : 0 ≤ (K - |Real.log ‖A.det‖|) / (m : ℝ) := div_nonneg (by linarith) hm_pos.le
    have hcK : IntegrableOn (fun _ : ℝ => -K) (Set.Ioo a b) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hmax_int : IntegrableOn (fun s : ℝ => max (-K) (f t s)) (Set.Ioo a b) :=
      hcK.sup (hf_int t)
    rw [← integral_sub hmax_int (hf_int t)]
    have hnn : ∀ s : ℝ, 0 ≤ max (-K) (f t s) - f t s := fun s => sub_nonneg.mpr (le_max_right _ _)
    rw [abs_of_nonneg (integral_nonneg hnn)]
    have hcard : (M t).charpoly.roots.card = m := by
      rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    let gdom : ℝ → ℝ := fun s =>
      ((M t).charpoly.roots.map fun z : ℂ =>
        max 0 (-Real.log |s - z.re| - (K - |Real.log ‖A.det‖|) / (m : ℝ))).sum
    have hgdom_int : IntegrableOn gdom (Set.Ioo a b) := by
      have : ∀ r : Multiset ℂ, IntegrableOn (fun s : ℝ =>
          (r.map fun z : ℂ => max 0 (-Real.log |s - z.re| - (K - |Real.log ‖A.det‖|) / (m : ℝ))).sum)
          (Set.Ioo a b) := by
        intro r; refine Multiset.induction_on r (by simp) fun z r ih => ?_
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact (integrable_max_zero_neg_log_abs_sub z.re hK').1.integrableOn.add ih
      exact this _
    have hae_dom : (fun s : ℝ => max (-K) (f t s) - f t s) ≤ᵐ[volume.restrict (Set.Ioo a b)] gdom := by
      have hnull : (volume.restrict (Set.Ioo a b))
          ((fun z : ℂ => z.re) '' ((M t).charpoly.roots.toFinset : Set ℂ)) = 0 := by
        have hfin : ((fun z : ℂ => z.re) '' ((M t).charpoly.roots.toFinset : Set ℂ)).Finite :=
          (Finset.finite_toSet _).image _
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hfin.measure_zero])) bot_le
      filter_upwards [hdecomp t, compl_mem_ae_iff.mpr hnull] with s hs hne
      have h1 : max (-K) (f t s) - f t s = max 0 (-f t s - K) := by
        by_cases h : -K ≤ f t s
        · rw [max_eq_right h, sub_self, max_eq_left (by linarith)]
        · push Not at h; rw [max_eq_left h.le, max_eq_right (by linarith)]; ring
      rw [h1, hs]
      have hsum_le : -((M t).charpoly.roots.map fun z : ℂ => Real.log ‖(s : ℂ) - z‖).sum ≤
          ((M t).charpoly.roots.map fun z : ℂ => -Real.log |s - z.re|).sum := by
        rw [← Multiset.sum_map_neg]
        have haux : ∀ r : Multiset ℂ, (∀ z ∈ r, s ≠ z.re) →
            (r.map fun z : ℂ => -Real.log ‖(s : ℂ) - z‖).sum ≤
              (r.map fun z : ℂ => -Real.log |s - z.re|).sum := by
          intro r
          refine Multiset.induction_on r (by simp) fun z r ih hr => ?_
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have hne' : s ≠ z.re := hr z (Multiset.mem_cons_self z r)
          have hge : |s - z.re| ≤ ‖(s : ℂ) - z‖ := by simpa using Complex.abs_re_le_norm ((s : ℂ) - z)
          have hlog : Real.log |s - z.re| ≤ Real.log ‖(s : ℂ) - z‖ :=
            Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hne')) hge
          exact add_le_add (by linarith) (ih fun w hw => hr w (Multiset.mem_cons_of_mem hw))
        refine haux _ fun z hz heq => hne ⟨z, Multiset.mem_toFinset.mpr hz, heq.symm⟩
      have hneg_le : -(Real.log ‖A.det‖ +
            ((M t).charpoly.roots.map fun z : ℂ => Real.log ‖(s : ℂ) - z‖).sum) - K ≤
          ((M t).charpoly.roots.map fun z : ℂ => -Real.log |s - z.re|).sum -
            (K - |Real.log ‖A.det‖|) := by
        linarith [neg_abs_le (Real.log ‖A.det‖)]
      have hstep1 : max 0 (-(Real.log ‖A.det‖ +
            ((M t).charpoly.roots.map fun z : ℂ => Real.log ‖(s : ℂ) - z‖).sum) - K) ≤
          max 0 (((M t).charpoly.roots.map fun z : ℂ => -Real.log |s - z.re|).sum -
            (K - |Real.log ‖A.det‖|)) := max_le_max_left 0 hneg_le
      refine hstep1.trans ?_
      have hsub := max_zero_sum_sub_le
        ((M t).charpoly.roots.map fun z : ℂ => -Real.log |s - z.re|)
        (K - |Real.log ‖A.det‖|) (by rw [Multiset.card_map, hcard]; exact hm0)
      rw [Multiset.card_map, hcard, Multiset.map_map] at hsub
      exact hsub
    have hgdom_le : ∫ s in Set.Ioo a b, gdom s ≤
        2 * (m : ℝ) * Real.exp (-((K - |Real.log ‖A.det‖|) / (m : ℝ))) := by
      have haux : ∀ r : Multiset ℂ,
          (∫ s in Set.Ioo a b, (r.map fun z : ℂ =>
            max 0 (-Real.log |s - z.re| - (K - |Real.log ‖A.det‖|) / (m : ℝ))).sum) ≤
          (r.card : ℝ) * (2 * Real.exp (-((K - |Real.log ‖A.det‖|) / (m : ℝ)))) := by
        intro r
        refine Multiset.induction_on r (by simp) fun z r ih => ?_
        have hri : IntegrableOn (fun s : ℝ => (r.map fun w : ℂ =>
            max 0 (-Real.log |s - w.re| - (K - |Real.log ‖A.det‖|) / (m : ℝ))).sum) (Set.Ioo a b) := by
          clear ih; refine Multiset.induction_on r (by simp) fun w r ih' => ?_
          simp only [Multiset.map_cons, Multiset.sum_cons]
          exact (integrable_max_zero_neg_log_abs_sub w.re hK').1.integrableOn.add ih'
        have hzi := integrable_max_zero_neg_log_abs_sub z.re hK'
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        rw [integral_add hzi.1.integrableOn hri]
        have hle1 : ∫ s in Set.Ioo a b, max 0 (-Real.log |s - z.re| - (K - |Real.log ‖A.det‖|) / (m : ℝ)) ≤
            2 * Real.exp (-((K - |Real.log ‖A.det‖|) / (m : ℝ))) := by
          rw [← hzi.2]
          exact setIntegral_le_integral hzi.1 (ae_of_all _ fun _ => le_max_left 0 _)
        push_cast; linarith
      have := haux (M t).charpoly.roots
      rw [hcard] at this
      dsimp only [gdom]; linarith
    exact (integral_mono_ae (hmax_int.sub (hf_int t)) hgdom_int hae_dom).trans hgdom_le
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hexp_tend : Tendsto (fun K : ℝ => 2 * (m : ℝ) * Real.exp (-((K - |Real.log ‖A.det‖|) / (m : ℝ))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℝ => -((K - |Real.log ‖A.det‖|) / (m : ℝ))) atTop atBot := by
      refine Filter.tendsto_neg_atTop_atBot.comp ?_
      exact (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hm_pos
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * (m : ℝ))
  have hev_K := hexp_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))
  obtain ⟨K, hK_lt, hK_ge⟩ := (hev_K.and (Filter.eventually_ge_atTop (max |Real.log ‖A.det‖| 1))).exists
  have hK_abs : |Real.log ‖A.det‖| ≤ K := (le_max_left _ _).trans hK_ge
  have hK_pos : 0 ≤ K := by linarith [(le_max_right |Real.log ‖A.det‖| 1).trans hK_ge]
  have hdct : Tendsto (fun t : ℝ => ∫ s in Set.Ioo a b, max (-K) (f t s))
      (𝓝 0) (𝓝 (∫ s in Set.Ioo a b, max (-K) (f 0 s))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K + Ctop) ?_ ?_
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
    · refine Eventually.of_forall fun t => ?_
      have hdet_c : Continuous (fun s : ℝ => (1 - (s : ℂ) • A + (t : ℂ) • B).det) :=
        continuous_id.matrix_det.comp (by fun_prop)
      have hf_m : Measurable (fun s : ℝ => f t s) :=
        Real.measurable_log.comp (continuous_norm.comp hdet_c).measurable
      exact (Measurable.max measurable_const hf_m).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      have ht1 : |t| ≤ 1 := (by simpa [Real.dist_eq] using Metric.mem_ball.mp ht : |t| < 1).le
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_le]
      have hup := hf_upper t ht1 s hs
      constructor
      · linarith [le_max_left (-K) (f t s)]
      · exact (max_le (by linarith) hup).trans (by linarith)
    · have hnull : (volume.restrict (Set.Ioo a b))
          ((fun z : ℂ => z.re) '' ((M 0).charpoly.roots.toFinset : Set ℂ)) = 0 := by
        have hfin : ((fun z : ℂ => z.re) '' ((M 0).charpoly.roots.toFinset : Set ℂ)).Finite :=
          (Finset.finite_toSet _).image _
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hfin.measure_zero])) bot_le
      filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs
      have hdet0 : (1 - (s : ℂ) • A + ((0 : ℝ) : ℂ) • B).det ≠ 0 := by
        intro h0
        have h1 := hfactor 0 s
        rw [h0, norm_zero, det_sub_eq_prod_roots] at h1
        have hp0 : ((M 0).charpoly.roots.map fun z : ℂ => (s : ℂ) - z).prod = 0 := by
          rcases mul_eq_zero.mp h1.symm with hA0 | hp
          · exact absurd (norm_eq_zero.mp hA0) hA_det
          · exact norm_eq_zero.mp hp
        rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hp0) with ⟨z, hz, hzeq⟩
        apply hs
        refine ⟨z, Multiset.mem_toFinset.mpr hz, ?_⟩
        have := congrArg Complex.re hzeq; simp at this; linarith
      have hcont_det : Continuous (fun t : ℝ => (1 - (s : ℂ) • A + (t : ℂ) • B).det) :=
        continuous_id.matrix_det.comp (by fun_prop)
      have hcont_n : Continuous (fun t : ℝ => ‖(1 - (s : ℂ) • A + (t : ℂ) • B).det‖) :=
        continuous_norm.comp hcont_det
      have hcont_f : ContinuousAt (fun t : ℝ => f t s) 0 := by
        unfold f
        have hlog : ContinuousAt Real.log ‖(1 - (s : ℂ) • A + ((0 : ℝ) : ℂ) • B).det‖ :=
          Real.continuousAt_log (norm_ne_zero_iff.mpr hdet0)
        exact ContinuousAt.comp (g := Real.log)
          (f := fun t : ℝ => ‖(1 - (s : ℂ) • A + (t : ℂ) • B).det‖) hlog (hcont_n.continuousAt (x := 0))
      exact (continuous_const.max continuous_id |>.continuousAt.comp hcont_f).tendsto
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one,
    (Metric.tendsto_nhds.mp hdct) (ε / 3) (by linarith)] with t ht1 hdct_t
  have ht_le : |t| ≤ 1 := (by simpa [Real.dist_eq] using Metric.mem_ball.mp ht1 : |t| < 1).le
  have he1 := (htrunc_err K hK_abs t ht_le).trans_lt hK_lt
  have he2 := (htrunc_err K hK_abs 0 (by simp)).trans_lt hK_lt
  rw [Real.dist_eq] at hdct_t ⊢
  set I_t := ∫ s in Set.Ioo a b, f t s
  set I_0 := ∫ s in Set.Ioo a b, f 0 s
  set J_t := ∫ s in Set.Ioo a b, max (-K) (f t s)
  set J_0 := ∫ s in Set.Ioo a b, max (-K) (f 0 s)
  have hsub : I_t - I_0 = -(J_t - I_t) + (J_t - J_0) + (J_0 - I_0) := by ring
  have htri : |I_t - I_0| ≤ |J_t - I_t| + |J_t - J_0| + |J_0 - I_0| := by
    rw [hsub]
    calc
      |-(J_t - I_t) + (J_t - J_0) + (J_0 - I_0)|
          ≤ |-(J_t - I_t) + (J_t - J_0)| + |J_0 - I_0| := abs_add_le _ _
      _ ≤ (|-(J_t - I_t)| + |J_t - J_0|) + |J_0 - I_0| := add_le_add (abs_add_le _ _) le_rfl
      _ = |J_t - I_t| + |J_t - J_0| + |J_0 - I_0| := by rw [abs_neg]
  linarith

private noncomputable def masterLogDet {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (t s : ℝ) : ℝ :=
  Real.log ‖(1 - (s : ℂ) • A + (t : ℂ) • B).det‖

private noncomputable def masterG {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (U w : ℝ) : ℝ :=
  (1 / w) *
    ((∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (w / U) (w + θ)) +
     (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(w / U)) (w + θ)) -
     (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (w / U) (-w + θ)) -
     (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(w / U)) (-w + θ)))

private noncomputable def masterGInf {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (w : ℝ) : ℝ :=
  (2 / w) * (∫ θ in Set.Ioo (0 : ℝ) 1,
    (masterLogDet A B 0 (w + θ) - masterLogDet A B 0 (-w + θ)))

private noncomputable def masterF {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (p : ℝ × ℝ) : ℝ :=
  (masterLogDet A B p.2 (1 + p.2 * p.1) - masterLogDet A B p.2 (p.2 * p.1)) +
  (masterLogDet A B (-p.2) (1 - p.2 * p.1) - masterLogDet A B (-p.2) (-(p.2 * p.1)))

private lemma masterF_eq_ratio {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hpencil : ∀ u : ℝ, ((u : ℂ) • A - B).det ≠ 0) (u : ℝ) :
    ((((u : ℂ) • A - B)⁻¹).IsHermitian) ∧
    ((fun t : ℝ => masterF A B (u, t)) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun t : ℝ =>
        Real.log (‖((t : ℂ) • 1 - (1 - A) * ((u : ℂ) • A - B)⁻¹).det‖ /
          ‖((t : ℂ) • 1 - ((u : ℂ) • A - B)⁻¹).det‖) +
        Real.log (‖((-(t : ℂ)) • 1 - (1 - A) * ((u : ℂ) • A - B)⁻¹).det‖ /
          ‖((-(t : ℂ)) • 1 - ((u : ℂ) • A - B)⁻¹).det‖)) ∧
    (∫ t in Set.Ioi (0 : ℝ), masterF A B (u, t)) =
      π * sumAbsIm ((1 - A) * ((u : ℂ) • A - B)⁻¹) := by
  let P : Matrix (Fin m) (Fin m) ℂ := (u : ℂ) • A - B
  let M : Matrix (Fin m) (Fin m) ℂ := (1 - A) * P⁻¹
  let C₂ : Matrix (Fin m) (Fin m) ℂ := P⁻¹
  have hC₂_herm : C₂.IsHermitian := by
    have hP_herm : P.IsHermitian := by
      dsimp only [P]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, hA.eq, hB.eq]
    have hP_inv : P * P⁻¹ = 1 :=
      Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr (hpencil u))
    have h1 : (P⁻¹)ᴴ * P = 1 := by
      have := congrArg Matrix.conjTranspose hP_inv
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hP_herm.eq] at this
      exact this
    rw [Matrix.IsHermitian]
    dsimp only [C₂]
    calc (P⁻¹)ᴴ = (P⁻¹)ᴴ * 1 := (Matrix.mul_one _).symm
    _ = (P⁻¹)ᴴ * (P * P⁻¹) := by rw [hP_inv]
    _ = ((P⁻¹)ᴴ * P) * P⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = P⁻¹ := by rw [h1, Matrix.one_mul]
  have hF_eq : (fun t : ℝ => masterF A B (u, t)) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun t : ℝ =>
        Real.log (‖((t : ℂ) • 1 - M).det‖ / ‖((t : ℂ) • 1 - C₂).det‖) +
        Real.log (‖((-(t : ℂ)) • 1 - M).det‖ / ‖((-(t : ℂ)) • 1 - C₂).det‖) := by
    have hP_inv : P⁻¹ * P = 1 :=
      Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr (hpencil u))
    have hdetM : ∀ t : ℝ,
        ‖((t : ℂ) • 1 - M).det‖ * ‖P.det‖ =
          ‖(1 - ((1 + t * u : ℝ) : ℂ) • A + (t : ℂ) • B).det‖ := by
      intro t
      rw [← norm_mul, ← Matrix.det_mul]
      have hmat : ((t : ℂ) • 1 - M) * P = -(1 - ((1 + t * u : ℝ) : ℂ) • A + (t : ℂ) • B) := by
        dsimp only [M]
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, hP_inv, Matrix.mul_one]
        dsimp only [P]
        simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, add_smul, one_smul,
          smul_sub, smul_smul]
        abel
      rw [hmat, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hdetC : ∀ t : ℝ,
        ‖((t : ℂ) • 1 - C₂).det‖ * ‖P.det‖ =
          ‖(1 - ((t * u : ℝ) : ℂ) • A + (t : ℂ) • B).det‖ := by
      intro t
      rw [← norm_mul, ← Matrix.det_mul]
      have hmat : ((t : ℂ) • 1 - C₂) * P = -(1 - ((t * u : ℝ) : ℂ) • A + (t : ℂ) • B) := by
        dsimp only [C₂]
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hP_inv]
        dsimp only [P]
        simp only [Complex.ofReal_mul, smul_sub, smul_smul]
        abel
      rw [hmat, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    let bad : Set ℝ :=
      (((fun z : ℂ => z.re) '' (M.charpoly.roots.toFinset : Set ℂ) ∪
        (fun z : ℂ => -z.re) '' (M.charpoly.roots.toFinset : Set ℂ)) ∪
       (fun z : ℂ => z.re) '' (C₂.charpoly.roots.toFinset : Set ℂ)) ∪
      (fun z : ℂ => -z.re) '' (C₂.charpoly.roots.toFinset : Set ℂ)
    have hbad : (volume.restrict (Set.Ioi (0 : ℝ))) bad = 0 := by
      have hfin : bad.Finite :=
        ((((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)).union
          ((Finset.finite_toSet _).image _)).union ((Finset.finite_toSet _).image _)
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hfin.measure_zero])) bot_le
    filter_upwards [compl_mem_ae_iff.mpr hbad] with t ht
    have hPne : ‖P.det‖ ≠ 0 := norm_ne_zero_iff.mpr (hpencil u)
    have hnz : ∀ X : Matrix (Fin m) (Fin m) ℂ,
        (∀ z ∈ X.charpoly.roots, t ≠ z.re ∧ t ≠ -z.re) →
        ‖((t : ℂ) • 1 - X).det‖ ≠ 0 ∧ ‖((-(t : ℂ)) • 1 - X).det‖ ≠ 0 := by
      intro X hX
      rw [det_sub_eq_prod_roots, det_sub_eq_prod_roots]
      constructor <;> rw [norm_ne_zero_iff] <;> intro h0 <;>
        rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨z, hz, hzeq⟩
      · exact (hX z hz).1 (by have := congrArg Complex.re hzeq; simp at this; linarith)
      · exact (hX z hz).2 (by have := congrArg Complex.re hzeq; simp at this; linarith)
    have hMne := hnz M (fun z hz =>
      ⟨fun h => ht (Or.inl (Or.inl (Or.inl ⟨z, Multiset.mem_toFinset.mpr hz, h.symm⟩))),
       fun h => ht (Or.inl (Or.inl (Or.inr ⟨z, Multiset.mem_toFinset.mpr hz, h.symm⟩)))⟩)
    have hCne := hnz C₂ (fun z hz =>
      ⟨fun h => ht (Or.inl (Or.inr ⟨z, Multiset.mem_toFinset.mpr hz, h.symm⟩)),
       fun h => ht (Or.inr ⟨z, Multiset.mem_toFinset.mpr hz, h.symm⟩)⟩)
    have hpair : ∀ s : ℝ, ‖((s : ℂ) • 1 - M).det‖ ≠ 0 → ‖((s : ℂ) • 1 - C₂).det‖ ≠ 0 →
        masterLogDet A B s (1 + s * u) - masterLogDet A B s (s * u) =
          Real.log (‖((s : ℂ) • 1 - M).det‖ / ‖((s : ℂ) • 1 - C₂).det‖) := by
      intro s h1 h2
      dsimp only [masterLogDet]
      rw [← hdetM s, ← hdetC s, Real.log_mul h1 hPne, Real.log_mul h2 hPne, Real.log_div h1 h2]
      ring
    dsimp only [masterF]
    have hp1 := hpair t hMne.1 hCne.1
    have hp2 := hpair (-t) (by simpa using hMne.2) (by simpa using hCne.2)
    have hsub1 : 1 + -t * u = 1 - t * u := by ring
    have hsub2 : -t * u = -(t * u) := by ring
    rw [hsub1, hsub2] at hp2
    simp only [Complex.ofReal_neg] at hp2
    rw [hp1, hp2]
  refine ⟨hC₂_herm, hF_eq, ?_⟩
  rw [integral_congr_ae hF_eq]
  exact (integral_log_det_pair_eq_pi_sumAbsIm M C₂ hC₂_herm).2

private lemma masterF_integrable {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hpencil : ∀ u : ℝ, ((u : ℂ) • A - B).det ≠ 0)
    {U : ℝ} (_hU : 0 < U) :
    Integrable (masterF A B)
      ((volume.restrict (Set.Ioo (-U) U)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  let P : ℝ → Matrix (Fin m) (Fin m) ℂ := fun u => (u : ℂ) • A - B
  let M : ℝ → Matrix (Fin m) (Fin m) ℂ := fun u => (1 - A) * (P u)⁻¹
  let C₂ : ℝ → Matrix (Fin m) (Fin m) ℂ := fun u => (P u)⁻¹
  let μu : Measure ℝ := volume.restrict (Set.Ioo (-U) U)
  let μt : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hF_meas : Measurable (masterF A B) := by
    have hmk : ∀ g₁ g₂ : ℝ × ℝ → ℝ, Continuous g₁ → Continuous g₂ →
        Measurable (fun p : ℝ × ℝ => masterLogDet A B (g₁ p) (g₂ p)) := fun g₁ g₂ hg₁ hg₂ =>
      Real.measurable_log.comp (continuous_norm.comp (continuous_id.matrix_det.comp
        ((continuous_const.sub ((Complex.continuous_ofReal.comp hg₂).smul continuous_const)).add
          ((Complex.continuous_ofReal.comp hg₁).smul continuous_const)))).measurable
    have hm1 := hmk (fun p => p.2) (fun p => 1 + p.2 * p.1) continuous_snd
      (continuous_const.add (continuous_snd.mul continuous_fst))
    have hm2 := hmk (fun p => p.2) (fun p => p.2 * p.1) continuous_snd
      (continuous_snd.mul continuous_fst)
    have hm3 := hmk (fun p => -p.2) (fun p => 1 - p.2 * p.1) continuous_snd.neg
      (continuous_const.sub (continuous_snd.mul continuous_fst))
    have hm4 := hmk (fun p => -p.2) (fun p => -(p.2 * p.1)) continuous_snd.neg
      (continuous_snd.mul continuous_fst).neg
    exact (hm1.sub hm2).add (hm3.sub hm4)
  have hPinv_cont : Continuous (fun u : ℝ => (P u)⁻¹) := by
    have hP_cont : Continuous P :=
      (Complex.continuous_ofReal.smul continuous_const).sub continuous_const
    have hdet_cont : Continuous (fun u : ℝ => (P u).det) := continuous_id.matrix_det.comp hP_cont
    have hadj_cont : Continuous (fun u : ℝ => (P u).adjugate) :=
      continuous_pi fun i => continuous_pi fun j => by
        have h1 : (fun u : ℝ => (P u).adjugate i j) =
            fun u : ℝ => ((P u).updateRow j (Pi.single i 1)).det := by
          funext u; exact Matrix.adjugate_apply _ _ _
        rw [h1]
        refine continuous_id.matrix_det.comp (continuous_pi fun r => continuous_pi fun c => ?_)
        by_cases hr : r = j
        · subst hr
          exact (continuous_const (y := (Pi.single i (1 : ℂ) : Fin m → ℂ) c)).congr fun u => by
            dsimp only [Matrix.updateRow, Matrix.of_apply, Function.update]
            rw [dif_pos rfl]
        · exact ((continuous_apply c).comp ((continuous_apply r).comp hP_cont)).congr fun u => by
            dsimp only [Matrix.updateRow, Matrix.of_apply, Function.update, Function.comp_apply]
            rw [dif_neg hr]; rfl
    have heq : (fun u : ℝ => (P u)⁻¹) = fun u : ℝ => (P u).det⁻¹ • (P u).adjugate := by
      funext u; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact (hdet_cont.inv₀ hpencil).smul hadj_cont
  have hM_cont : Continuous M := continuous_const.mul hPinv_cont
  let normSum : (ℝ → Matrix (Fin m) (Fin m) ℂ) → ℝ → ℝ := fun X u =>
    ∑ i : Fin m, ∑ j : Fin m, ‖X u i j‖
  have hnorm_cont : Continuous (fun u : ℝ => normSum M u + normSum C₂ u + 1) := by
    dsimp only [normSum]
    refine ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_norm.comp ((continuous_apply j).comp ((continuous_apply i).comp hM_cont))).add
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_norm.comp ((continuous_apply j).comp ((continuous_apply i).comp hPinv_cont)))).add
      continuous_const
  obtain ⟨KU, hKU⟩ := (isCompact_Icc (a := -U) (b := U)).exists_bound_of_continuousOn
    hnorm_cont.continuousOn
  let K : ℝ := max KU 1
  have hK1 : 1 ≤ K := le_max_right KU 1
  have hroot_KU : ∀ u ∈ Set.Ioo (-U) U,
      (∀ z ∈ (M u).charpoly.roots, ‖z‖ ≤ K) ∧ (∀ z ∈ (C₂ u).charpoly.roots, ‖z‖ ≤ K) := by
    intro u hu
    have hle : normSum M u + normSum C₂ u + 1 ≤ K := by
      have h1 := hKU u ⟨hu.1.le, hu.2.le⟩
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans (h1.trans (le_max_left KU 1))
    have hnnM : 0 ≤ normSum M u :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    have hnnC : 0 ≤ normSum C₂ u :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    exact ⟨fun z hz => (root_norm_le_sum_entries (M u) hz).trans (by linarith),
      fun z hz => (root_norm_le_sum_entries (C₂ u) hz).trans (by linarith)⟩
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs]
  let B_K : ℝ := 2 * (m : ℝ) * (8 * K * Real.log (3 * K) + K + 8)
  have hslice_le : ∀ u ∈ Set.Ioo (-U) U,
      (∫⁻ t, ENNReal.ofReal |masterF A B (u, t)| ∂μt) ≤ ENNReal.ofReal B_K := by
    intro u hu
    let gx : Matrix (Fin m) (Fin m) ℂ → ℝ → ℝ := fun X t =>
      (X.charpoly.roots.map fun z : ℂ => Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)).sum
    have hae_sub : (fun t : ℝ => masterF A B (u, t)) =ᵐ[μt] fun t : ℝ => gx (M u) t - gx (C₂ u) t := by
      refine (masterF_eq_ratio A B hA hB hpencil u).2.1.trans ?_
      let bad : Set ℝ :=
        ((({0} ∪ (fun z : ℂ => z.re) '' ((M u).charpoly.roots.toFinset : Set ℂ)) ∪
          (fun z : ℂ => -z.re) '' ((M u).charpoly.roots.toFinset : Set ℂ)) ∪
         (fun z : ℂ => z.re) '' ((C₂ u).charpoly.roots.toFinset : Set ℂ)) ∪
        (fun z : ℂ => -z.re) '' ((C₂ u).charpoly.roots.toFinset : Set ℂ)
      have hbad : μt bad = 0 := by
        have hfin : bad.Finite :=
          (((((Set.finite_singleton 0).union ((Finset.finite_toSet _).image _)).union
            ((Finset.finite_toSet _).image _)).union ((Finset.finite_toSet _).image _)).union
            ((Finset.finite_toSet _).image _))
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hfin.measure_zero])) bot_le
      filter_upwards [compl_mem_ae_iff.mpr hbad] with t ht
      have ht0 : t ≠ 0 := fun h => ht (Or.inl (Or.inl (Or.inl (Or.inl h))))
      have hne : ∀ X : Matrix (Fin m) (Fin m) ℂ,
          (∀ z ∈ X.charpoly.roots, t ≠ z.re ∧ t ≠ -z.re) →
          Real.log (‖((t : ℂ) • 1 - X).det‖ * ‖((-(t : ℂ)) • 1 - X).det‖ / (t ^ 2) ^ m) = gx X t := by
        intro X hX
        rw [det_sub_eq_prod_roots, det_sub_eq_prod_roots]
        have hcard : X.charpoly.roots.card = m := by
          rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        have hprod : ∀ s : Multiset ℂ, (∀ z ∈ s, t ≠ z.re ∧ t ≠ -z.re) →
            Real.log (‖(s.map fun z => (t : ℂ) - z).prod‖ * ‖(s.map fun z => -(t : ℂ) - z).prod‖ /
              (t ^ 2) ^ s.card) =
            (s.map fun z : ℂ => Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)).sum := by
          intro s
          refine Multiset.induction_on s (by simp) fun z s ih hs => ?_
          have hz := hs z (Multiset.mem_cons_self z s)
          have hnz1 : (t : ℂ) - z ≠ 0 := fun h =>
            hz.1 (by have := congrArg Complex.re h; simp at this; linarith)
          have hnz2 : -(t : ℂ) - z ≠ 0 := fun h =>
            hz.2 (by have := congrArg Complex.re h; simp at this; linarith)
          have hsq : ‖(t : ℂ) - z‖ * ‖-(t : ℂ) - z‖ = ‖(t : ℂ) ^ 2 - z ^ 2‖ := by
            rw [← norm_mul, show ((t : ℂ) - z) * (-(t : ℂ) - z) = -((t : ℂ) ^ 2 - z ^ 2) by ring,
              norm_neg]
          have hs_pos : 0 < ‖(s.map fun w => (t : ℂ) - w).prod‖ *
              ‖(s.map fun w => -(t : ℂ) - w).prod‖ / (t ^ 2) ^ s.card := by
            have hp1 : (s.map fun w => (t : ℂ) - w).prod ≠ 0 := fun h0 => by
              rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨w, hw, hweq⟩
              exact (hs w (Multiset.mem_cons_of_mem hw)).1
                (by have := congrArg Complex.re hweq; simp at this; linarith)
            have hp2 : (s.map fun w => -(t : ℂ) - w).prod ≠ 0 := fun h0 => by
              rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨w, hw, hweq⟩
              exact (hs w (Multiset.mem_cons_of_mem hw)).2
                (by have := congrArg Complex.re hweq; simp at this; linarith)
            exact div_pos (mul_pos (norm_pos_iff.mpr hp1) (norm_pos_iff.mpr hp2))
              (pow_pos (sq_pos_of_ne_zero ht0) _)
          have hz_pos : 0 < ‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2 := by
            rw [← hsq]; exact div_pos (mul_pos (norm_pos_iff.mpr hnz1) (norm_pos_iff.mpr hnz2))
              (sq_pos_of_ne_zero ht0)
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons,
            norm_mul]
          rw [pow_succ (t ^ 2) s.card]
          have hrew :
              ‖(t : ℂ) - z‖ * ‖(s.map fun w => (t : ℂ) - w).prod‖ *
                (‖-(t : ℂ) - z‖ * ‖(s.map fun w => -(t : ℂ) - w).prod‖) /
                ((t ^ 2) ^ s.card * t ^ 2) =
              (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2) *
                (‖(s.map fun w => (t : ℂ) - w).prod‖ * ‖(s.map fun w => -(t : ℂ) - w).prod‖ /
                  (t ^ 2) ^ s.card) := by rw [← hsq]; ring
          rw [hrew, Real.log_mul hz_pos.ne' hs_pos.ne',
            ih (fun w hw => hs w (Multiset.mem_cons_of_mem hw))]
        have hp := hprod X.charpoly.roots hX
        rwa [hcard] at hp
      have hM_ne : ∀ z ∈ (M u).charpoly.roots, t ≠ z.re ∧ t ≠ -z.re := fun z hz =>
        ⟨fun h => ht (Or.inl (Or.inl (Or.inl (Or.inr ⟨z, Multiset.mem_toFinset.mpr hz, h.symm⟩)))),
         fun h => ht (Or.inl (Or.inl (Or.inr ⟨z, Multiset.mem_toFinset.mpr hz, h.symm⟩)))⟩
      have hC_ne : ∀ z ∈ (C₂ u).charpoly.roots, t ≠ z.re ∧ t ≠ -z.re := fun z hz =>
        ⟨fun h => ht (Or.inl (Or.inr ⟨z, Multiset.mem_toFinset.mpr hz, h.symm⟩)),
         fun h => ht (Or.inr ⟨z, Multiset.mem_toFinset.mpr hz, h.symm⟩)⟩
      have hdet_ne : ∀ X : Matrix (Fin m) (Fin m) ℂ,
          (∀ z ∈ X.charpoly.roots, t ≠ z.re ∧ t ≠ -z.re) →
          ‖((t : ℂ) • 1 - X).det‖ ≠ 0 ∧ ‖((-(t : ℂ)) • 1 - X).det‖ ≠ 0 := by
        intro X hX; rw [det_sub_eq_prod_roots, det_sub_eq_prod_roots]
        constructor <;> rw [norm_ne_zero_iff] <;> intro h0 <;>
          rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨z, hz, hzeq⟩
        · exact (hX z hz).1 (by have := congrArg Complex.re hzeq; simp at this; linarith)
        · exact (hX z hz).2 (by have := congrArg Complex.re hzeq; simp at this; linarith)
      have hM0 := hdet_ne (M u) hM_ne
      have hC0 := hdet_ne (C₂ u) hC_ne
      rw [← hne (M u) hM_ne, ← hne (C₂ u) hC_ne,
        Real.log_div hM0.1 hC0.1, Real.log_div hM0.2 hC0.2,
        Real.log_div (mul_ne_zero hM0.1 hM0.2) (pow_ne_zero m (pow_ne_zero 2 ht0)),
        Real.log_div (mul_ne_zero hC0.1 hC0.2) (pow_ne_zero m (pow_ne_zero 2 ht0)),
        Real.log_mul hM0.1 hM0.2, Real.log_mul hC0.1 hC0.2]
      ring
    have hgx_le : ∀ X : Matrix (Fin m) (Fin m) ℂ, (∀ z ∈ X.charpoly.roots, ‖z‖ ≤ K) →
        (∫⁻ t, ENNReal.ofReal |gx X t| ∂μt) ≤
          ENNReal.ofReal ((m : ℝ) * (8 * K * Real.log (3 * K) + K + 8)) := by
      intro X hX
      have hcard : X.charpoly.roots.card = m := by
        rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have haux : ∀ s : Multiset ℂ, (∀ z ∈ s, ‖z‖ ≤ K) →
          (∫⁻ t, ENNReal.ofReal |(s.map fun z : ℂ => Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)).sum| ∂μt) ≤
            ENNReal.ofReal ((s.card : ℝ) * (8 * K * Real.log (3 * K) + K + 8)) := by
        intro s
        refine Multiset.induction_on s (by simp) fun z s ih hs => ?_
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        have hle_pt : ∀ t : ℝ,
            ENNReal.ofReal |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2) +
              (s.map fun w : ℂ => Real.log (‖(t : ℂ) ^ 2 - w ^ 2‖ / t ^ 2)).sum| ≤
            ENNReal.ofReal |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)| +
            ENNReal.ofReal |(s.map fun w : ℂ => Real.log (‖(t : ℂ) ^ 2 - w ^ 2‖ / t ^ 2)).sum| := by
          intro t
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
        calc
          ∫⁻ t, ENNReal.ofReal |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2) +
              (s.map fun w : ℂ => Real.log (‖(t : ℂ) ^ 2 - w ^ 2‖ / t ^ 2)).sum| ∂μt
              ≤ ∫⁻ t, (ENNReal.ofReal |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)| +
                ENNReal.ofReal |(s.map fun w : ℂ => Real.log (‖(t : ℂ) ^ 2 - w ^ 2‖ / t ^ 2)).sum|) ∂μt :=
                lintegral_mono hle_pt
          _ = (∫⁻ t, ENNReal.ofReal |Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)| ∂μt) +
              (∫⁻ t, ENNReal.ofReal |(s.map fun w : ℂ => Real.log (‖(t : ℂ) ^ 2 - w ^ 2‖ / t ^ 2)).sum| ∂μt) :=
                lintegral_add_left (Measurable.ennreal_ofReal (by fun_prop)) _
          _ ≤ ENNReal.ofReal (8 * K * Real.log (3 * K) + K + 8) +
              ENNReal.ofReal ((s.card : ℝ) * (8 * K * Real.log (3 * K) + K + 8)) :=
                add_le_add (lintegral_abs_log_norm_sq_sub_div_le hK1 (hs z (Multiset.mem_cons_self z s)))
                  (ih fun w hw => hs w (Multiset.mem_cons_of_mem hw))
          _ = ENNReal.ofReal (((s.card + 1 : ℕ) : ℝ) * (8 * K * Real.log (3 * K) + K + 8)) := by
                have hpos1 : 0 ≤ 8 * K * Real.log (3 * K) + K + 8 := by
                  have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 3 * K); positivity
                rw [← ENNReal.ofReal_add hpos1 (by positivity)]
                congr 1; push_cast; ring
      have := haux X.charpoly.roots hX
      rwa [hcard] at this
    calc
      ∫⁻ t, ENNReal.ofReal |masterF A B (u, t)| ∂μt
          = ∫⁻ t, ENNReal.ofReal |gx (M u) t - gx (C₂ u) t| ∂μt :=
            lintegral_congr_ae (hae_sub.mono fun t ht => by dsimp only at ht ⊢; rw [ht])
      _ ≤ ∫⁻ t, (ENNReal.ofReal |gx (M u) t| + ENNReal.ofReal |gx (C₂ u) t|) ∂μt :=
            lintegral_mono fun t => by
              rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
      _ = (∫⁻ t, ENNReal.ofReal |gx (M u) t| ∂μt) + (∫⁻ t, ENNReal.ofReal |gx (C₂ u) t| ∂μt) :=
            lintegral_add_left (Measurable.ennreal_ofReal (by
              have : ∀ s : Multiset ℂ, Measurable fun t : ℝ =>
                  (s.map fun z : ℂ => Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)).sum := by
                intro s
                refine Multiset.induction_on s (by simp) fun z s ih => ?_
                simp only [Multiset.map_cons, Multiset.sum_cons]
                exact (by fun_prop : Measurable fun t : ℝ => Real.log (‖(t : ℂ) ^ 2 - z ^ 2‖ / t ^ 2)).add ih
              exact (this _).abs)) _
      _ ≤ ENNReal.ofReal ((m : ℝ) * (8 * K * Real.log (3 * K) + K + 8)) +
          ENNReal.ofReal ((m : ℝ) * (8 * K * Real.log (3 * K) + K + 8)) :=
            add_le_add (hgx_le (M u) (hroot_KU u hu).1) (hgx_le (C₂ u) (hroot_KU u hu).2)
      _ = ENNReal.ofReal B_K := by
            have hpos1 : 0 ≤ (m : ℝ) * (8 * K * Real.log (3 * K) + K + 8) := by
              have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 3 * K); positivity
            rw [← ENNReal.ofReal_add hpos1 hpos1]
            congr 1; dsimp only [B_K]; ring
  change (∫⁻ a, ENNReal.ofReal |masterF A B a| ∂(μu.prod μt)) < ⊤
  rw [lintegral_prod (f := fun a : ℝ × ℝ => ENNReal.ofReal |masterF A B a|)
    (Measurable.ennreal_ofReal hF_meas.abs).aemeasurable]
  calc
    ∫⁻ u, (∫⁻ t, ENNReal.ofReal |masterF A B (u, t)| ∂μt) ∂μu
        ≤ ∫⁻ _u, ENNReal.ofReal B_K ∂μu :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => hslice_le u hu)
    _ = ENNReal.ofReal B_K * μu Set.univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [μu, Real.volume_Ioo])

/-- Fubini + telescoping identity for the Master Identity on `[-U, U]`. -/
private lemma master_fubini_identity {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA_det : A.det ≠ 0) (hpencil : ∀ u : ℝ, ((u : ℂ) • A - B).det ≠ 0)
    {U : ℝ} (hU : 0 < U) :
    IntegrableOn (fun u : ℝ => sumAbsIm ((1 - A) * ((u : ℂ) • A - B)⁻¹)) (Set.Ioo (-U) U) ∧
    π * (∫ u in Set.Ioo (-U) U, sumAbsIm ((1 - A) * ((u : ℂ) • A - B)⁻¹)) =
      ∫ w in Set.Ioi (0 : ℝ), masterG A B U w := by
  let M : ℝ → Matrix (Fin m) (Fin m) ℂ := fun u => (1 - A) * ((u : ℂ) • A - B)⁻¹
  let μu : Measure ℝ := volume.restrict (Set.Ioo (-U) U)
  let μt : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hinner_t : ∀ u : ℝ, (∫ t in Set.Ioi (0 : ℝ), masterF A B (u, t)) = π * sumAbsIm (M u) :=
    fun u => (masterF_eq_ratio A B hA hB hpencil u).2.2
  have hF_int : Integrable (masterF A B) (μu.prod μt) :=
    masterF_integrable A B hA hB hpencil hU
  have hsum_int : IntegrableOn (fun u : ℝ => sumAbsIm (M u)) (Set.Ioo (-U) U) := by
    have h1 := hF_int.integral_prod_left
    have h2 : Integrable (fun u : ℝ => π * sumAbsIm (M u)) μu :=
      h1.congr (ae_of_all _ fun u => hinner_t u)
    change Integrable (fun u : ℝ => sumAbsIm (M u)) μu
    simpa [inv_mul_cancel_left₀ Real.pi_pos.ne'] using h2.const_mul π⁻¹
  refine ⟨hsum_int, ?_⟩
  have hfub : π * (∫ u in Set.Ioo (-U) U, sumAbsIm (M u)) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ u in Set.Ioo (-U) U, masterF A B (u, t) := by
    rw [← integral_const_mul]
    have h1 : (∫ u in Set.Ioo (-U) U, π * sumAbsIm (M u)) =
        ∫ u, (∫ t, masterF A B (u, t) ∂μt) ∂μu :=
      integral_congr_ae (ae_of_all _ fun u => (hinner_t u).symm)
    rw [h1, integral_integral_swap (f := fun u t => masterF A B (u, t)) hF_int]
  have hinner_u : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫ u in Set.Ioo (-U) U, masterF A B (u, t)) = U * masterG A B U (t * U) := by
    intro t ht
    have ht0 : 0 < t := ht.out
    let w : ℝ := t * U
    have hw0 : 0 < w := mul_pos ht0 hU
    have hint_f : ∀ s₀ a' b' : ℝ, a' ≤ b' →
        IntegrableOn (fun s : ℝ => masterLogDet A B s₀ s) (Set.Ioo a' b') := fun s₀ a' b' hab' =>
      (integral_log_det_linear_int_L1 A B hA_det a' b' hab').1 s₀
    have hi_one_add : ∀ s₀ : ℝ,
        IntervalIntegrable (fun u : ℝ => masterLogDet A B s₀ (1 + t * u)) volume (-U) U := by
      intro s₀
      have h : IntervalIntegrable (fun s : ℝ => masterLogDet A B s₀ s) volume (1 - w) (1 + w) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : 1 - w ≤ 1 + w)).mpr
          (hint_f s₀ (1 - w) (1 + w) (by linarith))
      have h1 := h.comp_add_left 1
      have h2 := h1.comp_mul_left (c := t)
      have heq1 : (1 - w - 1) / t = -U := by dsimp only [w]; field_simp; ring
      have heq2 : (1 + w - 1) / t = U := by dsimp only [w]; field_simp; ring
      rw [heq1, heq2] at h2
      exact h2
    have hi_mul : ∀ s₀ : ℝ,
        IntervalIntegrable (fun u : ℝ => masterLogDet A B s₀ (t * u)) volume (-U) U := by
      intro s₀
      have h : IntervalIntegrable (fun s : ℝ => masterLogDet A B s₀ s) volume (-w) w :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -w ≤ w)).mpr
          (hint_f s₀ (-w) w (by linarith))
      have h2 := h.comp_mul_left (c := t)
      have heq1 : -w / t = -U := by dsimp only [w]; field_simp
      have heq2 : w / t = U := by dsimp only [w]; field_simp
      rw [heq1, heq2] at h2
      exact h2
    have hpair_u : ∀ s₀ : ℝ,
        (∫ u in Set.Ioo (-U) U, (masterLogDet A B s₀ (1 + t * u) - masterLogDet A B s₀ (t * u))) =
          (1 / t) * ((∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B s₀ (w + θ)) -
            (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B s₀ (-w + θ))) := by
      intro s₀
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -U ≤ U),
        intervalIntegral.integral_sub (hi_one_add s₀) (hi_mul s₀)]
      have hv1 : ∫ u in (-U)..U, masterLogDet A B s₀ (1 + t * u) =
          t⁻¹ * ∫ s in (1 - w)..(1 + w), masterLogDet A B s₀ s := by
        have h := intervalIntegral.integral_comp_mul_left
          (f := fun s => masterLogDet A B s₀ (1 + s)) (a := -U) (b := U) ht0.ne'
        rw [h, intervalIntegral.integral_comp_add_left (f := masterLogDet A B s₀) 1]
        simp [smul_eq_mul, w, mul_neg, sub_eq_add_neg]
      have hv2 : ∫ u in (-U)..U, masterLogDet A B s₀ (t * u) =
          t⁻¹ * ∫ s in (-w)..w, masterLogDet A B s₀ s := by
        have h := intervalIntegral.integral_comp_mul_left
          (f := masterLogDet A B s₀) (a := -U) (b := U) ht0.ne'
        rw [h]; simp [smul_eq_mul, w, mul_neg]
      rw [hv1, hv2, ← mul_sub, one_div]
      congr 1
      have hab_int : ∀ x₁ x₂ : ℝ, IntervalIntegrable (masterLogDet A B s₀) volume x₁ x₂ := fun x₁ x₂ => by
        rcases le_total x₁ x₂ with hle | hle
        · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr (hint_f s₀ x₁ x₂ hle)
        · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr (hint_f s₀ x₂ x₁ hle)).symm
      have htel1 := intervalIntegral.integral_add_adjacent_intervals
        (hab_int (-w) (1 - w)) (hab_int (1 - w) (1 + w))
      have htel2 := intervalIntegral.integral_add_adjacent_intervals
        (hab_int (-w) w) (hab_int w (1 + w))
      have htel : (∫ s in (1 - w)..(1 + w), masterLogDet A B s₀ s) -
          (∫ s in (-w)..w, masterLogDet A B s₀ s) =
          (∫ s in w..(1 + w), masterLogDet A B s₀ s) -
          (∫ s in (-w)..(1 - w), masterLogDet A B s₀ s) := by linarith
      rw [htel]
      have hs1 : ∫ s in w..(1 + w), masterLogDet A B s₀ s =
          ∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B s₀ (w + θ) := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_comp_add_left (f := masterLogDet A B s₀) w]
        congr 1 <;> ring
      have hs2 : ∫ s in (-w)..(1 - w), masterLogDet A B s₀ s =
          ∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B s₀ (-w + θ) := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_comp_add_left (f := masterLogDet A B s₀) (-w)]
        congr 1 <;> ring
      rw [hs1, hs2]
    have hpair_neg : (∫ u in Set.Ioo (-U) U,
        (masterLogDet A B (-t) (1 - t * u) - masterLogDet A B (-t) (-(t * u)))) =
        (∫ u in Set.Ioo (-U) U,
          (masterLogDet A B (-t) (1 + t * u) - masterLogDet A B (-t) (t * u))) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -U ≤ U),
        ← intervalIntegral.integral_of_le (by linarith : -U ≤ U)]
      have h := intervalIntegral.integral_comp_neg (a := -U) (b := U)
        (f := fun u : ℝ => masterLogDet A B (-t) (1 + t * u) - masterLogDet A B (-t) (t * u))
      simpa [sub_eq_add_neg, mul_neg] using h
    have hi_pos : IntegrableOn
        (fun u : ℝ => masterLogDet A B t (1 + t * u) - masterLogDet A B t (t * u))
        (Set.Ioo (-U) U) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp
        ((hi_one_add t).sub (hi_mul t))
    have hi_neg : IntegrableOn
        (fun u : ℝ => masterLogDet A B (-t) (1 - t * u) - masterLogDet A B (-t) (-(t * u)))
        (Set.Ioo (-U) U) := by
      have hsub_neg : IntervalIntegrable
          (fun u : ℝ => masterLogDet A B (-t) (1 + t * u) - masterLogDet A B (-t) (t * u))
          volume (-U) U := (hi_one_add (-t)).sub (hi_mul (-t))
      have h3 : IntervalIntegrable
          (fun u : ℝ => masterLogDet A B (-t) (1 - t * u) - masterLogDet A B (-t) (-(t * u)))
          volume (-U) U := by
        have h3' := (hsub_neg.comp_mul_left (c := (-1 : ℝ))).symm
        simpa [sub_eq_add_neg, mul_neg, div_neg, div_one] using h3'
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -U ≤ U)).mp h3
    dsimp only [masterF]
    rw [integral_add hi_pos hi_neg, hpair_neg, hpair_u t, hpair_u (-t)]
    dsimp only [masterG, w]
    have hdiv : t * U / U = t := mul_div_cancel_right₀ t hU.ne'
    rw [hdiv]
    field_simp
    ring
  rw [hfub, setIntegral_congr_fun measurableSet_Ioi hinner_u, integral_const_mul]
  have hcomp := MeasureTheory.integral_comp_mul_right_Ioi (masterG A B U) 0 hU
  rw [hcomp, zero_mul, smul_eq_mul, mul_inv_cancel_left₀ hU.ne']

/-- Tail regime (`w > W₀`) `O(1/w²)` bound for `masterG A B U w` via 4-determinant cancellation. -/
private lemma master_tail_bound {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA_det : A.det ≠ 0)
    {Kmat cA W₀ U w : ℝ}
    (hKmat : 1 ≤ Kmat)
    (hKmat_def : Kmat = (∑ i : Fin m, ∑ j : Fin m, ‖A i j‖) + (∑ i : Fin m, ∑ j : Fin m, ‖B i j‖) + 2)
    (hcA_pos : 0 < cA)
    (hW₀_ge2 : 2 ≤ W₀)
    (hW₀_Cdet : 2 * ((m.factorial : ℝ) * (m : ℝ) * (2 * Kmat) ^ m) / cA + 1 ≤ W₀)
    (hU1 : 1 ≤ U) (hw_mid : W₀ < w)
    (hXp_det : cA ≤ ‖(A + ((1 / U : ℝ) : ℂ) • B).det‖)
    (hXm_det : cA ≤ ‖(A + ((-(1 / U) : ℝ) : ℂ) • B).det‖) :
    |masterG A B U w| ≤ (8 * ((m.factorial : ℝ) * (m : ℝ) * (2 * Kmat) ^ m) / cA) / w ^ 2 := by
  have hw0 : 0 < w := lt_trans (by linarith) hw_mid
  have hUpos : 0 < U := by linarith
  set Cdet : ℝ := (m.factorial : ℝ) * (m : ℝ) * (2 * Kmat) ^ m with hCdet_def
  have hCdet_nn : 0 ≤ Cdet := by rw [hCdet_def]; positivity
  set C_tail : ℝ := 8 * Cdet / cA with hCtail_def
  let Xp : Matrix (Fin m) (Fin m) ℂ := A + ((1 / U : ℝ) : ℂ) • B
  let Xm : Matrix (Fin m) (Fin m) ℂ := A + ((-(1 / U) : ℝ) : ℂ) • B
  have hX_ent : ∀ sgn : ℝ, |sgn| ≤ 1 → ∀ i j,
      ‖(A + ((sgn / U : ℝ) : ℂ) • B) i j‖ ≤ Kmat := by
    intro sgn hsgn i j
    have hAij : ‖A i j‖ ≤ ∑ r : Fin m, ∑ c : Fin m, ‖A r c‖ :=
      (Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun c _ => norm_nonneg _)
          (Finset.mem_univ i))
    have hBij : ‖B i j‖ ≤ ∑ r : Fin m, ∑ c : Fin m, ‖B r c‖ :=
      (Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun c _ => norm_nonneg _)
          (Finset.mem_univ i))
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      ‖A i j + ((sgn / U : ℝ) : ℂ) * B i j‖ ≤ ‖A i j‖ + ‖((sgn / U : ℝ) : ℂ)‖ * ‖B i j‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖A i j‖ + 1 * ‖B i j‖ := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hUpos]
        exact (div_le_one hUpos).mpr (hsgn.trans hU1)
      _ ≤ Kmat := by linarith
  have hpt_theta : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      |masterLogDet A B (w / U) (w + θ) + masterLogDet A B (-(w / U)) (w + θ) -
       masterLogDet A B (w / U) (-w + θ) - masterLogDet A B (-(w / U)) (-w + θ)| ≤
        C_tail / w := by
    intro θ hθ
    let Y : Matrix (Fin m) (Fin m) ℂ := (θ : ℂ) • A - 1
    have hY_ent : ∀ i j, ‖Y i j‖ ≤ Kmat := by
      intro i j
      have hAij : ‖A i j‖ ≤ ∑ r : Fin m, ∑ c : Fin m, ‖A r c‖ :=
        (Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun c _ => norm_nonneg _)
            (Finset.mem_univ i))
      dsimp only [Y]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have h1ij : ‖(1 : Matrix (Fin m) (Fin m) ℂ) i j‖ ≤ 1 := by
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      calc
        ‖(θ : ℂ) * A i j - (1 : Matrix (Fin m) (Fin m) ℂ) i j‖
            ≤ ‖(θ : ℂ)‖ * ‖A i j‖ + ‖(1 : Matrix (Fin m) (Fin m) ℂ) i j‖ := by
              rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ 1 * ‖A i j‖ + 1 := add_le_add
              (mul_le_mul_of_nonneg_right
                (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ.1]; exact hθ.2.le)
                (norm_nonneg _)) h1ij
        _ ≤ Kmat := by
              have hBnn : 0 ≤ ∑ r : Fin m, ∑ c : Fin m, ‖B r c‖ :=
                Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => norm_nonneg _
              linarith
    have hCd : Cdet * (1 / w) ≤ cA / 2 := by
      have h1 : 2 * Cdet / cA < w := by linarith
      rw [div_lt_iff₀ hcA_pos] at h1
      rw [mul_one_div, div_le_iff₀ hw0]; linarith
    have hpos_pert : ∀ (X : Matrix (Fin m) (Fin m) ℂ) (z : ℝ),
        (∀ i j, ‖X i j‖ ≤ Kmat) → cA ≤ ‖X.det‖ → |z| = 1 / w →
        0 < ‖(X + (z : ℂ) • Y).det‖ := by
      intro X z hXe hXd hz
      have hz1 : ‖(z : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, hz, div_le_one hw0]; linarith
      have hdiff := norm_det_add_smul_sub_le X Y hKmat hXe hY_ent hz1
      rw [Complex.norm_real, Real.norm_eq_abs, hz] at hdiff
      have := abs_le.mp (abs_norm_sub_norm_le (X + (z : ℂ) • Y).det X.det)
      linarith
    have hCdet_div_nn : 0 ≤ Cdet / (cA * w) := div_nonneg hCdet_nn (mul_nonneg hcA_pos.le hw0.le)
    have hlog_step : ∀ (X : Matrix (Fin m) (Fin m) ℂ) (z : ℝ),
        (∀ i j, ‖X i j‖ ≤ Kmat) → cA ≤ ‖X.det‖ → |z| = 1 / w →
        |Real.log ‖(X + (z : ℂ) • Y).det‖ - Real.log ‖X.det‖| ≤ 2 * Cdet / (cA * w) := by
      intro X z hXe hXd hz
      have hz1 : ‖(z : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, hz, div_le_one hw0]; linarith
      have hdiff := norm_det_add_smul_sub_le X Y hKmat hXe hY_ent hz1
      rw [Complex.norm_real, Real.norm_eq_abs, hz] at hdiff
      have hlo : ‖X.det‖ - Cdet * (1 / w) ≤ ‖(X + (z : ℂ) • Y).det‖ := by
        have := abs_le.mp (abs_norm_sub_norm_le (X + (z : ℂ) • Y).det X.det); linarith
      have hhi : ‖(X + (z : ℂ) • Y).det‖ ≤ ‖X.det‖ + Cdet * (1 / w) := by
        have := abs_le.mp (abs_norm_sub_norm_le (X + (z : ℂ) • Y).det X.det); linarith
      have hposX : 0 < ‖X.det‖ := lt_of_lt_of_le hcA_pos hXd
      have hposXZ : 0 < ‖(X + (z : ℂ) • Y).det‖ := hpos_pert X z hXe hXd hz
      rw [← Real.log_div hposXZ.ne' hposX.ne', abs_le]
      have hCdet_le : Cdet * (1 / w) ≤ Cdet / (cA * w) * ‖X.det‖ := by
        have h2 : cA * (Cdet / (cA * w)) = Cdet * (1 / w) := by field_simp
        rw [← h2, mul_comm cA]
        exact mul_le_mul_of_nonneg_left hXd hCdet_div_nn
      have hrat_hi : ‖(X + (z : ℂ) • Y).det‖ / ‖X.det‖ ≤ 1 + Cdet / (cA * w) := by
        rw [div_le_iff₀ hposX]; linarith
      have hrat_lo : 1 - Cdet / (cA * w) ≤ ‖(X + (z : ℂ) • Y).det‖ / ‖X.det‖ := by
        rw [le_div_iff₀ hposX]; linarith
      have hu_half : Cdet / (cA * w) ≤ 1 / 2 := by
        rw [div_le_iff₀ (mul_pos hcA_pos hw0)]
        have h1 : 2 * Cdet / cA < w := by linarith
        rw [div_lt_iff₀ hcA_pos] at h1; linarith
      have h2C : 2 * Cdet / (cA * w) = 2 * (Cdet / (cA * w)) := by ring
      constructor
      · have h1m : 0 < 1 - Cdet / (cA * w) := by linarith
        have hinv : (1 - Cdet / (cA * w))⁻¹ ≤ 1 + 2 * Cdet / (cA * w) := by
          rw [inv_eq_one_div, div_le_iff₀ h1m]
          have hmul : (1 + 2 * Cdet / (cA * w)) * (1 - Cdet / (cA * w)) =
              1 + (Cdet / (cA * w)) * (1 - 2 * Cdet / (cA * w)) := by ring
          rw [hmul]; nlinarith
        have hl1 : Real.log (1 - Cdet / (cA * w)) ≤
            Real.log (‖(X + (z : ℂ) • Y).det‖ / ‖X.det‖) := Real.log_le_log h1m hrat_lo
        have hl2 : Real.log ((1 - Cdet / (cA * w))⁻¹) ≤ 2 * Cdet / (cA * w) :=
          (Real.log_le_log (inv_pos.mpr h1m) hinv).trans
            (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 * Cdet / (cA * w))])
        rw [Real.log_inv] at hl2; linarith
      · have hl1 : Real.log (‖(X + (z : ℂ) • Y).det‖ / ‖X.det‖) ≤
            Real.log (1 + Cdet / (cA * w)) := Real.log_le_log (div_pos hposXZ hposX) hrat_hi
        have hl2 : Real.log (1 + Cdet / (cA * w)) ≤ Cdet / (cA * w) := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Cdet / (cA * w))]
        linarith
    have hfac : ∀ (s₁ s₂ : ℝ) (X : Matrix (Fin m) (Fin m) ℂ),
        (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
        X = A + (((-(s₁ * s₂)) / U : ℝ) : ℂ) • B →
        (∀ i j, ‖X i j‖ ≤ Kmat) → cA ≤ ‖X.det‖ →
        masterLogDet A B (s₁ * (w / U)) (s₂ * w + θ) =
          (m : ℝ) * Real.log w + Real.log ‖(X + (((s₂ / w : ℝ) : ℂ) • Y)).det‖ := by
      intro s₁ s₂ X hs₁ hs₂ hXeq hXe hXd
      have hs2_sq : s₂ * s₂ = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
      have hmat : 1 - ((s₂ * w + θ : ℝ) : ℂ) • A + ((s₁ * (w / U) : ℝ) : ℂ) • B =
          ((-(s₂ * w) : ℝ) : ℂ) • (X + ((s₂ / w : ℝ) : ℂ) • Y) := by
        rw [hXeq]; dsimp only [Y]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_sub, smul_smul]
        have h1 : ((-(s₂ * w) : ℝ) : ℂ) * (((-(s₁ * s₂)) / U : ℝ) : ℂ) =
            ((s₁ * (w / U) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1
          calc -(s₂ * w) * (-(s₁ * s₂) / U) = (s₂ * s₂) * (s₁ * (w / U)) := by ring
          _ = s₁ * (w / U) := by rw [hs2_sq, one_mul]
        have h2 : ((-(s₂ * w) : ℝ) : ℂ) * ((s₂ / w : ℝ) : ℂ) = (-1 : ℂ) := by
          rw [← Complex.ofReal_mul]
          have hr : -(s₂ * w) * (s₂ / w) = -1 := by
            have hw' : w ≠ 0 := hw0.ne'
            calc -(s₂ * w) * (s₂ / w) = -(s₂ * s₂) * (w / w) := by ring
            _ = -1 := by rw [hs2_sq, div_self hw']; ring
          rw [hr]; simp
        rw [h1, h2]
        simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, add_smul,
          neg_smul, one_smul, neg_mul, one_mul]
        abel
      dsimp only [masterLogDet]
      rw [hmat, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hw0]
      have hs2_abs : |s₂| = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
      rw [hs2_abs, one_mul]
      have hzabs : |s₂ / w| = 1 / w := by rw [abs_div, hs2_abs, abs_of_pos hw0]
      have hpos1 := hpos_pert X (s₂ / w) hXe hXd hzabs
      rw [Real.log_mul (pow_pos hw0 m).ne' hpos1.ne', Real.log_pow]
    have hXm_e : ∀ i j, ‖Xm i j‖ ≤ Kmat := by
      simpa [Xm, neg_div] using hX_ent (-1) (by norm_num)
    have hXp_e : ∀ i j, ‖Xp i j‖ ≤ Kmat := by
      simpa [Xp] using hX_ent 1 (by norm_num)
    have hfac1 : masterLogDet A B (w / U) (w + θ) =
        (m : ℝ) * Real.log w + Real.log ‖(Xm + ((1 / w : ℝ) : ℂ) • Y).det‖ := by
      simpa [Xm, neg_div] using hfac 1 1 Xm (Or.inl rfl) (Or.inl rfl)
        (by dsimp only [Xm]; congr 2; push_cast; ring) hXm_e hXm_det
    have hfac2 : masterLogDet A B (-(w / U)) (w + θ) =
        (m : ℝ) * Real.log w + Real.log ‖(Xp + ((1 / w : ℝ) : ℂ) • Y).det‖ := by
      simpa [Xp] using hfac (-1) 1 Xp (Or.inr rfl) (Or.inl rfl)
        (by dsimp only [Xp]; congr 2; push_cast; ring) hXp_e hXp_det
    have hfac3 : masterLogDet A B (w / U) (-w + θ) =
        (m : ℝ) * Real.log w + Real.log ‖(Xp + ((-(1 / w) : ℝ) : ℂ) • Y).det‖ := by
      simpa [Xp, neg_div] using hfac 1 (-1) Xp (Or.inl rfl) (Or.inr rfl)
        (by dsimp only [Xp]; congr 2; push_cast; ring) hXp_e hXp_det
    have hfac4 : masterLogDet A B (-(w / U)) (-w + θ) =
        (m : ℝ) * Real.log w + Real.log ‖(Xm + ((-(1 / w) : ℝ) : ℂ) • Y).det‖ := by
      simpa [Xm, neg_div] using hfac (-1) (-1) Xm (Or.inr rfl) (Or.inr rfl)
        (by dsimp only [Xm]; congr 2; push_cast; ring) hXm_e hXm_det
    have hs1 := hlog_step Xm (1 / w) hXm_e hXm_det (abs_of_pos (div_pos one_pos hw0))
    have hs2 := hlog_step Xp (1 / w) hXp_e hXp_det (abs_of_pos (div_pos one_pos hw0))
    have hs3 := hlog_step Xp (-(1 / w)) hXp_e hXp_det
      (by rw [abs_neg, abs_of_pos (div_pos one_pos hw0)])
    have hs4 := hlog_step Xm (-(1 / w)) hXm_e hXm_det
      (by rw [abs_neg, abs_of_pos (div_pos one_pos hw0)])
    rw [hfac1, hfac2, hfac3, hfac4]
    have hcancel :
        ((m : ℝ) * Real.log w + Real.log ‖(Xm + ((1 / w : ℝ) : ℂ) • Y).det‖) +
        ((m : ℝ) * Real.log w + Real.log ‖(Xp + ((1 / w : ℝ) : ℂ) • Y).det‖) -
        ((m : ℝ) * Real.log w + Real.log ‖(Xp + ((-(1 / w) : ℝ) : ℂ) • Y).det‖) -
        ((m : ℝ) * Real.log w + Real.log ‖(Xm + ((-(1 / w) : ℝ) : ℂ) • Y).det‖) =
        (Real.log ‖(Xm + ((1 / w : ℝ) : ℂ) • Y).det‖ - Real.log ‖Xm.det‖) +
        (Real.log ‖(Xp + ((1 / w : ℝ) : ℂ) • Y).det‖ - Real.log ‖Xp.det‖) -
        (Real.log ‖(Xp + ((-(1 / w) : ℝ) : ℂ) • Y).det‖ - Real.log ‖Xp.det‖) -
        (Real.log ‖(Xm + ((-(1 / w) : ℝ) : ℂ) • Y).det‖ - Real.log ‖Xm.det‖) := by ring
    rw [hcancel]
    have htri : ∀ a b c d : ℝ, |a + b - c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
      linarith [abs_sub (a + b - c) d, abs_sub (a + b) c, abs_add_le a b]
    refine (htri _ _ _ _).trans ?_
    have heq : C_tail / w = 2 * Cdet / (cA * w) + 2 * Cdet / (cA * w) +
        2 * Cdet / (cA * w) + 2 * Cdet / (cA * w) := by rw [hCtail_def]; ring
    linarith
  have hi_sh : ∀ s₀ c : ℝ, IntegrableOn (fun θ : ℝ => masterLogDet A B s₀ (c + θ)) (Set.Ioo 0 1) := by
    intro s₀ c
    have h := (integral_log_det_linear_int_L1 A B hA_det c (c + 1) (by linarith)).1 s₀
    have h2 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : c ≤ c + 1)).mpr h).comp_add_left c
    rw [sub_self, add_sub_cancel_left] at h2
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp h2
  dsimp only [masterG]
  have hi12 : IntegrableOn (fun θ : ℝ => masterLogDet A B (w / U) (w + θ) +
      masterLogDet A B (-(w / U)) (w + θ)) (Set.Ioo 0 1) :=
    (hi_sh (w / U) w).add (hi_sh (-(w / U)) w)
  have hi123 : IntegrableOn (fun θ : ℝ => masterLogDet A B (w / U) (w + θ) +
      masterLogDet A B (-(w / U)) (w + θ) - masterLogDet A B (w / U) (-w + θ)) (Set.Ioo 0 1) :=
    hi12.sub (hi_sh (w / U) (-w))
  have hi_all : IntegrableOn (fun θ : ℝ => masterLogDet A B (w / U) (w + θ) +
      masterLogDet A B (-(w / U)) (w + θ) - masterLogDet A B (w / U) (-w + θ) -
      masterLogDet A B (-(w / U)) (-w + θ)) (Set.Ioo 0 1) :=
    hi123.sub (hi_sh (-(w / U)) (-w))
  rw [← integral_add (hi_sh (w / U) w) (hi_sh (-(w / U)) w),
    ← integral_sub hi12 (hi_sh (w / U) (-w)),
    ← integral_sub hi123 (hi_sh (-(w / U)) (-w)),
    abs_mul, abs_of_pos (div_pos one_pos hw0)]
  have hint_le : |∫ θ in Set.Ioo (0 : ℝ) 1,
      (masterLogDet A B (w / U) (w + θ) + masterLogDet A B (-(w / U)) (w + θ) -
       masterLogDet A B (w / U) (-w + θ) - masterLogDet A B (-(w / U)) (-w + θ))| ≤
      C_tail / w := by
    calc
      |∫ θ in Set.Ioo (0 : ℝ) 1, _|
          ≤ ∫ θ in Set.Ioo (0 : ℝ) 1, |masterLogDet A B (w / U) (w + θ) +
              masterLogDet A B (-(w / U)) (w + θ) -
              masterLogDet A B (w / U) (-w + θ) - masterLogDet A B (-(w / U)) (-w + θ)| :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _θ in Set.Ioo (0 : ℝ) 1, (C_tail / w) :=
            integral_mono_ae hi_all.abs (integrableOn_const (hs := measure_Ioo_lt_top.ne))
              ((ae_restrict_mem measurableSet_Ioo).mono hpt_theta)
      _ = C_tail / w := by
            simp [smul_eq_mul, Measure.real, Real.volume_Ioo]
  calc
    1 / w * |∫ θ in Set.Ioo (0 : ℝ) 1, _| ≤ 1 / w * (C_tail / w) :=
      mul_le_mul_of_nonneg_left hint_le (div_nonneg zero_le_one hw0.le)
    _ = C_tail / w ^ 2 := by ring

/-- Uniform integrable dominating function for `masterG A B U w` on `Ioi 0` for large `U`. -/
private lemma master_uniform_bound {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA_det : A.det ≠ 0) (h1A_det : (1 - A).det ≠ 0) :
    ∃ U₀ : ℝ, 1 ≤ U₀ ∧ ∃ dom : ℝ → ℝ, IntegrableOn dom (Set.Ioi 0) ∧
      ∀ U : ℝ, U₀ ≤ U → ∀ w ∈ Set.Ioi (0 : ℝ), |masterG A B U w| ≤ dom w := by
  have hcont_X : Continuous (fun ε : ℝ => (A + (ε : ℂ) • B).det) :=
    continuous_id.matrix_det.comp (continuous_const.add (Complex.continuous_ofReal.smul continuous_const))
  have hA_nhds : ∀ᶠ ε : ℝ in 𝓝 0, ‖A.det‖ / 2 ≤ ‖(A + (ε : ℂ) • B).det‖ := by
    have h1 : Tendsto (fun ε : ℝ => ‖(A + (ε : ℂ) • B).det‖) (𝓝 0) (𝓝 ‖A.det‖) := by
      simpa [Function.comp_def] using ((continuous_norm.comp hcont_X).continuousAt (x := (0 : ℝ))).tendsto
    exact h1.eventually (le_mem_nhds (half_lt_self (norm_pos_iff.mpr hA_det)))
  obtain ⟨δA, hδA_pos, hδA⟩ := Metric.eventually_nhds_iff.mp hA_nhds
  have hcont_det2 : Continuous (fun p : ℝ × ℝ => (1 - (p.2 : ℂ) • A + (p.1 : ℂ) • B).det) :=
    continuous_id.matrix_det.comp (by fun_prop)
  have h00_nhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      (1 / 2 : ℝ) ≤ ‖(1 - (p.2 : ℂ) • A + (p.1 : ℂ) • B).det‖ ∧
      ‖(1 - (p.2 : ℂ) • A + (p.1 : ℂ) • B).det‖ ≤ 2 := by
    have h1 : Tendsto (fun p : ℝ × ℝ => ‖(1 - (p.2 : ℂ) • A + (p.1 : ℂ) • B).det‖)
        (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 1) := by
      simpa [Function.comp_def] using ((continuous_norm.comp hcont_det2).continuousAt (x := ((0 : ℝ), (0 : ℝ)))).tendsto
    exact (h1.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (h1.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  have h01_nhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 1),
      ‖(1 - A).det‖ / 2 ≤ ‖(1 - (p.2 : ℂ) • A + (p.1 : ℂ) • B).det‖ ∧
      ‖(1 - (p.2 : ℂ) • A + (p.1 : ℂ) • B).det‖ ≤ 2 * ‖(1 - A).det‖ := by
    have h1 : Tendsto (fun p : ℝ × ℝ => ‖(1 - (p.2 : ℂ) • A + (p.1 : ℂ) • B).det‖)
        (𝓝 ((0 : ℝ), (1 : ℝ))) (𝓝 ‖(1 - A).det‖) := by
      simpa [Function.comp_def] using ((continuous_norm.comp hcont_det2).continuousAt (x := ((0 : ℝ), (1 : ℝ)))).tendsto
    have hpos := norm_pos_iff.mpr h1A_det
    exact (h1.eventually (le_mem_nhds (half_lt_self hpos))).and
      (h1.eventually (ge_mem_nhds (by linarith : ‖(1 - A).det‖ < 2 * ‖(1 - A).det‖)))
  obtain ⟨δ00, hδ00_pos, hδ00⟩ := Metric.eventually_nhds_iff.mp h00_nhds
  obtain ⟨δ01, hδ01_pos, hδ01⟩ := Metric.eventually_nhds_iff.mp h01_nhds
  let δ₀ : ℝ := min (min δ00 δ01) (1 / 2) / 2
  have hδ₀_pos : 0 < δ₀ := by positivity
  set Kmat : ℝ := (∑ i : Fin m, ∑ j : Fin m, ‖A i j‖) + (∑ i : Fin m, ∑ j : Fin m, ‖B i j‖) + 2 with hKmat_def
  have hKmat : 1 ≤ Kmat := by
    rw [hKmat_def]
    have h1 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    have h2 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖B i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  let Cdet : ℝ := (m.factorial : ℝ) * (m : ℝ) * (2 * Kmat) ^ m
  set cA : ℝ := ‖A.det‖ / 2 with hcA_def
  have hcA_pos : 0 < cA := half_pos (norm_pos_iff.mpr hA_det)
  let W₀ : ℝ := max (2 * Cdet / cA + 1) 2
  have hW₀_ge2 : 2 ≤ W₀ := le_max_right _ _
  have hδ₀_le_W₀ : δ₀ ≤ W₀ := by
    have : δ₀ ≤ 1 / 4 := by dsimp only [δ₀]; linarith [min_le_right (min δ00 δ01) (1 / 2)]
    linarith
  let U₀ : ℝ := max (2 / δA) (W₀ + 1)
  have hU₀_ge1 : 1 ≤ U₀ := by linarith [le_max_right (2 / δA) (W₀ + 1)]
  obtain ⟨Cmid_raw, hCmid_raw⟩ :=
    (integral_log_det_linear_int_L1 A B hA_det (-W₀) (W₀ + 1) (by linarith)).2
  let C0_near : ℝ := max (Real.log 2)
    (max |Real.log (‖(1 - A).det‖ / 2)| |Real.log (2 * ‖(1 - A).det‖)|) + 1
  have hC0_pos : 0 ≤ C0_near := by
    dsimp only [C0_near]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
      le_max_left (Real.log 2) (max |Real.log (‖(1 - A).det‖ / 2)| |Real.log (2 * ‖(1 - A).det‖)|)]
  let C_head : ℝ := max (8 * C0_near) (4 * max Cmid_raw 0 / δ₀)
  let C_tail : ℝ := 8 * Cdet / cA
  let dom : ℝ → ℝ := fun w => if w ≤ W₀ then C_head else C_tail / w ^ 2
  have hdom_int : IntegrableOn dom (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun _ : ℝ => C_head) (Set.Ioc 0 W₀) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have h2 : IntegrableOn (fun w : ℝ => C_tail / w ^ 2) (Set.Ioi W₀) := by
      have hp : IntegrableOn (fun w : ℝ => w ^ (-2 : ℝ)) (Set.Ioi W₀) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
      have hp2 : IntegrableOn (fun w : ℝ => C_tail * w ^ (-2 : ℝ)) (Set.Ioi W₀) :=
        hp.const_mul C_tail
      refine hp2.congr_fun (fun w hw => ?_) measurableSet_Ioi
      dsimp only
      have hw0 : 0 < w := lt_trans (by linarith) hw.out
      rw [Real.rpow_neg hw0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        div_eq_mul_inv]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 W₀ ∪ Set.Ioi W₀ := by
      ext w; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hw; by_cases h : w ≤ W₀; exact Or.inl ⟨hw, h⟩; exact Or.inr (lt_of_not_ge h)
      · rintro (⟨h, _⟩ | h); exact h; linarith
    rw [hunion]
    refine (h1.congr_fun (fun w hw => by simp [dom, hw.2]) measurableSet_Ioc).union
      (h2.congr_fun (fun w hw => by simp [dom, not_le.mpr hw.out]) measurableSet_Ioi)
  refine ⟨U₀, hU₀_ge1, dom, hdom_int, ?_⟩
  intro U hU w hw
  have hw0 : 0 < w := hw.out
  have hUpos : 0 < U := lt_of_lt_of_le (by linarith) hU
  have hW₀U : W₀ + 1 ≤ U := (le_max_right (2 / δA) (W₀ + 1)).trans hU
  by_cases hw_small : w ≤ δ₀
  · have hdom_eq : dom w = C_head := by simp [dom, hw_small.trans hδ₀_le_W₀]
    rw [hdom_eq]
    have hpair_near : ∀ s₀ : ℝ, |s₀| ≤ δ₀ →
        |(∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B s₀ (w + θ)) -
         (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B s₀ (-w + θ))| ≤ 4 * C0_near * w := by
      intro s₀ hs₀
      have hab_int : ∀ x₁ x₂ : ℝ, IntervalIntegrable (masterLogDet A B s₀) volume x₁ x₂ := fun x₁ x₂ => by
        rcases le_total x₁ x₂ with hle | hle
        · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr
            ((integral_log_det_linear_int_L1 A B hA_det x₁ x₂ hle).1 s₀)
        · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr
            ((integral_log_det_linear_int_L1 A B hA_det x₂ x₁ hle).1 s₀)).symm
      have hs1 : ∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B s₀ (w + θ) =
          ∫ s in w..(1 + w), masterLogDet A B s₀ s := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_comp_add_left (f := masterLogDet A B s₀) w]
        congr 1 <;> ring
      have hs2 : ∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B s₀ (-w + θ) =
          ∫ s in (-w)..(1 - w), masterLogDet A B s₀ s := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_comp_add_left (f := masterLogDet A B s₀) (-w)]
        congr 1 <;> ring
      have htel1 := intervalIntegral.integral_add_adjacent_intervals
        (hab_int (-w) (1 - w)) (hab_int (1 - w) (1 + w))
      have htel2 := intervalIntegral.integral_add_adjacent_intervals
        (hab_int (-w) w) (hab_int w (1 + w))
      have htel : (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B s₀ (w + θ)) -
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B s₀ (-w + θ)) =
          (∫ s in (1 - w)..(1 + w), masterLogDet A B s₀ s) -
          (∫ s in (-w)..w, masterLogDet A B s₀ s) := by linarith
      rw [htel]
      have hf00 : ∀ s ∈ Set.Icc (-w) w, |masterLogDet A B s₀ s| ≤ C0_near := by
        intro s hs
        have hdist : dist (s₀, s) ((0 : ℝ), (0 : ℝ)) < δ00 := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
          have h1 : |s₀| < δ00 := lt_of_le_of_lt hs₀
            (by dsimp only [δ₀]; linarith [min_le_left (min δ00 δ01) (1 / 2), min_le_left δ00 δ01])
          have h2 : |s| < δ00 := lt_of_le_of_lt (abs_le.mpr hs)
            (lt_of_le_of_lt hw_small
              (by dsimp only [δ₀]; linarith [min_le_left (min δ00 δ01) (1 / 2), min_le_left δ00 δ01]))
          exact max_lt h1 h2
        have hbnd := hδ00 hdist
        dsimp only [masterLogDet]
        have hlog1 : -(Real.log 2) ≤ Real.log ‖(1 - (s : ℂ) • A + (s₀ : ℂ) • B).det‖ := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hbnd.1
          rw [one_div, Real.log_inv] at this; exact this
        have hlog2 : Real.log ‖(1 - (s : ℂ) • A + (s₀ : ℂ) • B).det‖ ≤ Real.log 2 :=
          Real.log_le_log (by linarith [hbnd.1]) hbnd.2
        rw [abs_le]
        have hC : Real.log 2 ≤ C0_near := by
          dsimp only [C0_near]
          linarith [le_max_left (Real.log 2)
            (max |Real.log (‖(1 - A).det‖ / 2)| |Real.log (2 * ‖(1 - A).det‖)|)]
        constructor <;> linarith
      have hf01 : ∀ s ∈ Set.Icc (1 - w) (1 + w), |masterLogDet A B s₀ s| ≤ C0_near := by
        intro s hs
        have hdist : dist (s₀, s) ((0 : ℝ), (1 : ℝ)) < δ01 := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
          have h1 : |s₀| < δ01 := lt_of_le_of_lt hs₀
            (by dsimp only [δ₀]; linarith [min_le_left (min δ00 δ01) (1 / 2), min_le_right δ00 δ01])
          have h2 : |s - 1| < δ01 := lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
            (lt_of_le_of_lt hw_small
              (by dsimp only [δ₀]; linarith [min_le_left (min δ00 δ01) (1 / 2), min_le_right δ00 δ01]))
          exact max_lt h1 h2
        have hbnd := hδ01 hdist
        dsimp only [masterLogDet]
        have hpos := norm_pos_iff.mpr h1A_det
        have hlog1 : Real.log (‖(1 - A).det‖ / 2) ≤ Real.log ‖(1 - (s : ℂ) • A + (s₀ : ℂ) • B).det‖ :=
          Real.log_le_log (half_pos hpos) hbnd.1
        have hlog2 : Real.log ‖(1 - (s : ℂ) • A + (s₀ : ℂ) • B).det‖ ≤ Real.log (2 * ‖(1 - A).det‖) :=
          Real.log_le_log (lt_of_lt_of_le (half_pos hpos) hbnd.1) hbnd.2
        rw [abs_le]
        have hC1 : |Real.log (‖(1 - A).det‖ / 2)| ≤ C0_near := by
          dsimp only [C0_near]
          linarith [le_max_left |Real.log (‖(1 - A).det‖ / 2)| |Real.log (2 * ‖(1 - A).det‖)|,
            le_max_right (Real.log 2)
              (max |Real.log (‖(1 - A).det‖ / 2)| |Real.log (2 * ‖(1 - A).det‖)|)]
        have hC2 : |Real.log (2 * ‖(1 - A).det‖)| ≤ C0_near := by
          dsimp only [C0_near]
          linarith [le_max_right |Real.log (‖(1 - A).det‖ / 2)| |Real.log (2 * ‖(1 - A).det‖)|,
            le_max_right (Real.log 2)
              (max |Real.log (‖(1 - A).det‖ / 2)| |Real.log (2 * ‖(1 - A).det‖)|)]
        constructor <;> linarith [neg_abs_le (Real.log (‖(1 - A).det‖ / 2)),
          le_abs_self (Real.log (2 * ‖(1 - A).det‖))]
      have hi_a : |∫ s in (1 - w)..(1 + w), masterLogDet A B s₀ s| ≤ 2 * C0_near * w := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := C0_near)
          (a := 1 - w) (b := 1 + w) fun s hs => by
            rw [Set.uIoc_of_le (by linarith)] at hs
            rw [Real.norm_eq_abs]; exact hf01 s ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs, show |(1 + w) - (1 - w)| = 2 * w by
          rw [show 1 + w - (1 - w) = 2 * w by ring, abs_of_pos (by linarith)]] at h
        linarith
      have hi_b : |∫ s in (-w)..w, masterLogDet A B s₀ s| ≤ 2 * C0_near * w := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := C0_near)
          (a := -w) (b := w) fun s hs => by
            rw [Set.uIoc_of_le (by linarith)] at hs
            rw [Real.norm_eq_abs]; exact hf00 s ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs, show |w - -w| = 2 * w by
          rw [show w - -w = 2 * w by ring, abs_of_pos (by linarith)]] at h
        linarith
      exact (abs_sub _ _).trans (by linarith)
    have hwU : |w / U| ≤ δ₀ := by
      rw [abs_of_pos (div_pos hw0 hUpos), div_le_iff₀ hUpos]
      nlinarith [hU₀_ge1.trans hU]
    have h1 := hpair_near (w / U) hwU
    have h2 := hpair_near (-(w / U)) (by rwa [abs_neg])
    dsimp only [masterG]
    have hrew : ((∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (w / U) (w + θ)) +
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(w / U)) (w + θ)) -
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (w / U) (-w + θ)) -
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(w / U)) (-w + θ))) =
        ((∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (w / U) (w + θ)) -
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (w / U) (-w + θ))) +
        ((∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(w / U)) (w + θ)) -
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(w / U)) (-w + θ))) := by ring
    rw [hrew, abs_mul, abs_of_pos (div_pos one_pos hw0)]
    have habs : |((∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (w / U) (w + θ)) -
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (w / U) (-w + θ))) +
        ((∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(w / U)) (w + θ)) -
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(w / U)) (-w + θ)))| ≤ 8 * C0_near * w :=
      (abs_add_le _ _).trans (by linarith)
    calc
      1 / w * |_ + _| ≤ 1 / w * (8 * C0_near * w) := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = 8 * C0_near := by field_simp
      _ ≤ C_head := le_max_left _ _
  · push Not at hw_small
    by_cases hw_mid : w ≤ W₀
    · have hdom_eq : dom w = C_head := by simp [dom, hw_mid]
      rw [hdom_eq]
      have hwU1 : |w / U| ≤ 1 := by
        rw [abs_of_pos (div_pos hw0 hUpos), div_le_one hUpos]; linarith
      have hpiece : ∀ s₀ : ℝ, |s₀| ≤ 1 → ∀ c : ℝ, -W₀ ≤ c → c ≤ W₀ →
          |∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B s₀ (c + θ)| ≤ max Cmid_raw 0 := by
        intro s₀ hs₀ c hc1 hc2
        have hsub : Set.Ioo c (c + 1) ⊆ Set.Ioo (-W₀) (W₀ + 1) := by
          intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hshift : ∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B s₀ (c + θ) =
            ∫ s in Set.Ioo c (c + 1), masterLogDet A B s₀ s := by
          rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
            ← intervalIntegral.integral_of_le (by linarith : c ≤ c + 1),
            intervalIntegral.integral_comp_add_left (f := masterLogDet A B s₀) c]
          congr 1; ring
        rw [hshift]
        have hint_big := (integral_log_det_linear_int_L1 A B hA_det (-W₀) (W₀ + 1) (by linarith)).1 s₀
        calc
          |∫ s in Set.Ioo c (c + 1), masterLogDet A B s₀ s|
              ≤ ∫ s in Set.Ioo c (c + 1), |masterLogDet A B s₀ s| := abs_integral_le_integral_abs
          _ ≤ ∫ s in Set.Ioo (-W₀) (W₀ + 1), |masterLogDet A B s₀ s| :=
                setIntegral_mono_set hint_big.abs (ae_of_all _ fun _ => abs_nonneg _) hsub.eventuallyLE
          _ ≤ Cmid_raw := hCmid_raw s₀ hs₀
          _ ≤ max Cmid_raw 0 := le_max_left _ _
      have h1 := hpiece (w / U) hwU1 w (by linarith) hw_mid
      have h2 := hpiece (-(w / U)) (by rwa [abs_neg]) w (by linarith) hw_mid
      have h3 := hpiece (w / U) hwU1 (-w) (by linarith) (by linarith)
      have h4 := hpiece (-(w / U)) (by rwa [abs_neg]) (-w) (by linarith) (by linarith)
      dsimp only [masterG]
      rw [abs_mul, abs_of_pos (div_pos one_pos hw0)]
      have habs : |(∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (w / U) (w + θ)) +
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(w / U)) (w + θ)) -
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (w / U) (-w + θ)) -
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(w / U)) (-w + θ))| ≤ 4 * max Cmid_raw 0 := by
        have t1 := abs_sub ((∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (w / U) (w + θ)) +
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(w / U)) (w + θ)) -
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (w / U) (-w + θ)))
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(w / U)) (-w + θ))
        have t2 := abs_sub ((∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (w / U) (w + θ)) +
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(w / U)) (w + θ)))
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (w / U) (-w + θ))
        have t3 := abs_add_le (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (w / U) (w + θ))
          (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(w / U)) (w + θ))
        linarith
      calc
        1 / w * |_ - _| ≤ 1 / δ₀ * (4 * max Cmid_raw 0) :=
          mul_le_mul (one_div_le_one_div_of_le hδ₀_pos hw_small.le) habs (abs_nonneg _) (by positivity)
        _ = 4 * max Cmid_raw 0 / δ₀ := by ring
        _ ≤ C_head := le_max_right _ _
    · push Not at hw_mid
      have hdom_eq : dom w = C_tail / w ^ 2 := by simp [dom, not_le.mpr hw_mid]
      rw [hdom_eq]
      have hU_inv_lt : |1 / U| < δA := by
        rw [abs_of_pos (div_pos one_pos hUpos)]
        have h1 : 2 / δA ≤ U := (le_max_left _ _).trans hU
        have h2 : 1 / U ≤ δA / 2 := by
          rw [div_le_div_iff₀ hUpos (by norm_num)]; linarith [(div_le_iff₀ hδA_pos).mp h1]
        linarith
      have hXp_det : cA ≤ ‖(A + ((1 / U : ℝ) : ℂ) • B).det‖ :=
        hδA (by simpa [Real.dist_eq] using hU_inv_lt)
      have hXm_det : cA ≤ ‖(A + ((-(1 / U) : ℝ) : ℂ) • B).det‖ :=
        hδA (by simpa [Real.dist_eq] using hU_inv_lt)
      exact master_tail_bound A B hA_det hKmat hKmat_def hcA_pos hW₀_ge2 (le_max_left _ _)
        (hU₀_ge1.trans hU) hw_mid hXp_det hXm_det

/-- Pointwise limit `masterG A B U w → masterGInf A B w` and exact value of `∫_0^∞ masterGInf`. -/
private lemma master_limit_eval {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsHermitian) (hA_det : A.det ≠ 0) (h1A_det : (1 - A).det ≠ 0)
    (hsymm : (A.charpoly.roots.map fun z : ℂ => if 0 < z.re then (1 : ℝ) else -1).sum = 0) :
    (∀ w ∈ Set.Ioi (0 : ℝ), Tendsto (fun U : ℝ => masterG A B U w) atTop (𝓝 (masterGInf A B w))) ∧
    (∫ w in Set.Ioi (0 : ℝ), masterGInf A B w) =
      2 * π ^ 2 * (A.charpoly.roots.map fun z : ℂ => if 1 < z.re then 1 - 1 / z.re else 0).sum := by
  constructor
  · intro w _
    have hshift_tend : ∀ c : ℝ,
        Tendsto (fun t : ℝ => ∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B t (c + θ))
          (𝓝 0) (𝓝 (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B 0 (c + θ))) := by
      intro c
      have heq : ∀ t : ℝ, (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B t (c + θ)) =
          ∫ s in Set.Ioo c (c + 1), masterLogDet A B t s := by
        intro t
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          ← intervalIntegral.integral_of_le (by linarith : c ≤ c + 1),
          intervalIntegral.integral_comp_add_left (f := masterLogDet A B t) c]
        congr 1; ring
      simp_rw [heq]
      have h := integral_log_det_linear_tendsto_zero A B hA_det c (c + 1) (by linarith)
      simpa [masterLogDet] using h
    have hwU_pos : Tendsto (fun U : ℝ => w / U) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hwU_neg : Tendsto (fun U : ℝ => -(w / U)) atTop (𝓝 0) := by simpa using hwU_pos.neg
    have ht1 := (hshift_tend w).comp hwU_pos
    have ht2 := (hshift_tend w).comp hwU_neg
    have ht3 := (hshift_tend (-w)).comp hwU_pos
    have ht4 := (hshift_tend (-w)).comp hwU_neg
    have hhi1 : IntegrableOn (fun θ : ℝ => masterLogDet A B 0 (w + θ)) (Set.Ioo 0 1) := by
      have h := (integral_log_det_linear_int_L1 A B hA_det w (w + 1) (by linarith)).1 0
      have h2 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : w ≤ w + 1)).mpr h).comp_add_left w
      rw [sub_self, add_sub_cancel_left] at h2
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp h2
    have hhi2 : IntegrableOn (fun θ : ℝ => masterLogDet A B 0 (-w + θ)) (Set.Ioo 0 1) := by
      have h := (integral_log_det_linear_int_L1 A B hA_det (-w) (-w + 1) (by linarith)).1 0
      have h2 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -w ≤ -w + 1)).mpr h).comp_add_left (-w)
      rw [sub_self, add_sub_cancel_left] at h2
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp h2
    have hcomb := (((ht1.add ht2).sub ht3).sub ht4).const_mul (1 / w)
    have hlim_eq : (1 / w) * ((∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B 0 (w + θ)) +
        (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B 0 (w + θ)) -
        (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B 0 (-w + θ)) -
        (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B 0 (-w + θ))) = masterGInf A B w := by
      dsimp only [masterGInf]
      rw [integral_sub hhi1 hhi2]
      ring
    rwa [hlim_eq] at hcomb
  · have hA_real : ∀ z ∈ A.charpoly.roots, z = (z.re : ℂ) ∧ z.re ≠ 0 ∧ z.re ≠ 1 := by
      intro z hz
      have hre : z.im = 0 := by
        rw [hA.roots_charpoly_eq_eigenvalues] at hz
        rcases Multiset.mem_map.mp hz with ⟨i, _, rfl⟩
        simp
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hre
      have hroot : A.charpoly.eval z = 0 := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz
      have hne0 : z.re ≠ 0 := by
        intro h0
        have hz0 : z = 0 := by rw [hz_eq, h0]; simp
        rw [hz0, eval_charpoly_eq_det, zero_smul, zero_sub, Matrix.det_neg] at hroot
        have : A.det = 0 := by
          rcases mul_eq_zero.mp hroot with h | h
          · exact absurd h (pow_ne_zero _ (by norm_num))
          · exact h
        exact hA_det this
      have hne1 : z.re ≠ 1 := by
        intro h1
        have hz1 : z = 1 := by rw [hz_eq, h1]; simp
        rw [hz1, eval_charpoly_eq_det, one_smul] at hroot
        exact h1A_det hroot
      exact ⟨hz_eq, hne0, hne1⟩
    have hdet_A : ∀ s : ℝ, ‖(1 - (s : ℂ) • A).det‖ =
        (A.charpoly.roots.map fun z : ℂ => |1 - s * z.re|).prod := by
      intro s
      by_cases hs0 : s = 0
      · subst hs0; simp [Multiset.map_const']
      · have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
        have hmat : 1 - (s : ℂ) • A = (s : ℂ) • (((s : ℂ)⁻¹) • (1 : Matrix (Fin m) (Fin m) ℂ) - A) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hsC, one_smul]
        rw [hmat, Matrix.det_smul, Fintype.card_fin, det_sub_eq_prod_roots, norm_mul, norm_pow]
        have hcard : A.charpoly.roots.card = m := by
          rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        have haux : ∀ r : Multiset ℂ, (∀ z ∈ r, z = (z.re : ℂ)) →
            ‖(s : ℂ)‖ ^ r.card * ‖(r.map fun z : ℂ => (s : ℂ)⁻¹ - z).prod‖ =
              (r.map fun z : ℂ => |1 - s * z.re|).prod := by
          intro r
          refine Multiset.induction_on r (by simp) fun z r ih hr => ?_
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
          have hz := hr z (Multiset.mem_cons_self z r)
          have h1 : ‖(s : ℂ)‖ * ‖(s : ℂ)⁻¹ - z‖ = |1 - s * z.re| := by
            rw [← norm_mul, mul_sub, mul_inv_cancel₀ hsC]
            conv_lhs => rw [hz]
            rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs]
          calc
            ‖(s : ℂ)‖ * ‖(s : ℂ)‖ ^ r.card * (‖(s : ℂ)⁻¹ - z‖ * ‖(r.map fun w => (s : ℂ)⁻¹ - w).prod‖)
                = (‖(s : ℂ)‖ * ‖(s : ℂ)⁻¹ - z‖) *
                  (‖(s : ℂ)‖ ^ r.card * ‖(r.map fun w => (s : ℂ)⁻¹ - w).prod‖) := by ring
            _ = |1 - s * z.re| * (r.map fun w => |1 - s * w.re|).prod := by
                  rw [h1, ih fun w hw => hr w (Multiset.mem_cons_of_mem hw)]
        have hres := haux A.charpoly.roots (fun z hz => (hA_real z hz).1)
        rwa [hcard] at hres
    have hg_inf_sum : ∀ w ∈ Set.Ioi (0 : ℝ),
        masterGInf A B w = (A.charpoly.roots.map fun z : ℂ =>
          (2 / w) * ∫ θ in Set.Ioo (0 : ℝ) 1,
            Real.log (|1 - (w + θ) * z.re| / |1 - (-w + θ) * z.re|)).sum := by
      intro w _
      let bad : Set ℝ :=
        (fun z : ℂ => 1 / z.re - w) '' (A.charpoly.roots.toFinset : Set ℂ) ∪
        (fun z : ℂ => 1 / z.re + w) '' (A.charpoly.roots.toFinset : Set ℂ)
      have hbad : (volume.restrict (Set.Ioo (0 : ℝ) 1)) bad = 0 := by
        have hfin : bad.Finite := ((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hfin.measure_zero])) bot_le
      have hae_θ : (fun θ : ℝ => masterLogDet A B 0 (w + θ) - masterLogDet A B 0 (-w + θ)) =ᵐ[
            volume.restrict (Set.Ioo (0 : ℝ) 1)]
          fun θ : ℝ => (A.charpoly.roots.map fun z : ℂ =>
            Real.log (|1 - (w + θ) * z.re| / |1 - (-w + θ) * z.re|)).sum := by
        filter_upwards [compl_mem_ae_iff.mpr hbad] with θ hθ
        have hne : ∀ z ∈ A.charpoly.roots,
            |1 - (w + θ) * z.re| ≠ 0 ∧ |1 - (-w + θ) * z.re| ≠ 0 := by
          intro z hz
          have hz0 := (hA_real z hz).2.1
          constructor <;> rw [abs_ne_zero] <;> intro h0
          · apply hθ; left; refine ⟨z, Multiset.mem_toFinset.mpr hz, ?_⟩; field_simp; linarith
          · apply hθ; right; refine ⟨z, Multiset.mem_toFinset.mpr hz, ?_⟩; field_simp; linarith
        have haux : ∀ r : Multiset ℂ,
            (∀ z ∈ r, |1 - (w + θ) * z.re| ≠ 0 ∧ |1 - (-w + θ) * z.re| ≠ 0) →
            Real.log (r.map fun z : ℂ => |1 - (w + θ) * z.re|).prod -
              Real.log (r.map fun z : ℂ => |1 - (-w + θ) * z.re|).prod =
            (r.map fun z : ℂ => Real.log (|1 - (w + θ) * z.re| / |1 - (-w + θ) * z.re|)).sum := by
          intro r
          refine Multiset.induction_on r (by simp) fun z r ih hr => ?_
          have hz := hr z (Multiset.mem_cons_self z r)
          have hr' := fun u hu => hr u (Multiset.mem_cons_of_mem hu)
          have hp1 : (r.map fun u : ℂ => |1 - (w + θ) * u.re|).prod ≠ 0 := fun h0 => by
            rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨u, hu, hueq⟩
            exact (hr' u hu).1 hueq
          have hp2 : (r.map fun u : ℂ => |1 - (-w + θ) * u.re|).prod ≠ 0 := fun h0 => by
            rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨u, hu, hueq⟩
            exact (hr' u hu).2 hueq
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
          rw [Real.log_mul hz.1 hp1, Real.log_mul hz.2 hp2, Real.log_div hz.1 hz.2, ← ih hr']
          ring
        dsimp only [masterLogDet]
        simp only [Complex.ofReal_zero, zero_smul, add_zero]
        rw [hdet_A (w + θ), hdet_A (-w + θ), haux A.charpoly.roots hne]
      dsimp only [masterGInf]
      rw [integral_congr_ae hae_θ]
      have hterm_θ : ∀ α : ℝ, α ≠ 0 →
          IntegrableOn (fun θ : ℝ => Real.log (|1 - (w + θ) * α| / |1 - (-w + θ) * α|)) (Set.Ioo 0 1) := by
        intro α hα0
        have hlin : ∀ c : ℝ, IntegrableOn (fun θ : ℝ => Real.log |1 - (c + θ) * α|) (Set.Ioo 0 1) := by
          intro c
          have h1 : IntervalIntegrable (fun θ : ℝ => Real.log (θ - (1 / α - c))) volume 0 1 := by
            have h := (intervalIntegral.intervalIntegrable_log'
              (a := -(1 / α - c)) (b := 1 - (1 / α - c))).comp_sub_right (1 / α - c)
            simpa [sub_self, add_sub_cancel_right] using h
          have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp h1
          have heq : (fun θ : ℝ => Real.log |1 - (c + θ) * α|) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
              fun θ : ℝ => Real.log |α| + Real.log (θ - (1 / α - c)) := by
            have hnull : (volume.restrict (Set.Ioo (0 : ℝ) 1)) ({1 / α - c} : Set ℝ) = 0 :=
              le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
            filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ
            have hne : θ - (1 / α - c) ≠ 0 := sub_ne_zero.mpr (by simpa using hθ)
            have hfac : 1 - (c + θ) * α = -α * (θ - (1 / α - c)) := by field_simp; ring
            rw [hfac, abs_mul, abs_neg, Real.log_mul (abs_pos.mpr hα0).ne' (abs_pos.mpr hne).ne',
              Real.log_abs (θ - (1 / α - c))]
          have hconst : IntegrableOn (fun _ : ℝ => Real.log |α|) (Set.Ioo 0 1) :=
            integrableOn_const (hs := measure_Ioo_lt_top.ne)
          exact (hconst.add hi).congr heq.symm
        have heq_div : (fun θ : ℝ => Real.log (|1 - (w + θ) * α| / |1 - (-w + θ) * α|)) =ᵐ[
              volume.restrict (Set.Ioo (0 : ℝ) 1)]
            fun θ : ℝ => Real.log |1 - (w + θ) * α| - Real.log |1 - (-w + θ) * α| := by
          have hnull : (volume.restrict (Set.Ioo (0 : ℝ) 1)) ({1 / α - w, 1 / α + w} : Set ℝ) = 0 := by
            have hfin : ({1 / α - w, 1 / α + w} : Set ℝ).Finite := by simp
            exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by rw [hfin.measure_zero])) bot_le
          filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hθ
          have h1 : |1 - (w + θ) * α| ≠ 0 := abs_ne_zero.mpr fun h => hθ.1 (by field_simp; linarith)
          have h2 : |1 - (-w + θ) * α| ≠ 0 := abs_ne_zero.mpr fun h => hθ.2 (by field_simp; linarith)
          exact Real.log_div h1 h2
        exact ((hlin w).sub (hlin (-w))).congr heq_div.symm
      have hri_all : ∀ s : Multiset ℂ, (∀ u ∈ s, u.re ≠ 0) →
          IntegrableOn (fun θ : ℝ => (s.map fun u : ℂ =>
            Real.log (|1 - (w + θ) * u.re| / |1 - (-w + θ) * u.re|)).sum) (Set.Ioo 0 1) := by
        intro s
        refine Multiset.induction_on s (by simp) fun u s ih' hs => ?_
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact (hterm_θ u.re (hs u (Multiset.mem_cons_self u s))).add
          (ih' fun v hv => hs v (Multiset.mem_cons_of_mem hv))
      have hsum_int : ∀ r : Multiset ℂ, (∀ z ∈ r, z.re ≠ 0) →
          (2 / w) * (∫ θ in Set.Ioo (0 : ℝ) 1,
            (r.map fun z : ℂ => Real.log (|1 - (w + θ) * z.re| / |1 - (-w + θ) * z.re|)).sum) =
          (r.map fun z : ℂ => (2 / w) * ∫ θ in Set.Ioo (0 : ℝ) 1,
            Real.log (|1 - (w + θ) * z.re| / |1 - (-w + θ) * z.re|)).sum := by
        intro r
        refine Multiset.induction_on r (by simp) fun z r ih hr => ?_
        have hr' := fun u hu => hr u (Multiset.mem_cons_of_mem hu)
        simp only [Multiset.map_cons, Multiset.sum_cons]
        rw [integral_add (hterm_θ z.re (hr z (Multiset.mem_cons_self z r))) (hri_all r hr'), mul_add,
          ih hr']
      exact hsum_int A.charpoly.roots (fun z hz => (hA_real z hz).2.1)
    have hI_int : ∀ α : ℝ, α ≠ 0 → α ≠ 1 →
        IntegrableOn (fun w : ℝ => (2 / w) *
          ∫ θ in Set.Ioo (0 : ℝ) 1, Real.log (|1 - (w + θ) * α| / |1 - (-w + θ) * α|)) (Set.Ioi 0) := by
      intro α hα0 _
      let Kα : ℝ × ℝ → ℝ := fun p =>
        (1 / p.1) * Real.log (|1 - (p.1 + p.2) * α| / |1 - (-p.1 + p.2) * α|)
      let μw : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
      let μθ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
      have hKα_meas : Measurable Kα := by dsimp only [Kα]; fun_prop
      have hKα_int : Integrable Kα (μw.prod μθ) := by
        refine ⟨hKα_meas.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_norm]; simp_rw [Real.norm_eq_abs]
        have hswap := lintegral_prod_symm (μ := μw) (ν := μθ)
          (fun p : ℝ × ℝ => ENNReal.ofReal |Kα p|)
          (Measurable.ennreal_ofReal hKα_meas.abs).aemeasurable
        have hfin : (∫⁻ θ, (∫⁻ w, ENNReal.ofReal |Kα (w, θ)| ∂μw) ∂μθ) =
            ENNReal.ofReal (π ^ 2 / 2) := by
          have hae : (fun θ : ℝ => ∫⁻ w, ENNReal.ofReal |Kα (w, θ)| ∂μw) =ᵐ[μθ]
              fun _ => ENNReal.ofReal (π ^ 2 / 2) := by
            have hnull : μθ {1 / α} = 0 :=
              le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
            filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ
            have hne : 1 - θ * α ≠ 0 := fun h0 =>
              hθ (by simp only [Set.mem_singleton_iff]; field_simp; linarith)
            let c := α / (1 - θ * α)
            have hc : c ≠ 0 := div_ne_zero hα0 hne
            have hrew : ∀ w : ℝ, Kα (w, θ) = (1 / w) * Real.log (|1 - c * w| / |1 + c * w|) := fun w => by
              dsimp only [Kα, c]; congr 2
              have h1 : 1 - (w + θ) * α = (1 - θ * α) * (1 - (α / (1 - θ * α)) * w) := by
                field_simp; ring
              have h2 : 1 - (-w + θ) * α = (1 - θ * α) * (1 + (α / (1 - θ * α)) * w) := by
                field_simp; ring
              rw [h1, h2, abs_mul, abs_mul, mul_div_mul_left _ _ (abs_pos.mpr hne).ne']
            have hsh := integral_log_div_shift_Ioi hc
            have hsign : Set.EqOn (fun w : ℝ => |Kα (w, θ)|)
                (fun w : ℝ => if 0 < c then -Kα (w, θ) else Kα (w, θ)) (Set.Ioi 0) := by
              intro w hw
              dsimp only; rw [hrew w]
              have hw0 : 0 < w := hw.out
              by_cases hcpos : 0 < c
              · rw [if_pos hcpos]
                have hcw : 0 < c * w := mul_pos hcpos hw0
                have hle : |1 - c * w| ≤ |1 + c * w| := by
                  rw [abs_of_pos (by linarith : 0 < 1 + c * w), abs_le]; constructor <;> linarith
                have hnp : Real.log (|1 - c * w| / |1 + c * w|) ≤ 0 := by
                  by_cases h0 : |1 - c * w| = 0
                  · simp [h0]
                  · exact Real.log_nonpos (by positivity) (div_le_one_of_le₀ hle (abs_nonneg _))
                exact abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp)
              · rw [if_neg hcpos]
                have hcw : c * w < 0 := mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.mp hcpos) hc) hw0
                have hge : |1 + c * w| ≤ |1 - c * w| := by
                  rw [abs_of_pos (by linarith : 0 < 1 - c * w), abs_le]; constructor <;> linarith
                have hnn : 0 ≤ Real.log (|1 - c * w| / |1 + c * w|) := by
                  by_cases h0 : |1 + c * w| = 0
                  · simp [h0]
                  · exact Real.log_nonneg ((one_le_div (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))).mpr hge)
                exact abs_of_nonneg (mul_nonneg (by positivity) hnn)
            have hint1 : IntegrableOn (fun w : ℝ => Kα (w, θ)) (Set.Ioi 0) := by
              simpa only [hrew] using hsh.1
            have hval1 : ∫ w in Set.Ioi (0 : ℝ), |Kα (w, θ)| = π ^ 2 / 2 := by
              rw [setIntegral_congr_fun measurableSet_Ioi hsign]
              split_ifs with hcpos
              · rw [integral_neg, show ∫ w in Set.Ioi (0 : ℝ), Kα (w, θ) = -(π ^ 2 / 2) by
                  simpa only [hrew, if_pos hcpos] using hsh.2]; ring
              · simpa only [hrew, if_neg hcpos] using hsh.2
            rw [← ofReal_integral_eq_lintegral_ofReal hint1.abs (ae_of_all _ fun _ => abs_nonneg _),
              hval1]
          rw [lintegral_congr_ae hae, lintegral_const]; simp [μθ, Real.volume_Ioo]
        rw [hswap, hfin]; exact ENNReal.ofReal_lt_top
      have hleft := (hKα_int.integral_prod_left).const_mul 2
      refine hleft.congr ((ae_restrict_mem measurableSet_Ioi).mono fun w _ => ?_)
      dsimp only [Kα]
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hg_inf_sum]
    have hri_all_w : ∀ s : Multiset ℂ, (∀ u ∈ s, u.re ≠ 0 ∧ u.re ≠ 1) →
        IntegrableOn (fun w : ℝ => (s.map fun u : ℂ =>
          (2 / w) * ∫ θ in Set.Ioo (0 : ℝ) 1,
            Real.log (|1 - (w + θ) * u.re| / |1 - (-w + θ) * u.re|)).sum) (Set.Ioi 0) := by
      intro s
      refine Multiset.induction_on s (by simp) fun u s ih' hs => ?_
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have hu := hs u (Multiset.mem_cons_self u s)
      exact (hI_int u.re hu.1 hu.2).add (ih' fun v hv => hs v (Multiset.mem_cons_of_mem hv))
    have hswap_sum : ∀ r : Multiset ℂ, (∀ z ∈ r, z.re ≠ 0 ∧ z.re ≠ 1) →
        (∫ w in Set.Ioi (0 : ℝ), (r.map fun z : ℂ =>
          (2 / w) * ∫ θ in Set.Ioo (0 : ℝ) 1,
            Real.log (|1 - (w + θ) * z.re| / |1 - (-w + θ) * z.re|)).sum) =
        2 * π ^ 2 * ((r.map fun z : ℂ => if 1 < z.re then 1 - 1 / z.re else 0).sum -
          (1 / 2 : ℝ) * (r.map fun z : ℂ => if 0 < z.re then (1 : ℝ) else -1).sum) := by
      intro r
      refine Multiset.induction_on r (by simp) fun z r ih hr => ?_
      have hz := hr z (Multiset.mem_cons_self z r)
      have hr' := fun u hu => hr u (Multiset.mem_cons_of_mem hu)
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [integral_add (hI_int z.re hz.1 hz.2) (hri_all_w r hr'), I_alpha_eval hz.1 hz.2, ih hr']
      split_ifs <;> ring
    rw [hswap_sum A.charpoly.roots (fun z hz => (hA_real z hz).2), hsymm, mul_zero, sub_zero]

/-- The Master Identity: for Hermitian `A, B` with `A`, `1 - A`, and all `u A - B` (`u ∈ ℝ`)
invertible, and symmetric spectrum `∑ sgn(α_i) = 0` for `A`,
`∫_ℝ sumAbsIm ((1 - A) * (u A - B)⁻¹) du = 2 π ∑_{α > 1} (1 - 1 / α)`. -/
lemma sumAbsIm_integral_master {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA_det : A.det ≠ 0) (h1A_det : (1 - A).det ≠ 0)
    (hpencil : ∀ u : ℝ, ((u : ℂ) • A - B).det ≠ 0)
    (hsymm : (A.charpoly.roots.map fun z : ℂ => if 0 < z.re then (1 : ℝ) else -1).sum = 0) :
    Integrable (fun u : ℝ => sumAbsIm ((1 - A) * ((u : ℂ) • A - B)⁻¹)) volume ∧
    (∫ u : ℝ, sumAbsIm ((1 - A) * ((u : ℂ) • A - B)⁻¹)) =
      2 * π * (A.charpoly.roots.map fun z : ℂ => if 1 < z.re then 1 - 1 / z.re else 0).sum := by
  let M : ℝ → Matrix (Fin m) (Fin m) ℂ := fun u => (1 - A) * ((u : ℂ) • A - B)⁻¹
  have hU_identity := fun U (hU : 0 < U) => master_fubini_identity A B hA hB hA_det hpencil hU
  obtain ⟨U₀, _, dom, hdom_int, hg_bound⟩ := master_uniform_bound A B hA_det h1A_det
  obtain ⟨hg_tend, hg_inf_val⟩ := master_limit_eval A B hA hA_det h1A_det hsymm
  have hdct_U : Tendsto (fun U : ℝ => ∫ w in Set.Ioi (0 : ℝ), masterG A B U w)
      atTop (𝓝 (2 * π ^ 2 *
        (A.charpoly.roots.map fun z : ℂ => if 1 < z.re then 1 - 1 / z.re else 0).sum)) := by
    rw [← hg_inf_val]
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with U _
      have hf_m : Measurable (fun p : ℝ × ℝ => masterLogDet A B p.1 p.2) := by
        have hmat : Continuous (fun p : ℝ × ℝ => 1 - (p.2 : ℂ) • A + (p.1 : ℂ) • B) := by fun_prop
        exact Real.measurable_log.comp (continuous_norm.comp (continuous_id.matrix_det.comp hmat)).measurable
      have hpiece_m : ∀ (c₁ c₂ : ℝ),
          StronglyMeasurable (fun w : ℝ => ∫ θ in Set.Ioo (0 : ℝ) 1,
            masterLogDet A B (c₁ * w) (c₂ * w + θ)) := by
        intro c₁ c₂
        exact StronglyMeasurable.integral_prod_right'
          (hf_m.comp ((measurable_const.mul measurable_fst).prodMk
            ((measurable_const.mul measurable_fst).add measurable_snd))).stronglyMeasurable
      have h1 := hpiece_m (1 / U) 1
      have h2 := hpiece_m (-(1 / U)) 1
      have h3 := hpiece_m (1 / U) (-1)
      have h4 := hpiece_m (-(1 / U)) (-1)
      have hsm : StronglyMeasurable (fun w : ℝ => (1 / w) *
          ((∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (1 / U * w) (1 * w + θ)) +
           (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(1 / U) * w) (1 * w + θ)) -
           (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (1 / U * w) (-1 * w + θ)) -
           (∫ θ in Set.Ioo (0 : ℝ) 1, masterLogDet A B (-(1 / U) * w) (-1 * w + θ)))) :=
        ((measurable_const.div measurable_id).stronglyMeasurable).mul (((h1.add h2).sub h3).sub h4)
      refine hsm.aestronglyMeasurable.congr (ae_of_all _ fun w => ?_)
      dsimp only [masterG]
      rw [show 1 / U * w = w / U by ring, show -(1 / U) * w = -(w / U) by ring, one_mul, neg_one_mul]
    · filter_upwards [Filter.eventually_ge_atTop U₀] with U hU
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      rw [Real.norm_eq_abs]
      exact hg_bound U hU w hw
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      exact hg_tend w hw
  let Lval : ℝ := 2 * π *
    (A.charpoly.roots.map fun z : ℂ => if 1 < z.re then 1 - 1 / z.re else 0).sum
  have hIoo_tend : Tendsto (fun n : ℕ => ∫ u in Set.Ioo (-(n : ℝ)) (n : ℝ), sumAbsIm (M u))
      atTop (𝓝 Lval) := by
    have ht1 : Tendsto (fun U : ℝ => ∫ u in Set.Ioo (-U) U, sumAbsIm (M u)) atTop (𝓝 Lval) := by
      have h1 := hdct_U.const_mul π⁻¹
      have hlim : π⁻¹ * (2 * π ^ 2 *
          (A.charpoly.roots.map fun z : ℂ => if 1 < z.re then 1 - 1 / z.re else 0).sum) = Lval := by
        dsimp only [Lval]; field_simp
      rw [hlim] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with U hU
      rw [← (hU_identity U hU).2, inv_mul_cancel_left₀ Real.pi_pos.ne']
    exact ht1.comp tendsto_natCast_atTop_atTop
  have hmeas_all : AEStronglyMeasurable (fun u : ℝ => sumAbsIm (M u)) volume := by
    have hunion : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Ioo (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) := by
      ext u; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ioo, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_gt |u|
      refine ⟨n, ?_, ?_⟩ <;> push_cast <;> linarith [neg_abs_le u, le_abs_self u]
    have hm : ∀ n : ℕ, AEStronglyMeasurable (fun u : ℝ => sumAbsIm (M u))
        (volume.restrict (Set.Ioo (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ))) := fun n =>
      (hU_identity ((n + 1 : ℕ) : ℝ) (by positivity)).1.aestronglyMeasurable
    rw [← Measure.restrict_univ (μ := volume), hunion]
    exact aestronglyMeasurable_iUnion_iff.mpr hm
  have hlint_eq : (∫⁻ u : ℝ, ENNReal.ofReal (sumAbsIm (M u))) = ENNReal.ofReal Lval := by
    have hmon : Monotone (fun n : ℕ => (Set.Ioo (-(n : ℝ)) (n : ℝ)).indicator
        (fun u : ℝ => ENNReal.ofReal (sumAbsIm (M u)))) := by
      intro a b hab u
      by_cases hu : u ∈ Set.Ioo (-(a : ℝ)) (a : ℝ)
      · have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
        have hu' : u ∈ Set.Ioo (-(b : ℝ)) (b : ℝ) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        simp [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
      · simp [Set.indicator_of_notMem hu]
    have hsup : ∀ u : ℝ, (⨆ n : ℕ, (Set.Ioo (-(n : ℝ)) (n : ℝ)).indicator
        (fun u : ℝ => ENNReal.ofReal (sumAbsIm (M u))) u) = ENNReal.ofReal (sumAbsIm (M u)) := by
      intro u
      apply le_antisymm
      · refine iSup_le fun n => ?_
        by_cases hu : u ∈ Set.Ioo (-(n : ℝ)) (n : ℝ) <;> simp [Set.indicator, hu]
      · obtain ⟨n, hn⟩ := exists_nat_gt |u|
        have hu : u ∈ Set.Ioo (-(n : ℝ)) (n : ℝ) :=
          ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
        exact le_iSup_of_le n (by simp [Set.indicator_of_mem hu])
    have hlim_lint : Tendsto (fun n : ℕ => ∫⁻ u : ℝ,
        (Set.Ioo (-(n : ℝ)) (n : ℝ)).indicator (fun u : ℝ => ENNReal.ofReal (sumAbsIm (M u))) u)
        atTop (𝓝 (ENNReal.ofReal Lval)) := by
      have heq_n : ∀ᶠ n : ℕ in atTop,
          (∫⁻ u : ℝ, (Set.Ioo (-(n : ℝ)) (n : ℝ)).indicator
            (fun u : ℝ => ENNReal.ofReal (sumAbsIm (M u))) u) =
          ENNReal.ofReal (∫ u in Set.Ioo (-(n : ℝ)) (n : ℝ), sumAbsIm (M u)) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [lintegral_indicator measurableSet_Ioo,
          ofReal_integral_eq_lintegral_ofReal (hU_identity (n : ℝ) hn_pos).1
            (ae_of_all _ fun u => sumAbsIm_nonneg (M u))]
      exact (ENNReal.tendsto_ofReal hIoo_tend).congr' (heq_n.mono fun _ h => h.symm)
    have hmct := lintegral_iSup' (fun n =>
        (hmeas_all.aemeasurable.ennreal_ofReal).indicator measurableSet_Ioo)
      (ae_of_all _ fun u a b hab => hmon hab u)
    have htend_sup : Tendsto (fun n : ℕ => ∫⁻ u : ℝ,
        (Set.Ioo (-(n : ℝ)) (n : ℝ)).indicator (fun u : ℝ => ENNReal.ofReal (sumAbsIm (M u))) u)
        atTop (𝓝 (⨆ n : ℕ, ∫⁻ u : ℝ,
        (Set.Ioo (-(n : ℝ)) (n : ℝ)).indicator (fun u : ℝ => ENNReal.ofReal (sumAbsIm (M u))) u)) :=
      tendsto_atTop_iSup fun a b hab => lintegral_mono (hmon hab)
    have h1 := tendsto_nhds_unique htend_sup hlim_lint
    have h2 : (∫⁻ u : ℝ, ENNReal.ofReal (sumAbsIm (M u))) =
        ∫⁻ u : ℝ, ⨆ n : ℕ, (Set.Ioo (-(n : ℝ)) (n : ℝ)).indicator
          (fun u : ℝ => ENNReal.ofReal (sumAbsIm (M u))) u := by
      congr 1; funext u; exact (hsup u).symm
    rw [h2, hmct, h1]
  have hint_all : Integrable (fun u : ℝ => sumAbsIm (M u)) volume := by
    refine ⟨hmeas_all, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => sumAbsIm_nonneg (M u)), hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_all, ?_⟩
  have hLval_nn : 0 ≤ Lval := by
    dsimp only [Lval]
    refine mul_nonneg (by positivity) (Multiset.sum_nonneg fun r hr => ?_)
    rcases Multiset.mem_map.mp hr with ⟨z, _, rfl⟩
    split_ifs with h1
    · rw [sub_nonneg, div_le_one (by linarith)]; exact h1.le
    · exact le_rfl
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => sumAbsIm_nonneg (M u)) hmeas_all,
    hlint_eq, ENNReal.toReal_ofReal hLval_nn]

/-! ### Section 4: Hermitian dilation, pure-density Heinävaara formula, and polar projection -/

/-- The roots of `∏_{r ∈ s} (X - C r)` are exactly `s`. -/
lemma roots_multiset_prod_X_sub_C (s : Multiset ℂ) :
    (s.map fun r : ℂ => Polynomial.X - Polynomial.C r).prod.roots = s := by
  refine Multiset.induction_on s (by simp) fun r s ih => ?_
  simp only [Multiset.map_cons, Multiset.prod_cons]
  have h1 : (Polynomial.X - Polynomial.C r : Polynomial ℂ) ≠ 0 := (Polynomial.monic_X_sub_C r).ne_zero
  have h2 : (s.map fun w : ℂ => Polynomial.X - Polynomial.C w).prod ≠ 0 :=
    (Polynomial.monic_multiset_prod_of_monic s (fun w : ℂ => Polynomial.X - Polynomial.C w)
      fun w _ => Polynomial.monic_X_sub_C w).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C, ih,
    Multiset.singleton_add]

/-- Scaling a complex matrix by `c : ℂ` scales its characteristic polynomial roots by `c`. -/
lemma charpoly_smul_roots {m : ℕ} (c : ℂ) (X : Matrix (Fin m) (Fin m) ℂ) :
    (c • X).charpoly.roots = X.charpoly.roots.map (c * ·) := by
  have hcard : X.charpoly.roots.card = m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let P : Polynomial ℂ :=
    ((X.charpoly.roots.map (c * ·)).map fun r : ℂ => Polynomial.X - Polynomial.C r).prod
  have hP_eq : (c • X).charpoly = P := by
    refine Polynomial.funext fun z => ?_
    rw [eval_charpoly_eq_det]
    have hPeval : P.eval z = (X.charpoly.roots.map fun r : ℂ => z - c * r).prod := by
      dsimp only [P]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun r _ => by simp
    rw [hPeval]
    by_cases hc : c = 0
    · subst hc
      simp only [zero_smul, sub_zero, zero_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
        mul_one, Multiset.map_const', Multiset.prod_replicate, hcard]
    · have hmat : z • (1 : Matrix (Fin m) (Fin m) ℂ) - c • X = c • ((c⁻¹ * z) • 1 - X) := by
        rw [smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      rw [hmat, Matrix.det_smul, Fintype.card_fin, det_sub_eq_prod_roots]
      have haux : ∀ s : Multiset ℂ,
          c ^ s.card * (s.map fun r : ℂ => c⁻¹ * z - r).prod =
            (s.map fun r : ℂ => z - c * r).prod := by
        intro s
        refine Multiset.induction_on s (by simp) fun r s ih => ?_
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
        have h1 : c * (c⁻¹ * z - r) = z - c * r := by
          rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
        calc
          c * c ^ s.card * ((c⁻¹ * z - r) * (s.map fun w => c⁻¹ * z - w).prod)
              = (c * (c⁻¹ * z - r)) * (c ^ s.card * (s.map fun w => c⁻¹ * z - w).prod) := by ring
          _ = (z - c * r) * (s.map fun w => z - c * w).prod := by rw [h1, ih]
      have hres := haux X.charpoly.roots
      rwa [hcard] at hres
  rw [hP_eq]
  exact roots_multiset_prod_X_sub_C _

/-- Scaling by a real scalar `c : ℝ` scales `sumAbsIm` by `|c|`. -/
lemma sumAbsIm_smul_real {m : ℕ} (c : ℝ) (X : Matrix (Fin m) (Fin m) ℂ) :
    sumAbsIm ((c : ℂ) • X) = |c| * sumAbsIm X := by
  unfold sumAbsIm
  rw [charpoly_smul_roots (c : ℂ) X, Multiset.map_map]
  have haux : ∀ s : Multiset ℂ,
      (s.map ((fun z : ℂ => |z.im|) ∘ ((c : ℂ) * ·))).sum =
        |c| * (s.map fun z : ℂ => |z.im|).sum := by
    intro s
    refine Multiset.induction_on s (by simp) fun z s ih => ?_
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [ih]
    simp only [Function.comp_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, abs_mul, mul_add]
  exact haux X.charpoly.roots

/-- Hermitian dilation `[[0, X], [Xᴴ, 0]]` on `Fin (d + d)`. -/
noncomputable def hermDilation {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d + d)) (Fin (d + d)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 X Xᴴ 0)

lemma hermDilation_isHermitian {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    (hermDilation X).IsHermitian := by
  ext i j
  simp only [hermDilation, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
    simp [Matrix.fromBlocks, Matrix.conjTranspose_apply]

lemma hermDilation_real_linear {d : ℕ} (a b : ℝ) (M N : Matrix (Fin d) (Fin d) ℂ) :
    (a : ℂ) • hermDilation M + (b : ℂ) • hermDilation N =
      hermDilation ((a : ℂ) • M + (b : ℂ) • N) := by
  ext i j
  simp only [hermDilation, Matrix.add_apply, Matrix.smul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, smul_eq_mul]
  rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
    simp [Matrix.fromBlocks, Matrix.conjTranspose_apply]

lemma hermDilation_neg {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    -hermDilation X = hermDilation (-X) := by
  have h := hermDilation_real_linear (-1) 0 X 0
  simpa using h

lemma hermDilation_mul_self {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    hermDilation X * hermDilation X =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X)) := by
  ext i j
  simp only [hermDilation, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun k : Fin d ⊕ Fin d =>
    Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℂ) X Xᴴ 0 (finSumFinEquiv.symm i) k *
      Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℂ) X Xᴴ 0 k (finSumFinEquiv.symm j))
    (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
    simp [Matrix.fromBlocks, Matrix.mul_apply]

lemma hermDilation_det_ne_zero {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.det ≠ 0) :
    (hermDilation X).det ≠ 0 := by
  have hsq : (hermDilation X).det ^ 2 = (X * Xᴴ).det * (Xᴴ * X).det := by
    rw [sq, ← Matrix.det_mul, hermDilation_mul_self, Matrix.det_reindex_self,
      Matrix.det_fromBlocks_zero₂₁]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hsq
  intro h0
  rw [h0, zero_pow (by norm_num)] at hsq
  have hstar : star X.det ≠ 0 := by rwa [star_ne_zero]
  exact absurd hsq.symm (mul_ne_zero (mul_ne_zero hX hstar) (mul_ne_zero hstar hX))

lemma hermDilation_roots_symm {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    (hermDilation X).charpoly.roots.map (-·) = (hermDilation X).charpoly.roots := by
  let J : Matrix (Fin (d + d)) (Fin (d + d)) ℂ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 (-1))
  have hJJ : J * J = 1 := by
    ext i j
    simp only [J, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun k : Fin d ⊕ Fin d =>
      Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 (-1) (finSumFinEquiv.symm i) k *
        Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 (-1) k (finSumFinEquiv.symm j))
      (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    have hij : i = j ↔ finSumFinEquiv.symm i = finSumFinEquiv.symm j :=
      finSumFinEquiv.symm.injective.eq_iff.symm
    rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
      simp [Matrix.fromBlocks, Matrix.one_apply, hij, hi, hj]
  have hJDJ : J * (hermDilation X * J) = -hermDilation X := by
    have hDJ : hermDilation X * J =
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 (-X) Xᴴ 0) := by
      ext i j
      simp only [hermDilation, J, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun k : Fin d ⊕ Fin d =>
        Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℂ) X Xᴴ 0 (finSumFinEquiv.symm i) k *
          Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 (-1) k (finSumFinEquiv.symm j))
        (fun _ => rfl)]
      rw [Fintype.sum_sum_type]
      rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
        simp [Matrix.fromBlocks, Matrix.one_apply]
    rw [hDJ]
    ext i j
    simp only [hermDilation, J, Matrix.mul_apply, Matrix.neg_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun k : Fin d ⊕ Fin d =>
      Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 (-1) (finSumFinEquiv.symm i) k *
        Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℂ) (-X) Xᴴ 0 k (finSumFinEquiv.symm j))
      (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
      simp [Matrix.fromBlocks, Matrix.one_apply]
  have hcp : (-hermDilation X).charpoly = (hermDilation X).charpoly := by
    rw [← hJDJ, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hJJ, Matrix.mul_one]
  have hneg := charpoly_smul_roots (-1 : ℂ) (hermDilation X)
  simpa [hcp] using hneg.symm

lemma hermDilation_roots_sgn_sum_zero {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.det ≠ 0) :
    ((hermDilation X).charpoly.roots.map fun z : ℂ => if 0 < z.re then (1 : ℝ) else -1).sum = 0 := by
  let r := (hermDilation X).charpoly.roots
  have hsymm : r.map (-·) = r := hermDilation_roots_symm X
  have hne0 : ∀ z ∈ r, z.re ≠ 0 := by
    intro z hz h0
    have hre : z.im = 0 := by
      have hh := (hermDilation_isHermitian X).roots_charpoly_eq_eigenvalues
      dsimp only [r] at hz
      rw [hh] at hz
      rcases Multiset.mem_map.mp hz with ⟨i, _, rfl⟩
      simp
    have hz0 : z = 0 := Complex.ext h0 hre
    have hroot : (hermDilation X).charpoly.eval z = 0 :=
      (Polynomial.mem_roots (hermDilation X).charpoly_monic.ne_zero).mp hz
    rw [hz0, eval_charpoly_eq_det, zero_smul, zero_sub, Matrix.det_neg] at hroot
    rcases mul_eq_zero.mp hroot with h1 | h2
    · exact pow_ne_zero _ (by norm_num) h1
    · exact hermDilation_det_ne_zero hX h2
  let f : ℂ → ℝ := fun z => if 0 < z.re then (1 : ℝ) else -1
  have h2 : ∀ s : Multiset ℂ, (∀ z ∈ s, z.re ≠ 0) →
      (s.map (f ∘ (-·))).sum = -((s.map f).sum) := by
    intro s
    refine Multiset.induction_on s (by simp) fun z s ih hs => ?_
    have hz := hs z (Multiset.mem_cons_self z s)
    have hfz : f (-z) = -f z := by
      dsimp only [f]; simp only [Complex.neg_re]
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · rw [if_pos (by linarith), if_neg (by linarith)]; norm_num
      · rw [if_neg (by linarith), if_pos hgt]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)]
    simp only [Function.comp_apply, hfz]
    ring
  have hS : (r.map f).sum = -((r.map f).sum) :=
    calc (r.map f).sum = ((r.map (-·)).map f).sum := by rw [hsymm]
    _ = (r.map (f ∘ (-·))).sum := by rw [Multiset.map_map]
    _ = -((r.map f).sum) := h2 r hne0
  linarith

lemma hermDilation_roots_sq {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    (hermDilation X).charpoly.roots.map (fun z : ℂ => z ^ 2) =
      (Xᴴ * X).charpoly.roots + (Xᴴ * X).charpoly.roots := by
  let P₁ : Polynomial ℂ :=
    (((hermDilation X).charpoly.roots.map fun z : ℂ => z ^ 2).map
      fun r : ℂ => Polynomial.X - Polynomial.C r).prod
  let P₂ : Polynomial ℂ :=
    (((Xᴴ * X).charpoly.roots + (Xᴴ * X).charpoly.roots).map
      fun r : ℂ => Polynomial.X - Polynomial.C r).prod
  have hPeq : P₁ = P₂ := by
    refine Polynomial.funext fun T => ?_
    obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq T (by norm_num : 0 < 2)
    have h1 : P₁.eval (w ^ 2) = ((w ^ 2) • (1 : Matrix (Fin (d + d)) (Fin (d + d)) ℂ) -
        hermDilation X * hermDilation X).det := by
      dsimp only [P₁]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
      have hsplit : ∀ s : Multiset ℂ,
          (s.map ((Polynomial.eval (w ^ 2) ∘ fun r : ℂ => Polynomial.X - Polynomial.C r) ∘
            fun z : ℂ => z ^ 2)).prod =
          (s.map fun z : ℂ => w - z).prod * (s.map fun z : ℂ => w + z).prod := by
        intro s
        refine Multiset.induction_on s (by simp) fun z s ih => ?_
        simp only [Multiset.map_cons, Multiset.prod_cons]
        rw [ih]
        simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [hsplit, ← det_sub_eq_prod_roots]
      have hplus : ((hermDilation X).charpoly.roots.map fun z : ℂ => w + z).prod =
          (w • (1 : Matrix (Fin (d + d)) (Fin (d + d)) ℂ) + hermDilation X).det := by
        have hsymm := hermDilation_roots_symm X
        have hrew : ((hermDilation X).charpoly.roots.map fun z : ℂ => w + z).prod =
            ((hermDilation X).charpoly.roots.map fun z : ℂ => w - z).prod := by
          conv_rhs => rw [← hsymm]
          rw [Multiset.map_map]
          congr 1
          exact Multiset.map_congr rfl fun z _ => by simp [sub_neg_eq_add]
        have hcp : (-hermDilation X).charpoly.roots = (hermDilation X).charpoly.roots := by
          rw [show (-hermDilation X) = (-1 : ℂ) • hermDilation X by simp, charpoly_smul_roots]
          simpa using hsymm
        rw [hrew, ← hcp, ← det_sub_eq_prod_roots, sub_neg_eq_add]
      rw [hplus, ← Matrix.det_mul]
      congr 1
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        smul_smul, ← sq]
      abel
    have h2 : P₂.eval (w ^ 2) =
        ((w ^ 2) • (1 : Matrix (Fin d) (Fin d) ℂ) - Xᴴ * X).det ^ 2 := by
      dsimp only [P₂]
      rw [Multiset.map_add, Multiset.prod_add, Polynomial.eval_mul,
        Polynomial.eval_multiset_prod, Multiset.map_map]
      have hpe : (((Xᴴ * X).charpoly.roots.map
          (Polynomial.eval (w ^ 2) ∘ fun r : ℂ => Polynomial.X - Polynomial.C r)).prod) =
          ((w ^ 2) • (1 : Matrix (Fin d) (Fin d) ℂ) - Xᴴ * X).det := by
        rw [det_sub_eq_prod_roots]
        congr 1
        exact Multiset.map_congr rfl fun z _ => by simp
      rw [hpe, ← sq]
    rw [h1, h2, hermDilation_mul_self]
    have hblock : (w ^ 2) • (1 : Matrix (Fin (d + d)) (Fin (d + d)) ℂ) -
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X)) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks ((w ^ 2) • 1 - X * Xᴴ) 0 0 ((w ^ 2) • 1 - Xᴴ * X)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        smul_eq_mul]
      have hij : i = j ↔ finSumFinEquiv.symm i = finSumFinEquiv.symm j :=
        finSumFinEquiv.symm.injective.eq_iff.symm
      rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
        simp [Matrix.fromBlocks, Matrix.one_apply, hij, hi, hj]
    rw [hblock, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
      pow_two ((w ^ 2 • (1 : Matrix (Fin d) (Fin d) ℂ) - Xᴴ * X).det)]
    congr 1
    rw [← eval_charpoly_eq_det, ← eval_charpoly_eq_det, Matrix.charpoly_mul_comm]
  have hr := congrArg Polynomial.roots hPeq
  rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at hr

lemma hermDilation_sum_pos_rpow {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) {p : ℝ} (hp : 0 < p) :
    ((hermDilation X).charpoly.roots.map fun z : ℂ =>
        if 0 < z.re then (z.re : ℝ) ^ p else 0).sum =
      ((Xᴴ * X).charpoly.roots.map fun z : ℂ => (max z.re 0 : ℝ) ^ (p / 2)).sum := by
  let g : ℂ → ℝ := fun u => (max u.re 0 : ℝ) ^ (p / 2)
  have h1 : (((hermDilation X).charpoly.roots.map fun z : ℂ => z ^ 2).map g).sum =
      2 * ((Xᴴ * X).charpoly.roots.map g).sum := by
    rw [hermDilation_roots_sq, Multiset.map_add, Multiset.sum_add]; ring
  rw [Multiset.map_map] at h1
  have hreal : ∀ z ∈ (hermDilation X).charpoly.roots, z.im = 0 := by
    intro z hz
    rw [(hermDilation_isHermitian X).roots_charpoly_eq_eigenvalues] at hz
    rcases Multiset.mem_map.mp hz with ⟨i, _, rfl⟩; simp
  let fpos : ℂ → ℝ := fun z => if 0 < z.re then (z.re : ℝ) ^ p else 0
  have hsplit : ∀ s : Multiset ℂ, (∀ z ∈ s, z.im = 0) →
      (s.map (g ∘ fun z : ℂ => z ^ 2)).sum =
        (s.map fpos).sum + (s.map (fpos ∘ (-·))).sum := by
    intro s
    refine Multiset.induction_on s (by simp) fun z s ih hs => ?_
    have hz := hs z (Multiset.mem_cons_self z s)
    have hgz : g (z ^ 2) = fpos z + fpos (-z) := by
      dsimp only [g, fpos]
      have hsqre : (z ^ 2).re = z.re ^ 2 := by rw [sq, Complex.mul_re, hz]; ring
      rw [hsqre, max_eq_left (sq_nonneg z.re), Complex.neg_re]
      have hrpow : (z.re ^ 2 : ℝ) ^ (p / 2) = |z.re| ^ p := by
        rw [← sq_abs, show |z.re| ^ 2 = |z.re| ^ (2 : ℝ) by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
        exact (Real.rpow_mul (abs_nonneg z.re) 2 (p / 2)).symm.trans (by congr 1; ring)
      rw [hrpow]
      rcases lt_trichotomy z.re 0 with hlt | heq | hgt
      · rw [if_neg (by linarith), if_pos (by linarith), zero_add, abs_of_neg hlt]
      · rw [heq, abs_zero]
        have h0p : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
        simp [h0p]
      · rw [if_pos hgt, if_neg (by linarith), add_zero, abs_of_pos hgt]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)]
    simp only [Function.comp_apply, hgz]
    ring
  have h2 := hsplit (hermDilation X).charpoly.roots hreal
  have h3 : ((hermDilation X).charpoly.roots.map (fpos ∘ (-·))).sum =
      ((hermDilation X).charpoly.roots.map fpos).sum := by
    rw [← Multiset.map_map, hermDilation_roots_symm]
  linarith

/-- The pure nonnegative planar density `ρ_{A, B}(a, b)` for Heinävaara's integral representation. -/
noncomputable def heinaRho {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (p : ℝ × ℝ) : ℝ :=
  if p.1 = 0 ∧ p.2 = 0 then 0
  else (1 / (2 * π * (p.1 ^ 2 + p.2 ^ 2))) *
    sumAbsIm ((((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
      (p.1 : ℂ) • A - (p.2 : ℂ) • B) * ((p.2 : ℂ) • A - (p.1 : ℂ) • B)⁻¹)

lemma heinaRho_nonneg {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (p : ℝ × ℝ) :
    0 ≤ heinaRho A B p := by
  unfold heinaRho
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (sumAbsIm_nonneg _)

lemma heinaRho_rot {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (φ r θ : ℝ) :
    heinaRho A B (r * Real.cos (θ + φ), r * Real.sin (θ + φ)) =
      heinaRho ((Real.cos φ : ℂ) • A + (Real.sin φ : ℂ) • B)
        ((-(Real.sin φ) : ℂ) • A + (Real.cos φ : ℂ) • B)
        (r * Real.cos θ, r * Real.sin θ) := by
  let Aφ := (Real.cos φ : ℂ) • A + (Real.sin φ : ℂ) • B
  let Bφ := (-(Real.sin φ) : ℂ) • A + (Real.cos φ : ℂ) • B
  have hsq1 : (r * Real.cos (θ + φ)) ^ 2 + (r * Real.sin (θ + φ)) ^ 2 = r ^ 2 := by
    have := Real.cos_sq_add_sin_sq (θ + φ); nlinarith
  have hsq2 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    have := Real.cos_sq_add_sin_sq θ; nlinarith
  have hz_iff : (r * Real.cos (θ + φ) = 0 ∧ r * Real.sin (θ + φ) = 0) ↔
      (r * Real.cos θ = 0 ∧ r * Real.sin θ = 0) := by
    constructor <;> rintro ⟨h1, h2⟩
    · have hr0 : r = 0 := by nlinarith [hsq1]
      simp [hr0]
    · have hr0 : r = 0 := by nlinarith [hsq2]
      simp [hr0]
  unfold heinaRho
  by_cases h0 : r * Real.cos (θ + φ) = 0 ∧ r * Real.sin (θ + φ) = 0
  · rw [if_pos h0, if_pos (hz_iff.mp h0)]
  · rw [if_neg h0, if_neg (fun h => h0 (hz_iff.mpr h)), hsq1, hsq2]
    have hlin1 : ((r * Real.cos (θ + φ) : ℝ) : ℂ) • A + ((r * Real.sin (θ + φ) : ℝ) : ℂ) • B =
        ((r * Real.cos θ : ℝ) : ℂ) • Aφ + ((r * Real.sin θ : ℝ) : ℂ) • Bφ := by
      dsimp only [Aφ, Bφ]
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      rw [show (((r * Real.cos θ : ℝ) : ℂ) * (Real.cos φ : ℂ)) • A +
          (((r * Real.cos θ : ℝ) : ℂ) * (Real.sin φ : ℂ)) • B +
          ((((r * Real.sin θ : ℝ) : ℂ) * (-(Real.sin φ) : ℂ)) • A +
            (((r * Real.sin θ : ℝ) : ℂ) * (Real.cos φ : ℂ)) • B) =
          (((r * Real.cos θ : ℝ) : ℂ) * (Real.cos φ : ℂ) +
            ((r * Real.sin θ : ℝ) : ℂ) * (-(Real.sin φ) : ℂ)) • A +
          (((r * Real.cos θ : ℝ) : ℂ) * (Real.sin φ : ℂ) +
            ((r * Real.sin θ : ℝ) : ℂ) * (Real.cos φ : ℂ)) • B by
        rw [add_smul, add_smul]; abel]
      congr 2
      · rw [Real.cos_add]; push_cast; ring
      · rw [Real.sin_add]; push_cast; ring
    have hlin2 : ((r * Real.sin (θ + φ) : ℝ) : ℂ) • A - ((r * Real.cos (θ + φ) : ℝ) : ℂ) • B =
        ((r * Real.sin θ : ℝ) : ℂ) • Aφ - ((r * Real.cos θ : ℝ) : ℂ) • Bφ := by
      dsimp only [Aφ, Bφ]
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      have hrew : (((r * Real.sin θ : ℝ) : ℂ) * (Real.cos φ : ℂ)) • A +
          (((r * Real.sin θ : ℝ) : ℂ) * (Real.sin φ : ℂ)) • B -
          ((((r * Real.cos θ : ℝ) : ℂ) * (-(Real.sin φ) : ℂ)) • A +
            (((r * Real.cos θ : ℝ) : ℂ) * (Real.cos φ : ℂ)) • B) =
          (((r * Real.sin θ : ℝ) : ℂ) * (Real.cos φ : ℂ) -
            ((r * Real.cos θ : ℝ) : ℂ) * (-(Real.sin φ) : ℂ)) • A -
          (((r * Real.cos θ : ℝ) : ℂ) * (Real.cos φ : ℂ) -
            ((r * Real.sin θ : ℝ) : ℂ) * (Real.sin φ : ℂ)) • B := by
        rw [sub_smul, sub_smul]; abel
      rw [hrew]
      congr 2
      · rw [Real.sin_add]; push_cast; ring
      · rw [Real.cos_add]; push_cast; ring
    have hsub : ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
        ((r * Real.cos (θ + φ) : ℝ) : ℂ) • A - ((r * Real.sin (θ + φ) : ℝ) : ℂ) • B =
        ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
        ((r * Real.cos θ : ℝ) : ℂ) • Aφ - ((r * Real.sin θ : ℝ) : ℂ) • Bφ := by
      rw [sub_sub, sub_sub, hlin1]
    rw [hsub, hlin2]

/-- Helper: continuity of the adjugate of a continuous matrix-valued function. -/
private lemma continuous_matrix_adjugate {X : Type*} [TopologicalSpace X] {m : ℕ}
    {Q : X → Matrix (Fin m) (Fin m) ℂ} (hQ : Continuous Q) :
    Continuous (fun x => (Q x).adjugate) :=
  continuous_pi fun i => continuous_pi fun j => by
    have h1 : (fun x => (Q x).adjugate i j) =
        fun x => ((Q x).updateRow j (Pi.single i 1)).det := by
      funext x; exact Matrix.adjugate_apply _ _ _
    rw [h1]
    refine continuous_id.matrix_det.comp (continuous_pi fun r => continuous_pi fun c => ?_)
    by_cases hr : r = j
    · subst hr
      exact (continuous_const (y := (Pi.single i (1 : ℂ) : Fin m → ℂ) c)).congr fun x => by
        dsimp only [Matrix.updateRow, Matrix.of_apply, Function.update]
        rw [dif_pos rfl]
    · exact ((continuous_apply c).comp ((continuous_apply r).comp hQ)).congr fun x => by
        dsimp only [Matrix.updateRow, Matrix.of_apply, Function.update, Function.comp_apply]
        rw [dif_neg hr]; rfl

/-- Entrywise measurability of a complex matrix-valued map implies measurability of its determinant. -/
private lemma measurable_matrix_det {α : Type*} [MeasurableSpace α] {m : ℕ}
    {F : α → Matrix (Fin m) (Fin m) ℂ} (hF : ∀ i j : Fin m, Measurable fun x => F x i j) :
    Measurable (fun x => (F x).det) := by
  have heq : (fun x => (F x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin m, F x (σ i) i := by
    funext x
    simp only [Matrix.det_apply']
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ => hF (σ i) i)

/-- Measurability of `heinaRho A B` via `integral_log_det_pair_eq_pi_sumAbsIm` + Fubini. -/
lemma heinaRho_measurable {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hpencil : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ((b : ℂ) • A - (a : ℂ) • B).det ≠ 0) :
    Measurable (heinaRho A B) := by
  let Q : ℝ × ℝ → Matrix (Fin m) (Fin m) ℂ := fun p => (p.2 : ℂ) • A - (p.1 : ℂ) • B
  let C₂ : ℝ × ℝ → Matrix (Fin m) (Fin m) ℂ := fun p => (Q p)⁻¹
  let M : ℝ × ℝ → Matrix (Fin m) (Fin m) ℂ := fun p =>
    (((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
      (p.1 : ℂ) • A - (p.2 : ℂ) • B) * C₂ p
  have hQ_cont : Continuous Q :=
    ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const).sub
      ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_const)
  have hC₂_ent : ∀ i j : Fin m, Measurable (fun p : ℝ × ℝ => C₂ p i j) := by
    intro i j
    have heq : (fun p : ℝ × ℝ => C₂ p i j) = fun p => (Q p).det⁻¹ * (Q p).adjugate i j := by
      funext p; dsimp only [C₂]; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    rw [heq]
    exact (continuous_id.matrix_det.comp hQ_cont).measurable.inv.mul
      ((continuous_apply j).comp ((continuous_apply i).comp (continuous_matrix_adjugate hQ_cont))).measurable
  have hM_ent : ∀ i j : Fin m, Measurable (fun p : ℝ × ℝ => M p i j) := by
    intro i j
    let L : ℝ × ℝ → Matrix (Fin m) (Fin m) ℂ := fun p =>
      (((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
        (p.1 : ℂ) • A - (p.2 : ℂ) • B)
    have hL_cont : Continuous L :=
      (((Complex.continuous_ofReal.comp
        ((continuous_fst.pow 2).add (continuous_snd.pow 2))).smul continuous_const).sub
        ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_const)).sub
        ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const)
    have heq : (fun p : ℝ × ℝ => M p i j) = fun p => ∑ k : Fin m, L p i k * C₂ p k j := by
      funext p; exact Matrix.mul_apply
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun k _ =>
      (((continuous_apply k).comp ((continuous_apply i).comp hL_cont)).measurable).mul (hC₂_ent k j)
  let kern : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    Real.log (‖((q.2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - M q.1).det‖ /
      ‖((q.2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - C₂ q.1).det‖) +
    Real.log (‖((-(q.2 : ℂ)) • (1 : Matrix (Fin m) (Fin m) ℂ) - M q.1).det‖ /
      ‖((-(q.2 : ℂ)) • (1 : Matrix (Fin m) (Fin m) ℂ) - C₂ q.1).det‖)
  have hkern_meas : Measurable kern := by
    have hdet_m : ∀ (f : (ℝ × ℝ) × ℝ → Matrix (Fin m) (Fin m) ℂ),
        (∀ i j : Fin m, Measurable fun q => f q i j) → Measurable (fun q => ‖(f q).det‖) :=
      fun f hf => continuous_norm.measurable.comp (measurable_matrix_det hf)
    have h1 : ∀ i j : Fin m, Measurable (fun q : (ℝ × ℝ) × ℝ =>
        ((q.2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - M q.1) i j) := fun i j => by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((Complex.continuous_ofReal.comp continuous_snd).measurable.mul measurable_const).sub
        ((hM_ent i j).comp measurable_fst)
    have h2 : ∀ i j : Fin m, Measurable (fun q : (ℝ × ℝ) × ℝ =>
        ((q.2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - C₂ q.1) i j) := fun i j => by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((Complex.continuous_ofReal.comp continuous_snd).measurable.mul measurable_const).sub
        ((hC₂_ent i j).comp measurable_fst)
    have h3 : ∀ i j : Fin m, Measurable (fun q : (ℝ × ℝ) × ℝ =>
        ((-(q.2 : ℂ)) • (1 : Matrix (Fin m) (Fin m) ℂ) - M q.1) i j) := fun i j => by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (((Complex.continuous_ofReal.comp continuous_snd).neg).measurable.mul measurable_const).sub
        ((hM_ent i j).comp measurable_fst)
    have h4 : ∀ i j : Fin m, Measurable (fun q : (ℝ × ℝ) × ℝ =>
        ((-(q.2 : ℂ)) • (1 : Matrix (Fin m) (Fin m) ℂ) - C₂ q.1) i j) := fun i j => by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (((Complex.continuous_ofReal.comp continuous_snd).neg).measurable.mul measurable_const).sub
        ((hC₂_ent i j).comp measurable_fst)
    exact (Real.measurable_log.comp ((hdet_m _ h1).div (hdet_m _ h2))).add
      (Real.measurable_log.comp ((hdet_m _ h3).div (hdet_m _ h4)))
  have hint_meas : Measurable (fun p : ℝ × ℝ => ∫ t in Set.Ioi (0 : ℝ), kern (p, t)) :=
    (StronglyMeasurable.integral_prod_right' hkern_meas.stronglyMeasurable).measurable
  have hrew : heinaRho A B = fun p : ℝ × ℝ =>
      if p.1 = 0 ∧ p.2 = 0 then 0
      else (1 / (2 * π ^ 2 * (p.1 ^ 2 + p.2 ^ 2))) * ∫ t in Set.Ioi (0 : ℝ), kern (p, t) := by
    funext p
    unfold heinaRho
    split_ifs with h0
    · rfl
    · have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by tauto
      have hQ_det : (Q p).det ≠ 0 := hpencil p.1 p.2 hne
      have hC₂_herm : (C₂ p).IsHermitian := by
        have hQ_herm : (Q p).IsHermitian := by
          dsimp only [Q]
          rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
            hA.eq, hB.eq]
        have hQ_inv : Q p * (Q p)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv (Q p) (isUnit_iff_ne_zero.mpr hQ_det)
        have h1 : ((Q p)⁻¹)ᴴ * Q p = 1 := by
          have := congrArg Matrix.conjTranspose hQ_inv
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hQ_herm.eq] at this
          exact this
        rw [Matrix.IsHermitian]; dsimp only [C₂]
        calc ((Q p)⁻¹)ᴴ = ((Q p)⁻¹)ᴴ * 1 := (Matrix.mul_one _).symm
        _ = ((Q p)⁻¹)ᴴ * (Q p * (Q p)⁻¹) := by rw [hQ_inv]
        _ = (((Q p)⁻¹)ᴴ * Q p) * (Q p)⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = (Q p)⁻¹ := by rw [h1, Matrix.one_mul]
      have heval := (integral_log_det_pair_eq_pi_sumAbsIm (M p) (C₂ p) hC₂_herm).2
      dsimp only [kern, M, C₂, Q] at heval ⊢
      rw [heval]
      have hpi : π ≠ 0 := Real.pi_pos.ne'
      field_simp
  rw [hrew]
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0} :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq continuous_snd continuous_const) |>.measurableSet
  exact Measurable.ite hS measurable_const
    ((measurable_const.div (measurable_const.mul
      ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)))).mul hint_meas)

/-- Compact support and uniform polar bound `r² * heinaRho A B (r cos θ, r sin θ) ≤ C`. -/
lemma heinaRho_compact_support_and_bound {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hpencil : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ((b : ℂ) • A - (a : ℂ) • B).det ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ p : ℝ × ℝ, R < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) → heinaRho A B p = 0) ∧
      (∀ r : ℝ, 0 < r → ∀ θ : ℝ,
        r ^ 2 * heinaRho A B (r * Real.cos θ, r * Real.sin θ) ≤ C) := by
  let R : ℝ := (∑ i : Fin m, ∑ j : Fin m, ‖A i j‖) + (∑ i : Fin m, ∑ j : Fin m, ‖B i j‖) + 1
  have hR_pos : 0 < R := by
    have h1 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    have h2 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖B i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    dsimp only [R]; linarith
  have hsupp : ∀ p : ℝ × ℝ, R < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) → heinaRho A B p = 0 := by
    intro p hp
    let r : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    have hr_pos : 0 < r := lt_trans hR_pos hp
    have hr_sq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra h; push Not at h
      have : r = 0 := by dsimp only [r]; simp [h.1, h.2]
      linarith
    unfold heinaRho
    rw [if_neg (by tauto)]
    let Pmat : Matrix (Fin m) (Fin m) ℂ :=
      ((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
        (p.1 : ℂ) • A - (p.2 : ℂ) • B
    let Qmat : Matrix (Fin m) (Fin m) ℂ := ((p.2 : ℂ) • A - (p.1 : ℂ) • B)⁻¹
    have hP_herm : Pmat.IsHermitian := by
      dsimp only [Pmat]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_ofReal, hA.eq, hB.eq]
    have hQ_herm : Qmat.IsHermitian := by
      let S : Matrix (Fin m) (Fin m) ℂ := (p.2 : ℂ) • A - (p.1 : ℂ) • B
      have hS_herm : S.IsHermitian := by
        dsimp only [S]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
          hA.eq, hB.eq]
      have hS_inv : S * S⁻¹ = 1 :=
        Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr (hpencil p.1 p.2 hne))
      have h1 : (S⁻¹)ᴴ * S = 1 := by
        have := congrArg Matrix.conjTranspose hS_inv
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hS_herm.eq] at this; exact this
      rw [Matrix.IsHermitian]; dsimp only [Qmat]
      calc (S⁻¹)ᴴ = (S⁻¹)ᴴ * 1 := (Matrix.mul_one _).symm
      _ = (S⁻¹)ᴴ * (S * S⁻¹) := by rw [hS_inv]
      _ = ((S⁻¹)ᴴ * S) * S⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = S⁻¹ := by rw [h1, Matrix.one_mul]
    have hP_pos : ∀ v : Fin m → ℂ, v ≠ 0 → 0 < (dotProduct (star v) (Pmat *ᵥ v)).re := by
      intro v hv
      have hv2_pos : 0 < ∑ i : Fin m, ‖v i‖ ^ 2 := by
        have hex : ∃ i : Fin m, v i ≠ 0 := by
          by_contra h; push Not at h; exact hv (funext h)
        obtain ⟨i₀, hi₀⟩ := hex
        exact lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi₀))
          (Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ i₀))
      have h1_val : (dotProduct (star v) (((1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v)).re =
          ∑ i : Fin m, ‖v i‖ ^ 2 := by
        simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hquad_le : ∀ X : Matrix (Fin m) (Fin m) ℂ,
          |(dotProduct (star v) (X *ᵥ v)).re| ≤
            (∑ i : Fin m, ∑ j : Fin m, ‖X i j‖) * (∑ i : Fin m, ‖v i‖ ^ 2) := by
        intro X
        refine (Complex.abs_re_le_norm _).trans ?_
        calc
          ‖dotProduct (star v) (X *ᵥ v)‖
              = ‖∑ i : Fin m, ∑ j : Fin m, star (v i) * (X i j * v j)‖ := by
                simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          _ ≤ ∑ i : Fin m, ‖∑ j : Fin m, star (v i) * (X i j * v j)‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖star (v i) * (X i j * v j)‖ :=
                Finset.sum_le_sum fun i _ => norm_sum_le _ _
          _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖X i j‖ * (∑ k : Fin m, ‖v k‖ ^ 2) := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                rw [norm_mul, norm_mul, norm_star]
                have hvivj : ‖v i‖ * ‖v j‖ ≤ ∑ k : Fin m, ‖v k‖ ^ 2 := by
                  have h1 : ‖v i‖ ^ 2 ≤ ∑ k : Fin m, ‖v k‖ ^ 2 :=
                    Finset.single_le_sum (f := fun k : Fin m => ‖v k‖ ^ 2)
                      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
                  have h2 : ‖v j‖ ^ 2 ≤ ∑ k : Fin m, ‖v k‖ ^ 2 :=
                    Finset.single_le_sum (f := fun k : Fin m => ‖v k‖ ^ 2)
                      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
                  nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
                calc ‖v i‖ * (‖X i j‖ * ‖v j‖) = ‖X i j‖ * (‖v i‖ * ‖v j‖) := by ring
                _ ≤ ‖X i j‖ * (∑ k : Fin m, ‖v k‖ ^ 2) :=
                      mul_le_mul_of_nonneg_left hvivj (norm_nonneg _)
          _ = (∑ i : Fin m, ∑ j : Fin m, ‖X i j‖) * (∑ k : Fin m, ‖v k‖ ^ 2) := by
                simp_rw [← Finset.sum_mul]
      have hre_split : (dotProduct (star v) (Pmat *ᵥ v)).re =
          (p.1 ^ 2 + p.2 ^ 2) * (∑ i : Fin m, ‖v i‖ ^ 2) -
          p.1 * (dotProduct (star v) (A *ᵥ v)).re -
          p.2 * (dotProduct (star v) (B *ᵥ v)).re := by
        dsimp only [Pmat]
        rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          Matrix.smul_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
          dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          Complex.sub_re, Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.ofReal_re, Complex.ofReal_im, h1_val]
        ring
      have hp1_le : |p.1| ≤ r := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
      have hp2_le : |p.2| ≤ r := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
      have hA_b := hquad_le A
      have hB_b := hquad_le B
      have h1 : |p.1 * (dotProduct (star v) (A *ᵥ v)).re| ≤
          r * ((∑ i : Fin m, ∑ j : Fin m, ‖A i j‖) * (∑ k : Fin m, ‖v k‖ ^ 2)) := by
        rw [abs_mul]; exact mul_le_mul hp1_le hA_b (abs_nonneg _) hr_pos.le
      have h2 : |p.2 * (dotProduct (star v) (B *ᵥ v)).re| ≤
          r * ((∑ i : Fin m, ∑ j : Fin m, ‖B i j‖) * (∑ k : Fin m, ‖v k‖ ^ 2)) := by
        rw [abs_mul]; exact mul_le_mul hp2_le hB_b (abs_nonneg _) hr_pos.le
      have h3 : r * (∑ i : Fin m, ∑ j : Fin m, ‖A i j‖) +
          r * (∑ i : Fin m, ∑ j : Fin m, ‖B i j‖) < r ^ 2 := by
        have hlt : (∑ i : Fin m, ∑ j : Fin m, ‖A i j‖) + (∑ i : Fin m, ∑ j : Fin m, ‖B i j‖) < r := by
          dsimp only [R] at hp; linarith
        nlinarith
      rw [hre_split, ← hr_sq]
      nlinarith [le_abs_self (p.1 * (dotProduct (star v) (A *ᵥ v)).re),
        le_abs_self (p.2 * (dotProduct (star v) (B *ᵥ v)).re)]
    rw [sumAbsIm_mul_eq_zero_of_posDef_hermitian hP_herm hQ_herm hP_pos, mul_zero]
  -- Uniform bound on `r² * heinaRho A B (r cos θ, r sin θ)` for `0 < r ≤ R`
  let Qθ : ℝ → Matrix (Fin m) (Fin m) ℂ := fun θ =>
    (Real.sin θ : ℂ) • A - (Real.cos θ : ℂ) • B
  have hQθ_det : ∀ θ : ℝ, (Qθ θ).det ≠ 0 := fun θ => by
    apply hpencil (Real.cos θ) (Real.sin θ)
    by_contra h; push Not at h
    have := Real.cos_sq_add_sin_sq θ; rw [h.1, h.2] at this; norm_num at this
  have hQθ_cont : Continuous Qθ :=
    ((Complex.continuous_ofReal.comp Real.continuous_sin).smul continuous_const).sub
      ((Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const)
  have hQθinv_cont : Continuous (fun θ : ℝ => (Qθ θ)⁻¹) := by
    have heq : (fun θ : ℝ => (Qθ θ)⁻¹) = fun θ => (Qθ θ).det⁻¹ • (Qθ θ).adjugate := by
      funext θ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact ((continuous_id.matrix_det.comp hQθ_cont).inv₀ hQθ_det).smul
      (continuous_matrix_adjugate hQθ_cont)
  have hns_cont : Continuous (fun θ : ℝ => ∑ i : Fin m, ∑ j : Fin m, ‖(Qθ θ)⁻¹ i j‖) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_norm.comp ((continuous_apply j).comp ((continuous_apply i).comp hQθinv_cont))
  obtain ⟨Kinv_raw, hKinv_raw⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn hns_cont.continuousOn
  let Kinv : ℝ := max Kinv_raw 1
  have hKinv_nn : 0 ≤ Kinv := le_trans zero_le_one (le_max_right _ _)
  have hQθinv_le : ∀ θ : ℝ, ∑ i : Fin m, ∑ j : Fin m, ‖(Qθ θ)⁻¹ i j‖ ≤ Kinv := by
    intro θ
    let k : ℤ := ⌊θ / (2 * π)⌋
    let θ₀ : ℝ := θ - (k : ℝ) * (2 * π)
    have h2pi : 0 < 2 * π := by positivity
    have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) (2 * π) := by
      have h1 := Int.floor_le (θ / (2 * π))
      have h2 := Int.lt_floor_add_one (θ / (2 * π))
      constructor
      · dsimp only [θ₀, k]; nlinarith [(le_div_iff₀ h2pi).mp h1]
      · dsimp only [θ₀, k]; nlinarith [(div_lt_iff₀ h2pi).mp h2]
    have hQeq : Qθ θ = Qθ θ₀ := by
      dsimp only [Qθ, θ₀]
      have hsin : Real.sin (θ - (k : ℝ) * (2 * π)) = Real.sin θ := by
        rw [sub_eq_add_neg, show -((k : ℝ) * (2 * π)) = ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
          Real.sin_add_int_mul_two_pi]
      have hcos : Real.cos (θ - (k : ℝ) * (2 * π)) = Real.cos θ := by
        rw [sub_eq_add_neg, show -((k : ℝ) * (2 * π)) = ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
          Real.cos_add_int_mul_two_pi]
      rw [hsin, hcos]
    rw [hQeq]
    have h1 := hKinv_raw θ₀ hθ₀_mem
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
  let C : ℝ := (1 / (2 * π)) * ((m : ℝ) * (((m : ℝ) * R + R) * Kinv))
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨R, hR_pos, C, hC_nn, hsupp, ?_⟩
  intro r hr θ
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    have := Real.cos_sq_add_sin_sq θ; nlinarith
  by_cases hrR : R < r
  · have hzero := hsupp (r * Real.cos θ, r * Real.sin θ) (by rw [hsq, Real.sqrt_sq hr.le]; exact hrR)
    rw [hzero, mul_zero]; exact hC_nn
  · push Not at hrR
    unfold heinaRho
    have hne : ¬ (r * Real.cos θ = 0 ∧ r * Real.sin θ = 0) := by
      rintro ⟨h1, h2⟩; rw [h1, h2] at hsq; nlinarith
    rw [if_neg hne, hsq]
    have hcancel : r ^ 2 * (1 / (2 * π * r ^ 2)) = 1 / (2 * π) := by
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
      field_simp
    rw [← mul_assoc, hcancel]
    let L : Matrix (Fin m) (Fin m) ℂ :=
      (r : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - (Real.cos θ : ℂ) • A - (Real.sin θ : ℂ) • B
    have hmat_eq : ((((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
        ((r * Real.cos θ : ℝ) : ℂ) • A - ((r * Real.sin θ : ℝ) : ℂ) • B) *
        (((r * Real.sin θ : ℝ) : ℂ) • A - ((r * Real.cos θ : ℝ) : ℂ) • B)⁻¹) =
        L * (Qθ θ)⁻¹ := by
      have h1 : (((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
          ((r * Real.cos θ : ℝ) : ℂ) • A - ((r * Real.sin θ : ℝ) : ℂ) • B) = (r : ℂ) • L := by
        dsimp only [L]
        rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
        simp only [Complex.ofReal_mul, sq]
      have h2 : (((r * Real.sin θ : ℝ) : ℂ) • A - ((r * Real.cos θ : ℝ) : ℂ) • B) =
          (r : ℂ) • Qθ θ := by
        dsimp only [Qθ]
        rw [smul_sub, smul_smul, smul_smul]
        simp only [Complex.ofReal_mul]
      have h3 : ((r : ℂ) • Qθ θ)⁻¹ = (r : ℂ)⁻¹ • (Qθ θ)⁻¹ := by
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        have hmul : ((r : ℂ) • Qθ θ) * ((r : ℂ)⁻¹ • (Qθ θ)⁻¹) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hrC, one_smul,
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hQθ_det θ))]
        have hu : IsUnit ((r : ℂ) • Qθ θ).det := by
          rw [Matrix.det_smul, Fintype.card_fin]
          exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero m hrC) (hQθ_det θ))
        calc ((r : ℂ) • Qθ θ)⁻¹ = ((r : ℂ) • Qθ θ)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = ((r : ℂ) • Qθ θ)⁻¹ * (((r : ℂ) • Qθ θ) * ((r : ℂ)⁻¹ • (Qθ θ)⁻¹)) := by rw [hmul]
        _ = (((r : ℂ) • Qθ θ)⁻¹ * ((r : ℂ) • Qθ θ)) * ((r : ℂ)⁻¹ • (Qθ θ)⁻¹) :=
              (Matrix.mul_assoc _ _ _).symm
        _ = (r : ℂ)⁻¹ • (Qθ θ)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      rw [h1, h2, h3, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_smul]
    rw [hmat_eq]
    have hL_sum : ∑ i : Fin m, ∑ k : Fin m, ‖L i k‖ ≤ (m : ℝ) * R + R := by
      have h1sum : ∑ i : Fin m, ∑ k : Fin m, ‖((1 : Matrix (Fin m) (Fin m) ℂ) i k)‖ = (m : ℝ) := by
        have : ∀ i : Fin m, ∑ k : Fin m, ‖((1 : Matrix (Fin m) (Fin m) ℂ) i k)‖ = 1 := fun i => by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [Ne.symm hki]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        simp [this]
      calc
        ∑ i : Fin m, ∑ k : Fin m, ‖L i k‖
            ≤ ∑ i : Fin m, ∑ k : Fin m,
                (r * ‖((1 : Matrix (Fin m) (Fin m) ℂ) i k)‖ + ‖A i k‖ + ‖B i k‖) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
              dsimp only [L]
              simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
              have h1 := norm_sub_le ((r : ℂ) * (1 : Matrix (Fin m) (Fin m) ℂ) i k -
                (Real.cos θ : ℂ) * A i k) ((Real.sin θ : ℂ) * B i k)
              have h2 := norm_sub_le ((r : ℂ) * (1 : Matrix (Fin m) (Fin m) ℂ) i k)
                ((Real.cos θ : ℂ) * A i k)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr] at h2
              have hcos : |Real.cos θ| * ‖A i k‖ ≤ 1 * ‖A i k‖ :=
                mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg _)
              have hsin : |Real.sin θ| * ‖B i k‖ ≤ 1 * ‖B i k‖ :=
                mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (norm_nonneg _)
              linarith
        _ = r * (∑ i : Fin m, ∑ k : Fin m, ‖((1 : Matrix (Fin m) (Fin m) ℂ) i k)‖) +
            (∑ i : Fin m, ∑ k : Fin m, ‖A i k‖) + (∑ i : Fin m, ∑ k : Fin m, ‖B i k‖) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ R * (m : ℝ) + R := by rw [h1sum]; dsimp only [R]; nlinarith
        _ = (m : ℝ) * R + R := by ring
    have hprod_sum : ∑ i : Fin m, ∑ j : Fin m, ‖(L * (Qθ θ)⁻¹) i j‖ ≤
        ((m : ℝ) * R + R) * Kinv := by
      calc
        ∑ i : Fin m, ∑ j : Fin m, ‖(L * (Qθ θ)⁻¹) i j‖
            ≤ ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ‖L i k‖ * ‖(Qθ θ)⁻¹ k j‖ := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [Matrix.mul_apply]
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_mul _ _).le)
        _ = ∑ i : Fin m, ∑ k : Fin m, ‖L i k‖ * (∑ j : Fin m, ‖(Qθ θ)⁻¹ k j‖) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ i : Fin m, ∑ k : Fin m, ‖L i k‖ * Kinv := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact (Finset.single_le_sum
                (fun r _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ k)).trans
                (hQθinv_le θ)
        _ = (∑ i : Fin m, ∑ k : Fin m, ‖L i k‖) * Kinv := by simp_rw [← Finset.sum_mul]
        _ ≤ ((m : ℝ) * R + R) * Kinv := mul_le_mul_of_nonneg_right hL_sum hKinv_nn
    have hsum_le : sumAbsIm (L * (Qθ θ)⁻¹) ≤ (m : ℝ) * (((m : ℝ) * R + R) * Kinv) := by
      unfold sumAbsIm
      have hcard : (L * (Qθ θ)⁻¹).charpoly.roots.card = m := by
        rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have haux : ∀ s : Multiset ℂ, (∀ z ∈ s, |z.im| ≤ ((m : ℝ) * R + R) * Kinv) →
          (s.map fun z : ℂ => |z.im|).sum ≤ (s.card : ℝ) * (((m : ℝ) * R + R) * Kinv) := by
        intro s
        refine Multiset.induction_on s (by simp) fun z s ih hs => ?_
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one]
        have h1 := hs z (Multiset.mem_cons_self z s)
        have h2 := ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)
        linarith
      have hres := haux (L * (Qθ θ)⁻¹).charpoly.roots fun z hz =>
        (Complex.abs_im_le_norm z).trans ((root_norm_le_sum_entries _ hz).trans hprod_sum)
      rwa [hcard] at hres
    dsimp only [C]
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- Exact line integral of `heinaRho A B (t, s)` over `s ∈ ℝ` for non-exceptional `t ≠ 0`. -/
lemma heinaRho_line_integral {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hA_det : A.det ≠ 0)
    (hpencil : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ((b : ℂ) • A - (a : ℂ) • B).det ≠ 0)
    (hsymm : A.charpoly.roots.map (-·) = A.charpoly.roots)
    (hsgn : (A.charpoly.roots.map fun z : ℂ => if 0 < z.re then (1 : ℝ) else -1).sum = 0)
    {t : ℝ} (ht0 : t ≠ 0)
    (ht_pos : (1 - (t⁻¹ : ℂ) • A).det ≠ 0) (_ht_neg : (1 + (t⁻¹ : ℂ) • A).det ≠ 0) :
    (∫ s : ℝ, heinaRho A B (t, s)) =
      (A.charpoly.roots.map fun z : ℂ => if |t| < z.re then 1 / |t| - 1 / z.re else 0).sum := by
  have hpos_case : ∀ (A' B' : Matrix (Fin m) (Fin m) ℂ),
      A'.IsHermitian → B'.IsHermitian → A'.det ≠ 0 →
      (∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ((b : ℂ) • A' - (a : ℂ) • B').det ≠ 0) →
      (A'.charpoly.roots.map fun z : ℂ => if 0 < z.re then (1 : ℝ) else -1).sum = 0 →
      ∀ τ : ℝ, 0 < τ → (1 - (τ⁻¹ : ℂ) • A').det ≠ 0 →
      (∫ s : ℝ, heinaRho A' B' (τ, s)) =
        (A'.charpoly.roots.map fun z : ℂ => if τ < z.re then 1 / τ - 1 / z.re else 0).sum := by
    intro A' B' hA' hB' hA'_det hp' hsgn' τ hτ h1τ
    let A₁ : Matrix (Fin m) (Fin m) ℂ := (τ⁻¹ : ℂ) • A'
    let B₁ : Matrix (Fin m) (Fin m) ℂ := (τ⁻¹ : ℂ) • B'
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    have hA₁_herm : A₁.IsHermitian := by
      dsimp only [A₁]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
        show (starRingEnd ℂ) (τ⁻¹ : ℂ) = (τ⁻¹ : ℂ) by
          rw [← Complex.ofReal_inv, Complex.conj_ofReal], hA'.eq]
    have hB₁_herm : B₁.IsHermitian := by
      dsimp only [B₁]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
        show (starRingEnd ℂ) (τ⁻¹ : ℂ) = (τ⁻¹ : ℂ) by
          rw [← Complex.ofReal_inv, Complex.conj_ofReal], hB'.eq]
    have hA₁_det : A₁.det ≠ 0 := by
      dsimp only [A₁]; rw [Matrix.det_smul, Fintype.card_fin]
      exact mul_ne_zero (pow_ne_zero m (inv_ne_zero hτC)) hA'_det
    have hp₁ : ∀ u : ℝ, ((u : ℂ) • A₁ - B₁).det ≠ 0 := by
      intro u
      have hrew : (u : ℂ) • A₁ - B₁ = (τ⁻¹ : ℂ) • ((u : ℂ) • A' - (1 : ℂ) • B') := by
        dsimp only [A₁, B₁]; rw [smul_sub, smul_smul, smul_smul, mul_comm (u : ℂ), one_smul]
      rw [hrew, Matrix.det_smul, Fintype.card_fin]
      exact mul_ne_zero (pow_ne_zero m (inv_ne_zero hτC)) (hp' 1 u (Or.inl one_ne_zero))
    have hA₁_roots : A₁.charpoly.roots = A'.charpoly.roots.map ((τ⁻¹ : ℂ) * ·) :=
      charpoly_smul_roots (τ⁻¹ : ℂ) A'
    have hsgn₁ : (A₁.charpoly.roots.map fun z : ℂ => if 0 < z.re then (1 : ℝ) else -1).sum = 0 := by
      rw [hA₁_roots, Multiset.map_map]
      have hcongr : ∀ z : ℂ,
          (if 0 < ((τ⁻¹ : ℂ) * z).re then (1 : ℝ) else -1) = if 0 < z.re then 1 else -1 := by
        intro z
        have hre : ((τ⁻¹ : ℂ) * z).re = τ⁻¹ * z.re := by
          rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
        rw [hre]
        have hiff : 0 < τ⁻¹ * z.re ↔ 0 < z.re := mul_pos_iff_of_pos_left (inv_pos.mpr hτ)
        simp [hiff]
      have hmap : A'.charpoly.roots.map ((fun z : ℂ => if 0 < z.re then (1 : ℝ) else -1) ∘
            ((τ⁻¹ : ℂ) * ·)) =
          A'.charpoly.roots.map (fun z : ℂ => if 0 < z.re then (1 : ℝ) else -1) := by
        congr 1; funext z; exact hcongr z
      rw [hmap]; exact hsgn'
    have hpt : ∀ s : ℝ, heinaRho A' B' (τ, s) =
        (1 / (2 * π * τ ^ 2)) * sumAbsIm ((1 - A₁) * (((s / τ : ℝ) : ℂ) • A₁ - B₁)⁻¹) := by
      intro s
      unfold heinaRho
      rw [if_neg (by intro h; linarith [h.1])]
      have hP_det : ((s : ℂ) • A' - (τ : ℂ) • B').det ≠ 0 := hp' τ s (Or.inl hτ.ne')
      have hP_inv : ((s : ℂ) • A' - (τ : ℂ) • B') * ((s : ℂ) • A' - (τ : ℂ) • B')⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP_det)
      have hQ_eq : ((s / τ : ℝ) : ℂ) • A₁ - B₁ =
          ((τ ^ 2 : ℝ) : ℂ)⁻¹ • ((s : ℂ) • A' - (τ : ℂ) • B') := by
        dsimp only [A₁, B₁]
        rw [smul_sub, smul_smul, smul_smul, smul_smul]
        congr 2
        · push_cast; field_simp
        · push_cast; field_simp
      have hQ_inv : (((s / τ : ℝ) : ℂ) • A₁ - B₁)⁻¹ =
          ((τ ^ 2 : ℝ) : ℂ) • ((s : ℂ) • A' - (τ : ℂ) • B')⁻¹ := by
        rw [hQ_eq]
        have hτ2C : ((τ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hτ.ne')
        have hmul : (((τ ^ 2 : ℝ) : ℂ)⁻¹ • ((s : ℂ) • A' - (τ : ℂ) • B')) *
            (((τ ^ 2 : ℝ) : ℂ) • ((s : ℂ) • A' - (τ : ℂ) • B')⁻¹) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hτ2C, one_smul, hP_inv]
        have hu : IsUnit (((τ ^ 2 : ℝ) : ℂ)⁻¹ • ((s : ℂ) • A' - (τ : ℂ) • B')).det := by
          rw [Matrix.det_smul, Fintype.card_fin]
          exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero m (inv_ne_zero hτ2C)) hP_det)
        calc (((τ ^ 2 : ℝ) : ℂ)⁻¹ • ((s : ℂ) • A' - (τ : ℂ) • B'))⁻¹
            = (((τ ^ 2 : ℝ) : ℂ)⁻¹ • ((s : ℂ) • A' - (τ : ℂ) • B'))⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (((τ ^ 2 : ℝ) : ℂ)⁻¹ • ((s : ℂ) • A' - (τ : ℂ) • B'))⁻¹ *
            ((((τ ^ 2 : ℝ) : ℂ)⁻¹ • ((s : ℂ) • A' - (τ : ℂ) • B')) *
              (((τ ^ 2 : ℝ) : ℂ) • ((s : ℂ) • A' - (τ : ℂ) • B')⁻¹)) := by rw [hmul]
        _ = ((((τ ^ 2 : ℝ) : ℂ)⁻¹ • ((s : ℂ) • A' - (τ : ℂ) • B'))⁻¹ *
              (((τ ^ 2 : ℝ) : ℂ)⁻¹ • ((s : ℂ) • A' - (τ : ℂ) • B'))) *
              (((τ ^ 2 : ℝ) : ℂ) • ((s : ℂ) • A' - (τ : ℂ) • B')⁻¹) := (Matrix.mul_assoc _ _ _).symm
        _ = ((τ ^ 2 : ℝ) : ℂ) • ((s : ℂ) • A' - (τ : ℂ) • B')⁻¹ := by
              rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      have hmat_id : ((((τ ^ 2 + s ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
          (τ : ℂ) • A' - (s : ℂ) • B') * ((s : ℂ) • A' - (τ : ℂ) • B')⁻¹) =
          (((τ ^ 2 + s ^ 2) / τ ^ 2 : ℝ) : ℂ) • ((1 - A₁) * (((s / τ : ℝ) : ℂ) • A₁ - B₁)⁻¹) +
          ((s / τ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
        rw [hQ_inv, Matrix.mul_smul, smul_smul]
        have hsc : (((τ ^ 2 + s ^ 2) / τ ^ 2 : ℝ) : ℂ) * ((τ ^ 2 : ℝ) : ℂ) =
            ((τ ^ 2 + s ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1; field_simp
        rw [hsc]
        have hnum : (((τ ^ 2 + s ^ 2 : ℝ) : ℂ) • (1 - A₁) +
            ((s / τ : ℝ) : ℂ) • ((s : ℂ) • A' - (τ : ℂ) • B')) =
            ((τ ^ 2 + s ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
              (τ : ℂ) • A' - (s : ℂ) • B' := by
          dsimp only [A₁]
          rw [smul_sub, smul_smul, smul_sub, smul_smul, smul_smul]
          have hc1 : ((τ ^ 2 + s ^ 2 : ℝ) : ℂ) * (τ⁻¹ : ℂ) - ((s / τ : ℝ) : ℂ) * (s : ℂ) =
              (τ : ℂ) := by push_cast; field_simp; ring
          have hc2 : ((s / τ : ℝ) : ℂ) * (τ : ℂ) = (s : ℂ) := by push_cast; field_simp
          rw [hc2]
          have hrew : ((τ ^ 2 + s ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
              (((τ ^ 2 + s ^ 2 : ℝ) : ℂ) * (τ⁻¹ : ℂ)) • A' +
              ((((s / τ : ℝ) : ℂ) * (s : ℂ)) • A' - (s : ℂ) • B') =
              ((τ ^ 2 + s ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
              (((τ ^ 2 + s ^ 2 : ℝ) : ℂ) * (τ⁻¹ : ℂ) - ((s / τ : ℝ) : ℂ) * (s : ℂ)) • A' -
              (s : ℂ) • B' := by rw [sub_smul]; abel
          rw [hrew, hc1]
        rw [← hnum, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hP_inv]
      rw [hmat_id]
      have hshift : sumAbsIm ((((τ ^ 2 + s ^ 2) / τ ^ 2 : ℝ) : ℂ) •
            ((1 - A₁) * (((s / τ : ℝ) : ℂ) • A₁ - B₁)⁻¹) +
            ((s / τ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) =
          sumAbsIm ((((τ ^ 2 + s ^ 2) / τ ^ 2 : ℝ) : ℂ) •
            ((1 - A₁) * (((s / τ : ℝ) : ℂ) • A₁ - B₁)⁻¹)) := by
        have := sumAbsIm_sub_real_smul_one
          ((((τ ^ 2 + s ^ 2) / τ ^ 2 : ℝ) : ℂ) • ((1 - A₁) * (((s / τ : ℝ) : ℂ) • A₁ - B₁)⁻¹) +
            ((s / τ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) (s / τ)
        simpa using this.symm
      rw [hshift, sumAbsIm_smul_real, abs_of_pos (by positivity)]
      have hts : τ ^ 2 + s ^ 2 ≠ 0 := by positivity
      have hτ2 : τ ^ 2 ≠ 0 := by positivity
      have hpi : π ≠ 0 := Real.pi_pos.ne'
      field_simp
    simp_rw [hpt]
    rw [integral_const_mul]
    have hcomp := Measure.integral_comp_div
      (fun u : ℝ => sumAbsIm ((1 - A₁) * ((u : ℂ) • A₁ - B₁)⁻¹)) τ
    rw [hcomp, abs_of_pos hτ, smul_eq_mul,
      (sumAbsIm_integral_master A₁ B₁ hA₁_herm hB₁_herm hA₁_det h1τ hp₁ hsgn₁).2,
      hA₁_roots, Multiset.map_map]
    have hmul_out : 1 / (2 * π * τ ^ 2) * (τ * (2 * π *
        (A'.charpoly.roots.map ((fun z : ℂ => if 1 < z.re then 1 - 1 / z.re else 0) ∘
          ((τ⁻¹ : ℂ) * ·))).sum)) =
        τ⁻¹ * (A'.charpoly.roots.map ((fun z : ℂ => if 1 < z.re then 1 - 1 / z.re else 0) ∘
          ((τ⁻¹ : ℂ) * ·))).sum := by
      have hτ0 : τ ≠ 0 := hτ.ne'
      have hpi : π ≠ 0 := Real.pi_pos.ne'
      field_simp
    rw [hmul_out]
    have hpush : ∀ r : Multiset ℂ,
        τ⁻¹ * (r.map ((fun z : ℂ => if 1 < z.re then 1 - 1 / z.re else 0) ∘
          ((τ⁻¹ : ℂ) * ·))).sum =
        (r.map fun z : ℂ => if τ < z.re then 1 / τ - 1 / z.re else 0).sum := by
      intro r
      refine Multiset.induction_on r (by simp) fun z r ih => ?_
      simp only [Multiset.map_cons, Multiset.sum_cons, mul_add]
      rw [ih]
      congr 1
      simp only [Function.comp_apply]
      have hre : ((τ⁻¹ : ℂ) * z).re = τ⁻¹ * z.re := by
        rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      rw [hre]
      have hiff : 1 < τ⁻¹ * z.re ↔ τ < z.re := by
        rw [inv_mul_eq_div, one_lt_div hτ]
      by_cases hlt : τ < z.re
      · rw [if_pos (hiff.mpr hlt), if_pos hlt]
        have hz0 : z.re ≠ 0 := by linarith
        have hτ0 : τ ≠ 0 := hτ.ne'
        field_simp
      · rw [if_neg (fun h => hlt (hiff.mp h)), if_neg hlt, mul_zero]
    exact hpush A'.charpoly.roots
  rcases lt_or_gt_of_ne ht0 with hlt | hgt
  · have hneg_pos : 0 < -t := by linarith
    have hAneg : (-A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hA.eq]
    have hBneg : (-B).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hB.eq]
    have hAneg_det : (-A).det ≠ 0 := by
      rw [Matrix.det_neg]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hA_det
    have hpneg : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ((b : ℂ) • (-A) - (a : ℂ) • (-B)).det ≠ 0 := by
      intro a b hab
      rw [show (b : ℂ) • (-A) - (a : ℂ) • (-B) = -((b : ℂ) • A - (a : ℂ) • B) by
        rw [smul_neg, smul_neg]; abel, Matrix.det_neg]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hpencil a b hab)
    have hcp_neg : (-A).charpoly.roots = A.charpoly.roots := by
      have := charpoly_smul_roots (-1 : ℂ) A
      simpa [hsymm] using this
    have hsgn_neg : ((-A).charpoly.roots.map fun z : ℂ => if 0 < z.re then (1 : ℝ) else -1).sum = 0 := by
      rw [hcp_neg]; exact hsgn
    have h1neg : (1 - (((-t)⁻¹ : ℝ) : ℂ) • (-A)).det ≠ 0 := by
      simpa [inv_neg, neg_smul, smul_neg] using ht_pos
    have hpt_neg : ∀ s : ℝ, heinaRho A B (t, s) = heinaRho (-A) (-B) (-t, -s) := by
      intro s
      unfold heinaRho
      have hiff : (t = 0 ∧ s = 0) ↔ (-t = 0 ∧ -s = 0) := by simp
      by_cases h0 : t = 0 ∧ s = 0
      · rw [if_pos h0, if_pos (hiff.mp h0)]
      · rw [if_neg h0, if_neg (fun h => h0 (hiff.mpr h))]
        have hsq : (-t) ^ 2 + (-s) ^ 2 = t ^ 2 + s ^ 2 := by ring
        rw [hsq]
        congr 2
        have h1 : (((t ^ 2 + s ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
            ((-t : ℝ) : ℂ) • (-A) - ((-s : ℝ) : ℂ) • (-B)) =
            (((t ^ 2 + s ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
              (t : ℂ) • A - (s : ℂ) • B) := by
          simp only [Complex.ofReal_neg, neg_smul, smul_neg, neg_neg]
        have h2 : (((-s : ℝ) : ℂ) • (-A) - ((-t : ℝ) : ℂ) • (-B)) =
            (s : ℂ) • A - (t : ℂ) • B := by
          simp only [Complex.ofReal_neg, neg_smul, smul_neg, neg_neg]
        rw [h1, h2]
    have hint_neg : (∫ s : ℝ, heinaRho A B (t, s)) = ∫ s : ℝ, heinaRho (-A) (-B) (-t, s) := by
      simp_rw [hpt_neg]
      have h := Measure.integral_comp_mul_left
        (fun s : ℝ => heinaRho (-A) (-B) (-t, s)) (-1 : ℝ)
      simpa using h
    rw [hint_neg, hpos_case (-A) (-B) hAneg hBneg hAneg_det hpneg hsgn_neg (-t) hneg_pos
      (by simpa [Complex.ofReal_inv] using h1neg), hcp_neg, abs_of_neg hlt]
  · rw [abs_of_pos hgt]
    exact hpos_case A B hA hB hA_det hpencil hsgn t hgt ht_pos

/-- Elementary 1D power integral: `∫_ℝ |t|^p · 1_{|t| < α} (1/|t| - 1/α) dt = 2 α^p / (p (p + 1))`. -/
lemma integral_rpow_abs_sub_inv {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) :
    (∫ t : ℝ, |t| ^ p * (if |t| < α then 1 / |t| - 1 / α else 0)) =
      2 * α ^ p / (p * (p + 1)) := by
  let g : ℝ → ℝ := fun t => |t| ^ p * (if |t| < α then 1 / |t| - 1 / α else 0)
  have hsupp : g = (Set.Ioo (-α) α).indicator g := by
    funext t
    by_cases ht : t ∈ Set.Ioo (-α) α
    · simp [Set.indicator_of_mem ht]
    · simp only [Set.indicator_of_notMem ht, g]
      have hge : ¬ |t| < α := by
        rw [abs_lt]; exact ht
      rw [if_neg hge, mul_zero]
  change (∫ t : ℝ, g t) = _
  rw [hsupp, integral_indicator measurableSet_Ioo]
  have hsplit : (Set.Ioo (-α) α : Set ℝ) =ᵐ[volume] ((Set.Ioo (-α) 0 ∪ Set.Ioo 0 α : Set ℝ)) := by
    have hdiff : (Set.Ioo (-α) α : Set ℝ) \ ((Set.Ioo (-α) 0 : Set ℝ) ∪ Set.Ioo 0 α) ⊆ ({0} : Set ℝ) := by
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, not_or, not_and_or, not_lt] at hx
      simp only [Set.mem_singleton_iff]
      rcases hx.2.1 with h1 | h2 <;> rcases hx.2.2 with h3 | h4 <;> linarith [hx.1.1, hx.1.2]
    have hsub : (Set.Ioo (-α) 0 : Set ℝ) ∪ Set.Ioo 0 α ⊆ Set.Ioo (-α) α := by
      intro x hx; rcases hx with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    exact ae_eq_set.mpr ⟨measure_mono_null hdiff Real.volume_singleton,
      by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩
  have hg_pos : Set.EqOn g (fun t : ℝ => t ^ (p - 1) - t ^ p / α) (Set.Ioo 0 α) := by
    intro t ht
    dsimp only [g]
    rw [abs_of_pos ht.1, if_pos ht.2, mul_sub, mul_one_div, mul_one_div,
      show t ^ p / t = t ^ (p - 1) by
        rw [Real.rpow_sub ht.1, Real.rpow_one]]
  have hi_pos : IntegrableOn g (Set.Ioo 0 α) := by
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 α :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : IntervalIntegrable (fun t : ℝ => t ^ p / α) volume 0 α :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).div_const α
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hα.le).mp (h1.sub h2)).congr_fun
      hg_pos.symm measurableSet_Ioo
  have hval_pos : (∫ t in Set.Ioo (0 : ℝ) α, g t) = α ^ p / (p * (p + 1)) := by
    rw [setIntegral_congr_fun measurableSet_Ioo hg_pos, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hα.le]
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 α :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : IntervalIntegrable (fun t : ℝ => t ^ p / α) volume 0 α :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).div_const α
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_div,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 1)),
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p))]
    have hp1 : p - 1 + 1 = p := by ring
    rw [hp1, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero,
      Real.rpow_add hα, Real.rpow_one]
    have hα0 : α ≠ 0 := hα.ne'
    have hp0 : p ≠ 0 := by linarith
    have hp10 : p + 1 ≠ 0 := by linarith
    field_simp
    ring
  have heven : ∀ t : ℝ, g (-t) = g t := fun t => by dsimp only [g]; rw [abs_neg]
  have hi_neg : IntegrableOn g (Set.Ioo (-α) 0) := by
    have h1 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hα.le).mpr hi_pos).comp_mul_left
      (c := (-1 : ℝ))
    have h2 : IntervalIntegrable g volume (-α) 0 := by
      simpa [heven, div_neg, div_one] using h1.symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp h2
  have hval_neg : (∫ t in Set.Ioo (-α) (0 : ℝ), g t) = ∫ t in Set.Ioo (0 : ℝ) α, g t := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -α ≤ 0),
      ← intervalIntegral.integral_of_le hα.le]
    have h := intervalIntegral.integral_comp_neg (a := -α) (b := 0) (f := g)
    simpa [heven] using h
  rw [setIntegral_congr_set hsplit,
    setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1])
      measurableSet_Ioo hi_neg hi_pos,
    hval_neg, hval_pos]
  ring

/-- Weighted planar integral of `heinaRho A B` against `|t|^p` recovers `∑_{α > 0} α^p`. -/
lemma heinaRho_weighted_integral {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hA_det : A.det ≠ 0)
    (hpencil : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ((b : ℂ) • A - (a : ℂ) • B).det ≠ 0)
    (hsymm : A.charpoly.roots.map (-·) = A.charpoly.roots)
    (hsgn : (A.charpoly.roots.map fun z : ℂ => if 0 < z.re then (1 : ℝ) else -1).sum = 0)
    {p : ℝ} (hp : 1 ≤ p) :
    (p * (p + 1) / 2) * (∫ q : ℝ × ℝ, |q.1| ^ p * heinaRho A B q) =
      (A.charpoly.roots.map fun z : ℂ => if 0 < z.re then z.re ^ p else 0).sum := by
  obtain ⟨R, hR, C, hC, hsupp, hbound⟩ := heinaRho_compact_support_and_bound A B hA hB hpencil
  let F : ℝ × ℝ → ℝ := fun q => |q.1| ^ p * heinaRho A B q
  have hF_meas : Measurable F :=
    ((measurable_fst.abs.pow_const p)).mul (heinaRho_measurable A B hA hB hpencil)
  have hF_nn : ∀ q : ℝ × ℝ, 0 ≤ F q := fun q =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (heinaRho_nonneg A B q)
  have hF_int : Integrable F volume := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hF_nn)]
    have hpol := lintegral_comp_polarCoord_symm (fun q : ℝ × ℝ => ENNReal.ofReal (F q))
    rw [← hpol]
    have hpt : ∀ q ∈ polarCoord.target,
        ENNReal.ofReal q.1 * ENNReal.ofReal (F (polarCoord.symm q)) ≤
        (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-π) π).indicator
          (fun _ => ENNReal.ofReal (R ^ (p - 1) * C)) q := by
      intro q hq
      have hr : 0 < q.1 := hq.1.out
      have hθ : q.2 ∈ Set.Ioo (-π) π := hq.2
      rw [← ENNReal.ofReal_mul hr.le]
      have hsymm_q : polarCoord.symm q = (q.1 * Real.cos q.2, q.1 * Real.sin q.2) := rfl
      rw [hsymm_q]
      by_cases hrR : q.1 ≤ R
      · have hmem : q ∈ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-π) π := ⟨⟨hr, hrR⟩, hθ⟩
        rw [Set.indicator_of_mem hmem]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [F]
        have hcos : |q.1 * Real.cos q.2| ≤ q.1 := by
          rw [abs_mul, abs_of_pos hr]
          calc q.1 * |Real.cos q.2| ≤ q.1 * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hr.le
          _ = q.1 := mul_one _
        have hrp : |q.1 * Real.cos q.2| ^ p ≤ q.1 ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) hcos (by linarith)
        have h1 : q.1 * (|q.1 * Real.cos q.2| ^ p *
              heinaRho A B (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) ≤
            q.1 * (q.1 ^ p * heinaRho A B (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrp (heinaRho_nonneg _ _ _)) hr.le
        have hrew : q.1 * (q.1 ^ p *
              heinaRho A B (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) =
            q.1 ^ (p - 1) *
              (q.1 ^ 2 * heinaRho A B (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) := by
          have hpow : q.1 * q.1 ^ p = q.1 ^ (p - 1) * q.1 ^ 2 := by
            rw [show q.1 ^ 2 = q.1 ^ (2 : ℝ) by
                rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
              ← Real.rpow_add hr, mul_comm q.1 (q.1 ^ p), ← Real.rpow_add_one hr.ne']
            congr 1; ring
          rw [← mul_assoc, hpow, mul_assoc]
        rw [hrew] at h1
        exact h1.trans (mul_le_mul (Real.rpow_le_rpow hr.le hrR (by linarith))
          (hbound q.1 hr q.2) (mul_nonneg (sq_nonneg _) (heinaRho_nonneg _ _ _))
          (Real.rpow_nonneg hR.le _))
      · push Not at hrR
        have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
          have := Real.cos_sq_add_sin_sq q.2; nlinarith
        have hz : heinaRho A B (q.1 * Real.cos q.2, q.1 * Real.sin q.2) = 0 :=
          hsupp _ (by rw [hsq, Real.sqrt_sq hr.le]; exact hrR)
        dsimp only [F]; rw [hz, mul_zero, mul_zero, ENNReal.ofReal_zero]
        exact bot_le
    have hfin_box : (volume.restrict polarCoord.target) (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-π) π) < ⊤ := by
      refine lt_of_le_of_lt (Measure.restrict_apply_le _ _) ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp [Real.volume_Ioc]) (by simp [Real.volume_Ioo])
    exact lt_of_le_of_lt (setLIntegral_mono_ae' (measurableSet_Ioi.prod measurableSet_Ioo)
      (ae_of_all _ hpt)) (by
      rw [lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo), setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_box)
  rw [Measure.volume_eq_prod, integral_prod F (by rwa [← Measure.volume_eq_prod])]
  let bad : Set ℝ :=
    {0} ∪ (fun z : ℂ => z.re) '' (A.charpoly.roots.toFinset : Set ℂ) ∪
          (fun z : ℂ => -z.re) '' (A.charpoly.roots.toFinset : Set ℂ)
  have hbad : volume bad = 0 := by
    have hfin : bad.Finite :=
      ((Set.finite_singleton 0).union ((Finset.finite_toSet _).image _)).union
        ((Finset.finite_toSet _).image _)
    exact hfin.measure_zero volume
  have hae_t : (fun t : ℝ => ∫ s : ℝ, F (t, s)) =ᵐ[volume]
      fun t : ℝ => (A.charpoly.roots.map fun z : ℂ =>
        |t| ^ p * (if |t| < z.re then 1 / |t| - 1 / z.re else 0)).sum := by
    filter_upwards [compl_mem_ae_iff.mpr hbad] with t ht
    have ht0 : t ≠ 0 := fun h => ht (Or.inl (Or.inl h))
    have hdet_pos : (1 - (t⁻¹ : ℂ) • A).det ≠ 0 := by
      intro h0
      have hmat : 1 - (t⁻¹ : ℂ) • A = (t⁻¹ : ℂ) • ((t : ℂ) • 1 - A) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht0), one_smul]
      rw [hmat, Matrix.det_smul, Fintype.card_fin] at h0
      have hdet0 : ((t : ℂ) • 1 - A).det = 0 :=
        (mul_eq_zero.mp h0).resolve_left (pow_ne_zero m (inv_ne_zero (Complex.ofReal_ne_zero.mpr ht0)))
      rw [det_sub_eq_prod_roots] at hdet0
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hdet0) with ⟨z, hz, hzeq⟩
      apply ht; left; right
      exact ⟨z, Multiset.mem_toFinset.mpr hz, by have := congrArg Complex.re hzeq; simp at this; linarith⟩
    have hdet_neg : (1 + (t⁻¹ : ℂ) • A).det ≠ 0 := by
      intro h0
      have hmat : 1 + (t⁻¹ : ℂ) • A = (-((t⁻¹ : ℂ))) • ((-(t : ℂ)) • 1 - A) := by
        rw [smul_sub, smul_smul, neg_mul_neg, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht0),
          one_smul, neg_smul, sub_neg_eq_add]
      rw [hmat, Matrix.det_smul, Fintype.card_fin] at h0
      have hdet0 : ((-(t : ℂ)) • 1 - A).det = 0 :=
        (mul_eq_zero.mp h0).resolve_left
          (pow_ne_zero m (neg_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr ht0))))
      rw [det_sub_eq_prod_roots] at hdet0
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hdet0) with ⟨z, hz, hzeq⟩
      apply ht; right
      exact ⟨z, Multiset.mem_toFinset.mpr hz, by have := congrArg Complex.re hzeq; simp at this; linarith⟩
    dsimp only [F]
    rw [integral_const_mul, heinaRho_line_integral A B hA hB hA_det hpencil hsymm hsgn ht0 hdet_pos hdet_neg]
    have hmul_sum : ∀ r : Multiset ℂ,
        |t| ^ p * (r.map fun z : ℂ => if |t| < z.re then 1 / |t| - 1 / z.re else 0).sum =
        (r.map fun z : ℂ => |t| ^ p * (if |t| < z.re then 1 / |t| - 1 / z.re else 0)).sum := by
      intro r
      refine Multiset.induction_on r (by simp) fun z r ih => ?_
      simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, ih]
    exact hmul_sum A.charpoly.roots
  rw [integral_congr_ae hae_t]
  have hterm_int : ∀ z : ℂ, Integrable (fun t : ℝ =>
      |t| ^ p * (if |t| < z.re then 1 / |t| - 1 / z.re else 0)) volume := by
    intro z
    by_cases hz : 0 < z.re
    · let g : ℝ → ℝ := fun t => |t| ^ p * (if |t| < z.re then 1 / |t| - 1 / z.re else 0)
      have hsupp : g = (Set.Ioo (-z.re) z.re).indicator g := by
        funext t
        by_cases ht : t ∈ Set.Ioo (-z.re) z.re
        · simp [Set.indicator_of_mem ht]
        · simp only [Set.indicator_of_notMem ht, g]
          rw [if_neg (by rw [abs_lt]; exact ht), mul_zero]
      rw [show (fun t : ℝ => |t| ^ p * (if |t| < z.re then 1 / |t| - 1 / z.re else 0)) =
          (Set.Ioo (-z.re) z.re).indicator g from hsupp,
        integrable_indicator_iff measurableSet_Ioo]
      have hmeas : Measurable g :=
        (measurable_id.abs.pow_const p).mul
          (Measurable.ite (measurableSet_lt measurable_id.abs measurable_const)
            ((measurable_const.div measurable_id.abs).sub measurable_const) measurable_const)
      refine (integrableOn_const (C := z.re ^ (p - 1)) (hs := measure_Ioo_lt_top.ne)).mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        compl_mem_ae_iff.mpr (le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp : volume ({0} : Set ℝ) ≤ 0)) bot_le)]
        with t ht ht0
      have ht_abs : 0 < |t| := abs_pos.mpr (by simpa using ht0)
      have ht_lt : |t| < z.re := abs_lt.mpr ht
      rw [Real.norm_eq_abs]
      dsimp only [g]
      rw [if_pos ht_lt]
      have hnn : 0 ≤ |t| ^ p * (1 / |t| - 1 / z.re) :=
        mul_nonneg (Real.rpow_nonneg ht_abs.le _)
          (sub_nonneg.mpr (one_div_le_one_div_of_le ht_abs ht_lt.le))
      rw [abs_of_nonneg hnn]
      calc |t| ^ p * (1 / |t| - 1 / z.re)
          ≤ |t| ^ p * (1 / |t|) :=
            mul_le_mul_of_nonneg_left (by linarith [div_pos one_pos hz]) (Real.rpow_nonneg ht_abs.le _)
        _ = |t| ^ (p - 1) := by rw [mul_one_div, Real.rpow_sub ht_abs, Real.rpow_one]
        _ ≤ z.re ^ (p - 1) := Real.rpow_le_rpow ht_abs.le ht_lt.le (by linarith)
    · have hzero : (fun t : ℝ => |t| ^ p *
          (if |t| < z.re then 1 / |t| - 1 / z.re else 0)) = 0 := by
        funext t
        have : ¬ |t| < z.re := by linarith [abs_nonneg t]
        simp [this]
      rw [hzero]; exact integrable_zero _ _ _
  have hri : ∀ s : Multiset ℂ, Integrable (fun t : ℝ =>
      (s.map fun z : ℂ => |t| ^ p * (if |t| < z.re then 1 / |t| - 1 / z.re else 0)).sum) volume := by
    intro s
    refine Multiset.induction_on s (by simp) fun z s ih => ?_
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hterm_int z).add ih
  have hswap : ∀ s : Multiset ℂ,
      (p * (p + 1) / 2) * (∫ t : ℝ, (s.map fun z : ℂ =>
        |t| ^ p * (if |t| < z.re then 1 / |t| - 1 / z.re else 0)).sum) =
      (s.map fun z : ℂ => if 0 < z.re then z.re ^ p else 0).sum := by
    intro s
    refine Multiset.induction_on s (by simp) fun z s ih => ?_
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [integral_add (hterm_int z) (hri s), mul_add, ih]
    congr 1
    by_cases hz : 0 < z.re
    · rw [if_pos hz, integral_rpow_abs_sub_inv hz hp]
      have hp0 : p ≠ 0 := by linarith
      have hp1 : p + 1 ≠ 0 := by linarith
      field_simp
    · rw [if_neg hz]
      have hzero : (fun t : ℝ => |t| ^ p *
          (if |t| < z.re then 1 / |t| - 1 / z.re else 0)) = 0 := by
        funext t; have : ¬ |t| < z.re := by linarith [abs_nonneg t]
        simp [this]
      rw [hzero]; simp
  exact hswap A.charpoly.roots

/-- Heinävaara's pure-density polar projection theorem for non-singular finite complex matrices. -/
lemma finite_nonsingular_polar_rep {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℂ)
    (hpencil : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ((b : ℂ) • M - (a : ℂ) • N).det ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ w : ℝ → ℝ, (∀ θ : ℝ, 0 ≤ w θ) ∧ IntegrableOn w (Set.Ioo (-π) π) ∧
      ∀ x y : ℝ,
        ((((x : ℂ) • M + (y : ℂ) • N)ᴴ * ((x : ℂ) • M + (y : ℂ) • N)).charpoly.roots.map
          fun z : ℂ => (max z.re 0 : ℝ) ^ (p / 2)).sum =
        ∫ θ in Set.Ioo (-π) π, |x * Real.cos θ + y * Real.sin θ| ^ p * w θ := by
  let A : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := hermDilation M
  let B : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := hermDilation N
  have hA : A.IsHermitian := hermDilation_isHermitian M
  have hB : B.IsHermitian := hermDilation_isHermitian N
  have hpencilAB : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ((b : ℂ) • A - (a : ℂ) • B).det ≠ 0 := by
    intro a b hab
    have hlin : (b : ℂ) • A - (a : ℂ) • B = hermDilation ((b : ℂ) • M - (a : ℂ) • N) := by
      simpa [sub_eq_add_neg, neg_smul] using hermDilation_real_linear b (-a) M N
    rw [hlin]
    exact hermDilation_det_ne_zero (hpencil a b hab)
  obtain ⟨R, hR, C, hC, hsupp, hbound⟩ := heinaRho_compact_support_and_bound A B hA hB hpencilAB
  let K : ℝ × ℝ → ℝ := fun q =>
    (p * (p + 1) / 2) * q.1 ^ (p + 1) * heinaRho A B (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
  let w : ℝ → ℝ := fun θ => ∫ r in Set.Ioi (0 : ℝ), K (r, θ)
  have hK_nn : ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ K q := fun q hq =>
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hq _)) (heinaRho_nonneg A B _)
  have hK_meas : Measurable K := by
    have hrho := heinaRho_measurable A B hA hB hpencilAB
    have hpol : Measurable (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) :=
      (measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
        (measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd))
    exact ((measurable_const.mul (measurable_fst.pow_const (p + 1))).mul (hrho.comp hpol))
  have hK_le : ∀ r ∈ Set.Ioi (0 : ℝ), ∀ θ : ℝ,
      K (r, θ) ≤ (Set.Ioc (0 : ℝ) R).indicator
        (fun _ => (p * (p + 1) / 2) * R ^ (p - 1) * C) r := by
    intro r hr θ
    have hr0 : 0 < r := hr.out
    by_cases hrR : r ≤ R
    · have hmem : r ∈ Set.Ioc (0 : ℝ) R := ⟨hr0, hrR⟩
      rw [Set.indicator_of_mem hmem]
      dsimp only [K]
      have hpow : r ^ (p + 1) = r ^ (p - 1) * r ^ 2 := by
        rw [show r ^ 2 = r ^ (2 : ℝ) by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
          ← Real.rpow_add hr0]
        congr 1; ring
      rw [hpow, mul_assoc, mul_assoc, mul_assoc (p * (p + 1) / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ p * (p + 1) / 2)
      exact mul_le_mul (Real.rpow_le_rpow hr0.le hrR (by linarith)) (hbound r hr0 θ)
        (mul_nonneg (sq_nonneg _) (heinaRho_nonneg _ _ _)) (Real.rpow_nonneg hR.le _)
    · push Not at hrR
      rw [Set.indicator_of_notMem (fun h => by linarith [h.2])]
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        have := Real.cos_sq_add_sin_sq θ; nlinarith
      have hz := hsupp (r * Real.cos θ, r * Real.sin θ) (by rw [hsq, Real.sqrt_sq hr0.le]; exact hrR)
      dsimp only [K]; rw [hz, mul_zero]
  have hK_int : Integrable K
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-π) π))) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    have hae_nn : ∀ᵐ q ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-π) π))),
        0 ≤ K q := by
      rw [Measure.prod_restrict]
      exact (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)).mono fun q hq =>
        hK_nn q hq.1.le
    rw [hasFiniteIntegral_iff_ofReal hae_nn]
    let Bconst : ℝ := (p * (p + 1) / 2) * R ^ (p - 1) * C
    rw [lintegral_prod _ (Measurable.ennreal_ofReal hK_meas).aemeasurable]
    have hslice : ∀ r ∈ Set.Ioi (0 : ℝ),
        (∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal (K (r, θ))) ≤
        (Set.Ioc (0 : ℝ) R).indicator (fun _ => ENNReal.ofReal Bconst * volume (Set.Ioo (-π) π)) r := by
      intro r hr
      by_cases hrR : r ≤ R
      · have hmem : r ∈ Set.Ioc (0 : ℝ) R := ⟨hr.out, hrR⟩
        rw [Set.indicator_of_mem hmem]
        calc ∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal (K (r, θ))
            ≤ ∫⁻ _θ in Set.Ioo (-π) π, ENNReal.ofReal Bconst :=
              setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun θ _ => by
                have hle := hK_le r hr θ
                rw [Set.indicator_of_mem hmem] at hle
                exact ENNReal.ofReal_le_ofReal hle)
          _ = ENNReal.ofReal Bconst * volume (Set.Ioo (-π) π) := setLIntegral_const _ _
      · push Not at hrR
        rw [Set.indicator_of_notMem (fun h => by linarith [h.2])]
        have h0 : ∀ θ, ENNReal.ofReal (K (r, θ)) = 0 := fun θ => by
          have := hK_le r hr θ
          rw [Set.indicator_of_notMem (fun h => by linarith [h.2])] at this
          rw [le_antisymm this (hK_nn (r, θ) hr.out.le), ENNReal.ofReal_zero]
        simp [h0]
    calc ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal (K (r, θ))
        ≤ ∫⁻ r in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) R).indicator
            (fun _ => ENNReal.ofReal Bconst * volume (Set.Ioo (-π) π)) r :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hslice)
      _ ≤ ∫⁻ r : ℝ, (Set.Ioc (0 : ℝ) R).indicator
            (fun _ => ENNReal.ofReal Bconst * volume (Set.Ioo (-π) π)) r :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal Bconst * volume (Set.Ioo (-π) π) * volume (Set.Ioc (0 : ℝ) R) := by
          rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioo]))
          (by simp [Real.volume_Ioc])
  have hw_nn : ∀ θ : ℝ, 0 ≤ w θ := fun θ =>
    setIntegral_nonneg measurableSet_Ioi fun r hr => hK_nn (r, θ) hr.out.le
  have hw_int : IntegrableOn w (Set.Ioo (-π) π) := hK_int.integral_prod_right
  refine ⟨w, hw_nn, hw_int, ?_⟩
  -- First prove the identity for all unit vectors `(x, y) = (cos φ, sin φ)`
  have hunit : ∀ φ : ℝ,
      ((((Real.cos φ : ℂ) • M + (Real.sin φ : ℂ) • N)ᴴ *
        ((Real.cos φ : ℂ) • M + (Real.sin φ : ℂ) • N)).charpoly.roots.map
          fun z : ℂ => (max z.re 0 : ℝ) ^ (p / 2)).sum =
      ∫ θ in Set.Ioo (-π) π, |Real.cos φ * Real.cos θ + Real.sin φ * Real.sin θ| ^ p * w θ := by
    intro φ
    let Mφ : Matrix (Fin d) (Fin d) ℂ := (Real.cos φ : ℂ) • M + (Real.sin φ : ℂ) • N
    let Nφ : Matrix (Fin d) (Fin d) ℂ := (-(Real.sin φ) : ℂ) • M + (Real.cos φ : ℂ) • N
    let Aφ : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := (Real.cos φ : ℂ) • A + (Real.sin φ : ℂ) • B
    let Bφ : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := (-(Real.sin φ) : ℂ) • A + (Real.cos φ : ℂ) • B
    have hAφ_eq : Aφ = hermDilation Mφ := hermDilation_real_linear (Real.cos φ) (Real.sin φ) M N
    have hBφ_eq : Bφ = hermDilation Nφ := by
      simpa [Bφ, Nφ, Complex.ofReal_neg] using hermDilation_real_linear (-Real.sin φ) (Real.cos φ) M N
    have hMφ_det : Mφ.det ≠ 0 := by
      have := hpencil (-Real.sin φ) (Real.cos φ) (by
        by_contra h; push Not at h
        have := Real.cos_sq_add_sin_sq φ; rw [h.2, neg_eq_zero.mp h.1] at this; norm_num at this)
      simpa [Mφ, sub_neg_eq_add] using this
    have hpencil_φ : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ((b : ℂ) • Aφ - (a : ℂ) • Bφ).det ≠ 0 := by
      intro a b hab
      have hlin : (b : ℂ) • Aφ - (a : ℂ) • Bφ =
          ((b * Real.cos φ + a * Real.sin φ : ℝ) : ℂ) • A -
          ((a * Real.cos φ - b * Real.sin φ : ℝ) : ℂ) • B := by
        dsimp only [Aφ, Bφ]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have hrew : ((b : ℂ) * (Real.cos φ : ℂ)) • A + ((b : ℂ) * (Real.sin φ : ℂ)) • B -
            (((a : ℂ) * (-(Real.sin φ) : ℂ)) • A + ((a : ℂ) * (Real.cos φ : ℂ)) • B) =
            ((b : ℂ) * (Real.cos φ : ℂ) - (a : ℂ) * (-(Real.sin φ) : ℂ)) • A -
            ((a : ℂ) * (Real.cos φ : ℂ) - (b : ℂ) * (Real.sin φ : ℂ)) • B := by
          rw [sub_smul, sub_smul]; abel
        rw [hrew]; congr 2 <;> (push_cast; ring)
      rw [hlin]
      apply hpencilAB (a * Real.cos φ - b * Real.sin φ) (b * Real.cos φ + a * Real.sin φ)
      by_contra h; push Not at h
      have hsq : (a * Real.cos φ - b * Real.sin φ) ^ 2 + (b * Real.cos φ + a * Real.sin φ) ^ 2 =
          a ^ 2 + b ^ 2 := by
        have := Real.cos_sq_add_sin_sq φ; nlinarith
      rw [h.1, h.2] at hsq
      rcases hab with ha | hb
      · nlinarith [sq_pos_of_ne_zero ha]
      · nlinarith [sq_pos_of_ne_zero hb]
    have hAφ_herm : Aφ.IsHermitian := by rw [hAφ_eq]; exact hermDilation_isHermitian Mφ
    have hBφ_herm : Bφ.IsHermitian := by rw [hBφ_eq]; exact hermDilation_isHermitian Nφ
    have hAφ_det : Aφ.det ≠ 0 := by rw [hAφ_eq]; exact hermDilation_det_ne_zero hMφ_det
    have hAφ_symm : Aφ.charpoly.roots.map (-·) = Aφ.charpoly.roots := by
      rw [hAφ_eq]; exact hermDilation_roots_symm Mφ
    have hAφ_sgn : (Aφ.charpoly.roots.map fun z : ℂ => if 0 < z.re then (1 : ℝ) else -1).sum = 0 := by
      rw [hAφ_eq]; exact hermDilation_roots_sgn_sum_zero hMφ_det
    -- Relate LHS to the weighted planar integral of `heinaRho Aφ Bφ`
    rw [← hermDilation_sum_pos_rpow Mφ (by linarith : 0 < p), ← hAφ_eq,
      ← heinaRho_weighted_integral Aφ Bφ hAφ_herm hBφ_herm hAφ_det hpencil_φ hAφ_symm hAφ_sgn hp]
    -- Convert `∫ q : ℝ × ℝ, |q.1|^p * heinaRho Aφ Bφ q` to polar coordinates via `integral_comp_polarCoord_symm`
    rw [← integral_comp_polarCoord_symm (fun q : ℝ × ℝ => |q.1| ^ p * heinaRho Aφ Bφ q)]
    rw [show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π from rfl,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    -- Rewrite integrand as `|cos θ|^p * K (r, θ + φ)` on `Ioi 0 × Ioo (-π) π`
    have hpolar_eq : ∀ q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
        (p * (p + 1) / 2) * (q.1 • (|(polarCoord.symm q).1| ^ p *
          heinaRho Aφ Bφ (polarCoord.symm q))) =
        |Real.cos q.2| ^ p * K (q.1, q.2 + φ) := by
      intro q hq
      have hr : 0 < q.1 := hq.1.out
      have hsymm_q : polarCoord.symm q = (q.1 * Real.cos q.2, q.1 * Real.sin q.2) := rfl
      rw [hsymm_q]
      dsimp only [K]
      rw [smul_eq_mul, abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _),
        ← heinaRho_rot A B φ q.1 q.2]
      have hpow : q.1 * q.1 ^ p = q.1 ^ (p + 1) := by
        rw [Real.rpow_add hr, Real.rpow_one]; ring
      calc (p * (p + 1) / 2) * (q.1 * (q.1 ^ p * |Real.cos q.2| ^ p *
            heinaRho A B (q.1 * Real.cos (q.2 + φ), q.1 * Real.sin (q.2 + φ))))
          = |Real.cos q.2| ^ p * ((p * (p + 1) / 2) * (q.1 * q.1 ^ p) *
            heinaRho A B (q.1 * Real.cos (q.2 + φ), q.1 * Real.sin (q.2 + φ))) := by ring
        _ = |Real.cos q.2| ^ p * ((p * (p + 1) / 2) * q.1 ^ (p + 1) *
            heinaRho A B (q.1 * Real.cos (q.2 + φ), q.1 * Real.sin (q.2 + φ))) := by rw [hpow]
    rw [← integral_const_mul]
    have hae_pol : ∀ᵐ q ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-π) π))),
        (p * (p + 1) / 2) * (q.1 • (|(polarCoord.symm q).1| ^ p *
          heinaRho Aφ Bφ (polarCoord.symm q))) =
        |Real.cos q.2| ^ p * K (q.1, q.2 + φ) := by
      rw [Measure.prod_restrict]
      exact (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)).mono hpolar_eq
    rw [integral_congr_ae hae_pol]
    -- Fubini on `Ioi 0 × Ioo (-π) π` using `K (r, θ + φ)` integrability
    have hKφ_int : Integrable (fun q : ℝ × ℝ => |Real.cos q.2| ^ p * K (q.1, q.2 + φ))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-π) π))) := by
      have hm : Measurable (fun q : ℝ × ℝ => |Real.cos q.2| ^ p * K (q.1, q.2 + φ)) :=
        ((Real.continuous_cos.measurable.comp measurable_snd).abs.pow_const p).mul
          (hK_meas.comp (measurable_fst.prodMk (measurable_snd.add measurable_const)))
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      have hae_nnφ : ∀ᵐ q ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-π) π))),
          0 ≤ |Real.cos q.2| ^ p * K (q.1, q.2 + φ) := by
        rw [Measure.prod_restrict]
        exact (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)).mono fun q hq =>
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hK_nn _ hq.1.le)
      rw [hasFiniteIntegral_iff_ofReal hae_nnφ]
      rw [lintegral_prod _ (Measurable.ennreal_ofReal hm).aemeasurable]
      let Bconst : ℝ := (p * (p + 1) / 2) * R ^ (p - 1) * C
      have hslice : ∀ r ∈ Set.Ioi (0 : ℝ),
          (∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal (|Real.cos θ| ^ p * K (r, θ + φ))) ≤
          (Set.Ioc (0 : ℝ) R).indicator (fun _ => ENNReal.ofReal Bconst * volume (Set.Ioo (-π) π)) r := by
        intro r hr
        by_cases hrR : r ≤ R
        · have hmem : r ∈ Set.Ioc (0 : ℝ) R := ⟨hr.out, hrR⟩
          rw [Set.indicator_of_mem hmem]
          calc ∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal (|Real.cos θ| ^ p * K (r, θ + φ))
              ≤ ∫⁻ _θ in Set.Ioo (-π) π, ENNReal.ofReal Bconst :=
                setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun θ _ => by
                  apply ENNReal.ofReal_le_ofReal
                  have hc1 : |Real.cos θ| ^ p ≤ 1 := by
                    calc |Real.cos θ| ^ p ≤ (1 : ℝ) ^ p :=
                          Real.rpow_le_rpow (abs_nonneg _) (Real.abs_cos_le_one θ) (by linarith)
                    _ = 1 := Real.one_rpow p
                  have hKle : K (r, θ + φ) ≤ Bconst := by
                    have h1 := hK_le r hr (θ + φ)
                    rw [Set.indicator_of_mem hmem] at h1
                    exact h1
                  exact (mul_le_mul_of_nonneg_right hc1 (hK_nn _ hr.out.le)).trans
                    (by rw [one_mul]; exact hKle))
            _ = ENNReal.ofReal Bconst * volume (Set.Ioo (-π) π) := setLIntegral_const _ _
        · push Not at hrR
          rw [Set.indicator_of_notMem (fun h => by linarith [h.2])]
          have h0 : ∀ θ, ENNReal.ofReal (|Real.cos θ| ^ p * K (r, θ + φ)) = 0 := fun θ => by
            have := hK_le r hr (θ + φ)
            rw [Set.indicator_of_notMem (fun h => by linarith [h.2])] at this
            rw [le_antisymm this (hK_nn _ hr.out.le), mul_zero, ENNReal.ofReal_zero]
          simp [h0]
      calc ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (-π) π,
              ENNReal.ofReal (|Real.cos θ| ^ p * K (r, θ + φ))
          ≤ ∫⁻ r in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) R).indicator
              (fun _ => ENNReal.ofReal Bconst * volume (Set.Ioo (-π) π)) r :=
            setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hslice)
        _ ≤ ∫⁻ r : ℝ, (Set.Ioc (0 : ℝ) R).indicator
              (fun _ => ENNReal.ofReal Bconst * volume (Set.Ioo (-π) π)) r :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal Bconst * volume (Set.Ioo (-π) π) * volume (Set.Ioc (0 : ℝ) R) := by
            rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioo]))
            (by simp [Real.volume_Ioc])
    rw [integral_prod_symm _ hKφ_int]
    simp_rw [integral_const_mul]
    -- Shift `θ ↦ θ + φ` using `2π`-periodicity of `θ ↦ |cos(θ - φ)|^p * w θ`!
    let G : ℝ → ℝ := fun θ => |Real.cos (θ - φ)| ^ p * w θ
    have hG_per : Function.Periodic G (2 * π) := by
      intro θ
      dsimp only [G, w, K]
      have h1 : Real.cos (θ + 2 * π - φ) = Real.cos (θ - φ) := by
        rw [show θ + 2 * π - φ = (θ - φ) + 2 * π by ring, Real.cos_add_two_pi]
      have h2 : ∀ r : ℝ, (r * Real.cos (θ + 2 * π), r * Real.sin (θ + 2 * π)) =
          (r * Real.cos θ, r * Real.sin θ) := fun r => by
        rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
      simp_rw [h1, h2]
    have hshift : (∫ θ in Set.Ioo (-π) π, |Real.cos θ| ^ p * w (θ + φ)) =
        ∫ θ in Set.Ioo (-π) π, G θ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
      have h1 : (∫ θ in (-π)..π, |Real.cos θ| ^ p * w (θ + φ)) =
          ∫ θ in (-π + φ)..(π + φ), G θ := by
        have := intervalIntegral.integral_comp_add_right (f := G) (a := -π) (b := π) φ
        simpa [G, add_sub_cancel_right] using this
      rw [h1]
      have h2 := hG_per.intervalIntegral_add_eq (-π + φ) (-π)
      have ha : -π + φ + 2 * π = π + φ := by ring
      have hb : -π + 2 * π = π := by ring
      rwa [ha, hb] at h2
    rw [show (∫ θ in Set.Ioo (-π) π, |Real.cos θ| ^ p *
          ∫ r in Set.Ioi (0 : ℝ), K (r, θ + φ)) =
        ∫ θ in Set.Ioo (-π) π, |Real.cos θ| ^ p * w (θ + φ) from rfl, hshift]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    dsimp only [G]
    rw [Real.cos_sub, mul_comm (Real.cos θ) (Real.cos φ), mul_comm (Real.sin θ) (Real.sin φ)]
  -- Extend from unit vectors to all `(x, y) ∈ ℝ²` by degree-`p` homogeneity!
  intro x y
  by_cases hxy : x = 0 ∧ y = 0
  · rcases hxy with ⟨rfl, rfl⟩
    simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.conjTranspose_zero,
      zero_mul, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), integral_zero]
    have hroots0 : (0 : Matrix (Fin d) (Fin d) ℂ).charpoly.roots = Multiset.replicate d (0 : ℂ) := by
      have h := charpoly_smul_roots (0 : ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)
      rw [zero_smul] at h
      have hcard : (1 : Matrix (Fin d) (Fin d) ℂ).charpoly.roots.card = d := by
        rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      rw [h, show ((1 : Matrix (Fin d) (Fin d) ℂ).charpoly.roots.map ((0 : ℂ) * ·)) =
          Multiset.replicate d 0 by
        simp [Multiset.map_const', hcard]]
    rw [hroots0]
    simp [Real.zero_rpow (by linarith : p / 2 ≠ 0)]
  · let c : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
    have hc_pos : 0 < c := by
      have hpos : 0 < x ^ 2 + y ^ 2 := by
        by_contra h; push Not at h
        have hx : x = 0 := by nlinarith
        have hy : y = 0 := by nlinarith
        exact hxy ⟨hx, hy⟩
      exact Real.sqrt_pos.mpr hpos
    let z : ℂ := ((x / c : ℝ) : ℂ) + ((y / c : ℝ) : ℂ) * Complex.I
    have hz_norm : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hre : z.re = x / c := by dsimp only [z]; simp
      have him : z.im = y / c := by dsimp only [z]; simp
      have hc2_pos : 0 < x ^ 2 + y ^ 2 := by
        have := Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2)
        nlinarith [sq_pos_of_pos hc_pos]
      rw [hre, him, show x / c * (x / c) + y / c * (y / c) = (x ^ 2 + y ^ 2) / c ^ 2 by ring,
        Real.sq_sqrt (by positivity), div_self hc2_pos.ne', Real.sqrt_one]
    let φ : ℝ := Complex.arg z
    have hcos_φ : Real.cos φ = x / c := by
      have h := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm)
      rw [hz_norm, div_one] at h; dsimp only [φ]; simpa [z] using h
    have hsin_φ : Real.sin φ = y / c := by
      have h := Complex.sin_arg z
      rw [hz_norm, div_one] at h; dsimp only [φ]; simpa [z] using h
    have hx_eq : x = c * Real.cos φ := by rw [hcos_φ]; field_simp
    have hy_eq : y = c * Real.sin φ := by rw [hsin_φ]; field_simp
    have hmat_scale : (((x : ℂ) • M + (y : ℂ) • N)ᴴ * ((x : ℂ) • M + (y : ℂ) • N)) =
        ((c ^ 2 : ℝ) : ℂ) • (((Real.cos φ : ℂ) • M + (Real.sin φ : ℂ) • N)ᴴ *
          ((Real.cos φ : ℂ) • M + (Real.sin φ : ℂ) • N)) := by
      have h1 : (x : ℂ) • M + (y : ℂ) • N =
          (c : ℂ) • ((Real.cos φ : ℂ) • M + (Real.sin φ : ℂ) • N) := by
        rw [smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← hx_eq, ← hy_eq]
      rw [h1, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_pow, sq]
    rw [hmat_scale, charpoly_smul_roots, Multiset.map_map]
    have hscale_lhs : ∀ s : Multiset ℂ,
        (s.map ((fun z : ℂ => (max z.re 0 : ℝ) ^ (p / 2)) ∘ (((c ^ 2 : ℝ) : ℂ) * ·))).sum =
        c ^ p * (s.map fun z : ℂ => (max z.re 0 : ℝ) ^ (p / 2)).sum := by
      intro s
      refine Multiset.induction_on s (by simp) fun z s ih => ?_
      simp only [Multiset.map_cons, Multiset.sum_cons, mul_add]
      rw [ih]
      congr 1
      simp only [Function.comp_apply]
      have hre : (((c ^ 2 : ℝ) : ℂ) * z).re = c ^ 2 * z.re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre, show max (c ^ 2 * z.re) 0 = c ^ 2 * max z.re 0 by
          rw [mul_max_of_nonneg z.re 0 (sq_nonneg c), mul_zero],
        Real.mul_rpow (sq_nonneg c) (le_max_right _ _)]
      congr 1
      rw [show c ^ 2 = c ^ (2 : ℝ) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      exact (Real.rpow_mul hc_pos.le 2 (p / 2)).symm.trans (by congr 1; ring)
    rw [hscale_lhs, hunit φ, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    rw [hx_eq, hy_eq, show c * Real.cos φ * Real.cos θ + c * Real.sin φ * Real.sin θ =
        c * (Real.cos φ * Real.cos θ + Real.sin φ * Real.sin θ) by ring,
      abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _), mul_assoc]

/-!
## Section 5: Separable Hilbert Space Finite-Rank Approximation & Eckart-Young-Mirsky
-/

section HilbertApprox

open OMA.S_arxiv_2207_12812

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma singularValue_set_nonempty (T : H →L[ℂ] H) (n : ℕ) :
    {r : ℝ | ∃ B : H →L[ℂ] H, FiniteDimensional ℂ B.toLinearMap.range ∧
      Module.finrank ℂ B.toLinearMap.range ≤ n ∧ r = ‖T - B‖}.Nonempty := by
  refine ⟨‖T‖, 0, ?_, ?_, by simp⟩
  · have hbot : (0 : H →L[ℂ] H).toLinearMap.range = ⊥ := by
      ext x; simp
    rw [hbot]; infer_instance
  · have hbot : (0 : H →L[ℂ] H).toLinearMap.range = ⊥ := by
      ext x; simp
    rw [hbot]; simp

private lemma singularValue_set_bddBelow (T : H →L[ℂ] H) (n : ℕ) :
    BddBelow {r : ℝ | ∃ B : H →L[ℂ] H, FiniteDimensional ℂ B.toLinearMap.range ∧
      Module.finrank ℂ B.toLinearMap.range ≤ n ∧ r = ‖T - B‖} := by
  refine ⟨0, ?_⟩
  rintro r ⟨B, _, _, rfl⟩
  exact norm_nonneg _

lemma singularValue_nonneg (T : H →L[ℂ] H) (n : ℕ) : 0 ≤ singularValue T n := by
  unfold singularValue
  refine Real.sInf_nonneg ?_
  rintro r ⟨B, _, _, rfl⟩
  exact norm_nonneg _

lemma singularValue_le_norm_sub (T B : H →L[ℂ] H) (n : ℕ)
    (hfd : FiniteDimensional ℂ B.toLinearMap.range)
    (hfr : Module.finrank ℂ B.toLinearMap.range ≤ n) :
    singularValue T n ≤ ‖T - B‖ :=
  csInf_le (singularValue_set_bddBelow T n) ⟨B, hfd, hfr, rfl⟩

lemma singularValue_le_norm (T : H →L[ℂ] H) (n : ℕ) : singularValue T n ≤ ‖T‖ := by
  have h := singularValue_le_norm_sub T 0 n
    (by
      have hbot : (0 : H →L[ℂ] H).toLinearMap.range = ⊥ := by ext x; simp
      rw [hbot]; infer_instance)
    (by
      have hbot : (0 : H →L[ℂ] H).toLinearMap.range = ⊥ := by ext x; simp
      rw [hbot]; simp)
  simpa using h

lemma singularValue_zero (n : ℕ) : singularValue (0 : H →L[ℂ] H) n = 0 :=
  le_antisymm ((singularValue_le_norm 0 n).trans (by simp)) (singularValue_nonneg 0 n)

lemma singularValue_antitone (T : H →L[ℂ] H) : Antitone (singularValue T) := by
  intro m n hmn
  unfold singularValue
  refine csInf_le_csInf (singularValue_set_bddBelow T n) (singularValue_set_nonempty T m) ?_
  rintro r ⟨B, hfd, hfr, rfl⟩
  exact ⟨B, hfd, hfr.trans hmn, rfl⟩

lemma singularValue_sub_le (T₁ T₂ : H →L[ℂ] H) (n : ℕ) :
    singularValue T₁ n ≤ singularValue T₂ n + ‖T₁ - T₂‖ := by
  suffices h : singularValue T₁ n - ‖T₁ - T₂‖ ≤ singularValue T₂ n by linarith
  refine le_csInf (singularValue_set_nonempty T₂ n) ?_
  rintro r ⟨B, hfd, hfr, rfl⟩
  have h1 : singularValue T₁ n ≤ ‖T₁ - B‖ := singularValue_le_norm_sub T₁ B n hfd hfr
  have h2 : ‖T₁ - B‖ ≤ ‖T₁ - T₂‖ + ‖T₂ - B‖ := by
    calc ‖T₁ - B‖ = ‖(T₁ - T₂) + (T₂ - B)‖ := by congr 1; abel
      _ ≤ ‖T₁ - T₂‖ + ‖T₂ - B‖ := norm_add_le _ _
  linarith

lemma singularValue_lipschitz (T₁ T₂ : H →L[ℂ] H) (n : ℕ) :
    |singularValue T₁ n - singularValue T₂ n| ≤ ‖T₁ - T₂‖ := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [singularValue_sub_le T₁ T₂ n]
  · have h := singularValue_sub_le T₂ T₁ n
    rw [norm_sub_rev] at h
    linarith

lemma singularValue_comp_le_left (S T : H →L[ℂ] H) (n : ℕ) :
    singularValue (S ∘L T) n ≤ ‖S‖ * singularValue T n := by
  by_cases hS : ‖S‖ = 0
  · have hS0 : S = 0 := norm_eq_zero.mp hS
    subst hS0
    simp [singularValue_zero]
  · have hSpos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hS)
    suffices h : singularValue (S ∘L T) n / ‖S‖ ≤ singularValue T n by
      rw [mul_comm]; exact (div_le_iff₀ hSpos).mp h
    refine le_csInf (singularValue_set_nonempty T n) ?_
    rintro r ⟨B, hfd, hfr, rfl⟩
    rw [div_le_iff₀ hSpos]
    have : FiniteDimensional ℂ B.toLinearMap.range := hfd
    let f : B.toLinearMap.range →ₗ[ℂ] H := S.toLinearMap.comp B.toLinearMap.range.subtype
    have hrange : (S ∘L B).toLinearMap.range = f.range := by
      ext y
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        f, LinearMap.comp_apply, Submodule.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨B x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
    have hfd' : FiniteDimensional ℂ (S ∘L B).toLinearMap.range := by
      rw [hrange]
      exact LinearMap.finiteDimensional_range f
    have hfr' : Module.finrank ℂ (S ∘L B).toLinearMap.range ≤ n := by
      rw [hrange]
      have hrk := LinearMap.finrank_range_add_finrank_ker f
      omega
    have h1 := singularValue_le_norm_sub (S ∘L T) (S ∘L B) n hfd' hfr'
    have h2 : ‖S ∘L T - S ∘L B‖ ≤ ‖S‖ * ‖T - B‖ := by
      rw [← ContinuousLinearMap.comp_sub]
      exact ContinuousLinearMap.opNorm_comp_le S (T - B)
    rw [mul_comm ‖T - B‖ ‖S‖]
    linarith

lemma singularValue_comp_le_right (T S : H →L[ℂ] H) (n : ℕ) :
    singularValue (T ∘L S) n ≤ singularValue T n * ‖S‖ := by
  by_cases hS : ‖S‖ = 0
  · have hS0 : S = 0 := norm_eq_zero.mp hS
    subst hS0
    simp [singularValue_zero]
  · have hSpos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hS)
    suffices h : singularValue (T ∘L S) n / ‖S‖ ≤ singularValue T n by
      exact (div_le_iff₀ hSpos).mp h
    refine le_csInf (singularValue_set_nonempty T n) ?_
    rintro r ⟨B, hfd, hfr, rfl⟩
    rw [div_le_iff₀ hSpos]
    have : FiniteDimensional ℂ B.toLinearMap.range := hfd
    have hle : (B ∘L S).toLinearMap.range ≤ B.toLinearMap.range := by
      rintro y ⟨x, rfl⟩
      exact ⟨S x, rfl⟩
    have hfd' : FiniteDimensional ℂ (B ∘L S).toLinearMap.range :=
      FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    have hfr' : Module.finrank ℂ (B ∘L S).toLinearMap.range ≤ n :=
      (Submodule.finrank_mono hle).trans hfr
    have h1 := singularValue_le_norm_sub (T ∘L S) (B ∘L S) n hfd' hfr'
    have h2 : ‖T ∘L S - B ∘L S‖ ≤ ‖T - B‖ * ‖S‖ := by
      rw [← ContinuousLinearMap.sub_comp]
      exact ContinuousLinearMap.opNorm_comp_le (T - B) S
    linarith

lemma singularValue_proj_le (P T : H →L[ℂ] H) (hP : ‖P‖ ≤ 1) (n : ℕ) :
    singularValue (P ∘L T ∘L P) n ≤ singularValue T n := by
  calc singularValue (P ∘L T ∘L P) n
      ≤ ‖P‖ * singularValue (T ∘L P) n := singularValue_comp_le_left P (T ∘L P) n
    _ ≤ 1 * singularValue (T ∘L P) n :=
        mul_le_mul_of_nonneg_right hP (singularValue_nonneg _ _)
    _ = singularValue (T ∘L P) n := one_mul _
    _ ≤ singularValue T n * ‖P‖ := singularValue_comp_le_right T P n
    _ ≤ singularValue T n * 1 :=
        mul_le_mul_of_nonneg_left hP (singularValue_nonneg _ _)
    _ = singularValue T n := mul_one _

lemma singularValue_smul_le (c : ℂ) (T : H →L[ℂ] H) (n : ℕ) :
    singularValue (c • T) n ≤ ‖c‖ * singularValue T n := by
  by_cases hc : c = 0
  · subst hc; simp [singularValue_zero]
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    suffices h : singularValue (c • T) n / ‖c‖ ≤ singularValue T n by
      rw [mul_comm]; exact (div_le_iff₀ hcpos).mp h
    refine le_csInf (singularValue_set_nonempty T n) ?_
    rintro r ⟨B, hfd, hfr, rfl⟩
    rw [div_le_iff₀ hcpos]
    have : FiniteDimensional ℂ B.toLinearMap.range := hfd
    have hle : (c • B).toLinearMap.range ≤ B.toLinearMap.range := by
      rintro y ⟨x, rfl⟩
      exact ⟨c • x, by simp⟩
    have hfd' : FiniteDimensional ℂ (c • B).toLinearMap.range :=
      FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    have hfr' : Module.finrank ℂ (c • B).toLinearMap.range ≤ n :=
      (Submodule.finrank_mono hle).trans hfr
    have h1 := singularValue_le_norm_sub (c • T) (c • B) n hfd' hfr'
    have h2 : ‖c • T - c • B‖ = ‖c‖ * ‖T - B‖ := by
      rw [← smul_sub, norm_smul]
    rw [mul_comm ‖T - B‖ ‖c‖]
    linarith

lemma singularValue_add_le (S T : H →L[ℂ] H) (m k : ℕ) :
    singularValue (S + T) (m + k) ≤ singularValue S m + singularValue T k := by
  have hstep1 : ∀ r₂ ∈ {r : ℝ | ∃ B₂ : H →L[ℂ] H, FiniteDimensional ℂ B₂.toLinearMap.range ∧
      Module.finrank ℂ B₂.toLinearMap.range ≤ k ∧ r = ‖T - B₂‖},
      singularValue (S + T) (m + k) - r₂ ≤ singularValue S m := by
    rintro r₂ ⟨B₂, hfd₂, hfr₂, rfl⟩
    refine le_csInf (singularValue_set_nonempty S m) ?_
    rintro r₁ ⟨B₁, hfd₁, hfr₁, rfl⟩
    have : FiniteDimensional ℂ B₁.toLinearMap.range := hfd₁
    have : FiniteDimensional ℂ B₂.toLinearMap.range := hfd₂
    have hle : (B₁ + B₂).toLinearMap.range ≤ B₁.toLinearMap.range ⊔ B₂.toLinearMap.range := by
      rintro y ⟨x, rfl⟩
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    have hfd_sup : FiniteDimensional ℂ (B₁.toLinearMap.range ⊔ B₂.toLinearMap.range : Submodule ℂ H) :=
      inferInstance
    have hfd' : FiniteDimensional ℂ (B₁ + B₂).toLinearMap.range :=
      FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    have hfr_sup : Module.finrank ℂ (B₁.toLinearMap.range ⊔ B₂.toLinearMap.range : Submodule ℂ H) ≤
        m + k := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq B₁.toLinearMap.range B₂.toLinearMap.range
      omega
    have hfr' : Module.finrank ℂ (B₁ + B₂).toLinearMap.range ≤ m + k :=
      (Submodule.finrank_mono hle).trans hfr_sup
    have h1 := singularValue_le_norm_sub (S + T) (B₁ + B₂) (m + k) hfd' hfr'
    have h2 : ‖(S + T) - (B₁ + B₂)‖ ≤ ‖S - B₁‖ + ‖T - B₂‖ := by
      calc ‖(S + T) - (B₁ + B₂)‖ = ‖(S - B₁) + (T - B₂)‖ := by congr 1; abel
        _ ≤ ‖S - B₁‖ + ‖T - B₂‖ := norm_add_le _ _
    linarith
  suffices h : singularValue (S + T) (m + k) - singularValue S m ≤ singularValue T k by linarith
  refine le_csInf (singularValue_set_nonempty T k) ?_
  intro r₂ hr₂
  linarith [hstep1 r₂ hr₂]

private lemma summable_comp_div_two {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hf : Summable f) :
    Summable (fun n : ℕ => f (n / 2)) := by
  refine summable_of_sum_le (c := 2 * ∑' k, f k) (fun n => hf_nn (n / 2)) fun s => ?_
  have hpart : ∑ n ∈ s, f (n / 2) ≤ ∑ k ∈ s.image (· / 2), 2 * f k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := (· / 2)) (t := s.image (· / 2))
      (fun n hn => Finset.mem_image_of_mem _ hn)]
    refine Finset.sum_le_sum fun k _ => ?_
    have hsub : (s.filter fun n => n / 2 = k) ⊆ {2 * k, 2 * k + 1} := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hcard : (s.filter fun n => n / 2 = k).card ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_le_two)
    calc ∑ n ∈ s.filter fun n => n / 2 = k, f (n / 2)
        = ∑ _n ∈ s.filter fun n => n / 2 = k, f k :=
          Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
      _ = ((s.filter fun n => n / 2 = k).card : ℝ) * f k := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * f k := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf_nn k)
  calc ∑ n ∈ s, f (n / 2)
      ≤ ∑ k ∈ s.image (· / 2), 2 * f k := hpart
    _ = 2 * ∑ k ∈ s.image (· / 2), f k := by rw [← Finset.mul_sum]
    _ ≤ 2 * ∑' k, f k := mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ fun k _ => hf_nn k) (by norm_num)

lemma inSchatten_real_linear {p : ℝ} (hp : 1 ≤ p) {A B : H →L[ℂ] H}
    (hA : InSchatten p A) (hB : InSchatten p B) (a b : ℝ) :
    InSchatten p ((a : ℂ) • A + (b : ℂ) • B) := by
  refine ⟨?_, ?_⟩
  · have h1 : IsCompactOperator ((((a : ℂ) • A : H →L[ℂ] H)) : H → H) :=
      hA.1.smul (a : ℂ)
    have h2 : IsCompactOperator ((((b : ℂ) • B : H →L[ℂ] H)) : H → H) :=
      hB.1.smul (b : ℂ)
    exact h1.add h2
  · have hsumA : Summable (fun n : ℕ => (singularValue A (n / 2)) ^ p) :=
      summable_comp_div_two (fun n => Real.rpow_nonneg (singularValue_nonneg A n) p) hA.2
    have hsumB : Summable (fun n : ℕ => (singularValue B (n / 2)) ^ p) :=
      summable_comp_div_two (fun n => Real.rpow_nonneg (singularValue_nonneg B n) p) hB.2
    have hdom : Summable (fun n : ℕ =>
        (2 : ℝ) ^ p * (|a| ^ p * (singularValue A (n / 2)) ^ p +
          |b| ^ p * (singularValue B (n / 2)) ^ p)) :=
      ((hsumA.mul_left _).add (hsumB.mul_left _)).mul_left _
    refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (singularValue_nonneg _ n) p)
      (fun n => ?_) hdom
    have hle1 : singularValue ((a : ℂ) • A + (b : ℂ) • B) n ≤
        |a| * singularValue A (n / 2) + |b| * singularValue B (n / 2) := by
      calc singularValue ((a : ℂ) • A + (b : ℂ) • B) n
          ≤ singularValue ((a : ℂ) • A + (b : ℂ) • B) (n / 2 + n / 2) :=
            singularValue_antitone _ (by omega)
        _ ≤ singularValue ((a : ℂ) • A) (n / 2) + singularValue ((b : ℂ) • B) (n / 2) :=
            singularValue_add_le _ _ _ _
        _ ≤ ‖(a : ℂ)‖ * singularValue A (n / 2) + ‖(b : ℂ)‖ * singularValue B (n / 2) :=
            add_le_add (singularValue_smul_le _ _ _) (singularValue_smul_le _ _ _)
        _ = |a| * singularValue A (n / 2) + |b| * singularValue B (n / 2) := by
            simp [Complex.norm_real]
    let u : ℝ := |a| * singularValue A (n / 2)
    let v : ℝ := |b| * singularValue B (n / 2)
    have hu : 0 ≤ u := mul_nonneg (abs_nonneg _) (singularValue_nonneg _ _)
    have hv : 0 ≤ v := mul_nonneg (abs_nonneg _) (singularValue_nonneg _ _)
    have huv : u + v ≤ 2 * max u v := by
      linarith [le_max_left u v, le_max_right u v]
    have hpow : (u + v) ^ p ≤ (2 : ℝ) ^ p * (u ^ p + v ^ p) := by
      calc (u + v) ^ p
          ≤ (2 * max u v) ^ p := Real.rpow_le_rpow (add_nonneg hu hv) huv (by linarith)
        _ = (2 : ℝ) ^ p * (max u v) ^ p := Real.mul_rpow (by norm_num) (le_trans hu (le_max_left _ _))
        _ ≤ (2 : ℝ) ^ p * (u ^ p + v ^ p) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
            rcases le_total u v with hle | hle
            · rw [max_eq_right hle]
              linarith [Real.rpow_nonneg hu p]
            · rw [max_eq_left hle]
              linarith [Real.rpow_nonneg hv p]
    have hpow_u : u ^ p = |a| ^ p * (singularValue A (n / 2)) ^ p :=
      Real.mul_rpow (abs_nonneg _) (singularValue_nonneg _ _)
    have hpow_v : v ^ p = |b| ^ p * (singularValue B (n / 2)) ^ p :=
      Real.mul_rpow (abs_nonneg _) (singularValue_nonneg _ _)
    calc (singularValue ((a : ℂ) • A + (b : ℂ) • B) n) ^ p
        ≤ (u + v) ^ p := Real.rpow_le_rpow (singularValue_nonneg _ _) hle1 (by linarith)
      _ ≤ (2 : ℝ) ^ p * (u ^ p + v ^ p) := hpow
      _ = (2 : ℝ) ^ p * (|a| ^ p * (singularValue A (n / 2)) ^ p +
            |b| ^ p * (singularValue B (n / 2)) ^ p) := by rw [hpow_u, hpow_v]

private lemma complex_re_ofReal_sq (r : ℝ) : Complex.re ((r : ℂ) ^ 2) = r ^ 2 := by
  rw [sq, Complex.mul_re]; simp [sq]

private lemma orthonormal_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} {v : ι → E} (hv : Orthonormal ℂ v) (i : ι) :
    inner ℂ (v i) (v i) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hv.1 i]; simp

lemma isCompactOperator_adjoint [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsCompactOperator (T : H → H)) :
    IsCompactOperator ((ContinuousLinearMap.adjoint T : H →L[ℂ] H) : H → H) := by
  rw [show ((ContinuousLinearMap.adjoint T : H →L[ℂ] H) : H → H) =
      ⇑((ContinuousLinearMap.adjoint T).toLinearMap) from rfl,
    isCompactOperator_iff_isCompact_closure_image_closedBall
      (ContinuousLinearMap.adjoint T).toLinearMap one_pos]
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨?_, isClosed_closure.isComplete⟩
  refine TotallyBounded.closure ?_
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let R : ℝ := ‖ContinuousLinearMap.adjoint T‖ + 1
  have hR : 0 < R := by positivity
  have hTcpt : IsCompact (closure (T '' Metric.closedBall (0 : H) R)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap hR).mp hT
  have hTtb : TotallyBounded (T '' Metric.closedBall (0 : H) R) :=
    hTcpt.totallyBounded.subset subset_closure
  let δ : ℝ := ε ^ 2 / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨F, hF_fin, hF_cov⟩ := Metric.totallyBounded_iff.mp hTtb (δ / 2) (by linarith)
  let hit : Set H := {y ∈ F | ∃ x ∈ Metric.closedBall (0 : H) 1,
    dist (T (ContinuousLinearMap.adjoint T x)) y < δ / 2}
  have hhit_fin : hit.Finite := hF_fin.subset fun y hy => hy.1
  let pick : H → H := fun y =>
    if h : ∃ x ∈ Metric.closedBall (0 : H) 1,
        dist (T (ContinuousLinearMap.adjoint T x)) y < δ / 2
    then ContinuousLinearMap.adjoint T (Classical.choose h)
    else 0
  refine ⟨pick '' hit, hhit_fin.image pick, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hTadj_mem : ContinuousLinearMap.adjoint T x ∈ Metric.closedBall (0 : H) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖ContinuousLinearMap.adjoint T x‖
        ≤ ‖ContinuousLinearMap.adjoint T‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
      _ ≤ ‖ContinuousLinearMap.adjoint T‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
      _ ≤ R := by dsimp only [R]; linarith
  have hmem_cov := hF_cov ⟨ContinuousLinearMap.adjoint T x, hTadj_mem, rfl⟩
  simp only [Set.mem_iUnion, Metric.mem_ball] at hmem_cov
  rcases hmem_cov with ⟨y, hyF, hy_dist⟩
  have hex : ∃ x' ∈ Metric.closedBall (0 : H) 1,
      dist (T (ContinuousLinearMap.adjoint T x')) y < δ / 2 := ⟨x, hx, hy_dist⟩
  have hy_hit : y ∈ hit := ⟨hyF, hex⟩
  let x₀ : H := Classical.choose hex
  have hx₀_mem : x₀ ∈ Metric.closedBall (0 : H) 1 := (Classical.choose_spec hex).1
  have hx₀_dist : dist (T (ContinuousLinearMap.adjoint T x₀)) y < δ / 2 :=
    (Classical.choose_spec hex).2
  have hx₀_norm : ‖x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx₀_mem
  have hpick_y : pick y = ContinuousLinearMap.adjoint T x₀ := dif_pos hex
  simp only [Set.mem_iUnion, Metric.mem_ball]
  refine ⟨pick y, ⟨y, hy_hit, rfl⟩, ?_⟩
  rw [hpick_y, dist_eq_norm]
  change ‖ContinuousLinearMap.adjoint T x - ContinuousLinearMap.adjoint T x₀‖ < ε
  rw [← map_sub]
  have hTT_lt : ‖T (ContinuousLinearMap.adjoint T (x - x₀))‖ < δ := by
    rw [map_sub, map_sub, ← dist_eq_norm]
    calc dist (T (ContinuousLinearMap.adjoint T x)) (T (ContinuousLinearMap.adjoint T x₀))
        ≤ dist (T (ContinuousLinearMap.adjoint T x)) y +
          dist y (T (ContinuousLinearMap.adjoint T x₀)) := dist_triangle _ _ _
      _ = dist (T (ContinuousLinearMap.adjoint T x)) y +
          dist (T (ContinuousLinearMap.adjoint T x₀)) y := by rw [dist_comm y]
      _ < δ / 2 + δ / 2 := add_lt_add hy_dist hx₀_dist
      _ = δ := by ring
  have hsq_lt : ‖ContinuousLinearMap.adjoint T (x - x₀)‖ ^ 2 < ε ^ 2 := by
    have hinner : ‖ContinuousLinearMap.adjoint T (x - x₀)‖ ^ 2 =
        Complex.re (inner ℂ (T (ContinuousLinearMap.adjoint T (x - x₀))) (x - x₀)) := by
      rw [← ContinuousLinearMap.adjoint_inner_right T (ContinuousLinearMap.adjoint T (x - x₀)) (x - x₀),
        inner_self_eq_norm_sq_to_K]
      simp [complex_re_ofReal_sq]
    rw [hinner]
    have hre_le : Complex.re (inner ℂ (T (ContinuousLinearMap.adjoint T (x - x₀))) (x - x₀)) ≤
        ‖inner ℂ (T (ContinuousLinearMap.adjoint T (x - x₀))) (x - x₀)‖ :=
      Complex.re_le_norm _
    have hcs : ‖inner ℂ (T (ContinuousLinearMap.adjoint T (x - x₀))) (x - x₀)‖ ≤
        ‖T (ContinuousLinearMap.adjoint T (x - x₀))‖ * ‖x - x₀‖ :=
      norm_inner_le_norm _ _
    have hdiff : ‖x - x₀‖ ≤ 2 := by
      calc ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
        _ ≤ 1 + 1 := add_le_add hx_norm hx₀_norm
        _ = 2 := by norm_num
    have hmul : ‖T (ContinuousLinearMap.adjoint T (x - x₀))‖ * ‖x - x₀‖ ≤ δ * 2 :=
      mul_le_mul hTT_lt.le hdiff (norm_nonneg _) hδ.le
    dsimp only [δ] at hmul
    nlinarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg (ContinuousLinearMap.adjoint T (x - x₀))]

lemma tendsto_opNorm_comp_proj_left {T : H →L[ℂ] H} (hT : IsCompactOperator (T : H → H))
    {P : ℕ → H →L[ℂ] H} (hP_norm : ∀ k, ‖P k‖ ≤ 1)
    (hP_strong : ∀ x : H, Tendsto (fun k => P k x) atTop (𝓝 x)) :
    Tendsto (fun k => ‖P k ∘L T - T‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hTcpt : IsCompact (closure (T '' Metric.closedBall (0 : H) 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap one_pos).mp hT
  have hTtb : TotallyBounded (T '' Metric.closedBall (0 : H) 1) :=
    hTcpt.totallyBounded.subset subset_closure
  obtain ⟨F, hF_fin, hF_cov⟩ := Metric.totallyBounded_iff.mp hTtb (ε / 4) (by linarith)
  have hF_ev : ∀ᶠ k in atTop, ∀ y ∈ F, ‖P k y - y‖ < ε / 4 := by
    have hfinset : ∀ y ∈ hF_fin.toFinset, ∀ᶠ k in atTop, ‖P k y - y‖ < ε / 4 := by
      intro y _
      have ht := (Metric.tendsto_atTop.mp (hP_strong y)) (ε / 4) (by linarith)
      rcases ht with ⟨K, hK⟩
      exact Filter.eventually_atTop.mpr ⟨K, fun k hk => by simpa [dist_eq_norm] using hK k hk⟩
    have hall := (Filter.eventually_all_finset hF_fin.toFinset).mpr hfinset
    exact hall.mono fun k hk y hy => hk y (hF_fin.mem_toFinset.mpr hy)
  rcases Filter.eventually_atTop.mp hF_ev with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hle : ‖P k ∘L T - T‖ ≤ 3 * ε / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hu_norm : ‖u‖ ≤ 1 := by
        dsimp only [u]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
          inv_mul_cancel₀ hxpos.ne']
      have hu_mem : u ∈ Metric.closedBall (0 : H) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hu_norm
      have hcov := hF_cov ⟨u, hu_mem, rfl⟩
      simp only [Set.mem_iUnion, Metric.mem_ball] at hcov
      rcases hcov with ⟨y, hyF, hy_dist⟩
      rw [dist_eq_norm] at hy_dist
      have hPy : ‖P k y - y‖ < ε / 4 := hK k hk y hyF
      have hdiff_u : ‖(P k ∘L T - T) u‖ ≤ 3 * ε / 4 := by
        have hdecomp : (P k ∘L T - T) u = P k (T u - y) + (P k y - y) + (y - T u) := by
          simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, map_sub]
          abel
        rw [hdecomp]
        have h1 : ‖P k (T u - y)‖ ≤ ε / 4 :=
          calc ‖P k (T u - y)‖ ≤ ‖P k‖ * ‖T u - y‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ 1 * (ε / 4) := mul_le_mul (hP_norm k) hy_dist.le (norm_nonneg _) zero_le_one
            _ = ε / 4 := one_mul _
        have h3 : ‖y - T u‖ ≤ ε / 4 := by rw [norm_sub_rev]; exact hy_dist.le
        calc ‖P k (T u - y) + (P k y - y) + (y - T u)‖
            ≤ ‖P k (T u - y) + (P k y - y)‖ + ‖y - T u‖ := norm_add_le _ _
          _ ≤ ‖P k (T u - y)‖ + ‖P k y - y‖ + ‖y - T u‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ε / 4 + ε / 4 + ε / 4 := by linarith
          _ = 3 * ε / 4 := by ring
      have hx_eq : x = (‖x‖ : ℂ) • u := by
        dsimp only [u]
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hxpos.ne', Complex.ofReal_one, one_smul]
      rw [hx_eq, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos]
      have hnorm_u : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
          inv_mul_cancel₀ hxpos.ne']
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos, hnorm_u, mul_one]
      nlinarith
  linarith

lemma tendsto_opNorm_proj_comp_proj [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsCompactOperator (T : H → H))
    {P : ℕ → H →L[ℂ] H} (hP_norm : ∀ k, ‖P k‖ ≤ 1)
    (hP_sa : ∀ k, ContinuousLinearMap.adjoint (P k) = P k)
    (hP_strong : ∀ x : H, Tendsto (fun k => P k x) atTop (𝓝 x)) :
    Tendsto (fun k => ‖P k ∘L T ∘L P k - T‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => ‖P k ∘L T - T‖) atTop (𝓝 0) :=
    tendsto_opNorm_comp_proj_left hT hP_norm hP_strong
  have h2 : Tendsto (fun k => ‖P k ∘L ContinuousLinearMap.adjoint T - ContinuousLinearMap.adjoint T‖)
      atTop (𝓝 0) :=
    tendsto_opNorm_comp_proj_left (isCompactOperator_adjoint hT) hP_norm hP_strong
  have hsum : Tendsto (fun k =>
      ‖P k ∘L ContinuousLinearMap.adjoint T - ContinuousLinearMap.adjoint T‖ +
        ‖P k ∘L T - T‖) atTop (𝓝 0) := by
    simpa using h2.add h1
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hsum
  have hdecomp : P k ∘L T ∘L P k - T = P k ∘L (T ∘L P k - T) + (P k ∘L T - T) := by
    ext x; simp
  rw [hdecomp]
  have hright : ‖T ∘L P k - T‖ =
      ‖P k ∘L ContinuousLinearMap.adjoint T - ContinuousLinearMap.adjoint T‖ := by
    have hnorm := LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (T ∘L P k - T)
    rw [← hnorm, map_sub, ContinuousLinearMap.adjoint_comp, hP_sa k]
  calc ‖P k ∘L (T ∘L P k - T) + (P k ∘L T - T)‖
      ≤ ‖P k ∘L (T ∘L P k - T)‖ + ‖P k ∘L T - T‖ := norm_add_le _ _
    _ ≤ ‖P k‖ * ‖T ∘L P k - T‖ + ‖P k ∘L T - T‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le (P k) (T ∘L P k - T)) le_rfl
    _ ≤ 1 * ‖T ∘L P k - T‖ + ‖P k ∘L T - T‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (hP_norm k) (norm_nonneg _)) le_rfl
    _ = ‖P k ∘L ContinuousLinearMap.adjoint T - ContinuousLinearMap.adjoint T‖ + ‖P k ∘L T - T‖ := by
        rw [one_mul, hright]

/-- Existence of an exhausting sequence of finite orthonormal families in a separable Hilbert space. -/
lemma exists_exhausting_orthonormal_proj [CompleteSpace H] [TopologicalSpace.SeparableSpace H] :
    ∃ (d : ℕ → ℕ) (u : ∀ k, Fin (d k) → H) (P : ℕ → H →L[ℂ] H),
      (∀ k, Orthonormal ℂ (u k)) ∧
      (∀ k, ∀ x : H, P k x = ∑ i : Fin (d k), inner ℂ (u k i) x • u k i) ∧
      (∀ k, ‖P k‖ ≤ 1) ∧
      (∀ k, ContinuousLinearMap.adjoint (P k) = P k) ∧
      (∀ x : H, Tendsto (fun k => P k x) atTop (𝓝 x)) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ H
  have hw_cnt : Countable w := by
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
    have : Countable D := hD_cnt.to_subtype
    have hex : ∀ x : w, ∃ q : D, dist (q : H) (x : H) < 1 / 2 := by
      intro x
      obtain ⟨q, hqD, hqB⟩ := hD_dense.exists_mem_open Metric.isOpen_ball
        ⟨(x : H), Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
      exact ⟨⟨q, hqD⟩, by simpa [Metric.mem_ball] using hqB⟩
    let φ : w → D := fun x => Classical.choose (hex x)
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      by_contra hne
      have hx : dist (φ x : H) (x : H) < 1 / 2 := Classical.choose_spec (hex x)
      have hy : dist (φ y : H) (y : H) < 1 / 2 := Classical.choose_spec (hex y)
      rw [← hxy] at hy
      have hdist : dist (x : H) (y : H) < 1 := by
        calc dist (x : H) (y : H)
            ≤ dist (x : H) (φ x : H) + dist (φ x : H) (y : H) := dist_triangle _ _ _
          _ = dist (φ x : H) (x : H) + dist (φ x : H) (y : H) := by rw [dist_comm (x : H)]
          _ < 1 / 2 + 1 / 2 := add_lt_add hx hy
          _ = 1 := by ring
      have hortho := b.orthonormal
      have hbx : b x = (x : H) := congrFun hb x
      have hby : b y = (y : H) := congrFun hb y
      have hsq : ‖(x : H) - (y : H)‖ ^ 2 = 2 := by
        rw [← hbx, ← hby, norm_sub_sq (𝕜 := ℂ), hortho.1 x, hortho.1 y, hortho.2 hne]
        norm_num
      rw [dist_eq_norm] at hdist
      nlinarith [norm_nonneg ((x : H) - (y : H))]
    exact hφ_inj.countable
  have hproj_formula : ∀ {m : ℕ} (v : Fin m → H) (hv : Orthonormal ℂ v),
      ∃ (P : H →L[ℂ] H),
        (∀ x : H, P x = ∑ i : Fin m, inner ℂ (v i) x • v i) ∧
        ‖P‖ ≤ 1 ∧ ContinuousLinearMap.adjoint P = P ∧
        (∀ (V : Submodule ℂ H) [V.HasOrthogonalProjection],
          V = Submodule.span ℂ (Set.range v) → P = V.starProjection) := by
    intro m v hv
    let V : Submodule ℂ H := Submodule.span ℂ (Set.range v)
    have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
    have : CompleteSpace V := FiniteDimensional.complete ℂ V
    have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
    refine ⟨V.starProjection, ?_, V.starProjection_norm_le, ?_, ?_⟩
    · intro x
      have hmem : (∑ i : Fin m, inner ℂ (v i) x • v i) ∈ V :=
        Submodule.sum_mem V fun i _ => Submodule.smul_mem V _ (Submodule.subset_span ⟨i, rfl⟩)
      have horth : x - ∑ i : Fin m, inner ℂ (v i) x • v i ∈ Vᗮ := by
        rw [Submodule.mem_orthogonal]
        intro y hy
        refine Submodule.span_induction (p := fun y _ => inner ℂ y (x - ∑ i : Fin m, inner ℂ (v i) x • v i) = 0)
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨j, rfl⟩
          rw [inner_sub_right, inner_sum]
          simp_rw [inner_smul_right]
          rw [Finset.sum_eq_single j]
          · rw [orthonormal_inner_self hv j, mul_one, sub_self]
          · intro i _ hij
            rw [hv.2 hij.symm, mul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · simp
        · intro y₁ y₂ _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
        · intro c y _ hy; rw [inner_smul_left, hy, mul_zero]
      exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := x) hmem fun y hy => by
        have h : inner ℂ y (x - ∑ i : Fin m, inner ℂ (v i) x • v i) = 0 := horth y hy
        rw [← inner_conj_symm, h, map_zero]
    · ext x
      refine ext_inner_left ℂ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact V.starProjection_isSymmetric y x
    · intro V' _ hV'
      subst hV'
      rfl
  by_cases hne : Nonempty w
  · obtain ⟨f, hf⟩ := exists_surjective_nat w
    let F : ℕ → Finset w := fun k => (Finset.range k).image f
    let d : ℕ → ℕ := fun k => (F k).card
    let u : ∀ k, Fin (d k) → H := fun k i => b (((F k).equivFin.symm i : F k) : w)
    have hu : ∀ k, Orthonormal ℂ (u k) := by
      intro k
      refine ⟨fun i => b.orthonormal.1 _, fun i j hij => b.orthonormal.2 ?_⟩
      intro heq
      apply hij
      exact (F k).equivFin.symm.injective (Subtype.ext heq)
    have hV_eq : ∀ k, Submodule.span ℂ (Set.range (u k)) = Submodule.span ℂ (b '' (F k : Set w)) := by
      intro k
      congr 1
      ext x
      simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, u]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨((F k).equivFin.symm i : w), ((F k).equivFin.symm i).2, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(F k).equivFin ⟨y, hy⟩, by simp⟩
    let V : ℕ → Submodule ℂ H := fun k => Submodule.span ℂ (Set.range (u k))
    have : ∀ k, FiniteDimensional ℂ (V k) := fun k =>
      FiniteDimensional.span_of_finite ℂ (Set.finite_range (u k))
    have : ∀ k, CompleteSpace (V k) := fun k => FiniteDimensional.complete ℂ (V k)
    have : ∀ k, (V k).HasOrthogonalProjection := fun k =>
      Submodule.HasOrthogonalProjection.ofCompleteSpace (V k)
    have hV_mono : Monotone V := by
      intro k l hkl
      dsimp only [V]
      rw [hV_eq k, hV_eq l]
      refine Submodule.span_mono (Set.image_mono ?_)
      intro y hy
      simp only [Finset.mem_coe, F, Finset.mem_image, Finset.mem_range] at hy ⊢
      rcases hy with ⟨j, hj, rfl⟩
      exact ⟨j, lt_of_lt_of_le hj hkl, rfl⟩
    have htop : ⊤ ≤ (⨆ k, V k).topologicalClosure := by
      have hspan_le : Submodule.span ℂ (Set.range b) ≤ ⨆ k, V k := by
        rw [Submodule.span_le]
        rintro _ ⟨y, rfl⟩
        obtain ⟨j, rfl⟩ := hf y
        refine Submodule.mem_iSup_of_mem (j + 1) ?_
        dsimp only [V]
        rw [hV_eq (j + 1)]
        exact Submodule.subset_span ⟨f j, Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.lt_succ_self j)), rfl⟩
      have hcl : (Submodule.span ℂ (Set.range b)).topologicalClosure ≤ (⨆ k, V k).topologicalClosure :=
        Submodule.topologicalClosure_mono hspan_le
      rwa [b.dense_span] at hcl
    refine ⟨d, u, fun k => (V k).starProjection, hu, ?_, fun k => (V k).starProjection_norm_le, ?_, ?_⟩
    · intro k x
      dsimp only
      obtain ⟨P', hform, _, _, hPeq⟩ := hproj_formula (u k) (hu k)
      rw [← hPeq (V k) rfl]
      exact hform x
    · intro k
      dsimp only
      obtain ⟨P', _, _, hsa, hPeq⟩ := hproj_formula (u k) (hu k)
      rw [← hPeq (V k) rfl]
      exact hsa
    · intro x
      exact Submodule.starProjection_tendsto_self V hV_mono x htop
  · rw [not_nonempty_iff] at hne
    have hH0 : ∀ x : H, x = 0 := by
      intro x
      have hspan : Submodule.span ℂ (Set.range b) = ⊥ := by
        rw [Set.range_eq_empty, Submodule.span_empty]
      have hcl : (⊥ : Submodule ℂ H).topologicalClosure = ⊤ := by
        rw [← hspan]
        exact b.dense_span
      have htop : x ∈ (⊥ : Submodule ℂ H) := by
        have hbot_cl : (⊥ : Submodule ℂ H).topologicalClosure = ⊥ :=
          (Submodule.closed_of_finiteDimensional (⊥ : Submodule ℂ H)).submodule_topologicalClosure_eq
        rw [hbot_cl] at hcl
        rw [hcl]; trivial
      simpa using htop
    refine ⟨fun _ => 0, fun _ => Fin.elim0, fun _ => 0, fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      fun _ _ => by simp, fun _ => by simp, fun _ => by simp, fun x => ?_⟩
    rw [hH0 x]
    simp

lemma tendsto_tsum_singularValue_proj [CompleteSpace H] {p : ℝ} (hp : 1 ≤ p)
    {T : H →L[ℂ] H} (hT : InSchatten p T)
    {P : ℕ → H →L[ℂ] H} (hP_norm : ∀ k, ‖P k‖ ≤ 1)
    (hP_sa : ∀ k, ContinuousLinearMap.adjoint (P k) = P k)
    (hP_strong : ∀ x : H, Tendsto (fun k => P k x) atTop (𝓝 x)) :
    Tendsto (fun k => ∑' n : ℕ, (singularValue (P k ∘L T ∘L P k) n) ^ p) atTop
      (𝓝 (∑' n : ℕ, (singularValue T n) ^ p)) := by
  have hnorm_tend : Tendsto (fun k => ‖P k ∘L T ∘L P k - T‖) atTop (𝓝 0) :=
    tendsto_opNorm_proj_comp_proj hT.1 hP_norm hP_sa hP_strong
  refine tendsto_tsum_of_dominated_convergence hT.2 (fun n => ?_) ?_
  · have hsv : Tendsto (fun k => singularValue (P k ∘L T ∘L P k) n) atTop (𝓝 (singularValue T n)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hnorm_tend ε hε
      refine ⟨K, fun k hk => ?_⟩
      rw [Real.dist_eq]
      calc |singularValue (P k ∘L T ∘L P k) n - singularValue T n|
          ≤ ‖P k ∘L T ∘L P k - T‖ := singularValue_lipschitz _ _ n
        _ < ε := by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK k hk
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousAt.tendsto.comp hsv
  · refine Filter.Eventually.of_forall fun k n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (singularValue_nonneg _ _) _)]
    exact Real.rpow_le_rpow (singularValue_nonneg _ _) (singularValue_proj_le (P k) T (hP_norm k) n)
      (by linarith)

/-- Matrix representation of an operator `T` with respect to a finite orthonormal family `u`. -/
noncomputable def matOf {d : ℕ} (u : Fin d → H) (T : H →L[ℂ] H) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => inner ℂ (u i) (T (u j))

/-- Finite-rank operator on `H` associated to a matrix `X` in an orthonormal family `u`. -/
noncomputable def opOf {d : ℕ} (u : Fin d → H) (X : Matrix (Fin d) (Fin d) ℂ) : H →L[ℂ] H :=
  ∑ i : Fin d, ∑ j : Fin d, (X i j) • ContinuousLinearMap.smulRight (innerSL ℂ (u j)) (u i)

lemma opOf_apply {d : ℕ} (u : Fin d → H) (X : Matrix (Fin d) (Fin d) ℂ) (x : H) :
    opOf u X x = ∑ i : Fin d, (∑ j : Fin d, X i j * inner ℂ (u j) x) • u i := by
  dsimp only [opOf]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Finset.sum_smul, smul_smul]

lemma opOf_real_linear {d : ℕ} (u : Fin d → H) (a b : ℝ) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    opOf u ((a : ℂ) • X + (b : ℂ) • Y) = (a : ℂ) • opOf u X + (b : ℂ) • opOf u Y := by
  ext x
  simp only [opOf_apply, _root_.add_apply, _root_.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    add_smul, mul_assoc, ← Finset.mul_sum]
  simp_rw [mul_smul, ← Finset.smul_sum]

lemma opOf_norm_le {d : ℕ} {u : Fin d → H} (hu : Orthonormal ℂ u)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    ‖opOf u X‖ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖X i j‖ := by
  dsimp only [opOf]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  have h1 : ‖ContinuousLinearMap.smulRight (innerSL ℂ (u j)) (u i)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, hu.1 i, mul_one, one_mul]
    calc ‖inner ℂ (u j) x‖ ≤ ‖u j‖ * ‖x‖ := norm_inner_le_norm _ _
      _ = ‖x‖ := by rw [hu.1 j, one_mul]
  calc ‖X i j‖ * ‖ContinuousLinearMap.smulRight (innerSL ℂ (u j)) (u i)‖
      ≤ ‖X i j‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖X i j‖ := mul_one _

lemma opOf_matOf_eq {d : ℕ} {u : Fin d → H} {P : H →L[ℂ] H}
    (hP : ∀ x : H, P x = ∑ i : Fin d, inner ℂ (u i) x • u i) (T : H →L[ℂ] H) :
    opOf u (matOf u T) = P ∘L T ∘L P := by
  ext x
  rw [opOf_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hP, hP]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_right, matOf, Matrix.of_apply, mul_comm]

lemma singularValue_opOf_eq_zero_of_ge {d : ℕ} (u : Fin d → H) (X : Matrix (Fin d) (Fin d) ℂ)
    {n : ℕ} (hn : d ≤ n) :
    singularValue (opOf u X) n = 0 := by
  refine le_antisymm ?_ (singularValue_nonneg _ _)
  have hle : (opOf u X).toLinearMap.range ≤ Submodule.span ℂ (Set.range u) := by
    rintro y ⟨x, rfl⟩
    rw [ContinuousLinearMap.coe_coe, opOf_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range u)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
  have hfd : FiniteDimensional ℂ (opOf u X).toLinearMap.range :=
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hfr_span : Module.finrank ℂ (Submodule.span ℂ (Set.range u)) ≤ d := by
    have h := finrank_span_le_card (R := ℂ) (Set.range u)
    have hcard : (Set.range u).toFinset.card ≤ d := by
      have heq : (Set.range u).toFinset = Finset.univ.image u := by
        ext z; simp
      rw [heq]
      exact (Finset.card_image_le).trans (by simp)
    exact h.trans hcard
  have hfr : Module.finrank ℂ (opOf u X).toLinearMap.range ≤ n :=
    ((Submodule.finrank_mono hle).trans hfr_span).trans hn
  have h1 := singularValue_le_norm_sub (opOf u X) (opOf u X) n hfd hfr
  simpa using h1

/-- Eckart-Young-Mirsky identity for `opOf u X`: `∑' n, σ_n(opOf u X)^p = ∑_{z ∈ roots(Xᴴ X)} (max z.re 0)^(p/2)`. -/
lemma eckart_young_mirsky_opOf {d : ℕ} {u : Fin d → H} (hu : Orthonormal ℂ u)
    (X : Matrix (Fin d) (Fin d) ℂ) {p : ℝ} (hp : 1 ≤ p) :
    (∑' n : ℕ, (singularValue (opOf u X) n) ^ p) =
      ((Xᴴ * X).charpoly.roots.map fun z : ℂ => (max z.re 0 : ℝ) ^ (p / 2)).sum := by
  let G : Matrix (Fin d) (Fin d) ℂ := Xᴴ * X
  have hG : G.IsHermitian := by
    dsimp only [G]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  let ev : Fin d → ℝ := hG.eigenvalues
  let eb : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) := hG.eigenvectorBasis
  have hev_nn : ∀ i : Fin d, 0 ≤ ev i := by
    intro i
    dsimp only [ev]
    rw [hG.eigenvalues_eq i]
    have hdot : dotProduct (star ⇑(eb i)) (G *ᵥ ⇑(eb i)) =
        dotProduct (star (X *ᵥ ⇑(eb i))) (X *ᵥ ⇑(eb i)) := by
      dsimp only [G]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
    rw [hdot, dotProduct]
    change 0 ≤ Complex.re (∑ k : Fin d, star (X *ᵥ ⇑(eb i)) k * (X *ᵥ ⇑(eb i)) k)
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    simp only [Pi.star_apply, Complex.star_def]
    rw [mul_comm, Complex.mul_conj]
    simp [Complex.normSq_nonneg]
  let e : Fin d → H := fun i => ∑ j : Fin d, (eb i j) • u j
  have he_inner : ∀ i₁ i₂ : Fin d, inner ℂ (e i₁) (e i₂) = if i₁ = i₂ then 1 else 0 := by
    intro i₁ i₂
    dsimp only [e]
    rw [sum_inner]
    have hterm : ∀ j : Fin d, inner ℂ (eb i₁ j • u j) (∑ k : Fin d, eb i₂ k • u k) =
        star (eb i₁ j) * eb i₂ j := by
      intro j
      rw [inner_smul_left, inner_sum]
      simp_rw [inner_smul_right]
      rw [Finset.sum_eq_single j]
      · rw [orthonormal_inner_self hu j, mul_one]; rfl
      · intro k _ hkj; rw [hu.2 hkj.symm, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hterm]
    have hinner_eb : (∑ j : Fin d, star (eb i₁ j) * eb i₂ j) = inner ℂ (eb i₁) (eb i₂) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]; rfl
    rw [hinner_eb]
    by_cases h : i₁ = i₂
    · subst h; rw [if_pos rfl, orthonormal_inner_self eb.orthonormal i₁]
    · rw [if_neg h, eb.orthonormal.2 h]
  have hre_self : ∀ z : H, Complex.re (inner ℂ z z) = ‖z‖ ^ 2 := fun z => by
    rw [inner_self_eq_norm_sq_to_K]; simp [complex_re_ofReal_sq]
  have he_ortho : Orthonormal ℂ e := by
    refine ⟨fun i => ?_, fun i j hij => by dsimp only; rw [he_inner, if_neg hij]⟩
    have h := he_inner i i
    rw [if_pos rfl] at h
    have hre := congrArg Complex.re h
    rw [hre_self (e i), Complex.one_re] at hre
    nlinarith [norm_nonneg (e i)]
  have hop_e : ∀ i : Fin d, opOf u X (e i) = ∑ k : Fin d, (X *ᵥ ⇑(eb i)) k • u k := by
    intro i
    rw [opOf_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    dsimp only [e]
    rw [inner_sum]
    simp_rw [inner_smul_right]
    rw [Finset.sum_eq_single j]
    · rw [orthonormal_inner_self hu j, mul_one]
    · intro l _ hlj; rw [hu.2 hlj.symm, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hop_inner : ∀ i₁ i₂ : Fin d,
      inner ℂ (opOf u X (e i₁)) (opOf u X (e i₂)) =
        (ev i₂ : ℂ) * (if i₁ = i₂ then 1 else 0) := by
    intro i₁ i₂
    rw [hop_e i₁, hop_e i₂, sum_inner]
    have hterm : ∀ k : Fin d,
        inner ℂ ((X *ᵥ ⇑(eb i₁)) k • u k) (∑ l : Fin d, (X *ᵥ ⇑(eb i₂)) l • u l) =
          star ((X *ᵥ ⇑(eb i₁)) k) * (X *ᵥ ⇑(eb i₂)) k := by
      intro k
      rw [inner_smul_left, inner_sum]
      simp_rw [inner_smul_right]
      rw [Finset.sum_eq_single k]
      · rw [orthonormal_inner_self hu k, mul_one]; rfl
      · intro l _ hlk; rw [hu.2 hlk.symm, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hterm]
    have hdot : (∑ k : Fin d, star ((X *ᵥ ⇑(eb i₁)) k) * (X *ᵥ ⇑(eb i₂)) k) =
        dotProduct (star ⇑(eb i₁)) (G *ᵥ ⇑(eb i₂)) := by
      change dotProduct (star (X *ᵥ ⇑(eb i₁))) (X *ᵥ ⇑(eb i₂)) = _
      dsimp only [G]
      rw [← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    rw [hdot, hG.mulVec_eigenvectorBasis i₂]
    dsimp only [ev, eb]
    have hsmul : dotProduct (star ⇑(hG.eigenvectorBasis i₁))
        (hG.eigenvalues i₂ • ⇑(hG.eigenvectorBasis i₂)) =
        (hG.eigenvalues i₂ : ℂ) * inner ℂ (hG.eigenvectorBasis i₁) (hG.eigenvectorBasis i₂) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), dotProduct_smul, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    rw [hsmul]
    congr 1
    by_cases h : i₁ = i₂
    · subst h; rw [if_pos rfl, orthonormal_inner_self hG.eigenvectorBasis.orthonormal i₁]
    · rw [if_neg h, hG.eigenvectorBasis.orthonormal.2 h]
  have hop_expand : ∀ x : H, opOf u X x = ∑ i : Fin d, inner ℂ (e i) x • opOf u X (e i) := by
    intro x
    have hbasis : ∀ j : Fin d, inner ℂ (u j) x = ∑ i : Fin d, inner ℂ (e i) x * eb i j := by
      intro j
      let c : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun k : Fin d => inner ℂ (u k) x)
      have hrepr := eb.sum_repr' c
      have hcoord := congrFun (congrArg WithLp.ofLp hrepr) j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hcoord
      have hcj : c j = inner ℂ (u j) x := rfl
      rw [← hcj, ← hcoord]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      dsimp only [e]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_left, mul_comm]; rfl
    rw [opOf_apply]
    simp_rw [hbasis]
    have h1 : ∀ k : Fin d,
        (∑ j : Fin d, X k j * ∑ i : Fin d, inner ℂ (e i) x * eb i j) =
        ∑ i : Fin d, inner ℂ (e i) x * (X *ᵥ ⇑(eb i)) k := by
      intro k
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hop_e i, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [smul_smul]
  have hparseval : ∀ x : H, ∑ i : Fin d, ‖inner ℂ (e i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    intro x
    have hnn : 0 ≤ ‖x - ∑ i : Fin d, inner ℂ (e i) x • e i‖ ^ 2 := sq_nonneg _
    have hexp : ‖x - ∑ i : Fin d, inner ℂ (e i) x • e i‖ ^ 2 =
        ‖x‖ ^ 2 - ∑ i : Fin d, ‖inner ℂ (e i) x‖ ^ 2 := by
      have hinner_sub : inner ℂ (x - ∑ i : Fin d, inner ℂ (e i) x • e i)
          (x - ∑ i : Fin d, inner ℂ (e i) x • e i) =
          inner ℂ x x - ∑ i : Fin d, ((‖inner ℂ (e i) x‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right]
        have h1 : inner ℂ x (∑ i : Fin d, inner ℂ (e i) x • e i) =
            ∑ i : Fin d, ((‖inner ℂ (e i) x‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_right, ← inner_conj_symm x (e i), Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
        have h2 : inner ℂ (∑ i : Fin d, inner ℂ (e i) x • e i) x =
            ∑ i : Fin d, ((‖inner ℂ (e i) x‖ ^ 2 : ℝ) : ℂ) := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_left, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h3 : inner ℂ (∑ i : Fin d, inner ℂ (e i) x • e i)
            (∑ j : Fin d, inner ℂ (e j) x • e j) =
            ∑ i : Fin d, ((‖inner ℂ (e i) x‖ ^ 2 : ℝ) : ℂ) := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_left, inner_sum]
          simp_rw [inner_smul_right]
          rw [Finset.sum_eq_single i]
          · rw [he_inner, if_pos rfl, mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · intro j _ hji; rw [he_inner, if_neg hji.symm, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [h1, h2, h3]; abel
      have hre := congrArg Complex.re hinner_sub
      rw [hre_self, Complex.sub_re, hre_self, Complex.re_sum] at hre
      simpa [complex_re_ofReal_sq] using hre
    linarith
  -- Sort eigenvalues in non-increasing order via `Tuple.sort (-ev)`
  let σ : Equiv.Perm (Fin d) := Tuple.sort (fun i : Fin d => -ev i)
  have hσ_anti : Antitone (fun k : Fin d => ev (σ k)) := by
    intro i j hij
    have hm := Tuple.monotone_sort (fun i : Fin d => -ev i) hij
    dsimp only [Function.comp_apply] at hm
    linarith
  let s : Fin d → ℝ := fun k => Real.sqrt (ev (σ k))
  have hs_nn : ∀ k : Fin d, 0 ≤ s k := fun k => Real.sqrt_nonneg _
  have hnorm_sum_op : ∀ (S : Finset (Fin d)) (α : Fin d → ℂ),
      ‖∑ k ∈ S, α k • opOf u X (e (σ k))‖ ^ 2 = ∑ k ∈ S, ev (σ k) * ‖α k‖ ^ 2 := by
    intro S α
    have hinner : inner ℂ (∑ k ∈ S, α k • opOf u X (e (σ k)))
        (∑ l ∈ S, α l • opOf u X (e (σ l))) =
        ∑ k ∈ S, (ev (σ k) : ℂ) * ((‖α k‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [inner_smul_left, inner_sum]
      simp_rw [inner_smul_right]
      rw [Finset.sum_eq_single k]
      · rw [hop_inner, if_pos rfl, mul_one]
        have hmul : (starRingEnd ℂ) (α k) * (α k * (ev (σ k) : ℂ)) =
            (ev (σ k) : ℂ) * (α k * (starRingEnd ℂ) (α k)) := by ring
        rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro l _ hlk
        rw [hop_inner, if_neg (fun h => hlk (σ.injective h.symm)), mul_zero, mul_zero]
      · intro hnk; exact absurd hk hnk
    have hre := congrArg Complex.re hinner
    rw [hre_self, Complex.re_sum] at hre
    simpa [← Complex.ofReal_mul, complex_re_ofReal_sq] using hre
  -- Prove `singularValue (opOf u X) n = s ⟨n, h⟩` for every `n < d`
  have hsv_eq : ∀ (n : ℕ) (h : n < d), singularValue (opOf u X) n = s ⟨n, h⟩ := by
    intro n h
    refine le_antisymm ?_ ?_
    · -- Upper bound: truncate to top `n` singular vectors
      let B : H →L[ℂ] H := ∑ k : Fin n,
        ContinuousLinearMap.smulRight (innerSL ℂ (e (σ (Fin.castLE h.le k))))
          (opOf u X (e (σ (Fin.castLE h.le k))))
      have hB_le : B.toLinearMap.range ≤
          Submodule.span ℂ (Set.range fun k : Fin n => opOf u X (e (σ (Fin.castLE h.le k)))) := by
        rintro y ⟨x, rfl⟩
        dsimp only [B]
        simp only [ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
        exact Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      have : FiniteDimensional ℂ (Submodule.span ℂ
          (Set.range fun k : Fin n => opOf u X (e (σ (Fin.castLE h.le k))))) :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
      have hfd : FiniteDimensional ℂ B.toLinearMap.range :=
        FiniteDimensional.of_injective (Submodule.inclusion hB_le) (Submodule.inclusion_injective hB_le)
      have hfr : Module.finrank ℂ B.toLinearMap.range ≤ n := by
        have h1 := Submodule.finrank_mono hB_le
        have h2 := finrank_span_le_card (R := ℂ)
          (Set.range fun k : Fin n => opOf u X (e (σ (Fin.castLE h.le k))))
        have hcard : (Set.range fun k : Fin n => opOf u X (e (σ (Fin.castLE h.le k)))).toFinset.card ≤ n := by
          have heq : (Set.range fun k : Fin n => opOf u X (e (σ (Fin.castLE h.le k)))).toFinset =
              Finset.univ.image (fun k : Fin n => opOf u X (e (σ (Fin.castLE h.le k)))) := by
            ext z; simp
          rw [heq]
          exact Finset.card_image_le.trans (by simp)
        exact h1.trans (h2.trans hcard)
      refine (singularValue_le_norm_sub (opOf u X) B n hfd hfr).trans ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (hs_nn ⟨n, h⟩) fun x => ?_
      let tail : Finset (Fin d) := Finset.univ.filter fun k : Fin d => n ≤ k.val
      have hdiff : (opOf u X - B) x = ∑ k ∈ tail, inner ℂ (e (σ k)) x • opOf u X (e (σ k)) := by
        rw [_root_.sub_apply, hop_expand x]
        rw [← Equiv.sum_comp σ (fun i : Fin d => inner ℂ (e i) x • opOf u X (e i))]
        have hB_eq : B x = ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ n ≤ k.val),
            inner ℂ (e (σ k)) x • opOf u X (e (σ k)) := by
          dsimp only [B]
          simp only [FunLike.coe_sum, Finset.sum_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
          refine Finset.sum_nbij (fun k : Fin n => Fin.castLE h.le k) ?_ ?_ ?_ ?_
          · intro k _; simp [Fin.castLE]
          · intro k₁ _ k₂ _ heq
            exact Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val heq)
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
            exact ⟨⟨k.val, hk⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
          · intro _ _; rfl
        rw [hB_eq]
        have hsum_split := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : Fin d => n ≤ k.val) (fun k : Fin d => inner ℂ (e (σ k)) x • opOf u X (e (σ k)))
        rw [← hsum_split]
        abel
      have hsq : ‖(opOf u X - B) x‖ ^ 2 ≤ (s ⟨n, h⟩ * ‖x‖) ^ 2 := by
        rw [hdiff, hnorm_sum_op]
        have hle1 : ∑ k ∈ tail, ev (σ k) * ‖inner ℂ (e (σ k)) x‖ ^ 2 ≤
            ∑ k ∈ tail, ev (σ ⟨n, h⟩) * ‖inner ℂ (e (σ k)) x‖ ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hnk : (⟨n, h⟩ : Fin d) ≤ k := (Finset.mem_filter.mp hk).2
          exact mul_le_mul_of_nonneg_right (hσ_anti hnk) (sq_nonneg _)
        have hle2 : ∑ k ∈ tail, ‖inner ℂ (e (σ k)) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          calc ∑ k ∈ tail, ‖inner ℂ (e (σ k)) x‖ ^ 2
              ≤ ∑ k : Fin d, ‖inner ℂ (e (σ k)) x‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => sq_nonneg _
            _ = ∑ i : Fin d, ‖inner ℂ (e i) x‖ ^ 2 :=
                Equiv.sum_comp σ (fun i : Fin d => ‖inner ℂ (e i) x‖ ^ 2)
            _ ≤ ‖x‖ ^ 2 := hparseval x
        rw [← Finset.mul_sum] at hle1
        calc ∑ k ∈ tail, ev (σ k) * ‖inner ℂ (e (σ k)) x‖ ^ 2
            ≤ ev (σ ⟨n, h⟩) * ∑ k ∈ tail, ‖inner ℂ (e (σ k)) x‖ ^ 2 := hle1
          _ ≤ ev (σ ⟨n, h⟩) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hle2 (hev_nn _)
          _ = (s ⟨n, h⟩ * ‖x‖) ^ 2 := by
              dsimp only [s]; rw [mul_pow, Real.sq_sqrt (hev_nn _)]
      nlinarith [norm_nonneg ((opOf u X - B) x), mul_nonneg (hs_nn ⟨n, h⟩) (norm_nonneg x)]
    · -- Lower bound: `(n + 1)`-dim subspace `W` meets `ker B` nontrivially
      refine le_csInf (singularValue_set_nonempty (opOf u X) n) ?_
      rintro r ⟨B, hfd, hfr, rfl⟩
      have : FiniteDimensional ℂ B.toLinearMap.range := hfd
      let v : Fin (n + 1) → H := fun k => e (σ (Fin.castLE h k))
      have hv_ortho : Orthonormal ℂ v := by
        refine ⟨fun k => he_ortho.1 _, fun k₁ k₂ hne => he_ortho.2 fun heq => hne ?_⟩
        exact Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val (σ.injective heq))
      let W : Submodule ℂ H := Submodule.span ℂ (Set.range v)
      have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
      have hW_dim : Module.finrank ℂ W = n + 1 := by
        rw [finrank_span_eq_card hv_ortho.linearIndependent, Fintype.card_fin]
      let BW : W →ₗ[ℂ] H := B.toLinearMap.comp W.subtype
      have hBW_le : BW.range ≤ B.toLinearMap.range := by
        rintro y ⟨w, rfl⟩; exact ⟨w.1, rfl⟩
      have hBW_fr : Module.finrank ℂ BW.range ≤ n :=
        (Submodule.finrank_mono hBW_le).trans hfr
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker BW) := by
        have hrk := LinearMap.finrank_range_add_finrank_ker BW
        omega
      have hker_nt : ∃ w : W, w ≠ 0 ∧ BW w = 0 := by
        by_contra hall
        push Not at hall
        have hbot : LinearMap.ker BW = ⊥ := by
          ext w
          simp only [LinearMap.mem_ker, Submodule.mem_bot]
          exact ⟨fun hw => by_contra fun hne => hall w hne hw, fun hw => by rw [hw, map_zero]⟩
        rw [hbot] at hker_pos
        simp at hker_pos
      rcases hker_nt with ⟨⟨w, hwW⟩, hw_ne0, hBw0⟩
      have hw_ne : w ≠ 0 := fun h => hw_ne0 (Subtype.ext h)
      have hBw : B w = 0 := hBw0
      -- Express `w ∈ W` in the orthonormal basis `v`
      have hw_eq : w = ∑ k : Fin (n + 1), inner ℂ (v k) w • v k := by
        have hmem : ∀ z ∈ W, z = ∑ k : Fin (n + 1), inner ℂ (v k) z • v k := by
          intro z hz
          refine Submodule.span_induction
            (p := fun z _ => z = ∑ k : Fin (n + 1), inner ℂ (v k) z • v k) ?_ ?_ ?_ ?_ hz
          · rintro _ ⟨k₀, rfl⟩
            rw [Finset.sum_eq_single k₀]
            · rw [orthonormal_inner_self hv_ortho k₀, one_smul]
            · intro k _ hk; rw [hv_ortho.2 hk, zero_smul]
            · intro hk; exact absurd (Finset.mem_univ k₀) hk
          · simp
          · intro z₁ z₂ _ _ h1 h2
            simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib]
            rw [← h1, ← h2]
          · intro c z _ hz
            simp_rw [inner_smul_right, mul_smul]
            rw [← Finset.smul_sum, ← hz]
        exact hmem w hwW
      let head : Finset (Fin d) := Finset.univ.filter fun k : Fin d => k.val ≤ n
      have hnorm_w_sq : ‖w‖ ^ 2 = ∑ k ∈ head, ‖inner ℂ (e (σ k)) w‖ ^ 2 := by
        have h1 : inner ℂ w w = ∑ k : Fin (n + 1), ((‖inner ℂ (v k) w‖ ^ 2 : ℝ) : ℂ) := by
          calc inner ℂ w w = inner ℂ (∑ k : Fin (n + 1), inner ℂ (v k) w • v k) w := by
                rw [← hw_eq]
            _ = ∑ k : Fin (n + 1), ((‖inner ℂ (v k) w‖ ^ 2 : ℝ) : ℂ) := by
                rw [sum_inner]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [inner_smul_left, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hre := congrArg Complex.re h1
        rw [hre_self, Complex.re_sum] at hre
        have hsum_eq : (∑ k : Fin (n + 1), ‖inner ℂ (v k) w‖ ^ 2) =
            ∑ k ∈ head, ‖inner ℂ (e (σ k)) w‖ ^ 2 := by
          refine Finset.sum_nbij (fun k : Fin (n + 1) => Fin.castLE h k) ?_ ?_ ?_ ?_
          · intro k _; simp [head, Fin.castLE]; omega
          · intro k₁ _ k₂ _ heq
            exact Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val heq)
          · intro k hk
            simp only [Finset.mem_coe, head, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact ⟨⟨k.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
          · intro _ _; rfl
        rw [← hsum_eq]
        simpa [complex_re_ofReal_sq] using hre
      have hop_w : opOf u X w = ∑ k ∈ head, inner ℂ (e (σ k)) w • opOf u X (e (σ k)) := by
        conv_lhs => rw [hw_eq]
        rw [map_sum]
        simp_rw [map_smul]
        refine Finset.sum_nbij (fun k : Fin (n + 1) => Fin.castLE h k) ?_ ?_ ?_ ?_
        · intro k _; simp [head, Fin.castLE]; omega
        · intro k₁ _ k₂ _ heq
          exact Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val heq)
        · intro k hk
          simp only [Finset.mem_coe, head, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨⟨k.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
        · intro _ _; rfl
      have hsq_ge : (s ⟨n, h⟩ * ‖w‖) ^ 2 ≤ ‖(opOf u X - B) w‖ ^ 2 := by
        rw [_root_.sub_apply, hBw, sub_zero, hop_w, hnorm_sum_op]
        have hge : ∑ k ∈ head, ev (σ ⟨n, h⟩) * ‖inner ℂ (e (σ k)) w‖ ^ 2 ≤
            ∑ k ∈ head, ev (σ k) * ‖inner ℂ (e (σ k)) w‖ ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkn : k ≤ ⟨n, h⟩ := (Finset.mem_filter.mp hk).2
          exact mul_le_mul_of_nonneg_right (hσ_anti hkn) (sq_nonneg _)
        rw [← Finset.mul_sum, ← hnorm_w_sq] at hge
        calc (s ⟨n, h⟩ * ‖w‖) ^ 2 = ev (σ ⟨n, h⟩) * ‖w‖ ^ 2 := by
              dsimp only [s]; rw [mul_pow, Real.sq_sqrt (hev_nn _)]
          _ ≤ ∑ k ∈ head, ev (σ k) * ‖inner ℂ (e (σ k)) w‖ ^ 2 := hge
      have hnorm_w_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have h1 : s ⟨n, h⟩ * ‖w‖ ≤ ‖(opOf u X - B) w‖ := by
        nlinarith [mul_nonneg (hs_nn ⟨n, h⟩) hnorm_w_pos.le, norm_nonneg ((opOf u X - B) w)]
      have h2 : ‖(opOf u X - B) w‖ ≤ ‖opOf u X - B‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ w
      exact le_of_mul_le_mul_right (h1.trans h2) hnorm_w_pos
  -- Sum over `n : ℕ` and match with `G.charpoly.roots`
  have htsum : (∑' n : ℕ, (singularValue (opOf u X) n) ^ p) = ∑ i : Fin d, (ev i) ^ (p / 2) := by
    rw [tsum_eq_sum (s := Finset.range d) fun n hn => by
      simp only [Finset.mem_range, not_lt] at hn
      rw [singularValue_opOf_eq_zero_of_ge u X hn, Real.zero_rpow (by linarith)]]
    rw [Finset.sum_range]
    have hrew : (∑ k : Fin d, (singularValue (opOf u X) k.val) ^ p) =
        ∑ k : Fin d, (ev (σ k)) ^ (p / 2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsv_eq k.val k.isLt]
      dsimp only [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hev_nn _)]
      congr 1; ring
    rw [hrew]
    exact Equiv.sum_comp σ (fun i : Fin d => (ev i) ^ (p / 2))
  rw [htsum]
  change _ = ((G.charpoly.roots.map fun z : ℂ => (max z.re 0 : ℝ) ^ (p / 2)).sum)
  rw [hG.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  change ∑ i : Fin d, (ev i) ^ (p / 2) =
    ∑ i : Fin d, (max ((ev i : ℂ)).re 0 : ℝ) ^ (p / 2)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.ofReal_re, max_eq_left (hev_nn i)]

/-- Non-singular complex pencil perturbation of arbitrary `d × d` matrices within `η > 0`. -/
lemma exists_nonsingular_matrix_approx {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ M' N' : Matrix (Fin d) (Fin d) ℂ,
      (∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ((b : ℂ) • M' - (a : ℂ) • N').det ≠ 0) ∧
      (∑ i : Fin d, ∑ j : Fin d, ‖(M' - M) i j‖ ≤ η) ∧
      (∑ i : Fin d, ∑ j : Fin d, ‖(N' - N) i j‖ ≤ η) := by
  let r₁ : ℝ := η / (d + 1 : ℝ)
  have hr₁ : 0 < r₁ := by positivity
  let bad₁ : Set ℝ := (fun z : ℂ => -z.re) '' (M.charpoly.roots.toFinset : Set ℂ)
  have hbad₁_fin : bad₁.Finite := (Finset.finite_toSet _).image _
  obtain ⟨δ, hδ_mem, hδ_not⟩ := ((Set.Ioc_infinite hr₁).sdiff hbad₁_fin).nonempty
  have hδ_pos : 0 < δ := hδ_mem.1
  have hδ_le : δ ≤ r₁ := hδ_mem.2
  let M' : Matrix (Fin d) (Fin d) ℂ := M + (δ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hM'_det : M'.det ≠ 0 := by
    intro h0
    have hmat : ((-δ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - M = -M' := by
      dsimp only [M']; simp only [Complex.ofReal_neg, neg_smul]; abel
    have hdet0 : (((-δ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - M).det = 0 := by
      rw [hmat, Matrix.det_neg, h0, mul_zero]
    rw [det_sub_eq_prod_roots] at hdet0
    rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hdet0) with ⟨z, hz, hzeq⟩
    apply hδ_not
    refine ⟨z, Multiset.mem_toFinset.mpr hz, ?_⟩
    have := congrArg Complex.re hzeq
    simp at this
    linarith
  have hM'_diff : ∑ i : Fin d, ∑ j : Fin d, ‖(M' - M) i j‖ ≤ η := by
    have hsub : M' - M = (δ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      dsimp only [M']; abel
    rw [hsub]
    have hrow : ∀ i : Fin d, ∑ j : Fin d, ‖((δ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) i j‖ = δ := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp [Complex.norm_real, abs_of_pos hδ_pos]
      · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc (d : ℝ) * δ ≤ (d : ℝ) * (η / (d + 1 : ℝ)) := mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg d)
      _ = η * ((d : ℝ) / (d + 1 : ℝ)) := by ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hη.le
      _ = η := mul_one η
  let K : Matrix (Fin d) (Fin d) ℂ := M'⁻¹ * N
  let CM : ℝ := (∑ i : Fin d, ∑ j : Fin d, ‖M' i j‖) + 1
  have hCM : 0 < CM := by
    dsimp only [CM]
    have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖M' i j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  let r₂ : ℝ := η / CM
  have hr₂ : 0 < r₂ := by positivity
  let bad₂ : Set ℝ := (fun z : ℂ => -z.im) '' (K.charpoly.roots.toFinset : Set ℂ)
  have hbad₂_fin : bad₂.Finite := (Finset.finite_toSet _).image _
  obtain ⟨ε, hε_mem, hε_not⟩ := ((Set.Ioc_infinite hr₂).sdiff hbad₂_fin).nonempty
  have hε_pos : 0 < ε := hε_mem.1
  have hε_le : ε ≤ r₂ := hε_mem.2
  let N' : Matrix (Fin d) (Fin d) ℂ := N + ((ε : ℂ) * Complex.I) • M'
  refine ⟨M', N', ?_, hM'_diff, ?_⟩
  · intro a b hab
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := hab.resolve_left (not_not.mpr rfl)
      simp only [Complex.ofReal_zero, zero_smul, sub_zero, Matrix.det_smul, Fintype.card_fin]
      exact mul_ne_zero (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hb)) hM'_det
    · let z : ℂ := ((b / a : ℝ) : ℂ) - (ε : ℂ) * Complex.I
      have hfac : (b : ℂ) • M' - (a : ℂ) • N' =
          (a : ℂ) • (M' * (z • (1 : Matrix (Fin d) (Fin d) ℂ) - K)) := by
        have hM'inv : M' * M'⁻¹ = 1 := Matrix.mul_nonsing_inv M' (isUnit_iff_ne_zero.mpr hM'_det)
        have hstep : M' * (z • (1 : Matrix (Fin d) (Fin d) ℂ) - K) = z • M' - N := by
          dsimp only [K]
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hM'inv, Matrix.one_mul]
        rw [hstep, smul_sub, smul_smul]
        have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
        have hcoef : (a : ℂ) * z = (b : ℂ) - (a : ℂ) * ((ε : ℂ) * Complex.I) := by
          dsimp only [z]; push_cast; field_simp
        rw [hcoef, sub_smul]
        dsimp only [N']
        rw [smul_add (a : ℂ), smul_smul (a : ℂ)]
        abel
      rw [hfac, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin]
      refine mul_ne_zero (pow_ne_zero d (Complex.ofReal_ne_zero.mpr ha))
        (mul_ne_zero hM'_det ?_)
      intro h0
      rw [det_sub_eq_prod_roots] at h0
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨w, hw, hweq⟩
      apply hε_not
      refine ⟨w, Multiset.mem_toFinset.mpr hw, ?_⟩
      have him := congrArg Complex.im hweq
      simp only [z, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub, Complex.zero_im] at him
      linarith
  · have hsub : N' - N = ((ε : ℂ) * Complex.I) • M' := by dsimp only [N']; abel
    rw [hsub]
    have hnorm_c : ‖(ε : ℂ) * Complex.I‖ = ε := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hε_pos]
    have hent : ∀ i j : Fin d, ‖(((ε : ℂ) * Complex.I) • M') i j‖ = ε * ‖M' i j‖ := fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hnorm_c]
    simp_rw [hent, ← Finset.mul_sum]
    calc ε * ∑ i : Fin d, ∑ j : Fin d, ‖M' i j‖
        ≤ (η / CM) * ∑ i : Fin d, ∑ j : Fin d, ‖M' i j‖ :=
          mul_le_mul_of_nonneg_right hε_le
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ = η * ((∑ i : Fin d, ∑ j : Fin d, ‖M' i j‖) / CM) := by ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one hCM).mpr (by dsimp only [CM]; linarith)) hη.le
      _ = η := mul_one η

/-- Mean-value Lipschitz bound `|x^p - y^p| ≤ p * M^(p - 1) * |x - y|` for `0 ≤ x, y ≤ M` and `p ≥ 1`. -/
lemma abs_rpow_sub_rpow_le {p M x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxM : x ≤ M) (hyM : y ≤ M) :
    |x ^ p - y ^ p| ≤ p * M ^ (p - 1) * |x - y| := by
  have hordered : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ M →
      v ^ p - u ^ p ≤ p * M ^ (p - 1) * (v - u) := by
    intro u v hu huv hvM
    by_cases hEq : u = v
    · subst hEq; simp
    · have hlt : u < v := lt_of_le_of_ne huv hEq
      have hcont : ContinuousOn (fun t : ℝ => t ^ p) (Set.Icc u v) :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo u v, HasDerivAt (fun t : ℝ => t ^ p) (p * t ^ (p - 1)) t := by
        intro t ht
        exact Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hu ht.1).ne')
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ p)
        (fun t : ℝ => p * t ^ (p - 1)) hlt hcont hderiv
      have hc_pos : 0 ≤ c := le_trans hu hc.1.le
      have hc_le : c ≤ M := le_trans hc.2.le hvM
      have hslope : v ^ p - u ^ p = p * c ^ (p - 1) * (v - u) := by
        have hvu : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
        rw [hc_eq, div_mul_cancel₀ _ hvu]
      rw [hslope]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr huv)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc_pos hc_le (by linarith)) (by linarith)
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx hxy (by linarith))),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hordered x y hx hxy hyM
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy hyx (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hordered y x hy hyx hxM

/-- Master Section 5 theorem: any two Schatten-`p` operators on a separable Hilbert space have a
sequence of nonnegative integrable polar densities `w_k` on `(-π, π)` approximating the Schatten-`p`
plane norm pointwise at every `(a, b) ∈ ℝ²`. -/
lemma exists_polar_density_seq [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {p : ℝ} (hp : 1 ≤ p) {A B : H →L[ℂ] H} (hA : InSchatten p A) (hB : InSchatten p B) :
    ∃ w : ℕ → ℝ → ℝ, (∀ k θ, 0 ≤ w k θ) ∧ (∀ k, IntegrableOn (w k) (Set.Ioo (-π) π)) ∧
      ∀ a b : ℝ, Tendsto (fun k => ∫ θ in Set.Ioo (-π) π,
          |a * Real.cos θ + b * Real.sin θ| ^ p * w k θ) atTop
        (𝓝 (∑' n : ℕ, (singularValue ((a : ℂ) • A + (b : ℂ) • B) n) ^ p)) := by
  obtain ⟨d, u, P, hu, hP_form, hP_norm, hP_sa, hP_strong⟩ :=
    exists_exhausting_orthonormal_proj (H := H)
  let η : ℕ → ℝ := fun k => 1 / ((d k + 1 : ℝ) * (k + 1 : ℝ))
  have hη_pos : ∀ k, 0 < η k := fun k => by dsimp only [η]; positivity
  have happrox : ∀ k, ∃ M' N' : Matrix (Fin (d k)) (Fin (d k)) ℂ,
      (∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ((b : ℂ) • M' - (a : ℂ) • N').det ≠ 0) ∧
      (∑ i : Fin (d k), ∑ j : Fin (d k), ‖(M' - matOf (u k) A) i j‖ ≤ η k) ∧
      (∑ i : Fin (d k), ∑ j : Fin (d k), ‖(N' - matOf (u k) B) i j‖ ≤ η k) :=
    fun k => exists_nonsingular_matrix_approx (matOf (u k) A) (matOf (u k) B) (hη_pos k)
  let M' : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ := fun k => Classical.choose (happrox k)
  let N' : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ := fun k => Classical.choose (Classical.choose_spec (happrox k))
  have hMN'_spec : ∀ k,
      (∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ((b : ℂ) • M' k - (a : ℂ) • N' k).det ≠ 0) ∧
      (∑ i : Fin (d k), ∑ j : Fin (d k), ‖(M' k - matOf (u k) A) i j‖ ≤ η k) ∧
      (∑ i : Fin (d k), ∑ j : Fin (d k), ‖(N' k - matOf (u k) B) i j‖ ≤ η k) :=
    fun k => Classical.choose_spec (Classical.choose_spec (happrox k))
  have hpolar : ∀ k, ∃ wk : ℝ → ℝ, (∀ θ, 0 ≤ wk θ) ∧ IntegrableOn wk (Set.Ioo (-π) π) ∧
      ∀ a b : ℝ,
        ((((a : ℂ) • M' k + (b : ℂ) • N' k)ᴴ * ((a : ℂ) • M' k + (b : ℂ) • N' k)).charpoly.roots.map
          fun z : ℂ => (max z.re 0 : ℝ) ^ (p / 2)).sum =
        ∫ θ in Set.Ioo (-π) π, |a * Real.cos θ + b * Real.sin θ| ^ p * wk θ :=
    fun k => finite_nonsingular_polar_rep (M' k) (N' k) (hMN'_spec k).1 hp
  let w : ℕ → ℝ → ℝ := fun k => Classical.choose (hpolar k)
  have hw_spec : ∀ k, (∀ θ, 0 ≤ w k θ) ∧ IntegrableOn (w k) (Set.Ioo (-π) π) ∧
      ∀ a b : ℝ,
        ((((a : ℂ) • M' k + (b : ℂ) • N' k)ᴴ * ((a : ℂ) • M' k + (b : ℂ) • N' k)).charpoly.roots.map
          fun z : ℂ => (max z.re 0 : ℝ) ^ (p / 2)).sum =
        ∫ θ in Set.Ioo (-π) π, |a * Real.cos θ + b * Real.sin θ| ^ p * w k θ :=
    fun k => Classical.choose_spec (hpolar k)
  refine ⟨w, fun k => (hw_spec k).1, fun k => (hw_spec k).2.1, fun a b => ?_⟩
  let T : H →L[ℂ] H := (a : ℂ) • A + (b : ℂ) • B
  have hT_schatten : InSchatten p T := inSchatten_real_linear hp hA hB a b
  have htend_proj : Tendsto (fun k => ∑' n : ℕ, (singularValue (P k ∘L T ∘L P k) n) ^ p) atTop
      (𝓝 (∑' n : ℕ, (singularValue T n) ^ p)) :=
    tendsto_tsum_singularValue_proj hp hT_schatten hP_norm hP_sa hP_strong
  -- Rewrite the `w k` integral as `∑' n, σ_n(opOf (u k) (a M'_k + b N'_k))^p`
  have hint_eq : ∀ k,
      (∫ θ in Set.Ioo (-π) π, |a * Real.cos θ + b * Real.sin θ| ^ p * w k θ) =
        ∑' n : ℕ, (singularValue (opOf (u k) ((a : ℂ) • M' k + (b : ℂ) • N' k)) n) ^ p := by
    intro k
    rw [← (hw_spec k).2.2 a b, ← eckart_young_mirsky_opOf (hu k) _ hp]
  simp_rw [hint_eq]
  -- Bound the perturbation error `|∑' σ_n(T'_k)^p - ∑' σ_n(T_k)^p| → 0`
  have hdiff_tend : Tendsto (fun k =>
      (∑' n : ℕ, (singularValue (opOf (u k) ((a : ℂ) • M' k + (b : ℂ) • N' k)) n) ^ p) -
      (∑' n : ℕ, (singularValue (P k ∘L T ∘L P k) n) ^ p)) atTop (𝓝 0) := by
    let C₀ : ℝ := (|a| + |b|) * (‖A‖ + ‖B‖ + 1)
    have hC₀_nn : 0 ≤ C₀ := by positivity
    have hconst_tend : Tendsto (fun k : ℕ =>
        p * C₀ ^ (p - 1) * (|a| + |b|) * (1 / (k + 1 : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using h0.const_mul (p * C₀ ^ (p - 1) * (|a| + |b|))
    refine squeeze_zero_norm (a := fun k : ℕ => p * C₀ ^ (p - 1) * (|a| + |b|) * (1 / (k + 1 : ℝ)))
      (fun k => ?_) hconst_tend
    let Xk : Matrix (Fin (d k)) (Fin (d k)) ℂ := (a : ℂ) • M' k + (b : ℂ) • N' k
    let Yk : Matrix (Fin (d k)) (Fin (d k)) ℂ := matOf (u k) T
    have hYk_op : opOf (u k) Yk = P k ∘L T ∘L P k := opOf_matOf_eq (hP_form k) T
    have hYk_lin : Yk = (a : ℂ) • matOf (u k) A + (b : ℂ) • matOf (u k) B := by
      ext i j
      dsimp only [Yk, matOf, T]
      simp
    have hnorm_diff : ‖opOf (u k) Xk - opOf (u k) Yk‖ ≤ (|a| + |b|) * η k := by
      have hsub : opOf (u k) Xk - opOf (u k) Yk =
          (a : ℂ) • opOf (u k) (M' k - matOf (u k) A) +
          (b : ℂ) • opOf (u k) (N' k - matOf (u k) B) := by
        have h1 : opOf (u k) Xk = (a : ℂ) • opOf (u k) (M' k) + (b : ℂ) • opOf (u k) (N' k) :=
          opOf_real_linear (u k) a b (M' k) (N' k)
        have h2 : opOf (u k) Yk =
            (a : ℂ) • opOf (u k) (matOf (u k) A) + (b : ℂ) • opOf (u k) (matOf (u k) B) := by
          rw [hYk_lin]; exact opOf_real_linear (u k) a b _ _
        have h3 : opOf (u k) (M' k - matOf (u k) A) =
            opOf (u k) (M' k) - opOf (u k) (matOf (u k) A) := by
          have := opOf_real_linear (u k) 1 (-1) (M' k) (matOf (u k) A)
          simpa [sub_eq_add_neg] using this
        have h4 : opOf (u k) (N' k - matOf (u k) B) =
            opOf (u k) (N' k) - opOf (u k) (matOf (u k) B) := by
          have := opOf_real_linear (u k) 1 (-1) (N' k) (matOf (u k) B)
          simpa [sub_eq_add_neg] using this
        rw [h1, h2, h3, h4, smul_sub, smul_sub]
        abel
      rw [hsub]
      calc ‖(a : ℂ) • opOf (u k) (M' k - matOf (u k) A) +
              (b : ℂ) • opOf (u k) (N' k - matOf (u k) B)‖
          ≤ ‖(a : ℂ) • opOf (u k) (M' k - matOf (u k) A)‖ +
            ‖(b : ℂ) • opOf (u k) (N' k - matOf (u k) B)‖ := norm_add_le _ _
        _ = |a| * ‖opOf (u k) (M' k - matOf (u k) A)‖ +
            |b| * ‖opOf (u k) (N' k - matOf (u k) B)‖ := by
              rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real]; rfl
        _ ≤ |a| * η k + |b| * η k :=
            add_le_add
              (mul_le_mul_of_nonneg_left ((opOf_norm_le (hu k) _).trans (hMN'_spec k).2.1) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left ((opOf_norm_le (hu k) _).trans (hMN'_spec k).2.2) (abs_nonneg _))
        _ = (|a| + |b|) * η k := by ring
    have hη_le1 : η k ≤ 1 := by
      dsimp only [η]
      exact (div_le_one (by positivity)).mpr (by nlinarith)
    have hT_norm : ‖T‖ ≤ (|a| + |b|) * (‖A‖ + ‖B‖) := by
      dsimp only [T]
      calc ‖(a : ℂ) • A + (b : ℂ) • B‖
          ≤ ‖(a : ℂ) • A‖ + ‖(b : ℂ) • B‖ := norm_add_le _ _
        _ = |a| * ‖A‖ + |b| * ‖B‖ := by rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real]; rfl
        _ ≤ (|a| + |b|) * (‖A‖ + ‖B‖) := by nlinarith [abs_nonneg a, abs_nonneg b, norm_nonneg A, norm_nonneg B]
    have hYk_norm : ‖opOf (u k) Yk‖ ≤ C₀ := by
      rw [hYk_op]
      calc ‖P k ∘L T ∘L P k‖
          ≤ ‖P k‖ * ‖T ∘L P k‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖T‖ * ‖P k‖) := mul_le_mul (hP_norm k) (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖T‖ * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hP_norm k) (norm_nonneg _)) zero_le_one
        _ = ‖T‖ := by ring
        _ ≤ C₀ := by dsimp only [C₀]; nlinarith [abs_nonneg a, abs_nonneg b]
    have hXk_norm : ‖opOf (u k) Xk‖ ≤ C₀ := by
      calc ‖opOf (u k) Xk‖ = ‖(opOf (u k) Xk - opOf (u k) Yk) + opOf (u k) Yk‖ := by congr 1; abel
        _ ≤ ‖opOf (u k) Xk - opOf (u k) Yk‖ + ‖opOf (u k) Yk‖ := norm_add_le _ _
        _ ≤ (|a| + |b|) * η k + ‖T‖ := by
            have hYleT : ‖opOf (u k) Yk‖ ≤ ‖T‖ := by
              rw [hYk_op]
              calc ‖P k ∘L T ∘L P k‖ ≤ ‖P k‖ * (‖T‖ * ‖P k‖) :=
                    (ContinuousLinearMap.opNorm_comp_le _ _).trans
                      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
                _ ≤ 1 * (‖T‖ * 1) := mul_le_mul (hP_norm k)
                    (mul_le_mul_of_nonneg_left (hP_norm k) (norm_nonneg _)) (by positivity) zero_le_one
                _ = ‖T‖ := by ring
            linarith
        _ ≤ (|a| + |b|) * 1 + (|a| + |b|) * (‖A‖ + ‖B‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hη_le1 (by positivity)) hT_norm
        _ = C₀ := by dsimp only [C₀]; ring
    rw [← hYk_op]
    rw [tsum_eq_sum (s := Finset.range (d k)) fun n hn => by
        simp only [Finset.mem_range, not_lt] at hn
        rw [singularValue_opOf_eq_zero_of_ge (u k) Xk hn, Real.zero_rpow (by linarith)],
      tsum_eq_sum (s := Finset.range (d k)) fun n hn => by
        simp only [Finset.mem_range, not_lt] at hn
        rw [singularValue_opOf_eq_zero_of_ge (u k) Yk hn, Real.zero_rpow (by linarith)],
      ← Finset.sum_sub_distrib, Real.norm_eq_abs]
    calc |∑ n ∈ Finset.range (d k),
            ((singularValue (opOf (u k) Xk) n) ^ p - (singularValue (opOf (u k) Yk) n) ^ p)|
        ≤ ∑ n ∈ Finset.range (d k),
            |(singularValue (opOf (u k) Xk) n) ^ p - (singularValue (opOf (u k) Yk) n) ^ p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range (d k), p * C₀ ^ (p - 1) * ((|a| + |b|) * η k) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hmv := abs_rpow_sub_rpow_le hp (singularValue_nonneg _ n) (singularValue_nonneg _ n)
            ((singularValue_le_norm _ n).trans hXk_norm) ((singularValue_le_norm _ n).trans hYk_norm)
          have hlip : |singularValue (opOf (u k) Xk) n - singularValue (opOf (u k) Yk) n| ≤
              (|a| + |b|) * η k :=
            (singularValue_lipschitz _ _ n).trans hnorm_diff
          exact hmv.trans (mul_le_mul_of_nonneg_left hlip (by positivity))
      _ = (d k : ℝ) * (p * C₀ ^ (p - 1) * ((|a| + |b|) * η k)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = p * C₀ ^ (p - 1) * (|a| + |b|) * ((d k : ℝ) / ((d k : ℝ) + 1) * (1 / ((k : ℝ) + 1))) := by
          dsimp only [η]; rw [div_eq_mul_inv, mul_inv]; ring
      _ ≤ p * C₀ ^ (p - 1) * (|a| + |b|) * (1 * (1 / ((k : ℝ) + 1))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)) (by positivity)
      _ = p * C₀ ^ (p - 1) * (|a| + |b|) * (1 / (k + 1 : ℝ)) := by ring
  have hsum_tend := hdiff_tend.add htend_proj
  dsimp only [T] at hsum_tend
  simpa using hsum_tend

end HilbertApprox

/-!
## Section 6: Step-Function Discretization, Helly Selection, & Main Theorem
-/

section HellyAndMain

open OMA.S_arxiv_2207_12812

/-- Helly selection theorem for a sequence of monotone functions valued in `[-π, π]`. -/
lemma helly_selection (θ : ℕ → ℝ → ℝ) (hmono : ∀ k, Monotone (θ k))
    (hbd : ∀ k u, θ k u ∈ Set.Icc (-π) π) :
    ∃ (φ : ℕ → ℕ) (θ_lim : ℝ → ℝ),
      StrictMono φ ∧ Monotone θ_lim ∧ (∀ u, θ_lim u ∈ Set.Icc (-π) π) ∧
      ∀ u : ℝ, ContinuousAt θ_lim u → Tendsto (fun k => θ (φ k) u) atTop (𝓝 (θ_lim u)) := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  -- Construct nested strictly increasing subsequences `seq m` converging at `q 0, ..., q (m-1)`
  let step : ∀ (m : ℕ), {f : ℕ → ℕ // StrictMono f} → {f : ℕ → ℕ // StrictMono f} := fun m s =>
    let hex := isCompact_Icc.tendsto_subseq (x := fun n => θ (s.1 n) (q m : ℝ)) (fun n => hbd _ _)
    let σ : ℕ → ℕ := Classical.choose (Classical.choose_spec hex).2
    have hσ : StrictMono σ := (Classical.choose_spec (Classical.choose_spec hex).2).1
    ⟨s.1 ∘ σ, s.2.comp hσ⟩
  let seq : ℕ → {f : ℕ → ℕ // StrictMono f} := fun m => Nat.rec ⟨id, strictMono_id⟩ step m
  have hseq_step : ∀ m, ∃ σ : ℕ → ℕ, StrictMono σ ∧ (seq (m + 1)).1 = (seq m).1 ∘ σ := by
    intro m
    let hex := isCompact_Icc.tendsto_subseq (x := fun n => θ ((seq m).1 n) (q m : ℝ)) (fun n => hbd _ _)
    exact ⟨Classical.choose (Classical.choose_spec hex).2,
      (Classical.choose_spec (Classical.choose_spec hex).2).1, rfl⟩
  have hseq_sub : ∀ m d, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (seq (m + d)).1 = (seq m).1 ∘ τ := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      rcases ih with ⟨τ, hτ, heq⟩
      rcases hseq_step (m + d) with ⟨σ, hσ, heq'⟩
      refine ⟨τ ∘ σ, hτ.comp hσ, ?_⟩
      rw [show m + (d + 1) = (m + d) + 1 by omega, heq', heq]
      rfl
  have hseq_conv : ∀ m, ∃ L ∈ Set.Icc (-π) π,
      Tendsto (fun n => θ ((seq (m + 1)).1 n) (q m : ℝ)) atTop (𝓝 L) := by
    intro m
    let hex := isCompact_Icc.tendsto_subseq (x := fun n => θ ((seq m).1 n) (q m : ℝ)) (fun n => hbd _ _)
    exact ⟨Classical.choose hex, (Classical.choose_spec hex).1,
      (Classical.choose_spec (Classical.choose_spec hex).2).2⟩
  -- Cantor diagonal `φ k := (seq k).1 k`
  let φ : ℕ → ℕ := fun k => (seq k).1 k
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    rcases hseq_step k with ⟨σ, hσ, heq⟩
    dsimp only [φ]
    rw [heq, Function.comp_apply]
    have hlt : k < σ (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (hσ.id_le (k + 1))
    exact (seq k).2 hlt
  have hrat_conv : ∀ r : ℚ, ∃ L ∈ Set.Icc (-π) π,
      Tendsto (fun k => θ (φ k) (r : ℝ)) atTop (𝓝 L) := by
    intro r
    obtain ⟨m, rfl⟩ := hq r
    obtain ⟨L, hLmem, hLconv⟩ := hseq_conv m
    refine ⟨L, hLmem, ?_⟩
    rw [Metric.tendsto_atTop] at hLconv ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hLconv ε hε
    refine ⟨max (m + 1) N, fun k hk => ?_⟩
    have hkm : m + 1 ≤ k := le_trans (le_max_left _ _) hk
    have hkN : N ≤ k := le_trans (le_max_right _ _) hk
    obtain ⟨τ, hτ, heq⟩ := hseq_sub (m + 1) (k - (m + 1))
    have hkeq : m + 1 + (k - (m + 1)) = k := by omega
    rw [hkeq] at heq
    dsimp only [φ]
    rw [heq, Function.comp_apply]
    exact hN (τ k) (le_trans hkN (hτ.id_le k))
  let L : ℚ → ℝ := fun r => Classical.choose (hrat_conv r)
  have hL_mem : ∀ r : ℚ, L r ∈ Set.Icc (-π) π := fun r => (Classical.choose_spec (hrat_conv r)).1
  have hL_tend : ∀ r : ℚ, Tendsto (fun k => θ (φ k) (r : ℝ)) atTop (𝓝 (L r)) :=
    fun r => (Classical.choose_spec (hrat_conv r)).2
  have hL_mono : Monotone L := by
    intro r₁ r₂ hr
    refine le_of_tendsto_of_tendsto (hL_tend r₁) (hL_tend r₂)
      (Filter.Eventually.of_forall fun k => hmono (φ k) (by exact_mod_cast hr))
  -- Define right-continuous monotone limit `θ_lim`
  let θ_lim : ℝ → ℝ := fun u => sInf {y : ℝ | ∃ r : ℚ, u < (r : ℝ) ∧ y = L r}
  have hset_ne : ∀ u : ℝ, {y : ℝ | ∃ r : ℚ, u < (r : ℝ) ∧ y = L r}.Nonempty := by
    intro u
    obtain ⟨r, hr⟩ := exists_rat_gt u
    exact ⟨L r, r, hr, rfl⟩
  have hset_bdd : ∀ u : ℝ, BddBelow {y : ℝ | ∃ r : ℚ, u < (r : ℝ) ∧ y = L r} := by
    intro u
    refine ⟨-π, ?_⟩
    rintro y ⟨r, _, rfl⟩
    exact (hL_mem r).1
  have hθ_mem : ∀ u : ℝ, θ_lim u ∈ Set.Icc (-π) π := by
    intro u
    refine ⟨?_, ?_⟩
    · refine le_csInf (hset_ne u) ?_
      rintro y ⟨r, _, rfl⟩
      exact (hL_mem r).1
    · obtain ⟨r, hr⟩ := exists_rat_gt u
      exact (csInf_le (hset_bdd u) ⟨r, hr, rfl⟩).trans (hL_mem r).2
  have hθ_mono : Monotone θ_lim := by
    intro u v huv
    refine csInf_le_csInf (hset_bdd u) (hset_ne v) ?_
    rintro y ⟨r, hr, rfl⟩
    exact ⟨r, lt_of_le_of_lt huv hr, rfl⟩
  have hL_le_θ : ∀ (r : ℚ) (u : ℝ), (r : ℝ) < u → L r ≤ θ_lim u := by
    intro r u hru
    refine le_csInf (hset_ne u) ?_
    rintro y ⟨r', hr', rfl⟩
    exact hL_mono (by exact_mod_cast (lt_trans hru hr').le)
  have hθ_le_L : ∀ (u : ℝ) (r : ℚ), u < (r : ℝ) → θ_lim u ≤ L r := by
    intro u r hur
    exact csInf_le (hset_bdd u) ⟨r, hur, rfl⟩
  refine ⟨φ, θ_lim, hφ_strict, hθ_mono, hθ_mem, ?_⟩
  intro u hcont
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
  obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ := exists_rat_btwn (show u - δ / 2 < u by linarith)
  obtain ⟨r₂, hr₂_gt, hr₂_lt⟩ := exists_rat_btwn (show u < u + δ / 2 by linarith)
  have hL1_gt : θ_lim u - ε / 2 < L r₁ := by
    let v₁ : ℝ := u - 3 * δ / 4
    have hv₁_dist : dist v₁ u < δ := by
      rw [Real.dist_eq, show v₁ - u = -(3 * δ / 4) by dsimp only [v₁]; ring, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    have hdiff := hδ_cont hv₁_dist
    rw [Real.dist_eq, abs_lt] at hdiff
    have hv₁_le : θ_lim v₁ ≤ L r₁ := hθ_le_L v₁ r₁ (by dsimp only [v₁]; linarith)
    linarith
  have hL2_lt : L r₂ < θ_lim u + ε / 2 := by
    let v₂ : ℝ := u + 3 * δ / 4
    have hv₂_dist : dist v₂ u < δ := by
      rw [Real.dist_eq, show v₂ - u = 3 * δ / 4 by dsimp only [v₂]; ring, abs_of_pos (by linarith)]
      linarith
    have hdiff := hδ_cont hv₂_dist
    rw [Real.dist_eq, abs_lt] at hdiff
    have hv₂_ge : L r₂ ≤ θ_lim v₂ := hL_le_θ r₂ v₂ (by dsimp only [v₂]; linarith)
    linarith
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (hL_tend r₁) (ε / 2) (by linarith)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (hL_tend r₂) (ε / 2) (by linarith)
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  have h1 := hK₁ k (le_trans (le_max_left _ _) hk)
  have h2 := hK₂ k (le_trans (le_max_right _ _) hk)
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  have hm1 : θ (φ k) (r₁ : ℝ) ≤ θ (φ k) u := hmono (φ k) hr₁_lt.le
  have hm2 : θ (φ k) u ≤ θ (φ k) (r₂ : ℝ) := hmono (φ k) hr₂_gt.le
  constructor <;> linarith

private lemma sum_setIntegral_Ioc_partition (g : ℝ → ℝ) (a : ℕ → ℝ) (ha : Monotone a) :
    ∀ k : ℕ, IntegrableOn g (Set.Ioc (a 0) (a k)) →
      ∑ j : Fin k, ∫ x in Set.Ioc (a j.val) (a (j.val + 1)), g x =
        ∫ x in Set.Ioc (a 0) (a k), g x := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hint
    rw [Fin.sum_univ_castSucc]
    have h0k : a 0 ≤ a k := ha (Nat.zero_le k)
    have hkk : a k ≤ a (k + 1) := ha (Nat.le_succ k)
    have hunion : Set.Ioc (a 0) (a k) ∪ Set.Ioc (a k) (a (k + 1)) = Set.Ioc (a 0) (a (k + 1)) :=
      Set.Ioc_union_Ioc_eq_Ioc h0k hkk
    have hdisj : Disjoint (Set.Ioc (a 0) (a k)) (Set.Ioc (a k) (a (k + 1))) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
    have h1 : IntegrableOn g (Set.Ioc (a 0) (a k)) :=
      hint.mono_set (by rw [← hunion]; exact Set.subset_union_left)
    have h2 : IntegrableOn g (Set.Ioc (a k) (a (k + 1))) :=
      hint.mono_set (by rw [← hunion]; exact Set.subset_union_right)
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih h1, ← setIntegral_union hdisj measurableSet_Ioc h1 h2, hunion]

private lemma sum_setIntegral_Ico_partition (g : ℝ → ℝ) (c : ℕ → ℝ) (hc : Monotone c) :
    ∀ k : ℕ, IntegrableOn g (Set.Ico (c 0) (c k)) →
      ∑ j : Fin k, ∫ x in Set.Ico (c j.val) (c (j.val + 1)), g x =
        ∫ x in Set.Ico (c 0) (c k), g x := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hint
    rw [Fin.sum_univ_castSucc]
    have h0k : c 0 ≤ c k := hc (Nat.zero_le k)
    have hkk : c k ≤ c (k + 1) := hc (Nat.le_succ k)
    have hunion : Set.Ico (c 0) (c k) ∪ Set.Ico (c k) (c (k + 1)) = Set.Ico (c 0) (c (k + 1)) :=
      Set.Ico_union_Ico_eq_Ico h0k hkk
    have hdisj : Disjoint (Set.Ico (c 0) (c k)) (Set.Ico (c k) (c (k + 1))) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
    have h1 : IntegrableOn g (Set.Ico (c 0) (c k)) :=
      hint.mono_set (by rw [← hunion]; exact Set.subset_union_left)
    have h2 : IntegrableOn g (Set.Ico (c k) (c (k + 1))) :=
      hint.mono_set (by rw [← hunion]; exact Set.subset_union_right)
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih h1, ← setIntegral_union hdisj measurableSet_Ico h1 h2, hunion]

/-- Discretize a positive integrable polar density `w` on `(-π, π)` into a monotone step function
`θ_step : ℝ → ℝ` valued in `[-π, π]` whose pushforward of `Lebesgue(0, 1)` approximates `w / W`. -/
lemma discretize_polar_density {p : ℝ} (hp : 1 ≤ p) (w : ℝ → ℝ)
    (hw_nn : ∀ θ, 0 ≤ w θ) (hw_int : IntegrableOn w (Set.Ioo (-π) π))
    (hW_pos : 0 < ∫ θ in Set.Ioo (-π) π, w θ) {N : ℕ} (hN : 0 < N) :
    ∃ θ_step : ℝ → ℝ, Monotone θ_step ∧ (∀ u, θ_step u ∈ Set.Icc (-π) π) ∧
      ∀ a b : ℝ,
        |(∫ θ in Set.Ioo (-π) π, w θ) *
            (∫ u in Set.Ioo (0 : ℝ) 1, |a * Real.cos (θ_step u) + b * Real.sin (θ_step u)| ^ p) -
          (∫ θ in Set.Ioo (-π) π, |a * Real.cos θ + b * Real.sin θ| ^ p * w θ)| ≤
        (∫ θ in Set.Ioo (-π) π, w θ) * p * (|a| + |b|) ^ p * (2 * π / (N : ℝ)) := by
  let W : ℝ := ∫ θ in Set.Ioo (-π) π, w θ
  have hW : 0 < W := hW_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let h : ℝ := 2 * π / (N : ℝ)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  let t : ℕ → ℝ := fun j => -π + (j : ℝ) * h
  have ht_mono : Monotone t := fun i j hij => by
    dsimp only [t]
    have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    nlinarith [hh_pos]
  have ht0 : t 0 = -π := by simp [t]
  have htN : t N = π := by
    dsimp only [t, h]
    field_simp
    ring
  have hw_int_Ioc : IntegrableOn w (Set.Ioc (-π) π) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hw_int
  let m : Fin N → ℝ := fun j => (∫ θ in Set.Ioc (t j.val) (t (j.val + 1)), w θ) / W
  have hm_nn : ∀ j : Fin N, 0 ≤ m j := fun j =>
    div_nonneg (setIntegral_nonneg measurableSet_Ioc fun θ _ => hw_nn θ) hW.le
  have hm_sum : ∑ j : Fin N, m j = 1 := by
    dsimp only [m]
    rw [← Finset.sum_div]
    have hpart := sum_setIntegral_Ioc_partition w t ht_mono N (by rwa [ht0, htN])
    rw [ht0, htN, integral_Ioc_eq_integral_Ioo] at hpart
    rw [hpart, div_self hW.ne']
  let c : ℕ → ℝ := fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k), m j
  have hc_mono : Monotone c := by
    intro k₁ k₂ hk
    dsimp only [c]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => hm_nn j)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  have hc0 : c 0 = 0 := by simp [c]
  have hcN : c N = 1 := by
    dsimp only [c]
    have hfilt : Finset.univ.filter (fun j : Fin N => j.val < N) = Finset.univ := by
      ext j; simp
    rw [hfilt, hm_sum]
  have hc_diff : ∀ j : Fin N, c (j.val + 1) - c j.val = m j := by
    intro j
    dsimp only [c]
    have hins : Finset.univ.filter (fun i : Fin N => i.val < j.val + 1) =
        insert j (Finset.univ.filter (fun i : Fin N => i.val < j.val)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : j ∉ Finset.univ.filter (fun i : Fin N => i.val < j.val) := by simp
    rw [hins, Finset.sum_insert hnot]
    ring
  let idx : ℝ → ℕ := fun u => (Finset.univ.filter fun j : Fin N => c (j.val + 1) ≤ u).card
  let θ_step : ℝ → ℝ := fun u => t (min (idx u) (N - 1))
  have hθ_mono : Monotone θ_step := by
    intro u v huv
    apply ht_mono
    refine min_le_min_right (N - 1) ?_
    dsimp only [idx]
    refine Finset.card_le_card fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans huv
  have hθ_mem : ∀ u : ℝ, θ_step u ∈ Set.Icc (-π) π := by
    intro u
    refine ⟨?_, ?_⟩
    · rw [← ht0]; exact ht_mono (Nat.zero_le _)
    · rw [← htN]; exact ht_mono ((min_le_right _ _).trans (Nat.sub_le N 1))
  have hθ_on_bucket : ∀ (j : Fin N) (u : ℝ), u ∈ Set.Ico (c j.val) (c (j.val + 1)) →
      θ_step u = t j.val := by
    intro j u hu
    have hfilt : Finset.univ.filter (fun i : Fin N => c (i.val + 1) ≤ u) =
        Finset.univ.filter (fun i : Fin N => i.val < j.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hle
        by_contra hge
        push Not at hge
        have h1 : c (j.val + 1) ≤ c (i.val + 1) := hc_mono (by omega)
        linarith [hu.2]
      · intro hlt
        exact (hc_mono (by omega : i.val + 1 ≤ j.val)).trans hu.1
    have hcard : idx u = j.val := by
      dsimp only [idx]
      rw [hfilt]
      have heq : (Finset.univ.filter (fun i : Fin N => i.val < j.val)).card =
          (Finset.range j.val).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i₁ _ i₂ _ heq; exact Fin.ext heq
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨⟨k, lt_trans hk j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      rw [heq, Finset.card_range]
    dsimp only [θ_step]
    rw [hcard, min_eq_left (by omega)]
  refine ⟨θ_step, hθ_mono, hθ_mem, ?_⟩
  intro a b
  let g : ℝ → ℝ := fun θ => |a * Real.cos θ + b * Real.sin θ| ^ p
  have hg_bd : ∀ θ : ℝ, |a * Real.cos θ + b * Real.sin θ| ≤ |a| + |b| := fun θ =>
    calc |a * Real.cos θ + b * Real.sin θ|
        ≤ |a * Real.cos θ| + |b * Real.sin θ| := abs_add_le _ _
      _ = |a| * |Real.cos θ| + |b| * |Real.sin θ| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * 1 + |b| * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg _))
      _ = |a| + |b| := by ring
  have hg_le : ∀ θ : ℝ, g θ ≤ (|a| + |b|) ^ p := fun θ =>
    Real.rpow_le_rpow (abs_nonneg _) (hg_bd θ) (by linarith)
  have hg_nn : ∀ θ : ℝ, 0 ≤ g θ := fun θ => Real.rpow_nonneg (abs_nonneg _) _
  have hg_cont : Continuous g := by
    dsimp only [g]
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp
      (((continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)).abs)
  have hcomp_int : IntegrableOn (fun u => g (θ_step u)) (Set.Ico (0 : ℝ) 1) := by
    have hm : Measurable (fun u => g (θ_step u)) := hg_cont.measurable.comp hθ_mono.measurable
    refine (integrableOn_const (C := (|a| + |b|) ^ p) (hs := measure_Ico_lt_top.ne)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn _)]
    exact hg_le _
  have hstep_eval : W * (∫ u in Set.Ioo (0 : ℝ) 1, g (θ_step u)) =
      ∑ j : Fin N, ∫ θ in Set.Ioc (t j.val) (t (j.val + 1)), g (t j.val) * w θ := by
    rw [← integral_Ico_eq_integral_Ioo, ← hc0, ← hcN,
      ← sum_setIntegral_Ico_partition (fun u => g (θ_step u)) c hc_mono N (by rwa [hc0, hcN]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcongr : (∫ u in Set.Ico (c j.val) (c (j.val + 1)), g (θ_step u)) =
        ∫ _u in Set.Ico (c j.val) (c (j.val + 1)), g (t j.val) :=
      setIntegral_congr_fun measurableSet_Ico fun u hu => by rw [hθ_on_bucket j u hu]
    rw [hcongr, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le (hc_mono (Nat.le_succ j.val)), hc_diff j, integral_const_mul]
    dsimp only [m]
    field_simp [hW.ne']
  have hgw_int_Ioc : IntegrableOn (fun θ => g θ * w θ) (Set.Ioc (-π) π) := by
    refine (hw_int_Ioc.const_mul ((|a| + |b|) ^ p)).mono'
      (hg_cont.measurable.aestronglyMeasurable.mul hw_int_Ioc.aestronglyMeasurable)
      (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn θ) (hw_nn θ))]
    exact mul_le_mul_of_nonneg_right (hg_le θ) (hw_nn θ)
  have hfull_split : (∫ θ in Set.Ioo (-π) π, g θ * w θ) =
      ∑ j : Fin N, ∫ θ in Set.Ioc (t j.val) (t (j.val + 1)), g θ * w θ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← ht0, ← htN,
      ← sum_setIntegral_Ioc_partition (fun θ => g θ * w θ) t ht_mono N (by rwa [ht0, htN])]
  have hlip : ∀ (j : Fin N), ∀ θ ∈ Set.Ioc (t j.val) (t (j.val + 1)),
      |g (t j.val) - g θ| ≤ p * (|a| + |b|) ^ p * h := by
    intro j θ hθ
    have hθ_dist : |t j.val - θ| ≤ h := by
      have h1 : t j.val ≤ θ := hθ.1.le
      have h2 : θ ≤ t (j.val + 1) := hθ.2
      have h3 : t (j.val + 1) - t j.val = h := by dsimp only [t]; push_cast; ring
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith
    have hlin_diff : abs (|a * Real.cos (t j.val) + b * Real.sin (t j.val)| -
        |a * Real.cos θ + b * Real.sin θ|) ≤ (|a| + |b|) * h := by
      calc abs (|a * Real.cos (t j.val) + b * Real.sin (t j.val)| - |a * Real.cos θ + b * Real.sin θ|)
          ≤ |(a * Real.cos (t j.val) + b * Real.sin (t j.val)) - (a * Real.cos θ + b * Real.sin θ)| :=
            abs_abs_sub_abs_le_abs_sub _ _
        _ = |a * (Real.cos (t j.val) - Real.cos θ) + b * (Real.sin (t j.val) - Real.sin θ)| := by
            congr 1; ring
        _ ≤ |a * (Real.cos (t j.val) - Real.cos θ)| + |b * (Real.sin (t j.val) - Real.sin θ)| :=
            abs_add_le _ _
        _ = |a| * |Real.cos (t j.val) - Real.cos θ| + |b| * |Real.sin (t j.val) - Real.sin θ| := by
            rw [abs_mul, abs_mul]
        _ ≤ |a| * |t j.val - θ| + |b| * |t j.val - θ| :=
            add_le_add
              (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _))
        _ = (|a| + |b|) * |t j.val - θ| := by ring
        _ ≤ (|a| + |b|) * h := mul_le_mul_of_nonneg_left hθ_dist (by positivity)
    have hmv := abs_rpow_sub_rpow_le hp (abs_nonneg _) (abs_nonneg _)
      (hg_bd (t j.val)) (hg_bd θ)
    have hpow_id : (|a| + |b|) ^ (p - 1) * (|a| + |b|) = (|a| + |b|) ^ p := by
      by_cases hab0 : |a| + |b| = 0
      · rw [hab0, mul_zero, Real.zero_rpow (by linarith)]
      · have hab_pos : 0 < |a| + |b| := lt_of_le_of_ne (by positivity) (Ne.symm hab0)
        rw [← Real.rpow_add_one hab_pos.ne']; congr 1; ring
    calc |g (t j.val) - g θ|
        ≤ p * (|a| + |b|) ^ (p - 1) *
            abs (|a * Real.cos (t j.val) + b * Real.sin (t j.val)| - |a * Real.cos θ + b * Real.sin θ|) := hmv
      _ ≤ p * (|a| + |b|) ^ (p - 1) * ((|a| + |b|) * h) :=
          mul_le_mul_of_nonneg_left hlin_diff (by positivity)
      _ = p * ((|a| + |b|) ^ (p - 1) * (|a| + |b|)) * h := by ring
      _ = p * (|a| + |b|) ^ p * h := by rw [hpow_id]
  change |W * (∫ u in Set.Ioo (0 : ℝ) 1, g (θ_step u)) - ∫ θ in Set.Ioo (-π) π, g θ * w θ| ≤
    W * p * (|a| + |b|) ^ p * h
  rw [hstep_eval, hfull_split, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ j : Fin N,
      |(∫ θ in Set.Ioc (t j.val) (t (j.val + 1)), g (t j.val) * w θ) -
        (∫ θ in Set.Ioc (t j.val) (t (j.val + 1)), g θ * w θ)| ≤
      (p * (|a| + |b|) ^ p * h) * (∫ θ in Set.Ioc (t j.val) (t (j.val + 1)), w θ) := by
    intro j
    have hsub_int : Set.Ioc (t j.val) (t (j.val + 1)) ⊆ Set.Ioc (-π) π := fun θ hθ =>
      ⟨lt_of_le_of_lt (by rw [← ht0]; exact ht_mono (Nat.zero_le _)) hθ.1,
       le_trans hθ.2 (by rw [← htN]; exact ht_mono (by omega))⟩
    have hwj : IntegrableOn w (Set.Ioc (t j.val) (t (j.val + 1))) := hw_int_Ioc.mono_set hsub_int
    have h1j : IntegrableOn (fun θ => g (t j.val) * w θ) (Set.Ioc (t j.val) (t (j.val + 1))) :=
      hwj.const_mul _
    have h2j : IntegrableOn (fun θ => g θ * w θ) (Set.Ioc (t j.val) (t (j.val + 1))) :=
      hgw_int_Ioc.mono_set hsub_int
    rw [← integral_sub h1j h2j, ← integral_const_mul]
    calc |∫ θ in Set.Ioc (t j.val) (t (j.val + 1)), (g (t j.val) * w θ - g θ * w θ)|
        ≤ ∫ θ in Set.Ioc (t j.val) (t (j.val + 1)), |g (t j.val) * w θ - g θ * w θ| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun θ => g (t j.val) * w θ - g θ * w θ)
      _ ≤ ∫ θ in Set.Ioc (t j.val) (t (j.val + 1)), p * (|a| + |b|) ^ p * h * w θ := by
          refine setIntegral_mono_on (h1j.sub h2j).norm (hwj.const_mul _) measurableSet_Ioc fun θ hθ => ?_
          rw [show g (t j.val) * w θ - g θ * w θ = (g (t j.val) - g θ) * w θ by ring,
            abs_mul, abs_of_nonneg (hw_nn θ)]
          exact mul_le_mul_of_nonneg_right (hlip j θ hθ) (hw_nn θ)
  calc |∑ j : Fin N, ((∫ θ in Set.Ioc (t j.val) (t (j.val + 1)), g (t j.val) * w θ) -
            (∫ θ in Set.Ioc (t j.val) (t (j.val + 1)), g θ * w θ))|
      ≤ ∑ j : Fin N, |(∫ θ in Set.Ioc (t j.val) (t (j.val + 1)), g (t j.val) * w θ) -
            (∫ θ in Set.Ioc (t j.val) (t (j.val + 1)), g θ * w θ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin N, (p * (|a| + |b|) ^ p * h) * (∫ θ in Set.Ioc (t j.val) (t (j.val + 1)), w θ) :=
        Finset.sum_le_sum fun j _ => hterm_le j
    _ = (p * (|a| + |b|) ^ p * h) * ∑ j : Fin N, ∫ θ in Set.Ioc (t j.val) (t (j.val + 1)), w θ := by
        rw [← Finset.mul_sum]
    _ = (p * (|a| + |b|) ^ p * h) * W := by
        have hpart := sum_setIntegral_Ioc_partition w t ht_mono N (by rwa [ht0, htN])
        rw [ht0, htN, integral_Ioc_eq_integral_Ioo] at hpart
        rw [hpart]
    _ = W * p * (|a| + |b|) ^ p * h := by ring

/-- Main embedding theorem: every 2D real plane in Schatten-`p` (`p ≥ 1`) embeds isometrically into
real `L^p(0, 1)`. -/
theorem schatten_plane_embed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (p : ℝ) (hp : 1 ≤ p) (A B : H →L[ℂ] H) (hA : InSchatten p A) (hB : InSchatten p B) :
    let μ : Measure ℝ := volume.restrict (Set.Ioo 0 1)
    ∃ f g : ℝ → ℝ,
      MemLp f (ENNReal.ofReal p) μ ∧ MemLp g (ENNReal.ofReal p) μ ∧
      ∀ a b : ℝ,
        (∑' n : ℕ, Real.rpow (singularValue ((a : ℂ) • A + (b : ℂ) • B) n) p) =
          ∫ x, Real.rpow |a * f x + b * g x| p ∂μ := by
  intro μ
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change volume.restrict (Set.Ioo (0 : ℝ) 1) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  obtain ⟨w, hw_nn, hw_int, hwtend⟩ := exists_polar_density_seq hp hA hB
  let W : ℕ → ℝ := fun k => ∫ θ in Set.Ioo (-π) π, w k θ
  have hW_nn : ∀ k, 0 ≤ W k := fun k => setIntegral_nonneg measurableSet_Ioo fun θ _ => hw_nn k θ
  -- Uniform upper bound on `W k` via `|cos θ|^p + |sin θ|^p ≥ (1 / √2)^p`
  have hcos_sin_lb : ∀ θ : ℝ, (1 / Real.sqrt 2) ^ p ≤ |Real.cos θ| ^ p + |Real.sin θ| ^ p := by
    intro θ
    have hsq : |Real.cos θ| ^ 2 + |Real.sin θ| ^ 2 = 1 := by
      rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    have hmax : 1 / Real.sqrt 2 ≤ max |Real.cos θ| |Real.sin θ| := by
      have hsq_le : (1 / Real.sqrt 2) ^ 2 ≤ (max |Real.cos θ| |Real.sin θ|) ^ 2 := by
        have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        rw [h2]
        rcases le_total |Real.cos θ| |Real.sin θ| with hle | hle
        · rw [max_eq_right hle]
          have : |Real.cos θ| ^ 2 ≤ |Real.sin θ| ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg (Real.cos θ)]) hle
          linarith
        · rw [max_eq_left hle]
          have : |Real.sin θ| ^ 2 ≤ |Real.cos θ| ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg (Real.sin θ)]) hle
          linarith
      nlinarith [le_trans (abs_nonneg (Real.cos θ)) (le_max_left |Real.cos θ| |Real.sin θ|),
        show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity]
    have hp1 : (1 / Real.sqrt 2) ^ p ≤ (max |Real.cos θ| |Real.sin θ|) ^ p :=
      Real.rpow_le_rpow (by positivity) hmax (by linarith)
    rcases le_total |Real.cos θ| |Real.sin θ| with hle | hle
    · rw [max_eq_right hle] at hp1
      linarith [Real.rpow_nonneg (abs_nonneg (Real.cos θ)) p]
    · rw [max_eq_left hle] at hp1
      linarith [Real.rpow_nonneg (abs_nonneg (Real.sin θ)) p]
  have hW_le_sum : ∀ k, (1 / Real.sqrt 2) ^ p * W k ≤
      (∫ θ in Set.Ioo (-π) π, |1 * Real.cos θ + 0 * Real.sin θ| ^ p * w k θ) +
      (∫ θ in Set.Ioo (-π) π, |0 * Real.cos θ + 1 * Real.sin θ| ^ p * w k θ) := by
    intro k
    have h1int : IntegrableOn (fun θ => |Real.cos θ| ^ p * w k θ) (Set.Ioo (-π) π) := by
      refine (hw_int k).mono'
        (((Real.continuous_cos.measurable.abs.pow_const p).aestronglyMeasurable).mul
          (hw_int k).aestronglyMeasurable) (ae_of_all _ fun θ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn k θ))]
      have hle1 : |Real.cos θ| ^ p ≤ 1 := by
        calc |Real.cos θ| ^ p ≤ (1 : ℝ) ^ p :=
              Real.rpow_le_rpow (abs_nonneg _) (Real.abs_cos_le_one θ) (by linarith)
          _ = 1 := Real.one_rpow p
      exact (mul_le_mul_of_nonneg_right hle1 (hw_nn k θ)).trans (by rw [one_mul])
    have h2int : IntegrableOn (fun θ => |Real.sin θ| ^ p * w k θ) (Set.Ioo (-π) π) := by
      refine (hw_int k).mono'
        (((Real.continuous_sin.measurable.abs.pow_const p).aestronglyMeasurable).mul
          (hw_int k).aestronglyMeasurable) (ae_of_all _ fun θ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn k θ))]
      have hle1 : |Real.sin θ| ^ p ≤ 1 := by
        calc |Real.sin θ| ^ p ≤ (1 : ℝ) ^ p :=
              Real.rpow_le_rpow (abs_nonneg _) (Real.abs_sin_le_one θ) (by linarith)
          _ = 1 := Real.one_rpow p
      exact (mul_le_mul_of_nonneg_right hle1 (hw_nn k θ)).trans (by rw [one_mul])
    have heq1 : (∫ θ in Set.Ioo (-π) π, |1 * Real.cos θ + 0 * Real.sin θ| ^ p * w k θ) =
        ∫ θ in Set.Ioo (-π) π, |Real.cos θ| ^ p * w k θ := by simp
    have heq2 : (∫ θ in Set.Ioo (-π) π, |0 * Real.cos θ + 1 * Real.sin θ| ^ p * w k θ) =
        ∫ θ in Set.Ioo (-π) π, |Real.sin θ| ^ p * w k θ := by simp
    rw [heq1, heq2, ← integral_add h1int h2int]
    dsimp only [W]
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hw_int k).const_mul _) (h1int.add h2int) measurableSet_Ioo fun θ _ => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hcos_sin_lb θ) (hw_nn k θ)
  have hsum_tend := (hwtend 1 0).add (hwtend 0 1)
  obtain ⟨M₀, hM₀⟩ := hsum_tend.isBoundedUnder_le
  have hW_bdd : ∃ Wmax : ℝ, 0 ≤ Wmax ∧ ∀ k, W k ≤ Wmax := by
    have hc_pos : 0 < (1 / Real.sqrt 2) ^ p := Real.rpow_pos_of_pos (by positivity) p
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hM₀
    let B₀ : ℝ := max (max M₀ 0) ((Finset.range (K + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ fun k => (1 / Real.sqrt 2) ^ p * W k)
    refine ⟨B₀ / (1 / Real.sqrt 2) ^ p, by
      refine div_nonneg ?_ hc_pos.le
      exact le_trans (le_max_right M₀ 0) (le_max_left _ _), fun k => ?_⟩
    rw [le_div_iff₀ hc_pos, mul_comm]
    by_cases hk : K ≤ k
    · exact (hW_le_sum k).trans ((hK k hk).trans ((le_max_left M₀ 0).trans (le_max_left _ _)))
    · push Not at hk
      exact (Finset.le_sup' (f := fun j => (1 / Real.sqrt 2) ^ p * W j)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  obtain ⟨Wmax, _, hWmax⟩ := hW_bdd
  -- Extract convergent subsequence `W (α k) → W_inf`
  obtain ⟨W_inf, hW_inf_mem, α, hα_strict, hW_tend⟩ :=
    isCompact_Icc.tendsto_subseq (x := W) (fun k => ⟨hW_nn k, hWmax k⟩)
  by_cases hW0 : W_inf = 0
  · -- Zero-mass case: take `f = g = 0`
    refine ⟨0, 0, MemLp.zero, MemLp.zero, fun a b => ?_⟩
    have hzero_rhs : (∫ x, Real.rpow |a * (0 : ℝ → ℝ) x + b * (0 : ℝ → ℝ) x| p ∂μ) = 0 := by
      simp [Real.zero_rpow (by linarith : p ≠ 0)]
    rw [hzero_rhs]
    have hsub_tend := (hwtend a b).comp hα_strict.tendsto_atTop
    have hto0 : Tendsto (fun k => ∫ θ in Set.Ioo (-π) π,
        |a * Real.cos θ + b * Real.sin θ| ^ p * w (α k) θ) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => setIntegral_nonneg measurableSet_Ioo fun θ _ =>
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn _ θ)) (fun k => ?_) (by
        have h0 : Tendsto (fun k => (|a| + |b|) ^ p * W (α k)) atTop (𝓝 ((|a| + |b|) ^ p * 0)) := by
          rw [← hW0]; exact hW_tend.const_mul _
        simpa using h0)
      dsimp only [W]
      rw [← integral_const_mul]
      have hint_ab : IntegrableOn (fun θ => |a * Real.cos θ + b * Real.sin θ| ^ p * w (α k) θ)
          (Set.Ioo (-π) π) := by
        refine ((hw_int (α k)).const_mul ((|a| + |b|) ^ p)).mono'
          (((((continuous_const.mul Real.continuous_cos).add
            (continuous_const.mul Real.continuous_sin)).abs.measurable.pow_const p).aestronglyMeasurable).mul
            (hw_int (α k)).aestronglyMeasurable) (ae_of_all _ fun θ => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn _ θ))]
        have hbd : |a * Real.cos θ + b * Real.sin θ| ≤ |a| + |b| :=
          (abs_add_le _ _).trans (by
            rw [abs_mul, abs_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg _)) |>.trans (by linarith))
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hbd (by linarith)) (hw_nn _ θ)
      refine setIntegral_mono_on hint_ab ((hw_int (α k)).const_mul _) measurableSet_Ioo fun θ _ => ?_
      have hbd : |a * Real.cos θ + b * Real.sin θ| ≤ |a| + |b| :=
        (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul]
          exact (add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg _))).trans (by linarith))
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hbd (by linarith)) (hw_nn _ θ)
    exact tendsto_nhds_unique hsub_tend hto0
  · -- Positive-mass case `W_inf > 0`: discretize + Helly selection + bounded DCT
    have hW_inf_pos : 0 < W_inf := lt_of_le_of_ne hW_inf_mem.1 (Ne.symm hW0)
    have hev_pos : ∀ᶠ k in atTop, 0 < W (α k) :=
      (tendsto_order.mp hW_tend).1 0 hW_inf_pos
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev_pos
    let w' : ℕ → ℝ → ℝ := fun k => w (α (k + K₀))
    let W' : ℕ → ℝ := fun k => W (α (k + K₀))
    have hW'_pos : ∀ k, 0 < W' k := fun k => hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    have hW'_tend : Tendsto W' atTop (𝓝 W_inf) :=
      hW_tend.comp (tendsto_add_atTop_nat K₀)
    have hdisc : ∀ k : ℕ, ∃ θ_k : ℝ → ℝ, Monotone θ_k ∧ (∀ u, θ_k u ∈ Set.Icc (-π) π) ∧
        ∀ a b : ℝ,
          |W' k * (∫ u in Set.Ioo (0 : ℝ) 1, |a * Real.cos (θ_k u) + b * Real.sin (θ_k u)| ^ p) -
            (∫ θ in Set.Ioo (-π) π, |a * Real.cos θ + b * Real.sin θ| ^ p * w' k θ)| ≤
          W' k * p * (|a| + |b|) ^ p * (2 * π / ((k + 1 : ℕ) : ℝ)) :=
      fun k => discretize_polar_density hp (w' k) (hw_nn _) (hw_int _) (hW'_pos k) (Nat.succ_pos k)
    let θ_seq : ℕ → ℝ → ℝ := fun k => Classical.choose (hdisc k)
    have hθ_spec : ∀ k, Monotone (θ_seq k) ∧ (∀ u, θ_seq k u ∈ Set.Icc (-π) π) ∧
        ∀ a b : ℝ,
          |W' k * (∫ u in Set.Ioo (0 : ℝ) 1, |a * Real.cos (θ_seq k u) + b * Real.sin (θ_seq k u)| ^ p) -
            (∫ θ in Set.Ioo (-π) π, |a * Real.cos θ + b * Real.sin θ| ^ p * w' k θ)| ≤
          W' k * p * (|a| + |b|) ^ p * (2 * π / ((k + 1 : ℕ) : ℝ)) :=
      fun k => Classical.choose_spec (hdisc k)
    obtain ⟨φ, θ_lim, hφ_strict, hθ_lim_mono, _, hθ_lim_conv⟩ :=
      helly_selection θ_seq (fun k => (hθ_spec k).1) (fun k => (hθ_spec k).2.1)
    let cW : ℝ := W_inf ^ (1 / p)
    have hcW_nn : 0 ≤ cW := Real.rpow_nonneg hW_inf_pos.le _
    let f : ℝ → ℝ := fun u => cW * Real.cos (θ_lim u)
    let g : ℝ → ℝ := fun u => cW * Real.sin (θ_lim u)
    have hf_meas : Measurable f := measurable_const.mul (Real.continuous_cos.measurable.comp hθ_lim_mono.measurable)
    have hg_meas : Measurable g := measurable_const.mul (Real.continuous_sin.measurable.comp hθ_lim_mono.measurable)
    have hf_memLp : MemLp f (ENNReal.ofReal p) μ :=
      MemLp.of_bound hf_meas.aestronglyMeasurable cW (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcW_nn]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hcW_nn).trans (by rw [mul_one]))
    have hg_memLp : MemLp g (ENNReal.ofReal p) μ :=
      MemLp.of_bound hg_meas.aestronglyMeasurable cW (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcW_nn]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hcW_nn).trans (by rw [mul_one]))
    refine ⟨f, g, hf_memLp, hg_memLp, fun a b => ?_⟩
    -- Compare limit of `W' (φ k) * ∫ |a cos(θ_seq (φ k)) + b sin(θ_seq (φ k))|^p` with both sides
    have hcont_ae : ∀ᵐ u ∂μ, ContinuousAt θ_lim u := by
      have hcnt : {u : ℝ | ¬ ContinuousAt θ_lim u}.Countable := hθ_lim_mono.countable_not_continuousAt
      have hnull : μ {u : ℝ | ¬ ContinuousAt θ_lim u} = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq (hcnt.measure_zero volume))) bot_le
      exact ae_iff.mpr hnull
    let Fk : ℕ → ℝ → ℝ := fun k u =>
      |a * Real.cos (θ_seq (φ k) u) + b * Real.sin (θ_seq (φ k) u)| ^ p
    let Flim : ℝ → ℝ := fun u =>
      |a * Real.cos (θ_lim u) + b * Real.sin (θ_lim u)| ^ p
    have hcont_trig : Continuous (fun θ : ℝ => |a * Real.cos θ + b * Real.sin θ| ^ p) :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp
        (((continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)).abs)
    have hF_dct : Tendsto (fun k => ∫ u, Fk k u ∂μ) atTop (𝓝 (∫ u, Flim u ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (|a| + |b|) ^ p)
        (fun k => (hcont_trig.measurable.comp (hθ_spec (φ k)).1.measurable).aestronglyMeasurable)
        (integrable_const _) (fun k => ae_of_all _ fun u => ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hbd : |a * Real.cos (θ_seq (φ k) u) + b * Real.sin (θ_seq (φ k) u)| ≤ |a| + |b| :=
          (abs_add_le _ _).trans (by
            rw [abs_mul, abs_mul]
            exact (add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))).trans (by linarith))
        exact Real.rpow_le_rpow (abs_nonneg _) hbd (by linarith)
      · filter_upwards [hcont_ae] with u hu
        exact hcont_trig.continuousAt.tendsto.comp (hθ_lim_conv u hu)
    have hprod_tend : Tendsto (fun k => W' (φ k) * ∫ u, Fk k u ∂μ) atTop
        (𝓝 (W_inf * ∫ u, Flim u ∂μ)) :=
      (hW'_tend.comp hφ_strict.tendsto_atTop).mul hF_dct
    have hdens_tend : Tendsto (fun k => ∫ θ in Set.Ioo (-π) π,
        |a * Real.cos θ + b * Real.sin θ| ^ p * w' (φ k) θ) atTop
        (𝓝 (∑' n : ℕ, (singularValue ((a : ℂ) • A + (b : ℂ) • B) n) ^ p)) :=
      (hwtend a b).comp (hα_strict.tendsto_atTop.comp
        ((tendsto_add_atTop_nat K₀).comp hφ_strict.tendsto_atTop))
    have hdiff_tend : Tendsto (fun k =>
        W' (φ k) * (∫ u, Fk k u ∂μ) -
        (∫ θ in Set.Ioo (-π) π, |a * Real.cos θ + b * Real.sin θ| ^ p * w' (φ k) θ)) atTop (𝓝 0) := by
      have hzero_bound : Tendsto (fun k : ℕ =>
          W' (φ k) * p * (|a| + |b|) ^ p * (2 * π / ((φ k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_strict.tendsto_atTop
        have h1 : Tendsto (fun k : ℕ =>
            (W' (φ k) * p * (|a| + |b|) ^ p * (2 * π)) * (1 / ((φ k : ℝ) + 1))) atTop
            (𝓝 ((W_inf * p * (|a| + |b|) ^ p * (2 * π)) * 0)) :=
          ((((hW'_tend.comp hφ_strict.tendsto_atTop).mul_const p).mul_const _).mul_const _).mul hinv
        have heq : (fun k : ℕ => W' (φ k) * p * (|a| + |b|) ^ p * (2 * π / ((φ k + 1 : ℕ) : ℝ))) =
            fun k : ℕ => (W' (φ k) * p * (|a| + |b|) ^ p * (2 * π)) * (1 / ((φ k : ℝ) + 1)) := by
          funext k; push_cast; ring
        rw [heq]; simpa using h1
      refine squeeze_zero_norm (fun k => ?_) hzero_bound
      rw [Real.norm_eq_abs]
      exact (hθ_spec (φ k)).2.2 a b
    have heq_lim : W_inf * (∫ u, Flim u ∂μ) =
        ∑' n : ℕ, (singularValue ((a : ℂ) • A + (b : ℂ) • B) n) ^ p := by
      have h1 := hprod_tend.sub hdens_tend
      have h2 : W_inf * (∫ u, Flim u ∂μ) -
          (∑' n : ℕ, (singularValue ((a : ℂ) • A + (b : ℂ) • B) n) ^ p) = 0 :=
        tendsto_nhds_unique h1 hdiff_tend
      linarith
    have hrhs_eq : (∫ u, Real.rpow |a * f u + b * g u| p ∂μ) = W_inf * ∫ u, Flim u ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only [f, g, Flim]
      have hlin : a * (cW * Real.cos (θ_lim u)) + b * (cW * Real.sin (θ_lim u)) =
          cW * (a * Real.cos (θ_lim u) + b * Real.sin (θ_lim u)) := by ring
      have hcWp : cW ^ p = W_inf := by
        dsimp only [cW]
        rw [← Real.rpow_mul hW_inf_pos.le, one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
      change |a * (cW * Real.cos (θ_lim u)) + b * (cW * Real.sin (θ_lim u))| ^ p =
        W_inf * |a * Real.cos (θ_lim u) + b * Real.sin (θ_lim u)| ^ p
      rw [hlin, abs_mul, abs_of_nonneg hcW_nn, Real.mul_rpow hcW_nn (abs_nonneg _), hcWp]
    rw [hrhs_eq, heq_lim]
    rfl

end HellyAndMain

end OMA.Arxiv220712812Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_12812.main :=
  fun _ _ _ _ _ p hp A B hA hB => OMA.Arxiv220712812Proof.schatten_plane_embed p hp A B hA hB
