import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Single-pillar reduction of `Erdos67.erdos_67.variants.complex.R1.H2`
(Tao, Discrete Analysis 2016:1, Theorem 1.8: unbounded `L^2` partial-sum energy for
any stochastic completely multiplicative `S^1`-valued function) to the pointwise
logarithmic `L^2` divergence of the deterministic energy, via a Tonelli + Fatou transfer.

`H1`: for every point `z` of the phase space, the normalized logarithmic average
  `(sum_{n<=N} 1/n)^{-1} * sum_{n<=N} (1/n) * ||sum_{j<=n} f_z(j)||^2`
tends to `+infty` (the deterministic Borwein-Choi-Coons / Tao logarithmic divergence for
completely multiplicative unimodular functions).

`H2`: the harmonic series `sum_{n<=N} 1/n` diverges.

`main` proves the measure statement from these: if some probability law kept every
horizon energy `<= B`, then the normalized logarithmic average would have `mu`-integral
`<= B` at every `N` (finite linearity of the integral), while diverging to `+infty`
pointwise; Fatou's lemma on the `liminf` forces a contradiction.
-/

namespace OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R3

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

/-- Pointwise logarithmic `L^2` divergence of the deterministic energy. -/
def H1 : Prop :=
  ∀ z : ℕ → Metric.sphere (0 : ℂ) 1,
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)))⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) *
          ‖∑ j ∈ Finset.Icc 1 n, ∏ p ∈ j.primeFactors, (z p).1 ^ j.factorization p‖ ^ 2)
      Filter.atTop Filter.atTop

/-- Divergence of the harmonic series. -/
def H2 : Prop :=
  Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)))
    Filter.atTop Filter.atTop

theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_variants_complex_R1.H2 := by
  intro hdiv _hharm μ0 B
  classical
  set μ : Measure (ℕ → Metric.sphere (0 : ℂ) 1) := (↑μ0) with hμ
  haveI : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  by_contra hcon
  push_neg at hcon
  -- Local abbreviations (not top-level defs).
  set g : ℕ → (ℕ → Metric.sphere (0 : ℂ) 1) → ℝ :=
    fun n z => ‖∑ j ∈ Finset.Icc 1 n, ∏ p ∈ j.primeFactors, (z p).1 ^ j.factorization p‖ ^ 2
    with hg
  set A : ℕ → (ℕ → Metric.sphere (0 : ℂ) 1) → ℝ :=
    fun N z => (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)))⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * g n z
    with hA
  have hdiv' : ∀ z, Filter.Tendsto (fun N => A N z) Filter.atTop Filter.atTop := hdiv
  have hcon' : ∀ n, ∫ z, g n z ∂μ ≤ B := hcon
  -- Continuity / integrability / nonnegativity of the energies and averages.
  have gcont : ∀ n, Continuous (g n) := by
    intro n; simp only [hg]; fun_prop
  have gint : ∀ n, Integrable (g n) μ := fun n =>
    (gcont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have gnn : ∀ n z, 0 ≤ g n z := by
    intro n z; simp only [hg]; positivity
  have Acont : ∀ N, Continuous (A N) := by
    intro N; simp only [hA]
    exact continuous_const.mul
      (continuous_finsetSum _ (fun n _ => continuous_const.mul (gcont n)))
  have Aint : ∀ N, Integrable (A N) μ := by
    intro N; simp only [hA]
    exact (integrable_finsetSum _ (fun n _ => (gint n).const_mul _)).const_mul _
  have Ann : ∀ N z, 0 ≤ A N z := by
    intro N z; simp only [hA]
    refine mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg ?_)) (Finset.sum_nonneg ?_)
    · exact fun n _ => one_div_nonneg.mpr (Nat.cast_nonneg n)
    · exact fun n _ => mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n)) (gnn n z)
  -- Per-horizon integral bound: ∫ A N ∂μ ≤ B for N ≥ 1.
  have key : ∀ N, 1 ≤ N → ∫ z, A N z ∂μ ≤ B := by
    intro N hN
    have hSpos : 0 < ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) := by
      refine Finset.sum_pos (fun n hn => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hN⟩⟩
      have : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      exact one_div_pos.mpr this
    have hSne : (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ))) ≠ 0 := hSpos.ne'
    simp only [hA]
    rw [integral_const_mul, integral_finsetSum _ (fun n _ => (gint n).const_mul _)]
    simp_rw [integral_const_mul]
    have hbound :
        ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * ∫ z, g n z ∂μ
          ≤ ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * B := by
      refine Finset.sum_le_sum (fun n _ => ?_)
      exact mul_le_mul_of_nonneg_left (hcon' n) (one_div_nonneg.mpr (Nat.cast_nonneg n))
    calc
      (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)))⁻¹ *
            ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * ∫ z, g n z ∂μ
          ≤ (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)))⁻¹ *
              ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * B :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hSpos.le)
      _ = (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)))⁻¹ *
            ((∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ))) * B) := by rw [← Finset.sum_mul]
      _ = B := by rw [inv_mul_cancel_left₀ hSne]
  -- Fatou on `F N z := ENNReal.ofReal (A N z)`.
  have hFmeas : ∀ N, Measurable (fun z => ENNReal.ofReal (A N z)) :=
    fun N => (Acont N).measurable.ennreal_ofReal
  have fatou := lintegral_liminf_le (μ := μ) (u := (Filter.atTop : Filter ℕ))
    (f := fun N z => ENNReal.ofReal (A N z)) hFmeas
  -- The pointwise liminf is ⊤, so the Fatou left-hand side is ⊤.
  have hpt : ∀ z, Filter.liminf (fun N => ENNReal.ofReal (A N z)) Filter.atTop = ⊤ :=
    fun z => (ENNReal.tendsto_ofReal_nhds_top.2 (hdiv' z)).liminf_eq
  have hLHS :
      ∫⁻ z, Filter.liminf (fun N => ENNReal.ofReal (A N z)) Filter.atTop ∂μ = ⊤ := by
    simp_rw [hpt]
    rw [lintegral_const, measure_univ, mul_one]
  rw [hLHS] at fatou
  -- The Fatou right-hand side is ≤ ofReal B, since each term is for N ≥ 1.
  have hRHS :
      Filter.liminf (fun N => ∫⁻ z, ENNReal.ofReal (A N z) ∂μ) Filter.atTop
        ≤ ENNReal.ofReal B := by
    refine Filter.liminf_le_of_le isBounded_ge_of_bot ?_
    intro b hb
    have hev : ∀ᶠ N in Filter.atTop,
        (∫⁻ z, ENNReal.ofReal (A N z) ∂μ) ≤ ENNReal.ofReal B := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hnn : 0 ≤ᵐ[μ] (fun z => A N z) :=
        Filter.Eventually.of_forall (fun z => Ann N z)
      rw [← ofReal_integral_eq_lintegral_ofReal (Aint N) hnn]
      exact ENNReal.ofReal_le_ofReal (key N hN)
    exact ((hb.and hev).mono (fun N h => h.1.trans h.2)).exists.choose_spec
  -- `⊤ ≤ ofReal B` is impossible.
  exact ENNReal.ofReal_ne_top (top_le_iff.mp (le_trans fatou hRHS))

end OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R3
