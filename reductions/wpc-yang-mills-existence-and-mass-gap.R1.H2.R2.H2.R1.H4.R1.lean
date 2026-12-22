import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Matrix MeasureTheory Set Function Filter
open scoped MeasureTheory Topology BigOperators Classical Matrix.Norms.L2Operator
open Metric Bornology

-- Credit: @JingyuanZhao

/-!
# Three-conjunct split of the non-free pillar R2.H2.R1.H4

The non-free pillar `R2.H2.R1.H4` asks, given a hierarchy `T` that already has
the Wilson convergence, the Wightman reconstruction and the operator-product
expansion, to complete it to the full `T.Properties order`.  The only missing
field is `T.TraceTest`, whose four conjuncts are: the centered-vacuum trace,
the positive coefficient `amplitudePositive` (discharged by the engine in
reduction `R1.H2.R2`), the short-distance limit, and the Wick-exclusion.
This reduction isolates the open content into three named sub-pillars:

* `H1` the centered-vacuum conjunct;
* `H2` the short-distance-limit conjunct;
* `H3` the Wick-exclusion conjunct.

The reassembly `main : H1 → H2 → H3 → R2.H2.R1.H4.H4` is provable by the
kernel: it discharges the closed `amplitudePositive` engine and assembles
`T.TraceTest`, hence `T.Properties order`.  The three hypotheses are left
open, matching the genuinely open content of the Clay problem.

## Engine lemma

`prefactorZero` is a closed, purely analytic fact: the scalar prefactor
`r^8 (log r⁻¹)²` tends to 0 as `r → 0⁺`.  It is the engine component of
`H2`: on the interval `(0,1)`, the squeeze `0 < log(1/r) < 1/r` gives
`r^8 (log r⁻¹)² ≤ r⁶ ≤ r < ε`, and the metric characterisation of
`𝓝[>] 0` closes the argument.  No `sorry`, no axioms.

The open content of `H2` reduces to the short-distance **divergence rate**
of `T.traceTwo r`, which must scale as `C / (r^8 (log r⁻¹)²)` to produce the
non-zero limit `3 · finrank(𝔤) / π⁴`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1

/-! The centered-vacuum conjunct of `T.TraceTest`. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion ∧
        (∀ f : TestFunction,
           inner ℂ T.theory.fields.vacuum.1
             (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0)

/-! The short-distance-limit conjunct of `T.TraceTest`.
The scalar prefactor `r^8 (log r⁻¹)^2` is closed by `prefactorZero`.
The open content is the divergence rate of `T.traceTwo r` compensating for
the vanishing prefactor to produce the non-zero limit. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion ∧
        (∀ f : TestFunction,
           inner ℂ T.theory.fields.vacuum.1
             (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0)) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion ∧
        (∀ f : TestFunction,
           inner ℂ T.theory.fields.vacuum.1
             (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0) ∧
        Filter.Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r)
          (𝓝[>] 0)
          (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))

/-! The Wick-exclusion conjunct of `T.TraceTest`. -/
def H3 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion ∧
        (∀ f : TestFunction,
           inner ℂ T.theory.fields.vacuum.1
             (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0) ∧
        Filter.Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r)
          (𝓝[>] 0)
          (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion ∧
        (∀ f : TestFunction,
           inner ℂ T.theory.fields.vacuum.1
             (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0) ∧
        Filter.Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r)
          (𝓝[>] 0)
          (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ)) ∧
        (∀ (terms : List (ℂ × Hierarchy.Track)),
           ¬ T.traceTwo =ᶠ[𝓝[>] 0] Hierarchy.wickProfile terms)

/-! The scalar prefactor of the short-distance trace test tends to zero:
`r^8 (log r⁻¹)^2 → 0` as `r → 0⁺`.

On `(0,1)`, `0 < log(1/r) < 1/r` (from `Real.log_le_sub_one_of_pos` applied
to `1/r > 1`), hence `r^8 (log r⁻¹)^2 ≤ r^8 · (1/r)^2 = r^6`.  The
descending chain `r^2 ≤ r`, `r^3 ≤ r^2`, …, `r^5 ≤ 1` (each a one-step
`mul_le_mul_of_nonneg_left` from `0 < r < 1`) gives `r^6 ≤ r < ε`.
The metric characterisation `Metric.mem_nhdsWithin_iff` converts the
right-neighborhood filter membership to the ε-δ statement.  No `sorry`. -/
theorem prefactorZero :
    Tendsto (fun r : ℝ => r ^ 8 * (Real.log r⁻¹) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro U hU
  have hset : {r : ℝ | r ^ 8 * (Real.log r⁻¹) ^ 2 ∈ U} ∈ 𝓝[>] 0 := by
    rw [Metric.mem_nhdsWithin_iff]
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    let c := min 1 ε
    have hc0 : 0 < c := by
      rw [lt_min_iff]
      exact ⟨by norm_num, hε⟩
    have hc1 : c ≤ 1 := min_le_left 1 ε
    have hcε : c ≤ ε := min_le_right 1 ε
    refine ⟨c, hc0, ?_⟩
    rintro r ⟨hrb, hri⟩
    have hr0 : 0 < r := hri
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt hr0)] at hrb
    have hrδ : r < c := hrb
    have hr1 : r < 1 := lt_of_lt_of_le hrδ hc1
    have hrε : r < ε := lt_of_lt_of_le hrδ hcε
    have h0inv : 0 < r⁻¹ := inv_pos.2 hr0
    have hlog_pos : 0 < Real.log r⁻¹ := by
      rw [Real.log_inv]
      have hneg : Real.log r < 0 := Real.log_neg hr0 hr1
      linarith
    have hlog_le_inv : Real.log r⁻¹ ≤ r⁻¹ := by
      have : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos h0inv
      linarith
    have hlog2_le : (Real.log r⁻¹) ^ 2 ≤ (r⁻¹) ^ 2 := by
      calc
        (Real.log r⁻¹) ^ 2 = Real.log r⁻¹ * Real.log r⁻¹ := by ring_nf
        _ ≤ Real.log r⁻¹ * r⁻¹ := mul_le_mul_of_nonneg_left hlog_le_inv (le_of_lt hlog_pos)
        _ = r⁻¹ * Real.log r⁻¹ := by ring_nf
        _ ≤ r⁻¹ * r⁻¹ := mul_le_mul_of_nonneg_left hlog_le_inv (le_of_lt h0inv)
        _ = (r⁻¹) ^ 2 := by ring_nf
    have hprod_le : r ^ 8 * (Real.log r⁻¹) ^ 2 ≤ r ^ 8 * (r⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_left hlog2_le (pow_nonneg (le_of_lt hr0) 8)
    have hr6 : r ^ 8 * (r⁻¹) ^ 2 = r ^ 6 := by
      field_simp [ne_of_gt hr0, inv_pow]
    have hr2 : r ^ 2 ≤ r := by
      calc
        r ^ 2 = r * r := by ring_nf
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left (le_of_lt hr1) (le_of_lt hr0)
        _ = r := by ring_nf
    have hr3 : r ^ 3 ≤ r ^ 2 := by
      calc
        r ^ 3 = r ^ 2 * r := by ring_nf
        _ ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left (le_of_lt hr1) (pow_nonneg (le_of_lt hr0) 2)
        _ = r ^ 2 := by ring_nf
    have hr4 : r ^ 4 ≤ r ^ 3 := by
      calc
        r ^ 4 = r ^ 3 * r := by ring_nf
        _ ≤ r ^ 3 * 1 := mul_le_mul_of_nonneg_left (le_of_lt hr1) (pow_nonneg (le_of_lt hr0) 3)
        _ = r ^ 3 := by ring_nf
    have hr5 : r ^ 5 ≤ r ^ 4 := by
      calc
        r ^ 5 = r ^ 4 * r := by ring_nf
        _ ≤ r ^ 4 * 1 := mul_le_mul_of_nonneg_left (le_of_lt hr1) (pow_nonneg (le_of_lt hr0) 4)
        _ = r ^ 4 := by ring_nf
    have hr5_le_1 : r ^ 5 ≤ 1 := by
      calc
        r ^ 5 ≤ r ^ 4 := hr5
        _ ≤ r ^ 3 := hr4
        _ ≤ r ^ 2 := hr3
        _ ≤ r := hr2
        _ ≤ 1 := le_of_lt hr1
    have hr6_le_r : r ^ 6 ≤ r := by
      calc
        r ^ 6 = r * r ^ 5 := by ring_nf
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hr5_le_1 (le_of_lt hr0)
        _ = r := by ring_nf
    have hf_le_r : r ^ 8 * (Real.log r⁻¹) ^ 2 ≤ r := by
      calc
        r ^ 8 * (Real.log r⁻¹) ^ 2 ≤ r ^ 8 * (r⁻¹) ^ 2 := hprod_le
        _ = r ^ 6 := hr6
        _ ≤ r := hr6_le_r
    have hf_lt_eps : r ^ 8 * (Real.log r⁻¹) ^ 2 < ε := lt_of_le_of_lt hf_le_r hrε
    have hnonneg : 0 ≤ r ^ 8 * (Real.log r⁻¹) ^ 2 := by
      apply mul_nonneg
      · exact pow_nonneg (le_of_lt hr0) 8
      · exact sq_nonneg (Real.log r⁻¹)
    have hfU : r ^ 8 * (Real.log r⁻¹) ^ 2 ∈ U := by
      have hball : r ^ 8 * (Real.log r⁻¹) ^ 2 ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
        exact hf_lt_eps
      exact hεU hball
    exact hfU
  exact hset

/-! The three open conjuncts, together with the closed `amplitudePositive`
    engine and the closed `prefactorZero` engine, reassemble the non-free
    pillar `R2.H2.R1.H4`.  Provable by the kernel; no `sorry`. -/
theorem main : H1 → H2 → H3 →
  OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1.H4 := by
  intro h1 h2 h3 g hn hg hreg
  have a1 := h1 g hn hg hreg
  have a2 := h2 g hn hg a1
  have a3 := h3 g hn hg a2
  rcases a3 with ⟨C, hC, order, ho, T, hconv, hrec, hop, hc, hs, hx⟩
  have hamp : 0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 :=
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.amplitudePositive g hg
  have hTT : T.TraceTest := ⟨hc, hamp, hs, hx⟩
  have hP : T.Properties order := ⟨hconv, hrec, hop, hTT⟩
  exact ⟨C, hC, order, ho, T, hP⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1
