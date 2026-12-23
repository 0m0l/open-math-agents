import Mathlib

/-!
# Limit theorem for the distortion of i.i.d. random points on a compact metric measure space

Source: https://arxiv.org/abs/2109.04106, Theorem `thm:distortion` (Section 4).

Let `(M, d)` be a nonempty compact metric space equipped with a finite Borel measure `μ`
whose small balls satisfy the uniform volume asymptotic of Lemma `lem:volumeofballs`:
`μ(B(p, r)) / (ω * r^d) → 1` as `r → 0⁺`, uniformly in `p ∈ M`, for some `d ≥ 1` and `ω > 0`.
Let `γ > 0`, let `hν : M → ℝ` be a measurable density bounded below by some `c > 0` such
that `ν := μ.withDensity (fun x => ENNReal.ofReal (hν x))` is a probability measure, and
let `X : ℕ → Ω → M` be i.i.d. random variables with law `ν` on a probability space `(Ω, P)`.
Define the rescaled distortion
`Z_n(ω) := n^(γ/d) * ∫_M min_{0 ≤ i < n} d(x, X_i(ω))^γ dμ(x)`
and the limit constant
`z := ω^(-γ/d) * Γ(1 + γ/d) * ∫_M hν(x)^(-γ/d) dμ(x)`.
Then `Z_n → z` in `L_p(Ω)` for every `p ∈ (0, ∞)`, i.e.,
`(∫_Ω |Z_n(ω) - z|^p dP(ω))^(1/p) → 0` as `n → ∞`.

Conventions:
- Rather than constructing smooth Riemannian manifolds and quoting Blümlinger's lemma
  (`lem:volumeofballs`), we take its uniform ball-volume asymptotic conclusion directly
  as a hypothesis on `(M, μ)`.
- `P_n = {X_0, ..., X_{n-1}}` is represented by `distToFin n X x ω = min_{i : Fin n} dist x (X i ω)`.
- `L_p(Ω)` convergence for `0 < p < ∞` is stated as
  `Filter.Tendsto (fun n => (∫ ω, |distortion γ d μ X n ω - z| ^ p ∂P) ^ (1 / p)) atTop (nhds 0)`.

Not stated: the main Sobolev recovery theorem (`thm:main`), `cor:optimal`,
`pro:randomdistortion`, `cor:disc`, `cor:disc-ran`, `lem:expbilip`,
`lem:integraltransfer`, `pro:equivalence`, `lem:volumeofballs`, and the proof of
`lem:ahlfors` as a separate exported theorem (it is derived internally).

Credit: @yhay81
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace OMA.S_arxiv_2109_04106

/-- Distance from `x` to the finite random point set `{X 0 ω, ..., X (n - 1) ω}`. -/
def distToFin {M Ω : Type*} [PseudoMetricSpace M] (n : ℕ) (X : ℕ → Ω → M)
    (x : M) (ω : Ω) : ℝ :=
  if h : 0 < n then
    (Finset.univ : Finset (Fin n)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
      (fun i => dist x (X i ω))
  else 0

/-- Rescaled `γ`-distortion `n^(γ/d) ∫_M dist(x, P_n)^γ dμ(x)`. -/
noncomputable def distortion {M Ω : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (γ : ℝ) (d : ℕ) (μ : Measure M) (X : ℕ → Ω → M) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) ^ (γ / (d : ℝ)) * ∫ x, (distToFin n X x ω) ^ γ ∂μ

/-- Theorem `thm:distortion` of arXiv:2109.04106: `Z_n → z` in `L_p(Ω)` for all
`p ∈ (0, ∞)` under the uniform small-ball volume asymptotic of Lemma `lem:volumeofballs`. -/
theorem main :
    ∀ {M Ω : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
      [MeasurableSpace M] [BorelSpace M] [MeasurableSpace Ω]
      (d : ℕ) (ω₀ γ c : ℝ) (μ : Measure M) (hν : M → ℝ) (P : Measure Ω) (X : ℕ → Ω → M),
      0 < d → 0 < ω₀ → 0 < γ → 0 < c →
      IsFiniteMeasure μ →
      (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x : M, ∀ r : ℝ,
        0 < r → r < r₀ → |(μ (Metric.ball x r)).toReal / (ω₀ * r ^ d) - 1| < ε) →
      Measurable hν →
      (∀ x : M, c ≤ hν x) →
      IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (hν x))) →
      IsProbabilityMeasure P →
      (∀ i : ℕ, Measurable (X i)) →
      iIndepFun X P →
      (∀ i : ℕ, Measure.map (X i) P = μ.withDensity (fun x => ENNReal.ofReal (hν x))) →
      let z : ℝ := ω₀ ^ (-γ / (d : ℝ)) * Real.Gamma (1 + γ / (d : ℝ)) *
        ∫ x, (hν x) ^ (-γ / (d : ℝ)) ∂μ
      ∀ p : ℝ, 0 < p →
        Tendsto (fun n => (∫ ω, |distortion γ d μ X n ω - z| ^ p ∂P) ^ (1 / p))
          atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2109_04106
