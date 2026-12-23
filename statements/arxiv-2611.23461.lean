import Mathlib

/-!
# Beyond Area: Perimeter Optimization in the Planar Skorokhod Embedding Problem

Source: https://arxiv.org/abs/2611.23461
Credit: @myonlinecode1988

Section 7, *Preservation of finite conformal perimeter* (M. Boudabra):
"The central unresolved question is whether
  $m_c(\mu) < \infty \implies \mathrm{Per}_c(U^G_\mu) < \infty$.
The reverse implication is immediate."

This is an OPEN YES/NO QUESTION of the paper, not a claim of the source; the paper states no
expected answer. `main` is its affirmative polarity: a proof or a disproof of `main` settles it.

Setting (Section 1): throughout, $\mu$ is a centered, nondegenerate probability measure on
$\mathbb{R}$ with bounded support. $(Z_t)_{t \ge 0}$ is a planar Brownian motion started at $0$
(generator $\Delta/2$, i.e. two independent standard real Brownian motions) and
$\tau_U = \inf\{t \ge 0 : Z_t \notin U\}$. $\mathcal{C}(\mu)$ is the class of all proper simply
connected domains $U \subsetneq \mathbb{C}$ with $0 \in U$ and $\mathrm{Law}(\mathrm{Re}\, Z_{\tau_U}) = \mu$.
For $U \in \mathcal{C}(\mu)$, $f_U : \mathbb{D} \to U$ is the onto normalized conformal map
($f_U(0) = 0$, $f_U'(0) > 0$), and $\mathrm{Per}_c(U) = 2\pi \|f_U'\|_{H^1}$ ($= +\infty$ if
$f_U' \notin H^1$), where $\|h\|_{H^1} = \sup_{0 \le r < 1} \frac{1}{2\pi}\int_0^{2\pi} |h(re^{i\theta})|\,d\theta$.
$m_c(\mu) = \inf_{U \in \mathcal{C}(\mu)} \mathrm{Per}_c(U)$.
$Q_\mu(u) = \inf\{x : \mu(-\infty, x] \ge u\}$, $q_\mu(t) = Q_\mu(1 - |t|/\pi)$, and the Gross map is
$g_\mu(z) = \sum_{n \ge 1} c_n z^n$ with $c_n = \frac{2}{\pi}\int_0^\pi q_\mu(t)\cos(nt)\,dt$;
$U^G_\mu = g_\mu(\mathbb{D})$ and (by Gross's theorem $g_\mu$ is univalent, $g_\mu(0) = 0$,
$g_\mu'(0) = c_1 > 0$) the paper uses $\mathrm{Per}_c(U^G_\mu) = 2\pi\|g_\mu'\|_{H^1}$ (proof of
Prop. 3.14, Prop. 3.16). We state the right-hand side through this formula.

The exit law is required for every realization of planar Brownian motion on a probability space
(the law does not depend on the realization); we also require that the path a.s. leaves $U$, so
that $Z_{\tau_U}$ is defined.
-/

namespace OMA.S_arxiv_2611_23461

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal

-- definitions the statement needs (no sorry, no axiom)

/-- $2\pi \|h'\|_{H^1} = \sup_{0 \le r < 1} \int_0^{2\pi} |h'(re^{i\theta})|\,d\theta$, valued in
`ℝ≥0∞` (so it is `⊤` exactly when $h' \notin H^1$). -/
noncomputable def hardyPerimeter (h : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ Set.Ico (0 : ℝ) 1,
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖deriv h ((r : ℂ) * exp ((θ : ℂ) * I))‖ₑ

/-- `f` is the onto normalized conformal map from the unit disc to `U`:
holomorphic and injective on the disc, onto `U`, `f 0 = 0`, `f' 0 > 0`. -/
def IsNormalizedConformalMap (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ Set.InjOn f (Metric.ball 0 1) ∧
    f '' Metric.ball 0 1 = U ∧ f 0 = 0 ∧ 0 < (deriv f 0).re ∧ (deriv f 0).im = 0

/-- The conformal perimeter $\mathrm{Per}_c(U) = 2\pi\|f_U'\|_{H^1}$. By the Riemann mapping
theorem, for a proper simply connected domain containing `0` the normalized map is unique,
so this infimum is over a single map. -/
noncomputable def conformalPerimeter (U : Set ℂ) : ℝ≥0∞ :=
  ⨅ (f : ℂ → ℂ) (_ : IsNormalizedConformalMap U f), hardyPerimeter f

/-- The exit time $\tau_U = \inf\{t \ge 0 : Z_t \notin U\}$ of the path `ω` of the planar
process `Z`. -/
noncomputable def exitTime {Ω : Type} (Z : ℝ≥0 → Ω → ℂ) (U : Set ℂ) (ω : Ω) : ℝ≥0 :=
  sInf {t : ℝ≥0 | Z t ω ∉ U}

/-- $U \in \mathcal{C}(\mu)$: `U` is a proper simply connected domain containing `0` and, for
every planar Brownian motion $Z = B_1 + i B_2$ started at `0` (two independent standard real
Brownian motions), the path a.s. exits `U` and $\mathrm{Law}(\mathrm{Re}\, Z_{\tau_U}) = \mu$. -/
def IsAdmissibleEmbedding (μ : Measure ℝ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ IsConnected U ∧ SimplyConnectedSpace U ∧ U ≠ Set.univ ∧ (0 : ℂ) ∈ U ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B₁ B₂ : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B₁ P → IsBrownianReal B₂ P →
      IndepFun (fun ω t => B₁ t ω) (fun ω t => B₂ t ω) P →
      (∀ᵐ ω ∂P, ∃ t, ((B₁ t ω : ℂ) + (B₂ t ω : ℂ) * I) ∉ U) ∧
      P.map (fun ω => B₁ (exitTime (fun t ω => (B₁ t ω : ℂ) + (B₂ t ω : ℂ) * I) U ω) ω) = μ

/-- $m_c(\mu) = \inf_{U \in \mathcal{C}(\mu)} \mathrm{Per}_c(U)$. -/
noncomputable def minConformalPerimeter (μ : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (U : Set ℂ) (_ : IsAdmissibleEmbedding μ U), conformalPerimeter U

/-- The increasing quantile $Q_\mu(u) = \inf\{x \in \mathbb{R} : \mu(-\infty, x] \ge u\}$. -/
noncomputable def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  sInf {x : ℝ | ENNReal.ofReal u ≤ μ (Set.Iic x)}

/-- Gross coefficients $c_n = \frac{2}{\pi}\int_0^\pi Q_\mu(1 - t/\pi)\cos(nt)\,dt$. -/
noncomputable def grossCoeff (μ : Measure ℝ) (n : ℕ) : ℝ :=
  2 / Real.pi * ∫ t in (0 : ℝ)..Real.pi, quantile μ (1 - t / Real.pi) * Real.cos (n * t)

/-- The Gross map $g_\mu(z) = \sum_{n \ge 1} c_n z^n$. -/
noncomputable def grossMap (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (grossCoeff μ (n + 1) : ℂ) * z ^ (n + 1)

/-- Open question (Boudabra, arXiv:2611.23461, Section 7), affirmative polarity: for every
centered, nondegenerate probability measure `μ` on `ℝ` with bounded support,
$m_c(\mu) < \infty \implies \mathrm{Per}_c(U^G_\mu) = 2\pi\|g_\mu'\|_{H^1} < \infty$. -/
theorem main :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∫ x, x ∂μ) = 0 →
      (∀ c : ℝ, μ ≠ Measure.dirac c) →
      (∃ R : ℝ, μ (Set.Icc (-R) R)ᶜ = 0) →
      minConformalPerimeter μ < ⊤ →
      hardyPerimeter (grossMap μ) < ⊤ := by
  sorry

end OMA.S_arxiv_2611_23461
