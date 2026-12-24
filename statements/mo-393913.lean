import Mathlib

/-!
# Convergence in $S'(\mathbb R^d)$ of the paraproduct $\dot{T}_uv$

Source: https://mathoverflow.net/questions/393913
Credit: @bufoproover

Let $d$ be a positive integer. With the Euclidean norm, let $B=B(0,4/3)$
be the open ball, $C=\{\xi:3/4\leq\|\xi\|_2\leq8/3\}$, and
$\widetilde C=\{\xi:1/12\leq\|\xi\|_2\leq10/3\}$.

Fix a Littlewood–Paley decomposition as in Section 2.2 of Bahouri, Chemin,
and Danchin: $\chi$ and $\varphi$ are smooth radial functions with values
in $[0,1]$ and compact supports contained in $B$ and $C$, respectively.
The nonnegative dilates of $\varphi$, together with $\chi$, sum to one
everywhere, and all integer dilates of $\varphi$ sum to one off the origin.
Here support means the closure of the nonzero set.

For $j\in\mathbb Z$, set $\dot S_j=\chi(2^{-j}D)$ and
$\dot\Delta_j=\varphi(2^{-j}D)$. The symbols are written in angular
frequency, so the multiplier uses $2\pi\xi$ in Mathlib's Fourier coordinates.
Real tempered distributions are represented by their complexifications:
their values on real-valued Schwartz tests are real. Each compactly
supported smooth multiplier output has a unique continuous representative,
which is smooth. The definition selects this representative, with a zero
default only outside the case where such a representative exists.

Let $S'_h$ consist of the tempered distributions $u$ for which
$\|\dot S_j u\|_{L^\infty(\mathbb R^d)}$ tends to zero as $j\to-\infty$.
The norm is the essential supremum with respect to Lebesgue measure.

The question asks for the convergence claimed in Remark 2.46: if
$u,v\in S'_h$, then the formal homogeneous paraproduct
$\sum_{j\in\mathbb Z}\dot S_{j-1}u\,\dot\Delta_j v$ makes sense in $S'$.
The Fourier support of each summand lies in $2^j\widetilde C$. The product
is taken pointwise on the smooth representatives. As in the question,
convergence means that pairing with each real Schwartz test $f$ gives a
convergent real series. Its partial sums run over inclusive integer
intervals $[a,b]$, with $a\to-\infty$ and $b\to+\infty$ independently.
-/

namespace OMA.S_mo_393913

open MeasureTheory
open scoped BigOperators Topology

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def scaledSymbol {d : ℕ} (m : SchwartzMap (Space d) ℝ)
    (j : ℤ) (ξ : Space d) : ℝ :=
  m ((2 : ℝ) ^ (-j) • ξ)

def IsLittlewoodPaley {d : ℕ} (χ φ : SchwartzMap (Space d) ℝ) : Prop :=
  tsupport (χ : Space d → ℝ) ⊆ Metric.ball (0 : Space d) (4 / 3 : ℝ) ∧
  tsupport (φ : Space d → ℝ) ⊆
    {ξ : Space d | (3 / 4 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (8 / 3 : ℝ)} ∧
  (∀ ξ η : Space d, ‖ξ‖ = ‖η‖ → χ ξ = χ η ∧ φ ξ = φ η) ∧
  (∀ ξ : Space d, χ ξ ∈ Set.Icc (0 : ℝ) 1 ∧ φ ξ ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ ξ : Space d,
    HasSum (fun j : ℕ => scaledSymbol φ (j : ℤ) ξ) (1 - χ ξ)) ∧
  (∀ ξ : Space d, ξ ≠ 0 → HasSum (fun j : ℤ => scaledSymbol φ j ξ) 1)

def IsRealDistribution {d : ℕ} (u : TemperedDistribution (Space d) ℂ) : Prop :=
  ∀ f : SchwartzMap (Space d) ℂ, (∀ x, (f x).im = 0) → (u f).im = 0

def Represents {d : ℕ} (u : TemperedDistribution (Space d) ℂ)
    (g : Space d → ℝ) : Prop :=
  Continuous g ∧
    ∀ f : SchwartzMap (Space d) ℂ,
      Integrable (fun x => (g x : ℂ) * f x) volume ∧
      u f = ∫ x, (g x : ℂ) * f x ∂volume

noncomputable def dyadicCutoff {d : ℕ} (m : SchwartzMap (Space d) ℝ)
    (j : ℤ) (u : TemperedDistribution (Space d) ℂ) : Space d → ℝ := by
  classical
  let w := TemperedDistribution.fourierMultiplierCLM ℂ
    (fun ξ : Space d => (scaledSymbol m j ((2 * Real.pi) • ξ) : ℂ)) u
  exact if h : ∃ g : Space d → ℝ, Represents w g then Classical.choose h else 0

def InSh {d : ℕ} (χ : SchwartzMap (Space d) ℝ)
    (u : TemperedDistribution (Space d) ℂ) : Prop :=
  Filter.Tendsto (fun j : ℤ => eLpNorm (dyadicCutoff χ j u) ⊤ volume)
    Filter.atBot (𝓝 0)

def Claim : Prop :=
    ∀ (d : ℕ), 0 < d →
    ∀ (χ φ : SchwartzMap (Space d) ℝ), IsLittlewoodPaley χ φ →
    ∀ (u v : TemperedDistribution (Space d) ℂ),
      IsRealDistribution u → IsRealDistribution v → InSh χ u → InSh χ v →
    ∀ f : SchwartzMap (Space d) ℝ, ∃ L : ℝ,
      Filter.Tendsto
        (fun p : ℤ × ℤ =>
          ∑ j ∈ Finset.Icc p.1 p.2,
            ∫ x, dyadicCutoff χ (j - 1) u x * dyadicCutoff φ j v x * f x ∂volume)
        ((Filter.atBot : Filter ℤ) ×ˢ (Filter.atTop : Filter ℤ))
        (𝓝 L)


theorem main : Claim := by
  sorry

end OMA.S_mo_393913
