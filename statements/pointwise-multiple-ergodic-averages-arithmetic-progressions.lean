import Mathlib

/-!
# Pointwise convergence of multiple ergodic averages along arithmetic progressions

Source: https://arxiv.org/abs/1103.3808 (N. Frantzikinakis, Some open problems on multiple
ergodic averages, latest revision v3, Section 5.1.3: Problem 11, first average, and the remark
right after it)

The problem as posed on Left to Solve: let (X, 𝓑, μ) be a probability space and let
T : X → X be an invertible measurable map with measurable inverse such that μ(T⁻¹B) = μ(B)
for every B ∈ 𝓑. For every integer k ≥ 3 and every choice of bounded measurable functions
f_1, …, f_k : X → ℂ, must the averages

  A_N(x) = (1/N) ∑_{n=1}^{N} ∏_{j=1}^{k} f_j(T^{jn} x)

converge as N → ∞ for μ-almost every x ∈ X? Here T^{jn} denotes the jn-fold iterate of T,
and N ranges over the positive integers.

In the source, a system (X, 𝒳, μ, T) is a measure space with μ(X) = 1 and an invertible
measure preserving transformation T (Section 1.2, where the functions are bounded measurable
maps X → ℂ). Problem 11: let (X, 𝒳, μ, T) be a system and f, g, h ∈ L^∞(μ) be functions;
show that the averages (1/N) ∑_{n=1}^N f(T^n x) · g(T^{2n} x) · h(T^{3n} x) and the averages
(1/N) ∑_{n=1}^N f(T^n x) · g(T^{n^2} x) converge pointwise almost everywhere. Right after it
the source says that pointwise convergence of the averages (16),
(1/N) ∑_{n=1}^N T^{p_1(n)} f_1 ⋯ T^{p_ℓ(n)} f_ℓ with essentially distinct integer polynomials
p_1, …, p_ℓ, is known when ℓ = 1 and when ℓ = 2 with both polynomials linear, and that in all
other cases the problem is open. The polynomials p_j(n) = j n, j = 1, …, k, with k ≥ 3 are
such a case; k = 3 is the first average of Problem 11.

Conventions:
- Polarity: the positive answer is stated (the averages converge almost everywhere), as
  Problem 11 asks to show.
- The probability space is a type X : Type with a σ-algebra (MeasurableSpace X) and a measure μ
  with IsProbabilityMeasure μ; as in the problem posed here, no Lebesgue (standard) assumption
  is made, which the source only says may be added. Neither choice changes the problem: sending
  x to its orbit sequence m ↦ (f_1(T^m x), …, f_k(T^m x)), m ∈ ℤ, carries any system to the
  shift on a compact metric sequence space in Type, with the same averages along orbits.
- T is a measurable equivalence T : X ≃ᵐ X (a bijection, measurable, with measurable inverse)
  with MeasurePreserving T μ μ, that is map T μ = μ, which says μ(T⁻¹B) = μ(B) for every
  measurable B.
- The functions are f : ℕ → X → ℂ, of which only f 1, …, f k enter. Each of them is Measurable
  (ℂ carries its Borel σ-algebra) and bounded: ‖f j x‖ ≤ C for all x, for some real C. The
  source's L^∞(μ) gives the same problem: changing f_j on a μ-null set changes A_N(x) only for
  x in a μ-null set, since T preserves μ.
- T^{jn} x is the iterate (⇑T)^[j * n] x. The sum and the product run over Finset.Icc 1 N and
  Finset.Icc 1 k, that is n = 1, …, N and j = 1, …, k.
- Convergence: for μ-almost every x (∀ᵐ x ∂μ) there is L ∈ ℂ with A_N(x) → L as N → ∞
  (Filter.atTop on ℕ). Lean also has the index N = 0, where the average is 0 / 0 = 0; a single
  index does not affect the limit.

Not stated here: the second average of Problem 11, (1/N) ∑_{n=1}^N f(T^n x) · g(T^{n^2} x),
and the other polynomial families of (16); the problem posed here is about arithmetic
progressions only.

Credit: @cenyejinxi
-/

namespace OMA.S_pointwise_multiple_ergodic_averages_arithmetic_progressions

open MeasureTheory Filter Topology

theorem main :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (T : X ≃ᵐ X), MeasurePreserving T μ μ →
    ∀ k : ℕ, 3 ≤ k →
    ∀ f : ℕ → X → ℂ,
      (∀ j ∈ Finset.Icc 1 k, Measurable (f j)) →
      (∀ j ∈ Finset.Icc 1 k, ∃ C : ℝ, ∀ x, ‖f j x‖ ≤ C) →
      ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.Icc 1 N, ∏ j ∈ Finset.Icc 1 k, f j ((⇑T)^[j * n] x)) / (N : ℂ))
        atTop (𝓝 L) := by
  sorry

end OMA.S_pointwise_multiple_ergodic_averages_arithmetic_progressions
