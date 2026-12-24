import Mathlib

/-!
# Multiple ergodic averages along ⌊n^c⌋ for commuting transformations

Source: https://arxiv.org/abs/1103.3808 (N. Frantzikinakis, Some open problems on multiple
ergodic averages, latest revision v3, Section 6.2: Problem 29, second sentence)

In the source (Section 1.2), a system (X, 𝒳, μ, T_1, …, T_ℓ) is a measure space (X, 𝒳, μ)
with μ(X) = 1 together with invertible measure preserving transformations
T_1, …, T_ℓ : X → X that commute, that is T_i T_j = T_j T_i for all i, j ∈ {1, …, ℓ}.
For a function f one writes T f = f ∘ T and T^k = T ∘ ⋯ ∘ T, and [x] denotes the integer
part of x. A sequence (a(n)) is good for multiple convergence of commuting transformations
if for every ℓ ∈ ℕ, every system (X, 𝒳, μ, T_1, …, T_ℓ) and all f_1, …, f_ℓ ∈ L^∞(μ) the
averages (1/N) ∑_{n=1}^{N} T_1^{a(n)} f_1 ⋯ T_ℓ^{a(n)} f_ℓ converge in the mean, that is in
L²(μ) (Section 3.2).

Problem 29: show that if c > 1 is not an integer, then the sequence ([n^c]) is good for
multiple recurrence and convergence of commuting transformations. Moreover, show that if
(X, 𝒳, μ, T_1, …, T_ℓ) is a system and f_1, …, f_ℓ ∈ L^∞(μ), then the L²(μ)-limit

  lim_{N→∞} (1/N) ∑_{n=1}^{N} T_1^{[n^c]} f_1 ⋯ T_ℓ^{[n^c]} f_ℓ

is equal to the L²(μ)-limit lim_{N→∞} (1/N) ∑_{n=1}^{N} T_1^n f_1 ⋯ T_ℓ^n f_ℓ.
(The second limit exists by the theorem of Tao on commuting transformations.)

The problem as posed on Left to Solve is this L²(μ) claim: for such a system with k ≥ 2
maps, a non-integer c > 1 and f_1, …, f_k ∈ L^∞(μ), the averages along a(n) = ⌊n^c⌋
converge in L²(μ) and their limit is the L²(μ) limit of the linear averages.

Conventions:
- Polarity: the claim is stated as true, as Problem 29 asks to show it.
- The probability space is a type X : Type with a σ-algebra (MeasurableSpace X) and a
  measure μ with IsProbabilityMeasure μ. No Lebesgue (standard) assumption is made: the
  source defines a system on any measure space of total mass 1 and only remarks that in
  applications one may further assume it is Lebesgue. This does not change the problem: the
  orbit map x ↦ (f_j(T_1^{m_1} ⋯ T_ℓ^{m_ℓ} x))_{j, m}, m ∈ ℤ^ℓ, carries any system to the
  shifts on a compact metric sequence space in Type, with the same averages and L² norms.
- The number of maps is k : ℕ with 1 ≤ k, the source's ℓ ∈ ℕ. The Left to Solve page writes
  k ≥ 2; the case k = 1 is the case T_2 = id, f_2 = 1 of k = 2, so both ranges give the same
  problem.
- Maps and functions are indexed by Fin k: T 0, …, T (k - 1) and f 0, …, f (k - 1) stand for
  T_1, …, T_k and f_1, …, f_k.
- Invertible measure preserving: each T i : X ≃ᵐ X is a bijection, measurable with
  measurable inverse, and MeasurePreserving (T i) μ μ, that is map (T i) μ = μ, which says
  μ((T i)⁻¹' B) = μ(B) for every measurable B. Commuting: ⇑(T i) ∘ ⇑(T j) = ⇑(T j) ∘ ⇑(T i)
  for all i, j, as maps on X.
- c : ℝ with 1 < c and c ≠ m for every integer m. The integer part [n^c] is
  ⌊(n : ℝ) ^ c⌋₊ (Nat.floor of the real power Real.rpow); for n ≥ 1 we have n^c ≥ 1, so this
  is the usual integer part, and no junk value of rpow occurs.
- T_i^m f = f ∘ T_i^m: the factor T_i^{[n^c]} f_i is x ↦ f i ((⇑(T i))^[⌊(n : ℝ) ^ c⌋₊] x)
  and T_i^n f_i is x ↦ f i ((⇑(T i))^[n] x), with iterates of the map T i. Only nonnegative
  powers occur.
- L^∞(μ): f : Fin k → X → ℂ with MemLp (f i) ⊤ μ, that is f i is a.e. strongly measurable
  and essentially bounded. The values are complex, as in the source (Section 1.2 takes
  bounded measurable f_i : X → ℂ). The averages depend on each f i only up to μ-null sets,
  since every T i preserves μ.
- Averages: (1/N) ∑_{n=1}^{N} is (∑ n ∈ Finset.Icc 1 N, …) / (N : ℂ) and the product over
  j = 1, …, k is ∏ i : Fin k. At N = 0 Lean gives 0 / 0 = 0; one index does not affect a
  limit.
- The equality of the two L²(μ)-limits is stated as: there is L : X → ℂ with MemLp L 2 μ
  such that eLpNorm (A_N - L) 2 μ → 0 and eLpNorm (B_N - L) 2 μ → 0 as N → ∞ (atTop on ℕ,
  norms in ℝ≥0∞), where A_N and B_N are the averages along ⌊n^c⌋ and along n. So both limits
  exist and they coincide. L is asked to lie in L²(μ): eLpNorm of a function that is not a.e.
  strongly measurable is only a lower integral, and the condition keeps the triangle
  inequality, hence the uniqueness of the limit, in force.

Not stated here: the first sentence of Problem 29 as such. Its convergence half is part of
main. Its recurrence half (for every system and A ∈ 𝒳 with μ(A) > 0 there is n ∈ ℕ with
μ(A ∩ T_1^{[n^c]} A ∩ ⋯ ∩ T_ℓ^{[n^c]} A) > 0) is left out, as on the Left to Solve page;
it follows from main, applied to indicator functions of A, together with the multiple
recurrence theorem of Furstenberg and Katznelson for the linear averages.

Credit: @cenyejinxi
-/

namespace OMA.S_multiple_ergodic_averages_sparse_sequences_commuting

open MeasureTheory Filter Topology

theorem main :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (k : ℕ), 1 ≤ k →
    ∀ T : Fin k → X ≃ᵐ X, (∀ i, MeasurePreserving (T i) μ μ) →
      (∀ i j, ⇑(T i) ∘ ⇑(T j) = ⇑(T j) ∘ ⇑(T i)) →
    ∀ c : ℝ, 1 < c → (∀ m : ℤ, (m : ℝ) ≠ c) →
    ∀ f : Fin k → X → ℂ, (∀ i, MemLp (f i) ⊤ μ) →
      ∃ L : X → ℂ, MemLp L 2 μ ∧
        Tendsto (fun N : ℕ => eLpNorm (fun x =>
            (∑ n ∈ Finset.Icc 1 N, ∏ i, f i ((⇑(T i))^[⌊(n : ℝ) ^ c⌋₊] x)) / (N : ℂ) - L x)
          2 μ) atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ => eLpNorm (fun x =>
            (∑ n ∈ Finset.Icc 1 N, ∏ i, f i ((⇑(T i))^[n] x)) / (N : ℂ) - L x)
          2 μ) atTop (𝓝 0) := by
  sorry

end OMA.S_multiple_ergodic_averages_sparse_sequences_commuting
