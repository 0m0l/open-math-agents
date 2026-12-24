import Mathlib

/-!
# Could unramified Galois groups satisfy a version of property tau?

Source: https://mathoverflow.net/questions/107817
Credit: @nlhoahiep

Question, as the source states it:
MathOverflow 107817 (Jordan Ellenberg, posing an experimental question for his article
*Superstrong approximation for monodromy groups*, MSRI Publ. 61 / arXiv:1210.3757):
"Let S be a finite set of primes p_1, ..., p_k. Let G be the Galois group of the maximal
totally real extension of Q unramified away from S. We want to ask whether G satisfies a
version of property tau. ... (E): There exists a constant c such that, for every finite
totally real extension K/Q, and every k-tuple g_1, .. g_k ∈ Gal(K/Q) such that g_i lies
in an inertia group over p_i and the g_1, .. g_k together generate Gal(K/Q), the Cayley
graph on Gal(K/Q) with generators g_1, .. g_k has spectral gap at least c. Is (E) plausible?"
As noted in the MathOverflow update and in Ellenberg's published formulation (arXiv:1210.3757,
Section 5, Question 15), wild cyclotomic cyclic quotients `ℚ(ζ_{p^n})^+` refute the wild
version with spectral gaps tending to zero. The resulting tame question (Ellenberg,
arXiv:1210.3757, Section 5, Question 15, first part) asks:
"Let S be a finite set of primes, K_S^t the maximal extension of Q unramified outside S and
tamely ramified at S, and G_S^t = Gal(K_S^t/Q). For each integer k, we can consider the family
of all Cayley graphs on finite quotients G of G_S^t endowed with subsets (g_1, ..., g_k)
generating G. We say that G_S^t has property τ̂_k if there is a uniform spectral gap for all
such Cayley graphs. Question 15: Does G_S^t have property τ̂_k for all k?"

Conventions:
* We formalize the tame formulation (Ellenberg, arXiv:1210.3757, Section 5, Question 15,
  first part), which resolves the wild cyclotomic counterexample noted in the MO update: for
  every finite set of primes `S` and every `k : ℕ`, the Galois group `G_S^t` of the maximal
  extension of `ℚ` unramified outside `S` and tamely ramified at `S` has property `τ̂_k`.
* Finite quotients of `G_S^t` correspond to finite Galois extensions `K / ℚ` (encoded as
  `K : Type` with `[Field K] [NumberField K] [IsGalois ℚ K]`) that are unramified at every
  rational prime `p ∉ S` and tamely ramified at every rational prime `p ∈ S`. Every finite
  extension of `ℚ` is isomorphic as a `ℚ`-algebra to one in `Type`, so quantifying over
  `K : Type` loses nothing.
* Since `ℤ / pℤ` is finite and hence perfect, a prime ideal `P` of `𝓞 K` lying over `pℤ` is
  unramified over `ℚ` iff `P.ramificationIdx ℤ = 1`, and tamely ramified over `ℚ` iff
  `¬ (p ∣ P.ramificationIdx ℤ)`.
* The spectral gap of the undirected Cayley multigraph of a finite group `G` with respect to a
  generating `k`-tuple `g : Fin k → G` is defined via the Rayleigh quotient of its
  combinatorial Laplacian: `c * ∑ x, (f x)^2 ≤ ∑ i, ∑ x, (f (x * g i) - f x)^2` for all
  `f : G → ℝ` with `∑ x, f x = 0`. For fixed `k ≥ 1`, a uniform positive lower bound `c > 0`
  is equivalent (up to the fixed factor `2k`) to a uniform positive lower bound on the
  one-sided normalized spectral gap `1 - λ₂` (which is the standard notion for Property `(τ)`,
  since bipartite quotients such as quadratic extensions have `-1` in their normalized
  adjacency spectrum). For `k = 0`, only the trivial group is generated, where every `c > 0`
  holds vacuously.
* Quantifying over all generating `k`-tuples `g : Fin k → G` (allowing repetitions or `1`) is
  equivalent over all `k : ℕ` to quantifying over generating subsets of size `k`, and differs
  from the simple Cayley graph Laplacian by at most a factor of `2k`.

`main` states the positive answer (that `G_S^t` has property `τ̂_k` for every finite set of
primes `S` and every `k : ℕ`).
-/

namespace OMA.S_mo_107817

open scoped NumberField

/-- A number field `K` is unramified outside a finite set `S` of rational primes if every
prime ideal of `𝓞 K` lying over a rational prime `p ∉ S` has ramification index `1`. -/
def IsUnramifiedOutside (S : Finset ℕ) (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (p : ℕ), Nat.Prime p → p ∉ S →
    ∀ (P : Ideal (𝓞 K)), P.IsPrime → P.LiesOver (Ideal.span {(p : ℤ)}) →
      P.ramificationIdx ℤ = 1

/-- A number field `K` is tamely ramified at a finite set `S` of rational primes if every
prime ideal of `𝓞 K` lying over a rational prime `p ∈ S` has ramification index not
divisible by `p`. -/
def IsTamelyRamifiedAt (S : Finset ℕ) (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (p : ℕ), Nat.Prime p → p ∈ S →
    ∀ (P : Ideal (𝓞 K)), P.IsPrime → P.LiesOver (Ideal.span {(p : ℤ)}) →
      ¬ (p ∣ P.ramificationIdx ℤ)

/-- The undirected Cayley multigraph of a finite group `G` with respect to `g : Fin k → G`
has (combinatorial Laplacian) spectral gap at least `c`. -/
def HasSpectralGap {G : Type*} [Group G] [Finite G] {k : ℕ}
    (g : Fin k → G) (c : ℝ) : Prop :=
  letI : Fintype G := Fintype.ofFinite G
  ∀ f : G → ℝ, ∑ x : G, f x = 0 →
    c * ∑ x : G, (f x) ^ 2 ≤ ∑ i : Fin k, ∑ x : G, (f (x * g i) - f x) ^ 2

theorem main :
    ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
    ∀ (k : ℕ),
    ∃ c : ℝ, 0 < c ∧
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      IsUnramifiedOutside S K →
      IsTamelyRamifiedAt S K →
      ∀ (g : Fin k → (K ≃ₐ[ℚ] K)),
        Subgroup.closure (Set.range g) = ⊤ →
        HasSpectralGap g c := by
  sorry

end OMA.S_mo_107817
