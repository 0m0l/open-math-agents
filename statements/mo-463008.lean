import Mathlib

/-!
# Are there infinitely many simple integral fusion rings of rank 4?

Source: https://mathoverflow.net/questions/463008
Credit: @leonidasbuechler

Question 1 of the post: are there an infinite number of simple integral fusion rings of
rank `4`? (Question 2 of the post, on `1`-Frobenius ones, is not stated here.)
This file states the affirmative answer to Question 1.

Conventions, following [EGNO15, Chapter 3] as the post does:
* A fusion ring of rank `4` is a unital based ring with basis `b₀ = 1, b₁, b₂, b₃`, given by
  its structure constants `N i j k ∈ ℕ` (the coefficient of `b k` in `b i * b j`):
  `b₀` is the unit, the product is associative, and there is an involution `i ↦ i*` of the
  basis whose linear extension is an anti-involution of the ring, with
  `τ(b i * b j) = δ_{j, i*}`, where `τ` takes the coefficient of `b₀`.
* `FPdim` is the unique ring homomorphism to `ℝ` taking positive values on the basis
  [EGNO15, Prop. 3.3.6], so the ring is integral (all `FPdim (b i)` are integers) iff there
  are positive integers `d i` with `d i * d j = ∑ k, N i j k * d k`.
* A fusion subring is spanned by a set of basis elements containing `b₀` and closed under
  products and duals; the ring is simple if its only fusion subrings are `{b₀}` and the
  whole ring.
* Counting up to isomorphism: an isomorphism of based rings is a permutation of the basis
  fixing `b₀` and preserving the structure constants, so each isomorphism class contains at
  most `3! = 6` structure-constant tables `N`. Hence there are infinitely many such rings up
  to isomorphism iff the set of tables `N` below is infinite.
-/

namespace OMA.S_mo_463008

/-- `N` (with involution `s`) is the table of structure constants of a fusion ring of rank 4
with basis indexed by `Fin 4` and unit `b 0`. -/
def IsFusionRing (N : Fin 4 → Fin 4 → Fin 4 → ℕ) (s : Fin 4 → Fin 4) : Prop :=
  -- `b 0` is the unit
  (∀ j k, N 0 j k = if k = j then 1 else 0) ∧
  (∀ i k, N i 0 k = if k = i then 1 else 0) ∧
  -- associativity: `(b i * b j) * b l = b i * (b j * b l)`
  (∀ i j l m, ∑ k, N i j k * N k l m = ∑ k, N j l k * N i k m) ∧
  -- `s` is an involution of the basis inducing an anti-involution of the ring
  (∀ i, s (s i) = i) ∧
  (∀ i j k, N (s j) (s i) (s k) = N i j k) ∧
  -- `τ (b i * b j) = δ_{j, i*}`
  (∀ i j, N i j 0 = if j = s i then 1 else 0)

/-- Integrality: the Frobenius-Perron dimensions of the basis elements are integers. -/
def IsIntegral (N : Fin 4 → Fin 4 → Fin 4 → ℕ) : Prop :=
  ∃ d : Fin 4 → ℕ, (∀ i, 0 < d i) ∧ ∀ i j, d i * d j = ∑ k, N i j k * d k

/-- Simplicity: no fusion subring other than `{b 0}` and the whole ring. -/
def IsSimple (N : Fin 4 → Fin 4 → Fin 4 → ℕ) (s : Fin 4 → Fin 4) : Prop :=
  ∀ S : Finset (Fin 4), 0 ∈ S →
    (∀ i ∈ S, ∀ j ∈ S, ∀ k, N i j k ≠ 0 → k ∈ S) →
    (∀ i ∈ S, s i ∈ S) →
    S = {0} ∨ S = Finset.univ

/-- The structure-constant tables of simple integral fusion rings of rank 4. -/
def simpleIntegralRankFour : Set (Fin 4 → Fin 4 → Fin 4 → ℕ) :=
  {N | ∃ s : Fin 4 → Fin 4, IsFusionRing N s ∧ IsIntegral N ∧ IsSimple N s}

theorem main : simpleIntegralRankFour.Infinite := by
  sorry

end OMA.S_mo_463008
