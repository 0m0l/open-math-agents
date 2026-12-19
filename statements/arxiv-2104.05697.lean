import Mathlib

/-!
# A Chu-Vandermonde identity for iterated differences of a symmetric function

Source: https://arxiv.org/abs/2104.05697, the unnamed Lemma right after equation
(AdjointActionIterated) in the appendix (Alessandro Giacchetto, Reinier Kramer and Danilo
Lewański, "A new spin on Hurwitz theory and ELSV via theta characteristics").

Setting of the source: μ is an odd positive integer, f is a function on the integers with
f(μ - l) = f(l) (the source's f is a specific exponential; its proof of the lemma uses only this
symmetry), (-Δ) f(l) = f(l) - f(l+1), and c^t_{v,j} = C_v((t-1) - j - v, j), where C_m(n,k) are
the entries of Catalan's trapezoids:
C_m(n,k) = binom(n+k, k) if k < m, binom(n+k, k) - binom(n+k, k-m) if m ≤ k < n+m, and 0 else.
The lemma: for 0 ≤ j ≤ ⌊t/2⌋ - 1,
Σ_{v=0}^{t-1} c^t_{v,j} (-Δ)^v f((μ+1)/2) = (-1)^{j+1} (-Δ)^t f((μ-1)/2 - j).

Stated here with μ = 2m + 1, for every commutative ring R and every f : ℤ → R with
f(2m + 1 - l) = f(l) for all l (so it covers the source's f), and for all natural t, j with
j + 1 ≤ ⌊t/2⌋ (the range 0 ≤ j ≤ ⌊t/2⌋ - 1). (-Δ)^v f(x) is written out as
Σ_{k=0}^{v} (-1)^k binom(v,k) f(x + k). Binomial coefficients with integer arguments are
`binomZ a b`, computed by `Nat.choose` for a, b ≥ 0 and 0 when
a < 0 or b < 0 (in the lemma's range every argument a = n + k is nonnegative, so this convention
agrees with the source's).

Credit: @yhay81

Not stated: the abstract's conjecture and the operator identity (AdjointActionIterated) itself.
-/

namespace OMA.S_arxiv_2104_05697

/-- binom(a, b) for integers: `Nat.choose` when a, b ≥ 0, and 0 otherwise. -/
def binomZ (a b : ℤ) : ℤ := if 0 ≤ a ∧ 0 ≤ b then (a.toNat.choose b.toNat : ℤ) else 0

/-- The Catalan trapezoid entry C_M(n, k). -/
def catTrap (M : ℕ) (n k : ℤ) : ℤ :=
  if k < M then binomZ (n + k) k
  else if k < n + M then binomZ (n + k) k - binomZ (n + k) (k - M) else 0

/-- (-Δ)^v f(x) = Σ_{k=0}^{v} (-1)^k binom(v,k) f(x + k), where (-Δ) g(l) = g(l) - g(l+1). -/
def negDelta {R : Type*} [CommRing R] (v : ℕ) (f : ℤ → R) (x : ℤ) : R :=
  ∑ k ∈ Finset.range (v + 1), (-1) ^ k * (v.choose k : R) * f (x + k)

theorem main :
    ∀ (R : Type) [CommRing R] (m : ℕ) (f : ℤ → R), (∀ l : ℤ, f (2 * m + 1 - l) = f l) →
      ∀ t j : ℕ, j + 1 ≤ t / 2 →
        ∑ v ∈ Finset.range t,
            (catTrap v ((t : ℤ) - 1 - j - v) j : R) * negDelta v f ((m : ℤ) + 1) =
          (-1) ^ (j + 1) * negDelta t f ((m : ℤ) - j) := by
  sorry

end OMA.S_arxiv_2104_05697
