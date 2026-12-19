import Mathlib

/-!
# Gauss congruences for representation numbers of 4n-dimensional lattices

Source: https://mathoverflow.net/questions/483168
Credit: @anthoctz

A sequence of integers `(a n)_{n ≥ 1}` satisfies the Gauss congruence if
`∑_{d ∣ n} μ(d) a(n / d) ≡ 0 (mod n)` for every `n ≥ 1`. The question observes that this holds
when `a n` is the number of points of the cubic lattice `ℤ^4` at squared distance `n` from the
origin, that a similar result appears to hold for other `4n`-dimensional lattices, and asks what
makes `4n`-dimensional lattices special.

A comment on the page explains that the observed cases come from theta series that are Eisenstein
series, and that the congruence fails for the `24`-dimensional Leech lattice. The statement records
that dimension divisible by `4` alone does not force the Gauss congruence: it already fails for some
cubic lattice `ℤ^(4m)` (for `ℤ^12` at `n = 3`).
-/

namespace OMA.S_mo_483168

/-- `r k n` is the number of points `v ∈ ℤ^k` with `v₁² + ⋯ + v_k² = n` (every such point has
coordinates in `[-n, n]`). -/
noncomputable def r (k n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin k => Finset.Icc (-(n : ℤ)) n).filter
    fun v => ∑ i, v i ^ 2 = (n : ℤ)).card

/-- The Gauss congruence `∑_{d ∣ n} μ(d) a(n / d) ≡ 0 (mod n)` for all `n ≥ 1`. -/
def GaussCongruence (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * a (n / d)

/-- Not every cubic lattice `ℤ^(4m)` (`m ≥ 1`) has representation numbers satisfying the Gauss
congruence. -/
theorem main : ¬ ∀ m : ℕ, 1 ≤ m → GaussCongruence fun n => (r (4 * m) n : ℤ) := by
  sorry

end OMA.S_mo_483168
