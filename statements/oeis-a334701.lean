import Mathlib

/-!
# OEIS A334701: Interior degree-2 crossings in a row of n adjacent rectangles with all diagonals

Source: https://oeis.org/A334701 (Jonas Karlsson, *Church Windows*, Jun 22 2026;
N. J. A. Sloane, Jul 3 2020; Andrei Zabolotskii, Jun 6 2026).

Consider the figure made up of a row of `n` adjacent congruent rectangles, normalized affinely to
the strip `[0, n] × [0, 1]` in `ℝ²`, with all vertical sides and diagonals of all possible
sub-rectangles drawn. Equivalently, the segments entering the interior `(0, n) × (0, 1)` are
precisely the line segments joining `(m, 0)` to `(k, 1)` for `0 ≤ m ≤ n` and `0 ≤ k ≤ n`.

`a334701 n` is the number of interior points `(x, y) ∈ (0, n) × (0, 1)` where **exactly two** of
these segments meet (simple joints). The first values for `n = 1, 2, 3, 4, 5, 6` are
`1, 6, 24, 54, 124, 214`.

`a018809 m` (OEIS A018809) is the number of affine lines in `ℝ²` passing through exactly two
points of the `m × m` integer grid `{0, ..., m - 1}²`.

`main` formalizes all three results established by Karlsson (2026) for OEIS A334701:
1. **Explicit formula** (answering Sloane, Jun 22 2020): for every `n : ℕ`,
   `a(n) = ∑_{k=1}^{n} μ(k) * (g₁(n, k)² - 2 g₂(n, k)² + g₃(n, k)²)`,
   where `g_d(n, k) = ∑_{i=1}^{⌊n / (d * k)⌋} (n + 1 - d * k * i)`.
2. **Zabolotskii's conjecture** (Jun 6 2026): for all `n ≥ 2`, `2 * a(n) = A018809(n + 1)`.
3. **Sloane's asymptotic conjecture** (Jul 3 2020): as `n → ∞`,
   `a(n) / (n⁴ / π²) → 11 / 12` (so `a(n) ~ (11 / 12) * n⁴ / π²`).
-/

namespace OMA.S_oeis_a334701

/-- All segments of the `n`-rectangle figure `[0, n] × [0, 1]` that can meet its interior:
the vertical edges `(m, 0)–(m, 1)` and diagonals `(m, 0)–(k, 1)` of all sub-rectangles, for
`0 ≤ m ≤ n` and `0 ≤ k ≤ n`. -/
def figureSegments (n : ℕ) : Set (Set (ℝ × ℝ)) :=
  {s | ∃ m ≤ n, ∃ k ≤ n, s = segment ℝ ((m : ℝ), (0 : ℝ)) ((k : ℝ), (1 : ℝ))}

/-- The open interior `(0, n) × (0, 1)` of the strip `[0, n] × [0, 1]`. -/
def stripInterior (n : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < n ∧ 0 < p.2 ∧ p.2 < 1}

/-- The interior points of the `n`-rectangle figure where exactly two segments cross. -/
def simpleJoints (n : ℕ) : Set (ℝ × ℝ) :=
  {p ∈ stripInterior n | ({s ∈ figureSegments n | p ∈ s}).ncard = 2}

/-- OEIS A334701: the number of interior vertices where exactly two lines cross in a row of `n`
adjacent congruent rectangles with diagonals of all possible sub-rectangles drawn. -/
noncomputable def a334701 (n : ℕ) : ℕ :=
  (simpleJoints n).ncard

/-- The `m × m` integer grid `{0, ..., m - 1}²` embedded in `ℝ²`. -/
def gridPoints (m : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ x < m, ∃ y < m, p = ((x : ℝ), (y : ℝ))}

/-- An affine line in `ℝ²`, defined as the affine span of two distinct points. -/
def IsLine (L : Set (ℝ × ℝ)) : Prop :=
  ∃ p q : ℝ × ℝ, p ≠ q ∧ L = (affineSpan ℝ ({p, q} : Set (ℝ × ℝ)) : Set (ℝ × ℝ))

/-- OEIS A018809: the number of affine lines in `ℝ²` passing through exactly two points of an
`m × m` integer grid. -/
noncomputable def a018809 (m : ℕ) : ℕ :=
  ({L : Set (ℝ × ℝ) | IsLine L ∧ (L ∩ gridPoints m).ncard = 2}).ncard

/-- Auxiliary sum `g_d(n, k) = ∑_{i=1}^{⌊n / (d * k)⌋} (n + 1 - d * k * i)` from Karlsson's
explicit formula for OEIS A334701. -/
def karlssonG (d n k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (n / (d * k)), ((n + 1 : ℤ) - (d * k * i : ℤ))

/-- Karlsson's theorem (2026) settling OEIS A334701:
1. Explicit Möbius formula for `a334701 n`.
2. Zabolotskii's identity `2 * a334701 n = a018809 (n + 1)` for all `n ≥ 2`.
3. Sloane's asymptotic `a334701 n / (n^4 / π^2) → 11 / 12` as `n → ∞`. -/
theorem main :
    (∀ n : ℕ, (a334701 n : ℤ) =
      ∑ k ∈ Finset.Icc 1 n,
        ArithmeticFunction.moebius k *
          (karlssonG 1 n k ^ 2 - 2 * karlssonG 2 n k ^ 2 + karlssonG 3 n k ^ 2)) ∧
    (∀ n : ℕ, 2 ≤ n → 2 * a334701 n = a018809 (n + 1)) ∧
    Filter.Tendsto
      (fun n : ℕ => (a334701 n : ℝ) / ((n : ℝ) ^ 4 / Real.pi ^ 2))
      Filter.atTop (nhds (11 / 12 : ℝ)) := by
  sorry

end OMA.S_oeis_a334701
