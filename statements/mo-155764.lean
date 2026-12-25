import Mathlib

/-!
# Hodge-level-0 complete intersections and intersection of two quadrics

Source: https://mathoverflow.net/questions/155764
- Question body: Rapoport (1972) classification of smooth projective complete intersections
  `X(d_1, ..., d_r) ⊂ P^{n+r}` (`n ≥ 1`, `d_i ≥ 2`) of Hodge level `0` (`H^{p,q}(X) = 0` for
  all `p ≠ q`): precisely smooth quadrics `(2)`, the smooth cubic surface `(3)` in `P^3`, and
  even-dimensional intersections of two quadrics `(2, 2)`; plus the remark that if `K_0(C)` is
  a direct summand of `K_0(X)` and is not finitely generated, then `K_0(X)` is not finitely
  generated.
- Comment [1]: an intersection of two even-dimensional quadrics has odd dimension (not even),
  because each quadric `Q_i ⊂ P^N` has dimension `N - 1`, so `N - 1` even implies `N - 2` odd.
- Comment [3]: the intersection of two quadric surfaces in `P^3` is a smooth curve of degree `4`
  and genus `1` (an elliptic curve, so `h^{1,0} = 1 ≠ 0` and Hodge level `0` fails).

Formalized as exact arithmetic/combinatorial theorems on multidegrees `d : List ℕ` via Deligne's
SGA 7 XI criterion `q_min = ⌊(n - ∑(d_i - 1)) / max_i d_i⌋ + 1` (requiring `n ≥ e` and
`n - e ≥ ⌊(n - 1) / 2⌋ * max_i d_i` for `H^{p,q}(X) = 0` whenever `p ≠ q`), complete-intersection
adjunction canonical degree and curve genus formulas, dimension parity for intersections of two
quadrics, and the additive-group direct-summand finite-generation obstruction.

Not formalized: scheme-theoretic cohomology `H^{p,q}(X)`, the derived category semiorthogonal
decomposition of Bondal-Orlov, or the Grothendieck group `K_0(X)` of an algebraic variety.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_155764

/-- Sum of `(d_i - 1)` for a multidegree list `d`. -/
def excessDeg (d : List ℕ) : ℕ :=
  (d.map (fun x => x - 1)).sum

/-- Maximum degree appearing in `d`. -/
def maxDeg (d : List ℕ) : ℕ :=
  d.foldr max 0

/-- Deligne's SGA 7 XI Hodge-level-0 criterion for a smooth complete intersection of dimension
`n ≥ 1` and multidegree `d` (with all `d_i ≥ 2`): `q_min ≥ (n + 1) / 2`. -/
def isHodgeLevelZeroCI (n : ℕ) (d : List ℕ) : Prop :=
  excessDeg d ≤ n ∧ ((n - 1) / 2) * maxDeg d ≤ n - excessDeg d

/-- Canonical bundle degree `∑ d_i - (n + r + 1)` of a complete intersection of dimension `n`
and multidegree `d` in `P^{n + d.length}`. -/
def canonicalDeg (n : ℕ) (d : List ℕ) : ℤ :=
  (d.sum : ℤ) - ((n + d.length + 1 : ℕ) : ℤ)

/-- Arithmetic genus formula `1 + (∏ d_i) * (∑ d_i - (d.length + 2)) / 2` for a smooth complete
intersection curve (`n = 1`) in `P^{1 + d.length}`. -/
def ciCurveGenus (d : List ℕ) : ℤ :=
  1 + (d.prod : ℤ) * ((d.sum : ℤ) - ((d.length + 2 : ℕ) : ℤ)) / 2

theorem main : (∀ N : ℕ, 2 ≤ N → Even (N - 1) → Odd (N - 2)) ∧ (∀ n : ℕ, 1 ≤ n → Even n → Odd (n + 1)) ∧ (ciCurveGenus [2, 2] = 1 ∧ canonicalDeg 1 [2, 2] = 0 ∧ ¬ isHodgeLevelZeroCI 1 [2, 2] ∧ (∀ n : ℕ, 1 ≤ n → ¬ Even n → (canonicalDeg n [2, 2] = -((n : ℤ) - 1) ∧ ¬ isHodgeLevelZeroCI n [2, 2]))) ∧ (∀ (n : ℕ) (d : List ℕ), 1 ≤ n → d ≠ [] → (∀ x ∈ d, 2 ≤ x) → (isHodgeLevelZeroCI n d ↔ d = [2] ∨ (d = [3] ∧ n = 2) ∨ (d = [2, 2] ∧ Even n))) ∧ (∀ (A B C : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C], (A ≃+ B × C) → ¬ AddGroup.FG C → ¬ AddGroup.FG A) := by sorry

end OMA.S_mo_155764
