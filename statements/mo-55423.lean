import Mathlib

/-!
# Constructing non-torsion rational points over ℚ on elliptic curves of rank at least 2

Source: https://mathoverflow.net/questions/55423
Credit: @sfsdffdfaafa

Helfgott asks how to construct a point of infinite order in `E(ℚ)` when the rank
of an elliptic curve `E` over `ℚ` is at least 2. The post allows the
Birch–Swinnerton-Dyer conjecture, so that this rank may be read as the algebraic
rank or as the analytic rank.

What `main` states: if either rank is at least 2, then `E(ℚ)` has a point of
infinite order. That is the point the requested construction returns.

Noted, and not part of the claim: if the rank is 1, the Gross–Zagier construction
does the job. The Heegner point on `X₀(N)`, pushed to `E` by the modular
parametrization, has infinite order when the analytic rank is 1. If the rank is
0, no such point exists. Gross–Zagier does not supply the point once the analytic
rank is at least 2, because `L'(E, 1) = 0` and the Heegner point is then torsion.

Not stated: Mazur–Swinnerton-Dyer, *Arithmetic of Weil curves*, Invent. Math. 25
(1974), §2.4, is described only as a modular-parametrization construction (the
trace of the image of an imaginary-axis ramification point) that seems to work a
positive proportion of the time, not always. The post asks whether that has been
proved to happen infinitely often. That frequency question is not asserted.

Conventions:
* `E` is a Weierstrass model over `ℚ` with unit discriminant (`IsElliptic`).
* `E(ℚ)` is `E.toAffine.Point`: the nonsingular points in affine coordinates,
  including the point at infinity, which is the identity.
* A point has infinite order when `addOrderOf P = 0` (it is non-torsion).
* The algebraic rank is `Module.rank ℤ E(ℚ)`, the largest cardinal of a
  `ℤ`-linearly independent set of rational points. `Module.finrank` is not used:
  it is `0` for a module of infinite rank, and Mordell–Weil is not in Mathlib.
* The analytic rank is at least `n` when some meromorphic continuation of the
  Hasse–Weil series `E.LSeries` — meromorphic on `ℂ` and equal to the series for
  `Re s > 3/2`, as in the pinned Birch–Swinnerton-Dyer statement — has finite
  order at least `n` at `s = 1`.
-/

namespace OMA.S_mo_55423

/-- The algebraic rank of `E(ℚ)`. -/
noncomputable def algebraicRank (E : WeierstrassCurve ℚ) : Cardinal :=
  Module.rank ℤ E.toAffine.Point

/-- `L` continues the L-series of `E` meromorphically: it is meromorphic on `ℂ`
and agrees with `E.LSeries` on the half-plane of absolute convergence. -/
def IsMeromorphicContinuation (E : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- The analytic rank of `E` is at least `n`. -/
def AnalyticRankAtLeast (E : WeierstrassCurve ℚ) (n : ℕ) : Prop :=
  ∃ L : ℂ → ℂ, IsMeromorphicContinuation E L ∧
    ∃ r : ℕ, n ≤ r ∧ meromorphicOrderAt L 1 = r

/-- If the algebraic or the analytic rank is at least 2, `E(ℚ)` has a point of
infinite order. Rank 1 is the Gross–Zagier case noted above, not this claim. -/
theorem main :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      (2 : Cardinal) ≤ algebraicRank E ∨ AnalyticRankAtLeast E 2 →
        ∃ P : E.toAffine.Point, addOrderOf P = 0 := by
  sorry

end OMA.S_mo_55423
