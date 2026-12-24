import Mathlib

/-!
# Hertling-type lower bound for the variance of a reflexive polytope

Source: https://arxiv.org/abs/2611.41076 (A. Douai, On the lower bounds of the variance of a
reflexive polytope, v1: inequality (10) of Theorem 3.1 with Definition 3.2, expected for all
reflexive polytopes in the Introduction and Remark 3.3; Proposition 3.6 proves it for n ≤ 4)

Let `P` be a full dimensional lattice polytope in `ℝ^n` containing the origin as an interior
point. For a positive integer `ℓ` set `L_P(ℓ) = Card((ℓP) ∩ ℤ^n)`, and `L_P(0) = 1`. The
`h*`-vector `h*_P(z) = h*_0 + h*_1 z + ... + h*_n z^n` of `P` is defined by
`∑_{m ≥ 0} L_P(m) z^m = h*_P(z) / (1 - z)^(n+1)` (equation (6)); its coefficients are integers
and `μ_P = h*_0 + h*_1 + ... + h*_n` is the normalized volume of `P`. The polytope `P` is
reflexive if its polar polyhedron `P* = {u ∈ ℝ^n | ⟨u, v⟩ ≥ -1 for all v ∈ P}` is also a lattice
polytope (Section 2.3). The variance of a reflexive polytope `P` in `ℝ^n` is
`V_P = (1/μ_P) ∑_{i=0}^n h*_i (i - n/2)^2` (Theorem 3.1, Definition 3.2).

Inequality (10), `V_P ≥ n/12`, is the combinatorial counterpart of the global version of
Hertling's conjecture on the variance of the spectrum of a singularity: Theorem 3.1 derives it
from that conjecture for simplicial reflexive `P`, the paper expects it for all reflexive
polytopes (Introduction; Remark 3.3: it remains probably true without simpliciality), and
Proposition 3.6 proves it for `1 ≤ n ≤ 4` (for `n = 4` through the Kreuzer-Skarke
classification). The open problem: every reflexive polytope `P` of dimension `d ≥ 5` satisfies
`V(P) ≥ d/12`.

Conventions:
- `ℝ^d` is `Fin d → ℝ` (its product topology is the usual one) with the dot product
  `⟨u, v⟩ = ∑ i, u i * v i`; `ℤ^d` is `Fin d → ℤ`, sent into `ℝ^d` coordinatewise by
  `latticePoint`.
- A lattice polytope is the convex hull (`convexHull ℝ`) of a finite set of points of `ℤ^d`.
- `IsReflexive P`: `P` is a lattice polytope, `0 ∈ interior P` (so `P` is full dimensional), and
  the polar `{u | ∀ v ∈ P, -1 ≤ ⟨u, v⟩}`, with the paper's sign convention, is a lattice
  polytope. Reflexive polytopes in `ℝ^d` are full dimensional, so their dimension is `d`.
- `ehrhartCount P ℓ` is `L_P(ℓ)`: for `ℓ ≥ 1` the number (`Set.ncard`; the set is finite as `P`
  is bounded) of `z ∈ ℤ^d` with `z = ℓ • v` for some `v ∈ P`, and `ehrhartCount P 0 = 1`, as in
  the paper.
- `hStar P j` is the coefficient of `z^j` in `(1 - z)^(d+1) * ∑_{m ≥ 0} L_P(m) z^m` in `ℤ⟦z⟧`:
  equation (6) multiplied through by the unit `(1 - z)^(d+1)` of `ℤ⟦z⟧`.
- `variance P` is the quotient of the two real sums over `i ∈ Finset.range (d + 1)`, that is
  `i = 0, ..., d`. Its denominator `μ_P` is positive for every lattice polytope with nonempty
  interior, so the division is a genuine one. The inequality is non-strict, as in (10).
- The range `d ≥ 5` is the problem's: it is the part of (10) that Proposition 3.6 leaves open.

Not stated here: the cases `d ≤ 4` (Proposition 3.6), and Conjecture 3.12 (the sequence `r_n`
of best constants is weakly decreasing and positive, and equals `r_{P_max}` for `n ≥ 4`), which
refines (10).

Credit: @cenyejinxi
-/

namespace OMA.S_hertling_variance_lower_bound_conjecture

/-- The point of `ℝ^d` with the integer coordinates of `z`. -/
def latticePoint {d : ℕ} (z : Fin d → ℤ) : Fin d → ℝ := fun i => (z i : ℝ)

/-- `P` is a lattice polytope: the convex hull of finitely many points of `ℤ^d`. -/
def IsLatticePolytope {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  ∃ V : Finset (Fin d → ℤ), P = convexHull ℝ (latticePoint '' (V : Set (Fin d → ℤ)))

/-- The polar polyhedron of the paper: `{u | ⟨u, v⟩ ≥ -1 for all v ∈ P}`. -/
def polar {d : ℕ} (P : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {u | ∀ v ∈ P, -1 ≤ ∑ i, u i * v i}

/-- A reflexive polytope (Section 2.3): a lattice polytope containing the origin as an interior
point whose polar polyhedron is also a lattice polytope. -/
def IsReflexive {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  IsLatticePolytope P ∧ (0 : Fin d → ℝ) ∈ interior P ∧ IsLatticePolytope (polar P)

/-- `L_P(ℓ)`: the number of lattice points of the dilate `ℓP` for `ℓ ≥ 1`, and `L_P(0) = 1`. -/
noncomputable def ehrhartCount {d : ℕ} (P : Set (Fin d → ℝ)) (ℓ : ℕ) : ℕ :=
  if ℓ = 0 then 1 else {z : Fin d → ℤ | ∃ v ∈ P, latticePoint z = (ℓ : ℝ) • v}.ncard

/-- The coefficient `h*_j` of the `h*`-vector, from `h*_P(z) = (1 - z)^(d+1) ∑_{m ≥ 0} L_P(m) z^m`
(equation (6) of the source). -/
noncomputable def hStar {d : ℕ} (P : Set (Fin d → ℝ)) (j : ℕ) : ℤ :=
  PowerSeries.coeff (R := ℤ) j
    ((1 - PowerSeries.X) ^ (d + 1) * PowerSeries.mk (fun m => (ehrhartCount P m : ℤ)))

/-- The variance `V_P = (∑_{i=0}^d h*_i (i - d/2)^2) / (∑_{i=0}^d h*_i)`. -/
noncomputable def variance {d : ℕ} (P : Set (Fin d → ℝ)) : ℝ :=
  (∑ i ∈ Finset.range (d + 1), (hStar P i : ℝ) * ((i : ℝ) - (d : ℝ) / 2) ^ 2) /
    ∑ i ∈ Finset.range (d + 1), (hStar P i : ℝ)

/-- Every reflexive polytope `P` in `ℝ^d` with `d ≥ 5` has variance `V(P) ≥ d/12`. -/
theorem main : ∀ d : ℕ, 5 ≤ d → ∀ P : Set (Fin d → ℝ), IsReflexive P →
    (d : ℝ) / 12 ≤ variance P := by
  sorry

end OMA.S_hertling_variance_lower_bound_conjecture
