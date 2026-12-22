import Mathlib

/-!
# Classical Morse Theory

Source: https://mathoverflow.net/questions/249637
Credit: @chenyangsu

The question recalls Smale's theorem: every closed, simply connected smooth manifold of
dimension greater than 5 whose integral homology is torsion free admits a perfect Morse
function. It asks whether, after Perelman, the dimension restriction has been removed, that
is, whether the same holds in every dimension.

Conventions.
* A closed smooth `n`-manifold is a compact Hausdorff second countable space with a
  `C^∞` atlas modelled on `EuclideanSpace ℝ (Fin n)` (no boundary).
* `H_k(M; ℤ)` is Mathlib's singular homology with coefficients in `ℤ`. Torsion free means
  that every `H_k(M; ℤ)` is a torsion free abelian group, and the `k`-th Betti number is
  `Module.rank ℤ (H_k(M; ℤ))`.
* For a smooth `f : M → ℝ`, a critical point is a point where `mfderiv f p = 0`. The Hessian at
  `p` is the second derivative of `f` read in the preferred chart at `p`. At a critical point it
  is a symmetric bilinear form whose congruence class does not depend on the chart.
  It is nondegenerate when no nonzero vector is in its kernel, and the Morse index is the
  largest dimension of a subspace on which it is negative definite (Sylvester's law of inertia:
  this is the number of negative eigenvalues).
* A Morse function is a smooth function all of whose critical points are nondegenerate. It is
  perfect when, for every `k`, the number of critical points of index `k` equals the `k`-th
  Betti number. Counts are cardinals, so no finiteness is assumed or lost.

Smale proved the statement below for `n ≥ 6`. For `n ≤ 3` it holds (for `n = 3` by Perelman).
The case `n = 4` is open: there it would imply the smooth `4`-dimensional Poincaré conjecture.
-/

namespace OMA.S_mo_249637

open AlgebraicTopology Manifold
open scoped ContDiff Manifold

universe u

noncomputable section

/-- Integral singular homology `H_k(X; ℤ)`. -/
abbrev integralHomology (X : Type u) [TopologicalSpace X] (k : ℕ) : ModuleCat.{u} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)

variable (n : ℕ) {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- `p` is a critical point of `f`: the differential of `f` at `p` vanishes. -/
def IsCriticalPoint (f : M → ℝ) (p : M) : Prop :=
  mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p = 0

/-- The Hessian of `f` at `p`, computed in the preferred chart at `p`:
`hessian f p u v = D²(f ∘ φ⁻¹)(φ p)(u, v)` with `φ = extChartAt (𝓡 n) p`. -/
def hessian (f : M → ℝ) (p : M) (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (fderiv ℝ (f ∘ (extChartAt (𝓡 n) p).symm)) (extChartAt (𝓡 n) p p) u v

/-- The Hessian of `f` at `p` is nondegenerate: only the zero vector is in its kernel. -/
def IsNondegenerateAt (f : M → ℝ) (p : M) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → ∃ v, hessian n f p u v ≠ 0

/-- The Morse index of `f` at `p`: the largest dimension of a subspace on which the Hessian is
negative definite. -/
def morseIndex (f : M → ℝ) (p : M) : ℕ :=
  sSup {k : ℕ | ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ W = k ∧
    ∀ u ∈ W, u ≠ 0 → hessian n f p u u < 0}

/-- A Morse function: smooth, with every critical point nondegenerate. -/
def IsMorseFunction (f : M → ℝ) : Prop :=
  ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ p : M, IsCriticalPoint n f p → IsNondegenerateAt n f p

/-- A perfect Morse function: a Morse function whose number of critical points of index `k`
equals the `k`-th Betti number `rank H_k(M; ℤ)` for every `k`. -/
def IsPerfectMorseFunction (f : M → ℝ) : Prop :=
  IsMorseFunction n f ∧ ∀ k : ℕ,
    Cardinal.mk {p : M // IsCriticalPoint n f p ∧ morseIndex n f p = k} =
      Module.rank ℤ (integralHomology M k)

/-- Smale's theorem without the restriction `n > 5`: every closed, simply connected smooth
`n`-manifold with torsion free integral homology admits a perfect Morse function. -/
theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M],
      (∀ k : ℕ, IsAddTorsionFree (integralHomology M k)) →
        ∃ f : M → ℝ, IsPerfectMorseFunction n f := by
  sorry

end

end OMA.S_mo_249637
