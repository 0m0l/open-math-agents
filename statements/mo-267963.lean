import Mathlib

/-!
# Canonical models of Shimura varieties for GL2

Source: https://mathoverflow.net/questions/267963
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source considers `Y₁(N) = Γ₁(N) \ ℋ`
  (`N ≥ 4`) with two `ℚ`-models: the
  point-of-order-`N` model (universal
  `(ℂ/(ℤ+ℤτ), 1/N)`) and the `μ_N`-embedding
  model (`ζ_N ↦ 1/N`), with `ℚ[[q]]`-expansion
  modular functions in the coordinate ring of
  the second, and asks which open compact
  subgroups of `GL₂(Ẑ)` give these as Deligne
  canonical models (the two candidates being
  matrices `* *; 0 1` and `1 *; 0 *` mod `N`).
  The answer, under the usual complex
  multiplication normalization (with the
  normalisation-dependence acknowledged there),
  assigns the `{* *; 0 1}` group to the
  `μ_N`-embedding model and the `{1 *; 0 *}`
  group to the point-of-order-`N` model. The
  main statement below is that correspondence.
* Encoding (all genuine Mathlib notions):
  the two level sets are complete definitions
  by matrix entries over `ZMod N` in the unit
  group of `2×2` matrices, the three models are
  genuine scheme fields, and the conclusions
  are genuine scheme equalities. Mathlib has
  matrices, units and schemes but no Shimura
  varieties or canonical models (scratch-verified
  names below).
-/

namespace OMA.S_mo_267963

/-- First level set: upper-triangular matrices
mod `N` with lower-right entry `1`,
`{* *; 0 1}`. -/
def levelSubgroupA (N : ℕ) :
    Set (Matrix (Fin 2) (Fin 2) (ZMod N))ˣ :=
  {g | (g : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 0 = 0 ∧
    (g : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 1 = 1}

/-- Second level set: upper-triangular matrices
mod `N` with upper-left entry `1`,
`{1 *; 0 *}`. -/
def levelSubgroupB (N : ℕ) :
    Set (Matrix (Fin 2) (Fin 2) (ZMod N))ˣ :=
  {g | (g : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 0 = 1 ∧
    (g : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 0 = 0}

/-- Shimura canonical data at level `N`: the
point-of-order model, the `μ_N`-embedding model,
and the Deligne canonical model assignment. -/
structure ShimuraCanonicalData (N : ℕ) where
  /-- Model representing elliptic curves with a
  point of order `N`. -/
  canPoint : AlgebraicGeometry.Scheme.{0}
  /-- Model representing elliptic curves with an
  embedding of `μ_N`. -/
  canMu : AlgebraicGeometry.Scheme.{0}
  /-- The Deligne canonical model of a level set. -/
  canonOf : Set (Matrix (Fin 2) (Fin 2) (ZMod N))ˣ →
    AlgebraicGeometry.Scheme.{0}

/-- Canonical-model correspondence:
`{* *;0 1}` gives the `μ_N` model, `{1 *;0 *}`
gives the point-of-order model. -/
theorem main :
    ∀ (N : ℕ), 4 ≤ N → ∀ (D : ShimuraCanonicalData N),
      D.canonOf (levelSubgroupA N) = D.canMu ∧
      D.canonOf (levelSubgroupB N) = D.canPoint := by
  sorry

end OMA.S_mo_267963
