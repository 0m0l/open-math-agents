import Mathlib

/-!
# Rank 3 Lagrangian vector bundles on an elliptic curve

Source: https://mathoverflow.net/questions/355753
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## Encoding

Let `k` be algebraically closed of characteristic zero and `(E, P)` an elliptic curve over `k`.
Every such curve has a Weierstrass model `W` with `P` the point at infinity, which is `0` in
Mathlib's group `W.toAffine.Point` of `k`-points.  Let `K` be the function field of `E`.

A vector bundle on the smooth projective curve `E` is the same as its generic fibre (a
`K`-vector space) together with its stalks, which are lattices over the local rings `O_Q ⊆ K`
at all points `Q ∈ E(k)`.  We use:

* `localRing W Q` is the local ring `O_{E,Q} ⊆ K`.  For an affine point `(x₀, y₀)` it is the
  localisation of `k[W]` at the maximal ideal `(X - x₀, Y - y₀)`.  At the point at infinity it is
  `{a / b : deg_X N(a) ≤ deg_X N(b)}`, since `ord_∞ r = - deg_X N(r)` for `0 ≠ r ∈ k[W]`, where
  `N` is the norm of `k[W]` over `k[X]`.
* `twist W n A Q` is the stalk at `Q` of `O_E(n A)`: the elements `g` with `g h ^ n ∈ O_A` for all
  `h` in the maximal ideal of `O_A` if `Q = A`, and `O_Q` if `Q ≠ A`.
* A Lagrangian subbundle `L ⊆ O_E ^ 6` is determined by its generic fibre, a `3`-dimensional
  subspace of `K ^ 6` on which the standard symplectic form `Matrix.J (Fin 3) K` vanishes.  We give
  it by a basis, the rows of a `3 × 6` matrix `M` with `M J Mᵀ = 0`; `L` is its saturation in
  `O_E ^ 6` and `V = O_E ^ 6 / L`.
* `det V ≅ O_E(6P)` says that the morphism `E → LG(3,6)` defined by `L` pulls the Plücker `O(1)`
  back to `O_E(6P)`.  As `M` runs over all bases, this means: for some basis `M`, the Plücker
  coordinates (the `3 × 3` minors of `M`) are global sections of `O_E(6P)` without common zero,
  i.e. at every point `Q` all minors lie in the stalk of `O_E(6P)` and one of them generates it.
* `V ≅ O_E(2A) ⊕ O_E(2B) ⊕ O_E(2C)` means: some `K`-linear surjection `ψ : K ^ 6 → K ^ 3` with
  kernel the row space of `M` maps the stalk `O_Q ^ 6` onto the stalk of
  `O_E(2A) ⊕ O_E(2B) ⊕ O_E(2C)` at every point `Q`.
* `A + B + C = 0` is taken in the group `E(k)` with identity `P` (Mathlib's group law on
  `W.toAffine.Point` needs `DecidableEq k`, which is harmless).
-/

namespace OMA.S_mo_355753

open Polynomial

/-- The local ring `O_{E,Q}` of the elliptic curve `W` at the point `Q`, as a subset of the
function field. -/
noncomputable def localRing {k : Type} [Field k] (W : WeierstrassCurve k) :
    W.toAffine.Point → Set W.toAffine.FunctionField
  | .zero => {f | ∃ a b : W.toAffine.CoordinateRing, b ≠ 0 ∧
      f * algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField b =
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a ∧
      (Algebra.norm k[X] a).natDegree ≤ (Algebra.norm k[X] b).natDegree}
  | .some x y _ => {f | ∃ a b : W.toAffine.CoordinateRing,
      b ∉ WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) ∧
      f * algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField b =
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a}

/-- The nonzero elements of the maximal ideal of `O_{E,Q}`. -/
def maxIdeal {k : Type} [Field k] (W : WeierstrassCurve k) (Q : W.toAffine.Point) :
    Set W.toAffine.FunctionField :=
  {h | h ∈ localRing W Q ∧ h⁻¹ ∉ localRing W Q}

open scoped Classical in
/-- The stalk at `Q` of the line bundle `O_E(n A)`, as a subset of the function field. -/
noncomputable def twist {k : Type} [Field k] (W : WeierstrassCurve k) (n : ℕ)
    (A Q : W.toAffine.Point) : Set W.toAffine.FunctionField :=
  if Q = A then {g | ∀ h ∈ maxIdeal W Q, g * h ^ n ∈ localRing W Q} else localRing W Q

/-- The Plücker coordinate of the row space of `M` given by the columns `σ`. -/
noncomputable def plucker {K : Type} [Field K] (M : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) K)
    (σ : Fin 3 → Fin 3 ⊕ Fin 3) : K :=
  (M.submatrix id σ).det

/-- The Plücker coordinates of `M` are global sections of `O_E(6P)` without common zero
(`P = 0` is the point at infinity), so that the pullback of the Plücker `O(1)` is `O_E(6P)`. -/
def PluckerSectionsOfSixP {k : Type} [Field k] (W : WeierstrassCurve k)
    (M : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) W.toAffine.FunctionField) : Prop :=
  ∀ Q : W.toAffine.Point, (∀ σ, plucker M σ ∈ twist W 6 0 Q) ∧
    ∃ σ, ∀ g ∈ twist W 6 0 Q, ∃ u ∈ localRing W Q, g = u * plucker M σ

/-- The stalk of `O_E ^ 6` at `Q`. -/
def stalkSix {k : Type} [Field k] (W : WeierstrassCurve k) (Q : W.toAffine.Point) :
    Set (Fin 3 ⊕ Fin 3 → W.toAffine.FunctionField) :=
  {v | ∀ i, v i ∈ localRing W Q}

/-- The stalk at `Q` of `O_E(2A) ⊕ O_E(2B) ⊕ O_E(2C)`. -/
noncomputable def stalkSum {k : Type} [Field k] (W : WeierstrassCurve k)
    (A B C Q : W.toAffine.Point) : Set (Fin 3 → W.toAffine.FunctionField) :=
  {u | ∀ j, u j ∈ twist W 2 (![A, B, C] j) Q}

/-- Every rank `3` bundle `V = O_E ^ 6 / L` with `L` Lagrangian and `det V ≅ O_E(6P)` is
isomorphic to `O_E(2A) ⊕ O_E(2B) ⊕ O_E(2C)` for some `A + B + C = 0`. -/
theorem main : ∀ (k : Type) [Field k] [DecidableEq k] [IsAlgClosed k] [CharZero k]
    (W : WeierstrassCurve k) [W.IsElliptic]
    (M : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) W.toAffine.FunctionField),
    LinearIndependent W.toAffine.FunctionField M →
    M * Matrix.J (Fin 3) W.toAffine.FunctionField * M.transpose = 0 →
    PluckerSectionsOfSixP W M →
    ∃ A B C : W.toAffine.Point, A + B + C = 0 ∧
      ∃ ψ : (Fin 3 ⊕ Fin 3 → W.toAffine.FunctionField) →ₗ[W.toAffine.FunctionField]
          (Fin 3 → W.toAffine.FunctionField),
        Function.Surjective ψ ∧
        LinearMap.ker ψ = Submodule.span W.toAffine.FunctionField (Set.range M) ∧
        ∀ Q : W.toAffine.Point, ψ '' stalkSix W Q = stalkSum W A B C Q := by
  sorry

end OMA.S_mo_355753
