import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Set.Card

/-!
# The fixed points of `(x:y:z) ↦ (ζx : y : ζz)` on the Fermat curve of degree 100

Source: https://mathoverflow.net/questions/90563, question body. The asker takes the curve
`X : x¹⁰⁰ + y¹⁰⁰ = z¹⁰⁰` over `𝔽̄_p` and the automorphism `f(x:y:z) = (ζ₁₀₀ x : y : ζ₁₀₀ z)` with
`ζ₁₀₀¹⁰⁰ = 1`, and remarks that it is easy to determine the number of fixed points of `f` (with
the trace formula). The answers deal only with the action on `H¹`.
Credit: @yhay81

Conventions. `K` is an algebraically closed field in which `100 ≠ 0` (the question's `𝔽̄_p`
for `p ≠ 2, 5`, so that `X` is smooth), and `ζ ∈ K` satisfies `ζ¹⁰⁰ = 1` and `ζ ≠ 1` (for
`ζ = 1` the map is the identity). A point of `ℙ²` is a nonzero `v : Fin 3 → K` up to scaling;
`v` is a fixed point of `f` when `(ζ v₀, v₁, ζ v₂) = c v` for some nonzero `c ∈ K`.

Stated here: (1) a point of `X` is fixed by `f` if and only if `y = 0`; (2) every fixed point
has `z ≠ 0`, so it has exactly one representative with `z = 1`; (3) there are exactly `100`
such representatives, i.e. `f` has exactly `100` fixed points on `X`.

Not stated: the trace formula, the action of `f` on `H¹(X_et, ℚ_ℓ)` (the question's actual
ask), and the claims of the answers.
-/

namespace OMA.S_mo_90563

/-- `v` lies on the cone over `x¹⁰⁰ + y¹⁰⁰ = z¹⁰⁰`. -/
def OnCurve {K : Type*} [Field K] (v : Fin 3 → K) : Prop :=
  v 0 ^ 100 + v 1 ^ 100 = v 2 ^ 100

/-- The point `(v₀ : v₁ : v₂)` is fixed by `(x:y:z) ↦ (ζx : y : ζz)`. -/
def Fixed {K : Type*} [Field K] (ζ : K) (v : Fin 3 → K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ζ * v 0 = c * v 0 ∧ v 1 = c * v 1 ∧ ζ * v 2 = c * v 2

/-- The fixed points of `f` on `X` are the points with `y = 0`; they have `z ≠ 0`, and there
are exactly `100` of them. -/
theorem main : ∀ (K : Type*) [Field K] [IsAlgClosed K], (100 : K) ≠ 0 →
    ∀ ζ : K, ζ ^ 100 = 1 → ζ ≠ 1 →
      (∀ v : Fin 3 → K, v ≠ 0 → OnCurve v → (Fixed ζ v ↔ v 1 = 0)) ∧
      (∀ v : Fin 3 → K, v ≠ 0 → OnCurve v → Fixed ζ v → v 2 ≠ 0) ∧
      {v : Fin 3 → K | v 2 = 1 ∧ OnCurve v ∧ Fixed ζ v}.ncard = 100 := by
  sorry

end OMA.S_mo_90563
