import Mathlib

/-!
# Splitting of prime ideals in non-Dedekind domains?

Source: https://mathoverflow.net/questions/38076

The question asks whether Keith Conrad's Galois group specialization theorem extends from
`ℚ[t, x]` to multivariate polynomials over function fields, e.g., whether specializing `s ↦ s₀`
in a polynomial `f(s, t, x)` gives a polynomial whose Galois group over `ℚ(t)` embeds as a
subgroup of the Galois group of `f` over `ℚ(s, t)`.

The answer is yes over any field `K` (in particular any rational function field `ℚ(t)` or
`ℚ(t₁, ..., tₘ)`): viewing `f` as a polynomial in `K[s][x]`, `K[s]` is a PID (hence integrally
closed), and for any `s₀ : K` at which `f₀ := f(s₀, x)` preserves degree and is separable,
`f₀.Gal` embeds as a subgroup of `(f.map (algebraMap K[X] (RatFunc K))).Gal`.
-/

namespace OMA.S_mo_38076

open scoped Polynomial

/-- Specialization of Galois groups over an arbitrary base field `K` (including any function
field such as `ℚ(t)` or `ℚ(t₁, ..., tₘ)`): if `f ∈ K[s][x]` specializes at `s = s₀` to a
separable polynomial `f₀ ∈ K[x]` of the same degree, then `f₀.Gal` embeds into the Galois group
of `f` over `K(s)`. -/
theorem main :
    ∀ (K : Type) [Field K] (f : K[X][X]) (s₀ : K),
      let f₀ : K[X] := f.map (Polynomial.evalRingHom s₀)
      let fK : (RatFunc K)[X] := f.map (algebraMap K[X] (RatFunc K))
      f₀.natDegree = f.natDegree →
      f₀.Separable →
      ∃ φ : f₀.Gal →* fK.Gal, Function.Injective φ := by
  sorry

end OMA.S_mo_38076
