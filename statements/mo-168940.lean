import Mathlib

/-!
# Is there an algorithm to decide whether or not two algebraic surfaces are birationally equivalent?

Source: https://mathoverflow.net/questions/168940
Credit: @chenyangsu

The asker (John R Ramsden) asks whether there exists an algorithm (not necessarily constructive in
the sense of producing a birational map) to decide whether two algebraic surfaces are birationally
equivalent, and specifies in an edit that equivalence is over `ℚ`, meaning both the surfaces and
the birational maps have only rational coefficients.

Conventions.
* Algebraic surfaces over `ℚ`. An algebraic surface over `ℚ` is a geometrically integral
  2-dimensional variety over `ℚ`. Since `char(ℚ) = 0`, every such surface is birational over `ℚ`
  to a geometrically irreducible affine hypersurface `f(x, y, z) = 0` in `𝔸³_ℚ` with
  `f ∈ ℚ[x, y, z]` (by picking a transcendence basis of the function field over `ℚ` and applying
  the primitive element theorem). Conversely, from any finite polynomial presentation of a
  geometrically irreducible affine or projective surface over `ℚ`, a birational hypersurface model
  in `𝔸³_ℚ` can be computed effectively using Gröbner bases, and every geometrically irreducible
  `f ∈ ℚ[x, y, z]` defines a 2-dimensional geometrically integral hypersurface `V(f) ⊆ 𝔸³_ℚ`. Thus
  decidability for general surface presentations over `ℚ` is equivalent to decidability for
  geometrically irreducible hypersurfaces in `𝔸³_ℚ`.
* Geometric irreducibility. A polynomial `f ∈ ℚ[x, y, z]` is geometrically irreducible if its
  image in `ℚ̄[x, y, z]` (where `ℚ̄ = AlgebraicClosure ℚ`) is irreducible. This implies `f` is
  nonconstant and irreducible over `ℚ`, so `(f)` is a prime ideal of `ℚ[x, y, z]` and
  `ℚ[x, y, z] / (f)` is an integral domain whose fraction field has transcendence degree `2` over
  `ℚ` with `ℚ` algebraically closed in it.
* Input encoding. Each polynomial `f ∈ ℚ[x, y, z]` is encoded as a finite list of tuples
  `(i, j, k, num, den) : ℕ × ℕ × ℕ × ℤ × ℕ`, representing the sum of the terms
  `(num / (den + 1)) * x^i * y^j * z^k`. Every polynomial in `ℚ[x, y, z]` admits such a code, and
  zero denominators cannot occur.
* Birational equivalence over `ℚ`. Two geometrically integral affine hypersurfaces
  `V(f₁), V(f₂) ⊆ 𝔸³_ℚ` are birationally equivalent over `ℚ` if and only if their function fields
  `Frac(ℚ[x, y, z] / (f₁))` and `Frac(ℚ[x, y, z] / (f₂))` are isomorphic as `ℚ`-algebras.
* Algorithm. A decision procedure is a `Computable` function from pairs of surface codes to `Bool`
  in the sense of Mathlib (over the standard `Primcodable` encodings of `ℕ`, `ℤ`, lists and pairs).
  Because geometric irreducibility of polynomials in `ℚ[x, y, z]` is itself decidable (e.g. via
  quantifier elimination for algebraically closed fields of characteristic `0`), the existence of a
  partial algorithm halting on geometrically irreducible inputs is equivalent to the existence of a
  total `Computable` function whose output on non-geometrically-irreducible inputs is unconstrained.
-/

namespace OMA.S_mo_168940

/-- The polynomial in `ℚ[x, y, z]` encoded by `c`: each tuple `(i, j, k, num, den)` contributes
the term `(num / (den + 1)) * x^i * y^j * z^k`. -/
noncomputable def decodeSurface (c : List (ℕ × ℕ × ℕ × ℤ × ℕ)) : MvPolynomial (Fin 3) ℚ :=
  (c.map fun (i, j, k, num, den) =>
    MvPolynomial.C ((num : ℚ) / ((den : ℚ) + 1)) *
      MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * MvPolynomial.X 2 ^ k).sum

/-- A polynomial `f ∈ ℚ[x, y, z]` is geometrically irreducible if it remains irreducible over an
algebraic closure `ℚ̄` of `ℚ`. -/
def IsGeometricallyIrreducible (f : MvPolynomial (Fin 3) ℚ) : Prop :=
  Irreducible (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) f)

/-- The function field `Frac(ℚ[x, y, z] / (f))` of the affine hypersurface `f = 0` over `ℚ`. -/
abbrev FunField (f : MvPolynomial (Fin 3) ℚ) : Type :=
  FractionRing (MvPolynomial (Fin 3) ℚ ⧸ Ideal.span {f})

/-- There exists an algorithm that decides whether two geometrically irreducible algebraic surfaces
over `ℚ`, given by affine hypersurface models `f₁(x, y, z) = 0` and `f₂(x, y, z) = 0`, are
birationally equivalent over `ℚ`. -/
theorem main :
    ∃ dec : List (ℕ × ℕ × ℕ × ℤ × ℕ) × List (ℕ × ℕ × ℕ × ℤ × ℕ) → Bool,
      Computable dec ∧
      ∀ c₁ c₂ : List (ℕ × ℕ × ℕ × ℤ × ℕ),
        IsGeometricallyIrreducible (decodeSurface c₁) →
        IsGeometricallyIrreducible (decodeSurface c₂) →
        (dec (c₁, c₂) = true ↔
          Nonempty (FunField (decodeSurface c₁) ≃ₐ[ℚ] FunField (decodeSurface c₂))) := by
  sorry

end OMA.S_mo_168940
