import Mathlib

/-!
Source: https://mathoverflow.net/questions/364548/atiyah-singer-theorem-in-heat-kernels-and-dirac-operators

At each point of an oriented Riemannian manifold of even dimension `n = 2m`,
for a Clifford element `a` and an endomorphism `b` in the graded Clifford
commutant of the module `E`, the supertrace of their product is
`(-2i)^m σ_n(a) Str_{E/S}(b)`. Here `σ_n` denotes the scalar coefficient
of the oriented unit volume form in the top degree of the symbol. This
coefficient is precisely the Berezin integral of the symbol.

The equality is pointwise, so we use an oriented orthonormal coframe of the
real cotangent space and a complex basis of the finite-dimensional fiber.
The coefficients of `a` are indexed by subsets of the coframe: by the
Clifford basis theorem these are arbitrary coordinates, with each subset
representing the ordered product of its generators. The symbol sends these
products to the corresponding ordered exterior monomials. Clifford
multiplication squares to minus one on the coframe and distinct generators
anticommute. The parity involution `g` anticommutes with the generators.
The graded commutant condition uses `g * b * g`, which fixes the even
part of `b` and negates its odd part. The relative supertrace is
the supertrace after inserting chirality, divided by the spinor dimension
`2^m` (Berline, Getzler and Vergne, Definition 3.28). No choice of global
spinor bundle is needed for the fiber identity.
-/

namespace OMA.S_mo_364548

open scoped BigOperators

abbrev End (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- The product of the Clifford generators in increasing coframe order. -/
noncomputable def blade {n d : ℕ} (c : Fin n → End d) (s : Finset (Fin n)) : End d :=
  ((s.sort).map c).prod

/-- The endomorphism obtained by applying the Clifford action to a coefficient vector. -/
noncomputable def cliffordAction {n d : ℕ} (c : Fin n → End d)
    (a : Finset (Fin n) → ℂ) : End d :=
  ∑ s, a s • blade c s

/-- Berezin integration of the symbol in the oriented coframe. -/
def berezin {n : ℕ} (a : Finset (Fin n) → ℂ) : ℂ := a Finset.univ

noncomputable def supertrace {d : ℕ} (g x : End d) : ℂ := Matrix.trace (g * x)

noncomputable def chirality {m d : ℕ} (c : Fin (2 * m) → End d) : End d :=
  Complex.I ^ m • blade c Finset.univ

noncomputable def relativeSupertrace {m d : ℕ}
    (c : Fin (2 * m) → End d) (g b : End d) : ℂ :=
  (2 : ℂ)⁻¹ ^ m * supertrace g (chirality c * b)

theorem main :
    ∀ (m d : ℕ) (c : Fin (2 * m) → End d) (g b : End d),
      g * g = 1 →
      (∀ j, c j * c j = -1) →
      (∀ i j, i ≠ j → c i * c j = -(c j * c i)) →
      (∀ j, g * c j = -(c j * g)) →
      (∀ j, c j * b = (g * b * g) * c j) →
      ∀ a : Finset (Fin (2 * m)) → ℂ,
        supertrace g (cliffordAction c a * b) =
          (-2 * Complex.I) ^ m * berezin a * relativeSupertrace c g b := by
  sorry

end OMA.S_mo_364548
