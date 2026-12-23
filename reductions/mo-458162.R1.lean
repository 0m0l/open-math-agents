import OMAStatements.S_mo_458162

-- Credit: @bigdegenenergy

namespace OMA.R_mo_458162_R1

open OMA.S_mo_458162 (invariants)
open MvPolynomial (C X)

/-- In a polynomial coordinate system given by `e`, every element acts by
coordinate scalings of the stated orders, and each individual primitive
coordinate scaling occurs. No smoothness assumption is needed. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : Subgroup (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)),
    (∃ (e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)
       (d : Fin n → ℕ) (ζ : Fin n → ℂ),
      (∀ i, 0 < d i ∧ IsPrimitiveRoot (ζ i) (d i)) ∧
      (∀ g ∈ G, ∃ a : Fin n → ℕ, ∀ i,
        g (e (X i)) = C (ζ i ^ a i) * e (X i)) ∧
      (∀ i, ∃ g ∈ G, ∀ j,
        g (e (X j)) = C (if j = i then ζ i else 1) * e (X j))) →
    Nonempty (invariants n G ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)

/-- The smooth-quotient implication for finite groups admitting no such
polynomial coordinate system of independent cyclic scalings. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : Subgroup (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)),
    Finite G → Algebra.Smooth ℂ (invariants n G) →
    (¬ ∃ (e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)
         (d : Fin n → ℕ) (ζ : Fin n → ℂ),
      (∀ i, 0 < d i ∧ IsPrimitiveRoot (ζ i) (d i)) ∧
      (∀ g ∈ G, ∃ a : Fin n → ℕ, ∀ i,
        g (e (X i)) = C (ζ i ^ a i) * e (X i)) ∧
      (∀ i, ∃ g ∈ G, ∀ j,
        g (e (X j)) = C (if j = i then ζ i else 1) * e (X j))) →
    Nonempty (invariants n G ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)

/-- Split on the existence of the coordinate system. In the first branch,
coefficient comparison for each primitive scaling forces the exponents of
an invariant monomial to be divisible by the respective `d i`. The power
substitution in these coordinates gives the special-case isomorphism. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_458162.main := by
  classical
  intro h1 h2 n G hfinite hsmooth
  by_cases hc : ∃ (e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)
      (d : Fin n → ℕ) (ζ : Fin n → ℂ),
    (∀ i, 0 < d i ∧ IsPrimitiveRoot (ζ i) (d i)) ∧
    (∀ g ∈ G, ∃ a : Fin n → ℕ, ∀ i,
      g (e (X i)) = C (ζ i ^ a i) * e (X i)) ∧
    (∀ i, ∃ g ∈ G, ∀ j,
      g (e (X j)) = C (if j = i then ζ i else 1) * e (X j))
  · exact h1 n G hc
  · exact h2 n G hfinite hsmooth hc

end OMA.R_mo_458162_R1
