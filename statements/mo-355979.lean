import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Isomorphisms of Weighted Complete Intersections

MathOverflow 355979 asks under which hypotheses an isomorphism `X ≃ Y` between two
weighted complete intersections `X ⊂ ℙ(a₀, …, aₙ)` and `Y ⊂ ℙ(b₀, …, bₘ)` forces
an isomorphism of the ambient weighted projective spaces `ℙ(a₀, …, aₙ) ≃ ℙ(b₀, …, bₘ)`
and is induced by an automorphism of the ambient weighted projective space.

We formalize the sharp graded-algebraic lifting theorem: if the defining homogeneous
ideals `I ⊂ K[x₀, …, xₙ]` and `J ⊂ K[y₀, …, yₘ]` are non-degenerate (contain no nonzero
weighted-homogeneous elements in degrees up to the maximum generator weight), then any
graded `K`-algebra isomorphism `K[x]/I ≃ₐ[K] K[y]/J`:
1. forces the weight multisets of `a` and `b` to coincide (hence `ℙ(a) ≃ ℙ(b)`), and
2. lifts uniquely to a graded `K`-algebra isomorphism `Φ : K[x] ≃ₐ[K] K[y]` carrying `I`
   onto `J` (i.e., an ambient weighted projective automorphism inducing the isomorphism).
-/

namespace OMA.S_mo_355979

/-- A `K`-algebra equivalence between weighted quotient rings is graded if both it and its
inverse preserve weighted-homogeneous images of every degree `d : ℕ`. -/
def IsGradedQuotientEquiv {K : Type*} [Field K] {n m : ℕ}
    (a : Fin n → ℕ) (b : Fin m → ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) (J : Ideal (MvPolynomial (Fin m) K))
    (φ : (MvPolynomial (Fin n) K ⧸ I) ≃ₐ[K] (MvPolynomial (Fin m) K ⧸ J)) : Prop :=
  (∀ d : ℕ, ∀ f : MvPolynomial (Fin n) K,
    MvPolynomial.IsWeightedHomogeneous a f d →
    ∃ g : MvPolynomial (Fin m) K,
      MvPolynomial.IsWeightedHomogeneous b g d ∧
      φ (Ideal.Quotient.mkₐ K I f) = Ideal.Quotient.mkₐ K J g) ∧
  (∀ d : ℕ, ∀ g : MvPolynomial (Fin m) K,
    MvPolynomial.IsWeightedHomogeneous b g d →
    ∃ f : MvPolynomial (Fin n) K,
      MvPolynomial.IsWeightedHomogeneous a f d ∧
      φ.symm (Ideal.Quotient.mkₐ K J g) = Ideal.Quotient.mkₐ K I f)

/--
Let `K` be a field and let `a : Fin n → ℕ`, `b : Fin m → ℕ` be positive weight tuples.
Suppose `I ⊂ K[x₀, …, xₙ₋₁]` and `J ⊂ K[y₀, …, yₘ₋₁]` are non-degenerate ideals in the
sense that neither contains a nonzero weighted-homogeneous element of degree at most the
maximum generator weight. Then any graded `K`-algebra isomorphism
`φ : K[x]/I ≃ₐ[K] K[y]/J` forces the weight multisets of `a` and `b` to agree and lifts
uniquely to a graded ambient isomorphism `Φ : K[x] ≃ₐ[K] K[y]` mapping `I` onto `J`.
-/
theorem main :
    ∀ (K : Type*) [Field K] (n m : ℕ)
      (a : Fin n → ℕ) (b : Fin m → ℕ)
      (I : Ideal (MvPolynomial (Fin n) K)) (J : Ideal (MvPolynomial (Fin m) K))
      (φ : (MvPolynomial (Fin n) K ⧸ I) ≃ₐ[K] (MvPolynomial (Fin m) K ⧸ J)),
      (∀ i : Fin n, 0 < a i) →
      (∀ j : Fin m, 0 < b j) →
      (∀ f ∈ I, ∀ d : ℕ, MvPolynomial.IsWeightedHomogeneous a f d →
        (∃ i : Fin n, d ≤ a i) → f = 0) →
      (∀ g ∈ J, ∀ d : ℕ, MvPolynomial.IsWeightedHomogeneous b g d →
        (∃ j : Fin m, d ≤ b j) → g = 0) →
      IsGradedQuotientEquiv a b I J φ →
      (∀ d : ℕ,
        (Finset.univ.filter fun i : Fin n => a i = d).card =
        (Finset.univ.filter fun j : Fin m => b j = d).card) ∧
      ∃! Φ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin m) K,
        (∀ d : ℕ, ∀ f : MvPolynomial (Fin n) K,
          MvPolynomial.IsWeightedHomogeneous a f d →
          MvPolynomial.IsWeightedHomogeneous b (Φ f) d) ∧
        (∀ f : MvPolynomial (Fin n) K,
          Ideal.Quotient.mkₐ K J (Φ f) = φ (Ideal.Quotient.mkₐ K I f)) ∧
        (∀ f : MvPolynomial (Fin n) K, f ∈ I ↔ Φ f ∈ J) := by
  sorry

end OMA.S_mo_355979
