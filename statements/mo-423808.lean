import Mathlib
/-! # global sections of the hyperplane line bundle on projective varieties
Source: MathOverflow question 423808
A projective subvariety is taken to be nonempty, reduced, and irreducible, and is represented by its homogeneous prime ideal.
For each such subvariety of complex projective n-space, restriction on global sections of O(k) is surjective for all sufficiently large integers k at least one.
A section on the subvariety is represented by a function on its punctured affine cone that, on each coordinate chart, is a homogeneous polynomial of degree k + m divided by the m-th power of the chart coordinate.
Surjectivity means that every such function agrees on the punctured cone with a homogeneous polynomial of degree k. -/
namespace OMA.S_mo_423808

theorem main :
    ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) Complex)),
      (∀ (p : MvPolynomial (Fin (n + 1)) Complex), p ∈ I →
        ∀ d : ℕ, MvPolynomial.homogeneousComponent d p ∈ I) →
      Ideal.IsPrime I →
      let C : Set (Fin (n + 1) → Complex) :=
        MvPolynomial.zeroLocus Complex I \ {0}
      C.Nonempty →
      ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → N ≤ k →
        ∀ s : ↥C → Complex,
          (∀ i : Fin (n + 1),
            ∃ (m : ℕ) (p : MvPolynomial (Fin (n + 1)) Complex),
              MvPolynomial.IsHomogeneous p (k + m) ∧
                ∀ v : ↥C, v.val i ≠ 0 →
                  s v * (v.val i) ^ m = MvPolynomial.eval v.val p) →
          ∃ p : MvPolynomial (Fin (n + 1)) Complex,
            MvPolynomial.IsHomogeneous p k ∧
              ∀ v : ↥C, MvPolynomial.eval v.val p = s v := by
  sorry

end OMA.S_mo_423808