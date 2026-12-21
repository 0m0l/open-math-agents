import Mathlib

/-!
# Bounding volume of cell in complement of zero set

Source: https://mathoverflow.net/questions/160018
Credit: @bufoproover

Given an integer polynomial f in n variables of bounded degree and bounded
coefficient size, is there a positive lower bound on the volume of the cells
in the complement of its real zero set, depending only on the dimension,
the degree bound, and the coefficient size bound? The source also asks
where such bounds can be found.

The dimension n, total degree bound d, and coefficient size bound H are
natural numbers, allowing zero. The variables X₁ through Xₙ are indexed by
Fin n, with index i corresponding to X_(i+1). The coefficient bound means
that the absolute value of every coefficient is at most H. Evaluation uses
the canonical inclusion of the integers into the reals.

A cell is a nonempty connected component of the complement, whether bounded
or unbounded. Volume is n-dimensional Lebesgue measure, with infinite volume
allowed. The same finite positive lower bound must work for every cell of
every polynomial satisfying the given bounds. The zero polynomial has no
such cells, so the requirement is vacuous for it.
-/

namespace OMA.S_mo_160018

theorem main :
    ∀ n d H : ℕ, ∃ b : ℝ, 0 < b ∧
      ∀ f : MvPolynomial (Fin n) ℤ, f.totalDegree ≤ d →
        (∀ m : Fin n →₀ ℕ, (MvPolynomial.coeff m f).natAbs ≤ H) →
        let s : Set (EuclideanSpace ℝ (Fin n)) :=
          {x | MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => x i) f ≠ 0}
        ∀ x ∈ s, ENNReal.ofReal b ≤ MeasureTheory.volume (connectedComponentIn s x) := by
  sorry

end OMA.S_mo_160018
