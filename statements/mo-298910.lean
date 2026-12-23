import Mathlib

namespace OMA.S_mo_298910

/-!
MathOverflow 298910: Efficient algorithm to compute resultants of sparse polynomials?
https://mathoverflow.net/questions/298910

For polynomials `f, g : Polynomial (ZMod 2)` over `𝔽₂`:
1. `f` has `0` as a root iff its constant term `f.coeff 0 = 0`.
2. `f` has `1` as a root iff the number of nonzero coefficients `f.support.card` is even
   (an `O(sparsity)` criterion independent of the degree).
3. `f` and `g` share a root in `AlgebraicClosure (ZMod 2)` iff `f` and `g` are not coprime
   (`¬ IsCoprime f g`).
-/

theorem main :
    (∀ f : Polynomial (ZMod 2), f.eval 0 = 0 ↔ f.coeff 0 = 0) ∧
    (∀ f : Polynomial (ZMod 2), f.eval 1 = 0 ↔ Even f.support.card) ∧
    (∀ f g : Polynomial (ZMod 2),
      (∃ α : AlgebraicClosure (ZMod 2), Polynomial.aeval α f = 0 ∧ Polynomial.aeval α g = 0) ↔
        ¬ IsCoprime f g) := by
  sorry

end OMA.S_mo_298910
