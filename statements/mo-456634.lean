import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span

/-!
# Equivalent descriptions of equivariant K-theory

Source: https://mathoverflow.net/questions/456634

The question compares two explicit presentations claimed for `K_T(U(n)/U(n-1))`:
1. `Z[z_1^{+-1}, ..., z_n^{+-1}] / prod_{i=1}^n (1 - z_i)`, and
2. `Z[t_1^{+-1}, ..., t_n^{+-1}, z^{+-1}] / (1 - t_1 ... t_n, prod_{i=1}^n (1 - t_i z))`,
asking whether there is any mistake in the first description and how to find an
explicit isomorphism between the two descriptions.
-/

namespace OMA.S_mo_456634

open MvPolynomial

/-- The ideal defining the first Laurent-polynomial quotient presentation
`Z[z_1^{+-1}, ..., z_n^{+-1}] / prod_{i=1}^n (1 - z_i)`, where `(i, false)` represents
`z_i` and `(i, true)` represents `z_i^{-1}`. -/
noncomputable def firstIdeal (n : ℕ) : Ideal (MvPolynomial (Fin n × Bool) ℤ) :=
  Ideal.span (insert (∏ i : Fin n, (1 - X (i, false)))
    (Set.range fun i : Fin n => X (i, false) * X (i, true) - 1))

/-- First presentation: `Z[z_1^{+-1}, ..., z_n^{+-1}] / prod_{i=1}^n (1 - z_i)`. -/
abbrev FirstRing (n : ℕ) :=
  MvPolynomial (Fin n × Bool) ℤ ⧸ firstIdeal n

/-- The ideal defining the second Laurent-polynomial quotient presentation
`Z[t_1^{+-1}, ..., t_n^{+-1}, z^{+-1}] / (1 - t_1 ... t_n, prod_{i=1}^n (1 - t_i z))`,
where `(some i, false)` represents `t_i`, `(some i, true)` represents `t_i^{-1}`,
`(none, false)` represents `z`, and `(none, true)` represents `z^{-1}`. -/
noncomputable def secondIdeal (n : ℕ) : Ideal (MvPolynomial (Option (Fin n) × Bool) ℤ) :=
  Ideal.span (insert (1 - ∏ i : Fin n, X (some i, false))
    (insert (∏ i : Fin n, (1 - X (some i, false) * X (none, false)))
      (Set.range fun v : Option (Fin n) => X (v, false) * X (v, true) - 1)))

/-- Second presentation:
`Z[t_1^{+-1}, ..., t_n^{+-1}, z^{+-1}] / (1 - t_1 ... t_n, prod_{i=1}^n (1 - t_i z))`. -/
abbrev SecondRing (n : ℕ) :=
  MvPolynomial (Option (Fin n) × Bool) ℤ ⧸ secondIdeal n

/-- For every `n >= 2`, are the two presentations isomorphic as rings? -/
theorem main : ∀ n : ℕ, 2 ≤ n → Nonempty (FirstRing n ≃+* SecondRing n) := by
  sorry

end OMA.S_mo_456634
