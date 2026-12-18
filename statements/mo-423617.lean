import Mathlib

/-!
# A subalgebra with zero divisors after `⊗ ℚ_p` forces zero divisors in `D ⊗ ℚ_p`

Source: https://mathoverflow.net/questions/423617 (no answers), comment by Will Sawin (score 1)
proving his earlier comment that a central simple algebra totally ramified at `p` has no subfield
in which `p` splits: "the algebra is totally ramified at `p` if and only if the tensor product
with `ℚ_p` is a skew field. If the algebra contains a field `K` where `p` splits, then its tensor
product with `ℚ_p` contains `K ⊗ ℚ_p`, which is a product of two fields and thus contains zero
divisors. But it's not possible for a skew field to contain zero divisors."

Conventions. `D` is any `ℚ`-algebra (a ring with `Algebra ℚ D`; a central simple algebra in the
comment) and `S : Subalgebra ℚ D` any subalgebra (the subfield `K`). `ℚ_[p] ⊗[ℚ] S` and
`ℚ_[p] ⊗[ℚ] D` are Mathlib's tensor-product algebras. That `p` splits in `K` is used in the
comment only through its consequence that `K ⊗ ℚ_p` has zero divisors, which is the hypothesis
here.

Stated here, the step "`D ⊗ ℚ_p` contains `K ⊗ ℚ_p`": if `ℚ_[p] ⊗[ℚ] S` has nonzero `a, b` with
`a * b = 0`, then so does `ℚ_[p] ⊗[ℚ] D`; hence `ℚ_[p] ⊗[ℚ] D` is not a division ring (and `D` is
not totally ramified at `p`).

Credit: @yhay81

Not stated: that `K ⊗ ℚ_p` is a product of two fields when `p` splits in `K`, and the
question's own claim about total ramification of `𝔭` in `L`.
-/

namespace OMA.S_mo_423617

open TensorProduct

theorem main : ∀ (p : ℕ) [Fact p.Prime] (D : Type) [Ring D] [Algebra ℚ D] (S : Subalgebra ℚ D),
    (∃ a b : ℚ_[p] ⊗[ℚ] S, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0) →
    (∃ a b : ℚ_[p] ⊗[ℚ] D, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0) := by
  sorry

end OMA.S_mo_423617
