import Mathlib

/-!
# An element of order prime to `ℓ` in a finite abelian group is divisible by every `ℓ^n`

Source: https://mathoverflow.net/questions/402168 (no answers), comment by Felipe Voloch (score 2),
the hint the asker then uses in the update of the question: "If the order of `sp_ν(P)` is not
divisible by `ℓ`, then `sp_ν(P)` is divisible by `ℓ` in `A_ν(k_ν)`" (the asker's outline uses
divisibility by `ℓ^n`). Here `A_ν(k_ν)` is the finite abelian group of points of the reduction of
an abelian variety over a finite residue field.

Stated here, for an arbitrary finite abelian group `G` (written additively) in place of
`A_ν(k_ν)`: if `x ∈ G`, `ℓ` is a prime and `ℓ ∤ addOrderOf x`, then for every `n` there is `y ∈ G`
with `ℓ^n • y = x`; the comment's statement is the case `n = 1`.

Credit: @yhay81

Not stated: the arithmetic of abelian varieties in the question (the reduction map `sp_ν`, the
splitting of primes, and the question's claim that the order of `sp_ν(P)` is divisible by `ℓ` for
the primes considered there).
-/

namespace OMA.S_mo_402168

theorem main : ∀ (G : Type) [AddCommGroup G] [Finite G] (x : G) (ℓ n : ℕ), ℓ.Prime →
    ¬ ℓ ∣ addOrderOf x → ∃ y : G, ℓ ^ n • y = x := by
  sorry

end OMA.S_mo_402168
