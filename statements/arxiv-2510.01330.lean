import Mathlib

/-!
# Equal dimensions of JH and JE_0 for cyclic covers of prime degree

Source: Pawel Borowka, Juan Carlos Naranjo, Angela Ortega, Anatoli Shatsila,
Finiteness and injectivity of Prym maps for cyclic coverings,
proof of Proposition simpleness (Section 3),
https://arxiv.org/abs/2510.01330
Credit: @pankajarm

What is stated: in the proof of Proposition simpleness the paper compares the
dimension g of the Jacobian JH of a hyperelliptic curve H of genus g at least 2
with the dimension (p-1)(g-1)/2 of JE_0, where p is the odd prime degree of the
cyclic etale cover, and asserts: an elementary computation shows that the
dimensions coincide (assuming p is an odd prime) only if g = 2 and p = 5.
We state this together with the (immediate) converse: for g at least 2 and p
an odd prime, g = (p-1)(g-1)/2 holds exactly when g = 2 and p = 5.
Reading choices: natural numbers; the equation g = (p-1)(g-1)/2 is written
without division as 2 g = (p-1)(g-1) (for odd p the right side is even, so the
two forms agree). Odd prime is p prime and p different from 2.
-/

namespace OMA.S_arxiv_2510_01330

theorem main : ∀ g p : ℕ, 2 ≤ g → p.Prime → p ≠ 2 →
    (2 * g = (p - 1) * (g - 1) ↔ g = 2 ∧ p = 5) := by
  sorry

end OMA.S_arxiv_2510_01330
