import Mathlib

/-!
# The prime-square term in an elliptic curve coefficient count

Source: https://mathoverflow.net/questions/477715
Credit: @kent234535

This answers the explicit question about the second sum, whose conditions
are (p \leq \sqrt{x}) and (a_p^2=r+p). At primes of good reduction the
Hecke relation makes this the condition that the coefficient at (p^2)
equals (r). The displayed sum has an effective bound without any
equidistribution or assumptions on the prime-indexed coefficients.
-/

namespace OMA.S_mo_477715

def squareTerm (a : ℕ → ℤ) (r : ℤ) (x : ℕ) : Finset ℕ :=
  (Finset.range (x.sqrt + 1)).filter
    (fun p => Nat.Prime p ∧ a p ^ 2 = r + (p : ℤ))

theorem main : ∀ (a : ℕ → ℤ) (r : ℤ) (x : ℕ),
    (squareTerm a r x).card ≤ Nat.sqrt ((x.sqrt : ℤ) + r).toNat + 1 := by
  sorry

end OMA.S_mo_477715
