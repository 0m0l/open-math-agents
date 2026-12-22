import Mathlib

/-!
# The SU(2)_k fusion ring for odd k splits as Z/2 times its adjoint subring
Source: https://mathoverflow.net/questions/195190
The asker takes the fusion ring of SU(2)_3 (simple objects of doubled spin 0,1,2,3) and asks whether it
is the product of the Z/2 fusion ring (the "other" category O) and the Fibonacci ring F = SU(2)_3/Z_2
(the integer-spin part).  We prove this for every odd level k.

The SU(2)_k fusion coefficients (truncated Clebsch-Gordan rule) on doubled spins a, b, c in {0..k} are
N_{ab}^c = 1 iff |a-b| <= c <= min(a+b, 2k-a-b) and a+b+c is even, and 0 otherwise.
The adjoint subring has the even doubled spins (integer spin); Z/2 has the group-ring fusion rule
delta_{x+y=z}.  Claim: for odd k there is a bijection e from {0..k} to Z/2 times {even doubled spins}
carrying the SU(2)_k structure constants to the product of the structure constants.
-/

namespace OMA.S_mo_195190

/-- Structure constants of the SU(2)_k fusion ring in terms of doubled spins. -/
def N (k : ℕ) (a b c : Fin (k + 1)) : ℕ :=
  if ((a : ℕ) + b + c) % 2 = 0 ∧ (a : ℕ) ≤ b + c ∧ (b : ℕ) ≤ a + c ∧ (c : ℕ) ≤ a + b ∧
      (a : ℕ) + b + c ≤ 2 * k then 1 else 0

theorem main : ∀ k : ℕ, Odd k →
    ∃ e : Fin (k + 1) ≃ ZMod 2 × {a : Fin (k + 1) // Even (a : ℕ)},
      ∀ a b c : Fin (k + 1),
        N k a b c = (if (e a).1 + (e b).1 = (e c).1 then 1 else 0) *
          N k (e a).2.1 (e b).2.1 (e c).2.1 := by
  sorry

end OMA.S_mo_195190
