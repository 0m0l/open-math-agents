import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Int.Basic

/-!
Source: https://mathoverflow.net/questions/203396
Credit: @Kay0k1

Rank one algorithm, with the free group written additively as the integers.
For primes p and q the cyclic quotients belonging to the extension class
are exactly those of orders p^a q^b: the two factors of such an extension
have prime power order, and conversely the cyclic group has the required
normal subgroup. Thus meeting every basic congruence class around x is
precisely the closure test below.

For a nonzero input generator, strip off p and q factors, writing the
generator as d*r with d = p^i q^j and r coprime to both. The singleton
basis of the closure is d, with unique integer coordinates. This works
even for coincident primes. No algorithm for higher ranks is claimed.
-/

namespace OMA.S_mo_203396

def InClosure (p q g x : ℤ) : Prop :=
  ∀ a b : ℕ, ∃ k : ℤ, p^a * q^b ∣ x - g*k

theorem main :
    ∀ (p q r : ℤ) (i j : ℕ), p ≠ 0 → q ≠ 0 →
      IsCoprime r p → IsCoprime r q →
      ∀ x : ℤ, InClosure p q (p^i * q^j * r) x ↔
        ∃! k : ℤ, x = p^i * q^j * k := by
  sorry

end OMA.S_mo_203396
