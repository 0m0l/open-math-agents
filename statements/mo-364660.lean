import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Sparse words in cyclic codes of prime length

Source: https://mathoverflow.net/questions/364660

In the author's clarification, the word may be any multiple of an irreducible
factor of the prime-index cyclotomic polynomial. The degree bound selects its
length-`p` representative. Its support counts the nonzero coordinates and its
value at one is their sum. Primality and `q ≠ p` ensure that `q` is a unit
modulo `p`, so `orderOf` gives the multiplicative order asked for.
-/

namespace OMA.S_mo_364660

theorem main :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime →
      ∃ q : ℕ, q.Prime ∧ q ≠ p ∧
        ∃ f c : Polynomial (ZMod q),
          Irreducible f ∧ f ∣ Polynomial.cyclotomic p (ZMod q) ∧
          f ∣ c ∧ c.natDegree < p ∧ c.eval 1 ≠ 0 ∧
          c.support.card ≤ orderOf (q : ZMod p) := by
  sorry

end OMA.S_mo_364660
