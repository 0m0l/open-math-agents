import OMAStatements.S_mo_126366
import Mathlib

/-!
Fermat's little theorem: a is coprime to the prime p, so the Euler-Fermat theorem gives
a ^ φ p ≡ 1 mod p, and φ p = p - 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_126366.main := by
  intro p a hp h
  have hc : Nat.Coprime a p := ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm
  rw [← Nat.totient_prime hp]
  exact Nat.ModEq.pow_totient hc
