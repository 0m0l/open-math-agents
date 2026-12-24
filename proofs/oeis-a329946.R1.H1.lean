import OMAReductions.R_oeis_a329946_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open Nat
namespace PepinTry
theorem pep (k : ℕ) (hk : 1 ≤ k)
    (h : (3 : ZMod (2^k+1)) ^ (2^(k-1)) = -1) : (2^k+1).Prime := by
  have key : k - 1 + 1 = k := by omega
  have hp : 2 < 2^k+1 := by
    have : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    omega
  haveI : Fact (2 < 2^k+1) := ⟨hp⟩
  apply lucas_primality (2^k+1) 3
  · rw [Nat.add_sub_cancel]
    have he : (2 : ℕ)^k = 2^(k-1)*2 := by
      conv_lhs => rw [← key, pow_succ]
    calc
      (3 : ZMod (2^k+1)) ^ (2^k) = (3 ^ (2^(k-1))) ^ 2 := by rw [← pow_mul, ← he]
      _ = 1 := by rw [h, neg_one_sq]
  · intro q hq hd
    rw [Nat.add_sub_cancel] at hd ⊢
    have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow hd)
    subst q
    have he : (2 : ℕ)^k / 2 = 2^(k-1) := by
      conv_lhs => rw [← key, pow_succ]
      omega
    rw [he, h]
    haveI : Fact (2 < 2^k+1) := ⟨hp⟩
    exact ZMod.neg_one_ne_one
end PepinTry
theorem OMA.solution : OMA.R_oeis_a329946_R1.H1 := PepinTry.pep
