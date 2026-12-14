import OMAReductions.R_oeis_a361831_R1
import Mathlib

/-
  A member of A106843 never ends in the digit 0, since it has the form
  3^i * p with p prime and is therefore not divisible by 10.  The
  leftover claim is that the first such member with a given digit sum
  also has no internal zero digits.
-/

namespace OMA.R_oeis_a361831_R1_H2_R1

open OMA.S_oeis_a361831

private theorem inA_ne_zero {m : ℕ} (h : InA106843 m) : m ≠ 0 := by
  obtain ⟨i, p, hp, hm⟩ := h
  have : 0 < 3 ^ i * p := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) hp.pos
  rw [hm]
  exact this.ne' 

private theorem inA_not_dvd_ten {m : ℕ} (h : InA106843 m) : ¬ 10 ∣ m := by
  obtain ⟨i, p, hp, hm⟩ := h
  intro h10
  have h2 : 2 ∣ m := (by decide : 2 ∣ 10).trans h10
  have h5 : 5 ∣ m := (by decide : 5 ∣ 10).trans h10
  rw [hm] at h2 h5
  have h2p : 2 ∣ p := (Nat.prime_two.dvd_mul.mp h2).resolve_left fun h =>
    (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
  have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
  subst p
  exact (Nat.prime_five.dvd_mul.mp h5).elim
    (fun h => (by decide : ¬5 ∣ 3) (Nat.Prime.dvd_of_dvd_pow Nat.prime_five h))
    (by decide : ¬5 ∣ 2)

private theorem inA_mod10 {m : ℕ} (h : InA106843 m) : m % 10 ≠ 0 := by
  intro hz
  exact inA_not_dvd_ten h (Nat.dvd_iff_mod_eq_zero.mpr hz)

/-- The first member of A106843 with digit sum n never ends in 0. -/
def H1 : Prop :=
  ∀ n m : ℕ, 2 ≤ n → IsFirst n m → m % 10 ≠ 0

/-- The first member of A106843 with digit sum n has no internal zero digits. -/
def H2 : Prop :=
  ∀ n m : ℕ, 2 ≤ n → IsFirst n m → 0 ∉ (Nat.digits 10 m).tail

theorem H1_holds : H1 := by
  intro n m _hn hf
  exact inA_mod10 hf.1

theorem main : H1 → H2 → OMA.R_oeis_a361831_R1.H2 := by
  intro h1 h2 n m hn hf
  have hcons := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (inA_ne_zero hf.1)
  rw [hcons, List.mem_cons, not_or]
  constructor
  · exact (h1 n m hn hf).symm
  · have := h2 n m hn hf
    rw [hcons] at this
    exact this

end OMA.R_oeis_a361831_R1_H2_R1
