import OMAReductions.R_oeis_a357506_R1
import Mathlib

-- Reduction oeis-a357506.R1.H2.R1 of step oeis-a357506.R1.H2
-- Credit: @adammcarter

/-!
# Bala's supercongruence a(p^r) = a(p^(r-1)) mod p^(3r+3) as a cancellation

Reduces OMA.R_oeis_a357506_R1.H2 (a = B^3 B(n-1), B the Apery numbers) to three statements
about single sequences, with K(s) the central binomial C(2 p^s, p^s):

* H1: 6 B(p^r) K(r-1) = B(p^(r-1)) (K(r-1) + 5 K(r)) mod p^(3r+3), for primes p at least 5 and
  r at least 2. In words: B(p^r)/B(p^(r-1)) = 1 + (5/6)(K(r)/K(r-1) - 1).
* H2: 2 B(p^r - 1) K(r-1) + 5 B(p^(r-1) - 1) K(r) = 7 B(p^(r-1) - 1) K(r-1) mod p^(3r+3), same
  range. In words: B(p^r - 1)/B(p^(r-1) - 1) = 1 - (5/2)(K(r)/K(r-1) - 1).
* H3: K(r) = K(r-1) mod p^(3r) for r at least 1 (the classical Jacobsthal congruence).

H1 and H2 are sharper forms of the Coster and Beukers congruences for B, found numerically.
The weights cancel: 3 (5/6) = 5/2. The proof checks this cancellation exactly: the error is a
multiple of (K(r) - K(r-1))^2, which is 0 mod p^(3r+3) by H3; and it cancels the unit
432 K(r-1)^4, using K(s) = 2 mod p (from H3 by induction).
-/

namespace OMA.R_oeis_a357506_R1_H2_R1

open OMA.S_oeis_a357506

def H1 : Prop := ∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r →
    6 * aperyB (p ^ r) * (2 * p ^ (r - 1)).choose (p ^ (r - 1)) ≡
      aperyB (p ^ (r - 1)) * ((2 * p ^ (r - 1)).choose (p ^ (r - 1)) +
        5 * (2 * p ^ r).choose (p ^ r)) [MOD p ^ (3 * r + 3)]

def H2 : Prop := ∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r →
    2 * aperyB (p ^ r - 1) * (2 * p ^ (r - 1)).choose (p ^ (r - 1)) +
      5 * aperyB (p ^ (r - 1) - 1) * (2 * p ^ r).choose (p ^ r) ≡
      7 * aperyB (p ^ (r - 1) - 1) * (2 * p ^ (r - 1)).choose (p ^ (r - 1)) [MOD p ^ (3 * r + 3)]

def H3 : Prop := ∀ p r : ℕ, p.Prime → 5 ≤ p → 1 ≤ r →
    (2 * p ^ r).choose (p ^ r) ≡ (2 * p ^ (r - 1)).choose (p ^ (r - 1)) [MOD p ^ (3 * r)]

theorem central_mod_p (h3 : H3) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∀ s : ℕ, (2 * p ^ s).choose (p ^ s) ≡ 2 [MOD p]
  | 0 => by simp [Nat.ModEq]
  | s + 1 => by
    have h := h3 p (s + 1) hp h5 (by omega)
    rw [Nat.add_sub_cancel] at h
    exact (Nat.ModEq.of_dvd (dvd_pow_self p (by omega)) h).trans (central_mod_p h3 p hp h5 s)

theorem not_dvd_central (h3 : H3) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (s : ℕ) :
    ¬ p ∣ (2 * p ^ s).choose (p ^ s) := by
  intro hd
  have h2 : p ∣ 2 := (Nat.modEq_zero_iff_dvd).1
    ((central_mod_p h3 p hp h5 s).symm.trans ((Nat.modEq_zero_iff_dvd).2 hd))
  have := Nat.le_of_dvd (by norm_num) h2
  omega

theorem unit_K (h3 : H3) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (r : ℕ) :
    IsUnit (((432 * ((2 * p ^ (r - 1)).choose (p ^ (r - 1))) ^ 4 : ℕ) : ZMod (p ^ (3 * r + 3)))) := by
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · have h' : p ∣ 2 ^ 4 * 3 ^ 3 := by norm_num; exact h
    rcases (Nat.Prime.dvd_mul hp).1 h' with h'' | h''
    · have := Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow hp h''); omega
    · have := Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow hp h''); omega
  · exact not_dvd_central h3 p hp h5 _ (Nat.Prime.dvd_of_dvd_pow hp h)

theorem sq_zero (h3 : H3) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (r : ℕ) (hr : 1 ≤ r) :
    ((((2 * p ^ r).choose (p ^ r) : ℕ) : ZMod (p ^ (3 * r + 3))) -
      (((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℕ) : ZMod (p ^ (3 * r + 3)))) ^ 2 = 0 := by
  have : NeZero (p ^ (3 * r + 3)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h := (Nat.modEq_iff_dvd).1 (h3 p r hp h5 hr)
  have h2 : ((p ^ (3 * r + 3) : ℕ) : ℤ) ∣
      ((((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℕ) : ℤ) - (((2 * p ^ r).choose (p ^ r) : ℕ) : ℤ)) ^ 2 := by
    refine dvd_trans ?_ (pow_dvd_pow_of_dvd h 2)
    push_cast
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h2
  push_cast at h4
  linear_combination h4

theorem main : H1 → H2 → H3 → OMA.R_oeis_a357506_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a357506_R1.H2
  intro p r hp h5 hr
  have e1 := h1 p r hp h5 hr
  have e2 := h2 p r hp h5 hr
  rw [← ZMod.natCast_eq_natCast_iff] at e1 e2
  have e3 := sq_zero h3 p hp h5 r (by omega)
  have hu := unit_K h3 p hp h5 r
  push_cast at e1 e2 hu
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold a
  push_cast
  apply hu.mul_left_cancel
  set X := ((aperyB (p ^ r) : ℕ) : ZMod (p ^ (3 * r + 3)))
  set Y := ((aperyB (p ^ (r - 1)) : ℕ) : ZMod (p ^ (3 * r + 3)))
  set S := ((aperyB (p ^ r - 1) : ℕ) : ZMod (p ^ (3 * r + 3)))
  set T := ((aperyB (p ^ (r - 1) - 1) : ℕ) : ZMod (p ^ (3 * r + 3)))
  set K := (((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℕ) : ZMod (p ^ (3 * r + 3)))
  set L := (((2 * p ^ r).choose (p ^ r) : ℕ) : ZMod (p ^ (3 * r + 3)))
  linear_combination ((6 * X * K) ^ 2 + 6 * X * K * (Y * (K + 5 * L)) + (Y * (K + 5 * L)) ^ 2) *
      (2 * S * K) * e1 + (Y * (K + 5 * L)) ^ 3 * e2 -
      Y ^ 3 * T * (1800 * K ^ 2 + 2000 * K * (L - K) + 625 * (L - K) ^ 2) * e3

end OMA.R_oeis_a357506_R1_H2_R1
