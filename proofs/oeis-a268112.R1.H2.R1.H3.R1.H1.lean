import OMAReductions.R_oeis_a268112_R1_H2_R1_H3_R1
import Mathlib

/-!
# Short harmonic prefixes for A268112

The integer T(k) = k! H(k) is updated without rational normalization.
A single gcd against a fourth power tests all relevant primes for each k.
The factorial (k+1)! absorbs factors outside the required range.
The two divisibility tests on the modulus certify its relevant valuations
independently of the method used to build it.
-/

namespace ShortHarmonic
open OMA.S_oeis_a268112 Finset

def T : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 1) * T k + k.factorial

theorem scaled (k : ℕ) : H k = (T k : ℚ) / k.factorial := by
  induction k with
  | zero => simp [H, T]
  | succ k ih =>
    have add : H (k+1) = H k + 1 / ((k+1 : ℕ) : ℚ) := by
      rw [H, sum_Icc_succ_top (by omega : 1 ≤ k+1)]
      rfl
    have nz : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [add, ih, T, Nat.factorial_succ]
    push_cast
    field_simp

theorem num_dvd_T (k : ℕ) : (H k).num ∣ (T k : ℤ) := by
  have nz : (k.factorial : ℤ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h := Rat.num_dvd (T k : ℤ) nz
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at h
  rw [scaled]
  exact h

def wheel : ℕ → ℕ
  | 0 => 1
  | n+1 => if Nat.gcd (n+1) (wheel n) == 1 then (n+1)*wheel n else wheel n

def M := wheel 3511

def cover (i : ℕ) : Bool :=
  (decide (i < 11) || (Nat.gcd i (i-1).factorial != 1)) ||
  (M % i == 0 && M^3 % (i^4) != 0)

def row (k : ℕ) : Bool :=
  (M^3 * (k+1).factorial) % Nat.gcd (T k) (M^4) == 0

def upto (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f (n+1) && upto f n

theorem atIndex {f : ℕ → Bool} {n i : ℕ} (ok : upto f n = true)
    (lo : 1 ≤ i) (hi : i ≤ n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto, Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le hi with e | lt
    · exact e.symm ▸ ok.1
    · exact ih ok.2 (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : upto cover 3511 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows : upto row 3509 = true := by decide +kernel

end ShortHarmonic

open ShortHarmonic OMA.S_oeis_a268112

theorem OMA.solution : OMA.R_oeis_a268112_R1_H2_R1_H3_R1.H1 := by
  intro p k hp lo hi hk hkp bad
  have g : Nat.gcd p (p-1).factorial = 1 := hp.coprime_factorial_of_lt (by omega)
  have c := atIndex covered (i := p) (by omega) hi
  simp only [cover, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne] at c
  have cert := c.resolve_left (fun h => h.elim (Nat.not_lt.mpr lo) (fun hne => hne g))
  have pm : p ∣ M := Nat.dvd_of_mod_eq_zero cert.1
  have ht : (p : ℤ)^4 ∣ (T k : ℤ) := dvd_trans bad (num_dvd_T k)
  have ht' : p^4 ∣ T k := by exact_mod_cast ht
  have hrow := atIndex rows hk (by omega : k ≤ 3509)
  unfold row at hrow
  have hd : Nat.gcd (T k) (M^4) ∣ M^3 * (k+1).factorial :=
    Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hrow)
  have div := dvd_trans (Nat.dvd_gcd ht' (pow_dvd_pow_of_dvd pm 4)) hd
  have contra : p^4 ∣ M^3 :=
    ((hp.coprime_factorial_of_lt hkp).pow_left 4).dvd_of_dvd_mul_right div
  exact cert.2 (Nat.mod_eq_zero_of_dvd contra)
