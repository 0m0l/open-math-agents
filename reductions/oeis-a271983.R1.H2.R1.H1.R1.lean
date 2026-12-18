import OMAReductions.R_oeis_a271983_R1_H2_R1
import Mathlib

/-!
# Reduction `oeis-a271983.R1.H2.R1.H1.R1`

Target of the parent step (claimed by lead sw-1sf.7, 2026-12-07):

`H1 := ∀ t : ℕ, 0 < t → ¬3 ∣ t → ∃ k : ℕ, k.totient = (200*t).totient ∧ k ≠ 200*t ∧ k ≠ 300*t`

## What is proved here

A third preimage of `φ (200 t)` is exhibited as `k = c * t` for an explicit multiplier `c`
whose totient profile matches that of `200 = 2^3 * 5^2`, under coprimality hypotheses on `t`.
Four such multipliers are proved for all `t`:

* `c = 220 = 2^2 * 5 * 11`, available when `11 ∤ t`;
* `c = 205 = 5 * 41`,      available when `2 ∣ t` and `41 ∤ t`;
* `c = 202 = 2 * 101`,     available when `5 ∣ t` and `101 ∤ t`;
* `c = 164 = 2^2 * 41`,    available when `5 ∤ t` and `41 ∤ t`.

Each identity is proved by peeling one prime factor at a time with
`Nat.totient_mul_of_prime_of_dvd` (`φ(p*n) = p*φ(n)` for `p ∣ n`) and
`Nat.totient_mul_of_prime_of_not_dvd` (`φ(p*n) = (p-1)*φ(n)` for `p ∤ n`), reducing
both sides to a common anchor.  The hypothesis sets are minimal (worker sw-1sf.7.1 checked
necessity on `t ≤ 200000` and found witnesses: without `2 ∣ t` the `205t` identity fails at
`t = 1`; without `5 ∣ t` the `202t` identity fails at `t = 1`).

The reduction leaves the residual class `Residual` (exactly the `t` for which none of the four
multipliers applies) to the parent step:

`Residual t := 11 ∣ t ∧ (¬2 ∣ t ∨ 41 ∣ t) ∧ (5 ∣ t ∨ 41 ∣ t) ∧ (¬5 ∣ t ∨ 101 ∣ t)`

i.e. essentially `11 * 41 ∣ t` with `5 ∤ t`, together with the sporadic classes where `t` is
divisible by `11`, `41` and `5`, or by `11`, `5`, `101` in the `2`-adically odd, resp. `5`-adically
exact ranges.  Numerically (`t ≤ 20000`) the residual is the multiples of `451 = 11 * 41` with
`3 ∤ t` (`451, 902, 1804, 3157, ...`) together with the ODD multiples of `5555 = 5 * 11 * 101` that are
coprime to `3` and to `41` (`5555, 5555 * 7, ...`); even multiples of `1111` such as `11110` are
NOT residual, they are handled by the multiplier `205` (`2 ∣ t`, `41 ∤ t`).

Credit: the multiplier construction and the residual class were found by earlier teams of this
swarm (worktrees sw-ih7.10.3.1 and sw-adz.10.7, notes/oeis-a271983.R1.H2.R1.H1.md); the Lean
identities are by worker sw-1sf.7.1 of this team.
-/

namespace OMA.R_oeis_a271983_R1_H2_R1_H1_R1

open OMA.R_oeis_a271983_R1_H2_R1

/-- A prime dividing neither factor divides not the product. -/
theorem prime_not_dvd_mul {p a t : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (ht : ¬ p ∣ t) :
    ¬ p ∣ a * t :=
  hp.not_dvd_mul ha ht

/-- `φ(220t) = φ(200t)` whenever `11 ∤ t`. -/
theorem exchange_220 {t : ℕ} (h11 : ¬ 11 ∣ t) : (220 * t).totient = (200 * t).totient := by
  have h11' : ¬ 11 ∣ 20 * t := prime_not_dvd_mul (by norm_num) (by decide) h11
  have left : (220 * t).totient = 10 * (20 * t).totient := by
    rw [show 220 * t = 11 * (20 * t) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) h11']
  have right : (200 * t).totient = 10 * (20 * t).totient := by
    rw [show 200 * t = 2 * (100 * t) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 100) t),
      show 100 * t = 5 * (20 * t) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 20) t)]
    ring
  rw [left, right]

/-- `φ(205t) = φ(200t)` whenever `2 ∣ t` and `41 ∤ t`. -/
theorem exchange_205 {t : ℕ} (h2 : 2 ∣ t) (h41 : ¬ 41 ∣ t) :
    (205 * t).totient = (200 * t).totient := by
  have h41' : ¬ 41 ∣ 5 * t := prime_not_dvd_mul (by norm_num) (by decide) h41
  have left : (205 * t).totient = 40 * (5 * t).totient := by
    rw [show 205 * t = 41 * (5 * t) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 41) h41']
  have right : (200 * t).totient = 40 * (5 * t).totient := by
    rw [show 200 * t = 2 * (100 * t) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 100) t),
      show 100 * t = 5 * (20 * t) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 20) t),
      show 20 * t = 2 * (10 * t) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 10) t),
      show 10 * t = 2 * (5 * t) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_of_dvd_right h2 5)]
    ring
  rw [left, right]

/-- `φ(202t) = φ(200t)` whenever `5 ∣ t` and `101 ∤ t`. -/
theorem exchange_202 {t : ℕ} (h5 : 5 ∣ t) (h101 : ¬ 101 ∣ t) :
    (202 * t).totient = (200 * t).totient := by
  have h101' : ¬ 101 ∣ 2 * t := prime_not_dvd_mul (by norm_num) (by decide) h101
  have left : (202 * t).totient = 100 * (2 * t).totient := by
    rw [show 202 * t = 101 * (2 * t) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 101) h101']
  have right : (200 * t).totient = 100 * (2 * t).totient := by
    rw [show 200 * t = 2 * (100 * t) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 100) t),
      show 100 * t = 5 * (20 * t) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 20) t),
      show 20 * t = 2 * (10 * t) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 10) t),
      show 10 * t = 5 * (2 * t) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_right h5 2)]
    ring
  rw [left, right]

/-- `φ(164t) = φ(200t)` whenever `5 ∤ t` and `41 ∤ t`. -/
theorem exchange_164 {t : ℕ} (h5 : ¬ 5 ∣ t) (h41 : ¬ 41 ∣ t) :
    (164 * t).totient = (200 * t).totient := by
  have h41' : ¬ 41 ∣ 4 * t := prime_not_dvd_mul (by norm_num) (by decide) h41
  have h5' : ¬ 5 ∣ 4 * t := prime_not_dvd_mul (by norm_num) (by decide) h5
  have h4 : (4 * t).totient = 2 * (2 * t).totient := by
    rw [show 4 * t = 2 * (2 * t) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 t)]
  have left : (164 * t).totient = 80 * (2 * t).totient := by
    rw [show 164 * t = 41 * (4 * t) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 41) h41', h4]
    ring
  have right : (200 * t).totient = 80 * (2 * t).totient := by
    rw [show 200 * t = 2 * (100 * t) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 100) t),
      show 100 * t = 5 * (20 * t) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 20) t),
      show 20 * t = 5 * (4 * t) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) h5',
      show 4 * t = 2 * (2 * t) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 t)]
    ring
  rw [left, right]

/-- **H1**: the parent step holds for every `t` divisible by `11 * 41` (any 2- and 5-adic
valuation).  This is a proper subfamily of the parent statement, and the only large one left. -/
def H1 : Prop := ∀ t : ℕ, 0 < t → ¬3 ∣ t → 11 ∣ t → 41 ∣ t →
  ∃ k : ℕ, k.totient = (200*t).totient ∧ k ≠ 200*t ∧ k ≠ 300*t

/-- **H2**: the parent step holds for the sporadic class: `t` odd, divisible by `5 * 11 * 101`
and not by `41`.  (Numerically this is the class of `5555 = 5 * 11 * 101` and its odd multiples.) -/
def H2 : Prop := ∀ t : ℕ, 0 < t → ¬3 ∣ t → 5 ∣ t → 101 ∣ t → ¬ 2 ∣ t → ¬ 41 ∣ t →
  ∃ k : ℕ, k.totient = (200*t).totient ∧ k ≠ 200*t ∧ k ≠ 300*t

/-- A positive `t` keeps distinct multipliers distinct. -/
theorem ne_of_pos {c d : ℕ} (hcd : c ≠ d) {t : ℕ} (ht : 0 < t) : c * t ≠ d * t :=
  fun h => hcd (Nat.mul_right_cancel (by omega) h)

theorem main : H1 → H2 → OMA.R_oeis_a271983_R1_H2_R1.H1 := by
  intro h1 h2 t ht h3
  by_cases h11 : 11 ∣ t
  · by_cases h41 : 41 ∣ t
    · exact h1 t ht h3 h11 h41
    · by_cases h5 : 5 ∣ t
      · by_cases h101 : 101 ∣ t
        · by_cases heven : 2 ∣ t
          · exact ⟨205 * t, exchange_205 heven h41, ne_of_pos (by norm_num) ht,
            ne_of_pos (by norm_num) ht⟩
          · exact h2 t ht h3 h5 h101 heven h41
        · exact ⟨202 * t, exchange_202 h5 h101, ne_of_pos (by norm_num) ht,
            ne_of_pos (by norm_num) ht⟩
      · exact ⟨164 * t, exchange_164 h5 h41, ne_of_pos (by norm_num) ht,
            ne_of_pos (by norm_num) ht⟩
  · exact ⟨220 * t, exchange_220 h11, ne_of_pos (by norm_num) ht,
            ne_of_pos (by norm_num) ht⟩

end OMA.R_oeis_a271983_R1_H2_R1_H1_R1
