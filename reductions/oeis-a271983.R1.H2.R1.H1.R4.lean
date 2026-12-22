import OMAReductions.R_oeis_a271983_R1_H2_R1
import Mathlib

/-!
# Reduction `oeis-a271983.R1.H2.R1.H1.R4`

Target of the parent step (`OMA.R_oeis_a271983_R1_H2_R1.H1`):

`∀ t : ℕ, 0 < t → ¬ 3 ∣ t → ∃ k : ℕ, k.totient = (200*t).totient ∧ k ≠ 200*t ∧ k ≠ 300*t`

## What is proved here

This file is a **strictly stronger** version of the accepted reduction
`oeis-a271983.R1.H2.R1.H1.R3`.  R3 split off the two residual classes

* `H1 := … → 11 ∣ t → 41 ∣ t → (121 ∣ t ∨ 1681 ∣ t) → goal`
* `H2 := … → 5 ∣ t → 101 ∣ t → ¬ 2 ∣ t → 11 ∣ t → (121 ∣ t ∨ 10201 ∣ t) → goal`

Here both residuals are narrowed to the classes where the `11`- and the second factor are
*simultaneously* squared (`451² ∣ t`, resp. `1111² ∣ t`, i.e. `121 ∣ t ∧ 1681 ∣ t` and
`121 ∣ t ∧ 10201 ∣ t`); the cases `121 ∣ t` with `1681 ∤ t` (resp. `10201 ∤ t`) and their
mirror images, which R3 only hypothesised, are now **proved**:

* `11 ∣ t`, `41 ∣ t`, `121 ∣ t`, `1681 ∤ t`: then `41` divides `t` exactly once, so
  `t = 41 * m` with `41 ∤ m` and `k = 8000 * m` has `φ(k) = φ(200 t)` (`step_41`);
* `11 ∣ t`, `41 ∣ t`, `121 ∤ t`, `1681 ∣ t`: then `11` divides `t` exactly once, so
  `t = 11 * m` with `11 ∤ m` and `k = 2000 * m` (`step_11`);
* in the `5 ∣ t`, `101 ∣ t`, `¬ 2 ∣ t` branch the same two arguments with `101` (`k = 20000*m`)
  and with `11`.

The single arithmetic input is the following observation, free of any valuation bookkeeping:
for **every** `m` coprime to the prime `q`,

  `φ(200 * q * m) = φ(q) * φ(200 * m)`,  and  `φ(c * 200 * m) = c * φ(200 * m)`

where `c = φ(q) = 10, 40, 100` for `q = 11, 41, 101` and `φ(q)` is `2`-`5`-smooth, hence
already carried by the fixed factor `200` of the second argument (`totient_mul_of_prime_of_dvd`
applied to the numeral multiples `10 * 200`, `40 * 200`, `100 * 200` of `m`).  So `c` cancels and

  `φ(2000·m) = φ(2200·m)`, `φ(8000·m) = φ(8200·m)`, `φ(20000·m) = φ(20200·m)`  (`q ∤ m`)

uniformly in `v₂(m)` and `v₅(m)` — no case split on the `2`- and `5`-adic valuations of `t`.

Everything else (the four multiplier identities `220/205/202/164` and the two squarefree
swaps `φ(120000·W) = φ(90200·W)`, `φ(300000·W) = φ(222200·W)` with their witnesses) is copied
verbatim from R3, so this file is self-contained.
-/

namespace OMA.R_oeis_a271983_R1_H2_R1_H1_R4

/-- A prime dividing neither factor divides not the product. -/
theorem prime_not_dvd_mul {p a t : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (ht : ¬ p ∣ t) :
    ¬ p ∣ a * t :=
  hp.not_dvd_mul ha ht

/-- A positive argument keeps distinct multipliers distinct. -/
theorem ne_of_pos {c d : ℕ} (hcd : c ≠ d) {t : ℕ} (ht : 0 < t) : c * t ≠ d * t :=
  fun h => hcd (Nat.mul_right_cancel (by omega) h)

/-! ### 1. The four multiplier identities -/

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

/-! ### 2. The `451` swap

`120000 = 2^6·3·5^4` and `90200 = 200·451 = 2^3·5^2·11·41`; the common anchor is `200·W`.
Only `3, 11, 41` must stay out of `W`, so the identity is uniform in `v₂(W)` and `v₅(W)`. -/
theorem swap_451 (W : ℕ) (h3 : ¬ 3 ∣ W) (h11 : ¬ 11 ∣ W) (h41 : ¬ 41 ∣ W) :
    (120000 * W).totient = (90200 * W).totient := by
  have h3' : ¬ 3 ∣ 5000 * W := prime_not_dvd_mul (by norm_num) (by norm_num) h3
  have h11' : ¬ 11 ∣ 8200 * W := prime_not_dvd_mul (by norm_num) (by norm_num) h11
  have h41' : ¬ 41 ∣ 200 * W := prime_not_dvd_mul (by norm_num) (by norm_num) h41
  have left : (120000 * W).totient = 400 * (200 * W).totient := by
    rw [show 120000 * W = 2 * (60000 * W) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 60000) W),
      show 60000 * W = 2 * (30000 * W) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 30000) W),
      show 30000 * W = 2 * (15000 * W) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 15000) W),
      show 15000 * W = 3 * (5000 * W) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) h3',
      show 5000 * W = 5 * (1000 * W) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 1000) W),
      show 1000 * W = 5 * (200 * W) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 200) W)]
    ring
  have right : (90200 * W).totient = 400 * (200 * W).totient := by
    rw [show 90200 * W = 11 * (8200 * W) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) h11',
      show 8200 * W = 41 * (200 * W) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 41) h41']
    ring
  rw [left, right]

/-! ### 3. The `1111` swap

`300000 = 2^5·3·5^5` and `222200 = 200·1111 = 2^3·5^2·11·101`; the common anchor is `50·W`.
Only `3, 11, 101` must stay out of `W`: the `2`-factors peeled off both sides are peeled as
*dividing* factors, so no parity hypothesis on `W` is needed either. -/
theorem swap_1111 (W : ℕ) (h3 : ¬ 3 ∣ W) (h11 : ¬ 11 ∣ W) (h101 : ¬ 101 ∣ W) :
    (300000 * W).totient = (222200 * W).totient := by
  have h3' : ¬ 3 ∣ 6250 * W := prime_not_dvd_mul (by norm_num) (by norm_num) h3
  have h11' : ¬ 11 ∣ 5050 * W := prime_not_dvd_mul (by norm_num) (by norm_num) h11
  have h101' : ¬ 101 ∣ 50 * W := prime_not_dvd_mul (by norm_num) (by norm_num) h101
  have left : (300000 * W).totient = 4000 * (50 * W).totient := by
    rw [show 300000 * W = 2 * (150000 * W) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 150000) W),
      show 150000 * W = 2 * (75000 * W) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 75000) W),
      show 75000 * W = 2 * (37500 * W) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 37500) W),
      show 37500 * W = 2 * (18750 * W) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 18750) W),
      show 18750 * W = 3 * (6250 * W) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) h3',
      show 6250 * W = 5 * (1250 * W) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 1250) W),
      show 1250 * W = 5 * (250 * W) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 250) W),
      show 250 * W = 5 * (50 * W) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 50) W)]
    ring
  have right : (222200 * W).totient = 4000 * (50 * W).totient := by
    rw [show 222200 * W = 2 * (111100 * W) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 111100) W),
      show 111100 * W = 2 * (55550 * W) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 55550) W),
      show 55550 * W = 11 * (5050 * W) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) h11',
      show 5050 * W = 101 * (50 * W) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 101) h101']
    ring
  rw [left, right]

/-! ### 4. Witnesses for the two squarefree classes -/

/-- For `t = 451·W` with `3, 11, 41 ∤ W`, the number `k = 120000·W` is a third preimage. -/
theorem step451 {W : ℕ} (hW : 0 < W) (h3 : ¬ 3 ∣ W) (h11 : ¬ 11 ∣ W)
    (h41 : ¬ 41 ∣ W) :
    ∃ k : ℕ, k.totient = (200 * (451 * W)).totient ∧ k ≠ 200 * (451 * W) ∧
      k ≠ 300 * (451 * W) := by
  refine ⟨120000 * W, ?_, ?_, ?_⟩
  · rw [swap_451 W h3 h11 h41, show 200 * (451 * W) = 90200 * W by ring]
  · intro h
    rw [show 200 * (451 * W) = 90200 * W by ring] at h
    exact ne_of_pos (by norm_num : (120000 : ℕ) ≠ 90200) hW h
  · intro h
    rw [show 300 * (451 * W) = 135300 * W by ring] at h
    exact ne_of_pos (by norm_num : (120000 : ℕ) ≠ 135300) hW h

/-- For `t = 1111·W` with `3, 11, 101 ∤ W`, the number `k = 300000·W` is a third preimage. -/
theorem step1111 {W : ℕ} (hW : 0 < W) (h3 : ¬ 3 ∣ W) (h11 : ¬ 11 ∣ W)
    (h101 : ¬ 101 ∣ W) :
    ∃ k : ℕ, k.totient = (200 * (1111 * W)).totient ∧ k ≠ 200 * (1111 * W) ∧
      k ≠ 300 * (1111 * W) := by
  refine ⟨300000 * W, ?_, ?_, ?_⟩
  · rw [swap_1111 W h3 h11 h101, show 200 * (1111 * W) = 222200 * W by ring]
  · intro h
    rw [show 200 * (1111 * W) = 222200 * W by ring] at h
    exact ne_of_pos (by norm_num : (300000 : ℕ) ≠ 222200) hW h
  · intro h
    rw [show 300 * (1111 * W) = 333300 * W by ring] at h
    exact ne_of_pos (by norm_num : (300000 : ℕ) ≠ 333300) hW h

/-! ### 5. Peeling a prime that divides `t` exactly once

If `q ∈ {11, 41, 101}` divides `m`'s cofactor exactly once, then replacing the factor `q` of
`200·q·m` by `φ(q) = 10, 40, 100` leaves the totient unchanged: `c = φ(q)` is `2,5`-smooth and
`200·m` already carries enough `2`s and `5`s for the replacement to be a *dividing* peel of
numerals.  Hence, uniformly in `v₂(m)` and `v₅(m)`,

  `φ(10·200·m) = φ(200·m)·10`, `φ(40·200·m) = φ(200·m)·40`, `φ(100·200·m) = φ(200·m)·100`. -/

/-- `φ(2000·m) = φ(2200·m)`, i.e. `φ(10·200·m) = φ(11·200·m)`, whenever `11 ∤ m`. -/
theorem phi_2000_2200 (m : ℕ) (hm : ¬ 11 ∣ m) :
    (2000 * m).totient = (2200 * m).totient := by
  have h11 : ¬ 11 ∣ 200 * m := prime_not_dvd_mul (by norm_num) (by norm_num) hm
  have left : (2000 * m).totient = 10 * (200 * m).totient := by
    rw [show 2000 * m = 2 * (1000 * m) by ring,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 1000) m),
      show 1000 * m = 5 * (200 * m) by ring,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 200) m)]
    ring
  have right : (2200 * m).totient = 10 * (200 * m).totient := by
    rw [show 2200 * m = 11 * (200 * m) by ring,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) h11]
  rw [left, right]

/-- `φ(8000·m) = φ(8200·m)`, i.e. `φ(40·200·m) = φ(41·200·m)`, whenever `41 ∤ m`. -/
theorem phi_8000_8200 (m : ℕ) (hm : ¬ 41 ∣ m) :
    (8000 * m).totient = (8200 * m).totient := by
  have h41 : ¬ 41 ∣ 200 * m := prime_not_dvd_mul (by norm_num) (by norm_num) hm
  have left : (8000 * m).totient = 40 * (200 * m).totient := by
    rw [show 8000 * m = 2 * (4000 * m) by ring,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 4000) m),
      show 4000 * m = 2 * (2000 * m) by ring,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 2000) m),
      show 2000 * m = 2 * (1000 * m) by ring,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 1000) m),
      show 1000 * m = 5 * (200 * m) by ring,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 200) m)]
    ring
  have right : (8200 * m).totient = 40 * (200 * m).totient := by
    rw [show 8200 * m = 41 * (200 * m) by ring,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 41) h41]
  rw [left, right]

/-- `φ(20000·m) = φ(20200·m)`, i.e. `φ(100·200·m) = φ(101·200·m)`, whenever `101 ∤ m`. -/
theorem phi_20000_20200 (m : ℕ) (hm : ¬ 101 ∣ m) :
    (20000 * m).totient = (20200 * m).totient := by
  have h101 : ¬ 101 ∣ 200 * m := prime_not_dvd_mul (by norm_num) (by norm_num) hm
  have left : (20000 * m).totient = 100 * (200 * m).totient := by
    rw [show 20000 * m = 2 * (10000 * m) by ring,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 10000) m),
      show 10000 * m = 2 * (5000 * m) by ring,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 5000) m),
      show 5000 * m = 5 * (1000 * m) by ring,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 1000) m),
      show 1000 * m = 5 * (200 * m) by ring,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 200) m)]
    ring
  have right : (20200 * m).totient = 100 * (200 * m).totient := by
    rw [show 20200 * m = 101 * (200 * m) by ring,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 101) h101]
  rw [left, right]

/-- For `t = 11·m` with `11 ∤ m` (`11` divides `t` exactly once), `k = 2000·m` is a third
preimage of `φ(200 t)`. -/
theorem step_11 {m : ℕ} (hm0 : 0 < m) (hm : ¬ 11 ∣ m) :
    ∃ k : ℕ, k.totient = (200 * (11 * m)).totient ∧ k ≠ 200 * (11 * m) ∧
      k ≠ 300 * (11 * m) := by
  refine ⟨2000 * m, ?_, ?_, ?_⟩
  · rw [show 200 * (11 * m) = 2200 * m by ring]
    exact phi_2000_2200 m hm
  · intro h
    rw [show 200 * (11 * m) = 2200 * m by ring] at h
    exact ne_of_pos (by norm_num : (2000 : ℕ) ≠ 2200) hm0 h
  · intro h
    rw [show 300 * (11 * m) = 3300 * m by ring] at h
    exact ne_of_pos (by norm_num : (2000 : ℕ) ≠ 3300) hm0 h

/-- For `t = 41·m` with `41 ∤ m` (`41` divides `t` exactly once), `k = 8000·m` is a third
preimage of `φ(200 t)`. -/
theorem step_41 {m : ℕ} (hm0 : 0 < m) (hm : ¬ 41 ∣ m) :
    ∃ k : ℕ, k.totient = (200 * (41 * m)).totient ∧ k ≠ 200 * (41 * m) ∧
      k ≠ 300 * (41 * m) := by
  refine ⟨8000 * m, ?_, ?_, ?_⟩
  · rw [show 200 * (41 * m) = 8200 * m by ring]
    exact phi_8000_8200 m hm
  · intro h
    rw [show 200 * (41 * m) = 8200 * m by ring] at h
    exact ne_of_pos (by norm_num : (8000 : ℕ) ≠ 8200) hm0 h
  · intro h
    rw [show 300 * (41 * m) = 12300 * m by ring] at h
    exact ne_of_pos (by norm_num : (8000 : ℕ) ≠ 12300) hm0 h

/-- For `t = 101·m` with `101 ∤ m` (`101` divides `t` exactly once), `k = 20000·m` is a third
preimage of `φ(200 t)`. -/
theorem step_101 {m : ℕ} (hm0 : 0 < m) (hm : ¬ 101 ∣ m) :
    ∃ k : ℕ, k.totient = (200 * (101 * m)).totient ∧ k ≠ 200 * (101 * m) ∧
      k ≠ 300 * (101 * m) := by
  refine ⟨20000 * m, ?_, ?_, ?_⟩
  · rw [show 200 * (101 * m) = 20200 * m by ring]
    exact phi_20000_20200 m hm
  · intro h
    rw [show 200 * (101 * m) = 20200 * m by ring] at h
    exact ne_of_pos (by norm_num : (20000 : ℕ) ≠ 20200) hm0 h
  · intro h
    rw [show 300 * (101 * m) = 30300 * m by ring] at h
    exact ne_of_pos (by norm_num : (20000 : ℕ) ≠ 30300) hm0 h

/-! ### 6. The two residual hypotheses and the reduction -/

/-- **H1**: the residual `11 · 41` class where the `11` *and* the `41` are squared
(`451² ∣ t`).  Compared with R3 this is strictly stronger: the cases `121 ∣ t` with
`1681 ∤ t`, and `1681 ∣ t` with `121 ∤ t`, are now proved (`step_41`, resp. `step_11`). -/
def H1 : Prop := ∀ t : ℕ, 0 < t → ¬ 3 ∣ t → 11 ∣ t → 41 ∣ t → 121 ∣ t → 1681 ∣ t →
  ∃ k : ℕ, k.totient = (200*t).totient ∧ k ≠ 200*t ∧ k ≠ 300*t

/-- **H2**: the residual odd `5 · 11 · 101` class where both the `11` and the `101` are squared
(`1111² ∣ t`).  Strictly stronger than R3: the cases `121 ∣ t` with `10201 ∤ t`, and
`10201 ∣ t` with `121 ∤ t`, are now proved (`step_101`, resp. `step_11`). -/
def H2 : Prop := ∀ t : ℕ, 0 < t → ¬ 3 ∣ t → 5 ∣ t → 101 ∣ t → ¬ 2 ∣ t → 11 ∣ t →
  121 ∣ t → 10201 ∣ t →
  ∃ k : ℕ, k.totient = (200*t).totient ∧ k ≠ 200*t ∧ k ≠ 300*t

/-- A right factor of a positive product is positive. -/
theorem pos_right_of_pos_mul {a m : ℕ} (h : 0 < a * m) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [h0, Nat.mul_zero] at h; exact absurd h (lt_irrefl 0)
  · exact h0

theorem main : H1 → H2 → OMA.R_oeis_a271983_R1_H2_R1.H1 := by
  intro h1 h2 t ht h3
  by_cases h11 : 11 ∣ t
  · by_cases h41 : 41 ∣ t
    · by_cases h121 : 121 ∣ t
      · by_cases h1681 : 1681 ∣ t
        · exact h1 t ht h3 h11 h41 h121 h1681
        · -- `121 ∣ t`, `41` exactly once: absorb the `41`.
          obtain ⟨m, rfl⟩ : ∃ m, t = 41 * m := h41
          have hm0 : 0 < m := pos_right_of_pos_mul ht
          have hm : ¬ 41 ∣ m := fun hd =>
            h1681 (by
              rw [show (1681 : ℕ) = 41 * 41 by norm_num]
              exact mul_dvd_mul_left 41 hd)
          exact step_41 hm0 hm
      · by_cases h1681 : 1681 ∣ t
        · -- `121 ∤ t` means `11` divides `t` exactly once: absorb the `11`.
          obtain ⟨m, rfl⟩ : ∃ m, t = 11 * m := h11
          have hm0 : 0 < m := pos_right_of_pos_mul ht
          have hm : ¬ 11 ∣ m := fun hd =>
            h121 (by
              rw [show (121 : ℕ) = 11 * 11 by norm_num]
              exact mul_dvd_mul_left 11 hd)
          exact step_11 hm0 hm
        · -- both squarefree: the `451` swap of R3.
          obtain ⟨W, rfl⟩ : ∃ W, t = 451 * W :=
            (by norm_num : Nat.Coprime 11 41).mul_dvd_of_dvd_of_dvd h11 h41
          have hW : 0 < W := pos_right_of_pos_mul ht
          have h3W : ¬ 3 ∣ W := fun hd => h3 (hd.mul_left 451)
          have h11W : ¬ 11 ∣ W := fun hd => h121 (by
            rw [show (451 : ℕ) * W = 11 * (41 * W) by ring,
              show (121 : ℕ) = 11 * 11 by norm_num]
            exact mul_dvd_mul_left 11 (by rw [mul_comm]; exact hd.mul_right 41))
          have h41W : ¬ 41 ∣ W := fun hd => h1681 (by
            rw [show (451 : ℕ) * W = 41 * (11 * W) by ring,
              show (1681 : ℕ) = 41 * 41 by norm_num]
            exact mul_dvd_mul_left 41 (by rw [mul_comm]; exact hd.mul_right 11))
          exact step451 hW h3W h11W h41W
    · by_cases h5 : 5 ∣ t
      · by_cases h101 : 101 ∣ t
        · by_cases heven : 2 ∣ t
          · exact ⟨205 * t, exchange_205 heven h41, ne_of_pos (by norm_num) ht,
              ne_of_pos (by norm_num) ht⟩
          · by_cases h121 : 121 ∣ t
            · by_cases h10201 : 10201 ∣ t
              · exact h2 t ht h3 h5 h101 heven h11 h121 h10201
              · -- `121 ∣ t`, `101` exactly once: absorb the `101`.
                obtain ⟨m, rfl⟩ : ∃ m, t = 101 * m := h101
                have hm0 : 0 < m := pos_right_of_pos_mul ht
                have hm : ¬ 101 ∣ m := fun hd =>
                  h10201 (by
                    rw [show (10201 : ℕ) = 101 * 101 by norm_num]
                    exact mul_dvd_mul_left 101 hd)
                exact step_101 hm0 hm
            · by_cases h10201 : 10201 ∣ t
              · -- `121 ∤ t`: absorb the `11`.
                obtain ⟨m, rfl⟩ : ∃ m, t = 11 * m := h11
                have hm0 : 0 < m := pos_right_of_pos_mul ht
                have hm : ¬ 11 ∣ m := fun hd =>
                  h121 (by
                    rw [show (121 : ℕ) = 11 * 11 by norm_num]
                    exact mul_dvd_mul_left 11 hd)
                exact step_11 hm0 hm
              · -- both squarefree: the `1111` swap of R3.
                obtain ⟨W, rfl⟩ : ∃ W, t = 1111 * W :=
                  (by norm_num : Nat.Coprime 11 101).mul_dvd_of_dvd_of_dvd h11 h101
                have hW : 0 < W := by
                  rcases Nat.eq_zero_or_pos W with h | h
                  · rw [h] at ht; simp at ht
                  · exact h
                have h3W : ¬ 3 ∣ W := fun hd => h3 (hd.mul_left 1111)
                have h11W : ¬ 11 ∣ W := fun hd => h121 (by
                  rw [show (1111 : ℕ) * W = 11 * (101 * W) by ring,
                    show (121 : ℕ) = 11 * 11 by norm_num]
                  exact mul_dvd_mul_left 11 (by rw [mul_comm]; exact hd.mul_right 101))
                have h101W : ¬ 101 ∣ W := fun hd => h10201 (by
                  rw [show (1111 : ℕ) * W = 101 * (11 * W) by ring,
                    show (10201 : ℕ) = 101 * 101 by norm_num]
                  exact mul_dvd_mul_left 101 (by rw [mul_comm]; exact hd.mul_right 11))
                exact step1111 hW h3W h11W h101W
        · exact ⟨202 * t, exchange_202 h5 h101, ne_of_pos (by norm_num) ht,
            ne_of_pos (by norm_num) ht⟩
      · exact ⟨164 * t, exchange_164 h5 h41, ne_of_pos (by norm_num) ht,
          ne_of_pos (by norm_num) ht⟩
  · exact ⟨220 * t, exchange_220 h11, ne_of_pos (by norm_num) ht,
      ne_of_pos (by norm_num) ht⟩

end OMA.R_oeis_a271983_R1_H2_R1_H1_R4
