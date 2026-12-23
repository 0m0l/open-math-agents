import OMAReductions.R_oeis_a271983_R1_H2_R1
import Mathlib

/-!
# Reduction `oeis-a271983.R1.H2.R1.H1.R3`

Target of the parent step (`OMA.R_oeis_a271983_R1_H2_R1.H1`):

`∀ t : ℕ, 0 < t → ¬ 3 ∣ t → ∃ k : ℕ, k.totient = (200*t).totient ∧ k ≠ 200*t ∧ k ≠ 300*t`

## What is proved here

A third preimage of `φ (200 t)` is exhibited as an explicit multiple `k = c * t` or `k = c * W`
of `t` (resp. of the cofactor `W` of a squarefree divisor of `t`).  Every identity is uniform in
all 2-adic and 5-adic valuations of its argument, so no case split on `v₂`, `v₅` and no bound on
`t` appears anywhere: the case tree is only on the divisibility atoms
`11 ∣ t`, `41 ∣ t`, `2 ∣ t`, `5 ∣ t`, `101 ∣ t`, `121 ∣ t`, `1681 ∣ t`, `10201 ∣ t`.

Six totient identities are used, all copied here so that the file is self-contained:

* four multiplier identities (`φ(c*t) = φ(200*t)`), available when the corresponding prime is
  absent from `t`:
  `c = 220 = 2^2·5·11` (`11 ∤ t`), `c = 205 = 5·41` (`2 ∣ t`, `41 ∤ t`),
  `c = 202 = 2·101` (`5 ∣ t`, `101 ∤ t`), `c = 164 = 2^2·41` (`5 ∤ t`, `41 ∤ t`);
* two `451`/`1111` swaps, uniform in `v₂(W)` and `v₅(W)`:
  `φ(120000·W) = φ(90200·W) = φ(200·451·W)` for `3, 11, 41 ∤ W`, and
  `φ(300000·W) = φ(222200·W) = φ(200·1111·W)` for `3, 11, 101 ∤ W`
  (common anchors `200·W` and `50·W`: the `451`/`1111` factors are exchanged for a factor
  `3` and extra powers of `2` and `5`, whose totients agree).

The two hypotheses left to the parent are the residual classes in which a `11`, resp. `11 · 101`,
factor of `t` is *squared* (`121 ∣ t` or `1681 ∣ t`, resp. `121 ∣ t` or `10201 ∣ t`): there the
swap would need a prime whose square already divides `t`.
-/

namespace OMA.R_oeis_a271983_R1_H2_R1_H1_R3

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

/-! ### 5. The two residual hypotheses and the reduction -/

/-- **H1**: the residual `11 · 41` class, where one of the two factors is squared. -/
def H1 : Prop := ∀ t : ℕ, 0 < t → ¬ 3 ∣ t → 11 ∣ t → 41 ∣ t → (121 ∣ t ∨ 1681 ∣ t) →
  ∃ k : ℕ, k.totient = (200*t).totient ∧ k ≠ 200*t ∧ k ≠ 300*t

/-- **H2**: the residual odd `5 · 11 · 101` class, where `11` or `101` is squared. -/
def H2 : Prop := ∀ t : ℕ, 0 < t → ¬ 3 ∣ t → 5 ∣ t → 101 ∣ t → ¬ 2 ∣ t → 11 ∣ t →
  (121 ∣ t ∨ 10201 ∣ t) →
  ∃ k : ℕ, k.totient = (200*t).totient ∧ k ≠ 200*t ∧ k ≠ 300*t

theorem main : H1 → H2 → OMA.R_oeis_a271983_R1_H2_R1.H1 := by
  intro h1 h2 t ht h3
  by_cases h11 : 11 ∣ t
  · by_cases h41 : 41 ∣ t
    · by_cases h121 : 121 ∣ t
      · exact h1 t ht h3 h11 h41 (Or.inl h121)
      · by_cases h1681 : 1681 ∣ t
        · exact h1 t ht h3 h11 h41 (Or.inr h1681)
        · obtain ⟨W, rfl⟩ : ∃ W, t = 451 * W :=
            (by norm_num : Nat.Coprime 11 41).mul_dvd_of_dvd_of_dvd h11 h41
          have hW : 0 < W := by
            rcases Nat.eq_zero_or_pos W with h | h
            · rw [h] at ht; simp at ht
            · exact h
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
            · exact h2 t ht h3 h5 h101 heven h11 (Or.inl h121)
            · by_cases h10201 : 10201 ∣ t
              · exact h2 t ht h3 h5 h101 heven h11 (Or.inr h10201)
              · obtain ⟨W, rfl⟩ : ∃ W, t = 1111 * W :=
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

end OMA.R_oeis_a271983_R1_H2_R1_H1_R3
