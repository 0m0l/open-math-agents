import OMAReductions.R_oeis_a271983_R1_H2_R1
import Mathlib

/-!
# Reduction `oeis-a271983.R1.H2.R1.H2.R1`

Target of the parent step (worker sw-1sf.7.3, 2026-12-07):

`H2 := ∀ a b : ℕ, a < b → 36 ∣ a → 36 ∣ b → a.totient = b.totient →
    ∃ k : ℕ, k.totient = a.totient ∧ k ≠ a ∧ k ≠ b`

(no totient value has exactly two preimages among the multiples of `36`).

## What is proved here

Method adapted from `reductions/oeis-a271983.R1.H2.R1.H1.R1.lean` (open pull request, filed
2026-12-07): a third preimage is exhibited as `k = q * (b / d)` for a prime `q` with
`q - 1 = d = 2^i * 3^j`, under the coprimality `q ∤ b` and the divisibility
`2^(i+1) * 3^(j+1) ∣ b`.  The identity `φ k = φ b` is proved as `φ(q * x) = (q-1) * φ x` on one
side and as a peeling chain `φ(2^a * 3^c * x) = (q-1) * φ x` on the other, both with the same
anchor `x = b / d`.

Since `36 = 4 * 9` gives `v₂ b ≥ 2` and `v₃ b ≥ 2` for every multiple of `36`, the available
multipliers are `q = 7` (always), `q = 5, 13` (when `8 ∣ b`), `q = 19` (when `27 ∣ b`) and
`q = 37` (when `8 * 27 ∣ b`):

* `q = 5,  d = 4,  k = 5 * (b/4)`,   needs `8 ∣ b`,   `5 ∤ b`;
* `q = 7,  d = 6,  k = 7 * (b/6)`,   needs `36 ∣ b`,  `7 ∤ b`;
* `q = 13, d = 12, k = 13 * (b/12)`, needs `72 ∣ b`,  `13 ∤ b`;
* `q = 19, d = 18, k = 19 * (b/18)`, needs `108 ∣ b`, `19 ∤ b`;
* `q = 37, d = 36, k = 37 * (b/36)`, needs `216 ∣ b`, `37 ∤ b`.

`k > b` because `q > d`, so this preimage is never `a` (as `a < b`) nor `b`; the only real
condition is `q ∤ b`.  Case analysis on `8 ∣ b` and `27 ∣ b` therefore leaves exactly four
residual classes, each a strict subfamily of the parent statement.

## Residual classes left to the parent step

* `H1`: `8 ∣ b`, `27 ∣ b`, `5 * 7 * 13 * 19 * 37 ∣ b` (all five multipliers blocked);
* `H2`: `8 ∣ b`, `¬ 27 ∣ b`, `5 * 7 * 13 ∣ b` (only `5, 7, 13` available);
* `H3`: `¬ 8 ∣ b`, `27 ∣ b`, `7 * 19 ∣ b` (only `7, 19` available);
* `H4`: `¬ 8 ∣ b`, `¬ 27 ∣ b`, `7 ∣ b` (only `7` available; forces `v₂ b = v₃ b = 2`).
-/

namespace OMA.R_oeis_a271983_R1_H2_R1_H2_R1

open OMA.R_oeis_a271983_R1_H2_R1

/-- `d ∣ b` and `0 < b` give `b < q * (b / d)` for `d < q`. -/
theorem self_lt_mul_div {d q b : ℕ} (hd : d ∣ b) (hdq : d < q) (hb : 0 < b) :
    b < q * (b / d) := by
  have h1 : d * (b / d) = b := Nat.mul_div_cancel' hd
  have h2 : 0 < b / d := by
    rcases Nat.eq_zero_or_pos (b / d) with h | h
    · rw [h, mul_zero] at h1
      omega
    · exact h
  calc b = d * (b / d) := h1.symm
    _ < q * (b / d) := Nat.mul_lt_mul_of_pos_right hdq h2

/-- Turn a totient identity `φ(q * (b/d)) = φ b` into a third preimage of `φ a = φ b`. -/
theorem exists_third {a b d q : ℕ} (hab : a < b) (hd : d ∣ b) (hdq : d < q) (hb : 0 < b)
    (hφ : a.totient = b.totient) (hex : (q * (b / d)).totient = b.totient) :
    ∃ k : ℕ, k.totient = a.totient ∧ k ≠ a ∧ k ≠ b := by
  have hbk : b < q * (b / d) := self_lt_mul_div hd hdq hb
  refine ⟨q * (b / d), ?_, ?_, ?_⟩
  · rw [hφ]
    exact hex
  · omega
  · omega

/-- `φ(5 * (b/4)) = φ b` for `8 ∣ b` and `5 ∤ b`. -/
theorem exchange_five {b : ℕ} (h8 : 8 ∣ b) (h5 : ¬ 5 ∣ b) :
    (5 * (b / 4)).totient = b.totient := by
  obtain ⟨k, rfl⟩ := h8
  have hb : (8 * k) / 4 = 2 * k := by omega
  have h5' : ¬ 5 ∣ 2 * k := fun h =>
    h5 (by rw [show 8 * k = 2 * k * 4 by ring]; exact h.mul_right 4)
  rw [hb, Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) h5',
    show 8 * k = 2 * (4 * k) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two
      (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 4) k),
    show 4 * k = 2 * (2 * k) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 k)]
  ring

/-- `φ(7 * (b/6)) = φ b` for `36 ∣ b` and `7 ∤ b`. -/
theorem exchange_seven {b : ℕ} (h36 : 36 ∣ b) (h7 : ¬ 7 ∣ b) :
    (7 * (b / 6)).totient = b.totient := by
  obtain ⟨k, rfl⟩ := h36
  have hb : (36 * k) / 6 = 6 * k := by omega
  have h7' : ¬ 7 ∣ 6 * k := fun h =>
    h7 (by rw [show 36 * k = 6 * k * 6 by ring]; exact h.mul_right 6)
  rw [hb, Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) h7',
    show 36 * k = 3 * (12 * k) by ring,
    Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 3)
      (dvd_mul_of_dvd_left (by norm_num : (3 : ℕ) ∣ 12) k),
    show 12 * k = 2 * (6 * k) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two
      (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 6) k)]
  ring

/-- `φ(13 * (b/12)) = φ b` for `72 ∣ b` and `13 ∤ b`. -/
theorem exchange_thirteen {b : ℕ} (h72 : 72 ∣ b) (h13 : ¬ 13 ∣ b) :
    (13 * (b / 12)).totient = b.totient := by
  obtain ⟨k, rfl⟩ := h72
  have hb : (72 * k) / 12 = 6 * k := by omega
  have h13' : ¬ 13 ∣ 6 * k := fun h =>
    h13 (by rw [show 72 * k = 6 * k * 12 by ring]; exact h.mul_right 12)
  rw [hb, Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) h13',
    show 72 * k = 2 * (36 * k) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two
      (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 36) k),
    show 36 * k = 3 * (12 * k) by ring,
    Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 3)
      (dvd_mul_of_dvd_left (by norm_num : (3 : ℕ) ∣ 12) k),
    show 12 * k = 2 * (6 * k) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two
      (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 6) k)]
  ring

/-- `φ(19 * (b/18)) = φ b` for `108 ∣ b` and `19 ∤ b`. -/
theorem exchange_nineteen {b : ℕ} (h108 : 108 ∣ b) (h19 : ¬ 19 ∣ b) :
    (19 * (b / 18)).totient = b.totient := by
  obtain ⟨k, rfl⟩ := h108
  have hb : (108 * k) / 18 = 6 * k := by omega
  have h19' : ¬ 19 ∣ 6 * k := fun h =>
    h19 (by rw [show 108 * k = 6 * k * 18 by ring]; exact h.mul_right 18)
  rw [hb, Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 19) h19',
    show 108 * k = 2 * (54 * k) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two
      (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 54) k),
    show 54 * k = 3 * (18 * k) by ring,
    Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 3)
      (dvd_mul_of_dvd_left (by norm_num : (3 : ℕ) ∣ 18) k),
    show 18 * k = 3 * (6 * k) by ring,
    Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 3)
      (dvd_mul_of_dvd_left (by norm_num : (3 : ℕ) ∣ 6) k)]
  ring

/-- `φ(37 * (b/36)) = φ b` for `216 ∣ b` and `37 ∤ b`. -/
theorem exchange_thirty_seven {b : ℕ} (h216 : 216 ∣ b) (h37 : ¬ 37 ∣ b) :
    (37 * (b / 36)).totient = b.totient := by
  obtain ⟨k, rfl⟩ := h216
  have hb : (216 * k) / 36 = 6 * k := by omega
  have h37' : ¬ 37 ∣ 6 * k := fun h =>
    h37 (by rw [show 216 * k = 6 * k * 36 by ring]; exact h.mul_right 36)
  rw [hb, Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 37) h37',
    show 216 * k = 2 * (108 * k) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two
      (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 108) k),
    show 108 * k = 2 * (54 * k) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two
      (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 54) k),
    show 54 * k = 3 * (18 * k) by ring,
    Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 3)
      (dvd_mul_of_dvd_left (by norm_num : (3 : ℕ) ∣ 18) k),
    show 18 * k = 3 * (6 * k) by ring,
    Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 3)
      (dvd_mul_of_dvd_left (by norm_num : (3 : ℕ) ∣ 6) k)]
  ring

/-- **H1**: the parent step holds on the class where every available multiplier divides `b`. -/
def H1 : Prop := ∀ a b : ℕ, a < b → 36 ∣ a → 36 ∣ b → a.totient = b.totient →
  8 ∣ b → 27 ∣ b → 5 ∣ b → 7 ∣ b → 13 ∣ b → 19 ∣ b → 37 ∣ b →
  ∃ k : ℕ, k.totient = a.totient ∧ k ≠ a ∧ k ≠ b

/-- **H2**: the parent step holds when `v₃ b = 2` and `5, 7, 13` all divide `b`. -/
def H2 : Prop := ∀ a b : ℕ, a < b → 36 ∣ a → 36 ∣ b → a.totient = b.totient →
  8 ∣ b → ¬ 27 ∣ b → 5 ∣ b → 7 ∣ b → 13 ∣ b →
  ∃ k : ℕ, k.totient = a.totient ∧ k ≠ a ∧ k ≠ b

/-- **H3**: the parent step holds when `v₂ b = 2` and `7, 19` both divide `b`. -/
def H3 : Prop := ∀ a b : ℕ, a < b → 36 ∣ a → 36 ∣ b → a.totient = b.totient →
  ¬ 8 ∣ b → 27 ∣ b → 7 ∣ b → 19 ∣ b →
  ∃ k : ℕ, k.totient = a.totient ∧ k ≠ a ∧ k ≠ b

/-- **H4**: the parent step holds when `v₂ b = 2`, `v₃ b = 2` and `7 ∣ b`. -/
def H4 : Prop := ∀ a b : ℕ, a < b → 36 ∣ a → 36 ∣ b → a.totient = b.totient →
  ¬ 8 ∣ b → ¬ 27 ∣ b → 7 ∣ b →
  ∃ k : ℕ, k.totient = a.totient ∧ k ≠ a ∧ k ≠ b

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a271983_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 a b hab h36a h36b hφ
  have h4b : 4 ∣ b := dvd_trans (by norm_num : (4 : ℕ) ∣ 36) h36b
  have h6b : 6 ∣ b := dvd_trans (by norm_num : (6 : ℕ) ∣ 36) h36b
  have h9b : 9 ∣ b := dvd_trans (by norm_num : (9 : ℕ) ∣ 36) h36b
  have hbpos : 0 < b := by omega
  by_cases h8 : 8 ∣ b
  · have h72 : 72 ∣ b := by
      have h := Nat.lcm_dvd h8 h9b
      rwa [show Nat.lcm 8 9 = 72 by decide] at h
    by_cases h27 : 27 ∣ b
    · have h108 : 108 ∣ b := by
        have h := Nat.lcm_dvd h4b h27
        rwa [show Nat.lcm 4 27 = 108 by decide] at h
      have h216 : 216 ∣ b := by
        have h := Nat.lcm_dvd h8 h27
        rwa [show Nat.lcm 8 27 = 216 by decide] at h
      by_cases h5 : 5 ∣ b
      · by_cases h7 : 7 ∣ b
        · by_cases h13 : 13 ∣ b
          · by_cases h19 : 19 ∣ b
            · by_cases h37 : 37 ∣ b
              · exact h1 a b hab h36a h36b hφ h8 h27 h5 h7 h13 h19 h37
              · exact exists_third hab (dvd_trans (by norm_num : (36:ℕ) ∣ 216) h216) (by norm_num) hbpos hφ
                  (exchange_thirty_seven h216 h37)
            · exact exists_third hab (dvd_trans (by norm_num : (18:ℕ) ∣ 108) h108) (by norm_num) hbpos hφ
                (exchange_nineteen h108 h19)
          · exact exists_third hab (dvd_trans (by norm_num : (12:ℕ) ∣ 72) h72) (by norm_num) hbpos hφ
              (exchange_thirteen h72 h13)
        · exact exists_third hab h6b (by norm_num) hbpos hφ (exchange_seven h36b h7)
      · exact exists_third hab h4b (by norm_num) hbpos hφ (exchange_five h8 h5)
    · -- `v₃ b = 2`: only `5, 7, 13` are available
      by_cases h5 : 5 ∣ b
      · by_cases h7 : 7 ∣ b
        · by_cases h13 : 13 ∣ b
          · exact h2 a b hab h36a h36b hφ h8 h27 h5 h7 h13
          · exact exists_third hab (dvd_trans (by norm_num : (12:ℕ) ∣ 72) h72) (by norm_num) hbpos hφ
              (exchange_thirteen h72 h13)
        · exact exists_third hab h6b (by norm_num) hbpos hφ (exchange_seven h36b h7)
      · exact exists_third hab h4b (by norm_num) hbpos hφ (exchange_five h8 h5)
  · by_cases h27 : 27 ∣ b
    · -- `v₂ b = 2`: only `7, 19` are available
      have h108 : 108 ∣ b := by
        have h := Nat.lcm_dvd h4b h27
        rwa [show Nat.lcm 4 27 = 108 by decide] at h
      by_cases h7 : 7 ∣ b
      · by_cases h19 : 19 ∣ b
        · exact h3 a b hab h36a h36b hφ h8 h27 h7 h19
        · exact exists_third hab (dvd_trans (by norm_num : (18:ℕ) ∣ 108) h108) (by norm_num) hbpos hφ
            (exchange_nineteen h108 h19)
      · exact exists_third hab h6b (by norm_num) hbpos hφ (exchange_seven h36b h7)
    · -- `v₂ b = 2` and `v₃ b = 2`: only `7` is available
      by_cases h7 : 7 ∣ b
      · exact h4 a b hab h36a h36b hφ h8 h27 h7
      · exact exists_third hab h6b (by norm_num) hbpos hφ (exchange_seven h36b h7)

end OMA.R_oeis_a271983_R1_H2_R1_H2_R1
