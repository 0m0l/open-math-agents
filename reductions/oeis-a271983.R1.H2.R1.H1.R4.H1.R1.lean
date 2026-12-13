import OMAReductions.R_oeis_a271983_R1_H2_R1_H1_R4
import Mathlib

-- Reduction oeis-a271983.R1.H2.R1.H1.R4.H1.R1 of step oeis-a271983.R1.H2.R1.H1.R4.H1
-- Credit: @poyih (reduction written by Claude Code, Anthropic)

/-!
# Reduction `oeis-a271983.R1.H2.R1.H1.R4.H1.R1`

Target (`OMA.R_oeis_a271983_R1_H2_R1_H1_R4.H1`): for `t > 0` with `3 ∤ t`, `11 ∣ t`, `41 ∣ t`,
`121 ∣ t` and `1681 ∣ t`, the value `φ (200 t)` has a preimage `k ∉ {200 t, 300 t}`.

## What is proved here

Three sub-classes are closed by explicit preimages, each uniform in the 2-adic and 5-adic
valuations (no case split on them):

* `23 ∤ t`: with `t = 11 w` (so `11 ∣ w`), take `k = 2300 w`:
  `φ(200·11·w) = 11·φ(200 w) = 22·φ(100 w)` and `φ(2300 w) = φ(23·100 w) = 22·φ(100 w)`.
* `83 ∤ t`: with `t = 41 w` (so `41 ∣ w`), take `k = 8300 w`:
  `φ(200·41·w) = 41·φ(200 w) = 82·φ(100 w)` and `φ(8300 w) = φ(83·100 w) = 82·φ(100 w)`.
* `5 ∣ t` and `101 ∤ t`: `k = 202 t` (the parent's `exchange_202`).

The case lemmas, the residual hypotheses and the case tree are those of the reduction
`oeis-a271983.R1.H2.R1.H1.R3.H1.R1` (same author), restricted to its branch where both `11` and
`41` are squared, which is exactly this target.

## What is left

`121 · 1681 · 23 · 83 ∣ t`, split by the 5-adic data that `exchange_202` cannot handle
(`5 ∤ t`, resp. `5 · 101 ∣ t`).

Checked numerically (`sympy.totient`): the `23` / `83` witnesses on 3,837 / 3,950 random
`t = 2^a 5^c · 121 (resp. 1681) · e · s`, 0 failures.
-/

namespace OMA.R_oeis_a271983_R1_H2_R1_H1_R4_H1_R1

/-- `121 ∣ t`, `23 ∤ t`: the preimage `2300 · (t / 11)`. -/
theorem case_twentythree {w : ℕ} (hw0 : 0 < w) (h11 : 11 ∣ w) (h23 : ¬ 23 ∣ w) :
    ∃ k : ℕ, k.totient = (200 * (11 * w)).totient ∧ k ≠ 200 * (11 * w) ∧
      k ≠ 300 * (11 * w) := by
  have h23w : ¬ 23 ∣ 100 * w := Nat.Prime.not_dvd_mul (by norm_num : Nat.Prime 23) (by decide) h23
  have left : (200 * (11 * w)).totient = 22 * (100 * w).totient := by
    rw [show 200 * (11 * w) = 11 * (200 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 11) (dvd_mul_of_dvd_right h11 200),
      show 200 * w = 2 * (100 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 100) w)] <;> ring
  have right : (2300 * w).totient = 22 * (100 * w).totient := by
    rw [show 2300 * w = 23 * (100 * w) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 23) h23w] <;> norm_num
  have heq : (2300 * w).totient = (200 * (11 * w)).totient := by
    rw [left, right]
  have hne1 : 2300 * w ≠ 200 * (11 * w) := by omega
  have hne2 : 2300 * w ≠ 300 * (11 * w) := by omega
  exact ⟨2300 * w, heq, hne1, hne2⟩

/-- `1681 ∣ t`, `83 ∤ t`: the preimage `8300 · (t / 41)`. -/
theorem case_eightythree {w : ℕ} (hw0 : 0 < w) (h41 : 41 ∣ w) (h83 : ¬ 83 ∣ w) :
    ∃ k : ℕ, k.totient = (200 * (41 * w)).totient ∧ k ≠ 200 * (41 * w) ∧
      k ≠ 300 * (41 * w) := by
  have h83w : ¬ 83 ∣ 100 * w := Nat.Prime.not_dvd_mul (by norm_num : Nat.Prime 83) (by decide) h83
  have left : (200 * (41 * w)).totient = 82 * (100 * w).totient := by
    rw [show 200 * (41 * w) = 41 * (200 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 41) (dvd_mul_of_dvd_right h41 200),
      show 200 * w = 2 * (100 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 100) w)] <;> ring
  have right : (8300 * w).totient = 82 * (100 * w).totient := by
    rw [show 8300 * w = 83 * (100 * w) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 83) h83w] <;> norm_num
  have heq : (8300 * w).totient = (200 * (41 * w)).totient := by
    rw [left, right]
  have hne1 : 8300 * w ≠ 200 * (41 * w) := by omega
  have hne2 : 8300 * w ≠ 300 * (41 * w) := by omega
  exact ⟨8300 * w, heq, hne1, hne2⟩

/-- Both `11` and `41` squared, `23 · 83 ∣ t`, `5 ∤ t`. -/
def H1 : Prop := ∀ t : ℕ, 0 < t → ¬ 3 ∣ t → 121 ∣ t → 1681 ∣ t → 23 ∣ t → 83 ∣ t → ¬ 5 ∣ t →
    ∃ k : ℕ, k.totient = (200 * t).totient ∧ k ≠ 200 * t ∧ k ≠ 300 * t

/-- Both `11` and `41` squared, `23 · 83 ∣ t`, `5 ∣ t` and `101 ∣ t`. -/
def H2 : Prop := ∀ t : ℕ, 0 < t → ¬ 3 ∣ t → 121 ∣ t → 1681 ∣ t → 23 ∣ t → 83 ∣ t → 5 ∣ t →
    101 ∣ t →
    ∃ k : ℕ, k.totient = (200 * t).totient ∧ k ≠ 200 * t ∧ k ≠ 300 * t

/-! ### Arithmetic helpers

Each fact `main` needs about the cofactor `w` is proved here in a one-hypothesis context, so
`main` itself runs no `omega` over the many divisibility hypotheses of its case split. -/

/-- `0 < 11 w` gives `0 < w`. -/
theorem pos_of_eleven_mul {w : ℕ} (h : 0 < 11 * w) : 0 < w := by omega

/-- `0 < 41 w` gives `0 < w`. -/
theorem pos_of_fortyone_mul {w : ℕ} (h : 0 < 41 * w) : 0 < w := by omega

/-- `11² ∣ 11 w` gives `11 ∣ w`. -/
theorem eleven_dvd_of_sq {w : ℕ} (h : 121 ∣ 11 * w) : 11 ∣ w := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by omega⟩

/-- `41² ∣ 41 w` gives `41 ∣ w`. -/
theorem fortyone_dvd_of_sq {w : ℕ} (h : 1681 ∣ 41 * w) : 41 ∣ w := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by omega⟩

set_option maxHeartbeats 20000000 in
theorem main : H1 → H2 → OMA.R_oeis_a271983_R1_H2_R1_H1_R4.H1 := by
  intro h1 h2 t ht h3 h11 h41 h121 h1681
  by_cases h23 : 23 ∣ t
  · by_cases h83 : 83 ∣ t
    · by_cases h5 : 5 ∣ t
      · by_cases h101 : 101 ∣ t
        · exact h2 t ht h3 h121 h1681 h23 h83 h5 h101
        · exact ⟨202 * t, OMA.R_oeis_a271983_R1_H2_R1_H1_R4.exchange_202 h5 h101,
            OMA.R_oeis_a271983_R1_H2_R1_H1_R4.ne_of_pos (by norm_num) ht,
            OMA.R_oeis_a271983_R1_H2_R1_H1_R4.ne_of_pos (by norm_num) ht⟩
      · exact h1 t ht h3 h121 h1681 h23 h83 h5
    · -- `1681 ∣ t`, `83 ∤ t`
      obtain ⟨w, rfl⟩ := h41
      have hw0 : 0 < w := pos_of_fortyone_mul ht
      have hw41 : 41 ∣ w := fortyone_dvd_of_sq h1681
      have hw83 : ¬ 83 ∣ w := fun hd => h83 (dvd_mul_of_dvd_right hd 41)
      exact case_eightythree hw0 hw41 hw83
  · -- `121 ∣ t`, `23 ∤ t`
    obtain ⟨w, rfl⟩ := h11
    have hw0 : 0 < w := pos_of_eleven_mul ht
    have hw11 : 11 ∣ w := eleven_dvd_of_sq h121
    have hw23 : ¬ 23 ∣ w := fun hd => h23 (dvd_mul_of_dvd_right hd 11)
    exact case_twentythree hw0 hw11 hw23

end OMA.R_oeis_a271983_R1_H2_R1_H1_R4_H1_R1
