import OMAReductions.R_oeis_a271983_R1_H2_R1_H1_R3
import Mathlib

-- Reduction oeis-a271983.R1.H2.R1.H1.R3.H2.R1 of step oeis-a271983.R1.H2.R1.H1.R3.H2
-- Credit: @poyih (reduction written by Claude Code, Anthropic)

/-!
# Reduction `oeis-a271983.R1.H2.R1.H1.R3.H2.R1`

Target (`OMA.R_oeis_a271983_R1_H2_R1_H1_R3.H2`): for odd `t > 0` with `3 ∤ t`, `5 ∣ t`, `101 ∣ t`,
`11 ∣ t` and `121 ∣ t ∨ 10201 ∣ t`, the value `φ (200 t)` has a preimage `k ∉ {200 t, 300 t}`.

## What is proved here

Five sub-classes are closed by explicit preimages, each uniform in the 5-adic valuation:

* `11 ∥ t`: `k = 2000 · (t / 11)`, since `φ(200·11·w) = 10·φ(200 w) = φ(2·5·200 w)` for `11 ∤ w`.
* `101 ∥ t`: `k = 20000 · (t / 101)`, since `φ(200·101·w) = 100·φ(200 w) = φ(2²·5²·200 w)` for `101 ∤ w`.
* `121 ∣ t`, `23 ∤ t`: `k = 2300 · (t / 11)`, since `φ(200·11·w) = 22·φ(100 w) = φ(23·100 w)` for `11 ∣ w`.
* `10201 ∣ t`, `5051 ∤ t` (`5051` is prime, `5050 = 2·5²·101`): `k = 20204 · (t / 101)`, since
  `φ(200·101·w) = 101·2·5·5·φ(4 w) = 5050·φ(4 w) = φ(5051·4 w)` for `101 ∣ w`, `5 ∣ w`.
* `1681 ∣ t`, `83 ∤ t`: `k = 8300 · (t / 41)`, since `φ(200·41·w) = 82·φ(100 w) = φ(83·100 w)` for `41 ∣ w`.

## What is left

`121 · 10201 · 23 · 5051 ∣ t`, split by whether `1681 ∣ t` (then also `83 ∣ t`).

Checked numerically (`sympy.totient`, `scripts/r33_a271983_h2_check.py`): 21,524 odd `t` in the
target class, all witnesses correct, 0 failures.
-/

namespace OMA.R_oeis_a271983_R1_H2_R1_H1_R3_H2_R1

/-- `11 ∥ t`: the preimage `2000 · (t / 11)`. -/
theorem case_eleven {w : ℕ} (hw0 : 0 < w) (hw : ¬ 11 ∣ w) :
    ∃ k : ℕ, k.totient = (200 * (11 * w)).totient ∧ k ≠ 200 * (11 * w) ∧
      k ≠ 300 * (11 * w) := by
  have h11w : ¬ 11 ∣ 200 * w := Nat.Prime.not_dvd_mul (by norm_num : Nat.Prime 11) (by decide) hw
  have left : (200 * (11 * w)).totient = 10 * (200 * w).totient := by
    rw [show 200 * (11 * w) = 11 * (200 * w) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) h11w] <;> norm_num
  have right : (2000 * w).totient = 10 * (200 * w).totient := by
    rw [show 2000 * w = 2 * (1000 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 1000) w),
      show 1000 * w = 5 * (200 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 200) w)] <;> ring
  have heq : (2000 * w).totient = (200 * (11 * w)).totient := by
    rw [left, right]
  have hne1 : 2000 * w ≠ 200 * (11 * w) := by omega
  have hne2 : 2000 * w ≠ 300 * (11 * w) := by omega
  exact ⟨2000 * w, heq, hne1, hne2⟩

/-- `101 ∥ t`: the preimage `20000 · (t / 101)`. -/
theorem case_hundredone {w : ℕ} (hw0 : 0 < w) (hw : ¬ 101 ∣ w) :
    ∃ k : ℕ, k.totient = (200 * (101 * w)).totient ∧ k ≠ 200 * (101 * w) ∧
      k ≠ 300 * (101 * w) := by
  have h101w : ¬ 101 ∣ 200 * w := Nat.Prime.not_dvd_mul (by norm_num : Nat.Prime 101) (by decide) hw
  have left : (200 * (101 * w)).totient = 100 * (200 * w).totient := by
    rw [show 200 * (101 * w) = 101 * (200 * w) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 101) h101w] <;> norm_num
  have right : (20000 * w).totient = 100 * (200 * w).totient := by
    rw [show 20000 * w = 2 * (10000 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 10000) w),
      show 10000 * w = 2 * (5000 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 5000) w),
      show 5000 * w = 5 * (1000 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 1000) w),
      show 1000 * w = 5 * (200 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 200) w)] <;> ring
  have heq : (20000 * w).totient = (200 * (101 * w)).totient := by
    rw [left, right]
  have hne1 : 20000 * w ≠ 200 * (101 * w) := by omega
  have hne2 : 20000 * w ≠ 300 * (101 * w) := by omega
  exact ⟨20000 * w, heq, hne1, hne2⟩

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

/-- `10201 ∣ t`, `5 ∣ t`, `5051 ∤ t`: the preimage `20204 · (t / 101)`. -/
theorem case_fivethousandfiftyone {w : ℕ} (hw0 : 0 < w) (h101 : 101 ∣ w) (h5 : 5 ∣ w)
    (h5051 : ¬ 5051 ∣ w) :
    ∃ k : ℕ, k.totient = (200 * (101 * w)).totient ∧ k ≠ 200 * (101 * w) ∧
      k ≠ 300 * (101 * w) := by
  have h5051w : ¬ 5051 ∣ 4 * w :=
    Nat.Prime.not_dvd_mul (by norm_num : Nat.Prime 5051) (by decide) h5051
  have left : (200 * (101 * w)).totient = 5050 * (4 * w).totient := by
    rw [show 200 * (101 * w) = 101 * (200 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 101) (dvd_mul_of_dvd_right h101 200),
      show 200 * w = 2 * (100 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 100) w),
      show 100 * w = 5 * (20 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 20) w),
      show 20 * w = 5 * (4 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_right h5 4)] <;> ring
  have right : (20204 * w).totient = 5050 * (4 * w).totient := by
    rw [show 20204 * w = 5051 * (4 * w) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5051) h5051w] <;> norm_num
  have heq : (20204 * w).totient = (200 * (101 * w)).totient := by
    rw [left, right]
  have hne1 : 20204 * w ≠ 200 * (101 * w) := by omega
  have hne2 : 20204 * w ≠ 300 * (101 * w) := by omega
  exact ⟨20204 * w, heq, hne1, hne2⟩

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

/-- The residual class without `41²`. -/
def H1 : Prop := ∀ t : ℕ, 0 < t → ¬ 3 ∣ t → 5 ∣ t → ¬ 2 ∣ t → 121 ∣ t → 10201 ∣ t → 23 ∣ t →
    5051 ∣ t → ¬ 1681 ∣ t →
    ∃ k : ℕ, k.totient = (200 * t).totient ∧ k ≠ 200 * t ∧ k ≠ 300 * t

/-- The residual class with `41² · 83`. -/
def H2 : Prop := ∀ t : ℕ, 0 < t → ¬ 3 ∣ t → 5 ∣ t → ¬ 2 ∣ t → 121 ∣ t → 10201 ∣ t → 23 ∣ t →
    5051 ∣ t → 1681 ∣ t → 83 ∣ t →
    ∃ k : ℕ, k.totient = (200 * t).totient ∧ k ≠ 200 * t ∧ k ≠ 300 * t

/-! ### Arithmetic helpers

Each fact `main` needs about the cofactor `w` is proved here in a one-hypothesis context, so
`main` itself runs no `omega` over the many divisibility hypotheses of its case split. -/

/-- `0 < 11 w` gives `0 < w`. -/
theorem pos_of_eleven_mul {w : ℕ} (h : 0 < 11 * w) : 0 < w := by omega

/-- `0 < 41 w` gives `0 < w`. -/
theorem pos_of_fortyone_mul {w : ℕ} (h : 0 < 41 * w) : 0 < w := by omega

/-- `0 < 101 w` gives `0 < w`. -/
theorem pos_of_hundredone_mul {w : ℕ} (h : 0 < 101 * w) : 0 < w := by omega

/-- `11² ∣ 11 w` gives `11 ∣ w`. -/
theorem eleven_dvd_of_sq {w : ℕ} (h : 121 ∣ 11 * w) : 11 ∣ w := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by omega⟩

/-- `41² ∣ 41 w` gives `41 ∣ w`. -/
theorem fortyone_dvd_of_sq {w : ℕ} (h : 1681 ∣ 41 * w) : 41 ∣ w := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by omega⟩

/-- `101² ∣ 101 w` gives `101 ∣ w`. -/
theorem hundredone_dvd_of_sq {w : ℕ} (h : 10201 ∣ 101 * w) : 101 ∣ w := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by omega⟩

/-- `5 ∣ 101 w` gives `5 ∣ w`. -/
theorem five_dvd_of_hundredone_mul {w : ℕ} (h : 5 ∣ 101 * w) : 5 ∣ w := by omega

set_option maxHeartbeats 20000000 in
theorem main : H1 → H2 → OMA.R_oeis_a271983_R1_H2_R1_H1_R3.H2 := by
  intro g1 g2 t ht h3 h5 h101 h2 h11 _hsq
  by_cases h121 : 121 ∣ t
  · by_cases h10201 : 10201 ∣ t
    · by_cases h23 : 23 ∣ t
      · by_cases h5051 : 5051 ∣ t
        · by_cases h1681 : 1681 ∣ t
          · by_cases h83 : 83 ∣ t
            · exact g2 t ht h3 h5 h2 h121 h10201 h23 h5051 h1681 h83
            · -- `1681 ∣ t`, `83 ∤ t`
              obtain ⟨w, rfl⟩ : 41 ∣ t := dvd_trans (by norm_num : (41 : ℕ) ∣ 1681) h1681
              have hw0 : 0 < w := pos_of_fortyone_mul ht
              have hw41 : 41 ∣ w := fortyone_dvd_of_sq h1681
              have hw83 : ¬ 83 ∣ w := fun hd => h83 (dvd_mul_of_dvd_right hd 41)
              exact case_eightythree hw0 hw41 hw83
          · exact g1 t ht h3 h5 h2 h121 h10201 h23 h5051 h1681
        · -- `10201 ∣ t`, `5051 ∤ t`
          obtain ⟨w, rfl⟩ := h101
          have hw0 : 0 < w := pos_of_hundredone_mul ht
          have hw5 : 5 ∣ w := five_dvd_of_hundredone_mul h5
          have hw101 : 101 ∣ w := hundredone_dvd_of_sq h10201
          have hw5051 : ¬ 5051 ∣ w := fun hd => h5051 (dvd_mul_of_dvd_right hd 101)
          exact case_fivethousandfiftyone hw0 hw101 hw5 hw5051
      · -- `121 ∣ t`, `23 ∤ t`
        obtain ⟨w, rfl⟩ := h11
        have hw0 : 0 < w := pos_of_eleven_mul ht
        have hw11 : 11 ∣ w := eleven_dvd_of_sq h121
        have hw23 : ¬ 23 ∣ w := fun hd => h23 (dvd_mul_of_dvd_right hd 11)
        exact case_twentythree hw0 hw11 hw23
    · -- `101 ∥ t`
      obtain ⟨w, rfl⟩ := h101
      have hw0 : 0 < w := pos_of_hundredone_mul ht
      have hw : ¬ 101 ∣ w := by
        rintro ⟨v, rfl⟩
        exact h10201 ⟨v, by ring⟩
      exact case_hundredone hw0 hw
  · -- `11 ∥ t`
    obtain ⟨w, rfl⟩ := h11
    have hw0 : 0 < w := pos_of_eleven_mul ht
    have hw : ¬ 11 ∣ w := by
      rintro ⟨v, rfl⟩
      exact h121 ⟨v, by ring⟩
    exact case_eleven hw0 hw

end OMA.R_oeis_a271983_R1_H2_R1_H1_R3_H2_R1
