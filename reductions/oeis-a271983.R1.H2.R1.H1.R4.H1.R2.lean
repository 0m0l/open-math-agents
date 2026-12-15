import OMAReductions.R_oeis_a271983_R1_H2_R1_H1_R4
import Mathlib

-- Reduction oeis-a271983.R1.H2.R1.H1.R4.H1.R2 of step oeis-a271983.R1.H2.R1.H1.R4.H1
-- Credit: @poyih (reduction written by Claude Code, Anthropic)

/-!
# Reduction `oeis-a271983.R1.H2.R1.H1.R4.H1.R2`

Target (`OMA.R_oeis_a271983_R1_H2_R1_H1_R4.H1`): for `t > 0` with `3 ∤ t`, `11 ∣ t`, `41 ∣ t`,
`121 ∣ t` and `1681 ∣ t`, the value `φ (200 t)` has a preimage `k ∉ {200 t, 300 t}`.

This is a strictly stronger version of the reduction `R4.H1.R1` (same author): it closes every
class that `R4.H1.R1` closes, and in addition the classes where one of the primes
`23, 83, 47, 167, 101, 5051` divides `t` exactly once, or where a squared prime `p` forces the
next prime `2p + 1` (resp. `5051`).

## Two moves, both uniform in the 2-adic and 5-adic valuations

* **Up-move** (`p² ∣ t`, `q ∤ t`, `q` prime, `q - 1 = 2p`): with `t = p w` (so `p ∣ w`),
  `k = 100 q w`, since `φ(200 p w) = p·φ(200 w) = 2p·φ(100 w) = φ(q·100 w)`.
  Used for `(p, q) = (11, 23), (41, 83), (23, 47), (83, 167)`; for `(101, 5051)` the same idea
  with `5050 = 2·5²·101` and `5 ∣ t` (`k = 20204 w`).
* **Down-move** (`q ∥ t`, every prime of `q - 1` divides `200 t / q`): with `t = q w`
  (so `q ∤ w`), `k = 200 w (q - 1)`, since `φ(200 q w) = (q - 1)·φ(200 w) = φ((q - 1)·200 w)`.
  Used for `q = 23, 83, 47, 167` (`q - 1 = 2p` with `p ∣ w`), `q = 101` (`q - 1 = 2²·5²`) and
  `q = 5051` (`q - 1 = 2·5²·101` with `101 ∣ w`).

Together with the parent's `exchange_202` (`5 ∣ t`, `101 ∤ t`, `k = 202 t`), the case tree closes:
`23 ∤ t`, `83 ∤ t`, `23 ∥ t`, `83 ∥ t`, `529 ∣ t ∧ 47 ∤ t`, `47 ∥ t`, `6889 ∣ t ∧ 167 ∤ t`,
`167 ∥ t`, `5 ∣ t ∧ 101 ∤ t`, `101 ∥ t`, `10201 ∣ t ∧ 5051 ∤ t` (with `5 ∣ t`), `5051 ∥ t`.

## What is left

`121 · 1681 · 23² · 83² · 47² · 167² ∣ t`, split by `5 ∤ t` (H1) and
`5 · 101² · 5051² ∣ t` (H2).

Checked numerically (`sympy.totient`): 300 random `t` per closed case (12 cases), 0 failures.
-/

namespace OMA.R_oeis_a271983_R1_H2_R1_H1_R4_H1_R2

/-! ### Up-moves (a squared prime `p` and a new prime `q = 2p + 1`) -/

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

/-- `529 ∣ t`, `47 ∤ t`: the preimage `4700 · (t / 23)`. -/
theorem case_fortyseven {w : ℕ} (hw0 : 0 < w) (h23 : 23 ∣ w) (h47 : ¬ 47 ∣ w) :
    ∃ k : ℕ, k.totient = (200 * (23 * w)).totient ∧ k ≠ 200 * (23 * w) ∧
      k ≠ 300 * (23 * w) := by
  have h47w : ¬ 47 ∣ 100 * w := Nat.Prime.not_dvd_mul (by norm_num : Nat.Prime 47) (by decide) h47
  have left : (200 * (23 * w)).totient = 46 * (100 * w).totient := by
    rw [show 200 * (23 * w) = 23 * (200 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 23) (dvd_mul_of_dvd_right h23 200),
      show 200 * w = 2 * (100 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 100) w)] <;> ring
  have right : (4700 * w).totient = 46 * (100 * w).totient := by
    rw [show 4700 * w = 47 * (100 * w) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 47) h47w] <;> norm_num
  have heq : (4700 * w).totient = (200 * (23 * w)).totient := by
    rw [left, right]
  have hne1 : 4700 * w ≠ 200 * (23 * w) := by omega
  have hne2 : 4700 * w ≠ 300 * (23 * w) := by omega
  exact ⟨4700 * w, heq, hne1, hne2⟩

/-- `6889 ∣ t`, `167 ∤ t`: the preimage `16700 · (t / 83)`. -/
theorem case_onesixtyseven {w : ℕ} (hw0 : 0 < w) (h83 : 83 ∣ w) (h167 : ¬ 167 ∣ w) :
    ∃ k : ℕ, k.totient = (200 * (83 * w)).totient ∧ k ≠ 200 * (83 * w) ∧
      k ≠ 300 * (83 * w) := by
  have h167w : ¬ 167 ∣ 100 * w :=
    Nat.Prime.not_dvd_mul (by norm_num : Nat.Prime 167) (by decide) h167
  have left : (200 * (83 * w)).totient = 166 * (100 * w).totient := by
    rw [show 200 * (83 * w) = 83 * (200 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 83) (dvd_mul_of_dvd_right h83 200),
      show 200 * w = 2 * (100 * w) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 100) w)] <;> ring
  have right : (16700 * w).totient = 166 * (100 * w).totient := by
    rw [show 16700 * w = 167 * (100 * w) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 167) h167w] <;> norm_num
  have heq : (16700 * w).totient = (200 * (83 * w)).totient := by
    rw [left, right]
  have hne1 : 16700 * w ≠ 200 * (83 * w) := by omega
  have hne2 : 16700 * w ≠ 300 * (83 * w) := by omega
  exact ⟨16700 * w, heq, hne1, hne2⟩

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

/-! ### Down-moves (a prime `q` dividing `t` exactly once) -/

/-- `23 ∥ t` with `11 ∣ t`: the preimage `4400 · (t / 23)` (`22 = 2 · 11`). -/
theorem case_par23 {w : ℕ} (hw0 : 0 < w) (h11 : 11 ∣ w) (h23 : ¬ 23 ∣ w) :
    ∃ k : ℕ, k.totient = (200 * (23 * w)).totient ∧ k ≠ 200 * (23 * w) ∧
      k ≠ 300 * (23 * w) := by
  have h23w : ¬ 23 ∣ 200 * w := Nat.Prime.not_dvd_mul (by norm_num : Nat.Prime 23) (by decide) h23
  have left : (200 * (23 * w)).totient = 22 * (200 * w).totient := by
    rw [show 200 * (23 * w) = 23 * (200 * w) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 23) h23w] <;> norm_num
  have right : (4400 * w).totient = 22 * (200 * w).totient := by
    rw [show 4400 * w = 11 * (2 * (200 * w)) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 11)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h11 200) 2),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 200) w)] <;> ring
  have heq : (4400 * w).totient = (200 * (23 * w)).totient := by
    rw [left, right]
  have hne1 : 4400 * w ≠ 200 * (23 * w) := by omega
  have hne2 : 4400 * w ≠ 300 * (23 * w) := by omega
  exact ⟨4400 * w, heq, hne1, hne2⟩

/-- `83 ∥ t` with `41 ∣ t`: the preimage `16400 · (t / 83)` (`82 = 2 · 41`). -/
theorem case_par83 {w : ℕ} (hw0 : 0 < w) (h41 : 41 ∣ w) (h83 : ¬ 83 ∣ w) :
    ∃ k : ℕ, k.totient = (200 * (83 * w)).totient ∧ k ≠ 200 * (83 * w) ∧
      k ≠ 300 * (83 * w) := by
  have h83w : ¬ 83 ∣ 200 * w := Nat.Prime.not_dvd_mul (by norm_num : Nat.Prime 83) (by decide) h83
  have left : (200 * (83 * w)).totient = 82 * (200 * w).totient := by
    rw [show 200 * (83 * w) = 83 * (200 * w) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 83) h83w] <;> norm_num
  have right : (16400 * w).totient = 82 * (200 * w).totient := by
    rw [show 16400 * w = 41 * (2 * (200 * w)) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 41)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h41 200) 2),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 200) w)] <;> ring
  have heq : (16400 * w).totient = (200 * (83 * w)).totient := by
    rw [left, right]
  have hne1 : 16400 * w ≠ 200 * (83 * w) := by omega
  have hne2 : 16400 * w ≠ 300 * (83 * w) := by omega
  exact ⟨16400 * w, heq, hne1, hne2⟩

/-- `47 ∥ t` with `23 ∣ t`: the preimage `9200 · (t / 47)` (`46 = 2 · 23`). -/
theorem case_par47 {w : ℕ} (hw0 : 0 < w) (h23 : 23 ∣ w) (h47 : ¬ 47 ∣ w) :
    ∃ k : ℕ, k.totient = (200 * (47 * w)).totient ∧ k ≠ 200 * (47 * w) ∧
      k ≠ 300 * (47 * w) := by
  have h47w : ¬ 47 ∣ 200 * w := Nat.Prime.not_dvd_mul (by norm_num : Nat.Prime 47) (by decide) h47
  have left : (200 * (47 * w)).totient = 46 * (200 * w).totient := by
    rw [show 200 * (47 * w) = 47 * (200 * w) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 47) h47w] <;> norm_num
  have right : (9200 * w).totient = 46 * (200 * w).totient := by
    rw [show 9200 * w = 23 * (2 * (200 * w)) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 23)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h23 200) 2),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 200) w)] <;> ring
  have heq : (9200 * w).totient = (200 * (47 * w)).totient := by
    rw [left, right]
  have hne1 : 9200 * w ≠ 200 * (47 * w) := by omega
  have hne2 : 9200 * w ≠ 300 * (47 * w) := by omega
  exact ⟨9200 * w, heq, hne1, hne2⟩

/-- `167 ∥ t` with `83 ∣ t`: the preimage `33200 · (t / 167)` (`166 = 2 · 83`). -/
theorem case_par167 {w : ℕ} (hw0 : 0 < w) (h83 : 83 ∣ w) (h167 : ¬ 167 ∣ w) :
    ∃ k : ℕ, k.totient = (200 * (167 * w)).totient ∧ k ≠ 200 * (167 * w) ∧
      k ≠ 300 * (167 * w) := by
  have h167w : ¬ 167 ∣ 200 * w :=
    Nat.Prime.not_dvd_mul (by norm_num : Nat.Prime 167) (by decide) h167
  have left : (200 * (167 * w)).totient = 166 * (200 * w).totient := by
    rw [show 200 * (167 * w) = 167 * (200 * w) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 167) h167w] <;> norm_num
  have right : (33200 * w).totient = 166 * (200 * w).totient := by
    rw [show 33200 * w = 83 * (2 * (200 * w)) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 83)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h83 200) 2),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 200) w)] <;> ring
  have heq : (33200 * w).totient = (200 * (167 * w)).totient := by
    rw [left, right]
  have hne1 : 33200 * w ≠ 200 * (167 * w) := by omega
  have hne2 : 33200 * w ≠ 300 * (167 * w) := by omega
  exact ⟨33200 * w, heq, hne1, hne2⟩

/-- `101 ∥ t`: the preimage `20000 · (t / 101)` (`100 = 2² · 5²`). -/
theorem case_par101 {w : ℕ} (hw0 : 0 < w) (h101 : ¬ 101 ∣ w) :
    ∃ k : ℕ, k.totient = (200 * (101 * w)).totient ∧ k ≠ 200 * (101 * w) ∧
      k ≠ 300 * (101 * w) := by
  have h101w : ¬ 101 ∣ 200 * w :=
    Nat.Prime.not_dvd_mul (by norm_num : Nat.Prime 101) (by decide) h101
  have left : (200 * (101 * w)).totient = 100 * (200 * w).totient := by
    rw [show 200 * (101 * w) = 101 * (200 * w) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 101) h101w] <;> norm_num
  have right : (20000 * w).totient = 100 * (200 * w).totient := by
    rw [show 20000 * w = 2 * (2 * (5 * (5 * (200 * w)))) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_right 2 (5 * (5 * (200 * w)))),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 200) w) 5) 5),
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_right 5 (200 * w)),
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 200) w)] <;> ring
  have heq : (20000 * w).totient = (200 * (101 * w)).totient := by
    rw [left, right]
  have hne1 : 20000 * w ≠ 200 * (101 * w) := by omega
  have hne2 : 20000 * w ≠ 300 * (101 * w) := by omega
  exact ⟨20000 * w, heq, hne1, hne2⟩

/-- `5051 ∥ t` with `101 ∣ t`: the preimage `1010000 · (t / 5051)` (`5050 = 2 · 5² · 101`). -/
theorem case_par5051 {w : ℕ} (hw0 : 0 < w) (h101 : 101 ∣ w) (h5051 : ¬ 5051 ∣ w) :
    ∃ k : ℕ, k.totient = (200 * (5051 * w)).totient ∧ k ≠ 200 * (5051 * w) ∧
      k ≠ 300 * (5051 * w) := by
  have h5051w : ¬ 5051 ∣ 200 * w :=
    Nat.Prime.not_dvd_mul (by norm_num : Nat.Prime 5051) (by decide) h5051
  have left : (200 * (5051 * w)).totient = 5050 * (200 * w).totient := by
    rw [show 200 * (5051 * w) = 5051 * (200 * w) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5051) h5051w] <;> norm_num
  have right : (1010000 * w).totient = 5050 * (200 * w).totient := by
    rw [show 1010000 * w = 101 * (2 * (5 * (5 * (200 * w)))) by omega,
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 101)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_right h101 200) 5) 5) 2),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 200) w) 5) 5),
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_right 5 (200 * w)),
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 5)
        (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 200) w)] <;> ring
  have heq : (1010000 * w).totient = (200 * (5051 * w)).totient := by
    rw [left, right]
  have hne1 : 1010000 * w ≠ 200 * (5051 * w) := by omega
  have hne2 : 1010000 * w ≠ 300 * (5051 * w) := by omega
  exact ⟨1010000 * w, heq, hne1, hne2⟩

/-- `121 · 1681 · 23² · 83² · 47² · 167² ∣ t`, `5 ∤ t`. -/
def H1 : Prop := ∀ t : ℕ, 0 < t → ¬ 3 ∣ t → 121 ∣ t → 1681 ∣ t → 529 ∣ t → 6889 ∣ t →
    2209 ∣ t → 27889 ∣ t → ¬ 5 ∣ t →
    ∃ k : ℕ, k.totient = (200 * t).totient ∧ k ≠ 200 * t ∧ k ≠ 300 * t

/-- `121 · 1681 · 23² · 83² · 47² · 167² ∣ t`, `5 ∣ t`, `101² ∣ t` and `5051² ∣ t`. -/
def H2 : Prop := ∀ t : ℕ, 0 < t → ¬ 3 ∣ t → 121 ∣ t → 1681 ∣ t → 529 ∣ t → 6889 ∣ t →
    2209 ∣ t → 27889 ∣ t → 5 ∣ t → 10201 ∣ t → 25512601 ∣ t →
    ∃ k : ℕ, k.totient = (200 * t).totient ∧ k ≠ 200 * t ∧ k ≠ 300 * t

/-! ### Arithmetic helpers

Each fact `main` needs about the cofactor `w` is proved here in a one-hypothesis context, so
`main` itself runs no `omega` over the many divisibility hypotheses of its case split. -/

/-- `0 < 11 w` gives `0 < w`. -/
theorem pos_of_eleven_mul {w : ℕ} (h : 0 < 11 * w) : 0 < w := by omega

/-- `0 < 41 w` gives `0 < w`. -/
theorem pos_of_fortyone_mul {w : ℕ} (h : 0 < 41 * w) : 0 < w := by omega

/-- `0 < 23 w` gives `0 < w`. -/
theorem pos_of_twentythree_mul {w : ℕ} (h : 0 < 23 * w) : 0 < w := by omega

/-- `0 < 83 w` gives `0 < w`. -/
theorem pos_of_eightythree_mul {w : ℕ} (h : 0 < 83 * w) : 0 < w := by omega

/-- `0 < 47 w` gives `0 < w`. -/
theorem pos_of_fortyseven_mul {w : ℕ} (h : 0 < 47 * w) : 0 < w := by omega

/-- `0 < 167 w` gives `0 < w`. -/
theorem pos_of_onesixtyseven_mul {w : ℕ} (h : 0 < 167 * w) : 0 < w := by omega

/-- `0 < 101 w` gives `0 < w`. -/
theorem pos_of_hundredone_mul {w : ℕ} (h : 0 < 101 * w) : 0 < w := by omega

/-- `0 < 5051 w` gives `0 < w`. -/
theorem pos_of_fivethousandfiftyone_mul {w : ℕ} (h : 0 < 5051 * w) : 0 < w := by omega

/-- `11² ∣ 11 w` gives `11 ∣ w`. -/
theorem eleven_dvd_of_sq {w : ℕ} (h : 121 ∣ 11 * w) : 11 ∣ w := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by omega⟩

/-- `41² ∣ 41 w` gives `41 ∣ w`. -/
theorem fortyone_dvd_of_sq {w : ℕ} (h : 1681 ∣ 41 * w) : 41 ∣ w := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by omega⟩

/-- `23² ∣ 23 w` gives `23 ∣ w`. -/
theorem twentythree_dvd_of_sq {w : ℕ} (h : 529 ∣ 23 * w) : 23 ∣ w := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by omega⟩

/-- `83² ∣ 83 w` gives `83 ∣ w`. -/
theorem eightythree_dvd_of_sq {w : ℕ} (h : 6889 ∣ 83 * w) : 83 ∣ w := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by omega⟩

/-- `101² ∣ 101 w` gives `101 ∣ w`. -/
theorem hundredone_dvd_of_sq {w : ℕ} (h : 10201 ∣ 101 * w) : 101 ∣ w := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by omega⟩

/-- `23² ∤ 23 w` gives `23 ∤ w`. -/
theorem twentythree_not_dvd_of_not_sq {w : ℕ} (h : ¬ 529 ∣ 23 * w) : ¬ 23 ∣ w := by
  rintro ⟨v, hv⟩
  exact h ⟨v, by omega⟩

/-- `83² ∤ 83 w` gives `83 ∤ w`. -/
theorem eightythree_not_dvd_of_not_sq {w : ℕ} (h : ¬ 6889 ∣ 83 * w) : ¬ 83 ∣ w := by
  rintro ⟨v, hv⟩
  exact h ⟨v, by omega⟩

/-- `47² ∤ 47 w` gives `47 ∤ w`. -/
theorem fortyseven_not_dvd_of_not_sq {w : ℕ} (h : ¬ 2209 ∣ 47 * w) : ¬ 47 ∣ w := by
  rintro ⟨v, hv⟩
  exact h ⟨v, by omega⟩

/-- `167² ∤ 167 w` gives `167 ∤ w`. -/
theorem onesixtyseven_not_dvd_of_not_sq {w : ℕ} (h : ¬ 27889 ∣ 167 * w) : ¬ 167 ∣ w := by
  rintro ⟨v, hv⟩
  exact h ⟨v, by omega⟩

/-- `101² ∤ 101 w` gives `101 ∤ w`. -/
theorem hundredone_not_dvd_of_not_sq {w : ℕ} (h : ¬ 10201 ∣ 101 * w) : ¬ 101 ∣ w := by
  rintro ⟨v, hv⟩
  exact h ⟨v, by omega⟩

/-- `5051² ∤ 5051 w` gives `5051 ∤ w`. -/
theorem fivethousandfiftyone_not_dvd_of_not_sq {w : ℕ} (h : ¬ 25512601 ∣ 5051 * w) :
    ¬ 5051 ∣ w := by
  rintro ⟨v, hv⟩
  exact h ⟨v, by omega⟩

/-- `11 ∣ 23 w` gives `11 ∣ w`. -/
theorem eleven_dvd_of_twentythree_mul {w : ℕ} (h : 11 ∣ 23 * w) : 11 ∣ w := by omega

/-- `41 ∣ 83 w` gives `41 ∣ w`. -/
theorem fortyone_dvd_of_eightythree_mul {w : ℕ} (h : 41 ∣ 83 * w) : 41 ∣ w := by omega

/-- `23 ∣ 47 w` gives `23 ∣ w`. -/
theorem twentythree_dvd_of_fortyseven_mul {w : ℕ} (h : 23 ∣ 47 * w) : 23 ∣ w := by omega

/-- `83 ∣ 167 w` gives `83 ∣ w`. -/
theorem eightythree_dvd_of_onesixtyseven_mul {w : ℕ} (h : 83 ∣ 167 * w) : 83 ∣ w := by omega

/-- `5 ∣ 101 w` gives `5 ∣ w`. -/
theorem five_dvd_of_hundredone_mul {w : ℕ} (h : 5 ∣ 101 * w) : 5 ∣ w := by omega

/-- `101 ∣ 5051 w` gives `101 ∣ w`. -/
theorem hundredone_dvd_of_fivethousandfiftyone_mul {w : ℕ} (h : 101 ∣ 5051 * w) : 101 ∣ w := by
  omega

set_option maxHeartbeats 20000000 in
theorem main : H1 → H2 → OMA.R_oeis_a271983_R1_H2_R1_H1_R4.H1 := by
  intro h1 h2 t ht h3 h11 h41 h121 h1681
  by_cases h23 : 23 ∣ t
  · by_cases h83 : 83 ∣ t
    · by_cases h529 : 529 ∣ t
      · by_cases h6889 : 6889 ∣ t
        · by_cases h47 : 47 ∣ t
          · by_cases h2209 : 2209 ∣ t
            · by_cases h167 : 167 ∣ t
              · by_cases h27889 : 27889 ∣ t
                · by_cases h5 : 5 ∣ t
                  · by_cases h101 : 101 ∣ t
                    · by_cases h10201 : 10201 ∣ t
                      · by_cases h5051 : 5051 ∣ t
                        · by_cases h5051sq : 25512601 ∣ t
                          · exact h2 t ht h3 h121 h1681 h529 h6889 h2209 h27889 h5 h10201 h5051sq
                          · -- `5051 ∥ t`
                            obtain ⟨w, rfl⟩ := h5051
                            have hw0 : 0 < w := pos_of_fivethousandfiftyone_mul ht
                            have hw5051 : ¬ 5051 ∣ w := fivethousandfiftyone_not_dvd_of_not_sq h5051sq
                            have hw101 : 101 ∣ w := hundredone_dvd_of_fivethousandfiftyone_mul h101
                            exact case_par5051 hw0 hw101 hw5051
                        · -- `10201 ∣ t`, `5 ∣ t`, `5051 ∤ t`
                          obtain ⟨w, rfl⟩ := h101
                          have hw0 : 0 < w := pos_of_hundredone_mul ht
                          have hw5 : 5 ∣ w := five_dvd_of_hundredone_mul h5
                          have hw101 : 101 ∣ w := hundredone_dvd_of_sq h10201
                          have hw5051 : ¬ 5051 ∣ w := fun hd => h5051 (dvd_mul_of_dvd_right hd 101)
                          exact case_fivethousandfiftyone hw0 hw101 hw5 hw5051
                      · -- `101 ∥ t`
                        obtain ⟨w, rfl⟩ := h101
                        have hw0 : 0 < w := pos_of_hundredone_mul ht
                        have hw101 : ¬ 101 ∣ w := hundredone_not_dvd_of_not_sq h10201
                        exact case_par101 hw0 hw101
                    · exact ⟨202 * t, OMA.R_oeis_a271983_R1_H2_R1_H1_R4.exchange_202 h5 h101,
                        OMA.R_oeis_a271983_R1_H2_R1_H1_R4.ne_of_pos (by norm_num) ht,
                        OMA.R_oeis_a271983_R1_H2_R1_H1_R4.ne_of_pos (by norm_num) ht⟩
                  · exact h1 t ht h3 h121 h1681 h529 h6889 h2209 h27889 h5
                · -- `167 ∥ t`
                  obtain ⟨w, rfl⟩ := h167
                  have hw0 : 0 < w := pos_of_onesixtyseven_mul ht
                  have hw167 : ¬ 167 ∣ w := onesixtyseven_not_dvd_of_not_sq h27889
                  have hw83 : 83 ∣ w := eightythree_dvd_of_onesixtyseven_mul h83
                  exact case_par167 hw0 hw83 hw167
              · -- `6889 ∣ t`, `167 ∤ t`
                obtain ⟨w, rfl⟩ := h83
                have hw0 : 0 < w := pos_of_eightythree_mul ht
                have hw83 : 83 ∣ w := eightythree_dvd_of_sq h6889
                have hw167 : ¬ 167 ∣ w := fun hd => h167 (dvd_mul_of_dvd_right hd 83)
                exact case_onesixtyseven hw0 hw83 hw167
            · -- `47 ∥ t`
              obtain ⟨w, rfl⟩ := h47
              have hw0 : 0 < w := pos_of_fortyseven_mul ht
              have hw47 : ¬ 47 ∣ w := fortyseven_not_dvd_of_not_sq h2209
              have hw23 : 23 ∣ w := twentythree_dvd_of_fortyseven_mul h23
              exact case_par47 hw0 hw23 hw47
          · -- `529 ∣ t`, `47 ∤ t`
            obtain ⟨w, rfl⟩ := h23
            have hw0 : 0 < w := pos_of_twentythree_mul ht
            have hw23 : 23 ∣ w := twentythree_dvd_of_sq h529
            have hw47 : ¬ 47 ∣ w := fun hd => h47 (dvd_mul_of_dvd_right hd 23)
            exact case_fortyseven hw0 hw23 hw47
        · -- `83 ∥ t`
          obtain ⟨w, rfl⟩ := h83
          have hw0 : 0 < w := pos_of_eightythree_mul ht
          have hw83 : ¬ 83 ∣ w := eightythree_not_dvd_of_not_sq h6889
          have hw41 : 41 ∣ w := fortyone_dvd_of_eightythree_mul h41
          exact case_par83 hw0 hw41 hw83
      · -- `23 ∥ t`
        obtain ⟨w, rfl⟩ := h23
        have hw0 : 0 < w := pos_of_twentythree_mul ht
        have hw23 : ¬ 23 ∣ w := twentythree_not_dvd_of_not_sq h529
        have hw11 : 11 ∣ w := eleven_dvd_of_twentythree_mul h11
        exact case_par23 hw0 hw11 hw23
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

end OMA.R_oeis_a271983_R1_H2_R1_H1_R4_H1_R2
