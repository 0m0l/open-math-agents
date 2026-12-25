import OMAReductions.R_oeis_a020665_R1_H1_R1
import Mathlib

-- Credit: @pankajarm
-- Parent reduction by @Value-DD (#126231), A020665 statement by @bear20252026.
-- https://oeis.org/A020665

/-- Keeping the constant and linear terms makes the extra factor of ten explicit. -/
private lemma decimalLift (a m : ℕ) (hm : 0 < m) (hd : 10 ∣ m) (ha : a % m = 1) :
    a ^ 10 % (m * 10) = 1 := by
  have expand (z k : ℕ) : ∃ q : ℕ, (z + 1) ^ k = 1 + k * z + z ^ 2 * q := by
    induction k with
    | zero => exact ⟨0, by ring⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨k + q * (z + 1), ?_⟩
      rw [pow_succ, hq]
      ring
  obtain ⟨t, ht⟩ := hd
  obtain ⟨u, hu⟩ : ∃ u, a = m * u + 1 := by
    refine ⟨a / m, ?_⟩
    have h := Nat.div_add_mod a m
    rw [ha] at h
    exact h.symm
  obtain ⟨q, hq⟩ := expand (m * u) 10
  have h : a ^ 10 = 1 + (m * 10) * (u + t * u ^ 2 * q) := by
    rw [hu, hq, ht]
    ring
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < m * 10)]

theorem OMA.solution : OMA.R_oeis_a020665_R1_H1_R1.H3 := by
  intro n h2 h5 d
  induction d with
  | zero =>
    change n ^ 20 % 100 = 1
    have tab : ∀ i : Fin 100, i.val % 2 = 1 → i.val % 5 ≠ 0 → i.val ^ 20 % 100 = 1 := by
      decide +kernel
    rw [Nat.pow_mod]
    exact tab ⟨n % 100, by omega⟩ (by change n % 100 % 2 = 1; omega)
      (by change n % 100 % 5 ≠ 0; omega)
  | succ d ih =>
    rw [show 20 * 10 ^ (d + 1) = (20 * 10 ^ d) * 10 by rw [pow_succ, mul_assoc],
      pow_mul, show d + 1 + 2 = d + 2 + 1 by omega, pow_succ 10 (d + 2)]
    exact decimalLift _ _ (by positivity) (dvd_pow_self 10 (by omega)) ih
