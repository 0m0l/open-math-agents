import OMAStatements.S_mo_142292
import Mathlib

namespace OMA.R_mo_142292_R1

-- Credit: @bigdegenenergy.

/-- The indicated powers realize Fermat numbers, with a congruence for all
prime divisors of the chosen entry, even when that entry is composite. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (((!![5, -18; 1, -4] : Matrix (Fin 2) (Fin 2) ℤ) ^ (2 ^ k - 1)) 0 0 =
      (Nat.fermatNumber k : ℤ)) ∧
    ∀ p : ℕ, p.Prime →
      (p : ℤ) ∣ ((!![5, -18; 1, -4] : Matrix (Fin 2) (Fin 2) ℤ) ^ (2 ^ k - 1)) 0 0 →
      p ≡ 1 [MOD 2 ^ (k + 1)]

/-- Open remainder: there are arbitrarily large indices of Fermat primes. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K, (Nat.fermatNumber k).Prime

theorem firstColumn (n : ℕ) :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![5, -18; 1, -4]
    (A ^ n) 0 0 = 2 * 2 ^ n - (-1) ^ n ∧
      3 * (A ^ n) 1 0 = 2 ^ n - (-1) ^ n := by
  dsimp only
  induction n with
  | zero => norm_num [Matrix.one_apply]
  | succ n ih =>
    obtain ⟨h₀, h₁⟩ := ih
    constructor
    · rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, pow_succ (2 : ℤ), pow_succ (-1 : ℤ)]
      change 5 * ((!![5, -18; 1, -4] : Matrix (Fin 2) (Fin 2) ℤ) ^ n) 0 0 +
        (-18) * ((!![5, -18; 1, -4] : Matrix (Fin 2) (Fin 2) ℤ) ^ n) 1 0 = _
      linear_combination 5 * h₀ - 6 * h₁
    · rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, pow_succ (2 : ℤ), pow_succ (-1 : ℤ)]
      change 3 * (1 * ((!![5, -18; 1, -4] : Matrix (Fin 2) (Fin 2) ℤ) ^ n) 0 0 +
        (-4) * ((!![5, -18; 1, -4] : Matrix (Fin 2) (Fin 2) ℤ) ^ n) 1 0) = _
      linear_combination 3 * h₀ - 4 * h₁

private theorem fermatFactorCongruence (k p : ℕ) (hk : 1 ≤ k) (hp : p.Prime)
    (hd : p ∣ Nat.fermatNumber k) : p ≡ 1 [MOD 2 ^ (k + 1)] := by
  by_cases h : k = 1
  · subst k
    have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
      (by simpa using hd)
    subst p
    decide
  · obtain ⟨t, ht⟩ := Nat.fermat_primeFactors_one_lt k p (by omega) hp hd
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hp.one_lt.le).2
    refine ⟨t * 2, ?_⟩
    rw [ht, Nat.add_sub_cancel, show k + 2 = (k + 1) + 1 by omega, pow_succ]
    ring

/-- The matrix identity and the divisor congruence are unconditional. -/
theorem proveH1 : H1 := by
  intro k hk
  have hpos : 0 < (2 : ℕ) ^ k := by positivity
  have hadd : 2 ^ k - 1 + 1 = (2 : ℕ) ^ k := by omega
  have hodd : Odd ((2 : ℕ) ^ k - 1) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    refine ⟨2 ^ t - 1, ?_⟩
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ t := by positivity
    omega
  have hx := (firstColumn (2 ^ k - 1)).1
  rw [hodd.neg_one_pow, ← pow_succ', hadd, sub_neg_eq_add] at hx
  have hentry :
      ((!![5, -18; 1, -4] : Matrix (Fin 2) (Fin 2) ℤ) ^ (2 ^ k - 1)) 0 0 =
        (Nat.fermatNumber k : ℤ) := by
    simpa only [Nat.fermatNumber, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hx
  refine ⟨hentry, ?_⟩
  intro p hp hd
  rw [hentry] at hd
  exact fermatFactorCongruence k p hk hp (by exact_mod_cast hd)

theorem main : H1 → H2 → type_of% @OMA.S_mo_142292.main := by
  intro h₁ h₂
  refine ⟨2, !![5, -18; 1, -4], 0, 0, 2, by norm_num, ?_⟩
  intro N
  obtain ⟨k, hk, hp⟩ := h₂ (max N 1)
  have hkN : N ≤ k := (le_max_left N 1).trans hk
  have hk1 : 1 ≤ k := (le_max_right N 1).trans hk
  have hn : N ≤ (2 : ℕ) ^ k - 1 := by
    have := k.lt_two_pow_self
    omega
  refine ⟨2 ^ k - 1, hn, ?_⟩
  rw [(h₁ k hk1).1]
  refine ⟨by exact_mod_cast hp.ne_zero, Nat.fermatNumber k, hp, dvd_rfl, ?_⟩
  have hbound : (2 : ℕ) ^ (2 ^ k - 1) ≤ Nat.fermatNumber k :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.sub_le _ _)).trans (Nat.le_succ _)
  exact_mod_cast hbound

end OMA.R_mo_142292_R1
