-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_mo_412276_R1

/-!
Reduces `mo-412276.R1.H2` (`60 < x`) by certifying the finite window `60 < x ≤ 80` (`H1`) and
stripping the leading fixed parity prefix of `3 ^ x` for `80 < x` (`H2`):
when `x` is even, `T^[3] (3 ^ x) = (3 ^ (x + 1) + 1) / 4`; when `x` is odd,
`T^[2] (3 ^ x) = (3 ^ (x + 1) + 1) / 2`.
-/

namespace OMA.R_mo_412276_R1_H2_R1

open OMA.S_mo_412276 Function

private lemma pow3_odd (x : ℕ) : 3 ^ x % 2 = 1 := by
  induction x with
  | zero => simp
  | succ x ih => rw [pow_succ]; omega

private lemma t_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by
  simp [T, h]

private lemma t_odd {n : ℕ} (h : n % 2 = 1) : T n = 3 * n + 1 := by
  simp [T, show n % 2 ≠ 0 by omega]

private lemma pow9_mod4 (m : ℕ) : (3 ^ 2) ^ m % 4 = 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]; decide

private lemma prefix_even {x : ℕ} (hx : x % 2 = 0) :
    T^[3] (3 ^ x) = (3 ^ (x + 1) + 1) / 4 := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hx
  have hmod4 : (3 ^ (x + 1) + 1) % 4 = 0 := by
    have hpow : 3 ^ (x + 1) = (3 ^ 2) ^ k * 3 := by rw [hk, pow_add, pow_mul, pow_one]
    have h9 := pow9_mod4 k
    rw [hpow]
    omega
  have ho : (3 ^ x) % 2 = 1 := pow3_odd x
  have h1 : T (3 ^ x) = 3 ^ (x + 1) + 1 := by rw [t_odd ho, pow_succ]; ring
  have h2e : (3 ^ (x + 1) + 1) % 2 = 0 := by omega
  have h3e : ((3 ^ (x + 1) + 1) / 2) % 2 = 0 := by omega
  change T (T (T (3 ^ x))) = _
  rw [h1, t_even h2e, t_even h3e, Nat.div_div_eq_div_mul]

private lemma prefix_odd {x : ℕ} (hx : x % 2 = 1) :
    T^[2] (3 ^ x) = (3 ^ (x + 1) + 1) / 2 := by
  have ho : (3 ^ x) % 2 = 1 := pow3_odd x
  have h1 : T (3 ^ x) = 3 ^ (x + 1) + 1 := by rw [t_odd ho, pow_succ]; ring
  have h2e : (3 ^ (x + 1) + 1) % 2 = 0 := by
    have : 3 ^ (x + 1) % 2 = 1 := pow3_odd (x + 1)
    omega
  have _hx := hx
  change T (T (3 ^ x)) = _
  rw [h1, t_even h2e]

def H1 : Prop :=
  ∀ x : ℕ, 60 < x → x ≤ 80 → ∃ j : ℕ, OMA.S_mo_412276.T^[j] (3 ^ x) = 1

def H2 : Prop :=
  ∀ x : ℕ, 80 < x →
    ∃ j : ℕ, OMA.S_mo_412276.T^[j]
      (if x % 2 = 0 then (3 ^ (x + 1) + 1) / 4 else (3 ^ (x + 1) + 1) / 2) = 1

theorem main : H1 → H2 → OMA.R_mo_412276_R1.H2 := by
  intro h1 h2 x hx
  by_cases hx80 : x ≤ 80
  · exact h1 x hx hx80
  · obtain ⟨j, hj⟩ := h2 x (by omega)
    by_cases he : x % 2 = 0
    · rw [if_pos he, ← prefix_even he, ← iterate_add_apply] at hj
      exact ⟨j + 3, hj⟩
    · have ho : x % 2 = 1 := by omega
      rw [if_neg he, ← prefix_odd ho, ← iterate_add_apply] at hj
      exact ⟨j + 2, hj⟩

end OMA.R_mo_412276_R1_H2_R1
