import OMAReductions.R_wpc_four_prime_squares_R1

/-!
# Mod-5 Singular-Series Split of Waring–Goldbach Four Prime Squares (`n ≡ 4 (mod 48)`)

In `wpc-four-prime-squares.R1.H1` (`n % 48 = 4`), the local conditions at `p = 2` (`n ≡ 4 mod 16`)
and `p = 3` (`n ≡ 1 mod 3`) are already fixed. The next prime modulus in the Hardy–Littlewood
singular series is `p = 5` (`lcm(48, 5) = 240`). We establish the mod-5 parity/obstruction
properties (`n % 48 = 4 ∧ 5 ∣ n ↔ n % 240 = 100`, and no three squares of primes `≠ 5` sum to a
multiple of `5`) and split `R1.H1` into:
- `H1`: the `5 ∣ n` residue class `n % 240 = 100`;
- `H2`: the `5 ∤ n` residue classes `n % 48 = 4 ∧ ¬ 5 ∣ n`.
-/

namespace OMA.R_wpc_four_prime_squares_R1_H1_R2

private lemma prime_sq_mod5_of_ne_five {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) :
    p ^ 2 % 5 = 1 ∨ p ^ 2 % 5 = 4 := by
  have hndvd : ¬ 5 ∣ p := by
    intro hdvd
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h5
    · omega
    · exact hp5 h5.symm
  have hmod : p % 5 ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have hlt : p % 5 < 5 := Nat.mod_lt p (by decide)
  have hsq : p ^ 2 % 5 = (p % 5) ^ 2 % 5 := by
    rw [sq, sq, Nat.mul_mod]
  rw [hsq]
  have hr : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  rcases hr with h | h | h | h <;> rw [h] <;> decide

private lemma not_five_dvd_three_prime_sq {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp5 : p ≠ 5) (hq5 : q ≠ 5) (hr5 : r ≠ 5) :
    ¬ 5 ∣ (p ^ 2 + q ^ 2 + r ^ 2) := by
  intro hdvd
  have h0 : (p ^ 2 + q ^ 2 + r ^ 2) % 5 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rcases prime_sq_mod5_of_ne_five hp hp5 with hp' | hp' <;>
    rcases prime_sq_mod5_of_ne_five hq hq5 with hq' | hq' <;>
    rcases prime_sq_mod5_of_ne_five hr hr5 with hr' | hr' <;>
    omega

private lemma mod48_eq_four_split_mod5 (n : ℕ) (h48 : n % 48 = 4) :
    n % 240 = 100 ∨ (n % 48 = 4 ∧ ¬ 5 ∣ n) := by
  by_cases h5 : 5 ∣ n
  · left
    have h0 : n % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
    omega
  · exact Or.inr ⟨h48, h5⟩

/-- The `5 ∣ n` congruence class `n % 240 = 100` for four prime squares. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 240 = 100 →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      n = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

/-- The `5 ∤ n` congruence classes `n % 48 = 4 ∧ ¬ 5 ∣ n` for four prime squares. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 48 = 4 → ¬ 5 ∣ n →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      n = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

theorem main : H1 → H2 → OMA.R_wpc_four_prime_squares_R1.H1 := by
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
  refine ⟨max N₁ N₂, fun n hn h48 => ?_⟩
  rcases mod48_eq_four_split_mod5 n h48 with h240 | ⟨h48', hndvd⟩
  · exact h₁ n (le_trans (le_max_left N₁ N₂) hn) h240
  · exact h₂ n (le_trans (le_max_right N₁ N₂) hn) h48' hndvd

end OMA.R_wpc_four_prime_squares_R1_H1_R2
