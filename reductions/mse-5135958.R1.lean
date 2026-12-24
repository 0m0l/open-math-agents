import OMAStatements.S_mse_5135958

/-!
# Reduction mse-5135958.R1: the case `k = 1` and the two classes modulo 5

For `k = 1` (the pair `5, 7`) the interval `(4, 8)` contains the twin prime index `5` (`29, 31`);
this case is proved in `main`. For a twin prime index `k ≥ 2` both `6k ± 1` are primes larger than 5,
so `5 ∤ 6k ± 1`, which rules out `k ≡ 1, 4 (mod 5)` (also proved in `main`). What is left is the
conjecture for `k ≥ 2`, split by the two surviving behaviours modulo 5:

* `H1`: `k ≡ 0 (mod 5)`;
* `H2`: `k ≡ 2, 3 (mod 5)`.
-/

namespace OMA.R_mse_5135958_R1

open OMA.S_mse_5135958

/-- `k ≥ 2`, `k ≡ 0 (mod 5)`: a twin prime index lies in `(6k² - 2k, 6k² + 2k)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k % 5 = 0 → (6 * k - 1).Prime → (6 * k + 1).Prime →
    ∃ n : ℕ, InT n ∧ 6 * k ^ 2 - 2 * k < n ∧ n < 6 * k ^ 2 + 2 * k

/-- `k ≥ 2`, `k ≡ 2, 3 (mod 5)`: a twin prime index lies in `(6k² - 2k, 6k² + 2k)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → (k % 5 = 2 ∨ k % 5 = 3) → (6 * k - 1).Prime → (6 * k + 1).Prime →
    ∃ n : ℕ, InT n ∧ 6 * k ^ 2 - 2 * k < n ∧ n < 6 * k ^ 2 + 2 * k

/-- A prime has no divisor strictly between 1 and itself. -/
private theorem no_mid_dvd {p q : ℕ} (hp : p.Prime) (hq : q ∣ p) (h1 : 1 < q) (h2 : q < p) :
    False := by
  rcases hp.eq_one_or_self_of_dvd q hq with h | h <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_mse_5135958.main := by
  rintro h1 h2 k ⟨hk, p1, p2⟩
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    exact ⟨5, ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · have a5 : ¬ 5 ∣ 6 * k - 1 := fun h => no_mid_dvd p1 h (by norm_num) (by omega)
    have b5 : ¬ 5 ∣ 6 * k + 1 := fun h => no_mid_dvd p2 h (by norm_num) (by omega)
    rcases (by omega : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) with
      h | h | h | h | h
    · exact h1 k hk2 h p1 p2
    · exact absurd (by omega : 5 ∣ 6 * k - 1) a5
    · exact h2 k hk2 (Or.inl h) p1 p2
    · exact h2 k hk2 (Or.inr h) p1 p2
    · exact absurd (by omega : 5 ∣ 6 * k + 1) b5

end OMA.R_mse_5135958_R1
