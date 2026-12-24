import OMAStatements.S_mo_183108

/-!
# Reduction mo-183108.R1: small `n` and the obstruction modulo 5

Write `p = 2n(n-1) + 1`. For `n = 1`, `p = 1` is not prime; for `n = 2`, `p = 5` and
`binomial(4, 2) = 6 ≡ 1 (mod 5)`. Both are proved in `main`. For `n ≥ 3`, `p ≥ 13`, and modulo 5:
`n ≡ 2 (mod 5)` gives `p = 5 (10k² + 6k + 1)` and `n ≡ 4 (mod 5)` gives `p = 5 (10k² + 14k + 5)`
(`n - 1 = 5k + 1`, resp. `5k + 3`), so `p` is not prime; this is also proved in `main`. What is left is
the question for the primes `p ≡ 1 (mod 5)` (`n ≡ 0, 1 (mod 5)`) and `p ≡ 3 (mod 5)` (`n ≡ 3 (mod 5)`):

* `H1`: `n ≥ 3`, `n ≡ 0, 1 (mod 5)`;
* `H2`: `n ≥ 3`, `n ≡ 3 (mod 5)`.
-/

namespace OMA.R_mo_183108_R1

/-- `n ≥ 3`, `n ≡ 0, 1 (mod 5)` (so `p ≡ 1 (mod 5)`). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → (n % 5 = 0 ∨ n % 5 = 1) → (2 * n * (n - 1) + 1).Prime →
    ¬ (Nat.choose (2 * n) n ≡ 2 [MOD 2 * n * (n - 1) + 1])

/-- `n ≥ 3`, `n ≡ 3 (mod 5)` (so `p ≡ 3 (mod 5)`). -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 5 = 3 → (2 * n * (n - 1) + 1).Prime →
    ¬ (Nat.choose (2 * n) n ≡ 2 [MOD 2 * n * (n - 1) + 1])

/-- A prime has no divisor strictly between 1 and itself. -/
private theorem no_mid_dvd {p q : ℕ} (hp : p.Prime) (hq : q ∣ p) (h1 : 1 < q) (h2 : q < p) :
    False := by
  rcases hp.eq_one_or_self_of_dvd q hq with h | h <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_183108.main := by
  intro h1 h2 n hn hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp' : (2 * (m + 1) * m + 1).Prime := by
    have e : m + 1 - 1 = m := by omega
    rw [e] at hp
    exact hp
  rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with h0 | h0 | h2m
  · subst h0
    norm_num at hp'
  · subst h0
    intro h
    unfold Nat.ModEq at h
    norm_num [Nat.choose] at h
  · have big : 12 ≤ 2 * (m + 1) * m := by nlinarith
    have h5 : ¬ 5 ∣ 2 * (m + 1) * m + 1 := fun h =>
      no_mid_dvd hp' h (by norm_num) (by omega)
    rcases (by omega : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4) with
      h | h | h | h | h
    · exact h1 (m + 1) (by omega) (Or.inr (by omega)) hp
    · obtain ⟨k, rfl⟩ : ∃ k, m = 5 * k + 1 := ⟨m / 5, by omega⟩
      exact absurd ⟨10 * k ^ 2 + 6 * k + 1, by ring⟩ h5
    · exact h2 (m + 1) (by omega) (by omega) hp
    · obtain ⟨k, rfl⟩ : ∃ k, m = 5 * k + 3 := ⟨m / 5, by omega⟩
      exact absurd ⟨10 * k ^ 2 + 14 * k + 5, by ring⟩ h5
    · exact h1 (m + 1) (by omega) (Or.inl (by omega)) hp

end OMA.R_mo_183108_R1
