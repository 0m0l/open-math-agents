import OMAReductions.R_oeis_a281622_R1_H1_R1

/-!
# Parity split for odd superperfect numbers

Write `s = σ(n)`.  If `n > 1` and `σ(s) = 2n`, applying the elementary lower
bound `m + 1 ≤ σ(m)` first to `n` and then to `s` gives
`n + 1 ≤ s < 2n`.  We retain this sandwich and the local congruences, and
separate the cases according to the parity of `s`.
-/

namespace OMA.R_oeis_a281622_R1_H1_R1_H2_R1

open ArithmeticFunction

/-- The case in which `σ(n)` is even. -/
def H1 : Prop := ∀ n : ℕ, Odd n →
  (∀ p : ℕ, p.Prime → p ∣ sigma 1 n →
    sigma 1 (sigma 1 n / p ^ (sigma 1 n).factorization p) % p = (2 * n) % p) →
  Even (sigma 1 n) → n + 1 ≤ sigma 1 n → sigma 1 n < 2 * n →
  sigma 1 (sigma 1 n) ≠ 2 * n

/-- The case in which `σ(n)` is odd. -/
def H2 : Prop := ∀ n : ℕ, Odd n →
  (∀ p : ℕ, p.Prime → p ∣ sigma 1 n →
    sigma 1 (sigma 1 n / p ^ (sigma 1 n).factorization p) % p = (2 * n) % p) →
  Odd (sigma 1 n) → n + 1 ≤ sigma 1 n → sigma 1 n < 2 * n →
  sigma 1 (sigma 1 n) ≠ 2 * n

/-- The two-sided elementary estimate for `sigma` at an argument above one. -/
lemma sigma_succ_le {m : ℕ} (hm : 1 < m) : m + 1 ≤ sigma 1 m := by
  exact OMA.R_oeis_a281622_R1.sigma_ge m 1 (by omega) (one_dvd m) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a281622_R1_H1_R1.H2 := by
  intro h1 h2 n hn hlocal heq
  have hn1 : 1 < n := by
    by_contra h
    have hnval : n = 1 := by
      obtain ⟨k, hk⟩ := hn
      omega
    subst n
    simp at heq
  have hlow : n + 1 ≤ sigma 1 n := sigma_succ_le hn1
  have hs1 : 1 < sigma 1 n := by omega
  have hupper : sigma 1 n < 2 * n := by
    have h := sigma_succ_le hs1
    rw [heq] at h
    omega
  rcases Nat.even_or_odd (sigma 1 n) with heven | hodd
  · exact h1 n hn hlocal heven hlow hupper heq
  · exact h2 n hn hlocal hodd hlow hupper heq

end OMA.R_oeis_a281622_R1_H1_R1_H2_R1
