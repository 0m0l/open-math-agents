import OMAReductions.R_Kurepa_kurepa_conjecture_variants_prime_R1

-- Reduction Kurepa.kurepa_conjecture.variants.prime.R1.H2.R3 of step Kurepa.kurepa_conjecture.variants.prime.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R3


open Kurepa

/-- One gcd at the end of the initial interval. -/
def H1 : Prop := Nat.gcd (1048576).factorial (left_factorial 1048576) = 2

/-- A size estimate at dyadic endpoints, allowing nontrivial common factors. -/
def H2 : Prop := ∀ k : ℕ, 20 ≤ k →
    Nat.gcd (2^(k+1)).factorial (left_factorial (2^(k+1))) ≤ 2^k

lemma step (n : ℕ) : left_factorial (n+1) = left_factorial n + n.factorial := by
  simp [left_factorial, Finset.sum_range_succ]

lemma divides {n N : ℕ} (hn : 0 < n) (hle : n ≤ N) (hd : left_factorial n % n = 0) :
    n ∣ Nat.gcd N.factorial (left_factorial N) := by
  apply Nat.dvd_gcd (Nat.dvd_factorial hn hle)
  induction N, hle using Nat.le_induction with
  | base => exact Nat.dvd_of_mod_eq_zero hd
  | succ m hm ih => rw [step]; exact dvd_add ih (Nat.dvd_factorial hn hm)

-- A counterexample divides the gcd at every subsequent endpoint. At the
-- first endpoint above it, this contradicts the half-size upper bound.
lemma exclude (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 2 < n)
    (k : ℕ) (hk : 20 ≤ k) (hb : n ≤ 2^k) : left_factorial n % n ≠ 0 := by
  intro hd
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show 2^20 = (1048576 : ℕ) by rfl] at hb
    have d := divides (by omega) hb hd
    unfold H1 at h₁
    rw [h₁] at d
    exact hn.not_ge (Nat.le_of_dvd (by decide) d)
  | succ k hk ih =>
    have d := divides (by omega) hb hd
    have pos := Nat.gcd_pos_of_pos_left (left_factorial (2^(k+1))) (Nat.factorial_pos (2^(k+1)))
    exact ih ((Nat.le_of_dvd pos d).trans (h₂ k hk))

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1.H2 := by
  intro h₁ h₂ p hp _
  exact exclude h₁ h₂ p (by omega) p (by omega) (Nat.lt_two_pow_self).le

end OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R3
