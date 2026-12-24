import OMAReductions.R_oeis_a336344_R2

/-!
For a fixed denominator k, the two continued-fraction lengths and
coprimality are determined by the numerator modulo k². Any successful
residue test with 2 ≤ k ≤ 71 therefore gives a witness for every
numerator in that residue class in the range of the conjecture.
The two hypotheses ask for larger denominators on the remaining
even and odd numerators, respectively.
-/

namespace OMA.R_oeis_a336344_R2_H2_R1

open OMA.S_oeis_a336344

def H1 : Prop :=
  ∀ n : ℕ, 71 ≤ n → n % 18 ≠ 2 →
    ¬ (n % 108 = 18 ∨ n % 54 = 26 ∨ n % 54 = 12 ∨ n % 54 = 36 ∨
      n % 54 = 6 ∨ n % 108 = 30 ∨ n % 108 = 102) →
    n % 2 = 0 →
    (∀ k : ℕ, 2 ≤ k → k ≤ 71 →
      Nat.gcd (n % (k ^ 2)) k = 1 →
      cfLen ((n % (k ^ 2)) ^ 2) (k ^ 2) ≠ 2 * cfLen (n % (k ^ 2)) k) →
    ∃ k : ℕ, 71 < k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
      cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

def H2 : Prop :=
  ∀ n : ℕ, 71 ≤ n → n % 18 ≠ 2 →
    ¬ (n % 108 = 18 ∨ n % 54 = 26 ∨ n % 54 = 12 ∨ n % 54 = 36 ∨
      n % 54 = 6 ∨ n % 108 = 30 ∨ n % 108 = 102) →
    n % 2 = 1 →
    (∀ k : ℕ, 2 ≤ k → k ≤ 71 →
      Nat.gcd (n % (k ^ 2)) k = 1 →
      cfLen ((n % (k ^ 2)) ^ 2) (k ^ 2) ≠ 2 * cfLen (n % (k ^ 2)) k) →
    ∃ k : ℕ, 71 < k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
      cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

lemma length_of_same_remainder {a b k : ℕ} (h : a % k = b % k) :
    cfLen a k = cfLen b k := by
  cases k <;> simp only [cfLen, h]

lemma lift_residue (n k : ℕ) (hg : Nat.gcd (n % (k ^ 2)) k = 1)
    (hlen : cfLen ((n % (k ^ 2)) ^ 2) (k ^ 2) = 2 * cfLen (n % (k ^ 2)) k) :
    Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have hdiv : k ∣ k ^ 2 := ⟨k, sq k⟩
  have hmod := Nat.mod_mod_of_dvd n hdiv
  have hsquare : n % (k ^ 2) ≡ n [MOD k ^ 2] := by simp [Nat.ModEq]
  have hgcd : Nat.gcd (n % (k ^ 2)) k = Nat.gcd n k := by
    calc
      Nat.gcd (n % (k ^ 2)) k = Nat.gcd ((n % (k ^ 2)) % k) k := by
        rw [Nat.gcd_comm (n % (k ^ 2)) k, Nat.gcd_rec k (n % (k ^ 2))]
      _ = Nat.gcd (n % k) k := by rw [hmod]
      _ = Nat.gcd n k := by rw [Nat.gcd_comm n k, Nat.gcd_rec k n]
  rw [hgcd] at hg
  rw [length_of_same_remainder (hsquare.pow 2), length_of_same_remainder hmod] at hlen
  exact ⟨hg, hlen⟩

theorem main : H1 → H2 → OMA.R_oeis_a336344_R2.H2 := by
  intro evenCase oddCase n hn h18 hfamilies
  by_cases small : ∃ k : ℕ, 2 ≤ k ∧ k ≤ 71 ∧ Nat.gcd (n % (k ^ 2)) k = 1 ∧
      cfLen ((n % (k ^ 2)) ^ 2) (k ^ 2) = 2 * cfLen (n % (k ^ 2)) k
  · obtain ⟨k, hk, hk71, hg, hlen⟩ := small
    exact ⟨k, by omega, hk71.trans hn, lift_residue n k hg hlen⟩
  have noSmall : ∀ k : ℕ, 2 ≤ k → k ≤ 71 →
      Nat.gcd (n % (k ^ 2)) k = 1 →
      cfLen ((n % (k ^ 2)) ^ 2) (k ^ 2) ≠ 2 * cfLen (n % (k ^ 2)) k := by
    intro k hk hk71 hg hlen
    exact small ⟨k, hk, hk71, hg, hlen⟩
  have large : ∃ k : ℕ, 71 < k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
      cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
    by_cases parity : n % 2 = 0
    · exact evenCase n hn h18 hfamilies parity noSmall
    · exact oddCase n hn h18 hfamilies (by omega) noSmall
  obtain ⟨k, hk, hkn, hg, hlen⟩ := large
  exact ⟨k, by omega, hkn, hg, hlen⟩

end OMA.R_oeis_a336344_R2_H2_R1
