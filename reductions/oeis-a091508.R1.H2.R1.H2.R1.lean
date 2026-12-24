import OMAReductions.R_oeis_a091508_R1_H2_R1

/-!
Reduction oeis-a091508.R1.H2.R1.H2.R1.
Credit: @kimihiro64

If 3 does not divide t, both seeds 12t and 2t-5 give 2t after two updates.
This moves the divisible-by-four seeds in the two residue classes 12 and 24
modulo 36 (from 924 on) to a subfamily of the existing odd-seed obligation.
-/

namespace OMA.R_oeis_a091508_R1_H2_R1_H2_R1

open OMA.S_oeis_a091508

private theorem even_first (t : ℕ) : b (12*t) 1 = 6*t := by
  have hg : Nat.gcd 2 (12*t) = 2 := Nat.gcd_eq_left (by omega)
  simp [b, hg]
  omega

private theorem even_second (t : ℕ) : b (12*t) 2 = 2*t := by
  have hg : Nat.gcd 3 (6*t) = 3 := Nat.gcd_eq_left (by omega)
  change (if Nat.gcd 3 (b (12*t) 1) = 1 then b (12*t) 1 + 3
    else b (12*t) 1 / Nat.gcd 3 (b (12*t) 1)) = 2*t
  simp [even_first, hg]
  omega

private theorem odd_first (t : ℕ) (ht : 3 ≤ t) : b (2*t-5) 1 = 2*t-3 := by
  have hg : Nat.gcd 2 (2*t-5) = 1 := Nat.coprime_two_left.mpr (by
    rw [Nat.odd_iff]
    omega)
  simp [b, hg]
  omega

/-- The two different seeds coalesce at the same zero-based index 2. -/
theorem merge_two (t : ℕ) (ht : 3 ≤ t) (hr : t % 3 ≠ 0) :
    b (12*t) 2 = b (2*t-5) 2 := by
  rw [even_second]
  have hg : Nat.gcd 3 (2*t-3) = 1 :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  change 2*t = (if Nat.gcd 3 (b (2*t-5) 1) = 1 then b (2*t-5) 1 + 3
    else b (2*t-5) 1 / Nat.gcd 3 (b (2*t-5) 1))
  simp [odd_first t ht, hg]
  omega

private theorem sync {m n j : ℕ} (hj : 2 ≤ j) (h : b m 2 = b n 2) :
    b m j = b n j := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => simp only [b, ih]

/-- A subfamily of the previously isolated odd-seed problem. -/
def H1 : Prop :=
  ∀ m : ℕ, 149 ≤ m → (m % 6 = 3 ∨ m % 6 = 5) → ∃ j, b m j = 1

/-- The even seeds not removed by the two-update merger. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 4 = 0 →
    (n < 924 ∨ (n % 36 ≠ 12 ∧ n % 36 ≠ 24)) → ∃ j, b n j = 1

theorem main : H1 → H2 → OMA.R_oeis_a091508_R1_H2_R1.H2 := by
  intro h1 h2 n hn h4
  by_cases h : n < 924 ∨ (n % 36 ≠ 12 ∧ n % 36 ≠ 24)
  · exact h2 n hn h4 h
  have ht : 77 ≤ n / 12 := by omega
  have hn12 : 12 * (n / 12) = n := by omega
  have hr : (n / 12) % 3 ≠ 0 := by omega
  let t := n / 12
  have ht' : 77 ≤ t := ht
  have ho : (2*t-5) % 6 = 3 ∨ (2*t-5) % 6 = 5 := by omega
  obtain ⟨j, hj⟩ := h1 (2*t-5) (by omega) ho
  have hj2 : 2 ≤ j := by
    by_contra! hempty
    interval_cases j
    · simp only [b] at hj
      omega
    · rw [odd_first t (by omega)] at hj
      omega
  have hm := merge_two t (by omega) hr
  have hlt := sync hj2 hm
  have he : 12*t = n := hn12
  rw [he, hj] at hlt
  exact ⟨j, hlt⟩

end OMA.R_oeis_a091508_R1_H2_R1_H2_R1
