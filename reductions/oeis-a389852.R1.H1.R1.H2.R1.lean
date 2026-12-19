import OMAReductions.R_oeis_a389852_R1_H1_R1

/-!
Reduction oeis-a389852.R1.H1.R1.H2.R1 of step oeis-a389852.R1.H1.R1.H2
(cube-free odd n > 1000 with 3 ∣ n).

Eliminates 100% of odd multiples of 9 > 1000 (the entire class n ≡ 9 mod 18, which is 25% of
this branch) via the degree-2/3 polynomial identity:
  n = 18*s + 27:
    d = s^3 + 7*s^2 + 17*s + 15, x = s^2 + 6*s + 7,
    y = 2*s^2 + 9*s + 11, z = s^3 + 7*s^2 + 17*s + 12.
Also eliminates four additional linear congruence families (with negative initial offsets
shifted above 1000): n ≡ 117 mod 1092, n ≡ 2349 mod 3174, n ≡ 567 mod 3738, and
n ≡ 3171 mod 3738, and splits the remaining odd classes into n ≡ 3 mod 18 (H1) and
n ≡ 15 mod 18 (H2).
-/

namespace OMA.R_oeis_a389852_R1_H1_R1_H2_R1

open OMA.R_oeis_a389852_R1_H1_R1

/-- Remaining odd cube-free multiples of 3 with n ≡ 3 (mod 18). -/
def H1 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 18 = 3 →
    n % 312 ≠ 243 → n % 492 ≠ 189 → n % 492 ≠ 303 → n % 1092 ≠ 975 →
    n % 1092 ≠ 117 → n % 3174 ≠ 825 → n % 3174 ≠ 2349 → n % 3738 ≠ 567 →
    n % 3738 ≠ 3171 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

/-- Remaining odd cube-free multiples of 3 with n ≡ 15 (mod 18). -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 18 = 15 →
    n % 312 ≠ 243 → n % 492 ≠ 189 → n % 492 ≠ 303 → n % 1092 ≠ 975 →
    n % 1092 ≠ 117 → n % 3174 ≠ 825 → n % 3174 ≠ 2349 → n % 3738 ≠ 567 →
    n % 3738 ≠ 3171 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a389852_R1_H1_R1.H2 := by
  intro h1 h2 n hn hcf h3 hpar _ _ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hloc
  by_cases hm9 : n % 18 = 9
  · obtain ⟨s, rfl⟩ : ∃ s, n = 18 * s + 27 := ⟨(n - 27) / 18, by omega⟩
    exact ⟨s ^ 3 + 7 * s ^ 2 + 17 * s + 15, s ^ 2 + 6 * s + 7,
      2 * s ^ 2 + 9 * s + 11, s ^ 3 + 7 * s ^ 2 + 17 * s + 12,
      by positivity, by positivity, by positivity, by positivity, by ring⟩
  by_cases d1 : n % 1092 = 117
  · obtain ⟨s, rfl⟩ : ∃ s, n = 1092 * s + 1209 := ⟨(n - 1209) / 1092, by omega⟩
    exact ⟨20 * s + 23, 7 * s + 10, 14 * s + 12, 17 * s + 22,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases d2 : n % 3174 = 2349
  · obtain ⟨s, rfl⟩ : ∃ s, n = 3174 * s + 2349 := ⟨(n - 2349) / 3174, by omega⟩
    exact ⟨53 * s + 38, 29 * s + 18, 34 * s + 29, 44 * s + 30,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases d3 : n % 3738 = 567
  · obtain ⟨s, rfl⟩ : ∃ s, n = 3738 * s + 4305 := ⟨(n - 4305) / 3738, by omega⟩
    exact ⟨20 * s + 26, 7 * s + 1, 14 * s + 13, 17 * s + 27,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases d4 : n % 3738 = 3171
  · obtain ⟨s, rfl⟩ : ∃ s, n = 3738 * s + 3171 := ⟨(n - 3171) / 3738, by omega⟩
    exact ⟨20 * s + 14, 7 * s + 13, 14 * s + 15, 17 * s + 7,
      by omega, by omega, by omega, by omega, by ring⟩
  have h18 : n % 18 = 3 ∨ n % 18 = 15 := by omega
  rcases h18 with hm3 | hm15
  · exact h1 n hn hcf hm3 c1 c4 c5 c8 d1 c9 d2 d3 d4 hloc
  · exact h2 n hn hcf hm15 c1 c4 c5 c8 d1 c9 d2 d3 d4 hloc

end OMA.R_oeis_a389852_R1_H1_R1_H2_R1
