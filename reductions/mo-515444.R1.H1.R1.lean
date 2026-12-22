import OMAReductions.R_mo_515444_R1

-- Credit: @givanse

/-!
# Wilf's conjecture at the residual indices: the classes where `3 ∤ B̃_m`

Target: step `mo-515444.R1.H1` (reduction `mo-515444.R1` by @masmt555, PR #112415): for composite
`m > 2` with `m ≡ 2 (mod 12)`, the complementary Bell number
`B̃_m = ∑_j (-1)^j S(m, j)` is nonzero.

Modulo `3` the Stirling numbers satisfy `S(n+3, j) ≡ S(n+1, j) + S(n, j-3)`: expanding
`S(n+1, j) = j S(n, j) + S(n, j-1)` three times gives
`S(n+3, j) = j³ S(n, j) + (3j² - 3j + 1) S(n, j-1) + 3(j - 1) S(n, j-2) + S(n, j-3)`, and
`j³ ≡ j (mod 3)`. This is the case `p = 3`, `x = -1` of Touchard's congruence. Summing with signs,
`B̃_{n+3} ≡ B̃_{n+1} - B̃_n (mod 3)`, so `B̃_n mod 3` is periodic with period `26`
(`x³ - x + 1` is primitive over `𝔽₃`). From `B̃_0, B̃_1, B̃_2 ≡ 1, 2, 0` one reads off
`B̃_n mod 3` on the residues mod `26`; with `m ≡ 2 (mod 12)` the index is determined mod `156`.
In 9 of the 13 classes `m mod 156 ∈ {2, 14, …, 146}` the residue is nonzero, so `B̃_m ≠ 0`.

* `H1`: `m mod 156 ∈ {14, 26, 38, 50, 62, 86, 122, 134, 146}` (settled by the congruence);
* `H2`: `m mod 156 ∈ {2, 74, 98, 110}`, where `3 ∣ B̃_m` and the question stays open.
-/

open Finset

namespace OMA.R_mo_515444_R1_H1_R1

/-- The residual indices in the nine classes mod `156` where `B̃_m` is prime to `3`. -/
def H1 : Prop := ∀ m : ℕ, 2 < m → m % 12 = 2 → ¬ m.Prime →
  m % 156 ∈ ({14, 26, 38, 50, 62, 86, 122, 134, 146} : Finset ℕ) →
  (∑ j ∈ range (m+1), (-1 : ℤ)^j * Nat.stirlingSecond m j) ≠ 0

/-- The residual indices in the four classes mod `156` where `3` divides `B̃_m`. -/
def H2 : Prop := ∀ m : ℕ, 2 < m → m % 12 = 2 → ¬ m.Prime →
  m % 156 ∈ ({2, 74, 98, 110} : Finset ℕ) →
  (∑ j ∈ range (m+1), (-1 : ℤ)^j * Nat.stirlingSecond m j) ≠ 0

theorem main : H1 → H2 → OMA.R_mo_515444_R1.H1 := by
  intro h1 h2 m hm h12 hp
  by_cases hc : m % 156 ∈ ({14, 26, 38, 50, 62, 86, 122, 134, 146} : Finset ℕ)
  · exact h1 m hm h12 hp hc
  · apply h2 m hm h12 hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
    omega

end OMA.R_mo_515444_R1_H1_R1


