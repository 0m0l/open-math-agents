import OMAReductions.R_oeis_a401145_R1

/-!
# Reduction oeis-a401145.R1.H2.R1: two-part prime witnesses for even `n ≥ 4`

Reduces `OMA.R_oeis_a401145_R1.H2` (even `n ≥ 4`) by eliminating `Finset ℕ` in favor of
two-part partitions `{a, n - a}` (`1 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))`),
discharging `a = 1` (`2 * n - 1` prime) and `a = 2` (`3 * n - 4` prime) directly in `main`,
and splitting into:
1. `H1`: finite range `4 ≤ n ≤ 200` (even `n`).
2. `H2`: `200 < n` even with `2 * n - 1` and `3 * n - 4` both composite (`3 ≤ a`).
-/

namespace OMA.R_oeis_a401145_R1_H2_R1

open OMA.S_oeis_a401145

private theorem finset_of_two_parts {n a : ℕ} (ha : 1 ≤ a) (h2a : 2 * a < n)
    (hp : Nat.Prime (n + a * (n - a))) :
    ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧ ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x) := by
  have hne : a ≠ n - a := by omega
  refine ⟨{a, n - a}, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  · rw [Finset.sum_pair hne]
    omega
  · rw [Finset.prod_pair hne]
    exact hp

/-- Finite range `4 ≤ n ≤ 200` (even `n`) admits a two-part prime witness. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 200 → Even n →
    ∃ a : ℕ, 1 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))

/-- Tail `200 < n` (even `n`) where `2 * n - 1` and `3 * n - 4` are composite admits `a ≥ 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → Even n → ¬ Nat.Prime (2 * n - 1) → ¬ Nat.Prime (3 * n - 4) →
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))

theorem main : H1 → H2 → OMA.R_oeis_a401145_R1.H2 := by
  intro h1 h2 n hn heven
  by_cases hle : n ≤ 200
  · obtain ⟨a, ha, h2a, hp⟩ := h1 n hn hle heven
    exact finset_of_two_parts ha h2a hp
  · by_cases hp1 : Nat.Prime (2 * n - 1)
    · refine finset_of_two_parts (a := 1) le_rfl (by omega) ?_
      have heq : n + 1 * (n - 1) = 2 * n - 1 := by omega
      rwa [heq]
    · by_cases hp2 : Nat.Prime (3 * n - 4)
      · refine finset_of_two_parts (a := 2) (by omega) (by omega) ?_
        have heq : n + 2 * (n - 2) = 3 * n - 4 := by omega
        rwa [heq]
      · obtain ⟨a, ha, h2a, hp⟩ := h2 n (by omega) heven hp1 hp2
        exact finset_of_two_parts (by omega) h2a hp

end OMA.R_oeis_a401145_R1_H2_R1
