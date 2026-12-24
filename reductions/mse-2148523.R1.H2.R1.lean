import OMAReductions.R_mse_2148523_R1

/-!
# Small-factorial elimination and length split for consecutive products equalling `n!`

Reduction of `OMA.R_mse_2148523_R1.H2`:
1. Proves unconditionally that for every `n <= 6`, `a >= n + 2`, `k >= 2`, if
   `∏ i ∈ Finset.range k, (a + i) = n!`, then `n = 6` (by sharp lower bounds on `a * (a + 1)`
   for `n <= 4` and finite exhaustion on `a ∈ [7, 10]` and `k ∈ {2, 3}` for `n = 5`).
2. Splits the remaining case `n >= 7` into `k = 2` (`H1`) and `k >= 3` (`H2`).
-/

namespace OMA.R_mse_2148523_R1_H2_R1

open scoped BigOperators

private lemma prod_ge_two_factors {a k : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k) :
    a * (a + 1) ≤ ∏ i ∈ Finset.range k, (a + i) := by
  have hsub : {0, 1} ⊆ Finset.range k := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp <;> omega
  have h1 : (∏ i ∈ ({0, 1} : Finset ℕ), (a + i)) ≤ ∏ i ∈ Finset.range k, (a + i) := by
    apply Finset.prod_le_prod_of_subset_of_one_le' hsub
    intro i _ _
    omega
  have h2 : (∏ i ∈ ({0, 1} : Finset ℕ), (a + i)) = a * (a + 1) := by
    simp
  omega

private lemma prod_ge_three_factors {a k : ℕ} (ha : 1 ≤ a) (hk : 3 ≤ k) :
    a * (a + 1) * (a + 2) ≤ ∏ i ∈ Finset.range k, (a + i) := by
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range k := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp <;> omega
  have h1 : (∏ i ∈ ({0, 1, 2} : Finset ℕ), (a + i)) ≤ ∏ i ∈ Finset.range k, (a + i) := by
    apply Finset.prod_le_prod_of_subset_of_one_le' hsub
    intro i _ _
    omega
  have h2 : (∏ i ∈ ({0, 1, 2} : Finset ℕ), (a + i)) = a * (a + 1) * (a + 2) := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  omega

private lemma prod_ge_four_factors {a k : ℕ} (ha : 1 ≤ a) (hk : 4 ≤ k) :
    a * (a + 1) * (a + 2) * (a + 3) ≤ ∏ i ∈ Finset.range k, (a + i) := by
  have hsub : ({0, 1, 2, 3} : Finset ℕ) ⊆ Finset.range k := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp <;> omega
  have h1 : (∏ i ∈ ({0, 1, 2, 3} : Finset ℕ), (a + i)) ≤ ∏ i ∈ Finset.range k, (a + i) := by
    apply Finset.prod_le_prod_of_subset_of_one_le' hsub
    intro i _ _
    omega
  have h2 : (∏ i ∈ ({0, 1, 2, 3} : Finset ℕ), (a + i)) = a * (a + 1) * (a + 2) * (a + 3) := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  omega

private lemma small_case {n a k : ℕ} (hn : n ≤ 5) (ha : n + 2 ≤ a) (hk : 2 ≤ k)
    (hprod : (∏ i ∈ Finset.range k, (a + i)) = n.factorial) : False := by
  have ha1 : 1 ≤ a := by omega
  have h2 : a * (a + 1) ≤ n.factorial := hprod ▸ prod_ge_two_factors ha1 hk
  interval_cases n
  · norm_num at h2; nlinarith
  · norm_num at h2; nlinarith
  · norm_num at h2; nlinarith
  · norm_num at h2; nlinarith
  · norm_num at h2; nlinarith
  · have ha_le : a ≤ 10 := by
      by_contra hgt
      norm_num [Nat.factorial] at h2
      nlinarith
    by_cases hk4 : 4 ≤ k
    · have h4 : a * (a + 1) * (a + 2) * (a + 3) ≤ 120 := by
        have := (prod_ge_four_factors ha1 hk4).trans_eq hprod
        norm_num [Nat.factorial] at this
        exact this
      have hlow : 7 * 8 * 9 * 10 ≤ a * (a + 1) * (a + 2) * (a + 3) := by
        have ha7 : 7 ≤ a := by omega
        gcongr <;> omega
      omega
    · have hk23 : k = 2 ∨ k = 3 := by omega
      rcases hk23 with rfl | rfl
      · interval_cases a <;> norm_num [Finset.prod_range_succ, Nat.factorial] at hprod
      · interval_cases a <;> norm_num [Finset.prod_range_succ, Nat.factorial] at hprod

/-- Remaining case `n >= 7` with exactly two consecutive factors. -/
def H1 : Prop :=
  ∀ n a : ℕ, 7 ≤ n → n + 2 ≤ a → a * (a + 1) ≠ n.factorial

/-- Remaining case `n >= 7` with at least three consecutive factors. -/
def H2 : Prop :=
  ∀ n a k : ℕ, 7 ≤ n → n + 2 ≤ a → 3 ≤ k →
    (∏ i ∈ Finset.range k, (a + i)) ≠ n.factorial

theorem main : H1 → H2 → OMA.R_mse_2148523_R1.H2 := by
  intro h1 h2 n a k ha hk hprod
  by_cases hn : n = 6
  · exact hn
  by_cases hsmall : n ≤ 5
  · exact (small_case hsmall ha hk hprod).elim
  have hge7 : 7 ≤ n := by omega
  by_cases hk2 : k = 2
  · subst hk2
    have heq : a * (a + 1) = n.factorial := by
      simpa [Finset.prod_range_succ, mul_comm] using hprod
    exact (h1 n a hge7 ha heq).elim
  · exact (h2 n a k hge7 ha (by omega) hprod).elim

end OMA.R_mse_2148523_R1_H2_R1
