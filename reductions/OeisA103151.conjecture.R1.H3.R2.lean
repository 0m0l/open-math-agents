import OMAReductions.R_OeisA103151_conjecture_R1

-- Reduction OeisA103151.conjecture.R1.H3.R2 of step OeisA103151.conjecture.R1.H3
-- Credit: @Alewawa

/-!
# The `n ≡ 0 (mod 3)` case of A103151

Write `n = 3 * k`. After the small-index and small-prime cases, the
remaining prime pairs are grouped by whether five divides `6 * k + 1`.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H3_R2

open OeisA103151

/-- The tests for using 3 in either slot or 5 in the undoubled slot of 6k + 1. -/
private def hasSmallPair (k : ℕ) : Prop :=
  (6 * k - 5).Prime ∨
    (k % 2 = 0 ∧ (3 * k - 1).Prime) ∨
    (k % 2 = 1 ∧ (3 * k - 2).Prime)

/-- When 5 divides the target, four pairs of prime progressions modulo 30
remain after the small-prime tests. -/
def H1 : Prop :=
  ∀ t : ℕ, 64 ≤ 5 * t + 4 → ¬ hasSmallPair (5 * t + 4) →
    ∃ i j : ℕ,
      (2 * i + j = t ∧ (30 * i + 1).Prime ∧ (30 * j + 23).Prime) ∨
      (2 * i + j = t ∧ (30 * i + 7).Prime ∧ (30 * j + 11).Prime) ∨
      (2 * i + j + 1 = t ∧ (30 * i + 13).Prime ∧ (30 * j + 29).Prime) ∨
      (2 * i + j + 1 = t ∧ (30 * i + 19).Prime ∧ (30 * j + 17).Prime)

/-- For each target coprime to 5, the residue equation selects three pairs of
prime progressions. The quotient records the carry into the index sum. -/
def H2 : Prop :=
  ∀ t r : ℕ, r < 4 → 64 ≤ 5 * t + r → ¬ hasSmallPair (5 * t + r) →
    ∃ i j u v : ℕ, u < 4 ∧ 1 ≤ v ∧ v ≤ 4 ∧
      (2 * u + v + 1) % 5 = r ∧ 2 * i + j + (2 * u + v + 1) / 5 = t ∧
      (30 * i + 6 * u + 1).Prime ∧ (30 * j + 6 * v + 5).Prime

private theorem one_le_a_of_primes {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hsum : 2 * p + q = 2 * n + 1) : 1 ≤ a n := by
  have hq2 := hq.two_le
  rw [a, Finset.one_le_card]
  refine ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hp, hp2, by omega, ?_⟩⟩
  rwa [show 2 * n + 1 - 2 * p = q by omega]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem small_indices : ∀ k : Fin 64, 2 ≤ k.val → 1 ≤ a (3 * k.val) := by
  decide

private theorem one_le_a_of_smallPair {k : ℕ} (hk : 2 ≤ k)
    (h : hasSmallPair k) : 1 ≤ a (3 * k) := by
  rcases h with hq | ⟨_, hp⟩ | ⟨_, hp⟩
  · exact one_le_a_of_primes Nat.prime_three hq (by decide) (by omega)
  · exact one_le_a_of_primes hp Nat.prime_three (by omega) (by omega)
  · exact one_le_a_of_primes hp Nat.prime_five (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1.H3 := by
  intro h1 h2 n hn hnmod
  let k := n / 3
  have hnEq : 3 * k = n := by dsimp [k]; omega
  have hk : 2 ≤ k := by omega
  change 1 ≤ a n
  rw [← hnEq]
  by_cases hlarge : 64 ≤ k
  · by_cases hsmall : hasSmallPair k
    · exact one_le_a_of_smallPair hk hsmall
    let t := k / 5
    let r := k % 5
    have hkEq : k = 5 * t + r := by dsimp [t, r]; omega
    have hrLt : r < 5 := Nat.mod_lt k (by decide)
    by_cases hr : r = 4
    · have he : k = 5 * t + 4 := by omega
      obtain ⟨i, j, ⟨hsum, hp, hq⟩ | ⟨hsum, hp, hq⟩ |
          ⟨hsum, hp, hq⟩ | ⟨hsum, hp, hq⟩⟩ :=
        h1 t (by omega) (he ▸ hsmall)
      all_goals exact one_le_a_of_primes hp hq (by omega) (by omega)
    · obtain ⟨i, j, u, v, hu, hv, _, hmod, hsum, hp, hq⟩ :=
        h2 t r (by omega) (by omega) (hkEq ▸ hsmall)
      exact one_le_a_of_primes hp hq (by omega) (by omega)
  · exact small_indices ⟨k, by omega⟩ hk

end OMA.R_OeisA103151_conjecture_R1_H3_R2
