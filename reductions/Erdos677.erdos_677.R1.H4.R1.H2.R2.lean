import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1
import Mathlib

-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R2
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1.H2
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R1.H2.R2`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R1.H2`):

Splits the open `(n + k)`-smooth `k >= 5` subgoal into three disjoint regimes
via pure `Nat` arithmetic (`omega` / `by_cases`):
1. `H1`: small-length Wall 1 regime `5 <= k <= 28`.
2. `H2`: large-length low-`m` regime `29 <= k` and `m < 324 * k`.
3. `H3`: large-length Wall 2 regime `29 <= k` and `324 * k <= m`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2

/-- Pure `Nat` trichotomy partitioning `5 <= k` into `k <= 28`,
    `29 <= k ∧ m < 324 * k`, and `29 <= k ∧ 324 * k <= m`. -/
private lemma split_k_ge_five_wall_regimes {k m : ℕ} (hk : 5 ≤ k) :
    k ≤ 28 ∨ (29 ≤ k ∧ m < 324 * k) ∨ (29 ≤ k ∧ 324 * k ≤ m) := by
  by_cases hk28 : k ≤ 28
  · exact Or.inl hk28
  · have hk29 : 29 ≤ k := by omega
    by_cases hm324 : m < 324 * k
    · exact Or.inr (Or.inl ⟨hk29, hm324⟩)
    · exact Or.inr (Or.inr ⟨hk29, by omega⟩)

/-- Small-length `(n + k)`-smooth regime `5 ≤ k ≤ 28`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 5 ≤ k → k ≤ 28 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Large-length low-`m` `(n + k)`-smooth regime `29 ≤ k` and `m < 324 * k`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → m < 324 * k → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Large-length Wall 2 `(n + k)`-smooth regime `29 ≤ k` and `324 * k ≤ m`. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1.H2
  try dsimp only
  intro m n k hk hm hsmooth
  rcases split_k_ge_five_wall_regimes (m := m) hk with hk28 | ⟨hk29, hm_lt⟩ | ⟨hk29, hm_ge⟩
  · exact h1 m n k hk hk28 hm hsmooth
  · exact h2 m n k hk29 hm_lt hm hsmooth
  · exact h3 m n k hk29 hm_ge hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2
