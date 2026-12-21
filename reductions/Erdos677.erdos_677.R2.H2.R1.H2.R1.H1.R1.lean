import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R1
import Mathlib

-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R1
-- Target: OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1.H1
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R1`, targeting
`OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1.H1`):

Splits the `6 <= k` prime-bound subgoal restricted to `m < k ^ (k * k) * (n + k)`
into three disjoint length regimes via pure `Nat` arithmetic (`omega`):
1. `H1`: `k = 6` regime.
2. `H2`: intermediate Wall 1 regime `7 <= k <= 28`.
3. `H3`: large-length regime `29 <= k`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1

/-- Pure `Nat` trichotomy partitioning `6 <= k` into `k = 6`, `7 <= k <= 28`,
    and `29 <= k`. -/
private lemma split_k_ge_six {k : ℕ} (hk : 6 ≤ k) :
    k = 6 ∨ (7 ≤ k ∧ k ≤ 28) ∨ 29 ≤ k := by
  by_cases hk6 : k = 6
  · exact Or.inl hk6
  · by_cases hk28 : k ≤ 28
    · exact Or.inr (Or.inl ⟨by omega, hk28⟩)
    · exact Or.inr (Or.inr (by omega))

/-- Length 6 prime-bound regime restricted to `m < 6 ^ (6 ^ 2) * (n + 6)`. -/
def H1 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m → m < 6 ^ (6 ^ 2) * (n + 6) →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m 6 → p ≤ n + 6) →
    Finset.lcmInterval m 6 ≠ Finset.lcmInterval n 6

/-- Intermediate length `7 ≤ k ≤ 28` prime-bound regime with `m < k ^ (k * k) * (n + k)`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 7 ≤ k → k ≤ 28 → n + k ≤ m → m < k ^ (k * k) * (n + k) →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Large length `29 ≤ k` prime-bound regime with `m < k ^ (k * k) * (n + k)`. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → n + k ≤ m → m < k ^ (k * k) * (n + k) →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1.H1
  try dsimp only
  intro m n k hk hm hbound hsmooth
  rcases split_k_ge_six hk with rfl | ⟨hk7, hk28⟩ | hk29
  · exact h1 m n hm hbound hsmooth
  · exact h2 m n k hk7 hk28 hm hbound hsmooth
  · exact h3 m n k hk29 hm hbound hsmooth

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1
