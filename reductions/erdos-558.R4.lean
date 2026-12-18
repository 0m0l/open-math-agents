import OMAStatements.S_erdos_558
import Mathlib

/-!
# Ramsey Existence, Symmetric Bipartite Asymptotics, and Factorial-Threshold Split of Erdos Problem 558

Separates Erdos Problem 558 into four structural components:
1. `H1`: finite multicolour bipartite Ramsey existence (`Forces k s t (R k s t)`),
2. `H2`: exact symmetric asymptotics for `K_{2,2}` (`~ k^2`) and `K_{3,3}` (`~ k^3`),
3. `H3`: low-part order of magnitude (`t ∈ {1, 2}`, `R_k(K_{s,t}) ≍ k^t` for `s ≥ (t - 1)! + 1`),
4. `H4`: higher-part order of magnitude (`t ≥ 3`, `R_k(K_{s,t}) ≍ k^t` for `s ≥ (t - 1)! + 1`).
-/

namespace OMA.R_erdos_558_R4

open Filter Asymptotics OMA.S_erdos_558

/-- Finite multicolour bipartite Ramsey existence for all `k, s, t ≥ 1`. -/
def H1 : Prop :=
  ∀ k s t : ℕ, 1 ≤ k → 1 ≤ s → 1 ≤ t → Forces k s t (R k s t)

/-- Exact symmetric asymptotics `R k 2 2 ~ k^2` and `R k 3 3 ~ k^3`. -/
def H2 : Prop :=
  ((fun k : ℕ => (R k 2 2 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 2)) ∧
  ((fun k : ℕ => (R k 3 3 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 3))

/-- Order of magnitude `R k s t ≍ k^t` for `t ∈ {1, 2}` and `s ≥ (t - 1)! + 1`. -/
def H3 : Prop :=
  ∀ s t : ℕ, 1 ≤ t → t ≤ 2 → (t - 1).factorial + 1 ≤ s →
    (fun k : ℕ => (R k s t : ℝ)) =Θ[atTop] (fun k : ℕ => (k : ℝ) ^ t)

/-- Order of magnitude `R k s t ≍ k^t` for `t ≥ 3` and `s ≥ (t - 1)! + 1`. -/
def H4 : Prop :=
  ∀ s t : ℕ, 3 ≤ t → (t - 1).factorial + 1 ≤ s →
    (fun k : ℕ => (R k s t : ℝ)) =Θ[atTop] (fun k : ℕ => (k : ℝ) ^ t)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_erdos_558.main := by
  intro h1 h2 h3 h4
  refine ⟨h1, h2.1, h2.2, fun s t ht hs => ?_⟩
  rcases le_or_gt t 2 with hle | hgt
  · exact h3 s t ht hle hs
  · exact h4 s t hgt hs

end OMA.R_erdos_558_R4
