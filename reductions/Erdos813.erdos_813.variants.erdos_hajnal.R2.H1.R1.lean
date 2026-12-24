import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R2

/-!
# Substantive split of step `Erdos813.erdos_813.variants.erdos_hajnal.R2.H1`
Credit: @

Branch A is the lower Erdős–Hajnal estimate `n^(1/3) = O(h(n))`; branch B is the upper estimate `h(n) = O(n^(1/2))`. Both are named open bounds, not numerical evaluations.  The step is a pure conjunction (or iff), so the split is exact;
`main` reassembles the two branches.

`H1` is the first branch and `H2` the second.
-/

open Filter Asymptotics

namespace OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2_H1_R1

/-- First branch of the step. -/
def H1 : Prop :=
  (∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n ≥ N₀, n ≤ C * Erdos813.h n ^ 3 ∧ Erdos813.h n ^ 2 ≤ C * n) →
  (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) =O[atTop] (fun n ↦ (Erdos813.h n : ℝ))

/-- Second branch of the step. -/
def H2 : Prop :=
  (∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n ≥ N₀, n ≤ C * Erdos813.h n ^ 3 ∧ Erdos813.h n ^ 2 ≤ C * n) →
  (fun n : ℕ ↦ (Erdos813.h n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2.H1 := by
  intro h1 h2 hcore
  exact ⟨h1 hcore, h2 hcore⟩

end OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2_H1_R1
