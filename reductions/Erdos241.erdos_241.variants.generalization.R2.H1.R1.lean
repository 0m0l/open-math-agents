import OMAReductions.R_Erdos241_erdos_241_variants_generalization_R2

/-!
# Substantive split of step `Erdos241.erdos_241.variants.generalization.R2.H1`
Credit: @

Branch B is the exact equivalence with the Bose–Chowla conjecture (a named open conjecture); branch A is the auxiliary monotonicity of `Erdos241.f`.  The step is a pure conjunction (or iff), so the split is exact;
`main` reassembles the two branches.

`H1` is the first branch and `H2` the second.
-/

open Filter Finset
open scoped Asymptotics

namespace OMA.R_Erdos241_erdos_241_variants_generalization_R2_H1_R1

/-- First branch of the step. -/
def H1 : Prop :=
  (∀ r N M : ℕ, N ≤ M → Erdos241.f N r ≤ Erdos241.f M r)

/-- Second branch of the step. -/
def H2 : Prop :=
  (∀ r : ℕ, 2 ≤ r →
    (Erdos241.BoseChowlaConjecture r ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ N : ℕ in atTop,
        (1 - ε) ^ r * (N : ℝ) ≤ (Erdos241.f N r : ℝ) ^ r ∧
        (Erdos241.f N r : ℝ) ^ r ≤ (1 + ε) ^ r * (N : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_variants_generalization_R2.H1 := by
  rintro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_Erdos241_erdos_241_variants_generalization_R2_H1_R1
