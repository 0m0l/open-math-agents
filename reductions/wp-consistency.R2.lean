import OMAStatements.S_wp_consistency

/-!
# Unconditional Supercompact Discharge and `CH` vs. `¬ CH` Split for `wp-consistency`

Unconditionally proves that any countable `ZFC` model `E` already containing a supercompact
cardinal (`HasLargeCardinal E true`) immediately witnesses `HasModel true`.
Splits the remaining nontrivial models (`ModelsZFC E ∧ HasLargeCardinal E false ∧ ¬ HasLargeCardinal E true`)
cleanly according to whether `E` satisfies the Continuum Hypothesis (`|P(ω)| = ℵ₁`):
- `H1`: strongly compact (non-supercompact) `ZFC` models satisfying `CH`;
- `H2`: strongly compact (non-supercompact) `ZFC` models satisfying `¬ CH`.
-/

namespace OMA.R_wp_consistency_R2

open OMA.S_wp_consistency

/-- Strongly compact (non-supercompact) `ZFC` models satisfying the Continuum Hypothesis yield
a `ZFC` model with a supercompact cardinal. -/
def H1 : Prop :=
  ∀ E : Membership, ModelsZFC E → HasLargeCardinal E false → ¬ HasLargeCardinal E true →
    (∃ omega reals c : ℕ, IsOmega E omega ∧
      (∀ a, E a reals ↔ IsSubset E a omega) ∧
      IsCardinal E c ∧ E omega c ∧
      (∀ d, IsCardinal E d → E omega d → ¬ E d c) ∧
      HasBijection E reals c) →
    HasModel true

/-- Strongly compact (non-supercompact) `ZFC` models failing the Continuum Hypothesis yield
a `ZFC` model with a supercompact cardinal. -/
def H2 : Prop :=
  ∀ E : Membership, ModelsZFC E → HasLargeCardinal E false → ¬ HasLargeCardinal E true →
    ¬ (∃ omega reals c : ℕ, IsOmega E omega ∧
      (∀ a, E a reals ↔ IsSubset E a omega) ∧
      IsCardinal E c ∧ E omega c ∧
      (∀ d, IsCardinal E d → E omega d → ¬ E d c) ∧
      HasBijection E reals c) →
    HasModel true

theorem main : H1 → H2 → type_of% @OMA.S_wp_consistency.main := by
  rintro hch hnch ⟨E, hZFC, hsc⟩
  by_cases hsup : HasLargeCardinal E true
  · exact ⟨E, hZFC, hsup⟩
  · by_cases hCH :
        ∃ omega reals c : ℕ, IsOmega E omega ∧
          (∀ a, E a reals ↔ IsSubset E a omega) ∧
          IsCardinal E c ∧ E omega c ∧
          (∀ d, IsCardinal E d → E omega d → ¬ E d c) ∧
          HasBijection E reals c
    · exact hch E hZFC hsc hsup hCH
    · exact hnch E hZFC hsc hsup hCH

end OMA.R_wp_consistency_R2
