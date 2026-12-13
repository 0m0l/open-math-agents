import OMAReductions.R_oeis_a228730_R1

-- Reduction oeis-a228730.R1.H1.R1 of step oeis-a228730.R1.H1
-- Credit: @EN1AK

/-!
The two shifts play different roles in the parent argument: shift two extends
an omitted arithmetic progression, while shift eleven supplies the opposite
parity on the overlap.  Their omitted-pattern translation properties can be
attacked independently.
-/

namespace OMA.R_oeis_a228730_R1_H1_R1

open OMA.S_oeis_a228730 (a)

/-- Omitted finite patterns have arbitrarily late translates whose shift by two
is omitted as well. -/
def H1 : Prop := ∀ (F : Finset ℕ),
  (∀ x ∈ F, ¬ (∃ i : ℕ, a i = x)) → ∀ B : ℕ,
  ∃ k ≥ B, ∀ x ∈ F,
    (¬ (∃ i : ℕ, a i = k + x)) ∧ (¬ (∃ i : ℕ, a i = k + x + 2))

/-- Omitted finite patterns have arbitrarily late translates whose shift by
 eleven is omitted as well. -/
def H2 : Prop := ∀ (F : Finset ℕ),
  (∀ x ∈ F, ¬ (∃ i : ℕ, a i = x)) → ∀ B : ℕ,
  ∃ k ≥ B, ∀ x ∈ F,
    (¬ (∃ i : ℕ, a i = k + x)) ∧ (¬ (∃ i : ℕ, a i = k + x + 11))

theorem main : H1 → H2 → OMA.R_oeis_a228730_R1.H1 := by
  intro htwo heleven d hd
  rcases hd with rfl | rfl
  · exact htwo
  · exact heleven

end OMA.R_oeis_a228730_R1_H1_R1
