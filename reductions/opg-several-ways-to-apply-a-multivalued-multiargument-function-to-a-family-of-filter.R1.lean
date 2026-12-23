import OMAStatements.S_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter

/-!
# Conjunction split of `opg-several-ways-to-apply-a-multivalued-multiargument-function-to-a-family-of-filter`

The target `main` is a conjunction of 3 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter_R1

open OMA.S_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (¬ ∀ (ι : Type) (U : ι → Type) (Y : Type) (f : (∀ i, U i) → Y → Prop)
        (X : ∀ i, Filter (U i)), item1 f X = item2 f X)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (¬ ∀ (ι : Type) (U : ι → Type) (Y : Type) (f : (∀ i, U i) → Y → Prop)
        (X : ∀ i, Filter (U i)), item1 f X = item3 f X)

/-- The third conjunct of `main`. -/
def H3 : Prop :=
  (¬ ∀ (ι : Type) (U : ι → Type) (Y : Type) (f : (∀ i, U i) → Y → Prop)
        (X : ∀ i, Filter (U i)), item2 f X = item3 f X)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter_R1
