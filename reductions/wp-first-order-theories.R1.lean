import OMAStatements.S_wp_first_order_theories

/-!
# Reduction of `wp-first-order-theories`

The target asserts three **parallel gap theorems** in three different logical frameworks:

1. `∀ σ T card, mainGapFirstOrderUncountable σ T card` — the gap at uncountable cardinals for **first-order** theories.
2. `∀ σ K card, mainGapAEC σ K card` — the same phenomenon for **abstract elementary classes** `K`.
3. `∀ σ T card, mainGapSaturatedCountable σ T card` — the saturation/countable variant for first-order theories.

These are independent statements about *different* objects: (1) and (3) quantify over first-order theories `T` but assert
different gap phenomena (uncountable vs saturated-countable), and (2) is about AEC's rather than theories at all. Since the
three are quantified over different structures and different conclusions, none implies another — each is a separate theorem
in its own framework. Splitting gives three separately attackable claims, and `main` regroups them.
-/

namespace OMA.R_wp_first_order_theories_R1

open OMA.S_wp_first_order_theories

/-- The first-order uncountable gap. -/
def H1 : Prop :=
  ∀ (σ : FOSignature) (T : Set (FOFormula σ 0)) (card : Cardinal),
    mainGapFirstOrderUncountable σ T card

/-- The abstract-elementary-class gap. -/
def H2 : Prop :=
  ∀ (σ : FOSignature) (K : AEC σ) (card : Cardinal), mainGapAEC σ K card

/-- The saturated countable gap. -/
def H3 : Prop :=
  ∀ (σ : FOSignature) (T : Set (FOFormula σ 0)) (card : Cardinal),
    mainGapSaturatedCountable σ T card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_first_order_theories.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_wp_first_order_theories_R1
