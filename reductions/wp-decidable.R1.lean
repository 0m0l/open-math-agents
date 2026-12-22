import OMAStatements.S_wp_decidable

namespace OMA.R_wp_decidable_R1

open OMA.S_wp_decidable
open FirstOrder

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ (p : ℕ) [Fact p.Prime], hasDecidableTheory (LaurentSeries (ZMod p)))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (hasDecidableTheory (RatFunc ℂ))

theorem main : H1 → H2 → type_of% @OMA.S_wp_decidable.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_wp_decidable_R1
