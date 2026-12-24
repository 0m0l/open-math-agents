import OMAStatements.S_mo_370303

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_370303_R1

open OMA.S_mo_370303 MvPolynomial

/-- The quadric case does not need the vanishing of pluricanonical sections. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n d : ℕ) (I : Ideal (Forms K n)),
    SmoothProjective I d → 4 ≤ n →
    (∃ q : Forms K n, q.IsHomogeneous 2 ∧ I = Ideal.span {q}) →
    ContainsProjectiveLine I

/-- The remaining varieties, including conics. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n d : ℕ) (I : Ideal (Forms K n)),
    SmoothProjective I d → NegativeKodaira I d →
    ¬ (4 ≤ n ∧ ∃ q : Forms K n, q.IsHomogeneous 2 ∧ I = Ideal.span {q}) →
    ContainsProjectiveLine I

theorem main : H1 → H2 → type_of% @OMA.S_mo_370303.main := by
  intro hquad hrest K _ _ n d I hs hk
  by_cases h : 4 ≤ n ∧ ∃ q : Forms K n, q.IsHomogeneous 2 ∧ I = Ideal.span {q}
  · exact hquad K n d I hs h.1 h.2
  · exact hrest K n d I hs hk h

end OMA.R_mo_370303_R1
