import OMAReductions.R_mo_370303_R1

/-!
Split `mo-370303.R1.H2` into:
- `H1`: varieties of dimension at most two (`d ≤ 2`).
- `H2`: varieties of dimension at least three (`3 ≤ d`).
-/

namespace OMA.R_mo_370303_R1_H2_R1

open OMA.S_mo_370303 MvPolynomial

/-- Dimension at most two (`d ≤ 2`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n d : ℕ) (I : Ideal (Forms K n)),
    d ≤ 2 → SmoothProjective I d → NegativeKodaira I d →
    ¬ (4 ≤ n ∧ ∃ q : Forms K n, q.IsHomogeneous 2 ∧ I = Ideal.span {q}) →
    ContainsProjectiveLine I

/-- Dimension at least three (`3 ≤ d`). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n d : ℕ) (I : Ideal (Forms K n)),
    3 ≤ d → SmoothProjective I d → NegativeKodaira I d →
    ¬ (4 ≤ n ∧ ∃ q : Forms K n, q.IsHomogeneous 2 ∧ I = Ideal.span {q}) →
    ContainsProjectiveLine I

theorem main : H1 → H2 → OMA.R_mo_370303_R1.H2 := by
  intro h1 h2 K _ _ n d I hs hk hnot
  by_cases hd : d ≤ 2
  · exact h1 K n d I hd hs hk hnot
  · exact h2 K n d I (by omega) hs hk hnot

end OMA.R_mo_370303_R1_H2_R1
