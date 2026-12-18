import Mathlib

/-!
# OEIS A166746: Count of propositional theorems up to 10^n in Richard C. Schroeppel's Goedelization of A101273.

Source: https://oeis.org/A166746

OEIS: "Jonathan Vos Post conjectures that a(n) is approximately D^n for some real number D."
-/

namespace OMA.S_oeis_a166746

/-- Listed terms of A166746 (offset 1). -/
def a (n : ℕ) : ℕ :=
  List.getD [0, 0, 4, 12, 72, 262, 1396, 6126, 31186, 144606, 713078, 3384796] (n - 1) 0

theorem main : ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, Filter.Tendsto (fun n : ℕ => (a n : ℝ) / D ^ n) Filter.atTop (nhds C) := by
  sorry

end OMA.S_oeis_a166746
