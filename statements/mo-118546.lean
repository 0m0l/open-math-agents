import Mathlib

/- Source: https://mathoverflow.net/questions/118546 -/

namespace OMA.S_mo_118546

abbrev E (n : ℕ) := Fin n → ℝ
abbrev TD (n : ℕ) := TemperedDistribution (E n) ℂ
noncomputable def partialOp {n : ℕ} (i : Fin n) (u : TD n) : TD n :=
  LineDeriv.lineDerivOp (fun j : Fin n => if i = j then (1 : ℝ) else 0) u
noncomputable def applySymbol {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (u : TD n) : TD n :=
  ∑ a ∈ P.support, P.coeff a • (List.finRange n).foldl
    (fun v i => (partialOp i)^[a i] v) u

theorem main :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ), P ≠ 0 →
  Function.Surjective (applySymbol P) := by
  sorry

end OMA.S_mo_118546
