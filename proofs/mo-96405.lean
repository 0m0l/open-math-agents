import OMAStatements.S_mo_96405
import Mathlib.Analysis.Calculus.Deriv.Add

theorem OMA.solution : type_of% @OMA.S_mo_96405.main := by
  intro L P Q hL hP hQ h0
  refine ⟨rfl, ?_⟩
  have h1 : HasDerivAt (fun ε => Q ε / P ε)
      ((deriv Q 0 * P 0 - Q 0 * deriv P 0) / P 0 ^ 2) 0 :=
    hQ.hasDerivAt.div hP.hasDerivAt h0
  have h : HasDerivAt (L + fun ε => Q ε / P ε)
      (deriv L 0 + (deriv Q 0 * P 0 - Q 0 * deriv P 0) / P 0 ^ 2) 0 :=
    HasDerivAt.add hL.hasDerivAt h1
  have he : (fun ε => L ε + Q ε / P ε) = L + fun ε => Q ε / P ε := rfl
  rw [he, h.deriv]
  ring
