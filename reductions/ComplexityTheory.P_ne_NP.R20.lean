import FormalConjectures.Millennium.PvsNP

/-!
# Bounded projected-witness elimination implies `P ≠ NP`

This reduction expresses a structural separation candidate grounded in invariant projection:
a raw candidate witness `w` of polynomial length `|w| ≤ |x| ^ d + d` is first mapped through a
polynomial-time, length-nonincreasing shape/subspace projection `π : List Bool → List Bool`,
and then tested by a polynomial-time invariant predicate `Q : List Bool × List Bool → Bool`.

This file is a reduction, not a proof of `P ≠ NP`:
* `H1` (true, TM closure): composing a polynomial-time invariant predicate `Q` with a
  polynomial-time witness projection `π` yields a polynomial-time verifier on pairs `(x, w)`.
* `H2` (open core): there exist a degree bound `d : ℕ`, a polynomial-time length-nonincreasing
  projection `π`, a polynomial-time invariant predicate `Q`, and a decision problem `L`
  characterized by bounded projected witnesses whose language has no polynomial-time decider.

Under `P = NP`, the composed verifier puts `L` in `NP = P`, contradicting the hardness clause
in `H2`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R20

open ComplexityTheory

/-- Polynomial-time closure under projecting the witness coordinate through a polynomial-time
map `π` before evaluating an invariant predicate `Q`. -/
def H1 : Prop :=
  ∀ (π : List Bool → List Bool) (Q : List Bool × List Bool → Bool),
    IsPolyTime π → IsPolyTime Q →
    IsPolyTime (fun xw : List Bool × List Bool => Q (xw.1, π xw.2))

/-- Open core: some decision problem `L` is characterized by the existence of a raw witness
`w` with `|w| ≤ |x| ^ d + d` whose length-nonincreasing polynomial-time projection `π w`
satisfies a polynomial-time invariant predicate `Q (x, π w)`, yet `L` has no polynomial-time
decider. -/
def H2 : Prop :=
  ∃ (d : ℕ) (π : List Bool → List Bool) (Q : List Bool × List Bool → Bool) (L : DecisionProblem),
    IsPolyTime π ∧
    (∀ w : List Bool, (π w).length ≤ w.length) ∧
    IsPolyTime Q ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ x.length ^ d + d ∧ Q (x, π w) = true) ∧
    ¬ IsPolyTime L

theorem main : H1 → H2 → type_of% @ComplexityTheory.P_ne_NP := by
  rintro hproj ⟨d, π, Q, L, hπ, -, hQ, hL, hnotP⟩ same
  have hR : IsPolyTime (fun xw : List Bool × List Bool => Q (xw.1, π xw.2)) :=
    hproj π Q hπ hQ
  have hNP : L ∈ NP := by
    refine ⟨Polynomial.X ^ d + Polynomial.C d,
      fun xw : List Bool × List Bool => Q (xw.1, π xw.2), hR, fun x => ?_⟩
    rw [hL x]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hP : L ∈ P := by
    rw [same]
    exact hNP
  exact hnotP hP

end OMA.R_ComplexityTheory_P_ne_NP_R20
