import FormalConjectures.Millennium.PvsNP

/-!
# P = NP collapses the second level of the polynomial hierarchy into P

This reduction proves the first step of the Meyer–Stockmeyer collapse: if `P = NP`, then every
`Σ₂ᴾ` language is in `P`. Contrapositively, a single `Σ₂ᴾ` language outside `P` gives the
target. `H3` is that separation, written with an explicit `Σ₂ᴾ` verifier.

A `Σ₂ᴾ` language has a polynomial `p` and a polynomial-time `R` such that
`L x` holds iff some `w` of length at most `p |x|` makes `R (delimit x ++ w, y)` hold for
every `y` of length at most `p |delimit x ++ w|`.

The proof of `main`:
* The complement `V` of the inner universal language,
  `V z ↔ ∃ y, |y| ≤ p |z| ∧ R (z, y) = false`, is in `NP`, verified by `!R` (`H1`).
* Under `P = NP`, `V` is itself a polynomial-time decider.
* `L` is then in `NP`: the verifier checks the witness bound and runs `!V` on the
  delimited pair `delimit x ++ w` (`H2`).
* Under `P = NP` again, `L ∈ P`.

`H1` and `H2` are closure properties of polynomial time for the encoding used by
`ComplexityTheory.IsPolyTime`. `H3` is equivalent to the target, because `NP ⊆ Σ₂ᴾ` (add a
dummy universal quantifier).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R9

open ComplexityTheory BitstringEncoding

/-- Negating a Boolean verifier preserves polynomial time. -/
def H1 : Prop :=
  ∀ R : List Bool × List Bool → Bool, IsPolyTime R → IsPolyTime (fun q => !R q)

/-- A witness-bound check followed by a negated polynomial-time decider on the delimited pair
`delimit x ++ w` is a polynomial-time verifier. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (D : List Bool → Bool), IsPolyTime D →
    IsPolyTime (fun xw : List Bool × List Bool =>
      decide (xw.2.length ≤ p.eval xw.1.length) && !D (delimit xw.1 ++ xw.2))

/-- Some `Σ₂ᴾ` language is not in `P`. -/
def H3 : Prop :=
  ∃ (L : DecisionProblem) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
      ∀ y : List Bool, y.length ≤ p.eval (delimit x ++ w).length →
        R (delimit x ++ w, y) = true) ∧
    L ∉ P

/-- If `P = NP`, every `Σ₂ᴾ` language given by `p` and `R` is in `P`. -/
theorem sigma2_mem_P (neg : H1) (pair : H2) (eq : P = NP) (L : DecisionProblem)
    (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (hR : IsPolyTime R)
    (hL : ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
      ∀ y : List Bool, y.length ≤ p.eval (delimit x ++ w).length →
        R (delimit x ++ w, y) = true) : L ∈ P := by
  classical
  let V : DecisionProblem := fun z =>
    decide (∃ y : List Bool, y.length ≤ p.eval z.length ∧ R (z, y) = false)
  have keyV : ∀ z, V z = false ↔
      ∀ y : List Bool, y.length ≤ p.eval z.length → R (z, y) = true := by
    intro z
    simp only [V, decide_eq_false_iff_not, not_exists, not_and, Bool.not_eq_false]
  have hV : V ∈ NP := by
    refine ⟨p, fun q => !R q, neg R hR, fun z => ?_⟩
    simp only [V, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true]
  rw [← eq] at hV
  have hLNP : L ∈ NP := by
    refine ⟨p, _, pair p V hV, fun x => ?_⟩
    rw [hL x]
    constructor
    · rintro ⟨w, hw, hall⟩
      refine ⟨w, hw, ?_⟩
      simp only [hw, decide_true, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true]
      exact (keyV _).2 hall
    · rintro ⟨w, hw, hv⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
        Bool.not_true] at hv
      exact ⟨w, hw, (keyV _).1 hv.2⟩
  rw [eq]
  exact hLNP

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP := by
  rintro neg pair ⟨L, p, R, hR, hL, hnot⟩ eq
  exact hnot (sigma2_mem_P neg pair eq L p R hR hL)

end OMA.R_ComplexityTheory_P_ne_NP_R9
