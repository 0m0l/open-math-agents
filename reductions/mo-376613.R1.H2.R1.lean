import OMAReductions.R_mo_376613_R1

namespace OMA.R_mo_376613_R1_H2_R1

open OMA.S_mo_376613 (FiniteTree chromaticIn encodePair)

/-- Quadratic-time solver (`p.natDegree ≤ 2`). -/
def H1 : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), p.natDegree ≤ 2 ∧
    let Runs := fun (ab : FiniteTree × FiniteTree) (b : Bool) =>
      Nonempty (Turing.TM2OutputsInTime M.tm
        ((encodePair ab).map M.inputAlphabet.invFun)
        (some ((Computability.encodeBool b).map M.outputAlphabet.invFun))
        (p.eval (encodePair ab).length))
    (∀ ab : FiniteTree × FiniteTree, ab.1.n ≠ ab.2.n → Runs ab false) ∧
    (∀ ab : FiniteTree × FiniteTree, ab.1.n = ab.2.n →
      ((∀ k : ℕ, chromaticIn ab.1 k = chromaticIn ab.2 k) → Runs ab true) ∧
      ((∃ k : ℕ, chromaticIn ab.1 k ≠ chromaticIn ab.2 k) → Runs ab false))

/-- Higher-degree polynomial-time solver (`3 ≤ p.natDegree`). -/
def H2 : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), 3 ≤ p.natDegree ∧
    let Runs := fun (ab : FiniteTree × FiniteTree) (b : Bool) =>
      Nonempty (Turing.TM2OutputsInTime M.tm
        ((encodePair ab).map M.inputAlphabet.invFun)
        (some ((Computability.encodeBool b).map M.outputAlphabet.invFun))
        (p.eval (encodePair ab).length))
    (∀ ab : FiniteTree × FiniteTree, ab.1.n ≠ ab.2.n → Runs ab false) ∧
    (∀ ab : FiniteTree × FiniteTree, ab.1.n = ab.2.n →
      ((∀ k : ℕ, chromaticIn ab.1 k = chromaticIn ab.2 k) → Runs ab true) ∧
      ((∃ k : ℕ, chromaticIn ab.1 k ≠ chromaticIn ab.2 k) → Runs ab false))

theorem main : H1 → H2 → OMA.R_mo_376613_R1.H2 := by
  intro _ h2
  rcases h2 with ⟨M, p, _, hdiff, hsame⟩
  exact ⟨M, p, hdiff, hsame⟩

end OMA.R_mo_376613_R1_H2_R1
