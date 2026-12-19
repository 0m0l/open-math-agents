import OMAReductions.R_ComplexityTheory_P_ne_NP_R6
import Mathlib

/-!
# Karp–Lipton Reduction for Super-Polynomial Circuit Lower Bounds in `NP`

We reduce the open super-polynomial circuit lower bound `ComplexityTheory.P_ne_NP.R6.H2`
(`NP ⊈ P/poly` in the pinned binary-gate circuit model) to two standard statements about
the second level of the Polynomial Hierarchy (`Σ₂ᵖ` and `Π₂ᵖ` defined concretely via
`ComplexityTheory.IsPolyTime`):

* `H1` (**Karp–Lipton Theorem**, 1980, `[PROVED]`): if every language in `NP` is decided
  by polynomial-size families of binary-gate circuits, then `Π₂ᵖ ⊆ Σ₂ᵖ`.
* `H2` (**Non-collapse of the Polynomial Hierarchy at level 2**, `[OPEN]`): there exists
  a language in `Π₂ᵖ` that does not belong to `Σ₂ᵖ`.

`main` is the classical contrapositive: if `R6.H2` failed, then every language in `NP`
would have polynomial-size binary-gate circuits, so `H1` would yield `Π₂ᵖ ⊆ Σ₂ᵖ`,
contradicting `H2`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1

open ComplexityTheory

/--
**H1 (Concrete Karp–Lipton Theorem, `NP ⊆ P/poly → Π₂ᵖ ⊆ Σ₂ᵖ`)**:
if every language in `NP` is computed by polynomial-size families of binary-gate circuits
(for all positive input lengths `n`), then every language in `Π₂ᵖ` also lies in `Σ₂ᵖ`.
-/
def H1 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n + i ∧ g.2.2 < n + i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let InSigma2 := fun (L : DecisionProblem) =>
    ∃ (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool),
      IsPolyTime V ∧ ∀ x : List Bool, L x = true ↔
        ∃ y : List Bool, y.length ≤ p.eval x.length ∧
          ∀ z : List Bool, z.length ≤ q.eval x.length → V (x, y, z) = true
  let InPi2 := fun (L : DecisionProblem) =>
    ∃ (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool),
      IsPolyTime V ∧ ∀ x : List Bool, L x = true ↔
        ∀ y : List Bool, y.length ≤ p.eval x.length →
          ∃ z : List Bool, z.length ≤ q.eval x.length ∧ V (x, y, z) = true
  (∀ L : DecisionProblem, L ∈ NP → ∃ A d : ℕ, ∀ n : ℕ, 0 < n →
    ∃ c : Circuit, valid n c ∧ c.1.length ≤ A * (n + 1) ^ d ∧
      ∀ x : List Bool, x.length = n → run c x = L x) →
  ∀ L : DecisionProblem, InPi2 L → InSigma2 L

/--
**H2 (Non-collapse of the Polynomial Hierarchy at level 2, `Π₂ᵖ ⊈ Σ₂ᵖ`)**:
there exists a language in `Π₂ᵖ` that does not belong to `Σ₂ᵖ`.
-/
def H2 : Prop :=
  let InSigma2 := fun (L : DecisionProblem) =>
    ∃ (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool),
      IsPolyTime V ∧ ∀ x : List Bool, L x = true ↔
        ∃ y : List Bool, y.length ≤ p.eval x.length ∧
          ∀ z : List Bool, z.length ≤ q.eval x.length → V (x, y, z) = true
  let InPi2 := fun (L : DecisionProblem) =>
    ∃ (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool),
      IsPolyTime V ∧ ∀ x : List Bool, L x = true ↔
        ∀ y : List Bool, y.length ≤ p.eval x.length →
          ∃ z : List Bool, z.length ≤ q.eval x.length ∧ V (x, y, z) = true
  ∃ L : DecisionProblem, InPi2 L ∧ ¬ InSigma2 L

/--
Contrapositive of the Karp–Lipton theorem: if `Π₂ᵖ ⊈ Σ₂ᵖ`, then some language in `NP`
cannot have polynomial-size binary-gate circuits.
-/
theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R6.H2 := by
  intro h1 h2
  by_contra hNot
  rcases h2 with ⟨L, hPi, hNotSig⟩
  apply hNotSig
  apply h1 _ L hPi
  intro M hM
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R6.H2] at hNot
  push Not at hNot
  exact hNot M hM

end OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1
