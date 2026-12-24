import Mathlib

/-!
# Is strong shift equivalence decidable?

Source: https://arxiv.org/abs/2609.03567
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_sse_decidable

/-- One step `R * S → S * R` between square matrices with entries in `0, 1, 2, …` (of any sizes `n`
and `m`; `R` is `n × m`, `S` is `m × n`). -/
def ElemStep (X Y : Σ n : ℕ, Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∃ (R : Matrix (Fin X.1) (Fin Y.1) ℕ) (S : Matrix (Fin Y.1) (Fin X.1) ℕ), X.2 = R * S ∧ Y.2 = S * R

/-- A square matrix given by the list of its rows: well formed when every row has as many entries
as there are rows. -/
def WellFormed (L : List (List ℕ)) : Prop := ∀ r ∈ L, r.length = L.length

/-- The matrix whose rows are the lists of `L`. -/
def toMat (L : List (List ℕ)) : Σ n : ℕ, Matrix (Fin n) (Fin n) ℕ :=
  ⟨L.length, fun i j => (L.get i).getD j 0⟩

/-- Some algorithm decides, given two square matrices over `ℕ` (as lists of rows), whether they are
joined by a finite chain of steps `R * S → S * R` over `ℕ`. Inputs that are not square matrices are
rejected, which is decidable. -/
theorem main : ComputablePred fun p : List (List ℕ) × List (List ℕ) =>
    WellFormed p.1 ∧ WellFormed p.2 ∧ Relation.ReflTransGen ElemStep (toMat p.1) (toMat p.2) := by
  sorry

end OMA.S_sse_decidable
