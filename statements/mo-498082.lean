import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Bases
import Mathlib.Data.Nat.Pairing

/-!
Source: https://mathoverflow.net/questions/498082
Credit: @Kay0k1

A choice obstruction uniform in the word. Read the outermost operation
first, with true for sigma and false for delta. Leaves are open sets.
Under countable selection for sets of real codes, one set of reals escapes
every finite word simultaneously, even without prescribing an initial
delta. The proof codes all trees of a fixed finite depth by subsets of
the naturals, sharing a decoder between words of equal length.

We also give the conclusion outright in the ambient choice-based theory.
The explicit selection hypothesis in the first clause isolates the step
which can fail in choiceless settings. This is not a classification of
consistency strengths in ZF or a construction of a symmetric model.
-/

namespace OMA.S_mo_498082

def Level : List Bool → Set ℝ → Prop
  | [], A => IsOpen A
  | b :: w, A => ∃ U : ℕ → Set ℝ, (∀ i, Level w (U i)) ∧
      A = if b then ⋃ i, U i else ⋂ i, U i

def SelectCodes : Prop :=
  ∀ F : ℕ → Set (Set ℕ), (∀ i, (F i).Nonempty) →
    ∃ f : ℕ → Set ℕ, ∀ i, f i ∈ F i

theorem main :
    (SelectCodes → ∃ D : ℕ → Set ℕ → Set ℝ,
      (∀ w A, Level w A → ∃ c, D w.length c = A) ∧
      ∃ B : Set ℝ, ∀ n c, D n c ≠ B) ∧
    ∃ B : Set ℝ, ∀ w, ¬Level w B := by
  sorry

end OMA.S_mo_498082
