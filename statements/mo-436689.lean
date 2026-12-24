import Mathlib

/-!
# Renorming a chain of Banach spaces
Source: https://mathoverflow.net/questions/436689

The question asks whether a totally ordered increasing family of real Banach
spaces, whose inclusion maps are topological embeddings, always admits equivalent
norms that make every inclusion isometric. The answer is no. The counterexample
uses a chain indexed by the countable ordinals, with coherent but unbounded weights
on the coordinate vectors. The statement describes the norm and completeness on
each actual subspace and compares the two norms on each smaller stage.
The comments discuss countable cofinality and uniform bounds on the inclusions
but give no counterexample to the unrestricted question.
-/

namespace OMA.S_mo_436689

structure StageNorm (E : Type*) [AddCommGroup E] [Module ℝ E] where
  value : E → ℝ
  nonneg : ∀ x, 0 ≤ value x
  eq_zero : ∀ x, value x = 0 ↔ x = 0
  add_le : ∀ x y, value (x + y) ≤ value x + value y
  smul : ∀ (a : ℝ) x, value (a • x) = |a| * value x

def StageNorm.complete {E : Type*} [AddCommGroup E] [Module ℝ E]
    (norm : StageNorm E) : Prop :=
  ∀ u : ℕ → E,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      norm.value (u m - u n) < ε) →
    ∃ x : E, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → norm.value (u n - x) < ε

def equivalentOn {E : Type*} (p q : E → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x, a * p x ≤ q x ∧ q x ≤ b * p x

theorem main :
    ∃ (V : Type 1) (_ : AddCommGroup V) (_ : Module ℝ V)
      (I : Type 1) (_ : LinearOrder I) (U : I → Submodule ℝ V) (hU : Monotone U),
      (∀ x : V, ∃ i, x ∈ U i) ∧
      ∃ norms : ∀ i, StageNorm (U i),
        (∀ i, (norms i).complete) ∧
        (∀ i j (hij : i ≤ j), equivalentOn (norms i).value
          (fun x => (norms j).value (Submodule.inclusion (hU hij) x))) ∧
        ¬ ∃ newNorms : ∀ i, StageNorm (U i),
          (∀ i, equivalentOn (norms i).value (newNorms i).value) ∧
          ∀ i j (hij : i ≤ j) (x : U i),
            (newNorms j).value (Submodule.inclusion (hU hij) x) = (newNorms i).value x := by
  sorry

end OMA.S_mo_436689
