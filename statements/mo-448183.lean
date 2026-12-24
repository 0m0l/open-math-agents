import Mathlib

/-!
Source: https://mathoverflow.net/questions/448183
Credit: @Kay0k1

Semantic descent criterion for the true-Sigma-2 question. Use nested
domains A inside B inside M, with A and B representing true L-levels
and M the possibly ill-founded witnessing level. Matrices are absolute
bounded relations with parameters from A. Given Sigma-2 agreement of A
and M and counterexample closure at A, agreement with B holds exactly
when every B witness for a sentence false in M has a refutation in B.
In particular full counterexample closure at B suffices. This does not
prove that BST supplies a suitable higher well-founded level B.
-/

namespace OMA.S_mo_448183

variable {D : Type}

def holdsTwo (S : Set D) (R : D → D → Prop) : Prop :=
  ∃ u ∈ S, ∀ v ∈ S, R u v

def correctTwo (F : Set (D → D → Prop)) (A B : Set D) : Prop :=
  ∀ R ∈ F, holdsTwo A R ↔ holdsTwo B R

def reflectsFailures (F : Set (D → D → Prop)) (S M : Set D) : Prop :=
  ∀ R ∈ F, ∀ u ∈ S, (∃ v ∈ M, ¬ R u v) → ∃ v ∈ S, ¬ R u v

theorem main :
    ∀ (D : Type) (A B M : Set D) (F : Set (D → D → Prop)),
      A ⊂ B → B ⊆ M → correctTwo F A M → reflectsFailures F A M →
      (correctTwo F A B ↔
        ∀ R ∈ F, ¬ holdsTwo M R → ∀ u ∈ B, ∃ v ∈ B, ¬ R u v) ∧
      (reflectsFailures F B M → correctTwo F A B) := by
  sorry

end OMA.S_mo_448183
