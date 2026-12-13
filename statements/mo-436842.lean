import Mathlib
/-! # Recursive axiomatizability over non-recursive base theory
https://mathoverflow.net/questions/436842 -/
namespace OMA.S_mo_436842
-- Equality-free first-order syntax with nullary predicates indexed by ℤ × ℕ.
-- Zero is falsum; successor tags denote atoms, negation, conjunction and universal
-- quantification, respectively. Quantifiers are vacuous in this language.
def truth (v : ℤ → ℕ → Bool) (k : ℤ) (n : ℕ) : Bool :=
  match n with
  | 0 => false
  | t+1 => match t.unpair.1 with
    | 0 => v (k + (Encodable.decode (α := ℤ) t.unpair.2.unpair.1).getD 0) t.unpair.2.unpair.2
    | 1 => !(truth v k t.unpair.2)
    | 2 => truth v k t.unpair.2.unpair.1 && truth v k t.unpair.2.unpair.2
    | _ => truth v k t.unpair.2
termination_by n
decreasing_by all_goals have h := Nat.unpair_right_le t; have h' := Nat.unpair_left_le t.unpair.2; have h'' := Nat.unpair_right_le t.unpair.2; omega
abbrev Sentence := (ℕ × ℕ) × ℕ
-- The first two components apply a uniform signed offset to predicate indices.
def holds (v : ℤ → ℕ → Bool) (x : Sentence) := truth v ((x.1.1 : ℤ) - x.1.2) x.2 = true
def entails (T : Set Sentence) (x : Sentence) := ∀ v, (∀ y ∈ T, holds v y) → holds v x
def enumerable (T : Set Sentence) := ∃ c : Nat.Partrec.Code, ∀ x, x ∈ T ↔ (c.eval (Encodable.encode x)).Dom
theorem main : ∃ A B : Set Sentence, A ⊆ B ∧ (∀ x, entails A x ↔ x ∈ A) ∧ (∀ x, entails B x ↔ x ∈ B) ∧ (∃ f : Sentence → Sentence, Computable f ∧ ∀ x, x ∈ A ↔ f x ∈ B) ∧ (∃ f : Sentence → Sentence, Computable f ∧ ∀ x, x ∈ B ↔ f x ∈ A) ∧ ∀ T : Set Sentence, enumerable T → T ⊆ B → ¬ ∀ x ∈ B, entails (A ∪ T) x := by sorry
end OMA.S_mo_436842
