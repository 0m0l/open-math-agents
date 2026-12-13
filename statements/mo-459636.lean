import Mathlib
/-! # Can the set of parafinite congruences be descriptive-set-theoretically complicated?
https://mathoverflow.net/questions/459636 -/
namespace OMA.S_mo_459636
abbrev A := ℕ ⊕ (ℕ × ℕ)
abbrev RelCode := A × A → Bool
def Cong (op : A → A → A) (r : RelCode) : Prop :=
  Equivalence (fun a b => r (a,b) = true) ∧ ∀ a b c d, r (a,b) = true → r (c,d) = true → r (op a c, op b d) = true
def Para (op : A → A → A) (r : RelCode) : Prop := Cong op r ∧ ∃ (k : ℕ) (f : A → Fin k), (∀ a b, r (a,b) = true → f a = f b) ∧ ∀ s, Cong op s → (∀ a b, s (a,b) = true → f a = f b) → ∀ a b, s (a,b) = true → r (a,b) = true
theorem main : Nonempty (A ≃ ℕ) ∧ ∃ op : A → A → A, ¬ ∃ F : ℕ → Set RelCode, (∀ i, IsClosed (F i)) ∧ {r | Para op r} = ⋃ i, F i := by sorry
end OMA.S_mo_459636
