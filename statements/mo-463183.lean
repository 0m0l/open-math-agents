import Mathlib
/-! # Kreisel–Putnam non-realizability in Kleene's second algebra
https://mathoverflow.net/questions/463183 -/
namespace OMA.S_mo_463183
abbrev A := ℕ → ℕ
def query (i n : ℕ) (x : A) : ℕ := Encodable.encode (i :: List.ofFn (fun j : Fin n => x j))
def App (f x y : A) : Prop := ∀ i, ∃ n, f (query i n x) = y i + 1 ∧ ∀ m < n, f (query i m x) = 0
def imp (P Q : Set A) : Set A := {f | ∀ x ∈ P, ∃ y ∈ Q, App f x y}
def neg (P : Set A) := imp P ∅
def tag (b : ℕ) (x : A) : A := Nat.rec b (fun n _ => x n)
def disj (P Q : Set A) : Set A := (tag 0 '' P) ∪ (tag 1 '' Q)
theorem main : ¬ ∃ r : A, ∀ X Y Z : Set A, r ∈ imp (imp (neg X) (disj Y Z)) (disj (imp (neg X) Y) (imp (neg X) Z)) := by sorry
end OMA.S_mo_463183
