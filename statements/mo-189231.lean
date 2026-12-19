import Mathlib

/-! # TCAs (total combinatory algebras) with oracles
https://mathoverflow.net/questions/189231 -/
namespace OMA.S_mo_189231

abbrev A := Set ℕ

def edge (u : Finset ℕ) (n : ℕ) := Encodable.encode (u,n)

def app (a b : A) : A := {n | ∃ u : Finset ℕ, ↑u ⊆ b ∧ edge u n ∈ a}

noncomputable def oracle (X : Set ℕ) : A := by
  classical
  exact {z | ∃ n : ℕ, z = edge {n} (if n ∈ X then 1 else 0)}

open Classical in
theorem main : (∃ k s : A, (∀ a b, app (app k a) b = a) ∧
    (∀ a b c, app (app (app s a) b) c = app (app a c) (app b c))) ∧
    ∃ eval : A, ∀ X : Set ℕ, ∀ n : ℕ, app (app eval (oracle X)) {n} =
      (if n ∈ X then ({1} : A) else {0}) := by sorry

end OMA.S_mo_189231
