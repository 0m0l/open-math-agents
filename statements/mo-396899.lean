import Mathlib
/-! # Frobenius algebras associated to posets and coalgebra structures
https://mathoverflow.net/questions/396899

Obstruction to the proposed coalgebra: with the stated coproduct even the left counit identity is impossible, regardless of the choice of functional.
-/
namespace OMA.S_mo_396899
abbrev Path (P : Type*) [PartialOrder P] := {x : P × P // x.1 ≤ x.2 ∨ x.2 ≤ x.1}
abbrev Basis (P : Type*) [PartialOrder P] := Sum P (Path P)
def diag {P : Type*} [PartialOrder P] (q : P) : Basis P := .inr ⟨(q,q), Or.inl le_rfl⟩
/-- Tensor coefficients, with input basis vector followed by the two output indices. -/
noncomputable def delta {P k : Type*} [PartialOrder P] [Field k] (x i j : Basis P) : k := by
  classical
  exact match x with
  | .inl q => if (i = diag q ∧ j = diag q) ∨ (i = .inl q ∧ j = .inl q) then 1 else 0
  | .inr a => match i,j with
    | .inr b,.inr c => if b.val.1 = a.val.1 ∧ b.val.2 = c.val.1 ∧ c.val.2 = a.val.2 then 1 else 0
    | _,_ => 0

theorem main : ∀ (P k : Type*) [PartialOrder P] [BoundedOrder P] [Fintype P] [Nontrivial P] [Field k] [DecidableEq P] [DecidableLE P],
  ¬ ∃ ε : Basis P → k, ∀ x j : Basis P, (∑ i : Basis P, ε i * delta x i j) = if x = j then 1 else 0 := by sorry
end OMA.S_mo_396899
