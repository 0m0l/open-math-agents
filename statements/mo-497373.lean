import Mathlib
/-! # Maps from the permutahedral variety into the product of projective spaces
https://mathoverflow.net/questions/497373

Use the multicone over the Plücker embedding of the complete flag variety: a
coordinate indexed by S is the minor in rows S of the first |S| columns.
Independent rescalings in each degree account for homogeneous coordinates.
-/
namespace OMA.S_mo_497373
open Finset
abbrev Idx (n : ℕ) := Finset (Fin n)
abbrev Coords (n : ℕ) := Idx n → ℂ
noncomputable def orbit {n} (b : Coords n) (t : Fin n → ℂˣ) (c : ℕ → ℂˣ) : Coords n :=
  fun S => (c S.card : ℂ) * (∏ i ∈ S, (t i : ℂ)) * b S
/-- Zariski closure in homogeneous representatives, restricted to flag charts:
a flag has a nested system of nonvanishing pivot minors. -/
def OnX {n} (b x : Coords n) : Prop :=
  (∀ p : MvPolynomial (Idx n) ℂ, (∀ t c, MvPolynomial.eval (orbit b t c) p = 0) → MvPolynomial.eval x p = 0) ∧
  ∃ σ : Equiv.Perm (Fin n), ∀ k : ℕ, x (univ.filter (fun a => (σ a).val < k)) ≠ 0
/-- Local homogeneous coordinates from adjacent Plücker minors. -/
noncomputable def pair {n} (b x : Coords n) (S : Idx n) (i j : Fin n) : ℂ × ℂ :=
  (x (insert i S) * b (insert j S), x (insert j S) * b (insert i S))
def agrees (u v : ℂ × ℂ) := u.1 * v.2 = u.2 * v.1

theorem main : ∀ (n : ℕ) (_ : 2 ≤ n) (b : Coords n) (_ : ∀ S, b S ≠ 0) (i j : Fin n) (_ : i < j),
  (∀ x, OnX b x → (∃ S, i ∉ S ∧ j ∉ S ∧ pair b x S i j ≠ (0,0)) ∧
    ∀ S T, i ∉ S → j ∉ S → i ∉ T → j ∉ T → agrees (pair b x S i j) (pair b x T i j)) ∧
  ∀ t c S, i ∉ S → j ∉ S → agrees (pair b (orbit b t c) S i j) ((t i : ℂ),(t j : ℂ)) := by sorry
end OMA.S_mo_497373
