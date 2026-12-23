import Mathlib
/-! # Quotients of Kähler manifolds
https://mathoverflow.net/questions/344975

Use the open complex manifold of pairs consisting of a two by two matrix with
simple spectrum and a nonzero vector, with its induced flat Hermitian metric.
The standard special linear action is conjugation times the standard action.
-/
namespace OMA.S_mo_344975
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev V := Fin 2 → ℂ
def U : Set (M × V) := {p | p.1.trace ^ 2 ≠ 4 * p.1.det ∧ p.2 ≠ 0}
abbrev X := ↥U
def relates (p q : X) : Prop := ∃ g : M, g.det = 1 ∧ g * p.val.1 = q.val.1 * g ∧ g.mulVec p.val.2 = q.val.2
noncomputable def energy (p : M × V) : ℝ := (∑ i, ∑ j, Complex.normSq (p.1 i j)) + ∑ i, Complex.normSq (p.2 i)
theorem main : IsOpen U ∧ (∀ p : X, ∀ g : M, g.det = 1 → g * p.val.1 = p.val.1 * g → g.mulVec p.val.2 = p.val.2 → g = 1) ∧ (∀ (g : M) (p : M × V), g.det = 1 → g.conjTranspose * g = 1 → energy (g * p.1 * g.conjTranspose, g.mulVec p.2) = energy p) ∧ ¬ T2Space (Quot relates) := by sorry
end OMA.S_mo_344975
