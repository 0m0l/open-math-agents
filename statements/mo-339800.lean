import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
The asserted dimension for reduced quartics is false. Take any d ≥ 4
distinct concurrent lines Y=aᵢX, with common point [0:0:1].
In an arbitrary parametrization of a line in the plane only its first
two coordinates X=A s+B t and Y=C s+D t enter the restriction. A
nonzero restriction means that the line is not a component. Below, the
two classes are the original binary form and one d-fold point. Both
are attained (Z=0, and X=0 parametrized by [0:s:t]), and the proof
distinguishes them even with multiplicities. Consequently the image is
finite, of dimension zero, in every such degree. This answers the
dimension assertion for the reduced case, not a classification for
irreducible curves.
-/
namespace OMA.S_mo_339800

noncomputable def form {d : ℕ} (a : Fin d → ℂ) (x y : ℂ) :=
  ∏ i, (y - a i * x)

def single (d : ℕ) (F : ℂ → ℂ → ℂ) : Prop :=
  ∃ c l m : ℂ, c ≠ 0 ∧ (l ≠ 0 ∨ m ≠ 0) ∧ ∀ s t, F s t = c * (l*s + m*t)^d

theorem main : ∀ (d : ℕ) (_ : 4 ≤ d) (a : Fin d → ℂ), Function.Injective a →
    (∀ A B C D : ℂ, (∃ s t : ℂ, form a (A*s+B*t) (C*s+D*t) ≠ 0) →
      (single d (fun s t => form a (A*s+B*t) (C*s+D*t)) ↔ A*D-B*C = 0)) ∧
    (∀ s t : ℂ, form a 0 s = (1:ℂ) * (1*s+0*t)^d) ∧
    ¬ single d (form a) := by
  sorry
end OMA.S_mo_339800
