import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.Linarith

/-!
Source: https://mathoverflow.net/questions/487443
Credit: @Kay0k1

The n = 1 input to the dualizing spectrum question. We reduce the
underlying group space to the two orientations by straightening. The
orientation is detected by evaluation at 0 and 1. In its positive or
negative part every map deforms to the identity or reflection respectively.
The formula fixes those representatives and works jointly in every
continuously parametrized family of a given orientation (the adjoint
description of the compact-open topology). Continuous bijections of
the real line are homeomorphisms. No path through injections joins the
two representatives, even assuming continuity only at each evaluation.

This describes the space in the low-dimensional case, not the construction
of homotopy fixed points in spectra or the higher-dimensional group.
-/
namespace OMA.S_mo_487443

noncomputable def line (f : ℝ → ℝ) (s t x : ℝ) : ℝ := (1-t)*f x + t*(s*x)

theorem main :
    (∀ f : ℝ ≃ₜ ℝ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (s = 1 ↔ f 0 < f 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Bijective (line f s t)) ∧
      (∀ x, line f s 0 x = f x ∧ line f s 1 x = s*x) ∧
      (∀ t x, line (fun y => s*y) s t x = s*x)) ∧
    (∀ (P : Type) [TopologicalSpace P] (F : P → ℝ → ℝ) (s : ℝ),
      Continuous (fun q : P × ℝ => F q.1 q.2) →
      Continuous (fun q : P × ℝ × ℝ => line (F q.1) s q.2.1 q.2.2)) ∧
    ¬ ∃ H : ℝ → ℝ → ℝ, (∀ x, Continuous (fun t => H t x)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (H t)) ∧
      (∀ x, H 0 x = x) ∧ ∀ x, H 1 x = -x := by
  sorry

end OMA.S_mo_487443
