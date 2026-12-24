import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith

/-!
# An obstruction to extending a map into the disk
Source: https://mathoverflow.net/questions/315124

A proper map cannot have a noncompact open domain as a fiber in the
literal sense. We take properness for the family of closures and smooth
local triviality up to boundary. If the interiors were locally trivial
*holomorphically* over the base, the projection in a trivialization
would immediately extend the map.

Consider the family |z| < 1 + 2|t|² over a parameter disk, smoothly
trivial by radial scaling, with strictly pseudoconvex disk fibers.
The central map z ↦ z has no joint holomorphic extension into the unit
disk over any smaller parameter disk. Indeed let a(t) = ∂z F(t,0).
The two analyticity inputs below are consequences of joint holomorphy:
holomorphy of a (differentiate in a product neighborhood of (t,0))
and holomorphy on each fiber. We only need a(0)=1 and holomorphy
past the smaller closed disk of radius 1+|t|² for t ≠ 0.

The obstruction is an extremal first jet: we prove a strict bound
away from the central parameter by Cauchy's estimate, then use
the maximum principle in the parameter. This concerns the disk
target even though extension as a complex-valued function is trivial.
-/

open Metric Set
namespace OMA.S_mo_315124

theorem main : ∀ r : ℝ, 0 < r → ¬ ∃ F : ℂ → ℂ → ℂ,
    deriv (F 0) 0 = 1 ∧
    DifferentiableOn ℂ (fun t => deriv (F t) 0) (ball (0 : ℂ) r) ∧
    ∀ t ∈ ball (0 : ℂ) r, t ≠ 0 →
      DiffContOnCl ℂ (F t) (ball 0 (1 + ‖t‖^2)) ∧
      ∀ z ∈ sphere (0 : ℂ) (1 + ‖t‖^2), ‖F t z‖ < 1 := by
  sorry

end OMA.S_mo_315124
