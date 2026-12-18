import Mathlib
/-! # Logarithmic Darboux theorem
https://mathoverflow.net/questions/368793

Surface counterexample at the origin. The crossing is the reduced normal crossings
 divisor xy = 0. `omega` takes vector arguments in the logarithmic tangent frame
(x ∂x, y ∂y). The first conjunct checks that off the divisor it represents
(dx/x) ∧ (dy/y); the next conjuncts check holomorphic coefficients, alternation,
and nondegeneracy. The form is closed since the holomorphic log cotangent bundle
has rank two, so the target of its exterior derivative is zero.
In complex dimension two the proposed normal form requires 2r ≤ 2: its divisor
is either empty or one coordinate hypersurface. A defining coordinate necessarily
has nonzero differential, by the chain rule applied to the coordinate chart and
its inverse. The last conjunct rules out even these necessary conditions on the germ.
-/
namespace OMA.S_mo_368793
open Filter Topology
abbrev P := ℂ × ℂ
def crossing (p : P) : Prop := p.1 * p.2 = 0
def omega (_p u v : P) : ℂ := u.1 * v.2 - u.2 * v.1

theorem main :
 (∀ p u v : P, ¬ crossing p →
   omega p (u.1 / p.1, u.2 / p.2) (v.1 / p.1, v.2 / p.2) =
   (u.1 * v.2 - u.2 * v.1) / (p.1 * p.2)) ∧
 (∀ u v : P, AnalyticAt ℂ (fun p => omega p u v) 0) ∧
 (∀ p u : P, omega p u u = 0) ∧
 (∀ p u : P, (∀ v, omega p u v = 0) → u = 0) ∧
 ¬ ((∀ᶠ p in 𝓝 (0 : P), ¬ crossing p) ∨
 ∃ (f : P → ℂ) (L : P →L[ℂ] ℂ), AnalyticAt ℂ f 0 ∧ HasFDerivAt f L 0 ∧ L ≠ 0 ∧
 (∀ᶠ p in 𝓝 (0 : P), crossing p ↔ f p = 0)) := by sorry
end OMA.S_mo_368793
