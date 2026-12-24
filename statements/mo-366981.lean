import Mathlib
/-! # Restriction of holomorphic functions on a G-invariant subspace
https://mathoverflow.net/questions/366981

Counterexample instance: SL₂ acts on pairs of columns by left multiplication; Y is the reduced determinantal hypersurface. Coordinates are stored row by row. Local sections on the reduced subspace are locally restrictions of holomorphic functions. -/
namespace OMA.S_mo_366981
abbrev X := (ℂ × ℂ) × (ℂ × ℂ)
def det (x : X) := x.1.1*x.2.2-x.1.2*x.2.1
def mul (g x : X) : X := ((g.1.1*x.1.1+g.1.2*x.2.1,g.1.1*x.1.2+g.1.2*x.2.2),(g.2.1*x.1.1+g.2.2*x.2.1,g.2.1*x.1.2+g.2.2*x.2.2))
def Y : Set X := {x | det x = 0}
def p : X := ((1,0),(0,0))
def invOn (U : Set X) (f : X → ℂ) := ∀ g x, det g = 1 → x ∈ U → mul g x ∈ U → f (mul g x) = f x
theorem main : ∀ (U : Set X), IsOpen U → p ∈ U → ∀ f : X → ℂ, DifferentiableOn ℂ f U → invOn (U ∩ Y) f → ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ∃ F : X → ℂ, DifferentiableOn ℂ F V ∧ invOn V F ∧ Set.EqOn F f (V ∩ Y) := by sorry
end OMA.S_mo_366981
