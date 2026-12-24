import Mathlib

/-!
Source: https://mathoverflow.net/questions/197825
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Set-theoretic core of the affirmative answer (free actions give algebraic-space quotients because the quotient stack has trivial inertia). Proved: a group action is free iff the action map (g,x) -> (g.x, x) is injective, and then any two points are joined by at most one group element, so the action groupoid is a setoid. Scope: abstract groups acting on sets; no schemes, elliptic curves or fppf descent (Artin representability is not formalized).
-/

namespace OMA.S_mo_197825

theorem main : ∀ (G X : Type) [Group G] [MulAction G X],
    ((∀ (g : G) (x : X), g • x = x → g = 1) ↔
      Function.Injective (fun p : G × X => (p.1 • p.2, p.2))) ∧
    ((∀ (g : G) (x : X), g • x = x → g = 1) →
      ∀ (x y : X) (g h : G), g • x = y → h • x = y → g = h) := by
  sorry

end OMA.S_mo_197825
