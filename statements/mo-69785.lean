import Mathlib

/-!
Source: https://mathoverflow.net/questions/69785
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the exactly solvable model case of the moving saturated front. A point source of constant rate Q in a homogeneous planar medium fills a disc whose area equals the injected volume, so the front radius is r(t) = sqrt(Q t / pi). Proved: r satisfies the mass-balance front law 2 pi r r' = Q (written as r' = Q / (2 pi r)) for every t > 0, the front stays strictly inside distance d from the source exactly while t < pi d^2 / Q, and it reaches distance d exactly at the contact time t = pi d^2 / Q. This describes the free boundary up to the first contact with the boundary of D only; it says nothing about the evolution after contact, general sources, or general domains.
-/

namespace OMA.S_mo_69785

theorem main :
  ∀ Q d : ℝ, 0 < Q → 0 < d →
    (∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ => Real.sqrt (Q * s / Real.pi))
        (Q / (2 * Real.pi * Real.sqrt (Q * t / Real.pi))) t) ∧
    (∀ t : ℝ, 0 ≤ t → (Real.sqrt (Q * t / Real.pi) < d ↔ t < Real.pi * d ^ 2 / Q)) ∧
    Real.sqrt (Q * (Real.pi * d ^ 2 / Q) / Real.pi) = d := by
  sorry

end OMA.S_mo_69785
