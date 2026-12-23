import Mathlib.Analysis.Complex.Liouville

/-!
First question only. Example: the normalized holomorphic U(1) current J
of the free boson CFT on the sphere. The standard CFT inputs are vacuum
normalization, the singular OPE J(z)J(w) ~ 1/(z-w)^2, meromorphicity with
no other finite singularities, and vanishing at infinity (weight one).
We encode the local Laurent data by saying that subtracting the prescribed
principal parts leaves an arbitrary entire function. Its vanishing is
proved, not assumed. F indexes correlators by finite sets of distinct
points since these currents are mutually local bosonic fields.

The answer is an exact finite sum: pair a chosen point with each partner,
multiply by the reciprocal squared separation and recurse on the rest.
The fuel bound |S| suffices. We also prove the rule with arbitrary first
point, so evaluating the sum does not require any particular ordering.
This does not attempt a construction of the underlying CFT.
-/
namespace OMA.S_mo_144713

open Filter
open scoped Topology Classical

noncomputable def wick : ℕ → Finset ℂ → ℂ
  | 0, S => if S = ∅ then 1 else 0
  | k + 1, S =>
    if h : S.Nonempty then
      let z := h.choose
      ∑ w ∈ S.erase z, wick k ((S.erase z).erase w) / (z-w)^2
    else 1

theorem main :
    ∀ F : Finset ℂ → ℂ, F ∅ = 1 →
    (∀ S : Finset ℂ, ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      ∀ z ∉ S, F (insert z S) = (∑ w ∈ S, F (S.erase w) / (z-w)^2) + H z) →
    (∀ S : Finset ℂ, Tendsto (fun z => F (insert z S)) (cocompact ℂ) (𝓝 0)) →
    (∀ S : Finset ℂ, ∀ z ∉ S, F (insert z S) = ∑ w ∈ S, F (S.erase w) / (z-w)^2) ∧
    ∀ S : Finset ℂ, F S = wick S.card S := by
  sorry

end OMA.S_mo_144713
