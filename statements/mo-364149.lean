import Mathlib

/-!
# Real structures on π₁ of a quotient of a simply connected space: conjugation acts trivially

Source: https://mathoverflow.net/questions/364149
Question (quoted): "Let V be a smooth projective complex variety defined over the reals such that
G = π₁(V) is a non-abelian finite simple group. Assume that V has a real point. Can the map G → G
induced by complex conjugation be trivial?"
Proved here: let `p : E → X` be a quotient covering map for a group `G` acting on a simply
connected space `E` (so `π₁(X, p x₀) ≃* Gᵐᵒᵖ`, which we also record). Let `σ : E → E` be a
continuous map commuting with the `G`-action and lying over a continuous `τ : X → X`
(`p ∘ σ = τ ∘ p`), and let `x₀` be a fixed point of `σ`. Then the endomorphism of
`π₁(X, p x₀)` induced by `τ` is the identity.
Relation to the question: a comment on the post suggests running the Godeaux–Serre construction
over ℝ: `V = W/G` with `W` a simply connected smooth projective real variety on which `G` acts
freely by automorphisms defined over ℝ. Then complex conjugation `σ` on `W(ℂ)` (the space `E`
below) commutes with `G` and covers complex conjugation `τ` on `V(ℂ)` (the space `X` below), and a
real point `x₀` of `W` gives a real base point of `V`. This theorem is the topological step of that
suggestion: in such a situation conjugation acts trivially on `π₁(V) ≅ G`. It does not use that
`G` is finite or simple. It is a partial result toward a "yes" answer, conditional on such a `W`.
Not settled here: the algebraic geometry, i.e. the existence of a smooth projective simply
connected real variety with a free `G`-action by real automorphisms (for `G` finite non-abelian
simple) and with a real point; so the question itself is not settled here.
Modelling choices: `V(ℂ)` is the topological space `X`, its universal cover is `E`, complex
conjugations are the continuous maps `τ` and `σ`; that `σ`, `τ` are anti-holomorphic involutions
is not used and not assumed. The quotient covering is Mathlib's `IsQuotientCoveringMap`; "the map
G → G induced by conjugation" is `FundamentalGroup.mapOfEq τ _` on `π₁(X, p x₀)`.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_364149

theorem main : ∀ {E X G : Type} [TopologicalSpace E] [TopologicalSpace X] [SimplyConnectedSpace E]
    [Group G] [MulAction G E] (p : C(E, X)) (_hp : IsQuotientCoveringMap p G)
    (σ : C(E, E)) (τ : C(X, X)) (_hσG : ∀ (g : G) (e : E), σ (g • e) = g • σ e)
    (hστ : ∀ e : E, p (σ e) = τ (p e)) (x₀ : E) (hx₀ : σ x₀ = x₀),
    Nonempty (FundamentalGroup X (p x₀) ≃* Gᵐᵒᵖ) ∧
      FundamentalGroup.mapOfEq τ (show τ (p x₀) = p x₀ by rw [← hστ, hx₀]) =
        MonoidHom.id (FundamentalGroup X (p x₀)) := by
  sorry

end OMA.S_mo_364149
