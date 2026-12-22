import Mathlib

/-!
# How do these topological results imply the inverse function theorem?

Source: https://mathoverflow.net/questions/334100
Credit: @vince-gonzalez

Starting from a question of Terence Tao on the everywhere differentiable inverse function theorem,
the post quotes an answer claiming that the theorem can be deduced from intricate topological
results of Cernavskii, quotes two theorems advertised as generalizations of those results -- one
bounding below the diameter of some fibre of a proper finite-to-one surjection of closed manifolds
that is not a homeomorphism, one on branched coverings and local separation -- and asks how those
are related to each other and how they imply the inverse function theorem.

Formalized here is the target of that implication, the inverse function theorem itself, in the
classical form: if `f` between real Banach spaces has at `a` a strict derivative that is a
continuous linear equivalence `f'`, then `f` has a local inverse `g` at `f a` -- inverting `f` on a
neighbourhood of `a`, inverted by `f` on a neighbourhood of `f a` -- whose strict derivative at
`f a` is `f'.symm`. The post's own subject matter is NOT captured: nothing here concerns
Cernavskii's theorems, branched coverings, or the everywhere differentiable refinement Tao asks
about, and the route taken below is the standard contraction-mapping one, not the topological route
the post asks to understand.
-/

namespace OMA.S_mo_334100

theorem main : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (f' : E ≃L[ℝ] F) (a : E), HasStrictFDerivAt f (f' : E →L[ℝ] F) a →
      ∃ g : F → E, g (f a) = a ∧ (∀ᶠ x in nhds a, g (f x) = x) ∧
        (∀ᶠ y in nhds (f a), f (g y) = y) ∧
          HasStrictFDerivAt g (f'.symm : F →L[ℝ] E) (f a) := by
  sorry

end OMA.S_mo_334100
