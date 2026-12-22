import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Algebra.Star.Unitary

/-!
# Norm of unitaries in a C*-algebra and weak-* compactness of bounded closed sets

Source: https://mathoverflow.net/questions/471635 (question body).

In discussing the unitary group `U(M)` and bounded weak-* closed semigroups in a von Neumann
algebra `M`, the question notes that a bounded weak-* closed subset of a dual space is
automatically weak-* compact (by Banach–Alaoglu), and unitary elements satisfy `u* u = 1`
(hence `‖u‖ = 1` in any nontrivial C*-algebra).
We formalize both facts:
(1) in any nontrivial C*-ring `M`, every unitary element `u ∈ unitary M` has `‖(u : M)‖ = 1`;
(2) in `WeakDual 𝕜 E` (over a proper nontrivially normed field `𝕜`, such as `ℂ`), every weak-*
closed subset contained in a norm-bounded ball `{f | ‖toStrongDual f‖ ≤ r}` is weak-* compact.

Credit: @yhay81

Not stated: Q1 (characterizing injectivity of a von Neumann algebra via amenability of
subsemigroups) and Q2 (analogues of Paterson's theorem for nonselfadjoint operator algebras).
-/

namespace OMA.S_mo_471635

/-- Every unitary element of a nontrivial C*-ring has norm `1`, and every weak-* closed
norm-bounded subset of `WeakDual 𝕜 E` (for a proper nontrivially normed field `𝕜`) is
weak-* compact. -/
theorem main :
    (∀ (M : Type) [NormedRing M] [StarRing M] [CStarRing M] [Nontrivial M]
      (u : unitary M), ‖(u : M)‖ = 1) ∧
    (∀ (𝕜 E : Type) [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
      [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
      (S : Set (WeakDual 𝕜 E)) (r : ℝ),
      IsClosed S → (∀ f ∈ S, ‖WeakDual.toStrongDual f‖ ≤ r) → IsCompact S) := by
  sorry

end OMA.S_mo_471635
