import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Field.Basic

/-!
Source: https://mathoverflow.net/questions/408681
Credit: @Kay0k1

An explicit family of vertices of the Auslander-Reiten quiver of affine D4
with all arrows pointing inwards. The central space is K squared, the leaves
are K, and the four maps take 1 to the vectors below. A morphism consists of
a central linear map and four leaf scalars; checking commutation on 1 suffices.
We compute every Hom between family members: only scalar endomorphisms,
and zero between distinct parameters. Thus these are pairwise nonisomorphic
bricks, hence indecomposable (a splitting would give a nonscalar projection).
The computation includes the coincident-line parameters 0 and 1. It does
not determine irreducible arrows or the full translation quiver.
-/

namespace OMA.S_mo_408681

variable {K : Type} [Field K]

def arrows (t : K) : Fin 4 → K × K
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (1, t)

theorem main :
    ∀ (K : Type) [Field K] (s t : K) (F : (K × K) →ₗ[K] (K × K)) (l : Fin 4 → K),
      (∀ i, F (arrows s i) = l i • arrows t i) ↔
      ∃ c : K, (s = t ∨ c = 0) ∧ (∀ x, F x = c • x) ∧ ∀ i, l i = c := by
  sorry

end OMA.S_mo_408681
