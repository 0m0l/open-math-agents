import Mathlib

/-!
# MathOverflow 440732: invariance of domain for injective Darboux maps

Source: https://mathoverflow.net/questions/440732
Credit: @grokbotmath

Question. Let `f : U ⊂ ℝⁿ → ℝⁿ` be an injective Darboux map. Does this imply that `f` is an
open map? If `f` is continuous, this is invariance of domain. "Does 'Invariance of domain'
hold true for injective Darboux function (instead of continuous injection)?"

Formalization:
* A *Darboux* map is one that sends connected sets to connected sets. This is the meaning in
  the related question MO 235893 that the comments link to, and the standard one in the real
  functions literature. Continuity is not assumed. We use `IsPreconnected`, so the empty set
  counts as connected. This changes nothing, because the image of a nonempty set is nonempty.
* `U` is taken to be open, as in invariance of domain; this is implicit in the question,
  since a non-open `U` cannot be mapped openly even by the identity.
  `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`. The map is a total function `f`, and only its
  values on `U` matter.
* "`f` is an open map" on `U` means: `f` maps every open subset of `U` to an open subset of `ℝⁿ`.
We state the affirmative answer the question asks about. Note: an answer to MO 235893 cites a
preprint that claims a discontinuous Darboux bijection of `ℝⁿ` for every `n ≥ 2`. If that is
correct, it would answer this question negatively with `U = ℝⁿ`: an open bijection has a
continuous inverse, so by invariance of domain it would be a homeomorphism. Either way, `main`
is the claim the question asks about.
-/

namespace OMA.S_mo_440732

/-- `f` is Darboux on `U`: it maps every (pre)connected subset of `U` to a (pre)connected
set. -/
def IsDarbouxOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ S ⊆ U, IsPreconnected S → IsPreconnected (f '' S)

/-- Invariance of domain for injective Darboux maps: an injective Darboux map on an open
subset `U` of `ℝⁿ` sends open subsets of `U` to open sets. -/
theorem main : ∀ (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    IsOpen U → Set.InjOn f U → IsDarbouxOn f U →
      ∀ V ⊆ U, IsOpen V → IsOpen (f '' V) := by
  sorry

end OMA.S_mo_440732
