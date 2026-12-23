import Mathlib

/-!
# Characteristic zero does not bound the number of étale covers of degree d

Source: https://mathoverflow.net/questions/118260

The asker considers a regular noetherian scheme `X` of dimension one and asks whether it has
only finitely many finite étale covers `Y → X` of a given degree `d` (finite étale covers coming
from a finite separable extension of a base field are to be excluded). They note that the answer
is negative for `A¹` over `𝔽_p`, positive for open subschemes of `Spec O_K` and for curves over
fields of characteristic zero, and ask: does characteristic zero suffice?

The answer is no. Let `k` be an algebraically closed field of characteristic zero (so there are
no covers coming from the base field to exclude) and let `R = k[t]_(t)` be the local ring of the
affine line at the origin, i.e. `k[t]` localized at the prime ideal of polynomials vanishing at
`0`. Then `X = Spec R` is a regular noetherian scheme of dimension one (`R` is a discrete
valuation ring) of characteristic zero. For every `a ∈ k` the element `1 - a t` is a unit of `R`,
and `S_a = R[s]/(s² - (1 - a t))` is a finite étale `R`-algebra which is free of rank two, i.e.
`Spec S_a → X` is a finite étale cover of degree `2`. We prove that the algebras `S_a` for
distinct `a ∈ k` are pairwise non-isomorphic as `R`-algebras. Hence `X` has infinitely many
(as many as `k` has elements) non-isomorphic finite étale covers of degree `2`, so
characteristic zero alone does not suffice: the finite type hypothesis in the asker's positive
examples cannot be dropped.

Geometrically, `S_a` is the restriction of the double cover of the line branched at `t = 1/a`
(and at infinity) to the local scheme at `0`, which is away from the branch point.
-/

namespace OMA.S_mo_118260

open Polynomial

/-- The local ring `k[t]_(t)` of the affine line at the origin: polynomials localized at the
prime ideal of polynomials vanishing at `0`. -/
abbrev LocalRingAtZero (k : Type*) [Field k] :=
  Localization.AtPrime (Ideal.comap (Polynomial.evalRingHom (0 : k)) ⊥)

/-- The unit `1 - a t` of `k[t]_(t)`. -/
noncomputable abbrev unitAt {k : Type*} [Field k] (a : k) : LocalRingAtZero k :=
  algebraMap k[X] (LocalRingAtZero k) (1 - C a * X)

/-- The degree two cover `S_a = R[s]/(s² - (1 - a t))` of `Spec R`, `R = k[t]_(t)`. -/
abbrev Cover {k : Type*} [Field k] (a : k) :=
  AdjoinRoot ((X ^ 2 - C (unitAt a)) : (LocalRingAtZero k)[X])

theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
      IsDiscreteValuationRing (LocalRingAtZero k) ∧
      (∀ a : k, Algebra.Etale (LocalRingAtZero k) (Cover a) ∧
        Module.Free (LocalRingAtZero k) (Cover a) ∧
        Module.finrank (LocalRingAtZero k) (Cover a) = 2) ∧
      (∀ a b : k, a ≠ b → IsEmpty (Cover a ≃ₐ[LocalRingAtZero k] Cover b)) := by
  sorry

end OMA.S_mo_118260
