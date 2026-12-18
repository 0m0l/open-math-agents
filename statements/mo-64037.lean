import Mathlib

/-!
# The strict transform of a hyperplane under the iterated blow-up is not smooth in general
Source: https://mathoverflow.net/questions/64037

The asker's example: `Y = A^6` with coordinates `x_1,x_2,x_3,y_1,y_2,y_3`, the hyperplane
`X : x_1+x_2+x_3 = y_1+y_2+y_3` and `D_i = {x_i = y_i = 0}`; the question is whether the proper
(strict) transform of `X` under the iterated blow-up along `D_1, D_2, D_3` is smooth.

Formalization, over an arbitrary field `k`. The blow-up of `A^6` along the three
pairwise transversal coordinate planes `D_i` is covered by affine charts; we use the chart in which
`y_i = u_i x_i` for all `i`, with coordinates `(x_i, u_i)` (variables `Sum.inl i` and `Sum.inr i`).
In this chart the exceptional divisors are `x_i = 0`. The total transform of `X` is the pull-back of
the equation of `X` under `y_i = u_i x_i`; the strict transform is its saturation with respect to
the exceptional divisors (contraction of the extension to the localization at `x_0 x_1 x_2`).
We take the point `p` with `x = 0`, `u = 1` (the point the asker points to), and prove:
`p` lies on the strict transform, and the local ring of the strict transform at `p` is not a regular
local ring (so the strict transform is singular there; in particular not smooth).
So the answer to the asker's question is NO.
-/

namespace OMA.S_mo_64037

open MvPolynomial

/-- Coordinate ring of the chart: `X (inl i)` is `x_i`, `X (inr i)` is `u_i`. -/
abbrev Chart (k : Type*) [Field k] := MvPolynomial (Fin 3 ⊕ Fin 3) k

/-- The equation `x_0+x_1+x_2 - y_0-y_1-y_2` of the hyperplane `X`, written in the variables
`X (inl i) = x_i`, `X (inr i) = y_i`. -/
noncomputable def eqX (k : Type*) [Field k] : MvPolynomial (Fin 3 ⊕ Fin 3) k :=
  ∑ i, X (Sum.inl i) - ∑ i, X (Sum.inr i)

/-- The chart substitution `x_i ↦ x_i`, `y_i ↦ u_i x_i`. -/
noncomputable def chartMap (k : Type*) [Field k] : MvPolynomial (Fin 3 ⊕ Fin 3) k →ₐ[k] Chart k :=
  aeval (Sum.elim (fun i => X (Sum.inl i)) (fun i => X (Sum.inr i) * X (Sum.inl i)))

/-- Product of the equations of the exceptional divisors. -/
noncomputable def exc (k : Type*) [Field k] : Chart k := ∏ i, X (Sum.inl i)

/-- The ideal of the strict transform in the chart: the saturation of the total transform ideal
with respect to the exceptional divisors. -/
noncomputable def strictIdeal (k : Type*) [Field k] : Ideal (Chart k) :=
  Ideal.comap (algebraMap (Chart k) (Localization.Away (exc k)))
    (Ideal.map (algebraMap (Chart k) (Localization.Away (exc k)))
      (Ideal.span {chartMap k (eqX k)}))

/-- The maximal ideal of the point `x = 0`, `u = 1`. -/
noncomputable abbrev pt (k : Type*) [Field k] : Ideal (Chart k) :=
  RingHom.ker (eval (Sum.elim (fun _ => (0 : k)) (fun _ => (1 : k))))

instance (k : Type*) [Field k] : (pt k).IsPrime := RingHom.ker_isPrime _

theorem main : ∀ (k : Type) [Field k], strictIdeal k ≤ pt k ∧
    ¬ IsRegularLocalRing (Localization.AtPrime (pt k) ⧸
      Ideal.map (algebraMap (Chart k) (Localization.AtPrime (pt k))) (strictIdeal k)) := by
  sorry

end OMA.S_mo_64037
