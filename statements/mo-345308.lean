import Mathlib

/-!
# Mordell-Weil fails over the perfect closure: constant elliptic curves
Source: https://mathoverflow.net/questions/345308

The asker asks: for a finitely generated field extension `K` of `F_p`, its perfect closure
`K^per` and an abelian variety `A` over `K`, is the group `A(K^per)` finitely generated?
Is this conjectured, or is there a counterexample?

Answer (counterexample): no, not in general. Let `E` be any elliptic curve over `F_p` and let
`K = F_p(E)` be its function field, a finitely generated extension of `F_p`. For the constant
elliptic curve `A = E` over `K`, the group `A(K^per) = E(K^per)` is not finitely generated.
Proof idea: the generic point `(x, y)` of `E` has the Frobenius roots
`(x^(1/p^n), y^(1/p^n))` in `E(K^per)` for every `n`; they generate a subgroup that is not
finitely generated, because `x` is not a `p`-th power in `K`. So the finiteness results
quoted by the asker (Ghioca, Roessler) need a non-isotriviality hypothesis.

Formalization: `E.toAffine.FunctionField` is the function field `F_p(E)` (fraction field of the
coordinate ring), `PerfectClosure K p` is Mathlib's perfect closure, and `E` is base changed to
it along the canonical map `ZMod p → K^per`. The claim also records that `K` is finitely
generated as a field over `F_p`.
-/

namespace OMA.S_mo_345308

open scoped Classical in
theorem main : ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve (ZMod p)) [E.IsElliptic],
    letI : CharP E.toAffine.FunctionField p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) E.toAffine.FunctionField).injective p
    (⊤ : IntermediateField (ZMod p) E.toAffine.FunctionField).FG ∧
      ¬ AddGroup.FG (E.map (ZMod.castHom (dvd_refl p)
          (PerfectClosure E.toAffine.FunctionField p))).toAffine.Point := by
  sorry

end OMA.S_mo_345308
