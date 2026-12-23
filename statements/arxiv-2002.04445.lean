import Mathlib

/-!
# arXiv 2002.04445: monogenic period equations

Source: https://arxiv.org/abs/2002.04445 (Gallas), abstract and Conclusions
Credit: @ASamSam

Row text (Monogenic period equations are cyclotomic polynomials): monogenic period equations coincide either
with cyclotomic polynomials, for `p = e + 1`, or with simple de Moivre reduced forms of cyclotomic polynomials,
for `p = 2 e + 1`. For `e ≥ 4`, we conjecture all monogenic period equations to be cyclotomic polynomials.

Reading choices:
* `p = e f + 1` is a prime. The period equation `ψ_e(x)` is the polynomial of degree `e` whose roots are the `e`
  Gaussian periods of `f` terms; `η` is the period `∑ ζ ^ x` over the nonzero `e`-th powers `x` modulo `p`, with
  `ζ = exp (2 π i / p)`. The other periods are its conjugates, so that the choice does not matter.
* The period equation is monogenic when its index is `1`, i.e. the discriminants of `ψ_e` and of the field
  `ℚ(η)` are equal, i.e. `ℤ[η]` is the ring of integers of `ℚ(η)`.
* In both cases of the abstract, `p = e + 1` and `p = 2 e + 1`, the period equation is monogenic. The paper
  conjectures that for `e ≥ 4` there are no other monogenic period equations (Conclusions: for all other values of
  `f` only non-monogenic period equations were found), i.e. that `f = 1` or `f = 2`.
-/

open scoped IntermediateField

namespace OMA.S_arxiv_2002_04445

/-- The Gaussian period `∑ ζ ^ x` over the nonzero `e`-th powers `x` modulo `p`, with `ζ = exp (2 π i / p)`. -/
noncomputable def period (p e : ℕ) [NeZero p] : ℂ :=
  open Classical in
  ∑ x : ZMod p with ∃ y : (ZMod p)ˣ, x = (y : ZMod p) ^ e, ZMod.stdAddChar x

/-- `ℤ[η]` is the ring of integers of `ℚ(η)`: every algebraic integer in `ℚ(η)` is in `ℤ[η]`. -/
def IsMonogenicGenerator (η : ℂ) : Prop :=
  ∀ x ∈ ℚ⟮η⟯, IsIntegral ℤ x → x ∈ Algebra.adjoin ℤ {η}

/-- Conjecture: for `e ≥ 4` and a prime `p = e f + 1`, if the period equation `ψ_e` is monogenic, then `f = 1` or
`f = 2`. -/
theorem main :
    ∀ (p e f : ℕ) [Fact p.Prime], 4 ≤ e → p = e * f + 1 →
      IsMonogenicGenerator (period p e) → f = 1 ∨ f = 2 := by
  sorry

end OMA.S_arxiv_2002_04445
