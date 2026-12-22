import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# The finite factors in Tate's functional equation over ℚ

Source: https://mathoverflow.net/questions/514072 (JustLikeNumberTheory)
Credit: @samuelkahessay

The explicit question takes the trivial character over ℚ and S = {∞}.
At a finite prime p the extension is ℚₚ over itself, with integer ring ℤₚ.
Use the cardinality of the residue ring modulo the different for its norm.
Peter Humphries pointed out the local different calculation in the comments.

The product is evaluated for every s. The equations with Gamma are stated
away from its poles and the pole of zeta, as in Mathlib's pointwise formula.
-/

namespace OMA.S_mo_514072

noncomputable def finiteFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
  let D := differentIdeal ℤ_[p.val] ℤ_[p.val]
  let χ : Ideal ℤ_[p.val] →* ℂˣ := 1
  (D.cardQuot : ℂ) ^ (s - 1 / 2) * ((χ D)⁻¹ : ℂˣ)

theorem main :
    (∀ (p : ℕ) [Fact p.Prime], differentIdeal ℤ_[p] ℤ_[p] = ⊤) ∧
    (∀ s : ℂ, HasProd (finiteFactor s) 1) ∧
    ∀ s : ℂ, (∀ n : ℕ, s ≠ -n) → s ≠ 1 →
      let arch := (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) *
        Complex.cos (Real.pi * s / 2) * Complex.Gamma s
      riemannZeta (1 - s) = arch * (∏' p, finiteFactor s p) * riemannZeta s ∧
      riemannZeta (1 - s) = arch * riemannZeta s := by
  sorry

end OMA.S_mo_514072
