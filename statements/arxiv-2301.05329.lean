import Mathlib

/-!
# Gauss sums at coprime conductors

Jennifer Berg, Nathan C. Ryan and Matthew P. Young, *Vanishing of Quartic and Sextic
Twists of L-functions*, Lemma 3.10, equation (3.16).
https://arxiv.org/abs/2301.05329

The Gauss sum of the product of Dirichlet characters of coprime conductors
factors as the product of the individual Gauss sums times the two cross
evaluations. The multiplicative character product is specified via the
Chinese remainder identification, with the standard positive additive character.
-/

namespace OMA.S_arxiv_2301_05329

theorem main : ∀ (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m * n)]
    (h : m.Coprime n) (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n)
    (χ : DirichletCharacter ℂ (m * n))
    (_h₁ : χ₁.IsPrimitive) (_h₂ : χ₂.IsPrimitive) (_hχ : χ.IsPrimitive)
    (hprod : ∀ x, χ x =
      χ₁ ((ZMod.chineseRemainder h x).1) * χ₂ ((ZMod.chineseRemainder h x).2)),
    gaussSum χ ZMod.stdAddChar =
      χ₂ (m : ZMod n) * χ₁ (n : ZMod m) *
        gaussSum χ₁ ZMod.stdAddChar * gaussSum χ₂ ZMod.stdAddChar := by
  sorry

end OMA.S_arxiv_2301_05329
