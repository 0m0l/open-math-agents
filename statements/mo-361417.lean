import Mathlib

/-!
# Sections of non-reduced schemes
Source: https://mathoverflow.net/questions/361417

The asker wants an affine, irreducible, generically reduced complex scheme `X = Spec R` with an
embedded point and `X_red` non-singular of positive dimension, such that the closed immersion
`X_red -> X` has a retraction `X -> X_red` (question 1), and asks whether then `O_X` splits as
`O_red ⊕ I` with `I` a nilpotent ideal (question 2).

Claim: there is a finitely generated `ℂ`-algebra `R` such that
* `nilradical R` is prime (irreducible), the localization at it is reduced (generically reduced);
* some associated prime of `R` differs from the nilradical (an embedded point);
* `R / nilradical R ≅ ℂ[t]` (so `X_red` is the affine line, non-singular of dimension 1);
* there is a `ℂ`-algebra section `s : R/nilradical → R` of the quotient map (a morphism
  `X -> X_red` retracting `X_red -> X`), `R = range s ⊕ nilradical R` as `ℂ`-modules, and the nilradical
  is a nilpotent ideal (`nilradical R ^ 2 = 0`).
(The example is `ℂ[x,y]/(xy, y^2)`, realised as the trivial square-zero extension `ℂ[x] ⋉ ℂ[x]/(x)`.)
-/

namespace OMA.S_mo_361417

theorem main : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R),
    Algebra.FiniteType ℂ R ∧ ∃ _ : (nilradical R).IsPrime,
    IsReduced (Localization.AtPrime (nilradical R)) ∧
    (∃ p ∈ associatedPrimes R R, p ≠ nilradical R) ∧
    Nonempty ((R ⧸ nilradical R) ≃ₐ[ℂ] Polynomial ℂ) ∧
    ∃ s : (R ⧸ nilradical R) →ₐ[ℂ] R,
      (∀ a, Ideal.Quotient.mk (nilradical R) (s a) = a) ∧
      IsCompl (LinearMap.range s.toLinearMap) ((nilradical R).restrictScalars ℂ) ∧
      nilradical R ^ 2 = ⊥ := by
  sorry

end OMA.S_mo_361417
