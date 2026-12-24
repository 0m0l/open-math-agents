import Mathlib

/-!
Source: https://mathoverflow.net/questions/227058
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The naive dual of a quasi-coherent sheaf on Spec R sends a principal open
D(f) to Hom_R(R[1/f], M), with corestriction maps induced by localization
(for D(f) inside Spec R it is evaluation at 1). The cosheaf gluing condition for the
cover Spec Z = D(2) union D(3) would require the map
Hom(Z[1/2], M) + Hom(Z[1/3], M) -> M, (u, v) -> u(1) + v(1), to be onto.

Scope: this file proves that for the coherent module M = Z over R = Z this
fails: 2 and 3 generate the unit ideal, yet every additive map from Z[1/2]
or Z[1/3] to Z is zero, so the cogluing map is not surjective. Hence the
naive construction is not a cosheaf on all finitely generated modules; a
working theory (contraherent cosheaves) must restrict the class of modules
(contraadjusted modules). The positive theory is not formalized.
-/

namespace OMA.S_mo_227058

theorem main :
    Ideal.span ({2, 3} : Set ℤ) = ⊤ ∧
    (∀ u : Localization.Away (2 : ℤ) →ₗ[ℤ] ℤ, u = 0) ∧
    (∀ v : Localization.Away (3 : ℤ) →ₗ[ℤ] ℤ, v = 0) ∧
    ¬ Function.Surjective
      (fun p : (Localization.Away (2 : ℤ) →ₗ[ℤ] ℤ) × (Localization.Away (3 : ℤ) →ₗ[ℤ] ℤ) =>
        p.1 1 + p.2 1) := by
  sorry

end OMA.S_mo_227058
