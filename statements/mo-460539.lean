import Mathlib

/-!
Source: https://mathoverflow.net/questions/460539

For q = 2, take the Galois number field K = ℚ(ζ₃, √13). A primitive
third root of unity in K does not give the proposed coefficient morphism:
the source coefficients are trivial, but the natural Galois action on Kˣ
moves the selected root. This rules out the requested functorial
cohomology comparison via the two specified homomorphisms, whatever
the representation into SLₙ(F₂). The representations and the coefficient
morphism in the statement are those of `groupCohomology.map` in Mathlib.
-/

open Polynomial CategoryTheory

namespace OMA.S_mo_460539

noncomputable def thirdRootPolynomial : ℚ[X] := X ^ 2 + X + 1

noncomputable def definingPolynomial : ℚ[X] := thirdRootPolynomial * (X ^ 2 - C 13)

abbrev K := definingPolynomial.SplittingField

abbrev G := K ≃ₐ[ℚ] K

abbrev SL (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) (ZMod 2)

theorem main : IsGalois ℚ K ∧ FiniteDimensional ℚ K ∧
    ∃ ζ : Kˣ, IsPrimitiveRoot ζ 3 ∧
      (∃ σ : G, σ (ζ : K) ≠ (ζ : K)) ∧
      ∀ (n : ℕ) (ρ : G →* SL n),
        ¬ ∃ φ : Rep.res ρ (Rep.trivial ℤ (SL n) (ZMod 3)) ⟶ Rep.ofAlgebraAutOnUnits ℚ K,
          φ.hom (1 : ZMod 3) = Additive.ofMul ζ := by
  sorry

end OMA.S_mo_460539
