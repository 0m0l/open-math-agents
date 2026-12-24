import Mathlib

/-!
# How many Hecke operators span the Hecke algebra?

Source: https://mathoverflow.net/questions/42815
Credit: @bufoproover

Let Γ be a congruence subgroup of SL₂(ℤ), meaning that it contains the
principal congruence subgroup Γ(N) for some positive integer N, and let k ≥ 1
be an integer. For a complex modular form f in Mₖ(Γ), let aₙ(f) be the
coefficient of qⁿ in its expansion at ∞, with n starting at zero and
q = exp(2πiz/w). Here w is the strict width at ∞: the least positive
integer such that the matrix with rows (1, w) and (0, 1) belongs to Γ.
Mathlib takes the level of f to be the image of Γ in GL₂(ℝ).

The usual Sturm bound includes the constant coefficient. The question is
whether there is an effective upper bound S′, depending only on k and the
index [SL₂(ℤ) : Γ], such that every f in Mₖ(Γ) with aₙ(f) = 0 for
1 ≤ n ≤ S′ is zero, with no condition on a₀(f). A solution is a single
total computable function of the positive weight and the index giving a
natural-number cutoff; it need not give the least cutoff. The positive
integer k is passed to this function as a natural number.

For Γ₀(N) and Γ₁(N), the source gives the equivalent formulation that the
Hecke algebra acting on Mₖ(Γ) is spanned by T₁, …, T_{S′}.
-/

namespace OMA.S_mo_42815

theorem main :
    ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧
      ∀ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)),
        (∃ N : ℕ, 0 < N ∧ CongruenceSubgroup.Gamma N ≤ Γ) →
        ∀ (k : ℤ), 1 ≤ k →
          let G := Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) Γ
          ∀ (f : ModularForm G k),
            (∀ n : ℕ, 1 ≤ n → n ≤ B k.toNat Γ.index →
              PowerSeries.coeff n (UpperHalfPlane.qExpansion G.strictWidthInfty ⇑f) = 0) →
            f = 0 := by
  sorry

end OMA.S_mo_42815
