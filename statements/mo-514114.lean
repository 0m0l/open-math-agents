import Mathlib

/-!
# A genuine noncongruence cusp form satisfying the Deligne coefficient bound

Source: https://mathoverflow.net/questions/514114
Question by John Rached (CC BY-SA).
Credit: @Katsurado

The author's first question asks for a single example. The coefficient is
taken at infinity in the parameter exp(2πiτ/h), with the group's strict
width h. The constant in the coefficient bound may depend on the form and
on ε. Boundedness for all positive indices is equivalent to boundedness
as the index tends to infinity, since a finite prefix can be absorbed in
the constant. The author's second question asks for an expectation about
cohomology and does not specify a mathematical assertion.
-/

namespace OMA.S_mo_514114

noncomputable section

/-- The subgroup acting on the upper half-plane by real matrices. -/
def realImage (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ) :=
  Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)

/-- There is a finite-index noncongruence group and a cusp form on it whose
underlying function is modular for no congruence group of the same weight
and whose Fourier coefficients satisfy the stated bound for every ε > 0. -/
theorem main :
    ∃ (k : ℤ) (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)),
      Γ.FiniteIndex ∧ ¬ CongruenceSubgroup.IsCongruenceSubgroup Γ ∧
      ∃ f : CuspForm (realImage Γ) k,
        (∀ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ),
          CongruenceSubgroup.IsCongruenceSubgroup Δ →
          ∀ g : ModularForm (realImage Δ) k, ∃ z : UpperHalfPlane, f z ≠ g z) ∧
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
          ‖(UpperHalfPlane.qExpansion (realImage Γ).strictWidthInfty
            (fun z => f z)).coeff n‖ ≤ C * (n : ℝ) ^ (((k : ℝ) - 1 + ε) / 2)) := by
  sorry

end

end OMA.S_mo_514114
