import Mathlib

/-!
# Extending Frobenius after a finite valued-field extension

Source: https://mathoverflow.net/questions/116919
Credit: @romechenko

The fields have nonarchimedean norms extending the p-adic norm.
Congruence on the residue field is the strict unit-ball condition
on differences. The extension can lift a positive iterate of the
given endomorphism, in which case its residue action is that power
of Frobenius.
-/

namespace OMA.S_mo_116919

def LiftsPower {K : Type*} [NormedField K] (q : ℕ) (σ : K →+* K) : Prop :=
  ∀ x : K, ‖x‖ ≤ 1 → ‖σ x‖ ≤ 1 ∧ ‖σ x - x ^ q‖ < 1

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [CompleteSpace K]
      [IsUltrametricDist K] [Algebra ℚ_[p] K],
      (∀ a : ℚ_[p], ‖algebraMap ℚ_[p] K a‖ = ‖a‖) →
      ∀ σ : K →+* K, LiftsPower p σ →
      ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L]
        [FiniteDimensional K L],
        (∀ a : K, ‖algebraMap K L a‖ = ‖a‖) →
        ∃ (M : Type) (hM : NormedField M), letI := hM
          ∃ hA : Algebra L M, letI := hA
            IsUltrametricDist M ∧ FiniteDimensional L M ∧
            (∀ b : L, ‖algebraMap L M b‖ = ‖b‖) ∧
            ∃ (e : ℕ) (τ : M →+* M), 0 < e ∧ LiftsPower (p ^ e) τ ∧
              ∀ a : K,
                τ (algebraMap L M (algebraMap K L a)) =
                  algebraMap L M (algebraMap K L ((σ^[e]) a)) := by
  sorry

end OMA.S_mo_116919
