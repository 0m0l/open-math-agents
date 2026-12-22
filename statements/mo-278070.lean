import Mathlib

/-!
# Non-atomicity of submeasures associated to analytic P-ideals

Source: https://mathoverflow.net/questions/278070
Credit: @jaredwilder

READING CHOICES:
- The positive integers of the source are reindexed by Nat; changing the initial index does not affect tail limits.
- The codomain [0, infinity] is Mathlib's ENNReal, written ENNReal.
- Monotonicity and subadditivity are stated on all subsets of Nat, as in the source.
- Lower semicontinuity is the supremum over finite initial segments, exactly the limit of their monotone values.
- The tail norm is the infimum of the decreasing tail submeasure values, exactly their limit.
- The claim asks for a subset B of every A satisfying the stated positive, bounded, finite tail hypothesis.
- The phrase is it true that denotes the universal existence proposition; its negation is the disproof.
- Strict inequalities in the question remain strict, and A need not be a proper subset of Nat.
- No additional atomlessness or normalized singleton-value hypothesis is imposed, because the source imposes none.
-/

namespace OMA.S_mo_278070

noncomputable def tailNorm (φ : Set ℕ → ENNReal) (A : Set ℕ) : ENNReal :=
  ⨅ n : ℕ, φ (A \ Set.Iic n)

/-- Every positive finite-tail set for every lower semicontinuous submeasure
admits a subset with a strictly intermediate positive tail norm. -/
theorem main :
    ∀ φ : Set ℕ → ENNReal,
      φ ∅ = 0 →
      (∀ S T : Set ℕ, S ⊆ T → φ S ≤ φ T) →
      (∀ S T : Set ℕ, φ (S ∪ T) ≤ φ S + φ T) →
      (∀ S : Set ℕ, φ S = ⨆ n : ℕ, φ (S ∩ Set.Iic n)) →
      ∀ A : Set ℕ, 0 < tailNorm φ A →
        tailNorm φ A ≤ φ A → φ A < ⊤ →
        ∃ B : Set ℕ, B ⊆ A ∧
          0 < tailNorm φ B ∧ tailNorm φ B < tailNorm φ A := by
  sorry

end OMA.S_mo_278070
