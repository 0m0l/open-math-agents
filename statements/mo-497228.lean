import Mathlib
open scoped ContDiff
noncomputable section
namespace OMA.S_mo_497228
namespace MO
abbrev E (n : ℕ) := Fin n → ℝ
abbrev VF (n : ℕ) := E n → E n
variable {n m : ℕ}
def dil (a : Fin n → ℕ) (t : ℝ) (x : E n) : E n := fun i => t ^ a i * x i
-- Coordinate form of Dδ_t · Y = t^d Y ∘ δ_t.
def homog (a : Fin n → ℕ) (d : ℕ) (Y : VF n) : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ x i, t ^ d * Y (dil a t x) i = t ^ a i * Y x i
inductive Gen (X : Fin m → VF n) : ℕ → VF n → Prop
  | base (i : Fin m) : Gen X 1 (X i)
  | zero (d : ℕ) : Gen X d 0
  | add {d Y Z} : Gen X d Y → Gen X d Z → Gen X (d) (Y + Z)
  | smul {d Y} (c : ℝ) : Gen X d Y → Gen X d (c • Y)
  | br {d e Y Z} : Gen X d Y → Gen X e Z → Gen X (d+e) (VectorField.lieBracket ℝ Y Z)
def words (X : Fin m → VF n) (d : ℕ) : Submodule ℝ (VF n) where
  carrier := {Y | Gen X d Y}
  zero_mem' := Gen.zero d
  add_mem' := Gen.add
  smul_mem' := fun c _ h => Gen.smul c h
def ev (x : E n) : VF n →ₗ[ℝ] E n := LinearMap.proj x
def flag (L : ℕ → Submodule ℝ (VF n)) (x : E n) (j : ℕ) : Submodule ℝ (E n) :=
  ⨆ d ≤ j, (L d).map (ev x)
-- Extending the sum past the first full flag adds only zero terms.
def maximal (a : Fin n → ℕ) (L : ℕ → Submodule ℝ (VF n)) (x : E n) : Prop :=
  ∃ r : ℕ, flag L x r = ⊤ ∧
    (∑ j ∈ Finset.range r, (j+1) * (Module.finrank ℝ (flag L x (j+1)) -
      Module.finrank ℝ (flag L x j))) = ∑ i, a i
end MO
open MO
theorem main : ∀ (n m : ℕ) (hn : 2 ≤ n) (a : Fin n → ℕ),
    (∀ i, 0 < a i) → a ⟨0, by omega⟩ = 1 → Monotone a →
    ∀ X : Fin m → VF n, (∀ j, ContDiff ℝ ∞ (X j) ∧ homog a 1 (X j)) →
    LinearIndependent ℝ X → (⨆ d, (words X d).map (ev 0)) = ⊤ →
    ∀ p q : E n, maximal a (words X) p → maximal a (words X) q →
    ∃ T : E n ≃ E n, ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ T.symm ∧ T p = q ∧
      ∀ j x, fderiv ℝ T x (X j x) = X j (T x) := by sorry
end OMA.S_mo_497228
