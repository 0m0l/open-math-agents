import Mathlib

/-! # Dividing a n-cochain by a 1-cochain
Source: https://mathoverflow.net/questions/195056 -/

namespace OMA.S_mo_195056

/-- A singular simplex is a continuous map from the standard real simplex. -/
abbrev Simplex (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  C(↑(stdSimplex ℝ (Fin (n + 1))), X)

/-- Values on singular simplices determine a real cochain by linear extension. -/
abbrev Cochain (X : Type*) [TopologicalSpace X] (n : ℕ) := Simplex X n → ℝ

def front (p q : ℕ) (i : Fin (p + 1)) : Fin (p + q + 1) := ⟨i, by omega⟩
def back (p q : ℕ) (i : Fin (q + 1)) : Fin (p + q + 1) := ⟨p + i, by omega⟩

noncomputable def faceMap {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) :
    Simplex (↑(stdSimplex ℝ (Fin (b + 1)))) a :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

/-- The Alexander–Whitney cup product on real singular cochains. -/
noncomputable def cup {X : Type*} [TopologicalSpace X] {p q : ℕ}
    (a : Cochain X p) (b : Cochain X q) : Cochain X (p + q) :=
  fun s => a (s.comp (faceMap (front p q))) * b (s.comp (faceMap (back p q)))

/-- The positive degree of beta is written as `1 + n`. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [PathConnectedSpace X]
    (n : ℕ) (α : Cochain X 1) (β : Cochain X (1 + n)),
    cup α β = 0 → ∃ γ : Cochain X n, β = cup α γ := by sorry

end OMA.S_mo_195056
