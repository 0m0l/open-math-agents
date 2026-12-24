import OMAReductions.R_mo_497162_R1

/-!
Split the higher-dimensional branch `mo-497162.R1.H2` (`2 ≤ n`) into:
- `H1`: complex surface fibers (`n = 2`).
- `H2`: fiber dimension at least three (`3 ≤ n`).
-/

namespace OMA.R_mo_497162_R1_H2_R1

open OMA.S_mo_497162 (Atlas ComplexAtlas HasKahlerForm Semistable
  ProjectiveCentralFiber IsFiber)

/-- The complex surface case (`n = 2`). -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    (A : Atlas 3 X) (B : Atlas 2 M) (π : X → ℂ),
    ComplexAtlas A → ComplexAtlas B → Semistable A π → ProjectiveCentralFiber A π →
    (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ < ε → IsFiber B A π t) → HasKahlerForm B

/-- The higher-dimensional case (`3 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    (A : Atlas (n + 1) X) (B : Atlas n M) (π : X → ℂ),
    3 ≤ n → ComplexAtlas A → ComplexAtlas B → Semistable A π → ProjectiveCentralFiber A π →
    (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ < ε → IsFiber B A π t) → HasKahlerForm B

theorem main : H1 → H2 → OMA.R_mo_497162_R1.H2 := by
  intro h1 h2 n X _ _ _ M _ _ _ A B π hn hA hB hs hp hf
  by_cases hn2 : n = 2
  · subst n
    exact h1 X M A B π hA hB hs hp hf
  · exact h2 n X M A B π (by omega) hA hB hs hp hf

end OMA.R_mo_497162_R1_H2_R1
