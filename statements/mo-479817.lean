import Mathlib

namespace OMA.S_mo_479817

open NumberField
open scoped NumberField

/-- One quartic Diophantine equation with integer unknowns h and x₀ through xₙ. -/
def quartic (n : ℕ) (h : ℤ) (x : Fin (n+1) → ℤ) : ℤ :=
  (x 0 - h - 2)^2 + (h - (x (Fin.last n) - h))^2 +
    ∑ i : Fin n, (x i.succ - h - (x i.castSucc - h)^2)^2

def repeatedSquare (n : ℕ) : ℤ := 2 ^ (2 ^ n : ℕ)

theorem main :
    (∀ (n : ℕ) (h : ℤ) (x : Fin (n+1) → ℤ), quartic n h x = 0 ↔
      h = repeatedSquare n ∧ ∀ i, x i = h + repeatedSquare i.val) ∧
    (∀ n ≥ 9, (10 : ℤ)^100 ≤ repeatedSquare n) ∧
    (∀ (K : Type*) [Field K] [NumberField K] (d : ℕ)
      (b : Module.Basis (Fin d) ℤ (𝓞 K)) (x : Fin d → ℤ),
      let a : 𝓞 K := ∑ i, x i • b i
      |(RingOfIntegers.norm ℚ a : ℚ)| = 1 ↔
        ∃! t : Units.torsion K × (Fin (Units.rank K) → ℤ),
          a = ((t.1.val * ∏ i, Units.fundSystem K i ^ t.2 i : (𝓞 K)ˣ) : 𝓞 K)) := by
  sorry

end OMA.S_mo_479817
