import Mathlib
/-! # Electrons on a pancake ellipsoid
https://mathoverflow.net/questions/232304

Quantitative thin-limit result for the maximin problem: at any particle count,
the optimal squared separation on the oblate surface differs from the disk
packing optimum by at most the squared full thickness.
-/
namespace OMA.S_mo_232304

def planar (p q : ℝ × ℝ) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2

def diskLevels (n : ℕ) (a : ℝ) : Set ℝ := {d | ∃ p : Fin n → ℝ × ℝ,
  (∀ i, (p i).1^2 + (p i).2^2 ≤ a^2) ∧ ∀ i j, i ≠ j → d ≤ planar (p i) (p j)}

def surfaceLevels (n : ℕ) (a c : ℝ) : Set ℝ := {d | ∃ (p : Fin n → ℝ × ℝ) (z : Fin n → ℝ),
  (∀ i, (p i).1^2 + (p i).2^2 + a^2*(z i/c)^2 = a^2) ∧
  ∀ i j, i ≠ j → d ≤ planar (p i) (p j) + (z i-z j)^2}

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (a c : ℝ), 0 < c → c < a →
  sSup (diskLevels n a) ≤ sSup (surfaceLevels n a c) ∧
  sSup (surfaceLevels n a c) ≤ sSup (diskLevels n a) + 4*c^2 := by sorry
end OMA.S_mo_232304
