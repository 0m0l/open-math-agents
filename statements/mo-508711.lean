import Mathlib

/-!
# Volume of the half-maximum overlap set for cone sectors

Source: https://mathoverflow.net/questions/508711

The question asks for the volume lower bound for the set Ω on which the overlap
count F is at least half its essential supremum. At scale `h = 2^(-j/2)`,
use the closed angular intervals `[(ν-1)h, νh]` and the closed radial intervals
`[1+nh, 1+(n+1)h]`. Thicken each lifted patch by the closed Euclidean ball
of radius `h²`. A pair of patches contributes when the point is in their
Minkowski sum and the index separation is in the dyadic band
`[2^k, 2^(k+1))`, the convention here for the source's `∼ 2^k`.

The claimed lower bound is that a single constant `C > 0` satisfies
`Vol(Ω) ≥ C (2^k)^2 h^3` for all scales and all allowed radial indices.
We write the Minkowski sum test as a distance at most `2h²` from a sum
of two unthickened points. In Euclidean space the sum of two closed
balls of radius `h²` is the closed ball of radius `2h²`.
-/

namespace OMA.S_mo_508711

open MeasureTheory
open scoped ENNReal

abbrev Point := ℝ × ℂ

noncomputable def unitPoint (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

noncomputable def scale (j : ℕ) : ℝ := 1 / Real.sqrt ((2 : ℝ) ^ j)

noncomputable def sectorIndices (h : ℝ) : Finset ℕ :=
  Finset.Icc 1 ⌊Real.pi / (2 * h)⌋₊

def inSector (h : ℝ) (i : ℕ) (a : ℝ) : Prop :=
  ((i : ℝ) - 1) * h ≤ a ∧ a ≤ (i : ℝ) * h

def inAnnulus (h : ℝ) (n : ℕ) (r : ℝ) : Prop :=
  1 + (n : ℝ) * h ≤ r ∧ r ≤ 1 + ((n : ℝ) + 1) * h

def nearSum (h : ℝ) (p : Point) (t : ℝ) (z : ℂ) : Prop :=
  (p.1 - t) ^ 2 + ‖p.2 - z‖ ^ 2 ≤ (2 * h ^ 2) ^ 2

def hit (h : ℝ) (n n' i i' : ℕ) (p : Point) : Prop :=
  ∃ a b r s : ℝ, inSector h i a ∧ inSector h i' b ∧
    inAnnulus h n r ∧ inAnnulus h n' s ∧
    nearSum h p (r + s) ((r : ℂ) * unitPoint a + (s : ℂ) * unitPoint b)

def separation (i i' : ℕ) : ℕ := (i - i') + (i' - i)

noncomputable def hits (h : ℝ) (n n' D : ℕ) (p : Point) : Finset (ℕ × ℕ) := by
  classical
  exact ((sectorIndices h).product (sectorIndices h)).filter fun ij =>
    D ≤ separation ij.1 ij.2 ∧ separation ij.1 ij.2 < 2 * D ∧
      hit h n n' ij.1 ij.2 p

noncomputable def overlap (h : ℝ) (n n' D : ℕ) (p : Point) : ℝ≥0∞ :=
  ((hits h n n' D p).card : ℝ≥0∞)

noncomputable def halfMax (h : ℝ) (n n' D : ℕ) : Set Point :=
  {p | (1 / 2 : ℝ≥0∞) * essSup (overlap h n n' D) volume ≤ overlap h n n' D p}

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ j k n n' : ℕ, (n : ℝ) ≤ 1 / scale j → (n' : ℝ) ≤ 1 / scale j →
        ENNReal.ofReal (C * ((2 : ℝ) ^ k) ^ 2 * (scale j) ^ 3) ≤
          volume (halfMax (scale j) n n' (2 ^ k)) := by
  sorry

end OMA.S_mo_508711
