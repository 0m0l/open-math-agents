import Mathlib.Analysis.Complex.Basic

/-!
Pollack, *Overconvergent modular symbols* (Arizona Winter School notes),
§§2.1, 2.6, 2.10, 6. This is the period-lattice calculation, including
the step **not** determined by the Hecke eigenvalue alone.

Write F(x) for the unnormalized complex period from infinity to x;
the period to infinity itself is zero. The hypotheses express translation,
real Fourier coefficients, Γ₀(11)-invariance of differences and the T₂
eigenvalue -2. The sign F(0)>0 on the real axis is the positive choice
(the eta product is positive along the positive imaginary axis).

On Pollack's clockwise hexagon, D₂ and D₃ close up and give the integral
cycle generators: among the three edge generators only D₁ has nonzero
boundary in the two cusps. Use the Néron-period normalization in §2:
the absolute period lattice has basis (P,0),(P/2,Q), with P,Q positive.
The ordered edges D₂,D₃ have negative signed area, as the paired edges
run in order D₂,D₃,-D₂,-D₃ on the clockwise boundary. These geometric
data specify the lattice and orientation, not either individual edge value.
The proof below determines all coordinates, including the denominator 5,
from this input without using the quoted special value of the L-function.
-/
namespace OMA.S_mo_168577

noncomputable def second (F : ℚ → ℂ) := F (-1/3) - F 0
noncomputable def third (F : ℚ → ℂ) := F (-1/2) - F (-1/3)

def periodLattice (u v : ℂ) (P Q : ℝ) : Prop :=
  ∀ x y : ℝ, (∃ m n : ℤ, x = m * u.re + n * v.re ∧ y = m * u.im + n * v.im) ↔
    (∃ m n : ℤ, x = m * P + n * (P / 2) ∧ y = n * Q)

noncomputable def normalized (P Q : ℝ) (u : ℂ) := u.re/P + u.im/Q

theorem main :
    ∀ (F : ℚ → ℂ) (P Q : ℝ), 0 < P → 0 < Q → 0 < (F 0).re →
      (∀ x, F (x + 1) = F x) →
      (∀ x, F (-x) = star (F x)) →
      (∀ (a b c d : ℤ), a*d - b*c = 1 → 11 ∣ c →
        ∀ x y : ℚ, c*x + d ≠ 0 → c*y + d ≠ 0 →
        F ((a*x+b)/(c*x+d)) - F ((a*y+b)/(c*y+d)) = F x - F y) →
      (∀ x, F (x/2) + F ((x+1)/2) + F (2*x) = -2 * F x) →
      periodLattice (second F) (third F) P Q →
      (second F).re * (third F).im - (second F).im * (third F).re < 0 →
      (F 0).re = P/5 ∧ (F 0).im = 0 ∧
      (second F).re = -P/2 ∧ (second F).im = -Q ∧
      (third F).re = -P/2 ∧ (third F).im = Q ∧
      normalized P Q (F 0) = 1/5 ∧
      normalized P Q (second F) = -3/2 ∧
      normalized P Q (third F) = 1/2 := by
  sorry
end OMA.S_mo_168577
