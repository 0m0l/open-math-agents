import Mathlib

/-!
# Why the cubic continued fraction gives the same Bring modulus equation

Source https://mathoverflow.net/questions/482157 by Tito Piezas III, Question IV
Related definitions https://mathoverflow.net/questions/481875, Sections I and IV
Credit @cole-dexter and GPT-6 via Codex

We take the identity between C and D in Section I and the Weber identity
in the linked question as given. We use the eta product normalizations of
g and G there. We ask for the algebraic reason the modulus equations agree,
using the actual eta functions at every point of the upper half-plane.
Here u is C cubed, H is D to the fourth power and T is the level-two eta
quotient. These functions are distinct from the quintic roots.

The target identifies the common parameter underlying the cubic formula
and the Weber modulus, recovers the precise modulus equations, and relates
the octics by inversion and the quartic by elimination of a sign. The
fourth powers erase branch choices. The question takes the solutions by
continued fractions as given and asks about the equations for the modulus.
-/

namespace OMA.S_mo_482157

open ModularForm UpperHalfPlane
noncomputable section

def cubic (z : ℂ) := eta z * eta (6*z)^3 / (eta (2*z) * eta (3*z)^3)
def D (z : ℂ) := eta z * eta (2*z) / (eta (3*z) * eta (6*z))
def T (z : ℂ) := (eta z / eta (2*z)) ^ 24
def fr (z : ℂ) := -1 / (6*z)
def u (z : ℂ) := (cubic z)^3
def v (z : ℂ) := 8 * u (fr z)
def H (z : ℂ) := D z ^ 4

/-- Weber eta ratios, i.e. 2^(1/4) times the eta-normalized g and G. -/
def a (z : ℂ) := eta (z/2) / eta z
def b (z : ℂ) := eta z ^ 2 / (eta (z/2) * eta (2*z))

/-- The elliptic modulus via the Weber eta product. -/
def k (z : ℂ) := 4 / (a z ^ 4 * b z ^ 8)

/-- Coefficients for the G-, g-, and cubic formulas respectively. -/
def c (z : ℂ) := (2 * a z ^ 8 - b z ^ 8) / b z ^ 2
def e (z : ℂ) := (a z ^ 8 - 2 * b z ^ 8) / a z ^ 2
def d (z : ℂ) := (H z + 27) / D z ^ 3

def quartic (w t : ℂ) := 4 * (t ^ 2 + 1) ^ 2 + w ^ 2 * t * (t ^ 2 - 1)

def octic (w t : ℂ) := 256 * t ^ 8 - 512 * t ^ 6 + (384 + w ^ 4) * t ^ 4 -
  (128 + w ^ 4) * t ^ 2 + 16

def cubicOctic (w t : ℂ) := 256 - 512 * t ^ 2 + (384 - w ^ 4) * t ^ 4 -
  (128 - w ^ 4) * t ^ 6 + 16 * t ^ 8

theorem main :
    (∀ z : ℂ, 0 < z.im → 1 / u z - 8 * u z = H z + 7) →
    (∀ z : ℂ, 0 < z.im → (b z ^ 8 - a z ^ 8) * (b z * a z) ^ 8 = 16) →
    (∀ z : ℂ, 0 < z.im →
      T z * u z * (1 + u z) ^ 3 = (1 - 8 * u z) ^ 3 ∧
      T z * k z ^ 4 = 256 * (1 - k z ^ 2) ∧
      d z ^ 4 = (T z + 64) ^ 2 / T z ∧
      quartic (e z) (k z) = 0 ∧ octic (c z) (k z) = 0 ∧ cubicOctic (d z) (k z) = 0 ∧
      (∀ w : ℂ, cubicOctic w (k z) = 0 ↔ w ^ 4 = d z ^ 4) ∧
      (∀ w : ℂ, octic w (k z) = 0 ↔ w ^ 4 = c z ^ 4)) ∧
    (∀ C E t : ℂ, E ^ 4 = -(C ^ 4) → t ≠ 0 →
      cubicOctic E t = t ^ 8 * octic C t⁻¹) ∧
    ∀ C E r t : ℂ, E ^ 4 = -(C ^ 4) → (t ^ 2 - 1) * r ^ 2 = t ^ 2 →
      octic C t = (t ^ 2 - 1) ^ 4 * quartic E r * quartic E (-r) := by
  sorry

end

end OMA.S_mo_482157
