import Mathlib

/-! # Surface Area of a Superellipsoid
https://mathoverflow.net/questions/349306

We use the ordinary Euclidean parametric surface area and even powers for the
closed polynomial superellipsoid. -/
namespace OMA.S_mo_349306
open MeasureTheory

def triangle : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}
def sgn (i : Bool) : ℝ := if i then 1 else -1
noncomputable def curve (a m : ℝ) (u : ℝ) := a * u ^ m⁻¹
noncomputable def rate (a m : ℝ) (u : ℝ) := a * (m⁻¹ * u ^ (m⁻¹ - 1))
noncomputable def chart (a b c m n p u v : ℝ) : Fin 3 → ℝ :=
  ![curve a m u, curve b n v, curve c p (1-u-v)]

noncomputable def patchArea (F : ℝ → ℝ → Fin 3 → ℝ) : ENNReal :=
  ∫⁻ q in triangle, ENNReal.ofReal (Real.sqrt (∑ l : Fin 3,
    (crossProduct (deriv (fun u => F u q.2) q.1) (deriv (F q.1) q.2) l)^2))

noncomputable def surfaceArea (a b c : ℝ) (m n p : ℕ) : ENNReal :=
  ∑ i : Bool, ∑ j : Bool, ∑ k : Bool,
    patchArea (chart (sgn i * a) (sgn j * b) (sgn k * c) m n p)

theorem main : ∀ (a b c : ℝ) (m n p : ℕ), 0 < a → 0 < b → 0 < c →
  2 ≤ m → 2 ≤ n → 2 ≤ p → Even m → Even n → Even p →
  m ≠ n → n ≠ p → m ≠ p → a ≠ b → b ≠ c → a ≠ c →
  (∀ x y z : ℝ, (x/a)^m + (y/b)^n + (z/c)^p = 1 ↔
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧
      |x| = curve a m u ∧ |y| = curve b n v ∧ |z| = curve c p (1-u-v)) ∧
  surfaceArea a b c m n p = 8 * ∫⁻ q in triangle, ENNReal.ofReal (Real.sqrt
    ((rate b n q.2 * rate c p (1-q.1-q.2))^2 +
     (rate a m q.1 * rate c p (1-q.1-q.2))^2 + (rate a m q.1 * rate b n q.2)^2)) := by sorry

end OMA.S_mo_349306
