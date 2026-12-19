import Mathlib

namespace OMA.S_mo_97871

open scoped Pointwise

abbrev Lattice := Submodule ℤ ℂ

-- Multipliers inducing holomorphic group maps from ℂ/A to ℂ/B.
def hom (A B : Lattice) : Set ℂ := {z | z • A ≤ B}

noncomputable def degree (A B : Lattice) (z : ℂ) : ℕ :=
  (z • A).toAddSubgroup.relIndex B.toAddSubgroup

def cmOrder (l : ℕ) : Set ℂ :=
  {z | ∃ a b : ℤ, z = a + b * ((1 + Real.sqrt l * Complex.I) / 2)}

-- The quaternion model of the geometric endomorphism ring at j = 1728.
abbrev QAlg (l : ℕ) := QuaternionAlgebra ℚ (-1) 0 (-(l : ℚ))

def i (l : ℕ) : QAlg l := ⟨0, 1, 0, 0⟩
def frob (l : ℕ) : QAlg l := ⟨0, 0, 1, 0⟩

def endOrder (l : ℕ) : Subring (QAlg l) :=
  Subring.closure {i l, (1 / 2 : ℚ) • (1 + frob l)}

theorem main : ∀ (l : ℕ), l.Prime → l % 4 = 3 →
    (∀ (A B : Lattice) [DiscreteTopology A] [IsZLattice ℝ A]
        [DiscreteTopology B] [IsZLattice ℝ B],
      hom A A = cmOrder l → hom B B = cmOrder l →
      (¬ ∃ z : ℂ, z ≠ 0 ∧ z • A = B) →
      let r := ZLattice.covolume A / ZLattice.covolume B
      (¬ ∃ z : ℂ, hom A B = z • cmOrder l) ∧
      (∀ z ∈ hom A B, (degree A B z : ℝ) = r * Complex.normSq z) ∧
      ∃ u v : ℂ,
        hom A B = {z | ∃ a b : ℤ, z = a * u + b * v} ∧
        r * |u.re * v.im - u.im * v.re| = Real.sqrt l / 2 ∧
        4 * degree A B u < l + 1 ∧ 4 * degree A B v < l + 1) ∧
    (∀ q ∈ endOrder l, 4 * (q * star q).re < (l : ℚ) + 1 →
      q ∈ Subring.closure ({i l} : Set (QAlg l))) := by sorry

end OMA.S_mo_97871
