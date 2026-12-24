import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Torsion
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Int.Defs

namespace OMA.S_arxiv_2407_09881

/-- Lemma A.3 in group-theoretic form. The meridian and longitude commute.
The integer abelianization detects the image of the meridian and kills the image of the longitude. -/
theorem main : ∀ (G H : Type) [Group G] [Group H] [IsMulTorsionFree H]
    (φ : G →* H) (χ : H →* Multiplicative ℤ) (μ lon : G),
    Commute μ lon → χ (φ μ) ≠ 1 → χ (φ lon) = 1 → φ lon ≠ 1 →
    Nonempty (Multiplicative (ℤ × ℤ) ≃* ↥((Subgroup.closure {μ, lon}).map φ)) := by
  sorry

end OMA.S_arxiv_2407_09881
