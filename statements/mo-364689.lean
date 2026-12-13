import Mathlib

/-!
# Characters, centralizers and cosets

Source: https://mathoverflow.net/questions/364689

Every nonzero coefficient in the sum defining the class function
is the order of the simultaneous centralizer of x and y. The
remaining test only asks whether the centralizer of x can conjugate
the element x⁻¹y⁻¹xy² to y.
-/

namespace OMA.S_mo_364689

open scoped Classical

noncomputable def cosetCut {G : Type*} [Group G] [Fintype G] (x y : G) : Finset G :=
  Finset.univ.filter fun c => Commute c x ∧ Commute (c * y⁻¹) (x * y)

noncomputable def common {G : Type*} [Group G] [Fintype G] (x y : G) : Finset G :=
  Finset.univ.filter fun c => Commute c x ∧ Commute c y

theorem main : ∀ {G : Type*} [Group G] [Fintype G] (x y : G),
    (cosetCut x y).card =
      if ∃ c : G, Commute c x ∧ c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ = y
      then (common x y).card else 0 := by
  sorry

end OMA.S_mo_364689
