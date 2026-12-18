import Mathlib

/-!
# A relation on triplets of points in the plane

Source: https://mathoverflow.net/questions/97284

On the Riemann sphere, the six-point sets with the circle-intersection property of the question
are the Möbius images of X0 = {∞, 0, 1, -1, i, -i}. The question asks which Möbius
transformations leave X0 invariant, and in how many such configurations a given triple of
distinct points lies. `main` answers both: the maps preserving X0 are exactly the 24 maps
z ↦ u z, z ↦ u / z and z ↦ u (z + w) / (z - w) with u, w ∈ {1, -1, i, -i} (the rotation group
of the octahedron with vertices X0), and every triple of distinct points of the sphere lies in
exactly 5 configurations. Möbius transformations are the maps z ↦ g • z for g ∈ GL(2, ℂ).
-/

open OnePoint Complex

namespace OMA.S_mo_97284

/-- The configuration X0 = {∞, 0, 1, -1, i, -i}. -/
noncomputable def X0 : Set (OnePoint ℂ) :=
  {∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ),
    ((I : ℂ) : OnePoint ℂ), ((-I : ℂ) : OnePoint ℂ)}

/-- Möbius transformations of the Riemann sphere. -/
noncomputable def moebius : Set (OnePoint ℂ → OnePoint ℂ) :=
  Set.range fun g : GL (Fin 2) ℂ => fun x => g • x

/-- The configurations: Möbius images of X0. -/
noncomputable def configs : Set (Set (OnePoint ℂ)) :=
  {Y | ∃ f ∈ moebius, Y = f '' X0}

/-- The fourth roots of unity. -/
noncomputable def U4 : Set ℂ := {1, -1, I, -I}

/-- Matrices of z ↦ u z, z ↦ u / z and z ↦ u (z + w) / (z - w) with u, w fourth roots of unity. -/
noncomputable def octahedral : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {M | ∃ u ∈ U4, ∃ w ∈ U4,
    M = !![u, 0; 0, 1] ∨ M = !![0, u; 1, 0] ∨ M = !![u, u * w; 1, -w]}

theorem main :
    {f ∈ moebius | f '' X0 = X0} =
        {f | ∃ g : GL (Fin 2) ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral ∧
          f = fun x => g • x} ∧
      {f ∈ moebius | f '' X0 = X0}.ncard = 24 ∧
      ∀ a b c : OnePoint ℂ, a ≠ b → a ≠ c → b ≠ c →
        {Y ∈ configs | a ∈ Y ∧ b ∈ Y ∧ c ∈ Y}.ncard = 5 := by
  sorry

end OMA.S_mo_97284
