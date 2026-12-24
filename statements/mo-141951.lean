import Mathlib

/-!
Source: https://mathoverflow.net/questions/141951

Let `G` be a semisimple simply connected group over ℂ and let γ be a
ℂ[[t]]-point that is regular semisimple over ℂ((t)). The question asks
for the Néron defect at the identity of the ℂ[[t]]-centralizer of γ
and whether it can be related to the discriminant of γ.

We formalize a negative answer to determination by the discriminant alone.
Already for the semisimple simply connected group SL₂, two matrices with
determinant one and nonzero discriminant have equal discriminants and different
Néron defects. The defect is the length of the torsion in the cotangent module
at the identity. The cotangent module is given by its linear presentation below.
-/

namespace OMA.S_mo_141951

abbrev R := PowerSeries ℂ

/-- A matrix with entries a, b in the first row and c, d in the second row. -/
structure Matrix₂ where
  a : R
  b : R
  c : R
  d : R

noncomputable def det (g : Matrix₂) : R :=
  g.a * g.d - g.b * g.c

/-- For determinant one this is the characteristic-polynomial discriminant.
It agrees up to sign with the Weyl discriminant and is nonzero precisely
when the matrix is regular semisimple over the fraction field. -/
noncomputable def discriminant (g : Matrix₂) : R :=
  (g.a + g.d) ^ 2 - 4

abbrev LinearForms := R × R × R

def relation₁ (g : Matrix₂) : LinearForms :=
  (0, g.c, -g.b)

def relation₂ (g : Matrix₂) : LinearForms :=
  (g.b, g.d - g.a, 0)

def relation₃ (g : Matrix₂) : LinearForms :=
  (-g.c, 0, g.a - g.d)

/-- The determinant-one equation linearized at the identity makes the
diagonal increments opposite. With tangent matrix [[w/2, y], [z, -w/2]],
the linear terms in its commutator with g have coefficient rows
relation₁, relation₂, relation₃, and -relation₁ in the coordinates (w,y,z).
These rows present the pullback of the relative Kähler differentials to the
identity, including when the centralizer is not flat. -/
noncomputable def relations (g : Matrix₂) : Submodule R LinearForms :=
  Submodule.span R {relation₁ g, relation₂ g, relation₃ g}

abbrev Cotangent (g : Matrix₂) := LinearForms ⧸ relations g

noncomputable def defect (g : Matrix₂) : ℕ∞ :=
  Module.length R (Submodule.torsion R (Cotangent g))

theorem main :
    ∃ g h : Matrix₂, det g = 1 ∧ det h = 1 ∧
      discriminant g ≠ 0 ∧ discriminant h ≠ 0 ∧
      discriminant g = discriminant h ∧ defect g ≠ defect h := by
  sorry

end OMA.S_mo_141951
