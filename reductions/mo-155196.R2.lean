import OMAStatements.S_mo_155196

/-!
# MathOverflow 155196, finer split: quadrilateralate, take the three-point hulls, remove the degeneracy

This is a refinement of `reductions/mo-155196.R1.lean`.  R1 split the target into

* `H1` : every finite line arrangement extends to one whose bounded regions are interiors of
  convex hulls of four points ("quadrilateralate away from infinity"), and
* `H2` : such an arrangement extends further to one whose bounded regions are interiors of
  convex hulls of three *affinely independent* points.

R2 keeps `H1` and cuts `H2` into a combinatorial part and a degenerate-case part:

`H2` (here): the extension only has to produce, for every bounded region, *some* three points
whose convex hull has that region as its interior.  No non-degeneracy is asked for: the three
points may coincide or be collinear, and then the interior is empty.

`H3`: a nonempty interior of the convex hull of three points in the plane forces those three
points to be affinely independent.  This is the only place where the two-dimensionality is
used: a degenerate triple lies on an affine line, a proper affine subspace of
`EuclideanSpace ℝ (Fin 2)`, whose interior is empty; equivalently
`interior_convexHull_nonempty_iff_affineSpan_eq_top` plus
`affineIndependent_iff_not_collinear` and a finrank count.  So `H3` is a standalone geometric
lemma, proved in `proofs/mo-155196.R2.H3.lean`, and `H2 ∧ H3` is exactly R1's `H2`.

`main` is still bookkeeping: run `H1`, feed its per-region conclusion to `H2`; for each
bounded region `x` and the three points `v` produced by `H2`, the region is nonempty
(`mem_connectedComponentIn`), so its interior is nonempty, and `H3` upgrades `v` to an
affinely independent triple.
-/

namespace OMA.R_mo_155196_R2

open OMA.S_mo_155196

def H1 : Prop :=
  ∀ lines : Set (AffineSubspace ℝ Plane),
    lines.Finite → (∀ L ∈ lines, IsLine L) →
      ∃ ext : Set (AffineSubspace ℝ Plane),
        ext.Finite ∧ lines ⊆ ext ∧ (∀ L ∈ ext, IsLine L) ∧
          ∀ x ∈ OMA.S_mo_155196.Complement ext,
            Bornology.IsBounded
                (connectedComponentIn (OMA.S_mo_155196.Complement ext) x) →
              ∃ v : Fin 4 → Plane,
                connectedComponentIn (OMA.S_mo_155196.Complement ext) x =
                  interior (convexHull ℝ (Set.range v))

def H2 : Prop :=
  ∀ lines : Set (AffineSubspace ℝ Plane),
    lines.Finite → (∀ L ∈ lines, IsLine L) →
      (∀ x ∈ OMA.S_mo_155196.Complement lines,
        Bornology.IsBounded
            (connectedComponentIn (OMA.S_mo_155196.Complement lines) x) →
          ∃ v : Fin 4 → Plane,
            connectedComponentIn (OMA.S_mo_155196.Complement lines) x =
              interior (convexHull ℝ (Set.range v))) →
        ∃ ext : Set (AffineSubspace ℝ Plane),
          ext.Finite ∧ lines ⊆ ext ∧ (∀ L ∈ ext, IsLine L) ∧
            ∀ x ∈ OMA.S_mo_155196.Complement ext,
              Bornology.IsBounded
                  (connectedComponentIn (OMA.S_mo_155196.Complement ext) x) →
                ∃ v : Fin 3 → Plane,
                  connectedComponentIn (OMA.S_mo_155196.Complement ext) x =
                    interior (convexHull ℝ (Set.range v))

def H3 : Prop :=
  ∀ v : Fin 3 → Plane,
    (interior (convexHull ℝ (Set.range v))).Nonempty → AffineIndependent ℝ v

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_155196.main := by
  intro h1 h2 h3 lines hfin hline
  obtain ⟨ext, hfin₁, hsub₁, hline₁, hquad⟩ := h1 lines hfin hline
  obtain ⟨ext₂, hfin₂, hsub₂, hline₂, htri⟩ := h2 ext hfin₁ hline₁ hquad
  refine ⟨ext₂, hfin₂, hsub₁.trans hsub₂, hline₂, ?_⟩
  intro x hx hb
  obtain ⟨v, hv⟩ := htri x hx hb
  have hxint : x ∈ interior (convexHull ℝ (Set.range v)) := by
    rw [← hv]
    exact mem_connectedComponentIn hx
  exact ⟨v, h3 v ⟨x, hxint⟩, hv⟩

end OMA.R_mo_155196_R2
