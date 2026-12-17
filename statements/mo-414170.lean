import Mathlib

/-!
# Combinatorial fiber bundles

Source: https://mathoverflow.net/questions/414170
Credit: @samuelkahessay

We answer the source's explicit yes/no question, "Is this a correct
combinatorial representation of fiber bundles?" The proposed data in
steps (1)-(4) are insufficient. A counterexample uses the same fixed
triangulated base (the octahedron boundary) and the same fiber (a circle)
for both bundles.

Take equivalence classes of sequences from the fixed fiber triangulation
back to itself. Concatenation, empty sequence, and reversal make a group.
We allow *any* such group G. As in (3), the composition around each
triangle must be equivalent to the empty sequence. No choice of a filling
of the triangle is recorded in the four rules. A classification would in
particular allow a choice of one code per bundle, with equivalent codes
implying isomorphic bundles. We disprove even this necessary condition.
The question about other approaches to bundles is independent.
-/

namespace OMA.S_mo_414170

/-- The boundary of the solid octahedron in ℝ³, with ℂ for the last two
coordinates. Its eight closed faces are the portions in the eight octants. -/
abbrev Base := {p : ℝ × ℂ // |p.1| + (|p.2.re| + |p.2.im|) = 1}

/-- One vertex for each signed coordinate axis. -/
abbrev Vertex := Fin 3 × Bool

/-- Two vertices lie on a common face iff they are not antipodes.
Three vertices lie on a common face iff each pair does. -/
def Together (i j : Vertex) : Prop := i.1 ≠ j.1 ∨ i = j

/-- Oriented edge labels. Nonedges are ignored. We include degenerate
triangles, imposing identity labels on loops and reversal by inversion. -/
def Valid {G : Type*} [Group G] (f : Vertex → Vertex → G) : Prop :=
  ∀ i j l, Together i j → Together j l → Together i l → f i j * f j l = f i l

/-- Rule (4), with one change at each vertex. This is precisely a finite
sequence of vertex changes since changes at distinct vertices commute. -/
def Related {G : Type*} [Group G] (f g : Vertex → Vertex → G) : Prop :=
  ∃ u : Vertex → G, ∀ i j, Together i j → g i j = (u i)⁻¹ * f i j * u j

/-- Circle bundles presented by open covers and continuous changes of
coordinates satisfying the cocycle law, with Mathlib's total spaces. -/
abbrev Atlas := Σ ι : Type, FiberBundleCore ι Base Circle

def Isomorphic (P Q : Atlas) : Prop :=
  ∃ e : P.2.TotalSpace ≃ₜ Q.2.TotalSpace, ∀ x, Q.2.proj (e x) = P.2.proj x

theorem main : ∀ (G : Type*) [Group G],
    ¬ ∃ encode : Atlas → Vertex → Vertex → G,
      (∀ P, Valid (encode P)) ∧
      ∀ P Q, Related (encode P) (encode Q) → Isomorphic P Q := by
  sorry

end OMA.S_mo_414170
