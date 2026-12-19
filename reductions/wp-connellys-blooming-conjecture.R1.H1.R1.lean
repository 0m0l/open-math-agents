import OMAReductions.R_wp_connellys_blooming_conjecture_R1
import Mathlib.Algebra.MvPolynomial.Eval

-- Reduction wp-connellys-blooming-conjecture.R1.H1.R1 of step wp-connellys-blooming-conjecture.R1.H1
-- Credit: @samuelmichelich

/-!
The first hypothesis describes the rigid, overlap-free placements by finitely many
real coordinates. Compatibility, rigidity and collisions can be tested by
existential witnesses of a violation. The triangle vertices of the facet-aligned
cover give natural coordinates. Their evaluation is isometric by the anchor lemma
of wp-connellys-blooming-conjecture.R1.H2.R1.

The second hypothesis is the Tarski–Seidenberg projection step followed by
a finite disjunctive normal form for the complement.

The third hypothesis is the finite open-cell form of semialgebraic triangulation.
See Coste, An Introduction to O-minimal Geometry, Theorem 4.4, at
https://arxiv.org/abs/2611.32426. Apply compatible triangulation to the closure
after a semialgebraic homeomorphism into a bounded cube. The chosen open simplices
satisfy the displayed segment property because their interior barycentric
coordinates are positive and closure coordinates are nonnegative.

For a finite family of such cells, a sufficiently small ball about x avoids the
closures of all cells whose closure misses x. Its intersection with the union
is star-convex about x and hence path connected.
-/

open Set
open scoped Convex

namespace FiniteRadialCells

/-- A finite union of cells is locally path connected when the open segment from
a point of a cell's closure to an interior point of that cell stays in the cell. -/
theorem locallyPathConnectedSpace {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite ι] (cell : ι → Set E)
    (hcell : ∀ (i : ι) (x y : E), x ∈ closure (cell i) → y ∈ cell i →
      openSegment ℝ x y ⊆ cell i) :
    LocallyPathConnectedSpace (↥(⋃ i, cell i)) := by
  let S := ⋃ i, cell i
  change LocallyPathConnectedSpace S
  refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr ?_
  intro x U hU hxU
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hxU
  let bad : Set E := ⋃ i : {i : ι // x.val ∉ closure (cell i)}, closure (cell i.val)
  have hbad : IsClosed bad := isClosed_iUnion_of_finite (fun _ => isClosed_closure)
  have hxgood : x.val ∈ badᶜ := by
    intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact i.property hi
  obtain ⟨ε, hε, hgood⟩ := Metric.isOpen_iff.mp hbad.isOpen_compl x.val hxgood
  let r := min R ε
  have hr : 0 < r := lt_min hR hε
  have hxball : x.val ∈ Metric.ball x.val r := Metric.mem_ball_self hr
  have hstar : StarConvex ℝ x.val (Metric.ball x.val r ∩ S) := by
    apply starConvex_iff_segment_subset.mpr
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy.2
    have hxcl : x.val ∈ closure (cell i) := by
      by_contra h
      have hybad : y ∈ bad := Set.mem_iUnion.mpr ⟨⟨i, h⟩, subset_closure hi⟩
      exact hgood (Metric.ball_subset_ball (min_le_right R ε) hy.1) hybad
    have hopen : openSegment ℝ x.val y ⊆ S := fun _ hz =>
      Set.mem_iUnion.mpr ⟨i, hcell i x.val y hxcl hi hz⟩
    have hsegment : segment ℝ x.val y ⊆ S :=
      (openSegment_subset_iff_segment_subset x.property hy.2).1 hopen
    exact Set.subset_inter ((convex_ball x.val r).segment_subset hxball hy.1) hsegment
  have hpath : IsPathConnected (Metric.ball x r) := by
    rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
    have heq : Subtype.val '' (Metric.ball x r) = Metric.ball x.val r ∩ S := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, z.property⟩
      · rintro ⟨hy, hyS⟩
        exact ⟨⟨y, hyS⟩, hy, rfl⟩
    rw [heq]
    exact hstar.isPathConnected ⟨hxball, x.property⟩
  refine Filter.mem_of_superset (Metric.ball_mem_nhds x hr) ?_
  intro y hy
  exact (hpath.joinedIn x (Metric.mem_ball_self hr) y hy).mono
    ((Metric.ball_subset_ball (min_le_left R ε)).trans hRU)

end FiniteRadialCells

namespace OMA.R_wp_connellys_blooming_conjecture_R1_H1_R1

open Set OMA.S_wp_connellys_blooming_conjecture

/-- A finite coordinate model for the legal placements. The extra coordinates
witness a violation of one of the compatibility, rigidity or overlap conditions. -/
def H1 : Prop :=
  ∀ (vertices : Finset Space), let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
      IsNet P D folded flat →
      let S : Set C(D, Space) := {f | ∃ pos : Paper → Space,
        (∀ x : D, pos x = f x) ∧ RigidOnPlates P D folded pos ∧ WithoutOverlap D pos}
      ∃ (m r : ℕ) (rows : Finset
          (Finset (MvPolynomial (Fin m ⊕ Fin r) ℝ) × Finset (MvPolynomial (Fin m ⊕ Fin r) ℝ))),
        Nonempty (S ≃ₜ {x : Fin m → ℝ | ¬ ∃ (y : Fin r → ℝ), ∃ row ∈ rows,
          (∀ p ∈ row.1, MvPolynomial.eval (Sum.elim x y) p = 0) ∧
          (∀ p ∈ row.2, 0 < MvPolynomial.eval (Sum.elim x y) p)})

/-- The complement of a projection of a finite union of basic semialgebraic sets
has a representation by a finite union of basic semialgebraic sets. -/
def H2 : Prop :=
  ∀ (m r : ℕ) (rows : Finset
      (Finset (MvPolynomial (Fin m ⊕ Fin r) ℝ) × Finset (MvPolynomial (Fin m ⊕ Fin r) ℝ))),
    ∃ baseRows : Finset (Finset (MvPolynomial (Fin m) ℝ) × Finset (MvPolynomial (Fin m) ℝ)),
      ∀ x : Fin m → ℝ,
        (¬ ∃ (y : Fin r → ℝ), ∃ row ∈ rows,
          (∀ p ∈ row.1, MvPolynomial.eval (Sum.elim x y) p = 0) ∧
          (∀ p ∈ row.2, 0 < MvPolynomial.eval (Sum.elim x y) p)) ↔
        (∃ row ∈ baseRows, (∀ p ∈ row.1, MvPolynomial.eval x p = 0) ∧
          (∀ p ∈ row.2, 0 < MvPolynomial.eval x p))

/-- The open-cell consequence of semialgebraic triangulation.
An open simplex contains the open segment from any point of its closure to any of its points. -/
def H3 : Prop :=
  ∀ (m : ℕ) (rows : Finset (Finset (MvPolynomial (Fin m) ℝ) × Finset (MvPolynomial (Fin m) ℝ))),
    let T : Set (Fin m → ℝ) := {x | ∃ row ∈ rows,
      (∀ p ∈ row.1, MvPolynomial.eval x p = 0) ∧
      (∀ p ∈ row.2, 0 < MvPolynomial.eval x p)}
    ∃ (d k : ℕ) (cells : Fin k → Set (Fin d → ℝ)),
      (∀ i x y, x ∈ closure (cells i) → y ∈ cells i → openSegment ℝ x y ⊆ cells i) ∧
      Nonempty (T ≃ₜ (⋃ i, cells i))

theorem main : H1 → H2 → H3 → OMA.R_wp_connellys_blooming_conjecture_R1.H1 := by
  intro hCoords hProject hTriangulate vertices P hInterior D folded flat hNet S
  obtain ⟨m, r, rows, ⟨e⟩⟩ := hCoords vertices hInterior D folded flat hNet
  obtain ⟨baseRows, hBase⟩ := hProject m r rows
  obtain ⟨d, k, cells, hCells, ⟨t⟩⟩ := hTriangulate m baseRows
  have hEq : {x : Fin m → ℝ | ¬ ∃ (y : Fin r → ℝ), ∃ row ∈ rows,
      (∀ p ∈ row.1, MvPolynomial.eval (Sum.elim x y) p = 0) ∧
      (∀ p ∈ row.2, 0 < MvPolynomial.eval (Sum.elim x y) p)} =
      {x : Fin m → ℝ | ∃ row ∈ baseRows,
        (∀ p ∈ row.1, MvPolynomial.eval x p = 0) ∧
        (∀ p ∈ row.2, 0 < MvPolynomial.eval x p)} := Set.ext hBase
  letI : LocallyPathConnectedSpace (↥(⋃ i, cells i)) :=
    FiniteRadialCells.locallyPathConnectedSpace cells hCells
  have e' := e.trans (Homeomorph.setCongr hEq)
  exact (e'.trans t).symm.isQuotientMap.locallyPathConnectedSpace

end OMA.R_wp_connellys_blooming_conjecture_R1_H1_R1
