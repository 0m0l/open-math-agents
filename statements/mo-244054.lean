import Mathlib

/-!
# P1 finite elements for the Laplace equation with mixed boundary conditions
Source: https://mathoverflow.net/questions/244054

The asker discretises the Laplace equation with Dirichlet data on part of the boundary and
Neumann data on the rest by continuous piecewise linear (P1) elements, notices that on a single
triangle with Dirichlet sides the nodal values are all prescribed, and asks whether the problem is
degenerate and whether meshes with more triangles are always uniquely solvable.

Setting.  A mesh is a finite family `tris` of nondegenerate triangles, each given by an ordered
triple of vertices of a finite vertex set `ι` with planar positions `pos`.  Every vertex belongs to
some triangle and the vertex-triangle incidence is connected.  A P1 function is determined by its
vertex values `u : ι → ℝ`.  On the triangle with vertices `a b c` the interpolant has the
constant gradient `grad`, the unique vector `g` with `g . (pos b - pos a) = u b - u a` and
`g . (pos c - pos a) = u c - u a`.  The stiffness form is
`stiff u v = ∑ over triangles of area * <grad u, grad v>`.

Galerkin problem.  `D` is the nonempty set of Dirichlet nodes with data `g`; the Neumann data,
volume loads and everything else enter only through an arbitrary linear functional `ℓ` on the
space of nodal vectors.  We seek `u` with `u = g` on `D` and `stiff u v = ℓ v` for all test
vectors `v` vanishing on `D`.

Claim: this discrete problem has exactly one solution, for every `g` and every `ℓ`.  In particular
a single triangle with two Dirichlet sides is not overdetermined (all three nodes are Dirichlet,
the test space is `{0}` and the Neumann condition holds only in the weak sense through `ℓ`), and
any connected mesh with at least one Dirichlet node is uniquely solvable.
-/

namespace OMA.S_mo_244054

/-- Twice the signed area of the triangle `t = (a, b, c)`. -/
def det3 {ι : Type*} (pos : ι → ℝ × ℝ) (t : ι × ι × ι) : ℝ :=
  ((pos t.2.1).1 - (pos t.1).1) * ((pos t.2.2).2 - (pos t.1).2)
    - ((pos t.2.2).1 - (pos t.1).1) * ((pos t.2.1).2 - (pos t.1).2)

/-- Constant gradient of the linear interpolant of the nodal values `u` on the triangle `t`. -/
noncomputable def grad {ι : Type*} (pos : ι → ℝ × ℝ) (t : ι × ι × ι) (u : ι → ℝ) : ℝ × ℝ :=
  (((u t.2.1 - u t.1) * ((pos t.2.2).2 - (pos t.1).2)
      - (u t.2.2 - u t.1) * ((pos t.2.1).2 - (pos t.1).2)) / det3 pos t,
   (((pos t.2.1).1 - (pos t.1).1) * (u t.2.2 - u t.1)
      - ((pos t.2.2).1 - (pos t.1).1) * (u t.2.1 - u t.1)) / det3 pos t)

/-- The P1 stiffness form `∫ ∇u · ∇v` over the mesh. -/
noncomputable def stiff {ι : Type*} (pos : ι → ℝ × ℝ) (tris : Finset (ι × ι × ι))
    (u v : ι → ℝ) : ℝ :=
  ∑ t ∈ tris, (|det3 pos t| / 2) *
    ((grad pos t u).1 * (grad pos t v).1 + (grad pos t u).2 * (grad pos t v).2)

theorem main : ∀ (ι : Type) [Fintype ι] (pos : ι → ℝ × ℝ) (tris : Finset (ι × ι × ι)),
    (∀ t ∈ tris, det3 pos t ≠ 0) →
    (∀ i : ι, ∃ t ∈ tris, i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) →
    (∀ i j : ι, Relation.ReflTransGen
        (fun x y : ι => ∃ t ∈ tris, (x = t.1 ∨ x = t.2.1 ∨ x = t.2.2) ∧
          (y = t.1 ∨ y = t.2.1 ∨ y = t.2.2)) i j) →
    ∀ (D : Finset ι), D.Nonempty →
    ∀ (g : ι → ℝ) (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ),
      ∃! u : ι → ℝ, (∀ i ∈ D, u i = g i) ∧
        ∀ v : ι → ℝ, (∀ i ∈ D, v i = 0) → stiff pos tris u v = ℓ v := by
  sorry

end OMA.S_mo_244054
