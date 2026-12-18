import Mathlib

/-!
# Lattice parallelogram of minimal area containing a convex lattice polygon: the constant is ≥ 2

Source: https://mathoverflow.net/questions/209824 (Fedor Petrov, Lattice parallelogram of minimal
area containing convex lattice polygon, MathOverflow, 2015)

> What is the minimal constant $\alpha$ so that for any convex lattice polygon $F$ there exists a
> lattice parallelogram $P\supseteq F$ of area $A(P)\leq \alpha\cdot A(F)$?
>
> It is not hard to show that $\alpha\leq 4$ by the following argument [...]. But I do not see why
> it is sharp nor how to strengthen it.

What is stated: a partial answer, the lower bound `α ≥ 2`: every constant `α` with the property
of the question (for every convex lattice polygon `F` there is a lattice parallelogram `P ⊇ F`
with `A(P) ≤ α A(F)`) satisfies `2 ≤ α`. The exact value of the minimal constant (the question
shows that `α = 4` has the property) is not stated here.

Conventions:
* The plane is `Fin 2 → ℝ`, with Lebesgue measure `MeasureTheory.volume`; the area of a set is
  `(volume s).toReal` (all sets involved are bounded, so their measure is finite).
* `latticePt z` is the point of the plane with integer coordinates `z = (z.1, z.2) ∈ ℤ × ℤ`.
* A convex lattice polygon is the convex hull of a finite set of lattice points which has nonempty
  interior (a nondegenerate polygon).
* A lattice parallelogram is `{v + s a + t b | s, t ∈ [0, 1]}` with `v, a, b` lattice points (so
  its four vertices `v, v + a, v + b, v + a + b` are lattice points); degenerate ones (`a, b`
  parallel) are allowed, which only makes the hypothesis on `α` weaker.
-/

namespace OMA.S_mo_209824

/-- The point of the plane with integer coordinates `z`. -/
def latticePt (z : ℤ × ℤ) : Fin 2 → ℝ := ![(z.1 : ℝ), (z.2 : ℝ)]

/-- `F` is a convex lattice polygon: the convex hull of finitely many lattice points, with
nonempty interior. -/
def IsConvexLatticePolygon (F : Set (Fin 2 → ℝ)) : Prop :=
  ∃ S : Finset (ℤ × ℤ), F = convexHull ℝ (latticePt '' (S : Set (ℤ × ℤ))) ∧
    (interior F).Nonempty

/-- The lattice parallelogram with vertex `v` and sides `a`, `b`. -/
def latticeParallelogram (v a b : ℤ × ℤ) : Set (Fin 2 → ℝ) :=
  {p | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
    p = latticePt v + s • latticePt a + t • latticePt b}

/-- Area: Lebesgue measure of a subset of the plane, as a real number. -/
noncomputable def area (s : Set (Fin 2 → ℝ)) : ℝ := (MeasureTheory.volume s).toReal

theorem main : ∀ α : ℝ,
    (∀ F : Set (Fin 2 → ℝ), IsConvexLatticePolygon F →
      ∃ v a b : ℤ × ℤ, F ⊆ latticeParallelogram v a b ∧
        area (latticeParallelogram v a b) ≤ α * area F) →
    2 ≤ α := by
  sorry

end OMA.S_mo_209824
