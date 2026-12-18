import Mathlib

/-!
# The definition of $W_0^{1,\infty}$

Source: https://mathoverflow.net/questions/190685
Credit: @bufoproover

Let `Ω ⊂ ℝ^N` be open and bounded with smooth boundary. In the
quasiconvexity test motivating the question, the test functions belong to
`W₀¹,∞(Ω; ℝ^d)`. Instead of taking the norm closure of `C_c^∞(Ω; ℝ^d)`,
take its weak-star closure in `W¹,∞(Ω; ℝ^d)`, as suggested by Leoni.
Which functions does this give, and do they still have trace `T[u] = 0`?
The affirmative characterization is that this closure is exactly the
zero-trace subspace.

The dimensions `N` and `d` are positive, with coordinates indexed from
zero by `Fin N` and `Fin d`. Smooth boundary means that near each boundary
point a smooth change of coordinates with smooth inverse takes `Ω` to one
side of a coordinate hyperplane. The function and each of its first
distributional partial derivatives are taken modulo equality almost
everywhere for Lebesgue measure restricted to `Ω`. The weak-star topology
is induced by pairing each of these with every scalar `L¹(Ω)` function,
coordinatewise in the target. Closure means topological closure, not norm
closure or sequential closure. A smooth test function has compact support
contained in `Ω`. Zero trace means that a representative continuous on
the closure of `Ω` vanishes at every boundary point.
-/

namespace OMA.S_mo_190685

open MeasureTheory Filter

abbrev Coords (n : ℕ) := Fin n → ℝ

noncomputable def domainMeasure {N : ℕ} (Ω : TopologicalSpace.Opens (Coords N)) :
    Measure (Coords N) :=
  (volume : Measure (Coords N)).restrict (Ω : Set (Coords N))

def SmoothBoundary {N : ℕ} (Ω : TopologicalSpace.Opens (Coords N)) : Prop :=
  ∀ x ∈ frontier (Ω : Set (Coords N)),
    ∃ (e : OpenPartialHomeomorph (Coords N) (Coords N)) (i : Fin N),
      x ∈ e.source ∧ e x i = 0 ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) (⇑e) e.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) (⇑e.symm) e.target ∧
      ∀ y ∈ e.source, y ∈ (Ω : Set (Coords N)) ↔ 0 < e y i

abbrev W1Inf {N : ℕ} (Ω : TopologicalSpace.Opens (Coords N)) (d : ℕ) :=
  {u : Lp (Coords d) ⊤ (domainMeasure Ω) ×
      (Fin N → Lp (Coords d) ⊤ (domainMeasure Ω)) //
    ∀ (i : Fin N) (φ : TestFunction Ω ℝ ⊤),
      (∫ x, (fderiv ℝ (⇑φ) x (Pi.single i (1 : ℝ))) • u.1 x
        ∂(domainMeasure Ω)) =
      -(∫ x, φ x • (u.2 i) x ∂(domainMeasure Ω))}

noncomputable def weakStarTopology {N : ℕ}
    (Ω : TopologicalSpace.Opens (Coords N)) (d : ℕ) :
    TopologicalSpace (W1Inf Ω d) :=
  TopologicalSpace.induced
    (fun (u : W1Inf Ω d) (i : Option (Fin N)) (g : Lp ℝ 1 (domainMeasure Ω)) =>
      let w : Lp (Coords d) ⊤ (domainMeasure Ω) :=
        match i with
        | none => u.val.1
        | some j => u.val.2 j
      ∫ x, g x • w x ∂(domainMeasure Ω))
    inferInstance

def IsSmoothTest {N d : ℕ} {Ω : TopologicalSpace.Opens (Coords N)}
    (u : W1Inf Ω d) : Prop :=
  ∃ φ : TestFunction Ω (Coords d) ⊤,
    (⇑(u.val.1) =ᵐ[domainMeasure Ω] ⇑φ) ∧
      ∀ i : Fin N,
        ⇑(u.val.2 i) =ᵐ[domainMeasure Ω]
          (fun x => fderiv ℝ (⇑φ) x (Pi.single i (1 : ℝ)))

def HasZeroTrace {N d : ℕ} {Ω : TopologicalSpace.Opens (Coords N)}
    (u : W1Inf Ω d) : Prop :=
  ∃ v : Coords N → Coords d,
    ContinuousOn v (closure (Ω : Set (Coords N))) ∧
    (v =ᵐ[domainMeasure Ω] ⇑(u.val.1)) ∧
    ∀ x ∈ frontier (Ω : Set (Coords N)), v x = 0

theorem main : ∀ (N d : ℕ), 0 < N → 0 < d →
    ∀ (Ω : TopologicalSpace.Opens (Coords N)),
      Bornology.IsBounded (Ω : Set (Coords N)) →
      SmoothBoundary Ω →
      @closure (W1Inf Ω d) (weakStarTopology Ω d) {u | IsSmoothTest u} =
        {u | HasZeroTrace u} := by
  sorry

end OMA.S_mo_190685
