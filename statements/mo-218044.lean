import Mathlib.Topology.VectorBundle.Basic

/-!
# Two projections of the generalized tangent bundle

Source: https://mathoverflow.net/questions/218044
Credit: @samuelkahessay

Use common local frames on M for T = TM and the generalized bundle E.
The usual B-field gluing law is expressed by evaluating the transformed
covector on a transformed test vector (compare arXiv:1306.4381, §2).
The forms are written in the source frame. No closedness or regularity
of the gerbe beyond that of the bundle charts is needed for this question.
As the question concerns fibre bundles, the local identifications below
are homeomorphisms. The coordinate formulas apply to smooth sections too.

The product is over M. E → M has local coordinates (x,v,ξ). For the
other projection E → TM, over (x,v) there is an affine copy of T*x M,
with ξ the coordinate in the chosen splitting. In particular sections
for that projection use covectors depending on both x and v. A generalized
field cannot supply such a section just by ignoring its input v. And the
local evaluation ξ(w) changes by B(v,w), so even that is not a canonical
action of v+ξ on w. The value on its own vector v is independent of frame.
-/

namespace OMA.S_mo_218044

open Set Bundle

abbrev Cov (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

/-- On the chart, sections are given by arbitrary fibre coordinates.
The correspondence preserves and reflects continuity in these coordinates.
Values of all functions outside the indicated open set are immaterial. -/
def ReadsSections {X Z F : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace F] {projection : Z → X} (e : Trivialization F projection) : Prop :=
  (∀ s : X → Z, (∀ x ∈ e.baseSet, projection (s x) = x) →
    (ContinuousOn s e.baseSet ↔ ContinuousOn (fun x => (e (s x)).2) e.baseSet)) ∧
  (∀ f : X → F, ∃ s : X → Z, (∀ x ∈ e.baseSet, projection (s x) = x ∧ e (s x) = (x,f x)) ∧
    ∀ t : X → Z, (∀ x ∈ e.baseSet, projection (t x) = x ∧ e (t x) = (x,f x)) →
      EqOn t s e.baseSet)

variable {M V ι : Type*} [TopologicalSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Bundle cores store a point of each fibre in the preferred frame at its base. -/
def anchor (T : VectorBundleCore ℝ M V ι) (E : VectorBundleCore ℝ M (V × Cov V) ι) :
    E.TotalSpace → T.TotalSpace := fun p => ⟨p.1, (p.2 : V × Cov V).1⟩

theorem main : ∀ (T : VectorBundleCore ℝ M V ι) (E : VectorBundleCore ℝ M (V × Cov V) ι)
    (B : ι → ι → M → V →L[ℝ] Cov V),
    E.baseSet = T.baseSet → E.indexAt = T.indexAt →
    (∀ i j x, x ∈ T.baseSet i ∩ T.baseSet j → ∀ v, B i j x v v = 0) →
    (∀ i j x, x ∈ T.baseSet i ∩ T.baseSet j → ∀ p : V × Cov V,
      (E.coordChange i j x p).1 = T.coordChange i j x p.1 ∧
      ∀ w, (E.coordChange i j x p).2 (T.coordChange i j x w) =
        p.2 w + B i j x p.1 w) →
    (∀ i, ReadsSections (E.localTriv i) ∧
      ∃ e : Trivialization (Cov V) (anchor T E),
        e.baseSet = T.proj ⁻¹' T.baseSet i ∧ ReadsSections e ∧
        ∀ p : E.TotalSpace, p.1 ∈ T.baseSet i →
          (T.localTriv i (anchor T E p)).2 = (E.localTriv i p).2.1 ∧
          e p = (anchor T E p, (E.localTriv i p).2.2)) ∧
    (∀ i j (p : E.TotalSpace), p.1 ∈ T.baseSet i ∩ T.baseSet j →
      let a := (E.localTriv i p).2
      let b := (E.localTriv j p).2
      (∀ w, b.2 (T.coordChange i j p.1 w) = a.2 w + B i j p.1 a.1 w) ∧
      b.2 b.1 = a.2 a.1) ∧
    (∀ s : M → E.TotalSpace, Function.RightInverse s E.proj →
      Function.RightInverse (s ∘ T.proj) (anchor T E) → Nonempty M → Subsingleton V) := by
  sorry

end OMA.S_mo_218044
