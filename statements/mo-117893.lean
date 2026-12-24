import Mathlib

/-!
# A question about a hierarchy of metric spaces arising from an operation defined by Hausdorff

Source: https://mathoverflow.net/questions/117893

Given a metric space `M`, let `h(M)` be the metric space of nonempty closed bounded subsets of `M`
equipped with the Hausdorff distance, and iterate `H(0, M) = M`, `H(n + 1, M) = h(H(n, M))`.
The question asks whether, for a space `M` such as a finite-dimensional Euclidean space or a
Hilbert space, this process ever reaches a fixed point where `H(k, M)` and `H(k + 1, M)` are
homeomorphic (or isometric). Here we formalize the separable real Hilbert space case
`M = lp (fun _ : ℕ => ℝ) 2`, asking whether there exists `k : ℕ` such that `H(k, M)` and
`H(k + 1, M)` are homeomorphic.
-/

namespace OMA.S_mo_117893

/-- The type of nonempty closed bounded subsets of a metric space `X`. -/
def HausdorffHyperspace (X : Type) [MetricSpace X] : Type :=
  {s : Set X // s.Nonempty ∧ IsClosed s ∧ Bornology.IsBounded s}

/-- The Hausdorff metric on `HausdorffHyperspace X`. -/
noncomputable instance instMetricSpaceHausdorffHyperspace
    (X : Type) [MetricSpace X] : MetricSpace (HausdorffHyperspace X) where
  dist s t := Metric.hausdorffDist s.1 t.1
  dist_self _ := Metric.hausdorffDist_self_zero
  dist_comm _ _ := Metric.hausdorffDist_comm
  dist_triangle s t _ :=
    Metric.hausdorffDist_triangle
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        s.2.1 t.2.1 s.2.2.2 t.2.2.2)
  eq_of_dist_eq_zero {s t} h := by
    have hne := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      s.2.1 t.2.1 s.2.2.2 t.2.2.2
    have hcl := (Metric.hausdorffDist_zero_iff_closure_eq_closure hne).mp h
    rw [s.2.2.1.closure_eq, t.2.2.1.closure_eq] at hcl
    exact Subtype.ext hcl

/-- Bundled metric space in `Type` for iterating the Hausdorff hyperspace construction. -/
structure MetricCarrier where
  carrier : Type
  metric : MetricSpace carrier

/-- The `n`-th iterated Hausdorff hyperspace `H(n, M)` as a bundled metric space. -/
noncomputable def iterHausdorff (M : Type) [MetricSpace M] : ℕ → MetricCarrier
  | 0 => ⟨M, inferInstance⟩
  | n + 1 =>
    let prev := iterHausdorff M n
    @MetricCarrier.mk (@HausdorffHyperspace prev.carrier prev.metric)
      (@instMetricSpaceHausdorffHyperspace prev.carrier prev.metric)

/-- The carrier type `H(n, M)` of the `n`-th iterated Hausdorff hyperspace. -/
abbrev H (n : ℕ) (M : Type) [MetricSpace M] : Type :=
  (iterHausdorff M n).carrier

noncomputable instance instMetricSpaceH (n : ℕ) (M : Type) [MetricSpace M] :
    MetricSpace (H n M) :=
  (iterHausdorff M n).metric

/-- The standard separable real Hilbert space `ℓ²`. -/
abbrev HilbertSpace : Type := lp (fun _ : ℕ => ℝ) 2

theorem main :
    ∃ k : ℕ, Nonempty (H k HilbertSpace ≃ₜ H (k + 1) HilbertSpace) := by
  sorry

end OMA.S_mo_117893
