import Mathlib

/-!
# Justification of the convolution operation of $L^1(G)$ functions where $G$ is a LCA group (measurability)

Source: https://mathoverflow.net/questions/169124

For a locally compact abelian Hausdorff group $G$ with a regular Haar measure $\mu$
and $f, g \in L^1(\mu)$, there is an open $\sigma$-finite subgroup $H \le G$ containing the
supports of $f$ and $g$ such that $(x, y) \mapsto f(x - y) g(y)$ is measurable with
respect to the completion of the product measure $(\mu|_H) \times (\mu|_H)$.
-/

namespace OMA.S_mo_169124

open MeasureTheory Measure

theorem main :
    ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [T2Space G] [IsTopologicalAddGroup G]
      [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [IsAddHaarMeasure μ] [μ.Regular],
    ∀ (f g : G → ℂ), Integrable f μ → Integrable g μ →
      ∃ (H : AddSubgroup G), IsOpen (H : Set G) ∧ SigmaFinite (μ.restrict (H : Set G)) ∧
        (∀ x ∉ H, f x = 0 ∧ g x = 0) ∧
        ∀ [SigmaFinite (μ.restrict (H : Set G))],
          NullMeasurable (fun p : G × G => f (p.1 - p.2) * g p.2)
            ((μ.restrict (H : Set G)).prod (μ.restrict (H : Set G))) := by
  sorry

end OMA.S_mo_169124