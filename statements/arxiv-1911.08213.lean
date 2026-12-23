import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Milnor fibers of the initial forms of embedded equivalent hypersurface germs

Conjecture 1.7 of Budur, Fernández de Bobadilla, Lê, and Nguyen,
[*Cohomology of contact loci*](https://arxiv.org/abs/1911.08213v3).
Credit @deepqntm.

Embedded equivalence is a homeomorphism of open neighborhoods of the origins
carrying one hypersurface germ to the other. We use reduced holomorphic
defining germs, the convention for the embedded topology of hypersurfaces in
the discussion preceding the conjecture. For the nonzero homogeneous initial
form $h$, the affine fiber $h^{-1}(1)$ models its Milnor fiber, as in
Proposition 1.6 of the paper.
-/

namespace OMA.S_arxiv_1911_08213

open Filter
open scoped Topology

abbrev Ambient (d : ℕ) := Fin d → ℂ

/-- A reduced defining germ has no square factor vanishing at the origin. -/
def ReducedAtOrigin {d : ℕ} (f : Ambient d → ℂ) : Prop :=
  ∀ (a b : Ambient d → ℂ), AnalyticAt ℂ a 0 → AnalyticAt ℂ b 0 →
    (∀ᶠ z in 𝓝 (0 : Ambient d), f z = a z ^ 2 * b z) → a 0 ≠ 0

/-- The degree-`m` diagonal Taylor term is the first nonzero homogeneous term. -/
def HasInitialTerm {d : ℕ} (f : Ambient d → ℂ)
    (p : FormalMultilinearSeries ℂ (Ambient d) ℂ) (m : ℕ) : Prop :=
  0 < m ∧ HasFPowerSeriesAt f p 0 ∧
    (∀ k < m, ∀ z, p k (fun _ => z) = 0) ∧
    ∃ z, p m (fun _ => z) ≠ 0

/-- Embedded topological equivalence of the zero-set germs at the origin. -/
def EmbeddedEquivalent {d : ℕ} (f g : Ambient d → ℂ) : Prop :=
  ∃ e : OpenPartialHomeomorph (Ambient d) (Ambient d), 0 ∈ e.source ∧ e 0 = 0 ∧
    ∀ z ∈ e.source, f z = 0 ↔ g (e z) = 0

/-- The Milnor fibers of the two initial forms have the same homotopy type. -/
theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (f g : Ambient d → ℂ)
      (p q : FormalMultilinearSeries ℂ (Ambient d) ℂ) (m n : ℕ),
      f 0 = 0 → g 0 = 0 → ReducedAtOrigin f → ReducedAtOrigin g →
      HasInitialTerm f p m → HasInitialTerm g q n → EmbeddedEquivalent f g →
      Nonempty (ContinuousMap.HomotopyEquiv
        {z : Ambient d // p m (fun _ => z) = 1}
        {z : Ambient d // q n (fun _ => z) = 1}) := by
  sorry

end OMA.S_arxiv_1911_08213
