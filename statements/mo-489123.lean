import Mathlib

/-!
# Time-one maps of autonomous flows on Euclidean space

Source: https://mathoverflow.net/questions/489123

For every positive dimension and for `k = 0, 1`, the compactly supported,
orientation-preserving `C^k` diffeomorphisms of real Euclidean space that are
time-one maps of autonomous flows form a meager subset of the space of all
compactly supported, orientation-preserving `C^k` diffeomorphisms.

We use the compact-open `C^k` topology: convergence on compact sets of the
maps and their derivatives through order `k`. The source leaves the topology
implicit. We model positive dimension as `d + 1`. Every compactly supported
self-homeomorphism here preserves orientation, since its local orientation
sign is constant on the connected space and is positive on the nonempty open
set outside its support.

For `k = 0`, the ambient maps are homeomorphisms and the vector field is
Lipschitz, as in the update to the question. For `k = 1` the vector field is
`C^1`. The flow is defined for all real times. Compact support is required
of the time-one map. This allows even generators without compact support.
The question about `k > 1` with additional dynamical hypotheses is separate.
-/

open scoped NNReal Topology

namespace OMA.S_mo_489123

abbrev Space (d : ℕ) := Fin (d + 1) → ℝ

structure CompactDiff (d k : ℕ) where
  homeomorph : Space d ≃ₜ Space d
  smooth : ContDiff ℝ (k : WithTop ℕ∞) (homeomorph : Space d → Space d)
  smooth_symm : ContDiff ℝ (k : WithTop ℕ∞) (homeomorph.symm : Space d → Space d)
  support : ∃ K : Set (Space d), IsCompact K ∧ ∀ x ∉ K, homeomorph x = x

def forwardMap {d k : ℕ} (f : CompactDiff d k) : C(Space d, Space d) :=
  ⟨f.homeomorph, f.homeomorph.continuous⟩

noncomputable def derivativeMap {d k : ℕ} (f : CompactDiff d k) (j : Fin k) :
    C(Space d, Space d [×(j.val + 1)]→L[ℝ] Space d) :=
  ⟨iteratedFDeriv ℝ (j.val + 1) f.homeomorph,
    f.smooth.continuous_iteratedFDeriv (by exact_mod_cast Nat.succ_le_of_lt j.isLt)⟩

noncomputable def topologyData {d k : ℕ} (f : CompactDiff d k) :=
  (forwardMap f, derivativeMap f)

noncomputable instance (d k : ℕ) : TopologicalSpace (CompactDiff d k) :=
  TopologicalSpace.induced topologyData inferInstance

def IsTimeOne {d k : ℕ} (f : CompactDiff d k) : Prop :=
  ∃ (v : Space d → Space d) (φ : ℝ → Space d → Space d),
    (if k = 0 then ∃ L : ℝ≥0, LipschitzWith L v
      else ContDiff ℝ (k : WithTop ℕ∞) v) ∧
    Continuous (Function.uncurry φ) ∧
    (∀ x, φ 0 x = x) ∧
    (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧
    (∀ t x, HasDerivAt (fun u : ℝ => φ u x) (v (φ t x)) t) ∧
    (∀ x, φ 1 x = f.homeomorph x)

theorem main : ∀ (d k : ℕ), k ≤ 1 → IsMeagre {f : CompactDiff d k | IsTimeOne f} := by
  sorry

end OMA.S_mo_489123
