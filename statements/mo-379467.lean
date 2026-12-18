import Mathlib

/-!
# Weaker version of the Borel lemma for vector-valued functions

Source: https://mathoverflow.net/questions/379467

For a real locally convex topological vector space `V`, compare two forms of Borel's lemma:

* (i) Smooth Borel property: for every sequence `v : ℕ → V`, there exists a smooth function
  `f : ℝ → V` (represented by its sequence of iterated derivatives `D : ℕ → ℝ → V` with
  `D 0 = f` and `D (j + 1)` the derivative of `D j`) such that `D j 0 = v j` for all `j`.
* (ii) Peano-Borel property: for every sequence `v : ℕ → V`, there exists `f : ℝ → V` such
  that for every `N : ℕ`, `f t = ∑ j ≤ N, (t^j / j!) • v j + o(|t|^N)` as `t → 0` (`t ≠ 0`).

The question asks whether there exists a locally convex space `V` satisfying (ii) but not (i).
No such space exists: for every real locally convex topological vector space `V`, property (ii)
implies property (i).
-/

namespace OMA.S_mo_379467

universe u

/-- `f : ℝ → V` has TVS derivative `v` at `t` when `h⁻¹ • (f (t + h) - f t) → v` as `h → 0`,
`h ≠ 0`. -/
def HasDerivAtTVS {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (f : ℝ → V) (v : V) (t : ℝ) : Prop :=
  Filter.Tendsto (fun h : ℝ => h⁻¹ • (f (t + h) - f t)) (nhdsWithin 0 {0}ᶜ) (nhds v)

/-- Property (i): every sequence `v : ℕ → V` is the sequence of derivatives at `0` of a smooth
function `ℝ → V`. -/
def SmoothBorel (V : Type u) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] : Prop :=
  ∀ v : ℕ → V, ∃ D : ℕ → ℝ → V,
    (∀ j t, HasDerivAtTVS (D j) (D (j + 1) t) t) ∧ (∀ j, D j 0 = v j)

/-- Property (ii): every sequence `v : ℕ → V` admits a function `f : ℝ → V` with Peano Taylor
expansion `∑_{j=0}^N (t^j / j!) • v j + o(|t|^N)` at `0` for every `N : ℕ`. -/
def PeanoBorel (V : Type u) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] : Prop :=
  ∀ v : ℕ → V, ∃ f : ℝ → V, ∀ N : ℕ,
    Filter.Tendsto
      (fun t : ℝ => (t ^ N)⁻¹ • (f t - ∑ j ∈ Finset.range (N + 1),
        (t ^ j / (j.factorial : ℝ)) • v j))
      (nhdsWithin 0 {0}ᶜ) (nhds 0)

/-- No real locally convex topological vector space satisfies the Peano-Borel property (ii)
without also satisfying the smooth Borel property (i). -/
theorem main :
    ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V],
      PeanoBorel V → SmoothBorel V := by
  sorry

end OMA.S_mo_379467
