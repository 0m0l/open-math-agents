import Mathlib

/-!
# Fibrewise Holomorphic Exponential Map on a Compact Complex Manifold

Source: https://mathoverflow.net/q/309388
Location: Answer (score 2) constructing a smooth fibrewise holomorphic exponential map
defined on an open neighborhood of the zero section in the tangent bundle `T_V` of a compact
complex manifold `V`.

Statement:
Let `V` be a compact Hausdorff complex manifold of complex dimension `n`, modelled on
`Fin n → ℂ` with `modelWithCornersSelf ℂ (Fin n → ℂ)` and analytic transition maps
(`IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) V`, i.e. `ω`-smoothness).
Then there exist a subset `U` of the tangent bundle
`TangentBundle (modelWithCornersSelf ℂ (Fin n → ℂ)) V` and a map
`e : TangentBundle (modelWithCornersSelf ℂ (Fin n → ℂ)) V → V` such that:
1. `U` is open and contains the zero section `⟨y, 0⟩` for every `y : V`;
2. `e` is `C^∞` (real-smooth, order `((⊤ : ℕ∞) : WithTop ℕ∞)`) on `U` with respect to the
   product real model
   `(modelWithCornersSelf ℝ (Fin n → ℂ)).prod (modelWithCornersSelf ℝ (Fin n → ℂ))`
   on `T_V` and `modelWithCornersSelf ℝ (Fin n → ℂ)` on `V`;
3. `e ⟨y, 0⟩ = y` for every `y : V`;
4. for every `y : V`, there exists an open neighborhood `W` of `0` in `Fin n → ℂ` (identifying
   the fiber `T_y V` with `Fin n → ℂ` via the chart at `y`) such that `⟨y, v⟩ ∈ U` for all
   `v ∈ W` and `v ↦ e ⟨y, v⟩` is holomorphic
   (`ContMDiffOn (modelWithCornersSelf ℂ (Fin n → ℂ)) (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞)`)
   on `W`;
5. for every `y : V`, the complex Fréchet derivative of
   `v ↦ extChartAt (modelWithCornersSelf ℂ (Fin n → ℂ)) y (e ⟨y, v⟩)` at `0` is the
   identity on `Fin n → ℂ`.

Note on conventions:
Using `((⊤ : ℕ∞) : WithTop ℕ∞)` specifies `C^∞` (smoothness of all finite orders), whereas
`(⊤ : WithTop ℕ∞)` specifies `ω` (analyticity). Because transition maps of `V` are
holomorphic, the real and complex tangent bundle charts on `T_V` coincide.

What is not formalized:
The question asks why `C^{k,α}(M, V)` and `W^{k,p}(M, V)` carry complex analytic Banach
manifold structures. This formalizes the complete self-contained construction proved in the
answer: existence of a smooth fibrewise holomorphic exponential map near the zero section.

Credit: @yhay81
-/

namespace OMA.S_mo_309388

theorem main :
    ∀ (n : ℕ) (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V]
      [ChartedSpace (Fin n → ℂ) V]
      [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) V],
      ∃ (U : Set (TangentBundle (modelWithCornersSelf ℂ (Fin n → ℂ)) V))
        (e : TangentBundle (modelWithCornersSelf ℂ (Fin n → ℂ)) V → V),
        IsOpen U ∧
        (∀ y : V,
          Bundle.TotalSpace.mk' (Fin n → ℂ) y
            (0 : TangentSpace (modelWithCornersSelf ℂ (Fin n → ℂ)) y) ∈ U) ∧
        ContMDiffOn
          ((modelWithCornersSelf ℝ (Fin n → ℂ)).prod (modelWithCornersSelf ℝ (Fin n → ℂ)))
          (modelWithCornersSelf ℝ (Fin n → ℂ))
          ((⊤ : ℕ∞) : WithTop ℕ∞)
          e U ∧
        (∀ y : V,
          e (Bundle.TotalSpace.mk' (Fin n → ℂ) y
            (0 : TangentSpace (modelWithCornersSelf ℂ (Fin n → ℂ)) y)) = y) ∧
        (∀ y : V,
          ∃ W : Set (Fin n → ℂ),
            IsOpen W ∧
            (0 : Fin n → ℂ) ∈ W ∧
            (∀ v ∈ W, Bundle.TotalSpace.mk' (Fin n → ℂ) y v ∈ U) ∧
            ContMDiffOn (modelWithCornersSelf ℂ (Fin n → ℂ))
              (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞)
              (fun v : Fin n → ℂ =>
                e (Bundle.TotalSpace.mk' (Fin n → ℂ) y v)) W ∧
            fderiv ℂ
              (fun v : Fin n → ℂ =>
                extChartAt (modelWithCornersSelf ℂ (Fin n → ℂ)) y
                  (e (Bundle.TotalSpace.mk' (Fin n → ℂ) y v))) 0 =
              ContinuousLinearMap.id ℂ (Fin n → ℂ)) := by
  sorry

end OMA.S_mo_309388
