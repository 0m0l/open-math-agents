import OMAReductions.R_mo_366431_R1

/-!
Split `mo-366431.R1.H2` into:
- `H1`: low dimensions (`n ≤ 3`).
- `H2`: dimension at least four (`4 ≤ n`).
-/

namespace OMA.R_mo_366431_R1_H2_R1

open scoped ContDiff Manifold RealInnerProductSpace
open OMA.S_mo_366431 (E Sphere TwoPointMorse FamilyDimensions)

/-- Low-dimensional homotopy spheres (`n ≤ 3`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M],
    n ≤ 3 →
    Nonempty (ContinuousMap.HomotopyEquiv M (Sphere n)) →
    IsGreatest (FamilyDimensions n M) n →
    (¬ ∃ F : M → E (n + 1),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ F ∧
      ∀ x : Sphere n, TwoPointMorse n (fun y => ⟪(x : E (n + 1)), F y⟫)) →
    Nonempty (Diffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) M (Sphere n) ∞)

/-- Higher-dimensional homotopy spheres (`4 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M],
    4 ≤ n →
    Nonempty (ContinuousMap.HomotopyEquiv M (Sphere n)) →
    IsGreatest (FamilyDimensions n M) n →
    (¬ ∃ F : M → E (n + 1),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ F ∧
      ∀ x : Sphere n, TwoPointMorse n (fun y => ⟪(x : E (n + 1)), F y⟫)) →
    Nonempty (Diffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) M (Sphere n) ∞)

theorem main : H1 → H2 → OMA.R_mo_366431_R1.H2 := by
  intro h1 h2 n M _ _ _ _ _ hHom hGreatest hnot
  by_cases hn : n ≤ 3
  · exact h1 n M hn hHom hGreatest hnot
  · exact h2 n M (by omega) hHom hGreatest hnot

end OMA.R_mo_366431_R1_H2_R1
