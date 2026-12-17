import OMAStatements.S_wp_hopf_conjecture

namespace OMA.R_wp_hopf_conjecture_R2

open OMA.S_wp_hopf_conjecture
open scoped Manifold ContDiff

/-- Low-dimensional Hopf sign theorems (`d = 1` surfaces via Gauss–Bonnet and `d = 2`
four-manifolds via Chern–Gauss–Bonnet). -/
def H1 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model (2 * d)) M]
    [IsManifold (𝓡 (2 * d)) ∞ M],
    0 < d → d ≤ 2 → ∀ g : SmoothMetric (2 * d) M,
      let χ := eulerCharacteristic (2 * d) M
      (SectionalSign g (fun s => 0 < s) → 0 < χ) ∧
        (SectionalSign g (fun s => s < 0) → 0 < (-1 : ℤ) ^ d * χ)

/-- Higher-dimensional positive-curvature Hopf conjecture (`d ≥ 3`, even dimension `2d ≥ 6`). -/
def H2 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model (2 * d)) M]
    [IsManifold (𝓡 (2 * d)) ∞ M],
    3 ≤ d → ∀ g : SmoothMetric (2 * d) M,
      SectionalSign g (fun s => 0 < s) → 0 < eulerCharacteristic (2 * d) M

/-- Higher-dimensional negative-curvature Hopf conjecture (`d ≥ 3`, even dimension `2d ≥ 6`). -/
def H3 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model (2 * d)) M]
    [IsManifold (𝓡 (2 * d)) ∞ M],
    3 ≤ d → ∀ g : SmoothMetric (2 * d) M,
      SectionalSign g (fun s => s < 0) → 0 < (-1 : ℤ) ^ d * eulerCharacteristic (2 * d) M

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_hopf_conjecture.main := by
  intro hLow hPos hNeg d M _ _ _ _ _ _ _ hd g
  by_cases h2 : d ≤ 2
  · exact hLow d M hd h2 g
  · have h3 : 3 ≤ d := by omega
    exact ⟨hPos d M h3 g, hNeg d M h3 g⟩

end OMA.R_wp_hopf_conjecture_R2
