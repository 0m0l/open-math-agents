import OMAReductions.R_mo_257697_R1

namespace OMA.R_mo_257697_R1_H2_R1

open OMA.S_mo_257697
open Filter Topology

/-- Low-dimensional non-homothetic finite maximal flows (`n ≤ 2`). -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 2 → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (A : Atlas n X) (T : ℝ) (g : ℝ → X → Coefficients n),
    SmoothAtlas A → 0 < T → MaximalAt A T g →
    (¬ ∀ t ∈ Set.Ico 0 T, ∀ a u, u ∈ (A a).target →
      g t a u = (1 - t / T) • g 0 a u) →
    ∀ (Y : ℝ → Type) [∀ t, MetricSpace (Y t)] [∀ t, CompactSpace (Y t)] [∀ t, Nonempty (Y t)],
    (∀ t ∈ Set.Ico 0 T, IntrinsicDistance A (g t) (Y t)) →
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : Nonempty Z),
      Tendsto (fun t => GromovHausdorff.ghDist (Y t) Z) (𝓝[<] T) (𝓝 0)

/-- Higher-dimensional non-homothetic finite maximal flows (`3 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (A : Atlas n X) (T : ℝ) (g : ℝ → X → Coefficients n),
    SmoothAtlas A → 0 < T → MaximalAt A T g →
    (¬ ∀ t ∈ Set.Ico 0 T, ∀ a u, u ∈ (A a).target →
      g t a u = (1 - t / T) • g 0 a u) →
    ∀ (Y : ℝ → Type) [∀ t, MetricSpace (Y t)] [∀ t, CompactSpace (Y t)] [∀ t, Nonempty (Y t)],
    (∀ t ∈ Set.Ico 0 T, IntrinsicDistance A (g t) (Y t)) →
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : Nonempty Z),
      Tendsto (fun t => GromovHausdorff.ghDist (Y t) Z) (𝓝[<] T) (𝓝 0)

theorem main : H1 → H2 → OMA.R_mo_257697_R1.H2 := by
  intro h1 h2 n X _ _ _ _ A T g hA hT hmax hns Y _ _ _ hY
  by_cases hn : n ≤ 2
  · exact h1 n hn X A T g hA hT hmax hns Y hY
  · exact h2 n (by omega) X A T g hA hT hmax hns Y hY

end OMA.R_mo_257697_R1_H2_R1
