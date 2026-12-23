import OMAReductions.R_Erdos101_erdos_101_R20_H2_R1_H2_R1

-- Reduction Erdos101.erdos_101.R20.H2.R1.H2.R1.H2.R1 of step Erdos101.erdos_101.R20.H2.R1.H2.R1.H2
-- Credit: @TheBarLab

/-!
# Two-Center Linear Pencil Grid Extraction for Bounded-`K₂` Rich-Pair Configurations (`R20.H2.R1.H2.R1.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R20_H2_R1_H2_R1.H2` by applying the unconditional two-center
common-neighbor pencil extraction (`H1`) to the minimum-degree five-free set `T` (`deg_B(p) ≥ η * |T|`),
upgrading `(T, B)` with distinct heavy centers `u, v ∈ T` and a linear-size common four-point-line
neighbor set `T_grid ⊆ T` (`ρ * |T| ≤ |T_grid|`) (`H2`).
-/

namespace OMA.R_Erdos101_erdos_101_R20_H2_R1_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical BigOperators

/-- Two-center common-neighbor pencil extraction from a heavy subset `H ⊆ S`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ S H : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      H ⊆ S → η * (S.card : ℝ) ≤ (H.card : ℝ) →
      (∀ b ∈ H, η * (S.card : ℝ) ≤
        (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}).ncard : ℝ)) →
      ∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧ ∃ T_grid : Finset ℝ², T_grid ⊆ S ∧ ρ * (S.card : ℝ) ≤ (T_grid.card : ℝ) ∧
        ∀ x ∈ T_grid, x ≠ u ∧ x ≠ v ∧
          line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, u, x] ≠ line[ℝ, v, x]

/-- Core: bounded-`K₂` rich-pair five-free core upgraded with an explicit two-center linear
pencil grid `(u, v, T_grid)`. -/
def H2 : Prop :=
  ∀ η ρ : ℝ, 0 < η → η < 1 / 3 → 0 < ρ → ∀ D : ℝ, 6 ≤ D → ∃ N : ℕ,
    ∀ (T T_grid : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (u v : ℝ²),
      N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
      (η / 4) * (T.card : ℝ) ^ 2 ≤ (B.card : ℝ) →
      12 * B.card ≤ T.card * (T.card - 1) →
      (∀ p ∈ T, η * (T.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) ∧
        3 * (B.filter (fun L => p ∈ L)).card ≤ T.card - 1) →
      u ∈ T → v ∈ T → u ≠ v → T_grid ⊆ T → ρ * (T.card : ℝ) ≤ (T_grid.card : ℝ) →
      (∀ x ∈ T_grid, x ≠ u ∧ x ≠ v ∧
        line[ℝ, u, x] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        line[ℝ, v, x] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        line[ℝ, u, x] ≠ line[ℝ, v, x]) →
      ¬ (∀ (m : ℕ) (F : Fin m → ℝ² → ℝ),
        (∀ j, ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
          Q.totalDegree ≤ 2 ∧ ∀ p ∈ T, p ∈ L → F j p = MvPolynomial.eval (fun i => p i) Q) →
        D < m → ∃ a : Fin m → ℝ, a ≠ 0 ∧ ∀ p ∈ T, ∑ j, a j * F j p = 0)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R20_H2_R1_H2_R1.H2 := by
  intro hpencil hcore η hη hη3 D hD
  obtain ⟨ρ, hρ, N₁, hN₁⟩ := hpencil η hη
  obtain ⟨N₂, hN₂⟩ := hcore η ρ hη hη3 hρ D hD
  refine ⟨max N₁ N₂, fun T B hNT hNC hBeq hBcard h12 hdeg _ _ => ?_⟩
  have hT_self : η * (T.card : ℝ) ≤ (T.card : ℝ) := by
    have h1 : η ≤ 1 := by linarith
    have hnn : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdeg_ncard : ∀ b ∈ T, η * (T.card : ℝ) ≤
      (({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | b ∈ L}).ncard : ℝ) := by
    intro b hb
    have hset : {L ∈ linesWithPointsFor 4 (T : Set ℝ²) | b ∈ L} =
        ((B.filter (fun L => b ∈ L) : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) := by
      ext L
      simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, hBeq]
    rw [hset, Set.ncard_coe_finset]
    exact (hdeg b hb).1
  obtain ⟨u, hu, v, hv, huv, T_grid, hTg_sub, hTg_card, hTg_prop⟩ :=
    hN₁ T T ((le_max_left N₁ N₂).trans hNT) hNC (Finset.Subset.refl T) hT_self hdeg_ncard
  exact hN₂ T T_grid B u v ((le_max_right N₁ N₂).trans hNT) hNC hBeq hBcard h12 hdeg
    hu hv huv hTg_sub hTg_card hTg_prop

end OMA.R_Erdos101_erdos_101_R20_H2_R1_H2_R1_H2_R1
