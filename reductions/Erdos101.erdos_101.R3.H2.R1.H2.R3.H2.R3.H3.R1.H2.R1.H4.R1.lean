import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1

/-! # Necessary parameter ranges for dense ordered pairs of secants
Four supporting ordered pairs per point rule out K<=2. Double counting pairs through a common neighbor and disjointness of the four colors rule out the complementary cubic density range. -/
-- Credit: @Aranduil
open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical
namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1_H4_R1

/-- A point with two independent supporting secants consumes four ordered supporting pairs. -/
def H1 : Prop := ∀ V B : Finset ℝ²,
    (∀ a∈B,∀ b∈B,a≠b → (V.filter (fun p => p∈line[ℝ,a,b])).card≤2) →
    (∀ p∈V,∃ a∈B,∃ b∈B,∃ c∈B,∃ d∈B,
      a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
      line[ℝ,a,b]≠line[ℝ,c,d] ∧ p∈line[ℝ,a,b] ∧ p∈line[ℝ,c,d]) →
    2*V.card≤B.card*(B.card-1)

/-- The large-density estimate has no supporting-point hypothesis. -/
def H2 : Prop := ∀ κ : ℝ, 0<κ → (1-Real.sqrt κ)^3≤27*κ^2 → ∀ V : Finset ℝ², 0<V.card →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
      let E := (V0 ×ˢ V1).filter (fun z =>
        let L := line[ℝ, z.1, z.2]
        L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (V0.filter (fun p => p ∈ L)).card = 1 ∧ (V1.filter (fun p => p ∈ L)).card = 1 ∧
        (V2.filter (fun p => p ∈ L)).card = 1 ∧ (V3.filter (fun p => p ∈ L)).card = 1 ∧
        ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q →
          p 1 - (1 : ℝ) * p 0 ≠ q 1 - (1 : ℝ) * q 0 ∧ p 1 - (-1 : ℝ) * p 0 ≠ q 1 - (-1 : ℝ) * q 0)
      (((V0 ×ˢ V0).filter (fun c => c.1 ≠ c.2 ∧
        κ * (V.card : ℝ) ≤ ((V1.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℝ))).card : ℝ)
        < κ * (V.card : ℝ) ^ 2

/-- The outstanding range after both parameter obstructions. -/
def H3 : Prop :=
  ∀ K : ℕ, 3≤K → ∀ κ : ℝ, 0 < κ → 27*κ^2<(1-Real.sqrt κ)^3 → ∃ N : ℕ, ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
      let E := (V0 ×ˢ V1).filter (fun z =>
        let L := line[ℝ, z.1, z.2]
        L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (V0.filter (fun p => p ∈ L)).card = 1 ∧ (V1.filter (fun p => p ∈ L)).card = 1 ∧
        (V2.filter (fun p => p ∈ L)).card = 1 ∧ (V3.filter (fun p => p ∈ L)).card = 1 ∧
        ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q →
          p 1 - (1 : ℝ) * p 0 ≠ q 1 - (1 : ℝ) * q 0 ∧ p 1 - (-1 : ℝ) * p 0 ≠ q 1 - (-1 : ℝ) * q 0)
      (((V0 ×ˢ V0).filter (fun c => c.1 ≠ c.2 ∧
        κ * (V.card : ℝ) ≤ ((V1.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℝ))).card : ℝ)
        < κ * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1.H4 := by
  intro smallK largeDensity remaining K κ hp
  by_cases ksmall : K≤2
  · refine ⟨1,?_⟩
    intro V B n _ _ cost pairs supports
    have slack := smallK V B pairs supports
    have high := cost.trans (Nat.mul_le_mul_right V.card ksmall)
    by_cases bzero : B.card=0
    · rw [bzero] at slack; omega
    · have diff : B.card*(B.card-1)<B.card^2 := by
        rw [pow_two]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
  · by_cases big : (1-Real.sqrt κ)^3≤27*κ^2
    · refine ⟨1,?_⟩
      intro V B n _ _ _ _ _
      exact largeDensity κ hp big V n
    · exact remaining K (by omega) κ hp (by linarith)
end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1_H4_R1
