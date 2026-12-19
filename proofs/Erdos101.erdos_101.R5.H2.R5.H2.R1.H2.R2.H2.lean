import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2

open EuclideanGeometry
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R5

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2.H2 := by
  intro V p hp
  dsimp only
  set Ls := (four_lines_finite V).toFinset.filter (fun L => p ∈ L)
  set companions := fun L : AffineSubspace ℝ ℝ² => (V.filter (fun x => x ∈ L)).erase p
  have hcard : ∀ L ∈ Ls, (companions L).card = 3 := by
    intro L hL
    have hL' : L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ p ∈ L := by
      simpa [Ls] using hL
    have h4 : (V.filter (fun x => x ∈ L)).card = 4 := four_points hL'.1
    have hp_mem : p ∈ V.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hp, hL'.2⟩
    have herase := Finset.card_erase_of_mem hp_mem
    dsimp only [companions]
    omega
  constructor
  · apply Finset.card_image_of_injOn
    intro L₁ hL₁ L₂ hL₂ heq
    have hL₁' : L₁ ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ p ∈ L₁ := by simpa [Ls] using hL₁
    have hL₂' : L₂ ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ p ∈ L₂ := by simpa [Ls] using hL₂
    have hpos : 0 < (companions L₁).card := by rw [hcard L₁ hL₁]; omega
    obtain ⟨q, hq₁⟩ := Finset.card_pos.mp hpos
    have hq₂ : q ∈ companions L₂ := heq ▸ hq₁
    have hqp : q ≠ p := (Finset.mem_erase.mp hq₁).1
    have hqL₁ : q ∈ L₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hq₁).2).2
    have hqL₂ : q ∈ L₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hq₂).2).2
    rw [← line_through hL₁'.1 hL₁'.2 hqL₁ hqp.symm, line_through hL₂'.1 hL₂'.2 hqL₂ hqp.symm]
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨L, hL, rfl⟩
    exact hcard L hL
