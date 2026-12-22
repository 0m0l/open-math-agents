import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H2_R1

-- Credit: @NathanNT
open Finset
open scoped Classical

-- The two-point uniqueness theorem used below is part of the imported
-- Erdos101 R11 reduction (LTS wiki declaration 845819).
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H2_R1.H3 := by
  intro Z U Q z sub zu cap blocks
  let star := Q.filter (fun F => z ∈ F)
  let lost := star.filter (fun F => ¬ F ⊆ U)
  have pick : ∀ F : lost, ∃ x : ↥(Z \ U), x.val ∈ F.val := by
    intro F
    obtain ⟨hit, bad⟩ := mem_filter.mp F.property
    obtain ⟨x, xf, xu⟩ := not_subset.mp bad
    exact ⟨⟨x, mem_sdiff.mpr ⟨(blocks _ (mem_filter.mp hit).1).1 xf, xu⟩⟩, xf⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro F G same
    obtain ⟨fq, zf⟩ := mem_filter.mp (mem_filter.mp F.property).1
    obtain ⟨gq, zg⟩ := mem_filter.mp (mem_filter.mp G.property).1
    obtain ⟨fs, fc, fl⟩ := blocks _ fq
    obtain ⟨gs, gc, gl⟩ := blocks _ gq
    have ne : z ≠ (f F).val := by
      intro eq
      exact (mem_sdiff.mp (f F).property).2 (eq ▸ zu)
    apply Subtype.ext
    apply OMA.R_Erdos101_erdos_101_R11.complex_quad_unique_of_two_pts
      cap fs fc fl gs gc gl ne zf (hf F) zg
    rw [same]
    exact hf G
  have bound : lost.card ≤ Z.card - U.card := by
    rw [← card_sdiff_of_subset sub]
    exact card_le_card_of_injective inj
  have parts : (Q.filter (fun F => z ∈ F ∧ F ⊆ U)).card + lost.card = star.card := by
    simpa only [star, lost, filter_filter] using
      (card_filter_add_card_filter_not (s := star) (fun F => F ⊆ U))
  exact parts.symm.le.trans (Nat.add_le_add_left bound _)
