import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R1
open Finset

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R3.H4.R1.H2
-- Shorter proof of the identical statement: port of the merged proof of Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R3.H3.R1.H2.R1.H2 on main.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R1.H2 := by
  intro V X Y G hXY hG
  classical
  have key : ∀ L ∈ G, ∃ z ∈ X ×ˢ Y, line[ℝ, z.1, z.2] = L := by
    intro L hL
    obtain ⟨⟨⟨p, -, q, -, -, hL'⟩, -⟩, ⟨x, hx, hxL⟩, ⟨y, hy, hyL⟩⟩ := hG L hL
    subst hL'
    exact ⟨(x, y), mem_product.2 ⟨hx, hy⟩, affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL
      (by rintro (h : x = y); subst h; exact disjoint_left.1 hXY hx hy)⟩
  choose! f hf hfL using key
  calc G.card = (G.image f).card :=
        (card_image_of_injOn (fun a ha b hb hab => by
          rw [← hfL a ha, ← hfL b hb]; exact congrArg (fun z => line[ℝ, z.1, z.2]) hab)).symm
    _ ≤ _ := card_le_card (by
      intro z hz
      obtain ⟨L, hL, rfl⟩ := mem_image.1 hz
      exact mem_filter.2 ⟨hf L hL, by rw [hfL L hL]; exact hL⟩)
