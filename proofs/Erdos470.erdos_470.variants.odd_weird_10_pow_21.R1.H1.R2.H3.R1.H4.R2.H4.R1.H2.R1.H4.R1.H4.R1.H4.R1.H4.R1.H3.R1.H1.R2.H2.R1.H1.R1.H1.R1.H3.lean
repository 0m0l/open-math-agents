import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1

/-!
An odd prime between 13 and 20 is 13, 17 or 19. Move that pair to the
prefix, or keep the whole suffix when its first prime is at least 21.
-/

-- Credit: @qixingyiguan
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.H3
  dsimp only
  rintro ⟨at17, large, _, _, _, _, at13, at19⟩ xs ys ⟨hx, hy, len⟩
  cases ys with
  | nil => simp at len
  | cons z zs =>
    rw [List.foldr_cons] at hy
    obtain ⟨lo, gt, pr, odd, pos, tail⟩ := hy
    by_cases big : 21 ≤ z.1
    · exact large xs (z :: zs) ⟨hx, ⟨big, gt, pr, odd, pos, tail⟩, len⟩
    have not15 : z.1 ≠ 15 := by
      intro eq
      rw [eq] at pr
      exact (by decide : ¬ Nat.Prime 15) pr
    have choices : z.1 = 13 ∨ z.1 = 17 ∨ z.1 = 19 := by
      have := Nat.odd_iff.mp odd
      omega
    have size : zs.length = 6 := by simpa using len
    obtain ⟨a, as', ha, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp hx
    obtain ⟨b, bs, hb, hempty, rfl⟩ := List.forall₂_cons_left_iff.mp hrest
    have hbs : bs = [] := List.forall₂_nil_left_iff.mp hempty
    subst bs
    rcases choices with hz | hz | hz
    · rw [hz] at tail
      exact at13 [a, b, z] zs
        ⟨.cons ha (.cons hb (.cons ⟨pr, hz.symm, pos, by simp⟩ .nil)), tail, size⟩
    · rw [hz] at tail
      exact at17 [a, b, z] zs
        ⟨.cons ha (.cons hb (.cons ⟨pr, hz.symm, pos, by simp⟩ .nil)), tail, size⟩
    · rw [hz] at tail
      exact at19 [a, b, z] zs
        ⟨.cons ha (.cons hb (.cons ⟨pr, hz.symm, pos, by simp⟩ .nil)), tail, size⟩
