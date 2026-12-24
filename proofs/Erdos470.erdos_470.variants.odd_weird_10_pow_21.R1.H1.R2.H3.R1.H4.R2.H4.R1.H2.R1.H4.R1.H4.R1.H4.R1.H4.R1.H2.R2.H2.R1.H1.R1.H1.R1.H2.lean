import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H1_R1

/-!
The first remaining prime is odd and at least 19. Either the cutoff
can be raised to 21, or moving that pair to the prefix leaves six
further pairs. Both descriptions use the very same list of factors.
-/

-- Credit: @qixingyiguan
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H1_R1.H2
  dsimp only
  rintro ⟨large, _, _, _, _, at19⟩ xs ys ⟨hx, hy, len⟩
  cases ys with
  | nil => simp at len
  | cons z zs =>
    rw [List.foldr_cons] at hy
    obtain ⟨lo, gt, pr, odd, pos, tail⟩ := hy
    by_cases big : 21 ≤ z.1
    · exact large xs (z :: zs) ⟨hx, ⟨big, gt, pr, odd, pos, tail⟩, len⟩
    have hz : z.1 = 19 := by
      have := Nat.odd_iff.mp odd
      omega
    have size : zs.length = 6 := by simpa using len
    rw [hz] at tail
    obtain ⟨a, as', ha, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp hx
    obtain ⟨b, bs, hb, hempty, rfl⟩ := List.forall₂_cons_left_iff.mp hrest
    have hbs : bs = [] := List.forall₂_nil_left_iff.mp hempty
    subst bs
    exact at19 [a, b, z] zs
      ⟨.cons ha (.cons hb (.cons ⟨pr, hz.symm, pos, by simp⟩ .nil)), tail, size⟩
