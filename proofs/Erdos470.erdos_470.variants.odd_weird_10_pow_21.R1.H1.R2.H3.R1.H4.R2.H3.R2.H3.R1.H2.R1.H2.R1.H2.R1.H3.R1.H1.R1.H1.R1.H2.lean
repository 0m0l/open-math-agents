import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-!
The first remaining prime is odd and at least 31. Either the cutoff
can be raised to 33, or moving that pair to the prefix leaves five
further pairs. Both descriptions use the very same list of factors.
-/

-- Credit: @qixingyiguan
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2
  dsimp only
  rintro ⟨large, at31⟩ xs ys ⟨hx, hy, len⟩
  cases ys with
  | nil => simp at len
  | cons z zs =>
    rw [List.foldr_cons] at hy
    obtain ⟨lo, gt, pr, odd, pos, tail⟩ := hy
    by_cases big : 33 ≤ z.1
    · exact large xs (z :: zs) ⟨hx, ⟨big, gt, pr, odd, pos, tail⟩, len⟩
    have hz : z.1 = 31 := by
      have := Nat.odd_iff.mp odd
      omega
    have size : zs.length = 5 := by simpa using len
    rw [hz] at tail
    obtain ⟨a, as', ha, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp hx
    obtain ⟨b, bs, hb, hempty, rfl⟩ := List.forall₂_cons_left_iff.mp hrest
    obtain ⟨c, cs, hc, hnil, rfl⟩ := List.forall₂_cons_left_iff.mp hempty
    have hcs : cs = [] := List.forall₂_nil_left_iff.mp hnil
    subst cs
    exact at31 [a, b, c, z] zs
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨pr, hz.symm, pos, by simp⟩ .nil))), tail, size⟩
