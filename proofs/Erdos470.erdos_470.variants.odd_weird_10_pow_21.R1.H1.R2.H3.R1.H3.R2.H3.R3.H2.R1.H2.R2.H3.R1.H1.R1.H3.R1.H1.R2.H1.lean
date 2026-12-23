import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2

/- Credit: Astra 6.3 Medium. The next prime in [1203,1215) can only be 1213.
Move it into the fixed prefix, preserving the list on which the arithmetic depends. -/

private theorem extendPrefix {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} {y : β} (hxy : R x y) :
    List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons hab _ ih => exact .cons hab ih

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2.H1 := by
  rintro ⟨small, large⟩ xs ys ⟨hs, hy, len⟩
  cases ys with
  | nil => simp at len
  | cons y ys =>
    simp only [List.foldr_cons] at hy
    obtain ⟨lo, gt, prime, odd, pos, rest⟩ := hy
    by_cases h : 1215 ≤ y.1
    · exact large xs (y :: ys) ⟨hs, ⟨h, gt, prime, odd, pos, rest⟩, len⟩
    have eq : y.1 = 1213 := by
      have p := prime
      generalize y.1 = q at lo h p ⊢
      interval_cases q <;> first | rfl | norm_num at p
    rw [eq] at rest
    have hx := extendPrefix hs (x := (1213, 1, false)) (y := y)
      ⟨prime, eq.symm, pos, by simp⟩
    have step := small (xs ++ [y]) ys ⟨hx, rest, by simpa using len⟩
    rw [List.append_assoc, List.singleton_append] at step
    exact step
