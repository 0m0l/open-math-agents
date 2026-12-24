import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨h0, _, h2, _⟩ xs ys ⟨hslots, hys, hlen⟩ hsort
  obtain ⟨x0, x1, x2, rfl⟩ := List.length_eq_three.mp hslots.length_eq.symm
  cases hslots with
  | cons hx0 hslots1 =>
    cases hslots1 with
    | cons hx1 hslots2 =>
      cases hslots2 with
      | cons hx2 hslots3 =>
        cases hslots3 with
        | nil =>
          dsimp only at hx0 hx1 hx2
          by_cases he : x1.2 = 1
          · refine h0 [x0, x1, x2] ys ⟨?_, hys, hlen⟩ hsort
            exact .cons hx0 (.cons ⟨hx1.1, hx1.2.1, hx1.2.2.1, fun _ => he.symm⟩ (.cons hx2 .nil))
          · refine h2 [x0, x1, x2] ys ⟨?_, hys, hlen⟩ hsort
            exact .cons hx0 (.cons ⟨hx1.1, hx1.2.1, by change 2 ≤ x1.2; omega, fun h => by cases h⟩ (.cons hx2 .nil))
