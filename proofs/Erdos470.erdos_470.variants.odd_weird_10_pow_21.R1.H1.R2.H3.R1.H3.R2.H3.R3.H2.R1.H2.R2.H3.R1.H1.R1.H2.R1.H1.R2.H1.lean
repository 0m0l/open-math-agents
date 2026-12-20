import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2

/-- A prime between 1183 and 1188 must be 1187. Move this factor into the fixed
list, or use the second hypothesis if the remaining factors start at 1189. -/
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2.H1 := by
  intro alt xs ys fits order n small weird minimal
  obtain ⟨fixed, tail, len⟩ := fits
  rcases ys with _ | ⟨⟨p, e⟩, ys⟩
  · simp at len
  obtain ⟨hstart, hpTwo, hprime, hodd, he, rest⟩ := tail
  by_cases hlarge : 1189 ≤ p
  · apply alt.2 xs ((p, e) :: ys) _ order small weird minimal
    exact ⟨fixed, ⟨hlarge, hpTwo, hprime, hodd, he, rest⟩, len⟩
  · have eq : p = 1187 := by
      interval_cases p <;> first | rfl | norm_num at hprime
    subst p
    have fixed' := List.rel_append fixed (List.Forall₂.cons (a := (1187,1,false)) (b := (1187,e))
      ⟨hprime, rfl, he, by simp⟩ List.Forall₂.nil)
    have hlen : ys.length = 2 := by simpa using len
    apply alt.1 (xs ++ [(1187, e)]) ys ⟨fixed', rest, hlen⟩
    · simpa [List.append_assoc] using order
    · simpa [List.append_assoc, n] using small
    · simpa [List.append_assoc, n] using weird
    · simpa [List.append_assoc, n] using minimal
