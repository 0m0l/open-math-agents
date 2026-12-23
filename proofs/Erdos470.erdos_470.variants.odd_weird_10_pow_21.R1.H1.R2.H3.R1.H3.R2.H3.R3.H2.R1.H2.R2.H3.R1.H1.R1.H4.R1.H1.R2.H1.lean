import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H1_R2

/-- The only prime in the interval from 1225 through 1230 is 1229.
In that case move the first prime power into the fixed part of the list. -/
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H1_R2.H1 := by
  intro alt xs ys fits order n small weird minimal
  obtain ⟨fixed, tail, len⟩ := fits
  rcases ys with _ | ⟨⟨p, e⟩, ys⟩
  · simp at len
  obtain ⟨hstart, hpTwo, hprime, hodd, he, rest⟩ := tail
  by_cases hlarge : 1231 ≤ p
  · apply alt.2 xs ((p, e) :: ys) _ order small weird minimal
    exact ⟨fixed, ⟨hlarge, hpTwo, hprime, hodd, he, rest⟩, len⟩
  · have eq : p = 1229 := by
      interval_cases p <;> first | rfl | norm_num at hprime
    subst p
    have fixed' := List.rel_append fixed (List.Forall₂.cons (a := (1229,1,false)) (b := (1229,e))
      ⟨hprime, rfl, he, by simp⟩ List.Forall₂.nil)
    have hlen : ys.length = 2 := by simpa using len
    apply alt.1 (xs ++ [(1229, e)]) ys ⟨fixed', rest, hlen⟩
    · simpa [List.append_assoc] using order
    · simpa [List.append_assoc, n] using small
    · simpa [List.append_assoc, n] using weird
    · simpa [List.append_assoc, n] using minimal
