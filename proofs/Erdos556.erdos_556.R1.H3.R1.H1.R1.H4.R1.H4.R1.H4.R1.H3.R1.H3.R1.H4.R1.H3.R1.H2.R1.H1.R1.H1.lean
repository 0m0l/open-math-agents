import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1

-- A single witness for each distance pair covers all allowed weights.
private abbrev Cert := Option (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))

private def coarse21 : ℕ → ℕ → Cert
  | 1, 1 => some (true, 1000, [(some 10, 12), (none, 8)], some none)
  | 1, 2 => some (true, 1000, [(some 10, 12), (none, 8)], some none)
  | 1, 3 => some (true, 1000, [(some 11, 13), (none, 8)], some none)
  | 1, 4 => some (false, 1000, [(none, 12), (none, 8)], some none)
  | 1, 5 => some (false, 1000, [(none, 9)], some none)
  | 1, 6 => some (false, 1000, [(none, 10)], some none)
  | 1, 7 => some (false, 1000, [(none, 8)], some none)
  | 1, 8 => some (false, 1000, [(none, 8)], some none)
  | 2, 2 => some (false, 1000, [(some 12, 14), (none, 8)], some none)
  | 2, 3 => some (false, 1000, [(none, 13), (none, 8)], some none)
  | 2, 4 => some (false, 1000, [(none, 9)], some none)
  | 2, 5 => some (false, 1000, [(none, 8)], some none)
  | 2, 6 => some (false, 1000, [(none, 8)], some none)
  | 3, 3 => some (false, 1000, [(none, 10)], some none)
  | 3, 4 => some (false, 1000, [(none, 8)], some none)
  | 4, 4 => some (false, 1000, [(none, 8)], some none)
  | _, _ => none

private def coarse22 : ℕ → ℕ → Cert
  | 1, 1 => some (true, 1000, [(some 10, 12), (none, 8)], some none)
  | 1, 2 => some (true, 1000, [(none, 11), (none, 8)], some none)
  | 1, 3 => some (false, 1000, [(some 15, 17), (some 13, 15), (none, 11), (none, 8)], some none)
  | 1, 4 => some (false, 1000, [(none, 12), (none, 8)], some none)
  | 1, 5 => some (false, 1000, [(none, 11)], some none)
  | 1, 6 => some (false, 1000, [(none, 11)], some none)
  | 1, 7 => some (false, 1000, [(none, 9)], some none)
  | 1, 8 => some (false, 1000, [(none, 8)], some none)
  | 1, 9 => some (false, 1000, [(none, 8)], some none)
  | 2, 2 => some (false, 1000, [(some 12, 16), (none, 12), (none, 8)], some none)
  | 2, 3 => some (false, 1000, [(none, 12)], some none)
  | 2, 4 => some (false, 1000, [(none, 9)], some none)
  | 2, 5 => some (false, 1000, [(none, 8)], some none)
  | 2, 6 => some (false, 1000, [(none, 8)], some none)
  | 3, 3 => some (false, 1000, [(none, 8)], some none)
  | _, _ => none

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32768 in
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro m lm hm d₁ d₂ ld hd hle hsum
  interval_cases m
  · refine ⟨false, fun _ _ _ _ _ => ⟨coarse21 d₁ d₂, ?_⟩⟩
    simp only [Bool.false_eq_true, if_false]
    have hcap : d₂ ≤ 40 - d₁ := by omega
    interval_cases d₁ <;>
      (norm_num at hcap
       interval_cases d₂ <;> decide +kernel)
  · refine ⟨false, fun _ _ _ _ _ => ⟨coarse22 d₁ d₂, ?_⟩⟩
    simp only [Bool.false_eq_true, if_false]
    have hcap : d₂ ≤ 42 - d₁ := by omega
    interval_cases d₁ <;>
      (norm_num at hcap
       interval_cases d₂ <;> decide +kernel)
