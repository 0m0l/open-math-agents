import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Split by the two distances, with one weight-independent witness in each box.
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32768 in
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro m lm hm d₁ d₂ ld hd hle hsum
  have em : m = 17 := by omega
  subst m
  interval_cases d₁
  · have hcap : d₂ ≤ 30 := by omega
    interval_cases d₂
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (true, 1000, [(some 10, 12), (none, 10), (none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 10), (none, 7)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 9)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 7)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
  · have hcap : d₂ ≤ 29 := by omega
    interval_cases d₂
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
  · have hcap : d₂ ≤ 28 := by omega
    interval_cases d₂
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
  · have hcap : d₂ ≤ 27 := by omega
    interval_cases d₂
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
  · have hcap : d₂ ≤ 26 := by omega
    interval_cases d₂
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
  · have hcap : d₂ ≤ 25 := by omega
    interval_cases d₂
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
