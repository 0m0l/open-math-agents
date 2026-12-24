import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1

-- For a given pair of distances the ordinary edge bound uses a single
-- certificate. Only the exceptional pairs require a separate witness
-- for each choice of the two degree bounds.
private abbrev Cert := Option (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))

private theorem boundedIndex (x : ℕ) {b : ℕ} (hx : x ≤ b) :
    ∃ i : Fin (b+1), x = i.val := ⟨⟨x, Nat.lt_succ_of_le hx⟩, rfl⟩

private def fine23 : ℕ → ℕ → ℕ → ℕ → Cert
  | 1, 1, 3, 10 => some (false, 1000, [(none, 7)], some none)
  | 1, 1, 3, 11 => some (false, 1000, [(none, 7)], some none)
  | 1, 1, 3, 12 => some (false, 1000, [(none, 7)], some none)
  | 1, 1, 4, 9 => some (false, 1000, [(none, 8)], some none)
  | 1, 1, 4, 10 => some (false, 1000, [(none, 8)], some none)
  | 1, 1, 4, 11 => some (false, 1000, [(none, 8)], some none)
  | 1, 1, 4, 12 => some (false, 1000, [(none, 9)], some none)
  | 1, 1, 5, 7 => some (false, 1000, [(none, 8)], some none)
  | 1, 1, 5, 8 => some (false, 1000, [(none, 8)], some none)
  | 1, 1, 5, 9 => some (false, 1000, [(none, 8)], some none)
  | 1, 1, 5, 10 => some (false, 1000, [(none, 10)], some none)
  | 1, 1, 5, 11 => some (false, 1000, [(none, 10)], some none)
  | 1, 1, 5, 12 => some (false, 1000, [(none, 10)], some none)
  | 1, 1, 6, 6 => some (false, 1000, [(none, 8)], some none)
  | 1, 1, 6, 7 => some (false, 1000, [(none, 8)], some none)
  | 1, 1, 6, 8 => some (false, 1000, [(none, 10)], some none)
  | 1, 1, 6, 9 => some (false, 1000, [(none, 10), (none, 8)], some none)
  | 1, 1, 6, 10 => some (false, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 6, 11 => some (false, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 6, 12 => some (false, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 7, 7 => some (false, 1000, [(none, 10), (none, 8)], some none)
  | 1, 1, 7, 8 => some (false, 1000, [(none, 10), (none, 8)], some none)
  | 1, 1, 7, 9 => some (false, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 7, 10 => some (false, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 7, 11 => some (false, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 7, 12 => some (false, 1000, [(some 12, 15), (none, 10)], some none)
  | 1, 1, 8, 8 => some (false, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 8, 9 => some (false, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 8, 10 => some (false, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 8, 11 => some (false, 1000, [(some 12, 16), (none, 12), (none, 8)], some none)
  | 1, 1, 8, 12 => some (false, 1000, [(some 16, 17), (none, 12), (none, 8)], some none)
  | 1, 1, 9, 9 => some (false, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 9, 10 => some (false, 1000, [(some 12, 16), (none, 12), (none, 8)], some none)
  | 1, 1, 9, 11 => some (false, 1000, [(some 16, 18), (none, 12), (none, 8)], some none)
  | 1, 1, 9, 12 => some (true, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 10, 10 => some (true, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 10, 11 => some (true, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 10, 12 => some (true, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 11, 11 => some (true, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 11, 12 => some (true, 1000, [(none, 12), (none, 8)], some none)
  | 1, 1, 12, 12 => some (true, 1000, [(none, 12), (none, 8)], some none)
  | _, _, _, _ => none

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32768 in
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro m lm hm d₁ d₂ ld hd hle hsum
  have em : m = 23 := by omega
  subst m
  interval_cases d₁
  · have hcap : d₂ ≤ 43 := by omega
    interval_cases d₂
    · refine ⟨true, ?_⟩
      intro x y hx hy hxy
      change x ≤ 12 at hx
      change y ≤ 12 at hy
      interval_cases x
      · refine ⟨fine23 1 1 0 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine23 1 1 1 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine23 1 1 2 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine23 1 1 3 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine23 1 1 4 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine23 1 1 5 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine23 1 1 6 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine23 1 1 7 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine23 1 1 8 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine23 1 1 9 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine23 1 1 10 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine23 1 1 11 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine23 1 1 12 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (true, 1000, [(some 13, 16), (none, 12), (none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(some 16, 17), (some 12, 13), (none, 10), (none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(some 13, 15), (none, 11), (none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 12), (none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 11)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 11)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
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
  · have hcap : d₂ ≤ 42 := by omega
    interval_cases d₂
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(some 14, 16), (none, 10)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 12), (none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 9)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 9)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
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
  · have hcap : d₂ ≤ 41 := by omega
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
  · have hcap : d₂ ≤ 40 := by omega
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
  · have hcap : d₂ ≤ 39 := by omega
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
  · have hcap : d₂ ≤ 38 := by omega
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
  · have hcap : d₂ ≤ 37 := by omega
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
