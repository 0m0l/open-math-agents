import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1

-- For a given pair of distances the ordinary edge bound uses a single
-- certificate. Only the exceptional pairs require a separate witness
-- for each choice of the two degree bounds.
private abbrev Cert := Option (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))

private theorem boundedIndex (x : ℕ) {b : ℕ} (hx : x ≤ b) :
    ∃ i : Fin (b+1), x = i.val := ⟨⟨x, Nat.lt_succ_of_le hx⟩, rfl⟩

private def fine18 : ℕ → ℕ → ℕ → ℕ → Cert
  | 1, 1, 2, 9 => some (false, 1000, [(none, 6)], some none)
  | 1, 1, 3, 7 => some (false, 1000, [(none, 7)], some none)
  | 1, 1, 3, 8 => some (false, 1000, [(none, 7)], some none)
  | 1, 1, 3, 9 => some (false, 1000, [(none, 7)], some none)
  | 1, 1, 4, 6 => some (false, 1000, [(none, 8)], some none)
  | 1, 1, 4, 7 => some (false, 1000, [(none, 8)], some none)
  | 1, 1, 4, 8 => some (false, 1000, [(none, 8)], some none)
  | 1, 1, 4, 9 => some (false, 1000, [(none, 9), (none, 8)], some none)
  | 1, 1, 5, 5 => some (false, 1000, [(none, 8)], some none)
  | 1, 1, 5, 6 => some (false, 1000, [(none, 8)], some none)
  | 1, 1, 5, 7 => some (false, 1000, [(none, 8)], some none)
  | 1, 1, 5, 8 => some (false, 1000, [(none, 10), (none, 8)], some none)
  | 1, 1, 5, 9 => some (false, 1000, [(some 10, 11), (none, 8)], some none)
  | 1, 1, 6, 6 => some (false, 1000, [(none, 8)], some none)
  | 1, 1, 6, 7 => some (false, 1000, [(some 8, 10), (none, 8)], some none)
  | 1, 1, 6, 8 => some (false, 1000, [(some 10, 12), (some 8, 10), (none, 8)], some none)
  | 1, 1, 6, 9 => some (true, 1000, [(none, 8)], some none)
  | 1, 1, 7, 7 => some (true, 1000, [(some 8, 10), (none, 8)], some none)
  | 1, 1, 7, 8 => some (true, 1000, [(none, 8)], some none)
  | 1, 1, 7, 9 => some (true, 1000, [(none, 8)], some none)
  | 1, 1, 8, 8 => some (true, 1000, [(none, 8)], some none)
  | 1, 1, 8, 9 => some (true, 1000, [(none, 8)], some none)
  | 1, 1, 9, 9 => some (true, 1000, [(none, 10), (none, 8)], some none)
  | _, _, _, _ => none

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32768 in
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro m lm hm d₁ d₂ ld hd hle hsum
  have em : m = 18 := by omega
  subst m
  interval_cases d₁
  · have hcap : d₂ ≤ 33 := by omega
    interval_cases d₂
    · refine ⟨true, ?_⟩
      intro x y hx hy hxy
      change x ≤ 9 at hx
      change y ≤ 9 at hy
      interval_cases x
      · refine ⟨fine18 1 1 0 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine18 1 1 1 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine18 1 1 2 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine18 1 1 3 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine18 1 1 4 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine18 1 1 5 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine18 1 1 6 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine18 1 1 7 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine18 1 1 8 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine18 1 1 9 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (true, 1000, [(some 8, 10), (none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (true, 1000, [(some 9, 11), (none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(some 11, 12), (none, 9), (none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 9)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
  · have hcap : d₂ ≤ 32 := by omega
    interval_cases d₂
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (true, 1000, [(some 10, 12), (none, 8)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(some 11, 12), (none, 9)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 9)], some none), ?_⟩⟩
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
  · have hcap : d₂ ≤ 31 := by omega
    interval_cases d₂
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 10)], some none), ?_⟩⟩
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
  · have hcap : d₂ ≤ 30 := by omega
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
  · have hcap : d₂ ≤ 29 := by omega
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
  · have hcap : d₂ ≤ 28 := by omega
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
