import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1

-- For a given pair of distances the ordinary edge bound uses a single
-- certificate. Only the exceptional pairs require a separate witness
-- for each choice of the two degree bounds.
private abbrev Cert := Option (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))

private theorem boundedIndex (x : ℕ) {b : ℕ} (hx : x ≤ b) :
    ∃ i : Fin (b+1), x = i.val := ⟨⟨x, Nat.lt_succ_of_le hx⟩, rfl⟩

private def fine15 : ℕ → ℕ → ℕ → ℕ → Cert
  | 1, 1, 2, 7 => some (false, 1000, [(none, 5)], some none)
  | 1, 1, 2, 8 => some (false, 1000, [(none, 6)], some none)
  | 1, 1, 3, 5 => some (false, 1000, [(none, 6)], some none)
  | 1, 1, 3, 6 => some (false, 1000, [(none, 7)], some none)
  | 1, 1, 3, 7 => some (false, 1000, [(none, 7)], some none)
  | 1, 1, 3, 8 => some (false, 1000, [(none, 7)], some none)
  | 1, 1, 4, 4 => some (false, 1000, [(none, 6)], some none)
  | 1, 1, 4, 5 => some (false, 1000, [(none, 8), (none, 6)], some none)
  | 1, 1, 4, 6 => some (false, 1000, [(none, 8), (none, 6)], some none)
  | 1, 1, 4, 7 => some (false, 1000, [(some 8, 9), (none, 8), (none, 6)], some none)
  | 1, 1, 4, 8 => some (false, 1000, [(some 9, 10), (none, 8), (none, 6)], some none)
  | 1, 1, 5, 5 => some (false, 1000, [(none, 8), (none, 6)], some none)
  | 1, 1, 5, 6 => some (false, 1000, [(some 8, 10), (none, 8), (none, 6)], some none)
  | 1, 1, 5, 7 => some (true, 1000, [(some 8, 10), (none, 8), (none, 6)], some none)
  | 1, 1, 5, 8 => some (true, 1000, [(some 8, 10), (none, 8), (none, 6)], some none)
  | 1, 1, 6, 6 => some (false, 1000, [(some 8, 10), (none, 8), (none, 6)], some none)
  | 1, 1, 6, 7 => some (true, 1000, [(some 8, 10), (none, 8), (none, 6)], some none)
  | 1, 1, 6, 8 => some (true, 1000, [(some 8, 10), (none, 8), (none, 6)], some none)
  | 1, 1, 7, 7 => some (true, 1000, [(some 8, 10), (none, 8), (none, 6)], some none)
  | 1, 1, 7, 8 => some (true, 1000, [(some 8, 10), (none, 8), (none, 6)], some none)
  | 1, 1, 8, 8 => some (true, 1000, [(none, 10), (none, 8), (none, 6)], some none)
  | 1, 2, 3, 6 => some (false, 1000, [(none, 7)], some none)
  | 1, 2, 4, 5 => some (false, 1000, [(none, 8), (none, 6)], some none)
  | 1, 2, 4, 6 => some (false, 1000, [(none, 8), (none, 6)], some none)
  | 1, 2, 5, 4 => some (false, 1000, [(none, 8), (none, 6)], some none)
  | 1, 2, 5, 5 => some (false, 1000, [(none, 8), (none, 6)], some none)
  | 1, 2, 5, 6 => some (false, 1000, [(none, 8), (none, 6)], some none)
  | 1, 2, 6, 3 => some (false, 1000, [(none, 6)], some none)
  | 1, 2, 6, 4 => some (false, 1000, [(none, 8), (none, 6)], some none)
  | 1, 2, 6, 5 => some (false, 1000, [(none, 8), (none, 6)], some none)
  | 1, 2, 6, 6 => some (false, 1000, [(some 8, 10), (none, 8), (none, 6)], some none)
  | 1, 2, 7, 2 => some (false, 1000, [(none, 5)], some none)
  | 1, 2, 7, 3 => some (false, 1000, [(none, 7)], some none)
  | 1, 2, 7, 4 => some (false, 1000, [(none, 8), (none, 6)], some none)
  | 1, 2, 7, 5 => some (false, 1000, [(some 8, 10), (none, 8), (none, 6)], some none)
  | 1, 2, 7, 6 => some (false, 1000, [(some 10, 11), (some 8, 10), (none, 8), (none, 6)], some none)
  | 1, 2, 8, 2 => some (false, 1000, [(none, 6)], some none)
  | 1, 2, 8, 3 => some (false, 1000, [(none, 7)], some none)
  | 1, 2, 8, 4 => some (false, 1000, [(none, 9), (none, 8), (none, 6)], some none)
  | 1, 2, 8, 5 => some (false, 1000, [(some 10, 11), (none, 8), (none, 6)], some none)
  | 1, 2, 8, 6 => some (true, 1000, [(none, 10), (none, 8), (none, 6)], some none)
  | 1, 4, 5, 4 => some (false, 1000, [(none, 7)], some none)
  | 1, 4, 5, 5 => some (false, 1000, [(none, 8)], some none)
  | 1, 4, 6, 4 => some (false, 1000, [(none, 8)], some none)
  | 1, 4, 6, 5 => some (false, 1000, [(none, 8)], some none)
  | 1, 4, 7, 3 => some (false, 1000, [(none, 7)], some none)
  | 1, 4, 7, 4 => some (false, 1000, [(none, 8)], some none)
  | 1, 4, 7, 5 => some (false, 1000, [(none, 9), (none, 7)], some none)
  | 1, 4, 8, 2 => some (false, 1000, [(none, 5)], some none)
  | 1, 4, 8, 3 => some (false, 1000, [(none, 7)], some none)
  | 1, 4, 8, 4 => some (false, 1000, [(none, 8)], some none)
  | 1, 4, 8, 5 => some (false, 1000, [(none, 9), (none, 7)], some none)
  | 2, 2, 4, 5 => some (false, 1000, [(none, 8), (none, 6)], some none)
  | 2, 2, 4, 6 => some (false, 1000, [(none, 8), (none, 6)], some none)
  | 2, 2, 5, 5 => some (false, 1000, [(none, 8), (none, 6)], some none)
  | 2, 2, 5, 6 => some (false, 1000, [(some 8, 10), (none, 8), (none, 6)], some none)
  | 2, 2, 6, 6 => some (false, 1000, [(some 8, 10), (none, 8), (none, 6)], some none)
  | _, _, _, _ => none

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32768 in
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro m lm hm d₁ d₂ ld hd hle hsum
  have em : m = 15 := by omega
  subst m
  interval_cases d₁
  · have hcap : d₂ ≤ 27 := by omega
    interval_cases d₂
    · refine ⟨true, ?_⟩
      intro x y hx hy hxy
      change x ≤ 8 at hx
      change y ≤ 8 at hy
      interval_cases x
      · refine ⟨fine15 1 1 0 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 1 1 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 1 2 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 1 3 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 1 4 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 1 5 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 1 6 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 1 7 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 1 8 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
    · refine ⟨true, ?_⟩
      intro x y hx hy hxy
      change x ≤ 8 at hx
      change y ≤ 6 at hy
      interval_cases x
      · refine ⟨fine15 1 2 0 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 2 1 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 2 2 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 2 3 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 2 4 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 2 5 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 2 6 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 2 7 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 2 8 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (true, 1000, [(some 11, 12), (some 9, 11), (none, 9), (none, 8), (none, 7)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨true, ?_⟩
      intro x y hx hy hxy
      change x ≤ 8 at hx
      change y ≤ 5 at hy
      interval_cases x
      · refine ⟨fine15 1 4 0 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 4 1 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 4 2 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 4 3 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 4 4 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 4 5 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 4 6 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 4 7 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 1 4 8 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(some 9, 11), (none, 9), (none, 8), (none, 7)], some none), ?_⟩⟩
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
  · have hcap : d₂ ≤ 26 := by omega
    interval_cases d₂
    · refine ⟨true, ?_⟩
      intro x y hx hy hxy
      change x ≤ 6 at hx
      change y ≤ 6 at hy
      interval_cases x
      · refine ⟨fine15 2 2 0 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 2 2 1 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 2 2 2 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 2 2 3 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 2 2 4 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 2 2 5 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
      · refine ⟨fine15 2 2 6 y, ?_⟩
        obtain ⟨k, rfl⟩ := boundedIndex y hy
        revert k
        decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(some 9, 11), (none, 9), (none, 7)], some none), ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨some (false, 1000, [(none, 8)], some none), ?_⟩⟩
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
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
    · refine ⟨false, fun _ _ _ _ _ => ⟨none, ?_⟩⟩
      simp only [Bool.false_eq_true, if_false]
      decide +kernel
  · have hcap : d₂ ≤ 24 := by omega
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
  · have hcap : d₂ ≤ 23 := by omega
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
  · have hcap : d₂ ≤ 22 := by omega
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
  · have hcap : d₂ ≤ 21 := by omega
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
