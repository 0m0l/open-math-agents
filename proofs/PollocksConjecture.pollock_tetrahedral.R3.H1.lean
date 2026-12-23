import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_R3

-- Credit: @jaltez
-- Credit: @chaselario

open PollocksConjecture

private def pollOr : List ℕ → ℕ
  | [] => 0
  | a :: l => a ||| pollOr l

private theorem pollOr_sound (l : List ℕ) (n : ℕ)
    (h : (pollOr l).testBit n = true) : ∃ w ∈ l, w.testBit n = true := by
  induction l with
  | nil => simp [pollOr] at h
  | cons a l ih =>
    simp only [pollOr, Nat.testBit_or, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨w, hw, hb⟩ := ih h
      exact ⟨w, List.mem_cons_of_mem a hw, hb⟩

private def pollRange (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  pollOr ((List.range m).map f)

private theorem pollRange_sound {m n : ℕ} {f : ℕ → ℕ}
    (h : (pollRange m f).testBit n = true) :
    ∃ i, i < m ∧ (f i).testBit n = true := by
  obtain ⟨w, hw, hb⟩ := pollOr_sound ((List.range m).map f) n h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  exact ⟨i, List.mem_range.mp hi, hb⟩

private theorem pollUnshift {m s n : ℕ} (h : (m <<< s).testBit n = true) :
    ∃ r, n = r + s ∧ m.testBit r = true := by
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  exact ⟨n - s, by have hx := h.1; omega, h.2⟩

private def pollY (d : ℕ) : ℕ :=
  pollRange (d + 1) (fun y => 2 ^ ((d + 1) * y ^ 2))

private def pollX (c d : ℕ) : ℕ :=
  let m := pollY d
  pollRange (c + 1) (fun x => m <<<
    (2 * tetrahedral c + 2 * tetrahedral d + (c + 1) * x ^ 2))

private def pollOffsets : ℕ :=
  pollRange 27 (fun c => pollRange 3 (fun g => pollX c (c + g)))

private def pollFull : ℕ :=
  let m := pollOffsets
  pollRange 61 (fun k => m <<< tetrahedral k)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem pollCover : pollFull % 2^38483 = 2^38483 - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_PollocksConjecture_pollock_tetrahedral_R3.H1 := by
  intro N hN
  have hlt : N < 38483 := by omega
  have hb : (pollFull % 2^38483).testBit N = true := by
    rw [pollCover, Nat.testBit_two_pow_sub_one]
    simp [hlt]
  have hfull : pollFull.testBit N = true := by
    simpa [Nat.testBit_mod_two_pow, hlt] using hb
  obtain ⟨k, _, hk⟩ := pollRange_sound (f := fun k => pollOffsets <<< tetrahedral k) hfull
  obtain ⟨r, hr, ho⟩ := pollUnshift hk
  obtain ⟨c, _, hc⟩ := pollRange_sound (f := fun c => pollRange 3 (fun g => pollX c (c+g))) ho
  obtain ⟨g, hg, hx⟩ := pollRange_sound hc
  let d := c + g
  change (pollX c d).testBit r = true at hx
  obtain ⟨x, hxlt, hxs⟩ := pollRange_sound
    (f := fun x => pollY d <<< (2 * tetrahedral c + 2 * tetrahedral d + (c+1)*x^2)) hx
  obtain ⟨t, ht, hy⟩ := pollUnshift hxs
  obtain ⟨y, hylt, hys⟩ := pollRange_sound (f := fun y => 2^((d+1)*y^2)) hy
  simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hys
  refine ⟨k, c, d, x, y, ?_, ?_, by omega, by omega, ?_⟩
  · dsimp [d]; omega
  · dsimp [d]; omega
  · rw [hr, ht, ← hys]
    ring
