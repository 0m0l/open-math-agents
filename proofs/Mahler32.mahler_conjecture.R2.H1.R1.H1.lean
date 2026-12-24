import OMAReductions.R_Mahler32_mahler_conjecture_R2_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

/-! Finite orbit certificates for the first 256 starting values. -/

private def times (b : ℕ) : List ℕ :=
  match b with
  | 0 => [2, 1, 0, 10, 4, 9, 0, 3, 8, 1, 0, 2, 21, 7, 0, 6]
  | 1 => [2, 1, 0, 20, 6, 3, 0, 5, 6, 1, 0, 2, 3, 19, 0, 5]
  | 2 => [2, 1, 0, 4, 7, 5, 0, 3, 5, 1, 0, 2, 18, 5, 0, 4]
  | 3 => [2, 1, 0, 7, 23, 3, 0, 6, 4, 1, 0, 2, 3, 4, 0, 15]
  | 4 => [2, 1, 0, 17, 4, 8, 0, 3, 10, 1, 0, 2, 7, 6, 0, 22]
  | 5 => [2, 1, 0, 5, 8, 3, 0, 8, 8, 1, 0, 2, 3, 7, 0, 14]
  | 6 => [2, 1, 0, 4, 6, 16, 0, 3, 7, 1, 0, 2, 5, 9, 0, 4]
  | 7 => [2, 1, 0, 6, 5, 3, 0, 21, 4, 1, 0, 2, 3, 4, 0, 7]
  | 8 => [2, 1, 0, 7, 4, 7, 0, 3, 14, 1, 0, 2, 6, 11, 0, 13]
  | 9 => [2, 1, 0, 11, 27, 3, 0, 5, 15, 1, 0, 2, 3, 6, 0, 5]
  | 10 => [2, 1, 0, 4, 8, 5, 0, 3, 5, 1, 0, 2, 17, 5, 0, 4]
  | 11 => [2, 1, 0, 20, 7, 3, 0, 8, 4, 1, 0, 2, 3, 4, 0, 6]
  | 12 => [2, 1, 0, 6, 4, 6, 0, 3, 6, 1, 0, 2, 10, 13, 0, 7]
  | 13 => [2, 1, 0, 5, 10, 3, 0, 12, 11, 1, 0, 2, 3, 10, 0, 26]
  | 14 => [2, 1, 0, 4, 15, 14, 0, 3, 10, 1, 0, 2, 5, 7, 0, 4]
  | 15 => [2, 1, 0, 9, 5, 3, 0, 7, 4, 1, 0, 2, 3, 4, 0, 10]
  | _ => []

private def testBlock (b : ℕ) : Bool :=
  (List.range 16).all fun i =>
    ((fun m : ℕ => (3*m+1)/2)^[(times b).getD i 0] (16*b+i+1)) % 4 == 3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem blocks_cert : (List.range 16).all testBlock = true := by
  decide

theorem OMA.solution : OMA.R_Mahler32_mahler_conjecture_R2_H1_R1.H1 := by
  intro g hg hle
  let b := (g-1)/16
  let i := (g-1)%16
  have hb : b < 16 := by dsimp [b]; omega
  have hi : i < 16 := by dsimp [i]; omega
  have he : 16*b+i+1 = g := by dsimp [b, i]; omega
  have hblock := (List.all_eq_true.mp blocks_cert) b (List.mem_range.mpr hb)
  have hc := (List.all_eq_true.mp hblock) i (List.mem_range.mpr hi)
  refine ⟨(times b).getD i 0, ?_⟩
  exact (beq_iff_eq.mp (by simpa only [he] using hc))

