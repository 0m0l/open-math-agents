import OMAReductions.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- For each k try both allowed residue class pairs.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a : ℕ, (a ≤ i ∧ (24*a + 1).Prime ∧ (24*(i-a)+5).Prime) ∨ (a < i ∧ (24*a+17).Prime ∧ (24*(i-a-1)+13).Prime)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases175 (i : ℕ) (lo : 175 ≤ i) (hi : i ≤ 189) : Row i := by
  interval_cases i
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨8, Or.inl (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases190 (i : ℕ) (lo : 190 ≤ i) (hi : i ≤ 204) : Row i := by
  interval_cases i
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨5, Or.inr (by norm_num)⟩
  · exact ⟨9, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases205 (i : ℕ) (lo : 205 ≤ i) (hi : i ≤ 219) : Row i := by
  interval_cases i
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases220 (i : ℕ) (lo : 220 ≤ i) (hi : i ≤ 234) : Row i := by
  interval_cases i
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases235 (i : ℕ) (lo : 235 ≤ i) (hi : i ≤ 249) : Row i := by
  interval_cases i
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨4, Or.inr (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases250 (i : ℕ) (lo : 250 ≤ i) (hi : i ≤ 264) : Row i := by
  interval_cases i
  · exact ⟨5, Or.inr (by norm_num)⟩
  · exact ⟨11, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases265 (i : ℕ) (lo : 265 ≤ i) (hi : i ≤ 279) : Row i := by
  interval_cases i
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨4, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨4, Or.inr (by norm_num)⟩
  · exact ⟨5, Or.inr (by norm_num)⟩
  · exact ⟨9, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases280 (i : ℕ) (lo : 280 ≤ i) (hi : i ≤ 294) : Row i := by
  interval_cases i
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨4, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨4, Or.inr (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases295 (i : ℕ) (lo : 295 ≤ i) (hi : i ≤ 309) : Row i := by
  interval_cases i
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨5, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases310 (i : ℕ) (lo : 310 ≤ i) (hi : i ≤ 324) : Row i := by
  interval_cases i
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨5, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨8, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases325 (i : ℕ) (lo : 325 ≤ i) (hi : i ≤ 339) : Row i := by
  interval_cases i
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases340 (i : ℕ) (lo : 340 ≤ i) (hi : i ≤ 354) : Row i := by
  interval_cases i
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨5, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases355 (i : ℕ) (lo : 355 ≤ i) (hi : i ≤ 369) : Row i := by
  interval_cases i
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases370 (i : ℕ) (lo : 370 ≤ i) (hi : i ≤ 384) : Row i := by
  interval_cases i
  · exact ⟨8, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨5, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases385 (i : ℕ) (lo : 385 ≤ i) (hi : i ≤ 399) : Row i := by
  interval_cases i
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨9, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨9, Or.inr (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases400 (i : ℕ) (lo : 400 ≤ i) (hi : i ≤ 414) : Row i := by
  interval_cases i
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨4, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases415 (i : ℕ) (lo : 415 ≤ i) (hi : i ≤ 429) : Row i := by
  interval_cases i
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨9, Or.inr (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases430 (i : ℕ) (lo : 430 ≤ i) (hi : i ≤ 444) : Row i := by
  interval_cases i
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases445 (i : ℕ) (lo : 445 ≤ i) (hi : i ≤ 459) : Row i := by
  interval_cases i
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨5, Or.inr (by norm_num)⟩
  · exact ⟨10, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases460 (i : ℕ) (lo : 460 ≤ i) (hi : i ≤ 474) : Row i := by
  interval_cases i
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨5, Or.inr (by norm_num)⟩
  · exact ⟨10, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inr (by norm_num)⟩
  · exact ⟨3, Or.inl (by norm_num)⟩
  · exact ⟨4, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩
  · exact ⟨9, Or.inr (by norm_num)⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 175 ≤ i) (hi : i ≤ 474) : Row i := by
  by_cases hb175 : i ≤ 189
  · exact cases175 i (by omega) hb175
  by_cases hb190 : i ≤ 204
  · exact cases190 i (by omega) hb190
  by_cases hb205 : i ≤ 219
  · exact cases205 i (by omega) hb205
  by_cases hb220 : i ≤ 234
  · exact cases220 i (by omega) hb220
  by_cases hb235 : i ≤ 249
  · exact cases235 i (by omega) hb235
  by_cases hb250 : i ≤ 264
  · exact cases250 i (by omega) hb250
  by_cases hb265 : i ≤ 279
  · exact cases265 i (by omega) hb265
  by_cases hb280 : i ≤ 294
  · exact cases280 i (by omega) hb280
  by_cases hb295 : i ≤ 309
  · exact cases295 i (by omega) hb295
  by_cases hb310 : i ≤ 324
  · exact cases310 i (by omega) hb310
  by_cases hb325 : i ≤ 339
  · exact cases325 i (by omega) hb325
  by_cases hb340 : i ≤ 354
  · exact cases340 i (by omega) hb340
  by_cases hb355 : i ≤ 369
  · exact cases355 i (by omega) hb355
  by_cases hb370 : i ≤ 384
  · exact cases370 i (by omega) hb370
  by_cases hb385 : i ≤ 399
  · exact cases385 i (by omega) hb385
  by_cases hb400 : i ≤ 414
  · exact cases400 i (by omega) hb400
  by_cases hb415 : i ≤ 429
  · exact cases415 i (by omega) hb415
  by_cases hb430 : i ≤ 444
  · exact cases430 i (by omega) hb430
  by_cases hb445 : i ≤ 459
  · exact cases445 i (by omega) hb445
  exact cases460 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
