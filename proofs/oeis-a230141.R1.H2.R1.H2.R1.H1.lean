import OMAReductions.R_oeis_a230141_R1_H2_R1_H2_R1

-- Test the three defining primes for each term of A230138.
open OMA.S_oeis_a230141
private abbrev Row (i : ℕ) : Prop :=
  i ≠ 201 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ y ≤ z ∧ x+y+z=i ∧ OMA.S_oeis_a230141.InA230138 (6*x-1) ∧ OMA.S_oeis_a230141.InA230138 (6*y-1) ∧ OMA.S_oeis_a230141.InA230138 (6*z-1) ∧ (6*(y+z)+1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases201 (i : ℕ) (lo : 201 ≤ i) (hi : i ≤ 210) : Row i := by
  interval_cases i
  · exact fun h => absurd rfl h
  · exact fun _ => ⟨2, 100, 100, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 10, 192, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 10, 192, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 10, 192, by norm_num [InA230138]⟩
  · exact fun _ => ⟨25, 38, 143, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 103, 103, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 103, 103, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 103, 103, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 100, 100, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases211 (i : ℕ) (lo : 211 ≤ i) (hi : i ≤ 220) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5, 103, 103, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 10, 192, by norm_num [InA230138]⟩
  · exact fun _ => ⟨38, 38, 137, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 10, 192, by norm_num [InA230138]⟩
  · exact fun _ => ⟨33, 47, 135, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 2, 213, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 3, 213, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 25, 192, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 25, 192, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 25, 192, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases221 (i : ℕ) (lo : 221 ≤ i) (hi : i ≤ 230) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5, 3, 213, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 1, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 1, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 1, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 2, 213, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 1, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 25, 192, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 3, 213, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 25, 192, by norm_num [InA230138]⟩
  · exact fun _ => ⟨30, 100, 100, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases231 (i : ℕ) (lo : 231 ≤ i) (hi : i ≤ 240) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 10, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 10, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 10, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨17, 25, 192, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 10, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨30, 103, 103, by norm_num [InA230138]⟩
  · exact fun _ => ⟨72, 30, 135, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 17, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 25, 213, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 25, 213, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases241 (i : ℕ) (lo : 241 ≤ i) (hi : i ≤ 250) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, 25, 213, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 17, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 107, 135, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 1, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 1, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 3, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 3, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 5, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 1, 247, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 1, 247, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases251 (i : ℕ) (lo : 251 ≤ i) (hi : i ≤ 260) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, 1, 247, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 5, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 1, 247, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 107, 135, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 3, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨103, 10, 143, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 5, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 10, 247, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 10, 248, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 10, 248, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases261 (i : ℕ) (lo : 261 ≤ i) (hi : i ≤ 270) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, 10, 248, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 10, 247, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 10, 248, by norm_num [InA230138]⟩
  · exact fun _ => ⟨17, 5, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨17, 1, 247, by norm_num [InA230138]⟩
  · exact fun _ => ⟨23, 1, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 10, 247, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 10, 248, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 10, 247, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 10, 248, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases271 (i : ℕ) (lo : 271 ≤ i) (hi : i ≤ 280) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 2, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 3, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 3, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 3, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 2, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 3, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨30, 5, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 30, 247, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 10, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 10, 268, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases281 (i : ℕ) (lo : 281 ≤ i) (hi : i ≤ 290) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, 10, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 30, 247, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 10, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 5, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 5, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 5, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 30, 247, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 5, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 30, 247, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 10, 268, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases291 (i : ℕ) (lo : 291 ≤ i) (hi : i ≤ 300) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 12, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 23, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 72, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 10, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 10, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 10, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 72, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 10, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 30, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 30, 268, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases301 (i : ℕ) (lo : 301 ≤ i) (hi : i ≤ 310) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 17, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 17, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 17, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 72, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 17, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨23, 5, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨17, 12, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 30, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨17, 72, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 17, 283, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases311 (i : ℕ) (lo : 311 ≤ i) (hi : i ≤ 320) : Row i := by
  interval_cases i
  · exact fun _ => ⟨33, 10, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 33, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 33, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 30, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 30, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 30, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨17, 17, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 30, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨72, 5, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨30, 12, 278, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases321 (i : ℕ) (lo : 321 ≤ i) (hi : i ≤ 330) : Row i := by
  interval_cases i
  · exact fun _ => ⟨10, 33, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨30, 72, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 30, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨33, 23, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 30, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 47, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 47, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 47, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨38, 23, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 47, 278, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases331 (i : ℕ) (lo : 331 ≤ i) (hi : i ≤ 340) : Row i := by
  interval_cases i
  · exact fun _ => ⟨33, 30, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨137, 3, 192, by norm_num [InA230138]⟩
  · exact fun _ => ⟨33, 17, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨23, 33, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 47, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 2, 333, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 3, 333, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 3, 333, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 5, 333, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 5, 333, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases341 (i : ℕ) (lo : 341 ≤ i) (hi : i ≤ 350) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, 5, 333, by norm_num [InA230138]⟩
  · exact fun _ => ⟨17, 47, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 100, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 100, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 100, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 3, 333, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 100, 242, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 100, 247, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 1, 347, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 1, 347, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases351 (i : ℕ) (lo : 351 ≤ i) (hi : i ≤ 360) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, 1, 347, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 100, 247, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 5, 347, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 5, 347, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 5, 347, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 3, 352, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 1, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 2, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 2, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 2, 355, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases361 (i : ℕ) (lo : 361 ≤ i) (hi : i ≤ 370) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 5, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 5, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 5, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 25, 338, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 25, 338, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 25, 338, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 2, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 12, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 12, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 12, 355, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases371 (i : ℕ) (lo : 371 ≤ i) (hi : i ≤ 380) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 23, 347, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 23, 347, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 23, 347, by norm_num [InA230138]⟩
  · exact fun _ => ⟨17, 2, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 23, 347, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 23, 352, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 23, 352, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 23, 352, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 23, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 23, 355, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases381 (i : ℕ) (lo : 381 ≤ i) (hi : i ≤ 390) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 25, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 103, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 30, 352, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 30, 352, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 30, 352, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 30, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 30, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 30, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨33, 1, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 30, 355, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases391 (i : ℕ) (lo : 391 ≤ i) (hi : i ≤ 400) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 38, 352, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 1, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 1, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 1, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 38, 352, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 5, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 5, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 5, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨17, 30, 352, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 5, 390, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases401 (i : ℕ) (lo : 401 ≤ i) (hi : i ≤ 410) : Row i := by
  interval_cases i
  · exact fun _ => ⟨10, 1, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 38, 352, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 1, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨23, 103, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 5, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨25, 103, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 5, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨17, 1, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨52, 2, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨25, 30, 355, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases411 (i : ℕ) (lo : 411 ≤ i) (hi : i ≤ 420) : Row i := by
  interval_cases i
  · exact fun _ => ⟨30, 103, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 143, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 192, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 192, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 192, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 143, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 192, 220, by norm_num [InA230138]⟩
  · exact fun _ => ⟨23, 5, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨38, 103, 278, by norm_num [InA230138]⟩
  · exact fun _ => ⟨25, 5, 390, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases421 (i : ℕ) (lo : 421 ≤ i) (hi : i ≤ 430) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 30, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 30, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 30, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 33, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 33, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 33, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 143, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 143, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 143, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 30, 390, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases431 (i : ℕ) (lo : 431 ≤ i) (hi : i ≤ 440) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5, 143, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 30, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 33, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨23, 143, 268, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 33, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 143, 283, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 103, 333, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 103, 333, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 103, 333, by norm_num [InA230138]⟩
  · exact fun _ => ⟨17, 33, 390, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases441 (i : ℕ) (lo : 441 ≤ i) (hi : i ≤ 450) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5, 103, 333, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 103, 338, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 103, 338, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 103, 338, by norm_num [InA230138]⟩
  · exact fun _ => ⟨25, 30, 390, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 2, 443, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 3, 443, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 100, 347, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 5, 443, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 5, 443, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases451 (i : ℕ) (lo : 451 ≤ i) (hi : i ≤ 460) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, 5, 443, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 100, 347, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 100, 352, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 1, 452, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 1, 452, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 3, 452, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 3, 452, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 3, 452, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 103, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 103, 355, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases461 (i : ℕ) (lo : 461 ≤ i) (hi : i ≤ 470) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, 103, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 213, 248, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 213, 248, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 213, 248, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 3, 452, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 213, 248, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 1, 465, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 2, 465, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 2, 465, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 2, 465, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases471 (i : ℕ) (lo : 471 ≤ i) (hi : i ≤ 480) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5, 1, 465, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 2, 465, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 213, 248, by norm_num [InA230138]⟩
  · exact fun _ => ⟨33, 103, 338, by norm_num [InA230138]⟩
  · exact fun _ => ⟨17, 103, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 10, 465, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 33, 443, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 33, 443, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 33, 443, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 10, 465, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases481 (i : ℕ) (lo : 481 ≤ i) (hi : i ≤ 490) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5, 33, 443, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 38, 443, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 38, 443, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 38, 443, by norm_num [InA230138]⟩
  · exact fun _ => ⟨10, 10, 465, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 38, 443, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 10, 465, by norm_num [InA230138]⟩
  · exact fun _ => ⟨12, 33, 443, by norm_num [InA230138]⟩
  · exact fun _ => ⟨23, 1, 465, by norm_num [InA230138]⟩
  · exact fun _ => ⟨23, 2, 465, by norm_num [InA230138]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases491 (i : ℕ) (lo : 491 ≤ i) (hi : i ≤ 500) : Row i := by
  interval_cases i
  · exact fun _ => ⟨10, 38, 443, by norm_num [InA230138]⟩
  · exact fun _ => ⟨17, 10, 465, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 137, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 137, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 137, 355, by norm_num [InA230138]⟩
  · exact fun _ => ⟨1, 30, 465, by norm_num [InA230138]⟩
  · exact fun _ => ⟨2, 30, 465, by norm_num [InA230138]⟩
  · exact fun _ => ⟨3, 30, 465, by norm_num [InA230138]⟩
  · exact fun _ => ⟨23, 33, 443, by norm_num [InA230138]⟩
  · exact fun _ => ⟨5, 30, 465, by norm_num [InA230138]⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 201 ≤ i) (hi : i ≤ 500) : Row i := by
  by_cases hb201 : i ≤ 210
  · exact cases201 i (by omega) hb201
  by_cases hb211 : i ≤ 220
  · exact cases211 i (by omega) hb211
  by_cases hb221 : i ≤ 230
  · exact cases221 i (by omega) hb221
  by_cases hb231 : i ≤ 240
  · exact cases231 i (by omega) hb231
  by_cases hb241 : i ≤ 250
  · exact cases241 i (by omega) hb241
  by_cases hb251 : i ≤ 260
  · exact cases251 i (by omega) hb251
  by_cases hb261 : i ≤ 270
  · exact cases261 i (by omega) hb261
  by_cases hb271 : i ≤ 280
  · exact cases271 i (by omega) hb271
  by_cases hb281 : i ≤ 290
  · exact cases281 i (by omega) hb281
  by_cases hb291 : i ≤ 300
  · exact cases291 i (by omega) hb291
  by_cases hb301 : i ≤ 310
  · exact cases301 i (by omega) hb301
  by_cases hb311 : i ≤ 320
  · exact cases311 i (by omega) hb311
  by_cases hb321 : i ≤ 330
  · exact cases321 i (by omega) hb321
  by_cases hb331 : i ≤ 340
  · exact cases331 i (by omega) hb331
  by_cases hb341 : i ≤ 350
  · exact cases341 i (by omega) hb341
  by_cases hb351 : i ≤ 360
  · exact cases351 i (by omega) hb351
  by_cases hb361 : i ≤ 370
  · exact cases361 i (by omega) hb361
  by_cases hb371 : i ≤ 380
  · exact cases371 i (by omega) hb371
  by_cases hb381 : i ≤ 390
  · exact cases381 i (by omega) hb381
  by_cases hb391 : i ≤ 400
  · exact cases391 i (by omega) hb391
  by_cases hb401 : i ≤ 410
  · exact cases401 i (by omega) hb401
  by_cases hb411 : i ≤ 420
  · exact cases411 i (by omega) hb411
  by_cases hb421 : i ≤ 430
  · exact cases421 i (by omega) hb421
  by_cases hb431 : i ≤ 440
  · exact cases431 i (by omega) hb431
  by_cases hb441 : i ≤ 450
  · exact cases441 i (by omega) hb441
  by_cases hb451 : i ≤ 460
  · exact cases451 i (by omega) hb451
  by_cases hb461 : i ≤ 470
  · exact cases461 i (by omega) hb461
  by_cases hb471 : i ≤ 480
  · exact cases471 i (by omega) hb471
  by_cases hb481 : i ≤ 490
  · exact cases481 i (by omega) hb481
  exact cases491 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a230141_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
