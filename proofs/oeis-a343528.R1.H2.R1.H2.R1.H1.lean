import OMAReductions.R_oeis_a343528_R1_H2_R1_H2_R1

-- Subtract a positive power of two and the first two terms, then test for a triangular number.
private abbrev Row (i : ℕ) : Prop :=
  ∃ x y z w : ℕ, 0 < w ∧ x^4+OMA.S_oeis_a343528.T y ^ 2+OMA.S_oeis_a343528.T z+2^w=i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5001 (i : ℕ) (lo : 5001 ≤ i) (hi : i ≤ 5015) : Row i := by
  interval_cases i
  · exact ⟨8, 0, 42, 1, by decide +kernel⟩
  · exact ⟨8, 1, 42, 1, by decide +kernel⟩
  · exact ⟨0, 6, 95, 1, by decide +kernel⟩
  · exact ⟨1, 6, 95, 1, by decide +kernel⟩
  · exact ⟨5, 4, 92, 1, by decide +kernel⟩
  · exact ⟨1, 6, 95, 2, by decide +kernel⟩
  · exact ⟨5, 2, 93, 1, by decide +kernel⟩
  · exact ⟨6, 7, 76, 1, by decide +kernel⟩
  · exact ⟨6, 5, 83, 1, by decide +kernel⟩
  · exact ⟨8, 2, 42, 1, by decide +kernel⟩
  · exact ⟨4, 0, 97, 1, by decide +kernel⟩
  · exact ⟨4, 1, 97, 1, by decide +kernel⟩
  · exact ⟨4, 0, 97, 2, by decide +kernel⟩
  · exact ⟨4, 4, 96, 1, by decide +kernel⟩
  · exact ⟨6, 5, 83, 3, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5016 (i : ℕ) (lo : 5016 ≤ i) (hi : i ≤ 5030) : Row i := by
  interval_cases i
  · exact ⟨4, 4, 96, 2, by decide +kernel⟩
  · exact ⟨7, 7, 60, 1, by decide +kernel⟩
  · exact ⟨8, 4, 40, 1, by decide +kernel⟩
  · exact ⟨2, 6, 95, 1, by decide +kernel⟩
  · exact ⟨4, 2, 97, 1, by decide +kernel⟩
  · exact ⟨2, 6, 95, 2, by decide +kernel⟩
  · exact ⟨4, 2, 97, 2, by decide +kernel⟩
  · exact ⟨7, 9, 34, 1, by decide +kernel⟩
  · exact ⟨0, 11, 36, 1, by decide +kernel⟩
  · exact ⟨1, 11, 36, 1, by decide +kernel⟩
  · exact ⟨6, 10, 37, 1, by decide +kernel⟩
  · exact ⟨1, 11, 36, 2, by decide +kernel⟩
  · exact ⟨5, 11, 9, 1, by decide +kernel⟩
  · exact ⟨7, 9, 34, 3, by decide +kernel⟩
  · exact ⟨0, 9, 77, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5031 (i : ℕ) (lo : 5031 ≤ i) (hi : i ≤ 5045) : Row i := by
  interval_cases i
  · exact ⟨1, 9, 77, 1, by decide +kernel⟩
  · exact ⟨7, 1, 72, 1, by decide +kernel⟩
  · exact ⟨3, 0, 99, 1, by decide +kernel⟩
  · exact ⟨3, 1, 99, 1, by decide +kernel⟩
  · exact ⟨8, 6, 31, 1, by decide +kernel⟩
  · exact ⟨3, 1, 99, 2, by decide +kernel⟩
  · exact ⟨8, 3, 42, 1, by decide +kernel⟩
  · exact ⟨5, 5, 91, 1, by decide +kernel⟩
  · exact ⟨0, 8, 86, 1, by decide +kernel⟩
  · exact ⟨1, 8, 86, 1, by decide +kernel⟩
  · exact ⟨0, 8, 86, 2, by decide +kernel⟩
  · exact ⟨3, 2, 99, 1, by decide +kernel⟩
  · exact ⟨0, 10, 63, 1, by decide +kernel⟩
  · exact ⟨1, 10, 63, 1, by decide +kernel⟩
  · exact ⟨8, 1, 43, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5046 (i : ℕ) (lo : 5046 ≤ i) (hi : i ≤ 5060) : Row i := by
  interval_cases i
  · exact ⟨2, 9, 77, 1, by decide +kernel⟩
  · exact ⟨4, 3, 97, 1, by decide +kernel⟩
  · exact ⟨6, 2, 86, 1, by decide +kernel⟩
  · exact ⟨4, 11, 29, 1, by decide +kernel⟩
  · exact ⟨6, 2, 86, 2, by decide +kernel⟩
  · exact ⟨4, 11, 29, 2, by decide +kernel⟩
  · exact ⟨0, 0, 100, 1, by decide +kernel⟩
  · exact ⟨0, 1, 100, 1, by decide +kernel⟩
  · exact ⟨1, 1, 100, 1, by decide +kernel⟩
  · exact ⟨2, 8, 86, 1, by decide +kernel⟩
  · exact ⟨1, 1, 100, 2, by decide +kernel⟩
  · exact ⟨2, 8, 86, 2, by decide +kernel⟩
  · exact ⟨4, 9, 74, 1, by decide +kernel⟩
  · exact ⟨2, 10, 63, 1, by decide +kernel⟩
  · exact ⟨6, 6, 81, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5061 (i : ℕ) (lo : 5061 ≤ i) (hi : i ≤ 5075) : Row i := by
  interval_cases i
  · exact ⟨0, 2, 100, 1, by decide +kernel⟩
  · exact ⟨1, 2, 100, 1, by decide +kernel⟩
  · exact ⟨0, 2, 100, 2, by decide +kernel⟩
  · exact ⟨0, 7, 92, 1, by decide +kernel⟩
  · exact ⟨1, 7, 92, 1, by decide +kernel⟩
  · exact ⟨5, 7, 85, 1, by decide +kernel⟩
  · exact ⟨5, 9, 69, 1, by decide +kernel⟩
  · exact ⟨2, 0, 100, 1, by decide +kernel⟩
  · exact ⟨2, 1, 100, 1, by decide +kernel⟩
  · exact ⟨4, 6, 93, 1, by decide +kernel⟩
  · exact ⟨2, 1, 100, 2, by decide +kernel⟩
  · exact ⟨8, 7, 19, 1, by decide +kernel⟩
  · exact ⟨5, 6, 89, 1, by decide +kernel⟩
  · exact ⟨5, 11, 13, 1, by decide +kernel⟩
  · exact ⟨6, 3, 86, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5076 (i : ℕ) (lo : 5076 ≤ i) (hi : i ≤ 5090) : Row i := by
  interval_cases i
  · exact ⟨5, 11, 13, 2, by decide +kernel⟩
  · exact ⟨2, 2, 100, 1, by decide +kernel⟩
  · exact ⟨0, 5, 98, 1, by decide +kernel⟩
  · exact ⟨1, 5, 98, 1, by decide +kernel⟩
  · exact ⟨2, 7, 92, 1, by decide +kernel⟩
  · exact ⟨1, 5, 98, 2, by decide +kernel⟩
  · exact ⟨2, 7, 92, 2, by decide +kernel⟩
  · exact ⟨5, 8, 79, 1, by decide +kernel⟩
  · exact ⟨3, 6, 95, 1, by decide +kernel⟩
  · exact ⟨6, 7, 77, 1, by decide +kernel⟩
  · exact ⟨3, 6, 95, 2, by decide +kernel⟩
  · exact ⟨6, 7, 77, 2, by decide +kernel⟩
  · exact ⟨0, 3, 100, 1, by decide +kernel⟩
  · exact ⟨1, 3, 100, 1, by decide +kernel⟩
  · exact ⟨0, 3, 100, 2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5091 (i : ℕ) (lo : 5091 ≤ i) (hi : i ≤ 5105) : Row i := by
  interval_cases i
  · exact ⟨1, 3, 100, 2, by decide +kernel⟩
  · exact ⟨5, 0, 94, 1, by decide +kernel⟩
  · exact ⟨5, 1, 94, 1, by decide +kernel⟩
  · exact ⟨2, 5, 98, 1, by decide +kernel⟩
  · exact ⟨5, 1, 94, 2, by decide +kernel⟩
  · exact ⟨2, 5, 98, 2, by decide +kernel⟩
  · exact ⟨8, 2, 44, 1, by decide +kernel⟩
  · exact ⟨5, 4, 93, 1, by decide +kernel⟩
  · exact ⟨0, 6, 96, 1, by decide +kernel⟩
  · exact ⟨1, 6, 96, 1, by decide +kernel⟩
  · exact ⟨5, 2, 94, 1, by decide +kernel⟩
  · exact ⟨1, 6, 96, 2, by decide +kernel⟩
  · exact ⟨5, 11, 15, 1, by decide +kernel⟩
  · exact ⟨2, 3, 100, 1, by decide +kernel⟩
  · exact ⟨3, 11, 36, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5106 (i : ℕ) (lo : 5106 ≤ i) (hi : i ≤ 5120) : Row i := by
  interval_cases i
  · exact ⟨2, 3, 100, 2, by decide +kernel⟩
  · exact ⟨0, 10, 64, 1, by decide +kernel⟩
  · exact ⟨0, 9, 78, 1, by decide +kernel⟩
  · exact ⟨1, 9, 78, 1, by decide +kernel⟩
  · exact ⟨4, 1, 98, 1, by decide +kernel⟩
  · exact ⟨3, 9, 77, 1, by decide +kernel⟩
  · exact ⟨4, 1, 98, 2, by decide +kernel⟩
  · exact ⟨4, 10, 60, 1, by decide +kernel⟩
  · exact ⟨0, 9, 78, 3, by decide +kernel⟩
  · exact ⟨2, 6, 96, 1, by decide +kernel⟩
  · exact ⟨4, 1, 98, 3, by decide +kernel⟩
  · exact ⟨2, 6, 96, 2, by decide +kernel⟩
  · exact ⟨4, 2, 98, 1, by decide +kernel⟩
  · exact ⟨5, 11, 16, 1, by decide +kernel⟩
  · exact ⟨3, 8, 86, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5121 (i : ℕ) (lo : 5121 ≤ i) (hi : i ≤ 5135) : Row i := by
  interval_cases i
  · exact ⟨5, 11, 16, 2, by decide +kernel⟩
  · exact ⟨7, 6, 67, 1, by decide +kernel⟩
  · exact ⟨2, 10, 64, 1, by decide +kernel⟩
  · exact ⟨2, 9, 78, 1, by decide +kernel⟩
  · exact ⟨2, 10, 64, 2, by decide +kernel⟩
  · exact ⟨0, 8, 87, 1, by decide +kernel⟩
  · exact ⟨1, 8, 87, 1, by decide +kernel⟩
  · exact ⟨5, 3, 94, 1, by decide +kernel⟩
  · exact ⟨1, 8, 87, 2, by decide +kernel⟩
  · exact ⟨5, 5, 92, 1, by decide +kernel⟩
  · exact ⟨7, 4, 72, 1, by decide +kernel⟩
  · exact ⟨5, 5, 92, 2, by decide +kernel⟩
  · exact ⟨3, 0, 100, 1, by decide +kernel⟩
  · exact ⟨3, 1, 100, 1, by decide +kernel⟩
  · exact ⟨6, 2, 87, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5136 (i : ℕ) (lo : 5136 ≤ i) (hi : i ≤ 5150) : Row i := by
  interval_cases i
  · exact ⟨5, 11, 17, 1, by decide +kernel⟩
  · exact ⟨4, 7, 90, 1, by decide +kernel⟩
  · exact ⟨0, 11, 39, 1, by decide +kernel⟩
  · exact ⟨1, 11, 39, 1, by decide +kernel⟩
  · exact ⟨7, 3, 73, 1, by decide +kernel⟩
  · exact ⟨1, 11, 39, 2, by decide +kernel⟩
  · exact ⟨2, 8, 87, 1, by decide +kernel⟩
  · exact ⟨6, 10, 40, 1, by decide +kernel⟩
  · exact ⟨8, 4, 43, 1, by decide +kernel⟩
  · exact ⟨3, 7, 92, 1, by decide +kernel⟩
  · exact ⟨8, 4, 43, 2, by decide +kernel⟩
  · exact ⟨3, 7, 92, 2, by decide +kernel⟩
  · exact ⟨2, 8, 87, 3, by decide +kernel⟩
  · exact ⟨6, 10, 40, 3, by decide +kernel⟩
  · exact ⟨6, 8, 71, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5151 (i : ℕ) (lo : 5151 ≤ i) (hi : i ≤ 5165) : Row i := by
  interval_cases i
  · exact ⟨3, 7, 92, 3, by decide +kernel⟩
  · exact ⟨0, 4, 100, 1, by decide +kernel⟩
  · exact ⟨0, 0, 101, 1, by decide +kernel⟩
  · exact ⟨0, 1, 101, 1, by decide +kernel⟩
  · exact ⟨1, 1, 101, 1, by decide +kernel⟩
  · exact ⟨0, 1, 101, 2, by decide +kernel⟩
  · exact ⟨0, 7, 93, 1, by decide +kernel⟩
  · exact ⟨1, 7, 93, 1, by decide +kernel⟩
  · exact ⟨3, 5, 98, 1, by decide +kernel⟩
  · exact ⟨1, 7, 93, 2, by decide +kernel⟩
  · exact ⟨3, 5, 98, 2, by decide +kernel⟩
  · exact ⟨0, 2, 101, 1, by decide +kernel⟩
  · exact ⟨1, 2, 101, 1, by decide +kernel⟩
  · exact ⟨4, 6, 94, 1, by decide +kernel⟩
  · exact ⟨1, 2, 101, 2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5166 (i : ℕ) (lo : 5166 ≤ i) (hi : i ≤ 5180) : Row i := by
  interval_cases i
  · exact ⟨4, 6, 94, 2, by decide +kernel⟩
  · exact ⟨0, 0, 101, 4, by decide +kernel⟩
  · exact ⟨2, 4, 100, 1, by decide +kernel⟩
  · exact ⟨2, 0, 101, 1, by decide +kernel⟩
  · exact ⟨2, 1, 101, 1, by decide +kernel⟩
  · exact ⟨2, 0, 101, 2, by decide +kernel⟩
  · exact ⟨0, 10, 65, 1, by decide +kernel⟩
  · exact ⟨1, 10, 65, 1, by decide +kernel⟩
  · exact ⟨4, 10, 61, 1, by decide +kernel⟩
  · exact ⟨4, 11, 33, 1, by decide +kernel⟩
  · exact ⟨4, 10, 61, 2, by decide +kernel⟩
  · exact ⟨0, 5, 99, 1, by decide +kernel⟩
  · exact ⟨0, 11, 40, 1, by decide +kernel⟩
  · exact ⟨1, 11, 40, 1, by decide +kernel⟩
  · exact ⟨3, 6, 96, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5181 (i : ℕ) (lo : 5181 ≤ i) (hi : i ≤ 5195) : Row i := by
  interval_cases i
  · exact ⟨1, 11, 40, 2, by decide +kernel⟩
  · exact ⟨8, 7, 24, 1, by decide +kernel⟩
  · exact ⟨0, 5, 99, 3, by decide +kernel⟩
  · exact ⟨6, 10, 41, 1, by decide +kernel⟩
  · exact ⟨1, 11, 40, 3, by decide +kernel⟩
  · exact ⟨6, 10, 41, 2, by decide +kernel⟩
  · exact ⟨0, 9, 79, 1, by decide +kernel⟩
  · exact ⟨1, 9, 79, 1, by decide +kernel⟩
  · exact ⟨0, 3, 101, 1, by decide +kernel⟩
  · exact ⟨1, 3, 101, 1, by decide +kernel⟩
  · exact ⟨0, 3, 101, 2, by decide +kernel⟩
  · exact ⟨5, 4, 94, 1, by decide +kernel⟩
  · exact ⟨2, 5, 99, 1, by decide +kernel⟩
  · exact ⟨2, 11, 40, 1, by decide +kernel⟩
  · exact ⟨2, 5, 99, 2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5196 (i : ℕ) (lo : 5196 ≤ i) (hi : i ≤ 5210) : Row i := by
  interval_cases i
  · exact ⟨0, 6, 97, 1, by decide +kernel⟩
  · exact ⟨1, 6, 97, 1, by decide +kernel⟩
  · exact ⟨0, 6, 97, 2, by decide +kernel⟩
  · exact ⟨1, 6, 97, 2, by decide +kernel⟩
  · exact ⟨2, 11, 40, 3, by decide +kernel⟩
  · exact ⟨0, 9, 79, 4, by decide +kernel⟩
  · exact ⟨0, 6, 97, 3, by decide +kernel⟩
  · exact ⟨2, 9, 79, 1, by decide +kernel⟩
  · exact ⟨7, 4, 73, 1, by decide +kernel⟩
  · exact ⟨2, 3, 101, 1, by decide +kernel⟩
  · exact ⟨7, 4, 73, 2, by decide +kernel⟩
  · exact ⟨3, 8, 87, 1, by decide +kernel⟩
  · exact ⟨4, 0, 99, 1, by decide +kernel⟩
  · exact ⟨4, 1, 99, 1, by decide +kernel⟩
  · exact ⟨4, 0, 99, 2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5211 (i : ℕ) (lo : 5211 ≤ i) (hi : i ≤ 5225) : Row i := by
  interval_cases i
  · exact ⟨4, 1, 99, 2, by decide +kernel⟩
  · exact ⟨2, 6, 97, 1, by decide +kernel⟩
  · exact ⟨3, 8, 87, 3, by decide +kernel⟩
  · exact ⟨0, 8, 88, 1, by decide +kernel⟩
  · exact ⟨1, 8, 88, 1, by decide +kernel⟩
  · exact ⟨0, 8, 88, 2, by decide +kernel⟩
  · exact ⟨4, 2, 99, 1, by decide +kernel⟩
  · exact ⟨2, 6, 97, 3, by decide +kernel⟩
  · exact ⟨0, 11, 41, 1, by decide +kernel⟩
  · exact ⟨1, 11, 41, 1, by decide +kernel⟩
  · exact ⟨0, 11, 41, 2, by decide +kernel⟩
  · exact ⟨6, 8, 72, 1, by decide +kernel⟩
  · exact ⟨5, 3, 95, 1, by decide +kernel⟩
  · exact ⟨6, 8, 72, 2, by decide +kernel⟩
  · exact ⟨6, 6, 83, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5226 (i : ℕ) (lo : 5226 ≤ i) (hi : i ≤ 5240) : Row i := by
  interval_cases i
  · exact ⟨6, 4, 87, 1, by decide +kernel⟩
  · exact ⟨8, 1, 47, 1, by decide +kernel⟩
  · exact ⟨4, 7, 91, 1, by decide +kernel⟩
  · exact ⟨8, 1, 47, 2, by decide +kernel⟩
  · exact ⟨2, 8, 88, 1, by decide +kernel⟩
  · exact ⟨6, 6, 83, 3, by decide +kernel⟩
  · exact ⟨2, 8, 88, 2, by decide +kernel⟩
  · exact ⟨3, 4, 100, 1, by decide +kernel⟩
  · exact ⟨3, 0, 101, 1, by decide +kernel⟩
  · exact ⟨2, 11, 41, 1, by decide +kernel⟩
  · exact ⟨4, 5, 97, 1, by decide +kernel⟩
  · exact ⟨2, 11, 41, 2, by decide +kernel⟩
  · exact ⟨0, 10, 66, 1, by decide +kernel⟩
  · exact ⟨1, 10, 66, 1, by decide +kernel⟩
  · exact ⟨0, 10, 66, 2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5241 (i : ℕ) (lo : 5241 ≤ i) (hi : i ≤ 5255) : Row i := by
  interval_cases i
  · exact ⟨1, 10, 66, 2, by decide +kernel⟩
  · exact ⟨6, 7, 79, 1, by decide +kernel⟩
  · exact ⟨3, 2, 101, 1, by decide +kernel⟩
  · exact ⟨4, 3, 99, 1, by decide +kernel⟩
  · exact ⟨3, 2, 101, 2, by decide +kernel⟩
  · exact ⟨4, 3, 99, 2, by decide +kernel⟩
  · exact ⟨3, 4, 100, 4, by decide +kernel⟩
  · exact ⟨5, 10, 56, 1, by decide +kernel⟩
  · exact ⟨3, 2, 101, 3, by decide +kernel⟩
  · exact ⟨6, 3, 88, 1, by decide +kernel⟩
  · exact ⟨0, 7, 94, 1, by decide +kernel⟩
  · exact ⟨1, 7, 94, 1, by decide +kernel⟩
  · exact ⟨0, 4, 101, 1, by decide +kernel⟩
  · exact ⟨1, 4, 101, 1, by decide +kernel⟩
  · exact ⟨0, 0, 102, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5256 (i : ℕ) (lo : 5256 ≤ i) (hi : i ≤ 5270) : Row i := by
  interval_cases i
  · exact ⟨0, 1, 102, 1, by decide +kernel⟩
  · exact ⟨1, 1, 102, 1, by decide +kernel⟩
  · exact ⟨3, 5, 99, 1, by decide +kernel⟩
  · exact ⟨3, 11, 40, 1, by decide +kernel⟩
  · exact ⟨8, 7, 27, 1, by decide +kernel⟩
  · exact ⟨0, 11, 42, 1, by decide +kernel⟩
  · exact ⟨1, 11, 42, 1, by decide +kernel⟩
  · exact ⟨0, 11, 42, 2, by decide +kernel⟩
  · exact ⟨0, 2, 102, 1, by decide +kernel⟩
  · exact ⟨1, 2, 102, 1, by decide +kernel⟩
  · exact ⟨0, 2, 102, 2, by decide +kernel⟩
  · exact ⟨0, 9, 80, 1, by decide +kernel⟩
  · exact ⟨1, 9, 80, 1, by decide +kernel⟩
  · exact ⟨2, 4, 101, 1, by decide +kernel⟩
  · exact ⟨3, 3, 101, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5271 (i : ℕ) (lo : 5271 ≤ i) (hi : i ≤ 5285) : Row i := by
  interval_cases i
  · exact ⟨2, 0, 102, 1, by decide +kernel⟩
  · exact ⟨2, 1, 102, 1, by decide +kernel⟩
  · exact ⟨2, 0, 102, 2, by decide +kernel⟩
  · exact ⟨8, 0, 48, 1, by decide +kernel⟩
  · exact ⟨8, 1, 48, 1, by decide +kernel⟩
  · exact ⟨6, 9, 62, 1, by decide +kernel⟩
  · exact ⟨0, 5, 100, 1, by decide +kernel⟩
  · exact ⟨1, 5, 100, 1, by decide +kernel⟩
  · exact ⟨8, 4, 46, 1, by decide +kernel⟩
  · exact ⟨2, 2, 102, 1, by decide +kernel⟩
  · exact ⟨8, 4, 46, 2, by decide +kernel⟩
  · exact ⟨2, 2, 102, 2, by decide +kernel⟩
  · exact ⟨2, 9, 80, 1, by decide +kernel⟩
  · exact ⟨5, 1, 96, 1, by decide +kernel⟩
  · exact ⟨2, 9, 80, 2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5286 (i : ℕ) (lo : 5286 ≤ i) (hi : i ≤ 5300) : Row i := by
  interval_cases i
  · exact ⟨4, 9, 77, 1, by decide +kernel⟩
  · exact ⟨5, 4, 95, 1, by decide +kernel⟩
  · exact ⟨8, 7, 28, 1, by decide +kernel⟩
  · exact ⟨7, 3, 75, 1, by decide +kernel⟩
  · exact ⟨8, 7, 28, 2, by decide +kernel⟩
  · exact ⟨0, 3, 102, 1, by decide +kernel⟩
  · exact ⟨1, 3, 102, 1, by decide +kernel⟩
  · exact ⟨2, 5, 100, 1, by decide +kernel⟩
  · exact ⟨0, 6, 98, 1, by decide +kernel⟩
  · exact ⟨1, 6, 98, 1, by decide +kernel⟩
  · exact ⟨0, 6, 98, 2, by decide +kernel⟩
  · exact ⟨1, 6, 98, 2, by decide +kernel⟩
  · exact ⟨1, 3, 102, 3, by decide +kernel⟩
  · exact ⟨4, 10, 63, 1, by decide +kernel⟩
  · exact ⟨3, 11, 41, 1, by decide +kernel⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 5001 ≤ i) (hi : i ≤ 5300) : Row i := by
  by_cases hb5001 : i ≤ 5015
  · exact cases5001 i (by omega) hb5001
  by_cases hb5016 : i ≤ 5030
  · exact cases5016 i (by omega) hb5016
  by_cases hb5031 : i ≤ 5045
  · exact cases5031 i (by omega) hb5031
  by_cases hb5046 : i ≤ 5060
  · exact cases5046 i (by omega) hb5046
  by_cases hb5061 : i ≤ 5075
  · exact cases5061 i (by omega) hb5061
  by_cases hb5076 : i ≤ 5090
  · exact cases5076 i (by omega) hb5076
  by_cases hb5091 : i ≤ 5105
  · exact cases5091 i (by omega) hb5091
  by_cases hb5106 : i ≤ 5120
  · exact cases5106 i (by omega) hb5106
  by_cases hb5121 : i ≤ 5135
  · exact cases5121 i (by omega) hb5121
  by_cases hb5136 : i ≤ 5150
  · exact cases5136 i (by omega) hb5136
  by_cases hb5151 : i ≤ 5165
  · exact cases5151 i (by omega) hb5151
  by_cases hb5166 : i ≤ 5180
  · exact cases5166 i (by omega) hb5166
  by_cases hb5181 : i ≤ 5195
  · exact cases5181 i (by omega) hb5181
  by_cases hb5196 : i ≤ 5210
  · exact cases5196 i (by omega) hb5196
  by_cases hb5211 : i ≤ 5225
  · exact cases5211 i (by omega) hb5211
  by_cases hb5226 : i ≤ 5240
  · exact cases5226 i (by omega) hb5226
  by_cases hb5241 : i ≤ 5255
  · exact cases5241 i (by omega) hb5241
  by_cases hb5256 : i ≤ 5270
  · exact cases5256 i (by omega) hb5256
  by_cases hb5271 : i ≤ 5285
  · exact cases5271 i (by omega) hb5271
  exact cases5286 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a343528_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
