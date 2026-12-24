import OMAReductions.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Subtract 2 or 3 according to parity, then split the even remainder.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6451 (i : ℕ) (lo : 6451 ≤ i) (hi : i ≤ 6465) : Row i := by
  interval_cases i
  · exact ⟨3, 59, 6389, by norm_num⟩
  · exact ⟨2, 23, 6427, by norm_num⟩
  · exact ⟨3, 23, 6427, by norm_num⟩
  · exact ⟨2, 3, 6449, by norm_num⟩
  · exact ⟨3, 3, 6449, by norm_num⟩
  · exact ⟨2, 3, 6451, by norm_num⟩
  · exact ⟨3, 3, 6451, by norm_num⟩
  · exact ⟨2, 5, 6451, by norm_num⟩
  · exact ⟨3, 5, 6451, by norm_num⟩
  · exact ⟨2, 7, 6451, by norm_num⟩
  · exact ⟨3, 7, 6451, by norm_num⟩
  · exact ⟨2, 11, 6449, by norm_num⟩
  · exact ⟨3, 11, 6449, by norm_num⟩
  · exact ⟨2, 11, 6451, by norm_num⟩
  · exact ⟨3, 11, 6451, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6466 (i : ℕ) (lo : 6466 ≤ i) (hi : i ≤ 6480) : Row i := by
  interval_cases i
  · exact ⟨2, 13, 6451, by norm_num⟩
  · exact ⟨3, 13, 6451, by norm_num⟩
  · exact ⟨2, 17, 6449, by norm_num⟩
  · exact ⟨3, 17, 6449, by norm_num⟩
  · exact ⟨2, 17, 6451, by norm_num⟩
  · exact ⟨3, 17, 6451, by norm_num⟩
  · exact ⟨2, 19, 6451, by norm_num⟩
  · exact ⟨3, 19, 6451, by norm_num⟩
  · exact ⟨2, 3, 6469, by norm_num⟩
  · exact ⟨3, 3, 6469, by norm_num⟩
  · exact ⟨2, 5, 6469, by norm_num⟩
  · exact ⟨3, 5, 6469, by norm_num⟩
  · exact ⟨2, 3, 6473, by norm_num⟩
  · exact ⟨3, 3, 6473, by norm_num⟩
  · exact ⟨2, 5, 6473, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6481 (i : ℕ) (lo : 6481 ≤ i) (hi : i ≤ 6495) : Row i := by
  interval_cases i
  · exact ⟨3, 5, 6473, by norm_num⟩
  · exact ⟨2, 7, 6473, by norm_num⟩
  · exact ⟨3, 7, 6473, by norm_num⟩
  · exact ⟨2, 13, 6469, by norm_num⟩
  · exact ⟨3, 13, 6469, by norm_num⟩
  · exact ⟨2, 3, 6481, by norm_num⟩
  · exact ⟨3, 3, 6481, by norm_num⟩
  · exact ⟨2, 5, 6481, by norm_num⟩
  · exact ⟨3, 5, 6481, by norm_num⟩
  · exact ⟨2, 7, 6481, by norm_num⟩
  · exact ⟨3, 7, 6481, by norm_num⟩
  · exact ⟨2, 17, 6473, by norm_num⟩
  · exact ⟨3, 17, 6473, by norm_num⟩
  · exact ⟨2, 11, 6481, by norm_num⟩
  · exact ⟨3, 11, 6481, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6496 (i : ℕ) (lo : 6496 ≤ i) (hi : i ≤ 6510) : Row i := by
  interval_cases i
  · exact ⟨2, 3, 6491, by norm_num⟩
  · exact ⟨3, 3, 6491, by norm_num⟩
  · exact ⟨2, 5, 6491, by norm_num⟩
  · exact ⟨3, 5, 6491, by norm_num⟩
  · exact ⟨2, 7, 6491, by norm_num⟩
  · exact ⟨3, 7, 6491, by norm_num⟩
  · exact ⟨2, 19, 6481, by norm_num⟩
  · exact ⟨3, 19, 6481, by norm_num⟩
  · exact ⟨2, 11, 6491, by norm_num⟩
  · exact ⟨3, 11, 6491, by norm_num⟩
  · exact ⟨2, 13, 6491, by norm_num⟩
  · exact ⟨3, 13, 6491, by norm_num⟩
  · exact ⟨2, 37, 6469, by norm_num⟩
  · exact ⟨3, 37, 6469, by norm_num⟩
  · exact ⟨2, 17, 6491, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6511 (i : ℕ) (lo : 6511 ≤ i) (hi : i ≤ 6525) : Row i := by
  interval_cases i
  · exact ⟨3, 17, 6491, by norm_num⟩
  · exact ⟨2, 19, 6491, by norm_num⟩
  · exact ⟨3, 19, 6491, by norm_num⟩
  · exact ⟨2, 31, 6481, by norm_num⟩
  · exact ⟨3, 31, 6481, by norm_num⟩
  · exact ⟨2, 23, 6491, by norm_num⟩
  · exact ⟨3, 23, 6491, by norm_num⟩
  · exact ⟨2, 43, 6473, by norm_num⟩
  · exact ⟨3, 43, 6473, by norm_num⟩
  · exact ⟨2, 37, 6481, by norm_num⟩
  · exact ⟨3, 37, 6481, by norm_num⟩
  · exact ⟨2, 29, 6491, by norm_num⟩
  · exact ⟨3, 29, 6491, by norm_num⟩
  · exact ⟨2, 31, 6491, by norm_num⟩
  · exact ⟨3, 31, 6491, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6526 (i : ℕ) (lo : 6526 ≤ i) (hi : i ≤ 6540) : Row i := by
  interval_cases i
  · exact ⟨2, 3, 6521, by norm_num⟩
  · exact ⟨3, 3, 6521, by norm_num⟩
  · exact ⟨2, 5, 6521, by norm_num⟩
  · exact ⟨3, 5, 6521, by norm_num⟩
  · exact ⟨2, 7, 6521, by norm_num⟩
  · exact ⟨3, 7, 6521, by norm_num⟩
  · exact ⟨2, 61, 6469, by norm_num⟩
  · exact ⟨3, 61, 6469, by norm_num⟩
  · exact ⟨2, 3, 6529, by norm_num⟩
  · exact ⟨3, 3, 6529, by norm_num⟩
  · exact ⟨2, 5, 6529, by norm_num⟩
  · exact ⟨3, 5, 6529, by norm_num⟩
  · exact ⟨2, 7, 6529, by norm_num⟩
  · exact ⟨3, 7, 6529, by norm_num⟩
  · exact ⟨2, 17, 6521, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6541 (i : ℕ) (lo : 6541 ≤ i) (hi : i ≤ 6555) : Row i := by
  interval_cases i
  · exact ⟨3, 17, 6521, by norm_num⟩
  · exact ⟨2, 11, 6529, by norm_num⟩
  · exact ⟨3, 11, 6529, by norm_num⟩
  · exact ⟨2, 13, 6529, by norm_num⟩
  · exact ⟨3, 13, 6529, by norm_num⟩
  · exact ⟨2, 23, 6521, by norm_num⟩
  · exact ⟨3, 23, 6521, by norm_num⟩
  · exact ⟨2, 17, 6529, by norm_num⟩
  · exact ⟨3, 17, 6529, by norm_num⟩
  · exact ⟨2, 19, 6529, by norm_num⟩
  · exact ⟨3, 19, 6529, by norm_num⟩
  · exact ⟨2, 3, 6547, by norm_num⟩
  · exact ⟨3, 3, 6547, by norm_num⟩
  · exact ⟨2, 5, 6547, by norm_num⟩
  · exact ⟨3, 5, 6547, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6556 (i : ℕ) (lo : 6556 ≤ i) (hi : i ≤ 6570) : Row i := by
  interval_cases i
  · exact ⟨2, 3, 6551, by norm_num⟩
  · exact ⟨3, 3, 6551, by norm_num⟩
  · exact ⟨2, 3, 6553, by norm_num⟩
  · exact ⟨3, 3, 6553, by norm_num⟩
  · exact ⟨2, 5, 6553, by norm_num⟩
  · exact ⟨3, 5, 6553, by norm_num⟩
  · exact ⟨2, 7, 6553, by norm_num⟩
  · exact ⟨3, 7, 6553, by norm_num⟩
  · exact ⟨2, 11, 6551, by norm_num⟩
  · exact ⟨3, 11, 6551, by norm_num⟩
  · exact ⟨2, 11, 6553, by norm_num⟩
  · exact ⟨3, 11, 6553, by norm_num⟩
  · exact ⟨2, 3, 6563, by norm_num⟩
  · exact ⟨3, 3, 6563, by norm_num⟩
  · exact ⟨2, 5, 6563, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6571 (i : ℕ) (lo : 6571 ≤ i) (hi : i ≤ 6585) : Row i := by
  interval_cases i
  · exact ⟨3, 5, 6563, by norm_num⟩
  · exact ⟨2, 7, 6563, by norm_num⟩
  · exact ⟨3, 7, 6563, by norm_num⟩
  · exact ⟨2, 3, 6569, by norm_num⟩
  · exact ⟨3, 3, 6569, by norm_num⟩
  · exact ⟨2, 3, 6571, by norm_num⟩
  · exact ⟨3, 3, 6571, by norm_num⟩
  · exact ⟨2, 5, 6571, by norm_num⟩
  · exact ⟨3, 5, 6571, by norm_num⟩
  · exact ⟨2, 7, 6571, by norm_num⟩
  · exact ⟨3, 7, 6571, by norm_num⟩
  · exact ⟨2, 3, 6577, by norm_num⟩
  · exact ⟨3, 3, 6577, by norm_num⟩
  · exact ⟨2, 5, 6577, by norm_num⟩
  · exact ⟨3, 5, 6577, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6586 (i : ℕ) (lo : 6586 ≤ i) (hi : i ≤ 6600) : Row i := by
  interval_cases i
  · exact ⟨2, 3, 6581, by norm_num⟩
  · exact ⟨3, 3, 6581, by norm_num⟩
  · exact ⟨2, 5, 6581, by norm_num⟩
  · exact ⟨3, 5, 6581, by norm_num⟩
  · exact ⟨2, 7, 6581, by norm_num⟩
  · exact ⟨3, 7, 6581, by norm_num⟩
  · exact ⟨2, 13, 6577, by norm_num⟩
  · exact ⟨3, 13, 6577, by norm_num⟩
  · exact ⟨2, 11, 6581, by norm_num⟩
  · exact ⟨3, 11, 6581, by norm_num⟩
  · exact ⟨2, 13, 6581, by norm_num⟩
  · exact ⟨3, 13, 6581, by norm_num⟩
  · exact ⟨2, 19, 6577, by norm_num⟩
  · exact ⟨3, 19, 6577, by norm_num⟩
  · exact ⟨2, 17, 6581, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6601 (i : ℕ) (lo : 6601 ≤ i) (hi : i ≤ 6615) : Row i := by
  interval_cases i
  · exact ⟨3, 17, 6581, by norm_num⟩
  · exact ⟨2, 19, 6581, by norm_num⟩
  · exact ⟨3, 19, 6581, by norm_num⟩
  · exact ⟨2, 3, 6599, by norm_num⟩
  · exact ⟨3, 3, 6599, by norm_num⟩
  · exact ⟨2, 5, 6599, by norm_num⟩
  · exact ⟨3, 5, 6599, by norm_num⟩
  · exact ⟨2, 7, 6599, by norm_num⟩
  · exact ⟨3, 7, 6599, by norm_num⟩
  · exact ⟨2, 31, 6577, by norm_num⟩
  · exact ⟨3, 31, 6577, by norm_num⟩
  · exact ⟨2, 3, 6607, by norm_num⟩
  · exact ⟨3, 3, 6607, by norm_num⟩
  · exact ⟨2, 5, 6607, by norm_num⟩
  · exact ⟨3, 5, 6607, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6616 (i : ℕ) (lo : 6616 ≤ i) (hi : i ≤ 6630) : Row i := by
  interval_cases i
  · exact ⟨2, 7, 6607, by norm_num⟩
  · exact ⟨3, 7, 6607, by norm_num⟩
  · exact ⟨2, 17, 6599, by norm_num⟩
  · exact ⟨3, 17, 6599, by norm_num⟩
  · exact ⟨2, 11, 6607, by norm_num⟩
  · exact ⟨3, 11, 6607, by norm_num⟩
  · exact ⟨2, 13, 6607, by norm_num⟩
  · exact ⟨3, 13, 6607, by norm_num⟩
  · exact ⟨2, 3, 6619, by norm_num⟩
  · exact ⟨3, 3, 6619, by norm_num⟩
  · exact ⟨2, 5, 6619, by norm_num⟩
  · exact ⟨3, 5, 6619, by norm_num⟩
  · exact ⟨2, 7, 6619, by norm_num⟩
  · exact ⟨3, 7, 6619, by norm_num⟩
  · exact ⟨2, 29, 6599, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6631 (i : ℕ) (lo : 6631 ≤ i) (hi : i ≤ 6645) : Row i := by
  interval_cases i
  · exact ⟨3, 29, 6599, by norm_num⟩
  · exact ⟨2, 11, 6619, by norm_num⟩
  · exact ⟨3, 11, 6619, by norm_num⟩
  · exact ⟨2, 13, 6619, by norm_num⟩
  · exact ⟨3, 13, 6619, by norm_num⟩
  · exact ⟨2, 53, 6581, by norm_num⟩
  · exact ⟨3, 53, 6581, by norm_num⟩
  · exact ⟨2, 17, 6619, by norm_num⟩
  · exact ⟨3, 17, 6619, by norm_num⟩
  · exact ⟨2, 19, 6619, by norm_num⟩
  · exact ⟨3, 19, 6619, by norm_num⟩
  · exact ⟨2, 3, 6637, by norm_num⟩
  · exact ⟨3, 3, 6637, by norm_num⟩
  · exact ⟨2, 5, 6637, by norm_num⟩
  · exact ⟨3, 5, 6637, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6646 (i : ℕ) (lo : 6646 ≤ i) (hi : i ≤ 6660) : Row i := by
  interval_cases i
  · exact ⟨2, 7, 6637, by norm_num⟩
  · exact ⟨3, 7, 6637, by norm_num⟩
  · exact ⟨2, 47, 6599, by norm_num⟩
  · exact ⟨3, 47, 6599, by norm_num⟩
  · exact ⟨2, 11, 6637, by norm_num⟩
  · exact ⟨3, 11, 6637, by norm_num⟩
  · exact ⟨2, 13, 6637, by norm_num⟩
  · exact ⟨3, 13, 6637, by norm_num⟩
  · exact ⟨2, 53, 6599, by norm_num⟩
  · exact ⟨3, 53, 6599, by norm_num⟩
  · exact ⟨2, 17, 6637, by norm_num⟩
  · exact ⟨3, 17, 6637, by norm_num⟩
  · exact ⟨2, 3, 6653, by norm_num⟩
  · exact ⟨3, 3, 6653, by norm_num⟩
  · exact ⟨2, 5, 6653, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6661 (i : ℕ) (lo : 6661 ≤ i) (hi : i ≤ 6675) : Row i := by
  interval_cases i
  · exact ⟨3, 5, 6653, by norm_num⟩
  · exact ⟨2, 7, 6653, by norm_num⟩
  · exact ⟨3, 7, 6653, by norm_num⟩
  · exact ⟨2, 3, 6659, by norm_num⟩
  · exact ⟨3, 3, 6659, by norm_num⟩
  · exact ⟨2, 3, 6661, by norm_num⟩
  · exact ⟨3, 3, 6661, by norm_num⟩
  · exact ⟨2, 5, 6661, by norm_num⟩
  · exact ⟨3, 5, 6661, by norm_num⟩
  · exact ⟨2, 7, 6661, by norm_num⟩
  · exact ⟨3, 7, 6661, by norm_num⟩
  · exact ⟨2, 11, 6659, by norm_num⟩
  · exact ⟨3, 11, 6659, by norm_num⟩
  · exact ⟨2, 11, 6661, by norm_num⟩
  · exact ⟨3, 11, 6661, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6676 (i : ℕ) (lo : 6676 ≤ i) (hi : i ≤ 6690) : Row i := by
  interval_cases i
  · exact ⟨2, 13, 6661, by norm_num⟩
  · exact ⟨3, 13, 6661, by norm_num⟩
  · exact ⟨2, 3, 6673, by norm_num⟩
  · exact ⟨3, 3, 6673, by norm_num⟩
  · exact ⟨2, 5, 6673, by norm_num⟩
  · exact ⟨3, 5, 6673, by norm_num⟩
  · exact ⟨2, 7, 6673, by norm_num⟩
  · exact ⟨3, 7, 6673, by norm_num⟩
  · exact ⟨2, 3, 6679, by norm_num⟩
  · exact ⟨3, 3, 6679, by norm_num⟩
  · exact ⟨2, 5, 6679, by norm_num⟩
  · exact ⟨3, 5, 6679, by norm_num⟩
  · exact ⟨2, 7, 6679, by norm_num⟩
  · exact ⟨3, 7, 6679, by norm_num⟩
  · exact ⟨2, 29, 6659, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6691 (i : ℕ) (lo : 6691 ≤ i) (hi : i ≤ 6705) : Row i := by
  interval_cases i
  · exact ⟨3, 29, 6659, by norm_num⟩
  · exact ⟨2, 11, 6679, by norm_num⟩
  · exact ⟨3, 11, 6679, by norm_num⟩
  · exact ⟨2, 3, 6689, by norm_num⟩
  · exact ⟨3, 3, 6689, by norm_num⟩
  · exact ⟨2, 3, 6691, by norm_num⟩
  · exact ⟨3, 3, 6691, by norm_num⟩
  · exact ⟨2, 5, 6691, by norm_num⟩
  · exact ⟨3, 5, 6691, by norm_num⟩
  · exact ⟨2, 7, 6691, by norm_num⟩
  · exact ⟨3, 7, 6691, by norm_num⟩
  · exact ⟨2, 11, 6689, by norm_num⟩
  · exact ⟨3, 11, 6689, by norm_num⟩
  · exact ⟨2, 11, 6691, by norm_num⟩
  · exact ⟨3, 11, 6691, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6706 (i : ℕ) (lo : 6706 ≤ i) (hi : i ≤ 6720) : Row i := by
  interval_cases i
  · exact ⟨2, 3, 6701, by norm_num⟩
  · exact ⟨3, 3, 6701, by norm_num⟩
  · exact ⟨2, 3, 6703, by norm_num⟩
  · exact ⟨3, 3, 6703, by norm_num⟩
  · exact ⟨2, 5, 6703, by norm_num⟩
  · exact ⟨3, 5, 6703, by norm_num⟩
  · exact ⟨2, 7, 6703, by norm_num⟩
  · exact ⟨3, 7, 6703, by norm_num⟩
  · exact ⟨2, 3, 6709, by norm_num⟩
  · exact ⟨3, 3, 6709, by norm_num⟩
  · exact ⟨2, 5, 6709, by norm_num⟩
  · exact ⟨3, 5, 6709, by norm_num⟩
  · exact ⟨2, 7, 6709, by norm_num⟩
  · exact ⟨3, 7, 6709, by norm_num⟩
  · exact ⟨2, 17, 6701, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6721 (i : ℕ) (lo : 6721 ≤ i) (hi : i ≤ 6735) : Row i := by
  interval_cases i
  · exact ⟨3, 17, 6701, by norm_num⟩
  · exact ⟨2, 11, 6709, by norm_num⟩
  · exact ⟨3, 11, 6709, by norm_num⟩
  · exact ⟨2, 3, 6719, by norm_num⟩
  · exact ⟨3, 3, 6719, by norm_num⟩
  · exact ⟨2, 5, 6719, by norm_num⟩
  · exact ⟨3, 5, 6719, by norm_num⟩
  · exact ⟨2, 7, 6719, by norm_num⟩
  · exact ⟨3, 7, 6719, by norm_num⟩
  · exact ⟨2, 19, 6709, by norm_num⟩
  · exact ⟨3, 19, 6709, by norm_num⟩
  · exact ⟨2, 11, 6719, by norm_num⟩
  · exact ⟨3, 11, 6719, by norm_num⟩
  · exact ⟨2, 13, 6719, by norm_num⟩
  · exact ⟨3, 13, 6719, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6736 (i : ℕ) (lo : 6736 ≤ i) (hi : i ≤ 6750) : Row i := by
  interval_cases i
  · exact ⟨2, 31, 6703, by norm_num⟩
  · exact ⟨3, 31, 6703, by norm_num⟩
  · exact ⟨2, 3, 6733, by norm_num⟩
  · exact ⟨3, 3, 6733, by norm_num⟩
  · exact ⟨2, 5, 6733, by norm_num⟩
  · exact ⟨3, 5, 6733, by norm_num⟩
  · exact ⟨2, 3, 6737, by norm_num⟩
  · exact ⟨3, 3, 6737, by norm_num⟩
  · exact ⟨2, 5, 6737, by norm_num⟩
  · exact ⟨3, 5, 6737, by norm_num⟩
  · exact ⟨2, 7, 6737, by norm_num⟩
  · exact ⟨3, 7, 6737, by norm_num⟩
  · exact ⟨2, 13, 6733, by norm_num⟩
  · exact ⟨3, 13, 6733, by norm_num⟩
  · exact ⟨2, 11, 6737, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 6451 ≤ i) (hi : i ≤ 6750) : Row i := by
  by_cases hb6451 : i ≤ 6465
  · exact cases6451 i (by omega) hb6451
  by_cases hb6466 : i ≤ 6480
  · exact cases6466 i (by omega) hb6466
  by_cases hb6481 : i ≤ 6495
  · exact cases6481 i (by omega) hb6481
  by_cases hb6496 : i ≤ 6510
  · exact cases6496 i (by omega) hb6496
  by_cases hb6511 : i ≤ 6525
  · exact cases6511 i (by omega) hb6511
  by_cases hb6526 : i ≤ 6540
  · exact cases6526 i (by omega) hb6526
  by_cases hb6541 : i ≤ 6555
  · exact cases6541 i (by omega) hb6541
  by_cases hb6556 : i ≤ 6570
  · exact cases6556 i (by omega) hb6556
  by_cases hb6571 : i ≤ 6585
  · exact cases6571 i (by omega) hb6571
  by_cases hb6586 : i ≤ 6600
  · exact cases6586 i (by omega) hb6586
  by_cases hb6601 : i ≤ 6615
  · exact cases6601 i (by omega) hb6601
  by_cases hb6616 : i ≤ 6630
  · exact cases6616 i (by omega) hb6616
  by_cases hb6631 : i ≤ 6645
  · exact cases6631 i (by omega) hb6631
  by_cases hb6646 : i ≤ 6660
  · exact cases6646 i (by omega) hb6646
  by_cases hb6661 : i ≤ 6675
  · exact cases6661 i (by omega) hb6661
  by_cases hb6676 : i ≤ 6690
  · exact cases6676 i (by omega) hb6676
  by_cases hb6691 : i ≤ 6705
  · exact cases6691 i (by omega) hb6691
  by_cases hb6706 : i ≤ 6720
  · exact cases6706 i (by omega) hb6706
  by_cases hb6721 : i ≤ 6735
  · exact cases6721 i (by omega) hb6721
  exact cases6736 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
