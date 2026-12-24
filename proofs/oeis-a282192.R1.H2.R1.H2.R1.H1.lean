import OMAReductions.R_oeis_a282192_R1_H2_R1_H2_R1

-- Keep both distinct prime factors as witnesses for the second summand.
private abbrev Row (i : ℕ) : Prop :=
  ∃ t p q : ℕ, t.Prime ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ t+p*q = i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases451 (i : ℕ) (lo : 451 ≤ i) (hi : i ≤ 465) : Row i := by
  interval_cases i
  · exact ⟨389, 2, 31, by norm_num⟩
  · exact ⟨431, 3, 7, by norm_num⟩
  · exact ⟨443, 2, 5, by norm_num⟩
  · exact ⟨439, 3, 5, by norm_num⟩
  · exact ⟨449, 2, 3, by norm_num⟩
  · exact ⟨2, 2, 227, by norm_num⟩
  · exact ⟨443, 2, 7, by norm_num⟩
  · exact ⟨443, 3, 5, by norm_num⟩
  · exact ⟨449, 2, 5, by norm_num⟩
  · exact ⟨2, 2, 229, by norm_num⟩
  · exact ⟨439, 2, 11, by norm_num⟩
  · exact ⟨397, 5, 13, by norm_num⟩
  · exact ⟨457, 2, 3, by norm_num⟩
  · exact ⟨449, 3, 5, by norm_num⟩
  · exact ⟨443, 2, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases466 (i : ℕ) (lo : 466 ≤ i) (hi : i ≤ 480) : Row i := by
  interval_cases i
  · exact ⟨433, 3, 11, by norm_num⟩
  · exact ⟨461, 2, 3, by norm_num⟩
  · exact ⟨2, 2, 233, by norm_num⟩
  · exact ⟨463, 2, 3, by norm_num⟩
  · exact ⟨449, 3, 7, by norm_num⟩
  · exact ⟨461, 2, 5, by norm_num⟩
  · exact ⟨457, 3, 5, by norm_num⟩
  · exact ⟨467, 2, 3, by norm_num⟩
  · exact ⟨3, 3, 157, by norm_num⟩
  · exact ⟨461, 2, 7, by norm_num⟩
  · exact ⟨461, 3, 5, by norm_num⟩
  · exact ⟨467, 2, 5, by norm_num⟩
  · exact ⟨463, 3, 5, by norm_num⟩
  · exact ⟨457, 2, 11, by norm_num⟩
  · exact ⟨2, 2, 239, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases481 (i : ℕ) (lo : 481 ≤ i) (hi : i ≤ 495) : Row i := by
  interval_cases i
  · exact ⟨467, 2, 7, by norm_num⟩
  · exact ⟨467, 3, 5, by norm_num⟩
  · exact ⟨461, 2, 11, by norm_num⟩
  · exact ⟨2, 2, 241, by norm_num⟩
  · exact ⟨479, 2, 3, by norm_num⟩
  · exact ⟨431, 5, 11, by norm_num⟩
  · exact ⟨461, 2, 13, by norm_num⟩
  · exact ⟨467, 3, 7, by norm_num⟩
  · exact ⟨479, 2, 5, by norm_num⟩
  · exact ⟨457, 3, 11, by norm_num⟩
  · exact ⟨457, 2, 17, by norm_num⟩
  · exact ⟨3, 3, 163, by norm_num⟩
  · exact ⟨487, 2, 3, by norm_num⟩
  · exact ⟨479, 3, 5, by norm_num⟩
  · exact ⟨461, 2, 17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases496 (i : ℕ) (lo : 496 ≤ i) (hi : i ≤ 510) : Row i := by
  interval_cases i
  · exact ⟨463, 3, 11, by norm_num⟩
  · exact ⟨491, 2, 3, by norm_num⟩
  · exact ⟨463, 5, 7, by norm_num⟩
  · exact ⟨461, 2, 19, by norm_num⟩
  · exact ⟨479, 3, 7, by norm_num⟩
  · exact ⟨491, 2, 5, by norm_num⟩
  · exact ⟨487, 3, 5, by norm_num⟩
  · exact ⟨457, 2, 23, by norm_num⟩
  · exact ⟨2, 2, 251, by norm_num⟩
  · exact ⟨499, 2, 3, by norm_num⟩
  · exact ⟨491, 3, 5, by norm_num⟩
  · exact ⟨461, 2, 23, by norm_num⟩
  · exact ⟨487, 3, 7, by norm_num⟩
  · exact ⟨503, 2, 3, by norm_num⟩
  · exact ⟨5, 5, 101, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases511 (i : ℕ) (lo : 511 ≤ i) (hi : i ≤ 525) : Row i := by
  interval_cases i
  · exact ⟨449, 2, 31, by norm_num⟩
  · exact ⟨491, 3, 7, by norm_num⟩
  · exact ⟨503, 2, 5, by norm_num⟩
  · exact ⟨499, 3, 5, by norm_num⟩
  · exact ⟨509, 2, 3, by norm_num⟩
  · exact ⟨2, 2, 257, by norm_num⟩
  · exact ⟨503, 2, 7, by norm_num⟩
  · exact ⟨503, 3, 5, by norm_num⟩
  · exact ⟨509, 2, 5, by norm_num⟩
  · exact ⟨499, 3, 7, by norm_num⟩
  · exact ⟨499, 2, 11, by norm_num⟩
  · exact ⟨3, 3, 173, by norm_num⟩
  · exact ⟨509, 2, 7, by norm_num⟩
  · exact ⟨509, 3, 5, by norm_num⟩
  · exact ⟨503, 2, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases526 (i : ℕ) (lo : 526 ≤ i) (hi : i ≤ 540) : Row i := by
  interval_cases i
  · exact ⟨487, 3, 13, by norm_num⟩
  · exact ⟨521, 2, 3, by norm_num⟩
  · exact ⟨2, 2, 263, by norm_num⟩
  · exact ⟨523, 2, 3, by norm_num⟩
  · exact ⟨509, 3, 7, by norm_num⟩
  · exact ⟨521, 2, 5, by norm_num⟩
  · exact ⟨499, 3, 11, by norm_num⟩
  · exact ⟨523, 2, 5, by norm_num⟩
  · exact ⟨499, 5, 7, by norm_num⟩
  · exact ⟨521, 2, 7, by norm_num⟩
  · exact ⟨521, 3, 5, by norm_num⟩
  · exact ⟨523, 2, 7, by norm_num⟩
  · exact ⟨523, 3, 5, by norm_num⟩
  · exact ⟨457, 2, 41, by norm_num⟩
  · exact ⟨2, 2, 269, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases541 (i : ℕ) (lo : 541 ≤ i) (hi : i ≤ 555) : Row i := by
  interval_cases i
  · exact ⟨503, 2, 19, by norm_num⟩
  · exact ⟨521, 3, 7, by norm_num⟩
  · exact ⟨521, 2, 11, by norm_num⟩
  · exact ⟨2, 2, 271, by norm_num⟩
  · exact ⟨523, 2, 11, by norm_num⟩
  · exact ⟨3, 3, 181, by norm_num⟩
  · exact ⟨541, 2, 3, by norm_num⟩
  · exact ⟨509, 3, 13, by norm_num⟩
  · exact ⟨523, 2, 13, by norm_num⟩
  · exact ⟨499, 3, 17, by norm_num⟩
  · exact ⟨541, 2, 5, by norm_num⟩
  · exact ⟨487, 5, 13, by norm_num⟩
  · exact ⟨547, 2, 3, by norm_num⟩
  · exact ⟨521, 3, 11, by norm_num⟩
  · exact ⟨541, 2, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases556 (i : ℕ) (lo : 556 ≤ i) (hi : i ≤ 570) : Row i := by
  interval_cases i
  · exact ⟨2, 2, 277, by norm_num⟩
  · exact ⟨547, 2, 5, by norm_num⟩
  · exact ⟨523, 5, 7, by norm_num⟩
  · exact ⟨521, 2, 19, by norm_num⟩
  · exact ⟨521, 3, 13, by norm_num⟩
  · exact ⟨547, 2, 7, by norm_num⟩
  · exact ⟨547, 3, 5, by norm_num⟩
  · exact ⟨557, 2, 3, by norm_num⟩
  · exact ⟨2, 2, 281, by norm_num⟩
  · exact ⟨503, 2, 31, by norm_num⟩
  · exact ⟨509, 3, 19, by norm_num⟩
  · exact ⟨557, 2, 5, by norm_num⟩
  · exact ⟨2, 2, 283, by norm_num⟩
  · exact ⟨563, 2, 3, by norm_num⟩
  · exact ⟨5, 5, 113, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases571 (i : ℕ) (lo : 571 ≤ i) (hi : i ≤ 585) : Row i := by
  interval_cases i
  · exact ⟨557, 2, 7, by norm_num⟩
  · exact ⟨557, 3, 5, by norm_num⟩
  · exact ⟨563, 2, 5, by norm_num⟩
  · exact ⟨541, 3, 11, by norm_num⟩
  · exact ⟨569, 2, 3, by norm_num⟩
  · exact ⟨3, 3, 191, by norm_num⟩
  · exact ⟨571, 2, 3, by norm_num⟩
  · exact ⟨563, 3, 5, by norm_num⟩
  · exact ⟨569, 2, 5, by norm_num⟩
  · exact ⟨547, 3, 11, by norm_num⟩
  · exact ⟨571, 2, 5, by norm_num⟩
  · exact ⟨3, 3, 193, by norm_num⟩
  · exact ⟨577, 2, 3, by norm_num⟩
  · exact ⟨569, 3, 5, by norm_num⟩
  · exact ⟨571, 2, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases586 (i : ℕ) (lo : 586 ≤ i) (hi : i ≤ 600) : Row i := by
  interval_cases i
  · exact ⟨571, 3, 5, by norm_num⟩
  · exact ⟨577, 2, 5, by norm_num⟩
  · exact ⟨2, 2, 293, by norm_num⟩
  · exact ⟨563, 2, 13, by norm_num⟩
  · exact ⟨569, 3, 7, by norm_num⟩
  · exact ⟨577, 2, 7, by norm_num⟩
  · exact ⟨577, 3, 5, by norm_num⟩
  · exact ⟨587, 2, 3, by norm_num⟩
  · exact ⟨3, 3, 197, by norm_num⟩
  · exact ⟨569, 2, 13, by norm_num⟩
  · exact ⟨563, 3, 11, by norm_num⟩
  · exact ⟨587, 2, 5, by norm_num⟩
  · exact ⟨577, 3, 7, by norm_num⟩
  · exact ⟨593, 2, 3, by norm_num⟩
  · exact ⟨3, 3, 199, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases601 (i : ℕ) (lo : 601 ≤ i) (hi : i ≤ 615) : Row i := by
  interval_cases i
  · exact ⟨587, 2, 7, by norm_num⟩
  · exact ⟨587, 3, 5, by norm_num⟩
  · exact ⟨593, 2, 5, by norm_num⟩
  · exact ⟨571, 3, 11, by norm_num⟩
  · exact ⟨599, 2, 3, by norm_num⟩
  · exact ⟨571, 5, 7, by norm_num⟩
  · exact ⟨601, 2, 3, by norm_num⟩
  · exact ⟨593, 3, 5, by norm_num⟩
  · exact ⟨599, 2, 5, by norm_num⟩
  · exact ⟨577, 3, 11, by norm_num⟩
  · exact ⟨601, 2, 5, by norm_num⟩
  · exact ⟨577, 5, 7, by norm_num⟩
  · exact ⟨607, 2, 3, by norm_num⟩
  · exact ⟨599, 3, 5, by norm_num⟩
  · exact ⟨601, 2, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases616 (i : ℕ) (lo : 616 ≤ i) (hi : i ≤ 630) : Row i := by
  interval_cases i
  · exact ⟨2, 2, 307, by norm_num⟩
  · exact ⟨607, 2, 5, by norm_num⟩
  · exact ⟨563, 5, 11, by norm_num⟩
  · exact ⟨613, 2, 3, by norm_num⟩
  · exact ⟨599, 3, 7, by norm_num⟩
  · exact ⟨607, 2, 7, by norm_num⟩
  · exact ⟨607, 3, 5, by norm_num⟩
  · exact ⟨617, 2, 3, by norm_num⟩
  · exact ⟨2, 2, 311, by norm_num⟩
  · exact ⟨619, 2, 3, by norm_num⟩
  · exact ⟨593, 3, 11, by norm_num⟩
  · exact ⟨617, 2, 5, by norm_num⟩
  · exact ⟨2, 2, 313, by norm_num⟩
  · exact ⟨619, 2, 5, by norm_num⟩
  · exact ⟨7, 7, 89, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases631 (i : ℕ) (lo : 631 ≤ i) (hi : i ≤ 645) : Row i := by
  interval_cases i
  · exact ⟨617, 2, 7, by norm_num⟩
  · exact ⟨617, 3, 5, by norm_num⟩
  · exact ⟨619, 2, 7, by norm_num⟩
  · exact ⟨619, 3, 5, by norm_num⟩
  · exact ⟨613, 2, 11, by norm_num⟩
  · exact ⟨2, 2, 317, by norm_num⟩
  · exact ⟨631, 2, 3, by norm_num⟩
  · exact ⟨617, 3, 7, by norm_num⟩
  · exact ⟨617, 2, 11, by norm_num⟩
  · exact ⟨619, 3, 7, by norm_num⟩
  · exact ⟨631, 2, 5, by norm_num⟩
  · exact ⟨607, 5, 7, by norm_num⟩
  · exact ⟨617, 2, 13, by norm_num⟩
  · exact ⟨593, 3, 17, by norm_num⟩
  · exact ⟨631, 2, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases646 (i : ℕ) (lo : 646 ≤ i) (hi : i ≤ 660) : Row i := by
  interval_cases i
  · exact ⟨631, 3, 5, by norm_num⟩
  · exact ⟨641, 2, 3, by norm_num⟩
  · exact ⟨613, 5, 7, by norm_num⟩
  · exact ⟨643, 2, 3, by norm_num⟩
  · exact ⟨617, 3, 11, by norm_num⟩
  · exact ⟨641, 2, 5, by norm_num⟩
  · exact ⟨631, 3, 7, by norm_num⟩
  · exact ⟨647, 2, 3, by norm_num⟩
  · exact ⟨619, 5, 7, by norm_num⟩
  · exact ⟨641, 2, 7, by norm_num⟩
  · exact ⟨641, 3, 5, by norm_num⟩
  · exact ⟨647, 2, 5, by norm_num⟩
  · exact ⟨643, 3, 5, by norm_num⟩
  · exact ⟨653, 2, 3, by norm_num⟩
  · exact ⟨5, 5, 131, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases661 (i : ℕ) (lo : 661 ≤ i) (hi : i ≤ 675) : Row i := by
  interval_cases i
  · exact ⟨647, 2, 7, by norm_num⟩
  · exact ⟨647, 3, 5, by norm_num⟩
  · exact ⟨653, 2, 5, by norm_num⟩
  · exact ⟨2, 2, 331, by norm_num⟩
  · exact ⟨659, 2, 3, by norm_num⟩
  · exact ⟨631, 5, 7, by norm_num⟩
  · exact ⟨661, 2, 3, by norm_num⟩
  · exact ⟨653, 3, 5, by norm_num⟩
  · exact ⟨659, 2, 5, by norm_num⟩
  · exact ⟨631, 3, 13, by norm_num⟩
  · exact ⟨661, 2, 5, by norm_num⟩
  · exact ⟨3, 3, 223, by norm_num⟩
  · exact ⟨659, 2, 7, by norm_num⟩
  · exact ⟨659, 3, 5, by norm_num⟩
  · exact ⟨661, 2, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases676 (i : ℕ) (lo : 676 ≤ i) (hi : i ≤ 690) : Row i := by
  interval_cases i
  · exact ⟨2, 2, 337, by norm_num⟩
  · exact ⟨643, 2, 17, by norm_num⟩
  · exact ⟨643, 5, 7, by norm_num⟩
  · exact ⟨673, 2, 3, by norm_num⟩
  · exact ⟨659, 3, 7, by norm_num⟩
  · exact ⟨659, 2, 11, by norm_num⟩
  · exact ⟨661, 3, 7, by norm_num⟩
  · exact ⟨677, 2, 3, by norm_num⟩
  · exact ⟨3, 3, 227, by norm_num⟩
  · exact ⟨659, 2, 13, by norm_num⟩
  · exact ⟨653, 3, 11, by norm_num⟩
  · exact ⟨677, 2, 5, by norm_num⟩
  · exact ⟨673, 3, 5, by norm_num⟩
  · exact ⟨683, 2, 3, by norm_num⟩
  · exact ⟨3, 3, 229, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases691 (i : ℕ) (lo : 691 ≤ i) (hi : i ≤ 705) : Row i := by
  interval_cases i
  · exact ⟨677, 2, 7, by norm_num⟩
  · exact ⟨677, 3, 5, by norm_num⟩
  · exact ⟨683, 2, 5, by norm_num⟩
  · exact ⟨673, 3, 7, by norm_num⟩
  · exact ⟨673, 2, 11, by norm_num⟩
  · exact ⟨2, 2, 347, by norm_num⟩
  · exact ⟨691, 2, 3, by norm_num⟩
  · exact ⟨683, 3, 5, by norm_num⟩
  · exact ⟨677, 2, 11, by norm_num⟩
  · exact ⟨2, 2, 349, by norm_num⟩
  · exact ⟨691, 2, 5, by norm_num⟩
  · exact ⟨3, 3, 233, by norm_num⟩
  · exact ⟨677, 2, 13, by norm_num⟩
  · exact ⟨683, 3, 7, by norm_num⟩
  · exact ⟨691, 2, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases706 (i : ℕ) (lo : 706 ≤ i) (hi : i ≤ 720) : Row i := by
  interval_cases i
  · exact ⟨691, 3, 5, by norm_num⟩
  · exact ⟨701, 2, 3, by norm_num⟩
  · exact ⟨2, 2, 353, by norm_num⟩
  · exact ⟨683, 2, 13, by norm_num⟩
  · exact ⟨677, 3, 11, by norm_num⟩
  · exact ⟨701, 2, 5, by norm_num⟩
  · exact ⟨691, 3, 7, by norm_num⟩
  · exact ⟨691, 2, 11, by norm_num⟩
  · exact ⟨659, 5, 11, by norm_num⟩
  · exact ⟨709, 2, 3, by norm_num⟩
  · exact ⟨701, 3, 5, by norm_num⟩
  · exact ⟨691, 2, 13, by norm_num⟩
  · exact ⟨661, 3, 19, by norm_num⟩
  · exact ⟨709, 2, 5, by norm_num⟩
  · exact ⟨2, 2, 359, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases721 (i : ℕ) (lo : 721 ≤ i) (hi : i ≤ 735) : Row i := by
  interval_cases i
  · exact ⟨683, 2, 19, by norm_num⟩
  · exact ⟨701, 3, 7, by norm_num⟩
  · exact ⟨709, 2, 7, by norm_num⟩
  · exact ⟨709, 3, 5, by norm_num⟩
  · exact ⟨719, 2, 3, by norm_num⟩
  · exact ⟨3, 3, 241, by norm_num⟩
  · exact ⟨701, 2, 13, by norm_num⟩
  · exact ⟨677, 3, 17, by norm_num⟩
  · exact ⟨719, 2, 5, by norm_num⟩
  · exact ⟨709, 3, 7, by norm_num⟩
  · exact ⟨709, 2, 11, by norm_num⟩
  · exact ⟨677, 5, 11, by norm_num⟩
  · exact ⟨727, 2, 3, by norm_num⟩
  · exact ⟨719, 3, 5, by norm_num⟩
  · exact ⟨709, 2, 13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases736 (i : ℕ) (lo : 736 ≤ i) (hi : i ≤ 750) : Row i := by
  interval_cases i
  · exact ⟨2, 2, 367, by norm_num⟩
  · exact ⟨727, 2, 5, by norm_num⟩
  · exact ⟨683, 5, 11, by norm_num⟩
  · exact ⟨733, 2, 3, by norm_num⟩
  · exact ⟨719, 3, 7, by norm_num⟩
  · exact ⟨727, 2, 7, by norm_num⟩
  · exact ⟨727, 3, 5, by norm_num⟩
  · exact ⟨733, 2, 5, by norm_num⟩
  · exact ⟨709, 5, 7, by norm_num⟩
  · exact ⟨739, 2, 3, by norm_num⟩
  · exact ⟨677, 3, 23, by norm_num⟩
  · exact ⟨733, 2, 7, by norm_num⟩
  · exact ⟨2, 2, 373, by norm_num⟩
  · exact ⟨743, 2, 3, by norm_num⟩
  · exact ⟨5, 5, 149, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 451 ≤ i) (hi : i ≤ 750) : Row i := by
  by_cases hb451 : i ≤ 465
  · exact cases451 i (by omega) hb451
  by_cases hb466 : i ≤ 480
  · exact cases466 i (by omega) hb466
  by_cases hb481 : i ≤ 495
  · exact cases481 i (by omega) hb481
  by_cases hb496 : i ≤ 510
  · exact cases496 i (by omega) hb496
  by_cases hb511 : i ≤ 525
  · exact cases511 i (by omega) hb511
  by_cases hb526 : i ≤ 540
  · exact cases526 i (by omega) hb526
  by_cases hb541 : i ≤ 555
  · exact cases541 i (by omega) hb541
  by_cases hb556 : i ≤ 570
  · exact cases556 i (by omega) hb556
  by_cases hb571 : i ≤ 585
  · exact cases571 i (by omega) hb571
  by_cases hb586 : i ≤ 600
  · exact cases586 i (by omega) hb586
  by_cases hb601 : i ≤ 615
  · exact cases601 i (by omega) hb601
  by_cases hb616 : i ≤ 630
  · exact cases616 i (by omega) hb616
  by_cases hb631 : i ≤ 645
  · exact cases631 i (by omega) hb631
  by_cases hb646 : i ≤ 660
  · exact cases646 i (by omega) hb646
  by_cases hb661 : i ≤ 675
  · exact cases661 i (by omega) hb661
  by_cases hb676 : i ≤ 690
  · exact cases676 i (by omega) hb676
  by_cases hb691 : i ≤ 705
  · exact cases691 i (by omega) hb691
  by_cases hb706 : i ≤ 720
  · exact cases706 i (by omega) hb706
  by_cases hb721 : i ≤ 735
  · exact cases721 i (by omega) hb721
  exact cases736 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a282192_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  obtain ⟨t,p,q,ht,hp,hq,hne,h⟩ := allCases n (by omega) hhi
  refine ⟨t,p*q,ht,?_,h.symm⟩
  unfold OMA.S_oeis_a282192.IsSquarefreeSemiprime
  constructor
  · exact (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hne)).mpr
      ⟨(Nat.prime_iff.mp hp).squarefree, (Nat.prime_iff.mp hq).squarefree⟩
  · rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq,
        Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
    rfl
