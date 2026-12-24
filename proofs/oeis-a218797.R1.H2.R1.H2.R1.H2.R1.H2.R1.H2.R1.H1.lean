import OMAReductions.R_oeis_a218797_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Take three increasing odd primes with the required sum and prime sum of squares.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * i ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ (p^2 + q^2 + r^2).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8301 (i : ℕ) (lo : 8301 ≤ i) (hi : i ≤ 8306) : Row i := by
  interval_cases i
  · exact ⟨3, 661, 15937, by norm_num⟩
  · exact ⟨3, 173, 16427, by norm_num⟩
  · exact ⟨3, 41, 16561, by norm_num⟩
  · exact ⟨3, 37, 16567, by norm_num⟩
  · exact ⟨3, 113, 16493, by norm_num⟩
  · exact ⟨3, 157, 16451, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8307 (i : ℕ) (lo : 8307 ≤ i) (hi : i ≤ 8312) : Row i := by
  interval_cases i
  · exact ⟨3, 37, 16573, by norm_num⟩
  · exact ⟨3, 59, 16553, by norm_num⟩
  · exact ⟨3, 7, 16607, by norm_num⟩
  · exact ⟨3, 43, 16573, by norm_num⟩
  · exact ⟨3, 11, 16607, by norm_num⟩
  · exact ⟨3, 251, 16369, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8313 (i : ℕ) (lo : 8313 ≤ i) (hi : i ≤ 8318) : Row i := by
  interval_cases i
  · exact ⟨3, 241, 16381, by norm_num⟩
  · exact ⟨3, 401, 16223, by norm_num⟩
  · exact ⟨3, 199, 16427, by norm_num⟩
  · exact ⟨3, 67, 16561, by norm_num⟩
  · exact ⟨3, 83, 16547, by norm_num⟩
  · exact ⟨3, 29, 16603, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8319 (i : ℕ) (lo : 8319 ≤ i) (hi : i ≤ 8324) : Row i := by
  interval_cases i
  · exact ⟨3, 3, 16631, by norm_num⟩
  · exact ⟨3, 107, 16529, by norm_num⟩
  · exact ⟨3, 109, 16529, by norm_num⟩
  · exact ⟨3, 7, 16633, by norm_num⟩
  · exact ⟨3, 293, 16349, by norm_num⟩
  · exact ⟨3, 37, 16607, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8325 (i : ℕ) (lo : 8325 ≤ i) (hi : i ≤ 8330) : Row i := by
  interval_cases i
  · exact ⟨3, 199, 16447, by norm_num⟩
  · exact ⟨3, 29, 16619, by norm_num⟩
  · exact ⟨3, 311, 16339, by norm_num⟩
  · exact ⟨3, 79, 16573, by norm_num⟩
  · exact ⟨3, 101, 16553, by norm_num⟩
  · exact ⟨3, 439, 16217, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8331 (i : ℕ) (lo : 8331 ≤ i) (hi : i ≤ 8336) : Row i := by
  interval_cases i
  · exact ⟨3, 181, 16477, by norm_num⟩
  · exact ⟨3, 11, 16649, by norm_num⟩
  · exact ⟨3, 5, 16657, by norm_num⟩
  · exact ⟨3, 7, 16657, by norm_num⟩
  · exact ⟨3, 59, 16607, by norm_num⟩
  · exact ⟨3, 241, 16427, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8337 (i : ℕ) (lo : 8337 ≤ i) (hi : i ≤ 8342) : Row i := by
  interval_cases i
  · exact ⟨3, 19, 16651, by norm_num⟩
  · exact ⟨3, 11, 16661, by norm_num⟩
  · exact ⟨3, 13, 16661, by norm_num⟩
  · exact ⟨3, 337, 16339, by norm_num⟩
  · exact ⟨3, 59, 16619, by norm_num⟩
  · exact ⟨3, 23, 16657, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8343 (i : ℕ) (lo : 8343 ≤ i) (hi : i ≤ 8348) : Row i := by
  interval_cases i
  · exact ⟨3, 1123, 15559, by norm_num⟩
  · exact ⟨3, 257, 16427, by norm_num⟩
  · exact ⟨3, 29, 16657, by norm_num⟩
  · exact ⟨3, 37, 16651, by norm_num⟩
  · exact ⟨3, 17, 16673, by norm_num⟩
  · exact ⟨3, 239, 16453, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8349 (i : ℕ) (lo : 8349 ≤ i) (hi : i ≤ 8354) : Row i := by
  interval_cases i
  · exact ⟨3, 241, 16453, by norm_num⟩
  · exact ⟨3, 47, 16649, by norm_num⟩
  · exact ⟨3, 151, 16547, by norm_num⟩
  · exact ⟨3, 7, 16693, by norm_num⟩
  · exact ⟨3, 3, 16699, by norm_num⟩
  · exact ⟨3, 71, 16633, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8355 (i : ℕ) (lo : 8355 ≤ i) (hi : i ≤ 8360) : Row i := by
  interval_cases i
  · exact ⟨3, 373, 16333, by norm_num⟩
  · exact ⟨3, 479, 16229, by norm_num⟩
  · exact ⟨3, 7, 16703, by norm_num⟩
  · exact ⟨3, 571, 16141, by norm_num⟩
  · exact ⟨3, 23, 16691, by norm_num⟩
  · exact ⟨3, 197, 16519, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8361 (i : ℕ) (lo : 8361 ≤ i) (hi : i ≤ 8366) : Row i := by
  interval_cases i
  · exact ⟨3, 271, 16447, by norm_num⟩
  · exact ⟨3, 71, 16649, by norm_num⟩
  · exact ⟨3, 73, 16649, by norm_num⟩
  · exact ⟨3, 1117, 15607, by norm_num⟩
  · exact ⟨3, 599, 16127, by norm_num⟩
  · exact ⟨3, 181, 16547, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8367 (i : ℕ) (lo : 8367 ≤ i) (hi : i ≤ 8372) : Row i := by
  interval_cases i
  · exact ⟨3, 73, 16657, by norm_num⟩
  · exact ⟨3, 41, 16691, by norm_num⟩
  · exact ⟨3, 281, 16453, by norm_num⟩
  · exact ⟨3, 7, 16729, by norm_num⟩
  · exact ⟨3, 257, 16481, by norm_num⟩
  · exact ⟨3, 41, 16699, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8373 (i : ℕ) (lo : 8373 ≤ i) (hi : i ≤ 8378) : Row i := by
  interval_cases i
  · exact ⟨3, 181, 16561, by norm_num⟩
  · exact ⟨3, 41, 16703, by norm_num⟩
  · exact ⟨3, 17, 16729, by norm_num⟩
  · exact ⟨3, 1429, 15319, by norm_num⟩
  · exact ⟨3, 3, 16747, by norm_num⟩
  · exact ⟨3, 521, 16231, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8379 (i : ℕ) (lo : 8379 ≤ i) (hi : i ≤ 8384) : Row i := by
  interval_cases i
  · exact ⟨3, 181, 16573, by norm_num⟩
  · exact ⟨3, 107, 16649, by norm_num⟩
  · exact ⟨3, 11, 16747, by norm_num⟩
  · exact ⟨3, 13, 16747, by norm_num⟩
  · exact ⟨3, 233, 16529, by norm_num⟩
  · exact ⟨3, 311, 16453, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8385 (i : ℕ) (lo : 8385 ≤ i) (hi : i ≤ 8390) : Row i := by
  interval_cases i
  · exact ⟨3, 73, 16693, by norm_num⟩
  · exact ⟨3, 5, 16763, by norm_num⟩
  · exact ⟨3, 7, 16763, by norm_num⟩
  · exact ⟨3, 139, 16633, by norm_num⟩
  · exact ⟨3, 11, 16763, by norm_num⟩
  · exact ⟨3, 457, 16319, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8391 (i : ℕ) (lo : 8391 ≤ i) (hi : i ≤ 8396) : Row i := by
  interval_cases i
  · exact ⟨3, 31, 16747, by norm_num⟩
  · exact ⟨3, 173, 16607, by norm_num⟩
  · exact ⟨3, 41, 16741, by norm_num⟩
  · exact ⟨3, 127, 16657, by norm_num⟩
  · exact ⟨3, 137, 16649, by norm_num⟩
  · exact ⟨3, 41, 16747, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8397 (i : ℕ) (lo : 8397 ≤ i) (hi : i ≤ 8402) : Row i := by
  interval_cases i
  · exact ⟨3, 3, 16787, by norm_num⟩
  · exact ⟨3, 359, 16433, by norm_num⟩
  · exact ⟨3, 7, 16787, by norm_num⟩
  · exact ⟨3, 103, 16693, by norm_num⟩
  · exact ⟨3, 11, 16787, by norm_num⟩
  · exact ⟨3, 59, 16741, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8403 (i : ℕ) (lo : 8403 ≤ i) (hi : i ≤ 8408) : Row i := by
  interval_cases i
  · exact ⟨3, 109, 16693, by norm_num⟩
  · exact ⟨3, 17, 16787, by norm_num⟩
  · exact ⟨3, 199, 16607, by norm_num⟩
  · exact ⟨3, 619, 16189, by norm_num⟩
  · exact ⟨3, 47, 16763, by norm_num⟩
  · exact ⟨3, 113, 16699, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8409 (i : ℕ) (lo : 8409 ≤ i) (hi : i ≤ 8414) : Row i := by
  interval_cases i
  · exact ⟨3, 3, 16811, by norm_num⟩
  · exact ⟨3, 467, 16349, by norm_num⟩
  · exact ⟨3, 59, 16759, by norm_num⟩
  · exact ⟨3, 79, 16741, by norm_num⟩
  · exact ⟨3, 11, 16811, by norm_num⟩
  · exact ⟨3, 83, 16741, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8415 (i : ℕ) (lo : 8415 ≤ i) (hi : i ≤ 8420) : Row i := by
  interval_cases i
  · exact ⟨3, 79, 16747, by norm_num⟩
  · exact ⟨3, 137, 16691, by norm_num⟩
  · exact ⟨3, 71, 16759, by norm_num⟩
  · exact ⟨3, 3, 16829, by norm_num⟩
  · exact ⟨3, 3, 16831, by norm_num⟩
  · exact ⟨3, 409, 16427, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8421 (i : ℕ) (lo : 8421 ≤ i) (hi : i ≤ 8426) : Row i := by
  interval_cases i
  · exact ⟨3, 607, 16231, by norm_num⟩
  · exact ⟨3, 137, 16703, by norm_num⟩
  · exact ⟨3, 11, 16831, by norm_num⟩
  · exact ⟨3, 211, 16633, by norm_num⟩
  · exact ⟨3, 227, 16619, by norm_num⟩
  · exact ⟨3, 17, 16831, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8427 (i : ℕ) (lo : 8427 ≤ i) (hi : i ≤ 8432) : Row i := by
  interval_cases i
  · exact ⟨3, 7, 16843, by norm_num⟩
  · exact ⟨3, 41, 16811, by norm_num⟩
  · exact ⟨3, 107, 16747, by norm_num⟩
  · exact ⟨3, 97, 16759, by norm_num⟩
  · exact ⟨3, 71, 16787, by norm_num⟩
  · exact ⟨3, 17, 16843, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8433 (i : ℕ) (lo : 8433 ≤ i) (hi : i ≤ 8438) : Row i := by
  interval_cases i
  · exact ⟨3, 751, 16111, by norm_num⟩
  · exact ⟨3, 101, 16763, by norm_num⟩
  · exact ⟨3, 137, 16729, by norm_num⟩
  · exact ⟨3, 109, 16759, by norm_num⟩
  · exact ⟨3, 59, 16811, by norm_num⟩
  · exact ⟨3, 41, 16831, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8439 (i : ℕ) (lo : 8439 ≤ i) (hi : i ≤ 8444) : Row i := by
  interval_cases i
  · exact ⟨3, 457, 16417, by norm_num⟩
  · exact ⟨3, 53, 16823, by norm_num⟩
  · exact ⟨3, 47, 16831, by norm_num⟩
  · exact ⟨3, 181, 16699, by norm_num⟩
  · exact ⟨3, 251, 16631, by norm_num⟩
  · exact ⟨3, 181, 16703, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8445 (i : ℕ) (lo : 8445 ≤ i) (hi : i ≤ 8450) : Row i := by
  interval_cases i
  · exact ⟨3, 829, 16057, by norm_num⟩
  · exact ⟨3, 17, 16871, by norm_num⟩
  · exact ⟨3, 7, 16883, by norm_num⟩
  · exact ⟨3, 61, 16831, by norm_num⟩
  · exact ⟨3, 467, 16427, by norm_num⟩
  · exact ⟨3, 73, 16823, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8451 (i : ℕ) (lo : 8451 ≤ i) (hi : i ≤ 8456) : Row i := by
  interval_cases i
  · exact ⟨3, 241, 16657, by norm_num⟩
  · exact ⟨3, 71, 16829, by norm_num⟩
  · exact ⟨3, 23, 16879, by norm_num⟩
  · exact ⟨3, 73, 16831, by norm_num⟩
  · exact ⟨3, 353, 16553, by norm_num⟩
  · exact ⟨3, 19, 16889, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8457 (i : ℕ) (lo : 8457 ≤ i) (hi : i ≤ 8462) : Row i := by
  interval_cases i
  · exact ⟨3, 31, 16879, by norm_num⟩
  · exact ⟨3, 89, 16823, by norm_num⟩
  · exact ⟨3, 43, 16871, by norm_num⟩
  · exact ⟨3, 37, 16879, by norm_num⟩
  · exact ⟨3, 269, 16649, by norm_num⟩
  · exact ⟨3, 31, 16889, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8463 (i : ℕ) (lo : 8463 ≤ i) (hi : i ≤ 8468) : Row i := by
  interval_cases i
  · exact ⟨3, 181, 16741, by norm_num⟩
  · exact ⟨3, 113, 16811, by norm_num⟩
  · exact ⟨3, 47, 16879, by norm_num⟩
  · exact ⟨3, 7, 16921, by norm_num⟩
  · exact ⟨3, 101, 16829, by norm_num⟩
  · exact ⟨3, 241, 16691, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8469 (i : ℕ) (lo : 8469 ≤ i) (hi : i ≤ 8474) : Row i := by
  interval_cases i
  · exact ⟨3, 367, 16567, by norm_num⟩
  · exact ⟨3, 809, 16127, by norm_num⟩
  · exact ⟨3, 127, 16811, by norm_num⟩
  · exact ⟨3, 13, 16927, by norm_num⟩
  · exact ⟨3, 113, 16829, by norm_num⟩
  · exact ⟨3, 23, 16921, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8475 (i : ℕ) (lo : 8475 ≤ i) (hi : i ≤ 8480) : Row i := by
  interval_cases i
  · exact ⟨3, 199, 16747, by norm_num⟩
  · exact ⟨3, 59, 16889, by norm_num⟩
  · exact ⟨3, 7, 16943, by norm_num⟩
  · exact ⟨3, 541, 16411, by norm_num⟩
  · exact ⟨3, 53, 16901, by norm_num⟩
  · exact ⟨3, 19, 16937, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8481 (i : ℕ) (lo : 8481 ≤ i) (hi : i ≤ 8486) : Row i := by
  interval_cases i
  · exact ⟨3, 199, 16759, by norm_num⟩
  · exact ⟨3, 353, 16607, by norm_num⟩
  · exact ⟨3, 73, 16889, by norm_num⟩
  · exact ⟨3, 271, 16693, by norm_num⟩
  · exact ⟨3, 293, 16673, by norm_num⟩
  · exact ⟨3, 5, 16963, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8487 (i : ℕ) (lo : 8487 ≤ i) (hi : i ≤ 8492) : Row i := by
  interval_cases i
  · exact ⟨3, 67, 16903, by norm_num⟩
  · exact ⟨3, 269, 16703, by norm_num⟩
  · exact ⟨3, 227, 16747, by norm_num⟩
  · exact ⟨3, 787, 16189, by norm_num⟩
  · exact ⟨3, 881, 16097, by norm_num⟩
  · exact ⟨3, 17, 16963, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8493 (i : ℕ) (lo : 8493 ≤ i) (hi : i ≤ 8498) : Row i := by
  interval_cases i
  · exact ⟨3, 19, 16963, by norm_num⟩
  · exact ⟨3, 113, 16871, by norm_num⟩
  · exact ⟨3, 283, 16703, by norm_num⟩
  · exact ⟨3, 571, 16417, by norm_num⟩
  · exact ⟨3, 47, 16943, by norm_num⟩
  · exact ⟨3, 61, 16931, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8499 (i : ℕ) (lo : 8499 ≤ i) (hi : i ≤ 8504) : Row i := by
  interval_cases i
  · exact ⟨3, 67, 16927, by norm_num⟩
  · exact ⟨3, 107, 16889, by norm_num⟩
  · exact ⟨3, 251, 16747, by norm_num⟩
  · exact ⟨3, 73, 16927, by norm_num⟩
  · exact ⟨3, 179, 16823, by norm_num⟩
  · exact ⟨3, 101, 16903, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8505 (i : ℕ) (lo : 8505 ≤ i) (hi : i ≤ 8510) : Row i := by
  interval_cases i
  · exact ⟨3, 19, 16987, by norm_num⟩
  · exact ⟨3, 107, 16901, by norm_num⟩
  · exact ⟨3, 127, 16883, by norm_num⟩
  · exact ⟨3, 409, 16603, by norm_num⟩
  · exact ⟨3, 311, 16703, by norm_num⟩
  · exact ⟨3, 53, 16963, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8511 (i : ℕ) (lo : 8511 ≤ i) (hi : i ≤ 8516) : Row i := by
  interval_cases i
  · exact ⟨3, 571, 16447, by norm_num⟩
  · exact ⟨3, 257, 16763, by norm_num⟩
  · exact ⟨3, 11, 17011, by norm_num⟩
  · exact ⟨3, 571, 16453, by norm_num⟩
  · exact ⟨3, 47, 16979, by norm_num⟩
  · exact ⟨3, 107, 16921, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8517 (i : ℕ) (lo : 8517 ≤ i) (hi : i ≤ 8522) : Row i := by
  interval_cases i
  · exact ⟨3, 37, 16993, by norm_num⟩
  · exact ⟨3, 53, 16979, by norm_num⟩
  · exact ⟨3, 271, 16763, by norm_num⟩
  · exact ⟨3, 7, 17029, by norm_num⟩
  · exact ⟨3, 5, 17033, by norm_num⟩
  · exact ⟨3, 7, 17033, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8523 (i : ℕ) (lo : 8523 ≤ i) (hi : i ≤ 8528) : Row i := by
  interval_cases i
  · exact ⟨3, 31, 17011, by norm_num⟩
  · exact ⟨3, 17, 17027, by norm_num⟩
  · exact ⟨3, 479, 16567, by norm_num⟩
  · exact ⟨3, 7, 17041, by norm_num⟩
  · exact ⟨3, 113, 16937, by norm_num⟩
  · exact ⟨3, 19, 17033, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8529 (i : ℕ) (lo : 8529 ≤ i) (hi : i ≤ 8534) : Row i := by
  interval_cases i
  · exact ⟨3, 151, 16903, by norm_num⟩
  · exact ⟨3, 233, 16823, by norm_num⟩
  · exact ⟨3, 17, 17041, by norm_num⟩
  · exact ⟨3, 31, 17029, by norm_num⟩
  · exact ⟨3, 173, 16889, by norm_num⟩
  · exact ⟨3, 31, 17033, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8535 (i : ℕ) (lo : 8535 ≤ i) (hi : i ≤ 8540) : Row i := by
  interval_cases i
  · exact ⟨3, 337, 16729, by norm_num⟩
  · exact ⟨3, 89, 16979, by norm_num⟩
  · exact ⟨3, 17, 17053, by norm_num⟩
  · exact ⟨3, 31, 17041, by norm_num⟩
  · exact ⟨3, 137, 16937, by norm_num⟩
  · exact ⟨3, 89, 16987, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8541 (i : ℕ) (lo : 8541 ≤ i) (hi : i ≤ 8546) : Row i := by
  interval_cases i
  · exact ⟨3, 157, 16921, by norm_num⟩
  · exact ⟨3, 149, 16931, by norm_num⟩
  · exact ⟨3, 61, 17021, by norm_num⟩
  · exact ⟨3, 73, 17011, by norm_num⟩
  · exact ⟨3, 53, 17033, by norm_num⟩
  · exact ⟨3, 11, 17077, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8547 (i : ℕ) (lo : 8547 ≤ i) (hi : i ≤ 8552) : Row i := by
  interval_cases i
  · exact ⟨3, 349, 16741, by norm_num⟩
  · exact ⟨3, 59, 17033, by norm_num⟩
  · exact ⟨3, 41, 17053, by norm_num⟩
  · exact ⟨3, 103, 16993, by norm_num⟩
  · exact ⟨3, 1367, 15731, by norm_num⟩
  · exact ⟨3, 59, 17041, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8553 (i : ℕ) (lo : 8553 ≤ i) (hi : i ≤ 8558) : Row i := by
  interval_cases i
  · exact ⟨3, 271, 16831, by norm_num⟩
  · exact ⟨3, 683, 16421, by norm_num⟩
  · exact ⟨3, 7, 17099, by norm_num⟩
  · exact ⟨3, 79, 17029, by norm_num⟩
  · exact ⟨3, 83, 17027, by norm_num⟩
  · exact ⟨3, 59, 17053, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8559 (i : ℕ) (lo : 8559 ≤ i) (hi : i ≤ 8564) : Row i := by
  interval_cases i
  · exact ⟨3, 751, 16363, by norm_num⟩
  · exact ⟨3, 137, 16979, by norm_num⟩
  · exact ⟨3, 229, 16889, by norm_num⟩
  · exact ⟨3, 193, 16927, by norm_num⟩
  · exact ⟨3, 101, 17021, by norm_num⟩
  · exact ⟨3, 71, 17053, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8565 (i : ℕ) (lo : 8565 ≤ i) (hi : i ≤ 8570) : Row i := by
  interval_cases i
  · exact ⟨3, 367, 16759, by norm_num⟩
  · exact ⟨3, 101, 17027, by norm_num⟩
  · exact ⟨3, 31, 17099, by norm_num⟩
  · exact ⟨3, 139, 16993, by norm_num⟩
  · exact ⟨3, 11, 17123, by norm_num⟩
  · exact ⟨3, 107, 17029, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8571 (i : ℕ) (lo : 8571 ≤ i) (hi : i ≤ 8576) : Row i := by
  interval_cases i
  · exact ⟨3, 151, 16987, by norm_num⟩
  · exact ⟨3, 317, 16823, by norm_num⟩
  · exact ⟨3, 109, 17033, by norm_num⟩
  · exact ⟨3, 7, 17137, by norm_num⟩
  · exact ⟨3, 53, 17093, by norm_num⟩
  · exact ⟨3, 269, 16879, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8577 (i : ℕ) (lo : 8577 ≤ i) (hi : i ≤ 8582) : Row i := by
  interval_cases i
  · exact ⟨3, 13, 17137, by norm_num⟩
  · exact ⟨3, 59, 17093, by norm_num⟩
  · exact ⟨3, 17, 17137, by norm_num⟩
  · exact ⟨3, 109, 17047, by norm_num⟩
  · exact ⟨3, 179, 16979, by norm_num⟩
  · exact ⟨3, 53, 17107, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8583 (i : ℕ) (lo : 8583 ≤ i) (hi : i ≤ 8588) : Row i := by
  interval_cases i
  · exact ⟨3, 151, 17011, by norm_num⟩
  · exact ⟨3, 227, 16937, by norm_num⟩
  · exact ⟨3, 67, 17099, by norm_num⟩
  · exact ⟨3, 157, 17011, by norm_num⟩
  · exact ⟨3, 227, 16943, by norm_num⟩
  · exact ⟨3, 269, 16903, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8589 (i : ℕ) (lo : 8589 ≤ i) (hi : i ≤ 8594) : Row i := by
  interval_cases i
  · exact ⟨3, 7, 17167, by norm_num⟩
  · exact ⟨3, 149, 17027, by norm_num⟩
  · exact ⟨3, 61, 17117, by norm_num⟩
  · exact ⟨3, 433, 16747, by norm_num⟩
  · exact ⟨3, 281, 16901, by norm_num⟩
  · exact ⟨3, 107, 17077, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8595 (i : ℕ) (lo : 8595 ≤ i) (hi : i ≤ 8600) : Row i := by
  interval_cases i
  · exact ⟨3, 19, 17167, by norm_num⟩
  · exact ⟨3, 887, 16301, by norm_num⟩
  · exact ⟨3, 7, 17183, by norm_num⟩
  · exact ⟨3, 163, 17029, by norm_num⟩
  · exact ⟨3, 263, 16931, by norm_num⟩
  · exact ⟨3, 163, 17033, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 8301 ≤ i) (hi : i ≤ 8600) : Row i := by
  by_cases hb8301 : i ≤ 8306
  · exact cases8301 i (by omega) hb8301
  by_cases hb8307 : i ≤ 8312
  · exact cases8307 i (by omega) hb8307
  by_cases hb8313 : i ≤ 8318
  · exact cases8313 i (by omega) hb8313
  by_cases hb8319 : i ≤ 8324
  · exact cases8319 i (by omega) hb8319
  by_cases hb8325 : i ≤ 8330
  · exact cases8325 i (by omega) hb8325
  by_cases hb8331 : i ≤ 8336
  · exact cases8331 i (by omega) hb8331
  by_cases hb8337 : i ≤ 8342
  · exact cases8337 i (by omega) hb8337
  by_cases hb8343 : i ≤ 8348
  · exact cases8343 i (by omega) hb8343
  by_cases hb8349 : i ≤ 8354
  · exact cases8349 i (by omega) hb8349
  by_cases hb8355 : i ≤ 8360
  · exact cases8355 i (by omega) hb8355
  by_cases hb8361 : i ≤ 8366
  · exact cases8361 i (by omega) hb8361
  by_cases hb8367 : i ≤ 8372
  · exact cases8367 i (by omega) hb8367
  by_cases hb8373 : i ≤ 8378
  · exact cases8373 i (by omega) hb8373
  by_cases hb8379 : i ≤ 8384
  · exact cases8379 i (by omega) hb8379
  by_cases hb8385 : i ≤ 8390
  · exact cases8385 i (by omega) hb8385
  by_cases hb8391 : i ≤ 8396
  · exact cases8391 i (by omega) hb8391
  by_cases hb8397 : i ≤ 8402
  · exact cases8397 i (by omega) hb8397
  by_cases hb8403 : i ≤ 8408
  · exact cases8403 i (by omega) hb8403
  by_cases hb8409 : i ≤ 8414
  · exact cases8409 i (by omega) hb8409
  by_cases hb8415 : i ≤ 8420
  · exact cases8415 i (by omega) hb8415
  by_cases hb8421 : i ≤ 8426
  · exact cases8421 i (by omega) hb8421
  by_cases hb8427 : i ≤ 8432
  · exact cases8427 i (by omega) hb8427
  by_cases hb8433 : i ≤ 8438
  · exact cases8433 i (by omega) hb8433
  by_cases hb8439 : i ≤ 8444
  · exact cases8439 i (by omega) hb8439
  by_cases hb8445 : i ≤ 8450
  · exact cases8445 i (by omega) hb8445
  by_cases hb8451 : i ≤ 8456
  · exact cases8451 i (by omega) hb8451
  by_cases hb8457 : i ≤ 8462
  · exact cases8457 i (by omega) hb8457
  by_cases hb8463 : i ≤ 8468
  · exact cases8463 i (by omega) hb8463
  by_cases hb8469 : i ≤ 8474
  · exact cases8469 i (by omega) hb8469
  by_cases hb8475 : i ≤ 8480
  · exact cases8475 i (by omega) hb8475
  by_cases hb8481 : i ≤ 8486
  · exact cases8481 i (by omega) hb8481
  by_cases hb8487 : i ≤ 8492
  · exact cases8487 i (by omega) hb8487
  by_cases hb8493 : i ≤ 8498
  · exact cases8493 i (by omega) hb8493
  by_cases hb8499 : i ≤ 8504
  · exact cases8499 i (by omega) hb8499
  by_cases hb8505 : i ≤ 8510
  · exact cases8505 i (by omega) hb8505
  by_cases hb8511 : i ≤ 8516
  · exact cases8511 i (by omega) hb8511
  by_cases hb8517 : i ≤ 8522
  · exact cases8517 i (by omega) hb8517
  by_cases hb8523 : i ≤ 8528
  · exact cases8523 i (by omega) hb8523
  by_cases hb8529 : i ≤ 8534
  · exact cases8529 i (by omega) hb8529
  by_cases hb8535 : i ≤ 8540
  · exact cases8535 i (by omega) hb8535
  by_cases hb8541 : i ≤ 8546
  · exact cases8541 i (by omega) hb8541
  by_cases hb8547 : i ≤ 8552
  · exact cases8547 i (by omega) hb8547
  by_cases hb8553 : i ≤ 8558
  · exact cases8553 i (by omega) hb8553
  by_cases hb8559 : i ≤ 8564
  · exact cases8559 i (by omega) hb8559
  by_cases hb8565 : i ≤ 8570
  · exact cases8565 i (by omega) hb8565
  by_cases hb8571 : i ≤ 8576
  · exact cases8571 i (by omega) hb8571
  by_cases hb8577 : i ≤ 8582
  · exact cases8577 i (by omega) hb8577
  by_cases hb8583 : i ≤ 8588
  · exact cases8583 i (by omega) hb8583
  by_cases hb8589 : i ≤ 8594
  · exact cases8589 i (by omega) hb8589
  exact cases8595 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a218797_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
