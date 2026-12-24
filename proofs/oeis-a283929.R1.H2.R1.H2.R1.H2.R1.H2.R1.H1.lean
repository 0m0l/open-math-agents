import OMAReductions.R_oeis_a283929_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Write i as a twin prime plus a product of two distinct primes.
private abbrev Row (i : ℕ) : Prop :=
  ∃ t p q : ℕ, t.Prime ∧ ((t-2).Prime ∨ (t+2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t+p*q = i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases901 (i : ℕ) (lo : 901 ≤ i) (hi : i ≤ 915) : Row i := by
  interval_cases i
  · exact ⟨3, 2, 449, by norm_num⟩
  · exact ⟨3, 29, 31, by norm_num⟩
  · exact ⟨5, 2, 449, by norm_num⟩
  · exact ⟨3, 17, 53, by norm_num⟩
  · exact ⟨7, 2, 449, by norm_num⟩
  · exact ⟨5, 17, 53, by norm_num⟩
  · exact ⟨29, 2, 439, by norm_num⟩
  · exact ⟨3, 5, 181, by norm_num⟩
  · exact ⟨11, 2, 449, by norm_num⟩
  · exact ⟨5, 5, 181, by norm_num⟩
  · exact ⟨13, 2, 449, by norm_num⟩
  · exact ⟨7, 5, 181, by norm_num⟩
  · exact ⟨71, 2, 421, by norm_num⟩
  · exact ⟨13, 17, 53, by norm_num⟩
  · exact ⟨17, 2, 449, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases916 (i : ℕ) (lo : 916 ≤ i) (hi : i ≤ 930) : Row i := by
  interval_cases i
  · exact ⟨3, 11, 83, by norm_num⟩
  · exact ⟨3, 2, 457, by norm_num⟩
  · exact ⟨5, 11, 83, by norm_num⟩
  · exact ⟨5, 2, 457, by norm_num⟩
  · exact ⟨3, 7, 131, by norm_num⟩
  · exact ⟨7, 2, 457, by norm_num⟩
  · exact ⟨5, 7, 131, by norm_num⟩
  · exact ⟨61, 2, 431, by norm_num⟩
  · exact ⟨3, 3, 307, by norm_num⟩
  · exact ⟨3, 2, 461, by norm_num⟩
  · exact ⟨3, 13, 71, by norm_num⟩
  · exact ⟨5, 2, 461, by norm_num⟩
  · exact ⟨5, 13, 71, by norm_num⟩
  · exact ⟨3, 2, 463, by norm_num⟩
  · exact ⟨7, 13, 71, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases931 (i : ℕ) (lo : 931 ≤ i) (hi : i ≤ 945) : Row i := by
  interval_cases i
  · exact ⟨5, 2, 463, by norm_num⟩
  · exact ⟨11, 3, 307, by norm_num⟩
  · exact ⟨7, 2, 463, by norm_num⟩
  · exact ⟨11, 13, 71, by norm_num⟩
  · exact ⟨13, 2, 461, by norm_num⟩
  · exact ⟨3, 3, 311, by norm_num⟩
  · exact ⟨3, 2, 467, by norm_num⟩
  · exact ⟨5, 3, 311, by norm_num⟩
  · exact ⟨5, 2, 467, by norm_num⟩
  · exact ⟨7, 3, 311, by norm_num⟩
  · exact ⟨7, 2, 467, by norm_num⟩
  · exact ⟨3, 3, 313, by norm_num⟩
  · exact ⟨17, 2, 463, by norm_num⟩
  · exact ⟨5, 3, 313, by norm_num⟩
  · exact ⟨11, 2, 467, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases946 (i : ℕ) (lo : 946 ≤ i) (hi : i ≤ 960) : Row i := by
  interval_cases i
  · exact ⟨3, 23, 41, by norm_num⟩
  · exact ⟨13, 2, 467, by norm_num⟩
  · exact ⟨5, 23, 41, by norm_num⟩
  · exact ⟨71, 2, 439, by norm_num⟩
  · exact ⟨7, 23, 41, by norm_num⟩
  · exact ⟨17, 2, 467, by norm_num⟩
  · exact ⟨3, 13, 73, by norm_num⟩
  · exact ⟨19, 2, 467, by norm_num⟩
  · exact ⟨3, 3, 317, by norm_num⟩
  · exact ⟨29, 2, 463, by norm_num⟩
  · exact ⟨5, 3, 317, by norm_num⟩
  · exact ⟨31, 2, 463, by norm_num⟩
  · exact ⟨3, 5, 191, by norm_num⟩
  · exact ⟨61, 2, 449, by norm_num⟩
  · exact ⟨5, 5, 191, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases961 (i : ℕ) (lo : 961 ≤ i) (hi : i ≤ 975) : Row i := by
  interval_cases i
  · exact ⟨3, 2, 479, by norm_num⟩
  · exact ⟨3, 7, 137, by norm_num⟩
  · exact ⟨5, 2, 479, by norm_num⟩
  · exact ⟨5, 7, 137, by norm_num⟩
  · exact ⟨7, 2, 479, by norm_num⟩
  · exact ⟨7, 7, 137, by norm_num⟩
  · exact ⟨41, 2, 463, by norm_num⟩
  · exact ⟨3, 5, 193, by norm_num⟩
  · exact ⟨11, 2, 479, by norm_num⟩
  · exact ⟨5, 5, 193, by norm_num⟩
  · exact ⟨13, 2, 479, by norm_num⟩
  · exact ⟨7, 5, 193, by norm_num⟩
  · exact ⟨59, 2, 457, by norm_num⟩
  · exact ⟨19, 5, 191, by norm_num⟩
  · exact ⟨17, 2, 479, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases976 (i : ℕ) (lo : 976 ≤ i) (hi : i ≤ 990) : Row i := by
  interval_cases i
  · exact ⟨3, 7, 139, by norm_num⟩
  · exact ⟨3, 2, 487, by norm_num⟩
  · exact ⟨5, 7, 139, by norm_num⟩
  · exact ⟨5, 2, 487, by norm_num⟩
  · exact ⟨7, 7, 139, by norm_num⟩
  · exact ⟨7, 2, 487, by norm_num⟩
  · exact ⟨3, 11, 89, by norm_num⟩
  · exact ⟨61, 2, 461, by norm_num⟩
  · exact ⟨5, 11, 89, by norm_num⟩
  · exact ⟨3, 2, 491, by norm_num⟩
  · exact ⟨7, 11, 89, by norm_num⟩
  · exact ⟨5, 2, 491, by norm_num⟩
  · exact ⟨3, 5, 197, by norm_num⟩
  · exact ⟨7, 2, 491, by norm_num⟩
  · exact ⟨5, 5, 197, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases991 (i : ℕ) (lo : 991 ≤ i) (hi : i ≤ 1005) : Row i := by
  interval_cases i
  · exact ⟨17, 2, 487, by norm_num⟩
  · exact ⟨3, 23, 43, by norm_num⟩
  · exact ⟨11, 2, 491, by norm_num⟩
  · exact ⟨5, 23, 43, by norm_num⟩
  · exact ⟨13, 2, 491, by norm_num⟩
  · exact ⟨3, 3, 331, by norm_num⟩
  · exact ⟨71, 2, 463, by norm_num⟩
  · exact ⟨3, 5, 199, by norm_num⟩
  · exact ⟨17, 2, 491, by norm_num⟩
  · exact ⟨5, 5, 199, by norm_num⟩
  · exact ⟨3, 2, 499, by norm_num⟩
  · exact ⟨7, 5, 199, by norm_num⟩
  · exact ⟨5, 2, 499, by norm_num⟩
  · exact ⟨11, 3, 331, by norm_num⟩
  · exact ⟨7, 2, 499, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1006 (i : ℕ) (lo : 1006 ≤ i) (hi : i ≤ 1020) : Row i := by
  interval_cases i
  · exact ⟨3, 17, 59, by norm_num⟩
  · exact ⟨73, 2, 467, by norm_num⟩
  · exact ⟨5, 17, 59, by norm_num⟩
  · exact ⟨3, 2, 503, by norm_num⟩
  · exact ⟨3, 19, 53, by norm_num⟩
  · exact ⟨5, 2, 503, by norm_num⟩
  · exact ⟨5, 19, 53, by norm_num⟩
  · exact ⟨7, 2, 503, by norm_num⟩
  · exact ⟨3, 3, 337, by norm_num⟩
  · exact ⟨17, 2, 499, by norm_num⟩
  · exact ⟨5, 3, 337, by norm_num⟩
  · exact ⟨11, 2, 503, by norm_num⟩
  · exact ⟨7, 3, 337, by norm_num⟩
  · exact ⟨13, 2, 503, by norm_num⟩
  · exact ⟨13, 19, 53, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1021 (i : ℕ) (lo : 1021 ≤ i) (hi : i ≤ 1035) : Row i := by
  interval_cases i
  · exact ⟨3, 2, 509, by norm_num⟩
  · exact ⟨11, 3, 337, by norm_num⟩
  · exact ⟨5, 2, 509, by norm_num⟩
  · exact ⟨13, 3, 337, by norm_num⟩
  · exact ⟨7, 2, 509, by norm_num⟩
  · exact ⟨19, 19, 53, by norm_num⟩
  · exact ⟨29, 2, 499, by norm_num⟩
  · exact ⟨17, 3, 337, by norm_num⟩
  · exact ⟨11, 2, 509, by norm_num⟩
  · exact ⟨3, 13, 79, by norm_num⟩
  · exact ⟨13, 2, 509, by norm_num⟩
  · exact ⟨5, 13, 79, by norm_num⟩
  · exact ⟨59, 2, 487, by norm_num⟩
  · exact ⟨7, 13, 79, by norm_num⟩
  · exact ⟨17, 2, 509, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1036 (i : ℕ) (lo : 1036 ≤ i) (hi : i ≤ 1050) : Row i := by
  interval_cases i
  · exact ⟨29, 19, 53, by norm_num⟩
  · exact ⟨19, 2, 509, by norm_num⟩
  · exact ⟨11, 13, 79, by norm_num⟩
  · exact ⟨41, 2, 499, by norm_num⟩
  · exact ⟨3, 17, 61, by norm_num⟩
  · exact ⟨43, 2, 499, by norm_num⟩
  · exact ⟨5, 17, 61, by norm_num⟩
  · exact ⟨61, 2, 491, by norm_num⟩
  · exact ⟨3, 3, 347, by norm_num⟩
  · exact ⟨3, 2, 521, by norm_num⟩
  · exact ⟨3, 7, 149, by norm_num⟩
  · exact ⟨5, 2, 521, by norm_num⟩
  · exact ⟨5, 7, 149, by norm_num⟩
  · exact ⟨3, 2, 523, by norm_num⟩
  · exact ⟨3, 3, 349, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1051 (i : ℕ) (lo : 1051 ≤ i) (hi : i ≤ 1065) : Row i := by
  interval_cases i
  · exact ⟨5, 2, 523, by norm_num⟩
  · exact ⟨5, 3, 349, by norm_num⟩
  · exact ⟨7, 2, 523, by norm_num⟩
  · exact ⟨7, 3, 349, by norm_num⟩
  · exact ⟨13, 2, 521, by norm_num⟩
  · exact ⟨13, 7, 149, by norm_num⟩
  · exact ⟨11, 2, 523, by norm_num⟩
  · exact ⟨3, 5, 211, by norm_num⟩
  · exact ⟨13, 2, 523, by norm_num⟩
  · exact ⟨3, 7, 151, by norm_num⟩
  · exact ⟨19, 2, 521, by norm_num⟩
  · exact ⟨3, 3, 353, by norm_num⟩
  · exact ⟨17, 2, 523, by norm_num⟩
  · exact ⟨5, 3, 353, by norm_num⟩
  · exact ⟨19, 2, 523, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1066 (i : ℕ) (lo : 1066 ≤ i) (hi : i ≤ 1080) : Row i := by
  interval_cases i
  · exact ⟨7, 3, 353, by norm_num⟩
  · exact ⟨61, 2, 503, by norm_num⟩
  · exact ⟨11, 7, 151, by norm_num⟩
  · exact ⟨71, 2, 499, by norm_num⟩
  · exact ⟨3, 11, 97, by norm_num⟩
  · exact ⟨29, 2, 521, by norm_num⟩
  · exact ⟨5, 11, 97, by norm_num⟩
  · exact ⟨31, 2, 521, by norm_num⟩
  · exact ⟨7, 11, 97, by norm_num⟩
  · exact ⟨29, 2, 523, by norm_num⟩
  · exact ⟨3, 29, 37, by norm_num⟩
  · exact ⟨31, 2, 523, by norm_num⟩
  · exact ⟨5, 29, 37, by norm_num⟩
  · exact ⟨61, 2, 509, by norm_num⟩
  · exact ⟨3, 3, 359, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1081 (i : ℕ) (lo : 1081 ≤ i) (hi : i ≤ 1095) : Row i := by
  interval_cases i
  · exact ⟨107, 2, 487, by norm_num⟩
  · exact ⟨3, 13, 83, by norm_num⟩
  · exact ⟨41, 2, 521, by norm_num⟩
  · exact ⟨3, 23, 47, by norm_num⟩
  · exact ⟨3, 2, 541, by norm_num⟩
  · exact ⟨5, 23, 47, by norm_num⟩
  · exact ⟨5, 2, 541, by norm_num⟩
  · exact ⟨7, 23, 47, by norm_num⟩
  · exact ⟨7, 2, 541, by norm_num⟩
  · exact ⟨11, 13, 83, by norm_num⟩
  · exact ⟨73, 2, 509, by norm_num⟩
  · exact ⟨11, 23, 47, by norm_num⟩
  · exact ⟨11, 2, 541, by norm_num⟩
  · exact ⟨13, 23, 47, by norm_num⟩
  · exact ⟨13, 2, 541, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1096 (i : ℕ) (lo : 1096 ≤ i) (hi : i ≤ 1110) : Row i := by
  interval_cases i
  · exact ⟨17, 13, 83, by norm_num⟩
  · exact ⟨3, 2, 547, by norm_num⟩
  · exact ⟨17, 23, 47, by norm_num⟩
  · exact ⟨5, 2, 547, by norm_num⟩
  · exact ⟨19, 23, 47, by norm_num⟩
  · exact ⟨7, 2, 547, by norm_num⟩
  · exact ⟨3, 7, 157, by norm_num⟩
  · exact ⟨61, 2, 521, by norm_num⟩
  · exact ⟨3, 3, 367, by norm_num⟩
  · exact ⟨11, 2, 547, by norm_num⟩
  · exact ⟨5, 3, 367, by norm_num⟩
  · exact ⟨13, 2, 547, by norm_num⟩
  · exact ⟨7, 3, 367, by norm_num⟩
  · exact ⟨103, 2, 503, by norm_num⟩
  · exact ⟨11, 7, 157, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1111 (i : ℕ) (lo : 1111 ≤ i) (hi : i ≤ 1125) : Row i := by
  interval_cases i
  · exact ⟨17, 2, 547, by norm_num⟩
  · exact ⟨11, 3, 367, by norm_num⟩
  · exact ⟨19, 2, 547, by norm_num⟩
  · exact ⟨3, 11, 101, by norm_num⟩
  · exact ⟨73, 2, 521, by norm_num⟩
  · exact ⟨5, 11, 101, by norm_num⟩
  · exact ⟨3, 2, 557, by norm_num⟩
  · exact ⟨3, 5, 223, by norm_num⟩
  · exact ⟨5, 2, 557, by norm_num⟩
  · exact ⟨5, 5, 223, by norm_num⟩
  · exact ⟨7, 2, 557, by norm_num⟩
  · exact ⟨3, 3, 373, by norm_num⟩
  · exact ⟨29, 2, 547, by norm_num⟩
  · exact ⟨3, 19, 59, by norm_num⟩
  · exact ⟨11, 2, 557, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1126 (i : ℕ) (lo : 1126 ≤ i) (hi : i ≤ 1140) : Row i := by
  interval_cases i
  · exact ⟨5, 19, 59, by norm_num⟩
  · exact ⟨13, 2, 557, by norm_num⟩
  · exact ⟨7, 19, 59, by norm_num⟩
  · exact ⟨3, 2, 563, by norm_num⟩
  · exact ⟨11, 3, 373, by norm_num⟩
  · exact ⟨5, 2, 563, by norm_num⟩
  · exact ⟨11, 19, 59, by norm_num⟩
  · exact ⟨7, 2, 563, by norm_num⟩
  · exact ⟨13, 19, 59, by norm_num⟩
  · exact ⟨41, 2, 547, by norm_num⟩
  · exact ⟨3, 11, 103, by norm_num⟩
  · exact ⟨11, 2, 563, by norm_num⟩
  · exact ⟨3, 5, 227, by norm_num⟩
  · exact ⟨13, 2, 563, by norm_num⟩
  · exact ⟨3, 3, 379, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1141 (i : ℕ) (lo : 1141 ≤ i) (hi : i ≤ 1155) : Row i := by
  interval_cases i
  · exact ⟨3, 2, 569, by norm_num⟩
  · exact ⟨3, 17, 67, by norm_num⟩
  · exact ⟨5, 2, 569, by norm_num⟩
  · exact ⟨3, 7, 163, by norm_num⟩
  · exact ⟨3, 2, 571, by norm_num⟩
  · exact ⟨5, 7, 163, by norm_num⟩
  · exact ⟨5, 2, 571, by norm_num⟩
  · exact ⟨3, 5, 229, by norm_num⟩
  · exact ⟨7, 2, 571, by norm_num⟩
  · exact ⟨3, 31, 37, by norm_num⟩
  · exact ⟨13, 2, 569, by norm_num⟩
  · exact ⟨3, 3, 383, by norm_num⟩
  · exact ⟨11, 2, 571, by norm_num⟩
  · exact ⟨5, 3, 383, by norm_num⟩
  · exact ⟨13, 2, 571, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1156 (i : ℕ) (lo : 1156 ≤ i) (hi : i ≤ 1170) : Row i := by
  interval_cases i
  · exact ⟨7, 3, 383, by norm_num⟩
  · exact ⟨3, 2, 577, by norm_num⟩
  · exact ⟨11, 31, 37, by norm_num⟩
  · exact ⟨5, 2, 577, by norm_num⟩
  · exact ⟨3, 13, 89, by norm_num⟩
  · exact ⟨7, 2, 577, by norm_num⟩
  · exact ⟨3, 19, 61, by norm_num⟩
  · exact ⟨181, 2, 491, by norm_num⟩
  · exact ⟨5, 19, 61, by norm_num⟩
  · exact ⟨11, 2, 577, by norm_num⟩
  · exact ⟨7, 19, 61, by norm_num⟩
  · exact ⟨13, 2, 577, by norm_num⟩
  · exact ⟨3, 5, 233, by norm_num⟩
  · exact ⟨31, 2, 569, by norm_num⟩
  · exact ⟨3, 3, 389, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1171 (i : ℕ) (lo : 1171 ≤ i) (hi : i ≤ 1185) : Row i := by
  interval_cases i
  · exact ⟨17, 2, 577, by norm_num⟩
  · exact ⟨3, 7, 167, by norm_num⟩
  · exact ⟨19, 2, 577, by norm_num⟩
  · exact ⟨5, 7, 167, by norm_num⟩
  · exact ⟨61, 2, 557, by norm_num⟩
  · exact ⟨7, 7, 167, by norm_num⟩
  · exact ⟨3, 2, 587, by norm_num⟩
  · exact ⟨11, 3, 389, by norm_num⟩
  · exact ⟨5, 2, 587, by norm_num⟩
  · exact ⟨3, 11, 107, by norm_num⟩
  · exact ⟨7, 2, 587, by norm_num⟩
  · exact ⟨5, 11, 107, by norm_num⟩
  · exact ⟨29, 2, 577, by norm_num⟩
  · exact ⟨7, 11, 107, by norm_num⟩
  · exact ⟨11, 2, 587, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1186 (i : ℕ) (lo : 1186 ≤ i) (hi : i ≤ 1200) : Row i := by
  interval_cases i
  · exact ⟨17, 7, 167, by norm_num⟩
  · exact ⟨13, 2, 587, by norm_num⟩
  · exact ⟨11, 11, 107, by norm_num⟩
  · exact ⟨3, 2, 593, by norm_num⟩
  · exact ⟨13, 11, 107, by norm_num⟩
  · exact ⟨5, 2, 593, by norm_num⟩
  · exact ⟨3, 29, 41, by norm_num⟩
  · exact ⟨7, 2, 593, by norm_num⟩
  · exact ⟨3, 3, 397, by norm_num⟩
  · exact ⟨41, 2, 577, by norm_num⟩
  · exact ⟨5, 3, 397, by norm_num⟩
  · exact ⟨11, 2, 593, by norm_num⟩
  · exact ⟨3, 5, 239, by norm_num⟩
  · exact ⟨13, 2, 593, by norm_num⟩
  · exact ⟨5, 5, 239, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 901 ≤ i) (hi : i ≤ 1200) : Row i := by
  by_cases hb901 : i ≤ 915
  · exact cases901 i (by omega) hb901
  by_cases hb916 : i ≤ 930
  · exact cases916 i (by omega) hb916
  by_cases hb931 : i ≤ 945
  · exact cases931 i (by omega) hb931
  by_cases hb946 : i ≤ 960
  · exact cases946 i (by omega) hb946
  by_cases hb961 : i ≤ 975
  · exact cases961 i (by omega) hb961
  by_cases hb976 : i ≤ 990
  · exact cases976 i (by omega) hb976
  by_cases hb991 : i ≤ 1005
  · exact cases991 i (by omega) hb991
  by_cases hb1006 : i ≤ 1020
  · exact cases1006 i (by omega) hb1006
  by_cases hb1021 : i ≤ 1035
  · exact cases1021 i (by omega) hb1021
  by_cases hb1036 : i ≤ 1050
  · exact cases1036 i (by omega) hb1036
  by_cases hb1051 : i ≤ 1065
  · exact cases1051 i (by omega) hb1051
  by_cases hb1066 : i ≤ 1080
  · exact cases1066 i (by omega) hb1066
  by_cases hb1081 : i ≤ 1095
  · exact cases1081 i (by omega) hb1081
  by_cases hb1096 : i ≤ 1110
  · exact cases1096 i (by omega) hb1096
  by_cases hb1111 : i ≤ 1125
  · exact cases1111 i (by omega) hb1111
  by_cases hb1126 : i ≤ 1140
  · exact cases1126 i (by omega) hb1126
  by_cases hb1141 : i ≤ 1155
  · exact cases1141 i (by omega) hb1141
  by_cases hb1156 : i ≤ 1170
  · exact cases1156 i (by omega) hb1156
  by_cases hb1171 : i ≤ 1185
  · exact cases1171 i (by omega) hb1171
  exact cases1186 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a283929_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
