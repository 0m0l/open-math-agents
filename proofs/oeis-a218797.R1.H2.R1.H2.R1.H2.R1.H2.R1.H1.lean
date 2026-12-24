import OMAReductions.R_oeis_a218797_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Take three increasing odd primes with the required sum and prime sum of squares.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * i ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ (p^2 + q^2 + r^2).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8001 (i : ℕ) (lo : 8001 ≤ i) (hi : i ≤ 8012) : Row i := by
  interval_cases i
  · exact ⟨3, 97, 15901, by norm_num⟩
  · exact ⟨3, 233, 15767, by norm_num⟩
  · exact ⟨3, 29, 15973, by norm_num⟩
  · exact ⟨3, 31, 15973, by norm_num⟩
  · exact ⟨3, 269, 15737, by norm_num⟩
  · exact ⟨3, 37, 15971, by norm_num⟩
  · exact ⟨3, 19, 15991, by norm_num⟩
  · exact ⟨3, 89, 15923, by norm_num⟩
  · exact ⟨3, 127, 15887, by norm_num⟩
  · exact ⟨3, 97, 15919, by norm_num⟩
  · exact ⟨3, 11, 16007, by norm_num⟩
  · exact ⟨3, 101, 15919, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8013 (i : ℕ) (lo : 8013 ≤ i) (hi : i ≤ 8024) : Row i := by
  interval_cases i
  · exact ⟨3, 661, 15361, by norm_num⟩
  · exact ⟨3, 53, 15971, by norm_num⟩
  · exact ⟨3, 223, 15803, by norm_num⟩
  · exact ⟨3, 37, 15991, by norm_num⟩
  · exact ⟨3, 107, 15923, by norm_num⟩
  · exact ⟨3, 109, 15923, by norm_num⟩
  · exact ⟨3, 127, 15907, by norm_num⟩
  · exact ⟨3, 809, 15227, by norm_num⟩
  · exact ⟨3, 5, 16033, by norm_num⟩
  · exact ⟨3, 103, 15937, by norm_num⟩
  · exact ⟨3, 71, 15971, by norm_num⟩
  · exact ⟨3, 37, 16007, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8025 (i : ℕ) (lo : 8025 ≤ i) (hi : i ≤ 8036) : Row i := by
  interval_cases i
  · exact ⟨3, 73, 15973, by norm_num⟩
  · exact ⟨3, 647, 15401, by norm_num⟩
  · exact ⟨3, 137, 15913, by norm_num⟩
  · exact ⟨3, 151, 15901, by norm_num⟩
  · exact ⟨3, 251, 15803, by norm_num⟩
  · exact ⟨3, 83, 15973, by norm_num⟩
  · exact ⟨3, 457, 15601, by norm_num⟩
  · exact ⟨3, 101, 15959, by norm_num⟩
  · exact ⟨3, 379, 15683, by norm_num⟩
  · exact ⟨3, 331, 15733, by norm_num⟩
  · exact ⟨3, 59, 16007, by norm_num⟩
  · exact ⟨3, 7, 16061, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8037 (i : ℕ) (lo : 8037 ≤ i) (hi : i ≤ 8048) : Row i := by
  interval_cases i
  · exact ⟨3, 7, 16063, by norm_num⟩
  · exact ⟨3, 281, 15791, by norm_num⟩
  · exact ⟨3, 17, 16057, by norm_num⟩
  · exact ⟨3, 7, 16069, by norm_num⟩
  · exact ⟨3, 17, 16061, by norm_num⟩
  · exact ⟨3, 7, 16073, by norm_num⟩
  · exact ⟨3, 349, 15733, by norm_num⟩
  · exact ⟨3, 197, 15887, by norm_num⟩
  · exact ⟨3, 113, 15973, by norm_num⟩
  · exact ⟨3, 199, 15889, by norm_num⟩
  · exact ⟨3, 29, 16061, by norm_num⟩
  · exact ⟨3, 331, 15761, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8049 (i : ℕ) (lo : 8049 ≤ i) (hi : i ≤ 8060) : Row i := by
  interval_cases i
  · exact ⟨3, 1327, 14767, by norm_num⟩
  · exact ⟨3, 137, 15959, by norm_num⟩
  · exact ⟨3, 29, 16069, by norm_num⟩
  · exact ⟨3, 13, 16087, by norm_num⟩
  · exact ⟨3, 293, 15809, by norm_num⟩
  · exact ⟨3, 71, 16033, by norm_num⟩
  · exact ⟨3, 193, 15913, by norm_num⟩
  · exact ⟨3, 17, 16091, by norm_num⟩
  · exact ⟨3, 7, 16103, by norm_num⟩
  · exact ⟨3, 193, 15919, by norm_num⟩
  · exact ⟨3, 53, 16061, by norm_num⟩
  · exact ⟨3, 13, 16103, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8061 (i : ℕ) (lo : 8061 ≤ i) (hi : i ≤ 8072) : Row i := by
  interval_cases i
  · exact ⟨3, 7, 16111, by norm_num⟩
  · exact ⟨3, 59, 16061, by norm_num⟩
  · exact ⟨3, 19, 16103, by norm_num⟩
  · exact ⟨3, 523, 15601, by norm_num⟩
  · exact ⟨3, 53, 16073, by norm_num⟩
  · exact ⟨3, 31, 16097, by norm_num⟩
  · exact ⟨3, 193, 15937, by norm_num⟩
  · exact ⟨3, 563, 15569, by norm_num⟩
  · exact ⟨3, 37, 16097, by norm_num⟩
  · exact ⟨3, 313, 15823, by norm_num⟩
  · exact ⟨3, 389, 15749, by norm_num⟩
  · exact ⟨3, 53, 16087, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8073 (i : ℕ) (lo : 8073 ≤ i) (hi : i ≤ 8084) : Row i := by
  interval_cases i
  · exact ⟨3, 31, 16111, by norm_num⟩
  · exact ⟨3, 41, 16103, by norm_num⟩
  · exact ⟨3, 79, 16067, by norm_num⟩
  · exact ⟨3, 37, 16111, by norm_num⟩
  · exact ⟨3, 59, 16091, by norm_num⟩
  · exact ⟨3, 179, 15973, by norm_num⟩
  · exact ⟨3, 43, 16111, by norm_num⟩
  · exact ⟨3, 17, 16139, by norm_num⟩
  · exact ⟨3, 17, 16141, by norm_num⟩
  · exact ⟨3, 127, 16033, by norm_num⟩
  · exact ⟨3, 59, 16103, by norm_num⟩
  · exact ⟨3, 67, 16097, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8085 (i : ℕ) (lo : 8085 ≤ i) (hi : i ≤ 8096) : Row i := by
  interval_cases i
  · exact ⟨3, 229, 15937, by norm_num⟩
  · exact ⟨3, 29, 16139, by norm_num⟩
  · exact ⟨3, 107, 16063, by norm_num⟩
  · exact ⟨3, 61, 16111, by norm_num⟩
  · exact ⟨3, 773, 15401, by norm_num⟩
  · exact ⟨3, 37, 16139, by norm_num⟩
  · exact ⟨3, 277, 15901, by norm_num⟩
  · exact ⟨3, 179, 16001, by norm_num⟩
  · exact ⟨3, 41, 16141, by norm_num⟩
  · exact ⟨3, 193, 15991, by norm_num⟩
  · exact ⟨3, 389, 15797, by norm_num⟩
  · exact ⟨3, 101, 16087, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8097 (i : ℕ) (lo : 8097 ≤ i) (hi : i ≤ 8108) : Row i := by
  interval_cases i
  · exact ⟨3, 367, 15823, by norm_num⟩
  · exact ⟨3, 5, 16187, by norm_num⟩
  · exact ⟨3, 53, 16141, by norm_num⟩
  · exact ⟨3, 7, 16189, by norm_num⟩
  · exact ⟨3, 101, 16097, by norm_num⟩
  · exact ⟨3, 61, 16139, by norm_num⟩
  · exact ⟨3, 709, 15493, by norm_num⟩
  · exact ⟨3, 11, 16193, by norm_num⟩
  · exact ⟨3, 67, 16139, by norm_num⟩
  · exact ⟨3, 19, 16189, by norm_num⟩
  · exact ⟨3, 23, 16187, by norm_num⟩
  · exact ⟨3, 139, 16073, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8109 (i : ℕ) (lo : 8109 ≤ i) (hi : i ≤ 8120) : Row i := by
  interval_cases i
  · exact ⟨3, 31, 16183, by norm_num⟩
  · exact ⟨3, 29, 16187, by norm_num⟩
  · exact ⟨3, 31, 16187, by norm_num⟩
  · exact ⟨3, 109, 16111, by norm_num⟩
  · exact ⟨3, 251, 15971, by norm_num⟩
  · exact ⟨3, 127, 16097, by norm_num⟩
  · exact ⟨3, 37, 16189, by norm_num⟩
  · exact ⟨3, 257, 15971, by norm_num⟩
  · exact ⟨3, 7, 16223, by norm_num⟩
  · exact ⟨3, 1033, 15199, by norm_num⟩
  · exact ⟨3, 11, 16223, by norm_num⟩
  · exact ⟨3, 47, 16189, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8121 (i : ℕ) (lo : 8121 ≤ i) (hi : i ≤ 8132) : Row i := by
  interval_cases i
  · exact ⟨3, 421, 15817, by norm_num⟩
  · exact ⟨3, 23, 16217, by norm_num⟩
  · exact ⟨3, 11, 16231, by norm_num⟩
  · exact ⟨3, 577, 15667, by norm_num⟩
  · exact ⟨3, 53, 16193, by norm_num⟩
  · exact ⟨3, 61, 16187, by norm_num⟩
  · exact ⟨3, 313, 15937, by norm_num⟩
  · exact ⟨3, 29, 16223, by norm_num⟩
  · exact ⟨3, 23, 16231, by norm_num⟩
  · exact ⟨3, 67, 16189, by norm_num⟩
  · exact ⟨3, 449, 15809, by norm_num⟩
  · exact ⟨3, 31, 16229, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8133 (i : ℕ) (lo : 8133 ≤ i) (hi : i ≤ 8144) : Row i := by
  interval_cases i
  · exact ⟨3, 199, 16063, by norm_num⟩
  · exact ⟨3, 11, 16253, by norm_num⟩
  · exact ⟨3, 347, 15919, by norm_num⟩
  · exact ⟨3, 181, 16087, by norm_num⟩
  · exact ⟨3, 131, 16139, by norm_num⟩
  · exact ⟨3, 23, 16249, by norm_num⟩
  · exact ⟨3, 7, 16267, by norm_num⟩
  · exact ⟨3, 53, 16223, by norm_num⟩
  · exact ⟨3, 11, 16267, by norm_num⟩
  · exact ⟨3, 139, 16141, by norm_num⟩
  · exact ⟨3, 53, 16229, by norm_num⟩
  · exact ⟨3, 11, 16273, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8145 (i : ℕ) (lo : 8145 ≤ i) (hi : i ≤ 8156) : Row i := by
  interval_cases i
  · exact ⟨3, 367, 15919, by norm_num⟩
  · exact ⟨3, 149, 16139, by norm_num⟩
  · exact ⟨3, 193, 16097, by norm_num⟩
  · exact ⟨3, 61, 16231, by norm_num⟩
  · exact ⟨3, 107, 16187, by norm_num⟩
  · exact ⟨3, 43, 16253, by norm_num⟩
  · exact ⟨3, 67, 16231, by norm_num⟩
  · exact ⟨3, 71, 16229, by norm_num⟩
  · exact ⟨3, 53, 16249, by norm_num⟩
  · exact ⟨3, 367, 15937, by norm_num⟩
  · exact ⟨3, 89, 16217, by norm_num⟩
  · exact ⟨3, 7, 16301, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8157 (i : ℕ) (lo : 8157 ≤ i) (hi : i ≤ 8168) : Row i := by
  interval_cases i
  · exact ⟨3, 127, 16183, by norm_num⟩
  · exact ⟨3, 311, 16001, by norm_num⟩
  · exact ⟨3, 211, 16103, by norm_num⟩
  · exact ⟨3, 499, 15817, by norm_num⟩
  · exact ⟨3, 89, 16229, by norm_num⟩
  · exact ⟨3, 179, 16141, by norm_num⟩
  · exact ⟨3, 139, 16183, by norm_num⟩
  · exact ⟨3, 101, 16223, by norm_num⟩
  · exact ⟨3, 53, 16273, by norm_num⟩
  · exact ⟨3, 421, 15907, by norm_num⟩
  · exact ⟨3, 563, 15767, by norm_num⟩
  · exact ⟨3, 103, 16229, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8169 (i : ℕ) (lo : 8169 ≤ i) (hi : i ≤ 8180) : Row i := by
  interval_cases i
  · exact ⟨3, 61, 16273, by norm_num⟩
  · exact ⟨3, 83, 16253, by norm_num⟩
  · exact ⟨3, 5, 16333, by norm_num⟩
  · exact ⟨3, 229, 16111, by norm_num⟩
  · exact ⟨3, 239, 16103, by norm_num⟩
  · exact ⟨3, 521, 15823, by norm_num⟩
  · exact ⟨3, 283, 16063, by norm_num⟩
  · exact ⟨3, 131, 16217, by norm_num⟩
  · exact ⟨3, 17, 16333, by norm_num⟩
  · exact ⟨3, 211, 16141, by norm_num⟩
  · exact ⟨3, 101, 16253, by norm_num⟩
  · exact ⟨3, 7, 16349, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8181 (i : ℕ) (lo : 8181 ≤ i) (hi : i ≤ 8192) : Row i := by
  interval_cases i
  · exact ⟨3, 709, 15649, by norm_num⟩
  · exact ⟨3, 269, 16091, by norm_num⟩
  · exact ⟨3, 109, 16253, by norm_num⟩
  · exact ⟨3, 181, 16183, by norm_num⟩
  · exact ⟨3, 179, 16187, by norm_num⟩
  · exact ⟨3, 5, 16363, by norm_num⟩
  · exact ⟨3, 379, 15991, by norm_num⟩
  · exact ⟨3, 149, 16223, by norm_num⟩
  · exact ⟨3, 101, 16273, by norm_num⟩
  · exact ⟨3, 487, 15889, by norm_num⟩
  · exact ⟨3, 149, 16229, by norm_num⟩
  · exact ⟨3, 11, 16369, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8193 (i : ℕ) (lo : 8193 ≤ i) (hi : i ≤ 8204) : Row i := by
  interval_cases i
  · exact ⟨3, 151, 16231, by norm_num⟩
  · exact ⟨3, 23, 16361, by norm_num⟩
  · exact ⟨3, 157, 16229, by norm_num⟩
  · exact ⟨3, 7, 16381, by norm_num⟩
  · exact ⟨3, 167, 16223, by norm_num⟩
  · exact ⟨3, 11, 16381, by norm_num⟩
  · exact ⟨3, 61, 16333, by norm_num⟩
  · exact ⟨3, 167, 16229, by norm_num⟩
  · exact ⟨3, 37, 16361, by norm_num⟩
  · exact ⟨3, 331, 16069, by norm_num⟩
  · exact ⟨3, 101, 16301, by norm_num⟩
  · exact ⟨3, 103, 16301, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8205 (i : ℕ) (lo : 8205 ≤ i) (hi : i ≤ 8216) : Row i := by
  interval_cases i
  · exact ⟨3, 43, 16363, by norm_num⟩
  · exact ⟨3, 47, 16361, by norm_num⟩
  · exact ⟨3, 41, 16369, by norm_num⟩
  · exact ⟨3, 163, 16249, by norm_num⟩
  · exact ⟨3, 641, 15773, by norm_num⟩
  · exact ⟨3, 193, 16223, by norm_num⟩
  · exact ⟨3, 859, 15559, by norm_num⟩
  · exact ⟨3, 71, 16349, by norm_num⟩
  · exact ⟨3, 59, 16363, by norm_num⟩
  · exact ⟨3, 337, 16087, by norm_num⟩
  · exact ⟨3, 107, 16319, by norm_num⟩
  · exact ⟨3, 7, 16421, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8217 (i : ℕ) (lo : 8217 ≤ i) (hi : i ≤ 8228) : Row i := by
  interval_cases i
  · exact ⟨3, 67, 16363, by norm_num⟩
  · exact ⟨3, 293, 16139, by norm_num⟩
  · exact ⟨3, 53, 16381, by norm_num⟩
  · exact ⟨3, 19, 16417, by norm_num⟩
  · exact ⟨3, 647, 15791, by norm_num⟩
  · exact ⟨3, 7, 16433, by norm_num⟩
  · exact ⟨3, 73, 16369, by norm_num⟩
  · exact ⟨3, 11, 16433, by norm_num⟩
  · exact ⟨3, 83, 16363, by norm_num⟩
  · exact ⟨3, 31, 16417, by norm_num⟩
  · exact ⟨3, 23, 16427, by norm_num⟩
  · exact ⟨3, 19, 16433, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8229 (i : ℕ) (lo : 8229 ≤ i) (hi : i ≤ 8240) : Row i := by
  interval_cases i
  · exact ⟨3, 421, 16033, by norm_num⟩
  · exact ⟨3, 317, 16139, by norm_num⟩
  · exact ⟨3, 347, 16111, by norm_num⟩
  · exact ⟨3, 229, 16231, by norm_num⟩
  · exact ⟨3, 269, 16193, by norm_num⟩
  · exact ⟨3, 11, 16453, by norm_num⟩
  · exact ⟨3, 823, 15643, by norm_num⟩
  · exact ⟨3, 149, 16319, by norm_num⟩
  · exact ⟨3, 283, 16187, by norm_num⟩
  · exact ⟨3, 103, 16369, by norm_num⟩
  · exact ⟨3, 347, 16127, by norm_num⟩
  · exact ⟨3, 127, 16349, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8241 (i : ℕ) (lo : 8241 ≤ i) (hi : i ≤ 8252) : Row i := by
  interval_cases i
  · exact ⟨3, 229, 16249, by norm_num⟩
  · exact ⟨3, 29, 16451, by norm_num⟩
  · exact ⟨3, 31, 16451, by norm_num⟩
  · exact ⟨3, 7, 16477, by norm_num⟩
  · exact ⟨3, 59, 16427, by norm_num⟩
  · exact ⟨3, 139, 16349, by norm_num⟩
  · exact ⟨3, 307, 16183, by norm_num⟩
  · exact ⟨3, 41, 16451, by norm_num⟩
  · exact ⟨3, 7, 16487, by norm_num⟩
  · exact ⟨3, 127, 16369, by norm_num⟩
  · exact ⟨3, 137, 16361, by norm_num⟩
  · exact ⟨3, 7, 16493, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8253 (i : ℕ) (lo : 8253 ≤ i) (hi : i ≤ 8264) : Row i := by
  interval_cases i
  · exact ⟨3, 229, 16273, by norm_num⟩
  · exact ⟨3, 11, 16493, by norm_num⟩
  · exact ⟨3, 29, 16477, by norm_num⟩
  · exact ⟨3, 241, 16267, by norm_num⟩
  · exact ⟨3, 23, 16487, by norm_num⟩
  · exact ⟨3, 59, 16453, by norm_num⟩
  · exact ⟨3, 787, 15727, by norm_num⟩
  · exact ⟨3, 263, 16253, by norm_num⟩
  · exact ⟨3, 31, 16487, by norm_num⟩
  · exact ⟨3, 73, 16447, by norm_num⟩
  · exact ⟨3, 29, 16493, by norm_num⟩
  · exact ⟨3, 71, 16453, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8265 (i : ℕ) (lo : 8265 ≤ i) (hi : i ≤ 8276) : Row i := by
  interval_cases i
  · exact ⟨3, 79, 16447, by norm_num⟩
  · exact ⟨3, 47, 16481, by norm_num⟩
  · exact ⟨3, 167, 16363, by norm_num⟩
  · exact ⟨3, 631, 15901, by norm_num⟩
  · exact ⟨3, 461, 16073, by norm_num⟩
  · exact ⟨3, 59, 16477, by norm_num⟩
  · exact ⟨3, 127, 16411, by norm_num⟩
  · exact ⟨3, 53, 16487, by norm_num⟩
  · exact ⟨3, 173, 16369, by norm_num⟩
  · exact ⟨3, 487, 16057, by norm_num⟩
  · exact ⟨3, 479, 16067, by norm_num⟩
  · exact ⟨3, 19, 16529, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8277 (i : ℕ) (lo : 8277 ≤ i) (hi : i ≤ 8288) : Row i := by
  interval_cases i
  · exact ⟨3, 103, 16447, by norm_num⟩
  · exact ⟨3, 59, 16493, by norm_num⟩
  · exact ⟨3, 7, 16547, by norm_num⟩
  · exact ⟨3, 103, 16453, by norm_num⟩
  · exact ⟨3, 5, 16553, by norm_num⟩
  · exact ⟨3, 31, 16529, by norm_num⟩
  · exact ⟨3, 43, 16519, by norm_num⟩
  · exact ⟨3, 71, 16493, by norm_num⟩
  · exact ⟨3, 337, 16229, by norm_num⟩
  · exact ⟨3, 7, 16561, by norm_num⟩
  · exact ⟨3, 353, 16217, by norm_num⟩
  · exact ⟨3, 11, 16561, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8289 (i : ℕ) (lo : 8289 ≤ i) (hi : i ≤ 8300) : Row i := by
  interval_cases i
  · exact ⟨3, 7, 16567, by norm_num⟩
  · exact ⟨3, 227, 16349, by norm_num⟩
  · exact ⟨3, 5, 16573, by norm_num⟩
  · exact ⟨3, 7, 16573, by norm_num⟩
  · exact ⟨3, 149, 16433, by norm_num⟩
  · exact ⟨3, 31, 16553, by norm_num⟩
  · exact ⟨3, 523, 16063, by norm_num⟩
  · exact ⟨3, 101, 16487, by norm_num⟩
  · exact ⟨3, 61, 16529, by norm_num⟩
  · exact ⟨3, 31, 16561, by norm_num⟩
  · exact ⟨3, 521, 16073, by norm_num⟩
  · exact ⟨3, 367, 16229, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 8001 ≤ i) (hi : i ≤ 8300) : Row i := by
  by_cases hb8001 : i ≤ 8012
  · exact cases8001 i (by omega) hb8001
  by_cases hb8013 : i ≤ 8024
  · exact cases8013 i (by omega) hb8013
  by_cases hb8025 : i ≤ 8036
  · exact cases8025 i (by omega) hb8025
  by_cases hb8037 : i ≤ 8048
  · exact cases8037 i (by omega) hb8037
  by_cases hb8049 : i ≤ 8060
  · exact cases8049 i (by omega) hb8049
  by_cases hb8061 : i ≤ 8072
  · exact cases8061 i (by omega) hb8061
  by_cases hb8073 : i ≤ 8084
  · exact cases8073 i (by omega) hb8073
  by_cases hb8085 : i ≤ 8096
  · exact cases8085 i (by omega) hb8085
  by_cases hb8097 : i ≤ 8108
  · exact cases8097 i (by omega) hb8097
  by_cases hb8109 : i ≤ 8120
  · exact cases8109 i (by omega) hb8109
  by_cases hb8121 : i ≤ 8132
  · exact cases8121 i (by omega) hb8121
  by_cases hb8133 : i ≤ 8144
  · exact cases8133 i (by omega) hb8133
  by_cases hb8145 : i ≤ 8156
  · exact cases8145 i (by omega) hb8145
  by_cases hb8157 : i ≤ 8168
  · exact cases8157 i (by omega) hb8157
  by_cases hb8169 : i ≤ 8180
  · exact cases8169 i (by omega) hb8169
  by_cases hb8181 : i ≤ 8192
  · exact cases8181 i (by omega) hb8181
  by_cases hb8193 : i ≤ 8204
  · exact cases8193 i (by omega) hb8193
  by_cases hb8205 : i ≤ 8216
  · exact cases8205 i (by omega) hb8205
  by_cases hb8217 : i ≤ 8228
  · exact cases8217 i (by omega) hb8217
  by_cases hb8229 : i ≤ 8240
  · exact cases8229 i (by omega) hb8229
  by_cases hb8241 : i ≤ 8252
  · exact cases8241 i (by omega) hb8241
  by_cases hb8253 : i ≤ 8264
  · exact cases8253 i (by omega) hb8253
  by_cases hb8265 : i ≤ 8276
  · exact cases8265 i (by omega) hb8265
  by_cases hb8277 : i ≤ 8288
  · exact cases8277 i (by omega) hb8277
  exact cases8289 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a218797_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
