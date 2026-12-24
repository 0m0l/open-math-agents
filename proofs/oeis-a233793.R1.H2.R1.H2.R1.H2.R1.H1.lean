import OMAReductions.R_oeis_a233793_R1_H2_R1_H2_R1_H2_R1

-- Explicit prime and square witnesses with cached divisor sums.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum1 : ArithmeticFunction.sigma 1 1 = 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum4 : ArithmeticFunction.sigma 1 4 = 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum9 : ArithmeticFunction.sigma 1 9 = 13 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum16 : ArithmeticFunction.sigma 1 16 = 31 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum36 : ArithmeticFunction.sigma 1 36 = 91 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum49 : ArithmeticFunction.sigma 1 49 = 57 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum64 : ArithmeticFunction.sigma 1 64 = 127 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum81 : ArithmeticFunction.sigma 1 81 = 121 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum100 : ArithmeticFunction.sigma 1 100 = 217 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum121 : ArithmeticFunction.sigma 1 121 = 133 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum144 : ArithmeticFunction.sigma 1 144 = 403 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum169 : ArithmeticFunction.sigma 1 169 = 183 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum196 : ArithmeticFunction.sigma 1 196 = 399 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum361 : ArithmeticFunction.sigma 1 361 = 381 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum441 : ArithmeticFunction.sigma 1 441 = 741 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum576 : ArithmeticFunction.sigma 1 576 = 1651 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum676 : ArithmeticFunction.sigma 1 676 = 1281 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum784 : ArithmeticFunction.sigma 1 784 = 1767 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum961 : ArithmeticFunction.sigma 1 961 = 993 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum1369 : ArithmeticFunction.sigma 1 1369 = 1407 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum2401 : ArithmeticFunction.sigma 1 2401 = 2801 := by decide +kernel

private abbrev Row (i : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3451 (i : ℕ) (lo : 3451 ≤ i) (hi : i ≤ 3462) : Row i := by
  interval_cases i
  · exact ⟨6871, 16, by norm_num, by decide, by decide, by rw [sum16]⟩
  · exact ⟨6163, 441, by norm_num, by decide, by decide, by rw [sum441]⟩
  · exact ⟨6899, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6907, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6529, 361, by norm_num, by decide, by decide, by rw [sum361]⟩
  · exact ⟨6911, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6907, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6733, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨6917, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6907, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨5641, 676, by norm_num, by decide, by decide, by rw [sum676]⟩
  · exact ⟨6917, 4, by norm_num, by decide, by decide, by rw [sum4]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3463 (i : ℕ) (lo : 3463 ≤ i) (hi : i ≤ 3474) : Row i := by
  interval_cases i
  · exact ⟨6869, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨6871, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨6917, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨6841, 36, by norm_num, by decide, by decide, by rw [sum36]⟩
  · exact ⟨6553, 361, by norm_num, by decide, by decide, by rw [sum361]⟩
  · exact ⟨6719, 100, by norm_num, by decide, by decide, by rw [sum100]⟩
  · exact ⟨6907, 16, by norm_num, by decide, by decide, by rw [sum16]⟩
  · exact ⟨6883, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨6911, 16, by norm_num, by decide, by decide, by rw [sum16]⟩
  · exact ⟨6823, 81, by norm_num, by decide, by decide, by rw [sum81]⟩
  · exact ⟨6763, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨6947, 1, by norm_num, by decide, by decide, by rw [sum1]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3475 (i : ℕ) (lo : 3475 ≤ i) (hi : i ≤ 3486) : Row i := by
  interval_cases i
  · exact ⟨6949, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6553, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨6947, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6949, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6577, 361, by norm_num, by decide, by decide, by rw [sum361]⟩
  · exact ⟨6959, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6961, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6907, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨6959, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6967, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6571, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨6971, 1, by norm_num, by decide, by decide, by rw [sum1]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3487 (i : ℕ) (lo : 3487 ≤ i) (hi : i ≤ 3498) : Row i := by
  interval_cases i
  · exact ⟨6967, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6793, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨6977, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6967, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨5701, 676, by norm_num, by decide, by decide, by rw [sum676]⟩
  · exact ⟨6983, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6803, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨6607, 361, by norm_num, by decide, by decide, by rw [sum361]⟩
  · exact ⟨6983, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6991, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨5227, 784, by norm_num, by decide, by decide, by rw [sum784]⟩
  · exact ⟨6983, 9, by norm_num, by decide, by decide, by rw [sum9]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3499 (i : ℕ) (lo : 3499 ≤ i) (hi : i ≤ 3510) : Row i := by
  interval_cases i
  · exact ⟨6997, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6619, 361, by norm_num, by decide, by decide, by rw [sum361]⟩
  · exact ⟨7001, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6997, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6949, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7001, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6997, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨6829, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7013, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6959, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨6961, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7019, 1, by norm_num, by decide, by decide, by rw [sum1]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3511 (i : ℕ) (lo : 3511 ≤ i) (hi : i ≤ 3522) : Row i := by
  interval_cases i
  · exact ⟨6991, 16, by norm_num, by decide, by decide, by rw [sum16]⟩
  · exact ⟨6967, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7019, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7027, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨5749, 676, by norm_num, by decide, by decide, by rw [sum676]⟩
  · exact ⟨7019, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7027, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6637, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨6947, 36, by norm_num, by decide, by decide, by rw [sum36]⟩
  · exact ⟨7039, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6661, 361, by norm_num, by decide, by decide, by rw [sum361]⟩
  · exact ⟨7043, 1, by norm_num, by decide, by decide, by rw [sum1]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3523 (i : ℕ) (lo : 3523 ≤ i) (hi : i ≤ 3534) : Row i := by
  interval_cases i
  · exact ⟨7039, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6991, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7043, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7039, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨6997, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7043, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7057, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6661, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨6971, 36, by norm_num, by decide, by decide, by rw [sum36]⟩
  · exact ⟨7057, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6883, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨6977, 36, by norm_num, by decide, by decide, by rw [sum36]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3535 (i : ℕ) (lo : 3535 ≤ i) (hi : i ≤ 3546) : Row i := by
  interval_cases i
  · exact ⟨7069, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6673, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨7043, 16, by norm_num, by decide, by decide, by rw [sum16]⟩
  · exact ⟨7069, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6679, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨7079, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7069, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7027, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7079, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7057, 16, by norm_num, by decide, by decide, by rw [sum16]⟩
  · exact ⟨6907, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7079, 9, by norm_num, by decide, by decide, by rw [sum9]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3547 (i : ℕ) (lo : 3547 ≤ i) (hi : i ≤ 3558) : Row i := by
  interval_cases i
  · exact ⟨6967, 64, by norm_num, by decide, by decide, by rw [sum64]⟩
  · exact ⟨7039, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨6971, 64, by norm_num, by decide, by decide, by rw [sum64]⟩
  · exact ⟨7069, 16, by norm_num, by decide, by decide, by rw [sum16]⟩
  · exact ⟨6703, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨7103, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6703, 144, by norm_num, by decide, by decide, by rw [sum144]⟩
  · exact ⟨6709, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨7109, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6991, 81, by norm_num, by decide, by decide, by rw [sum81]⟩
  · exact ⟨7057, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7109, 4, by norm_num, by decide, by decide, by rw [sum4]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3559 (i : ℕ) (lo : 3559 ≤ i) (hi : i ≤ 3570) : Row i := by
  interval_cases i
  · exact ⟨7027, 36, by norm_num, by decide, by decide, by rw [sum36]⟩
  · exact ⟨6379, 441, by norm_num, by decide, by decide, by rw [sum441]⟩
  · exact ⟨7121, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6997, 64, by norm_num, by decide, by decide, by rw [sum64]⟩
  · exact ⟨7069, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7127, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7129, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6949, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7127, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7129, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6397, 441, by norm_num, by decide, by decide, by rw [sum441]⟩
  · exact ⟨7127, 9, by norm_num, by decide, by decide, by rw [sum9]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3571 (i : ℕ) (lo : 3571 ≤ i) (hi : i ≤ 3582) : Row i := by
  interval_cases i
  · exact ⟨7129, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨6961, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7019, 64, by norm_num, by decide, by decide, by rw [sum64]⟩
  · exact ⟨7057, 36, by norm_num, by decide, by decide, by rw [sum36]⟩
  · exact ⟨6967, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7151, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7027, 64, by norm_num, by decide, by decide, by rw [sum64]⟩
  · exact ⟨6163, 961, by norm_num, by decide, by decide, by rw [sum961]⟩
  · exact ⟨7151, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7159, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6763, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨7151, 9, by norm_num, by decide, by decide, by rw [sum9]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3583 (i : ℕ) (lo : 3583 ≤ i) (hi : i ≤ 3594) : Row i := by
  interval_cases i
  · exact ⟨7159, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6427, 441, by norm_num, by decide, by decide, by rw [sum441]⟩
  · exact ⟨7079, 36, by norm_num, by decide, by decide, by rw [sum36]⟩
  · exact ⟨7159, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨6991, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨6959, 100, by norm_num, by decide, by decide, by rw [sum100]⟩
  · exact ⟨7177, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6997, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7151, 16, by norm_num, by decide, by decide, by rw [sum16]⟩
  · exact ⟨7177, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7129, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7187, 1, by norm_num, by decide, by decide, by rw [sum1]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3595 (i : ℕ) (lo : 3595 ≤ i) (hi : i ≤ 3606) : Row i := by
  interval_cases i
  · exact ⟨7177, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨6793, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨7193, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7069, 64, by norm_num, by decide, by decide, by rw [sum64]⟩
  · exact ⟨5431, 784, by norm_num, by decide, by decide, by rw [sum784]⟩
  · exact ⟨7193, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7069, 121, by norm_num, by decide, by decide, by rw [sum121]⟩
  · exact ⟨6823, 361, by norm_num, by decide, by decide, by rw [sum361]⟩
  · exact ⟨7193, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7207, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7027, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7211, 1, by norm_num, by decide, by decide, by rw [sum1]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3607 (i : ℕ) (lo : 3607 ≤ i) (hi : i ≤ 3618) : Row i := by
  interval_cases i
  · exact ⟨7213, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7159, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7211, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7219, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7039, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7211, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7219, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6829, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨7229, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7219, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7177, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7229, 4, by norm_num, by decide, by decide, by rw [sum4]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3619 (i : ℕ) (lo : 3619 ≤ i) (hi : i ≤ 3630) : Row i := by
  interval_cases i
  · exact ⟨7237, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7057, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7229, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7243, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨5479, 784, by norm_num, by decide, by decide, by rw [sum784]⟩
  · exact ⟨7247, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7243, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7069, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7253, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7243, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨5851, 1369, by norm_num, by decide, by decide, by rw [sum1369]⟩
  · exact ⟨7253, 4, by norm_num, by decide, by decide, by rw [sum4]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3631 (i : ℕ) (lo : 3631 ≤ i) (hi : i ≤ 3642) : Row i := by
  interval_cases i
  · exact ⟨7129, 121, by norm_num, by decide, by decide, by rw [sum121]⟩
  · exact ⟨7207, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7253, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7237, 16, by norm_num, by decide, by decide, by rw [sum16]⟩
  · exact ⟨7213, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7151, 81, by norm_num, by decide, by decide, by rw [sum81]⟩
  · exact ⟨7243, 16, by norm_num, by decide, by decide, by rw [sum16]⟩
  · exact ⟨7219, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7247, 16, by norm_num, by decide, by decide, by rw [sum16]⟩
  · exact ⟨7159, 81, by norm_num, by decide, by decide, by rw [sum81]⟩
  · exact ⟨6883, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨7283, 1, by norm_num, by decide, by decide, by rw [sum1]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3643 (i : ℕ) (lo : 3643 ≤ i) (hi : i ≤ 3654) : Row i := by
  interval_cases i
  · exact ⟨7229, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨6907, 361, by norm_num, by decide, by decide, by rw [sum361]⟩
  · exact ⟨7283, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7159, 121, by norm_num, by decide, by decide, by rw [sum121]⟩
  · exact ⟨7237, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7283, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7297, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7243, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7211, 36, by norm_num, by decide, by decide, by rw [sum36]⟩
  · exact ⟨7297, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6907, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨7307, 1, by norm_num, by decide, by decide, by rw [sum1]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3655 (i : ℕ) (lo : 3655 ≤ i) (hi : i ≤ 3666) : Row i := by
  interval_cases i
  · exact ⟨7309, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7129, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7307, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7309, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6577, 441, by norm_num, by decide, by decide, by rw [sum441]⟩
  · exact ⟨7307, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7321, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6043, 676, by norm_num, by decide, by decide, by rw [sum676]⟩
  · exact ⟨7109, 100, by norm_num, by decide, by decide, by rw [sum100]⟩
  · exact ⟨7321, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6949, 361, by norm_num, by decide, by decide, by rw [sum361]⟩
  · exact ⟨7331, 1, by norm_num, by decide, by decide, by rw [sum1]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3667 (i : ℕ) (lo : 3667 ≤ i) (hi : i ≤ 3678) : Row i := by
  interval_cases i
  · exact ⟨7333, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨5569, 784, by norm_num, by decide, by decide, by rw [sum784]⟩
  · exact ⟨7331, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7333, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7159, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7331, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7333, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨6949, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨7349, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7351, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7297, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7349, 4, by norm_num, by decide, by decide, by rw [sum4]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3679 (i : ℕ) (lo : 3679 ≤ i) (hi : i ≤ 3690) : Row i := by
  interval_cases i
  · exact ⟨7351, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7177, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7349, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7351, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7309, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7247, 81, by norm_num, by decide, by decide, by rw [sum81]⟩
  · exact ⟨7369, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6991, 361, by norm_num, by decide, by decide, by rw [sum361]⟩
  · exact ⟨7283, 36, by norm_num, by decide, by decide, by rw [sum36]⟩
  · exact ⟨7369, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7321, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7349, 16, by norm_num, by decide, by decide, by rw [sum16]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3691 (i : ℕ) (lo : 3691 ≤ i) (hi : i ≤ 3702) : Row i := by
  interval_cases i
  · exact ⟨7369, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨4583, 2401, by norm_num, by decide, by decide, by rw [sum2401]⟩
  · exact ⟨7253, 121, by norm_num, by decide, by decide, by rw [sum121]⟩
  · exact ⟨7297, 36, by norm_num, by decide, by decide, by rw [sum36]⟩
  · exact ⟨7333, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨5741, 576, by norm_num, by decide, by decide, by rw [sum576]⟩
  · exact ⟨7393, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7213, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7307, 36, by norm_num, by decide, by decide, by rw [sum36]⟩
  · exact ⟨7393, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7219, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7283, 81, by norm_num, by decide, by decide, by rw [sum81]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3703 (i : ℕ) (lo : 3703 ≤ i) (hi : i ≤ 3714) : Row i := by
  interval_cases i
  · exact ⟨7393, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7351, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7283, 64, by norm_num, by decide, by decide, by rw [sum64]⟩
  · exact ⟨7411, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6673, 441, by norm_num, by decide, by decide, by rw [sum441]⟩
  · exact ⟨7283, 121, by norm_num, by decide, by decide, by rw [sum121]⟩
  · exact ⟨7417, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7237, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7331, 36, by norm_num, by decide, by decide, by rw [sum36]⟩
  · exact ⟨7417, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7369, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7307, 81, by norm_num, by decide, by decide, by rw [sum81]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3715 (i : ℕ) (lo : 3715 ≤ i) (hi : i ≤ 3726) : Row i := by
  interval_cases i
  · exact ⟨7417, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨6691, 441, by norm_num, by decide, by decide, by rw [sum441]⟩
  · exact ⟨7433, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7309, 64, by norm_num, by decide, by decide, by rw [sum64]⟩
  · exact ⟨7039, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨7433, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7411, 16, by norm_num, by decide, by decide, by rw [sum16]⟩
  · exact ⟨6703, 441, by norm_num, by decide, by decide, by rw [sum441]⟩
  · exact ⟨7433, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7417, 16, by norm_num, by decide, by decide, by rw [sum16]⟩
  · exact ⟨7393, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7451, 1, by norm_num, by decide, by decide, by rw [sum1]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3727 (i : ℕ) (lo : 3727 ≤ i) (hi : i ≤ 3738) : Row i := by
  interval_cases i
  · exact ⟨7333, 81, by norm_num, by decide, by decide, by rw [sum81]⟩
  · exact ⟨7057, 196, by norm_num, by decide, by decide, by rw [sum196]⟩
  · exact ⟨7457, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7459, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨6469, 961, by norm_num, by decide, by decide, by rw [sum961]⟩
  · exact ⟨7457, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7459, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7411, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7457, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7459, 9, by norm_num, by decide, by decide, by rw [sum9]⟩
  · exact ⟨7417, 49, by norm_num, by decide, by decide, by rw [sum49]⟩
  · exact ⟨7349, 64, by norm_num, by decide, by decide, by rw [sum64]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3739 (i : ℕ) (lo : 3739 ≤ i) (hi : i ≤ 3750) : Row i := by
  interval_cases i
  · exact ⟨7477, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7297, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7481, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7477, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6079, 1369, by norm_num, by decide, by decide, by rw [sum1369]⟩
  · exact ⟨7487, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7489, 1, by norm_num, by decide, by decide, by rw [sum1]⟩
  · exact ⟨7309, 169, by norm_num, by decide, by decide, by rw [sum169]⟩
  · exact ⟨7487, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨7489, 4, by norm_num, by decide, by decide, by rw [sum4]⟩
  · exact ⟨6217, 676, by norm_num, by decide, by decide, by rw [sum676]⟩
  · exact ⟨7499, 1, by norm_num, by decide, by decide, by rw [sum1]⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 3451 ≤ i) (hi : i ≤ 3750) : Row i := by
  by_cases hb3451 : i ≤ 3462
  · exact cases3451 i (by omega) hb3451
  by_cases hb3463 : i ≤ 3474
  · exact cases3463 i (by omega) hb3463
  by_cases hb3475 : i ≤ 3486
  · exact cases3475 i (by omega) hb3475
  by_cases hb3487 : i ≤ 3498
  · exact cases3487 i (by omega) hb3487
  by_cases hb3499 : i ≤ 3510
  · exact cases3499 i (by omega) hb3499
  by_cases hb3511 : i ≤ 3522
  · exact cases3511 i (by omega) hb3511
  by_cases hb3523 : i ≤ 3534
  · exact cases3523 i (by omega) hb3523
  by_cases hb3535 : i ≤ 3546
  · exact cases3535 i (by omega) hb3535
  by_cases hb3547 : i ≤ 3558
  · exact cases3547 i (by omega) hb3547
  by_cases hb3559 : i ≤ 3570
  · exact cases3559 i (by omega) hb3559
  by_cases hb3571 : i ≤ 3582
  · exact cases3571 i (by omega) hb3571
  by_cases hb3583 : i ≤ 3594
  · exact cases3583 i (by omega) hb3583
  by_cases hb3595 : i ≤ 3606
  · exact cases3595 i (by omega) hb3595
  by_cases hb3607 : i ≤ 3618
  · exact cases3607 i (by omega) hb3607
  by_cases hb3619 : i ≤ 3630
  · exact cases3619 i (by omega) hb3619
  by_cases hb3631 : i ≤ 3642
  · exact cases3631 i (by omega) hb3631
  by_cases hb3643 : i ≤ 3654
  · exact cases3643 i (by omega) hb3643
  by_cases hb3655 : i ≤ 3666
  · exact cases3655 i (by omega) hb3655
  by_cases hb3667 : i ≤ 3678
  · exact cases3667 i (by omega) hb3667
  by_cases hb3679 : i ≤ 3690
  · exact cases3679 i (by omega) hb3679
  by_cases hb3691 : i ≤ 3702
  · exact cases3691 i (by omega) hb3691
  by_cases hb3703 : i ≤ 3714
  · exact cases3703 i (by omega) hb3703
  by_cases hb3715 : i ≤ 3726
  · exact cases3715 i (by omega) hb3715
  by_cases hb3727 : i ≤ 3738
  · exact cases3727 i (by omega) hb3727
  exact cases3739 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a233793_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  exact allCases n lo hi
