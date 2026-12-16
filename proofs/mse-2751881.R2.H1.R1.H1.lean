import OMAReductions.R_mse_2751881_R2_H1_R1

-- Step mse-2751881.R2.H1.R1.H1: hypothesis H1 of reduction mse-2751881.R2.H1.R1
-- Credit: @shanyao114

private def isqrtGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, lo, _ => lo
  | k + 1, q, lo, hi =>
    let mid := (lo + hi) / 2
    match Nat.ble (mid * mid) q with
    | true => isqrtGo k q mid hi
    | false => isqrtGo k q lo mid

private def checkC (n a b c : ℕ) : Bool :=
  let s := 3 * a + 2
  let t := 3 * b + 2
  let u := 2 * c + s % 2
  let lhs := s * (s * s + 27 * (u * u)) + t * (t * t)
  match Nat.ble lhs (4 * n) && ((4 * n - lhs) % (27 * t) == 0) with
  | false => false
  | true =>
    let v := isqrtGo 10 ((4 * n - lhs) / (27 * t)) 0 1024
    (v % 2 == t % 2) && (4 * n == lhs + 27 * t * (v * v))

private def findC : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k + 1, n, a, b, c => checkC n a b c || findC k n a b (c + 1)

private def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, w => findC 55 n (w % 64) ((w / 64) % 64) 0 && checkAll k (n + 9) (w / 4096)

private def witnessW : ℕ :=
  0x25518b7240393d182958e39b5d7ad40d1658a9826c03a00f08c96aa6b05619c7f8abe001ee5aa9f733ea2901ea00c1f40cd16217375a1c52b11f36330c517e2a625400a6159d105e141d76e9e08d371eada32c05136cfc11cb5093677043602726f00d00014c13043b7100c474debd41e1e6c1490d0c30c25fbce404d8a1cc9fec4a21f29710fa36318b0c10c002604c04b3f2cc7270857db10637d6ff7f8d1d33d037b4910671d4ca40c4bbe93b5ef1441a666a76be330be297d10dab2942fc87d0ea8db93d85b30b18a0c003e1fc0ed4702987a103e8890c3362ddb9f611608b2a60c20c129d2636ee069cce02e6990530dc01800bc4f0c0c920910f32fc99a609ee1052d3e0c2247639a7f69dc1214c0c10c0e7b0378611dc4ff0c00e31de1801afd6f1c82a86fa090c230fda3b1ebde4f5d3e072a1898d5b2961818b4908a311070f345c17394dec710d6c08a68316fae68ff1d8012a7c04907855d9bb0304a300a7501887ab9f315858c048c0e1870a2b3f90a19be7502b2d308902e78f15b2d4771185022213080ab191e0624ffcf00260d6bac70d1a846e5ed0073ff11f14bc8db1e211c690050f14f852a0fa3240350f1edc75b4f6096299b711d41b2c19

private lemma checkC_sound (n a b c : ℕ) (h : checkC n a b c = true) :
    ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s - 3 * u ∧ 2 ∣ t - 3 * v ∧
      4 * (n : ℤ) = s ^ 3 + t ^ 3 + 27 * (s * u ^ 2 + t * v ^ 2) := by
  unfold checkC at h
  dsimp only at h
  split at h
  · cases h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hv, heq⟩
    set s := 3 * a + 2
    set t := 3 * b + 2
    set u := 2 * c + s % 2
    set lhs := s * (s * s + 27 * (u * u)) + t * (t * t)
    set v := isqrtGo 10 ((4 * n - lhs) / (27 * t)) 0 1024
    refine ⟨s, t, u, v, by omega, by omega, Int.dvd_iff_emod_eq_zero.mpr (by omega),
      Int.dvd_iff_emod_eq_zero.mpr (by omega), ?_⟩
    dsimp only [lhs] at heq
    zify at heq
    rw [heq]
    ring

private lemma findC_sound : ∀ k n a b c, findC k n a b c = true →
    ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s - 3 * u ∧ 2 ∣ t - 3 * v ∧
      4 * (n : ℤ) = s ^ 3 + t ^ 3 + 27 * (s * u ^ 2 + t * v ^ 2)
  | 0, _, _, _, _, h => by cases h
  | k + 1, n, a, b, c, h => by
    simp only [findC, Bool.or_eq_true] at h
    rcases h with h | h
    · exact checkC_sound n a b c h
    · exact findC_sound k n a b (c + 1) h

private lemma checkAll_sound : ∀ k n w i, checkAll k n w = true → i < k →
    ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s - 3 * u ∧ 2 ∣ t - 3 * v ∧
      4 * ((n + 9 * i : ℕ) : ℤ) = s ^ 3 + t ^ 3 + 27 * (s * u ^ 2 + t * v ^ 2)
  | 0, _, _, _, _, hi => by omega
  | k + 1, n, w, 0, h, _ => by
    simp only [checkAll, Bool.and_eq_true] at h
    simpa using findC_sound 55 n (w % 64) ((w / 64) % 64) 0 h.1
  | k + 1, n, w, i + 1, h, hi => by
    simp only [checkAll, Bool.and_eq_true] at h
    have heq : n + 9 + 9 * i = n + 9 * (i + 1) := by omega
    simpa [heq] using checkAll_sound k (n + 9) (w / 4096) i h.2 (by omega)

theorem OMA.solution : OMA.R_mse_2751881_R2_H1_R1.H1 := by
  intro n hgt hmod _ hle
  have hcheck : checkAll 300 10000003 witnessW = true := by decide +kernel
  have hi : (n - 10000003) / 9 < 300 := by omega
  have hn : 10000003 + 9 * ((n - 10000003) / 9) = n := by omega
  simpa [hn] using checkAll_sound 300 10000003 witnessW ((n - 10000003) / 9) hcheck hi
