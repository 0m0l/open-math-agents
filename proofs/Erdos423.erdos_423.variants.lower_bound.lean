import FormalConjectures.ErdosProblems.«423»

section
open Erdos423 Finset Filter Asymptotics Real

private lemma L1 {d m : ℕ} (hd : 1 < d) (hm : d ∣ 2 ^ m) : Even d := by
  obtain ⟨_ | k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hm
  · simp at hd
  · exact ⟨2 ^ k, by rw [pow_succ]; omega⟩

private lemma L3 {a : ℕ → ℕ} (ha : IsHofstadterSeq a) (d c : ℕ) (hN : 256 ≤ (2 : ℕ) ^ d) (hc : c ≤ 2 ^ d)
    (h9 : ∀ n, 2 ^ d ≤ n → n ≤ (2 ^ d) ^ 8 → a n = n + c) : False := by
  let N := 2 ^ d; change 256 ≤ N at hN; change c ≤ N at hc; change ∀ n, N ≤ n → n ≤ N ^ 8 → a n = n + c at h9
  have hN2 : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
  let S := ∑ l ∈ Ico 1 N, a l; let z := N + c - 1; let m := 6 + 2 * d; let t := 2 ^ m; let P := 2 ^ (2 * m + 1)
  have ht : t = 64 * N ^ 2 := by dsimp [t, m, N]; rw [pow_add, ← pow_mul, Nat.mul_comm 2 d]; norm_num
  have hP : P = 2 * t ^ 2 := by dsimp [P, t]; rw [pow_succ, two_mul, pow_add, pow_two, mul_comm]
  have hPt : 4 * t ≤ P := by rw [ht] at hP ⊢; nlinarith [sq_nonneg (N ^ 2 - 1)]
  have hNP : N + c ≤ P := by rw [ht] at hPt; omega
  have hS : S ≤ 2 * N ^ 2 := by
    have haN := h9 N le_rfl (Nat.le_self_pow (by decide) _)
    calc S ≤ ∑ _ ∈ Ico 1 N, (N + c) := sum_le_sum fun l hl => by
          have h := mem_Ico.1 hl; rw [← haN]; exact ((ha.lt_iff_lt h.1 (by omega)).2 h.2).le
      _ ≤ N * (N + c) := by rw [sum_const, smul_eq_mul, Nat.card_Ico]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ 2 * N ^ 2 := (Nat.mul_le_mul_left _ (by omega : N + c ≤ 2 * N)).trans_eq (by ring)
  have h0 : (2 * z + 1) ^ 2 < 4 * t := by
    have := Nat.pow_le_pow_left (show 2 * z + 1 ≤ 4 * N by dsimp [z]; omega) 2; rw [ht]; nlinarith
  have hblocks : 8 * S < 4 * t := by rw [ht]; omega
  have hbound : P ≤ N ^ 8 := by
    have hs : 8192 ≤ N ^ 4 := (by decide : 8192 ≤ (256 : ℕ) ^ 4).trans (Nat.pow_le_pow_left hN 4)
    calc P = 8192 * N ^ 4 := by rw [hP, ht]; ring
      _ ≤ N ^ 4 * N ^ 4 := Nat.mul_le_mul_right _ hs
      _ = N ^ 8 := by rw [← pow_add]
  have h1 := (ha.2.2 (P - c) (by omega)).1
  rw [h9 _ (by omega) (by omega), Nat.sub_add_cancel (by omega : c ≤ P)] at h1
  obtain ⟨i, j, hi, hij, hjbound, heq⟩ := h1
  rw [← Ico_succ_right_eq_Icc] at heq; change P = ∑ l ∈ Ico i (j + 1), a l at heq
  have hj : N ≤ j := by
    by_contra! h
    have : (∑ l ∈ Ico i (j + 1), a l) ≤ S := sum_le_sum_of_subset fun l hl => by simp only [mem_Ico] at hl ⊢; omega
    omega
  have h3 k (hk : N ≤ k) (hkj : k ≤ j + 1) : 2 * (∑ l ∈ Ico k (j + 1), a l) + (k + c - 1) * (k + c) = (j + c) * (j + c + 1) := by
    rw [sum_congr rfl fun l hl => h9 l (hk.trans (mem_Ico.1 hl).1) (by have := (mem_Ico.1 hl).2; omega), sum_Ico_add' (fun n : ℕ => n)]
    have := sum_range_add_sum_Ico (fun n : ℕ => n) (Nat.add_le_add_right hkj c)
    have hL0 := sum_range_id_mul_two (k + c); have hL1 := sum_range_id_mul_two (j + 1 + c)
    rw [show j + 1 + c - 1 = j + c by omega] at hL1; nlinarith only [this, hL0, hL1, show j + 1 + c = j + c + 1 by omega]
  by_cases hNi : N ≤ i
  · have hformula := h3 i hNi (by omega); rw [← heq] at hformula
    have h6 : (j + 1 - i) * (i + j + 2 * c) = 2 ^ (2 * m + 1 + 1) := by
      have h7 : 2 * P = 2 ^ (2 * m + 1 + 1) := by simp [P, pow_succ, mul_comm]
      rw [← h7]; nlinarith [congrArg (· * (i + j + 2 * c)) (by omega : j + 1 - i + i = j + 1), congrArg (· * (i + c)) (by omega : i + c - 1 + 1 = i + c)]
    obtain ⟨p, hp⟩ := L1 (d := j + 1 - i) (by omega) ⟨_, h6.symm⟩
    obtain ⟨q, hq⟩ := L1 (d := i + j + 2 * c) (by omega) ⟨_, h6.symm.trans (mul_comm _ _)⟩; omega
  · let A := ∑ l ∈ Ico i N, a l
    have hA : A ≤ S := sum_le_sum_of_subset fun l hl => by simp at hl ⊢; omega
    have hsplit : A + ∑ l ∈ Ico N (j + 1), a l = P := by
      dsimp [A]; rw [sum_Ico_consecutive _ (by omega : i ≤ N) (by omega : N ≤ j + 1)]; exact heq.symm
    have hformula := h3 N le_rfl (by omega)
    change 2 * (∑ l ∈ Ico N (j + 1), a l) + z * (N + c) = (j + c) * (j + c + 1) at hformula
    rw [show N + c = z + 1 by dsimp [z]; omega] at hformula
    have h8 : (4 * t) ^ 2 + (2 * z + 1) ^ 2 = (2 * (j + c) + 1) ^ 2 + 8 * A := by nlinarith only [hP, hsplit, hformula]
    rcases lt_or_gt_of_ne (show 4 * t ≠ 2 * (j + c) + 1 by omega) with hlt | hgt
    · have hs := Nat.pow_le_pow_left (show 4 * t + 1 ≤ 2 * (j + c) + 1 by omega) 2; nlinarith only [h8, hs, h0, hA, hblocks]
    · have hs := Nat.pow_le_pow_left (show 2 * (j + c) + 1 ≤ 4 * t - 1 by omega) 2
      nlinarith only [h8, hs, h0, hA, hblocks, congrArg (· * (4 * t - 1)) (show 4 * t - 1 + 1 = 4 * t by omega)]

private def L4 (k : ℕ) := 2 ^ (8 ^ (k + 1))

private lemma L5 k : L4 (k + 1) = L4 k ^ 8 := by unfold L4; rw [pow_succ (8 : ℕ) (k + 1), pow_mul]

private lemma L6 k : L4 k + 1 ≤ L4 (k + 1) := by
  have hp : 2 ≤ L4 k := Nat.le_self_pow (by positivity) _
  rw [L5]; have := Nat.mul_le_mul_left (L4 k) hp; rw [← pow_two] at this
  exact (show L4 k + 1 ≤ L4 k ^ 2 by omega).trans (Nat.pow_le_pow_right (by omega) (by decide))

private lemma L7 : Monotone L4 := monotone_nat_of_le_succ fun k => (Nat.le_succ _).trans (L6 k)

private lemma L8 k : 256 ≤ L4 k ∧ k + 1 ≤ L4 k := by
  refine ⟨(show 256 ≤ L4 0 by decide).trans (L7 (Nat.zero_le _)), ?_⟩
  induction k with | zero => decide | succ k ih => have := L6 k; omega

private lemma L9 {a : ℕ → ℕ} (ha : IsHofstadterSeq a) : ∀ k, k ≤ a (L4 k) - L4 k
  | 0 => by omega
  | k + 1 => by
    have ih := L9 ha k; have hN := (L8 k).1; have hk : k ≤ L4 k := (Nat.le_succ k).trans (L8 k).2
    by_contra! h
    refine L3 ha (8 ^ (k + 1)) k hN hk fun n hn hn' => ?_
    change L4 k ≤ n at hn; change n ≤ L4 k ^ 8 at hn'; rw [← L5] at hn'
    have := erdos_423.variants.nondecreasing a ha (L4 k) n (by omega) hn
    have := erdos_423.variants.nondecreasing a ha n (L4 (k + 1)) (by omega) hn'
    have := ha.le_apply n (by omega); omega

theorem OMA.solution : type_of% @Erdos423.erdos_423.variants.lower_bound := fun a ha => by
  let C := 3 * log 8 + |log (log 2)|
  have h11 : 0 ≤ log 8 := log_nonneg (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (L4 1)] with n hn
  have hex : ∃ t, n < L4 t := ⟨n, by have := (L8 n).2; omega⟩
  let m := Nat.find hex; have hm : n < L4 m := Nat.find_spec hex
  have hm1 : 1 < m := by by_contra! h; have := L7 h; omega
  let k := m - 1; have hk : 1 ≤ k := by omega
  have hkn : L4 k ≤ n := le_of_not_gt (Nat.find_min hex (by omega : k < m))
  have hnu : n < L4 (k + 1) := by rwa [show k + 1 = m by omega]
  have hN := (L8 1).1; have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have h12 : 1 ≤ log n := by simpa using log_le_log (exp_pos 1) (exp_one_lt_three.le.trans hn3)
  have h13 : 0 ≤ log (log n) := log_nonneg h12
  have hu : log (log n) < log (log (L4 (k + 1) : ℝ)) := log_lt_log (by linarith) (log_lt_log (by linarith) (by exact_mod_cast hnu))
  have hL10 : log (log (L4 (k + 1) : ℝ)) = ((k : ℝ) + 2) * log 8 + log (log 2) := by
    have h10 : 0 < log 2 := log_pos (by norm_num); have hp : (0 : ℝ) < 8 ^ (k + 2) := by positivity
    simp only [L4, Nat.cast_pow, Nat.cast_ofNat]
    rw [log_pow, Nat.cast_pow, Nat.cast_ofNat, log_mul hp.ne' h10.ne', log_pow]; push_cast; ring
  rw [hL10] at hu
  have hstep := erdos_423.variants.nondecreasing a ha (L4 k) n (by have := (L8 k).1; omega) hkn
  have h14 : (k : ℝ) ≤ (a n : ℝ) - n := le_sub_iff_add_le.2 (by exact_mod_cast (by have := L9 ha k; have := ha.le_apply n (by omega); omega : k + n ≤ a n))
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [Real.norm_of_nonneg h13, Real.norm_of_nonneg ((by positivity : (0 : ℝ) ≤ k).trans h14)]
  calc _ ≤ C * k := by dsimp [C]; nlinarith [le_abs_self (log (log 2)), mul_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith) h11, mul_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith) (abs_nonneg (log (log 2)))]
    _ ≤ _ := mul_le_mul_of_nonneg_left h14 hC

end
