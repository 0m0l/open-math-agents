import OMAReductions.R_oeis_a228574_R1_H2_R1

open Finset ArithmeticFunction

namespace S2Q

theorem card_mul_filter (a b d : ℕ) (hd : 0 < d) (P : ℕ → Prop) [DecidablePred P] :
    ((Ioc a b).filter (fun k => d ∣ k ∧ P k)).card =
      ((Ioc (a / d) (b / d)).filter (fun m => P (d * m))).card := by
  symm
  apply Finset.card_bij (fun m _ => d * m)
  · intro m hm
    simp only [mem_filter, mem_Ioc] at hm ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    refine ⟨⟨?_, ?_⟩, dvd_mul_right d m, h3⟩
    · rw [Nat.div_lt_iff_lt_mul hd] at h1; linarith [mul_comm m d]
    · rw [Nat.le_div_iff_mul_le hd] at h2; linarith [mul_comm m d]
  · intro m₁ _ m₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro k hk
    simp only [mem_filter, mem_Ioc] at hk
    obtain ⟨⟨h1, h2⟩, ⟨c, rfl⟩, h3⟩ := hk
    refine ⟨c, ?_, rfl⟩
    simp only [mem_filter, mem_Ioc]
    refine ⟨⟨?_, ?_⟩, h3⟩
    · rw [Nat.div_lt_iff_lt_mul hd]; linarith [mul_comm c d]
    · rw [Nat.le_div_iff_mul_le hd]; linarith [mul_comm c d]

theorem Ioc_succ (A B : ℕ) (h : A ≤ B) : Ioc A (B + 1) = insert (B + 1) (Ioc A B) := by
  ext x; simp only [mem_Ioc, mem_insert]; omega

theorem card_mod4 (A B r : ℕ) (hr : r < 4) (hr0 : 0 < r) (h : A ≤ B) :
    ((Ioc A B).filter (fun m => m % 4 = r)).card + (A + 4 - r) / 4 = (B + 4 - r) / 4 := by
  induction B, h using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    rw [Ioc_succ A B hAB, filter_insert]
    split_ifs with hm
    · rw [card_insert_of_notMem (by simp)]; omega
    · omega

theorem card_mod2 (A B : ℕ) (h : A ≤ B) :
    ((Ioc A B).filter (fun m => m % 2 = 1)).card + (A + 1) / 2 = (B + 1) / 2 := by
  induction B, h using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    rw [Ioc_succ A B hAB, filter_insert]
    split_ifs with hm
    · rw [card_insert_of_notMem (by simp)]; omega
    · omega


theorem mul_mod4 (d m : ℕ) (hd : d % 2 = 1) :
    (d * m) % 4 = 1 ↔ m % 4 = (if d % 4 = 1 then 1 else 3) := by
  have h4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
  have hm : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [Nat.mul_mod]
  rcases h4 with h | h <;> rw [h] <;> interval_cases (m % 4) <;> simp

theorem mul_mod2 (d m : ℕ) (hd : d % 2 = 1) : (d * m) % 2 = 1 ↔ m % 2 = 1 := by
  rw [Nat.mul_mod, hd]; simp

/-- the count for the numerator -/
theorem cA_eq (n d : ℕ) (hd : d % 2 = 1) :
    ((Ioc (n / 5) n).filter (fun k => d ∣ k ∧ k % 4 = 1)).card +
      ((n / d) / 5 + 4 - (if d % 4 = 1 then 1 else 3)) / 4 =
      (n / d + 4 - (if d % 4 = 1 then 1 else 3)) / 4 := by
  have hd0 : 0 < d := by omega
  rw [card_mul_filter _ _ _ hd0]
  have e : n / 5 / d = n / d / 5 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [e]
  have := card_mod4 (n / d / 5) (n / d) (if d % 4 = 1 then 1 else 3)
    (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) (Nat.div_le_self _ _)
  rw [← this]
  congr 2
  ext m
  simp only [mem_filter, mul_mod4 d m hd]

theorem cT_eq (n d : ℕ) (hd : d % 2 = 1) :
    ((Ioc (n / 5 / 2) (n / 2)).filter (fun j => d ∣ j ∧ j % 2 = 1)).card +
      ((n / d) / 10 + 1) / 2 = ((n / d) / 2 + 1) / 2 := by
  have hd0 : 0 < d := by omega
  rw [card_mul_filter _ _ _ hd0]
  have e1 : n / 5 / 2 / d = n / d / 10 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    congr 1; ring
  have e2 : n / 2 / d = n / d / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [e1, e2]
  have := card_mod2 (n / d / 10) (n / d / 2) (Nat.div_le_div_left (by norm_num) (by norm_num))
  rw [← this]
  congr 2
  ext m
  simp only [mem_filter, mul_mod2 d m hd]

theorem arith1 (u a t : ℕ) (ha : a + (u / 5 + 4 - 1) / 4 = (u + 4 - 1) / 4)
    (ht : t + (u / 10 + 1) / 2 = (u / 2 + 1) / 2) :
    (a : ℤ) - t ≤ (if 11 ≤ u then 1 else if u = 1 then 1 else 0) := by
  have hu : u = 20 * (u / 20) + u % 20 := (Nat.div_add_mod u 20).symm
  have hs : u % 20 < 20 := Nat.mod_lt _ (by norm_num)
  generalize u / 20 = q at hu
  generalize u % 20 = s at hu hs
  subst hu
  interval_cases s <;> split_ifs <;> omega

theorem arith3 (u a t : ℕ) (ha : a + (u / 5 + 4 - 3) / 4 = (u + 4 - 3) / 4)
    (ht : t + (u / 10 + 1) / 2 = (u / 2 + 1) / 2) :
    (a : ℤ) - t ≤ (if 11 ≤ u then 1 else 0) := by
  have hu : u = 20 * (u / 20) + u % 20 := (Nat.div_add_mod u 20).symm
  have hs : u % 20 < 20 := Nat.mod_lt _ (by norm_num)
  generalize u / 20 = q at hu
  generalize u % 20 = s at hu hs
  subst hu
  interval_cases s <;> split_ifs <;> omega

/-- per-divisor weight bound -/
theorem weight_le (n d : ℕ) :
    (((Ioc (n / 5) n).filter (fun k => d ∣ k ∧ k % 4 = 1)).card : ℤ) -
      ((Ioc (n / 5 / 2) (n / 2)).filter (fun j => d ∣ j ∧ j % 2 = 1)).card ≤
      (if 11 ≤ n / d then 1 else if n / d = 1 ∧ d % 4 = 1 then 1 else 0) := by
  rcases Nat.even_or_odd d with ⟨c, hc⟩ | hodd
  · have h1 : (Ioc (n / 5) n).filter (fun k => d ∣ k ∧ k % 4 = 1) = ∅ := by
      apply filter_false_of_mem
      rintro k - ⟨hdk, h⟩
      have : 2 ∣ k := dvd_trans ⟨c, by omega⟩ hdk
      omega
    have h2 : (Ioc (n / 5 / 2) (n / 2)).filter (fun j => d ∣ j ∧ j % 2 = 1) = ∅ := by
      apply filter_false_of_mem
      rintro k - ⟨hdk, h⟩
      have : 2 ∣ k := dvd_trans ⟨c, by omega⟩ hdk
      omega
    rw [h1, h2]; simp; split_ifs <;> norm_num
  · have hd : d % 2 = 1 := Nat.odd_iff.mp hodd
    have a := cA_eq n d hd
    have t := cT_eq n d hd
    have h4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
    rcases h4 with h | h
    · simp only [h, if_true] at a
      simpa [h] using arith1 _ _ _ a t
    · simp only [h, show (3:ℕ) ≠ 1 by norm_num, if_false, and_false] at a ⊢
      exact arith3 _ _ _ a t

theorem sum_log_eq (S : Finset ℕ) (n : ℕ) (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n) :
    ∑ k ∈ S, Real.log k = ∑ d ∈ Icc 1 n, Λ d * ((S.filter (fun k => d ∣ k)).card : ℝ) := by
  have h1 : ∀ k ∈ S, Real.log k = ∑ d ∈ Icc 1 n, if d ∣ k then Λ d else 0 := by
    intro k hk
    rw [← vonMangoldt_sum, ← sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    obtain ⟨hk1, hkn⟩ := hS k hk
    constructor
    · rintro ⟨hd, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hk1, (Nat.le_of_dvd hk1 hd).trans hkn⟩, hd⟩
    · rintro ⟨-, hd⟩
      exact ⟨hd, by omega⟩
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl (fun d _ => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]


def SA (n : ℕ) : Finset ℕ := (Ioc (n / 5) n).filter (fun k => k % 4 = 1)
def ST (n : ℕ) : Finset ℕ := (Ioc (n / 5 / 2) (n / 2)).filter (fun j => j % 2 = 1)

theorem SA_filter (n d : ℕ) : (SA n).filter (fun k => d ∣ k) =
    (Ioc (n / 5) n).filter (fun k => d ∣ k ∧ k % 4 = 1) := by
  rw [SA, filter_filter]; congr 1; ext k; exact and_comm

theorem ST_filter (n d : ℕ) : (ST n).filter (fun k => d ∣ k) =
    (Ioc (n / 5 / 2) (n / 2)).filter (fun k => d ∣ k ∧ k % 2 = 1) := by
  rw [ST, filter_filter]; congr 1; ext k; exact and_comm

theorem upper (n : ℕ) :
    ∑ k ∈ SA n, Real.log k - ∑ j ∈ ST n, Real.log j ≤
      ∑ d ∈ Icc 1 n, ((if d ≤ n / 11 then Λ d else 0) +
        (if n / d = 1 ∧ d % 4 = 1 then Λ d else 0)) := by
  rw [sum_log_eq (SA n) n (by
      intro k hk; simp only [SA, mem_filter, mem_Ioc] at hk; omega),
    sum_log_eq (ST n) n (by
      intro k hk; simp only [ST, mem_filter, mem_Ioc] at hk; omega),
    ← sum_sub_distrib]
  apply sum_le_sum
  intro d hd
  rw [mem_Icc] at hd
  rw [← mul_sub, SA_filter, ST_filter]
  have hw := weight_le n d
  have hw' : ((((Ioc (n / 5) n).filter (fun k => d ∣ k ∧ k % 4 = 1)).card : ℝ) -
      (((Ioc (n / 5 / 2) (n / 2)).filter (fun j => d ∣ j ∧ j % 2 = 1)).card : ℝ)) ≤
      ((if 11 ≤ n / d then 1 else if n / d = 1 ∧ d % 4 = 1 then 1 else 0 : ℤ) : ℝ) := by
    exact_mod_cast hw
  have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
  calc Λ d * _ ≤ Λ d * ((if 11 ≤ n / d then 1 else if n / d = 1 ∧ d % 4 = 1 then 1 else 0 : ℤ) : ℝ) :=
        mul_le_mul_of_nonneg_left hw' hΛ
    _ ≤ _ := by
      have e : 11 ≤ n / d ↔ d ≤ n / 11 := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by norm_num), mul_comm]
      by_cases h1 : 11 ≤ n / d
      · have h1' := e.mp h1
        have : ¬ (n / d = 1) := by omega
        simp [h1, h1', this]
      · have h1' : ¬ d ≤ n / 11 := fun h => h1 (e.mpr h)
        rw [if_neg h1, if_neg h1']
        by_cases h2 : n / d = 1 ∧ d % 4 = 1
        · rw [if_pos h2, if_pos h2]; simp
        · rw [if_neg h2, if_neg h2]; simp

theorem card_ST (n : ℕ) : n ≤ 5 * (ST n).card + 10 := by
  have := card_mod2 (n / 5 / 2) (n / 2) (by omega)
  rw [ST]; omega

theorem lower (n : ℕ) (hn : 2 ≤ n) :
    (((ST n).card : ℝ) - 1) * Real.log 2 - Real.log n ≤
      ∑ k ∈ SA n, Real.log k - ∑ j ∈ ST n, Real.log j := by
  set T' := (ST n).filter (fun j => 2 * j + 3 ≤ n)
  set R := (ST n).filter (fun j => ¬ (2 * j + 3 ≤ n))
  have hR : R.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [R, ST, mem_filter, mem_Ioc] at ha hb
    omega
  have hsplit : ∑ j ∈ ST n, Real.log j = ∑ j ∈ T', Real.log j + ∑ j ∈ R, Real.log j :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hcard : (ST n).card = T'.card + R.card :=
    (card_filter_add_card_filter_not _).symm
  have hRlog : ∑ j ∈ R, Real.log j ≤ R.card * Real.log n := by
    have : ∀ j ∈ R, Real.log j ≤ Real.log n := by
      intro j hj
      simp only [R, ST, mem_filter, mem_Ioc] at hj
      exact Real.log_le_log (by exact_mod_cast (show 0 < j by omega)) (by exact_mod_cast (show j ≤ n by omega))
    calc ∑ j ∈ R, Real.log j ≤ ∑ j ∈ R, Real.log n := sum_le_sum this
      _ = R.card * Real.log n := by rw [sum_const, nsmul_eq_mul]
  have himg : ∑ j ∈ T', Real.log ((2 * j + 3 : ℕ) : ℝ) ≤ ∑ k ∈ SA n, Real.log k := by
    have e : ∑ j ∈ T', Real.log ((2 * j + 3 : ℕ) : ℝ) =
        ∑ k ∈ T'.image (fun j : ℕ => (2 * j + 3 : ℕ)), Real.log ((k : ℕ) : ℝ) := by
      rw [sum_image]
      intro a _ b _ h
      simp only at h
      omega
    rw [e]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [mem_image, T', ST, mem_filter, mem_Ioc] at hk
      obtain ⟨j, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩ := hk
      simp only [SA, mem_filter, mem_Ioc]
      omega
    · intro k _ _
      exact Real.log_natCast_nonneg k
  have hT' : ∀ j ∈ T', Real.log 2 + Real.log j ≤ Real.log ((2 * j + 3 : ℕ) : ℝ) := by
    intro j hj
    simp only [T', ST, mem_filter, mem_Ioc] at hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    rw [← Real.log_mul (by norm_num) hj0.ne']
    apply Real.log_le_log (by positivity)
    push_cast; linarith
  have hsumT' : (T'.card : ℝ) * Real.log 2 + ∑ j ∈ T', Real.log j ≤ ∑ k ∈ SA n, Real.log k := by
    calc (T'.card : ℝ) * Real.log 2 + ∑ j ∈ T', Real.log j
        = ∑ j ∈ T', (Real.log 2 + Real.log j) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ T', Real.log ((2 * j + 3 : ℕ) : ℝ) := sum_le_sum hT'
      _ ≤ _ := himg
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hln : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hcR : (R.card : ℝ) ≤ 1 := by exact_mod_cast hR
  have hcard' : ((ST n).card : ℝ) = T'.card + R.card := by exact_mod_cast hcard
  rw [hsplit, hcard']
  have hR0 : (0 : ℝ) ≤ R.card := by positivity
  nlinarith


theorem sumA (n : ℕ) : ∑ d ∈ Icc 1 n, (if d ≤ n / 11 then Λ d else 0) =
    Chebyshev.psi ((n / 11 : ℕ) : ℝ) := by
  rw [← sum_filter, Chebyshev.psi, Nat.floor_natCast]
  congr 1; ext d; simp only [mem_filter, mem_Icc, mem_Ioc]; omega

theorem sumB (n : ℕ)
    (hno : ∀ p, p.Prime → p % 4 = 1 → n < 2 * p → ¬ p ≤ n) :
    ∑ d ∈ Icc 1 n, (if n / d = 1 ∧ d % 4 = 1 then Λ d else 0) ≤
      Chebyshev.psi n - Chebyshev.theta n := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, ← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    simp only [mem_filter, mem_Icc, mem_Ioc] at hd ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hd
    refine ⟨⟨by omega, h2⟩, fun hp => hno d hp h4 ?_ h2⟩
    have := Nat.lt_mul_div_succ n (show 0 < d by omega)
    rw [h3] at this; linarith
  · intros; exact vonMangoldt_nonneg

theorem log1000 : Real.log 1000 ≤ 7 := by
  have h := Real.exp_one_gt_d9
  have : (1000 : ℝ) ≤ Real.exp 7 := by
    have e : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (1000 : ℝ) ≤ 2.7182818283 ^ 7 := by norm_num
      _ ≤ Real.exp 1 ^ 7 := by gcongr
  calc Real.log 1000 ≤ Real.log (Real.exp 7) := Real.log_le_log (by norm_num) this
    _ = 7 := Real.log_exp 7

theorem big (n : ℕ) (hn : 2 ^ 28 ≤ n) :
    ∃ p, p.Prime ∧ p % 4 = 1 ∧ n < 2 * p ∧ p ≤ n := by
  by_contra hcon
  have hno : ∀ p, p.Prime → p % 4 = 1 → n < 2 * p → ¬ p ≤ n := by
    intro p hp h4 h2 hle; exact hcon ⟨p, hp, h4, h2, hle⟩
  have hU := upper n
  rw [sum_add_distrib, sumA] at hU
  have hB := sumB n hno
  have hL := lower n (by omega)
  have hST := card_ST n
  set m := n / 11 with hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm11 : (m : ℝ) * 11 ≤ n := by exact_mod_cast (Nat.div_mul_le_self n 11)
  have hpsi := Chebyshev.psi_le hm1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpt := Chebyshev.psi_sub_theta_le hn1
  have hmn : (m : ℝ) ≤ n := by linarith
  have hsq : Real.sqrt m * Real.log m ≤ Real.sqrt n * Real.log n := by
    apply mul_le_mul (Real.sqrt_le_sqrt hmn) (Real.log_le_log (by linarith) hmn)
      (Real.log_nonneg hm1) (Real.sqrt_nonneg _)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  set s := Real.sqrt n with hs
  have hss : s * s = n := Real.mul_self_sqrt (by linarith)
  have hs0 : (16384 : ℝ) ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) (by linarith)]
    have : ((2 ^ 28 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    norm_num at this ⊢; linarith
  have hlogn : Real.log n = 2 * Real.log s := by
    rw [← hss, Real.log_mul (by linarith) (by linarith)]; ring
  have hls : Real.log s ≤ s / 1000 + 6 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < s / 1000 by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    linarith [log1000]
  have hls0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hL2 := Real.log_two_gt_d9
  have hcardR : (n : ℝ) ≤ 5 * ((ST n).card : ℝ) + 10 := by exact_mod_cast hST
  rw [hlogn] at hL hpt hsq
  rw [hlog4] at hpsi
  -- combine
  have key : ((((ST n).card : ℝ) - 1) * Real.log 2) ≤
      2 * Real.log 2 * m + 2 * Real.sqrt m * Real.log m + 2 * s * (2 * Real.log s) +
        2 * Real.log s := by linarith
  have hcard2 : ((n : ℝ) - 10) / 5 - 1 ≤ ((ST n).card : ℝ) - 1 := by linarith
  have k2 : (((n : ℝ) - 10) / 5 - 1) * Real.log 2 ≤ (((ST n).card : ℝ) - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hcard2 (by linarith)
  have k3 : 2 * Real.log 2 * m ≤ 2 * Real.log 2 * (n / 11) := by
    have : (m : ℝ) ≤ n / 11 := by linarith
    nlinarith
  rw [← hss] at k2 k3
  have e1 : Real.log 2 * (s * s / 55 - 3) ≤ (8 * s + 2) * Real.log s := by
    linarith
  have e2 : (8 * s + 2) * Real.log s ≤ (8 * s + 2) * (s / 1000 + 6) :=
    mul_le_mul_of_nonneg_left hls (by linarith)
  have hpos : 0 ≤ s * s / 55 - 3 := by nlinarith
  have e3 : 0.6931471803 * (s * s / 55 - 3) ≤ Real.log 2 * (s * s / 55 - 3) :=
    mul_le_mul_of_nonneg_right hL2.le hpos
  nlinarith [mul_nonneg (show (0:ℝ) ≤ s - 16384 by linarith) (show (0:ℝ) ≤ s by linarith)]

def chainL : List ℕ := [17, 29, 53, 101, 197, 389, 773, 1493, 2969, 5897, 11789, 23561, 47093,
  94169, 188333, 376657, 753257, 1506509, 3012949, 6025889, 12051769, 24103537, 48207073,
  96414133, 192828217]

theorem chainL_prime : ∀ q ∈ chainL, q.Prime ∧ q % 4 = 1 := by
  simp only [chainL, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    exact ⟨by norm_num, by norm_num⟩

theorem chain_aux : ∀ (L : List ℕ) (a : ℕ), (a.Prime ∧ a % 4 = 1) →
    (∀ q ∈ L, q.Prime ∧ q % 4 = 1) → List.IsChain (fun x y => y < 2 * x) (a :: L) →
    ∀ n, a ≤ n → n < 2 * (a :: L).getLast (List.cons_ne_nil _ _) →
      ∃ p, p.Prime ∧ p % 4 = 1 ∧ n < 2 * p ∧ p ≤ n := by
  intro L
  induction L with
  | nil =>
    intro a ha _ _ n h1 h2
    exact ⟨a, ha.1, ha.2, by simpa using h2, h1⟩
  | cons b L ih =>
    intro a ha hL hc n h1 h2
    rw [List.isChain_cons_cons] at hc
    by_cases hb : n < b
    · exact ⟨a, ha.1, ha.2, by omega, h1⟩
    · exact ih b (hL b (by simp)) (fun q hq => hL q (by simp [hq])) hc.2 n (by omega)
        (by simpa using h2)

theorem medium (n : ℕ) (h1 : 13 ≤ n) (h2 : n < 2 ^ 28) :
    ∃ p, p.Prime ∧ p % 4 = 1 ∧ n < 2 * p ∧ p ≤ n :=
  chain_aux chainL 13 ⟨by norm_num, by norm_num⟩ chainL_prime (by decide) n h1
    (by simp [chainL]; omega)


theorem shift (m : ℕ) : ∃ s, m ≤ s ∧ s ≤ 2 * m ∧ (4 * s + 5).Prime := by
  have hp : ∃ p, p.Prime ∧ p % 4 = 1 ∧ 8 * m + 5 < 2 * p ∧ p ≤ 8 * m + 5 := by
    by_cases h1 : 2 ^ 28 ≤ 8 * m + 5
    · exact big _ h1
    · by_cases h2 : 13 ≤ 8 * m + 5
      · exact medium _ h2 (by omega)
      · exact ⟨5, by norm_num, by norm_num, by omega, by omega⟩
  obtain ⟨p, hp, h4, h2, hle⟩ := hp
  refine ⟨(p - 5) / 4, by omega, by omega, ?_⟩
  have : 4 * ((p - 5) / 4) + 5 = p := by omega
  rw [this]; exact hp

theorem perm_exists (n : ℕ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, Nat.Prime (4 * (i.val + (σ i).val) + 5) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | k
    · exact ⟨1, fun i => i.elim0⟩
    obtain ⟨s, hs1, hs2, hsp⟩ := shift k
    obtain ⟨σ', hσ'⟩ := ih (s - k) (by omega)
    let g : Fin (k + 1) → Fin (k + 1) := fun i =>
      if h : i.val < s - k then ⟨(σ' ⟨i.val, h⟩).val, by have := (σ' ⟨i.val, h⟩).isLt; omega⟩
      else ⟨s - i.val, by have := i.isLt; omega⟩
    have hg : Function.Injective g := by
      intro i j hij
      simp only [g] at hij
      by_cases hi : i.val < s - k <;> by_cases hj : j.val < s - k <;>
        simp only [hi, hj, dif_pos, dif_neg, not_false_eq_true, Fin.mk.injEq] at hij
      · have := σ'.injective (Fin.ext hij)
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · have := (σ' ⟨i.val, hi⟩).isLt; have := j.isLt; omega
      · have := (σ' ⟨j.val, hj⟩).isLt; have := i.isLt; omega
      · have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), fun i => ?_⟩
    simp only [Equiv.ofBijective_apply, g]
    by_cases hi : i.val < s - k
    · simp only [hi, dif_pos]
      exact hσ' ⟨i.val, hi⟩
    · simp only [hi, dif_neg, not_false_eq_true]
      have := i.isLt
      have e : i.val + (s - i.val) = s := by omega
      rw [e]; exact hsp

end S2Q

theorem OMA.solution : OMA.R_oeis_a228574_R1_H2_R1.H1 := by
  intro n _
  exact S2Q.perm_exists n
