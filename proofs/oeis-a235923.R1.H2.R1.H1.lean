import OMAReductions.R_oeis_a235923_R1_H2_R1
import Mathlib

open Finset Filter OMA.S_oeis_a235923 Real
open scoped Nat.Prime Classical Chebyshev ArithmeticFunction

private noncomputable def Lsum (n : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 n, Real.log (m : ℝ)

private lemma card_filter_dvd_Icc (n d : ℕ) (hd : 0 < d) :
    ((Icc 1 n).filter (fun m => d ∣ m)).card = n / d := by
  have himg : (Icc 1 n).filter (fun m => d ∣ m) = (Icc 1 (n / d)).image (· * d) := by
    ext m
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hm1, hmn⟩, ⟨k, rfl⟩⟩
      have hk1 : 1 ≤ k := by
        rcases k with _ | k
        · simp at hm1
        · omega
      have hkd : k ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hmn)
      exact ⟨k, ⟨hk1, hkd⟩, mul_comm k d⟩
    · rintro ⟨k, ⟨hk1, hkd⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hk1 hd, ?_⟩, ⟨k, mul_comm k d⟩⟩
      calc k * d ≤ (n / d) * d := Nat.mul_le_mul_right d hkd
        _ ≤ n := Nat.div_mul_le_self n d
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Nat.eq_of_mul_eq_mul_right hd hab

private lemma Lsum_eq_sum_vonMangoldt (n : ℕ) :
    Lsum n = ∑ d ∈ Icc 1 n, ((n / d : ℕ) : ℝ) * Λ d := by
  unfold Lsum
  have h1 : (∑ m ∈ Icc 1 n, Real.log (m : ℝ)) =
      ∑ m ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if d ∣ m then Λ d else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    rw [← ArithmeticFunction.vonMangoldt_sum]
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, ne_eq]
    constructor
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, hm0⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hm1
      have hdn : d ≤ n := le_trans (Nat.le_of_dvd hm1 hd) hmn
      exact ⟨⟨hd1, hdn⟩, hd⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.sum_const, card_filter_dvd_Icc n d hd_pos, nsmul_eq_mul]

private lemma Lsum_sub_eq_sum (n k : ℕ) (hk : k ≤ n) :
    Lsum k = ∑ d ∈ Icc 1 n, ((k / d : ℕ) : ℝ) * Λ d := by
  rw [Lsum_eq_sum_vonMangoldt k]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hk) fun d hd hn => ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hd hn
  have hdk : k < d := hn hd.1
  rw [Nat.div_eq_of_lt hdk]
  simp

private def c30 (q : ℕ) : ℤ :=
  (q : ℤ) - (q / 2 : ℕ) - (q / 3 : ℕ) - (q / 5 : ℕ) + (q / 30 : ℕ)

private lemma c30_bounds (q : ℕ) : 0 ≤ c30 q ∧ c30 q ≤ 1 := by
  unfold c30; omega

private lemma c30_eq_one {q : ℕ} (hq1 : 1 ≤ q) (hq6 : q < 6) : c30 q = 1 := by
  unfold c30; omega

private noncomputable def E30 (n : ℕ) : ℝ :=
  Lsum n - Lsum (n / 2) - Lsum (n / 3) - Lsum (n / 5) + Lsum (n / 30)

private lemma E30_le_psi (n : ℕ) : E30 n ≤ ψ (n : ℝ) := by
  unfold E30
  rw [Lsum_sub_eq_sum n n le_rfl, Lsum_sub_eq_sum n (n / 2) (Nat.div_le_self n 2),
    Lsum_sub_eq_sum n (n / 3) (Nat.div_le_self n 3),
    Lsum_sub_eq_sum n (n / 5) (Nat.div_le_self n 5),
    Lsum_sub_eq_sum n (n / 30) (Nat.div_le_self n 30)]
  have hsum : (∑ d ∈ Icc 1 n, ((n / d : ℕ) : ℝ) * Λ d) -
      (∑ d ∈ Icc 1 n, (((n / 2) / d : ℕ) : ℝ) * Λ d) -
      (∑ d ∈ Icc 1 n, (((n / 3) / d : ℕ) : ℝ) * Λ d) -
      (∑ d ∈ Icc 1 n, (((n / 5) / d : ℕ) : ℝ) * Λ d) +
      (∑ d ∈ Icc 1 n, (((n / 30) / d : ℕ) : ℝ) * Λ d) =
      ∑ d ∈ Icc 1 n, ((c30 (n / d) : ℤ) : ℝ) * Λ d := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h2 : (n / 2) / d = (n / d) / 2 := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 d, ← Nat.div_div_eq_div_mul]
    have h3 : (n / 3) / d = (n / d) / 3 := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 3 d, ← Nat.div_div_eq_div_mul]
    have h5 : (n / 5) / d = (n / d) / 5 := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 5 d, ← Nat.div_div_eq_div_mul]
    have h30 : (n / 30) / d = (n / d) / 30 := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 30 d, ← Nat.div_div_eq_div_mul]
    rw [h2, h3, h5, h30]
    simp only [c30, Int.cast_sub, Int.cast_add, Int.cast_natCast]
    ring
  rw [hsum, Chebyshev.psi, Nat.floor_natCast]
  calc ∑ d ∈ Icc 1 n, ((c30 (n / d) : ℤ) : ℝ) * Λ d
      ≤ ∑ d ∈ Icc 1 n, Λ d := by
        refine Finset.sum_le_sum fun d _ => ?_
        have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
        have hc : ((c30 (n / d) : ℤ) : ℝ) ≤ 1 := by
          exact_mod_cast (c30_bounds (n / d)).2
        nlinarith
    _ = ∑ d ∈ Ioc 0 n, Λ d := by
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d; simp [Nat.succ_le_iff]

private lemma psi_sub_le_E30 (n : ℕ) : ψ (n : ℝ) - ψ ((n / 6 : ℕ) : ℝ) ≤ E30 n := by
  unfold E30
  rw [Lsum_sub_eq_sum n n le_rfl, Lsum_sub_eq_sum n (n / 2) (Nat.div_le_self n 2),
    Lsum_sub_eq_sum n (n / 3) (Nat.div_le_self n 3),
    Lsum_sub_eq_sum n (n / 5) (Nat.div_le_self n 5),
    Lsum_sub_eq_sum n (n / 30) (Nat.div_le_self n 30)]
  have hsum : (∑ d ∈ Icc 1 n, ((n / d : ℕ) : ℝ) * Λ d) -
      (∑ d ∈ Icc 1 n, (((n / 2) / d : ℕ) : ℝ) * Λ d) -
      (∑ d ∈ Icc 1 n, (((n / 3) / d : ℕ) : ℝ) * Λ d) -
      (∑ d ∈ Icc 1 n, (((n / 5) / d : ℕ) : ℝ) * Λ d) +
      (∑ d ∈ Icc 1 n, (((n / 30) / d : ℕ) : ℝ) * Λ d) =
      ∑ d ∈ Icc 1 n, ((c30 (n / d) : ℤ) : ℝ) * Λ d := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h2 : (n / 2) / d = (n / d) / 2 := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 d, ← Nat.div_div_eq_div_mul]
    have h3 : (n / 3) / d = (n / d) / 3 := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 3 d, ← Nat.div_div_eq_div_mul]
    have h5 : (n / 5) / d = (n / d) / 5 := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 5 d, ← Nat.div_div_eq_div_mul]
    have h30 : (n / 30) / d = (n / d) / 30 := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 30 d, ← Nat.div_div_eq_div_mul]
    rw [h2, h3, h5, h30]
    simp only [c30, Int.cast_sub, Int.cast_add, Int.cast_natCast]
    ring
  rw [hsum, Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast]
  have hsplit : (∑ d ∈ Ioc 0 n, Λ d) - ∑ d ∈ Ioc 0 (n / 6), Λ d =
      ∑ d ∈ Ioc (n / 6) n, Λ d := by
    have hdisj : Disjoint (Ioc 0 (n / 6)) (Ioc (n / 6) n) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => by simp only [mem_Ioc] at hx1 hx2; omega
    have hunion : Ioc 0 (n / 6) ∪ Ioc (n / 6) n = Ioc 0 n := by
      ext x; simp only [mem_union, mem_Ioc]; omega
    have hadd := Finset.sum_union hdisj (f := fun d => Λ d)
    rw [hunion] at hadd
    linarith
  rw [hsplit]
  have hsub : Ioc (n / 6) n ⊆ Icc 1 n := by
    intro d hd
    simp only [mem_Ioc, mem_Icc] at hd ⊢
    exact ⟨by omega, hd.2⟩
  calc ∑ d ∈ Ioc (n / 6) n, Λ d
      = ∑ d ∈ Ioc (n / 6) n, ((c30 (n / d) : ℤ) : ℝ) * Λ d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        simp only [mem_Ioc] at hd
        have hd_pos : 0 < d := by omega
        have hq1 : 1 ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa using hd.2)
        have hq6 : n / d < 6 := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by omega)
        rw [c30_eq_one hq1 hq6]
        simp
    _ ≤ ∑ d ∈ Icc 1 n, ((c30 (n / d) : ℤ) : ℝ) * Λ d := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => ?_
        have hc0 : (0 : ℝ) ≤ c30 (n / d) := by exact_mod_cast (c30_bounds (n / d)).1
        exact mul_nonneg hc0 ArithmeticFunction.vonMangoldt_nonneg

private lemma Lsum_le_integral (n : ℕ) :
    Lsum n ≤ ((n + 1 : ℕ) : ℝ) * Real.log (n + 1 : ℕ) - (n : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Lsum]
  have hstep : ∀ m : ℕ, 1 ≤ m → Real.log (m : ℝ) ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.log t := by
    intro m hm
    have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hint : IntervalIntegrable Real.log MeasureTheory.volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hle] at ht
      have hpos : 0 < t := by linarith [ht.1, show (1 : ℝ) ≤ m by exact_mod_cast hm]
      exact Real.continuousAt_log hpos.ne'
    calc Real.log (m : ℝ)
        = ∫ _t in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.log (m : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      _ ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.log t := by
          refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun t ht => ?_
          exact Real.log_le_log (by exact_mod_cast hm) ht.1
  have hsum_int : (∑ m ∈ Icc 1 n, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.log t) =
      ∫ t in (1 : ℝ)..((n + 1 : ℕ) : ℝ), Real.log t := by
    induction n with
    | zero => simp at hn
    | succ k ih =>
      rcases k.eq_zero_or_pos with rfl | hk
      · rw [Finset.Icc_self, Finset.sum_singleton]; simp only [zero_add, Nat.cast_one]
      · have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
          ext m; simp only [mem_insert, mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih hk, add_comm]
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
        have hk2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
        refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
        · refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
          rw [Set.uIcc_of_le hk1] at ht
          have hpos : 0 < t := by linarith [ht.1]
          exact Real.continuousAt_log hpos.ne'
        · refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
          rw [Set.uIcc_of_le hk2] at ht
          have hpos : 0 < t := by linarith [ht.1, hk1]
          exact Real.continuousAt_log hpos.ne'
  calc Lsum n
      ≤ ∑ m ∈ Icc 1 n, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.log t :=
        Finset.sum_le_sum fun m hm => hstep m (Finset.mem_Icc.mp hm).1
    _ = ∫ t in (1 : ℝ)..((n + 1 : ℕ) : ℝ), Real.log t := hsum_int
    _ = ((n + 1 : ℕ) : ℝ) * Real.log (n + 1 : ℕ) - (n : ℝ) := by
        rw [_root_.integral_log, Real.log_one]
        push_cast
        ring

private lemma integral_le_Lsum {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ Lsum n := by
  have hstep : ∀ m : ℕ, 2 ≤ m → ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), Real.log t ≤ Real.log (m : ℝ) := by
    intro m hm
    have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
    have hint : IntervalIntegrable Real.log MeasureTheory.volume ((m - 1 : ℕ) : ℝ) (m : ℝ) := by
      refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hle] at ht
      have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
      have hpos : 0 < t := by linarith [ht.1, hm1]
      exact Real.continuousAt_log hpos.ne'
    have hsub : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast; ring
    calc ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), Real.log t
        ≤ ∫ _t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), Real.log (m : ℝ) := by
          refine intervalIntegral.integral_mono_on hle hint intervalIntegrable_const fun t ht => ?_
          have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
          have ht_pos : 0 < t := by linarith [ht.1, hm1]
          exact Real.log_le_log ht_pos ht.2
      _ = Real.log (m : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hsub, one_mul]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [Lsum]
  have hsum_int : (∑ m ∈ Icc 2 n, ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), Real.log t) =
      ∫ t in (1 : ℝ)..(n : ℝ), Real.log t := by
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (by omega : 1 ≤ k) with hk1 | hk2
      · subst hk1; rw [Finset.Icc_self, Finset.sum_singleton]; simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat]
      · have hsplit : Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) := by
          ext m; simp only [mem_insert, mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih (by omega) hk2, add_comm]
        have hksub : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by simp
        rw [hksub]
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have hk_le1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
        · refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
          rw [Set.uIcc_of_le hk_ge1] at ht
          have hpos : 0 < t := by linarith [ht.1]
          exact Real.continuousAt_log hpos.ne'
        · refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
          rw [Set.uIcc_of_le hk_le1] at ht
          have hpos : 0 < t := by linarith [ht.1, hk_ge1]
          exact Real.continuousAt_log hpos.ne'
  have hL_split : Lsum n = ∑ m ∈ Icc 2 n, Real.log (m : ℝ) := by
    unfold Lsum
    have : Icc 1 n = insert 1 (Icc 2 n) := by ext m; simp only [mem_insert, mem_Icc]; omega
    rw [this, Finset.sum_insert (by simp)]
    simp
  rw [hL_split]
  calc (n : ℝ) * Real.log n - n + 1
      = ∫ t in (1 : ℝ)..(n : ℝ), Real.log t := by rw [_root_.integral_log]; simp
    _ = ∑ m ∈ Icc 2 n, ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), Real.log t := hsum_int.symm
    _ ≤ ∑ m ∈ Icc 2 n, Real.log (m : ℝ) :=
        Finset.sum_le_sum fun m hm => hstep m (Finset.mem_Icc.mp hm).1

private lemma Lsum_approx (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    |Lsum (n / k) - (((n : ℝ) / k) * Real.log ((n : ℝ) / k) - (n : ℝ) / k)| ≤
      2 * Real.log (n : ℝ) + 5 := by
  set m := n / k
  have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_le : (m : ℝ) ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast Nat.div_mul_le_self n k
  have hm_gt : (n : ℝ) / k - 1 ≤ m := by
    have hlt : n < (m + 1) * k := by
      have hdm := Nat.div_add_mod n k
      have hmod := Nat.mod_lt n (by omega : 0 < k)
      change k * m + n % k = n at hdm
      nlinarith
    have hr : (n : ℝ) < ((m : ℝ) + 1) * k := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]
    linarith
  have hm_le_n : (m : ℝ) ≤ n := le_trans hm_le (div_le_self hn_pos.le (by exact_mod_cast hk))
  have hm1_le_n1 : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  have hlog_n : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_nk : 0 ≤ Real.log ((n : ℝ) / k) := Real.log_nonneg (by linarith)
  have hlog_nk_le : Real.log ((n : ℝ) / k) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (div_pos hn_pos hk_pos) (div_le_self hn_pos.le (by exact_mod_cast hk))
  have hlog_n1_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 := by
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsub := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hsub
    have hdiv_le : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 ≤ 1 := by
      rw [div_sub_one hn_pos.ne', show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring,
        div_le_one hn_pos]
      exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hm1_log_le : ((m + 1 : ℕ) : ℝ) * Real.log (m + 1 : ℕ) - (m : ℝ) * Real.log m ≤
      Real.log (n : ℝ) + 2 := by
    have h1 : Real.log (m + 1 : ℕ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hsub := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hsub
      have heq : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
        push_cast; field_simp; ring
      linarith
    have h2 : (m : ℝ) * (Real.log (m + 1 : ℕ) - Real.log (m : ℝ)) ≤ 1 := by
      calc (m : ℝ) * (Real.log (m + 1 : ℕ) - Real.log (m : ℝ))
          ≤ (m : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left h1 hm_pos.le
        _ = 1 := by field_simp
    have h3 : Real.log (m + 1 : ℕ) ≤ Real.log (n : ℝ) + 1 :=
      le_trans (Real.log_le_log (by positivity) hm1_le_n1) hlog_n1_le
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hid : ((m + 1 : ℕ) : ℝ) * Real.log (m + 1 : ℕ) - (m : ℝ) * Real.log m =
        (m : ℝ) * (Real.log (m + 1 : ℕ) - Real.log (m : ℝ)) + Real.log (m + 1 : ℕ) := by
      rw [hcast]; ring
    rw [hid]
    linarith
  have hnk_diff : 0 ≤ ((n : ℝ) / k) * Real.log ((n : ℝ) / k) - (m : ℝ) * Real.log m ∧
      ((n : ℝ) / k) * Real.log ((n : ℝ) / k) - (m : ℝ) * Real.log m ≤ Real.log (n : ℝ) + 1 := by
    have hle_log : Real.log (m : ℝ) ≤ Real.log ((n : ℝ) / k) := Real.log_le_log hm_pos hm_le
    have hnonneg : 0 ≤ ((n : ℝ) / k) * Real.log ((n : ℝ) / k) - (m : ℝ) * Real.log m := by
      have hprod : (m : ℝ) * Real.log m ≤ ((n : ℝ) / k) * Real.log ((n : ℝ) / k) :=
        mul_le_mul hm_le hle_log (Real.log_nonneg hm_real) (by positivity)
      linarith
    have hdiff_log : Real.log ((n : ℝ) / k) - Real.log (m : ℝ) ≤ ((n : ℝ) / k - m) / m := by
      have hsub := Real.log_le_sub_one_of_pos (div_pos (div_pos hn_pos hk_pos) hm_pos)
      rw [Real.log_div (div_pos hn_pos hk_pos).ne' hm_pos.ne'] at hsub
      have heq : (n : ℝ) / k / m - 1 = ((n : ℝ) / k - m) / m := by
        field_simp
      linarith
    have hmul_log : (m : ℝ) * (Real.log ((n : ℝ) / k) - Real.log (m : ℝ)) ≤ 1 := by
      calc (m : ℝ) * (Real.log ((n : ℝ) / k) - Real.log (m : ℝ))
          ≤ (m : ℝ) * (((n : ℝ) / k - m) / m) := mul_le_mul_of_nonneg_left hdiff_log hm_pos.le
        _ = (n : ℝ) / k - m := by field_simp
        _ ≤ 1 := by linarith
    refine ⟨hnonneg, ?_⟩
    have hid : ((n : ℝ) / k) * Real.log ((n : ℝ) / k) - (m : ℝ) * Real.log m =
        ((n : ℝ) / k - m) * Real.log ((n : ℝ) / k) + (m : ℝ) * (Real.log ((n : ℝ) / k) - Real.log (m : ℝ)) := by ring
    rw [hid]
    nlinarith
  have hlo := integral_le_Lsum hm1
  have hhi := Lsum_le_integral m
  rw [abs_le]
  constructor <;> linarith

private noncomputable def A30 : ℝ :=
  (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5) / 30

private lemma E30_approx (n : ℕ) (hn : 60 ≤ n) :
    |E30 n - A30 * n| ≤ 10 * Real.log (n : ℝ) + 25 := by
  have h1 := Lsum_approx n 1 (by decide) (by omega)
  have h2 := Lsum_approx n 2 (by decide) (by omega)
  have h3 := Lsum_approx n 3 (by decide) (by omega)
  have h5 := Lsum_approx n 5 (by decide) (by omega)
  have h30 := Lsum_approx n 30 (by decide) (by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmain : (((n : ℝ) / (1 : ℕ)) * Real.log ((n : ℝ) / (1 : ℕ)) - (n : ℝ) / (1 : ℕ)) -
      (((n : ℝ) / (2 : ℕ)) * Real.log ((n : ℝ) / (2 : ℕ)) - (n : ℝ) / (2 : ℕ)) -
      (((n : ℝ) / (3 : ℕ)) * Real.log ((n : ℝ) / (3 : ℕ)) - (n : ℝ) / (3 : ℕ)) -
      (((n : ℝ) / (5 : ℕ)) * Real.log ((n : ℝ) / (5 : ℕ)) - (n : ℝ) / (5 : ℕ)) +
      (((n : ℝ) / (30 : ℕ)) * Real.log ((n : ℝ) / (30 : ℕ)) - (n : ℝ) / (30 : ℕ)) = A30 * n := by
    push_cast
    rw [div_one, Real.log_div hn_pos.ne' (by norm_num), Real.log_div hn_pos.ne' (by norm_num),
      Real.log_div hn_pos.ne' (by norm_num), Real.log_div hn_pos.ne' (by norm_num)]
    have hlog30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
      have h30eq : (30 : ℝ) = 2 * 3 * 5 := by norm_num
      rw [h30eq, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    rw [hlog30]
    unfold A30
    ring
  unfold E30
  have hnat1 : n / 1 = n := Nat.div_one n
  rw [hnat1] at h1
  rw [← hmain]
  have hid : (Lsum n - Lsum (n / 2) - Lsum (n / 3) - Lsum (n / 5) + Lsum (n / 30)) -
      (((n : ℝ) / (1 : ℕ) * Real.log ((n : ℝ) / (1 : ℕ)) - (n : ℝ) / (1 : ℕ)) -
      ((n : ℝ) / (2 : ℕ) * Real.log ((n : ℝ) / (2 : ℕ)) - (n : ℝ) / (2 : ℕ)) -
      ((n : ℝ) / (3 : ℕ) * Real.log ((n : ℝ) / (3 : ℕ)) - (n : ℝ) / (3 : ℕ)) -
      ((n : ℝ) / (5 : ℕ) * Real.log ((n : ℝ) / (5 : ℕ)) - (n : ℝ) / (5 : ℕ)) +
      ((n : ℝ) / (30 : ℕ) * Real.log ((n : ℝ) / (30 : ℕ)) - (n : ℝ) / (30 : ℕ))) =
      (Lsum n - ((n : ℝ) * Real.log n - n)) -
      (Lsum (n / 2) - ((n : ℝ) / 2 * Real.log ((n : ℝ) / 2) - (n : ℝ) / 2)) -
      (Lsum (n / 3) - ((n : ℝ) / 3 * Real.log ((n : ℝ) / 3) - (n : ℝ) / 3)) -
      (Lsum (n / 5) - ((n : ℝ) / 5 * Real.log ((n : ℝ) / 5) - (n : ℝ) / 5)) +
      (Lsum (n / 30) - ((n : ℝ) / 30 * Real.log ((n : ℝ) / 30) - (n : ℝ) / 30)) := by
    push_cast; simp only [div_one]; ring
  rw [hid]
  rw [abs_le] at h1 h2 h3 h5 h30 ⊢
  push_cast at h1 h2 h3 h5 h30
  constructor <;> linarith

private lemma A30_bounds : (0.9178 : ℝ) < A30 ∧ A30 < 0.9227 := by
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl3_lo : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hl3_hi : Real.log 3 < 1.0986122888 := Real.log_three_lt_d9
  have hl5_lo : (3 * Real.log 2 + Real.log 3) / 2 < Real.log 5 := by
    have hpow : Real.log (2 ^ 3 * 3 : ℝ) < Real.log (5 ^ 2 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith
  have hl5_hi : Real.log 5 < 7 * Real.log 2 / 3 := by
    have hpow : Real.log (5 ^ 3 : ℝ) < Real.log (2 ^ 7 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith
  unfold A30
  constructor <;> linarith

theorem OMA.solution : OMA.R_oeis_a235923_R1_H2_R1.H1 := by
  have hpi_ub : ∀ᶠ x : ℝ in atTop, (π ⌊x⌋₊ : ℝ) * Real.log x ≤ ψ x + (1 / 100 : ℝ) * x := by
    have hdiv_o : (fun x : ℝ => x / Real.log x ^ 2) =o[atTop] (fun x : ℝ => x / Real.log x) := by
      refine Asymptotics.isLittleO_iff_tendsto' ?_ |>.mpr ?_
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        intro heq
        have hpos : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos hx)
        linarith
      · have h_inv : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (nhds 0) :=
          tendsto_log_atTop.inv_tendsto_atTop
        refine Tendsto.congr' ?_ h_inv
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        have hne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
        have hx0 : x ≠ 0 := by linarith
        field_simp
    have hbigO := Chebyshev.primeCounting_sub_theta_div_log_isBigO.trans_isLittleO hdiv_o
    have hbd := hbigO.bound (by norm_num : (0 : ℝ) < 1 / 100)
    filter_upwards [eventually_gt_atTop (1 : ℝ), hbd] with x hx hxb
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hlog_pos.le)] at hxb
    have hle := (abs_le.mp hxb).2
    have hmul := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mp hle) hlog_pos.le
    rw [add_mul, div_mul_cancel₀ _ hlog_pos.ne', mul_assoc, div_mul_cancel₀ _ hlog_pos.ne'] at hmul
    linarith [hmul, Chebyshev.theta_le_psi x]
  have hlog_div : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (1.01 : ℝ) * Real.log ((n / 2 : ℕ) : ℝ) := by
    have hlog_tend : Tendsto (fun n : ℕ => Real.log ((n / 2 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_log_atTop.comp ?_
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨2 * Nat.ceil (max b 0) + 2, fun n hn => ?_⟩
      have : (Nat.ceil (max b 0) : ℝ) ≤ (n / 2 : ℕ) := by
        exact_mod_cast (by omega : Nat.ceil (max b 0) ≤ n / 2)
      exact le_trans (le_trans (le_max_left b 0) (Nat.le_ceil _)) this
    filter_upwards [eventually_ge_atTop (6 : ℕ), hlog_tend.eventually_ge_atTop (300 * Real.log 3)] with n hn hbig
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn2_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
    have h3le : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * (n / 2))
    have hdiff : Real.log (n : ℝ) - Real.log ((n / 2 : ℕ) : ℝ) ≤ Real.log 3 := by
      rw [← Real.log_div hn_pos.ne' hn2_pos.ne']
      exact Real.log_le_log (div_pos hn_pos hn2_pos) ((div_le_iff₀ hn2_pos).mpr h3le)
    have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    linarith
  have hsqrt_o : ∀ᶠ n : ℕ in atTop, (10 * Real.log (n : ℝ) + 25 + 2 * Real.sqrt n * Real.log n : ℝ) ≤
      (1 / 100 : ℝ) * n := by
    have ht1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have ht2 : Tendsto (fun x : ℝ => Real.sqrt x * Real.log x / x) atTop (nhds 0) := by
      have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
        isLittleO_log_rpow_atTop (by norm_num)
      have hlim := hlo.tendsto_div_nhds_zero
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.sqrt_eq_rpow]
      have hx1 : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
        rw [← Real.rpow_add hx]; norm_num
      have hxne : x ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
      calc Real.log x / x ^ (1 / 2 : ℝ)
          = (x ^ (1 / 2 : ℝ) * Real.log x) / (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by
            rw [mul_div_mul_left _ _ hxne]
        _ = x ^ (1 / 2 : ℝ) * Real.log x / x := by rw [hx1]
    have hsum : Tendsto (fun n : ℕ =>
        (10 * Real.log (n : ℝ) + 25 + 2 * Real.sqrt n * Real.log n) / (n : ℝ)) atTop (nhds 0) := by
      have hc : Tendsto (fun x : ℝ =>
          10 * (Real.log x / x) + 25 * x⁻¹ + 2 * (Real.sqrt x * Real.log x / x)) atTop (nhds 0) := by
        have h0 : (0 : ℝ) = 10 * 0 + 25 * 0 + 2 * 0 := by ring
        rw [h0]
        exact ((tendsto_const_nhds.mul ht1).add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).add
          (tendsto_const_nhds.mul ht2)
      refine (hc.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      dsimp only [Function.comp_apply]
      field_simp
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      hsum.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))] with n hn hlt
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact (div_lt_iff₀ hn_pos).mp hlt |>.le
  have hpi_half_ev : ∀ᶠ n : ℕ in atTop,
      ((π (n / 2) : ℝ) * Real.log ((n / 2 : ℕ) : ℝ)) ≤ ψ ((n / 2 : ℕ) : ℝ) + (1 / 100 : ℝ) * ((n / 2 : ℕ) : ℝ) := by
    have hnat : Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨2 * Nat.ceil (max b 0) + 2, fun n hn => ?_⟩
      exact le_trans (le_trans (le_max_left b 0) (Nat.le_ceil _))
        (by exact_mod_cast (by omega : Nat.ceil (max b 0) ≤ n / 2))
    filter_upwards [hnat.eventually hpi_ub] with n hn
    simpa [Nat.floor_natCast] using hn
  filter_upwards [eventually_ge_atTop (120 : ℕ), hlog_div, hsqrt_o, hpi_half_ev] with n hn hlogd hsq hhalf
  have hA := A30_bounds
  have hl2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl4_hi : Real.log 4 < 1.3863 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hE_n := E30_approx n (by omega)
  have hψ_n_ge : A30 * n - (10 * Real.log (n : ℝ) + 25) ≤ ψ (n : ℝ) := by
    have h1 := E30_le_psi n
    have h2 := (abs_le.mp hE_n).1
    linarith
  have hπ_n_ge : A30 * n - (10 * Real.log (n : ℝ) + 25) ≤ (π n : ℝ) * Real.log (n : ℝ) :=
    le_trans hψ_n_ge (Chebyshev.psi_le_primeCounting_mul_log n)
  have hE_n2 := E30_approx (n / 2) (by omega)
  have hψ_n2_sub := psi_sub_le_E30 (n / 2)
  have hdiv6 : (n / 2) / 6 = n / 12 := by
    rw [Nat.div_div_eq_div_mul]
  rw [hdiv6] at hψ_n2_sub
  have hn12_ge1 : (1 : ℝ) ≤ ((n / 12 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 12)
  have hψ_n12 := Chebyshev.psi_le (x := ((n / 12 : ℕ) : ℝ)) hn12_ge1
  have hn2_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 2
  have hn12_le : ((n / 12 : ℕ) : ℝ) ≤ (n : ℝ) / 12 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 12
  have hlog_n2_le : Real.log ((n / 2 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n / 2)) (by linarith)
  have hlog_n12_le : Real.log ((n / 12 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsqrt_n12_le : Real.sqrt ((n / 12 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hlog_n12_nonneg : 0 ≤ Real.log ((n / 12 : ℕ) : ℝ) := Real.log_nonneg hn12_ge1
  have hψ_n2_le : ψ ((n / 2 : ℕ) : ℝ) ≤
      (A30 / 2 + Real.log 4 / 12) * n + (10 * Real.log (n : ℝ) + 25 + 2 * Real.sqrt n * Real.log n) := by
    have hE2 := (abs_le.mp hE_n2).2
    have hmul_A : A30 * ((n / 2 : ℕ) : ℝ) ≤ A30 * ((n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hn2_le (by linarith)
    have hmul_l4 : Real.log 4 * ((n / 12 : ℕ) : ℝ) ≤ Real.log 4 * ((n : ℝ) / 12) :=
      mul_le_mul_of_nonneg_left hn12_le (Real.log_nonneg (by norm_num))
    have hmul_sq : 2 * Real.sqrt ((n / 12 : ℕ) : ℝ) * Real.log ((n / 12 : ℕ) : ℝ) ≤
        2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
      gcongr
    linarith
  have hπ_n2_log : (π (n / 2) : ℝ) * Real.log (n : ℝ) ≤
      (1.01 : ℝ) * ((A30 / 2 + Real.log 4 / 12) * n + (1 / 100 : ℝ) * n + (1 / 100 : ℝ) * (n / 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hlogd (Nat.cast_nonneg (π (n / 2)))
    have h1 : ((π (n / 2) : ℝ) * Real.log ((n / 2 : ℕ) : ℝ)) ≤
        (A30 / 2 + Real.log 4 / 12) * n + (1 / 100 : ℝ) * n + (1 / 100 : ℝ) * (n / 2) := by
      linarith
    calc (π (n / 2) : ℝ) * Real.log (n : ℝ)
        ≤ (1.01 : ℝ) * ((π (n / 2) : ℝ) * Real.log ((n / 2 : ℕ) : ℝ)) := by
          linarith only [hmul]
      _ ≤ (1.01 : ℝ) * ((A30 / 2 + Real.log 4 / 12) * n + (1 / 100 : ℝ) * n + (1 / 100 : ℝ) * (n / 2)) := by
          gcongr
  have hπ_n_low : (0.9078 : ℝ) * n ≤ (π n : ℝ) * Real.log (n : ℝ) := by
    have hAn : (0.9178 : ℝ) * n ≤ A30 * n := mul_le_mul_of_nonneg_right hA.1.le hn_pos.le
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := le_trans (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n / 2))) hlog_n2_le
    have : 10 * Real.log (n : ℝ) + 25 ≤ 10 * Real.log (n : ℝ) + 25 + 2 * Real.sqrt n * Real.log n := by
      have : 0 ≤ Real.sqrt n * Real.log n := mul_nonneg (Real.sqrt_nonneg _) hlog_nn
      linarith
    linarith
  have hπ_n2_high : 4 * ((π (n / 2) : ℝ) * Real.log (n : ℝ)) ≤ 3 * ((π n : ℝ) * Real.log (n : ℝ)) := by
    have hcoeff : (A30 / 2 + Real.log 4 / 12) * n ≤ (0.9227 / 2 + 1.3863 / 12) * n := by
      have hc : A30 / 2 + Real.log 4 / 12 ≤ 0.9227 / 2 + 1.3863 / 12 := by linarith [hA.2, hl4_hi]
      exact mul_le_mul_of_nonneg_right hc hn_pos.le
    linarith [hπ_n2_log, hπ_n_low, hcoeff]
  have hreal : 4 * (π (n / 2) : ℝ) ≤ 3 * (π n : ℝ) := by
    nlinarith [hπ_n2_high, hlog_pos]
  have hnat : 4 * π (n / 2) ≤ 3 * π n := by exact_mod_cast hreal
  have hmono : π (n / 2) ≤ π n := Nat.monotone_primeCounting (Nat.div_le_self n 2)
  omega
