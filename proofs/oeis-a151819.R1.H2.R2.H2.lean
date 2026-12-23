import OMAReductions.R_oeis_a151819_R1_H2_R2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

-- Step oeis-a151819.R1.H2.R2.H2: hypothesis H2 of reduction oeis-a151819.R1.H2.R2
-- Credit: @zepedroc
-- H2 := ∀ t : ℕ, 4096 ≤ t →   3*(t : ℝ)/(5*Real.log t) < (((Nat.primesLE (2*t) \ Nat.primesLE t).card : ℕ) : ℝ)

/-! Chebyshev's 1852 argument, with explicit constants.

With `S m = log (30m)! - log (15m)! - log (10m)! - log (6m)! + log m!` one has
`S m = ∑ Λ(d) G(30m/d)` where `0 ≤ G ≤ 1` and `G = 1` on `[1,5]`, hence
`ψ(30m) - ψ(5m) ≤ S m ≤ ψ(30m)`. Stirling's formula (Mathlib's `stirlingSeq` lies in
`[√π, e/√2]`) gives `K m - (log m)/2 - 3 ≤ S m ≤ K m` with
`K = 14 log 2 + 9 log 3 + 5 log 5`. An induction turns the first inequality into
`ψ(30m) ≤ (6/5) K m + 16 log (m-1) + 55`. With `ψ - θ ≤ 3 (log 4 + 4) √x` this yields
`θ(2t) - θ(t) > (3/5)(18/17) t` for `t ≥ 2^17`, which is enough since each prime in
`(t, 2t]` contributes at most `log (2t) ≤ (18/17) log t`.

The range `4096 ≤ t < 2^17` is checked in the kernel: for `a ≤ t ≤ b` the primes in
`(b, 2a]` are counted with the test `gcd(n, 519!) = 1`. -/

namespace A151819

/-- `log N! = ∑ Λ(d) ⌊N/d⌋`. -/
lemma log_factorial_eq (N : ℕ) :
    Real.log (N.factorial : ℝ)
      = ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih,
      ← ArithmeticFunction.vonMangoldt_sum]
    have h1 : ∑ d ∈ Finset.Ioc 0 (N+1),
          ArithmeticFunction.vonMangoldt d * (((N+1) / d : ℕ) : ℝ)
        = ∑ d ∈ Finset.Ioc 0 (N+1), (ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ)
            + if d ∣ N+1 then ArithmeticFunction.vonMangoldt d else 0) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Nat.succ_div]
      split_ifs <;> simp [mul_add]
    rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, add_comm]
    congr 1
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N)]
    simp [Nat.div_eq_of_lt]

lemma log_factorial_eq' {N M : ℕ} (h : N ≤ M) :
    Real.log (N.factorial : ℝ)
      = ∑ d ∈ Finset.Ioc 0 M, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  rw [log_factorial_eq]
  apply Finset.sum_subset (Finset.Ioc_subset_Ioc_right h)
  intro d hd hnd
  have hlt : N < d := by
    simp only [Finset.mem_Ioc] at hd hnd
    omega
  simp [Nat.div_eq_of_lt hlt]

lemma G_bounds (k : ℕ) :
    k/2 + k/3 + k/5 ≤ k + k/30 ∧ k + k/30 ≤ k/2 + k/3 + k/5 + 1 := by omega

lemma G_one (k : ℕ) (h1 : 1 ≤ k) (h5 : k ≤ 5) : k + k/30 = k/2 + k/3 + k/5 + 1 := by omega

/-- Chebyshev's combination of logarithms of factorials. -/
noncomputable def S (m : ℕ) : ℝ :=
  Real.log ((30*m).factorial : ℝ) - Real.log ((15*m).factorial : ℝ)
    - Real.log ((10*m).factorial : ℝ) - Real.log ((6*m).factorial : ℝ)
    + Real.log (m.factorial : ℝ)

/-- The weight attached to `Λ d`. -/
noncomputable def G (k : ℕ) : ℝ :=
  (k : ℝ) - ((k/2 : ℕ) : ℝ) - ((k/3 : ℕ) : ℝ) - ((k/5 : ℕ) : ℝ) + ((k/30 : ℕ) : ℝ)

lemma G_nonneg (k : ℕ) : 0 ≤ G k := by
  have h := (G_bounds k).1
  have h' : ((k/2 + k/3 + k/5 : ℕ) : ℝ) ≤ ((k + k/30 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  unfold G
  linarith

lemma G_le_one (k : ℕ) : G k ≤ 1 := by
  have h := (G_bounds k).2
  have h' : ((k + k/30 : ℕ) : ℝ) ≤ ((k/2 + k/3 + k/5 + 1 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  unfold G
  linarith

lemma G_eq_one (k : ℕ) (h1 : 1 ≤ k) (h5 : k ≤ 5) : G k = 1 := by
  have h := G_one k h1 h5
  have h' : ((k + k/30 : ℕ) : ℝ) = ((k/2 + k/3 + k/5 + 1 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  unfold G
  linarith

lemma S_eq (m : ℕ) :
    S m = ∑ d ∈ Finset.Ioc 0 (30*m), ArithmeticFunction.vonMangoldt d * G (30*m/d) := by
  unfold S
  rw [log_factorial_eq' (le_refl (30*m)), log_factorial_eq' (show 15*m ≤ 30*m by omega),
    log_factorial_eq' (show 10*m ≤ 30*m by omega), log_factorial_eq' (show 6*m ≤ 30*m by omega),
    log_factorial_eq' (show m ≤ 30*m by omega), ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  have e2 : 15*m/d = 30*m/d/2 := by
    rw [Nat.div_div_eq_div_mul, show 30*m = 15*m*2 by ring, Nat.mul_div_mul_right _ _ (by norm_num)]
  have e3 : 10*m/d = 30*m/d/3 := by
    rw [Nat.div_div_eq_div_mul, show 30*m = 10*m*3 by ring, Nat.mul_div_mul_right _ _ (by norm_num)]
  have e5 : 6*m/d = 30*m/d/5 := by
    rw [Nat.div_div_eq_div_mul, show 30*m = 6*m*5 by ring, Nat.mul_div_mul_right _ _ (by norm_num)]
  have e30 : m/d = 30*m/d/30 := by
    rw [Nat.div_div_eq_div_mul, show 30*m = m*30 by ring, Nat.mul_div_mul_right _ _ (by norm_num)]
  rw [e2, e3, e5, e30]
  unfold G
  ring

lemma psi_nat (N : ℕ) :
    Chebyshev.psi (N : ℝ) = ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d := by
  rw [Chebyshev.psi, Nat.floor_natCast]

lemma S_le_psi (m : ℕ) : S m ≤ Chebyshev.psi ((30*m : ℕ) : ℝ) := by
  rw [S_eq, psi_nat]
  apply Finset.sum_le_sum
  intro d _
  calc ArithmeticFunction.vonMangoldt d * G (30*m/d)
      ≤ ArithmeticFunction.vonMangoldt d * 1 :=
        mul_le_mul_of_nonneg_left (G_le_one _) ArithmeticFunction.vonMangoldt_nonneg
    _ = ArithmeticFunction.vonMangoldt d := mul_one _

lemma psi_sub_le_S (m : ℕ) :
    Chebyshev.psi ((30*m : ℕ) : ℝ) - Chebyshev.psi ((5*m : ℕ) : ℝ) ≤ S m := by
  rw [S_eq, psi_nat, psi_nat]
  have hsplit := Finset.sum_Ioc_consecutive
    (fun d => ArithmeticFunction.vonMangoldt d) (Nat.zero_le (5*m)) (show 5*m ≤ 30*m by omega)
  have hsplit2 := Finset.sum_Ioc_consecutive
    (fun d => ArithmeticFunction.vonMangoldt d * G (30*m/d)) (Nat.zero_le (5*m))
    (show 5*m ≤ 30*m by omega)
  have h1 : 0 ≤ ∑ d ∈ Finset.Ioc 0 (5*m), ArithmeticFunction.vonMangoldt d * G (30*m/d) :=
    Finset.sum_nonneg (fun d _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (G_nonneg _))
  have h2 : ∑ d ∈ Finset.Ioc (5*m) (30*m), ArithmeticFunction.vonMangoldt d
      = ∑ d ∈ Finset.Ioc (5*m) (30*m), ArithmeticFunction.vonMangoldt d * G (30*m/d) := by
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hd1, hd2⟩ := Finset.mem_Ioc.mp hd
    have hdpos : 0 < d := by omega
    have hk1 : 1 ≤ 30*m/d := (Nat.one_le_div_iff hdpos).mpr hd2
    have hk5 : 30*m/d ≤ 5 := by
      have : 30*m/d < 6 := (Nat.div_lt_iff_lt_mul hdpos).mpr (by omega)
      omega
    rw [G_eq_one _ hk1 hk5, mul_one]
  linarith

/-! ### Stirling -/

lemma stirling_formula {n : ℕ} (hn : n ≠ 0) :
    Real.log (n.factorial : ℝ) = n * Real.log n - n + (1/2) * (Real.log 2 + Real.log n)
      + Real.log (Stirling.stirlingSeq n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h := Stirling.log_stirlingSeq_formula n
  rw [Real.log_div hn' (Real.exp_ne_zero 1), Real.log_exp,
    Real.log_mul (by norm_num) hn'] at h
  linarith

lemma sigma_lower {n : ℕ} (hn : n ≠ 0) :
    (1/2) * Real.log 3 ≤ Real.log (Stirling.stirlingSeq n) := by
  have h := Stirling.sqrt_pi_le_stirlingSeq hn
  have h1 : Real.log (Real.sqrt Real.pi) ≤ Real.log (Stirling.stirlingSeq n) :=
    Real.log_le_log (Real.sqrt_pos.mpr Real.pi_pos) h
  rw [Real.log_sqrt Real.pi_pos.le] at h1
  have h2 : Real.log 3 ≤ Real.log Real.pi :=
    Real.log_le_log (by norm_num) Real.pi_gt_three.le
  linarith

lemma sigma_upper {n : ℕ} (hn : n ≠ 0) :
    Real.log (Stirling.stirlingSeq n) ≤ 1 - (1/2) * Real.log 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : Stirling.stirlingSeq (k+1) ≤ Stirling.stirlingSeq (0+1) :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [zero_add, Stirling.stirlingSeq_one] at h
  have h1 := Real.log_le_log (Stirling.stirlingSeq'_pos k) h
  rw [Real.log_div (Real.exp_ne_zero 1) (by positivity), Real.log_exp,
    Real.log_sqrt (by norm_num)] at h1
  have : k.succ = k + 1 := rfl
  rw [this]
  linarith

/-- `K = 30 A` where `A` is Chebyshev's constant. -/
noncomputable def K : ℝ := 14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5

lemma S_stirling {m : ℕ} (hm : m ≠ 0) :
    S m = K * m - (1/2) * (2 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log m)
      + (Real.log (Stirling.stirlingSeq (30*m)) - Real.log (Stirling.stirlingSeq (15*m))
        - Real.log (Stirling.stirlingSeq (10*m)) - Real.log (Stirling.stirlingSeq (6*m))
        + Real.log (Stirling.stirlingSeq m)) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have h30 : Real.log ((30 : ℝ) * m) = Real.log 2 + Real.log 3 + Real.log 5 + Real.log m := by
    rw [show (30 : ℝ) * m = 2 * 3 * 5 * m by ring, Real.log_mul (by norm_num) hm',
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have h15 : Real.log ((15 : ℝ) * m) = Real.log 3 + Real.log 5 + Real.log m := by
    rw [show (15 : ℝ) * m = 3 * 5 * m by ring, Real.log_mul (by norm_num) hm',
      Real.log_mul (by norm_num) (by norm_num)]
  have h10 : Real.log ((10 : ℝ) * m) = Real.log 2 + Real.log 5 + Real.log m := by
    rw [show (10 : ℝ) * m = 2 * 5 * m by ring, Real.log_mul (by norm_num) hm',
      Real.log_mul (by norm_num) (by norm_num)]
  have h6 : Real.log ((6 : ℝ) * m) = Real.log 2 + Real.log 3 + Real.log m := by
    rw [show (6 : ℝ) * m = 2 * 3 * m by ring, Real.log_mul (by norm_num) hm',
      Real.log_mul (by norm_num) (by norm_num)]
  unfold S K
  rw [stirling_formula (show 30*m ≠ 0 by omega), stirling_formula (show 15*m ≠ 0 by omega),
    stirling_formula (show 10*m ≠ 0 by omega), stirling_formula (show 6*m ≠ 0 by omega),
    stirling_formula hm]
  push_cast
  rw [h30, h15, h10, h6]
  ring

lemma K_lower : (27.6387 : ℝ) ≤ K := by
  unfold K
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

lemma K_upper : K ≤ (27.6389 : ℝ) := by
  unfold K
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

lemma S_le (m : ℕ) : S m ≤ K * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [S]
  have hm0 : m ≠ 0 := by omega
  rw [S_stirling hm0]
  have hlm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have a1 := sigma_upper (show 30*m ≠ 0 by omega)
  have a2 := sigma_lower (show 15*m ≠ 0 by omega)
  have a3 := sigma_lower (show 10*m ≠ 0 by omega)
  have a4 := sigma_lower (show 6*m ≠ 0 by omega)
  have a5 := sigma_upper hm0
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

lemma S_ge {m : ℕ} (hm0 : m ≠ 0) : K * m - (1/2) * Real.log m - 3 ≤ S m := by
  rw [S_stirling hm0]
  have a1 := sigma_lower (show 30*m ≠ 0 by omega)
  have a2 := sigma_upper (show 15*m ≠ 0 by omega)
  have a3 := sigma_upper (show 10*m ≠ 0 by omega)
  have a4 := sigma_upper (show 6*m ≠ 0 by omega)
  have a5 := sigma_lower hm0
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

/-- Chebyshev: `ψ(30m) - ψ(5m) ≤ K m`. -/
lemma psi_step (m : ℕ) :
    Chebyshev.psi ((30*m : ℕ) : ℝ) ≤ K * m + Chebyshev.psi ((5*m : ℕ) : ℝ) := by
  linarith [psi_sub_le_S m, S_le m]

/-- Chebyshev: `ψ(30m) ≥ K m - (log m)/2 - 3`. -/
lemma psi_lower {m : ℕ} (hm0 : m ≠ 0) :
    K * m - (1/2) * Real.log m - 3 ≤ Chebyshev.psi ((30*m : ℕ) : ℝ) :=
  (S_ge hm0).trans (S_le_psi m)

/-! ### The upper bound by induction -/

lemma K_nonneg : 0 ≤ K := by linarith [K_lower]

lemma psi_thirty : Chebyshev.psi ((30*1 : ℕ) : ℝ) ≤ 55 := by
  have h := psi_step 1
  have h5 : Chebyshev.psi ((5*1 : ℕ) : ℝ) ≤ (Real.log 4 + 4) * ((5*1 : ℕ) : ℝ) :=
    Chebyshev.psi_le_const_mul_self (by positivity)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have hKu := K_upper
  push_cast at h h5 ⊢
  rw [hl4] at h5
  linarith [Real.log_two_lt_d9]

lemma psi_upper : ∀ m : ℕ, 2 ≤ m →
    Chebyshev.psi ((30*m : ℕ) : ℝ) ≤ (6/5) * K * m + 16 * Real.log ((m:ℝ) - 1) + 55 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hstep := psi_step m
    have hmono : Chebyshev.psi ((5*m : ℕ) : ℝ) ≤ Chebyshev.psi ((30*((m+5)/6) : ℕ) : ℝ) :=
      Chebyshev.psi_mono (by exact_mod_cast (show 5*m ≤ 30*((m+5)/6) by omega))
    have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hm1 : (0:ℝ) < (m:ℝ) - 1 := by linarith
    have hlog_nonneg : 0 ≤ Real.log ((m:ℝ) - 1) := Real.log_nonneg (by linarith)
    have hK := K_lower
    have hKu := K_upper
    by_cases h7 : 7 ≤ m
    · have hm'2 : 2 ≤ (m+5)/6 := by omega
      have hm'lt : (m+5)/6 < m := by omega
      have hih := ih ((m+5)/6) hm'lt hm'2
      have hc1 : (((m+5)/6 : ℕ) : ℝ) ≤ ((m:ℝ) + 5)/6 := by
        have h6 : 6 * ((m+5)/6) ≤ m + 5 := Nat.mul_div_le (m+5) 6
        have h6' : ((6 * ((m+5)/6) : ℕ) : ℝ) ≤ ((m + 5 : ℕ) : ℝ) := by exact_mod_cast h6
        push_cast at h6'
        linarith
      have hc2 : (2:ℝ) ≤ (((m+5)/6 : ℕ) : ℝ) := by exact_mod_cast hm'2
      have hlog : Real.log ((((m+5)/6 : ℕ) : ℝ) - 1) ≤ Real.log ((m:ℝ) - 1) - Real.log 6 := by
        rw [← Real.log_div hm1.ne' (by norm_num)]
        apply Real.log_le_log (by linarith)
        linarith
      have hl6 : Real.log 6 = Real.log 2 + Real.log 3 := by
        rw [show (6:ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      have hKm : (6/5) * K * (((m+5)/6 : ℕ) : ℝ) ≤ (6/5) * K * (((m:ℝ) + 5)/6) :=
        mul_le_mul_of_nonneg_left hc1 (by linarith)
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
    · have hm' : (m+5)/6 = 1 := by omega
      rw [hm'] at hmono
      have h30 := psi_thirty
      have hKm : 0 ≤ K * m := mul_nonneg (by linarith) (by linarith)
      linarith

lemma psi_upper_nat {N : ℕ} (hN : 30 ≤ N) :
    Chebyshev.psi (N : ℝ) ≤ (K/25) * N + (6/5) * K + 16 * Real.log N + 55 := by
  have hm : 2 ≤ N/30 + 1 := by omega
  have h := psi_upper (N/30 + 1) hm
  have hmono : Chebyshev.psi (N : ℝ) ≤ Chebyshev.psi ((30*(N/30+1) : ℕ) : ℝ) :=
    Chebyshev.psi_mono (by exact_mod_cast (show N ≤ 30*(N/30+1) by omega))
  have hc : ((N/30 : ℕ) : ℝ) ≤ (N:ℝ)/30 := by
    have h6 : 30 * (N/30) ≤ N := Nat.mul_div_le N 30
    have h6' : ((30 * (N/30) : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast h6
    push_cast at h6'
    linarith
  have h1 : (1:ℝ) ≤ ((N/30 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N/30 by omega)
  have hNR : (30:ℝ) ≤ N := by exact_mod_cast hN
  have hlog : Real.log (((N/30 : ℕ) : ℝ) + 1 - 1) ≤ Real.log N := by
    rw [add_sub_cancel_right]
    apply Real.log_le_log (by linarith)
    linarith
  have hKm : (6/5) * K * (((N/30 : ℕ) : ℝ) + 1) ≤ (6/5) * K * ((N:ℝ)/30 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [K_nonneg])
  push_cast at h hmono
  linarith

lemma psi_lower_nat {N : ℕ} (hN : 30 ≤ N) :
    K * (((N:ℝ) - 29)/30) - (1/2) * Real.log N - 3 ≤ Chebyshev.psi (N : ℝ) := by
  have hm : N/30 ≠ 0 := by omega
  have h := psi_lower hm
  have hmono : Chebyshev.psi ((30*(N/30) : ℕ) : ℝ) ≤ Chebyshev.psi (N : ℝ) :=
    Chebyshev.psi_mono (by exact_mod_cast (Nat.mul_div_le N 30))
  have hc : ((N:ℝ) - 29)/30 ≤ ((N/30 : ℕ) : ℝ) := by
    have h6 : N ≤ 30 * (N/30) + 29 := by omega
    have h6' : ((N : ℕ) : ℝ) ≤ ((30 * (N/30) + 29 : ℕ) : ℝ) := by exact_mod_cast h6
    push_cast at h6'
    linarith
  have h1 : (1:ℝ) ≤ ((N/30 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N/30 by omega)
  have hlog : Real.log ((N/30 : ℕ) : ℝ) ≤ Real.log N :=
    Real.log_le_log (by linarith) (by exact_mod_cast Nat.div_le_self N 30)
  have hKm : K * (((N:ℝ) - 29)/30) ≤ K * ((N/30 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hc K_nonneg
  linarith

lemma psi_sub_theta_le_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 3 * (Real.log 4 + 4) * Real.sqrt x := by
  have h := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hx0 : 0 ≤ x := by linarith
  have h2 : Chebyshev.psi (x ^ (2:ℝ)⁻¹) ≤ (Real.log 4 + 4) * x ^ (2:ℝ)⁻¹ :=
    Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx0 _)
  have h3 : Chebyshev.psi (x ^ (3:ℝ)⁻¹) ≤ (Real.log 4 + 4) * x ^ (3:ℝ)⁻¹ :=
    Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx0 _)
  have h5 : Chebyshev.psi (x ^ (5:ℝ)⁻¹) ≤ (Real.log 4 + 4) * x ^ (5:ℝ)⁻¹ :=
    Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx0 _)
  have e3 : x ^ (3:ℝ)⁻¹ ≤ x ^ (2:ℝ)⁻¹ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have e5 : x ^ (5:ℝ)⁻¹ ≤ x ^ (2:ℝ)⁻¹ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have es : Real.sqrt x = x ^ (2:ℝ)⁻¹ := by rw [Real.sqrt_eq_rpow]; norm_num
  have hc : 0 ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
    linarith
  rw [es]
  have m3 := mul_le_mul_of_nonneg_left e3 hc
  have m5 := mul_le_mul_of_nonneg_left e5 hc
  linarith

lemma theta_diff_le_card (t : ℕ) (ht : 1 ≤ t) :
    Chebyshev.theta ((2*t : ℕ) : ℝ) - Chebyshev.theta ((t : ℕ) : ℝ)
      ≤ ((Nat.primesLE (2*t) \ Nat.primesLE t).card : ℝ) * Real.log ((2*t : ℕ) : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  have hsub : Nat.primesLE t ⊆ Nat.primesLE (2*t) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨by omega, hp.2⟩
  rw [← Finset.sum_sdiff hsub]
  have hle : ∑ p ∈ Nat.primesLE (2*t) \ Nat.primesLE t, Real.log (p : ℝ)
      ≤ ((Nat.primesLE (2*t) \ Nat.primesLE t).card : ℝ) * Real.log ((2*t : ℕ) : ℝ) := by
    calc ∑ p ∈ Nat.primesLE (2*t) \ Nat.primesLE t, Real.log (p : ℝ)
        ≤ ∑ _p ∈ Nat.primesLE (2*t) \ Nat.primesLE t, Real.log ((2*t : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hp1, -⟩ := Finset.mem_sdiff.mp hp
          rw [Nat.mem_primesLE] at hp1
          exact Real.log_le_log (by exact_mod_cast hp1.2.pos) (by exact_mod_cast hp1.1)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

lemma large_range (t : ℕ) (ht : 131072 ≤ t) :
    3*(t : ℝ)/(5*Real.log t) < (((Nat.primesLE (2*t) \ Nat.primesLE t).card : ℕ) : ℝ) := by
  have htR : (131072:ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0:ℝ) < t := by linarith
  have h1 := theta_diff_le_card t (by omega)
  have hD := psi_sub_theta_le_sqrt (x := ((2*t : ℕ) : ℝ)) (by push_cast; linarith)
  have hL := psi_lower_nat (N := 2*t) (by omega)
  have hU := psi_upper_nat (N := t) (by omega)
  have hθψ := Chebyshev.theta_le_psi ((t : ℕ) : ℝ)
  have hlog2t : Real.log ((2*t : ℕ) : ℝ) = Real.log 2 + Real.log (t:ℝ) := by
    push_cast
    rw [Real.log_mul (by norm_num) htpos.ne']
  have hLlow : 17 * Real.log 2 ≤ Real.log (t:ℝ) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^17)
      (show (2:ℝ)^17 ≤ t by rw [show (2:ℝ)^17 = 131072 by norm_num]; exact htR)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hLup : Real.log (t:ℝ) ≤ t/131072 - 1 + 17 * Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (t:ℝ)/131072 by positivity)
    rw [Real.log_div htpos.ne' (by norm_num), show (131072:ℝ) = 2^17 by norm_num,
      Real.log_pow] at h
    norm_num at h
    linarith
  have hR0 : 0 ≤ Real.sqrt (2 * (t:ℝ)) := Real.sqrt_nonneg _
  have hR : Real.sqrt (2 * (t:ℝ)) ≤ t/512 + 256 := by
    have hsq : Real.sqrt (2 * (t:ℝ)) ^ 2 = 2*t := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (Real.sqrt (2 * (t:ℝ)) - 512)]
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have hK := K_lower
  have hKu := K_upper
  have p1 : 3 * (Real.log 4 + 4) * Real.sqrt (2 * (t:ℝ)) ≤ 16.2 * ((t:ℝ)/512 + 256) := by
    have hc : 3 * (Real.log 4 + 4) ≤ 16.2 := by rw [hl4]; linarith [Real.log_two_lt_d9]
    have hc0 : 0 ≤ 3 * (Real.log 4 + 4) := by rw [hl4]; linarith [Real.log_two_gt_d9]
    calc 3 * (Real.log 4 + 4) * Real.sqrt (2 * (t:ℝ))
        ≤ 3 * (Real.log 4 + 4) * ((t:ℝ)/512 + 256) := mul_le_mul_of_nonneg_left hR hc0
      _ ≤ 16.2 * ((t:ℝ)/512 + 256) := mul_le_mul_of_nonneg_right hc (by positivity)
  have p2 : 27.6387 * ((2*(t:ℝ) - 29)/30) ≤ K * ((2*(t:ℝ) - 29)/30) :=
    mul_le_mul_of_nonneg_right hK (by linarith)
  have p3 : (K/25) * (t:ℝ) ≤ (27.6389/25) * (t:ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) htpos.le
  rw [hlog2t] at h1 hL
  push_cast at h1 hL hD hU hθψ
  have key : (3/5) * (t:ℝ) * (18/17)
      < ((Nat.primesLE (2*t) \ Nat.primesLE t).card : ℝ) * (Real.log 2 + Real.log (t:ℝ)) := by
    linarith [Real.log_two_lt_d9, Real.log_two_gt_d9]
  have hLpos : 0 < Real.log (t:ℝ) := by linarith [Real.log_two_gt_d9]
  rw [div_lt_iff₀ (by positivity)]
  have hfac : Real.log 2 + Real.log (t:ℝ) ≤ (18/17) * Real.log (t:ℝ) := by linarith
  have hc0 : (0:ℝ) ≤ ((Nat.primesLE (2*t) \ Nat.primesLE t).card : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hfac hc0
  linarith

/-! ### The finite range, by kernel computation

A number `n` with `2 ≤ n < 520 ^ 2` that is coprime to `519!` is prime. -/

/-- The modulus of the primality test. -/
def bigP : ℕ := Nat.factorial 519

/-- Indicator of the primes. -/
def ind (n : ℕ) : ℕ := if n.Prime then 1 else 0

lemma gP_le {n : ℕ} (h2 : 2 ≤ n) (hn : n < 270400) :
    1 - (Nat.gcd n bigP - 1) ≤ ind n := by
  unfold ind
  by_cases hp : n.Prime
  · rw [if_pos hp]
    omega
  · rw [if_neg hp]
    have hg : Nat.gcd n bigP ≠ 1 := by
      intro hg
      have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hp
      have hlt : n.minFac < 520 := by
        by_contra! hge
        have := Nat.pow_le_pow_left hge 2
        omega
      have hd1 : n.minFac ∣ n := Nat.minFac_dvd n
      have hd2 : n.minFac ∣ bigP := Nat.dvd_factorial hmp.pos (by omega)
      have hd := Nat.dvd_gcd hd1 hd2
      rw [hg] at hd
      exact hmp.one_lt.ne' (Nat.dvd_one.mp hd)
    have hpos : 0 < Nat.gcd n bigP := Nat.gcd_pos_of_pos_left _ (by omega)
    omega

/-- The number of primes in `[s, e)`. -/
def cP (s e : ℕ) : ℕ := ∑ n ∈ Finset.Ico s e, ind n

lemma cP_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : cP a c = cP a b + cP b c := by
  unfold cP
  rw [Finset.sum_Ico_consecutive _ hab hbc]

lemma cP_mono {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : cP a b ≤ cP a c := by
  rw [cP_split hab hbc]
  omega

/-- Counts the primes among eight consecutive odd numbers. -/
def leaf (s : ℕ) : ℕ :=
  (1 - (Nat.gcd s bigP - 1)) + (1 - (Nat.gcd (s+2) bigP - 1)) + (1 - (Nat.gcd (s+4) bigP - 1))
  + (1 - (Nat.gcd (s+6) bigP - 1)) + (1 - (Nat.gcd (s+8) bigP - 1))
  + (1 - (Nat.gcd (s+10) bigP - 1)) + (1 - (Nat.gcd (s+12) bigP - 1))
  + (1 - (Nat.gcd (s+14) bigP - 1))

lemma leaf_le {s : ℕ} (h2 : 2 ≤ s) (hs : s + 16 ≤ 270400) : leaf s ≤ cP s (s+16) := by
  have e : cP s (s+16) = ∑ i ∈ Finset.range 16, ind (s+i) := by
    unfold cP
    rw [Finset.sum_Ico_eq_sum_range]
    simp
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  have g0 := gP_le (n := s) h2 (by omega)
  have g2 := gP_le (n := s+2) (by omega) (by omega)
  have g4 := gP_le (n := s+4) (by omega) (by omega)
  have g6 := gP_le (n := s+6) (by omega) (by omega)
  have g8 := gP_le (n := s+8) (by omega) (by omega)
  have g10 := gP_le (n := s+10) (by omega) (by omega)
  have g12 := gP_le (n := s+12) (by omega) (by omega)
  have g14 := gP_le (n := s+14) (by omega) (by omega)
  unfold leaf
  omega

/-- Counts primes in `2 ^ d` leaves starting at `s`. -/
def cntP : ℕ → ℕ → ℕ
  | 0, s => leaf s
  | d+1, s => cntP d s + cntP d (s + 2^(d+4))

lemma cntP_le : ∀ (d s : ℕ), 2 ≤ s → s + 2^(d+4) ≤ 270400 →
    cntP d s ≤ cP s (s + 2^(d+4)) := by
  intro d
  induction d with
  | zero =>
    intro s h2 hs
    exact leaf_le h2 hs
  | succ d ih =>
    intro s h2 hs
    have hpow : 2^(d+1+4) = 2^(d+4) + 2^(d+4) := by ring
    rw [hpow] at hs ⊢
    simp only [cntP]
    have hq : 0 < 2^(d+4) := Nat.pos_of_ne_zero (by positivity)
    have h1 := ih s h2 (by omega)
    have h3 := ih (s + 2^(d+4)) (by omega) (by omega)
    rw [cP_split (show s ≤ s + 2^(d+4) by omega)
      (show s + 2^(d+4) ≤ s + (2^(d+4) + 2^(d+4)) by omega)]
    rw [Nat.add_assoc] at h3
    omega

/-- Counts primes in the first `k` leaves starting at `s` (for `k < 2 ^ (d + 1)`). -/
def cntR : ℕ → ℕ → ℕ → ℕ
  | 0, s, k => bif Nat.ble 1 k then leaf s else 0
  | d+1, s, k => bif Nat.ble (2^(d+1)) k
      then cntP (d+1) s + cntR d (s + 2^(d+5)) (k - 2^(d+1)) else cntR d s k

lemma cntR_le : ∀ (d s k : ℕ), 2 ≤ s → s + 16*k ≤ 270400 →
    cntR d s k ≤ cP s (s + 16*k) := by
  intro d
  induction d with
  | zero =>
    intro s k h2 hs
    simp only [cntR]
    cases hk : Nat.ble 1 k with
    | false => simp
    | true =>
      have hk' : 1 ≤ k := Nat.le_of_ble_eq_true hk
      simp only [cond_true]
      exact (leaf_le h2 (by omega)).trans (cP_mono (by omega) (by omega))
  | succ d ih =>
    intro s k h2 hs
    simp only [cntR]
    cases hk : Nat.ble (2^(d+1)) k with
    | false =>
      simp only [cond_false]
      exact ih s k h2 hs
    | true =>
      have hk' : 2^(d+1) ≤ k := Nat.le_of_ble_eq_true hk
      simp only [cond_true]
      have hpow : 2^(d+5) = 16 * 2^(d+1) := by ring
      have hpow' : 2^(d+1+4) = 16 * 2^(d+1) := by ring
      have h1 := cntP_le (d+1) s h2 (by rw [hpow']; omega)
      have h3 := ih (s + 2^(d+5)) (k - 2^(d+1)) (by omega) (by rw [hpow]; omega)
      have e : s + 2^(d+5) + 16 * (k - 2^(d+1)) = s + 16*k := by rw [hpow]; omega
      rw [e] at h3
      rw [hpow'] at h1
      rw [hpow] at h3 ⊢
      rw [cP_split (show s ≤ s + 16 * 2^(d+1) by omega)
        (show s + 16 * 2^(d+1) ≤ s + 16*k by omega)]
      omega

/-- For `a ≤ t ≤ b` the primes in `(b, 2a]` lie in `(t, 2t]`; their number is compared
with `3 b / (5 log a)`, using `log a ≥ (log2 a) * 0.6931`. -/
def blockOK (a b : ℕ) : Bool :=
  Nat.ble 1 a && Nat.ble (2*a+1) 270400 && Nat.ble (b+2) (2*a) &&
  Nat.ble (30000*b+1)
    (34655 * Nat.log2 a * cntR 20 (b+1+b%2) ((2*a - b - b%2)/16))

lemma block_sound {a b t : ℕ} (hok : blockOK a b = true) (hat : a ≤ t) (htb : t ≤ b) :
    3*(t : ℝ)/(5*Real.log t)
      < (((Nat.primesLE (2*t) \ Nat.primesLE t).card : ℕ) : ℝ) := by
  simp only [blockOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨ha1, ha2⟩, hb2⟩, hmain⟩ := hok
  have ha1' := Nat.le_of_ble_eq_true ha1
  have ha2' := Nat.le_of_ble_eq_true ha2
  have hb2' := Nat.le_of_ble_eq_true hb2
  have hmain' := Nat.le_of_ble_eq_true hmain
  have hk : 16 * ((2*a - b - b%2)/16) ≤ 2*a - b - b%2 := Nat.mul_div_le _ 16
  have hcnt : cntR 20 (b+1+b%2) ((2*a - b - b%2)/16)
      ≤ cP (b+1+b%2) (b+1+b%2 + 16*((2*a - b - b%2)/16)) :=
    cntR_le 20 _ _ (by omega) (by omega)
  have hcard : cP (b+1+b%2) (b+1+b%2 + 16*((2*a - b - b%2)/16))
      ≤ (Nat.primesLE (2*t) \ Nat.primesLE t).card := by
    unfold cP ind
    rw [← Finset.card_filter]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp3, hp4⟩ := Finset.mem_Ico.mp hp1
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    exact ⟨⟨by omega, hp2⟩, fun h => by omega⟩
  have hpow : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le (by omega)
  have hlog : (Nat.log2 a : ℝ) * Real.log 2 ≤ Real.log t := by
    have hle : ((2 ^ Nat.log2 a : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hpow.trans hat
    have h := Real.log_le_log (by positivity) hle
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  have hK1 : 1 ≤ Nat.log2 a := by
    rcases Nat.eq_zero_or_pos (Nat.log2 a) with h0 | h0
    · rw [h0] at hmain'
      omega
    · exact h0
  have hK1R : (1:ℝ) ≤ (Nat.log2 a : ℝ) := by exact_mod_cast hK1
  have hl2 := Real.log_two_gt_d9
  have hLpos : 0 < Real.log t := by nlinarith
  rw [div_lt_iff₀ (by positivity)]
  have hc : ((cntR 20 (b+1+b%2) ((2*a - b - b%2)/16) : ℕ) : ℝ)
      ≤ (((Nat.primesLE (2*t) \ Nat.primesLE t).card : ℕ) : ℝ) := by
    exact_mod_cast hcnt.trans hcard
  have hmainR : (30000:ℝ)*b + 1
      ≤ 34655 * (Nat.log2 a : ℝ) * ((cntR 20 (b+1+b%2) ((2*a - b - b%2)/16) : ℕ) : ℝ) := by
    exact_mod_cast hmain'
  have hcard0 : (0:ℝ) ≤ (((Nat.primesLE (2*t) \ Nat.primesLE t).card : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have h_a := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ (Nat.log2 a : ℝ) by positivity)
  have h_b : 0.6931 * ((Nat.log2 a : ℝ) * (((Nat.primesLE (2*t) \ Nat.primesLE t).card : ℕ) : ℝ))
      ≤ Real.log 2 * ((Nat.log2 a : ℝ)
        * (((Nat.primesLE (2*t) \ Nat.primesLE t).card : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_c := mul_le_mul_of_nonneg_right hlog hcard0
  have htb' : (t:ℝ) ≤ b := by exact_mod_cast htb
  nlinarith

/-- Consecutive blocks `[a, b₁], [b₁ + 1, b₂], …`; returns the first uncovered point. -/
def cover : ℕ → List ℕ → ℕ
  | a, [] => a
  | a, b :: bs => bif blockOK a b then cover (b+1) bs else a

lemma cover_sound : ∀ (bs : List ℕ) (a t : ℕ), a ≤ t → t < cover a bs →
    3*(t : ℝ)/(5*Real.log t)
      < (((Nat.primesLE (2*t) \ Nat.primesLE t).card : ℕ) : ℝ) := by
  intro bs
  induction bs with
  | nil =>
    intro a t h1 h2
    simp only [cover] at h2
    omega
  | cons b bs ih =>
    intro a t h1 h2
    simp only [cover] at h2
    cases hok : blockOK a b with
    | false =>
      rw [hok] at h2
      simp only [cond_false] at h2
      omega
    | true =>
      rw [hok] at h2
      simp only [cond_true] at h2
      by_cases htb : t ≤ b
      · exact block_sound hok h1 htb
      · exact ih (b+1) t (by omega) h2

lemma cover1 : cover 4096 [4992, 6071, 7264, 8191] = 8192 := by decide +kernel
lemma cover2 : cover 8192 [10032, 12178, 14722, 16383] = 16384 := by decide +kernel
lemma cover3 : cover 16384 [20086, 24414, 29442, 32767] = 32768 := by decide +kernel
lemma cover4 : cover 32768 [40192, 49036, 59356, 65535] = 65536 := by decide +kernel
lemma cover5 : cover 65536 [80624, 98494, 119601, 131071] = 131072 := by decide +kernel

lemma small_range (t : ℕ) (h1 : 4096 ≤ t) (h2 : t < 131072) :
    3*(t : ℝ)/(5*Real.log t)
      < (((Nat.primesLE (2*t) \ Nat.primesLE t).card : ℕ) : ℝ) := by
  by_cases c1 : t < 8192
  · exact cover_sound _ 4096 t h1 (by rw [cover1]; exact c1)
  by_cases c2 : t < 16384
  · exact cover_sound _ 8192 t (by omega) (by rw [cover2]; exact c2)
  by_cases c3 : t < 32768
  · exact cover_sound _ 16384 t (by omega) (by rw [cover3]; exact c3)
  by_cases c4 : t < 65536
  · exact cover_sound _ 32768 t (by omega) (by rw [cover4]; exact c4)
  · exact cover_sound _ 65536 t (by omega) (by rw [cover5]; exact h2)

end A151819

theorem OMA.solution : OMA.R_oeis_a151819_R1_H2_R2.H2 := by
  intro t ht
  by_cases h : t < 131072
  · exact A151819.small_range t ht h
  · exact A151819.large_range t (by omega)
