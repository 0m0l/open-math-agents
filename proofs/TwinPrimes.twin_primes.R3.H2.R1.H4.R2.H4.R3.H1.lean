import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R3

-- Step TwinPrimes.twin_primes.R3.H2.R1.H4.R2.H4.R3.H1: hypothesis H1 of reduction TwinPrimes.twin_primes.R3.H2.R1.H4.R2.H4.R3
-- Credit: @xymoxy

section TwinPrimesR3H1Helpers

open Finset Filter Chebyshev

private lemma sum_by_parts (g f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ Ioc A B, (g n - g (n - 1)) * f n =
      g B * f B - g A * f A + ∑ n ∈ Ico A B, g n * (f n - f (n + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hAk ih =>
    rw [Finset.sum_Ioc_succ_top hAk, Finset.sum_Ico_succ_top hAk, ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma primesLE_succ (n : ℕ) :
    (n + 1).primesLE = if (n + 1).Prime then insert (n + 1) n.primesLE else n.primesLE := by
  ext p
  by_cases h : (n + 1).Prime
  · simp only [h, ↓reduceIte, mem_insert, Nat.mem_primesLE]
    constructor
    · rintro ⟨hle, hp⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨by omega, hp⟩
    · rintro (rfl | ⟨hle, hp⟩)
      · exact ⟨le_rfl, h⟩
      · exact ⟨by omega, hp⟩
  · simp only [h, ↓reduceIte, Nat.mem_primesLE]
    constructor
    · rintro ⟨hle, hp⟩
      have hne : p ≠ n + 1 := fun heq => h (heq ▸ hp)
      exact ⟨by omega, hp⟩
    · rintro ⟨hle, hp⟩
      exact ⟨by omega, hp⟩

private lemma theta_diff (n : ℕ) (hn : 1 ≤ n) :
    θ (n : ℝ) - θ ((n - 1 : ℕ) : ℝ) = if n.Prime then Real.log (n : ℝ) else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Chebyshev.theta_eq_sum_primesLE_log (m + 1), Chebyshev.theta_eq_sum_primesLE_log m,
    primesLE_succ m]
  by_cases hp : (m + 1).Prime
  · simp only [hp, ↓reduceIte]
    have hnot : m + 1 ∉ m.primesLE := by
      rw [Nat.mem_primesLE]
      omega
    rw [Finset.sum_insert hnot]
    ring
  · simp [hp]

private lemma sum_inv_primes_eq_sum_by_parts {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
    ∑ p ∈ B.primesLE \ A.primesLE, (1 / (p : ℝ)) =
      θ (B : ℝ) * f B - θ (A : ℝ) * f A + ∑ n ∈ Ico A B, θ (n : ℝ) * (f n - f (n + 1)) := by
  intro f
  have hsdiff : B.primesLE \ A.primesLE = (Ioc A B).filter Nat.Prime := by
    refine Finset.ext fun p => ?_
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hB, hp⟩, hnotA⟩
      have hgt : A < p := by
        by_contra hle
        exact hnotA ⟨by omega, hp⟩
      exact ⟨⟨hgt, hB⟩, hp⟩
    · rintro ⟨⟨hgt, hB⟩, hp⟩
      exact ⟨⟨hB, hp⟩, fun h => by omega⟩
  rw [hsdiff, Finset.sum_filter]
  have hcongr : ∑ n ∈ Ioc A B, (if n.Prime then 1 / (n : ℝ) else 0) =
      ∑ n ∈ Ioc A B, (θ (n : ℝ) - θ ((n - 1 : ℕ) : ℝ)) * f n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by
      have := (Finset.mem_Ioc.mp hn).1
      omega
    have hn2 : (1 : ℝ) < (n : ℝ) := by
      have := (Finset.mem_Ioc.mp hn).1
      exact_mod_cast (show 1 < n by omega)
    have hlog : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hn2)
    rw [theta_diff n hn1]
    by_cases hp : n.Prime
    · simp only [hp, ↓reduceIte, f]
      field_simp [hlog]
    · simp [hp]
  rw [hcongr]
  exact sum_by_parts (fun n => θ (n : ℝ)) f hAB

private lemma theta_lower_bound {n : ℕ} (hn : 2 ^ 200 ≤ n) :
    (0.692 : ℝ) * (n : ℝ) ≤ θ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  have hn_ge : ((2 : ℝ) ^ 200) ≤ (n : ℝ) := by exact_mod_cast hn
  set u : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have hu2 : u ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = (n : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [hu2]
      _ = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have hu_ge : (2 : ℝ) ^ 50 ≤ u := by
    have h4 : ((2 : ℝ) ^ 50) ^ 4 ≤ u ^ 4 := by
      rw [hu4]
      calc ((2 : ℝ) ^ 50) ^ 4 = (2 : ℝ) ^ 200 := by ring
        _ ≤ (n : ℝ) := hn_ge
    exact le_of_pow_le_pow_left₀ (by norm_num) (le_of_lt hu_pos) h4
  have hlog_n : Real.log (n : ℝ) ≤ 4 * u := by
    have h1 : Real.log (n : ℝ) = 4 * Real.log u := by
      rw [← hu4, Real.log_pow]
      norm_num
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ 1 + 4 * u := by
    have hle : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith [show (1 : ℝ) ≤ (n : ℝ) by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 200 by norm_num]]
    have h1 : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by linarith) hle
    rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos)] at h1
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hpow50 : (10 ^ 10 : ℝ) ≤ (2 : ℝ) ^ 50 := by norm_num
  have hu_big : (10 ^ 10 : ℝ) ≤ u := le_trans hpow50 hu_ge
  have hu3_le : 8 * u ^ 3 ≤ (0.0005 : ℝ) * (n : ℝ) := by
    rw [← hu4]
    have h1 : (8 : ℝ) ≤ (0.0005 : ℝ) * u := by linarith
    have h2 : 0 ≤ u ^ 3 := by positivity
    nlinarith
  have hu1_le : 1 + 4 * u ≤ (0.0005 : ℝ) * (n : ℝ) := by
    have h1 : 1 + 4 * u ≤ 8 * u ^ 3 := by
      have : (1 : ℝ) ≤ u := by linarith
      nlinarith [sq_nonneg (u - 1)]
    linarith
  have hsqrt_log : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ 8 * u ^ 3 := by
    rw [← hu2]
    have hnn : 0 ≤ u ^ 2 := by positivity
    nlinarith
  have hcheb := Chebyshev.theta_ge n
  have hlog2 := Real.log_two_gt_d9
  nlinarith

private lemma diff_f_lower {n : ℕ} (hn : 3 ≤ n) :
    let f : ℕ → ℝ := fun k => 1 / ((k : ℝ) * Real.log (k : ℝ))
    0 ≤ f n - f (n + 1) ∧
      Real.log (Real.log ((n : ℝ) + 2)) - Real.log (Real.log ((n : ℝ) + 1)) ≤
        (n : ℝ) * (f n - f (n + 1)) := by
  intro f
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have h1n : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos h1n
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log hn_pos (by linarith)
  have hlogn1_pos : 0 < Real.log ((n : ℝ) + 1) := lt_of_lt_of_le hlogn_pos hlogn_le
  have hlogn2_pos : 0 < Real.log ((n : ℝ) + 2) :=
    lt_of_lt_of_le hlogn1_pos (Real.log_le_log hn1_pos (by linarith))
  have hdiff_ge : 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) ≤
      (n : ℝ) * (f n - f (n + 1)) := by
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hfn : f n = 1 / ((n : ℝ) * Real.log (n : ℝ)) := rfl
    have hfn1 : f (n + 1) = 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) := by
      dsimp [f]; rw [hcast]
    rw [hfn, hfn1]
    have hden1 : (n : ℝ) * Real.log (n : ℝ) ≠ 0 := by positivity
    have hden2 : ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) ≠ 0 := by positivity
    have hnum : Real.log (n : ℝ) ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ) * Real.log (n : ℝ) := by
      nlinarith
    have hmul_eq : (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) - 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) =
        (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ) * Real.log (n : ℝ)) /
          (Real.log (n : ℝ) * (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) := by
      field_simp [hden1, hden2]
    rw [hmul_eq]
    have hden2_pos : 0 < ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hnonneg : 0 ≤ f n - f (n + 1) := by
    have hpos : (0 : ℝ) < 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) := by positivity
    nlinarith
  have hstep1 : Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    rw [← Real.log_div (ne_of_gt hn2_pos) (ne_of_gt hn1_pos)]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn2_pos hn1_pos)
    have h2 : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
      field_simp [ne_of_gt hn1_pos]
      ring
    linarith
  have hstep2 : Real.log (Real.log ((n : ℝ) + 2)) - Real.log (Real.log ((n : ℝ) + 1)) ≤
      1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) := by
    rw [← Real.log_div (ne_of_gt hlogn2_pos) (ne_of_gt hlogn1_pos)]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlogn2_pos hlogn1_pos)
    have h2 : Real.log ((n : ℝ) + 2) / Real.log ((n : ℝ) + 1) - 1 =
        (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) / Real.log ((n : ℝ) + 1) := by
      field_simp [ne_of_gt hlogn1_pos]
    have h3 : (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) / Real.log ((n : ℝ) + 1) ≤
        (1 / ((n : ℝ) + 1)) / Real.log ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right hstep1 (le_of_lt hlogn1_pos)
    have h4 : (1 / ((n : ℝ) + 1)) / Real.log ((n : ℝ) + 1) =
        1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) := by
      field_simp [ne_of_gt hn1_pos, ne_of_gt hlogn1_pos]
    linarith
  exact ⟨hnonneg, le_trans hstep2 hdiff_ge⟩

private lemma sum_telescope_Ico (h : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ Ico A B, (h (n + 1) - h n) = h B - h A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hAk ih =>
    rw [Finset.sum_Ico_succ_top hAk, ih]
    ring

private lemma exp_108_le : Real.exp (1.08 : ℝ) ≤ (2.985 : ℝ) := by
  have h1 : Real.exp (1.08 : ℝ) = Real.exp 1 * Real.exp (0.08 : ℝ) := by
    rw [← Real.exp_add]
    norm_num
  have h2 : (0.92 : ℝ) ≤ Real.exp (-(0.08 : ℝ)) := by
    have := Real.add_one_le_exp (-(0.08 : ℝ))
    linarith
  have h3 : Real.exp (0.08 : ℝ) ≤ 1 / (0.92 : ℝ) := by
    rw [Real.exp_neg] at h2
    have hpos : 0 < Real.exp (0.08 : ℝ) := Real.exp_pos _
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 0.92)]
    have hinv : (0.92 : ℝ) * Real.exp (0.08 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h2 (le_of_lt hpos)
      rwa [inv_mul_cancel₀ (ne_of_gt hpos)] at this
    linarith
  have h4 : Real.exp 1 < (2.7183 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h5 : 0 < Real.exp 1 := Real.exp_pos 1
  have h6 : 0 < Real.exp (0.08 : ℝ) := Real.exp_pos _
  rw [h1]
  nlinarith

private lemma sum_inv_ge_log_two {r : ℕ} (hr : 200 ≤ r) :
    Real.log 2 ≤ ∑ p ∈ (2 ^ (3 * r) : ℕ).primesLE \ (2 ^ r : ℕ).primesLE, (1 / (p : ℝ)) := by
  set A : ℕ := 2 ^ r
  set B : ℕ := 2 ^ (3 * r)
  have hA2 : 2 ≤ A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA200 : 2 ^ 200 ≤ A := Nat.pow_le_pow_right (by norm_num) hr
  have hAB : A ≤ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
  rw [sum_inv_primes_eq_sum_by_parts hA2 hAB]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr_ge : (200 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB_gt1 : (1 : ℝ) < (B : ℝ) := by
    have : 1 < B := lt_of_lt_of_le (by omega) hAB
    exact_mod_cast this
  have hfB_nn : 0 ≤ θ (B : ℝ) * f B := by
    have hth : 0 ≤ θ (B : ℝ) := Chebyshev.theta_nonneg _
    have hf : 0 ≤ f B := by
      dsimp [f]
      have : 0 < Real.log (B : ℝ) := Real.log_pos hB_gt1
      positivity
    exact mul_nonneg hth hf
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  have hlogA : Real.log (A : ℝ) = (r : ℝ) * Real.log 2 := by
    have hAcast : (A : ℝ) = (2 : ℝ) ^ r := by simp [A]
    rw [hAcast, Real.log_pow]
  have hfA_le : θ (A : ℝ) * f A ≤ (0.01 : ℝ) := by
    have hth : θ (A : ℝ) ≤ Real.log 4 * (A : ℝ) := Chebyshev.theta_le_log4_mul_x (le_of_lt hA_pos)
    have hf_nn : 0 ≤ f A := by
      dsimp [f]
      rw [hlogA]
      positivity
    have h1 : θ (A : ℝ) * f A ≤ Real.log 4 * (A : ℝ) * f A :=
      mul_le_mul_of_nonneg_right hth hf_nn
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      ring
    have h2 : Real.log 4 * (A : ℝ) * f A = 2 / (r : ℝ) := by
      dsimp [f]
      rw [hlog4, hlogA]
      field_simp [ne_of_gt hA_pos, ne_of_gt hr_pos, ne_of_gt hlog2_pos]
    have h3 : 2 / (r : ℝ) ≤ (0.01 : ℝ) := by
      rw [div_le_iff₀ hr_pos]
      linarith
    linarith
  have hsum_ge : (0.692 : ℝ) * (Real.log (Real.log ((B : ℝ) + 1)) - Real.log (Real.log ((A : ℝ) + 1))) ≤
      ∑ n ∈ Ico A B, θ (n : ℝ) * (f n - f (n + 1)) := by
    have h1 : ∑ n ∈ Ico A B, (0.692 : ℝ) * (Real.log (Real.log (((n + 1 : ℕ) : ℝ) + 1)) - Real.log (Real.log ((n : ℝ) + 1))) ≤
        ∑ n ∈ Ico A B, θ (n : ℝ) * (f n - f (n + 1)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnA : A ≤ n := (Finset.mem_Ico.mp hn).1
      have hn200 : 2 ^ 200 ≤ n := le_trans hA200 hnA
      have hn3 : 3 ≤ n := le_trans (by norm_num) hn200
      have hth := theta_lower_bound hn200
      obtain ⟨hdnn, hdl⟩ := diff_f_lower hn3
      have hcast : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have hstep : (0.692 : ℝ) * ((n : ℝ) * (f n - f (n + 1))) ≤ θ (n : ℝ) * (f n - f (n + 1)) := by
        have := mul_le_mul_of_nonneg_right hth hdnn
        linarith
      nlinarith
    rw [← Finset.mul_sum] at h1
    have htel := sum_telescope_Ico (fun k => Real.log (Real.log ((k : ℝ) + 1))) hAB
    linarith
  have hlogB1 : 3 * (r : ℝ) * Real.log 2 ≤ Real.log ((B : ℝ) + 1) := by
    have hBcast : (B : ℝ) = (2 : ℝ) ^ (3 * r) := by simp [B]
    have hle : Real.log (B : ℝ) ≤ Real.log ((B : ℝ) + 1) := Real.log_le_log hB_pos (by linarith)
    have hlogB : Real.log (B : ℝ) = 3 * (r : ℝ) * Real.log 2 := by
      rw [hBcast, Real.log_pow]
      push_cast
      ring
    linarith
  have hlogA1 : Real.log ((A : ℝ) + 1) ≤ ((r : ℝ) + 1) * Real.log 2 := by
    have hle1 : (A : ℝ) + 1 ≤ 2 * (A : ℝ) := by
      have : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
      linarith
    have hle2 : Real.log ((A : ℝ) + 1) ≤ Real.log (2 * (A : ℝ)) :=
      Real.log_le_log (by linarith) hle1
    rw [Real.log_mul (by norm_num) (ne_of_gt hA_pos), hlogA] at hle2
    linarith
  have hlogA1_pos : 0 < Real.log ((A : ℝ) + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (show 1 < A by omega)
    linarith
  have hlogB1_pos : 0 < Real.log ((B : ℝ) + 1) := by
    have : 0 < 3 * (r : ℝ) * Real.log 2 := by positivity
    linarith
  have hratio : (2.985 : ℝ) ≤ Real.log ((B : ℝ) + 1) / Real.log ((A : ℝ) + 1) := by
    rw [le_div_iff₀ hlogA1_pos]
    have hmul : (2.985 : ℝ) * ((r : ℝ) + 1) ≤ 3 * (r : ℝ) := by linarith
    nlinarith
  have hlog_ratio : (1.08 : ℝ) ≤ Real.log (Real.log ((B : ℝ) + 1)) - Real.log (Real.log ((A : ℝ) + 1)) := by
    rw [← Real.log_div (ne_of_gt hlogB1_pos) (ne_of_gt hlogA1_pos)]
    have h1 : Real.exp (1.08 : ℝ) ≤ Real.log ((B : ℝ) + 1) / Real.log ((A : ℝ) + 1) :=
      le_trans exp_108_le hratio
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlog2_lt := Real.log_two_lt_d9
  nlinarith

private lemma prod_one_sub_inv_le_exp_neg_sum (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ Real.exp (-(∑ p ∈ P, 1 / (p : ℝ))) := by
  have h1 : ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ P, Real.exp (-(1 / (p : ℝ))) := by
    refine Finset.prod_le_prod ?_ ?_
    · intro p hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP p hp
      have hdiv : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by linarith)
      linarith
    · intro p _
      have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      linarith
  rw [← Real.exp_sum, Finset.sum_neg_distrib] at h1
  exact h1

private lemma low_iff_prod_le_half (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    2 * (∏ p ∈ P, (p - 1)) ≤ ∏ p ∈ P, p ↔ ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ 1 / 2 := by
  have hprod_pos : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (show 0 < p by have := hP p hp; omega)
  have hfactor : ∀ p ∈ P, (1 - 1 / (p : ℝ)) = ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
    intro p hp
    have hp1 : 1 ≤ p := hP p hp
    have hp_pos : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    rw [Nat.cast_sub hp1, Nat.cast_one]
    field_simp [hp_pos]
  have hprod_eq : ∏ p ∈ P, (1 - 1 / (p : ℝ)) =
      ((∏ p ∈ P, (p - 1) : ℕ) : ℝ) / ((∏ p ∈ P, p : ℕ) : ℝ) := by
    rw [Finset.prod_congr rfl hfactor, Finset.prod_div_distrib]
    push_cast
    rfl
  rw [hprod_eq]
  have hprod_pos' : (0 : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ) := by
    push_cast; exact hprod_pos
  rw [div_le_iff₀ hprod_pos']
  constructor
  · intro h
    have hR : (2 : ℝ) * ((∏ p ∈ P, (p - 1) : ℕ) : ℝ) ≤ ((∏ p ∈ P, p : ℕ) : ℝ) := by
      exact_mod_cast h
    linarith
  · intro h
    have hR : (2 : ℝ) * ((∏ p ∈ P, (p - 1) : ℕ) : ℝ) ≤ ((∏ p ∈ P, p : ℕ) : ℝ) := by linarith
    exact_mod_cast hR

end TwinPrimesR3H1Helpers

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R3.H1 := by
  classical
  open Finset Filter in
  refine Filter.eventually_atTop.mpr ⟨2 ^ (16 * 200 ^ 2), fun x hx => ?_⟩
  dsimp only
  set r := Nat.sqrt (Nat.log 2 x / 16)
  set U := fun m : ℕ => m.primesLE \ (2 ^ r : ℕ).primesLE
  set low := fun m : ℕ => 2 * (∏ p ∈ U m, (p - 1)) ≤ ∏ p ∈ U m, p
  have hlogx : 16 * 200 ^ 2 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) hx
  have hr200 : 200 ≤ r := by
    dsimp [r]
    rw [Nat.le_sqrt]
    omega
  have hr1 : 1 ≤ r := by omega
  have hU_ge1 : ∀ m, ∀ p ∈ U m, 1 ≤ p := fun m p hp =>
    (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).one_le
  have hlowB : low (2 ^ (3 * r)) := by
    rw [show low (2 ^ (3 * r)) ↔ 2 * (∏ p ∈ U (2 ^ (3 * r)), (p - 1)) ≤ ∏ p ∈ U (2 ^ (3 * r)), p from Iff.rfl]
    rw [low_iff_prod_le_half (U (2 ^ (3 * r))) (hU_ge1 _)]
    have hsum := sum_inv_ge_log_two hr200
    have hexp := prod_one_sub_inv_le_exp_neg_sum (U (2 ^ (3 * r))) (hU_ge1 _)
    have hle : Real.exp (-(∑ p ∈ U (2 ^ (3 * r)), (1 / (p : ℝ)))) ≤ 1 / 2 :=
      calc Real.exp (-(∑ p ∈ U (2 ^ (3 * r)), (1 / (p : ℝ))))
          ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / 2 := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          norm_num
    linarith
  let y := Nat.find (⟨2 ^ (3 * r), hlowB⟩ : ∃ m, low m)
  have hy_low : low y := Nat.find_spec (⟨2 ^ (3 * r), hlowB⟩ : ∃ m, low m)
  have hy_min : ∀ m < y, ¬ low m := fun m hm => Nat.find_min (⟨2 ^ (3 * r), hlowB⟩ : ∃ m, low m) hm
  have hy_le : y ≤ 2 ^ (3 * r) := Nat.find_min' (⟨2 ^ (3 * r), hlowB⟩ : ∃ m, low m) hlowB
  have hy_pos : 0 < y := by
    by_contra h0
    have hy0 : y = 0 := by omega
    have hU0 : U 0 = ∅ := by simp [U, Nat.primesLE_zero]
    have hlow0 : low 0 := hy0 ▸ hy_low
    simp [low, hU0] at hlow0
  have hy_not_prev : ¬ low (y - 1) := hy_min (y - 1) (by omega)
  have hy_prime_gt : y.Prime ∧ 2 ^ r < y := by
    by_contra hnot
    have hEq : U y = U (y - 1) := by
      ext p
      simp only [U, Finset.mem_sdiff, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨hle, hp⟩, hnotA⟩
        have hne : p ≠ y := by
          rintro rfl
          apply hnot
          refine ⟨hp, ?_⟩
          by_contra hleA
          exact hnotA ⟨by omega, hp⟩
        exact ⟨⟨by omega, hp⟩, hnotA⟩
      · rintro ⟨⟨hle, hp⟩, hnotA⟩
        exact ⟨⟨by omega, hp⟩, hnotA⟩
    exact hy_not_prev (by simpa [low, hEq] using hy_low)
  have hUy_ins : U y = insert y (U (y - 1)) := by
    ext p
    simp only [U, Finset.mem_insert, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hle, hp⟩, hnotA⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨by omega, hp⟩, hnotA⟩
    · rintro (rfl | ⟨⟨hle, hp⟩, hnotA⟩)
      · exact ⟨⟨le_rfl, hy_prime_gt.1⟩, fun h => by omega⟩
      · exact ⟨⟨by omega, hp⟩, hnotA⟩
  have hy_not_mem : y ∉ U (y - 1) := by
    simp only [U, Finset.mem_sdiff, Nat.mem_primesLE]
    omega
  have hprod_le : ∏ p ∈ U y, (1 - 1 / (p : ℝ)) ≤ 1 / 2 :=
    (low_iff_prod_le_half (U y) (hU_ge1 y)).mp hy_low
  have hprod_prev_gt : (1 / 2 : ℝ) < ∏ p ∈ U (y - 1), (1 - 1 / (p : ℝ)) := by
    by_contra hle
    push Not at hle
    exact hy_not_prev ((low_iff_prod_le_half (U (y - 1)) (hU_ge1 (y - 1))).mpr hle)
  have hprod_split : ∏ p ∈ U y, (1 - 1 / (p : ℝ)) =
      (1 - 1 / (y : ℝ)) * ∏ p ∈ U (y - 1), (1 - 1 / (p : ℝ)) := by
    rw [hUy_ins, Finset.prod_insert hy_not_mem]
  have hy_gt2r : (2 ^ r : ℝ) < (y : ℝ) := by exact_mod_cast hy_prime_gt.2
  have h2r_ge2 : (2 : ℝ) ≤ (2 ^ r : ℝ) := by
    have : 2 ≤ 2 ^ r := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr1
    exact_mod_cast this
  have hy_posR : (0 : ℝ) < (y : ℝ) := by linarith
  have h1sub_pos : (0 : ℝ) < 1 - 1 / (y : ℝ) := by
    have : 1 / (y : ℝ) < 1 / 2 := by
      rw [div_lt_div_iff₀ hy_posR (by norm_num)]
      linarith
    linarith
  have hprod_gt : (1 / 2 : ℝ) * (1 - 1 / (y : ℝ)) < ∏ p ∈ U y, (1 - 1 / (p : ℝ)) := by
    rw [hprod_split]
    nlinarith
  refine ⟨y, hy_low, hy_min, hr1, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_sdiff, Nat.mem_primesLE] at hp
    refine ⟨hp.1.2, ?_, le_trans hp.1.1 hy_le⟩
    by_contra hle
    exact hp.2 ⟨by omega, hp.1.2⟩
  · have hprod_gt_quarter : (1 / 4 : ℝ) < ∏ p ∈ U y, (1 - 1 / (p : ℝ)) := by
      have : 1 / (y : ℝ) < 1 / 2 := by
        rw [div_lt_div_iff₀ hy_posR (by norm_num)]
        linarith
      nlinarith
    have hexp := prod_one_sub_inv_le_exp_neg_sum (U y) (hU_ge1 y)
    have hlt_exp : (1 / 4 : ℝ) < Real.exp (-(∑ p ∈ U y, (1 / (p : ℝ)))) :=
      lt_of_lt_of_le hprod_gt_quarter hexp
    have hexp_lt4 : Real.exp (∑ p ∈ U y, (1 / (p : ℝ))) < 4 := by
      rw [Real.exp_neg] at hlt_exp
      have hpos : 0 < Real.exp (∑ p ∈ U y, (1 / (p : ℝ))) := Real.exp_pos _
      have := mul_lt_mul_of_pos_right hlt_exp hpos
      rw [inv_mul_cancel₀ (ne_of_gt hpos)] at this
      linarith
    have h4_lt_exp2 : (4 : ℝ) < Real.exp 2 := by
      have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [he2]
      nlinarith
    have hlt2 : ∑ p ∈ U y, (1 / (p : ℝ)) < 2 := by
      exact Real.exp_lt_exp.mp (lt_trans hexp_lt4 h4_lt_exp2)
    linarith
  · have habs : |2 * (∏ p ∈ U y, (1 - 1 / (p : ℝ))) - 1| ≤ 1 / (y : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    have hinv_le : 1 / (y : ℝ) ≤ 1 / (2 ^ r : ℝ) := by
      rw [div_le_div_iff₀ hy_posR (by positivity)]
      linarith
    have h2r_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
    have hmul : |2 * (∏ p ∈ U y, (1 - 1 / (p : ℝ))) - 1| * (2 ^ r : ℝ) ≤ 1 := by
      calc |2 * (∏ p ∈ U y, (1 - 1 / (p : ℝ))) - 1| * (2 ^ r : ℝ)
          ≤ (1 / (2 ^ r : ℝ)) * (2 ^ r : ℝ) :=
            mul_le_mul_of_nonneg_right (le_trans habs hinv_le) (le_of_lt h2r_pos)
        _ = 1 := by field_simp [ne_of_gt h2r_pos]
    linarith
