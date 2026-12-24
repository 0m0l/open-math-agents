import OMAReductions.R_oeis_a071868_R1

-- Step oeis-a071868.R1.H1: hypothesis H1 of reduction oeis-a071868.R1
-- Credit: @yofabrick

open Filter Topology Finset BigOperators

namespace OMA.Proof_oeis_a071868_R1_H1

/-- The non-principal Dirichlet character modulo 4 as a real-valued function on Nat. -/
private def chi4 (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private lemma chi4_abs_le_one (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4
  split_ifs <;> norm_num

private lemma chi4_even {n : ℕ} (hn : n % 2 = 0) : chi4 n = 0 := by
  unfold chi4
  have h1 : n % 4 ≠ 1 := by omega
  have h3 : n % 4 ≠ 3 := by omega
  simp [h1, h3]

private lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  rw [Nat.mul_mod]
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> norm_num

private lemma chi4_odd_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    chi4 p = (-1 : ℝ) ^ ((p - 1) / 2) := by
  have hodd : p % 2 = 1 := by
    have h2 : p ≠ 2 := by omega
    exact Nat.Prime.eq_two_or_odd hp |>.resolve_left h2
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · unfold chi4
    simp only [h1, ↓reduceIte]
    have hev : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
    rw [hev.neg_one_pow]
  · unfold chi4
    simp only [h3, ↓reduceIte]
    have hodd' : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
    rw [hodd'.neg_one_pow]
    norm_num

private lemma chi4_two_mul_add_one (k : ℕ) : chi4 (2 * k + 1) = (-1 : ℝ) ^ k := by
  unfold chi4
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (2 * (m + m) + 1) % 4 = 1 := by omega
    simp only [h1, ↓reduceIte]
    rw [show m + m = 2 * m by omega, pow_mul]
    norm_num
  · have h3 : (2 * (2 * m + 1) + 1) % 4 = 3 := by omega
    simp only [h3, ↓reduceIte]
    rw [pow_add, pow_mul]
    norm_num

private lemma sum_Icc_chi4 (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, chi4 n * f n =
      ∑ k ∈ Finset.range ((N + 1) / 2), (-1 : ℝ) ^ k * f (2 * k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    rcases Nat.even_or_odd (N + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hev : (N + 1) % 2 = 0 := by omega
      rw [chi4_even hev, zero_mul, zero_add]
      have hdiv : (N + 1 + 1) / 2 = (N + 1) / 2 := by omega
      rw [hdiv]
    · have hdiv : (N + 1 + 1) / 2 = (N + 1) / 2 + 1 := by omega
      have hval : (N + 1) / 2 = m := by omega
      rw [hdiv, Finset.sum_range_succ, hval, add_comm]
      congr 1
      have hN1 : N + 1 = 2 * m + 1 := hm
      rw [hN1, chi4_two_mul_add_one]

/-- Alternating sum bounds for a nonneg antitone sequence starting at an even index. -/
private lemma alt_sum_even_bounds (a : ℕ → ℝ) (ha_nonneg : ∀ k, 0 ≤ a k)
    (ha_anti : Antitone a) :
    ∀ d m, Even m →
      0 ≤ ∑ k ∈ Finset.Ico m (m + d), (-1 : ℝ) ^ k * a k ∧
      ∑ k ∈ Finset.Ico m (m + d), (-1 : ℝ) ^ k * a k ≤ a m := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro m hm
    match d with
    | 0 =>
      simp [ha_nonneg m]
    | 1 =>
      rw [Finset.sum_Ico_succ_top (le_refl m), Finset.Ico_self, Finset.sum_empty, zero_add,
        hm.neg_one_pow, one_mul]
      exact ⟨ha_nonneg m, le_refl _⟩
    | d + 2 =>
      have hsplit : ∑ k ∈ Finset.Ico m (m + (d + 2)), (-1 : ℝ) ^ k * a k =
          ((-1 : ℝ) ^ m * a m + (-1 : ℝ) ^ (m + 1) * a (m + 1)) +
          ∑ k ∈ Finset.Ico (m + 2) ((m + 2) + d), (-1 : ℝ) ^ k * a k := by
        rw [show m + (d + 2) = (m + 2) + d by omega]
        rw [← Finset.sum_Ico_consecutive (f := fun k => (-1 : ℝ) ^ k * a k)
          (by omega : m ≤ m + 2) (by omega : m + 2 ≤ m + 2 + d)]
        congr 1
        rw [show m + 2 = (m + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega : m ≤ m + 1),
          Finset.sum_Ico_succ_top (le_refl m), Finset.Ico_self, Finset.sum_empty, zero_add]
      rw [hsplit]
      have hm1 : (-1 : ℝ) ^ m = 1 := hm.neg_one_pow
      have hm2 : (-1 : ℝ) ^ (m + 1) = -1 := by rw [pow_succ, hm1]; ring
      have hm_even2 : Even (m + 2) := by
        rcases hm with ⟨t, rfl⟩
        exact ⟨t + 1, by omega⟩
      obtain ⟨hlo, hhi⟩ := ih d (by omega) (m + 2) hm_even2
      have h12 : a (m + 1) ≤ a m := ha_anti (by omega)
      have h23 : a (m + 2) ≤ a (m + 1) := ha_anti (by omega)
      rw [hm1, hm2]
      constructor <;> linarith

private lemma abs_alt_sum_Ico_le (a : ℕ → ℝ) (ha_nonneg : ∀ k, 0 ≤ a k)
    (ha_anti : Antitone a) (m n : ℕ) (hmn : m ≤ n) :
    |∑ k ∈ Finset.Ico m n, (-1 : ℝ) ^ k * a k| ≤ a m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rcases Nat.even_or_odd m with hm | hm
  · obtain ⟨hlo, hhi⟩ := alt_sum_even_bounds a ha_nonneg ha_anti d m hm
    rw [abs_of_nonneg hlo]
    exact hhi
  · cases d with
    | zero => simp [ha_nonneg m]
    | succ d =>
      have hsplit : ∑ k ∈ Finset.Ico m (m + (d + 1)), (-1 : ℝ) ^ k * a k =
          (-1 : ℝ) ^ m * a m + ∑ k ∈ Finset.Ico (m + 1) ((m + 1) + d), (-1 : ℝ) ^ k * a k := by
        rw [show m + (d + 1) = (m + 1) + d by omega]
        rw [← Finset.sum_Ico_consecutive (f := fun k => (-1 : ℝ) ^ k * a k)
          (by omega : m ≤ m + 1) (by omega : m + 1 ≤ m + 1 + d)]
        congr 1
        rw [Finset.sum_Ico_succ_top (le_refl m), Finset.Ico_self, Finset.sum_empty, zero_add]
      rw [hsplit, hm.neg_one_pow]
      have hm1 : Even (m + 1) := by
        rcases hm with ⟨t, rfl⟩
        exact ⟨t + 1, by omega⟩
      obtain ⟨hlo, hhi⟩ := alt_sum_even_bounds a ha_nonneg ha_anti d (m + 1) hm1
      have h1 : a (m + 1) ≤ a m := ha_anti (by omega)
      rw [abs_le]
      constructor <;> linarith

private lemma alternating_tendsto (a : ℕ → ℝ) (ha_nonneg : ∀ k, 0 ≤ a k)
    (ha_anti : Antitone a) (ha_zero : Tendsto a atTop (𝓝 0)) :
    ∃ L : ℝ, Tendsto (fun N => ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k) atTop (𝓝 L) ∧
      ∀ m : ℕ, |∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * a k - L| ≤ a m := by
  let S : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k
  have hdiff : ∀ m n, m ≤ n → |S n - S m| ≤ a m := by
    intro m n hmn
    have hsub : S n - S m = ∑ k ∈ Finset.Ico m n, (-1 : ℝ) ^ k * a k := by
      dsimp [S]
      rw [← Finset.sum_Ico_eq_sub _ hmn]
    rw [hsub]
    exact abs_alt_sum_Ico_le a ha_nonneg ha_anti m n hmn
  have hcauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at ha_zero
    obtain ⟨N, hN⟩ := ha_zero ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      have h1 := hdiff m n hmn
      have h2 := ha_anti hm
      have h3 : |a N - 0| < ε := by simpa [Real.dist_eq] using hN N (le_refl N)
      rw [sub_zero, abs_of_nonneg (ha_nonneg N)] at h3
      linarith
    · have h1 := hdiff n m hnm
      have h2 := ha_anti hn
      have h3 : |a N - 0| < ε := by simpa [Real.dist_eq] using hN N (le_refl N)
      rw [sub_zero, abs_of_nonneg (ha_nonneg N)] at h3
      linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hL, fun m => ?_⟩
  have hlim : Tendsto (fun n => |S m - S n|) atTop (𝓝 |S m - L|) :=
    ((tendsto_const_nhds.sub hL).abs)
  refine le_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop m] with n hmn
  rw [abs_sub_comm]
  exact hdiff m n hmn

/-- Existence, positivity, and tail bound for L(1, chi4). -/
private lemma exists_L1_chi4 :
    ∃ L : ℝ, (2 / 3 : ℝ) ≤ L ∧
      ∀ N : ℕ, 1 ≤ N → |∑ m ∈ Finset.Icc 1 N, chi4 m / (m : ℝ) - L| ≤ 1 / (N : ℝ) := by
  let a : ℕ → ℝ := fun k => 1 / (2 * (k : ℝ) + 1)
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k => by positivity
  have ha_anti : Antitone a := by
    intro i j hij
    dsimp [a]
    gcongr
  have ha_zero : Tendsto a atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => 2 * (k : ℝ) + 1) atTop atTop :=
      Filter.Tendsto.atTop_add
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
        tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  obtain ⟨L, hL, htail⟩ := alternating_tendsto a ha_nonneg ha_anti ha_zero
  have hL_ge : (2 / 3 : ℝ) ≤ L := by
    refine ge_of_tendsto hL ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hsplit : ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k =
        (∑ k ∈ Finset.range 2, (-1 : ℝ) ^ k * a k) +
        ∑ k ∈ Finset.Ico 2 n, (-1 : ℝ) ^ k * a k := by
      have hsub := Finset.sum_Ico_eq_sub (fun k => (-1 : ℝ) ^ k * a k) hn
      linarith
    rw [hsplit]
    have hbase : ∑ k ∈ Finset.range 2, (-1 : ℝ) ^ k * a k = 2 / 3 := by
      simp [a, Finset.sum_range_succ]
      norm_num
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hge0 := (alt_sum_even_bounds a ha_nonneg ha_anti d 2 ⟨1, rfl⟩).1
    linarith
  refine ⟨L, hL_ge, fun N hN => ?_⟩
  have hsum : ∑ m ∈ Finset.Icc 1 N, chi4 m / (m : ℝ) =
      ∑ k ∈ Finset.range ((N + 1) / 2), (-1 : ℝ) ^ k * a k := by
    have h1 := sum_Icc_chi4 (fun m => 1 / (m : ℝ)) N
    simp only [mul_one_div] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [a]
    push_cast
    ring
  rw [hsum]
  refine (htail ((N + 1) / 2)).trans ?_
  dsimp [a]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hle : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show N ≤ 2 * ((N + 1) / 2) + 1 by omega)
  exact one_div_le_one_div_of_le hNpos hle

/-- log x / x is antitone for x >= 3. -/
private lemma log_div_antitone_three :
    Antitone (fun k : ℕ => Real.log (2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 3)) := by
  intro i j hij
  set x : ℝ := 2 * (i : ℝ) + 3
  set y : ℝ := 2 * (j : ℝ) + 3
  have hx3 : 3 ≤ x := by dsimp [x]; linarith
  have hxy : x ≤ y := by dsimp [x, y]; gcongr
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := by linarith
  have hlog3 : 1 ≤ Real.log x := by
    have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h1 : Real.exp 1 ≤ x := hexp.trans hx3
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) h1
  have hstep : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hypos hxpos)
  rw [Real.log_div hypos.ne' hxpos.ne'] at hstep
  have hmul : x * (Real.log y - Real.log x) ≤ y - x := by
    have h := mul_le_mul_of_nonneg_left hstep hxpos.le
    have hcancel : x * (y / x - 1) = y - x := by field_simp
    linarith
  have hmain : x * Real.log y ≤ y * Real.log x := by
    have hsub : y - x ≤ (y - x) * Real.log x := by nlinarith
    linarith
  rw [div_le_div_iff₀ hypos hxpos]
  linarith

/-- Uniform bound on sum_{1 <= n <= N} chi4(n) * log(n) / n. -/
private lemma abs_sum_chi4_log_div_le (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, chi4 n * Real.log n / (n : ℝ)| ≤ 1 := by
  have h1 : ∑ n ∈ Finset.Icc 1 N, chi4 n * Real.log n / (n : ℝ) =
      ∑ k ∈ Finset.range ((N + 1) / 2), (-1 : ℝ) ^ k * (Real.log (2 * k + 1 : ℕ) / (2 * k + 1 : ℕ)) := by
    rw [← sum_Icc_chi4 (fun n => Real.log n / (n : ℝ)) N]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [h1]
  generalize (N + 1) / 2 = M
  cases M with
  | zero => simp only [Finset.sum_range_zero, abs_zero]; norm_num
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [zero_add, Nat.cast_one, Real.log_one, zero_div, mul_zero, add_zero]
    let b : ℕ → ℝ := fun k => Real.log (2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 3)
    have hb_nonneg : ∀ k, 0 ≤ b k := fun k => by
      dsimp [b]
      apply div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    have hb_anti : Antitone b := log_div_antitone_three
    have hrew : ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1) *
        (Real.log ((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * (k + 1) + 1 : ℕ) : ℝ)) =
        -(∑ k ∈ Finset.Ico 0 m, (-1 : ℝ) ^ k * b k) := by
      rw [Nat.Ico_zero_eq_range, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [b]
      rw [pow_succ]
      push_cast
      ring
    rw [hrew, abs_neg]
    have hbound := abs_alt_sum_Ico_le b hb_nonneg hb_anti 0 m (Nat.zero_le m)
    refine hbound.trans ?_
    dsimp [b]
    have hlog3_le : Real.log 3 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)).trans (by norm_num)
    have h2 : Real.log (2 * ((0 : ℕ) : ℝ) + 3) / (2 * ((0 : ℕ) : ℝ) + 3) ≤ 1 := by
      simp only [Nat.cast_zero, mul_zero, zero_add]
      rw [div_le_one (by norm_num : (0 : ℝ) < 3)]
      exact hlog3_le
    exact h2

/-- Dirichlet hyperbola identity for chi4 * log / n. -/
private lemma dirichlet_chi4_log (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, chi4 n * Real.log n / (n : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
        (∑ m ∈ Finset.Icc 1 (N / d), chi4 m / (m : ℝ)) := by
  have hlhs : ∑ n ∈ Finset.Icc 1 N, chi4 n * Real.log n / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
        chi4 n * ArithmeticFunction.vonMangoldt d / (n : ℝ) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum, Finset.sum_div]
  rw [hlhs, Finset.sum_sigma']
  have hrhs : ∑ d ∈ Finset.Icc 1 N, (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
      (∑ m ∈ Finset.Icc 1 (N / d), chi4 m / (m : ℝ)) =
      ∑ p ∈ (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d)),
        (chi4 p.1 * ArithmeticFunction.vonMangoldt p.1 / (p.1 : ℝ)) * (chi4 p.2 / (p.2 : ℝ)) := by
    have hmul : ∑ d ∈ Finset.Icc 1 N, (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
        (∑ m ∈ Finset.Icc 1 (N / d), chi4 m / (m : ℝ)) =
        ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d),
          (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) * (chi4 m / (m : ℝ)) := by
      refine Finset.sum_congr rfl fun d _ => Finset.mul_sum _ _ _
    rw [hmul, Finset.sum_sigma']
  rw [hrhs]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hn1, hnN⟩, hdvd, hn0⟩ := hp
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hqpos : 1 ≤ n / d := Nat.div_pos hdle hdpos
    have hqle : n / d ≤ N / d := Nat.div_le_div_right hnN
    exact ⟨⟨hdpos, hdle.trans hnN⟩, ⟨hqpos, hqle⟩⟩
  · rintro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    have hd : d₁ = d₂ := congrArg Sigma.fst heq
    subst hd
    have hq : n₁ / d₁ = n₂ / d₁ := by
      have h := congrArg Sigma.snd heq
      simpa using h
    have hn : n₁ = n₂ := by
      calc n₁ = d₁ * (n₁ / d₁) := (Nat.mul_div_cancel' hp₁.2.1).symm
        _ = d₁ * (n₂ / d₁) := by rw [hq]
        _ = n₂ := Nat.mul_div_cancel' hp₂.2.1
    subst hn
    rfl
  · rintro ⟨d, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    obtain ⟨⟨hd1, hdN⟩, ⟨hm1, hmN⟩⟩ := hp
    have hdmN : d * m ≤ N := by
      calc d * m ≤ d * (N / d) := Nat.mul_le_mul_left d hmN
        _ ≤ N := Nat.mul_div_le N d
    have hdm1 : 1 ≤ d * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    refine ⟨⟨d * m, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hdm1, hdmN⟩, dvd_mul_right d m, by omega⟩
    · simp [Nat.mul_div_cancel_left m (by omega : 0 < d)]
  · rintro ⟨n, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    obtain ⟨⟨hn1, _⟩, hdvd, _⟩ := hp
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    conv_lhs => rw [← hmul]
    rw [chi4_mul, Nat.cast_mul]
    ring

/-- The partial sums B(N) = sum_{1 <= d <= N} chi4(d) * Lambda(d) / d are uniformly bounded. -/
private lemma exists_bound_vonMangoldt_chi4 :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ,
      |∑ d ∈ Finset.Icc 1 N, chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)| ≤ M := by
  obtain ⟨L, hL_ge, hL_tail⟩ := exists_L1_chi4
  let M : ℝ := (3 / 2 : ℝ) * (1 + 2 * (Real.log 4 + 4))
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  refine ⟨M, hM_nonneg, fun N => ?_⟩
  cases N with
  | zero =>
    simp [hM_nonneg]
  | succ N' =>
    set N := N' + 1
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    let B : ℝ := ∑ d ∈ Finset.Icc 1 N, chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)
    have hid := dirichlet_chi4_log N
    have hLB : L * B =
        (∑ n ∈ Finset.Icc 1 N, chi4 n * Real.log n / (n : ℝ)) -
        ∑ d ∈ Finset.Icc 1 N, (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
          ((∑ m ∈ Finset.Icc 1 (N / d), chi4 m / (m : ℝ)) - L) := by
      dsimp [B]
      rw [hid, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    have herr : |∑ d ∈ Finset.Icc 1 N, (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
        ((∑ m ∈ Finset.Icc 1 (N / d), chi4 m / (m : ℝ)) - L)| ≤ 2 * (Real.log 4 + 4) := by
      calc |∑ d ∈ Finset.Icc 1 N, (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
              ((∑ m ∈ Finset.Icc 1 (N / d), chi4 m / (m : ℝ)) - L)|
          ≤ ∑ d ∈ Finset.Icc 1 N, |(chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
              ((∑ m ∈ Finset.Icc 1 (N / d), chi4 m / (m : ℝ)) - L)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ Finset.Icc 1 N, 2 * ArithmeticFunction.vonMangoldt d / (N : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            simp only [Finset.mem_Icc] at hd
            have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            have hqge1 : 1 ≤ N / d := Nat.div_pos hd.2 (by omega)
            have htail := hL_tail (N / d) hqge1
            have hdiv_le : 1 / ((N / d : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (N : ℝ) := by
              have hqpos : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / d)
              rw [div_le_div_iff₀ hqpos hNpos]
              have hnat : N ≤ 2 * d * (N / d) := by
                have hmod := Nat.div_add_mod N d
                have hlt : N % d < d := Nat.mod_lt N (by omega)
                nlinarith
              have hcast : (N : ℝ) ≤ 2 * (d : ℝ) * ((N / d : ℕ) : ℝ) := by exact_mod_cast hnat
              linarith
            have htail' : |∑ m ∈ Finset.Icc 1 (N / d), chi4 m / (m : ℝ) - L| ≤
                2 * (d : ℝ) / (N : ℝ) := htail.trans hdiv_le
            have hlam : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
            have habs1 : |chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)| ≤
                ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
              rw [abs_div, abs_mul, abs_of_pos hdpos, abs_of_nonneg hlam]
              have hc := chi4_abs_le_one d
              gcongr
              nlinarith
            rw [abs_mul]
            calc |chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)| *
                    |∑ m ∈ Finset.Icc 1 (N / d), chi4 m / (m : ℝ) - L|
                ≤ (ArithmeticFunction.vonMangoldt d / (d : ℝ)) * (2 * (d : ℝ) / (N : ℝ)) := by
                  gcongr
              _ = 2 * ArithmeticFunction.vonMangoldt d / (N : ℝ) := by
                  field_simp
        _ = (2 / (N : ℝ)) * (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            ring
        _ = (2 / (N : ℝ)) * Chebyshev.psi (N : ℝ) := by
            congr 1
            unfold Chebyshev.psi
            rw [Nat.floor_natCast]
            rfl
        _ ≤ (2 / (N : ℝ)) * ((Real.log 4 + 4) * (N : ℝ)) := by
            gcongr
            exact Chebyshev.psi_le_const_mul_self hNpos.le
        _ = 2 * (Real.log 4 + 4) := by field_simp
    have hmain : |L * B| ≤ 1 + 2 * (Real.log 4 + 4) := by
      rw [hLB]
      calc |(∑ n ∈ Finset.Icc 1 N, chi4 n * Real.log n / (n : ℝ)) -
              ∑ d ∈ Finset.Icc 1 N, (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
                ((∑ m ∈ Finset.Icc 1 (N / d), chi4 m / (m : ℝ)) - L)|
          ≤ |∑ n ∈ Finset.Icc 1 N, chi4 n * Real.log n / (n : ℝ)| +
            |∑ d ∈ Finset.Icc 1 N, (chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
              ((∑ m ∈ Finset.Icc 1 (N / d), chi4 m / (m : ℝ)) - L)| := abs_sub _ _
        _ ≤ 1 + 2 * (Real.log 4 + 4) := add_le_add (abs_sum_chi4_log_div_le N) herr
    rw [abs_mul, abs_of_pos (by linarith : 0 < L)] at hmain
    have hLmul : (2 / 3 : ℝ) * |B| ≤ L * |B| := by gcongr
    dsimp [M]
    linarith

/-- Telescoping sum helper on Ico m n. -/
private lemma sum_Ico_sub_succ (f : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n) :
    ∑ d ∈ Finset.Ico m n, (f d - f (d + 1)) = f m - f n := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ih]
    ring

/-- Geometric sum helper on Ico 2 n. -/
private lemma geom_sum_Ico_two (r : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    (1 - r) * ∑ k ∈ Finset.Ico 2 n, r ^ k = r ^ 2 - r ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, mul_add, ih]
    ring

/-- Telescoping inverse sum on Ico 2 n. -/
private lemma sum_Ico_two_inv_sub (n : ℕ) (hn : 2 < n) :
    ∑ p ∈ Finset.Ico 2 n, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) = 1 - 1 / ((n - 1 : ℕ) : ℝ) := by
  have h1 : 3 ≤ n := by omega
  clear hn
  induction n, h1 using Nat.le_induction with
  | base =>
    rw [show (3 : ℕ) = 2 + 1 by rfl, Finset.sum_Ico_succ_top (le_refl 2), Finset.Ico_self,
      Finset.sum_empty, zero_add]
    norm_num
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ n), ih]
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [hsub]
    simp only [Nat.add_sub_cancel]
    ring

/-- Summation by parts on Ico m n. -/
private lemma sum_by_parts (B w : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n) :
    ∑ d ∈ Finset.Ico m n, (B (d + 1) - B d) * w (d + 1) =
      B n * w (n + 1) - B m * w (m + 1) +
        ∑ d ∈ Finset.Ico m n, B (d + 1) * (w (d + 1) - w (d + 2)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, Finset.sum_Ico_succ_top hmn, ih]
    ring

/-- Dirichlet test: sum_{2 <= d <= N} chi4(d) * Lambda(d) / (d * log d) converges. -/
private lemma tendsto_sum_chi4_vonMangoldt_div_log :
    ∃ S : ℝ, Tendsto (fun N : ℕ =>
      ∑ d ∈ Finset.Icc 2 N, chi4 d * ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log d))
      atTop (𝓝 S) := by
  obtain ⟨M, hM, hBbound⟩ := exists_bound_vonMangoldt_chi4
  let B : ℕ → ℝ := fun N =>
    ∑ d ∈ Finset.Icc 1 N, chi4 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)
  let w : ℕ → ℝ := fun d => 1 / Real.log (d : ℝ)
  let T : ℕ → ℝ := fun N =>
    ∑ d ∈ Finset.Icc 2 N, chi4 d * ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log d)
  have hBdiff : ∀ d : ℕ, 1 ≤ d →
      (B (d + 1) - B d) * w (d + 1) =
        chi4 (d + 1) * ArithmeticFunction.vonMangoldt (d + 1) / (((d + 1 : ℕ) : ℝ) * Real.log ((d + 1 : ℕ) : ℝ)) := by
    intro d hd
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : d + 1 ∉ Finset.Icc 1 d := by simp
    have hstep : B (d + 1) - B d = chi4 (d + 1) * ArithmeticFunction.vonMangoldt (d + 1) / ((d + 1 : ℕ) : ℝ) := by
      dsimp [B]
      rw [hIcc, Finset.sum_insert hnot]
      ring
    rw [hstep]
    dsimp [w]
    ring
  have hTdiff : ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      T n - T m = ∑ d ∈ Finset.Ico m n, (B (d + 1) - B d) * w (d + 1) := by
    intro m n hm hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [Finset.sum_Ico_succ_top hmn, ← ih]
      have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Icc 2 n := by simp
      have hTn : T (n + 1) - T n =
          chi4 (n + 1) * ArithmeticFunction.vonMangoldt (n + 1) / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
        dsimp [T]
        rw [hIcc, Finset.sum_insert hnot]
        ring
      rw [hBdiff n (by omega), ← hTn]
      ring
  have hTailBound : ∀ m n : ℕ, 1 ≤ m → m ≤ n → |T n - T m| ≤ 3 * M * w (m + 1) := by
    intro m n hm hmn
    rw [hTdiff m n hm hmn, sum_by_parts B w m n hmn]
    have hw_pos : ∀ k : ℕ, 2 ≤ k → 0 < w k := fun k hk => by
      dsimp [w]
      exact one_div_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
    have hw_anti : ∀ a b : ℕ, 2 ≤ a → a ≤ b → w b ≤ w a := fun a b ha hab => by
      dsimp [w]
      have hlog_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
      exact one_div_le_one_div_of_le hlog_pos
        (Real.log_le_log (by positivity) (by exact_mod_cast hab))
    have h1 : |B n * w (n + 1)| ≤ M * w (m + 1) := by
      rw [abs_mul, abs_of_pos (hw_pos (n + 1) (by omega))]
      calc |B n| * w (n + 1) ≤ M * w (n + 1) := by gcongr; exact hBbound n
        _ ≤ M * w (m + 1) := by gcongr; exact hw_anti (m + 1) (n + 1) (by omega) (by omega)
    have h2 : |B m * w (m + 1)| ≤ M * w (m + 1) := by
      rw [abs_mul, abs_of_pos (hw_pos (m + 1) (by omega))]
      gcongr; exact hBbound m
    have h3 : |∑ d ∈ Finset.Ico m n, B (d + 1) * (w (d + 1) - w (d + 2))| ≤ M * w (m + 1) := by
      calc |∑ d ∈ Finset.Ico m n, B (d + 1) * (w (d + 1) - w (d + 2))|
          ≤ ∑ d ∈ Finset.Ico m n, |B (d + 1) * (w (d + 1) - w (d + 2))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ Finset.Ico m n, M * (w (d + 1) - w (d + 2)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            simp only [Finset.mem_Ico] at hd
            have hsub_nonneg : 0 ≤ w (d + 1) - w (d + 2) :=
              sub_nonneg.mpr (hw_anti (d + 1) (d + 2) (by omega) (by omega))
            rw [abs_mul, abs_of_nonneg hsub_nonneg]
            gcongr; exact hBbound (d + 1)
        _ = M * ∑ d ∈ Finset.Ico m n, (w (d + 1) - w (d + 2)) := (Finset.mul_sum _ _ _).symm
        _ = M * (w (m + 1) - w (n + 1)) := by
            congr 1
            exact sum_Ico_sub_succ (fun d => w (d + 1)) m n hmn
        _ ≤ M * w (m + 1) := by
            have hpos := (hw_pos (n + 1) (by omega)).le
            nlinarith
    have htri : |B n * w (n + 1) - B m * w (m + 1) +
        ∑ d ∈ Finset.Ico m n, B (d + 1) * (w (d + 1) - w (d + 2))| ≤
        |B n * w (n + 1)| + |B m * w (m + 1)| +
        |∑ d ∈ Finset.Ico m n, B (d + 1) * (w (d + 1) - w (d + 2))| := by
      calc _ ≤ |B n * w (n + 1) - B m * w (m + 1)| +
              |∑ d ∈ Finset.Ico m n, B (d + 1) * (w (d + 1) - w (d + 2))| := abs_add_le _ _
        _ ≤ (|B n * w (n + 1)| + |B m * w (m + 1)|) +
              |∑ d ∈ Finset.Ico m n, B (d + 1) * (w (d + 1) - w (d + 2))| := by
            gcongr; exact abs_sub _ _
    linarith
  have hw_zero : Tendsto (fun m : ℕ => 3 * M * w (m + 1)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun m : ℕ => Real.log ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
    have hinv : Tendsto (fun m : ℕ => w (m + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    simpa using hinv.const_mul (3 * M)
  have hcauchy : CauchySeq T := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at hw_zero
    obtain ⟨N₀, hN₀⟩ := hw_zero ε hε
    refine ⟨max 1 N₀, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hN1 : 1 ≤ max 1 N₀ := le_max_left _ _
    have hbound_eps : ∀ k : ℕ, max 1 N₀ ≤ k → 3 * M * w (k + 1) < ε := by
      intro k hk
      have h := hN₀ k ((le_max_right 1 N₀).trans hk)
      rw [Real.dist_eq, sub_zero] at h
      have hpos : 0 ≤ 3 * M * w (k + 1) := by
        have hw : 0 ≤ w (k + 1) := by
          dsimp [w]
          exact one_div_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 1)))
        positivity
      rw [abs_of_nonneg hpos] at h
      exact h
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      exact (hTailBound m n (hN1.trans hm) hmn).trans_lt (hbound_eps m hm)
    · exact (hTailBound n m (hN1.trans hn) hnm).trans_lt (hbound_eps n hn)
  exact cauchySeq_tendsto_of_complete hcauchy

/-- The non-prime prime-power terms of chi4(d) * Lambda(d) / (d * log d) are summable. -/
private lemma summable_nonprime_vonMangoldt :
    Summable (fun d : ℕ =>
      if 2 ≤ d ∧ ¬ d.Prime then
        chi4 d * ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log d)
      else 0) := by
  let g : ℕ → ℝ := fun d => if IsPrimePow d ∧ ¬ d.Prime then 1 / (d : ℝ) else 0
  have hg_nonneg : ∀ d, 0 ≤ g d := fun d => by
    dsimp [g]
    split_ifs <;> positivity
  have hg_sum_le : ∀ N : ℕ, ∑ d ∈ Finset.range N, g d ≤ 1 := by
    intro N
    have hsub : (Finset.range N).filter (fun d => IsPrimePow d ∧ ¬ d.Prime) ⊆
        (Finset.Ico 2 N ×ˢ Finset.Ico 2 N).image (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_range] at hd
      obtain ⟨hdN, hpp, hnp⟩ := hd
      rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, k, hp, hkpos, hpk⟩ := hpp
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1
        rw [pow_one] at hpk
        exact hnp (hpk ▸ hp)
      have hp2 : 2 ≤ p := hp.two_le
      have hpN : p < N := by
        have hle : p ≤ p ^ k := Nat.le_self_pow (by omega) p
        omega
      have hkN : k < N := by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
        omega
      refine Finset.mem_image.mpr ⟨(p, k), ?_, hpk⟩
      simp only [Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨hp2, hpN⟩, ⟨hk2, hkN⟩⟩
    have hstep1 : ∑ d ∈ Finset.range N, g d =
        ∑ d ∈ (Finset.range N).filter (fun d => IsPrimePow d ∧ ¬ d.Prime), (1 / (d : ℝ)) := by
      dsimp [g]
      rw [← Finset.sum_filter]
    rw [hstep1]
    calc ∑ d ∈ (Finset.range N).filter (fun d => IsPrimePow d ∧ ¬ d.Prime), (1 / (d : ℝ))
        ≤ ∑ d ∈ (Finset.Ico 2 N ×ˢ Finset.Ico 2 N).image (fun pk : ℕ × ℕ => pk.1 ^ pk.2),
            (1 / (d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ pk ∈ Finset.Ico 2 N ×ˢ Finset.Ico 2 N, (1 / ((pk.1 ^ pk.2 : ℕ) : ℝ)) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = ∑ p ∈ Finset.Ico 2 N, ∑ k ∈ Finset.Ico 2 N, (1 / (p : ℝ)) ^ k := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.cast_pow, one_div_pow]
      _ ≤ ∑ p ∈ Finset.Ico 2 N, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_Ico] at hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1
          have hppos : (0 : ℝ) < (p : ℝ) := by linarith
          have hp1pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have hgeom : (1 - 1 / (p : ℝ)) * ∑ k ∈ Finset.Ico 2 N, (1 / (p : ℝ)) ^ k ≤
              (1 / (p : ℝ)) ^ 2 := by
            have htel := geom_sum_Ico_two (1 / (p : ℝ)) N (by omega)
            rw [htel]
            have hnn : 0 ≤ (1 / (p : ℝ)) ^ N := by positivity
            linarith
          have h1m : 0 < 1 - 1 / (p : ℝ) := by
            rw [sub_pos, div_lt_one hppos]
            linarith
          have hdiv : ∑ k ∈ Finset.Ico 2 N, (1 / (p : ℝ)) ^ k ≤
              (1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ)) := (le_div_iff₀' h1m).mpr hgeom
          have hident : (1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ)) =
              1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
            field_simp
            ring
          linarith
      _ ≤ 1 := by
          by_cases hN2 : N ≤ 2
          · have hempty : Finset.Ico 2 N = ∅ := Finset.Ico_eq_empty (by omega)
            rw [hempty, Finset.sum_empty]
            norm_num
          · push Not at hN2
            rw [sum_Ico_two_inv_sub N hN2]
            have hnn : 0 ≤ 1 / ((N - 1 : ℕ) : ℝ) := by positivity
            linarith
  have hg_summable : Summable g := summable_of_sum_range_le hg_nonneg hg_sum_le
  refine Summable.of_norm_bounded hg_summable fun d => ?_
  rw [Real.norm_eq_abs]
  split_ifs with h
  · obtain ⟨hd2, hnp⟩ := h
    by_cases hpp : IsPrimePow d
    · dsimp [g]
      rw [if_pos ⟨hpp, hnp⟩]
      have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
      have hlogpos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      have hlam_le : ArithmeticFunction.vonMangoldt d ≤ Real.log (d : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      have hlam_nn : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hdpos hlogpos), abs_of_nonneg hlam_nn]
      calc |chi4 d| * ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log (d : ℝ))
          ≤ 1 * Real.log (d : ℝ) / ((d : ℝ) * Real.log (d : ℝ)) := by
            gcongr
            exact chi4_abs_le_one d
        _ = 1 / (d : ℝ) := by field_simp
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
      simp [hg_nonneg d]
  · simp [hg_nonneg d]

/-- Elementary logarithm approximation: |log(1 + t) - t| <= 2 * t^2 for |t| <= 1/2. -/
private lemma abs_log_one_add_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
  have ht1 : -(1 / 2 : ℝ) ≤ t := (abs_le.mp ht).1
  have ht2 : t ≤ 1 / 2 := (abs_le.mp ht).2
  have hpos : 0 < 1 + t := by linarith
  have hupper : Real.log (1 + t) ≤ t := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlower : t - 2 * t ^ 2 ≤ Real.log (1 + t) := by
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have hdiff : t - 2 * t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
      have h1 : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
      rw [h1]
      have h2 : t - t / (1 + t) = t ^ 2 / (1 + t) := by field_simp; ring
      have h3 : t ^ 2 / (1 + t) ≤ 2 * t ^ 2 := by
        rw [div_le_iff₀ hpos]
        have hsq : 0 ≤ t ^ 2 := sq_nonneg t
        nlinarith
      linarith
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- The difference between log(1 - chi4(p)/(p-1)) and -chi4(p)/p is summable over primes >= 3. -/
private lemma summable_log_diff :
    Summable (fun p : ℕ =>
      if 3 ≤ p ∧ p.Prime then
        Real.log (1 - chi4 p / ((p : ℝ) - 1)) + chi4 p / (p : ℝ)
      else 0) := by
  let err : ℕ → ℝ := fun p =>
    if 3 ≤ p ∧ p.Prime then
      Real.log (1 - chi4 p / ((p : ℝ) - 1)) + chi4 p / (p : ℝ)
    else 0
  have hsq : Summable (fun n : ℕ => (3 : ℝ) / ((n : ℝ) ^ 2)) := by
    simpa [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))).mul_left 3
  have hsq_shift : Summable (fun p : ℕ => (3 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
    have h1 := hsq.comp_injective (show Function.Injective (fun n : ℕ => n) from fun _ _ h => h)
    refine (summable_nat_add_iff 1).mp ?_
    simpa using hsq
  -- Bound err p for p >= 5; finitely many exceptions (p < 5) do not affect summability
  have h_ev : ∀ p : ℕ, 5 ≤ p → ‖err p‖ ≤ (3 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) := by
    intro p hp5
    rw [Real.norm_eq_abs]
    dsimp [err]
    split_ifs with hp
    · have hp3 : 3 ≤ p := by omega
      have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
      rw [hpm1]
      have hp1pos : (4 : ℝ) ≤ (p : ℝ) - 1 := by
        have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        linarith
      have hppos : (0 : ℝ) < (p : ℝ) := by linarith
      set t : ℝ := -chi4 p / ((p : ℝ) - 1)
      have ht_abs : |t| ≤ 1 / ((p : ℝ) - 1) := by
        dsimp [t]
        rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < (p : ℝ) - 1)]
        gcongr
        exact chi4_abs_le_one p
      have ht_half : |t| ≤ 1 / 2 := by
        refine ht_abs.trans ?_
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hlog := abs_log_one_add_sub_le ht_half
      have h1t : 1 - chi4 p / ((p : ℝ) - 1) = 1 + t := by dsimp [t]; ring
      rw [h1t]
      have hlin : |t + chi4 p / (p : ℝ)| ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
        have heq : t + chi4 p / (p : ℝ) = -chi4 p / ((p : ℝ) * ((p : ℝ) - 1)) := by
          dsimp [t]; field_simp; ring
        rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos hppos (by linarith))]
        calc |chi4 p| / ((p : ℝ) * ((p : ℝ) - 1))
            ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by gcongr; exact chi4_abs_le_one p
          _ ≤ 1 / (((p : ℝ) - 1) ^ 2) := by
              rw [sq]
              gcongr
              linarith
      have h2t2 : 2 * t ^ 2 ≤ 2 / ((p : ℝ) - 1) ^ 2 := by
        have hsq_le : t ^ 2 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
          rw [← sq_abs t]
          calc |t| ^ 2 ≤ (1 / ((p : ℝ) - 1)) ^ 2 := by gcongr
            _ = 1 / ((p : ℝ) - 1) ^ 2 := by rw [one_div_pow]
        calc 2 * t ^ 2 ≤ 2 * (1 / ((p : ℝ) - 1) ^ 2) := by linarith
          _ = 2 / ((p : ℝ) - 1) ^ 2 := by ring
      calc |Real.log (1 + t) + chi4 p / (p : ℝ)|
          = |(Real.log (1 + t) - t) + (t + chi4 p / (p : ℝ))| := by ring_nf
        _ ≤ |Real.log (1 + t) - t| + |t + chi4 p / (p : ℝ)| := abs_add_le _ _
        _ ≤ 2 * t ^ 2 + 1 / ((p : ℝ) - 1) ^ 2 := add_le_add hlog hlin
        _ ≤ 2 / ((p : ℝ) - 1) ^ 2 + 1 / ((p : ℝ) - 1) ^ 2 := by linarith
        _ = 3 / ((p : ℝ) - 1) ^ 2 := by ring
    · simp; positivity
  refine (summable_nat_add_iff 5).mp ?_
  have hdom : Summable (fun k : ℕ => (3 : ℝ) / (((k + 5 - 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff 5).mpr hsq_shift
  exact Summable.of_norm_bounded hdom fun k => h_ev (k + 5) (by omega)

end OMA.Proof_oeis_a071868_R1_H1

theorem OMA.solution : OMA.R_oeis_a071868_R1.H1 := by
  open OMA.Proof_oeis_a071868_R1_H1 in
  -- Step 1: Convergence of sum_{3 <= p <= N, p prime} chi4(p) / p
  obtain ⟨S_all, hS_all⟩ := tendsto_sum_chi4_vonMangoldt_div_log
  have hpp_sum := summable_nonprime_vonMangoldt
  have hS_pp : Tendsto (fun N : ℕ =>
      ∑ d ∈ Finset.range (N + 1),
        if 2 ≤ d ∧ ¬ d.Prime then
          chi4 d * ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log d)
        else 0) atTop (𝓝 (∑' d, if 2 ≤ d ∧ ¬ d.Prime then
          chi4 d * ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log d)
        else 0)) :=
    (hpp_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  set S_pp := ∑' d, if 2 ≤ d ∧ ¬ d.Prime then
    chi4 d * ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log d)
  else 0
  have hPrimeSum : Tendsto (fun N : ℕ =>
      ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, chi4 p / (p : ℝ)) atTop (𝓝 (S_all - S_pp)) := by
    have hdiff := hS_all.sub hS_pp
    refine hdiff.congr fun N => ?_
    -- Show the difference of the two partial sums equals the sum over odd primes in [3, N]
    have hsplit : ∑ d ∈ Finset.Icc 2 N,
          chi4 d * ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log d) -
        ∑ d ∈ Finset.range (N + 1),
          (if 2 ≤ d ∧ ¬ d.Prime then
            chi4 d * ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log d)
          else 0) =
        ∑ d ∈ (Finset.Icc 2 N).filter Nat.Prime,
          chi4 d * ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log d) := by
      have hrange : ∑ d ∈ Finset.range (N + 1),
            (if 2 ≤ d ∧ ¬ d.Prime then
              chi4 d * ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log d)
            else 0) =
          ∑ d ∈ (Finset.Icc 2 N).filter (fun d => ¬ d.Prime),
            chi4 d * ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log d) := by
        rw [← Finset.sum_filter]
        congr 1
        ext d
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, by omega⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h1, h3⟩
      rw [hrange]
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) Nat.Prime
        (fun d => chi4 d * ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log d))
      linarith
    rw [hsplit]
    have hsimp : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          chi4 p * ArithmeticFunction.vonMangoldt p / ((p : ℝ) * Real.log p) =
        ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, chi4 p / (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
      have hlog0 : Real.log (p : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.2.one_lt)).ne'
      field_simp
    rw [hsimp]
    -- Dropping p = 2 changes nothing since chi4 2 = 0
    refine (Finset.sum_subset (by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨⟨by omega, hx.1.2⟩, hx.2⟩) ?_).symm
    intro p hp hnot
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp hnot
    have hp_not3 : ¬ (3 ≤ p ∧ p ≤ N) := fun h => hnot ⟨h, hp.2⟩
    have hp2 : p = 2 := by omega
    subst hp2
    rw [chi4_even (by decide), zero_div]
  -- Step 2: Convergence of the log remainder sum
  have hlog_sum := summable_log_diff
  have hS_err : Tendsto (fun N : ℕ =>
      ∑ p ∈ Finset.range (N + 1),
        if 3 ≤ p ∧ p.Prime then
          Real.log (1 - chi4 p / ((p : ℝ) - 1)) + chi4 p / (p : ℝ)
        else 0) atTop (𝓝 (∑' p, if 3 ≤ p ∧ p.Prime then
          Real.log (1 - chi4 p / ((p : ℝ) - 1)) + chi4 p / (p : ℝ)
        else 0)) :=
    (hlog_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  set S_err := ∑' p, if 3 ≤ p ∧ p.Prime then
    Real.log (1 - chi4 p / ((p : ℝ) - 1)) + chi4 p / (p : ℝ)
  else 0
  have hLogSum : Tendsto (fun N : ℕ =>
      ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
        Real.log (1 - chi4 p / ((p : ℝ) - 1))) atTop (𝓝 (S_err - (S_all - S_pp))) := by
    have hsub := hS_err.sub hPrimeSum
    refine hsub.congr fun N => ?_
    have hrange : ∑ p ∈ Finset.range (N + 1),
          (if 3 ≤ p ∧ p.Prime then
            Real.log (1 - chi4 p / ((p : ℝ) - 1)) + chi4 p / (p : ℝ)
          else 0) =
        ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
          (Real.log (1 - chi4 p / ((p : ℝ) - 1)) + chi4 p / (p : ℝ)) := by
      rw [← Finset.sum_filter]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, by omega⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h1, h3⟩
    rw [hrange, Finset.sum_add_distrib]
    ring
  -- Step 3: Exponentiate to obtain constPartialProd N -> exp(L0) != 0
  refine ⟨Real.exp (S_err - (S_all - S_pp)), Real.exp_ne_zero _, ?_⟩
  have hexp := (Real.continuous_exp.continuousAt.tendsto).comp hLogSum
  refine hexp.congr fun N => ?_
  dsimp only [Function.comp_apply, OMA.S_oeis_a071868.constPartialProd]
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  rw [chi4_odd_prime hp.2 hp.1.1]
  have hpos : 0 < 1 - (-1 : ℝ) ^ ((p - 1) / 2) / ((p : ℝ) - 1) := by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
    have hden : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hnum : (-1 : ℝ) ^ ((p - 1) / 2) ≤ 1 := by
      rcases Nat.even_or_odd ((p - 1) / 2) with h | h
      · rw [h.neg_one_pow]
      · rw [h.neg_one_pow]; norm_num
    have hfrac : (-1 : ℝ) ^ ((p - 1) / 2) / ((p : ℝ) - 1) ≤ 1 / 2 := by
      calc (-1 : ℝ) ^ ((p - 1) / 2) / ((p : ℝ) - 1)
          ≤ 1 / ((p : ℝ) - 1) := by gcongr
        _ ≤ 1 / 2 := by gcongr
    linarith
  exact Real.exp_log hpos
