import OMAStatements.S_oeis_a080333

/-! Brockhaus’s conjecture for Sloane’s A080333, first formal proof in #47683,
shortened in #149674. We use the OEIS floor sum, as in the binary A080277
argument, and separate the top ternary place to bound the total remainder by n. -/

open OMA.S_oeis_a080333 Finset Filter

private theorem floorSum (n : ℕ) :
    a n = ∑ j ∈ range (Nat.log 3 n + 1), 3^j * (n / 3^j) := by
  have term (k) (hk : k ∈ Icc 1 n) : A080278 k =
      ∑ j ∈ range (Nat.log 3 n + 1), if 3^j ∣ k then 3^j else 0 := by
    obtain ⟨hk₀, hkn⟩ := mem_Icc.mp hk
    have bound := (padicValNat_le_nat_log (p := 3) k).trans (Nat.log_mono_right hkn)
    rw [← sum_filter]
    have h : (range (Nat.log 3 n + 1)).filter (fun j => 3^j ∣ k) =
        range (padicValNat 3 k + 1) := by
      ext j
      simp only [mem_filter, mem_range, padicValNat_dvd_iff_le (by omega : k ≠ 0)]
      omega
    simp [h, A080278, Nat.geomSum_eq (by decide : 2 ≤ 3)]
  rw [a, sum_congr rfl term, sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  rw [show Icc 1 n = Ioc 0 n from rfl, Nat.Ioc_filter_dvd_card_eq_div]

private theorem bounds (n : ℕ) (hn : n ≠ 0) :
    Nat.log 3 n * n ≤ a n ∧ a n ≤ (Nat.log 3 n + 1) * n := by
  let k := Nat.log 3 n
  have total : a n + ∑ j ∈ range (k+1), n % 3^j = (k+1)*n := by
    rw [floorSum, ← sum_add_distrib]
    simp [Nat.div_add_mod, k]
  have rem := sum_le_sum (s := range k) (fun j _ => (Nat.mod_lt n (by positivity : 0 < 3^j)).le)
  rw [Nat.geomSum_eq (by decide : 2 ≤ 3)] at rem
  have hp : 3^k ≤ n := Nat.pow_log_le_self 3 hn
  have top : n % 3^k ≤ n - 3^k := by
    rw [Nat.mod_eq_sub_mod hp]
    exact Nat.mod_le _ _
  rw [sum_range_succ, Nat.add_mul, Nat.one_mul] at total
  change k*n ≤ a n ∧ a n ≤ (k+1)*n
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a080333.main := by
  let L (n : ℕ) := Real.logb 3 n
  have grow : Tendsto L atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 3)).comp tendsto_natCast_atTop_atTop
  have bound (n : ℕ) (hn : 2 ≤ n) :
      1 - 1 / L n ≤ (a n : ℝ) / (n * L n) ∧ (a n : ℝ) / (n * L n) ≤ 1 + 1 / L n := by
    have hn' : 0 < (n:ℝ) := by positivity
    have hL : 0 < L n := Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
    have lo := Real.natLog_le_logb n 3
    have hi : L n < (Nat.log 3 n : ℝ) + 1 := by
      rw [← Real.natFloor_logb_natCast]
      exact Nat.lt_floor_add_one _
    obtain ⟨hl, hu⟩ := bounds n (by omega)
    have u : (a n : ℝ) ≤ ((Nat.log 3 n : ℝ) + 1)*n := by exact_mod_cast hu
    have l : (Nat.log 3 n : ℝ) * n ≤ a n := by exact_mod_cast hl
    change (Nat.log 3 n : ℝ) ≤ L n at lo
    have cancel (c : ℝ) : c / L n * (n * L n) = c*n := by field_simp
    constructor
    · rw [le_div_iff₀ (mul_pos hn' hL), sub_mul, one_mul, cancel]
      nlinarith [mul_lt_mul_of_pos_right hi hn']
    · rw [div_le_iff₀ (mul_pos hn' hL), add_mul, one_mul, cancel]
      nlinarith [mul_le_mul_of_nonneg_right lo hn'.le]
  simp_rw [mul_div_assoc]
  change Tendsto (fun n : ℕ => (a n : ℝ) / (n * L n)) atTop (nhds 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (grow.const_div_atTop 1))
    (by simpa using (tendsto_const_nhds (x := (1:ℝ))).add (grow.const_div_atTop 1))
  · filter_upwards [eventually_ge_atTop 2] with n hn
    simpa only [one_div] using (bound n hn).1
  · filter_upwards [eventually_ge_atTop 2] with n hn
    simpa only [one_div] using (bound n hn).2
