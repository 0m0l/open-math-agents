import OMAStatements.S_mo_185385

/-! Vaughan's identity with independent integer cutoffs and bounds on the coefficients. -/

namespace RoughBV
open Finset ArithmeticFunction

noncomputable def initial (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

theorem initial_apply (U n : ℕ) (f : ArithmeticFunction ℝ) :
    initial U f n = if n ≤ U then f n else 0 := rfl

noncomputable def muPart (U : ℕ) := initial U (moebius : ArithmeticFunction ℝ)
noncomputable def psiPart (V : ℕ) := initial V vonMangoldt
noncomputable def typeOne (U V : ℕ) := muPart U * psiPart V
noncomputable def typeTwo (U : ℕ) : ArithmeticFunction ℝ :=
  muPart U * (zeta : ArithmeticFunction ℝ) - 1

theorem vaughan (U V : ℕ) :
    vonMangoldt = psiPart V + muPart U * ArithmeticFunction.log -
      typeOne U V * (zeta : ArithmeticFunction ℝ) -
      typeTwo U * (vonMangoldt - psiPart V) := by
  unfold typeOne typeTwo
  rw [← vonMangoldt_mul_zeta]
  ring

theorem muPart_abs (U n : ℕ) : |muPart U n| ≤ 1 := by
  rw [muPart, initial_apply]
  split_ifs
  · rw [intCoe_apply]
    exact_mod_cast (abs_moebius_le_one (n := n))
  · simp

theorem psiPart_bounds (V n : ℕ) : 0 ≤ psiPart V n ∧ psiPart V n ≤ vonMangoldt n := by
  rw [psiPart, initial_apply]
  split_ifs <;> simp [vonMangoldt_nonneg]

theorem typeOne_support {U V n : ℕ} (h : U * V < n) : typeOne U V n = 0 := by
  rw [typeOne, mul_apply]
  apply sum_eq_zero
  intro d hd
  have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
  rw [muPart, psiPart, initial_apply, initial_apply]
  split_ifs with hu hv
  · exact False.elim (h.not_ge (he ▸ Nat.mul_le_mul hu hv))
  all_goals simp

theorem typeOne_abs (U V n : ℕ) : |typeOne U V n| ≤ Real.log n := by
  rw [typeOne, mul_apply]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ d ∈ n.divisorsAntidiagonal, vonMangoldt d.2 := by
      apply sum_le_sum
      intro d _
      rw [abs_mul, abs_of_nonneg (psiPart_bounds V d.2).1]
      exact (mul_le_of_le_one_left (psiPart_bounds V d.2).1
        (muPart_abs U d.1)).trans (psiPart_bounds V d.2).2
    _ = Real.log n := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ j => vonMangoldt j), vonMangoldt_sum]

theorem typeTwo_apply (U n : ℕ) :
    typeTwo U n = (∑ d ∈ n.divisors, muPart U d) - (1 : ArithmeticFunction ℝ) n := by
  change (muPart U * (zeta : ArithmeticFunction ℝ)) n - _ = _
  rw [coe_mul_zeta_apply]

theorem typeTwo_support {U n : ℕ} (h : n ≤ U) : typeTwo U n = 0 := by
  rw [typeTwo_apply, sub_eq_zero]
  calc
    _ = ∑ d ∈ n.divisors, (moebius : ArithmeticFunction ℝ) d := by
      apply sum_congr rfl
      intro d hd
      rw [muPart, initial_apply, if_pos ((Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1).trans h)]
    _ = _ := by rw [← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta]

theorem typeTwo_abs (U n : ℕ) : |typeTwo U n| ≤ (n.divisors.card : ℝ) := by
  by_cases h : n = 1
  · subst n
    rw [typeTwo_apply, Nat.divisors_one, sum_singleton, one_one, muPart, initial_apply]
    split_ifs <;> norm_num [intCoe_apply]
  rw [typeTwo_apply, one_apply_ne h, sub_zero]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa using (sum_le_sum (s := n.divisors) fun d _ => muPart_abs U d)

theorem tail_apply (V n : ℕ) :
    (vonMangoldt - psiPart V) n = if V < n then vonMangoldt n else 0 := by
  change vonMangoldt n - psiPart V n = _
  rw [psiPart, initial_apply]
  split_ifs <;> first | omega | simp_all

noncomputable def twist (w : ℕ → ℂ) (y : ℕ) (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ n ∈ range (y + 1), (f n : ℂ) * w n

theorem twist_add (w : ℕ → ℂ) (y : ℕ) (f g : ArithmeticFunction ℝ) :
    twist w y (f + g) = twist w y f + twist w y g := by
  simp [twist, add_mul, sum_add_distrib]

theorem twist_sub (w : ℕ → ℂ) (y : ℕ) (f g : ArithmeticFunction ℝ) :
    twist w y (f - g) = twist w y f - twist w y g := by
  have h (n : ℕ) : (f - g) n = f n - g n := rfl
  simp [twist, h, sub_mul, sum_sub_distrib]

theorem vaughan_twist (w : ℕ → ℂ) (y U V : ℕ) :
    twist w y vonMangoldt = twist w y (psiPart V) +
      twist w y (muPart U * ArithmeticFunction.log) -
      twist w y (typeOne U V * (zeta : ArithmeticFunction ℝ)) -
      twist w y (typeTwo U * (vonMangoldt - psiPart V)) := by
  conv_lhs => rw [vaughan U V, twist_sub, twist_sub, twist_add]

end RoughBV

/-! First moments for truncated Möbius sums with a coprimality restriction. -/

namespace RoughBV
open Finset ArithmeticFunction

noncomputable def mob (n : ℕ) : ℝ := (moebius n : ℝ)

theorem mob_abs (n : ℕ) : |mob n| ≤ 1 := by
  unfold mob
  exact_mod_cast (abs_moebius_le_one (n := n))

noncomputable def truncated (D T n : ℕ) : ℝ :=
  ∑ v ∈ Icc 1 T, if v ∣ n ∧ v.Coprime D then mob v else 0

theorem coprime_divisors {n : ℕ} (hn : 0 < n) (D : ℕ) :
    ∃ r : ℕ, (n.divisors.filter fun v => v.Coprime D) = r.divisors := by
  let s := n.divisors.filter fun v => v.Coprime D
  have hs : s.Nonempty := ⟨1, mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨one_dvd _, hn.ne'⟩, Nat.coprime_one_left _⟩⟩
  let r := s.max' hs
  obtain ⟨hr, hc⟩ := mem_filter.mp (show r ∈ s from max'_mem _ _)
  have hd := (Nat.mem_divisors.mp hr).1
  have hr0 := Nat.pos_of_dvd_of_pos hd hn
  refine ⟨r, ?_⟩
  ext v
  rw [Nat.mem_divisors, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hv,_⟩, hv'⟩
    have hl : v.lcm r ∈ s := mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.lcm_dvd hv hd, hn.ne'⟩, (hv'.mul_left hc).of_dvd_left (Nat.lcm_dvd_mul _ _)⟩
    have he : v.lcm r = r := le_antisymm (le_max' _ _ hl)
      (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (Nat.lcm_dvd hv hd) hn) (Nat.dvd_lcm_right _ _))
    exact ⟨he ▸ Nat.dvd_lcm_left v r, hr0.ne'⟩
  · rintro ⟨hv,_⟩
    exact ⟨⟨hv.trans hd, hn.ne'⟩, hc.of_dvd_left hv⟩

theorem truncated_full {T n : ℕ} (hn : n ∈ Icc 1 T) (D : ℕ) : |truncated D T n| ≤ 1 := by
  obtain ⟨hn0, hnT⟩ := mem_Icc.mp hn
  have he : (Icc 1 T).filter (fun v => v ∣ n ∧ v.Coprime D) =
      n.divisors.filter (fun v => v.Coprime D) := by
    ext v
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨⟨h.2.1, Nat.ne_of_gt hn0⟩, h.2.2⟩
    · rintro ⟨⟨hv,_⟩,hc⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hv hn0, (Nat.le_of_dvd hn0 hv).trans hnT⟩, hv, hc⟩
  obtain ⟨r,hr⟩ := coprime_divisors hn0 D
  rw [truncated, ← sum_filter, he, hr]
  change |∑ v ∈ r.divisors, (moebius : ArithmeticFunction ℝ) v| ≤ 1
  rw [← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta, one_apply]
  split_ifs <;> simp

theorem sum_dvd_eq (X T : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ Icc 1 X, ∑ v ∈ Icc 1 T, if v ∣ n then w v else 0) =
      ∑ v ∈ Icc 1 T, (↑(X / v) : ℝ) * w v := by
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have he : (Icc 1 X).filter (fun n => v ∣ n) =
      (range X.succ).filter (fun n => n ≠ 0 ∧ v ∣ n) := by
    ext i
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  rw [← sum_filter, he, sum_const, Nat.card_multiples', nsmul_eq_mul]

noncomputable def truncatedAvg (D T : ℕ) : ℝ :=
  ∑ v ∈ Icc 1 T, (if v.Coprime D then mob v else 0) / v

theorem truncated_approx (D T X : ℕ) :
    |(∑ n ∈ Icc 1 X, truncated D T n) - X * truncatedAvg D T| ≤ T := by
  let w := fun v => if Nat.Coprime v D then mob v else 0
  have he (n : ℕ) : truncated D T n =
      ∑ v ∈ Icc 1 T, if v ∣ n then w v else 0 := by simp [truncated, w, ite_and]
  simp_rw [he]
  rw [sum_dvd_eq, truncatedAvg, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _v ∈ Icc 1 T, (1 : ℝ) := by
      apply sum_le_sum
      intro v _
      have hw : |w v| ≤ 1 := by unfold w; split_ifs; exact mob_abs _; simp
      have hh : |(↑(X / v) : ℝ) - (X : ℝ) / v| ≤ 1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr Nat.cast_div_le), ← Nat.floor_div_eq_div (K := ℝ)]
        linarith [Nat.lt_floor_add_one ((X : ℝ) / v)]
      change |(↑(X / v) : ℝ) * w v - X * (w v / v)| ≤ 1
      rw [show (X : ℝ) * (w v / v) = (X : ℝ) / v * w v by ring,
        ← sub_mul, abs_mul]
      exact mul_le_one₀ hh (abs_nonneg _) hw
    _ = _ := by simp

theorem truncated_bound (D T X : ℕ) :
    |∑ n ∈ Icc 1 X, truncated D T n| ≤ 3 * X := by
  by_cases h : X ≤ T
  · refine (abs_sum_le_sum_abs ..).trans ?_
    have he := sum_le_sum (s := Icc 1 X) fun n hn =>
      truncated_full (T := T) (n := n) (Icc_subset_Icc_right h hn) D
    simp at he
    linarith
  have hT : 0 < T ∨ T = 0 := by omega
  rcases hT with hT | rfl
  · have hf : (∑ n ∈ Icc 1 T, |truncated D T n|) ≤ T := by
      simpa using sum_le_sum (s := Icc 1 T) fun n hn => truncated_full hn D
    have ht := (abs_sum_le_sum_abs ..).trans hf
    have hav : |truncatedAvg D T| ≤ 2 := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (T : ℝ))
      rw [← abs_of_pos (by positivity : 0 < (T : ℝ))]
      have he := abs_le.mp (truncated_approx D T T)
      have hh := abs_le.mp ht
      rw [← abs_mul, abs_le, abs_of_pos (by positivity : 0 < (T : ℝ))]
      constructor <;> linarith
    have hh := mul_le_mul_of_nonneg_left hav (Nat.cast_nonneg (α := ℝ) X)
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X), ← abs_mul] at hh
    have he := abs_le.mp (truncated_approx D T X)
    have hb := abs_le.mp hh
    have hx : (T : ℝ) ≤ X := by exact_mod_cast (le_of_not_ge h)
    rw [abs_le]
    constructor <;> linarith [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X)]
  · simp [truncated]

end RoughBV

/-! Explicit lower bounds for the constants in the rough moduli estimate. -/

namespace RoughBV
open Finset Real OMA.S_mo_185385 Filter

theorem psi_range (y : ℕ) :
    (∑ n ∈ range (y + 1), ArithmeticFunction.vonMangoldt n) = Chebyshev.psi y := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  congr 1
  ext i
  simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem a0_lower : 1.036 < a0 := by
  have hlcm : (2 : ℕ) ^ 169 < Nat.lcmUpto 113 := by decide +kernel
  have hl : (2 : ℝ) ^ 169 < ↑(Nat.lcmUpto 113) := by exact_mod_cast hlcm
  have h := Real.log_lt_log (by positivity) hl
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold a0
  rw [psi_range 113, Chebyshev.psi_eq_log_lcmUpto]
  linarith [Real.log_two_gt_d9]

private noncomputable def increment (p : ℕ) : ℝ :=
  if p.Prime then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0

private theorem increment_nonneg (p : ℕ) : 0 ≤ increment p := by
  unfold increment
  split_ifs with hp
  · have : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))
  · exact le_rfl

private theorem increment_sum : Summable increment := by
  refine Summable.of_nonneg_of_le increment_nonneg ?_
    (((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).mul_left 2)
  intro p
  unfold increment
  split_ifs with hp
  · have h : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have h' : 0 < (p : ℝ) - 1 := by linarith
    rw [← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  · positivity

theorem e0_prod_lower (s : Finset ℕ) :
    (∏ p ∈ s, if p.Prime then 1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 1) ≤ e0 := by
  have hi (p : ℕ) : (if p.Prime then 1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 1) =
      1 + increment p := by simp [increment, apply_ite (fun x : ℝ => 1 + x)]
  unfold e0
  simp_rw [hi]
  apply ge_of_tendsto (Real.multipliable_one_add_of_summable increment_sum).hasProd
  filter_upwards [eventually_ge_atTop s] with t ht
  exact prod_le_prod_of_subset_of_one_le ht (fun p _ => by linarith [increment_nonneg p])
    (fun p _ _ => by linarith [increment_nonneg p])

set_option maxHeartbeats 2000000 in
theorem e0_lower : 1.94 < e0 := by
  apply lt_of_lt_of_le _ (e0_prod_lower
    {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})
  norm_num [prod_insert]

theorem c0_lower : 45.39 < c0 := by
  have h2 : 0.693 < log 2 := by linarith [log_two_gt_d9]
  have hu : log 2 ≤ 0.694 := by linarith [log_two_lt_d9]
  have hp : 0 < log 2 := by linarith
  have hs : 1.017 ≤ √a0 :=
    (le_sqrt (by norm_num) (by linarith [a0_lower])).mpr (by linarith [a0_lower])
  have hpow : 64 * 1.414 ≤ Real.rpow 2 (13 / 2) := by
    change _ ≤ (2 : ℝ) ^ (13 / 2 : ℝ)
    rw [show (13 / 2 : ℝ) = (↑(6 : ℕ) : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    norm_num
    have h : 1.414 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  have hq : 0 < log (4 / 3) := log_pos (by norm_num)
  have hl : 0.693 ≤ log (log 2 / log (4 / 3)) := by
    refine h2.le.trans (log_le_log (by norm_num) ((le_div_iff₀ hq).mpr ?_))
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)]
  unfold c0
  refine lt_of_lt_of_le (b := 64 * 1.414 / (9 * 3.142 * 0.694) *
    (1 / 3 + 3 / (2 * 0.694)) * ((2 + 0.693) / 0.694) * 1.017) (by norm_num) ?_
  have hpi : π ≤ 3.142 := by linarith [pi_lt_d4]
  have hlog : 0 < log (log 2 / log (4 / 3)) := by linarith
  gcongr

theorem c1_lower : 111 < c1 := by
  unfold c1
  nlinarith [e0_lower, c0_lower]

theorem c2_lower : 320 < c2 := by
  unfold c2
  have h : 0 < log 2 := log_pos one_lt_two
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ h]
  linarith [log_two_lt_d9, c1_lower]

end RoughBV

/-! Reciprocal totient sums with the Euler product from the statement. -/

namespace RoughBV
open Finset Real OMA.S_mo_185385

private noncomputable def wt (s : Finset ℕ) : ℝ := ∏ p ∈ s, ((p : ℝ) - 1)⁻¹
private def modulus (s : Finset ℕ) := ∏ p ∈ s, p

private theorem wt_nonneg {N : ℕ} {s : Finset ℕ} (hs : s ∈ N.primesLE.powerset) :
    0 ≤ wt s := by
  refine prod_nonneg fun p hp => inv_nonneg.mpr (sub_nonneg.mpr ?_)
  exact_mod_cast (Nat.mem_primesLE.mp (mem_powerset.mp hs hp)).2.one_lt.le

private theorem modulus_pos {N : ℕ} {s : Finset ℕ} (hs : s ∈ N.primesLE.powerset) :
    0 < modulus s :=
  prod_pos fun _ hp => (Nat.mem_primesLE.mp (mem_powerset.mp hs hp)).2.pos

private theorem inv_totient_expansion (q : ℕ) :
    (q.totient : ℝ)⁻¹ = ∑ s ∈ q.primeFactors.powerset, wt s * (q : ℝ)⁻¹ := by
  have hq : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv] using congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  rw [hq, mul_inv, ← prod_inv_distrib, mul_comm, ← sum_mul]
  unfold wt
  rw [← prod_one_add]
  congr 1
  apply prod_congr rfl
  intro p hp
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hd : 0 < (p : ℝ) - 1 := by linarith
  rw [← one_div, ← one_div (p : ℝ), ← div_self (show (p : ℝ) ≠ 0 by positivity)]
  field_simp
  ring

private theorem harmonic_multiples (N d : ℕ) (hd : 0 < d) :
    ∑ q ∈ Icc 1 N with d ∣ q, (q : ℝ)⁻¹ ≤
      (d : ℝ)⁻¹ * (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
  let f := fun k : ℕ => (d : ℝ)⁻¹ * (↑((k : ℚ)⁻¹) : ℝ)
  have hsub : Icc 1 (N / d) ⊆ Icc 1 N := Icc_subset_Icc_right (Nat.div_le_self _ _)
  refine le_trans (b := ∑ k ∈ Icc 1 (N / d), f k) ?_
    (sum_le_sum_of_subset_of_nonneg hsub (by intros; unfold f; positivity))
  apply le_of_eq
  symm
  apply sum_bij' (fun k _ => d * k) (fun q _ => q / d)
  · intro k hk
    obtain ⟨h1, h2⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd h1,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h2⟩, dvd_mul_right _ _⟩
  · intro q hq
    obtain ⟨hq, hdq⟩ := mem_filter.mp hq
    obtain ⟨hl, hu⟩ := mem_Icc.mp hq
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hdq) hd, Nat.div_le_div_right hu⟩
  · intro k _
    exact Nat.mul_div_cancel_left k hd
  · intro q hq
    exact Nat.mul_div_cancel' (mem_filter.mp hq).2
  · intro k _
    simp [f, mul_comm]

private theorem wt_sum (N : ℕ) :
    (∑ s ∈ N.primesLE.powerset, wt s * (modulus s : ℝ)⁻¹) ≤ e0 := by
  refine le_trans (le_of_eq ?_) (e0_prod_lower N.primesLE)
  calc
    _ = ∑ s ∈ N.primesLE.powerset, ∏ p ∈ s, 1 / ((p : ℝ) * (p - 1 : ℝ)) := by
      apply sum_congr rfl
      intro s _
      unfold wt modulus
      rw [Nat.cast_prod, ← prod_inv_distrib, ← prod_mul_distrib]
      apply prod_congr rfl
      intro p _
      simp [mul_comm]
    _ = _ := by
      rw [← prod_one_add]
      apply prod_congr rfl
      intro p hp
      rw [if_pos (Nat.mem_primesLE.mp hp).2]

theorem totient_sum (N : ℕ) :
    (∑ q ∈ Icc 1 N, (q.totient : ℝ)⁻¹) ≤ e0 * (harmonic N : ℝ) := by
  have hn : 0 ≤ (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    exact sum_nonneg fun _ _ => by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (wt_sum N) hn)
  rw [sum_mul]
  calc
    _ ≤ ∑ q ∈ Icc 1 N, ∑ s ∈ N.primesLE.powerset,
        if modulus s ∣ q then wt s * (q : ℝ)⁻¹ else 0 := by
      refine sum_le_sum fun q hq => ?_
      rw [inv_totient_expansion, ← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro s hs
        have h := mem_powerset.mp hs
        refine mem_filter.mpr ⟨mem_powerset.mpr ?_,
          (prod_dvd_prod_of_subset _ _ id h).trans (Nat.prod_primeFactors_dvd q)⟩
        intro p hp
        have hp' := Nat.mem_primeFactors.mp (h hp)
        exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hp'.2.2)
          hp'.2.1).trans (mem_Icc.mp hq).2, hp'.1⟩
      · intro s hs _
        exact mul_nonneg (wt_nonneg (mem_filter.mp hs).1) (by positivity)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun s hs => ?_
      rw [← sum_filter, ← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (harmonic_multiples N _ (modulus_pos hs)) (wt_nonneg hs)

theorem totient_sum_log {Q : ℝ} (hQ : 1 ≤ Q) :
    (∑ q ∈ Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹) ≤ e0 * (1 + log Q) :=
  (totient_sum _).trans (mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log Q hQ)
    (by linarith [e0_lower]))

end RoughBV

/-! Finite cutoffs, signed errors and decreasing weights. -/

namespace RoughBV
open Finset Real OMA.S_mo_185385

noncomputable def coeff (q a n : ℕ) : ℝ :=
  (if n % q = a then 1 else 0) - 1 / (q.totient : ℝ)

theorem abs_coeff {q : ℕ} (hq : 0 < q) (a n : ℕ) : |coeff q a n| ≤ 1 := by
  have ht : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast (Nat.totient_pos.mpr hq)
  have h : 1 / (q.totient : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < q.totient)]
    simpa using ht
  have hp : 0 ≤ 1 / (q.totient : ℝ) := by positivity
  unfold coeff
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

noncomputable def err (w : ℕ → ℝ) (q a y : ℕ) : ℝ :=
  ∑ n ∈ range (y + 1), coeff q a n * w n

theorem err_eq (w : ℕ → ℝ) (q a y : ℕ) :
    err w q a y =
      (∑ n ∈ (range (y + 1)).filter (fun n => n % q = a), w n) -
        (∑ n ∈ range (y + 1), w n) / (q.totient : ℝ) := by
  simp [err, coeff, sub_mul, sum_sub_distrib, sum_filter, ite_mul, sum_div]
  simp [div_eq_mul_inv, mul_comm]

theorem discrepancy_le {w : ℕ → ℝ} {x B : ℝ} {q : ℕ} (hB : 0 ≤ B)
    (h : ∀ y a : ℕ, 2 ≤ y → y ≤ ⌊x⌋₊ → a < q → a.Coprime q → |err w q a y| ≤ B) :
    discrepancy w x q ≤ B := by
  apply Real.sSup_le _ hB
  rintro _ ⟨y, a, hy, hx, ha, hc, rfl⟩
  rw [← err_eq]
  exact h y a hy hx ha hc

theorem abs_err_le {w : ℕ → ℝ} {x : ℝ} {q a y : ℕ}
    (hy : 2 ≤ y) (hx : y ≤ ⌊x⌋₊) (ha : a < q) (hc : a.Coprime q) :
    |err w q a y| ≤ discrepancy w x q := by
  rw [err_eq]
  unfold discrepancy
  refine le_csSup ?_ ?_
  swap
  · exact ⟨y, a, hy, hx, ha, hc, rfl⟩
  apply Set.Finite.bddAbove
  apply Set.Finite.subset
    (((range (⌊x⌋₊ + 1) ×ˢ range q).finite_toSet).image
      (fun p : ℕ × ℕ => |err w q p.2 p.1|))
  rintro _ ⟨n, b, _, hn, hb, _, rfl⟩
  exact ⟨(n, b), by simp [hb, Nat.lt_succ_of_le hn], by simp [err_eq]⟩

theorem discrepancy_nonneg (w : ℕ → ℝ) {x : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : 2 ≤ q) :
    0 ≤ discrepancy w x q := by
  have h : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  exact (abs_nonneg _).trans (abs_err_le (w := w) le_rfl h (show 1 < q from hq)
    (Nat.coprime_one_left q))

theorem abs_err_le_mass {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {q : ℕ}
    (hq : 0 < q) (a y : ℕ) : |err w q a y| ≤ ∑ n ∈ range (y + 1), w n := by
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun n _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw n)]
  exact mul_le_of_le_one_left (hw n) (abs_coeff hq a n)

theorem decreasing_weight {f g : ℕ → ℝ} {y : ℕ} {B : ℝ} (hf : Antitone f)
    (hf0 : ∀ n, 0 ≤ f n) (hg : ∀ z ≤ y, |∑ n ∈ range (z + 1), g n| ≤ B) :
    |∑ n ∈ range (y + 1), f n * g n| ≤ f 0 * B := by
  have h := sum_range_by_parts f g (y + 1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at h
  rw [h]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (hf0 y)]
  calc
    _ ≤ f y * B + ∑ i ∈ range y, (f i - f (i + 1)) * B := by
      refine add_le_add (mul_le_mul_of_nonneg_left (hg y le_rfl) (hf0 y)) ?_
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
      have hi' := hf (Nat.le_succ i)
      rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hi'), neg_sub]
      exact mul_le_mul_of_nonneg_left (hg _ (mem_range.mp hi).le) (sub_nonneg.mpr hi')
    _ = _ := by rw [← sum_mul, sum_range_sub']; ring

noncomputable def moduli (A Q : ℝ) : Finset ℕ := by
  classical
  exact (Icc 2 ⌊Q⌋₊).filter (fun q => ∀ p : ℕ, p.Prime → p ∣ q → A < (p : ℝ))

open scoped Classical in
theorem moduli_two {A Q : ℝ} {q : ℕ} (hq : q ∈ moduli A Q) : 2 ≤ q :=
  (mem_Icc.mp (mem_filter.mp hq).1).1

open scoped Classical in
theorem moduli_card {A Q : ℝ} (hQ : 0 ≤ Q) : ((moduli A Q).card : ℝ) ≤ Q := by
  refine le_trans ?_ (Nat.floor_le hQ)
  norm_cast
  refine (card_le_card (filter_subset _ _)).trans ?_
  rw [Nat.card_Icc]
  omega

theorem total_eq (w : ℕ → ℝ) (x A Q : ℝ) :
    totalError w x A Q = ∑ q ∈ moduli A Q, discrepancy w x q := rfl

end RoughBV

/-! Reduction of the prime-counting inequality to the von Mangoldt inequality. -/

namespace RoughBV
open Finset Real OMA.S_mo_185385
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)

noncomputable def thetaWeight (n : ℕ) : ℝ := if n.Prime then log n else 0
noncomputable def lowerWeight (n : ℕ) : ℝ := 1 / log (max 2 (n : ℝ))
noncomputable def primeWeight (n : ℕ) : ℝ := if n.Prime then 1 else 0

theorem theta_range (y : ℕ) :
    (∑ n ∈ range (y + 1), thetaWeight n) = Chebyshev.theta y := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, sum_filter]
  have h : range (y + 1) = Icc 0 y := by ext; simp
  rw [h]
  rfl

theorem thetaWeight_le (n : ℕ) : thetaWeight n ≤ vonMangoldt n := by
  unfold thetaWeight
  split_ifs with hp
  · exact (vonMangoldt_apply_prime hp).symm.le
  · exact vonMangoldt_nonneg

theorem theta_err {x : ℝ} {q a z : ℕ} (ha : a < q) (hc : a.Coprime q)
    (hz : 2 ≤ z) (hzx : z ≤ ⌊x⌋₊) (hx : 2 ≤ x) :
    |err thetaWeight q a z| ≤ discrepancy (fun n => vonMangoldt n) x q +
      2 * √x * log x := by
  have hg := abs_err_le_mass (w := fun n => vonMangoldt n - thetaWeight n)
    (fun n => sub_nonneg.mpr (thetaWeight_le n)) (Nat.zero_lt_of_lt ha) a z
  rw [sum_sub_distrib, psi_range, theta_range] at hg
  simp only [err, mul_sub, sum_sub_distrib] at hg
  have hzy : (z : ℝ) ≤ x := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hzx
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hl : Chebyshev.psi z - Chebyshev.theta z ≤ 2 * √x * log x := by
    refine (Chebyshev.psi_sub_theta_le hz1).trans ?_
    have : 0 ≤ log z := log_nonneg hz1
    gcongr
  have h := abs_err_le (w := fun n => vonMangoldt n) hz hzx ha hc
  have hdiff : |err (fun n => vonMangoldt n) q a z - err thetaWeight q a z| ≤
      2 * √x * log x := hg.trans hl
  have htri := abs_sub_abs_le_abs_sub (err thetaWeight q a z)
    (err (fun n => vonMangoldt n) q a z)
  rw [abs_sub_comm (err thetaWeight q a z)] at htri
  linarith

private theorem lowerWeight_pos (n : ℕ) : 0 < lowerWeight n :=
  one_div_pos.mpr (log_pos (lt_of_lt_of_le one_lt_two (le_max_left _ _)))

private theorem lowerWeight_anti : Antitone lowerWeight := by
  intro i j hij
  have h : 1 < max 2 (i : ℝ) := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  exact one_div_le_one_div_of_le (log_pos h)
    (log_le_log (by linarith) (max_le_max le_rfl (by exact_mod_cast hij)))

theorem prime_eq (n : ℕ) : primeWeight n = lowerWeight n * thetaWeight n := by
  unfold primeWeight thetaWeight lowerWeight
  split_ifs with hp
  · have h : 2 ≤ (n : ℝ) := by exact_mod_cast hp.two_le
    rw [max_eq_right h, one_div, inv_mul_cancel₀ (log_pos (by linarith : (1 : ℝ) < n)).ne']
  · simp

theorem prime_discrepancy {x : ℝ} {q : ℕ} (hx : 2 ≤ x) (hq : 2 ≤ q) :
    discrepancy primeWeight x q ≤ (1 / log 2) *
      (discrepancy (fun n => vonMangoldt n) x q + 2 * √x * log x) := by
  have hd := discrepancy_nonneg (fun n => vonMangoldt n) hx hq
  have hx' : 0 ≤ log x := log_nonneg (by linarith)
  have hl : 0 < log 2 := log_pos one_lt_two
  apply discrepancy_le (by positivity)
  intro y a _ hy ha hc
  have ht : ∀ z ≤ y, |err thetaWeight q a z| ≤
      discrepancy (fun n => vonMangoldt n) x q + 2 * √x * log x := by
    intro z hz
    by_cases h : 2 ≤ z
    · exact theta_err ha hc h (hz.trans hy) hx
    have hs : err thetaWeight q a z = 0 := by
      interval_cases z <;> simp [err, thetaWeight, sum_range_succ]
    rw [hs, abs_zero]
    positivity
  have hs := decreasing_weight (g := fun n => coeff q a n * thetaWeight n)
    lowerWeight_anti (fun i => (lowerWeight_pos i).le) ht
  rw [show lowerWeight 0 = 1 / log 2 by norm_num [lowerWeight]] at hs
  refine le_trans (le_of_eq ?_) hs
  unfold err
  congr 1
  apply sum_congr rfl
  intro n _
  rw [prime_eq, mul_left_comm]

theorem prime_total {x Q : ℝ} (hx : 2 ≤ x) (hQ : 0 ≤ Q) (A : ℝ) :
    totalError primeWeight x A Q ≤ (1 / log 2) *
      (totalError (fun n => vonMangoldt n) x A Q + Q * (2 * √x * log x)) := by
  rw [total_eq, total_eq]
  refine (sum_le_sum fun q hq => prime_discrepancy hx (moduli_two hq)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hl := log_pos (show (1 : ℝ) < 2 by norm_num)
  have hx' : 0 ≤ log x := log_nonneg (by linarith)
  gcongr
  exact moduli_card hQ

theorem log_one {x : ℝ} (hx : 4 ≤ x) : 1 ≤ log x := by
  refine le_trans ?_ (log_le_log (by norm_num : (0 : ℝ) < 4) hx)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  linarith [log_two_gt_d9]

theorem log_ratio {A Q : ℝ} (hA : 1 ≤ A) (hQ : A ≤ Q) : 1 ≤ log (exp 1 * Q / A) := by
  nth_rw 1 [← Real.log_exp 1]
  apply log_le_log (exp_pos _)
  rw [le_div_iff₀ (by linarith : 0 < A)]
  exact mul_le_mul_of_nonneg_left hQ (exp_pos _).le

theorem bound_sqrt {x A Q : ℝ} (hx : 4 ≤ x) (hA : 1 ≤ A) (hQ : A ≤ Q) :
    4 * √x * Q * log x ≤ bound x A Q := by
  have hx0 : 0 < x := by linarith
  have hA0 : 0 < A := by linarith
  have hQ0 : 0 < Q := by linarith
  have hl := log_one hx
  have hr := log_ratio hA hQ
  have hr0 : 0 < log (exp 1 * Q / A) := by linarith
  have h23 : 0 < Real.rpow x (2 / 3) := Real.rpow_pos_of_pos hx0 _
  have h56 : 0 < Real.rpow x (5 / 6) := Real.rpow_pos_of_pos hx0 _
  unfold bound
  apply mul_le_mul _ _ (by linarith) (by positivity)
  · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_nonneg_left (by positivity)) (by positivity)) (by positivity)
  · exact Real.self_le_rpow_of_one_le hl (by norm_num)

theorem prime_reduction {x A Q : ℝ} (hx : 4 ≤ x) (hA : 1 ≤ A) (hQ : A ≤ Q)
    (hm : totalError (fun n => vonMangoldt n) x A Q < c1 * bound x A Q) :
    totalError primeWeight x A Q < c2 * bound x A Q := by
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 < Q := by linarith
  have hl : 0 < log 2 := log_pos one_lt_two
  have hlog : 0 < log x := by linarith [log_one hx]
  have hb := bound_sqrt hx hA hQ
  have hb0 : 0 < bound x A Q := lt_of_lt_of_le (by positivity) hb
  apply lt_of_le_of_lt (prime_total (by linarith : 2 ≤ x) hQ0.le A)
  unfold c2
  rw [one_div, inv_mul_lt_iff₀ hl]
  have hc := mul_pos (show 0 < c1 by linarith [c1_lower]) hb0
  have he := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ log 2 by
    linarith [log_two_gt_d9]) hb0.le
  field_simp
  linarith

end RoughBV

/-! Elementary bounds for the total error and for the second moment of the weights. -/

namespace RoughBV
open Finset Real OMA.S_mo_185385
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)

theorem mangoldt_le {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : (n : ℝ) ≤ x) :
    vonMangoldt n ≤ log x := by
  by_cases h : n = 0
  · simpa [h] using log_nonneg hx
  exact vonMangoldt_le_log.trans (log_le_log (by positivity) hn)

theorem second_moment {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ range (⌊x⌋₊ + 1), vonMangoldt n ^ 2) ≤
      (log 4 * x + 2 * √x * log x) * log x := by
  have hx0 : 0 ≤ x := by linarith
  calc
    _ ≤ ∑ n ∈ range (⌊x⌋₊ + 1), vonMangoldt n * log x := by
      refine sum_le_sum fun n hn => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mangoldt_le hx ((Nat.le_floor_iff hx0).mp
        (Nat.le_of_lt_succ (mem_range.mp hn)))) vonMangoldt_nonneg
    _ ≤ _ := by
      rw [← sum_mul, psi_range, ← Chebyshev.psi_eq_psi_coe_floor]
      exact mul_le_mul_of_nonneg_right (Chebyshev.psi_le hx) (log_nonneg hx)

theorem class_card (q a y : ℕ) :
    ((range (y + 1)).filter (fun n => n % q = a)).card ≤ y / q + 1 := by
  rw [← card_range (y / q + 1)]
  apply card_le_card_of_injOn (fun n => n / q)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))))
  · intro i hi j hj hij
    change i / q = j / q at hij
    have h := Nat.mod_add_div i q
    rw [(mem_filter.mp hi).2, hij, ← (mem_filter.mp hj).2, Nat.mod_add_div] at h
    exact h.symm

theorem discrepancy_crude {x : ℝ} {q : ℕ} (hx : 1 ≤ x) (hq : 0 < q)
    (hq' : (q : ℝ) ≤ x) :
    discrepancy (fun n => vonMangoldt n) x q ≤ 2 * x * log x * (q.totient : ℝ)⁻¹ := by
  have hl := log_nonneg hx
  have hx0 : 0 ≤ x := by linarith
  have ht : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply discrepancy_le (by positivity)
  intro y a _ hy _ _
  have hy' := (Nat.le_floor_iff hx0).mp hy
  have hm (n : ℕ) (hn : n ∈ range (y + 1)) : vonMangoldt n ≤ log x :=
    mangoldt_le hx (le_trans (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hn)) hy')
  let s := (range (y + 1)).filter (fun n => n % q = a)
  have hs : (s.card : ℝ) * q.totient ≤ 2 * x := by
    have hnat : s.card * q.totient ≤ y + q := calc
      _ ≤ (y / q + 1) * q := Nat.mul_le_mul (class_card q a y) (Nat.totient_le q)
      _ ≤ _ := by rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self y q) _
    exact le_trans (by exact_mod_cast hnat : (s.card : ℝ) * q.totient ≤ (y : ℝ) + q)
      (by linarith)
  have hc : (∑ n ∈ s, vonMangoldt n) ≤ 2 * x * log x * (q.totient : ℝ)⁻¹ := by
    refine (sum_le_sum fun n hn => hm n (mem_filter.mp hn).1).trans ?_
    rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, le_div_iff₀ ht, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hs hl
  have ht' : (∑ n ∈ range (y + 1), vonMangoldt n) / (q.totient : ℝ) ≤
      2 * x * log x * (q.totient : ℝ)⁻¹ := by
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (sum_le_sum hm).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by linarith) hl
  have hp : 0 ≤ ∑ n ∈ s, vonMangoldt n := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hp' : 0 ≤ (∑ n ∈ range (y + 1), vonMangoldt n) / (q.totient : ℝ) :=
    div_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg) ht.le
  rw [err_eq, abs_le]
  change _ ≤ (∑ n ∈ s, vonMangoldt n) - _ ∧ (∑ n ∈ s, vonMangoldt n) - _ ≤ _
  constructor <;> linarith

theorem total_crude {x A Q : ℝ} (hx : 4 ≤ x) (hQ : 1 ≤ Q) (hQx : Q ≤ √x) :
    totalError (fun n => vonMangoldt n) x A Q ≤ 3 * e0 * x * log x ^ 2 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 < Q := by linarith
  have hlog := log_one hx
  have he : 0 < e0 := by linarith [e0_lower]
  have hQ' : Q ≤ x := hQx.trans (sqrt_le_iff.mpr ⟨hx0.le, by nlinarith⟩)
  have hsub : moduli A Q ⊆ Icc 1 ⌊Q⌋₊ := by
    intro q hq
    classical
    exact mem_Icc.mpr ⟨(show 1 ≤ 2 by decide).trans (moduli_two hq),
      (mem_Icc.mp (mem_filter.mp hq).1).2⟩
  have hq (q : ℕ) (hq : q ∈ moduli A Q) : (q : ℝ) ≤ x :=
    ((Nat.le_floor_iff hQ0.le).mp (mem_Icc.mp (hsub hq)).2).trans hQ'
  rw [total_eq]
  refine (sum_le_sum fun q h => discrepancy_crude hx1 (mem_Icc.mp (hsub h)).1
    (hq q h)).trans ?_
  rw [← mul_sum]
  have hlQ := log_le_log hQ0 hQx
  rw [Real.log_sqrt hx0.le] at hlQ
  have ht : (∑ q ∈ moduli A Q, (q.totient : ℝ)⁻¹) ≤ e0 * (3 / 2 * log x) :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      ((totient_sum_log hQ).trans (mul_le_mul_of_nonneg_left (by linarith) he.le))
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * x * log x)).trans ?_
  exact le_of_eq (by ring)

end RoughBV

/-! Parameter ranges where individual estimates suffice. -/

namespace RoughBV
open Real OMA.S_mo_185385
open ArithmeticFunction (vonMangoldt)

private theorem root_block {x : ℝ} (hx : 4 ≤ x) (k : ℕ) (b d : ℝ)
    (hu : x ≤ ((2 : ℝ) ^ k) ^ 6) (hl : b ≤ log x)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hd' : d ^ 2 ≤ b) (hk : 2 ^ k ≤ 90 * (b ^ 2 * d)) :
    x ^ (1 / 6 : ℝ) ≤ 90 * log x ^ (5 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < log x := by linarith [log_one hx]
  have h : (x : ℝ) ^ (1 / 6 : ℝ) ≤ (2 : ℝ) ^ k := by
    refine (rpow_le_rpow hx0.le hu (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans ?_
    rw [one_div]
    exact (pow_rpow_inv_natCast (by positivity : 0 ≤ (2 : ℝ) ^ k) (by decide : 6 ≠ 0)).le
  apply (h.trans hk).trans
  rw [show (5 / 2 : ℝ) = ↑(2 : ℕ) + 1 / 2 by norm_num,
    rpow_add hlog, rpow_natCast, ← sqrt_eq_rpow]
  have hs := (le_sqrt hd hlog.le).mpr (hd'.trans hl)
  gcongr

theorem root_small {x : ℝ} (hx : 4 ≤ x) (hu : x ≤ 2 ^ 132) :
    x ^ (1 / 6 : ℝ) ≤ 90 * log x ^ (5 / 2 : ℝ) := by
  have hlog (m : ℕ) (h : 2 ^ m ≤ x) : (m : ℝ) * 0.693 ≤ log x := by
    refine le_trans ?_ (log_le_log (by positivity) h)
    rw [log_pow]
    exact mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity)
  rcases le_total x (2 ^ 36) with h | h
  · apply root_block hx 6 1 1 (by norm_num at h ⊢; exact h) (log_one hx) <;> norm_num
  rcases le_total x (2 ^ 102) with h' | h'
  · apply root_block hx 17 24 4 (by norm_num at h' ⊢; exact h')
      (by linarith [hlog 36 h]) <;> norm_num
  rcases le_total x (2 ^ 126) with h'' | h''
  · apply root_block hx 21 70 8 (by norm_num at h'' ⊢; exact h'')
      (by linarith [hlog 102 h']) <;> norm_num
  apply root_block hx 22 87 9 (by norm_num at hu ⊢; exact hu)
    (by linarith [hlog 126 h'']) <;> norm_num

noncomputable def mainTerms (x A Q : ℝ) :=
  4 * x / A + 4 * √x * Q + 18 * x ^ (2 / 3 : ℝ) * √Q +
    5 * x ^ (5 / 6 : ℝ) * log (exp 1 * Q / A)

theorem easy_region {x A Q : ℝ} (hx : 4 ≤ x) (hA : 1 ≤ A) (hQ : A ≤ Q)
    (h : x ^ (1 / 6 : ℝ) ≤ 90 * log x ^ (5 / 2 : ℝ) ∨
      A ≤ 72 * log x ^ (5 / 2 : ℝ) ∨ √x ≤ 72 * Q * log x ^ (5 / 2 : ℝ)) :
    x ≤ 18 * mainTerms x A Q * log x ^ (5 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hA0 : 0 < A := by linarith
  have hQ0 : 0 < Q := by linarith
  have hl : 0 < log x := by linarith [log_one hx]
  have hr := log_ratio hA hQ
  have hr0 : 0 < log (exp 1 * Q / A) := by linarith
  have h23 : 0 ≤ 18 * x ^ (2 / 3 : ℝ) * √Q := by positivity
  have h56 : 5 * x ^ (5 / 6 : ℝ) ≤
      5 * x ^ (5 / 6 : ℝ) * log (exp 1 * Q / A) :=
    le_mul_of_one_le_right (by positivity) hr
  have h1 : 0 ≤ 4 * x / A := by positivity
  have h2 : 0 ≤ 4 * √x * Q := by positivity
  have h3 : 0 ≤ 5 * x ^ (5 / 6 : ℝ) := by positivity
  rcases h with h | h | h
  · have hm : 5 * x ^ (5 / 6 : ℝ) ≤ mainTerms x A Q := by unfold mainTerms; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 18)) (by positivity))
    have he : x ^ (5 / 6 : ℝ) * x ^ (1 / 6 : ℝ) = x := by
      rw [← rpow_add hx0]; norm_num
    linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ x ^ (5 / 6 : ℝ))]
  · have hm : 4 * x / A ≤ mainTerms x A Q := by unfold mainTerms; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 18)) (by positivity))
    field_simp
    linarith
  · have hm : 4 * √x * Q ≤ mainTerms x A Q := by unfold mainTerms; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 18)) (by positivity))
    linarith [mul_le_mul_of_nonneg_left h (sqrt_nonneg x), mul_self_sqrt hx0.le]

theorem elementary_bound {x A Q : ℝ} (hx : 4 ≤ x) (hA : 1 ≤ A) (hQ : A ≤ Q)
    (hQx : Q ≤ √x) (h : x ≤ 18 * mainTerms x A Q * log x ^ (5 / 2 : ℝ)) :
    totalError (fun n => vonMangoldt n) x A Q < c1 * bound x A Q := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := by linarith [log_one hx]
  have he : 0 < e0 := by linarith [e0_lower]
  have hQ0 : 0 < Q := by linarith
  have hb : 0 < bound x A Q := lt_of_lt_of_le (by positivity) (bound_sqrt hx hA hQ)
  have hc : 54 * e0 < c1 := by unfold c1; nlinarith [c0_lower]
  refine (total_crude hx (hA.trans hQ) hQx).trans_lt (lt_of_le_of_lt ?_
    (mul_lt_mul_of_pos_right hc hb))
  change _ ≤ 54 * e0 * (mainTerms x A Q * log x ^ (9 / 2 : ℝ))
  rw [show (9 / 2 : ℝ) = 5 / 2 + ↑(2 : ℕ) by norm_num, rpow_add hl, rpow_natCast]
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3 * e0 * log x ^ 2)]

theorem solution_small {x A Q : ℝ} (hx : 4 ≤ x) (hA : 1 ≤ A) (hQ : A ≤ Q)
    (hQx : Q ≤ √x) (hu : x ≤ 2 ^ 132) :
    totalError (fun n => vonMangoldt n) x A Q < c1 * bound x A Q ∧
      totalError (fun n => if n.Prime then 1 else 0) x A Q < c2 * bound x A Q := by
  have h := elementary_bound hx hA hQ hQx (easy_region hx hA hQ (.inl (root_small hx hu)))
  exact ⟨h, prime_reduction hx hA hQ h⟩

end RoughBV

/-! The truncated divisor sum has a second moment of order at most X times log squared. -/

namespace RoughBV
open Finset ArithmeticFunction

noncomputable def divisorSum (T n : ℕ) :=
  ∑ d ∈ Icc 1 T, if d ∣ n then mob d else 0

private def pairs (d t T : ℕ) :=
  d.divisors.sigma fun g => (Icc 1 (T / g)).filter fun v => v ∣ t ∧ v.Coprime d

private def joinPair (p : Σ _g : ℕ, ℕ) := p.2 * p.1

private theorem recoverPair {d t T : ℕ} {p : Σ _g : ℕ, ℕ} (h : p ∈ pairs d t T) :
    (⟨(joinPair p).gcd d, joinPair p / (joinPair p).gcd d⟩ : Σ _g : ℕ, ℕ) = p := by
  obtain ⟨g,v⟩ := p
  obtain ⟨hg,hv⟩ := mem_sigma.mp h
  obtain ⟨hd,hd0⟩ := Nat.mem_divisors.mp hg
  have hg0 := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hd0)
  have he : (v * g).gcd d = g := Nat.gcd_mul_of_coprime_of_dvd (mem_filter.mp hv).2.2 hd
  simp only [joinPair, he, Nat.mul_div_cancel _ hg0]

theorem divisorSum_mul {d : ℕ} (hd : 0 < d) (t T : ℕ) :
    divisorSum T (d * t) = ∑ g ∈ d.divisors, mob g * truncated d (T / g) t := by
  have hinj : Set.InjOn joinPair (pairs d t T) := by
    intro a ha b hb hab
    rw [← recoverPair ha, ← recoverPair hb, hab]
  have hsub : (pairs d t T).image joinPair ⊆ (Icc 1 T).filter fun e => e ∣ d * t := by
    intro e he
    obtain ⟨⟨g,v⟩,hp,rfl⟩ := mem_image.mp he
    obtain ⟨hg,hv⟩ := mem_sigma.mp hp
    obtain ⟨hv',ht,_⟩ := mem_filter.mp hv
    have hgd := (Nat.mem_divisors.mp hg).1
    have hg0 := Nat.pos_of_dvd_of_pos hgd hd
    obtain ⟨hv0,hvu⟩ := mem_Icc.mp hv'
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hv0 hg0,
      (Nat.le_div_iff_mul_le hg0).mp hvu⟩, ?_⟩
    change v * g ∣ d * t
    rw [mul_comm v]
    exact mul_dvd_mul hgd ht
  have hz (e : ℕ) (he : e ∈ (Icc 1 T).filter fun e => e ∣ d * t)
      (hne : e ∉ (pairs d t T).image joinPair) : mob e = 0 := by
    by_cases h : Squarefree e
    · exfalso
      apply hne
      obtain ⟨he,hdv⟩ := mem_filter.mp he
      obtain ⟨he0,heT⟩ := mem_Icc.mp he
      have hg := Nat.gcd_dvd_left e d
      have hg0 := Nat.pos_of_dvd_of_pos hg he0
      have hc := Nat.coprime_div_gcd_of_squarefree h hd.ne'
      have hv := Nat.div_dvd_of_dvd hg
      refine mem_image.mpr ⟨⟨e.gcd d, e / e.gcd d⟩, mem_sigma.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right e d, hd.ne'⟩, mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd he0 hg) hg0, Nat.div_le_div_right heT⟩,
        hc.dvd_of_dvd_mul_left (hv.trans hdv), hc⟩⟩, Nat.div_mul_cancel hg⟩
    · simp [mob, h]
  rw [divisorSum, ← sum_filter, ← sum_subset hsub hz, sum_image hinj, pairs, sum_sigma]
  refine sum_congr rfl fun g hg => ?_
  rw [truncated, ← sum_filter, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have hc : v.Coprime g := (mem_filter.mp hv).2.2.of_dvd_right (Nat.mem_divisors.mp hg).1
  simp only [mob, joinPair, isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul]
  exact mul_comm _ _

theorem divisorSum_progression {d : ℕ} (hd : 0 < d) (T X : ℕ) :
    |∑ n ∈ Icc 1 X with d ∣ n, divisorSum T n| ≤
      (d.divisors.card : ℝ) * (3 * ((X : ℝ) / d)) := by
  have he : (∑ k ∈ Icc 1 (X/d), divisorSum T (d*k)) =
      ∑ n ∈ Icc 1 X with d ∣ n, divisorSum T n := by
    apply sum_bij' (fun k _ => d * k) (fun q _ => q / d)
    · intro k hk
      obtain ⟨h1, h2⟩ := mem_Icc.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd h1,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h2⟩, dvd_mul_right _ _⟩
    · intro q hq
      obtain ⟨hq, hdq⟩ := mem_filter.mp hq
      obtain ⟨hl, hu⟩ := mem_Icc.mp hq
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hdq) hd, Nat.div_le_div_right hu⟩
    · exact fun k _ => Nat.mul_div_cancel_left k hd
    · exact fun q hq => Nat.mul_div_cancel' (mem_filter.mp hq).2
    · exact fun _ _ => rfl
  rw [← he]
  simp_rw [divisorSum_mul hd]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun g _ => ?_)
  rw [← mul_sum, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mob_abs g)).trans
    ((truncated_bound _ _ _).trans (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)))

theorem divisorSum_typeTwo (T : ℕ) {n : ℕ} (hn : 1 < n) :
    typeTwo T n = divisorSum T n := by
  rw [typeTwo_apply, one_apply_ne hn.ne', sub_zero, divisorSum, ← sum_filter]
  simp only [muPart, initial_apply, intCoe_apply, ← sum_filter]
  unfold mob
  congr 1
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_Icc]
  have hn0 : 0 < n := by omega
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn0, h.2⟩, h.1.1⟩,
    fun h => ⟨⟨h.2, hn0.ne'⟩, h.1.2⟩⟩

end RoughBV

/-! Second moments of the two families of bilinear coefficients. -/

namespace RoughBV
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

theorem hyperbola_sum {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → ℕ → R) :
    (∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
      ∑ m ∈ Icc 1 N, ∑ k ∈ Icc 1 N, if m * k ≤ N then f m k else 0 := by
  rw [sum_sigma', ← sum_product']
  rw [← sum_filter]
  refine sum_bij' (fun p _ => p.2) (fun p _ => ⟨p.1 * p.2, p⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,⟨m,k⟩⟩ hp
    obtain ⟨hn,hp⟩ := mem_sigma.mp hp
    obtain ⟨he,h0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    change m * k = n at he
    change n ∈ Icc 1 N at hn
    have hu := (mem_Icc.mp hn).2
    subst n
    have hm : 0 < m := Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)
    have hk : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hm, (Nat.le_mul_of_pos_right m hk).trans hu⟩,
      mem_Icc.mpr ⟨hk, (Nat.le_mul_of_pos_left k hm).trans hu⟩⟩, hu⟩
  · rintro ⟨m,k⟩ hp
    obtain ⟨hp, hu⟩ := mem_filter.mp hp
    obtain ⟨hm,hk⟩ := mem_product.mp hp
    have hpos := Nat.mul_pos (mem_Icc.mp hm).1 (mem_Icc.mp hk).1
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos,hu⟩, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hpos.ne'⟩⟩
  · rintro ⟨n,p⟩ hp
    have he : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hp).2).1
    simp only [he]
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

theorem divisor_harmonic (T : ℕ) :
    (∑ n ∈ Icc 1 T, (n.divisors.card : ℝ) * (n : ℝ)⁻¹) ≤ (harmonic T : ℝ) ^ 2 := by
  have he (n : ℕ) : (n.divisors.card : ℝ) * (n : ℝ)⁻¹ =
      ∑ p ∈ n.divisorsAntidiagonal, (p.1 : ℝ)⁻¹ * (p.2 : ℝ)⁻¹ := by
    calc
      _ = ∑ p ∈ n.divisorsAntidiagonal, (n : ℝ)⁻¹ := by
        rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (n : ℝ)⁻¹), sum_const, nsmul_eq_mul]
      _ = _ := by
        refine sum_congr rfl fun p hp => ?_
        rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, mul_inv]
  simp_rw [he]
  rw [hyperbola_sum T (fun m k => (m : ℝ)⁻¹ * (k : ℝ)⁻¹), harmonic_eq_sum_Icc,
    Rat.cast_sum, sq, sum_mul_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  refine sum_le_sum fun m _ => sum_le_sum fun k _ => ?_
  split_ifs
  · exact le_rfl
  · positivity

theorem divisor_second_moment (T X : ℕ) :
    (∑ n ∈ Icc 1 X, divisorSum T n ^ 2) ≤ 3 * X * (harmonic T : ℝ) ^ 2 := by
  have he (n : ℕ) : divisorSum T n ^ 2 =
      ∑ d ∈ Icc 1 T, if d ∣ n then mob d * divisorSum T n else 0 := by
    rw [sq]
    conv_lhs => lhs; unfold divisorSum
    simp only [sum_mul, ite_mul, zero_mul]
  simp_rw [he]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (divisor_harmonic T) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter, ← mul_sum]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (mob_abs d)).trans
    ((divisorSum_progression (mem_Icc.mp hd).1 T X).trans ?_)
  exact le_of_eq (by ring)

theorem typeTwo_second_moment {x : ℝ} (hl : 1 ≤ log x) {T X : ℕ} (ht : (T : ℝ) ≤ x)
    {s : Finset ℕ} (hs : s ⊆ Icc 2 X) :
    (∑ n ∈ s, |typeTwo T n| ^ 2) ≤ 12 * X * log x ^ 2 := by
  have hsub : s ⊆ Icc 1 X := hs.trans (Icc_subset_Icc_left (by decide))
  have he : (∑ n ∈ s, |typeTwo T n| ^ 2) = ∑ n ∈ s, divisorSum T n ^ 2 := by
    refine sum_congr rfl fun n hn => ?_
    rw [divisorSum_typeTwo T (mem_Icc.mp (hs hn)).1, sq_abs]
  have hh : (harmonic T : ℝ) ≤ 2 * log x := by
    by_cases h : T = 0
    · simp [h]; linarith
    linarith [harmonic_le_one_add_log T, log_le_log (by positivity) ht]
  have hh0 : 0 ≤ (harmonic T : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    exact sum_nonneg fun _ _ => by positivity
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
    ((divisor_second_moment T X).trans ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh0 hh 2)
    (by positivity : (0 : ℝ) ≤ 3 * X)).trans ?_
  exact le_of_eq (by ring)

theorem lambda_second_moment {x Y : ℝ} (hY : 1 ≤ Y) (hYx : Y ≤ x)
    {s : Finset ℕ} (hs : s ⊆ range (⌊Y⌋₊ + 1)) :
    (∑ n ∈ s, vonMangoldt n ^ 2) ≤ 6 * Y * log x := by
  have hY0 : 0 ≤ Y := by linarith
  have hl := log_nonneg (hY.trans hYx)
  calc
    _ ≤ ∑ n ∈ s, vonMangoldt n * log x := by
      refine sum_le_sum fun n hn => ?_
      have hu := (Nat.le_floor_iff hY0).mp (Nat.le_of_lt_succ (mem_range.mp (hs hn)))
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mangoldt_le (hY.trans hYx) (hu.trans hYx)) vonMangoldt_nonneg
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ hl
      refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
      rw [psi_range, ← Chebyshev.psi_eq_psi_coe_floor]
      refine (Chebyshev.psi_le_const_mul_self hY0).trans (mul_le_mul_of_nonneg_right ?_ hY0)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
      linarith [log_two_lt_d9]

end RoughBV

/-! A finite Fourier kernel for integer cutoffs. -/

namespace RoughBV
open Finset Real ZMod
open scoped ComplexConjugate

variable {P : ℕ} [NeZero P]

noncomputable def geom (a : ZMod P) (H : ℕ) :=
  ∑ j ∈ range H, stdAddChar ((j : ZMod P) * a)

theorem geom_neg (a : ZMod P) (H : ℕ) : ‖geom (-a) H‖ = ‖geom a H‖ := by
  have h : geom (-a) H = conj (geom a H) := by
    simp [geom, AddChar.map_neg_eq_conj]
  rw [h, Complex.norm_conj]

theorem chord_lower (a : ZMod P) (h : 2 * a.val ≤ P) :
    4 * a.val / (P : ℝ) ≤ ‖stdAddChar a - 1‖ := by
  have hp : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hh : 2 * (a.val : ℝ) / P ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast h)
  have hs := Real.le_sin_mul (by positivity) hh
  have he : stdAddChar a = Complex.exp (Complex.I * ↑(2 * π * a.val / (P : ℝ))) := by
    rw [stdAddChar_apply, toCircle_apply]
    push_cast
    congr 1
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  rw [show 2 * π * (a.val : ℝ) / P / 2 = π / 2 * (2 * a.val / P) by ring]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2))

theorem geom_bound (a : ZMod P) (H : ℕ) (ha : a ≠ 0) (h : 2 * a.val ≤ P) :
    ‖geom a H‖ ≤ (P : ℝ) / 2 * (a.val : ℝ)⁻¹ := by
  have hp : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hv : (0 : ℝ) < a.val := by exact_mod_cast Nat.pos_of_ne_zero ((val_eq_zero a).not.mpr ha)
  have he : geom a H * (stdAddChar a - 1) = stdAddChar a ^ H - 1 := by
    unfold geom
    simp_rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    exact geom_sum_mul _ _
  have hm : ‖geom a H‖ * (4 * a.val / (P : ℝ)) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left (chord_lower a h) (norm_nonneg _)).trans ?_
    rw [← norm_mul, he]
    refine (norm_sub_le _ _).trans ?_
    simp [norm_pow]
    norm_num
  field_simp at hm ⊢
  linarith

theorem geom_off_zero (a : ZMod P) (H : ℕ) (ha : a ≠ 0) :
    ‖geom a H‖ ≤ (P : ℝ) / 2 * (a.val : ℝ)⁻¹ + (P : ℝ) / 2 * ((-a).val : ℝ)⁻¹ := by
  by_cases h : 2 * a.val ≤ P
  · exact le_add_of_le_of_nonneg (geom_bound a H ha h) (by positivity)
  have : NeZero a := ⟨ha⟩
  have h' : 2 * (-a).val ≤ P := by rw [val_neg_of_ne_zero]; omega
  rw [← geom_neg a H]
  exact le_add_of_nonneg_of_le (by positivity) (geom_bound (-a) H (neg_ne_zero.mpr ha) h')

theorem val_reciprocal (P : ℕ) [NeZero P] :
    (∑ a : ZMod P, (a.val : ℝ)⁻¹) ≤ 1 + log P := by
  have h := harmonic_le_one_add_log P
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simp only [Rat.cast_inv, Rat.cast_natCast] at h
  refine le_trans ?_ h
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod P)), val_zero, Nat.cast_zero, _root_.inv_zero, add_zero]
  refine le_trans (b := ∑ n ∈ (univ.erase (0 : ZMod P)).image ZMod.val, (n : ℝ)⁻¹) ?_ ?_
  · rw [sum_image (ZMod.val_injective P).injOn]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero ((val_eq_zero a).not.mpr (mem_erase.mp ha).1),
      a.val_lt.le⟩
  · intros; positivity

theorem geom_sum_norm (P H : ℕ) [NeZero P] :
    (∑ a : ZMod P, ‖geom a H‖) ≤ H + P * (1 + log P) := by
  have h (a : ZMod P) : ‖geom a H‖ ≤ (if a = 0 then (H : ℝ) else 0) +
      ((P : ℝ) / 2 * (a.val : ℝ)⁻¹ + (P : ℝ) / 2 * ((-a).val : ℝ)⁻¹) := by
    by_cases ha : a = 0
    · simp [ha, geom, AddChar.map_zero_eq_one]
    · rw [if_neg ha, zero_add]; exact geom_off_zero a H ha
  refine (sum_le_sum fun a _ => h a).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  have he := Equiv.sum_comp (Equiv.neg (ZMod P)) (fun a => (a.val : ℝ)⁻¹)
  simp only [Equiv.neg_apply] at he
  rw [he]
  simp only [sum_ite_eq', mem_univ, if_true]
  linarith [mul_le_mul_of_nonneg_left (val_reciprocal P) (Nat.cast_nonneg (α := ℝ) P)]

theorem cutoff_kernel {m n y H : ℕ} (hm : m + n + H ≤ P) (hy : y < H) :
    (∑ a : ZMod P, geom a H * stdAddChar (((m : ZMod P) + (n : ZMod P) - (y : ZMod P)) * a)) =
      if m + n ≤ y then (P : ℂ) else 0 := by
  have he (j : ℕ) (hj : j ∈ range H) :
      (∑ a : ZMod P, stdAddChar ((j : ZMod P) * a) *
        stdAddChar (((m : ZMod P) + (n : ZMod P) - (y : ZMod P)) * a)) =
        if j + (m + n) = y then (P : ℂ) else 0 := by
    have hj' := mem_range.mp hj
    have ht : ((j : ZMod P) + ((m : ZMod P) + (n : ZMod P) - (y : ZMod P))) = 0 ↔ j + (m + n) = y := by
      rw [← add_sub_assoc, sub_eq_zero, ← Nat.cast_add, ← Nat.cast_add,
        ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : j + (m + n) < P),
        Nat.mod_eq_of_lt (by omega : y < P)]
    simp_rw [← AddChar.map_add_eq_mul, ← add_mul]
    split_ifs with h
    · simp [ht.mpr h, AddChar.map_zero_eq_one, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar P (mt ht.mp h))
  simp only [geom, sum_mul]
  rw [sum_comm, sum_congr rfl he]
  by_cases h : m + n ≤ y
  · rw [if_pos h, sum_eq_single_of_mem (y - (m+n)) (mem_range.mpr (by omega))]
    · rw [if_pos (by omega)]
    · intro j _ hj
      exact if_neg (by omega)
  · rw [if_neg h]
    exact sum_eq_zero fun j _ => if_neg (by omega)

end RoughBV

/-! Replacing a hyperbolic cutoff by an exact linear inequality on integers. -/

namespace RoughBV
open Real

noncomputable def grid (X n : ℕ) := ⌊4 * (X : ℝ) * log n⌋₊
def halfPeriod (X : ℕ) := 8 * X ^ 2 + 1
def period (X : ℕ) := 2 * halfPeriod X

theorem period_pos (X : ℕ) : 0 < period X := by unfold period halfPeriod; positivity

theorem grid_upper {X n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ X) : grid X n ≤ 4 * X ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : (n : ℝ) ≤ X := by exact_mod_cast hn'
  have hl := log_nonneg hn1
  have hu := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
  have hh : ↑(grid X n) ≤ 4 * (X : ℝ) * log n := Nat.floor_le (by positivity)
  have hc : (grid X n : ℝ) ≤ 4 * (X : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show log n ≤ X by linarith) (Nat.cast_nonneg (α := ℝ) X)]
  exact_mod_cast hc

theorem grid_separates {X m n y : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hy : 1 ≤ y) (hX : y ≤ X) :
    grid X m + grid X n ≤ grid X y ↔ m * n ≤ y := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hX1 : (y : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : 0 < (X : ℝ) := by linarith
  have hm0 : 0 < (m : ℝ) := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hy0 : 0 < (y : ℝ) := by linarith
  have hf (i : ℕ) (hi : (1 : ℝ) ≤ i) :
      (grid X i : ℝ) ≤ 4 * X * log i ∧ 4 * X * log i < (grid X i : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg (by positivity) (log_nonneg hi)), Nat.lt_floor_add_one _⟩
  have hg := hf m hm1
  have hj := hf n hn1
  have hk := hf y hy1
  have he := log_mul hm0.ne' hn0.ne'
  constructor
  · intro h
    by_contra! hh
    have hl : (y : ℝ) + 1 ≤ (m : ℝ) * n := by exact_mod_cast hh
    have hl' := log_le_log (by positivity) hl
    have hq : 1 / ((y : ℝ) + 1) ≤ log (y + 1 : ℝ) - log y := by
      have hs := log_le_sub_one_of_pos (by positivity : 0 < (y : ℝ) / (y + 1))
      rw [log_div hy0.ne' (by positivity)] at hs
      have ht : (y : ℝ) / (y + 1) - 1 = -(1 / ((y : ℝ) + 1)) := by field_simp; ring
      linarith
    have hδ := (div_le_iff₀ (by positivity : 0 < (y : ℝ) + 1)).mp hq
    have hxy : (y : ℝ) + 1 ≤ 2 * X := by linarith
    have hlog : 0 ≤ log (y + 1 : ℝ) - log y := le_trans (by positivity) hq
    have hstep : 1 ≤ (log m + log n - log y) * (2 * X) :=
      hδ.trans (mul_le_mul (by linarith) hxy (by positivity) (by linarith))
    have hcast : (grid X m : ℝ) + grid X n ≤ grid X y := by exact_mod_cast h
    linarith
  · intro h
    have h' : (m : ℝ) * n ≤ y := by exact_mod_cast h
    have hl := log_le_log (by positivity) h'
    rw [he] at hl
    apply Nat.le_floor
    rw [Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_left hl hx0.le]

theorem period_log {x : ℝ} (hx : 1 ≤ x) (hl : 6 ≤ log x) :
    2 + log (period ⌊x⌋₊) ≤ 3 * log x := by
  have hx0 : 0 < x := by linarith
  have hf := Nat.floor_le (zero_le_one.trans hx)
  have he : (period ⌊x⌋₊ : ℝ) ≤ 32 * x ^ 2 := by
    unfold period halfPeriod
    push_cast
    nlinarith [sq_le_sq₀ (Nat.cast_nonneg (α := ℝ) ⌊x⌋₊) hx0.le |>.mpr hf]
  have hp : (0 : ℝ) < period ⌊x⌋₊ := by exact_mod_cast period_pos _
  have h := log_le_log hp he
  rw [log_mul (by norm_num) (by positivity), show (32 : ℝ) = 2 ^ 5 by norm_num,
    log_pow, log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_two_lt_d9]

end RoughBV

/-! Reduction at one modulus to inducing primitive characters. -/

namespace RoughBV
open Finset Real OMA.S_mo_185385 DirichletCharacter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_sum)
open scoped Classical

noncomputable def charSum {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℕ) : ℂ :=
  twist (fun n => χ n) y vonMangoldt

theorem conductor_large {q : ℕ} [NeZero q] {A : ℝ}
    (hr : ∀ p : ℕ, p.Prime → p ∣ q → A < (p : ℝ))
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : A < (χ.conductor : ℝ) := by
  have hn : χ.conductor ≠ 1 := mt eq_one_iff_conductor_eq_one.mpr hχ
  have hp := Nat.minFac_prime hn
  have hd := Nat.minFac_dvd χ.conductor
  refine (hr _ hp (hd.trans χ.conductor_dvd_level)).trans_le ?_
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero χ.conductor_ne_zero) hd

theorem change_cost {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 2 ≤ x) {y : ℕ} (hy : 2 ≤ y) (hyx : y ≤ ⌊x⌋₊) :
    ‖charSum χ y - charSum χ.primitiveCharacter y‖ ≤ log q + 2 * √x * log x := by
  have hq := NeZero.ne q
  let s := (range (y + 1)).filter (fun n => n ∣ q)
  have hs : s ⊆ q.divisors := fun _ hn => Nat.mem_divisors.mpr ⟨(mem_filter.mp hn).2, hq⟩
  have hp : ∑ n ∈ s, vonMangoldt n ≤ log q := by
    rw [← vonMangoldt_sum]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hy' := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hyx
  have hl : Chebyshev.psi y - Chebyshev.theta y ≤ 2 * √x * log x := by
    refine (Chebyshev.psi_sub_theta_le hy1).trans ?_
    have : 0 ≤ log y := log_nonneg hy1
    gcongr
  unfold charSum twist
  rw [← sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans ?_ (add_le_add hp hl))
  rw [← psi_range, ← theta_range, ← sum_sub_distrib]
  unfold s
  rw [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  have hn := sub_nonneg.mpr (thetaWeight_le n)
  have hd : 0 ≤ if n ∣ q then vonMangoldt n else 0 := by
    split_ifs <;> simp [vonMangoldt_nonneg]
  dsimp only
  by_cases hc : n.Coprime q
  · have he : χ.primitiveCharacter n = χ n := by
      simpa using χ.primitiveCharacter_apply_of_isCoprime hc.isCoprime
    rw [he, sub_self, norm_zero]
    exact add_nonneg hd hn
  have hz := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime n q).mp hc)
  rw [hz, mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg vonMangoldt_nonneg]
  refine (mul_le_of_le_one_right vonMangoldt_nonneg (χ.primitiveCharacter.norm_le_one _)).trans ?_
  by_cases h : n.Prime
  · rw [if_pos (not_not.mp (mt h.coprime_iff_not_dvd.mpr hc))]
    exact le_add_of_nonneg_right hn
  · rw [thetaWeight, if_neg h, sub_zero]
    exact le_add_of_nonneg_left hd

theorem principal_primitive [NeZero q] (y : ℕ) :
    charSum (1 : DirichletCharacter ℂ q).primitiveCharacter y =
      ↑(∑ n ∈ range (y + 1), vonMangoldt n) := by
  have he (n : ℕ) : (1 : DirichletCharacter ℂ q).primitiveCharacter n = 1 := by
    rw [primitiveCharacter_one]
    apply MulChar.one_apply
    rw [ZMod.isUnit_iff_coprime, conductor_one]
    exact Nat.coprime_one_right _
  simp [charSum, twist, he]

theorem principal_inv {q a : ℕ} (hc : a.Coprime q) :
    (1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ = 1 := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
  have he : (a : ZMod q)⁻¹ * a = 1 := (ZMod.inv_mul_eq_one_of_isUnit hu _).mpr rfl
  have h := congrArg (fun z => (1 : DirichletCharacter ℂ q) z) he
  simpa [map_mul, MulChar.one_apply hu] using h

theorem orthogonality {q a : ℕ} [NeZero q] (ha : a < q) (hc : a.Coprime q) (y : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * charSum χ y) =
      (q.totient : ℂ) * ↑(∑ n ∈ (range (y + 1)).filter (fun n => n % q = a),
        vonMangoldt n) := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
  simp only [charSum, twist, mul_sum, Complex.ofReal_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [mul_left_comm _ (↑(vonMangoldt n) : ℂ), ← mul_sum,
    sum_char_inv_mul_char_eq ℂ hu, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha]
  by_cases h : a = n % q
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

theorem err_orthogonality {q a : ℕ} [NeZero q] (ha : a < q) (hc : a.Coprime q) (y : ℕ) :
    (q.totient : ℂ) * ↑(err (fun n => vonMangoldt n) q a y) =
      ∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q)⁻¹ * charSum χ y -
        if χ = 1 then (↑(∑ n ∈ range (y + 1), vonMangoldt n) : ℂ) else 0) := by
  have ht : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.zero_lt_of_lt ha)).ne'
  rw [sum_sub_distrib, orthogonality ha hc, err_eq, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_natCast, mul_sub, mul_div_cancel₀ _ ht]
  simp

noncomputable def inducedTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℕ) : ℝ :=
  if χ = 1 then 0 else ‖charSum χ.primitiveCharacter y‖

theorem local_reduction {q a : ℕ} [NeZero q] (ha : a < q) (hc : a.Coprime q)
    {x : ℝ} (hx : 2 ≤ x) {y : ℕ} (hy : 2 ≤ y) (hyx : y ≤ ⌊x⌋₊) :
    |err (fun n => vonMangoldt n) q a y| ≤
      (∑ χ : DirichletCharacter ℂ q, inducedTerm χ y) / (q.totient : ℝ) +
      (log q + 2 * √x * log x) := by
  have ht : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.zero_lt_of_lt ha)
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, mul_div_cancel₀ _ ht.ne']
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
  have he := congrArg norm (err_orthogonality ha hc y)
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at he
  rw [he]
  refine (norm_sum_le ..).trans ?_
  have hconst : (q.totient : ℝ) * (log q + 2 * √x * log x) =
      ∑ _χ : DirichletCharacter ℂ q, (log q + 2 * √x * log x) := by
    rw [sum_const, card_univ, hcard, nsmul_eq_mul]
  rw [hconst, ← sum_add_distrib]
  refine sum_le_sum fun χ _ => ?_
  unfold inducedTerm
  by_cases h : χ = 1
  · subst χ
    rw [if_pos rfl, if_pos rfl, zero_add, principal_inv hc, one_mul, ← principal_primitive (q := q)]
    exact change_cost 1 hx hy hyx
  rw [if_neg h, if_neg h, sub_zero, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  have hh := norm_sub_norm_le (charSum χ y) (charSum χ.primitiveCharacter y)
  linarith [change_cost χ hx hy hyx]

end RoughBV

/-! Grouping by conductor and summing the cost of induced characters. -/

namespace RoughBV
open Finset Real OMA.S_mo_185385 DirichletCharacter
open ArithmeticFunction (vonMangoldt)
open scoped Classical

noncomputable def peak (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  (range (⌊x⌋₊ + 1)).sup' (by simp) (fun y => ‖charSum χ y‖)

theorem peak_le_of_bound {x : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q) {B : ℝ}
    (h : ∀ y ≤ ⌊x⌋₊, ‖charSum χ y‖ ≤ B) : peak x χ ≤ B :=
  sup'_le _ _ fun y hy => h y (Nat.le_of_lt_succ (mem_range.mp hy))

theorem le_peak {x : ℝ} {q y : ℕ} (χ : DirichletCharacter ℂ q) (h : y ≤ ⌊x⌋₊) :
    ‖charSum χ y‖ ≤ peak x χ :=
  le_sup' (fun y => ‖charSum χ y‖) (mem_range.mpr (Nat.lt_succ_of_le h))

theorem peak_nonneg (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    0 ≤ peak x χ := (norm_nonneg _).trans (le_peak χ (Nat.zero_le _))

noncomputable def primitives (d : ℕ) :=
  univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)

noncomputable def mass (x : ℝ) (d : ℕ) := ∑ χ ∈ primitives d, peak x χ

theorem mass_nonneg (x : ℝ) (d : ℕ) : 0 ≤ mass x d :=
  sum_nonneg fun _ _ => peak_nonneg _ _

noncomputable def conductors (A Q : ℝ) :=
  (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => A < (d : ℝ))

noncomputable def weightedMean (x A Q : ℝ) :=
  ∑ d ∈ conductors A Q, mass x d * (d.totient : ℝ)⁻¹

private noncomputable def inducing {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Σ d, DirichletCharacter ℂ d := ⟨χ.conductor, χ.primitiveCharacter⟩

private theorem inducing_inj (q : ℕ) :
    Function.Injective (inducing (q := q)) := by
  let recover := fun p : Σ d, DirichletCharacter ℂ d =>
    if h : p.1 ∣ q then changeLevel h p.2 else 1
  have h : Function.LeftInverse recover (inducing (q := q)) := by
    intro χ
    exact (dif_pos χ.conductor_dvd_level).trans χ.changeLevel_primitiveCharacter
  exact h.injective

theorem induced_sum_le {x A Q : ℝ} {q y : ℕ} [NeZero q] (hq : q ∈ moduli A Q)
    (hy : y ≤ ⌊x⌋₊) :
    (∑ χ : DirichletCharacter ℂ q, inducedTerm χ y) ≤
      ∑ d ∈ conductors A Q with d ∣ q, mass x d := by
  let s := univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)
  have hi : s.image inducing ⊆ ((conductors A Q).filter (· ∣ q)).sigma primitives := by
    intro p hp
    obtain ⟨χ, hχ, rfl⟩ := mem_image.mp hp
    have hl := conductor_large (mem_filter.mp hq).2 (mem_filter.mp hχ).2
    have hu := (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) χ.conductor_dvd_level).trans
      (mem_Icc.mp (mem_filter.mp hq).1).2
    have hd := Nat.pos_of_ne_zero χ.conductor_ne_zero
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, hu⟩, hl⟩,
      χ.conductor_dvd_level⟩, mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  unfold mass
  rw [sum_sigma']
  refine le_trans (b := ∑ p ∈ s.image inducing, peak x p.2) ?_
    (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => peak_nonneg _ _))
  rw [sum_image (inducing_inj q).injOn]
  have he : (∑ χ : DirichletCharacter ℂ q, inducedTerm χ y) =
      ∑ χ ∈ s, ‖charSum χ.primitiveCharacter y‖ := by
    rw [show s = univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1) from rfl, sum_filter]
    refine sum_congr rfl fun χ _ => ?_
    by_cases h : χ = 1 <;> simp [h, inducedTerm]
  rw [he]
  exact sum_le_sum fun _ _ => le_peak _ hy

theorem multiples_inv_totient {d : ℕ} (hd : 0 < d) {Q : ℝ} (hQ : 1 ≤ Q) :
    (∑ q ∈ Icc 1 ⌊Q⌋₊ with d ∣ q, (q.totient : ℝ)⁻¹) ≤
      (d.totient : ℝ)⁻¹ * (e0 * (1 + log Q)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (totient_sum_log hQ) (by positivity))
  rw [mul_sum]
  let f := fun k : ℕ => (d.totient : ℝ)⁻¹ * (k.totient : ℝ)⁻¹
  have hsub : Icc 1 (⌊Q⌋₊ / d) ⊆ Icc 1 ⌊Q⌋₊ := Icc_subset_Icc_right (Nat.div_le_self _ _)
  refine le_trans (b := ∑ k ∈ Icc 1 (⌊Q⌋₊ / d), f k) ?_
    (sum_le_sum_of_subset_of_nonneg hsub (by intros; unfold f; positivity))
  have he : (∑ k ∈ Icc 1 (⌊Q⌋₊ / d), ((d*k).totient : ℝ)⁻¹) =
      ∑ q ∈ Icc 1 ⌊Q⌋₊ with d ∣ q, (q.totient : ℝ)⁻¹ := by
    apply sum_bij' (fun k _ => d * k) (fun q _ => q / d)
    · intro k hk
      obtain ⟨h1, h2⟩ := mem_Icc.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd h1,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h2⟩, dvd_mul_right _ _⟩
    · intro q hq
      obtain ⟨hq, hdq⟩ := mem_filter.mp hq
      obtain ⟨hl, hu⟩ := mem_Icc.mp hq
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hdq) hd, Nat.div_le_div_right hu⟩
    · exact fun k _ => Nat.mul_div_cancel_left k hd
    · exact fun q hq => Nat.mul_div_cancel' (mem_filter.mp hq).2
    · exact fun _ _ => rfl
  rw [← he]
  refine sum_le_sum fun k hk => ?_
  have ht := Nat.totient_pos.mpr hd
  have hk' := Nat.totient_pos.mpr (show 0 < k from (mem_Icc.mp hk).1)
  unfold f
  rw [← mul_inv]
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.totient_super_multiplicative d k)

theorem sum_by_conductor (x A : ℝ) {Q : ℝ} (hQ : 1 ≤ Q) :
    (∑ q ∈ moduli A Q, (∑ d ∈ conductors A Q with d ∣ q, mass x d) / (q.totient : ℝ)) ≤
      weightedMean x A Q * (e0 * (1 + log Q)) := by
  have hsub : moduli A Q ⊆ Icc 1 ⌊Q⌋₊ := by
    intro q hq
    exact mem_Icc.mpr ⟨(show 1 ≤ 2 by decide).trans (moduli_two hq),
      (mem_Icc.mp (mem_filter.mp hq).1).2⟩
  simp only [div_eq_mul_inv, sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm, weightedMean, sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter, ← mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg x d)
  refine le_trans ?_ (multiples_inv_totient (d := d) (mem_Icc.mp (mem_filter.mp hd).1).1 hQ)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub) (fun _ _ _ => by positivity)

end RoughBV

/-! Point sampling for a differentiable complex-valued function on the unit interval. -/

namespace RoughBV
open Finset MeasureTheory intervalIntegral

noncomputable def energy (r R : ℝ) (f g : ℝ → ℂ) (t : ℝ) :=
  ‖f t‖ ^ 2 + r * (R * ‖f t‖ ^ 2 + R⁻¹ * ‖g t‖ ^ 2)

variable {r R : ℝ} {f g : ℝ → ℂ}

theorem continuous_energy (hf : Continuous f) (hg : Continuous g) :
    Continuous (energy r R f g) := by unfold energy; fun_prop

private theorem inner_le (hR : 0 < R) (x y : ℂ) :
    |2 * inner ℝ x y| ≤ R * ‖x‖ ^ 2 + R⁻¹ * ‖y‖ ^ 2 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y)
    (by norm_num : (0 : ℝ) ≤ 2)) ?_
  field_simp
  nlinarith [sq_nonneg (R * ‖x‖ - ‖y‖)]

private theorem weighted_change (hR : 0 < R) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) {u a b : ℝ} (hab : a ≤ b) (hu : ∀ t ∈ Set.Icc a b, |t - u| ≤ r) :
    (b - u) * ‖f b‖ ^ 2 - (a - u) * ‖f a‖ ^ 2 ≤
      ∫ t in a..b, energy r R f g t := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  let H := fun t => ‖f t‖ ^ 2 + (t - u) * (2 * inner ℝ (f t) (g t))
  have hH : Continuous H := by unfold H; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun s => (s - u) * ‖f s‖ ^ 2) (H t) t := by
    simpa [H] using! (((hasDerivAt_id' t).sub_const u).mul (hf t).norm_sq)
  have he := integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hH.intervalIntegrable a b (μ := volume))
  refine he.symm.le.trans (integral_mono_on hab (hH.intervalIntegrable _ _)
    ((continuous_energy hfc hg).intervalIntegrable _ _) ?_)
  intro t ht
  refine add_le_add le_rfl ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul (hu t ht) (inner_le hR (f t) (g t)) (abs_nonneg _)
    ((abs_nonneg _).trans (hu t ht))

theorem sample_one (hr : 0 < r) (hR : 0 < R) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (a : ℝ) :
    2 * r * ‖f a‖ ^ 2 ≤ ∫ t in Set.Ioc (a - r) (a + r), energy r R f g t := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have he : Continuous (energy r R f g) := continuous_energy hfc hg
  have h₁ := weighted_change (r := r) (u := a - r) hR hf hg
    (show a - r ≤ a by linarith) (by
      rintro t ⟨ht, ht'⟩
      rw [abs_le]; constructor <;> linarith)
  have h₂ := weighted_change (r := r) (u := a + r) hR hf hg
    (show a ≤ a + r by linarith) (by
      rintro t ⟨ht, ht'⟩
      rw [abs_le]; constructor <;> linarith)
  have h := add_le_add h₁ h₂
  rw [integral_add_adjacent_intervals (he.intervalIntegrable _ _) (he.intervalIntegrable _ _),
    integral_of_le (by linarith)] at h
  exact le_trans (le_of_eq (by ring)) h

theorem sample_sum {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (hr : 0 < r) (hR : 0 < R) (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hmem : ∀ i ∈ s, r ≤ α i ∧ α i ≤ 1 - r)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * r ≤ |α i - α j|) :
    2 * r * (∑ i ∈ s, ‖f (α i)‖ ^ 2) ≤ ∫ t in (0 : ℝ)..1, energy r R f g t := by
  let J := fun i => Set.Ioc (α i - r) (α i + r)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have he : Continuous (energy r R f g) := continuous_energy hfc hg
  have hdis : Set.PairwiseDisjoint (s : Set ι) J := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    rintro t ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
    have h := hsep i hi j hj hij
    rcases le_abs.mp h with h | h <;> linarith
  have hsub : (⋃ i ∈ s, J i) ⊆ Set.Ioc 0 1 := by
    intro t ht
    obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.mp ht
    obtain ⟨ha,hb⟩ := hmem i hi
    obtain ⟨h₁,h₂⟩ := hti
    exact ⟨by linarith, by linarith⟩
  rw [mul_sum, integral_of_le zero_le_one]
  refine (sum_le_sum fun i _ => sample_one hr hR hf hg (α i)).trans ?_
  have hu := integral_biUnion_finset (μ := volume) (s := J) (f := energy r R f g)
    s (fun _ _ => measurableSet_Ioc) hdis (fun _ _ => he.integrableOn_Ioc)
  refine hu.symm.le.trans (setIntegral_mono_set he.integrableOn_Ioc ?_
    (Filter.Eventually.of_forall hsub))
  exact Filter.Eventually.of_forall fun t => by change 0 ≤ energy r R f g t; unfold energy; positivity

theorem sample_energy {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (hr : 0 < r) (hR : 0 < R) (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hmem : ∀ i ∈ s, r ≤ α i ∧ α i ≤ 1 - r)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * r ≤ |α i - α j|)
    {B : ℝ} (hB : (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) = B)
    (hgB : (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) ≤ R ^ 2 * B) :
    (∑ i ∈ s, ‖f (α i)‖ ^ 2) ≤ ((2 * r)⁻¹ + R) * B := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * r)
  refine (sample_sum s α hr hR hf hg hmem hsep).trans ?_
  unfold energy
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hB]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgB (by positivity))) hr.le)) ?_
  exact le_of_eq (by field_simp; ring)

end RoughBV

/-! A large sieve inequality with constant π on the interval length. -/

namespace RoughBV
open Finset Real Complex MeasureTheory intervalIntegral
open scoped ComplexConjugate

noncomputable def freq (u : ℝ) (n : ℕ) : ℂ := ((n : ℂ) - u) * (2 * π * I)

noncomputable def poly (s : Finset ℕ) (c : ℕ → ℂ) (u t : ℝ) : ℂ :=
  ∑ n ∈ s, c n * Complex.exp (freq u n * t)

theorem poly_cont (s : Finset ℕ) (c : ℕ → ℂ) (u : ℝ) :
    Continuous (poly s c u) := by unfold poly; fun_prop

theorem poly_deriv (s : Finset ℕ) (c : ℕ → ℂ) (u t : ℝ) :
    HasDerivAt (poly s c u) (poly s (fun n => c n * freq u n) u t) t := by
  unfold poly
  apply HasDerivAt.fun_sum
  intro n _
  have h : HasDerivAt (fun y : ℝ => freq u n * (y : ℂ)) (freq u n) t := by
    simpa only [mul_one] using! ((hasDerivAt_id (t : ℂ)).const_mul (freq u n)).comp_ofReal
  simpa only [mul_assoc, mul_comm (freq u n) (Complex.exp _)] using! h.cexp.const_mul (c n)

theorem poly_shift (s : Finset ℕ) (c : ℕ → ℂ) (u t : ℝ) :
    ‖poly s c u t‖ = ‖poly s c 0 t‖ := by
  have he : poly s c u t = Complex.exp (-(u : ℂ) * (2 * π * I) * t) * poly s c 0 t := by
    rw [poly, poly, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    unfold freq
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp]
  simp

private theorem wave_inner (u : ℝ) (m n : ℕ) :
    (∫ t in (0 : ℝ)..1, Complex.exp (freq u m * t) * conj (Complex.exp (freq u n * t))) =
      if m = n then 1 else 0 := by
  let w := ((m : ℂ) - n) * (2 * π * I)
  have he (t : ℝ) : Complex.exp (freq u m * t) * conj (Complex.exp (freq u n * t)) =
      Complex.exp (w * t) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp [freq, w, map_ofNat]
    ring
  simp_rw [he]
  by_cases h : m = n
  · simp [w, h]
  have hm : (m : ℂ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hw : w ≠ 0 := by unfold w; exact mul_ne_zero hm (by simp [Real.pi_ne_zero])
  have hw1 : Complex.exp w = 1 := by
    unfold w
    rw [sub_mul, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I,
      Complex.exp_nat_mul_two_pi_mul_I, div_one]
  rw [if_neg h, integral_exp_mul_complex hw]
  simp [hw1]

theorem poly_parseval (s : Finset ℕ) (c : ℕ → ℂ) (u : ℝ) :
    (∫ t in (0 : ℝ)..1, ‖poly s c u t‖ ^ 2) = ∑ n ∈ s, ‖c n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  simp only [Complex.ofReal_pow, ← Complex.mul_conj', poly, map_sum, map_mul, sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum (by intros; apply Continuous.intervalIntegrable; fun_prop)]
  refine sum_congr rfl fun m hm => ?_
  rw [intervalIntegral.integral_finsetSum (by intros; apply Continuous.intervalIntegrable; fun_prop)]
  calc
    _ = ∑ n ∈ s, (c m * conj (c n)) * (if m = n then 1 else 0) := by
      refine sum_congr rfl fun n _ => ?_
      rw [← wave_inner u m n, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp
      ring
    _ = _ := by simp [mul_ite, hm]

theorem poly_deriv_energy {s : Finset ℕ} (c : ℕ → ℂ) {u N : ℝ} (_hN : 0 < N)
    (hn : ∀ n ∈ s, |(n : ℝ) - u| ≤ N / 2) :
    (∫ t in (0 : ℝ)..1, ‖poly s (fun n => c n * freq u n) u t‖ ^ 2) ≤
      (π * N) ^ 2 * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  rw [poly_parseval, mul_sum]
  refine sum_le_sum fun n h => ?_
  have hf : ‖freq u n‖ ≤ π * N := by
    have he : ((n : ℂ) - u) = ↑((n : ℝ) - u) := by simp
    rw [freq, he, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos, norm_I, mul_one]
    linarith [mul_le_mul_of_nonneg_right (hn n h) pi_pos.le]
  rw [norm_mul, mul_pow, mul_comm]
  gcongr

theorem additive_large_sieve {ι : Type*} (S : Finset ι) (α : ι → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hmem : ∀ i ∈ S, δ / 2 ≤ α i ∧ α i ≤ 1 - δ / 2)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |α i - α j|)
    {s : Finset ℕ} (c : ℕ → ℂ) {u N : ℝ} (hN : 0 < N)
    (hn : ∀ n ∈ s, |(n : ℝ) - u| ≤ N / 2) :
    (∑ i ∈ S, ‖poly s c 0 (α i)‖ ^ 2) ≤ (δ⁻¹ + π * N) * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have hid : 2 * (δ / 2) = δ := by ring
  have he := sample_energy S α (by positivity : 0 < δ / 2) (by positivity : 0 < π * N)
    (poly_deriv s c u) (poly_cont _ _ _) hmem (by simpa only [hid] using hsep)
    (poly_parseval s c u) (poly_deriv_energy c hN hn)
  simpa only [poly_shift s c u, hid] using he

end RoughBV

/-! Transfer from the additive to the multiplicative large sieve without loss of constants. -/

namespace RoughBV
open Finset DirichletCharacter ZMod
open scoped Classical ComplexConjugate

variable {q : ℕ} [NeZero q]

theorem primitive_gauss_norm {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ stdAddChar‖ ^ 2 = (q : ℝ) := by
  let e : AddChar (ZMod q) ℂ := stdAddChar
  have hi (a : ZMod q) :
      (∑ y : ZMod q, e ((a - 1) * y)) = if a = 1 then (q : ℂ) else 0 := by
    split_ifs with h
    · simp [h, AddChar.map_zero_eq_one, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar q (sub_ne_zero.mpr h))
  have he : gaussSum χ e * star (gaussSum χ e) = (q : ℂ) := by
    calc
      _ = ∑ y : ZMod q, e (-y) * gaussSum χ (e.mulShift y) := by
        rw [star_gaussSum_eq]
        conv_lhs => rhs; unfold gaussSum
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        rw [gaussSum_mulShift_of_isPrimitive e hχ, AddChar.inv_apply]
        ring
      _ = ∑ a : ZMod q, χ a * ∑ y : ZMod q, e ((a - 1) * y) := by
        simp only [gaussSum, AddChar.mulShift_apply, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
        rw [sub_mul, one_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm a y]
        ring
      _ = _ := by simp [hi]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_natCast, Complex.ofReal_pow, ← Complex.mul_conj']
  exact he

noncomputable def unitSet (q : ℕ) [NeZero q] := univ.filter (IsUnit : ZMod q → Prop)

theorem inv_orthogonal (a b : ZMod q) (hb : IsUnit b) :
    (∑ χ : DirichletCharacter ℂ q, star (χ⁻¹ a) * χ⁻¹ b) =
      if b = a then (q.totient : ℂ) else 0 := by
  have he (χ : DirichletCharacter ℂ q) : χ⁻¹ b = χ b⁻¹ := by
    rw [MulChar.inv_apply_eq_inv']
    exact inv_eq_of_mul_eq_one_right (by rw [← map_mul, ZMod.mul_inv_of_unit _ hb, map_one])
  simp_rw [MulChar.star_apply', inv_inv, he _]
  simpa only [mul_comm] using sum_char_inv_mul_char_eq ℂ hb a

noncomputable def projection (v : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) :=
  ∑ a ∈ unitSet q, χ⁻¹ a * v a

theorem projection_energy (v : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖projection v χ‖ ^ 2) =
      (q.totient : ℝ) * ∑ a ∈ unitSet q, ‖v a‖ ^ 2 := by
  have h (z : ℂ) : (↑(‖z‖ ^ 2) : ℂ) = star z * z := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul']; rfl
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, h]
  simp only [projection, star_sum, star_mul, sum_mul_sum]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  calc
    _ = ∑ b ∈ unitSet q, (if b = a then (q.totient : ℂ) else 0) * (star (v a) * v b) := by
      apply sum_congr rfl
      intro b hb
      rw [← inv_orthogonal _ _ (mem_filter.mp hb).2, sum_mul]
      exact sum_congr rfl fun χ _ => by ring
    _ = _ := by simp [ite_mul, ha]

variable (s : Finset ℕ) (c : ℕ → ℂ)

noncomputable def additiveSum (a : ZMod q) :=
  ∑ n ∈ s, c n * stdAddChar ((n : ZMod q) * a)

noncomputable def characterSum (χ : DirichletCharacter ℂ q) := ∑ n ∈ s, c n * χ n

theorem projection_eq {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    projection (additiveSum s c) χ = characterSum s c χ * gaussSum χ⁻¹ stdAddChar := by
  have hi : DirichletCharacter.IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact hχ
  unfold projection
  have he : (∑ a ∈ unitSet q, χ⁻¹ a * additiveSum s c a) =
      ∑ a : ZMod q, χ⁻¹ a * additiveSum s c a := by
    refine sum_subset (filter_subset _ _) ?_
    intro a ha h
    rw [MulChar.map_nonunit _ (fun hu => h (mem_filter.mpr ⟨ha, hu⟩)), zero_mul]
  rw [he]
  simp only [additiveSum, characterSum, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have hh := gaussSum_mulShift_of_isPrimitive stdAddChar hi (n : ZMod q)
  rw [inv_inv] at hh
  rw [mul_assoc, ← hh, gaussSum, mul_sum]
  exact sum_congr rfl fun a _ => by rw [AddChar.mulShift_apply]; ring

theorem multiplicative_transfer (q : ℕ) [NeZero q] :
    (q : ℝ) / (q.totient : ℝ) * (∑ χ ∈ primitives q, ‖characterSum s c χ‖ ^ 2) ≤
      ∑ a ∈ unitSet q, ‖additiveSum s c a‖ ^ 2 := by
  have ht : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_assoc, mul_div_cancel₀ _ ht.ne', ← projection_energy, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := primitives q) (subset_univ _)
    (fun _ _ _ => by positivity))
  refine sum_le_sum fun χ hχ => ?_
  have hp := (mem_filter.mp hχ).2
  have hi : DirichletCharacter.IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact hp
  rw [projection_eq s c hp, norm_mul, mul_pow, primitive_gauss_norm hi, mul_comm]

end RoughBV

/-! Spacing of reduced fractions and the large sieve for primitive characters. -/

namespace RoughBV
open Finset ZMod Real
open scoped Classical

private noncomputable def unitsAt (q : ℕ) : Finset (ZMod q) :=
  if h : q = 0 then ∅ else
    have : NeZero q := ⟨h⟩
    unitSet q

private theorem unitsAt_eq (q : ℕ) [NeZero q] : unitsAt q = unitSet q := by
  rw [unitsAt, dif_neg (NeZero.ne q)]

noncomputable def farey (K : ℕ) := (Icc 2 K).sigma unitsAt

noncomputable def angle (p : Σ q, ZMod q) : ℝ := p.2.val / (p.1 : ℝ)

private theorem farey_data {K q : ℕ} {a : ZMod q} (h : ⟨q,a⟩ ∈ farey K) :
    2 ≤ q ∧ q ≤ K ∧ a.val.Coprime q ∧ 1 ≤ a.val ∧ a.val + 1 ≤ q := by
  obtain ⟨hq, ha⟩ := mem_sigma.mp h
  obtain ⟨hl, hu⟩ := mem_Icc.mp hq
  change 2 ≤ q at hl
  have : NeZero q := ⟨by omega⟩
  change a ∈ unitsAt q at ha
  rw [unitsAt_eq] at ha
  have hc : a.val.Coprime q := ZMod.val_coe_unit_coprime (mem_filter.mp ha).2.unit
  have hp : 1 ≤ a.val := by
    by_contra! he
    rw [show a.val = 0 by omega, Nat.coprime_zero_left] at hc
    omega
  exact ⟨hl, hu, hc, hp, a.val_lt⟩

theorem farey_mem {K : ℕ} (p : Σ q, ZMod q) (h : p ∈ farey K) :
    ((K : ℝ) ^ 2)⁻¹ / 2 ≤ angle p ∧ angle p ≤ 1 - ((K : ℝ) ^ 2)⁻¹ / 2 := by
  obtain ⟨q,a⟩ := p
  obtain ⟨hl, hu, _, hv, hw⟩ := farey_data h
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hK : (q : ℝ) ≤ K := by exact_mod_cast hu
  have hv' : (1 : ℝ) ≤ a.val := by exact_mod_cast hv
  have hw' : (a.val : ℝ) + 1 ≤ q := by exact_mod_cast hw
  have hi : ((K : ℝ) ^ 2)⁻¹ / 2 ≤ 1 / (q : ℝ) := by
    rw [one_div]
    refine (half_le_self (by positivity : 0 ≤ ((K : ℝ) ^ 2)⁻¹)).trans (inv_anti₀ hq ?_)
    nlinarith
  change _ ≤ (a.val : ℝ) / q ∧ (a.val : ℝ) / q ≤ _
  constructor
  · exact hi.trans (div_le_div_of_nonneg_right hv' hq.le)
  · refine le_trans ?_ (sub_le_sub_left hi _)
    field_simp
    linarith

private theorem cross_ne {K q r : ℕ} {a : ZMod q} {b : ZMod r}
    (ha : ⟨q,a⟩ ∈ farey K) (hb : ⟨r,b⟩ ∈ farey K)
    (hne : (⟨q,a⟩ : Σ d, ZMod d) ≠ ⟨r,b⟩) : a.val * r ≠ b.val * q := by
  obtain ⟨hq, _, hca, _, _⟩ := farey_data ha
  obtain ⟨_, _, hcb, _, _⟩ := farey_data hb
  intro he
  have h1 : q ∣ r := hca.symm.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_left _ _)
  have h2 : r ∣ q := hcb.symm.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left _ _)
  have heq := Nat.dvd_antisymm h1 h2
  subst r
  have : NeZero q := ⟨by omega⟩
  have hab := ZMod.val_injective q (Nat.eq_of_mul_eq_mul_right (by omega) he)
  exact hne (by rw [hab])

theorem farey_sep {K : ℕ} (p : Σ q, ZMod q) (hp : p ∈ farey K)
    (s : Σ q, ZMod q) (hs : s ∈ farey K) (hne : p ≠ s) :
    ((K : ℝ) ^ 2)⁻¹ ≤ |angle p - angle s| := by
  obtain ⟨q,a⟩ := p
  obtain ⟨r,b⟩ := s
  obtain ⟨hq, hq', _⟩ := farey_data hp
  obtain ⟨hr, hr', _⟩ := farey_data hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hc : (1 : ℝ) ≤ |(a.val : ℝ) * r - (b.val : ℝ) * q| := by
    rcases lt_or_gt_of_ne (cross_ne hp hs hne) with h | h
    · have h' : (a.val : ℝ) * r + 1 ≤ (b.val : ℝ) * q := by exact_mod_cast h
      exact le_abs.mpr (.inr (by linarith))
    · have h' : (b.val : ℝ) * q + 1 ≤ (a.val : ℝ) * r := by exact_mod_cast h
      exact le_abs.mpr (.inl (by linarith))
  change _ ≤ |(a.val : ℝ) / q - (b.val : ℝ) / r|
  rw [div_sub_div _ _ hq0.ne' hr0.ne', abs_div, abs_of_pos (mul_pos hq0 hr0)]
  have hm : (q : ℝ) * r ≤ (K : ℝ) ^ 2 := by rw [sq]; gcongr
  refine (inv_anti₀ (mul_pos hq0 hr0) hm).trans ?_
  rw [← one_div]
  rw [mul_comm (b.val : ℝ) (q : ℝ)] at hc
  exact div_le_div_of_nonneg_right hc (by positivity)

theorem additiveSum_poly (s : Finset ℕ) (c : ℕ → ℂ) {q : ℕ} [NeZero q] (a : ZMod q) :
    additiveSum s c a = poly s c 0 (angle ⟨q,a⟩) := by
  refine sum_congr rfl fun n _ => ?_
  have he : (n : ZMod q) * a = ↑(n * a.val) := by simp
  rw [he, stdAddChar_apply, toCircle_natCast]
  unfold freq angle
  push_cast
  congr 2
  ring

theorem multiplicative_large_sieve {K : ℕ} (hK : 1 ≤ K) {s : Finset ℕ} (c : ℕ → ℂ)
    {u N : ℝ} (hN : 0 < N) (hn : ∀ n ∈ s, |(n : ℝ) - u| ≤ N / 2) :
    (∑ q ∈ Icc 2 K, (q : ℝ) / (q.totient : ℝ) *
      ∑ χ ∈ primitives q, ‖characterSum s c χ‖ ^ 2) ≤
      ((K : ℝ) ^ 2 + π * N) * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have hδ : 0 < ((K : ℝ) ^ 2)⁻¹ := by positivity
  have he := additive_large_sieve (farey K) angle hδ farey_mem farey_sep c hN hn
  rw [inv_inv, farey, sum_sigma] at he
  refine le_trans (sum_le_sum fun q hq => ?_) he
  have : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
  rw [unitsAt_eq]
  simpa only [additiveSum_poly] using multiplicative_transfer s c q

end RoughBV

/-! Fourier separation of a variable hyperbolic cutoff. -/

namespace RoughBV
open Finset ZMod Real

noncomputable def box {q : ℕ} (s t : Finset ℕ) (c d : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (y : ℕ) :=
  ∑ m ∈ s, ∑ n ∈ t, if m * n ≤ y then c m * d n * χ ↑(m*n) else 0

noncomputable def boxMax {q : ℕ} (s t : Finset ℕ) (c d : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (X : ℕ) :=
  (range (X + 1)).sup' (by simp) fun y => ‖box s t c d χ y‖

variable {P X : ℕ} [NeZero P]

noncomputable def modulate (X : ℕ) (a : ZMod P) (c : ℕ → ℂ) (n : ℕ) :=
  c n * stdAddChar ((grid X n : ZMod P) * a)

theorem modulate_norm (X : ℕ) (a : ZMod P) (c : ℕ → ℂ) (n : ℕ) :
    ‖modulate X a c n‖ = ‖c n‖ := by simp [modulate]

theorem grid_kernel (hp : P = period X) {m n y : ℕ} (hm : m ∈ Icc 1 X)
    (hn : n ∈ Icc 1 X) (hy : y ∈ Icc 1 X) :
    (∑ a : ZMod P, geom a (halfPeriod X) *
      stdAddChar (((grid X m : ZMod P) + (grid X n : ZMod P) - (grid X y : ZMod P)) * a)) =
      if m * n ≤ y then (P : ℂ) else 0 := by
  obtain ⟨hm1, hmX⟩ := mem_Icc.mp hm
  obtain ⟨hn1, hnX⟩ := mem_Icc.mp hn
  obtain ⟨hy1, hyX⟩ := mem_Icc.mp hy
  have h1 : grid X m + grid X n + halfPeriod X ≤ P := by
    rw [hp, period]
    unfold halfPeriod
    have := grid_upper hm1 hmX
    have := grid_upper hn1 hnX
    omega
  have h2 : grid X y < halfPeriod X := by
    unfold halfPeriod
    have := grid_upper hy1 hyX
    omega
  simp only [cutoff_kernel h1 h2, grid_separates hm1 hn1 hy1 hyX]

theorem separate_box {q y : ℕ} {s t : Finset ℕ} (c d : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (hp : P = period X)
    (hs : s ⊆ Icc 1 X) (ht : t ⊆ Icc 1 X) (hy : y ∈ Icc 1 X) :
    (P : ℂ) * box s t c d χ y =
      ∑ a : ZMod P, (geom a (halfPeriod X) * stdAddChar (-((grid X y : ZMod P) * a))) *
        (characterSum s (modulate X a c) χ * characterSum t (modulate X a d) χ) := by
  simp only [characterSum, sum_mul_sum]
  simp only [box, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  calc
    _ = (if m * n ≤ y then (P : ℂ) else 0) * (c m * d n * χ ↑(m*n)) := by
      split_ifs <;> simp
    _ = _ := by
      rw [← grid_kernel hp (hs hm) (ht hn) hy, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [sub_mul, add_mul, sub_eq_add_neg, AddChar.map_add_eq_mul,
        AddChar.map_add_eq_mul, Nat.cast_mul, map_mul χ]
      unfold modulate
      ring

theorem boxMax_le {q : ℕ} {s t : Finset ℕ} (c d : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (hp : P = period X)
    (hs : s ⊆ Icc 1 X) (ht : t ⊆ Icc 1 X) :
    boxMax s t c d χ X ≤
      ∑ a : ZMod P, (‖geom a (halfPeriod X)‖ / (P : ℝ)) *
        (‖characterSum s (modulate X a c) χ‖ * ‖characterSum t (modulate X a d) χ‖) := by
  refine sup'_le _ _ fun y hy => ?_
  by_cases h : y = 0
  · have he : box s t c d χ y = 0 := by
      refine sum_eq_zero fun m hm => sum_eq_zero fun n hn => if_neg ?_
      exact not_le.mpr (h.symm ▸ Nat.mul_pos (mem_Icc.mp (hs hm)).1 (mem_Icc.mp (ht hn)).1)
    rw [he, norm_zero]
    exact sum_nonneg fun _ _ => by positivity
  have hy' := mem_Icc.mpr ⟨Nat.pos_of_ne_zero h, Nat.le_of_lt_succ (mem_range.mp hy)⟩
  have hP : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  apply le_of_mul_le_mul_left _ hP
  rw [← Complex.norm_natCast P, ← norm_mul, separate_box c d χ hp hs ht hy',
    Complex.norm_natCast, mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun a _ => ?_)
  rw [← mul_assoc (P : ℝ), mul_div_cancel₀ _ hP.ne', norm_mul, norm_mul, norm_mul,
    AddChar.norm_apply, mul_one]

end RoughBV

/-! A bilinear large sieve with a maximum over the hyperbolic cutoff. -/

namespace RoughBV
open Finset Real

noncomputable def family (K : ℕ) := (Icc 2 K).sigma primitives

noncomputable def weight (q : ℕ) := (q : ℝ) / q.totient

theorem weight_nonneg (q : ℕ) : 0 ≤ weight q := by unfold weight; positivity

noncomputable def lsBound (K : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) (M : ℝ) :=
  ((K : ℝ) ^ 2 + π * M) * ∑ m ∈ s, ‖c m‖ ^ 2

theorem weighted_energy {K : ℕ} (hK : 1 ≤ K) {s : Finset ℕ} (c : ℕ → ℂ)
    {u M : ℝ} (hM : 0 < M) (hm : ∀ m ∈ s, |(m : ℝ) - u| ≤ M / 2)
    {P : ℕ} [NeZero P] (X : ℕ) (a : ZMod P) :
    (∑ p ∈ family K, (√(weight p.1) * ‖characterSum s (modulate X a c) p.2‖) ^ 2) ≤
      lsBound K s c M := by
  simp only [family, sum_sigma, mul_pow, sq_sqrt (weight_nonneg _), ← mul_sum]
  have he := multiplicative_large_sieve hK (modulate X a c) hM hm
  simp only [modulate_norm] at he
  exact he

theorem weighted_product {K : ℕ} (hK : 1 ≤ K) {s t : Finset ℕ} (c d : ℕ → ℂ)
    {u v M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hm : ∀ m ∈ s, |(m : ℝ) - u| ≤ M / 2) (hn : ∀ n ∈ t, |(n : ℝ) - v| ≤ N / 2)
    {P : ℕ} [NeZero P] (X : ℕ) (a : ZMod P) :
    (∑ p ∈ family K, weight p.1 * (‖characterSum s (modulate X a c) p.2‖ *
      ‖characterSum t (modulate X a d) p.2‖)) ≤
      √(lsBound K s c M) * √(lsBound K t d N) := by
  have he := Real.sum_mul_le_sqrt_mul_sqrt (family K)
    (fun p => √(weight p.1) * ‖characterSum s (modulate X a c) p.2‖)
    (fun p => √(weight p.1) * ‖characterSum t (modulate X a d) p.2‖)
  have hs := weighted_energy hK c hM hm X a
  have ht := weighted_energy hK d hN hn X a
  refine le_trans ?_ (he.trans (mul_le_mul (sqrt_le_sqrt hs) (sqrt_le_sqrt ht)
    (sqrt_nonneg _) (sqrt_nonneg _)))
  refine sum_le_sum fun p _ => le_of_eq ?_
  rw [mul_mul_mul_comm (√(weight p.1)) _ (√(weight p.1)), mul_self_sqrt (weight_nonneg _)]

private theorem normalized_geom {P X : ℕ} [NeZero P] (hp : P = period X) :
    (∑ a : ZMod P, ‖geom a (halfPeriod X)‖ / (P : ℝ)) ≤ 2 + log P := by
  have hP : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  rw [← sum_div, div_le_iff₀ hP]
  have hl : (halfPeriod X : ℝ) ≤ P := by
    exact_mod_cast (show halfPeriod X ≤ P by rw [hp, period]; omega)
  linarith [geom_sum_norm P (halfPeriod X)]

theorem max_large_sieve_grid {K X P : ℕ} [NeZero P] (hp : P = period X) (hK : 1 ≤ K)
    {s t : Finset ℕ} (hs : s ⊆ Icc 1 X) (ht : t ⊆ Icc 1 X) (c d : ℕ → ℂ)
    {u v M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hm : ∀ m ∈ s, |(m : ℝ) - u| ≤ M / 2) (hn : ∀ n ∈ t, |(n : ℝ) - v| ≤ N / 2) :
    (∑ p ∈ family K, weight p.1 * boxMax s t c d p.2 X) ≤
      (2 + log P) * (√(lsBound K s c M) * √(lsBound K t d N)) := by
  refine (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (boxMax_le c d p.2 hp hs ht)
    (weight_nonneg p.1)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (normalized_geom hp) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  have hb := weighted_product hK c d hM hN hm hn X a
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ ‖geom a (halfPeriod X)‖ / (P : ℝ)))
  rw [mul_sum]
  exact sum_le_sum fun p _ => le_of_eq (mul_left_comm _ _ _)

theorem max_large_sieve {K : ℕ} {x : ℝ} (hx : 1 ≤ x) (hl : 6 ≤ log x) (hK : 1 ≤ K)
    {s t : Finset ℕ} (hs : s ⊆ Icc 1 ⌊x⌋₊) (ht : t ⊆ Icc 1 ⌊x⌋₊) (c d : ℕ → ℂ)
    {u v M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hm : ∀ m ∈ s, |(m : ℝ) - u| ≤ M / 2) (hn : ∀ n ∈ t, |(n : ℝ) - v| ≤ N / 2) :
    (∑ q ∈ Icc 2 K, weight q * ∑ χ ∈ primitives q, boxMax s t c d χ ⌊x⌋₊) ≤
      3 * log x * (√(lsBound K s c M) * √(lsBound K t d N)) := by
  have : NeZero (period ⌊x⌋₊) := ⟨(period_pos _).ne'⟩
  have he := max_large_sieve_grid (P := period ⌊x⌋₊) rfl hK hs ht c d hM hN hm hn
  rw [family, sum_sigma] at he
  simp only [mul_sum]
  exact he.trans (mul_le_mul_of_nonneg_right (period_log hx hl) (by positivity))

end RoughBV

/-! The common cutoff and dyadic scales for Vaughan's identity. -/

namespace RoughBV
open Real Finset

structure Params (x K W : ℝ) : Prop where
  hx : 1 ≤ x
  hl : 90 ≤ log x
  hk : 1 ≤ K
  hkx : K ≤ √x
  hw : 1 ≤ W
  hwx : W ≤ x
  hw3 : W ^ 3 ≤ x
  hsmall : W * K ≤ x ^ (2 / 3 : ℝ)
  hlarge : K * x / √W ≤ x ^ (5 / 6 : ℝ) * K + x ^ (2 / 3 : ℝ) * K * √K
  hcover : x / W ≤ W * 2 ^ ⌊log x⌋₊

theorem parameters {x K : ℝ} (hx : 1 ≤ x) (hl : 90 ≤ log x)
    (hk : 1 ≤ K) (hkx : K ≤ √x) : ∃ W, Params x K W := by
  have hx0 : 0 < x := by linarith
  have hk0 : 0 < K := by linarith
  let W := min (x ^ (1 / 3 : ℝ)) (x ^ (2 / 3 : ℝ) / K)
  have hw1 : x ^ (1 / 6 : ℝ) ≤ W := by
    refine le_min (rpow_le_rpow_of_exponent_le hx (by norm_num)) ((le_div_iff₀ hk0).mpr ?_)
    refine (mul_le_mul_of_nonneg_left hkx (by positivity : 0 ≤ x ^ (1 / 6 : ℝ))).trans ?_
    rw [sqrt_eq_rpow, ← rpow_add hx0]
    exact le_of_eq (by norm_num)
  have hw : 1 ≤ W := (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans hw1
  have hw0 : 0 < W := by linarith
  have hw2 : W ≤ x ^ (1 / 3 : ℝ) := min_le_left _ _
  have hwx : W ≤ x := hw2.trans ((rpow_le_rpow_of_exponent_le hx (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans (rpow_one x).le)
  refine ⟨W, hx, hl, hk, hkx, hw, hwx, ?_, ?_, ?_, ?_⟩
  · refine (pow_le_pow_left₀ hw0.le hw2 3).trans ?_
    rw [← rpow_mul_natCast hx0.le]
    norm_num
  · exact (le_div_iff₀ hk0).mp (min_le_right _ _)
  · rcases min_choice (x ^ (1 / 3 : ℝ)) (x ^ (2 / 3 : ℝ) / K) with he | he
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [div_le_iff₀ (by positivity : 0 < √W), show W = _ from he,
        sqrt_eq_rpow, ← rpow_mul hx0.le, mul_right_comm, ← rpow_add hx0]
      norm_num
      exact le_of_eq (by ring)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [div_le_iff₀ (by positivity : 0 < √W), show W = _ from he,
        sqrt_div (by positivity)]
      have heq : x ^ (2 / 3 : ℝ) * √(x ^ (2 / 3 : ℝ)) = x := by
        rw [sqrt_eq_rpow, ← rpow_mul hx0.le, ← rpow_add hx0]
        norm_num
      field_simp
      exact heq.ge
  · have hlog : 1 / 6 * log x ≤ log W := by
      have hh := log_le_log (by positivity) hw1
      rwa [log_rpow hx0] at hh
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_div hx0.ne' hw0.ne', log_mul hw0.ne' (by positivity), log_pow]
    have hf := Nat.lt_floor_add_one (log x)
    linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (Nat.cast_nonneg (α := ℝ) ⌊log x⌋₊)]

noncomputable def block (W : ℝ) (j : ℕ) := W * 2 ^ j

theorem block_pos {W : ℝ} (hw : 1 ≤ W) (j : ℕ) : 0 < block W j := by
  unfold block
  positivity

theorem block_ge {W : ℝ} (hw : 1 ≤ W) (j : ℕ) : W ≤ block W j :=
  le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))

theorem block_succ (W : ℝ) (j : ℕ) : block W (j+1) = 2 * block W j := by
  unfold block
  rw [pow_succ]
  ring

noncomputable def segment (x W M : ℝ) :=
  (Icc 1 ⌊x⌋₊).filter fun m : ℕ => M < m ∧ (m : ℝ) ≤ 2 * M ∧ (m : ℝ) ≤ x / W

theorem segment_center {x W M : ℝ} {m : ℕ} (hm : m ∈ segment x W M) :
    |(m : ℝ) - 3 * M / 2| ≤ M / 2 := by
  obtain ⟨_,hm,hu,_⟩ := mem_filter.mp hm
  rw [abs_le]
  constructor <;> linarith

theorem segment_card {x W M : ℝ} (hM : 0 < M) :
    ((segment x W M).card : ℝ) ≤ 2 * M := by
  have hsub : segment x W M ⊆ Icc 1 ⌊2 * M⌋₊ := by
    intro m hm
    obtain ⟨h,_,hu,_⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨(mem_Icc.mp h).1, Nat.le_floor hu⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.le_floor_iff (by positivity)).mp hc

end RoughBV

/-! Summation budget for the two bilinear parts of the identity. -/

namespace RoughBV
open Finset Real

noncomputable def cost (x K W : ℝ) := K ^ 2 * √x + 4 * (K * x / √W) + 4 * x

theorem cost_nonneg {x K W : ℝ} (p : Params x K W) : 0 ≤ cost x K W := by
  have := p.hx
  have := p.hk
  unfold cost
  positivity

theorem ls_sqrt_bound {K : ℕ} {s : Finset ℕ} {c : ℕ → ℂ} {M B : ℝ}
    (hm : 0 < M) (hb : 0 ≤ B) (h : (∑ m ∈ s, ‖c m‖ ^ 2) ≤ M * B ^ 2) :
    √(lsBound K s c M) ≤ ((K : ℝ) + 2 * √M) * (√M * B) := by
  have hK : (K : ℝ) ^ 2 + π * M ≤ ((K : ℝ) + 2 * √M) ^ 2 := by
    nlinarith [sq_sqrt hm.le, mul_le_mul_of_nonneg_right pi_lt_four.le hm.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sqrt_nonneg M)]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow (√M) B, sq_sqrt hm.le]
  exact mul_le_mul hK h (by positivity) (by positivity)

theorem cost_product {x K W M N : ℝ} (p : Params x K W) (hm : W ≤ M) (hn : W ≤ N)
    (he : M * N = x) :
    (K + 2 * √M) * (K + 2 * √N) * (√M * √N) ≤ cost x K W := by
  have hw : 0 < W := by linarith [p.hw]
  have hm0 := hw.trans_le hm
  have hn0 := hw.trans_le hn
  have hx0 : 0 < x := by linarith [p.hx]
  have hk0 : 0 < K := by linarith [p.hk]
  have hs : √M * √N = √x := by rw [← sqrt_mul hm0.le, he]
  have h1 : √M * √x ≤ x / √W := by
    rw [le_div_iff₀ (by positivity : 0 < √W), mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt hn) (sqrt_nonneg _)) (sqrt_nonneg _)).trans
        (le_of_eq (by rw [hs, mul_self_sqrt hx0.le]))
  have h2 : √N * √x ≤ x / √W := by
    rw [le_div_iff₀ (by positivity : 0 < √W), mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt hm) (sqrt_nonneg _)) (sqrt_nonneg _)).trans
        (le_of_eq (by rw [mul_comm (√N), hs, mul_self_sqrt hx0.le]))
  calc
    _ = K ^ 2 * √x + 2 * K * (√M * √x + √N * √x) + 4 * x := by
      rw [hs]
      have hh : √M * √N * √x = x := by rw [hs, mul_self_sqrt hx0.le]
      linarith
    _ ≤ _ := by
      unfold cost
      rw [mul_div_assoc]
      linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hk0.le]

theorem box_budget {x W M N : ℝ} {K : ℕ} (p : Params x K W) (hm : W ≤ M) (hn : W ≤ N)
    (he : M * N = x) {s t : Finset ℕ} {c d : ℕ → ℂ}
    (hc : (∑ m ∈ s, ‖c m‖ ^ 2) ≤ 24 * M * log x ^ 2)
    (hd : (∑ n ∈ t, ‖d n‖ ^ 2) ≤ 6 * N * log x) :
    3 * log x * (√(lsBound K s c M) * √(lsBound K t d N)) ≤
      45 * (log x ^ 2 * √(log x)) * cost x K W := by
  have hw : 0 < W := by linarith [p.hw]
  have hm0 := hw.trans_le hm
  have hn0 := hw.trans_le hn
  have hl : 0 < log x := by linarith [p.hl]
  have h1 := ls_sqrt_bound (K := K) hm0 (by positivity : 0 ≤ 5 * log x)
    (hc.trans (by nlinarith [mul_nonneg hm0.le (sq_nonneg (log x))]))
  have h2 := ls_sqrt_bound (K := K) hn0 (by positivity : 0 ≤ 3 * √(log x))
    (hd.trans (by rw [mul_pow, sq_sqrt hl.le]; nlinarith))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
    (by positivity : 0 ≤ 3 * log x)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_product p hm hn he)
    (by positivity : 0 ≤ 45 * (log x ^ 2 * √(log x))))
  exact le_of_eq (by ring)

theorem mean_budget {x K W : ℝ} (p : Params x K W) :
    4 * (K ^ 2 * √K * W) * log x ^ 2 +
      2 * (45 * (log x ^ 3 * √(log x)) * cost x K W) ≤
      110 * log x ^ (7 / 2 : ℝ) *
        (4 * x + 2 * √x * K ^ 2 + 6 * x ^ (2 / 3 : ℝ) * K * √K +
          5 * x ^ (5 / 6 : ℝ) * K) := by
  have hx0 : 0 < x := by linarith [p.hx]
  have hk0 : 0 < K := by linarith [p.hk]
  have hl : 1 ≤ log x := by linarith [p.hl]
  have hs : 1 ≤ √(log x) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hL : log x ^ 2 ≤ log x ^ 3 * √(log x) :=
    (pow_le_pow_right₀ hl (by decide : 2 ≤ 3)).trans (le_mul_of_one_le_right (by positivity) hs)
  have h1 : K ^ 2 * √K * W ≤ x ^ (2 / 3 : ℝ) * K * √K := by
    linarith [mul_le_mul_of_nonneg_right p.hsmall (by positivity : 0 ≤ K * √K)]
  have h2 : 4 * (x ^ (2 / 3 : ℝ) * K * √K) + 90 * cost x K W ≤
      110 * (4 * x + 2 * √x * K ^ 2 + 6 * x ^ (2 / 3 : ℝ) * K * √K +
          5 * x ^ (5 / 6 : ℝ) * K) := by
    unfold cost
    linarith [p.hlarge, show 0 ≤ √x * K ^ 2 by positivity,
      show 0 ≤ x ^ (2 / 3 : ℝ) * K * √K by positivity, show 0 ≤ x ^ (5 / 6 : ℝ) * K by positivity]
  rw [show (7 / 2 : ℝ) = ↑(3 : ℕ) + 1 / 2 by norm_num,
    rpow_add (by linarith : 0 < log x), rpow_natCast, ← sqrt_eq_rpow]
  linarith [mul_le_mul h1 hL (by positivity) (by positivity),
    mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ log x ^ 3 * √(log x))]

end RoughBV

/-! Dyadic partition of the convolution sums. -/

namespace RoughBV
open Finset Real

noncomputable def rightSide (x M : ℝ) := Icc 1 ⌊x / M⌋₊

noncomputable def coeffOf (f : ArithmeticFunction ℝ) (n : ℕ) : ℂ := f n

noncomputable def bilinear {q : ℕ} (f g : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) (X y m : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 X, if m * n ≤ y then coeffOf f m * coeffOf g n * χ ↑(m*n) else 0

theorem twist_product {q X y : ℕ} (χ : DirichletCharacter ℂ q) (hy : y ≤ X)
    (f g : ArithmeticFunction ℝ) :
    twist (fun n => χ n) y (f*g) = ∑ m ∈ Icc 1 X, bilinear f g χ X y m := by
  have he : range (y + 1) = insert 0 (Icc 1 y) := by
    ext i; simp; omega
  have h (n : ℕ) : (↑((f*g) n) : ℂ) * χ n =
      ∑ p ∈ n.divisorsAntidiagonal, coeffOf f p.1 * coeffOf g p.2 * χ ↑(p.1 * p.2) := by
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [(Nat.mem_divisorsAntidiagonal.mp hp).1, Complex.ofReal_mul]
    rfl
  rw [twist, he, sum_insert (by simp)]
  simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, zero_add]
  simp_rw [h]
  rw [hyperbola_sum y (fun m n => coeffOf f m * coeffOf g n * χ ↑(m*n))]
  unfold bilinear
  rw [← sum_product', ← sum_product']
  refine sum_subset (product_subset_product (Icc_subset_Icc_right hy) (Icc_subset_Icc_right hy)) ?_
  rintro ⟨m,n⟩ hp hnp
  obtain ⟨hm,hn⟩ := mem_product.mp hp
  refine if_neg fun hle => hnp (mem_product.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
    (Nat.le_mul_of_pos_right m (mem_Icc.mp hn).1).trans hle⟩,
    mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (Nat.le_mul_of_pos_left n (mem_Icc.mp hm).1).trans hle⟩⟩)

theorem dyadic_sum {x K W : ℝ} (p : Params x K W) (F : ℕ → ℂ) :
    (∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m : ℕ => W < (m : ℝ) ∧ (m : ℝ) ≤ x / W), F m) =
      ∑ i ∈ range ⌊log x⌋₊, ∑ m ∈ segment x W (block W i), F m := by
  let S := fun j => (Icc 1 ⌊x⌋₊).filter fun m : ℕ =>
    W < (m : ℝ) ∧ (m : ℝ) ≤ block W j ∧ (m : ℝ) ≤ x / W
  have he (j : ℕ) : (∑ m ∈ S j, F m) =
      ∑ i ∈ range j, ∑ m ∈ segment x W (block W i), F m := by
    induction j with
    | zero =>
      rw [sum_range_zero]
      apply sum_eq_zero
      intro m hm
      simp only [S, mem_filter, block, pow_zero, mul_one] at hm
      exact False.elim (hm.2.1.not_ge hm.2.2.1)
    | succ j ih =>
      have hu : S (j+1) = S j ∪ segment x W (block W j) := by
        ext m
        simp only [S, segment, mem_union, mem_filter, block_succ]
        have hg := block_ge p.hw j
        have hp := block_pos p.hw j
        grind
      have hd : Disjoint (S j) (segment x W (block W j)) := by
        refine disjoint_left.mpr fun m hm hn => ?_
        exact (mem_filter.mp hn).2.1.not_ge (mem_filter.mp hm).2.2.1
      rw [hu, sum_union hd, ih, sum_range_succ]
  rw [← he]
  apply sum_congr _ (fun _ _ => rfl)
  ext m
  have hc : x / W ≤ block W ⌊log x⌋₊ := p.hcover
  simp only [S, mem_filter]
  grind

theorem right_subset {x M : ℝ} (hM : 1 ≤ M) (hx : 1 ≤ x) :
    rightSide x M ⊆ Icc 1 ⌊x⌋₊ :=
  Icc_subset_Icc_right (Nat.floor_mono (div_le_self (by linarith) hM))

theorem bilinear_box {x W M : ℝ} (hx : 1 ≤ x) (hM : 1 ≤ M)
    {q y : ℕ} (χ : DirichletCharacter ℂ q) (hy : y ≤ ⌊x⌋₊) (f g : ArithmeticFunction ℝ) :
    (∑ m ∈ segment x W M, bilinear f g χ ⌊x⌋₊ y m) =
      box (segment x W M) (rightSide x M) (coeffOf f) (coeffOf g) χ y := by
  symm
  refine sum_congr rfl fun m hm => sum_subset (right_subset hM hx) ?_
  intro n hn hne
  refine if_neg fun h => hne (mem_Icc.mpr ⟨(mem_Icc.mp hn).1, Nat.le_floor ?_⟩)
  have hxy := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hy
  have hmn : (m : ℝ) * n ≤ y := by exact_mod_cast h
  rw [le_div_iff₀ (by linarith : 0 < M), mul_comm]
  exact (mul_le_mul_of_nonneg_right (mem_filter.mp hm).2.1.le (by positivity)).trans
    (hmn.trans hxy)

noncomputable def longMax {q : ℕ} (x W : ℝ) (f g : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) :=
  ∑ i ∈ range ⌊log x⌋₊, boxMax (segment x W (block W i)) (rightSide x (block W i))
    (coeffOf f) (coeffOf g) χ ⌊x⌋₊

theorem longMax_bound {x K W : ℝ} (p : Params x K W) {q y : ℕ}
    (χ : DirichletCharacter ℂ q) (hy : y ≤ ⌊x⌋₊) (f g : ArithmeticFunction ℝ) :
    ‖∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m : ℕ => W < (m : ℝ) ∧ (m : ℝ) ≤ x / W),
      bilinear f g χ ⌊x⌋₊ y m‖ ≤ longMax x W f g χ := by
  rw [dyadic_sum p]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [bilinear_box p.hx (p.hw.trans (block_ge p.hw i)) χ hy]
  exact le_sup' (fun z => ‖box _ _ _ _ χ z‖) (mem_range.mpr (Nat.lt_succ_of_le hy))

end RoughBV

/-! Uniform estimates for the long Type I and Type II sums. -/

namespace RoughBV
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg zeta)

def LongWeights (x W : ℝ) (f g : ArithmeticFunction ℝ) : Prop :=
  ∀ M : ℝ, W ≤ M → M ≤ x / W →
    (∑ m ∈ segment x W M, ‖coeffOf f m‖ ^ 2) ≤ 24 * M * log x ^ 2 ∧
    (∑ n ∈ rightSide x M, ‖coeffOf g n‖ ^ 2) ≤ 6 * (x / M) * log x

theorem typeOne_weights {x K W : ℝ} (p : Params x K W) :
    LongWeights x W (typeOne ⌊W⌋₊ ⌊W⌋₊) (zeta : ArithmeticFunction ℝ) := by
  intro M hm _
  have hl : 1 ≤ log x := by linarith [p.hl]
  have hx : 0 < x := by linarith [p.hx]
  have hm0 : 0 < M := by linarith [p.hw]
  constructor
  · calc
      _ ≤ ∑ _ ∈ segment x W M, log x ^ 2 := by
        refine sum_le_sum fun m h => ?_
        obtain ⟨hm1,hm2⟩ := mem_Icc.mp (mem_filter.mp h).1
        have h1 : (0 : ℝ) < m := by exact_mod_cast hm1
        have h2 := (Nat.le_floor_iff hx.le).mp hm2
        rw [coeffOf, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((typeOne_abs _ _ _).trans (log_le_log h1 h2)) 2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((segment_card hm0).trans (by linarith)) (sq_nonneg _)
  · have he (n : ℕ) (hn : n ∈ rightSide x M) :
        ‖coeffOf (zeta : ArithmeticFunction ℝ) n‖ ^ 2 = 1 := by
      have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
      simp [coeffOf, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn0]
    rw [sum_congr rfl he, sum_const, rightSide, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one]
    refine (Nat.floor_le (by positivity : 0 ≤ x/M)).trans ?_
    nlinarith [div_nonneg hx.le hm0.le]

theorem typeTwo_weights {x K W : ℝ} (p : Params x K W) :
    LongWeights x W (typeTwo ⌊W⌋₊) (vonMangoldt - psiPart ⌊W⌋₊) := by
  intro M hm hu
  have hl : 1 ≤ log x := by linarith [p.hl]
  have hx : 0 < x := by linarith [p.hx]
  have hw : 0 < W := by linarith [p.hw]
  have hm0 := hw.trans_le hm
  constructor
  · have hs : segment x W M ⊆ Icc 2 ⌊2 * M⌋₊ := by
      intro m h
      obtain ⟨_,h1,h2,_⟩ := mem_filter.mp h
      have h3 : 1 < m := by exact_mod_cast (show (1 : ℝ) < m by linarith [p.hw])
      exact mem_Icc.mpr ⟨h3, Nat.le_floor h2⟩
    simp only [coeffOf, Complex.norm_real, Real.norm_eq_abs]
    refine (typeTwo_second_moment hl ((Nat.floor_le hw.le).trans p.hwx) hs).trans ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith [Nat.floor_le (by positivity : 0 ≤ 2*M)]
  · have h1 : 1 ≤ x / M := (le_div_iff₀ hm0).mpr (by
      linarith [div_le_self hx.le p.hw])
    have h2 : x / M ≤ x := div_le_self hx.le (p.hw.trans hm)
    have hs : rightSide x M ⊆ range (⌊x/M⌋₊ + 1) :=
      fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp h).2)
    refine le_trans ?_ (lambda_second_moment h1 h2 hs)
    refine sum_le_sum fun n _ => ?_
    rw [coeffOf, Complex.norm_real, Real.norm_eq_abs, sq_abs, tail_apply]
    split_ifs <;> simp

theorem long_block_bound {x W M : ℝ} {K : ℕ} (p : Params x K W) (hm : W ≤ M)
    {f g : ArithmeticFunction ℝ} (h : LongWeights x W f g) :
    (∑ z ∈ family K, weight z.1 * boxMax (segment x W M) (rightSide x M)
      (coeffOf f) (coeffOf g) z.2 ⌊x⌋₊) ≤ 45 * (log x ^ 2 * √(log x)) * cost x K W := by
  have hl : 1 ≤ log x := by linarith [p.hl]
  have hx : 0 < x := by linarith [p.hx]
  have hw : 0 < W := by linarith [p.hw]
  have hm0 := hw.trans_le hm
  have hn0 : 0 < x / M := by positivity
  by_cases hu : M ≤ x / W
  · have hn : W ≤ x / M := (le_div_iff₀ hm0).mpr (by rw [mul_comm]; exact (le_div_iff₀ hw).mp hu)
    have hk : 1 ≤ K := by exact_mod_cast p.hk
    have hc (n : ℕ) (hh : n ∈ rightSide x M) : |(n : ℝ) - x / M / 2| ≤ x / M / 2 := by
      have ht := (Nat.le_floor_iff hn0.le).mp (mem_Icc.mp hh).2
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs : segment x W M ⊆ Icc 1 ⌊x⌋₊ := filter_subset _ _
    rw [family, sum_sigma]
    simp only [← mul_sum]
    refine (max_large_sieve p.hx (by linarith [p.hl]) hk hs (right_subset (p.hw.trans hm) p.hx)
      (coeffOf f) (coeffOf g) hm0 hn0 (fun _ => segment_center) hc).trans ?_
    exact box_budget p hm hn (mul_div_cancel₀ x hm0.ne') (h M hm hu).1 (h M hm hu).2
  · have hs : segment x W M = ∅ := by
      refine eq_empty_of_forall_notMem fun m h => ?_
      exact hu ((mem_filter.mp h).2.1.le.trans (mem_filter.mp h).2.2.2)
    rw [hs]
    refine le_trans (b := ∑ _ ∈ family K, (0 : ℝ)) (sum_le_sum fun z _ => ?_) ?_
    · apply mul_nonpos_of_nonneg_of_nonpos (weight_nonneg _)
      exact sup'_le _ _ fun _ _ => by simp [box]
    · rw [sum_const_zero]
      exact mul_nonneg (by positivity) (cost_nonneg p)

theorem long_total {x W : ℝ} {K : ℕ} (p : Params x K W)
    {f g : ArithmeticFunction ℝ} (h : LongWeights x W f g) :
    (∑ z ∈ family K, weight z.1 * longMax x W f g z.2) ≤
      45 * (log x ^ 3 * √(log x)) * cost x K W := by
  simp only [longMax, mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun i _ => long_block_bound p (block_ge p.hw i) h).trans ?_
  rw [sum_const, nsmul_eq_mul, card_range]
  have hl : 0 ≤ log x := by linarith [p.hl]
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le hl)
    (mul_nonneg (by positivity) (cost_nonneg p))).trans ?_
  exact le_of_eq (by ring)

end RoughBV

/-! Bounds for the two inner sums in Vaughan's Type I terms. -/

namespace RoughBV
open Finset ZMod Real DirichletCharacter
open scoped Classical

variable {q : ℕ} [NeZero q]

theorem unit_geom (hq : 2 ≤ q) (H : ℕ) :
    (∑ a ∈ unitSet q, ‖geom a H‖) ≤ q * (1 + log q) := by
  have ht (a : ZMod q) (ha : a ∈ unitSet q) : a ≠ 0 := by
    have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
    exact (mem_filter.mp ha).2.ne_zero
  refine (sum_le_sum fun a ha => geom_off_zero a H (ht a ha)).trans ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have he := Equiv.sum_comp (Equiv.neg (ZMod q)) (fun a => (a.val : ℝ)⁻¹)
  simp only [Equiv.neg_apply] at he
  rw [he]
  linarith [mul_le_mul_of_nonneg_left (val_reciprocal q) (Nat.cast_nonneg (α := ℝ) q)]

noncomputable def pv (q : ℕ) := √q * (1 + log q)

theorem primitive_interval (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (H : ℕ) :
    ‖∑ n ∈ range H, χ n‖ ≤ pv q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hi : DirichletCharacter.IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact hχ
  have hn : ‖gaussSum χ⁻¹ stdAddChar‖ = √q := by
    rw [← primitive_gauss_norm hi, sqrt_sq (norm_nonneg _)]
  have he := projection_eq (range H) (fun _ => 1) hχ
  simp only [characterSum, one_mul] at he
  apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos hq0)
  conv_lhs => rw [← hn, ← norm_mul, ← he]
  have hp : pv q * √q = q * (1 + log q) := by
    rw [pv, mul_right_comm, mul_self_sqrt hq0.le]
  rw [hp]
  refine (norm_sum_le ..).trans (le_trans ?_ (unit_geom hq H))
  refine sum_le_sum fun a _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one χ⁻¹ a)).trans ?_
  simp [additiveSum, geom]

theorem nat_log_mono : Monotone (fun n : ℕ => log n) := by
  intro m n h
  by_cases hm : m = 0
  · by_cases hn : n = 0
    · simp [hm, hn]
    simp only [hm, Nat.cast_zero, Real.log_zero]
    exact log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
  exact log_le_log (by positivity) (by exact_mod_cast h)

theorem primitive_log (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (Y : ℕ) :
    ‖∑ n ∈ range (Y + 1), (log n : ℝ) • χ n‖ ≤ 2 * log Y * pv q := by
  have h := sum_range_by_parts (fun n : ℕ => log n) (fun n : ℕ => χ n) (Y + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  have hy : 0 ≤ log Y := by simpa using nat_log_mono (Nat.zero_le Y)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hy]
  calc
    _ ≤ log Y * pv q + ∑ i ∈ range Y, (log (↑(i + 1 : ℕ)) - log i) * pv q := by
      refine add_le_add (mul_le_mul_of_nonneg_left (primitive_interval hq hχ _) hy)
        ((norm_sum_le ..).trans (sum_le_sum fun i _ => ?_))
      have hpos : 0 ≤ log (↑(i + 1 : ℕ)) - log i :=
        sub_nonneg.mpr (nat_log_mono (Nat.le_succ i))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left (primitive_interval hq hχ _) hpos
    _ = _ := by
      rw [← sum_mul, sum_range_sub (fun n : ℕ => log n)]
      simp
      ring

theorem primitive_type_one_inner (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (m Y : ℕ) :
    ‖∑ n ∈ range (Y + 1), χ ↑(m * n)‖ ≤ pv q := by
  simp only [Nat.cast_mul, map_mul, ← mul_sum]
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
    (primitive_interval hq hχ _)

theorem primitive_type_log_inner (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (m Y : ℕ) :
    ‖∑ n ∈ range (Y + 1), (log n : ℝ) • χ ↑(m * n)‖ ≤ 2 * log Y * pv q := by
  simp only [Nat.cast_mul, map_mul, ← mul_smul_comm, ← mul_sum]
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
    (primitive_log hq hχ _)

end RoughBV

/-! Splitting the convolution at the common cutoff. -/

namespace RoughBV
open Finset Real
open ArithmeticFunction (vonMangoldt zeta)

variable {x K W : ℝ} {q y : ℕ} (p : Params x K W) (χ : DirichletCharacter ℂ q)

theorem bilinear_eq {X m : ℕ} (hm : 1 ≤ m) (hy : y ≤ X) (f g : ArithmeticFunction ℝ) :
    bilinear f g χ X y m =
      coeffOf f m * ∑ n ∈ range (y / m + 1), coeffOf g n * χ ↑(m*n) := by
  have he : (Icc 1 X).filter (fun n => m*n ≤ y) = Icc 1 (y / m) := by
    ext n
    simp only [mem_filter, mem_Icc, Nat.le_div_iff_mul_le hm, mul_comm n m]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1,(Nat.le_mul_of_pos_left n hm).trans (h.2.trans hy)⟩,h.2⟩⟩
  have hr : range (y / m + 1) = insert 0 (Icc 1 (y/m)) := by
    generalize y / m = k
    ext i; simp; omega
  rw [bilinear, ← sum_filter, he, hr, sum_insert (by simp)]
  simp [coeffOf, mul_sum, mul_assoc]

include p in
theorem split_long (hy : y ≤ ⌊x⌋₊) (f g : ArithmeticFunction ℝ)
    (hz : ∀ m ∈ Icc 1 ⌊x⌋₊, x / W < (m : ℝ) → bilinear f g χ ⌊x⌋₊ y m = 0) :
    ‖twist (fun n => χ n) y (f*g)‖ ≤
      ‖∑ m ∈ Icc 1 ⌊W⌋₊, bilinear f g χ ⌊x⌋₊ y m‖ + longMax x W f g χ := by
  have hw : 0 ≤ W := by linarith [p.hw]
  have he : (∑ m ∈ Icc 1 ⌊x⌋₊, bilinear f g χ ⌊x⌋₊ y m) =
      (∑ m ∈ Icc 1 ⌊W⌋₊, bilinear f g χ ⌊x⌋₊ y m) +
        ∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m : ℕ => W < (m : ℝ) ∧ (m : ℝ) ≤ x / W),
          bilinear f g χ ⌊x⌋₊ y m := by
    have hs : Icc 1 ⌊W⌋₊ = (Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ W) := by
      ext m
      have := Nat.floor_mono p.hwx
      simp only [mem_filter, mem_Icc, ← Nat.le_floor_iff hw]
      omega
    rw [hs, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    by_cases h : (m : ℝ) ≤ W
    · simp [h, not_lt.mpr h]
    by_cases h' : (m : ℝ) ≤ x / W
    · simp [h, h', lt_of_not_ge h]
    simp [hz m hm (lt_of_not_ge h')]
  rw [twist_product χ hy, he]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (longMax_bound p χ hy f g))

include p in
theorem tail_twist (hy : y ≤ ⌊x⌋₊) :
    ‖twist (fun n => χ n) y (typeTwo ⌊W⌋₊ * (vonMangoldt - psiPart ⌊W⌋₊))‖ ≤
      longMax x W (typeTwo ⌊W⌋₊) (vonMangoldt - psiPart ⌊W⌋₊) χ := by
  have hx0 : 0 ≤ x := by linarith [p.hx]
  have hw : 0 < W := by linarith [p.hw]
  have hz (m : ℕ) (_ : m ∈ Icc 1 ⌊x⌋₊) (hm : x / W < (m : ℝ)) :
      bilinear (typeTwo ⌊W⌋₊) (vonMangoldt - psiPart ⌊W⌋₊) χ ⌊x⌋₊ y m = 0 := by
    refine sum_eq_zero fun n _ => ?_
    split_ifs with h
    · have hmn : (m : ℝ) * n ≤ x := le_trans (by exact_mod_cast h : (m : ℝ) * n ≤ y)
        ((Nat.le_floor_iff hx0).mp hy)
      have hn : n ≤ ⌊W⌋₊ := by
        apply Nat.le_floor
        by_contra! h'
        exact ((div_lt_iff₀ hw).mp hm).not_ge
          ((mul_le_mul_of_nonneg_left h'.le (Nat.cast_nonneg m)).trans hmn)
      simp [coeffOf, tail_apply, not_lt.mpr hn]
    · rfl
  refine (split_long p χ hy _ _ hz).trans ?_
  have he : (∑ m ∈ Icc 1 ⌊W⌋₊, bilinear (typeTwo ⌊W⌋₊) (vonMangoldt - psiPart ⌊W⌋₊)
      χ ⌊x⌋₊ y m) = 0 := by
    refine sum_eq_zero fun m hm => ?_
    simp [bilinear, coeffOf, typeTwo_support (mem_Icc.mp hm).2]
  rw [he, norm_zero, zero_add]

variable [NeZero q]

include p in
theorem first_type_twist (hy : y ≤ ⌊x⌋₊) (hq : 2 ≤ q) (hc : χ.IsPrimitive) :
    ‖twist (fun n => χ n) y (typeOne ⌊W⌋₊ ⌊W⌋₊ * (zeta : ArithmeticFunction ℝ))‖ ≤
      W * (log x * pv q) + longMax x W (typeOne ⌊W⌋₊ ⌊W⌋₊) zeta χ := by
  have hx0 : 0 ≤ x := by linarith [p.hx]
  have hw : 0 < W := by linarith [p.hw]
  have hl : 0 ≤ log x := by linarith [p.hl]
  have hp : 0 ≤ pv q := by
    have := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega) : (1 : ℝ) ≤ q)
    unfold pv
    positivity
  have hz (m : ℕ) (_ : m ∈ Icc 1 ⌊x⌋₊) (hm : x / W < (m : ℝ)) :
      bilinear (typeOne ⌊W⌋₊ ⌊W⌋₊) zeta χ ⌊x⌋₊ y m = 0 := by
    have h1 : W^2 ≤ x/W := (le_div_iff₀ hw).mpr (by linarith [p.hw3])
    have h2 : (⌊W⌋₊ : ℝ) * ⌊W⌋₊ < m :=
      lt_of_le_of_lt (by rw [sq] at h1; exact (mul_self_le_mul_self
        (by positivity) (Nat.floor_le hw.le)).trans h1) hm
    have h3 : ⌊W⌋₊ * ⌊W⌋₊ < m := by exact_mod_cast h2
    simp [bilinear, coeffOf, typeOne_support h3]
  refine (split_long p χ hy _ _ hz).trans (add_le_add ?_ le_rfl)
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ Icc 1 ⌊W⌋₊, log x * pv q := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
      have hmx := ((Nat.le_floor_iff hw.le).mp hm2).trans p.hwx
      have hmo : (0 : ℝ) < m := by exact_mod_cast hm1
      rw [bilinear_eq χ hm1 hy, norm_mul]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) hl
      · rw [coeffOf, Complex.norm_real, Real.norm_eq_abs]
        exact (typeOne_abs _ _ _).trans (log_le_log hmo hmx)
      · have he (n : ℕ) : coeffOf (zeta : ArithmeticFunction ℝ) n * χ ↑(m*n) = χ ↑(m*n) := by
          by_cases hn : n = 0
          · simp [hn, χ.map_zero' (by omega)]
          · simp [coeffOf, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn]
        simp_rw [he]
        exact primitive_type_one_inner hq hc _ _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hw.le) (by positivity)

end RoughBV

/-! Short convolution sums and a uniform estimate for one primitive character. -/

namespace RoughBV
open Finset Real
open ArithmeticFunction (vonMangoldt zeta)

variable {q y : ℕ} {x K W : ℝ} (p : Params x K W) (χ : DirichletCharacter ℂ q)

include p in
theorem initial_twist (hy : y ≤ ⌊x⌋₊) :
    ‖twist (fun n => χ n) y (psiPart ⌊W⌋₊)‖ ≤ W * log x := by
  have hw : 0 ≤ W := by linarith [p.hw]
  have hl : 0 ≤ log x := by linarith [p.hl]
  have he : range (y + 1) = insert 0 (Icc 1 y) := by ext; simp; omega
  let s := (Icc 1 y).filter fun n => n ≤ ⌊W⌋₊
  have hsub : s ⊆ Icc 1 ⌊W⌋₊ := by
    intro n hn
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
  have hh : twist (fun n => χ n) y (psiPart ⌊W⌋₊) =
      ∑ n ∈ s, (vonMangoldt n : ℂ) * χ n := by
    rw [twist, he, sum_insert (by simp)]
    simp [s, psiPart, initial_apply, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [hh]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ s, log x := by
      refine sum_le_sum fun n hn => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn' := ((Nat.le_floor_iff (zero_le_one.trans p.hx)).mp
        ((mem_Icc.mp (mem_filter.mp hn).1).2.trans hy))
      exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
        (χ.norm_le_one _)).trans (mangoldt_le p.hx hn')
    _ ≤ _ := by
      have hc := card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.le_floor_iff hw).mp hc) hl

variable [NeZero q]

omit [NeZero q] in
theorem pv_nonneg (hq : 2 ≤ q) : 0 ≤ pv q := by
  have := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega) : (1 : ℝ) ≤ q)
  unfold pv
  positivity

include p in
theorem log_twist (hy : y ≤ ⌊x⌋₊) (hq : 2 ≤ q) (hc : χ.IsPrimitive) :
    ‖twist (fun n => χ n) y (muPart ⌊W⌋₊ * ArithmeticFunction.log)‖ ≤
      W * (2 * log x * pv q) := by
  have hp := pv_nonneg hq
  have hw : 0 ≤ W := by linarith [p.hw]
  have hx0 := zero_le_one.trans p.hx
  have hl : 0 ≤ log x := by linarith [p.hl]
  rw [twist_product χ hy]
  have he : (∑ m ∈ Icc 1 ⌊W⌋₊, bilinear (muPart ⌊W⌋₊) ArithmeticFunction.log χ ⌊x⌋₊ y m) =
      ∑ m ∈ Icc 1 ⌊x⌋₊, bilinear (muPart ⌊W⌋₊) ArithmeticFunction.log χ ⌊x⌋₊ y m := by
    refine sum_subset (Icc_subset_Icc_right (Nat.floor_mono p.hwx)) ?_
    intro m hm hn
    have hh : ¬m ≤ ⌊W⌋₊ := fun h => hn (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, h⟩)
    simp [bilinear, coeffOf, muPart, initial_apply, hh]
  rw [← he]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ Icc 1 ⌊W⌋₊, 2 * log x * pv q := by
      refine sum_le_sum fun m hm => ?_
      rw [bilinear_eq χ (mem_Icc.mp hm).1 hy, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
      · rw [coeffOf, Complex.norm_real, Real.norm_eq_abs]
        exact muPart_abs _ _
      · have he' := primitive_type_log_inner hq hc m (y/m)
        simp only [Complex.real_smul] at he'
        simp only [coeffOf, ArithmeticFunction.log_apply]
        refine he'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
          (by norm_num : (0 : ℝ) ≤ 2)) hp)
        by_cases h0 : y / m = 0
        · simpa [h0] using hl
        exact log_le_log (by positivity)
          ((Nat.le_floor_iff hx0).mp ((Nat.div_le_self y m).trans hy))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hw) (by positivity)

include p in
omit [NeZero q] in
theorem pv_uniform (hq : 2 ≤ q) (hk : (q : ℝ) ≤ K) : pv q ≤ √K * log x := by
  have hx0 := zero_le_one.trans p.hx
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hl := log_le_log (by linarith : (0 : ℝ) < q) (hk.trans p.hkx)
  rw [log_sqrt hx0] at hl
  exact mul_le_mul (sqrt_le_sqrt hk) (by linarith [p.hl]) (by linarith [log_nonneg hq1])
    (sqrt_nonneg _)

include p in
/-- The first term accounts for all three short sums.
The remaining two terms have separate bilinear bounds. -/
theorem peak_bound (hq : 2 ≤ q) (hk : (q : ℝ) ≤ K) (hc : χ.IsPrimitive) :
    peak x χ ≤ 4 * √K * W * log x ^ 2 +
      longMax x W (typeOne ⌊W⌋₊ ⌊W⌋₊) zeta χ +
      longMax x W (typeTwo ⌊W⌋₊) (vonMangoldt - psiPart ⌊W⌋₊) χ := by
  apply peak_le_of_bound
  intro y hy
  unfold charSum
  rw [vaughan_twist _ _ ⌊W⌋₊ ⌊W⌋₊]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (tail_twist p χ hy))
  refine (norm_sub_le _ _).trans ?_
  have h1 := (norm_add_le _ _).trans (add_le_add (initial_twist p χ hy) (log_twist p χ hy hq hc))
  refine (add_le_add h1 (first_type_twist p χ hy hq hc)).trans ?_
  have hl : 1 ≤ log x := by linarith [p.hl]
  have hw : 0 ≤ W := by linarith [p.hw]
  have hs : 1 ≤ √K := (le_sqrt (by norm_num) (by linarith [p.hk])).mpr (by linarith [p.hk])
  have hl' : 1 ≤ √K * log x := one_le_mul_of_one_le_of_one_le hs hl
  linarith [mul_le_mul_of_nonneg_left (pv_uniform p hq hk) (by positivity : 0 ≤ W * log x),
    mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ W * log x)]

end RoughBV

/-! Discrete partial summation for the four terms of Vaughan's mean value bound. -/

namespace RoughBV
open Finset Real

noncomputable def envelope (a b c d t : ℝ) := a + b * t ^ 2 + c * t * √t + d * t

noncomputable def integrated (a b c d A t : ℝ) :=
  a / A - a / t + b * t + 2 * c * √t + d * (log t - log A)

private theorem sqrt_step {t : ℝ} (ht : 0 < t) :
    √t / (t + 1) ≤ 2 * (√(t + 1) - √t) := by
  have ht' : 0 < t + 1 := by linarith
  have hs : 0 < √(t + 1) + √t := by positivity
  have hid : (√(t + 1) - √t) * (√(t + 1) + √t) = 1 := by
    nlinarith [sq_sqrt ht.le, sq_sqrt ht'.le]
  rw [div_le_iff₀ ht']
  apply le_of_mul_le_mul_right _ hs
  have hh : √t * √(t + 1) ≤ t + 1 := by
    exact (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (by linarith : t ≤ t+1))
      (sqrt_nonneg _)).trans (mul_self_sqrt ht'.le).le
  linarith [congrArg (fun u => u * (t + 1)) hid, mul_self_sqrt ht.le]

private theorem log_step {t : ℝ} (ht : 0 < t) :
    1 / (t + 1) ≤ log (t + 1) - log t := by
  have ht' : 0 < t + 1 := by linarith
  have h := log_le_sub_one_of_pos (show 0 < t / (t + 1) by positivity)
  rw [log_div ht.ne' ht'.ne'] at h
  have he : t / (t + 1) - 1 = -(1 / (t + 1)) := by field_simp; ring
  linarith

theorem integrated_step {a b c d A t : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (ht : 0 < t) :
    envelope a b c d t / (t * (t + 1)) ≤
      integrated a b c d A (t + 1) - integrated a b c d A t := by
  have he : envelope a b c d t / (t * (t + 1)) =
      a / t - a / (t + 1) + b * (t / (t + 1)) + c * (√t / (t + 1)) +
        d * (1 / (t + 1)) := by
    unfold envelope
    field_simp
    ring
  have hq : t / (t + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [he]
  unfold integrated
  linarith [mul_le_mul_of_nonneg_left hq hb, mul_le_mul_of_nonneg_left (sqrt_step ht) hc,
    mul_le_mul_of_nonneg_left (log_step ht) hd]

private theorem abel_aux {a b c d A : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hA : 0 < A) {m : ℕ} (hm : A ≤ m) (w : ℕ → ℝ) (n : ℕ) (hn : m ≤ n)
    (h : ∀ k ∈ Icc m n, (∑ j ∈ Icc m k, (j : ℝ) * w j) ≤ envelope a b c d k) :
    (∑ j ∈ Icc m n, w j) ≤ (∑ j ∈ Icc m n, (j : ℝ) * w j) / n +
      integrated a b c d A n := by
  have hm0 := hA.trans_le hm
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Icc_self, sum_singleton, sum_singleton, mul_div_cancel_left₀ _ hm0.ne']
    apply le_add_of_nonneg_right
    unfold integrated
    have h1 := sub_nonneg.mpr (div_le_div_of_nonneg_left ha hA hm)
    have h2 := sub_nonneg.mpr (log_le_log hA hm)
    positivity
  | succ n hn ih =>
    have hn0 : 0 < (n : ℝ) := hm0.trans_le (by exact_mod_cast hn)
    have he := h n (mem_Icc.mpr ⟨hn, Nat.le_succ _⟩)
    have hi := ih (fun k hk => h k (mem_Icc.mpr
      ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans (Nat.le_succ _)⟩))
    have hs := (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (n : ℝ) * (n + 1))).trans
      (integrated_step (A := A) hb hc hd hn0)
    have hid (z r : ℝ) : (z + (n + 1 : ℝ) * r) / (n + 1 : ℝ) =
        z / n + r - z / ((n : ℝ) * (n + 1)) := by field_simp; ring
    rw [sum_Icc_succ_top (hn.trans (Nat.le_succ _)), sum_Icc_succ_top (hn.trans (Nat.le_succ _)),
      Nat.cast_succ, hid]
    linarith

theorem abel_bound {a b c d A Q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hA : 0 < A) (hQ : A ≤ Q) (w : ℕ → ℝ)
    (h : ∀ k ∈ Icc (⌊A⌋₊ + 1) ⌊Q⌋₊,
      (∑ j ∈ Icc (⌊A⌋₊ + 1) k, (j : ℝ) * w j) ≤ envelope a b c d k) :
    (∑ j ∈ Icc (⌊A⌋₊ + 1) ⌊Q⌋₊, w j) ≤
      a / A + 2 * b * Q + 3 * c * √Q + d * log (exp 1 * Q / A) := by
  have hQ0 := hA.trans_le hQ
  have hr : log (exp 1 * Q / A) = 1 + log Q - log A := by
    rw [log_div (by positivity) hA.ne', log_mul (exp_pos _).ne' hQ0.ne', log_exp]
  rw [hr]
  have hm : A < (↑(⌊A⌋₊ + 1) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one A
  by_cases hle : ⌊A⌋₊ + 1 ≤ ⌊Q⌋₊
  · have hn0 : 0 < (⌊Q⌋₊ : ℝ) := (hA.trans hm).trans_le (by exact_mod_cast hle)
    have hn := Nat.floor_le hQ0.le
    refine (abel_aux ha hb hc hd hA hm.le w _ hle h).trans ?_
    refine (add_le_add_left (div_le_div_of_nonneg_right
      (h _ (mem_Icc.mpr ⟨hle, le_rfl⟩)) hn0.le) _).trans ?_
    have he : envelope a b c d ⌊Q⌋₊ / (⌊Q⌋₊ : ℝ) = a / ⌊Q⌋₊ + b * ⌊Q⌋₊ + c * √⌊Q⌋₊ + d := by
      unfold envelope
      field_simp
    rw [he]
    unfold integrated
    linarith [mul_le_mul_of_nonneg_left hn hb, mul_le_mul_of_nonneg_left (sqrt_le_sqrt hn) hc,
      mul_le_mul_of_nonneg_left (log_le_log hn0 hn) hd]
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hle), sum_empty]
    have hl : 0 ≤ 1 + log Q - log A := by linarith [log_le_log hA hQ]
    positivity

end RoughBV

/-! A sufficient primitive mean value inequality on the remaining parameter region. -/

namespace RoughBV
open Finset Real OMA.S_mo_185385
open ArithmeticFunction (vonMangoldt)
open scoped Classical

theorem primitive_reduction {x A Q : ℝ} (hx : 4 ≤ x) (hQ : 1 ≤ Q) (hQx : Q ≤ √x) :
    totalError (fun n => vonMangoldt n) x A Q ≤
      weightedMean x A Q * (e0 * (1 + log Q)) + Q * (3 * √x * log x) := by
  have hx0 : 0 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hQ0 : 0 < Q := by linarith
  have hl : 0 < log x := by linarith [log_one hx]
  have hs : 1 ≤ √x := (le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  rw [total_eq]
  refine le_trans ?_ (add_le_add (sum_by_conductor x A hQ)
    (mul_le_mul_of_nonneg_right (moduli_card (A := A) hQ0.le) (by positivity)))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hq0 : 0 < q := lt_of_lt_of_le (by decide) (moduli_two hq)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have : NeZero q := ⟨hq0.ne'⟩
  have hqx : (q : ℝ) ≤ x := ((Nat.le_floor_iff hQ0.le).mp
    (mem_Icc.mp (mem_filter.mp hq).1).2).trans (hQx.trans
      (sqrt_le_iff.mpr ⟨hx0.le, by nlinarith⟩))
  have hsum : 0 ≤ ∑ d ∈ conductors A Q with d ∣ q, mass x d :=
    sum_nonneg fun _ _ => mass_nonneg _ _
  apply discrepancy_le (by positivity)
  intro y a hy hyx ha hc
  refine (local_reduction ha hc hx2 hy hyx).trans (add_le_add
    (div_le_div_of_nonneg_right (induced_sum_le hq hyx) (by positivity)) ?_)
  linarith [log_le_log hqR hqx, mul_le_mul_of_nonneg_right hs hl.le]

theorem conductors_eq {A : ℝ} (hA : 1 ≤ A) (Q : ℝ) :
    conductors A Q = Icc (⌊A⌋₊ + 1) ⌊Q⌋₊ := by
  ext d
  simp only [conductors, mem_filter, mem_Icc, ← Nat.floor_lt (zero_le_one.trans hA)]
  omega

noncomputable def meanWeight (x : ℝ) (d : ℕ) := mass x d * (d.totient : ℝ)⁻¹

noncomputable def scale (x : ℝ) := 110 * log x ^ (7 / 2 : ℝ)

def MeanEstimate (x A Q : ℝ) : Prop :=
  ∀ k ∈ Icc (⌊A⌋₊ + 1) ⌊Q⌋₊,
    (∑ j ∈ Icc (⌊A⌋₊ + 1) k, (j : ℝ) * meanWeight x j) ≤
      scale x * (4 * x + 2 * √x * (k : ℝ) ^ 2 +
        6 * x ^ (2 / 3 : ℝ) * k * √k + 5 * x ^ (5 / 6 : ℝ) * k)

theorem from_mean {x A Q : ℝ} (hx : 4 ≤ x) (hA : 1 ≤ A) (hQ : A ≤ Q)
    (hm : MeanEstimate x A Q) :
    weightedMean x A Q ≤ scale x * mainTerms x A Q := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := by linarith [log_one hx]
  have hs : 0 < scale x := by unfold scale; positivity
  rw [weightedMean, conductors_eq hA]
  refine le_trans (abel_bound (a := scale x * (4 * x)) (b := scale x * (2 * √x))
    (c := scale x * (6 * x ^ (2 / 3 : ℝ))) (d := scale x * (5 * x ^ (5 / 6 : ℝ)))
    (by positivity) (by positivity) (by positivity) (by positivity) (by linarith : 0 < A)
    hQ (meanWeight x) ?_) ?_
  · intro k hk
    refine (hm k hk).trans ?_
    unfold envelope
    exact le_of_eq (by ring)
  · unfold mainTerms
    exact le_of_eq (by ring)

theorem from_mean_large {x A Q : ℝ} (hx : 4 ≤ x) (hA : 1 ≤ A) (hQ : A ≤ Q)
    (hQx : Q ≤ √x) (hu : 2 ^ 132 < x) (hm : MeanEstimate x A Q) :
    totalError (fun n => vonMangoldt n) x A Q < c1 * bound x A Q := by
  have hx0 : 0 < x := by linarith
  have hQ1 := hA.trans hQ
  have hQ0 : 0 < Q := by linarith
  have he : 0 < e0 := by linarith [e0_lower]
  have hl : 90 ≤ log x := by
    have h := log_lt_log (by positivity) hu
    rw [log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [log_two_gt_d9]
  have hl0 : 0 < log x := by linarith
  have hlogQ := log_le_log hQ0 hQx
  rw [log_sqrt hx0.le] at hlogQ
  have hlQ := log_nonneg hQ1
  have hbs := bound_sqrt hx hA hQ
  have hb : 0 < bound x A Q := lt_of_lt_of_le (by positivity) hbs
  have hcost : Q * (3 * √x * log x) < bound x A Q := by
    have h : 0 < √x * Q * log x := by positivity
    linarith
  have hid : scale x * mainTerms x A Q * log x = 110 * bound x A Q := by
    change 110 * log x ^ (7 / 2 : ℝ) * mainTerms x A Q * log x =
      110 * (mainTerms x A Q * log x ^ (9 / 2 : ℝ))
    rw [show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, rpow_add hl0, rpow_one]
    ring
  have hmp : 0 ≤ scale x * mainTerms x A Q :=
    nonneg_of_mul_nonneg_left (by rw [hid]; positivity) hl0
  have h1 : scale x * mainTerms x A Q * (e0 * (1 + log Q)) ≤ 5 / 4 * e0 * c0 * bound x A Q := by
    calc
      _ ≤ scale x * mainTerms x A Q * (e0 * (0.512 * log x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) he.le) hmp
      _ = 0.512 * e0 * (110 * bound x A Q) := by rw [← hid]; ring
      _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_right
          (show 0.512 * 110 ≤ 5 / 4 * c0 by linarith [c0_lower]) (mul_pos he hb).le]
  refine (primitive_reduction hx hQ1 hQx).trans_lt ?_
  rw [c1, add_mul, one_mul]
  exact add_lt_add_of_le_of_lt ((mul_le_mul_of_nonneg_right (from_mean hx hA hQ hm)
    (by positivity)).trans h1) hcost

theorem sufficient (mean : ∀ x A Q : ℝ, 2 ^ 132 < x → 1 ≤ A → A ≤ Q → Q ≤ √x →
    72 * log x ^ (5 / 2 : ℝ) < A → 72 * Q * log x ^ (5 / 2 : ℝ) < √x →
    90 * log x ^ (5 / 2 : ℝ) < x ^ (1 / 6 : ℝ) → MeanEstimate x A Q) :
    ∀ x A Q : ℝ, 4 ≤ x → 1 ≤ A → A ≤ Q → Q ≤ √x →
      totalError (fun n => vonMangoldt n) x A Q < c1 * bound x A Q ∧
      totalError (fun n => if n.Prime then 1 else 0) x A Q < c2 * bound x A Q := by
  intro x A Q hx hA hQ hQx
  rcases le_or_gt x (2 ^ 132) with hu | hu
  · exact solution_small hx hA hQ hQx hu
  suffices h : totalError (fun n => vonMangoldt n) x A Q < c1 * bound x A Q from
    ⟨h, prime_reduction hx hA hQ h⟩
  by_cases h : x ^ (1 / 6 : ℝ) ≤ 90 * log x ^ (5 / 2 : ℝ) ∨
      A ≤ 72 * log x ^ (5 / 2 : ℝ) ∨ √x ≤ 72 * Q * log x ^ (5 / 2 : ℝ)
  · exact elementary_bound hx hA hQ hQx (easy_region hx hA hQ h)
  push Not at h
  exact from_mean_large hx hA hQ hQx hu (mean x A Q hu hA hQ hQx h.2.1 h.2.2 h.1)

end RoughBV

/-!
# Explicit Bombieri–Vinogradov inequalities for rough moduli

The target is Theorem 1.3 and Corollary 1.4 of Akbary and Hambrook,
https://arxiv.org/abs/1309.2730, as stated in MathOverflow question 185385.

For $x ≤ 2^{132}$ the elementary progression estimate suffices.
For larger $x$ we prove a primitive character mean value inequality with
factor $110$. The factor is absorbed using $1 + \log Q ≤ 0.512 \log x$.

The mean value argument uses Vaughan's identity with the common cutoff
$W = \min(x^{1/3}, x^{2/3}/K)$, where $K$ is the current upper modulus.
Each long sum is split into at most $\log x$ rectangles. A finite Fourier
expansion on a logarithmic grid separates the varying cutoff in each
rectangle. The additive sieve follows from sampling the centered exponential
polynomial on disjoint intervals, giving $K^2 + \pi N$.

For the passage to general characters we sum the contributions of each
conductor. Roughness ensures that all nonprincipal conductors exceed the
lower threshold. Discrete partial summation supplies the desired four terms.
Finally, decreasing weights and the contribution of higher prime powers
give the prime-counting version.
-/

namespace RoughBV
open Finset Real DirichletCharacter
open scoped Classical
open ArithmeticFunction (vonMangoldt zeta)

/-- The number of characters of each modulus cancels the totient denominator. -/
theorem family_weight (K : ℕ) :
    (∑ z ∈ family K, weight z.1) ≤ (K : ℝ) ^ 2 := by
  rw [family, sum_sigma]
  calc
    _ ≤ ∑ _ ∈ Icc 2 K, (K : ℝ) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq,hu⟩ := mem_Icc.mp hq
      have hq0 : 0 < q := by omega
      have : NeZero q := ⟨hq0.ne'⟩
      have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
      have hc : (primitives q).card ≤ q.totient := by
        refine (card_le_card (subset_univ _)).trans ?_
        rw [card_univ, ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
      dsimp only
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hc :
        ((primitives q).card : ℝ) ≤ q.totient) (weight_nonneg q)).trans ?_
      rw [weight, mul_div_cancel₀ _ ht.ne']
      exact_mod_cast hu
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show K + 1 - 2 ≤ K by omega))
        (by positivity)

/-- Primitive mean value estimate including the maximum over cutoffs. -/
theorem primitive_bound {K : ℕ} {x W : ℝ} (p : Params x K W) :
    (∑ z ∈ family K, weight z.1 * peak x z.2) ≤
      scale x * (4 * x + 2 * √x * (K : ℝ) ^ 2 +
        6 * x ^ (2 / 3 : ℝ) * K * √K + 5 * x ^ (5 / 6 : ℝ) * K) := by
  have hw : 0 < W := by linarith [p.hw]
  have hl : 0 < log x := by linarith [p.hl]
  let B := 4 * √K * W * log x ^ 2
  have hshort : (∑ z ∈ family K, weight z.1 * B) ≤ 4 * ((K : ℝ)^2 * √K * W) * log x ^ 2 := by
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (family_weight K) (by unfold B; positivity : 0 ≤ B)).trans ?_
    unfold B
    exact le_of_eq (by ring)
  have hlong := long_total p (typeOne_weights p)
  have htail := long_total p (typeTwo_weights p)
  have h (z : Σ d, DirichletCharacter ℂ d) (hz : z ∈ family K) :
      weight z.1 * peak x z.2 ≤ weight z.1 * B +
        weight z.1 * longMax x W (typeOne ⌊W⌋₊ ⌊W⌋₊) zeta z.2 +
        weight z.1 * longMax x W (typeTwo ⌊W⌋₊) (vonMangoldt - psiPart ⌊W⌋₊) z.2 := by
    obtain ⟨hd,hχ⟩ := mem_sigma.mp hz
    obtain ⟨hd,hu⟩ := mem_Icc.mp hd
    have : NeZero z.1 := ⟨(lt_of_lt_of_le (by decide : 0 < 2) hd).ne'⟩
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (peak_bound p z.2 hd (by exact_mod_cast hu)
      (mem_filter.mp hχ).2) (weight_nonneg _)
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  refine (add_le_add (add_le_add hshort hlong) htail).trans ?_
  refine le_trans ?_ (mean_budget p)
  exact le_of_eq (by ring)

/-- Restrict the estimate to the interval of possible conductors. -/
theorem interval_mean {x A Q : ℝ} (hx : 1 ≤ x) (hl : 90 ≤ log x) (ha : 1 ≤ A)
    (hq : A ≤ Q) (hq' : Q ≤ √x) : MeanEstimate x A Q := by
  intro k hk
  obtain ⟨hk,hu⟩ := mem_Icc.mp hk
  have hA := (Nat.one_le_floor_iff A).mpr ha
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkx := ((Nat.le_floor_iff (by linarith : 0 ≤ Q)).mp hu).trans hq'
  obtain ⟨W,p⟩ := parameters hx hl hk1 hkx
  refine le_trans ?_ (primitive_bound p)
  rw [family, sum_sigma]
  have hsub : Icc (⌊A⌋₊ + 1) k ⊆ Icc 2 k := Icc_subset_Icc_left (by omega)
  refine le_trans (b := ∑ j ∈ Icc 2 k, (j : ℝ) * meanWeight x j)
    (sum_le_sum_of_subset_of_nonneg hsub ?_) ?_
  · intro j _ _
    exact mul_nonneg (by positivity) (mul_nonneg (mass_nonneg _ _) (by positivity))
  · refine sum_le_sum fun j _ => le_of_eq ?_
    dsimp only
    rw [← mul_sum, meanWeight, mass, weight, div_eq_mul_inv]
    ring

theorem large_mean {x A Q : ℝ} (hx : 2 ^ 132 < x) (ha : 1 ≤ A)
    (hq : A ≤ Q) (hq' : Q ≤ √x) : MeanEstimate x A Q := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx.le
  have hl : 90 ≤ log x := by
    have h := log_lt_log (by positivity) hx
    rw [log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [log_two_gt_d9]
  exact interval_mean hx1 hl ha hq hq'

end RoughBV

theorem OMA.solution : type_of% @OMA.S_mo_185385.main :=
  RoughBV.sufficient fun _ _ _ hx ha hq hq' _ _ _ => RoughBV.large_mean hx ha hq hq'
