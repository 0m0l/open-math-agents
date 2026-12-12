import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1_H2_R1

/-!
The half-unit bound ensures that the interval contains a multiple of every
prime in (b/12, b/3]. For each such prime p, the multiples contribute a
positive sum t with t ≤ 12/p and denominator dividing p · 12!. If p cancels,
then t ≥ 1/12!, which is impossible for large p. The other terms have
denominators coprime to p.

Chebyshev's estimates show that the product of these primes exceeds b³
for all sufficiently large b.
-/

open Finset

private lemma survives (a b : ℕ+) (p : ℕ) (hp : p.Prime)
    (hbig : 12 * Nat.factorial 12 < p) (hb : (b : ℕ) < 12 * p)
    (ha : (a : ℕ) + p ≤ b) :
    p ∣ (∑ i ∈ Icc a b, ((i : ℚ)⁻¹)).den := by
  let S := (Icc a b).filter fun i : ℕ+ => p ∣ (i : ℕ)
  let T := (Icc a b).filter fun i : ℕ+ => ¬ p ∣ (i : ℕ)
  let f := fun i : ℕ+ => (i : ℚ)⁻¹
  let t := ∑ i ∈ S, f i
  have pp := hp.pos
  have key (i : ℕ+) (hi : i ∈ S) :
      p * ((i : ℕ) / p) = i ∧ (i : ℕ) / p ∈ Icc 1 12 := by
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    have hi' := (PNat.coe_le_coe i b).mpr (mem_Icc.mp hi).2
    refine ⟨Nat.mul_div_cancel' hd, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd i.pos hd) pp, ?_⟩⟩
    exact (Nat.div_lt_iff_lt_mul pp |>.mpr (hi'.trans_lt hb)).le
  have hc : S.card ≤ 12 := by
    have h := card_le_card_of_injOn (s := S) (t := Icc 1 12)
      (fun i : ℕ+ => (i : ℕ) / p) (fun i hi => (key i hi).2) (by
        intro i hi j hj e
        apply Subtype.ext
        exact (key i hi).1.symm.trans ((congrArg (p * ·) e).trans (key j hj).1))
    simpa using h
  have ht : 0 < t := by
    apply sum_pos (fun i _ => by dsimp [f]; positivity)
    have hmod := Nat.mod_lt (b : ℕ) pp
    have he := Nat.mod_add_div (b : ℕ) p
    have ap := a.pos
    refine ⟨⟨p * ((b : ℕ) / p), by omega⟩, mem_filter.mpr ⟨mem_Icc.mpr ?_, dvd_mul_right _ _⟩⟩
    change (a : ℕ) ≤ p * ((b : ℕ) / p) ∧ p * ((b : ℕ) / p) ≤ (b : ℕ)
    omega
  have hd : t.den ∣ p * Nat.factorial 12 := by
    refine (Finset.Rat.den_sum_dvd_lcm_den S f).trans (lcm_dvd fun i hi => ?_)
    change ((↑(i : ℕ) : ℚ)⁻¹).den ∣ _
    rw [Rat.inv_natCast_den, if_neg i.pos.ne']
    obtain ⟨eq, hk⟩ := key i hi
    exact eq ▸ mul_dvd_mul_left p (Nat.dvd_factorial (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
  have pt : p ∣ t.den := by
    by_contra hn
    have d := Nat.le_of_dvd (Nat.factorial_pos 12)
      ((hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left hd)
    have bound : t * p ≤ 12 := by
      unfold t
      rw [sum_mul]
      calc
        _ ≤ ∑ _i ∈ S, (1 : ℚ) := by
          apply sum_le_sum
          intro i hi
          change (↑(i : ℕ) : ℚ)⁻¹ * p ≤ 1
          rw [inv_mul_le_iff₀ (by positivity : (0 : ℚ) < ↑(i : ℕ)), mul_one]
          exact_mod_cast Nat.le_of_dvd i.pos (mem_filter.mp hi).2
        _ ≤ 12 := by simpa using (show (S.card : ℚ) ≤ 12 by exact_mod_cast hc)
    have dn : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
    have num : (0 : ℤ) < t.num := by
      exact_mod_cast (Rat.mul_den_eq_num t ▸ mul_pos ht dn : (0 : ℚ) < t.num)
    have one : (1 : ℚ) ≤ t * t.den := by
      rw [Rat.mul_den_eq_num]
      exact_mod_cast (show (1 : ℤ) ≤ t.num by omega)
    have big : (12 : ℚ) * t.den < p := by
      exact_mod_cast (Nat.mul_le_mul_left 12 d).trans_lt hbig
    nlinarith [mul_le_mul_of_nonneg_right bound dn.le,
      mul_le_mul_of_nonneg_right one (Nat.cast_nonneg (α := ℚ) p)]
  let u := ∑ i ∈ T, f i
  have eq : t + u = ∑ i ∈ Icc a b, f i :=
    sum_filter_add_sum_filter_not _ (fun i : ℕ+ => p ∣ (i : ℕ)) f
  change p ∣ (∑ i ∈ Icc a b, f i).den
  rw [← eq]
  have h := Rat.sub_den_dvd (t + u) u
  rw [add_sub_cancel_right] at h
  refine (hp.dvd_mul.mp (pt.trans h)).resolve_right fun hu => ?_
  obtain ⟨i, hi, hd'⟩ := (hp.prime.dvd_finsetProd_iff _).mp
    (hu.trans (Finset.Rat.den_sum_dvd_prod_den T f))
  change p ∣ ((↑(i : ℕ) : ℚ)⁻¹).den at hd'
  rw [Rat.inv_natCast_den, if_neg i.pos.ne'] at hd'
  exact (mem_filter.mp hi).2 hd'

open Real Chebyshev

private lemma log_bound {x : ℝ} (hx : 0 < x) : log x ≤ x / 100 + 100 := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
  rw [log_sqrt hx.le] at h
  nlinarith [sq_nonneg (√x - 100), sq_sqrt hx.le]

private lemma growth : ∃ N : ℕ, ∀ b : ℕ, N < b →
    3 * log b < theta (b / 3 : ℝ) - theta (b / 12 : ℝ) := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  obtain ⟨N, hN⟩ := exists_nat_gt (10000 + 1000 * C ^ 2)
  refine ⟨N, fun b hb => ?_⟩
  have h : 10000 + 1000 * C ^ 2 < (b : ℝ) := hN.trans (by exact_mod_cast hb)
  have bp : 0 < (b : ℝ) := by nlinarith
  have hx : 0 ≤ (b : ℝ) / 3 := by positivity
  have hu := theta_le_log4_mul_x (show 0 ≤ (b : ℝ) / 12 by positivity)
  rw [show log 4 = 2 * log 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num] at hu
  have err : C * √((b : ℝ) / 3) ≤ b / 300 + 25 * C ^ 2 := by
    nlinarith [sq_nonneg (√((b : ℝ) / 3) - 50 * C), sq_sqrt hx]
  have hb' : 0 < (b : ℝ) - 6 := by nlinarith
  linarith [psi_ge' hx, hC (b / 3), log_bound bp,
    log_bound (show 0 < (b : ℝ) / 3 + 2 by positivity),
    mul_pos hb' (sub_pos.mpr log_two_gt_d9), sq_nonneg C]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1_H2_R1.H1 := by
  obtain ⟨N, hN⟩ := growth
  refine ⟨⟨N + 12 * (12 * Nat.factorial 12) + 1, by omega⟩, ?_⟩
  intro a b hab hb s half
  change N + 12 * (12 * Nat.factorial 12) + 1 < (b : ℕ) at hb
  simp only [s, Set.toFinset_Icc] at half ⊢
  let r := ∑ i ∈ Icc a b, (i : ℚ)⁻¹
  have hlen : 3 * (a : ℕ) ≤ 2 * (b : ℕ) + 2 := by
    have h := half.trans (sum_le_sum (g := fun _ : ℕ+ => (a : ℚ)⁻¹) (by
      intro i hi
      have hai : (a : ℚ) ≤ (i : ℚ) :=
        Nat.cast_le.mpr ((PNat.coe_le_coe a i).mpr (mem_Icc.mp hi).1)
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hai))
    rw [sum_const, nsmul_eq_mul, PNat.card_Icc, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity : (0 : ℚ) < a)] at h
    have e : (a : ℕ) ≤ 2 * ((b : ℕ) + 1 - (a : ℕ)) := by
      exact_mod_cast (show (a : ℚ) ≤ 2 * (↑((b : ℕ) + 1 - (a : ℕ)) : ℚ) by linarith)
    have := (PNat.coe_le_coe a b).mpr hab
    omega
  let P := fun x : ℝ => (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  let D := P (b / 3) \ P (b / 12)
  have sub : P (b / 12) ⊆ P (b / 3) := by
    apply filter_subset_filter
    apply Ioc_subset_Ioc le_rfl
    apply Nat.floor_mono
    linarith [show (0 : ℝ) < b by positivity]
  have data (p : ℕ) (hp : p ∈ D) :
      p.Prime ∧ 3 * p ≤ (b : ℕ) ∧ (b : ℕ) < 12 * p := by
    obtain ⟨h, hn⟩ := mem_sdiff.mp hp
    obtain ⟨hi, pr⟩ := mem_filter.mp h
    obtain ⟨pos, le⟩ := mem_Ioc.mp hi
    have lo : ¬ p ≤ ⌊(b : ℝ) / 12⌋₊ :=
      fun e => hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos, e⟩, pr⟩)
    refine ⟨pr, ?_, ?_⟩
    · have he := (Nat.le_floor_iff (by positivity)).mp le
      exact_mod_cast (show 3 * (p : ℝ) ≤ b by linarith)
    · rw [Nat.le_floor_iff (by positivity)] at lo
      exact_mod_cast (show (b : ℝ) < 12 * p by linarith)
  have hd : (∏ p ∈ D, p) ∣ r.den := by
    apply prod_primes_dvd _ (fun p hp => (data p hp).1.prime)
    intro p hp
    obtain ⟨pr, hi, lo⟩ := data p hp
    exact survives a b p pr (by omega) lo (by omega)
  apply lt_of_lt_of_le _ (Nat.le_of_dvd r.den_pos hd)
  have h := hN b (by omega)
  change 3 * log (b : ℝ) < (∑ p ∈ P (b / 3), log p) - ∑ p ∈ P (b / 12), log p at h
  rw [← sum_sdiff_eq_sub sub] at h
  by_contra! he
  have hl := log_le_log (show (0 : ℝ) < ↑(∏ p ∈ D, p) by
    exact_mod_cast prod_pos (fun p hp => (data p hp).1.pos))
    (show (↑(∏ p ∈ D, p) : ℝ) ≤ (b : ℝ) ^ 3 by exact_mod_cast he)
  rw [Nat.cast_prod, log_prod (fun p hp => by exact_mod_cast (data p hp).1.ne_zero),
    log_pow] at hl
  norm_num at hl
  exact h.not_ge hl
