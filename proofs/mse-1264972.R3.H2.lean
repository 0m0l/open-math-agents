import OMAReductions.R_mse_1264972_R3

-- Credit: @vavo
-- The Niven argument below is by @eoin-or, from section 1 of R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-1264972.R2.lean
namespace BaselTail

open scoped Nat Polynomial
open Polynomial Finset Filter Topology MeasureTheory intervalIntegral

/- Section 1: Unconditional proof of `Irrational (Real.pi ^ 2)` via Niven's polynomial method. -/

lemma factorial_dvd_eval_iterate_derivative (n k : ℕ) (P q : ℤ[X]) (c : ℤ)
    (hqc : q.eval c = 0) (hdvd : q ^ n ∣ P) :
    (n ! : ℤ) ∣ (Polynomial.derivative^[k] P).eval c := by
  rcases lt_or_ge k n with hlt | hge
  · obtain ⟨R, hR⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd k hdvd
    have hpos : n - k ≠ 0 := by omega
    have hev : (Polynomial.derivative^[k] P).eval c = 0 := by
      rw [hR, eval_mul, eval_pow, hqc, zero_pow hpos, zero_mul]
    rw [hev]
    exact dvd_zero _
  · rw [iterate_derivative_eq_factorial_smul_sum P k, nsmul_eq_mul, eval_mul, eval_natCast]
    exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial hge)) _

lemma niven_endpoints_dvd (n j : ℕ) :
    let P : ℤ[X] := X ^ n * (1 - X) ^ n
    (n ! : ℤ) ∣ (Polynomial.derivative^[2 * j] P).eval 0 ∧
      (n ! : ℤ) ∣ (Polynomial.derivative^[2 * j] P).eval 1 := by
  dsimp only
  constructor
  · exact factorial_dvd_eval_iterate_derivative n (2 * j) _ X 0 eval_X
      (dvd_mul_right (X ^ n) ((1 - X) ^ n))
  · exact factorial_dvd_eval_iterate_derivative n (2 * j) _ (1 - X) 1 (by simp)
      (dvd_mul_left ((1 - X) ^ n) (X ^ n))

theorem irrational_pi_sq : Irrational (Real.pi ^ 2) := by
  rw [Irrational]
  rintro ⟨r, hr⟩
  have hpos_r : (0 : ℝ) < (r : ℝ) := by
    rw [hr]
    positivity
  have hpos_q : (0 : ℚ) < r := by exact_mod_cast hpos_r
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hpos_q
  let p : ℕ := r.num.natAbs
  let q : ℕ := r.den
  have hq_pos : 0 < q := r.pos
  have hp_int : (p : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
  have hp_pos : 0 < p := by omega
  have hpq : (q : ℝ) * Real.pi ^ 2 = (p : ℝ) := by
    have h1 : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
    have h2 : (r.num : ℝ) = (p : ℝ) := by exact_mod_cast hp_int.symm
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    dsimp [q] at hq_ne ⊢
    rw [← hr, h1, h2]
    field_simp [hq_ne]
  have htend : Tendsto (fun n : ℕ => Real.pi * ((p : ℝ) ^ n / (n ! : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop (p : ℝ)).const_mul Real.pi
  obtain ⟨n, hn_lt⟩ := (htend.eventually_lt_const one_pos).exists
  let PZ : ℤ[X] := X ^ n * (1 - X) ^ n
  let FZ : ℤ[X] := ∑ j ∈ range (n + 1),
    C ((-1 : ℤ) ^ j * (p : ℤ) ^ (n - j) * (q : ℤ) ^ j) * (Polynomial.derivative^[2 * j] PZ)
  let FR : ℝ[X] := FZ.map (Int.castRingHom ℝ)
  have hdvd_sum : (n ! : ℤ) ∣ FZ.eval 0 + FZ.eval 1 := by
    dsimp [FZ]
    simp only [eval_finsetSum, eval_mul, eval_C, ← sum_add_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    rw [← mul_add]
    obtain ⟨h0, h1⟩ := niven_endpoints_dvd n j
    exact dvd_mul_of_dvd_right (dvd_add h0 h1) _
  obtain ⟨z, hz⟩ := hdvd_sum
  have hdeg : PZ.natDegree ≤ 2 * n := by
    calc PZ.natDegree ≤ (X ^ n : ℤ[X]).natDegree + ((1 - X) ^ n : ℤ[X]).natDegree := natDegree_mul_le
      _ ≤ n + n * (1 - X : ℤ[X]).natDegree := by
          gcongr
          · exact natDegree_X_pow_le n
          · exact natDegree_pow_le
      _ ≤ n + n * 1 := by
          gcongr
          exact (natDegree_sub_le 1 X).trans (by simp)
      _ = 2 * n := by omega
  have hvanish : Polynomial.derivative^[2 * n + 2] PZ = 0 :=
    iterate_derivative_eq_zero (by omega)
  have htele_Z : C (q : ℤ) * Polynomial.derivative (Polynomial.derivative FZ) + C (p : ℤ) * FZ =
      C ((p : ℤ) ^ (n + 1)) * PZ := by
    dsimp [FZ]
    rw [derivative_sum, derivative_sum, mul_sum, mul_sum]
    have hterm1 : ∀ j ∈ range (n + 1),
        C (q : ℤ) * Polynomial.derivative (Polynomial.derivative
          (C ((-1 : ℤ) ^ j * (p : ℤ) ^ (n - j) * (q : ℤ) ^ j) *
            (Polynomial.derivative^[2 * j] PZ))) =
        -(C ((-1 : ℤ) ^ (j + 1) * (p : ℤ) ^ (n - j) * (q : ℤ) ^ (j + 1)) *
          (Polynomial.derivative^[2 * (j + 1)] PZ)) := by
      intro j _
      rw [derivative_C_mul, derivative_C_mul, ← mul_assoc, ← C_mul]
      have hiter : Polynomial.derivative (Polynomial.derivative (Polynomial.derivative^[2 * j] PZ)) =
          Polynomial.derivative^[2 * (j + 1)] PZ := by
        rw [show 2 * (j + 1) = (2 * j).succ.succ by omega,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [hiter, ← neg_mul, ← C_neg]
      congr 1
      rw [pow_succ (-1 : ℤ) j, pow_succ (q : ℤ) j]
      ring
    rw [Finset.sum_congr rfl hterm1, sum_neg_distrib, sum_range_succ _ n]
    have htop : C ((-1 : ℤ) ^ (n + 1) * (p : ℤ) ^ (n - n) * (q : ℤ) ^ (n + 1)) *
        (Polynomial.derivative^[2 * (n + 1)] PZ) = 0 := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, hvanish, mul_zero]
    rw [htop, add_zero]
    conv_lhs => rhs; rw [sum_range_succ' _ n]
    simp only [pow_zero, one_mul, mul_one, mul_zero, Nat.sub_zero, Function.iterate_zero_apply,
      ← mul_assoc, ← C_mul]
    have hmatch : ∑ k ∈ range n,
        C ((p : ℤ) * (-1 : ℤ) ^ (k + 1) * (p : ℤ) ^ (n - (k + 1)) * (q : ℤ) ^ (k + 1)) *
          (Polynomial.derivative^[2 * (k + 1)] PZ) =
      ∑ j ∈ range n,
        C ((-1 : ℤ) ^ (j + 1) * (p : ℤ) ^ (n - j) * (q : ℤ) ^ (j + 1)) *
          (Polynomial.derivative^[2 * (j + 1)] PZ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := mem_range.mp hk
      have hp_pow : (p : ℤ) * (p : ℤ) ^ (n - (k + 1)) = (p : ℤ) ^ (n - k) := by
        rw [← pow_succ', show n - (k + 1) + 1 = n - k by omega]
      congr 2
      linear_combination ((-1 : ℤ) ^ (k + 1) * (q : ℤ) ^ (k + 1)) * hp_pow
    rw [hmatch, show (p : ℤ) * (p : ℤ) ^ n = (p : ℤ) ^ (n + 1) from (pow_succ' _ _).symm]
    abel
  have htele_R (x : ℝ) :
      FR.derivative.derivative.eval x + Real.pi ^ 2 * FR.eval x =
        Real.pi ^ 2 * (p : ℝ) ^ n * (x ^ n * (1 - x) ^ n) := by
    have hm := congrArg (fun Q : ℤ[X] => (Q.map (Int.castRingHom ℝ)).eval x) htele_Z
    dsimp [PZ] at hm
    simp only [Polynomial.map_add, Polynomial.map_mul, eq_intCast,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
      Polynomial.map_intCast, ← derivative_map, eval_add, eval_mul, eval_pow,
      eval_sub, eval_one, eval_X, eval_intCast] at hm
    push_cast at hm
    change (q : ℝ) * FR.derivative.derivative.eval x + (p : ℝ) * FR.eval x =
      (p : ℝ) ^ (n + 1) * (x ^ n * (1 - x) ^ n) at hm
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hq_ne
    calc (q : ℝ) * (FR.derivative.derivative.eval x + Real.pi ^ 2 * FR.eval x)
        = (q : ℝ) * FR.derivative.derivative.eval x + ((q : ℝ) * Real.pi ^ 2) * FR.eval x := by ring
      _ = (q : ℝ) * FR.derivative.derivative.eval x + (p : ℝ) * FR.eval x := by rw [hpq]
      _ = (p : ℝ) ^ (n + 1) * (x ^ n * (1 - x) ^ n) := hm
      _ = ((q : ℝ) * Real.pi ^ 2) * (p : ℝ) ^ n * (x ^ n * (1 - x) ^ n) := by rw [hpq]; ring
      _ = (q : ℝ) * (Real.pi ^ 2 * (p : ℝ) ^ n * (x ^ n * (1 - x) ^ n)) := by ring
  let G : ℝ → ℝ := fun x =>
    FR.derivative.eval x * Real.sin (Real.pi * x) - Real.pi * FR.eval x * Real.cos (Real.pi * x)
  let g : ℝ → ℝ := fun x =>
    Real.pi ^ 2 * (p : ℝ) ^ n * (x ^ n * (1 - x) ^ n * Real.sin (Real.pi * x))
  have hderivG : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (g x) x := by
    intro x _
    have h1 := FR.derivative.hasDerivAt x
    have h2 := FR.hasDerivAt x
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t))
        (Real.cos (Real.pi * x) * Real.pi) x := hlin.sin
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
        (-Real.sin (Real.pi * x) * Real.pi) x := hlin.cos
    have hd := (h1.mul hsin).sub ((h2.const_mul Real.pi).mul hcos)
    refine hd.congr_deriv ?_
    dsimp [g]
    linear_combination Real.sin (Real.pi * x) * htele_R x
  have hint_g : IntervalIntegrable g volume 0 1 :=
    (by fun_prop : Continuous g).intervalIntegrable 0 1
  have hftc : ∫ x in (0 : ℝ)..1, g x = G 1 - G 0 :=
    integral_eq_sub_of_hasDerivAt hderivG hint_g
  have hev0 : FR.eval 0 = ((FZ.eval 0 : ℤ) : ℝ) := by
    dsimp [FR]
    have h := FZ.eval₂_hom (Int.castRingHom ℝ) (0 : ℤ)
    simpa only [eval_map, eq_intCast, Int.cast_zero] using h
  have hev1 : FR.eval 1 = ((FZ.eval 1 : ℤ) : ℝ) := by
    dsimp [FR]
    have h := FZ.eval₂_hom (Int.castRingHom ℝ) (1 : ℤ)
    simpa only [eval_map, eq_intCast, Int.cast_one] using h
  have hG_diff : G 1 - G 0 = Real.pi * ((FZ.eval 0 + FZ.eval 1 : ℤ) : ℝ) := by
    dsimp [G]
    rw [mul_one, mul_zero, Real.sin_pi, Real.sin_zero, Real.cos_pi, Real.cos_zero, hev0, hev1]
    push_cast
    ring
  let I : ℝ := ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * Real.sin (Real.pi * x)
  have hg_eq : ∫ x in (0 : ℝ)..1, g x = Real.pi ^ 2 * (p : ℝ) ^ n * I := by
    dsimp [g, I]
    exact intervalIntegral.integral_const_mul _ _
  have hz_eq : Real.pi * ((p : ℝ) ^ n / (n ! : ℝ)) * I = (z : ℝ) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hfac_ne : (n ! : ℝ) ≠ 0 := by positivity
    have hcomb : Real.pi * (p : ℝ) ^ n * I = (n ! : ℝ) * (z : ℝ) := by
      apply mul_left_cancel₀ hpi_ne
      calc Real.pi * (Real.pi * (p : ℝ) ^ n * I)
          = Real.pi ^ 2 * (p : ℝ) ^ n * I := by ring
        _ = Real.pi * ((n ! : ℝ) * (z : ℝ)) := by
            rw [← hg_eq, hftc, hG_diff, hz]
            push_cast
            ring
    field_simp [hfac_ne]
    linear_combination hcomb
  have hI_pos : 0 < I := by
    dsimp [I]
    refine integral_pos zero_lt_one (by fun_prop) ?_ ⟨1 / 2, by norm_num, ?_⟩
    · intro x hx
      have hx0 : 0 ≤ x := hx.1.le
      have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      have hsin0 : 0 ≤ Real.sin (Real.pi * x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx0)
          (mul_le_of_le_one_right Real.pi_pos.le hx.2)
      positivity
    · have hsin_half : Real.sin (Real.pi * (1 / 2)) = 1 := by
        rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      rw [hsin_half]
      norm_num
  have hI_le_one : I ≤ 1 := by
    dsimp [I]
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ n * (1 - x) ^ n * Real.sin (Real.pi * x) ≤ 1 := by
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x ≤ 1 := hx.2
      have h1x0 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have h1x1 : 1 - x ≤ 1 := by linarith
      have hsin0 : 0 ≤ Real.sin (Real.pi * x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx0)
          (mul_le_of_le_one_right Real.pi_pos.le hx1)
      have hsin1 : Real.sin (Real.pi * x) ≤ 1 := Real.sin_le_one _
      calc x ^ n * (1 - x) ^ n * Real.sin (Real.pi * x)
          ≤ 1 * 1 * 1 := by
            gcongr
            · exact pow_le_one₀ hx0 hx1
            · exact pow_le_one₀ h1x0 h1x1
        _ = 1 := by norm_num
    calc ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * Real.sin (Real.pi * x)
        ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
          integral_mono_on zero_le_one ((by fun_prop : Continuous _).intervalIntegrable 0 1)
            intervalIntegrable_const hle
      _ = 1 := by simp
  have hz_pos : (0 : ℝ) < (z : ℝ) := by
    rw [← hz_eq]
    positivity
  have hz_lt_one : (z : ℝ) < 1 := by
    rw [← hz_eq]
    calc Real.pi * ((p : ℝ) ^ n / (n ! : ℝ)) * I
        ≤ Real.pi * ((p : ℝ) ^ n / (n ! : ℝ)) * 1 := by gcongr
      _ = Real.pi * ((p : ℝ) ^ n / (n ! : ℝ)) := mul_one _
      _ < 1 := hn_lt
  have hz0 : 0 < z := by exact_mod_cast hz_pos
  have hz1 : z < 1 := by exact_mod_cast hz_lt_one
  omega

end BaselTail

theorem OMA.solution : OMA.R_mse_1264972_R3.H2 := by
  intro a _
  have split := hasSum_zeta_two.summable.sum_add_tsum_nat_add a
  rw [hasSum_zeta_two.tsum_eq] at split
  simp only [Nat.cast_add] at split
  rintro ⟨q, hq⟩
  apply BaselTail.irrational_pi_sq
  refine ⟨6 * ((∑ i ∈ Finset.range a, (1 : ℚ) / (i : ℚ)^2) + q), ?_⟩
  push_cast
  rw [hq]
  linarith
