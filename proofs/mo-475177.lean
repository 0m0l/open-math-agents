import OMAStatements.S_mo_475177

open OMA.S_mo_475177 PowerSeries
open scoped PowerSeries LaurentSeries

private theorem coeff_two_mul {R : Type*} [Semiring R] (f g : PowerSeries R) :
    coeff 2 (f * g) =
      constantCoeff f * coeff 2 g + coeff 1 f * coeff 1 g + coeff 2 f * constantCoeff g := by
  rw [coeff_mul]
  change (∑ x ∈ ({(0, 2), (1, 1), (2, 0)} : Finset (ℕ × ℕ)),
    coeff x.1 f * coeff x.2 g) = _
  simp [coeff_zero_eq_constantCoeff, add_assoc]

private theorem log_coefficients (g : PowerSeries ℚ_[2]) (hg : constantCoeff g = 1) :
    coeff 1 (logOf g) = coeff 1 g ∧
      coeff 2 (logOf g) = coeff 2 g - (coeff 1 g) ^ 2 / 2 := by
  let B := g - 1
  have hB : constantCoeff B = 0 := by simp [B, hg]
  have hsub : PowerSeries.HasSubst B :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hB
  have hpow (n k : ℕ) (hk : n < k) : coeff n (B ^ k) = 0 := by
    have hfac : B = X * mk (fun p ↦ coeff (p + 1) B) := by
      simpa [hB] using sub_const_eq_X_mul_shift B
    conv_lhs => rw [hfac, mul_pow]
    simp [coeff_X_pow_mul', Nat.not_le_of_gt hk]
  have hsum (n : ℕ) :
      coeff n (logOf g) =
        ∑ d ∈ Finset.range (n + 1), coeff d (log ℚ_[2]) * coeff n (B ^ d) := by
    rw [logOf_eq, coeff_subst' hsub]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
    · simp only [smul_eq_mul]
    intro d hd
    apply Finset.mem_range.mpr
    by_contra! hh
    exact hd (by simp [hpow n d (by omega)])
  constructor
  · rw [hsum 1]
    norm_num [Finset.sum_range_succ, B, coeff_log]
  · rw [hsum 2]
    norm_num [Finset.sum_range_succ, pow_two, coeff_two_mul, B, coeff_log, hg]
    ring

private theorem henniart_coefficients
    (f : PowerSeries ℚ_[2]) (hf : constantCoeff f = 1) :
    constantCoeff (henniartLog f) = 0 ∧
      coeff 1 (henniartLog f) = coeff 1 f ∧
      coeff 2 (henniartLog f) = coeff 2 f - ((coeff 1 f)^2 + coeff 1 f) / 2 := by
  let D := expand 2 (by decide) f
  let G := f ^ 2 * invOfUnit D 1
  have hD0 : constantCoeff D = 1 := by simp [D, hf]
  have hD1 : coeff 1 D = 0 := by simp [D, coeff_expand]
  have hD2 : coeff 2 D = coeff 1 f := by
    simpa [D] using coeff_expand_mul 2 (by decide) f 1
  have hG0 : constantCoeff G = 1 := by simp [G, hf]
  have hGD : G * D = f ^ 2 := by
    simp [G, mul_assoc, invOfUnit_mul D 1 (by simpa using hD0)]
  have hG1 : coeff 1 G = 2 * coeff 1 f := by
    have h := congrArg (coeff 1) hGD
    simpa [coeff_one_mul, coeff_one_pow, hD0, hD1, hG0, hf] using h
  have hG2 : coeff 2 G = 2 * coeff 2 f + (coeff 1 f)^2 - coeff 1 f := by
    have h := congrArg (coeff 2) hGD
    have hs : coeff 2 (f ^ 2) = 2 * coeff 2 f + (coeff 1 f)^2 := by
      rw [pow_two, coeff_two_mul, hf]
      ring
    rw [coeff_two_mul, hG0, hD0, hD1, hD2, hs] at h
    linear_combination h
  rcases log_coefficients G hG0 with ⟨hlog1, hlog2⟩
  change constantCoeff (C (1 / 2) * logOf G) = 0 ∧
      coeff 1 (C (1 / 2) * logOf G) = coeff 1 f ∧
      coeff 2 (C (1 / 2) * logOf G) = _
  constructor
  · simp [constantCoeff_logOf hG0]
  constructor
  · rw [coeff_C_mul, hlog1, hG1]
    ring
  · rw [coeff_C_mul, hlog2, hG1, hG2]
    ring

private theorem ordinary_residue (L : PowerSeries ℚ_[2]) (hL0 : constantCoeff L = 0) :
    residueAtOrigin L = coeff 1 L / 2 := by
  let P : PowerSeries ℚ_[2] := (1 - X) ^ 2 * (2 - X)⁻¹
  have hP : constantCoeff P = (2 : ℚ_[2])⁻¹ := by
    simp [P, PowerSeries.constantCoeff_inv, map_ofNat]
  unfold residueAtOrigin
  rw [HahnSeries.coeff_add, HahnSeries.coeff_single_mul]
  change 1 * (↑(P * L) : LaurentSeries ℚ_[2]).coeff (↑(1 : ℕ)) +
    (↑(C (1 / 2 : ℚ_[2]) * L : PowerSeries ℚ_[2]) : LaurentSeries ℚ_[2]).coeff
      (↑(0 : ℕ)) = _
  rw [LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
    coeff_one_mul, coeff_C_mul, coeff_zero_eq_constantCoeff_apply, hL0, hP]
  ring

private theorem derivative_log_mul_one_add :
    derivative ℚ_[2] (log ℚ_[2]) * (1 + X) = 1 := by
  ext n
  rw [mul_add, mul_one, mul_comm (derivative ℚ_[2] (log ℚ_[2])) X, deriv_log, map_add,
    coeff_mk, ← pow_one (X : PowerSeries ℚ_[2]), coeff_X_pow_mul', coeff_one]
  cases n with
  | zero => simp
  | succ n => simp [pow_succ]

private theorem derivative_logOf_mul (f : PowerSeries ℚ_[2]) (hf : constantCoeff f = 1) :
    derivative ℚ_[2] (logOf f) * f = derivative ℚ_[2] f := by
  have hB : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  let E : PowerSeries ℚ_[2] →ₐ[ℚ_[2]] PowerSeries ℚ_[2] := substAlgHom hB
  have heX : E X = f - 1 := substAlgHom_X hB
  have h := congrArg E derivative_log_mul_one_add
  have hone : 1 + (f - 1) = f := by abel
  rw [map_mul, map_add, map_one, heX, hone] at h
  rw [logOf_eq, derivative_subst hB, ← coe_substAlgHom (R := ℚ_[2]) hB]
  change (E (derivative ℚ_[2] (log ℚ_[2])) * derivative ℚ_[2] (f - 1)) * f = _
  rw [map_sub, derivative_one, sub_zero, mul_right_comm, h, one_mul]

private theorem logOf_mul_of_constantCoeff_one (f g : PowerSeries ℚ_[2])
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    logOf (f * g) = logOf f + logOf g := by
  have hfg : constantCoeff (f * g) = 1 := by simp [hf, hg]
  refine derivative.ext ?_ (by simp [constantCoeff_logOf, hf, hg, hfg])
  have hne : f * g ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hfg
    exact zero_ne_one hfg
  apply mul_right_cancel₀ hne
  rw [derivative_logOf_mul _ hfg, Derivation.leibniz, map_add, add_mul]
  simp only [smul_eq_mul]
  linear_combination -g * derivative_logOf_mul f hf - f * derivative_logOf_mul g hg

private theorem logarithm_forms (f : PowerSeries ℚ_[2]) (hf : constantCoeff f = 1) :
    henniartLog f = logOf f - C (1 / 2 : ℚ_[2]) * expand 2 (by decide) (logOf f) := by
  let D := expand 2 (by decide) f
  let G := f ^ 2 * invOfUnit D 1
  have hD0 : constantCoeff D = 1 := by simp [D, hf]
  have hG0 : constantCoeff G = 1 := by simp [G, hf]
  have hGD : G * D = f ^ 2 := by
    simp [G, mul_assoc, invOfUnit_mul D 1 (by simpa using hD0)]
  have hB : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  have hExp : expand 2 (by decide) (logOf f) = logOf D := by
    have he := expand_subst 2 (by decide) hB (log ℚ_[2])
    change expand 2 (by decide) ((log ℚ_[2]).subst (f - 1)) =
      (log ℚ_[2]).subst (expand 2 (by decide) (f - 1)) at he
    simpa [logOf_eq, D, map_sub] using he
  have hsum := logOf_mul_of_constantCoeff_one G D hG0 hD0
  rw [hGD, pow_two f, logOf_mul_of_constantCoeff_one f f hf hf] at hsum
  change C (1 / 2 : ℚ_[2]) * logOf G =
    logOf f - C (1 / 2 : ℚ_[2]) * expand 2 (by decide) (logOf f)
  rw [hExp]
  have hhalf : (C (1 / 2 : ℚ_[2]) : PowerSeries ℚ_[2]) + C (1 / 2 : ℚ_[2]) = 1 := by
    rw [← map_add]
    norm_num
  linear_combination -C (1 / 2 : ℚ_[2]) * hsum + logOf f * hhalf


private theorem constant_map {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (F : PowerSeries R) :
    constantCoeff (F.map φ) = φ (constantCoeff F) := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_map]

private theorem root_denominator :
    (((1 + rootLift) ^ 2 - 1) * (1 - X) ^ 2 : PowerSeries ℤ_[2]) = X * (2 - X) := by
  have h : (1 + rootLift) * (1 - X) = 1 := by
    unfold rootLift
    rw [add_mul, one_mul, mul_assoc, invOfUnit_mul _ _ (by simp), mul_one]
    ring
  rw [sub_mul, one_mul, ← mul_pow, h]
  ring

private theorem norm_two_int : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
  simpa [one_div] using (PadicInt.norm_p (p := 2))

private theorem geometric_mem :
    IsHenniartSeries (fun i ↦ (geometricInverse i : ℚ_[2])) := by
  refine ⟨⟨1, fun i ↦ PadicInt.norm_le_one (geometricInverse i)⟩, ?_⟩
  intro k
  refine ⟨k, fun j hj ↦ ?_⟩
  change ‖(-(2 : ℤ_[2]) ^ j : ℤ_[2])‖ ≤ _
  rw [norm_neg, norm_pow, norm_two_int]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj

private theorem geometric_mul (i : ℤ) :
    2 * geometricInverse i - geometricInverse (i - 1) = if i = 0 then 1 else 0 := by
  cases i with
  | ofNat n =>
    cases n with
    | zero =>
      change 2 * (0 : ℤ_[2]) - (-(2 : ℤ_[2]) ^ 0) = if (0 : ℤ) = 0 then 1 else 0
      simp
    | succ n =>
      change 2 * geometricInverse (↑(n + 1 : ℕ)) -
        geometricInverse ((↑(n + 1 : ℕ) : ℤ) - 1) = if (↑(n + 1 : ℕ) : ℤ) = 0 then 1 else 0
      rw [show (↑(n + 1 : ℕ) : ℤ) - 1 = ↑n by omega, if_neg (by omega)]
      simp [geometricInverse]
  | negSucc n =>
    rw [show Int.negSucc n - 1 = Int.negSucc (n + 1) by omega]
    simp [geometricInverse, pow_succ, mul_comm]

private theorem origin_coeff (n : ℕ) :
    originInverse n = ((2 : ℚ_[2])⁻¹) ^ (n + 1) := by
  let P : PowerSeries ℚ_[2] := C 2 - X
  have hP0 : constantCoeff P = 2 := by simp [P]
  have hP : P * P⁻¹ = 1 := PowerSeries.mul_inv_cancel P (by rw [hP0]; norm_num)
  suffices h : coeff n P⁻¹ = ((2 : ℚ_[2])⁻¹) ^ (n + 1) by
    simpa only [originInverse, if_neg (Int.not_lt.mpr (Int.natCast_nonneg n)),
      Int.toNat_natCast, P, map_ofNat] using h
  induction n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, hP0]
  | succ n ih =>
    have hPP : (C 2 - X) * P⁻¹ = 1 := hP
    have hx := coeff_X_pow_mul' P⁻¹ 1 (n + 1)
    rw [pow_one, if_pos (by omega : 1 ≤ n + 1), Nat.add_sub_cancel] at hx
    have hc := congrArg (coeff (n + 1)) hPP
    rw [sub_mul, map_sub, coeff_C_mul, hx, coeff_one, if_neg (by omega : n + 1 ≠ 0)] at hc
    rw [ih] at hc
    rw [pow_succ]
    linear_combination hc * (1 / 2 : ℚ_[2])

private theorem origin_not_mem : ¬ IsHenniartSeries originInverse := by
  rintro ⟨⟨B, hB⟩, _⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (show (1 : ℝ) < 2 by norm_num)
  have h := hB (n : ℤ)
  have htwo : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p
  rw [origin_coeff, norm_pow, norm_inv, htwo] at h
  norm_num at h
  exact (not_lt_of_ge (h.trans' (by
    rw [pow_succ]
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n
    linarith))) hn

private theorem correction_zero (c : ℕ → ℤ_[2]) : correction 1 1 c = 0 := by
  simp [correction]

private theorem norm_geometric_bound (v : ℕ → ℤ_[2]) (j : ℕ) :
    ‖(2 : ℤ_[2]) ^ j * v j‖ ≤ (1 / 2 : ℝ) ^ j := by
  rw [norm_mul, norm_pow, norm_two_int]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

private theorem real_geometric : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem residue_summable (L : PowerSeries ℤ_[2]) :
    Summable (fun j : ℕ ↦ geometricInverse (Int.negSucc j) *
      coeff (j + 2) ((1 - X) ^ 2 * L)) := by
  apply Summable.of_norm_bounded real_geometric
  intro j
  simpa [geometricInverse] using norm_geometric_bound
    (fun j ↦ coeff (j + 2) ((1 - X) ^ 2 * L)) j

private theorem residue_reduction (L : PowerSeries ℤ_[2]) (hL : constantCoeff L = 0) :
    PadicInt.toZMod (integralResidue L) = PadicInt.toZMod (coeff 2 L) := by
  let B := (1 - X) ^ 2 * L
  have hcast : (2 : ZMod 2) = 0 := by decide
  have hB : PadicInt.toZMod (coeff 2 B) = PadicInt.toZMod (coeff 2 L) := by
    have hpoly : ((1 - X) ^ 2 : PowerSeries ℤ_[2]) = 1 - C 2 * X + X ^ 2 := by
      simp only [map_ofNat]
      ring
    change PadicInt.toZMod (coeff 2 (((1 - X) ^ 2) * L)) = _
    rw [hpoly, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, coeff_C_mul,
      map_add, map_sub, map_mul, map_ofNat, hcast, zero_mul, sub_zero,
      coeff_X_pow_mul', if_pos (by decide : 2 ≤ 2)]
    simp [coeff_zero_eq_constantCoeff_apply, hL]
  have h := (residue_summable L).tsum_eq_zero_add
  change integralResidue L = _ at h
  rw [h]
  change PadicInt.toZMod (-(2 : ℤ_[2]) ^ 0 * coeff 2 B +
    ∑' j : ℕ, -(2 : ℤ_[2]) ^ (j + 1) * coeff (j + 1 + 2) B) = _
  have ht : (∑' j : ℕ, -(2 : ℤ_[2]) ^ (j + 1) * coeff (j + 1 + 2) B) =
      2 * ∑' j : ℕ, -(2 : ℤ_[2]) ^ j * coeff (j + 1 + 2) B := by
    rw [← (Summable.of_norm_bounded real_geometric (fun j ↦ by
      simpa using norm_geometric_bound (fun j ↦ coeff (j + 1 + 2) B) j)).tsum_mul_left
      (2 : ℤ_[2])]
    apply tsum_congr
    intro j
    rw [pow_succ']
    ring
  simp only [ht, map_add, map_mul, map_ofNat, hcast, zero_mul, add_zero]
  simpa [CharTwo.neg_eq] using hB

private theorem digit_step (u : ℤ_[2]) (n : ℕ) :
    u.appr (n + 1) = u.appr n + 2 ^ n * digit u n := by
  obtain ⟨q, hq⟩ := u.dvd_appr_sub_appr n (n + 1) (by omega)
  have hd : digit u n = q := by
    unfold digit
    rw [hq, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hd, ← hq]
  have hm := u.appr_mono (show n ≤ n + 1 by omega)
  omega

private theorem digit_lt (u : ℤ_[2]) (n : ℕ) : digit u n < 2 := by
  by_contra! h
  have h' := Nat.mul_le_mul_left (2 ^ n) h
  have hb := u.appr_lt (n + 1)
  rw [digit_step, pow_succ] at hb
  omega

private theorem digit_zero (u : ℤ_[2]ˣ) : digit (u : ℤ_[2]) 0 = 1 := by
  have hu : IsUnit (((u : ℤ_[2]).appr 1 : ℕ) : ZMod 2) :=
    (Units.isUnit u).map (PadicInt.toZModPow 1)
  have hn := hu.ne_zero
  have hlt := digit_lt (u : ℤ_[2]) 0
  have hs := digit_step (u : ℤ_[2]) 0
  change (u : ℤ_[2]).appr 1 = 0 + 2 ^ 0 * digit (u : ℤ_[2]) 0 at hs
  simp only [pow_zero, one_mul, zero_add] at hs
  rw [hs] at hn
  by_contra h
  have : digit (u : ℤ_[2]) 0 = 0 := by omega
  simp [this] at hn

private theorem sum_digits (u : ℤ_[2]) :
    HasSum (fun n : ℕ ↦ (digit u n : ℤ_[2]) * 2 ^ n) u := by
  have hsum (n : ℕ) :
      (∑ i ∈ Finset.range n, (digit u i : ℤ_[2]) * 2 ^ i) = (u.appr n : ℤ_[2]) := by
    induction n with
    | zero => simp [PadicInt.appr]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, digit_step, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      simp [mul_comm]
  apply (hasSum_iff_tendsto_nat_of_summable_norm
    (real_geometric.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      simpa [mul_comm] using norm_geometric_bound (fun n ↦ (digit u n : ℤ_[2])) n))).mpr
  simp_rw [hsum]
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n u)
  rw [dist_comm, dist_eq_norm, hw]
  exact norm_geometric_bound (fun _ ↦ w) n

private theorem exponent_integral (u : ℤ_[2]ˣ) :
    ∃ e : ℤ_[2],
      (e : ℚ_[2]) = (((u : ℤ_[2]) : ℚ_[2]) ^ 2 - 1) / 8 ∧
      PadicInt.toZMod e =
        (digit (u : ℤ_[2]) 1 : ZMod 2) + digit (u : ℤ_[2]) 2 := by
  let v : ℤ_[2] := u
  let a := digit v 1
  let b := digit v 2
  let r := 1 + 2 * a + 4 * b
  let w := (r ^ 2 - 1) / 8
  have ha : a < 2 := digit_lt v 1
  have hb : b < 2 := digit_lt v 2
  have hsq : r ^ 2 = 1 + 8 * w := by
    dsimp [w, r]
    interval_cases a <;> interval_cases b <;> decide
  have hw : (w : ZMod 2) = (a : ZMod 2) + b := by
    dsimp [w, r]
    interval_cases a <;> interval_cases b <;> decide
  have h1 : v.appr 1 = 1 := by
    rw [digit_step (n := 0)]
    simp [PadicInt.appr, show digit v 0 = 1 from digit_zero u]
  have hr : v.appr 3 = r := by
    rw [digit_step (n := 2), digit_step (n := 1), h1]
    rfl
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec 3 v)
  rw [hr] at ht
  have huv : v = (r : ℤ_[2]) + 8 * t := by linear_combination ht
  refine ⟨(w : ℤ_[2]) + 2 * ((r : ℤ_[2]) * t + 4 * t ^ 2), ?_, ?_⟩
  · change _ = ((v : ℚ_[2]) ^ 2 - 1) / 8
    rw [huv]
    push_cast
    have h2 : ((2 : ℤ_[2]) : ℚ_[2]) = 2 :=
      map_ofNat (PadicInt.Coe.ringHom (p := 2)) 2
    have h4 : ((4 : ℤ_[2]) : ℚ_[2]) = 4 :=
      map_ofNat (PadicInt.Coe.ringHom (p := 2)) 4
    have h8 : ((8 : ℤ_[2]) : ℚ_[2]) = 8 :=
      map_ofNat (PadicInt.Coe.ringHom (p := 2)) 8
    rw [h2, h4, h8]
    have hs : (r : ℚ_[2]) ^ 2 = 1 + 8 * (w : ℚ_[2]) := by exact_mod_cast hsq
    linear_combination -hs / 8
  · simpa [a, b, v, map_ofNat, show (2 : ZMod 2) = 0 by decide] using hw

private theorem half_scaled_log_integral :
    ∃ H : PowerSeries ℤ_[2],
      H.map PadicInt.Coe.ringHom = C (1 / 2 : ℚ_[2]) * rescale 2 (log ℚ_[2]) := by
  let A := C (1 / 2 : ℚ_[2]) * rescale 2 (log ℚ_[2])
  have hn (n : ℕ) : ‖coeff n A‖ ≤ 1 := by
    cases n with
    | zero => simp [A, coeff_C_mul, coeff_rescale]
    | succ n =>
      have hval : padicValNat 2 (n + 1) ≤ n := by
        have hd : 2 ^ padicValNat 2 (n + 1) ∣ n + 1 := pow_padicValNat_dvd
        by_contra! h
        exact (Nat.lt_two_pow_self (n := n + 1)).not_ge
          ((Nat.pow_le_pow_right (by decide) h).trans (Nat.le_of_dvd (by omega) hd))
      have hc : coeff (n + 1) A =
          (-1 : ℚ_[2]) ^ (n + 2) * ((2 : ℚ_[2]) ^ n / (↑(n + 1 : ℕ) : ℚ_[2])) := by
        simp only [A, coeff_C_mul, coeff_rescale, coeff_log, Nat.succ_ne_zero, if_false,
          map_div₀, map_pow, map_neg, map_one, map_natCast, pow_succ (2 : ℚ_[2]) n]
        ring
      rw [hc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv,
        Padic.valuation_mul (pow_ne_zero _ (by norm_num)) (inv_ne_zero (by exact_mod_cast n.succ_ne_zero)),
        Padic.valuation_pow, Padic.valuation_inv, Padic.valuation_natCast,
        show (2 : ℚ_[2]).valuation = 1 from Padic.valuation_p]
      omega
  let v (n : ℕ) : ℤ_[2] := ⟨coeff n A, hn n⟩
  refine ⟨mk v, ?_⟩
  ext n
  rw [coeff_map, coeff_mk]
  rfl

private theorem log_integral (F : PowerSeries ℤ_[2]) (hF : constantCoeff F = 1) :
    ∃ L : PowerSeries ℤ_[2], L.map PadicInt.Coe.ringHom = henniartLog (F.map PadicInt.Coe.ringHom) := by
  let D := expand 2 (by decide) F
  let G := F ^ 2 * invOfUnit D 1
  have hD0 : constantCoeff D = 1 := by simp [D, hF]
  have hG0 : constantCoeff G = 1 := by simp [G, hF]
  have hGD : G * D = F ^ 2 := by
    simp [G, mul_assoc, invOfUnit_mul D 1 (by simpa using hD0)]
  have hfrob : frobenius (ZMod 2) 2 = RingHom.id _ := by
    apply RingHom.ext
    intro x
    fin_cases x <;> decide
  have hpow : (F.map PadicInt.toZMod) ^ 2 = D.map PadicInt.toZMod := by
    rw [show D.map PadicInt.toZMod = expand 2 (by decide) (F.map PadicInt.toZMod) by
      simp [D, map_expand]]
    have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide)
      (f := F.map PadicInt.toZMod)
    rw [hfrob, MvPowerSeries.map_id] at h
    exact h.symm
  have hDnz : D.map PadicInt.toZMod ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp [constant_map, hD0] at hc
  have hGone : G.map PadicInt.toZMod = 1 := by
    have h := congrArg (PowerSeries.map PadicInt.toZMod) hGD
    rw [map_mul, map_pow, hpow] at h
    exact mul_right_cancel₀ hDnz (h.trans (one_mul _).symm)
  have hdiv (n : ℕ) : ∃ z : ℤ_[2], coeff n (G - 1) = 2 * z := by
    have hm : coeff n (G - 1) ∈ Ideal.span {(2 : ℤ_[2])} := by
      change coeff n (G - 1) ∈ Ideal.span {((2 : ℕ) : ℤ_[2])}
      rw [← PadicInt.maximalIdeal_eq_span_p (p := 2), ← PadicInt.ker_toZMod, RingHom.mem_ker,
        ← coeff_map, map_sub, map_one, hGone, sub_self]
      simp
    exact Ideal.mem_span_singleton.mp hm
  classical
  choose g hg using hdiv
  let B := mk g
  have hGB : G - 1 = C 2 * B := by
    ext n
    simpa [B, coeff_C_mul] using hg n
  have hB0 : constantCoeff B = 0 := by
    have h := congrArg constantCoeff hGB
    simp only [map_sub, map_one, hG0, sub_self, map_mul, constantCoeff_C] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
  obtain ⟨H, hH⟩ := half_scaled_log_integral
  let φ := PadicInt.Coe.ringHom (p := 2)
  let f := F.map φ
  let d := expand 2 (by decide) f
  let gq := f ^ 2 * invOfUnit d 1
  have hd : D.map φ = d := by simp [D, d, f, map_expand]
  have hd0 : constantCoeff d = 1 := by simp [d, f, constant_map, hF]
  have hgn : G.map φ = gq := by
    have h := congrArg (PowerSeries.map φ) hGD
    rw [map_mul, map_pow, hd] at h
    have hEq : gq * d = f ^ 2 := by
      simp [gq, mul_assoc, invOfUnit_mul d 1 (by simpa using hd0)]
    have hdn : d ≠ 0 := by intro hz; rw [hz, map_zero] at hd0; exact zero_ne_one hd0
    apply mul_right_cancel₀ hdn
    exact h.trans hEq.symm
  have hBg : gq - 1 = C 2 * B.map φ := by
    have h := congrArg (PowerSeries.map φ) hGB
    simpa [hgn, map_C, map_ofNat, φ] using h
  have hs : HasSubst B := HasSubst.of_constantCoeff_zero' hB0
  have hsq : HasSubst (B.map φ) := HasSubst.of_constantCoeff_zero' (by simp [constant_map, hB0])
  have hm : HasSubst (C 2 * X : PowerSeries ℚ_[2]) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  refine ⟨H.subst B, ?_⟩
  change (H.subst B).map φ = C (1 / 2 : ℚ_[2]) * logOf gq
  rw [map_subst hs, hH]
  change (C (1 / 2 : ℚ_[2]) * rescale 2 (log ℚ_[2])).subst (B.map φ) = _
  rw [subst_mul hsq, subst_C, rescale_eq_subst, smul_eq_C_mul,
    subst_comp_subst_apply hm hsq, subst_mul hsq, subst_C, subst_X hsq, logOf_eq, hBg]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_475177.main := by
  refine ⟨root_denominator, geometric_mem, geometric_mul, origin_coeff, origin_not_mem, correction_zero, ?_, ?_⟩
  · intro L hL
    refine ⟨residue_summable L, ?_, residue_reduction L hL⟩
    intro c
    simp [henniartResidue, correction_zero, hL]
  intro u
  dsimp only
  let F := binaryLift (u : ℤ_[2])
  let f := F.map PadicInt.Coe.ringHom
  let a := digit (u : ℤ_[2]) 1
  let b := digit (u : ℤ_[2]) 2
  have hF : constantCoeff F = 1 := by
    simp [F, binaryLift, ← coeff_zero_eq_constantCoeff_apply, digit_zero]
  have hf : constantCoeff f = 1 := by simp [f, constant_map, hF]
  have hfa : coeff 1 f = a := by simp [f, F, binaryLift, a]
  have hfb : coeff 2 f = b := by simp [f, F, binaryLift, b]
  obtain ⟨h0, h1, h2⟩ := henniart_coefficients f hf
  obtain ⟨L, hL⟩ := log_integral F hF
  obtain ⟨e, he, hEmod⟩ := exponent_integral u
  have hL0 : constantCoeff L = 0 := by
    apply Subtype.ext
    have h := congrArg (coeff 0) hL
    rw [coeff_map, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0] at h
    exact h
  have hL2 : coeff 2 L = (b : ℤ_[2]) - a := by
    apply Subtype.ext
    change PadicInt.Coe.ringHom (coeff 2 L) = PadicInt.Coe.ringHom ((b : ℤ_[2]) - (a : ℤ_[2]))
    rw [map_sub, map_natCast, map_natCast]
    have h := congrArg (coeff 2) hL
    rw [h2, hfa, hfb, coeff_map] at h
    have ha : a < 2 := digit_lt _ 1
    have ha' : a = 0 ∨ a = 1 := by omega
    rcases ha' with ha' | ha' <;> rw [ha'] at h ⊢ <;> norm_num at h ⊢ <;> exact h
  have hRes : PadicInt.toZMod (integralResidue L) = (a : ZMod 2) + b := by
    rw [residue_reduction L hL0, hL2, map_sub, map_natCast, map_natCast]
    rw [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  refine ⟨digit_lt _, sum_digits _, logarithm_forms f hf, ?_, L, e, hL, he,
    ?_, hRes, hRes.trans hEmod.symm, congrArg sign (hRes.trans hEmod.symm)⟩
  · rw [ordinary_residue _ h0, h1, hfa]
  · intro c
    simp [henniartResidue, correction_zero, hL0]
