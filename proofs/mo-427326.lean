import OMAStatements.S_mo_427326

open PowerSeries

namespace OMA.S_mo_427326

lemma coeff_expScaled {R : Type*} [Field R] [CharZero R] (c : R) (n : ℕ) :
    coeff n (expScaled c) = c ^ n / (n.factorial : R) := by
  simp [expScaled]

lemma coeff_twoSinh {R : Type*} [Field R] [CharZero R] (c : R) (n : ℕ) :
    coeff n (twoSinh c) = (c ^ n - (-c) ^ n) / (n.factorial : R) := by
  simp [twoSinh, coeff_expScaled, sub_div]

lemma constantCoeff_twoSinh {R : Type*} [Field R] [CharZero R] (c : R) :
    constantCoeff (twoSinh c) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_twoSinh]; simp

lemma expScaled_mul_neg {R : Type*} [Field R] [CharZero R] (c : R) :
    expScaled c * expScaled (-c) = 1 := by
  have h1 : expScaled c = rescale c (exp R) := by
    ext n; simp [coeff_expScaled, coeff_exp, div_eq_mul_inv]
  have h2 : expScaled (-c) = rescale c (rescale (-1) (exp R)) := by
    ext n
    rw [coeff_expScaled, coeff_rescale, coeff_rescale, coeff_exp, ← mul_assoc, ← mul_pow]
    simp [div_eq_mul_inv]
  rw [h1, h2, ← map_mul]
  have : exp R * rescale (-1) (exp R) = 1 := exp_mul_exp_neg_eq_one (A := R)
  rw [this, map_one]

lemma derivative_expScaled {R : Type*} [Field R] [CharZero R] (c : R) :
    d⁄dX R (expScaled c) = C c * expScaled c := by
  ext n
  rw [coeff_derivative, coeff_C_mul, coeff_expScaled, coeff_expScaled, Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma hasSubst_of_cc {R : Type*} [CommRing R] {a : PowerSeries R} (ha : constantCoeff a = 0) :
    HasSubst a := HasSubst.of_constantCoeff_zero' ha

lemma constantCoeff_subst_of_cc {R : Type*} [CommRing R] {a : PowerSeries R}
    (ha : constantCoeff a = 0) (f : PowerSeries R) :
    constantCoeff (f.subst a) = constantCoeff f := by
  have hs := hasSubst_of_cc ha
  have h1 : f = (f - C (constantCoeff f)) + C (constantCoeff f) := by ring
  conv_lhs => rw [h1]
  rw [subst_add hs, subst_C]
  have h2 : MvPowerSeries.constantCoeff ((f - C (constantCoeff f)).subst a) = 0 :=
    constantCoeff_subst_eq_zero ha _ (by simp)
  change MvPowerSeries.constantCoeff _ = _
  rw [map_add, h2]
  simp

lemma eq_X_of_derivative {R : Type*} [Field R] [CharZero R] {f : PowerSeries R}
    (hd : d⁄dX R f = 1) (hc : constantCoeff f = 0) : f = X := by
  apply derivative.ext
  · rw [hd]; simp
  · simp [hc]

lemma coeff_A_odd (k : ℕ) : coeff (2 * k + 1) twoArsinhHalf =
    ((-1 : ℚ) ^ k * ((2 * k).factorial : ℚ)) /
        ((16 : ℚ) ^ k * (k.factorial : ℚ) ^ 2 * (2 * k + 1 : ℚ)) := by
  simp only [twoArsinhHalf, coeff_mk]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [if_pos h1, h2]

lemma coeff_A_even (k : ℕ) : coeff (2 * k) twoArsinhHalf = 0 := by
  simp only [twoArsinhHalf, coeff_mk]
  have h1 : ¬ (2 * k) % 2 = 1 := by omega
  rw [if_neg h1]

lemma A_rec (m : ℕ) : 4 * ((m : ℚ) + 1) * ((m : ℚ) + 2) * coeff (m + 2) twoArsinhHalf
    + (m : ℚ) ^ 2 * coeff m twoArsinhHalf = 0 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [show 2 * k + 2 = 2 * (k + 1) by ring, coeff_A_even, coeff_A_even]; ring
  · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, coeff_A_odd, coeff_A_odd]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma A_ode : (C (4 : ℚ) + X ^ 2) * d⁄dX ℚ (d⁄dX ℚ twoArsinhHalf) +
    X * d⁄dX ℚ twoArsinhHalf = 0 := by
  ext n
  rcases n with _ | _ | n
  · have := A_rec 0
    simp at this
    simp only [map_add, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      coeff_derivative]
    simp [this]
  · have := A_rec 1
    simp [coeff_derivative, add_mul, coeff_C_mul, coeff_X_pow_mul'] at this ⊢
    norm_num at this ⊢
    linarith
  · have := A_rec (n + 2)
    simp [coeff_derivative, add_mul, coeff_C_mul, coeff_X_pow_mul'] at this ⊢
    linear_combination this

lemma subst_X_self {R : Type*} [CommRing R] (f : PowerSeries R) : f.subst (X : PowerSeries R) = f := by
  rw [← map_algebraMap_eq_subst_X]; simp

lemma cc_S : constantCoeff (twoSinh (1 / 2 : ℚ)) = 0 := constantCoeff_twoSinh _

lemma cc_A : constantCoeff twoArsinhHalf = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, show (0:ℕ) = 2 * 0 by rfl, coeff_A_even]

lemma A_subst_S : twoArsinhHalf.subst (twoSinh (1 / 2 : ℚ)) = X := by
  set S := twoSinh (1 / 2 : ℚ) with hSdef
  set G := expScaled (1 / 2 : ℚ)
  set H := expScaled (-(1 / 2) : ℚ)
  have hS : HasSubst S := hasSubst_of_cc cc_S
  have hSGH : S = G - H := rfl
  have hGH : G * H = 1 := expScaled_mul_neg _
  have hdS : d⁄dX ℚ S = C (1 / 2 : ℚ) * (G + H) := by
    rw [hSGH, map_sub, derivative_expScaled, derivative_expScaled, map_neg]; ring
  have hdGH : d⁄dX ℚ (G + H) = C (1 / 2 : ℚ) * S := by
    rw [hSGH, map_add, derivative_expScaled, derivative_expScaled, map_neg]; ring
  have hsq : (G + H) ^ 2 = 4 + S ^ 2 := by
    rw [hSGH]; linear_combination 4 * hGH
  set B := d⁄dX ℚ twoArsinhHalf with hB
  have ode : (4 + X ^ 2) * d⁄dX ℚ B + X * B = 0 := by
    have := A_ode
    rwa [show (C (4 : ℚ) : ℚ⟦X⟧) = 4 from map_ofNat C 4] at this
  have e := congrArg (substAlgHom hS) ode
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, coe_substAlgHom, subst_X hS] at e
  set Y := B.subst S with hY
  have hdY : d⁄dX ℚ Y = (d⁄dX ℚ B).subst S * d⁄dX ℚ S := derivative_subst hS
  have hdZ : d⁄dX ℚ (Y * (G + H)) = 0 := by
    rw [Derivation.leibniz, hdGH, hdY, hdS]
    simp only [smul_eq_mul]
    linear_combination (C (1 / 2 : ℚ)) * e + (C (1 / 2 : ℚ) * (d⁄dX ℚ B).subst S) * hsq
  have hccY : constantCoeff Y = 1 := by
    rw [hY, constantCoeff_subst_of_cc cc_S, hB, ← coeff_zero_eq_constantCoeff_apply,
      coeff_derivative, show (0 + 1 : ℕ) = 2 * 0 + 1 by rfl, coeff_A_odd]
    simp
  have hccG : constantCoeff G = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_expScaled]; simp
  have hccH : constantCoeff H = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_expScaled]; simp
  have hZ : Y * (G + H) = C (2 : ℚ) := by
    apply derivative.ext
    · rw [hdZ]; simp
    · rw [map_mul, map_add, hccY, hccG, hccH]; simp; norm_num
  apply eq_X_of_derivative
  · rw [derivative_subst hS, ← hB, ← hY, hdS]
    calc Y * (C (1 / 2 : ℚ) * (G + H)) = C (1 / 2 : ℚ) * (Y * (G + H)) := by ring
      _ = 1 := by rw [hZ, ← map_mul]; norm_num
  · rw [constantCoeff_subst_of_cc cc_S, cc_A]

lemma S_subst_A : (twoSinh (1 / 2 : ℚ)).subst twoArsinhHalf = X := by
  have h1 : IsUnit (coeff 1 (twoSinh (1 / 2 : ℚ))) := by
    rw [coeff_twoSinh]; norm_num
  have hS : HasSubst (twoSinh (1 / 2 : ℚ)) := hasSubst_of_cc cc_S
  set T := (twoSinh (1 / 2 : ℚ)).substInvOfIsUnit h1
  have hT : HasSubst T := HasSubst.substInvOfIsUnit _ h1
  have hST : (twoSinh (1 / 2 : ℚ)).subst T = X := subst_substInvOfIsUnit_right _ cc_S h1
  have : twoArsinhHalf = T := by
    calc twoArsinhHalf = twoArsinhHalf.subst ((twoSinh (1 / 2 : ℚ)).subst T) := by
          rw [hST, subst_X_self]
      _ = PowerSeries.subst T (PowerSeries.subst (twoSinh (1 / 2 : ℚ)) twoArsinhHalf) := by
          rw [subst_comp_subst_apply hS hT]
      _ = T := by rw [A_subst_S, subst_X hT]
  rw [this, hST]

lemma E_quad : ((expScaled (1 / 2 : ℚ)).subst twoArsinhHalf) ^ 2 -
    X * ((expScaled (1 / 2 : ℚ)).subst twoArsinhHalf) - 1 = 0 := by
  have hA : HasSubst twoArsinhHalf := hasSubst_of_cc cc_A
  have h1 := S_subst_A
  have h2 := congrArg (subst twoArsinhHalf) (expScaled_mul_neg (1 / 2 : ℚ))
  rw [twoSinh, subst_sub hA] at h1
  rw [subst_mul hA, ← coe_substAlgHom hA, map_one] at h2
  rw [← coe_substAlgHom hA] at h1 ⊢
  rw [← h1]
  linear_combination h2

lemma coeff_pow_of_lt {R : Type*} [CommRing R] {b : PowerSeries R} (hb : constantCoeff b = 0)
    {d k : ℕ} (h : d < k) : coeff d (b ^ k) = 0 := by
  obtain ⟨c, rfl⟩ := X_dvd_iff.mpr hb
  rw [mul_pow, coeff_X_pow_mul', if_neg (by omega)]

lemma coeff_subst_sum {R : Type*} [CommRing R] {b : PowerSeries R} (hb : constantCoeff b = 0)
    (f : PowerSeries R) (d : ℕ) :
    coeff d (f.subst b) = ∑ k ∈ Finset.range (d + 1), coeff k f * coeff d (b ^ k) := by
  rw [coeff_subst' (hasSubst_of_cc hb)]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (d + 1))]
  · simp [smul_eq_mul]
  · intro k hk
    simp only [Function.mem_support] at hk
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hk
    rw [coeff_pow_of_lt hb (by omega), smul_zero]

lemma aeval_ringHom {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (x : A)
    (p : Polynomial ℤ) : φ (Polynomial.aeval x p) = Polynomial.aeval (φ x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, eq_intCast,
      map_intCast]

lemma ringHom_inv {K L : Type*} [Field K] [Field L] (ψ : K⟦X⟧ →+* L⟦X⟧) (f : K⟦X⟧)
    (hf : constantCoeff f ≠ 0) (hψ : constantCoeff (ψ f) ≠ 0) : ψ f⁻¹ = (ψ f)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one hψ, ← map_mul, mul_comm, PowerSeries.mul_inv_cancel f hf, map_one]

lemma subst_inv {K : Type*} [Field K] {a : K⟦X⟧} (ha : constantCoeff a = 0) (f : K⟦X⟧) :
    (f⁻¹).subst a = (f.subst a : K⟦X⟧)⁻¹ := by
  by_cases hf : constantCoeff f = 0
  · have h1 : f⁻¹ = 0 := PowerSeries.inv_eq_zero.mpr hf
    have h2 : constantCoeff (f.subst a : K⟦X⟧) = 0 := by rw [constantCoeff_subst_of_cc ha, hf]
    rw [h1, PowerSeries.inv_eq_zero.mpr h2]
    simpa using (subst_C (a := a) (0 : K))
  · have := ringHom_inv (substAlgHom (hasSubst_of_cc ha)).toRingHom f hf
      (by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
          rw [constantCoeff_subst_of_cc ha]; exact hf)
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom] using this

lemma cc_aeval {K : Type*} [CommRing K] {s : K⟦X⟧} (hs : constantCoeff s = 0)
    (p : Polynomial ℤ) : constantCoeff (Polynomial.aeval s p) = (p.coeff 0 : K) := by
  have := aeval_ringHom (constantCoeff : K⟦X⟧ →+* K) s p
  rw [this, hs, ← Polynomial.coeff_zero_eq_aeval_zero']
  simp

lemma sum_even_aux {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), (if k % 2 = 0 then g k else 0) = ∑ m ∈ Finset.range N, g (2 * m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : (2 * N + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * N) % 2 = 0 := by omega
    rw [if_neg h1, if_pos h2, add_zero]

lemma sum_even {M : Type*} [AddCommMonoid M] (g : ℕ → M) (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), (if k % 2 = 0 then g k else 0) =
      ∑ m ∈ Finset.range (d / 2 + 1), g (2 * m) := by
  rw [← sum_even_aux]
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · rw [show 2 * (2 * k / 2 + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ _ (2 * k + 1)]
    have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [if_neg h1, add_zero]
  · rw [show 2 * ((2 * k + 1) / 2 + 1) = 2 * k + 1 + 1 by omega]

lemma cc_logInv : constantCoeff log1pDivH⁻¹ = 1 := by
  rw [constantCoeff_inv, log1pDivH, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp

lemma V0_eq (D : ℕ → ℕ → ℚ) :
    constantCoeff (reshuffledV D) = (diagSeriesH D).subst twoArsinhHalf := by
  ext d
  rw [reshuffledV, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_mk,
    coeff_subst_sum cc_A, Finset.sum_range_one]
  have e1 : ∀ k, coeff k (diagSeriesH D) * coeff d (twoArsinhHalf ^ k) =
      if k % 2 = 0 then D (k / 2) k * coeff d (twoArsinhHalf ^ k) else 0 := by
    intro k; simp only [diagSeriesH, coeff_mk]; split_ifs <;> simp
  simp_rw [e1]
  rw [sum_even (fun k => D (k / 2) k * coeff d (twoArsinhHalf ^ k)) d]
  apply Finset.sum_congr rfl
  intro m _
  have : (2 * m) / 2 = m := by omega
  have hL : ∀ j, coeff 0 (log1pDivH⁻¹ ^ j) = 1 := by
    intro j; rw [coeff_zero_eq_constantCoeff_apply, map_pow, cc_logInv, one_pow]
  rw [this, hL, zero_add, mul_one]

lemma V13 (D : ℕ → ℕ → ℚ) :
    seriesV1 D = seriesV3 D ↔ ∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0 := by
  have hc : ∀ (k : ℕ) (f : ℕ → ℚ) (j : ℕ),
      (∑ m ∈ Finset.range k, Polynomial.C (f m) * Polynomial.X ^ (2 * m)).coeff (2 * j) =
        if j < k then f j else 0 := by
    intro k f j
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    have : ∀ m, (if 2 * j = 2 * m then f m else 0) = if j = m then f m else 0 := by
      intro m; by_cases h : j = m
      · subst h; simp
      · rw [if_neg (by omega), if_neg h]
    simp_rw [this]
    rw [Finset.sum_ite_eq]
    simp
  constructor
  · intro h m n hmn hn
    have h1 := congrArg (fun F => (coeff n F).coeff (2 * m)) h
    simp only [seriesV1, seriesV3, coeff_mk, hc] at h1
    rwa [if_pos (by omega), if_neg (by omega)] at h1
  · intro h
    ext n : 1
    simp only [seriesV1, seriesV3, coeff_mk]
    symm
    apply Finset.sum_subset
    · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
    · intro m hm hm'
      simp only [Finset.mem_range] at hm hm'
      rw [h m n (by omega) (by omega)]; simp

lemma aeval_subst {K : Type*} [Field K] {a : K⟦X⟧} (ha : constantCoeff a = 0) (s : K⟦X⟧)
    (p : Polynomial ℤ) : (Polynomial.aeval s p).subst a = (Polynomial.aeval (s.subst a : K⟦X⟧) p : K⟦X⟧) := by
  have := aeval_ringHom (substAlgHom (hasSubst_of_cc ha)).toRingHom s p
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom] using this

lemma part4 (D : ℕ → ℕ → ℚ) (p : Polynomial ℤ) :
    (constantCoeff (reshuffledV D) =
          (evalPolySeries p (PowerSeries.X : PowerSeries ℚ))⁻¹ ↔
        diagSeriesH D = invConway p (1 / 2 : ℚ)) := by
  have hA : HasSubst twoArsinhHalf := hasSubst_of_cc cc_A
  have hS : HasSubst (twoSinh (1 / 2 : ℚ)) := hasSubst_of_cc cc_S
  rw [V0_eq, invConway, evalPolySeries, evalPolySeries]
  constructor
  · intro h
    have h2 := congrArg (PowerSeries.subst (twoSinh (1 / 2 : ℚ))) h
    rw [subst_comp_subst_apply hA hS, A_subst_S, subst_X_self, subst_inv cc_S,
      aeval_subst cc_S, subst_X hS] at h2
    exact h2
  · intro h
    rw [h, subst_inv cc_A, aeval_subst cc_A, S_subst_A]

lemma polyc_even (k : ℕ) (f : ℕ → ℚ) (j : ℕ) :
    (∑ m ∈ Finset.range k, Polynomial.C (f m) * Polynomial.X ^ (2 * m)).coeff (2 * j) =
      if j < k then f j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  have : ∀ m, (if 2 * j = 2 * m then f m else 0) = if j = m then f m else 0 := by
    intro m; by_cases h : j = m
    · subst h; simp
    · rw [if_neg (by omega), if_neg h]
  simp_rw [this]
  rw [Finset.sum_ite_eq]
  simp

lemma polyc_odd (k : ℕ) (f : ℕ → ℚ) (j : ℕ) :
    (∑ m ∈ Finset.range k, Polynomial.C (f m) * Polynomial.X ^ (2 * m)).coeff (2 * j + 1) = 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro m _
  rw [if_neg (by omega)]

lemma cc_h : constantCoeff expSubOne = 0 := by
  rw [expSubOne, map_sub, ← coeff_zero_eq_constantCoeff_apply, coeff_expScaled]; simp

lemma coeff_h_pow_self (n : ℕ) : coeff n (expSubOne ^ n) = 1 := by
  obtain ⟨c, hc⟩ := X_dvd_iff.mpr cc_h
  have h1 : constantCoeff c = 1 := by
    have : coeff 1 expSubOne = 1 := by
      rw [expSubOne, map_sub, coeff_expScaled]; simp
    rw [hc, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at this
    exact this
  rw [hc, mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    map_pow, h1, one_pow]

lemma coeff_seriesVhbar (D : ℕ → ℕ → ℚ) (j : ℕ) :
    coeff j (seriesVhbar D) = ∑ n ∈ Finset.range (j + 1),
      coeff n (seriesV1 D) * Polynomial.C (coeff j (expSubOne ^ n)) := by
  have hb : constantCoeff (expSubOne.map (Polynomial.C : ℚ →+* Polynomial ℚ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, cc_h,
      map_zero]
  rw [seriesVhbar, coeff_subst_sum hb]
  apply Finset.sum_congr rfl
  intro n _
  rw [← map_pow, coeff_map]

lemma aCoeff_even (D : ℕ → ℕ → ℚ) (m j : ℕ) : aCoeff D (2 * m) j =
    ∑ n ∈ Finset.range (j + 1), (if m < n + 1 then D m n else 0) * coeff j (expSubOne ^ n) := by
  rw [aCoeff, coeff_seriesVhbar, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro n _
  rw [Polynomial.coeff_mul_C, seriesV1, coeff_mk, polyc_even]

lemma aCoeff_odd (D : ℕ → ℕ → ℚ) (m j : ℕ) : aCoeff D (2 * m + 1) j = 0 := by
  rw [aCoeff, coeff_seriesVhbar, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro n _
  rw [Polynomial.coeff_mul_C, seriesV1, coeff_mk, polyc_odd, zero_mul]

lemma part5a (D : ℕ → ℕ → ℚ) :
    (∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0) ↔ (∀ i j : ℕ, j < i → aCoeff D i j = 0) := by
  constructor
  · intro h i j hij
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [aCoeff_even]
      apply Finset.sum_eq_zero
      intro n hn
      simp only [Finset.mem_range] at hn
      split_ifs with h1
      · rw [h m n (by omega) (by omega), zero_mul]
      · rw [zero_mul]
    · exact aCoeff_odd D m j
  · intro h m n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hmn hn
      have h1 := h (2 * m) n (by omega)
      rw [aCoeff_even, Finset.sum_range_succ, coeff_h_pow_self, if_pos (by omega), mul_one] at h1
      rw [Finset.sum_eq_zero, zero_add] at h1
      · exact h1
      · intro k hk
        simp only [Finset.mem_range] at hk
        split_ifs with h2
        · rw [ih k hk (by omega) (by omega), zero_mul]
        · rw [zero_mul]

lemma part5b (D : ℕ → ℕ → ℚ) (h : ∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0) :
    diagSeriesHbar D = diagSeriesH D := by
  ext i
  simp only [diagSeriesHbar, diagSeriesH, coeff_mk]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [if_pos (by omega), show 2 * m / 2 = m by omega, aCoeff_even, Finset.sum_range_succ,
      coeff_h_pow_self, if_pos (by omega), mul_one, Finset.sum_eq_zero, zero_add]
    intro k hk
    simp only [Finset.mem_range] at hk
    split_ifs with h2
    · rw [h m k (by omega) (by omega), zero_mul]
    · rw [zero_mul]
  · rw [if_neg (by omega), aCoeff_odd]

lemma coeff_aeval {K : Type*} [Field K] [Algebra ℤ K⟦X⟧] (s : K⟦X⟧) (p : Polynomial ℤ) (n : ℕ) :
    coeff n (Polynomial.aeval s p) =
      ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : K) * coeff n (s ^ i) := by
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def, eq_intCast, show ((p.coeff i : ℤ) : K⟦X⟧) = C (p.coeff i : K) by simp,
    coeff_C_mul]

lemma rescale_neg_twoSinh {R : Type*} [Field R] [CharZero R] (c : R) :
    rescale (-1) (twoSinh c) = -twoSinh c := by
  ext n
  rw [coeff_rescale, coeff_twoSinh, map_neg, coeff_twoSinh]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [neg_pow c, (even_two_mul k).neg_one_pow]; ring
  · rw [neg_pow c, (odd_two_mul_add_one k).neg_one_pow]; ring

lemma aeval_neg_even {A : Type*} [CommRing A] [Algebra ℤ A] (s : A) (p : Polynomial ℤ)
    (hp : IsConwayPoly p) : Polynomial.aeval (-s) p = Polynomial.aeval s p := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [neg_pow s, (even_two_mul k).neg_one_pow, one_mul]
  · rw [hp.2 k]; simp only [Algebra.smul_def, map_zero, zero_mul]

lemma cc_aeval_twoSinh {R : Type*} [Field R] [CharZero R] (c : R) (p : Polynomial ℤ)
    (hp : IsConwayPoly p) : constantCoeff (evalPolySeries p (twoSinh c)) = 1 := by
  rw [evalPolySeries, cc_aeval (constantCoeff_twoSinh c), hp.1]; simp

lemma rescale_neg_invConway {R : Type*} [Field R] [CharZero R] (c : R) (p : Polynomial ℤ)
    (hp : IsConwayPoly p) : rescale (-1) (invConway p c) = invConway p c := by
  rw [invConway, ringHom_inv (rescale (-1)) _ (by rw [cc_aeval_twoSinh c p hp]; exact one_ne_zero)]
  · congr 1
    rw [evalPolySeries, aeval_ringHom, rescale_neg_twoSinh, aeval_neg_even _ _ hp]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
      cc_aeval_twoSinh c p hp]; simp

lemma invConway_odd {R : Type*} [Field R] [CharZero R] (c : R) (p : Polynomial ℤ)
    (hp : IsConwayPoly p) (k : ℕ) : coeff (2 * k + 1) (invConway p c) = 0 := by
  have h := congrArg (coeff (2 * k + 1)) (rescale_neg_invConway c p hp)
  rw [coeff_rescale, (odd_two_mul_add_one k).neg_one_pow, neg_one_mul] at h
  linear_combination -h / 2

lemma twoSinh_rescale :
    twoSinh (Complex.I * (Real.pi : ℂ)) =
      rescale (2 * (Real.pi : ℂ) * Complex.I) (map (algebraMap ℚ ℂ) (twoSinh (1 / 2 : ℚ))) := by
  ext n
  rw [coeff_rescale, coeff_map, coeff_twoSinh, coeff_twoSinh]
  simp only [map_div₀, map_sub, map_pow, map_neg, map_natCast, map_one, map_ofNat]
  have key : ∀ (a b : ℂ), ((a * b) ^ n - (-(a * b)) ^ n) = a ^ n * (b ^ n - (-b) ^ n) := by
    intro a b; rw [neg_pow, neg_pow b, mul_pow]; ring
  rw [show Complex.I * (Real.pi : ℂ) = (2 * (Real.pi : ℂ) * Complex.I) * (1 / 2) by ring, key]
  ring

lemma invConway_rel (p : Polynomial ℤ) (hp : IsConwayPoly p) (n : ℕ) :
    coeff n (invConway p (Complex.I * (Real.pi : ℂ))) =
      ((coeff n (invConway p (1 / 2 : ℚ)) : ℚ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ^ n := by
  set ψ : ℚ⟦X⟧ →+* ℂ⟦X⟧ := (rescale (2 * (Real.pi : ℂ) * Complex.I)).comp (map (algebraMap ℚ ℂ))
  have hψ : invConway p (Complex.I * (Real.pi : ℂ)) = ψ (invConway p (1 / 2 : ℚ)) := by
    rw [invConway, invConway, ringHom_inv ψ _ (by rw [cc_aeval_twoSinh _ p hp]; exact one_ne_zero)]
    · congr 1
      rw [evalPolySeries, evalPolySeries, aeval_ringHom, twoSinh_rescale]
      rfl
    · rw [← coeff_zero_eq_constantCoeff_apply]
      simp only [ψ, RingHom.coe_comp, Function.comp_apply, coeff_rescale, coeff_map,
        coeff_zero_eq_constantCoeff_apply, cc_aeval_twoSinh _ p hp]
      simp
  rw [hψ]
  simp only [ψ, RingHom.coe_comp, Function.comp_apply, coeff_rescale, coeff_map]
  simp [mul_comm]

lemma coeff_S_two : coeff 2 (twoSinh (1 / 2 : ℚ)) = 0 := by
  rw [coeff_twoSinh]; norm_num

lemma coeff_S_one : coeff 1 (twoSinh (1 / 2 : ℚ)) = 1 := by
  rw [coeff_twoSinh]; norm_num

lemma coeff_two_aeval (p : Polynomial ℤ) :
    coeff 2 (evalPolySeries p (twoSinh (1 / 2 : ℚ))) = (p.coeff 2 : ℚ) := by
  have h1 := coeff_S_one
  have h2 := coeff_S_two
  have h0 : coeff 0 (twoSinh (1 / 2 : ℚ)) = 0 := by rw [coeff_zero_eq_constantCoeff_apply, cc_S]
  have hlt : ∀ i, 2 < i → coeff 2 (twoSinh (1 / 2 : ℚ) ^ i) = 0 := fun i hi => coeff_pow_of_lt cc_S hi
  set S := twoSinh (1 / 2 : ℚ)
  rw [evalPolySeries, coeff_aeval]
  rw [Finset.sum_eq_single 2]
  · rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [h0, h1, h2]
  · intro i _ hi
    rcases i with _ | _ | _ | i
    · simp
    · simp [h2]
    · exact absurd rfl hi
    · rw [hlt _ (by omega), mul_zero]
  · intro h
    simp only [Finset.mem_range, not_lt] at h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp

lemma coeff_one_aeval (p : Polynomial ℤ) (hp : IsConwayPoly p) :
    coeff 1 (evalPolySeries p (twoSinh (1 / 2 : ℚ))) = 0 := by
  have h := congrArg (coeff 1) (show rescale (-1) (evalPolySeries p (twoSinh (1 / 2 : ℚ))) =
      evalPolySeries p (twoSinh (1 / 2 : ℚ)) by
    rw [evalPolySeries, aeval_ringHom, rescale_neg_twoSinh, aeval_neg_even _ _ hp])
  rw [coeff_rescale, pow_one, neg_one_mul] at h
  linear_combination -h / 2

lemma coeff_two_inv (p : Polynomial ℤ) (hp : IsConwayPoly p) :
    coeff 2 (invConway p (1 / 2 : ℚ)) = -(p.coeff 2 : ℚ) := by
  have hf0 : constantCoeff (evalPolySeries p (twoSinh (1 / 2 : ℚ))) = 1 := cc_aeval_twoSinh _ p hp
  have hf1 := coeff_one_aeval p hp
  have hf2 := coeff_two_aeval p
  rw [invConway]
  set f := evalPolySeries p (twoSinh (1 / 2 : ℚ))
  have h := congrArg (coeff 2) (PowerSeries.mul_inv_cancel f (by rw [hf0]; exact one_ne_zero))
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hg0 : constantCoeff f⁻¹ = 1 := by rw [constantCoeff_inv, hf0, inv_one]
  have hg0' : coeff 0 f⁻¹ = 1 := by rw [coeff_zero_eq_constantCoeff_apply, hg0]
  have hf0' : coeff 0 f = 1 := by rw [coeff_zero_eq_constantCoeff_apply, hf0]
  norm_num [hf0', hg0', hf1, hf2] at h
  linear_combination h

lemma p0_coeffs :
    let p₀ : Polynomial ℤ := 1 + Polynomial.X ^ 2
    PowerSeries.coeff 0 (invConway p₀ (1 / 2 : ℚ)) = 1 ∧
    PowerSeries.coeff 2 (invConway p₀ (1 / 2 : ℚ)) = -1 ∧
    PowerSeries.coeff 4 (invConway p₀ (1 / 2 : ℚ)) = 11 / 12 ∧
    PowerSeries.coeff 6 (invConway p₀ (1 / 2 : ℚ)) = -301 / 360 := by
  intro p₀
  have hs : ∀ k, coeff k (twoSinh (1 / 2 : ℚ)) = ((1 / 2 : ℚ) ^ k - (-(1 / 2 : ℚ)) ^ k) / (k.factorial : ℚ) :=
    fun k => coeff_twoSinh _ k
  have hf : evalPolySeries p₀ (twoSinh (1 / 2 : ℚ)) = 1 + twoSinh (1 / 2 : ℚ) ^ 2 := by
    simp [p₀, evalPolySeries]
  rw [invConway, hf]
  set S := twoSinh (1 / 2 : ℚ)
  have s0 : coeff 0 S = 0 := by rw [hs]; norm_num
  have s1 : coeff 1 S = 1 := by rw [hs]; norm_num
  have s2 : coeff 2 S = 0 := by rw [hs]; norm_num
  have s3 : coeff 3 S = 1 / 24 := by rw [hs]; norm_num [Nat.factorial]
  have s4 : coeff 4 S = 0 := by rw [hs]; norm_num
  have s5 : coeff 5 S = 1 / 1920 := by rw [hs]; norm_num [Nat.factorial]
  have s6 : coeff 6 S = 0 := by rw [hs]; norm_num
  have hq : ∀ k, coeff k (1 + S ^ 2) = coeff k (1 : ℚ⟦X⟧) +
      ∑ i ∈ Finset.range (k + 1), coeff i S * coeff (k - i) S := by
    intro k
    rw [map_add, pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have q0 : coeff 0 (1 + S ^ 2) = 1 := by
    rw [hq]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [s0]
  have q1 : coeff 1 (1 + S ^ 2) = 0 := by
    rw [hq]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [s0, s1]
  have q2 : coeff 2 (1 + S ^ 2) = 1 := by
    rw [hq]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [s0, s1, s2]
  have q3 : coeff 3 (1 + S ^ 2) = 0 := by
    rw [hq]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [s0, s1, s2, s3]
  have q4 : coeff 4 (1 + S ^ 2) = 1 / 12 := by
    rw [hq]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [s0, s1, s2, s3, s4]
  have q5 : coeff 5 (1 + S ^ 2) = 0 := by
    rw [hq]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [s0, s1, s2, s3, s4, s5]
  have q6 : coeff 6 (1 + S ^ 2) = 1 / 360 := by
    rw [hq]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [s0, s1, s2, s3, s4, s5, s6]
  set f := 1 + S ^ 2
  have hf0 : constantCoeff f = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, q0]
  have hfg := PowerSeries.mul_inv_cancel f (by rw [hf0]; exact one_ne_zero)
  set g := f⁻¹
  have he : ∀ n, ∑ i ∈ Finset.range (n + 1), coeff i f * coeff (n - i) g = coeff n (1 : ℚ⟦X⟧) := by
    intro n; rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun ij => coeff ij.1 f * coeff ij.2 g),
      ← coeff_mul, hfg]
  have e0 := he 0
  have e1 := he 1
  have e2 := he 2
  have e3 := he 3
  have e4 := he 4
  have e5 := he 5
  have e6 := he 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at e0 e1 e2 e3 e4 e5 e6
  norm_num [q0, q1, q2, q3, q4, q5, q6] at e0 e1 e2 e3 e4 e5 e6
  refine ⟨by rw [coeff_zero_eq_constantCoeff_apply]; linarith, by linarith, by linarith, by linarith⟩

lemma part1_coeff (p : Polynomial ℤ) (hp : IsConwayPoly p) :
    coeff 2 (invConway p (Complex.I * (Real.pi : ℂ))) =
        ((4 * (p.coeff 2 : ℝ) * Real.pi ^ 2 : ℝ) : ℂ) := by
  rw [invConway_rel p hp 2, coeff_two_inv p hp]
  push_cast
  linear_combination (-4 * (p.coeff 2 : ℂ) * (Real.pi : ℂ) ^ 2) * Complex.I_sq

lemma Ipi_sq (q : ℚ) (hq : (q : ℝ) = Real.pi ^ 2) :
    (Complex.I * (Real.pi : ℂ)) ^ 2 = (((-q : ℚ)) : ℂ) := by
  have h : ((Real.pi : ℂ)) ^ 2 = ((q : ℝ) : ℂ) := by rw [hq]; push_cast; ring
  rw [mul_pow, Complex.I_sq, h]; push_cast; ring

lemma Ipi_int (q : ℚ) (hq : (q : ℝ) = Real.pi ^ 2) (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    ((q.den : ℝ) ^ m * ((Complex.I * (Real.pi : ℂ)) ^ k).re) =
      ((if k % 2 = 0 then (-q.num) ^ (k / 2) * (q.den : ℤ) ^ (m - k / 2) else 0 : ℤ) : ℝ) := by
  have hqd : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hj : j ≤ m := by omega
    rw [if_pos (by omega), show 2 * j / 2 = j by omega, pow_mul, Ipi_sq q hq, ← Rat.cast_pow,
      Complex.ratCast_re]
    push_cast
    rw [show m = (m - j) + j by omega, pow_add, show m - j + j - j = m - j by omega]
    rw [neg_pow, neg_pow, ← hqd]
    ring
  · rw [if_neg (by omega), pow_succ, pow_mul, Ipi_sq q hq, ← Rat.cast_pow]
    simp only [Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
    simp

theorem irrational_pi_sq : Irrational (Real.pi ^ 2) := by
  rintro ⟨q, hq⟩
  have hqpos : (0 : ℚ) < q := by
    have : (0 : ℝ) < q := by rw [hq]; positivity
    exact_mod_cast this
  have ha : q.num ≠ 0 := Rat.num_ne_zero.mpr hqpos.ne'
  have hb : 0 < q.den := q.den_pos
  have hqd : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  set f : Polynomial ℤ := Polynomial.C (q.den : ℤ) * Polynomial.X ^ 2 + Polynomial.C q.num
    with hf
  have hf0 : f.eval 0 = q.num := by simp [f]
  have hfdeg : f.natDegree ≤ 2 := by rw [hf]; compute_degree
  have hfne : f ≠ 0 := by
    intro h; rw [h] at hf0; simp at hf0; exact ha hf0.symm
  have hroot : Complex.I * (Real.pi : ℂ) ∈ f.aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨hfne, ?_⟩
    simp only [f, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Ipi_sq q hq]
    simp only [algebraMap_int_eq, eq_intCast]
    have : ((q : ℂ)) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    push_cast
    linear_combination (-1 : ℂ) * this
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f (by rw [hf0]; exact ha)
  set K : ℝ := (q.den : ℝ) * |c|
  have ht := FloorSemiring.tendsto_pow_div_factorial_atTop K
  have hε : (0 : ℝ) < 1 / (|c| + 1) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((ht.eventually (gt_mem_nhds hε)))
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (N + q.num.natAbs + q.den + 2)
  obtain ⟨n, hpn, gp, hgdeg, hbound⟩ := hc p (by rw [hf0]; omega) hp
  have hB := hbound hroot
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  rw [hexp] at hB
  set z := Polynomial.aeval (Complex.I * (Real.pi : ℂ)) gp with hz
  -- integrality of den^(p-1) * z.re
  have hdeg : gp.natDegree ≤ 2 * (p - 1) + 1 := by
    have := Nat.mul_le_mul_left p hfdeg
    have h2 := hp.two_le
    omega
  obtain ⟨M, hM⟩ : ∃ M : ℤ, (q.den : ℝ) ^ (p - 1) * z.re = M := by
    refine ⟨∑ k ∈ Finset.range (gp.natDegree + 1), gp.coeff k *
      (if k % 2 = 0 then (-q.num) ^ (k / 2) * (q.den : ℤ) ^ (p - 1 - k / 2) else 0), ?_⟩
    rw [hz, Polynomial.aeval_eq_sum_range, Complex.re_sum, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ 2 * (p - 1) + 1 := by
      have := Finset.mem_range.mp hk; omega
    rw [Int.cast_mul, ← Ipi_int q hq (p - 1) k hk', zsmul_eq_mul]
    simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
    ring
  have hre : |(((n • (-1 : ℂ)) - p • z)).re| ≤ c ^ p / (p - 1).factorial :=
    (Complex.abs_re_le_norm _).trans hB
  have hre' : (((n • (-1 : ℂ)) - p • z)).re = -(n : ℝ) - p * z.re := by
    simp [zsmul_eq_mul, nsmul_eq_mul]
  rw [hre'] at hre
  -- integer T
  have hT : (q.den : ℝ) ^ (p - 1) * (-(n : ℝ) - p * z.re) =
      ((-(n * (q.den : ℤ) ^ (p - 1)) - p * M : ℤ) : ℝ) := by
    push_cast; rw [← hM]; ring
  have hTne : (-(n * (q.den : ℤ) ^ (p - 1)) - p * M : ℤ) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ n * (q.den : ℤ) ^ (p - 1) := by
      refine ⟨-M, ?_⟩; linear_combination (-1 : ℤ) * h0
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpz.dvd_or_dvd hdvd with h1 | h1
    · exact hpn h1
    · have := hpz.dvd_of_dvd_pow h1
      have h3 : p ∣ q.den := by exact_mod_cast this
      have := Nat.le_of_dvd hb h3
      omega
  have h1 : (1 : ℝ) ≤ |((-(n * (q.den : ℤ) ^ (p - 1)) - p * M : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hTne
  rw [← hT, abs_mul, abs_of_nonneg (by positivity)] at h1
  have hpos : (0 : ℝ) < (q.den : ℝ) ^ (p - 1) := by positivity
  have h2 : (1 : ℝ) ≤ (q.den : ℝ) ^ (p - 1) * (c ^ p / (p - 1).factorial) :=
    h1.trans (mul_le_mul_of_nonneg_left hre hpos.le)
  have hNp := hN (p - 1) (by omega)
  have hcp : c ^ p ≤ |c| * |c| ^ (p - 1) := by
    rw [← pow_succ', show p - 1 + 1 = p by omega]
    exact (le_abs_self _).trans (by rw [abs_pow])
  have hfac : (0 : ℝ) < (p - 1).factorial := by positivity
  have h3 : (q.den : ℝ) ^ (p - 1) * (c ^ p / (p - 1).factorial) ≤
      |c| * (K ^ (p - 1) / (p - 1).factorial) := by
    rw [show K ^ (p - 1) = (q.den : ℝ) ^ (p - 1) * |c| ^ (p - 1) by simp [K, mul_pow]]
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hfac]
    nlinarith [hcp, hpos]
  have h4 : |c| * (K ^ (p - 1) / (p - 1).factorial) ≤ |c| * (1 / (|c| + 1)) :=
    mul_le_mul_of_nonneg_left hNp.le (abs_nonneg c)
  have h5 : |c| * (1 / (|c| + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]; linarith
  linarith

lemma part1_no (p : Polynomial ℤ) (hp : IsConwayPoly p) (h2 : p.coeff 2 ≠ 0) :
    ¬ ∃ D : ℕ → ℚ,
        PowerSeries.mk (fun n => if n % 2 = 0 then (D (n / 2) : ℂ) else 0) =
          invConway p (Complex.I * (Real.pi : ℂ)) := by
  rintro ⟨D, hD⟩
  have h := congrArg (coeff 2) hD
  rw [coeff_mk, part1_coeff p hp, if_pos (by norm_num), show (2 / 2 : ℕ) = 1 by norm_num,
    ← Complex.ofReal_ratCast] at h
  have h' := Complex.ofReal_injective h
  have hp2 : (p.coeff 2 : ℝ) ≠ 0 := by exact_mod_cast h2
  apply irrational_pi_sq.ne_rat (D 1 / (4 * p.coeff 2))
  push_cast
  field_simp
  linarith [h']

end OMA.S_mo_427326

open OMA.S_mo_427326 in
theorem OMA.solution : type_of% @OMA.S_mo_427326.main := by
  refine ⟨fun p hp h2 => ⟨part1_coeff p hp, part1_no p hp h2⟩,
    ⟨fun p hp => ⟨invConway_odd (1 / 2 : ℚ) p hp, invConway_rel p hp⟩, p0_coeffs⟩,
    ⟨V13, ⟨S_subst_A, A_subst_S, E_quad⟩, V0_eq⟩, fun D p _ => part4 D p,
    fun D => ⟨part5a D, fun h => ⟨part5b D h, fun p _ => by rw [part5b D h]⟩⟩⟩
