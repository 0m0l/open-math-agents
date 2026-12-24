import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R1_H1_R1

-- Step EllipticCurveRank.RatEllipticCurve._02062_le_density_rank_zero.R1.H1.R1.H4: hypothesis H4 of reduction EllipticCurveRank.RatEllipticCurve._02062_le_density_rank_zero.R1.H1.R1
-- Credit: @wholien

/-
Proof that for sufficiently large H, at most 10^(-6) of rational elliptic curves in
heightLE H have a nontrivial rational 5-torsion point.

Outline:
1. Any nontrivial rational 5-torsion point P = (x, y) on y^2 = x^3 + A*x + B (A, B in Z)
   is p-integral for every prime p >= 7: applying the doubling formula x(2Q) twice to
   4P = -P yields leading residue u / 16 = u (mod p), contradicting p >= 7.
2. For any prime p >= 7 not dividing 4*A^3 + 27*B^2, reducing P and 2P mod p produces a
   nontrivial 5-torsion point in E(ZMod p), so 5 divides #E(ZMod p).
3. Using the scaling bijection (a, b) = (w^2*t, w^3*t) and quadratic twists, bound the
   bad residue count in (ZMod p)^2 for the 14 primes p in {7, ..., 59}, whose density
   product satisfies 4 * 10^6 * prod(ub_p) <= prod(p^2).
4. Combine CRT over M = prod p with an elementary telescoping lower bound on |heightLE H|
   using the right half-plane A >= 1, B != 0.
-/

namespace OMA.EllipticCurveRankH4

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve Finset Filter

section EllipticDoubling

private def shortCurve {F : Type*} [CommRing F] (a b : F) : Affine F :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

private lemma shortCurve_equation_iff {F : Type*} [CommRing F] (a b x y : F) :
    (shortCurve a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [Affine.equation_iff]
  simp only [shortCurve, zero_mul, add_zero, zero_add]

private lemma shortCurve_negY {F : Type*} [CommRing F] (a b x y : F) :
    (shortCurve a b).negY x y = -y := by
  simp [Affine.negY, shortCurve]

private lemma shortCurve_double {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (a b x y : F) (h : (shortCurve a b).Nonsingular x y) (hy : y ≠ 0) :
    ∃ (x₂ y₂ : F) (h₂ : (shortCurve a b).Nonsingular x₂ y₂),
      2 • (Affine.Point.some x y h) = Affine.Point.some x₂ y₂ h₂ ∧
      let ℓ := (3 * x ^ 2 + a) / (2 * y)
      x₂ = ℓ ^ 2 - 2 * x ∧
      y₂ = -(ℓ * (x₂ - x) + y) ∧
      x₂ = (x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2) / (4 * (x ^ 3 + a * x + b)) := by
  have hy_ne : y ≠ (shortCurve a b).negY x y := by
    rw [shortCurve_negY]
    intro heq
    have : 2 * y = 0 := by linear_combination heq
    exact hy ((mul_eq_zero.mp this).resolve_left h2)
  have hadd := Affine.Point.add_self_of_Y_ne (W := shortCurve a b) (h₁ := h) hy_ne
  rw [← two_nsmul] at hadd
  have hslope : (shortCurve a b).slope x x y y = (3 * x ^ 2 + a) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hy_ne, shortCurve_negY]
    simp only [shortCurve, zero_mul, sub_zero, sub_neg_eq_add]
    congr 1 <;> ring
  have haddX : (shortCurve a b).addX x x ((shortCurve a b).slope x x y y) =
      ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x := by
    rw [hslope]
    simp only [Affine.addX, shortCurve, zero_mul, add_zero, sub_zero]
    ring
  have haddY : (shortCurve a b).addY x x y ((shortCurve a b).slope x x y y) =
      -(((3 * x ^ 2 + a) / (2 * y)) *
        ((((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x) - x) + y) := by
    rw [Affine.addY, shortCurve_negY, Affine.negAddY, haddX, hslope]
  have heq : y ^ 2 = x ^ 3 + a * x + b := (shortCurve_equation_iff a b x y).mp h.1
  have hy2_ne : x ^ 3 + a * x + b ≠ 0 := by
    rw [← heq]
    exact pow_ne_zero 2 hy
  have h4_ne : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have hx₂_rat : ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x =
      (x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2) / (4 * (x ^ 3 + a * x + b)) := by
    have h4f : 4 * (x ^ 3 + a * x + b) ≠ 0 := mul_ne_zero h4_ne hy2_ne
    rw [div_pow, show (2 * y) ^ 2 = 4 * y ^ 2 by ring, heq]
    apply mul_right_cancel₀ h4f
    rw [sub_mul, div_mul_cancel₀ _ h4f, div_mul_cancel₀ _ h4f]
    ring
  refine ⟨_, _, _, hadd, ?_, ?_, ?_⟩
  · exact haddX
  · rw [haddY, haddX]
  · rw [haddX, hx₂_rat]

private lemma doubling_step_p_nonintegral {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (A B : ℤ) {x x₂ : ℚ}
    (hx_eq : x₂ = (x ^ 4 - 2 * (A : ℚ) * x ^ 2 - 8 * (B : ℚ) * x + (A : ℚ) ^ 2) /
      (4 * (x ^ 3 + (A : ℚ) * x + (B : ℚ))))
    (hden : p ∣ x.den) :
    x₂.den.factorization p = x.den.factorization p ∧
    let e := x.den.factorization p
    ((4 : ZMod p) * (x₂.num : ZMod p) * ((x.den / p ^ e : ℕ) : ZMod p) =
      (x.num : ZMod p) * ((x₂.den / p ^ e : ℕ) : ZMod p)) := by
  have hp_ne2 : p ≠ 2 := by omega
  have hp_pos : 0 < p := hp.out.pos
  set a : ℤ := x.num
  set d : ℕ := x.den
  have hd_pos : 0 < d := x.pos
  have hcop : Nat.Coprime a.natAbs d := x.reduced
  have hp_ndvd_a : ¬ ((p : ℤ) ∣ a) := by
    intro hpa
    have h1 : p ∣ a.natAbs := Int.natCast_dvd.mp hpa
    have h2 : p ∣ Nat.gcd a.natAbs d := Nat.dvd_gcd h1 hden
    rw [hcop.gcd_eq_one] at h2
    exact hp.out.not_dvd_one h2
  have ha_mod_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    exact hp_ndvd_a ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  have hd_mod : ((d : ℤ) : ZMod p) = 0 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (d : ℤ) p).mpr (Int.natCast_dvd_natCast.mpr hden)
  set N : ℤ := a ^ 4 - 2 * A * a ^ 2 * (d : ℤ) ^ 2 - 8 * B * a * (d : ℤ) ^ 3 + A ^ 2 * (d : ℤ) ^ 4
  set M : ℤ := a ^ 3 + A * a * (d : ℤ) ^ 2 + B * (d : ℤ) ^ 3
  have hN_mod : (N : ZMod p) = (a : ZMod p) ^ 4 := by
    simp only [N, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hd_mod]
    ring
  have hM_mod : (M : ZMod p) = (a : ZMod p) ^ 3 := by
    simp only [M, Int.cast_add, Int.cast_mul, Int.cast_pow, hd_mod]
    ring
  have hN_ne0_mod : (N : ZMod p) ≠ 0 := by
    rw [hN_mod]
    exact pow_ne_zero 4 ha_mod_ne
  have hM_ne0_mod : (M : ZMod p) ≠ 0 := by
    rw [hM_mod]
    exact pow_ne_zero 3 ha_mod_ne
  have hp_ndvd_N : ¬ (p ∣ N.natAbs) := by
    intro h
    exact hN_ne0_mod ((ZMod.intCast_zmod_eq_zero_iff_dvd N p).mpr (Int.natCast_dvd.mpr h))
  have hp_ndvd_M : ¬ (p ∣ M.natAbs) := by
    intro h
    exact hM_ne0_mod ((ZMod.intCast_zmod_eq_zero_iff_dvd M p).mpr (Int.natCast_dvd.mpr h))
  have hM_ne0 : M ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hM_ne0_mod
    exact hM_ne0_mod rfl
  have hN_ne0 : N ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hN_ne0_mod
    exact hN_ne0_mod rfl
  have hx_val : x = (a : ℚ) / (d : ℚ) := (Rat.num_div_den x).symm
  have hd_q_ne0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have h4M_q_ne0 : (4 : ℚ) * (d : ℚ) * (M : ℚ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) hd_q_ne0) (Int.cast_ne_zero.mpr hM_ne0)
  have hx₂_frac : x₂ = (N : ℚ) / ((4 : ℚ) * (d : ℚ) * (M : ℚ)) := by
    rw [hx_eq, hx_val]
    have hnum_eq : ((a : ℚ) / (d : ℚ)) ^ 4 - 2 * (A : ℚ) * ((a : ℚ) / (d : ℚ)) ^ 2 -
        8 * (B : ℚ) * ((a : ℚ) / (d : ℚ)) + (A : ℚ) ^ 2 = (N : ℚ) / (d : ℚ) ^ 4 := by
      simp only [N, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        Int.cast_ofNat]
      field_simp [hd_q_ne0]
    have hden_eq : (4 : ℚ) * (((a : ℚ) / (d : ℚ)) ^ 3 + (A : ℚ) * ((a : ℚ) / (d : ℚ)) + (B : ℚ)) =
        (4 : ℚ) * (M : ℚ) / (d : ℚ) ^ 3 := by
      simp only [M, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      field_simp [hd_q_ne0]
    rw [hnum_eq, hden_eq]
    have hM_q_ne0 : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM_ne0
    field_simp [hd_q_ne0, hM_q_ne0]
  set a₂ : ℤ := x₂.num
  set d₂ : ℕ := x₂.den
  have hd₂_pos : 0 < d₂ := x₂.pos
  have hcross_q : (a₂ : ℚ) * ((4 : ℚ) * (d : ℚ) * (M : ℚ)) = (N : ℚ) * (d₂ : ℚ) := by
    have h1 : (a₂ : ℚ) / (d₂ : ℚ) = (N : ℚ) / ((4 : ℚ) * (d : ℚ) * (M : ℚ)) := by
      rw [Rat.num_div_den, hx₂_frac]
    have hd₂_q_ne : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂_pos.ne'
    exact (div_eq_div_iff hd₂_q_ne h4M_q_ne0).mp h1
  have hcross : a₂ * (4 * (d : ℤ) * M) = N * (d₂ : ℤ) := by
    exact_mod_cast hcross_q
  have ha₂_ne0 : a₂ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcross
    have hNd₂ : N * (d₂ : ℤ) = 0 := hcross.symm
    rcases mul_eq_zero.mp hNd₂ with hN0 | hd₂0
    · exact hN_ne0 hN0
    · exact hd₂_pos.ne' (Int.natCast_eq_zero.mp hd₂0)
  have hnat_cross : a₂.natAbs * (4 * d * M.natAbs) = N.natAbs * d₂ := by
    have := congrArg Int.natAbs hcross
    simpa [Int.natAbs_mul] using this
  have hcop₂ : Nat.Coprime a₂.natAbs d₂ := x₂.reduced
  have hp_ndvd_4 : ¬ (p ∣ 4) := by
    intro h
    have hle := Nat.le_of_dvd (by decide) h
    omega
  have hp_dvd_d₂ : p ∣ d₂ := by
    have h1 : p ∣ N.natAbs * d₂ := by
      rw [← hnat_cross]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hden 4) _) _
    exact (hp.out.dvd_mul.mp h1).resolve_left hp_ndvd_N
  have hp_ndvd_a₂ : ¬ (p ∣ a₂.natAbs) := by
    intro h1
    have h2 : p ∣ Nat.gcd a₂.natAbs d₂ := Nat.dvd_gcd h1 hp_dvd_d₂
    rw [hcop₂.gcd_eq_one] at h2
    exact hp.out.not_dvd_one h2
  have hv_eq : d₂.factorization p = d.factorization p := by
    have h1 := congrArg (fun n : ℕ => n.factorization p) hnat_cross
    have h4_ne : (4 : ℕ) ≠ 0 := by decide
    have ha₂_abs_ne : a₂.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha₂_ne0
    have hM_abs_ne : M.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hM_ne0
    have hN_abs_ne : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN_ne0
    rw [Nat.factorization_mul ha₂_abs_ne (mul_ne_zero (mul_ne_zero h4_ne hd_pos.ne') hM_abs_ne),
      Nat.factorization_mul (mul_ne_zero h4_ne hd_pos.ne') hM_abs_ne,
      Nat.factorization_mul h4_ne hd_pos.ne',
      Nat.factorization_mul hN_abs_ne hd₂_pos.ne'] at h1
    simp only [Finsupp.coe_add, Pi.add_apply] at h1
    have hfa₂ : a₂.natAbs.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndvd_a₂
    have hf4 : (4 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndvd_4
    have hfM : M.natAbs.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndvd_M
    have hfN : N.natAbs.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndvd_N
    omega
  refine ⟨hv_eq, ?_⟩
  set e : ℕ := d.factorization p
  have hpe_d : p ^ e ∣ d := Nat.ordProj_dvd d p
  have hpe_d₂ : p ^ e ∣ d₂ := by
    rw [← hv_eq]
    exact Nat.ordProj_dvd d₂ p
  have hpe_ne0 : (p ^ e : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero e hp_pos.ne')
  have hcross_div : a₂ * (4 * ((d / p ^ e : ℕ) : ℤ) * M) = N * ((d₂ / p ^ e : ℕ) : ℤ) := by
    apply mul_right_cancel₀ hpe_ne0
    have hd_eq : ((d / p ^ e : ℕ) : ℤ) * (p ^ e : ℤ) = (d : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hpe_d
    have hd₂_eq : ((d₂ / p ^ e : ℕ) : ℤ) * (p ^ e : ℤ) = (d₂ : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hpe_d₂
    calc
      a₂ * (4 * ((d / p ^ e : ℕ) : ℤ) * M) * (p ^ e : ℤ)
          = a₂ * (4 * (((d / p ^ e : ℕ) : ℤ) * (p ^ e : ℤ)) * M) := by ring
      _ = a₂ * (4 * (d : ℤ) * M) := by rw [hd_eq]
      _ = N * (d₂ : ℤ) := hcross
      _ = N * (((d₂ / p ^ e : ℕ) : ℤ) * (p ^ e : ℤ)) := by rw [hd₂_eq]
      _ = N * ((d₂ / p ^ e : ℕ) : ℤ) * (p ^ e : ℤ) := by ring
  have hmod := congrArg (Int.cast (R := ZMod p)) hcross_div
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hN_mod, hM_mod] at hmod
  have ha3_ne : (a : ZMod p) ^ 3 ≠ 0 := pow_ne_zero 3 ha_mod_ne
  apply mul_right_cancel₀ ha3_ne
  calc
    (4 : ZMod p) * (a₂ : ZMod p) * ((d / p ^ e : ℕ) : ZMod p) * (a : ZMod p) ^ 3
        = (a₂ : ZMod p) * (4 * ((d / p ^ e : ℕ) : ZMod p) * (a : ZMod p) ^ 3) := by ring
    _ = (a : ZMod p) ^ 4 * ((d₂ / p ^ e : ℕ) : ZMod p) := hmod
    _ = (a : ZMod p) * ((d₂ / p ^ e : ℕ) : ZMod p) * (a : ZMod p) ^ 3 := by ring

private lemma five_torsion_p_integral {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (A B : ℤ) {x y : ℚ} {h : (shortCurve (A : ℚ) (B : ℚ)).Nonsingular x y}
    (h5 : 5 • (Affine.Point.some x y h) = 0) :
    ¬ (p ∣ x.den) ∧ ¬ (p ∣ y.den) := by
  let W := shortCurve (A : ℚ) (B : ℚ)
  let P : W.Point := Affine.Point.some x y h
  have hP_ne0 : P ≠ 0 := Affine.Point.some_ne_zero h
  have h2P_ne0 : 2 • P ≠ 0 := by
    intro h20
    have : P = 0 := by
      have h1 : (5 : ℕ) • P = 2 • (2 • P) + P := by
        change (2 * 2 + 1) • P = _
        rw [add_nsmul, mul_nsmul, one_nsmul]
      rw [h5, h20, nsmul_zero, zero_add] at h1
      exact h1.symm
    exact hP_ne0 this
  have hy_ne0 : y ≠ 0 := by
    intro hy0
    have hneg : y = W.negY x y := by rw [shortCurve_negY, hy0, neg_zero]
    have h20 : 2 • P = 0 := by
      rw [two_nsmul]
      exact Affine.Point.add_self_of_Y_eq (W := W) hneg
    exact h2P_ne0 h20
  have h2q : (2 : ℚ) ≠ 0 := by norm_num
  obtain ⟨x₂, y₂, h₂, h2P_eq, _, _, hx₂_rat⟩ := shortCurve_double h2q (A : ℚ) (B : ℚ) x y h hy_ne0
  have h4P_eq : 2 • (Affine.Point.some x₂ y₂ h₂) = -P := by
    rw [← h2P_eq, ← mul_nsmul]
    exact eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul, h5])
  have hy₂_ne0 : y₂ ≠ 0 := by
    intro hy₂0
    have hneg : y₂ = W.negY x₂ y₂ := by rw [shortCurve_negY, hy₂0, neg_zero]
    have h40 : 2 • (Affine.Point.some x₂ y₂ h₂) = 0 := by
      rw [two_nsmul]
      exact Affine.Point.add_self_of_Y_eq (W := W) hneg
    rw [h4P_eq, neg_eq_zero] at h40
    exact hP_ne0 h40
  obtain ⟨x₄, y₄, h₄, h4P_some, _, _, hx₄_rat⟩ :=
    shortCurve_double h2q (A : ℚ) (B : ℚ) x₂ y₂ h₂ hy₂_ne0
  have hx₄_eq_x : x₄ = x := by
    have hneg_ns : W.Nonsingular x (-y) := by
      simpa only [W, shortCurve_negY] using (W.nonsingular_neg x y).mpr h
    have hnegP : -P = Affine.Point.some x (-y) hneg_ns := by
      rw [Affine.Point.neg_some]
      simp only [Affine.Point.some.injEq, W, shortCurve_negY, and_self]
    rw [h4P_eq] at h4P_some
    rw [hnegP] at h4P_some
    exact (Affine.Point.some.inj h4P_some).1.symm
  have hpx : ¬ (p ∣ x.den) := by
    intro hden
    obtain ⟨hv1, hlead1⟩ := doubling_step_p_nonintegral hp7 A B hx₂_rat hden
    have hden₂ : p ∣ x₂.den := by
      have hpos : 0 < x.den.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp.out x.pos.ne' hden
      rw [← hv1] at hpos
      exact Nat.dvd_of_factorization_pos hpos.ne'
    obtain ⟨hv2, hlead2⟩ := doubling_step_p_nonintegral hp7 A B hx₄_rat hden₂
    rw [hx₄_eq_x] at hv2 hlead2
    set e := x.den.factorization p
    have hlead2' : (4 : ZMod p) * (x.num : ZMod p) * ((x₂.den / p ^ e : ℕ) : ZMod p) =
        (x₂.num : ZMod p) * ((x.den / p ^ e : ℕ) : ZMod p) := by
      simpa only [hv1, e] using hlead2
    have h16 : (16 : ZMod p) * ((x.num : ZMod p) * ((x₂.den / p ^ e : ℕ) : ZMod p) *
        ((x.den / p ^ e : ℕ) : ZMod p)) =
        (x.num : ZMod p) * ((x₂.den / p ^ e : ℕ) : ZMod p) * ((x.den / p ^ e : ℕ) : ZMod p) := by
      calc
        (16 : ZMod p) * ((x.num : ZMod p) * ((x₂.den / p ^ e : ℕ) : ZMod p) *
            ((x.den / p ^ e : ℕ) : ZMod p))
            = (4 : ZMod p) * ((4 : ZMod p) * (x.num : ZMod p) * ((x₂.den / p ^ e : ℕ) : ZMod p)) *
              ((x.den / p ^ e : ℕ) : ZMod p) := by ring
        _ = (4 : ZMod p) * ((x₂.num : ZMod p) * ((x.den / p ^ e : ℕ) : ZMod p)) *
              ((x.den / p ^ e : ℕ) : ZMod p) := by rw [hlead2']
        _ = ((4 : ZMod p) * (x₂.num : ZMod p) * ((x.den / p ^ e : ℕ) : ZMod p)) *
              ((x.den / p ^ e : ℕ) : ZMod p) := by ring
        _ = ((x.num : ZMod p) * ((x₂.den / p ^ e : ℕ) : ZMod p)) *
              ((x.den / p ^ e : ℕ) : ZMod p) := by rw [hlead1]
    have hnum_ne : (x.num : ZMod p) ≠ 0 := by
      intro h0
      have h1 : p ∣ x.num.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
      have h2 : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd h1 hden
      rw [x.reduced.gcd_eq_one] at h2
      exact hp.out.not_dvd_one h2
    have hd_div_ne : ((x.den / p ^ e : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have h1 : p ∣ x.den / p ^ e := (ZMod.natCast_eq_zero_iff _ p).mp h0
      exact Nat.not_dvd_ordCompl hp.out x.pos.ne' h1
    have hd₂_div_ne : ((x₂.den / p ^ e : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have h1 : p ∣ x₂.den / p ^ e := (ZMod.natCast_eq_zero_iff _ p).mp h0
      rw [← hv1] at h1
      exact Nat.not_dvd_ordCompl hp.out x₂.pos.ne' h1
    have hprod_ne : (x.num : ZMod p) * ((x₂.den / p ^ e : ℕ) : ZMod p) *
        ((x.den / p ^ e : ℕ) : ZMod p) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hnum_ne hd₂_div_ne) hd_div_ne
    have h15 : (15 : ZMod p) = 0 := by
      apply mul_right_cancel₀ hprod_ne
      rw [zero_mul]
      linear_combination h16
    have hdvd15 : p ∣ 15 := (ZMod.natCast_eq_zero_iff 15 p).mp h15
    have hle15 : p ≤ 15 := Nat.le_of_dvd (by decide) hdvd15
    have hpr := hp.out
    interval_cases p <;> first | exact absurd hpr (by decide) | exact absurd hdvd15 (by decide)
  refine ⟨hpx, ?_⟩
  intro hpy
  have heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ) :=
    (shortCurve_equation_iff (A : ℚ) (B : ℚ) x y).mp h.1
  have hclear_q : (y.num : ℚ) ^ 2 * (x.den : ℚ) ^ 3 =
      (y.den : ℚ) ^ 2 * ((x.num : ℚ) ^ 3 + (A : ℚ) * (x.num : ℚ) * (x.den : ℚ) ^ 2 +
        (B : ℚ) * (x.den : ℚ) ^ 3) := by
    have hx_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
    have hy_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'
    have h1 : ((y.num : ℚ) / (y.den : ℚ)) ^ 2 =
        ((x.num : ℚ) / (x.den : ℚ)) ^ 3 + (A : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) + (B : ℚ) := by
      simpa only [Rat.num_div_den] using heq
    field_simp [hx_ne, hy_ne] at h1
    linarith
  have hclear : y.num ^ 2 * (x.den : ℤ) ^ 3 =
      (y.den : ℤ) ^ 2 * (x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3) := by
    exact_mod_cast hclear_q
  have hp_dvd_lhs : (p : ℤ) ∣ y.num ^ 2 * (x.den : ℤ) ^ 3 := by
    rw [hclear]
    exact dvd_mul_of_dvd_left (dvd_pow (Int.natCast_dvd_natCast.mpr hpy) (by decide)) _
  have hp_dvd_nat : p ∣ y.num.natAbs ^ 2 * x.den ^ 3 := by
    have := Int.natCast_dvd.mp hp_dvd_lhs
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  rcases hp.out.dvd_mul.mp hp_dvd_nat with h1 | h2
  · have h3 : p ∣ y.num.natAbs := hp.out.dvd_of_dvd_pow h1
    have h4 : p ∣ Nat.gcd y.num.natAbs y.den := Nat.dvd_gcd h3 hpy
    rw [y.reduced.gcd_eq_one] at h4
    exact hp.out.not_dvd_one h4
  · exact hpx (hp.out.dvd_of_dvd_pow h2)

end EllipticDoubling

section ModPReduction

private noncomputable def redQ (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * ((q.den : ZMod p))⁻¹

private lemma redQ_of_eq_div {p : ℕ} [hp : Fact p.Prime] {q : ℚ} {a b : ℤ}
    (hb : (b : ZMod p) ≠ 0) (hq : q = (a : ℚ) / (b : ℚ)) :
    ¬ (p ∣ q.den) ∧ redQ p q = (a : ZMod p) / (b : ZMod p) := by
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hb
    exact hb rfl
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by rw [Rat.num_div_den, hq]
    exact (div_eq_div_iff (Nat.cast_ne_zero.mpr q.pos.ne') (Int.cast_ne_zero.mpr hb0)).mp h1
  have hcross : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hp_ndvd_b : ¬ (p ∣ b.natAbs) := by
    intro h
    exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr (Int.natCast_dvd.mpr h))
  have hqden : ¬ (p ∣ q.den) := by
    intro hqd
    have h1 : p ∣ q.num.natAbs * b.natAbs := by
      have h2 := congrArg Int.natAbs hcross
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h2
      rw [h2]
      exact dvd_mul_of_dvd_right hqd _
    have h3 : p ∣ q.num.natAbs := (hp.out.dvd_mul.mp h1).resolve_right hp_ndvd_b
    have h4 : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h3 hqd
    rw [q.reduced.gcd_eq_one] at h4
    exact hp.out.not_dvd_one h4
  refine ⟨hqden, ?_⟩
  have hqd_ne : (q.den : ZMod p) ≠ 0 := by
    intro h0
    exact hqden ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hmod := congrArg (Int.cast (R := ZMod p)) hcross
  simp only [Int.cast_mul, Int.cast_natCast] at hmod
  rw [redQ, div_eq_mul_inv]
  apply mul_right_cancel₀ hb
  apply mul_right_cancel₀ hqd_ne
  calc
    (q.num : ZMod p) * (q.den : ZMod p)⁻¹ * (b : ZMod p) * (q.den : ZMod p)
        = (q.num : ZMod p) * (b : ZMod p) * ((q.den : ZMod p)⁻¹ * (q.den : ZMod p)) := by ring
    _ = (q.num : ZMod p) * (b : ZMod p) * 1 := by rw [inv_mul_cancel₀ hqd_ne]
    _ = (a : ZMod p) * (q.den : ZMod p) := by rw [mul_one, hmod]
    _ = (a : ZMod p) * ((b : ZMod p)⁻¹ * (b : ZMod p)) * (q.den : ZMod p) := by
          rw [inv_mul_cancel₀ hb, mul_one]
    _ = (a : ZMod p) * (b : ZMod p)⁻¹ * (b : ZMod p) * (q.den : ZMod p) := by ring

private lemma redQ_int {p : ℕ} [Fact p.Prime] (z : ℤ) : redQ p (z : ℚ) = (z : ZMod p) := by
  simp [redQ]

private lemma redQ_add {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : ¬ (p ∣ x.den)) (hy : ¬ (p ∣ y.den)) :
    ¬ (p ∣ (x + y).den) ∧ redQ p (x + y) = redQ p x + redQ p y := by
  have hx' : (x.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hx
  have hy' : (y.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hy
  have hxy' : (((x.den : ℤ) * (y.den : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    push_cast; exact mul_ne_zero hx' hy'
  have hq : x + y = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
      (((x.den : ℤ) * (y.den : ℤ) : ℤ) : ℚ) := by
    have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
    have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp [hx0, hy0]
  obtain ⟨hd, hr⟩ := redQ_of_eq_div hxy' hq
  refine ⟨hd, ?_⟩
  rw [hr, redQ, redQ]
  push_cast
  field_simp [hx', hy']

private lemma redQ_neg {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : ¬ (p ∣ x.den)) :
    ¬ (p ∣ (-x).den) ∧ redQ p (-x) = -redQ p x := by
  have hx' : ((x.den : ℤ) : ZMod p) ≠ 0 := by
    push_cast; exact mt (ZMod.natCast_eq_zero_iff _ p).mp hx
  have hq : -x = ((-x.num : ℤ) : ℚ) / ((x.den : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    push_cast; ring
  obtain ⟨hd, hr⟩ := redQ_of_eq_div hx' hq
  refine ⟨hd, ?_⟩
  rw [hr, redQ, div_eq_mul_inv]
  push_cast; ring

private lemma redQ_sub {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : ¬ (p ∣ x.den)) (hy : ¬ (p ∣ y.den)) :
    ¬ (p ∣ (x - y).den) ∧ redQ p (x - y) = redQ p x - redQ p y := by
  rw [sub_eq_add_neg]
  obtain ⟨hd1, hr1⟩ := redQ_neg hy
  obtain ⟨hd2, hr2⟩ := redQ_add hx hd1
  exact ⟨hd2, by rw [hr2, hr1, sub_eq_add_neg]⟩

private lemma redQ_mul {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : ¬ (p ∣ x.den)) (hy : ¬ (p ∣ y.den)) :
    ¬ (p ∣ (x * y).den) ∧ redQ p (x * y) = redQ p x * redQ p y := by
  have hx' : (x.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hx
  have hy' : (y.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hy
  have hxy' : (((x.den : ℤ) * (y.den : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    push_cast; exact mul_ne_zero hx' hy'
  have hq : x * y = ((x.num * y.num : ℤ) : ℚ) / (((x.den : ℤ) * (y.den : ℤ) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; ring
  obtain ⟨hd, hr⟩ := redQ_of_eq_div hxy' hq
  refine ⟨hd, ?_⟩
  rw [hr, redQ, redQ]
  push_cast
  field_simp [hx', hy']

private lemma redQ_div {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : ¬ (p ∣ x.den)) (hy : ¬ (p ∣ y.den))
    (hy0 : redQ p y ≠ 0) :
    ¬ (p ∣ (x / y).den) ∧ redQ p (x / y) = redQ p x / redQ p y := by
  have hx' : (x.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hx
  have hy' : (y.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hy
  have hynum' : (y.num : ZMod p) ≠ 0 := by
    intro h0
    apply hy0
    rw [redQ, h0, zero_mul]
  have hden' : (((x.den : ℤ) * y.num : ℤ) : ZMod p) ≠ 0 := by
    push_cast; exact mul_ne_zero hx' hynum'
  have hq : x / y = ((x.num * (y.den : ℤ) : ℤ) : ℚ) / (((x.den : ℤ) * y.num : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
    have hy0' : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'
    have hyn0 : (y.num : ℚ) ≠ 0 := by
      intro h0
      have : y.num = 0 := by exact_mod_cast h0
      rw [this, Int.cast_zero] at hynum'
      exact hynum' rfl
    push_cast
    field_simp [hx0, hy0', hyn0]
  obtain ⟨hd, hr⟩ := redQ_of_eq_div hden' hq
  refine ⟨hd, ?_⟩
  rw [hr, redQ, redQ]
  push_cast
  field_simp [hx', hy', hynum']

private lemma redQ_pow {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : ¬ (p ∣ x.den)) (n : ℕ) :
    ¬ (p ∣ (x ^ n).den) ∧ redQ p (x ^ n) = redQ p x ^ n := by
  induction n with
  | zero => exact ⟨by simp [Nat.Prime.ne_one (Fact.out : p.Prime)], by simp [redQ]⟩
  | succ k ih =>
    rw [pow_succ, pow_succ]
    obtain ⟨hd, hr⟩ := redQ_mul ih.1 hx
    exact ⟨hd, by rw [hr, ih.2]⟩

private lemma redQ_ofNat {p : ℕ} [Fact p.Prime] (n : ℕ) [n.AtLeastTwo] :
    ¬ (p ∣ (OfNat.ofNat n : ℚ).den) ∧ redQ p (OfNat.ofNat n : ℚ) = (OfNat.ofNat n : ZMod p) := by
  have h1 : (OfNat.ofNat n : ℚ) = (n : ℚ) := rfl
  have h2 : (OfNat.ofNat n : ZMod p) = (n : ZMod p) := rfl
  rw [h1, h2]
  exact ⟨by simp [Nat.Prime.ne_one (Fact.out : p.Prime)], by simp [redQ]⟩

private lemma redQ_int_den {p : ℕ} [Fact p.Prime] (z : ℤ) : ¬ (p ∣ (z : ℚ).den) := by
  simp [Nat.Prime.ne_one (Fact.out : p.Prime)]

private lemma five_dvd_curveCard_of_five_torsion {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (A B : ℤ) (hΔ : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ZMod p) ≠ 0)
    (h5 : ¬ Function.Injective (fun Q : (shortCurve (A : ℚ) (B : ℚ)).Point => 5 • Q)) :
    5 ∣ (1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun xy =>
      xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p)).card) := by
  set W := shortCurve (A : ℚ) (B : ℚ)
  set Wp := shortCurve (A : ZMod p) (B : ZMod p)
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) this
    omega
  have hWp_ell : Wp.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    have h16 : (-16 : ZMod p) ≠ 0 := by
      rw [neg_ne_zero]
      have : (16 : ZMod p) = 2 * 2 * 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2p h2p) h2p) h2p
    have hΔ_eq : Wp.Δ = -16 * ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ZMod p) := by
      simp only [Wp, shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, Int.cast_add, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat]
      ring
    rw [hΔ_eq]
    exact mul_ne_zero h16 hΔ
  have hker : ∃ P : W.Point, P ≠ 0 ∧ 5 • P = 0 := by
    by_contra hnone
    push Not at hnone
    apply h5
    intro Q₁ Q₂ hQ
    dsimp only at hQ
    have hsub : 5 • (Q₁ - Q₂) = 0 := by rw [nsmul_sub, hQ, sub_self]
    by_contra hne
    exact hnone (Q₁ - Q₂) (sub_ne_zero.mpr hne) hsub
  obtain ⟨P, hP_ne0, h5P⟩ := hker
  cases P with
  | zero => exact (hP_ne0 rfl).elim
  | some x y h =>
    have h2P_ne0 : 2 • (Affine.Point.some x y h) ≠ 0 := by
      intro h20
      have : Affine.Point.some x y h = 0 := by
        have h1 : (5 : ℕ) • Affine.Point.some x y h =
            2 • (2 • Affine.Point.some x y h) + Affine.Point.some x y h := by
          change (2 * 2 + 1) • Affine.Point.some x y h = _
          rw [add_nsmul, mul_nsmul, one_nsmul]
        rw [h5P, h20, nsmul_zero, zero_add] at h1
        exact h1.symm
      exact hP_ne0 this
    have hy_ne0 : y ≠ 0 := by
      intro hy0
      have hneg : y = W.negY x y := by rw [shortCurve_negY, hy0, neg_zero]
      exact h2P_ne0 (by rw [two_nsmul]; exact Affine.Point.add_self_of_Y_eq (W := W) hneg)
    have h2q : (2 : ℚ) ≠ 0 := by norm_num
    obtain ⟨x₂, y₂, h₂, h2P_eq, hx₂_def, hy₂_def, hx₂_rat⟩ :=
      shortCurve_double h2q (A : ℚ) (B : ℚ) x y h hy_ne0
    have h5Q : 5 • (Affine.Point.some x₂ y₂ h₂) = 0 := by
      rw [← h2P_eq, ← mul_nsmul, mul_comm, mul_nsmul, h5P, nsmul_zero]
    have h4P_eq : 2 • (Affine.Point.some x₂ y₂ h₂) = -Affine.Point.some x y h := by
      rw [← h2P_eq, ← mul_nsmul]
      exact eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul, h5P])
    have hy₂_ne0 : y₂ ≠ 0 := by
      intro hy₂0
      have hneg : y₂ = W.negY x₂ y₂ := by rw [shortCurve_negY, hy₂0, neg_zero]
      have h40 : 2 • (Affine.Point.some x₂ y₂ h₂) = 0 := by
        rw [two_nsmul]; exact Affine.Point.add_self_of_Y_eq (W := W) hneg
      rw [h4P_eq, neg_eq_zero] at h40
      exact hP_ne0 h40
    obtain ⟨x₄, y₄, h₄, h4P_some, hx₄_def, hy₄_def, hx₄_rat⟩ :=
      shortCurve_double h2q (A : ℚ) (B : ℚ) x₂ y₂ h₂ hy₂_ne0
    have hx₄_eq : x₄ = x ∧ y₄ = -y := by
      have hneg_ns : W.Nonsingular x (-y) := by
        simpa only [W, shortCurve_negY] using (W.nonsingular_neg x y).mpr h
      have hnegP : -Affine.Point.some x y h = Affine.Point.some x (-y) hneg_ns := by
        rw [Affine.Point.neg_some]
        simp only [W, shortCurve_negY]
      rw [h4P_eq, hnegP] at h4P_some
      exact ⟨(Affine.Point.some.inj h4P_some).1.symm, (Affine.Point.some.inj h4P_some).2.symm⟩
    obtain ⟨hpx, hpy⟩ := five_torsion_p_integral hp7 A B h5P
    obtain ⟨hpx₂, hpy₂⟩ := five_torsion_p_integral hp7 A B h5Q
    have hred_eq (u v : ℚ) (hu : ¬ (p ∣ u.den)) (hv : ¬ (p ∣ v.den))
        (heq : W.Equation u v) : Wp.Equation (redQ p u) (redQ p v) := by
      rw [shortCurve_equation_iff] at heq ⊢
      have hv2 := redQ_pow hv 2
      have hu3 := redQ_pow hu 3
      have hAu := redQ_mul (redQ_int_den (p := p) A) hu
      have hsum1 := redQ_add hu3.1 hAu.1
      have hsum2 := redQ_add hsum1.1 (redQ_int_den (p := p) B)
      have hrhs : redQ p (u ^ 3 + (A : ℚ) * u + (B : ℚ)) =
          redQ p u ^ 3 + (A : ZMod p) * redQ p u + (B : ZMod p) := by
        rw [hsum2.2, hsum1.2, hu3.2, hAu.2, redQ_int, redQ_int]
      rw [← hv2.2, heq, hrhs]
    have hred_y_ne0 (u v u₂ : ℚ) (hu : ¬ (p ∣ u.den)) (hv : ¬ (p ∣ v.den)) (hu₂ : ¬ (p ∣ u₂.den))
        (hvq : v ≠ 0) (heq : W.Equation u v)
        (hdbl : u₂ = (u ^ 4 - 2 * (A : ℚ) * u ^ 2 - 8 * (B : ℚ) * u + (A : ℚ) ^ 2) /
          (4 * (u ^ 3 + (A : ℚ) * u + (B : ℚ)))) :
        redQ p v ≠ 0 := by
      intro hv0
      have heqp : redQ p v ^ 2 = redQ p u ^ 3 + (A : ZMod p) * redQ p u + (B : ZMod p) :=
        (shortCurve_equation_iff _ _ _ _).mp (hred_eq u v hu hv heq)
      rw [hv0, zero_pow (by decide)] at heqp
      have hf0 : redQ p u ^ 3 + (A : ZMod p) * redQ p u + (B : ZMod p) = 0 := heqp.symm
      have heq_q : v ^ 2 = u ^ 3 + (A : ℚ) * u + (B : ℚ) :=
        (shortCurve_equation_iff _ _ _ _).mp heq
      have hden : 4 * (u ^ 3 + (A : ℚ) * u + (B : ℚ)) ≠ 0 := by
        rw [← heq_q]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hvq)
      have hcross : u₂ * (4 * (u ^ 3 + (A : ℚ) * u + (B : ℚ))) =
          (3 * u ^ 2 + (A : ℚ)) ^ 2 - 8 * u * (u ^ 3 + (A : ℚ) * u + (B : ℚ)) := by
        rw [hdbl, div_mul_cancel₀ _ hden]
        ring
      have hfv2 : 4 * (u ^ 3 + (A : ℚ) * u + (B : ℚ)) = 4 * v ^ 2 := by rw [heq_q]
      have h8fv2 : 8 * u * (u ^ 3 + (A : ℚ) * u + (B : ℚ)) = 8 * u * v ^ 2 := by rw [heq_q]
      rw [hfv2, h8fv2] at hcross
      have hv2 := redQ_pow hv 2
      have h4v2 := redQ_mul (redQ_ofNat (p := p) 4).1 hv2.1
      have hlhs := redQ_mul hu₂ h4v2.1
      have hu2 := redQ_pow hu 2
      have h3u2 := redQ_mul (redQ_ofNat (p := p) 3).1 hu2.1
      have h3u2A := redQ_add h3u2.1 (redQ_int_den (p := p) A)
      have hsq := redQ_pow h3u2A.1 2
      have h8u := redQ_mul (redQ_ofNat (p := p) 8).1 hu
      have h8uv2 := redQ_mul h8u.1 hv2.1
      have hrhs := redQ_sub hsq.1 h8uv2.1
      have hmod := congrArg (redQ p) hcross
      rw [hlhs.2, h4v2.2, (redQ_ofNat 4).2, hv2.2, hv0,
        hrhs.2, hsq.2, h3u2A.2, h3u2.2, (redQ_ofNat 3).2, hu2.2, redQ_int,
        h8uv2.2, hv2.2, hv0] at hmod
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hmod
      have hderiv0 : 3 * redQ p u ^ 2 + (A : ZMod p) = 0 := sq_eq_zero_iff.mp hmod.symm
      apply hΔ
      push_cast
      have hbez : (4 : ZMod p) * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2 =
          (27 * (B : ZMod p) - 18 * (A : ZMod p) * redQ p u) *
            (redQ p u ^ 3 + (A : ZMod p) * redQ p u + (B : ZMod p)) +
          (6 * (A : ZMod p) * redQ p u ^ 2 - 9 * (B : ZMod p) * redQ p u + 4 * (A : ZMod p) ^ 2) *
            (3 * redQ p u ^ 2 + (A : ZMod p)) := by ring
      rw [hbez, hf0, hderiv0, mul_zero, mul_zero, add_zero]
    have hred_y1 : redQ p y ≠ 0 := hred_y_ne0 x y x₂ hpx hpy hpx₂ hy_ne0 h.1 hx₂_rat
    have hred_y2 : redQ p y₂ ≠ 0 :=
      hred_y_ne0 x₂ y₂ x₄ hpx₂ hpy₂ (hx₄_eq.1.symm ▸ hpx) hy₂_ne0 h₂.1 hx₄_rat
    have hP_ns : Wp.Nonsingular (redQ p x) (redQ p y) :=
      Wp.equation_iff_nonsingular.mp (hred_eq x y hpx hpy h.1)
    have hQ_ns : Wp.Nonsingular (redQ p x₂) (redQ p y₂) :=
      Wp.equation_iff_nonsingular.mp (hred_eq x₂ y₂ hpx₂ hpy₂ h₂.1)
    set Pp : Wp.Point := Affine.Point.some (redQ p x) (redQ p y) hP_ns
    set Qp : Wp.Point := Affine.Point.some (redQ p x₂) (redQ p y₂) hQ_ns
    have hred_double (u v u₂ v₂ : ℚ) (hu : ¬ (p ∣ u.den)) (hv : ¬ (p ∣ v.den))
        (hu₂ : ¬ (p ∣ u₂.den)) (hv₂ : ¬ (p ∣ v₂.den))
        (hredv : redQ p v ≠ 0)
        (hns1 : Wp.Nonsingular (redQ p u) (redQ p v))
        (hns2 : Wp.Nonsingular (redQ p u₂) (redQ p v₂))
        (hu₂_def : u₂ = ((3 * u ^ 2 + (A : ℚ)) / (2 * v)) ^ 2 - 2 * u)
        (hv₂_def : v₂ = -(((3 * u ^ 2 + (A : ℚ)) / (2 * v)) * (u₂ - u) + v)) :
        2 • (Affine.Point.some (redQ p u) (redQ p v) hns1) =
          Affine.Point.some (redQ p u₂) (redQ p v₂) hns2 := by
      obtain ⟨xp, yp, hnsp, h2eq, hxp, hyp, _⟩ :=
        shortCurve_double h2p (A : ZMod p) (B : ZMod p) (redQ p u) (redQ p v) hns1 hredv
      rw [h2eq]
      have hu2 := redQ_pow hu 2
      have h3u2 := redQ_mul (redQ_ofNat (p := p) 3).1 hu2.1
      have hnum := redQ_add h3u2.1 (redQ_int_den (p := p) A)
      have hden := redQ_mul (redQ_ofNat (p := p) 2).1 hv
      have hden0 : redQ p (2 * v) ≠ 0 := by
        rw [hden.2, (redQ_ofNat 2).2]
        exact mul_ne_zero h2p hredv
      have hlam := redQ_div hnum.1 hden.1 hden0
      have hlam_eq : redQ p ((3 * u ^ 2 + (A : ℚ)) / (2 * v)) =
          (3 * redQ p u ^ 2 + (A : ZMod p)) / (2 * redQ p v) := by
        rw [hlam.2, hnum.2, h3u2.2, (redQ_ofNat 3).2, hu2.2, redQ_int, hden.2, (redQ_ofNat 2).2]
      have hlam2 := redQ_pow hlam.1 2
      have h2u := redQ_mul (redQ_ofNat (p := p) 2).1 hu
      have hxsub := redQ_sub hlam2.1 h2u.1
      have hxp_eq : xp = redQ p u₂ := by
        rw [hxp, hu₂_def, hxsub.2, hlam2.2, hlam_eq, h2u.2, (redQ_ofNat 2).2]
      have hdu := redQ_sub hu₂ hu
      have hmul := redQ_mul hlam.1 hdu.1
      have hadd := redQ_add hmul.1 hv
      have hneg := redQ_neg hadd.1
      have hyp_eq : yp = redQ p v₂ := by
        rw [hyp, hxp_eq, hv₂_def, hneg.2, hadd.2, hmul.2, hlam_eq, hdu.2]
      simp only [Affine.Point.some.injEq]
      exact ⟨hxp_eq, hyp_eq⟩
    have h2Pp : 2 • Pp = Qp :=
      hred_double x y x₂ y₂ hpx hpy hpx₂ hpy₂ hred_y1 hP_ns hQ_ns hx₂_def hy₂_def
    have hneg_y_den : ¬ (p ∣ (-y).den) := (redQ_neg hpy).1
    have hneg_P_ns : Wp.Nonsingular (redQ p x) (redQ p (-y)) := by
      have hns := (Wp.nonsingular_neg (redQ p x) (redQ p y)).mpr hP_ns
      simp only [Wp, shortCurve_negY] at hns
      rwa [(redQ_neg hpy).2]
    have h2Qp : 2 • Qp = -Pp := by
      have h1 := hred_double x₂ y₂ x (-y) hpx₂ hpy₂ hpx hneg_y_den hred_y2 hQ_ns hneg_P_ns
        (hx₄_eq.1 ▸ hx₄_def) (hx₄_eq.2 ▸ hx₄_eq.1 ▸ hy₄_def)
      rw [h1]
      rw [Affine.Point.neg_some]
      simp only [Affine.Point.some.injEq, Wp, shortCurve_negY, true_and]
      exact (redQ_neg hpy).2
    have h5Pp : 5 • Pp = 0 := by
      have : (5 : ℕ) • Pp = 2 • (2 • Pp) + Pp := by
        change (2 * 2 + 1) • Pp = _
        rw [add_nsmul, mul_nsmul, one_nsmul]
      rw [this, h2Pp, h2Qp, neg_add_cancel]
    have hPp_ne0 : Pp ≠ 0 := Affine.Point.some_ne_zero hP_ns
    have hord_dvd5 : addOrderOf Pp ∣ 5 := addOrderOf_dvd_of_nsmul_eq_zero h5Pp
    have hord_ne1 : addOrderOf Pp ≠ 1 := by
      intro h1
      have h1' : 1 • Pp = 0 := h1 ▸ addOrderOf_nsmul_eq_zero Pp
      rw [one_nsmul] at h1'
      exact hPp_ne0 h1'
    have hord5 : addOrderOf Pp = 5 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hord_dvd5).resolve_left hord_ne1
    have hcard_dvd : 5 ∣ Nat.card Wp.Point := by
      rw [← hord5]
      exact addOrderOf_dvd_natCard Pp
    have hcard_eq : Nat.card Wp.Point =
        1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun xy =>
          xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p)).card := by
      let S := { xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p) }
      let e : Wp.Point ≃ Option S :=
        { toFun := fun P => match P with
            | .zero => none
            | .some u v huv => some ⟨(u, v), (shortCurve_equation_iff (A : ZMod p) (B : ZMod p) u v).mp huv.1⟩
          invFun := fun o => match o with
            | none => .zero
            | some ⟨⟨u, v⟩, huv⟩ => .some u v (Wp.equation_iff_nonsingular.mp
                ((shortCurve_equation_iff (A : ZMod p) (B : ZMod p) u v).mpr huv))
          left_inv := fun P => by cases P <;> rfl
          right_inv := fun o => by rcases o with _ | ⟨⟨u, v⟩, huv⟩ <;> rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype, add_comm]
    rwa [← hcard_eq]

end ModPReduction

section FiniteFieldCount

private def sqCard (p : ℕ) [NeZero p] (v : ZMod p) : ℕ :=
  ((Finset.univ : Finset (ZMod p)).filter fun y => y ^ 2 = v).card

private def curveCard (p : ℕ) [NeZero p] (a b : ZMod p) : ℕ :=
  1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun xy =>
    xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b).card

private def badSet (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun ab =>
    4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0 ∨ 5 ∣ curveCard p ab.1 ab.2

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (s.filter P).card + (s.filter fun x => ¬ P x).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma curveCard_eq_sum (p : ℕ) [NeZero p] (a b : ZMod p) :
    curveCard p a b = 1 + ∑ x : ZMod p, sqCard p (x ^ 3 + a * x + b) := by
  unfold curveCard sqCard
  congr 1
  rw [show (Finset.univ : Finset (ZMod p × ZMod p)) = Finset.univ ×ˢ Finset.univ from rfl]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

private lemma sqCard_eq_euler {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (v : ZMod p) :
    sqCard p v = if v = 0 then 1 else if v ^ (p / 2) = 1 then 2 else 0 := by
  unfold sqCard
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle := Nat.le_of_dvd (by decide) hd
    have := hp.out.two_le
    omega
  by_cases hv : v = 0
  · subst hv
    rw [if_pos rfl]
    have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y
      simp [sq_eq_zero_iff]
    rw [hset, Finset.card_singleton]
  · rw [if_neg hv]
    by_cases hsq : v ^ (p / 2) = 1
    · rw [if_pos hsq]
      obtain ⟨w, hw⟩ := (ZMod.euler_criterion p hv).mpr hsq
      have hw_sq : w ^ 2 = v := by rw [sq, ← hw]
      have hw0 : w ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by decide)] at hw_sq
        exact hv hw_sq.symm
      have hne : w ≠ -w := by
        intro heq
        have : 2 * w = 0 := by linear_combination heq
        exact hw0 ((mul_eq_zero.mp this).resolve_left h2p)
      have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = v) = {w, -w} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hw_sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hset, Finset.card_pair hne]
    · rw [if_neg hsq]
      have hnsq : ¬ IsSquare v := by rwa [ZMod.euler_criterion p hv]
      have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = v) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        exact hnsq ⟨y, by rw [← hy, sq]⟩
      rw [hset, Finset.card_empty]

private lemma sqCard_mul_sq {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) (v : ZMod p) :
    sqCard p (c ^ 2 * v) = sqCard p v := by
  unfold sqCard
  refine Finset.card_bij (fun y _ => c⁻¹ * y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [mul_pow, hy]
    field_simp [hc]
  · intro y₁ _ y₂ _ h
    exact mul_left_cancel₀ (inv_ne_zero hc) h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    refine ⟨c * y, by rw [mul_pow, hy], ?_⟩
    field_simp [hc]

private lemma sqCard_add_twist {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {g : ZMod p} (hg : ¬ IsSquare g) (v : ZMod p) :
    sqCard p (g * v) + sqCard p v = 2 := by
  have hg0 : g ≠ 0 := by
    intro h0
    exact hg ⟨0, by rw [h0, mul_zero]⟩
  have hpow_two (z : ZMod p) (hz : z ≠ 0) : (z ^ (p / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have hodd : Odd p := hp.out.odd_of_ne_two hp2
    have h2div : p / 2 * 2 = p - 1 := by
      obtain ⟨k, rfl⟩ := hodd
      omega
    rw [h2div]
    exact ZMod.pow_card_sub_one_eq_one hz
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle := Nat.le_of_dvd (by decide) hd
    have := hp.out.two_le
    omega
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have : (2 : ZMod p) = 0 := by linear_combination -h
    exact h2p this
  have hg_pow : g ^ (p / 2) = -1 := by
    have h1 := sq_eq_one_iff.mp (hpow_two g hg0)
    have hne1 : g ^ (p / 2) ≠ 1 := by
      intro heq
      exact hg ((ZMod.euler_criterion p hg0).mpr heq)
    exact h1.resolve_left hne1
  rw [sqCard_eq_euler hp2 (g * v), sqCard_eq_euler hp2 v]
  by_cases hv : v = 0
  · subst hv; simp
  · have hgv : g * v ≠ 0 := mul_ne_zero hg0 hv
    rw [if_neg hgv, if_neg hv, mul_pow, hg_pow]
    rcases sq_eq_one_iff.mp (hpow_two v hv) with hv1 | hvm1
    · rw [hv1, mul_one, if_neg hneg1_ne1, if_pos rfl]
    · rw [hvm1, neg_one_mul, neg_neg, if_pos rfl, if_neg hneg1_ne1]

private lemma curveCard_scale {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0) (a b : ZMod p) :
    curveCard p (u ^ 4 * a) (u ^ 6 * b) = curveCard p a b := by
  unfold curveCard
  congr 1
  refine Finset.card_bij (fun xy _ => ((u ^ 2)⁻¹ * xy.1, (u ^ 3)⁻¹ * xy.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
    have hu6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
    apply mul_left_cancel₀ hu6
    calc
      u ^ 6 * ((u ^ 3)⁻¹ * y) ^ 2 = y ^ 2 := by field_simp [hu]
      _ = x ^ 3 + u ^ 4 * a * x + u ^ 6 * b := hxy
      _ = u ^ 6 * (((u ^ 2)⁻¹ * x) ^ 3 + a * ((u ^ 2)⁻¹ * x) + b) := by field_simp [hu]
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hu)) h.1,
      mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 3 hu)) h.2⟩
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
    refine ⟨(u ^ 2 * x, u ^ 3 * y), ?_, ?_⟩
    · calc
        (u ^ 3 * y) ^ 2 = u ^ 6 * y ^ 2 := by ring
        _ = u ^ 6 * (x ^ 3 + a * x + b) := by rw [hxy]
        _ = (u ^ 2 * x) ^ 3 + u ^ 4 * a * (u ^ 2 * x) + u ^ 6 * b := by ring
    · simp only [Prod.mk.injEq]
      exact ⟨by field_simp [hu], by field_simp [hu]⟩

private lemma curveCard_twist {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {g : ZMod p} (hg : ¬ IsSquare g) (a b : ZMod p) :
    curveCard p (g ^ 2 * a) (g ^ 3 * b) + curveCard p a b = 2 * p + 2 := by
  have hg0 : g ≠ 0 := by
    intro h0; exact hg ⟨0, by rw [h0, mul_zero]⟩
  rw [curveCard_eq_sum, curveCard_eq_sum]
  have hreindex : (∑ x : ZMod p, sqCard p (x ^ 3 + g ^ 2 * a * x + g ^ 3 * b)) =
      ∑ x : ZMod p, sqCard p (g * (x ^ 3 + a * x + b)) := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ g hg0).symm _ _ fun x => ?_
    have h1 : x = g * (Equiv.mulLeft₀ g hg0).symm x := by
      simp [Equiv.mulLeft₀_symm_apply, mul_inv_cancel_left₀ hg0]
    set x' := (Equiv.mulLeft₀ g hg0).symm x
    rw [h1]
    have hpoly : (g * x') ^ 3 + g ^ 2 * a * (g * x') + g ^ 3 * b =
        g ^ 2 * (g * (x' ^ 3 + a * x' + b)) := by ring
    rw [hpoly, sqCard_mul_sq hg0]
  rw [hreindex]
  have hsum : (∑ x : ZMod p, sqCard p (g * (x ^ 3 + a * x + b))) +
      (∑ x : ZMod p, sqCard p (x ^ 3 + a * x + b)) = 2 * p := by
    rw [← Finset.sum_add_distrib]
    have : ∀ x : ZMod p, sqCard p (g * (x ^ 3 + a * x + b)) + sqCard p (x ^ 3 + a * x + b) = 2 :=
      fun x => sqCard_add_twist hp2 hg _
    simp only [this, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]
  omega

private def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p => 1 % p
  | fuel + 1, a, n, p =>
    if n = 0 then 1 % p
    else
      let h := modPowFuel fuel a (n / 2) p
      let sq := (h * h) % p
      if n % 2 = 0 then sq else (a * sq) % p

private def modPow (a n p : ℕ) : ℕ := modPowFuel 6 a n p

private lemma modPowFuel_eq : ∀ (fuel a n p : ℕ), n < 2 ^ fuel → modPowFuel fuel a n p = a ^ n % p
  | 0, a, n, p, h => by
    have hn : n = 0 := by simp at h; omega
    subst hn; simp [modPowFuel]
  | fuel + 1, a, n, p, h => by
    unfold modPowFuel
    by_cases h0 : n = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ fuel := by
        rw [pow_succ] at h; omega
      rw [modPowFuel_eq fuel a (n / 2) p hhalf]
      have hsq : (a ^ (n / 2) % p * (a ^ (n / 2) % p)) % p = a ^ (n / 2 + n / 2) % p := by
        rw [← Nat.mul_mod, ← pow_add]
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte, hsq]
        have h2 : n / 2 + n / 2 = n := by omega
        rw [h2]
      · simp only [hev, ↓reduceIte, hsq]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have h1 : n = (n / 2 + n / 2) + 1 := by omega
        conv_rhs => rw [h1, pow_succ, mul_comm]

private lemma modPow_eq (a n p : ℕ) (hn : n < 64) : modPow a n p = a ^ n % p :=
  modPowFuel_eq 6 a n p (by simpa using hn)

private def legendreCount (p v : ℕ) : ℕ :=
  if v % p = 0 then 1
  else if modPow (v % p) (p / 2) p = 1 then 2
  else 0

private lemma sqCard_eq_legendreCount {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp_lt : p < 128) (v : ℕ) :
    sqCard p (v : ZMod p) = legendreCount p v := by
  rw [sqCard_eq_euler hp2]
  unfold legendreCount
  have hv0 : ((v : ZMod p) = 0) ↔ v % p = 0 := by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  by_cases h0 : v % p = 0
  · rw [if_pos (hv0.mpr h0), if_pos h0]
  · rw [if_neg (mt hv0.mp h0), if_neg h0]
    have hpow : (((v : ZMod p) ^ (p / 2) = 1)) ↔ modPow (v % p) (p / 2) p = 1 := by
      rw [modPow_eq _ _ _ (by omega)]
      have hcast : ((v : ZMod p) ^ (p / 2)) = (((v % p) ^ (p / 2) % p : ℕ) : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_mod]
      rw [hcast]
      have h1 : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by simp
      rw [h1, ZMod.natCast_eq_natCast_iff']
      have h1lt : 1 % p = 1 := Nat.mod_eq_of_lt hp.out.one_lt
      rw [Nat.mod_mod, h1lt]
    by_cases h1 : modPow (v % p) (p / 2) p = 1
    · rw [if_pos (hpow.mpr h1), if_pos h1]
    · rw [if_neg (mt hpow.mp h1), if_neg h1]

private def rangeSumAux (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if len = 0 then 0 else f lo
  | fuel + 1, lo, len =>
    if len = 0 then 0
    else if len = 1 then f lo
    else
      let half := len / 2
      rangeSumAux f fuel lo half + rangeSumAux f fuel (lo + half) (len - half)

private lemma rangeSumAux_eq (f : ℕ → ℕ) :
    ∀ (fuel lo len : ℕ), len ≤ 2 ^ fuel →
      rangeSumAux f fuel lo len = ∑ i ∈ Finset.range len, f (lo + i)
  | 0, lo, len, h => by
    have h01 : len = 0 ∨ len = 1 := by simp at h; omega
    rcases h01 with rfl | rfl <;> simp [rangeSumAux]
  | fuel + 1, lo, len, h => by
    unfold rangeSumAux
    by_cases h0 : len = 0
    · subst h0; simp
    · by_cases h1 : len = 1
      · subst h1; simp
      · simp only [h0, h1, ↓reduceIte]
        have hhalf1 : len / 2 ≤ 2 ^ fuel := by rw [pow_succ] at h; omega
        have hhalf2 : len - len / 2 ≤ 2 ^ fuel := by rw [pow_succ] at h; omega
        rw [rangeSumAux_eq f fuel lo (len / 2) hhalf1,
          rangeSumAux_eq f fuel (lo + len / 2) (len - len / 2) hhalf2]
        have hlen : len = len / 2 + (len - len / 2) := by omega
        conv_rhs => rw [hlen, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_assoc]

private def curveCardNat (p t : ℕ) : ℕ :=
  1 + rangeSumAux (fun x => legendreCount p (x * x * x + t * x + t)) 7 0 p

private lemma curveCard_diag_eq_nat {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp_lt : p < 128) (t : ℕ) :
    curveCard p (t : ZMod p) (t : ZMod p) = curveCardNat p t := by
  rw [curveCard_eq_sum, curveCardNat, rangeSumAux_eq _ 7 0 p (by omega)]
  congr 1
  have h1 : (∑ x : ZMod p, sqCard p (x ^ 3 + (t : ZMod p) * x + (t : ZMod p))) =
      ∑ x ∈ Finset.range p, sqCard p ((x : ZMod p) ^ 3 + (t : ZMod p) * (x : ZMod p) + (t : ZMod p)) := by
    refine Finset.sum_bij (fun (x : ZMod p) _ => x.val) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
    · intro x₁ _ x₂ _ h; exact ZMod.val_injective p h
    · intro b hb; exact ⟨(b : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩
    · intro x _; simp only [ZMod.natCast_zmod_val]
  rw [h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [zero_add]
  rw [← sqCard_eq_legendreCount hp2 hp_lt]
  congr 1
  push_cast
  ring

private def badBoundNat (p : ℕ) : ℕ :=
  (2 * p - 1) + rangeSumAux (fun i =>
    let t := i + 1
    if (4 * t + 27) % p = 0 then p - 1
    else
      (if curveCardNat p t % 5 = 0 then (p - 1) / 2 else 0) +
      (if (2 * p + 2 - curveCardNat p t) % 5 = 0 then (p - 1) / 2 else 0)) 7 0 (p - 1)

private lemma badSet_card_le {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp_lt : p < 128)
    (g : ℕ) (hg0 : g % p ≠ 0) (hg : modPow (g % p) (p / 2) p ≠ 1) :
    (badSet p).card ≤ badBoundNat p := by
  have hp2 : p ≠ 2 := by omega
  have hg_ne0 : (g : ZMod p) ≠ 0 := by
    intro h0
    exact hg0 (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff g p).mp h0))
  have hg_nsq : ¬ IsSquare (g : ZMod p) := by
    rw [ZMod.euler_criterion p hg_ne0]
    intro h1
    apply hg
    rw [modPow_eq _ _ _ (by omega)]
    have hcast : ((g : ZMod p) ^ (p / 2)) = (((g % p) ^ (p / 2) % p : ℕ) : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_mod]
    rw [hcast] at h1
    have h1' : (((g % p) ^ (p / 2) % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h1
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ p).mp h1'
    rw [Nat.mod_mod, Nat.mod_eq_of_lt hp.out.one_lt] at hmod
    exact hmod
  -- Split badSet into (a = 0 or b = 0) and (a ≠ 0 and b ≠ 0)
  set S₀ : Finset (ZMod p × ZMod p) := Finset.univ.filter fun ab => ab.1 = 0 ∨ ab.2 = 0
  set S₁ : Finset (ZMod p × ZMod p) := (badSet p).filter fun ab => ab.1 ≠ 0 ∧ ab.2 ≠ 0
  have hsplit : (badSet p).card ≤ S₀.card + S₁.card := by
    have hsub : badSet p ⊆ S₀ ∪ S₁ := by
      intro ab hab
      by_cases h : ab.1 = 0 ∨ ab.2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · push Not at h
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hab, h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le S₀ S₁)
  have hS₀_card : S₀.card ≤ 2 * p - 1 := by
    have hsub : S₀ ⊆ ((Finset.univ : Finset (ZMod p)).image fun b => ((0 : ZMod p), b)) ∪
        ((Finset.univ : Finset (ZMod p)).image fun a => (a, (0 : ZMod p))) := by
      intro ⟨a, b⟩ h
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rcases h with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have h00 : ((0 : ZMod p), (0 : ZMod p)) ∈
        ((Finset.univ : Finset (ZMod p)).image fun b => ((0 : ZMod p), b)) ∩
        ((Finset.univ : Finset (ZMod p)).image fun a => (a, (0 : ZMod p))) := by
      simp
    have hcard_inter : 1 ≤ (((Finset.univ : Finset (ZMod p)).image fun b => ((0 : ZMod p), b)) ∩
        ((Finset.univ : Finset (ZMod p)).image fun a => (a, (0 : ZMod p)))).card :=
      Finset.card_pos.mpr ⟨_, h00⟩
    have hcu := Finset.card_union_add_card_inter
      ((Finset.univ : Finset (ZMod p)).image fun b => ((0 : ZMod p), b))
      ((Finset.univ : Finset (ZMod p)).image fun a => (a, (0 : ZMod p)))
    have hc1 : ((Finset.univ : Finset (ZMod p)).image fun b => ((0 : ZMod p), b)).card ≤ p :=
      (Finset.card_image_le).trans (by simp)
    have hc2 : ((Finset.univ : Finset (ZMod p)).image fun a => (a, (0 : ZMod p))).card ≤ p :=
      (Finset.card_image_le).trans (by simp)
    have hle := Finset.card_le_card hsub
    omega
  -- Partition S₁ by t = a^3 / b^2 ∈ (ZMod p) \ {0}, w = b / a ∈ (ZMod p) \ {0}
  set U : Finset (ZMod p) := Finset.univ.erase 0
  set sqU : Finset (ZMod p) := U.filter fun w => IsSquare w
  set nsqU : Finset (ZMod p) := U.filter fun w => ¬ IsSquare w
  have hU_card : U.card = p - 1 := by simp [U]
  have hsq_card : sqU.card = (p - 1) / 2 := by
    have hbij : sqU = U.image (fun u => u ^ 2) := by
      ext w
      simp only [sqU, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_image]
      constructor
      · rintro ⟨hw0, ⟨u, rfl⟩⟩
        refine ⟨u, ?_, sq u⟩
        intro hu0; rw [hu0, mul_zero] at hw0; exact hw0 rfl
      · rintro ⟨u, hu0, rfl⟩
        exact ⟨pow_ne_zero 2 hu0, ⟨u, sq u⟩⟩
    have h2to1 : 2 * sqU.card = U.card := by
      rw [hbij]
      have hfib : U.card = ∑ w ∈ U.image (fun u => u ^ 2), (U.filter fun u => u ^ 2 = w).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext u; simp only [U, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
            Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun hu => ⟨u ^ 2, ⟨u, hu, rfl⟩, hu, rfl⟩, fun ⟨_, _, hu, _⟩ => hu⟩
        · intro x _ y _ hxy
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hxy (h1.symm.trans h2)
      rw [hfib]
      have h2 : ∀ w ∈ U.image (fun u => u ^ 2), (U.filter fun u => u ^ 2 = w).card = 2 := by
        intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
        have h2p : (2 : ZMod p) ≠ 0 := by
          intro h0
          have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
          omega
        have hne : u ≠ -u := by
          intro heq
          have : 2 * u = 0 := by linear_combination heq
          exact hu0 ((mul_eq_zero.mp this).resolve_left h2p)
        have hset : (U.filter fun z => z ^ 2 = u ^ 2) = {u, -u} := by
          ext z
          simp only [U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_insert, Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
          constructor
          · exact fun h => h.2
          · rintro (rfl | rfl)
            · exact ⟨hu0, Or.inl rfl⟩
            · exact ⟨neg_ne_zero.mpr hu0, Or.inr rfl⟩
        rw [hset, Finset.card_pair hne]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hnsq_card : nsqU.card = (p - 1) / 2 := by
    have hsum : sqU.card + nsqU.card = U.card := card_filter_add_not U IsSquare
    have hodd : Odd p := hp.out.odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := hodd
    omega
  -- Map (a, b) ∈ S₁ to (w, t) = (b / a, a^3 / b^2) ∈ U ×ˢ U
  have hS₁_eq : S₁.card = ((U ×ˢ U).filter fun wt =>
      4 * (wt.1 ^ 2 * wt.2) ^ 3 + 27 * (wt.1 ^ 3 * wt.2) ^ 2 = 0 ∨
      5 ∣ curveCard p (wt.1 ^ 2 * wt.2) (wt.1 ^ 3 * wt.2)).card := by
    refine Finset.card_bij (fun ab _ => (ab.2 / ab.1, ab.1 ^ 3 / ab.2 ^ 2)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      simp only [S₁, badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      obtain ⟨hbad, ha, hb⟩ := hab
      have hw : b / a ≠ 0 := div_ne_zero hb ha
      have ht : a ^ 3 / b ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 2 hb)
      have hwa : (b / a) ^ 2 * (a ^ 3 / b ^ 2) = a := by field_simp [ha, hb]
      have hwb : (b / a) ^ 3 * (a ^ 3 / b ^ 2) = b := by field_simp [ha, hb]
      simp only [Finset.mem_filter, Finset.mem_product, U, Finset.mem_erase, Finset.mem_univ,
        and_true, hwa, hwb]
      exact ⟨⟨hw, ht⟩, hbad⟩
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [S₁, Finset.mem_filter] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      have ha₁ : a₁ = (b₁ / a₁) ^ 2 * (a₁ ^ 3 / b₁ ^ 2) := by field_simp [h₁.2.1, h₁.2.2]
      have hb₁ : b₁ = (b₁ / a₁) ^ 3 * (a₁ ^ 3 / b₁ ^ 2) := by field_simp [h₁.2.1, h₁.2.2]
      have ha₂ : a₂ = (b₂ / a₂) ^ 2 * (a₂ ^ 3 / b₂ ^ 2) := by field_simp [h₂.2.1, h₂.2.2]
      have hb₂ : b₂ = (b₂ / a₂) ^ 3 * (a₂ ^ 3 / b₂ ^ 2) := by field_simp [h₂.2.1, h₂.2.2]
      rw [Prod.mk.injEq]
      exact ⟨by rw [ha₁, ha₂, heq.1, heq.2], by rw [hb₁, hb₂, heq.1, heq.2]⟩
    · rintro ⟨w, t⟩ hwt
      simp only [Finset.mem_filter, Finset.mem_product, U, Finset.mem_erase, Finset.mem_univ,
        and_true] at hwt
      obtain ⟨⟨hw, ht⟩, hbad⟩ := hwt
      refine ⟨(w ^ 2 * t, w ^ 3 * t), ?_, ?_⟩
      · simp only [S₁, badSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hbad, mul_ne_zero (pow_ne_zero 2 hw) ht, mul_ne_zero (pow_ne_zero 3 hw) ht⟩
      · simp only [Prod.mk.injEq]
        exact ⟨by field_simp [hw, ht], by field_simp [hw, ht]⟩
  -- For each t ∈ U, bound the number of bad w ∈ U
  have hS₁_sum : S₁.card ≤ ∑ t ∈ U,
      if 4 * t + 27 = 0 then p - 1
      else (if 5 ∣ curveCard p t t then (p - 1) / 2 else 0) +
           (if 5 ∣ (2 * p + 2 - curveCard p t t) then (p - 1) / 2 else 0) := by
    rw [hS₁_eq, Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    rw [← Finset.card_filter]
    by_cases h4t : 4 * t + 27 = 0
    · rw [if_pos h4t]
      exact (Finset.card_filter_le _ _).trans (by rw [hU_card])
    · rw [if_neg h4t]
      have hsub : (U.filter fun w =>
          4 * (w ^ 2 * t) ^ 3 + 27 * (w ^ 3 * t) ^ 2 = 0 ∨
          5 ∣ curveCard p (w ^ 2 * t) (w ^ 3 * t)) ⊆
          (if 5 ∣ curveCard p t t then sqU else ∅) ∪
          (if 5 ∣ (2 * p + 2 - curveCard p t t) then nsqU else ∅) := by
        intro w hw
        simp only [Finset.mem_filter] at hw
        obtain ⟨hwU, hbad⟩ := hw
        have hw0 : w ≠ 0 := (Finset.mem_erase.mp hwU).1
        have hΔne : 4 * (w ^ 2 * t) ^ 3 + 27 * (w ^ 3 * t) ^ 2 ≠ 0 := by
          have : 4 * (w ^ 2 * t) ^ 3 + 27 * (w ^ 3 * t) ^ 2 = w ^ 6 * t ^ 2 * (4 * t + 27) := by ring
          rw [this]
          exact mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hw0) (pow_ne_zero 2 ht0)) h4t
        have h5div : 5 ∣ curveCard p (w ^ 2 * t) (w ^ 3 * t) := hbad.resolve_left hΔne
        by_cases hwsq : IsSquare w
        · obtain ⟨u, hu⟩ := hwsq
          have hu_sq : w = u ^ 2 := by rw [sq, ← hu]
          have hu0 : u ≠ 0 := by
            intro h0; rw [h0, zero_pow (by decide)] at hu_sq; exact hw0 hu_sq
          have hcc : curveCard p (w ^ 2 * t) (w ^ 3 * t) = curveCard p t t := by
            rw [hu_sq, show (u ^ 2) ^ 2 = u ^ 4 by ring, show (u ^ 2) ^ 3 = u ^ 6 by ring]
            exact curveCard_scale hu0 t t
          rw [hcc] at h5div
          rw [Finset.mem_union]
          left
          rw [if_pos h5div]
          exact Finset.mem_filter.mpr ⟨hwU, ⟨u, hu⟩⟩
        · have hgw_sq : IsSquare ((g : ZMod p)⁻¹ * w) := by
            have hgw0 : (g : ZMod p)⁻¹ * w ≠ 0 := mul_ne_zero (inv_ne_zero hg_ne0) hw0
            rw [ZMod.euler_criterion p hgw0]
            have hpow_two (z : ZMod p) (hz : z ≠ 0) : (z ^ (p / 2)) ^ 2 = 1 := by
              rw [← pow_mul]
              have hodd : Odd p := hp.out.odd_of_ne_two hp2
              have h2div : p / 2 * 2 = p - 1 := by obtain ⟨k, rfl⟩ := hodd; omega
              rw [h2div]
              exact ZMod.pow_card_sub_one_eq_one hz
            have hg_pow : (g : ZMod p) ^ (p / 2) = -1 :=
              (sq_eq_one_iff.mp (hpow_two (g : ZMod p) hg_ne0)).resolve_left
                (by intro h1; exact hg_nsq ((ZMod.euler_criterion p hg_ne0).mpr h1))
            have hw_pow : w ^ (p / 2) = -1 :=
              (sq_eq_one_iff.mp (hpow_two w hw0)).resolve_left
                (by intro h1; exact hwsq ((ZMod.euler_criterion p hw0).mpr h1))
            rw [mul_pow, inv_pow, hg_pow, hw_pow]
            simp
          obtain ⟨u, hu⟩ := hgw_sq
          have hw_eq : w = (g : ZMod p) * u ^ 2 := by
            have : (g : ZMod p)⁻¹ * w = u ^ 2 := by rw [sq, ← hu]
            rw [← this, mul_inv_cancel_left₀ hg_ne0]
          have hu0 : u ≠ 0 := by
            intro h0; rw [h0, zero_pow (by decide), mul_zero] at hw_eq; exact hw0 hw_eq
          have hcc : curveCard p (w ^ 2 * t) (w ^ 3 * t) = 2 * p + 2 - curveCard p t t := by
            have h1 : curveCard p (w ^ 2 * t) (w ^ 3 * t) =
                curveCard p ((g : ZMod p) ^ 2 * t) ((g : ZMod p) ^ 3 * t) := by
              rw [hw_eq, show ((g : ZMod p) * u ^ 2) ^ 2 * t = u ^ 4 * ((g : ZMod p) ^ 2 * t) by ring,
                show ((g : ZMod p) * u ^ 2) ^ 3 * t = u ^ 6 * ((g : ZMod p) ^ 3 * t) by ring]
              exact curveCard_scale hu0 _ _
            have htw := curveCard_twist hp2 hg_nsq t t
            omega
          rw [hcc] at h5div
          rw [Finset.mem_union]
          right
          rw [if_pos h5div]
          exact Finset.mem_filter.mpr ⟨hwU, hwsq⟩
      calc
        (U.filter _).card ≤ ((if 5 ∣ curveCard p t t then sqU else ∅) ∪
            (if 5 ∣ (2 * p + 2 - curveCard p t t) then nsqU else ∅)).card := Finset.card_le_card hsub
        _ ≤ (if 5 ∣ curveCard p t t then sqU else ∅).card +
            (if 5 ∣ (2 * p + 2 - curveCard p t t) then nsqU else ∅).card := Finset.card_union_le _ _
        _ = (if 5 ∣ curveCard p t t then (p - 1) / 2 else 0) +
            (if 5 ∣ (2 * p + 2 - curveCard p t t) then (p - 1) / 2 else 0) := by
          split_ifs <;> simp [hsq_card, hnsq_card]
  -- Match the sum over U to badBoundNat
  have hsum_eq : (∑ t ∈ U,
      if 4 * t + 27 = 0 then p - 1
      else (if 5 ∣ curveCard p t t then (p - 1) / 2 else 0) +
           (if 5 ∣ (2 * p + 2 - curveCard p t t) then (p - 1) / 2 else 0)) =
      rangeSumAux (fun i =>
        let t := i + 1
        if (4 * t + 27) % p = 0 then p - 1
        else
          (if curveCardNat p t % 5 = 0 then (p - 1) / 2 else 0) +
          (if (2 * p + 2 - curveCardNat p t) % 5 = 0 then (p - 1) / 2 else 0)) 7 0 (p - 1) := by
    have hbij : (∑ t ∈ U,
        if 4 * t + 27 = 0 then p - 1
        else (if 5 ∣ curveCard p t t then (p - 1) / 2 else 0) +
             (if 5 ∣ (2 * p + 2 - curveCard p t t) then (p - 1) / 2 else 0)) =
        ∑ i ∈ Finset.range (p - 1),
          if (4 * (i + 1) + 27) % p = 0 then p - 1
          else (if curveCardNat p (i + 1) % 5 = 0 then (p - 1) / 2 else 0) +
               (if (2 * p + 2 - curveCardNat p (i + 1)) % 5 = 0 then (p - 1) / 2 else 0) := by
      refine Finset.sum_bij (fun (t : ZMod p) _ => t.val - 1) ?_ ?_ ?_ ?_
      · intro t ht
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
        have hpos : 0 < t.val := Nat.pos_of_ne_zero (fun h => ht0 ((ZMod.val_eq_zero t).mp h))
        have hlt : t.val < p := ZMod.val_lt t
        exact Finset.mem_range.mpr (by omega)
      · intro t₁ ht₁ t₂ ht₂ h
        have h1 : 0 < t₁.val :=
          Nat.pos_of_ne_zero (fun hz => (Finset.mem_erase.mp ht₁).1 ((ZMod.val_eq_zero t₁).mp hz))
        have h2 : 0 < t₂.val :=
          Nat.pos_of_ne_zero (fun hz => (Finset.mem_erase.mp ht₂).1 ((ZMod.val_eq_zero t₂).mp hz))
        exact ZMod.val_injective p (by omega)
      · intro i hi
        have hilt : i < p - 1 := Finset.mem_range.mp hi
        refine ⟨((i + 1 : ℕ) : ZMod p), ?_, ?_⟩
        · rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h0
          have hd := (ZMod.natCast_eq_zero_iff (i + 1) p).mp h0
          have hle := Nat.le_of_dvd (by omega) hd
          omega
        · rw [ZMod.val_natCast_of_lt (by omega)]; omega
      · intro t ht
        have hpos : 0 < t.val :=
          Nat.pos_of_ne_zero (fun hz => (Finset.mem_erase.mp ht).1 ((ZMod.val_eq_zero t).mp hz))
        have hval : t.val - 1 + 1 = t.val := by omega
        have ht_cast : ((t.val : ℕ) : ZMod p) = t := ZMod.natCast_zmod_val t
        rw [hval]
        have h4iff : (4 * t + 27 = 0) ↔ (4 * t.val + 27) % p = 0 := by
          conv_lhs => rw [← ht_cast]
          have : (4 * (t.val : ZMod p) + 27) = ((4 * t.val + 27 : ℕ) : ZMod p) := by push_cast; ring
          rw [this, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
        have hcc : curveCard p t t = curveCardNat p t.val := by
          conv_lhs => rw [← ht_cast]
          exact curveCard_diag_eq_nat hp2 hp_lt t.val
        simp only [hcc, Nat.dvd_iff_mod_eq_zero, h4iff]
    rw [hbij, rangeSumAux_eq _ 7 0 (p - 1) (by omega)]
    simp only [zero_add]
  unfold badBoundNat
  omega

end FiniteFieldCount

section CRTAndBox

open scoped Classical

private lemma coprime_prod_of_forall {p : ℕ} {L : List ℕ} (h : ∀ q ∈ L, p.Coprime q) :
    p.Coprime L.prod := by
  induction L with
  | nil => simp
  | cons q t ih =>
    rw [List.prod_cons]
    exact (h q (List.mem_cons_self ..)).mul_right (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

private noncomputable def badList (L : List ℕ) [NeZero L.prod] : Finset (ZMod L.prod × ZMod L.prod) :=
  Finset.univ.filter fun ab =>
    ∀ p (hp : p ∈ L),
      have : NeZero p := ⟨fun h0 => NeZero.ne L.prod (by
        have hd := List.dvd_prod hp; rw [h0] at hd; exact zero_dvd_iff.mp hd)⟩
      (ZMod.castHom (List.dvd_prod hp) (ZMod p) ab.1,
       ZMod.castHom (List.dvd_prod hp) (ZMod p) ab.2) ∈ badSet p

private lemma card_badList_le : ∀ (L : List ℕ) [NeZero L.prod], L.Pairwise Nat.Coprime →
    (∀ p ∈ L, 0 < p) → ∀ (u : ℕ → ℕ),
    (∀ p ∈ L, ∀ [NeZero p], (badSet p).card ≤ u p) →
    (badList L).card ≤ (L.map u).prod
  | [], _, _, _, u, _ => by
    simp only [List.prod_nil, List.map_nil]
    have : (badList []).card ≤ (Finset.univ : Finset (ZMod 1 × ZMod 1)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simpa using this
  | p :: L, _, hcop, hpos, u, hu => by
    rw [List.pairwise_cons] at hcop
    have hp_cop : p.Coprime L.prod := coprime_prod_of_forall hcop.1
    have hp_pos : 0 < p := hpos p (List.mem_cons_self ..)
    have hL_pos : ∀ q ∈ L, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    have hL_prod_pos : 0 < L.prod := List.prod_pos hL_pos
    have : NeZero p := ⟨hp_pos.ne'⟩
    have : NeZero L.prod := ⟨hL_prod_pos.ne'⟩
    have : NeZero (p * L.prod) := ⟨(mul_pos hp_pos hL_prod_pos).ne'⟩
    let e := ZMod.chineseRemainder hp_cop
    let f : ZMod (p :: L).prod × ZMod (p :: L).prod →
        (ZMod p × ZMod p) × (ZMod L.prod × ZMod L.prod) := fun ab =>
      (((e ab.1).1, (e ab.2).1), ((e ab.1).2, (e ab.2).2))
    have hf_inj : Function.Injective f := by
      intro ab₁ ab₂ h
      simp only [f, Prod.mk.injEq] at h
      have h1 : e ab₁.1 = e ab₂.1 := Prod.ext h.1.1 h.2.1
      have h2 : e ab₁.2 = e ab₂.2 := Prod.ext h.1.2 h.2.2
      exact Prod.ext (e.injective h1) (e.injective h2)
    have he1 : ∀ x : ZMod (p :: L).prod,
        (e x).1 = ZMod.castHom (List.dvd_prod (List.mem_cons_self ..)) (ZMod p) x := by
      intro x
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ZMod (p :: L).prod) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
      change ((RingHom.fst (ZMod p) (ZMod L.prod)).comp e.toRingHom) (k : ZMod (p * L.prod)) =
        ZMod.castHom (List.dvd_prod (List.mem_cons_self ..)) (ZMod p) (k : ZMod (p :: L).prod)
      rw [map_natCast, map_natCast]
    have hcomp : ∀ (q : ℕ) (hq : q ∈ L) (x : ZMod (p :: L).prod),
        ZMod.castHom (List.dvd_prod hq) (ZMod q) (e x).2 =
        ZMod.castHom (List.dvd_prod (List.mem_cons_of_mem p hq)) (ZMod q) x := by
      intro q hq x
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ZMod (p :: L).prod) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
      have h2 : (e (k : ZMod (p * L.prod))).2 = (k : ZMod L.prod) := by
        change ((RingHom.snd (ZMod p) (ZMod L.prod)).comp e.toRingHom) (k : ZMod (p * L.prod)) = _
        exact map_natCast _ k
      change ZMod.castHom (List.dvd_prod hq) (ZMod q) (e (k : ZMod (p * L.prod))).2 =
        ZMod.castHom (List.dvd_prod (List.mem_cons_of_mem p hq)) (ZMod q) (k : ZMod (p :: L).prod)
      rw [h2, map_natCast, map_natCast]
    have hmaps : ∀ ab ∈ badList (p :: L), f ab ∈ badSet p ×ˢ badList L := by
      intro ab hab
      simp only [badList, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · have h1 := hab p (List.mem_cons_self ..)
        simpa only [f, he1] using h1
      · simp only [badList, Finset.mem_filter, Finset.mem_univ, true_and]
        intro q hq
        have h1 := hab q (List.mem_cons_of_mem _ hq)
        simpa only [f, hcomp q hq] using h1
    have hcard : (badList (p :: L)).card ≤ (badSet p ×ˢ badList L).card :=
      Finset.card_le_card_of_injOn f hmaps (fun _ _ _ _ h => hf_inj h)
    rw [Finset.card_product] at hcard
    conv_rhs => rw [List.map_cons, List.prod_cons]
    exact hcard.trans (Nat.mul_le_mul (hu p (List.mem_cons_self ..))
      (card_badList_le L hcop.2 hL_pos u fun q hq => hu q (List.mem_cons_of_mem _ hq)))

private lemma card_Icc_mod_le {M : ℕ} (hM : 0 < M) (X : ℕ) (r : ZMod M) :
    ((Finset.Icc (-(X : ℤ)) (X : ℤ)).filter fun (a : ℤ) => (a : ZMod M) = r).card ≤
      (2 * X + 1) / M + 1 := by
  let g : ℤ → ℕ := fun a => (a + (X : ℤ)).toNat / M
  have hmaps : ∀ a ∈ (Finset.Icc (-(X : ℤ)) (X : ℤ)).filter (fun (a : ℤ) => (a : ZMod M) = r),
      g a ∈ Finset.range ((2 * X + 1) / M + 1) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Finset.mem_range]
    have hle : (a + (X : ℤ)).toNat ≤ 2 * X := by omega
    have hdiv : (a + (X : ℤ)).toNat / M ≤ (2 * X + 1) / M :=
      Nat.div_le_div_right (by omega)
    dsimp only [g]
    omega
  have hinj : Set.InjOn g ↑((Finset.Icc (-(X : ℤ)) (X : ℤ)).filter fun (a : ℤ) => (a : ZMod M) = r) := by
    intro a₁ ha₁ a₂ ha₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
    have hmod_z : ((a₁ - a₂ : ℤ) : ZMod M) = 0 := by
      push_cast; rw [ha₁.2, ha₂.2, sub_self]
    have hdvd : (M : ℤ) ∣ (a₁ - a₂) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hmod_z
    set n₁ := (a₁ + (X : ℤ)).toNat
    set n₂ := (a₂ + (X : ℤ)).toNat
    have hn₁ : (n₁ : ℤ) = a₁ + (X : ℤ) := Int.toNat_of_nonneg (by omega)
    have hn₂ : (n₂ : ℤ) = a₂ + (X : ℤ) := Int.toNat_of_nonneg (by omega)
    have hsub : (n₁ : ℤ) - (n₂ : ℤ) = a₁ - a₂ := by omega
    have hdvd' : (M : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := hsub.symm ▸ hdvd
    have hmod_eq : n₁ % M = n₂ % M := by
      have h1 : (n₁ : ZMod M) = (n₂ : ZMod M) := by
        have h0 : (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ZMod M) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hdvd'
        push_cast at h0
        exact sub_eq_zero.mp h0
      exact (ZMod.natCast_eq_natCast_iff' n₁ n₂ M).mp h1
    have hdiv_eq : n₁ / M = n₂ / M := hEq
    have hn_eq : n₁ = n₂ := by
      rw [← Nat.div_add_mod n₁ M, ← Nat.div_add_mod n₂ M, hdiv_eq, hmod_eq]
    omega
  exact (Finset.card_le_card_of_injOn g hmaps hinj).trans (by rw [Finset.card_range])

private lemma card_box_bad_le {M : ℕ} (hM : 0 < M) (X Y : ℕ)
    (B : Finset (ZMod M × ZMod M)) :
    (((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ Finset.Icc (-(Y : ℤ)) (Y : ℤ)).filter fun ab =>
      ((ab.1 : ZMod M), (ab.2 : ZMod M)) ∈ B).card ≤
      B.card * (((2 * X + 1) / M + 1) * ((2 * Y + 1) / M + 1)) := by
  have : NeZero M := ⟨hM.ne'⟩
  set Box := Finset.Icc (-(X : ℤ)) (X : ℤ) ×ˢ Finset.Icc (-(Y : ℤ)) (Y : ℤ)
  have hsub : (Box.filter fun ab => ((ab.1 : ZMod M), (ab.2 : ZMod M)) ∈ B) ⊆
      B.biUnion fun r =>
        ((Finset.Icc (-(X : ℤ)) (X : ℤ)).filter fun (a : ℤ) => (a : ZMod M) = r.1) ×ˢ
        ((Finset.Icc (-(Y : ℤ)) (Y : ℤ)).filter fun (b : ℤ) => (b : ZMod M) = r.2) := by
    intro ⟨a, b⟩ hab
    simp only [Box, Finset.mem_filter, Finset.mem_product] at hab
    exact Finset.mem_biUnion.mpr ⟨((a : ZMod M), (b : ZMod M)), hab.2,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hab.1.1, rfl⟩,
        Finset.mem_filter.mpr ⟨hab.1.2, rfl⟩⟩⟩
  calc
    (Box.filter _).card ≤ (B.biUnion _).card := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ B, (((Finset.Icc (-(X : ℤ)) (X : ℤ)).filter fun (a : ℤ) => (a : ZMod M) = r.1) ×ˢ
        ((Finset.Icc (-(Y : ℤ)) (Y : ℤ)).filter fun (b : ℤ) => (b : ZMod M) = r.2)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ B, (((2 * X + 1) / M + 1) * ((2 * Y + 1) / M + 1)) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul (card_Icc_mod_le hM X r.1) (card_Icc_mod_le hM Y r.2)
    _ = B.card * (((2 * X + 1) / M + 1) * ((2 * Y + 1) / M + 1)) := by
      rw [Finset.sum_const, smul_eq_mul]

private def primePairs : List (ℕ × ℕ) :=
  [(7, 3), (11, 2), (13, 2), (17, 3), (19, 2), (23, 5), (29, 2),
   (31, 3), (37, 2), (41, 3), (43, 2), (47, 5), (53, 2), (59, 2)]

private def primeList : List ℕ := primePairs.map Prod.fst

private lemma badBound_7 : badBoundNat 7 = 28 := by decide
private lemma badBound_11 : badBoundNat 11 = 51 := by decide
private lemma badBound_13 : badBoundNat 13 = 67 := by decide
private lemma badBound_17 : badBoundNat 17 = 105 := by decide
private lemma badBound_19 : badBoundNat 19 = 109 := by decide
private lemma badBound_23 : badBoundNat 23 = 188 := by decide
private lemma badBound_29 : badBoundNat 29 = 225 := by decide
private lemma badBound_31 : badBoundNat 31 = 271 := by decide
private lemma badBound_37 : badBoundNat 37 = 415 := by decide
private lemma badBound_41 : badBoundNat 41 = 441 := by decide
private lemma badBound_43 : badBoundNat 43 = 568 := by decide
private lemma badBound_47 : badBoundNat 47 = 668 := by decide
private lemma badBound_53 : badBoundNat 53 = 807 := by decide
private lemma badBound_59 : badBoundNat 59 = 871 := by decide

private lemma primePairs_ok :
    ∀ pg ∈ primePairs, pg.1.Prime ∧ 7 ≤ pg.1 ∧ pg.1 < 128 ∧ pg.2 % pg.1 ≠ 0 ∧
      modPow (pg.2 % pg.1) (pg.1 / 2) pg.1 ≠ 1 := by
  decide

private lemma primeList_coprime : primeList.Pairwise Nat.Coprime := by
  decide

private lemma primeList_bound_ineq :
    4 * 1000000 * (primeList.map badBoundNat).prod ≤ primeList.prod * primeList.prod := by
  have hmap : primeList.map badBoundNat =
      [28, 51, 67, 105, 109, 188, 225, 271, 415, 441, 568, 668, 807, 871] := by
    simp [primeList, primePairs, badBound_7, badBound_11, badBound_13, badBound_17,
      badBound_19, badBound_23, badBound_29, badBound_31, badBound_37, badBound_41,
      badBound_43, badBound_47, badBound_53, badBound_59]
  rw [hmap]
  decide

end CRTAndBox

section HeightLowerBound

open scoped Classical

private lemma sum_inv_telescoping (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 (n + 1), (1 : ℚ) / ((k : ℚ) * ((k : ℚ) - 1)) = 1 - 1 / ((n + 1 : ℕ) : ℚ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have h1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast at h1 h2 ⊢
    rw [show (m : ℚ) + 2 - 1 = (m : ℚ) + 1 by ring]
    field_simp [h1, h2]
    ring

private lemma card_pos_multiples_le (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter fun a => d ∣ a).card ≤ N / d := by
  have hsub : ((Finset.Icc 1 N).filter fun a => d ∣ a) ⊆
      (Finset.Icc 1 (N / d)).image (fun k => d * k) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    obtain ⟨k, rfl⟩ := ha.2
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hk0
      have : k = 0 := by omega
      subst this; omega
    · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact ha.1.2)
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))

private lemma card_reduced_first_quadrant (X Y : ℕ) (hX : 2 ≤ X) :
    255 * (X * Y) ≤
      256 * (((Finset.Icc 1 X ×ˢ Finset.Icc 1 Y).filter fun ab =>
        ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ ab.1 ∧ p ^ 6 ∣ ab.2)).card) := by
  set Q := Finset.Icc 1 X ×ˢ Finset.Icc 1 Y
  set BadQ := Q.filter fun ab => ∃ p : ℕ, p.Prime ∧ p ^ 4 ∣ ab.1 ∧ p ^ 6 ∣ ab.2
  have htot : (Q.filter fun ab => ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ ab.1 ∧ p ^ 6 ∣ ab.2)).card +
      BadQ.card = X * Y := by
    have h1 : (Q.filter fun ab => ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ ab.1 ∧ p ^ 6 ∣ ab.2)).card +
        (Q.filter fun ab => ¬ ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ ab.1 ∧ p ^ 6 ∣ ab.2)).card = Q.card :=
      card_filter_add_not Q _
    have h2 : (Q.filter fun ab => ¬ ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ ab.1 ∧ p ^ 6 ∣ ab.2)) = BadQ := by
      ext ab; simp [BadQ]
    rw [h2] at h1
    simpa [Q] using h1
  have hBad_sub : BadQ ⊆ (Finset.Icc 2 X).biUnion fun p =>
      ((Finset.Icc 1 X).filter fun a => p ^ 4 ∣ a) ×ˢ
      ((Finset.Icc 1 Y).filter fun b => p ^ 6 ∣ b) := by
    intro ⟨a, b⟩ hab
    simp only [BadQ, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
    obtain ⟨⟨⟨ha1, haX⟩, ⟨hb1, hbY⟩⟩, p, hp, hpa, hpb⟩ := hab
    have hp4_le : p ^ 4 ≤ a := Nat.le_of_dvd (by omega) hpa
    have hp_le : p ≤ X := by
      have : p ≤ p ^ 4 := Nat.le_self_pow (by decide) p
      omega
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haX⟩, hpa⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hbY⟩, hpb⟩⟩⟩
  have hBad_le : (BadQ.card : ℚ) ≤ (X * Y : ℚ) / 256 := by
    have h1 : BadQ.card ≤ ∑ p ∈ Finset.Icc 2 X, (X / p ^ 4) * (Y / p ^ 6) := by
      calc
        BadQ.card ≤ ((Finset.Icc 2 X).biUnion _).card := Finset.card_le_card hBad_sub
        _ ≤ ∑ p ∈ Finset.Icc 2 X, (((Finset.Icc 1 X).filter fun a => p ^ 4 ∣ a) ×ˢ
            ((Finset.Icc 1 Y).filter fun b => p ^ 6 ∣ b)).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ Finset.Icc 2 X, (X / p ^ 4) * (Y / p ^ 6) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
          rw [Finset.card_product]
          exact Nat.mul_le_mul (card_pos_multiples_le X (p ^ 4) (by positivity))
            (card_pos_multiples_le Y (p ^ 6) (by positivity))
    have h2 : (BadQ.card : ℚ) ≤ ∑ p ∈ Finset.Icc 2 X, ((X : ℚ) / (p : ℚ) ^ 4) * ((Y : ℚ) / (p : ℚ) ^ 6) := by
      calc
        (BadQ.card : ℚ) ≤ ((∑ p ∈ Finset.Icc 2 X, (X / p ^ 4) * (Y / p ^ 6) : ℕ) : ℚ) :=
          Nat.cast_le.mpr h1
        _ = ∑ p ∈ Finset.Icc 2 X, ((X / p ^ 4 : ℕ) : ℚ) * ((Y / p ^ 6 : ℕ) : ℚ) := by push_cast; rfl
        _ ≤ ∑ p ∈ Finset.Icc 2 X, ((X : ℚ) / (p : ℚ) ^ 4) * ((Y : ℚ) / (p : ℚ) ^ 6) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp0 : (0 : ℚ) ≤ (X / p ^ 4 : ℕ) := by positivity
          have hpY : (0 : ℚ) ≤ (Y : ℚ) / (p : ℚ) ^ 6 := by positivity
          exact mul_le_mul (by exact_mod_cast Nat.cast_div_le (m := X) (n := p ^ 4))
            (by exact_mod_cast Nat.cast_div_le (m := Y) (n := p ^ 6)) (by positivity) (by positivity)
    have h3 : (∑ p ∈ Finset.Icc 2 X, ((X : ℚ) / (p : ℚ) ^ 4) * ((Y : ℚ) / (p : ℚ) ^ 6)) ≤
        ((X * Y : ℚ) / 256) * ∑ p ∈ Finset.Icc 2 X, (1 : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
      have hp_q : (2 : ℚ) ≤ (p : ℚ) := Nat.cast_le.mpr hp2
      have hden_pos : (0 : ℚ) < (p : ℚ) * ((p : ℚ) - 1) := by nlinarith
      have hpow_ge : (256 : ℚ) * ((p : ℚ) * ((p : ℚ) - 1)) ≤ (p : ℚ) ^ 10 := by
        have h8 : (256 : ℚ) ≤ (p : ℚ) ^ 8 := by
          have : (2 : ℚ) ^ 8 ≤ (p : ℚ) ^ 8 := pow_le_pow_left₀ (by norm_num) hp_q 8
          linarith [show (2 : ℚ) ^ 8 = 256 by norm_num]
        have h2 : (p : ℚ) * ((p : ℚ) - 1) ≤ (p : ℚ) ^ 2 := by nlinarith
        calc
          (256 : ℚ) * ((p : ℚ) * ((p : ℚ) - 1)) ≤ (p : ℚ) ^ 8 * (p : ℚ) ^ 2 :=
            mul_le_mul h8 h2 (by positivity) (by positivity)
          _ = (p : ℚ) ^ 10 := by ring
      have hinv : (1 : ℚ) / (p : ℚ) ^ 10 ≤ (1 : ℚ) / ((256 : ℚ) * ((p : ℚ) * ((p : ℚ) - 1))) :=
        one_div_le_one_div_of_le (by positivity) hpow_ge
      have hrew1 : ((X : ℚ) / (p : ℚ) ^ 4) * ((Y : ℚ) / (p : ℚ) ^ 6) =
          (X * Y : ℚ) * ((1 : ℚ) / (p : ℚ) ^ 10) := by ring
      have hrew2 : (X * Y : ℚ) / 256 * ((1 : ℚ) / ((p : ℚ) * ((p : ℚ) - 1))) =
          (X * Y : ℚ) * ((1 : ℚ) / ((256 : ℚ) * ((p : ℚ) * ((p : ℚ) - 1)))) := by
        field_simp [hden_pos.ne']
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have htel : ∑ p ∈ Finset.Icc 2 X, (1 : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) ≤ 1 := by
      have hX1 : X = (X - 1) + 1 := by omega
      conv_lhs => rw [hX1]
      rw [sum_inv_telescoping (X - 1)]
      have : (0 : ℚ) ≤ 1 / (((X - 1) + 1 : ℕ) : ℚ) := by positivity
      linarith
    calc
      (BadQ.card : ℚ) ≤ ((X * Y : ℚ) / 256) * ∑ p ∈ Finset.Icc 2 X, (1 : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) :=
        h2.trans h3
      _ ≤ ((X * Y : ℚ) / 256) * 1 := mul_le_mul_of_nonneg_left htel (by positivity)
      _ = (X * Y : ℚ) / 256 := mul_one _
  have hBad_nat : 256 * BadQ.card ≤ X * Y := by
    have hq : (256 : ℚ) * (BadQ.card : ℚ) ≤ (X * Y : ℚ) := by linarith
    exact_mod_cast hq
  omega

private lemma card_heightLE_ge (H X Y : ℕ) (hX : 4 * X ^ 3 ≤ H) (hY : 27 * Y ^ 2 ≤ H)
    (hX2 : 2 ≤ X) (U : Finset RatEllipticCurve) (hU : (U : Set RatEllipticCurve) = heightLE H) :
    255 * (X * Y) ≤ 128 * U.card := by
  set GoodQ : Finset (ℕ × ℕ) := (Finset.Icc 1 X ×ˢ Finset.Icc 1 Y).filter fun ab =>
    ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ ab.1 ∧ p ^ 6 ∣ ab.2)
  have hGood := card_reduced_first_quadrant X Y hX2
  -- Map (a, b, sgn : Bool) ∈ GoodQ ×ˢ {false, true} injectively into U
  have hmk : ∀ (ab : ℕ × ℕ) (hab : ab ∈ GoodQ) (s : Bool),
      ∃ E : RatEllipticCurve, E.A = (ab.1 : ℤ) ∧ E.B = (if s then (ab.2 : ℤ) else -(ab.2 : ℤ)) ∧ E ∈ U := by
    intro ⟨a, b⟩ hab s
    simp only [GoodQ, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
    obtain ⟨⟨⟨ha1, haX⟩, ⟨hb1, hbY⟩⟩, hred⟩ := hab
    let Bz : ℤ := if s then (b : ℤ) else -(b : ℤ)
    have hBz_abs : Bz.natAbs = b := by
      cases s <;> simp [Bz]
    have hBz_sq : Bz ^ 2 = (b : ℤ) ^ 2 := by
      cases s <;> simp [Bz]
    have hred' : ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ (a : ℤ) ∧ (p ^ 6 : ℤ) ∣ Bz) := by
      intro p hp ⟨h1, h2⟩
      apply hred p hp
      refine ⟨Int.natCast_dvd_natCast.mp (by simpa using h1), ?_⟩
      have h2' : (p ^ 6 : ℕ) ∣ Bz.natAbs := by
        have := Int.natCast_dvd.mp (by simpa using h2 : ((p ^ 6 : ℕ) : ℤ) ∣ Bz)
        exact this
      rwa [hBz_abs] at h2'
    have hΔ : 4 * (a : ℤ) ^ 3 + 27 * Bz ^ 2 ≠ 0 := by
      rw [hBz_sq]
      have ha0 : (0 : ℤ) < (a : ℤ) := by omega
      have hb0 : (0 : ℤ) < (b : ℤ) := by omega
      positivity
    let E : RatEllipticCurve := ⟨(a : ℤ), Bz, hred', hΔ⟩
    have hE_mem : E ∈ U := by
      rw [← Finset.mem_coe, hU]
      show E.naiveHeight ≤ H
      unfold naiveHeight
      simp only [E, Int.natAbs_natCast, hBz_abs]
      refine max_le ?_ ?_
      · exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left haX 3)).trans hX
      · exact (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hbY 2)).trans hY
    exact ⟨E, rfl, rfl, hE_mem⟩
  -- Build injection from GoodQ ×ˢ (univ : Finset Bool) into U
  have hinj : (GoodQ ×ˢ (Finset.univ : Finset Bool)).card ≤ U.card := by
    let f : (ℕ × ℕ) × Bool → RatEllipticCurve := fun x =>
      if hx : x.1 ∈ GoodQ then (hmk x.1 hx x.2).choose else
        ⟨1, 1, fun p hp ⟨h1, _⟩ => by
          have : p ^ 4 ≤ 1 := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp (by simpa using h1))
          have := hp.two_le
          have : 2 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left this 4
          omega, by decide⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro ⟨ab, s⟩ h
      simp only [Finset.mem_coe, Finset.mem_product] at h
      simp only [Finset.mem_coe, f, dif_pos h.1]
      exact (hmk ab h.1 s).choose_spec.2.2
    · intro ⟨⟨a₁, b₁⟩, s₁⟩ h₁ ⟨⟨a₂, b₂⟩, s₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
      simp only [f, dif_pos h₁.1, dif_pos h₂.1] at heq
      have hA₁ := (hmk (a₁, b₁) h₁.1 s₁).choose_spec.1
      have hB₁ := (hmk (a₁, b₁) h₁.1 s₁).choose_spec.2.1
      have hA₂ := (hmk (a₂, b₂) h₂.1 s₂).choose_spec.1
      have hB₂ := (hmk (a₂, b₂) h₂.1 s₂).choose_spec.2.1
      have hAeq : (a₁ : ℤ) = (a₂ : ℤ) := by rw [← hA₁, heq, hA₂]
      have hBeq : (if s₁ then (b₁ : ℤ) else -(b₁ : ℤ)) = (if s₂ then (b₂ : ℤ) else -(b₂ : ℤ)) := by
        rw [← hB₁, heq, hB₂]
      have hb₁_pos : 1 ≤ b₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁.1).1).2).1
      have hb₂_pos : 1 ≤ b₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂.1).1).2).1
      have ha_eq : a₁ = a₂ := by omega
      have hbs : b₁ = b₂ ∧ s₁ = s₂ := by
        cases s₁ <;> cases s₂ <;> simp at hBeq
        · exact ⟨by omega, rfl⟩
        · omega
        · omega
        · exact ⟨by omega, rfl⟩
      rw [Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨⟨ha_eq, hbs.1⟩, hbs.2⟩
  rw [Finset.card_product] at hinj
  simp only [Finset.card_univ, Fintype.card_bool] at hinj
  change 255 * (X * Y) ≤ 256 * GoodQ.card at hGood
  omega

end HeightLowerBound

end OMA.EllipticCurveRankH4

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R1_H1_R1.H4 := by
  classical
  open OMA.EllipticCurveRankH4 EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter Finset in
  unfold OMA.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R1_H1_R1.H4
  set M : ℕ := primeList.prod
  have hM_pos : 0 < M := List.prod_pos fun p hp => by
    obtain ⟨pg, hpg, rfl⟩ := List.mem_map.mp hp
    exact (primePairs_ok pg hpg).1.pos
  have : NeZero M := ⟨hM_pos.ne'⟩
  -- Choose H₀ large enough that X ≥ 100 * M and Y ≥ 100 * M
  set N₀ : ℕ := 100 * M + 100
  rw [Filter.eventually_atTop]
  refine ⟨max (4 * N₀ ^ 3) (27 * N₀ ^ 2), fun H hH U hU => ?_⟩
  have hH_X : 4 * N₀ ^ 3 ≤ H := (le_max_left _ _).trans hH
  have hH_Y : 27 * N₀ ^ 2 ≤ H := (le_max_right _ _).trans hH
  set X : ℕ := Nat.findGreatest (fun n => 4 * n ^ 3 ≤ H) (H + 1)
  set Y : ℕ := Nat.sqrt (H / 27)
  have hX_le : 4 * X ^ 3 ≤ H := by
    have := Nat.findGreatest_spec (P := fun n => 4 * n ^ 3 ≤ H) (m := 0) (n := H + 1)
      (Nat.zero_le _) (by simp)
    exact this
  have hX_ge_N₀ : N₀ ≤ X := by
    have hN₀_le : N₀ ≤ H + 1 := by
      have : N₀ ≤ N₀ ^ 3 := Nat.le_self_pow (by decide) N₀
      omega
    exact Nat.le_findGreatest hN₀_le hH_X
  have hX_succ : H < 4 * (X + 1) ^ 3 := by
    by_contra hle
    push Not at hle
    have hX1_le : X + 1 ≤ H + 1 := by
      have : X + 1 ≤ (X + 1) ^ 3 := Nat.le_self_pow (by decide) (X + 1)
      omega
    have := Nat.le_findGreatest (P := fun n => 4 * n ^ 3 ≤ H) hX1_le hle
    omega
  have hY_le : 27 * Y ^ 2 ≤ H := by
    have h1 : Y ^ 2 ≤ H / 27 := by rw [sq]; exact Nat.sqrt_le (H / 27)
    calc
      27 * Y ^ 2 ≤ 27 * (H / 27) := Nat.mul_le_mul_left 27 h1
      _ ≤ H := Nat.mul_div_le H 27
  have hY_ge_N₀ : N₀ ≤ Y := by
    have h1 : N₀ ^ 2 ≤ H / 27 := (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [mul_comm]; exact hH_Y)
    exact Nat.le_sqrt.mpr (by rw [← sq]; exact h1)
  have hY_succ : H < 27 * (Y + 1) ^ 2 := by
    have h1 : H / 27 < (Y + 1) * (Y + 1) := Nat.lt_succ_sqrt (H / 27)
    rw [← sq] at h1
    omega
  -- Define T as the curves in U without injective [5]
  let T : Finset RatEllipticCurve :=
    U.filter fun E => ¬ Function.Injective (fun Q : E.toWeierstrass.Point => 5 • Q)
  refine ⟨T, ?_, fun E hEU hET => by
    by_contra hni
    exact hET (Finset.mem_filter.mpr ⟨hEU, hni⟩)⟩
  -- Every E ∈ T maps injectively into the bad box mod M
  set Box := Finset.Icc (-(X : ℤ)) (X : ℤ) ×ˢ Finset.Icc (-(Y : ℤ)) (Y : ℤ)
  have hT_card_le : T.card ≤
      (Box.filter fun ab => ((ab.1 : ZMod M), (ab.2 : ZMod M)) ∈ badList primeList).card := by
    let φ : RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro E hE
      simp only [Finset.mem_coe, T, Finset.mem_filter] at hE
      obtain ⟨hEU, hnot5⟩ := hE
      have hH_E : E.naiveHeight ≤ H := by
        rw [← Finset.mem_coe, hU] at hEU
        exact hEU
      have hA_abs : E.A.natAbs ≤ X := by
        by_contra hgt
        have h1 : X + 1 ≤ E.A.natAbs := by omega
        have h2 : 4 * (X + 1) ^ 3 ≤ 4 * E.A.natAbs ^ 3 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 3)
        have h3 : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hH_E
        omega
      have hB_abs : E.B.natAbs ≤ Y := by
        by_contra hgt
        have h1 : Y + 1 ≤ E.B.natAbs := by omega
        have h2 : 27 * (Y + 1) ^ 2 ≤ 27 * E.B.natAbs ^ 2 :=
          Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h1 2)
        have h3 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hH_E
        omega
      simp only [Finset.mem_coe, φ, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
      simp only [badList, Finset.mem_filter, Finset.mem_univ, true_and]
      intro p hp
      obtain ⟨pg, hpg, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hp_prime, hp7, _, _, _⟩ := primePairs_ok pg hpg
      have : Fact pg.1.Prime := ⟨hp_prime⟩
      have hcastA : ZMod.castHom (List.dvd_prod hp) (ZMod pg.1) (E.A : ZMod M) = (E.A : ZMod pg.1) :=
        map_intCast _ E.A
      have hcastB : ZMod.castHom (List.dvd_prod hp) (ZMod pg.1) (E.B : ZMod M) = (E.B : ZMod pg.1) :=
        map_intCast _ E.B
      rw [hcastA, hcastB]
      simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hΔ : ((4 * E.A ^ 3 + 27 * E.B ^ 2 : ℤ) : ZMod pg.1) = 0
      · left
        simpa using hΔ
      · right
        exact five_dvd_curveCard_of_five_torsion hp7 E.A E.B hΔ hnot5
    · intro E₁ _ E₂ _ h
      simp only [φ, Prod.mk.injEq] at h
      cases E₁; cases E₂; simp only [RatEllipticCurve.mk.injEq]; exact h
  have hBadM_le : (badList primeList).card ≤ (primeList.map badBoundNat).prod := by
    refine card_badList_le primeList primeList_coprime ?_ badBoundNat ?_
    · intro p hp
      obtain ⟨pg, hpg, rfl⟩ := List.mem_map.mp hp
      exact (primePairs_ok pg hpg).1.pos
    · intro p hp _
      obtain ⟨pg, hpg, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hp_prime, hp7, hp_lt, hg0, hg⟩ := primePairs_ok pg hpg
      have : Fact pg.1.Prime := ⟨hp_prime⟩
      exact badSet_card_le hp7 hp_lt pg.2 hg0 hg
  have hBox_le := card_box_bad_le hM_pos X Y (badList primeList)
  have hU_ge := card_heightLE_ge H X Y hX_le hY_le (by omega) U hU
  -- Combine all bounds purely in ℕ:
  -- (2*X+1)/M + 1 ≤ 21 * X / (10 * M) (since X ≥ 100 * M)
  -- So 10 * M * ((2*X+1)/M + 1) ≤ 21 * X, and similarly for Y.
  have hX_box : 10 * M * ((2 * X + 1) / M + 1) ≤ 21 * X := by
    have h1 : M * ((2 * X + 1) / M) ≤ 2 * X + 1 := Nat.mul_div_le (2 * X + 1) M
    have h2 : 100 * M + 100 ≤ X := hX_ge_N₀
    have h3 : 10 * M * ((2 * X + 1) / M + 1) = 10 * (M * ((2 * X + 1) / M)) + 10 * M := by ring
    omega
  have hY_box : 10 * M * ((2 * Y + 1) / M + 1) ≤ 21 * Y := by
    have h1 : M * ((2 * Y + 1) / M) ≤ 2 * Y + 1 := Nat.mul_div_le (2 * Y + 1) M
    have h2 : 100 * M + 100 ≤ Y := hY_ge_N₀
    have h3 : 10 * M * ((2 * Y + 1) / M + 1) = 10 * (M * ((2 * Y + 1) / M)) + 10 * M := by ring
    omega
  have hXY_box : 100 * (M * M) * (((2 * X + 1) / M + 1) * ((2 * Y + 1) / M + 1)) ≤ 441 * (X * Y) := by
    calc
      100 * (M * M) * (((2 * X + 1) / M + 1) * ((2 * Y + 1) / M + 1))
          = (10 * M * ((2 * X + 1) / M + 1)) * (10 * M * ((2 * Y + 1) / M + 1)) := by ring
      _ ≤ (21 * X) * (21 * Y) := Nat.mul_le_mul hX_box hY_box
      _ = 441 * (X * Y) := by ring
  -- Chain: 100 * 255 * M^2 * (1000000 * T.card) ≤ 100 * 255 * M^2 * U.card
  -- Since 4 * 1000000 * B ≤ M^2, we have 4 * 1000000 * 441 * 255 * B ≤ 441 * 255 * M^2
  -- and 441 * 128 = 56448 ≤ 4 * 100 * 255 = 102000!
  have hB_ineq := primeList_bound_ineq
  have hT1 : T.card ≤ (primeList.map badBoundNat).prod * (((2 * X + 1) / M + 1) * ((2 * Y + 1) / M + 1)) :=
    hT_card_le.trans (hBox_le.trans (Nat.mul_le_mul_right _ hBadM_le))
  have hstep1 : 100 * (M * M) * T.card ≤ (primeList.map badBoundNat).prod * (441 * (X * Y)) := by
    calc
      100 * (M * M) * T.card
          ≤ 100 * (M * M) * ((primeList.map badBoundNat).prod *
              (((2 * X + 1) / M + 1) * ((2 * Y + 1) / M + 1))) := Nat.mul_le_mul_left _ hT1
      _ = (primeList.map badBoundNat).prod *
            (100 * (M * M) * (((2 * X + 1) / M + 1) * ((2 * Y + 1) / M + 1))) := by ring
      _ ≤ (primeList.map badBoundNat).prod * (441 * (X * Y)) := Nat.mul_le_mul_left _ hXY_box
  have hstep2 : 400 * 255 * (M * M) * (1000000 * T.card) ≤ 400 * 255 * (M * M) * U.card := by
    calc
      400 * 255 * (M * M) * (1000000 * T.card)
          = 4 * 1000000 * 255 * (100 * (M * M) * T.card) := by ring
      _ ≤ 4 * 1000000 * 255 * ((primeList.map badBoundNat).prod * (441 * (X * Y))) :=
            Nat.mul_le_mul_left _ hstep1
      _ = (4 * 1000000 * (primeList.map badBoundNat).prod) * (441 * (255 * (X * Y))) := by ring
      _ ≤ (M * M) * (441 * (128 * U.card)) :=
            Nat.mul_le_mul hB_ineq (Nat.mul_le_mul_left 441 hU_ge)
      _ = 56448 * (M * M) * U.card := by ring
      _ ≤ 102000 * (M * M) * U.card := by
            exact Nat.mul_le_mul_right U.card (Nat.mul_le_mul_right (M * M) (by decide))
      _ = 400 * 255 * (M * M) * U.card := by ring
  have hpos_fac : 0 < 400 * 255 * (M * M) := by positivity
  exact Nat.le_of_mul_le_mul_left hstep2 hpos_fac
