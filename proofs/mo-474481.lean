import OMAStatements.S_mo_474481

/-!
# Proof of factorization of (2) in biquadratic number fields

Proves `OMA.S_mo_474481.main` via the five uniform factorization theorems
(`SplitFour`, `SplitTwo`, `RamifyTwoSplit`, `RamifyTwoInert`, `TotallyRamify`).
-/

open NumberField Polynomial Module OMA.S_mo_474481

section Helpers

private lemma monic_quad {R : Type*} [Ring R] [Nontrivial R] (a b : R) :
    (X ^ 2 - C a * X + C b).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff]
  have hd : (X ^ 2 - C a * X + C b : R[X]).natDegree = 2 := by compute_degree!
  rw [hd]
  simp [Polynomial.coeff_X_pow]

private lemma monic_X_sq_sub_C {R : Type*} [Ring R] [Nontrivial R] (c : R) :
    (X ^ 2 - C c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff]
  have hd : (X ^ 2 - C c : R[X]).natDegree = 2 := by compute_degree!
  rw [hd]
  simp [Polynomial.coeff_X_pow]

private lemma monic_quartic {R : Type*} [Ring R] [Nontrivial R] (c₃ c₂ c₁ c₀ : R) :
    (X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff]
  have hd : (X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ : R[X]).natDegree = 4 := by
    compute_degree!
  rw [hd]
  simp [Polynomial.coeff_X_pow]

private lemma sq_eq_int_not_rat {K : Type} [Field K] [CharZero K]
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) {s : K} (hs : s ^ 2 = (d : K)) :
    ¬ ∃ q : ℚ, (q : K) = s := by
  rintro ⟨q, hq⟩
  have hqd : q ^ 2 = (d : ℚ) := by
    apply Rat.cast_injective (α := K)
    push_cast
    rw [hq, hs]
  have hmul : (q.num : ℤ) ^ 2 = d * (q.den : ℤ) ^ 2 := by
    have hq' : (q * (q.den : ℚ)) ^ 2 = (d : ℚ) * (q.den : ℚ) ^ 2 := by
      rw [mul_pow, hqd]
    rw [Rat.mul_den_eq_num] at hq'
    exact_mod_cast hq'
  have hden_dvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := by
    have h1 : ((q.den ^ 2 : ℕ) : ℤ) ∣ ((q.num.natAbs ^ 2 : ℕ) : ℤ) := by
      refine ⟨d, ?_⟩
      have hna : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = q.num ^ 2 := by
        rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
      rw [hna]
      push_cast
      linarith [hmul]
    exact Int.ofNat_dvd.mp h1
  have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := q.reduced.symm.pow 2 2
  have hden1_nat : q.den ^ 2 ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using hden_dvd)
  have hden1 : q.den = 1 := by
    have : q.den ^ 2 = 1 := Nat.dvd_one.mp hden1_nat
    nlinarith [q.den_pos]
  rw [hden1] at hmul
  simp only [Nat.cast_one, one_pow, mul_one] at hmul
  have hsq : IsUnit q.num := by
    by_contra hnu
    exact hnu (hd q.num ⟨1, by linarith⟩)
  rcases Int.isUnit_iff.mp hsq with h | h <;> rw [h] at hmul <;> norm_num at hmul <;> omega

private lemma mem_range_rat_iff {K : Type} [Field K] [Algebra ℚ K] {x : K} :
    x ∈ (algebraMap ℚ K).range ↔ ∃ q : ℚ, (q : K) = x := by
  simp [RingHom.mem_range, eq_comm]

private lemma not_isIntegral_linear {K : Type} [Field K] [NumberField K]
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) {s : K} (hs : s ^ 2 = (d : K))
    (a b : ℚ) (hb : b ≠ 0) (ha : ¬ ∃ n : ℤ, (n : ℚ) = 2 * a) :
    ¬ IsIntegral ℤ ((a : K) + (b : K) * s) := by
  intro hint
  let x : K := (a : K) + (b : K) * s
  have hintQ : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let P : ℚ[X] := X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2 * d)
  have hP_monic : P.Monic := monic_quad (2 * a) (a ^ 2 - b ^ 2 * d)
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_deg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hP_eval : aeval x P = 0 := by
    dsimp [P, x]
    simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, eq_ratCast]
    push_cast
    calc ((a : K) + (b : K) * s) ^ 2 - 2 * (a : K) * ((a : K) + (b : K) * s) +
          ((a : K) ^ 2 - (b : K) ^ 2 * (d : K))
        = (b : K) ^ 2 * (s ^ 2 - (d : K)) := by ring
      _ = 0 := by rw [hs, sub_self, mul_zero]
  have hdvd : minpoly ℚ x ∣ P := minpoly.dvd ℚ x hP_eval
  have hx_not_rat : x ∉ (algebraMap ℚ K).range := by
    rw [mem_range_rat_iff]
    rintro ⟨q, hq⟩
    apply sq_eq_int_not_rat hd hd1 hs
    refine ⟨(q - a) / b, ?_⟩
    have hbK : (b : K) ≠ 0 := Rat.cast_ne_zero.mpr hb
    push_cast
    field_simp [hbK]
    have hx_eq : (a : K) + (b : K) * s = (q : K) := hq.symm
    linear_combination -hx_eq
  have hdeg2 : (minpoly ℚ x).natDegree = 2 := by
    have hle : (minpoly ℚ x).natDegree ≤ 2 := by
      simpa [hP_deg] using Polynomial.natDegree_le_of_dvd hdvd hP_ne
    have hge : 2 ≤ (minpoly ℚ x).natDegree := by
      by_contra hlt
      rw [not_le] at hlt
      interval_cases hh : (minpoly ℚ x).natDegree
      · exact (minpoly.natDegree_pos hintQ).ne' hh
      · exact hx_not_rat (minpoly.natDegree_eq_one_iff.mp hh)
    omega
  have heq : minpoly ℚ x = P :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintQ) hP_monic hdvd
      (by rw [hdeg2, hP_deg])).symm
  have hint_mp : minpoly ℚ x = (minpoly ℤ x).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hcoeff := congr_arg (fun p : ℚ[X] => p.coeff 1) (hint_mp.symm.trans heq)
  have hP_c1 : P.coeff 1 = -(2 * a) := by
    dsimp [P]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  rw [Polynomial.coeff_map, hP_c1, eq_intCast] at hcoeff
  apply ha
  refine ⟨-((minpoly ℤ x).coeff 1), ?_⟩
  push_cast
  linarith [hcoeff]

private lemma trace_eq_zero_of_sq_int {K : Type} [Field K] [NumberField K]
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) {s : K} (hs : s ^ 2 = (d : K)) :
    Algebra.trace ℚ K s = 0 := by
  have hint : IsIntegral ℚ s := Algebra.IsIntegral.isIntegral s
  let P : ℚ[X] := X ^ 2 - C (d : ℚ)
  have hP_monic : P.Monic := monic_X_sq_sub_C (d : ℚ)
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_deg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hP_eval : aeval s P = 0 := by
    dsimp [P]
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    simpa [sub_eq_zero] using hs
  have hdvd : minpoly ℚ s ∣ P := minpoly.dvd ℚ s hP_eval
  have hs_not_rat : s ∉ (algebraMap ℚ K).range := by
    rw [mem_range_rat_iff]
    exact sq_eq_int_not_rat hd hd1 hs
  have hdeg2 : (minpoly ℚ s).natDegree = 2 := by
    have hle : (minpoly ℚ s).natDegree ≤ 2 := by
      simpa [hP_deg] using Polynomial.natDegree_le_of_dvd hdvd hP_ne
    have hge : 2 ≤ (minpoly ℚ s).natDegree := by
      by_contra hlt
      rw [not_le] at hlt
      interval_cases hh : (minpoly ℚ s).natDegree
      · exact (minpoly.natDegree_pos hint).ne' hh
      · exact hs_not_rat (minpoly.natDegree_eq_one_iff.mp hh)
    omega
  have heq : minpoly ℚ s = P :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hP_monic hdvd
      (by rw [hdeg2, hP_deg])).symm
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, heq]
  have hnc : P.nextCoeff = 0 := by
    rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [hP_deg]; norm_num), hP_deg]
    dsimp [P]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num
  rw [hnc]
  simp

private lemma isIntegral_half_one_add {K : Type} [Field K] [Algebra ℚ K]
    {d : ℤ} (hd : d % 4 = 1) {s : K} (hs : s ^ 2 = (d : K)) :
    IsIntegral ℤ ((1 + s) / 2) := by
  let c : ℤ := (1 - d) / 4
  have hc : 4 * c = 1 - d := by omega
  refine ⟨X ^ 2 - C (1 : ℤ) * X + C c, monic_quad (1 : ℤ) c, ?_⟩
  simp only [map_one, one_mul, eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  have hcK : (c : K) * 4 = 1 - (d : K) := by
    have h := congr_arg (Int.cast : ℤ → K) (by linarith : c * 4 = 1 - d)
    simpa using h
  have h2 : (2 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using
      (algebraMap ℚ K).injective.ne (by norm_num : (2 : ℚ) ≠ 0)
  have h4 : (4 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using
      (algebraMap ℚ K).injective.ne (by norm_num : (4 : ℚ) ≠ 0)
  have h2_inv : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  have h4_inv : ((2 : K)⁻¹) ^ 2 * 4 = 1 := by
    rw [inv_pow, show (2 : K) ^ 2 = 4 by norm_num, inv_mul_cancel₀ h4]
  calc ((1 + s) / 2) ^ 2 - (1 + s) / 2 + (c : K)
      = (((1 + s) / 2) ^ 2 - (1 + s) / 2 + (c : K)) * (4 * 4⁻¹) := by
          rw [mul_inv_cancel₀ h4, mul_one]
    _ = ((1 + 2 * s + s ^ 2) * ((2 : K)⁻¹ ^ 2 * 4) -
          2 * (1 + s) * ((2 : K)⁻¹ * 2) + (c : K) * 4) * 4⁻¹ := by
          simp only [div_eq_mul_inv]; ring
    _ = (s ^ 2 - (d : K) + ((c : K) * 4 - (1 - (d : K)))) / 4 := by
          rw [h4_inv, h2_inv]
          simp only [div_eq_mul_inv]; ring
    _ = 0 := by rw [hs, hcK, sub_self, sub_self, add_zero, zero_div]

private lemma isIntegral_half_one_sub {K : Type} [Field K] [Algebra ℚ K]
    {d : ℤ} (hd : d % 4 = 1) {s : K} (hs : s ^ 2 = (d : K)) :
    IsIntegral ℤ ((1 - s) / 2) := by
  simpa [sub_eq_add_neg] using isIntegral_half_one_add hd (s := -s) (by simpa using hs)

private lemma coe_mkInt {K : Type} [Field K] [NumberField K] {x : K} (hx : IsIntegral ℤ x) :
    algebraMap (𝓞 K) K (mkInt x) = x := by
  unfold mkInt
  simp only [hx, ↓reduceDIte]
  rfl

private lemma ringOfInt_ext {K : Type} [Field K] [NumberField K] {a b : 𝓞 K}
    (h : algebraMap (𝓞 K) K a = algebraMap (𝓞 K) K b) : a = b :=
  Subtype.coe_injective h

private lemma squarefree_div_left {a g : ℤ} (ha : Squarefree a) (hg : g ∣ a) :
    Squarefree (a / g) := by
  intro x hx
  exact ha x (dvd_trans hx ⟨g, by rw [mul_comm, Int.mul_ediv_cancel' hg]⟩)

private lemma squarefree_mul_of_coprime {a b : ℤ} (ha : Squarefree a) (hb : Squarefree b)
    (hcop : Nat.Coprime a.natAbs b.natAbs) : Squarefree (a * b) := by
  intro x hx
  by_contra hnu
  have hne1 : x.natAbs ≠ 1 := fun h1 => hnu (Int.isUnit_iff_natAbs_eq.mpr h1)
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_dvd_iff] at hx
    rcases mul_eq_zero.mp hx with h | h
    · exact ha.ne_zero h
    · exact hb.ne_zero h
  have hge2 : 2 ≤ x.natAbs := by
    have : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
    omega
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (by omega : x.natAbs ≠ 1)
  have hpz : (p : ℤ) ^ 2 ∣ a * b := by
    have hpxz : (p : ℤ) ∣ x := Int.ofNat_dvd_left.mpr hpx
    rw [sq]
    exact dvd_trans (mul_dvd_mul hpxz hpxz) hx
  have hp_dvd_ab : (p : ℤ) ∣ a * b := dvd_trans ⟨p, by ring⟩ hpz
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_int.dvd_or_dvd hp_dvd_ab with hpa | hpb
  · have hnpb : ¬ (p : ℤ) ∣ b := by
      intro hpb
      have h1 : p ∣ a.natAbs := Int.ofNat_dvd_left.mp hpa
      have h2 : p ∣ b.natAbs := Int.ofNat_dvd_left.mp hpb
      have hdg : p ∣ a.natAbs.gcd b.natAbs := Nat.dvd_gcd h1 h2
      rw [hcop] at hdg
      exact hp.not_dvd_one hdg
    have hcop_pb : IsCoprime ((p : ℤ) ^ 2) b := by
      have hnat : Nat.Coprime ((p : ℤ) ^ 2).natAbs b.natAbs := by
        simpa [Int.natAbs_pow] using
          (hp.coprime_iff_not_dvd.mpr (fun h => hnpb (Int.ofNat_dvd_left.mpr h))).pow_left 2
      exact Int.isCoprime_iff_nat_coprime.mpr hnat
    have hppa : (p : ℤ) * (p : ℤ) ∣ a := by
      rw [← sq]
      exact hcop_pb.dvd_of_dvd_mul_right hpz
    have hpu := ha p hppa
    have : p = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hpu
    exact hp.ne_one this
  · have hnpa : ¬ (p : ℤ) ∣ a := by
      intro hpa
      have h1 : p ∣ a.natAbs := Int.ofNat_dvd_left.mp hpa
      have h2 : p ∣ b.natAbs := Int.ofNat_dvd_left.mp hpb
      have hdg : p ∣ a.natAbs.gcd b.natAbs := Nat.dvd_gcd h1 h2
      rw [hcop] at hdg
      exact hp.not_dvd_one hdg
    have hcop_pa : IsCoprime ((p : ℤ) ^ 2) a := by
      have hnat : Nat.Coprime ((p : ℤ) ^ 2).natAbs a.natAbs := by
        simpa [Int.natAbs_pow] using
          (hp.coprime_iff_not_dvd.mpr (fun h => hnpa (Int.ofNat_dvd_left.mpr h))).pow_left 2
      exact Int.isCoprime_iff_nat_coprime.mpr hnat
    have hppb : (p : ℤ) * (p : ℤ) ∣ b := by
      rw [← sq]
      exact hcop_pa.dvd_of_dvd_mul_left hpz
    have hpu := hb p hppb
    have : p = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hpu
    exact hp.ne_one this

private lemma algebra_norm_two {K : Type} [Field K] [NumberField K] :
    Algebra.norm ℤ (2 : 𝓞 K) = 2 ^ Module.finrank ℚ K := by
  erw [Algebra.norm_apply]
  erw [show Algebra.lmul ℤ (𝓞 K) (2 : 𝓞 K) = (2 : ℤ) • LinearMap.id from ?_]
  · erw [LinearMap.det_smul]
    norm_num
    rw [← NumberField.RingOfIntegers.rank]
  · ext x
    simp [Algebra.lmul]

private lemma absNorm_two_span {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 4) :
    Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) = 16 := by
  rw [Ideal.absNorm_span_singleton, algebra_norm_two, hK]
  norm_num

private lemma ideal_pow_ne_top_of_eq_two {K : Type} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} {k : ℕ} (hk : P ^ k = Ideal.span {(2 : 𝓞 K)}) : P ≠ ⊤ := by
  intro htop
  have htop_pow : ∀ m : ℕ, (⊤ : Ideal (𝓞 K)) ^ m = ⊤ := by
    intro m
    induction m with
    | zero => exact Ideal.one_eq_top
    | succ n ih => rw [pow_succ, ih, Ideal.top_mul]
  rw [htop, htop_pow k] at hk
  have h1 : (1 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K)} := by
    rw [← hk]
    exact (Submodule.mem_top : (1 : 𝓞 K) ∈ (⊤ : Submodule (𝓞 K) (𝓞 K)))
  rw [Ideal.mem_span_singleton] at h1
  obtain ⟨u, hu⟩ := h1
  have hnorm : Algebra.norm ℤ (2 : 𝓞 K) * Algebra.norm ℤ u = 1 := by
    rw [← map_mul, ← hu, map_one]
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have h2dvd : (2 : ℤ) ∣ 2 ^ Module.finrank ℚ K := dvd_pow_self 2 hpos.ne'
  rw [algebra_norm_two] at hnorm
  have h2dvd1 : (2 : ℤ) ∣ 1 := dvd_trans h2dvd ⟨Algebra.norm ℤ u, hnorm.symm⟩
  omega

private lemma two_le_absNorm_of_ne_bot_ne_top {K : Type} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hb : I ≠ ⊥) (ht : I ≠ ⊤) : 2 ≤ Ideal.absNorm I := by
  have h0 : Ideal.absNorm I ≠ 0 := by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]
  have h1 : Ideal.absNorm I ≠ 1 := by rwa [ne_eq, Ideal.absNorm_eq_one_iff]
  omega

private lemma isMaximal_of_absNorm_eq_two {K : Type} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : Ideal.absNorm P = 2) : P.IsMaximal := by
  have hP_top : P ≠ ⊤ := by
    intro h
    rw [h, Ideal.absNorm_top] at hP
    omega
  obtain ⟨M, hMmax, hPM⟩ := Ideal.exists_le_maximal P hP_top
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hPM
  have hn := congr_arg Ideal.absNorm hJ
  rw [Ideal.absNorm.map_mul, hP] at hn
  have hM_ne_bot : M ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot, zero_mul] at hn
    omega
  have hM_ge : 2 ≤ Ideal.absNorm M := two_le_absNorm_of_ne_bot_ne_top hM_ne_bot hMmax.ne_top
  have hJ_one : Ideal.absNorm J = 1 := by nlinarith
  rw [Ideal.absNorm_eq_one_iff] at hJ_one
  rw [hJ, hJ_one, Ideal.mul_top]
  exact hMmax

private lemma not_absNorm_two_of_mod8_five {K : Type} [Field K] [NumberField K]
    {d₂ : ℤ} (hd₂ : d₂ % 8 = 5) {s₂ : K} (hs₂ : s₂ ^ 2 = (d₂ : K))
    {M : Ideal (𝓞 K)} (hM2 : Ideal.absNorm M = 2) (h2M : (2 : 𝓞 K) ∈ M) : False := by
  classical
  have hMmax : M.IsMaximal := isMaximal_of_absNorm_eq_two hM2
  have hcard : Nat.card (𝓞 K ⧸ M) = 2 := by
    simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hM2
  have hfin : Finite (𝓞 K ⧸ M) := Nat.finite_of_card_ne_zero (by omega)
  let F := Fintype.ofFinite (𝓞 K ⧸ M)
  have hfc : @Fintype.card (𝓞 K ⧸ M) F = 2 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  have hnt : Nontrivial (𝓞 K ⧸ M) := Ideal.Quotient.nontrivial_iff.mpr hMmax.ne_top
  have h01 : (0 : 𝓞 K ⧸ M) ≠ 1 := zero_ne_one
  have huniv : ∀ q : 𝓞 K ⧸ M, q = 0 ∨ q = 1 := by
    intro q
    have hsub : ({0, 1} : Finset (𝓞 K ⧸ M)) = @Finset.univ (𝓞 K ⧸ M) F := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair h01, hfc]
    have hmem : q ∈ ({0, 1} : Finset (𝓞 K ⧸ M)) := hsub ▸ @Finset.mem_univ (𝓞 K ⧸ M) F q
    simpa using hmem
  let y : 𝓞 K := ⟨(1 + s₂) / 2, isIntegral_half_one_add (by omega) hs₂⟩
  have hyM : y * (y - 1) ∈ M := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one]
    rcases huniv (Ideal.Quotient.mk M y) with h | h <;> simp [h]
  let c : ℤ := (d₂ - 1) / 4
  have hc : 4 * c = d₂ - 1 := by omega
  have hy_eq : y * (y - 1) = (c : 𝓞 K) := by
    apply ringOfInt_ext
    simp only [map_mul, map_sub, map_one, map_intCast]
    change ((1 + s₂) / 2) * ((1 + s₂) / 2 - 1) = (c : K)
    have hcK : (c : K) * 4 = (d₂ : K) - 1 := by
      have h := congr_arg (Int.cast : ℤ → K) (by linarith : c * 4 = d₂ - 1)
      simpa using h
    calc ((1 + s₂) / 2) * ((1 + s₂) / 2 - 1)
        = (s₂ ^ 2 - 1) / 4 := by ring
      _ = ((d₂ : K) - 1) / 4 := by rw [hs₂]
      _ = (c : K) := by rw [← hcK]; ring
  rw [hy_eq] at hyM
  have hc_odd : c % 2 = 1 := by omega
  let q : ℤ := (c - 1) / 2
  have hcq : (1 : 𝓞 K) = (c : 𝓞 K) - (2 : 𝓞 K) * (q : 𝓞 K) := by
    exact_mod_cast (by omega : (1 : ℤ) = c - 2 * q)
  have h1M : (1 : 𝓞 K) ∈ M := by
    rw [hcq]
    exact M.sub_mem hyM (M.mul_mem_right _ h2M)
  exact hMmax.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)

private lemma isMaximal_of_absNorm_four_of_mod8_five {K : Type} [Field K] [NumberField K]
    {d₂ : ℤ} (hd₂ : d₂ % 8 = 5) {s₂ : K} (hs₂ : s₂ ^ 2 = (d₂ : K))
    {P : Ideal (𝓞 K)} (hP4 : Ideal.absNorm P = 4) (h2P : (2 : 𝓞 K) ∈ P) : P.IsMaximal := by
  have hP_top : P ≠ ⊤ := by
    intro h
    rw [h, Ideal.absNorm_top] at hP4
    omega
  obtain ⟨M, hMmax, hPM⟩ := Ideal.exists_le_maximal P hP_top
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hPM
  have hn := congr_arg Ideal.absNorm hJ
  rw [Ideal.absNorm.map_mul, hP4] at hn
  have hM_ne_bot : M ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot, zero_mul] at hn
    omega
  have hM_ge : 2 ≤ Ideal.absNorm M := two_le_absNorm_of_ne_bot_ne_top hM_ne_bot hMmax.ne_top
  have hJ_ne_bot : J ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot, mul_zero] at hn
    omega
  have hM_ne_two : Ideal.absNorm M ≠ 2 := by
    intro h2
    exact not_absNorm_two_of_mod8_five hd₂ hs₂ h2 (hPM h2P)
  have hM_le : Ideal.absNorm M ≤ 4 := by
    have hJp : 1 ≤ Ideal.absNorm J := Nat.one_le_iff_ne_zero.mpr (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
    nlinarith
  have hM_ne_three : Ideal.absNorm M ≠ 3 := by
    intro h3
    rw [h3] at hn
    omega
  have hM_4 : Ideal.absNorm M = 4 := by omega
  have hJ_one : Ideal.absNorm J = 1 := by nlinarith
  rw [Ideal.absNorm_eq_one_iff] at hJ_one
  rw [hJ, hJ_one, Ideal.mul_top]
  exact hMmax

private lemma ideal_span2_mul_span2 {K : Type} [Field K] [NumberField K]
    {a₁ a₂ : 𝓞 K} (hsum : a₁ + a₂ = 1) (hmul : a₁ * a₂ ∈ Ideal.span {(2 : 𝓞 K)}) :
    Ideal.span {(2 : 𝓞 K), a₁} * Ideal.span {(2 : 𝓞 K), a₂} = Ideal.span {(2 : 𝓞 K)} := by
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_span_pair] at hx hy
    rcases hx with ⟨c₁, c₂, rfl⟩
    rcases hy with ⟨d₁, d₂, rfl⟩
    have h2 : ∀ z : 𝓞 K, (2 : 𝓞 K) * z ∈ Ideal.span {(2 : 𝓞 K)} := fun z =>
      Ideal.mul_mem_right z _ (Ideal.subset_span rfl)
    rw [show (c₁ * 2 + c₂ * a₁) * (d₁ * 2 + d₂ * a₂) =
        (2 : 𝓞 K) * (2 * c₁ * d₁ + c₁ * d₂ * a₂ + d₁ * c₂ * a₁) + (c₂ * d₂) * (a₁ * a₂) by ring]
    exact Ideal.add_mem _ (h2 _) (Ideal.mul_mem_left _ _ hmul)
  · rw [Ideal.span_singleton_le_iff_mem]
    have h2l : (2 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K), a₁} := Ideal.subset_span (Or.inl rfl)
    have ha₁ : a₁ ∈ Ideal.span {(2 : 𝓞 K), a₁} := Ideal.subset_span (Or.inr rfl)
    have h2r : (2 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K), a₂} := Ideal.subset_span (Or.inl rfl)
    have ha₂ : a₂ ∈ Ideal.span {(2 : 𝓞 K), a₂} := Ideal.subset_span (Or.inr rfl)
    have hmem : (2 : 𝓞 K) * a₂ + a₁ * (2 : 𝓞 K) ∈
        Ideal.span {(2 : 𝓞 K), a₁} * Ideal.span {(2 : 𝓞 K), a₂} :=
      Ideal.add_mem _ (Ideal.mul_mem_mul h2l ha₂) (Ideal.mul_mem_mul ha₁ h2r)
    have heq : (2 : 𝓞 K) * a₂ + a₁ * (2 : 𝓞 K) = 2 := by
      calc (2 : 𝓞 K) * a₂ + a₁ * 2 = 2 * (a₁ + a₂) := by ring
        _ = 2 := by rw [hsum, mul_one]
    rw [heq] at hmem
    exact hmem

private lemma ideal_span3_mul_span3 {K : Type} [Field K] [NumberField K]
    {a₁ a₂ b : 𝓞 K} (hsum : a₁ + a₂ = 1) (hmul : a₁ * a₂ ∈ Ideal.span {(2 : 𝓞 K)}) :
    Ideal.span {(2 : 𝓞 K), a₁, b} * Ideal.span {(2 : 𝓞 K), a₂, b} =
      Ideal.span {(2 : 𝓞 K), b} := by
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_span_insert] at hx hy
    rcases hx with ⟨c, x', hx', rfl⟩
    rcases hy with ⟨d, y', hy', rfl⟩
    rw [Ideal.mem_span_pair] at hx' hy'
    rcases hx' with ⟨u₁, u₂, rfl⟩
    rcases hy' with ⟨v₁, v₂, rfl⟩
    have h2 : (2 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K), b} := Ideal.subset_span (Or.inl rfl)
    have hb : b ∈ Ideal.span {(2 : 𝓞 K), b} := Ideal.subset_span (Or.inr rfl)
    have hmul' : a₁ * a₂ ∈ Ideal.span {(2 : 𝓞 K), b} :=
      (Ideal.span_singleton_le_iff_mem _).mpr h2 hmul
    rw [show (c * 2 + (u₁ * a₁ + u₂ * b)) * (d * 2 + (v₁ * a₂ + v₂ * b)) =
        (2 : 𝓞 K) * (2 * c * d + c * (v₁ * a₂ + v₂ * b) + d * (u₁ * a₁ + u₂ * b)) +
          b * (u₁ * v₂ * a₁ + u₂ * v₁ * a₂ + u₂ * v₂ * b) + (u₁ * v₁) * (a₁ * a₂) by ring]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ h2) (Ideal.mul_mem_right _ _ hb))
      (Ideal.mul_mem_left _ _ hmul')
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with hz_eq | hz_eq <;> rw [hz_eq]
    · have h2l : (2 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K), a₁, b} := Ideal.subset_span (Or.inl rfl)
      have ha₁ : a₁ ∈ Ideal.span {(2 : 𝓞 K), a₁, b} := Ideal.subset_span (Or.inr (Or.inl rfl))
      have h2r : (2 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K), a₂, b} := Ideal.subset_span (Or.inl rfl)
      have ha₂ : a₂ ∈ Ideal.span {(2 : 𝓞 K), a₂, b} := Ideal.subset_span (Or.inr (Or.inl rfl))
      have hmem := Ideal.add_mem _ (Ideal.mul_mem_mul h2l ha₂) (Ideal.mul_mem_mul ha₁ h2r)
      have heq : (2 : 𝓞 K) * a₂ + a₁ * 2 = 2 := by
        calc (2 : 𝓞 K) * a₂ + a₁ * 2 = 2 * (a₁ + a₂) := by ring
          _ = 2 := by rw [hsum, mul_one]
      rw [heq] at hmem
      exact hmem
    · have ha₁ : a₁ ∈ Ideal.span {(2 : 𝓞 K), a₁, b} := Ideal.subset_span (Or.inr (Or.inl rfl))
      have hbl : b ∈ Ideal.span {(2 : 𝓞 K), a₁, b} := Ideal.subset_span (Or.inr (Or.inr rfl))
      have ha₂ : a₂ ∈ Ideal.span {(2 : 𝓞 K), a₂, b} := Ideal.subset_span (Or.inr (Or.inl rfl))
      have hbr : b ∈ Ideal.span {(2 : 𝓞 K), a₂, b} := Ideal.subset_span (Or.inr (Or.inr rfl))
      have hmem := Ideal.add_mem _ (Ideal.mul_mem_mul ha₁ hbr) (Ideal.mul_mem_mul hbl ha₂)
      have heq : a₁ * b + b * a₂ = b := by
        calc a₁ * b + b * a₂ = (a₁ + a₂) * b := by ring
          _ = b := by rw [hsum, one_mul]
      rw [heq] at hmem
      exact hmem

private lemma ideal_span3_sq {K : Type} [Field K] [NumberField K]
    {a b : 𝓞 K} (ha : a ^ 2 - a ∈ Ideal.span {(2 : 𝓞 K)})
    (hb : Ideal.span {(2 : 𝓞 K), b} ^ 2 = Ideal.span {(2 : 𝓞 K)}) :
    Ideal.span {(2 : 𝓞 K), a, b} ^ 2 = Ideal.span {(2 : 𝓞 K), a} := by
  apply le_antisymm
  · rw [sq, Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_span_insert] at hx hy
    rcases hx with ⟨c, x', hx', rfl⟩
    rcases hy with ⟨d, y', hy', rfl⟩
    rw [Ideal.mem_span_pair] at hx' hy'
    rcases hx' with ⟨u₁, u₂, rfl⟩
    rcases hy' with ⟨v₁, v₂, rfl⟩
    have h2 : (2 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K), a} := Ideal.subset_span (Or.inl rfl)
    have ha_mem : a ∈ Ideal.span {(2 : 𝓞 K), a} := Ideal.subset_span (Or.inr rfl)
    have ha2_mem : a ^ 2 ∈ Ideal.span {(2 : 𝓞 K), a} := by
      have : a ^ 2 = a + (a ^ 2 - a) := by ring
      rw [this]
      exact Ideal.add_mem _ ha_mem ((Ideal.span_singleton_le_iff_mem _).mpr h2 ha)
    have hb2_mem : b ^ 2 ∈ Ideal.span {(2 : 𝓞 K), a} := by
      have hb2_two : b ^ 2 ∈ Ideal.span {(2 : 𝓞 K)} := by
        rw [← hb, sq, sq b]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inr rfl))
      exact (Ideal.span_singleton_le_iff_mem _).mpr h2 hb2_two
    rw [show (c * 2 + (u₁ * a + u₂ * b)) * (d * 2 + (v₁ * a + v₂ * b)) =
        (2 : 𝓞 K) * (2 * c * d + c * (v₁ * a + v₂ * b) + d * (u₁ * a + u₂ * b)) +
          a * (u₁ * v₂ * b + u₂ * v₁ * b) + (u₁ * v₁) * a ^ 2 + (u₂ * v₂) * b ^ 2 by ring]
    exact Ideal.add_mem _
      (Ideal.add_mem _
        (Ideal.add_mem _ (Ideal.mul_mem_right _ _ h2) (Ideal.mul_mem_right _ _ ha_mem))
        (Ideal.mul_mem_left _ _ ha2_mem))
      (Ideal.mul_mem_left _ _ hb2_mem)
  · rw [Ideal.span_le]
    intro z hz
    have hsub : Ideal.span {(2 : 𝓞 K), b} ≤ Ideal.span {(2 : 𝓞 K), a, b} := by
      rw [Ideal.span_le]
      intro w hw
      rcases hw with hw_eq | hw_eq <;> rw [hw_eq]
      · exact Ideal.subset_span (Or.inl rfl)
      · exact Ideal.subset_span (Or.inr (Or.inr rfl))
    have h2_sq : (2 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K), a, b} ^ 2 := by
      have h2in : (2 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K), b} ^ 2 := by
        rw [hb]
        exact Ideal.subset_span rfl
      have hsq_le : Ideal.span {(2 : 𝓞 K), b} ^ 2 ≤ Ideal.span {(2 : 𝓞 K), a, b} ^ 2 := by
        rw [sq, sq]
        exact Ideal.mul_mono hsub hsub
      exact hsq_le h2in
    rcases hz with hz_eq | hz_eq <;> rw [hz_eq]
    · exact h2_sq
    · have ha_mem : a ∈ Ideal.span {(2 : 𝓞 K), a, b} := Ideal.subset_span (Or.inr (Or.inl rfl))
      have ha2 : a ^ 2 ∈ Ideal.span {(2 : 𝓞 K), a, b} ^ 2 := by
        rw [sq, sq a]
        exact Ideal.mul_mem_mul ha_mem ha_mem
      have hadiff : a ^ 2 - a ∈ Ideal.span {(2 : 𝓞 K), a, b} ^ 2 :=
        (Ideal.span_singleton_le_iff_mem _).mpr h2_sq ha
      have ha_sub : a ^ 2 - (a ^ 2 - a) ∈ Ideal.span {(2 : 𝓞 K), a, b} ^ 2 :=
        Ideal.sub_mem _ ha2 hadiff
      simpa [show a ^ 2 - (a ^ 2 - a) = a by ring] using ha_sub

private lemma half_mul_complement_mem_two {K : Type} [Field K] [NumberField K]
    {d : ℤ} (hd : d % 8 = 1) {s : K} (hs : s ^ 2 = (d : K)) :
    let a₁ : 𝓞 K := mkInt ((1 + s) / 2)
    let a₂ : 𝓞 K := mkInt ((1 - s) / 2)
    a₁ + a₂ = 1 ∧ a₁ * a₂ ∈ Ideal.span {(2 : 𝓞 K)} ∧ a₁ ^ 2 - a₁ ∈ Ideal.span {(2 : 𝓞 K)} := by
  have hi₁ : IsIntegral ℤ ((1 + s) / 2) := isIntegral_half_one_add (by omega) hs
  have hi₂ : IsIntegral ℤ ((1 - s) / 2) := isIntegral_half_one_sub (by omega) hs
  have hsum : mkInt ((1 + s) / 2) + mkInt ((1 - s) / 2) = 1 := by
    apply ringOfInt_ext
    simp only [map_add, map_one, coe_mkInt hi₁, coe_mkInt hi₂]
    ring
  let q : ℤ := (1 - d) / 8
  have hq : 8 * q = 1 - d := by omega
  have hmul_eq : mkInt ((1 + s) / 2) * mkInt ((1 - s) / 2) = (2 : 𝓞 K) * (q : 𝓞 K) := by
    apply ringOfInt_ext
    simp only [map_mul, map_ofNat, map_intCast, coe_mkInt hi₁, coe_mkInt hi₂]
    have hqK : (q : K) * 8 = 1 - (d : K) := by
      have h := congr_arg (Int.cast : ℤ → K) (by linarith : q * 8 = 1 - d)
      simpa using h
    calc ((1 + s) / 2) * ((1 - s) / 2)
        = (1 - s ^ 2) / 4 := by ring
      _ = (1 - (d : K)) / 4 := by rw [hs]
      _ = 2 * (q : K) := by rw [← hqK]; ring
  have hmul : mkInt ((1 + s) / 2) * mkInt ((1 - s) / 2) ∈ Ideal.span {(2 : 𝓞 K)} := by
    rw [hmul_eq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hsq : mkInt ((1 + s) / 2) ^ 2 - mkInt ((1 + s) / 2) ∈ Ideal.span {(2 : 𝓞 K)} := by
    have heq : mkInt ((1 + s) / 2) ^ 2 - mkInt ((1 + s) / 2) =
        -(mkInt ((1 + s) / 2) * mkInt ((1 - s) / 2)) := by
      calc mkInt ((1 + s) / 2) ^ 2 - mkInt ((1 + s) / 2)
          = mkInt ((1 + s) / 2) * (mkInt ((1 + s) / 2) - 1) := by ring
        _ = mkInt ((1 + s) / 2) * (mkInt ((1 + s) / 2) -
              (mkInt ((1 + s) / 2) + mkInt ((1 - s) / 2))) := by rw [hsum]
        _ = -(mkInt ((1 + s) / 2) * mkInt ((1 - s) / 2)) := by ring
    rw [heq]
    exact Submodule.neg_mem _ hmul
  exact ⟨hsum, hmul, hsq⟩

private lemma splitFour_ne_top {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 4)
    {d₁ d₂ : ℤ} (hd₁sq : Squarefree d₁) (hd₂sq : Squarefree d₂)
    (hd₁1 : d₁ ≠ 1) (hd₂1 : d₂ ≠ 1) (hd₁₂ : d₁ ≠ d₂)
    (hd₁ : d₁ % 8 = 1) (hd₂ : d₂ % 8 = 1)
    {s₁ s₂ : K} (hs₁ : s₁ ^ 2 = (d₁ : K)) (hs₂ : s₂ ^ 2 = (d₂ : K)) :
    Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt ((1 + s₂) / 2)} ≠ ⊤ := by
  intro htop
  have hi₁ : IsIntegral ℤ ((1 - s₁) / 2) := isIntegral_half_one_sub (by omega) hs₁
  have hi₂ : IsIntegral ℤ ((1 - s₂) / 2) := isIntegral_half_one_sub (by omega) hs₂
  let w : 𝓞 K := mkInt ((1 - s₁) / 2) * mkInt ((1 - s₂) / 2)
  have h1 : (1 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt ((1 + s₂) / 2)} :=
    htop ▸ Submodule.mem_top
  have hw_mem : w ∈ Ideal.span {(2 : 𝓞 K)} := by
    have hmul₁ := (half_mul_complement_mem_two hd₁ hs₁).2.1
    have hmul₂ := (half_mul_complement_mem_two hd₂ hs₂).2.1
    have hle : Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt ((1 + s₂) / 2)} *
        Ideal.span {w} ≤ Ideal.span {(2 : 𝓞 K)} := by
      rw [Ideal.mul_le]
      intro x hx y hy
      rw [Ideal.mem_span_singleton] at hy
      rcases hy with ⟨r, rfl⟩
      rw [Ideal.mem_span_insert] at hx
      rcases hx with ⟨c, x', hx', rfl⟩
      rw [Ideal.mem_span_pair] at hx'
      rcases hx' with ⟨u₁, u₂, rfl⟩
      have h2 : (2 : 𝓞 K) * (w * r) ∈ Ideal.span {(2 : 𝓞 K)} :=
        Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      have ha₁ : mkInt ((1 + s₁) / 2) * w ∈ Ideal.span {(2 : 𝓞 K)} := by
        have : mkInt ((1 + s₁) / 2) * w =
            (mkInt ((1 + s₁) / 2) * mkInt ((1 - s₁) / 2)) * mkInt ((1 - s₂) / 2) := by
          dsimp [w]; ring
        rw [this]
        exact Ideal.mul_mem_right _ _ hmul₁
      have ha₂ : mkInt ((1 + s₂) / 2) * w ∈ Ideal.span {(2 : 𝓞 K)} := by
        have : mkInt ((1 + s₂) / 2) * w =
            (mkInt ((1 + s₂) / 2) * mkInt ((1 - s₂) / 2)) * mkInt ((1 - s₁) / 2) := by
          dsimp [w]; ring
        rw [this]
        exact Ideal.mul_mem_right _ _ hmul₂
      rw [show (c * 2 + (u₁ * mkInt ((1 + s₁) / 2) + u₂ * mkInt ((1 + s₂) / 2))) * (w * r) =
          c * ((2 : 𝓞 K) * (w * r)) + u₁ * (mkInt ((1 + s₁) / 2) * w) * r +
            u₂ * (mkInt ((1 + s₂) / 2) * w) * r by ring]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h2)
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ha₁)))
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ha₂))
    simpa using hle (Ideal.mul_mem_mul h1 (Ideal.subset_span rfl))
  rw [Ideal.mem_span_singleton] at hw_mem
  obtain ⟨z, hz⟩ := hw_mem
  have hz_int : IsIntegral ℤ ((1 - s₁ - s₂ + s₁ * s₂) / 8) := by
    have hzw : (2 : K) * algebraMap (𝓞 K) K z = algebraMap (𝓞 K) K w := by
      have h := congr_arg (algebraMap (𝓞 K) K) hz.symm
      simpa only [map_mul, map_ofNat] using h
    have hwK : algebraMap (𝓞 K) K w = ((1 - s₁) / 2) * ((1 - s₂) / 2) := by
      dsimp [w]
      simp only [map_mul, coe_mkInt hi₁, coe_mkInt hi₂]
    have hzK : algebraMap (𝓞 K) K z = (1 - s₁ - s₂ + s₁ * s₂) / 8 := by
      calc algebraMap (𝓞 K) K z = (2 * algebraMap (𝓞 K) K z) / 2 := by ring
        _ = algebraMap (𝓞 K) K w / 2 := by rw [hzw]
        _ = (((1 - s₁) / 2) * ((1 - s₂) / 2)) / 2 := by rw [hwK]
        _ = (1 - s₁ - s₂ + s₁ * s₂) / 8 := by ring
    rw [← hzK]
    exact z.2
  let g : ℤ := (Int.gcd d₁ d₂ : ℤ)
  have hg_nat : d₁.gcd d₂ ≠ 0 := by
    intro hg
    have := Int.gcd_eq_zero_iff.mp hg
    exact hd₁sq.ne_zero this.1
  have hg0 : g ≠ 0 := Int.ofNat_ne_zero.mpr hg_nat
  let d₃ : ℤ := (d₁ * d₂) / (g ^ 2)
  have hg_dvd₁ : g ∣ d₁ := Int.gcd_dvd_left d₁ d₂
  have hg_dvd₂ : g ∣ d₂ := Int.gcd_dvd_right d₁ d₂
  have hd₃_mul : d₃ * g ^ 2 = d₁ * d₂ := by
    have : g ^ 2 ∣ d₁ * d₂ := by
      rcases hg_dvd₁ with ⟨a, ha⟩
      rcases hg_dvd₂ with ⟨b, hb⟩
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    exact Int.ediv_mul_cancel this
  have hd₃sq : Squarefree d₃ := by
    have hd₁_sf : Squarefree (d₁ / g) := squarefree_div_left hd₁sq hg_dvd₁
    have hd₂_sf : Squarefree (d₂ / g) := squarefree_div_left hd₂sq hg_dvd₂
    have hcop : Nat.Coprime (d₁ / g).natAbs (d₂ / g).natAbs := by
      have hgcd : d₁.gcd d₂ = (g * (d₁ / g)).gcd (g * (d₂ / g)) := by
        rw [Int.mul_ediv_cancel' hg_dvd₁, Int.mul_ediv_cancel' hg_dvd₂]
      have hmul_g := Int.gcd_mul_left g (d₁ / g) (d₂ / g)
      have hg_nat_eq : g.natAbs = d₁.gcd d₂ := Int.natAbs_natCast (d₁.gcd d₂)
      rw [← hgcd, hg_nat_eq] at hmul_g
      have hg_pos : 0 < d₁.gcd d₂ := Nat.pos_of_ne_zero hg_nat
      have h1 : d₁.gcd d₂ * (d₁ / g).natAbs.gcd (d₂ / g).natAbs = d₁.gcd d₂ * 1 := by
        simpa [Int.gcd] using hmul_g.symm
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    have hd₃_eq : d₃ = (d₁ / g) * (d₂ / g) := by
      apply Int.eq_of_mul_eq_mul_right (pow_ne_zero 2 hg0)
      calc d₃ * g ^ 2 = d₁ * d₂ := hd₃_mul
        _ = (g * (d₁ / g)) * (g * (d₂ / g)) := by
            rw [Int.mul_ediv_cancel' hg_dvd₁, Int.mul_ediv_cancel' hg_dvd₂]
        _ = (d₁ / g) * (d₂ / g) * g ^ 2 := by ring
    rw [hd₃_eq]
    exact squarefree_mul_of_coprime hd₁_sf hd₂_sf hcop
  have hd₃1 : d₃ ≠ 1 := by
    intro h1
    rw [h1, one_mul] at hd₃_mul
    have ha1 : IsUnit (d₁ / g) := by
      have hprod1 : (d₁ / g) * (d₂ / g) = 1 := by
        apply Int.eq_of_mul_eq_mul_right (pow_ne_zero 2 hg0)
        calc (d₁ / g) * (d₂ / g) * g ^ 2
            = (g * (d₁ / g)) * (g * (d₂ / g)) := by ring
          _ = d₁ * d₂ := by rw [Int.mul_ediv_cancel' hg_dvd₁, Int.mul_ediv_cancel' hg_dvd₂]
          _ = 1 * g ^ 2 := by rw [one_mul, ← hd₃_mul]
      exact ⟨⟨d₁ / g, d₂ / g, hprod1, mul_comm (d₁ / g) (d₂ / g) ▸ hprod1⟩, rfl⟩
    rcases Int.isUnit_iff.mp ha1 with h | h
    · have hd1g : d₁ = g := by rw [← Int.mul_ediv_cancel' hg_dvd₁, h, mul_one]
      have hd10 : d₁ ≠ 0 := by rw [hd1g]; exact hg0
      have hd2g : d₂ = g := by
        have hdd : d₁ * d₂ = d₁ * d₁ := by
          calc d₁ * d₂ = g ^ 2 := hd₃_mul.symm
            _ = d₁ * d₁ := by rw [← hd1g, sq]
        exact (mul_left_cancel₀ hd10 hdd).trans hd1g
      exact hd₁₂ (hd1g.trans hd2g.symm)
    · have hd1g : d₁ = -g := by rw [← Int.mul_ediv_cancel' hg_dvd₁, h, mul_neg_one]
      have hd10 : d₁ ≠ 0 := by rw [hd1g]; exact neg_ne_zero.mpr hg0
      have hd2g : d₂ = -g := by
        have hdd : d₁ * d₂ = d₁ * d₁ := by
          calc d₁ * d₂ = g ^ 2 := hd₃_mul.symm
            _ = (-g) * (-g) := by ring
            _ = d₁ * d₁ := by rw [← hd1g]
        exact (mul_left_cancel₀ hd10 hdd).trans hd1g
      exact hd₁₂ (hd1g.trans hd2g.symm)
  let s₃ : K := s₁ * s₂ / (g : K)
  have hs₃ : s₃ ^ 2 = (d₃ : K) := by
    have hgK : (g : K) ≠ 0 := Int.cast_ne_zero.mpr hg0
    dsimp [s₃]
    rw [div_pow, mul_pow, hs₁, hs₂]
    have hd₃K : (d₃ : K) * (g : K) ^ 2 = (d₁ : K) * (d₂ : K) := by exact_mod_cast hd₃_mul
    field_simp [hgK]
    linear_combination -hd₃K
  have htr1 : Algebra.trace ℚ K (1 : K) = 4 := by
    have h1_map : (1 : K) = algebraMap ℚ K 1 := (map_one _).symm
    rw [h1_map, Algebra.trace_algebraMap, hK]
    norm_num
  have htr_s₁ : Algebra.trace ℚ K s₁ = 0 := trace_eq_zero_of_sq_int hd₁sq hd₁1 hs₁
  have htr_s₂ : Algebra.trace ℚ K s₂ = 0 := trace_eq_zero_of_sq_int hd₂sq hd₂1 hs₂
  have htr_s₃ : Algebra.trace ℚ K s₃ = 0 := trace_eq_zero_of_sq_int hd₃sq hd₃1 hs₃
  have htr_prod : Algebra.trace ℚ K (s₁ * s₂) = 0 := by
    have hmul : s₁ * s₂ = (g : ℚ) • s₃ := by
      have hgK : (g : K) ≠ 0 := Int.cast_ne_zero.mpr hg0
      dsimp [s₃]
      rw [Algebra.smul_def]
      simp only [eq_ratCast, Rat.cast_intCast]
      field_simp [hgK]
    rw [hmul, map_smul, htr_s₃, smul_zero]
  have htr_z : Algebra.trace ℚ K ((1 - s₁ - s₂ + s₁ * s₂) / 8) = 1 / 2 := by
    have hlin : (1 - s₁ - s₂ + s₁ * s₂) / 8 =
        (1 / 8 : ℚ) • ((1 : K) - s₁ - s₂ + s₁ * s₂) := by
      rw [Algebra.smul_def]
      simp only [eq_ratCast]
      push_cast
      ring
    rw [hlin, map_smul, map_add, map_sub, map_sub, htr1, htr_s₁, htr_s₂, htr_prod]
    norm_num
  have htr_int : IsIntegral ℤ (Algebra.trace ℚ K ((1 - s₁ - s₂ + s₁ * s₂) / 8)) :=
    Algebra.isIntegral_trace hz_int
  rw [htr_z] at htr_int
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr_int
  rw [eq_intCast] at hn
  have h2n : (2 : ℤ) * n = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * (n : ℚ) = 1)
  omega

private lemma splitFour_proof {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 4)
    {d₁ d₂ : ℤ} (hd₁sq : Squarefree d₁) (hd₂sq : Squarefree d₂)
    (hd₁1 : d₁ ≠ 1) (hd₂1 : d₂ ≠ 1) (hd₁₂ : d₁ ≠ d₂)
    (hd₁ : d₁ % 8 = 1) (hd₂ : d₂ % 8 = 1)
    {s₁ s₂ : K} (hs₁ : s₁ ^ 2 = (d₁ : K)) (hs₂ : s₂ ^ 2 = (d₂ : K)) :
    SplitFour s₁ s₂ := by
  dsimp [SplitFour]
  set P₁ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt ((1 + s₂) / 2)}
  set P₂ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt ((1 - s₂) / 2)}
  set P₃ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₁) / 2), mkInt ((1 + s₂) / 2)}
  set P₄ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₁) / 2), mkInt ((1 - s₂) / 2)}
  have h1_pair := half_mul_complement_mem_two hd₁ hs₁
  have h2_pair := half_mul_complement_mem_two hd₂ hs₂
  have hP₁₃ : P₁ * P₃ = Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₂) / 2)} :=
    ideal_span3_mul_span3 h1_pair.1 h1_pair.2.1
  have hP₂₄ : P₂ * P₄ = Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₂) / 2)} :=
    ideal_span3_mul_span3 h1_pair.1 h1_pair.2.1
  have hprod : P₁ * P₂ * P₃ * P₄ = Ideal.span {(2 : 𝓞 K)} := by
    calc P₁ * P₂ * P₃ * P₄ = (P₁ * P₃) * (P₂ * P₄) := by ring
      _ = Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₂) / 2)} *
            Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₂) / 2)} := by rw [hP₁₃, hP₂₄]
      _ = Ideal.span {(2 : 𝓞 K)} := ideal_span2_mul_span2 h2_pair.1 h2_pair.2.1
  have hne₁ : P₁ ≠ ⊤ :=
    splitFour_ne_top hK hd₁sq hd₂sq hd₁1 hd₂1 hd₁₂ hd₁ hd₂ hs₁ hs₂
  have hne₂ : P₂ ≠ ⊤ := by
    simpa [P₂, sub_eq_add_neg] using
      splitFour_ne_top hK hd₁sq hd₂sq hd₁1 hd₂1 hd₁₂ hd₁ hd₂ hs₁ (s₂ := -s₂) (by simpa using hs₂)
  have hne₃ : P₃ ≠ ⊤ := by
    simpa [P₃, sub_eq_add_neg] using
      splitFour_ne_top hK hd₁sq hd₂sq hd₁1 hd₂1 hd₁₂ hd₁ hd₂ (s₁ := -s₁) (by simpa using hs₁) hs₂
  have hne₄ : P₄ ≠ ⊤ := by
    simpa [P₄, sub_eq_add_neg] using
      splitFour_ne_top hK hd₁sq hd₂sq hd₁1 hd₂1 hd₁₂ hd₁ hd₂
        (s₁ := -s₁) (by simpa using hs₁) (s₂ := -s₂) (by simpa using hs₂)
  have hbot : ∀ {I : Ideal (𝓞 K)}, I ∣ Ideal.span {(2 : 𝓞 K)} → I ≠ ⊥ := by
    intro I hI hb
    obtain ⟨J, hJ⟩ := hI
    rw [hb, Ideal.bot_mul] at hJ
    have h2 : (2 : 𝓞 K) = 0 := by
      have hmem : (2 : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := hJ ▸ Ideal.subset_span rfl
      simpa using hmem
    have h2K : (2 : K) = 0 := by exact_mod_cast h2
    norm_num at h2K
  have h2_₁ : 2 ≤ Ideal.absNorm P₁ :=
    two_le_absNorm_of_ne_bot_ne_top (hbot ⟨P₂ * P₃ * P₄, by rw [← hprod]; ring⟩) hne₁
  have h2_₂ : 2 ≤ Ideal.absNorm P₂ :=
    two_le_absNorm_of_ne_bot_ne_top (hbot ⟨P₁ * P₃ * P₄, by rw [← hprod]; ring⟩) hne₂
  have h2_₃ : 2 ≤ Ideal.absNorm P₃ :=
    two_le_absNorm_of_ne_bot_ne_top (hbot ⟨P₁ * P₂ * P₄, by rw [← hprod]; ring⟩) hne₃
  have h2_₄ : 2 ≤ Ideal.absNorm P₄ :=
    two_le_absNorm_of_ne_bot_ne_top (hbot ⟨P₁ * P₂ * P₃, by rw [← hprod]; ring⟩) hne₄
  have hnorm_prod : Ideal.absNorm P₁ * Ideal.absNorm P₂ * Ideal.absNorm P₃ * Ideal.absNorm P₄ = 16 := by
    have hn := congr_arg Ideal.absNorm hprod
    simpa [Ideal.absNorm.map_mul, absNorm_two_span hK] using hn
  have h12_ge : 4 ≤ Ideal.absNorm P₁ * Ideal.absNorm P₂ := by nlinarith
  have h34_ge : 4 ≤ Ideal.absNorm P₃ * Ideal.absNorm P₄ := by nlinarith
  have h12_eq : Ideal.absNorm P₁ * Ideal.absNorm P₂ = 4 := by nlinarith
  have h34_eq : Ideal.absNorm P₃ * Ideal.absNorm P₄ = 4 := by nlinarith
  have ha₁ : Ideal.absNorm P₁ = 2 := by nlinarith
  have ha₂ : Ideal.absNorm P₂ = 2 := by nlinarith
  have ha₃ : Ideal.absNorm P₃ = 2 := by nlinarith
  have ha₄ : Ideal.absNorm P₄ = 2 := by nlinarith
  have hm₁ : P₁.IsMaximal := isMaximal_of_absNorm_eq_two ha₁
  have hm₂ : P₂.IsMaximal := isMaximal_of_absNorm_eq_two ha₂
  have hm₃ : P₃.IsMaximal := isMaximal_of_absNorm_eq_two ha₃
  have hm₄ : P₄.IsMaximal := isMaximal_of_absNorm_eq_two ha₄
  have hne_pair₁ : ∀ (Q : Ideal (𝓞 K)), Q ≠ ⊤ →
      mkInt ((1 + s₁) / 2) ∈ Q → mkInt ((1 - s₁) / 2) ∈ Q → False := by
    intro Q hQt h1 h2
    have h1mem : (1 : 𝓞 K) ∈ Q := by rw [← h1_pair.1]; exact Q.add_mem h1 h2
    exact hQt (Ideal.eq_top_of_isUnit_mem Q h1mem isUnit_one)
  have hne_pair₂ : ∀ (Q : Ideal (𝓞 K)), Q ≠ ⊤ →
      mkInt ((1 + s₂) / 2) ∈ Q → mkInt ((1 - s₂) / 2) ∈ Q → False := by
    intro Q hQt h1 h2
    have h1mem : (1 : 𝓞 K) ∈ Q := by rw [← h2_pair.1]; exact Q.add_mem h1 h2
    exact hQt (Ideal.eq_top_of_isUnit_mem Q h1mem isUnit_one)
  refine ⟨hm₁, hm₂, hm₃, hm₄, ?_, ?_, ?_, ?_, ?_, ?_, ha₁, ha₂, ha₃, ha₄, hprod.symm⟩
  · intro heq; exact hne_pair₂ P₁ hne₁ (Ideal.subset_span (Or.inr (Or.inr rfl))) (heq ▸ Ideal.subset_span (Or.inr (Or.inr rfl)))
  · intro heq; exact hne_pair₁ P₁ hne₁ (Ideal.subset_span (Or.inr (Or.inl rfl))) (heq ▸ Ideal.subset_span (Or.inr (Or.inl rfl)))
  · intro heq; exact hne_pair₁ P₁ hne₁ (Ideal.subset_span (Or.inr (Or.inl rfl))) (heq ▸ Ideal.subset_span (Or.inr (Or.inl rfl)))
  · intro heq; exact hne_pair₁ P₂ hne₂ (Ideal.subset_span (Or.inr (Or.inl rfl))) (heq ▸ Ideal.subset_span (Or.inr (Or.inl rfl)))
  · intro heq; exact hne_pair₁ P₂ hne₂ (Ideal.subset_span (Or.inr (Or.inl rfl))) (heq ▸ Ideal.subset_span (Or.inr (Or.inl rfl)))
  · intro heq; exact hne_pair₂ P₃ hne₃ (Ideal.subset_span (Or.inr (Or.inr rfl))) (heq ▸ Ideal.subset_span (Or.inr (Or.inr rfl)))

private lemma span2_half_ne_top {K : Type} [Field K] [NumberField K]
    {d₁ : ℤ} (hd₁sq : Squarefree d₁) (hd₁1 : d₁ ≠ 1) (hd₁ : d₁ % 8 = 1)
    {s₁ : K} (hs₁ : s₁ ^ 2 = (d₁ : K)) :
    Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2)} ≠ ⊤ := by
  intro htop
  have hi₂ : IsIntegral ℤ ((1 - s₁) / 2) := isIntegral_half_one_sub (by omega) hs₁
  have hmul := (half_mul_complement_mem_two hd₁ hs₁).2.1
  have h1 : (1 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2)} := htop ▸ Submodule.mem_top
  have hle : Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2)} * Ideal.span {mkInt ((1 - s₁) / 2)} ≤
      Ideal.span {(2 : 𝓞 K)} := by
    rw [Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_span_singleton] at hy
    rcases hy with ⟨r, rfl⟩
    rw [Ideal.mem_span_pair] at hx
    rcases hx with ⟨c₁, c₂, rfl⟩
    rw [show (c₁ * 2 + c₂ * mkInt ((1 + s₁) / 2)) * (mkInt ((1 - s₁) / 2) * r) =
        (2 : 𝓞 K) * (c₁ * mkInt ((1 - s₁) / 2) * r) +
          c₂ * (mkInt ((1 + s₁) / 2) * mkInt ((1 - s₁) / 2)) * r by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hmul))
  have hmem : mkInt ((1 - s₁) / 2) ∈ Ideal.span {(2 : 𝓞 K)} := by
    simpa using hle (Ideal.mul_mem_mul h1 (Ideal.subset_span rfl))
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨z, hz⟩ := hmem
  have hz_int : IsIntegral ℤ ((1 / 4 : ℚ) + (-1 / 4 : ℚ) * s₁) := by
    have h2z : (2 : K) * algebraMap (𝓞 K) K z = (1 - s₁) / 2 := by
      have h := congr_arg (algebraMap (𝓞 K) K) hz.symm
      simpa only [map_mul, map_ofNat, coe_mkInt hi₂] using h
    have hzK : algebraMap (𝓞 K) K z = ((1 / 4 : ℚ) : K) + ((-1 / 4 : ℚ) : K) * s₁ := by
      push_cast
      linear_combination h2z / 2
    rw [← hzK]
    exact z.2
  apply not_isIntegral_linear hd₁sq hd₁1 hs₁ (1 / 4) (-1 / 4) (by norm_num) _ hz_int
  rintro ⟨n, hn⟩
  have : (2 : ℤ) * n = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * n = 1)
  omega

private lemma splitTwo_proof {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 4)
    {d₁ d₂ : ℤ} (hd₁sq : Squarefree d₁) (hd₁1 : d₁ ≠ 1) (hd₁ : d₁ % 8 = 1)
    (hd₂ : d₂ % 8 = 5)
    {s₁ s₂ : K} (hs₁ : s₁ ^ 2 = (d₁ : K)) (hs₂ : s₂ ^ 2 = (d₂ : K)) :
    SplitTwo s₁ := by
  dsimp [SplitTwo]
  set P₁ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2)}
  set P₂ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₁) / 2)}
  have h1_pair := half_mul_complement_mem_two hd₁ hs₁
  have hprod : P₁ * P₂ = Ideal.span {(2 : 𝓞 K)} :=
    ideal_span2_mul_span2 h1_pair.1 h1_pair.2.1
  have hne₁ : P₁ ≠ ⊤ := span2_half_ne_top hd₁sq hd₁1 hd₁ hs₁
  have hne₂ : P₂ ≠ ⊤ := by
    simpa [P₂, sub_eq_add_neg] using
      span2_half_ne_top hd₁sq hd₁1 hd₁ (s₁ := -s₁) (by simpa using hs₁)
  have hbot : ∀ {I : Ideal (𝓞 K)}, I ∣ Ideal.span {(2 : 𝓞 K)} → I ≠ ⊥ := by
    intro I hI hb
    obtain ⟨J, hJ⟩ := hI
    rw [hb, Ideal.bot_mul] at hJ
    have h2 : (2 : K) = 0 := by
      have hmem : (2 : 𝓞 K) = 0 := by
        have hm : (2 : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := hJ ▸ Ideal.subset_span rfl
        simpa using hm
      exact_mod_cast hmem
    norm_num at h2
  have h2_₁ : 2 ≤ Ideal.absNorm P₁ :=
    two_le_absNorm_of_ne_bot_ne_top (hbot ⟨P₂, hprod.symm⟩) hne₁
  have h2_₂ : 2 ≤ Ideal.absNorm P₂ :=
    two_le_absNorm_of_ne_bot_ne_top (hbot ⟨P₁, by rw [← hprod, mul_comm]⟩) hne₂
  have hn := congr_arg Ideal.absNorm hprod
  rw [Ideal.absNorm.map_mul, absNorm_two_span hK] at hn
  have hne_two₁ : Ideal.absNorm P₁ ≠ 2 := fun h2 =>
    not_absNorm_two_of_mod8_five hd₂ hs₂ h2 (Ideal.subset_span (Or.inl rfl))
  have hne_two₂ : Ideal.absNorm P₂ ≠ 2 := fun h2 =>
    not_absNorm_two_of_mod8_five hd₂ hs₂ h2 (Ideal.subset_span (Or.inl rfl))
  have ha₁ : Ideal.absNorm P₁ = 4 := by
    have hge1 : 3 ≤ Ideal.absNorm P₁ := by omega
    have hge2 : 3 ≤ Ideal.absNorm P₂ := by omega
    have hle1 : Ideal.absNorm P₁ ≤ 5 := by nlinarith
    have hne3 : Ideal.absNorm P₁ ≠ 3 := by intro h; rw [h] at hn; omega
    have hne5 : Ideal.absNorm P₁ ≠ 5 := by intro h; rw [h] at hn; omega
    omega
  have ha₂ : Ideal.absNorm P₂ = 4 := by nlinarith
  have hm₁ : P₁.IsMaximal :=
    isMaximal_of_absNorm_four_of_mod8_five hd₂ hs₂ ha₁ (Ideal.subset_span (Or.inl rfl))
  have hm₂ : P₂.IsMaximal :=
    isMaximal_of_absNorm_four_of_mod8_five hd₂ hs₂ ha₂ (Ideal.subset_span (Or.inl rfl))
  have hne : P₁ ≠ P₂ := by
    intro heq
    have h1m : (1 : 𝓞 K) ∈ P₁ := by
      rw [← h1_pair.1]
      exact P₁.add_mem (Ideal.subset_span (Or.inr rfl)) (heq ▸ Ideal.subset_span (Or.inr rfl))
    exact hne₁ (Ideal.eq_top_of_isUnit_mem P₁ h1m isUnit_one)
  exact ⟨hm₁, hm₂, hne, ha₁, ha₂, hprod.symm⟩

private lemma isIntegral_pi {K : Type} [Field K] [Algebra ℚ K]
    (d₂ : ℤ) {s₂ : K} (hs₂ : s₂ ^ 2 = (d₂ : K)) :
    IsIntegral ℤ (if (2 : ℤ) ∣ d₂ then s₂ else 1 + s₂) := by
  have hs_int : IsIntegral ℤ s₂ := by
    refine ⟨X ^ 2 - C d₂, monic_X_sq_sub_C d₂, ?_⟩
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eq_intCast, hs₂, sub_self]
  split_ifs
  · exact hs_int
  · exact isIntegral_one.add hs_int

private lemma ramify_pi_sq {K : Type} [Field K] [NumberField K]
    {d₂ : ℤ} (hd₂sq : Squarefree d₂) (hd₂4 : d₂ % 4 ≠ 1) {s₂ : K} (hs₂ : s₂ ^ 2 = (d₂ : K)) :
    Ideal.span {(2 : 𝓞 K), mkInt (if (2 : ℤ) ∣ d₂ then s₂ else 1 + s₂)} ^ 2 =
      Ideal.span {(2 : 𝓞 K)} := by
  let π : K := if (2 : ℤ) ∣ d₂ then s₂ else 1 + s₂
  have hπ_int : IsIntegral ℤ π := isIntegral_pi d₂ hs₂
  by_cases heven : (2 : ℤ) ∣ d₂
  · have hπ_eq : π = s₂ := if_pos heven
    obtain ⟨m', hm'⟩ := heven
    have hm'_odd : m' % 2 = 1 := by
      by_contra h
      have h2m : (2 : ℤ) ∣ m' := by omega
      obtain ⟨r, rfl⟩ := h2m
      have hdvd4 : (2 : ℤ) * 2 ∣ d₂ := ⟨r, by linarith⟩
      exact (by decide : ¬ IsUnit (2 : ℤ)) (hd₂sq 2 hdvd4)
    have hπ2 : mkInt π ^ 2 = (2 : 𝓞 K) * (m' : 𝓞 K) := by
      apply ringOfInt_ext
      simp only [map_pow, map_mul, map_ofNat, map_intCast, coe_mkInt hπ_int]
      rw [hπ_eq, hs₂]
      exact_mod_cast hm'
    apply le_antisymm
    · rw [sq, Ideal.mul_le]
      intro x hx y hy
      rw [Ideal.mem_span_pair] at hx hy
      rcases hx with ⟨c₁, c₂, rfl⟩
      rcases hy with ⟨d₁, d₂', rfl⟩
      rw [show (c₁ * 2 + c₂ * mkInt π) * (d₁ * 2 + d₂' * mkInt π) =
          (2 : 𝓞 K) * (2 * c₁ * d₁ + c₁ * d₂' * mkInt π + d₁ * c₂ * mkInt π) +
            (c₂ * d₂') * mkInt π ^ 2 by ring, hπ2,
        show (2 : 𝓞 K) * (2 * c₁ * d₁ + c₁ * d₂' * mkInt π + d₁ * c₂ * mkInt π) +
          c₂ * d₂' * (2 * ↑m') =
          (2 : 𝓞 K) * (2 * c₁ * d₁ + c₁ * d₂' * mkInt π + d₁ * c₂ * mkInt π + c₂ * d₂' * m') by ring]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_singleton_le_iff_mem]
      have h2m : (2 : 𝓞 K) * 2 ∈ Ideal.span {(2 : 𝓞 K), mkInt π} ^ 2 := by
        rw [sq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl))
      have hπm : mkInt π ^ 2 ∈ Ideal.span {(2 : 𝓞 K), mkInt π} ^ 2 := by
        rw [sq, sq (mkInt π)]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inr rfl))
      rw [hπ2] at hπm
      let q : ℤ := (1 - m') / 2
      have hcomb : (2 : 𝓞 K) = ((2 : 𝓞 K) * 2) * (q : 𝓞 K) + ((2 : 𝓞 K) * (m' : 𝓞 K)) := by
        exact_mod_cast (by omega : (2 : ℤ) = 2 * 2 * q + 2 * m')
      have hmem := Ideal.add_mem (Ideal.span {(2 : 𝓞 K), mkInt π} ^ 2)
        (Ideal.mul_mem_right (q : 𝓞 K) _ h2m) hπm
      rwa [← hcomb] at hmem
  · have hπ_eq : π = 1 + s₂ := if_neg heven
    have hd₂_mod4 : d₂ % 4 = 3 := by omega
    let t : ℤ := (d₂ - 1) / 2
    have ht_odd : t % 2 = 1 := by omega
    have hπ2 : mkInt π ^ 2 = (2 : 𝓞 K) * mkInt π + (2 : 𝓞 K) * (t : 𝓞 K) := by
      apply ringOfInt_ext
      simp only [map_pow, map_add, map_mul, map_ofNat, map_intCast, coe_mkInt hπ_int]
      rw [hπ_eq]
      have htK : (t : K) * 2 = (d₂ : K) - 1 := by
        have h := congr_arg (Int.cast : ℤ → K) (by omega : t * 2 = d₂ - 1)
        simpa using h
      calc (1 + s₂) ^ 2 = 2 * (1 + s₂) + (s₂ ^ 2 - 1) := by ring
        _ = 2 * (1 + s₂) + ((d₂ : K) - 1) := by rw [hs₂]
        _ = 2 * (1 + s₂) + 2 * (t : K) := by rw [← htK]; ring
    apply le_antisymm
    · rw [sq, Ideal.mul_le]
      intro x hx y hy
      rw [Ideal.mem_span_pair] at hx hy
      rcases hx with ⟨c₁, c₂, rfl⟩
      rcases hy with ⟨d₁, d₂', rfl⟩
      have h2t : mkInt π ^ 2 ∈ Ideal.span {(2 : 𝓞 K)} := by
        rw [hπ2]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
      rw [show (c₁ * 2 + c₂ * mkInt π) * (d₁ * 2 + d₂' * mkInt π) =
          (2 : 𝓞 K) * (2 * c₁ * d₁ + c₁ * d₂' * mkInt π + d₁ * c₂ * mkInt π) +
            (c₂ * d₂') * mkInt π ^ 2 by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
        (Ideal.mul_mem_left _ _ h2t)
    · rw [Ideal.span_singleton_le_iff_mem]
      have h2m : (2 : 𝓞 K) * 2 ∈ Ideal.span {(2 : 𝓞 K), mkInt π} ^ 2 := by
        rw [sq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl))
      have h2π : (2 : 𝓞 K) * mkInt π ∈ Ideal.span {(2 : 𝓞 K), mkInt π} ^ 2 := by
        rw [sq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl))
      have hπm : mkInt π ^ 2 ∈ Ideal.span {(2 : 𝓞 K), mkInt π} ^ 2 := by
        rw [sq, sq (mkInt π)]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inr rfl))
      have h2t_mem : (2 : 𝓞 K) * (t : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K), mkInt π} ^ 2 := by
        have : (2 : 𝓞 K) * (t : 𝓞 K) = mkInt π ^ 2 - (2 : 𝓞 K) * mkInt π := by rw [hπ2]; ring
        rw [this]
        exact Ideal.sub_mem _ hπm h2π
      let q : ℤ := (1 - t) / 2
      have hcomb : (2 : 𝓞 K) = ((2 : 𝓞 K) * 2) * (q : 𝓞 K) + ((2 : 𝓞 K) * (t : 𝓞 K)) := by
        exact_mod_cast (by omega : (2 : ℤ) = 2 * 2 * q + 2 * t)
      have hmem := Ideal.add_mem (Ideal.span {(2 : 𝓞 K), mkInt π} ^ 2)
        (Ideal.mul_mem_right (q : 𝓞 K) _ h2m) h2t_mem
      rwa [← hcomb] at hmem

private lemma ramifyTwoSplit_ne_top {K : Type} [Field K] [NumberField K]
    {d₁ d₂ : ℤ} (hd₁sq : Squarefree d₁) (hd₂sq : Squarefree d₂)
    (hd₁1 : d₁ ≠ 1) (hd₁ : d₁ % 8 = 1) (hd₂4 : d₂ % 4 ≠ 1)
    {s₁ s₂ : K} (hs₁ : s₁ ^ 2 = (d₁ : K)) (hs₂ : s₂ ^ 2 = (d₂ : K)) :
    let π : K := if (2 : ℤ) ∣ d₂ then s₂ else 1 + s₂
    Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt π} ≠ ⊤ := by
  intro π htop
  have hi₁ : IsIntegral ℤ ((1 - s₁) / 2) := isIntegral_half_one_sub (by omega) hs₁
  have hmul₁ := (half_mul_complement_mem_two hd₁ hs₁).2.1
  have hπ_int := isIntegral_pi d₂ hs₂
  by_cases heven : (2 : ℤ) ∣ d₂
  · have hπ_eq : π = s₂ := if_pos heven
    obtain ⟨m', hm'⟩ := heven
    have hm'_odd : m' % 2 = 1 := by
      by_contra h
      have h2m : (2 : ℤ) ∣ m' := by omega
      obtain ⟨r, rfl⟩ := h2m
      exact (by decide : ¬ IsUnit (2 : ℤ)) (hd₂sq 2 ⟨r, by linarith⟩)
    have hs₂_int : IsIntegral ℤ s₂ :=
      ⟨X ^ 2 - C d₂, monic_X_sq_sub_C d₂, by rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eq_intCast, hs₂, sub_self]⟩
    let w : 𝓞 K := mkInt ((1 - s₁) / 2) * mkInt s₂
    have hw_mem : w ∈ Ideal.span {(2 : 𝓞 K)} := by
      have h1 : (1 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt π} :=
        htop ▸ Submodule.mem_top
      have hle : Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt π} * Ideal.span {w} ≤
          Ideal.span {(2 : 𝓞 K)} := by
        rw [Ideal.mul_le]
        intro x hx y hy
        rw [Ideal.mem_span_singleton] at hy
        rcases hy with ⟨r, rfl⟩
        rw [Ideal.mem_span_insert] at hx
        rcases hx with ⟨c, x', hx', rfl⟩
        rw [Ideal.mem_span_pair] at hx'
        rcases hx' with ⟨u₁, u₂, rfl⟩
        have ha₁ : mkInt ((1 + s₁) / 2) * w ∈ Ideal.span {(2 : 𝓞 K)} := by
          have : mkInt ((1 + s₁) / 2) * w =
              (mkInt ((1 + s₁) / 2) * mkInt ((1 - s₁) / 2)) * mkInt s₂ := by
            dsimp [w]; ring
          rw [this]
          exact Ideal.mul_mem_right _ _ hmul₁
        have hπw : mkInt π * w ∈ Ideal.span {(2 : 𝓞 K)} := by
          have heq : mkInt π * w = (2 : 𝓞 K) * (m' : 𝓞 K) * mkInt ((1 - s₁) / 2) := by
            apply ringOfInt_ext
            dsimp [w]
            simp only [map_mul, map_ofNat, map_intCast]
            rw [coe_mkInt hπ_int, coe_mkInt hi₁, coe_mkInt hs₂_int, if_pos ⟨m', hm'⟩]
            calc s₂ * ((1 - s₁) / 2 * s₂) = s₂ ^ 2 * ((1 - s₁) / 2) := by ring
              _ = (d₂ : K) * ((1 - s₁) / 2) := by rw [hs₂]
              _ = 2 * (m' : K) * ((1 - s₁) / 2) := by rw [show (d₂ : K) = 2 * m' by exact_mod_cast hm']
          rw [heq]
          exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
        rw [show (c * 2 + (u₁ * mkInt ((1 + s₁) / 2) + u₂ * mkInt π)) * (w * r) =
            c * ((2 : 𝓞 K) * (w * r)) + u₁ * (mkInt ((1 + s₁) / 2) * w) * r +
              u₂ * (mkInt π * w) * r by ring]
        exact Ideal.add_mem _ (Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
          (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ha₁)))
          (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hπw))
      simpa using hle (Ideal.mul_mem_mul h1 (Ideal.subset_span rfl))
    rw [Ideal.mem_span_singleton] at hw_mem
    obtain ⟨z, hz⟩ := hw_mem
    have hz2_int : IsIntegral ℤ (algebraMap (𝓞 K) K z ^ 2) :=
      IsIntegral.pow (NumberField.RingOfIntegers.isIntegral_coe z) 2
    have hz2_eq : algebraMap (𝓞 K) K z ^ 2 =
        ((((1 + d₁) * m' : ℤ) / 8 : ℚ) : K) + (((-m' : ℤ) / 4 : ℚ) : K) * s₁ := by
      have h2z : (2 : K) * algebraMap (𝓞 K) K z = algebraMap (𝓞 K) K w := by
        have h := congr_arg (algebraMap (𝓞 K) K) hz.symm
        simpa only [map_mul, map_ofNat] using h
      have hwK : algebraMap (𝓞 K) K w = ((1 - s₁) / 2) * s₂ := by
        dsimp [w]
        simp only [map_mul, coe_mkInt hi₁, coe_mkInt hs₂_int]
      have hzK : algebraMap (𝓞 K) K z = ((1 - s₁) * s₂) / 4 := by
        calc algebraMap (𝓞 K) K z = (2 * algebraMap (𝓞 K) K z) / 2 := by ring
          _ = algebraMap (𝓞 K) K w / 2 := by rw [h2z]
          _ = (((1 - s₁) / 2) * s₂) / 2 := by rw [hwK]
          _ = ((1 - s₁) * s₂) / 4 := by ring
      rw [hzK]
      push_cast
      have hmK : (d₂ : K) = 2 * (m' : K) := by exact_mod_cast hm'
      calc (((1 - s₁) * s₂) / 4) ^ 2
          = ((1 - 2 * s₁ + s₁ ^ 2) * s₂ ^ 2) / 16 := by ring
        _ = ((1 - 2 * s₁ + (d₁ : K)) * (2 * (m' : K))) / 16 := by rw [hs₁, hs₂, hmK]
        _ = ((1 + (d₁ : K)) * (m' : K)) / 8 + (-(m' : K) / 4) * s₁ := by ring
    rw [hz2_eq] at hz2_int
    apply not_isIntegral_linear hd₁sq hd₁1 hs₁ (((1 + d₁) * m' : ℤ) / 8) ((-m' : ℤ) / 4)
      (by
        intro h0
        have hm0 : (-m' : ℚ) / 4 = 0 := h0
        have hm0' : (-m' : ℚ) = 0 := by linarith
        have hm'0 : (-m' : ℤ) = 0 := by exact_mod_cast hm0'
        omega) _ hz2_int
    rintro ⟨n, hn⟩
    have h4n : (4 : ℤ) * n = (1 + d₁) * m' := by
      exact_mod_cast (by linarith : (4 : ℚ) * n = ((1 + d₁) * m' : ℤ))
    have hd1_m : (1 + d₁) % 4 = 2 := by omega
    have hmul_m : ((1 + d₁) * m') % 4 = 2 := by
      have hm4 : m' % 4 = 1 ∨ m' % 4 = 3 := by omega
      rcases hm4 with h | h <;> rw [Int.mul_emod, hd1_m, h] <;> norm_num
    omega
  · have hπ_eq : π = 1 + s₂ := if_neg heven
    have hd₂_mod4 : d₂ % 4 = 3 := by omega
    have hs₂_int : IsIntegral ℤ (1 - s₂) := by
      have hs : IsIntegral ℤ s₂ :=
        ⟨X ^ 2 - C d₂, monic_X_sq_sub_C d₂, by rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eq_intCast, hs₂, sub_self]⟩
      exact isIntegral_one.sub hs
    let w : 𝓞 K := mkInt ((1 - s₁) / 2) * mkInt (1 - s₂)
    have hw_mem : w ∈ Ideal.span {(2 : 𝓞 K)} := by
      have h1 : (1 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt π} :=
        htop ▸ Submodule.mem_top
      have hle : Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt π} * Ideal.span {w} ≤
          Ideal.span {(2 : 𝓞 K)} := by
        rw [Ideal.mul_le]
        intro x hx y hy
        rw [Ideal.mem_span_singleton] at hy
        rcases hy with ⟨r, rfl⟩
        rw [Ideal.mem_span_insert] at hx
        rcases hx with ⟨c, x', hx', rfl⟩
        rw [Ideal.mem_span_pair] at hx'
        rcases hx' with ⟨u₁, u₂, rfl⟩
        have ha₁ : mkInt ((1 + s₁) / 2) * w ∈ Ideal.span {(2 : 𝓞 K)} := by
          have : mkInt ((1 + s₁) / 2) * w =
              (mkInt ((1 + s₁) / 2) * mkInt ((1 - s₁) / 2)) * mkInt (1 - s₂) := by
            dsimp [w]; ring
          rw [this]
          exact Ideal.mul_mem_right _ _ hmul₁
        have hπw : mkInt π * w ∈ Ideal.span {(2 : 𝓞 K)} := by
          let q : ℤ := (1 - d₂) / 2
          have hq : 2 * q = 1 - d₂ := by omega
          have heq : mkInt π * w = (2 : 𝓞 K) * (q : 𝓞 K) * mkInt ((1 - s₁) / 2) := by
            apply ringOfInt_ext
            dsimp [w]
            simp only [map_mul, map_ofNat, map_intCast]
            rw [coe_mkInt hπ_int, coe_mkInt hi₁, coe_mkInt hs₂_int, if_neg heven]
            have hqK : (q : K) * 2 = 1 - (d₂ : K) := by
              have h := congr_arg (Int.cast : ℤ → K) (by linarith : q * 2 = 1 - d₂)
              simpa using h
            calc (1 + s₂) * ((1 - s₁) / 2 * (1 - s₂))
                = (1 - s₂ ^ 2) * ((1 - s₁) / 2) := by ring
              _ = (1 - (d₂ : K)) * ((1 - s₁) / 2) := by rw [hs₂]
              _ = 2 * (q : K) * ((1 - s₁) / 2) := by rw [← hqK]; ring
          rw [heq]
          exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
        rw [show (c * 2 + (u₁ * mkInt ((1 + s₁) / 2) + u₂ * mkInt π)) * (w * r) =
            c * ((2 : 𝓞 K) * (w * r)) + u₁ * (mkInt ((1 + s₁) / 2) * w) * r +
              u₂ * (mkInt π * w) * r by ring]
        exact Ideal.add_mem _ (Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
          (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ha₁)))
          (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hπw))
      simpa using hle (Ideal.mul_mem_mul h1 (Ideal.subset_span rfl))
    rw [Ideal.mem_span_singleton] at hw_mem
    obtain ⟨z, hz⟩ := hw_mem
    let c_el : 𝓞 K := mkInt ((1 - s₁) / 2) * z - z ^ 2
    have hc_int : IsIntegral ℤ (algebraMap (𝓞 K) K c_el) := c_el.2
    have hc_eq : algebraMap (𝓞 K) K c_el =
        ((((1 + d₁) * (1 - d₂) : ℤ) / 16 : ℚ) : K) + (((-(1 - d₂) : ℤ) / 8 : ℚ) : K) * s₁ := by
      have h2z : (2 : K) * algebraMap (𝓞 K) K z = algebraMap (𝓞 K) K w := by
        have h := congr_arg (algebraMap (𝓞 K) K) hz.symm
        simpa only [map_mul, map_ofNat] using h
      have hwK : algebraMap (𝓞 K) K w = ((1 - s₁) / 2) * (1 - s₂) := by
        dsimp [w]
        simp only [map_mul, coe_mkInt hi₁, coe_mkInt hs₂_int]
      have hzK : algebraMap (𝓞 K) K z = ((1 - s₁) * (1 - s₂)) / 4 := by
        calc algebraMap (𝓞 K) K z = (2 * algebraMap (𝓞 K) K z) / 2 := by ring
          _ = algebraMap (𝓞 K) K w / 2 := by rw [h2z]
          _ = (((1 - s₁) / 2) * (1 - s₂)) / 2 := by rw [hwK]
          _ = ((1 - s₁) * (1 - s₂)) / 4 := by ring
      have hca : algebraMap (𝓞 K) K c_el = ((1 - s₁) / 2) * algebraMap (𝓞 K) K z -
          algebraMap (𝓞 K) K z ^ 2 := by
        dsimp [c_el]
        simp only [map_sub, map_mul, map_pow, coe_mkInt hi₁]
      rw [hca, hzK]
      push_cast
      calc ((1 - s₁) / 2) * (((1 - s₁) * (1 - s₂)) / 4) - (((1 - s₁) * (1 - s₂)) / 4) ^ 2
          = ((1 - s₁) ^ 2 * (1 - s₂ ^ 2)) / 16 := by ring
        _ = ((1 - 2 * s₁ + s₁ ^ 2) * (1 - s₂ ^ 2)) / 16 := by ring
        _ = ((1 - 2 * s₁ + (d₁ : K)) * (1 - (d₂ : K))) / 16 := by rw [hs₁, hs₂]
        _ = ((1 + (d₁ : K)) * (1 - (d₂ : K))) / 16 + (-(1 - (d₂ : K)) / 8) * s₁ := by ring
    rw [hc_eq] at hc_int
    apply not_isIntegral_linear hd₁sq hd₁1 hs₁ (((1 + d₁) * (1 - d₂) : ℤ) / 16)
      ((-(1 - d₂) : ℤ) / 8) (by
        intro h0
        have hd0' : ((-(1 - d₂) : ℤ) : ℚ) = 0 := by linarith [h0]
        have hd0'' : -(1 - d₂) = 0 := by exact_mod_cast hd0'
        omega) _ hc_int
    rintro ⟨n, hn⟩
    have h8n : (8 : ℤ) * n = (1 + d₁) * (1 - d₂) := by
      exact_mod_cast (by linarith : (8 : ℚ) * n = ((1 + d₁) * (1 - d₂) : ℤ))
    have h1 : (1 + d₁) % 8 = 2 := by omega
    have h2 : (1 - d₂) % 8 = 2 ∨ (1 - d₂) % 8 = 6 := by omega
    have hmod : ((1 + d₁) * (1 - d₂)) % 8 = 4 := by
      rcases h2 with h | h <;> rw [Int.mul_emod, h1, h] <;> norm_num
    omega

private lemma ramifyTwoSplit_proof {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 4)
    {d₁ d₂ : ℤ} (hd₁sq : Squarefree d₁) (hd₂sq : Squarefree d₂)
    (hd₁1 : d₁ ≠ 1) (hd₁ : d₁ % 8 = 1) (hd₂4 : d₂ % 4 ≠ 1)
    {s₁ s₂ : K} (hs₁ : s₁ ^ 2 = (d₁ : K)) (hs₂ : s₂ ^ 2 = (d₂ : K)) :
    RamifyTwoSplit s₁ d₂ s₂ := by
  dsimp [RamifyTwoSplit]
  set π : K := if (2 : ℤ) ∣ d₂ then s₂ else 1 + s₂
  set P₁ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt π}
  set P₂ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₁) / 2), mkInt π}
  have h1_pair := half_mul_complement_mem_two hd₁ hs₁
  have hπ_sq : Ideal.span {(2 : 𝓞 K), mkInt π} ^ 2 = Ideal.span {(2 : 𝓞 K)} :=
    ramify_pi_sq hd₂sq hd₂4 hs₂
  have hP₁_sq : P₁ ^ 2 = Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2)} :=
    ideal_span3_sq h1_pair.2.2 hπ_sq
  have hP₂_sq : P₂ ^ 2 = Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₁) / 2)} := by
    have hsq₂ : mkInt ((1 - s₁) / 2) ^ 2 - mkInt ((1 - s₁) / 2) ∈ Ideal.span {(2 : 𝓞 K)} := by
      have heq : mkInt ((1 - s₁) / 2) ^ 2 - mkInt ((1 - s₁) / 2) =
          -(mkInt ((1 + s₁) / 2) * mkInt ((1 - s₁) / 2)) := by
        calc mkInt ((1 - s₁) / 2) ^ 2 - mkInt ((1 - s₁) / 2)
            = mkInt ((1 - s₁) / 2) * (mkInt ((1 - s₁) / 2) - 1) := by ring
          _ = mkInt ((1 - s₁) / 2) * (mkInt ((1 - s₁) / 2) -
                (mkInt ((1 + s₁) / 2) + mkInt ((1 - s₁) / 2))) := by rw [h1_pair.1]
          _ = -(mkInt ((1 + s₁) / 2) * mkInt ((1 - s₁) / 2)) := by ring
      rw [heq]
      exact Submodule.neg_mem _ h1_pair.2.1
    exact ideal_span3_sq hsq₂ hπ_sq
  have hprod : P₁ ^ 2 * P₂ ^ 2 = Ideal.span {(2 : 𝓞 K)} := by
    rw [hP₁_sq, hP₂_sq]
    exact ideal_span2_mul_span2 h1_pair.1 h1_pair.2.1
  have hne₁ : P₁ ≠ ⊤ := ramifyTwoSplit_ne_top hd₁sq hd₂sq hd₁1 hd₁ hd₂4 hs₁ hs₂
  have hne₂ : P₂ ≠ ⊤ := by
    simpa [P₂, sub_eq_add_neg] using
      ramifyTwoSplit_ne_top hd₁sq hd₂sq hd₁1 hd₁ hd₂4 (s₁ := -s₁) (by simpa using hs₁) hs₂
  have hbot : ∀ {I : Ideal (𝓞 K)}, I ∣ Ideal.span {(2 : 𝓞 K)} → I ≠ ⊥ := by
    intro I hI hb
    obtain ⟨J, hJ⟩ := hI
    rw [hb, Ideal.bot_mul] at hJ
    have h2 : (2 : K) = 0 := by
      have hmem : (2 : 𝓞 K) = 0 := by
        have hm : (2 : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := hJ ▸ Ideal.subset_span rfl
        simpa using hm
      exact_mod_cast hmem
    norm_num at h2
  have h2_₁ : 2 ≤ Ideal.absNorm P₁ :=
    two_le_absNorm_of_ne_bot_ne_top (hbot ⟨P₁ * P₂ ^ 2, by rw [← hprod, sq]; ring⟩) hne₁
  have h2_₂ : 2 ≤ Ideal.absNorm P₂ :=
    two_le_absNorm_of_ne_bot_ne_top (hbot ⟨P₁ ^ 2 * P₂, by rw [← hprod, sq]; ring⟩) hne₂
  have hn := congr_arg Ideal.absNorm hprod
  rw [Ideal.absNorm.map_mul, map_pow Ideal.absNorm P₁ 2, map_pow Ideal.absNorm P₂ 2,
    absNorm_two_span hK] at hn
  have h12_ge : 4 ≤ Ideal.absNorm P₁ * Ideal.absNorm P₂ := by nlinarith
  have h12_sq : (Ideal.absNorm P₁ * Ideal.absNorm P₂) ^ 2 = 16 := by nlinarith [hn]
  have h12_eq : Ideal.absNorm P₁ * Ideal.absNorm P₂ = 4 := by nlinarith
  have ha₁ : Ideal.absNorm P₁ = 2 := by nlinarith
  have ha₂ : Ideal.absNorm P₂ = 2 := by nlinarith
  have hm₁ : P₁.IsMaximal := isMaximal_of_absNorm_eq_two ha₁
  have hm₂ : P₂.IsMaximal := isMaximal_of_absNorm_eq_two ha₂
  have hne : P₁ ≠ P₂ := by
    intro heq
    have h1m : (1 : 𝓞 K) ∈ P₁ := by
      rw [← h1_pair.1]
      exact P₁.add_mem (Ideal.subset_span (Or.inr (Or.inl rfl)))
        (heq ▸ Ideal.subset_span (Or.inr (Or.inl rfl)))
    exact hne₁ (Ideal.eq_top_of_isUnit_mem P₁ h1m isUnit_one)
  exact ⟨hm₁, hm₂, hne, ha₁, ha₂, hprod.symm⟩

private lemma ramifyTwoInert_proof {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 4)
    {d₁ d₂ : ℤ} (hd₂sq : Squarefree d₂) (hd₁ : d₁ % 8 = 5) (hd₂4 : d₂ % 4 ≠ 1)
    {s₁ s₂ : K} (hs₁ : s₁ ^ 2 = (d₁ : K)) (hs₂ : s₂ ^ 2 = (d₂ : K)) :
    RamifyTwoInert d₂ s₂ := by
  dsimp [RamifyTwoInert]
  set π : K := if (2 : ℤ) ∣ d₂ then s₂ else 1 + s₂
  set P : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt π}
  have hsq : P ^ 2 = Ideal.span {(2 : 𝓞 K)} := ramify_pi_sq hd₂sq hd₂4 hs₂
  have hne : P ≠ ⊤ := ideal_pow_ne_top_of_eq_two hsq
  have hbot : P ≠ ⊥ := by
    intro hb
    rw [hb, sq, Ideal.bot_mul] at hsq
    have h2 : (2 : K) = 0 := by
      have hmem : (2 : 𝓞 K) = 0 := by
        have hm : (2 : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := hsq ▸ Ideal.subset_span rfl
        simpa using hm
      exact_mod_cast hmem
    norm_num at h2
  have hn := congr_arg Ideal.absNorm hsq
  rw [map_pow Ideal.absNorm P 2, absNorm_two_span hK] at hn
  have h2_ge : 2 ≤ Ideal.absNorm P := two_le_absNorm_of_ne_bot_ne_top hbot hne
  have ha : Ideal.absNorm P = 4 := by nlinarith
  have hm : P.IsMaximal :=
    isMaximal_of_absNorm_four_of_mod8_five hd₁ hs₁ ha (Ideal.subset_span (Or.inl rfl))
  exact ⟨hm, ha, hsq.symm⟩

private lemma totallyRamify_proof {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 4)
    {m' k' : ℤ} (hm'odd : m' % 2 = 1) (hk'odd : k' % 2 = 1) (hsum : (m' + k') % 4 = 0)
    {s₁ s₃ : K} (hs₁ : s₁ ^ 2 = (2 * m' : ℤ)) (hs₃ : s₃ ^ 2 = (2 * k' : ℤ)) :
    TotallyRamify s₁ s₃ := by
  dsimp [TotallyRamify]
  let t : ℤ := (m' + k') / 2
  have ht : 2 * t = m' + k' := by omega
  have ht_even : t % 2 = 0 := by omega
  let C₀ : ℤ := (1 - t) ^ 2 - m' * k'
  have hmk_mod4 : (m' * k') % 4 = 3 := by
    have : m' % 4 = 1 ∧ k' % 4 = 3 ∨ m' % 4 = 3 ∧ k' % 4 = 1 := by omega
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [Int.mul_emod, h1, h2] <;> norm_num
  have hC_mod4 : C₀ % 4 = 2 := by
    have h1t : ((1 - t) ^ 2) % 4 = 1 := by
      have : (1 - t) % 4 = 1 ∨ (1 - t) % 4 = 3 := by omega
      rcases this with h | h <;> simp [sq, Int.mul_emod, h]
    dsimp [C₀]
    rw [Int.sub_emod, h1t, hmk_mod4]
    norm_num
  let c : ℤ := C₀ / 2
  have hCc : C₀ = 2 * c := by omega
  have hc_odd : c % 2 = 1 := by omega
  let y : K := (s₁ + s₃) / 2 - 1
  have hy_poly : y ^ 4 + 4 * y ^ 3 + ((6 - 2 * t : ℤ) : K) * y ^ 2 +
      ((4 - 4 * t : ℤ) : K) * y + (C₀ : K) = 0 := by
    have hx2 : ((s₁ + s₃) / 2 - 1 + 1) ^ 2 - (t : K) = s₁ * s₃ / 2 := by
      have htK : 2 * (t : K) = (m' : K) + (k' : K) := by
        have h := congr_arg (Int.cast : ℤ → K) ht
        simpa using h
      have hs₁' : s₁ ^ 2 = 2 * (m' : K) := by exact_mod_cast hs₁
      have hs₃' : s₃ ^ 2 = 2 * (k' : K) := by exact_mod_cast hs₃
      calc ((s₁ + s₃) / 2 - 1 + 1) ^ 2 - (t : K)
          = (s₁ ^ 2 + s₃ ^ 2 + 2 * s₁ * s₃ - 4 * (t : K)) / 4 := by ring
        _ = (2 * (m' : K) + 2 * (k' : K) + 2 * s₁ * s₃ - 2 * (2 * (t : K))) / 4 := by
            rw [hs₁', hs₃']; ring
        _ = s₁ * s₃ / 2 := by rw [htK]; ring
    have hsq2 : (((y + 1) ^ 2 - (t : K)) ^ 2) = (m' : K) * (k' : K) := by
      have h1 : (y + 1) ^ 2 - (t : K) = s₁ * s₃ / 2 := hx2
      rw [h1]
      have hs₁' : s₁ ^ 2 = 2 * (m' : K) := by exact_mod_cast hs₁
      have hs₃' : s₃ ^ 2 = 2 * (k' : K) := by exact_mod_cast hs₃
      calc (s₁ * s₃ / 2) ^ 2 = s₁ ^ 2 * s₃ ^ 2 / 4 := by ring
        _ = (2 * (m' : K)) * (2 * (k' : K)) / 4 := by rw [hs₁', hs₃']
        _ = (m' : K) * (k' : K) := by ring
    push_cast [C₀]
    linear_combination hsq2
  have hy_int : IsIntegral ℤ y := by
    refine ⟨X ^ 4 + C (4 : ℤ) * X ^ 3 + C (6 - 2 * t) * X ^ 2 + C (4 - 4 * t) * X + C C₀, ?_, ?_⟩
    · exact monic_quartic 4 (6 - 2 * t) (4 - 4 * t) C₀
    · rw [eval₂_add, eval₂_add, eval₂_add, eval₂_add,
        eval₂_mul, eval₂_mul, eval₂_mul,
        eval₂_pow, eval₂_pow, eval₂_pow, eval₂_X,
        eval₂_C, eval₂_C, eval₂_C, eval₂_C]
      simp only [eq_intCast]
      exact_mod_cast hy_poly
  let β : 𝓞 K := mkInt y
  have hβ4 : β ^ 4 + 4 * β ^ 3 + ((6 - 2 * t : ℤ) : 𝓞 K) * β ^ 2 +
      ((4 - 4 * t : ℤ) : 𝓞 K) * β + (2 : 𝓞 K) * (c : 𝓞 K) = 0 := by
    apply ringOfInt_ext
    dsimp [β]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast, map_zero, coe_mkInt hy_int]
    have hCK : (C₀ : K) = 2 * (c : K) := by exact_mod_cast hCc
    simpa [← hCK] using hy_poly
  set P : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), β}
  have h2P : (2 : 𝓞 K) ∈ P := Ideal.subset_span (Or.inl rfl)
  have hβP : β ∈ P := Ideal.subset_span (Or.inr rfl)
  have hP4_le : P ^ 4 ≤ Ideal.span {(2 : 𝓞 K)} := by
    have hP2_le : P ^ 2 ≤ Ideal.span {(4 : 𝓞 K), 2 * β, β ^ 2} := by
      rw [sq, Ideal.mul_le]
      intro x hx y hy
      rw [Ideal.mem_span_pair] at hx hy
      rcases hx with ⟨c₁, c₂, rfl⟩
      rcases hy with ⟨d₁, d₂, rfl⟩
      have h4m : (4 : 𝓞 K) ∈ Ideal.span {(4 : 𝓞 K), 2 * β, β ^ 2} :=
        Ideal.subset_span (Or.inl rfl)
      have h2β : 2 * β ∈ Ideal.span {(4 : 𝓞 K), 2 * β, β ^ 2} :=
        Ideal.subset_span (Or.inr (Or.inl rfl))
      have hβ2 : β ^ 2 ∈ Ideal.span {(4 : 𝓞 K), 2 * β, β ^ 2} :=
        Ideal.subset_span (Or.inr (Or.inr rfl))
      rw [show (c₁ * 2 + c₂ * β) * (d₁ * 2 + d₂ * β) =
          (c₁ * d₁) * 4 + (c₁ * d₂ + c₂ * d₁) * (2 * β) + (c₂ * d₂) * β ^ 2 by ring]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h4m) (Ideal.mul_mem_left _ _ h2β))
        (Ideal.mul_mem_left _ _ hβ2)
    have hP4_gen : P ^ 4 ≤ Ideal.span {(16 : 𝓞 K), 8 * β, 4 * β ^ 2, 2 * β ^ 3, β ^ 4} := by
      rw [show P ^ 4 = P ^ 2 * P ^ 2 by ring, Ideal.mul_le]
      intro x hx y hy
      have hx' := hP2_le hx
      have hy' := hP2_le hy
      rw [Ideal.mem_span_insert] at hx' hy'
      rcases hx' with ⟨a₀, x', hx', rfl⟩
      rcases hy' with ⟨b₀, y', hy', rfl⟩
      rw [Ideal.mem_span_pair] at hx' hy'
      rcases hx' with ⟨a₁, a₂, rfl⟩
      rcases hy' with ⟨b₁, b₂, rfl⟩
      have m16 : (16 : 𝓞 K) ∈ Ideal.span {(16 : 𝓞 K), 8 * β, 4 * β ^ 2, 2 * β ^ 3, β ^ 4} :=
        Ideal.subset_span (Or.inl rfl)
      have m8 : 8 * β ∈ Ideal.span {(16 : 𝓞 K), 8 * β, 4 * β ^ 2, 2 * β ^ 3, β ^ 4} :=
        Ideal.subset_span (Or.inr (Or.inl rfl))
      have m4 : 4 * β ^ 2 ∈ Ideal.span {(16 : 𝓞 K), 8 * β, 4 * β ^ 2, 2 * β ^ 3, β ^ 4} :=
        Ideal.subset_span (Or.inr (Or.inr (Or.inl rfl)))
      have m2 : 2 * β ^ 3 ∈ Ideal.span {(16 : 𝓞 K), 8 * β, 4 * β ^ 2, 2 * β ^ 3, β ^ 4} :=
        Ideal.subset_span (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have m0 : β ^ 4 ∈ Ideal.span {(16 : 𝓞 K), 8 * β, 4 * β ^ 2, 2 * β ^ 3, β ^ 4} :=
        Ideal.subset_span (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      rw [show (a₀ * 4 + (a₁ * (2 * β) + a₂ * β ^ 2)) * (b₀ * 4 + (b₁ * (2 * β) + b₂ * β ^ 2)) =
          (a₀ * b₀) * 16 + (a₀ * b₁ + a₁ * b₀) * (8 * β) +
            (a₀ * b₂ + a₂ * b₀ + a₁ * b₁) * (4 * β ^ 2) +
            (a₁ * b₂ + a₂ * b₁) * (2 * β ^ 3) + (a₂ * b₂) * β ^ 4 by ring]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ m16) (Ideal.mul_mem_left _ _ m8))
        (Ideal.mul_mem_left _ _ m4)) (Ideal.mul_mem_left _ _ m2))
        (Ideal.mul_mem_left _ _ m0)
    refine hP4_gen.trans ?_
    rw [Ideal.span_le]
    intro z hz
    have h2m : (2 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K)} := Ideal.subset_span rfl
    rcases hz with hz_eq | hz_eq | hz_eq | hz_eq | hz_eq <;> rw [hz_eq]
    · rw [show (16 : 𝓞 K) = 2 * 8 by norm_num]; exact Ideal.mul_mem_right _ _ h2m
    · rw [show 8 * β = 2 * (4 * β) by ring]; exact Ideal.mul_mem_right _ _ h2m
    · rw [show 4 * β ^ 2 = 2 * (2 * β ^ 2) by ring]; exact Ideal.mul_mem_right _ _ h2m
    · exact Ideal.mul_mem_right _ _ h2m
    · have hβ4_eq : β ^ 4 = (2 : 𝓞 K) * (-2 * β ^ 3 - ((3 - t : ℤ) : 𝓞 K) * β ^ 2 -
          ((2 - 2 * t : ℤ) : 𝓞 K) * β - (c : 𝓞 K)) := by
        have h6 : ((6 - 2 * t : ℤ) : 𝓞 K) = 2 * ((3 - t : ℤ) : 𝓞 K) := by
          exact_mod_cast (by ring : (6 - 2 * t : ℤ) = 2 * (3 - t))
        have h4 : ((4 - 4 * t : ℤ) : 𝓞 K) = 2 * ((2 - 2 * t : ℤ) : 𝓞 K) := by
          exact_mod_cast (by ring : (4 - 4 * t : ℤ) = 2 * (2 - 2 * t))
        rw [h6, h4] at hβ4
        linear_combination hβ4
      rw [hβ4_eq]
      exact Ideal.mul_mem_right _ _ h2m
  have h2_P2 : (2 : 𝓞 K) ∈ P ^ 2 := by
    have h2c : (2 : 𝓞 K) * (c : 𝓞 K) ∈ P ^ 2 := by
      have heq : (2 : 𝓞 K) * (c : 𝓞 K) =
          -(β ^ 4 + 4 * β ^ 3 + ((6 - 2 * t : ℤ) : 𝓞 K) * β ^ 2 +
            ((4 - 4 * t : ℤ) : 𝓞 K) * β) := by linear_combination hβ4
      rw [heq]
      apply Submodule.neg_mem
      have hP42 : P ^ 4 ≤ P ^ 2 := Ideal.pow_le_pow_right (by norm_num)
      have hP32 : P ^ 3 ≤ P ^ 2 := Ideal.pow_le_pow_right (by norm_num)
      have mβ4 : β ^ 4 ∈ P ^ 2 := hP42 (Ideal.pow_mem_pow hβP 4)
      have m4β3 : 4 * β ^ 3 ∈ P ^ 2 := Ideal.mul_mem_left _ _ (hP32 (Ideal.pow_mem_pow hβP 3))
      have m6β2 : ((6 - 2 * t : ℤ) : 𝓞 K) * β ^ 2 ∈ P ^ 2 :=
        Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hβP 2)
      have m4β : ((4 - 4 * t : ℤ) : 𝓞 K) * β ∈ P ^ 2 := by
        have h4 : ((4 - 4 * t : ℤ) : 𝓞 K) = 2 ^ 2 * ((1 - t : ℤ) : 𝓞 K) := by
          exact_mod_cast (by ring : (4 - 4 * t : ℤ) = 2 ^ 2 * (1 - t))
        rw [h4, mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h2P 2)
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ mβ4 m4β3) m6β2) m4β
    have h4_P2 : (4 : 𝓞 K) ∈ P ^ 2 := by
      rw [show (4 : 𝓞 K) = 2 ^ 2 by norm_num]
      exact Ideal.pow_mem_pow h2P 2
    let q : ℤ := (c - 1) / 2
    have h2eq : (2 : 𝓞 K) = (2 : 𝓞 K) * (c : 𝓞 K) - (4 : 𝓞 K) * (q : 𝓞 K) := by
      exact_mod_cast (by omega : (2 : ℤ) = 2 * c - 4 * q)
    rw [h2eq]
    exact Ideal.sub_mem _ h2c (Ideal.mul_mem_right _ _ h4_P2)
  have h2_P4 : (2 : 𝓞 K) ∈ P ^ 4 := by
    have h4_P4 : (4 : 𝓞 K) ∈ P ^ 4 := by
      rw [show (4 : 𝓞 K) = 2 * 2 by norm_num, show (4 : ℕ) = 2 + 2 by norm_num, pow_add]
      exact Ideal.mul_mem_mul h2_P2 h2_P2
    have h2c : (2 : 𝓞 K) * (c : 𝓞 K) ∈ P ^ 4 := by
      have heq : (2 : 𝓞 K) * (c : 𝓞 K) =
          -(β ^ 4 + 4 * β ^ 3 + ((6 - 2 * t : ℤ) : 𝓞 K) * β ^ 2 +
            ((4 - 4 * t : ℤ) : 𝓞 K) * β) := by linear_combination hβ4
      rw [heq]
      apply Submodule.neg_mem
      have mβ4 : β ^ 4 ∈ P ^ 4 := Ideal.pow_mem_pow hβP 4
      have m4β3 : 4 * β ^ 3 ∈ P ^ 4 := Ideal.mul_mem_right _ _ h4_P4
      have m6β2 : ((6 - 2 * t : ℤ) : 𝓞 K) * β ^ 2 ∈ P ^ 4 := by
        have h6 : ((6 - 2 * t : ℤ) : 𝓞 K) = 2 * ((3 - t : ℤ) : 𝓞 K) := by
          exact_mod_cast (by ring : (6 - 2 * t : ℤ) = 2 * (3 - t))
        rw [h6, show 2 * ((3 - t : ℤ) : 𝓞 K) * β ^ 2 = ((3 - t : ℤ) : 𝓞 K) * (2 * β ^ 2) by ring]
        apply Ideal.mul_mem_left
        rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add]
        exact Ideal.mul_mem_mul h2_P2 (Ideal.pow_mem_pow hβP 2)
      have m4β : ((4 - 4 * t : ℤ) : 𝓞 K) * β ∈ P ^ 4 := by
        have h4 : ((4 - 4 * t : ℤ) : 𝓞 K) = 4 * ((1 - t : ℤ) : 𝓞 K) := by
          exact_mod_cast (by ring : (4 - 4 * t : ℤ) = 4 * (1 - t))
        rw [h4, mul_assoc]
        exact Ideal.mul_mem_right _ _ h4_P4
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ mβ4 m4β3) m6β2) m4β
    let q : ℤ := (c - 1) / 2
    have h2eq : (2 : 𝓞 K) = (2 : 𝓞 K) * (c : 𝓞 K) - (4 : 𝓞 K) * (q : 𝓞 K) := by
      exact_mod_cast (by omega : (2 : ℤ) = 2 * c - 4 * q)
    rw [h2eq]
    exact Ideal.sub_mem _ h2c (Ideal.mul_mem_right _ _ h4_P4)
  have hP4 : P ^ 4 = Ideal.span {(2 : 𝓞 K)} :=
    le_antisymm hP4_le ((Ideal.span_singleton_le_iff_mem _).mpr h2_P4)
  have hne : P ≠ ⊤ := ideal_pow_ne_top_of_eq_two hP4
  have hbot : P ≠ ⊥ := by
    intro hb
    have hP4' := hP4
    rw [hb, Ideal.bot_pow (by norm_num)] at hP4'
    have h2 : (2 : K) = 0 := by
      have hmem : (2 : 𝓞 K) = 0 := by
        have hm : (2 : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := hP4' ▸ Ideal.subset_span rfl
        simpa using hm
      exact_mod_cast hmem
    norm_num at h2
  have hn := congr_arg Ideal.absNorm hP4
  rw [map_pow Ideal.absNorm P 4, absNorm_two_span hK] at hn
  have h2_ge : 2 ≤ Ideal.absNorm P := two_le_absNorm_of_ne_bot_ne_top hbot hne
  have hp4_ge : (Ideal.absNorm P) ^ 2 ≤ 4 := by nlinarith [hn]
  have ha : Ideal.absNorm P = 2 := by nlinarith
  exact ⟨isMaximal_of_absNorm_eq_two ha, ha, hP4.symm⟩

private lemma odd_of_two_mul_mod4 {a a' : ℤ} (h4 : a % 4 ≠ 0) (ha : a = 2 * a') : a' % 2 = 1 := by
  omega

private lemma mod4_eq3_of_odd_ne1_ne5 {a : ℤ} (ho : ¬ (2 : ℤ) ∣ a) (h1 : a % 8 ≠ 1)
    (h5 : a % 8 ≠ 5) : a % 4 = 3 := by
  omega

private lemma mod4_eq3_of_mod2_eq1_ne1_ne5 {a : ℤ} (ho : a % 2 = 1) (h1 : a % 8 ≠ 1)
    (h5 : a % 8 ≠ 5) : a % 4 = 3 := by
  omega

private lemma g_sq_mod4_of_odd {g : ℤ} (ho : g % 2 = 1) : (g ^ 2) % 4 = 1 := by
  have : g % 4 = 1 ∨ g % 4 = 3 := by omega
  rcases this with h | h <;> simp [sq, Int.mul_emod, h]

private lemma odd_of_mul_sq_odd {k g m n : ℤ} (hm : m % 2 = 1) (hn : n % 2 = 1)
    (heq : k * g ^ 2 = m * n) : k % 2 = 1 := by
  by_contra h
  have hk2 : k % 2 = 0 := by omega
  have h1 : (k * g ^ 2) % 2 = 0 := by rw [Int.mul_emod, hk2]; norm_num
  have h2 : (m * n) % 2 = 1 := by rw [Int.mul_emod, hm, hn]; norm_num
  omega

private lemma sum_mod4_zero_of_prod_mod4_three {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hab : (a * b) % 4 = 3) : (a + b) % 4 = 0 := by
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
  rcases ha4 with h1 | h1 <;> rcases hb4 with h2 | h2
  · rw [Int.mul_emod, h1, h2] at hab; omega
  · omega
  · omega
  · rw [Int.mul_emod, h1, h2] at hab; omega

private lemma sum_mod4_zero_of_mul_sq {a b c g : ℤ}
    (ha : a % 2 = 1) (hc : c % 2 = 1) (hb : b % 4 = 3) (hg : g % 2 = 1)
    (heq : c * g ^ 2 = a * b) : (a + c) % 4 = 0 := by
  have hg2 : (g ^ 2) % 4 = 1 := g_sq_mod4_of_odd hg
  have h1 : (c * g ^ 2) % 4 = (a * b) % 4 := congr_arg (· % 4) heq
  rw [Int.mul_emod, hg2, mul_one, Int.emod_emod] at h1
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hc4 : c % 4 = 1 ∨ c % 4 = 3 := by omega
  rcases ha4 with h1a | h3a <;> rcases hc4 with h1c | h3c
  · rw [Int.mul_emod, h1c, h1a, hb] at h1; norm_num at h1
  · omega
  · omega
  · rw [Int.mul_emod, h3c, h3a, hb] at h1; norm_num at h1

private lemma main_aux
    (m n : ℤ) (hm : Squarefree m) (hn : Squarefree n) (hm1 : m ≠ 1) (hn1 : n ≠ 1) (hmn : m ≠ n)
    (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 4)
    (α β : K) (hα : α ^ 2 = (m : K)) (hβ : β ^ 2 = (n : K))
    (g k : ℤ) (hg : g = (Int.gcd m n : ℤ)) (hk : k = (m * n) / (g ^ 2))
    (γ : K) (hγ_def : γ = α * β / (g : K)) :
    if m % 8 = 1 ∧ n % 8 = 1 then SplitFour α β
    else if m % 8 = 1 ∧ n % 8 = 5 then SplitTwo α
    else if n % 8 = 1 ∧ m % 8 = 5 then SplitTwo β
    else if m % 8 = 5 ∧ n % 8 = 5 then SplitTwo γ
    else if m % 8 = 1 then RamifyTwoSplit α n β
    else if n % 8 = 1 then RamifyTwoSplit β m α
    else if k % 8 = 1 then RamifyTwoSplit γ m α
    else if m % 8 = 5 then RamifyTwoInert n β
    else if n % 8 = 5 then RamifyTwoInert m α
    else if k % 8 = 5 then RamifyTwoInert m α
    else if (2 : ℤ) ∣ m ∧ (2 : ℤ) ∣ n then TotallyRamify α β
    else if (2 : ℤ) ∣ m then TotallyRamify α γ
    else TotallyRamify β γ := by
  have hg_nat : m.gcd n ≠ 0 := by
    intro hg0'
    have := Int.gcd_eq_zero_iff.mp hg0'
    exact hm.ne_zero this.1
  have hg0 : g ≠ 0 := by rw [hg]; exact Int.ofNat_ne_zero.mpr hg_nat
  have hg_dvd_m : g ∣ m := by rw [hg]; exact Int.gcd_dvd_left m n
  have hg_dvd_n : g ∣ n := by rw [hg]; exact Int.gcd_dvd_right m n
  have hk_mul : k * g ^ 2 = m * n := by
    rw [hk]
    have : g ^ 2 ∣ m * n := by
      rcases hg_dvd_m with ⟨a, ha⟩
      rcases hg_dvd_n with ⟨b, hb⟩
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    exact Int.ediv_mul_cancel this
  have hksq : Squarefree k := by
    have hm_sf : Squarefree (m / g) := squarefree_div_left hm hg_dvd_m
    have hn_sf : Squarefree (n / g) := squarefree_div_left hn hg_dvd_n
    have hcop : Nat.Coprime (m / g).natAbs (n / g).natAbs := by
      have hgcd : m.gcd n = (g * (m / g)).gcd (g * (n / g)) := by
        rw [Int.mul_ediv_cancel' hg_dvd_m, Int.mul_ediv_cancel' hg_dvd_n]
      have hmul_g := Int.gcd_mul_left g (m / g) (n / g)
      have hg_nat_eq : g.natAbs = m.gcd n := by rw [hg]; exact Int.natAbs_natCast (m.gcd n)
      rw [← hgcd, hg_nat_eq] at hmul_g
      have hg_pos : 0 < m.gcd n := Nat.pos_of_ne_zero hg_nat
      have h1 : m.gcd n * (m / g).natAbs.gcd (n / g).natAbs = m.gcd n * 1 := by
        simpa [Int.gcd] using hmul_g.symm
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    have hk_eq : k = (m / g) * (n / g) := by
      apply Int.eq_of_mul_eq_mul_right (pow_ne_zero 2 hg0)
      calc k * g ^ 2 = m * n := hk_mul
        _ = (g * (m / g)) * (g * (n / g)) := by
            rw [Int.mul_ediv_cancel' hg_dvd_m, Int.mul_ediv_cancel' hg_dvd_n]
        _ = (m / g) * (n / g) * g ^ 2 := by ring
    rw [hk_eq]
    exact squarefree_mul_of_coprime hm_sf hn_sf hcop
  have hk1 : k ≠ 1 := by
    intro h1
    rw [h1, one_mul] at hk_mul
    have ha1 : IsUnit (m / g) := by
      have hprod1 : (m / g) * (n / g) = 1 := by
        apply Int.eq_of_mul_eq_mul_right (pow_ne_zero 2 hg0)
        calc (m / g) * (n / g) * g ^ 2
            = (g * (m / g)) * (g * (n / g)) := by ring
          _ = m * n := by rw [Int.mul_ediv_cancel' hg_dvd_m, Int.mul_ediv_cancel' hg_dvd_n]
          _ = 1 * g ^ 2 := by rw [one_mul, ← hk_mul]
      exact ⟨⟨m / g, n / g, hprod1, mul_comm (m / g) (n / g) ▸ hprod1⟩, rfl⟩
    rcases Int.isUnit_iff.mp ha1 with h | h
    · have hmg : m = g := by rw [← Int.mul_ediv_cancel' hg_dvd_m, h, mul_one]
      have hm0 : m ≠ 0 := by rw [hmg]; exact hg0
      have hng : n = g := by
        have hmm : m * n = m * m := by
          calc m * n = g ^ 2 := hk_mul.symm
            _ = m * m := by rw [← hmg, sq]
        exact (mul_left_cancel₀ hm0 hmm).trans hmg
      exact hmn (hmg.trans hng.symm)
    · have hmg : m = -g := by rw [← Int.mul_ediv_cancel' hg_dvd_m, h, mul_neg_one]
      have hm0 : m ≠ 0 := by rw [hmg]; exact neg_ne_zero.mpr hg0
      have hng : n = -g := by
        have hmm : m * n = m * m := by
          calc m * n = g ^ 2 := hk_mul.symm
            _ = (-g) * (-g) := by ring
            _ = m * m := by rw [← hmg]
        exact (mul_left_cancel₀ hm0 hmm).trans hmg
      exact hmn (hmg.trans hng.symm)
  have hγ : γ ^ 2 = (k : K) := by
    have hgK : (g : K) ≠ 0 := Int.cast_ne_zero.mpr hg0
    rw [hγ_def, div_pow, mul_pow, hα, hβ]
    have hkK : (k : K) * (g : K) ^ 2 = (m : K) * (n : K) := by exact_mod_cast hk_mul
    field_simp [hgK]
    linear_combination -hkK
  have hm_n4 : ¬ (4 : ℤ) ∣ m := fun ⟨r, hr⟩ => (by decide : ¬ IsUnit (2 : ℤ)) (hm 2 ⟨r, by linarith⟩)
  have hn_n4 : ¬ (4 : ℤ) ∣ n := fun ⟨r, hr⟩ => (by decide : ¬ IsUnit (2 : ℤ)) (hn 2 ⟨r, by linarith⟩)
  have hk_n4 : ¬ (4 : ℤ) ∣ k := fun ⟨r, hr⟩ => (by decide : ¬ IsUnit (2 : ℤ)) (hksq 2 ⟨r, by linarith⟩)
  have hm_n4' : m % 4 ≠ 0 := by omega
  have hn_n4' : n % 4 ≠ 0 := by omega
  have hk_n4' : k % 4 ≠ 0 := by omega
  have hodd_k_mod8 : ¬ (2 : ℤ) ∣ m → ¬ (2 : ℤ) ∣ n → k % 8 = (m * n) % 8 := by
    intro hm_o hn_o
    have hg_odd : g % 2 = 1 := by
      by_contra h
      have h2g : (2 : ℤ) ∣ g := by omega
      exact hm_o (h2g.trans hg_dvd_m)
    have hg2_mod8 : (g ^ 2) % 8 = 1 := by
      have : g % 8 = 1 ∨ g % 8 = 3 ∨ g % 8 = 5 ∨ g % 8 = 7 := by omega
      rcases this with h | h | h | h <;> simp [sq, Int.mul_emod, h]
    have hk_mod8 : (k * g ^ 2) % 8 = (m * n) % 8 := congr_arg (· % 8) hk_mul
    rw [Int.mul_emod, hg2_mod8, mul_one, Int.emod_emod] at hk_mod8
    exact hk_mod8
  by_cases c1 : m % 8 = 1 ∧ n % 8 = 1
  · rw [if_pos c1]
    exact splitFour_proof hK hm hn hm1 hn1 hmn c1.1 c1.2 hα hβ
  rw [if_neg c1]
  by_cases c2 : m % 8 = 1 ∧ n % 8 = 5
  · rw [if_pos c2]
    exact splitTwo_proof hK hm hm1 c2.1 c2.2 hα hβ
  rw [if_neg c2]
  by_cases c3 : n % 8 = 1 ∧ m % 8 = 5
  · rw [if_pos c3]
    exact splitTwo_proof hK hn hn1 c3.1 c3.2 hβ hα
  rw [if_neg c3]
  by_cases c4 : m % 8 = 5 ∧ n % 8 = 5
  · rw [if_pos c4]
    have hk_m8 : k % 8 = 1 := by
      have := hodd_k_mod8 (by omega) (by omega)
      have hmn8 : (m * n) % 8 = 1 := by rw [Int.mul_emod, c4.1, c4.2]; norm_num
      omega
    exact splitTwo_proof hK hksq hk1 hk_m8 c4.1 hγ hα
  rw [if_neg c4]
  by_cases c5 : m % 8 = 1
  · rw [if_pos c5]
    have hn_81 : n % 8 ≠ 1 := fun h1 => c1 ⟨c5, h1⟩
    have hn_85 : n % 8 ≠ 5 := fun h5 => c2 ⟨c5, h5⟩
    have hn_4 : n % 4 ≠ 1 := by omega
    exact ramifyTwoSplit_proof hK hm hn hm1 c5 hn_4 hα hβ
  rw [if_neg c5]
  by_cases c6 : n % 8 = 1
  · rw [if_pos c6]
    have hm_85 : m % 8 ≠ 5 := fun h5 => c3 ⟨c6, h5⟩
    have hm_4 : m % 4 ≠ 1 := by omega
    exact ramifyTwoSplit_proof hK hn hm hn1 c6 hm_4 hβ hα
  rw [if_neg c6]
  by_cases c7 : k % 8 = 1
  · rw [if_pos c7]
    have hm_85 : m % 8 ≠ 5 := by
      intro h5
      have hn_odd : ¬ (2 : ℤ) ∣ n := by
        intro h2n
        obtain ⟨n', hn'⟩ := h2n
        have h2mn : (2 : ℤ) ∣ k * g ^ 2 := by rw [hk_mul, hn']; exact ⟨m * n', by ring⟩
        have hm_odd : ¬ (2 : ℤ) ∣ m := by omega
        have hg_odd : g % 2 = 1 := by
          by_contra h
          have h2g : (2 : ℤ) ∣ g := by omega
          exact hm_odd (h2g.trans hg_dvd_m)
        rcases Int.prime_two.dvd_or_dvd h2mn with hk2 | hg2
        · omega
        · have : (2 : ℤ) ∣ g := Int.prime_two.dvd_of_dvd_pow hg2
          omega
      have hk_eq := hodd_k_mod8 (by omega) hn_odd
      have hn5 : n % 8 = 5 := by
        have hn_ne1 : n % 8 ≠ 1 := c6
        have hn_o : n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
        rcases hn_o with h | h | h <;> rw [Int.mul_emod, h5, h] at hk_eq <;> omega
      exact c4 ⟨h5, hn5⟩
    have hm_4 : m % 4 ≠ 1 := by omega
    exact ramifyTwoSplit_proof hK hksq hm hk1 c7 hm_4 hγ hα
  rw [if_neg c7]
  by_cases c8 : m % 8 = 5
  · rw [if_pos c8]
    have hn_85 : n % 8 ≠ 5 := fun h5 => c4 ⟨c8, h5⟩
    have hn_4 : n % 4 ≠ 1 := by omega
    exact ramifyTwoInert_proof hK hn c8 hn_4 hα hβ
  rw [if_neg c8]
  by_cases c9 : n % 8 = 5
  · rw [if_pos c9]
    have hm_4 : m % 4 ≠ 1 := by omega
    exact ramifyTwoInert_proof hK hm c9 hm_4 hβ hα
  rw [if_neg c9]
  by_cases c10 : k % 8 = 5
  · rw [if_pos c10]
    have hm_4 : m % 4 ≠ 1 := by omega
    exact ramifyTwoInert_proof hK hm c10 hm_4 hγ hα
  rw [if_neg c10]
  by_cases c11 : (2 : ℤ) ∣ m ∧ (2 : ℤ) ∣ n
  · rw [if_pos c11]
    obtain ⟨m', hm'⟩ := c11.1
    obtain ⟨n', hn'⟩ := c11.2
    have hm'_odd : m' % 2 = 1 := odd_of_two_mul_mod4 hm_n4' hm'
    have hn'_odd : n' % 2 = 1 := odd_of_two_mul_mod4 hn_n4' hn'
    have h2g : (2 : ℤ) ∣ g := by
      rw [hg]
      exact Int.ofNat_dvd.mpr (Int.dvd_gcd c11.1 c11.2)
    obtain ⟨g', hg'⟩ := h2g
    have hg'_odd : g' % 2 = 1 := by
      by_contra h
      have h2g' : (2 : ℤ) ∣ g' := by omega
      have h4g : (4 : ℤ) ∣ g := ⟨g' / 2, by omega⟩
      exact hm_n4 (h4g.trans hg_dvd_m)
    have hk_eq : k * g' ^ 2 = m' * n' := by
      apply Int.eq_of_mul_eq_mul_left (by norm_num : (4 : ℤ) ≠ 0)
      calc 4 * (k * g' ^ 2) = k * (2 * g') ^ 2 := by ring
        _ = k * g ^ 2 := by rw [← hg']
        _ = m * n := hk_mul
        _ = 4 * (m' * n') := by rw [hm', hn']; ring
    have hg'2_mod4 : (g' ^ 2) % 4 = 1 := g_sq_mod4_of_odd hg'_odd
    have hk_odd : k % 2 = 1 := odd_of_mul_sq_odd hm'_odd hn'_odd hk_eq
    have hk_mod4 : k % 4 = 3 := mod4_eq3_of_mod2_eq1_ne1_ne5 hk_odd c7 c10
    have hmn_mod4 : (m' * n') % 4 = 3 := by
      have h1 : (k * g' ^ 2) % 4 = (m' * n') % 4 := congr_arg (· % 4) hk_eq
      rw [Int.mul_emod, hk_mod4, hg'2_mod4] at h1
      simpa using h1.symm
    have hsum : (m' + n') % 4 = 0 := sum_mod4_zero_of_prod_mod4_three hm'_odd hn'_odd hmn_mod4
    exact totallyRamify_proof hK hm'_odd hn'_odd hsum (by simpa [hm'] using hα) (by simpa [hn'] using hβ)
  rw [if_neg c11]
  by_cases c12 : (2 : ℤ) ∣ m
  · rw [if_pos c12]
    obtain ⟨m', hm'⟩ := c12
    have hm'_odd : m' % 2 = 1 := odd_of_two_mul_mod4 hm_n4' hm'
    have hn_odd : ¬ (2 : ℤ) ∣ n := fun h2n => c11 ⟨⟨m', hm'⟩, h2n⟩
    have hn_mod4 : n % 4 = 3 := mod4_eq3_of_odd_ne1_ne5 hn_odd c6 c9
    have hg_odd : g % 2 = 1 := by
      by_contra h
      have h2g : (2 : ℤ) ∣ g := by omega
      exact hn_odd (h2g.trans hg_dvd_n)
    have h2k : (2 : ℤ) ∣ k := by
      have : (2 : ℤ) ∣ k * g ^ 2 := by rw [hk_mul, hm']; exact ⟨m' * n, by ring⟩
      rcases Int.prime_two.dvd_or_dvd this with h | h
      · exact h
      · exfalso
        have : (2 : ℤ) ∣ g := Int.prime_two.dvd_of_dvd_pow h
        have : g % 2 = 0 := Int.emod_eq_zero_of_dvd this
        omega
    obtain ⟨k', hk'⟩ := h2k
    have hk'_odd : k' % 2 = 1 := odd_of_two_mul_mod4 hk_n4' hk'
    have hk_eq : k' * g ^ 2 = m' * n := by
      apply Int.eq_of_mul_eq_mul_left (by norm_num : (2 : ℤ) ≠ 0)
      calc 2 * (k' * g ^ 2) = (2 * k') * g ^ 2 := by ring
        _ = k * g ^ 2 := by rw [← hk']
        _ = m * n := hk_mul
        _ = 2 * (m' * n) := by rw [hm']; ring
    have hsum : (m' + k') % 4 = 0 := sum_mod4_zero_of_mul_sq hm'_odd hk'_odd hn_mod4 hg_odd hk_eq
    exact totallyRamify_proof hK hm'_odd hk'_odd hsum (by simpa [hm'] using hα) (by simpa [hk'] using hγ)
  · rw [if_neg c12]
    have hm_odd : ¬ (2 : ℤ) ∣ m := c12
    have hm_mod4 : m % 4 = 3 := mod4_eq3_of_odd_ne1_ne5 hm_odd c5 c8
    have hn_even : (2 : ℤ) ∣ n := by
      by_contra hn_odd
      have hk_m8 := hodd_k_mod8 hm_odd hn_odd
      have hn_mod4 : n % 4 = 3 := mod4_eq3_of_odd_ne1_ne5 hn_odd c6 c9
      have hmn4 : (m * n) % 4 = 1 := by rw [Int.mul_emod, hm_mod4, hn_mod4]; norm_num
      have hk4 : k % 4 = 1 := by
        have h1 : (k % 8) % 4 = ((m * n) % 8) % 4 := congr_arg (· % 4) hk_m8
        omega
      have hk_mod8_cases : k % 8 = 1 ∨ k % 8 = 5 := by omega
      rcases hk_mod8_cases with h | h
      · exact c7 h
      · exact c10 h
    obtain ⟨n', hn'⟩ := hn_even
    have hn'_odd : n' % 2 = 1 := odd_of_two_mul_mod4 hn_n4' hn'
    have hg_odd : g % 2 = 1 := by
      by_contra h
      have h2g : (2 : ℤ) ∣ g := by omega
      exact hm_odd (h2g.trans hg_dvd_m)
    have h2k : (2 : ℤ) ∣ k := by
      have : (2 : ℤ) ∣ k * g ^ 2 := by rw [hk_mul, hn']; exact ⟨m * n', by ring⟩
      rcases Int.prime_two.dvd_or_dvd this with h | h
      · exact h
      · exfalso
        have : (2 : ℤ) ∣ g := Int.prime_two.dvd_of_dvd_pow h
        have : g % 2 = 0 := Int.emod_eq_zero_of_dvd this
        omega
    obtain ⟨k', hk'⟩ := h2k
    have hk'_odd : k' % 2 = 1 := odd_of_two_mul_mod4 hk_n4' hk'
    have hk_eq : k' * g ^ 2 = n' * m := by
      apply Int.eq_of_mul_eq_mul_left (by norm_num : (2 : ℤ) ≠ 0)
      calc 2 * (k' * g ^ 2) = (2 * k') * g ^ 2 := by ring
        _ = k * g ^ 2 := by rw [← hk']
        _ = m * n := hk_mul
        _ = 2 * (n' * m) := by rw [hn']; ring
    have hsum : (n' + k') % 4 = 0 := sum_mod4_zero_of_mul_sq hn'_odd hk'_odd hm_mod4 hg_odd hk_eq
    exact totallyRamify_proof hK hn'_odd hk'_odd hsum (by simpa [hn'] using hβ) (by simpa [hk'] using hγ)

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_474481.main := by
  intro m n hm hn hm1 hn1 hmn K _ _ hK α β hα hβ
  exact main_aux m n hm hn hm1 hn1 hmn K hK α β hα hβ
    (Int.gcd m n : ℤ) ((m * n) / ((Int.gcd m n : ℤ) ^ 2)) rfl rfl
    (α * β / ((Int.gcd m n : ℤ) : K)) rfl
