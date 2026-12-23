import OMAStatements.S_mo_196123

namespace OMA.S_mo_196123
open PowerSeries Finset
abbrev Cx := IsClassicalExpansion
abbrev iq := PowerSeries.map (Int.castRingHom ℚ)
abbrev IC (w : ℤ) (f : PowerSeries ℤ) := Cx w (iq f)
abbrev red (m : ℕ) := PowerSeries.map (Int.castRingHom (ZMod m))

lemma cx_add {w f g} (hf : Cx w f) (hg : Cx w g) : Cx w (f + g) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨F + G, ?_⟩
  rw [map_add, hF, hG]
  exact (ModularForm.qExpansion_add (by norm_num) one_mem_strictPeriods_SL F G).symm

lemma cx_sub {w f g} (hf : Cx w f) (hg : Cx w g) : Cx w (f - g) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨F - G, ?_⟩
  rw [map_sub, hF, hG]
  exact (ModularForm.qExpansion_sub (by norm_num) one_mem_strictPeriods_SL F G).symm

lemma cx_mul {w v f g} (hf : Cx w f) (hg : Cx v g) : Cx (w+v) (f*g) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨F.mul G, ?_⟩
  rw [map_mul, hF, hG, ModularForm.qExpansion_mul (by norm_num) one_mem_strictPeriods_SL]

lemma cx_pow {w f} (hf : Cx w f) (n : ℕ) : Cx ((n : ℤ)*w) (f^n) := by
  obtain ⟨F, hF⟩ := hf
  refine ⟨F.pow n, ?_⟩
  rw [map_pow, hF, ModularForm.qExpansion_pow (by norm_num) one_mem_strictPeriods_SL]

lemma cx_scale {w f} (hf : Cx w f) (a : ℚ) : Cx w (PowerSeries.C a * f) := by
  obtain ⟨F, hF⟩ := hf
  refine ⟨(a : ℂ) • F, ?_⟩
  rw [map_mul, hF, PowerSeries.map_C]
  change PowerSeries.C (a : ℂ) * _ = _
  change _ = UpperHalfPlane.qExpansion 1 ((a : ℂ) • (F : UpperHalfPlane → ℂ))
  rw [ModularForm.qExpansion_smul (by norm_num) one_mem_strictPeriods_SL]
  ext n
  simp [PowerSeries.coeff_C_mul, smul_eq_mul]

lemma ic_add {w f g} (hf : IC w f) (hg : IC w g) : IC w (f+g) := by
  unfold IC; rw [map_add]; exact cx_add hf hg
lemma ic_mul {w v f g} (hf : IC w f) (hg : IC v g) : IC (w+v) (f*g) := by
  unfold IC; rw [map_mul]; exact cx_mul hf hg
lemma ic_pow {w f} (hf : IC w f) (n : ℕ) : IC ((n : ℤ)*w) (f^n) := by
  unfold IC; rw [map_pow]; exact cx_pow hf n
lemma ic_scale {w f} (hf : IC w f) (a : ℤ) : IC w (C a*f) := by
  unfold IC; rw [map_mul, PowerSeries.map_C]; exact cx_scale hf a
lemma ic_zero (w : ℤ) : IC w 0 := by
  refine ⟨0, ?_⟩
  simp [UpperHalfPlane.qExpansion_zero]

lemma cx_e (k : ℕ) (hk : 3 ≤ k) (he : Even k) :
    Cx (k : ℤ) (eisensteinExpansion (k-1) (-(2*(k : ℚ)/bernoulli k))) := by
  refine ⟨ModularForm.E hk, ?_⟩
  ext n
  rw [PowerSeries.coeff_map, EisensteinSeries.E_qExpansion_coeff hk he]
  simp only [eisensteinExpansion, PowerSeries.coeff_mk]
  split_ifs <;> simp

lemma numB4 : bernoulli 4 = -1/30 := by
  norm_num [bernoulli, bernoulli'_def 4, bernoulli'_def 3, bernoulli'_def 2, Finset.sum_range_succ,
    show (4 : ℕ).choose 2 = 6 by decide]
lemma numB6 : bernoulli 6 = 1/42 := by
  norm_num [bernoulli, bernoulli'_def 6, bernoulli'_def 5, bernoulli'_def 4, bernoulli'_def 3,
    bernoulli'_def 2, Finset.sum_range_succ, show (4 : ℕ).choose 2 = 6 by decide,
    show (5 : ℕ).choose 2 = 10 by decide, show (6 : ℕ).choose 2 = 15 by decide,
    show (6 : ℕ).choose 4 = 15 by decide]

noncomputable def sz (j : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => ((ArithmeticFunction.sigma j) n : ℤ)
noncomputable def ez (j : ℕ) (c : ℤ) : PowerSeries ℤ := 1 + C c * sz j

lemma iq_ez (j : ℕ) (c : ℤ) : iq (ez j c) = eisensteinExpansion j c := by
  ext n
  rw [coeff_map, ez, map_add, coeff_C_mul, coeff_one, sz, coeff_mk, eisensteinExpansion, coeff_mk]
  by_cases hn : n = 0 <;> simp [hn]

lemma ic4 : IC 4 (ez 3 240) := by
  unfold IC
  rw [iq_ez]
  convert cx_e 4 (by norm_num) (by decide) using 2 <;> norm_num [numB4]
lemma ic6 : IC 6 (ez 5 (-504)) := by
  unfold IC
  rw [iq_ez]
  convert cx_e 6 (by norm_num) (by decide) using 2 <;> norm_num [numB6]

noncomputable def dn : PowerSeries ℤ := ez 3 240 ^ 3 - ez 5 (-504) ^ 2
noncomputable def dz : PowerSeries ℤ := PowerSeries.mk fun n => coeff n dn / 1728

lemma dn_dvd (n : ℕ) : (1728 : ℤ) ∣ coeff n dn := by
  have h12 : ∀ x : ZMod 12, 5*x^3+7*x^5 = 0 := by decide
  have hz : red 12 (C 5 * sz 3 + C 7 * sz 5) = 0 := by
    ext j
    rw [coeff_map, map_zero, map_add, coeff_C_mul, coeff_C_mul]
    simp only [sz, coeff_mk, Int.castRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    push_cast
    simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [h12, Finset.sum_const_zero]
  have h := congrArg (coeff n) hz
  rw [coeff_map, map_zero] at h
  change (Int.cast (R := ZMod 12) (coeff n (C 5 * sz 3 + C 7 * sz 5))) = 0 at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have he : dn = C 144 * (C 5 * sz 3 + C 7 * sz 5) +
      C 1728 * (C 100 * sz 3 ^ 2 + C 8000 * sz 3 ^ 3 - C 147 * sz 5 ^ 2) := by
    simp only [dn, ez, map_ofNat, map_neg]
    ring
  rw [he, map_add, coeff_C_mul, coeff_C_mul]
  exact dvd_add (mul_dvd_mul_left 144 h) (dvd_mul_right _ _)

lemma dz_zero : coeff 0 dz = 0 := by simp [dz, dn, ez, sz]
lemma dz_one : coeff 1 dz = 1 := by
  have hm (a b : PowerSeries ℤ) : coeff 1 (a*b) = coeff 0 a * coeff 1 b + coeff 1 a * coeff 0 b := by
    simp [coeff_mul, Finset.Nat.antidiagonal_succ]
  have hc : ∀ a : ℕ, constantCoeff (a : PowerSeries ℤ) = a := map_natCast _
  norm_num [dz, dn, pow_succ, hm, ez, sz, coeff_one, show constantCoeff (240 : PowerSeries ℤ) = 240 from hc 240,
    show constantCoeff (504 : PowerSeries ℤ) = 504 from hc 504]

lemma ic_dz : IC 12 dz := by
  have eq : C 1728 * dz = dn := by
    ext n
    rw [coeff_C_mul, dz, coeff_mk]
    exact Int.mul_ediv_cancel' (dn_dvd n)
  have h := congrArg iq eq
  rw [map_mul, PowerSeries.map_C] at h
  have hh : iq dz = C (1728⁻¹ : ℚ) * iq dn := by
    rw [← h, ← mul_assoc, ← map_mul]
    norm_num
  unfold IC
  rw [hh]
  apply cx_scale
  unfold dn
  rw [map_sub, map_pow, map_pow]
  exact cx_sub (cx_pow ic4 3) (cx_pow ic6 2)

lemma basic_basis (w n : ℕ) (hn : n ≤ w) :
    ∃ b : PowerSeries ℤ, IC (12*(w : ℤ)) b ∧ coeff n b = 1 ∧ ∀ j < n, coeff j b = 0 := by
  let b := dz^n * (ez 3 240)^(3*(w-n))
  have h : IC (12*(w : ℤ)) b := by
    have hh := ic_mul (ic_pow ic_dz n) (ic_pow ic4 (3*(w-n)))
    convert hh using 1
    push_cast [Nat.cast_sub hn]
    ring
  let u := PowerSeries.mk fun j => coeff (j+1) dz
  have hd : dz = PowerSeries.X * u := by
    have hh := eq_X_mul_shift_add_const dz
    rwa [← coeff_zero_eq_constantCoeff, dz_zero, map_zero, add_zero] at hh
  have huc : constantCoeff u = 1 := by simpa [u] using dz_one
  have hec : constantCoeff (ez 3 240) = 1 := by simp [ez, sz]
  refine ⟨b, h, ?_, ?_⟩
  · simp only [b, hd, mul_pow, mul_assoc, coeff_X_pow_mul', le_rfl, if_true, Nat.sub_self]
    simp [huc, hec]
  · intro j hj
    simp [b, hd, mul_pow, mul_assoc, coeff_X_pow_mul', not_le_of_gt hj]

lemma red_iff {m : ℕ} {f g : PowerSeries ℤ} : red m f = red m g ↔
    ∀ j, (m : ℤ) ∣ coeff j f - coeff j g := by
  constructor
  · intro h j
    have h' := congrArg (coeff j) h
    simpa [PowerSeries.coeff_map, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] using h'.symm
  · intro h
    ext j
    rw [coeff_map, coeff_map]
    change (↑(coeff j f) : ZMod m) = ↑(coeff j g)
    rw [eq_comm, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    exact h j

lemma red_mono {a b : ℕ} (d : a ∣ b) {f g : PowerSeries ℤ} (h : red b f = red b g) :
    red a f = red a g := red_iff.2 fun j => (Int.natCast_dvd_natCast.2 d).trans (red_iff.1 h j)

lemma red_czero (a : ℕ) : red a (C (a : ℤ)) = 0 := by
  rw [PowerSeries.map_C]
  change C (((a : ℤ) : ZMod a)) = 0
  rw [Int.cast_natCast, ZMod.natCast_self, map_zero]

lemma red_factor (a : ℕ) (y : PowerSeries ℤ) (hy : red a y = 0) : ∃ z, y = C (a : ℤ) * z := by
  rw [← map_zero (red a)] at hy
  refine ⟨mk fun j => coeff j y / (a : ℤ), ?_⟩
  ext j
  rw [coeff_C_mul, coeff_mk]
  exact (Int.mul_ediv_cancel' (by simpa using red_iff.1 hy j)).symm

lemma red_pow_lift {p : ℕ} {f : PowerSeries ℤ} (h : red p f = 1) (n : ℕ) :
    red (p^(n+1)) (f^(p^n)) = 1 := by
  have key : ∀ m : ℕ, ∀ x : PowerSeries ℤ, red (p^(m+1)) x = 1 → red (p^(m+2)) (x^p) = 1 := by
    intro m x hx
    have hr : red p x = 1 := by
      rw [← map_one (red (p^(m+1)))] at hx
      simpa using red_mono (dvd_pow_self p (by omega)) hx
    obtain ⟨u, hu⟩ := red_factor (p^(m+1)) (x-1) (by simp [hx])
    let s := ∑ i ∈ Finset.range p, x^i
    have hs : red p s = 0 := by
      simp only [s, map_sum, map_pow, hr, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [← map_natCast C p, ZMod.natCast_self, map_zero]
    obtain ⟨v, hv⟩ := red_factor p s hs
    have he : x^p - 1 = (x-1)*s := by
      dsimp [s]
      rw [mul_comm]
      exact (geom_sum_mul x p).symm
    have hh : red (p^(m+2)) (x^p - 1) = 0 := by
      rw [he, hu, hv]
      have he' : ((p^(m+1) : ℕ) : ℤ) * p = ((p^(m+2) : ℕ) : ℤ) := by exact_mod_cast (pow_succ p (m+1)).symm
      rw [show C ((p^(m+1) : ℕ) : ℤ) * u * (C (p : ℤ) * v) = C (((p^(m+1) : ℕ) : ℤ) * p) * (u*v) by rw [map_mul]; ring, he', map_mul, red_czero, zero_mul]
    simpa [sub_eq_zero] using hh
  induction n with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, pow_one, pow_zero, pow_one]
    exact h
  | succ n ih =>
    rw [pow_succ p n, pow_mul]
    exact key n _ ih

lemma pn_bern_rec (n : ℕ) (hn : 0 < n) :
    ((n+1 : ℕ) : ℚ) * bernoulli n = -∑ j ∈ range n, ((n+1).choose j : ℚ) * bernoulli j := by
  have h := sum_bernoulli (n+1)
  rw [sum_range_succ, Nat.choose_succ_self_right, if_neg (by omega)] at h
  linarith

lemma pn_bern_small {p : ℕ} [hp : Fact (Nat.Prime p)] (n : ℕ) (hn : n+1 < p) :
    padicNorm p (bernoulli n) ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · simp [h0]
    have hn' : padicNorm p (((n+1 : ℕ) : ℚ)) = 1 :=
      (padicNorm.nat_eq_one_iff _).2 (Nat.not_dvd_of_pos_of_lt (by omega) hn)
    have h := congrArg (padicNorm p) (pn_bern_rec n (by omega))
    rw [padicNorm.mul, hn', one_mul, padicNorm.neg] at h
    rw [h]
    apply padicNorm.sum_le (Finset.nonempty_range_iff.2 (by omega))
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [padicNorm.mul]
    exact mul_le_one₀ (padicNorm.of_nat _) (padicNorm.nonneg _) (ih j hj' (by omega))

lemma pn_bern {p : ℕ} [hp : Fact (Nat.Prime p)] :
    padicNorm p ((p : ℚ) * bernoulli (p-1)) = 1 := by
  have h2 := hp.out.two_le
  have ht : p-1+1 = p := by omega
  have h := pn_bern_rec (p-1) (by omega)
  rw [ht] at h
  rw [h, padicNorm.neg, show p-1 = p-2+1 by omega, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, bernoulli_zero, one_mul]
  have hh : padicNorm p (∑ j ∈ range (p-2), (p.choose (j+1) : ℚ) * bernoulli (j+1)) < 1 := by
    by_cases h3 : p-2 = 0
    · simp [h3]
    apply padicNorm.sum_lt (Finset.nonempty_range_iff.2 (by omega))
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have hd := hp.out.dvd_choose_self (show j+1 ≠ 0 by omega) (show j+1 < p by omega)
    rw [padicNorm.mul]
    calc
      _ ≤ padicNorm p (p.choose (j+1) : ℚ) * 1 :=
        mul_le_mul_of_nonneg_left (pn_bern_small _ (by omega)) (padicNorm.nonneg _)
      _ < 1 := by simpa using (padicNorm.nat_lt_one_iff _).2 hd
  rw [padicNorm.add_eq_max_of_ne (by simpa using hh.ne), padicNorm.one, max_eq_right hh.le]

lemma pn_ecoef {p : ℕ} [hp : Fact (Nat.Prime p)] :
    padicNorm p (-(2*((p-1 : ℕ) : ℚ)/bernoulli (p-1))) < 1 := by
  have ht : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have hb := pn_bern (p := p)
  rw [padicNorm.mul, padicNorm.padicNorm_p hp.out.one_lt] at hb
  have hb' : padicNorm p (bernoulli (p-1)) = p := by
    calc
      _ = (p : ℚ) * ((p : ℚ)⁻¹ * padicNorm p (bernoulli (p-1))) := by field_simp
      _ = _ := by rw [hb, mul_one]
  rw [padicNorm.neg, padicNorm.div, hb']
  apply (div_lt_iff₀ (by positivity)).2
  simpa using (padicNorm.of_nat (p := p) (2*(p-1))).trans_lt ht

lemma frac_info {p : ℕ} [hp : Fact (Nat.Prime p)] (x : ℚ) (hx : padicNorm p x < 1) :
    (p : ℤ) ∣ x.num ∧ ¬ p ∣ x.den := by
  have h := hx
  rw [← Rat.num_div_den x, padicNorm.div] at h
  by_cases hd : p ∣ x.den
  · have hn : ¬ (p : ℤ) ∣ x.num := by
      intro h
      have h' : p ∣ x.num.natAbs := by exact_mod_cast (Int.dvd_natAbs.2 h)
      exact hp.out.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd h' hd)
    rw [(padicNorm.int_eq_one_iff _).2 hn] at h
    have hd0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hpos : 0 < padicNorm p (x.den : ℚ) := lt_of_le_of_ne (padicNorm.nonneg _) (fun hz => hd0 (padicNorm.zero_of_padicNorm_eq_zero hz.symm))
    have hh := (div_lt_iff₀ hpos).1 h
    exact ((by simpa using hh : 1 < padicNorm p (x.den : ℚ)).not_ge (padicNorm.of_nat _)).elim
  · rw [(padicNorm.nat_eq_one_iff _).2 hd, div_one] at h
    exact ⟨(padicNorm.int_lt_one_iff _).1 h, hd⟩

lemma int_hasse_big {p : ℕ} [hp : Fact (Nat.Prime p)] (hk : 3 ≤ p-1) (he : Even (p-1)) :
    ∃ F : PowerSeries ℤ, IC ((p-1 : ℕ) : ℤ) F ∧ red p F = 1 := by
  let x := -(2*((p-1 : ℕ) : ℚ)/bernoulli (p-1))
  obtain ⟨hn, hd⟩ := frac_info x pn_ecoef
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let d : ZMod p := x.den
  have hd' : d ≠ 0 := by dsimp [d]; rwa [ZMod.natCast_eq_zero_iff]
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (d⁻¹)
  let j := p-1-1
  let F : PowerSeries ℤ := mk fun n => if n = 0 then a * (x.den : ℤ) else a * x.num * ((ArithmeticFunction.sigma j) n : ℤ)
  have hF : iq F = C ((a : ℚ)*x.den) * eisensteinExpansion j x := by
    ext n
    rw [coeff_map, coeff_C_mul, eisensteinExpansion, coeff_mk]
    have hh : (x : ℚ) * x.den = x.num := by
      calc
        _ = ((x.num : ℚ)/x.den)*x.den := congrArg (fun y : ℚ => y*(x.den : ℚ)) (Rat.num_div_den x).symm
        _ = _ := div_mul_cancel₀ _ (show (x.den : ℚ) ≠ 0 by exact_mod_cast x.den_nz)
    by_cases h : n = 0
    · simp [h]
    · rw [if_neg h]
      simp only [coeff_mk, if_neg h, map_mul, map_natCast]
      change (a : ℚ) * (x.num : ℚ) * _ = _
      rw [← hh]
      ring
  refine ⟨F, ?_, ?_⟩
  · unfold IC
    rw [hF]
    exact cx_scale (cx_e (p-1) hk he) _
  · ext n
    rw [coeff_map, coeff_one]
    have hz : (x.num : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hn
    by_cases h : n = 0
    · simp only [F, coeff_mk, if_pos h, map_mul, map_natCast]
      change (a : ZMod p) * d = 1
      rw [ha, inv_mul_cancel₀ hd']
    · simp only [F, coeff_mk, if_neg h, map_mul, map_natCast]
      change (a : ZMod p) * (x.num : ZMod p) * _ = 0
      simp [hz]

lemma int_hasse (p : ℕ) (hp : Nat.Prime p) :
    ∃ F : PowerSeries ℤ, IC (12*((p-1 : ℕ) : ℤ)) F ∧ red p F = 1 := by
  by_cases h : p = 2
  · subst p
    have hz : red 2 (ez 3 240) = 1 := by
      have hc : red 2 (C 240) = 0 := by rw [PowerSeries.map_C]; change C ((240 : ℤ) : ZMod 2) = 0; rw [show ((240 : ℤ) : ZMod 2) = 0 by decide, map_zero]
      rw [ez, map_add, map_mul, hc, zero_mul, map_one, add_zero]
    exact ⟨(ez 3 240)^3, ic_pow ic4 3, by simp [hz]⟩
  by_cases h' : p = 3
  · subst p
    have hz : red 3 (ez 3 240) = 1 := by
      have hc : red 3 (C 240) = 0 := by rw [PowerSeries.map_C]; change C ((240 : ℤ) : ZMod 3) = 0; rw [show ((240 : ℤ) : ZMod 3) = 0 by decide, map_zero]
      rw [ez, map_add, map_mul, hc, zero_mul, map_one, add_zero]
    exact ⟨(ez 3 240)^6, ic_pow ic4 6, by simp [hz]⟩
  have h5 := hp.five_le_of_ne_two_of_ne_three h h'
  have he : Even (p-1) := by
    obtain ⟨j, hj⟩ := hp.eq_two_or_odd'.resolve_left h
    exact ⟨j, by omega⟩
  let : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨F, hF, hFr⟩ := int_hasse_big (p := p) (by omega) he
  exact ⟨F^12, ic_pow hF 12, by simp [hFr]⟩

lemma hasse_comb (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (i : ℕ) {w : ℤ}
    (loc : ∀ p ∈ S, ∃ f : PowerSeries ℤ, IC w f ∧ red (p^i) f = 1) :
    ∃ f : PowerSeries ℤ, IC w f ∧ ∀ p ∈ S, red (p^i) f = 1 := by
  classical
  have hcop : (↑S : Set ℕ).Pairwise (Function.onFun Nat.Coprime fun p => p^i) := by
    intro a ha b hb hn
    exact ((hS a ha).coprime_iff_not_dvd.2 (fun hd => hn ((Nat.prime_dvd_prime_iff_eq (hS a ha) (hS b hb)).1 hd))).pow _ _
  let a := fun q => if hq : q ∈ S then (loc q hq).choose else (0 : PowerSeries ℤ)
  let c := fun q => Nat.chineseRemainderOfFinset (fun p => if q = p then 1 else 0) (fun p => p^i) S
    (fun p hp => pow_ne_zero _ (hS p hp).ne_zero) hcop
  have hc (q p : ℕ) (hp : p ∈ S) : ((c q : ℕ) : ZMod (p^i)) = if q = p then 1 else 0 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 ((c q).property p hp)
    simpa [apply_ite] using h
  have hcred (q p : ℕ) (hp : p ∈ S) : red (p^i) (C (((c q : ℕ) : ℤ))) = if q=p then 1 else 0 := by
    rw [PowerSeries.map_C]
    change C ((((c q : ℕ) : ℤ) : ZMod (p^i))) = _
    rw [Int.cast_natCast, hc q p hp]
    split_ifs <;> simp
  let t := fun q => C (((c q : ℕ) : ℤ)) * a q
  have ht : ∀ q ∈ S, IC w (t q) := by
    intro q hq
    exact ic_scale (by simpa [a, hq] using (loc q hq).choose_spec.1) _
  have hsum (U : Finset ℕ) (hu : ∀ q ∈ U, IC w (t q)) : IC w (∑ q ∈ U, t q) := by
    induction U using Finset.induction_on with
    | empty => simpa using ic_zero w
    | insert p U hp ih =>
      rw [Finset.sum_insert hp]
      exact ic_add (hu p (Finset.mem_insert_self _ _)) (ih fun q hq => hu q (Finset.mem_insert_of_mem hq))
  refine ⟨∑ q ∈ S, t q, hsum S ht, ?_⟩
  intro p hp
  rw [map_sum, Finset.sum_eq_single_of_mem p hp]
  · dsimp only [t]
    rw [map_mul, hcred p p hp, if_pos rfl, one_mul]
    simpa [a, hp] using (loc p hp).choose_spec.2
  · intro q hq hn
    dsimp only [t]
    rw [map_mul, hcred q p hp, if_neg hn, zero_mul]

lemma approximate_coeffs (S : Finset ℕ) (i : ℕ) {w : ℤ} (f : PowerSeries ℤ)
    (basis : ∀ n < i, ∃ b : PowerSeries ℤ, IC w b ∧ coeff n b = 1 ∧ ∀ j < n, coeff j b = 0)
    (g : PowerSeries ℤ) (hg : IC w g) (he : ∀ p ∈ S, red (p^i) g = red (p^i) f) :
    ∃ g' : PowerSeries ℤ, IC w g' ∧ (∀ p ∈ S, red (p^i) g' = red (p^i) f) ∧
      ∀ n < i, coeff n g' = coeff n f := by
  have aux : ∀ j ≤ i, ∃ g' : PowerSeries ℤ, IC w g' ∧ (∀ p ∈ S, red (p^i) g' = red (p^i) f) ∧
      ∀ n < j, coeff n g' = coeff n f := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨g, hg, he, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨g', hg', he', hlow⟩ := ih (by omega)
      obtain ⟨b, hb, hbj, hb0⟩ := basis j (by omega)
      let c := coeff j f - coeff j g'
      refine ⟨g' + C c * b, ic_add hg' (ic_scale hb c), ?_, ?_⟩
      · intro p hp
        have h := congrArg (coeff j) (he' p hp)
        simp only [coeff_map] at h
        have hc : (c : ZMod (p^i)) = 0 := by
          change (Int.castRingHom (ZMod (p^i))) c = 0
          simp only [c, map_sub, h, sub_self]
        rw [map_add, map_mul, PowerSeries.map_C]
        change _ + C (c : ZMod (p^i)) * _ = _
        simp [hc, he' p hp]
      · intro n hn
        rw [map_add, coeff_C_mul]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
        · rw [hb0 n hlt, hlow n hlt]
          ring
        · rw [hbj]
          dsimp [c]
          ring
  exact aux i le_rfl

def pset (i : ℕ) := (Finset.range (i+1)).filter Nat.Prime
def nu (i : ℕ) := (i+2).factorial ^ (i+2)
def WU (i : ℕ) := nu i - 1

lemma nu_le (i : ℕ) : i + 2 ≤ nu i := by
  unfold nu
  refine (Nat.self_le_factorial _).trans ?_
  simpa using (pow_le_pow_right₀ (Nat.succ_le_of_lt (Nat.factorial_pos (i+2))) (show 1 ≤ i+2 by omega))

lemma nu_mono (i : ℕ) : nu i ≤ nu (i+1) := by
  apply le_trans (pow_le_pow_left' (Nat.factorial_le (by omega : i+2 ≤ i+1+2)) (i+2))
  exact pow_le_pow_right₀ (Nat.succ_le_of_lt (Nat.factorial_pos _)) (by omega)

lemma nu_dvd {i p : ℕ} (hp : Nat.Prime p) (hi : p ≤ i) : (p-1)*p^i ∣ nu i := by
  have hp2 := hp.two_le
  have ha := Nat.dvd_factorial (show 0 < p-1 by omega) (show p-1 ≤ i+2 by omega)
  have hb := Nat.dvd_factorial hp.pos (show p ≤ i+2 by omega)
  refine (mul_dvd_mul ha (pow_dvd_pow_of_dvd hb i)).trans ?_
  rw [← pow_succ', nu]
  exact pow_dvd_pow _ (by omega)

lemma wu_diff (i : ℕ) : WU (i+1) - WU i = nu (i+1) - nu i := by
  have := nu_le i
  have := nu_mono i
  unfold WU
  omega

lemma weight_stage (i p : ℕ) (hp : Nat.Prime p) (hi : p ≤ i) :
    Int.ModEq (((p-1)*p^i : ℕ) : ℤ) (12*(WU i : ℤ)) (-12) := by
  have hpos := nu_le i
  have hd := Int.natCast_dvd_natCast.2 (nu_dvd hp hi)
  apply Int.modEq_iff_dvd.2
  have h : (-12 : ℤ) - 12*(WU i : ℤ) = (nu i : ℤ) * (-12) := by
    unfold WU
    push_cast [Nat.cast_sub (show 1 ≤ nu i by omega)]
    ring
  rw [h]
  exact hd.mul_right _

lemma stage_hasse (i : ℕ) : ∃ f : PowerSeries ℤ, IC (12 * ((WU (i+1)-WU i : ℕ) : ℤ)) f ∧
      ∀ p ∈ pset i, red (p^(i+1)) f = 1 := by
  have hmem (p : ℕ) (hp : p ∈ pset i) : Nat.Prime p ∧ p ≤ i := by
    simpa [pset, Nat.lt_succ_iff, and_comm] using hp
  apply hasse_comb (pset i) (fun p hp => (hmem p hp).1) (i+1)
  intro p hp
  obtain ⟨hpp, hpi⟩ := hmem p hp
  obtain ⟨f, hf, hr⟩ := int_hasse p hpp
  have hd : (p-1)*p^i ∣ WU (i+1)-WU i := by
    rw [wu_diff]
    have hdiv := mul_dvd_mul_left (p-1) (pow_dvd_pow p (by omega : i ≤ i+1))
    exact Nat.dvd_sub (hdiv.trans (nu_dvd hpp (show p ≤ i+1 by omega))) (nu_dvd hpp hpi)
  obtain ⟨a, ha⟩ := hd
  refine ⟨(f^(p^i))^a, ?_, ?_⟩
  · rw [ha]
    convert ic_pow (ic_pow hf (p^i)) a using 1
    push_cast
    ring
  · rw [map_pow, red_pow_lift hr i, one_pow]

lemma step_works (i : ℕ) (f : PowerSeries ℤ) (h : IC (12*(WU i : ℤ)) f) :
    ∃ g : PowerSeries ℤ, IC (12*(WU (i+1) : ℤ)) g ∧
      (∀ p ∈ pset i, red (p^(i+1)) g = red (p^(i+1)) f) ∧ ∀ n ≤ i, coeff n g = coeff n f := by
  obtain ⟨a, ha, had⟩ := stage_hasse i
  have hadd : 12*(WU i : ℤ) + 12*((WU (i+1)-WU i : ℕ) : ℤ) = 12*(WU (i+1) : ℤ) := by
    have hh : WU i ≤ WU (i+1) := Nat.sub_le_sub_right (nu_mono i) _
    push_cast [Nat.cast_sub hh]
    ring
  have hc := ic_mul h ha
  rw [hadd] at hc
  have hb (n : ℕ) (hn : n < i+1) := basic_basis (WU (i+1)) n (by
    have := nu_le (i+1)
    unfold WU
    omega)
  simpa only [Nat.lt_succ_iff] using approximate_coeffs (pset i) (i+1) f hb (f*a) hc (fun p hp => by rw [map_mul, had p hp, mul_one])

lemma weight_counter (f : ℕ → PowerSeries ℤ) (W : ℕ → ℤ)
    (hcl : ∀ i, IC (W i) (f i)) (hnz : coeff 0 (f 0) = 1)
    (hstep : ∀ i, ∀ j ≤ i, coeff j (f (i+1)) = coeff j (f i))
    (hred : ∀ i p, Nat.Prime p → p ≤ i → red (p^(i+1)) (f (i+1)) = red (p^(i+1)) (f i))
    (hweight : ∀ i p, Nat.Prime p → p ≤ i → Int.ModEq (((p-1)*p^i : ℕ) : ℤ) (W i) (-12)) :
    ∃ F, HasCommonDenominator F ∧ (∀ p, Nat.Prime p → IsPadicModularExpansion p (-12) F) ∧
      ¬ IsQuasimodularExpansion (-12) F := by
  let F := mk (fun n => coeff n (f n))
  refine ⟨iq F, ⟨1, by decide, fun n => ⟨coeff n F, by simp⟩⟩, ?_, ?_⟩
  · intro p hp
    let : Fact (Nat.Prime p) := ⟨hp⟩
    refine ⟨W, fun i => iq (f i), hcl, ?_⟩
    intro m
    refine ⟨max p m, ?_⟩
    intro i hi
    have hpi := (le_max_left p m).trans hi
    have hmi := (le_max_right p m).trans hi
    have hd : p^m ∣ p^i := pow_dvd_pow p hmi
    refine ⟨(hweight i p hp hpi).of_dvd (by exact_mod_cast mul_dvd_mul_left (p-1) hd), ?_⟩
    intro n
    have hstable : ∀ j, n ≤ j → coeff n (f j) = coeff n (f n) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih => exact (hstep j n hj).trans ih
    have hstable' : ∀ j, i ≤ j → red (p^m) (f j) = red (p^m) (f i) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        exact (red_mono (pow_dvd_pow p (show m ≤ j+1 by omega)) (hred j p hp (hpi.trans hj))).trans ih
    have hz := red_iff.1 (hstable' (max n i) (le_max_right n i)).symm n
    rw [hstable _ (le_max_left n i)] at hz
    have hh := padicNorm.dvd_iff_norm_le.1 hz
    rw [Int.cast_sub, zpow_neg, zpow_natCast] at hh
    rw [coeff_map, coeff_map, coeff_mk]
    exact hh
  · rintro ⟨P, hP, hF⟩
    have hzero : P = 0 := by
      ext d
      simp only [MvPolynomial.coeff_zero]
      apply hP.coeff_eq_zero
      have hnonneg : 0 ≤ Finsupp.weight (![2, 4, 6] : Fin 3 → ℤ) d := by
        rw [Finsupp.weight_eq_sum]
        apply Finset.sum_nonneg
        intro j _
        fin_cases j <;> simp
      omega
    rw [hzero, map_zero] at hF
    have hh := congrArg (coeff 0) hF
    simp [F, hnz] at hh

lemma counter_construction :
    ∃ F, HasCommonDenominator F ∧ (∀ p, Nat.Prime p → IsPadicModularExpansion p (-12) F) ∧
      ¬ IsQuasimodularExpansion (-12) F := by
  classical
  obtain ⟨f0, h0, hnz, _⟩ := basic_basis (WU 0) 0 (Nat.zero_le _)
  let s : ∀ i, {f // IC (12*(WU i : ℤ)) f} := Nat.rec ⟨f0, h0⟩
    (fun i f => ⟨(step_works i f.val f.prop).choose, (step_works i f.val f.prop).choose_spec.1⟩)
  refine weight_counter (fun i => (s i).val) (fun i => 12*(WU i : ℤ)) (fun i => (s i).prop) hnz ?_ ?_ weight_stage
  · intro i j hj
    exact (step_works i (s i).val (s i).prop).choose_spec.2.2 j hj
  · intro i p hp hi
    exact (step_works i (s i).val (s i).prop).choose_spec.2.1 p (by simp [pset, hp, hi])

end OMA.S_mo_196123

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196123.main) := by
  intro h
  obtain ⟨f, hd, hp, hq⟩ := OMA.S_mo_196123.counter_construction
  exact hq (h (-12) f hd hp)