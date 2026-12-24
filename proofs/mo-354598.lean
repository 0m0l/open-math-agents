import OMAStatements.S_mo_354598

open Polynomial OMA.S_mo_354598

private lemma cubic_monic_degree {R : Type*} [CommRing R] [Nontrivial R] (a b c : R) :
    (cubic R a b c).Monic ∧ (cubic R a b c).natDegree = 3 := by
  have top : (cubic R a b c).coeff 3 = 1 := by
    simp only [cubic, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num
  have bound : (cubic R a b c).natDegree ≤ 3 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h2 : k ≠ 2 := by omega
    have h3 : k ≠ 3 := by omega
    simp only [cubic, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, h0, h1, h2, h3, if_false, sub_zero, add_zero]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one 3 bound top,
    le_antisymm bound (le_natDegree_of_ne_zero (top.trans_ne one_ne_zero))⟩

private lemma irreducible_cubic (p a b c : ℤ) (hp : Prime p)
    (ha : p ∣ a) (hb : p ∣ b) (hc : p ∣ c) (hc2 : ¬ p ^ 2 ∣ c) :
    Irreducible (cubic ℚ (a : ℚ) (b : ℚ) (c : ℚ)) := by
  obtain ⟨hm, hd⟩ := cubic_monic_degree a b c
  let I : Ideal ℤ := Ideal.span {p}
  have hi : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have he : (cubic ℤ a b c).IsEisensteinAt I := by
    refine hm.isEisensteinAt_of_mem_of_notMem hi.ne_top ?_ ?_
    · intro k hk
      rw [hd] at hk
      rw [show I = Ideal.span {p} from rfl, Ideal.mem_span_singleton]
      interval_cases k
      · simpa only [cubic, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, reduceCtorEq, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 1 by decide, if_true, if_false, zero_sub, sub_zero, add_zero, zero_add, dvd_neg] using hc
      · simpa only [cubic, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, reduceCtorEq, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 1 by decide, if_true, if_false, zero_sub, sub_zero, add_zero, zero_add, dvd_neg] using hb
      · simpa only [cubic, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, reduceCtorEq, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 1 by decide, if_true, if_false, zero_sub, sub_zero, add_zero, zero_add, dvd_neg] using ha
    · rw [show I = Ideal.span {p} from rfl, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simpa only [cubic, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, reduceCtorEq, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 1 by decide, if_true, if_false, zero_sub, sub_zero, add_zero, zero_add, dvd_neg] using hc2
  have hz := he.irreducible hi hm.isPrimitive (by omega)
  simpa [cubic] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hz

private lemma cubic_norm (a b c : ℚ) (hc : c ≠ 0) :
    let f := cubic ℚ a b c
    let α : AdjoinRoot f := algebraMap ℚ (AdjoinRoot f) c * AdjoinRoot.root f
    α ≠ 0 ∧ Algebra.norm ℚ α = c ^ 4 := by
  classical
  dsimp only
  let f := cubic ℚ a b c
  obtain ⟨hm, hd⟩ := cubic_monic_degree a b c
  let pb := AdjoinRoot.powerBasis hm.ne_zero
  have hdim : Module.finrank ℚ (AdjoinRoot f) = 3 := by
    exact pb.finrank.trans hd
  have hroot : Algebra.norm ℚ (AdjoinRoot.root f) = c := by
    rw [← AdjoinRoot.powerBasis_gen hm.ne_zero, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
      AdjoinRoot.minpoly_powerBasis_gen_of_monic hm, AdjoinRoot.powerBasis_dim, hd]
    simp [f, cubic, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    <;> ring
  have hnorm : Algebra.norm ℚ (algebraMap ℚ (AdjoinRoot f) c * AdjoinRoot.root f) = c ^ 4 := by
    rw [map_mul, Algebra.norm_algebraMap, hdim, hroot]
    ring
  refine ⟨?_, hnorm⟩
  intro hzero
  letI := Module.Finite.of_basis pb.basis
  have : f.degree ≠ 0 := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
    decide
  haveI : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f this
  rw [hzero, Algebra.norm_zero] at hnorm
  exact pow_ne_zero _ hc hnorm.symm

private lemma cubic_aeval {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (a b c : R) (x : S) :
    aeval x (cubic R a b c) =
      x ^ 3 - algebraMap R S a * x ^ 2 + algebraMap R S b * x - algebraMap R S c := by
  simp [cubic]

private lemma hensel_cubic {p : ℕ} [Fact p.Prime] (a b c n : ℤ)
    (hval : (p : ℤ) ∣ n ^ 3 - a * n ^ 2 + b * n - c)
    (hder : ¬ (p : ℤ) ∣ 3 * n ^ 2 - 2 * a * n + b) :
    ∃ z : ℤ_[p], (cubic ℤ a b c).aeval z = 0 ∧ ‖z - (n : ℤ_[p])‖ < 1 ∧
      ∀ w : ℤ_[p], (cubic ℤ a b c).aeval w = 0 → ‖w - (n : ℤ_[p])‖ < 1 → w = z := by
  have hv : ‖(cubic ℤ a b c).aeval (n : ℤ_[p])‖ < 1 := by
    rw [cubic_aeval]
    simp only [eq_intCast, ← Int.cast_pow, ← Int.cast_mul, ← Int.cast_sub, ← Int.cast_add]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).2 hval
  have hd : ‖(cubic ℤ a b c).derivative.aeval (n : ℤ_[p])‖ = 1 := by
    have hcalc : (cubic ℤ a b c).derivative.aeval (n : ℤ_[p]) =
        ((3 * n ^ 2 - 2 * a * n + b : ℤ) : ℤ_[p]) := by
      simp [cubic, map_ofNat]
      push_cast
      <;> ring
    rw [hcalc]
    rw [PadicInt.norm_def, PadicInt.coe_intCast]
    have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
    exact Padic.norm_intCast_eq_one_iff.2 (hp.coprime_iff_not_dvd.mpr hder).symm
  obtain ⟨z, hz, hclose, _, hu⟩ := hensels_lemma (F := cubic ℤ a b c) (p := p) (a := (n : ℤ_[p]))
    (by simpa [hd] using hv)
  exact ⟨z, hz, by simpa [hd] using hclose, fun w hw hdist => hu w hw (by simpa [hd] using hdist)⟩

private lemma valuation_of_norm_one {p : ℕ} [hp : Fact p.Prime] {x : ℚ_[p]}
    (hx : ‖x‖ = 1) : x.valuation = 0 := by
  have hne : x ≠ 0 := by rintro rfl; simp at hx
  have h := Padic.norm_eq_zpow_neg_valuation hne
  rw [hx, ← zpow_zero (p : ℝ)] at h
  have hzero := (zpow_right_strictMono₀ (by exact_mod_cast hp.out.one_lt : 1 < (p : ℝ))).injective h
  omega

private lemma mod_of_close {p : ℕ} [Fact p.Prime] {z w : ℤ_[p]}
    (h : ‖z - w‖ < 1) : PadicInt.toZMod z = PadicInt.toZMod w := by
  have hm : z - w ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    by rw [IsLocalRing.mem_maximalIdeal]; exact PadicInt.not_isUnit_iff.mpr h
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, sub_eq_zero] at hm
  exact hm


private lemma norm_one_of_mod_ne_zero {p : ℕ} [Fact p.Prime] {z : ℤ_[p]}
    (h : PadicInt.toZMod z ≠ 0) : ‖(z : ℚ_[p])‖ = 1 := by
  apply PadicInt.isUnit_iff.mp
  by_contra hn
  have hm : z ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [IsLocalRing.mem_maximalIdeal]
    exact hn
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hm
  exact h hm

private lemma two_local :
    ∃ r : ℚ_[2], (∀ x : ℚ_[2], aeval x F = 0 ↔ x = r) ∧
      Padic.valuation (6 * r) = 1 := by
  obtain ⟨z, hz, hclose, huniq⟩ := hensel_cubic (p := 2) 3 0 6 1 (by decide) (by decide)
  have hmod : PadicInt.toZMod z = 1 := by
    simpa using mod_of_close hclose
  have hznorm : ‖(z : ℚ_[2])‖ = 1 := norm_one_of_mod_ne_zero (by simp [hmod])
  have norm3 : ‖(3 : ℚ_[2])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 (by decide : Nat.Coprime 2 3)
  have val6 : (6 : ℚ_[2]).valuation = 1 := by
    rw [show (6 : ℚ_[2]) = 2 * 3 by norm_num,
      Padic.valuation_mul (by norm_num) (by norm_num),
      show (2 : ℚ_[2]).valuation = 1 from Padic.valuation_p,
      valuation_of_norm_one norm3, add_zero]
  have hzF : aeval (z : ℚ_[2]) F = 0 := by
    have h : z ^ 3 - 3 * z ^ 2 - 6 = 0 := by
      simpa only [cubic_aeval, eq_intCast, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero] using hz
    have hc := congrArg (fun w : ℤ_[2] => (w : ℚ_[2])) h
    simp [F, cubic_aeval]; exact hc
  refine ⟨z, fun x => ⟨fun hx => ?_, fun he => he.symm ▸ hzF⟩, ?_⟩
  · have hxeq : x ^ 2 * (x - 3) = 6 := by
      simp [F, cubic_aeval] at hx
      linear_combination hx
    have norm6 : ‖(6 : ℚ_[2])‖ < 1 := Padic.norm_natCast_lt_one_iff.2 (by decide : 2 ∣ 6)
    have nx : ‖x‖ = 1 := by
      rcases lt_trichotomy ‖x‖ 1 with hlt | heq | hgt
      · have hs := Padic.add_eq_max_of_ne (q := x) (r := -(3 : ℚ_[2]))
          (by rw [norm_neg, norm3]; exact hlt.ne)
        rw [← sub_eq_add_neg, norm_neg, norm3, max_eq_right hlt.le] at hs
        have hx0 : x ≠ 0 := by rintro rfl; norm_num at hxeq
        have hs0 : x - 3 ≠ 0 := by rintro h; simp [h] at hxeq
        have hv := congrArg Padic.valuation hxeq
        rw [Padic.valuation_mul (pow_ne_zero _ hx0) hs0, Padic.valuation_pow,
          valuation_of_norm_one hs, val6] at hv
        omega
      · exact heq
      · have hs := Padic.add_eq_max_of_ne (q := x) (r := -(3 : ℚ_[2]))
          (by rw [norm_neg, norm3]; exact hgt.ne')
        rw [← sub_eq_add_neg, norm_neg, norm3, max_eq_left hgt.le] at hs
        have h := congrArg norm hxeq
        rw [norm_mul, norm_pow, hs] at h
        nlinarith [sq_nonneg (‖x‖ - 1), mul_pos (pow_pos (by linarith : 0 < ‖x‖) 2) (sub_pos.mpr hgt)]
    let w : ℤ_[2] := ⟨x, nx.le⟩
    have hw : (cubic ℤ 3 0 6).aeval w = 0 := by
      have hh : x ^ 3 - 3 * x ^ 2 - 6 = 0 := by simpa [F, cubic_aeval] using hx
      have hh' : w ^ 3 - 3 * w ^ 2 - 6 = 0 := Subtype.coe_injective hh
      simpa only [cubic_aeval, eq_intCast, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero] using hh'
    have hwu : IsUnit w := PadicInt.isUnit_iff.mpr nx
    have hm : PadicInt.toZMod w = 1 := by
      rcases (show ∀ k : ZMod 2, k = 0 ∨ k = 1 by decide) (PadicInt.toZMod w) with h | h
      · exact ((hwu.map PadicInt.toZMod).ne_zero h).elim
      · exact h
    have hwc : ‖w - 1‖ < 1 := by
      apply PadicInt.not_isUnit_iff.mp
      intro hunit
      exact (hunit.map PadicInt.toZMod).ne_zero (by simp [hm])
    exact congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) (huniq w hw hwc)
  · have hz0 : (z : ℚ_[2]) ≠ 0 := by intro h; rw [h, norm_zero] at hznorm; norm_num at hznorm
    rw [Padic.valuation_mul (by norm_num) hz0, valuation_of_norm_one hznorm, val6, add_zero]

private lemma three_local :
    ∃ r : Fin 3 → ℚ_[31], Function.Injective r ∧
      (∀ i, aeval (r i) G = 0) ∧ Padic.valuation (62 * r 1) = 1 := by
  obtain ⟨z0, hz0, hc0, _⟩ := hensel_cubic (p := 31) 12 48 62 0 (by decide) (by decide)
  obtain ⟨z1, hz1, hc1, _⟩ := hensel_cubic (p := 31) 12 48 62 28 (by decide) (by decide)
  obtain ⟨z2, hz2, hc2, _⟩ := hensel_cubic (p := 31) 12 48 62 15 (by decide) (by decide)
  let z : Fin 3 → ℤ_[31] := ![z0, z1, z2]
  let a : Fin 3 → ZMod 31 := ![0, 28, 15]
  have hm (i : Fin 3) : PadicInt.toZMod (z i) = a i := by
    fin_cases i
    · simpa [z, a] using mod_of_close hc0
    · change PadicInt.toZMod z1 = (28 : ZMod 31)
      exact (mod_of_close hc1).trans (map_intCast PadicInt.toZMod 28)
    · change PadicInt.toZMod z2 = (15 : ZMod 31)
      exact (mod_of_close hc2).trans (map_intCast PadicInt.toZMod 15)
  refine ⟨fun i => z i, ?_, ?_, ?_⟩
  · intro i j hij
    have h := congrArg PadicInt.toZMod (Subtype.coe_injective hij)
    rw [hm, hm] at h
    exact (show Function.Injective a by decide) h
  · intro i
    have h : aeval (z i) (cubic ℤ 12 48 62) = 0 := by
      fin_cases i
      · exact hz0
      · exact hz1
      · exact hz2
    rw [cubic_aeval] at h
    have hp := congrArg (fun w : ℤ_[31] => (w : ℚ_[31])) h
    simp [G, cubic_aeval]; push_cast at hp; exact hp
  · have hnorm : ‖(z 1 : ℚ_[31])‖ = 1 := norm_one_of_mod_ne_zero (by rw [hm]; decide)
    have hne : (z 1 : ℚ_[31]) ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
    have norm2 : ‖(2 : ℚ_[31])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.2 (by decide : Nat.Coprime 31 2)
    have hval : (62 : ℚ_[31]).valuation = 1 := by
      rw [show (62 : ℚ_[31]) = 31 * 2 by norm_num,
        Padic.valuation_mul (by norm_num) (by norm_num),
        show (31 : ℚ_[31]).valuation = 1 from Padic.valuation_p,
        valuation_of_norm_one norm2, add_zero]
    rw [Padic.valuation_mul (by norm_num) hne, valuation_of_norm_one hnorm, hval, add_zero]


theorem OMA.solution : type_of% @OMA.S_mo_354598.main := by
  have hF : Irreducible F := by
    exact irreducible_cubic 3 3 0 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hG : Irreducible G := by
    exact irreducible_cubic 2 12 48 62 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hFnorm := cubic_norm 3 0 6 (by norm_num)
  have hGnorm := cubic_norm 12 48 62 (by norm_num)
  refine ⟨⟨hF, hF.squarefree, (cubic_monic_degree (3 : ℚ) 0 6).2, ?_⟩,
    ⟨hG, hG.squarefree, (cubic_monic_degree (12 : ℚ) 48 62).2, ?_⟩⟩
  · dsimp only at hFnorm ⊢
    norm_num at hFnorm ⊢
    exact ⟨hFnorm.1, hFnorm.2, two_local⟩
  · dsimp only at hGnorm ⊢
    norm_num at hGnorm ⊢
    exact ⟨hGnorm.1, hGnorm.2, three_local⟩
