import OMAReductions.R_wp_szpiro_s_conjecture_R1

-- Reduction wp-szpiro-s-conjecture.R1.H2.R1. Credit: @wanghaozong88.

/-!
Put g = gcd(|Δ|, |c₄³|), D = |Δ|/g (the reduced denominator of j),
and A = the product of the distinct prime factors of g. For a globally
minimal nonsingular integral model the checked local change to short form
shows g divides 6¹² A¹¹, including the primes 2 and 3. Also A² divides N
because no prime dividing g has multiplicative reduction. It follows that
D A¹¹ ≤ N⁶ implies |Δ| ≤ 6¹² N⁶. This covers integral j (D=1) and even
every D ≤ A. The remaining hypotheses concern larger denominators, with
and without a common prime in the part of Δ cancelled in j.
-/

namespace SzpiroLocal

open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum WithZero Multiplicative

theorem exists_scaled_short {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (q : K) (hq : q ≠ 0) :
    ∃ C : VariableChange K, (C.u : K) = q / 6 ∧ C • W =
      ⟨0, 0, 0, -27 * W.c₄ / q^4, -54 * W.c₆ / q^6⟩ := by
  let r := -W.b₂ / 12
  let C : VariableChange K :=
    ⟨Units.mk0 (q/6) (div_ne_zero hq (by norm_num)), r,
      -W.a₁/2, -(W.a₃ + r * W.a₁)/2⟩
  refine ⟨C, rfl, ?_⟩
  ext <;> simp only [variableChange_def, C, r, c₄, c₆, b₂, b₄, b₆,
    Units.val_inv_eq_inv_val, Units.val_mk0] <;> field_simp <;> ring

theorem short_discriminant (W : WeierstrassCurve ℤ) :
    (⟨0, 0, 0, -27 * W.c₄, -54 * W.c₆⟩ : WeierstrassCurve ℤ).Δ = 6^12 * W.Δ := by
  calc
    _ = 1259712 * (W.c₄ ^ 3 - W.c₆ ^ 2) := by
      dsimp only [Δ, b₂, b₄, b₆, b₈]
      ring
    _ = _ := by rw [← W.c_relation]; ring

theorem le_valuation_scale_of_minimal
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsMinimal R W] (hΔ : W.Δ ≠ 0)
    (C : VariableChange K) [IsIntegral R (C • W)] :
    1 ≤ valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) := by
  by_contra! h
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hu : 0 < v (C.u : K) := v.pos_iff.mpr C.u.ne_zero
  have hd : 0 < v W.Δ := v.pos_iff.mpr hΔ
  have hs : W.valuation_Δ_aux R < (C • W).valuation_Δ_aux R := by
    change ((W.valuation_Δ_aux R : ℤᵐ⁰) < ((C • W).valuation_Δ_aux R : ℤᵐ⁰))
    rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
      variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
    exact lt_mul_of_one_lt_left hd (one_lt_pow₀ ((one_lt_inv₀ hu).mpr h) (by decide))
  have hmax := (IsMinimal.val_Δ_maximal (R := R) (W := W)).2
    (show IsIntegral R (C • W) from inferInstance)
  exact (not_le_of_gt hs) (by simpa using hmax (by simpa using hs.le))

theorem valuation_scale_lt_one (p : ℕ) [hp : Fact p.Prime] :
    valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
      ((p : ℚ_[p]) ^ (1 + padicValNat p 6) / 6) < 1 := by
  let z : ℚ_[p] := (p : ℚ_[p]) ^ (1 + padicValNat p 6) / 6
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hz : z ≠ 0 := div_ne_zero (pow_ne_zero _ hp0) (by norm_num)
  have hv : z.valuation = 1 := by
    simp [z, div_eq_mul_inv, Padic.valuation_mul, hp0]
  have hn : ‖z‖ < 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation hz, hv, zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  let t : ℤ_[p] := ⟨z, hn.le⟩
  change valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
    (algebraMap ℤ_[p] ℚ_[p] t) < 1
  rw [valuation_lt_one_iff_mem]
  change t ∈ IsLocalRing.maximalIdeal ℤ_[p]
  rw [IsLocalRing.mem_maximalIdeal]
  exact PadicInt.not_isUnit_iff.mpr hn

theorem not_dvd_invariants_of_minimal (W : WeierstrassCurve ℤ)
    (p : ℕ) [hp : Fact p.Prime]
    [hmin : IsMinimal ℤ_[p] (W.map (algebraMap ℤ ℚ_[p]))] (hΔ : W.Δ ≠ 0) :
    ¬ ((p : ℤ) ^ (4 + 4 * padicValNat p 6) ∣ W.c₄ ∧
       (p : ℤ) ^ (6 + 6 * padicValNat p 6) ∣ W.c₆) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  let q : ℚ_[p] := (p : ℚ_[p]) ^ (1 + padicValNat p 6)
  have hq : q ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have ha' : (W.c₄ : ℚ_[p]) = q^4 * (a : ℚ_[p]) := by
    dsimp [q]
    rw [← pow_mul, show (1 + padicValNat p 6) * 4 = 4 + 4 * padicValNat p 6 by omega]
    exact_mod_cast ha
  have hb' : (W.c₆ : ℚ_[p]) = q^6 * (b : ℚ_[p]) := by
    dsimp [q]
    rw [← pow_mul, show (1 + padicValNat p 6) * 6 = 6 + 6 * padicValNat p 6 by omega]
    exact_mod_cast hb
  let E := W.map (algebraMap ℤ ℚ_[p])
  obtain ⟨C, hu, he⟩ := exists_scaled_short E q hq
  have he' : C • E = ⟨0, 0, 0, -27 * (a : ℚ_[p]), -54 * (b : ℚ_[p])⟩ := by
    rw [he]
    congr 1 <;> simp [E, ha', hb'] <;> field_simp
  let _ : IsIntegral ℤ_[p] (C • E) := by
    rw [he']
    apply isIntegral_of_exists_lift
    · exact ⟨0, map_zero _⟩
    · exact ⟨0, map_zero _⟩
    · exact ⟨0, map_zero _⟩
    · exact ⟨((-27 * a : ℤ) : ℤ_[p]), by rw [map_intCast]; push_cast; rfl⟩
    · exact ⟨((-54 * b : ℤ) : ℤ_[p]), by rw [map_intCast]; push_cast; rfl⟩
  have hΔ' : E.Δ ≠ 0 := by simpa [E] using hΔ
  have hl := le_valuation_scale_of_minimal (R := ℤ_[p]) E hΔ' C
  rw [hu] at hl
  exact (not_le_of_gt (valuation_scale_lt_one p)) hl

end SzpiroLocal

namespace SzpiroLocal

open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

theorem not_hasMultiplicativeReduction_of_dvd_c₄ (W : WeierstrassCurve ℤ)
    (p : ℕ) [Fact p.Prime] (h : (p : ℤ) ∣ W.c₄) :
    ¬ (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] := by
  intro hm
  apply (ne_of_lt _ ) hm.multiplicativeReduction
  rw [map_c₄]
  change valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
    (algebraMap ℤ_[p] ℚ_[p] (W.c₄ : ℤ_[p])) < 1
  rw [valuation_lt_one_iff_mem]
  change (W.c₄ : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]
  rw [IsLocalRing.mem_maximalIdeal]
  exact PadicInt.not_isUnit_iff.mpr (PadicInt.norm_intCast_lt_one_iff.mpr h)

end SzpiroLocal

namespace SzpiroLocal

open Classical in
theorem additive_radical_sq_dvd_conductor (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    (∏ p ∈ (Nat.gcd W.Δ.natAbs (W.c₄ ^ 3).natAbs).primeFactors, p) ^ 2 ∣
      ∏ p ∈ W.Δ.natAbs.primeFactors, if h : p.Prime then
        (haveI := Fact.mk h
         if (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] then p else p ^ 2)
      else 1 := by
  classical
  let g := Nat.gcd W.Δ.natAbs (W.c₄ ^ 3).natAbs
  have hs : g.primeFactors ⊆ W.Δ.natAbs.primeFactors :=
    Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) (Int.natAbs_ne_zero.mpr hΔ)
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hs)
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hp'⟩
  have hc : p ∣ (W.c₄ ^ 3).natAbs :=
    (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right _ _)
  rw [Int.natAbs_pow] at hc
  have hc' : (p : ℤ) ∣ W.c₄ := Int.natCast_dvd.mpr (hp'.dvd_of_dvd_pow hc)
  simp only [dif_pos hp', if_neg (not_hasMultiplicativeReduction_of_dvd_c₄ W p hc'),
    dvd_refl]

end SzpiroLocal

namespace SzpiroGcd

/-- High divisibility of the common part of the numerator and denominator of j forces
simultaneous fourth- and sixth-power divisibilities in the integral invariants. -/
lemma extract_invariants (W : WeierstrassCurve ℤ) (p m : ℕ)
    (hg : p ^ (12 * m) ∣ Nat.gcd W.Δ.natAbs (W.c₄ ^ 3).natAbs) :
    (p : ℤ) ^ (4 * m) ∣ W.c₄ ∧ (p : ℤ) ^ (6 * m) ∣ W.c₆ := by
  have hd : (p : ℤ) ^ (12 * m) ∣ W.Δ := by
    simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
      using hg.trans (Nat.gcd_dvd_left _ _)
  have hc : (p : ℤ) ^ (12 * m) ∣ W.c₄ ^ 3 := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
    exact hg.trans (Nat.gcd_dvd_right _ _)
  have hb : (p : ℤ) ^ (12 * m) ∣ W.c₆ ^ 2 := by
    rw [show W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ by linarith [W.c_relation]]
    exact dvd_sub hc (dvd_mul_of_dvd_right hd _)
  constructor
  · apply (Int.pow_dvd_pow_iff (n := 3) (by decide)).mp
    rwa [← pow_mul, show (4 * m) * 3 = 12 * m by omega]
  · apply (Int.pow_dvd_pow_iff (n := 2) (by decide)).mp
    rwa [← pow_mul, show (6 * m) * 2 = 12 * m by omega]

lemma gcd_exponent_bound (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (p : ℕ) (hp : p.Prime)
    (hmin : ¬ ((p : ℤ) ^ (4 + 4 * padicValNat p 6) ∣ W.c₄ ∧
                (p : ℤ) ^ (6 + 6 * padicValNat p 6) ∣ W.c₆)) :
    (Nat.gcd W.Δ.natAbs (W.c₄ ^ 3).natAbs).factorization p ≤
      11 + 12 * padicValNat p 6 := by
  by_contra! hn
  have hne : Nat.gcd W.Δ.natAbs (W.c₄ ^ 3).natAbs ≠ 0 :=
    Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hΔ))
  have hdiv := (hp.pow_dvd_iff_le_factorization hne).mpr
    (show 12 * (1 + padicValNat p 6) ≤ _ by omega)
  simpa only [Nat.mul_add, Nat.mul_one] using hmin (by
    simpa only [Nat.mul_add, Nat.mul_one] using (extract_invariants W p _ hdiv))


/-- A numerical consequence of all local bounds, including the two wild primes. -/
lemma gcd_dvd_radical_bound (g : ℕ) (hg : g ≠ 0)
    (hlocal : ∀ p : ℕ, p.Prime → g.factorization p ≤ 11 + 12 * padicValNat p 6) :
    g ∣ 6 ^ 12 * (∏ p ∈ g.primeFactors, p) ^ 11 := by
  let A : ℕ := ∏ p ∈ g.primeFactors, p
  have hA : A ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  change g ∣ 6 ^ 12 * A ^ 11
  apply (Nat.factorization_prime_le_iff_dvd hg (mul_ne_zero (by decide) (pow_ne_zero _ hA))).mp
  intro p hp
  by_cases hpg : p ∣ g
  · have hmem : p ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpg, hg⟩
    have hpa : p ∣ A := Finset.dvd_prod_of_mem _ hmem
    have hap := hp.factorization_pos_of_dvd hA hpa
    have hl := hlocal p hp
    rw [← Nat.factorization_def 6 hp] at hl
    rw [Nat.factorization_mul (by decide) (pow_ne_zero _ hA), Nat.factorization_pow,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
    simp only [smul_eq_mul]
    omega
  · simp [Nat.factorization_eq_zero_of_not_dvd hpg]

end SzpiroGcd

namespace OMA.R_wp_szpiro_s_conjecture_R1_H2_R1

/-- The large denominator shares no prime with the cancelled discriminant factor. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ,
    W.Δ ≠ 0 → 128 ≤ W.Δ.natAbs → 2 ≤ OMA.S_wp_szpiro_s_conjecture.N W →
    (∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) →
    (¬ ∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
      ((W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] →
        W.Δ.natAbs.factorization p ≤ 6) ∧
      (¬ (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] →
        W.Δ.natAbs.factorization p ≤ 12)) →
    (¬ ∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
      (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p]) →
    let g := Nat.gcd W.Δ.natAbs (W.c₄ ^ 3).natAbs
    let D := W.Δ.natAbs / g
    let A := ∏ p ∈ g.primeFactors, p
    A < D → (OMA.S_wp_szpiro_s_conjecture.N W) ^ 6 < D * A ^ 11 → 
    D.Coprime g →
    (W.Δ.natAbs : ℝ) ≤ C * (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) ^ (6 + ε)

/-- The large denominator and the cancelled discriminant factor have a common prime. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ,
    W.Δ ≠ 0 → 128 ≤ W.Δ.natAbs → 2 ≤ OMA.S_wp_szpiro_s_conjecture.N W →
    (∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) →
    (¬ ∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
      ((W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] →
        W.Δ.natAbs.factorization p ≤ 6) ∧
      (¬ (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] →
        W.Δ.natAbs.factorization p ≤ 12)) →
    (¬ ∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
      (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p]) →
    let g := Nat.gcd W.Δ.natAbs (W.c₄ ^ 3).natAbs
    let D := W.Δ.natAbs / g
    let A := ∏ p ∈ g.primeFactors, p
    A < D → (OMA.S_wp_szpiro_s_conjecture.N W) ^ 6 < D * A ^ 11 → 
    (∃ p : ℕ, p.Prime ∧ p ∣ D ∧ p ∣ g) →
    (W.Δ.natAbs : ℝ) ≤ C * (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) ^ (6 + ε)

theorem main : H1 → H2 → OMA.R_wp_szpiro_s_conjecture_R1.H2 := by
  intro h1 h2 ε hε
  obtain ⟨C₁, hC₁, h₁⟩ := h1 ε hε
  obtain ⟨C₂, hC₂, h₂⟩ := h2 ε hε
  let C : ℝ := max (6 ^ 12) (max C₁ C₂)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 6 ^ 12) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro W hΔ h128 hN hmin hlarge hadd
  let N := OMA.S_wp_szpiro_s_conjecture.N W
  let g := Nat.gcd W.Δ.natAbs (W.c₄ ^ 3).natAbs
  let D := W.Δ.natAbs / g
  let A := ∏ p ∈ g.primeFactors, p
  change (W.Δ.natAbs : ℝ) ≤ C * (N : ℝ) ^ (6 + ε)
  have hexp : 0 ≤ (N : ℝ) ^ (6 + ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hΔ)
  have hA : 0 < A := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hNpos : 0 < N := by change 0 < OMA.S_wp_szpiro_s_conjecture.N W; omega
  have hAsq : A ^ 2 ≤ N := Nat.le_of_dvd hNpos (SzpiroLocal.additive_radical_sq_dvd_conductor W hΔ)
  by_cases hs : N ^ 6 < D * A ^ 11
  · have hAD : A < D := by
      by_contra! h
      have ha12 : A ^ 12 ≤ N ^ 6 := by
        simpa only [← pow_mul] using Nat.pow_le_pow_left hAsq 6
      have h' : D * A ^ 11 ≤ A ^ 12 := by
        calc
          D * A ^ 11 ≤ A * A ^ 11 := Nat.mul_le_mul_right (A ^ 11) h
          _ = A ^ 12 := (pow_succ' A 11).symm
      omega
    by_cases hc : D.Coprime g
    · exact (h₁ W hΔ h128 hN hmin hlarge hadd hAD hs hc).trans
        (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_right _ _)) hexp)
    · exact (h₂ W hΔ h128 hN hmin hlarge hadd hAD hs (Nat.Prime.not_coprime_iff_dvd.mp hc)).trans
        (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_right _ _)) hexp)
  · have hlocal : ∀ p : ℕ, p.Prime → g.factorization p ≤ 11 + 12 * padicValNat p 6 := by
      intro p hp
      let _ : Fact p.Prime := ⟨hp⟩
      let _ : (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p] := hmin p
      exact SzpiroGcd.gcd_exponent_bound W hΔ p hp (SzpiroLocal.not_dvd_invariants_of_minimal W p hΔ)
    have hgA : g ≤ 6 ^ 12 * A ^ 11 := Nat.le_of_dvd (by positivity)
      (SzpiroGcd.gcd_dvd_radical_bound g hg.ne' hlocal)
    have hD : D * g = W.Δ.natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hnat : W.Δ.natAbs ≤ 6 ^ 12 * N ^ 6 := by
      calc
        W.Δ.natAbs = D * g := hD.symm
        _ ≤ D * (6 ^ 12 * A ^ 11) := Nat.mul_le_mul_left _ hgA
        _ = 6 ^ 12 * (D * A ^ 11) := by ac_rfl
        _ ≤ 6 ^ 12 * N ^ 6 := Nat.mul_le_mul_left _ (Nat.le_of_not_gt hs)
    have hreal : (W.Δ.natAbs : ℝ) ≤ (6 : ℝ) ^ 12 * (N : ℝ) ^ (6 : ℕ) := by exact_mod_cast hnat
    have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hpow : (N : ℝ) ^ (6 : ℕ) ≤ (N : ℝ) ^ (6 + ε) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hN1
      norm_num
      linarith
    exact hreal.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp))

end OMA.R_wp_szpiro_s_conjecture_R1_H2_R1
