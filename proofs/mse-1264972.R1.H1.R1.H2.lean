import OMAReductions.R_mse_1264972_R1_H1_R1

-- Step mse-1264972.R1.H1.R1.H2: hypothesis H2 of reduction mse-1264972.R1.H1.R1
-- Credit: @AdamOl135

namespace MSE1264972H2

open Complex ModularForm ModularFormClass SlashInvariantForm SlashInvariantFormClass
open EisensteinSeries CongruenceSubgroup MatrixGroups IntermediateField Filter
open UpperHalfPlane hiding I
open scoped Real Topology Manifold MatrixGroups CongruenceSubgroup ArithmeticFunction.sigma
open scoped ConjAct Pointwise

/-! ### Section 1: Algebraic closure of Q in C and Newton identities -/

noncomputable abbrev Qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

lemma rat_mem_Qbar (q : ℚ) : (q : ℂ) ∈ Qbar :=
  Qbar.algebraMap_mem q

lemma nat_mem_Qbar (n : ℕ) : (n : ℂ) ∈ Qbar := by
  have h : ((n : ℚ) : ℂ) ∈ Qbar := rat_mem_Qbar (n : ℚ)
  simpa only [Rat.cast_natCast] using h

lemma int_mem_Qbar (n : ℤ) : (n : ℂ) ∈ Qbar := by
  have h : ((n : ℚ) : ℂ) ∈ Qbar := rat_mem_Qbar (n : ℚ)
  simpa only [Rat.cast_intCast] using h

lemma zpow_mem_Qbar {x : ℂ} (hx : x ∈ Qbar) (k : ℤ) : x ^ k ∈ Qbar := by
  exact zpow_mem hx k

lemma rootOfUnity_mem_Qbar (b : ℤ) (d : ℕ) (hd : 0 < d) :
    Complex.exp (2 * π * I * (b : ℂ) / (d : ℂ)) ∈ Qbar := by
  rw [mem_algebraicClosure_iff]
  refine ⟨Polynomial.X ^ d - 1, ?_, ?_⟩
  · intro h
    have hcoeff := congr_arg (fun p : Polynomial ℚ => p.coeff d) h
    simp [Polynomial.coeff_one, hd.ne'] at hcoeff
  · simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]
    rw [← Complex.exp_nat_mul]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have harg : (d : ℂ) * (2 * π * I * (b : ℂ) / (d : ℂ)) = (b : ℂ) * (2 * π * I) := by
      field_simp [hd0]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I, sub_self]

lemma sqrt_nat_mem_Qbar (m : ℕ) : ((Real.sqrt m : ℝ) : ℂ) ∈ Qbar := by
  rw [mem_algebraicClosure_iff]
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (m : ℚ), ?_, ?_⟩
  · intro h
    have hcoeff := congr_arg (fun p : Polynomial ℚ => p.coeff 2) h
    simp at hcoeff
  · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast, sub_self]

lemma isAlgebraic_of_pow_sum_mem {ι : Type*} [Fintype ι] [Nonempty ι]
    {R : Type*} [Field R] [Algebra R ℂ] (K : IntermediateField R ℂ) (x : ι → ℂ)
    (hpow : ∀ r : ℕ, 0 < r → (∑ i : ι, x i ^ r) ∈ K) (i₀ : ι) :
    IsAlgebraic K (x i₀) := by
  classical
  have hnat_mem : ∀ n : ℕ, (n : ℂ) ∈ K := fun n => by
    induction n with
    | zero => simp [K.zero_mem]
    | succ n ih => simpa using K.add_mem ih K.one_mem
  have hesymm : ∀ k : ℕ, MvPolynomial.aeval x (MvPolynomial.esymm ι ℚ k) ∈ K := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | k
      · simp [MvPolynomial.esymm_zero]
      · have hnewt := congr_arg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum ι ℚ (k + 1))
        simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at hnewt
        have hsum_mem :
            ((k + 1 : ℕ) : ℂ) * MvPolynomial.aeval x (MvPolynomial.esymm ι ℚ (k + 1)) ∈ K := by
          rw [hnewt]
          refine K.mul_mem (pow_mem (K.neg_mem K.one_mem) _) (K.sum_mem fun a ha => ?_)
          have ha_mem := Finset.mem_filter.mp ha
          have ha_eq : a.1 + a.2 = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp ha_mem.1
          have ha2_pos : 0 < a.2 := by omega
          have hpsum : MvPolynomial.aeval x (MvPolynomial.psum ι ℚ a.2) = ∑ i : ι, x i ^ a.2 := by
            simp [MvPolynomial.psum, map_sum, map_pow]
          refine K.mul_mem (K.mul_mem (pow_mem (K.neg_mem K.one_mem) _) (ih a.1 ha_mem.2)) ?_
          rw [hpsum]
          exact hpow a.2 ha2_pos
        have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hinv : (((k + 1 : ℕ) : ℂ))⁻¹ ∈ K := K.inv_mem (hnat_mem (k + 1))
        have hmul := K.mul_mem hinv hsum_mem
        rw [inv_mul_cancel_left₀ hk0] at hmul
        exact hmul
  let s : Multiset ℂ := Finset.univ.val.map x
  have hs_esymm : ∀ j : ℕ, s.esymm j ∈ K := by
    intro j
    rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm ι ℚ j x]
    exact hesymm j
  let n : ℕ := Fintype.card ι
  have hscard : Multiset.card s = n := by
    simp [s, n]
  let P : Polynomial K :=
    ∑ j ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : K) ^ j * ⟨s.esymm j, hs_esymm j⟩) * Polynomial.X ^ (n - j)
  have hPne : P ≠ 0 := by
    intro hP0
    have hcoeff : P.coeff n = 1 := by
      rw [show P = ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : K) ^ j * ⟨s.esymm j, hs_esymm j⟩) * Polynomial.X ^ (n - j) from rfl,
        Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero, one_mul, Nat.sub_zero, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, ↓reduceIte, mul_one, Subtype.ext_iff, OneMemClass.coe_one]
        rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm ι ℚ 0 x, MvPolynomial.esymm_zero, map_one]
      · intro j hj hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hlt : n ≠ n - j := by
          have hn0 : 0 < n := Fintype.card_pos
          omega
        simp [hlt]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
    rw [hP0, Polynomial.coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  have hPmap : P.map (algebraMap K ℂ) = (s.map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, hscard]
    rw [show P = ∑ j ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : K) ^ j * ⟨s.esymm j, hs_esymm j⟩) * Polynomial.X ^ (n - j) from rfl,
      Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    have hcoe : algebraMap K ℂ ((-1 : K) ^ j * ⟨s.esymm j, hs_esymm j⟩) =
        (-1 : ℂ) ^ j * s.esymm j := by
      simp [map_mul, map_pow]
    rw [hcoe, map_mul, map_pow, map_neg, map_one, mul_assoc]
  refine ⟨P, hPne, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hPmap, Polynomial.eval_multiset_prod]
  refine Multiset.prod_eq_zero ?_
  refine Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C (x i₀), ?_, by simp⟩
  exact Multiset.mem_map.mpr ⟨x i₀, Multiset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩, rfl⟩

/-! ### Section 2: q-expansions with algebraic coefficients -/

lemma qExpansion_coeff_unique_fn {h : ℝ} {f : ℍ → ℂ} {c : ℕ → ℂ} (hh : 0 < h)
    (hfanalytic : AnalyticAt ℂ (cuspFunction h f) 0)
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ => c n • Function.Periodic.qParam h τ ^ n) (f τ)) (n : ℕ) :
    c n = (qExpansion h f).coeff n := by
  have h1 : HasFPowerSeriesAt (cuspFunction h f) (FormalMultilinearSeries.ofScalars ℂ c) 0 :=
    (hasFPowerSeriesOnBall_cuspFunction hh hfanalytic hf).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction h f)
      (FormalMultilinearSeries.ofScalars ℂ fun m => (qExpansion h f).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using hfanalytic.hasFPowerSeriesAt
  simpa using congr_arg (FormalMultilinearSeries.coeff · n) (h1.eq_formalMultilinearSeries h2)

def HasQbarQExp (h : ℝ) (f : ℍ → ℂ) : Prop :=
  AnalyticAt ℂ (cuspFunction h f) 0 ∧ ∀ n : ℕ, (qExpansion h f).coeff n ∈ Qbar

lemma HasQbarQExp.add {h : ℝ} {f g : ℍ → ℂ} (hf : HasQbarQExp h f) (hg : HasQbarQExp h g) :
    HasQbarQExp h (f + g) := by
  refine ⟨?_, ?_⟩
  · rw [cuspFunction_add hf.1.continuousAt hg.1.continuousAt]
    exact hf.1.add hg.1
  · intro n
    rw [UpperHalfPlane.qExpansion_add hf.1 hg.1, map_add]
    exact Qbar.add_mem (hf.2 n) (hg.2 n)

lemma HasQbarQExp.sub {h : ℝ} {f g : ℍ → ℂ} (hf : HasQbarQExp h f) (hg : HasQbarQExp h g) :
    HasQbarQExp h (f - g) := by
  refine ⟨?_, ?_⟩
  · rw [cuspFunction_sub hf.1.continuousAt hg.1.continuousAt]
    exact hf.1.sub hg.1
  · intro n
    rw [UpperHalfPlane.qExpansion_sub hf.1 hg.1, map_sub]
    exact Qbar.sub_mem (hf.2 n) (hg.2 n)

lemma HasQbarQExp.smul {h : ℝ} {f : ℍ → ℂ} (hf : HasQbarQExp h f) {a : ℂ} (ha : a ∈ Qbar) :
    HasQbarQExp h (a • f) := by
  refine ⟨?_, ?_⟩
  · rw [cuspFunction_smul hf.1.continuousAt]
    exact analyticAt_const.mul hf.1
  · intro n
    rw [UpperHalfPlane.qExpansion_smul hf.1, PowerSeries.coeff_smul, smul_eq_mul]
    exact Qbar.mul_mem ha (hf.2 n)

lemma HasQbarQExp.mul {h : ℝ} {f g : ℍ → ℂ} (hf : HasQbarQExp h f) (hg : HasQbarQExp h g) :
    HasQbarQExp h (f * g) := by
  refine ⟨?_, ?_⟩
  · rw [cuspFunction_mul hf.1.continuousAt hg.1.continuousAt]
    exact hf.1.mul hg.1
  · intro n
    rw [UpperHalfPlane.qExpansion_mul hf.1 hg.1, PowerSeries.coeff_mul]
    exact Qbar.sum_mem fun p _ => Qbar.mul_mem (hf.2 p.1) (hg.2 p.2)

lemma HasQbarQExp.zero {h : ℝ} : HasQbarQExp h (0 : ℍ → ℂ) := by
  refine ⟨?_, ?_⟩
  · have h0 : cuspFunction h (0 : ℍ → ℂ) = 0 := by
      ext q
      by_cases hq : q = 0
      · subst hq
        simpa [cuspFunction, Function.Periodic.cuspFunction] using!
          (tendsto_const_nhds (x := (0 : ℂ)).mono_left nhdsWithin_le_nhds).limUnder_eq
      · simp [cuspFunction, Function.Periodic.cuspFunction, hq]
    rw [h0]
    exact analyticAt_const
  · intro n
    rw [UpperHalfPlane.qExpansion_zero, map_zero]
    exact Qbar.zero_mem

lemma HasQbarQExp.one {h : ℝ} : HasQbarQExp h (1 : ℍ → ℂ) := by
  refine ⟨?_, ?_⟩
  · have h1 : cuspFunction h (1 : ℍ → ℂ) = 1 := by
      ext q
      by_cases hq : q = 0
      · subst hq
        simpa [cuspFunction, Function.Periodic.cuspFunction] using!
          (tendsto_const_nhds (x := (1 : ℂ)).mono_left nhdsWithin_le_nhds).limUnder_eq
      · simp [cuspFunction, Function.Periodic.cuspFunction, hq]
    rw [h1]
    exact analyticAt_const
  · intro n
    rw [UpperHalfPlane.qExpansion_one, PowerSeries.coeff_one]
    split_ifs
    · exact Qbar.one_mem
    · exact Qbar.zero_mem

lemma HasQbarQExp.pow {h : ℝ} {f : ℍ → ℂ} (hf : HasQbarQExp h f) (r : ℕ) :
    HasQbarQExp h (f ^ r) := by
  induction r with
  | zero => simpa using HasQbarQExp.one (h := h)
  | succ r ih => rw [pow_succ]; exact ih.mul hf

lemma HasQbarQExp.sum {ι : Type*} {s : Finset ι} {h : ℝ} {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, HasQbarQExp h (F i)) : HasQbarQExp h (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasQbarQExp.zero (h := h)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma HasQbarQExp.prod {ι : Type*} {s : Finset ι} {h : ℝ} {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, HasQbarQExp h (F i)) : HasQbarQExp h (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasQbarQExp.one (h := h)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma hasQbarQExp_of_hasSum {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} (hfhol : MDiff f)
    {c : ℕ → ℂ} (hc : ∀ n, c n ∈ Qbar)
    (hsum : ∀ τ : ℍ, HasSum (fun n : ℕ => c n • Function.Periodic.qParam h τ ^ n) (f τ)) :
    HasQbarQExp h f := by
  have hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) h := by
    intro w
    by_cases hw : 0 < w.im
    · have hw' : 0 < (w + h).im := by simpa using hw
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
        UpperHalfPlane.ofComplex_apply_of_im_pos hw']
      have hq : Function.Periodic.qParam h (⟨w + h, hw'⟩ : ℍ) =
          Function.Periodic.qParam h (⟨w, hw⟩ : ℍ) := by
        simp only [Function.Periodic.qParam]
        have harg : 2 * π * I * (w + (h : ℂ)) / (h : ℂ) =
            2 * π * I * w / (h : ℂ) + 2 * π * I := by
          have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
          field_simp [hh0]
        rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have h1 := hsum ⟨w + h, hw'⟩
      have h2 := hsum ⟨w, hw⟩
      rw [hq] at h1
      exact h1.unique h2
    · have hw' : ¬ 0 < (w + h).im := by simpa using hw
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
        UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw')]
  have hbdd : IsBoundedAtImInfty f := isBoundedAtImInfty_of_hasSum_qExpansion hh hsum
  have han : AnalyticAt ℂ (cuspFunction h f) 0 := analyticAt_cuspFunction_zero hh hper hfhol hbdd
  refine ⟨han, fun n => ?_⟩
  rw [← qExpansion_coeff_unique_fn hh han hsum n]
  exact hc n

lemma hasSum_qParam_nat_of_hasSum_one {m : ℕ} (hm : 0 < m) {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ τ : ℍ, HasSum (fun n : ℕ => c n • Complex.exp (2 * π * I * τ) ^ n) (f τ))
    (τ : ℍ) :
    HasSum (fun N : ℕ => (if m ∣ N then c (N / m) else 0) •
      Function.Periodic.qParam (m : ℝ) τ ^ N) (f τ) := by
  have hqpow : Complex.exp (2 * π * I * τ) = Function.Periodic.qParam (m : ℝ) τ ^ m := by
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [Complex.ofReal_natCast]
    field_simp [hm0]
  have hinj : Function.Injective (fun n : ℕ => m * n) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hm hab
  have h2 : HasSum (fun n : ℕ => (if m ∣ m * n then c (m * n / m) else 0) •
      Function.Periodic.qParam (m : ℝ) τ ^ (m * n)) (f τ) := by
    convert hsum τ using 1
    ext n
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left n hm, hqpow, pow_mul]
  rw [← Function.Injective.hasSum_iff hinj]
  · exact h2
  · intro N hN
    have hndvd : ¬ m ∣ N := fun ⟨r, hr⟩ => hN ⟨r, hr.symm⟩
    simp [hndvd]

lemma hasQbarQExp_nat_of_hasSum_one {m : ℕ} (hm : 0 < m) {f : ℍ → ℂ} (hfhol : MDiff f)
    {c : ℕ → ℂ} (hc : ∀ n, c n ∈ Qbar)
    (hsum : ∀ τ : ℍ, HasSum (fun n : ℕ => c n • Complex.exp (2 * π * I * τ) ^ n) (f τ)) :
    HasQbarQExp (m : ℝ) f := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine hasQbarQExp_of_hasSum hmR hfhol (fun N => ?_) (hasSum_qParam_nat_of_hasSum_one hm hsum)
  split_ifs
  · exact hc _
  · exact Qbar.zero_mem

lemma qExpansion_one_coeff_mem_Qbar_of_hasQbarQExp_nat {m : ℕ} (hm : 0 < m)
    {k : ℤ} (f : ModularForm 𝒮ℒ k) (hf : HasQbarQExp (m : ℝ) (f : ℍ → ℂ)) :
    ∀ n : ℕ, (qExpansion 1 (f : ℍ → ℂ)).coeff n ∈ Qbar := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : ∀ τ : ℍ, HasSum (fun n : ℕ => (qExpansion 1 (f : ℍ → ℂ)).coeff n •
      Complex.exp (2 * π * I * τ) ^ n) (f τ) := by
    intro τ
    have := UpperHalfPlane.hasSum_qExpansion one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
      f.holo' (ModularFormClass.bdd_at_infty f) τ
    simpa [Function.Periodic.qParam] using this
  have hsum := hasSum_qParam_nat_of_hasSum_one hm h1
  intro n
  have heq := qExpansion_coeff_unique_fn hmR hf.1 hsum (m * n)
  simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left n hm] at heq
  rw [heq]
  exact hf.2 (m * n)

/-! ### Section 3: Level-1 modular forms with Qbar q-expansion are Qbar-polynomials in E4, E6 -/

lemma E4_qExpansion_coeff_mem_Qbar (n : ℕ) : (qExpansion 1 (E₄ : ℍ → ℂ)).coeff n ∈ Qbar := by
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) ⟨2, rfl⟩ n]
  split_ifs
  · exact Qbar.one_mem
  · exact Qbar.mul_mem
      (Qbar.neg_mem (Qbar.div_mem (Qbar.mul_mem (nat_mem_Qbar 2) (nat_mem_Qbar 4))
        (rat_mem_Qbar (bernoulli 4))))
      (nat_mem_Qbar (σ 3 n))

lemma E6_qExpansion_coeff_mem_Qbar (n : ℕ) : (qExpansion 1 (E₆ : ℍ → ℂ)).coeff n ∈ Qbar := by
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) ⟨3, rfl⟩ n]
  split_ifs
  · exact Qbar.one_mem
  · exact Qbar.mul_mem
      (Qbar.neg_mem (Qbar.div_mem (Qbar.mul_mem (nat_mem_Qbar 2) (nat_mem_Qbar 6))
        (rat_mem_Qbar (bernoulli 6))))
      (nat_mem_Qbar (σ 5 n))

lemma discriminant_qExpansion_coeff_mem_Qbar (n : ℕ) :
    (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff n ∈ Qbar := by
  have hE4 : HasQbarQExp 1 (E₄ : ℍ → ℂ) :=
    ⟨ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL,
      E4_qExpansion_coeff_mem_Qbar⟩
  have hE6 : HasQbarQExp 1 (E₆ : ℍ → ℂ) :=
    ⟨ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL,
      E6_qExpansion_coeff_mem_Qbar⟩
  have hD : (ModularForm.discriminant : ℍ → ℂ) =
      ((1 / 1728 : ℚ) : ℂ) • ((E₄ : ℍ → ℂ) ^ 3 - (E₆ : ℍ → ℂ) ^ 2) := by
    ext z
    simp [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z, div_eq_inv_mul]
  rw [hD]
  exact (((hE4.pow 3).sub (hE6.pow 2)).smul (rat_mem_Qbar (1 / 1728))).2 n

def weightIndices (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).filter (fun j => 6 * j ≤ k ∧ 4 ∣ (k - 6 * j))

noncomputable def evalPolyE4E6 (k : ℕ) (c : ℕ → ℂ) (w : ℍ) : ℂ :=
  ∑ j ∈ weightIndices k, c j * E₄ w ^ ((k - 6 * j) / 4) * E₆ w ^ j

lemma modularForm_eq_evalPolyE4E6 :
    ∀ k : ℕ, ∀ f : ModularForm 𝒮ℒ (k : ℤ),
      (∀ n : ℕ, (qExpansion 1 (f : ℍ → ℂ)).coeff n ∈ Qbar) →
      ∃ c : ℕ → ℂ, (∀ j, c j ∈ Qbar) ∧ (∀ w : ℍ, f w = evalPolyE4E6 k c w) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro f hcoeff
    by_cases hodd : Odd k
    · have hf0 : f = 0 := ModularForm.levelOne_odd_weight_eq_zero (by exact_mod_cast hodd) f
      refine ⟨fun _ => 0, fun _ => Qbar.zero_mem, fun w => ?_⟩
      simp [hf0, evalPolyE4E6]
    · have heven : Even k := Nat.not_odd_iff_even.mp hodd
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨c0, hc0⟩ := ModularFormClass.levelOne_weight_zero_const f
        have hc0_mem : c0 ∈ Qbar := by
          have hq0 : (qExpansion 1 (f : ℍ → ℂ)).coeff 0 = c0 := by
            have hconst : (f : ℍ → ℂ) = c0 • (1 : ℍ → ℂ) := by
              ext z; simp [hc0]
            rw [hconst, UpperHalfPlane.qExpansion_smul (HasQbarQExp.one (h := 1)).1,
              UpperHalfPlane.qExpansion_one]
            simp
          rw [← hq0]
          exact hcoeff 0
        refine ⟨fun j => if j = 0 then c0 else 0, fun j => ?_, fun w => ?_⟩
        · dsimp only; split_ifs <;> simp [hc0_mem]
        · have hw0 : weightIndices 0 = {0} := by decide
          simp [evalPolyE4E6, hw0, hc0]
      · by_cases hk2 : k = 2
        · subst hk2
          have hf0 : f = 0 :=
            rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero f
          refine ⟨fun _ => 0, fun _ => Qbar.zero_mem, fun w => ?_⟩
          simp [hf0, evalPolyE4E6]
        · have hk4 : 4 ≤ k := by
            rcases heven with ⟨r, rfl⟩
            omega
          let j0 : ℕ := if 4 ∣ k then 0 else 1
          have hj0_mem : j0 ∈ weightIndices k := by
            simp only [weightIndices, Finset.mem_filter, Finset.mem_range]
            rcases heven with ⟨r, rfl⟩
            by_cases h4 : 4 ∣ r + r
            · simp only [j0, h4, ↓reduceIte]
              omega
            · simp only [j0, h4, ↓reduceIte]
              omega
          let i0 : ℕ := (k - 6 * j0) / 4
          have h46 : (i0 : ℤ) * 4 + (j0 : ℤ) * 6 = (k : ℤ) := by
            have hmem := (Finset.mem_filter.mp hj0_mem).2
            have : 4 * i0 = k - 6 * j0 := Nat.mul_div_cancel' hmem.2
            omega
          let M : ModularForm 𝒮ℒ (k : ℤ) :=
            ModularForm.mcast h46 ((E₄.pow i0).mul (E₆.pow j0))
          have hM_apply : ∀ w : ℍ, M w = E₄ w ^ i0 * E₆ w ^ j0 := fun w => by
            change ((E₄.pow i0) w) * ((E₆.pow j0) w) = _
            simp [ModularForm.coe_pow]
          have hE4_q : HasQbarQExp 1 (E₄ : ℍ → ℂ) :=
            ⟨ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL,
              E4_qExpansion_coeff_mem_Qbar⟩
          have hE6_q : HasQbarQExp 1 (E₆ : ℍ → ℂ) :=
            ⟨ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL,
              E6_qExpansion_coeff_mem_Qbar⟩
          have hM_coe : (M : ℍ → ℂ) = (E₄ : ℍ → ℂ) ^ i0 * (E₆ : ℍ → ℂ) ^ j0 := by
            ext w; exact hM_apply w
          have hM_q : HasQbarQExp 1 (M : ℍ → ℂ) := by
            rw [hM_coe]
            exact (hE4_q.pow i0).mul (hE6_q.pow j0)
          have hM_coeff0 : (qExpansion 1 (M : ℍ → ℂ)).coeff 0 = 1 := by
            rw [hM_coe, UpperHalfPlane.qExpansion_mul (hE4_q.pow i0).1 (hE6_q.pow j0).1]
            have hpow_c0 : ∀ (g : ℍ → ℂ) (hg : AnalyticAt ℂ (cuspFunction 1 g) 0)
                (hg0 : (qExpansion 1 g).coeff 0 = 1) (r : ℕ),
                (qExpansion 1 (g ^ r)).coeff 0 = 1 := by
              intro g hg hg0 r
              induction r with
              | zero => simp [UpperHalfPlane.qExpansion_one]
              | succ r ihr =>
                have hgr : AnalyticAt ℂ (cuspFunction 1 (g ^ r)) 0 := by
                  clear ihr
                  induction r with
                  | zero => simpa using (HasQbarQExp.one (h := 1)).1
                  | succ r ih' =>
                    rw [pow_succ, cuspFunction_mul ih'.continuousAt hg.continuousAt]
                    exact ih'.mul hg
                rw [pow_succ, UpperHalfPlane.qExpansion_mul hgr hg,
                  PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
                simp [← PowerSeries.coeff_zero_eq_constantCoeff, ihr, hg0]
            rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
            simp [← PowerSeries.coeff_zero_eq_constantCoeff,
              hpow_c0 _ hE4_q.1 (E_qExpansion_coeff_zero (by decide) ⟨2, rfl⟩) i0,
              hpow_c0 _ hE6_q.1 (E_qExpansion_coeff_zero (by decide) ⟨3, rfl⟩) j0]
          let c0 : ℂ := (qExpansion 1 (f : ℍ → ℂ)).coeff 0
          have hc0_mem : c0 ∈ Qbar := hcoeff 0
          let g : ModularForm 𝒮ℒ (k : ℤ) := f - c0 • M
          have hf_q : HasQbarQExp 1 (f : ℍ → ℂ) :=
            ⟨ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL, hcoeff⟩
          have hg_coe : (g : ℍ → ℂ) = (f : ℍ → ℂ) - c0 • (M : ℍ → ℂ) := rfl
          have hg_q : HasQbarQExp 1 (g : ℍ → ℂ) := by
            rw [hg_coe]
            exact hf_q.sub (hM_q.smul hc0_mem)
          have hg0 : (qExpansion 1 (g : ℍ → ℂ)).coeff 0 = 0 := by
            rw [hg_coe, UpperHalfPlane.qExpansion_sub hf_q.1 (hM_q.smul hc0_mem).1,
              UpperHalfPlane.qExpansion_smul hM_q.1, map_sub, PowerSeries.coeff_smul,
              hM_coeff0, smul_eq_mul, mul_one, sub_self]
          by_cases hk12 : k < 12
          · have hg_zero : g = 0 := by
              have hcusp : toCuspForm g hg0 = 0 :=
                rank_zero_iff_forall_zero.mp
                  (CuspForm.rank_eq_zero_of_weight_lt_twelve (by omega)) _
              ext w
              have := congr_arg (fun x : CuspForm 𝒮ℒ (k : ℤ) => x w) hcusp
              simpa using this
            refine ⟨fun j => if j = j0 then c0 else 0, fun j => ?_, fun w => ?_⟩
            · dsimp only; split_ifs <;> simp [hc0_mem]
            · have hfw : f w = c0 * M w := by
                have := congr_arg (fun x : ModularForm 𝒮ℒ (k : ℤ) => x w) hg_zero
                simp only [g, sub_apply, smul_apply, smul_eq_mul, zero_apply, sub_eq_zero] at this
                exact this
              rw [hfw, hM_apply, evalPolyE4E6]
              rw [Finset.sum_eq_single j0]
              · simp [i0, mul_assoc]
              · intro j _ hne; simp [hne]
              · intro hnot; exact absurd hj0_mem hnot
          · have hkge12 : 12 ≤ k := not_lt.mp hk12
            let h : ModularForm 𝒮ℒ ((k - 12 : ℕ) : ℤ) :=
              ModularForm.mcast (by omega) (CuspForm.discriminantEquiv (toCuspForm g hg0))
            have hq_mul : qExpansion 1 (g : ℍ → ℂ) =
                qExpansion 1 (ModularForm.discriminant : ℍ → ℂ) * qExpansion 1 (h : ℍ → ℂ) := by
              simpa [h, ModularForm.coe_mcast] using
                ModularForm.qExpansion_eq_qExpansion_discriminant_mul g hg0
            have hh_coeff : ∀ n : ℕ, (qExpansion 1 (h : ℍ → ℂ)).coeff n ∈ Qbar := by
              intro n
              induction n using Nat.strong_induction_on with
              | h n ihn =>
                have hmul := congr_arg (fun p : PowerSeries ℂ => p.coeff (n + 1)) hq_mul
                rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmul
                have hD0 : (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff 0 = 0 := by
                  simpa using CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant
                    one_pos one_mem_strictPeriods_SL
                have hD1 : (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff 1 = 1 :=
                  discriminant_qExpansion_coeff_one
                have hsplit :
                    (∑ i ∈ Finset.range (n + 2),
                      (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff i *
                        (qExpansion 1 (h : ℍ → ℂ)).coeff (n + 1 - i)) =
                    (qExpansion 1 (h : ℍ → ℂ)).coeff n +
                      ∑ i ∈ (Finset.range (n + 2)).filter (fun i => 2 ≤ i),
                        (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff i *
                          (qExpansion 1 (h : ℍ → ℂ)).coeff (n + 1 - i) := by
                  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 2)) (fun i => 2 ≤ i)]
                  have hlt2 : (Finset.range (n + 2)).filter (fun i => ¬ 2 ≤ i) = {0, 1} := by
                    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
                      Finset.mem_singleton]; omega
                  rw [hlt2, Finset.sum_pair (by decide), hD0, zero_mul, zero_add, hD1, one_mul,
                    Nat.add_sub_cancel, add_comm]
                rw [hsplit] at hmul
                have htail_mem :
                    ∑ i ∈ (Finset.range (n + 2)).filter (fun i => 2 ≤ i),
                      (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff i *
                        (qExpansion 1 (h : ℍ → ℂ)).coeff (n + 1 - i) ∈ Qbar := by
                  refine Qbar.sum_mem fun i hi => ?_
                  have hi1 : i < n + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
                  have hi2 : 2 ≤ i := (Finset.mem_filter.mp hi).2
                  have hlt : n + 1 - i < n := by omega
                  exact Qbar.mul_mem (discriminant_qExpansion_coeff_mem_Qbar i) (ihn (n + 1 - i) hlt)
                have hres : (qExpansion 1 (h : ℍ → ℂ)).coeff n =
                    (qExpansion 1 (g : ℍ → ℂ)).coeff (n + 1) -
                      ∑ i ∈ (Finset.range (n + 2)).filter (fun i => 2 ≤ i),
                        (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff i *
                          (qExpansion 1 (h : ℍ → ℂ)).coeff (n + 1 - i) := by
                  linear_combination -hmul
                rw [hres]
                exact Qbar.sub_mem (hg_q.2 (n + 1)) htail_mem
            obtain ⟨c', hc'_mem, hh_eq⟩ := ih (k - 12) (by omega) h hh_coeff
            let c : ℕ → ℂ := fun j =>
              (if j = j0 then c0 else 0) +
              (1 / 1728 : ℂ) *
                ((if j ∈ weightIndices (k - 12) then c' j else 0) -
                 (if 2 ≤ j ∧ j - 2 ∈ weightIndices (k - 12) then c' (j - 2) else 0))
            refine ⟨c, fun j => ?_, fun w => ?_⟩
            · dsimp only [c]
              have h1728 : (1 / 1728 : ℂ) ∈ Qbar := by
                have := rat_mem_Qbar (1 / 1728)
                simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using this
              refine Qbar.add_mem (by split_ifs <;> simp [hc0_mem])
                (Qbar.mul_mem h1728
                  (Qbar.sub_mem (by split_ifs <;> simp [hc'_mem])
                    (by split_ifs <;> simp [hc'_mem])))
            · have hg_eq : g w = ((1 / 1728 : ℂ) * (E₄ w ^ 3 - E₆ w ^ 2)) * h w := by
                have h1 := ModularForm.discriminant_mul_discriminantEquiv_apply (toCuspForm g hg0) w
                have h2 : ModularForm.discriminant w * h w = g w := by
                  simpa [h, ModularForm.mcast_apply] using h1
                rw [← h2, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq w]
                ring
              have hf_eq : f w = c0 * (E₄ w ^ i0 * E₆ w ^ j0) + g w := by
                have : g w = f w - c0 * M w := rfl
                rw [hM_apply] at this
                linear_combination -this
              have hpart0 :
                  ∑ j ∈ weightIndices k,
                    (if j = j0 then c0 else 0) * E₄ w ^ ((k - 6 * j) / 4) * E₆ w ^ j =
                  c0 * (E₄ w ^ i0 * E₆ w ^ j0) := by
                rw [Finset.sum_eq_single j0]
                · simp [i0, mul_assoc]
                · intro j _ hne; simp [hne]
                · intro hnot; exact absurd hj0_mem hnot
              have hsub1 : weightIndices (k - 12) ⊆ weightIndices k := by
                intro j hj
                simp only [weightIndices, Finset.mem_filter, Finset.mem_range] at hj ⊢
                refine ⟨by omega, by omega, ?_⟩
                rcases hj.2.2 with ⟨t, ht⟩
                exact ⟨t + 3, by omega⟩
              have hpart1 :
                  ∑ j ∈ weightIndices k,
                    (if j ∈ weightIndices (k - 12) then c' j else 0) *
                      E₄ w ^ ((k - 6 * j) / 4) * E₆ w ^ j =
                  E₄ w ^ 3 * evalPolyE4E6 (k - 12) c' w := by
                rw [evalPolyE4E6, Finset.mul_sum, ← Finset.sum_subset hsub1]
                · refine Finset.sum_congr rfl fun j hj => ?_
                  simp only [hj, ↓reduceIte]
                  have hj2 := (Finset.mem_filter.mp hj).2
                  have hexp : (k - 6 * j) / 4 = (k - 12 - 6 * j) / 4 + 3 := by omega
                  rw [hexp, pow_add]
                  ring
                · intro j _ hnot; simp [hnot]
              have hpart2 :
                  ∑ j ∈ weightIndices k,
                    (if 2 ≤ j ∧ j - 2 ∈ weightIndices (k - 12) then c' (j - 2) else 0) *
                      E₄ w ^ ((k - 6 * j) / 4) * E₆ w ^ j =
                  E₆ w ^ 2 * evalPolyE4E6 (k - 12) c' w := by
                have hfilt :
                    ∑ j ∈ weightIndices k,
                      (if 2 ≤ j ∧ j - 2 ∈ weightIndices (k - 12) then c' (j - 2) else 0) *
                        E₄ w ^ ((k - 6 * j) / 4) * E₆ w ^ j =
                    ∑ j ∈ (weightIndices k).filter (fun j => 2 ≤ j ∧ j - 2 ∈ weightIndices (k - 12)),
                      c' (j - 2) * E₄ w ^ ((k - 6 * j) / 4) * E₆ w ^ j := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  split_ifs <;> simp
                rw [hfilt, evalPolyE4E6, Finset.mul_sum]
                symm
                refine Finset.sum_nbij' (fun j => j + 2) (fun j => j - 2) ?_ ?_ ?_ ?_ ?_
                · intro j hj
                  rw [Finset.mem_filter]
                  refine ⟨?_, by omega, by simpa using hj⟩
                  simp only [weightIndices, Finset.mem_filter, Finset.mem_range] at hj ⊢
                  refine ⟨by omega, by omega, ?_⟩
                  rcases hj.2.2 with ⟨t, ht⟩
                  exact ⟨t, by omega⟩
                · intro j hj
                  exact (Finset.mem_filter.mp hj).2.2
                · intro j _; omega
                · intro j hj
                  have h2 := (Finset.mem_filter.mp hj).2.1
                  omega
                · intro j _
                  rw [Nat.add_sub_cancel, show k - 6 * (j + 2) = k - 12 - 6 * j by omega, pow_add]
                  ring
              have hsum_split :
                  evalPolyE4E6 k c w =
                  (∑ j ∈ weightIndices k,
                    (if j = j0 then c0 else 0) * E₄ w ^ ((k - 6 * j) / 4) * E₆ w ^ j) +
                  (1 / 1728 : ℂ) *
                    ((∑ j ∈ weightIndices k,
                        (if j ∈ weightIndices (k - 12) then c' j else 0) *
                          E₄ w ^ ((k - 6 * j) / 4) * E₆ w ^ j) -
                     (∑ j ∈ weightIndices k,
                        (if 2 ≤ j ∧ j - 2 ∈ weightIndices (k - 12) then c' (j - 2) else 0) *
                          E₄ w ^ ((k - 6 * j) / 4) * E₆ w ^ j)) := by
                simp only [evalPolyE4E6, c]
                rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
              rw [hf_eq, hg_eq, hh_eq w, hsum_split, hpart0, hpart1, hpart2]
              ring

/-! ### Section 4: Matrices, Hermite normal form, and upper-triangular q_m-expansions -/

noncomputable def upperTriMat (a d : ℕ) (b : ℤ) (ha : 0 < a) (hd : 0 < d) : GL (Fin 2) ℝ where
  val := !![(a : ℝ), (b : ℝ); 0, (d : ℝ)]
  inv := !![((a : ℝ)⁻¹), -((b : ℝ) / ((a : ℝ) * (d : ℝ))); 0, ((d : ℝ)⁻¹)]
  val_inv := by
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> (try field_simp [ha0, hd0]; try ring)
  inv_val := by
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> (try field_simp [ha0, hd0]; try ring)

noncomputable def alphaMat (m : ℕ) (hm : 0 < m) : GL (Fin 2) ℝ :=
  upperTriMat 1 m 0 one_pos hm

lemma det_upperTriMat (a d : ℕ) (b : ℤ) (ha : 0 < a) (hd : 0 < d) :
    (upperTriMat a d b ha hd).det.val = (a : ℝ) * (d : ℝ) := by
  simp [upperTriMat, Matrix.det_fin_two]

lemma det_upperTriMat_pos (a d : ℕ) (b : ℤ) (ha : 0 < a) (hd : 0 < d) :
    0 < (upperTriMat a d b ha hd).det.val := by
  rw [det_upperTriMat]
  positivity

lemma upperTriMat_smul_coe (a d : ℕ) (b : ℤ) (ha : 0 < a) (hd : 0 < d) (z : ℍ) :
    ((upperTriMat a d b ha hd • z : ℍ) : ℂ) = ((a : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ) := by
  have hpos := det_upperTriMat_pos a d b ha hd
  rw [UpperHalfPlane.coe_smul_of_det_pos hpos]
  simp [upperTriMat, UpperHalfPlane.num, UpperHalfPlane.denom]

lemma upperTriMat_denom (a d : ℕ) (b : ℤ) (ha : 0 < a) (hd : 0 < d) (z : ℍ) :
    UpperHalfPlane.denom (upperTriMat a d b ha hd) z = (d : ℂ) := by
  simp [upperTriMat, UpperHalfPlane.denom]

lemma sigma_apply_of_det_pos {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (z : ℂ) :
    UpperHalfPlane.σ g z = z := by
  have hg' : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := hg
  simp [UpperHalfPlane.σ, hg']

lemma upperTriMat_slash_apply (k : ℤ) (a d : ℕ) (b : ℤ) (ha : 0 < a) (hd : 0 < d)
    (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] upperTriMat a d b ha hd) z =
      f (upperTriMat a d b ha hd • z) * (((a : ℝ) * (d : ℝ) : ℝ) : ℂ) ^ (k - 1) *
        (d : ℂ) ^ (-k) := by
  have hpos := det_upperTriMat_pos a d b ha hd
  rw [ModularForm.slash_apply, sigma_apply_of_det_pos hpos,
    det_upperTriMat, abs_of_pos (by positivity : (0 : ℝ) < (a : ℝ) * (d : ℝ)),
    upperTriMat_denom]

lemma exists_sl2_mul_upperTri {m : ℕ} (hm : 0 < m) (r : SL(2, ℤ)) :
    ∃ (τ : SL(2, ℤ)) (a d : ℕ) (b : ℤ) (ha : 0 < a) (hd : 0 < d),
      a * d = m ∧
      alphaMat m hm * (r : GL (Fin 2) ℝ) = (τ : GL (Fin 2) ℝ) * upperTriMat a d b ha hd := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![(1 : ℤ), 0; 0, (m : ℤ)] * r.1
  have hMdet : M.det = (m : ℤ) := by
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_fin_two, r.2]
    simp
  let x : ℤ := M 0 0
  let y : ℤ := M 1 0
  let g : ℕ := Int.gcd x y
  have hg_pos : 0 < g := by
    by_contra h
    have hg0 : g = 0 := by omega
    have hxy : x = 0 ∧ y = 0 := Int.gcd_eq_zero_iff.mp hg0
    have hdet0 : M.det = 0 := by
      rw [Matrix.det_fin_two]
      change x * M 1 1 - M 0 1 * y = 0
      simp [hxy.1, hxy.2]
    omega
  have hg_dvd_x : (g : ℤ) ∣ x := Int.gcd_dvd_left x y
  have hg_dvd_y : (g : ℤ) ∣ y := Int.gcd_dvd_right x y
  let u : ℤ := x / (g : ℤ)
  let v : ℤ := y / (g : ℤ)
  have hu : (g : ℤ) * u = x := Int.mul_ediv_cancel' hg_dvd_x
  have hv : (g : ℤ) * v = y := Int.mul_ediv_cancel' hg_dvd_y
  let p : ℤ := Int.gcdA x y
  let q : ℤ := Int.gcdB x y
  have hbez : p * u + q * v = 1 := by
    have h1 : (g : ℤ) = x * p + y * q := Int.gcd_eq_gcd_ab x y
    have h2 : (g : ℤ) * (p * u + q * v) = (g : ℤ) * 1 := by
      calc
        (g : ℤ) * (p * u + q * v) = ((g : ℤ) * u) * p + ((g : ℤ) * v) * q := by ring
        _ = x * p + y * q := by rw [hu, hv]
        _ = (g : ℤ) * 1 := by rw [← h1, mul_one]
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg_pos.ne') h2
  let τInv : SL(2, ℤ) := ⟨!![p, q; -v, u], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith⟩
  let τ : SL(2, ℤ) := τInv⁻¹
  let B : Matrix (Fin 2) (Fin 2) ℤ := τInv.1 * M
  have hB00 : B 0 0 = (g : ℤ) := by
    have h1 : (g : ℤ) = x * p + y * q := Int.gcd_eq_gcd_ab x y
    simp only [B, τInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change p * x + q * y = (g : ℤ)
    linarith
  have hB10 : B 1 0 = 0 := by
    simp only [B, τInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change -v * x + u * y = 0
    rw [← hu, ← hv]
    ring
  have hBdet : B.det = (m : ℤ) := by
    dsimp only [B]
    rw [Matrix.det_mul, τInv.2, hMdet, one_mul]
  have hgd : (g : ℤ) * B 1 1 = (m : ℤ) := by
    rw [Matrix.det_fin_two, hB00, hB10] at hBdet
    linarith
  have hB11_pos : 0 < B 1 1 := by
    nlinarith [Int.natCast_pos.mpr hm, Int.natCast_pos.mpr hg_pos]
  let d : ℕ := (B 1 1).toNat
  have hd_cast : (d : ℤ) = B 1 1 := Int.toNat_of_nonneg hB11_pos.le
  have hd_pos : 0 < d := by omega
  have hgd_nat : g * d = m := by
    have : ((g * d : ℕ) : ℤ) = (m : ℤ) := by push_cast; rw [hd_cast]; exact hgd
    exact Int.ofNat.inj this
  let b : ℤ := B 0 1
  have hB_eq : B = !![(g : ℤ), b; 0, (d : ℤ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hB00, hB10, hd_cast, b]
  have hM_eq : M = τ.1 * !![(g : ℤ), b; 0, (d : ℤ)] := by
    have h1 : τ.1 * τInv.1 = 1 := congr_arg (fun a : SL(2, ℤ) => a.1) (inv_mul_cancel τInv)
    have hmul : τ.1 * B = M := by
      dsimp only [B]
      rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [← hB_eq, hmul]
  refine ⟨τ, g, d, b, hg_pos, hd_pos, hgd_nat, ?_⟩
  ext i j
  have hij := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℤ => ((A i j : ℤ) : ℝ)) hM_eq
  fin_cases i <;> fin_cases j <;>
    simpa [M, alphaMat, upperTriMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
      dotProduct, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using hij

lemma gamma_le_SL (m : ℕ) : (CongruenceSubgroup.Gamma m : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ := by
  rintro g ⟨A, _, rfl⟩
  exact ⟨A, rfl⟩

lemma exists_conj_SL_of_mem_Gamma {m : ℕ} (hm : 0 < m) {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma m) :
    ∃ A' : SL(2, ℤ),
      alphaMat m hm * (A : GL (Fin 2) ℝ) = (A' : GL (Fin 2) ℝ) * alphaMat m hm := by
  have h01 : (A 0 1 : ZMod m) = 0 := (Gamma_mem.mp hA).2.1
  have hdvd : (m : ℤ) ∣ A 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 1) m).mp h01
  obtain ⟨b', hb'⟩ := hdvd
  let A' : SL(2, ℤ) := ⟨!![A 0 0, b'; (m : ℤ) * A 1 0, A 1 1], by
    have hdet := A.2
    rw [Matrix.det_fin_two] at hdet ⊢
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hb'] at hdet
    linarith⟩
  refine ⟨A', ?_⟩
  ext i j
  have hmat : !![(1 : ℤ), 0; 0, (m : ℤ)] * A.1 = A'.1 * !![(1 : ℤ), 0; 0, (m : ℤ)] := by
    ext i' j'
    fin_cases i' <;> fin_cases j' <;>
      simp [A', Matrix.mul_apply, Fin.sum_univ_two, hb', mul_comm]
  have hij := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℤ => ((M i j : ℤ) : ℝ)) hmat
  fin_cases i <;> fin_cases j <;>
    simpa [alphaMat, upperTriMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
      dotProduct, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using hij

lemma gamma_le_conj_SL {m : ℕ} (hm : 0 < m) :
    (CongruenceSubgroup.Gamma m : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (alphaMat m hm)⁻¹ • 𝒮ℒ := by
  rintro g ⟨A, hA, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct]
  obtain ⟨A', hA'⟩ := exists_conj_SL_of_mem_Gamma hm hA
  refine ⟨A', ?_⟩
  change (A' : GL (Fin 2) ℝ) = alphaMat m hm * (A : GL (Fin 2) ℝ) * (alphaMat m hm)⁻¹
  rw [hA', mul_assoc, mul_inv_cancel, mul_one]


lemma hasSum_qParam_slash_upperTri {m a d : ℕ} {b : ℤ} {k : ℤ}
    (hm : 0 < m) (ha : 0 < a) (hd : 0 < d) (had : a * d = m)
    {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ w : ℍ, HasSum (fun n : ℕ => c n • Complex.exp (2 * π * I * w) ^ n) (f w))
    (τ : ℍ) :
    HasSum
      (fun N : ℕ =>
        (if a * a ∣ N then
          ((((a : ℝ) * (d : ℝ) : ℝ) : ℂ) ^ (k - 1) * (d : ℂ) ^ (-k)) *
            c (N / (a * a)) * (Complex.exp (2 * π * I * (b : ℂ) / (d : ℂ))) ^ (N / (a * a))
        else 0) • Function.Periodic.qParam (m : ℝ) τ ^ N)
      ((f ∣[k] upperTriMat a d b ha hd) τ) := by
  let β := upperTriMat a d b ha hd
  let scale : ℂ := (((a : ℝ) * (d : ℝ) : ℝ) : ℂ) ^ (k - 1) * (d : ℂ) ^ (-k)
  let ζ : ℂ := Complex.exp (2 * π * I * (b : ℂ) / (d : ℂ))
  let step : ℕ := a * a
  have hstep_pos : 0 < step := Nat.mul_pos ha ha
  have hq_rel : Complex.exp (2 * π * I * (β • τ : ℍ)) =
      ζ * Function.Periodic.qParam (m : ℝ) τ ^ step := by
    rw [upperTriMat_smul_coe a d b ha hd τ]
    simp only [ζ, Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hadC : (a : ℂ) * (d : ℂ) = (m : ℂ) := by exact_mod_cast had
    simp only [step, Nat.cast_mul, Complex.ofReal_natCast]
    field_simp [hd0, hm0]
    rw [← hadC]
    ring
  have hbase := (hsum (β • τ)).mul_left scale
  have hval : scale * f (β • τ) = (f ∣[k] β) τ := by
    rw [upperTriMat_slash_apply]
    dsimp only [scale]
    ring
  rw [hval] at hbase
  have hinj : Function.Injective (fun n : ℕ => step * n) :=
    fun x y hxy => Nat.eq_of_mul_eq_mul_left hstep_pos hxy
  have hterm : ∀ n : ℕ,
      (if step ∣ step * n then scale * c (step * n / step) * ζ ^ (step * n / step) else 0) •
        Function.Periodic.qParam (m : ℝ) τ ^ (step * n) =
      scale * (c n • Complex.exp (2 * π * I * (β • τ : ℍ)) ^ n) := by
    intro n
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left n hstep_pos,
      smul_eq_mul, hq_rel, mul_pow, pow_mul]
    ring
  have h2 : HasSum
      (fun n : ℕ =>
        (if step ∣ step * n then scale * c (step * n / step) * ζ ^ (step * n / step) else 0) •
          Function.Periodic.qParam (m : ℝ) τ ^ (step * n))
      ((f ∣[k] β) τ) := by
    simpa only [hterm] using hbase
  rw [← Function.Injective.hasSum_iff hinj]
  · exact h2
  · intro N hN
    have hndvd : ¬ a * a ∣ N := fun ⟨r, hr⟩ => hN ⟨r, hr.symm⟩
    simp [hndvd]

lemma hasQbarQExp_slash_upperTri {m a d : ℕ} {b : ℤ} {k : ℤ}
    (hm : 0 < m) (ha : 0 < a) (hd : 0 < d) (had : a * d = m)
    {f : ℍ → ℂ} (hfhol : MDiff f)
    {c : ℕ → ℂ} (hc : ∀ n, c n ∈ Qbar)
    (hsum : ∀ w : ℍ, HasSum (fun n : ℕ => c n • Complex.exp (2 * π * I * w) ^ n) (f w)) :
    HasQbarQExp (m : ℝ) (f ∣[k] upperTriMat a d b ha hd) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hscale_mem : ((((a : ℝ) * (d : ℝ) : ℝ) : ℂ) ^ (k - 1) * (d : ℂ) ^ (-k)) ∈ Qbar := by
    have had_mem : (((a : ℝ) * (d : ℝ) : ℝ) : ℂ) ∈ Qbar := by
      push_cast
      exact Qbar.mul_mem (nat_mem_Qbar a) (nat_mem_Qbar d)
    exact Qbar.mul_mem (zpow_mem_Qbar had_mem (k - 1)) (zpow_mem_Qbar (nat_mem_Qbar d) (-k))
  have hζ_mem : Complex.exp (2 * π * I * (b : ℂ) / (d : ℂ)) ∈ Qbar :=
    rootOfUnity_mem_Qbar b d hd
  refine hasQbarQExp_of_hasSum hmR (hfhol.slash k (upperTriMat a d b ha hd)) (fun N => ?_)
    (hasSum_qParam_slash_upperTri hm ha hd had hsum)
  split_ifs
  · exact Qbar.mul_mem (Qbar.mul_mem hscale_mem (hc _)) (Qbar.pow_mem hζ_mem (N / (a * a)))
  · exact Qbar.zero_mem

/-! ### Section 5: F6 on Gamma(m) and algebraicity of E6(i*sqrt m) -/

noncomputable def tauOfNat (m : ℕ) (hm : 0 < m) : ℍ :=
  ⟨Complex.I * (Real.sqrt m : ℂ), by
    simpa using Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)⟩

lemma alphaMat_smul_tau (m : ℕ) (hm : 0 < m) :
    alphaMat m hm • tauOfNat m hm = ModularGroup.S • tauOfNat m hm := by
  apply UpperHalfPlane.ext
  rw [alphaMat, upperTriMat_smul_coe 1 m 0 one_pos hm, UpperHalfPlane.modular_S_smul]
  simp only [tauOfNat, UpperHalfPlane.coe_mk, Nat.cast_one, one_mul, Int.cast_zero, add_zero]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsq : ((Real.sqrt m : ℝ) : ℂ) ^ 2 = (m : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]
  have hsqrt0 : ((Real.sqrt m : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hsq
    exact hm0 hsq.symm
  field_simp [hm0, hsqrt0]
  rw [Complex.I_sq, hsq]
  ring

noncomputable def restrictModularForm {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (h : Γ₁ ≤ Γ₂) (f : ModularForm Γ₂ k) : ModularForm Γ₁ k where
  toFun := f
  slash_action_eq' g hg := f.slash_action_eq' g (h hg)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono h)

noncomputable def F6Form (m : ℕ) (hm : 0 < m) :
    ModularForm (CongruenceSubgroup.Gamma m : Subgroup (GL (Fin 2) ℝ)) 6 :=
  ((m : ℂ) ^ 2) • restrictModularForm (gamma_le_SL m) E₆ +
    restrictModularForm (gamma_le_conj_SL hm) (ModularForm.translate E₆ (alphaMat m hm))

lemma F6Form_apply (m : ℕ) (hm : 0 < m) (z : ℍ) :
    F6Form m hm z = (m : ℂ) ^ 2 * E₆ z + ((E₆ : ℍ → ℂ) ∣[(6 : ℤ)] alphaMat m hm) z :=
  rfl

lemma denom_S_tau (m : ℕ) (hm : 0 < m) :
    UpperHalfPlane.denom (ModularGroup.S : GL (Fin 2) ℝ) (tauOfNat m hm) =
      I * ((Real.sqrt m : ℝ) : ℂ) := by
  exact ModularGroup.denom_S (z := tauOfNat m hm)

lemma F6Form_tau_eq_zero (m : ℕ) (hm : 0 < m) : F6Form m hm (tauOfNat m hm) = 0 := by
  rw [F6Form_apply]
  change (m : ℂ) ^ 2 * E₆ (tauOfNat m hm) +
    ((E₆ : ℍ → ℂ) ∣[(6 : ℤ)] upperTriMat 1 m 0 one_pos hm) (tauOfNat m hm) = 0
  rw [upperTriMat_slash_apply 6 1 m 0 one_pos hm,
    show upperTriMat 1 m 0 one_pos hm = alphaMat m hm from rfl, alphaMat_smul_tau m hm]
  have hS : ((E₆ : ℍ → ℂ) ∣[(6 : ℤ)] ModularGroup.S) (tauOfNat m hm) = E₆ (tauOfNat m hm) := by
    have h := SlashInvariantFormClass.slash_action_eq (Γ := 𝒮ℒ) E₆ (ModularGroup.S : GL (Fin 2) ℝ)
      ⟨ModularGroup.S, rfl⟩
    exact congr_fun h (tauOfNat m hm)
  rw [ModularForm.SL_slash_def] at hS
  dsimp only at hS
  rw [denom_S_tau m hm] at hS
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsq : ((Real.sqrt m : ℝ) : ℂ) ^ 2 = (m : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]
  have hpow6 : (I * ((Real.sqrt m : ℝ) : ℂ)) ^ (6 : ℤ) = -((m : ℂ) ^ 3) := by
    change (I * ((Real.sqrt m : ℝ) : ℂ)) ^ (6 : ℕ) = -((m : ℂ) ^ 3)
    calc
      (I * ((Real.sqrt m : ℝ) : ℂ)) ^ 6
          = ((I ^ 2) * ((Real.sqrt m : ℝ) : ℂ) ^ 2) ^ 3 := by ring
      _ = ((-1) * (m : ℂ)) ^ 3 := by rw [Complex.I_sq, hsq]
      _ = -((m : ℂ) ^ 3) := by ring
  have hES : E₆ (ModularGroup.S • tauOfNat m hm) = -((m : ℂ) ^ 3) * E₆ (tauOfNat m hm) := by
    have hmul := congr_arg (· * (I * ((Real.sqrt m : ℝ) : ℂ)) ^ (6 : ℤ)) hS
    have hne : (I * ((Real.sqrt m : ℝ) : ℂ)) ≠ 0 := by
      intro h
      have h0 : (I * ((Real.sqrt m : ℝ) : ℂ)) ^ (6 : ℤ) = 0 := by rw [h]; simp
      rw [hpow6] at h0
      exact pow_ne_zero 3 hm0 (neg_eq_zero.mp h0)
    rw [mul_assoc, ← zpow_add₀ hne, neg_add_cancel, zpow_zero, mul_one, hpow6] at hmul
    linear_combination hmul
  rw [hES]
  have h61 : (6 : ℤ) - 1 = (5 : ℕ) := by norm_num
  have h6n : -(6 : ℤ) = -((6 : ℕ) : ℤ) := rfl
  rw [h61, zpow_natCast, h6n, zpow_neg, zpow_natCast]
  push_cast
  field_simp [hm0]
  ring

lemma E6_hasSum_cexp (w : ℍ) :
    HasSum (fun n : ℕ => (qExpansion 1 (E₆ : ℍ → ℂ)).coeff n • Complex.exp (2 * π * I * w) ^ n)
      (E₆ w) := by
  have := UpperHalfPlane.hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL)
    E₆.holo' (ModularFormClass.bdd_at_infty E₆) w
  simpa [Function.Periodic.qParam] using this

lemma F6Form_slash_hasQbarQExp (m : ℕ) (hm : 0 < m) (r : SL(2, ℤ)) :
    HasQbarQExp (m : ℝ) ((F6Form m hm : ℍ → ℂ) ∣[(6 : ℤ)] (r : GL (Fin 2) ℝ)) := by
  obtain ⟨τ, a, d, b, ha, hd, had, hmat⟩ := exists_sl2_mul_upperTri hm r
  have hfun : (F6Form m hm : ℍ → ℂ) ∣[(6 : ℤ)] (r : GL (Fin 2) ℝ) =
      ((m : ℂ) ^ 2) • (E₆ : ℍ → ℂ) + (E₆ : ℍ → ℂ) ∣[(6 : ℤ)] upperTriMat a d b ha hd := by
    have hF6 : (F6Form m hm : ℍ → ℂ) =
        ((m : ℂ) ^ 2) • (E₆ : ℍ → ℂ) + (E₆ : ℍ → ℂ) ∣[(6 : ℤ)] alphaMat m hm := rfl
    have hdetr : 0 < (r : GL (Fin 2) ℝ).det.val := by simp
    rw [hF6, SlashAction.add_slash, ModularForm.smul_slash, sigma_apply_of_det_pos hdetr,
      SlashInvariantFormClass.slash_action_eq (Γ := 𝒮ℒ) E₆ (r : GL (Fin 2) ℝ) ⟨r, rfl⟩,
      ← SlashAction.slash_mul, hmat, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq (Γ := 𝒮ℒ) E₆ (τ : GL (Fin 2) ℝ) ⟨τ, rfl⟩]
  rw [hfun]
  have h1 : HasQbarQExp (m : ℝ) (E₆ : ℍ → ℂ) :=
    hasQbarQExp_nat_of_hasSum_one hm E₆.holo' E6_qExpansion_coeff_mem_Qbar E6_hasSum_cexp
  have h2 : HasQbarQExp (m : ℝ) ((E₆ : ℍ → ℂ) ∣[(6 : ℤ)] upperTriMat a d b ha hd) :=
    hasQbarQExp_slash_upperTri hm ha hd had E₆.holo' E6_qExpansion_coeff_mem_Qbar E6_hasSum_cexp
  exact (h1.smul (Qbar.pow_mem (nat_mem_Qbar m) 2)).add h2

lemma F6Form_ne_zero (m : ℕ) (hm : 0 < m) : (F6Form m hm : ℍ → ℂ) ≠ 0 := by
  intro h0
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : HasQbarQExp (m : ℝ) (E₆ : ℍ → ℂ) :=
    hasQbarQExp_nat_of_hasSum_one hm E₆.holo' E6_qExpansion_coeff_mem_Qbar E6_hasSum_cexp
  have h1s : HasQbarQExp (m : ℝ) (((m : ℂ) ^ 2) • (E₆ : ℍ → ℂ)) :=
    h1.smul (Qbar.pow_mem (nat_mem_Qbar m) 2)
  have h2 : HasQbarQExp (m : ℝ) ((E₆ : ℍ → ℂ) ∣[(6 : ℤ)] alphaMat m hm) :=
    hasQbarQExp_slash_upperTri hm one_pos hm (one_mul m) E₆.holo'
      E6_qExpansion_coeff_mem_Qbar E6_hasSum_cexp
  have hF6 : (F6Form m hm : ℍ → ℂ) =
      ((m : ℂ) ^ 2) • (E₆ : ℍ → ℂ) + (E₆ : ℍ → ℂ) ∣[(6 : ℤ)] alphaMat m hm := rfl
  have hc1 : (qExpansion (m : ℝ) (E₆ : ℍ → ℂ)).coeff 0 = 1 := by
    have h := qExpansion_coeff_unique_fn hmR h1.1
      (hasSum_qParam_nat_of_hasSum_one hm E6_hasSum_cexp) 0
    simp only [dvd_zero, ↓reduceIte, Nat.zero_div, E_qExpansion_coeff_zero (by decide) ⟨3, rfl⟩] at h
    exact h.symm
  have hc2 : (qExpansion (m : ℝ) ((E₆ : ℍ → ℂ) ∣[(6 : ℤ)] alphaMat m hm)).coeff 0 = (m : ℂ)⁻¹ := by
    have h := qExpansion_coeff_unique_fn hmR h2.1
      (hasSum_qParam_slash_upperTri (k := 6) hm one_pos hm (one_mul m) E6_hasSum_cexp) 0
    simp only [dvd_zero, ↓reduceIte, Nat.zero_div, pow_zero, mul_one,
      E_qExpansion_coeff_zero (by decide) ⟨3, rfl⟩] at h
    rw [← h]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have h61 : (6 : ℤ) - 1 = (5 : ℕ) := by norm_num
    have h6n : -(6 : ℤ) = -((6 : ℕ) : ℤ) := rfl
    rw [h61, zpow_natCast, h6n, zpow_neg, zpow_natCast]
    push_cast
    field_simp [hm0]
  have hcoeff0 : (qExpansion (m : ℝ) (F6Form m hm : ℍ → ℂ)).coeff 0 =
      (m : ℂ) ^ 2 + (m : ℂ)⁻¹ := by
    rw [hF6, UpperHalfPlane.qExpansion_add h1s.1 h2.1,
      UpperHalfPlane.qExpansion_smul h1.1, map_add, PowerSeries.coeff_smul, hc1, hc2,
      smul_eq_mul, mul_one]
  rw [h0, UpperHalfPlane.qExpansion_zero, map_zero] at hcoeff0
  have hre := congr_arg Complex.re hcoeff0
  simp only [Complex.zero_re] at hre
  have hpos : (0 : ℝ) < ((m : ℂ) ^ 2 + (m : ℂ)⁻¹).re := by
    have hcast : (m : ℂ) ^ 2 + (m : ℂ)⁻¹ = Complex.ofReal ((m : ℝ) ^ 2 + (m : ℝ)⁻¹) := by
      simp
    rw [hcast, Complex.ofReal_re]
    positivity
  linarith

/-! ### Section 6: D2 cancellation, gForm on Gamma(m), and traces -/

lemma D2_slash_upperTri_eq {m a d : ℕ} {b : ℤ}
    (hm : 0 < m) (ha : 0 < a) (hd : 0 < d) (had : a * d = m)
    {r τ : SL(2, ℤ)}
    (hmat : alphaMat m hm * (r : GL (Fin 2) ℝ) = (τ : GL (Fin 2) ℝ) * upperTriMat a d b ha hd) :
    (D2 τ) ∣[(2 : ℤ)] upperTriMat a d b ha hd = D2 r := by
  have h10R : (m : ℝ) * (r 1 0 : ℝ) = (τ 1 0 : ℝ) * (a : ℝ) := by
    have h := congr_arg (fun g : GL (Fin 2) ℝ => g.1 1 0) hmat
    simpa [alphaMat, upperTriMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix] using h
  have h11R : (m : ℝ) * (r 1 1 : ℝ) = (τ 1 0 : ℝ) * (b : ℝ) + (τ 1 1 : ℝ) * (d : ℝ) := by
    have h := congr_arg (fun g : GL (Fin 2) ℝ => g.1 1 1) hmat
    simpa [alphaMat, upperTriMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix] using h
  have h10C : (m : ℂ) * (r 1 0 : ℂ) = (τ 1 0 : ℂ) * (a : ℂ) := by
    exact_mod_cast h10R
  have h11C : (m : ℂ) * (r 1 1 : ℂ) = (τ 1 0 : ℂ) * (b : ℂ) + (τ 1 1 : ℂ) * (d : ℂ) := by
    exact_mod_cast h11R
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hadC : (a : ℂ) * (d : ℂ) = (m : ℂ) := by exact_mod_cast had
  have hτ10 : (τ 1 0 : ℂ) = (d : ℂ) * (r 1 0 : ℂ) := by
    apply mul_right_cancel₀ ha0
    calc
      (τ 1 0 : ℂ) * (a : ℂ) = (m : ℂ) * (r 1 0 : ℂ) := h10C.symm
      _ = ((a : ℂ) * (d : ℂ)) * (r 1 0 : ℂ) := by rw [hadC]
      _ = ((d : ℂ) * (r 1 0 : ℂ)) * (a : ℂ) := by ring
  ext z
  rw [upperTriMat_slash_apply 2 a d b ha hd]
  simp only [D2]
  have hden : UpperHalfPlane.denom τ ((upperTriMat a d b ha hd • z : ℍ) : ℂ) =
      (a : ℂ) * UpperHalfPlane.denom r (z : ℂ) := by
    simp only [ModularGroup.denom_apply]
    rw [upperTriMat_smul_coe a d b ha hd z]
    field_simp [hd0]
    linear_combination -h10C * (z : ℂ) - h11C - hadC * ((r 1 0 : ℂ) * (z : ℂ) + (r 1 1 : ℂ))
  rw [hden, hτ10]
  have hden0 : UpperHalfPlane.denom r (z : ℂ) ≠ 0 := UpperHalfPlane.denom_ne_zero r z
  have h21 : (2 : ℤ) - 1 = (1 : ℕ) := by norm_num
  have h2n : -(2 : ℤ) = -((2 : ℕ) : ℤ) := rfl
  rw [h21, zpow_natCast, pow_one, h2n, zpow_neg, zpow_natCast]
  push_cast
  field_simp [ha0, hd0, hden0]

lemma E2_sub_alpha_slash_SL {m : ℕ} (hm : 0 < m) (r : SL(2, ℤ))
    {τ : SL(2, ℤ)} {a d : ℕ} {b : ℤ} (ha : 0 < a) (hd : 0 < d) (had : a * d = m)
    (hmat : alphaMat m hm * (r : GL (Fin 2) ℝ) = (τ : GL (Fin 2) ℝ) * upperTriMat a d b ha hd) :
    (E2 - E2 ∣[(2 : ℤ)] alphaMat m hm) ∣[(2 : ℤ)] (r : GL (Fin 2) ℝ) =
      E2 - E2 ∣[(2 : ℤ)] upperTriMat a d b ha hd := by
  have hdetβ : 0 < (upperTriMat a d b ha hd).det.val := det_upperTriMat_pos a d b ha hd
  have hE2r : E2 ∣[(2 : ℤ)] (r : GL (Fin 2) ℝ) = E2 - (1 / (2 * riemannZeta 2)) • D2 r :=
    E2_slash_action r
  have hE2τ : E2 ∣[(2 : ℤ)] (τ : GL (Fin 2) ℝ) = E2 - (1 / (2 * riemannZeta 2)) • D2 τ :=
    E2_slash_action τ
  have hD2 := D2_slash_upperTri_eq hm ha hd had hmat
  have h1 : (E2 - E2 ∣[(2 : ℤ)] alphaMat m hm) ∣[(2 : ℤ)] (r : GL (Fin 2) ℝ) =
      E2 ∣[(2 : ℤ)] (r : GL (Fin 2) ℝ) -
        (E2 ∣[(2 : ℤ)] (τ : GL (Fin 2) ℝ)) ∣[(2 : ℤ)] upperTriMat a d b ha hd := by
    rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, ← SlashAction.slash_mul,
      hmat, SlashAction.slash_mul, sub_eq_add_neg]
  have h2 : (E2 - (1 / (2 * riemannZeta 2)) • D2 τ) ∣[(2 : ℤ)] upperTriMat a d b ha hd =
      E2 ∣[(2 : ℤ)] upperTriMat a d b ha hd -
        (1 / (2 * riemannZeta 2)) • ((D2 τ) ∣[(2 : ℤ)] upperTriMat a d b ha hd) := by
    rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, ModularForm.smul_slash,
      sigma_apply_of_det_pos hdetβ, sub_eq_add_neg]
  rw [h1, hE2r, hE2τ, h2, hD2]
  ext z
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma E2_hasQbarQExp_nat (m : ℕ) (hm : 0 < m) : HasQbarQExp (m : ℝ) E2 := by
  have hc : ∀ n : ℕ, (if n = 0 then 1 else -24 * (σ 1 n : ℂ)) ∈ Qbar := fun n => by
    split_ifs
    · exact Qbar.one_mem
    · exact Qbar.mul_mem (Qbar.neg_mem (nat_mem_Qbar 24)) (nat_mem_Qbar _)
  exact hasQbarQExp_nat_of_hasSum_one hm E2_mdifferentiable hc (fun w => hasSum_qExpansion_E2 (z := w))

lemma E2_slash_upperTri_hasQbarQExp {m a d : ℕ} {b : ℤ}
    (hm : 0 < m) (ha : 0 < a) (hd : 0 < d) (had : a * d = m) :
    HasQbarQExp (m : ℝ) (E2 ∣[(2 : ℤ)] upperTriMat a d b ha hd) := by
  have hc : ∀ n : ℕ, (if n = 0 then 1 else -24 * (σ 1 n : ℂ)) ∈ Qbar := fun n => by
    split_ifs
    · exact Qbar.one_mem
    · exact Qbar.mul_mem (Qbar.neg_mem (nat_mem_Qbar 24)) (nat_mem_Qbar _)
  exact hasQbarQExp_slash_upperTri hm ha hd had E2_mdifferentiable hc
    (fun w => hasSum_qExpansion_E2 (z := w))

noncomputable def gForm (m : ℕ) (hm : 0 < m) :
    ModularForm (CongruenceSubgroup.Gamma m : Subgroup (GL (Fin 2) ℝ)) 2 where
  toFun := E2 - E2 ∣[(2 : ℤ)] alphaMat m hm
  slash_action_eq' := by
    rintro g ⟨A, hA, rfl⟩
    obtain ⟨A', hA'⟩ := exists_conj_SL_of_mem_Gamma hm hA
    exact E2_sub_alpha_slash_SL hm A one_pos hm (one_mul m) hA'
  holo' := E2_mdifferentiable.sub (E2_mdifferentiable.slash 2 (alphaMat m hm))
  bdd_at_cusps' := by
    intro c hc
    have : NeZero m := ⟨hm.ne'⟩
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro r _
    obtain ⟨τ, a, d, b, ha, hd, had, hmat⟩ := exists_sl2_mul_upperTri hm r
    change IsBoundedAtImInfty ((E2 - E2 ∣[(2 : ℤ)] alphaMat m hm) ∣[(2 : ℤ)] (r : GL (Fin 2) ℝ))
    rw [E2_sub_alpha_slash_SL hm r ha hd had hmat]
    have hE2bdd : IsBoundedAtImInfty E2 := isBoundedAtImInfty_E2
    have hβbdd : IsBoundedAtImInfty (E2 ∣[(2 : ℤ)] upperTriMat a d b ha hd) := by
      have hscale : IsBoundedAtImInfty (fun z : ℍ => E2 (upperTriMat a d b ha hd • z)) := by
        refine hE2bdd.comp_tendsto ?_
        rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
        have him : (fun z : ℍ => (upperTriMat a d b ha hd • z).im) =
            fun z : ℍ => ((a : ℝ) / (d : ℝ)) * z.im := by
          ext z
          have hcoe := upperTriMat_smul_coe a d b ha hd z
          have h1 : (upperTriMat a d b ha hd • z).im = (((a : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ)).im :=
            congr_arg Complex.im hcoe
          rw [h1, show ((a : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ) =
              ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((d : ℝ) : ℂ) by simp, Complex.div_ofReal_im]
          simp [Complex.add_im, Complex.mul_im]
          ring
        rw [Function.comp_def, him]
        exact (Filter.Tendsto.const_mul_atTop (div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hd))
          Filter.tendsto_id).comp Filter.tendsto_comap
      have hfun : E2 ∣[(2 : ℤ)] upperTriMat a d b ha hd =
          ((((a : ℝ) * (d : ℝ) : ℝ) : ℂ) ^ (2 - 1 : ℤ) * (d : ℂ) ^ (-(2 : ℤ))) •
            (fun z : ℍ => E2 (upperTriMat a d b ha hd • z)) := by
        ext z
        rw [upperTriMat_slash_apply 2 a d b ha hd]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hfun]
      exact hscale.const_smul_left _
    exact hE2bdd.sub hβbdd

lemma gForm_slash_hasQbarQExp (m : ℕ) (hm : 0 < m) (r : SL(2, ℤ)) :
    HasQbarQExp (m : ℝ) ((gForm m hm : ℍ → ℂ) ∣[(2 : ℤ)] (r : GL (Fin 2) ℝ)) := by
  obtain ⟨τ, a, d, b, ha, hd, had, hmat⟩ := exists_sl2_mul_upperTri hm r
  change HasQbarQExp (m : ℝ) ((E2 - E2 ∣[(2 : ℤ)] alphaMat m hm) ∣[(2 : ℤ)] (r : GL (Fin 2) ℝ))
  rw [E2_sub_alpha_slash_SL hm r ha hd had hmat]
  exact (E2_hasQbarQExp_nat m hm).sub (E2_slash_upperTri_hasQbarQExp hm ha hd had)

lemma gForm_tau_eq (m : ℕ) (hm : 0 < m) :
    gForm m hm (tauOfNat m hm) =
      2 * E2 (tauOfNat m hm) - 6 / ((π : ℂ) * ((Real.sqrt m : ℝ) : ℂ)) := by
  have hS := congr_fun (E2_slash_action ModularGroup.S) (tauOfNat m hm)
  simp only [ModularForm.SL_slash_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2_S] at hS
  rw [denom_S_tau m hm] at hS
  have hsq : ((Real.sqrt m : ℝ) : ℂ) ^ 2 = (m : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsqrt0 : ((Real.sqrt m : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hsq
    exact hm0 hsq.symm
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have halpha : (E2 ∣[(2 : ℤ)] alphaMat m hm) (tauOfNat m hm) =
      -E2 (tauOfNat m hm) + 6 / ((π : ℂ) * ((Real.sqrt m : ℝ) : ℂ)) := by
    change (E2 ∣[(2 : ℤ)] upperTriMat 1 m 0 one_pos hm) (tauOfNat m hm) = _
    rw [upperTriMat_slash_apply 2 1 m 0 one_pos hm,
      show upperTriMat 1 m 0 one_pos hm = alphaMat m hm from rfl, alphaMat_smul_tau m hm]
    have hpow2 : (I * ((Real.sqrt m : ℝ) : ℂ)) ^ (-(2 : ℤ)) = -((m : ℂ)⁻¹) := by
      rw [show -(2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
      have : (I * ((Real.sqrt m : ℝ) : ℂ)) ^ 2 = -(m : ℂ) := by
        calc
          (I * ((Real.sqrt m : ℝ) : ℂ)) ^ 2 = (I ^ 2) * ((Real.sqrt m : ℝ) : ℂ) ^ 2 := by ring
          _ = (-1) * (m : ℂ) := by rw [Complex.I_sq, hsq]
          _ = -(m : ℂ) := by ring
      rw [this, inv_neg]
    rw [hpow2] at hS
    have hzeta : riemannZeta 2 = (π : ℂ) ^ 2 / 6 := riemannZeta_two
    rw [hzeta] at hS
    have h21 : (2 : ℤ) - 1 = (1 : ℕ) := by norm_num
    have h2n : -(2 : ℤ) = -((2 : ℕ) : ℤ) := rfl
    rw [h21, zpow_natCast, pow_one, h2n, zpow_neg, zpow_natCast]
    push_cast
    have hcorr : 1 / (2 * ((π : ℂ) ^ 2 / 6)) *
        (2 * (π : ℂ) * I / (tauOfNat m hm : ℂ)) =
        6 / ((π : ℂ) * ((Real.sqrt m : ℝ) : ℂ)) := by
      simp only [tauOfNat, UpperHalfPlane.coe_mk]
      field_simp [hpi0, hsqrt0, Complex.I_ne_zero]
    rw [hcorr] at hS
    have hES : E2 (ModularGroup.S • tauOfNat m hm) * (m : ℂ)⁻¹ =
        -(E2 (tauOfNat m hm) - 6 / ((π : ℂ) * ((Real.sqrt m : ℝ) : ℂ))) := by
      linear_combination -hS
    have hmul : E2 (ModularGroup.S • tauOfNat m hm) * (1 * (m : ℂ)) * ((m : ℂ) ^ 2)⁻¹ =
        E2 (ModularGroup.S • tauOfNat m hm) * (m : ℂ)⁻¹ := by
      field_simp [hm0]
    rw [hmul, hES]
    ring
  change E2 (tauOfNat m hm) - (E2 ∣[(2 : ℤ)] alphaMat m hm) (tauOfNat m hm) = _
  rw [halpha]
  ring

lemma pow_slash_SL2 (k : ℤ) (A : SL(2, ℤ)) (f : ℍ → ℂ) (r : ℕ) :
    (f ^ r) ∣[(r : ℤ) * k] (A : GL (Fin 2) ℝ) = (f ∣[k] (A : GL (Fin 2) ℝ)) ^ r := by
  induction r with
  | zero =>
    ext z
    simp [ModularForm.slash_apply, UpperHalfPlane.σ]
  | succ r ih =>
    have hwt : ((r + 1 : ℕ) : ℤ) * k = (r : ℤ) * k + k := by push_cast; ring
    rw [hwt, pow_succ, pow_succ]
    change (f ^ r * f) ∣[(r : ℤ) * k + k] A = (f ∣[k] (A : GL (Fin 2) ℝ)) ^ r * f ∣[k] (A : GL (Fin 2) ℝ)
    rw [ModularForm.mul_slash_SL2]
    exact congr_arg (· * (f ∣[k] (A : GL (Fin 2) ℝ))) ih

/-! ### Section 7: Connecting to the target series and final theorem -/

lemma qParam_tau_eq (m : ℕ) (hm : 0 < m) :
    Complex.exp (2 * π * I * (tauOfNat m hm : ℂ)) =
      (Complex.ofReal (Real.exp (Real.pi * Real.sqrt m)))⁻¹ ^ 2 := by
  have h1 : (Complex.ofReal (Real.exp (Real.pi * Real.sqrt m)))⁻¹ ^ 2 =
      Complex.exp (2 * -((π : ℂ) * ((Real.sqrt m : ℝ) : ℂ))) := by
    rw [Complex.ofReal_exp, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    simp
  rw [h1]
  congr 1
  simp only [tauOfNat, UpperHalfPlane.coe_mk]
  calc
    2 * (π : ℂ) * I * (I * ((Real.sqrt m : ℝ) : ℂ))
        = 2 * (π : ℂ) * (I ^ 2) * ((Real.sqrt m : ℝ) : ℂ) := by ring
    _ = 2 * (π : ℂ) * (-1) * ((Real.sqrt m : ℝ) : ℂ) := by rw [Complex.I_sq]
    _ = 2 * -((π : ℂ) * ((Real.sqrt m : ℝ) : ℂ)) := by ring

lemma E2_tau_eq_target (m : ℕ) (hm : 0 < m) :
    E2 (tauOfNat m hm) =
      1 - 24 * ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        ((Complex.ofReal (Real.exp (Real.pi * Real.sqrt m)))⁻¹ ^ 2) ^ (n + 1) := by
  rw [EisensteinSeries.E2_eq_tsum_cexp, qParam_tau_eq m hm,
    tsum_pnat_eq_tsum_succ (f := fun n => (σ 1 n : ℂ) *
      ((Complex.ofReal (Real.exp (Real.pi * Real.sqrt m)))⁻¹ ^ 2) ^ n)]

lemma E4_tau_eq_target (m : ℕ) (hm : 0 < m) :
    E₄ (tauOfNat m hm) =
      1 + 240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℂ) *
        ((Complex.ofReal (Real.exp (Real.pi * Real.sqrt m)))⁻¹ ^ 2) ^ (n + 1) := by
  have h := EisensteinSeries.q_expansion_bernoulli (k := 4) (by decide) ⟨2, rfl⟩ (tauOfNat m hm)
  simp_rw [zpow_natCast] at h
  rw [show E₄ (tauOfNat m hm) = E (k := 4) (by decide) (tauOfNat m hm) from rfl, h,
    qParam_tau_eq m hm,
    tsum_pnat_eq_tsum_succ (f := fun n => (σ 3 n : ℂ) *
      ((Complex.ofReal (Real.exp (Real.pi * Real.sqrt m)))⁻¹ ^ 2) ^ n),
    show bernoulli 4 = -1 / 30 by decide +kernel]
  norm_num

lemma E6_tau_eq_target (m : ℕ) (hm : 0 < m) :
    E₆ (tauOfNat m hm) =
      1 - 504 * ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 1) : ℂ) *
        ((Complex.ofReal (Real.exp (Real.pi * Real.sqrt m)))⁻¹ ^ 2) ^ (n + 1) := by
  have h := EisensteinSeries.q_expansion_bernoulli (k := 6) (by decide) ⟨3, rfl⟩ (tauOfNat m hm)
  simp_rw [zpow_natCast] at h
  rw [show E₆ (tauOfNat m hm) = E (k := 6) (by decide) (tauOfNat m hm) from rfl, h,
    qParam_tau_eq m hm,
    tsum_pnat_eq_tsum_succ (f := fun n => (σ 5 n : ℂ) *
      ((Complex.ofReal (Real.exp (Real.pi * Real.sqrt m)))⁻¹ ^ 2) ^ n),
    show bernoulli 6 = 1 / 42 by decide +kernel]
  norm_num

lemma E4_tau_ne_zero (m : ℕ) (hm : 0 < m) : E₄ (tauOfNat m hm) ≠ 0 := by
  rw [E4_tau_eq_target m hm]
  let qR : ℝ := (Real.exp (Real.pi * Real.sqrt m))⁻¹ ^ 2
  have hqR_nonneg : 0 ≤ qR := sq_nonneg _
  have hcast :
      (1 + 240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℂ) *
        ((Complex.ofReal (Real.exp (Real.pi * Real.sqrt m)))⁻¹ ^ 2) ^ (n + 1)) =
      Complex.ofReal (1 + 240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℝ) * qR ^ (n + 1)) := by
    simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_tsum, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_inv, qR]
  rw [hcast]
  intro h0
  have hR0 : 1 + 240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℝ) * qR ^ (n + 1) = 0 :=
    Complex.ofReal_eq_zero.mp h0
  have htsum : 0 ≤ ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℝ) * qR ^ (n + 1) :=
    tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hqR_nonneg _)
  linarith

lemma mem_algebraicClosure_of_isAlgebraic {R : Type*} [Field R] [Algebra R ℂ]
    {y : ℂ} (hy : IsAlgebraic (algebraicClosure R ℂ) y) : y ∈ algebraicClosure R ℂ := by
  rw [mem_algebraicClosure_iff]
  have hAlg : Algebra.IsIntegral R (algebraicClosure R ℂ) :=
    Algebra.IsAlgebraic.isIntegral
  have hint : IsIntegral R y :=
    isIntegral_trans (R := R) (A := algebraicClosure R ℂ) (x := y) hy.isIntegral
  exact hint.isAlgebraic

lemma solve_m (m : ℕ) (hm : 0 < m) :
    let e := Complex.ofReal (Real.exp (Real.pi * Real.sqrt m))
    let q := e⁻¹ ^ 2
    let F := adjoin ℚ (Set.range (![Complex.ofReal Real.pi, e] : Fin 2 → ℂ))
    ∃ u : ℂ,
      IsAlgebraic (adjoin F {u})
        (1 - 24 * ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) * q ^ (n + 1)) ∧
      IsAlgebraic (adjoin F {u})
        (1 + 240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * q ^ (n + 1)) ∧
      IsAlgebraic (adjoin F {u})
        (1 - 504 * ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 1) : ℂ) * q ^ (n + 1)) := by
  have : NeZero m := ⟨hm.ne'⟩
  dsimp only
  let τ := tauOfNat m hm
  let u : ℂ := E₄ τ
  let e := Complex.ofReal (Real.exp (Real.pi * Real.sqrt m))
  let F := adjoin ℚ (Set.range (![Complex.ofReal Real.pi, e] : Fin 2 → ℂ))
  let E := adjoin F ({u} : Set ℂ)
  let A : IntermediateField E ℂ := algebraicClosure E ℂ
  have hQbar_le_A : ∀ x : ℂ, x ∈ Qbar → x ∈ A := by
    intro x hx
    rw [mem_algebraicClosure_iff]
    exact (mem_algebraicClosure_iff.mp hx).tower_top E
  have hu_mem_E : u ∈ E := subset_adjoin F _ (Set.mem_singleton u)
  have hu_mem_A : u ∈ A := A.algebraMap_mem ⟨u, hu_mem_E⟩
  have hpi_mem_A : (π : ℂ) ∈ A := by
    have hpiF : (π : ℂ) ∈ F := subset_adjoin ℚ _ ⟨0, rfl⟩
    have hpiE : (π : ℂ) ∈ E := E.algebraMap_mem ⟨(π : ℂ), hpiF⟩
    exact A.algebraMap_mem ⟨(π : ℂ), hpiE⟩
  -- Step A: E6(tau) is in A via N6 = norm SL F6Form
  let 𝒢 : Subgroup (GL (Fin 2) ℝ) := CongruenceSubgroup.Gamma m
  let 𝒬 := 𝒮ℒ ⧸ (𝒢.subgroupOf 𝒮ℒ)
  let : Fintype 𝒬 := Fintype.ofFinite 𝒬
  let N6_raw : ModularForm 𝒮ℒ (6 * (Nat.card 𝒬 : ℤ)) := ModularForm.norm 𝒮ℒ (F6Form m hm)
  let k6 : ℕ := 6 * Nat.card 𝒬
  let N6 : ModularForm 𝒮ℒ (k6 : ℤ) := ModularForm.mcast (by rfl) N6_raw
  have hN6_ne : N6 ≠ 0 := by
    intro h0
    exact ModularForm.norm_ne_zero 𝒮ℒ (F6Form_ne_zero m hm)
      ((ModularForm.mcast_eq_zero_iff (by rfl) rfl N6_raw).mp h0)
  have hN6_coe : (N6 : ℍ → ℂ) = ∏ q : 𝒬, fun z => quotientFunc (F6Form m hm) q z := by
    ext z
    change ModularForm.norm 𝒮ℒ (F6Form m hm) z = _
    rw [ModularForm.coe_norm]
  have hN6_tau : N6 τ = 0 := by
    have hval := congr_fun hN6_coe τ
    rw [Finset.prod_apply] at hval
    rw [hval]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟦1⟧ : 𝒬)) ?_
    simp only [SlashInvariantForm.quotientFunc_mk, OneMemClass.coe_one, inv_one,
      SlashAction.slash_one]
    exact F6Form_tau_eq_zero m hm
  have hN6_hasQ : HasQbarQExp (m : ℝ) (N6 : ℍ → ℂ) := by
    rw [hN6_coe]
    refine HasQbarQExp.prod fun q _ => ?_
    induction q using Quotient.inductionOn with
    | h hSL =>
      obtain ⟨r, hr⟩ := hSL.2
      have hfun : (fun z => quotientFunc (F6Form m hm) ⟦hSL⟧ z) =
          (F6Form m hm : ℍ → ℂ) ∣[(6 : ℤ)] ((r⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
        ext z
        simp only [quotientFunc_mk, ← hr, map_inv]
        rfl
      rw [hfun]
      exact F6Form_slash_hasQbarQExp m hm r⁻¹
  have hN6_q1 := qExpansion_one_coeff_mem_Qbar_of_hasQbarQExp_nat hm N6 hN6_hasQ
  obtain ⟨c6, hc6_mem, hN6_poly⟩ := modularForm_eq_evalPolyE4E6 k6 N6 hN6_q1
  have hE6_mem_A : E₆ τ ∈ A := by
    have hex_ne : ∃ j ∈ weightIndices k6, c6 j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hN6_ne
      ext w
      rw [hN6_poly w, evalPolyE4E6]
      exact Finset.sum_eq_zero fun j hj => by simp [hall j hj]
    obtain ⟨j₀, hj₀_mem, hj₀_ne⟩ := hex_ne
    let P6 : Polynomial A :=
      ∑ j ∈ weightIndices k6,
        Polynomial.C
          ⟨c6 j * u ^ ((k6 - 6 * j) / 4),
            A.mul_mem (hQbar_le_A _ (hc6_mem j))
              (pow_mem hu_mem_A ((k6 - 6 * j) / 4))⟩ *
          Polynomial.X ^ j
    have hP6_ne : P6 ≠ 0 := by
      intro hP0
      have hcoeff := congr_arg (fun p : Polynomial A => p.coeff j₀) hP0
      simp only [P6, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hj₀_mem, ↓reduceIte, Polynomial.coeff_zero,
        Subtype.ext_iff, ZeroMemClass.coe_zero] at hcoeff
      exact mul_ne_zero hj₀_ne (pow_ne_zero _ (E4_tau_ne_zero m hm)) hcoeff
    have hP6_eval : Polynomial.aeval (E₆ τ) P6 = 0 := by
      simp only [P6, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      change ∑ j ∈ weightIndices k6, c6 j * u ^ ((k6 - 6 * j) / 4) * E₆ τ ^ j = 0
      rw [← evalPolyE4E6, ← hN6_poly τ, hN6_tau]
    exact mem_algebraicClosure_of_isAlgebraic ⟨P6, hP6_ne, hP6_eval⟩
  -- Step B: gForm(tau) is in A via power traces trace SL (gForm^r)
  let x : 𝒬 → ℂ := fun q => quotientFunc (gForm m hm) q τ
  have hpow_mem : ∀ r : ℕ, 0 < r → (∑ q : 𝒬, x q ^ r) ∈ A := by
    intro r _
    let Tr_raw : ModularForm 𝒮ℒ ((r : ℤ) * 2) := ModularForm.trace 𝒮ℒ ((gForm m hm).pow r)
    let Tr : ModularForm 𝒮ℒ ((2 * r : ℕ) : ℤ) := ModularForm.mcast (by push_cast; ring) Tr_raw
    have hTr_coe : (Tr : ℍ → ℂ) = ∑ q : 𝒬, fun z => quotientFunc ((gForm m hm).pow r) q z := by
      ext z
      change ModularForm.trace 𝒮ℒ ((gForm m hm).pow r) z = _
      rw [ModularForm.coe_trace]
    have hTr_hasQ : HasQbarQExp (m : ℝ) (Tr : ℍ → ℂ) := by
      rw [hTr_coe]
      refine HasQbarQExp.sum fun q _ => ?_
      induction q using Quotient.inductionOn with
      | h hSL =>
        obtain ⟨s, hs⟩ := hSL.2
        have hs' : hSL.val⁻¹ = ((s⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
          rw [← hs, ← map_inv]; rfl
        have hfun : (fun z => quotientFunc ((gForm m hm).pow r) ⟦hSL⟧ z) =
            ((gForm m hm : ℍ → ℂ) ∣[(2 : ℤ)] ((s⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ)) ^ r := by
          ext z
          simp only [quotientFunc_mk, ModularForm.coe_pow, hs']
          exact congr_fun (pow_slash_SL2 2 s⁻¹ (gForm m hm : ℍ → ℂ) r) z
        rw [hfun]
        exact (gForm_slash_hasQbarQExp m hm s⁻¹).pow r
    have hTr_q1 := qExpansion_one_coeff_mem_Qbar_of_hasQbarQExp_nat hm Tr hTr_hasQ
    obtain ⟨cr, hcr_mem, hTr_poly⟩ := modularForm_eq_evalPolyE4E6 (2 * r) Tr hTr_q1
    have hsum_eq : ∑ q : 𝒬, x q ^ r = Tr τ := by
      have hval := congr_fun hTr_coe τ
      rw [Finset.sum_apply] at hval
      rw [hval]
      refine Finset.sum_congr rfl fun q _ => ?_
      induction q using Quotient.inductionOn with
      | h hSL =>
        obtain ⟨s, hs⟩ := hSL.2
        have hs' : hSL.val⁻¹ = ((s⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
          rw [← hs, ← map_inv]; rfl
        simp only [x, quotientFunc_mk, ModularForm.coe_pow, hs']
        exact (congr_fun (pow_slash_SL2 2 s⁻¹ (gForm m hm : ℍ → ℂ) r) τ).symm
    rw [hsum_eq, hTr_poly τ, evalPolyE4E6]
    exact A.sum_mem fun j _ =>
      A.mul_mem (A.mul_mem (hQbar_le_A _ (hcr_mem j)) (pow_mem hu_mem_A ((2 * r - 6 * j) / 4)))
        (pow_mem hE6_mem_A j)
  have hg_mem_A : gForm m hm τ ∈ A := by
    have : Nonempty 𝒬 := ⟨⟦1⟧⟩
    have halgA : IsAlgebraic A (x ⟦1⟧) := isAlgebraic_of_pow_sum_mem A x hpow_mem ⟦1⟧
    have hx1 : x ⟦1⟧ = gForm m hm τ := by simp [x, quotientFunc_mk]
    rw [hx1] at halgA
    exact mem_algebraicClosure_of_isAlgebraic halgA
  -- Step C: E2(tau) is in A
  have hE2_mem_A : E2 τ ∈ A := by
    have hgtau := gForm_tau_eq m hm
    have hE2eq : E2 τ = (gForm m hm τ + 6 / ((π : ℂ) * ((Real.sqrt m : ℝ) : ℂ))) / 2 := by
      linear_combination -hgtau / 2
    rw [hE2eq]
    exact A.div_mem
      (A.add_mem hg_mem_A
        (A.div_mem (hQbar_le_A _ (nat_mem_Qbar 6))
          (A.mul_mem hpi_mem_A (hQbar_le_A _ (sqrt_nat_mem_Qbar m)))))
      (hQbar_le_A _ (nat_mem_Qbar 2))
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [← E2_tau_eq_target m hm]
    exact mem_algebraicClosure_iff.mp hE2_mem_A
  · rw [← E4_tau_eq_target m hm]
    exact mem_algebraicClosure_iff.mp hu_mem_A
  · rw [← E6_tau_eq_target m hm]
    exact mem_algebraicClosure_iff.mp hE6_mem_A

end MSE1264972H2

theorem OMA.solution : OMA.R_mse_1264972_R1_H1_R1.H2 :=
  MSE1264972H2.solve_m
