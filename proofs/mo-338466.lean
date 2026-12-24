import OMAStatements.S_mo_338466

namespace OMA.P_mo_338466

open Filter Topology MvPowerSeries OMA.S_mo_338466
open scoped IntermediateField

section PadicGap

lemma completeSpace_of_padic (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    CompleteSpace K :=
  FiniteDimensional.complete ℚ_[p] K

noncomputable def piK (p : ℕ) [Fact p.Prime] (K : Type)
    [NormedField K] [NormedAlgebra ℚ_[p] K] : K :=
  algebraMap ℚ_[p] K (p : ℚ_[p])

lemma norm_algebraMap_padic (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (x : ℚ_[p]) : ‖algebraMap ℚ_[p] K x‖ = ‖x‖ := by
  have : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p], spectralNorm_extends]

lemma norm_piK (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    ‖piK p K‖ = (p : ℝ)⁻¹ := by
  rw [piK, norm_algebraMap_padic, Padic.norm_p]

lemma piK_ne_zero (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    piK p K ≠ 0 := by
  intro h
  have h1 := norm_piK p K
  rw [h, norm_zero] at h1
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact (inv_pos.mpr hp).ne h1

lemma norm_piK_pos (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    0 < ‖piK p K‖ := by
  rw [norm_piK]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)

lemma norm_piK_lt_one (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    ‖piK p K‖ < 1 := by
  rw [norm_piK]
  have hp : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  exact inv_lt_one_of_one_lt₀ hp

noncomputable def gapConst (p : ℕ) [Fact p.Prime] (K : Type)
    [NormedField K] [NormedAlgebra ℚ_[p] K] : ℝ :=
  (p : ℝ) ^ (-(1 / (Module.finrank ℚ_[p] K : ℝ)))

lemma gapConst_pos (p : ℕ) [Fact p.Prime] (K : Type)
    [NormedField K] [NormedAlgebra ℚ_[p] K] : 0 < gapConst p K := by
  unfold gapConst
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

lemma gapConst_lt_one (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    gapConst p K < 1 := by
  unfold gapConst
  have hp : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hd : (0 : ℝ) < (Module.finrank ℚ_[p] K : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  have hneg : -(1 / (Module.finrank ℚ_[p] K : ℝ)) < 0 := by
    have : 0 < 1 / (Module.finrank ℚ_[p] K : ℝ) := one_div_pos.mpr hd
    linarith
  exact Real.rpow_lt_one_of_one_lt_of_neg hp hneg

lemma norm_le_gapConst_of_lt_one (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {x : K} (hx : ‖x‖ < 1) : ‖x‖ ≤ gapConst p K := by
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero]; exact (gapConst_pos p K).le
  have : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K
  have hnorm : ‖x‖ =
      ‖(minpoly ℚ_[p] x).coeff 0‖ ^ (1 / ((minpoly ℚ_[p] x).natDegree : ℝ)) := by
    rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p],
      spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow]
  have hint : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have hdeg_pos : 0 < (minpoly ℚ_[p] x).natDegree := minpoly.natDegree_pos hint
  have hdeg_le : (minpoly ℚ_[p] x).natDegree ≤ Module.finrank ℚ_[p] K := by
    have h1 := IntermediateField.adjoin.finrank hint
    have h2 : Module.finrank ℚ_[p] (ℚ_[p]⟮x⟯ : IntermediateField ℚ_[p] K) ≤
        Module.finrank ℚ_[p] K := Submodule.finrank_le (ℚ_[p]⟮x⟯).toSubmodule
    omega
  set c0 : ℚ_[p] := (minpoly ℚ_[p] x).coeff 0
  have hc0_ne : c0 ≠ 0 := by
    intro h0
    have hX : Polynomial.X ∣ minpoly ℚ_[p] x := Polynomial.X_dvd_iff.mpr h0
    have hirr : Irreducible (minpoly ℚ_[p] x) := minpoly.irreducible hint
    rcases hX with ⟨q, hq⟩
    rcases hirr.isUnit_or_isUnit hq with hU | hU
    · exact Polynomial.not_isUnit_X hU
    · have hroot : Polynomial.aeval x (minpoly ℚ_[p] x) = 0 := minpoly.aeval ℚ_[p] x
      rw [hq, map_mul, Polynomial.aeval_X] at hroot
      have hq0 : Polynomial.aeval x q ≠ 0 := by
        obtain ⟨u, hu⟩ := hU
        have h1 :
            Polynomial.aeval x (q * ((u⁻¹ : (Polynomial ℚ_[p])ˣ) : Polynomial ℚ_[p])) = 1 := by
          rw [← hu, Units.mul_inv, map_one]
        rw [map_mul] at h1
        exact left_ne_zero_of_mul_eq_one h1
      exact hx0 ((mul_eq_zero.mp hroot).resolve_right hq0)
  have hc0_lt_one : ‖c0‖ < 1 := by
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ ‖c0‖ ^ (1 / ((minpoly ℚ_[p] x).natDegree : ℝ)) :=
      Real.one_le_rpow hge (by positivity)
    linarith [hnorm]
  have hval : ‖c0‖ = (p : ℝ) ^ (-c0.valuation) := Padic.norm_eq_zpow_neg_valuation hc0_ne
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hv_pos : (0 : ℤ) < c0.valuation := by
    by_contra hle
    push Not at hle
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (-c0.valuation) :=
      one_le_zpow₀ hp1.le (by omega)
    linarith [hval, hc0_lt_one]
  have hc0_le : ‖c0‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    rw [hval]
    exact zpow_le_zpow_right₀ hp1.le (by omega)
  have hm_pos : (0 : ℝ) < ((minpoly ℚ_[p] x).natDegree : ℝ) := Nat.cast_pos.mpr hdeg_pos
  rw [hnorm]
  calc ‖c0‖ ^ (1 / ((minpoly ℚ_[p] x).natDegree : ℝ))
      ≤ ((p : ℝ) ^ (-1 : ℤ)) ^ (1 / ((minpoly ℚ_[p] x).natDegree : ℝ)) := by
        exact Real.rpow_le_rpow (norm_nonneg c0) hc0_le (by positivity)
    _ = (p : ℝ) ^ (-(1 / ((minpoly ℚ_[p] x).natDegree : ℝ))) := by
        rw [show ((p : ℝ) ^ (-1 : ℤ)) = (p : ℝ) ^ (-1 : ℝ) from by norm_cast,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p)]
        ring_nf
    _ ≤ (p : ℝ) ^ (-(1 / (Module.finrank ℚ_[p] K : ℝ))) := by
        apply Real.rpow_le_rpow_of_exponent_le hp1.le
        have hle' : ((minpoly ℚ_[p] x).natDegree : ℝ) ≤ (Module.finrank ℚ_[p] K : ℝ) :=
          Nat.cast_le.mpr hdeg_le
        have := one_div_le_one_div_of_le hm_pos hle'
        linarith

end PadicGap

section TateBasics

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

abbrev TN (K : Type) [NormedField K] [IsUltrametricDist K] (n : ℕ) := TateAlgebra K n

noncomputable instance instCommRingTN {n : ℕ} : CommRing (TN K n) := Subalgebra.toCommRing _

lemma mem_tate_iff {n : ℕ} (f : MvPowerSeries (Fin n) K) :
    f ∈ TateAlgebra K n ↔ Tendsto (fun t : Fin n →₀ ℕ => ‖coeff t f‖) cofinite (𝓝 0) := by
  change MvPowerSeries.IsRestricted (fun _ : Fin n => (1 : ℝ)) f ↔ _
  simp [MvPowerSeries.IsRestricted, Finsupp.prod]

lemma tendsto_coeff_tate {n : ℕ} (f : TN K n) :
    Tendsto (fun t : Fin n →₀ ℕ => ‖coeff t f.1‖) cofinite (𝓝 0) :=
  (mem_tate_iff f.1).mp f.2

lemma finite_norm_ge {n : ℕ} (f : TN K n) {r : ℝ} (hr : 0 < r) :
    { t : Fin n →₀ ℕ | r ≤ ‖coeff t f.1‖ }.Finite := by
  have h := (tendsto_coeff_tate f).eventually (gt_mem_nhds hr)
  rw [Filter.eventually_cofinite] at h
  refine h.subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq, not_lt] at ht ⊢
  exact ht

noncomputable def gnorm {n : ℕ} (f : TN K n) : ℝ :=
  MvPowerSeries.gaussNorm norm (fun _ : Fin n => (1 : ℝ)) f.1

lemma gnorm_eq_iSup {n : ℕ} (f : TN K n) :
    gnorm f = ⨆ t : Fin n →₀ ℕ, ‖coeff t f.1‖ := by
  simp [gnorm, MvPowerSeries.gaussNorm, Finsupp.prod]

lemma hasGaussNorm_tate {n : ℕ} (f : TN K n) :
    HasGaussNorm norm (fun _ : Fin n => (1 : ℝ)) f.1 := by
  have hfin := finite_norm_ge f one_pos
  have hbdd : BddAbove ((fun t : Fin n →₀ ℕ => ‖coeff t f.1‖) '' { t | 1 ≤ ‖coeff t f.1‖ }) :=
    (hfin.image _).bddAbove
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨max M 1, ?_⟩
  rintro _ ⟨t, rfl⟩
  simp only [Finsupp.prod, one_pow, Finset.prod_const_one, mul_one]
  by_cases ht : 1 ≤ ‖coeff t f.1‖
  · exact (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  · exact (le_of_not_ge ht).trans (le_max_right _ _)

lemma gnorm_nonneg {n : ℕ} (f : TN K n) : 0 ≤ gnorm f :=
  gaussNorm_nonneg norm (fun _ => 1) f.1 norm_nonneg

lemma norm_coeff_le_gnorm {n : ℕ} (f : TN K n) (t : Fin n →₀ ℕ) :
    ‖coeff t f.1‖ ≤ gnorm f := by
  have h := le_gaussNorm norm (fun _ => 1) f.1 (hasGaussNorm_tate f) t
  simpa [gnorm, Finsupp.prod] using h

lemma gnorm_le_iff {n : ℕ} (f : TN K n) {M : ℝ} (_hM : 0 ≤ M) :
    gnorm f ≤ M ↔ ∀ t, ‖coeff t f.1‖ ≤ M := by
  constructor
  · intro h t; exact (norm_coeff_le_gnorm f t).trans h
  · intro h
    rw [gnorm_eq_iSup]
    exact ciSup_le h

lemma gnorm_zero {n : ℕ} : gnorm (0 : TN K n) = 0 :=
  gaussNorm_zero norm (fun _ => 1) norm_zero

lemma gnorm_eq_zero_iff {n : ℕ} (f : TN K n) : gnorm f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext t
    have ht := norm_coeff_le_gnorm f t
    rw [h] at ht
    have hz : ‖coeff t f.1‖ = 0 := le_antisymm ht (norm_nonneg _)
    simpa using norm_eq_zero.mp hz
  · rintro rfl; exact gnorm_zero

lemma gnorm_pos_iff {n : ℕ} (f : TN K n) : 0 < gnorm f ↔ f ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (gnorm_nonneg f), ne_comm, ne_eq, gnorm_eq_zero_iff]

lemma exists_coeff_eq_gnorm {n : ℕ} (f : TN K n) :
    ∃ t : Fin n →₀ ℕ, ‖coeff t f.1‖ = gnorm f := by
  by_cases hf : f = 0
  · subst hf; exact ⟨0, by simp [gnorm_zero]⟩
  have hne : ∃ t, ‖coeff t f.1‖ ≠ 0 := by
    by_contra h
    push Not at h
    have : f = 0 := by ext t; exact norm_eq_zero.mp (h t)
    exact hf this
  obtain ⟨t0, ht0⟩ := hne
  have hr : 0 < ‖coeff t0 f.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht0)
  have hfin : { t : Fin n →₀ ℕ | ‖coeff t0 f.1‖ ≤ ‖coeff t f.1‖ }.Finite :=
    finite_norm_ge f hr
  have hneS : hfin.toFinset.Nonempty :=
    ⟨t0, hfin.mem_toFinset.mpr (show ‖coeff t0 f.1‖ ≤ ‖coeff t0 f.1‖ from le_rfl)⟩
  obtain ⟨t1, ht1, hmax⟩ := hfin.toFinset.exists_max_image (fun t => ‖coeff t f.1‖) hneS
  refine ⟨t1, le_antisymm (norm_coeff_le_gnorm f t1) ?_⟩
  rw [gnorm_le_iff f (norm_nonneg _)]
  intro t
  by_cases ht : ‖coeff t0 f.1‖ ≤ ‖coeff t f.1‖
  · exact hmax t (hfin.mem_toFinset.mpr ht)
  · exact (le_of_not_ge ht).trans (hfin.mem_toFinset.mp ht1)

lemma gnorm_add_le_max {n : ℕ} (f g : TN K n) :
    gnorm (f + g) ≤ max (gnorm f) (gnorm g) := by
  rw [gnorm_le_iff _ (le_max_of_le_left (gnorm_nonneg f))]
  intro t
  calc ‖coeff t (f + g).1‖ = ‖coeff t f.1 + coeff t g.1‖ := by rw [Subalgebra.coe_add, map_add]
    _ ≤ max ‖coeff t f.1‖ ‖coeff t g.1‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ max (gnorm f) (gnorm g) := max_le_max (norm_coeff_le_gnorm f t) (norm_coeff_le_gnorm g t)

lemma gnorm_neg {n : ℕ} (f : TN K n) : gnorm (-f) = gnorm f := by
  simp [gnorm, gaussNorm_neg]

lemma gnorm_sub_le_max {n : ℕ} (f g : TN K n) :
    gnorm (f - g) ≤ max (gnorm f) (gnorm g) := by
  rw [sub_eq_add_neg, ← gnorm_neg g]
  exact gnorm_add_le_max f (-g)

lemma gnorm_one {n : ℕ} : gnorm (1 : TN K n) = 1 := by
  apply le_antisymm
  · rw [gnorm_le_iff _ zero_le_one]
    intro t
    by_cases ht : t = 0
    · subst ht; simp
    · simp [coeff_one, ht]
  · have h := norm_coeff_le_gnorm (1 : TN K n) 0
    simpa using h

lemma gnorm_C {n : ℕ} (a : K) : gnorm (algebraMap K (TN K n) a) = ‖a‖ := by
  apply le_antisymm
  · rw [gnorm_le_iff _ (norm_nonneg a)]
    intro t
    change ‖coeff t (C a)‖ ≤ ‖a‖
    by_cases ht : t = 0
    · subst ht; simp
    · simp [coeff_C, ht]
  · have h := norm_coeff_le_gnorm (algebraMap K (TN K n) a) 0
    change ‖coeff (0 : Fin n →₀ ℕ) (C a)‖ ≤ gnorm (algebraMap K (TN K n) a) at h
    simpa using h

lemma gnorm_tateVar {n : ℕ} (i : Fin n) : gnorm (tateVar K n i) = 1 := by
  apply le_antisymm
  · rw [gnorm_le_iff _ zero_le_one]
    intro t
    change ‖coeff t (X i : MvPowerSeries (Fin n) K)‖ ≤ 1
    by_cases ht : t = Finsupp.single i 1
    · subst ht; simp [coeff_X]
    · simp [coeff_X, ht]
  · have h := norm_coeff_le_gnorm (tateVar K n i) (Finsupp.single i 1)
    simpa [tateVar, coeff_X] using h

lemma gnorm_mul_le {n : ℕ} (f g : TN K n) :
    gnorm (f * g) ≤ gnorm f * gnorm g :=
  gaussNorm_mul_le norm (fun _ => 1) f.1 g.1 (fun _ => zero_le_one) norm_nonneg
    norm_mul_le IsUltrametricDist.norm_add_le_max norm_zero
    (hasGaussNorm_tate f) (hasGaussNorm_tate g)

lemma toLex_add_lt_add {n : ℕ} {a b c d : Fin n →₀ ℕ}
    (h1 : toLex (⇑a : Fin n → ℕ) < toLex (⇑b : Fin n → ℕ))
    (h2 : toLex (⇑c : Fin n → ℕ) ≤ toLex (⇑d : Fin n → ℕ)) :
    toLex (⇑(a + c) : Fin n → ℕ) < toLex (⇑(b + d) : Fin n → ℕ) := by
  rcases h1 with ⟨i, hi_eq, hi_lt⟩
  change ∀ k < i, a k = b k at hi_eq
  change a i < b i at hi_lt
  rcases h2.eq_or_lt with hcd | ⟨j, hj_eq, hj_lt⟩
  · have hcd' : ∀ k, c k = d k := fun k => congr_fun (ofLex_inj.mpr hcd) k
    refine ⟨i, fun k hk => ?_, ?_⟩
    · change a k + c k = b k + d k; rw [hi_eq k hk, hcd' k]
    · change a i + c i < b i + d i; rw [hcd' i]; omega
  · change ∀ k < j, c k = d k at hj_eq
    change c j < d j at hj_lt
    by_cases hij : i ≤ j
    · refine ⟨i, fun k hk => ?_, ?_⟩
      · change a k + c k = b k + d k
        rw [hi_eq k hk, hj_eq k (lt_of_lt_of_le hk hij)]
      · change a i + c i < b i + d i
        rcases hij.eq_or_lt with rfl | hlt
        · omega
        · rw [hj_eq i hlt]; omega
    · have hji : j < i := not_le.mp hij
      refine ⟨j, fun k hk => ?_, ?_⟩
      · change a k + c k = b k + d k
        rw [hi_eq k (lt_trans hk hji), hj_eq k hk]
      · change a j + c j < b j + d j
        rw [hi_eq j hji]; omega

lemma gnorm_mul {n : ℕ} (f g : TN K n) : gnorm (f * g) = gnorm f * gnorm g := by
  by_cases hf : f = 0
  · subst hf; simp [gnorm_zero]
  by_cases hg : g = 0
  · subst hg; simp [gnorm_zero]
  apply le_antisymm (gnorm_mul_le f g)
  have hpf : 0 < gnorm f := (gnorm_pos_iff f).mpr hf
  have hpg : 0 < gnorm g := (gnorm_pos_iff g).mpr hg
  have hfin_f : { t : Fin n →₀ ℕ | gnorm f ≤ ‖coeff t f.1‖ }.Finite := finite_norm_ge f hpf
  have hfin_g : { t : Fin n →₀ ℕ | gnorm g ≤ ‖coeff t g.1‖ }.Finite := finite_norm_ge g hpg
  obtain ⟨tf, htf⟩ := exists_coeff_eq_gnorm f
  obtain ⟨tg, htg⟩ := exists_coeff_eq_gnorm g
  have hne_f : hfin_f.toFinset.Nonempty := ⟨tf, hfin_f.mem_toFinset.mpr htf.ge⟩
  have hne_g : hfin_g.toFinset.Nonempty := ⟨tg, hfin_g.mem_toFinset.mpr htg.ge⟩
  obtain ⟨i0, hi0_mem, hi0_max⟩ :=
    hfin_f.toFinset.exists_max_image (fun t : Fin n →₀ ℕ => toLex (⇑t : Fin n → ℕ)) hne_f
  obtain ⟨j0, hj0_mem, hj0_max⟩ :=
    hfin_g.toFinset.exists_max_image (fun t : Fin n →₀ ℕ => toLex (⇑t : Fin n → ℕ)) hne_g
  have hi0_eq : ‖coeff i0 f.1‖ = gnorm f :=
    le_antisymm (norm_coeff_le_gnorm f i0) (hfin_f.mem_toFinset.mp hi0_mem)
  have hj0_eq : ‖coeff j0 g.1‖ = gnorm g :=
    le_antisymm (norm_coeff_le_gnorm g j0) (hfin_g.mem_toFinset.mp hj0_mem)
  have hdom : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (i0 + j0), p ≠ (i0, j0) →
      ‖coeff p.1 f.1 * coeff p.2 g.1‖ < ‖coeff i0 f.1‖ * ‖coeff j0 g.1‖ := by
    intro p hp hne
    have hsum : p.1 + p.2 = i0 + j0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [norm_mul]
    by_cases hp1 : gnorm f ≤ ‖coeff p.1 f.1‖
    · have hle1 : toLex (⇑p.1 : Fin n → ℕ) ≤ toLex (⇑i0 : Fin n → ℕ) :=
        hi0_max p.1 (hfin_f.mem_toFinset.mpr hp1)
      rcases hle1.eq_or_lt with heq1 | hlt1
      · have hp1_eq : p.1 = i0 := DFunLike.coe_injective (ofLex_inj.mp heq1)
        have hp2_eq : p.2 = j0 := add_left_cancel (hp1_eq ▸ hsum)
        exact absurd (Prod.ext hp1_eq hp2_eq) hne
      · have hgt2 : toLex (⇑j0 : Fin n → ℕ) < toLex (⇑p.2 : Fin n → ℕ) := by
          by_contra hle2
          have hle2' : toLex (⇑p.2 : Fin n → ℕ) ≤ toLex (⇑j0 : Fin n → ℕ) := not_lt.mp hle2
          have hlt := toLex_add_lt_add hlt1 hle2'
          rw [hsum] at hlt
          exact lt_irrefl _ hlt
        have hp2_lt : ‖coeff p.2 g.1‖ < gnorm g := by
          by_contra hge2
          push Not at hge2
          exact not_le_of_gt hgt2 (hj0_max p.2 (hfin_g.mem_toFinset.mpr hge2))
        rw [hi0_eq, hj0_eq]
        calc ‖coeff p.1 f.1‖ * ‖coeff p.2 g.1‖
            ≤ gnorm f * ‖coeff p.2 g.1‖ :=
              mul_le_mul_of_nonneg_right (norm_coeff_le_gnorm f p.1) (norm_nonneg _)
          _ < gnorm f * gnorm g := mul_lt_mul_of_pos_left hp2_lt hpf
    · push Not at hp1
      rw [hi0_eq, hj0_eq]
      calc ‖coeff p.1 f.1‖ * ‖coeff p.2 g.1‖
          ≤ ‖coeff p.1 f.1‖ * gnorm g :=
            mul_le_mul_of_nonneg_left (norm_coeff_le_gnorm g p.2) (norm_nonneg _)
        _ < gnorm f * gnorm g := mul_lt_mul_of_pos_right hp1 hpg
  have hcoeff := antidiagonal_dominant norm f.1 g.1 i0 j0
    IsUltrametricDist.norm_add_le_max norm_mul (fun x => (norm_neg x).symm) hdom
  calc gnorm f * gnorm g = ‖coeff i0 f.1 * coeff j0 g.1‖ := by
        rw [norm_mul, hi0_eq, hj0_eq]
    _ = ‖coeff (i0 + j0) (f * g).1‖ := hcoeff.symm
    _ ≤ gnorm (f * g) := norm_coeff_le_gnorm (f * g) (i0 + j0)

instance instIsDomainTN {n : ℕ} : IsDomain (TN K n) := by
  have : NoZeroDivisors (TN K n) := ⟨fun {a b} hab => by
    have h : gnorm a * gnorm b = 0 := by rw [← gnorm_mul, hab, gnorm_zero]
    rcases mul_eq_zero.mp h with ha | hb
    · exact Or.inl ((gnorm_eq_zero_iff a).mp ha)
    · exact Or.inr ((gnorm_eq_zero_iff b).mp hb)⟩
  exact NoZeroDivisors.to_isDomain _

lemma gnorm_pow {n : ℕ} (f : TN K n) (k : ℕ) : gnorm (f ^ k) = gnorm f ^ k := by
  induction k with
  | zero => simp [gnorm_one]
  | succ k ih => rw [pow_succ, pow_succ, gnorm_mul, ih]

lemma gnorm_smul {n : ℕ} (a : K) (f : TN K n) : gnorm (a • f) = ‖a‖ * gnorm f := by
  rw [Algebra.smul_def, gnorm_mul, gnorm_C]

lemma norm_tsum_le_of_forall_le [CompleteSpace K] {ι : Type*} {u : ι → K} {M : ℝ}
    (hM : 0 ≤ M) (hu : Summable u) (hle : ∀ i, ‖u i‖ ≤ M) :
    ‖∑' i, u i‖ ≤ M := by
  have hlim := hu.hasSum.norm
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun s => ?_)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [hM]
  · calc ‖∑ i ∈ s, u i‖ ≤ s.sup' hne (fun i => ‖u i‖) :=
          MvPowerSeries.Finset.Nonempty.map_sum_le_sup'_map norm hne u
            IsUltrametricDist.norm_add_le_max
      _ ≤ M := Finset.sup'_le hne _ fun i _ => hle i

lemma exists_tsum_tate [CompleteSpace K] {n : ℕ} (f : ℕ → TN K n)
    (hf : Tendsto (fun k => gnorm (f k)) atTop (𝓝 0)) :
    ∃ S : TN K n, (∀ t, HasSum (fun k => coeff t (f k).1) (coeff t S.1)) ∧
      ∀ M, 0 ≤ M → (∀ k, gnorm (f k) ≤ M) → gnorm S ≤ M := by
  have hsum : ∀ t : Fin n →₀ ℕ, Summable (fun k => coeff t (f k).1) := fun t => by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => norm_coeff_le_gnorm (f k) t) hf
  let S0 : MvPowerSeries (Fin n) K := fun t => ∑' k, coeff t (f k).1
  have hS0_mem : S0 ∈ TateAlgebra K n := by
    rw [mem_tate_iff, Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_cofinite]
    have hN := (Metric.tendsto_nhds.mp hf) (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop] at hN
    obtain ⟨N, hN⟩ := hN
    have hfin_pre : ({ t : Fin n →₀ ℕ |
        ε / 2 ≤ ‖coeff t (∑ k ∈ Finset.range N, f k).1‖ }).Finite :=
      finite_norm_ge (∑ k ∈ Finset.range N, f k) (half_pos hε)
    refine hfin_pre.subset fun t ht => ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
      not_lt] at ht ⊢
    by_contra hlt
    push Not at hlt
    have htail_sum : Summable (fun k => coeff t (f (k + N)).1) :=
      (hsum t).comp_injective (add_left_injective N)
    have hsplit : coeff t S0 =
        coeff t (∑ k ∈ Finset.range N, f k).1 + ∑' k, coeff t (f (k + N)).1 := by
      change ∑' k, coeff t (f k).1 = _
      rw [← (hsum t).sum_add_tsum_nat_add N]
      congr 1
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
    have htail_le : ‖∑' k, coeff t (f (k + N)).1‖ ≤ ε / 2 := by
      refine norm_tsum_le_of_forall_le (half_pos hε).le htail_sum fun k => ?_
      have hk := hN (k + N) (Nat.le_add_left N k)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (gnorm_nonneg _)] at hk
      exact (norm_coeff_le_gnorm (f (k + N)) t).trans hk.le
    have hle : ‖coeff t S0‖ ≤ max ‖coeff t (∑ k ∈ Finset.range N, f k).1‖
        ‖∑' k, coeff t (f (k + N)).1‖ := by
      rw [hsplit]
      exact IsUltrametricDist.norm_add_le_max _ _
    have hlt_eps : ‖coeff t S0‖ < ε := by
      calc ‖coeff t S0‖ ≤ max ‖coeff t (∑ k ∈ Finset.range N, f k).1‖
              ‖∑' k, coeff t (f (k + N)).1‖ := hle
        _ ≤ ε / 2 := max_le hlt.le htail_le
        _ < ε := half_lt_self hε
    linarith
  refine ⟨⟨S0, hS0_mem⟩, fun t => (hsum t).hasSum, fun M hM hle => ?_⟩
  rw [gnorm_le_iff _ hM]
  intro t
  exact norm_tsum_le_of_forall_le hM (hsum t) fun k => (norm_coeff_le_gnorm (f k) t).trans (hle k)

lemma isUnit_one_add_of_gnorm_lt_one [CompleteSpace K] {n : ℕ} {h : TN K n}
    (hh : gnorm h < 1) : IsUnit (1 + h) := by
  have htend : Tendsto (fun k => gnorm ((-h) ^ k)) atTop (𝓝 0) := by
    have hpow : (fun k => gnorm ((-h) ^ k)) = fun k => gnorm h ^ k := by
      ext k; rw [gnorm_pow, gnorm_neg]
    rw [hpow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (gnorm_nonneg h) hh
  obtain ⟨S, hS, _⟩ := exists_tsum_tate (fun k => (-h) ^ k) htend
  refine isUnit_iff_exists_inv.mpr ⟨S, ?_⟩
  ext t
  rw [Subalgebra.coe_mul, coeff_mul]
  have h1 : HasSum (fun k => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t,
      coeff p.1 (1 + h).1 * coeff p.2 ((-h) ^ k).1)
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal t, coeff p.1 (1 + h).1 * coeff p.2 S.1) :=
    hasSum_sum fun p _ => (hS p.2).mul_left _
  have h2 : ∀ k, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t,
      coeff p.1 (1 + h).1 * coeff p.2 ((-h) ^ k).1 =
      coeff t ((-h) ^ k).1 - coeff t ((-h) ^ (k + 1)).1 := fun k => by
    rw [← coeff_mul, ← Subalgebra.coe_mul]
    have hmul : (1 + h) * (-h) ^ k = (-h) ^ k - (-h) ^ (k + 1) := by ring
    rw [hmul, Subalgebra.coe_sub, map_sub]
  simp_rw [h2] at h1
  have htel : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      (coeff t ((-h) ^ k).1 - coeff t ((-h) ^ (k + 1)).1)) atTop
      (𝓝 (coeff t (1 : TN K n).1)) := by
    have hsum_eq : ∀ N : ℕ, ∑ k ∈ Finset.range N,
        (coeff t ((-h) ^ k).1 - coeff t ((-h) ^ (k + 1)).1) =
        coeff t (1 : TN K n).1 - coeff t ((-h) ^ N).1 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    simp_rw [hsum_eq]
    have h0 : Tendsto (fun N : ℕ => coeff t ((-h) ^ N).1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun k => norm_nonneg _)
        (fun k => norm_coeff_le_gnorm ((-h) ^ k) t) htend
    simpa using tendsto_const_nhds.sub h0
  exact tendsto_nhds_unique h1.tendsto_sum_nat htel

end TateBasics

section Weierstrass

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

noncomputable def snocFinsupp {n : ℕ} (u : Fin n →₀ ℕ) (j : ℕ) : Fin (n + 1) →₀ ℕ :=
  u.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) j

noncomputable def initFinsupp {n : ℕ} (t : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  t.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn

@[simp]
lemma snocFinsupp_castSucc {n : ℕ} (u : Fin n →₀ ℕ) (j : ℕ) (i : Fin n) :
    snocFinsupp u j (Fin.castSucc i) = u i := by
  simp [snocFinsupp, Finsupp.mapDomain_apply (Fin.castSucc_injective n)]

@[simp]
lemma snocFinsupp_last {n : ℕ} (u : Fin n →₀ ℕ) (j : ℕ) :
    snocFinsupp u j (Fin.last n) = j := by
  have h0 : (u.mapDomain Fin.castSucc) (Fin.last n) = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨i, hi⟩
    exact Fin.castSucc_ne_last i hi
  simp [snocFinsupp, h0]

@[simp]
lemma initFinsupp_apply {n : ℕ} (t : Fin (n + 1) →₀ ℕ) (i : Fin n) :
    initFinsupp t i = t (Fin.castSucc i) := by
  simp [initFinsupp]

@[simp]
lemma initFinsupp_zero {n : ℕ} : initFinsupp (0 : Fin (n + 1) →₀ ℕ) = 0 := by
  ext i; simp

@[simp]
lemma initFinsupp_snoc {n : ℕ} (u : Fin n →₀ ℕ) (j : ℕ) :
    initFinsupp (snocFinsupp u j) = u := by
  ext i; simp

@[simp]
lemma snocFinsupp_init_last {n : ℕ} (t : Fin (n + 1) →₀ ℕ) :
    snocFinsupp (initFinsupp t) (t (Fin.last n)) = t := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro k; simp

lemma snocFinsupp_add {n : ℕ} (u1 u2 : Fin n →₀ ℕ) (j1 j2 : ℕ) :
    snocFinsupp u1 j1 + snocFinsupp u2 j2 = snocFinsupp (u1 + u2) (j1 + j2) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro k; simp

lemma snocFinsupp_zero {n : ℕ} :
    snocFinsupp (0 : Fin n →₀ ℕ) 0 = 0 := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro k; simp

lemma snocFinsupp_injective {n : ℕ} :
    Function.Injective (fun p : (Fin n →₀ ℕ) × ℕ => snocFinsupp p.1 p.2) := by
  rintro ⟨u1, j1⟩ ⟨u2, j2⟩ h
  have hu : u1 = u2 := by simpa using congr_arg initFinsupp h
  have hj : j1 = j2 := by
    have := congr_arg (fun t : Fin (n + 1) →₀ ℕ => t (Fin.last n)) h
    simpa using this
  exact Prod.ext hu hj

noncomputable def sliceCoeffRaw {n : ℕ} (f : TN K (n + 1)) (j : ℕ) : MvPowerSeries (Fin n) K :=
  fun u => coeff (snocFinsupp u j) f.1

@[simp]
lemma coeff_sliceCoeffRaw {n : ℕ} (f : TN K (n + 1)) (j : ℕ) (u : Fin n →₀ ℕ) :
    coeff u (sliceCoeffRaw f j) = coeff (snocFinsupp u j) f.1 := rfl

lemma sliceCoeffRaw_mem {n : ℕ} (f : TN K (n + 1)) (j : ℕ) :
    sliceCoeffRaw f j ∈ TateAlgebra K n := by
  rw [mem_tate_iff, Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  have hfin : { t : Fin (n + 1) →₀ ℕ | ε ≤ ‖coeff t f.1‖ }.Finite := finite_norm_ge f hε
  refine (hfin.image initFinsupp).subset fun u hu => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
    not_lt, coeff_sliceCoeffRaw] at hu
  exact ⟨snocFinsupp u j, hu, initFinsupp_snoc u j⟩

noncomputable def sliceCoeff {n : ℕ} (f : TN K (n + 1)) (j : ℕ) : TN K n :=
  ⟨sliceCoeffRaw f j, sliceCoeffRaw_mem f j⟩

@[simp]
lemma coeff_sliceCoeff {n : ℕ} (f : TN K (n + 1)) (j : ℕ) (u : Fin n →₀ ℕ) :
    coeff u (sliceCoeff f j).1 = coeff (snocFinsupp u j) f.1 := rfl

lemma ext_sliceCoeff {n : ℕ} {f g : TN K (n + 1)}
    (h : ∀ j, sliceCoeff f j = sliceCoeff g j) : f = g := by
  ext t
  have := congr_arg (fun a : TN K n => coeff (initFinsupp t) a.1) (h (t (Fin.last n)))
  simpa using this

@[simp]
lemma sliceCoeff_zero {n : ℕ} (j : ℕ) : sliceCoeff (0 : TN K (n + 1)) j = 0 := by
  ext u; simp

@[simp]
lemma sliceCoeff_one {n : ℕ} (j : ℕ) :
    sliceCoeff (1 : TN K (n + 1)) j = if j = 0 then 1 else 0 := by
  ext u
  by_cases hj : j = 0
  · subst hj
    simp only [coeff_sliceCoeff, ↓reduceIte, Subalgebra.coe_one]
    by_cases hu : u = 0
    · subst hu; simp [snocFinsupp_zero]
    · have hne : snocFinsupp u 0 ≠ 0 := fun h =>
        hu (by simpa [snocFinsupp_zero] using congr_arg initFinsupp h)
      simp [coeff_one, hu, hne]
  · simp only [coeff_sliceCoeff, hj, ↓reduceIte, Subalgebra.coe_one, Subalgebra.coe_zero, map_zero]
    have hne : snocFinsupp u j ≠ 0 := fun h => hj (by
      have := congr_arg (fun t : Fin (n + 1) →₀ ℕ => t (Fin.last n)) h
      simpa using this)
    simp [coeff_one, hne]

@[simp]
lemma sliceCoeff_add {n : ℕ} (f g : TN K (n + 1)) (j : ℕ) :
    sliceCoeff (f + g) j = sliceCoeff f j + sliceCoeff g j := by
  ext u; simp

@[simp]
lemma sliceCoeff_neg {n : ℕ} (f : TN K (n + 1)) (j : ℕ) :
    sliceCoeff (-f) j = -sliceCoeff f j := by
  ext u; simp

@[simp]
lemma sliceCoeff_sub {n : ℕ} (f g : TN K (n + 1)) (j : ℕ) :
    sliceCoeff (f - g) j = sliceCoeff f j - sliceCoeff g j := by
  ext u; simp

lemma sliceCoeff_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TN K (n + 1)) (j : ℕ) :
    sliceCoeff (∑ i ∈ s, f i) j = ∑ i ∈ s, sliceCoeff (f i) j := by
  ext u
  simp only [coeff_sliceCoeff, AddSubmonoidClass.coe_finsetSum, map_sum]

lemma sliceCoeff_mul {n : ℕ} (f g : TN K (n + 1)) (k : ℕ) :
    sliceCoeff (f * g) k =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, sliceCoeff f p.1 * sliceCoeff g p.2 := by
  ext u
  simp only [coeff_sliceCoeff, Subalgebra.coe_mul, coeff_mul,
    AddSubmonoidClass.coe_finsetSum, map_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨(p.1 (Fin.last n), p.2 (Fin.last n)),
      (initFinsupp p.1, initFinsupp p.2)⟩) ?_ ?_ ?_ ?_
  · intro p hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · have := congr_arg (fun t : Fin (n + 1) →₀ ℕ => t (Fin.last n)) hsum
      simpa using this
    · ext i
      have := congr_arg (fun t : Fin (n + 1) →₀ ℕ => t (Fin.castSucc i)) hsum
      simpa using this
  · intro p1 _ p2 _ h
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
    rcases h with ⟨⟨hl1, hl2⟩, ⟨hi1, hi2⟩⟩
    ext i
    · rw [← snocFinsupp_init_last p1.1, ← snocFinsupp_init_last p2.1, hi1, hl1]
    · rw [← snocFinsupp_init_last p1.2, ← snocFinsupp_init_last p2.2, hi2, hl2]
  · rintro ⟨⟨k1, k2⟩, ⟨u1, u2⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    refine ⟨(snocFinsupp u1 k1, snocFinsupp u2 k2), ?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal, snocFinsupp_add, h.1, h.2]
    · simp
  · intro p _
    simp only [snocFinsupp_init_last]

lemma gnorm_sliceCoeff_le {n : ℕ} (f : TN K (n + 1)) (j : ℕ) :
    gnorm (sliceCoeff f j) ≤ gnorm f := by
  rw [gnorm_le_iff _ (gnorm_nonneg f)]
  intro u
  exact norm_coeff_le_gnorm f (snocFinsupp u j)

lemma gnorm_le_of_sliceCoeff_le {n : ℕ} (f : TN K (n + 1)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j, gnorm (sliceCoeff f j) ≤ M) : gnorm f ≤ M := by
  rw [gnorm_le_iff _ hM]
  intro t
  rw [← snocFinsupp_init_last t]
  exact (norm_coeff_le_gnorm (sliceCoeff f (t (Fin.last n))) (initFinsupp t)).trans (h _)

lemma tendsto_gnorm_sliceCoeff {n : ℕ} (f : TN K (n + 1)) :
    Tendsto (fun j : ℕ => gnorm (sliceCoeff f j)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_atTop]
  have hfin : { t : Fin (n + 1) →₀ ℕ | ε ≤ ‖coeff t f.1‖ }.Finite := finite_norm_ge f hε
  let N : ℕ := hfin.toFinset.sup (fun t => t (Fin.last n)) + 1
  refine ⟨N, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gnorm_nonneg _)]
  obtain ⟨u, hu⟩ := exists_coeff_eq_gnorm (sliceCoeff f j)
  rw [← hu, coeff_sliceCoeff]
  by_contra hge
  push Not at hge
  have hmem : snocFinsupp u j ∈ hfin.toFinset := hfin.mem_toFinset.mpr hge
  have hle : j ≤ hfin.toFinset.sup (fun t => t (Fin.last n)) := by
    have := Finset.le_sup (f := fun t : Fin (n + 1) →₀ ℕ => t (Fin.last n)) hmem
    simpa using this
  omega

noncomputable def inclLastRaw {n : ℕ} (a : TN K n) : MvPowerSeries (Fin (n + 1)) K :=
  fun t => if t (Fin.last n) = 0 then coeff (initFinsupp t) a.1 else 0

lemma inclLastRaw_mem {n : ℕ} (a : TN K n) :
    inclLastRaw a ∈ TateAlgebra K (n + 1) := by
  rw [mem_tate_iff, Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  have hfin := finite_norm_ge a hε
  refine (hfin.image (fun u => snocFinsupp u 0)).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
    not_lt] at ht
  change ε ≤ ‖if t (Fin.last n) = 0 then coeff (initFinsupp t) a.1 else 0‖ at ht
  by_cases h0 : t (Fin.last n) = 0
  · rw [if_pos h0] at ht
    exact ⟨initFinsupp t, ht, by dsimp only; rw [← h0, snocFinsupp_init_last]⟩
  · rw [if_neg h0, norm_zero] at ht
    linarith

noncomputable def inclLastFun {n : ℕ} (a : TN K n) : TN K (n + 1) :=
  ⟨inclLastRaw a, inclLastRaw_mem a⟩

@[simp]
lemma sliceCoeff_inclLastFun {n : ℕ} (a : TN K n) (j : ℕ) :
    sliceCoeff (inclLastFun a) j = if j = 0 then a else 0 := by
  ext u
  change (if (snocFinsupp u j) (Fin.last n) = 0 then coeff (initFinsupp (snocFinsupp u j)) a.1
    else 0) = coeff u (if j = 0 then a else 0).1
  by_cases hj : j = 0 <;> simp [hj]

noncomputable def inclLast {n : ℕ} : TN K n →ₐ[K] TN K (n + 1) where
  toFun := inclLastFun
  map_one' := by
    apply ext_sliceCoeff
    intro j
    simp
  map_mul' a b := by
    apply ext_sliceCoeff
    intro j
    rw [sliceCoeff_mul, sliceCoeff_inclLastFun]
    simp_rw [sliceCoeff_inclLastFun]
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl, Finset.sum_eq_single (0, 0)]
      · simp
      · rintro ⟨x, y⟩ hxy hne
        have hsum : x + y = 0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
        exfalso; apply hne; ext <;> omega
      · intro h; exfalso; exact h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
    · rw [if_neg hj]
      symm
      apply Finset.sum_eq_zero
      rintro ⟨x, y⟩ hxy
      have hsum : x + y = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
      by_cases hx : x = 0
      · have hy : y ≠ 0 := by omega
        simp [hx, hy]
      · simp [hx]
  map_zero' := by
    apply ext_sliceCoeff
    intro j
    simp
  map_add' a b := by
    apply ext_sliceCoeff
    intro j
    by_cases hj : j = 0 <;> simp [hj]
  commutes' r := by
    apply ext_sliceCoeff
    intro j
    rw [sliceCoeff_inclLastFun]
    ext u
    change coeff u (if j = 0 then (algebraMap K (TN K n) r) else 0).1 =
      coeff (snocFinsupp u j) (C r)
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl]
      change coeff u (C r) = coeff (snocFinsupp u 0) (C r)
      by_cases hu : u = 0
      · subst hu; simp [snocFinsupp_zero]
      · have hne : snocFinsupp u 0 ≠ 0 := fun h =>
          hu (by simpa [snocFinsupp_zero] using congr_arg initFinsupp h)
        simp [coeff_C, hu, hne]
    · rw [if_neg hj]
      have hne : snocFinsupp u j ≠ 0 := fun h => hj (by
        have := congr_arg (fun t : Fin (n + 1) →₀ ℕ => t (Fin.last n)) h
        simpa using this)
      simp [coeff_C, hne]

@[simp]
lemma sliceCoeff_inclLast {n : ℕ} (a : TN K n) (j : ℕ) :
    sliceCoeff (inclLast a) j = if j = 0 then a else 0 :=
  sliceCoeff_inclLastFun a j

lemma gnorm_inclLast {n : ℕ} (a : TN K n) : gnorm (inclLast a) = gnorm a := by
  apply le_antisymm
  · apply gnorm_le_of_sliceCoeff_le _ (gnorm_nonneg a)
    intro j
    rw [sliceCoeff_inclLast]
    split_ifs
    · exact le_rfl
    · simp [gnorm_zero, gnorm_nonneg]
  · have h := gnorm_sliceCoeff_le (inclLast a) 0
    simpa using h

@[simp]
lemma sliceCoeff_tateVar_last {n : ℕ} (j : ℕ) :
    sliceCoeff (tateVar K (n + 1) (Fin.last n)) j = if j = 1 then 1 else 0 := by
  ext u
  change coeff (snocFinsupp u j) (X (Fin.last n) : MvPowerSeries (Fin (n + 1)) K) = _
  rw [coeff_X]
  by_cases hj : j = 1
  · subst hj
    simp only [↓reduceIte, Subalgebra.coe_one]
    by_cases hu : u = 0
    · subst hu
      have heq : snocFinsupp (0 : Fin n →₀ ℕ) 1 = Finsupp.single (Fin.last n) 1 := by
        simp [snocFinsupp]
      simp [heq]
    · have hne : snocFinsupp u 1 ≠ Finsupp.single (Fin.last n) 1 := by
        intro h
        have := congr_arg initFinsupp h
        have h0 : initFinsupp (Finsupp.single (Fin.last n) 1) = 0 := by
          ext i; simp
        rw [initFinsupp_snoc, h0] at this
        exact hu this
      simp [coeff_one, hu, hne]
  · simp only [hj, ↓reduceIte, Subalgebra.coe_zero, map_zero]
    have hne : snocFinsupp u j ≠ Finsupp.single (Fin.last n) 1 := by
      intro h
      have := congr_arg (fun t : Fin (n + 1) →₀ ℕ => t (Fin.last n)) h
      simp at this
      exact hj this
    simp [hne]

lemma sliceCoeff_tateVar_last_pow {n : ℕ} (k j : ℕ) :
    sliceCoeff ((tateVar K (n + 1) (Fin.last n)) ^ k) j = if j = k then 1 else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, sliceCoeff_mul]
    by_cases hj : j = k + 1
    · subst hj
      rw [if_pos rfl]
      rw [Finset.sum_eq_single (k, 1)]
      · simp [ih]
      · rintro ⟨a, b⟩ hab hne
        have hsum : a + b = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases hb : b = 1
        · subst hb
          have ha : a ≠ k := fun h => hne (Prod.ext h rfl)
          simp [ih, ha]
        · simp [hb]
      · intro hnot
        exfalso
        exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
    · rw [if_neg hj]
      apply Finset.sum_eq_zero
      rintro ⟨a, b⟩ hab
      have hsum : a + b = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases hb : b = 1
      · subst hb
        have ha : a ≠ k := by omega
        simp [ih, ha]
      · simp [hb]

noncomputable def polyToTN {n : ℕ} : Polynomial (TN K n) →ₐ[K] TN K (n + 1) :=
  Polynomial.eval₂AlgHom inclLast (tateVar K (n + 1) (Fin.last n)) (fun _ => Commute.all _ _)

@[simp]
lemma polyToTN_X {n : ℕ} :
    polyToTN (Polynomial.X : Polynomial (TN K n)) = tateVar K (n + 1) (Fin.last n) := by
  simp [polyToTN]

@[simp]
lemma polyToTN_C {n : ℕ} (a : TN K n) :
    polyToTN (Polynomial.C a) = inclLast a := by
  simp [polyToTN]

@[simp]
lemma polyToTN_sub {n : ℕ} (p q : Polynomial (TN K n)) :
    polyToTN (p - q) = polyToTN p - polyToTN q :=
  map_sub polyToTN p q

@[simp]
lemma polyToTN_pow {n : ℕ} (p : Polynomial (TN K n)) (k : ℕ) :
    polyToTN (p ^ k) = (polyToTN p) ^ k :=
  map_pow polyToTN p k

lemma sliceCoeff_polyToTN {n : ℕ} (P : Polynomial (TN K n)) (j : ℕ) :
    sliceCoeff (polyToTN P) j = P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial k a =>
    have hmon : polyToTN (Polynomial.monomial k a) =
        inclLast a * (tateVar K (n + 1) (Fin.last n)) ^ k := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyToTN_C, polyToTN_X]
    rw [hmon, sliceCoeff_mul]
    by_cases hj : j = k
    · subst hj
      rw [Polynomial.coeff_monomial, if_pos rfl, Finset.sum_eq_single (0, j)]
      · simp [sliceCoeff_tateVar_last_pow]
      · rintro ⟨x, y⟩ hxy hne
        have hsum : x + y = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
        by_cases hx : x = 0
        · subst hx
          have hy : y ≠ j := fun h => hne (Prod.ext rfl h)
          simp [sliceCoeff_tateVar_last_pow, hy]
        · simp [hx]
      · intro h; exfalso; exact h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add j))
    · rw [Polynomial.coeff_monomial, if_neg (Ne.symm hj)]
      apply Finset.sum_eq_zero
      rintro ⟨x, y⟩ hxy
      have hsum : x + y = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
      by_cases hx : x = 0
      · subst hx
        have hy : y ≠ k := by omega
        simp [sliceCoeff_tateVar_last_pow, hy]
      · simp [hx]

lemma gnorm_polyToTN_le_iff {n : ℕ} (P : Polynomial (TN K n)) {M : ℝ} (hM : 0 ≤ M) :
    gnorm (polyToTN P) ≤ M ↔ ∀ j, gnorm (P.coeff j) ≤ M := by
  constructor
  · intro h j
    rw [← sliceCoeff_polyToTN P j]
    exact (gnorm_sliceCoeff_le (polyToTN P) j).trans h
  · intro h
    apply gnorm_le_of_sliceCoeff_le _ hM
    intro j
    rw [sliceCoeff_polyToTN]
    exact h j

lemma gnorm_divByMonic_modByMonic_le {n : ℕ} {P : Polynomial (TN K n)} (hPm : P.Monic)
    (hPn : ∀ j, gnorm (P.coeff j) ≤ 1) {M : ℝ} (hM : 0 ≤ M) :
    ∀ (A : Polynomial (TN K n)), (∀ j, gnorm (A.coeff j) ≤ M) →
      (∀ j, gnorm ((A /ₘ P).coeff j) ≤ M) ∧ (∀ j, gnorm ((A %ₘ P).coeff j) ≤ M) := by
  by_cases hP0 : P.natDegree = 0
  · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm hP0
    intro A hA
    subst hP1
    simp [Polynomial.divByMonic_one, Polynomial.modByMonic_one, hA, gnorm_zero, hM]
  intro A
  induction hd : A.natDegree using Nat.strong_induction_on generalizing A with
  | h d ih =>
    intro hA
    by_cases hlt : A.natDegree < P.natDegree
    · have hdeg : A.degree < P.degree := by
        by_cases hA0 : A = 0
        · subst hA0
          exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hPm.ne_zero)
        · rw [Polynomial.degree_eq_natDegree hA0, Polynomial.degree_eq_natDegree hPm.ne_zero]
          exact Nat.cast_lt.mpr hlt
      rw [(Polynomial.divByMonic_eq_zero_iff hPm).mpr hdeg,
        (Polynomial.modByMonic_eq_self_iff hPm).mpr hdeg]
      exact ⟨fun j => by simp [gnorm_zero, hM], hA⟩
    · push Not at hlt
      have hApos : 0 < A.natDegree := by omega
      have hA0 : A ≠ 0 := by
        intro h; subst h; simp at hApos
      let k : ℕ := A.natDegree - P.natDegree
      let a : TN K n := A.leadingCoeff
      let Q0 : Polynomial (TN K n) := Polynomial.monomial k a
      let A' : Polynomial (TN K n) := A - Q0 * P
      have ha : gnorm a ≤ M := hA A.natDegree
      have hA'_coeff : ∀ j, gnorm (A'.coeff j) ≤ M := by
        intro j
        rw [show A'.coeff j = A.coeff j - (Q0 * P).coeff j from Polynomial.coeff_sub _ _ _]
        refine (gnorm_sub_le_max _ _).trans (max_le (hA j) ?_)
        rw [show Q0 = Polynomial.C a * Polynomial.X ^ k from
          Polynomial.C_mul_X_pow_eq_monomial.symm, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow_mul']
        split_ifs
        · rw [gnorm_mul]
          exact (mul_le_mul_of_nonneg_left (hPn _) (gnorm_nonneg a)).trans (by simpa using ha)
        · simp [gnorm_zero, hM]
      have hdeg_lt : A'.natDegree < d := by
        rw [← hd]
        have hQ0_ne : Q0 ≠ 0 := by
          intro h
          have : a = 0 := by simpa [Q0] using congr_arg (fun p : Polynomial (TN K n) => p.coeff k) h
          exact Polynomial.leadingCoeff_ne_zero.mpr hA0 this
        have hQ0P_deg : (Q0 * P).natDegree = A.natDegree := by
          rw [Polynomial.natDegree_mul hQ0_ne hPm.ne_zero,
            Polynomial.natDegree_monomial_eq _ (Polynomial.leadingCoeff_ne_zero.mpr hA0)]
          omega
        have hQ0P_lc : (Q0 * P).leadingCoeff = A.leadingCoeff := by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_monomial, hPm.leadingCoeff,
            mul_one]
        by_cases hA'0 : A' = 0
        · rw [hA'0, Polynomial.natDegree_zero]; exact hApos
        · have hQ0P_ne : Q0 * P ≠ 0 := by
            intro h
            have := congr_arg Polynomial.leadingCoeff h
            rw [hQ0P_lc, Polynomial.leadingCoeff_zero] at this
            exact Polynomial.leadingCoeff_ne_zero.mpr hA0 this
          have hdegA' : A'.degree < A.degree := by
            apply Polynomial.degree_sub_lt_left
            · rw [Polynomial.degree_eq_natDegree hA0, Polynomial.degree_eq_natDegree hQ0P_ne,
                hQ0P_deg]
            · exact hA0
            · exact hQ0P_lc.symm
          rw [Polynomial.degree_eq_natDegree hA'0, Polynomial.degree_eq_natDegree hA0] at hdegA'
          exact Nat.cast_lt.mp hdegA'
      obtain ⟨ihQ, ihR⟩ := ih A'.natDegree hdeg_lt A' rfl hA'_coeff
      have huniq := Polynomial.div_modByMonic_unique (Q0 + A' /ₘ P) (A' %ₘ P) hPm ⟨by
        have h1 : A' %ₘ P + P * (A' /ₘ P) = A' := Polynomial.modByMonic_add_div A' P
        calc A' %ₘ P + P * (Q0 + A' /ₘ P) = (A' %ₘ P + P * (A' /ₘ P)) + Q0 * P := by ring
          _ = A' + Q0 * P := by rw [h1]
          _ = A := sub_add_cancel A (Q0 * P),
        Polynomial.degree_modByMonic_lt A' hPm⟩
      rw [huniq.1, huniq.2]
      refine ⟨fun j => ?_, ihR⟩
      rw [Polynomial.coeff_add]
      refine (gnorm_add_le_max _ _).trans (max_le ?_ (ihQ j))
      rw [Polynomial.coeff_monomial]
      split_ifs
      · exact ha
      · simp [gnorm_zero, hM]

lemma weierstrass_div_monic [CompleteSpace K] {n : ℕ} {P : Polynomial (TN K n)} (hPm : P.Monic)
    (hPn : ∀ j, gnorm (P.coeff j) ≤ 1) (f : TN K (n + 1)) :
    ∃ (q : TN K (n + 1)) (r : Polynomial (TN K n)),
      f = q * polyToTN P + polyToTN r ∧
      (∀ j ≥ P.natDegree, r.coeff j = 0) ∧
      gnorm q ≤ gnorm f ∧
      gnorm (polyToTN r) ≤ gnorm f := by
  let s : ℕ := P.natDegree
  let Q : ℕ → Polynomial (TN K n) := fun k => (Polynomial.X ^ k) /ₘ P
  let R : ℕ → Polynomial (TN K n) := fun k => (Polynomial.X ^ k) %ₘ P
  have hQR_bound : ∀ k, (∀ j, gnorm ((Q k).coeff j) ≤ 1) ∧ (∀ j, gnorm ((R k).coeff j) ≤ 1) := by
    intro k
    apply gnorm_divByMonic_modByMonic_le hPm hPn zero_le_one
    intro j
    rw [Polynomial.coeff_X_pow]
    split_ifs
    · simp [gnorm_one]
    · simp [gnorm_zero]
  have hR_deg : ∀ k j, j ≥ s → (R k).coeff j = 0 := by
    intro k j hj
    by_cases hRk : R k = 0
    · simp [hRk]
    · have hlt : (R k).degree < P.degree := Polynomial.degree_modByMonic_lt _ hPm
      rw [Polynomial.degree_eq_natDegree hRk, Polynomial.degree_eq_natDegree hPm.ne_zero] at hlt
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (Nat.cast_lt.mp hlt) hj)
  have hq_tend : Tendsto (fun k => gnorm (inclLast (sliceCoeff f k) * polyToTN (Q k)))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => gnorm_nonneg _) (fun k => ?_) (tendsto_gnorm_sliceCoeff f)
    rw [gnorm_mul, gnorm_inclLast]
    have hQk : gnorm (polyToTN (Q k)) ≤ 1 :=
      (gnorm_polyToTN_le_iff _ zero_le_one).mpr (hQR_bound k).1
    exact (mul_le_mul_of_nonneg_left hQk (gnorm_nonneg _)).trans (by simp)
  obtain ⟨q, hq_sum, hq_bound⟩ := exists_tsum_tate _ hq_tend
  have hr_sum_ex : ∀ j : ℕ, ∃ rj : TN K n,
      (∀ u, HasSum (fun k => coeff u (sliceCoeff f k * (R k).coeff j).1) (coeff u rj.1)) ∧
      gnorm rj ≤ gnorm f := by
    intro j
    have ht : Tendsto (fun k => gnorm (sliceCoeff f k * (R k).coeff j)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => gnorm_nonneg _) (fun k => ?_) (tendsto_gnorm_sliceCoeff f)
      rw [gnorm_mul]
      exact (mul_le_mul_of_nonneg_left ((hQR_bound k).2 j) (gnorm_nonneg _)).trans (by simp)
    obtain ⟨rj, hrj, hrjb⟩ := exists_tsum_tate _ ht
    refine ⟨rj, hrj, hrjb (gnorm f) (gnorm_nonneg f) fun k => ?_⟩
    rw [gnorm_mul]
    exact (mul_le_mul_of_nonneg_left ((hQR_bound k).2 j) (gnorm_nonneg _)).trans
      (by simpa using gnorm_sliceCoeff_le f k)
  choose rc hrc_sum hrc_bound using hr_sum_ex
  let r : Polynomial (TN K n) := ∑ j ∈ Finset.range s, Polynomial.monomial j (rc j)
  have hr_coeff : ∀ j, r.coeff j = if j < s then rc j else 0 := by
    intro j
    simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j < s
    · rw [if_pos hj, Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exfalso; exact h (Finset.mem_range.mpr hj)
    · rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i ≠ j := by
        have := Finset.mem_range.mp hi
        omega
      simp [hne]
  refine ⟨q, r, ?_, ?_, ?_, ?_⟩
  · ext t
    let m := t (Fin.last n)
    let u := initFinsupp t
    have hmul_sum : HasSum (fun k =>
        coeff t ((inclLast (sliceCoeff f k) * polyToTN (Q k)) * polyToTN P).1)
        (coeff t (q * polyToTN P).1) := by
      rw [Subalgebra.coe_mul, coeff_mul]
      have h1 : HasSum (fun k => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t,
          coeff p.1 (inclLast (sliceCoeff f k) * polyToTN (Q k)).1 *
          coeff p.2 (polyToTN P).1)
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal t, coeff p.1 q.1 * coeff p.2 (polyToTN P).1) :=
        hasSum_sum fun p _ => (hq_sum p.1).mul_right _
      simpa only [Subalgebra.coe_mul, coeff_mul] using h1
    have hrem_sum : HasSum (fun k => coeff t (inclLast (sliceCoeff f k) * polyToTN (R k)).1)
        (coeff t (polyToTN r).1) := by
      have hterm : ∀ k, coeff t (inclLast (sliceCoeff f k) * polyToTN (R k)).1 =
          coeff u (sliceCoeff f k * (R k).coeff m).1 := by
        intro k
        have hsc : sliceCoeff (inclLast (sliceCoeff f k) * polyToTN (R k)) m =
            sliceCoeff f k * (R k).coeff m := by
          rw [sliceCoeff_mul, Finset.sum_eq_single (0, m)]
          · simp [sliceCoeff_polyToTN]
          · rintro ⟨a, b⟩ hab hne
            have hsum : a + b = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            by_cases ha : a = 0
            · subst ha
              have hb : b ≠ m := fun h => hne (Prod.ext rfl h)
              omega
            · simp [ha]
          · intro h; exfalso; exact h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m))
        have := congr_arg (fun a : TN K n => coeff u a.1) hsc
        simpa [u, m] using this
      simp_rw [hterm]
      have hr_at : coeff t (polyToTN r).1 = coeff u (r.coeff m).1 := by
        have := congr_arg (fun a : TN K n => coeff u a.1) (sliceCoeff_polyToTN r m)
        simpa [u, m] using this
      rw [hr_at, hr_coeff m]
      by_cases hm : m < s
      · rw [if_pos hm]; exact hrc_sum m u
      · rw [if_neg hm]
        have hzero : ∀ k, coeff u (sliceCoeff f k * (R k).coeff m).1 = 0 := by
          intro k; rw [hR_deg k m (not_lt.mp hm), mul_zero]; simp
        simp_rw [hzero]
        exact hasSum_zero
    have hcomb := hmul_sum.add hrem_sum
    have hident : ∀ k,
        coeff t ((inclLast (sliceCoeff f k) * polyToTN (Q k)) * polyToTN P).1 +
        coeff t (inclLast (sliceCoeff f k) * polyToTN (R k)).1 =
        if k = m then coeff t f.1 else 0 := by
      intro k
      have hpoly : Q k * P + R k = Polynomial.X ^ k := by
        rw [add_comm, mul_comm]
        exact Polynomial.modByMonic_add_div (Polynomial.X ^ k) P
      have hstep : (inclLast (sliceCoeff f k) * polyToTN (Q k)) * polyToTN P +
          inclLast (sliceCoeff f k) * polyToTN (R k) =
          inclLast (sliceCoeff f k) * (tateVar K (n + 1) (Fin.last n)) ^ k := by
        have h1 := congr_arg polyToTN hpoly
        simp only [map_add, map_mul, map_pow, polyToTN_X] at h1
        calc (inclLast (sliceCoeff f k) * polyToTN (Q k)) * polyToTN P +
            inclLast (sliceCoeff f k) * polyToTN (R k)
            = inclLast (sliceCoeff f k) * (polyToTN (Q k) * polyToTN P + polyToTN (R k)) := by ring
          _ = inclLast (sliceCoeff f k) * (tateVar K (n + 1) (Fin.last n)) ^ k := by rw [h1]
      rw [← map_add, ← Subalgebra.coe_add, hstep]
      have hsc : sliceCoeff (inclLast (sliceCoeff f k) * (tateVar K (n + 1) (Fin.last n)) ^ k) m =
          if m = k then sliceCoeff f k else 0 := by
        rw [sliceCoeff_mul, Finset.sum_eq_single (0, m)]
        · simp [sliceCoeff_tateVar_last_pow]
        · rintro ⟨a, b⟩ hab hne
          have hsum : a + b = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          by_cases ha : a = 0
          · subst ha
            have hb : b ≠ m := fun h => hne (Prod.ext rfl h)
            omega
          · simp [ha]
        · intro h; exfalso; exact h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m))
      have := congr_arg (fun a : TN K n => coeff u a.1) hsc
      simp only [coeff_sliceCoeff, u, m, snocFinsupp_init_last] at this
      rw [this]
      by_cases hkm : k = m
      · subst hkm; simp [m]
      · have hmk : t (Fin.last n) ≠ k := Ne.symm hkm
        simp [hkm, hmk]
    simp_rw [hident] at hcomb
    have hsingle : HasSum (fun k : ℕ => if k = m then coeff t f.1 else 0) (coeff t f.1) :=
      hasSum_ite_eq m (coeff t f.1)
    have heq := hsingle.unique hcomb
    simpa [Subalgebra.coe_add, map_add] using heq
  · intro j hj
    rw [hr_coeff j, if_neg (not_lt.mpr hj)]
  · refine hq_bound (gnorm f) (gnorm_nonneg f) fun k => ?_
    rw [gnorm_mul, gnorm_inclLast]
    have hQk : gnorm (polyToTN (Q k)) ≤ 1 :=
      (gnorm_polyToTN_le_iff _ zero_le_one).mpr (hQR_bound k).1
    exact (mul_le_mul_of_nonneg_left hQk (gnorm_nonneg _)).trans
      (by simpa using gnorm_sliceCoeff_le f k)
  · rw [gnorm_polyToTN_le_iff _ (gnorm_nonneg f)]
    intro j
    rw [hr_coeff j]
    split_ifs
    · exact hrc_bound j
    · simp [gnorm_zero, gnorm_nonneg]

def IsDistinguished {n : ℕ} (g : TN K (n + 1)) (s : ℕ) (c : ℝ) : Prop :=
  gnorm g ≤ 1 ∧ sliceCoeff g s = 1 ∧ ∀ j > s, gnorm (sliceCoeff g j) ≤ c

lemma weierstrass_div [CompleteSpace K] {n : ℕ} {g : TN K (n + 1)} {s : ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hg : IsDistinguished g s c) (f : TN K (n + 1)) :
    ∃ (q : TN K (n + 1)) (r : Polynomial (TN K n)),
      f = q * g + polyToTN r ∧
      (∀ j ≥ s, r.coeff j = 0) ∧
      gnorm q ≤ gnorm f ∧
      gnorm (polyToTN r) ≤ gnorm f := by
  let P : Polynomial (TN K n) := ∑ j ∈ Finset.range (s + 1), Polynomial.monomial j (sliceCoeff g j)
  have hP_coeff : ∀ j, P.coeff j = if j ≤ s then sliceCoeff g j else 0 := by
    intro j
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ≤ s
    · rw [if_pos hj, Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    · rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro i hi
      have := Finset.mem_range.mp hi
      have hne : i ≠ j := by omega
      simp [hne]
  have hP_deg : P.natDegree = s := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hP_coeff j, if_neg (by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hP_coeff s, if_pos le_rfl, hg.2.1]
      exact one_ne_zero
  have hPm : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_coeff s, if_pos le_rfl, hg.2.1]
  have hPn : ∀ j, gnorm (P.coeff j) ≤ 1 := by
    intro j
    rw [hP_coeff j]
    split_ifs
    · exact (gnorm_sliceCoeff_le g j).trans hg.1
    · simp [gnorm_zero]
  let R : TN K (n + 1) := g - polyToTN P
  have hR_norm : gnorm R ≤ c := by
    apply gnorm_le_of_sliceCoeff_le R hc0
    intro j
    rw [sliceCoeff_sub, sliceCoeff_polyToTN, hP_coeff j]
    split_ifs with hj
    · simp [gnorm_zero, hc0]
    · rw [sub_zero]
      exact hg.2.2 j (not_le.mp hj)
  have hdiv_step : ∀ x : TN K (n + 1), ∃ p : TN K (n + 1) × Polynomial (TN K n),
      x = p.1 * polyToTN P + polyToTN p.2 ∧
      (∀ j ≥ s, p.2.coeff j = 0) ∧
      gnorm p.1 ≤ gnorm x ∧
      gnorm (polyToTN p.2) ≤ gnorm x := by
    intro x
    obtain ⟨q, r, h1, h2, h3, h4⟩ := weierstrass_div_monic hPm hPn x
    rw [hP_deg] at h2
    exact ⟨(q, r), h1, h2, h3, h4⟩
  choose stepFn hstep using hdiv_step
  let seqF : ℕ → TN K (n + 1) := Nat.rec f (fun _ x => -((stepFn x).1 * R))
  let seqQ : ℕ → TN K (n + 1) := fun m => (stepFn (seqF m)).1
  let seqR : ℕ → Polynomial (TN K n) := fun m => (stepFn (seqF m)).2
  have hseqF_bound : ∀ m, gnorm (seqF m) ≤ c ^ m * gnorm f := by
    intro m
    induction m with
    | zero => simp [seqF]
    | succ m ih =>
      change gnorm (-((stepFn (seqF m)).1 * R)) ≤ _
      rw [gnorm_neg, gnorm_mul]
      calc gnorm (stepFn (seqF m)).1 * gnorm R
          ≤ gnorm (seqF m) * c :=
            mul_le_mul (hstep (seqF m)).2.2.1 hR_norm (gnorm_nonneg _) (gnorm_nonneg _)
        _ ≤ (c ^ m * gnorm f) * c :=
            mul_le_mul_of_nonneg_right ih hc0
        _ = c ^ (m + 1) * gnorm f := by ring
  have hc_tend : Tendsto (fun m : ℕ => c ^ m * gnorm f) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const (gnorm f)
  have hq_tend : Tendsto (fun m => gnorm (seqQ m)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => gnorm_nonneg _)
      (fun m => (hstep (seqF m)).2.2.1.trans (hseqF_bound m)) hc_tend
  obtain ⟨q, hq_sum, hq_bound⟩ := exists_tsum_tate seqQ hq_tend
  have hr_tend : Tendsto (fun m => gnorm (polyToTN (seqR m))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => gnorm_nonneg _)
      (fun m => (hstep (seqF m)).2.2.2.trans (hseqF_bound m)) hc_tend
  obtain ⟨rT, hrT_sum, hrT_bound⟩ := exists_tsum_tate (fun m => polyToTN (seqR m)) hr_tend
  have hrT_hi : ∀ j ≥ s, sliceCoeff rT j = 0 := by
    intro j hj
    ext u
    have hs1 := hrT_sum (snocFinsupp u j)
    have hzero : ∀ m, coeff (snocFinsupp u j) (polyToTN (seqR m)).1 = 0 := by
      intro m
      have := congr_arg (fun a : TN K n => coeff u a.1) (sliceCoeff_polyToTN (seqR m) j)
      simp only [coeff_sliceCoeff] at this
      rw [this, (hstep (seqF m)).2.1 j hj]
      simp
    simp_rw [hzero] at hs1
    simpa using hs1.unique hasSum_zero
  let r : Polynomial (TN K n) := ∑ j ∈ Finset.range s, Polynomial.monomial j (sliceCoeff rT j)
  have hr_coeff : ∀ j, r.coeff j = if j < s then sliceCoeff rT j else 0 := by
    intro j
    simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j < s
    · rw [if_pos hj, Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exfalso; exact h (Finset.mem_range.mpr hj)
    · rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro i hi
      have := Finset.mem_range.mp hi
      have hne : i ≠ j := by omega
      simp [hne]
  have hr_eq : polyToTN r = rT := by
    apply ext_sliceCoeff
    intro j
    rw [sliceCoeff_polyToTN, hr_coeff j]
    split_ifs with hj
    · rfl
    · exact (hrT_hi j (not_lt.mp hj)).symm
  refine ⟨q, r, ?_, ?_, ?_, ?_⟩
  · rw [hr_eq]
    ext t
    have hmul_sum : HasSum (fun m => coeff t (seqQ m * g).1) (coeff t (q * g).1) := by
      rw [Subalgebra.coe_mul, coeff_mul]
      have h1 : HasSum (fun m => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t,
          coeff p.1 (seqQ m).1 * coeff p.2 g.1)
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal t, coeff p.1 q.1 * coeff p.2 g.1) :=
        hasSum_sum fun p _ => (hq_sum p.1).mul_right _
      simpa only [Subalgebra.coe_mul, coeff_mul] using h1
    have hcomb := hmul_sum.add (hrT_sum t)
    have hstep_eq : ∀ m, coeff t (seqQ m * g).1 + coeff t (polyToTN (seqR m)).1 =
        coeff t (seqF m).1 - coeff t (seqF (m + 1)).1 := by
      intro m
      have h1 : seqQ m * g + polyToTN (seqR m) = seqF m - seqF (m + 1) := by
        have hPR : g = polyToTN P + R := by simp [R]
        have hstepm := (hstep (seqF m)).1
        change seqQ m * g + polyToTN (seqR m) = seqF m - (-(seqQ m * R))
        rw [hPR, sub_neg_eq_add]
        calc seqQ m * (polyToTN P + R) + polyToTN (seqR m)
            = (seqQ m * polyToTN P + polyToTN (seqR m)) + seqQ m * R := by ring
          _ = seqF m + seqQ m * R := by rw [← hstepm]
      rw [← map_add, ← Subalgebra.coe_add, h1, Subalgebra.coe_sub, map_sub]
    simp_rw [hstep_eq] at hcomb
    have htel : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N,
        (coeff t (seqF m).1 - coeff t (seqF (m + 1)).1)) atTop (𝓝 (coeff t f.1)) := by
      have hsum_eq : ∀ N : ℕ, ∑ m ∈ Finset.range N,
          (coeff t (seqF m).1 - coeff t (seqF (m + 1)).1) =
          coeff t f.1 - coeff t (seqF N).1 := by
        intro N
        induction N with
        | zero => simp [seqF]
        | succ N ih => rw [Finset.sum_range_succ, ih]; ring
      simp_rw [hsum_eq]
      have h0 : Tendsto (fun N => coeff t (seqF N).1) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact squeeze_zero (fun _ => norm_nonneg _)
          (fun m => (norm_coeff_le_gnorm (seqF m) t).trans (hseqF_bound m)) hc_tend
      simpa using tendsto_const_nhds.sub h0
    have heq := tendsto_nhds_unique htel hcomb.tendsto_sum_nat
    simpa [Subalgebra.coe_add, map_add] using heq
  · intro j hj
    rw [hr_coeff j, if_neg (not_lt.mpr hj)]
  · refine hq_bound (gnorm f) (gnorm_nonneg f) fun m => ?_
    have hc_pow : c ^ m ≤ 1 := pow_le_one₀ hc0 hc1.le
    exact ((hstep (seqF m)).2.2.1.trans (hseqF_bound m)).trans
      ((mul_le_mul_of_nonneg_right hc_pow (gnorm_nonneg f)).trans (by simp))
  · rw [hr_eq]
    refine hrT_bound (gnorm f) (gnorm_nonneg f) fun m => ?_
    have hc_pow : c ^ m ≤ 1 := pow_le_one₀ hc0 hc1.le
    exact ((hstep (seqF m)).2.2.2.trans (hseqF_bound m)).trans
      ((mul_le_mul_of_nonneg_right hc_pow (gnorm_nonneg f)).trans (by simp))

lemma exists_max_sliceCoeff_eq_gnorm {n : ℕ} {q : TN K (n + 1)} (hq : q ≠ 0) :
    ∃ j0 : ℕ, gnorm (sliceCoeff q j0) = gnorm q ∧
      ∀ j > j0, gnorm (sliceCoeff q j) < gnorm q := by
  have hpos : 0 < gnorm q := (gnorm_pos_iff q).mpr hq
  have hfin : { t : Fin (n + 1) →₀ ℕ | gnorm q ≤ ‖coeff t q.1‖ }.Finite :=
    finite_norm_ge q hpos
  obtain ⟨t0, ht0⟩ := exists_coeff_eq_gnorm q
  have hne : hfin.toFinset.Nonempty := ⟨t0, hfin.mem_toFinset.mpr ht0.ge⟩
  obtain ⟨tm, htm, hmax⟩ := hfin.toFinset.exists_max_image (fun t => t (Fin.last n)) hne
  refine ⟨tm (Fin.last n), ?_, ?_⟩
  · apply le_antisymm (gnorm_sliceCoeff_le q _)
    have h1 := hfin.mem_toFinset.mp htm
    have h2 : ‖coeff tm q.1‖ ≤ gnorm (sliceCoeff q (tm (Fin.last n))) := by
      have := norm_coeff_le_gnorm (sliceCoeff q (tm (Fin.last n))) (initFinsupp tm)
      simpa using this
    exact h1.trans h2
  · intro j hj
    obtain ⟨u, hu⟩ := exists_coeff_eq_gnorm (sliceCoeff q j)
    rw [← hu, coeff_sliceCoeff]
    by_contra hge
    push Not at hge
    have hmem : snocFinsupp u j ∈ hfin.toFinset := hfin.mem_toFinset.mpr hge
    have hle := hmax (snocFinsupp u j) hmem
    simp at hle
    omega

lemma gnorm_sliceCoeff_mul_distinguished {n : ℕ} {g : TN K (n + 1)} {s : ℕ} {c : ℝ}
    (hc1 : c < 1) (hg : IsDistinguished g s c) {q : TN K (n + 1)} (hq : q ≠ 0) :
    ∃ j0 : ℕ, gnorm (sliceCoeff (q * g) (j0 + s)) = gnorm q := by
  obtain ⟨j0, hj0_eq, hj0_max⟩ := exists_max_sliceCoeff_eq_gnorm hq
  refine ⟨j0, ?_⟩
  have hpos : 0 < gnorm q := (gnorm_pos_iff q).mpr hq
  rw [sliceCoeff_mul]
  have hmem : (j0, s) ∈ Finset.HasAntidiagonal.antidiagonal (j0 + s) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hsplit :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (j0 + s), sliceCoeff q p.1 * sliceCoeff g p.2 =
      sliceCoeff q j0 * sliceCoeff g s +
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (j0 + s)).erase (j0, s),
        sliceCoeff q p.1 * sliceCoeff g p.2 :=
    (Finset.add_sum_erase _ _ hmem).symm
  rw [hsplit, hg.2.1, mul_one]
  have hrest_lt : gnorm (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (j0 + s)).erase (j0, s),
      sliceCoeff q p.1 * sliceCoeff g p.2) < gnorm q := by
    have hterm : ∀ p ∈ (Finset.HasAntidiagonal.antidiagonal (j0 + s)).erase (j0, s),
        gnorm (sliceCoeff q p.1 * sliceCoeff g p.2) < gnorm q := by
      intro p hp
      have hne : p ≠ (j0, s) := (Finset.mem_erase.mp hp).1
      have hsum : p.1 + p.2 = j0 + s :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      rw [gnorm_mul]
      by_cases hgt : p.1 > j0
      · have h1 := hj0_max p.1 hgt
        have h2 : gnorm (sliceCoeff g p.2) ≤ 1 := (gnorm_sliceCoeff_le g p.2).trans hg.1
        calc gnorm (sliceCoeff q p.1) * gnorm (sliceCoeff g p.2)
            ≤ gnorm (sliceCoeff q p.1) * 1 := mul_le_mul_of_nonneg_left h2 (gnorm_nonneg _)
          _ = gnorm (sliceCoeff q p.1) := mul_one _
          _ < gnorm q := h1
      · have hlt : p.1 < j0 := by
          have hle : p.1 ≤ j0 := not_lt.mp hgt
          rcases hle.eq_or_lt with heq | hlt
          · exfalso; apply hne; ext
            · exact heq
            · omega
          · exact hlt
        have hp2 : p.2 > s := by omega
        have h1 : gnorm (sliceCoeff q p.1) ≤ gnorm q := gnorm_sliceCoeff_le q p.1
        have h2 : gnorm (sliceCoeff g p.2) ≤ c := hg.2.2 p.2 hp2
        calc gnorm (sliceCoeff q p.1) * gnorm (sliceCoeff g p.2)
            ≤ gnorm q * c := mul_le_mul h1 h2 (gnorm_nonneg _) (gnorm_nonneg _)
          _ < gnorm q * 1 := mul_lt_mul_of_pos_left hc1 hpos
          _ = gnorm q := mul_one _
    rcases ((Finset.HasAntidiagonal.antidiagonal (j0 + s)).erase (j0, s)).eq_empty_or_nonempty with
      hempty | hne
    · rw [hempty, Finset.sum_empty, gnorm_zero]; exact hpos
    · have hle : gnorm (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (j0 + s)).erase (j0, s),
          sliceCoeff q p.1 * sliceCoeff g p.2) ≤
          ((Finset.HasAntidiagonal.antidiagonal (j0 + s)).erase (j0, s)).sup' hne
            (fun p => gnorm (sliceCoeff q p.1 * sliceCoeff g p.2)) :=
        MvPowerSeries.Finset.Nonempty.map_sum_le_sup'_map gnorm hne _ gnorm_add_le_max
      exact hle.trans_lt ((Finset.sup'_lt_iff hne).mpr hterm)
  apply le_antisymm
  · exact (gnorm_add_le_max _ _).trans (max_le hj0_eq.le hrest_lt.le)
  · by_contra hlt
    push Not at hlt
    have hsub := gnorm_sub_le_max
      (sliceCoeff q j0 + ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (j0 + s)).erase (j0, s),
        sliceCoeff q p.1 * sliceCoeff g p.2)
      (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (j0 + s)).erase (j0, s),
        sliceCoeff q p.1 * sliceCoeff g p.2)
    rw [add_sub_cancel_right, hj0_eq] at hsub
    have := hsub.trans_lt (max_lt hlt hrest_lt)
    exact lt_irrefl _ this

lemma weierstrass_div_unique {n : ℕ} {g : TN K (n + 1)} {s : ℕ} {c : ℝ}
    (hc1 : c < 1) (hg : IsDistinguished g s c)
    {q1 q2 : TN K (n + 1)} {r1 r2 : Polynomial (TN K n)}
    (heq : q1 * g + polyToTN r1 = q2 * g + polyToTN r2)
    (hr1 : ∀ j ≥ s, r1.coeff j = 0) (hr2 : ∀ j ≥ s, r2.coeff j = 0) :
    q1 = q2 ∧ r1 = r2 := by
  have hdiff : (q1 - q2) * g = polyToTN (r2 - r1) := by
    rw [sub_mul, polyToTN_sub]
    linear_combination heq
  have hq : q1 = q2 := by
    by_contra hne
    have hsub : q1 - q2 ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨j0, hj0⟩ := gnorm_sliceCoeff_mul_distinguished hc1 hg hsub
    rw [hdiff, sliceCoeff_polyToTN, Polynomial.coeff_sub,
      hr2 (j0 + s) (Nat.le_add_left s j0), hr1 (j0 + s) (Nat.le_add_left s j0),
      sub_zero, gnorm_zero] at hj0
    exact hsub ((gnorm_eq_zero_iff _).mp hj0.symm)
  subst hq
  refine ⟨rfl, ?_⟩
  have hr : polyToTN r1 = polyToTN r2 := add_left_cancel heq
  apply Polynomial.ext
  intro j
  have := congr_arg (fun x => sliceCoeff x j) hr
  simpa [sliceCoeff_polyToTN] using this

lemma weierstrass_prep [CompleteSpace K] {n : ℕ} {g : TN K (n + 1)} {s : ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hg : IsDistinguished g s c) :
    ∃ (u : (TN K (n + 1))ˣ) (W : Polynomial (TN K n)),
      W.Monic ∧ W.natDegree = s ∧ (∀ j, gnorm (W.coeff j) ≤ 1) ∧
      polyToTN W = (u : TN K (n + 1)) * g := by
  let Xs : TN K (n + 1) := (tateVar K (n + 1) (Fin.last n)) ^ s
  have hXs_norm : gnorm Xs ≤ 1 := by
    rw [gnorm_pow, gnorm_tateVar, one_pow]
  obtain ⟨q, r, hdiv, hr_deg, hq_norm, hr_norm⟩ := weierstrass_div hc0 hc1 hg Xs
  let W : Polynomial (TN K n) := Polynomial.X ^ s - r
  have hW_coeff : ∀ j, W.coeff j = (if j = s then 1 else 0) - r.coeff j := by
    intro j
    simp [W, Polynomial.coeff_X_pow]
  have hW_deg : W.natDegree = s := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hW_coeff j, if_neg (by omega), hr_deg j (by omega), sub_zero]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hW_coeff s, if_pos rfl, hr_deg s le_rfl, sub_zero]
      exact one_ne_zero
  have hWm : W.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hW_deg, hW_coeff s, if_pos rfl,
      hr_deg s le_rfl, sub_zero]
  have hWn : ∀ j, gnorm (W.coeff j) ≤ 1 := by
    intro j
    rw [hW_coeff j]
    refine (gnorm_sub_le_max _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp [gnorm_one, gnorm_zero]
    · exact ((gnorm_polyToTN_le_iff r (gnorm_nonneg Xs)).mp hr_norm j).trans hXs_norm
  have hW_eq : polyToTN W = q * g := by
    have hpoly : polyToTN W = Xs - polyToTN r := by
      change polyToTN (Polynomial.X ^ s - r) = _
      rw [polyToTN_sub, polyToTN_pow, polyToTN_X]
    rw [hpoly]
    linear_combination hdiv
  have hq_unit : gnorm (q - 1) < 1 := by
    have hle1 : gnorm (q - 1) ≤ 1 :=
      (gnorm_sub_le_max q 1).trans (max_le (hq_norm.trans hXs_norm) (by simp [gnorm_one]))
    by_contra hge
    push Not at hge
    have heq1 : gnorm (q - 1) = 1 := le_antisymm hle1 hge
    have hne : q - 1 ≠ 0 := by
      intro h0; rw [h0, gnorm_zero] at heq1; linarith
    obtain ⟨j0, hj0⟩ := gnorm_sliceCoeff_mul_distinguished hc1 hg hne
    rw [heq1] at hj0
    have hmul : (q - 1) * g = polyToTN W - g := by rw [sub_mul, one_mul, hW_eq]
    rw [hmul, sliceCoeff_sub, sliceCoeff_polyToTN] at hj0
    by_cases hj00 : j0 = 0
    · subst hj00
      simp only [zero_add] at hj0
      rw [hW_coeff s, if_pos rfl, hr_deg s le_rfl, sub_zero, hg.2.1, sub_self, gnorm_zero] at hj0
      linarith
    · have hgt : j0 + s > s := by omega
      rw [hW_coeff (j0 + s), if_neg (by omega), hr_deg (j0 + s) (by omega),
        sub_zero, zero_sub, gnorm_neg] at hj0
      have hle_c := hg.2.2 (j0 + s) hgt
      linarith
  have hu : IsUnit q := by
    have hq1 : q = 1 + (q - 1) := by ring
    rw [hq1]
    exact isUnit_one_add_of_gnorm_lt_one hq_unit
  obtain ⟨u, hu_eq⟩ := hu
  exact ⟨u, W, hWm, hW_deg, hWn, by rw [hu_eq, hW_eq]⟩

noncomputable def quotientPolyEquivTN [CompleteSpace K] {n : ℕ}
    {W : Polynomial (TN K n)} (hWm : W.Monic) (hWn : ∀ j, gnorm (W.coeff j) ≤ 1) :
    (Polynomial (TN K n) ⧸ (Ideal.span {W} : Ideal (Polynomial (TN K n)))) ≃ₐ[K]
      (TN K (n + 1) ⧸ (Ideal.span {polyToTN W} : Ideal (TN K (n + 1)))) := by
  let φ : Polynomial (TN K n) →ₐ[K] TN K (n + 1) ⧸ Ideal.span {polyToTN W} :=
    (Ideal.Quotient.mkₐ K (Ideal.span {polyToTN W})).comp polyToTN
  have hker : Ideal.span {W} ≤ RingHom.ker φ.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change Ideal.Quotient.mk (Ideal.span {polyToTN W}) (polyToTN W) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let ψ : (Polynomial (TN K n) ⧸ Ideal.span {W}) →ₐ[K]
      (TN K (n + 1) ⧸ Ideal.span {polyToTN W}) :=
    Ideal.Quotient.liftₐ (Ideal.span {W}) φ hker
  have hdist : IsDistinguished (polyToTN W) W.natDegree 0 := by
    refine ⟨(gnorm_polyToTN_le_iff W zero_le_one).mpr hWn, ?_, ?_⟩
    · rw [sliceCoeff_polyToTN, ← Polynomial.leadingCoeff, hWm.leadingCoeff]
    · intro j hj
      rw [sliceCoeff_polyToTN, Polynomial.coeff_eq_zero_of_natDegree_lt hj, gnorm_zero]
  refine AlgEquiv.ofBijective ψ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hmem : polyToTN P ∈ Ideal.span {polyToTN W} :=
      Ideal.Quotient.eq_zero_iff_mem.mp hx
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    let R := P %ₘ W
    let Q := P /ₘ W
    have hPR : P = Q * W + R := by
      rw [add_comm, mul_comm]
      exact (Polynomial.modByMonic_add_div P W).symm
    have hR_deg : ∀ j ≥ W.natDegree, R.coeff j = 0 := by
      intro j hj
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hlt := Polynomial.degree_modByMonic_lt P hWm
        rw [Polynomial.degree_eq_natDegree hR0,
          Polynomial.degree_eq_natDegree hWm.ne_zero] at hlt
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (Nat.cast_lt.mp hlt) hj)
    have heq : polyToTN Q * polyToTN W + polyToTN R = q * polyToTN W + polyToTN 0 := by
      rw [map_zero, add_zero, ← map_mul, ← map_add, ← hPR, hq, mul_comm]
    have huniq := weierstrass_div_unique (c := 0) zero_lt_one hdist heq hR_deg
      (fun j _ => by simp)
    have hR0 : R = 0 := huniq.2
    have hP_mem : P ∈ Ideal.span {W} := by
      rw [Ideal.mem_span_singleton, hPR, hR0, add_zero, mul_comm]
      exact dvd_mul_right W Q
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hP_mem
  · intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨q, r, hdiv, _, _, _⟩ := weierstrass_div_monic hWm hWn f
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    change Ideal.Quotient.mk (Ideal.span {polyToTN W}) (polyToTN r) =
      Ideal.Quotient.mk (Ideal.span {polyToTN W}) f
    rw [Ideal.Quotient.eq, hdiv]
    have hsub : polyToTN r - (q * polyToTN W + polyToTN r) = (-q) * polyToTN W := by ring
    rw [hsub, Ideal.mem_span_singleton, mul_comm]
    exact dvd_mul_right (polyToTN W) (-q)

end Weierstrass

section NagataAndStructure

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def unitBallPS (m : ℕ) : Subring (MvPowerSeries (Fin m) K) where
  carrier := { f | ∀ t, ‖coeff t f‖ ≤ 1 }
  zero_mem' t := by simp
  one_mem' t := by
    by_cases ht : t = 0
    · subst ht; simp
    · simp [coeff_one, ht]
  add_mem' {f g} hf hg t := by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf t) (hg t))
  neg_mem' {f} hf t := by
    rw [map_neg, norm_neg]
    exact hf t
  mul_mem' {f g} hf hg t := by
    rw [coeff_mul]
    rcases (Finset.HasAntidiagonal.antidiagonal t).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty, norm_zero]; exact zero_le_one
    · refine (MvPowerSeries.Finset.Nonempty.map_sum_le_sup'_map norm hne _
        IsUltrametricDist.norm_add_le_max).trans ?_
      refine Finset.sup'_le hne _ fun p _ => ?_
      rw [norm_mul]
      exact (mul_le_mul (hf p.1) (hg p.2) (norm_nonneg _) zero_le_one).trans (by norm_num)

lemma X_mem_unitBallPS {m : ℕ} (i : Fin m) :
    (X i : MvPowerSeries (Fin m) K) ∈ unitBallPS (K := K) m := by
  intro t
  rw [coeff_X]
  split_ifs <;> simp

lemma C_mem_unitBallPS {m : ℕ} {a : K} (ha : ‖a‖ ≤ 1) :
    (C a : MvPowerSeries (Fin m) K) ∈ unitBallPS (K := K) m := by
  intro t
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

def isPolyPS (m : ℕ) : Subring (MvPowerSeries (Fin m) K) where
  carrier := { f | (fun t => coeff t f).HasFiniteSupport }
  zero_mem' := by
    change { t | coeff t (0 : MvPowerSeries (Fin m) K) ≠ 0 }.Finite
    simp
  one_mem' := by
    change { t | coeff t (1 : MvPowerSeries (Fin m) K) ≠ 0 }.Finite
    refine (Set.finite_singleton (0 : Fin m →₀ ℕ)).subset fun t ht => ?_
    simp only [Set.mem_ofPred_eq, coeff_one] at ht
    by_contra hne
    exact ht (if_neg hne)
  add_mem' {f g} hf hg := by
    change { t | coeff t (f + g) ≠ 0 }.Finite
    refine (hf.union hg).subset fun t ht => ?_
    simp only [Set.mem_ofPred_eq, map_add] at ht
    by_contra hnot
    rw [Set.mem_union] at hnot
    push Not at hnot
    have h1 : coeff t f = 0 := Classical.not_not.mp hnot.1
    have h2 : coeff t g = 0 := Classical.not_not.mp hnot.2
    exact ht (by rw [h1, h2, add_zero])
  neg_mem' {f} hf := by
    change { t | coeff t (-f) ≠ 0 }.Finite
    have heq : { t | coeff t (-f) ≠ 0 } = { t | coeff t f ≠ 0 } := by
      ext t; simp [map_neg]
    rw [heq]; exact hf
  mul_mem' {f g} hf hg := by
    change { t | coeff t (f * g) ≠ 0 }.Finite
    refine ((hf.prod hg).image (fun p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) => p.1 + p.2)).subset
      fun t ht => ?_
    simp only [Set.mem_ofPred_eq, coeff_mul] at ht
    obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp_mem
    exact ⟨p, ⟨left_ne_zero_of_mul hp_ne, right_ne_zero_of_mul hp_ne⟩, hsum⟩

omit [IsUltrametricDist K] in
lemma X_mem_isPolyPS {m : ℕ} (i : Fin m) :
    (X i : MvPowerSeries (Fin m) K) ∈ isPolyPS (K := K) m := by
  change { t | coeff t (X i : MvPowerSeries (Fin m) K) ≠ 0 }.Finite
  refine (Set.finite_singleton (Finsupp.single i 1)).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq, coeff_X] at ht
  by_contra hne
  exact ht (if_neg hne)

omit [IsUltrametricDist K] in
lemma C_mem_isPolyPS {m : ℕ} (a : K) :
    (C a : MvPowerSeries (Fin m) K) ∈ isPolyPS (K := K) m := by
  change { t | coeff t (C a : MvPowerSeries (Fin m) K) ≠ 0 }.Finite
  refine (Set.finite_singleton (0 : Fin m →₀ ℕ)).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq, coeff_C] at ht
  by_contra hne
  exact ht (if_neg hne)

lemma norm_finsum_le_of_forall_le {ι : Type*} {u : ι → K} {M : ℝ} (hM : 0 ≤ M)
    (hfin : u.HasFiniteSupport) (hle : ∀ i, ‖u i‖ ≤ M) :
    ‖finsum u‖ ≤ M := by
  rw [finsum_eq_sum u hfin]
  rcases hfin.toFinset.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.sum_empty, norm_zero]; exact hM
  · refine (MvPowerSeries.Finset.Nonempty.map_sum_le_sup'_map norm hne u
      IsUltrametricDist.norm_add_le_max).trans ?_
    exact Finset.sup'_le hne _ fun i _ => hle i

lemma subst_mem_tate {m : ℕ} {a : Fin m → MvPowerSeries (Fin m) K}
    (ha_ball : ∀ i, a i ∈ unitBallPS (K := K) m)
    (ha_poly : ∀ i, a i ∈ isPolyPS (K := K) m)
    (ha0 : ∀ i, constantCoeff (a i) = 0)
    (f : TN K m) :
    subst a f.1 ∈ TateAlgebra K m ∧
      ∀ e, ‖coeff e (subst a f.1)‖ ≤ gnorm f := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have hP_ball : ∀ d : Fin m →₀ ℕ, d.prod (fun s k => (a s) ^ k) ∈ unitBallPS (K := K) m := by
    intro d
    exact Subring.prod_mem _ fun s _ => Subring.pow_mem _ (ha_ball s) _
  have hP_poly : ∀ d : Fin m →₀ ℕ, d.prod (fun s k => (a s) ^ k) ∈ isPolyPS (K := K) m := by
    intro d
    exact Subring.prod_mem _ fun s _ => Subring.pow_mem _ (ha_poly s) _
  have hbound : ∀ e, ‖coeff e (subst a f.1)‖ ≤ gnorm f := by
    intro e
    rw [coeff_subst ha f.1 e]
    refine norm_finsum_le_of_forall_le (gnorm_nonneg f) (coeff_subst_finite ha f.1 e) fun d => ?_
    simp only [smul_eq_mul, norm_mul]
    exact (mul_le_mul (norm_coeff_le_gnorm f d) (hP_ball d e) (norm_nonneg _)
      (gnorm_nonneg f)).trans (by simp)
  refine ⟨?_, hbound⟩
  rw [mem_tate_iff, Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  have hF : { d : Fin m →₀ ℕ | ε / 2 ≤ ‖coeff d f.1‖ }.Finite := finite_norm_ge f (half_pos hε)
  have hE : (⋃ d ∈ hF.toFinset, { e : Fin m →₀ ℕ |
      coeff e (d.prod fun s k => (a s) ^ k) ≠ 0 }).Finite :=
    hF.toFinset.finite_toSet.biUnion fun d _ => hP_poly d
  refine hE.subset fun e he => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
    not_lt] at he
  by_contra hnot
  have hle : ‖coeff e (subst a f.1)‖ ≤ ε / 2 := by
    rw [coeff_subst ha f.1 e]
    refine norm_finsum_le_of_forall_le (half_pos hε).le (coeff_subst_finite ha f.1 e) fun d => ?_
    simp only [smul_eq_mul, norm_mul]
    by_cases hd : coeff e (d.prod fun s k => (a s) ^ k) = 0
    · rw [hd, norm_zero, mul_zero]; exact (half_pos hε).le
    · have hd_not : d ∉ hF.toFinset := by
        intro hmem
        exact hnot (Set.mem_biUnion hmem hd)
      have hd_lt : ‖coeff d f.1‖ < ε / 2 := by
        by_contra hge
        push Not at hge
        exact hd_not (hF.mem_toFinset.mpr hge)
      exact (mul_le_mul hd_lt.le (hP_ball d e) (norm_nonneg _) (half_pos hε).le).trans (by simp)
  linarith [half_lt_self hε]

noncomputable def substTateAlgHom {m : ℕ} {a : Fin m → MvPowerSeries (Fin m) K}
    (ha_ball : ∀ i, a i ∈ unitBallPS (K := K) m)
    (ha_poly : ∀ i, a i ∈ isPolyPS (K := K) m)
    (ha0 : ∀ i, constantCoeff (a i) = 0) :
    TN K m →ₐ[K] TN K m :=
  let ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  { toFun := fun f => ⟨subst a f.1, (subst_mem_tate ha_ball ha_poly ha0 f).1⟩
    map_one' := by
      ext e
      change coeff e (subst a (1 : MvPowerSeries (Fin m) K)) = coeff e 1
      rw [← coe_substAlgHom (R := K) ha, map_one]
    map_mul' := fun f g => by
      ext e
      change coeff e (subst a (f.1 * g.1)) = coeff e (subst a f.1 * subst a g.1)
      rw [← coe_substAlgHom (R := K) ha, map_mul]
    map_zero' := by
      ext e
      change coeff e (subst a (0 : MvPowerSeries (Fin m) K)) = coeff e 0
      rw [← coe_substAlgHom (R := K) ha, map_zero]
    map_add' := fun f g => by
      ext e
      change coeff e (subst a (f.1 + g.1)) = coeff e (subst a f.1 + subst a g.1)
      rw [← coe_substAlgHom (R := K) ha, map_add]
    commutes' := fun r => by
      ext e
      change coeff e (subst a (C r)) = coeff e (C r)
      rw [subst_C] }

lemma gnorm_substTateAlgHom_le {m : ℕ} {a : Fin m → MvPowerSeries (Fin m) K}
    (ha_ball : ∀ i, a i ∈ unitBallPS (K := K) m)
    (ha_poly : ∀ i, a i ∈ isPolyPS (K := K) m)
    (ha0 : ∀ i, constantCoeff (a i) = 0) (f : TN K m) :
    gnorm (substTateAlgHom ha_ball ha_poly ha0 f) ≤ gnorm f := by
  rw [gnorm_le_iff _ (gnorm_nonneg f)]
  exact (subst_mem_tate ha_ball ha_poly ha0 f).2

noncomputable def nagataTuple {n : ℕ} (M : ℕ) (sgn : K) :
    Fin (n + 1) → MvPowerSeries (Fin (n + 1)) K :=
  Fin.lastCases (X (Fin.last n))
    (fun i => X (Fin.castSucc i) + C sgn * (X (Fin.last n)) ^ (M ^ (i.val + 1)))

lemma nagataTuple_ball {n : ℕ} (M : ℕ) {sgn : K} (hsgn : ‖sgn‖ ≤ 1) (i : Fin (n + 1)) :
    nagataTuple (K := K) M sgn i ∈ unitBallPS (K := K) (n + 1) := by
  refine Fin.lastCases ?_ ?_ i
  · simp only [nagataTuple, Fin.lastCases_last]; exact X_mem_unitBallPS _
  · intro k
    simp only [nagataTuple, Fin.lastCases_castSucc]
    exact Subring.add_mem _ (X_mem_unitBallPS _)
      (Subring.mul_mem _ (C_mem_unitBallPS hsgn) (Subring.pow_mem _ (X_mem_unitBallPS _) _))

omit [IsUltrametricDist K] in
lemma nagataTuple_poly {n : ℕ} (M : ℕ) (sgn : K) (i : Fin (n + 1)) :
    nagataTuple (K := K) M sgn i ∈ isPolyPS (K := K) (n + 1) := by
  refine Fin.lastCases ?_ ?_ i
  · simp only [nagataTuple, Fin.lastCases_last]; exact X_mem_isPolyPS _
  · intro k
    simp only [nagataTuple, Fin.lastCases_castSucc]
    exact Subring.add_mem _ (X_mem_isPolyPS _)
      (Subring.mul_mem _ (C_mem_isPolyPS sgn) (Subring.pow_mem _ (X_mem_isPolyPS _) _))

omit [IsUltrametricDist K] in
lemma nagataTuple_constZero {n : ℕ} {M : ℕ} (hM : 1 ≤ M) (sgn : K) (i : Fin (n + 1)) :
    constantCoeff (nagataTuple (K := K) M sgn i) = 0 := by
  refine Fin.lastCases ?_ ?_ i
  · simp [nagataTuple]
  · intro k
    simp only [nagataTuple, Fin.lastCases_castSucc, map_add, constantCoeff_X, map_mul,
      constantCoeff_C, map_pow, zero_add]
    have hpow : M ^ (k.val + 1) ≠ 0 := by
      have : 0 < M ^ (k.val + 1) := pow_pos (by omega) _
      omega
    rw [zero_pow hpow, mul_zero]

noncomputable def nagataEquiv {n : ℕ} {M : ℕ} (hM : 1 ≤ M) :
    TN K (n + 1) ≃ₐ[K] TN K (n + 1) :=
  let fwd := substTateAlgHom (nagataTuple_ball (K := K) M (by simp : ‖(1 : K)‖ ≤ 1))
    (nagataTuple_poly (K := K) M 1) (nagataTuple_constZero hM 1)
  let bwd := substTateAlgHom (nagataTuple_ball (K := K) M (by simp : ‖(-1 : K)‖ ≤ 1))
    (nagataTuple_poly (K := K) M (-1)) (nagataTuple_constZero hM (-1))
  have ha1 : HasSubst (nagataTuple (K := K) M 1) :=
    hasSubst_of_constantCoeff_zero (nagataTuple_constZero hM 1)
  have ha2 : HasSubst (nagataTuple (K := K) M (-1)) :=
    hasSubst_of_constantCoeff_zero (nagataTuple_constZero hM (-1))
  have hcomp : ∀ (s1 s2 : K), s1 + s2 = 0 →
      ∀ (h1 : HasSubst (nagataTuple (K := K) M s1))
        (h2 : HasSubst (nagataTuple (K := K) M s2))
        (f : MvPowerSeries (Fin (n + 1)) K),
        subst (nagataTuple M s2) (subst (nagataTuple M s1) f) = f := by
    intro s1 s2 hs h1 h2 f
    rw [subst_comp_subst_apply h1 h2 f]
    have hfun : (fun s : Fin (n + 1) => subst (nagataTuple (K := K) M s2)
        (nagataTuple (K := K) M s1 s)) = (X : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) K) := by
      funext s
      refine Fin.lastCases ?_ ?_ s
      · simp [nagataTuple, subst_X h2]
      · intro k
        simp only [nagataTuple, Fin.lastCases_castSucc]
        rw [← coe_substAlgHom (R := K) h2, map_add, map_mul, map_pow,
          substAlgHom_X h2, substAlgHom_X h2]
        simp only [nagataTuple, Fin.lastCases_castSucc, Fin.lastCases_last,
          coe_substAlgHom (R := K) h2, subst_C]
        have : C s2 * X (Fin.last n) ^ M ^ (k.val + 1) + C s1 * X (Fin.last n) ^ M ^ (k.val + 1) =
            C (s2 + s1) * X (Fin.last n) ^ M ^ (k.val + 1) := by rw [map_add]; ring
        rw [add_assoc, this, add_comm s2 s1, hs, map_zero, zero_mul, add_zero]
    rw [hfun, ← map_algebraMap_eq_subst_X]
    simp
  AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.ext fun f => Subtype.ext <| hcomp (-1) 1 (by ring) ha2 ha1 f.1)
    (AlgHom.ext fun f => Subtype.ext <| hcomp 1 (-1) (by ring) ha1 ha2 f.1)

lemma gnorm_nagataEquiv {n : ℕ} {M : ℕ} (hM : 1 ≤ M) (f : TN K (n + 1)) :
    gnorm (nagataEquiv (K := K) hM f) = gnorm f := by
  apply le_antisymm
  · exact gnorm_substTateAlgHom_le (nagataTuple_ball (K := K) M (by simp : ‖(1 : K)‖ ≤ 1))
      (nagataTuple_poly (K := K) M 1) (nagataTuple_constZero hM 1) f
  · have h1 := gnorm_substTateAlgHom_le
      (nagataTuple_ball (K := K) M (by simp : ‖(-1 : K)‖ ≤ 1))
      (nagataTuple_poly (K := K) M (-1)) (nagataTuple_constZero hM (-1))
      (nagataEquiv hM f)
    have h2 : (substTateAlgHom (nagataTuple_ball (K := K) M (by simp : ‖(-1 : K)‖ ≤ 1))
        (nagataTuple_poly (K := K) M (-1)) (nagataTuple_constZero hM (-1)))
        (nagataEquiv hM f) = f := (nagataEquiv hM).symm_apply_apply f
    rwa [h2] at h1

def nagataWeight {n : ℕ} (M : ℕ) : Fin (n + 1) → ℕ :=
  Fin.lastCases 1 (fun i => M ^ (i.val + 1))

lemma nagataWeight_last {n : ℕ} (M : ℕ) : nagataWeight (n := n) M (Fin.last n) = 1 :=
  Fin.lastCases_last

lemma nagataWeight_castSucc {n : ℕ} (M : ℕ) (i : Fin n) :
    nagataWeight (n := n) M (Fin.castSucc i) = M ^ (i.val + 1) :=
  Fin.lastCases_castSucc i

lemma weight_nagata_eq {n : ℕ} (M : ℕ) (d : Fin (n + 1) →₀ ℕ) :
    Finsupp.weight (nagataWeight M) d =
      d (Fin.last n) + ∑ i : Fin n, d (Fin.castSucc i) * M ^ (i.val + 1) := by
  have hw : Finsupp.weight (nagataWeight M) d = ∑ j : Fin (n + 1), d j * nagataWeight M j := by
    change (Finsupp.linearCombination ℕ (nagataWeight M)) d = _
    rw [Finsupp.linearCombination_apply]
    simp [Finsupp.sum_fintype, smul_eq_mul]
  rw [hw, Fin.sum_univ_castSucc, nagataWeight_last, mul_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nagataWeight_castSucc]

lemma baseM_inj : ∀ (m : ℕ) {M : ℕ}, 2 ≤ M → ∀ (a b : Fin m → ℕ),
    (∀ i, a i < M) → (∀ i, b i < M) →
    (∑ i : Fin m, a i * M ^ i.val) = (∑ i : Fin m, b i * M ^ i.val) → a = b := by
  intro m
  induction m with
  | zero => intro _ _ a b _ _ _; ext i; exact Fin.elim0 i
  | succ m ih =>
    intro M hM a b ha hb hsum
    have hsplit : ∀ f : Fin (m + 1) → ℕ,
        ∑ i : Fin (m + 1), f i * M ^ i.val =
          f 0 + M * ∑ i : Fin m, f i.succ * M ^ i.val := by
      intro f
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit a, hsplit b] at hsum
    have h0 : a 0 = b 0 := by
      have hm1 := congr_arg (· % M) hsum
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at hm1
      exact hm1
    have hrest : ∑ i : Fin m, a i.succ * M ^ i.val = ∑ i : Fin m, b i.succ * M ^ i.val := by
      have hpos : 0 < M := by omega
      have h1 : M * ∑ i : Fin m, a i.succ * M ^ i.val = M * ∑ i : Fin m, b i.succ * M ^ i.val := by
        omega
      exact Nat.eq_of_mul_eq_mul_left hpos h1
    have htail := ih hM (fun i => a i.succ) (fun i => b i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) hrest
    ext i
    refine Fin.cases h0 (fun j => congr_fun htail j) i

lemma nagataWeight_inj {n : ℕ} {M : ℕ} (hM : 2 ≤ M) {d1 d2 : Fin (n + 1) →₀ ℕ}
    (hd1 : ∀ i, d1 i < M) (hd2 : ∀ i, d2 i < M)
    (heq : Finsupp.weight (nagataWeight M) d1 = Finsupp.weight (nagataWeight M) d2) : d1 = d2 := by
  let a : Fin (n + 1) → ℕ := Fin.cases (d1 (Fin.last n)) (fun i => d1 (Fin.castSucc i))
  let b : Fin (n + 1) → ℕ := Fin.cases (d2 (Fin.last n)) (fun i => d2 (Fin.castSucc i))
  have ha : ∀ i, a i < M := Fin.cases (hd1 _) (fun i => hd1 _)
  have hb : ∀ i, b i < M := Fin.cases (hd2 _) (fun i => hd2 _)
  have hsum_a : ∑ i : Fin (n + 1), a i * M ^ i.val = Finsupp.weight (nagataWeight M) d1 := by
    rw [Fin.sum_univ_succ, weight_nagata_eq]
    simp [a]
  have hsum_b : ∑ i : Fin (n + 1), b i * M ^ i.val = Finsupp.weight (nagataWeight M) d2 := by
    rw [Fin.sum_univ_succ, weight_nagata_eq]
    simp [b]
  have hab := baseM_inj (n + 1) hM a b ha hb (by rw [hsum_a, hsum_b, heq])
  ext i
  refine Fin.lastCases ?_ ?_ i
  · exact congr_fun hab 0
  · intro k; exact congr_fun hab k.succ

omit [IsUltrametricDist K] in
lemma isWeightedHomogeneous_X {m : ℕ} (w : Fin m → ℕ) (i : Fin m) :
    IsWeightedHomogeneous w (X i : MvPowerSeries (Fin m) K) (w i) := by
  intro d hd
  rw [coeff_X] at hd
  by_cases heq : d = Finsupp.single i 1
  · subst heq; simp [Finsupp.weight]
  · exact absurd (if_neg heq) hd

omit [IsUltrametricDist K] in
lemma isWeightedHomogeneous_one {m : ℕ} (w : Fin m → ℕ) :
    IsWeightedHomogeneous w (1 : MvPowerSeries (Fin m) K) 0 := by
  intro d hd
  rw [coeff_one] at hd
  by_cases heq : d = 0
  · subst heq; simp
  · exact absurd (if_neg heq) hd

omit [IsUltrametricDist K] in
lemma isWeightedHomogeneous_pow {m : ℕ} (w : Fin m → ℕ) {f : MvPowerSeries (Fin m) K} {p : ℕ}
    (hf : IsWeightedHomogeneous w f p) (k : ℕ) :
    IsWeightedHomogeneous w (f ^ k) (k * p) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact isWeightedHomogeneous_one (K := K) w
  | succ k ih =>
    rw [pow_succ, show (k + 1) * p = k * p + p from by ring]
    exact ih.mul hf

omit [IsUltrametricDist K] in
lemma isWeightedHomogeneous_nagata_prod {n : ℕ} (M : ℕ) (d : Fin (n + 1) →₀ ℕ) :
    IsWeightedHomogeneous (nagataWeight M)
      (d.prod fun s k => (nagataTuple (K := K) M 1 s) ^ k) (Finsupp.weight (nagataWeight M) d) := by
  have hterm : ∀ s : Fin (n + 1),
      IsWeightedHomogeneous (nagataWeight M) (nagataTuple (K := K) M 1 s) (nagataWeight M s) := by
    intro s
    refine Fin.lastCases ?_ ?_ s
    · simp only [nagataTuple, Fin.lastCases_last]
      exact isWeightedHomogeneous_X (K := K) (nagataWeight M) (Fin.last n)
    · intro k
      simp only [nagataTuple, Fin.lastCases_castSucc, map_one, one_mul]
      have hX : IsWeightedHomogeneous (nagataWeight M)
          (X (Fin.castSucc k) : MvPowerSeries (Fin (n + 1)) K) (nagataWeight M (Fin.castSucc k)) :=
        isWeightedHomogeneous_X (K := K) (nagataWeight M) (Fin.castSucc k)
      have hP : IsWeightedHomogeneous (nagataWeight M)
          ((X (Fin.last n) : MvPowerSeries (Fin (n + 1)) K) ^ (M ^ (k.val + 1)))
          (nagataWeight M (Fin.castSucc k)) := by
        have h1 : IsWeightedHomogeneous (nagataWeight M)
            ((X (Fin.last n) : MvPowerSeries (Fin (n + 1)) K) ^ (M ^ (k.val + 1)))
            (M ^ (k.val + 1) * nagataWeight M (Fin.last n)) :=
          isWeightedHomogeneous_pow (K := K) (nagataWeight M)
            (isWeightedHomogeneous_X (K := K) (nagataWeight M) (Fin.last n)) (M ^ (k.val + 1))
        rw [nagataWeight_last, mul_one] at h1
        exact fun {e} he => (h1 he).trans (nagataWeight_castSucc M k).symm
      exact hX.add hP
  have hw : Finsupp.weight (nagataWeight M) d = ∑ s ∈ d.support, d s * nagataWeight M s := by
    change (Finsupp.linearCombination ℕ (nagataWeight M)) d = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [Finsupp.prod, hw]
  induction d.support using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact fun {e} he => isWeightedHomogeneous_one (K := K) (nagataWeight M) he
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    have hpow : IsWeightedHomogeneous (nagataWeight M)
        ((nagataTuple (K := K) M 1 s) ^ d s) (d s * nagataWeight M s) :=
      isWeightedHomogeneous_pow (K := K) (nagataWeight M) (hterm s) (d s)
    exact fun {e} he => hpow.mul ih he

omit [IsUltrametricDist K] in
lemma coeff_X_pow_eq {m : ℕ} (i : Fin m) (k : ℕ) (t : Fin m →₀ ℕ) :
    coeff t ((X i : MvPowerSeries (Fin m) K) ^ k) = if t = Finsupp.single i k then 1 else 0 := by
  induction k generalizing t with
  | zero => simp [coeff_one]
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    by_cases ht : t = Finsupp.single i (k + 1)
    · subst ht
      rw [if_pos rfl, Finset.sum_eq_single (Finsupp.single i k, Finsupp.single i 1)]
      · rw [ih, if_pos rfl, coeff_X, if_pos rfl, mul_one]
      · rintro ⟨a, b⟩ hab hne
        have hsum : a + b = Finsupp.single i (k + 1) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [coeff_X]
        split_ifs with hb
        · subst hb
          have ha : a ≠ Finsupp.single i k := fun h => hne (Prod.ext h rfl)
          rw [ih, if_neg ha, zero_mul]
        · rw [mul_zero]
      · intro h; exfalso; apply h
        rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.single_add]
    · rw [if_neg ht]
      apply Finset.sum_eq_zero
      rintro ⟨a, b⟩ hab
      have hsum : a + b = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [coeff_X]
      split_ifs with hb
      · subst hb
        have ha : a ≠ Finsupp.single i k := by
          intro h; apply ht; rw [← hsum, h, ← Finsupp.single_add]
        rw [ih, if_neg ha, zero_mul]
      · rw [mul_zero]

omit [IsUltrametricDist K] in
lemma coeff_last_nagata_prod {n : ℕ} {M : ℕ} (_hM : 1 ≤ M) (d : Fin (n + 1) →₀ ℕ) :
    coeff (snocFinsupp 0 (Finsupp.weight (nagataWeight M) d))
      (d.prod fun s k => (nagataTuple (K := K) M 1 s) ^ k) = 1 := by
  let proj : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) K :=
    Fin.lastCases (X (Fin.last n)) (fun _ => 0)
  have hproj0 : ∀ i, constantCoeff (proj i) = 0 :=
    Fin.lastCases (by simp [proj]) (fun _ => by simp [proj])
  have hproj : HasSubst proj := hasSubst_of_constantCoeff_zero hproj0
  have hproj_eq : ∀ f : MvPowerSeries (Fin (n + 1)) K, ∀ k : ℕ,
      coeff (snocFinsupp 0 k) (subst proj f) = coeff (snocFinsupp 0 k) f := by
    intro f k
    rw [coeff_subst hproj f (snocFinsupp 0 k)]
    have hsingle : ∀ e : Fin (n + 1) →₀ ℕ,
        coeff (snocFinsupp 0 k) (e.prod fun s m => (proj s) ^ m) =
          if e = snocFinsupp 0 k then 1 else 0 := by
      intro e
      by_cases hinit : initFinsupp e = 0
      · have he : e = snocFinsupp 0 (e (Fin.last n)) := by
          conv_lhs => rw [← snocFinsupp_init_last e, hinit]
        have hprod : e.prod (fun s m => (proj s) ^ m) = (X (Fin.last n)) ^ (e (Fin.last n)) := by
          rw [Finsupp.prod]
          have hsupp : e.support ⊆ {Fin.last n} := by
            intro s hs
            rw [Finset.mem_singleton]
            revert hs
            refine Fin.lastCases (fun _ => rfl) (fun i hs => ?_) s
            exfalso
            have h0 : e (Fin.castSucc i) = 0 := by
              have := congr_arg (fun u : Fin n →₀ ℕ => u i) hinit
              simpa using this
            exact (Finsupp.mem_support_iff.mp hs) h0
          by_cases hel : e (Fin.last n) = 0
          · have he0 : e = 0 := by rw [he, hel, snocFinsupp_zero]
            simp [he0]
          · have hsupp_eq : e.support = {Fin.last n} :=
              Finset.Subset.antisymm hsupp
                (Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr hel))
            rw [hsupp_eq, Finset.prod_singleton]
            simp [proj]
        rw [hprod]
        rw [coeff_X_pow_eq]
        have hsnoc : snocFinsupp (0 : Fin n →₀ ℕ) k = Finsupp.single (Fin.last n) k := by
          simp [snocFinsupp]
        by_cases hk : e (Fin.last n) = k
        · have hek : e = snocFinsupp 0 k := by rw [he, hk]
          rw [if_pos (by rw [hsnoc, hk]), if_pos hek]
        · have hek : e ≠ snocFinsupp 0 k := fun h => hk (by
            have := congr_arg (fun t : Fin (n + 1) →₀ ℕ => t (Fin.last n)) h
            simpa using this)
          have hne' : snocFinsupp (0 : Fin n →₀ ℕ) k ≠
              Finsupp.single (Fin.last n) (e (Fin.last n)) :=
            fun h => hk (by
              have := congr_arg (fun t : Fin (n + 1) →₀ ℕ => t (Fin.last n)) h
              simpa using this.symm)
          rw [if_neg hne', if_neg hek]
      · have hex : ∃ i : Fin n, e (Fin.castSucc i) ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hinit; ext i; simp [hall i]
        obtain ⟨i, hi⟩ := hex
        have hprod0 : e.prod (fun s m => (proj s) ^ m) = 0 := by
          rw [Finsupp.prod]
          apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
          simp [proj, zero_pow hi]
        have hene : e ≠ snocFinsupp 0 k := fun h => hinit (by rw [h, initFinsupp_snoc])
        simp [hprod0, hene]
    simp_rw [hsingle, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [finsum_eq_single _ (snocFinsupp 0 k) (fun e he => if_neg he), if_pos rfl]
  rw [← hproj_eq]
  have hsub : subst proj (d.prod fun s k => (nagataTuple (K := K) M 1 s) ^ k) =
      (X (Fin.last n)) ^ (Finsupp.weight (nagataWeight M) d) := by
    rw [← coe_substAlgHom (R := K) hproj, Finsupp.prod, map_prod]
    have hterm : ∀ s : Fin (n + 1),
        substAlgHom (R := K) hproj ((nagataTuple (K := K) M 1 s) ^ d s) =
          (X (Fin.last n)) ^ (d s * nagataWeight M s) := by
      intro s
      rw [map_pow]
      refine Fin.lastCases ?_ ?_ s
      · simp [nagataTuple, nagataWeight_last, substAlgHom_X (R := K) hproj, proj]
      · intro i
        simp only [nagataTuple, Fin.lastCases_castSucc, nagataWeight_castSucc, map_one, one_mul,
          map_add, map_pow, substAlgHom_X (R := K) hproj, proj, Fin.lastCases_last, zero_add]
        rw [← pow_mul, mul_comm]
    simp_rw [hterm, Finset.prod_pow_eq_pow_sum]
    congr 1
  rw [hsub, coeff_X_pow_eq]
  have hsnoc : snocFinsupp (0 : Fin n →₀ ℕ) (Finsupp.weight (nagataWeight M) d) =
      Finsupp.single (Fin.last n) (Finsupp.weight (nagataWeight M) d) := by simp [snocFinsupp]
  rw [if_pos hsnoc]

lemma exists_nagata_weierstrass (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {n : ℕ} {g : TN K (n + 1)} (hg : g ≠ 0) :
    ∃ (σ : TN K (n + 1) ≃ₐ[K] TN K (n + 1))
      (u : (TN K (n + 1))ˣ) (W : Polynomial (TN K n)),
      (∀ f, gnorm (σ f) = gnorm f) ∧
      W.Monic ∧ (∀ j, gnorm (W.coeff j) ≤ 1) ∧
      polyToTN W = (u : TN K (n + 1)) * σ g := by
  have : CompleteSpace K := completeSpace_of_padic p K
  obtain ⟨t0, ht0⟩ := exists_coeff_eq_gnorm g
  have hc0_ne : coeff t0 g.1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ht0
    exact hg ((gnorm_eq_zero_iff g).mp ht0.symm)
  let g1 : TN K (n + 1) := (coeff t0 g.1)⁻¹ • g
  have hg1_norm : gnorm g1 = 1 := by
    rw [gnorm_smul, norm_inv, ht0, inv_mul_cancel₀ ((gnorm_pos_iff g).mpr hg).ne']
  have hS_fin : { d : Fin (n + 1) →₀ ℕ | 1 ≤ ‖coeff d g1.1‖ }.Finite :=
    finite_norm_ge g1 zero_lt_one
  have hS_ne : hS_fin.toFinset.Nonempty := by
    obtain ⟨t1, ht1⟩ := exists_coeff_eq_gnorm g1
    rw [hg1_norm] at ht1
    exact ⟨t1, hS_fin.mem_toFinset.mpr ht1.ge⟩
  let M : ℕ := max 2 (1 + hS_fin.toFinset.sup (fun d => Finset.univ.sup (fun i => d i)))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := by omega
  have hS_lt_M : ∀ d ∈ hS_fin.toFinset, ∀ i : Fin (n + 1), d i < M := by
    intro d hd i
    have h1 : d i ≤ Finset.univ.sup (fun j : Fin (n + 1) => d j) :=
      Finset.le_sup (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun j : Fin (n + 1) => d j) ≤
        hS_fin.toFinset.sup (fun e => Finset.univ.sup (fun j => e j)) :=
      Finset.le_sup (f := fun e : Fin (n + 1) →₀ ℕ => Finset.univ.sup (fun j => e j)) hd
    have h3 : 1 + hS_fin.toFinset.sup (fun e => Finset.univ.sup (fun j => e j)) ≤ M :=
      le_max_right _ _
    omega
  obtain ⟨dstar, hdstar_mem, hdstar_max⟩ :=
    hS_fin.toFinset.exists_max_image (Finsupp.weight (nagataWeight M)) hS_ne
  let s : ℕ := Finsupp.weight (nagataWeight M) dstar
  let σ : TN K (n + 1) ≃ₐ[K] TN K (n + 1) := nagataEquiv hM1
  let g2 : TN K (n + 1) := σ g1
  have hg2_norm : gnorm g2 = 1 := by rw [gnorm_nagataEquiv, hg1_norm]
  let c : ℝ := gapConst p K
  have hc0 : 0 ≤ c := (gapConst_pos p K).le
  have hc1 : c < 1 := gapConst_lt_one p K
  have ha1 : HasSubst (nagataTuple (n := n) (K := K) M 1) :=
    hasSubst_of_constantCoeff_zero (nagataTuple_constZero (n := n) (K := K) hM1 1)
  have hP_ball : ∀ d : Fin (n + 1) →₀ ℕ,
      d.prod (fun i k => (nagataTuple (K := K) M 1 i) ^ k) ∈ unitBallPS (K := K) (n + 1) :=
    fun d => Subring.prod_mem _ fun i _ => Subring.pow_mem _ (nagataTuple_ball M (by simp) i) _
  have hnotS_le : ∀ d, d ∉ hS_fin.toFinset → ‖coeff d g1.1‖ ≤ c := by
    intro d hd
    have hlt : ‖coeff d g1.1‖ < 1 := by
      by_contra hge
      push Not at hge
      exact hd (hS_fin.mem_toFinset.mpr hge)
    exact norm_le_gapConst_of_lt_one p K hlt
  have hgt_s : ∀ j > s, gnorm (sliceCoeff g2 j) ≤ c := by
    intro j hj
    rw [gnorm_le_iff _ hc0]
    intro u
    rw [coeff_sliceCoeff]
    change ‖coeff (snocFinsupp u j) (subst (nagataTuple M 1) g1.1)‖ ≤ c
    rw [coeff_subst ha1 g1.1 (snocFinsupp u j)]
    refine norm_finsum_le_of_forall_le hc0 (coeff_subst_finite ha1 g1.1 _) fun d => ?_
    simp only [smul_eq_mul, norm_mul]
    by_cases hd : d ∈ hS_fin.toFinset
    · have hw_le : Finsupp.weight (nagataWeight M) d ≤ s := hdstar_max d hd
      have hw_gt : Finsupp.weight (nagataWeight M) (snocFinsupp u j) > s := by
        rw [weight_nagata_eq, snocFinsupp_last]
        omega
      have h0 : coeff (snocFinsupp u j)
          (d.prod fun i k => (nagataTuple (K := K) M 1 i) ^ k) = 0 :=
        IsWeightedHomogeneous.coeff_eq_zero (isWeightedHomogeneous_nagata_prod M d) (by omega)
      rw [h0, norm_zero, mul_zero]; exact hc0
    · exact (mul_le_mul (hnotS_le d hd) (hP_ball d _) (norm_nonneg _) hc0).trans (by simp)
  have hslice_s_err : gnorm (sliceCoeff g2 s - algebraMap K (TN K n) (coeff dstar g1.1)) ≤ c := by
    rw [gnorm_le_iff _ hc0]
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [Subalgebra.coe_sub, map_sub, coeff_sliceCoeff]
      change ‖coeff (snocFinsupp 0 s) (subst (nagataTuple M 1) g1.1) -
        coeff (0 : Fin n →₀ ℕ) (C (coeff dstar g1.1))‖ ≤ c
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_C, coeff_subst ha1 g1.1]
      have hfin := coeff_subst_finite ha1 g1.1 (snocFinsupp 0 s)
      let term : (Fin (n + 1) →₀ ℕ) → K := fun d =>
        coeff d g1.1 • coeff (snocFinsupp 0 s) (d.prod fun i k => (nagataTuple (K := K) M 1 i) ^ k)
      have hdstar_val : term dstar = coeff dstar g1.1 := by
        simp only [term, smul_eq_mul, s, coeff_last_nagata_prod hM1 dstar, mul_one]
      have hfin' : (fun d => if d = dstar then 0 else term d).HasFiniteSupport :=
        hfin.subset fun d hd => by
          rw [Function.mem_support] at hd ⊢
          split_ifs at hd with h
          · exact absurd rfl hd
          · exact hd
      have hsplit : finsum term - coeff dstar g1.1 =
          finsum (fun d => if d = dstar then 0 else term d) := by
        have hadd : term = fun d => (if d = dstar then coeff dstar g1.1 else 0) +
            (if d = dstar then 0 else term d) := by
          funext d
          by_cases hd : d = dstar
          · subst hd; simp [hdstar_val]
          · simp [hd]
        have hfin1 : (fun d => if d = dstar then coeff dstar g1.1 else 0).HasFiniteSupport :=
          (Set.finite_singleton dstar).subset fun d hd => by
            rw [Function.mem_support] at hd
            by_contra hne
            exact hd (if_neg hne)
        have h1 : finsum term = coeff dstar g1.1 +
            finsum (fun d => if d = dstar then 0 else term d) := by
          conv_lhs => rw [hadd]
          rw [finsum_add_distrib hfin1 hfin']
          congr 1
          rw [finsum_eq_single _ dstar (fun d hd => if_neg hd), if_pos rfl]
        linear_combination h1
      rw [hsplit]
      refine norm_finsum_le_of_forall_le hc0 hfin' fun d => ?_
      split_ifs with hdd
      · simp [hc0]
      · simp only [term, smul_eq_mul, norm_mul]
        by_cases hd : d ∈ hS_fin.toFinset
        · have hw_ne : Finsupp.weight (nagataWeight M) d ≠ s := by
            intro hweq
            exact hdd (nagataWeight_inj hM2 (hS_lt_M d hd) (hS_lt_M dstar hdstar_mem) hweq)
          have hws : Finsupp.weight (nagataWeight (n := n) M) (snocFinsupp (n := n) 0 s) = s := by
            rw [weight_nagata_eq, snocFinsupp_last]
            simp
          have h0 : coeff (snocFinsupp 0 s)
              (d.prod fun i k => (nagataTuple (K := K) M 1 i) ^ k) = 0 :=
            IsWeightedHomogeneous.coeff_eq_zero (isWeightedHomogeneous_nagata_prod M d) (by omega)
          rw [h0, norm_zero, mul_zero]; exact hc0
        · exact (mul_le_mul (hnotS_le d hd) (hP_ball d _) (norm_nonneg _) hc0).trans (by simp)
    · rw [Subalgebra.coe_sub, map_sub, coeff_sliceCoeff]
      change ‖coeff (snocFinsupp u s) (subst (nagataTuple M 1) g1.1) -
        coeff u (C (coeff dstar g1.1))‖ ≤ c
      rw [coeff_C, if_neg hu, sub_zero, coeff_subst ha1 g1.1]
      refine norm_finsum_le_of_forall_le hc0 (coeff_subst_finite ha1 g1.1 _) fun d => ?_
      simp only [smul_eq_mul, norm_mul]
      by_cases hd : d ∈ hS_fin.toFinset
      · have hw_le : Finsupp.weight (nagataWeight M) d ≤ s := hdstar_max d hd
        have hex : ∃ i : Fin n, u i ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hu; ext i; exact hall i
        obtain ⟨i0, hi0⟩ := hex
        have hw_gt : Finsupp.weight (nagataWeight M) (snocFinsupp u s) > s := by
          rw [weight_nagata_eq, snocFinsupp_last]
          have hpos : 0 < u i0 * M ^ (i0.val + 1) :=
            Nat.mul_pos (Nat.pos_of_ne_zero hi0) (pow_pos (by omega) _)
          have hle_sum : u i0 * M ^ (i0.val + 1) ≤
              ∑ i : Fin n, (snocFinsupp u s) (Fin.castSucc i) * M ^ (i.val + 1) := by
            have := Finset.single_le_sum (f := fun i : Fin n =>
              (snocFinsupp u s) (Fin.castSucc i) * M ^ (i.val + 1))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
            simpa using this
          omega
        have h0 : coeff (snocFinsupp u s)
            (d.prod fun i k => (nagataTuple (K := K) M 1 i) ^ k) = 0 :=
          IsWeightedHomogeneous.coeff_eq_zero (isWeightedHomogeneous_nagata_prod M d) (by omega)
        rw [h0, norm_zero, mul_zero]; exact hc0
      · exact (mul_le_mul (hnotS_le d hd) (hP_ball d _) (norm_nonneg _) hc0).trans (by simp)
  let cstar : K := coeff dstar g1.1
  have hcstar_norm : ‖cstar‖ = 1 :=
    le_antisymm ((norm_coeff_le_gnorm g1 dstar).trans hg1_norm.le)
      (hS_fin.mem_toFinset.mp hdstar_mem)
  have hcstar_ne : cstar ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hcstar_norm; linarith
  let h0 : TN K n := cstar⁻¹ • (sliceCoeff g2 s - algebraMap K (TN K n) cstar)
  have hh0_lt : gnorm h0 < 1 := by
    rw [gnorm_smul, norm_inv, hcstar_norm, inv_one, one_mul]
    exact hslice_s_err.trans_lt hc1
  have hu0_isUnit : IsUnit (sliceCoeff g2 s) := by
    have heq : sliceCoeff g2 s = algebraMap K (TN K n) cstar * (1 + h0) := by
      simp only [h0, Algebra.smul_def, mul_add, mul_one, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hcstar_ne, map_one, one_mul, add_sub_cancel]
    rw [heq]
    exact (IsUnit.map (algebraMap K (TN K n)) (Ne.isUnit hcstar_ne)).mul
      (isUnit_one_add_of_gnorm_lt_one hh0_lt)
  obtain ⟨u0, hu0⟩ := hu0_isUnit
  have hu0_norm : gnorm (u0 : TN K n) = 1 := by
    rw [hu0]
    apply le_antisymm ((gnorm_sliceCoeff_le g2 s).trans hg2_norm.le)
    have h1 := gnorm_sub_le_max (sliceCoeff g2 s)
      (sliceCoeff g2 s - algebraMap K (TN K n) cstar)
    rw [sub_sub_cancel, gnorm_C, hcstar_norm] at h1
    by_contra hlt
    push Not at hlt
    exact lt_irrefl (1 : ℝ) (h1.trans_lt (max_lt hlt (hslice_s_err.trans_lt hc1)))
  have hu0inv_norm : gnorm ((u0⁻¹ : (TN K n)ˣ) : TN K n) = 1 := by
    have h1 : gnorm ((u0 : TN K n) * ((u0⁻¹ : (TN K n)ˣ) : TN K n)) = 1 := by
      rw [Units.mul_inv, gnorm_one]
    rw [gnorm_mul, hu0_norm, one_mul] at h1
    exact h1
  let g3 : TN K (n + 1) := inclLast ((u0⁻¹ : (TN K n)ˣ) : TN K n) * g2
  have hg3_dist : IsDistinguished g3 s c := by
    refine ⟨?_, ?_, ?_⟩
    · rw [gnorm_mul, gnorm_inclLast, hu0inv_norm, hg2_norm, one_mul]
    · rw [sliceCoeff_mul, Finset.sum_eq_single (0, s)]
      · simp [← hu0]
      · rintro ⟨a, b⟩ hab hne
        have hsum : a + b = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases ha : a = 0
        · subst ha
          have hb : b ≠ s := fun h => hne (Prod.ext rfl h)
          omega
        · simp [ha]
      · intro h; exfalso; exact h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add s))
    · intro j hj
      have hsc : sliceCoeff g3 j = ((u0⁻¹ : (TN K n)ˣ) : TN K n) * sliceCoeff g2 j := by
        rw [sliceCoeff_mul, Finset.sum_eq_single (0, j)]
        · simp
        · rintro ⟨a, b⟩ hab hne
          have hsum : a + b = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          by_cases ha : a = 0
          · subst ha
            have hb : b ≠ j := fun h => hne (Prod.ext rfl h)
            omega
          · simp [ha]
        · intro h; exfalso; exact h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add j))
      rw [hsc, gnorm_mul, hu0inv_norm, one_mul]
      exact hgt_s j hj
  obtain ⟨v, W, hWm, _, hWn, hW_eq⟩ := weierstrass_prep hc0 hc1 hg3_dist
  let u_tot : (TN K (n + 1))ˣ :=
    v * Units.map inclLast.toMonoidHom u0⁻¹ *
      Units.map (algebraMap K (TN K (n + 1))).toMonoidHom
        (Units.mk0 (coeff t0 g.1)⁻¹ (inv_ne_zero hc0_ne))
  refine ⟨σ, u_tot, W, gnorm_nagataEquiv hM1, hWm, hWn, ?_⟩
  rw [hW_eq]
  change (v : TN K (n + 1)) * (inclLast ((u0⁻¹ : (TN K n)ˣ) : TN K n) * σ ((coeff t0 g.1)⁻¹ • g)) =
    ((v : TN K (n + 1)) * inclLast ((u0⁻¹ : (TN K n)ˣ) : TN K n) *
      algebraMap K (TN K (n + 1)) (coeff t0 g.1)⁻¹) * σ g
  rw [map_smul, Algebra.smul_def]
  ring

noncomputable def tateZeroEquiv : TN K 0 ≃ₐ[K] K where
  toFun f := coeff 0 f.1
  invFun a := algebraMap K (TN K 0) a
  left_inv f := by
    ext t
    have ht : t = 0 := by ext i; exact Fin.elim0 i
    subst ht
    change coeff (0 : Fin 0 →₀ ℕ) (C (coeff 0 f.1)) = coeff 0 f.1
    simp
  right_inv a := by
    change coeff (0 : Fin 0 →₀ ℕ) (C a) = a
    simp
  map_mul' f g := by
    change coeff (0 : Fin 0 →₀ ℕ) (f.1 * g.1) = coeff 0 f.1 * coeff 0 g.1
    rw [coeff_mul, Finset.sum_eq_single (0, 0)]
    · rintro ⟨a, b⟩ _ hne
      have ha : a = 0 := by ext i; exact Fin.elim0 i
      have hb : b = 0 := by ext i; exact Fin.elim0 i
      exact absurd (Prod.ext ha hb) hne
    · intro h; exfalso; exact h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
  map_add' f g := by simp
  commutes' a := by
    change coeff (0 : Fin 0 →₀ ℕ) (C a) = a
    simp

lemma isNoetherianRing_TN (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    ∀ n : ℕ, IsNoetherianRing (TN K n) := by
  have : CompleteSpace K := completeSpace_of_padic p K
  intro n
  induction n with
  | zero =>
    exact isNoetherianRing_of_ringEquiv K (tateZeroEquiv (K := K)).symm.toRingEquiv
  | succ n ih =>
    classical
    have : IsNoetherianRing (TN K n) := ih
    rw [isNoetherianRing_iff]
    constructor
    intro I
    by_cases hI : I = ⊥
    · subst hI; exact Submodule.fg_bot
    · obtain ⟨g, hgI, hg0⟩ : ∃ g ∈ I, g ≠ 0 := by
        by_contra h
        push Not at h
        apply hI
        ext x
        simp only [Submodule.mem_bot]
        exact ⟨h x, fun hx => hx ▸ I.zero_mem⟩
      obtain ⟨σ, u, W, _, hWm, hWn, hW_eq⟩ := exists_nagata_weierstrass p K hg0
      let I' : Ideal (TN K (n + 1)) := Ideal.map σ.toRingHom I
      let J : Ideal (TN K (n + 1)) := Ideal.span {polyToTN W}
      have hJI' : J ≤ I' := by
        rw [Ideal.span_singleton_le_iff_mem, hW_eq]
        exact I'.mul_mem_left _ (Ideal.mem_map_of_mem _ hgI)
      have : IsNoetherianRing (Polynomial (TN K n)) := Polynomial.isNoetherianRing
      have : IsNoetherianRing
          (Polynomial (TN K n) ⧸ (Ideal.span {W} : Ideal (Polynomial (TN K n)))) :=
        Ideal.Quotient.isNoetherianRing _
      have : IsNoetherianRing (TN K (n + 1) ⧸ J) :=
        isNoetherianRing_of_ringEquiv _ (quotientPolyEquivTN hWm hWn).toRingEquiv
      have hfg_quot : (Ideal.map (Ideal.Quotient.mk J) I').FG :=
        IsNoetherian.noetherian _
      obtain ⟨S, hS⟩ := hfg_quot
      have hlift : ∀ x ∈ S, ∃ y ∈ I', Ideal.Quotient.mk J y = x := by
        intro x hx
        have hmem : x ∈ Ideal.map (Ideal.Quotient.mk J) I' := by
          rw [← hS]; exact Submodule.subset_span hx
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
        exact hmem
      choose liftFn hlift_mem hlift_eq using fun x : S => hlift x.1 x.2
      let T : Finset (TN K (n + 1)) := insert (polyToTN W) (S.attach.image liftFn)
      have hI'_fg : I'.FG := by
        refine ⟨T, le_antisymm ?_ ?_⟩
        · rw [Ideal.span_le]
          intro y hy
          simp only [T, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
            Set.mem_image] at hy
          rcases hy with rfl | ⟨x, _, rfl⟩
          · exact hJI' (Ideal.subset_span rfl)
          · exact hlift_mem x
        · intro y hy
          have hqy : Ideal.Quotient.mk J y ∈ Ideal.span (S : Set (TN K (n + 1) ⧸ J)) := by
            rw [hS]; exact Ideal.mem_map_of_mem _ hy
          have hmap : Ideal.span (S : Set (TN K (n + 1) ⧸ J)) ≤
              Ideal.map (Ideal.Quotient.mk J) (Ideal.span (T : Set (TN K (n + 1)))) := by
            rw [Ideal.span_le]
            intro x hx
            rw [SetLike.mem_coe, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
            refine ⟨liftFn ⟨x, hx⟩, ?_, hlift_eq ⟨x, hx⟩⟩
            apply Ideal.subset_span
            simp only [T, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image]
            exact Or.inr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
          obtain ⟨z, hzT, hzy⟩ :=
            (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hmap hqy)
          have hdiff : y - z ∈ J := Ideal.Quotient.eq.mp hzy.symm
          have hJ_le : J ≤ Ideal.span (T : Set (TN K (n + 1))) := by
            rw [Ideal.span_singleton_le_iff_mem]
            exact Ideal.subset_span (Finset.mem_insert_self _ _)
          have : y = z + (y - z) := by ring
          rw [this]
          exact Ideal.add_mem _ hzT (hJ_le hdiff)
      have hI_eq : I = Ideal.map σ.symm.toRingHom I' := by
        ext x
        rw [Ideal.mem_map_iff_of_surjective σ.symm.toRingHom σ.symm.surjective]
        constructor
        · intro hx
          refine ⟨σ x, ?_, σ.symm_apply_apply x⟩
          exact Ideal.mem_map_of_mem _ hx
        · rintro ⟨z, hz, hzx⟩
          change z ∈ Ideal.map σ.toRingHom I at hz
          rw [Ideal.mem_map_iff_of_surjective σ.toRingHom σ.surjective] at hz
          obtain ⟨y, hy, rfl⟩ := hz
          change σ.symm (σ y) = x at hzx
          rw [σ.symm_apply_apply] at hzx
          exact hzx ▸ hy
      rw [hI_eq]
      exact Ideal.FG.map hI'_fg σ.symm.toRingHom

lemma not_isUnit_polyToTN_of_monic_pos {n : ℕ} {P : Polynomial (TN K n)}
    (hPm : P.Monic) (hPn : ∀ j, gnorm (P.coeff j) ≤ 1) (hdeg : 0 < P.natDegree) :
    ¬ IsUnit (polyToTN P) := by
  rintro ⟨u, hu⟩
  have hdist : IsDistinguished (polyToTN P) P.natDegree 0 := by
    refine ⟨(gnorm_polyToTN_le_iff P zero_le_one).mpr hWn_aux, ?_, ?_⟩
    · rw [sliceCoeff_polyToTN, ← Polynomial.leadingCoeff, hPm.leadingCoeff]
    · intro j hj
      rw [sliceCoeff_polyToTN, Polynomial.coeff_eq_zero_of_natDegree_lt hj, gnorm_zero]
  have heq : ((u⁻¹ : (TN K (n + 1))ˣ) : TN K (n + 1)) * polyToTN P + polyToTN 0 =
      0 * polyToTN P + polyToTN 1 := by
    rw [map_zero, map_one, add_zero, zero_mul, zero_add, ← hu, Units.inv_mul]
  have huniq := weierstrass_div_unique (c := 0) zero_lt_one hdist heq
    (fun j _ => by simp)
    (fun j hj => by
      rw [Polynomial.coeff_one, if_neg (by omega)])
  exact zero_ne_one huniq.2
  where hWn_aux := hPn

lemma uniqueFactorizationMonoid_TN (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    ∀ n : ℕ, UniqueFactorizationMonoid (TN K n) := by
  have : CompleteSpace K := completeSpace_of_padic p K
  intro n
  induction n with
  | zero =>
    exact (tateZeroEquiv (K := K)).toMulEquiv.symm.uniqueFactorizationMonoid inferInstance
  | succ n ih =>
    have : UniqueFactorizationMonoid (TN K n) := ih
    have : IsNoetherianRing (TN K (n + 1)) := isNoetherianRing_TN p K (n + 1)
    have : WfDvdMonoid (TN K (n + 1)) := IsNoetherianRing.wfDvdMonoid
    refine ⟨fun {g} => ⟨fun hg => ?_, Prime.irreducible⟩⟩
    obtain ⟨σ, u, W, _, hWm, hWn, hW_eq⟩ := exists_nagata_weierstrass p K hg.ne_zero
    have hirr_sig : Irreducible (σ g) :=
      (MulEquiv.irreducible_iff σ.toMulEquiv).mpr hg
    have hirr_W_TN : Irreducible (polyToTN W) := by
      rw [hW_eq]
      exact (associated_unit_mul_left (σ g) (u : TN K (n + 1)) u.isUnit).symm.irreducible hirr_sig
    have hirr_W : Irreducible W := by
      refine ⟨fun hU => hirr_W_TN.not_isUnit (hU.map polyToTN), fun {A B} hAB => ?_⟩
      have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hAB, hWm.leadingCoeff]
      have hAu : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hlc⟩
      obtain ⟨v, hv⟩ := hAu
      let A' : Polynomial (TN K n) := Polynomial.C ((v⁻¹ : (TN K n)ˣ) : TN K n) * A
      let B' : Polynomial (TN K n) := Polynomial.C (v : TN K n) * B
      have hAB' : W = A' * B' := by
        simp only [A', B']
        calc W = A * B := hAB
          _ = Polynomial.C (((v⁻¹ : (TN K n)ˣ) : TN K n) * (v : TN K n)) * (A * B) := by
              rw [Units.inv_mul, map_one, one_mul]
          _ = Polynomial.C ((v⁻¹ : (TN K n)ˣ) : TN K n) * A *
                (Polynomial.C (v : TN K n) * B) := by
              rw [map_mul]; ring
      have hA'm : A'.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hv,
          Units.inv_mul]
      have hB'm : B'.Monic := by
        have hBlc : (v : TN K n) * B.leadingCoeff = 1 := by rwa [hv]
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hBlc]
      have hA'_ge : 1 ≤ gnorm (polyToTN A') := by
        have h1 : gnorm (A'.coeff A'.natDegree) ≤ gnorm (polyToTN A') := by
          rw [← sliceCoeff_polyToTN]; exact gnorm_sliceCoeff_le _ _
        rwa [← Polynomial.leadingCoeff, hA'm.leadingCoeff, gnorm_one] at h1
      have hB'_ge : 1 ≤ gnorm (polyToTN B') := by
        have h1 : gnorm (B'.coeff B'.natDegree) ≤ gnorm (polyToTN B') := by
          rw [← sliceCoeff_polyToTN]; exact gnorm_sliceCoeff_le _ _
        rwa [← Polynomial.leadingCoeff, hB'm.leadingCoeff, gnorm_one] at h1
      have hW_norm : gnorm (polyToTN W) ≤ 1 :=
        (gnorm_polyToTN_le_iff W zero_le_one).mpr hWn
      have hprod_le : gnorm (polyToTN A') * gnorm (polyToTN B') ≤ 1 := by
        rw [← gnorm_mul, ← map_mul, ← hAB']; exact hW_norm
      have hA'_le : gnorm (polyToTN A') ≤ 1 := by nlinarith
      have hB'_le : gnorm (polyToTN B') ≤ 1 := by nlinarith
      have hA'n : ∀ j, gnorm (A'.coeff j) ≤ 1 :=
        (gnorm_polyToTN_le_iff A' zero_le_one).mp hA'_le
      have hB'n : ∀ j, gnorm (B'.coeff j) ≤ 1 :=
        (gnorm_polyToTN_le_iff B' zero_le_one).mp hB'_le
      rcases hirr_W_TN.isUnit_or_isUnit (by rw [hAB', map_mul]) with hUA' | hUB'
      · left
        have hdeg0 : A'.natDegree = 0 := by
          by_contra hne
          exact not_isUnit_polyToTN_of_monic_pos hA'm hA'n (Nat.pos_of_ne_zero hne) hUA'
        have hA'1 : A' = 1 := Polynomial.eq_one_of_monic_natDegree_zero hA'm hdeg0
        have hA_eq : A = Polynomial.C (v : TN K n) := by
          calc A = Polynomial.C (v : TN K n) * A' := by
                simp only [A', ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
            _ = Polynomial.C (v : TN K n) := by rw [hA'1, mul_one]
        rw [hA_eq]
        exact v.isUnit.map Polynomial.C
      · right
        have hdeg0 : B'.natDegree = 0 := by
          by_contra hne
          exact not_isUnit_polyToTN_of_monic_pos hB'm hB'n (Nat.pos_of_ne_zero hne) hUB'
        have hB'1 : B' = 1 := Polynomial.eq_one_of_monic_natDegree_zero hB'm hdeg0
        have hB_eq : B = Polynomial.C ((v⁻¹ : (TN K n)ˣ) : TN K n) := by
          calc B = Polynomial.C ((v⁻¹ : (TN K n)ˣ) : TN K n) * B' := by
                simp only [B', ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
            _ = Polynomial.C ((v⁻¹ : (TN K n)ˣ) : TN K n) := by rw [hB'1, mul_one]
        rw [hB_eq]
        exact v⁻¹.isUnit.map Polynomial.C
    have hprime_W : Prime W := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr_W
    have hspan_prime : (Ideal.span {W} : Ideal (Polynomial (TN K n))).IsPrime :=
      (Ideal.span_singleton_prime hprime_W.ne_zero).mpr hprime_W
    have : IsDomain (Polynomial (TN K n) ⧸ (Ideal.span {W} : Ideal (Polynomial (TN K n)))) :=
      Ideal.Quotient.isDomain _
    have : IsDomain (TN K (n + 1) ⧸ (Ideal.span {polyToTN W} : Ideal (TN K (n + 1)))) :=
      Function.Injective.isDomain (quotientPolyEquivTN hWm hWn).symm.toRingHom
        (quotientPolyEquivTN hWm hWn).symm.injective
    have hspan_TN_prime : (Ideal.span {polyToTN W} : Ideal (TN K (n + 1))).IsPrime :=
      Ideal.Quotient.isDomain_iff_prime _ |>.mp inferInstance
    have hprime_W_TN : Prime (polyToTN W) :=
      (Ideal.span_singleton_prime hirr_W_TN.ne_zero).mp hspan_TN_prime
    have hprime_sig : Prime (σ g) := by
      rw [hW_eq] at hprime_W_TN
      exact (associated_unit_mul_left (σ g) (u : TN K (n + 1)) u.isUnit).prime hprime_W_TN
    exact (MulEquiv.prime_iff σ.toMulEquiv).mp hprime_sig

lemma isIntegrallyClosed_TN (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (n : ℕ) :
    IsIntegrallyClosed (TN K n) := by
  have : UniqueFactorizationMonoid (TN K n) := uniqueFactorizationMonoid_TN p K n
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

lemma module_finite_of_monic_quotient {R : Type} [CommRing R] [Nontrivial R] {W : Polynomial R}
    (hWm : W.Monic) : Module.Finite R (Polynomial R ⧸ (Ideal.span {W} : Ideal (Polynomial R))) := by
  classical
  refine Module.Finite.of_fg_top ?_
  refine ⟨(Finset.range W.natDegree).image
    (fun j => Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.X ^ j)), ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  let R0 := P %ₘ W
  have hPR : Ideal.Quotient.mk (Ideal.span {W}) P = Ideal.Quotient.mk (Ideal.span {W}) R0 := by
    rw [Ideal.Quotient.eq]
    have h1 : P - R0 = W * (P /ₘ W) := by
      have := Polynomial.modByMonic_add_div P W
      linear_combination -this
    rw [h1, Ideal.mem_span_singleton]
    exact dvd_mul_right W _
  rw [hPR]
  have hR0_sum : R0 = ∑ j ∈ Finset.range W.natDegree,
      Polynomial.C (R0.coeff j) * Polynomial.X ^ j := by
    apply Polynomial.ext
    intro j
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hj : j < W.natDegree
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne; rw [if_neg (Ne.symm hne), mul_zero]
      · intro h; exfalso; exact h (Finset.mem_range.mpr hj)
    · rw [Finset.sum_eq_zero]
      · by_cases hR0 : R0 = 0
        · simp [hR0]
        · have hlt := Polynomial.degree_modByMonic_lt P hWm
          rw [Polynomial.degree_eq_natDegree hR0,
            Polynomial.degree_eq_natDegree hWm.ne_zero] at hlt
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_lt_of_le (Nat.cast_lt.mp hlt) (not_lt.mp hj))
      · intro i hi
        have := Finset.mem_range.mp hi
        simp [show j ≠ i by omega]
  rw [hR0_sum, map_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [← Polynomial.smul_eq_C_mul]
  change (Ideal.Quotient.mkₐ R (Ideal.span {W})) (R0.coeff j • Polynomial.X ^ j) ∈ _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hj))

lemma ringHom_finite_of_monic_quotient {R : Type} [CommRing R] [Nontrivial R] {W : Polynomial R}
    (hWm : W.Monic) :
    (algebraMap R (Polynomial R ⧸ (Ideal.span {W} : Ideal (Polynomial R)))).Finite :=
  RingHom.finite_algebraMap.mpr (module_finite_of_monic_quotient hWm)

lemma ringHom_finite_of_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (hfg : (g.comp f).Finite) : g.Finite := by
  let _ : Algebra R T := (g.comp f).toAlgebra
  let _ : Algebra S T := g.toAlgebra
  have hfg' : Module.Finite R T := hfg
  obtain ⟨F, hF⟩ := hfg'.fg_top
  refine Module.Finite.of_fg_top ⟨F, ?_⟩
  rw [eq_top_iff]
  intro t _
  have ht : t ∈ Submodule.span R (F : Set T) := by rw [hF]; trivial
  refine Submodule.span_induction (fun x hx => Submodule.subset_span hx)
    (Submodule.zero_mem _) (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
    (fun r x _ hx => ?_) ht
  have hsmul : r • x = f r • x := rfl
  rw [hsmul]
  exact Submodule.smul_mem _ (f r) hx

lemma ringHom_finite_of_indexed_gen {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (g : ℕ → S) (hG : ∀ x : S, ∃ c : ℕ → R, x = ∑ j ∈ Finset.range n, f (c j) * g j) :
    f.Finite := by
  classical
  let _ : Algebra R S := f.toAlgebra
  refine Module.Finite.of_fg_top ⟨(Finset.range n).image g, ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨c, rfl⟩ := hG x
  refine Submodule.sum_mem _ fun j hj => ?_
  have hsmul : f (c j) * g j = c j • g j := rfl
  rw [hsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem g hj))

lemma noether_normalization (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    ∀ (r : ℕ) {B : Type} [CommRing B] [Algebra K B] [Nontrivial B]
      (π : TN K r →ₐ[K] B), Function.Surjective π →
      ∃ (d : ℕ) (β : TN K d →ₐ[K] TN K r),
        (∀ a, gnorm a ≤ 1 → gnorm (β a) ≤ 1) ∧
        Function.Injective (π.comp β) ∧
        (π.comp β).toRingHom.Finite := by
  have : CompleteSpace K := completeSpace_of_padic p K
  intro r
  induction r with
  | zero =>
    intro B _ _ _ π hπ
    refine ⟨0, AlgHom.id K _, fun _ h => h, ?_, ?_⟩
    · rw [AlgHom.comp_id]
      have hinj : Function.Injective (π.comp (tateZeroEquiv (K := K)).symm.toAlgHom) :=
        (π.comp (tateZeroEquiv (K := K)).symm.toAlgHom).toRingHom.injective
      intro x y hxy
      have h1 : (π.comp (tateZeroEquiv (K := K)).symm.toAlgHom) (tateZeroEquiv x) =
          (π.comp (tateZeroEquiv (K := K)).symm.toAlgHom) (tateZeroEquiv y) := by
        simpa using hxy
      exact (tateZeroEquiv (K := K)).injective (hinj h1)
    · rw [AlgHom.comp_id]
      exact RingHom.Finite.of_surjective π.toRingHom hπ
  | succ r ih =>
    intro B _ _ _ π hπ
    by_cases hker : RingHom.ker π.toRingHom = ⊥
    · refine ⟨r + 1, AlgHom.id K _, fun _ h => h, ?_, ?_⟩
      · rw [AlgHom.comp_id]
        exact (RingHom.injective_iff_ker_eq_bot _).mpr hker
      · rw [AlgHom.comp_id]
        exact RingHom.Finite.of_surjective π.toRingHom hπ
    · obtain ⟨g, hg_ker, hg0⟩ : ∃ g ∈ RingHom.ker π.toRingHom, g ≠ 0 := by
        by_contra h
        push Not at h
        apply hker; ext x
        simp only [Submodule.mem_bot]
        exact ⟨h x, fun hx => hx ▸ (RingHom.ker π.toRingHom).zero_mem⟩
      obtain ⟨σ, u, W, hσ_norm, hWm, hWn, hW_eq⟩ := exists_nagata_weierstrass p K hg0
      let π1 : TN K (r + 1) →ₐ[K] B := π.comp σ.symm.toAlgHom
      have hπ1_surj : Function.Surjective π1 := hπ.comp σ.symm.surjective
      have hW_ker : Ideal.span {polyToTN W} ≤ RingHom.ker π1.toRingHom := by
        rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hW_eq]
        change π (σ.symm ((u : TN K (r + 1)) * σ g)) = 0
        have hg0' : π g = 0 := hg_ker
        rw [map_mul, σ.symm_apply_apply, map_mul, hg0', mul_zero]
      let qMap : (TN K (r + 1) ⧸ (Ideal.span {polyToTN W} : Ideal (TN K (r + 1)))) →ₐ[K] B :=
        Ideal.Quotient.liftₐ _ π1 hW_ker
      have hqMap_surj : Function.Surjective qMap := by
        intro b
        obtain ⟨x, rfl⟩ := hπ1_surj b
        exact ⟨Ideal.Quotient.mk _ x, rfl⟩
      have hfin_quot : ((Ideal.Quotient.mk (Ideal.span {polyToTN W} : Ideal (TN K (r + 1)))).comp
          inclLast.toRingHom).Finite := by
        refine ringHom_finite_of_indexed_gen _ W.natDegree
          (fun j => Ideal.Quotient.mk (Ideal.span {polyToTN W})
            ((tateVar K (r + 1) (Fin.last r)) ^ j)) fun x => ?_
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨q, r0, hdiv, hr0_deg, _, _⟩ := weierstrass_div_monic hWm hWn f
        refine ⟨fun j => r0.coeff j, ?_⟩
        have hfr : Ideal.Quotient.mk (Ideal.span {polyToTN W}) f =
            Ideal.Quotient.mk (Ideal.span {polyToTN W}) (polyToTN r0) := by
          rw [Ideal.Quotient.eq, hdiv]
          have hsub : q * polyToTN W + polyToTN r0 - polyToTN r0 = q * polyToTN W := by ring
          rw [hsub, Ideal.mem_span_singleton, mul_comm]
          exact dvd_mul_right (polyToTN W) q
        rw [hfr]
        have hr0_eq : r0 = ∑ j ∈ Finset.range W.natDegree,
            Polynomial.C (r0.coeff j) * Polynomial.X ^ j := by
          apply Polynomial.ext
          intro j
          rw [Polynomial.finsetSum_coeff]
          simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          by_cases hj : j < W.natDegree
          · rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hne; rw [if_neg (Ne.symm hne), mul_zero]
            · intro h; exfalso; exact h (Finset.mem_range.mpr hj)
          · rw [Finset.sum_eq_zero, hr0_deg j (not_lt.mp hj)]
            intro i hi
            have := Finset.mem_range.mp hi
            rw [if_neg (by omega), mul_zero]
        conv_lhs => rw [hr0_eq]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, polyToTN_C, polyToTN_X, map_mul]
        rfl
      have hfin_comp : (π1.comp inclLast).toRingHom.Finite := by
        have heq : (π1.comp inclLast).toRingHom =
            qMap.toRingHom.comp
              ((Ideal.Quotient.mk (Ideal.span {polyToTN W} : Ideal (TN K (r + 1)))).comp
                inclLast.toRingHom) := rfl
        rw [heq]
        exact (RingHom.Finite.of_surjective qMap.toRingHom hqMap_surj).comp hfin_quot
      let B' : Subalgebra K B := (π1.comp inclLast).range
      have : Nontrivial B' := ⟨⟨0, 1, by intro h; exact zero_ne_one (congr_arg Subtype.val h)⟩⟩
      let π' : TN K r →ₐ[K] B' := (π1.comp inclLast).rangeRestrict
      have hπ'_surj : Function.Surjective π' := (π1.comp inclLast).rangeRestrict_surjective
      obtain ⟨d, β', hβ'_norm, hβ'_inj, hβ'_fin⟩ := ih π' hπ'_surj
      let β : TN K d →ₐ[K] TN K (r + 1) := σ.symm.toAlgHom.comp (inclLast.comp β')
      refine ⟨d, β, ?_, ?_, ?_⟩
      · intro a ha
        have h1 : gnorm (σ (σ.symm (inclLast (β' a)))) = gnorm (σ.symm (inclLast (β' a))) :=
          hσ_norm _
        rw [σ.apply_symm_apply, gnorm_inclLast] at h1
        change gnorm (σ.symm (inclLast (β' a))) ≤ 1
        rw [← h1]
        exact hβ'_norm a ha
      · intro x y hxy
        apply hβ'_inj
        apply Subtype.ext
        exact hxy
      · have heq : (π.comp β).toRingHom = (π1.comp inclLast).toRingHom.comp β'.toRingHom := rfl
        have hfin_B_over_B' : B'.val.toRingHom.Finite :=
          ringHom_finite_of_comp π'.toRingHom B'.val.toRingHom hfin_comp
        have heq2 : (π.comp β).toRingHom = B'.val.toRingHom.comp (π'.comp β').toRingHom := rfl
        rw [heq2]
        exact hfin_B_over_B'.comp hβ'_fin

end NagataAndStructure

section ResidueFieldsAndEvalNorm

lemma evalNorm_zero {K B : Type} [NormedField K] [CommRing B] [Algebra K B] (m : MaxSpec B) :
    evalNorm K B m 0 = 0 := by
  unfold evalNorm
  simp [spectralNorm_zero]

lemma evalNorm_one {K B : Type} [NormedField K] [CommRing B] [Algebra K B] (m : MaxSpec B) :
    evalNorm K B m 1 = 1 := by
  unfold evalNorm
  simp [spectralNorm_one]

lemma evalNorm_C {K B : Type} [NormedField K] [CommRing B] [Algebra K B] (m : MaxSpec B) (a : K) :
    evalNorm K B m (algebraMap K B a) = ‖a‖ := by
  have : m.val.IsMaximal := m.property
  let _ : Field (B ⧸ m.val) := Ideal.Quotient.field m.val
  change spectralNorm K (B ⧸ m.val) (algebraMap K (B ⧸ m.val) a) = ‖a‖
  exact spectralNorm_extends a

lemma evalNorm_nonneg {K B : Type} [NormedField K] [CommRing B] [Algebra K B]
    (m : MaxSpec B) (f : B) : 0 ≤ evalNorm K B m f := by
  have : m.val.IsMaximal := m.property
  let _ : Field (B ⧸ m.val) := Ideal.Quotient.field m.val
  exact spectralNorm_nonneg _

lemma isAffinoidAlgebra_TN (K : Type) [NormedField K] [IsUltrametricDist K] (n : ℕ) :
    IsAffinoidAlgebra K (TN K n) :=
  ⟨n, AlgHom.id K _, Function.surjective_id⟩

lemma isNoetherianRing_of_affinoid (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {B : Type} [CommRing B] [Algebra K B] (hB : IsAffinoidAlgebra K B) :
    IsNoetherianRing B := by
  obtain ⟨r, π, hπ⟩ := hB
  have : IsNoetherianRing (TN K r) := isNoetherianRing_TN p K r
  exact isNoetherianRing_of_surjective (TN K r) B π.toRingHom hπ

lemma finiteDimensional_quotient_maximal (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {B : Type} [CommRing B] [Algebra K B] (hB : IsAffinoidAlgebra K B) (m : MaxSpec B) :
    letI : m.val.IsMaximal := m.property
    letI : Field (B ⧸ m.val) := Ideal.Quotient.field m.val
    FiniteDimensional K (B ⧸ m.val) := by
  have : m.val.IsMaximal := m.property
  let _ : Field (B ⧸ m.val) := Ideal.Quotient.field m.val
  obtain ⟨r, π, hπ⟩ := hB
  let πm : TN K r →ₐ[K] (B ⧸ m.val) := (Ideal.Quotient.mkₐ K m.val).comp π
  have hπm_surj : Function.Surjective πm := Ideal.Quotient.mk_surjective.comp hπ
  obtain ⟨d, β, _, hinj, hfin⟩ := noether_normalization p K r πm hπm_surj
  let ι : TN K d →ₐ[K] (B ⧸ m.val) := πm.comp β
  have hd0 : d = 0 := by
    by_contra hd
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    let x : TN K (d' + 1) := tateVar K (d' + 1) (Fin.last d')
    have hx0 : x ≠ 0 := by
      intro h0
      have := congr_arg gnorm h0
      rw [gnorm_tateVar, gnorm_zero] at this
      linarith
    have hιx : ι x ≠ 0 := fun h0 => hx0 (hinj (by rw [h0, map_zero]))
    let y : B ⧸ m.val := (ι x)⁻¹
    have hint_hom : ι.toRingHom.IsIntegral := RingHom.IsIntegral.of_finite hfin
    obtain ⟨P, hPm, hPy⟩ := hint_hom y
    let n0 : ℕ := P.natDegree
    have hsum_eq : ∑ j ∈ Finset.range (n0 + 1), ι (P.coeff j) * y ^ j = 0 := by
      dsimp only [n0]
      rw [← hPy, Polynomial.eval₂_eq_sum_range]
      rfl
    have hmul : (ι x) ^ n0 * ∑ j ∈ Finset.range (n0 + 1), ι (P.coeff j) * y ^ j = 0 := by
      rw [hsum_eq, mul_zero]
    rw [Finset.mul_sum] at hmul
    have hterm : ∀ j ∈ Finset.range (n0 + 1),
        (ι x) ^ n0 * (ι (P.coeff j) * y ^ j) = ι (P.coeff j * x ^ (n0 - j)) := by
      intro j hj
      have hjle : j ≤ n0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [map_mul, map_pow]
      have hxy : (ι x) ^ n0 * y ^ j = (ι x) ^ (n0 - j) := by
        have hsplit : n0 = (n0 - j) + j := (Nat.sub_add_cancel hjle).symm
        conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow]
        simp [y, mul_inv_cancel₀ hιx]
      calc (ι x) ^ n0 * (ι (P.coeff j) * y ^ j)
          = ι (P.coeff j) * ((ι x) ^ n0 * y ^ j) := by ring
        _ = ι (P.coeff j) * (ι x) ^ (n0 - j) := by rw [hxy]
    rw [Finset.sum_congr rfl hterm, ← map_sum] at hmul
    have hzero_in : ∑ j ∈ Finset.range (n0 + 1), P.coeff j * x ^ (n0 - j) = 0 :=
      hinj (by rw [hmul, map_zero])
    have hconst := congr_arg (fun f : TN K (d' + 1) => constantCoeff f.1) hzero_in
    rw [AddSubmonoidClass.coe_finsetSum, map_sum, Subalgebra.coe_zero, map_zero] at hconst
    rw [Finset.sum_range_succ] at hconst
    have hprev : ∑ j ∈ Finset.range n0,
        constantCoeff (P.coeff j * x ^ (n0 - j)).1 = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjlt : j < n0 := Finset.mem_range.mp hj
      have hsub_ne : n0 - j ≠ 0 := by omega
      rw [Subalgebra.coe_mul, map_mul, Subalgebra.coe_pow, map_pow]
      have hx_c : constantCoeff x.1 = 0 := constantCoeff_X _
      rw [hx_c, zero_pow hsub_ne, mul_zero]
    rw [hprev, zero_add, Nat.sub_self, pow_zero, mul_one, ← Polynomial.leadingCoeff,
      hPm.leadingCoeff, Subalgebra.coe_one, map_one] at hconst
    exact one_ne_zero hconst
  subst hd0
  have hcomp : (algebraMap K (B ⧸ m.val)).Finite := by
    have heq : algebraMap K (B ⧸ m.val) =
        ι.toRingHom.comp (tateZeroEquiv (K := K)).symm.toRingHom := by
      ext a
      change algebraMap K (B ⧸ m.val) a = ι (algebraMap K (TN K 0) a)
      rw [AlgHom.commutes]
    rw [heq]
    exact hfin.comp (RingHom.Finite.of_surjective _ (tateZeroEquiv (K := K)).symm.surjective)
  exact RingHom.finite_algebraMap.mp hcomp

lemma isField_of_finiteDimensional_domain {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    [IsDomain R] [FiniteDimensional K R] : IsField R := by
  refine ⟨exists_pair_ne R, mul_comm, fun {a} ha => ?_⟩
  have hint : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  let P : Polynomial K := minpoly K a
  have hirr : Irreducible P := minpoly.irreducible hint
  have hP0 : P.coeff 0 ≠ 0 := by
    intro h0
    rcases Polynomial.X_dvd_iff.mpr h0 with ⟨Q, hQ⟩
    rcases hirr.isUnit_or_isUnit hQ with hU | hU
    · exact Polynomial.not_isUnit_X hU
    · have hroot : Polynomial.aeval a P = 0 := minpoly.aeval K a
      rw [hQ, map_mul, Polynomial.aeval_X] at hroot
      have hQ0 : Polynomial.aeval a Q ≠ 0 := by
        obtain ⟨u, hu⟩ := hU
        have h1 : Polynomial.aeval a (Q * ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K)) = 1 := by
          rw [← hu, Units.mul_inv, map_one]
        rw [map_mul] at h1
        exact left_ne_zero_of_mul_eq_one h1
      exact ha ((mul_eq_zero.mp hroot).resolve_right hQ0)
  have hroot : ∑ j ∈ Finset.range (P.natDegree + 1), algebraMap K R (P.coeff j) * a ^ j = 0 := by
    have h1 := minpoly.aeval K a
    rw [Polynomial.aeval_eq_sum_range] at h1
    simpa only [Algebra.smul_def] using h1
  rw [Finset.sum_range_succ'] at hroot
  simp only [pow_zero, mul_one] at hroot
  let b : R := -(algebraMap K R (P.coeff 0)⁻¹) *
    ∑ j ∈ Finset.range P.natDegree, algebraMap K R (P.coeff (j + 1)) * a ^ j
  refine ⟨b, ?_⟩
  have hfactor : ∑ j ∈ Finset.range P.natDegree,
      algebraMap K R (P.coeff (j + 1)) * a ^ (j + 1) =
      a * ∑ j ∈ Finset.range P.natDegree, algebraMap K R (P.coeff (j + 1)) * a ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
  rw [hfactor] at hroot
  calc a * b = -(algebraMap K R (P.coeff 0)⁻¹) *
          (a * ∑ j ∈ Finset.range P.natDegree, algebraMap K R (P.coeff (j + 1)) * a ^ j) := by
            simp [b]; ring
    _ = -(algebraMap K R (P.coeff 0)⁻¹) * (-(algebraMap K R (P.coeff 0))) := by
          congr 1; linear_combination hroot
    _ = algebraMap K R ((P.coeff 0)⁻¹ * P.coeff 0) := by rw [map_mul]; ring
    _ = 1 := by rw [inv_mul_cancel₀ hP0, map_one]

lemma comap_isMaximal (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) (ψ : A →ₐ[K] B) (m : MaxSpec B) :
    (Ideal.comap ψ m.val).IsMaximal := by
  have : m.val.IsMaximal := m.property
  let _ : Field (B ⧸ m.val) := Ideal.Quotient.field m.val
  have hfinB : FiniteDimensional K (B ⧸ m.val) := finiteDimensional_quotient_maximal p K hB m
  let q := Ideal.comap ψ m.val
  let φ : (A ⧸ q) →ₐ[K] (B ⧸ m.val) :=
    Ideal.Quotient.liftₐ q ((Ideal.Quotient.mkₐ K m.val).comp ψ)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hmem : ψ a ∈ m.val := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have : FiniteDimensional K (A ⧸ q) := FiniteDimensional.of_injective φ.toLinearMap hφ_inj
  have : IsDomain (A ⧸ q) := Function.Injective.isDomain φ.toRingHom hφ_inj
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient q).mpr
    (isField_of_finiteDimensional_domain (K := K))

lemma spectralNorm_map_algHom {K E L : Type*} [NormedField K] [Field E] [Field L]
    [Algebra K E] [Algebra K L] (φ : E →ₐ[K] L) (x : E) :
    spectralNorm K L (φ x) = spectralNorm K E x := by
  let _ : Algebra E L := φ.toRingHom.toAlgebra
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  exact (spectralNorm.eq_of_tower (K := K) (E := E) (L := L) x).symm

lemma evalNorm_comp (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (_hB : IsAffinoidAlgebra K B) (ψ : A →ₐ[K] B) (m : MaxSpec B) (n : MaxSpec A)
    (hmn : Ideal.comap ψ m.val = n.val) (f : A) :
    evalNorm K B m (ψ f) = evalNorm K A n f := by
  unfold evalNorm
  have : m.val.IsMaximal := m.property
  have : n.val.IsMaximal := n.property
  let _ : Field (B ⧸ m.val) := Ideal.Quotient.field m.val
  let _ : Field (A ⧸ n.val) := Ideal.Quotient.field n.val
  let φ : (A ⧸ n.val) →ₐ[K] (B ⧸ m.val) :=
    Ideal.Quotient.liftₐ n.val ((Ideal.Quotient.mkₐ K m.val).comp ψ)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← hmn] at ha; exact ha))
  exact spectralNorm_map_algHom φ (Ideal.Quotient.mk n.val f)

lemma evalNorm_eq_zero_iff (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {B : Type} [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) (m : MaxSpec B) (f : B) :
    evalNorm K B m f = 0 ↔ f ∈ m.val := by
  have : m.val.IsMaximal := m.property
  let _ : Field (B ⧸ m.val) := Ideal.Quotient.field m.val
  have hfinB : FiniteDimensional K (B ⧸ m.val) := finiteDimensional_quotient_maximal p K hB m
  have : Algebra.IsAlgebraic K (B ⧸ m.val) := Algebra.IsAlgebraic.of_finite K (B ⧸ m.val)
  change spectralNorm K (B ⧸ m.val) (Ideal.Quotient.mk m.val f) = 0 ↔ f ∈ m.val
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    exact eq_zero_of_map_spectralNorm_eq_zero h (Algebra.IsAlgebraic.isAlgebraic _)
  · intro h; rw [h, spectralNorm_zero]

lemma evalNorm_add_le_max (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {B : Type} [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) (m : MaxSpec B) (f g : B) :
    evalNorm K B m (f + g) ≤ max (evalNorm K B m f) (evalNorm K B m g) := by
  have : m.val.IsMaximal := m.property
  let _ : Field (B ⧸ m.val) := Ideal.Quotient.field m.val
  have hfinB : FiniteDimensional K (B ⧸ m.val) := finiteDimensional_quotient_maximal p K hB m
  have : Algebra.IsAlgebraic K (B ⧸ m.val) := Algebra.IsAlgebraic.of_finite K (B ⧸ m.val)
  change spectralNorm K (B ⧸ m.val) (Ideal.Quotient.mk m.val (f + g)) ≤ _
  rw [map_add]
  exact isNonarchimedean_spectralNorm _ _

lemma evalNorm_neg (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {B : Type} [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) (m : MaxSpec B) (f : B) :
    evalNorm K B m (-f) = evalNorm K B m f := by
  have : m.val.IsMaximal := m.property
  let _ : Field (B ⧸ m.val) := Ideal.Quotient.field m.val
  have hfinB : FiniteDimensional K (B ⧸ m.val) := finiteDimensional_quotient_maximal p K hB m
  have : Algebra.IsAlgebraic K (B ⧸ m.val) := Algebra.IsAlgebraic.of_finite K (B ⧸ m.val)
  change spectralNorm K (B ⧸ m.val) (Ideal.Quotient.mk m.val (-f)) = _
  rw [map_neg]
  exact spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic _)

lemma evalNorm_sub_le_max (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {B : Type} [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) (m : MaxSpec B) (f g : B) :
    evalNorm K B m (f - g) ≤ max (evalNorm K B m f) (evalNorm K B m g) := by
  rw [sub_eq_add_neg, ← evalNorm_neg p K hB m g]
  exact evalNorm_add_le_max p K hB m f (-g)

lemma evalNorm_mul (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {B : Type} [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) (m : MaxSpec B) (f g : B) :
    evalNorm K B m (f * g) = evalNorm K B m f * evalNorm K B m g := by
  have : m.val.IsMaximal := m.property
  let _ : Field (B ⧸ m.val) := Ideal.Quotient.field m.val
  have : CompleteSpace K := completeSpace_of_padic p K
  have hfinB : FiniteDimensional K (B ⧸ m.val) := finiteDimensional_quotient_maximal p K hB m
  have : Algebra.IsAlgebraic K (B ⧸ m.val) := Algebra.IsAlgebraic.of_finite K (B ⧸ m.val)
  unfold evalNorm
  rw [map_mul]
  have hmul := spectralAlgNorm_mul (K := K) (L := B ⧸ m.val)
    (Ideal.Quotient.mk m.val f) (Ideal.Quotient.mk m.val g)
  simpa [spectralAlgNorm_def] using hmul

lemma evalNorm_pow (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {B : Type} [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) (m : MaxSpec B) (f : B) (k : ℕ) :
    evalNorm K B m (f ^ k) = evalNorm K B m f ^ k := by
  induction k with
  | zero => simp [evalNorm_one]
  | succ k ih => rw [pow_succ, pow_succ, evalNorm_mul p K hB, ih]

lemma evalNorm_tateVar_le_one (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (n : ℕ) (m : MaxSpec (TN K n)) (i : Fin n) :
    evalNorm K (TN K n) m (tateVar K n i) ≤ 1 := by
  have : CompleteSpace K := completeSpace_of_padic p K
  have : m.val.IsMaximal := m.property
  let _ : Field (TN K n ⧸ m.val) := Ideal.Quotient.field m.val
  have hfin : FiniteDimensional K (TN K n ⧸ m.val) :=
    finiteDimensional_quotient_maximal p K (isAffinoidAlgebra_TN K n) m
  have : Algebra.IsAlgebraic K (TN K n ⧸ m.val) :=
    Algebra.IsAlgebraic.of_finite K (TN K n ⧸ m.val)
  by_contra hgt
  push Not at hgt
  let α : TN K n ⧸ m.val := Ideal.Quotient.mk m.val (tateVar K n i)
  let r : ℝ := spectralNorm K (TN K n ⧸ m.val) α
  have hr1 : 1 < r := hgt
  have hr0 : 0 < r := zero_lt_one.trans hr1
  let P : Polynomial K := minpoly K α
  have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hdeg_pos : 0 < P.natDegree := minpoly.natDegree_pos hint
  have hPm : P.Monic := minpoly.monic hint
  have hc0_norm : ‖P.coeff 0‖ = r ^ P.natDegree := by
    have h1 : r = ‖P.coeff 0‖ ^ (1 / (P.natDegree : ℝ)) :=
      spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := K) (L := TN K n ⧸ m.val) α
    have hd_pos : (0 : ℝ) < (P.natDegree : ℝ) := Nat.cast_pos.mpr hdeg_pos
    calc ‖P.coeff 0‖ = (‖P.coeff 0‖ ^ (1 / (P.natDegree : ℝ))) ^ (P.natDegree : ℝ) := by
          rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      _ = r ^ (P.natDegree : ℝ) := by rw [← h1]
      _ = r ^ P.natDegree := Real.rpow_natCast r P.natDegree
  have hc0_ne : P.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc0_norm
    exact (pow_pos hr0 P.natDegree).ne hc0_norm
  have hcoeff_lt : ∀ j, 1 ≤ j → j ≤ P.natDegree → ‖P.coeff j‖ < ‖P.coeff 0‖ := by
    intro j hj1 hjle
    rw [hc0_norm]
    rcases hjle.eq_or_lt with rfl | hjlt
    · rw [← Polynomial.leadingCoeff, hPm.leadingCoeff, norm_one]
      exact one_lt_pow₀ hr1 hdeg_pos.ne'
    · have hterm_le : spectralValueTerms P j ≤ r := by
        change spectralValueTerms P j ≤ ⨆ k, spectralValueTerms P k
        exact le_ciSup (spectralValueTerms_bddAbove P) j
      rw [spectralValueTerms_of_lt_natDegree P hjlt] at hterm_le
      have hd_pos : (0 : ℝ) < ((P.natDegree - j : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by omega)
      have hpow_le : ‖P.coeff j‖ ≤ r ^ (P.natDegree - j) := by
        have hcast : (P.natDegree : ℝ) - (j : ℝ) = ((P.natDegree - j : ℕ) : ℝ) :=
          (Nat.cast_sub hjlt.le).symm
        calc ‖P.coeff j‖
            = (‖P.coeff j‖ ^ (1 / ((P.natDegree - j : ℕ) : ℝ))) ^ ((P.natDegree - j : ℕ) : ℝ) := by
                rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
          _ ≤ r ^ ((P.natDegree - j : ℕ) : ℝ) := by
                rw [hcast] at hterm_le
                exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hterm_le hd_pos.le
          _ = r ^ (P.natDegree - j) := Real.rpow_natCast r _
      exact hpow_le.trans_lt (pow_lt_pow_right₀ hr1 (by omega))
  let h : TN K n := ∑ j ∈ Finset.range P.natDegree,
    ((P.coeff 0)⁻¹ * P.coeff (j + 1)) • (tateVar K n i) ^ (j + 1)
  have hh_lt : gnorm h < 1 := by
    have hterm_lt : ∀ j ∈ Finset.range P.natDegree,
        gnorm (((P.coeff 0)⁻¹ * P.coeff (j + 1)) • (tateVar K n i) ^ (j + 1)) < 1 := by
      intro j hj
      have hjlt : j < P.natDegree := Finset.mem_range.mp hj
      rw [gnorm_smul, gnorm_pow, gnorm_tateVar, one_pow, mul_one, norm_mul, norm_inv]
      have hlt := hcoeff_lt (j + 1) (by omega) (by omega)
      have hc0_pos : 0 < ‖P.coeff 0‖ := norm_pos_iff.mpr hc0_ne
      rw [inv_mul_lt_iff₀ hc0_pos, mul_one]
      exact hlt
    have hne : (Finset.range P.natDegree).Nonempty := Finset.nonempty_range_iff.mpr hdeg_pos.ne'
    have hle := MvPowerSeries.Finset.Nonempty.map_sum_le_sup'_map gnorm hne
      (fun j => ((P.coeff 0)⁻¹ * P.coeff (j + 1)) • (tateVar K n i) ^ (j + 1)) gnorm_add_le_max
    exact hle.trans_lt ((Finset.sup'_lt_iff hne).mpr hterm_lt)
  have hunit : IsUnit (1 + h) := isUnit_one_add_of_gnorm_lt_one hh_lt
  have h1h_eq : 1 + h = (P.coeff 0)⁻¹ • Polynomial.aeval (tateVar K n i) P := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', smul_add, Finset.smul_sum]
    simp only [pow_zero, h]
    rw [add_comm (1 : TN K n) _]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul]
    · rw [← mul_smul, inv_mul_cancel₀ hc0_ne, one_smul]
  have hzero_img : Ideal.Quotient.mk m.val (1 + h) = 0 := by
    rw [h1h_eq]
    have hmk_aeval : (Ideal.Quotient.mkₐ K m.val) (Polynomial.aeval (tateVar K n i) P) =
        Polynomial.aeval α P := by
      rw [← Polynomial.aeval_algHom_apply]
      rfl
    change (Ideal.Quotient.mkₐ K m.val) ((P.coeff 0)⁻¹ • Polynomial.aeval (tateVar K n i) P) = 0
    rw [map_smul, hmk_aeval, minpoly.aeval K α, smul_zero]
  have hunit_img : IsUnit (Ideal.Quotient.mk m.val (1 + h)) := hunit.map (Ideal.Quotient.mk m.val)
  rw [hzero_img] at hunit_img
  exact not_isUnit_zero hunit_img

noncomputable def mvPolyToTN (K : Type) [NormedField K] [IsUltrametricDist K] (n : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] TN K n :=
  MvPolynomial.aeval (tateVar K n)

lemma inclLast_tateVar {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {n : ℕ} (i : Fin n) :
    inclLast (tateVar K n i) = tateVar K (n + 1) (Fin.castSucc i) := by
  apply ext_sliceCoeff
  intro j
  rw [sliceCoeff_inclLast]
  ext u
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, coeff_sliceCoeff]
    change coeff u (X i : MvPowerSeries (Fin n) K) =
      coeff (snocFinsupp u 0) (X (Fin.castSucc i) : MvPowerSeries (Fin (n + 1)) K)
    rw [coeff_X, coeff_X]
    by_cases hu : u = Finsupp.single i 1
    · subst hu
      have heq : snocFinsupp (Finsupp.single i 1) 0 = Finsupp.single (Fin.castSucc i) 1 := by
        simp [snocFinsupp]
      simp [heq]
    · have hne : snocFinsupp u 0 ≠ Finsupp.single (Fin.castSucc i) 1 := by
        intro h
        have := congr_arg initFinsupp h
        have h1 : initFinsupp (Finsupp.single (Fin.castSucc i) 1) = Finsupp.single i 1 := by
          ext k
          simp only [initFinsupp_apply, Finsupp.single_apply]
          by_cases hik : i = k
          · subst hik; simp
          · simp [hik, Fin.castSucc_inj]
        rw [initFinsupp_snoc, h1] at this
        exact hu this
      simp [hu, hne]
  · simp only [hj, ↓reduceIte, coeff_sliceCoeff, Subalgebra.coe_zero, map_zero]
    change 0 = coeff (snocFinsupp u j) (X (Fin.castSucc i) : MvPowerSeries (Fin (n + 1)) K)
    rw [coeff_X]
    have hne : snocFinsupp u j ≠ Finsupp.single (Fin.castSucc i) 1 := by
      intro h
      have := congr_arg (fun t : Fin (n + 1) →₀ ℕ => t (Fin.last n)) h
      simp at this
      exact hj this
    simp [hne]

lemma coeff_rename_castSucc {R : Type*} [CommSemiring R] {n : ℕ}
    (q : MvPolynomial (Fin n) R) (t : Fin (n + 1) →₀ ℕ) :
    MvPolynomial.coeff t (MvPolynomial.rename Fin.castSucc q) =
      if t (Fin.last n) = 0 then MvPolynomial.coeff (initFinsupp t) q else 0 := by
  induction q using MvPolynomial.induction_on' with
  | add f g ihf ihg =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ihf, ihg]
    split_ifs <;> simp
  | monomial u a =>
    rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h0 : t (Fin.last n) = 0
    · rw [if_pos h0]
      have heq_iff : u.mapDomain Fin.castSucc = t ↔ u = initFinsupp t := by
        constructor
        · intro h; ext i; rw [initFinsupp_apply, ← h,
            Finsupp.mapDomain_apply (Fin.castSucc_injective n)]
        · intro h; ext k
          refine Fin.lastCases ?_ ?_ k
          · rw [h0, Finsupp.mapDomain_of_notMem_range]
            rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
          · intro i; rw [Finsupp.mapDomain_apply (Fin.castSucc_injective n), h, initFinsupp_apply]
      by_cases hu : u = initFinsupp t
      · rw [if_pos (heq_iff.mpr hu), if_pos hu]
      · rw [if_neg (mt heq_iff.mp hu), if_neg hu]
    · rw [if_neg h0]
      have hne : u.mapDomain Fin.castSucc ≠ t := by
        intro h
        have h1 : (u.mapDomain Fin.castSucc) (Fin.last n) = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
        rw [h] at h1
        exact h0 h1
      rw [if_neg hne]

lemma exists_poly_mod_span_monic (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    ∀ (n : ℕ) (P : Fin n → Polynomial K),
      (∀ i, (P i).Monic ∧ ∀ j, ‖(P i).coeff j‖ ≤ 1) →
      ∀ f : TN K n, ∃ r : MvPolynomial (Fin n) K,
        (∀ t, ‖MvPolynomial.coeff t r‖ ≤ gnorm f) ∧
        f - mvPolyToTN K n r ∈
          Ideal.span (Set.range fun i : Fin n => Polynomial.aeval (tateVar K n i) (P i)) := by
  have : CompleteSpace K := completeSpace_of_padic p K
  intro n
  induction n with
  | zero =>
    intro P _ f
    refine ⟨MvPolynomial.C (coeff 0 f.1), ?_, ?_⟩
    · intro t
      have ht : t = 0 := by ext i; exact Fin.elim0 i
      subst ht
      simp only [MvPolynomial.coeff_C, ↓reduceIte]
      exact norm_coeff_le_gnorm f 0
    · have heq : f = mvPolyToTN K 0 (MvPolynomial.C (coeff 0 f.1)) := by
        rw [mvPolyToTN, MvPolynomial.aeval_C]
        ext t
        have ht : t = 0 := by ext i; exact Fin.elim0 i
        subst ht
        change coeff (0 : Fin 0 →₀ ℕ) f.1 = coeff 0 (C (coeff 0 f.1))
        simp
      rw [← heq, sub_self]
      exact Ideal.zero_mem _
  | succ n ih =>
    intro P hP f
    let Plast : Polynomial (TN K n) := (P (Fin.last n)).map (algebraMap K (TN K n))
    have hPlast_m : Plast.Monic := (hP (Fin.last n)).1.map _
    have hPlast_n : ∀ j, gnorm (Plast.coeff j) ≤ 1 := by
      intro j
      rw [Polynomial.coeff_map, gnorm_C]
      exact (hP (Fin.last n)).2 j
    obtain ⟨q, r0, hdiv, hr0_deg, _, hr0_norm⟩ := weierstrass_div_monic hPlast_m hPlast_n f
    have hr0_coeff_le : ∀ j, gnorm (r0.coeff j) ≤ gnorm f :=
      (gnorm_polyToTN_le_iff r0 (gnorm_nonneg f)).mp hr0_norm
    let Pinit : Fin n → Polynomial K := fun i => P (Fin.castSucc i)
    have hPinit : ∀ i, (Pinit i).Monic ∧ ∀ j, ‖(Pinit i).coeff j‖ ≤ 1 :=
      fun i => hP (Fin.castSucc i)
    have hrec : ∀ j : ℕ, ∃ rj : MvPolynomial (Fin n) K,
        (∀ u, ‖MvPolynomial.coeff u rj‖ ≤ gnorm (r0.coeff j)) ∧
        r0.coeff j - mvPolyToTN K n rj ∈
          Ideal.span (Set.range fun i : Fin n => Polynomial.aeval (tateVar K n i) (Pinit i)) :=
      fun j => ih Pinit hPinit (r0.coeff j)
    choose rj hrj_norm hrj_mem using hrec
    let s : ℕ := Plast.natDegree
    let r : MvPolynomial (Fin (n + 1)) K :=
      ∑ j ∈ Finset.range s, MvPolynomial.rename Fin.castSucc (rj j) *
        (MvPolynomial.X (Fin.last n)) ^ j
    refine ⟨r, ?_, ?_⟩
    · intro t
      have hcoeff_r : MvPolynomial.coeff t r =
          if t (Fin.last n) < s then
            MvPolynomial.coeff (initFinsupp t) (rj (t (Fin.last n))) else 0 := by
        dsimp only [r]
        rw [MvPolynomial.coeff_sum]
        have hterm : ∀ j, MvPolynomial.coeff t
            (MvPolynomial.rename Fin.castSucc (rj j) * (MvPolynomial.X (Fin.last n)) ^ j) =
            if t (Fin.last n) = j then MvPolynomial.coeff (initFinsupp t) (rj j) else 0 := by
          intro j
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
          have hle_iff : Finsupp.single (Fin.last n) j ≤ t ↔ j ≤ t (Fin.last n) :=
            Finsupp.single_le_iff
          by_cases hjt : t (Fin.last n) = j
          · rw [if_pos hjt, if_pos (hle_iff.mpr hjt.ge), mul_one, coeff_rename_castSucc]
            have hlast0 : (t - Finsupp.single (Fin.last n) j) (Fin.last n) = 0 := by
              simp [hjt]
            have hinit_eq : initFinsupp (t - Finsupp.single (Fin.last n) j) = initFinsupp t := by
              ext i
              rw [initFinsupp_apply, initFinsupp_apply, Finsupp.tsub_apply,
                Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), Nat.sub_zero]
            rw [if_pos hlast0, hinit_eq]
          · rw [if_neg hjt]
            split_ifs with hle
            · rw [mul_one, coeff_rename_castSucc]
              have hpos : (t - Finsupp.single (Fin.last n) j) (Fin.last n) ≠ 0 := by
                have := hle_iff.mp hle
                simp; omega
              rw [if_neg hpos]
            · rfl
        simp_rw [hterm]
        by_cases hlt : t (Fin.last n) < s
        · rw [if_pos hlt, Finset.sum_eq_single (t (Fin.last n))]
          · simp
          · intro j _ hne; simp [Ne.symm hne]
          · intro h; exfalso; exact h (Finset.mem_range.mpr hlt)
        · rw [if_neg hlt]
          apply Finset.sum_eq_zero
          intro j hj
          have := Finset.mem_range.mp hj
          simp [show t (Fin.last n) ≠ j by omega]
      rw [hcoeff_r]
      split_ifs
      · exact (hrj_norm _ _).trans (hr0_coeff_le _)
      · rw [norm_zero]; exact gnorm_nonneg f
    · let I := Ideal.span (Set.range fun i : Fin (n + 1) =>
        Polynomial.aeval (tateVar K (n + 1) i) (P i))
      have hPlast_eq : polyToTN Plast =
          Polynomial.aeval (tateVar K (n + 1) (Fin.last n)) (P (Fin.last n)) := by
        simp only [Plast, polyToTN, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_map,
          AlgHom.comp_algebraMap, Polynomial.aeval_def]
      have hPlast_mem : polyToTN Plast ∈ I := by
        rw [hPlast_eq]
        exact Ideal.subset_span ⟨Fin.last n, rfl⟩
      have hincl_mem : ∀ x ∈ Ideal.span (Set.range fun i : Fin n =>
          Polynomial.aeval (tateVar K n i) (Pinit i)), inclLast x ∈ I := by
        intro x hx
        have hle : Ideal.map inclLast.toRingHom
            (Ideal.span (Set.range fun i : Fin n =>
              Polynomial.aeval (tateVar K n i) (Pinit i))) ≤ I := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          have hcomm : inclLast (Polynomial.aeval (tateVar K n i) (Pinit i)) =
              Polynomial.aeval (tateVar K (n + 1) (Fin.castSucc i)) (P (Fin.castSucc i)) := by
            rw [← Polynomial.aeval_algHom_apply, inclLast_tateVar]
          change inclLast (Polynomial.aeval (tateVar K n i) (Pinit i)) ∈ I
          rw [hcomm]
          exact Ideal.subset_span ⟨Fin.castSucc i, rfl⟩
        exact hle (Ideal.mem_map_of_mem _ hx)
      have hmv_rename : ∀ p0 : MvPolynomial (Fin n) K,
          mvPolyToTN K (n + 1) (MvPolynomial.rename Fin.castSucc p0) =
            inclLast (mvPolyToTN K n p0) := by
        intro p0
        have hcomp : (mvPolyToTN K (n + 1)).comp (MvPolynomial.rename Fin.castSucc) =
            inclLast.comp (mvPolyToTN K n) := by
          apply MvPolynomial.algHom_ext
          intro i
          simp [mvPolyToTN, inclLast_tateVar]
        exact AlgHom.congr_fun hcomp p0
      have hr0_sum : polyToTN r0 = ∑ j ∈ Finset.range s,
          inclLast (r0.coeff j) * (tateVar K (n + 1) (Fin.last n)) ^ j := by
        have h1 : r0 = ∑ j ∈ Finset.range s, Polynomial.C (r0.coeff j) * Polynomial.X ^ j := by
          apply Polynomial.ext
          intro j
          rw [Polynomial.finsetSum_coeff]
          simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          by_cases hj : j < s
          · rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hne; simp [Ne.symm hne]
            · intro h; exfalso; exact h (Finset.mem_range.mpr hj)
          · rw [Finset.sum_eq_zero, hr0_deg j (not_lt.mp hj)]
            intro i hi
            have := Finset.mem_range.mp hi
            simp [show j ≠ i by omega]
        conv_lhs => rw [h1]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, polyToTN_C, polyToTN_X]
      have hmv_r : mvPolyToTN K (n + 1) r = ∑ j ∈ Finset.range s,
          inclLast (mvPolyToTN K n (rj j)) * (tateVar K (n + 1) (Fin.last n)) ^ j := by
        simp only [r, map_sum, map_mul, map_pow, hmv_rename]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mvPolyToTN]
      have hdiff_eq : f - mvPolyToTN K (n + 1) r =
          q * polyToTN Plast + ∑ j ∈ Finset.range s,
            inclLast (r0.coeff j - mvPolyToTN K n (rj j)) *
              (tateVar K (n + 1) (Fin.last n)) ^ j := by
        rw [hdiv, hr0_sum, hmv_r]
        have hsum_sub : (∑ j ∈ Finset.range s,
              inclLast (r0.coeff j) * (tateVar K (n + 1) (Fin.last n)) ^ j) -
            (∑ j ∈ Finset.range s,
              inclLast (mvPolyToTN K n (rj j)) * (tateVar K (n + 1) (Fin.last n)) ^ j) =
            ∑ j ∈ Finset.range s, inclLast (r0.coeff j - mvPolyToTN K n (rj j)) *
              (tateVar K (n + 1) (Fin.last n)) ^ j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sub, sub_mul]
        linear_combination hsum_sub
      rw [hdiff_eq]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ q hPlast_mem) ?_
      refine Ideal.sum_mem _ fun j _ => ?_
      exact Ideal.mul_mem_right _ _ (hincl_mem _ (hrj_mem j))

lemma evalNorm_le_gnorm (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (n : ℕ) (m : MaxSpec (TN K n)) (f : TN K n) :
    evalNorm K (TN K n) m f ≤ gnorm f := by
  have : m.val.IsMaximal := m.property
  let _ : Field (TN K n ⧸ m.val) := Ideal.Quotient.field m.val
  have : CompleteSpace K := completeSpace_of_padic p K
  have hfin : FiniteDimensional K (TN K n ⧸ m.val) :=
    finiteDimensional_quotient_maximal p K (isAffinoidAlgebra_TN K n) m
  have : Algebra.IsAlgebraic K (TN K n ⧸ m.val) :=
    Algebra.IsAlgebraic.of_finite K (TN K n ⧸ m.val)
  let P : Fin n → Polynomial K := fun i => minpoly K (Ideal.Quotient.mk m.val (tateVar K n i))
  have hP : ∀ i, (P i).Monic ∧ ∀ j, ‖(P i).coeff j‖ ≤ 1 := by
    intro i
    have hint : IsIntegral K (Ideal.Quotient.mk m.val (tateVar K n i)) :=
      Algebra.IsIntegral.isIntegral _
    refine ⟨minpoly.monic hint, ?_⟩
    have hle1 : spectralValue (P i) ≤ 1 := evalNorm_tateVar_le_one p K n m i
    exact (spectralValue_le_one_iff (minpoly.monic hint)).mp hle1
  obtain ⟨r, hr_norm, hr_mem⟩ := exists_poly_mod_span_monic p K n P hP f
  have hspan_le : Ideal.span (Set.range fun i : Fin n =>
      Polynomial.aeval (tateVar K n i) (P i)) ≤ m.val := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem]
    change (Ideal.Quotient.mkₐ K m.val) (Polynomial.aeval (tateVar K n i) (P i)) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact minpoly.aeval K _
  have hfeq : Ideal.Quotient.mk m.val f = Ideal.Quotient.mk m.val (mvPolyToTN K n r) :=
    Ideal.Quotient.eq.mpr (hspan_le hr_mem)
  have hev_eq : evalNorm K (TN K n) m f = evalNorm K (TN K n) m (mvPolyToTN K n r) := by
    unfold evalNorm; rw [hfeq]
  rw [hev_eq]
  rw [r.as_sum, map_sum]
  rcases r.support.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.sum_empty, evalNorm_zero]; exact gnorm_nonneg f
  · refine (MvPowerSeries.Finset.Nonempty.map_sum_le_sup'_map (evalNorm K (TN K n) m) hne _
      (evalNorm_add_le_max p K (isAffinoidAlgebra_TN K n) m)).trans ?_
    refine Finset.sup'_le hne _ fun t _ => ?_
    have hmon : mvPolyToTN K n (MvPolynomial.monomial t (MvPolynomial.coeff t r)) =
        algebraMap K (TN K n) (MvPolynomial.coeff t r) *
          t.prod (fun i k => (tateVar K n i) ^ k) := by
      simp [mvPolyToTN, MvPolynomial.aeval_monomial]
    rw [hmon, evalNorm_mul p K (isAffinoidAlgebra_TN K n), evalNorm_C]
    have hprod_le : evalNorm K (TN K n) m (t.prod fun i k => (tateVar K n i) ^ k) ≤ 1 := by
      rw [Finsupp.prod]
      induction t.support using Finset.induction_on with
      | empty => simp [evalNorm_one]
      | insert i S hi ih =>
        rw [Finset.prod_insert hi, evalNorm_mul p K (isAffinoidAlgebra_TN K n),
          evalNorm_pow p K (isAffinoidAlgebra_TN K n)]
        have hi1 : evalNorm K (TN K n) m (tateVar K n i) ^ t i ≤ 1 :=
          pow_le_one₀ (evalNorm_nonneg m _) (evalNorm_tateVar_le_one p K n m i)
        exact (mul_le_mul hi1 ih (evalNorm_nonneg m _) zero_le_one).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)).trans
      (by simpa using hr_norm t)

end ResidueFieldsAndEvalNorm

section AlgClosedResidueAndMaxModulus

def OK (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := { x : K | ‖x‖ ≤ 1 }
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  neg_mem' {a} ha := by simpa using ha
  mul_mem' {a b} ha hb := by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans (by norm_num)

def mK (K : Type) [NormedField K] [IsUltrametricDist K] : Ideal (OK K) where
  carrier := { x : OK K | ‖(x : K)‖ < 1 }
  zero_mem' := by simp
  add_mem' {a b} ha hb :=
    (IsUltrametricDist.norm_add_le_max (a : K) (b : K)).trans_lt (max_lt ha hb)
  smul_mem' r {x} hx := by
    change ‖(r : K) * (x : K)‖ < 1
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right r.2 (norm_nonneg _)).trans_lt (by simpa using hx)

lemma mK_isMaximal (K : Type) [NormedField K] [IsUltrametricDist K] : (mK K).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => by change ‖(1 : K)‖ < 1 at h1; simp at h1, fun J x hle hxm hxJ => ?_⟩
  have hnorm1 : ‖(x : K)‖ = 1 := le_antisymm x.2 (not_lt.mp hxm)
  have hx0 : (x : K) ≠ 0 := fun h => by rw [h, norm_zero] at hnorm1; linarith
  have hinv_mem : (x : K)⁻¹ ∈ OK K := by
    change ‖(x : K)⁻¹‖ ≤ 1
    rw [norm_inv, hnorm1, inv_one]
  have hmul : (⟨(x : K)⁻¹, hinv_mem⟩ : OK K) * x = 1 := by
    apply Subtype.ext; exact inv_mul_cancel₀ hx0
  rw [← hmul]
  exact J.mul_mem_left _ hxJ

abbrev ResField (K : Type) [NormedField K] [IsUltrametricDist K] : Type :=
  OK K ⧸ mK K

noncomputable def OKbar (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] : Subring (AlgebraicClosure K) where
  carrier := { x | spectralNorm K (AlgebraicClosure K) x ≤ 1 }
  zero_mem' := by simp [spectralNorm_zero]
  one_mem' := by simp [spectralNorm_one]
  add_mem' {a b} ha hb :=
    (isNonarchimedean_spectralNorm a b).trans (max_le ha hb)
  neg_mem' {a} ha := by
    change spectralNorm K (AlgebraicClosure K) (-a) ≤ 1
    rwa [spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic a)]
  mul_mem' {a b} ha hb := by
    have : CompleteSpace K := completeSpace_of_padic p K
    change spectralNorm K (AlgebraicClosure K) (a * b) ≤ 1
    have hmul : spectralNorm K (AlgebraicClosure K) (a * b) =
        spectralNorm K (AlgebraicClosure K) a * spectralNorm K (AlgebraicClosure K) b := by
      simpa [spectralAlgNorm_def] using
        spectralAlgNorm_mul (K := K) (L := AlgebraicClosure K) a b
    rw [hmul]
    exact (mul_le_mul ha hb (spectralNorm_nonneg _) zero_le_one).trans (by norm_num)

noncomputable def mKbar (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] : Ideal (OKbar p K) where
  carrier := { x : OKbar p K | spectralNorm K (AlgebraicClosure K) x.1 < 1 }
  zero_mem' := by simp [spectralNorm_zero]
  add_mem' {a b} ha hb :=
    (isNonarchimedean_spectralNorm a.1 b.1).trans_lt (max_lt ha hb)
  smul_mem' r {x} hx := by
    have : CompleteSpace K := completeSpace_of_padic p K
    change spectralNorm K (AlgebraicClosure K) (r.1 * x.1) < 1
    have hmul : spectralNorm K (AlgebraicClosure K) (r.1 * x.1) =
        spectralNorm K (AlgebraicClosure K) r.1 * spectralNorm K (AlgebraicClosure K) x.1 := by
      simpa [spectralAlgNorm_def] using
        spectralAlgNorm_mul (K := K) (L := AlgebraicClosure K) r.1 x.1
    rw [hmul]
    exact (mul_le_mul_of_nonneg_right r.2 (spectralNorm_nonneg _)).trans_lt (by simpa using hx)

lemma mKbar_isMaximal (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] : (mKbar p K).IsMaximal := by
  have : CompleteSpace K := completeSpace_of_padic p K
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => by
    change spectralNorm K (AlgebraicClosure K) 1 < 1 at h1
    rw [spectralNorm_one] at h1; linarith, fun J x hle hxm hxJ => ?_⟩
  have hnorm1 : spectralNorm K (AlgebraicClosure K) x.1 = 1 := le_antisymm x.2 (not_lt.mp hxm)
  have hx0 : x.1 ≠ 0 := fun h => by rw [h, spectralNorm_zero] at hnorm1; linarith
  have hinv_norm : spectralNorm K (AlgebraicClosure K) (x.1)⁻¹ = 1 := by
    have hmul : spectralNorm K (AlgebraicClosure K) ((x.1)⁻¹ * x.1) =
        spectralNorm K (AlgebraicClosure K) (x.1)⁻¹ *
          spectralNorm K (AlgebraicClosure K) x.1 := by
      simpa [spectralAlgNorm_def] using
        spectralAlgNorm_mul (K := K) (L := AlgebraicClosure K) (x.1)⁻¹ x.1
    rw [inv_mul_cancel₀ hx0, spectralNorm_one, hnorm1, mul_one] at hmul
    exact hmul.symm
  have hmul : (⟨(x.1)⁻¹, hinv_norm.le⟩ : OKbar p K) * x = 1 := by
    apply Subtype.ext; exact inv_mul_cancel₀ hx0
  rw [← hmul]
  exact J.mul_mem_left _ hxJ

abbrev ResBar (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] : Type :=
  OKbar p K ⧸ mKbar p K

lemma isAlgClosed_resBar (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    letI : (mKbar p K).IsMaximal := mKbar_isMaximal p K
    letI : Field (ResBar p K) := Ideal.Quotient.field (mKbar p K)
    IsAlgClosed (ResBar p K) := by
  have : CompleteSpace K := completeSpace_of_padic p K
  have : (mKbar p K).IsMaximal := mKbar_isMaximal p K
  let _ : Field (ResBar p K) := Ideal.Quotient.field (mKbar p K)
  refine IsAlgClosed.of_exists_root _ fun q hqm hq_irr => ?_
  have hdeg_pos : 0 < q.natDegree :=
    Nat.pos_of_ne_zero fun h0 =>
      hq_irr.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hqm h0]; exact isUnit_one)
  have hlift : ∀ j : ℕ, ∃ c : OKbar p K, Ideal.Quotient.mk (mKbar p K) c = q.coeff j :=
    fun j => Ideal.Quotient.mk_surjective (q.coeff j)
  choose liftC hliftC using hlift
  let Q : Polynomial (OKbar p K) :=
    Polynomial.X ^ q.natDegree + ∑ j ∈ Finset.range q.natDegree, Polynomial.monomial j (liftC j)
  have hQ_coeff : ∀ j, Q.coeff j =
      if j = q.natDegree then 1 else if j < q.natDegree then liftC j else 0 := by
    intro j
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
    by_cases heq : j = q.natDegree
    · subst heq
      rw [if_pos rfl, if_pos rfl]
      have h0 : ∑ i ∈ Finset.range q.natDegree, (if i = q.natDegree then liftC i else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have := Finset.mem_range.mp hi; simp [show i ≠ q.natDegree by omega]
      rw [h0, add_zero]
    · rw [if_neg heq, if_neg heq, zero_add]
      by_cases hlt : j < q.natDegree
      · rw [if_pos hlt, Finset.sum_eq_single j]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; exfalso; exact h (Finset.mem_range.mpr hlt)
      · rw [if_neg hlt]
        apply Finset.sum_eq_zero; intro i hi
        have := Finset.mem_range.mp hi; simp [show i ≠ j by omega]
  have hQ_deg : Q.natDegree = q.natDegree := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj; rw [hQ_coeff j, if_neg (by omega), if_neg (by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hQ_coeff q.natDegree, if_pos rfl]; exact one_ne_zero
  have hQm : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg, hQ_coeff q.natDegree, if_pos rfl]
  have hQ_red : Q.map (Ideal.Quotient.mk (mKbar p K)) = q := by
    apply Polynomial.ext
    intro j
    rw [Polynomial.coeff_map, hQ_coeff j]
    by_cases heq : j = q.natDegree
    · subst heq; rw [if_pos rfl, map_one, ← Polynomial.leadingCoeff, hqm.leadingCoeff]
    · rw [if_neg heq]
      by_cases hlt : j < q.natDegree
      · rw [if_pos hlt, hliftC j]
      · rw [if_neg hlt, map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  let Qbar : Polynomial (AlgebraicClosure K) := Q.map (OKbar p K).subtype
  have hQbar_m : Qbar.Monic := hQm.map _
  have hQbar_deg : Qbar.natDegree = q.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective, hQ_deg]
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root Qbar (by
    rw [Polynomial.degree_eq_natDegree hQbar_m.ne_zero, hQbar_deg]
    exact Nat.cast_ne_zero.mpr hdeg_pos.ne')
  have hα_mem : α ∈ OKbar p K := by
    change spectralNorm K (AlgebraicClosure K) α ≤ 1
    by_contra hgt
    push Not at hgt
    have hsum : ∑ j ∈ Finset.range (q.natDegree + 1), Qbar.coeff j * α ^ j = 0 := by
      have h1 := hα
      rw [Polynomial.IsRoot, Polynomial.eval_eq_sum_range, hQbar_deg] at h1
      exact h1
    rw [Finset.sum_range_succ] at hsum
    have hlead : Qbar.coeff q.natDegree * α ^ q.natDegree = α ^ q.natDegree := by
      rw [← hQbar_deg, ← Polynomial.leadingCoeff, hQbar_m.leadingCoeff, one_mul]
    rw [hlead] at hsum
    have hα_pow : spectralNorm K (AlgebraicClosure K) (α ^ q.natDegree) =
        (spectralNorm K (AlgebraicClosure K) α) ^ q.natDegree :=
      isPowMul_spectralNorm α hdeg_pos
    have hrest_lt : spectralNorm K (AlgebraicClosure K)
        (∑ j ∈ Finset.range q.natDegree, Qbar.coeff j * α ^ j) <
        (spectralNorm K (AlgebraicClosure K) α) ^ q.natDegree := by
      have hne : (Finset.range q.natDegree).Nonempty :=
        Finset.nonempty_range_iff.mpr hdeg_pos.ne'
      have hle := MvPowerSeries.Finset.Nonempty.map_sum_le_sup'_map
        (spectralNorm K (AlgebraicClosure K)) hne
        (fun j => Qbar.coeff j * α ^ j) isNonarchimedean_spectralNorm
      refine hle.trans_lt ((Finset.sup'_lt_iff hne).mpr fun j hj => ?_)
      have hjlt : j < q.natDegree := Finset.mem_range.mp hj
      have hmul : spectralNorm K (AlgebraicClosure K) (Qbar.coeff j * α ^ j) =
          spectralNorm K (AlgebraicClosure K) (Qbar.coeff j) *
            spectralNorm K (AlgebraicClosure K) (α ^ j) := by
        simpa [spectralAlgNorm_def] using
          spectralAlgNorm_mul (K := K) (L := AlgebraicClosure K) (Qbar.coeff j) (α ^ j)
      rw [hmul]
      have hc_le : spectralNorm K (AlgebraicClosure K) (Qbar.coeff j) ≤ 1 := by
        rw [Polynomial.coeff_map]; exact (Q.coeff j).2
      have hpow_le : spectralNorm K (AlgebraicClosure K) (α ^ j) =
          (spectralNorm K (AlgebraicClosure K) α) ^ j := by
        by_cases hj0 : j = 0
        · subst hj0; simp [spectralNorm_one]
        · exact isPowMul_spectralNorm α (Nat.pos_of_ne_zero hj0)
      rw [hpow_le]
      calc spectralNorm K (AlgebraicClosure K) (Qbar.coeff j) *
            (spectralNorm K (AlgebraicClosure K) α) ^ j
          ≤ 1 * (spectralNorm K (AlgebraicClosure K) α) ^ j :=
            mul_le_mul_of_nonneg_right hc_le (pow_nonneg (spectralNorm_nonneg _) _)
        _ = (spectralNorm K (AlgebraicClosure K) α) ^ j := one_mul _
        _ < (spectralNorm K (AlgebraicClosure K) α) ^ q.natDegree :=
            pow_lt_pow_right₀ hgt hjlt
    have hneg_eq : α ^ q.natDegree = -(∑ j ∈ Finset.range q.natDegree, Qbar.coeff j * α ^ j) := by
      linear_combination hsum
    rw [hneg_eq, spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic _)] at hα_pow
    linarith
  let αO : OKbar p K := ⟨α, hα_mem⟩
  have hQα : Polynomial.eval αO Q = 0 := by
    apply Subtype.ext
    change (OKbar p K).subtype (Polynomial.eval αO Q) = 0
    have h1 := Polynomial.hom_eval₂ Q (RingHom.id (OKbar p K)) (OKbar p K).subtype αO
    rw [RingHom.comp_id] at h1
    rw [show Polynomial.eval αO Q = Polynomial.eval₂ (RingHom.id _) αO Q from rfl, h1]
    simpa [Qbar, Polynomial.eval_map] using hα
  refine ⟨Ideal.Quotient.mk (mKbar p K) αO, ?_⟩
  change Polynomial.eval (Ideal.Quotient.mk (mKbar p K) αO) q = 0
  rw [← hQ_red, Polynomial.eval_map]
  have h2 := Polynomial.hom_eval₂ Q (RingHom.id (OKbar p K)) (Ideal.Quotient.mk (mKbar p K)) αO
  rw [RingHom.comp_id] at h2
  rw [← h2, show Polynomial.eval₂ (RingHom.id _) αO Q = Polynomial.eval αO Q from rfl, hQα,
    map_zero]

noncomputable def okToOKbar (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] : OK K →+* OKbar p K where
  toFun x := ⟨algebraMap K (AlgebraicClosure K) x.1, by
    change spectralNorm K (AlgebraicClosure K) (algebraMap K (AlgebraicClosure K) x.1) ≤ 1
    rw [spectralNorm_extends]; exact x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

noncomputable def resToResBar (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] : ResField K →+* ResBar p K :=
  Ideal.Quotient.lift (mK K) ((Ideal.Quotient.mk (mKbar p K)).comp (okToOKbar p K)) fun x hx => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    change spectralNorm K (AlgebraicClosure K) (algebraMap K (AlgebraicClosure K) x.1) < 1
    rw [spectralNorm_extends]
    exact hx

lemma mvPoly_exists_eval_ne_zero {F : Type*} [Field F] [Infinite F] :
    ∀ (d : ℕ) (q : MvPolynomial (Fin d) F), q ≠ 0 → ∃ x : Fin d → F, MvPolynomial.eval x q ≠ 0 := by
  classical
  intro d
  induction d with
  | zero =>
    intro q hq
    refine ⟨Fin.elim0, ?_⟩
    intro h0
    apply hq
    have hval : (MvPolynomial.isEmptyAlgEquiv F (Fin 0)) q = MvPolynomial.eval Fin.elim0 q := by
      clear hq h0
      induction q using MvPolynomial.induction_on' with
      | add a b iha ihb => rw [map_add, map_add, iha, ihb]
      | monomial t a =>
        have ht : t = 0 := by ext i; exact Fin.elim0 i
        subst ht
        rw [MvPolynomial.monomial_zero', MvPolynomial.eval_C, ← MvPolynomial.algebraMap_eq,
          AlgEquiv.commutes]
        rfl
    exact (MvPolynomial.isEmptyAlgEquiv F (Fin 0)).injective (by rw [hval, h0, map_zero])
  | succ d ih =>
    intro q hq
    let P : Polynomial (MvPolynomial (Fin d) F) := MvPolynomial.finSuccEquiv F d q
    have hP0 : P ≠ 0 := fun h =>
      hq ((MvPolynomial.finSuccEquiv F d).injective (by change P = _; rw [h, map_zero]))
    have hcoeff_ex : ∃ k, P.coeff k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hP0 (Polynomial.ext fun k => by simp [hall k])
    obtain ⟨k0, hk0⟩ := hcoeff_ex
    obtain ⟨x', hx'⟩ := ih (P.coeff k0) hk0
    let p1 : Polynomial F := P.map (MvPolynomial.eval x')
    have hp10 : p1 ≠ 0 := by
      intro h0
      have := congr_arg (fun f : Polynomial F => f.coeff k0) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact hx' this
    obtain ⟨x0, hx0⟩ := Infinite.exists_notMem_finset p1.roots.toFinset
    have hx0_ne : p1.eval x0 ≠ 0 := by
      intro h0
      apply hx0
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp10]
      exact h0
    refine ⟨Fin.cons x0 x', ?_⟩
    have heval : MvPolynomial.eval (Fin.cons x0 x') q = p1.eval x0 := by
      have h1 := MvPolynomial.eval_eq_eval_mv_eval' x' x0 q
      simpa [p1, P] using h1
    rwa [heval]

lemma nonarchimedeanRing_of_ultrametric {R : Type*} [NormedRing R] [IsUltrametricDist R] :
    NonarchimedeanRing R :=
  ⟨IsUltrametricDist.nonarchimedeanAddGroup.is_nonarchimedean⟩

noncomputable abbrev evField (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (α : Fin d → OKbar p K) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (Set.range fun i => (α i).1)

lemma evTate_summable (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (α : Fin d → OKbar p K) (f : TN K d) :
    letI : CompleteSpace K := completeSpace_of_padic p K
    letI : NormedField (evField p K α) := spectralNorm.normedField K (evField p K α)
    let αE : Fin d → evField p K α :=
      fun i => ⟨(α i).1, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
    Summable (fun t : Fin d →₀ ℕ =>
      algebraMap K (evField p K α) (coeff t f.1) * t.prod (fun i k => (αE i) ^ k)) := by
  have : CompleteSpace K := completeSpace_of_padic p K
  let _ : NormedField (evField p K α) := spectralNorm.normedField K (evField p K α)
  have : FiniteDimensional K (evField p K α) :=
    IntermediateField.finiteDimensional_adjoin fun _ _ =>
    Algebra.IsIntegral.isIntegral _
  have : CompleteSpace (evField p K α) := spectralNorm.completeSpace K (evField p K α)
  have : IsUltrametricDist (evField p K α) :=
    (IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm).mpr
      isNonarchimedean_spectralNorm
  let αE : Fin d → evField p K α := fun i => ⟨(α i).1, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) (tendsto_coeff_tate f)
  rw [norm_mul]
  have hc : ‖algebraMap K (evField p K α) (coeff t f.1)‖ = ‖coeff t f.1‖ := spectralNorm_extends _
  rw [hc]
  have hprod : ‖t.prod (fun i k => (αE i) ^ k)‖ ≤ 1 := by
    rw [Finsupp.prod]
    induction t.support using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, norm_mul, norm_pow]
      have hαi : ‖αE i‖ ≤ 1 := by
        change spectralNorm K (evField p K α) (αE i) ≤ 1
        rw [← spectralNorm_map_algHom (evField p K α).val (αE i)]
        exact (α i).2
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hαi) ih (norm_nonneg _) zero_le_one).trans
        (by norm_num)
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (by simp)

noncomputable def evTateInField (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (α : Fin d → OKbar p K) (f : TN K d) : evField p K α :=
  letI : CompleteSpace K := completeSpace_of_padic p K
  letI : NormedField (evField p K α) := spectralNorm.normedField K (evField p K α)
  let αE : Fin d → evField p K α := fun i => ⟨(α i).1, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  ∑' t : Fin d →₀ ℕ, algebraMap K (evField p K α) (coeff t f.1) * t.prod (fun i k => (αE i) ^ k)

lemma evTateInField_one (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (α : Fin d → OKbar p K) : evTateInField p K α 1 = 1 := by
  have : CompleteSpace K := completeSpace_of_padic p K
  let _ : NormedField (evField p K α) := spectralNorm.normedField K (evField p K α)
  unfold evTateInField
  rw [tsum_eq_single (0 : Fin d →₀ ℕ)]
  · simp
  · intro t ht; simp [coeff_one, ht]

lemma evTateInField_zero (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (α : Fin d → OKbar p K) : evTateInField p K α 0 = 0 := by
  have : CompleteSpace K := completeSpace_of_padic p K
  let _ : NormedField (evField p K α) := spectralNorm.normedField K (evField p K α)
  unfold evTateInField
  simp

lemma evTateInField_add (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (α : Fin d → OKbar p K) (f g : TN K d) :
    evTateInField p K α (f + g) = evTateInField p K α f + evTateInField p K α g := by
  have : CompleteSpace K := completeSpace_of_padic p K
  let _ : NormedField (evField p K α) := spectralNorm.normedField K (evField p K α)
  have hf := evTate_summable p K α f
  have hg := evTate_summable p K α g
  unfold evTateInField
  simp only [Subalgebra.coe_add, map_add, add_mul]
  exact hf.tsum_add hg

lemma evTateInField_C (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (α : Fin d → OKbar p K) (r : K) :
    evTateInField p K α (algebraMap K (TN K d) r) = algebraMap K (evField p K α) r := by
  have : CompleteSpace K := completeSpace_of_padic p K
  let _ : NormedField (evField p K α) := spectralNorm.normedField K (evField p K α)
  unfold evTateInField
  rw [tsum_eq_single (0 : Fin d →₀ ℕ)]
  · change algebraMap K (evField p K α) (coeff 0 (C r)) * _ = _
    simp
  · intro t ht
    change algebraMap K (evField p K α) (coeff t (C r)) * _ = 0
    simp [coeff_C, ht]

noncomputable def finsuppBox (d N : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.range (N + 1))).image Finsupp.equivFunOnFinite.symm

lemma mem_finsuppBox_iff {d N : ℕ} (t : Fin d →₀ ℕ) :
    t ∈ finsuppBox d N ↔ ∀ i : Fin d, t i ≤ N := by
  classical
  simp only [finsuppBox, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩ i; exact hg i
  · intro ht; exact ⟨fun i => t i, ht, by ext i; rfl⟩

lemma evTate_tsum_mul {K E : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]
    {d : ℕ} (αE : Fin d → E) (f g : TN K d)
    (hf : Summable (fun t : Fin d →₀ ℕ =>
      algebraMap K E (coeff t f.1) * t.prod (fun i k => (αE i) ^ k)))
    (hg : Summable (fun t : Fin d →₀ ℕ =>
      algebraMap K E (coeff t g.1) * t.prod (fun i k => (αE i) ^ k)))
    (hfg : Summable (fun t : Fin d →₀ ℕ =>
      algebraMap K E (coeff t (f * g).1) * t.prod (fun i k => (αE i) ^ k))) :
    (∑' t : Fin d →₀ ℕ, algebraMap K E (coeff t (f * g).1) * t.prod (fun i k => (αE i) ^ k)) =
      (∑' t : Fin d →₀ ℕ, algebraMap K E (coeff t f.1) * t.prod (fun i k => (αE i) ^ k)) *
      (∑' t : Fin d →₀ ℕ, algebraMap K E (coeff t g.1) * t.prod (fun i k => (αE i) ^ k)) := by
  classical
  let term (h : TN K d) (t : Fin d →₀ ℕ) : E :=
    algebraMap K E (coeff t h.1) * t.prod (fun i k => (αE i) ^ k)
  have hbox_cofinal : Tendsto (finsuppBox d) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro S
    refine ⟨S.sup (fun t => Finset.univ.sup (fun i => t i)), fun N hN t ht => ?_⟩
    rw [mem_finsuppBox_iff]
    intro i
    have h1 : t i ≤ Finset.univ.sup (fun j : Fin d => t j) := Finset.le_sup (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun j : Fin d => t j) ≤
        S.sup (fun u => Finset.univ.sup (fun j => u j)) :=
      Finset.le_sup (f := fun u : Fin d →₀ ℕ => Finset.univ.sup (fun j => u j)) ht
    omega
  have hlim_fg : Tendsto (fun N => ∑ t ∈ finsuppBox d N, term (f * g) t) atTop
      (𝓝 (∑' t, term (f * g) t)) :=
    hfg.hasSum.comp hbox_cofinal
  have hlim_prod : Tendsto (fun N =>
      (∑ a ∈ finsuppBox d N, term f a) * (∑ b ∈ finsuppBox d N, term g b)) atTop
      (𝓝 ((∑' t, term f t) * (∑' t, term g t))) :=
    (hf.hasSum.comp hbox_cofinal).mul (hg.hasSum.comp hbox_cofinal)
  have hdiff_zero : Tendsto (fun N =>
      (∑ a ∈ finsuppBox d N, term f a) * (∑ b ∈ finsuppBox d N, term g b) -
        ∑ t ∈ finsuppBox d N, term (f * g) t) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atTop]
    have hft : Tendsto (fun t => ‖term f t‖) cofinite (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hf.tendsto_cofinite_zero
    have hgt : Tendsto (fun t => ‖term g t‖) cofinite (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hg.tendsto_cofinite_zero
    have hMf_ex : ∃ Mf : ℝ, 0 < Mf ∧ ∀ t, ‖term f t‖ ≤ Mf := by
      have hfin := Filter.eventually_cofinite.mp (hft.eventually (gt_mem_nhds one_pos))
      refine ⟨max 1 (1 + ∑ t ∈ hfin.toFinset, ‖term f t‖), by positivity, fun t => ?_⟩
      by_cases ht : t ∈ hfin.toFinset
      · have hle : ‖term f t‖ ≤ ∑ u ∈ hfin.toFinset, ‖term f u‖ :=
          Finset.single_le_sum (fun _ _ => norm_nonneg _) ht
        exact le_trans (by linarith) (le_max_right _ _)
      · have hlt : ‖term f t‖ < 1 := by
          by_contra hge
          exact ht (hfin.mem_toFinset.mpr hge)
        exact hlt.le.trans (le_max_left _ _)
    have hMg_ex : ∃ Mg : ℝ, 0 < Mg ∧ ∀ t, ‖term g t‖ ≤ Mg := by
      have hfin := Filter.eventually_cofinite.mp (hgt.eventually (gt_mem_nhds one_pos))
      refine ⟨max 1 (1 + ∑ t ∈ hfin.toFinset, ‖term g t‖), by positivity, fun t => ?_⟩
      by_cases ht : t ∈ hfin.toFinset
      · have hle : ‖term g t‖ ≤ ∑ u ∈ hfin.toFinset, ‖term g u‖ :=
          Finset.single_le_sum (fun _ _ => norm_nonneg _) ht
        exact le_trans (by linarith) (le_max_right _ _)
      · have hlt : ‖term g t‖ < 1 := by
          by_contra hge
          exact ht (hfin.mem_toFinset.mpr hge)
        exact hlt.le.trans (le_max_left _ _)
    obtain ⟨Mf, hMf_pos, hMf⟩ := hMf_ex
    obtain ⟨Mg, hMg_pos, hMg⟩ := hMg_ex
    let δ : ℝ := min (ε / (2 * Mg)) (ε / (2 * Mf))
    have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) (div_pos hε (by positivity))
    have hSf := Filter.eventually_cofinite.mp (hft.eventually (gt_mem_nhds hδ_pos))
    have hSg := Filter.eventually_cofinite.mp (hgt.eventually (gt_mem_nhds hδ_pos))
    let M0 : ℕ := max (hSf.toFinset.sup (fun t => Finset.univ.sup (fun i => t i)))
      (hSg.toFinset.sup (fun t => Finset.univ.sup (fun i => t i)))
    refine ⟨2 * M0 + 2, fun N hN => ?_⟩
    rw [dist_zero_right]
    let B := finsuppBox d N
    have hprod_expand : (∑ a ∈ B, term f a) * (∑ b ∈ B, term g b) =
        ∑ q ∈ B ×ˢ B, term f q.1 * term g q.2 := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
    have hfg_expand : ∑ t ∈ B, term (f * g) t =
        ∑ q ∈ (B ×ˢ B).filter (fun q => q.1 + q.2 ∈ B), term f q.1 * term g q.2 := by
      have hterm_fg : ∀ t ∈ B, term (f * g) t =
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal t, term f q.1 * term g q.2 := by
        intro t _
        simp only [term, Subalgebra.coe_mul, coeff_mul, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hadd : q.1 + q.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
        have hprod : t.prod (fun i k => (αE i) ^ k) =
            q.1.prod (fun i k => (αE i) ^ k) * q.2.prod (fun i k => (αE i) ^ k) := by
          rw [← hadd, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        rw [map_mul, hprod]; ring
      rw [Finset.sum_congr rfl hterm_fg, Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
      · rintro ⟨t, ⟨a, b⟩⟩ hx
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
        simp only [Finset.mem_filter, Finset.mem_product, mem_finsuppBox_iff, B] at hx ⊢
        refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
        · have := hx.1 i; have hadd := congr_arg (fun u : Fin d →₀ ℕ => u i) hx.2
          simp only [Finsupp.coe_add, Pi.add_apply] at hadd; omega
        · have := hx.1 i; have hadd := congr_arg (fun u : Fin d →₀ ℕ => u i) hx.2
          simp only [Finsupp.coe_add, Pi.add_apply] at hadd; omega
        · rw [hx.2]; exact hx.1
      · rintro ⟨t1, q1⟩ h1 ⟨t2, q2⟩ h2 hq
        dsimp only at hq
        subst hq
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2
        have ht : t1 = t2 := by rw [← h1.2, h2.2]
        subst ht; rfl
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        refine ⟨⟨q.1 + q.2, q⟩, ?_, rfl⟩
        simp [hq.2]
      · intro _ _; rfl
    rw [hprod_expand, hfg_expand]
    have hsub_eq : (∑ q ∈ B ×ˢ B, term f q.1 * term g q.2) -
        (∑ q ∈ (B ×ˢ B).filter (fun q => q.1 + q.2 ∈ B), term f q.1 * term g q.2) =
        ∑ q ∈ (B ×ˢ B).filter (fun q => q.1 + q.2 ∉ B), term f q.1 * term g q.2 := by
      have h1 := Finset.sum_filter_add_sum_filter_not (B ×ˢ B) (fun q => q.1 + q.2 ∈ B)
        (fun q => term f q.1 * term g q.2)
      linear_combination -h1
    rw [hsub_eq]
    rcases ((B ×ˢ B).filter (fun q => q.1 + q.2 ∉ B)).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty, norm_zero]; exact hε
    · refine (MvPowerSeries.Finset.Nonempty.map_sum_le_sup'_map norm hne _
        IsUltrametricDist.norm_add_le_max).trans_lt ?_
      rw [Finset.sup'_lt_iff hne]
      intro q hq
      have hnot : q.1 + q.2 ∉ B := (Finset.mem_filter.mp hq).2
      rw [mem_finsuppBox_iff] at hnot
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      simp only [Finsupp.coe_add, Pi.add_apply] at hi
      rw [norm_mul]
      by_cases h1 : M0 < q.1 i
      · have hnotSf : q.1 ∉ hSf.toFinset := by
          intro hm
          have hle1 : q.1 i ≤ Finset.univ.sup (fun j : Fin d => q.1 j) :=
            Finset.le_sup (Finset.mem_univ i)
          have hle2 : Finset.univ.sup (fun j : Fin d => q.1 j) ≤
              hSf.toFinset.sup (fun t => Finset.univ.sup (fun j => t j)) :=
            Finset.le_sup (f := fun t : Fin d →₀ ℕ => Finset.univ.sup (fun j => t j)) hm
          have hle3 : hSf.toFinset.sup (fun t => Finset.univ.sup (fun j => t j)) ≤ M0 :=
            le_max_left _ _
          omega
        have hlt_f : ‖term f q.1‖ < δ := by
          by_contra hge; exact hnotSf (hSf.mem_toFinset.mpr hge)
        calc ‖term f q.1‖ * ‖term g q.2‖ ≤ δ * Mg :=
              mul_le_mul hlt_f.le (hMg q.2) (norm_nonneg _) hδ_pos.le
          _ ≤ (ε / (2 * Mg)) * Mg := mul_le_mul_of_nonneg_right (min_le_left _ _) hMg_pos.le
          _ = ε / 2 := by field_simp
          _ < ε := half_lt_self hε
      · have h2 : M0 < q.2 i := by omega
        have hnotSg : q.2 ∉ hSg.toFinset := by
          intro hm
          have hle1 : q.2 i ≤ Finset.univ.sup (fun j : Fin d => q.2 j) :=
            Finset.le_sup (Finset.mem_univ i)
          have hle2 : Finset.univ.sup (fun j : Fin d => q.2 j) ≤
              hSg.toFinset.sup (fun t => Finset.univ.sup (fun j => t j)) :=
            Finset.le_sup (f := fun t : Fin d →₀ ℕ => Finset.univ.sup (fun j => t j)) hm
          have hle3 : hSg.toFinset.sup (fun t => Finset.univ.sup (fun j => t j)) ≤ M0 :=
            le_max_right _ _
          omega
        have hlt_g : ‖term g q.2‖ < δ := by
          by_contra hge; exact hnotSg (hSg.mem_toFinset.mpr hge)
        calc ‖term f q.1‖ * ‖term g q.2‖ ≤ Mf * δ :=
              mul_le_mul (hMf q.1) hlt_g.le (norm_nonneg _) hMf_pos.le
          _ ≤ Mf * (ε / (2 * Mf)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hMf_pos.le
          _ = ε / 2 := by field_simp
          _ < ε := half_lt_self hε
  have hsub_lim : Tendsto (fun N =>
      (∑ a ∈ finsuppBox d N, term f a) * (∑ b ∈ finsuppBox d N, term g b) -
        ∑ t ∈ finsuppBox d N, term (f * g) t) atTop
      (𝓝 ((∑' t, term f t) * (∑' t, term g t) - ∑' t, term (f * g) t)) :=
    hlim_prod.sub hlim_fg
  have heq0 := tendsto_nhds_unique hsub_lim hdiff_zero
  exact (sub_eq_zero.mp heq0).symm

lemma evTateInField_mul (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (α : Fin d → OKbar p K) (f g : TN K d) :
    evTateInField p K α (f * g) = evTateInField p K α f * evTateInField p K α g := by
  have : CompleteSpace K := completeSpace_of_padic p K
  let _ : NormedField (evField p K α) := spectralNorm.normedField K (evField p K α)
  have : FiniteDimensional K (evField p K α) :=
    IntermediateField.finiteDimensional_adjoin fun _ _ =>
    Algebra.IsIntegral.isIntegral _
  have : CompleteSpace (evField p K α) := spectralNorm.completeSpace K (evField p K α)
  have : IsUltrametricDist (evField p K α) :=
    (IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm).mpr
      isNonarchimedean_spectralNorm
  unfold evTateInField
  exact evTate_tsum_mul _ f g (evTate_summable p K α f) (evTate_summable p K α g)
    (evTate_summable p K α (f * g))

noncomputable def evTate (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (α : Fin d → OKbar p K) : TN K d →ₐ[K] AlgebraicClosure K :=
  (evField p K α).val.comp
    { toFun := evTateInField p K α
      map_one' := evTateInField_one p K α
      map_mul' := evTateInField_mul p K α
      map_zero' := evTateInField_zero p K α
      map_add' := evTateInField_add p K α
      commutes' := evTateInField_C p K α }

lemma evTate_tateVar (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (α : Fin d → OKbar p K) (i : Fin d) :
    evTate p K α (tateVar K d i) = (α i).1 := by
  have : CompleteSpace K := completeSpace_of_padic p K
  let _ : NormedField (evField p K α) := spectralNorm.normedField K (evField p K α)
  change (evTateInField p K α (tateVar K d i)).1 = (α i).1
  unfold evTateInField
  rw [tsum_eq_single (Finsupp.single i 1)]
  · let αE : Fin d → evField p K α :=
      fun j => ⟨(α j).1, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
    have h1 : (Finsupp.single i 1).prod (fun j k => (αE j) ^ k) = αE i := by
      rw [Finsupp.prod_single_index (h := fun j k => (αE j) ^ k) (pow_zero _), pow_one]
    change (algebraMap K (evField p K α)
        (coeff (Finsupp.single i 1) (X i : MvPowerSeries (Fin d) K)) *
      (Finsupp.single i 1).prod (fun j k =>
        (⟨(α j).1, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩ : evField p K α) ^ k)).1 =
      (α i).1
    rw [coeff_X, if_pos rfl, map_one, one_mul, h1]
  · intro t ht
    have h0 : coeff t (tateVar K d i).1 = 0 := by
      change coeff t (X i : MvPowerSeries (Fin d) K) = 0
      rw [coeff_X, if_neg ht]
    rw [h0, map_zero, zero_mul]

lemma ker_evTate_isMaximal (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (α : Fin d → OKbar p K) :
    (RingHom.ker (evTate p K α).toRingHom).IsMaximal := by
  have : FiniteDimensional K (evField p K α) :=
    IntermediateField.finiteDimensional_adjoin fun _ _ =>
    Algebra.IsIntegral.isIntegral _
  let q := RingHom.ker (evTate p K α).toRingHom
  let evE : TN K d →ₐ[K] evField p K α :=
    { toFun := evTateInField p K α
      map_one' := evTateInField_one p K α
      map_mul' := evTateInField_mul p K α
      map_zero' := evTateInField_zero p K α
      map_add' := evTateInField_add p K α
      commutes' := evTateInField_C p K α }
  let φ : (TN K d ⧸ q) →ₐ[K] evField p K α :=
    Ideal.Quotient.liftₐ q evE (fun a ha => Subtype.ext ha)
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h0 : evTate p K α f = 0 := congr_arg Subtype.val hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h0
  have : FiniteDimensional K (TN K d ⧸ q) := FiniteDimensional.of_injective φ.toLinearMap hφ_inj
  have : IsDomain (TN K d ⧸ q) := Function.Injective.isDomain φ.toRingHom hφ_inj
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient q).mpr
    (isField_of_finiteDimensional_domain (K := K))

lemma evalNorm_ker_evTate (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (α : Fin d → OKbar p K) (f : TN K d) :
    evalNorm K (TN K d) ⟨RingHom.ker (evTate p K α).toRingHom, ker_evTate_isMaximal p K α⟩ f =
      spectralNorm K (AlgebraicClosure K) (evTate p K α f) := by
  unfold evalNorm
  let q := RingHom.ker (evTate p K α).toRingHom
  have : q.IsMaximal := ker_evTate_isMaximal p K α
  let _ : Field (TN K d ⧸ q) := Ideal.Quotient.field q
  let φ : (TN K d ⧸ q) →ₐ[K] AlgebraicClosure K :=
    Ideal.Quotient.liftₐ q (evTate p K α) (fun _ h => h)
  exact (spectralNorm_map_algHom φ (Ideal.Quotient.mk q f)).symm

def mkOK (K : Type) [NormedField K] [IsUltrametricDist K] (x : K) (hx : ‖x‖ ≤ 1) : OK K :=
  ⟨x, hx⟩

noncomputable def redTatePoly (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    {d : ℕ} (f : TN K d) (hf : gnorm f ≤ 1) : MvPolynomial (Fin d) (ResField K) :=
  ∑ t ∈ (finite_norm_ge f zero_lt_one).toFinset, MvPolynomial.monomial t
    (Ideal.Quotient.mk (mK K) (mkOK K (coeff t f.1) ((norm_coeff_le_gnorm f t).trans hf)))

lemma coeff_redTatePoly (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    {d : ℕ} (f : TN K d) (hf : gnorm f ≤ 1) (t : Fin d →₀ ℕ) :
    MvPolynomial.coeff t (redTatePoly K f hf) =
      Ideal.Quotient.mk (mK K) (mkOK K (coeff t f.1) ((norm_coeff_le_gnorm f t).trans hf)) := by
  rw [redTatePoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases ht : 1 ≤ ‖coeff t f.1‖
  · rw [Finset.sum_eq_single t]
    · simp
    · intro u _ hne; rw [if_neg hne]
    · intro h; exfalso; exact h ((finite_norm_ge f zero_lt_one).mem_toFinset.mpr ht)
  · rw [Finset.sum_eq_zero]
    · symm
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact not_le.mp ht
    · intro u hu
      have hne : u ≠ t := fun heq => ht (heq ▸ (finite_norm_ge f zero_lt_one).mem_toFinset.mp hu)
      rw [if_neg hne]

lemma evTate_mem_OKbar (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (α : Fin d → OKbar p K) {f : TN K d} (hf : gnorm f ≤ 1) :
    evTate p K α f ∈ OKbar p K := by
  change spectralNorm K (AlgebraicClosure K) (evTate p K α f) ≤ 1
  rw [← evalNorm_ker_evTate p K α f]
  exact (evalNorm_le_gnorm p K d _ f).trans hf

lemma red_evTate (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (α : Fin d → OKbar p K) {f : TN K d} (hf : gnorm f ≤ 1) :
    Ideal.Quotient.mk (mKbar p K) ⟨evTate p K α f, evTate_mem_OKbar p K α hf⟩ =
      MvPolynomial.eval₂ (resToResBar p K)
        (fun i => Ideal.Quotient.mk (mKbar p K) (α i)) (redTatePoly K f hf) := by
  have : CompleteSpace K := completeSpace_of_padic p K
  let hfin : { t : Fin d →₀ ℕ | 1 ≤ ‖coeff t f.1‖ }.Finite := finite_norm_ge f zero_lt_one
  let f_hi : TN K d := ∑ t ∈ hfin.toFinset,
    algebraMap K (TN K d) (coeff t f.1) * t.prod (fun i k => (tateVar K d i) ^ k)
  let f_lo : TN K d := f - f_hi
  have hf_hi_coeff : ∀ t, coeff t f_hi.1 = if t ∈ hfin.toFinset then coeff t f.1 else 0 := by
    intro t
    simp only [f_hi, AddSubmonoidClass.coe_finsetSum, map_sum]
    have hmon : ∀ u : Fin d →₀ ℕ,
        coeff t (algebraMap K (TN K d) (coeff u f.1) * u.prod (fun i k => (tateVar K d i) ^ k)).1 =
          if t = u then coeff u f.1 else 0 := by
      intro u
      have h1 : (algebraMap K (TN K d) (coeff u f.1) *
          u.prod (fun i k => (tateVar K d i) ^ k)).1 =
          monomial u (coeff u f.1) := by
        rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
        have hprod : (u.prod (fun i k => (tateVar K d i) ^ k)).1 = monomial u (1 : K) := by
          induction u using Finsupp.induction with
          | zero =>
            simp [monomial_zero_eq_C_apply]
          | single_add i k v hi hk ih =>
            have hadd : (Finsupp.single i k + v).prod (fun j m => (tateVar K d j) ^ m) =
                (tateVar K d i) ^ k * v.prod (fun j m => (tateVar K d j) ^ m) := by
              rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
                Finsupp.prod_single_index (h := fun j m => (tateVar K d j) ^ m) (pow_zero _)]
            rw [hadd, Subalgebra.coe_mul, ih, Subalgebra.coe_pow]
            have hXk : ((tateVar K d i).1) ^ k = monomial (Finsupp.single i k) (1 : K) := by
              ext s
              change coeff s ((X i : MvPowerSeries (Fin d) K) ^ k) =
                coeff s (monomial (Finsupp.single i k) (1 : K))
              rw [coeff_X_pow_eq, coeff_monomial]
            rw [hXk, monomial_mul_monomial, mul_one]
        rw [hprod]
        change C (coeff u f.1) * monomial u (1 : K) = monomial u (coeff u f.1)
        rw [← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
      rw [h1, coeff_monomial]
    simp_rw [hmon]
    by_cases ht : t ∈ hfin.toFinset
    · rw [if_pos ht, Finset.sum_eq_single t]
      · simp
      · intro u _ hne; simp [Ne.symm hne]
      · intro h; exact absurd ht h
    · rw [if_neg ht]
      apply Finset.sum_eq_zero; intro u hu
      have hne : t ≠ u := fun h => ht (h ▸ hu)
      simp [hne]
  have hf_lo_lt : gnorm f_lo < 1 := by
    obtain ⟨t0, ht0⟩ := exists_coeff_eq_gnorm f_lo
    rw [← ht0, Subalgebra.coe_sub, map_sub, hf_hi_coeff t0]
    by_cases ht : t0 ∈ hfin.toFinset
    · rw [if_pos ht, sub_self, norm_zero]; exact zero_lt_one
    · rw [if_neg ht, sub_zero]
      by_contra hge; push Not at hge
      exact ht (hfin.mem_toFinset.mpr hge)
  have hlo_mem : (⟨evTate p K α f_lo, evTate_mem_OKbar p K α hf_lo_lt.le⟩ : OKbar p K) ∈
      mKbar p K := by
    change spectralNorm K (AlgebraicClosure K) (evTate p K α f_lo) < 1
    rw [← evalNorm_ker_evTate p K α f_lo]
    exact (evalNorm_le_gnorm p K d _ f_lo).trans_lt hf_lo_lt
  have hhi_norm : gnorm f_hi ≤ 1 := by
    rw [gnorm_le_iff _ zero_le_one]
    intro t; rw [hf_hi_coeff t]; split_ifs
    · exact (norm_coeff_le_gnorm f t).trans hf
    · simp
  have hsplit : (⟨evTate p K α f, evTate_mem_OKbar p K α hf⟩ : OKbar p K) -
      ⟨evTate p K α f_hi, evTate_mem_OKbar p K α hhi_norm⟩ =
      ⟨evTate p K α f_lo, evTate_mem_OKbar p K α hf_lo_lt.le⟩ := by
    apply Subtype.ext; change evTate p K α f - evTate p K α f_hi = evTate p K α (f - f_hi)
    rw [map_sub]
  have hq_eq : Ideal.Quotient.mk (mKbar p K) ⟨evTate p K α f, evTate_mem_OKbar p K α hf⟩ =
      Ideal.Quotient.mk (mKbar p K) ⟨evTate p K α f_hi, evTate_mem_OKbar p K α hhi_norm⟩ :=
    Ideal.Quotient.eq.mpr (by rw [hsplit]; exact hlo_mem)
  rw [hq_eq]
  have hhi_eval : (⟨evTate p K α f_hi, evTate_mem_OKbar p K α hhi_norm⟩ : OKbar p K) =
      ∑ t ∈ hfin.toFinset,
        okToOKbar p K (mkOK K (coeff t f.1) ((norm_coeff_le_gnorm f t).trans hf)) *
          t.prod (fun i k => (α i) ^ k) := by
    apply Subtype.ext
    simp only [f_hi, map_sum, map_mul, AlgHom.commutes, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun t _ => ?_
    change algebraMap K (AlgebraicClosure K) (coeff t f.1) *
        evTate p K α (t.prod fun i k => (tateVar K d i) ^ k) =
      algebraMap K (AlgebraicClosure K) (coeff t f.1) *
        (t.prod fun i k => (α i) ^ k : OKbar p K).1
    congr 1
    rw [Finsupp.prod, Finsupp.prod, map_prod, SubmonoidClass.coe_finsetProd]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, evTate_tateVar, SubmonoidClass.coe_pow]
  rw [hhi_eval, map_sum, redTatePoly, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [MvPolynomial.eval₂_monomial, map_mul, Finsupp.prod, Finsupp.prod, map_prod]
  simp_rw [map_pow]
  rfl

lemma exists_evalNorm_eq_gnorm (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (a : TN K d) :
    ∃ m : MaxSpec (TN K d), evalNorm K (TN K d) m a = gnorm a := by
  by_cases ha : a = 0
  · subst ha
    refine ⟨⟨RingHom.ker (evTate p K (fun _ : Fin d => (0 : OKbar p K))).toRingHom,
      ker_evTate_isMaximal p K _⟩, by simp [evalNorm_zero, gnorm_zero]⟩
  obtain ⟨t0, ht0⟩ := exists_coeff_eq_gnorm a
  have hc0_ne : coeff t0 a.1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at ht0
    exact ha ((gnorm_eq_zero_iff a).mp ht0.symm)
  let a1 : TN K d := (coeff t0 a.1)⁻¹ • a
  have ha1_norm : gnorm a1 = 1 := by
    rw [gnorm_smul, norm_inv, ht0, inv_mul_cancel₀ ((gnorm_pos_iff a).mpr ha).ne']
  have : (mKbar p K).IsMaximal := mKbar_isMaximal p K
  let _ : Field (ResBar p K) := Ideal.Quotient.field (mKbar p K)
  have : IsAlgClosed (ResBar p K) := isAlgClosed_resBar p K
  let q : MvPolynomial (Fin d) (ResBar p K) :=
    MvPolynomial.map (resToResBar p K) (redTatePoly K a1 ha1_norm.le)
  have hq0 : q ≠ 0 := by
    intro h0
    have hc := congr_arg (MvPolynomial.coeff t0) h0
    rw [MvPolynomial.coeff_map, coeff_redTatePoly, MvPolynomial.coeff_zero] at hc
    change Ideal.Quotient.mk (mKbar p K) (okToOKbar p K (mkOK K (coeff t0 a1.1) _)) = 0 at hc
    rw [Ideal.Quotient.eq_zero_iff_mem] at hc
    change spectralNorm K (AlgebraicClosure K)
      (algebraMap K (AlgebraicClosure K) (coeff t0 a1.1)) < 1 at hc
    rw [spectralNorm_extends] at hc
    have ht0_a1 : ‖coeff t0 a1.1‖ = 1 := by
      change ‖(coeff t0 a.1)⁻¹ * coeff t0 a.1‖ = 1
      rw [inv_mul_cancel₀ hc0_ne, norm_one]
    linarith
  obtain ⟨ξ, hξ⟩ := mvPoly_exists_eval_ne_zero d q hq0
  have hlift : ∀ i : Fin d, ∃ c : OKbar p K, Ideal.Quotient.mk (mKbar p K) c = ξ i :=
    fun i => Ideal.Quotient.mk_surjective (ξ i)
  choose α hα using hlift
  let m0 : MaxSpec (TN K d) :=
    ⟨RingHom.ker (evTate p K α).toRingHom, ker_evTate_isMaximal p K α⟩
  have ha1_ev : evalNorm K (TN K d) m0 a1 = 1 := by
    apply le_antisymm ((evalNorm_le_gnorm p K d m0 a1).trans ha1_norm.le)
    rw [evalNorm_ker_evTate]
    by_contra hlt
    push Not at hlt
    have hmem : (⟨evTate p K α a1, evTate_mem_OKbar p K α ha1_norm.le⟩ : OKbar p K) ∈
        mKbar p K := hlt
    have hzero : Ideal.Quotient.mk (mKbar p K)
        ⟨evTate p K α a1, evTate_mem_OKbar p K α ha1_norm.le⟩ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [red_evTate p K α ha1_norm.le] at hzero
    have hq_eval : MvPolynomial.eval ξ q =
        MvPolynomial.eval₂ (resToResBar p K) (fun i => Ideal.Quotient.mk (mKbar p K) (α i))
          (redTatePoly K a1 ha1_norm.le) := by
      simp only [q, MvPolynomial.eval_map, hα]
    exact hξ (hq_eval.trans hzero)
  refine ⟨m0, ?_⟩
  have ha_eq : a = algebraMap K (TN K d) (coeff t0 a.1) * a1 := by
    simp only [a1, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0_ne, map_one,
      one_mul]
  conv_lhs => rw [ha_eq]
  rw [evalNorm_mul p K (isAffinoidAlgebra_TN K d), evalNorm_C, ha1_ev, mul_one, ht0]


lemma monic_eq_prod_X_sub_C_of_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F] :
    ∀ (m : ℕ) (P : Polynomial F), P.Monic → P.natDegree = m →
      ∃ s : Multiset F, s.card = m ∧ P = (s.map fun a => Polynomial.X - Polynomial.C a).prod := by
  intro m
  induction m with
  | zero =>
    intro P hPm hdeg
    exact ⟨0, rfl, Polynomial.eq_one_of_monic_natDegree_zero hPm hdeg⟩
  | succ m ih =>
    intro P hPm hdeg
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hdeg]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hXsub_m : (Polynomial.X - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
    have hQm : Q.Monic := by
      have hlc :
          (Polynomial.X - Polynomial.C r).leadingCoeff * Q.leadingCoeff = P.leadingCoeff := by
        rw [← Polynomial.leadingCoeff_mul, ← hQ]
      rw [hXsub_m.leadingCoeff, one_mul, hPm.leadingCoeff] at hlc
      exact hlc
    have hQdeg : Q.natDegree = m := by
      have h1 : P.natDegree = (Polynomial.X - Polynomial.C r).natDegree + Q.natDegree := by
        rw [hQ, Polynomial.natDegree_mul hXsub_m.ne_zero hQm.ne_zero]
      rw [Polynomial.natDegree_X_sub_C, hdeg] at h1
      omega
    obtain ⟨s, hscard, hQeq⟩ := ih Q hQm hQdeg
    refine ⟨r ::ₘ s, by simp [hscard], ?_⟩
    rw [hQ, hQeq, Multiset.map_cons, Multiset.prod_cons]

lemma spectralNorm_coeff_prod_X_sub_C_le (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (s : Multiset (AlgebraicClosure K)) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ a ∈ s, spectralNorm K (AlgebraicClosure K) a ≤ R) :
    ∀ j ≤ s.card,
      spectralNorm K (AlgebraicClosure K)
        (((s.map fun a => Polynomial.X - Polynomial.C a).prod).coeff j) ≤ R ^ (s.card - j) := by
  have : CompleteSpace K := completeSpace_of_padic p K
  induction s using Multiset.induction_on with
  | empty =>
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simp [spectralNorm_one]
  | cons a s ih =>
    intro j hj
    have ha : spectralNorm K (AlgebraicClosure K) a ≤ R := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ b ∈ s, spectralNorm K (AlgebraicClosure K) b ≤ R :=
      fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have ih' := ih hs'
    have hQdeg : ((s.map fun b => Polynomial.X - Polynomial.C b).prod).natDegree = s.card := by
      clear ih ih' hs hs' hj ha
      induction s using Multiset.induction_on with
      | empty => simp
      | cons b t iht =>
        have hQm : ((t.map fun c => Polynomial.X - Polynomial.C c).prod).Monic :=
          Polynomial.monic_multiset_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
        rw [Multiset.map_cons, Multiset.prod_cons,
          Polynomial.natDegree_mul (Polynomial.monic_X_sub_C b).ne_zero hQm.ne_zero,
          Polynomial.natDegree_X_sub_C, iht, Multiset.card_cons]
        omega
    let Q := (s.map fun b => Polynomial.X - Polynomial.C b).prod
    have hQdeg' : Q.natDegree = s.card := hQdeg
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    rw [Multiset.card_cons] at hj ⊢
    by_cases hj0 : j = 0
    · subst hj0
      rw [Polynomial.coeff_X_mul_zero, zero_sub,
        spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic _)]
      have hmul : spectralNorm K (AlgebraicClosure K) (a * Q.coeff 0) =
          spectralNorm K (AlgebraicClosure K) a *
            spectralNorm K (AlgebraicClosure K) (Q.coeff 0) := by
        simpa [spectralAlgNorm_def] using
          spectralAlgNorm_mul (K := K) (L := AlgebraicClosure K) a (Q.coeff 0)
      rw [hmul, Nat.sub_zero, pow_succ']
      exact mul_le_mul ha (ih' 0 (Nat.zero_le _)) (spectralNorm_nonneg _) hR
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      rw [Polynomial.coeff_X_mul]
      have hsub : spectralNorm K (AlgebraicClosure K) (Q.coeff j' - a * Q.coeff (j' + 1)) ≤
          max (spectralNorm K (AlgebraicClosure K) (Q.coeff j'))
            (spectralNorm K (AlgebraicClosure K) (a * Q.coeff (j' + 1))) := by
        rw [sub_eq_add_neg]
        refine (isNonarchimedean_spectralNorm _ _).trans ?_
        rw [spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic _)]
      refine hsub.trans (max_le ?_ ?_)
      · have h1 := ih' j' (by omega)
        rwa [show s.card + 1 - (j' + 1) = s.card - j' from by omega]
      · by_cases hlt : j' + 1 ≤ s.card
        · have hmul : spectralNorm K (AlgebraicClosure K) (a * Q.coeff (j' + 1)) =
              spectralNorm K (AlgebraicClosure K) a *
                spectralNorm K (AlgebraicClosure K) (Q.coeff (j' + 1)) := by
            simpa [spectralAlgNorm_def] using
              spectralAlgNorm_mul (K := K) (L := AlgebraicClosure K) a (Q.coeff (j' + 1))
          rw [hmul]
          have h2 := ih' (j' + 1) hlt
          have hexp : s.card + 1 - (j' + 1) = (s.card - (j' + 1)) + 1 := by omega
          rw [hexp, pow_succ']
          exact mul_le_mul ha h2 (spectralNorm_nonneg _) hR
        · have hQ0 : Q.coeff (j' + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hQ0, mul_zero, spectralNorm_zero]
          exact pow_nonneg hR _

lemma maxModulus_domain (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {B : Type} [CommRing B] [Algebra K B] [IsDomain B]
    (hB : IsAffinoidAlgebra K B)
    {d : ℕ} (ι : TN K d →ₐ[K] B) (hι_inj : Function.Injective ι)
    (hι_fin : ι.toRingHom.Finite) (f : B) :
    let _ : Algebra (TN K d) B := ι.toRingHom.toAlgebra
    let P : Polynomial (TN K d) := minpoly (TN K d) f
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ j < P.natDegree, gnorm (P.coeff j) ≤ M ^ (P.natDegree - j)) ∧
      (∀ n : MaxSpec B, evalNorm K B n f ≤ M) ∧
      (∃ n0 : MaxSpec B, evalNorm K B n0 f = M) ∧
      ((∀ n : MaxSpec B, evalNorm K B n f ≤ 1) → ∀ j, gnorm (P.coeff j) ≤ 1) := by
  have : CompleteSpace K := completeSpace_of_padic p K
  have : IsIntegrallyClosed (TN K d) := isIntegrallyClosed_TN p K d
  let _ : Algebra (TN K d) B := ι.toRingHom.toAlgebra
  have hfaith : FaithfulSMul (TN K d) B := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact hι_inj
  have : Module.IsTorsionFree (TN K d) B :=
    Module.IsTorsionFree.of_smul_eq_zero fun {r x} h => by
      rw [Algebra.smul_def] at h
      rcases mul_eq_zero.mp h with hr | hx
      · exact Or.inl (hι_inj (hr.trans (map_zero ι).symm))
      · exact Or.inr hx
  have hint_alg : Algebra.IsIntegral (TN K d) B :=
    ⟨RingHom.IsIntegral.of_finite hι_fin⟩
  have hint_f : IsIntegral (TN K d) f := Algebra.IsIntegral.isIntegral f
  let P : Polynomial (TN K d) := minpoly (TN K d) f
  have hPm : P.Monic := minpoly.monic hint_f
  have hdeg_pos : 0 < P.natDegree := minpoly.natDegree_pos hint_f
  let m : ℕ := P.natDegree
  have hne_range : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hdeg_pos.ne'
  let termM : ℕ → ℝ := fun j => (gnorm (P.coeff j)) ^ (1 / ((m - j : ℕ) : ℝ))
  let M : ℝ := (Finset.range m).sup' hne_range termM
  have hM_nonneg : 0 ≤ M :=
    le_trans (Real.rpow_nonneg (gnorm_nonneg _) _)
      (Finset.le_sup' termM (Finset.mem_range.mpr hdeg_pos))
  have hcoeff_le : ∀ j < m, gnorm (P.coeff j) ≤ M ^ (m - j) := by
    intro j hj
    have hle : termM j ≤ M := Finset.le_sup' termM (Finset.mem_range.mpr hj)
    have hpos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    calc gnorm (P.coeff j)
        = (termM j) ^ ((m - j : ℕ) : ℝ) := by
            dsimp only [termM]
            rw [← Real.rpow_mul (gnorm_nonneg _), one_div_mul_cancel hpos.ne', Real.rpow_one]
      _ ≤ M ^ ((m - j : ℕ) : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (gnorm_nonneg _) _) hle hpos.le
      _ = M ^ (m - j) := Real.rpow_natCast M (m - j)
  have hupper : ∀ n : MaxSpec B, evalNorm K B n f ≤ M := by
    intro n
    by_contra hgt
    push Not at hgt
    have hf_pos : 0 < evalNorm K B n f := lt_of_le_of_lt hM_nonneg hgt
    have haeval : Polynomial.aeval f P = 0 := minpoly.aeval (TN K d) f
    have hsum : ∑ j ∈ Finset.range (m + 1), ι (P.coeff j) * f ^ j = 0 := by
      rw [Polynomial.aeval_eq_sum_range] at haeval
      simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] at haeval
      exact haeval
    rw [Finset.sum_range_succ, ← Polynomial.leadingCoeff, hPm.leadingCoeff, map_one,
      one_mul] at hsum
    have hf_pow : evalNorm K B n (f ^ m) = (evalNorm K B n f) ^ m :=
      evalNorm_pow p K hB n f m
    have hrest_lt : evalNorm K B n (∑ j ∈ Finset.range m, ι (P.coeff j) * f ^ j) <
        (evalNorm K B n f) ^ m := by
      have hle := MvPowerSeries.Finset.Nonempty.map_sum_le_sup'_map (evalNorm K B n) hne_range
        (fun j => ι (P.coeff j) * f ^ j) (evalNorm_add_le_max p K hB n)
      refine hle.trans_lt ((Finset.sup'_lt_iff hne_range).mpr fun j hj => ?_)
      have hjlt : j < m := Finset.mem_range.mp hj
      rw [evalNorm_mul p K hB, evalNorm_pow p K hB]
      let q : MaxSpec (TN K d) := ⟨Ideal.comap ι n.val, comap_isMaximal p K hB ι n⟩
      have hι_ev : evalNorm K B n (ι (P.coeff j)) ≤ gnorm (P.coeff j) := by
        rw [evalNorm_comp p K hB ι n q rfl]
        exact evalNorm_le_gnorm p K d q (P.coeff j)
      have h1 : evalNorm K B n (ι (P.coeff j)) ≤ M ^ (m - j) :=
        hι_ev.trans (hcoeff_le j hjlt)
      calc evalNorm K B n (ι (P.coeff j)) * evalNorm K B n f ^ j
          ≤ M ^ (m - j) * evalNorm K B n f ^ j :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (evalNorm_nonneg n f) j)
        _ < evalNorm K B n f ^ (m - j) * evalNorm K B n f ^ j :=
            mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hgt hM_nonneg (by omega))
              (pow_pos hf_pos j)
        _ = evalNorm K B n f ^ m := by rw [← pow_add, Nat.sub_add_cancel hjlt.le]
    have hneg : f ^ m = -(∑ j ∈ Finset.range m, ι (P.coeff j) * f ^ j) := by
      linear_combination hsum
    rw [hneg, evalNorm_neg p K hB] at hf_pow
    linarith
  have hattain : ∃ n0 : MaxSpec B, evalNorm K B n0 f = M := by
    by_cases hM0 : M = 0
    · obtain ⟨n0, hn0⟩ := Ideal.exists_maximal B
      refine ⟨⟨n0, hn0⟩, le_antisymm (hupper ⟨n0, hn0⟩) ?_⟩
      rw [hM0]; exact evalNorm_nonneg _ _
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
      obtain ⟨j0, hj0_mem, hj0_eq⟩ := Finset.exists_mem_eq_sup' hne_range termM
      have hj0_lt : j0 < m := Finset.mem_range.mp hj0_mem
      have hgnorm_j0 : gnorm (P.coeff j0) = M ^ (m - j0) := by
        have hpos : (0 : ℝ) < ((m - j0 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        calc gnorm (P.coeff j0) = (termM j0) ^ ((m - j0 : ℕ) : ℝ) := by
              dsimp only [termM]
              rw [← Real.rpow_mul (gnorm_nonneg _), one_div_mul_cancel hpos.ne', Real.rpow_one]
          _ = M ^ ((m - j0 : ℕ) : ℝ) := by rw [← hj0_eq]
          _ = M ^ (m - j0) := Real.rpow_natCast M (m - j0)
      obtain ⟨q, hq_ev⟩ := exists_evalNorm_eq_gnorm p K (P.coeff j0)
      have : q.val.IsMaximal := q.property
      let _ : Field (TN K d ⧸ q.val) := Ideal.Quotient.field q.val
      have hfinF : FiniteDimensional K (TN K d ⧸ q.val) :=
        finiteDimensional_quotient_maximal p K (isAffinoidAlgebra_TN K d) q
      have : Algebra.IsAlgebraic K (TN K d ⧸ q.val) :=
        Algebra.IsAlgebraic.of_finite K (TN K d ⧸ q.val)
      let φF : (TN K d ⧸ q.val) →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
      let θ : TN K d →ₐ[K] AlgebraicClosure K := φF.comp (Ideal.Quotient.mkₐ K q.val)
      let Pbar : Polynomial (AlgebraicClosure K) := P.map θ.toRingHom
      have hPbar_m : Pbar.Monic := hPm.map θ.toRingHom
      have hPbar_deg : Pbar.natDegree = m := by
        rw [hPm.natDegree_map θ.toRingHom]
      obtain ⟨s, hscard, hPbar_eq⟩ :=
        monic_eq_prod_X_sub_C_of_isAlgClosed m Pbar hPbar_m hPbar_deg
      classical
      have hs_ne : s.toFinset.Nonempty := by
        have hne0 : s ≠ 0 := by intro h; rw [h, Multiset.card_zero] at hscard; omega
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne0
        exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
      obtain ⟨β, hβ_mem, hβ_max⟩ :=
        s.toFinset.exists_max_image (spectralNorm K (AlgebraicClosure K)) hs_ne
      have hβ_in_s : β ∈ s := Multiset.mem_toFinset.mp hβ_mem
      have hβ_ge : M ≤ spectralNorm K (AlgebraicClosure K) β := by
        have hcoeff_j0_le := spectralNorm_coeff_prod_X_sub_C_le p K s (spectralNorm_nonneg β)
          (fun a ha => hβ_max a (Multiset.mem_toFinset.mpr ha)) j0 (by omega)
        rw [← hPbar_eq, hscard, Polynomial.coeff_map] at hcoeff_j0_le
        have hθ_norm : spectralNorm K (AlgebraicClosure K) (θ (P.coeff j0)) = M ^ (m - j0) := by
          change spectralNorm K (AlgebraicClosure K) (φF (Ideal.Quotient.mk q.val (P.coeff j0))) = _
          rw [spectralNorm_map_algHom φF]
          change evalNorm K (TN K d) q (P.coeff j0) = M ^ (m - j0)
          rw [hq_ev, hgnorm_j0]
        change spectralNorm K (AlgebraicClosure K) (θ (P.coeff j0)) ≤ _ at hcoeff_j0_le
        rw [hθ_norm] at hcoeff_j0_le
        by_contra hlt
        push Not at hlt
        have hpow_lt : (spectralNorm K (AlgebraicClosure K) β) ^ (m - j0) < M ^ (m - j0) :=
          pow_lt_pow_left₀ hlt (spectralNorm_nonneg _) (by omega)
        linarith
      have hPbar_β : Pbar.eval β = 0 := by
        rw [hPbar_eq, Polynomial.eval_multiset_prod]
        refine Multiset.prod_eq_zero ?_
        rw [Multiset.mem_map]
        exact ⟨Polynomial.X - Polynomial.C β,
          Multiset.mem_map.mpr ⟨β, hβ_in_s, rfl⟩, by simp⟩
      let ψ0 : Polynomial (TN K d) →ₐ[K] AlgebraicClosure K :=
        Polynomial.eval₂AlgHom θ β (fun _ => Commute.all _ _)
      have hψ0_P : ψ0 P = 0 := by
        change Polynomial.eval₂ θ.toRingHom β P = 0
        rw [← Polynomial.eval_map]
        exact hPbar_β
      have : IsScalarTower K (TN K d) B :=
        IsScalarTower.of_algebraMap_eq (fun r => (ι.commutes r).symm)
      let A0_TN : Subalgebra (TN K d) B := Algebra.adjoin (TN K d) {f}
      let A0 : Subalgebra K B := A0_TN.restrictScalars K
      have hA0_mem_iff : ∀ x : B, x ∈ A0 ↔ ∃ p0 : Polynomial (TN K d),
          Polynomial.aeval (R := TN K d) f p0 = x := by
        intro x
        change x ∈ Algebra.adjoin (TN K d) {f} ↔ _
        rw [Algebra.adjoin_singleton_eq_range_aeval]
        rfl
      have hψ0_well : ∀ p1 p2 : Polynomial (TN K d),
          Polynomial.aeval (R := TN K d) f p1 = Polynomial.aeval (R := TN K d) f p2 →
          ψ0 p1 = ψ0 p2 := by
        intro p1 p2 h12
        have hsub : Polynomial.aeval (R := TN K d) f (p1 - p2) = 0 := by
          rw [map_sub, h12, sub_self]
        obtain ⟨q0, hq0⟩ := minpoly.isIntegrallyClosed_dvd hint_f hsub
        have h0 : ψ0 (p1 - p2) = 0 := by rw [hq0, map_mul, hψ0_P, zero_mul]
        exact sub_eq_zero.mp (by rw [← map_sub]; exact h0)
      have hchoose_spec : ∀ x : A0,
          Polynomial.aeval (R := TN K d) f (Classical.choose ((hA0_mem_iff x.1).mp x.2)) = x.1 :=
        fun x => Classical.choose_spec ((hA0_mem_iff x.1).mp x.2)
      let ψ1 : A0 →ₐ[K] AlgebraicClosure K :=
        { toFun := fun x => ψ0 (Classical.choose ((hA0_mem_iff x.1).mp x.2))
          map_one' := by
            rw [← map_one ψ0]
            exact hψ0_well _ 1 (by rw [hchoose_spec, map_one]; rfl)
          map_mul' := fun x y => by
            rw [← map_mul ψ0]
            exact hψ0_well _ _ (by rw [hchoose_spec, map_mul, hchoose_spec, hchoose_spec]; rfl)
          map_zero' := by
            rw [← map_zero ψ0]
            exact hψ0_well _ 0 (by rw [hchoose_spec, map_zero]; rfl)
          map_add' := fun x y => by
            rw [← map_add ψ0]
            exact hψ0_well _ _ (by rw [hchoose_spec, map_add, hchoose_spec, hchoose_spec]; rfl)
          commutes' := fun r => by
            have h1 : ψ0 (Polynomial.C (algebraMap K (TN K d) r)) =
                algebraMap K (AlgebraicClosure K) r := by
              change Polynomial.eval₂ θ.toRingHom β (Polynomial.C (algebraMap K (TN K d) r)) = _
              rw [Polynomial.eval₂_C]
              exact θ.commutes r
            rw [← h1]
            exact hψ0_well _ _ (by
              rw [hchoose_spec, Polynomial.aeval_C]
              change algebraMap K B r = ι (algebraMap K (TN K d) r)
              exact (ι.commutes r).symm) }
      have hψ1_aeval : ∀ (p0 : Polynomial (TN K d)) (x : A0),
          Polynomial.aeval (R := TN K d) f p0 = x.1 → ψ1 x = ψ0 p0 := by
        intro p0 x hx
        exact hψ0_well _ p0 ((hchoose_spec x).trans hx.symm)
      have hf_in_A0 : f ∈ A0 := (hA0_mem_iff f).mpr ⟨Polynomial.X, Polynomial.aeval_X f⟩
      have hψ1_f : ψ1 ⟨f, hf_in_A0⟩ = β := by
        rw [hψ1_aeval Polynomial.X ⟨f, hf_in_A0⟩ (Polynomial.aeval_X f)]
        change Polynomial.eval₂ θ.toRingHom β Polynomial.X = β
        exact Polynomial.eval₂_X θ.toRingHom β
      obtain ⟨SF, hSF⟩ := Module.Finite.fg_top (R := K) (M := TN K d ⧸ q.val)
      let E : IntermediateField K (AlgebraicClosure K) :=
        IntermediateField.adjoin K
          ((insert β (SF.image φF) : Finset (AlgebraicClosure K)) : Set (AlgebraicClosure K))
      have hfinE : FiniteDimensional K E :=
        IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
      have hφF_mem_E : ∀ y : TN K d ⧸ q.val, φF y ∈ E := by
        intro y
        have hy : y ∈ Submodule.span K (SF : Set (TN K d ⧸ q.val)) := by rw [hSF]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · intro s hs
          exact IntermediateField.subset_adjoin K _ (Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem φF hs)))
        · rw [map_zero]; exact E.zero_mem
        · intro a b _ _ ha hb; rw [map_add]; exact E.add_mem ha hb
        · intro r a _ ha
          rw [map_smul, Algebra.smul_def]
          exact E.mul_mem (E.algebraMap_mem r) ha
      have hβ_mem_E : β ∈ E :=
        IntermediateField.subset_adjoin K _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      have hψ1_mem_E : ∀ x : A0, ψ1 x ∈ E := by
        intro x
        obtain ⟨p0, hp0⟩ := (hA0_mem_iff x.1).mp x.2
        rw [hψ1_aeval p0 x hp0]
        clear hp0
        change Polynomial.eval₂ θ.toRingHom β p0 ∈ E
        induction p0 using Polynomial.induction_on' with
        | add a b iha ihb => rw [Polynomial.eval₂_add]; exact E.add_mem iha ihb
        | monomial k c =>
          rw [Polynomial.eval₂_monomial]
          exact E.mul_mem (hφF_mem_E (Ideal.Quotient.mk q.val c)) (pow_mem hβ_mem_E k)
      let q1 : Ideal A0 := RingHom.ker ψ1.toRingHom
      have hq1_max : q1.IsMaximal := by
        let φ1 : (A0 ⧸ q1) →ₐ[K] E :=
          Ideal.Quotient.liftₐ q1
            { toFun := fun x => ⟨ψ1 x, hψ1_mem_E x⟩
              map_one' := Subtype.ext (map_one _)
              map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
              map_zero' := Subtype.ext (map_zero _)
              map_add' := fun a b => Subtype.ext (map_add _ _ _)
              commutes' := fun r => Subtype.ext (ψ1.commutes r) }
            (fun a ha => Subtype.ext ha)
        have hφ1_inj : Function.Injective φ1 := by
          rw [injective_iff_map_eq_zero]
          intro x hx
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (congr_arg Subtype.val hx)
        have : FiniteDimensional K (A0 ⧸ q1) :=
          FiniteDimensional.of_injective φ1.toLinearMap hφ1_inj
        have : IsDomain (A0 ⧸ q1) := Function.Injective.isDomain φ1.toRingHom hφ1_inj
        exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient q1).mpr
          (isField_of_finiteDimensional_domain (K := K))
      have hA0_int : Algebra.IsIntegral A0 B := by
        refine ⟨fun b => ?_⟩
        obtain ⟨Q, hQm, hQb⟩ := Algebra.IsIntegral.isIntegral (R := TN K d) b
        let ι0 : TN K d →+* A0 :=
          { toFun := fun r =>
              ⟨ι r, (hA0_mem_iff (ι r)).mpr ⟨Polynomial.C r, Polynomial.aeval_C _ _⟩⟩
            map_one' := Subtype.ext (map_one ι)
            map_mul' := fun x y => Subtype.ext (map_mul ι x y)
            map_zero' := Subtype.ext (map_zero ι)
            map_add' := fun x y => Subtype.ext (map_add ι x y) }
        refine ⟨Q.map ι0, hQm.map ι0, ?_⟩
        rw [Polynomial.eval₂_map]
        exact hQb
      obtain ⟨n0, _, hn0_prime, hn0_over⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (R := A0) (S := B) q1 ⊥
          (fun a ha => (Subtype.ext (Ideal.mem_bot.mp ha) : a = 0) ▸ q1.zero_mem)
      have hn0_max : n0.IsMaximal :=
        Ideal.isMaximal_of_isIntegral_of_isMaximal_comap n0 (by rwa [hn0_over])
      let m0 : MaxSpec B := ⟨n0, hn0_max⟩
      have hm0_ev : evalNorm K B m0 f = spectralNorm K (AlgebraicClosure K) β := by
        have h1 : evalNorm K B m0 (A0.val ⟨f, hf_in_A0⟩) =
            evalNorm K A0 ⟨q1, hq1_max⟩ ⟨f, hf_in_A0⟩ :=
          evalNorm_comp p K hB A0.val m0 ⟨q1, hq1_max⟩ hn0_over _
        rw [show A0.val ⟨f, hf_in_A0⟩ = f from rfl] at h1
        rw [h1]
        unfold evalNorm
        have : q1.IsMaximal := hq1_max
        let _ : Field (A0 ⧸ q1) := Ideal.Quotient.field q1
        let φbar : (A0 ⧸ q1) →ₐ[K] AlgebraicClosure K :=
          Ideal.Quotient.liftₐ q1 ψ1 (fun _ h => h)
        rw [← spectralNorm_map_algHom φbar]
        change spectralNorm K (AlgebraicClosure K) (ψ1 ⟨f, hf_in_A0⟩) = _
        rw [hψ1_f]
      refine ⟨m0, le_antisymm (hupper m0) ?_⟩
      rw [hm0_ev]
      exact hβ_ge
  refine ⟨M, hM_nonneg, hcoeff_le, hupper, hattain, fun hle1 j => ?_⟩
  obtain ⟨n0, hn0⟩ := hattain
  have hM1 : M ≤ 1 := by rw [← hn0]; exact hle1 n0
  by_cases hj : j < m
  · exact (hcoeff_le j hj).trans (pow_le_one₀ hM_nonneg hM1)
  · rcases (not_lt.mp hj).eq_or_lt with rfl | hgt
    · rw [← Polynomial.leadingCoeff, hPm.leadingCoeff, gnorm_one]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, gnorm_zero]; exact zero_le_one

lemma exists_max_evalNorm_affinoid (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {B : Type} [CommRing B] [Algebra K B] [Nontrivial B]
    (hB : IsAffinoidAlgebra K B) (f : B) :
    ∃ n0 : MaxSpec B, ∀ n : MaxSpec B, evalNorm K B n f ≤ evalNorm K B n0 f := by
  classical
  have : IsNoetherianRing B := isNoetherianRing_of_affinoid p K hB
  have hfin : (minimalPrimes B).Finite := minimalPrimes.finite_of_isNoetherianRing B
  obtain ⟨m_any, hm_any⟩ := Ideal.exists_maximal B
  obtain ⟨q_any, hq_any, _⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := m_any) bot_le
  have hne : hfin.toFinset.Nonempty := ⟨q_any, hfin.mem_toFinset.mpr hq_any⟩
  obtain ⟨r, πB, hπB⟩ := hB
  have hper_prime : ∀ q : Ideal B, q ∈ minimalPrimes B →
      ∃ nq : MaxSpec B, q ≤ nq.val ∧ ∀ n : MaxSpec B, q ≤ n.val →
        evalNorm K B n f ≤ evalNorm K B nq f := by
    intro q hq
    have : q.IsPrime := hq.isPrime
    have : IsDomain (B ⧸ q) := Ideal.Quotient.isDomain q
    let πq : TN K r →ₐ[K] (B ⧸ q) := (Ideal.Quotient.mkₐ K q).comp πB
    have hπq_surj : Function.Surjective πq := Ideal.Quotient.mk_surjective.comp hπB
    have hBq : IsAffinoidAlgebra K (B ⧸ q) := ⟨r, πq, hπq_surj⟩
    obtain ⟨d, β, _, hι_inj, hι_fin⟩ := noether_normalization p K r πq hπq_surj
    obtain ⟨M, _, _, hup, ⟨nq', hnq'⟩, _⟩ :=
      maxModulus_domain p K hBq (πq.comp β) hι_inj hι_fin (Ideal.Quotient.mk q f)
    let nq : MaxSpec B :=
      ⟨Ideal.comap (Ideal.Quotient.mkₐ K q) nq'.val,
        comap_isMaximal p K hBq (Ideal.Quotient.mkₐ K q) nq'⟩
    refine ⟨nq, fun x hx => ?_, fun n hqn => ?_⟩
    · change Ideal.Quotient.mk q x ∈ nq'.val
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact nq'.val.zero_mem
    · have hker_mk : Ideal.comap (Ideal.Quotient.mk q) ⊥ = q := by
        ext x; simp [Ideal.Quotient.eq_zero_iff_mem]
      have hcomap_map : Ideal.comap (Ideal.Quotient.mk q)
          (Ideal.map (Ideal.Quotient.mk q) n.val) = n.val := by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hker_mk,
          sup_eq_left.mpr hqn]
      have hn'_max : (Ideal.map (Ideal.Quotient.mk q) n.val).IsMaximal := by
        rw [Ideal.isMaximal_iff]
        refine ⟨fun h1 => ?_, fun J b hle hb_not hb_in => ?_⟩
        · have h1' : (1 : B) ∈ Ideal.comap (Ideal.Quotient.mk q)
              (Ideal.map (Ideal.Quotient.mk q) n.val) := by
            rw [Ideal.mem_comap, map_one]; exact h1
          rw [hcomap_map] at h1'
          exact (Ideal.isMaximal_iff.mp n.property).1 h1'
        · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
          have ha_not : a ∉ n.val := fun ha => hb_not (Ideal.mem_map_of_mem _ ha)
          have hcomap_le : n.val ≤ Ideal.comap (Ideal.Quotient.mk q) J := by
            rw [← hcomap_map]; exact Ideal.comap_mono hle
          have h1' : (1 : B) ∈ Ideal.comap (Ideal.Quotient.mk q) J :=
            (Ideal.isMaximal_iff.mp n.property).2 _ a hcomap_le ha_not hb_in
          simpa using h1'
      let n' : MaxSpec (B ⧸ q) := ⟨Ideal.map (Ideal.Quotient.mk q) n.val, hn'_max⟩
      have hcomap : Ideal.comap (Ideal.Quotient.mkₐ K q) n'.val = n.val := hcomap_map
      have h1 : evalNorm K B n f = evalNorm K (B ⧸ q) n' (Ideal.Quotient.mk q f) :=
        (evalNorm_comp p K hBq (Ideal.Quotient.mkₐ K q) n' n hcomap f).symm
      have h2 : evalNorm K B nq f = evalNorm K (B ⧸ q) nq' (Ideal.Quotient.mk q f) :=
        (evalNorm_comp p K hBq (Ideal.Quotient.mkₐ K q) nq' nq rfl f).symm
      rw [h1, h2, hnq']
      exact hup n'
  choose nq _ hnq_max using fun q : hfin.toFinset => hper_prime q.1 (hfin.mem_toFinset.mp q.2)
  obtain ⟨q0, _, hq0_max⟩ :=
    hfin.toFinset.attach.exists_max_image (fun q => evalNorm K B (nq q) f)
      ⟨⟨q_any, hfin.mem_toFinset.mpr hq_any⟩, Finset.mem_attach _ _⟩
  refine ⟨nq q0, fun n => ?_⟩
  have : n.val.IsPrime := n.property.isPrime
  obtain ⟨q, hq_min, hqn⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := n.val) bot_le
  let qs : hfin.toFinset := ⟨q, hfin.mem_toFinset.mpr hq_min⟩
  exact (hnq_max qs n hqn).trans (hq0_max qs (Finset.mem_attach _ _))

end AlgClosedResidueAndMaxModulus

section EvaluationMapsAndRationalSubdomains

lemma tate_algHom_unique (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C : Type} [CommRing C] [Algebra K C] (hC : IsAffinoidAlgebra K C)
    {m : ℕ} {φ1 φ2 : TN K m →ₐ[K] C}
    (hvar : ∀ i : Fin m, φ1 (tateVar K m i) = φ2 (tateVar K m i)) :
    φ1 = φ2 := by
  have : IsNoetherianRing C := isNoetherianRing_of_affinoid p K hC
  have : CompleteSpace K := completeSpace_of_padic p K
  apply AlgHom.ext
  intro f
  set δ : C := φ1 f - φ2 f
  suffices hδ : δ = 0 from sub_eq_zero.mp hδ
  have hmem_pow : ∀ (n : MaxSpec C) (N : ℕ), δ ∈ n.val ^ N := by
    intro n N
    have : n.val.IsMaximal := n.property
    let _ : Field (C ⧸ n.val) := Ideal.Quotient.field n.val
    have hfin : FiniteDimensional K (C ⧸ n.val) := finiteDimensional_quotient_maximal p K hC n
    have : Algebra.IsAlgebraic K (C ⧸ n.val) := Algebra.IsAlgebraic.of_finite K (C ⧸ n.val)
    let P0 : Fin m → Polynomial K := fun i =>
      minpoly K (Ideal.Quotient.mk n.val (φ1 (tateVar K m i)))
    have hP0 : ∀ i, (P0 i).Monic ∧ ∀ j, ‖(P0 i).coeff j‖ ≤ 1 := by
      intro i
      have hint : IsIntegral K (Ideal.Quotient.mk n.val (φ1 (tateVar K m i))) :=
        Algebra.IsIntegral.isIntegral _
      refine ⟨minpoly.monic hint, ?_⟩
      let q : MaxSpec (TN K m) := ⟨Ideal.comap φ1 n.val, comap_isMaximal p K hC φ1 n⟩
      have hle1 : spectralValue (P0 i) ≤ 1 := by
        change evalNorm K C n (φ1 (tateVar K m i)) ≤ 1
        rw [evalNorm_comp p K hC φ1 n q rfl]
        exact evalNorm_tateVar_le_one p K m q i
      exact (spectralValue_le_one_iff (minpoly.monic hint)).mp hle1
    let PN : Fin m → Polynomial K := fun i => (P0 i) ^ N
    have hPN : ∀ i, (PN i).Monic ∧ ∀ j, ‖(PN i).coeff j‖ ≤ 1 := by
      intro i
      refine ⟨(hP0 i).1.pow N, ?_⟩
      have hmul_le : ∀ (A B : Polynomial K), (∀ j, ‖A.coeff j‖ ≤ 1) → (∀ j, ‖B.coeff j‖ ≤ 1) →
          ∀ j, ‖(A * B).coeff j‖ ≤ 1 := by
        intro A B hA hB j
        rw [Polynomial.coeff_mul]
        rcases (Finset.HasAntidiagonal.antidiagonal j).eq_empty_or_nonempty with hemp | hne
        · rw [hemp, Finset.sum_empty, norm_zero]; exact zero_le_one
        · refine (MvPowerSeries.Finset.Nonempty.map_sum_le_sup'_map norm hne _
            IsUltrametricDist.norm_add_le_max).trans ?_
          refine Finset.sup'_le hne _ fun q _ => ?_
          rw [norm_mul]
          exact (mul_le_mul (hA q.1) (hB q.2) (norm_nonneg _) zero_le_one).trans (by norm_num)
      have hpow_le : ∀ (M : ℕ) (j : ℕ), ‖((P0 i) ^ M).coeff j‖ ≤ 1 := by
        intro M
        induction M with
        | zero =>
          intro j; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp
        | succ k ih =>
          rw [pow_succ]; exact hmul_le _ _ ih (hP0 i).2
      exact hpow_le N
    obtain ⟨r, _, hr_mem⟩ := exists_poly_mod_span_monic p K m PN hPN f
    have hφ_r : φ1 (mvPolyToTN K m r) = φ2 (mvPolyToTN K m r) := by
      have hcomp : φ1.comp (mvPolyToTN K m) = φ2.comp (mvPolyToTN K m) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [mvPolyToTN, hvar i]
      exact AlgHom.congr_fun hcomp r
    have hmap_le : ∀ (φ : TN K m →ₐ[K] C),
        (∀ i, φ (tateVar K m i) = φ1 (tateVar K m i)) →
        Ideal.map φ.toRingHom (Ideal.span (Set.range fun i : Fin m =>
          Polynomial.aeval (tateVar K m i) (PN i))) ≤ n.val ^ N := by
      intro φ hφ
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [SetLike.mem_coe]
      change φ (Polynomial.aeval (tateVar K m i) ((P0 i) ^ N)) ∈ n.val ^ N
      rw [map_pow, map_pow, ← Polynomial.aeval_algHom_apply, hφ i]
      have hmem1 : Polynomial.aeval (φ1 (tateVar K m i)) (P0 i) ∈ n.val := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change (Ideal.Quotient.mkₐ K n.val) (Polynomial.aeval (φ1 (tateVar K m i)) (P0 i)) = 0
        rw [← Polynomial.aeval_algHom_apply]
        exact minpoly.aeval K _
      exact Ideal.pow_mem_pow hmem1 N
    have h1 : φ1 (f - mvPolyToTN K m r) ∈ n.val ^ N :=
      hmap_le φ1 (fun _ => rfl) (Ideal.mem_map_of_mem _ hr_mem)
    have h2 : φ2 (f - mvPolyToTN K m r) ∈ n.val ^ N :=
      hmap_le φ2 (fun i => (hvar i).symm) (Ideal.mem_map_of_mem _ hr_mem)
    have hδ_eq : δ = φ1 (f - mvPolyToTN K m r) - φ2 (f - mvPolyToTN K m r) := by
      rw [map_sub, map_sub, hφ_r]; ring
    rw [hδ_eq]
    exact (n.val ^ N).sub_mem h1 h2
  let Ann : Ideal C :=
    { carrier := { s : C | s * δ = 0 }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by change (a + b) * δ = 0; rw [add_mul, ha, hb, add_zero]
      smul_mem' := fun r {s} hs => by change (r * s) * δ = 0; rw [mul_assoc, hs, mul_zero] }
  have hAnn_top : Ann = ⊤ := by
    by_contra hne
    obtain ⟨n, hn_max, hle⟩ := Ideal.exists_le_maximal Ann hne
    have : n.IsPrime := hn_max.isPrime
    let Cn := Localization.AtPrime n
    have : IsNoetherianRing Cn := IsLocalization.isNoetherianRing n.primeCompl Cn inferInstance
    have hloc_mem : ∀ N : ℕ, algebraMap C Cn δ ∈ (IsLocalRing.maximalIdeal Cn) ^ N := by
      intro N
      have h1 : algebraMap C Cn δ ∈ Ideal.map (algebraMap C Cn) (n ^ N) :=
        Ideal.mem_map_of_mem _ (hmem_pow ⟨n, hn_max⟩ N)
      rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal] at h1
      exact h1
    have hbot : algebraMap C Cn δ ∈ (⨅ N : ℕ, (IsLocalRing.maximalIdeal Cn) ^ N) :=
      Ideal.mem_iInf.mpr hloc_mem
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _
      (IsLocalRing.maximalIdeal.isMaximal Cn).ne_top] at hbot
    have h0 : algebraMap C Cn δ = 0 := hbot
    obtain ⟨⟨s, hs⟩, hsδ⟩ := (IsLocalization.map_eq_zero_iff n.primeCompl Cn δ).mp h0
    have hs_mem : s ∈ Ann := hsδ
    exact hs (hle hs_mem)
  have h1 : (1 : C) ∈ Ann := by rw [hAnn_top]; trivial
  simpa [Ann] using h1

noncomputable def inclPrefix {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    (s : ℕ) : ∀ k : ℕ, TN K s →ₐ[K] TN K (s + k)
  | 0 => AlgHom.id K _
  | k + 1 => inclLast.comp (inclPrefix s k)

lemma gnorm_inclPrefix {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    (s : ℕ) : ∀ (k : ℕ) (a : TN K s), gnorm (inclPrefix s k a) = gnorm a
  | 0, _ => rfl
  | k + 1, a => by
    change gnorm (inclLast (inclPrefix s k a)) = gnorm a
    rw [gnorm_inclLast, gnorm_inclPrefix s k a]

lemma inclPrefix_tateVar {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    (s : ℕ) : ∀ (k : ℕ) (j : Fin s),
      inclPrefix s k (tateVar K s j) = tateVar K (s + k) (Fin.castAdd k j)
  | 0, j => rfl
  | k + 1, j => by
    change inclLast (inclPrefix s k (tateVar K s j)) = _
    rw [inclPrefix_tateVar s k j, inclLast_tateVar]
    rfl

lemma exists_tate_eval_from_monic (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C : Type} [CommRing C] [Algebra K C] (_hC : IsAffinoidAlgebra K C)
    (s : ℕ) (ψ : TN K s →ₐ[K] C) :
    ∀ (k : ℕ) (y : Fin k → C) (Q : Fin k → Polynomial (TN K s)),
      (∀ i, (Q i).Monic ∧ (∀ j, gnorm ((Q i).coeff j) ≤ 1) ∧
        Polynomial.eval₂ ψ.toRingHom (y i) (Q i) = 0) →
      ∃ Φ : TN K (s + k) →ₐ[K] C,
        Φ.comp (inclPrefix s k) = ψ ∧
        ∀ i : Fin k, Φ (tateVar K (s + k) (Fin.natAdd s i)) = y i := by
  have : CompleteSpace K := completeSpace_of_padic p K
  intro k
  induction k with
  | zero =>
    intro y Q _
    exact ⟨ψ, AlgHom.comp_id ψ, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro y Q hQ
    obtain ⟨Φ0, hΦ0_pref, hΦ0_var⟩ :=
      ih (fun i => y (Fin.castSucc i)) (fun i => Q (Fin.castSucc i)) (fun i => hQ (Fin.castSucc i))
    let Qk : Polynomial (TN K (s + k)) := (Q (Fin.last k)).map (inclPrefix s k).toRingHom
    have hQk_m : Qk.Monic := (hQ (Fin.last k)).1.map _
    have hQk_n : ∀ j, gnorm (Qk.coeff j) ≤ 1 := by
      intro j
      rw [Polynomial.coeff_map]
      change gnorm (inclPrefix s k ((Q (Fin.last k)).coeff j)) ≤ 1
      rw [gnorm_inclPrefix]
      exact (hQ (Fin.last k)).2.1 j
    let evalP : Polynomial (TN K (s + k)) →ₐ[K] C :=
      Polynomial.eval₂AlgHom Φ0 (y (Fin.last k)) (fun _ => Commute.all _ _)
    have hevalP_Qk : evalP Qk = 0 := by
      change Polynomial.eval₂ Φ0.toRingHom (y (Fin.last k))
        ((Q (Fin.last k)).map (inclPrefix s k).toRingHom) = 0
      rw [Polynomial.eval₂_map]
      have hcomp : Φ0.toRingHom.comp (inclPrefix s k).toRingHom = ψ.toRingHom :=
        congr_arg AlgHom.toRingHom hΦ0_pref
      rw [hcomp]
      exact (hQ (Fin.last k)).2.2
    have hker :
        (Ideal.span {Qk} : Ideal (Polynomial (TN K (s + k)))) ≤ RingHom.ker evalP.toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact hevalP_Qk
    let qEval :
        (Polynomial (TN K (s + k)) ⧸ (Ideal.span {Qk} : Ideal (Polynomial (TN K (s + k))))) →ₐ[K]
          C :=
      Ideal.Quotient.liftₐ _ evalP hker
    let e := quotientPolyEquivTN hQk_m hQk_n
    let Φ : TN K (s + k + 1) →ₐ[K] C :=
      qEval.comp (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K (Ideal.span {polyToTN Qk})))
    have hΦ_inclLast : ∀ a : TN K (s + k), Φ (inclLast a) = Φ0 a := by
      intro a
      change qEval (e.symm (Ideal.Quotient.mk _ (inclLast a))) = Φ0 a
      have h1 : Ideal.Quotient.mk (Ideal.span {polyToTN Qk}) (inclLast a) =
          e (Ideal.Quotient.mk (Ideal.span {Qk}) (Polynomial.C a)) := by
        change _ = Ideal.Quotient.mk _ (polyToTN (Polynomial.C a))
        rw [polyToTN_C]
      rw [h1, e.symm_apply_apply]
      change evalP (Polynomial.C a) = Φ0 a
      simp [evalP]
    refine ⟨Φ, ?_, ?_⟩
    · apply AlgHom.ext; intro a
      change Φ (inclLast (inclPrefix s k a)) = ψ a
      rw [hΦ_inclLast]
      exact AlgHom.congr_fun hΦ0_pref a
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · change qEval (e.symm (Ideal.Quotient.mk _ (tateVar K (s + k + 1) (Fin.last (s + k))))) =
          y (Fin.last k)
        have h1 : Ideal.Quotient.mk (Ideal.span {polyToTN Qk})
            (tateVar K (s + k + 1) (Fin.last (s + k))) =
            e (Ideal.Quotient.mk (Ideal.span {Qk}) Polynomial.X) := by
          change _ = Ideal.Quotient.mk _ (polyToTN Polynomial.X)
          rw [polyToTN_X]
        rw [h1, e.symm_apply_apply]
        change evalP Polynomial.X = y (Fin.last k)
        simp [evalP]
      · intro j
        have hvar_eq : tateVar K (s + (k + 1)) (Fin.natAdd s j.castSucc) =
            inclLast (tateVar K (s + k) (Fin.natAdd s j)) := by
          rw [inclLast_tateVar]; rfl
        rw [hvar_eq, hΦ_inclLast, hΦ0_var j]

lemma exists_monic_annihilator_of_evalNorm_le_one (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C : Type} [CommRing C] [Algebra K C] [Nontrivial C]
    {s : ℕ} (πC : TN K s →ₐ[K] C) (hπC : Function.Surjective πC)
    {y : C} (hy : ∀ n : MaxSpec C, evalNorm K C n y ≤ 1) :
    ∃ Q : Polynomial (TN K s), Q.Monic ∧ (∀ j, gnorm (Q.coeff j) ≤ 1) ∧
      Polynomial.eval₂ πC.toRingHom y Q = 0 := by
  classical
  have hC : IsAffinoidAlgebra K C := ⟨s, πC, hπC⟩
  have : IsNoetherianRing C := isNoetherianRing_of_affinoid p K hC
  have hfin : (minimalPrimes C).Finite := minimalPrimes.finite_of_isNoetherianRing C
  have hper_prime : ∀ q : Ideal C, q ∈ minimalPrimes C →
      ∃ Qq : Polynomial (TN K s), Qq.Monic ∧ (∀ j, gnorm (Qq.coeff j) ≤ 1) ∧
        Polynomial.eval₂ πC.toRingHom y Qq ∈ q := by
    intro q hq
    have : q.IsPrime := hq.isPrime
    have : IsDomain (C ⧸ q) := Ideal.Quotient.isDomain q
    let πq : TN K s →ₐ[K] (C ⧸ q) := (Ideal.Quotient.mkₐ K q).comp πC
    have hπq_surj : Function.Surjective πq := Ideal.Quotient.mk_surjective.comp hπC
    have hCq : IsAffinoidAlgebra K (C ⧸ q) := ⟨s, πq, hπq_surj⟩
    obtain ⟨d, β, hβ_norm, hι_inj, hι_fin⟩ := noether_normalization p K s πq hπq_surj
    let _ : Algebra (TN K d) (C ⧸ q) := (πq.comp β).toRingHom.toAlgebra
    obtain ⟨_, _, _, _, _, hmin_le1⟩ :=
      maxModulus_domain p K hCq (πq.comp β) hι_inj hι_fin (Ideal.Quotient.mk q y)
    have hyq : ∀ n' : MaxSpec (C ⧸ q), evalNorm K (C ⧸ q) n' (Ideal.Quotient.mk q y) ≤ 1 := by
      intro n'
      let n : MaxSpec C :=
        ⟨Ideal.comap (Ideal.Quotient.mkₐ K q) n'.val,
          comap_isMaximal p K hCq (Ideal.Quotient.mkₐ K q) n'⟩
      change evalNorm K (C ⧸ q) n' ((Ideal.Quotient.mkₐ K q) y) ≤ 1
      rw [evalNorm_comp p K hCq (Ideal.Quotient.mkₐ K q) n' n rfl]
      exact hy n
    have hP_le1 := hmin_le1 hyq
    have hint_alg : Algebra.IsIntegral (TN K d) (C ⧸ q) :=
      ⟨RingHom.IsIntegral.of_finite hι_fin⟩
    have hint_y : IsIntegral (TN K d) (Ideal.Quotient.mk q y) := Algebra.IsIntegral.isIntegral _
    let P : Polynomial (TN K d) := minpoly (TN K d) (Ideal.Quotient.mk q y)
    let Qq : Polynomial (TN K s) := P.map β.toRingHom
    refine ⟨Qq, (minpoly.monic hint_y).map _, fun j => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hβ_norm _ (hP_le1 j)
    · rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h1 : Ideal.Quotient.mk q (Polynomial.eval₂ πC.toRingHom y Qq) =
          Polynomial.eval₂ πq.toRingHom (Ideal.Quotient.mk q y) Qq := by
        rw [Polynomial.hom_eval₂]; rfl
      rw [h1, Polynomial.eval₂_map]
      exact minpoly.aeval (TN K d) (Ideal.Quotient.mk q y)
  choose Qq hQq_m hQq_n hQq_mem using fun q : hfin.toFinset =>
    hper_prime q.1 (hfin.mem_toFinset.mp q.2)
  let Q0 : Polynomial (TN K s) := ∏ q ∈ hfin.toFinset.attach, Qq q
  have hQ0_m : Q0.Monic := Polynomial.monic_prod_of_monic _ _ (fun q _ => hQq_m q)
  have hmul_le1 : ∀ (A B : Polynomial (TN K s)),
      (∀ j, gnorm (A.coeff j) ≤ 1) → (∀ j, gnorm (B.coeff j) ≤ 1) →
      ∀ j, gnorm ((A * B).coeff j) ≤ 1 := by
    intro A B hA hB j
    rw [Polynomial.coeff_mul]
    rcases (Finset.HasAntidiagonal.antidiagonal j).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty, gnorm_zero]; exact zero_le_one
    · refine (MvPowerSeries.Finset.Nonempty.map_sum_le_sup'_map gnorm hne _
        gnorm_add_le_max).trans ?_
      refine Finset.sup'_le hne _ fun r _ => ?_
      rw [gnorm_mul]
      exact (mul_le_mul (hA r.1) (hB r.2) (gnorm_nonneg _) zero_le_one).trans (by norm_num)
  have hQ0_n : ∀ j, gnorm (Q0.coeff j) ≤ 1 := by
    dsimp only [Q0]
    induction hfin.toFinset.attach using Finset.induction_on with
    | empty =>
      intro j; rw [Finset.prod_empty, Polynomial.coeff_one]
      split_ifs <;> simp [gnorm_one, gnorm_zero]
    | insert q S hq ih =>
      rw [Finset.prod_insert hq]
      exact hmul_le1 _ _ (hQq_n q) ih
  let z : C := Polynomial.eval₂ πC.toRingHom y Q0
  have hz_rad : z ∈ (⊥ : Ideal C).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨_, hP_prime⟩
    obtain ⟨q, hq_min, hqP⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := P) bot_le
    let qs : hfin.toFinset := ⟨q, hfin.mem_toFinset.mpr hq_min⟩
    have hz_eq : z = ∏ q' ∈ hfin.toFinset.attach, Polynomial.eval₂ πC.toRingHom y (Qq q') := by
      dsimp only [z, Q0]
      exact Polynomial.eval₂_finsetProd _ _ _ _
    rw [hz_eq]
    have hmem_q : (∏ q' ∈ hfin.toFinset.attach, Polynomial.eval₂ πC.toRingHom y (Qq q')) ∈ q := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_attach _ qs)]
      exact q.mul_mem_right _ (hQq_mem qs)
    exact hqP hmem_q
  obtain ⟨N, hN⟩ := hz_rad
  have hN0 : z ^ N = 0 := hN
  have hpow_n : ∀ (M : ℕ) (j : ℕ), gnorm ((Q0 ^ M).coeff j) ≤ 1 := by
    intro M
    induction M with
    | zero =>
      intro j; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp [gnorm_one, gnorm_zero]
    | succ k ih =>
      rw [pow_succ]; exact hmul_le1 _ _ ih hQ0_n
  refine ⟨Q0 ^ N, hQ0_m.pow N, hpow_n N, ?_⟩
  rw [Polynomial.eval₂_pow]
  exact hN0

lemma exists_tate_eval_ext (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C : Type} [CommRing C] [Algebra K C] (hC : IsAffinoidAlgebra K C)
    {r : ℕ} (ψ : TN K r →ₐ[K] C) {k : ℕ} (y : Fin k → C)
    (hy : ∀ i (n : MaxSpec C), evalNorm K C n (y i) ≤ 1) :
    ∃ Φ : TN K (r + k) →ₐ[K] C,
      Φ.comp (inclPrefix r k) = ψ ∧
      ∀ i : Fin k, Φ (tateVar K (r + k) (Fin.natAdd r i)) = y i := by
  by_cases hnt : Nontrivial C
  · rcases hC with ⟨s, πC, hπC⟩
    have hC : IsAffinoidAlgebra K C := ⟨s, πC, hπC⟩
    have h_ann_y : ∀ i : Fin k, ∃ Q : Polynomial (TN K s),
        Q.Monic ∧ (∀ j, gnorm (Q.coeff j) ≤ 1) ∧ Polynomial.eval₂ πC.toRingHom (y i) Q = 0 :=
      fun i => exists_monic_annihilator_of_evalNorm_le_one p K πC hπC (hy i)
    choose Qy hQy using h_ann_y
    have h_ann_x : ∀ j : Fin r, ∃ Q : Polynomial (TN K s),
        Q.Monic ∧ (∀ l, gnorm (Q.coeff l) ≤ 1) ∧
        Polynomial.eval₂ πC.toRingHom (ψ (tateVar K r j)) Q = 0 := fun j =>
      exists_monic_annihilator_of_evalNorm_le_one p K πC hπC fun n => by
        let q : MaxSpec (TN K r) := ⟨Ideal.comap ψ n.val, comap_isMaximal p K hC ψ n⟩
        rw [evalNorm_comp p K hC ψ n q rfl]
        exact evalNorm_tateVar_le_one p K r q j
    choose Qx hQx using h_ann_x
    let allY : Fin (r + k) → C := Fin.addCases (fun j => ψ (tateVar K r j)) y
    let allQ : Fin (r + k) → Polynomial (TN K s) := Fin.addCases Qx Qy
    have hallQ : ∀ i : Fin (r + k), (allQ i).Monic ∧ (∀ l, gnorm ((allQ i).coeff l) ≤ 1) ∧
        Polynomial.eval₂ πC.toRingHom (allY i) (allQ i) = 0 := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [allQ, allY, Fin.addCases_left] using hQx j
      · simpa only [allQ, allY, Fin.addCases_right] using hQy j
    obtain ⟨Ψ, _, hΨ_var⟩ :=
      exists_tate_eval_from_monic p K hC s πC (r + k) allY allQ hallQ
    let renameMap : Fin (r + k) → Fin (s + (r + k)) := Fin.natAdd s
    have hren_inj : Function.Injective renameMap := fun a b h => by
      have := congr_arg Fin.val h; simp [renameMap] at this; exact Fin.ext this
    have hnot_range : ∀ l : Fin s, Fin.castAdd (r + k) l ∉ Set.range renameMap := by
      rintro l ⟨j, hj⟩
      have := congr_arg Fin.val hj; simp [renameMap] at this; omega
    let suffixFun (f : TN K (r + k)) : MvPowerSeries (Fin (s + (r + k))) K :=
      fun t => if ∀ l : Fin s, t (Fin.castAdd (r + k) l) = 0 then
        coeff (t.comapDomain renameMap hren_inj.injOn) f.1 else 0
    have hsuffix_coeff : ∀ (f : TN K (r + k)) (t : Fin (s + (r + k)) →₀ ℕ),
        coeff t (suffixFun f) = if ∀ l : Fin s, t (Fin.castAdd (r + k) l) = 0 then
          coeff (t.comapDomain renameMap hren_inj.injOn) f.1 else 0 :=
      fun _ _ => rfl
    have hsuffix_mem : ∀ f : TN K (r + k), suffixFun f ∈ TateAlgebra K (s + (r + k)) := by
      intro f
      rw [mem_tate_iff, Metric.tendsto_nhds]
      intro ε hε
      rw [Filter.eventually_cofinite]
      have hfin := finite_norm_ge f hε
      refine (hfin.image (Finsupp.mapDomain renameMap)).subset fun t ht => ?_
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
        not_lt] at ht
      rw [hsuffix_coeff] at ht
      by_cases h0 : ∀ l : Fin s, t (Fin.castAdd (r + k) l) = 0
      · rw [if_pos h0] at ht
        refine ⟨t.comapDomain renameMap hren_inj.injOn, ht, ?_⟩
        ext i
        refine Fin.addCases (fun l => ?_) (fun j => ?_) i
        · rw [h0 l, Finsupp.mapDomain_of_notMem_range]
          exact hnot_range l
        · rw [Finsupp.mapDomain_apply hren_inj, Finsupp.comapDomain_apply]
      · rw [if_neg h0, norm_zero] at ht; linarith
    have hcomap_zero : (0 : Fin (s + (r + k)) →₀ ℕ).comapDomain renameMap hren_inj.injOn = 0 := by
      ext i; simp
    have hcomap_add : ∀ (p q : Fin (s + (r + k)) →₀ ℕ),
        (p + q).comapDomain renameMap hren_inj.injOn =
          p.comapDomain renameMap hren_inj.injOn + q.comapDomain renameMap hren_inj.injOn := by
      intro p q; ext i; simp [Finsupp.comapDomain_apply]
    have hmap_comap : ∀ (t : Fin (s + (r + k)) →₀ ℕ),
        (∀ l : Fin s, t (Fin.castAdd (r + k) l) = 0) →
        (t.comapDomain renameMap hren_inj.injOn).mapDomain renameMap = t := by
      intro t h0; ext i
      refine Fin.addCases (fun l => ?_) (fun j => ?_) i
      · rw [h0 l, Finsupp.mapDomain_of_notMem_range]
        exact hnot_range l
      · rw [Finsupp.mapDomain_apply hren_inj, Finsupp.comapDomain_apply]
    have hcomap_map : ∀ u : Fin (r + k) →₀ ℕ,
        (u.mapDomain renameMap).comapDomain renameMap hren_inj.injOn = u := by
      intro u; ext j; rw [Finsupp.comapDomain_apply, Finsupp.mapDomain_apply hren_inj]
    let inclSuffix : TN K (r + k) →ₐ[K] TN K (s + (r + k)) :=
      { toFun := fun f => ⟨suffixFun f, hsuffix_mem f⟩
        map_one' := Subtype.ext <| MvPowerSeries.ext fun t => by
          change coeff t (suffixFun 1) = coeff t (1 : MvPowerSeries _ K)
          rw [hsuffix_coeff, Subalgebra.coe_one, coeff_one, coeff_one]
          by_cases ht : t = 0
          · subst ht; simp [hcomap_zero]
          · rw [if_neg ht]
            by_cases h0 : ∀ l : Fin s, t (Fin.castAdd (r + k) l) = 0
            · rw [if_pos h0]
              have hne : t.comapDomain renameMap hren_inj.injOn ≠ 0 := by
                intro hz
                apply ht
                rw [← hmap_comap t h0, hz, Finsupp.mapDomain_zero]
              rw [if_neg hne]
            · rw [if_neg h0]
        map_mul' := fun a b => Subtype.ext <| MvPowerSeries.ext fun t => by
          change coeff t (suffixFun (a * b)) = coeff t (suffixFun a * suffixFun b)
          rw [hsuffix_coeff, coeff_mul]
          by_cases h0 : ∀ l : Fin s, t (Fin.castAdd (r + k) l) = 0
          · rw [if_pos h0, Subalgebra.coe_mul, coeff_mul]
            refine Finset.sum_bij
              (fun uv _ => (uv.1.mapDomain renameMap, uv.2.mapDomain renameMap))
              (fun uv huv => ?_) (fun uv1 _ uv2 _ h => ?_) (fun pq hpq => ?_) (fun uv _ => ?_)
            · rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv ⊢
              rw [← Finsupp.mapDomain_add, huv, hmap_comap t h0]
            · exact Prod.ext
                (Finsupp.mapDomain_injective hren_inj (congr_arg Prod.fst h))
                (Finsupp.mapDomain_injective hren_inj (congr_arg Prod.snd h))
            · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
              have hp0 : ∀ l : Fin s, pq.1 (Fin.castAdd (r + k) l) = 0 := fun l => by
                have := congr_arg (fun w : Fin (s + (r + k)) →₀ ℕ => w (Fin.castAdd (r + k) l)) hpq
                simp only [Finsupp.add_apply, h0 l, Nat.add_eq_zero_iff] at this
                exact this.1
              have hq0 : ∀ l : Fin s, pq.2 (Fin.castAdd (r + k) l) = 0 := fun l => by
                have := congr_arg (fun w : Fin (s + (r + k)) →₀ ℕ => w (Fin.castAdd (r + k) l)) hpq
                simp only [Finsupp.add_apply, h0 l, Nat.add_eq_zero_iff] at this
                exact this.2
              refine ⟨(pq.1.comapDomain renameMap hren_inj.injOn,
                pq.2.comapDomain renameMap hren_inj.injOn), ?_, ?_⟩
              · rw [Finset.HasAntidiagonal.mem_antidiagonal, ← hcomap_add, hpq]
              · exact Prod.ext (hmap_comap pq.1 hp0) (hmap_comap pq.2 hq0)
            · rw [hsuffix_coeff, hsuffix_coeff,
                if_pos (fun l => by rw [Finsupp.mapDomain_of_notMem_range]; exact hnot_range l),
                if_pos (fun l => by rw [Finsupp.mapDomain_of_notMem_range]; exact hnot_range l),
                hcomap_map, hcomap_map]
          · rw [if_neg h0]
            symm
            refine Finset.sum_eq_zero fun pq hpq => ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
            push Not at h0
            obtain ⟨l, hl⟩ := h0
            have hadd : pq.1 (Fin.castAdd (r + k) l) + pq.2 (Fin.castAdd (r + k) l) ≠ 0 := by
              rw [← Finsupp.add_apply, hpq]; exact hl
            by_cases hp : pq.1 (Fin.castAdd (r + k) l) = 0
            · have hq : pq.2 (Fin.castAdd (r + k) l) ≠ 0 := by omega
              rw [hsuffix_coeff b pq.2, if_neg (fun h => hq (h l)), mul_zero]
            · rw [hsuffix_coeff a pq.1, if_neg (fun h => hp (h l)), zero_mul]
        map_zero' := Subtype.ext <| MvPowerSeries.ext fun t => by
          change coeff t (suffixFun 0) = 0
          rw [hsuffix_coeff, Subalgebra.coe_zero, map_zero, ite_self]
        map_add' := fun a b => Subtype.ext <| MvPowerSeries.ext fun t => by
          change coeff t (suffixFun (a + b)) = coeff t (suffixFun a + suffixFun b)
          rw [map_add, hsuffix_coeff, hsuffix_coeff, hsuffix_coeff, Subalgebra.coe_add, map_add]
          split_ifs <;> simp
        commutes' := fun a => Subtype.ext <| MvPowerSeries.ext fun t => by
          change coeff t (suffixFun (algebraMap K _ a)) =
            coeff t (MvPowerSeries.C a : MvPowerSeries _ K)
          rw [hsuffix_coeff, coeff_C]
          change (if ∀ l : Fin s, t (Fin.castAdd (r + k) l) = 0 then
            coeff (t.comapDomain renameMap hren_inj.injOn) (MvPowerSeries.C a) else 0) = _
          rw [coeff_C]
          by_cases ht : t = 0
          · subst ht; simp [hcomap_zero]
          · rw [if_neg ht]
            by_cases h0 : ∀ l : Fin s, t (Fin.castAdd (r + k) l) = 0
            · rw [if_pos h0]
              have hne : t.comapDomain renameMap hren_inj.injOn ≠ 0 := by
                intro hz; apply ht; rw [← hmap_comap t h0, hz, Finsupp.mapDomain_zero]
              rw [if_neg hne]
            · rw [if_neg h0] }
    have hinclSuffix_var : ∀ i : Fin (r + k),
        inclSuffix (tateVar K (r + k) i) = tateVar K (s + (r + k)) (Fin.natAdd s i) := by
      intro i
      apply Subtype.ext
      apply MvPowerSeries.ext; intro t
      change coeff t (suffixFun (tateVar K (r + k) i)) = coeff t (X (Fin.natAdd s i))
      rw [hsuffix_coeff, coeff_X]
      change (if ∀ l : Fin s, t (Fin.castAdd (r + k) l) = 0 then
        coeff (t.comapDomain renameMap hren_inj.injOn) (X i) else 0) = _
      rw [coeff_X]
      by_cases ht : t = Finsupp.single (Fin.natAdd s i) 1
      · subst ht
        rw [if_pos rfl]
        have h0 : ∀ l : Fin s,
            (Finsupp.single (Fin.natAdd s i) 1 : Fin (s + (r + k)) →₀ ℕ)
              (Fin.castAdd (r + k) l) = 0 := fun l => by
          rw [Finsupp.single_eq_of_ne]
          intro h; exact hnot_range l ⟨i, h.symm⟩
        rw [if_pos h0]
        have heq : (Finsupp.single (Fin.natAdd s i) 1 : Fin (s + (r + k)) →₀ ℕ).comapDomain
            renameMap hren_inj.injOn = Finsupp.single i 1 := by
          ext j
          rw [Finsupp.comapDomain_apply]
          by_cases hji : j = i
          · subst hji; simp [renameMap]
          · simp only [Finsupp.single_apply, renameMap]
            rw [if_neg (fun h => hji (hren_inj h.symm)), if_neg (Ne.symm hji)]
        rw [heq, if_pos rfl]
      · rw [if_neg ht]
        by_cases h0 : ∀ l : Fin s, t (Fin.castAdd (r + k) l) = 0
        · rw [if_pos h0]
          have hne : t.comapDomain renameMap hren_inj.injOn ≠ Finsupp.single i 1 := by
            intro hz
            apply ht
            rw [← hmap_comap t h0, hz, Finsupp.mapDomain_single]
          rw [if_neg hne]
        · rw [if_neg h0]
    let Φ : TN K (r + k) →ₐ[K] C := Ψ.comp inclSuffix
    refine ⟨Φ, ?_, ?_⟩
    · apply tate_algHom_unique p K hC
      intro j
      change Ψ (inclSuffix (inclPrefix r k (tateVar K r j))) = ψ (tateVar K r j)
      rw [inclPrefix_tateVar, hinclSuffix_var, hΨ_var]
      simp [allY]
    · intro i
      change Ψ (inclSuffix (tateVar K (r + k) (Fin.natAdd r i))) = y i
      rw [hinclSuffix_var, hΨ_var]
      simp [allY]
  · have : Subsingleton C := not_nontrivial_iff_subsingleton.mp hnt
    let Φ : TN K (r + k) →ₐ[K] C :=
      { toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _
        commutes' := fun _ => Subsingleton.elim _ _ }
    exact ⟨Φ, AlgHom.ext fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

lemma isAffinoidSubdomain_rational (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {B : Type} [CommRing B] [Algebra K B] (hB : IsAffinoidAlgebra K B)
    {k : ℕ} (h0 : B) (h : Fin k → B)
    (hunit : ∃ c : K, c ≠ 0 ∧ algebraMap K B c ∈ Ideal.span (insert h0 (Set.range h))) :
    IsAffinoidSubdomain K B
      { m : MaxSpec B | ∀ i : Fin k, evalNorm K B m (h i) ≤ evalNorm K B m h0 } := by
  obtain ⟨r, πB, hπB⟩ := hB
  obtain ⟨lh0, hlh0⟩ := hπB h0
  choose lh hlh using fun i : Fin k => hπB (h i)
  let W : Set (MaxSpec B) :=
    { m : MaxSpec B | ∀ i : Fin k, evalNorm K B m (h i) ≤ evalNorm K B m h0 }
  let J : Ideal (TN K (r + k)) :=
    Ideal.map (inclPrefix r k).toRingHom (RingHom.ker πB.toRingHom) ⊔
      Ideal.span (Set.range fun i : Fin k =>
        inclPrefix r k lh0 * tateVar K (r + k) (Fin.natAdd r i) - inclPrefix r k (lh i))
  let A' : Type := TN K (r + k) ⧸ J
  have hA' : IsAffinoidAlgebra K A' :=
    ⟨r + k, Ideal.Quotient.mkₐ K J, Ideal.Quotient.mk_surjective⟩
  let qπ : (TN K r ⧸ RingHom.ker πB.toRingHom) ≃ₐ[K] B :=
    Ideal.quotientKerAlgEquivOfSurjective hπB
  have hker_le_J : RingHom.ker πB.toRingHom ≤
      RingHom.ker ((Ideal.Quotient.mkₐ K J).comp (inclPrefix r k)).toRingHom := by
    intro a ha
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk J (inclPrefix r k a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha)
  let ι : B →ₐ[K] A' :=
    (Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K J).comp (inclPrefix r k)) hker_le_J).comp
      qπ.symm.toAlgHom
  have hι_πB : ι.comp πB = (Ideal.Quotient.mkₐ K J).comp (inclPrefix r k) := by
    apply AlgHom.ext; intro a
    have h1 : qπ.symm (πB a) = Ideal.Quotient.mk _ a := by
      apply qπ.injective; rw [qπ.apply_symm_apply]; rfl
    change Ideal.Quotient.liftₐ _ _ hker_le_J (qπ.symm (πB a)) = _
    rw [h1]; rfl
  have hι_πB_apply : ∀ a : TN K r, ι (πB a) = Ideal.Quotient.mk J (inclPrefix r k a) :=
    fun a => AlgHom.congr_fun hι_πB a
  refine ⟨A', inferInstance, inferInstance, hA', ι, ?_, ?_⟩
  · ext m'
    simp only [Set.mem_univ, iff_true, comapPreimage, Set.mem_ofPred_eq]
    let m : MaxSpec B := ⟨Ideal.comap ι m'.val, comap_isMaximal p K hA' ι m'⟩
    refine ⟨m, ?_, rfl⟩
    intro i
    have hrel : ι h0 * Ideal.Quotient.mk J (tateVar K (r + k) (Fin.natAdd r i)) = ι (h i) := by
      rw [← hlh0, ← hlh i, hι_πB_apply lh0, hι_πB_apply (lh i), ← map_mul]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
    rw [← evalNorm_comp p K hA' ι m' m rfl (h i), ← evalNorm_comp p K hA' ι m' m rfl h0,
      ← hrel, evalNorm_mul p K hA']
    let q' : MaxSpec (TN K (r + k)) :=
      ⟨Ideal.comap (Ideal.Quotient.mkₐ K J) m'.val,
        comap_isMaximal p K hA' (Ideal.Quotient.mkₐ K J) m'⟩
    have hS_le1 :
        evalNorm K A' m' (Ideal.Quotient.mk J (tateVar K (r + k) (Fin.natAdd r i))) ≤ 1 := by
      change evalNorm K A' m' ((Ideal.Quotient.mkₐ K J) (tateVar K (r + k) (Fin.natAdd r i))) ≤ 1
      rw [evalNorm_comp p K hA' (Ideal.Quotient.mkₐ K J) m' q' rfl]
      exact evalNorm_tateVar_le_one p K (r + k) q' (Fin.natAdd r i)
    exact (mul_le_mul_of_nonneg_left hS_le1 (evalNorm_nonneg m' _)).trans (by simp)
  · intro C _ _ hC ψ hψW
    have hh0_unit : IsUnit (ψ h0) := by
      by_contra hnu
      obtain ⟨n, hn_max, hh0_mem⟩ :=
        Ideal.exists_le_maximal (Ideal.span {ψ h0})
          (by rw [ne_eq, Ideal.span_singleton_eq_top]; exact hnu)
      have hh0_in : ψ h0 ∈ n := hh0_mem (Ideal.subset_span rfl)
      have hnW : (⟨n, hn_max⟩ : MaxSpec C) ∈ comapPreimage ψ W := by rw [hψW]; trivial
      obtain ⟨m, hmW, hcomap⟩ := hnW
      have hspan_le : Ideal.map ψ.toRingHom (Ideal.span (insert h0 (Set.range h))) ≤ n := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨b, hb, rfl⟩
        rw [SetLike.mem_coe]
        rcases Set.mem_insert_iff.mp hb with rfl | ⟨i, rfl⟩
        · exact hh0_in
        · have hle := hmW i
          rw [← evalNorm_comp p K hC ψ ⟨n, hn_max⟩ m hcomap (h i),
            ← evalNorm_comp p K hC ψ ⟨n, hn_max⟩ m hcomap h0] at hle
          have h0_ev : evalNorm K C ⟨n, hn_max⟩ (ψ h0) = 0 :=
            (evalNorm_eq_zero_iff p K hC ⟨n, hn_max⟩ (ψ h0)).mpr hh0_in
          rw [h0_ev] at hle
          have hi_ev : evalNorm K C ⟨n, hn_max⟩ (ψ (h i)) = 0 :=
            le_antisymm hle (evalNorm_nonneg _ _)
          exact (evalNorm_eq_zero_iff p K hC ⟨n, hn_max⟩ (ψ (h i))).mp hi_ev
      obtain ⟨c, hc0, hc_mem⟩ := hunit
      have hc_in : algebraMap K C c ∈ n := by
        have := hspan_le (Ideal.mem_map_of_mem _ hc_mem)
        simpa [AlgHom.commutes] using this
      have h1_in : (1 : C) ∈ n := by
        have : (1 : C) = algebraMap K C c⁻¹ * algebraMap K C c := by
          rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
        rw [this]
        exact n.mul_mem_left _ hc_in
      exact hn_max.ne_top ((Ideal.eq_top_iff_one n).mpr h1_in)
    obtain ⟨u0, hu0⟩ := hh0_unit
    let y : Fin k → C := fun i => ψ (h i) * ((u0⁻¹ : Cˣ) : C)
    have hy_le1 : ∀ i (n : MaxSpec C), evalNorm K C n (y i) ≤ 1 := by
      intro i n
      have hnW : n ∈ comapPreimage ψ W := by rw [hψW]; trivial
      obtain ⟨m, hmW, hcomap⟩ := hnW
      have hmul : y i * ψ h0 = ψ (h i) := by
        dsimp only [y]; rw [mul_assoc, ← hu0, Units.inv_mul, mul_one]
      have h1 : evalNorm K C n (y i) * evalNorm K C n (ψ h0) = evalNorm K C n (ψ (h i)) := by
        rw [← evalNorm_mul p K hC, hmul]
      have hh0_pos : 0 < evalNorm K C n (ψ h0) := by
        refine lt_of_le_of_ne (evalNorm_nonneg n _) ?_
        intro heq
        have hmem := (evalNorm_eq_zero_iff p K hC n (ψ h0)).mp heq.symm
        have h1_in : (1 : C) ∈ n.val := by
          have : (1 : C) = ((u0⁻¹ : Cˣ) : C) * ψ h0 := by rw [← hu0, Units.inv_mul]
          rw [this]; exact n.val.mul_mem_left _ hmem
        exact n.property.ne_top ((Ideal.eq_top_iff_one n.val).mpr h1_in)
      have hle : evalNorm K C n (ψ (h i)) ≤ evalNorm K C n (ψ h0) := by
        rw [evalNorm_comp p K hC ψ n m hcomap (h i), evalNorm_comp p K hC ψ n m hcomap h0]
        exact hmW i
      rw [← h1] at hle
      nlinarith
    obtain ⟨Φ, hΦ_pref, hΦ_var⟩ := exists_tate_eval_ext p K hC (ψ.comp πB) y hy_le1
    have hΦ_pref_apply : ∀ a : TN K r, Φ (inclPrefix r k a) = ψ (πB a) :=
      fun a => AlgHom.congr_fun hΦ_pref a
    have hJ_le : J ≤ RingHom.ker Φ.toRingHom := by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        rw [Ideal.mem_comap, RingHom.mem_ker]
        change Φ (inclPrefix r k a) = 0
        rw [hΦ_pref_apply a]
        have ha0 : πB a = 0 := ha
        rw [ha0, map_zero]
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        change Φ (inclPrefix r k lh0 * tateVar K (r + k) (Fin.natAdd r i) -
          inclPrefix r k (lh i)) = 0
        rw [map_sub, map_mul, hΦ_pref_apply lh0, hΦ_pref_apply (lh i), hΦ_var i, hlh0, hlh i]
        dsimp only [y]
        rw [← hu0, mul_left_comm, Units.mul_inv, mul_one, sub_self]
    let φ : A' →ₐ[K] C := Ideal.Quotient.liftₐ J Φ hJ_le
    have hφ_comp : φ.comp ι = ψ := by
      apply AlgHom.ext; intro b
      obtain ⟨a, rfl⟩ := hπB b
      change φ (ι (πB a)) = ψ (πB a)
      rw [hι_πB_apply a]
      change Φ (inclPrefix r k a) = ψ (πB a)
      exact hΦ_pref_apply a
    have hφ_apply : ∀ b : B, φ (ι b) = ψ b := fun b => AlgHom.congr_fun hφ_comp b
    refine ⟨φ, hφ_comp, ?_⟩
    · intro φ' hφ'
      have hφ'_apply : ∀ b : B, φ' (ι b) = ψ b := fun b => AlgHom.congr_fun hφ' b
      have hcomp_eq : φ'.comp (Ideal.Quotient.mkₐ K J) = φ.comp (Ideal.Quotient.mkₐ K J) := by
        apply tate_algHom_unique p K hC
        intro idx
        refine Fin.addCases (fun j => ?_) (fun i => ?_) idx
        · rw [← inclPrefix_tateVar r k j]
          change φ' (Ideal.Quotient.mk J (inclPrefix r k (tateVar K r j))) =
            φ (Ideal.Quotient.mk J (inclPrefix r k (tateVar K r j)))
          rw [← hι_πB_apply, hφ'_apply, hφ_apply]
        · have hrel' : ψ h0 * φ' (Ideal.Quotient.mk J (tateVar K (r + k) (Fin.natAdd r i))) =
              ψ (h i) := by
            have hrel : ι h0 * Ideal.Quotient.mk J (tateVar K (r + k) (Fin.natAdd r i)) =
                ι (h i) := by
              rw [← hlh0, ← hlh i, hι_πB_apply lh0, hι_πB_apply (lh i), ← map_mul]
              exact Ideal.Quotient.eq.mpr (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
            have := congr_arg φ' hrel
            rw [map_mul, hφ'_apply h0, hφ'_apply (h i)] at this
            exact this
          have hφ'_i : φ' (Ideal.Quotient.mk J (tateVar K (r + k) (Fin.natAdd r i))) = y i := by
            calc φ' (Ideal.Quotient.mk J (tateVar K (r + k) (Fin.natAdd r i)))
                = ((u0⁻¹ : Cˣ) : C) * (ψ h0 *
                    φ' (Ideal.Quotient.mk J (tateVar K (r + k) (Fin.natAdd r i)))) := by
                    rw [← mul_assoc, ← hu0, Units.inv_mul, one_mul]
              _ = ((u0⁻¹ : Cˣ) : C) * ψ (h i) := by rw [hrel']
              _ = y i := by dsimp only [y]; ring
          change φ' (Ideal.Quotient.mk J (tateVar K (r + k) (Fin.natAdd r i))) =
            Φ (tateVar K (r + k) (Fin.natAdd r i))
          rw [hφ'_i, hΦ_var i]
      apply AlgHom.ext; intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact AlgHom.congr_fun hcomp_eq a

end EvaluationMapsAndRationalSubdomains

section PowerBoundedAndGoingDown

def B_circ (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {B : Type} [CommRing B] [Algebra K B] (hB : IsAffinoidAlgebra K B) : Subring B where
  carrier := { b : B | ∀ n : MaxSpec B, evalNorm K B n b ≤ 1 }
  mul_mem' {a b} ha hb n := by
    rw [evalNorm_mul p K hB]
    exact (mul_le_mul (ha n) (hb n) (evalNorm_nonneg _ _) zero_le_one).trans (by norm_num)
  one_mem' n := by rw [evalNorm_one]
  add_mem' {a b} ha hb n := (evalNorm_add_le_max p K hB n a b).trans (max_le (ha n) (hb n))
  zero_mem' n := by rw [evalNorm_zero]; exact zero_le_one
  neg_mem' {a} ha n := by rw [evalNorm_neg p K hB]; exact ha n

def B_cc (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {B : Type} [CommRing B] [Algebra K B] (hB : IsAffinoidAlgebra K B) :
    Ideal (B_circ p K hB) where
  carrier := { b : B_circ p K hB | ∀ n : MaxSpec B, evalNorm K B n b.1 < 1 }
  add_mem' {a b} ha hb n :=
    (evalNorm_add_le_max p K hB n a.1 b.1).trans_lt (max_lt (ha n) (hb n))
  zero_mem' n := by
    change evalNorm K B n 0 < 1
    rw [evalNorm_zero]
    exact zero_lt_one
  smul_mem' r {b} hb n := by
    change evalNorm K B n (r.1 * b.1) < 1
    rw [evalNorm_mul p K hB]
    exact (mul_le_of_le_one_left (evalNorm_nonneg _ _) (r.2 n)).trans_lt (hb n)

lemma mem_TN_circ_iff (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (d : ℕ) (a : TN K d) :
    a ∈ B_circ p K (isAffinoidAlgebra_TN K d) ↔ gnorm a ≤ 1 := by
  constructor
  · intro ha
    obtain ⟨m, hm⟩ := exists_evalNorm_eq_gnorm p K a
    rw [← hm]
    exact ha m
  · intro ha n
    exact (evalNorm_le_gnorm p K d n a).trans ha

lemma mem_TN_cc_iff (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (d : ℕ)
    (a : B_circ p K (isAffinoidAlgebra_TN K d)) :
    a ∈ B_cc p K (isAffinoidAlgebra_TN K d) ↔ gnorm a.1 < 1 := by
  constructor
  · intro ha
    obtain ⟨m, hm⟩ := exists_evalNorm_eq_gnorm p K a.1
    rw [← hm]
    exact ha m
  · intro ha n
    exact (evalNorm_le_gnorm p K d n a.1).trans_lt ha

lemma exists_algHom_lift_of_isAlgClosed {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra.IsAlgebraic k F] [IsAlgClosed E] :
    Nonempty (F →ₐ[k] E) :=
  ⟨IsAlgClosed.lift⟩

lemma exists_piK_pow_mul_le_one (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (R : ℝ) :
    ∃ k : ℕ, ‖piK p K‖ ^ k * R ≤ 1 := by
  by_cases hR : R ≤ 0
  · refine ⟨0, ?_⟩
    rw [pow_zero, one_mul]
    linarith
  · push Not at hR
    have hpi_lt : ‖piK p K‖ < 1 := norm_piK_lt_one p K
    have hpi_pos : 0 < ‖piK p K‖ := norm_piK_pos p K
    have htend : Filter.Tendsto (fun n : ℕ => ‖piK p K‖ ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hpi_pos.le hpi_lt
    have hev := (Metric.tendsto_atTop.mp htend) (R⁻¹) (inv_pos.mpr hR)
    obtain ⟨k, hk⟩ := hev
    refine ⟨k, ?_⟩
    have h1 := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hpi_pos.le k)] at h1
    calc ‖piK p K‖ ^ k * R ≤ R⁻¹ * R := mul_le_mul_of_nonneg_right h1.le hR.le
      _ = 1 := inv_mul_cancel₀ hR.ne'

lemma isIntegrallyClosed_TN_circ (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (d : ℕ) :
    IsIntegrallyClosed (B_circ p K (isAffinoidAlgebra_TN K d)) := by
  let R := B_circ p K (isAffinoidAlgebra_TN K d)
  let F := FractionRing (TN K d)
  have : IsDomain (TN K d) := inferInstance
  have : IsIntegrallyClosed (TN K d) := isIntegrallyClosed_TN p K d
  let _ : Algebra R F := ((algebraMap (TN K d) F).comp R.subtype).toAlgebra
  have hfrac : IsFractionRing R F := by
    rw [IsFractionRing, isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨y, hy⟩
      have hy0 : y.1 ≠ 0 := fun h => nonZeroDivisors.ne_zero hy (Subtype.ext h)
      exact IsLocalization.map_units F ⟨y.1, mem_nonZeroDivisors_of_ne_zero hy0⟩
    · intro z
      obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (TN K d)) z
      have hb0 : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
      obtain ⟨N, hN⟩ := exists_piK_pow_mul_le_one p K (max (gnorm a) (gnorm b.1))
      let c : K := (piK p K) ^ N
      have hc0 : c ≠ 0 := pow_ne_zero N (norm_ne_zero_iff.mp (norm_piK_pos p K).ne')
      have ha'_mem : algebraMap K (TN K d) c * a ∈ R := by
        rw [mem_TN_circ_iff, gnorm_mul, gnorm_C, norm_pow]
        exact (mul_le_mul_of_nonneg_left (le_max_left _ _)
          (pow_nonneg (norm_nonneg _) _)).trans hN
      have hb'_mem : algebraMap K (TN K d) c * b.1 ∈ R := by
        rw [mem_TN_circ_iff, gnorm_mul, gnorm_C, norm_pow]
        exact (mul_le_mul_of_nonneg_left (le_max_right _ _)
          (pow_nonneg (norm_nonneg _) _)).trans hN
      let a' : R := ⟨algebraMap K (TN K d) c * a, ha'_mem⟩
      let b' : R := ⟨algebraMap K (TN K d) c * b.1, hb'_mem⟩
      have hb'_ne : b' ≠ 0 := by
        intro h
        have h1 : algebraMap K (TN K d) c * b.1 = 0 := congr_arg Subtype.val h
        have hc_ne : algebraMap K (TN K d) c ≠ 0 := by
          intro h0
          have := congr_arg gnorm h0
          rw [gnorm_C, gnorm_zero, norm_eq_zero] at this
          exact hc0 this
        exact mul_ne_zero hc_ne hb0 h1
      refine ⟨(a', ⟨b', mem_nonZeroDivisors_of_ne_zero hb'_ne⟩), ?_⟩
      change z * algebraMap (TN K d) F (algebraMap K (TN K d) c * b.1) =
        algebraMap (TN K d) F (algebraMap K (TN K d) c * a)
      rw [map_mul, map_mul, mul_left_comm, hz, mul_comm]
    · intro x y hxy
      have h1 : x = y := Subtype.ext (IsFractionRing.injective (TN K d) F hxy)
      exact ⟨1, by rw [h1]⟩
  rw [isIntegrallyClosed_iff F]
  intro x hx
  have hx_TN : IsIntegral (TN K d) x := by
    obtain ⟨Q, hQm, hQx⟩ := hx
    refine ⟨Q.map R.subtype, hQm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hQx
  obtain ⟨f, hf⟩ := (isIntegrallyClosed_iff F).mp (isIntegrallyClosed_TN p K d) hx_TN
  have hf_le1 : gnorm f ≤ 1 := by
    obtain ⟨Q, hQm, hQx⟩ := hx
    have hQf : Polynomial.eval₂ R.subtype f Q = 0 := by
      apply IsFractionRing.injective (TN K d) F
      rw [map_zero, Polynomial.hom_eval₂, hf]
      exact hQx
    by_contra hgt
    push Not at hgt
    have hf_pos : 0 < gnorm f := zero_lt_one.trans hgt
    let m := Q.natDegree
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQm hm0
      rw [hQ1, Polynomial.eval₂_one] at hQf
      exact one_ne_zero hQf
    have hsum : ∑ j ∈ Finset.range (m + 1), (Q.coeff j).1 * f ^ j = 0 := by
      rw [Polynomial.eval₂_eq_sum_range] at hQf
      exact hQf
    rw [Finset.sum_range_succ, ← Polynomial.leadingCoeff, hQm.leadingCoeff,
      Subring.coe_one, one_mul] at hsum
    have hfm : f ^ m = -(∑ j ∈ Finset.range m, (Q.coeff j).1 * f ^ j) := by
      linear_combination hsum
    have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hm_pos.ne'
    have hrest_lt : gnorm (∑ j ∈ Finset.range m, (Q.coeff j).1 * f ^ j) < (gnorm f) ^ m := by
      refine (MvPowerSeries.Finset.Nonempty.map_sum_le_sup'_map gnorm hne _
        gnorm_add_le_max).trans_lt ((Finset.sup'_lt_iff hne).mpr fun j hj => ?_)
      have hjlt : j < m := Finset.mem_range.mp hj
      rw [gnorm_mul, gnorm_pow]
      have hqj : gnorm (Q.coeff j).1 ≤ 1 := (mem_TN_circ_iff p K d _).mp (Q.coeff j).2
      calc gnorm (Q.coeff j).1 * (gnorm f) ^ j
          ≤ 1 * (gnorm f) ^ j := mul_le_mul_of_nonneg_right hqj (pow_nonneg hf_pos.le j)
        _ = (gnorm f) ^ j := one_mul _
        _ < (gnorm f) ^ m := pow_lt_pow_right₀ hgt hjlt
    have hpow_eq : gnorm (f ^ m) = (gnorm f) ^ m := gnorm_pow f m
    rw [hfm, gnorm_neg] at hpow_eq
    linarith
  exact ⟨⟨f, (mem_TN_circ_iff p K d f).mpr hf_le1⟩, hf⟩

noncomputable def redTateHom (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (d : ℕ) :
    B_circ p K (isAffinoidAlgebra_TN K d) →+* MvPolynomial (Fin d) (ResField K) where
  toFun a := redTatePoly K a.1 ((mem_TN_circ_iff p K d a.1).mp a.2)
  map_zero' := by
    apply MvPolynomial.ext; intro t
    rw [coeff_redTatePoly, MvPolynomial.coeff_zero]
    have h0 : mkOK K (coeff t (0 : TN K d).1) (by simp) = 0 :=
      Subtype.ext (by change coeff t (0 : TN K d).1 = 0; simp)
    change Ideal.Quotient.mk (mK K) (mkOK K (coeff t (0 : TN K d).1) _) = 0
    rw [h0, map_zero]
  map_one' := by
    apply MvPolynomial.ext; intro t
    rw [coeff_redTatePoly, MvPolynomial.coeff_one]
    by_cases ht : t = 0
    · subst ht
      have h1 : mkOK K (coeff 0 (1 : TN K d).1) (by simp) = 1 :=
        Subtype.ext (by change coeff 0 (1 : TN K d).1 = 1; simp)
      rw [if_pos rfl]
      change Ideal.Quotient.mk (mK K) (mkOK K (coeff 0 (1 : TN K d).1) _) = 1
      rw [h1, map_one]
    · rw [if_neg (Ne.symm ht)]
      have h0 : mkOK K (coeff t (1 : TN K d).1) (by simp [coeff_one, ht]) = 0 :=
        Subtype.ext (by change coeff t (1 : TN K d).1 = 0; simp [coeff_one, ht])
      change Ideal.Quotient.mk (mK K) (mkOK K (coeff t (1 : TN K d).1) _) = 0
      rw [h0, map_zero]
  map_add' a b := by
    apply MvPolynomial.ext; intro t
    rw [MvPolynomial.coeff_add, coeff_redTatePoly, coeff_redTatePoly, coeff_redTatePoly, ← map_add]
    congr 1
  map_mul' a b := by
    apply MvPolynomial.ext; intro t
    rw [MvPolynomial.coeff_mul, coeff_redTatePoly]
    simp_rw [coeff_redTatePoly, ← map_mul, ← map_sum]
    congr 1
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    change coeff t (a.1 * b.1).1 = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal t,
      coeff pq.1 a.1.1 * coeff pq.2 b.1.1
    rw [Subalgebra.coe_mul, coeff_mul]

lemma coeff_mvPolyToTN {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}
    (q : MvPolynomial (Fin d) K) (t : Fin d →₀ ℕ) :
    coeff t (mvPolyToTN K d q).1 = MvPolynomial.coeff t q := by
  induction q using MvPolynomial.induction_on' with
  | add f g ihf ihg =>
    rw [map_add, Subalgebra.coe_add, map_add, MvPolynomial.coeff_add, ihf, ihg]
  | monomial u c =>
    have h1 : (mvPolyToTN K d (MvPolynomial.monomial u c)).1 = MvPowerSeries.monomial u c := by
      have hpow : MvPolynomial.monomial u c =
          MvPolynomial.C c * ∏ i ∈ u.support, (MvPolynomial.X i) ^ (u i) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod]
      rw [hpow, map_mul, Subalgebra.coe_mul, map_prod, SubmonoidClass.coe_finsetProd]
      have hC : (mvPolyToTN K d (MvPolynomial.C c)).1 = C c := by
        rw [mvPolyToTN, MvPolynomial.aeval_C]; rfl
      have hX : ∀ i : Fin d, (mvPolyToTN K d (MvPolynomial.X i ^ u i)).1 = (X i) ^ (u i) := by
        intro i; rw [map_pow, Subalgebra.coe_pow, mvPolyToTN, MvPolynomial.aeval_X]; rfl
      simp_rw [hC, hX]
      ext s
      rw [coeff_monomial, coeff_C_mul]
      have hXpow : ∀ (i : Fin d) (k : ℕ),
          (X i : MvPowerSeries (Fin d) K) ^ k = MvPowerSeries.monomial (Finsupp.single i k) 1 := by
        intro i k
        have hX1 : (X i : MvPowerSeries (Fin d) K) =
            MvPowerSeries.monomial (Finsupp.single i 1) 1 := by
          ext u; rw [coeff_X, coeff_monomial]
        induction k with
        | zero => simp [MvPowerSeries.monomial_zero_eq_C]
        | succ k ih =>
          rw [pow_succ, ih, hX1, MvPowerSeries.monomial_mul_monomial, one_mul,
            ← Finsupp.single_add]
      have hprod : (∏ i ∈ u.support, (X i : MvPowerSeries (Fin d) K) ^ (u i)) =
          MvPowerSeries.monomial u 1 := by
        have : ∀ S : Finset (Fin d),
            (∏ i ∈ S, (X i : MvPowerSeries (Fin d) K) ^ (u i)) =
              MvPowerSeries.monomial (∑ i ∈ S, Finsupp.single i (u i)) 1 := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp [MvPowerSeries.monomial_zero_eq_C]
          | insert i S hi ih =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, hXpow,
              MvPowerSeries.monomial_mul_monomial, one_mul]
        rw [this u.support]
        have hsum_u : (∑ i ∈ u.support, Finsupp.single i (u i)) = u := by
          change u.sum Finsupp.single = u
          exact Finsupp.sum_single u
        rw [hsum_u]
      rw [hprod, coeff_monomial]
      split_ifs <;> simp
    rw [h1, coeff_monomial, MvPolynomial.coeff_monomial]
    simp [eq_comm]

lemma redTateHom_surjective (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (d : ℕ) :
    Function.Surjective (redTateHom p K d) := by
  classical
  intro q
  have hlift : ∀ t : Fin d →₀ ℕ, ∃ c : OK K, Ideal.Quotient.mk (mK K) c = MvPolynomial.coeff t q :=
    fun t => Ideal.Quotient.mk_surjective (MvPolynomial.coeff t q)
  choose c hc using hlift
  let P_K : MvPolynomial (Fin d) K := ∑ t ∈ q.support, MvPolynomial.monomial t (c t).1
  let f : TN K d := mvPolyToTN K d P_K
  have hcoeff_P : ∀ t, MvPolynomial.coeff t P_K = if t ∈ q.support then (c t).1 else 0 := by
    intro t
    dsimp only [P_K]
    rw [MvPolynomial.coeff_sum]
    by_cases ht : t ∈ q.support
    · rw [if_pos ht, Finset.sum_eq_single t]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      · intro u _ hne; rw [MvPolynomial.coeff_monomial, if_neg hne]
      · intro h; exfalso; exact h ht
    · rw [if_neg ht]
      apply Finset.sum_eq_zero
      intro u hu
      rw [MvPolynomial.coeff_monomial, if_neg (fun h : u = t => ht (h ▸ hu))]
  have hf_norm : gnorm f ≤ 1 := by
    rw [gnorm_le_iff f zero_le_one]
    intro t
    rw [coeff_mvPolyToTN, hcoeff_P]
    split_ifs
    · exact (c t).2
    · rw [norm_zero]; exact zero_le_one
  refine ⟨⟨f, (mem_TN_circ_iff p K d f).mpr hf_norm⟩, ?_⟩
  apply MvPolynomial.ext; intro t
  change MvPolynomial.coeff t (redTatePoly K f hf_norm) = MvPolynomial.coeff t q
  rw [coeff_redTatePoly]
  by_cases ht : t ∈ q.support
  · have heq : mkOK K (coeff t f.1)
        (by rw [coeff_mvPolyToTN, hcoeff_P, if_pos ht]; exact (c t).2) = c t :=
      Subtype.ext (by change coeff t f.1 = (c t).1; rw [coeff_mvPolyToTN, hcoeff_P, if_pos ht])
    change Ideal.Quotient.mk (mK K) (mkOK K (coeff t f.1) _) = MvPolynomial.coeff t q
    rw [heq, hc t]
  · have hq0 : MvPolynomial.coeff t q = 0 := MvPolynomial.notMem_support_iff.mp ht
    have heq : mkOK K (coeff t f.1)
        (by rw [coeff_mvPolyToTN, hcoeff_P, if_neg ht, norm_zero]; exact zero_le_one) = 0 :=
      Subtype.ext (by change coeff t f.1 = 0; rw [coeff_mvPolyToTN, hcoeff_P, if_neg ht])
    change Ideal.Quotient.mk (mK K) (mkOK K (coeff t f.1) _) = MvPolynomial.coeff t q
    rw [heq, map_zero, hq0]

lemma ker_redTateHom (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (d : ℕ) :
    RingHom.ker (redTateHom p K d) = B_cc p K (isAffinoidAlgebra_TN K d) := by
  ext a
  rw [RingHom.mem_ker, mem_TN_cc_iff]
  have ha_le : gnorm a.1 ≤ 1 := (mem_TN_circ_iff p K d a.1).mp a.2
  constructor
  · intro h0
    obtain ⟨t0, ht0⟩ := exists_coeff_eq_gnorm a.1
    have hc := congr_arg (MvPolynomial.coeff t0) h0
    change MvPolynomial.coeff t0 (redTatePoly K a.1 ha_le) = 0 at hc
    rw [coeff_redTatePoly, Ideal.Quotient.eq_zero_iff_mem] at hc
    have hlt : ‖coeff t0 a.1.1‖ < 1 := hc
    rwa [← ht0]
  · intro hlt
    apply MvPolynomial.ext; intro t
    change MvPolynomial.coeff t (redTatePoly K a.1 ha_le) = 0
    rw [coeff_redTatePoly, Ideal.Quotient.eq_zero_iff_mem]
    change ‖coeff t a.1.1‖ < 1
    exact (norm_coeff_le_gnorm a.1 t).trans_lt hlt

lemma exists_maxSpec_of_maximal_circ (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {B : Type} [CommRing B] [Algebra K B] [IsDomain B] (hB : IsAffinoidAlgebra K B)
    (M : Ideal (B_circ p K hB)) (hM_max : M.IsMaximal) (hM_cc : B_cc p K hB ≤ M) :
    ∃ m : MaxSpec B, ∀ x : B_circ p K hB, x ∈ M ↔ evalNorm K B m x.1 < 1 := by
  have : CompleteSpace K := completeSpace_of_padic p K
  rcases hB with ⟨r, πB, hπB⟩
  have hB : IsAffinoidAlgebra K B := ⟨r, πB, hπB⟩
  obtain ⟨d, β, _, hι_inj, hι_fin⟩ := noether_normalization p K r πB hπB
  let ι : TN K d →ₐ[K] B := πB.comp β
  let TNc := B_circ p K (isAffinoidAlgebra_TN K d)
  let Bc := B_circ p K hB
  have hι_mem : ∀ a : TNc, ι a.1 ∈ Bc := by
    intro a n
    let q : MaxSpec (TN K d) := ⟨Ideal.comap ι n.val, comap_isMaximal p K hB ι n⟩
    rw [evalNorm_comp p K hB ι n q rfl]
    exact a.2 q
  let ι_circ : TNc →+* Bc :=
    { toFun := fun a => ⟨ι a.1, hι_mem a⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun a b => Subtype.ext (map_mul ι a.1 b.1)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b => Subtype.ext (map_add ι a.1 b.1) }
  have hι_circ_inj : Function.Injective ι_circ := fun a b h =>
    Subtype.ext (hι_inj (congr_arg Subtype.val h))
  let _ : Algebra TNc Bc := ι_circ.toAlgebra
  have : FaithfulSMul TNc Bc :=
    (faithfulSMul_iff_algebraMap_injective TNc Bc).mpr hι_circ_inj
  have : IsIntegrallyClosed TNc := isIntegrallyClosed_TN_circ p K d
  have hι_circ_int : Algebra.IsIntegral TNc Bc := by
    refine ⟨fun b => ?_⟩
    let _ : Algebra (TN K d) B := ι.toRingHom.toAlgebra
    obtain ⟨_, _, _, _, _, hmin_le1⟩ := maxModulus_domain p K hB ι hι_inj hι_fin b.1
    have hint_alg : Algebra.IsIntegral (TN K d) B := ⟨RingHom.IsIntegral.of_finite hι_fin⟩
    have hint_b : IsIntegral (TN K d) b.1 := Algebra.IsIntegral.isIntegral b.1
    let P := minpoly (TN K d) b.1
    have hP_le1 : ∀ j, gnorm (P.coeff j) ≤ 1 := hmin_le1 b.2
    let Q : Polynomial TNc := ∑ j ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial j (⟨P.coeff j, (mem_TN_circ_iff p K d _).mpr (hP_le1 j)⟩ : TNc)
    have hQ_coeff : ∀ j, (Q.coeff j).1 = P.coeff j := by
      intro j
      dsimp only [Q]
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial]
      by_cases hj : j < P.natDegree + 1
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; exfalso; exact h (Finset.mem_range.mpr hj)
      · rw [Finset.sum_eq_zero]
        · rw [Subring.coe_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        · intro i hi; have := Finset.mem_range.mp hi; simp [show i ≠ j by omega]
    have hQ_map : Q.map TNc.subtype = P := by
      apply Polynomial.ext; intro j; rw [Polynomial.coeff_map]; exact hQ_coeff j
    have hQm : Q.Monic := by
      have hdeg : Q.natDegree = P.natDegree := by
        have hle : Q.natDegree ≤ P.natDegree := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro j hj
          apply Subtype.ext
          rw [hQ_coeff j, Subring.coe_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hj]
        have hge : P.natDegree ≤ Q.natDegree := by
          rw [← hQ_map]; exact Polynomial.natDegree_map_le
        exact le_antisymm hle hge
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
      apply Subtype.ext
      rw [hQ_coeff, Subring.coe_one]
      exact (minpoly.monic hint_b).leadingCoeff
    refine ⟨Q, hQm, ?_⟩
    apply Subtype.ext
    have h1 : (Polynomial.eval₂ ι_circ b Q).1 =
        Polynomial.eval₂ ι.toRingHom b.1 (Q.map TNc.subtype) := by
      rw [Polynomial.eval₂_map]
      change (Bc.subtype) (Polynomial.eval₂ ι_circ b Q) = _
      rw [Polynomial.hom_eval₂]
      rfl
    change (Polynomial.eval₂ ι_circ b Q).1 = 0
    rw [h1, hQ_map]
    exact minpoly.aeval (TN K d) b.1
  let N0 : Ideal TNc := Ideal.comap ι_circ M
  have hN0_max : N0.IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M
  have hTNcc_le : B_cc p K (isAffinoidAlgebra_TN K d) ≤ N0 := by
    intro a ha
    rw [mem_TN_cc_iff] at ha
    apply hM_cc
    intro n
    let q : MaxSpec (TN K d) := ⟨Ideal.comap ι n.val, comap_isMaximal p K hB ι n⟩
    change evalNorm K B n (ι a.1) < 1
    rw [evalNorm_comp p K hB ι n q rfl]
    exact (evalNorm_le_gnorm p K d q a.1).trans_lt ha
  have hred_surj : Function.Surjective (redTateHom p K d) := redTateHom_surjective p K d
  have hcomap_map_N0 : Ideal.comap (redTateHom p K d) (Ideal.map (redTateHom p K d) N0) = N0 := by
    rw [Ideal.comap_map_of_surjective _ hred_surj, ← RingHom.ker_eq_comap_bot, ker_redTateHom,
      sup_eq_left.mpr hTNcc_le]
  let Mbar : Ideal (MvPolynomial (Fin d) (ResField K)) := Ideal.map (redTateHom p K d) N0
  have hMbar_max : Mbar.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => ?_, fun J y hle hy_not hy_in => ?_⟩
    · have h1' : (1 : TNc) ∈ Ideal.comap (redTateHom p K d) Mbar := by
        change redTateHom p K d 1 ∈ Mbar; rw [map_one]; exact h1
      rw [hcomap_map_N0] at h1'
      exact (Ideal.isMaximal_iff.mp hN0_max).1 h1'
    · obtain ⟨x, rfl⟩ := hred_surj y
      have hx_not : x ∉ N0 := fun hx => hy_not (Ideal.mem_map_of_mem _ hx)
      have hcomap_le : N0 ≤ Ideal.comap (redTateHom p K d) J := by
        rw [← hcomap_map_N0]; exact Ideal.comap_mono hle
      have h1' : (1 : TNc) ∈ Ideal.comap (redTateHom p K d) J :=
        (Ideal.isMaximal_iff.mp hN0_max).2 _ x hcomap_le hx_not hy_in
      simpa using h1'
  have : (mK K).IsMaximal := mK_isMaximal K
  let _ : Field (ResField K) := Ideal.Quotient.field (mK K)
  have : (mKbar p K).IsMaximal := mKbar_isMaximal p K
  let _ : Field (ResBar p K) := Ideal.Quotient.field (mKbar p K)
  have : IsAlgClosed (ResBar p K) := isAlgClosed_resBar p K
  have : Mbar.IsMaximal := hMbar_max
  let L := MvPolynomial (Fin d) (ResField K) ⧸ Mbar
  let _ : Field L := Ideal.Quotient.field Mbar
  have hftL : Algebra.FiniteType (ResField K) L :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (ResField K) Mbar)
      Ideal.Quotient.mk_surjective
  have hfinL : Module.Finite (ResField K) L :=
    finite_of_finite_type_of_isJacobsonRing (ResField K) L
  have : Algebra.IsAlgebraic (ResField K) L := Algebra.IsAlgebraic.of_finite (ResField K) L
  let _ : Algebra (ResField K) (ResBar p K) := (resToResBar p K).toAlgebra
  obtain ⟨φL⟩ := exists_algHom_lift_of_isAlgClosed (k := ResField K) (F := L) (E := ResBar p K)
  let ξ : Fin d → ResBar p K := fun i => φL (Ideal.Quotient.mk Mbar (MvPolynomial.X i))
  have hlift_ξ : ∀ i : Fin d, ∃ c : OKbar p K, Ideal.Quotient.mk (mKbar p K) c = ξ i :=
    fun i => Ideal.Quotient.mk_surjective (ξ i)
  choose α hα using hlift_ξ
  let q_max : MaxSpec (TN K d) :=
    ⟨RingHom.ker (evTate p K α).toRingHom, ker_evTate_isMaximal p K α⟩
  have : q_max.val.IsPrime := q_max.property.isPrime
  let q0 : Ideal TNc := Ideal.comap TNc.subtype q_max.val
  have hq0_prime : q0.IsPrime := Ideal.comap_isPrime TNc.subtype q_max.val
  have hq0_le_N0 : q0 ≤ N0 := by
    intro a ha
    have ha_ev : evTate p K α a.1 = 0 := ha
    have hred_zero : MvPolynomial.eval₂ (resToResBar p K) ξ (redTateHom p K d a) = 0 := by
      have ha_le : gnorm a.1 ≤ 1 := (mem_TN_circ_iff p K d a.1).mp a.2
      have h1 := red_evTate p K α ha_le
      have h2 : (⟨evTate p K α a.1, evTate_mem_OKbar p K α ha_le⟩ : OKbar p K) = 0 :=
        Subtype.ext ha_ev
      rw [h2, map_zero] at h1
      change MvPolynomial.eval₂ (resToResBar p K) (fun i => ξ i) (redTatePoly K a.1 ha_le) = 0
      simpa only [hα] using h1.symm
    have hφL_eq : ∀ q : MvPolynomial (Fin d) (ResField K),
        φL (Ideal.Quotient.mk Mbar q) = MvPolynomial.eval₂ (resToResBar p K) ξ q := by
      have hhom : φL.toRingHom.comp (Ideal.Quotient.mk Mbar) =
          MvPolynomial.eval₂Hom (resToResBar p K) ξ := by
        apply MvPolynomial.ringHom_ext
        · intro r
          rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
          exact φL.commutes r
        · intro i
          rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
          rfl
      intro q
      exact RingHom.congr_fun hhom q
    rw [← hφL_eq] at hred_zero
    have hmk0 : Ideal.Quotient.mk Mbar (redTateHom p K d a) = 0 :=
      φL.injective (hred_zero.trans (map_zero φL).symm)
    have hmem_Mbar : redTateHom p K d a ∈ Mbar := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    rw [← hcomap_map_N0]
    exact hmem_Mbar
  have : M.LiesOver N0 := ⟨rfl⟩
  have : N0.IsPrime := hN0_max.isPrime
  have : M.IsPrime := hM_max.isPrime
  obtain ⟨P, hPM, hP_prime, hP_over⟩ :=
    M.exists_ideal_le_liesOver_of_le (p := q0) (q := N0) hq0_le_N0
  have hP_comap : Ideal.comap ι_circ P = q0 := hP_over.over.symm
  have hpi_B_mem : algebraMap K B (piK p K) ∈ Bc := fun n => by
    rw [evalNorm_C]; exact (norm_piK_lt_one p K).le
  let piB : Bc := ⟨algebraMap K B (piK p K), hpi_B_mem⟩
  have hpi_TN_mem : algebraMap K (TN K d) (piK p K) ∈ TNc := by
    rw [mem_TN_circ_iff, gnorm_C]; exact (norm_piK_lt_one p K).le
  let piTN : TNc := ⟨algebraMap K (TN K d) (piK p K), hpi_TN_mem⟩
  have hpi_not_P : piB ∉ P := by
    intro hmem
    have h1 : ι_circ piTN = piB := Subtype.ext (ι.commutes (piK p K))
    have h2 : piTN ∈ q0 := by rw [← hP_comap]; change ι_circ piTN ∈ P; rw [h1]; exact hmem
    have h3 : evTate p K α (algebraMap K (TN K d) (piK p K)) = 0 := h2
    rw [AlgHom.commutes] at h3
    have h4 : piK p K = 0 := (algebraMap K (AlgebraicClosure K)).injective
      (h3.trans (map_zero _).symm)
    have := norm_piK_pos p K
    rw [h4, norm_zero] at this
    linarith
  have hscale_B : ∀ b : B, ∃ k : ℕ, algebraMap K B ((piK p K) ^ k) * b ∈ Bc := by
    intro b
    obtain ⟨n0, hn0⟩ := exists_max_evalNorm_affinoid p K hB b
    obtain ⟨k, hk⟩ := exists_piK_pow_mul_le_one p K (evalNorm K B n0 b)
    refine ⟨k, fun n => ?_⟩
    rw [evalNorm_mul p K hB, evalNorm_C, norm_pow]
    exact (mul_le_mul_of_nonneg_left (hn0 n) (pow_nonneg (norm_nonneg _) _)).trans hk
  let m_ideal : Ideal B :=
    { carrier := { b : B | ∃ (k : ℕ) (h : algebraMap K B ((piK p K) ^ k) * b ∈ Bc),
        (⟨algebraMap K B ((piK p K) ^ k) * b, h⟩ : Bc) ∈ P }
      zero_mem' := ⟨0, by simp [Bc.zero_mem], by
        convert P.zero_mem using 1; apply Subtype.ext; simp⟩
      add_mem' := fun {a b} ⟨k1, h1, hp1⟩ ⟨k2, h2, hp2⟩ => by
        let k := max k1 k2
        have hka : (piB ^ (k - k1) * ⟨algebraMap K B ((piK p K) ^ k1) * a, h1⟩).1 =
            algebraMap K B ((piK p K) ^ k) * a := by
          change (algebraMap K B (piK p K)) ^ (k - k1) *
            (algebraMap K B ((piK p K) ^ k1) * a) = _
          rw [← map_pow, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel (le_max_left k1 k2)]
        have hkb : (piB ^ (k - k2) * ⟨algebraMap K B ((piK p K) ^ k2) * b, h2⟩).1 =
            algebraMap K B ((piK p K) ^ k) * b := by
          change (algebraMap K B (piK p K)) ^ (k - k2) *
            (algebraMap K B ((piK p K) ^ k2) * b) = _
          rw [← map_pow, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel (le_max_right k1 k2)]
        let s : Bc := piB ^ (k - k1) * ⟨algebraMap K B ((piK p K) ^ k1) * a, h1⟩ +
          piB ^ (k - k2) * ⟨algebraMap K B ((piK p K) ^ k2) * b, h2⟩
        have hs_eq : s.1 = algebraMap K B ((piK p K) ^ k) * (a + b) := by
          change _ + _ = _; rw [hka, hkb, mul_add]
        refine ⟨k, hs_eq ▸ s.2, ?_⟩
        have hmem_s : s ∈ P := P.add_mem (P.mul_mem_left _ hp1) (P.mul_mem_left _ hp2)
        convert hmem_s using 1
        exact Subtype.ext hs_eq.symm
      smul_mem' := fun r {b} ⟨k, hk, hpk⟩ => by
        obtain ⟨k0, hk0⟩ := hscale_B r
        let s : Bc := ⟨algebraMap K B ((piK p K) ^ k0) * r, hk0⟩ *
          ⟨algebraMap K B ((piK p K) ^ k) * b, hk⟩
        have hs_eq : s.1 = algebraMap K B ((piK p K) ^ (k0 + k)) * (r * b) := by
          change (algebraMap K B ((piK p K) ^ k0) * r) *
            (algebraMap K B ((piK p K) ^ k) * b) = _
          rw [pow_add, map_mul]; ring
        refine ⟨k0 + k, hs_eq ▸ s.2, ?_⟩
        have hmem_s : s ∈ P := P.mul_mem_left _ hpk
        convert hmem_s using 1
        exact Subtype.ext hs_eq.symm }
  have hm_prime : m_ideal.IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : B) ∈ m_ideal := by rw [htop]; trivial
      obtain ⟨k, hk, hpk⟩ := h1
      have hpow : (⟨algebraMap K B ((piK p K) ^ k) * 1, hk⟩ : Bc) = piB ^ k := by
        apply Subtype.ext; simp [piB]
      rw [hpow] at hpk
      exact hpi_not_P (hP_prime.mem_of_pow_mem k hpk)
    · intro a b hab
      obtain ⟨k, hk, hpk⟩ := hab
      obtain ⟨k1, hk1⟩ := hscale_B a
      obtain ⟨k2, hk2⟩ := hscale_B b
      let xa : Bc := ⟨algebraMap K B ((piK p K) ^ k1) * a, hk1⟩
      let xb : Bc := ⟨algebraMap K B ((piK p K) ^ k2) * b, hk2⟩
      have heq : piB ^ k * (xa * xb) =
          piB ^ (k1 + k2) * ⟨algebraMap K B ((piK p K) ^ k) * (a * b), hk⟩ := by
        apply Subtype.ext
        change (algebraMap K B (piK p K)) ^ k *
            ((algebraMap K B ((piK p K) ^ k1) * a) * (algebraMap K B ((piK p K) ^ k2) * b)) =
          (algebraMap K B (piK p K)) ^ (k1 + k2) * (algebraMap K B ((piK p K) ^ k) * (a * b))
        simp only [← map_pow, pow_add]; ring
      have hprod_mem : piB ^ k * (xa * xb) ∈ P := by
        rw [heq]; exact P.mul_mem_left _ hpk
      rcases hP_prime.mem_or_mem hprod_mem with hpi_mem | hab_mem
      · exact False.elim (hpi_not_P (hP_prime.mem_of_pow_mem k hpi_mem))
      · rcases hP_prime.mem_or_mem hab_mem with ha | hb
        · exact Or.inl ⟨k1, hk1, ha⟩
        · exact Or.inr ⟨k2, hk2, hb⟩
  have hm_comap_Bc : Ideal.comap Bc.subtype m_ideal = P := by
    ext x
    constructor
    · intro hx_in
      obtain ⟨k, hk, hpk⟩ := hx_in
      have heq : (⟨algebraMap K B ((piK p K) ^ k) * Bc.subtype x, hk⟩ : Bc) = piB ^ k * x := by
        apply Subtype.ext; change _ = (algebraMap K B (piK p K)) ^ k * x.1; rw [← map_pow]; rfl
      rw [heq] at hpk
      rcases hP_prime.mem_or_mem hpk with hpi | hx
      · exact False.elim (hpi_not_P (hP_prime.mem_of_pow_mem k hpi))
      · exact hx
    · intro hx
      refine ⟨0, by simp [x.2], ?_⟩
      convert hx using 1; apply Subtype.ext; simp
  have hm_comap_ι : Ideal.comap ι.toRingHom m_ideal = q_max.val := by
    ext a
    obtain ⟨k0, hk0⟩ := exists_piK_pow_mul_le_one p K (gnorm a)
    have ha_mem : algebraMap K (TN K d) ((piK p K) ^ k0) * a ∈ TNc := by
      rw [mem_TN_circ_iff, gnorm_mul, gnorm_C, norm_pow]; exact hk0
    let a' : TNc := ⟨algebraMap K (TN K d) ((piK p K) ^ k0) * a, ha_mem⟩
    have hι_a' : (ι_circ a').1 = algebraMap K B ((piK p K) ^ k0) * ι a := by
      change ι (algebraMap K (TN K d) ((piK p K) ^ k0) * a) = _
      rw [map_mul, ι.commutes]
    constructor
    · intro ha_in
      have hmul_in : ι_circ a' ∈ Ideal.comap Bc.subtype m_ideal := by
        change (ι_circ a').1 ∈ m_ideal
        rw [hι_a']
        exact m_ideal.mul_mem_left _ ha_in
      rw [hm_comap_Bc] at hmul_in
      have ha'_q0 : a' ∈ q0 := by rw [← hP_comap]; exact hmul_in
      have hmul_q : algebraMap K (TN K d) ((piK p K) ^ k0) * a ∈ q_max.val := ha'_q0
      have hpi0 : (piK p K) ^ k0 ≠ 0 :=
        pow_ne_zero k0 (norm_ne_zero_iff.mp (norm_piK_pos p K).ne')
      have ha_eq : a = algebraMap K (TN K d) ((piK p K) ^ k0)⁻¹ *
          (algebraMap K (TN K d) ((piK p K) ^ k0) * a) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hpi0, map_one, one_mul]
      rw [ha_eq]
      exact q_max.val.mul_mem_left _ hmul_q
    · intro ha_q
      have ha'_q0 : a' ∈ q0 := q_max.val.mul_mem_left _ ha_q
      have hιa'_P : ι_circ a' ∈ P := by rw [← hP_comap] at ha'_q0; exact ha'_q0
      exact ⟨k0, hι_a' ▸ (ι_circ a').2, by convert hιa'_P using 1; exact Subtype.ext hι_a'.symm⟩
  have hm_max : m_ideal.IsMaximal := by
    let _ : Algebra (TN K d) B := ι.toRingHom.toAlgebra
    have : Algebra.IsIntegral (TN K d) B := ⟨RingHom.IsIntegral.of_finite hι_fin⟩
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := TN K d) m_ideal
      (by change (Ideal.comap ι.toRingHom m_ideal).IsMaximal; rw [hm_comap_ι]; exact q_max.property)
  let m : MaxSpec B := ⟨m_ideal, hm_max⟩
  let Mm : Ideal Bc :=
    { carrier := { x : Bc | evalNorm K B m x.1 < 1 }
      add_mem' := fun {a b} ha hb => (evalNorm_add_le_max p K hB m a.1 b.1).trans_lt (max_lt ha hb)
      zero_mem' := by change evalNorm K B m 0 < 1; rw [evalNorm_zero]; exact zero_lt_one
      smul_mem' := fun r {b} hb => by
        change evalNorm K B m (r.1 * b.1) < 1
        rw [evalNorm_mul p K hB]
        exact (mul_le_of_le_one_left (evalNorm_nonneg _ _) (r.2 m)).trans_lt hb }
  have hMm_ne_top : Mm ≠ ⊤ := by
    intro htop
    have h1 : (1 : Bc) ∈ Mm := by rw [htop]; trivial
    change evalNorm K B m 1 < 1 at h1
    rw [evalNorm_one] at h1
    linarith
  have hM_le_Mm : M ≤ Mm := by
    intro x hx
    by_contra hx_not
    have hx_eq1 : evalNorm K B m x.1 = 1 := le_antisymm (x.2 m) (not_lt.mp hx_not)
    have : m.val.IsMaximal := m.property
    let _ : Field (B ⧸ m.val) := Ideal.Quotient.field m.val
    have hfinF : FiniteDimensional K (B ⧸ m.val) := finiteDimensional_quotient_maximal p K hB m
    have : Algebra.IsAlgebraic K (B ⧸ m.val) := Algebra.IsAlgebraic.of_finite K (B ⧸ m.val)
    let Q : Polynomial K := minpoly K (Ideal.Quotient.mk m.val x.1)
    have hint_x : IsIntegral K (Ideal.Quotient.mk m.val x.1) := Algebra.IsIntegral.isIntegral _
    have hQm : Q.Monic := minpoly.monic hint_x
    have hQpos : 0 < Q.natDegree := minpoly.natDegree_pos hint_x
    have hQ_le1 : ∀ j, ‖Q.coeff j‖ ≤ 1 := by
      have hspec : spectralValue Q ≤ 1 := by
        change evalNorm K B m x.1 ≤ 1; exact x.2 m
      exact (spectralValue_le_one_iff hQm).mp hspec
    have hQ0_norm : ‖Q.coeff 0‖ = 1 := by
      have h1 : spectralNorm K (B ⧸ m.val) (Ideal.Quotient.mk m.val x.1) =
          ‖Q.coeff 0‖ ^ (1 / (Q.natDegree : ℝ)) :=
        spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := K) (L := B ⧸ m.val)
          (Ideal.Quotient.mk m.val x.1)
      have h2 : (1 : ℝ) = ‖Q.coeff 0‖ ^ (1 / (Q.natDegree : ℝ)) := by
        rw [← h1]; exact hx_eq1.symm
      have hd_pos : (0 : ℝ) < (Q.natDegree : ℝ) := Nat.cast_pos.mpr hQpos
      calc ‖Q.coeff 0‖ = (‖Q.coeff 0‖ ^ (1 / (Q.natDegree : ℝ))) ^ (Q.natDegree : ℝ) := by
            rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
        _ = (1 : ℝ) ^ (Q.natDegree : ℝ) := by rw [← h2]
        _ = 1 := Real.one_rpow _
    have hQ0_ne : Q.coeff 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hQ0_norm]; exact one_ne_zero)
    let cK : ∀ j : ℕ, Bc := fun j =>
      ⟨algebraMap K B (Q.coeff j), fun n => by rw [evalNorm_C]; exact hQ_le1 j⟩
    let R_bc : Bc := ∑ j ∈ Finset.range Q.natDegree, cK (j + 1) * x ^ j
    let Qx_bc : Bc := cK 0 + x * R_bc
    have hQx_eq : Qx_bc.1 = Polynomial.aeval x.1 Q := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ']
      change algebraMap K B (Q.coeff 0) +
        x.1 * (∑ j ∈ Finset.range Q.natDegree, cK (j + 1) * x ^ j).1 = _
      rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        change x.1 * (algebraMap K B (Q.coeff (j + 1)) * x.1 ^ j) = _
        rw [Algebra.smul_def, pow_succ']; ring
      · simp [Algebra.smul_def]
    have hQx_mem_m : Qx_bc.1 ∈ m.val := by
      rw [hQx_eq, ← Ideal.Quotient.eq_zero_iff_mem]
      change (Ideal.Quotient.mkₐ K m.val) (Polynomial.aeval x.1 Q) = 0
      rw [← Polynomial.aeval_algHom_apply]
      exact minpoly.aeval K (Ideal.Quotient.mk m.val x.1)
    have hQx_mem_P : Qx_bc ∈ P := by rw [← hm_comap_Bc]; exact hQx_mem_m
    have hQx_mem_M : Qx_bc ∈ M := hPM hQx_mem_P
    have hc0_mem_M : cK 0 ∈ M := by
      have : cK 0 = Qx_bc - x * R_bc := by dsimp only [Qx_bc]; ring
      rw [this]
      exact M.sub_mem hQx_mem_M (M.mul_mem_right R_bc hx)
    let c0_inv : Bc :=
      ⟨algebraMap K B (Q.coeff 0)⁻¹, fun n => by rw [evalNorm_C, norm_inv, hQ0_norm, inv_one]⟩
    have h1_mem_M : (1 : Bc) ∈ M := by
      have h1 : (1 : Bc) = c0_inv * cK 0 := by
        apply Subtype.ext
        change (1 : B) = algebraMap K B (Q.coeff 0)⁻¹ * algebraMap K B (Q.coeff 0)
        rw [← map_mul, inv_mul_cancel₀ hQ0_ne, map_one]
      rw [h1]
      exact M.mul_mem_left c0_inv hc0_mem_M
    exact hM_max.ne_top ((Ideal.eq_top_iff_one M).mpr h1_mem_M)
  have hM_eq_Mm : M = Mm := hM_max.eq_of_le hMm_ne_top hM_le_Mm
  refine ⟨m, fun x => ?_⟩
  rw [hM_eq_Mm]
  rfl

end PowerBoundedAndGoingDown

section MainTheoremProof

def D1 (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (m : ℕ) :
    Set (MaxSpec (TN K 2)) :=
  { x | ∀ i : Fin 1, evalNorm K (TN K 2) x (![(tateVar K 2 0) ^ (m + 1)] i) ≤
      evalNorm K (TN K 2) x (algebraMap K (TN K 2) (piK p K)) }

def D2 (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (m : ℕ) :
    Set (MaxSpec (TN K 2)) :=
  { x | ∀ i : Fin 2,
      evalNorm K (TN K 2) x (![algebraMap K (TN K 2) (piK p K), (tateVar K 2 0) ^ (m + 1)] i) ≤
      evalNorm K (TN K 2) x (tateVar K 2 1) }

lemma mem_D1_iff (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (m : ℕ) (x : MaxSpec (TN K 2)) :
    x ∈ D1 p K m ↔ (evalNorm K (TN K 2) x (tateVar K 2 0)) ^ (m + 1) ≤ ‖piK p K‖ := by
  simp only [D1, Set.mem_ofPred_eq, Fin.forall_fin_one, Matrix.cons_val_zero,
    evalNorm_pow p K (isAffinoidAlgebra_TN K 2), evalNorm_C]

lemma mem_D2_iff (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (m : ℕ) (x : MaxSpec (TN K 2)) :
    x ∈ D2 p K m ↔
      ‖piK p K‖ ≤ evalNorm K (TN K 2) x (tateVar K 2 1) ∧
      (evalNorm K (TN K 2) x (tateVar K 2 0)) ^ (m + 1) ≤
        evalNorm K (TN K 2) x (tateVar K 2 1) := by
  simp only [D2, Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    evalNorm_pow p K (isAffinoidAlgebra_TN K 2), evalNorm_C]

lemma isAffinoidSubdomain_D1 (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (m : ℕ) :
    IsAffinoidSubdomain K (TN K 2) (D1 p K m) :=
  isAffinoidSubdomain_rational p K (isAffinoidAlgebra_TN K 2)
    (algebraMap K (TN K 2) (piK p K)) ![(tateVar K 2 0) ^ (m + 1)]
    ⟨piK p K, norm_ne_zero_iff.mp (norm_piK_pos p K).ne', Ideal.subset_span (Set.mem_insert _ _)⟩

lemma isAffinoidSubdomain_D2 (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (m : ℕ) :
    IsAffinoidSubdomain K (TN K 2) (D2 p K m) :=
  isAffinoidSubdomain_rational p K (isAffinoidAlgebra_TN K 2)
    (tateVar K 2 1) ![algebraMap K (TN K 2) (piK p K), (tateVar K 2 0) ^ (m + 1)]
    ⟨piK p K, norm_ne_zero_iff.mp (norm_piK_pos p K).ne',
      Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)⟩

lemma exists_exponent_domain (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {B : Type} [CommRing B] [Algebra K B] [IsDomain B] (hB : IsAffinoidAlgebra K B)
    (f1 f2 : B_circ p K hB)
    (hcov : ∀ n : MaxSpec B, evalNorm K B n f1.1 < 1 ∨ evalNorm K B n f2.1 = 1) :
    ∃ m : ℕ, ∀ n : MaxSpec B,
      (evalNorm K B n f1.1) ^ (m + 1) ≤ max ‖piK p K‖ (evalNorm K B n f2.1) := by
  have : CompleteSpace K := completeSpace_of_padic p K
  rcases hB with ⟨r, πB, hπB⟩
  have hB : IsAffinoidAlgebra K B := ⟨r, πB, hπB⟩
  obtain ⟨d, β, _, hι_inj, hι_fin⟩ := noether_normalization p K r πB hπB
  let ι : TN K d →ₐ[K] B := πB.comp β
  let TNc := B_circ p K (isAffinoidAlgebra_TN K d)
  let Bc := B_circ p K hB
  let RedB := Bc ⧸ B_cc p K hB
  have hι_mem : ∀ a : TNc, ι a.1 ∈ Bc := fun a n => by
    let q : MaxSpec (TN K d) := ⟨Ideal.comap ι n.val, comap_isMaximal p K hB ι n⟩
    rw [evalNorm_comp p K hB ι n q rfl]; exact a.2 q
  let ι_circ : TNc →+* Bc :=
    { toFun := fun a => ⟨ι a.1, hι_mem a⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun a b => Subtype.ext (map_mul ι a.1 b.1)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b => Subtype.ext (map_add ι a.1 b.1) }
  have hι_circ_int : ι_circ.IsIntegral := by
    intro b
    let _ : Algebra (TN K d) B := ι.toRingHom.toAlgebra
    obtain ⟨_, _, _, _, _, hmin_le1⟩ := maxModulus_domain p K hB ι hι_inj hι_fin b.1
    have hint_alg : Algebra.IsIntegral (TN K d) B := ⟨RingHom.IsIntegral.of_finite hι_fin⟩
    have hint_b : IsIntegral (TN K d) b.1 := Algebra.IsIntegral.isIntegral b.1
    let P := minpoly (TN K d) b.1
    have hP_le1 : ∀ j, gnorm (P.coeff j) ≤ 1 := hmin_le1 b.2
    let Q : Polynomial TNc := ∑ j ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial j (⟨P.coeff j, (mem_TN_circ_iff p K d _).mpr (hP_le1 j)⟩ : TNc)
    have hQ_coeff : ∀ j, (Q.coeff j).1 = P.coeff j := by
      intro j; dsimp only [Q]; rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial]
      by_cases hj : j < P.natDegree + 1
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; exfalso; exact h (Finset.mem_range.mpr hj)
      · rw [Finset.sum_eq_zero]
        · rw [Subring.coe_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        · intro i hi; have := Finset.mem_range.mp hi; simp [show i ≠ j by omega]
    have hQ_map : Q.map TNc.subtype = P := by
      apply Polynomial.ext; intro j; rw [Polynomial.coeff_map]; exact hQ_coeff j
    have hQm : Q.Monic := by
      have hdeg : Q.natDegree = P.natDegree := by
        refine le_antisymm ?_ (by rw [← hQ_map]; exact Polynomial.natDegree_map_le)
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro j hj; apply Subtype.ext
        rw [hQ_coeff j, Subring.coe_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hj]
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
      apply Subtype.ext; rw [hQ_coeff, Subring.coe_one]
      exact (minpoly.monic hint_b).leadingCoeff
    refine ⟨Q, hQm, ?_⟩
    apply Subtype.ext
    have h1 : (Polynomial.eval₂ ι_circ b Q).1 =
        Polynomial.eval₂ ι.toRingHom b.1 (Q.map TNc.subtype) := by
      rw [Polynomial.eval₂_map]; change (Bc.subtype) (Polynomial.eval₂ ι_circ b Q) = _
      rw [Polynomial.hom_eval₂]; rfl
    change (Polynomial.eval₂ ι_circ b Q).1 = 0
    rw [h1, hQ_map]; exact minpoly.aeval (TN K d) b.1
  have hTNcc_map : B_cc p K (isAffinoidAlgebra_TN K d) ≤
      RingHom.ker ((Ideal.Quotient.mk (B_cc p K hB)).comp ι_circ) := by
    intro a ha
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    rw [mem_TN_cc_iff] at ha
    intro n
    let q : MaxSpec (TN K d) := ⟨Ideal.comap ι n.val, comap_isMaximal p K hB ι n⟩
    change evalNorm K B n (ι a.1) < 1
    rw [evalNorm_comp p K hB ι n q rfl]
    exact (evalNorm_le_gnorm p K d q a.1).trans_lt ha
  have : (mK K).IsMaximal := mK_isMaximal K
  let _ : Field (ResField K) := Ideal.Quotient.field (mK K)
  have : IsJacobsonRing (MvPolynomial (Fin d) (ResField K)) := inferInstance
  let eTN : (TNc ⧸ B_cc p K (isAffinoidAlgebra_TN K d)) ≃+*
      MvPolynomial (Fin d) (ResField K) :=
    (Ideal.quotientEquivAlgOfEq ℤ (ker_redTateHom p K d).symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective (redTateHom_surjective p K d))
  have hJac_TN : IsJacobsonRing (TNc ⧸ B_cc p K (isAffinoidAlgebra_TN K d)) :=
    isJacobsonRing_of_surjective ⟨eTN.symm.toRingHom, eTN.symm.surjective⟩
  let ι_quot : (TNc ⧸ B_cc p K (isAffinoidAlgebra_TN K d)) →+* RedB :=
    Ideal.Quotient.lift (B_cc p K (isAffinoidAlgebra_TN K d))
      ((Ideal.Quotient.mk (B_cc p K hB)).comp ι_circ) hTNcc_map
  have hι_quot_int : ι_quot.IsIntegral := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨Q, hQm, hQb⟩ := hι_circ_int b
    refine ⟨Q.map (Ideal.Quotient.mk (B_cc p K (isAffinoidAlgebra_TN K d))), hQm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : ι_quot.comp (Ideal.Quotient.mk (B_cc p K (isAffinoidAlgebra_TN K d))) =
        (Ideal.Quotient.mk (B_cc p K hB)).comp ι_circ := by
      apply RingHom.ext; intro a; rfl
    rw [hcomp, ← Polynomial.hom_eval₂, hQb, map_zero]
  have : IsJacobsonRing RedB := isJacobsonRing_of_isIntegral' ι_quot hι_quot_int
  let f1bar : RedB := Ideal.Quotient.mk (B_cc p K hB) f1
  let f2bar : RedB := Ideal.Quotient.mk (B_cc p K hB) f2
  have hf1_rad : f1bar ∈ (Ideal.span {f2bar}).radical := by
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
    rintro Mbar ⟨hf2_le, hMbar_max⟩
    let M : Ideal Bc := Ideal.comap (Ideal.Quotient.mk (B_cc p K hB)) Mbar
    have hM_max : M.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have hM_cc : B_cc p K hB ≤ M := fun x hx => by
      change Ideal.Quotient.mk (B_cc p K hB) x ∈ Mbar
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Mbar.zero_mem
    obtain ⟨m, hm⟩ := exists_maxSpec_of_maximal_circ p K hB M hM_max hM_cc
    have hf2_in_M : f2 ∈ M := hf2_le (Ideal.subset_span rfl)
    have hf2_lt1 : evalNorm K B m f2.1 < 1 := (hm f2).mp hf2_in_M
    rcases hcov m with hf1_lt1 | hf2_eq1
    · exact (hm f1).mpr hf1_lt1
    · linarith
  obtain ⟨k0, hk0⟩ := hf1_rad
  have hk_mem : f1bar ^ (k0 + 1) ∈ Ideal.span {f2bar} := by
    rw [pow_succ']; exact (Ideal.span {f2bar}).mul_mem_left f1bar hk0
  rw [Ideal.mem_span_singleton] at hk_mem
  obtain ⟨gbar, hgbar⟩ := hk_mem
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective gbar
  have hdiff_cc : f1 ^ (k0 + 1) - g * f2 ∈ B_cc p K hB := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_mul]
    rw [mul_comm] at hgbar
    exact sub_eq_zero.mpr hgbar
  let h : Bc := f1 ^ (k0 + 1) - g * f2
  obtain ⟨n0, hn0⟩ := exists_max_evalNorm_affinoid p K hB h.1
  have hn0_lt1 : evalNorm K B n0 h.1 < 1 := hdiff_cc n0
  have hpi_pos : 0 < ‖piK p K‖ := norm_piK_pos p K
  obtain ⟨r0, hr0⟩ : ∃ r0 : ℕ, (evalNorm K B n0 h.1) ^ (r0 + 1) ≤ ‖piK p K‖ := by
    have htend : Filter.Tendsto (fun t : ℕ => (evalNorm K B n0 h.1) ^ t) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (evalNorm_nonneg _ _) hn0_lt1
    obtain ⟨t, ht⟩ := (Metric.tendsto_atTop.mp htend) ‖piK p K‖ hpi_pos
    refine ⟨t, ?_⟩
    have h1 := ht (t + 1) (Nat.le_succ t)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (evalNorm_nonneg _ _) _)] at h1
    exact h1.le
  let exp := (k0 + 1) * (r0 + 1)
  have hexp_pos : 0 < exp := Nat.mul_pos (Nat.succ_pos k0) (Nat.succ_pos r0)
  refine ⟨exp - 1, fun n => ?_⟩
  rw [Nat.sub_add_cancel hexp_pos]
  have hf1_k : (evalNorm K B n f1.1) ^ (k0 + 1) ≤
      max (evalNorm K B n f2.1) (evalNorm K B n0 h.1) := by
    have heq : f1.1 ^ (k0 + 1) = g.1 * f2.1 + h.1 := by
      have : f1 ^ (k0 + 1) = g * f2 + h := by dsimp only [h]; ring
      exact congr_arg Subtype.val this
    rw [← evalNorm_pow p K hB, heq]
    refine (evalNorm_add_le_max p K hB n _ _).trans (max_le_max ?_ (hn0 n))
    rw [evalNorm_mul p K hB]
    exact mul_le_of_le_one_left (evalNorm_nonneg _ _) (g.2 n)
  have hmax_nonneg : 0 ≤ max (evalNorm K B n f2.1) (evalNorm K B n0 h.1) :=
    le_trans (evalNorm_nonneg _ _) (le_max_left _ _)
  calc (evalNorm K B n f1.1) ^ exp
      = ((evalNorm K B n f1.1) ^ (k0 + 1)) ^ (r0 + 1) := by rw [← pow_mul]
    _ ≤ (max (evalNorm K B n f2.1) (evalNorm K B n0 h.1)) ^ (r0 + 1) :=
        pow_le_pow_left₀ (pow_nonneg (evalNorm_nonneg _ _) _) hf1_k (r0 + 1)
    _ ≤ max ‖piK p K‖ (evalNorm K B n f2.1) := by
        rcases le_total (evalNorm K B n f2.1) (evalNorm K B n0 h.1) with hle | hle
        · rw [max_eq_right hle]
          exact hr0.trans (le_max_left _ _)
        · rw [max_eq_left hle]
          have hpow_le : (evalNorm K B n f2.1) ^ (r0 + 1) ≤ evalNorm K B n f2.1 := by
            rw [pow_succ']
            exact mul_le_of_le_one_right (evalNorm_nonneg _ _)
              (pow_le_one₀ (evalNorm_nonneg _ _) (f2.2 n))
          exact hpow_le.trans (le_max_right _ _)

lemma part1_admissibleOpen (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    IsAdmissibleOpen K (TN K 2) (setU K ∪ setV K) := by
  let 𝒰 : Set (Set (MaxSpec (TN K 2))) := Set.range (D1 p K) ∪ Set.range (D2 p K)
  refine ⟨𝒰, ?_, ?_, ?_⟩
  · rintro W (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact isAffinoidSubdomain_D1 p K m
    · exact isAffinoidSubdomain_D2 p K m
  · ext x
    simp only [Set.mem_sUnion, 𝒰, Set.mem_union, Set.mem_range]
    constructor
    · rintro ⟨W, ⟨m, rfl⟩ | ⟨m, rfl⟩, hx⟩
      · rw [mem_D1_iff] at hx
        left
        change evalNorm K (TN K 2) x (tateVar K 2 0) < 1
        by_contra hge
        push Not at hge
        have h1 : (1 : ℝ) ≤ (evalNorm K (TN K 2) x (tateVar K 2 0)) ^ (m + 1) :=
          one_le_pow₀ hge
        linarith [norm_piK_lt_one p K]
      · rw [mem_D2_iff] at hx
        by_cases hlt : evalNorm K (TN K 2) x (tateVar K 2 0) < 1
        · exact Or.inl hlt
        · right
          have h1 : evalNorm K (TN K 2) x (tateVar K 2 0) = 1 :=
            le_antisymm (evalNorm_tateVar_le_one p K 2 x 0) (not_lt.mp hlt)
          rw [h1, one_pow] at hx
          exact le_antisymm (evalNorm_tateVar_le_one p K 2 x 1) hx.2
    · rintro (hxU | hxV)
      · have htend : Filter.Tendsto
            (fun t : ℕ => (evalNorm K (TN K 2) x (tateVar K 2 0)) ^ t) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (evalNorm_nonneg _ _) hxU
        obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htend) ‖piK p K‖ (norm_piK_pos p K)
        refine ⟨D1 p K m, Or.inl ⟨m, rfl⟩, ?_⟩
        rw [mem_D1_iff]
        have h1 := hm (m + 1) (Nat.le_succ m)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (evalNorm_nonneg _ _) _)] at h1
        exact h1.le
      · refine ⟨D2 p K 0, Or.inr ⟨0, rfl⟩, ?_⟩
        rw [mem_D2_iff]
        change evalNorm K (TN K 2) x (tateVar K 2 1) = 1 at hxV
        rw [hxV, pow_one]
        exact ⟨(norm_piK_lt_one p K).le, evalNorm_tateVar_le_one p K 2 x 0⟩
  · intro B _ _ hB ψ hψ
    let f1 : B := ψ (tateVar K 2 0)
    let f2 : B := ψ (tateVar K 2 1)
    have hcovB : ∀ n : MaxSpec B, evalNorm K B n f1 < 1 ∨ evalNorm K B n f2 = 1 := by
      intro n
      have hn : n ∈ comapPreimage ψ (setU K ∪ setV K) := by rw [hψ]; trivial
      obtain ⟨x, hx, hcomap⟩ := hn
      rcases hx with hxU | hxV
      · left
        dsimp only [f1]
        rw [evalNorm_comp p K hB ψ n x hcomap]
        exact hxU
      · right
        dsimp only [f2]
        rw [evalNorm_comp p K hB ψ n x hcomap]
        exact hxV
    have hf1_le1 : ∀ n : MaxSpec B, evalNorm K B n f1 ≤ 1 := fun n => by
      let x : MaxSpec (TN K 2) := ⟨Ideal.comap ψ n.val, comap_isMaximal p K hB ψ n⟩
      dsimp only [f1]; rw [evalNorm_comp p K hB ψ n x rfl]
      exact evalNorm_tateVar_le_one p K 2 x 0
    have hf2_le1 : ∀ n : MaxSpec B, evalNorm K B n f2 ≤ 1 := fun n => by
      let x : MaxSpec (TN K 2) := ⟨Ideal.comap ψ n.val, comap_isMaximal p K hB ψ n⟩
      dsimp only [f2]; rw [evalNorm_comp p K hB ψ n x rfl]
      exact evalNorm_tateVar_le_one p K 2 x 1
    have hexists_m : ∃ m : ℕ, ∀ n : MaxSpec B,
        (evalNorm K B n f1) ^ (m + 1) ≤ max ‖piK p K‖ (evalNorm K B n f2) := by
      by_cases hnt : Nontrivial B
      · classical
        have : IsNoetherianRing B := isNoetherianRing_of_affinoid p K hB
        have hfin : (minimalPrimes B).Finite := minimalPrimes.finite_of_isNoetherianRing B
        rcases hB with ⟨r, πB, hπB⟩
        have hper_q : ∀ q ∈ minimalPrimes B, ∃ mq : ℕ, ∀ n : MaxSpec B, q ≤ n.val →
            (evalNorm K B n f1) ^ (mq + 1) ≤ max ‖piK p K‖ (evalNorm K B n f2) := by
          intro q hq
          have : q.IsPrime := hq.isPrime
          have : IsDomain (B ⧸ q) := Ideal.Quotient.isDomain q
          let πq : TN K r →ₐ[K] (B ⧸ q) := (Ideal.Quotient.mkₐ K q).comp πB
          have hBq : IsAffinoidAlgebra K (B ⧸ q) :=
            ⟨r, πq, Ideal.Quotient.mk_surjective.comp hπB⟩
          have hcomp_mk : ∀ (n' : MaxSpec (B ⧸ q)) (b : B),
              evalNorm K (B ⧸ q) n' (Ideal.Quotient.mk q b) =
                evalNorm K B ⟨Ideal.comap (Ideal.Quotient.mkₐ K q) n'.val,
                  comap_isMaximal p K hBq (Ideal.Quotient.mkₐ K q) n'⟩ b := fun n' b => by
            change evalNorm K (B ⧸ q) n' ((Ideal.Quotient.mkₐ K q) b) = _
            exact evalNorm_comp p K hBq (Ideal.Quotient.mkₐ K q) n' _ rfl b
          let f1q : B_circ p K hBq := ⟨Ideal.Quotient.mk q f1, fun n' => by
            rw [hcomp_mk]; exact hf1_le1 _⟩
          let f2q : B_circ p K hBq := ⟨Ideal.Quotient.mk q f2, fun n' => by
            rw [hcomp_mk]; exact hf2_le1 _⟩
          have hcov_q : ∀ n' : MaxSpec (B ⧸ q),
              evalNorm K (B ⧸ q) n' f1q.1 < 1 ∨ evalNorm K (B ⧸ q) n' f2q.1 = 1 := fun n' => by
            dsimp only [f1q, f2q]; rw [hcomp_mk, hcomp_mk]; exact hcovB _
          obtain ⟨mq, hmq⟩ := exists_exponent_domain p K hBq f1q f2q hcov_q
          refine ⟨mq, fun n hqn => ?_⟩
          have hker_mk : Ideal.comap (Ideal.Quotient.mk q) ⊥ = q := by
            ext x; simp [Ideal.Quotient.eq_zero_iff_mem]
          have hcomap_map : Ideal.comap (Ideal.Quotient.mk q)
              (Ideal.map (Ideal.Quotient.mk q) n.val) = n.val := by
            rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hker_mk,
              sup_eq_left.mpr hqn]
          have hn'_max : (Ideal.map (Ideal.Quotient.mk q) n.val).IsMaximal := by
            rw [Ideal.isMaximal_iff]
            refine ⟨fun h1 => ?_, fun J b hle hb_not hb_in => ?_⟩
            · have h1' : (1 : B) ∈ Ideal.comap (Ideal.Quotient.mk q)
                  (Ideal.map (Ideal.Quotient.mk q) n.val) := by
                rw [Ideal.mem_comap, map_one]; exact h1
              rw [hcomap_map] at h1'
              exact (Ideal.isMaximal_iff.mp n.property).1 h1'
            · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
              have ha_not : a ∉ n.val := fun ha => hb_not (Ideal.mem_map_of_mem _ ha)
              have hcomap_le : n.val ≤ Ideal.comap (Ideal.Quotient.mk q) J := by
                rw [← hcomap_map]; exact Ideal.comap_mono hle
              have h1' : (1 : B) ∈ Ideal.comap (Ideal.Quotient.mk q) J :=
                (Ideal.isMaximal_iff.mp n.property).2 _ a hcomap_le ha_not hb_in
              simpa using h1'
          let n' : MaxSpec (B ⧸ q) := ⟨Ideal.map (Ideal.Quotient.mk q) n.val, hn'_max⟩
          have h1 : evalNorm K (B ⧸ q) n' f1q.1 = evalNorm K B n f1 := by
            change evalNorm K (B ⧸ q) n' ((Ideal.Quotient.mkₐ K q) f1) = _
            exact evalNorm_comp p K hBq (Ideal.Quotient.mkₐ K q) n' n hcomap_map f1
          have h2 : evalNorm K (B ⧸ q) n' f2q.1 = evalNorm K B n f2 := by
            change evalNorm K (B ⧸ q) n' ((Ideal.Quotient.mkₐ K q) f2) = _
            exact evalNorm_comp p K hBq (Ideal.Quotient.mkₐ K q) n' n hcomap_map f2
          rw [← h1, ← h2]
          exact hmq n'
        choose mq hmq using fun q : hfin.toFinset => hper_q q.1 (hfin.mem_toFinset.mp q.2)
        let m : ℕ := hfin.toFinset.attach.sup mq
        refine ⟨m, fun n => ?_⟩
        have : n.val.IsPrime := n.property.isPrime
        obtain ⟨q, hq_min, hqn⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := n.val) bot_le
        let qs : hfin.toFinset := ⟨q, hfin.mem_toFinset.mpr hq_min⟩
        have hle_m : mq qs ≤ m := Finset.le_sup (f := mq) (Finset.mem_attach _ qs)
        have hpow_le : (evalNorm K B n f1) ^ (m + 1) ≤ (evalNorm K B n f1) ^ (mq qs + 1) := by
          have : m + 1 = (mq qs + 1) + (m - mq qs) := by omega
          rw [this, pow_add]
          exact mul_le_of_le_one_right (pow_nonneg (evalNorm_nonneg _ _) _)
            (pow_le_one₀ (evalNorm_nonneg _ _) (hf1_le1 n))
        exact hpow_le.trans (hmq qs n hqn)
      · refine ⟨0, fun n => ?_⟩
        have : Subsingleton B := not_nontrivial_iff_subsingleton.mp hnt
        exact False.elim (n.property.ne_top (Subsingleton.elim _ _))
    obtain ⟨m, hm⟩ := hexists_m
    let W1 : Set (MaxSpec B) := comapPreimage ψ (D1 p K m)
    let W2 : Set (MaxSpec B) := comapPreimage ψ (D2 p K m)
    have hW1_eq : W1 = { n : MaxSpec B | ∀ i : Fin 1,
        evalNorm K B n (![f1 ^ (m + 1)] i) ≤ evalNorm K B n (algebraMap K B (piK p K)) } := by
      ext n
      simp only [W1, comapPreimage, Set.mem_ofPred_eq, Fin.forall_fin_one, Matrix.cons_val_zero,
        evalNorm_pow p K hB, evalNorm_C]
      constructor
      · rintro ⟨x, hx, hcomap⟩
        rw [mem_D1_iff] at hx
        dsimp only [f1]
        rw [evalNorm_comp p K hB ψ n x hcomap]
        exact hx
      · intro hn
        let x : MaxSpec (TN K 2) := ⟨Ideal.comap ψ n.val, comap_isMaximal p K hB ψ n⟩
        refine ⟨x, ?_, rfl⟩
        rw [mem_D1_iff, ← evalNorm_comp p K hB ψ n x rfl]
        exact hn
    have hW2_eq : W2 = { n : MaxSpec B | ∀ i : Fin 2,
        evalNorm K B n (![algebraMap K B (piK p K), f1 ^ (m + 1)] i) ≤ evalNorm K B n f2 } := by
      ext n
      simp only [W2, comapPreimage, Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, evalNorm_pow p K hB, evalNorm_C]
      constructor
      · rintro ⟨x, hx, hcomap⟩
        rw [mem_D2_iff] at hx
        dsimp only [f1, f2]
        rw [evalNorm_comp p K hB ψ n x hcomap, evalNorm_comp p K hB ψ n x hcomap]
        exact hx
      · intro hn
        let x : MaxSpec (TN K 2) := ⟨Ideal.comap ψ n.val, comap_isMaximal p K hB ψ n⟩
        refine ⟨x, ?_, rfl⟩
        rw [mem_D2_iff, ← evalNorm_comp p K hB ψ n x rfl, ← evalNorm_comp p K hB ψ n x rfl]
        exact hn
    have hW1_sub : IsAffinoidSubdomain K B W1 := by
      rw [hW1_eq]
      exact isAffinoidSubdomain_rational p K hB (algebraMap K B (piK p K)) ![f1 ^ (m + 1)]
        ⟨piK p K, norm_ne_zero_iff.mp (norm_piK_pos p K).ne',
          Ideal.subset_span (Set.mem_insert _ _)⟩
    have hW2_sub : IsAffinoidSubdomain K B W2 := by
      rw [hW2_eq]
      exact isAffinoidSubdomain_rational p K hB f2 ![algebraMap K B (piK p K), f1 ^ (m + 1)]
        ⟨piK p K, norm_ne_zero_iff.mp (norm_piK_pos p K).ne',
          Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)⟩
    refine ⟨{W1, W2}, Set.toFinite _, ?_, ?_, ?_⟩
    · rintro W (rfl | rfl)
      · exact hW1_sub
      · exact hW2_sub
    · ext n
      simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      have hn := hm n
      by_cases hle : evalNorm K B n f2 ≤ ‖piK p K‖
      · refine ⟨W1, Or.inl rfl, ?_⟩
        rw [hW1_eq]
        simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, Matrix.cons_val_zero,
          evalNorm_pow p K hB, evalNorm_C]
        rwa [max_eq_left hle] at hn
      · push Not at hle
        refine ⟨W2, Or.inr rfl, ?_⟩
        rw [hW2_eq]
        simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, evalNorm_pow p K hB, evalNorm_C]
        rw [max_eq_right hle.le] at hn
        exact ⟨hle.le, hn⟩
    · rintro W (rfl | rfl)
      · exact ⟨W1, ⟨D1 p K m, Or.inl ⟨m, rfl⟩, rfl⟩, Set.Subset.rfl⟩
      · exact ⟨W2, ⟨D2 p K m, Or.inr ⟨m, rfl⟩, rfl⟩, Set.Subset.rfl⟩

lemma part2_not_admissibleCovering (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    ¬ IsAdmissibleCovering K (TN K 2) (setU K ∪ setV K) {setU K, setV K} := by
  have : CompleteSpace K := completeSpace_of_padic p K
  intro hcov
  let ψ0 : TN K 0 →ₐ[K] TN K 1 :=
    (Algebra.ofId K (TN K 1)).comp (tateZeroEquiv (K := K)).toAlgHom
  obtain ⟨δ, _, hδ_var⟩ := exists_tate_eval_ext p K (isAffinoidAlgebra_TN K 1) ψ0
    (fun _ : Fin 2 => tateVar K 1 0) (fun _ n => evalNorm_tateVar_le_one p K 1 n 0)
  have hδ0 : δ (tateVar K 2 0) = tateVar K 1 0 := hδ_var 0
  have hδ1 : δ (tateVar K 2 1) = tateVar K 1 0 := hδ_var 1
  have hδ_pre : comapPreimage δ (setU K ∪ setV K) = Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true, comapPreimage, Set.mem_ofPred_eq]
    let x : MaxSpec (TN K 2) :=
      ⟨Ideal.comap δ n.val, comap_isMaximal p K (isAffinoidAlgebra_TN K 1) δ n⟩
    refine ⟨x, ?_, rfl⟩
    by_cases hlt : evalNorm K (TN K 1) n (tateVar K 1 0) < 1
    · left
      change evalNorm K (TN K 2) x (tateVar K 2 0) < 1
      rw [← evalNorm_comp p K (isAffinoidAlgebra_TN K 1) δ n x rfl, hδ0]
      exact hlt
    · right
      change evalNorm K (TN K 2) x (tateVar K 2 1) = 1
      rw [← evalNorm_comp p K (isAffinoidAlgebra_TN K 1) δ n x rfl, hδ1]
      exact le_antisymm (evalNorm_tateVar_le_one p K 1 n 0) (not_lt.mp hlt)
  obtain ⟨𝒲, h𝒲_fin, h𝒲_sub, h𝒲_cov, h𝒲_ref⟩ :=
    hcov.2.2.2 (TN K 1) (isAffinoidAlgebra_TN K 1) δ hδ_pre
  have hbound_U : ∀ W ∈ 𝒲, W ⊆ comapPreimage δ (setU K) →
      ∃ R_W : ℝ, R_W < 1 ∧ ∀ n ∈ W, evalNorm K (TN K 1) n (tateVar K 1 0) ≤ R_W := by
    intro W hW_in hWU
    by_cases hW_emp : W = ∅
    · refine ⟨0, zero_lt_one, fun n hn => ?_⟩
      rw [hW_emp] at hn; exact False.elim hn
    · obtain ⟨n_any, hn_any⟩ := Set.nonempty_iff_ne_empty.mpr hW_emp
      obtain ⟨AW, _, _, hAW, ιW, hιW_pre, hιW_univ⟩ := h𝒲_sub W hW_in
      have hsurj_W : ∀ n ∈ W, ∃ n' : MaxSpec AW, Ideal.comap ιW n'.val = n.val := by
        intro n hn
        have : n.val.IsMaximal := n.property
        let F := TN K 1 ⧸ n.val
        let _ : Field F := Ideal.Quotient.field n.val
        have hF : IsAffinoidAlgebra K F :=
          ⟨1, Ideal.Quotient.mkₐ K n.val, Ideal.Quotient.mk_surjective⟩
        have hmk_pre : comapPreimage (Ideal.Quotient.mkₐ K n.val) W = Set.univ := by
          ext mF
          simp only [Set.mem_univ, iff_true, comapPreimage, Set.mem_ofPred_eq]
          have : mF.val.IsPrime := mF.property.isPrime
          have hmF_bot : mF.val = ⊥ := Ideal.eq_bot_of_prime mF.val
          refine ⟨n, hn, ?_⟩
          rw [hmF_bot]
          ext a
          change Ideal.Quotient.mk n.val a = 0 ↔ a ∈ n.val
          exact Ideal.Quotient.eq_zero_iff_mem
        obtain ⟨φ, hφ_comp, _⟩ := hιW_univ F hF (Ideal.Quotient.mkₐ K n.val) hmk_pre
        have hφ_surj : Function.Surjective φ := by
          intro y
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact ⟨ιW a, AlgHom.congr_fun hφ_comp a⟩
        let n'_ideal : Ideal AW := RingHom.ker φ.toRingHom
        have hn'_max : n'_ideal.IsMaximal := RingHom.ker_isMaximal_of_surjective φ.toRingHom hφ_surj
        refine ⟨⟨n'_ideal, hn'_max⟩, ?_⟩
        ext a
        change φ (ιW a) = 0 ↔ a ∈ n.val
        have h1 : φ (ιW a) = Ideal.Quotient.mk n.val a := AlgHom.congr_fun hφ_comp a
        rw [h1, Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨n_any', _⟩ := hsurj_W n_any hn_any
      have : Nontrivial AW := ⟨⟨0, 1, fun h => n_any'.property.ne_top
        ((Ideal.eq_top_iff_one _).mpr (h ▸ n_any'.val.zero_mem))⟩⟩
      obtain ⟨n0', hn0'⟩ := exists_max_evalNorm_affinoid p K hAW (ιW (tateVar K 1 0))
      have hn0_W : n0' ∈ comapPreimage ιW W := by rw [hιW_pre]; trivial
      obtain ⟨n0, hn0_in_W, hcomap0⟩ := hn0_W
      have hn0_U : n0 ∈ comapPreimage δ (setU K) := hWU hn0_in_W
      obtain ⟨x0, hx0U, hcomap_x0⟩ := hn0_U
      have hR_lt1 : evalNorm K AW n0' (ιW (tateVar K 1 0)) < 1 := by
        rw [evalNorm_comp p K hAW ιW n0' n0 hcomap0,
          ← hδ0, evalNorm_comp p K (isAffinoidAlgebra_TN K 1) δ n0 x0 hcomap_x0]
        exact hx0U
      refine ⟨evalNorm K AW n0' (ιW (tateVar K 1 0)), hR_lt1, fun n hn => ?_⟩
      obtain ⟨n', hn'⟩ := hsurj_W n hn
      rw [← evalNorm_comp p K hAW ιW n' n hn']
      exact hn0' n'
  classical
  let 𝒲_U : Set (Set (MaxSpec (TN K 1))) := { W ∈ 𝒲 | W ⊆ comapPreimage δ (setU K) }
  have h𝒲U_fin : 𝒲_U.Finite := h𝒲_fin.subset (fun _ h => h.1)
  choose R_W hRW_lt hRW_le using fun W : h𝒲U_fin.toFinset =>
    hbound_U W.1 (h𝒲U_fin.mem_toFinset.mp W.2).1 (h𝒲U_fin.mem_toFinset.mp W.2).2
  let R : ℝ := if hne : h𝒲U_fin.toFinset.attach.Nonempty then
    max (1 / 2) (h𝒲U_fin.toFinset.attach.sup' hne R_W) else 1 / 2
  have hR_lt1 : R < 1 := by
    dsimp only [R]
    split_ifs with hne
    · refine max_lt (by norm_num) ?_
      exact (Finset.sup'_lt_iff hne).mpr fun W _ => hRW_lt W
    · norm_num
  have hR_pos : 0 < R := by
    dsimp only [R]
    split_ifs
    · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    · norm_num
  have hR_bound : ∀ n : MaxSpec (TN K 1),
      evalNorm K (TN K 1) n (tateVar K 1 0) < 1 →
      evalNorm K (TN K 1) n (tateVar K 1 0) ≤ R := by
    intro n hn_lt1
    have hn_cov : n ∈ ⋃₀ 𝒲 := by rw [h𝒲_cov]; trivial
    obtain ⟨W, hW_in, hnW⟩ := Set.mem_sUnion.mp hn_cov
    obtain ⟨U', ⟨U, hU_mem, rfl⟩, hW_sub_U⟩ := h𝒲_ref W hW_in
    rcases hU_mem with rfl | rfl
    · let Ws : h𝒲U_fin.toFinset := ⟨W, h𝒲U_fin.mem_toFinset.mpr ⟨hW_in, hW_sub_U⟩⟩
      have hne : h𝒲U_fin.toFinset.attach.Nonempty := ⟨Ws, Finset.mem_attach _ Ws⟩
      have hle : R_W Ws ≤ R := by
        dsimp only [R]; rw [dif_pos hne]
        exact (Finset.le_sup' R_W (Finset.mem_attach _ Ws)).trans (le_max_right _ _)
      exact (hRW_le Ws n hnW).trans hle
    · have hnV : n ∈ comapPreimage δ (setV K) := hW_sub_U hnW
      obtain ⟨x, hxV, hcomap⟩ := hnV
      have heq1 : evalNorm K (TN K 1) n (tateVar K 1 0) = 1 := by
        rw [← hδ1, evalNorm_comp p K (isAffinoidAlgebra_TN K 1) δ n x hcomap]
        exact hxV
      linarith
  have htend : Filter.Tendsto (fun t : ℕ => R ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hR_pos.le hR_lt1
  obtain ⟨k0, hk0⟩ := (Metric.tendsto_atTop.mp htend) ‖piK p K‖ (norm_piK_pos p K)
  let k : ℕ := k0 + 1
  have hRk_lt : R ^ k < ‖piK p K‖ := by
    have h1 := hk0 k (Nat.le_succ k0)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hR_pos.le k)] at h1
  let P : Polynomial (AlgebraicClosure K) :=
    Polynomial.X ^ k - Polynomial.C (algebraMap K (AlgebraicClosure K) (piK p K))
  have hP_deg : P.degree ≠ 0 := by
    have hdeg_eq : P.degree = (k : WithBot ℕ) := by
      dsimp only [P]
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow k
      · exact (Polynomial.degree_C_le).trans_lt
          (by rw [Polynomial.degree_X_pow]; exact_mod_cast Nat.succ_pos k0)
    rw [hdeg_eq]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k0)
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root P hP_deg
  have hα_pow : α ^ k = algebraMap K (AlgebraicClosure K) (piK p K) := by
    have : Polynomial.eval α P = 0 := hα_root
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at this
    exact sub_eq_zero.mp this
  have hα_norm_pow : (spectralNorm K (AlgebraicClosure K) α) ^ k = ‖piK p K‖ := by
    have hmul : ∀ t : ℕ, spectralNorm K (AlgebraicClosure K) (α ^ t) =
        (spectralNorm K (AlgebraicClosure K) α) ^ t := by
      intro t
      induction t with
      | zero => rw [pow_zero, pow_zero, spectralNorm_one]
      | succ t ih =>
        rw [pow_succ, pow_succ]
        have hm : spectralNorm K (AlgebraicClosure K) (α ^ t * α) =
            spectralNorm K (AlgebraicClosure K) (α ^ t) *
              spectralNorm K (AlgebraicClosure K) α := by
          simpa [spectralAlgNorm_def] using
            spectralAlgNorm_mul (K := K) (L := AlgebraicClosure K) (α ^ t) α
        rw [hm, ih]
    rw [← hmul k, hα_pow, spectralNorm_extends]
  have hα_lt1 : spectralNorm K (AlgebraicClosure K) α < 1 := by
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ (spectralNorm K (AlgebraicClosure K) α) ^ k := one_le_pow₀ hge
    linarith [norm_piK_lt_one p K]
  have hα_gtR : R < spectralNorm K (AlgebraicClosure K) α := by
    by_contra hle
    push Not at hle
    have h1 : (spectralNorm K (AlgebraicClosure K) α) ^ k ≤ R ^ k :=
      pow_le_pow_left₀ (spectralNorm_nonneg α) hle k
    linarith
  let α_vec : Fin 1 → OKbar p K := fun _ => ⟨α, hα_lt1.le⟩
  let n_bad : MaxSpec (TN K 1) :=
    ⟨RingHom.ker (evTate p K α_vec).toRingHom, ker_evTate_isMaximal p K α_vec⟩
  have hn_bad_ev : evalNorm K (TN K 1) n_bad (tateVar K 1 0) =
      spectralNorm K (AlgebraicClosure K) α := by
    rw [evalNorm_ker_evTate, evTate_tateVar]
  have hcontra := hR_bound n_bad (hn_bad_ev ▸ hα_lt1)
  linarith

theorem main_proof :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type)
      [NontriviallyNormedField K] [IsUltrametricDist K]
      [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K],
      IsAdmissibleOpen K (TateAlgebra K 2) (setU K ∪ setV K) ∧
      ¬ IsAdmissibleCovering K (TateAlgebra K 2) (setU K ∪ setV K) {setU K, setV K} :=
  fun p _ K _ _ _ _ => ⟨part1_admissibleOpen p K, part2_not_admissibleCovering p K⟩

end MainTheoremProof

end OMA.P_mo_338466

theorem OMA.solution : type_of% @OMA.S_mo_338466.main :=
  OMA.P_mo_338466.main_proof
