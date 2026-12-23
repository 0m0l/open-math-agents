import OMAStatements.S_mo_442760

open OMA.S_mo_442760

namespace OMA.P_mo_442760

open scoped NNReal

variable (p : ℕ) [hp : Fact p.Prime]

private lemma norm_eq_val (x : ℂ_[p]) : ‖x‖ = ((PadicComplex.valued p).v x : ℝ) := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def, PadicComplex.RankOne.hom_eq_embedding,
    Valuation.embedding_restrict]

private lemma mem_padicComplexInt_iff (x : ℂ_[p]) : x ∈ PadicComplexInt p ↔ ‖x‖ ≤ 1 := by
  change (PadicComplex.valued p).v x ≤ 1 ↔ ‖x‖ ≤ 1
  rw [norm_eq_val p x]
  exact NNReal.coe_le_one.symm

private lemma mem_maximalIdeal_iff_norm_lt_one (x : PadicComplexInt p) :
    x ∈ IsLocalRing.maximalIdeal (PadicComplexInt p) ↔ ‖(x : ℂ_[p])‖ < 1 := by
  refine (Valuation.mem_maximalIdeal_iff (v := (PadicComplex.valued p).v) (a := x)).trans ?_
  rw [norm_eq_val p (x : ℂ_[p])]
  exact NNReal.coe_lt_one.symm

private lemma charP_residueField :
    CharP (IsLocalRing.ResidueField (PadicComplexInt p)) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.1).mpr ?_
  have hp_mem : (p : PadicComplexInt p) ∈ IsLocalRing.maximalIdeal (PadicComplexInt p) := by
    refine (Valuation.mem_maximalIdeal_iff (v := (PadicComplex.valued p).v)
      (a := (p : PadicComplexInt p))).mpr ?_
    change (PadicComplex.valued p).v (p : ℂ_[p]) < 1
    rw [PadicComplex.valuation_p, one_div]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt)
  have h0 := (IsLocalRing.residue_eq_zero_iff (p : PadicComplexInt p)).mpr hp_mem
  simpa using h0

private lemma isAlgClosed_residueField :
    IsAlgClosed (IsLocalRing.ResidueField (PadicComplexInt p)) := by
  refine IsAlgClosed.of_exists_root _ fun f hf_monic hf_irr => ?_
  set res := IsLocalRing.residue (PadicComplexInt p)
  set n := f.natDegree
  have hn_pos : 0 < n := hf_irr.natDegree_pos
  have hlift : ∀ i : ℕ, ∃ a : PadicComplexInt p, res a = f.coeff i :=
    fun i => IsLocalRing.residue_surjective (f.coeff i)
  choose c hc using hlift
  let F : Polynomial (PadicComplexInt p) :=
    Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (c i) * Polynomial.X ^ i
  have hF_deg : (∑ i ∈ Finset.range n, Polynomial.C (c i) * Polynomial.X ^ i).degree <
      (n : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine Finset.sup_induction (p := fun d : WithBot ℕ => d < (n : WithBot ℕ))
      (WithBot.bot_lt_coe n) (fun _ ha _ hb => max_lt ha hb) fun i hi => ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    calc (Polynomial.C (c i) * Polynomial.X ^ i).degree
        ≤ (Polynomial.C (c i)).degree + (Polynomial.X ^ i).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (i : WithBot ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · rw [Polynomial.degree_X_pow]
      _ < (n : WithBot ℕ) := by
          rw [zero_add]
          exact WithBot.coe_lt_coe.mpr hi_lt
  have hF_monic : F.Monic := Polynomial.monic_X_pow_add hF_deg
  have hF_natDeg : F.natDegree = n := by
    have hdeg : F.degree = (n : WithBot ℕ) := by
      have hlt : (∑ i ∈ Finset.range n, Polynomial.C (c i) * Polynomial.X ^ i).degree <
          (Polynomial.X ^ n : Polynomial (PadicComplexInt p)).degree := by
        rwa [Polynomial.degree_X_pow]
      rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hF_map : F.map res = f := by
    ext k
    simp only [F, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · rw [if_neg hlt.ne, if_pos hlt, zero_add, hc k]
    · rw [if_pos rfl, if_neg (lt_irrefl n), add_zero, map_one, hf_monic.coeff_natDegree]
    · rw [if_neg hgt.ne', if_neg (not_lt.mpr hgt.le), add_zero, map_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  let Fc : Polynomial ℂ_[p] := F.map (algebraMap (PadicComplexInt p) ℂ_[p])
  have hFc_monic : Fc.Monic := hF_monic.map _
  have hFc_deg : Fc.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hFc_monic.ne_zero, hF_monic.natDegree_map, hF_natDeg]
    exact_mod_cast hn_pos.ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root Fc hFc_deg
  have hα_int : IsIntegral (PadicComplexInt p) α := by
    refine ⟨F, hF_monic, ?_⟩
    simpa [Fc, Polynomial.IsRoot, Polynomial.eval_map] using hα
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hα_int
  have hFa : F.eval a = 0 := by
    apply Subtype.val_injective
    change algebraMap (PadicComplexInt p) ℂ_[p] (F.eval a) = 0
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    simpa [Fc, ha] using hα
  refine ⟨res a, ?_⟩
  simp only [← hF_map, Polynomial.eval_map, Polynomial.eval₂_hom, hFa, map_zero]

private lemma residue_padicInt_eq_zmodRepr (a : ℤ_[p])
    (ha : ((a : ℚ_[p]) : ℂ_[p]) ∈ PadicComplexInt p) :
    IsLocalRing.residue (PadicComplexInt p) ⟨((a : ℚ_[p]) : ℂ_[p]), ha⟩ =
      (PadicInt.zmodRepr a : IsLocalRing.ResidueField (PadicComplexInt p)) := by
  have hsub : a - (PadicInt.zmodRepr a : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    PadicInt.sub_zmodRepr_mem a
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
    ← PadicInt.norm_lt_one_iff_dvd] at hsub
  have hnorm : ‖((a : ℚ_[p]) : ℂ_[p]) - ((PadicInt.zmodRepr a : ℕ) : ℂ_[p])‖ < 1 := by
    have hq : ‖(a : ℚ_[p]) - ((PadicInt.zmodRepr a : ℕ) : ℚ_[p])‖ < 1 := by
      simpa [PadicInt.norm_def] using hsub
    have hc : (((a : ℚ_[p]) - ((PadicInt.zmodRepr a : ℕ) : ℚ_[p]) : ℚ_[p]) : ℂ_[p]) =
        ((a : ℚ_[p]) : ℂ_[p]) - ((PadicInt.zmodRepr a : ℕ) : ℂ_[p]) := by
      simp only [PadicComplex.coe_eq, map_sub, map_natCast]
    rw [← hc, PadicComplex.norm_extends']
    exact hq
  have hmem : (⟨((a : ℚ_[p]) : ℂ_[p]), ha⟩ : PadicComplexInt p) -
      (PadicInt.zmodRepr a : PadicComplexInt p) ∈ IsLocalRing.maximalIdeal (PadicComplexInt p) := by
    rw [mem_maximalIdeal_iff_norm_lt_one]
    simpa using hnorm
  have hzero := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
  rw [map_sub, map_natCast, sub_eq_zero] at hzero
  exact hzero

private lemma isAlgebraic_residueField :
    letI : CharP (IsLocalRing.ResidueField (PadicComplexInt p)) p := charP_residueField p
    letI : Algebra (ZMod p) (IsLocalRing.ResidueField (PadicComplexInt p)) :=
      ZMod.algebra _ p
    Algebra.IsAlgebraic (ZMod p) (IsLocalRing.ResidueField (PadicComplexInt p)) := by
  let : CharP (IsLocalRing.ResidueField (PadicComplexInt p)) p := charP_residueField p
  let : Algebra (ZMod p) (IsLocalRing.ResidueField (PadicComplexInt p)) := ZMod.algebra _ p
  set k := IsLocalRing.ResidueField (PadicComplexInt p)
  set res := IsLocalRing.residue (PadicComplexInt p)
  refine ⟨fun z => ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  have hx_norm : ‖(x : ℂ_[p])‖ ≤ 1 := (mem_padicComplexInt_iff p (x : ℂ_[p])).mp x.2
  obtain ⟨y, hy_dist⟩ := Metric.denseRange_iff.mp
    (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)) (x : ℂ_[p]) 1 one_pos
  have hxy_norm : ‖(x : ℂ_[p]) - (y : ℂ_[p])‖ < 1 := by
    simpa [dist_eq_norm] using hy_dist
  have hy_norm_c : ‖(y : ℂ_[p])‖ ≤ 1 := by
    have hsplit : (y : ℂ_[p]) = (x : ℂ_[p]) + ((y : ℂ_[p]) - (x : ℂ_[p])) := by abel
    rw [hsplit]
    refine (PadicComplex.isNonarchimedean p _ _).trans (max_le hx_norm ?_)
    rw [norm_sub_rev]
    exact hxy_norm.le
  have hy_mem : (y : ℂ_[p]) ∈ PadicComplexInt p :=
    (mem_padicComplexInt_iff p (y : ℂ_[p])).mpr hy_norm_c
  let y' : PadicComplexInt p := ⟨(y : ℂ_[p]), hy_mem⟩
  have hres_eq : res x = res y' := by
    have hmem : x - y' ∈ IsLocalRing.maximalIdeal (PadicComplexInt p) := by
      rw [mem_maximalIdeal_iff_norm_lt_one]
      exact hxy_norm
    have h0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rw [hres_eq]
  have hy_norm : ‖y‖ ≤ 1 := by rwa [← PadicComplex.norm_extends p y]
  set P := minpoly ℚ_[p] y
  have hP_int : IsIntegral ℚ_[p] y := (PadicAlgCl.isAlgebraic p).isAlgebraic y |>.isIntegral
  have hP_monic : P.Monic := minpoly.monic hP_int
  have hP_sv : spectralValue P ≤ 1 := by
    change spectralNorm ℚ_[p] (PadicAlgCl p) y ≤ 1
    rwa [PadicAlgCl.spectralNorm_eq]
  have hP_coeff : ∀ i : ℕ, ‖P.coeff i‖ ≤ 1 := by
    intro i
    rcases lt_trichotomy i P.natDegree with hlt | rfl | hgt
    · have hterm : spectralValueTerms P i ≤ 1 :=
        (le_ciSup (spectralValueTerms_bddAbove P) i).trans hP_sv
      rw [spectralValueTerms_of_lt_natDegree P hlt] at hterm
      by_contra hnot
      push Not at hnot
      have hexp : 0 < 1 / (P.natDegree - i : ℝ) := by
        have : (i : ℝ) < (P.natDegree : ℝ) := Nat.cast_lt.mpr hlt
        positivity
      exact not_lt_of_ge hterm (Real.one_lt_rpow hnot hexp)
    · rw [hP_monic.coeff_natDegree, norm_one]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, norm_zero]
      exact zero_le_one
  let c : ℕ → ℤ_[p] := fun i => ⟨P.coeff i, hP_coeff i⟩
  let Q : Polynomial (ZMod p) :=
    ∑ i ∈ Finset.range (P.natDegree + 1),
      Polynomial.C ((PadicInt.zmodRepr (c i) : ℕ) : ZMod p) * Polynomial.X ^ i
  refine ⟨Q, ?_, ?_⟩
  · intro hQ0
    have hcoeff := congr_arg (fun q : Polynomial (ZMod p) => q.coeff P.natDegree) hQ0
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_self _))] at hcoeff
    have hc_top : c P.natDegree = 1 := Subtype.ext hP_monic.coeff_natDegree
    rw [hc_top] at hcoeff
    have h1_mem : (((1 : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) ∈ PadicComplexInt p := by
      rw [mem_padicComplexInt_iff]
      simp
    have hres1 := residue_padicInt_eq_zmodRepr p 1 h1_mem
    have hmap : algebraMap (ZMod p) k ((PadicInt.zmodRepr (1 : ℤ_[p]) : ℕ) : ZMod p) = 0 := by
      rw [hcoeff, map_zero]
    rw [map_natCast] at hmap
    have h1eq : (⟨(((1 : ℤ_[p]) : ℚ_[p]) : ℂ_[p]), h1_mem⟩ : PadicComplexInt p) = 1 := by
      ext
      simp
    rw [h1eq, map_one] at hres1
    exact one_ne_zero (hres1.trans hmap)
  · have hsum_c : (∑ i ∈ Finset.range (P.natDegree + 1),
        (((c i : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) * (y : ℂ_[p]) ^ i) = 0 := by
      have haeval : Polynomial.aeval y P = 0 := minpoly.aeval ℚ_[p] y
      have hpoly : Polynomial.aeval y P =
          ∑ i ∈ Finset.range (P.natDegree + 1),
            algebraMap ℚ_[p] (PadicAlgCl p) (P.coeff i) * y ^ i := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      have hmap0 := congr_arg (algebraMap (PadicAlgCl p) ℂ_[p]) (hpoly.symm.trans haeval)
      simp only [map_sum, map_mul, map_pow, map_zero] at hmap0
      exact hmap0
    have hcoeff_mem : ∀ i, (((c i : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) ∈ PadicComplexInt p := by
      intro i
      rw [mem_padicComplexInt_iff, PadicComplex.norm_extends']
      exact hP_coeff i
    let sumO : PadicComplexInt p :=
      ∑ i ∈ Finset.range (P.natDegree + 1),
        (⟨(((c i : ℤ_[p]) : ℚ_[p]) : ℂ_[p]), hcoeff_mem i⟩ : PadicComplexInt p) * y' ^ i
    have hsumO_zero : sumO = 0 := by
      ext
      simpa [sumO, y'] using hsum_c
    calc Polynomial.aeval (res y') Q
        = ∑ i ∈ Finset.range (P.natDegree + 1),
            algebraMap (ZMod p) k ((PadicInt.zmodRepr (c i) : ℕ) : ZMod p) * (res y') ^ i := by
          simp [Q, map_sum, map_mul, map_pow]
      _ = ∑ i ∈ Finset.range (P.natDegree + 1),
            res ⟨(((c i : ℤ_[p]) : ℚ_[p]) : ℂ_[p]), hcoeff_mem i⟩ * (res y') ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_natCast, residue_padicInt_eq_zmodRepr p (c i) (hcoeff_mem i)]
      _ = res sumO := by
          simp [sumO, map_sum, map_mul, map_pow]
      _ = 0 := by
          rw [hsumO_zero, map_zero]

end OMA.P_mo_442760

theorem OMA.solution : type_of% @OMA.S_mo_442760.main := by
  intro p hp
  let : CharP (IsLocalRing.ResidueField (PadicComplexInt p)) p :=
    OMA.P_mo_442760.charP_residueField p
  let : Algebra (ZMod p) (IsLocalRing.ResidueField (PadicComplexInt p)) :=
    ZMod.algebra _ p
  have : IsAlgClosure (ZMod p) (IsLocalRing.ResidueField (PadicComplexInt p)) :=
    { isAlgClosed := OMA.P_mo_442760.isAlgClosed_residueField p
      isAlgebraic := OMA.P_mo_442760.isAlgebraic_residueField p }
  exact ⟨(IsAlgClosure.equiv (ZMod p) (IsLocalRing.ResidueField (PadicComplexInt p))
    (AlgebraicClosure (ZMod p))).toRingEquiv⟩
