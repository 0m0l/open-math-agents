import OMAStatements.S_oeis_a239241
open Complex renaming exp → 𝒜,log → 𝒦,continuous_ofReal → 𝒩,continuous_exp → 𝒯,norm_exp → 𝒳,ofRealCLM → 𝒷,norm_real → 𝒸,ofReal_zero → 𝒹,exp_add → 𝒻,re_le_norm → 𝓇,slitPlane_ne_zero → 𝓉,slitPlane → 𝓊,exp_zero → 𝓖,exp_nat_mul → 𝓗,ofReal_exp → 𝓚,norm_I → 𝓜,ofReal_neg → 𝓣,ofReal_natCast → 𝓪,one_re → 𝓲,add_re → 𝓳,ofReal_mul → 𝓹,ofReal_re → 𝓺,exp_sum → 𝓼,exp_neg → 𝓽,exp_re → 𝓿,add_im → 𝔀,ofReal_sub → 𝔖,ofReal_one → 𝔗,real_smul → 𝔘,ofReal_im → 𝔙,exp_log → 𝔥,log_im → 𝔩,I_sq → 𝔮,sq_norm → 𝔾,one_im → 𝕀,ofReal_prod → 𝕁,ofReal_pow → 𝕂,ofReal_ofNat → 𝕃,ofReal_log → 𝕄,ofReal_div → 𝕆,ofReal_add → 𝕊,norm_natCast → 𝕌,norm_log_one_add_le → 𝕍,norm_exp_sub_one_le → 𝕎,normSq_apply → 𝕏,mul_re → 𝕐,mul_im → 𝕒,log_exp → 𝕓,hasSum_taylorSeries_neg_log → 𝕔,hasDerivAt_log → 𝕕,exp_ne_zero → 𝕖,exp_int_mul_two_pi_mul_I → 𝕗,exp_im → 𝕘,continuous_re → 𝕙,abs_re_le_norm → 𝕚,abs_arg_lt_pi_div_two_iff → 𝕛
open ENNReal renaming ofReal → 𝓱,ofReal_tsum_of_nonneg → 𝔸,ofReal_ne_top → 𝔹
open Filter renaming eventually_ge_atTop → 𝒶
open Filter.Eventually renaming of_forall → 𝒵
open Finset renaming range → 𝒪,Icc → 𝒲,sum_congr → 𝒾,sum_range_succ → 𝓃,sum_le_sum → 𝓋,mem_filter → 𝓌,mem_Icc → 𝓍,sum_const → 𝓎,prod_congr → 𝓔,sum_insert → 𝓦,filter_val → 𝓧,card_range → 𝓨,sum_sub_distrib → 𝓬,mul_sum → 𝓵,sum_le_sum_of_subset_of_nonneg → 𝓶,mem_univ → 𝓾,sum_mul → 𝔂,prod_mul_distrib → 𝔈,mem_powerset → 𝔔,range_mono → 𝔟,prod_union → 𝔡,mem_insert → 𝔢,mem_range → 𝔤,sum_range_add → 𝕝,sum_filter_add_sum_filter_not → 𝕞,sum_filter → 𝕟,sum_add_distrib → 𝕠,sum → 𝕡,prod_one_add → 𝕢,prod_nonneg → 𝕣,prod_le_prod → 𝕤,mem_union → 𝕥,disjoint_left → 𝕦,card_bij → 𝕧
open Function renaming comp_def → 𝓛
open MeasureTheory renaming integral_Ioi_of_hasDerivAt_of_tendsto → 𝓠,intervalIntegral_tendsto_integral → 𝔴,integral_tsum → 𝔵
open Multiset renaming dedup_eq_self → 𝓐,toFinset_val → 𝓓,mem_toFinset → 𝔇,le_sum_of_mem → 𝔷
open Nat renaming cast_ne_zero → 𝓑,cast_nonneg → 𝓴,cast_ofNat → 𝓷,not_odd_iff_even → 𝓸,cast_mul → 𝓻,floor_le → 𝔑,cast_pos → 𝔒,cast_add → 𝔓,sub_one_lt_floor → 𝔞,pos_of_ne_zero → 𝔨,floor → 𝔫,mul_div_le → 𝔰,cast_zero → 𝔲,cast_one → 𝔳
open Real renaming exp → 𝒢,sqrt → 𝒥,cos → 𝒬,sin → 𝒰,pi_pos → 𝒱,norm_eq_abs → 𝒴,exp_pos → 𝒽,exp_nonneg → 𝒿,exp_le_exp → 𝓂,pi_gt_three → 𝓅,sqrt_pos → 𝓆,sin_nonneg_of_nonneg_of_le_pi → 𝓈,add_one_le_exp → 𝓏,exp_neg → 𝓒,sq_sqrt → 𝓘,continuous_exp → 𝓙,exp_nat_mul → 𝓢,cos_nonneg_of_mem_Icc → 𝓥,log → 𝓫,sin_neg → 𝓮,tendsto_exp_atBot → 𝓯,sin_sq_add_cos_sq → 𝓰,mul_le_sin → 𝔁,cos_add_int_mul_two_pi → 𝔃,cos_pos_of_mem_Ioo → 𝔊,sqrt_sq → 𝔍,cos_neg → 𝔎,exp_lt_one_iff → 𝔚,abs_sin_le_one → 𝔛,abs_cos_le_one → 𝔜,exp_one_lt_d9 → 𝔣,rpow_natCast → 𝔧,cos_two_mul → 𝔪,pi_lt_four → 𝔬,cos_pi_sub → 𝔭,rpow_mul → 𝔯,sin_sub → 𝔱,zero_rpow → 𝕨,tendsto_sqrt_atTop → 𝕩,sum_le_exp_of_nonneg → 𝕪,sqrt_nonneg → 𝕫,sqrt_mul → 𝕬,sin_pi_sub → 𝕭,sin_add → 𝕮,rpow_pos_of_pos → 𝕯,pow_div_factorial_le_exp → 𝕰,pi_lt_d2 → 𝕱,mul_self_sqrt → 𝕲,exp_zero → 𝕳,exp_sum → 𝕴,exp_log → 𝕵,exp_le_one_iff → 𝕶,exp_add → 𝕷,cos_le_one → 𝕸,cos_add_pi → 𝕹,continuousAt_rpow_const → 𝕺
open Set renaming Ioc_union_Ioi_eq_Ioi → 𝓩,uIcc → 𝓭,uIoc_of_le → 𝔄,uIcc_of_le → 𝔅,Ioc_disjoint_Ioi_same → 𝔉,Ioc_subset_Ioi_self → 𝔏,mem_uIcc → 𝔐,Ioi_subset_Ioi → 𝔦,uIoc → 𝔶


namespace OMA.S_oeis_a239241

open Asymptotics Filter Topology MeasureTheory
open scoped BigOperators

/-! ### Section 1: Finite-product Fourier representation of `a n` -/

private noncomputable def P (n : ℕ) (q z : ℂ) : ℂ :=
  ∏ k ∈ 𝒲          1 (2 * n), (1 + (if Odd k then z else z⁻¹) * q ^ k)

private def oddCount (S : Finset ℕ) : ℕ := (S.filter Odd).card
private def evenCount (S : Finset ℕ) : ℕ := (S.filter Even).card

private lemma a_eq_powerset_card (n : ℕ) :
    a n = ((𝒲          1 (2 * n)).powerset.filter (fun S =>
      (∑ k ∈ S, k) = n ∧ oddCount S = evenCount S)).card := by
  unfold a oddCount evenCount
  refine 𝕧               (fun p _ => p.parts.toFinset) ?_ ?_ ?_
  · intro p hp
    simp only [𝓌                , 𝓾              , true_and] at hp
    rcases hp with ⟨hnodup, hcard⟩
    simp only [𝓌                , 𝔔                  ]
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [𝔇                    ] at hk
      have hpos : 0 < k := p.parts_pos hk
      have hsum := p.parts_sum
      have hle : k ≤ p.parts.sum := 𝔷                      hk
      exact 𝓍.mpr              ⟨hpos, by omega⟩
    · have hsum : p.parts.toFinset.val.sum = p.parts.sum := by
        rw [𝓓                    , 𝓐.mpr                      hnodup]
      simpa [𝕡         ] using hsum.trans p.parts_sum
    · have h1 : (p.parts.toFinset.filter Odd).val = p.parts.filter Odd := by
        rw [𝓧                , 𝓓                    , 𝓐.mpr                      hnodup]
      have h2 : (p.parts.toFinset.filter Even).val = p.parts.filter Even := by
        rw [𝓧                , 𝓓                    , 𝓐.mpr                      hnodup]
      change (p.parts.toFinset.filter Odd).val.card = (p.parts.toFinset.filter Even).val.card
      rw [h1, h2]
      exact hcard
  · intro p₁ hp₁ p₂ hp₂ hEq
    simp only [𝓌                , 𝓾              , true_and] at hp₁ hp₂
    ext
    have h1 : p₁.parts.toFinset.val = p₁.parts := by
      rw [𝓓                    , 𝓐.mpr                      hp₁.1]
    have h2 : p₂.parts.toFinset.val = p₂.parts := by
      rw [𝓓                    , 𝓐.mpr                      hp₂.1]
    rw [← h1, ← h2, hEq]
  · intro S hS
    simp only [𝓌                , 𝔔                  ] at hS
    rcases hS with ⟨hsub, hsum, hcard⟩
    refine ⟨⟨S.val, ?_, ?_⟩, ?_, ?_⟩
    · intro k hk
      have hk' : k ∈ S := hk
      exact (𝓍.mp              (hsub hk')).1
    · have hsum' : S.val.sum = ∑ k ∈ S, k := by
        change S.val.sum = (S.val.map id).sum
        simp
      rw [hsum']; exact hsum
    · simp only [𝓌                , 𝓾              , true_and]
      refine ⟨S.nodup, ?_⟩
      have h1 : (S.filter Odd).val = S.val.filter Odd := 𝓧                 _ _
      have h2 : (S.filter Even).val = S.val.filter Even := 𝓧                 _ _
      change (S.val.filter Odd).card = (S.val.filter Even).card
      rw [← h1, ← h2]
      exact hcard
    · ext k
      exact 𝔇                    

private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, 𝒜           (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, 𝓖               , ↓reduceIte]
    rw [intervalIntegral.integral_const, 𝔘                , mul_one]
    push_cast
    ring
  · simp only [hm, ↓reduceIte]
    have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hIm : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hmC
    let F : ℝ → ℂ := fun t => 𝒜           (Complex.I * (m : ℂ) * (t : ℂ)) / (Complex.I * (m : ℂ))
    have hderiv : ∀ t ∈ 𝓭        (-Real.pi) Real.pi,
        HasDerivAt F (𝒜           (Complex.I * (m : ℂ) * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (m : ℂ) * (x : ℂ)) (Complex.I * (m : ℂ)) t := by
        simpa using (𝒷.hasDerivAt                 (x := t)).const_mul (Complex.I * (m : ℂ))
      have h2 := h1.cexp.div_const (Complex.I * (m : ℂ))
      simpa [F, mul_div_cancel_right₀ _ hIm] using h2
    have hint : IntervalIntegrable (fun t : ℝ => 𝒜           (Complex.I * (m : ℂ) * (t : ℂ)))
        volume (-Real.pi) Real.pi := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact 𝒯.comp                      (continuous_const.mul 𝒩                        )
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hdiff : 𝒜           (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        𝒜           (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [← sub_eq_zero]
      have hper : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hper, 𝒻              , 𝕗                               , mul_one, sub_self]
    simp [F, hdiff]

private lemma P_expand (n : ℕ) (ε θ φ : ℝ) :
    P n (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) (𝒜           (Complex.I * (φ : ℂ))) *
        𝒜           ((n : ℂ) * ((ε : ℂ) - Complex.I * (θ : ℂ))) =
      ∑ S ∈ (𝒲          1 (2 * n)).powerset,
        𝒜           (((n : ℤ) - ((∑ k ∈ S, k : ℕ) : ℤ) : ℂ) * (ε : ℂ)) *
        𝒜           (Complex.I * ((((∑ k ∈ S, k : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
        𝒜           (Complex.I * (((oddCount S : ℤ) - (evenCount S : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
  unfold P
  rw [𝕢                  , 𝔂             ]
  refine 𝒾                rfl ?_
  intro S _
  have hprod : ∏ k ∈ S,
      (if Odd k then 𝒜           (Complex.I * (φ : ℂ)) else (𝒜           (Complex.I * (φ : ℂ)))⁻¹) *
        (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k =
      𝒜           (Complex.I * (((oddCount S : ℤ) - (evenCount S : ℤ) : ℤ) : ℂ) * (φ : ℂ)) *
        𝒜           (((∑ k ∈ S, k : ℕ) : ℂ) * (-(ε : ℂ) + Complex.I * (θ : ℂ))) := by
    rw [𝔈                      ]
    congr 1
    · have h1 : ∀ k ∈ S,
          (if Odd k then 𝒜           (Complex.I * (φ : ℂ)) else (𝒜           (Complex.I * (φ : ℂ)))⁻¹) =
          𝒜           ((if Odd k then (1 : ℂ) else -1) * (Complex.I * (φ : ℂ))) := by
        intro k _
        split_ifs <;> simp [𝓽              ]
      rw [𝓔                 rfl h1, ← 𝓼              , ← 𝔂             ]
      congr 1
      have hsplit : ∑ k ∈ S, (if Odd k then (1 : ℂ) else -1) =
          ((oddCount S : ℤ) - (evenCount S : ℤ) : ℂ) := by
        have heq : ∑ k ∈ S, (if Odd k then (1 : ℂ) else -1) =
            ∑ k ∈ S.filter Odd, (1 : ℂ) + ∑ k ∈ S.filter (fun k => ¬ Odd k), (-1 : ℂ) := by
          rw [← 𝕞                                    S Odd]
          congr 1
          · exact 𝒾                rfl fun k hk => by simp [(𝓌.mp                 hk).2]
          · exact 𝒾                rfl fun k hk => by simp [(𝓌.mp                 hk).2]
        rw [heq]
        have hnot : S.filter (fun k => ¬ Odd k) = S.filter Even := by
          ext k
          simp [𝓸                   ]
        rw [hnot, 𝓎               , 𝓎               ]
        simp [oddCount, evenCount, sub_eq_add_neg]
      rw [hsplit]
      push_cast
      ring
    · have h2 : ∀ k ∈ S, (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k =
          𝒜           ((k : ℂ) * (-(ε : ℂ) + Complex.I * (θ : ℂ))) := by
        intro k _
        rw [← 𝓗                  ]
      rw [𝓔                 rfl h2, ← 𝓼              , ← 𝔂             ]
      congr 1
      simp [Nat.cast_sum]
  rw [hprod]
  simp only [← 𝒻              ]
  congr 1
  push_cast
  ring

private lemma a_eq_double_integral (n : ℕ) (ε : ℝ) :
    ((a n : ℝ) : ℂ) =
      (1 / ((2 * Real.pi : ℂ) ^ 2)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∫ φ in (-Real.pi)..Real.pi,
            P n (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) (𝒜           (Complex.I * (φ : ℂ))) *
              𝒜           ((n : ℂ) * ((ε : ℂ) - Complex.I * (θ : ℂ))) := by
  have hinner : ∀ θ : ℝ,
      ∫ φ in (-Real.pi)..Real.pi,
        P n (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) (𝒜           (Complex.I * (φ : ℂ))) *
          𝒜           ((n : ℂ) * ((ε : ℂ) - Complex.I * (θ : ℂ))) =
      ∑ S ∈ (𝒲          1 (2 * n)).powerset,
        𝒜           (((n : ℤ) - ((∑ k ∈ S, k : ℕ) : ℤ) : ℂ) * (ε : ℂ)) *
        𝒜           (Complex.I * ((((∑ k ∈ S, k : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
        (if (oddCount S : ℤ) - (evenCount S : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) := by
    intro θ
    simp_rw [P_expand]
    rw [intervalIntegral.integral_finsetSum]
    · refine 𝒾                rfl fun S _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    · intro S _
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul
        (𝒯.comp                      (continuous_const.mul 𝒩                        ))
  simp_rw [hinner]
  rw [intervalIntegral.integral_finsetSum]
  · have hsum :
        (∑ S ∈ (𝒲          1 (2 * n)).powerset,
          ∫ θ in (-Real.pi)..Real.pi,
            𝒜           (((n : ℤ) - ((∑ k ∈ S, k : ℕ) : ℤ) : ℂ) * (ε : ℂ)) *
            𝒜           (Complex.I * ((((∑ k ∈ S, k : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (if (oddCount S : ℤ) - (evenCount S : ℤ) = 0 then (2 * Real.pi : ℂ) else 0)) =
        ((a n : ℝ) : ℂ) * (2 * Real.pi : ℂ) ^ 2 := by
      have hterm : ∀ S ∈ (𝒲          1 (2 * n)).powerset,
          (∫ θ in (-Real.pi)..Real.pi,
            𝒜           (((n : ℤ) - ((∑ k ∈ S, k : ℕ) : ℤ) : ℂ) * (ε : ℂ)) *
            𝒜           (Complex.I * ((((∑ k ∈ S, k : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (if (oddCount S : ℤ) - (evenCount S : ℤ) = 0 then (2 * Real.pi : ℂ) else 0)) =
          if (∑ k ∈ S, k) = n ∧ oddCount S = evenCount S then (2 * Real.pi : ℂ) ^ 2 else 0 := by
        intro S _
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
          integral_exp_int_mul_I]
        by_cases h1 : (∑ k ∈ S, k) = n
        · by_cases h2 : oddCount S = evenCount S
          · have h1z : ((∑ k ∈ S, k : ℕ) : ℤ) - (n : ℤ) = 0 := by omega
            have h2z : (oddCount S : ℤ) - (evenCount S : ℤ) = 0 := by omega
            have h1c : ((n : ℤ) - ((∑ k ∈ S, k : ℕ) : ℤ) : ℂ) = 0 := by
              have : (n : ℤ) - ((∑ k ∈ S, k : ℕ) : ℤ) = 0 := by omega
              exact_mod_cast this
            rw [if_pos h1z, if_pos h2z, h1c]
            simp [h1, h2, sq]
          · have h2z : (oddCount S : ℤ) - (evenCount S : ℤ) ≠ 0 := by omega
            rw [if_neg h2z]
            simp [h2]
        · have h1z : ((∑ k ∈ S, k : ℕ) : ℤ) - (n : ℤ) ≠ 0 := by omega
          rw [if_neg h1z]
          simp [h1]
      rw [𝒾                rfl hterm, ← 𝕟                , 𝓎               , nsmul_eq_mul,
        ← a_eq_powerset_card]
      simp
    rw [hsum]
    have hpi : (2 * Real.pi : ℂ) ^ 2 ≠ 0 := by
      exact pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    field_simp [hpi]
  · intro S _
    refine Continuous.intervalIntegrable ?_ _ _
    exact (continuous_const.mul
      (𝒯.comp                      (continuous_const.mul 𝒩                        ))).mul
      continuous_const

/-! ### Section 2: Exact evaluation of `∫_0^∞ (log(1 + e^{-tw+iφ}) + log(1 + e^{-tw-iφ})) dt` -/

private lemma hasSum_alt_zeta_two :
    HasSum (fun m : ℕ => -((-1 : ℝ) ^ m) / ((m : ℝ) ^ 2)) (Real.pi ^ 2 / 12) := by
  let f : ℕ → ℝ := fun m => 1 / (m : ℝ) ^ 2
  have hz : HasSum f (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hsum : Summable f := hz.summable
  have h_even_fn : (fun k : ℕ => f (2 * k)) = (fun k : ℕ => (1 / 4 : ℝ) * f k) := by
    ext k
    simp only [f, 𝓻           , 𝓷             ]
    by_cases hk : k = 0
    · subst hk; simp
    · have hk' : (k : ℝ) ≠ 0 := 𝓑.mpr                hk
      field_simp [hk']
      ring
  have h_even : HasSum (fun k : ℕ => f (2 * k)) (Real.pi ^ 2 / 24) := by
    rw [h_even_fn]
    have h1 := hz.mul_left (1 / 4 : ℝ)
    have h2 : (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 := by ring
    rwa [h2] at h1
  have h_odd_sum : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hsum.comp_injective (fun a b h => by omega)
  have h_split : (∑' m : ℕ, f m) = (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) :=
    (tsum_even_add_odd h_even.summable h_odd_sum).symm
  have h_odd_tsum : (∑' k : ℕ, f (2 * k + 1)) = Real.pi ^ 2 / 8 := by
    linarith [hz.tsum_eq, h_even.tsum_eq, h_split]
  let g : ℕ → ℝ := fun m => -((-1 : ℝ) ^ m) / ((m : ℝ) ^ 2)
  have halt_sum : Summable g := by
    refine Summable.of_norm_bounded (g := f) hsum fun m => ?_
    simp only [g, f, 𝒴               , abs_div, abs_neg, abs_pow, abs_one, one_pow,
      abs_of_nonneg (sq_nonneg (m : ℝ))]
    exact le_rfl
  have halt_even : Summable (fun k : ℕ => g (2 * k)) :=
    halt_sum.comp_injective (fun a b h => by omega)
  have halt_odd : Summable (fun k : ℕ => g (2 * k + 1)) :=
    halt_sum.comp_injective (fun a b h => by omega)
  have h_alt_split := (tsum_even_add_odd halt_even halt_odd).symm
  have h1 : (∑' k : ℕ, g (2 * k)) = -(Real.pi ^ 2 / 24) := by
    have : (fun k : ℕ => g (2 * k)) = (fun k : ℕ => -f (2 * k)) := by
      ext k; simp [g, f, pow_mul, neg_div]
    rw [this, tsum_neg, h_even.tsum_eq]
  have h2 : (∑' k : ℕ, g (2 * k + 1)) = Real.pi ^ 2 / 8 := by
    have : (fun k : ℕ => g (2 * k + 1)) = (fun k : ℕ => f (2 * k + 1)) := by
      ext k; simp [g, f, pow_succ, pow_mul]
    rw [this, h_odd_tsum]
  have hval : (∑' m : ℕ, g m) = Real.pi ^ 2 / 12 := by
    rw [h_alt_split, h1, h2]; ring
  rw [← hval]
  exact halt_sum.hasSum

private lemma integral_Ioi_cexp_neg_mul {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Set.Ioi (0 : ℝ), 𝒜           (-(t : ℂ) * a) = a⁻¹ := by
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at ha; simp at ha
  have hcont : ContinuousWithinAt (fun t : ℝ => -𝒜           (-(t : ℂ) * a) / a) (Set.Ici 0) 0 :=
    ((𝒯.comp                     
      ((𝒩.neg                        ).mul continuous_const)).neg.div_const a).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => -𝒜           (-(x : ℂ) * a) / a)
        (𝒜           (-(t : ℂ) * a)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -(x : ℂ) * a) (-a) t := by
      simpa using (𝒷.hasDerivAt                 (x := t)).neg.mul_const a
    have h2 := h1.cexp.neg.div_const a
    have hval : -(𝒜           (-(t : ℂ) * a) * -a) / a = 𝒜           (-(t : ℂ) * a) := by
      rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ ha0]
    exact h2.congr_deriv hval
  have hint : IntegrableOn (fun t : ℝ => 𝒜           (-(t : ℂ) * a)) (Set.Ioi 0) volume := by
    have hbase : IntegrableOn (fun t : ℝ => 𝒢        (-a.re * t)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine hbase.mono' ?_ ?_
    · exact (𝒯.comp                     
        ((𝒩.neg                        ).mul continuous_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [𝒳               ]
      have : (-(t : ℂ) * a).re = -a.re * t := by simp [mul_comm]
      rw [this]
  have htend : Tendsto (fun t : ℝ => -𝒜           (-(t : ℂ) * a) / a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ => ‖-𝒜           (-(t : ℂ) * a) / a‖) =
        (fun t : ℝ => 𝒢        (-a.re * t) / ‖a‖) := by
      ext t
      rw [norm_div, norm_neg, 𝒳               ]
      have : (-(t : ℂ) * a).re = -a.re * t := by simp [mul_comm]
      rw [this]
    rw [hnorm]
    have h0 : Tendsto (fun t : ℝ => 𝒢        (-a.re * t)) atTop (𝓝 0) :=
      𝓯.comp                      (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using h0.div_const ‖a‖
  have hres := 𝓠                                                   hcont hderiv hint htend
  simp only [𝒹                  , neg_zero, zero_mul, 𝓖               , zero_sub,
    neg_div, neg_neg, one_div] at hres
  exact hres

private lemma integral_Ioi_log_one_add_exp {w : ℂ} (hw : 0 < w.re) (φ : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), 𝒦           (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ))) =
      w⁻¹ * ∑' m : ℕ, -((-1 : ℂ) ^ m) * 𝒜           (Complex.I * (m : ℂ) * (φ : ℂ)) / ((m : ℂ) ^ 2) := by
  let f : ℕ → ℝ → ℂ := fun m t =>
    -((-𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ))) ^ m / (m : ℂ))
  have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ),
      𝒦           (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ))) = ∑' m : ℕ, f m t := by
    intro t ht
    have htpos : 0 < t := ht
    let z : ℂ := -𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ))
    have hz : ‖z‖ < 1 := by
      simp only [z, norm_neg, 𝒳               ]
      have hre : (-(t : ℂ) * w + Complex.I * (φ : ℂ)).re = -t * w.re := by simp
      rw [hre]
      exact 𝔚.mpr                   (by nlinarith)
    have hs := (𝕔                                   hz).neg
    have heq : 1 - z = 1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ)) := by
      simp [z, sub_neg_eq_add]
    rw [heq, neg_neg] at hs
    exact hs.tsum_eq.symm
  have hEq : ∫ t in Set.Ioi (0 : ℝ),
      𝒦           (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ))) =
      ∫ t in Set.Ioi (0 : ℝ), ∑' m : ℕ, f m t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => hpoint t ht
  rw [hEq]
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable (f m) (volume.restrict (Set.Ioi 0)) := by
    intro m
    refine Continuous.aestronglyMeasurable ?_
    exact (((𝒯.comp                     
      (((𝒩.neg                        ).mul continuous_const).add continuous_const)).neg.pow m).div_const
      (m : ℂ)).neg
  have htsum_ne_top : (∑' m : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f m t‖ₑ) ≠ ⊤ := by
    have hterm : ∀ m : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f m t‖ₑ =
        𝓱              ((1 / ((m : ℝ) ^ 2)) / w.re) := by
      intro m
      by_cases hm : m = 0
      · subst hm
        simp [f]
      · have hmpos : (0 : ℝ) < (m : ℝ) := 𝔒.mpr            (𝔨                  hm)
        have hfn : ∀ t : ℝ, ‖f m t‖ = 𝒢        (-((m : ℝ) * w.re) * t) / (m : ℝ) := by
          intro t
          simp only [f, norm_neg, norm_div, norm_pow, 𝒳               , 𝕌                   ]
          have hre : (-(t : ℂ) * w + Complex.I * (φ : ℂ)).re = -t * w.re := by simp
          rw [hre, ← 𝓢               ]
          congr 1; ring
        have hnn : ∀ t : ℝ, 0 ≤ 𝒢        (-((m : ℝ) * w.re) * t) / (m : ℝ) :=
          fun t => div_nonneg (𝒿               _) hmpos.le
        have hint : IntegrableOn (fun t : ℝ => 𝒢        (-((m : ℝ) * w.re) * t) / (m : ℝ))
            (Set.Ioi 0) volume :=
          (integrableOn_exp_mul_Ioi (by nlinarith) 0).div_const (m : ℝ)
        have hl : ∫⁻ t in Set.Ioi (0 : ℝ), ‖f m t‖ₑ =
            𝓱              (∫ t in Set.Ioi (0 : ℝ), 𝒢        (-((m : ℝ) * w.re) * t) / (m : ℝ)) := by
          calc ∫⁻ t in Set.Ioi (0 : ℝ), ‖f m t‖ₑ
              = ∫⁻ t in Set.Ioi (0 : ℝ), 𝓱              (𝒢        (-((m : ℝ) * w.re) * t) / (m : ℝ)) :=
                  lintegral_congr fun t => by rw [← ofReal_norm, hfn t]
            _ = 𝓱              (∫ t in Set.Ioi (0 : ℝ), 𝒢        (-((m : ℝ) * w.re) * t) / (m : ℝ)) :=
                  (ofReal_integral_eq_lintegral_ofReal hint (𝒵                           hnn)).symm
        rw [hl, integral_div, integral_exp_mul_Ioi (by nlinarith)]
        congr 1
        simp only [mul_zero, 𝕳            , neg_div_neg_eq]
        field_simp [hmpos.ne', hw.ne']
    simp_rw [hterm]
    have hsumR : Summable (fun m : ℕ => (1 / ((m : ℝ) ^ 2)) / w.re) :=
      hasSum_zeta_two.summable.div_const w.re
    rw [← 𝔸                            
      (fun m => div_nonneg (by positivity) hw.le) hsumR]
    exact 𝔹                    
  rw [𝔵                           hmeas htsum_ne_top]
  have hterm_int : ∀ m : ℕ, ∫ t in Set.Ioi (0 : ℝ), f m t =
      w⁻¹ * (-((-1 : ℂ) ^ m) * 𝒜           (Complex.I * (m : ℂ) * (φ : ℂ)) / ((m : ℂ) ^ 2)) := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp [f]
    · have hmC : (m : ℂ) ≠ 0 := 𝓑.mpr                hm
      have hrewrite : (fun t : ℝ => f m t) =
          (fun t : ℝ => (-((-1 : ℂ) ^ m) * 𝒜           (Complex.I * (m : ℂ) * (φ : ℂ)) / (m : ℂ)) *
            𝒜           (-(t : ℂ) * ((m : ℂ) * w))) := by
        ext t
        simp only [f]
        rw [neg_pow, ← 𝓗                  ]
        have hexp : (m : ℂ) * (-(t : ℂ) * w + Complex.I * (φ : ℂ)) =
            Complex.I * (m : ℂ) * (φ : ℂ) + -(t : ℂ) * ((m : ℂ) * w) := by ring
        rw [hexp, 𝒻              ]
        ring
      rw [hrewrite, integral_const_mul]
      have hre : 0 < ((m : ℂ) * w).re := by
        have hmpos : (0 : ℝ) < (m : ℝ) := 𝔒.mpr            (𝔨                  hm)
        simpa using mul_pos hmpos hw
      rw [integral_Ioi_cexp_neg_mul hre]
      field_simp [hmC]
  simp_rw [hterm_int, tsum_mul_left]

private noncomputable def I_fn (φ : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (𝒦           (1 + 𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ))) +
     𝒦           (1 + 𝒜           (-(x : ℂ) - Complex.I * (φ : ℂ))))

private lemma one_add_exp_re_pos {x φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    1 ≤ (1 + 𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ))).re := by
  have hcos : 0 < 𝒬        φ := 𝔊                       (abs_lt.mp hφ)
  have hre : (1 + 𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ))).re =
      1 + 𝒢        (-x) * 𝒬        φ := by
    rw [𝓳             , 𝓲             , 𝓿             ]
    simp
  rw [hre]
  linarith [mul_pos (𝒽            (-x)) hcos]

private lemma log_one_add_exp_I_sub {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    𝒦           (1 + 𝒜           (Complex.I * (φ : ℂ))) -
      𝒦           (1 + 𝒜           (-(Complex.I * (φ : ℂ)))) = Complex.I * (φ : ℂ) := by
  have h1 : 1 + 𝒜           (Complex.I * (φ : ℂ)) =
      𝒜           (Complex.I * (φ : ℂ)) * (1 + 𝒜           (-(Complex.I * (φ : ℂ)))) := by
    rw [mul_add, mul_one, ← 𝒻              , add_neg_cancel, 𝓖               , add_comm]
  have hre_neg : 0 < (1 + 𝒜           (-(Complex.I * (φ : ℂ)))).re := by
    have := one_add_exp_re_pos (x := 0) (φ := -φ) (by simpa using hφ)
    simp only [𝒹                  , neg_zero, zero_add, 𝓣                 , mul_neg] at this
    linarith
  have hne : 1 + 𝒜           (-(Complex.I * (φ : ℂ))) ≠ 0 := by
    intro h; rw [h] at hre_neg; simp at hre_neg
  have harg : |(1 + 𝒜           (-(Complex.I * (φ : ℂ)))).arg| < Real.pi / 2 :=
    𝕛.mpr                                 (Or.inl hre_neg)
  have him_lo : -Real.pi < (Complex.I * (φ : ℂ) + 𝒦           (1 + 𝒜           (-(Complex.I * (φ : ℂ))))).im := by
    rw [𝔀             , 𝔩             ]
    have h1im : (Complex.I * (φ : ℂ)).im = φ := by simp
    rw [h1im]
    linarith [(abs_lt.mp hφ).1, (abs_lt.mp harg).1]
  have him_hi : (Complex.I * (φ : ℂ) + 𝒦           (1 + 𝒜           (-(Complex.I * (φ : ℂ))))).im ≤ Real.pi := by
    rw [𝔀             , 𝔩             ]
    have h1im : (Complex.I * (φ : ℂ)).im = φ := by simp
    rw [h1im]
    linarith [(abs_lt.mp hφ).2, (abs_lt.mp harg).2]
  have hlog : 𝒦           (1 + 𝒜           (Complex.I * (φ : ℂ))) =
      Complex.I * (φ : ℂ) + 𝒦           (1 + 𝒜           (-(Complex.I * (φ : ℂ)))) := by
    conv_lhs => rw [h1, ← 𝔥               hne, ← 𝒻              ]
    exact 𝕓               him_lo him_hi
  rw [hlog, add_sub_cancel_right]

private lemma norm_log_one_add_le_two_mul {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖𝒦           (1 + z)‖ ≤ 2 * ‖z‖ := by
  have hz1 : ‖z‖ < 1 := by linarith
  have h1 := 𝕍                           hz1
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hsq : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ := by
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    have h2 : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤ ‖z‖ ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    nlinarith
  linarith

private lemma hasDerivAt_clog_real {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hslit : f x ∈ 𝓊                ) :
    HasDerivAt (fun t => 𝒦           (f t)) (f' / f x) x := by
  have hlog := (𝕕                      hslit).hasFDerivAt.restrictScalars ℝ
  have hcomp := (hlog.comp x hf.hasFDerivAt).hasDerivAt
  have hval : f' * (f x)⁻¹ = f' / f x := by rw [div_eq_mul_inv]
  exact (by simpa [𝓛                ] using hcomp : HasDerivAt (fun t => 𝒦           (f t)) (f' * (f x)⁻¹) x).congr_deriv hval

private lemma integrableOn_log_one_add_exp_w {w : ℂ} (hw : 0 < w.re) {φ : ℝ}
    (hφ : |φ| < Real.pi / 2)
    (hslit : ∀ x ∈ Set.Ioi (0 : ℝ), 1 + 𝒜           (-(x : ℂ) * w + Complex.I * (φ : ℂ)) ∈ 𝓊                ) :
    IntegrableOn (fun x : ℝ => 𝒦           (1 + 𝒜           (-(x : ℂ) * w + Complex.I * (φ : ℂ))))
      (Set.Ioi 0) volume := by
  let a : ℝ := 1 / w.re
  have ha : 0 < a := one_div_pos.mpr hw
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := (𝓩                        ha.le).symm
  rw [hsplit, integrableOn_union]
  constructor
  · have hcont : ContinuousOn (fun x : ℝ =>
        𝒦           (1 + 𝒜           (-(x : ℂ) * w + Complex.I * (φ : ℂ)))) (Set.Icc 0 a) := by
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      have harg_slit : 1 + 𝒜           (-(x : ℂ) * w + Complex.I * (φ : ℂ)) ∈ 𝓊                 := by
        by_cases hx0 : x = 0
        · subst hx0
          have := one_add_exp_re_pos (x := 0) hφ
          simp only [𝒹                  , neg_zero, zero_mul, zero_add] at this ⊢
          exact Or.inl (by linarith)
        · exact hslit x (lt_of_le_of_ne hx.1 (Ne.symm hx0))
      exact (continuousAt_const.add
        (𝒯.continuousAt.comp                     
          (((𝒩.continuousAt.neg                        ).mul continuousAt_const).add continuousAt_const))).clog
        harg_slit
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · have hbase : IntegrableOn (fun x : ℝ => 2 * 𝒢        (-w.re * x)) (Set.Ioi a) volume :=
      (integrableOn_exp_mul_Ioi (by linarith) a).const_mul 2
    refine hbase.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      exact (continuousAt_const.add
        (𝒯.continuousAt.comp                     
          (((𝒩.continuousAt.neg                        ).mul continuousAt_const).add continuousAt_const))).clog
        (hslit x (lt_trans ha hx))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxa : a < x := hx
      have hnorm : ‖𝒜           (-(x : ℂ) * w + Complex.I * (φ : ℂ))‖ = 𝒢        (-w.re * x) := by
        rw [𝒳               ]
        have : (-(x : ℂ) * w + Complex.I * (φ : ℂ)).re = -w.re * x := by simp [mul_comm]
        rw [this]
      have hle : ‖𝒜           (-(x : ℂ) * w + Complex.I * (φ : ℂ))‖ ≤ 1 / 2 := by
        rw [hnorm]
        have h1 : -w.re * x ≤ -1 := by
          have : 1 < w.re * x := by
            have hxa' : 1 / w.re < x := hxa
            rwa [div_lt_iff₀ hw, mul_comm] at hxa'
          linarith
        have he : (2 : ℝ) ≤ 𝒢        1 := by linarith [𝓏                   (1 : ℝ)]
        calc 𝒢        (-w.re * x) ≤ 𝒢        (-1) := 𝓂.mpr               h1
          _ = (𝒢        1)⁻¹ := 𝓒            1
          _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) he
      calc ‖𝒦           (1 + 𝒜           (-(x : ℂ) * w + Complex.I * (φ : ℂ)))‖
          ≤ 2 * ‖𝒜           (-(x : ℂ) * w + Complex.I * (φ : ℂ))‖ :=
            norm_log_one_add_le_two_mul hle
        _ = 2 * 𝒢        (-w.re * x) := by rw [hnorm]

private lemma hasDerivAt_I_fn {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    HasDerivAt I_fn (-(φ : ℂ)) φ := by
  let F : ℝ → ℝ → ℂ := fun y x =>
    𝒦           (1 + 𝒜           (-(x : ℂ) + Complex.I * (y : ℂ))) +
    𝒦           (1 + 𝒜           (-(x : ℂ) - Complex.I * (y : ℂ)))
  let F' : ℝ → ℝ → ℂ := fun y x =>
    Complex.I * 𝒜           (-(x : ℂ) + Complex.I * (y : ℂ)) /
      (1 + 𝒜           (-(x : ℂ) + Complex.I * (y : ℂ))) -
    Complex.I * 𝒜           (-(x : ℂ) - Complex.I * (y : ℂ)) /
      (1 + 𝒜           (-(x : ℂ) - Complex.I * (y : ℂ)))
  have hslit_plus : ∀ (y : ℝ), |y| < Real.pi / 2 → ∀ x : ℝ,
      1 + 𝒜           (-(x : ℂ) + Complex.I * (y : ℂ)) ∈ 𝓊                 :=
    fun y hy x => Or.inl (by linarith [one_add_exp_re_pos (x := x) hy])
  have hslit_minus : ∀ (y : ℝ), |y| < Real.pi / 2 → ∀ x : ℝ,
      1 + 𝒜           (-(x : ℂ) - Complex.I * (y : ℂ)) ∈ 𝓊                 := by
    intro y hy x
    have := one_add_exp_re_pos (x := x) (φ := -y) (by simpa using hy)
    have heq : -(x : ℂ) + Complex.I * ((-y : ℝ) : ℂ) = -(x : ℂ) - Complex.I * (y : ℂ) := by
      push_cast; ring
    rw [heq] at this
    exact Or.inl (by linarith)
  have hnorm_plus : ∀ (y : ℝ), |y| < Real.pi / 2 → ∀ x : ℝ,
      1 ≤ ‖1 + 𝒜           (-(x : ℂ) + Complex.I * (y : ℂ))‖ := fun y hy x =>
    le_trans (one_add_exp_re_pos (x := x) hy) (𝓇                  _)
  have hnorm_minus : ∀ (y : ℝ), |y| < Real.pi / 2 → ∀ x : ℝ,
      1 ≤ ‖1 + 𝒜           (-(x : ℂ) - Complex.I * (y : ℂ))‖ := by
    intro y hy x
    have := one_add_exp_re_pos (x := x) (φ := -y) (by simpa using hy)
    have heq : -(x : ℂ) + Complex.I * ((-y : ℝ) : ℂ) = -(x : ℂ) - Complex.I * (y : ℂ) := by
      push_cast; ring
    rw [heq] at this
    exact le_trans this (𝓇                  _)
  let s : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hs : s ∈ 𝓝 φ := IsOpen.mem_nhds isOpen_Ioo (abs_lt.mp hφ)
  have hF_meas : ∀ᶠ y in 𝓝 φ, AEStronglyMeasurable (F y) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [hs] with y hy
    have hy' : |y| < Real.pi / 2 := abs_lt.mpr hy
    refine Continuous.aestronglyMeasurable ?_
    refine (Continuous.clog ?_ (hslit_plus y hy')).add (Continuous.clog ?_ (hslit_minus y hy'))
    · exact continuous_const.add
        (𝒯.comp                      ((𝒩.neg                        ).add continuous_const))
    · exact continuous_const.add
        (𝒯.comp                      ((𝒩.neg                        ).sub continuous_const))
  have hF_int : Integrable (F φ) (volume.restrict (Set.Ioi 0)) := by
    have h1 := integrableOn_log_one_add_exp_w (w := 1) (by simp) hφ
      (fun x _ => by simpa using hslit_plus φ hφ x)
    have h2 := integrableOn_log_one_add_exp_w (w := 1) (by simp) (φ := -φ) (by simpa using hφ)
      (fun x _ => by
        have := hslit_minus φ hφ x
        convert this using 2
        push_cast; ring)
    have h2' : IntegrableOn (fun x : ℝ => 𝒦           (1 + 𝒜           (-(x : ℂ) - Complex.I * (φ : ℂ))))
        (Set.Ioi 0) volume := by
      convert h2 using 1
      ext x; congr 2; push_cast; ring
    have h1' : IntegrableOn (fun x : ℝ => 𝒦           (1 + 𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ))))
        (Set.Ioi 0) volume := by
      convert h1 using 1
      ext x; congr 2; ring
    exact h1'.add h2'
  have hF'_meas : AEStronglyMeasurable (F' φ) (volume.restrict (Set.Ioi 0)) := by
    refine Continuous.aestronglyMeasurable ?_
    have hne1 : ∀ x : ℝ, 1 + 𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ)) ≠ 0 :=
      fun x => 𝓉                         (hslit_plus φ hφ x)
    have hne2 : ∀ x : ℝ, 1 + 𝒜           (-(x : ℂ) - Complex.I * (φ : ℂ)) ≠ 0 :=
      fun x => 𝓉                         (hslit_minus φ hφ x)
    refine ((continuous_const.mul (𝒯.comp                     
      ((𝒩.neg                        ).add continuous_const))).div
      (continuous_const.add (𝒯.comp                     
        ((𝒩.neg                        ).add continuous_const))) hne1).sub
      ((continuous_const.mul (𝒯.comp                     
        ((𝒩.neg                        ).sub continuous_const))).div
      (continuous_const.add (𝒯.comp                     
        ((𝒩.neg                        ).sub continuous_const))) hne2)
  have h_bound : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ y ∈ s,
      ‖F' y x‖ ≤ 2 * 𝒢        (-x) := by
    filter_upwards with x y hy
    have hy' : |y| < Real.pi / 2 := abs_lt.mpr hy
    have h1 : ‖Complex.I * 𝒜           (-(x : ℂ) + Complex.I * (y : ℂ)) /
        (1 + 𝒜           (-(x : ℂ) + Complex.I * (y : ℂ)))‖ ≤ 𝒢        (-x) := by
      rw [norm_div, norm_mul, 𝓜             , one_mul, 𝒳               ]
      have hre : (-(x : ℂ) + Complex.I * (y : ℂ)).re = -x := by simp
      rw [hre]
      exact div_le_self (𝒿               _) (hnorm_plus y hy' x)
    have h2 : ‖Complex.I * 𝒜           (-(x : ℂ) - Complex.I * (y : ℂ)) /
        (1 + 𝒜           (-(x : ℂ) - Complex.I * (y : ℂ)))‖ ≤ 𝒢        (-x) := by
      rw [norm_div, norm_mul, 𝓜             , one_mul, 𝒳               ]
      have hre : (-(x : ℂ) - Complex.I * (y : ℂ)).re = -x := by simp
      rw [hre]
      exact div_le_self (𝒿               _) (hnorm_minus y hy' x)
    calc ‖F' y x‖ ≤ _ + _ := norm_sub_le _ _
      _ ≤ 𝒢        (-x) + 𝒢        (-x) := add_le_add h1 h2
      _ = 2 * 𝒢        (-x) := by ring
  have hbound_int : Integrable (fun x : ℝ => 2 * 𝒢        (-x)) (volume.restrict (Set.Ioi 0)) := by
    have := (integrableOn_exp_mul_Ioi (a := -1) (by linarith) 0).const_mul 2
    convert this using 1
    ext x; simp
  have h_diff : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ y ∈ s,
      HasDerivAt (fun z => F z x) (F' y x) y := by
    filter_upwards with x y hy
    have hy' : |y| < Real.pi / 2 := abs_lt.mpr hy
    have hd1 : HasDerivAt (fun z : ℝ => 1 + 𝒜           (-(x : ℂ) + Complex.I * (z : ℂ)))
        (𝒜           (-(x : ℂ) + Complex.I * (y : ℂ)) * Complex.I) y := by
      have ha : HasDerivAt (fun z : ℝ => -(x : ℂ) + Complex.I * (z : ℂ)) Complex.I y := by
        simpa using ((𝒷.hasDerivAt                 (x := y)).const_mul Complex.I).const_add (-(x : ℂ))
      simpa using ha.cexp.const_add (1 : ℂ)
    have hd2 : HasDerivAt (fun z : ℝ => 1 + 𝒜           (-(x : ℂ) - Complex.I * (z : ℂ)))
        (𝒜           (-(x : ℂ) - Complex.I * (y : ℂ)) * (-Complex.I)) y := by
      have ha : HasDerivAt (fun z : ℝ => -(x : ℂ) - Complex.I * (z : ℂ)) (-Complex.I) y := by
        have h := ((𝒷.hasDerivAt                 (x := y)).const_mul Complex.I).const_sub (-(x : ℂ))
        simpa using h
      simpa using ha.cexp.const_add (1 : ℂ)
    have hlog1 := hasDerivAt_clog_real hd1 (hslit_plus y hy' x)
    have hlog2 := hasDerivAt_clog_real hd2 (hslit_minus y hy' x)
    have hval : 𝒜           (-(x : ℂ) + Complex.I * (y : ℂ)) * Complex.I /
        (1 + 𝒜           (-(x : ℂ) + Complex.I * (y : ℂ))) +
        𝒜           (-(x : ℂ) - Complex.I * (y : ℂ)) * -Complex.I /
        (1 + 𝒜           (-(x : ℂ) - Complex.I * (y : ℂ))) = F' y x := by
      simp only [F']; ring
    exact (hlog1.add hlog2).congr_deriv hval
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff).2
  -- Now evaluate ∫_{Ioi 0} F' φ x dx = -(φ : ℂ) via FTC on Ioi 0!
  let G : ℝ → ℂ := fun x =>
    -Complex.I * (𝒦           (1 + 𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ))) -
      𝒦           (1 + 𝒜           (-(x : ℂ) - Complex.I * (φ : ℂ))))
  have hG_cont : ContinuousWithinAt G (Set.Ici 0) 0 := by
    refine Continuous.continuousWithinAt ?_
    refine continuous_const.mul ((Continuous.clog ?_ (hslit_plus φ hφ)).sub
      (Continuous.clog ?_ (hslit_minus φ hφ)))
    · exact continuous_const.add
        (𝒯.comp                      ((𝒩.neg                        ).add continuous_const))
    · exact continuous_const.add
        (𝒯.comp                      ((𝒩.neg                        ).sub continuous_const))
  have hG_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt G (F' φ x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => 1 + 𝒜           (-(t : ℂ) + Complex.I * (φ : ℂ)))
        (𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ)) * (-1)) x := by
      have ha : HasDerivAt (fun t : ℝ => -(t : ℂ) + Complex.I * (φ : ℂ)) (-1) x := by
        simpa using (𝒷.hasDerivAt                 (x := x)).neg.add_const (Complex.I * (φ : ℂ))
      simpa using ha.cexp.const_add (1 : ℂ)
    have h2 : HasDerivAt (fun t : ℝ => 1 + 𝒜           (-(t : ℂ) - Complex.I * (φ : ℂ)))
        (𝒜           (-(x : ℂ) - Complex.I * (φ : ℂ)) * (-1)) x := by
      have ha : HasDerivAt (fun t : ℝ => -(t : ℂ) - Complex.I * (φ : ℂ)) (-1) x := by
        simpa using (𝒷.hasDerivAt                 (x := x)).neg.sub_const (Complex.I * (φ : ℂ))
      simpa using ha.cexp.const_add (1 : ℂ)
    have hd := ((hasDerivAt_clog_real h1 (hslit_plus φ hφ x)).sub
      (hasDerivAt_clog_real h2 (hslit_minus φ hφ x))).const_mul (-Complex.I)
    have hval : -Complex.I *
        (𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ)) * -1 /
          (1 + 𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ))) -
         𝒜           (-(x : ℂ) - Complex.I * (φ : ℂ)) * -1 /
          (1 + 𝒜           (-(x : ℂ) - Complex.I * (φ : ℂ)))) = F' φ x := by
      simp only [F']; ring
    exact hd.congr_deriv hval
  have hF'_int : IntegrableOn (F' φ) (Set.Ioi 0) volume :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
      hF'_meas h_bound hbound_int h_diff).1
  have hG_tend : Tendsto G atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun x : ℝ => 𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun x : ℝ => ‖𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ))‖) =
          (fun x : ℝ => 𝒢        (-x)) := by
        ext x; rw [𝒳               ]; simp
      rw [this]
      exact 𝓯.comp                      tendsto_neg_atTop_atBot
    have hexp1 : Tendsto (fun x : ℝ => 𝒜           (-(x : ℂ) - Complex.I * (φ : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun x : ℝ => ‖𝒜           (-(x : ℂ) - Complex.I * (φ : ℂ))‖) =
          (fun x : ℝ => 𝒢        (-x)) := by
        ext x; rw [𝒳               ]; simp
      rw [this]
      exact 𝓯.comp                      tendsto_neg_atTop_atBot
    have hlog1 : Tendsto (fun x : ℝ => 𝒦           (1 + 𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 1 + 𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hexp0
      have hcont : ContinuousAt 𝒦           1 := continuousAt_id.clog (by simp)
      simpa [𝓛                ] using hcont.tendsto.comp h1
    have hlog2 : Tendsto (fun x : ℝ => 𝒦           (1 + 𝒜           (-(x : ℂ) - Complex.I * (φ : ℂ))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 1 + 𝒜           (-(x : ℂ) - Complex.I * (φ : ℂ))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hexp1
      have hcont : ContinuousAt 𝒦           1 := continuousAt_id.clog (by simp)
      simpa [𝓛                ] using hcont.tendsto.comp h1
    simpa [G] using (hlog1.sub hlog2).const_mul (-Complex.I)
  have hint_eval := 𝓠                                                   hG_cont hG_deriv hF'_int hG_tend
  have hG0 : 0 - G 0 = -(φ : ℂ) := by
    simp only [G, 𝒹                  , neg_zero, zero_add, zero_sub]
    rw [log_one_add_exp_I_sub hφ, neg_mul, neg_neg]
    calc Complex.I * (Complex.I * (φ : ℂ)) = Complex.I ^ 2 * (φ : ℂ) := by ring
      _ = -(φ : ℂ) := by rw [𝔮           ]; ring
  rw [hG0] at hint_eval
  rw [hint_eval] at hderiv
  exact hderiv

private lemma I_fn_eq {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    I_fn φ = ((Real.pi ^ 2 / 6 - φ ^ 2 / 2 : ℝ) : ℂ) := by
  let H : ℝ → ℂ := fun y => I_fn y + ((y : ℂ) ^ 2 / 2)
  have hH_deriv : ∀ y ∈ 𝓭        0 φ, HasDerivAt H 0 y := by
    intro y hy
    have hy' : |y| < Real.pi / 2 := by
      rw [𝔐           ] at hy
      rcases abs_lt.mp hφ with ⟨hlo, hhi⟩
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_lt.mpr ⟨by linarith [𝒱          ], by linarith⟩
      · exact abs_lt.mpr ⟨by linarith, by linarith [𝒱          ]⟩
    have h1 := hasDerivAt_I_fn hy'
    have h2 : HasDerivAt (fun z : ℝ => (z : ℂ) ^ 2 / 2) (y : ℂ) y := by
      have hp := (𝒷.hasDerivAt                 (x := y)).pow 2
      have hd := hp.div_const (2 : ℂ)
      have hval : (2 : ℕ) * ((y : ℂ) ^ (2 - 1)) * (1 : ℂ) / 2 = (y : ℂ) := by push_cast; ring
      exact (by simpa using hd : HasDerivAt (fun z : ℝ => (z : ℂ) ^ 2 / 2)
        ((2 : ℕ) * ((y : ℂ) ^ (2 - 1)) * (1 : ℂ) / 2) y).congr_deriv hval
    exact (h1.add h2).congr_deriv (by ring)
  have hH_const : H φ = H 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
      (intervalIntegrable_const (c := (0 : ℂ)))
    simp only [intervalIntegral.integral_zero] at h
    exact (sub_eq_zero.mp h.symm)
  have hI0 : I_fn 0 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    unfold I_fn
    have h0 : IntegrableOn (fun x : ℝ => 𝒦           (1 + 𝒜           (-(x : ℂ))))
        (Set.Ioi 0) volume := by
      have := integrableOn_log_one_add_exp_w (w := 1) (φ := 0) (by simp)
        (by simp [𝒱          ]) (fun x _ => by
          have h := one_add_exp_re_pos (x := x) (φ := 0) (by simp [𝒱          ])
          simp only [𝒹                  , mul_zero, add_zero] at h
          exact Or.inl (by simpa using (by linarith : (0 : ℝ) < (1 + 𝒜           (-(x : ℂ))).re)))
      simpa using this
    have hpair : (fun x : ℝ =>
        𝒦           (1 + 𝒜           (-(x : ℂ) + Complex.I * (0 : ℂ))) +
        𝒦           (1 + 𝒜           (-(x : ℂ) - Complex.I * (0 : ℂ)))) =
      (fun x : ℝ => 𝒦           (1 + 𝒜           (-(x : ℂ))) +
        𝒦           (1 + 𝒜           (-(x : ℂ)))) := by
      ext x; simp
    rw [show ((0 : ℝ) : ℂ) = 0 from 𝒹                  , hpair, integral_add h0 h0]
    have hsingle := integral_Ioi_log_one_add_exp (w := 1) (by simp) 0
    simp only [mul_one, 𝒹                  , mul_zero, add_zero, inv_one, one_mul,
      𝓖               ] at hsingle
    rw [hsingle]
    have htsum : (∑' m : ℕ, -((-1 : ℂ) ^ m) / ((m : ℂ) ^ 2)) = ((Real.pi ^ 2 / 12 : ℝ) : ℂ) := by
      have hR := hasSum_alt_zeta_two
      have hC : HasSum (fun m : ℕ => ((-((-1 : ℝ) ^ m) / ((m : ℝ) ^ 2) : ℝ) : ℂ))
          ((Real.pi ^ 2 / 12 : ℝ) : ℂ) :=
        hR.map 𝒷                 𝒩                        
      have heq : (fun m : ℕ => ((-((-1 : ℝ) ^ m) / ((m : ℝ) ^ 2) : ℝ) : ℂ)) =
          (fun m : ℕ => -((-1 : ℂ) ^ m) / ((m : ℂ) ^ 2)) := by
        ext m; push_cast; ring
      rw [heq] at hC
      exact hC.tsum_eq
    rw [htsum]
    push_cast; ring
  have hsub : I_fn φ = I_fn 0 - ((φ : ℂ) ^ 2 / 2) := by
    have : I_fn φ + (φ : ℂ) ^ 2 / 2 = I_fn 0 + (0 : ℂ) ^ 2 / 2 := hH_const
    linear_combination this
  rw [hsub, hI0]
  push_cast; ring

private lemma integral_Ioi_log_pair {w : ℂ} (hw : 0 < w.re) {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    (∫ t in Set.Ioi (0 : ℝ), 𝒦           (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ)))) +
    (∫ t in Set.Ioi (0 : ℝ), 𝒦           (1 + 𝒜           (-(t : ℂ) * w - Complex.I * (φ : ℂ)))) =
      ((Real.pi ^ 2 / 6 - φ ^ 2 / 2 : ℝ) : ℂ) / w := by
  have h1 := integral_Ioi_log_one_add_exp hw φ
  have h2 := integral_Ioi_log_one_add_exp hw (-φ)
  have h2' : ∫ t in Set.Ioi (0 : ℝ), 𝒦           (1 + 𝒜           (-(t : ℂ) * w - Complex.I * (φ : ℂ))) =
      w⁻¹ * ∑' m : ℕ, -((-1 : ℂ) ^ m) * 𝒜           (Complex.I * (m : ℂ) * ((-φ : ℝ) : ℂ)) / ((m : ℂ) ^ 2) := by
    convert h2 using 2
    ext t; congr 2; push_cast; ring
  rw [h1, h2', ← mul_add]
  have h1_one := integral_Ioi_log_one_add_exp (w := 1) (by simp) φ
  have h2_one := integral_Ioi_log_one_add_exp (w := 1) (by simp) (-φ)
  have hI_split : I_fn φ =
      (∫ x in Set.Ioi (0 : ℝ), 𝒦           (1 + 𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ)))) +
      (∫ x in Set.Ioi (0 : ℝ), 𝒦           (1 + 𝒜           (-(x : ℂ) - Complex.I * (φ : ℂ)))) := by
    unfold I_fn
    have hint1 : IntegrableOn (fun x : ℝ => 𝒦           (1 + 𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ))))
        (Set.Ioi 0) volume := by
      have := integrableOn_log_one_add_exp_w (w := 1) (by simp) hφ
        (fun x _ => Or.inl (by
          have := one_add_exp_re_pos (x := x) hφ
          simp only [mul_one] at *
          linarith))
      simpa using this
    have hint2 : IntegrableOn (fun x : ℝ => 𝒦           (1 + 𝒜           (-(x : ℂ) - Complex.I * (φ : ℂ))))
        (Set.Ioi 0) volume := by
      have hneg := integrableOn_log_one_add_exp_w (w := 1) (by simp) (φ := -φ) (by simpa using hφ)
        (fun x _ => Or.inl (by
          have := one_add_exp_re_pos (x := x) (φ := -φ) (by simpa using hφ)
          simp only [mul_one] at *
          linarith))
      convert hneg using 1
      ext x; congr 2; push_cast; ring
    exact integral_add hint1 hint2
  have hsum_eq :
      (∑' m : ℕ, -((-1 : ℂ) ^ m) * 𝒜           (Complex.I * (m : ℂ) * (φ : ℂ)) / ((m : ℂ) ^ 2)) +
      (∑' m : ℕ, -((-1 : ℂ) ^ m) * 𝒜           (Complex.I * (m : ℂ) * ((-φ : ℝ) : ℂ)) / ((m : ℂ) ^ 2)) =
      ((Real.pi ^ 2 / 6 - φ ^ 2 / 2 : ℝ) : ℂ) := by
    rw [← I_fn_eq hφ, hI_split]
    have h1o : ∫ x in Set.Ioi (0 : ℝ), 𝒦           (1 + 𝒜           (-(x : ℂ) + Complex.I * (φ : ℂ))) =
        ∑' m : ℕ, -((-1 : ℂ) ^ m) * 𝒜           (Complex.I * (m : ℂ) * (φ : ℂ)) / ((m : ℂ) ^ 2) := by
      simpa using h1_one
    have h2o : ∫ x in Set.Ioi (0 : ℝ), 𝒦           (1 + 𝒜           (-(x : ℂ) - Complex.I * (φ : ℂ))) =
        ∑' m : ℕ, -((-1 : ℂ) ^ m) * 𝒜           (Complex.I * (m : ℂ) * ((-φ : ℝ) : ℂ)) / ((m : ℂ) ^ 2) := by
      have : (fun x : ℝ => 𝒦           (1 + 𝒜           (-(x : ℂ) - Complex.I * (φ : ℂ)))) =
          (fun x : ℝ => 𝒦           (1 + 𝒜           (-(x : ℂ) * 1 + Complex.I * ((-φ : ℝ) : ℂ)))) := by
        ext x; congr 2; push_cast; ring
      rw [this]
      simpa using h2_one
    rw [h1o, h2o]
  rw [hsum_eq, mul_comm, ← div_eq_mul_inv]

/-! ### Section 3: Midpoint & trapezoidal Euler-Maclaurin bounds and local expansion -/

private lemma norm_sub_linear_le_of_second_deriv_le {f f' f'' : ℝ → ℂ} {a b c M : ℝ}
    (hc : c ∈ Set.Icc a b) (hM : 0 ≤ M)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hbd : ∀ x ∈ Set.Icc a b, ‖f'' x‖ ≤ M) :
    ∀ x ∈ Set.Icc a b, ‖f x - f c - f' c * ((x - c : ℝ) : ℂ)‖ ≤ M * |x - c| ^ 2 := by
  have hf'_lip : ∀ t ∈ Set.Icc a b, ‖f' t - f' c‖ ≤ M * |t - c| := by
    intro t ht
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hf' y hy).hasDerivWithinAt) hbd (convex_Icc a b) hc ht
    simpa [𝒴               ] using h
  intro x hx
  let g : ℝ → ℂ := fun t => f t - f' c * (t : ℂ)
  have hg_sub : 𝓭        c x ⊆ Set.Icc a b := by
    intro t ht
    rw [𝔐           ] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans hc.1 h1, le_trans h2 hx.2⟩
    · exact ⟨le_trans hx.1 h1, le_trans h2 hc.2⟩
  have hg_deriv : ∀ t ∈ 𝓭        c x, HasDerivWithinAt g (f' t - f' c) (𝓭        c x) t := by
    intro t ht
    have h1 := hf t (hg_sub ht)
    have h2 : HasDerivAt (fun y : ℝ => f' c * (y : ℂ)) (f' c) t := by
      simpa using (𝒷.hasDerivAt                 (x := t)).const_mul (f' c)
    exact (h1.sub h2).hasDerivWithinAt
  have hg_bd : ∀ t ∈ 𝓭        c x, ‖f' t - f' c‖ ≤ M * |x - c| := by
    intro t ht
    have h1 := hf'_lip t (hg_sub ht)
    have htc : |t - c| ≤ |x - c| := by
      rw [𝔐           ] at ht
      rcases ht with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left htc hM)
  have hres := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hg_bd (convex_uIcc c x) Set.left_mem_uIcc Set.right_mem_uIcc
  have hg_eq : g x - g c = f x - f c - f' c * ((x - c : ℝ) : ℂ) := by
    simp only [g, 𝔖                 ]; ring
  rw [hg_eq, 𝒴               ] at hres
  calc ‖f x - f c - f' c * ((x - c : ℝ) : ℂ)‖ ≤ M * |x - c| * |x - c| := hres
    _ = M * |x - c| ^ 2 := by ring

private lemma norm_integral_sub_midpoint_le {f f' f'' : ℝ → ℂ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hbd : ∀ x ∈ Set.Icc a b, ‖f'' x‖ ≤ M) :
    ‖(∫ x in a..b, f x) - ((b - a : ℝ) : ℂ) * f ((a + b) / 2)‖ ≤ M * (b - a) ^ 3 := by
  let c : ℝ := (a + b) / 2
  have hc : c ∈ Set.Icc a b := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hcont : ContinuousOn f (𝓭        a b) := by
    rw [𝔅              hab]
    exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hf_int : IntervalIntegrable f volume a b := hcont.intervalIntegrable
  have hlin2_int : IntervalIntegrable (fun x : ℝ => f' c * ((x - c : ℝ) : ℂ)) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact continuous_const.mul (𝒩.comp                         (continuous_id.sub continuous_const))
  have hlin_int : IntervalIntegrable (fun x : ℝ => f c + f' c * ((x - c : ℝ) : ℂ)) volume a b :=
    intervalIntegrable_const.add hlin2_int
  have hlin_eval : ∫ x in a..b, (f c + f' c * ((x - c : ℝ) : ℂ)) = ((b - a : ℝ) : ℂ) * f c := by
    have h0 : ∫ x in a..b, ((x - c : ℝ) : ℂ) = 0 := by
      have hd : ∀ x ∈ 𝓭        a b,
          HasDerivAt (fun t : ℝ => ((t - c : ℝ) : ℂ) ^ 2 / 2) ((x - c : ℝ) : ℂ) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => ((t - c : ℝ) : ℂ)) 1 x := by
          have := (𝒷.hasDerivAt                 (x := x)).sub_const (c : ℂ)
          simpa [𝔖                 ] using this
        have h2 := (h1.pow 2).div_const (2 : ℂ)
        exact h2.congr_deriv (by push_cast; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable
          (𝒩.comp                         (continuous_id.sub continuous_const)) a b)]
      have hsq : ((b - c : ℝ) : ℂ) ^ 2 = ((a - c : ℝ) : ℂ) ^ 2 := by
        have : (b - c : ℝ) = -(a - c : ℝ) := by simp only [c]; ring
        rw [this, 𝓣                 , neg_sq]
      rw [hsq, sub_self]
    rw [intervalIntegral.integral_add intervalIntegrable_const hlin2_int,
      intervalIntegral.integral_const, 𝔘                ,
      intervalIntegral.integral_const_mul, h0, mul_zero, add_zero]
  have hdiff : (∫ x in a..b, f x) - ((b - a : ℝ) : ℂ) * f c =
      ∫ x in a..b, (f x - (f c + f' c * ((x - c : ℝ) : ℂ))) := by
    rw [← hlin_eval, ← intervalIntegral.integral_sub hf_int hlin_int]
  rw [hdiff]
  have hquad := norm_sub_linear_le_of_second_deriv_le hc hM hf hf' hbd
  have hpt : ∀ x ∈ 𝔶        a b,
      ‖f x - (f c + f' c * ((x - c : ℝ) : ℂ))‖ ≤ M * (b - a) ^ 2 := by
    intro x hx
    rw [𝔄              hab] at hx
    have hxIcc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
    have h1 := hquad x hxIcc
    have hxc : |x - c| ≤ b - a := by
      rw [abs_le]
      exact ⟨by simp only [c]; linarith [hxIcc.1], by simp only [c]; linarith [hxIcc.2]⟩
    have heq : f x - (f c + f' c * ((x - c : ℝ) : ℂ)) = f x - f c - f' c * ((x - c : ℝ) : ℂ) := by
      ring
    rw [heq]
    have hsq : |x - c| ^ 2 ≤ (b - a) ^ 2 := by nlinarith [abs_nonneg (x - c), hxc]
    calc ‖f x - f c - f' c * ((x - c : ℝ) : ℂ)‖ ≤ M * |x - c| ^ 2 := h1
      _ ≤ M * (b - a) ^ 2 := mul_le_mul_of_nonneg_left hsq hM
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at hint_bd
  calc ‖∫ x in a..b, (f x - (f c + f' c * ((x - c : ℝ) : ℂ)))‖
      ≤ M * (b - a) ^ 2 * (b - a) := hint_bd
    _ = M * (b - a) ^ 3 := by ring

private lemma norm_integral_sub_trapezoid_le {f f' f'' : ℝ → ℂ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hbd : ∀ x ∈ Set.Icc a b, ‖f'' x‖ ≤ M) :
    ‖(∫ x in a..b, f x) - (((b - a : ℝ) : ℂ) / 2) * (f a + f b)‖ ≤ 2 * M * (b - a) ^ 3 := by
  let c : ℝ := (a + b) / 2
  have hc : c ∈ Set.Icc a b := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hmid := norm_integral_sub_midpoint_le hab hM hf hf' hbd
  have hquad := norm_sub_linear_le_of_second_deriv_le hc hM hf hf' hbd
  have hqa := hquad a ⟨le_rfl, hab⟩
  have hqb := hquad b ⟨hab, le_rfl⟩
  have hac : |a - c| ≤ b - a := by
    rw [abs_le]; exact ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hbc : |b - c| ≤ b - a := by
    rw [abs_le]; exact ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hqa' : ‖f a - f c - f' c * ((a - c : ℝ) : ℂ)‖ ≤ M * (b - a) ^ 2 :=
    le_trans hqa (mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (a - c), hac]) hM)
  have hqb' : ‖f b - f c - f' c * ((b - c : ℝ) : ℂ)‖ ≤ M * (b - a) ^ 2 :=
    le_trans hqb (mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (b - c), hbc]) hM)
  have halg : ((b - a : ℝ) : ℂ) * f c - (((b - a : ℝ) : ℂ) / 2) * (f a + f b) =
      -((((b - a : ℝ) : ℂ) / 2) *
        ((f a - f c - f' c * ((a - c : ℝ) : ℂ)) + (f b - f c - f' c * ((b - c : ℝ) : ℂ)))) := by
    have hsum : ((a - c : ℝ) : ℂ) + ((b - c : ℝ) : ℂ) = 0 := by
      have : (a - c : ℝ) + (b - c : ℝ) = 0 := by simp only [c]; ring
      exact_mod_cast this
    linear_combination -(((b - a : ℝ) : ℂ) / 2 * f' c) * hsum
  have hdiff_bd : ‖((b - a : ℝ) : ℂ) * f c - (((b - a : ℝ) : ℂ) / 2) * (f a + f b)‖ ≤
      M * (b - a) ^ 3 := by
    rw [halg, norm_neg, norm_mul, norm_div, 𝒸                , 𝒴               ,
      abs_of_nonneg (by linarith : 0 ≤ b - a), show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    have htri := norm_add_le
      (f a - f c - f' c * ((a - c : ℝ) : ℂ)) (f b - f c - f' c * ((b - c : ℝ) : ℂ))
    have h2 : ‖(f a - f c - f' c * ((a - c : ℝ) : ℂ)) +
        (f b - f c - f' c * ((b - c : ℝ) : ℂ))‖ ≤ 2 * M * (b - a) ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith : 0 ≤ b - a) (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  have hsplit : (∫ x in a..b, f x) - (((b - a : ℝ) : ℂ) / 2) * (f a + f b) =
      ((∫ x in a..b, f x) - ((b - a : ℝ) : ℂ) * f c) +
      (((b - a : ℝ) : ℂ) * f c - (((b - a : ℝ) : ℂ) / 2) * (f a + f b)) := by ring
  rw [hsplit]
  exact le_trans (norm_add_le _ _) (by linarith)

private lemma local_slit_and_norm {ε θ φ t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (hθ : |θ| ≤ ε * (Real.pi / 8)) (hφ : |φ| ≤ Real.pi / 8) :
    let w : ℂ := (ε : ℂ) - Complex.I * (θ : ℂ)
    (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ)) ∈ 𝓊                ) ∧
    (1 / 2 : ℝ) ≤ ‖1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ))‖ := by
  intro w
  by_cases hte : t * ε ≤ 1
  · have hang : |t * θ + φ| < Real.pi / 2 := by
      have h1 : |t * θ| ≤ Real.pi / 8 := by
        rw [abs_mul, abs_of_nonneg ht]
        have h2 : t * |θ| ≤ t * (ε * (Real.pi / 8)) := mul_le_mul_of_nonneg_left hθ ht
        have h3 : t * (ε * (Real.pi / 8)) = (t * ε) * (Real.pi / 8) := by ring
        nlinarith [𝒱          ]
      calc |t * θ + φ| ≤ |t * θ| + |φ| := abs_add_le _ _
        _ ≤ Real.pi / 8 + Real.pi / 8 := add_le_add h1 hφ
        _ < Real.pi / 2 := by linarith [𝒱          ]
    have hre : (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ))).re =
        1 + 𝒢        (-t * ε) * 𝒬        (t * θ + φ) := by
      rw [𝓳             , 𝓲             , 𝓿             ]
      have hr : (-(t : ℂ) * w + Complex.I * (φ : ℂ)).re = -t * ε := by simp [w]
      have hi : (-(t : ℂ) * w + Complex.I * (φ : ℂ)).im = t * θ + φ := by simp [w]
      rw [hr, hi]
    have hcos : 0 < 𝒬        (t * θ + φ) := 𝔊                       (abs_lt.mp hang)
    have hre1 : (1 : ℝ) ≤ (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ))).re := by
      rw [hre]; linarith [mul_pos (𝒽            (-t * ε)) hcos]
    exact ⟨Or.inl (by linarith), le_trans (by norm_num) (le_trans hre1 (𝓇                  _))⟩
  · have hte' : 1 < t * ε := lt_of_not_ge hte
    have hnorm_e : ‖𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ))‖ ≤ 1 / 2 := by
      rw [𝒳               ]
      have hre : (-(t : ℂ) * w + Complex.I * (φ : ℂ)).re = -t * ε := by
        simp [w]
      rw [hre]
      have he : (2 : ℝ) ≤ 𝒢        1 := by linarith [𝓏                   (1 : ℝ)]
      calc 𝒢        (-t * ε) ≤ 𝒢        (-1) := 𝓂.mpr               (by linarith)
        _ = (𝒢        1)⁻¹ := 𝓒            1
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) he
    have hre_e : -(1 / 2 : ℝ) ≤ (𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ))).re := by
      have := 𝕚                      (𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ)))
      linarith [(abs_le.mp (le_trans this hnorm_e)).1]
    have hre : (1 / 2 : ℝ) ≤ (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ))).re := by
      rw [𝓳             , 𝓲             ]; linarith
    exact ⟨Or.inl (by linarith), le_trans hre (𝓇                  _)⟩

private lemma local_g_derivs {ε θ φ : ℝ} (hε : 0 < ε)
    (hθ : |θ| ≤ ε * (Real.pi / 8)) (hφ : |φ| ≤ Real.pi / 8) :
    let w : ℂ := (ε : ℂ) - Complex.I * (θ : ℂ)
    let g : ℝ → ℂ := fun t => 𝒦           (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ)))
    let g' : ℝ → ℂ := fun t =>
      -w * 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ)) /
        (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ)))
    let g'' : ℝ → ℂ := fun t =>
      w ^ 2 * 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ)) /
        (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ))) ^ 2
    (∀ t : ℝ, 0 ≤ t → HasDerivAt g (g' t) t) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt g' (g'' t) t) ∧
    (∀ t : ℝ, 0 ≤ t → ‖g'' t‖ ≤ 16 * ε ^ 2 * 𝒢        (-t * ε)) := by
  intro w g g' g''
  have hw_norm : ‖w‖ ≤ 2 * ε := by
    have h1 : ‖w‖ ≤ ‖(ε : ℂ)‖ + ‖Complex.I * (θ : ℂ)‖ := norm_sub_le _ _
    have h2 : ‖(ε : ℂ)‖ = ε := by rw [𝒸                , 𝒴               , abs_of_pos hε]
    have h3 : ‖Complex.I * (θ : ℂ)‖ = |θ| := by
      rw [norm_mul, 𝓜             , one_mul, 𝒸                , 𝒴               ]
    have hpi : Real.pi / 8 ≤ 1 := by linarith [𝔬              ]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hsn := local_slit_and_norm hε ht hθ hφ
    have ha : HasDerivAt (fun x : ℝ => -(x : ℂ) * w + Complex.I * (φ : ℂ)) (-w) t := by
      simpa using ((𝒷.hasDerivAt                 (x := t)).neg.mul_const w).add_const (Complex.I * (φ : ℂ))
    have he : HasDerivAt (fun x : ℝ => 1 + 𝒜           (-(x : ℂ) * w + Complex.I * (φ : ℂ)))
        (𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ)) * (-w)) t := by
      simpa using ha.cexp.const_add (1 : ℂ)
    exact (hasDerivAt_clog_real he hsn.1).congr_deriv (by simp only [g']; ring)
  · intro t ht
    have hsn := local_slit_and_norm hε ht hθ hφ
    have hne : 1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ)) ≠ 0 :=
      𝓉                         hsn.1
    have ha : HasDerivAt (fun x : ℝ => -(x : ℂ) * w + Complex.I * (φ : ℂ)) (-w) t := by
      simpa using ((𝒷.hasDerivAt                 (x := t)).neg.mul_const w).add_const (Complex.I * (φ : ℂ))
    have hnum : HasDerivAt (fun x : ℝ => -w * 𝒜           (-(x : ℂ) * w + Complex.I * (φ : ℂ)))
        (-w * (𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ)) * (-w))) t :=
      ha.cexp.const_mul (-w)
    have hden : HasDerivAt (fun x : ℝ => 1 + 𝒜           (-(x : ℂ) * w + Complex.I * (φ : ℂ)))
        (𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ)) * (-w)) t := by
      simpa using ha.cexp.const_add (1 : ℂ)
    exact (hnum.div hden hne).congr_deriv (by simp only [g'']; ring)
  · intro t ht
    have hsn := local_slit_and_norm hε ht hθ hφ
    simp only [g'', norm_div, norm_mul, norm_pow, 𝒳               ]
    have hre : (-(t : ℂ) * w + Complex.I * (φ : ℂ)).re = -t * ε := by simp [w]
    rw [hre]
    have hden_ge : (1 / 4 : ℝ) ≤ ‖1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ))‖ ^ 2 := by
      nlinarith [hsn.2]
    have hnum_le : ‖w‖ ^ 2 * 𝒢        (-t * ε) ≤ 4 * ε ^ 2 * 𝒢        (-t * ε) := by
      have : ‖w‖ ^ 2 ≤ 4 * ε ^ 2 := by nlinarith [norm_nonneg w]
      exact mul_le_mul_of_nonneg_right this (𝒿               _)
    calc ‖w‖ ^ 2 * 𝒢        (-t * ε) / ‖1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ))‖ ^ 2
        ≤ (4 * ε ^ 2 * 𝒢        (-t * ε)) / (1 / 4 : ℝ) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
      _ = 16 * ε ^ 2 * 𝒢        (-t * ε) := by ring

private lemma geom_sum_exp_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ 𝒪            n, 𝒢        (-(2 * (j : ℝ)) * ε) ≤ 1 / ε := by
  have hr_pos : 0 < 𝒢        (-2 * ε) := 𝒽            _
  have hr_lt : 𝒢        (-2 * ε) < 1 := 𝔚.mpr                   (by linarith)
  have hsum : ∑ j ∈ 𝒪            n, 𝒢        (-(2 * (j : ℝ)) * ε) =
      ∑ j ∈ 𝒪            n, (𝒢        (-2 * ε)) ^ j := by
    refine 𝒾                rfl fun j _ => ?_
    rw [← 𝓢               ]; congr 1; ring
  rw [hsum, geom_sum_eq hr_lt.ne]
  have h1 : 1 + 2 * ε ≤ 𝒢        (2 * ε) := by linarith [𝓏                   (2 * ε)]
  have hexp_le : 𝒢        (-2 * ε) ≤ 1 / (1 + 2 * ε) := by
    rw [neg_mul, 𝓒           , one_div]
    exact inv_anti₀ (by linarith) h1
  have hden : ε ≤ 1 - 𝒢        (-2 * ε) := by
    have h2 : 1 - 1 / (1 + 2 * ε) = 2 * ε / (1 + 2 * ε) := by
      field_simp [show (1 : ℝ) + 2 * ε ≠ 0 by linarith]; ring
    have h3 : ε ≤ 2 * ε / (1 + 2 * ε) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  have hrew : ((𝒢        (-2 * ε)) ^ n - 1) / (𝒢        (-2 * ε) - 1) =
      (1 - (𝒢        (-2 * ε)) ^ n) / (1 - 𝒢        (-2 * ε)) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [hrew]
  calc (1 - (𝒢        (-2 * ε)) ^ n) / (1 - 𝒢        (-2 * ε))
      ≤ 1 / (1 - 𝒢        (-2 * ε)) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le n]) (by linarith)
    _ ≤ 1 / ε := one_div_le_one_div_of_le hε hden

private lemma norm_log_one_add_exp_neg_I_sub_log_two {φ : ℝ} (hφ : |φ| ≤ Real.pi / 8) :
    ‖𝒦           (1 + 𝒜           (-(Complex.I * (φ : ℂ)))) - 𝒦           2‖ ≤ |φ| := by
  let f : ℝ → ℂ := fun y => 𝒦           (1 + 𝒜           (-(Complex.I * (y : ℂ))))
  let f' : ℝ → ℂ := fun y =>
    (-Complex.I * 𝒜           (-(Complex.I * (y : ℂ)))) /
      (1 + 𝒜           (-(Complex.I * (y : ℂ))))
  have hderiv : ∀ y ∈ Set.Icc (-(Real.pi / 8)) (Real.pi / 8),
      HasDerivWithinAt f (f' y) (Set.Icc (-(Real.pi / 8)) (Real.pi / 8)) y := by
    intro y hy
    have hy' : |y| < Real.pi / 2 := lt_of_le_of_lt (abs_le.mpr hy) (by linarith [𝒱          ])
    have hslit : 1 + 𝒜           (-(Complex.I * (y : ℂ))) ∈ 𝓊                 := by
      have h := one_add_exp_re_pos (x := 0) (φ := -y) (by simpa using hy')
      simp only [𝒹                  , neg_zero, zero_add, 𝓣                 , mul_neg] at h
      exact Or.inl (by linarith)
    have ha : HasDerivAt (fun z : ℝ => -(Complex.I * (z : ℂ))) (-Complex.I) y := by
      have h1 : HasDerivAt (fun z : ℝ => (-Complex.I) * (z : ℂ)) (-Complex.I) y := by
        simpa using (𝒷.hasDerivAt                 (x := y)).const_mul (-Complex.I)
      exact h1.congr_of_eventuallyEq (𝒵                           fun z => by ring)
    have he : HasDerivAt (fun z : ℝ => 1 + 𝒜           (-(Complex.I * (z : ℂ))))
        (𝒜           (-(Complex.I * (y : ℂ))) * (-Complex.I)) y := by
      simpa using ha.cexp.const_add (1 : ℂ)
    exact ((hasDerivAt_clog_real he hslit).congr_deriv (by simp only [f']; ring)).hasDerivWithinAt
  have hbd : ∀ y ∈ Set.Icc (-(Real.pi / 8)) (Real.pi / 8), ‖f' y‖ ≤ 1 := by
    intro y hy
    have hy' : |y| < Real.pi / 2 := lt_of_le_of_lt (abs_le.mpr hy) (by linarith [𝒱          ])
    have hre := one_add_exp_re_pos (x := 0) (φ := -y) (by simpa using hy')
    simp only [𝒹                  , neg_zero, zero_add, 𝓣                 , mul_neg] at hre
    have hden : 1 ≤ ‖1 + 𝒜           (-(Complex.I * (y : ℂ)))‖ := le_trans hre (𝓇                  _)
    have hnum : ‖-Complex.I * 𝒜           (-(Complex.I * (y : ℂ)))‖ = 1 := by
      rw [norm_mul, norm_neg, 𝓜             , one_mul, 𝒳               ]
      simp
    simp only [f', norm_div, hnum]
    exact div_le_one_of_le₀ hden (norm_nonneg _)
  have h0mem : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 8)) (Real.pi / 8) :=
    ⟨by linarith [𝒱          ], by linarith [𝒱          ]⟩
  have hres := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbd (convex_Icc _ _) h0mem (abs_le.mp hφ)
  have hf0 : f 0 = 𝒦           2 := by
    simp only [f, 𝒹                  , mul_zero, neg_zero, 𝓖               ]
    norm_num
  rw [hf0, sub_zero, 𝒴               , one_mul] at hres
  exact hres

private lemma sum_Icc_two_mul (n : ℕ) (f : ℕ → ℂ) :
    ∑ k ∈ 𝒲          1 (2 * n), f k =
      (∑ j ∈ 𝒪            n, f (2 * j + 1)) + (∑ j ∈ 𝒪            n, f (2 * j + 2)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : 𝒲          1 (2 * (m + 1)) =
        insert (2 * m + 2) (insert (2 * m + 1) (𝒲          1 (2 * m))) := by
      ext k; simp only [𝓍             , 𝔢                ]; omega
    rw [h1, 𝓦                 (by simp), 𝓦                 (by simp),
      ih, 𝓃                    , 𝓃                    ]
    ring

private lemma sum_trap_telescope (g : ℝ → ℂ) (n : ℕ) :
    ∑ j ∈ 𝒪            n, (g (2 * (j : ℝ)) + g (2 * (j : ℝ) + 2)) =
      g 0 - g (2 * (n : ℝ)) + 2 * ∑ j ∈ 𝒪            n, g (2 * (j : ℝ) + 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [𝓃                    , 𝓃                    , ih]
    have h1 : (2 * ((m + 1 : ℕ) : ℝ)) = 2 * (m : ℝ) + 2 := by push_cast; ring
    rw [h1]; ring

private lemma local_sum_log_approx {n : ℕ} {ε θ φ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hnε : 1 ≤ 2 * (n : ℝ) * ε)
    (hθ : |θ| ≤ ε * (Real.pi / 8)) (hφ : |φ| ≤ Real.pi / 8) :
    let w : ℂ := (ε : ℂ) - Complex.I * (θ : ℂ)
    P n (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) (𝒜           (Complex.I * (φ : ℂ))) =
      𝒜           (
        ((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w - 𝒦           2 / 2 +
        (∑ k ∈ 𝒲          1 (2 * n),
          𝒦           (1 + (if Odd k then 𝒜           (Complex.I * (φ : ℂ))
            else (𝒜           (Complex.I * (φ : ℂ)))⁻¹) *
            (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k) -
         (((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w - 𝒦           2 / 2))) ∧
    ‖(∑ k ∈ 𝒲          1 (2 * n),
        𝒦           (1 + (if Odd k then 𝒜           (Complex.I * (φ : ℂ))
          else (𝒜           (Complex.I * (φ : ℂ)))⁻¹) *
          (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k)) -
      (((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w - 𝒦           2 / 2)‖ ≤
      192 * ε + |φ| / 2 + 2 * 𝒢        (-2 * (n : ℝ) * ε) / ε + 𝒢        (-2 * (n : ℝ) * ε) := by
  intro w
  let gp : ℝ → ℂ := fun t => 𝒦           (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ)))
  let gm : ℝ → ℂ := fun t => 𝒦           (1 + 𝒜           (-(t : ℂ) * w - Complex.I * (φ : ℂ)))
  have hw_re : 0 < w.re := by simp [w, hε]
  have hφ_lt : |φ| < Real.pi / 2 := lt_of_le_of_lt hφ (by linarith [𝒱          ])
  have hterm_eq : ∀ k ∈ 𝒲          1 (2 * n),
      1 + (if Odd k then 𝒜           (Complex.I * (φ : ℂ))
        else (𝒜           (Complex.I * (φ : ℂ)))⁻¹) *
        (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k =
      if Odd k then 1 + 𝒜           (-((k : ℝ) : ℂ) * w + Complex.I * (φ : ℂ))
      else 1 + 𝒜           (-((k : ℝ) : ℂ) * w - Complex.I * (φ : ℂ)) := by
    intro k _
    rw [← 𝓗                  ]
    split_ifs
    · rw [← 𝒻              ]
      congr 2
      simp only [w, 𝓪                     ]
      ring
    · rw [← 𝓽              , ← 𝒻              ]
      congr 2
      simp only [w, 𝓪                     ]
      ring
  have hP_exp : P n (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) (𝒜           (Complex.I * (φ : ℂ))) =
      𝒜           (∑ k ∈ 𝒲          1 (2 * n),
        𝒦           (1 + (if Odd k then 𝒜           (Complex.I * (φ : ℂ))
          else (𝒜           (Complex.I * (φ : ℂ)))⁻¹) *
          (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k)) := by
    unfold P
    rw [𝓼              ]
    refine 𝓔                 rfl fun k hk => ?_
    rw [𝔥              ]
    rw [hterm_eq k hk]
    split_ifs
    · exact 𝓉                         (local_slit_and_norm hε (𝓴               k) hθ hφ).1
    · have hsn := (local_slit_and_norm hε (𝓴               k) hθ (φ := -φ) (by simpa using hφ)).1
      have heq : -((k : ℝ) : ℂ) * w + Complex.I * ((-φ : ℝ) : ℂ) =
          -((k : ℝ) : ℂ) * w - Complex.I * (φ : ℂ) := by push_cast; ring
      exact 𝓉                         (heq ▸ hsn)
  constructor
  · rw [add_sub_cancel, hP_exp]
  -- Now bound the sum minus ((π^2/12 - φ^2/4)/w - log 2 / 2)
  have hsum_split :
      (∑ k ∈ 𝒲          1 (2 * n),
        𝒦           (1 + (if Odd k then 𝒜           (Complex.I * (φ : ℂ))
          else (𝒜           (Complex.I * (φ : ℂ)))⁻¹) *
          (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k)) =
      (∑ j ∈ 𝒪            n, gp (2 * (j : ℝ) + 1)) +
      (∑ j ∈ 𝒪            n, gm (2 * (j : ℝ) + 2)) := by
    rw [𝒾                rfl fun k hk => by rw [hterm_eq k hk], sum_Icc_two_mul]
    congr 1
    · refine 𝒾                rfl fun j _ => ?_
      have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
      simp only [hodd, ↓reduceIte, gp, 𝔓           , 𝓻           , 𝓷             , 𝔳           ]
    · refine 𝒾                rfl fun j _ => ?_
      have heven : ¬ Odd (2 * j + 2) := by
        rw [𝓸                   ]; exact ⟨j + 1, by ring⟩
      simp only [heven, ↓reduceIte, gm, 𝔓           , 𝓻           , 𝓷             ]
  rw [hsum_split]
  -- Apply midpoint rule to gp and trapezoidal rule to gm on [2j, 2j+2]
  have hgp_d := local_g_derivs hε hθ hφ
  have hgm_d := local_g_derivs hε hθ (φ := -φ) (by simpa using hφ)
  have hgm_eq : ∀ t : ℝ, gm t = 𝒦           (1 + 𝒜           (-(t : ℂ) * w + Complex.I * ((-φ : ℝ) : ℂ))) := by
    intro t; simp only [gm]; congr 2; push_cast; ring
  have hmid_step : ∀ j : ℕ,
      ‖(∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gp t) - 2 * gp (2 * (j : ℝ) + 1)‖ ≤
        128 * ε ^ 2 * 𝒢        (-(2 * (j : ℝ)) * ε) := by
    intro j
    have ha0 : (0 : ℝ) ≤ 2 * (j : ℝ) := by positivity
    have hab : (2 * (j : ℝ)) ≤ 2 * (j : ℝ) + 2 := by linarith
    have hbd : ∀ t ∈ Set.Icc (2 * (j : ℝ)) (2 * (j : ℝ) + 2),
        ‖w ^ 2 * 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ)) /
          (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (φ : ℂ))) ^ 2‖ ≤
        16 * ε ^ 2 * 𝒢        (-(2 * (j : ℝ)) * ε) := by
      intro t ht
      have h1 := hgp_d.2.2 t (le_trans ha0 ht.1)
      have h2 : 𝒢        (-t * ε) ≤ 𝒢        (-(2 * (j : ℝ)) * ε) :=
        𝓂.mpr               (by nlinarith [ht.1])
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hres := norm_integral_sub_midpoint_le hab (by positivity)
      (fun t ht => hgp_d.1 t (le_trans ha0 ht.1))
      (fun t ht => hgp_d.2.1 t (le_trans ha0 ht.1)) hbd
    have hmid_pt : (2 * (j : ℝ) + (2 * (j : ℝ) + 2)) / 2 = 2 * (j : ℝ) + 1 := by ring
    have hlen : (2 * (j : ℝ) + 2) - 2 * (j : ℝ) = 2 := by ring
    rw [hmid_pt, hlen] at hres
    have htwo : ((2 : ℝ) : ℂ) = 2 := by norm_num
    rw [htwo] at hres
    linarith
  have htrap_step : ∀ j : ℕ,
      ‖(∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gm t) - (gm (2 * (j : ℝ)) + gm (2 * (j : ℝ) + 2))‖ ≤
        256 * ε ^ 2 * 𝒢        (-(2 * (j : ℝ)) * ε) := by
    intro j
    have ha0 : (0 : ℝ) ≤ 2 * (j : ℝ) := by positivity
    have hab : (2 * (j : ℝ)) ≤ 2 * (j : ℝ) + 2 := by linarith
    have hbd : ∀ t ∈ Set.Icc (2 * (j : ℝ)) (2 * (j : ℝ) + 2),
        ‖w ^ 2 * 𝒜           (-(t : ℂ) * w + Complex.I * ((-φ : ℝ) : ℂ)) /
          (1 + 𝒜           (-(t : ℂ) * w + Complex.I * ((-φ : ℝ) : ℂ))) ^ 2‖ ≤
        16 * ε ^ 2 * 𝒢        (-(2 * (j : ℝ)) * ε) := by
      intro t ht
      have h1 := hgm_d.2.2 t (le_trans ha0 ht.1)
      have h2 : 𝒢        (-t * ε) ≤ 𝒢        (-(2 * (j : ℝ)) * ε) :=
        𝓂.mpr               (by nlinarith [ht.1])
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hres := norm_integral_sub_trapezoid_le hab (by positivity)
      (fun t ht => by
        have := hgm_d.1 t (le_trans ha0 ht.1)
        exact this.congr_of_eventuallyEq (𝒵                           hgm_eq))
      (fun t ht => hgm_d.2.1 t (le_trans ha0 ht.1)) hbd
    have hlen : (2 * (j : ℝ) + 2) - 2 * (j : ℝ) = 2 := by ring
    rw [hlen] at hres
    have hdiv : ((2 : ℝ) : ℂ) / 2 = 1 := by norm_num
    rw [hdiv, one_mul] at hres
    linarith
  -- Sum over j ∈ range n using integral_sum_adjacent_intervals
  have hgp_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable gp volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    rw [𝔅              hab]
    exact fun t ht => (hgp_d.1 t (le_trans ha ht.1)).continuousAt.continuousWithinAt
  have hgm_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable gm volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    rw [𝔅              hab]
    exact fun t ht => ((hgm_d.1 t (le_trans ha ht.1)).congr_of_eventuallyEq
      (𝒵                           hgm_eq)).continuousAt.continuousWithinAt
  have hgp_sum_int :
      ∑ j ∈ 𝒪            n, (∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gp t) =
        ∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := gp)
      (a := fun j : ℕ => 2 * (j : ℝ)) (n := n) (fun j _ => by
        have hstep : 2 * ((j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 2 := by push_cast; ring
        rw [hstep]
        exact hgp_int (2 * (j : ℝ)) (2 * (j : ℝ) + 2) (by positivity) (by linarith))
    simp only [𝔲            , mul_zero] at h
    rw [← h]
    refine 𝒾                rfl fun j _ => ?_
    have hstep : 2 * ((j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 2 := by push_cast; ring
    rw [hstep]
  have hgm_sum_int :
      ∑ j ∈ 𝒪            n, (∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gm t) =
        ∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := gm)
      (a := fun j : ℕ => 2 * (j : ℝ)) (n := n) (fun j _ => by
        have hstep : 2 * ((j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 2 := by push_cast; ring
        rw [hstep]
        exact hgm_int (2 * (j : ℝ)) (2 * (j : ℝ) + 2) (by positivity) (by linarith))
    simp only [𝔲            , mul_zero] at h
    rw [← h]
    refine 𝒾                rfl fun j _ => ?_
    have hstep : 2 * ((j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 2 := by push_cast; ring
    rw [hstep]
  have htrap_alg := sum_trap_telescope gm n
  have hmid_tot :
      ‖(∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) - 2 * ∑ j ∈ 𝒪            n, gp (2 * (j : ℝ) + 1)‖ ≤
        128 * ε := by
    rw [← hgp_sum_int, 𝓵             , ← 𝓬                     ]
    calc ‖∑ j ∈ 𝒪            n, ((∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gp t) - 2 * gp (2 * (j : ℝ) + 1))‖
        ≤ ∑ j ∈ 𝒪            n, ‖(∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gp t) - 2 * gp (2 * (j : ℝ) + 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ 𝒪            n, (128 * ε ^ 2 * 𝒢        (-(2 * (j : ℝ)) * ε)) :=
          𝓋                 fun j _ => hmid_step j
      _ = 128 * ε ^ 2 * ∑ j ∈ 𝒪            n, 𝒢        (-(2 * (j : ℝ)) * ε) := by
          rw [← 𝓵             ]
      _ ≤ 128 * ε ^ 2 * (1 / ε) :=
          mul_le_mul_of_nonneg_left (geom_sum_exp_le hε hε1 n) (by positivity)
      _ = 128 * ε := by field_simp [hε.ne']
  have htrap_tot :
      ‖(∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) -
        (gm 0 - gm (2 * (n : ℝ)) + 2 * ∑ j ∈ 𝒪            n, gm (2 * (j : ℝ) + 2))‖ ≤
        256 * ε := by
    rw [← hgm_sum_int, ← htrap_alg, ← 𝓬                     ]
    calc ‖∑ j ∈ 𝒪            n, ((∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gm t) -
          (gm (2 * (j : ℝ)) + gm (2 * (j : ℝ) + 2)))‖
        ≤ ∑ j ∈ 𝒪            n, ‖(∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gm t) -
          (gm (2 * (j : ℝ)) + gm (2 * (j : ℝ) + 2))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ 𝒪            n, (256 * ε ^ 2 * 𝒢        (-(2 * (j : ℝ)) * ε)) :=
          𝓋                 fun j _ => htrap_step j
      _ = 256 * ε ^ 2 * ∑ j ∈ 𝒪            n, 𝒢        (-(2 * (j : ℝ)) * ε) := by
          rw [← 𝓵             ]
      _ ≤ 256 * ε ^ 2 * (1 / ε) :=
          mul_le_mul_of_nonneg_left (geom_sum_exp_le hε hε1 n) (by positivity)
      _ = 256 * ε := by field_simp [hε.ne']
  -- Split ∫_{Ioi 0} = ∫_0^{2n} + ∫_{Ioi (2n)}
  have hgp_Ioi : IntegrableOn gp (Set.Ioi 0) volume :=
    integrableOn_log_one_add_exp_w hw_re hφ_lt fun t ht =>
      (local_slit_and_norm hε (le_of_lt ht) hθ hφ).1
  have hgm_Ioi : IntegrableOn gm (Set.Ioi 0) volume := by
    have h := integrableOn_log_one_add_exp_w hw_re (φ := -φ) (by simpa using hφ_lt) fun t ht =>
      (local_slit_and_norm hε (le_of_lt ht) hθ (φ := -φ) (by simpa using hφ)).1
    exact h.congr_fun (fun t _ => (hgm_eq t).symm) measurableSet_Ioi
  have hgp_split : (∫ t in Set.Ioi (0 : ℝ), gp t) =
      (∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) + (∫ t in Set.Ioi (2 * (n : ℝ)), gp t) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)),
      ← setIntegral_union (𝔉                        ) measurableSet_Ioi
        (hgp_Ioi.mono_set 𝔏                      )
        (hgp_Ioi.mono_set (𝔦                  (by positivity))),
      𝓩                        (by positivity)]
  have hgm_split : (∫ t in Set.Ioi (0 : ℝ), gm t) =
      (∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) + (∫ t in Set.Ioi (2 * (n : ℝ)), gm t) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)),
      ← setIntegral_union (𝔉                        ) measurableSet_Ioi
        (hgm_Ioi.mono_set 𝔏                      )
        (hgm_Ioi.mono_set (𝔦                  (by positivity))),
      𝓩                        (by positivity)]
  -- Bound tails ∫_{Ioi (2n)} gp and gm
  have htail_bd : ∀ (ψ : ℝ),
      ‖∫ t in Set.Ioi (2 * (n : ℝ)),
          𝒦           (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (ψ : ℂ)))‖ ≤
        2 * 𝒢        (-2 * (n : ℝ) * ε) / ε := by
    intro ψ
    have hint_exp : IntegrableOn (fun t : ℝ => 2 * 𝒢        (-ε * t)) (Set.Ioi (2 * (n : ℝ))) volume :=
      (integrableOn_exp_mul_Ioi (by linarith) (2 * (n : ℝ))).const_mul 2
    have hpt : ∀ t ∈ Set.Ioi (2 * (n : ℝ)),
        ‖𝒦           (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (ψ : ℂ)))‖ ≤ 2 * 𝒢        (-ε * t) := by
      intro t ht
      have hnorm : ‖𝒜           (-(t : ℂ) * w + Complex.I * (ψ : ℂ))‖ = 𝒢        (-ε * t) := by
        rw [𝒳               ]
        have : (-(t : ℂ) * w + Complex.I * (ψ : ℂ)).re = -ε * t := by simp [w, mul_comm]
        rw [this]
      have hle : ‖𝒜           (-(t : ℂ) * w + Complex.I * (ψ : ℂ))‖ ≤ 1 / 2 := by
        rw [hnorm]
        have h1 : -ε * t ≤ -1 := by nlinarith [ht.out]
        have he : (2 : ℝ) ≤ 𝒢        1 := by linarith [𝓏                   (1 : ℝ)]
        calc 𝒢        (-ε * t) ≤ 𝒢        (-1) := 𝓂.mpr               h1
          _ = (𝒢        1)⁻¹ := 𝓒            1
          _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) he
      calc ‖𝒦           (1 + 𝒜           (-(t : ℂ) * w + Complex.I * (ψ : ℂ)))‖
          ≤ 2 * ‖𝒜           (-(t : ℂ) * w + Complex.I * (ψ : ℂ))‖ := norm_log_one_add_le_two_mul hle
        _ = 2 * 𝒢        (-ε * t) := by rw [hnorm]
    have h1 := norm_integral_le_of_norm_le hint_exp.integrable
      ((ae_restrict_mem measurableSet_Ioi).mono hpt)
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)] at h1
    have hval : 2 * (-𝒢        (-ε * (2 * (n : ℝ))) / -ε) = 2 * 𝒢        (-2 * (n : ℝ) * ε) / ε := by
      rw [neg_div_neg_eq, mul_div_assoc]
      have harg : -ε * (2 * (n : ℝ)) = -2 * (n : ℝ) * ε := by ring
      rw [harg]
    linarith
  have htail_p : ‖∫ t in Set.Ioi (2 * (n : ℝ)), gp t‖ ≤ 2 * 𝒢        (-2 * (n : ℝ) * ε) / ε :=
    htail_bd φ
  have htail_m : ‖∫ t in Set.Ioi (2 * (n : ℝ)), gm t‖ ≤ 2 * 𝒢        (-2 * (n : ℝ) * ε) / ε := by
    have h := htail_bd (-φ)
    have hEq : (∫ t in Set.Ioi (2 * (n : ℝ)), gm t) =
        ∫ t in Set.Ioi (2 * (n : ℝ)),
          𝒦           (1 + 𝒜           (-(t : ℂ) * w + Complex.I * ((-φ : ℝ) : ℂ))) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => hgm_eq t
    rwa [hEq]
  have hgm_end : ‖gm (2 * (n : ℝ))‖ ≤ 2 * 𝒢        (-2 * (n : ℝ) * ε) := by
    have hnorm : ‖𝒜           (-((2 * (n : ℝ) : ℝ) : ℂ) * w - Complex.I * (φ : ℂ))‖ =
        𝒢        (-2 * (n : ℝ) * ε) := by
      rw [𝒳               ]
      have : (-((2 * (n : ℝ) : ℝ) : ℂ) * w - Complex.I * (φ : ℂ)).re = -2 * (n : ℝ) * ε := by
        simp [w]
      rw [this]
    have hle : ‖𝒜           (-((2 * (n : ℝ) : ℝ) : ℂ) * w - Complex.I * (φ : ℂ))‖ ≤ 1 / 2 := by
      rw [hnorm]
      have he : (2 : ℝ) ≤ 𝒢        1 := by linarith [𝓏                   (1 : ℝ)]
      calc 𝒢        (-2 * (n : ℝ) * ε) ≤ 𝒢        (-1) := 𝓂.mpr               (by linarith)
        _ = (𝒢        1)⁻¹ := 𝓒            1
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) he
    have h1 := norm_log_one_add_le_two_mul hle
    rw [hnorm] at h1
    exact h1
  have hgm0 : ‖gm 0 - 𝒦           2‖ ≤ |φ| := by
    simpa [gm] using norm_log_one_add_exp_neg_I_sub_log_two hφ
  have hpair := integral_Ioi_log_pair hw_re hφ_lt
  have hpair' : (∫ t in Set.Ioi (0 : ℝ), gp t) + (∫ t in Set.Ioi (0 : ℝ), gm t) =
      2 * (((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w) := by
    rw [hpair]
    have h2 : ((Real.pi ^ 2 / 6 - φ ^ 2 / 2 : ℝ) : ℂ) =
        2 * ((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2, mul_div_assoc]
  have hcomb :
      2 * (((∑ j ∈ 𝒪            n, gp (2 * (j : ℝ) + 1)) +
            (∑ j ∈ 𝒪            n, gm (2 * (j : ℝ) + 2))) -
           (((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w - 𝒦           2 / 2)) =
      -((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) - 2 * ∑ j ∈ 𝒪            n, gp (2 * (j : ℝ) + 1)) -
      ((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) -
        (gm 0 - gm (2 * (n : ℝ)) + 2 * ∑ j ∈ 𝒪            n, gm (2 * (j : ℝ) + 2))) -
      (∫ t in Set.Ioi (2 * (n : ℝ)), gp t) -
      (∫ t in Set.Ioi (2 * (n : ℝ)), gm t) -
      (gm 0 - 𝒦           2) + gm (2 * (n : ℝ)) := by
    linear_combination -(hgp_split + hgm_split - hpair')
  have hnorm2 :
      ‖2 * (((∑ j ∈ 𝒪            n, gp (2 * (j : ℝ) + 1)) +
            (∑ j ∈ 𝒪            n, gm (2 * (j : ℝ) + 2))) -
           (((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w - 𝒦           2 / 2))‖ ≤
        384 * ε + |φ| + 2 * (2 * 𝒢        (-2 * (n : ℝ) * ε) / ε) + 2 * 𝒢        (-2 * (n : ℝ) * ε) := by
    rw [hcomb]
    have t1 := norm_add_le
      (-((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) - 2 * ∑ j ∈ 𝒪            n, gp (2 * (j : ℝ) + 1)) -
      ((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) -
        (gm 0 - gm (2 * (n : ℝ)) + 2 * ∑ j ∈ 𝒪            n, gm (2 * (j : ℝ) + 2))) -
      (∫ t in Set.Ioi (2 * (n : ℝ)), gp t) -
      (∫ t in Set.Ioi (2 * (n : ℝ)), gm t) -
      (gm 0 - 𝒦           2)) (gm (2 * (n : ℝ)))
    have t2 := norm_sub_le
      (-((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) - 2 * ∑ j ∈ 𝒪            n, gp (2 * (j : ℝ) + 1)) -
      ((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) -
        (gm 0 - gm (2 * (n : ℝ)) + 2 * ∑ j ∈ 𝒪            n, gm (2 * (j : ℝ) + 2))) -
      (∫ t in Set.Ioi (2 * (n : ℝ)), gp t) -
      (∫ t in Set.Ioi (2 * (n : ℝ)), gm t)) (gm 0 - 𝒦           2)
    have t3 := norm_sub_le
      (-((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) - 2 * ∑ j ∈ 𝒪            n, gp (2 * (j : ℝ) + 1)) -
      ((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) -
        (gm 0 - gm (2 * (n : ℝ)) + 2 * ∑ j ∈ 𝒪            n, gm (2 * (j : ℝ) + 2))) -
      (∫ t in Set.Ioi (2 * (n : ℝ)), gp t)) (∫ t in Set.Ioi (2 * (n : ℝ)), gm t)
    have t4 := norm_sub_le
      (-((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) - 2 * ∑ j ∈ 𝒪            n, gp (2 * (j : ℝ) + 1)) -
      ((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) -
        (gm 0 - gm (2 * (n : ℝ)) + 2 * ∑ j ∈ 𝒪            n, gm (2 * (j : ℝ) + 2))))
      (∫ t in Set.Ioi (2 * (n : ℝ)), gp t)
    have t5 := norm_sub_le
      (-((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) - 2 * ∑ j ∈ 𝒪            n, gp (2 * (j : ℝ) + 1)))
      ((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) -
        (gm 0 - gm (2 * (n : ℝ)) + 2 * ∑ j ∈ 𝒪            n, gm (2 * (j : ℝ) + 2)))
    rw [norm_neg] at t5
    linarith
  rw [norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at hnorm2
  linarith

/-! ### Section 4: Saddle-point scales and local Gaussian integral -/

private noncomputable def epsN (n : ℕ) : ℝ := Real.pi / (2 * 𝒥         (3 * (n : ℝ)))
private noncomputable def sN (n : ℕ) : ℝ := (epsN n) ^ ((1 : ℝ) / 12)
private noncomputable def deltaT (n : ℕ) : ℝ := (sN n) ^ 17
private noncomputable def deltaP (n : ℕ) : ℝ := (sN n) ^ 4

private noncomputable def mainTerm (n : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ ((5 : ℝ) / 2) * 𝒥         3) *
    𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3)) / (n : ℝ)

private noncomputable def integrand (n : ℕ) (θ φ : ℝ) : ℂ :=
  P n (𝒜           (-(epsN n : ℂ) + Complex.I * (θ : ℂ))) (𝒜           (Complex.I * (φ : ℂ))) *
    𝒜           ((n : ℂ) * ((epsN n : ℂ) - Complex.I * (θ : ℂ)))

private lemma epsN_pos {n : ℕ} (hn : 0 < n) : 0 < epsN n := by
  unfold epsN
  have h1 : (0 : ℝ) < 3 * (n : ℝ) := by positivity
  exact div_pos 𝒱           (mul_pos (by norm_num) (𝓆.mpr             h1))

private lemma sN_pos {n : ℕ} (hn : 0 < n) : 0 < sN n :=
  𝕯                    (epsN_pos hn) _

private lemma sN_pow_twelve {n : ℕ} (hn : 0 < n) : (sN n) ^ 12 = epsN n := by
  unfold sN
  rw [← 𝔧                , ← 𝔯             (epsN_pos hn).le]
  norm_num

private lemma twelve_mul_n_mul_epsN_sq {n : ℕ} (hn : 0 < n) :
    12 * (n : ℝ) * (epsN n) ^ 2 = Real.pi ^ 2 := by
  unfold epsN
  have hnn : (0 : ℝ) ≤ 3 * (n : ℝ) := by positivity
  have hne : 𝒥         (3 * (n : ℝ)) ≠ 0 := (𝓆.mpr             (by positivity)).ne'
  rw [div_pow, mul_pow, 𝓘            hnn]
  have hn0 : (n : ℝ) ≠ 0 := 𝓑.mpr                hn.ne'
  field_simp [hn0]
  ring

private lemma two_mul_n_mul_epsN {n : ℕ} (hn : 0 < n) :
    2 * (n : ℝ) * epsN n = Real.pi * 𝒥         ((n : ℝ) / 3) := by
  have hsq1 : (2 * (n : ℝ) * epsN n) ^ 2 = (Real.pi * 𝒥         ((n : ℝ) / 3)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, 𝓘            (by positivity : (0 : ℝ) ≤ (n : ℝ) / 3)]
    have h1 := twelve_mul_n_mul_epsN_sq hn
    calc (2 : ℝ) ^ 2 * (n : ℝ) ^ 2 * (epsN n) ^ 2 = (n : ℝ) / 3 * (12 * (n : ℝ) * (epsN n) ^ 2) := by ring
      _ = (n : ℝ) / 3 * Real.pi ^ 2 := by rw [h1]
      _ = Real.pi ^ 2 * ((n : ℝ) / 3) := by ring
  have hpos1 : 0 ≤ 2 * (n : ℝ) * epsN n := by positivity [epsN_pos hn]
  have hpos2 : 0 ≤ Real.pi * 𝒥         ((n : ℝ) / 3) := by positivity [𝒱          ]
  nlinarith [sq_nonneg (2 * (n : ℝ) * epsN n - Real.pi * 𝒥         ((n : ℝ) / 3))]

private lemma tendsto_epsN : Tendsto epsN atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 3 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have h2 : Tendsto (fun n : ℕ => 2 * 𝒥         (3 * (n : ℝ))) atTop atTop :=
    (𝕩.comp                       h1).const_mul_atTop (by norm_num)
  exact tendsto_const_nhds.div_atTop h2

private lemma tendsto_sN : Tendsto sN atTop (𝓝 0) := by
  have hcont : ContinuousAt (fun x : ℝ => x ^ ((1 : ℝ) / 12)) 0 :=
    𝕺                            0 ((1 : ℝ) / 12) (Or.inr (by norm_num))
  have h0 : ((0 : ℝ) ^ ((1 : ℝ) / 12)) = 0 := 𝕨              (by norm_num)
  have hcomp := hcont.tendsto.comp tendsto_epsN
  rw [h0] at hcomp
  exact hcomp

private lemma two_rpow_five_div_two : (2 : ℝ) ^ ((5 : ℝ) / 2) = 4 * 𝒥         2 := by
  have h1 : ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = (4 * 𝒥         2) ^ 2 := by
    rw [← 𝔧                , ← 𝔯             (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
    rw [mul_pow, 𝓘            (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpos1 : 0 ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) := by positivity
  have hpos2 : 0 ≤ 4 * 𝒥         2 := by positivity
  nlinarith [sq_nonneg ((2 : ℝ) ^ ((5 : ℝ) / 2) - 4 * 𝒥         2)]

private lemma mainTerm_pos {n : ℕ} (hn : 0 < n) : 0 < mainTerm n := by
  unfold mainTerm
  have h1 : 0 < (2 : ℝ) ^ ((5 : ℝ) / 2) := by positivity
  have h2 : 0 < 𝒥         3 := 𝓆.mpr             (by norm_num)
  have h3 : 0 < 𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3)) := 𝒽            _
  have h4 : (0 : ℝ) < (n : ℝ) := 𝔒.mpr            hn
  positivity

private lemma cexp_neg_log_two_div_two :
    𝒜           (-(𝒦           2 / 2)) = ((1 / 𝒥         2 : ℝ) : ℂ) := by
  have hlog2 : 𝒦           2 = ((𝓫        2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← 𝕄                  (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hlog2]
  have hrew : -(((𝓫        2 : ℝ) : ℂ) / 2) = ((-(𝓫        2 / 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hrew, ← 𝓚                 ]
  congr 1
  have hsq : (𝒢        (-(𝓫        2 / 2))) ^ 2 = (1 / 𝒥         2) ^ 2 := by
    rw [← 𝓢               ]
    have hmul : (2 : ℕ) * -(𝓫        2 / 2) = -𝓫        2 := by push_cast; ring
    rw [hmul, 𝓒           , 𝕵            (by norm_num : (0 : ℝ) < 2),
      div_pow, one_pow, 𝓘            (by norm_num : (0 : ℝ) ≤ 2), inv_eq_one_div]
  have hp1 : 0 ≤ 𝒢        (-(𝓫        2 / 2)) := 𝒿               _
  have hp2 : 0 ≤ 1 / 𝒥         2 := by positivity
  nlinarith [sq_nonneg (𝒢        (-(𝓫        2 / 2)) - 1 / 𝒥         2)]

private lemma local_integrand_factor {n : ℕ} (hn : 0 < n) (hs : sN n ≤ 1 / 100)
    {θ φ : ℝ} (hθ : |θ| ≤ deltaT n) (hφ : |φ| ≤ deltaP n) :
    ∃ err : ℂ, ‖err‖ ≤ 3 * sN n ∧
      integrand n θ φ =
        ((1 / 𝒥         2 * 𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3)) : ℝ) : ℂ) *
        ((𝒢        (-(Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * θ ^ 2) *
          𝒢        (-(1 / (4 * epsN n)) * φ ^ 2) : ℝ) : ℂ) *
        𝒜           err := by
  let ε : ℝ := epsN n
  let s : ℝ := sN n
  have hs_pos : 0 < s := sN_pos hn
  have hs1 : s ≤ 1 := by linarith
  have hε_pos : 0 < ε := epsN_pos hn
  have hs12 : s ^ 12 = ε := sN_pow_twelve hn
  have hε_le_s : ε ≤ s := by
    rw [← hs12]
    have : s ^ 12 ≤ s ^ 1 := pow_le_pow_of_le_one hs_pos.le hs1 (by norm_num)
    simpa using this
  have hε_small : ε ≤ 1 / 1000000 := by
    rw [← hs12]
    have : s ^ 12 ≤ (1 / 100 : ℝ) ^ 12 := pow_le_pow_left₀ hs_pos.le hs 12
    linarith [show (1 / 100 : ℝ) ^ 12 ≤ 1 / 1000000 by norm_num]
  have hε1 : ε ≤ 1 / 2 := by linarith
  have hnε_eq : 2 * (n : ℝ) * ε = Real.pi ^ 2 / (6 * ε) := by
    have h1 := twelve_mul_n_mul_epsN_sq hn
    field_simp [hε_pos.ne']
    linarith
  have hnε_ge_inv : 1 / ε ≤ 2 * (n : ℝ) * ε := by
    rw [hnε_eq]
    have hpi : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [𝓅               ]
    rw [div_le_div_iff₀ hε_pos (by positivity)]
    nlinarith
  have hnε : 1 ≤ 2 * (n : ℝ) * ε := by
    have : (1 : ℝ) ≤ 1 / ε := (one_le_div hε_pos).mpr (by linarith)
    linarith
  have hθ_loc : |θ| ≤ ε * (Real.pi / 8) := by
    have h1 : deltaT n = ε * s ^ 5 := by simp only [deltaT, s, ← hs12]; ring
    have hs5 : s ^ 5 ≤ 1 / 8 := by
      have : s ^ 5 ≤ (1 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ hs_pos.le hs 5
      linarith [show (1 / 100 : ℝ) ^ 5 ≤ 1 / 8 by norm_num]
    have hpi : (1 / 8 : ℝ) ≤ Real.pi / 8 := by linarith [𝓅               ]
    nlinarith [hθ, h1, hε_pos]
  have hφ_loc : |φ| ≤ Real.pi / 8 := by
    have hs4 : s ^ 4 ≤ 1 / 8 := by
      have : s ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hs_pos.le hs 4
      linarith [show (1 / 100 : ℝ) ^ 4 ≤ 1 / 8 by norm_num]
    have hpi : (1 / 8 : ℝ) ≤ Real.pi / 8 := by linarith [𝓅               ]
    exact le_trans hφ (le_trans hs4 hpi)
  have hloc := local_sum_log_approx hε_pos hε1 hnε hθ_loc hφ_loc
  rcases hloc with ⟨hPeq, hEM_bd⟩
  let w : ℂ := (ε : ℂ) - Complex.I * (θ : ℂ)
  have hw_re : w.re = ε := by simp [w]
  have hw_norm_ge : ε ≤ ‖w‖ := by
    rw [← hw_re]; exact 𝓇                  w
  have hw_ne : w ≠ 0 := by
    intro h; rw [h] at hw_re; simp at hw_re; linarith
  have hεC_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
  let E_em : ℂ :=
    (∑ k ∈ 𝒲          1 (2 * n),
      𝒦           (1 + (if Odd k then 𝒜           (Complex.I * (φ : ℂ))
        else (𝒜           (Complex.I * (φ : ℂ)))⁻¹) *
        (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k)) -
    (((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w - 𝒦           2 / 2)
  let E_t : ℂ := -(((Real.pi ^ 2 / 12 : ℝ) : ℂ) * Complex.I * (θ : ℂ) ^ 3) / ((ε : ℂ) ^ 3 * w)
  let E_p : ℂ := -(Complex.I * (φ : ℂ) ^ 2 * (θ : ℂ)) / (4 * (ε : ℂ) * w)
  have halg :
      ((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w + (n : ℂ) * w =
      ((Real.pi * 𝒥         ((n : ℝ) / 3) : ℝ) : ℂ) +
      ((-(Real.pi ^ 2 / (12 * ε ^ 3)) * θ ^ 2 + -(1 / (4 * ε)) * φ ^ 2 : ℝ) : ℂ) +
      E_t + E_p := by
    have hnC : (n : ℂ) = ((Real.pi ^ 2 / 12 : ℝ) : ℂ) / (ε : ℂ) ^ 2 := by
      have h1 : (n : ℝ) = Real.pi ^ 2 / (12 * ε ^ 2) := by
        have := twelve_mul_n_mul_epsN_sq hn
        field_simp [hε_pos.ne']; linarith
      have h2 : ((n : ℝ) : ℂ) = ((Real.pi ^ 2 / (12 * ε ^ 2) : ℝ) : ℂ) := by rw [h1]
      simpa only [𝓪                     , 𝕆                 , 𝓹                 ,
        𝕂                 , 𝕃                   ] using h2.trans (by push_cast; ring)
    have hsqrtC : ((Real.pi * 𝒥         ((n : ℝ) / 3) : ℝ) : ℂ) =
        ((Real.pi ^ 2 / (6 * ε) : ℝ) : ℂ) := by
      rw [← two_mul_n_mul_epsN hn, hnε_eq]
    rw [hnC, hsqrtC]
    simp only [E_t, E_p, w]
    push_cast
    have hw' : (ε : ℂ) - Complex.I * (θ : ℂ) ≠ 0 := hw_ne
    field_simp [hεC_ne, hw']
    ring_nf
    rw [𝔮           ]
    ring
  refine ⟨E_em + E_t + E_p, ?_, ?_⟩
  · -- Bound ‖E_em + E_t + E_p‖ ≤ 3 * s
    have hexp_tail : 𝒢        (-2 * (n : ℝ) * ε) ≤ 2 * ε ^ 2 := by
      have h1 : 𝒢        (-2 * (n : ℝ) * ε) ≤ 𝒢        (-(1 / ε)) :=
        𝓂.mpr               (by linarith)
      have h2 : (1 / ε) ^ 2 / 2 ≤ 𝒢        (1 / ε) := by
        have hsum := 𝕪                         (by positivity : (0 : ℝ) ≤ 1 / ε) 3
        simp [𝓃                    , Nat.factorial] at hsum
        have heq1 : (1 / ε) ^ 2 / 2 = (ε ^ 2)⁻¹ / 2 := by rw [one_div, inv_pow]
        have heq2 : 𝒢        (1 / ε) = 𝒢        ε⁻¹ := by rw [one_div]
        rw [heq1, heq2]
        have hinv_pos : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε_pos.le
        linarith
      have h3 : 𝒢        (-(1 / ε)) ≤ 2 * ε ^ 2 := by
        rw [𝓒           ]
        have hpos : (0 : ℝ) < (1 / ε) ^ 2 / 2 := by positivity
        have hinv := inv_anti₀ hpos h2
        have hval : ((1 / ε) ^ 2 / 2)⁻¹ = 2 * ε ^ 2 := by field_simp [hε_pos.ne']
        linarith
      linarith
    have hE_em_bd : ‖E_em‖ ≤ s := by
      have h1 : 2 * 𝒢        (-2 * (n : ℝ) * ε) / ε ≤ 4 * ε := by
        have hmul : 2 * 𝒢        (-2 * (n : ℝ) * ε) ≤ 2 * (2 * ε ^ 2) := by linarith
        have hdiv := div_le_div_of_nonneg_right hmul hε_pos.le
        have hval : 2 * (2 * ε ^ 2) / ε = 4 * ε := by field_simp [hε_pos.ne']; ring
        linarith
      have h2 : 𝒢        (-2 * (n : ℝ) * ε) ≤ ε := by nlinarith [hexp_tail, hε_small]
      have h3 : 197 * ε ≤ s / 2 := by
        have hε_s2 : ε ≤ s ^ 2 := by
          rw [← hs12]
          exact pow_le_pow_of_le_one hs_pos.le hs1 (by norm_num)
        nlinarith [hs, hs_pos]
      have h4 : |φ| / 2 ≤ s / 2 := by
        have hs4 : s ^ 4 ≤ s := by
          have := pow_le_pow_of_le_one hs_pos.le hs1 (by norm_num : 1 ≤ 4)
          simpa using this
        have hφ_le : |φ| ≤ s ^ 4 := hφ
        linarith
      linarith
    have hE_t_bd : ‖E_t‖ ≤ s := by
      have hnorm_eq : ‖E_t‖ = (Real.pi ^ 2 / 12) * |θ| ^ 3 / (ε ^ 3 * ‖w‖) := by
        simp only [E_t, norm_div, norm_neg, norm_mul, norm_pow, 𝓜             , mul_one,
          𝒸                , 𝒴               , abs_of_pos hε_pos,
          abs_of_pos 𝒱          , abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      rw [hnorm_eq]
      have hpi : Real.pi ^ 2 / 12 ≤ 2 := by
        have hlt : Real.pi ^ 2 < 16 := by nlinarith [𝔬              , 𝒱          ]
        linarith
      have hden : ε ^ 4 ≤ ε ^ 3 * ‖w‖ := by
        calc ε ^ 4 = ε ^ 3 * ε := by ring
          _ ≤ ε ^ 3 * ‖w‖ := mul_le_mul_of_nonneg_left hw_norm_ge (pow_nonneg hε_pos.le 3)
      have hnum : (Real.pi ^ 2 / 12) * |θ| ^ 3 ≤ 2 * (s ^ 17) ^ 3 := by
        have hth3 : |θ| ^ 3 ≤ (s ^ 17) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hθ 3
        exact mul_le_mul hpi hth3 (pow_nonneg (abs_nonneg θ) 3) (by norm_num)
      have hdiv_eq : (2 * (s ^ 17) ^ 3) / ε ^ 4 = 2 * s ^ 3 := by
        rw [← hs12]
        have hpow : 2 * (s ^ 17) ^ 3 = (2 * s ^ 3) * (s ^ 12) ^ 4 := by ring
        rw [hpow, mul_div_cancel_right₀ _ (by positivity)]
      have hs2 : 2 * s ^ 2 ≤ 1 := by
        have : s ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hs_pos.le hs 2
        linarith [show (1 / 100 : ℝ) ^ 2 ≤ 1 / 2 by norm_num]
      calc (Real.pi ^ 2 / 12) * |θ| ^ 3 / (ε ^ 3 * ‖w‖)
          ≤ (2 * (s ^ 17) ^ 3) / ε ^ 4 := div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 2 * s ^ 3 := hdiv_eq
        _ = (2 * s ^ 2) * s := by ring
        _ ≤ 1 * s := mul_le_mul_of_nonneg_right hs2 hs_pos.le
        _ = s := one_mul s
    have hE_p_bd : ‖E_p‖ ≤ s := by
      have hnorm_eq : ‖E_p‖ = |φ| ^ 2 * |θ| / (4 * ε * ‖w‖) := by
        simp only [E_p, norm_div, norm_neg, norm_mul, norm_pow, 𝓜             , one_mul,
          𝒸                , 𝒴               , abs_of_pos hε_pos,
          show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
      rw [hnorm_eq]
      have hden : 4 * ε ^ 2 ≤ 4 * ε * ‖w‖ := by
        calc 4 * ε ^ 2 = (4 * ε) * ε := by ring
          _ ≤ (4 * ε) * ‖w‖ := mul_le_mul_of_nonneg_left hw_norm_ge (by positivity)
      have hnum : |φ| ^ 2 * |θ| ≤ (s ^ 4) ^ 2 * s ^ 17 := by
        have h1 : |φ| ^ 2 ≤ (s ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hφ 2
        exact mul_le_mul h1 hθ (abs_nonneg _) (by positivity)
      have hdiv_eq : ((s ^ 4) ^ 2 * s ^ 17) / (4 * ε ^ 2) = s / 4 := by
        rw [← hs12]
        have hpow : (s ^ 4) ^ 2 * s ^ 17 = (s / 4) * (4 * (s ^ 12) ^ 2) := by ring
        rw [hpow, mul_div_cancel_right₀ _ (by positivity)]
      calc |φ| ^ 2 * |θ| / (4 * ε * ‖w‖)
          ≤ ((s ^ 4) ^ 2 * s ^ 17) / (4 * ε ^ 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = s / 4 := hdiv_eq
        _ ≤ s := by linarith
    have htri := norm_add_le (E_em + E_t) E_p
    have htri2 := norm_add_le E_em E_t
    linarith
  · -- Algebraic identity for integrand
    unfold integrand
    change P n (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) (𝒜           (Complex.I * (φ : ℂ))) *
        𝒜           ((n : ℂ) * w) = _
    rw [hPeq, ← 𝒻              ]
    have hexp_eq :
        ((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w - 𝒦           2 / 2 + E_em + (n : ℂ) * w =
        -(𝒦           2 / 2) + ((Real.pi * 𝒥         ((n : ℝ) / 3) : ℝ) : ℂ) +
        ((-(Real.pi ^ 2 / (12 * ε ^ 3)) * θ ^ 2 + -(1 / (4 * ε)) * φ ^ 2 : ℝ) : ℂ) +
        (E_em + E_t + E_p) := by
      linear_combination halg
    rw [hexp_eq, 𝒻              , 𝒻              , 𝒻              , cexp_neg_log_two_div_two]
    rw [← 𝓚                 , ← 𝓚                 , 𝕷           ]
    push_cast
    ring

private lemma tendsto_gaussian_interval :
    Tendsto (fun M : ℝ => ∫ u in (-M)..M, 𝒢        (-u ^ 2)) atTop (𝓝 (𝒥         Real.pi)) := by
  have hint : Integrable (fun u : ℝ => 𝒢        (-u ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have h1 := 𝔴                                               hint
    tendsto_neg_atTop_atBot tendsto_id
  have hval : ∫ u : ℝ, 𝒢        (-u ^ 2) = 𝒥         Real.pi := by
    have := integral_gaussian 1
    simpa using this
  rwa [hval] at h1

private lemma gaussian_box_ratio_tendsto :
    Tendsto (fun n : ℕ =>
      (1 / (2 * Real.pi) ^ 2) * (1 / 𝒥         2) *
      (∫ θ in (-deltaT n)..(deltaT n), 𝒢        (-(Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * θ ^ 2)) *
      (∫ φ in (-deltaP n)..(deltaP n), 𝒢        (-(1 / (4 * epsN n)) * φ ^ 2)) /
      (1 / ((2 : ℝ) ^ ((5 : ℝ) / 2) * 𝒥         3) / (n : ℝ))) atTop (𝓝 1) := by
  have hscale : ∀ (a d : ℝ), 0 < a →
      ∫ x in (-d)..d, 𝒢        (-a * x ^ 2) =
        (𝒥         a)⁻¹ * ∫ u in (-(𝒥         a * d))..(𝒥         a * d), 𝒢        (-u ^ 2) := by
    intro a d ha
    have hsq : ∀ x : ℝ, -a * x ^ 2 = -(𝒥         a * x) ^ 2 := by
      intro x; rw [mul_pow, 𝓘            ha.le]; ring
    simp_rw [hsq]
    have hsub := intervalIntegral.integral_comp_mul_left (f := fun u : ℝ => 𝒢        (-u ^ 2))
      (c := 𝒥         a) (a := -d) (b := d) (𝓆.mpr             ha).ne'
    simpa [mul_neg, smul_eq_mul] using hsub
  have hM1 : Tendsto (fun n : ℕ => 𝒥         (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n)
      atTop atTop := by
    have hev : ∀ᶠ n : ℕ in atTop,
        𝒥         (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n =
          (Real.pi / 𝒥         12) * (sN n)⁻¹ := by
      filter_upwards [𝒶                          1] with n hn
      have hpos : 0 < n := by omega
      have hs : 0 < sN n := sN_pos hpos
      have hs12 : (sN n) ^ 12 = epsN n := sN_pow_twelve hpos
      have h1 : Real.pi ^ 2 / (12 * (epsN n) ^ 3) =
          (Real.pi / (𝒥         12 * (sN n) ^ 18)) ^ 2 := by
        rw [div_pow, mul_pow, 𝓘            (by norm_num : (0 : ℝ) ≤ 12), ← hs12]
        ring
      rw [h1, 𝔍            (by positivity [𝒱          ])]
      unfold deltaT
      have hmul : Real.pi / (𝒥         12 * (sN n) ^ 18) * (sN n) ^ 17 =
          (Real.pi / 𝒥         12) * (sN n)⁻¹ := by
        have h12 : 𝒥         12 ≠ 0 := (𝓆.mpr             (by norm_num)).ne'
        field_simp [hs.ne', h12]
      exact hmul
    rw [tendsto_congr' hev]
    have hinv : Tendsto (fun n : ℕ => (sN n)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_sN (by filter_upwards [𝒶                          1] with n hn; exact sN_pos (by omega)))
    exact hinv.const_mul_atTop (div_pos 𝒱           (𝓆.mpr             (by norm_num)))
  have hM2 : Tendsto (fun n : ℕ => 𝒥         (1 / (4 * epsN n)) * deltaP n) atTop atTop := by
    have hev : ∀ᶠ n : ℕ in atTop,
        𝒥         (1 / (4 * epsN n)) * deltaP n = (1 / 2) * ((sN n)⁻¹) ^ 2 := by
      filter_upwards [𝒶                          1] with n hn
      have hpos : 0 < n := by omega
      have hs : 0 < sN n := sN_pos hpos
      have hs12 : (sN n) ^ 12 = epsN n := sN_pow_twelve hpos
      have h1 : 1 / (4 * epsN n) = (1 / (2 * (sN n) ^ 6)) ^ 2 := by
        rw [div_pow, one_pow, mul_pow, ← hs12]; ring
      rw [h1, 𝔍            (by positivity)]
      unfold deltaP
      field_simp [hs.ne']
    rw [tendsto_congr' hev]
    have hinv : Tendsto (fun n : ℕ => (sN n)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_sN (by filter_upwards [𝒶                          1] with n hn; exact sN_pos (by omega)))
    exact ((hinv.atTop_mul_atTop₀ hinv).congr (fun n => by ring)).const_mul_atTop (by norm_num)
  have h_eq : ∀ᶠ n : ℕ in atTop,
      (1 / (2 * Real.pi) ^ 2) * (1 / 𝒥         2) *
      (∫ θ in (-deltaT n)..(deltaT n), 𝒢        (-(Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * θ ^ 2)) *
      (∫ φ in (-deltaP n)..(deltaP n), 𝒢        (-(1 / (4 * epsN n)) * φ ^ 2)) /
      (1 / ((2 : ℝ) ^ ((5 : ℝ) / 2) * 𝒥         3) / (n : ℝ)) =
      (1 / Real.pi) *
        (∫ u in (-(𝒥         (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n))..
          (𝒥         (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n), 𝒢        (-u ^ 2)) *
        (∫ v in (-(𝒥         (1 / (4 * epsN n)) * deltaP n))..
          (𝒥         (1 / (4 * epsN n)) * deltaP n), 𝒢        (-v ^ 2)) := by
    filter_upwards [𝒶                          1] with n hn
    have hpos : 0 < n := by omega
    have hε : 0 < epsN n := epsN_pos hpos
    have hA : 0 < Real.pi ^ 2 / (12 * (epsN n) ^ 3) := by positivity [𝒱          ]
    have hB : 0 < 1 / (4 * epsN n) := by positivity
    rw [hscale _ _ hA, hscale _ _ hB, two_rpow_five_div_two]
    have hAB : 𝒥         (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * 𝒥         (1 / (4 * epsN n)) =
        𝒥         3 * (n : ℝ) / Real.pi := by
      rw [← 𝕬             hA.le]
      have hsq : Real.pi ^ 2 / (12 * (epsN n) ^ 3) * (1 / (4 * epsN n)) =
          (𝒥         3 * (n : ℝ) / Real.pi) ^ 2 := by
        have h1 := twelve_mul_n_mul_epsN_sq hpos
        rw [div_pow, mul_pow, 𝓘            (by norm_num : (0 : ℝ) ≤ 3)]
        have h2 : 48 * (epsN n) ^ 4 * (3 * (n : ℝ) ^ 2) = Real.pi ^ 4 := by
          calc 48 * (epsN n) ^ 4 * (3 * (n : ℝ) ^ 2) = (12 * (n : ℝ) * (epsN n) ^ 2) ^ 2 := by ring
            _ = (Real.pi ^ 2) ^ 2 := by rw [h1]
            _ = Real.pi ^ 4 := by ring
        field_simp [hε.ne', Real.pi_ne_zero]
        nlinarith [h2]
      rw [hsq, 𝔍            (by positivity [𝒱          ])]
    have hprod_inv :
        (𝒥         (Real.pi ^ 2 / (12 * (epsN n) ^ 3)))⁻¹ * (𝒥         (1 / (4 * epsN n)))⁻¹ =
          Real.pi / (𝒥         3 * (n : ℝ)) := by
      rw [← mul_inv, hAB, inv_div]
    have hne1 : 𝒥         2 ≠ 0 := (𝓆.mpr             (by norm_num)).ne'
    have hne2 : 𝒥         3 ≠ 0 := (𝓆.mpr             (by norm_num)).ne'
    have hne3 : (n : ℝ) ≠ 0 := 𝓑.mpr                hpos.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc (1 / (2 * Real.pi) ^ 2) * (1 / 𝒥         2) *
          ((𝒥         (Real.pi ^ 2 / (12 * (epsN n) ^ 3)))⁻¹ *
            ∫ u in (-(𝒥         (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n))..
              (𝒥         (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n), 𝒢        (-u ^ 2)) *
          ((𝒥         (1 / (4 * epsN n)))⁻¹ *
            ∫ v in (-(𝒥         (1 / (4 * epsN n)) * deltaP n))..
              (𝒥         (1 / (4 * epsN n)) * deltaP n), 𝒢        (-v ^ 2)) /
          (1 / (4 * 𝒥         2 * 𝒥         3) / (n : ℝ))
        = ((1 / (2 * Real.pi) ^ 2) * (1 / 𝒥         2) *
            ((𝒥         (Real.pi ^ 2 / (12 * (epsN n) ^ 3)))⁻¹ * (𝒥         (1 / (4 * epsN n)))⁻¹) /
            (1 / (4 * 𝒥         2 * 𝒥         3) / (n : ℝ))) *
          (∫ u in (-(𝒥         (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n))..
            (𝒥         (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n), 𝒢        (-u ^ 2)) *
          (∫ v in (-(𝒥         (1 / (4 * epsN n)) * deltaP n))..
            (𝒥         (1 / (4 * epsN n)) * deltaP n), 𝒢        (-v ^ 2)) := by ring
      _ = (1 / Real.pi) *
          (∫ u in (-(𝒥         (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n))..
            (𝒥         (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n), 𝒢        (-u ^ 2)) *
          (∫ v in (-(𝒥         (1 / (4 * epsN n)) * deltaP n))..
            (𝒥         (1 / (4 * epsN n)) * deltaP n), 𝒢        (-v ^ 2)) := by
        rw [hprod_inv]
        congr 2
        field_simp [hne1, hne2, hne3, hpi]
        ring
  rw [tendsto_congr' h_eq]
  have ht1 := tendsto_gaussian_interval.comp hM1
  have ht2 := tendsto_gaussian_interval.comp hM2
  have hlim := ((tendsto_const_nhds (x := (1 / Real.pi : ℝ))).mul ht1).mul ht2
  have hval : (1 / Real.pi) * 𝒥         Real.pi * 𝒥         Real.pi = 1 := by
    rw [mul_assoc, 𝕲                  𝒱.le          , one_div_mul_cancel Real.pi_ne_zero]
  rw [hval] at hlim
  exact hlim

private lemma continuous_integrand_joint (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => integrand n p.1 p.2) := by
  unfold integrand P
  refine (continuous_finsetProd _ fun k _ => ?_).mul ?_
  · refine continuous_const.add (Continuous.mul ?_ ?_)
    · split_ifs
      · exact 𝒯.comp                      (continuous_const.mul (𝒩.comp                         continuous_snd))
      · exact (𝒯.comp                      (continuous_const.mul (𝒩.comp                         continuous_snd))).inv₀
          fun p => 𝕖                   _
    · exact (𝒯.comp                      (continuous_const.add
        (continuous_const.mul (𝒩.comp                         continuous_fst)))).pow k
  · exact 𝒯.comp                      (continuous_const.mul (continuous_const.sub
      (continuous_const.mul (𝒩.comp                         continuous_fst))))

private lemma continuous_integrand_phi (n : ℕ) (θ : ℝ) :
    Continuous (fun φ : ℝ => integrand n θ φ) := by
  have h := (continuous_integrand_joint n).comp (continuous_const.prodMk continuous_id : Continuous (fun φ : ℝ => (θ, φ)))
  exact h

private lemma continuous_parametric_integrand (n : ℕ) (c d : ℝ) :
    Continuous (fun θ : ℝ => ∫ φ in c..d, integrand n θ φ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := integrand n) (continuous_integrand_joint n) c d

private lemma local_integral_tendsto_one :
    Tendsto (fun n : ℕ =>
      ((1 / ((2 * Real.pi : ℂ) ^ 2)) *
        ∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) /
        ((mainTerm n : ℝ) : ℂ)) atTop (𝓝 1) := by
  let G_ratio : ℕ → ℝ := fun n =>
    (1 / (2 * Real.pi) ^ 2) * (1 / 𝒥         2) *
    (∫ θ in (-deltaT n)..(deltaT n), 𝒢        (-(Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * θ ^ 2)) *
    (∫ φ in (-deltaP n)..(deltaP n), 𝒢        (-(1 / (4 * epsN n)) * φ ^ 2)) /
    (1 / ((2 : ℝ) ^ ((5 : ℝ) / 2) * 𝒥         3) / (n : ℝ))
  have hG_tendR : Tendsto G_ratio atTop (𝓝 1) := gaussian_box_ratio_tendsto
  have hG_tend : Tendsto (fun n : ℕ => ((G_ratio n : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h := 𝒩.continuousAt.tendsto.comp                         hG_tendR
    simpa [𝓛                ] using h
  have hdiff_zero : Tendsto (fun n : ℕ =>
      (((1 / ((2 * Real.pi : ℂ) ^ 2)) *
        ∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) /
        ((mainTerm n : ℝ) : ℂ)) - ((G_ratio n : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ n : ℕ in atTop,
        ‖(((1 / ((2 * Real.pi : ℂ) ^ 2)) *
          ∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) /
          ((mainTerm n : ℝ) : ℂ)) - ((G_ratio n : ℝ) : ℂ)‖ ≤
          6 * sN n * G_ratio n := by
      have hs_ev : ∀ᶠ n : ℕ in atTop, sN n ≤ 1 / 100 :=
        tendsto_sN.eventually (Iic_mem_nhds (by norm_num))
      filter_upwards [𝒶                          1, hs_ev] with n hn hs
      have hpos : 0 < n := by omega
      have hmt : 0 < mainTerm n := mainTerm_pos hpos
      have hmtC : ((mainTerm n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmt.ne'
      let C0 : ℝ := 1 / 𝒥         2 * 𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3))
      let gT : ℝ → ℝ := fun θ => 𝒢        (-(Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * θ ^ 2)
      let gP : ℝ → ℝ := fun φ => 𝒢        (-(1 / (4 * epsN n)) * φ ^ 2)
      have hG_eq : ((G_ratio n : ℝ) : ℂ) =
          ((1 / ((2 * Real.pi : ℂ) ^ 2)) *
            ∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n),
              ((C0 * (gT θ * gP φ) : ℝ) : ℂ)) / ((mainTerm n : ℝ) : ℂ) := by
        have hinner : ∀ θ : ℝ,
            ∫ φ in (-deltaP n)..(deltaP n), ((C0 * (gT θ * gP φ) : ℝ) : ℂ) =
              ((C0 * gT θ * ∫ φ in (-deltaP n)..(deltaP n), gP φ : ℝ) : ℂ) := by
          intro θ
          have h1 : (fun φ : ℝ => ((C0 * (gT θ * gP φ) : ℝ) : ℂ)) =
              (fun φ : ℝ => ((C0 * gT θ : ℝ) : ℂ) * ((gP φ : ℝ) : ℂ)) := by
            ext φ; push_cast; ring
          rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
          push_cast; ring
        simp_rw [hinner]
        have h2 : (fun θ : ℝ => ((C0 * gT θ * ∫ φ in (-deltaP n)..(deltaP n), gP φ : ℝ) : ℂ)) =
            (fun θ : ℝ => ((C0 * ∫ φ in (-deltaP n)..(deltaP n), gP φ : ℝ) : ℂ) * ((gT θ : ℝ) : ℂ)) := by
          ext θ; push_cast; ring
        rw [h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
        unfold G_ratio mainTerm
        simp only [C0, gT, gP]
        push_cast
        have hexp_ne : ((𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3)) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (𝒽            _).ne'
        have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (𝓑.mpr                hpos.ne')
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hd_ne : (((2 : ℝ) ^ ((5 : ℝ) / 2) * 𝒥         3 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by positivity)
        field_simp [hexp_ne, hn_ne, hpi_ne, hd_ne]
      have hcont_int : ∀ θ : ℝ, Continuous (fun φ : ℝ => integrand n θ φ) :=
        continuous_integrand_phi n
      have hcont_main : Continuous (fun θ : ℝ =>
          ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) :=
        continuous_parametric_integrand n (-deltaP n) (deltaP n)
      have hcont_g : Continuous (fun θ : ℝ =>
          ∫ φ in (-deltaP n)..(deltaP n), ((C0 * (gT θ * gP φ) : ℝ) : ℂ)) := by
        have hjoint : Continuous (fun p : ℝ × ℝ => ((C0 * (gT p.1 * gP p.2) : ℝ) : ℂ)) :=
          𝒩.comp                         (continuous_const.mul
            ((𝓙.comp                   (continuous_const.mul (continuous_fst.pow 2))).mul
             (𝓙.comp                   (continuous_const.mul (continuous_snd.pow 2)))))
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun θ φ => ((C0 * (gT θ * gP φ) : ℝ) : ℂ)) hjoint (-deltaP n) (deltaP n)
      have hsub_eq :
          (((1 / ((2 * Real.pi : ℂ) ^ 2)) *
            ∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) /
            ((mainTerm n : ℝ) : ℂ)) - ((G_ratio n : ℝ) : ℂ) =
          (1 / ((2 * Real.pi : ℂ) ^ 2) / ((mainTerm n : ℝ) : ℂ)) *
            ∫ θ in (-deltaT n)..(deltaT n),
              ∫ φ in (-deltaP n)..(deltaP n),
                (integrand n θ φ - ((C0 * (gT θ * gP φ) : ℝ) : ℂ)) := by
        rw [hG_eq, ← sub_div, ← mul_sub, ← intervalIntegral.integral_sub
          (hcont_main.intervalIntegrable _ _) (hcont_g.intervalIntegrable _ _)]
        have hinner_sub : ∀ θ : ℝ,
            (∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) -
            (∫ φ in (-deltaP n)..(deltaP n), ((C0 * (gT θ * gP φ) : ℝ) : ℂ)) =
            ∫ φ in (-deltaP n)..(deltaP n), (integrand n θ φ - ((C0 * (gT θ * gP φ) : ℝ) : ℂ)) := by
          intro θ
          rw [← intervalIntegral.integral_sub ((hcont_int θ).intervalIntegrable _ _)]
          refine Continuous.intervalIntegrable ?_ _ _
          exact 𝒩.comp                         (continuous_const.mul
            (continuous_const.mul (𝓙.comp                   (continuous_const.mul (continuous_id.pow 2)))))
        simp_rw [hinner_sub]
        ring
      rw [hsub_eq, norm_mul, norm_div, norm_div, norm_one, norm_pow, norm_mul,
        show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, 𝒸                , 𝒸                ,
        𝒴               , 𝒴               , abs_of_pos 𝒱          , abs_of_pos hmt]
      have hdT_pos : 0 ≤ deltaT n := pow_nonneg (sN_pos hpos).le 17
      have hdP_pos : 0 ≤ deltaP n := pow_nonneg (sN_pos hpos).le 4
      have hinner_bd : ∀ θ ∈ Set.Icc (-deltaT n) (deltaT n),
          ‖∫ φ in (-deltaP n)..(deltaP n), (integrand n θ φ - ((C0 * (gT θ * gP φ) : ℝ) : ℂ))‖ ≤
            (6 * sN n * C0 * gT θ) * ∫ φ in (-deltaP n)..(deltaP n), gP φ := by
        intro θ hθ
        have hpt : ∀ φ : ℝ, φ ∈ Set.Ioc (-deltaP n) (deltaP n) →
            ‖integrand n θ φ - ((C0 * (gT θ * gP φ) : ℝ) : ℂ)‖ ≤ (6 * sN n * C0 * gT θ) * gP φ := by
          intro φ hφ
          have hφ' : |φ| ≤ deltaP n := abs_le.mpr ⟨hφ.1.le, hφ.2⟩
          have hθ' : |θ| ≤ deltaT n := abs_le.mpr hθ
          rcases local_integrand_factor hpos hs hθ' hφ' with ⟨err, herr_bd, hfac⟩
          have hrew : integrand n θ φ - ((C0 * (gT θ * gP φ) : ℝ) : ℂ) =
              ((C0 * (gT θ * gP φ) : ℝ) : ℂ) * (𝒜           err - 1) := by
            rw [hfac]; simp only [C0, gT, gP, 𝓹                 ]; ring
          have hC0_nn : 0 ≤ C0 * (gT θ * gP φ) := by
            have h1 : 0 ≤ C0 := by positivity [𝒽           ]
            have h2 : 0 ≤ gT θ := 𝒿               _
            have h3 : 0 ≤ gP φ := 𝒿               _
            positivity
          rw [hrew, norm_mul, 𝒸                , 𝒴               , abs_of_nonneg hC0_nn]
          have herr1 : ‖err‖ ≤ 1 := by linarith
          have hexp1 : ‖𝒜           err - 1‖ ≤ 6 * sN n := by
            have := 𝕎                           herr1
            linarith
          have hmul := mul_le_mul_of_nonneg_left hexp1 hC0_nn
          linarith
        have h1 := intervalIntegral.norm_integral_le_of_norm_le (a := -deltaP n) (b := deltaP n)
          (by linarith) (𝒵                           hpt)
          (Continuous.intervalIntegrable (μ := volume) (continuous_const.mul
            (𝓙.comp                   (continuous_const.mul (continuous_id.pow 2)))) _ _)
        rw [intervalIntegral.integral_const_mul] at h1
        exact h1
      have houter_bd := intervalIntegral.norm_integral_le_of_norm_le (a := -deltaT n) (b := deltaT n)
        (by linarith)
        (𝒵                           fun θ hθ => hinner_bd θ ⟨hθ.1.le, hθ.2⟩)
        (Continuous.intervalIntegrable (μ := volume) ((continuous_const.mul
          (𝓙.comp                   (continuous_const.mul (continuous_id.pow 2)))).mul continuous_const) _ _)
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at houter_bd
      have hmul_out := mul_le_mul_of_nonneg_left houter_bd
        (div_nonneg (div_nonneg zero_le_one (sq_nonneg (2 * Real.pi))) hmt.le)
      have hrhs_eq :
          1 / (2 * Real.pi) ^ 2 / mainTerm n *
            (6 * sN n * C0 * (∫ θ in (-deltaT n)..(deltaT n), gT θ) *
              (∫ φ in (-deltaP n)..(deltaP n), gP φ)) = 6 * sN n * G_ratio n := by
        unfold G_ratio mainTerm
        simp only [C0, gT, gP]
        have hexp_ne : 𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3)) ≠ 0 := (𝒽            _).ne'
        have hn_ne : (n : ℝ) ≠ 0 := 𝓑.mpr                hpos.ne'
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have hd_ne : (2 : ℝ) ^ ((5 : ℝ) / 2) * 𝒥         3 ≠ 0 := by positivity
        field_simp [hexp_ne, hn_ne, hpi_ne, hd_ne]
      linarith
    have hlim_rhs : Tendsto (fun n : ℕ => 6 * sN n * G_ratio n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 6 * sN n) atTop (𝓝 0) := by
        simpa using tendsto_sN.const_mul 6
      have h2 := h1.mul hG_tendR
      simpa only [zero_mul] using h2
    exact squeeze_zero' (𝒵                           fun _ => norm_nonneg _) hbd hlim_rhs
  have hsum := hdiff_zero.add hG_tend
  simpa using hsum

/-! ### Section 5: Elementary outer-region bound -/

private noncomputable def SK (K : ℕ) (θ φ : ℝ) : ℝ :=
  ∑ j ∈ 𝒪            K,
    ((1 - 𝒬        ((2 * (j : ℝ) + 1) * θ + φ)) +
     (1 - 𝒬        ((2 * (j : ℝ) + 2) * θ - φ)))

private lemma one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - 𝒬        x := by
  linarith [𝕸               x]

private lemma one_sub_cos_ge_sq_div_five {x : ℝ} (hx : |x| ≤ Real.pi) :
    x ^ 2 / 5 ≤ 1 - 𝒬        x := by
  have h1 : 1 - 𝒬        x = 2 * 𝒰        (x / 2) ^ 2 := by
    have := 𝔪                (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at this
    nlinarith [𝓰                      (x / 2)]
  rw [h1]
  have hsin : (2 / Real.pi) * |x / 2| ≤ |𝒰        (x / 2)| := by
    have habs : |x / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h := 𝔁               (abs_nonneg (x / 2)) habs
    rcases le_or_gt 0 (x / 2) with hpos | hneg
    · rw [abs_of_nonneg hpos] at h ⊢
      exact le_trans h (le_abs_self _)
    · rw [abs_of_neg hneg] at h ⊢
      have : 𝒰        (-(x / 2)) = -𝒰        (x / 2) := 𝓮            (x / 2)
      rw [this] at h
      linarith [neg_le_abs (𝒰        (x / 2))]
  have hsq : ((2 / Real.pi) * |x / 2|) ^ 2 ≤ 𝒰        (x / 2) ^ 2 := by
    have hnn : 0 ≤ (2 / Real.pi) * |x / 2| := by positivity [𝒱          ]
    nlinarith [sq_abs (𝒰        (x / 2)), abs_nonneg (𝒰        (x / 2)), hsin]
  have hpi : Real.pi ^ 2 ≤ 10 := by
    nlinarith [𝕱            , 𝒱          ]
  have hval : ((2 / Real.pi) * |x / 2|) ^ 2 = x ^ 2 / Real.pi ^ 2 := by
    rw [mul_pow, sq_abs, div_pow, div_pow]
    field_simp [Real.pi_ne_zero]
  rw [hval] at hsq
  have hdiv : x ^ 2 / 10 ≤ x ^ 2 / Real.pi ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg x) (sq_pos_of_pos 𝒱          ) hpi
  linarith

private lemma one_sub_cos_sub_le (x y : ℝ) :
    1 - 𝒬        (x - y) ≤ 2 * ((1 - 𝒬        x) + (1 - 𝒬        y)) := by
  have h0 : ∀ t : ℝ, 1 - 𝒬        t = 2 * 𝒰        (t / 2) ^ 2 := by
    intro t
    have := 𝔪                (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at this
    nlinarith [𝓰                      (t / 2)]
  rw [h0 (x - y), h0 x, h0 y]
  have hsub : (x - y) / 2 = x / 2 - y / 2 := by ring
  rw [hsub, 𝔱           ]
  have h1 : |𝒰        (x / 2) * 𝒬        (y / 2) - 𝒬        (x / 2) * 𝒰        (y / 2)| ≤
      |𝒰        (x / 2)| + |𝒰        (y / 2)| := by
    calc |𝒰        (x / 2) * 𝒬        (y / 2) - 𝒬        (x / 2) * 𝒰        (y / 2)|
        ≤ |𝒰        (x / 2) * 𝒬        (y / 2)| + |𝒬        (x / 2) * 𝒰        (y / 2)| :=
          abs_sub _ _
      _ = |𝒰        (x / 2)| * |𝒬        (y / 2)| + |𝒬        (x / 2)| * |𝒰        (y / 2)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |𝒰        (x / 2)| * 1 + 1 * |𝒰        (y / 2)| :=
          add_le_add (mul_le_mul_of_nonneg_left (𝔜                   _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (𝔜                   _) (abs_nonneg _))
      _ = |𝒰        (x / 2)| + |𝒰        (y / 2)| := by ring
  have h2 : (𝒰        (x / 2) * 𝒬        (y / 2) - 𝒬        (x / 2) * 𝒰        (y / 2)) ^ 2 ≤
      (|𝒰        (x / 2)| + |𝒰        (y / 2)|) ^ 2 := by
    nlinarith [sq_abs (𝒰        (x / 2) * 𝒬        (y / 2) - 𝒬        (x / 2) * 𝒰        (y / 2)),
      abs_nonneg (𝒰        (x / 2) * 𝒬        (y / 2) - 𝒬        (x / 2) * 𝒰        (y / 2)),
      abs_nonneg (𝒰        (x / 2)), abs_nonneg (𝒰        (y / 2)), h1]
  have h3 : (|𝒰        (x / 2)| + |𝒰        (y / 2)|) ^ 2 ≤
      2 * (𝒰        (x / 2) ^ 2 + 𝒰        (y / 2) ^ 2) := by
    nlinarith [sq_nonneg (|𝒰        (x / 2)| - |𝒰        (y / 2)|),
      sq_abs (𝒰        (x / 2)), sq_abs (𝒰        (y / 2))]
  linarith

private lemma one_sub_cos_add_le (x y : ℝ) :
    1 - 𝒬        (x + y) ≤ 2 * ((1 - 𝒬        x) + (1 - 𝒬        y)) := by
  have h := one_sub_cos_sub_le x (-y)
  simpa [sub_neg_eq_add, 𝔎           ] using h

private lemma abs_sum_cos_mul_sin_le (K : ℕ) (θ φ : ℝ) :
    |∑ j ∈ 𝒪            K, 𝒬        ((2 * (j : ℝ) + 1) * θ + φ)| * |𝒰        θ| ≤ 1 := by
  have htel : 2 * 𝒰        θ * ∑ j ∈ 𝒪            K, 𝒬        ((2 * (j : ℝ) + 1) * θ + φ) =
      𝒰        (2 * (K : ℝ) * θ + φ) - 𝒰        φ := by
    induction K with
    | zero => simp
    | succ m ih =>
      rw [𝓃                    , mul_add, ih]
      have hstep : 2 * 𝒰        θ * 𝒬        ((2 * (m : ℝ) + 1) * θ + φ) =
          𝒰        (2 * ((m + 1 : ℕ) : ℝ) * θ + φ) - 𝒰        (2 * (m : ℝ) * θ + φ) := by
        have h1 : 2 * ((m + 1 : ℕ) : ℝ) * θ + φ = ((2 * (m : ℝ) + 1) * θ + φ) + θ := by
          push_cast; ring
        have h2 : 2 * (m : ℝ) * θ + φ = ((2 * (m : ℝ) + 1) * θ + φ) - θ := by ring
        rw [h1, h2, 𝕮           , 𝔱           ]
        ring
      linarith
  have hbd : |2 * 𝒰        θ * ∑ j ∈ 𝒪            K, 𝒬        ((2 * (j : ℝ) + 1) * θ + φ)| ≤ 2 := by
    rw [htel]
    calc |𝒰        (2 * (K : ℝ) * θ + φ) - 𝒰        φ|
        ≤ |𝒰        (2 * (K : ℝ) * θ + φ)| + |𝒰        φ| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (𝔛                   _) (𝔛                   _)
      _ = 2 := by norm_num
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbd
  linarith

private lemma norm_one_add_mul_exp_le {x α : ℝ} (hx0 : 1 / 3 ≤ x) (hx1 : x ≤ 1) :
    ‖(1 : ℂ) + ((x : ℝ) : ℂ) * 𝒜           (Complex.I * (α : ℂ))‖ ≤
      (1 + x) * 𝒢        (-(1 / 12 : ℝ) * (1 - 𝒬        α)) := by
  have hsq : ‖(1 : ℂ) + ((x : ℝ) : ℂ) * 𝒜           (Complex.I * (α : ℂ))‖ ^ 2 =
      (1 + x) ^ 2 - 2 * x * (1 - 𝒬        α) := by
    rw [𝔾              , 𝕏                   ]
    have hre : ((1 : ℂ) + ((x : ℝ) : ℂ) * 𝒜           (Complex.I * (α : ℂ))).re =
        1 + x * 𝒬        α := by
      rw [𝓳             , 𝓲             , 𝕐             , 𝓺                , 𝔙                ,
        𝓿             ]
      simp
    have him : ((1 : ℂ) + ((x : ℝ) : ℂ) * 𝒜           (Complex.I * (α : ℂ))).im =
        x * 𝒰        α := by
      rw [𝔀             , 𝕀             , 𝕒             , 𝓺                , 𝔙                ,
        𝕘             ]
      simp
    rw [hre, him]
    nlinarith [𝓰                      α]
  have hcoef : (1 / 6 : ℝ) * (1 + x) ^ 2 ≤ 2 * x := by nlinarith
  have h1 : ‖(1 : ℂ) + ((x : ℝ) : ℂ) * 𝒜           (Complex.I * (α : ℂ))‖ ^ 2 ≤
      (1 + x) ^ 2 * (1 - (1 / 6 : ℝ) * (1 - 𝒬        α)) := by
    rw [hsq]
    nlinarith [one_sub_cos_nonneg α, hcoef]
  have hexp : 1 - (1 / 6 : ℝ) * (1 - 𝒬        α) ≤ 𝒢        (-(1 / 6 : ℝ) * (1 - 𝒬        α)) := by
    linarith [𝓏                   (-(1 / 6 : ℝ) * (1 - 𝒬        α))]
  have h2 : ‖(1 : ℂ) + ((x : ℝ) : ℂ) * 𝒜           (Complex.I * (α : ℂ))‖ ^ 2 ≤
      ((1 + x) * 𝒢        (-(1 / 12 : ℝ) * (1 - 𝒬        α))) ^ 2 := by
    rw [mul_pow, ← 𝓢               ]
    have hmul : (2 : ℕ) * (-(1 / 12 : ℝ) * (1 - 𝒬        α)) = -(1 / 6 : ℝ) * (1 - 𝒬        α) := by
      push_cast; ring
    rw [hmul]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hexp (sq_nonneg _))
  have hnn : 0 ≤ (1 + x) * 𝒢        (-(1 / 12 : ℝ) * (1 - 𝒬        α)) := by
    positivity [𝒽           ]
  nlinarith [norm_nonneg ((1 : ℂ) + ((x : ℝ) : ℂ) * 𝒜           (Complex.I * (α : ℂ))),
    sq_nonneg (‖(1 : ℂ) + ((x : ℝ) : ℂ) * 𝒜           (Complex.I * (α : ℂ))‖ -
      (1 + x) * 𝒢        (-(1 / 12 : ℝ) * (1 - 𝒬        α)))]

private lemma sum_Icc_two_mul_one_sub_cos (K : ℕ) (θ φ : ℝ) :
    ∑ k ∈ 𝒲          1 (2 * K), (1 - 𝒬        ((k : ℝ) * θ + if Odd k then φ else -φ)) =
      SK K θ φ := by
  unfold SK
  induction K with
  | zero => simp
  | succ m ih =>
    have hIcc : 𝒲          1 (2 * (m + 1)) =
        insert (2 * m + 2) (insert (2 * m + 1) (𝒲          1 (2 * m))) := by
      ext k; simp only [𝓍             , 𝔢                ]; omega
    rw [hIcc, 𝓦                 (by simp), 𝓦                 (by simp), ih, 𝓃                    ]
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have heven : ¬ Odd (2 * m + 2) := by rw [𝓸                   ]; exact ⟨m + 1, by ring⟩
    simp only [hodd, heven, ↓reduceIte, 𝔓           , 𝓻           , 𝓷             , 𝔳           ]
    ring

private lemma norm_P_le_real_mul_exp {n K : ℕ} {ε θ φ : ℝ}
    (hε : 0 < ε) (hKn : K ≤ n) (hKε : 2 * (K : ℝ) * ε ≤ 1) :
    ‖P n (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) (𝒜           (Complex.I * (φ : ℂ)))‖ ≤
      (∏ k ∈ 𝒲          1 (2 * n), (1 + 𝒢        (-(k : ℝ) * ε))) *
        𝒢        (-(1 / 12 : ℝ) * SK K θ φ) := by
  unfold P
  rw [norm_prod]
  let f : ℕ → ℝ := fun k =>
    if k ≤ 2 * K then
      (1 + 𝒢        (-(k : ℝ) * ε)) *
        𝒢        (-(1 / 12 : ℝ) * (1 - 𝒬        ((k : ℝ) * θ + if Odd k then φ else -φ)))
    else 1 + 𝒢        (-(k : ℝ) * ε)
  have hpt : ∀ k ∈ 𝒲          1 (2 * n),
      ‖1 + (if Odd k then 𝒜           (Complex.I * (φ : ℂ))
        else (𝒜           (Complex.I * (φ : ℂ)))⁻¹) *
        (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k‖ ≤ f k := by
    intro k hk
    have harg : (if Odd k then 𝒜           (Complex.I * (φ : ℂ))
        else (𝒜           (Complex.I * (φ : ℂ)))⁻¹) *
        (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k =
      ((𝒢        (-(k : ℝ) * ε) : ℝ) : ℂ) *
        𝒜           (Complex.I * (((k : ℝ) * θ + if Odd k then φ else -φ : ℝ) : ℂ)) := by
      rw [← 𝓗                  , 𝓚                 , ← 𝒻              ]
      split_ifs
      · rw [← 𝒻              ]; congr 1; push_cast; ring
      · rw [← 𝓽              , ← 𝒻              ]; congr 1; push_cast; ring
    rw [harg]
    simp only [f]
    by_cases hle : k ≤ 2 * K
    · rw [if_pos hle]
      have hx1 : 𝒢        (-(k : ℝ) * ε) ≤ 1 :=
        𝕶.mpr                   (by nlinarith [𝓴               (α := ℝ) k])
      have hx0 : 1 / 3 ≤ 𝒢        (-(k : ℝ) * ε) := by
        have hkε : (k : ℝ) * ε ≤ 1 := by
          have hk' : (k : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hle
          nlinarith
        have he3 : 𝒢        1 ≤ 3 := le_of_lt (𝔣.trans                  (by norm_num))
        calc (1 / 3 : ℝ) ≤ (𝒢        1)⁻¹ := by
              rw [one_div]; exact inv_anti₀ (𝒽            1) he3
          _ = 𝒢        (-1) := (𝓒            1).symm
          _ ≤ 𝒢        (-(k : ℝ) * ε) := 𝓂.mpr               (by linarith)
      exact norm_one_add_mul_exp_le hx0 hx1
    · rw [if_neg hle]
      calc ‖(1 : ℂ) + ((𝒢        (-(k : ℝ) * ε) : ℝ) : ℂ) *
              𝒜           (Complex.I * (((k : ℝ) * θ + if Odd k then φ else -φ : ℝ) : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖((𝒢        (-(k : ℝ) * ε) : ℝ) : ℂ) *
              𝒜           (Complex.I * (((k : ℝ) * θ + if Odd k then φ else -φ : ℝ) : ℂ))‖ :=
            norm_add_le _ _
        _ = 1 + 𝒢        (-(k : ℝ) * ε) := by
            rw [norm_one, norm_mul, 𝒸                , 𝒴               ,
              abs_of_pos (𝒽            _), 𝒳               ]
            simp
  have hprod_le :
      (∏ k ∈ 𝒲          1 (2 * n),
        ‖1 + (if Odd k then 𝒜           (Complex.I * (φ : ℂ))
          else (𝒜           (Complex.I * (φ : ℂ)))⁻¹) *
          (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k‖) ≤
      ∏ k ∈ 𝒲          1 (2 * n), f k :=
    𝕤                   (fun _ _ => norm_nonneg _) hpt
  have hprod_eq : ∏ k ∈ 𝒲          1 (2 * n), f k =
      (∏ k ∈ 𝒲          1 (2 * n), (1 + 𝒢        (-(k : ℝ) * ε))) *
        𝒢        (-(1 / 12 : ℝ) * SK K θ φ) := by
    have hsplit : 𝒲          1 (2 * n) = 𝒲          1 (2 * K) ∪ 𝒲          (2 * K + 1) (2 * n) := by
      ext k; simp only [𝓍             , 𝕥               ]; omega
    have hdisj : Disjoint (𝒲          1 (2 * K)) (𝒲          (2 * K + 1) (2 * n)) := by
      rw [𝕦                   ]; intro k h1 h2; simp only [𝓍             ] at h1 h2; omega
    rw [hsplit, 𝔡                 hdisj, 𝔡                 hdisj]
    have hleft : ∏ k ∈ 𝒲          1 (2 * K), f k =
        (∏ k ∈ 𝒲          1 (2 * K), (1 + 𝒢        (-(k : ℝ) * ε))) *
        𝒢        (-(1 / 12 : ℝ) * SK K θ φ) := by
      have h1 : ∏ k ∈ 𝒲          1 (2 * K), f k =
          ∏ k ∈ 𝒲          1 (2 * K),
            ((1 + 𝒢        (-(k : ℝ) * ε)) *
              𝒢        (-(1 / 12 : ℝ) * (1 - 𝒬        ((k : ℝ) * θ + if Odd k then φ else -φ)))) :=
        𝓔                 rfl fun k hk => by simp [f, (𝓍.mp              hk).2]
      rw [h1, 𝔈                      , ← 𝕴           ]
      congr 2
      rw [← 𝓵             , sum_Icc_two_mul_one_sub_cos]
    have hright : ∏ k ∈ 𝒲          (2 * K + 1) (2 * n), f k =
        ∏ k ∈ 𝒲          (2 * K + 1) (2 * n), (1 + 𝒢        (-(k : ℝ) * ε)) :=
      𝓔                 rfl fun k hk => by
        have : ¬ k ≤ 2 * K := by have := (𝓍.mp              hk).1; omega
        simp [f, this]
    rw [hleft, hright]; ring
  linarith

private lemma SK_outer_case4 {n : ℕ} (hn : 0 < n) (hs : sN n ≤ 1 / 100)
    {θ φ : ℝ} (hφ_pi : |φ| ≤ Real.pi) (hθ_le : |θ| ≤ deltaT n) (hφ_gt : deltaP n < |φ|) :
    let K : ℕ := 𝔫         (1 / (2 * epsN n))
    (1 / 1000 : ℝ) * ((sN n)⁻¹) ^ 2 ≤ SK K θ φ := by
  intro K
  let ε : ℝ := epsN n
  let s : ℝ := sN n
  have hs_pos : 0 < s := sN_pos hn
  have hε_pos : 0 < ε := epsN_pos hn
  have hs12 : s ^ 12 = ε := sN_pow_twelve hn
  have hε_small : ε ≤ 1 / 1000000 := by
    rw [← hs12]
    have : s ^ 12 ≤ (1 / 100 : ℝ) ^ 12 := pow_le_pow_left₀ hs_pos.le hs 12
    linarith [show (1 / 100 : ℝ) ^ 12 ≤ 1 / 1000000 by norm_num]
  have hK_le : (K : ℝ) ≤ 1 / (2 * ε) := 𝔑            (by positivity)
  have hK_gt : 1 / (2 * ε) - 1 < (K : ℝ) := 𝔞                    _
  have hK_ge : 1 / (3 * ε) ≤ (K : ℝ) := by
    have : (1 / (6 * ε) : ℝ) ≥ 1 := by
      rw [ge_iff_le, one_le_div (by positivity)]; linarith
    have hsplit : 1 / (2 * ε) - 1 / (3 * ε) = 1 / (6 * ε) := by field_simp [hε_pos.ne']; ring
    linarith
  have hSK_odd : ∑ j ∈ 𝒪            K, (1 - 𝒬        ((2 * (j : ℝ) + 1) * θ + φ)) ≤ SK K θ φ := by
    unfold SK
    exact 𝓋                 fun j _ => by linarith [one_sub_cos_nonneg ((2 * (j : ℝ) + 2) * θ - φ)]
  have hterm4 : ∀ j ∈ 𝒪            K,
      (deltaP n) ^ 2 / 20 ≤ 1 - 𝒬        ((2 * (j : ℝ) + 1) * θ + φ) := by
    intro j hj
    have hj_lt : 2 * (j : ℝ) + 1 ≤ 2 * (K : ℝ) := by
      have : j + 1 ≤ K := 𝔤.mp                hj
      have : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast this
      linarith
    have hshift : |(2 * (j : ℝ) + 1) * θ| ≤ deltaP n / 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have h1 : (2 * (j : ℝ) + 1) * |θ| ≤ (1 / ε) * deltaT n := by
        have h2K : 2 * (K : ℝ) ≤ 1 / ε := by
          have := mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 2)
          have hval : 2 * (1 / (2 * ε)) = 1 / ε := by field_simp [hε_pos.ne']
          linarith
        have ha : 2 * (j : ℝ) + 1 ≤ 1 / ε := by linarith
        exact mul_le_mul ha hθ_le (abs_nonneg _) (by positivity)
      have h2 : (1 / ε) * deltaT n = s * deltaP n := by
        unfold deltaT deltaP
        rw [← hs12]
        have hpow : s ^ 17 = (s * s ^ 4) * s ^ 12 := by ring
        rw [one_div_mul_eq_div, hpow, mul_div_cancel_right₀ _ (by positivity)]
      have h3 : s * deltaP n ≤ deltaP n / 2 := by
        have hdP_pos : 0 < deltaP n := by unfold deltaP; positivity
        nlinarith [hs, hdP_pos]
      linarith
    let u : ℝ := (2 * (j : ℝ) + 1) * θ + φ
    have hu_lo : deltaP n / 2 ≤ |u| := by
      have htri : |φ| ≤ |u| + |(2 * (j : ℝ) + 1) * θ| := by
        have : φ = u - (2 * (j : ℝ) + 1) * θ := by simp only [u]; ring
        rw [this]; exact abs_sub _ _
      linarith
    have hu_hi : |u| ≤ Real.pi + 1 / 2 := by
      have hdP1 : deltaP n ≤ 1 := by
        unfold deltaP
        exact pow_le_one₀ hs_pos.le (by linarith)
      calc |u| ≤ |(2 * (j : ℝ) + 1) * θ| + |φ| := abs_add_le _ _
        _ ≤ deltaP n / 2 + Real.pi := add_le_add hshift hφ_pi
        _ ≤ Real.pi + 1 / 2 := by linarith
    by_cases hu_pi : |u| ≤ Real.pi
    · have h1 := one_sub_cos_ge_sq_div_five hu_pi
      have h2 : (deltaP n / 2) ^ 2 ≤ u ^ 2 := by
        have := pow_le_pow_left₀ (by unfold deltaP; positivity) hu_lo 2
        rwa [sq_abs] at this
      linarith
    · have hu_gt : Real.pi < |u| := lt_of_not_ge hu_pi
      have hcos_neg : 𝒬        u ≤ 0 := by
        have hcos_eq : 𝒬        u = -𝒬        (|u| - Real.pi) := by
          have h1 : 𝒬        u = 𝒬        |u| := by
            rcases le_or_gt 0 u with h | h
            · rw [abs_of_nonneg h]
            · rw [abs_of_neg h, 𝔎           ]
          rw [h1]
          have h2 := 𝕹               (|u| - Real.pi)
          rw [sub_add_cancel] at h2
          exact h2
        have hnn : 0 ≤ 𝒬        (|u| - Real.pi) :=
          𝓥                          ⟨by linarith [𝒱          ], by linarith [𝓅               ]⟩
        linarith
      have hdP1 : deltaP n ≤ 1 := by unfold deltaP; exact pow_le_one₀ hs_pos.le (by linarith)
      have hsq1 : (deltaP n) ^ 2 / 20 ≤ 1 := by nlinarith [show 0 < deltaP n by unfold deltaP; positivity]
      linarith
  have hsum4 : (K : ℝ) * ((deltaP n) ^ 2 / 20) ≤ SK K θ φ := by
    have h1 : (K : ℝ) * ((deltaP n) ^ 2 / 20) = ∑ _j ∈ 𝒪            K, ((deltaP n) ^ 2 / 20) := by
      rw [𝓎               , 𝓨                , nsmul_eq_mul]
    rw [h1]
    exact le_trans (𝓋                 hterm4) hSK_odd
  have hfinal4 : (1 / 1000 : ℝ) * ((sN n)⁻¹) ^ 2 ≤ (K : ℝ) * ((deltaP n) ^ 2 / 20) := by
    have h1 : (1 / (3 * ε)) * ((deltaP n) ^ 2 / 20) ≤ (K : ℝ) * ((deltaP n) ^ 2 / 20) :=
      mul_le_mul_of_nonneg_right hK_ge (by positivity)
    have h2 : (1 / (3 * ε)) * ((deltaP n) ^ 2 / 20) = (1 / 60 : ℝ) * ((sN n)⁻¹) ^ 4 := by
      unfold deltaP
      have hε_eq : ε = (sN n) ^ 12 := hs12.symm
      rw [hε_eq, inv_pow]
      have hs_ne : sN n ≠ 0 := hs_pos.ne'
      have hden : (sN n) ^ 12 = ((sN n) ^ 4) ^ 2 * (sN n) ^ 4 := by ring
      rw [hden]
      field_simp [hs_ne]
      norm_num
    have h3 : (1 : ℝ) ≤ ((sN n)⁻¹) ^ 2 := by
      have : (1 : ℝ) ≤ (sN n)⁻¹ := (one_le_inv₀ hs_pos).mpr (by linarith)
      nlinarith
    have h4 : (1 / 1000 : ℝ) * ((sN n)⁻¹) ^ 2 ≤ (1 / 60 : ℝ) * ((sN n)⁻¹) ^ 4 := by
      nlinarith [sq_nonneg ((sN n)⁻¹)]
    linarith
  exact le_trans hfinal4 hsum4

private lemma SK_outer_lower_bound {n : ℕ} (hn : 0 < n) (hs : sN n ≤ 1 / 100)
    {θ φ : ℝ} (hθ_pi : |θ| ≤ Real.pi) (hφ_pi : |φ| ≤ Real.pi)
    (houter : deltaT n < |θ| ∨ deltaP n < |φ|) :
    let K : ℕ := 𝔫         (1 / (2 * epsN n))
    (1 / 1000 : ℝ) * ((sN n)⁻¹) ^ 2 ≤ SK K θ φ := by
  intro K
  let ε : ℝ := epsN n
  let s : ℝ := sN n
  have hs_pos : 0 < s := sN_pos hn
  have hε_pos : 0 < ε := epsN_pos hn
  have hs12 : s ^ 12 = ε := sN_pow_twelve hn
  have hε_small : ε ≤ 1 / 1000000 := by
    rw [← hs12]
    have : s ^ 12 ≤ (1 / 100 : ℝ) ^ 12 := pow_le_pow_left₀ hs_pos.le hs 12
    linarith [show (1 / 100 : ℝ) ^ 12 ≤ 1 / 1000000 by norm_num]
  have hK_le : (K : ℝ) ≤ 1 / (2 * ε) := 𝔑            (by positivity)
  have hK_gt : 1 / (2 * ε) - 1 < (K : ℝ) := 𝔞                    _
  have hK_ge : 1 / (3 * ε) ≤ (K : ℝ) := by
    have : (1 / (6 * ε) : ℝ) ≥ 1 := by
      rw [ge_iff_le, one_le_div (by positivity)]; linarith
    have hsplit : 1 / (2 * ε) - 1 / (3 * ε) = 1 / (6 * ε) := by field_simp [hε_pos.ne']; ring
    linarith
  have hK_big : (100000 : ℝ) ≤ (K : ℝ) := by
    have : (100000 : ℝ) ≤ 1 / (3 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hinv_s : ((s)⁻¹) ^ 2 ≤ 1 / (100 * ε) := by
    have hpow : (s)⁻¹ ^ 2 = s ^ 10 / ε := by
      rw [← hs12]
      have h1 : s ^ 10 = (s⁻¹ ^ 2) * s ^ 12 := by field_simp [hs_pos.ne']
      rw [h1, mul_div_cancel_right₀ _ (by positivity)]
    rw [hpow]
    have hs10 : s ^ 10 ≤ 1 / 100 := by
      have : s ^ 10 ≤ (1 / 100 : ℝ) ^ 10 := pow_le_pow_left₀ hs_pos.le hs 10
      linarith [show (1 / 100 : ℝ) ^ 10 ≤ 1 / 100 by norm_num]
    have h1 : s ^ 10 / ε ≤ (1 / 100) / ε := div_le_div_of_nonneg_right hs10 hε_pos.le
    have h2 : (1 / 100 : ℝ) / ε = 1 / (100 * ε) := by ring
    linarith
  have hinv_le_K : (1 / 1000 : ℝ) * ((sN n)⁻¹) ^ 2 ≤ (K : ℝ) / 100 := by
    have h1 : (1 / (100 * ε) : ℝ) ≤ (1 / (3 * ε) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : (sN n)⁻¹ ^ 2 ≤ (K : ℝ) := le_trans hinv_s (le_trans h1 hK_ge)
    linarith
  have hSK_odd : ∑ j ∈ 𝒪            K, (1 - 𝒬        ((2 * (j : ℝ) + 1) * θ + φ)) ≤ SK K θ φ := by
    unfold SK
    exact 𝓋                 fun j _ => by linarith [one_sub_cos_nonneg ((2 * (j : ℝ) + 2) * θ - φ)]
  -- Case 1: π/K ≤ |θ| ≤ π - π/K
  by_cases hcase1 : Real.pi / (K : ℝ) ≤ |θ| ∧ |θ| ≤ Real.pi - Real.pi / (K : ℝ)
  · have hsin_ge : 2 / (K : ℝ) ≤ |𝒰        θ| := by
      rcases le_or_gt |θ| (Real.pi / 2) with hhalf | hhalf
      · have h1 := 𝔁               (abs_nonneg θ) hhalf
        have h2 : |𝒰        θ| = 𝒰        |θ| := by
          rcases le_or_gt 0 θ with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (𝓈                                  h
              (le_trans (le_abs_self θ) hθ_pi))]
          · rw [abs_of_neg h, 𝓮           , abs_of_nonpos]
            have : 0 ≤ 𝒰        (-θ) := 𝓈                                  (by linarith)
              (by linarith [abs_of_neg h])
            rw [𝓮           ] at this; linarith
        rw [h2]
        have h3 : 2 / (K : ℝ) ≤ (2 / Real.pi) * |θ| := by
          have := mul_le_mul_of_nonneg_left hcase1.1 (by positivity [𝒱          ] : 0 ≤ 2 / Real.pi)
          have hval : 2 / Real.pi * (Real.pi / (K : ℝ)) = 2 / (K : ℝ) := by
            field_simp [Real.pi_ne_zero, hK_pos.ne']
          linarith
        linarith
      · have hsub : 0 ≤ Real.pi - |θ| := by linarith
        have hsub2 : Real.pi - |θ| ≤ Real.pi / 2 := by linarith
        have h1 := 𝔁               hsub hsub2
        have h2 : |𝒰        θ| = 𝒰        (Real.pi - |θ|) := by
          rw [𝕭              ]
          rcases le_or_gt 0 θ with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (𝓈                                  h
              (le_trans (le_abs_self θ) hθ_pi))]
          · rw [abs_of_neg h, 𝓮           , abs_of_nonpos]
            have : 0 ≤ 𝒰        (-θ) := 𝓈                                  (by linarith)
              (by linarith [abs_of_neg h])
            rw [𝓮           ] at this; linarith
        rw [h2]
        have h3 : 2 / (K : ℝ) ≤ (2 / Real.pi) * (Real.pi - |θ|) := by
          have := mul_le_mul_of_nonneg_left (by linarith [hcase1.2] : Real.pi / (K : ℝ) ≤ Real.pi - |θ|)
            (by positivity [𝒱          ] : 0 ≤ 2 / Real.pi)
          have hval : 2 / Real.pi * (Real.pi / (K : ℝ)) = 2 / (K : ℝ) := by
            field_simp [Real.pi_ne_zero, hK_pos.ne']
          linarith
        linarith
    have hcos_bd := abs_sum_cos_mul_sin_le K θ φ
    have hsum_cos : |∑ j ∈ 𝒪            K, 𝒬        ((2 * (j : ℝ) + 1) * θ + φ)| ≤ (K : ℝ) / 2 := by
      have h1 : |∑ j ∈ 𝒪            K, 𝒬        ((2 * (j : ℝ) + 1) * θ + φ)| * (2 / (K : ℝ)) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left hsin_ge (abs_nonneg _)) hcos_bd
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (K : ℝ) / 2)
      have hval : 2 / (K : ℝ) * ((K : ℝ) / 2) = 1 := by field_simp [hK_pos.ne']
      nlinarith
    have hsum_odd : (K : ℝ) / 2 ≤ ∑ j ∈ 𝒪            K, (1 - 𝒬        ((2 * (j : ℝ) + 1) * θ + φ)) := by
      rw [𝓬                     , 𝓎               , 𝓨                , nsmul_eq_mul, mul_one]
      linarith [(abs_le.mp hsum_cos).2]
    linarith [hSK_odd, hinv_le_K]
  -- Case 2: |θ| > π - π/K
  by_cases hcase2 : Real.pi - Real.pi / (K : ℝ) < |θ|
  · let K' : ℕ := K / 8
    have hK'_le : K' ≤ K := Nat.div_le_self K 8
    have hK'_real_le : (K' : ℝ) ≤ (K : ℝ) / 8 := by
      have h1 : 8 * K' ≤ K := 𝔰              K 8
      have h2 : (8 : ℝ) * (K' : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1
      linarith
    have hK'_ge : (K : ℝ) / 8 - 1 ≤ (K' : ℝ) := by
      have h1 : K < 8 * (K' + 1) := by omega
      have h2 : (K : ℝ) < 8 * ((K' : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have hsum_sub : ∑ j ∈ 𝒪            K',
        ((1 - 𝒬        ((2 * (j : ℝ) + 1) * θ + φ)) +
         (1 - 𝒬        ((2 * (j : ℝ) + 2) * θ - φ))) ≤ SK K θ φ := by
      unfold SK
      exact 𝓶                                     (𝔟                 hK'_le)
        fun j _ _ => add_nonneg (one_sub_cos_nonneg _) (one_sub_cos_nonneg _)
    have hterm : ∀ j ∈ 𝒪            K',
        (1 / 2 : ℝ) ≤ (1 - 𝒬        ((2 * (j : ℝ) + 1) * θ + φ)) +
          (1 - 𝒬        ((2 * (j : ℝ) + 2) * θ - φ)) := by
      intro j hj
      have hj' : (j : ℝ) + 1 ≤ (K' : ℝ) := by
        have : j + 1 ≤ K' := 𝔤.mp                hj
        exact_mod_cast this
      have hadd := one_sub_cos_add_le ((2 * (j : ℝ) + 1) * θ + φ) ((2 * (j : ℝ) + 2) * θ - φ)
      have hang : ((2 * (j : ℝ) + 1) * θ + φ) + ((2 * (j : ℝ) + 2) * θ - φ) =
          (4 * (j : ℝ) + 3) * θ := by ring
      rw [hang] at hadd
      have hcos_le : 𝒬        ((4 * (j : ℝ) + 3) * θ) ≤ 0 := by
        rcases le_or_gt 0 θ with hpos | hneg
        · let t : ℝ := Real.pi - θ
          have ht0 : 0 ≤ t := by simp only [t]; linarith [abs_of_nonneg hpos]
          have ht1 : t ≤ Real.pi / (K : ℝ) := by
            simp only [t]; linarith [abs_of_nonneg hpos]
          have harg : (4 * (j : ℝ) + 3) * θ =
              (Real.pi - (4 * (j : ℝ) + 3) * t) + (((2 * j + 1 : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
            simp only [t]; push_cast; ring
          have hcos_eq : 𝒬        ((4 * (j : ℝ) + 3) * θ) =
              -𝒬        ((4 * (j : ℝ) + 3) * t) := by
            rw [harg, 𝔃                          , 𝔭              ]
          have h4t_le : (4 * (j : ℝ) + 3) * t ≤ Real.pi / 2 := by
            have h4 : 4 * (j : ℝ) + 3 ≤ 4 * (K' : ℝ) := by linarith
            calc (4 * (j : ℝ) + 3) * t ≤ (4 * (K' : ℝ)) * (Real.pi / (K : ℝ)) :=
                  mul_le_mul h4 ht1 ht0 (by positivity)
              _ ≤ (4 * ((K : ℝ) / 8)) * (Real.pi / (K : ℝ)) := by
                  nlinarith [hK'_real_le, div_nonneg 𝒱.le           hK_pos.le]
              _ = Real.pi / 2 := by field_simp [hK_pos.ne']; ring
          have hcos_nn : 0 ≤ 𝒬        ((4 * (j : ℝ) + 3) * t) :=
            𝓥                          ⟨by linarith [𝒱          , mul_nonneg (by positivity : 0 ≤ 4 * (j : ℝ) + 3) ht0], h4t_le⟩
          linarith
        · let t : ℝ := Real.pi + θ
          have ht0 : 0 ≤ t := by simp only [t]; linarith [abs_of_neg hneg]
          have ht1 : t ≤ Real.pi / (K : ℝ) := by
            simp only [t]; linarith [abs_of_neg hneg]
          have harg : (4 * (j : ℝ) + 3) * θ =
              -((Real.pi - (4 * (j : ℝ) + 3) * t) + (((2 * j + 1 : ℕ) : ℤ) : ℝ) * (2 * Real.pi)) := by
            simp only [t]; push_cast; ring
          have hcos_eq : 𝒬        ((4 * (j : ℝ) + 3) * θ) =
              -𝒬        ((4 * (j : ℝ) + 3) * t) := by
            rw [harg, 𝔎           , 𝔃                          , 𝔭              ]
          have h4t_le : (4 * (j : ℝ) + 3) * t ≤ Real.pi / 2 := by
            have h4 : 4 * (j : ℝ) + 3 ≤ 4 * (K' : ℝ) := by linarith
            calc (4 * (j : ℝ) + 3) * t ≤ (4 * (K' : ℝ)) * (Real.pi / (K : ℝ)) :=
                  mul_le_mul h4 ht1 ht0 (by positivity)
              _ ≤ (4 * ((K : ℝ) / 8)) * (Real.pi / (K : ℝ)) := by
                  nlinarith [hK'_real_le, div_nonneg 𝒱.le           hK_pos.le]
              _ = Real.pi / 2 := by field_simp [hK_pos.ne']; ring
          have hcos_nn : 0 ≤ 𝒬        ((4 * (j : ℝ) + 3) * t) :=
            𝓥                          ⟨by linarith [𝒱          , mul_nonneg (by positivity : 0 ≤ 4 * (j : ℝ) + 3) ht0], h4t_le⟩
          linarith
      linarith
    have hsum_ge : (K' : ℝ) / 2 ≤ ∑ j ∈ 𝒪            K',
        ((1 - 𝒬        ((2 * (j : ℝ) + 1) * θ + φ)) +
         (1 - 𝒬        ((2 * (j : ℝ) + 2) * θ - φ))) := by
      calc (K' : ℝ) / 2 = ∑ _j ∈ 𝒪            K', (1 / 2 : ℝ) := by
            rw [𝓎               , 𝓨                , nsmul_eq_mul]; ring
        _ ≤ _ := 𝓋                 hterm
    linarith [hsum_sub, hsum_ge, hK'_ge, hK_big, hinv_le_K]
  -- Now |θ| < π / K
  have hθ_lt : |θ| < Real.pi / (K : ℝ) := by
    by_contra h
    exact hcase1 ⟨not_lt.mp h, not_lt.mp hcase2⟩
  -- Case 3: deltaT n < |θ| < π / K
  by_cases hcase3 : deltaT n < |θ|
  · let L : ℕ := K / 2
    have h2L : 2 * L ≤ K := 𝔰              K 2
    have h2L_real : 2 * (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast h2L
    have hL_ge : 1 / (7 * ε) ≤ (L : ℝ) := by
      have h1 : K < 2 * (L + 1) := by omega
      have h2 : (K : ℝ) < 2 * ((L : ℝ) + 1) := by exact_mod_cast h1
      have h3 : (1 / (42 * ε) : ℝ) ≥ 1 := by
        rw [ge_iff_le, one_le_div (by positivity)]; linarith
      have h4 : 1 / (3 * ε) / 2 - 1 / (7 * ε) = 1 / (42 * ε) := by field_simp [hε_pos.ne']; ring
      linarith
    have h2Lθ_le : |2 * (L : ℝ) * θ| ≤ Real.pi := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ))]
      calc 2 * (L : ℝ) * |θ| ≤ (K : ℝ) * (Real.pi / (K : ℝ)) :=
            mul_le_mul h2L_real hθ_lt.le (abs_nonneg _) hK_pos.le
        _ = Real.pi := mul_div_cancel₀ Real.pi hK_pos.ne'
    have hpair_sum :
        (∑ j ∈ 𝒪            L,
          ((1 - 𝒬        ((2 * (j : ℝ) + 1) * θ + φ)) +
           (1 - 𝒬        ((2 * ((j + L : ℕ) : ℝ) + 1) * θ + φ)))) ≤ SK K θ φ := by
      have h1 : ∑ j ∈ 𝒪            L,
          ((1 - 𝒬        ((2 * (j : ℝ) + 1) * θ + φ)) +
           (1 - 𝒬        ((2 * ((j + L : ℕ) : ℝ) + 1) * θ + φ))) =
          ∑ j ∈ 𝒪            (2 * L), (1 - 𝒬        ((2 * (j : ℝ) + 1) * θ + φ)) := by
        rw [𝕠                     , two_mul, 𝕝                   ]
        congr 1
        refine 𝒾                rfl fun j _ => ?_
        have : L + j = j + L := add_comm L j
        rw [this]
      rw [h1]
      exact le_trans (𝓶                                     (𝔟                 h2L)
        fun _ _ _ => one_sub_cos_nonneg _) hSK_odd
    have hterm : ∀ j ∈ 𝒪            L,
        (2 * (L : ℝ) * θ) ^ 2 / 10 ≤
          (1 - 𝒬        ((2 * (j : ℝ) + 1) * θ + φ)) +
          (1 - 𝒬        ((2 * ((j + L : ℕ) : ℝ) + 1) * θ + φ)) := by
      intro j _
      have hsub := one_sub_cos_sub_le ((2 * ((j + L : ℕ) : ℝ) + 1) * θ + φ) ((2 * (j : ℝ) + 1) * θ + φ)
      have hang : ((2 * ((j + L : ℕ) : ℝ) + 1) * θ + φ) - ((2 * (j : ℝ) + 1) * θ + φ) =
          2 * (L : ℝ) * θ := by push_cast; ring
      rw [hang] at hsub
      have hge := one_sub_cos_ge_sq_div_five h2Lθ_le
      linarith
    have hsum_ge : (L : ℝ) * ((2 * (L : ℝ) * θ) ^ 2 / 10) ≤ SK K θ φ := by
      have h1 : (L : ℝ) * ((2 * (L : ℝ) * θ) ^ 2 / 10) =
          ∑ _j ∈ 𝒪            L, ((2 * (L : ℝ) * θ) ^ 2 / 10) := by
        rw [𝓎               , 𝓨                , nsmul_eq_mul]
      rw [h1]
      exact le_trans (𝓋                 hterm) hpair_sum
    have hL3 : (1 / (7 * ε)) ^ 3 ≤ (L : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hL_ge 3
    have hθ2 : (deltaT n) ^ 2 ≤ θ ^ 2 := by
      have := pow_le_pow_left₀ (pow_nonneg hs_pos.le 17) hcase3.le 2
      rwa [sq_abs] at this
    have hfinal : (1 / 1000 : ℝ) * ((sN n)⁻¹) ^ 2 ≤ (L : ℝ) * ((2 * (L : ℝ) * θ) ^ 2 / 10) := by
      have h1 : (L : ℝ) * ((2 * (L : ℝ) * θ) ^ 2 / 10) = (4 / 10 : ℝ) * (L : ℝ) ^ 3 * θ ^ 2 := by
        ring
      rw [h1]
      have h2 : (4 / 10 : ℝ) * (1 / (7 * ε)) ^ 3 * (deltaT n) ^ 2 ≤
          (4 / 10 : ℝ) * (L : ℝ) ^ 3 * θ ^ 2 := by
        have ha : (4 / 10 : ℝ) * (1 / (7 * ε)) ^ 3 ≤ (4 / 10 : ℝ) * (L : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hL3 (by norm_num)
        exact mul_le_mul ha hθ2 (by positivity) (by positivity)
      have h3 : (4 / 10 : ℝ) * (1 / (7 * ε)) ^ 3 * (deltaT n) ^ 2 = (4 / 3430 : ℝ) * ((sN n)⁻¹) ^ 2 := by
        unfold deltaT
        have hε_eq : ε = (sN n) ^ 12 := hs12.symm
        rw [hε_eq, div_pow, one_pow, mul_pow, inv_pow]
        have hs_ne : sN n ≠ 0 := hs_pos.ne'
        have hden : ((sN n) ^ 12) ^ 3 = ((sN n) ^ 17) ^ 2 * (sN n) ^ 2 := by ring
        rw [hden]
        field_simp [hs_ne]
        norm_num
      have h4 : (1 / 1000 : ℝ) * ((sN n)⁻¹) ^ 2 ≤ (4 / 3430 : ℝ) * ((sN n)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      exact le_trans h4 (by rw [← h3]; exact h2)
    exact le_trans hfinal hsum_ge
  -- Case 4: |θ| ≤ deltaT n and deltaP n < |φ|
  exact SK_outer_case4 hn hs hφ_pi (not_lt.mp hcase3) (houter.resolve_left hcase3)

private lemma outer_pointwise_bound {n : ℕ} (hn : 0 < n) (hs : sN n ≤ 1 / 100)
    {θ φ : ℝ} (hθ_pi : |θ| ≤ Real.pi) (hφ_pi : |φ| ≤ Real.pi)
    (houter : deltaT n < |θ| ∨ deltaP n < |φ|) :
    ‖integrand n θ φ‖ ≤
      2 * 𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3)) *
        𝒢        (-(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2) := by
  let ε : ℝ := epsN n
  let s : ℝ := sN n
  have hε_pos : 0 < ε := epsN_pos hn
  have hs_pos : 0 < s := sN_pos hn
  have hs12 : s ^ 12 = ε := sN_pow_twelve hn
  let K : ℕ := 𝔫         (1 / (2 * ε))
  have hKε : 2 * (K : ℝ) * ε ≤ 1 := by
    have h1 : (K : ℝ) ≤ 1 / (2 * ε) := 𝔑            (by positivity)
    have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * ε)
    have hval : 1 / (2 * ε) * (2 * ε) = 1 := by field_simp [hε_pos.ne']
    linarith
  have hKn : K ≤ n := by
    have h1 : 2 * (n : ℝ) * ε = Real.pi ^ 2 / (6 * ε) := by
      have := twelve_mul_n_mul_epsN_sq hn
      field_simp [hε_pos.ne']; linarith
    have h2 : 1 ≤ 2 * (n : ℝ) * ε := by
      have hε_sm : ε ≤ 1 / 2 := by
        rw [← hs12]
        have : s ^ 12 ≤ (1 / 100 : ℝ) ^ 12 := pow_le_pow_left₀ hs_pos.le hs 12
        linarith [show (1 / 100 : ℝ) ^ 12 ≤ 1 / 2 by norm_num]
      rw [h1, one_le_div (by positivity)]
      nlinarith [𝓅               ]
    have h3 : (K : ℝ) ≤ (n : ℝ) := by nlinarith [hKε, h2]
    exact_mod_cast h3
  have hPbd := norm_P_le_real_mul_exp hε_pos hKn hKε (θ := θ) (φ := φ)
  have hSK := SK_outer_lower_bound hn hs hθ_pi hφ_pi houter
  -- Also bound (∏ (1 + exp(-kε))) * exp(nε) ≤ 2 * exp(π √(n/3)) using local_integrand_factor at (0, 0)!
  have hreal_bd : (∏ k ∈ 𝒲          1 (2 * n), (1 + 𝒢        (-(k : ℝ) * ε))) * 𝒢        ((n : ℝ) * ε) ≤
      2 * 𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3)) := by
    have h0 := local_integrand_factor hn hs (θ := 0) (φ := 0)
      (by rw [abs_zero]; exact pow_nonneg hs_pos.le 17)
      (by rw [abs_zero]; exact pow_nonneg hs_pos.le 4)
    rcases h0 with ⟨err, herr_bd, hfac⟩
    have hP0 : integrand n 0 0 =
        (((∏ k ∈ 𝒲          1 (2 * n), (1 + 𝒢        (-(k : ℝ) * ε))) * 𝒢        ((n : ℝ) * ε) : ℝ) : ℂ) := by
      unfold integrand P
      simp only [𝒹                  , mul_zero, add_zero, sub_zero, 𝓖               , inv_one,
        ite_self, one_mul, 𝓹                 , 𝕁                  , 𝕊                 ,
        𝔗                 , 𝓚                 ]
      congr 1
      · refine 𝓔                 rfl fun k _ => ?_
        rw [← 𝓗                  ]; congr 2; push_cast; ring
    have hnorm_eq :
        (∏ k ∈ 𝒲          1 (2 * n), (1 + 𝒢        (-(k : ℝ) * ε))) * 𝒢        ((n : ℝ) * ε) =
        ‖integrand n 0 0‖ := by
      rw [hP0, 𝒸                , 𝒴               , abs_of_nonneg]
      exact mul_nonneg (𝕣                  fun _ _ => by positivity [𝒽           ]) (𝒿               _)
    rw [hnorm_eq, hfac]
    have hzero_mul : 𝒢        (-(Real.pi ^ 2 / (12 * epsN n ^ 3)) * 0 ^ 2) *
        𝒢        (-(1 / (4 * epsN n)) * 0 ^ 2) = 1 := by simp
    rw [hzero_mul, 𝔗                 , mul_one, norm_mul, 𝒸                , 𝒴               ,
      abs_of_pos (mul_pos (one_div_pos.mpr (𝓆.mpr             (by norm_num))) (𝒽            _)),
      𝒳               ]
    have herr_re : err.re ≤ 1 / 2 := by
      have := le_trans (𝓇                  err) herr_bd
      linarith
    have hexp_re : 𝒢        err.re ≤ 2 := by
      calc 𝒢        err.re ≤ 𝒢        (1 / 2) := 𝓂.mpr               herr_re
        _ ≤ 2 := by
          have h1 : (𝒢        (1 / 2)) ^ 2 = 𝒢        1 := by
            rw [← 𝓢               ]; norm_num
          have h2 : 𝒢        1 ≤ 3 := le_of_lt (𝔣.trans                  (by norm_num))
          nlinarith [𝒽            (1 / 2)]
    have hsq2 : (1 : ℝ) / 𝒥         2 ≤ 1 := by
      rw [div_le_one (𝓆.mpr             (by norm_num))]
      nlinarith [𝓘            (by norm_num : (0 : ℝ) ≤ 2), 𝕫                2]
    have hprod_le : (1 / 𝒥         2) * 𝒢        err.re ≤ 2 := by
      nlinarith [𝒽            err.re]
    calc 1 / 𝒥         2 * 𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3)) * 𝒢        err.re
        = (1 / 𝒥         2 * 𝒢        err.re) * 𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3)) := by ring
      _ ≤ 2 * 𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hprod_le (𝒿               _)
  unfold integrand
  rw [norm_mul, 𝒳               ]
  have hre : ((n : ℂ) * ((ε : ℂ) - Complex.I * (θ : ℂ))).re = (n : ℝ) * ε := by simp
  rw [hre]
  have hexp_mon : 𝒢        (-(1 / 12 : ℝ) * SK K θ φ) ≤
      𝒢        (-(1 / 12000 : ℝ) * ((s)⁻¹) ^ 2) :=
    𝓂.mpr               (by linarith)
  calc ‖P n (𝒜           (-(ε : ℂ) + Complex.I * (θ : ℂ))) (𝒜           (Complex.I * (φ : ℂ)))‖ *
        𝒢        ((n : ℝ) * ε)
      ≤ ((∏ k ∈ 𝒲          1 (2 * n), (1 + 𝒢        (-(k : ℝ) * ε))) *
          𝒢        (-(1 / 12 : ℝ) * SK K θ φ)) * 𝒢        ((n : ℝ) * ε) :=
        mul_le_mul_of_nonneg_right hPbd (𝒿               _)
    _ = ((∏ k ∈ 𝒲          1 (2 * n), (1 + 𝒢        (-(k : ℝ) * ε))) * 𝒢        ((n : ℝ) * ε)) *
          𝒢        (-(1 / 12 : ℝ) * SK K θ φ) := by ring
    _ ≤ (2 * 𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3))) *
          𝒢        (-(1 / 12000 : ℝ) * ((s)⁻¹) ^ 2) :=
        mul_le_mul hreal_bd hexp_mon (𝒿               _) (by positivity [𝒽           ])

/-! ### Section 6: Combine local and outer regions to prove `main` -/

private lemma tendsto_outer_bound_zero :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * 𝒢        (-(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2)) atTop (𝓝 0) := by
  have hbd : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * 𝒢        (-(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2) ≤
        ((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2 * (sN n) ^ 2 := by
    filter_upwards [𝒶                          1] with n hn
    have hpos : 0 < n := by omega
    have hs : 0 < sN n := sN_pos hpos
    have hε : 0 < epsN n := epsN_pos hpos
    have hs12 : (sN n) ^ 12 = epsN n := sN_pow_twelve hpos
    have hn_eq : (n : ℝ) = Real.pi ^ 2 / (12 * (sN n) ^ 24) := by
      have := twelve_mul_n_mul_epsN_sq hpos
      rw [← hs12] at this
      field_simp [hs.ne']
      linarith
    let u : ℝ := (1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2
    have hu : 0 < u := by positivity
    have hexp_ge : u ^ 13 / ((13 : ℕ).factorial : ℝ) ≤ 𝒢        u :=
      𝕰                             u hu.le 13
    have hexp_le : 𝒢        (-u) ≤ ((13 : ℕ).factorial : ℝ) / u ^ 13 := by
      rw [𝓒           ]
      have h1 := inv_anti₀ (by positivity : 0 < u ^ 13 / ((13 : ℕ).factorial : ℝ)) hexp_ge
      rwa [inv_div] at h1
    have hrew : -(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2 = -u := by simp only [u]; ring
    rw [hrew]
    calc (n : ℝ) * 𝒢        (-u)
        ≤ (n : ℝ) * (((13 : ℕ).factorial : ℝ) / u ^ 13) :=
          mul_le_mul_of_nonneg_left hexp_le (𝓴               n)
      _ = ((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2 / 12 * (sN n) ^ 2 := by
          rw [hn_eq]
          simp only [u]
          rw [mul_pow, ← pow_mul, inv_pow]
          have hpow : (sN n) ^ (2 * 13) = (sN n) ^ 24 * (sN n) ^ 2 := by ring
          rw [hpow]
          field_simp [hs.ne']
      _ ≤ ((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2 * (sN n) ^ 2 := by
          have hnn : 0 ≤ ((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2 * (sN n) ^ 2 := by
            positivity [𝒱          ]
          have heq : ((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2 / 12 * (sN n) ^ 2 =
              (((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2 * (sN n) ^ 2) / 12 := by ring
          rw [heq]
          exact div_le_self hnn (by norm_num)
  have hlim : Tendsto (fun n : ℕ =>
      ((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2 * (sN n) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ => (sN n) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_sN.pow 2
    simpa using hsq.const_mul (((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2)
  exact squeeze_zero' (𝒵                           fun n => by positivity [𝒽           ]) hbd hlim

private lemma double_integral_split_box (n : ℕ) :
    (∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) -
    (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) =
    (∫ θ in (-Real.pi)..(-deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
    (∫ θ in (deltaT n)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
    (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..(-deltaP n), integrand n θ φ) +
    (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (deltaP n)..Real.pi, integrand n θ φ) := by
  have hjoint := continuous_integrand_joint n
  have hint_outer : ∀ (a b c d : ℝ),
      IntervalIntegrable (fun θ : ℝ => ∫ φ in c..d, integrand n θ φ) volume a b := fun a b c d =>
    (continuous_parametric_integrand n c d).intervalIntegrable a b
  have h1a := intervalIntegral.integral_add_adjacent_intervals
    (hint_outer (-Real.pi) (-deltaT n) (-Real.pi) Real.pi)
    (hint_outer (-deltaT n) (deltaT n) (-Real.pi) Real.pi)
  have h1b := intervalIntegral.integral_add_adjacent_intervals
    (hint_outer (-Real.pi) (deltaT n) (-Real.pi) Real.pi)
    (hint_outer (deltaT n) Real.pi (-Real.pi) Real.pi)
  have h1 : (∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) =
      (∫ θ in (-Real.pi)..(-deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
      (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
      (∫ θ in (deltaT n)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) := by
    rw [← h1b, ← h1a]
  have hinner : ∀ θ : ℝ,
      (∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) =
      (∫ φ in (-Real.pi)..(-deltaP n), integrand n θ φ) +
      (∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) +
      (∫ φ in (deltaP n)..Real.pi, integrand n θ φ) := by
    intro θ
    have hc : Continuous (fun φ : ℝ => integrand n θ φ) := continuous_integrand_phi n θ
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-Real.pi) (-deltaP n))
      (hc.intervalIntegrable (μ := volume) (-deltaP n) (deltaP n))
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-Real.pi) (deltaP n))
      (hc.intervalIntegrable (μ := volume) (deltaP n) Real.pi)
    rw [← hb, ← ha]
  have h2 : (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) =
      (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..(-deltaP n), integrand n θ φ) +
      (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) +
      (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (deltaP n)..Real.pi, integrand n θ φ) := by
    simp_rw [hinner]
    rw [intervalIntegral.integral_add
        ((hint_outer (-deltaT n) (deltaT n) (-Real.pi) (-deltaP n)).add
         (hint_outer (-deltaT n) (deltaT n) (-deltaP n) (deltaP n)))
        (hint_outer (-deltaT n) (deltaT n) (deltaP n) Real.pi),
      intervalIntegral.integral_add
        (hint_outer (-deltaT n) (deltaT n) (-Real.pi) (-deltaP n))
        (hint_outer (-deltaT n) (deltaT n) (-deltaP n) (deltaP n))]
  rw [h1, h2]
  ring

private lemma rect_integral_norm_le {f : ℝ → ℝ → ℂ} {a b c d M : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (_hM : 0 ≤ M)
    (hbd : ∀ θ ∈ Set.Ioc a b, ∀ φ ∈ Set.Ioc c d, ‖f θ φ‖ ≤ M) :
    ‖∫ θ in a..b, ∫ φ in c..d, f θ φ‖ ≤ M * (b - a) * (d - c) := by
  have houter : ∀ θ ∈ 𝔶        a b, ‖∫ φ in c..d, f θ φ‖ ≤ M * (d - c) := by
    intro θ hθ
    rw [𝔄              hab] at hθ
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := M)
      (fun φ hφ => by rw [𝔄              hcd] at hφ; exact hbd θ hθ φ hφ)
    rwa [abs_of_nonneg (by linarith : 0 ≤ d - c)] at h1
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const houter
  rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at h2
  linarith

private lemma outer_integral_tendsto_zero :
    Tendsto (fun n : ℕ =>
      ((1 / ((2 * Real.pi : ℂ) ^ 2)) *
        ((∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) -
         (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ))) /
        ((mainTerm n : ℝ) : ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbd : ∀ᶠ n : ℕ in atTop,
      ‖((1 / ((2 * Real.pi : ℂ) ^ 2)) *
        ((∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) -
         (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ))) /
        ((mainTerm n : ℝ) : ℂ)‖ ≤
      (8 * ((2 : ℝ) ^ ((5 : ℝ) / 2) * 𝒥         3)) *
        ((n : ℝ) * 𝒢        (-(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2)) := by
    have hs_ev : ∀ᶠ n : ℕ in atTop, sN n ≤ 1 / 100 :=
      tendsto_sN.eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [𝒶                          1, hs_ev] with n hn hs
    have hpos : 0 < n := by omega
    have hs_pos : 0 < sN n := sN_pos hpos
    have hdT_pos : 0 ≤ deltaT n := pow_nonneg hs_pos.le 17
    have hdP_pos : 0 ≤ deltaP n := pow_nonneg hs_pos.le 4
    have hdT_pi : deltaT n ≤ Real.pi := by
      have : deltaT n ≤ 1 := by unfold deltaT; exact pow_le_one₀ hs_pos.le (by linarith)
      linarith [𝓅               ]
    have hdP_pi : deltaP n ≤ Real.pi := by
      have : deltaP n ≤ 1 := by unfold deltaP; exact pow_le_one₀ hs_pos.le (by linarith)
      linarith [𝓅               ]
    rw [double_integral_split_box n]
    let M : ℝ := 2 * 𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3)) *
      𝒢        (-(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2)
    have hM : 0 ≤ M := by positivity [𝒽           ]
    have hr1 : ‖∫ θ in (-Real.pi)..(-deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ‖ ≤
        M * (2 * Real.pi) ^ 2 := by
      have h := rect_integral_norm_le (a := -Real.pi) (b := -deltaT n) (c := -Real.pi) (d := Real.pi)
        (by linarith) (by linarith [𝒱          ]) hM fun θ hθ φ hφ => by
          have hθ_pi : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, by linarith [hθ.2]⟩
          have hφ_pi : |φ| ≤ Real.pi := abs_le.mpr ⟨hφ.1.le, hφ.2⟩
          by_cases hlt : θ < -deltaT n
          · exact outer_pointwise_bound hpos hs hθ_pi hφ_pi (Or.inl (by
              rw [abs_of_neg (by linarith)]; linarith))
          · have heq : θ = -deltaT n := le_antisymm hθ.2 (not_lt.mp hlt)
            subst heq
            have hcont : Continuous (fun t : ℝ => ‖integrand n t φ‖) :=
              ((continuous_integrand_joint n).comp (continuous_id.prodMk continuous_const)).norm
            have htend : Tendsto (fun t : ℝ => ‖integrand n t φ‖) (𝓝[<] (-deltaT n)) (𝓝 ‖integrand n (-deltaT n) φ‖) :=
              hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hev : ∀ᶠ t : ℝ in 𝓝[<] (-deltaT n), ‖integrand n t φ‖ ≤ M := by
              have hmem : Set.Ioo (-Real.pi) (-deltaT n) ∈ 𝓝[<] (-deltaT n) := by
                have hlt' : -Real.pi < -deltaT n := by
                  have : deltaT n < 1 := by
                    unfold deltaT
                    have : (sN n) ^ 17 ≤ (1 / 100 : ℝ) ^ 17 := pow_le_pow_left₀ hs_pos.le hs 17
                    linarith [show (1 / 100 : ℝ) ^ 17 < 1 by norm_num]
                  linarith [𝓅               ]
                exact Ioo_mem_nhdsLT hlt'
              filter_upwards [hmem] with t ht
              exact outer_pointwise_bound hpos hs
                (abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩) hφ_pi
                (Or.inl (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]))
            exact le_of_tendsto htend hev
      have hlen : (-deltaT n - -Real.pi) * (Real.pi - -Real.pi) ≤ (2 * Real.pi) ^ 2 := by
        nlinarith [𝒱          , hdT_pos]
      nlinarith
    have hr2 : ‖∫ θ in (deltaT n)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ‖ ≤
        M * (2 * Real.pi) ^ 2 := by
      have h := rect_integral_norm_le (a := deltaT n) (b := Real.pi) (c := -Real.pi) (d := Real.pi)
        hdT_pi (by linarith [𝒱          ]) hM fun θ hθ φ hφ =>
          outer_pointwise_bound hpos hs
            (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩) (abs_le.mpr ⟨hφ.1.le, hφ.2⟩)
            (Or.inl (by rw [abs_of_pos (by linarith [hθ.1])]; exact hθ.1))
      have hlen : (Real.pi - deltaT n) * (Real.pi - -Real.pi) ≤ (2 * Real.pi) ^ 2 := by
        nlinarith [𝒱          , hdT_pos]
      nlinarith
    have hr3 : ‖∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..(-deltaP n), integrand n θ φ‖ ≤
        M * (2 * Real.pi) ^ 2 := by
      have h := rect_integral_norm_le (a := -deltaT n) (b := deltaT n) (c := -Real.pi) (d := -deltaP n)
        (by linarith) (by linarith) hM fun θ hθ φ hφ => by
          have hθ_pi : |θ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          have hφ_pi : |φ| ≤ Real.pi := abs_le.mpr ⟨hφ.1.le, by linarith [hφ.2]⟩
          by_cases hlt : φ < -deltaP n
          · exact outer_pointwise_bound hpos hs hθ_pi hφ_pi (Or.inr (by
              rw [abs_of_neg (by linarith)]; linarith))
          · have heq : φ = -deltaP n := le_antisymm hφ.2 (not_lt.mp hlt)
            subst heq
            have hcont : Continuous (fun t : ℝ => ‖integrand n θ t‖) :=
              ((continuous_integrand_joint n).comp (continuous_const.prodMk continuous_id)).norm
            have htend : Tendsto (fun t : ℝ => ‖integrand n θ t‖) (𝓝[<] (-deltaP n)) (𝓝 ‖integrand n θ (-deltaP n)‖) :=
              hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hev : ∀ᶠ t : ℝ in 𝓝[<] (-deltaP n), ‖integrand n θ t‖ ≤ M := by
              have hmem : Set.Ioo (-Real.pi) (-deltaP n) ∈ 𝓝[<] (-deltaP n) := by
                have hlt' : -Real.pi < -deltaP n := by
                  have : deltaP n < 1 := by
                    unfold deltaP
                    have : (sN n) ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hs_pos.le hs 4
                    linarith [show (1 / 100 : ℝ) ^ 4 < 1 by norm_num]
                  linarith [𝓅               ]
                exact Ioo_mem_nhdsLT hlt'
              filter_upwards [hmem] with t ht
              exact outer_pointwise_bound hpos hs hθ_pi
                (abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩)
                (Or.inr (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]))
            exact le_of_tendsto htend hev
      have hlen : (deltaT n - -deltaT n) * (-deltaP n - -Real.pi) ≤ (2 * Real.pi) ^ 2 := by
        nlinarith [𝒱          , hdT_pos, hdP_pos, hdT_pi]
      nlinarith
    have hr4 : ‖∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (deltaP n)..Real.pi, integrand n θ φ‖ ≤
        M * (2 * Real.pi) ^ 2 := by
      have h := rect_integral_norm_le (a := -deltaT n) (b := deltaT n) (c := deltaP n) (d := Real.pi)
        (by linarith) hdP_pi hM fun θ hθ φ hφ =>
          outer_pointwise_bound hpos hs (θ := θ) (φ := φ)
            (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
            (abs_le.mpr ⟨by linarith [hφ.1], hφ.2⟩)
            (Or.inr (by rw [abs_of_pos (by linarith [hφ.1])]; exact hφ.1))
      have hlen : (deltaT n - -deltaT n) * (Real.pi - deltaP n) ≤ (2 * Real.pi) ^ 2 := by
        nlinarith [𝒱          , hdT_pos, hdP_pos, hdT_pi]
      nlinarith
    have hsum_norm :
        ‖(∫ θ in (-Real.pi)..(-deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
         (∫ θ in (deltaT n)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
         (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..(-deltaP n), integrand n θ φ) +
         (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (deltaP n)..Real.pi, integrand n θ φ)‖ ≤
        4 * M * (2 * Real.pi) ^ 2 := by
      have t1 := norm_add_le
        ((∫ θ in (-Real.pi)..(-deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
         (∫ θ in (deltaT n)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
         (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..(-deltaP n), integrand n θ φ))
        (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (deltaP n)..Real.pi, integrand n θ φ)
      have t2 := norm_add_le
        ((∫ θ in (-Real.pi)..(-deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
         (∫ θ in (deltaT n)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ))
        (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..(-deltaP n), integrand n θ φ)
      have t3 := norm_add_le
        (∫ θ in (-Real.pi)..(-deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ)
        (∫ θ in (deltaT n)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ)
      linarith
    have hmt : 0 < mainTerm n := mainTerm_pos hpos
    rw [norm_div, norm_mul, norm_div, norm_one, norm_pow, norm_mul,
      show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, 𝒸                , 𝒸                ,
      𝒴               , 𝒴               , abs_of_pos 𝒱          , abs_of_pos hmt]
    have hcoef_nn : 0 ≤ 1 / (2 * Real.pi) ^ 2 := div_nonneg zero_le_one (sq_nonneg _)
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_norm hcoef_nn) hmt.le
    have hval : 1 / (2 * Real.pi) ^ 2 * (4 * M * (2 * Real.pi) ^ 2) / mainTerm n =
        (8 * ((2 : ℝ) ^ ((5 : ℝ) / 2) * 𝒥         3)) *
          ((n : ℝ) * 𝒢        (-(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2)) := by
      unfold mainTerm
      simp only [M]
      have hexp_ne : 𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3)) ≠ 0 := (𝒽            _).ne'
      have hn_ne : (n : ℝ) ≠ 0 := 𝓑.mpr                hpos.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hd_ne : (2 : ℝ) ^ ((5 : ℝ) / 2) * 𝒥         3 ≠ 0 := by positivity
      field_simp [hexp_ne, hn_ne, hpi_ne, hd_ne]
      ring
    linarith
  have hlim : Tendsto (fun n : ℕ =>
      (8 * ((2 : ℝ) ^ ((5 : ℝ) / 2) * 𝒥         3)) *
        ((n : ℝ) * 𝒢        (-(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2))) atTop (𝓝 0) := by
    simpa using tendsto_outer_bound_zero.const_mul (8 * ((2 : ℝ) ^ ((5 : ℝ) / 2) * 𝒥         3))
  exact squeeze_zero' (𝒵                           fun _ => norm_nonneg _) hbd hlim

theorem main_proof :
    (fun n : ℕ => (a n : ℝ)) ~[atTop]
      (fun n : ℕ => 1 / ((2 : ℝ) ^ ((5 : ℝ) / 2) * 𝒥         3) *
        𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3)) / n) := by
  have hnz : ∀ᶠ n : ℕ in atTop, mainTerm n ≠ 0 := by
    filter_upwards [𝒶                          1] with n hn
    exact (mainTerm_pos (by omega)).ne'
  rw [show (fun n : ℕ => 1 / ((2 : ℝ) ^ ((5 : ℝ) / 2) * 𝒥         3) *
      𝒢        (Real.pi * 𝒥         ((n : ℝ) / 3)) / n) = mainTerm from rfl]
  rw [Asymptotics.isEquivalent_iff_tendsto_one hnz]
  have hC : Tendsto (fun n : ℕ => ((a n : ℝ) / mainTerm n : ℂ)) atTop (𝓝 1) := by
    have hEq : ∀ n : ℕ, ((a n : ℝ) / mainTerm n : ℂ) =
        (((1 / ((2 * Real.pi : ℂ) ^ 2)) *
          ∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) /
          ((mainTerm n : ℝ) : ℂ)) +
        (((1 / ((2 * Real.pi : ℂ) ^ 2)) *
          ((∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) -
           (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ))) /
          ((mainTerm n : ℝ) : ℂ)) := by
      intro n
      have ha := a_eq_double_integral n (epsN n)
      change ((a n : ℝ) : ℂ) / ((mainTerm n : ℝ) : ℂ) = _
      rw [ha]
      unfold integrand
      ring
    simp_rw [hEq]
    simpa using local_integral_tendsto_one.add outer_integral_tendsto_zero
  have hR := 𝕙.continuousAt.tendsto.comp                     hC
  have heqR : (fun n : ℕ => (((a n : ℝ) / mainTerm n : ℂ)).re) =
      (fun n : ℕ => (a n : ℝ) / mainTerm n) := by
    ext n
    have : ((a n : ℝ) / mainTerm n : ℂ) = (((a n : ℝ) / mainTerm n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, 𝓺                ]
  simpa [𝓛                , heqR, Pi.div_def] using hR

end OMA.S_oeis_a239241

theorem OMA.solution : type_of% @OMA.S_oeis_a239241.main :=
  OMA.S_oeis_a239241.main_proof



