import OMAStatements.S_mo_377397
open Algebra renaming smul_def → 𝒳,trace → 𝓒,trace_surjective → ł
open Algebra.IsIntegral renaming isIntegral → 𝔣
open Complex renaming norm_natCast → 𝓮,exp_add → 𝕁,normSq_eq_norm_sq → 𝕎,ofReal_injective → 𝕏,exp → 𝕡,norm_real → 𝕷,mul_conj → 𝕾,real_smul → ĺ,ofReal_sub → Ļ,ofReal_pow → ļ,ofReal_natCast → Ľ,norm_exp_ofReal_mul_I → ľ,exp_int_mul_two_pi_mul_I → Ŀ,exp_eq_one_iff → ŀ
open Filter renaming Tendsto → 𝔏,atTop → 𝔟,tendsto_add_atTop_nat → 𝕊
open Finset renaming mem_filter → 𝒜,sum_congr → 𝒢,mem_univ → 𝒦,univ → 𝒪,range → 𝒰,Icc → 𝒱,mul_sum → 𝒲,mem_Icc → 𝓀,sum_eq_single → 𝓃,mem_sigma → 𝓅,sum_le_sum → 𝓇,sum_eq_zero → 𝓈,card_univ → 𝓊,sum_const → 𝓎,mem_range → 𝓔,sum_mul → 𝓗,sum_bij → 𝓘,sum_range_succ → 𝓙,sum_insert → 𝓢,mem_singleton → 𝓣,mem_image → 𝓦,card_image_of_injective → 𝓧,sum_comm → 𝓩,mem_insert → 𝓫,mem_erase → 𝓰,sum_filter → 𝓹,card_insert_le → 𝓿,sum_empty → 𝔀,disjoint_left → 𝔂,card_le_card → 𝔅,range_zero → 𝔗,sum_apply → 𝔛,add_sum_erase → 𝔫,le_sup → 𝔮,sum_subset → 𝔴,sum_sigma → 𝔹,sum_pair → 𝕃,card_erase_of_mem → 𝕕,sum_sub_distrib → 𝕜,sum_range_succ' → 𝕝,sum_add_distrib → 𝕞,sum_singleton → 𝕨,induction_on → 𝕯,card_le_univ → 𝕰,card_biUnion → 𝕱,sum_biUnion → 𝕵,mem_biUnion → 𝕶,sup_lt_iff → 𝕽,sum_cons → 𝖆,card_bij → 𝖇,sum_ite → 𝖋,le_max' → 𝖌,sum_sigma' → Ň,sum_range_reflect → ň,sum_range_one → ŉ,sum_nonneg → Ŋ,sum_mul_sum → ŋ,sum_const_zero → Ō,sum_attach → ō,smul_sum → Ŏ,range_one → ŏ,prod_ne_zero_iff → Ő,prod_multiset_count → ő,prod_eq_zero → Œ,prod_dvd_prod_of_dvd → œ,prod_dvd_of_coprime → Ŕ,prod_const → ŕ,not_nonempty_iff_eq_empty → Ŗ,mul_prod_erase → ŗ,max'_mem → Ř,filter_subset → ř,eq_empty_iff_forall_notMem → Ś,dvd_sum → ś,dvd_prod_of_mem → Ŝ,cons_induction → ŝ,card_range → Ş,card_map → ş,card_insert_of_notMem → Š
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ → 𝔓
open Fintype renaming card → 𝓏,linearIndependent_iff → 𝔾,sum_prod_type' → 𝕚,ofFinite → 𝕻,card_fin → 𝕼,sum_prod_type_right → ķ,card_le_of_injective → ĸ,card_coe → Ĺ
open Function renaming Injective → 𝔇,comp_apply → Ĵ,Surjective → ĵ
open Int renaming toNat_of_nonneg → 𝒿,cast_natCast → 𝔢,natAbs_mul → 𝔭,prime_two → 𝔳,natCast_nonneg → 𝔷,cast_add → 𝕀,ofNat_dvd → 𝕠,cast_sub → 𝕭,units_eq_one_or → 𝖃,natAbs_pos → 𝖗,cast → ī
open Multiset renaming mem_toFinset → 𝓖,toFinset_card_of_nodup → ĭ,nsmul_singleton → Į,le_iff_subset → į,eq_of_le_of_card_le → İ,count_replicate_self → ı,count_pos → Ĳ,count_add → ĳ
open Nat renaming cast_nonneg → 𝒴,le_succ → 𝒸,pos_of_ne_zero → 𝒹,Coprime → 𝒻,cast_pos → 𝒾,div_add_mod → 𝓁,mod_lt → 𝓂,cast_mul → 𝓉,card → 𝓐,pow_pos → 𝓲,mem_divisors → 𝓴,cast_ne_zero → 𝓵,div_eq_zero_iff → 𝓶,mul_div_cancel_left → 𝓺,mod_eq_of_lt → 𝔃,mul_add_mod → 𝔉,mul_add_div → 𝔊,cast_pow → 𝔒,factorial_succ → 𝔖,add_sub_of_le → 𝔚,gcd_pos_of_pos_right → 𝔜,card_eq_fintype_card → 𝔞,sub_le → 𝔧,sub_self → 𝔨,cast_one → 𝔩,mul_div_cancel' → 𝔯,le_of_dvd → 𝔱,card_zmod → 𝔲,sub_add_cancel → 𝔵,add_sub_cancel → 𝔶,le_add_right → 𝕌,card_congr → 𝕖,eq_div_of_mul_eq_right → 𝕙,le_of_mul_le_mul_left → 𝕛,prime_two → 𝕟,strong_induction_on → 𝕦,le_mul_of_pos_right → 𝕧,succ_pos → 𝕩,mul_succ → 𝕪,cast_sub → 𝕫,card_Icc → 𝕬,divisors_prime_pow → 𝕮,totient_prime_pow → 𝕳,le_div_iff_mul_le → 𝕴,div_pos → 𝕸,div_lt_of_lt_mul → 𝕺,mul_le_mul_left → 𝖁,div_mul_cancel → 𝖅,totient_prime → 𝖊,succ_le_succ → 𝖐,gcd_mul_left → 𝖑,coprime_comm → 𝖒,cast_zero → 𝖚,zero_mul → 𝖛,zero_div → 𝖜,gcd_comm → 𝖝,cast_sum → 𝖞,cast_add → 𝖟,one_pos → Ā,mul_pos → ā,dvd_gcd → Ă,sub_lt → ă,cast → Ī
open Polynomial renaming eq_one_of_monic_natDegree_zero → 𝓋,coeff_eq_zero_of_natDegree_lt → 𝓍,coeff_zero_eq_eval_zero → 𝓓,degree_C_mul_X_pow_le → 𝓚,natDegree_pow → 𝓜,coeff_reverse → 𝓠,degree_eq_natDegree → 𝓥,natDegree_eq_of_degree_eq_some → 𝓨,mul_coeff_zero → 𝓯,leadingCoeff_ne_zero → 𝓸,natDegree_le_of_dvd → 𝓻,mem_roots → 𝓽,aeval_def → 𝓾,toLaurent_C_mul_T → 𝔁,monic_normalize → 𝔄,natDegree_prod → 𝔈,IsRoot → 𝔎,induction_on' → 𝔐,natDegree → 𝔡,revAt_le → 𝔤,eval_pow → 𝔥,eq_of_monic_of_associated → 𝔦,natDegree_mul → 𝕄,degree_eq_bot → 𝕆,toLaurent → 𝕐,nextCoeff → 𝕒,monic_one → 𝕓,coeff_mul → 𝕔,eval_mul → 𝕗,eval_map → 𝕘,eval_X → 𝕣,eval_C → 𝕤,toLaurent_injective → ą,toLaurent_apply → Ć,revAt → ć,nodup_roots → Ĉ,natDegree_sum_le_of_forall_le → ĉ,natDegree_map → Ċ,natDegree_le_iff_coeff_eq_zero → ċ,natDegree_X_sub_C → Č,natDegree_X_add_C → č,natDegree_C_mul → Ď,natDegree_C → ď,monic_X_sub_C → Đ,monic_X_add_C → đ,leadingCoeff_mul → Ē,leadingCoeff → ē,le_natDegree_of_ne_zero → Ĕ,isCoprime_X_sub_C_of_isUnit_sub → ĕ,finsetSum_coeff → Ė,eval_sub → ė,eval_finsetSum → Ę,dvd_iff_isRoot → Ě,degree_sum_le → ě,degree_mul' → Ĝ,degree_X_sub_C → ĝ,degree_C_mul_X_le → Ğ,coeff_zero → ğ,coeff_X_pow → Ġ,coeff_C_mul → ġ,card_roots' → Ģ,as_sum_range_C_mul_X_pow → ģ,aeval_algHom_apply → Ĥ,X_sub_C_ne_zero → ĥ,X_dvd_iff → Ħ,C_ne_zero → Ĩ,C_mul_X_pow_eq_monomial → ĩ
open Polynomial.Monic renaming sub_of_left → 𝔬
open Real renaming sqrt → 𝒞,log → 𝒵,exp → 𝒶,sqrt_nonneg → 𝓆,sqrt_le_sqrt → 𝓌,rpow_nonneg → 𝓳,sqrt_one → 𝓷,norm_of_nonneg → 𝔍,hasDerivAt_rpow_const → 𝔔,sqrt_mul → 𝔙,log_nonneg → 𝔪,rpow_sub_one → 𝔸,summable_pow_div_factorial → 𝕂,exp_le_exp → 𝕍,sqrt_mul_self → 𝕿,mul_self_sqrt → 𝖀,sqrt_eq_rpow → 𝖄,rpow_neg → 𝖕,rpow_add → 𝖖,sqrt_sq → 𝖘,sq_sqrt → 𝖙
open Set renaming singleton_subset_iff → 𝕢,right_mem_Icc → 𝖉,range → 𝖎,left_mem_Icc → 𝖏
open ZMod renaming castHom → 𝒥,val_coe_unit_coprime → 𝒩,natCast_zmod_val → 𝒬,intCast_zmod_eq_zero_iff_dvd → 𝒯,natCast_eq_zero_iff → 𝒷,unitOfCoprime → 𝒽,isUnit_iff_coprime → 𝓑,coe_unitOfCoprime → 𝓪,chineseRemainder → 𝓬,natCast_self → 𝓭,card_units_eq_totient → 𝓱,val_natCast_of_lt → 𝓼,card → 𝔑,pow_card → 𝔘,intCast_eq_intCast_iff_dvd_sub → 𝔰,ringEquivCongr → 𝕹


namespace MO377397Proof

open scoped BigOperators
open OMA.S_mo_377397 Polynomial

/-! ### Section 1: Additive characters on `ZMod c` -/

private lemma norm_exponential (c : ℕ) (x : ZMod c) : ‖exponential c x‖ = 1 := by
  simpa [exponential] using
    ľ                             (2 * Real.pi * (x.val : ℝ) / (c : ℝ))

private lemma exp_two_pi_I_int (m : ℤ) :
    𝕡           (((2 * Real.pi * (m : ℝ)) : ℂ) * Complex.I) = 1 := by
  have h : (((2 * Real.pi * (m : ℝ)) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Ŀ                               ]

private lemma exp_zmod_eq_int (c : ℕ) [NeZero c] (n : ℤ) :
    exponential c (n : ZMod c) =
      𝕡           (((2 * Real.pi * (n : ℝ) / (c : ℝ)) : ℂ) * Complex.I) := by
  unfold exponential
  have hc : (c : ℝ) ≠ 0 := 𝓵.mpr                (NeZero.ne c)
  have hmod : (((n : ZMod c).val : ℤ) : ZMod c) = (n : ZMod c) := by simp
  rw [𝔰                                  ] at hmod
  rcases hmod with ⟨q, hq⟩
  have hn : (n : ℝ) = ((n : ZMod c).val : ℝ) + (c : ℝ) * (q : ℝ) := by
    have hq' : n = ((n : ZMod c).val : ℤ) + (c : ℤ) * q := by linarith
    exact_mod_cast hq'
  have hsplit :
      (((2 * Real.pi * (n : ℝ) / (c : ℝ)) : ℂ) * Complex.I) =
        (((2 * Real.pi * ((n : ZMod c).val : ℝ) / (c : ℝ)) : ℂ) * Complex.I) +
        (((2 * Real.pi * (q : ℝ)) : ℂ) * Complex.I) := by
    have hr : 2 * Real.pi * (n : ℝ) / (c : ℝ) =
        2 * Real.pi * ((n : ZMod c).val : ℝ) / (c : ℝ) + 2 * Real.pi * (q : ℝ) := by
      rw [hn]; field_simp
    rw [← add_mul]
    exact congrArg (· * Complex.I) (by exact_mod_cast hr)
  rw [hsplit, 𝕁              , exp_two_pi_I_int, mul_one]

private lemma exponential_zero (c : ℕ) [NeZero c] : exponential c 0 = 1 := by
  simpa using exp_zmod_eq_int c 0

private lemma exponential_add (c : ℕ) [NeZero c] (x y : ZMod c) :
    exponential c (x + y) = exponential c x * exponential c y := by
  have hx : ((x.val : ℤ) : ZMod c) = x := by simp
  have hy : ((y.val : ℤ) : ZMod c) = y := by simp
  rw [← hx, ← hy, ← 𝕀           , exp_zmod_eq_int, exp_zmod_eq_int, exp_zmod_eq_int,
    ← 𝕁              ]
  congr 1
  push_cast
  ring

private lemma exponential_int_mul (c : ℕ) [NeZero c] (k : ℤ) (x : ZMod c) :
    exponential c ((k : ZMod c) * x) =
      𝕡           (((2 * Real.pi * (k : ℝ) * (x.val : ℝ) / (c : ℝ)) : ℂ) * Complex.I) := by
  have hx : ((x.val : ℤ) : ZMod c) = x := by simp
  conv_lhs => rw [← hx, ← Int.cast_mul, exp_zmod_eq_int]
  congr 1; push_cast; ring

private lemma exponential_nat_pow (c : ℕ) [NeZero c] (x : ZMod c) (m : ℕ) :
    exponential c x ^ m = exponential c ((m : ZMod c) * x) := by
  induction m with
  | zero => simp [exponential_zero]
  | succ m ih =>
    rw [pow_succ, ih, ← exponential_add]
    congr 1; push_cast; ring

private lemma exponential_eq_one_of_zero {c : ℕ} [NeZero c] {x : ZMod c} (hx : x ≠ 0) :
    exponential c x ≠ 1 := by
  intro h
  unfold exponential at h
  rw [ŀ                     ] at h
  rcases h with ⟨m, hm⟩
  have hc : (0 : ℝ) < (c : ℝ) := 𝒾.mpr            (𝒹                  (NeZero.ne c))
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm' : 2 * Real.pi * (x.val : ℝ) / (c : ℝ) = (m : ℝ) * (2 * Real.pi) := by
    have h1 : ((2 * Real.pi * (x.val : ℝ) / (c : ℝ) : ℝ) : ℂ) =
        (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      calc ((2 * Real.pi * (x.val : ℝ) / (c : ℝ) : ℝ) : ℂ) * Complex.I
          = (((2 * Real.pi * (x.val : ℝ) / (c : ℝ)) : ℂ) * Complex.I) := by push_cast; rfl
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    exact 𝕏                        h1
  have hxc : (x.val : ℝ) = (m : ℝ) * (c : ℝ) := by
    have h2 : 2 * Real.pi * (x.val : ℝ) = (m : ℝ) * (2 * Real.pi) * (c : ℝ) :=
      (div_eq_iff hc.ne').mp hm'
    nlinarith
  have hlt : x.val < c := x.val_lt
  have hpos : 0 < x.val := 𝒹                  (fun h0 => hx ((ZMod.val_eq_zero x).mp h0))
  have hm0 : (0 : ℤ) < m := by
    by_contra hle
    push Not at hle
    have : (m : ℝ) * (c : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) hc.le
    have : (0 : ℝ) < (x.val : ℝ) := 𝒾.mpr            hpos
    linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
  have : (c : ℝ) ≤ (x.val : ℝ) := by nlinarith
  have : (x.val : ℝ) < (c : ℝ) := Nat.cast_lt.mpr hlt
  linarith

private lemma sum_exponential (c : ℕ) [NeZero c] (a : ZMod c) :
    ∑ y : ZMod c, exponential c (a * y) = if a = 0 then (c : ℂ) else 0 := by
  split_ifs with ha
  · simp [ha, exponential_zero, 𝔑        ]
  · have hmul : (exponential c a - 1) * ∑ y : ZMod c, exponential c (a * y) = 0 := by
      rw [sub_mul, one_mul, 𝒲             ]
      have : ∑ y : ZMod c, exponential c a * exponential c (a * y) =
          ∑ y : ZMod c, exponential c (a * (y + 1)) := by
        refine 𝒢                rfl fun y _ => ?_
        rw [← exponential_add]; congr 1; ring
      rw [this]
      have hbij : ∑ y : ZMod c, exponential c (a * (y + 1)) =
          ∑ y : ZMod c, exponential c (a * y) :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod c)) (fun y => exponential c (a * y))
      rw [hbij, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (exponential_eq_one_of_zero ha))

/-! ### Section 2: Bombieri-Stepanov elementary proof of Weil's bound for prime moduli -/

section WeilPrime

section BombieriCurve

variable (p : ℕ) [hp : Fact p.Prime] {Fq : Type*} [Field Fq]

private abbrev LPoly (Fq : Type*) [CommSemiring Fq] := LaurentPolynomial Fq

private noncomputable def curveRel (β c : Fq) : (LPoly Fq)[X] :=
  X ^ p - X - C (LaurentPolynomial.T 1 + LaurentPolynomial.C β +
    LaurentPolynomial.C c * LaurentPolynomial.T (-1))

private lemma curveRel_monic_and_deg (β c : Fq) :
    (curveRel p β c).Monic ∧ (curveRel p β c).natDegree = p := by
  have : Nontrivial (LPoly Fq) := inferInstance
  have hp2 : 2 ≤ p := hp.out.two_le
  have hlt1 : (X : (LPoly Fq)[X]).degree < (X ^ p : (LPoly Fq)[X]).degree := by
    rw [degree_X, degree_X_pow]; exact_mod_cast (show 1 < p by omega)
  have hm1 : (X ^ p - X : (LPoly Fq)[X]).Monic := 𝔬                            (monic_X_pow p) hlt1
  have hd1 : (X ^ p - X : (LPoly Fq)[X]).degree = (p : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt hlt1, degree_X_pow]
  have hlt2 : (C (LaurentPolynomial.T 1 + LaurentPolynomial.C β +
      LaurentPolynomial.C c * LaurentPolynomial.T (-1)) : (LPoly Fq)[X]).degree <
      (X ^ p - X : (LPoly Fq)[X]).degree := by
    rw [hd1]; exact degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)
  unfold curveRel
  refine ⟨𝔬                            hm1 hlt2,
    𝓨                                         (by rw [degree_sub_eq_left_of_degree_lt hlt2, hd1])⟩

private lemma curveRel_monic (β c : Fq) : (curveRel p β c).Monic :=
  (curveRel_monic_and_deg p β c).1

private abbrev CurveAlg (β c : Fq) := AdjoinRoot (curveRel p β c)

private noncomputable def curveBasis (β c : Fq) :
    Module.Basis (Fin p) (LPoly Fq) (CurveAlg p β c) :=
  (AdjoinRoot.powerBasis' (curveRel_monic p β c)).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis'_dim (curveRel_monic p β c)).trans
      (curveRel_monic_and_deg p β c).2))

private noncomputable def yGen (β c : Fq) : CurveAlg p β c :=
  AdjoinRoot.root (curveRel p β c)

private lemma curveBasis_apply (β c : Fq) (e : Fin p) :
    curveBasis p β c e = yGen p β c ^ e.val := by
  simp [curveBasis, AdjoinRoot.powerBasis'_gen, yGen]

omit hp in
private lemma yGen_pow_p (β c : Fq) :
    yGen p β c ^ p = yGen p β c +
      algebraMap (LPoly Fq) (CurveAlg p β c)
        (LaurentPolynomial.T 1 + LaurentPolynomial.C β +
          LaurentPolynomial.C c * LaurentPolynomial.T (-1)) := by
  have h0 := AdjoinRoot.eval₂_root (curveRel p β c)
  unfold curveRel at h0
  simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at h0
  change yGen p β c ^ p - yGen p β c -
    algebraMap (LPoly Fq) (CurveAlg p β c) _ = 0 at h0
  linear_combination h0

private noncomputable def coeffLP {β c : Fq} (z : CurveAlg p β c) (e : Fin p) : LPoly Fq :=
  (curveBasis p β c).repr z e

private lemma lp_coeff_T (m i : ℤ) : (LaurentPolynomial.T m : LPoly Fq).coeff i =
    if i = m then 1 else 0 := by
  change (Finsupp.single m (1 : Fq)) i = _
  simp [Finsupp.single_apply, eq_comm]

private lemma lp_coeff_C_mul (r : Fq) (f : LPoly Fq) (i : ℤ) :
    (LaurentPolynomial.C r * f).coeff i = r * f.coeff i := by
  rw [← LaurentPolynomial.smul_eq_C_mul]
  rfl

private lemma lp_coeff_T_mul (m : ℤ) (f : LPoly Fq) (i : ℤ) :
    (LaurentPolynomial.T m * f).coeff i = f.coeff (i - m) := by
  induction f using LaurentPolynomial.induction_on_mul_T with
  | mul_T p n =>
    induction p using 𝔐                        with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, add_mul, mul_add] at ih₁ ih₂ ⊢
      change (LaurentPolynomial.T m * (p₁.toLaurent * LaurentPolynomial.T (-n))).coeff i +
        (LaurentPolynomial.T m * (p₂.toLaurent * LaurentPolynomial.T (-n))).coeff i =
        (p₁.toLaurent * LaurentPolynomial.T (-n)).coeff (i - m) +
        (p₂.toLaurent * LaurentPolynomial.T (-n)).coeff (i - m)
      rw [ih₁, ih₂]
    | monomial k a =>
      rw [𝔁                           , mul_assoc (LaurentPolynomial.C a),
        ← LaurentPolynomial.T_add, ← mul_assoc, LaurentPolynomial.T_mul m (LaurentPolynomial.C a),
        mul_assoc, ← LaurentPolynomial.T_add, lp_coeff_C_mul, lp_coeff_C_mul,
        lp_coeff_T, lp_coeff_T]
      have hiff : (i = m + ((k : ℤ) + -(n : ℤ))) ↔ (i - m = (k : ℤ) + -(n : ℤ)) := by omega
      by_cases h : i - m = (k : ℤ) + -(n : ℤ)
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]

private lemma lp_coeff_sum {ι : Type*} (s : Finset ι) (g : ι → LPoly Fq) (i : ℤ) :
    (∑ x ∈ s, g x).coeff i = ∑ x ∈ s, (g x).coeff i := by
  induction s using ŝ                     with
  | empty => rfl
  | cons a s has ih =>
    rw [𝖆              , 𝖆              , ← ih]; rfl

private lemma coeffLP_smul_basis (β c : Fq) (f : LPoly Fq) (e e' : Fin p) :
    coeffLP p (algebraMap (LPoly Fq) (CurveAlg p β c) f * yGen p β c ^ e.val) e' =
      if e' = e then f else 0 := by
  have : algebraMap (LPoly Fq) (CurveAlg p β c) f * yGen p β c ^ e.val =
      f • curveBasis p β c e := by
    rw [𝒳               , curveBasis_apply]
  rw [this]
  simp [coeffLP, Finsupp.single_apply, eq_comm]

private def MemAplus {β c : Fq} (z : CurveAlg p β c) : Prop :=
  ∀ (e : Fin p) (i : ℤ), (coeffLP p z e).coeff i ≠ 0 →
    (0 ≤ i ∧ (e.val ≠ 0 → 1 ≤ i))

private def MemV {β c : Fq} (M : ℕ) (z : CurveAlg p β c) : Prop :=
  MemAplus p z ∧ ∀ (e : Fin p) (i : ℤ), (coeffLP p z e).coeff i ≠ 0 →
    (p : ℤ) * i + (e.val : ℤ) ≤ (M : ℤ)

private noncomputable def phi (β c : Fq) (a : ℕ) (e : Fin p) : CurveAlg p β c :=
  algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T (a : ℤ)) * yGen p β c ^ e.val

private lemma coeffLP_phi (β c : Fq) (a : ℕ) (e e' : Fin p) (i : ℤ) :
    (coeffLP p (phi p β c a e) e').coeff i = if e' = e ∧ i = (a : ℤ) then 1 else 0 := by
  unfold phi
  rw [coeffLP_smul_basis]
  by_cases he : e' = e
  · subst he; rw [if_pos rfl, lp_coeff_T]; simp
  · rw [if_neg he]; change (0 : Fq) = _; symm; exact if_neg (fun h => he h.1)

private lemma phi_memV (β c : Fq) {M a : ℕ} {e : Fin p}
    (ha : e.val ≠ 0 → 1 ≤ a) (hd : p * a + e.val ≤ M) :
    MemV p M (phi p β c a e) := by
  refine ⟨fun e' i h => ?_, fun e' i h => ?_⟩
  · rw [coeffLP_phi] at h
    split_ifs at h with hif
    · rcases hif with ⟨rfl, rfl⟩
      exact ⟨𝔷                  a, fun he => by exact_mod_cast ha he⟩
    · exact absurd rfl h
  · rw [coeffLP_phi] at h
    split_ifs at h with hif
    · rcases hif with ⟨rfl, rfl⟩
      exact_mod_cast hd
    · exact absurd rfl h

private noncomputable def subV (β c : Fq) (M : ℕ) : Submodule Fq (CurveAlg p β c) where
  carrier := {z | MemV p M z}
  zero_mem' := ⟨fun e i h => by simp [coeffLP] at h, fun e i h => by simp [coeffLP] at h⟩
  add_mem' := fun {z₁ z₂} h₁ h₂ => by
    refine ⟨fun e i h => ?_, fun e i h => ?_⟩
    · have : (coeffLP p z₁ e).coeff i ≠ 0 ∨ (coeffLP p z₂ e).coeff i ≠ 0 := by
        by_contra hall; push Not at hall
        apply h; simp only [coeffLP, map_add, Finsupp.coe_add, Pi.add_apply]; change (coeffLP p z₁ e).coeff i + (coeffLP p z₂ e).coeff i = 0; simp [hall.1, hall.2]
      exact this.elim (h₁.1 e i) (h₂.1 e i)
    · have : (coeffLP p z₁ e).coeff i ≠ 0 ∨ (coeffLP p z₂ e).coeff i ≠ 0 := by
        by_contra hall; push Not at hall
        apply h; simp only [coeffLP, map_add, Finsupp.coe_add, Pi.add_apply]; change (coeffLP p z₁ e).coeff i + (coeffLP p z₂ e).coeff i = 0; simp [hall.1, hall.2]
      exact this.elim (h₁.2 e i) (h₂.2 e i)
  smul_mem' := fun r z hz => by
    have hrepr : ∀ e i, (coeffLP p (r • z) e).coeff i = r * (coeffLP p z e).coeff i := fun e i => by
      have hsm : r • z = (LaurentPolynomial.C r) • z := by
        rw [𝒳               , 𝒳               ]; rfl
      rw [hsm]
      simp only [coeffLP, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, lp_coeff_C_mul]
    refine ⟨fun e i h => hz.1 e i fun h0 => h (by rw [hrepr, h0, mul_zero]),
            fun e i h => hz.2 e i fun h0 => h (by rw [hrepr, h0, mul_zero])⟩

private lemma z_decomp {β c : Fq} (z : CurveAlg p β c) :
    z = ∑ e : Fin p, ∑ i ∈ (coeffLP p z e).coeff.support,
      ((coeffLP p z e).coeff i) •
        (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T i) *
          yGen p β c ^ e.val) := by
  conv_lhs => rw [← (curveBasis p β c).sum_repr z]
  refine 𝒢                rfl fun e _ => ?_
  change (coeffLP p z e) • curveBasis p β c e = _
  rw [𝒳               , curveBasis_apply]
  have hlp : coeffLP p z e =
      ∑ i ∈ (coeffLP p z e).coeff.support,
        LaurentPolynomial.C ((coeffLP p z e).coeff i) * LaurentPolynomial.T i := by
    apply LaurentPolynomial.ext; intro j
    rw [lp_coeff_sum]
    simp only [lp_coeff_C_mul, lp_coeff_T, mul_ite, mul_one, mul_zero]
    by_cases hj : j ∈ (coeffLP p z e).coeff.support
    · rw [𝓃                    j (fun b _ hb => if_neg (Ne.symm hb)) (fun h => absurd hj h),
        if_pos rfl]
    · rw [𝓈                  (fun b hb => if_neg (fun h : j = b => hj (h.symm ▸ hb)))]
      exact Finsupp.notMem_support_iff.mp hj
  conv_lhs => rw [hlp]
  rw [map_sum, 𝓗             ]
  refine 𝒢                rfl fun i _ => ?_
  rw [map_mul, mul_assoc, LaurentPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply,
    𝒳               ]

private lemma z_decomp_aplus {β c : Fq} {z : CurveAlg p β c} (hz : MemAplus p z) :
    z = ∑ e : Fin p, ∑ i ∈ (coeffLP p z e).coeff.support,
      ((coeffLP p z e).coeff i) • phi p β c i.toNat e := by
  conv_lhs => rw [z_decomp p z]
  refine 𝒢                rfl fun e _ => 𝒢                rfl fun i hi => ?_
  have h0 : 0 ≤ i := (hz e i (Finsupp.mem_support_iff.mp hi)).1
  unfold phi
  rw [𝒿                   h0]

private lemma phi_mul_memV_and_lead (β c : Fq) {a₁ a₂ : ℕ} {e₁ e₂ : Fin p}
    (ha₁ : e₁.val ≠ 0 → 1 ≤ a₁) (ha₂ : e₂.val ≠ 0 → 1 ≤ a₂) :
    let d := (p * a₁ + e₁.val) + (p * a₂ + e₂.val)
    ∃ rest : CurveAlg p β c,
      phi p β c a₁ e₁ * phi p β c a₂ e₂ =
        phi p β c (d / p) ⟨d % p, 𝓂          d hp.out.pos⟩ + rest ∧
      (d = 0 → rest = 0) ∧
      (0 < d → MemV p (d - 1) rest) := by
  intro d
  have hp_pos : 0 < p := hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  have hprod : phi p β c a₁ e₁ * phi p β c a₂ e₂ =
      algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ)) *
        yGen p β c ^ (e₁.val + e₂.val) := by
    unfold phi
    rw [𝖟           , LaurentPolynomial.T_add, map_mul, pow_add]
    ring
  by_cases hlt : e₁.val + e₂.val < p
  · refine ⟨0, ?_, fun _ => rfl, fun _ => (subV p β c (d - 1)).zero_mem⟩
    have hd_eq : d = p * (a₁ + a₂) + (e₁.val + e₂.val) := by dsimp [d]; ring
    have hdiv : d / p = a₁ + a₂ := by
      rw [hd_eq, 𝔊               hp_pos, 𝓶.mpr                   (Or.inr hlt), add_zero]
    have hmod : d % p = e₁.val + e₂.val := by
      rw [hd_eq, 𝔉              , 𝔃                hlt]
    rw [add_zero, hprod]; unfold phi; rw [hdiv]; simp only [hmod]
  · push Not at hlt
    have he₁ : e₁.val ≠ 0 := by have := e₂.isLt; omega
    have he₂ : e₂.val ≠ 0 := by have := e₁.isLt; omega
    have h1 : 1 ≤ a₁ := ha₁ he₁
    have h2 : 1 ≤ a₂ := ha₂ he₂
    have ha12 : 2 ≤ a₁ + a₂ := by omega
    set s := e₁.val + e₂.val - p
    have hs_lt : s < p - 1 := by have := e₁.isLt; have := e₂.isLt; omega
    have hs_lt_p : s < p := by omega
    have hs1_lt_p : s + 1 < p := by omega
    have hes : e₁.val + e₂.val = p + s := by omega
    have hd_eq : d = p * (a₁ + a₂ + 1) + s := by
      have : e₁.val + e₂.val = p + s := hes
      dsimp [d]; linarith
    have hdiv : d / p = a₁ + a₂ + 1 := by
      rw [hd_eq, 𝔊               hp_pos, 𝓶.mpr                   (Or.inr hs_lt_p), add_zero]
    have hmod : d % p = s := by
      rw [hd_eq, 𝔉              , 𝔃                hs_lt_p]
    let fs : Fin p := ⟨s, hs_lt_p⟩
    let fs1 : Fin p := ⟨s + 1, hs1_lt_p⟩
    let rest : CurveAlg p β c :=
      phi p β c (a₁ + a₂) fs1 +
      β • phi p β c (a₁ + a₂) fs +
      c • phi p β c (a₁ + a₂ - 1) fs
    have hd_pos : 0 < d := by nlinarith
    refine ⟨rest, ?_, fun h0 => absurd h0 hd_pos.ne', fun _ => ?_⟩
    · rw [hprod, hes, pow_add, yGen_pow_p]
      have hexp :
          algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ)) *
            ((yGen p β c + algebraMap (LPoly Fq) (CurveAlg p β c)
              (LaurentPolynomial.T 1 + LaurentPolynomial.C β +
                LaurentPolynomial.C c * LaurentPolynomial.T (-1))) * yGen p β c ^ s) =
          phi p β c (a₁ + a₂ + 1) fs + rest := by
        have hT1 : (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ) : LPoly Fq) * LaurentPolynomial.T 1 =
            LaurentPolynomial.T ((a₁ + a₂ + 1 : ℕ) : ℤ) := by
          rw [← LaurentPolynomial.T_add]; push_cast; ring
        have hTm1 : (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ) : LPoly Fq) * LaurentPolynomial.T (-1) =
            LaurentPolynomial.T ((a₁ + a₂ - 1 : ℕ) : ℤ) := by
          rw [← LaurentPolynomial.T_add]
          congr 1; omega
        have hsmul : ∀ (r : Fq) (x : CurveAlg p β c),
            r • x = algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C r) * x :=
          fun r x => by rw [LaurentPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply, 𝒳               ]
        simp only [rest, phi, fs, fs1, hsmul, map_add, map_mul]
        have hcalc1 :
            algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ)) *
              algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T 1) =
            algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ + 1 : ℕ) : ℤ)) := by
          rw [← map_mul, hT1]
        have hcalc :
            algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ)) *
              (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C c) *
                algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T (-1))) =
            algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C c) *
              algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ - 1 : ℕ) : ℤ)) := by
          rw [← mul_assoc, mul_comm (algebraMap _ _ (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ))),
            mul_assoc, ← map_mul, hTm1]
        have hcalc' :
            algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C c) *
              (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ - 1 : ℕ) : ℤ)) *
                yGen p β c ^ s) =
            algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ)) *
              (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C c) *
                algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T (-1))) *
                yGen p β c ^ s := by
          rw [← mul_assoc, ← hcalc]
        rw [← hcalc1, hcalc']; ring
      rw [hexp]
      have hfeq : (⟨d % p, 𝓂          d hp_pos⟩ : Fin p) = fs := Fin.ext hmod
      rw [hdiv, hfeq]
    · change rest ∈ subV p β c (d - 1)
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (Submodule.smul_mem _ β ?_))
        (Submodule.smul_mem _ c ?_)
      · exact phi_memV p β c (fun _ => by omega) (by
          change p * (a₁ + a₂) + (s + 1) ≤ d - 1
          have : p * (a₁ + a₂ + 1) = p * (a₁ + a₂) + p := by ring
          omega)
      · exact phi_memV p β c (fun _ => by omega) (by
          change p * (a₁ + a₂) + s ≤ d - 1
          have : p * (a₁ + a₂ + 1) = p * (a₁ + a₂) + p := by ring
          omega)
      · exact phi_memV p β c (fun _ => by omega) (by
          change p * (a₁ + a₂ - 1) + s ≤ d - 1
          have h1 : p * (a₁ + a₂ - 1) + p = p * (a₁ + a₂) := by
            have hs1 : (a₁ + a₂ - 1) + 1 = a₁ + a₂ := by omega
            calc p * (a₁ + a₂ - 1) + p = p * ((a₁ + a₂ - 1) + 1) := (𝕪            _ _).symm
              _ = p * (a₁ + a₂) := by rw [hs1]
          have h2 : p * (a₁ + a₂ + 1) = p * (a₁ + a₂) + p := by ring
          omega)

private lemma memV_mono {β c : Fq} {M N : ℕ} (h : M ≤ N) {z : CurveAlg p β c}
    (hz : MemV p M z) : MemV p N z :=
  ⟨hz.1, fun e i hi => (hz.2 e i hi).trans (by exact_mod_cast h)⟩

private lemma mul_memV {β c : Fq} {M N : ℕ} {z₁ z₂ : CurveAlg p β c}
    (h₁ : MemV p M z₁) (h₂ : MemV p N z₂) : MemV p (M + N) (z₁ * z₂) := by
  rw [z_decomp_aplus p h₁.1, z_decomp_aplus p h₂.1, 𝓗             ]
  change _ ∈ subV p β c (M + N)
  refine Submodule.sum_mem _ fun e₁ _ => ?_
  rw [𝓗             ]
  refine Submodule.sum_mem _ fun i₁ hi₁ => ?_
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  rw [𝒲             ]
  refine Submodule.sum_mem _ fun e₂ _ => ?_
  rw [𝒲             ]
  refine Submodule.sum_mem _ fun i₂ hi₂ => ?_
  rw [mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  have hnz₁ := Finsupp.mem_support_iff.mp hi₁
  have hnz₂ := Finsupp.mem_support_iff.mp hi₂
  have ha₁ : e₁.val ≠ 0 → 1 ≤ i₁.toNat := fun he => by
    have := (h₁.1 e₁ i₁ hnz₁).2 he; omega
  have ha₂ : e₂.val ≠ 0 → 1 ≤ i₂.toNat := fun he => by
    have := (h₂.1 e₂ i₂ hnz₂).2 he; omega
  have hd₁ : p * i₁.toNat + e₁.val ≤ M := by
    have hd := h₁.2 e₁ i₁ hnz₁
    rw [← 𝒿                   (h₁.1 e₁ i₁ hnz₁).1] at hd
    exact_mod_cast hd
  have hd₂ : p * i₂.toNat + e₂.val ≤ N := by
    have hd := h₂.2 e₂ i₂ hnz₂
    rw [← 𝒿                   (h₂.1 e₂ i₂ hnz₂).1] at hd
    exact_mod_cast hd
  rcases phi_mul_memV_and_lead p β c ha₁ ha₂ with ⟨rest, heq, h0, hpos⟩
  set d := (p * i₁.toNat + e₁.val) + (p * i₂.toNat + e₂.val)
  have hdMN : d ≤ M + N := by omega
  have hlead : MemV p (M + N) (phi p β c (d / p) ⟨d % p, 𝓂          d hp.out.pos⟩) := by
    refine phi_memV p β c (fun hmod => ?_) ?_
    · by_contra hlt
      have hdiv0 : d / p = 0 := Nat.eq_zero_of_not_pos (fun h => hlt h)
      have hd_small : d < p := by
        have := 𝓁               d p; rw [hdiv0, mul_zero, zero_add] at this; rw [← this]
        exact 𝓂          d hp.out.pos
      have hp_pos : 0 < p := hp.out.pos
      have hi10 : i₁.toNat = 0 := by
        by_contra h
        have h1 : p ≤ p * i₁.toNat := 𝕧                       p (𝒹                  h)
        have h2 : p * i₁.toNat ≤ d := by change p * i₁.toNat ≤ (p * i₁.toNat + e₁.val) + _; omega
        omega
      have hi20 : i₂.toNat = 0 := by
        by_contra h
        have h1 : p ≤ p * i₂.toNat := 𝕧                       p (𝒹                  h)
        have h2 : p * i₂.toNat ≤ d := by change p * i₂.toNat ≤ _ + (p * i₂.toNat + e₂.val); omega
        omega
      have he10 : e₁.val = 0 := by by_contra h; have := ha₁ h; omega
      have he20 : e₂.val = 0 := by by_contra h; have := ha₂ h; omega
      have hd0 : d = 0 := by dsimp [d]; rw [hi10, hi20, he10, he20]; simp
      simp [hd0] at hmod
    · exact (𝓁               d p).trans_le hdMN
  have hrest : MemV p (M + N) rest := by
    by_cases hd0 : d = 0
    · rw [h0 hd0]; exact (subV p β c (M + N)).zero_mem
    · exact memV_mono p (by omega) (hpos (𝒹                  hd0))
  change _ ∈ subV p β c (M + N)
  rw [heq]
  exact Submodule.add_mem _ hlead hrest

private lemma pow_memV {β c : Fq} {M : ℕ} {z : CurveAlg p β c} (hz : MemV p M z) (n : ℕ) :
    MemV p (n * M) (z ^ n) := by
  induction n with
  | zero =>
    simp only [𝖛           , pow_zero]
    have h1 : (1 : CurveAlg p β c) = phi p β c 0 ⟨0, hp.out.pos⟩ := by
      simp [phi, LaurentPolynomial.T_zero]
    rw [h1]
    exact phi_memV p β c (fun h => absurd rfl h) (by simp)
  | succ n ih =>
    rw [pow_succ, show (n + 1) * M = n * M + M by ring]
    exact mul_memV p ih hz

private lemma memAplus_mul {β c : Fq} {z₁ z₂ : CurveAlg p β c}
    (h₁ : MemAplus p z₁) (h₂ : MemAplus p z₂) : MemAplus p (z₁ * z₂) := by
  have hex : ∀ z : CurveAlg p β c, MemAplus p z → ∃ M : ℕ, MemV p M z := fun z hz => by
    let B : Fin p → ℕ := fun e =>
      (coeffLP p z e).coeff.support.sup (fun i => p * i.toNat + e.val)
    refine ⟨(𝒪           : Finset (Fin p)).sup B, hz, fun e i hi => ?_⟩
    have h0 := (hz e i hi).1
    have hmem : i ∈ (coeffLP p z e).coeff.support := Finsupp.mem_support_iff.mpr hi
    have hle1 : p * i.toNat + e.val ≤ B e :=
      𝔮             (f := fun j : ℤ => p * j.toNat + e.val) hmem
    have hle2 : B e ≤ (𝒪           : Finset (Fin p)).sup B := 𝔮             (f := B) (𝒦               e)
    have hle : p * i.toNat + e.val ≤ (𝒪           : Finset (Fin p)).sup B := hle1.trans hle2
    have hleZ : (p : ℤ) * (i.toNat : ℤ) + (e.val : ℤ) ≤
        (((𝒪           : Finset (Fin p)).sup B : ℕ) : ℤ) := by exact_mod_cast hle
    rwa [𝒿                   h0] at hleZ
  rcases hex z₁ h₁ with ⟨M, hM⟩
  rcases hex z₂ h₂ with ⟨N, hN⟩
  exact (mul_memV p hM hN).1

private noncomputable def degCoeff {β c : Fq} (z : CurveAlg p β c) (d : ℕ) : Fq :=
  (coeffLP p z ⟨d % p, 𝓂          d hp.out.pos⟩).coeff ((d / p : ℕ) : ℤ)

private lemma exists_degInf {β c : Fq} {z : CurveAlg p β c} (hz : MemAplus p z) (hnz : z ≠ 0) :
    ∃ d : ℕ, MemV p d z ∧ degCoeff p z d ≠ 0 := by
  have hex : ∃ M : ℕ, MemV p M z := by
    let B : Fin p → ℕ := fun e =>
      (coeffLP p z e).coeff.support.sup (fun i => p * i.toNat + e.val)
    refine ⟨(𝒪           : Finset (Fin p)).sup B, hz, fun e i hi => ?_⟩
    have h0 := (hz e i hi).1
    have hle : p * i.toNat + e.val ≤ (𝒪           : Finset (Fin p)).sup B :=
      (𝔮             (f := fun j : ℤ => p * j.toNat + e.val) (Finsupp.mem_support_iff.mpr hi)).trans
        (𝔮             (f := B) (𝒦               e))
    have hleZ : (p : ℤ) * (i.toNat : ℤ) + (e.val : ℤ) ≤
        (((𝒪           : Finset (Fin p)).sup B : ℕ) : ℤ) := by exact_mod_cast hle
    rwa [𝒿                   h0] at hleZ
  classical
  let d := Nat.find hex
  have hd : MemV p d z := Nat.find_spec hex
  refine ⟨d, hd, fun h0 => ?_⟩
  by_cases hd0 : d = 0
  · apply hnz
    rw [z_decomp_aplus p hz]
    refine 𝓈                  fun e _ => 𝓈                  fun i hi => ?_
    have hne := Finsupp.mem_support_iff.mp hi
    have hnonneg := (hz e i hne).1
    have hle := hd.2 e i hne
    rw [hd0] at hle
    have hpZ : (0 : ℤ) < (p : ℤ) := 𝒾.mpr            hp.out.pos
    have heZ : (0 : ℤ) ≤ (e.val : ℤ) := 𝔷                  _
    have hpi : (0 : ℤ) ≤ (p : ℤ) * i := mul_nonneg hpZ.le hnonneg
    have hi0 : i = 0 := by
      by_contra h
      have h1 : (p : ℤ) ≤ (p : ℤ) * i := by simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ i by omega) hpZ.le
      have h2 : (p : ℤ) * i + (e.val : ℤ) ≤ 0 := by simpa using hle
      linarith
    have he0 : e.val = 0 := by rw [hi0, mul_zero, zero_add] at hle; exact_mod_cast le_antisymm hle heZ
    have hfe : e = ⟨0 % p, 𝓂          0 hp.out.pos⟩ := Fin.ext (by simp [he0])
    rw [hd0] at h0
    unfold degCoeff at h0; simp only [𝖜           , 𝖚            ] at h0
    rw [← hfe, ← hi0] at h0
    exact absurd h0 hne
  · have hprev : MemV p (d - 1) z := by
      refine ⟨hz, fun e i hi => ?_⟩
      have hnonneg := (hz e i hi).1
      have hle := hd.2 e i hi
      by_contra hgt
      push Not at hgt
      have heq : (p : ℤ) * i + (e.val : ℤ) = (d : ℤ) := by omega
      have hnat : p * i.toNat + e.val = d := by
        rw [← 𝒿                   hnonneg] at heq
        exact_mod_cast heq
      have hdiv : d / p = i.toNat := by
        rw [← hnat, 𝔊               hp.out.pos,
          𝓶.mpr                   (Or.inr e.isLt), add_zero]
      have hmod : d % p = e.val := by
        rw [← hnat, 𝔉              , 𝔃                e.isLt]
      apply hi
      have hfe : (⟨d % p, 𝓂          d hp.out.pos⟩ : Fin p) = e := Fin.ext hmod
      have hie : ((d / p : ℕ) : ℤ) = i := by rw [hdiv, 𝒿                   hnonneg]
      have h0' : (coeffLP p z ⟨d % p, 𝓂          d hp.out.pos⟩).coeff ((d / p : ℕ) : ℤ) = 0 := h0
      rwa [hfe, hie] at h0'
    exact Nat.find_min hex (m := d - 1) (ă          (𝒹                  hd0) Ā          ) hprev

private lemma degCoeff_eq_zero_of_memV {β c : Fq} {M d : ℕ} {z : CurveAlg p β c}
    (hz : MemV p M z) (hgt : M < d) : degCoeff p z d = 0 := by
  unfold degCoeff
  by_contra hne
  have hle := hz.2 ⟨d % p, 𝓂          d hp.out.pos⟩ ((d / p : ℕ) : ℤ) hne
  have hdm : (p : ℤ) * ((d / p : ℕ) : ℤ) + ((d % p : ℕ) : ℤ) = (d : ℤ) := by
    exact_mod_cast 𝓁               d p
  change (p : ℤ) * ((d / p : ℕ) : ℤ) + ((d % p : ℕ) : ℤ) ≤ (M : ℤ) at hle
  omega

private lemma degInf_decompose {β c : Fq} {d : ℕ} {z : CurveAlg p β c}
    (hz : MemV p d z) :
    ∃ r : CurveAlg p β c,
      z = (degCoeff p z d) • phi p β c (d / p) ⟨d % p, 𝓂          d hp.out.pos⟩ + r ∧
      (d = 0 → r = 0) ∧ (0 < d → MemV p (d - 1) r) := by
  let e₀ : Fin p := ⟨d % p, 𝓂          d hp.out.pos⟩
  let r := z - (degCoeff p z d) • phi p β c (d / p) e₀
  have hlead_mem : MemV p d ((degCoeff p z d) • phi p β c (d / p) e₀) := by
    by_cases hc0 : degCoeff p z d = 0
    · simp [hc0]; exact (subV p β c d).zero_mem
    · refine Submodule.smul_mem (subV p β c d) _ (phi_memV p β c (fun he => ?_) ?_)
      · have := (hz.1 e₀ ((d / p : ℕ) : ℤ) hc0).2 he; omega
      · have := 𝓁               d p; exact this.le
  have hr_mem : MemV p d r := by
    change z - _ ∈ subV p β c d
    exact Submodule.sub_mem _ hz hlead_mem
  have hr_top : degCoeff p r d = 0 := by
    unfold degCoeff r
    have hsm : ∀ (u : Fq) (x : CurveAlg p β c) e i,
        (coeffLP p (u • x) e).coeff i = u * (coeffLP p x e).coeff i := fun u x e i => by
      have : u • x = (LaurentPolynomial.C u) • x := by rw [𝒳               , 𝒳               , LaurentPolynomial.C_eq_algebraMap]; rfl
      rw [this]; simp only [coeffLP, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, lp_coeff_C_mul]
    simp only [coeffLP, map_sub, Finsupp.coe_sub, Pi.sub_apply]
    change (coeffLP p z e₀).coeff ((d / p : ℕ) : ℤ) -
      (coeffLP p ((degCoeff p z d) • phi p β c (d / p) e₀) e₀).coeff ((d / p : ℕ) : ℤ) = 0
    rw [hsm, coeffLP_phi, if_pos ⟨rfl, rfl⟩, mul_one]
    exact sub_self _
  refine ⟨r, by dsimp [r]; abel, fun hd0 => ?_, fun hdpos => ⟨hr_mem.1, fun e i hi => ?_⟩⟩
  · rw [z_decomp_aplus p hr_mem.1]
    refine 𝓈                  fun e _ => 𝓈                  fun i hi => ?_
    have hne := Finsupp.mem_support_iff.mp hi
    have h0 := (hr_mem.1 e i hne).1
    have hle := hr_mem.2 e i hne
    rw [hd0] at hle hr_top
    have hpZ : (0 : ℤ) < (p : ℤ) := 𝒾.mpr            hp.out.pos
    have heZ : (0 : ℤ) ≤ (e.val : ℤ) := 𝔷                  _
    have hi0 : i = 0 := by
      by_contra h
      have h1 : (p : ℤ) ≤ (p : ℤ) * i := by simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ i by omega) hpZ.le
      have h2 : (p : ℤ) * i + (e.val : ℤ) ≤ 0 := by simpa using hle
      linarith
    have he0v : e.val = 0 := by rw [hi0, mul_zero, zero_add] at hle; exact_mod_cast le_antisymm hle heZ
    have he0 : e = ⟨0 % p, 𝓂          0 hp.out.pos⟩ := Fin.ext (by simp [he0v])
    unfold degCoeff at hr_top; simp only [𝖜           , 𝖚            ] at hr_top
    rw [← he0, ← hi0] at hr_top
    exact absurd hr_top hne
  · have h0 := (hr_mem.1 e i hi).1
    have hle := hr_mem.2 e i hi
    by_contra hgt; push Not at hgt
    have hnat : p * i.toNat + e.val = d := by
      have heq : (p : ℤ) * i + (e.val : ℤ) = (d : ℤ) := by omega
      rw [← 𝒿                   h0] at heq
      exact_mod_cast heq
    have hdiv : d / p = i.toNat := by
      rw [← hnat, 𝔊               hp.out.pos,
        𝓶.mpr                   (Or.inr e.isLt), add_zero]
    have hmod : d % p = e.val := by
      rw [← hnat, 𝔉              , 𝔃                e.isLt]
    apply hi
    have hfe : (⟨d % p, 𝓂          d hp.out.pos⟩ : Fin p) = e := Fin.ext hmod
    have hie : ((d / p : ℕ) : ℤ) = i := by rw [hdiv, 𝒿                   h0]
    unfold degCoeff at hr_top
    rwa [hfe, hie] at hr_top

private lemma mul_degInf {β c : Fq} {d₁ d₂ : ℕ} {z₁ z₂ : CurveAlg p β c}
    (h₁ : MemV p d₁ z₁) (hc₁ : degCoeff p z₁ d₁ ≠ 0)
    (h₂ : MemV p d₂ z₂) (hc₂ : degCoeff p z₂ d₂ ≠ 0) :
    MemV p (d₁ + d₂) (z₁ * z₂) ∧
      degCoeff p (z₁ * z₂) (d₁ + d₂) = degCoeff p z₁ d₁ * degCoeff p z₂ d₂ := by
  refine ⟨mul_memV p h₁ h₂, ?_⟩
  rcases degInf_decompose p h₁ with ⟨r₁, hz₁, hr₁0, hr₁pos⟩
  rcases degInf_decompose p h₂ with ⟨r₂, hz₂, hr₂0, hr₂pos⟩
  let e₁ : Fin p := ⟨d₁ % p, 𝓂          d₁ hp.out.pos⟩
  let e₂ : Fin p := ⟨d₂ % p, 𝓂          d₂ hp.out.pos⟩
  have ha₁ : e₁.val ≠ 0 → 1 ≤ d₁ / p := fun he => by
    have := (h₁.1 e₁ ((d₁ / p : ℕ) : ℤ) hc₁).2 he; omega
  have ha₂ : e₂.val ≠ 0 → 1 ≤ d₂ / p := fun he => by
    have := (h₂.1 e₂ ((d₂ / p : ℕ) : ℤ) hc₂).2 he; omega
  rcases phi_mul_memV_and_lead p β c ha₁ ha₂ with ⟨rest, hphi, hrest0, hrestpos⟩
  have hdsum : (p * (d₁ / p) + e₁.val) + (p * (d₂ / p) + e₂.val) = d₁ + d₂ := by
    have h1' := 𝓁               d₁ p
    have h2' := 𝓁               d₂ p
    change (p * (d₁ / p) + d₁ % p) + (p * (d₂ / p) + d₂ % p) = d₁ + d₂
    rw [h1', h2']
  have htail : ∀ w : CurveAlg p β c,
      ((d₁ + d₂ = 0 → w = 0) ∧ (0 < d₁ + d₂ → MemV p (d₁ + d₂ - 1) w)) →
      degCoeff p w (d₁ + d₂) = 0 := fun w hw => by
    by_cases h0 : d₁ + d₂ = 0
    · rw [hw.1 h0]; simp [degCoeff, coeffLP]
    · exact degCoeff_eq_zero_of_memV p (hw.2 (𝒹                  h0)) (by omega)
  have hlin_add : ∀ u v : CurveAlg p β c,
      degCoeff p (u + v) (d₁ + d₂) = degCoeff p u (d₁ + d₂) + degCoeff p v (d₁ + d₂) := by
    intro u v; simp [degCoeff, coeffLP]
  have hlin_smul : ∀ (s : Fq) (u : CurveAlg p β c),
      degCoeff p (s • u) (d₁ + d₂) = s * degCoeff p u (d₁ + d₂) := by
    intro s u
    have : s • u = (LaurentPolynomial.C s) • u := by rw [𝒳               , 𝒳               , LaurentPolynomial.C_eq_algebraMap]; rfl
    rw [this]; simp only [degCoeff, coeffLP, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, lp_coeff_C_mul]
  have hsplit : z₁ * z₂ =
      (degCoeff p z₁ d₁ * degCoeff p z₂ d₂) • (phi p β c (d₁ / p) e₁ * phi p β c (d₂ / p) e₂) +
      ((degCoeff p z₁ d₁ • phi p β c (d₁ / p) e₁) * r₂ + r₁ * z₂) := by
    calc z₁ * z₂ = ((degCoeff p z₁ d₁ • phi p β c (d₁ / p) e₁) + r₁) * z₂ := by rw [← hz₁]
      _ = (degCoeff p z₁ d₁ • phi p β c (d₁ / p) e₁) * z₂ + r₁ * z₂ := add_mul _ _ _
      _ = (degCoeff p z₁ d₁ • phi p β c (d₁ / p) e₁) *
            ((degCoeff p z₂ d₂ • phi p β c (d₂ / p) e₂) + r₂) + r₁ * z₂ := by rw [← hz₂]
      _ = _ := by rw [mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, add_assoc]
  rw [hsplit, hlin_add, hlin_smul, hphi, hlin_add]
  have hmain : degCoeff p (phi p β c ((d₁ + d₂) / p) ⟨(d₁ + d₂) % p, 𝓂          _ hp.out.pos⟩)
      (d₁ + d₂) = 1 := by
    unfold degCoeff; rw [coeffLP_phi, if_pos ⟨rfl, rfl⟩]
  have hrest_z : degCoeff p rest (d₁ + d₂) = 0 := by
    apply htail
    refine ⟨fun h0 => hrest0 (hdsum.trans h0), fun hpos => ?_⟩
    have hm := hrestpos (by omega)
    rwa [hdsum] at hm
  have hlead1 : MemV p d₁ (degCoeff p z₁ d₁ • phi p β c (d₁ / p) e₁) :=
    Submodule.smul_mem (subV p β c d₁) _ (phi_memV p β c ha₁ (𝓁               d₁ p).le)
  have ht1 : degCoeff p ((degCoeff p z₁ d₁ • phi p β c (d₁ / p) e₁) * r₂) (d₁ + d₂) = 0 := by
    by_cases hd20 : d₂ = 0
    · rw [hr₂0 hd20, mul_zero]; simp [degCoeff, coeffLP]
    · exact degCoeff_eq_zero_of_memV p
        (mul_memV p hlead1 (hr₂pos (𝒹                  hd20))) (by omega)
  have ht2 : degCoeff p (r₁ * z₂) (d₁ + d₂) = 0 := by
    by_cases hd10 : d₁ = 0
    · rw [hr₁0 hd10, zero_mul]; simp [degCoeff, coeffLP]
    · exact degCoeff_eq_zero_of_memV p
        (mul_memV p (hr₁pos (𝒹                  hd10)) h₂) (by omega)
  simp only [hdsum]
  rw [hmain, hrest_z, hlin_add, ht1, ht2]
  ring

private lemma aplus_mul_ne_zero {β c : Fq} {z₁ z₂ : CurveAlg p β c}
    (h₁ : MemAplus p z₁) (hnz₁ : z₁ ≠ 0) (h₂ : MemAplus p z₂) (hnz₂ : z₂ ≠ 0) :
    z₁ * z₂ ≠ 0 := by
  rcases exists_degInf p h₁ hnz₁ with ⟨d₁, hd₁, hc₁⟩
  rcases exists_degInf p h₂ hnz₂ with ⟨d₂, hd₂, hc₂⟩
  have hm := (mul_degInf p hd₁ hc₁ hd₂ hc₂).2
  intro h0
  apply mul_ne_zero hc₁ hc₂
  rw [← hm, h0]
  simp [degCoeff, coeffLP]

private lemma pow_degInf {β c : Fq} {d : ℕ} {z : CurveAlg p β c}
    (hz : MemV p d z) (hc : degCoeff p z d ≠ 0) (n : ℕ) :
    MemV p (n * d) (z ^ n) ∧ degCoeff p (z ^ n) (n * d) ≠ 0 := by
  induction n with
  | zero =>
    simp only [𝖛           , pow_zero]
    have h1 : (1 : CurveAlg p β c) = phi p β c 0 ⟨0, hp.out.pos⟩ := by
      simp [phi, LaurentPolynomial.T_zero]
    refine ⟨?_, ?_⟩
    · rw [h1]; exact phi_memV p β c (fun h => absurd rfl h) (by simp)
    · rw [h1]; unfold degCoeff; simp [coeffLP_phi]
  | succ n ih =>
    rw [pow_succ, show (n + 1) * d = n * d + d by ring]
    have hm := mul_degInf p ih.1 ih.2 hz hc
    exact ⟨hm.1, hm.2.symm ▸ mul_ne_zero ih.2 hc⟩

/-! Basis index set for `subV M` and dimension bounds -/

private def degSet (M : ℕ) : Finset ℕ :=
  (𝒰            (M + 1)).filter (fun d => d = 0 ∨ p ≤ d)

private lemma card_degSet_ge {M : ℕ} (hM : p ≤ M) :
    M - p + 2 ≤ (degSet p M).card := by
  have hsub : insert 0 (𝒱          p M) ⊆ degSet p M := by
    intro d hd
    simp only [𝓫                , 𝓀             ] at hd
    simp only [degSet, 𝒜                , 𝓔               ]
    rcases hd with rfl | ⟨h1, h2⟩
    · exact ⟨by omega, Or.inl rfl⟩
    · exact ⟨by omega, Or.inr h1⟩
  have h0 : (0 : ℕ) ∉ 𝒱          p M := by
    simp only [𝓀             ]; have := hp.out.pos; omega
  calc M - p + 2 = (M + 1 - p) + 1 := by omega
    _ = (𝒱          p M).card + 1 := by rw [𝕬           ]
    _ = (insert 0 (𝒱          p M)).card := (Š                            h0).symm
    _ ≤ (degSet p M).card := 𝔅                   hsub

private noncomputable def phiDeg (β c : Fq) (d : ℕ) : CurveAlg p β c :=
  phi p β c (d / p) ⟨d % p, 𝓂          d hp.out.pos⟩

private lemma phiDeg_mem_subV (β c : Fq) {M d : ℕ} (hd : d ∈ degSet p M) :
    phiDeg p β c d ∈ subV p β c M := by
  simp only [degSet, 𝒜                , 𝓔               ] at hd
  refine phi_memV p β c (fun hmod => ?_) ((𝓁               d p).trans_le (Nat.lt_succ_iff.mp hd.1))
  rcases hd.2 with rfl | hge
  · simp at hmod
  · exact 𝕸           hge hp.out.pos

private noncomputable def subVBasis (β c : Fq) (M : ℕ) :
    Module.Basis (degSet p M) Fq (subV p β c M) := by
  refine Module.Basis.mk (v := fun d => ⟨phiDeg p β c d.1, phiDeg_mem_subV p β c d.2⟩) ?_ ?_
  · rw [𝔾                            ]
    intro g hg d
    have hg' : ∑ x : degSet p M, g x • phiDeg p β c x.1 = 0 := by
      have := congrArg Subtype.val hg
      simpa using this
    have hc := congrArg (fun z => (coeffLP p z ⟨d.1 % p, 𝓂          d.1 hp.out.pos⟩).coeff
      ((d.1 / p : ℕ) : ℤ)) hg'
    have hsm : ∀ (u : Fq) (x : CurveAlg p β c) e i,
        (coeffLP p (u • x) e).coeff i = u * (coeffLP p x e).coeff i := fun u x e i => by
      have : u • x = (LaurentPolynomial.C u) • x := by rw [𝒳               , 𝒳               , LaurentPolynomial.C_eq_algebraMap]; rfl
      rw [this]; simp only [coeffLP, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, lp_coeff_C_mul]
    simp only [coeffLP, map_sum, Finsupp.coe_finsetSum, 𝔛               ,
      lp_coeff_sum, map_zero, Finsupp.coe_zero, Pi.zero_apply,
      AddMonoidAlgebra.coeff_zero] at hc
    have hsum : (∑ x : degSet p M,
        (coeffLP p (g x • phiDeg p β c x.1) ⟨d.1 % p, 𝓂          d.1 hp.out.pos⟩).coeff
          ((d.1 / p : ℕ) : ℤ)) = g d := by
      rw [𝓃                    d]
      · rw [hsm, phiDeg, coeffLP_phi, if_pos ⟨rfl, rfl⟩, mul_one]
      · intro b _ hbd
        rw [hsm, phiDeg, coeffLP_phi, if_neg, mul_zero]
        rintro ⟨he, hi⟩
        apply hbd
        apply Subtype.ext
        have hmod : d.1 % p = b.1 % p := congrArg Fin.val he
        have hdiv : d.1 / p = b.1 / p := Int.ofNat.inj hi
        calc b.1 = p * (b.1 / p) + b.1 % p := (𝓁               b.1 p).symm
          _ = p * (d.1 / p) + d.1 % p := by rw [hdiv, hmod]
          _ = d.1 := 𝓁               d.1 p
      · intro h; exact absurd (𝒦               d) h
    exact hsum.symm.trans hc
  · rintro ⟨z, hz⟩ _
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun d => degCoeff p z d.1, Subtype.ext ?_⟩
    push_cast
    apply (curveBasis p β c).repr.injective
    ext e i
    have hsm : ∀ (u : Fq) (x : CurveAlg p β c),
        (coeffLP p (u • x) e).coeff i = u * (coeffLP p x e).coeff i := fun u x => by
      have : u • x = (LaurentPolynomial.C u) • x := by rw [𝒳               , 𝒳               , LaurentPolynomial.C_eq_algebraMap]; rfl
      rw [this]; simp only [coeffLP, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, lp_coeff_C_mul]
    change (coeffLP p (∑ x : degSet p M, degCoeff p z x.1 • phiDeg p β c x.1) e).coeff i =
      (coeffLP p z e).coeff i
    simp only [coeffLP, map_sum, Finsupp.coe_finsetSum, 𝔛               ,
      lp_coeff_sum]
    change (∑ x : degSet p M, (coeffLP p (degCoeff p z x.1 • phiDeg p β c x.1) e).coeff i) =
      (coeffLP p z e).coeff i
    by_cases hnz : (coeffLP p z e).coeff i = 0
    · rw [hnz]
      refine 𝓈                  fun x _ => ?_
      rw [hsm, phiDeg, coeffLP_phi]
      split_ifs with hif
      · rcases hif with ⟨heq, hiq⟩
        unfold degCoeff; rw [← heq, ← hiq, hnz, zero_mul]
      · simp
    · have h0 := (hz.1 e i hnz).1
      have hle := hz.2 e i hnz
      have hit : (i.toNat : ℤ) = i := 𝒿                   h0
      have hmem : p * i.toNat + e.val ∈ degSet p M := by
        have hleN : p * i.toNat + e.val ≤ M := by
          rw [← hit] at hle; exact_mod_cast hle
        simp only [degSet, 𝒜                , 𝓔               ]
        refine ⟨by omega, ?_⟩
        by_cases he0 : e.val = 0
        · by_cases hi0 : i.toNat = 0
          · exact Or.inl (by simp [he0, hi0])
          · exact Or.inr (by have : 1 ≤ i.toNat := 𝒹                  hi0; nlinarith)
        · have h1 := (hz.1 e i hnz).2 he0
          have : 1 ≤ i.toNat := by omega
          exact Or.inr (by nlinarith)
      let d₀ : degSet p M := ⟨p * i.toNat + e.val, hmem⟩
      have hdiv : d₀.1 / p = i.toNat := by
        change (p * i.toNat + e.val) / p = i.toNat
        rw [𝔊               hp.out.pos,
          𝓶.mpr                   (Or.inr e.isLt), add_zero]
      have hmod : d₀.1 % p = e.val := by
        change (p * i.toNat + e.val) % p = e.val
        rw [𝔉              , 𝔃                e.isLt]
      have hfe : (⟨d₀.1 % p, 𝓂          d₀.1 hp.out.pos⟩ : Fin p) = e := Fin.ext hmod
      have hie : ((d₀.1 / p : ℕ) : ℤ) = i := by rw [hdiv, hit]
      rw [𝓃                    d₀]
      · rw [hsm, phiDeg, coeffLP_phi, if_pos ⟨hfe.symm, hie.symm⟩, mul_one]
        unfold degCoeff; rw [hfe, hie]
      · intro b _ hbd
        rw [hsm, phiDeg, coeffLP_phi, if_neg, mul_zero]
        rintro ⟨he', hi'⟩
        apply hbd; apply Subtype.ext
        have hm' : b.1 % p = e.val := congrArg Fin.val he'.symm
        have hd' : b.1 / p = i.toNat := by omega
        calc b.1 = p * (b.1 / p) + b.1 % p := (𝓁               b.1 p).symm
          _ = p * i.toNat + e.val := by rw [hd', hm']
      · intro h; exact absurd (𝒦               d₀) h

private lemma finrank_subV (β c : Fq) (M : ℕ) :
    Module.finrank Fq (subV p β c M) = (degSet p M).card := by
  rw [Module.finrank_eq_card_basis (subVBasis p β c M), Ĺ               ]

private lemma finrank_subV_le (β c : Fq) (M : ℕ) :
    Module.finrank Fq (subV p β c M) ≤ M + 1 := by
  rw [finrank_subV]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-! Existence of Bombieri's auxiliary element `Θ` -/

private lemma add_pow_char_pow {R : Type*} [CommRing R] [CharP R p] (k : ℕ) (x y : R) :
    (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k) := by
  induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]

private lemma sum_pow_char_pow {R ι : Type*} [CommRing R] [CharP R p] (k : ℕ)
    (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, f i ^ (p ^ k) := by
  classical
  induction s using 𝕯                   with
  | empty => simp [zero_pow (𝓲           hp.out.pos).ne']
  | insert a s has ih =>
    rw [𝓢                 has, 𝓢                 has, add_pow_char_pow p k, ih]

private lemma exists_bombieri_theta [Fintype Fq] [CharP Fq p] (β c : Fq) {k : ℕ} (hk : 2 ≤ k) (hp3 : 3 ≤ p)
    (hcard : 𝓏            Fq = p ^ (2 * k)) :
    let r := p ^ k
    let q := r * r
    let M₁ := r - 1
    let M₂ := r + 3 * p
    ∃ w : ℕ → CurveAlg p β c,
      (∀ d ∈ degSet p M₂, MemV p M₁ (w d)) ∧
      (∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d = 0) ∧
      let Θ := ∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d ^ q
      MemV p (r * M₁ + q * M₂) Θ ∧ Θ ≠ 0 := by
  intro r q M₁ M₂
  have hr_ge : p ^ 2 ≤ r := Nat.pow_le_pow_right hp.out.pos hk
  have hpM₁ : p ≤ M₁ := by
    have : p * 3 ≤ p ^ 2 := by nlinarith
    omega
  have hpM₂ : p ≤ M₂ := by omega
  have hq_card : 𝓏            Fq = q := by
    rw [hcard]; dsimp [q, r]; rw [← pow_add, ← two_mul]
  have hpow_q : ∀ x : Fq, (x ^ r) ^ r = x := fun x => by
    rw [← pow_mul]; change x ^ q = x; rw [← hq_card]; exact FiniteField.pow_card x
  have hterm_mem : ∀ (d : degSet p M₂) (a : degSet p M₁),
      phiDeg p β c a.1 ^ r * phiDeg p β c d.1 ∈ subV p β c (r * M₁ + M₂) := fun d a =>
    mul_memV p (pow_memV p (phiDeg_mem_subV p β c a.2) r) (phiDeg_mem_subV p β c d.2)
  let L : (degSet p M₂ → degSet p M₁ → Fq) →ₗ[Fq] subV p β c (r * M₁ + M₂) :=
    { toFun := fun f => ∑ d : degSet p M₂, ∑ a : degSet p M₁,
        f d a • ⟨phiDeg p β c a.1 ^ r * phiDeg p β c d.1, hterm_mem d a⟩
      map_add' := fun f g => by
        simp only [Pi.add_apply, add_smul, 𝕞                     ]
      map_smul' := fun s f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Ŏ              , mul_smul] }
  have hdim_gt : Module.finrank Fq (subV p β c (r * M₁ + M₂)) <
      Module.finrank Fq (degSet p M₂ → degSet p M₁ → Fq) := by
    have hdom : Module.finrank Fq (degSet p M₂ → degSet p M₁ → Fq) =
        (degSet p M₂).card * (degSet p M₁).card := by
      rw [Module.finrank_pi_fintype]
      simp
    have hcod : Module.finrank Fq (subV p β c (r * M₁ + M₂)) ≤ r * M₁ + M₂ + 1 :=
      finrank_subV_le p β c _
    have hc1 : M₁ - p + 2 ≤ (degSet p M₁).card := card_degSet_ge p hpM₁
    have hc2 : M₂ - p + 2 ≤ (degSet p M₂).card := card_degSet_ge p hpM₂
    have hmul : (M₂ - p + 2) * (M₁ - p + 2) ≤ (degSet p M₂).card * (degSet p M₁).card :=
      Nat.mul_le_mul hc2 hc1
    have hstrict : r * M₁ + M₂ + 1 < (M₂ - p + 2) * (M₁ - p + 2) := by
      have hm1 : M₁ - p + 2 = r + 1 - p := by omega
      have hm2 : M₂ - p + 2 = r + 2 * p + 2 := by omega
      have hrm1 : r * M₁ + M₂ + 1 = r * r + 3 * p + 1 := by
        have hr1 : 1 ≤ r := by omega
        have hrr : r * (r - 1) + r = r * r := by
          calc r * (r - 1) + r = r * ((r - 1) + 1) := (𝕪            _ _).symm
            _ = r * r := by rw [𝔵                  hr1]
        change r * (r - 1) + (r + 3 * p) + 1 = r * r + 3 * p + 1
        omega
      rw [hm1, hm2, hrm1]
      zify [show p ≤ r + 1 by omega]
      have hpr : (p : ℤ) ^ 2 ≤ (r : ℤ) := by exact_mod_cast hr_ge
      have hp3' : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
      nlinarith
    omega
  have : Module.Finite Fq (subV p β c (r * M₁ + M₂)) :=
    Module.Finite.of_basis (subVBasis p β c (r * M₁ + M₂))
  have : CharP (CurveAlg p β c) p := by
    have hinj1 : 𝔇                  (algebraMap Fq (LPoly Fq)) := fun x y h => by
      have h1 : (LaurentPolynomial.C x * 1).coeff 0 = (LaurentPolynomial.C y * 1).coeff 0 := by
        simp only [mul_one, LaurentPolynomial.C_eq_algebraMap, h]
      rw [lp_coeff_C_mul, lp_coeff_C_mul] at h1
      have h10 : (1 : LPoly Fq).coeff 0 = 1 := by rw [← LaurentPolynomial.T_zero, lp_coeff_T, if_pos rfl]
      rw [h10, mul_one, mul_one] at h1; exact h1
    have hinj2 : 𝔇                  (algebraMap (LPoly Fq) (CurveAlg p β c)) := fun x y h => by
      have hsub : (algebraMap (LPoly Fq) (CurveAlg p β c) (x - y)) * yGen p β c ^ (⟨0, hp.out.pos⟩ : Fin p).val = 0 := by
        rw [map_sub, sub_eq_zero.mpr h, zero_mul]
      have hc : coeffLP p ((algebraMap (LPoly Fq) (CurveAlg p β c) (x - y)) *
          yGen p β c ^ (⟨0, hp.out.pos⟩ : Fin p).val) ⟨0, hp.out.pos⟩ = 0 := by
        rw [hsub]; simp [coeffLP]
      rw [coeffLP_smul_basis, if_pos rfl] at hc
      exact sub_eq_zero.mp hc
    have hinj : 𝔇                  (algebraMap Fq (CurveAlg p β c)) := by
      intro x y h; exact hinj1 (hinj2 (by simp only [← IsScalarTower.algebraMap_apply Fq (LPoly Fq) (CurveAlg p β c), h]))
    exact charP_of_injective_algebraMap hinj p
  have hnot_inj : ¬ 𝔇                  L := fun hinj =>
    (LinearMap.finrank_le_finrank_of_injective hinj).not_gt hdim_gt
  have hex_ker : ∃ f, f ≠ 0 ∧ L f = 0 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨f, hf1, hf2⟩
    exact ⟨f, hf2, hf1⟩
  rcases hex_ker with ⟨f, hf_ne, hf_ker⟩
  let w : ℕ → CurveAlg p β c := fun d =>
    if hd : d ∈ degSet p M₂ then
      ∑ a : degSet p M₁, (f ⟨d, hd⟩ a ^ r) • phiDeg p β c a.1
    else 0
  have hw_mem : ∀ d ∈ degSet p M₂, MemV p M₁ (w d) := fun d hd => by
    simp only [w, dif_pos hd]
    exact Submodule.sum_mem (subV p β c M₁) fun a _ =>
      Submodule.smul_mem _ _ (phiDeg_mem_subV p β c a.2)
  have hwr : ∀ (d : degSet p M₂),
      w d.1 ^ r = ∑ a : degSet p M₁, f d a • (phiDeg p β c a.1 ^ r) := fun d => by
    simp only [w, dif_pos d.2]
    rw [sum_pow_char_pow p k]
    refine 𝒢                rfl fun a _ => ?_
    have hsm : ∀ (s : Fq) (x : CurveAlg p β c),
        s • x = algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C s) * x :=
      fun s x => by rw [LaurentPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply, 𝒳               ]
    rw [hsm, mul_pow, ← map_pow, ← map_pow LaurentPolynomial.C, hpow_q, ← hsm]
  have hrel : ∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d = 0 := by
    rw [← ō                 (degSet p M₂)]
    have h0 : (L f).1 = 0 := congrArg Subtype.val hf_ker
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum,
      SetLike.val_smul] at h0
    rw [← h0]
    refine 𝒢                rfl fun d _ => ?_
    rw [hwr d, 𝓗             ]
    refine 𝒢                rfl fun a _ => smul_mul_assoc _ _ _
  have hw_ex : ∃ d ∈ degSet p M₂, w d ≠ 0 := by
    have : ∃ (d : degSet p M₂) (a : degSet p M₁), f d a ≠ 0 := by
      by_contra hall; push Not at hall
      exact hf_ne (funext fun d => funext fun a => hall d a)
    rcases this with ⟨d, a, hfa⟩
    refine ⟨d.1, d.2, fun h0 => ?_⟩
    have hsub : (∑ x : degSet p M₁, (f d x ^ r) •
        (⟨phiDeg p β c x.1, phiDeg_mem_subV p β c x.2⟩ : subV p β c M₁)) = 0 := by
      apply Subtype.ext
      simpa [w, dif_pos d.2] using h0
    have hli := (subVBasis p β c M₁).linearIndependent
    rw [𝔾                            ] at hli
    have hsub' : ∑ x : degSet p M₁, (f d x ^ r) • subVBasis p β c M₁ x = 0 := by
      simpa [subVBasis] using hsub
    have hr0 : f d a ^ r = 0 := hli (fun x => f d x ^ r) hsub' a
    apply hfa
    rw [← hpow_q (f d a), hr0, zero_pow (𝓲           hp.out.pos).ne']
  refine ⟨w, hw_mem, hrel, ?_, ?_⟩
  · exact Submodule.sum_mem (subV p β c (r * M₁ + q * M₂)) fun d hd =>
      mul_memV p (pow_memV p (hw_mem d hd) r)
        (pow_memV p (phiDeg_mem_subV p β c hd) q)
  · classical
    let S := (degSet p M₂).filter (fun d => w d ≠ 0)
    have hSne : S.Nonempty := by
      rcases hw_ex with ⟨d, hd, hnz⟩
      exact ⟨d, 𝒜.mpr                 ⟨hd, hnz⟩⟩
    let d₀ := S.max' hSne
    have hd₀S : d₀ ∈ S := Ř               S hSne
    have hd₀M : d₀ ∈ degSet p M₂ := (𝒜.mp                 hd₀S).1
    have hwd₀ : w d₀ ≠ 0 := (𝒜.mp                 hd₀S).2
    rcases exists_degInf p (hw_mem d₀ hd₀M).1 hwd₀ with ⟨dw, hdw, hcw⟩
    have hpow_w := pow_degInf p hdw hcw r
    have hphi_d₀ : MemV p d₀ (phiDeg p β c d₀) ∧ degCoeff p (phiDeg p β c d₀) d₀ ≠ 0 := by
      refine ⟨phi_memV p β c (fun hmod => ?_) (𝓁               d₀ p).le, ?_⟩
      · have hm := (𝒜.mp                 hd₀M).2
        rcases hm with h0 | hge
        · simp [h0] at hmod
        · exact 𝕸           hge hp.out.pos
      · unfold degCoeff phiDeg; rw [coeffLP_phi, if_pos ⟨rfl, rfl⟩]; exact one_ne_zero
    have hpow_phi := pow_degInf p hphi_d₀.1 hphi_d₀.2 q
    set D := r * dw + q * d₀
    have hlead := mul_degInf p hpow_w.1 hpow_w.2 hpow_phi.1 hpow_phi.2
    have hlead_nz : degCoeff p (w d₀ ^ r * phiDeg p β c d₀ ^ q) D ≠ 0 :=
      hlead.2.symm ▸ mul_ne_zero hpow_w.2 hpow_phi.2
    intro hΘ0
    have hsum_eq : (∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d ^ q) =
        w d₀ ^ r * phiDeg p β c d₀ ^ q +
          ∑ d ∈ S.erase d₀, w d ^ r * phiDeg p β c d ^ q := by
      have hfilt : (∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d ^ q) =
          ∑ d ∈ S, w d ^ r * phiDeg p β c d ^ q := by
        symm
        refine 𝔴                 (ř                    _ _) fun d hd hnot => ?_
        have hw0 : w d = 0 := by
          by_contra h; exact hnot (𝒜.mpr                 ⟨hd, h⟩)
        rw [hw0, zero_pow (𝓲           hp.out.pos).ne', zero_mul]
      rw [hfilt, ← 𝔫                    _ _ hd₀S]
    have hother_zero : degCoeff p (∑ d ∈ S.erase d₀, w d ^ r * phiDeg p β c d ^ q) D = 0 := by
      by_cases hD0 : D = 0
      · have hd₀0 : d₀ = 0 := by
          have hqpos : 0 < q := ā           (𝓲           hp.out.pos) (𝓲           hp.out.pos)
          have hqd0 : q * d₀ = 0 := by dsimp [D] at hD0; omega
          exact (Nat.mul_eq_zero.mp hqd0).resolve_left hqpos.ne'
        have hempty : S.erase d₀ = ∅ := by
          rw [Ś                                ]
          intro d hd
          have hne : d ≠ d₀ := (𝓰.mp                hd).1
          have hle : d ≤ d₀ := 𝖌              S d (𝓰.mp                hd).2
          omega
        rw [hempty, 𝔀               ]; simp [degCoeff, coeffLP]
      · refine degCoeff_eq_zero_of_memV p ?_ (ă          (𝒹                  hD0) Ā          )
        refine Submodule.sum_mem (subV p β c (D - 1)) fun d hd => ?_
        have hne : d ≠ d₀ := (𝓰.mp                hd).1
        have hdS : d ∈ S := (𝓰.mp                hd).2
        have hle : d ≤ d₀ := 𝖌              S d hdS
        have hlt : d + 1 ≤ d₀ := by omega
        have hdM : d ∈ degSet p M₂ := (𝒜.mp                 hdS).1
        have hmem_d : MemV p d (phiDeg p β c d) := by
          refine phi_memV p β c (fun hmod => ?_) (𝓁               d p).le
          rcases (𝒜.mp                 hdM).2 with rfl | hge
          · simp at hmod
          · exact 𝕸           hge hp.out.pos
        have hterm : MemV p (r * M₁ + q * d) (w d ^ r * phiDeg p β c d ^ q) :=
          mul_memV p (pow_memV p (hw_mem d hdM) r) (pow_memV p hmem_d q)
        refine memV_mono p ?_ hterm
        have hr_pos : 0 < r := by dsimp [r]; positivity
        have h1 : r * M₁ + r = q := by
          change r * (r - 1) + r = r * r
          calc r * (r - 1) + r = r * ((r - 1) + 1) := (𝕪            _ _).symm
            _ = r * r := by rw [𝔵                  hr_pos]
        have h2 : q * d + q ≤ q * d₀ := by
          calc q * d + q = q * (d + 1) := by ring
            _ ≤ q * d₀ := 𝖁                   q hlt
        omega
    have h0' : degCoeff p (w d₀ ^ r * phiDeg p β c d₀ ^ q +
        ∑ d ∈ S.erase d₀, w d ^ r * phiDeg p β c d ^ q) D = 0 := by
      rw [← hsum_eq, hΘ0]; simp [degCoeff, coeffLP]
    have hadd : degCoeff p (w d₀ ^ r * phiDeg p β c d₀ ^ q +
        ∑ d ∈ S.erase d₀, w d ^ r * phiDeg p β c d ^ q) D =
        degCoeff p (w d₀ ^ r * phiDeg p β c d₀ ^ q) D +
        degCoeff p (∑ d ∈ S.erase d₀, w d ^ r * phiDeg p β c d ^ q) D := by
      simp [degCoeff, coeffLP]
    rw [hadd, hother_zero, add_zero] at h0'
    exact hlead_nz h0'

/-! Norm polynomial of `Θ` on the free `Fq[X]`-basis `{1, X Y, ..., X Y^{p-1}}` of `Aplus` -/

private def shiftOf {n : ℕ} (e : Fin n) : ℕ := if e.val = 0 then 0 else 1

private noncomputable def aplusVec (β c : Fq) (e : Fin p) : CurveAlg p β c :=
  phi p β c (shiftOf e) e

private lemma aplusVec_memV (β c : Fq) (e : Fin p) :
    MemV p (p * shiftOf e + e.val) (aplusVec p β c e) :=
  phi_memV p β c (fun he => by simp [shiftOf, he]) le_rfl

private noncomputable def lpToShiftedPoly (f : LPoly Fq) (s : ℕ) : Fq[X] :=
  LaurentPolynomial.trunc (LaurentPolynomial.T (-(s : ℤ)) * f)

private lemma coeff_trunc_eq (g : LPoly Fq) (n : ℕ) :
    (LaurentPolynomial.trunc g).coeff n = g.coeff (n : ℤ) := by
  induction g using LaurentPolynomial.induction_on_mul_T with
  | mul_T q k =>
    induction q using 𝔐                        with
    | add q₁ q₂ ih₁ ih₂ =>
      simp only [map_add, add_mul, coeff_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]; rfl
    | monomial m a =>
      rw [𝔁                           , mul_assoc, ← LaurentPolynomial.T_add,
        LaurentPolynomial.trunc_C_mul_T, lp_coeff_C_mul, lp_coeff_T]
      by_cases h0 : (0 : ℤ) ≤ (m : ℤ) + -(k : ℤ)
      · rw [if_pos h0, coeff_monomial]
        have hiff : ((m : ℤ) + -(k : ℤ)).toNat = n ↔ (n : ℤ) = (m : ℤ) + -(k : ℤ) := by
          constructor
          · intro h; rw [← h, 𝒿                   h0]
          · intro h; rw [← h, Int.toNat_natCast]
        by_cases h : (n : ℤ) = (m : ℤ) + -(k : ℤ)
        · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
        · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
      · rw [if_neg h0, coeff_zero, if_neg (by omega), mul_zero]

private lemma coeff_lpToShiftedPoly (f : LPoly Fq) (s n : ℕ) :
    (lpToShiftedPoly f s).coeff n = f.coeff ((s + n : ℕ) : ℤ) := by
  unfold lpToShiftedPoly
  rw [coeff_trunc_eq, lp_coeff_T_mul]
  congr 1; omega

private lemma toLaurent_lpToShiftedPoly {f : LPoly Fq} {s : ℕ}
    (hf : ∀ i : ℤ, f.coeff i ≠ 0 → (s : ℤ) ≤ i) :
    LaurentPolynomial.T (s : ℤ) * (lpToShiftedPoly f s).toLaurent = f := by
  apply LaurentPolynomial.ext; intro i
  rw [lp_coeff_T_mul]
  by_cases hge : (s : ℤ) ≤ i
  · set n : ℕ := (i - (s : ℤ)).toNat
    have hn : (n : ℤ) = i - (s : ℤ) := 𝒿                   (sub_nonneg.mpr hge)
    have htl : (lpToShiftedPoly f s).toLaurent.coeff (n : ℤ) = (lpToShiftedPoly f s).coeff n :=
      by rw [Ć                         ]; exact Finsupp.mapDomain_apply Nat.cast_injective _ n
    rw [← hn, htl, coeff_lpToShiftedPoly]
    congr 1; omega
  · push Not at hge
    have hnot : i - (s : ℤ) ∉ 𝖎         (Ī        : ℕ → ℤ) := by rintro ⟨n, hn⟩; omega
    have hlhs : (lpToShiftedPoly f s).toLaurent.coeff (i - (s : ℤ)) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ hnot
    rw [hlhs]
    by_contra hne
    exact hge.not_ge (hf i (Ne.symm hne))

private noncomputable def mulMat (β c : Fq) (z : CurveAlg p β c) :
    Matrix (Fin p) (Fin p) Fq[X] :=
  fun i j => lpToShiftedPoly (coeffLP p (z * aplusVec p β c j) i) (shiftOf i)

private lemma mulMat_spec {β c : Fq} {z : CurveAlg p β c} (hz : MemAplus p z) (j : Fin p) :
    z * aplusVec p β c j =
      ∑ i : Fin p,
        algebraMap (LPoly Fq) (CurveAlg p β c) ((mulMat p β c z i j).toLaurent) *
          aplusVec p β c i := by
  have hzj : MemAplus p (z * aplusVec p β c j) :=
    memAplus_mul p hz (aplusVec_memV p β c j).1
  conv_lhs => rw [← (curveBasis p β c).sum_repr (z * aplusVec p β c j)]
  refine 𝒢                rfl fun i _ => ?_
  change (coeffLP p (z * aplusVec p β c j) i) • curveBasis p β c i = _
  rw [𝒳               , curveBasis_apply]
  have hmerge : algebraMap (LPoly Fq) (CurveAlg p β c) ((mulMat p β c z i j).toLaurent) *
      algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T (shiftOf i : ℤ)) =
      algebraMap (LPoly Fq) (CurveAlg p β c) (coeffLP p (z * aplusVec p β c j) i) := by
    rw [← map_mul, mul_comm ((mulMat p β c z i j).toLaurent), mulMat, toLaurent_lpToShiftedPoly]
    intro m hm
    have h := hzj i m hm
    by_cases hi0 : i.val = 0
    · simp [shiftOf, hi0, h.1]
    · simp [shiftOf, hi0, h.2 hi0]
  change _ = algebraMap _ _ _ * (algebraMap _ _ (LaurentPolynomial.T (shiftOf i : ℤ)) * yGen p β c ^ i.val)
  rw [← mul_assoc, hmerge]

private lemma mulMat_entry_deg {β c : Fq} {D : ℕ} {z : CurveAlg p β c} (hz : MemV p D z)
    (i j : Fin p) (hnz : mulMat p β c z i j ≠ 0) :
    p * (mulMat p β c z i j).natDegree + (p * shiftOf i + i.val) ≤
      D + (p * shiftOf j + j.val) := by
  have hmem : MemV p (D + (p * shiftOf j + j.val)) (z * aplusVec p β c j) :=
    mul_memV p hz (aplusVec_memV p β c j)
  set n := (mulMat p β c z i j).natDegree
  have hlc : (mulMat p β c z i j).coeff n ≠ 0 := 𝓸.mpr                               hnz
  rw [mulMat, coeff_lpToShiftedPoly] at hlc
  have hle : p * (shiftOf i + n) + i.val ≤ D + (p * shiftOf j + j.val) := by
    exact_mod_cast hmem.2 i ((shiftOf i + n : ℕ) : ℤ) hlc
  linarith

private lemma mulMat_det_natDegree_le {β c : Fq} {D : ℕ} {z : CurveAlg p β c}
    (hz : MemV p D z) :
    (mulMat p β c z).det.natDegree ≤ D := by
  rw [Matrix.det_apply]
  refine ĉ                                        _ _ fun σ _ => ?_
  by_cases h0 : (Equiv.Perm.sign σ • ∏ j : Fin p, mulMat p β c z (σ j) j) = 0
  · simp [h0]
  · have hsign : (Equiv.Perm.sign σ • ∏ j : Fin p, mulMat p β c z (σ j) j).natDegree ≤
        (∏ j : Fin p, mulMat p β c z (σ j) j).natDegree := by
      rcases 𝖃                   (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    refine hsign.trans ?_
    have hprod_nz : (∏ j : Fin p, mulMat p β c z (σ j) j) ≠ 0 := fun hp0 => by
      simp [hp0] at h0
    have hall_nz : ∀ j : Fin p, mulMat p β c z (σ j) j ≠ 0 := fun j hj =>
      hprod_nz (Œ                   (𝒦               j) hj)
    have hdeg_prod : (∏ j : Fin p, mulMat p β c z (σ j) j).natDegree =
        ∑ j : Fin p, (mulMat p β c z (σ j) j).natDegree :=
      𝔈                         _ _ fun j _ => hall_nz j
    rw [hdeg_prod]
    have hsum : ∑ j : Fin p,
        (p * (mulMat p β c z (σ j) j).natDegree + (p * shiftOf (σ j) + (σ j).val)) ≤
        ∑ j : Fin p, (D + (p * shiftOf j + j.val)) :=
      𝓇                 fun j _ => mulMat_entry_deg p hz (σ j) j (hall_nz j)
    have hbij : ∑ j : Fin p, (p * shiftOf (σ j) + (σ j).val) =
        ∑ j : Fin p, (p * shiftOf j + j.val) :=
      Equiv.sum_comp σ (fun j => p * shiftOf j + j.val)
    simp only [𝕞                     , ← 𝒲             , hbij, 𝓎               ,
      𝓊               , 𝕼               , smul_eq_mul] at hsum
    have hp_pos : 0 < p := hp.out.pos
    exact 𝕛                         (by omega) hp_pos

private lemma mulMat_det_ne_zero {β c : Fq} {z : CurveAlg p β c}
    (hz : MemAplus p z) (hnz : z ≠ 0) :
    (mulMat p β c z).det ≠ 0 := by
  have : Nonempty (Fin p) := ⟨⟨0, hp.out.pos⟩⟩
  intro hdet
  let K := FractionRing Fq[X]
  let MK : Matrix (Fin p) (Fin p) K := (mulMat p β c z).map (algebraMap Fq[X] K)
  have hdetK : MK.det = 0 := by
    have h := RingHom.map_det (algebraMap Fq[X] K) (mulMat p β c z); rw [hdet, map_zero] at h; exact h.symm
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdetK with ⟨v, hv_ne, hv0⟩
  have hden : ∀ j : Fin p, ∃ (num : Fq[X]) (den : nonZeroDivisors Fq[X]),
      v j = IsLocalization.mk' K num den := fun j => by
    rcases IsLocalization.surj (nonZeroDivisors Fq[X]) (v j) with ⟨ab, hab⟩
    rcases ab with ⟨a, b⟩
    exact ⟨a, b, (IsLocalization.mk'_eq_iff_eq_mul.mpr hab.symm).symm⟩
  choose num den hvd using hden
  let D : Fq[X] := ∏ j : Fin p, (den j).1
  have hD_nz : D ≠ 0 := Ő.mpr                       fun j _ =>
    mem_nonZeroDivisors_iff_ne_zero.mp (den j).2
  let g : Fin p → Fq[X] := fun j => num j * ∏ l ∈ 𝒪.erase           j, (den l).1
  have hg_eq : ∀ j : Fin p, algebraMap Fq[X] K (g j) = algebraMap Fq[X] K D * v j := fun j => by
    have hDsplit : D = (den j).1 * ∏ l ∈ 𝒪.erase           j, (den l).1 := by
      exact (ŗ                     𝒪           (fun l => (den l).1) (𝒦               j)).symm
    simp only [g, hvd j, hDsplit, map_mul]
    rw [mul_comm (algebraMap Fq[X] K (den j).1), mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul,
      IsLocalization.mk'_mul_cancel_left, mul_comm]
  have hg_ne : ∃ j : Fin p, g j ≠ 0 := by
    by_contra hall; push Not at hall
    apply hv_ne; ext j
    have h0 : algebraMap Fq[X] K D * v j = 0 := by rw [← hg_eq j, hall j, map_zero]
    have hD_K : algebraMap Fq[X] K D ≠ 0 := fun h =>
      hD_nz (IsFractionRing.injective Fq[X] K (h.trans (map_zero _).symm))
    exact (mul_eq_zero.mp h0).resolve_left hD_K
  have hmul_zero : ∀ i : Fin p, ∑ j : Fin p, mulMat p β c z i j * g j = 0 := fun i => by
    apply IsFractionRing.injective Fq[X] K
    simp only [map_sum, map_mul, map_zero, hg_eq]
    have : ∑ j : Fin p, algebraMap Fq[X] K (mulMat p β c z i j) *
        (algebraMap Fq[X] K D * v j) =
        algebraMap Fq[X] K D * (MK.mulVec v i) := by
      simp only [Matrix.mulVec, dotProduct, MK, Matrix.map_apply, 𝒲             ]
      refine 𝒢                rfl fun j _ => by ring
    rw [this, hv0, Pi.zero_apply, mul_zero]
  let W : CurveAlg p β c :=
    ∑ j : Fin p,
      algebraMap (LPoly Fq) (CurveAlg p β c) ((g j).toLaurent) * aplusVec p β c j
  have hW_aplus : MemAplus p W := by
    intro e m hm
    have hco : coeffLP p W e =
        LaurentPolynomial.T (shiftOf e : ℤ) * (g e).toLaurent := by
      simp only [W, coeffLP, map_sum, Finsupp.coe_finsetSum, 𝔛               ]
      rw [𝓃                    e]
      · unfold aplusVec phi
        rw [← mul_assoc, ← map_mul, mul_comm _ (LaurentPolynomial.T _)]
        change coeffLP p _ e = _
        rw [coeffLP_smul_basis, if_pos rfl]
      · intro j _ hje
        unfold aplusVec phi
        rw [← mul_assoc, ← map_mul]
        change coeffLP p _ e = _
        rw [coeffLP_smul_basis, if_neg hje.symm]
      · intro h; exact absurd (𝒦               e) h
    rw [hco, lp_coeff_T_mul] at hm
    have hnn : 0 ≤ m - (shiftOf e : ℤ) := by
      by_contra hlt; push Not at hlt
      exact hm (Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨n, hn⟩; change (n : ℤ) = m - (shiftOf e : ℤ) at hn; omega))
    refine ⟨by omega, fun he => by simp [shiftOf, he] at hnn; omega⟩
  have hW_nz : W ≠ 0 := by
    rcases hg_ne with ⟨j₀, hj₀⟩
    intro hW0
    have hco : coeffLP p W j₀ = 0 := by simp [hW0, coeffLP]
    have hco2 : coeffLP p W j₀ =
        LaurentPolynomial.T (shiftOf j₀ : ℤ) * (g j₀).toLaurent := by
      simp only [W, coeffLP, map_sum, Finsupp.coe_finsetSum, 𝔛               ]
      rw [𝓃                    j₀]
      · unfold aplusVec phi
        rw [← mul_assoc, ← map_mul, mul_comm _ (LaurentPolynomial.T _)]
        change coeffLP p _ j₀ = _
        rw [coeffLP_smul_basis, if_pos rfl]
      · intro j _ hje
        unfold aplusVec phi
        rw [← mul_assoc, ← map_mul]
        change coeffLP p _ j₀ = _
        rw [coeffLP_smul_basis, if_neg hje.symm]
      · intro h; exact absurd (𝒦               j₀) h
    rw [hco2] at hco
    have htl : (g j₀).toLaurent = 0 := by
      have := congrArg (LaurentPolynomial.T (-(shiftOf j₀ : ℤ)) * ·) hco
      simpa [← mul_assoc, ← LaurentPolynomial.T_add] using this
    exact hj₀ (ą                              (by simpa using htl))
  have hzW : z * W = 0 := by
    simp only [W, 𝒲             ]
    have hstep : ∀ j : Fin p,
        z * (algebraMap (LPoly Fq) (CurveAlg p β c) ((g j).toLaurent) * aplusVec p β c j) =
        ∑ i : Fin p,
          algebraMap (LPoly Fq) (CurveAlg p β c)
            ((mulMat p β c z i j * g j).toLaurent) * aplusVec p β c i := fun j => by
      rw [← mul_assoc, mul_comm z, mul_assoc, mulMat_spec p hz j, 𝒲             ]
      refine 𝒢                rfl fun i _ => ?_
      rw [← mul_assoc, ← map_mul, mul_comm ((g j).toLaurent), ← 𝕐.map_mul                   ]
    simp_rw [hstep]
    rw [𝓩              ]
    refine 𝓈                  fun i _ => ?_
    rw [← 𝓗             , ← map_sum, ← map_sum 𝕐                   , hmul_zero i,
      map_zero, map_zero, zero_mul]
  exact aplus_mul_ne_zero p hz hnz hW_aplus hW_nz hzW

/-! Vanishing of `mulMat Θ` modulo `(X - C x₀)^r` at every `Fq`-rational point -/

private lemma poly_eq_zero_of_unit_diff_roots {S : Type*} [CommRing S] :
    ∀ (m : ℕ) (Q : S[X]) (pts : Fin m → S),
      Q.degree < (m : WithBot ℕ) →
      (∀ t : Fin m, Q.eval (pts t) = 0) →
      (∀ t₁ t₂ : Fin m, t₁ ≠ t₂ → IsUnit (pts t₁ - pts t₂)) →
      Q = 0
  | 0, Q, _, hdeg, _, _ => 𝕆.mp                        ((by cases hd : Q.degree with | bot => rfl | coe k => rw [hd] at hdeg; exact absurd hdeg (by simp)))
  | m + 1, Q, pts, hdeg, heval, hunit => by
    have hdvd : X - C (pts 0) ∣ Q := Ě.mpr                         (heval 0)
    rcases hdvd with ⟨Q₁, hQ₁⟩
    suffices hQ₁0 : Q₁ = 0 by rw [hQ₁, hQ₁0, mul_zero]
    refine poly_eq_zero_of_unit_diff_roots m Q₁ (fun t => pts t.succ) ?_ ?_ ?_
    · by_cases hQ0 : Q₁ = 0
      · simp [hQ0]
      · have hmon : (X - C (pts 0) : S[X]).Monic := Đ                        (pts 0)
        have hdegQ : Q.degree = (X - C (pts 0) : S[X]).degree + Q₁.degree := by
          rw [hQ₁]; exact Ĝ                      (by
            rw [hmon.leadingCoeff, one_mul]; exact 𝓸.mpr                               hQ0)
        have : Nontrivial S := ⟨⟨Q₁.leadingCoeff, 0, 𝓸.mpr                               hQ0⟩⟩
        rw [hdegQ, ĝ                        ] at hdeg
        cases hd : Q₁.degree with
        | bot => exact absurd (𝕆.mp                        hd) hQ0
        | coe k =>
          rw [hd] at hdeg
          have hdeg' : ((1 + k : ℕ) : WithBot ℕ) < ((m + 1 : ℕ) : WithBot ℕ) := by
            rwa [𝖟           , 𝔩           ]
          have hk : 1 + k < m + 1 := WithBot.coe_lt_coe.mp hdeg'
          have hkm : k < m := by omega
          exact WithBot.coe_lt_coe.mpr hkm
    · intro t
      have h0 := heval t.succ
      rw [hQ₁, 𝕗                  , ė                  , 𝕣                , 𝕤                ] at h0
      rcases hunit t.succ 0 (Fin.succ_ne_zero t) with ⟨u, hu⟩
      rw [← hu] at h0
      have := congrArg ((↑u⁻¹ : S) * ·) h0
      simpa [← mul_assoc] using this
    · intro t₁ t₂ hne
      exact hunit t₁.succ t₂.succ (Fin.succ_inj.not.mpr hne)

private lemma artin_schreier_lift {S : Type*} [CommRing S] [CharP S p]
    (u g : S) {r : ℕ} (hu : u ^ r = 0) (y₀ : S) (hy₀ : ∃ s : S, y₀ ^ p - y₀ - g = u * s) :
    ∃ y : S, y ^ p - y = g ∧ ∃ t : S, y - y₀ = u * t := by
  suffices hstep : ∀ n : ℕ, ∃ y : S,
      (∃ s : S, y ^ p - y - g = u ^ (n + 1) * s) ∧ (∃ t : S, y - y₀ = u * t) by
    rcases hstep r with ⟨y, ⟨s, hs⟩, ht⟩
    refine ⟨y, ?_, ht⟩
    rw [pow_succ, hu, zero_mul, zero_mul] at hs
    exact sub_eq_zero.mp hs
  intro n
  induction n with
  | zero =>
    rcases hy₀ with ⟨s, hs⟩
    exact ⟨y₀, ⟨s, by simpa using hs⟩, ⟨0, by simp⟩⟩
  | succ n ih =>
    rcases ih with ⟨y, ⟨s, hs⟩, ⟨t, ht⟩⟩
    set δ := y ^ p - y - g
    refine ⟨y + δ, ?_, ?_⟩
    · have hp2 : 2 ≤ p := hp.out.two_le
      have hcalc : (y + δ) ^ p - (y + δ) - g = δ ^ p := by
        rw [add_pow_char]
        dsimp [δ]; ring
      rw [hcalc, hs, mul_pow, ← pow_mul]
      have hge : n + 2 ≤ (n + 1) * p := by nlinarith
      refine ⟨u ^ ((n + 1) * p - (n + 2)) * s ^ p, ?_⟩
      rw [← mul_assoc, ← pow_add, 𝔚                 hge]
    · refine ⟨t + u ^ n * s, ?_⟩
      have : y + δ - y₀ = (y - y₀) + δ := by ring
      rw [this, ht, hs, pow_succ']; ring

private noncomputable def evalPt {β c : Fq} (x₀ y₀ : Fq) (hx₀ : x₀ ≠ 0)
    (hy₀ : y₀ ^ p - y₀ = x₀ + β + c * x₀⁻¹) : CurveAlg p β c →+* Fq := by
  let lpHom : LPoly Fq →+* Fq := AddMonoidAlgebra.liftNCRingHom (RingHom.id Fq)
    ((Units.coeHom Fq).comp (zpowersHom Fqˣ (Units.mk0 x₀ hx₀))) (fun _ _ => Commute.all _ _)
  refine AdjoinRoot.lift lpHom y₀ ?_
  unfold curveRel
  simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
  have hT1 : lpHom (LaurentPolynomial.T 1) = x₀ := by
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (1 : ℤ) (1 : Fq)) = x₀
    rw [AddMonoidAlgebra.liftNCRingHom_single]; simp
  have hTm1 : lpHom (LaurentPolynomial.T (-1)) = x₀⁻¹ := by
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (-1 : ℤ) (1 : Fq)) = x₀⁻¹
    rw [AddMonoidAlgebra.liftNCRingHom_single]; simp
  have hC : ∀ s : Fq, lpHom (LaurentPolynomial.C s) = s := fun s => by
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (0 : ℤ) s) = s
    rw [AddMonoidAlgebra.liftNCRingHom_single]; simp
  rw [map_add, map_add, map_mul, hT1, hTm1, hC, hC, hy₀, sub_self]

private lemma mulMat_dvd_at_point [Fintype Fq] [CharP Fq p] {β c : Fq} {k M₂ : ℕ}
    (hcard : 𝓏            Fq = p ^ (2 * k))
    {w : ℕ → CurveAlg p β c}
    (hΘA : MemAplus p (∑ d ∈ degSet p M₂,
      w d ^ (p ^ k) * phiDeg p β c d ^ (p ^ k * p ^ k)))
    (hrel : ∑ d ∈ degSet p M₂, w d ^ (p ^ k) * phiDeg p β c d = 0)
    {x₀ y₀ : Fq} (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ^ p - y₀ = x₀ + β + c * x₀⁻¹)
    (i j : Fin p) :
    let r := p ^ k
    let q := r * r
    let Θ := ∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d ^ q
    (X - C x₀) ^ r ∣ mulMat p β c Θ i j := by
  intro r q Θ
  have hr_pos : 0 < r := 𝓲           hp.out.pos
  let I : Ideal Fq[X] := Ideal.span {(X - C x₀) ^ r}
  let Sr := Fq[X] ⧸ I
  let mk : Fq[X] →+* Sr := Ideal.Quotient.mk I
  let cHom : Fq →+* Sr := mk.comp C
  have : CharP Sr p := by
    constructor
    intro n
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨m, rfl⟩
      refine ⟨fun _ => ⟨m, rfl⟩, fun _ => ?_⟩
      rw [𝓉           , show (p : Sr) = cHom (p : Fq) from map_natCast cHom p, CharP.cast_eq_zero, map_zero, zero_mul]
    · refine ⟨fun h0 => ?_, fun h => absurd h hdvd⟩
      have hne : (n : Fq) ≠ 0 := fun h => hdvd ((CharP.cast_eq_zero_iff Fq p n).mp h)
      have hcn : mk (C (n : Fq)) = 0 := by have : (n : Sr) = cHom (n : Fq) := map_natCast cHom n; rwa [this] at h0
      have hdvdP : (X - C x₀) ^ r ∣ C (n : Fq) := Ideal.mem_span_singleton.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp hcn)
      have hdeg := 𝓻                              hdvdP (Ĩ.mpr                    hne)
      rw [ď                     , 𝓜                       , Č                           ,
        mul_one] at hdeg
      omega
  let u : Sr := mk (X - C x₀)
  have hu_pow : u ^ r = 0 := by
    dsimp [u]
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hu_nil : IsNilpotent u := ⟨r, hu_pow⟩
  have hx_eq : mk X = cHom x₀ + u := by
    simp only [cHom, RingHom.coe_comp, Ĵ                  , u, ← map_add, add_sub_cancel]
  have hx_unit : IsUnit (mk X) := by
    rw [hx_eq]
    have hc_unit : IsUnit (cHom x₀) := (IsUnit.mk0 x₀ hx₀).map cHom
    rcases hc_unit with ⟨uc, huc⟩
    rw [← huc, add_comm]
    have hnil2 : IsNilpotent (u * (↑uc⁻¹ : Sr)) := by
      rcases hu_nil with ⟨m, hm⟩; exact ⟨m, by rw [mul_pow, hm, zero_mul]⟩
    have hrew : u + (↑uc : Sr) = (1 + u * (↑uc⁻¹ : Sr)) * (↑uc : Sr) := by
      rw [add_mul, one_mul, mul_assoc, Units.inv_mul, mul_one, add_comm]
    rw [hrew]; exact hnil2.isUnit_one_add.mul uc.isUnit
  rcases hx_unit with ⟨uX, huX⟩
  let lpSr : LPoly Fq →+* Sr := AddMonoidAlgebra.liftNCRingHom cHom
    ((Units.coeHom Sr).comp (zpowersHom Srˣ uX)) (fun _ _ => .all _ _)
  have hlpSr_C : ∀ s : Fq, lpSr (LaurentPolynomial.C s) = cHom s := fun s => by
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (0 : ℤ) s) = _
    rw [AddMonoidAlgebra.liftNCRingHom_single]; simp
  have hlpSr_T1 : lpSr (LaurentPolynomial.T 1) = mk X := by
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (1 : ℤ) (1 : Fq)) = _
    rw [AddMonoidAlgebra.liftNCRingHom_single]; simp [huX]
  have hlpSr_Tm1 : lpSr (LaurentPolynomial.T (-1)) = (↑uX⁻¹ : Sr) := by
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (-1 : ℤ) (1 : Fq)) = _
    rw [AddMonoidAlgebra.liftNCRingHom_single]; simp
  have hlpSr_poly : ∀ f : Fq[X], lpSr f.toLaurent = mk f := fun f => by
    induction f using 𝔐                        with
    | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add]
    | monomial n s =>
      rw [𝔁                           , ← ĩ                                 ,
        map_mul, hlpSr_C, map_mul]
      congr 1
      have hTn : LaurentPolynomial.T (n : ℤ) = (LaurentPolynomial.T 1 : LPoly Fq) ^ n := by
        induction n with
        | zero => simp [LaurentPolynomial.T_zero]
        | succ n ih =>
          rw [pow_succ, ← ih, ← LaurentPolynomial.T_add]; push_cast; rfl
      rw [hTn, map_pow, hlpSr_T1, map_pow]
  have hlpSr_mod : ∀ f : LPoly Fq, ∃ s : Sr,
      lpSr f - cHom (evalPt p x₀ y₀ hx₀ hy₀ (algebraMap (LPoly Fq) (CurveAlg p β c) f)) = u * s := by
    have hinv_mod : ∃ s : Sr, (↑uX⁻¹ : Sr) - cHom x₀⁻¹ = u * s := by
      refine ⟨-(↑uX⁻¹ : Sr) * cHom x₀⁻¹, ?_⟩
      have h1 : (↑uX : Sr) * (↑uX⁻¹ : Sr) = 1 := Units.mul_inv uX
      have h2 : (↑uX : Sr) = cHom x₀ + u := by rw [huX, hx_eq]
      have h3 : cHom x₀ * cHom x₀⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx₀, map_one]
      calc (↑uX⁻¹ : Sr) - cHom x₀⁻¹
          = (↑uX⁻¹ : Sr) * (cHom x₀ * cHom x₀⁻¹) - ((↑uX : Sr) * (↑uX⁻¹ : Sr)) * cHom x₀⁻¹ := by
              rw [h3, mul_one, h1, one_mul]
        _ = u * (-(↑uX⁻¹ : Sr) * cHom x₀⁻¹) := by rw [h2]; ring
    have hev_T : ∀ m : ℤ, evalPt p x₀ y₀ hx₀ hy₀
        (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T m)) = x₀ ^ m := fun m => by
      unfold evalPt
      rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
      exact (AddMonoidAlgebra.liftNCRingHom_single _ _ _ m (1 : Fq)).trans (by simp)
    have hev_C : ∀ s : Fq, evalPt p x₀ y₀ hx₀ hy₀
        (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C s)) = s := fun s => by
      unfold evalPt
      rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
      exact (AddMonoidAlgebra.liftNCRingHom_single _ _ _ (0 : ℤ) s).trans (by simp)
    intro f
    refine AddMonoidAlgebra.induction_linear f ⟨0, by simp⟩
      (fun f₁ f₂ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ =>
        ⟨s₁ + s₂, by simp only [map_add]; linear_combination hs₁ + hs₂⟩)
      fun m s => ?_
    have hsingle : (AddMonoidAlgebra.single m s : LPoly Fq) =
        LaurentPolynomial.C s * LaurentPolynomial.T m :=
      LaurentPolynomial.single_eq_C_mul_T s m
    have hTm : ∃ st : Sr,
        lpSr (LaurentPolynomial.T m) -
          cHom (evalPt p x₀ y₀ hx₀ hy₀
            (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T m))) = u * st := by
      have hpos : ∀ n : ℕ, ∃ st : Sr,
          lpSr (LaurentPolynomial.T (n : ℤ)) - cHom (x₀ ^ n) = u * st := fun n => by
        induction n with
        | zero => exact ⟨0, by simp [LaurentPolynomial.T_zero]⟩
        | succ n ihn =>
          rcases ihn with ⟨st, hst⟩
          have hsp : (LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) : LPoly Fq) =
              LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T 1 := by
            rw [← LaurentPolynomial.T_add]; push_cast; rfl
          rw [hsp, map_mul, hlpSr_T1, hx_eq, pow_succ, map_mul]
          refine ⟨st * (cHom x₀ + u) + cHom (x₀ ^ n), ?_⟩
          linear_combination hst * (cHom x₀ + u)
      have hneg : ∀ n : ℕ, ∃ st : Sr,
          lpSr (LaurentPolynomial.T (-(n : ℤ))) - cHom ((x₀⁻¹) ^ n) = u * st := fun n => by
        induction n with
        | zero => exact ⟨0, by simp [LaurentPolynomial.T_zero]⟩
        | succ n ihn =>
          rcases ihn with ⟨st, hst⟩
          rcases hinv_mod with ⟨si, hsi⟩
          have hsp : (LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) : LPoly Fq) =
              LaurentPolynomial.T (-(n : ℤ)) * LaurentPolynomial.T (-1) := by
            rw [← LaurentPolynomial.T_add]; push_cast; ring
          rw [hsp, map_mul, hlpSr_Tm1, pow_succ, map_mul]
          refine ⟨st * (↑uX⁻¹ : Sr) + cHom ((x₀⁻¹) ^ n) * si, ?_⟩
          linear_combination hst * (↑uX⁻¹ : Sr) + cHom ((x₀⁻¹) ^ n) * hsi
      cases m with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, hev_T, zpow_natCast]; exact hpos n
      | negSucc n =>
        have hns : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
        rw [hns, hev_T, zpow_neg, zpow_natCast, ← inv_pow]; exact hneg (n + 1)
    rcases hTm with ⟨st, hst⟩
    refine ⟨cHom s * st, ?_⟩
    rw [hsingle, map_mul, hlpSr_C, map_mul, map_mul, map_mul, hev_C]
    linear_combination cHom s * hst
  set gSr : Sr := lpSr (LaurentPolynomial.T 1 + LaurentPolynomial.C β +
    LaurentPolynomial.C c * LaurentPolynomial.T (-1))
  have hgSr_mod : ∃ sg : Sr, gSr - cHom (x₀ + β + c * x₀⁻¹) = u * sg := by
    have hev : evalPt p x₀ y₀ hx₀ hy₀ (algebraMap (LPoly Fq) (CurveAlg p β c)
        (LaurentPolynomial.T 1 + LaurentPolynomial.C β +
          LaurentPolynomial.C c * LaurentPolynomial.T (-1))) = x₀ + β + c * x₀⁻¹ := by
      have hT : ∀ m : ℤ, evalPt p x₀ y₀ hx₀ hy₀
          (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T m)) = x₀ ^ m := fun m => by
        unfold evalPt; rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
        exact (AddMonoidAlgebra.liftNCRingHom_single _ _ _ m (1 : Fq)).trans (by simp)
      have hC : ∀ s : Fq, evalPt p x₀ y₀ hx₀ hy₀
          (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C s)) = s := fun s => by
        unfold evalPt; rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
        exact (AddMonoidAlgebra.liftNCRingHom_single _ _ _ (0 : ℤ) s).trans (by simp)
      simp only [map_add, map_mul, hT, hC, zpow_one, zpow_neg_one]
    rw [← hev]
    exact hlpSr_mod _
  have hyt_ex : ∀ t : Fin p, ∃ yt : Sr,
      yt ^ p - yt = gSr ∧ ∃ st : Sr, yt - cHom (y₀ + (t.val : Fq)) = u * st := fun t => by
    have hyt0 : (y₀ + (t.val : Fq)) ^ p - (y₀ + (t.val : Fq)) = x₀ + β + c * x₀⁻¹ := by
      have htf : (t.val : Fq) ^ p = (t.val : Fq) := (by rw [← map_natCast (𝒥            (dvd_refl p) Fq), ← map_pow, 𝔘            ])
      rw [add_pow_char, htf]
      linear_combination hy₀
    rcases hgSr_mod with ⟨sg, hsg⟩
    refine artin_schreier_lift p u gSr hu_pow (cHom (y₀ + (t.val : Fq))) ⟨-sg, ?_⟩
    have : cHom (y₀ + (t.val : Fq)) ^ p - cHom (y₀ + (t.val : Fq)) = cHom (x₀ + β + c * x₀⁻¹) := by
      rw [← map_pow, ← map_sub, hyt0]
    rw [this]; linear_combination -hsg
  choose yt hyt_eq hyt_mod using hyt_ex
  have hyt_Theta : ∀ t : Fin p, ∃ ev : CurveAlg p β c →+* Sr,
      (∀ f : LPoly Fq, ev (algebraMap (LPoly Fq) (CurveAlg p β c) f) = lpSr f) ∧
      ev (yGen p β c) = yt t ∧ ev Θ = 0 := fun t => by
    let y_t : Fq := y₀ + (t.val : Fq)
    have hyt_fq : y_t ^ p - y_t = x₀ + β + c * x₀⁻¹ := by
      dsimp [y_t]
      have htf : (t.val : Fq) ^ p = (t.val : Fq) := (by rw [← map_natCast (𝒥            (dvd_refl p) Fq), ← map_pow, 𝔘            ])
      rw [add_pow_char, htf]; linear_combination hy₀
    let ev : CurveAlg p β c →+* Sr := AdjoinRoot.lift lpSr (yt t) (by
      unfold curveRel
      simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
      change (yt t) ^ p - yt t - gSr = 0
      rw [hyt_eq t, sub_self])
    have hev_of : ∀ f : LPoly Fq, ev (algebraMap (LPoly Fq) (CurveAlg p β c) f) = lpSr f :=
      fun f => AdjoinRoot.lift_of _
    have hev_y : ev (yGen p β c) = yt t := AdjoinRoot.lift_root _
    have hev_mod : ∀ z : CurveAlg p β c, ∃ sz : Sr,
        ev z - cHom (evalPt p x₀ y_t hx₀ hyt_fq z) = u * sz := fun z => by
      have hsame_lp : ∀ f : LPoly Fq,
          evalPt p x₀ y_t hx₀ hyt_fq (algebraMap (LPoly Fq) (CurveAlg p β c) f) =
          evalPt p x₀ y₀ hx₀ hy₀ (algebraMap (LPoly Fq) (CurveAlg p β c) f) := fun f => by
        simp [evalPt, AdjoinRoot.lift_of]
      have hy_pow : ∀ n : ℕ, ∃ sn : Sr, (yt t) ^ n - cHom (y_t ^ n) = u * sn := fun n => by
        induction n with
        | zero => exact ⟨0, by simp⟩
        | succ n ihn =>
          rcases ihn with ⟨sn, hsn⟩
          rcases hyt_mod t with ⟨st, hst⟩
          refine ⟨sn * yt t + cHom (y_t ^ n) * st, ?_⟩
          rw [pow_succ, pow_succ, map_mul]
          linear_combination hsn * yt t + cHom (y_t ^ n) * hst
      rw [← (curveBasis p β c).sum_repr z]
      have hsum_mod : ∀ s : Finset (Fin p), ∃ ss : Sr,
          ev (∑ e ∈ s, (coeffLP p z e) • curveBasis p β c e) -
          cHom (evalPt p x₀ y_t hx₀ hyt_fq (∑ e ∈ s, (coeffLP p z e) • curveBasis p β c e)) =
          u * ss := fun s => by
        refine 𝕯                   s ⟨0, by simp⟩ fun e s' hes ih => ?_
        rcases ih with ⟨ss, hss⟩
        rcases hlpSr_mod (coeffLP p z e) with ⟨sl, hsl⟩
        rcases hy_pow e.val with ⟨sy, hsy⟩
        rw [← hsame_lp] at hsl
        have hey : evalPt p x₀ y_t hx₀ hyt_fq (yGen p β c) = y_t := by unfold evalPt yGen; exact AdjoinRoot.lift_root _
        set a0 : Fq := evalPt p x₀ y_t hx₀ hyt_fq (algebraMap _ _ (coeffLP p z e))
        have hL : ev (∑ x ∈ insert e s', (coeffLP p z x) • curveBasis p β c x) =
            lpSr (coeffLP p z e) * (yt t) ^ e.val +
              ev (∑ x ∈ s', (coeffLP p z x) • curveBasis p β c x) := by
          rw [𝓢                 hes, map_add, 𝒳               , curveBasis_apply, map_mul,
            hev_of, map_pow, hev_y]
        have hR : cHom (evalPt p x₀ y_t hx₀ hyt_fq
            (∑ x ∈ insert e s', (coeffLP p z x) • curveBasis p β c x)) =
            cHom a0 * cHom (y_t ^ e.val) +
              cHom (evalPt p x₀ y_t hx₀ hyt_fq
                (∑ x ∈ s', (coeffLP p z x) • curveBasis p β c x)) := by
          rw [𝓢                 hes, map_add, map_add, 𝒳               , curveBasis_apply,
            map_mul (evalPt p x₀ y_t hx₀ hyt_fq), map_mul cHom,
            map_pow (evalPt p x₀ y_t hx₀ hyt_fq), hey]
        rw [hL, hR]
        exact ⟨sl * (yt t) ^ e.val + cHom a0 * sy + ss,
          by linear_combination hsl * (yt t) ^ e.val + cHom a0 * hsy + hss⟩
      exact hsum_mod 𝒪          
    have hev_r : ∀ z : CurveAlg p β c,
        ev (z ^ r) = cHom (evalPt p x₀ y_t hx₀ hyt_fq z ^ r) := fun z => by
      rcases hev_mod z with ⟨sz, hsz⟩
      have h1 : ev z = cHom (evalPt p x₀ y_t hx₀ hyt_fq z) + u * sz := eq_add_of_sub_eq' hsz
      rw [map_pow, h1, add_pow_char_pow p k, mul_pow, hu_pow, zero_mul, add_zero, map_pow]
    have hev_q : ∀ z : CurveAlg p β c,
        ev (z ^ q) = cHom (evalPt p x₀ y_t hx₀ hyt_fq z) := fun z => by
      have hqq : z ^ q = (z ^ r) ^ r := by dsimp [q]; rw [pow_mul]
      rw [hqq, map_pow, hev_r z, ← map_pow, ← pow_mul]
      have hcq : r * r = 𝓏            Fq := by
        rw [hcard]; dsimp [r]; rw [← pow_add, ← two_mul]
      rw [hcq, FiniteField.pow_card]
    refine ⟨ev, hev_of, hev_y, ?_⟩
    dsimp [Θ]
    rw [map_sum]
    have hsum : ∑ d ∈ degSet p M₂, ev (w d ^ r * phiDeg p β c d ^ q) =
        cHom (evalPt p x₀ y_t hx₀ hyt_fq (∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d)) := by
      rw [map_sum, map_sum]
      refine 𝒢                rfl fun d _ => ?_
      rw [map_mul, hev_r (w d), hev_q (phiDeg p β c d), ← map_mul cHom, map_mul (evalPt p x₀ y_t hx₀ hyt_fq), map_pow (evalPt p x₀ y_t hx₀ hyt_fq)]
    rw [hsum, hrel, map_zero, map_zero]
  let Q : Sr[X] := ∑ e : Fin p,
    C (mk (mulMat p β c Θ e j) * (↑uX : Sr) ^ shiftOf e) * X ^ e.val
  have hQ_deg : Q.degree < (p : WithBot ℕ) := by
    refine (ě                        𝒪           _).trans_lt
      ((𝕽                 (WithBot.bot_lt_coe p)).mpr fun e _ =>
        (𝓚                                _ _).trans_lt (WithBot.coe_lt_coe.mpr e.isLt))
  have hQ_eval : ∀ t : Fin p, Q.eval (yt t) = 0 := fun t => by
    rcases hyt_Theta t with ⟨ev, hev_of, hev_y, hev_Θ⟩
    have h0 : ev (Θ * aplusVec p β c j) = 0 := by rw [map_mul, hev_Θ, zero_mul]
    rw [mulMat_spec p hΘA j, map_sum] at h0
    simp only [Q, Ę                        , 𝕗                  , 𝕤                ,
      𝔥                  , 𝕣                ]
    rw [← h0]
    refine 𝒢                rfl fun e _ => ?_
    unfold aplusVec phi
    rw [map_mul, map_mul, hev_of, hlpSr_poly, map_pow, hev_y, hev_of, ← mul_assoc]
    congr 2
    by_cases he0 : e.val = 0
    · have hs : shiftOf e = 0 := if_pos he0
      rw [hs]; simp [LaurentPolynomial.T_zero]
    · have hs : shiftOf e = 1 := if_neg he0
      rw [hs]; simp [hlpSr_T1, huX]
  have hQ_unit : ∀ t₁ t₂ : Fin p, t₁ ≠ t₂ → IsUnit (yt t₁ - yt t₂) := fun t₁ t₂ hne => by
    rcases hyt_mod t₁ with ⟨s₁, hs₁⟩
    rcases hyt_mod t₂ with ⟨s₂, hs₂⟩
    have hdiff : yt t₁ - yt t₂ =
        cHom ((t₁.val : Fq) - (t₂.val : Fq)) + u * (s₁ - s₂) := by
      have h1 : cHom (y₀ + (t₁.val : Fq)) - cHom (y₀ + (t₂.val : Fq)) =
          cHom ((t₁.val : Fq) - (t₂.val : Fq)) := by
        rw [← map_sub]; congr 1; ring
      linear_combination hs₁ - hs₂ + h1
    rw [hdiff]
    have hnz_fq : (t₁.val : Fq) - (t₂.val : Fq) ≠ 0 := by
      intro hsub
      have heq := sub_eq_zero.mp hsub
      have h1 : (t₁.val : ZMod p) = (t₂.val : ZMod p) := by
        have hinj := RingHom.injective (𝒥            (dvd_refl p) Fq)
        apply hinj; simpa using heq
      have h2 : t₁.val = t₂.val := by
        have := congrArg ZMod.val h1
        rwa [𝓼                      t₁.isLt, 𝓼                      t₂.isLt] at this
      exact hne (Fin.ext h2)
    have hcu : IsUnit (cHom ((t₁.val : Fq) - (t₂.val : Fq))) :=
      (IsUnit.mk0 _ hnz_fq).map cHom
    rcases hcu with ⟨uc, huc⟩
    rcases hu_nil with ⟨m, hm⟩
    have hnil2 : IsNilpotent (u * (s₁ - s₂) * (↑uc⁻¹ : Sr)) := ⟨m, by rw [mul_pow, mul_pow, hm, zero_mul, zero_mul]⟩
    have hrew : (↑uc : Sr) + u * (s₁ - s₂) = (1 + u * (s₁ - s₂) * (↑uc⁻¹ : Sr)) * (↑uc : Sr) := by
      rw [add_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]
    rw [← huc, hrew]; exact hnil2.isUnit_one_add.mul uc.isUnit
  have hQ0 : Q = 0 := poly_eq_zero_of_unit_diff_roots p Q yt hQ_deg hQ_eval hQ_unit
  have hci : Q.coeff i.val = 0 := by rw [hQ0, ğ                    ]
  simp only [Q, Ė                         , ġ                     , Ġ                     ,
    mul_ite, mul_one, mul_zero] at hci
  rw [𝓃                    i (fun e _ hei => if_neg (Fin.val_injective.ne hei.symm))
    (fun h => absurd (𝒦               i) h), if_pos rfl] at hci
  have hmat_zero : mk (mulMat p β c Θ i j) = 0 := by
    have hu_pow_inv : ((↑uX : Sr) ^ shiftOf i) * ((↑uX⁻¹ : Sr) ^ shiftOf i) = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have := congrArg (· * ((↑uX⁻¹ : Sr) ^ shiftOf i)) hci
    simp only [mul_assoc, hu_pow_inv, mul_one, zero_mul] at this
    exact this
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmat_zero)

private lemma artin_schreier_kloosterman_upper [Fintype Fq] [CharP Fq p] (β c : Fq) {k : ℕ} (hk : 2 ≤ k) (hp3 : 3 ≤ p)
    (hcard : 𝓏            Fq = p ^ (2 * k)) :
    open scoped Classical in
    p * (𝒪.filter           (fun x₀ : Fq =>
      x₀ ≠ 0 ∧ ∃ y₀ : Fq, y₀ ^ p - y₀ = x₀ + β + c * x₀⁻¹)).card ≤
      p ^ (2 * k) + (3 * p + 1) * p ^ k := by
  classical
  rcases exists_bombieri_theta p β c hk hp3 hcard with ⟨w, _, hrel, hΘV, hΘnz⟩
  set r := p ^ k
  set q := r * r
  set M₁ := r - 1
  set M₂ := r + 3 * p
  set Θ := ∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d ^ q
  set P := (mulMat p β c Θ).det
  have hP_nz : P ≠ 0 := mulMat_det_ne_zero p hΘV.1 hΘnz
  have hP_deg : P.natDegree ≤ r * M₁ + q * M₂ := mulMat_det_natDegree_le p hΘV
  set S₀ := 𝒪.filter           (fun x₀ : Fq =>
    x₀ ≠ 0 ∧ ∃ y₀ : Fq, y₀ ^ p - y₀ = x₀ + β + c * x₀⁻¹)
  have hdvd_pt : ∀ x₀ ∈ S₀, (X - C x₀) ^ (p * r) ∣ P := fun x₀ hx₀ => by
    rcases (𝒜.mp                 hx₀).2 with ⟨hxnz, y₀, hy₀⟩
    dsimp [P]
    rw [Matrix.det_apply]
    refine ś              fun σ _ => ?_
    have hprod_dvd : (∏ _j : Fin p, (X - C x₀) ^ r) ∣
        ∏ j : Fin p, mulMat p β c Θ (σ j) j :=
      œ                           _ _ fun j _ =>
        mulMat_dvd_at_point p hcard hΘV.1 hrel hxnz hy₀ (σ j) j
    have hpow_eq : (∏ _j : Fin p, (X - C x₀) ^ r) = (X - C x₀) ^ (p * r) := by
      rw [ŕ                , 𝓊               , 𝕼               , ← pow_mul, mul_comm]
    rw [hpow_eq] at hprod_dvd
    rcases 𝖃                   (Equiv.Perm.sign σ) with hs | hs
    · simpa [hs] using hprod_dvd
    · simpa [hs] using hprod_dvd.neg_right
  have hdvd_prod : (∏ x₀ ∈ S₀, (X - C x₀) ^ (p * r)) ∣ P := by
    refine Ŕ                          (fun x₁ _ x₂ _ hne => ?_) hdvd_pt
    exact (ĕ                                          (IsUnit.mk0 _ (sub_ne_zero.mpr hne))).pow
  have hdeg_prod : (∏ x₀ ∈ S₀, (X - C x₀) ^ (p * r)).natDegree = S₀.card * (p * r) := by
    rw [𝔈                         _ _ fun x₀ _ =>
      pow_ne_zero _ (ĥ                          x₀)]
    simp [𝓜                       ]
  have hle := hdeg_prod ▸ 𝓻                              hdvd_prod hP_nz
  have hr_pos : 0 < r := 𝓲           hp.out.pos
  have hmul_le : r * (p * S₀.card) ≤ r * (M₁ + r * M₂) := by
    have h1 : r * (p * S₀.card) = S₀.card * (p * r) := by ring
    have h2 : r * M₁ + q * M₂ = r * (M₁ + r * M₂) := by dsimp [q]; ring
    omega
  have hdiv : p * S₀.card ≤ M₁ + r * M₂ := 𝕛                         hmul_le hr_pos
  have hrhs : M₁ + r * M₂ ≤ p ^ (2 * k) + (3 * p + 1) * p ^ k := by
    have hqq : r * r = p ^ (2 * k) := by dsimp [r]; rw [← pow_add, ← two_mul]
    have h1 : r * M₂ = p ^ (2 * k) + 3 * p * r := by rw [← hqq]; dsimp [M₂]; ring
    have h2 : M₁ ≤ r := 𝔧          r 1
    have h3 : (3 * p + 1) * p ^ k = 3 * p * r + r := by dsimp [r]; ring
    omega
  exact hdiv.trans hrhs

end BombieriCurve

/-! Trace-exponential Kloosterman sums over `GaloisField p n` and Davenport-Hasse identity -/

private noncomputable def extKloosterman (p : ℕ) [Fact p.Prime] (n : ℕ) (c : ZMod p) : ℂ :=
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ∑ᶠ u : (GaloisField p n)ˣ,
    exponential p (𝓒             (ZMod p) (GaloisField p n)
      ((u : GaloisField p n) + algebraMap (ZMod p) (GaloisField p n) c *
        (u⁻¹ : (GaloisField p n)ˣ)))

private lemma norm_extKloosterman_even_le (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (c : ZMod p) {k : ℕ} (hk : 2 ≤ k) :
    ‖extKloosterman p (2 * k) c‖ ≤ 4 * (p : ℝ) ^ 2 * ((p : ℝ) ^ k) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  classical
  let Fq := GaloisField p (2 * k)
  have h2k : 2 * k ≠ 0 := by omega
  have : Finite Fq := Module.finite_of_finite (ZMod p)
  let : Fintype Fq := 𝕻                Fq
  have hcard : 𝓏            Fq = p ^ (2 * k) := by
    exact (𝔞                        (α := Fq)).symm.trans (GaloisField.card p (2 * k) h2k)
  have : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  let tr : Fq →ₗ[ZMod p] ZMod p := 𝓒             (ZMod p) Fq
  have htr_surj : ĵ                   tr := ł                        (ZMod p) Fq
  rcases htr_surj 1 with ⟨γ, hγ⟩
  have htr_frob : ∀ y : Fq, tr (y ^ p - y) = 0 := fun y => by
    rw [map_sub, sub_eq_zero]
    apply (algebraMap (ZMod p) Fq).injective
    have htp : ∀ z : Fq, algebraMap (ZMod p) Fq (tr z) = ∑ i ∈ 𝒰            (2 * k), z ^ (p ^ i) := fun z => by
      have h1 := FiniteField.algebraMap_trace_eq_sum_pow (L := Fq) (K := ZMod p) z
      have hfr : Module.finrank (ZMod p) Fq = 2 * k := GaloisField.finrank p h2k
      rwa [hfr, 𝔲            ] at h1
    rw [htp (y ^ p), htp y]
    have hm_eq : 2 * k = (2 * k - 1) + 1 := by omega
    have hshift : ∑ i ∈ 𝒰            (2 * k), (y ^ p) ^ (p ^ i) =
        ∑ i ∈ 𝒰            (2 * k), y ^ (p ^ (i + 1)) :=
      𝒢                rfl fun i _ => by rw [← pow_mul, ← pow_succ']
    have hrng : 𝒰            (2 * k) = 𝒰            ((2 * k - 1) + 1) :=
      congrArg 𝒰            hm_eq
    rw [hshift, hrng]
    conv_rhs => rw [𝕝                      (fun i => y ^ (p ^ i)), pow_zero, pow_one]
    conv_lhs => rw [𝓙                    ]
    have hypm : y ^ (p ^ ((2 * k - 1) + 1)) = y := by
      rw [← hm_eq, ← hcard]; exact FiniteField.pow_card y
    rw [hypm]
  let asMap : Fq →ₗ[ZMod p] Fq :=
    { toFun := fun y => y ^ p - y
      map_add' := fun x y => by rw [add_pow_char]; ring
      map_smul' := fun s x => by
        simp only [𝒳               , RingHom.id_apply, mul_pow, ← map_pow, 𝔘            ]
        ring }
  have hker_card : 𝓐        (LinearMap.ker asMap) = p := by
    have hker_eq : (LinearMap.ker asMap : Set Fq) =
        𝖎         (algebraMap (ZMod p) Fq) := by
      ext y
      simp only [SetLike.mem_coe, LinearMap.mem_ker, asMap, LinearMap.coe_mk, AddHom.coe_mk,
        Set.mem_range]
      constructor
      · intro hy
        have hroot : y ∈ (X ^ p - X : Fq[X]).roots := by
          rw [𝓽                    (by
            have h1 : (X ^ p - X : Fq[X]).natDegree = p := by
              rw [natDegree_sub_eq_left_of_natDegree_lt]
              · exact natDegree_X_pow p
              · rw [natDegree_X_pow, natDegree_X]; have := hp.out.two_le; omega
            intro h0; rw [h0, natDegree_zero] at h1; exact hp.out.ne_zero h1.symm)]
          simp [𝔎                , hy]
        let S : Finset Fq := 𝒪.image           (algebraMap (ZMod p) Fq)
        have hScard : S.card = p := by
          rw [𝓧                              _ (algebraMap (ZMod p) Fq).injective,
            𝓊               , 𝔑        ]
        have hSsub : S.val ≤ (X ^ p - X : Fq[X]).roots := by
          rw [į                      S.nodup]
          intro z hz
          rcases 𝓦.mp                hz with ⟨s, _, rfl⟩
          rw [𝓽                    (by
            intro h0
            have := congrArg 𝔡                    h0
            rw [natDegree_sub_eq_left_of_natDegree_lt (by
              rw [natDegree_X_pow, natDegree_X]; have := hp.out.two_le; omega),
              natDegree_X_pow, natDegree_zero] at this
            exact hp.out.ne_zero this)]
          simp [𝔎                , ← map_pow, 𝔘            ]
        have hdeg : (X ^ p - X : Fq[X]).roots.card ≤ p := by
          refine (Ģ                      _).trans ?_
          rw [natDegree_sub_eq_left_of_natDegree_lt (by
            rw [natDegree_X_pow, natDegree_X]; have := hp.out.two_le; omega), natDegree_X_pow]
        have heq_m : S.val = (X ^ p - X : Fq[X]).roots :=
          İ                            hSsub (by simpa [hScard] using hdeg)
        have hyS : y ∈ S := by change y ∈ S.val; rwa [heq_m]
        rcases 𝓦.mp                hyS with ⟨s, _, rfl⟩
        exact ⟨s, rfl⟩
      · rintro ⟨s, rfl⟩
        rw [← map_pow, 𝔘            , sub_self]
    calc 𝓐        (LinearMap.ker asMap)
        = 𝓐        (𝖎         (algebraMap (ZMod p) Fq)) := by rw [← hker_eq]; rfl
      _ = 𝓐        (ZMod p) := Nat.card_range_of_injective (algebraMap (ZMod p) Fq).injective
      _ = p := 𝔲             p
  have hhilb90 : ∀ z : Fq, (∃ y : Fq, y ^ p - y = z) ↔ tr z = 0 := by
    have hle : LinearMap.range asMap ≤ LinearMap.ker tr := by
      rintro _ ⟨y, rfl⟩; exact htr_frob y
    have hcard_range : 𝓐        (LinearMap.range asMap) * p = p ^ (2 * k) := by
      calc 𝓐        (LinearMap.range asMap) * p
          = 𝓐        (LinearMap.ker asMap) * 𝓐        (Fq ⧸ LinearMap.ker asMap) := by
            rw [mul_comm, hker_card, 𝕖              asMap.quotKerEquivRange.toEquiv]
        _ = 𝓐        Fq := (Submodule.card_eq_card_quotient_mul_card (LinearMap.ker asMap)).symm
        _ = p ^ (2 * k) := by rw [𝔞                       , hcard]
    have hcard_ker : p * 𝓐        (LinearMap.ker tr) = p ^ (2 * k) := by
      have hrng : LinearMap.range tr = ⊤ := LinearMap.range_eq_top.mpr htr_surj
      have hrc : 𝓐        (LinearMap.range tr) = p := by
        rw [hrng]
        exact (𝕖              (Submodule.topEquiv (R := ZMod p) (M := ZMod p)).toEquiv).trans
          (𝔲             p)
      calc p * 𝓐        (LinearMap.ker tr)
          = 𝓐        (LinearMap.range tr) * 𝓐        (LinearMap.ker tr) := by rw [hrc]
        _ = 𝓐        (LinearMap.ker tr) * 𝓐        (Fq ⧸ LinearMap.ker tr) := by
            rw [mul_comm, 𝕖              tr.quotKerEquivRange.toEquiv]
        _ = 𝓐        Fq := (Submodule.card_eq_card_quotient_mul_card _).symm
        _ = p ^ (2 * k) := by rw [𝔞                       , hcard]
    have heq_card : 𝓐        (LinearMap.range asMap) = 𝓐        (LinearMap.ker tr) :=
      Nat.eq_of_mul_eq_mul_left hp.out.pos (by linarith)
    have heq_sub : LinearMap.range asMap = LinearMap.ker tr :=
      Submodule.eq_of_le_of_finrank_eq hle (by
        have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := LinearMap.range asMap)
        have h2 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker tr)
        rw [𝔲            ] at h1 h2
        exact Nat.pow_right_injective hp.out.two_le (h1.symm.trans (heq_card.trans h2)))
    intro z
    change z ∈ LinearMap.range asMap ↔ z ∈ LinearMap.ker tr
    rw [heq_sub]
  let cFq : Fq := algebraMap (ZMod p) Fq c
  let fiber : ZMod p → Finset Fq := fun t =>
    𝒪.filter           (fun x : Fq => x ≠ 0 ∧ tr (x + cFq * x⁻¹) = t)
  have hfiber_upper : ∀ t : ZMod p,
      ((fiber t).card : ℝ) ≤ (p : ℝ) ^ (2 * k - 1) + 4 * (p : ℝ) ^ k := fun t => by
    let β : Fq := -(t • γ)
    have hfeq : fiber t = 𝒪.filter           (fun x : Fq =>
        x ≠ 0 ∧ ∃ y : Fq, y ^ p - y = x + β + cFq * x⁻¹) := by
      ext x
      simp only [fiber, 𝒜                , 𝒦              , true_and]
      refine and_congr_right fun _ => ?_
      rw [hhilb90]
      have : x + β + cFq * x⁻¹ = (x + cFq * x⁻¹) - t • γ := by dsimp [β]; ring
      rw [this, map_sub, map_smul, hγ, smul_eq_mul, mul_one, sub_eq_zero]
    have hup := artin_schreier_kloosterman_upper p β cFq hk hp3 hcard
    rw [← hfeq] at hup
    have hupR : (p : ℝ) * ((fiber t).card : ℝ) ≤
        (p : ℝ) ^ (2 * k) + (3 * (p : ℝ) + 1) * (p : ℝ) ^ k := by exact_mod_cast hup
    have hpow_split : (p : ℝ) ^ (2 * k) = (p : ℝ) * (p : ℝ) ^ (2 * k - 1) := by
      rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
    have hp_pos : (0 : ℝ) < (p : ℝ) := 𝒾.mpr            hp.out.pos
    have h4 : 3 * (p : ℝ) + 1 ≤ 4 * (p : ℝ) := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    nlinarith [pow_pos hp_pos k]
  have hfiber_sum : ∑ t : ZMod p, (fiber t).card = p ^ (2 * k) - 1 := by
    have hpart : (∑ t : ZMod p, (fiber t).card) =
        (𝒪.filter           (fun x : Fq => x ≠ 0)).card := by
      rw [← 𝕱                  ]
      · congr 1; ext x; simp [fiber]
      · intro t₁ _ t₂ _ hne
        change Disjoint _ _; rw [𝔂                   ]
        intro x hx₁ hx₂
        exact hne ((𝒜.mp                 hx₁).2.2.symm.trans (𝒜.mp                 hx₂).2.2)
    rw [hpart]
    have : (𝒪.filter           (fun x : Fq => x ≠ 0)) = 𝒪.erase           (0 : Fq) := by
      ext x; simp
    rw [this, 𝕕                        (𝒦               0), 𝓊               , hcard]
  have hfiber_diff : ∀ t : ZMod p,
      |((fiber t).card : ℝ) - (p : ℝ) ^ (2 * k - 1)| ≤ 4 * (p : ℝ) * (p : ℝ) ^ k := fun t => by
    have hp_pos : (0 : ℝ) < (p : ℝ) := 𝒾.mpr            hp.out.pos
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hrest : ∑ s ∈ 𝒪.erase           t,
          (((fiber s).card : ℝ) - (p : ℝ) ^ (2 * k - 1)) ≤
          ((p - 1 : ℕ) : ℝ) * (4 * (p : ℝ) ^ k) := by
        have hcard_er : (𝒪.erase           t : Finset (ZMod p)).card = p - 1 := by
          rw [𝕕                        (𝒦               t), 𝓊               , 𝔑        ]
        calc ∑ s ∈ 𝒪.erase           t, (((fiber s).card : ℝ) - (p : ℝ) ^ (2 * k - 1))
            ≤ ∑ _s ∈ 𝒪.erase           t, (4 * (p : ℝ) ^ k) :=
              𝓇                 fun s _ => by linarith [hfiber_upper s]
          _ = ((p - 1 : ℕ) : ℝ) * (4 * (p : ℝ) ^ k) := by simp [hcard_er]
      have htot : ∑ s : ZMod p, (((fiber s).card : ℝ) - (p : ℝ) ^ (2 * k - 1)) = -1 := by
        rw [𝕜                     , 𝓎               , 𝓊               , 𝔑        , nsmul_eq_mul]
        have hsumR : ∑ s : ZMod p, ((fiber s).card : ℝ) = (p : ℝ) ^ (2 * k) - 1 := by
          have h1 : 1 ≤ p ^ (2 * k) := Nat.one_le_pow _ _ hp.out.pos
          have := congrArg (Ī        : ℕ → ℝ) hfiber_sum
          rwa [𝕫            h1, 𝔒           , 𝔩           , 𝖞           ] at this
        have hpow : (p : ℝ) * (p : ℝ) ^ (2 * k - 1) = (p : ℝ) ^ (2 * k) := by
          rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
        rw [hsumR, hpow]; ring
      rw [← 𝔫                    _ _ (𝒦               t)] at htot
      have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [𝕫            hp.out.pos, 𝔩           ]
      rw [hpm1] at hrest
      have h1le : (1 : ℝ) ≤ 4 * (p : ℝ) ^ k := by
        have : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by linarith)
        linarith
      nlinarith
    · have := hfiber_upper t
      nlinarith
  have hext_eq : extKloosterman p (2 * k) c =
      ∑ t : ZMod p, ((((fiber t).card : ℝ) - (p : ℝ) ^ (2 * k - 1)) : ℂ) *
        exponential p t := by
    have hzero : ∑ t : ZMod p, ((p : ℝ) ^ (2 * k - 1) : ℂ) * exponential p t = 0 := by
      rw [← 𝒲             ]
      have hs := sum_exponential p (1 : ZMod p)
      simp only [one_mul, one_ne_zero, if_false] at hs
      rw [hs, mul_zero]
    simp_rw [sub_mul]
    rw [𝕜                     , hzero, sub_zero]
    unfold extKloosterman
    rw [finsum_eq_sum_of_fintype]
    have hunit_sum : (∑ u : Fqˣ, exponential p (tr ((u : Fq) + cFq * (u⁻¹ : Fqˣ)))) =
        ∑ x ∈ 𝒪.filter           (fun x : Fq => x ≠ 0),
          exponential p (tr (x + cFq * x⁻¹)) := by
      refine 𝓘              (fun (u : Fqˣ) _ => (u : Fq))
        (fun u _ => 𝒜.mpr                 ⟨𝒦               _, u.ne_zero⟩)
        (fun u₁ _ u₂ _ h => Units.ext h)
        (fun x hx => ⟨Units.mk0 x (𝒜.mp                 hx).2, 𝒦               _, rfl⟩)
        (fun u _ => by simp)
    rw [hunit_sum]
    have hpart : 𝒪.filter           (fun x : Fq => x ≠ 0) =
        𝒪.biUnion           fiber := by
      ext x; simp [fiber]
    rw [hpart, 𝕵                 ]
    · refine 𝒢                rfl fun t _ => ?_
      have : ∑ x ∈ fiber t, exponential p (tr (x + cFq * x⁻¹)) =
          ∑ _x ∈ fiber t, exponential p t :=
        𝒢                rfl fun x hx => by rw [(𝒜.mp                 hx).2.2]
      rw [this, 𝓎               , nsmul_eq_mul]; simp
    · intro t₁ _ t₂ _ hne
      change Disjoint _ _; rw [𝔂                   ]
      intro x hx₁ hx₂
      exact hne ((𝒜.mp                 hx₁).2.2.symm.trans (𝒜.mp                 hx₂).2.2)
  rw [hext_eq]
  calc ‖∑ t : ZMod p, ((((fiber t).card : ℝ) - (p : ℝ) ^ (2 * k - 1)) : ℂ) * exponential p t‖
      ≤ ∑ t : ZMod p,
          ‖((((fiber t).card : ℝ) - (p : ℝ) ^ (2 * k - 1)) : ℂ) * exponential p t‖ :=
        norm_sum_le _ _
    _ = ∑ t : ZMod p, |((fiber t).card : ℝ) - (p : ℝ) ^ (2 * k - 1)| := by
        refine 𝒢                rfl fun t _ => by
          rw [norm_mul, norm_exponential, mul_one]
          simpa only [Ļ                 , Ľ                     , ļ                 ,
            Real.norm_eq_abs] using
            𝕷                 (((fiber t).card : ℝ) - (p : ℝ) ^ (2 * k - 1))
    _ ≤ ∑ _t : ZMod p, (4 * (p : ℝ) * (p : ℝ) ^ k) :=
        𝓇                 fun t _ => hfiber_diff t
    _ = 4 * (p : ℝ) ^ 2 * (p : ℝ) ^ k := by
        rw [𝓎               , 𝓊               , 𝔑        , nsmul_eq_mul]; ring

/-! Davenport-Hasse trace formula via Newton's identity on monic polynomials over `ZMod p` -/

private noncomputable def polyChar (p : ℕ) [Fact p.Prime] (c : ZMod p) (f : (ZMod p)[X]) : ℂ :=
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  if f.natDegree = 0 then 1
  else exponential p (-f.coeff (f.natDegree - 1) - c * f.coeff 1 * (f.coeff 0)⁻¹)

private lemma polyChar_mul (p : ℕ) [hp : Fact p.Prime] (c : ZMod p) {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) :
    polyChar p c (f * g) = polyChar p c f * polyChar p c g := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  by_cases hfd : f.natDegree = 0
  · have hf1 : f = 1 := 𝓋                                         hf hfd
    simp [hf1, polyChar]
  · by_cases hgd : g.natDegree = 0
    · have hg1 : g = 1 := 𝓋                                         hg hgd
      simp [hg1, polyChar]
    · have hfgd : (f * g).natDegree = f.natDegree + g.natDegree :=
        hf.natDegree_mul hg
      have hfg_pos : (f * g).natDegree ≠ 0 := by omega
      unfold polyChar
      rw [if_neg hfg_pos, if_neg hfd, if_neg hgd, ← exponential_add]
      congr 1
      have htop : (f * g).coeff (f.natDegree + g.natDegree - 1) =
          f.coeff (f.natDegree - 1) + g.coeff (g.natDegree - 1) := by
        rw [𝕔                   , 𝔓                                            
          (fun i j => f.coeff i * g.coeff j)]
        set d₁ := f.natDegree
        set d₂ := g.natDegree
        have hsub : ({d₁ - 1, d₁} : Finset ℕ) ⊆ 𝒰            (d₁ + d₂ - 1 + 1) := by
          intro i hi; simp only [𝓫                , 𝓣                   ] at hi
          rw [𝓔               ]; omega
        rw [← 𝔴                 hsub]
        · rw [𝕃               (by omega)]
          have hs1 : d₁ + d₂ - 1 - (d₁ - 1) = d₂ := by omega
          have hs2 : d₁ + d₂ - 1 - d₁ = d₂ - 1 := by omega
          rw [hs1, hs2, show f.coeff d₁ = 1 from hf.leadingCoeff,
            show g.coeff d₂ = 1 from hg.leadingCoeff]; ring
        · intro i hi hnot
          rw [𝓔               ] at hi
          simp only [𝓫                , 𝓣                   , not_or] at hnot
          by_cases h1 : d₁ < i
          · rw [𝓍                                        h1, zero_mul]
          · rw [𝓍                                        (show d₂ < d₁ + d₂ - 1 - i by omega),
              mul_zero]
      have hc0 : (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := 𝓯                         f g
      have hc1 : (f * g).coeff 1 = f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1 := by
        rw [𝕔                   , 𝔓                                             (fun i j => f.coeff i * g.coeff j), 𝓙                    , ŉ                   ]; ring
      have hfg0 : f.coeff 0 * g.coeff 0 ≠ 0 := mul_ne_zero hf0 hg0
      rw [hfgd, htop, hc0, hc1]
      have h1 : (f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1) * (f.coeff 0 * g.coeff 0)⁻¹ =
          f.coeff 1 * (f.coeff 0)⁻¹ + g.coeff 1 * (g.coeff 0)⁻¹ := by
        apply mul_right_cancel₀ hfg0
        rw [mul_assoc, inv_mul_cancel₀ hfg0, mul_one, add_mul]
        have ha1 : f.coeff 1 * (f.coeff 0)⁻¹ * (f.coeff 0 * g.coeff 0) =
            (f.coeff 1 * ((f.coeff 0)⁻¹ * f.coeff 0)) * g.coeff 0 := by ring
        have ha2 : g.coeff 1 * (g.coeff 0)⁻¹ * (f.coeff 0 * g.coeff 0) =
            f.coeff 0 * (g.coeff 1 * ((g.coeff 0)⁻¹ * g.coeff 0)) := by ring
        rw [ha1, ha2, inv_mul_cancel₀ hf0, inv_mul_cancel₀ hg0]; ring
      calc -(f.coeff (f.natDegree - 1) + g.coeff (g.natDegree - 1)) -
            c * (f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1) * (f.coeff 0 * g.coeff 0)⁻¹
          = -(f.coeff (f.natDegree - 1) + g.coeff (g.natDegree - 1)) -
            c * ((f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1) * (f.coeff 0 * g.coeff 0)⁻¹) := by ring
        _ = _ := by rw [h1]; ring

private noncomputable def monicGood (p : ℕ) [Fact p.Prime] (d : ℕ) : Finset (ZMod p)[X] :=
  open scoped Classical in
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  if hd : d = 0 then {1}
  else ((𝒪           : Finset (Fin d → ZMod p)).filter
    (fun a => a ⟨0, 𝒹                  hd⟩ ≠ 0)).image
    (fun a => X ^ d + ∑ i : Fin d, C (a i) * X ^ i.val)

private lemma mem_monicGood_iff (p : ℕ) [hp : Fact p.Prime] (d : ℕ) (f : (ZMod p)[X]) :
    f ∈ monicGood p d ↔ f.Monic ∧ f.natDegree = d ∧ f.coeff 0 ≠ 0 := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  unfold monicGood
  by_cases hd : d = 0
  · subst hd
    rw [dif_pos rfl, 𝓣                   ]
    constructor
    · rintro rfl; simp [𝕓                   ]
    · rintro ⟨hm, hdeg, _⟩; exact 𝓋                                         hm hdeg
  · rw [dif_neg hd, 𝓦               ]
    have hd_pos : 0 < d := 𝒹                  hd
    have hpoly_prop : ∀ a : Fin d → ZMod p,
        let g : (ZMod p)[X] := X ^ d + ∑ i : Fin d, C (a i) * X ^ i.val
        g.Monic ∧ g.natDegree = d ∧ ∀ i : Fin d, g.coeff i.val = a i := fun a => by
      intro g
      have hdeg_lt : (∑ i : Fin d, C (a i) * X ^ i.val).degree < (X ^ d : (ZMod p)[X]).degree := by
        rw [degree_X_pow]
        refine (degree_sum_le _ _).trans_lt ?_
        exact (𝕽                 (WithBot.bot_lt_coe d)).mpr fun i _ =>
          (𝓚                                _ _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
      have hm : g.Monic := (monic_X_pow d).add_of_left hdeg_lt
      have hnd : g.natDegree = d := by
        have h1 : g.degree = d := by
          dsimp [g]; rw [degree_add_eq_left_of_degree_lt hdeg_lt, degree_X_pow]
        exact 𝓨                                         h1
      refine ⟨hm, hnd, fun i => ?_⟩
      simp only [g, coeff_add, coeff_X_pow, if_neg i.isLt.ne, zero_add, finsetSum_coeff,
        coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [𝓃                    i (fun j _ hji => if_neg (Fin.val_injective.ne hji.symm))
        (fun h => absurd (𝒦               i) h), if_pos rfl]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases hpoly_prop a with ⟨hm, hnd, hco⟩
      refine ⟨hm, hnd, ?_⟩
      have := hco ⟨0, hd_pos⟩
      simpa [this] using (𝒜.mp                 ha).2
    · rintro ⟨hm, hnd, hc0⟩
      refine ⟨fun i => f.coeff i.val, 𝒜.mpr                 ⟨𝒦               _, hc0⟩, ?_⟩
      rcases hpoly_prop (fun i : Fin d => f.coeff i.val) with ⟨hm', hnd', hco⟩
      ext k
      by_cases hk : k < d
      · exact hco ⟨k, hk⟩
      · by_cases hke : k = d
        · subst hke
          have h1 : (X ^ k + ∑ i : Fin k, C (f.coeff i.val) * X ^ i.val).coeff k = 1 := by
            have := hm'.leadingCoeff
            rwa [ē                      , hnd'] at this
          have h2 : f.coeff k = 1 := by rw [← hnd]; exact hm.leadingCoeff
          rw [h1, h2]
        · have hgt : d < k := by omega
          rw [coeff_eq_zero_of_natDegree_lt (hnd'.symm ▸ hgt),
              coeff_eq_zero_of_natDegree_lt (hnd.symm ▸ hgt)]

private noncomputable def lCoeff (p : ℕ) [Fact p.Prime] (c : ZMod p) (d : ℕ) : ℂ :=
  ∑ f ∈ monicGood p d, polyChar p c f

private lemma lCoeff_values (p : ℕ) [hp : Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    lCoeff p c 0 = 1 ∧
    lCoeff p c 1 = ∑ u : (ZMod p)ˣ, exponential p ((u : ZMod p) + c * (u⁻¹ : (ZMod p)ˣ)) ∧
    lCoeff p c 2 = (p : ℂ) ∧
    ∀ d : ℕ, 3 ≤ d → lCoeff p c d = 0 := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [lCoeff, monicGood, polyChar]
  · unfold lCoeff
    refine 𝓘              (fun (f : (ZMod p)[X]) hf =>
        Units.mk0 (-f.coeff 0) (neg_ne_zero.mpr ((mem_monicGood_iff p 1 f).mp hf).2.2))
      (fun _ _ => 𝒦               _)
      (fun f₁ hf₁ f₂ hf₂ heq => by
        rcases (mem_monicGood_iff p 1 f₁).mp hf₁ with ⟨hm₁, hd₁, _⟩
        rcases (mem_monicGood_iff p 1 f₂).mp hf₂ with ⟨hm₂, hd₂, _⟩
        have hc0 : f₁.coeff 0 = f₂.coeff 0 :=
          neg_injective (congrArg Units.val heq)
        ext k
        cases k with
        | zero => exact hc0
        | succ k =>
          cases k with
          | zero =>
            have h1 : f₁.coeff 1 = 1 := by rw [← hd₁]; exact hm₁.leadingCoeff
            have h2 : f₂.coeff 1 = 1 := by rw [← hd₂]; exact hm₂.leadingCoeff
            rw [h1, h2]
          | succ k =>
            rw [coeff_eq_zero_of_natDegree_lt (by omega),
                coeff_eq_zero_of_natDegree_lt (by omega)])
      (fun u _ => ⟨X + C (-(u : ZMod p)), (mem_monicGood_iff p 1 _).mpr ⟨by
          simpa using đ                        (-(u : ZMod p)),
          č                            _, by simp [u.ne_zero]⟩, by
        ext; simp⟩)
      (fun f hf => by
        rcases (mem_monicGood_iff p 1 f).mp hf with ⟨hm, hd, hc0⟩
        have hpc : polyChar p c f = exponential p (-f.coeff 0 - c * f.coeff 1 * (f.coeff 0)⁻¹) := by
          unfold polyChar; rw [if_neg (by omega), hd]
        rw [hpc]
        have hf1 : f.coeff 1 = 1 := by rw [← hd]; exact hm.leadingCoeff
        have hinv : ((Units.mk0 (-f.coeff 0) (neg_ne_zero.mpr hc0))⁻¹ : (ZMod p)ˣ) =
            (-(f.coeff 0)⁻¹ : ZMod p) := by
          have : (-f.coeff 0)⁻¹ = -(f.coeff 0)⁻¹ := inv_neg
          simp [this]
        simp only [hf1, mul_one, Units.val_mk0, hinv]
        congr 1; ring)
  · unfold lCoeff
    let pairs : Finset (ZMod p × (ZMod p)ˣ) := 𝒪          
    have hbij : ∑ f ∈ monicGood p 2, polyChar p c f =
        ∑ q ∈ pairs, exponential p (-q.1 * (1 + c * (q.2⁻¹ : (ZMod p)ˣ))) := by
      refine 𝓘             
        (fun f hf => (f.coeff 1, Units.mk0 (f.coeff 0) ((mem_monicGood_iff p 2 f).mp hf).2.2))
        (fun _ _ => 𝒦               _)
        (fun f₁ hf₁ f₂ hf₂ heq => by
          rcases (mem_monicGood_iff p 2 f₁).mp hf₁ with ⟨hm₁, hd₁, _⟩
          rcases (mem_monicGood_iff p 2 f₂).mp hf₂ with ⟨hm₂, hd₂, _⟩
          have hc1 : f₁.coeff 1 = f₂.coeff 1 := congrArg Prod.fst heq
          have hc0 : f₁.coeff 0 = f₂.coeff 0 := congrArg (Units.val ∘ Prod.snd) heq
          ext k
          match k with
          | 0 => exact hc0
          | 1 => exact hc1
          | 2 =>
            have h1 : f₁.coeff 2 = 1 := by rw [← hd₁]; exact hm₁.leadingCoeff
            have h2 : f₂.coeff 2 = 1 := by rw [← hd₂]; exact hm₂.leadingCoeff
            rw [h1, h2]
          | k + 3 =>
            rw [coeff_eq_zero_of_natDegree_lt (by omega),
                coeff_eq_zero_of_natDegree_lt (by omega)])
        (fun q _ => by
          let f : (ZMod p)[X] := X ^ 2 + C q.1 * X + C (q.2 : ZMod p)
          have hdeg_lt : (C q.1 * X + C (q.2 : ZMod p)).degree < (X ^ 2 : (ZMod p)[X]).degree := by
            rw [degree_X_pow]
            refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
            · exact (Ğ                            q.1).trans_lt (by norm_num)
            · exact degree_C_le.trans_lt (by norm_num)
          have hfa : f = X ^ 2 + (C q.1 * X + C (q.2 : ZMod p)) := by dsimp [f]; ring
          have hm : f.Monic := hfa ▸ (monic_X_pow 2).add_of_left hdeg_lt
          have hd : f.natDegree = 2 := 𝓨                                        
            (by rw [hfa, degree_add_eq_left_of_degree_lt hdeg_lt, degree_X_pow])
          have hc0 : f.coeff 0 = (q.2 : ZMod p) := by simp [f]
          have hc1 : f.coeff 1 = q.1 := by simp [f]
          refine ⟨f, (mem_monicGood_iff p 2 f).mpr ⟨hm, hd, hc0 ▸ q.2.ne_zero⟩, ?_⟩
          ext <;> simp [hc0, hc1])
        (fun f hf => by
          rcases (mem_monicGood_iff p 2 f).mp hf with ⟨_, hd, _⟩
          have hpc : polyChar p c f = exponential p (-f.coeff 1 - c * f.coeff 1 * (f.coeff 0)⁻¹) := by
            unfold polyChar; rw [if_neg (by omega), hd]
          rw [hpc]
          simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
          congr 1; ring)
    rw [hbij]
    change ∑ q : ZMod p × (ZMod p)ˣ, _ = _
    rw [ķ                          ]
    have hinner : ∀ u : (ZMod p)ˣ,
        ∑ a₁ : ZMod p, exponential p (-a₁ * (1 + c * (u⁻¹ : (ZMod p)ˣ))) =
          if u = Units.mk0 (-c) (neg_ne_zero.mpr hc) then (p : ℂ) else 0 := fun u => by
      have hrw : ∀ a₁ : ZMod p,
          -a₁ * (1 + c * (u⁻¹ : (ZMod p)ˣ)) = (-(1 + c * (u⁻¹ : (ZMod p)ˣ))) * a₁ :=
        fun a₁ => by ring
      simp_rw [hrw, sum_exponential]
      have hiff : -(1 + c * (u⁻¹ : (ZMod p)ˣ)) = 0 ↔
          u = Units.mk0 (-c) (neg_ne_zero.mpr hc) := by
        rw [neg_eq_zero]
        constructor
        · intro h
          ext
          simp only [Units.val_mk0]
          have h1 := congrArg (· * (u : ZMod p)) h
          simp only [add_mul, one_mul, mul_assoc, Units.inv_mul, mul_one, zero_mul] at h1
          linear_combination h1
        · rintro rfl
          simp [Units.val_inv_eq_inv_val, inv_neg, mul_inv_cancel₀ hc]
      by_cases hu : u = Units.mk0 (-c) (neg_ne_zero.mpr hc)
      · rw [if_pos hu, if_pos (hiff.mpr hu)]
      · rw [if_neg hu, if_neg (mt hiff.mp hu)]
    simp_rw [hinner]
    simp
  · intro d hd3
    unfold lCoeff
    have hd_ne : d ≠ 0 := by omega
    have hgroup : ∀ f ∈ monicGood p d, ∀ t : ZMod p,
        f + C t * X ^ (d - 1) ∈ monicGood p d := fun f hf t => by
      rcases (mem_monicGood_iff p d f).mp hf with ⟨hm, hd, hc0⟩
      refine (mem_monicGood_iff p d _).mpr ?_
      have hlt : (C t * X ^ (d - 1)).degree < f.degree := by
        rw [𝓥                              hm.ne_zero, hd]
        exact (𝓚                                (d - 1) t).trans_lt (by exact_mod_cast (show d - 1 < d by omega))
      refine ⟨hm.add_of_left hlt, ?_, ?_⟩
      · rw [natDegree_add_eq_left_of_degree_lt hlt, hd]
      · simp [coeff_X_pow, show (0 : ℕ) ≠ d - 1 by omega, hc0]
    have hshift : ∀ t : ZMod p,
        lCoeff p c d = exponential p t * lCoeff p c d := fun t => by
      unfold lCoeff
      rw [𝒲             ]
      refine 𝓘              (fun f _ => f + C t * X ^ (d - 1))
        (fun f hf => hgroup f hf t)
        (fun f₁ _ f₂ _ h => add_right_cancel h)
        (fun g hg => ⟨g + C (-t) * X ^ (d - 1), hgroup g hg (-t), by simp [add_assoc]⟩)
        (fun f hf => by
          rcases (mem_monicGood_iff p d f).mp hf with ⟨hm, hd, _⟩
          have hlt : (C t * X ^ (d - 1)).degree < f.degree := by
            rw [𝓥                              hm.ne_zero, hd]
            exact (𝓚                                (d - 1) t).trans_lt
              (by exact_mod_cast (show d - 1 < d by omega))
          have hnd : (f + C t * X ^ (d - 1)).natDegree = d := by
            rw [natDegree_add_eq_left_of_degree_lt hlt, hd]
          have hpc1 : polyChar p c (f + C t * X ^ (d - 1)) =
              exponential p (-(f + C t * X ^ (d - 1)).coeff (d - 1) -
                c * (f + C t * X ^ (d - 1)).coeff 1 * ((f + C t * X ^ (d - 1)).coeff 0)⁻¹) := by
            unfold polyChar; rw [if_neg (by omega), hnd]
          have hpc2 : polyChar p c f =
              exponential p (-f.coeff (d - 1) - c * f.coeff 1 * (f.coeff 0)⁻¹) := by
            unfold polyChar; rw [if_neg (by omega), hd]
          rw [hpc1, hpc2, ← exponential_add]
          congr 1
          simp only [coeff_add, coeff_C_mul, coeff_X_pow, if_true, mul_one,
            if_neg (show (1 : ℕ) ≠ d - 1 by omega), if_neg (show (0 : ℕ) ≠ d - 1 by omega),
            mul_zero, add_zero]
          ring)
    have h1 := hshift 1
    have hmul : (exponential p 1 - 1) * lCoeff p c d = 0 := by
      rw [sub_mul, one_mul, ← h1, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left
      (sub_ne_zero.mpr (exponential_eq_one_of_zero one_ne_zero))

private noncomputable def irredGood (p : ℕ) [Fact p.Prime] (m : ℕ) : Finset (ZMod p)[X] :=
  open scoped Classical in (monicGood p m).filter Irreducible

private noncomputable def traceSum (p : ℕ) [Fact p.Prime] (c : ZMod p) (n : ℕ) : ℂ :=
  ∑ m ∈ n.divisors, ∑ P ∈ irredGood p m, (m : ℂ) * polyChar p c P ^ (n / m)

private lemma newton_polyChar (p : ℕ) [hp : Fact p.Prime] (c : ZMod p) {n : ℕ} (_hn : 1 ≤ n) :
    (n : ℂ) * lCoeff p c n =
      ∑ k ∈ 𝒱          1 n, traceSum p c k * lCoeff p c (n - k) := by
  classical
  let : NeZero p := ⟨hp.out.ne_zero⟩
  have hpow_char : ∀ (P : (ZMod p)[X]) (j : ℕ), P.Monic → P.coeff 0 ≠ 0 →
      polyChar p c (P ^ j) = polyChar p c P ^ j := fun P j hPm hP0 => by
    induction j with
    | zero => simp [polyChar]
    | succ j ih =>
      rw [pow_succ, pow_succ, polyChar_mul p c (hPm.pow j) hPm
        (by rw [𝓓                                 , 𝔥                  ];
            exact pow_ne_zero j (by rwa [𝓓                                 ] at hP0)) hP0, ih]
  have hfac_deg : ∀ f ∈ monicGood p n,
      (n : ℂ) = ∑ k ∈ 𝒱          1 n, ∑ m ∈ k.divisors,
        ∑ P ∈ (irredGood p m).filter (fun P => P ^ (k / m) ∣ f), (m : ℂ) := fun f hf => by
    rcases (mem_monicGood_iff p n f).mp hf with ⟨hfm, hfd, hf0⟩
    have hfact : ∃ nf : Multiset (ZMod p)[X],
        (∀ P ∈ nf, P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.coeff 0 ≠ 0) ∧
        nf.prod = f ∧
        (∀ (P : (ZMod p)[X]) (j : ℕ), P.Monic → Irreducible P → P ^ j ∣ f → j ≤ nf.count P) := by
      refine ⟨UniqueFactorizationMonoid.normalizedFactors f, ?_, ?_, ?_⟩
      · intro P hP
        have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
        have hmon : P.Monic := by
          have hnu : normalize P = P := UniqueFactorizationMonoid.normalize_normalized_factor P hP
          have hm0 : (normalize P).Monic := 𝔄                          hirr.ne_zero
          rwa [hnu] at hm0
        have hP0 : P.coeff 0 ≠ 0 := by
          rcases UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP with ⟨q, hq⟩
          intro h0; apply hf0; rw [hq, 𝓯                        , h0, zero_mul]
        exact ⟨hmon, hirr, hirr.natDegree_pos, hP0⟩
      · have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hfm.ne_zero
        have hpm : (UniqueFactorizationMonoid.normalizedFactors f).prod.Monic :=
          by
          have hlist : ∀ l : List (ZMod p)[X], (∀ q ∈ l, q.Monic) → l.prod.Monic := fun l hl => by
            induction l with
            | nil => exact 𝕓                   
            | cons q l ih => rw [List.prod_cons]; exact (hl q List.mem_cons_self).mul (ih fun r hr => hl r (List.mem_cons_of_mem q hr))
          rcases Quot.exists_rep (UniqueFactorizationMonoid.normalizedFactors f) with ⟨l, hl⟩
          rw [← hl]; exact hlist l fun P hP => by
            have hP' : P ∈ UniqueFactorizationMonoid.normalizedFactors f := by rw [← hl]; exact hP
            have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP'
            have hnu : normalize P = P := UniqueFactorizationMonoid.normalize_normalized_factor P hP'
            have hmn : (normalize P).Monic := 𝔄                          hirr.ne_zero
            rwa [hnu] at hmn
        exact 𝔦                                    hpm hfm hassoc
      · intro P j hPm hPirr ⟨Q, hQeq⟩
        have hP_norm : normalize P = P :=
          𝔦                                    (𝔄                          hPirr.ne_zero) hPm (associated_normalize P).symm
        have hQnz : Q ≠ 0 := fun h0 => hfm.ne_zero (by rw [hQeq, h0, mul_zero])
        rw [hQeq, UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero j hPirr.ne_zero) hQnz,
          ĳ                 , UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hPirr, hP_norm,
          Į                       , ı                            ]
        omega
    rcases hfact with ⟨nf, hnorm, hnf_prod, hnf_cnt⟩
    let S : Finset (ZMod p)[X] := nf.toFinset
    have hf_prod : ∏ P ∈ S, P ^ nf.count P = f := by
      rw [← hnf_prod]; exact (ő                          nf).symm
    have hn_eq : n = ∑ P ∈ S,
        nf.count P * P.natDegree := by
      rw [← hfd, ← hf_prod, 𝔈                         S _ (fun P hP => pow_ne_zero _ (hnorm P (𝓖.mp                     hP)).1.ne_zero)]
      refine 𝒢                rfl fun P hP => ?_
      rw [𝓜                       ]
    have hlhs : (n : ℂ) = ∑ x ∈ S.sigma (fun P =>
        𝒱          1 (nf.count P)),
        (x.1.natDegree : ℂ) := by
      rw [𝔹               , hn_eq, 𝖞           ]
      refine 𝒢                rfl fun P _ => ?_
      simp [𝕬           ]
    let Tset : Finset ((_ : (_ : ℕ) × ℕ) × (ZMod p)[X]) :=
      ((𝒱          1 n).sigma (fun k => k.divisors)).sigma
        (fun km => (irredGood p km.2).filter (fun P => P ^ (km.1 / km.2) ∣ f))
    have hrhs : (∑ k ∈ 𝒱          1 n, ∑ m ∈ k.divisors,
        ∑ P ∈ (irredGood p m).filter (fun P => P ^ (k / m) ∣ f), (m : ℂ)) =
        ∑ y ∈ Tset, (y.1.2 : ℂ) := by
      dsimp [Tset]; rw [𝔹               , 𝔹               ]
    rw [hlhs, hrhs]
    refine 𝓘             
      (fun (x : (p_1 : (ZMod p)[X]) × ℕ) _ =>
        (⟨⟨x.2 * x.1.natDegree, x.1.natDegree⟩, x.1⟩ : (_ : (_ : ℕ) × ℕ) × (ZMod p)[X]))
      (fun x hx => by
        rcases 𝓅.mp                hx with ⟨hPS, hj⟩
        have hP := 𝓖.mp                     hPS
        rcases hnorm x.1 hP with ⟨hPm, hPirr, hPd, hP0⟩
        rw [𝓀             ] at hj
        have hdvd_pow : x.1 ^ x.2 ∣ f := by
          have h1 : x.1 ^ x.2 ∣
              x.1 ^ nf.count x.1 :=
            pow_dvd_pow x.1 hj.2
          have h2 : x.1 ^ nf.count x.1 ∣ f := by
            rw [← hf_prod]; exact Ŝ                      _ hPS
          exact h1.trans h2
        have hdeg_le : x.2 * x.1.natDegree ≤ n := by
          have := 𝓻                              hdvd_pow hfm.ne_zero
          rwa [𝓜                       , hfd] at this
        have hkpos : 1 ≤ x.2 * x.1.natDegree := ā           hj.1 hPd
        refine 𝓅.mpr                ⟨𝓅.mpr                ⟨𝓀.mpr              ⟨hkpos, hdeg_le⟩,
          𝓴.mpr                ⟨dvd_mul_left _ _, Nat.ne_of_gt hkpos⟩⟩, ?_⟩
        refine 𝒜.mpr                 ⟨𝒜.mpr                
          ⟨(mem_monicGood_iff p _ _).mpr ⟨hPm, rfl, hP0⟩, hPirr⟩, ?_⟩
        rwa [Nat.mul_div_cancel _ hPd])
      (fun x₁ hx₁ x₂ hx₂ heq => by
        have hPeq : x₁.1 = x₂.1 := congrArg Sigma.snd heq
        have hkeq : x₁.2 * x₁.1.natDegree = x₂.2 * x₂.1.natDegree :=
          congrArg (fun z : (_ : (_ : ℕ) × ℕ) × (ZMod p)[X] => z.1.1) heq
        rcases 𝓅.mp                hx₁ with ⟨hPS₁, _⟩
        have hPd := (hnorm x₁.1 (𝓖.mp                     hPS₁)).2.2.1
        rw [← hPeq] at hkeq
        exact Sigma.ext hPeq (by simpa using Nat.eq_of_mul_eq_mul_right hPd hkeq))
      (fun (y : (_ : (_ : ℕ) × ℕ) × (ZMod p)[X]) hy => by
        rcases y with ⟨⟨k, m⟩, P⟩
        rcases 𝓅.mp                hy with ⟨hkm, hPf⟩
        rcases 𝓅.mp                hkm with ⟨hk, hm⟩
        rcases 𝒜.mp                 hPf with ⟨hPirrG, hPdvd⟩
        rcases 𝒜.mp                 hPirrG with ⟨hPmg, hPirr⟩
        rcases (mem_monicGood_iff p m P).mp hPmg with ⟨hPm, hPdeg, _⟩
        have hm_dvd : m ∣ k := (𝓴.mp                hm).1
        have hk_ge : 1 ≤ k := (𝓀.mp              hk).1
        set j := k / m
        have hm_pos : 0 < m := hPdeg ▸ hPirr.natDegree_pos
        have hjm : j * m = k := 𝖅                  hm_dvd
        have hj_pos : 1 ≤ j :=
          𝒹                  fun h0 => by rw [h0, zero_mul] at hjm; omega
        have hj_le : j ≤ nf.count P := hnf_cnt P j hPm hPirr hPdvd
        have hPS : P ∈ S := 𝓖.mpr                    
          (Ĳ.mp                  (by omega))
        refine ⟨⟨P, j⟩, 𝓅.mpr                ⟨hPS, 𝓀.mpr              ⟨hj_pos, hj_le⟩⟩, ?_⟩
        simp [hPdeg, hjm])
      (fun x hx => by
        rcases 𝓅.mp                hx with ⟨_, _⟩
        rfl)
  unfold lCoeff
  rw [𝒲             ]
  calc ∑ f ∈ monicGood p n, (n : ℂ) * polyChar p c f
      = ∑ f ∈ monicGood p n, ∑ k ∈ 𝒱          1 n, ∑ m ∈ k.divisors,
          ∑ P ∈ (irredGood p m).filter (fun P => P ^ (k / m) ∣ f),
            (m : ℂ) * polyChar p c f := by
        refine 𝒢                rfl fun f hf => ?_
        rw [hfac_deg f hf]
        simp_rw [𝓗             ]
    _ = ∑ k ∈ 𝒱          1 n, ∑ m ∈ k.divisors, ∑ P ∈ irredGood p m,
          ∑ f ∈ (monicGood p n).filter (fun f => P ^ (k / m) ∣ f),
            (m : ℂ) * polyChar p c f := by
        have hswap : ∀ f ∈ monicGood p n,
            (∑ k ∈ 𝒱          1 n, ∑ m ∈ k.divisors,
              ∑ P ∈ (irredGood p m).filter (fun P => P ^ (k / m) ∣ f),
                (m : ℂ) * polyChar p c f) =
            ∑ k ∈ 𝒱          1 n, ∑ m ∈ k.divisors, ∑ P ∈ irredGood p m,
              if P ^ (k / m) ∣ f then (m : ℂ) * polyChar p c f else 0 := fun f _ =>
          𝒢                rfl fun k _ => 𝒢                rfl fun m _ => by
            rw [𝓹                ]
        rw [𝒢                rfl hswap, 𝓩              ]
        refine 𝒢                rfl fun k _ => ?_
        rw [𝓩              ]
        refine 𝒢                rfl fun m _ => ?_
        rw [𝓩              ]
        refine 𝒢                rfl fun P _ => by rw [𝓹                ]
    _ = ∑ k ∈ 𝒱          1 n, traceSum p c k * ∑ g ∈ monicGood p (n - k), polyChar p c g := by
        refine 𝒢                rfl fun k hk => ?_
        have hkle : k ≤ n := (𝓀.mp              hk).2
        unfold traceSum
        rw [𝓗             ]
        refine 𝒢                rfl fun m hm => ?_
        have hmdvd : m ∣ k := (𝓴.mp                hm).1
        rw [𝓗             ]
        refine 𝒢                rfl fun P hP => ?_
        rcases (mem_monicGood_iff p m P).mp (𝒜.mp                 hP).1 with ⟨hPm, hPd, hP0⟩
        have hPj_m : (P ^ (k / m)).Monic := hPm.pow _
        have hPj_d : (P ^ (k / m)).natDegree = k := by
          rw [𝓜                       , hPd, 𝖅                  hmdvd]
        have hPj_0 : (P ^ (k / m)).coeff 0 ≠ 0 := by
          rw [𝓓                                 , 𝔥                  ]
          exact pow_ne_zero _ (by rwa [𝓓                                 ] at hP0)
        rw [𝒲             ]
        symm
        refine 𝓘              (fun g _ => P ^ (k / m) * g)
          (fun g hg => by
            rcases (mem_monicGood_iff p (n - k) g).mp hg with ⟨hgm, hgd, hg0⟩
            refine 𝒜.mpr                 ⟨(mem_monicGood_iff p n _).mpr
              ⟨hPj_m.mul hgm, by rw [hPj_m.natDegree_mul hgm, hPj_d, hgd]; omega,
               by rw [𝓯                        ]; exact mul_ne_zero hPj_0 hg0⟩,
              dvd_mul_right _ _⟩)
          (fun g₁ _ g₂ _ h => mul_left_cancel₀ hPj_m.ne_zero h)
          (fun f hf => by
            rcases 𝒜.mp                 hf with ⟨hfmg, Q, hQ⟩
            rcases (mem_monicGood_iff p n f).mp hfmg with ⟨hfm, hfd, hf0⟩
            have hQnz : Q ≠ 0 := fun h0 => hfm.ne_zero (by rw [hQ, h0, mul_zero])
            have hQm : Q.Monic := by
              have : (P ^ (k / m) * Q).leadingCoeff = 1 := hQ ▸ hfm.leadingCoeff
              rwa [Ē                          , hPj_m.leadingCoeff, one_mul] at this
            have hQd : Q.natDegree = n - k := by
              have := hQ ▸ hfd
              rw [hPj_m.natDegree_mul hQm, hPj_d] at this; omega
            have hQ0 : Q.coeff 0 ≠ 0 := fun h0 =>
              hf0 (by rw [hQ, 𝓯                        , h0, mul_zero])
            exact ⟨Q, (mem_monicGood_iff p (n - k) Q).mpr ⟨hQm, hQd, hQ0⟩, hQ.symm⟩)
          (fun g hg => by
            rcases (mem_monicGood_iff p (n - k) g).mp hg with ⟨hgm, _, hg0⟩
            rw [polyChar_mul p c hPj_m hgm hPj_0 hg0, hpow_char P (k / m) hPm hP0, mul_assoc])

private lemma traceSum_eq_extKloosterman (p : ℕ) [hp : Fact p.Prime] (c : ZMod p)
    {n : ℕ} (hn : 1 ≤ n) :
    traceSum p c n = extKloosterman p n c := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  classical
  let Fq := GaloisField p n
  have hn0 : n ≠ 0 := by omega
  have : Finite Fq := Module.finite_of_finite (ZMod p)
  let : Fintype Fq := 𝕻                Fq
  have hfr : Module.finrank (ZMod p) Fq = n := GaloisField.finrank p hn0
  have hmin_trace : ∀ u : Fqˣ,
      let P := minpoly (ZMod p) (u : Fq)
      P ∈ irredGood p P.natDegree ∧ P.natDegree ∣ n ∧
      exponential p (𝓒             (ZMod p) Fq
        ((u : Fq) + algebraMap (ZMod p) Fq c * (u⁻¹ : Fqˣ))) =
        polyChar p c P ^ (n / P.natDegree) := fun u => by
    intro P
    have hint : IsIntegral (ZMod p) (u : Fq) := 𝔣                             _
    have hPm : P.Monic := minpoly.monic hint
    have hPirr : Irreducible P := minpoly.irreducible hint
    have hPd_pos : 0 < P.natDegree := hPirr.natDegree_pos
    have hP0 : P.coeff 0 ≠ 0 := by
      intro h0
      have hxdvd : X ∣ P := Ħ.mpr                    h0
      rcases hxdvd with ⟨Q, hQ⟩
      have hev := minpoly.aeval (ZMod p) (u : Fq)
      change aeval (u : Fq) P = 0 at hev
      rw [hQ, map_mul, aeval_X] at hev
      rcases mul_eq_zero.mp hev with hu0 | hQ0
      · exact u.ne_zero hu0
      · have hlt : Q.natDegree < P.natDegree := by
          have hQnz : Q ≠ 0 := fun h => hPm.ne_zero (by rw [hQ, h, mul_zero])
          have := congrArg 𝔡                    hQ
          rw [𝕄                        X_ne_zero hQnz, natDegree_X] at this; omega
        exact minpoly.min (ZMod p) (u : Fq)
          (by
            have : (X * Q).leadingCoeff = 1 := hQ ▸ hPm.leadingCoeff
            rwa [leadingCoeff_mul, leadingCoeff_X, one_mul] at this) hQ0 |>.not_gt
          (by
            have hQnz : Q ≠ 0 := fun h => hPm.ne_zero (by rw [hQ, h, mul_zero])
            rw [𝓥                              hPm.ne_zero,
              𝓥                              hQnz]
            exact_mod_cast hlt)
    have hdvd : P.natDegree ∣ n := by
      have htower := Module.finrank_mul_finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {(u : Fq)}) Fq
      rw [IntermediateField.adjoin.finrank hint, hfr] at htower
      exact ⟨_, htower.symm⟩
    have htr_u : 𝓒             (ZMod p) Fq (u : Fq) =
        -((n / P.natDegree : ℕ) : ZMod p) * P.coeff (P.natDegree - 1) := by
      have h1 := _root_.trace_eq_finrank_mul_minpoly_nextCoeff (ZMod p) (u : Fq)
      have hfr_q : Module.finrank (IntermediateField.adjoin (ZMod p) {(u : Fq)}) Fq =
          n / P.natDegree := by
        have htower := Module.finrank_mul_finrank (ZMod p)
          (IntermediateField.adjoin (ZMod p) {(u : Fq)}) Fq
        rw [IntermediateField.adjoin.finrank hint, hfr] at htower
        exact 𝕙                          hPd_pos.ne' htower
      have hnc : P.nextCoeff = P.coeff (P.natDegree - 1) := by
        rw [𝕒                   , if_neg hPd_pos.ne']
      change 𝓒             (ZMod p) Fq (u : Fq) = _ at h1
      rw [h1, hfr_q, hnc]; ring
    let Q : (ZMod p)[X] := C (P.coeff 0)⁻¹ * P.reverse
    have hPrev_deg : P.reverse.natDegree = P.natDegree := by
      apply le_antisymm (ċ.mpr                                         fun k hk => by rw [𝓠                       , (show ć                P.natDegree k = k from Function.Embedding.coeFn_mk _ _ ▸ if_neg hk.not_ge), 𝓍                                        hk])
      refine Ĕ                                  ?_
      rw [𝓠                       , 𝔤                   le_rfl, 𝔨           ]
      exact hP0
    have hQ_deg : Q.natDegree = P.natDegree := by
      dsimp [Q]
      rw [Ď                          (inv_ne_zero hP0), hPrev_deg]
    have hQ_monic : Q.Monic := by
      change Q.coeff Q.natDegree = 1
      rw [hQ_deg]
      simp [Q, 𝓠                       , inv_mul_cancel₀ hP0]
    have hQ_aeval : aeval ((u⁻¹ : Fqˣ) : Fq) Q = 0 := by
      dsimp [Q]
      rw [map_mul, aeval_C]
      suffices h : aeval ((u⁻¹ : Fqˣ) : Fq) P.reverse = 0 by rw [h, mul_zero]
      have hrev : aeval ((u⁻¹ : Fqˣ) : Fq) P.reverse =
          ((u⁻¹ : Fqˣ) : Fq) ^ P.natDegree * aeval (u : Fq) P := by
        have hPsum : P = ∑ i ∈ 𝒰            (P.natDegree + 1), C (P.coeff i) * X ^ i :=
          ģ                                   P
        have hPrev : P.reverse = ∑ i ∈ 𝒰            (P.natDegree + 1),
            C (P.coeff (P.natDegree - i)) * X ^ i := by
          ext j
          simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
          by_cases hj : j ≤ P.natDegree
          · rw [𝓃                    j (fun b _ hbj => if_neg hbj.symm)
              (fun h => absurd (𝓔.mpr                (by omega)) h), if_pos rfl,
              𝓠                       , 𝔤                   hj]
          · rw [𝓈                  (fun b hb => if_neg (by
              have := 𝓔.mp                hb; omega)),
              𝓍                                       ]
            rw [hPrev_deg]; omega
        have haP : aeval (u : Fq) P = ∑ i ∈ 𝒰            (P.natDegree + 1),
            algebraMap (ZMod p) Fq (P.coeff i) * (u : Fq) ^ i := by
          conv_lhs => rw [hPsum]
          simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
        rw [haP]
        conv_lhs => rw [hPrev]
        simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
        rw [𝒲             ]
        have hrefl := (ň                        (fun i =>
          algebraMap (ZMod p) Fq (P.coeff (P.natDegree - i)) * ((u⁻¹ : Fqˣ) : Fq) ^ i)
          (P.natDegree + 1)).symm
        refine hrefl.trans (𝒢                rfl fun i hi => ?_)
        have hile : i ≤ P.natDegree := by have := 𝓔.mp                hi; omega
        have hsub : P.natDegree + 1 - 1 - i = P.natDegree - i := by omega
        rw [hsub, Nat.sub_sub_self hile]
        have hpow_eq : ((u⁻¹ : Fqˣ) : Fq) ^ P.natDegree * (u : Fq) ^ i =
            ((u⁻¹ : Fqˣ) : Fq) ^ (P.natDegree - i) := by
          have : P.natDegree = (P.natDegree - i) + i := (𝔵                  hile).symm
          conv_lhs => rw [this, pow_add, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
        rw [← mul_assoc, mul_comm (((u⁻¹ : Fqˣ) : Fq) ^ P.natDegree), mul_assoc, hpow_eq]
      rw [hrev, show aeval (u : Fq) P = 0 from minpoly.aeval (ZMod p) (u : Fq), mul_zero]
    have hQ_min : Q = minpoly (ZMod p) ((u⁻¹ : Fqˣ) : Fq) := by
      have hint_inv : IsIntegral (ZMod p) ((u⁻¹ : Fqˣ) : Fq) := 𝔣                             _
      have hdvdQ : minpoly (ZMod p) ((u⁻¹ : Fqˣ) : Fq) ∣ Q := minpoly.dvd _ _ hQ_aeval
      have hadj_eq : IntermediateField.adjoin (ZMod p) {((u⁻¹ : Fqˣ) : Fq)} =
          IntermediateField.adjoin (ZMod p) {(u : Fq)} := by
        apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff, 𝕢                       ]
        · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self (ZMod p) (u : Fq))
        · have hm := inv_mem (IntermediateField.mem_adjoin_simple_self (ZMod p) ((u⁻¹ : Fqˣ) : Fq))
          have hinv2 : (((u⁻¹ : Fqˣ) : Fq))⁻¹ = (u : Fq) := inv_eq_of_mul_eq_one_right (Units.inv_mul u)
          rwa [hinv2] at hm
      have hdeg_eq : (minpoly (ZMod p) ((u⁻¹ : Fqˣ) : Fq)).natDegree = Q.natDegree := by
        rw [hQ_deg, ← IntermediateField.adjoin.finrank hint_inv, hadj_eq,
          IntermediateField.adjoin.finrank hint]
      rcases hdvdQ with ⟨R, hR⟩
      have hRnz : R ≠ 0 := fun h0 => hQ_monic.ne_zero (by rw [hR, h0, mul_zero])
      have hRd : R.natDegree = 0 := by
        have := congrArg 𝔡                    hR
        rw [𝕄                        (minpoly.ne_zero hint_inv) hRnz, hdeg_eq] at this; omega
      have hRm : R.Monic := by
        have : ((minpoly (ZMod p) ((u⁻¹ : Fqˣ) : Fq)) * R).leadingCoeff = 1 :=
          hR ▸ hQ_monic.leadingCoeff
        rwa [leadingCoeff_mul, (minpoly.monic hint_inv).leadingCoeff, one_mul] at this
      rw [hR, 𝓋                                         hRm hRd, mul_one]
    have htr_inv : 𝓒             (ZMod p) Fq ((u⁻¹ : Fqˣ) : Fq) =
        -((n / P.natDegree : ℕ) : ZMod p) * (P.coeff 1 * (P.coeff 0)⁻¹) := by
      have h1 := _root_.trace_eq_finrank_mul_minpoly_nextCoeff (ZMod p) ((u⁻¹ : Fqˣ) : Fq)
      rw [← hQ_min] at h1
      have hadj_eq : IntermediateField.adjoin (ZMod p) {((u⁻¹ : Fqˣ) : Fq)} =
          IntermediateField.adjoin (ZMod p) {(u : Fq)} := by
        apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff, 𝕢                       ]
        · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self (ZMod p) (u : Fq))
        · have hm := inv_mem (IntermediateField.mem_adjoin_simple_self (ZMod p) ((u⁻¹ : Fqˣ) : Fq))
          have hinv2 : (((u⁻¹ : Fqˣ) : Fq))⁻¹ = (u : Fq) := inv_eq_of_mul_eq_one_right (Units.inv_mul u)
          rwa [hinv2] at hm
      have hfr_q : Module.finrank
          (IntermediateField.adjoin (ZMod p) {((u⁻¹ : Fqˣ) : Fq)}) Fq = n / P.natDegree := by
        rw [hadj_eq]
        have htower := Module.finrank_mul_finrank (ZMod p)
          (IntermediateField.adjoin (ZMod p) {(u : Fq)}) Fq
        rw [IntermediateField.adjoin.finrank hint, hfr] at htower
        exact 𝕙                          hPd_pos.ne' htower
      have hnc : Q.nextCoeff = (P.coeff 0)⁻¹ * P.coeff 1 := by
        rw [𝕒                   , if_neg (hQ_deg ▸ hPd_pos.ne'), hQ_deg]
        dsimp [Q]
        rw [coeff_C_mul, 𝓠                       ,
          𝔤                   (𝔧          P.natDegree 1),
          show P.natDegree - (P.natDegree - 1) = 1 by omega]
      rw [h1, hfr_q, hnc]; ring
    refine ⟨𝒜.mpr                 ⟨(mem_monicGood_iff p P.natDegree P).mpr ⟨hPm, rfl, hP0⟩, hPirr⟩,
      hdvd, ?_⟩
    unfold polyChar
    rw [if_neg hPd_pos.ne', exponential_nat_pow, map_add]
    have hsm : algebraMap (ZMod p) Fq c * ((u⁻¹ : Fqˣ) : Fq) = c • ((u⁻¹ : Fqˣ) : Fq) := (𝒳                c _).symm
    rw [hsm, LinearMap.map_smul, smul_eq_mul, htr_u, htr_inv]
    congr 1; ring
  have hcard_roots : ∀ m ∈ n.divisors, ∀ P ∈ irredGood p m,
      (𝒪.filter           (fun u : Fqˣ => minpoly (ZMod p) (u : Fq) = P)).card = m := by
    intro m hm P hP
    have hmdvd : m ∣ n := (𝓴.mp                hm).1
    rcases 𝒜.mp                 hP with ⟨hPmg, hPirr⟩
    rcases (mem_monicGood_iff p m P).mp hPmg with ⟨hPm, hPd, hP0⟩
    have : Fact (Irreducible P) := ⟨hPirr⟩
    let E := AdjoinRoot P
    have hfrE : Module.finrank (ZMod p) E = m := by
      rw [← hPd]; exact PowerBasis.finrank (AdjoinRoot.powerBasis hPirr.ne_zero)
    have hne_hom : Nonempty (E →ₐ[ZMod p] Fq) :=
      FiniteField.nonempty_algHom_of_finrank_dvd (by rwa [hfrE, hfr])
    rcases hne_hom with ⟨ι⟩
    let α : Fq := ι (AdjoinRoot.root P)
    have hα_root : aeval α P = 0 := by
      have hr : aeval (AdjoinRoot.root P) P = 0 := by simp [𝓾                   , AdjoinRoot.eval₂_root]
      have := congrArg ι hr; rwa [map_zero, ← Ĥ                            ] at this
    have hPm_fq : (P.map (algebraMap (ZMod p) Fq)).Splits := by
      have hgal : IsGalois (ZMod p) Fq := inferInstance
      rw [← (minpoly.eq_of_irreducible_of_monic hPirr hα_root hPm).symm]
      exact IsGalois.splits (ZMod p) α
    have hsep : (P.map (algebraMap (ZMod p) Fq)).Separable :=
      (by have hs : (minpoly (ZMod p) α).Separable := Algebra.IsSeparable.isSeparable (ZMod p) α; rwa [← minpoly.eq_of_irreducible_of_monic hPirr hα_root hPm] at hs : P.Separable).map
    let R : Finset Fq := (P.map (algebraMap (ZMod p) Fq)).roots.toFinset
    have hRcard : R.card = m := by
      rw [ĭ                               (Ĉ                      hsep),
        Polynomial.Splits.natDegree_eq_card_roots hPm_fq |>.symm,
        Ċ                       , hPd]
    rw [← hRcard]
    refine 𝖇               (fun (u : Fqˣ) _ => (u : Fq))
      (fun u hu => by
        have hmu : minpoly (ZMod p) (u : Fq) = P := (𝒜.mp                 hu).2
        rw [𝓖                    , 𝓽                    (hPm.map _).ne_zero,
          𝔎                , 𝕘                  , ← 𝓾                   , ← hmu]
        exact minpoly.aeval (ZMod p) (u : Fq))
      (fun u₁ _ u₂ _ h => Units.ext h)
      (fun x hx => by
        rw [𝓖                    , 𝓽                    (hPm.map _).ne_zero,
          𝔎                , 𝕘                  , ← 𝓾                   ] at hx
        have hxnz : x ≠ 0 := by
          rintro rfl
          rw [𝓾                   , Polynomial.eval₂_at_zero] at hx
          exact hP0 ((algebraMap (ZMod p) Fq).injective (by simpa using hx))
        exact ⟨Units.mk0 x hxnz, 𝒜.mpr                 ⟨𝒦               _,
          (minpoly.eq_of_irreducible_of_monic hPirr hx hPm).symm⟩, rfl⟩)
  unfold extKloosterman traceSum
  rw [finsum_eq_sum_of_fintype]
  let fib (m : ℕ) (P : (ZMod p)[X]) : Finset Fqˣ :=
    𝒪.filter           (fun u : Fqˣ => minpoly (ZMod p) (u : Fq) = P)
  have hterm : ∀ m ∈ n.divisors, ∀ P ∈ irredGood p m,
      (m : ℂ) * polyChar p c P ^ (n / m) =
      ∑ u ∈ fib m P, exponential p (𝓒             (ZMod p) Fq
        ((u : Fq) + algebraMap (ZMod p) Fq c * (u⁻¹ : Fqˣ))) := fun m hm P hP => by
    have hdegP : P.natDegree = m := ((mem_monicGood_iff p m P).mp (𝒜.mp                 hP).1).2.1
    have hcongr : ∑ u ∈ fib m P, exponential p (𝓒             (ZMod p) Fq
        ((u : Fq) + algebraMap (ZMod p) Fq c * (u⁻¹ : Fqˣ))) =
        ∑ _u ∈ fib m P, polyChar p c P ^ (n / m) := by
      refine 𝒢                rfl fun u hu => ?_
      have hmu : minpoly (ZMod p) (u : Fq) = P := (𝒜.mp                 hu).2
      have h := (hmin_trace u).2.2
      rwa [hmu, hdegP] at h
    rw [hcongr, 𝓎               , hcard_roots m hm P hP, nsmul_eq_mul]
  calc ∑ m ∈ n.divisors, ∑ P ∈ irredGood p m, (m : ℂ) * polyChar p c P ^ (n / m)
      = ∑ m ∈ n.divisors, ∑ P ∈ irredGood p m,
          ∑ u ∈ fib m P, exponential p (𝓒             (ZMod p) Fq
            ((u : Fq) + algebraMap (ZMod p) Fq c * (u⁻¹ : Fqˣ))) :=
        𝒢                rfl fun m hm => 𝒢                rfl fun P hP => hterm m hm P hP
    _ = ∑ u : Fqˣ, exponential p (𝓒             (ZMod p) Fq
          ((u : Fq) + algebraMap (ZMod p) Fq c * (u⁻¹ : Fqˣ))) := by
        rw [Ň                ]
        rw [← 𝕵                 ]
        · congr 1; ext u
          simp only [𝕶                 , 𝓅               , fib, 𝒜                ,
            𝒦              , true_and, iff_true]
          rcases hmin_trace u with ⟨hirr, hdvd, _⟩
          exact ⟨⟨(minpoly (ZMod p) (u : Fq)).natDegree, minpoly (ZMod p) (u : Fq)⟩,
            ⟨𝓴.mpr                ⟨hdvd, hn0⟩, hirr⟩, rfl⟩
        · intro x₁ hx₁ x₂ hx₂ hne
          change Disjoint _ _; rw [𝔂                   ]
          intro u hu₁ hu₂
          have hP : x₁.2 = x₂.2 :=
            (𝒜.mp                 hu₁).2.symm.trans (𝒜.mp                 hu₂).2
          have hm1 : x₁.2.natDegree = x₁.1 :=
            ((mem_monicGood_iff p x₁.1 x₁.2).mp
              (𝒜.mp                 (𝓅.mp                hx₁).2).1).2.1
          have hm2 : x₂.2.natDegree = x₂.1 :=
            ((mem_monicGood_iff p x₂.1 x₂.2).mp
              (𝒜.mp                 (𝓅.mp                hx₂).2).1).2.1
          rcases x₁ with ⟨m₁, P₁⟩; rcases x₂ with ⟨m₂, P₂⟩
          dsimp at hP hm1 hm2; subst hP; subst hm1; exact hne (by subst hm2; rfl)

private lemma weil_prime_unit (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (c : ZMod p) (hc : c ≠ 0) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    ‖∑ u : (ZMod p)ˣ, exponential p ((u : ZMod p) + c * (u⁻¹ : (ZMod p)ˣ))‖ ≤
      2 * 𝒞         (p : ℝ) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  set S : ℂ := ∑ u : (ZMod p)ˣ, exponential p ((u : ZMod p) + c * (u⁻¹ : (ZMod p)ˣ))
  rcases lCoeff_values p c hc with ⟨hA0, hA1, hA2, hA3⟩
  change lCoeff p c 1 = S at hA1
  rcases IsAlgClosed.exists_eq_mul_self (S ^ 2 - 4 * (p : ℂ)) with ⟨δ, hδ⟩
  let α : ℂ := (-S + δ) / 2
  let β : ℂ := (-S - δ) / 2
  have hsum_ab : α + β = -S := by dsimp [α, β]; ring
  have hprod_ab : α * β = (p : ℂ) := by
    dsimp [α, β]
    have : δ * δ = S ^ 2 - 4 * (p : ℂ) := hδ.symm
    linear_combination -this / 4
  have htrace_pow : ∀ n : ℕ, 1 ≤ n → traceSum p c n = -(α ^ n + β ^ n) := by
    intro n
    induction n using 𝕦                       with
    | h n ih =>
      intro hn
      match n with
      | 1 =>
        have h1 := newton_polyChar p c (le_refl 1)
        simp only [𝔩           , one_mul, Finset.Icc_self, 𝕨                   ,
          𝔨           , hA0, mul_one, hA1] at h1
        rw [← h1, pow_one, pow_one, hsum_ab, neg_neg]
      | 2 =>
        have h2 := newton_polyChar p c (show 1 ≤ 2 by omega)
        have hicc : 𝒱          1 2 = {1, 2} := by ext x; simp; omega
        rw [hicc, 𝕃               (by omega)] at h2
        simp only [Nat.cast_ofNat, show 2 - 1 = 1 by rfl, 𝔨           , hA0, hA1, hA2,
          mul_one] at h2
        have ht1 : traceSum p c 1 = S := by
          rw [ih 1 (by omega) (le_refl 1), pow_one, pow_one, hsum_ab, neg_neg]
        rw [ht1] at h2
        have hsq : α ^ 2 + β ^ 2 = S ^ 2 - 2 * (p : ℂ) := by
          calc α ^ 2 + β ^ 2 = (α + β) ^ 2 - 2 * (α * β) := by ring
            _ = S ^ 2 - 2 * (p : ℂ) := by rw [hsum_ab, hprod_ab]; ring
        rw [hsq]; linear_combination -h2
      | m + 3 =>
        have hm3 := newton_polyChar p c (show 1 ≤ m + 3 by omega)
        rw [hA3 (m + 3) (by omega), mul_zero] at hm3
        have hsplit : ∑ k ∈ 𝒱          1 (m + 3), traceSum p c k * lCoeff p c (m + 3 - k) =
            traceSum p c (m + 1) * (p : ℂ) + traceSum p c (m + 2) * S +
              traceSum p c (m + 3) := by
          have hsub : ({m + 1, m + 2, m + 3} : Finset ℕ) ⊆ 𝒱          1 (m + 3) := by
            intro x hx; simp at hx ⊢; omega
          rw [← 𝔴                 hsub]
          · rw [𝓢                 (by simp), 𝕃               (by omega)]
            simp only [show m + 3 - (m + 1) = 2 by omega, show m + 3 - (m + 2) = 1 by omega,
              𝔨           , hA0, hA1, hA2, mul_one]
            ring
          · intro k hk hnot
            simp only [𝓀             ] at hk
            simp only [𝓫                , 𝓣                   , not_or] at hnot
            rw [hA3 (m + 3 - k) (by omega), mul_zero]
        rw [hsplit, ih (m + 1) (by omega) (by omega), ih (m + 2) (by omega) (by omega)] at hm3
        have hrec_a : α ^ 2 + S * α + (p : ℂ) = 0 := by
          rw [← neg_eq_iff_eq_neg.mpr hsum_ab, ← hprod_ab]; ring
        have hrec_b : β ^ 2 + S * β + (p : ℂ) = 0 := by
          rw [← neg_eq_iff_eq_neg.mpr hsum_ab, ← hprod_ab]; ring
        have hrec : α ^ (m + 3) + β ^ (m + 3) + (α ^ (m + 2) + β ^ (m + 2)) * S +
            (α ^ (m + 1) + β ^ (m + 1)) * (p : ℂ) = 0 := by
          linear_combination α ^ (m + 1) * hrec_a + β ^ (m + 1) * hrec_b
        linear_combination -hm3 + hrec
  have hroot_le : ∀ (u v : ℂ), u * v = (p : ℂ) →
      (∀ k : ℕ, 2 ≤ k → ‖u ^ (2 * k) + v ^ (2 * k)‖ ≤ 4 * (p : ℝ) ^ 2 * (p : ℝ) ^ k) →
      ‖u‖ ≤ 𝒞         (p : ℝ) := by
    intro u v huv hbd
    have hp_pos : (0 : ℝ) < (p : ℝ) := 𝒾.mpr            hp.out.pos
    by_contra hgt; push Not at hgt
    have hu_pos : 0 < ‖u‖ := (𝓆                _).trans_lt hgt
    have hsq_gt : (p : ℝ) < ‖u‖ ^ 2 := by
      calc (p : ℝ) = 𝒞         (p : ℝ) ^ 2 := (𝖙            hp_pos.le).symm
        _ < ‖u‖ ^ 2 := sq_lt_sq' (by linarith [𝓆                (p : ℝ)]) hgt
    have huv_norm : ‖u‖ * ‖v‖ = (p : ℝ) := by
      have := congrArg norm huv
      rwa [norm_mul, 𝓮                   ] at this
    have hv_sq : ‖v‖ ^ 2 < (p : ℝ) := by
      have hv_eq : ‖v‖ = (p : ℝ) / ‖u‖ := (eq_div_iff hu_pos.ne').mpr (by linarith)
      rw [hv_eq, div_pow, div_lt_iff₀ (sq_pos_of_pos hu_pos)]
      nlinarith
    set ρ : ℝ := ‖u‖ ^ 2 / (p : ℝ)
    have hρ_gt : 1 < ρ := (one_lt_div hp_pos).mpr hsq_gt
    have hρ_bdd : ∀ k : ℕ, 2 ≤ k → ρ ^ k ≤ 4 * (p : ℝ) ^ 2 + 1 := fun k hk => by
      have h1 := hbd k hk
      have h2 : ‖u‖ ^ (2 * k) - ‖v‖ ^ (2 * k) ≤ ‖u ^ (2 * k) + v ^ (2 * k)‖ := by
        have := norm_sub_norm_le (u ^ (2 * k)) (-v ^ (2 * k))
        simpa [sub_neg_eq_add, norm_pow] using this
      have hv_le : ‖v‖ ^ (2 * k) ≤ (p : ℝ) ^ k := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) hv_sq.le k
      have hu_eq : ‖u‖ ^ (2 * k) = ρ ^ k * (p : ℝ) ^ k := by
        rw [pow_mul, ← mul_pow]; congr 1
        dsimp [ρ]; exact (div_mul_cancel₀ _ hp_pos.ne').symm
      have hpk_pos : 0 < (p : ℝ) ^ k := pow_pos hp_pos k
      have h3 : (ρ ^ k - 1) * (p : ℝ) ^ k ≤ 4 * (p : ℝ) ^ 2 * (p : ℝ) ^ k := by linarith
      have h4 : ρ ^ k - 1 ≤ 4 * (p : ℝ) ^ 2 := le_of_mul_le_mul_right h3 hpk_pos
      linarith
    rcases exists_nat_gt ((4 * (p : ℝ) ^ 2 + 1) / (ρ - 1)) with ⟨K, hK⟩
    let k := max K 2
    have hk2 : 2 ≤ k := le_max_right K 2
    have hbern : 1 + (k : ℝ) * (ρ - 1) ≤ ρ ^ k := by
      have := one_add_mul_sub_le_pow (a := ρ) (by linarith) k
      linarith
    have hk_gt : 4 * (p : ℝ) ^ 2 + 1 < (k : ℝ) * (ρ - 1) := by
      have hsub_pos : 0 < ρ - 1 := sub_pos.mpr hρ_gt
      have hKle : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_left K 2)
      calc 4 * (p : ℝ) ^ 2 + 1 < (K : ℝ) * (ρ - 1) := (div_lt_iff₀ hsub_pos).mp hK
        _ ≤ (k : ℝ) * (ρ - 1) := mul_le_mul_of_nonneg_right hKle hsub_pos.le
    linarith [hρ_bdd k hk2]
  have hbd_ab : ∀ k : ℕ, 2 ≤ k →
      ‖α ^ (2 * k) + β ^ (2 * k)‖ ≤ 4 * (p : ℝ) ^ 2 * (p : ℝ) ^ k := fun k hk => by
    have heq : -(α ^ (2 * k) + β ^ (2 * k)) = extKloosterman p (2 * k) c := by
      rw [← htrace_pow (2 * k) (by omega), traceSum_eq_extKloosterman p c (by omega)]
    rw [← norm_neg, heq]
    exact norm_extKloosterman_even_le p hp3 c hk
  have hα : ‖α‖ ≤ 𝒞         (p : ℝ) := hroot_le α β hprod_ab hbd_ab
  have hβ : ‖β‖ ≤ 𝒞         (p : ℝ) :=
    hroot_le β α (mul_comm β α ▸ hprod_ab) (fun k hk => by rw [add_comm]; exact hbd_ab k hk)
  calc ‖S‖ = ‖-(α + β)‖ := by rw [hsum_ab, neg_neg]
    _ = ‖α + β‖ := norm_neg _
    _ ≤ ‖α‖ + ‖β‖ := norm_add_le α β
    _ ≤ 2 * 𝒞         (p : ℝ) := by linarith

private lemma weil_prime_coprime (p : ℕ) [hp : Fact p.Prime] (a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    ‖kloosterman a b p‖ ≤ 2 * 𝒞         (p : ℝ) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  have ha0 : (a : ZMod p) ≠ 0 := fun h => ha ((𝒯                                 a p).mp h)
  by_cases hp2 : p = 2
  · subst hp2
    calc ‖kloosterman a b 2‖
        ≤ ∑ u : (ZMod 2)ˣ, ‖exponential 2 ((a : ZMod 2) * (u : ZMod 2) +
            (b : ZMod 2) * (u⁻¹ : (ZMod 2)ˣ))‖ := norm_sum_le _ _
      _ = (𝓏            (ZMod 2)ˣ : ℝ) := by simp only [norm_exponential, 𝓎               , 𝓊               , nsmul_eq_mul, mul_one]
      _ ≤ (2 : ℝ) := by
          exact_mod_cast (ĸ                            (Units.val : (ZMod 2)ˣ → ZMod 2)
            Units.val_injective).trans (le_of_eq (𝔑         2))
      _ ≤ 2 * 𝒞         (2 : ℝ) := by
          have : (1 : ℝ) ≤ 𝒞         (2 : ℝ) := by
            rw [← 𝓷            ]; exact 𝓌                 (by norm_num)
          linarith
  · have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
    by_cases hb0 : (b : ZMod p) = 0
    · have hram : kloosterman a b p = -1 := by
        unfold kloosterman
        simp only [hb0, zero_mul, add_zero]
        have htot := sum_exponential p (a : ZMod p)
        rw [if_neg ha0] at htot
        rw [← 𝔫                    _ _ (𝒦               (0 : ZMod p)), mul_zero,
          exponential_zero] at htot
        have hbij : ∑ u : (ZMod p)ˣ, exponential p ((a : ZMod p) * (u : ZMod p)) =
            ∑ x ∈ 𝒪.erase           (0 : ZMod p), exponential p ((a : ZMod p) * x) :=
          𝓘              (fun (u : (ZMod p)ˣ) _ => (u : ZMod p))
            (fun u _ => 𝓰.mpr                ⟨u.ne_zero, 𝒦               _⟩)
            (fun u₁ _ u₂ _ h => Units.ext h)
            (fun x hx => ⟨Units.mk0 x (𝓰.mp                hx).1, 𝒦               _, rfl⟩)
            (fun _ _ => rfl)
        rw [hbij]; linear_combination htot
      rw [hram, norm_neg, norm_one]
      have : (1 : ℝ) ≤ 𝒞         (p : ℝ) := by
        rw [← 𝓷            ]; exact 𝓌                 (by exact_mod_cast hp.out.pos)
      linarith
    · let ua : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha0
      let c : ZMod p := (a : ZMod p) * (b : ZMod p)
      have hc : c ≠ 0 := mul_ne_zero ha0 hb0
      have hrescale : kloosterman a b p =
          ∑ v : (ZMod p)ˣ, exponential p ((v : ZMod p) + c * (v⁻¹ : (ZMod p)ˣ)) := by
        unfold kloosterman
        symm
        refine (Equiv.sum_comp (Equiv.mulLeft ua)
          (fun v : (ZMod p)ˣ => exponential p ((v : ZMod p) + c * (v⁻¹ : (ZMod p)ˣ)))).symm.trans ?_
        refine 𝒢                rfl fun u _ => ?_
        congr 1
        have haua : (a : ZMod p) * ((ua⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := Units.mul_inv ua
        calc ((ua * u : (ZMod p)ˣ) : ZMod p) + c * (((ua * u)⁻¹ : (ZMod p)ˣ) : ZMod p)
            = (a : ZMod p) * (u : ZMod p) +
              ((a : ZMod p) * ((ua⁻¹ : (ZMod p)ˣ) : ZMod p)) *
                ((b : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
              simp only [Units.val_mul, mul_inv_rev, ua, c, Units.val_mk0]; ring
          _ = (a : ZMod p) * (u : ZMod p) + (b : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by
              rw [haua, one_mul]
      rw [hrescale]
      exact weil_prime_unit p hp3 c hc

end WeilPrime

/-! ### Section 3: Estermann prime-power bound and CRT multiplicativity -/

private lemma card_sq_eq_prime_pow_le (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (hm : 1 ≤ m)
    (c : ZMod (p ^ m)) :
    letI : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
    (𝒪.filter           (fun v : (ZMod (p ^ m))ˣ => (v : ZMod (p ^ m)) ^ 2 = c)).card ≤
      if p = 2 then (if m = 1 then 1 else if m = 2 then 2 else 4) else 2 := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  set S := 𝒪.filter           (fun v : (ZMod (p ^ m))ˣ => (v : ZMod (p ^ m)) ^ 2 = c)
  by_cases hS : S.Nonempty
  · rcases hS with ⟨v₀, hv₀⟩
    have hv₀_sq : (v₀ : ZMod (p ^ m)) ^ 2 = c := (𝒜.mp                 hv₀).2
    have hcop_v₀ : 𝒻           (v₀ : ZMod (p ^ m)).val p := by
      have h1 : IsUnit (v₀ : ZMod (p ^ m)) := v₀.isUnit
      have hcop_pm : 𝒻           (v₀ : ZMod (p ^ m)).val (p ^ m) :=
        (𝒩                         v₀)
      exact hcop_pm.coprime_dvd_right (dvd_pow_self p (by omega))
    by_cases hp2 : p = 2
    · subst hp2
      rw [if_pos rfl]
      by_cases hm1 : m = 1
      · subst hm1; rw [if_pos rfl]
        refine (𝕰                   _).trans ?_
        have : 𝓏            (ZMod (2 ^ 1))ˣ = 1 := by
          rw [𝓱                         , pow_one, 𝖊                 𝕟            ]
        omega
      · rw [if_neg hm1]
        by_cases hm2 : m = 2
        · subst hm2; rw [if_pos rfl]
          refine (𝕰                   _).trans ?_
          have : 𝓏            (ZMod (2 ^ 2))ˣ = 2 := by
            rw [𝓱                         , 𝕳                     𝕟             (by omega)]
            norm_num
          omega
        · rw [if_neg hm2]
          have hm3 : 3 ≤ m := by omega
          let half : ZMod (2 ^ m) := ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m))
          let T : Finset (ZMod (2 ^ m)) :=
            {(v₀ : ZMod (2 ^ m)), -(v₀ : ZMod (2 ^ m)),
             (v₀ : ZMod (2 ^ m)) + half, -(v₀ : ZMod (2 ^ m)) + half}
          have hsub : S.image (Units.val : (ZMod (2 ^ m))ˣ → ZMod (2 ^ m)) ⊆ T := by
            intro x hx
            rcases 𝓦.mp                hx with ⟨v, hv, rfl⟩
            have hsq : (v : ZMod (2 ^ m)) ^ 2 = (v₀ : ZMod (2 ^ m)) ^ 2 := by
              rw [(𝒜.mp                 hv).2, hv₀_sq]
            let a : ℤ := ((v : ZMod (2 ^ m)).val : ℤ)
            let b : ℤ := ((v₀ : ZMod (2 ^ m)).val : ℤ)
            have hdvd : ((2 : ℤ) ^ m) ∣ (a - b) * (a + b) := by
              change ((2 ^ m : ℕ) : ℤ) ∣ _
              rw [← 𝒯                                ]
              push_cast
              simp only [a, b, 𝔢               , 𝒬                    ]
              linear_combination hsq
            have hb_odd : ¬ (2 : ℤ) ∣ b := by
              intro h2
              have : 2 ∣ (v₀ : ZMod (2 ^ m)).val := 𝕠.mp             h2
              have := Ă           this (dvd_refl 2)
              rw [hcop_v₀.gcd_eq_one] at this; omega
            have hnot4 : ¬ ((4 : ℤ) ∣ (a - b) ∧ (4 : ℤ) ∣ (a + b)) := by
              rintro ⟨h1, h2⟩
              have h2b : (4 : ℤ) ∣ 2 * b := by
                have := dvd_sub h2 h1
                simpa [show (a + b) - (a - b) = 2 * b by ring] using this
              rcases h2b with ⟨q, hq⟩
              exact hb_odd ⟨q, by omega⟩
            have hhalf_dvd : ∀ d : ℤ, ((2 : ℤ) ^ (m - 1)) ∣ d →
                (d : ZMod (2 ^ m)) = 0 ∨ (d : ZMod (2 ^ m)) = half := fun d hd => by
              rcases hd with ⟨q, rfl⟩
              rcases Int.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · left
                rw [𝒯                                ]
                refine ⟨k, ?_⟩
                have : ((2 ^ m : ℕ) : ℤ) = (2 : ℤ) ^ (m - 1) * 2 := by
                  push_cast; rw [← pow_succ, show m - 1 + 1 = m by omega]
                rw [this]; ring
              · right
                have hdiff : ((((2 : ℤ) ^ (m - 1) * (2 * k + 1) : ℤ)) : ZMod (2 ^ m)) - half = 0 := by
                  dsimp [half]
                  have hpm : (2 : ℤ) ^ (m - 1) * 2 = ((2 ^ m : ℕ) : ℤ) := by
                    push_cast; rw [← pow_succ, show m - 1 + 1 = m by omega]
                  have heq : ((((2 : ℤ) ^ (m - 1) * (2 * k + 1) : ℤ)) : ZMod (2 ^ m)) -
                      ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) =
                      ((((2 ^ m : ℕ) : ℤ) * k : ℤ) : ZMod (2 ^ m)) := by
                    rw [← hpm]; push_cast; ring
                  rw [heq, 𝒯                                ]
                  exact dvd_mul_right _ _
                exact sub_eq_zero.mp hdiff
            have h2dvd_each : ¬ (4 : ℤ) ∣ (a - b) → ((2 : ℤ) ^ (m - 1)) ∣ (a + b) := fun hn4 => by
              by_cases h2 : (2 : ℤ) ∣ (a - b)
              · rcases h2 with ⟨k, hk⟩
                have hk_odd : IsCoprime k ((2 : ℤ) ^ (m - 1)) := by
                  refine IsCoprime.pow_right ?_
                  have hnd : ¬ (2 : ℤ) ∣ k := fun ⟨l, hl⟩ => hn4 ⟨l, by rw [hk, hl]; ring⟩
                  exact (Prime.coprime_iff_not_dvd 𝔳            ).mpr hnd |>.symm
                have hd2 : (2 : ℤ) * (2 : ℤ) ^ (m - 1) ∣ (2 : ℤ) * (k * (a + b)) := by
                  have hpm : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
                    rw [← pow_succ', show m - 1 + 1 = m by omega]
                  rw [← hpm, show 2 * (k * (a + b)) = (a - b) * (a + b) by rw [hk]; ring]
                  exact hdvd
                exact hk_odd.symm.dvd_of_dvd_mul_left (mul_dvd_mul_iff_left (by norm_num) |>.mp hd2)
              · have hcop : IsCoprime (a - b) ((2 : ℤ) ^ m) :=
                  ((Prime.coprime_iff_not_dvd 𝔳            ).mpr h2).symm.pow_right
                exact (pow_dvd_pow 2 (𝔧          m 1)).trans (hcop.symm.dvd_of_dvd_mul_left hdvd)
            have h2dvd_sym : ¬ (4 : ℤ) ∣ (a + b) → ((2 : ℤ) ^ (m - 1)) ∣ (a - b) := fun hn4 => by
              rw [mul_comm] at hdvd
              by_cases h2 : (2 : ℤ) ∣ (a + b)
              · rcases h2 with ⟨k, hk⟩
                have hnd : ¬ (2 : ℤ) ∣ k := fun ⟨l, hl⟩ => hn4 ⟨l, by rw [hk, hl]; ring⟩
                have hk_odd : IsCoprime ((2 : ℤ) ^ (m - 1)) k :=
                  ((Prime.coprime_iff_not_dvd 𝔳            ).mpr hnd).pow_left
                have hd2 : (2 : ℤ) * (2 : ℤ) ^ (m - 1) ∣ (2 : ℤ) * (k * (a - b)) := by
                  have hpm : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
                    rw [← pow_succ', show m - 1 + 1 = m by omega]
                  rw [← hpm, show 2 * (k * (a - b)) = (a + b) * (a - b) by rw [hk]; ring]
                  exact hdvd
                exact hk_odd.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (by norm_num)).mp hd2)
              · have hcop : IsCoprime ((2 : ℤ) ^ m) (a + b) :=
                  ((Prime.coprime_iff_not_dvd 𝔳            ).mpr h2).pow_left
                exact (pow_dvd_pow 2 (𝔧          m 1)).trans (hcop.dvd_of_dvd_mul_left hdvd)
            have ha_cast : (a : ZMod (2 ^ m)) = (v : ZMod (2 ^ m)) := by simp [a]
            have hb_cast : (b : ZMod (2 ^ m)) = (v₀ : ZMod (2 ^ m)) := by simp [b]
            simp only [T, 𝓫                , 𝓣                   ]
            by_cases h4 : (4 : ℤ) ∣ (a - b)
            · have hn4 : ¬ (4 : ℤ) ∣ (a + b) := fun h => hnot4 ⟨h4, h⟩
              rcases hhalf_dvd (a - b) (h2dvd_sym hn4) with h0 | hh
              · rw [𝕭           , ha_cast, hb_cast] at h0
                exact Or.inl (sub_eq_zero.mp h0)
              · rw [𝕭           , ha_cast, hb_cast] at hh
                exact Or.inr (Or.inr (Or.inl (by linear_combination hh)))
            · rcases hhalf_dvd (a + b) (h2dvd_each h4) with h0 | hh
              · rw [𝕀           , ha_cast, hb_cast] at h0
                exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h0))
              · rw [𝕀           , ha_cast, hb_cast] at hh
                exact Or.inr (Or.inr (Or.inr (by linear_combination hh)))
          calc S.card = (S.image (Units.val : (ZMod (2 ^ m))ˣ → ZMod (2 ^ m))).card :=
                (𝓧                              _ Units.val_injective).symm
            _ ≤ T.card := 𝔅                   hsub
            _ ≤ 4 := (𝓿                     _ _).trans (𝖐               
                ((𝓿                     _ _).trans (𝖐               
                  ((𝓿                     _ _).trans (by simp)))))
    · rw [if_neg hp2]
      have hp_odd : ¬ 2 ∣ p := fun h2 =>
        hp2 ((hp.out.eq_one_or_self_of_dvd 2 h2).resolve_left (by omega)).symm
      let T : Finset (ZMod (p ^ m)) := {(v₀ : ZMod (p ^ m)), -(v₀ : ZMod (p ^ m))}
      have hsub : S.image (Units.val : (ZMod (p ^ m))ˣ → ZMod (p ^ m)) ⊆ T := by
        intro x hx
        rcases 𝓦.mp                hx with ⟨v, hv, rfl⟩
        have hsq : (v : ZMod (p ^ m)) ^ 2 = (v₀ : ZMod (p ^ m)) ^ 2 := by
          rw [(𝒜.mp                 hv).2, hv₀_sq]
        let a : ℤ := ((v : ZMod (p ^ m)).val : ℤ)
        let b : ℤ := ((v₀ : ZMod (p ^ m)).val : ℤ)
        have hdvd : ((p : ℤ) ^ m) ∣ (a - b) * (a + b) := by
          change ((p ^ m : ℕ) : ℤ) ∣ _
          rw [← 𝒯                                ]
          push_cast; simp only [a, b, 𝔢               , 𝒬                    ]
          linear_combination hsq
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
        have hnot_both : ¬ ((p : ℤ) ∣ (a - b) ∧ (p : ℤ) ∣ (a + b)) := by
          rintro ⟨h1, h2⟩
          have h2b : (p : ℤ) ∣ 2 * b := by
            simpa [show (a + b) - (a - b) = 2 * b by ring] using dvd_sub h2 h1
          rcases hp_int.dvd_or_dvd h2b with h2p | hpb
          · have hp2 : p ≤ 2 := 𝔱             (by omega) (𝕠.mp             h2p)
            have hpeq : p = 2 := le_antisymm hp2 hp.out.two_le
            exact hp_odd ⟨1, by omega⟩
          · have hpb' : p ∣ (v₀ : ZMod (p ^ m)).val := 𝕠.mp             hpb
            exact hp.out.not_dvd_one (hcop_v₀.gcd_eq_one ▸ Ă           hpb' (dvd_refl p))
        simp only [T, 𝓫                , 𝓣                   ]
        by_cases h1 : (p : ℤ) ∣ (a - b)
        · have h2 : ¬ (p : ℤ) ∣ (a + b) := fun h => hnot_both ⟨h1, h⟩
          have hcop : IsCoprime ((p : ℤ) ^ m) (a + b) :=
            ((Prime.coprime_iff_not_dvd hp_int).mpr h2).pow_left
          rw [mul_comm] at hdvd
          have hd : ((p : ℤ) ^ m) ∣ (a - b) := hcop.dvd_of_dvd_mul_left hdvd
          have hz : ((a - b : ℤ) : ZMod (p ^ m)) = 0 :=
            (𝒯                                 _ _).mpr (by simpa using hd)
          simp only [𝕭           , a, b, 𝔢               , 𝒬                    ] at hz
          exact Or.inl (sub_eq_zero.mp hz)
        · have hcop : IsCoprime ((p : ℤ) ^ m) (a - b) :=
            ((Prime.coprime_iff_not_dvd hp_int).mpr h1).pow_left
          have hd : ((p : ℤ) ^ m) ∣ (a + b) := hcop.dvd_of_dvd_mul_left hdvd
          have hz : ((a + b : ℤ) : ZMod (p ^ m)) = 0 :=
            (𝒯                                 _ _).mpr (by simpa using hd)
          simp only [𝕀           , a, b, 𝔢               , 𝒬                    ] at hz
          exact Or.inr (eq_neg_of_add_eq_zero_left hz)
      calc S.card = (S.image (Units.val : (ZMod (p ^ m))ˣ → ZMod (p ^ m))).card :=
            (𝓧                              _ Units.val_injective).symm
        _ ≤ T.card := 𝔅                   hsub
        _ ≤ 2 := (𝓿                     _ _).trans (by simp)
  · rw [Ŗ.mp                                hS, Finset.card_empty]
    split_ifs <;> omega

private lemma norm_quad_gauss_sum (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (α β : ZMod p) (hα : α ≠ 0) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    ‖∑ z : ZMod p, exponential p (α * z ^ 2 + β * z)‖ = 𝒞         (p : ℝ) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (𝒷                        2 p).mp h0
    have := 𝔱             (by omega) hd; omega
  set G : ℂ := ∑ z : ZMod p, exponential p (α * z ^ 2 + β * z)
  have hconj : ∀ x : ZMod p, starRingEnd ℂ (exponential p x) = exponential p (-x) := fun x => by
    have h1 : exponential p x * starRingEnd ℂ (exponential p x) = 1 := by
      rw [𝕾               , 𝕎                        , norm_exponential]; simp
    have h2 : exponential p x * exponential p (-x) = 1 := by
      rw [← exponential_add, add_neg_cancel, exponential_zero]
    exact mul_left_cancel₀ (fun h0 => by have := norm_exponential p x; simp [h0] at this)
      (h1.trans h2.symm)
  have hGsq : (‖G‖ : ℂ) ^ 2 = (p : ℂ) := by
    have hnorm : (‖G‖ : ℂ) ^ 2 = G * starRingEnd ℂ G := by
      rw [𝕾               , 𝕎                        ]; push_cast; rfl
    rw [hnorm]
    dsimp [G]
    rw [map_sum, 𝓗             ]
    simp_rw [𝒲             , hconj, ← exponential_add]
    have hsub : ∑ x : ZMod p, ∑ y : ZMod p,
        exponential p (α * x ^ 2 + β * x + -(α * y ^ 2 + β * y)) =
        ∑ h : ZMod p, ∑ y : ZMod p,
          exponential p (α * (y + h) ^ 2 + β * (y + h) + -(α * y ^ 2 + β * y)) := by
      rw [𝓩              ]
      conv_rhs => rw [𝓩              ]
      refine 𝒢                rfl fun y _ =>
        (Equiv.sum_comp (Equiv.addLeft y) (fun x =>
          exponential p (α * x ^ 2 + β * x + -(α * y ^ 2 + β * y)))).symm
    rw [hsub]
    have hsimp : ∀ h : ZMod p,
        ∑ y : ZMod p, exponential p (α * (y + h) ^ 2 + β * (y + h) + -(α * y ^ 2 + β * y)) =
        exponential p (α * h ^ 2 + β * h) *
          ∑ y : ZMod p, exponential p ((2 * α * h) * y) := fun h => by
      rw [𝒲             ]
      refine 𝒢                rfl fun y _ => ?_
      rw [← exponential_add]; congr 1; ring
    simp_rw [hsimp, sum_exponential]
    rw [𝓃                    (0 : ZMod p)]
    · simp [exponential_zero]
    · intro h _ hh0
      rw [if_neg (mul_ne_zero (mul_ne_zero h2nz hα) hh0), mul_zero]
    · intro h; exact absurd (𝒦               0) h
  have hreal : ‖G‖ ^ 2 = (p : ℝ) := 𝕏                        (by push_cast; exact hGsq)
  rw [← 𝖘            (norm_nonneg G), hreal]

private lemma exp_prime_pow_shift (p : ℕ) [hp : Fact p.Prime] {r s : ℕ} (hs : s ≤ r) (x : ℤ) :
    letI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
    let : NeZero (p ^ (r - s)) := ⟨pow_ne_zero (r - s) hp.out.ne_zero⟩
    exponential (p ^ r) ((((p ^ s : ℕ) : ℤ) * x : ℤ) : ZMod (p ^ r)) =
      exponential (p ^ (r - s)) (x : ZMod (p ^ (r - s))) := by
  let : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  let : NeZero (p ^ (r - s)) := ⟨pow_ne_zero (r - s) hp.out.ne_zero⟩
  rw [exp_zmod_eq_int, exp_zmod_eq_int]
  congr 2
  have hpr : (p : ℝ) ^ r = (p : ℝ) ^ s * (p : ℝ) ^ (r - s) := by
    rw [← pow_add, 𝔚                 hs]
  have hps_nz : (p : ℝ) ^ s ≠ 0 := pow_ne_zero s (𝓵.mpr                hp.out.ne_zero)
  have hprs_nz : (p : ℝ) ^ (r - s) ≠ 0 := pow_ne_zero _ (𝓵.mpr                hp.out.ne_zero)
  have hreal : 2 * Real.pi * ((p : ℝ) ^ s * (x : ℝ)) / (p : ℝ) ^ r =
      2 * Real.pi * (x : ℝ) / (p : ℝ) ^ (r - s) := by
    rw [hpr]; field_simp
  push_cast; exact_mod_cast hreal

private lemma units_lift_bij (p : ℕ) [hp : Fact p.Prime] {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (f : (ZMod (p ^ r))ˣ → ℂ) :
    letI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
    let : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
    let : NeZero (p ^ (r - k)) := ⟨pow_ne_zero (r - k) hp.out.ne_zero⟩
    ∑ u : (ZMod (p ^ r))ˣ, f u =
      ∑ v : (ZMod (p ^ k))ˣ, ∑ y : ZMod (p ^ (r - k)),
        let uval : ZMod (p ^ r) :=
          ((v : ZMod (p ^ k)).val : ZMod (p ^ r)) *
            (1 + ((p ^ k : ℕ) : ZMod (p ^ r)) * (y.val : ZMod (p ^ r)))
        if hu : IsUnit uval then f hu.unit else 0 := by
  let : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  let : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  let : NeZero (p ^ (r - k)) := ⟨pow_ne_zero (r - k) hp.out.ne_zero⟩
  dsimp only
  have hmk_unit : ∀ (v : (ZMod (p ^ k))ˣ) (y : ZMod (p ^ (r - k))),
      IsUnit (((v : ZMod (p ^ k)).val : ZMod (p ^ r)) *
        (1 + ((p ^ k : ℕ) : ZMod (p ^ r)) * (y.val : ZMod (p ^ r)))) := fun v y => by
    have hv_cop : 𝒻           (v : ZMod (p ^ k)).val p :=
      (𝒩                         v).coprime_dvd_right (dvd_pow_self p (by omega))
    have hv_u : IsUnit ((v : ZMod (p ^ k)).val : ZMod (p ^ r)) :=
      (𝓑                       _ _).mpr (hv_cop.pow_right r)
    have hnil : IsNilpotent (((p ^ k : ℕ) : ZMod (p ^ r)) * (y.val : ZMod (p ^ r))) := by
      refine ⟨r, ?_⟩
      rw [mul_pow, ← 𝔒           , ← pow_mul]
      have hdvd : p ^ r ∣ p ^ (k * r) := pow_dvd_pow p (by nlinarith)
      rw [(𝒷                        _ _).mpr hdvd, zero_mul]
    exact hv_u.mul hnil.isUnit_one_add
  symm
  rw [← 𝕚                     ]
  refine 𝓘             
    (fun q _ => (hmk_unit q.1 q.2).unit)
    (fun _ _ => 𝒦               _)
    (fun q₁ _ q₂ _ heq => by
      have hval : ((q₁.1 : ZMod (p ^ k)).val : ZMod (p ^ r)) *
          (1 + ((p ^ k : ℕ) : ZMod (p ^ r)) * (q₁.2.val : ZMod (p ^ r))) =
          ((q₂.1 : ZMod (p ^ k)).val : ZMod (p ^ r)) *
          (1 + ((p ^ k : ℕ) : ZMod (p ^ r)) * (q₂.2.val : ZMod (p ^ r))) := by
        simpa using congrArg (Units.val : (ZMod (p ^ r))ˣ → ZMod (p ^ r)) heq
      have hcast := congrArg (𝒥            (pow_dvd_pow p hkr) (ZMod (p ^ k))) hval
      simp only [map_mul, map_add, map_one, map_natCast, 𝓭                , zero_mul,
        add_zero, mul_one, 𝒬                    ] at hcast
      have hv_eq : q₁.1 = q₂.1 := Units.ext hcast
      rcases q₁ with ⟨v₁, y₁⟩; rcases q₂ with ⟨v₂, y₂⟩
      simp only at hv_eq hval
      subst hv_eq
      have hv_cop : 𝒻           (v₁ : ZMod (p ^ k)).val (p ^ r) :=
        ((𝒩                         v₁).coprime_dvd_right (dvd_pow_self p (by omega))).pow_right r
      have hv_u : IsUnit ((v₁ : ZMod (p ^ k)).val : ZMod (p ^ r)) :=
        (𝓑                       _ _).mpr hv_cop
      have h1 := hv_u.mul_left_cancel hval
      have h2 : ((p ^ k : ℕ) : ZMod (p ^ r)) * ((y₁.val : ZMod (p ^ r)) - (y₂.val : ZMod (p ^ r))) = 0 := by
        linear_combination h1
      have hdvd : (p ^ r : ℤ) ∣ (p ^ k : ℤ) * ((y₁.val : ℤ) - (y₂.val : ℤ)) := by
        change ((p ^ r : ℕ) : ℤ) ∣ _
        rw [← 𝒯                                ]; push_cast; simpa using h2
      have hdvd' : (p : ℤ) ^ k * (p : ℤ) ^ (r - k) ∣ (p : ℤ) ^ k * ((y₁.val : ℤ) - (y₂.val : ℤ)) := by
        rwa [← pow_add, 𝔚                 hkr]
      have hd2 : (p : ℤ) ^ (r - k) ∣ ((y₁.val : ℤ) - (y₂.val : ℤ)) :=
        (mul_dvd_mul_iff_left (pow_ne_zero k (𝓵.mpr                hp.out.ne_zero))).mp hdvd'
      have hyz : (y₁ : ZMod (p ^ (r - k))) = y₂ := by
        have := (𝔰                                   (y₂.val : ℤ) (y₁.val : ℤ) (p ^ (r - k))).mpr hd2
        simpa using this.symm
      exact Prod.ext rfl hyz)
    (fun u _ => by
      let proj : (ZMod (p ^ r))ˣ →* (ZMod (p ^ k))ˣ :=
        Units.map (𝒥            (pow_dvd_pow p hkr) (ZMod (p ^ k))).toMonoidHom
      let v : (ZMod (p ^ k))ˣ := proj u
      have hv_cop : 𝒻           (v : ZMod (p ^ k)).val (p ^ r) :=
        ((𝒩                         v).coprime_dvd_right (dvd_pow_self p (by omega))).pow_right r
      let uv : (ZMod (p ^ r))ˣ := 𝒽                  _ hv_cop
      let w : ZMod (p ^ r) := ((uv⁻¹ * u : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) - 1
      have hw_mod : 𝒥            (pow_dvd_pow p hkr) (ZMod (p ^ k)) w = 0 := by
        have huv : 𝒥            (pow_dvd_pow p hkr) (ZMod (p ^ k)) (uv : ZMod (p ^ r)) =
            (v : ZMod (p ^ k)) := by
          simp [uv, 𝓪                     ]
        have hu_c : 𝒥            (pow_dvd_pow p hkr) (ZMod (p ^ k)) (u : ZMod (p ^ r)) =
            (v : ZMod (p ^ k)) := rfl
        have hinv : 𝒥            (pow_dvd_pow p hkr) (ZMod (p ^ k)) ((uv⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) =
            ((v⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) := by
          refine v.isUnit.mul_left_cancel ?_
          rw [← huv, ← map_mul, Units.mul_inv, map_one, huv, Units.mul_inv]
        simp [w, map_sub, map_mul, map_one, hinv, hu_c]
      have hdvd_w : p ^ k ∣ w.val := by
        rw [← 𝒷                       ]
        simpa using hw_mod
      let y : ZMod (p ^ (r - k)) := ((w.val / p ^ k : ℕ) : ZMod (p ^ (r - k)))
      have hy_eq : y.val = w.val / p ^ k := by
        apply 𝓼                     
        have hlt : w.val < p ^ k * p ^ (r - k) := by
          rw [← pow_add, 𝔚                 hkr]; exact w.val_lt
        exact 𝕺                    hlt
      refine ⟨(v, y), 𝒦               _, ?_⟩
      ext
      change ((v : ZMod (p ^ k)).val : ZMod (p ^ r)) *
        (1 + ((p ^ k : ℕ) : ZMod (p ^ r)) * (y.val : ZMod (p ^ r))) = (u : ZMod (p ^ r))
      rw [hy_eq, ← 𝓉           , 𝔯                   hdvd_w, 𝒬                    ]
      have : 1 + w = ((uv⁻¹ * u : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) := by dsimp [w]; ring
      rw [this]
      change (uv : ZMod (p ^ r)) * (((uv⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * (u : ZMod (p ^ r))) = _
      rw [← mul_assoc, Units.mul_inv, one_mul])
    (fun q _ => dif_pos (hmk_unit q.1 q.2))

private lemma estermann_odd_prime_odd_pow (p : ℕ) [hp : Fact p.Prime] (hp_two : p ≠ 2)
    {m : ℕ} (hm1 : 1 ≤ m) (a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) (ua : (ZMod (p ^ m))ˣ)
    (hua : (ua : ZMod (p ^ m)) = (a : ZMod (p ^ m))) :
    letI : NeZero (p ^ (2 * m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    letI : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    letI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    let c : ZMod (p ^ m) := ((ua⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (b : ZMod (p ^ m))
    ((p ^ m : ℕ) : ℝ) * ‖∑ v ∈ 𝒪.filter           (fun v : (ZMod (p ^ (m + 1)))ˣ =>
        (𝒥            (pow_dvd_pow p (𝒸           m)) (ZMod (p ^ m))
          (v : ZMod (p ^ (m + 1)))) ^ 2 = c),
        let hv_cop : 𝒻           (v : ZMod (p ^ (m + 1))).val (p ^ (2 * m + 1)) :=
          ((𝒩                         v).coprime_dvd_right
            (dvd_pow_self p (by omega))).pow_right _
        let uv : (ZMod (p ^ (2 * m + 1)))ˣ := 𝒽                  _ hv_cop
        exponential (p ^ (2 * m + 1))
          ((a : ZMod (p ^ (2 * m + 1))) * (uv : ZMod (p ^ (2 * m + 1))) +
           (b : ZMod (p ^ (2 * m + 1))) *
             ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))))‖ ≤
      ((2 * m + 1 + 1 : ℕ) : ℝ) * (((p ^ m : ℕ) : ℝ) * 𝒞         (p : ℝ)) := by
  let : NeZero (p ^ (2 * m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  intro c
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  let R := 𝒪.filter           (fun v₀ : (ZMod (p ^ m))ˣ => (v₀ : ZMod (p ^ m)) ^ 2 = c)
  have hR_le : R.card ≤ 2 := by
    have := card_sq_eq_prime_pow_le p m hm1 c
    rwa [if_neg hp_two] at this
  have hrewrite : (∑ v ∈ 𝒪.filter           (fun v : (ZMod (p ^ (m + 1)))ˣ =>
        (𝒥            (pow_dvd_pow p (𝒸           m)) (ZMod (p ^ m))
          (v : ZMod (p ^ (m + 1)))) ^ 2 = c),
        let hv_cop : 𝒻           (v : ZMod (p ^ (m + 1))).val (p ^ (2 * m + 1)) :=
          ((𝒩                         v).coprime_dvd_right
            (dvd_pow_self p (by omega))).pow_right _
        let uv : (ZMod (p ^ (2 * m + 1)))ˣ := 𝒽                  _ hv_cop
        exponential (p ^ (2 * m + 1))
          ((a : ZMod (p ^ (2 * m + 1))) * (uv : ZMod (p ^ (2 * m + 1))) +
           (b : ZMod (p ^ (2 * m + 1))) *
             ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))))) =
      ∑ v₀ ∈ R, ∑ z : ZMod p,
        let hv0_cop : 𝒻           (v₀ : ZMod (p ^ m)).val (p ^ (2 * m + 1)) :=
          ((𝒩                         v₀).coprime_dvd_right
            (dvd_pow_self p (by omega))).pow_right _
        let uv0 : (ZMod (p ^ (2 * m + 1)))ˣ := 𝒽                  _ hv0_cop
        exponential (p ^ (2 * m + 1))
          ((a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) *
            (1 + ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1)))) +
           (b : ZMod (p ^ (2 * m + 1))) *
            ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
            (1 - ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1))) +
             ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) *
               (z.val : ZMod (p ^ (2 * m + 1))) ^ 2)) := by
    rw [𝓹                ]
    have hl := units_lift_bij p hm1 (𝒸           m) (fun v : (ZMod (p ^ (m + 1)))ˣ =>
      if (𝒥            (pow_dvd_pow p (𝒸           m)) (ZMod (p ^ m))
        (v : ZMod (p ^ (m + 1)))) ^ 2 = c then
        let hv_cop : 𝒻           (v : ZMod (p ^ (m + 1))).val (p ^ (2 * m + 1)) :=
          ((𝒩                         v).coprime_dvd_right
            (dvd_pow_self p (by omega))).pow_right _
        let uv : (ZMod (p ^ (2 * m + 1)))ˣ := 𝒽                  _ hv_cop
        exponential (p ^ (2 * m + 1))
          ((a : ZMod (p ^ (2 * m + 1))) * (uv : ZMod (p ^ (2 * m + 1))) +
           (b : ZMod (p ^ (2 * m + 1))) *
             ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))))
      else 0)
    rw [hl]
    have hsub_p : m + 1 - m = 1 := by omega
    rw [𝓹                ]
    refine 𝒢                rfl fun v₀ _ => ?_
    have hcast_eq : ∀ z : ZMod (p ^ (m + 1 - m)),
        let uval : ZMod (p ^ (m + 1)) :=
          ((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (m + 1))) *
            (1 + ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) * (z.val : ZMod (p ^ (m + 1))))
        ∃ hu : IsUnit uval,
          𝒥            (pow_dvd_pow p (𝒸           m)) (ZMod (p ^ m))
            (hu.unit : ZMod (p ^ (m + 1))) = (v₀ : ZMod (p ^ m)) := fun z => by
      have hv0_c : 𝒻           (v₀ : ZMod (p ^ m)).val (p ^ (m + 1)) :=
        ((𝒩                         v₀).coprime_dvd_right
          (dvd_pow_self p (by omega))).pow_right _
      have hu1 : IsUnit (((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (m + 1)))) :=
        (𝓑                       _ _).mpr hv0_c
      have hnil : IsNilpotent (((p ^ m : ℕ) : ZMod (p ^ (m + 1))) *
          (z.val : ZMod (p ^ (m + 1)))) := by
        refine ⟨2, ?_⟩
        rw [mul_pow, ← 𝔒           , ← pow_mul,
          (𝒷                        _ _).mpr (pow_dvd_pow p (by omega)), zero_mul]
      refine ⟨hu1.mul hnil.isUnit_one_add, ?_⟩
      change 𝒥            _ _ (((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (m + 1))) *
        (1 + ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) * (z.val : ZMod (p ^ (m + 1))))) = _
      rw [map_mul, map_add, map_one, map_mul, map_natCast, map_natCast,
        𝓭                , zero_mul, add_zero, mul_one, 𝒬                    ]
    by_cases hv₀ : (v₀ : ZMod (p ^ m)) ^ 2 = c
    · rw [if_pos hv₀]
      let eZ : ZMod (p ^ (m + 1 - m)) ≃ ZMod p :=
        (𝕹                   (by rw [hsub_p, pow_one])).toEquiv
      refine 𝓘              (fun z _ => eZ z) (fun _ _ => 𝒦               _)
        (fun z₁ _ z₂ _ h => eZ.injective h)
        (fun w _ => ⟨eZ.symm w, 𝒦               _, eZ.apply_symm_apply w⟩)
        (fun z _ => ?_)
      rcases hcast_eq z with ⟨hu, huc⟩
      rw [dif_pos hu, if_pos (by rw [huc, hv₀])]
      have hzval : (eZ z).val = z.val := by
        have hcongr : ∀ {k l : ℕ} (hkl : k = l) (x : ZMod k),
            (𝕹                   hkl x).val = x.val := by
          intro k l hkl x; subst hkl; simp only [ZMod.ringEquivCongr_refl, RingEquiv.refl_apply]
        exact hcongr (by rw [hsub_p, pow_one]) z
      have hv0_cop : 𝒻           (v₀ : ZMod (p ^ m)).val (p ^ (2 * m + 1)) :=
        ((𝒩                         v₀).coprime_dvd_right
          (dvd_pow_self p (by omega))).pow_right _
      let uv0 : (ZMod (p ^ (2 * m + 1)))ˣ := 𝒽                  _ hv0_cop
      have hv_cop : 𝒻           (hu.unit : ZMod (p ^ (m + 1))).val (p ^ (2 * m + 1)) :=
        ((𝒩                         hu.unit).coprime_dvd_right
          (dvd_pow_self p (by omega))).pow_right _
      let uv : (ZMod (p ^ (2 * m + 1)))ˣ := 𝒽                  _ hv_cop
      have hmod_m1 : ((hu.unit : ZMod (p ^ (m + 1))).val : ℤ) ≡
          ((v₀ : ZMod (p ^ m)).val : ℤ) * (1 + (p ^ m : ℤ) * (z.val : ℤ))
          [ZMOD (p ^ (m + 1) : ℤ)] := by
        change _ ≡ _ [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)]
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        simp only [𝒬                    ]
        rfl
      rcases hmod_m1.symm.dvd with ⟨q, hq⟩
      set pm : ZMod (p ^ (2 * m + 1)) := ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1)))
      set pm1 : ZMod (p ^ (2 * m + 1)) := ((p ^ (m + 1) : ℕ) : ZMod (p ^ (2 * m + 1)))
      set zv : ZMod (p ^ (2 * m + 1)) := (z.val : ZMod (p ^ (2 * m + 1)))
      set t : ZMod (p ^ (2 * m + 1)) :=
        pm * zv + pm1 * (q : ZMod (p ^ (2 * m + 1))) *
          ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))
      have huv_eq : (uv : ZMod (p ^ (2 * m + 1))) = (uv0 : ZMod (p ^ (2 * m + 1))) * (1 + t) := by
        have hq' : ((hu.unit : ZMod (p ^ (m + 1))).val : ZMod (p ^ (2 * m + 1))) =
            ((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (2 * m + 1))) * (1 + pm * zv) +
            pm1 * (q : ZMod (p ^ (2 * m + 1))) := by
          have := congrArg (ī        : ℤ → ZMod (p ^ (2 * m + 1))) hq
          push_cast [pm, pm1, zv] at this ⊢
          linear_combination this
        change ((hu.unit : ZMod (p ^ (m + 1))).val : ZMod (p ^ (2 * m + 1))) = _
        rw [hq']
        have huv0_v : ((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (2 * m + 1))) =
            (uv0 : ZMod (p ^ (2 * m + 1))) := rfl
        have hmul : (uv0 : ZMod (p ^ (2 * m + 1))) *
            ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) = 1 :=
          Units.mul_inv uv0
        dsimp [t]; rw [huv0_v]
        linear_combination -pm1 * (q : ZMod (p ^ (2 * m + 1))) * hmul
      have ht_sq : t ^ 2 = ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) * zv ^ 2 := by
        have h1 : pm * pm1 = 0 := by
          dsimp [pm, pm1]; rw [← 𝓉           , ← pow_add, show m + (m + 1) = 2 * m + 1 by omega, 𝓭                ]
        have h2 : pm1 * pm1 = 0 := by
          dsimp [pm1]; rw [← 𝓉           , ← pow_add,
            (𝒷                        _ _).mpr (pow_dvd_pow p (by omega))]
        have h3 : pm * pm = ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) := by
          dsimp [pm]; rw [← 𝓉           , ← pow_add, ← two_mul]
        set r0 : ZMod (p ^ (2 * m + 1)) := (q : ZMod (p ^ (2 * m + 1))) *
          ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))
        have hexp : (pm * zv + pm1 * r0) ^ 2 =
            (pm * pm) * zv ^ 2 + (pm * pm1) * (2 * zv * r0) + (pm1 * pm1) * r0 ^ 2 := by ring
        have hteq : t = pm * zv + pm1 * r0 := by dsimp [t, r0]; ring
        rw [hteq, hexp, h1, h2, h3]; ring
      have ht_cube : t ^ 3 = 0 := by
        have h3eq : t ^ 3 = t ^ 2 * t := by ring
        rw [h3eq, ht_sq]
        have h1 : ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) * pm = 0 := by
          dsimp [pm]; rw [← 𝓉           , ← pow_add,
            (𝒷                        _ _).mpr (pow_dvd_pow p (by omega))]
        have h2 : ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) * pm1 = 0 := by
          dsimp [pm1]; rw [← 𝓉           , ← pow_add,
            (𝒷                        _ _).mpr (pow_dvd_pow p (by omega))]
        set p2m : ZMod (p ^ (2 * m + 1)) := ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1)))
        set r0 : ZMod (p ^ (2 * m + 1)) := (q : ZMod (p ^ (2 * m + 1))) *
          ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))
        have hteq : t = pm * zv + pm1 * r0 := by dsimp [t, r0]; ring
        rw [hteq]
        have hexp : p2m * zv ^ 2 * (pm * zv + pm1 * r0) =
            (p2m * pm) * zv ^ 3 + (p2m * pm1) * (zv ^ 2 * r0) := by ring
        rw [hexp, h1, h2]; ring
      have huv_inv : ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) =
          ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
            (1 - t + t ^ 2) := by
        refine uv.isUnit.mul_left_cancel ?_
        rw [Units.mul_inv, huv_eq]
        symm
        have hmul : (uv0 : ZMod (p ^ (2 * m + 1))) *
            ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) = 1 :=
          Units.mul_inv uv0
        calc (uv0 : ZMod (p ^ (2 * m + 1))) * (1 + t) *
            (((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) * (1 - t + t ^ 2))
            = ((uv0 : ZMod (p ^ (2 * m + 1))) *
                ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) *
                (1 + t ^ 3) := by ring
          _ = 1 := by rw [hmul, ht_cube]; ring
      have hq_cancel :
          ((a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) -
           (b : ZMod (p ^ (2 * m + 1))) *
             ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) * pm1 = 0 := by
        let d_int : ℤ := a * ((v₀ : ZMod (p ^ m)).val : ℤ) -
          b * (((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val : ℤ)
        have hd_dvd : (p ^ m : ℤ) ∣ d_int := by
          change ((p ^ m : ℕ) : ℤ) ∣ _
          rw [← 𝒯                                ]
          have hinv_m : ((((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) :
              ZMod (p ^ (2 * m + 1))).val : ℕ) : ZMod (p ^ m)) =
              ((v₀⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := by
            refine v₀.isUnit.mul_left_cancel ?_
            have h1 := congrArg (𝒥            (pow_dvd_pow p (show m ≤ 2 * m + 1 by omega))
              (ZMod (p ^ m))) (Units.mul_inv uv0)
            rw [map_mul, map_one] at h1
            have hc0 : 𝒥            (pow_dvd_pow p (show m ≤ 2 * m + 1 by omega)) (ZMod (p ^ m))
                (uv0 : ZMod (p ^ (2 * m + 1))) = (v₀ : ZMod (p ^ m)) := by
              change 𝒥            _ _ ((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (2 * m + 1))) = _
              rw [map_natCast, 𝒬                    ]
            have hc1 : 𝒥            (pow_dvd_pow p (show m ≤ 2 * m + 1 by omega)) (ZMod (p ^ m))
                ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) =
                ((((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val : ℕ) :
                  ZMod (p ^ m)) := by
              conv_lhs => rw [← 𝒬                     ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) :
                ZMod (p ^ (2 * m + 1)))]
              rw [map_natCast]
            rw [hc0, hc1] at h1
            rw [h1, Units.mul_inv]
          have h1 : (a : ZMod (p ^ m)) * (v₀ : ZMod (p ^ m)) ^ 2 = (b : ZMod (p ^ m)) := by
            rw [← hua, hv₀]; dsimp [c]; rw [← mul_assoc, Units.mul_inv, one_mul]
          have h2 := congrArg (· * ((v₀⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) h1
          simp only [sq, mul_assoc, Units.mul_inv, mul_one] at h2
          dsimp [d_int]; push_cast
          simp only [𝒬                    , hinv_m]
          exact sub_eq_zero.mpr h2
        rcases hd_dvd with ⟨k, hk⟩
        have hd_cast : (d_int : ZMod (p ^ (2 * m + 1))) =
            (a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) -
            (b : ZMod (p ^ (2 * m + 1))) *
              ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) := by
          have : (uv0 : ZMod (p ^ (2 * m + 1))) =
              ((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (2 * m + 1))) := rfl
          dsimp [d_int]; push_cast; simp [this]
        rw [← hd_cast, hk]; dsimp [pm1]
        have : (((p ^ m : ℤ) * k : ℤ) : ZMod (p ^ (2 * m + 1))) *
            ((p ^ (m + 1) : ℕ) : ZMod (p ^ (2 * m + 1))) =
            ((p ^ (2 * m + 1) : ℕ) : ZMod (p ^ (2 * m + 1))) * (k : ZMod (p ^ (2 * m + 1))) := by
          have hpow : p ^ m * p ^ (m + 1) = p ^ (2 * m + 1) := by rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega]
          rw [← hpow]; push_cast; ring
        rw [this, 𝓭                , zero_mul]
      dsimp only; rw [hzval, huv_eq, huv_inv]
      congr 1
      rw [← ht_sq]
      have h0eq : (𝒽                  (v₀ : ZMod (p ^ m)).val hv0_cop) = uv0 := rfl
      rw [h0eq]
      set A0 : ZMod (p ^ (2 * m + 1)) := (a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1)))
      set B0 : ZMod (p ^ (2 * m + 1)) := (b : ZMod (p ^ (2 * m + 1))) *
        ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))
      set r0 : ZMod (p ^ (2 * m + 1)) := (q : ZMod (p ^ (2 * m + 1))) *
        ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))
      have hteq : t = pm * zv + pm1 * r0 := by dsimp [t, r0]; ring
      have hL : (a : ZMod (p ^ (2 * m + 1))) * ((uv0 : ZMod (p ^ (2 * m + 1))) * (1 + t)) +
          (b : ZMod (p ^ (2 * m + 1))) *
            (((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) * (1 - t + t ^ 2)) =
          A0 * (1 + (pm * zv + pm1 * r0)) + B0 * (1 - (pm * zv + pm1 * r0) + t ^ 2) := by
        rw [hteq]; dsimp [A0, B0]; ring
      rw [hL]
      change A0 * (1 + (pm * zv + pm1 * r0)) + B0 * (1 - (pm * zv + pm1 * r0) + t ^ 2) =
        A0 * (1 + pm * zv) + B0 * (1 - pm * zv + t ^ 2)
      have hdiff : A0 * (1 + (pm * zv + pm1 * r0)) + B0 * (1 - (pm * zv + pm1 * r0) + t ^ 2) =
          (A0 * (1 + pm * zv) + B0 * (1 - pm * zv + t ^ 2)) + ((A0 - B0) * pm1) * r0 := by ring
      rw [hdiff, hq_cancel, zero_mul, add_zero]
    · rw [if_neg hv₀]
      refine 𝓈                  fun z _ => ?_
      rcases hcast_eq z with ⟨hu, huc⟩
      rw [dif_pos hu, if_neg (by rw [huc]; exact hv₀)]
  have hgauss_each : ∀ v₀ ∈ R,
      ‖∑ z : ZMod p,
        let hv0_cop : 𝒻           (v₀ : ZMod (p ^ m)).val (p ^ (2 * m + 1)) :=
          ((𝒩                         v₀).coprime_dvd_right
            (dvd_pow_self p (by omega))).pow_right _
        let uv0 : (ZMod (p ^ (2 * m + 1)))ˣ := 𝒽                  _ hv0_cop
        exponential (p ^ (2 * m + 1))
          ((a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) *
            (1 + ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1)))) +
           (b : ZMod (p ^ (2 * m + 1))) *
            ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
            (1 - ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1))) +
             ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) *
               (z.val : ZMod (p ^ (2 * m + 1))) ^ 2))‖ = 𝒞         (p : ℝ) := fun v₀ hv₀ => by
    have hv₀_sq : (v₀ : ZMod (p ^ m)) ^ 2 = c := (𝒜.mp                 hv₀).2
    have hv0_cop : 𝒻           (v₀ : ZMod (p ^ m)).val (p ^ (2 * m + 1)) :=
      ((𝒩                         v₀).coprime_dvd_right
        (dvd_pow_self p (by omega))).pow_right _
    let uv0 : (ZMod (p ^ (2 * m + 1)))ˣ := 𝒽                  _ hv0_cop
    let inv_val : ℕ := ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val
    let d_int : ℤ := a * ((v₀ : ZMod (p ^ m)).val : ℤ) - b * (inv_val : ℤ)
    have hd_dvd : (p ^ m : ℤ) ∣ d_int := by
      change ((p ^ m : ℕ) : ℤ) ∣ _
      rw [← 𝒯                                ]
      have hinv_m : ((inv_val : ℕ) : ZMod (p ^ m)) = ((v₀⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := by
        refine v₀.isUnit.mul_left_cancel ?_
        have h1 := congrArg (𝒥            (pow_dvd_pow p (show m ≤ 2 * m + 1 by omega))
          (ZMod (p ^ m))) (Units.mul_inv uv0)
        simp only [map_mul, map_one, uv0, 𝓪                     , map_natCast,
          𝒬                    ] at h1
        rw [Units.mul_inv]; simpa [inv_val] using h1
      have h1 : (a : ZMod (p ^ m)) * (v₀ : ZMod (p ^ m)) ^ 2 = (b : ZMod (p ^ m)) := by
        rw [← hua, hv₀_sq]; dsimp [c]; rw [← mul_assoc, Units.mul_inv, one_mul]
      have h2 := congrArg (· * ((v₀⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) h1
      simp only [sq, mul_assoc, Units.mul_inv, mul_one] at h2
      dsimp [d_int]; push_cast; simp [hinv_m, sub_eq_zero.mpr h2]
    rcases hd_dvd with ⟨k, hk⟩
    have hb_eq : (a : ZMod (p ^ m)) * (v₀ : ZMod (p ^ m)) ^ 2 = (b : ZMod (p ^ m)) := by
      rw [← hua, hv₀_sq]; dsimp [c]; rw [← mul_assoc, Units.mul_inv, one_mul]
    have hα_nz : ((b * (inv_val : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      refine mul_ne_zero ?_ ?_
      · have hbp := congrArg (𝒥            (dvd_pow_self p (by omega)) (ZMod p)) hb_eq
        simp only [map_mul, map_pow, map_intCast] at hbp
        rw [← hbp]
        refine mul_ne_zero (fun h => ha ((𝒯                                 a p).mp h))
          (pow_ne_zero 2 ?_)
        have hvp : IsUnit (𝒥            (dvd_pow_self p (by omega)) (ZMod p)
            (v₀ : ZMod (p ^ m))) :=
          v₀.isUnit.map (𝒥            (dvd_pow_self p (by omega)) (ZMod p))
        exact hvp.ne_zero
      · have h1 := congrArg (𝒥            (dvd_pow_self p (by omega)) (ZMod p))
          (Units.mul_inv uv0)
        simp only [map_mul, map_one] at h1
        intro h0
        have hc0 : 𝒥            (dvd_pow_self p (by omega)) (ZMod p)
            ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) = 0 := by
          conv_lhs => rw [← 𝒬                     ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) :
            ZMod (p ^ (2 * m + 1)))]
          rw [map_natCast]
          exact h0
        rw [hc0, mul_zero] at h1
        exact zero_ne_one h1
    have hterm_z : ∀ z : ZMod p,
        exponential (p ^ (2 * m + 1))
          ((a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) *
            (1 + ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1)))) +
           (b : ZMod (p ^ (2 * m + 1))) *
            ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
            (1 - ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1))) +
             ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) *
               (z.val : ZMod (p ^ (2 * m + 1))) ^ 2)) =
        exponential (p ^ (2 * m + 1))
          ((a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) +
           (b : ZMod (p ^ (2 * m + 1))) *
             ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) *
        exponential p ((((b * (inv_val : ℤ) : ℤ) : ZMod p)) * z ^ 2 + (k : ZMod p) * z) := by
      intro z
      set q_int : ℤ := (b * (inv_val : ℤ)) * (z.val : ℤ) ^ 2 + k * (z.val : ℤ)
      have hsp : (a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) *
          (1 + ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1)))) +
          (b : ZMod (p ^ (2 * m + 1))) *
          ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
          (1 - ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1))) +
           ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) *
             (z.val : ZMod (p ^ (2 * m + 1))) ^ 2) =
          ((a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) +
           (b : ZMod (p ^ (2 * m + 1))) *
             ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) +
          ((((p ^ (2 * m) : ℕ) : ℤ) * q_int : ℤ) : ZMod (p ^ (2 * m + 1))) := by
        have huv0_v : (uv0 : ZMod (p ^ (2 * m + 1))) =
            ((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (2 * m + 1))) := rfl
        have hinv_v : ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) =
            ((inv_val : ℕ) : ZMod (p ^ (2 * m + 1))) := by simp [inv_val]
        have hpm_eq : ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) =
            ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) := by
          rw [← 𝓉           , ← pow_add, ← two_mul]
        have hk_cast := congrArg (ī        : ℤ → ZMod (p ^ (2 * m + 1))) hk
        dsimp [d_int] at hk_cast
        push_cast at hk_cast
        have hpm_eq' : (p : ZMod (p ^ (2 * m + 1))) ^ (2 * m) =
            (p : ZMod (p ^ (2 * m + 1))) ^ m * (p : ZMod (p ^ (2 * m + 1))) ^ m := by
          simpa using hpm_eq
        dsimp [q_int]; push_cast
        rw [huv0_v, hinv_v, hpm_eq']
        linear_combination (p : ZMod (p ^ (2 * m + 1))) ^ m *
          (z.val : ZMod (p ^ (2 * m + 1))) * hk_cast
      rw [hsp, exponential_add,
        exp_prime_pow_shift p (by omega : 2 * m ≤ 2 * m + 1) q_int]
      congr 1
      have hsub_1 : 2 * m + 1 - 2 * m = 1 := by omega
      have h1p : ∀ n : ℤ, exponential (p ^ 1) (n : ZMod (p ^ 1)) =
          exponential p (n : ZMod p) := fun n => by
        rw [exp_zmod_eq_int, exp_zmod_eq_int]; simp
      rw [hsub_1, h1p]
      congr 1
      dsimp [q_int]; push_cast; simp
    rw [𝒢                rfl fun z _ => hterm_z z, ← 𝒲             , norm_mul, norm_exponential, one_mul]
    exact norm_quad_gauss_sum p hp3 _ _ hα_nz
  rw [hrewrite]
  have h2le : (2 : ℝ) ≤ ((2 * m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * m + 2 by omega)
  have hR_le' : (R.card : ℝ) ≤ 2 := by exact_mod_cast hR_le
  refine le_trans (mul_le_mul_of_nonneg_left
    ((norm_sum_le R _).trans (le_trans (le_of_eq ((𝒢                rfl hgauss_each).trans
      (by simp))) (mul_le_mul_of_nonneg_right hR_le' (𝓆                (p : ℝ)))))
    (𝒴               _)) ?_
  calc ((p ^ m : ℕ) : ℝ) * (2 * 𝒞         (p : ℝ))
    _ ≤ ((p ^ m : ℕ) : ℝ) * (((2 * m + 1 + 1 : ℕ) : ℝ) * 𝒞         (p : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h2le (𝓆                _)) (𝒴               _)
    _ = ((2 * m + 1 + 1 : ℕ) : ℝ) * (((p ^ m : ℕ) : ℝ) * 𝒞         (p : ℝ)) := by ring

private lemma kloosterman_symm (a b : ℤ) (c : ℕ) [NeZero c] :
kloosterman a b c = kloosterman b a c := by
  unfold kloosterman
  refine (Equiv.sum_comp (Equiv.inv (ZMod c)ˣ) _).symm.trans ?_
  refine 𝒢                rfl fun u _ => by congr 1; simp [add_comm]

private lemma estermann_prime_pow_coprime (p : ℕ) [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r)
    (a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    letI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
    ‖kloosterman a b (p ^ r)‖ ≤ ((r + 1 : ℕ) : ℝ) * 𝒞         ((p ^ r : ℕ) : ℝ) := by
  let : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  by_cases hr1 : r = 1
  · subst hr1
    simpa using weil_prime_coprime p a b ha
  have hr2 : 2 ≤ r := by omega
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · -- Case `r = 2 * m`, `m ≥ 1`
    have hm1 : 1 ≤ m := by omega
    let : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
    unfold kloosterman
    rw [units_lift_bij p hm1 (by omega)]
    have hsub : 2 * m - m = m := by omega
    have ha_cop : IsUnit (a : ZMod (p ^ m)) := by
      have ha_p : (a : ZMod p) ≠ 0 := fun h => ha ((𝒯                                 a p).mp h)
      have hcop : 𝒻           (a : ZMod (p ^ m)).val p := by
        by_contra hnc
        have hd : p ∣ (a : ZMod (p ^ m)).val := by
          rw [𝖒               , hp.out.coprime_iff_not_dvd, not_not] at hnc; exact hnc
        apply ha_p
        have hc : (((a : ZMod (p ^ m)).val : ℕ) : ZMod p) = (a : ZMod p) := by
          have h1 := congrArg (𝒥            (dvd_pow_self p (by omega)) (ZMod p))
            (𝒬                     (a : ZMod (p ^ m)))
          rwa [map_natCast, map_intCast] at h1
        rw [← hc, (𝒷                        _ _).mpr hd]
      simpa using (𝓑                       (a : ZMod (p ^ m)).val (p ^ m)).mpr (hcop.pow_right m)
    rcases ha_cop with ⟨ua, hua⟩
    let c : ZMod (p ^ m) := ((ua⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (b : ZMod (p ^ m))
    have hinner : ∀ v : (ZMod (p ^ m))ˣ,
        ‖∑ y : ZMod (p ^ (2 * m - m)),
          let uval : ZMod (p ^ (2 * m)) :=
            ((v : ZMod (p ^ m)).val : ZMod (p ^ (2 * m))) *
              (1 + ((p ^ m : ℕ) : ZMod (p ^ (2 * m))) * (y.val : ZMod (p ^ (2 * m))))
          if hu : IsUnit uval then
            exponential (p ^ (2 * m))
              ((a : ZMod (p ^ (2 * m))) * (hu.unit : ZMod (p ^ (2 * m))) +
               (b : ZMod (p ^ (2 * m))) * ((hu.unit⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))))
          else 0‖ ≤
          if (v : ZMod (p ^ m)) ^ 2 = c then ((p ^ m : ℕ) : ℝ) else 0 := fun v => by
      have hv_cop : 𝒻           (v : ZMod (p ^ m)).val (p ^ (2 * m)) :=
        ((𝒩                         v).coprime_dvd_right (dvd_pow_self p (by omega))).pow_right _
      let uv : (ZMod (p ^ (2 * m)))ˣ := 𝒽                  _ hv_cop
      have hterm : ∀ y : ZMod (p ^ (2 * m - m)),
          (let uval : ZMod (p ^ (2 * m)) :=
            ((v : ZMod (p ^ m)).val : ZMod (p ^ (2 * m))) *
              (1 + ((p ^ m : ℕ) : ZMod (p ^ (2 * m))) * (y.val : ZMod (p ^ (2 * m))))
          if hu : IsUnit uval then
            exponential (p ^ (2 * m))
              ((a : ZMod (p ^ (2 * m))) * (hu.unit : ZMod (p ^ (2 * m))) +
               (b : ZMod (p ^ (2 * m))) * ((hu.unit⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))))
          else 0) =
          exponential (p ^ (2 * m))
            ((a : ZMod (p ^ (2 * m))) * (uv : ZMod (p ^ (2 * m))) +
             (b : ZMod (p ^ (2 * m))) * ((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m)))) *
          exponential (p ^ (2 * m - m))
            (((a : ZMod (p ^ (2 * m - m))) * ((v : ZMod (p ^ m)).val : ZMod (p ^ (2 * m - m))) -
              (b : ZMod (p ^ (2 * m - m))) *
                (((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))).val :
                  ZMod (p ^ (2 * m - m)))) * y) := fun y => by
        set pm : ZMod (p ^ (2 * m)) := ((p ^ m : ℕ) : ZMod (p ^ (2 * m)))
        have hpm_sq : pm * pm = 0 := by
          dsimp [pm]; rw [← 𝓉           , ← pow_add, ← two_mul, 𝓭                ]
        have h1_inv : (1 + pm * (y.val : ZMod (p ^ (2 * m)))) *
            (1 - pm * (y.val : ZMod (p ^ (2 * m)))) = 1 := by
          calc (1 + pm * (y.val : ZMod (p ^ (2 * m)))) *
              (1 - pm * (y.val : ZMod (p ^ (2 * m))))
              = 1 - (pm * pm) * ((y.val : ZMod (p ^ (2 * m))) ^ 2) := by ring
            _ = 1 := by rw [hpm_sq, zero_mul, sub_zero]
        let u1 : (ZMod (p ^ (2 * m)))ˣ :=
          ⟨1 + pm * (y.val : ZMod (p ^ (2 * m))),
           1 - pm * (y.val : ZMod (p ^ (2 * m))), h1_inv, (mul_comm _ _).trans h1_inv⟩
        have hu : IsUnit ((uv : ZMod (p ^ (2 * m))) * (u1 : ZMod (p ^ (2 * m)))) :=
          (uv * u1).isUnit
        change (if h : IsUnit ((uv : ZMod (p ^ (2 * m))) * (u1 : ZMod (p ^ (2 * m)))) then _ else 0) = _
        have hbody : ∀ (h' : IsUnit ((uv : ZMod (p ^ (2 * m))) * (u1 : ZMod (p ^ (2 * m))))),
            exponential (p ^ (2 * m))
              ((a : ZMod (p ^ (2 * m))) * (h'.unit : ZMod (p ^ (2 * m))) +
               (b : ZMod (p ^ (2 * m))) *
                 ((h'.unit⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m)))) =
            exponential (p ^ (2 * m))
              ((a : ZMod (p ^ (2 * m))) *
                 ((uv : ZMod (p ^ (2 * m))) * (1 + pm * (y.val : ZMod (p ^ (2 * m))))) +
               (b : ZMod (p ^ (2 * m))) *
                 (((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))) *
                   (1 - pm * (y.val : ZMod (p ^ (2 * m)))))) := fun h' => by
          have heq : h'.unit = uv * u1 := Units.ext rfl
          have hinv' : ((h'.unit⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))) =
              ((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))) *
                (1 - pm * (y.val : ZMod (p ^ (2 * m)))) := by
            rw [heq, mul_inv_rev, Units.val_mul]; exact mul_comm _ _
          have hval' : (h'.unit : ZMod (p ^ (2 * m))) =
              (uv : ZMod (p ^ (2 * m))) * (1 + pm * (y.val : ZMod (p ^ (2 * m)))) := rfl
          rw [hval', hinv']
        rw [dif_pos hu]; refine (hbody hu).trans ?_
        set w_int : ℤ := (a * ((v : ZMod (p ^ m)).val : ℤ) -
          b * (((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))).val : ℤ)) * (y.val : ℤ)
        have hsplit : (a : ZMod (p ^ (2 * m))) *
            ((uv : ZMod (p ^ (2 * m))) * (1 + pm * (y.val : ZMod (p ^ (2 * m))))) +
            (b : ZMod (p ^ (2 * m))) *
            (((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))) *
              (1 - pm * (y.val : ZMod (p ^ (2 * m))))) =
            ((a : ZMod (p ^ (2 * m))) * (uv : ZMod (p ^ (2 * m))) +
             (b : ZMod (p ^ (2 * m))) * ((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m)))) +
            ((((p ^ m : ℕ) : ℤ) * w_int : ℤ) : ZMod (p ^ (2 * m))) := by
          have huv_v : (uv : ZMod (p ^ (2 * m))) = ((v : ZMod (p ^ m)).val : ZMod (p ^ (2 * m))) := rfl
          dsimp [w_int, pm]; push_cast
          simp only [𝒬                    , huv_v]
          ring
        rw [hsplit, exponential_add, exp_prime_pow_shift p (by omega : m ≤ 2 * m) w_int]
        congr 2
        dsimp [w_int]; push_cast; simp
      simp_rw [hterm, ← 𝒲             , norm_mul, norm_exponential, one_mul, sum_exponential]
      have hcond : ((a : ZMod (p ^ (2 * m - m))) * ((v : ZMod (p ^ m)).val : ZMod (p ^ (2 * m - m))) -
          (b : ZMod (p ^ (2 * m - m))) *
            (((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))).val :
              ZMod (p ^ (2 * m - m))) = 0) ↔ (v : ZMod (p ^ m)) ^ 2 = c := by
        have hinv_c : ((((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))).val : ℕ) :
            ZMod (p ^ m)) = ((v⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := by
          refine v.isUnit.mul_left_cancel ?_
          have h1 := congrArg (𝒥            (pow_dvd_pow p (show m ≤ 2 * m by omega)) (ZMod (p ^ m)))
            (Units.mul_inv uv)
          simp only [map_mul, map_one, uv, 𝓪                     , map_natCast,
            𝒬                    ] at h1
          rw [Units.mul_inv]
          simpa using h1
        have hcast_sub : ∀ {k : ℕ} (hk : k = m),
            ((a : ZMod (p ^ k)) * ((v : ZMod (p ^ m)).val : ZMod (p ^ k)) -
              (b : ZMod (p ^ k)) *
                (((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))).val : ZMod (p ^ k)) = 0) ↔
            ((a : ZMod (p ^ m)) * ((v : ZMod (p ^ m)).val : ZMod (p ^ m)) -
              (b : ZMod (p ^ m)) *
                (((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))).val : ZMod (p ^ m)) = 0) := by
          rintro _ rfl; rfl
        rw [hcast_sub hsub]
        simp only [𝒬                    , hinv_c]
        constructor
        · intro h0
          have h1 := congrArg (· * (v : ZMod (p ^ m))) h0
          simp only [sub_mul, mul_assoc, Units.inv_mul, mul_one, zero_mul, ← hua] at h1
          have h2 : (ua : ZMod (p ^ m)) * (v : ZMod (p ^ m)) ^ 2 = (b : ZMod (p ^ m)) := by
            simpa [sq, mul_assoc] using sub_eq_zero.mp h1
          dsimp [c]; rw [← h2, ← mul_assoc, Units.inv_mul, one_mul]
        · intro hsq
          have h1 : (ua : ZMod (p ^ m)) * ((v : ZMod (p ^ m)) ^ 2) = (b : ZMod (p ^ m)) := by
            rw [hsq]; dsimp [c]; rw [← mul_assoc, Units.mul_inv, one_mul]
          have h2 := congrArg (· * ((v⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) h1
          rw [hua] at h2
          simp only [sq, mul_assoc, Units.mul_inv, mul_one] at h2
          exact sub_eq_zero.mpr h2
      by_cases hvc : (v : ZMod (p ^ m)) ^ 2 = c
      · rw [if_pos hvc, if_pos (hcond.mpr hvc), hsub, 𝓮                   ]
      · rw [if_neg hvc, if_neg (mt hcond.mp hvc), norm_zero]
    have hsqrt : 𝒞         ((p ^ (2 * m) : ℕ) : ℝ) = ((p ^ m : ℕ) : ℝ) := by
      rw [𝔒           , two_mul, pow_add, 𝕿                  (by positivity), 𝔒           ]
    rw [hsqrt]
    calc ‖∑ v : (ZMod (p ^ m))ˣ, _‖
        ≤ ∑ v : (ZMod (p ^ m))ˣ, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ v : (ZMod (p ^ m))ˣ,
            if (v : ZMod (p ^ m)) ^ 2 = c then ((p ^ m : ℕ) : ℝ) else 0 :=
          𝓇                 fun v _ => hinner v
      _ = ((𝒪.filter           (fun v : (ZMod (p ^ m))ˣ =>
            (v : ZMod (p ^ m)) ^ 2 = c)).card : ℝ) * ((p ^ m : ℕ) : ℝ) := by
          simp [𝖋             ]
      _ ≤ ((2 * m + 1 : ℕ) : ℝ) * ((p ^ m : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (𝒴               _)
          exact_mod_cast (card_sq_eq_prime_pow_le p m hm1 c).trans (by
            split_ifs <;> omega)
  · -- Case `r = 2 * m + 1`, `m ≥ 1`
    have hm1 : 1 ≤ m := by omega
    let : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.out.ne_zero⟩
    let : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
    let : NeZero p := ⟨hp.out.ne_zero⟩
    by_cases hp2 : p = 2 ∧ m = 1
    · rcases hp2 with ⟨rfl, rfl⟩
      calc ‖kloosterman a b (2 ^ 3)‖
          ≤ ∑ u : (ZMod 8)ˣ, ‖exponential 8 ((a : ZMod 8) * (u : ZMod 8) +
              (b : ZMod 8) * (u⁻¹ : (ZMod 8)ˣ))‖ := norm_sum_le _ _
        _ = (𝓏            (ZMod 8)ˣ : ℝ) := by simp [norm_exponential]
        _ = 4 := by
            have h8 : 𝓏            (ZMod (2 ^ 3))ˣ = 4 := by
              rw [𝓱                         , 𝕳                     𝕟             (by omega)]
              norm_num
            exact_mod_cast h8
        _ ≤ ((2 * 1 + 1 + 1 : ℕ) : ℝ) * 𝒞         ((2 ^ (2 * 1 + 1) : ℕ) : ℝ) := by
            have h1 : (1 : ℝ) ≤ 𝒞         ((2 ^ (2 * 1 + 1) : ℕ) : ℝ) := by
              rw [← 𝓷            ]; exact 𝓌                 (by norm_num)
            have h4 : ((2 * 1 + 1 + 1 : ℕ) : ℝ) = 4 := by norm_num
            rw [h4]; linarith
    have ha_cop : IsUnit (a : ZMod (p ^ m)) := by
      have ha_p : (a : ZMod p) ≠ 0 := fun h => ha ((𝒯                                 a p).mp h)
      have hcop : 𝒻           (a : ZMod (p ^ m)).val p := by
        by_contra hnc
        have hd : p ∣ (a : ZMod (p ^ m)).val := by
          rwa [𝖒               , hp.out.coprime_iff_not_dvd, not_not] at hnc
        apply ha_p
        have hc : (((a : ZMod (p ^ m)).val : ℕ) : ZMod p) = (a : ZMod p) := by
          have h1 := congrArg (𝒥            (dvd_pow_self p (by omega)) (ZMod p))
            (𝒬                     (a : ZMod (p ^ m)))
          rwa [map_natCast, map_intCast] at h1
        rw [← hc, (𝒷                        _ _).mpr hd]
      simpa using (𝓑                       (a : ZMod (p ^ m)).val (p ^ m)).mpr (hcop.pow_right m)
    rcases ha_cop with ⟨ua, hua⟩
    let c : ZMod (p ^ m) := ((ua⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (b : ZMod (p ^ m))
    have hsub1 : 2 * m + 1 - (m + 1) = m := by omega
    have hstep1 : kloosterman a b (p ^ (2 * m + 1)) =
        ((p ^ m : ℕ) : ℂ) *
          ∑ v ∈ 𝒪.filter           (fun v : (ZMod (p ^ (m + 1)))ˣ =>
            (𝒥            (pow_dvd_pow p (𝒸           m)) (ZMod (p ^ m))
              (v : ZMod (p ^ (m + 1)))) ^ 2 = c),
            let hv_cop : 𝒻           (v : ZMod (p ^ (m + 1))).val (p ^ (2 * m + 1)) :=
              ((𝒩                         v).coprime_dvd_right
                (dvd_pow_self p (by omega))).pow_right _
            let uv : (ZMod (p ^ (2 * m + 1)))ˣ := 𝒽                  _ hv_cop
            exponential (p ^ (2 * m + 1))
              ((a : ZMod (p ^ (2 * m + 1))) * (uv : ZMod (p ^ (2 * m + 1))) +
               (b : ZMod (p ^ (2 * m + 1))) *
                 ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) := by
      unfold kloosterman
      rw [units_lift_bij p (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ 2 * m + 1)]
      rw [𝒲             , 𝓹                ]
      refine 𝒢                rfl fun v _ => ?_
      have hv_cop : 𝒻           (v : ZMod (p ^ (m + 1))).val (p ^ (2 * m + 1)) :=
        ((𝒩                         v).coprime_dvd_right (dvd_pow_self p (by omega))).pow_right _
      let uv : (ZMod (p ^ (2 * m + 1)))ˣ := 𝒽                  _ hv_cop
      set pm1 : ZMod (p ^ (2 * m + 1)) := ((p ^ (m + 1) : ℕ) : ZMod (p ^ (2 * m + 1)))
      have hpm1_sq : pm1 * pm1 = 0 := by
        dsimp [pm1]; rw [← 𝓉           , ← pow_add,
          (𝒷                        _ _).mpr (pow_dvd_pow p (by omega))]
      have hterm : ∀ y : ZMod (p ^ (2 * m + 1 - (m + 1))),
          (let uval : ZMod (p ^ (2 * m + 1)) :=
            ((v : ZMod (p ^ (m + 1))).val : ZMod (p ^ (2 * m + 1))) *
              (1 + pm1 * (y.val : ZMod (p ^ (2 * m + 1))))
          if hu : IsUnit uval then
            exponential (p ^ (2 * m + 1))
              ((a : ZMod (p ^ (2 * m + 1))) * (hu.unit : ZMod (p ^ (2 * m + 1))) +
               (b : ZMod (p ^ (2 * m + 1))) *
                 ((hu.unit⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))))
          else 0) =
          exponential (p ^ (2 * m + 1))
            ((a : ZMod (p ^ (2 * m + 1))) * (uv : ZMod (p ^ (2 * m + 1))) +
             (b : ZMod (p ^ (2 * m + 1))) *
               ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) *
          exponential (p ^ (2 * m + 1 - (m + 1)))
            (((a : ZMod (p ^ (2 * m + 1 - (m + 1)))) *
                ((v : ZMod (p ^ (m + 1))).val : ZMod (p ^ (2 * m + 1 - (m + 1)))) -
              (b : ZMod (p ^ (2 * m + 1 - (m + 1)))) *
                (((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val :
                  ZMod (p ^ (2 * m + 1 - (m + 1))))) * y) := fun y => by
        have h1_inv : (1 + pm1 * (y.val : ZMod (p ^ (2 * m + 1)))) *
            (1 - pm1 * (y.val : ZMod (p ^ (2 * m + 1)))) = 1 := by
          calc _ = 1 - (pm1 * pm1) * ((y.val : ZMod (p ^ (2 * m + 1))) ^ 2) := by ring
            _ = 1 := by rw [hpm1_sq, zero_mul, sub_zero]
        let u1 : (ZMod (p ^ (2 * m + 1)))ˣ :=
          ⟨1 + pm1 * (y.val : ZMod (p ^ (2 * m + 1))),
           1 - pm1 * (y.val : ZMod (p ^ (2 * m + 1))), h1_inv, (mul_comm _ _).trans h1_inv⟩
        have hu : IsUnit ((uv : ZMod (p ^ (2 * m + 1))) * (u1 : ZMod (p ^ (2 * m + 1)))) :=
          (uv * u1).isUnit
        change (if h : IsUnit ((uv : ZMod (p ^ (2 * m + 1))) * (u1 : ZMod (p ^ (2 * m + 1))))
          then _ else 0) = _
        have hbody : ∀ (h' : IsUnit ((uv : ZMod (p ^ (2 * m + 1))) * (u1 : ZMod (p ^ (2 * m + 1))))),
            exponential (p ^ (2 * m + 1))
              ((a : ZMod (p ^ (2 * m + 1))) * (h'.unit : ZMod (p ^ (2 * m + 1))) +
               (b : ZMod (p ^ (2 * m + 1))) *
                 ((h'.unit⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) =
            exponential (p ^ (2 * m + 1))
              ((a : ZMod (p ^ (2 * m + 1))) *
                 ((uv : ZMod (p ^ (2 * m + 1))) * (1 + pm1 * (y.val : ZMod (p ^ (2 * m + 1))))) +
               (b : ZMod (p ^ (2 * m + 1))) *
                 (((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
                   (1 - pm1 * (y.val : ZMod (p ^ (2 * m + 1)))))) := fun h' => by
          have heq : h'.unit = uv * u1 := Units.ext rfl
          have hinv' : ((h'.unit⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) =
              ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
                (1 - pm1 * (y.val : ZMod (p ^ (2 * m + 1)))) := by
            rw [heq, mul_inv_rev, Units.val_mul]; exact mul_comm _ _
          have hval' : (h'.unit : ZMod (p ^ (2 * m + 1))) =
              (uv : ZMod (p ^ (2 * m + 1))) * (1 + pm1 * (y.val : ZMod (p ^ (2 * m + 1)))) := rfl
          rw [hval', hinv']
        rw [dif_pos hu]; refine (hbody hu).trans ?_
        set w_int : ℤ := (a * ((v : ZMod (p ^ (m + 1))).val : ℤ) -
          b * (((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val : ℤ)) * (y.val : ℤ)
        have hsplit : (a : ZMod (p ^ (2 * m + 1))) *
            ((uv : ZMod (p ^ (2 * m + 1))) * (1 + pm1 * (y.val : ZMod (p ^ (2 * m + 1))))) +
            (b : ZMod (p ^ (2 * m + 1))) *
            (((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
              (1 - pm1 * (y.val : ZMod (p ^ (2 * m + 1))))) =
            ((a : ZMod (p ^ (2 * m + 1))) * (uv : ZMod (p ^ (2 * m + 1))) +
             (b : ZMod (p ^ (2 * m + 1))) *
               ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) +
            ((((p ^ (m + 1) : ℕ) : ℤ) * w_int : ℤ) : ZMod (p ^ (2 * m + 1))) := by
          have huv_v : (uv : ZMod (p ^ (2 * m + 1))) =
              ((v : ZMod (p ^ (m + 1))).val : ZMod (p ^ (2 * m + 1))) := rfl
          dsimp [w_int, pm1]; push_cast
          simp only [𝒬                    , huv_v]; ring
        rw [hsplit, exponential_add,
          exp_prime_pow_shift p (by omega : m + 1 ≤ 2 * m + 1) w_int]
        congr 2; dsimp [w_int]; push_cast; simp
      simp_rw [hterm, ← 𝒲             , sum_exponential]
      set vm : (ZMod (p ^ m))ˣ :=
        Units.map (𝒥            (pow_dvd_pow p (𝒸           m)) (ZMod (p ^ m))).toMonoidHom v
      have hvm_val : (((v : ZMod (p ^ (m + 1))).val : ℕ) : ZMod (p ^ m)) = (vm : ZMod (p ^ m)) := by
        change (((v : ZMod (p ^ (m + 1))).val : ℕ) : ZMod (p ^ m)) =
          𝒥            (pow_dvd_pow p (𝒸           m)) (ZMod (p ^ m)) (v : ZMod (p ^ (m + 1)))
        simp
      have hinv_c : ((((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val : ℕ) :
          ZMod (p ^ m)) = ((vm⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := by
        refine vm.isUnit.mul_left_cancel ?_
        have h1 := congrArg (𝒥            (pow_dvd_pow p (show m ≤ 2 * m + 1 by omega))
          (ZMod (p ^ m))) (Units.mul_inv uv)
        simp only [map_mul, map_one, uv, 𝓪                     , map_natCast, hvm_val] at h1
        rw [Units.mul_inv]; simpa using h1
      have hcond : ((a : ZMod (p ^ (2 * m + 1 - (m + 1)))) *
            ((v : ZMod (p ^ (m + 1))).val : ZMod (p ^ (2 * m + 1 - (m + 1)))) -
          (b : ZMod (p ^ (2 * m + 1 - (m + 1)))) *
            (((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val :
              ZMod (p ^ (2 * m + 1 - (m + 1)))) = 0) ↔
          (vm : ZMod (p ^ m)) ^ 2 = c := by
        have hcast_sub : ∀ {k : ℕ} (hk : k = m),
            ((a : ZMod (p ^ k)) * ((v : ZMod (p ^ (m + 1))).val : ZMod (p ^ k)) -
              (b : ZMod (p ^ k)) *
                (((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val : ZMod (p ^ k)) = 0) ↔
            ((a : ZMod (p ^ m)) * ((v : ZMod (p ^ (m + 1))).val : ZMod (p ^ m)) -
              (b : ZMod (p ^ m)) *
                (((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val : ZMod (p ^ m)) = 0) := by
          rintro _ rfl; rfl
        rw [hcast_sub hsub1, hvm_val, hinv_c]
        constructor
        · intro h0
          have h1 := congrArg (· * (vm : ZMod (p ^ m))) h0
          simp only [sub_mul, mul_assoc, Units.inv_mul, mul_one, zero_mul, ← hua] at h1
          have h2 : (ua : ZMod (p ^ m)) * (vm : ZMod (p ^ m)) ^ 2 = (b : ZMod (p ^ m)) := by
            simpa [sq, mul_assoc] using sub_eq_zero.mp h1
          dsimp [c]; rw [← h2, ← mul_assoc, Units.inv_mul, one_mul]
        · intro hsq
          have h1 : (a : ZMod (p ^ m)) * (vm : ZMod (p ^ m)) ^ 2 = (b : ZMod (p ^ m)) := by
            rw [← hua, hsq]; dsimp [c]; rw [← mul_assoc, Units.mul_inv, one_mul]
          have h2 := congrArg (· * ((vm⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) h1
          simp only [sq, mul_assoc, Units.mul_inv, mul_one] at h2
          exact sub_eq_zero.mpr h2
      have hvm_coe : 𝒥            (pow_dvd_pow p (𝒸           m)) (ZMod (p ^ m))
          (v : ZMod (p ^ (m + 1))) = (vm : ZMod (p ^ m)) := rfl
      rw [hvm_coe]
      by_cases hvc : (vm : ZMod (p ^ m)) ^ 2 = c
      · rw [if_pos (hcond.mpr hvc), if_pos hvc, hsub1, mul_comm]
      · rw [if_neg (mt hcond.mp hvc), if_neg hvc, mul_zero]
    rw [hstep1, norm_mul, 𝓮                   ]
    have hsqrt_split : 𝒞         ((p ^ (2 * m + 1) : ℕ) : ℝ) =
        ((p ^ m : ℕ) : ℝ) * 𝒞         (p : ℝ) := by
      have : ((p ^ (2 * m + 1) : ℕ) : ℝ) = (((p ^ m : ℕ) : ℝ) ^ 2) * (p : ℝ) := by
        push_cast; rw [← pow_mul, ← pow_succ, mul_comm m 2]
      rw [this, 𝔙             (sq_nonneg _), 𝖘            (𝒴               _)]
    rw [hsqrt_split]
    by_cases hp_two : p = 2
    · -- `p = 2, m ≥ 2`: trivial bound on surviving `v`'s suffices!
      subst hp_two
      have hm2 : 2 ≤ m := by omega
      let R := 𝒪.filter           (fun v₀ : (ZMod (2 ^ m))ˣ => (v₀ : ZMod (2 ^ m)) ^ 2 = c)
      let S := 𝒪.filter           (fun v : (ZMod (2 ^ (m + 1)))ˣ =>
        (𝒥            (pow_dvd_pow 2 (𝒸           m)) (ZMod (2 ^ m))
          (v : ZMod (2 ^ (m + 1)))) ^ 2 = c)
      have hScard : S.card ≤ 2 * R.card := by
        have hfib : ∀ v₀ ∈ R,
            (S.filter (fun v => Units.map
              (𝒥            (pow_dvd_pow 2 (𝒸           m)) (ZMod (2 ^ m))).toMonoidHom v =
              v₀)).card ≤ 2 := fun v₀ _ => by
          let f : ZMod 2 → ZMod (2 ^ (m + 1)) := fun z =>
            ((v₀ : ZMod (2 ^ m)).val : ZMod (2 ^ (m + 1))) *
              (1 + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) * (z.val : ZMod (2 ^ (m + 1))))
          have hsub : (S.filter (fun v => Units.map
              (𝒥            (pow_dvd_pow 2 (𝒸           m)) (ZMod (2 ^ m))).toMonoidHom v =
              v₀)).image (Units.val : (ZMod (2 ^ (m + 1)))ˣ → ZMod (2 ^ (m + 1))) ⊆
              𝒪.image           f := by
            intro x hx
            rcases 𝓦.mp                hx with ⟨v, hv, rfl⟩
            have hpr : 𝒥            (pow_dvd_pow 2 (𝒸           m)) (ZMod (2 ^ m))
                (v : ZMod (2 ^ (m + 1))) = (v₀ : ZMod (2 ^ m)) :=
              congrArg Units.val (𝒜.mp                 hv).2
            have hv0_cop : 𝒻           (v₀ : ZMod (2 ^ m)).val (2 ^ (m + 1)) :=
              ((𝒩                         v₀).coprime_dvd_right
                (dvd_pow_self 2 (by omega))).pow_right _
            let uv0 : (ZMod (2 ^ (m + 1)))ˣ := 𝒽                  _ hv0_cop
            let w : ZMod (2 ^ (m + 1)) :=
              ((uv0⁻¹ * v : (ZMod (2 ^ (m + 1)))ˣ) : ZMod (2 ^ (m + 1))) - 1
            have hwm : 𝒥            (pow_dvd_pow 2 (𝒸           m)) (ZMod (2 ^ m)) w = 0 := by
              have h1 : 𝒥            (pow_dvd_pow 2 (𝒸           m)) (ZMod (2 ^ m))
                  (uv0 : ZMod (2 ^ (m + 1))) = (v₀ : ZMod (2 ^ m)) := by
                simp [uv0, 𝓪                     ]
              have hinv : 𝒥            (pow_dvd_pow 2 (𝒸           m)) (ZMod (2 ^ m))
                  ((uv0⁻¹ : (ZMod (2 ^ (m + 1)))ˣ) : ZMod (2 ^ (m + 1))) =
                  ((v₀⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) := by
                refine v₀.isUnit.mul_left_cancel ?_
                rw [← h1, ← map_mul, Units.mul_inv, map_one, h1, Units.mul_inv]
              simp [w, map_sub, map_mul, map_one, hinv, hpr]
            have hdvd : 2 ^ m ∣ w.val := by
              rw [← 𝒷                       ]; simpa using hwm
            let z : ZMod 2 := ((w.val / 2 ^ m : ℕ) : ZMod 2)
            have hz : z.val = w.val / 2 ^ m := 𝓼                     
              (𝕺                    (by rw [← pow_succ]; exact w.val_lt))
            refine 𝓦.mpr                ⟨z, 𝒦               _, ?_⟩
            dsimp [f]
            rw [hz, ← 𝓉           , 𝔯                   hdvd, 𝒬                    ]
            have : 1 + w = ((uv0⁻¹ * v : (ZMod (2 ^ (m + 1)))ˣ) : ZMod (2 ^ (m + 1))) := by
              dsimp [w]; ring
            rw [this]
            change (uv0 : ZMod (2 ^ (m + 1))) *
              (((uv0⁻¹ : (ZMod (2 ^ (m + 1)))ˣ) : ZMod (2 ^ (m + 1))) *
                (v : ZMod (2 ^ (m + 1)))) = _
            rw [← mul_assoc, Units.mul_inv, one_mul]
          calc _ = ((S.filter _).image Units.val).card :=
                (𝓧                              _ Units.val_injective).symm
            _ ≤ (𝒪.image           f).card := 𝔅                   hsub
            _ ≤ (𝒪           : Finset (ZMod 2)).card := Finset.card_image_le
            _ = 2 := by simp [𝔑        ]
        have hpart : S.card = ∑ v₀ ∈ R,
            (S.filter (fun v => Units.map
              (𝒥            (pow_dvd_pow 2 (𝒸           m)) (ZMod (2 ^ m))).toMonoidHom v =
              v₀)).card := by
          rw [← 𝕱                  ]
          · congr 1; ext v
            simp only [𝕶                 , 𝒜                , R, S, 𝒦              , true_and]
            exact ⟨fun h => ⟨_, h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
          · intro v₁ _ v₂ _ hne
            change Disjoint _ _; rw [𝔂                   ]
            intro v h1 h2
            exact hne ((𝒜.mp                 h1).2.symm.trans (𝒜.mp                 h2).2)
        rw [hpart]
        calc _ ≤ ∑ _v₀ ∈ R, 2 := 𝓇                 hfib
          _ = 2 * R.card := by simp [mul_comm]
      have hR : R.card ≤ if m = 1 then 1 else if m = 2 then 2 else 4 := by
        have := card_sq_eq_prime_pow_le 2 m hm1 c
        simpa only [if_true] using this
      have hnorm_S : ∀ g : (ZMod (2 ^ (m + 1)))ˣ → ℂ, (∀ v ∈ S, ‖g v‖ = 1) →
          ‖∑ v ∈ S, g v‖ ≤ (S.card : ℝ) := fun g hg =>
        (norm_sum_le S g).trans ((𝓇                 fun v hv => le_of_eq (hg v hv)).trans (by simp))
      have hbound : (S.card : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) * 𝒞         (2 : ℝ) := by
        have hsq2 : (2 : ℝ) = 𝒞         (2 : ℝ) ^ 2 := (𝖙            (by norm_num)).symm
        by_cases hm_eq2 : m = 2
        · subst hm_eq2
          have hS4 : (S.card : ℝ) ≤ 4 := by
            have : S.card ≤ 4 := by simp at hR; omega
            exact_mod_cast this
          have h1 : (1 : ℝ) ≤ 𝒞         (2 : ℝ) := by
            rw [← 𝓷            ]; exact 𝓌                 (by norm_num)
          push_cast; nlinarith
        · have hS8 : (S.card : ℝ) ≤ 8 := by
            have : S.card ≤ 8 := by split_ifs at hR <;> omega
            exact_mod_cast this
          have hm3 : (8 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 8 ≤ 2 * m + 2 by omega)
          have h1 : (1 : ℝ) ≤ 𝒞         (2 : ℝ) := by
            rw [← 𝓷            ]; exact 𝓌                 (by norm_num)
          nlinarith
      refine le_trans (mul_le_mul_of_nonneg_left
        ((hnorm_S _ (fun _ _ => norm_exponential _ _)).trans hbound) (𝒴               _))
        (le_of_eq (by push_cast; ring))
    · -- `p ≥ 3, m ≥ 1`: quadratic Gauss sum over lifts `v = v₀ (1 + p^m z)`!
      exact estermann_odd_prime_odd_pow p hp_two hm1 a b ha ua hua

private lemma weil_estermann_prime_pow (p : ℕ) [hp : Fact p.Prime] :
    ∀ (r : ℕ) (a b : ℤ),
      letI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
      ‖kloosterman a b (p ^ r)‖ ≤
        ((r + 1 : ℕ) : ℝ) *
          𝒞         ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ r) : ℕ) : ℝ) *
          𝒞         ((p ^ r : ℕ) : ℝ)
  | 0, a, b => by
    let : NeZero (p ^ 0) := ⟨by simp⟩
    have : ‖kloosterman a b 1‖ ≤ 1 :=
      (norm_sum_le _ _).trans (by simp [norm_exponential])
    simpa using this
  | r + 1, a, b => by
    let : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero (r + 1) hp.out.ne_zero⟩
    by_cases ha : ¬ (p : ℤ) ∣ a
    · have hgcd : (1 : ℝ) ≤
          𝒞         ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ (r + 1)) : ℕ) : ℝ) := by
        rw [← 𝓷            ]
        exact 𝓌                 (by
          exact_mod_cast 𝔜                        _ (𝓲           hp.out.pos))
      have h := estermann_prime_pow_coprime p (𝕩            r) a b ha
      calc ‖kloosterman a b (p ^ (r + 1))‖
          ≤ ((r + 1 + 1 : ℕ) : ℝ) * 1 * 𝒞         ((p ^ (r + 1) : ℕ) : ℝ) := by simpa using h
        _ ≤ ((r + 1 + 1 : ℕ) : ℝ) *
              𝒞         ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ (r + 1)) : ℕ) : ℝ) *
              𝒞         ((p ^ (r + 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgcd (𝒴               _)) (𝓆                _)
    · push Not at ha
      by_cases hb : ¬ (p : ℤ) ∣ b
      · rw [kloosterman_symm]
        have h := estermann_prime_pow_coprime p (𝕩            r) b a hb
        have hgcd : (1 : ℝ) ≤
            𝒞         ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ (r + 1)) : ℕ) : ℝ) := by
          rw [← 𝓷            ]
          exact 𝓌                 (by
            exact_mod_cast 𝔜                        _ (𝓲           hp.out.pos))
        calc ‖kloosterman b a (p ^ (r + 1))‖
            ≤ ((r + 1 + 1 : ℕ) : ℝ) * 1 * 𝒞         ((p ^ (r + 1) : ℕ) : ℝ) := by simpa using h
          _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgcd (𝒴               _)) (𝓆                _)
      · push Not at hb
        rcases ha with ⟨a', rfl⟩
        rcases hb with ⟨b', rfl⟩
        have hgcd_eq : Nat.gcd (Nat.gcd ((p : ℤ) * a').natAbs ((p : ℤ) * b').natAbs) (p ^ (r + 1)) =
            p * Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ r) := by
          rw [𝔭             , 𝔭             , Int.natAbs_natCast, ← 𝖑               ,
            pow_succ', ← 𝖑               ]
        cases r with
        | zero =>
          simp only [Nat.zero_add, pow_one, pow_zero, Nat.gcd_one_right, mul_one] at hgcd_eq ⊢
          rw [hgcd_eq, mul_assoc, ← 𝔙             (𝒴               _),
            𝕿                  (𝒴               _)]
          calc ‖kloosterman ((p : ℤ) * a') ((p : ℤ) * b') p‖
              ≤ ∑ u : (ZMod p)ˣ, ‖exponential p _‖ := norm_sum_le _ _
            _ = (𝓏            (ZMod p)ˣ : ℝ) := by simp only [norm_exponential, 𝓎               , 𝓊               , nsmul_eq_mul, mul_one]
            _ = ((p - 1 : ℕ) : ℝ) := by
                rw [𝓱                         , 𝖊                 hp.out]
            _ ≤ ((0 + 1 + 1 : ℕ) : ℝ) * (p : ℝ) := by
                exact_mod_cast (show p - 1 ≤ 2 * p by omega)
        | succ r =>
          let : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero (r + 1) hp.out.ne_zero⟩
          have hred : kloosterman ((p : ℤ) * a') ((p : ℤ) * b') (p ^ (r + 2)) =
              (p : ℂ) * kloosterman a' b' (p ^ (r + 1)) := by
            unfold kloosterman
            rw [units_lift_bij p (𝕩            r) (𝒸           (r + 1)), 𝒲             ]
            refine 𝒢                rfl fun v _ => ?_
            have hsub : r + 2 - (r + 1) = 1 := by omega
            have hcongr : ∀ y : ZMod (p ^ (r + 2 - (r + 1))),
                (let uval : ZMod (p ^ (r + 2)) :=
                  ((v : ZMod (p ^ (r + 1))).val : ZMod (p ^ (r + 2))) *
                    (1 + ((p ^ (r + 1) : ℕ) : ZMod (p ^ (r + 2))) * (y.val : ZMod (p ^ (r + 2))))
                if hu : IsUnit uval then
                  exponential (p ^ (r + 2))
                    ((((p : ℤ) * a' : ℤ) : ZMod (p ^ (r + 2))) * (hu.unit : ZMod (p ^ (r + 2))) +
                     (((p : ℤ) * b' : ℤ) : ZMod (p ^ (r + 2))) *
                       ((hu.unit⁻¹ : (ZMod (p ^ (r + 2)))ˣ) : ZMod (p ^ (r + 2))))
                else 0) =
                exponential (p ^ (r + 1))
                  ((a' : ZMod (p ^ (r + 1))) * (v : ZMod (p ^ (r + 1))) +
                   (b' : ZMod (p ^ (r + 1))) * ((v⁻¹ : (ZMod (p ^ (r + 1)))ˣ) : ZMod (p ^ (r + 1)))) := by
              intro y
              have hv_cop : 𝒻           (v : ZMod (p ^ (r + 1))).val (p ^ (r + 2)) :=
                ((𝒩                         v).coprime_dvd_right
                  (dvd_pow_self p (by omega))).pow_right _
              have hu1 : IsUnit (((v : ZMod (p ^ (r + 1))).val : ZMod (p ^ (r + 2)))) :=
                (𝓑                       _ _).mpr hv_cop
              have hnil : IsNilpotent (((p ^ (r + 1) : ℕ) : ZMod (p ^ (r + 2))) *
                  (y.val : ZMod (p ^ (r + 2)))) := by
                refine ⟨2, ?_⟩
                rw [mul_pow, ← 𝔒           , ← pow_mul,
                  (𝒷                        _ _).mpr (pow_dvd_pow p (by omega)), zero_mul]
              have hu := hu1.mul hnil.isUnit_one_add
              rw [dif_pos hu]
              set u := hu.unit
              let w_int : ℤ := a' * ((u : ZMod (p ^ (r + 2))).val : ℤ) +
                b' * (((u⁻¹ : (ZMod (p ^ (r + 2)))ˣ) : ZMod (p ^ (r + 2))).val : ℤ)
              have h1 : (((p : ℤ) * a' : ℤ) : ZMod (p ^ (r + 2))) * (u : ZMod (p ^ (r + 2))) +
                  (((p : ℤ) * b' : ℤ) : ZMod (p ^ (r + 2))) *
                    ((u⁻¹ : (ZMod (p ^ (r + 2)))ˣ) : ZMod (p ^ (r + 2))) =
                  ((((p ^ 1 : ℕ) : ℤ) * w_int : ℤ) : ZMod (p ^ (r + 2))) := by
                dsimp [w_int]; push_cast; simp; ring
              rw [h1, exp_prime_pow_shift p (by omega : 1 ≤ r + 2) w_int]
              have hsub2 : r + 2 - 1 = r + 1 := rfl
              change exponential (p ^ (r + 1)) (w_int : ZMod (p ^ (r + 1))) = _
              congr 1
              have hu_m : (((u : ZMod (p ^ (r + 2))).val : ℕ) : ZMod (p ^ (r + 1))) =
                  (v : ZMod (p ^ (r + 1))) := by
                have hc : 𝒥            (pow_dvd_pow p (𝒸           (r + 1))) (ZMod (p ^ (r + 1)))
                    (u : ZMod (p ^ (r + 2))) = (v : ZMod (p ^ (r + 1))) := by
                  change 𝒥            _ _
                    (((v : ZMod (p ^ (r + 1))).val : ZMod (p ^ (r + 2))) *
                      (1 + ((p ^ (r + 1) : ℕ) : ZMod (p ^ (r + 2))) * (y.val : ZMod (p ^ (r + 2))))) = _
                  simp only [map_mul, map_add, map_one, map_natCast, 𝓭                , zero_mul,
                    add_zero, mul_one, 𝒬                    ]
                simpa using hc
              have hinv_m : ((((u⁻¹ : (ZMod (p ^ (r + 2)))ˣ) : ZMod (p ^ (r + 2))).val : ℕ) :
                  ZMod (p ^ (r + 1))) = ((v⁻¹ : (ZMod (p ^ (r + 1)))ˣ) : ZMod (p ^ (r + 1))) := by
                refine v.isUnit.mul_left_cancel ?_
                have hc := congrArg (𝒥            (pow_dvd_pow p (𝒸           (r + 1)))
                  (ZMod (p ^ (r + 1)))) (Units.mul_inv u)
                simp only [map_mul, map_one] at hc
                have hc1 : 𝒥            (pow_dvd_pow p (𝒸           (r + 1))) (ZMod (p ^ (r + 1)))
                    (u : ZMod (p ^ (r + 2))) = (v : ZMod (p ^ (r + 1))) := by simpa using hu_m
                rw [hc1] at hc; rw [Units.mul_inv]; simpa using hc
              dsimp [w_int]; push_cast; rw [hu_m, hinv_m]
            simp_rw [hcongr, 𝓎               , 𝓊               , 𝔑        , hsub, pow_one,
              nsmul_eq_mul]
          rw [hred, norm_mul, 𝓮                   , hgcd_eq]
          have ih := weil_estermann_prime_pow p (r + 1) a' b'
          have hsq1 : 𝒞         (((p * Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (r + 1)) : ℕ) : ℝ)) =
              𝒞         (p : ℝ) *
                𝒞         ((Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (r + 1)) : ℕ) : ℝ) := by
            rw [𝓉           , 𝔙             (𝒴               _)]
          have hsq2 : 𝒞         ((p ^ (r + 2) : ℕ) : ℝ) =
              𝒞         (p : ℝ) * 𝒞         ((p ^ (r + 1) : ℕ) : ℝ) := by
            rw [pow_succ', 𝓉           , 𝔙             (𝒴               _)]
          have hpsq : 𝒞         (p : ℝ) * 𝒞         (p : ℝ) = (p : ℝ) :=
            𝖀                  (𝒴               _)
          rw [hsq1, hsq2]
          calc (p : ℝ) * ‖kloosterman a' b' (p ^ (r + 1))‖
              ≤ (p : ℝ) * (((r + 1 + 1 : ℕ) : ℝ) *
                  𝒞         ((Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (r + 1)) : ℕ) : ℝ) *
                  𝒞         ((p ^ (r + 1) : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left ih (𝒴               _)
            _ ≤ (p : ℝ) * (((r + 2 + 1 : ℕ) : ℝ) *
                  𝒞         ((Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (r + 1)) : ℕ) : ℝ) *
                  𝒞         ((p ^ (r + 1) : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by exact_mod_cast 𝒸           _)
                      (𝓆                _))
                    (𝓆                _))
                  (𝒴               _)
            _ = ((r + 1 + 1 + 1 : ℕ) : ℝ) *
                  (𝒞         (p : ℝ) *
                    𝒞         ((Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (r + 1)) : ℕ) : ℝ)) *
                  (𝒞         (p : ℝ) * 𝒞         ((p ^ (r + 1) : ℕ) : ℝ)) := by
                calc _ = ((r + 1 + 1 + 1 : ℕ) : ℝ) * (𝒞         (p : ℝ) * 𝒞         (p : ℝ)) *
                    𝒞         ((Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (r + 1)) : ℕ) : ℝ) *
                    𝒞         ((p ^ (r + 1) : ℕ) : ℝ) := by rw [hpsq]; ring
                  _ = _ := by ring

private lemma kloosterman_mul_coprime {c₁ c₂ : ℕ} [NeZero c₁] [NeZero c₂]
    (hcop : 𝒻           c₁ c₂) (a b : ℤ) :
    letI : NeZero (c₁ * c₂) := ⟨mul_ne_zero (NeZero.ne c₁) (NeZero.ne c₂)⟩
    ∃ r₁ r₂ : ℤ, IsCoprime r₂ (c₁ : ℤ) ∧ IsCoprime r₁ (c₂ : ℤ) ∧
      kloosterman a b (c₁ * c₂) = kloosterman (a * r₂) (b * r₂) c₁ *
        kloosterman (a * r₁) (b * r₁) c₂ := by
  let : NeZero (c₁ * c₂) := ⟨mul_ne_zero (NeZero.ne c₁) (NeZero.ne c₂)⟩
  have hbez : IsCoprime (c₁ : ℤ) (c₂ : ℤ) := hcop.isCoprime
  rcases hbez with ⟨r₁, r₂, hr⟩
  refine ⟨r₁, r₂, ?_, ?_, ?_⟩
  · exact ⟨c₂, r₁, by linear_combination hr⟩
  · exact ⟨c₁, r₂, by linear_combination hr⟩
  · let e : (ZMod (c₁ * c₂))ˣ ≃* (ZMod c₁)ˣ × (ZMod c₂)ˣ :=
      (Units.mapEquiv (𝓬                     hcop).toMulEquiv).trans MulEquiv.prodUnits
    have he_fst : ∀ u : (ZMod (c₁ * c₂))ˣ,
        ((e u).1 : ZMod c₁) = 𝒥            (dvd_mul_right c₁ c₂) (ZMod c₁) (u : ZMod (c₁ * c₂)) :=
      fun u => by
        change ((𝓬                     hcop) (u : ZMod (c₁ * c₂))).1 = _
        simp [𝓬                    ]
    have he_snd : ∀ u : (ZMod (c₁ * c₂))ˣ,
        ((e u).2 : ZMod c₂) = 𝒥            (dvd_mul_left c₂ c₁) (ZMod c₂) (u : ZMod (c₁ * c₂)) :=
      fun u => by
        change ((𝓬                     hcop) (u : ZMod (c₁ * c₂))).2 = _
        simp [𝓬                    ]
    have hexp_crt : ∀ n : ℤ,
        exponential (c₁ * c₂) (n : ZMod (c₁ * c₂)) =
          exponential c₁ ((r₂ * n : ℤ) : ZMod c₁) *
          exponential c₂ ((r₁ * n : ℤ) : ZMod c₂) := fun n => by
      rw [exp_zmod_eq_int, exp_zmod_eq_int, exp_zmod_eq_int, ← 𝕁              ]
      congr 1
      have hc1 : (c₁ : ℝ) ≠ 0 := 𝓵.mpr                (NeZero.ne c₁)
      have hc2 : (c₂ : ℝ) ≠ 0 := 𝓵.mpr                (NeZero.ne c₂)
      have hrR : (r₁ : ℝ) * (c₁ : ℝ) + (r₂ : ℝ) * (c₂ : ℝ) = 1 := by exact_mod_cast hr
      have hreal : 2 * Real.pi * (n : ℝ) / ((c₁ : ℝ) * (c₂ : ℝ)) =
          2 * Real.pi * ((r₂ : ℝ) * (n : ℝ)) / (c₁ : ℝ) +
          2 * Real.pi * ((r₁ : ℝ) * (n : ℝ)) / (c₂ : ℝ) := by
        calc 2 * Real.pi * (n : ℝ) / ((c₁ : ℝ) * (c₂ : ℝ))
            = 2 * Real.pi * (n : ℝ) * ((r₁ : ℝ) * (c₁ : ℝ) + (r₂ : ℝ) * (c₂ : ℝ)) /
                ((c₁ : ℝ) * (c₂ : ℝ)) := by rw [hrR, mul_one]
          _ = 2 * Real.pi * ((r₂ : ℝ) * (n : ℝ)) / (c₁ : ℝ) +
              2 * Real.pi * ((r₁ : ℝ) * (n : ℝ)) / (c₂ : ℝ) := by field_simp; ring
      rw [← add_mul]
      exact congrArg (· * Complex.I) (by push_cast; exact_mod_cast hreal)
    unfold kloosterman
    rw [ŋ                 , ← 𝕚                     ]
    refine (𝒢                rfl fun u _ => ?_).trans (Equiv.sum_comp e.toEquiv _)
    let n : ℤ := a * ((u : ZMod (c₁ * c₂)).val : ℤ) +
      b * (((u⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)).val : ℤ)
    have hn_cast : (n : ZMod (c₁ * c₂)) =
        (a : ZMod (c₁ * c₂)) * (u : ZMod (c₁ * c₂)) +
        (b : ZMod (c₁ * c₂)) * ((u⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)) := by
      dsimp [n]; push_cast; simp
    rw [← hn_cast, hexp_crt n]
    have hinv1 : ((e u).1⁻¹ : (ZMod c₁)ˣ) = (e u⁻¹).1 := by rw [map_inv]; rfl
    have hinv2 : ((e u).2⁻¹ : (ZMod c₂)ˣ) = (e u⁻¹).2 := by rw [map_inv]; rfl
    congr 2
    · dsimp [n]; push_cast
      rw [hinv1, he_fst u, he_fst u⁻¹]; simp; ring
    · dsimp [n]; push_cast
      rw [hinv2, he_snd u, he_snd u⁻¹]; simp; ring

private lemma weil_estermann_bound (c : ℕ) [hc : NeZero c] (a b : ℤ) :
    ‖kloosterman a b c‖ ≤
      (c.divisors.card : ℝ) *
        𝒞         ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) c : ℕ) : ℝ) *
        𝒞         (c : ℝ) := by
  suffices hall : ∀ n : ℕ, ∀ (hn : NeZero n) (x y : ℤ),
      @norm ℂ _ (@kloosterman x y n hn) ≤
        (n.divisors.card : ℝ) *
          𝒞         ((Nat.gcd (Nat.gcd x.natAbs y.natAbs) n : ℕ) : ℝ) *
          𝒞         (n : ℝ) from hall c hc a b
  intro n
  refine 𝕦                       n fun c ih hc a b => ?_
  let : NeZero c := hc
  by_cases hc1 : c = 1
  · subst hc1
    have : ‖kloosterman a b 1‖ ≤ 1 := (norm_sum_le _ _).trans (by simp [norm_exponential])
    simpa using this
  · set p := c.minFac
    have hp : p.Prime := Nat.minFac_prime hc1
    have : Fact p.Prime := ⟨hp⟩
    set r := c.factorization p
    have hr_pos : 0 < r :=
      hp.factorization_pos_of_dvd (NeZero.ne c) (Nat.minFac_dvd c)
    have hdvd : p ^ r ∣ c := Nat.ordProj_dvd c p
    set m := c / p ^ r
    have hc_eq : c = p ^ r * m := (𝔯                   hdvd).symm
    have hcop : 𝒻           (p ^ r) m := (Nat.coprime_ordCompl hp (NeZero.ne c)).pow_left r
    have hm_pos : 0 < m := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0
      rw [h0, mul_zero] at hc_eq; exact NeZero.ne c hc_eq
    let : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    let : NeZero m := ⟨hm_pos.ne'⟩
    have hkloost_congr : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h1 : NeZero n₁) (h2 : NeZero n₂),
        @kloosterman a b n₁ h1 = @kloosterman a b n₂ h2 := by
      rintro n₁ _ rfl _ _; rfl
    by_cases hm1 : m = 1
    · have hce : c = p ^ r := by rw [hc_eq, hm1, mul_one]
      rw [hkloost_congr hce hc ⟨pow_ne_zero r hp.ne_zero⟩]
      simp only [hce]
      have hdiv : (p ^ r).divisors.card = r + 1 := by simp [𝕮                      hp]
      rw [hdiv]
      exact weil_estermann_prime_pow p r a b
    · have hm_lt : m < c := by
        have hpr_gt : 1 < p ^ r := one_lt_pow₀ hp.one_lt hr_pos.ne'
        conv_rhs => rw [hc_eq]
        nlinarith
      let : NeZero (p ^ r * m) := ⟨mul_ne_zero (pow_ne_zero r hp.ne_zero) hm_pos.ne'⟩
      rw [hkloost_congr hc_eq hc ‹_›]
      simp only [hc_eq]
      rcases kloosterman_mul_coprime hcop a b with ⟨r₁, r₂, hcr₂, hcr₁, hmul⟩
      rw [hmul, norm_mul]
      have hgcd_cop : ∀ (k : ℤ) (n : ℕ), IsCoprime k (n : ℤ) →
          Nat.gcd (Nat.gcd (a * k).natAbs (b * k).natAbs) n =
          Nat.gcd (Nat.gcd a.natAbs b.natAbs) n := fun k n hkn => by
        rw [𝔭             , 𝔭             , Nat.gcd_mul_right]
        have hnc : 𝒻           k.natAbs n := Int.isCoprime_iff_gcd_eq_one.mp hkn
        rw [𝖝           , 𝒻.gcd_mul_right_cancel_right           _ hnc, 𝖝           ]
      have h1 := weil_estermann_prime_pow p r (a * r₂) (b * r₂)
      have h2 := ih m hm_lt ⟨hm_pos.ne'⟩ (a * r₁) (b * r₁)
      rw [hgcd_cop r₂ (p ^ r) hcr₂] at h1
      rw [hgcd_cop r₁ m hcr₁] at h2
      have hdiv_mul : (p ^ r * m).divisors.card = (r + 1) * m.divisors.card := by
        rw [hcop.card_divisors_mul, 𝕮                      hp, ş              , Ş                ]
      have hgcd_mul : Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ r * m) =
          Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ r) *
          Nat.gcd (Nat.gcd a.natAbs b.natAbs) m :=
        (hcop.gcd_mul _).trans rfl
      rw [hdiv_mul, hgcd_mul]
      calc ‖kloosterman (a * r₂) (b * r₂) (p ^ r)‖ * ‖kloosterman (a * r₁) (b * r₁) m‖
          ≤ (((r + 1 : ℕ) : ℝ) *
              𝒞         ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ r) : ℕ) : ℝ) *
              𝒞         ((p ^ r : ℕ) : ℝ)) *
            ((m.divisors.card : ℝ) *
              𝒞         ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) m : ℕ) : ℝ) *
              𝒞         (m : ℝ)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (((r + 1) * m.divisors.card : ℕ) : ℝ) *
            𝒞         (((Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ r) *
              Nat.gcd (Nat.gcd a.natAbs b.natAbs) m : ℕ) : ℝ)) *
            𝒞         (((p ^ r * m : ℕ) : ℝ)) := by
            simp only [𝓉           , 𝔙             (𝒴               _)]
            ring

private lemma norm_normalizedSum_le (a b : ℤ) {c : ℕ} (hc : 1 ≤ c)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖normalizedSum a b c‖ ≤
      𝒞         ((Nat.gcd a.natAbs b.natAbs : ℕ) : ℝ) *
        ((c.divisors.card : ℝ) / 𝒞         (c : ℝ)) := by
  have hc0 : c ≠ 0 := by omega
  let : NeZero c := ⟨hc0⟩
  unfold normalizedSum
  rw [dif_neg hc0, norm_div, 𝓮                   ]
  set g := Nat.gcd a.natAbs b.natAbs
  have hg_pos : 0 < g := by
    rcases hab with ha | hb
    · exact Nat.gcd_pos_of_pos_left _ (𝖗.mpr              ha)
    · exact 𝔜                        _ (𝖗.mpr              hb)
  have hgcd_le : Nat.gcd g c ≤ g := 𝔱             hg_pos (Nat.gcd_dvd_left g c)
  have hwb := weil_estermann_bound c a b
  have hc_pos : (0 : ℝ) < (c : ℝ) := 𝒾.mpr            (by omega)
  have hsc_pos : (0 : ℝ) < 𝒞         (c : ℝ) := Real.sqrt_pos.mpr hc_pos
  have h1 : ‖kloosterman a b c‖ ≤
      (c.divisors.card : ℝ) * 𝒞         (g : ℝ) * 𝒞         (c : ℝ) :=
    hwb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (𝓌                 (by exact_mod_cast hgcd_le))
        (𝒴               _)) (𝓆                _))
  calc ‖kloosterman a b c‖ / (c : ℝ)
      ≤ ((c.divisors.card : ℝ) * 𝒞         (g : ℝ) * 𝒞         (c : ℝ)) / (c : ℝ) :=
        div_le_div_of_nonneg_right h1 hc_pos.le
    _ = 𝒞         (g : ℝ) * ((c.divisors.card : ℝ) / 𝒞         (c : ℝ)) := by
        have hcsq : 𝒞         (c : ℝ) * 𝒞         (c : ℝ) = (c : ℝ) :=
          𝖀                  hc_pos.le
        rw [div_eq_iff hc_pos.ne']
        calc (c.divisors.card : ℝ) * 𝒞         (g : ℝ) * 𝒞         (c : ℝ)
            = 𝒞         (g : ℝ) * ((c.divisors.card : ℝ) / 𝒞         (c : ℝ)) *
                (𝒞         (c : ℝ) * 𝒞         (c : ℝ)) := by field_simp
          _ = 𝒞         (g : ℝ) * ((c.divisors.card : ℝ) / 𝒞         (c : ℝ)) * (c : ℝ) := by
              rw [hcsq]

/-! ### Section 4: Modified Bessel `I₁` bounds, divisor tail sum, and Abel summation -/

private noncomputable def besselTerm (x : ℝ) (k : ℕ) : ℝ :=
  (x / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

private lemma fact_double_le (k : ℕ) :
    (2 * k + 1) * (2 * k).factorial ≤ 4 ^ k * (k.factorial * (k + 1).factorial) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, show 2 * (k + 1) = 2 * k + 2 by ring,
      𝔖                  (2 * k + 1), 𝔖                  (2 * k), pow_succ,
      𝔖                  (k + 1), 𝔖                  k]
    calc (2 * k + 3) * ((2 * k + 2) * ((2 * k + 1) * (2 * k).factorial))
        ≤ (2 * k + 3) * (2 * (k + 1)) * (4 ^ k * (k.factorial * (k + 1).factorial)) := by
          have : (2 * k + 3) * ((2 * k + 2) * ((2 * k + 1) * (2 * k).factorial)) =
              (2 * k + 3) * (2 * (k + 1)) * ((2 * k + 1) * (2 * k).factorial) := by ring
          rw [this]; exact 𝖁                   _ ih
      _ = (2 * (2 * k + 3)) * (4 ^ k * (k + 1) * k.factorial * (k + 1).factorial) := by ring
      _ ≤ (4 * (k + 2)) * (4 ^ k * (k + 1) * k.factorial * (k + 1).factorial) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 4 ^ k * 4 * ((k + 1) * k.factorial * ((k + 2) * (k + 1).factorial)) := by ring

private lemma summable_exp_even (x : ℝ) :
    Summable (fun k : ℕ => x ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
  have hexp : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) :=
    𝕂                               x
  exact hexp.comp_injective (fun a b h => by omega)

private lemma tsum_exp_even_le {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, x ^ (2 * k) / ((2 * k).factorial : ℝ)) ≤ 𝒶        x := by
  have hexp : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) :=
    𝕂                               x
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (summable_exp_even x).tsum_le_tsum_of_inj (fun k : ℕ => 2 * k) (fun a b h => by dsimp at h; omega)
    (fun n _ => div_nonneg (pow_nonneg hx n) (𝒴               _)) (fun _ => by simp [div_eq_inv_mul]) hexp

private lemma besselTerm_le_even {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    besselTerm x k ≤ (x / 2) * (x ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
  unfold besselTerm
  rw [pow_succ', div_pow, show (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by
    rw [pow_mul]; norm_num]
  have hden1 : (0 : ℝ) < (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := by positivity
  have hden2 : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  have h4 : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hrew : x / 2 * (x ^ (2 * k) / (4 : ℝ) ^ k) /
      ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) =
      (x / 2) * (x ^ (2 * k) / ((4 : ℝ) ^ k * ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)))) := by
    field_simp
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine div_le_div_of_nonneg_left (pow_nonneg hx _) hden2 ?_
  have hf : (2 * k).factorial ≤ 4 ^ k * (k.factorial * (k + 1).factorial) :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans (fact_double_le k)
  exact_mod_cast hf

private lemma summable_besselTerm {x : ℝ} (hx : 0 ≤ x) : Summable (besselTerm x) :=
  Summable.of_nonneg_of_le (fun k => by unfold besselTerm; positivity)
    (besselTerm_le_even hx) ((summable_exp_even x).mul_left (x / 2))

private lemma besselI₁_zero : besselI₁ 0 = 0 := by
  unfold besselI₁
  simp_rw [zero_div, zero_pow (Nat.succ_ne_zero _), zero_div, tsum_zero]

private lemma besselI₁_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselI₁ x :=
  tsum_nonneg fun _ => div_nonneg (pow_nonneg (by linarith) _) (by positivity)

private lemma besselI₁_le {x : ℝ} (hx : 0 ≤ x) :
    besselI₁ x ≤ x / 2 * 𝒶        x := by
  change (∑' k : ℕ, besselTerm x k) ≤ _
  calc (∑' k : ℕ, besselTerm x k)
      ≤ ∑' k : ℕ, (x / 2) * (x ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
        (summable_besselTerm hx).tsum_le_tsum (besselTerm_le_even hx)
          ((summable_exp_even x).mul_left (x / 2))
    _ = (x / 2) * ∑' k : ℕ, x ^ (2 * k) / ((2 * k).factorial : ℝ) := tsum_mul_left
    _ ≤ (x / 2) * 𝒶        x :=
        mul_le_mul_of_nonneg_left (tsum_exp_even_le hx) (by linarith)

private lemma pow_sub_pow_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (m : ℕ) :
    a ^ m - b ^ m ≤ (a - b) * ((m : ℝ) * a ^ (m - 1)) := by
  have ha : 0 ≤ a := hb.trans hba
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hsp : a ^ (m + 2) - b ^ (m + 2) =
          (a - b) * a ^ (m + 1) + b * (a ^ (m + 1) - b ^ (m + 1)) := by ring
      have hbm : b * (a ^ (m + 1) - b ^ (m + 1)) ≤
          a * ((a - b) * (((m + 1 : ℕ) : ℝ) * a ^ m)) :=
        calc b * (a ^ (m + 1) - b ^ (m + 1))
            ≤ b * ((a - b) * (((m + 1 : ℕ) : ℝ) * a ^ m)) :=
              mul_le_mul_of_nonneg_left (by simpa using ih) hb
          _ ≤ a * ((a - b) * (((m + 1 : ℕ) : ℝ) * a ^ m)) :=
              mul_le_mul_of_nonneg_right hba (mul_nonneg (sub_nonneg.mpr hba) (by positivity))
      rw [hsp]
      simp only [𝔶                 ]
      calc (a - b) * a ^ (m + 1) + b * (a ^ (m + 1) - b ^ (m + 1))
          ≤ (a - b) * a ^ (m + 1) + a * ((a - b) * (((m + 1 : ℕ) : ℝ) * a ^ m)) := by linarith
        _ = (a - b) * (((m + 2 : ℕ) : ℝ) * a ^ (m + 1)) := by push_cast; rw [pow_succ']; ring

private lemma besselI₁_sub_bounds {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    0 ≤ besselI₁ u - besselI₁ v ∧
      besselI₁ u - besselI₁ v ≤ (u - v) / 2 * 𝒶        u := by
  have hu : 0 ≤ u := hv.trans hvu
  have hsu := summable_besselTerm hu
  have hsv := summable_besselTerm hv
  have hterm_nn : ∀ k : ℕ, 0 ≤ besselTerm u k - besselTerm v k := fun k => by
    unfold besselTerm
    refine sub_nonneg.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity))
  have hterm_le : ∀ k : ℕ, besselTerm u k - besselTerm v k ≤
      ((u - v) / 2) * (u ^ (2 * k) / ((2 * k).factorial : ℝ)) := fun k => by
    unfold besselTerm
    rw [← sub_div]
    have hp := pow_sub_pow_le (a := u / 2) (b := v / 2) (by linarith) (by linarith) (2 * k + 1)
    simp only [𝔶                 , show u / 2 - v / 2 = (u - v) / 2 by ring] at hp
    have hden : (0 : ℝ) < (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := by positivity
    have hden2 : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
    calc ((u / 2) ^ (2 * k + 1) - (v / 2) ^ (2 * k + 1)) /
          ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))
        ≤ ((u - v) / 2 * (((2 * k + 1 : ℕ) : ℝ) * (u / 2) ^ (2 * k))) /
          ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) :=
          div_le_div_of_nonneg_right hp hden.le
      _ = ((u - v) / 2) *
          ((((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k)) /
            ((4 : ℝ) ^ k * ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)))) := by
          rw [div_pow, show (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by rw [pow_mul]; norm_num]
          field_simp
      _ ≤ ((u - v) / 2) * (u ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [div_le_div_iff₀ (by positivity) hden2]
          have hf : ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) ≤
              (4 : ℝ) ^ k * ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
            exact_mod_cast fact_double_le k
          calc (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k)) * ((2 * k).factorial : ℝ)
              = u ^ (2 * k) * (((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ)) := by ring
            _ ≤ u ^ (2 * k) * ((4 : ℝ) ^ k * ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) :=
                mul_le_mul_of_nonneg_left hf (pow_nonneg hu _)
  have hdiff : besselI₁ u - besselI₁ v = ∑' k : ℕ, (besselTerm u k - besselTerm v k) :=
    (hsu.tsum_sub hsv).symm
  rw [hdiff]
  refine ⟨tsum_nonneg hterm_nn, ?_⟩
  calc (∑' k : ℕ, (besselTerm u k - besselTerm v k))
      ≤ ∑' k : ℕ, ((u - v) / 2) * (u ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
        (hsu.sub hsv).tsum_le_tsum hterm_le ((summable_exp_even u).mul_left _)
    _ = ((u - v) / 2) * ∑' k : ℕ, u ^ (2 * k) / ((2 * k).factorial : ℝ) := tsum_mul_left
    _ ≤ ((u - v) / 2) * 𝒶        u :=
        mul_le_mul_of_nonneg_left (tsum_exp_even_le hu) (by linarith)

/-! Explicit summatory divisor bound and divisor tail `∑_{c ≥ N} τ(c) / c^{3/2}` -/

private lemma harmonic_le_log_add_one :
    ∀ x : ℕ, 1 ≤ x → (∑ d ∈ 𝒱          1 x, (1 : ℝ) / (d : ℝ)) ≤ 𝒵        (x : ℝ) + 1
  | 0, h => by omega
  | 1, _ => by simp
  | x + 2, _ => by
    have ih := harmonic_le_log_add_one (x + 1) (by omega)
    have hsplit : 𝒱          1 (x + 2) = insert (x + 2) (𝒱          1 (x + 1)) := by
      ext d; simp; omega
    rw [hsplit, 𝓢                 (by simp)]
    have hstep : (1 : ℝ) / ((x + 2 : ℕ) : ℝ) ≤
        𝒵        ((x + 2 : ℕ) : ℝ) - 𝒵        ((x + 1 : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((x + 2 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
      rw [Real.log_div h1.ne' h2.ne'] at hlog
      have hsub : ((x + 1 : ℕ) : ℝ) / ((x + 2 : ℕ) : ℝ) - 1 =
          -(1 / ((x + 2 : ℕ) : ℝ)) := by
        field_simp; push_cast; ring
      linarith
    linarith

private lemma sum_divisors_card_le (x : ℕ) :
    (∑ c ∈ 𝒱          1 x, (c.divisors.card : ℝ)) ≤
      if x = 0 then 0 else (x : ℝ) * (𝒵        (x : ℝ) + 1) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · rw [if_neg hx0]
    have hx1 : 1 ≤ x := by omega
    have hcount : (∑ c ∈ 𝒱          1 x, c.divisors.card) =
        ∑ d ∈ 𝒱          1 x, (x / d) := by
      calc ∑ c ∈ 𝒱          1 x, c.divisors.card
          = ∑ c ∈ 𝒱          1 x, ∑ d ∈ 𝒱          1 x, if d ∣ c then 1 else 0 := by
            refine 𝒢                rfl fun c hc => ?_
            rw [𝓀             ] at hc
            have hdeq : c.divisors = (𝒱          1 x).filter (fun d => d ∣ c) := by
              ext d
              simp only [𝓴               , 𝒜                , 𝓀             ]
              refine ⟨fun ⟨hd, hcn⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hc.1,
                (𝔱             hc.1 hd).trans hc.2⟩, hd⟩, fun ⟨_, hd⟩ => ⟨hd, by omega⟩⟩
            rw [hdeq, 𝖋             , 𝓎               , Ō                    , add_zero, smul_eq_mul,
              mul_one]
        _ = ∑ d ∈ 𝒱          1 x, ((𝒱          1 x).filter (fun c => d ∣ c)).card := by
            rw [𝓩              ]
            refine 𝒢                rfl fun d _ => by simp
        _ = ∑ d ∈ 𝒱          1 x, (x / d) := by
            refine 𝒢                rfl fun d hd => ?_
            have hd_pos : 0 < d := (𝓀.mp              hd).1
            have hci : (𝒱          1 (x / d)).card = x / d := by simp only [𝕬           , 𝔶                 ]
            rw [← hci]
            refine 𝖇               (fun c _ => c / d)
              (fun c hc => by
                rcases 𝒜.mp                 hc with ⟨hci, q, rfl⟩
                rw [𝓀             ] at hci ⊢
                rw [𝓺                       q hd_pos]
                refine ⟨𝒹                  (fun h0 => by rw [h0, mul_zero] at hci; omega),
                  𝕴                     hd_pos |>.mpr (by linarith)⟩)
              (fun c₁ hc₁ c₂ hc₂ heq => by
                rcases (𝒜.mp                 hc₁).2 with ⟨q₁, rfl⟩
                rcases (𝒜.mp                 hc₂).2 with ⟨q₂, rfl⟩
                rw [𝓺                       _ hd_pos, 𝓺                       _ hd_pos] at heq
                rw [heq])
              (fun q hq => by
                rw [𝓀             ] at hq
                refine ⟨d * q, 𝒜.mpr                 ⟨𝓀.mpr              ⟨by nlinarith,
                  by have := (𝕴                     hd_pos).mp hq.2; linarith⟩,
                  dvd_mul_right d q⟩, 𝓺                       q hd_pos⟩)
    have hcast : (∑ c ∈ 𝒱          1 x, (c.divisors.card : ℝ)) =
        ∑ d ∈ 𝒱          1 x, ((x / d : ℕ) : ℝ) := by exact_mod_cast hcount
    rw [hcast]
    calc ∑ d ∈ 𝒱          1 x, ((x / d : ℕ) : ℝ)
        ≤ ∑ d ∈ 𝒱          1 x, (x : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
          refine 𝓇                 fun d hd => ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := 𝒾.mpr            (𝓀.mp              hd).1
          rw [mul_one_div, le_div_iff₀ hd_pos]
          exact_mod_cast Nat.div_mul_le_self x d
      _ = (x : ℝ) * ∑ d ∈ 𝒱          1 x, (1 : ℝ) / (d : ℝ) := (𝒲              _ _ _).symm
      _ ≤ (x : ℝ) * (𝒵        (x : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_le_log_add_one x hx1) (𝒴               x)

private lemma abel_sum_nat {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℕ → E) (b : ℕ → ℝ) (N L : ℕ) (hN : 1 ≤ N) :
    let P : ℕ → E := fun x => ∑ c ∈ 𝒱          1 x, a c
    (∑ k ∈ 𝒰            (L + 1), b (N + k) • a (N + k)) =
      b (N + L) • P (N + L) - b N • P (N - 1) +
        ∑ k ∈ 𝒰            L, (b (N + k) - b (N + k + 1)) • P (N + k) := by
  intro P
  have hP_step : ∀ m : ℕ, 1 ≤ m → a m = P m - P (m - 1) := fun m hm => by
    have : 𝒱          1 m = insert m (𝒱          1 (m - 1)) := by ext c; simp; omega
    dsimp [P]; rw [this, 𝓢                 (by simp; omega), add_sub_cancel_right]
  induction L with
  | zero =>
    rw [ŏ               , 𝕨                   , 𝔗                , 𝔀               ,
      Nat.add_zero, add_zero, hP_step N hN, smul_sub]
  | succ L ih =>
    rw [𝓙                    , ih, 𝓙                    ,
      hP_step (N + (L + 1)) (by omega)]
    simp only [show N + (L + 1) = N + L + 1 by ring, smul_sub, sub_smul]
    abel

private lemma divisor_step_le (c : ℕ) (hc : 1 ≤ c) :
    let w : ℕ → ℝ := fun n => 1 / ((n : ℝ) * 𝒞         (n : ℝ))
    let h : ℕ → ℝ := fun n => (3 * 𝒵        (n : ℝ) + 9) / 𝒞         (n : ℝ)
    (c : ℝ) * (𝒵        (c : ℝ) + 1) * (w c - w (c + 1)) ≤ h c - h (c + 1) := by
  intro w h
  have hc_pos : (0 : ℝ) < (c : ℝ) := 𝒾.mpr            (by omega)
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  let W : ℝ → ℝ := fun t => -t ^ (-(3 / 2 : ℝ))
  let H : ℝ → ℝ := fun t => -(3 * 𝒵        t + 9) * t ^ (-(1 / 2 : ℝ))
  let G : ℝ → ℝ := fun t => H t - (c : ℝ) * (𝒵        (c : ℝ) + 1) * W t
  have hderiv : ∀ t ∈ Set.Icc (c : ℝ) ((c + 1 : ℕ) : ℝ),
      HasDerivAt G
        ((3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ)) *
          (t * (𝒵        t + 1) - (c : ℝ) * (𝒵        (c : ℝ) + 1))) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hc_pos ht.1
    have hdW : HasDerivAt W ((3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ))) t := by
      have h1 := (𝔔                          (p := -(3 / 2 : ℝ)) (Or.inl ht_pos.ne')).neg
      have heq : -(-(3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ) - 1)) = (3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ)) := by
        rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring
      rwa [heq] at h1
    have hd1 : HasDerivAt (fun s => -(3 * 𝒵        s + 9)) (-(3 * t⁻¹)) t := by
      exact (((Real.hasDerivAt_log ht_pos.ne').const_mul 3).add_const 9).neg
    have hd2 : HasDerivAt (fun s => s ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) t := by
      have h1 := 𝔔                          (p := -(1 / 2 : ℝ)) (Or.inl ht_pos.ne')
      rwa [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num] at h1
    have hdH : HasDerivAt H ((3 / 2 : ℝ) * (𝒵        t + 1) * t ^ (-(3 / 2 : ℝ))) t := by
      have h1 := hd1.mul hd2
      have hpow1 : t⁻¹ * t ^ (-(1 / 2 : ℝ)) = t ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← 𝖖             ht_pos]; norm_num
      have heq : -(3 * t⁻¹) * t ^ (-(1 / 2 : ℝ)) +
          -(3 * 𝒵        t + 9) * (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) =
          (3 / 2 : ℝ) * (𝒵        t + 1) * t ^ (-(3 / 2 : ℝ)) := by
        calc _ = -(3 * (t⁻¹ * t ^ (-(1 / 2 : ℝ)))) +
            (-(3 * 𝒵        t + 9)) * (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) := by ring
          _ = _ := by rw [hpow1]; ring
      rwa [heq] at h1
    have h1 := hdH.sub (hdW.const_mul ((c : ℝ) * (𝒵        (c : ℝ) + 1)))
    have hpow2 : t ^ (-(5 / 2 : ℝ)) * t = t ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add_one ht_pos.ne']; norm_num
    have heq : (3 / 2 : ℝ) * (𝒵        t + 1) * t ^ (-(3 / 2 : ℝ)) -
        (c : ℝ) * (𝒵        (c : ℝ) + 1) * ((3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ))) =
        (3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ)) *
          (t * (𝒵        t + 1) - (c : ℝ) * (𝒵        (c : ℝ) + 1)) := by
      rw [← hpow2]; ring
    rwa [heq] at h1
  have hderiv_nn : ∀ t ∈ Set.Ioo (c : ℝ) ((c + 1 : ℕ) : ℝ),
      0 ≤ (3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ)) *
        (t * (𝒵        t + 1) - (c : ℝ) * (𝒵        (c : ℝ) + 1)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hc_pos ht.1.le
    refine mul_nonneg (mul_nonneg (by norm_num) (𝓳                ht_pos.le _)) (sub_nonneg.mpr ?_)
    have hlog_c : 0 ≤ 𝒵        (c : ℝ) := 𝔪               hc1
    have hlog_le : 𝒵        (c : ℝ) ≤ 𝒵        t := Real.log_le_log hc_pos ht.1.le
    exact mul_le_mul ht.1.le (by linarith) (by linarith) ht_pos.le
  have hcont : ContinuousOn G (Set.Icc (c : ℝ) ((c + 1 : ℕ) : ℝ)) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : G (c : ℝ) ≤ G ((c + 1 : ℕ) : ℝ) := by
    have hlt : (c : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast 𝒸           c
    exact monotoneOn_of_deriv_nonneg (convex_Icc (c : ℝ) ((c + 1 : ℕ) : ℝ))
      hcont (fun t ht => by rw [interior_Icc] at ht; exact (hderiv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
      (by
        intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv t ⟨ht.1.le, ht.2.le⟩).deriv]
        exact hderiv_nn t ht)
      (𝖏.mpr                hlt) (𝖉.mpr                 hlt) hlt
  have hW_eq : ∀ n : ℕ, 1 ≤ n → W (n : ℝ) = -w n := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := 𝒾.mpr            (by omega)
    dsimp [W, w]
    rw [𝖕             hn_pos.le, one_div, neg_inj, inv_inj]
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, 𝖖             hn_pos,
      Real.rpow_one, 𝖄                ]
  have hH_eq : ∀ n : ℕ, 1 ≤ n → H (n : ℝ) = -h n := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := 𝒾.mpr            (by omega)
    dsimp [H, h]
    rw [𝖕             hn_pos.le, ← 𝖄                ]; ring
  dsimp [G] at hmono
  rw [hW_eq c hc, hW_eq (c + 1) (by omega), hH_eq c hc, hH_eq (c + 1) (by omega)] at hmono
  linarith

private lemma divisor_tail_partial_le {N : ℕ} (hN : 1 ≤ N) (L : ℕ) :
    (∑ k ∈ 𝒰            (L + 1),
      ((N + k).divisors.card : ℝ) / (((N + k : ℕ) : ℝ) * 𝒞         ((N + k : ℕ) : ℝ))) ≤
      (3 * 𝒵        (N : ℝ) + 9) / 𝒞         (N : ℝ) := by
  let a : ℕ → ℝ := fun c => (c.divisors.card : ℝ)
  let w : ℕ → ℝ := fun n => 1 / ((n : ℝ) * 𝒞         (n : ℝ))
  let h : ℕ → ℝ := fun n => (3 * 𝒵        (n : ℝ) + 9) / 𝒞         (n : ℝ)
  let P : ℕ → ℝ := fun x => ∑ c ∈ 𝒱          1 x, a c
  have hrew : (∑ k ∈ 𝒰            (L + 1),
      ((N + k).divisors.card : ℝ) / (((N + k : ℕ) : ℝ) * 𝒞         ((N + k : ℕ) : ℝ))) =
      ∑ k ∈ 𝒰            (L + 1), w (N + k) • a (N + k) := by
    refine 𝒢                rfl fun k _ => by simp only [w, a, smul_eq_mul, one_div, inv_mul_eq_div]
  rw [hrew, abel_sum_nat a w N L hN]
  simp only [smul_eq_mul]
  have hw_sub_nn : ∀ c : ℕ, 1 ≤ c → 0 ≤ w c - w (c + 1) := fun c hc => by
    dsimp [w]
    refine sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) ?_)
    have hle : (c : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast 𝒸           c
    exact mul_le_mul hle (𝓌                 hle) (𝓆                _) (by positivity)
  have hP_nn : 0 ≤ w N * P (N - 1) :=
    mul_nonneg (by dsimp [w]; positivity) (Ŋ                 fun c _ => 𝒴               _)
  have hP_le : ∀ c : ℕ, 1 ≤ c → P c ≤ (c : ℝ) * (𝒵        (c : ℝ) + 1) := fun c hc => by
    have := sum_divisors_card_le c
    rwa [if_neg (by omega : c ≠ 0)] at this
  have htop : w (N + L) * P (N + L) ≤
      (𝒵        ((N + L : ℕ) : ℝ) + 1) / 𝒞         ((N + L : ℕ) : ℝ) := by
    have hNL : (0 : ℝ) < ((N + L : ℕ) : ℝ) := 𝒾.mpr            (by omega)
    calc w (N + L) * P (N + L)
        ≤ w (N + L) * (((N + L : ℕ) : ℝ) * (𝒵        ((N + L : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hP_le (N + L) (by omega)) (by dsimp [w]; positivity)
      _ = (𝒵        ((N + L : ℕ) : ℝ) + 1) / 𝒞         ((N + L : ℕ) : ℝ) := by
          dsimp [w]; field_simp
  have hsum_le : (∑ k ∈ 𝒰            L, (w (N + k) - w (N + k + 1)) * P (N + k)) ≤
      h N - h (N + L) := by
    calc (∑ k ∈ 𝒰            L, (w (N + k) - w (N + k + 1)) * P (N + k))
        ≤ ∑ k ∈ 𝒰            L, (h (N + k) - h (N + k + 1)) := by
          refine 𝓇                 fun k _ => ?_
          calc (w (N + k) - w (N + k + 1)) * P (N + k)
              ≤ (w (N + k) - w (N + k + 1)) *
                  (((N + k : ℕ) : ℝ) * (𝒵        ((N + k : ℕ) : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left (hP_le (N + k) (by omega)) (hw_sub_nn (N + k) (by omega))
            _ = ((N + k : ℕ) : ℝ) * (𝒵        ((N + k : ℕ) : ℝ) + 1) *
                  (w (N + k) - w (N + k + 1)) := by ring
            _ ≤ h (N + k) - h (N + k + 1) := divisor_step_le (N + k) (by omega)
      _ = h N - h (N + L) := by
          clear hrew htop
          induction L with
          | zero => simp
          | succ L ih => rw [𝓙                    , ih]; ring
  have hrem : (𝒵        ((N + L : ℕ) : ℝ) + 1) / 𝒞         ((N + L : ℕ) : ℝ) ≤ h (N + L) := by
    dsimp [h]
    refine div_le_div_of_nonneg_right ?_ (𝓆                _)
    have : 0 ≤ 𝒵        ((N + L : ℕ) : ℝ) := 𝔪               (by exact_mod_cast (show 1 ≤ N + L by omega))
    linarith
  linarith

private lemma rpow_tail_partial_le {N : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (L : ℕ) :
    (1 / 2 : ℝ) * (∑ k ∈ 𝒰            L,
      ((N + k : ℕ) : ℝ) ^ θ / (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ))) ≤
      (N : ℝ) ^ (θ - 1) * (1 / (1 - θ)) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hstep : ∀ c : ℕ, N + 1 ≤ c →
      (c : ℝ) ^ θ / ((c : ℝ) * ((c + 1 : ℕ) : ℝ)) ≤
        (((c - 1 : ℕ) : ℝ) ^ (θ - 1) - (c : ℝ) ^ (θ - 1)) / (1 - θ) := fun c hc => by
    have hc_pos : (0 : ℝ) < (c : ℝ) := 𝒾.mpr            (by omega)
    have hcm_pos : (0 : ℝ) < ((c - 1 : ℕ) : ℝ) := 𝒾.mpr            (by omega)
    have h1 : (c : ℝ) ^ θ / ((c : ℝ) * ((c + 1 : ℕ) : ℝ)) ≤ (c : ℝ) ^ (θ - 2) := by
      have hle : (c : ℝ) * (c : ℝ) ≤ (c : ℝ) * ((c + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast 𝒸           c) hc_pos.le
      calc (c : ℝ) ^ θ / ((c : ℝ) * ((c + 1 : ℕ) : ℝ))
          ≤ (c : ℝ) ^ θ / ((c : ℝ) * (c : ℝ)) :=
            div_le_div_of_nonneg_left (𝓳                hc_pos.le θ) (by positivity) hle
        _ = (c : ℝ) ^ (θ - 2) := by
            rw [show (c : ℝ) * (c : ℝ) = (c : ℝ) ^ (2 : ℝ) by rw [← sq, ← Real.rpow_natCast]; norm_num,
              ← Real.rpow_sub hc_pos]
    refine h1.trans ?_
    let F : ℝ → ℝ := fun t => -t ^ (θ - 1) / (1 - θ) - (c : ℝ) ^ (θ - 2) * t
    have hdF : ∀ t ∈ Set.Icc ((c - 1 : ℕ) : ℝ) (c : ℝ),
        HasDerivAt F (t ^ (θ - 2) - (c : ℝ) ^ (θ - 2)) t := fun t ht => by
      have ht_pos : 0 < t := lt_of_lt_of_le hcm_pos ht.1
      have hd1 := ((𝔔                          (p := θ - 1) (Or.inl ht_pos.ne')).neg).div_const (1 - θ)
      have hd2 := (hasDerivAt_id t).const_mul ((c : ℝ) ^ (θ - 2))
      have h1 := hd1.sub hd2
      have heq : -((θ - 1) * t ^ (θ - 1 - 1)) / (1 - θ) - (c : ℝ) ^ (θ - 2) * 1 =
          t ^ (θ - 2) - (c : ℝ) ^ (θ - 2) := by
        rw [show θ - 1 - 1 = θ - 2 by ring,
          show -((θ - 1) * t ^ (θ - 2)) = (1 - θ) * t ^ (θ - 2) by ring,
          mul_div_cancel_left₀ _ h1θ.ne', mul_one]
      rwa [heq] at h1
    have hle_cc : ((c - 1 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast 𝔧          c 1
    have hmono : F ((c - 1 : ℕ) : ℝ) ≤ F (c : ℝ) :=
      monotoneOn_of_deriv_nonneg (convex_Icc ((c - 1 : ℕ) : ℝ) (c : ℝ))
        (fun t ht => (hdF t ht).continuousAt.continuousWithinAt)
        (fun t ht => by rw [interior_Icc] at ht; exact (hdF t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hdF t ⟨ht.1.le, ht.2.le⟩).deriv]
          refine sub_nonneg.mpr ?_
          have ht_pos : 0 < t := lt_of_lt_of_le hcm_pos ht.1.le
          exact Real.rpow_le_rpow_of_nonpos ht_pos ht.2.le (by linarith))
        (𝖏.mpr                hle_cc) (𝖉.mpr                 hle_cc) hle_cc
    dsimp [F] at hmono
    have hdiff : (c : ℝ) - ((c - 1 : ℕ) : ℝ) = 1 := by
      rw [𝕫            (by omega : 1 ≤ c), 𝔩           ]; ring
    have : (c : ℝ) ^ (θ - 2) * ((c : ℝ) - ((c - 1 : ℕ) : ℝ)) ≤
        (((c - 1 : ℕ) : ℝ) ^ (θ - 1) - (c : ℝ) ^ (θ - 1)) / (1 - θ) := by
      have : -((c : ℝ) ^ (θ - 1)) / (1 - θ) - (-(((c - 1 : ℕ) : ℝ) ^ (θ - 1)) / (1 - θ)) =
          (((c - 1 : ℕ) : ℝ) ^ (θ - 1) - (c : ℝ) ^ (θ - 1)) / (1 - θ) := by ring
      linarith
    rwa [hdiff, mul_one] at this
  have hN_pos : (0 : ℝ) < (N : ℝ) := 𝒾.mpr            (by omega)
  cases L with
  | zero =>
    simp only [𝔗                , 𝔀               , mul_zero]
    exact mul_nonneg (𝓳                hN_pos.le _) (by positivity)
  | succ L =>
    rw [𝕝                     , add_zero]
    have hfirst : (N : ℝ) ^ θ / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (θ - 1) := by
      have h2 : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N + 1 by omega)
      calc (N : ℝ) ^ θ / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))
          = ((N : ℝ) ^ θ / (N : ℝ)) / ((N + 1 : ℕ) : ℝ) := by rw [div_div]
        _ = (N : ℝ) ^ (θ - 1) / ((N + 1 : ℕ) : ℝ) := by
            congr 1; rw [𝔸                 hN_pos.ne', div_eq_mul_inv]
        _ ≤ (N : ℝ) ^ (θ - 1) / 2 :=
            div_le_div_of_nonneg_left (𝓳                hN_pos.le _) (by norm_num) h2
        _ = (1 / 2 : ℝ) * (N : ℝ) ^ (θ - 1) := by ring
    have hrest : (∑ k ∈ 𝒰            L,
        ((N + (k + 1) : ℕ) : ℝ) ^ θ /
          (((N + (k + 1) : ℕ) : ℝ) * ((N + (k + 1) + 1 : ℕ) : ℝ))) ≤
        (N : ℝ) ^ (θ - 1) / (1 - θ) := by
      calc _ ≤ ∑ k ∈ 𝒰            L,
            (((N + k : ℕ) : ℝ) ^ (θ - 1) - ((N + k + 1 : ℕ) : ℝ) ^ (θ - 1)) / (1 - θ) := by
            refine 𝓇                 fun k _ => ?_
            simpa [show N + (k + 1) - 1 = N + k by omega,
              show N + (k + 1) = N + k + 1 by ring] using hstep (N + (k + 1)) (by omega)
        _ = ((N : ℝ) ^ (θ - 1) - ((N + L : ℕ) : ℝ) ^ (θ - 1)) / (1 - θ) := by
            induction L with
            | zero => simp
            | succ L ih => rw [𝓙                    , ih]; ring
        _ ≤ (N : ℝ) ^ (θ - 1) / (1 - θ) := by
            refine div_le_div_of_nonneg_right ?_ h1θ.le
            have : (0 : ℝ) ≤ ((N + L : ℕ) : ℝ) ^ (θ - 1) := 𝓳                (𝒴               _) _
            linarith
    have hcoef : (1 / 4 : ℝ) + (1 / 2 : ℝ) * (1 / (1 - θ)) ≤ 1 / (1 - θ) := by
      have : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (1 / (1 - θ)) := by
        have h1le : (1 : ℝ) ≤ 1 / (1 - θ) := (one_le_div h1θ).mpr (by linarith)
        linarith
      linarith
    have hnn : 0 ≤ (N : ℝ) ^ (θ - 1) := 𝓳                hN_pos.le _
    calc (1 / 2 : ℝ) * ((∑ k ∈ 𝒰            L, _) + (N : ℝ) ^ θ / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)))
        ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ (θ - 1) / (1 - θ) + (1 / 2 : ℝ) * (N : ℝ) ^ (θ - 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hrest hfirst) (by norm_num)
      _ = (N : ℝ) ^ (θ - 1) * ((1 / 4 : ℝ) + (1 / 2 : ℝ) * (1 / (1 - θ))) := by ring
      _ ≤ (N : ℝ) ^ (θ - 1) * (1 / (1 - θ)) := mul_le_mul_of_nonneg_left hcoef hnn

/-! ### Section 5: Assembly of the main theorem -/

theorem main_proof :
    ∀ (a b : ℤ) (N : ℕ), 1 ≤ N →
      let K := 4 * Real.pi * 𝒞         (Int.natAbs (a * b) : ℝ)
      let g := Nat.gcd a.natAbs b.natAbs
      Summable (fun k : ℕ => term a b K (N + k)) ∧
      ‖∑' k : ℕ, term a b K (N + k)‖ ≤
        K / 2 * 𝒶        (K / N) * 𝒞         g *
          (3 * 𝒵        N + 9) / 𝒞         N ∧
      ∀ M θ : ℝ, 0 ≤ M → 0 ≤ θ → θ < 1 →
        (∀ x : ℕ, 1 ≤ x → ‖partialSum a b x‖ ≤ M * (x : ℝ) ^ θ) →
        ‖∑' k : ℕ, term a b K (N + k)‖ ≤
          M * K * 𝒶        (K / N) * (N : ℝ) ^ (θ - 1) * (1 / 2 + 1 / (1 - θ)) := by
  intro a b N hN K g
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := 𝒾.mpr            (by omega)
  by_cases hK0 : K = 0
  · have hterm0 : (fun k : ℕ => term a b K (N + k)) = 0 := by
      ext k; simp [term, hK0, besselI₁_zero]
    rw [hterm0]
    refine ⟨summable_zero, ?_, fun M θ hM hθ0 hθ1 _ => ?_⟩
    · have hz : (∑' _ : ℕ, (0 : ℂ)) = 0 := tsum_zero
      change ‖∑' _ : ℕ, (0 : ℂ)‖ ≤ _
      simp [hz, hK0]
    · have hz : (∑' _ : ℕ, (0 : ℂ)) = 0 := tsum_zero
      change ‖∑' _ : ℕ, (0 : ℂ)‖ ≤ _
      simp [hz, hK0]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hall; push Not at hall
    apply hK0; simp [K, hall.1]
  let C₀ : ℝ := K / 2 * 𝒶        (K / (N : ℝ)) * 𝒞         (g : ℝ)
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  let maj : ℕ → ℝ := fun k =>
    C₀ * (((N + k).divisors.card : ℝ) / (((N + k : ℕ) : ℝ) * 𝒞         ((N + k : ℕ) : ℝ)))
  have hterm_le : ∀ k : ℕ, ‖term a b K (N + k)‖ ≤ maj k := fun k => by
    have hc1 : 1 ≤ N + k := by omega
    have hc_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := 𝒾.mpr            (by omega)
    have hKc_nn : 0 ≤ K / ((N + k : ℕ) : ℝ) := div_nonneg hK_nn hc_pos.le
    have hKc_le : K / ((N + k : ℕ) : ℝ) ≤ K / (N : ℝ) :=
      div_le_div_of_nonneg_left hK_nn hN_pos (by exact_mod_cast 𝕌                N k)
    have hbes_nn : 0 ≤ besselI₁ (K / ((N + k : ℕ) : ℝ)) := besselI₁_nonneg hKc_nn
    have hbes_le : besselI₁ (K / ((N + k : ℕ) : ℝ)) ≤
        (K / 2) * 𝒶        (K / (N : ℝ)) / ((N + k : ℕ) : ℝ) := by
      calc besselI₁ (K / ((N + k : ℕ) : ℝ))
          ≤ (K / ((N + k : ℕ) : ℝ)) / 2 * 𝒶        (K / ((N + k : ℕ) : ℝ)) :=
            besselI₁_le hKc_nn
        _ ≤ (K / ((N + k : ℕ) : ℝ)) / 2 * 𝒶        (K / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (𝕍.mpr               hKc_le) (by positivity)
        _ = (K / 2) * 𝒶        (K / (N : ℝ)) / ((N + k : ℕ) : ℝ) := by ring
    have hns := norm_normalizedSum_le a b hc1 hab
    unfold term
    rw [norm_mul, 𝕷                , 𝔍                   hbes_nn]
    calc ‖normalizedSum a b (N + k)‖ * besselI₁ (K / ((N + k : ℕ) : ℝ))
        ≤ (𝒞         (g : ℝ) *
            (((N + k).divisors.card : ℝ) / 𝒞         ((N + k : ℕ) : ℝ))) *
          ((K / 2) * 𝒶        (K / (N : ℝ)) / ((N + k : ℕ) : ℝ)) :=
          mul_le_mul hns hbes_le hbes_nn (by positivity)
      _ = maj k := by dsimp [maj, C₀]; field_simp
  have hmaj_sum : Summable maj := by
    refine summable_of_sum_range_le (fun k => by dsimp [maj]; positivity)
      (c := C₀ * ((3 * 𝒵        (N : ℝ) + 9) / 𝒞         (N : ℝ))) fun n => ?_
    cases n with
    | zero =>
      simp only [𝔗                , 𝔀               ]
      have : 0 ≤ 𝒵        (N : ℝ) := 𝔪               (by exact_mod_cast hN)
      positivity
    | succ L =>
      rw [← 𝒲             ]
      exact mul_le_mul_of_nonneg_left (divisor_tail_partial_le hN L) hC₀_nn
  have hnorm_sum : Summable (fun k : ℕ => ‖term a b K (N + k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj_sum
  have hsum : Summable (fun k : ℕ => term a b K (N + k)) := hnorm_sum.of_norm
  have huncond : ‖∑' k : ℕ, term a b K (N + k)‖ ≤
      K / 2 * 𝒶        (K / (N : ℝ)) * 𝒞         (g : ℝ) *
        (3 * 𝒵        (N : ℝ) + 9) / 𝒞         (N : ℝ) := by
    have hmaj_tsum : (∑' k : ℕ, maj k) ≤
        C₀ * ((3 * 𝒵        (N : ℝ) + 9) / 𝒞         (N : ℝ)) := by
      refine hmaj_sum.tsum_le_of_sum_range_le fun n => ?_
      cases n with
      | zero =>
        simp only [𝔗                , 𝔀               ]
        have : 0 ≤ 𝒵        (N : ℝ) := 𝔪               (by exact_mod_cast hN)
        positivity
      | succ L =>
        rw [← 𝒲             ]
        exact mul_le_mul_of_nonneg_left (divisor_tail_partial_le hN L) hC₀_nn
    calc ‖∑' k : ℕ, term a b K (N + k)‖
        ≤ ∑' k : ℕ, ‖term a b K (N + k)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, maj k := hnorm_sum.tsum_le_tsum hterm_le hmaj_sum
      _ ≤ C₀ * ((3 * 𝒵        (N : ℝ) + 9) / 𝒞         (N : ℝ)) := hmaj_tsum
      _ = K / 2 * 𝒶        (K / (N : ℝ)) * 𝒞         (g : ℝ) *
            (3 * 𝒵        (N : ℝ) + 9) / 𝒞         (N : ℝ) := by dsimp [C₀]; ring
  refine ⟨hsum, huncond, fun M θ hM hθ0 hθ1 hpart => ?_⟩
  let β : ℕ → ℝ := fun c => besselI₁ (K / (c : ℝ))
  let B : ℝ := M * K * 𝒶        (K / (N : ℝ)) * (N : ℝ) ^ (θ - 1) * (1 / 2 + 1 / (1 - θ))
  let topErr : ℕ → ℝ := fun L =>
    M * (K / 2) * 𝒶        (K / (N : ℝ)) * ((N + L : ℕ) : ℝ) ^ (θ - 1)
  have hpartial_le : ∀ L : ℕ,
      ‖∑ k ∈ 𝒰            (L + 1), term a b K (N + k)‖ ≤ topErr L + B := fun L => by
    have hrew : (∑ k ∈ 𝒰            (L + 1), term a b K (N + k)) =
        ∑ k ∈ 𝒰            (L + 1), β (N + k) • normalizedSum a b (N + k) := by
      refine 𝒢                rfl fun k _ => by
        simp [term, β, ĺ                , mul_comm]
    rw [hrew, abel_sum_nat (normalizedSum a b) β N L hN]
    change ‖β (N + L) • partialSum a b (N + L) - β N • partialSum a b (N - 1) +
        ∑ k ∈ 𝒰            L, (β (N + k) - β (N + k + 1)) • partialSum a b (N + k)‖ ≤ _
    have htri : ‖β (N + L) • partialSum a b (N + L) - β N • partialSum a b (N - 1) +
        ∑ k ∈ 𝒰            L, (β (N + k) - β (N + k + 1)) • partialSum a b (N + k)‖ ≤
        ‖β (N + L) • partialSum a b (N + L)‖ + ‖β N • partialSum a b (N - 1)‖ +
          ∑ k ∈ 𝒰            L, ‖(β (N + k) - β (N + k + 1)) • partialSum a b (N + k)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
    have hβ_le : ∀ c : ℕ, N ≤ c → 0 ≤ β c ∧ β c ≤ (K / 2) * 𝒶        (K / (N : ℝ)) / (c : ℝ) := by
      intro c hc
      have hc_pos : (0 : ℝ) < (c : ℝ) := lt_of_lt_of_le hN_pos (by exact_mod_cast hc)
      have hKc : K / (c : ℝ) ≤ K / (N : ℝ) :=
        div_le_div_of_nonneg_left hK_nn hN_pos (by exact_mod_cast hc)
      refine ⟨besselI₁_nonneg (div_nonneg hK_nn hc_pos.le), ?_⟩
      calc besselI₁ (K / (c : ℝ))
          ≤ (K / (c : ℝ)) / 2 * 𝒶        (K / (c : ℝ)) := besselI₁_le (div_nonneg hK_nn hc_pos.le)
        _ ≤ (K / (c : ℝ)) / 2 * 𝒶        (K / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (𝕍.mpr               hKc) (by positivity)
        _ = (K / 2) * 𝒶        (K / (N : ℝ)) / (c : ℝ) := by ring
    have h1 : ‖β (N + L) • partialSum a b (N + L)‖ ≤ topErr L := by
      have hNL_pos : (0 : ℝ) < ((N + L : ℕ) : ℝ) := 𝒾.mpr            (by omega)
      rcases hβ_le (N + L) (𝕌                N L) with ⟨hnn, hup⟩
      rw [norm_smul, 𝔍                   hnn]
      calc β (N + L) * ‖partialSum a b (N + L)‖
          ≤ ((K / 2) * 𝒶        (K / (N : ℝ)) / ((N + L : ℕ) : ℝ)) *
              (M * ((N + L : ℕ) : ℝ) ^ θ) :=
            mul_le_mul hup (hpart (N + L) (by omega)) (norm_nonneg _) (by positivity)
        _ = M * (K / 2) * 𝒶        (K / (N : ℝ)) *
              (((N + L : ℕ) : ℝ) ^ θ / ((N + L : ℕ) : ℝ)) := by ring
        _ = topErr L := by
            dsimp [topErr]; congr 1
            rw [𝔸                 hNL_pos.ne', div_eq_mul_inv]
    have h2 : ‖β N • partialSum a b (N - 1)‖ ≤
        M * K * 𝒶        (K / (N : ℝ)) * (N : ℝ) ^ (θ - 1) * (1 / 2) := by
      rcases hβ_le N le_rfl with ⟨hnn, hup⟩
      rw [norm_smul, 𝔍                   hnn]
      by_cases hN1 : N = 1
      · subst hN1
        have hp0 : partialSum a b 0 = 0 := by simp [partialSum]
        simp only [𝔨           , hp0, norm_zero, mul_zero]
        positivity
      · have hNm : ‖partialSum a b (N - 1)‖ ≤ M * (N : ℝ) ^ θ :=
          (hpart (N - 1) (by omega)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (𝒴               _) (by exact_mod_cast 𝔧          N 1) hθ0) hM)
        calc β N * ‖partialSum a b (N - 1)‖
            ≤ ((K / 2) * 𝒶        (K / (N : ℝ)) / (N : ℝ)) * (M * (N : ℝ) ^ θ) :=
              mul_le_mul hup hNm (norm_nonneg _) (by positivity)
          _ = M * K * 𝒶        (K / (N : ℝ)) * ((N : ℝ) ^ θ / (N : ℝ)) * (1 / 2) := by ring
          _ = M * K * 𝒶        (K / (N : ℝ)) * (N : ℝ) ^ (θ - 1) * (1 / 2) := by
              congr 2
              rw [𝔸                 hN_pos.ne', div_eq_mul_inv]
    have h3 : (∑ k ∈ 𝒰            L, ‖(β (N + k) - β (N + k + 1)) • partialSum a b (N + k)‖) ≤
        M * K * 𝒶        (K / (N : ℝ)) * (N : ℝ) ^ (θ - 1) * (1 / (1 - θ)) := by
      have hterm_k : ∀ k ∈ 𝒰            L,
          ‖(β (N + k) - β (N + k + 1)) • partialSum a b (N + k)‖ ≤
          M * K * 𝒶        (K / (N : ℝ)) *
            ((1 / 2 : ℝ) * (((N + k : ℕ) : ℝ) ^ θ /
              (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ)))) := fun k _ => by
        set c := N + k
        have hc_pos : (0 : ℝ) < (c : ℝ) := 𝒾.mpr            (by omega)
        have hc1_pos : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := 𝒾.mpr            (by omega)
        have hvu : K / ((c + 1 : ℕ) : ℝ) ≤ K / (c : ℝ) :=
          div_le_div_of_nonneg_left hK_nn hc_pos (by exact_mod_cast 𝒸           c)
        have hKc : K / (c : ℝ) ≤ K / (N : ℝ) :=
          div_le_div_of_nonneg_left hK_nn hN_pos (by exact_mod_cast 𝕌                N k)
        rcases besselI₁_sub_bounds (div_nonneg hK_nn hc1_pos.le) hvu with ⟨hsub_nn, hsub_le⟩
        have hdiff_eq : K / (c : ℝ) - K / ((c + 1 : ℕ) : ℝ) =
            K / ((c : ℝ) * ((c + 1 : ℕ) : ℝ)) := by
          field_simp; push_cast; ring
        have hβ_sub : β c - β (c + 1) ≤
            (1 / 2 : ℝ) * K * 𝒶        (K / (N : ℝ)) / ((c : ℝ) * ((c + 1 : ℕ) : ℝ)) := by
          calc β c - β (c + 1)
              ≤ (K / (c : ℝ) - K / ((c + 1 : ℕ) : ℝ)) / 2 * 𝒶        (K / (c : ℝ)) := hsub_le
            _ ≤ (K / (c : ℝ) - K / ((c + 1 : ℕ) : ℝ)) / 2 * 𝒶        (K / (N : ℝ)) :=
                mul_le_mul_of_nonneg_left (𝕍.mpr               hKc) (by linarith)
            _ = (1 / 2 : ℝ) * K * 𝒶        (K / (N : ℝ)) / ((c : ℝ) * ((c + 1 : ℕ) : ℝ)) := by
                rw [hdiff_eq]; ring
        rw [norm_smul, 𝔍                   hsub_nn]
        calc (β c - β (c + 1)) * ‖partialSum a b c‖
            ≤ ((1 / 2 : ℝ) * K * 𝒶        (K / (N : ℝ)) / ((c : ℝ) * ((c + 1 : ℕ) : ℝ))) *
                (M * (c : ℝ) ^ θ) :=
              mul_le_mul hβ_sub (hpart c (by omega)) (norm_nonneg _) (by positivity)
          _ = M * K * 𝒶        (K / (N : ℝ)) *
                ((1 / 2 : ℝ) * ((c : ℝ) ^ θ / ((c : ℝ) * ((c + 1 : ℕ) : ℝ)))) := by ring
      calc _ ≤ ∑ k ∈ 𝒰            L,
            M * K * 𝒶        (K / (N : ℝ)) *
              ((1 / 2 : ℝ) * (((N + k : ℕ) : ℝ) ^ θ /
                (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ)))) :=
            𝓇                 hterm_k
        _ = M * K * 𝒶        (K / (N : ℝ)) *
              ((1 / 2 : ℝ) * ∑ k ∈ 𝒰            L,
                ((N + k : ℕ) : ℝ) ^ θ / (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ))) := by
            rw [← 𝒲             , ← 𝒲             ]
        _ ≤ M * K * 𝒶        (K / (N : ℝ)) * ((N : ℝ) ^ (θ - 1) * (1 / (1 - θ))) :=
            mul_le_mul_of_nonneg_left (rpow_tail_partial_le hN hθ0 hθ1 L) (by positivity)
        _ = M * K * 𝒶        (K / (N : ℝ)) * (N : ℝ) ^ (θ - 1) * (1 / (1 - θ)) := by ring
    have hB : M * K * 𝒶        (K / (N : ℝ)) * (N : ℝ) ^ (θ - 1) * (1 / 2) +
        M * K * 𝒶        (K / (N : ℝ)) * (N : ℝ) ^ (θ - 1) * (1 / (1 - θ)) = B := by
      dsimp [B]; ring
    linarith
  have hlhs_lim : 𝔏             
      (fun L : ℕ => ‖∑ k ∈ 𝒰            (L + 1), term a b K (N + k)‖)
      𝔟            (nhds ‖∑' k : ℕ, term a b K (N + k)‖) :=
    ((hsum.hasSum.tendsto_sum_nat.comp (𝕊                            1)).norm)
  have hrhs_lim : 𝔏              (fun L : ℕ => topErr L + B) 𝔟            (nhds B) := by
    have h0 : 𝔏              topErr 𝔟            (nhds 0) := by
      dsimp [topErr]
      have hrp : 𝔏              (fun L : ℕ => ((N + L : ℕ) : ℝ) ^ (θ - 1))
          𝔟            (nhds 0) :=
        (by
          have ht := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - θ by linarith)
          have heq : (fun x : ℝ => x ^ (-(1 - θ))) = (fun x : ℝ => x ^ (θ - 1)) := by
            ext x; congr 1; ring
          rwa [heq] at ht : 𝔏              (fun x : ℝ => x ^ (θ - 1)) 𝔟            (nhds 0)).comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (by simpa only [add_comm] using 𝕊                            N))
      simpa using hrp.const_mul (M * (K / 2) * 𝒶        (K / (N : ℝ)))
    simpa using h0.add_const B
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Filter.Eventually.of_forall hpartial_le)

end MO377397Proof

theorem OMA.solution : type_of% @OMA.S_mo_377397.main := MO377397Proof.main_proof
