/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit 0f8c047a5bb2e36ccb8978bcf31949b4e7e9733b).
Proof from @shubhamphal (PR #184488, commit cfc38ede8f9c64a7470a23f53a86d738d7a8d867).
Source: https://github.com/lefttosolve2/open-math-agents/blob/cfc38ede8f9c64a7470a23f53a86d738d7a8d867/proofs/mo-263092.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_263092
open Algebra renaming smul_def → 𝒻,smul_mul_assoc → 𝕕,mul_smul_comm → 𝕛
open Complex renaming ofReal_re → 𝓅,ofReal_zero → 𝓇,continuous_ofReal → 𝓋,add_re → 𝓌,ofRealHom → 𝓍,continuousAt_ofReal_cpow_const → 𝓒,one_re → 𝓙,ofReal_im → 𝓾,ofRealCLM → 𝓿,norm_real → 𝔀,abs_re_le_norm → 𝔁,sub_re → 𝔑,continuous_re → 𝔡,neg_re → 𝔧,norm_cpow_eq_rpow_re_of_pos → 𝔮,cpow_add → 𝔷,mul_re → 𝕄,ofRealHom_eq_coe → 𝕒,cpow_natCast → 𝕟,ofReal_mul → 𝕤,ofReal_log → 𝕥,real_smul → 𝕧,zero_re → 𝕬,zero_im → 𝕭,mul_im → 𝕱,I_re → 𝕹,I_im → 𝕺,log → 𝕼,ext → 𝕽,sub_im → Ĕ,re_sum → ĕ,re_add_im → Ė,re → ė,ofReal_prod → Ę,ofReal_pow → ę,ofReal_one → Ě,ofReal_neg → ě,ofReal_mem_slitPlane → Ĝ,ofReal_injective → ĝ,ofReal_cpow → Ğ,ofReal_add → ğ,norm_le_of_forall_mem_frontier_norm_le → Ġ,normSq_eq_norm_sq → ġ,normSq_apply → Ģ,natCast_re → ģ,im_sum → Ĥ,im → ĥ,differentiableOn_dslope → Ħ,cpow_neg_one → ħ,I_sq → Ĩ
open ENNReal renaming ofReal → 𝓘,ofReal_le_ofReal → 𝕐,ofReal_lt_top → đ,measurable_ofReal → Ē,continuous_ofReal → ē
open Finset renaming mem_univ → 𝒢,univ → 𝒩,add_sum_erase → 𝒯,sum_congr → 𝒴,mem_erase → 𝒽,mem_filter → 𝒾,sum_eq_zero_iff → 𝓊,induction_on → 𝓎,sum_le_sum → 𝓚,sum_mul → 𝓥,sum_eq_zero → 𝓨,mem_insert_self → 𝓩,single_le_sum → 𝓯,range → 𝓱,noncommProd_congr → 𝓵,mem_insert_of_mem → 𝓶,prod_insert → 𝓹,sum_insert → 𝔂,card_univ → 𝔈,sum_ite_eq' → 𝔓,sum_nonneg → 𝔖,le_sup → 𝔗,mem_range → 𝔚,mem_coe → 𝔫,sum_subset → 𝔳,prod_empty → 𝔴,sum_empty → 𝔸,sum_const → 𝔹,smul_sum → 𝕃,abs_sum_le_sum_abs → 𝕏,sum_sub_distrib → 𝕙,sum_add_distrib → 𝕚,filter_subset → 𝕠,sum_coe_sort → 𝕡,notMem_erase → 𝕢,insert_erase → 𝕣,mem_product → 𝕦,prod_const → 𝕪,card_range → 𝕫,abs_prod → 𝕰,sum_bij → 𝕴,mul_sum → 𝕵,sup_le → 𝕸,sum_smul → ĩ,sum_singleton → Ī,sum_ite_eq → ī,sum_div → Ĭ,sum_const_zero → ĭ,sum_comm → Į,sum_attach → į,prod_pow_eq_pow_sum → İ,prod_nonneg → ı,prod_congr → Ĳ,notMem_empty → ĳ,noncommProd_insert_of_notMem' → Ĵ,noncommProd_insert_of_notMem → ĵ,noncommProd_eq_pow_card → Ķ,mem_singleton_self → ķ,mem_singleton → ĸ,mem_map → Ĺ,mem_insert → ĺ,mem_image_of_mem → Ļ,finite_toSet → ļ,coe_image → Ľ,card_product → ľ,card_map → Ŀ,card_le_card → ŀ,card_image_le → Ł,card_filter_le → ł
open Fintype renaming card_fin → 𝓣,piFinset → 𝓰,mem_piFinset → 𝔨,card → 𝕔,card_piFinset → 𝕘,card_coe → Đ
open Function renaming update → 𝒞,update_self → 𝒥,update_of_ne → 𝒦,mem_support → 𝔉,Injective → 𝔏,comp_def → č,comp_apply → Ď
open List renaming length_cons → 𝓳,length_nil → 𝔥,foldr_cons → 𝔦,replicate → 𝔬,foldr_nil → 𝔭,finRange → 𝕗,length_reverse → 𝕩,mem_toFinset → 𝕯,cons_append → 𝕳,prod_cons → 𝕻,prod_nil → 𝕾,map_cons → 𝕿,map_nil → 𝖁,toFinset_nil → ő,toFinset_cons → Œ,reverse_nil → œ,reverse_cons → Ŕ,reverseRecOn → ŕ,replicate_zero → Ŗ,replicate_succ → ŗ,nodup_finRange → Ř,nodup_cons → ř,mem_finRange → Ś,length_singleton → ś,length_replicate → Ŝ,length_flatMap → ŝ,length_append → Ş,foldr_append → ş,flatMap_nil → Š,flatMap_cons → š
open MeasureTheory renaming integral_prod_symm → 𝔩,tendsto_integral_filter_of_dominated_convergence → 𝖆,ofReal_integral_eq_lintegral_ofReal → 𝖇,lintegral_iSup' → 𝖈,integral_neg → 𝖉,integral_mul_deriv_eq_deriv_mul_of_integrable → 𝖊,integral_congr_ae → 𝖋,LocallyIntegrable → 𝖌
open MvPolynomial renaming pderiv → 𝒜,map → 𝒪,monomial → 𝒬,C → 𝒱,eval → 𝒶,algebraMap_eq → 𝒷,X → 𝒸,totalDegree_mul → 𝓃,coeff_zero → 𝓈,eval_X → 𝓔,le_totalDegree → 𝓖,induction_on → 𝓗,map_C → 𝓜,pderiv_C → 𝓦,totalDegree_X → 𝓪,totalDegree_monomial_le → 𝓭,coeff_map → 𝓴,totalDegree_smul_le → 𝓸,notMem_support_iff → 𝓻,pderiv_X → 𝓼,eval_eq' → 𝓽,eval_C → 𝔇,coeff_monomial → 𝔊,coeff_pderiv → 𝔍,coeff_sum → 𝔔,map_map → 𝔛,map_X → 𝔣,coeff → 𝔤,totalDegree_pow → 𝔰,mem_support_iff → 𝔱,eval_monomial → 𝔵,totalDegree → 𝕀,coeff_C_mul → 𝕁,totalDegree_finsetProd → 𝖍,totalDegree_add → 𝖎,support_map_subset → 𝖏,smul_monomial → 𝖐,pderiv_one → 𝖑,map_monomial → 𝖒,map_injective → 𝖓,coeff_sub → 𝖔,coeff_add → 𝖕
open Nat renaming cast_zero → 𝓆,add_eq_zero_iff → 𝓐,add_sub_cancel → 𝓑,pos_of_ne_zero → 𝓫,cast_succ → 𝓬,add_le_add → 𝔅,le_succ → 𝔎,cast_le → 𝔘,succ_ne_zero → 𝔞,le_add_right → 𝔟,cast_nonneg → 𝔪,add_le_add_right → 𝔯,add_le_add_left → 𝔲,sub_add_cancel → 𝔶,lt_succ_of_le → 𝕂,zero_le → 𝕆,le_zero → 𝕊,mul_le_mul_right → 𝕨,succ_pos' → 𝖀,succ_pos → 𝖂,succ_mul → 𝖃,le_of_lt → 𝖄,cast_add → 𝖅
open Polynomial renaming aeval → 𝒰,X → 𝒲,C → 𝒵,eval → 𝒿,compRingHom → 𝓺,C_comp → 𝔒,aeval_def → 𝔜,eval_map → 𝔢,coe_compRingHom → 𝔾,C_injective → 𝕎,X_comp → 𝕞,zero_comp → 𝖗,sub_comp → 𝖘,monomial → 𝖙,map_zero → 𝖚,map_injective → 𝖛,induction_on' → 𝖜,exists_eq_pow_rootMultiplicity_mul_and_not_dvd → 𝖝,eval_sub → 𝖞,eval_pow → 𝖟,eval_mul → Ā,eval_monomial → ā,eval_add → Ă,eval_X → ă,eval_C → Ą,dvd_iff_isRoot → ą,comp_assoc → Ć,comp_X → ć,aeval_X → Ĉ,aeval_C → ĉ,add_comp → Ċ,C_eq_zero → ċ,C_eq_natCast → Č
open Real renaming rpow_le_rpow_of_exponent_le → 𝒳,rpow_nonneg → 𝓁,norm_eq_abs → 𝓂,rpow_pos_of_pos → 𝓉,log → 𝓏,rpow_add → 𝓓,rpow_le_rpow_of_exponent_ge → 𝓛,rpow_natCast → 𝓮,dist_eq → 𝓲,rpow_le_one_of_one_le_of_nonpos → 𝓷,rpow_zero → 𝔃,rpow_le_rpow → 𝔄,continuousAt_rpow_const → 𝔐,rpow_mul → 𝔙,log_nonneg → 𝕌,rpow_one → 𝕖,rpow_neg_one → 𝕮,abs_le_sqrt → 𝕲,sqrt_eq_rpow → ń,sqrt → Ņ,sq_sqrt → ņ,rpow_two → Ň,rpow_neg → ň,mul_rpow → ŉ,log_rpow → Ŋ,log_pos → ŋ,log_nonpos → Ō,log_le_sub_one_of_pos → ō,log_le_log → Ŏ,le_sqrt_of_sq_le → ŏ,continuousAt_log → Ő
open Set renaming indicator_of_notMem → 𝒹,indicator_of_mem → 𝓀,indicator → 𝓠,not_nonempty_iff_eq_empty → 𝕍,mem_compl → 𝕝,notMem_empty → 𝕷


/-!
# Reciprocals of Polynomials and Tempered Distributions (MathOverflow 263092)

Let `P` be a complex polynomial in `n` variables, and define `H : ℝⁿ → ℂ` by `H(x) = P(x)⁻¹`
when `P(x) ≠ 0` and `H(x) = 0` on the real zero locus `{x ∈ ℝⁿ : P(x) = 0}`. MathOverflow
question 263092 (also posted as Mathematics Stack Exchange question 2106303) asks whether local
integrability of `H` on `ℝⁿ` implies that the distribution `φ ↦ ∫ H(x) φ(x) dx` extends from
compactly supported smooth test functions to a continuous linear functional on the Schwartz
space `𝓢(ℝⁿ, ℂ)`.

We answer this question unconditionally in the affirmative for every dimension `n : ℕ` and every
complex polynomial `P : MvPolynomial (Fin n) ℂ`. In fact, we prove the sharp weighted-`L¹`
theorem for arbitrary real exponents `β > 0`: whenever `x ↦ ‖P(x)‖ ^ (-β)` (set to `0` on the
zero locus) is locally integrable on `ℝⁿ`, there exists `M : ℕ` such that
`x ↦ ‖P(x)‖ ^ (-β) * (1 + ‖x‖ ^ 2) ^ (-(M : ℝ))` is globally Lebesgue integrable on `ℝⁿ`.
In particular, `L(φ) = ∫ H(x) φ(x) dx` converges absolutely for every Schwartz function
`φ ∈ 𝓢(ℝⁿ, ℂ)` and defines a continuous `ℂ`-linear functional on `𝓢(ℝⁿ, ℂ)`.

## Proof outline

1. **Self-contained Bernstein-Sato functional equation**: For any nonzero real polynomial
   `F ∈ ℝ[x₁, ..., xₙ]`, we construct the Weyl algebra action on the localized module
   `M = K[x₁, ..., xₙ, F⁻¹] · Fˢ` over the rational function field `K = Frac(ℝ[s])`. Using the
   Bernstein filtration and Joseph's commutator-induction injectivity lemma on filtered
   subquotients, we bound the length of descending `Aₙ(K)`-submodule chains in `M`, stabilize
   `Aₙ(K) · (Fʲ Fˢ)`, clear denominators in `ℝ[s]`, and shift `s ↦ s - j` to obtain a nonzero
   polynomial `b ∈ ℝ[s]` and a polynomial differential operator `D(s, x, ∂ₓ)` satisfying
   `D(s, x, ∂ₓ)(F(x)^{s+1}) = b(s) F(x)ˢ`.
2. **Holomorphic continuation, pole cancellation, and uniform `dslope` estimate**: Apply the
   functional equation to `F = (Re P)² + (Im P)²` with compactly supported `C^{D+1}` cutoffs
   `ψ_R(x) = (1 + ‖x‖²)^{-M} max(0, 1 - ‖x‖²/R²)^{D+2}` (`R ≥ 1`). For `Re(s) > D`, iterated
   one-dimensional integration by parts via Fubini gives `b(s) I_R(s) = J_R(s)`. Parametric
   differentiation under the integral extends `I_R` holomorphically to `{Re(s) > -α}` (with
   right-hand continuity at `s = -α`) and `J_R` holomorphically across `s = -α`. Factoring out
   the multiplicity `k` of `-α` in `b(s)`, iterated `dslope` division and the maximum modulus
   principle on a small disk centered at `-α` yield an `R`-independent bound on `I_R(-α)`.
3. **Monotone convergence and Schwartz continuity**: Letting `R → ∞` gives global integrability
   of `F(x)^{-α} (1 + ‖x‖²)^{-M}` (inducting on `⌊α⌋₊` for arbitrary `α > 0`, with `α = 1/2`
   covering `1/P` in a single step). Continuity of `φ ↦ ∫ H(x) φ(x) dx` on `𝓢(ℝⁿ, ℂ)` then
   follows directly from the Schwartz seminorms of order `(0, 0)` and `(2M, 0)`.
-/

namespace Mathoverflow263092

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology

/-! ### Part 1: Self-contained Bernstein-Sato functional equation -/

section BernsteinSato

/-- Coordinate partial derivatives on `MvPolynomial` commute. -/
private lemma pderiv_comm {R : Type*} [CommSemiring R] {n : ℕ}
    (i j : Fin n) (g : MvPolynomial (Fin n) R) :
    𝒜                   i (𝒜                   j g) =
      𝒜                   j (𝒜                   i g) := by
  classical
  ext d
  simp only [𝔍                        , Finsupp.add_apply, add_assoc]
  rw [add_comm (Finsupp.single j 1) (Finsupp.single i 1)]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := fun h => hij h.symm
    simp only [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hji, add_zero]
    ring

/-- The total degree of a partial derivative is at most the total degree of the polynomial. -/
private lemma totalDegree_pderiv_le {R : Type*} [CommSemiring R] {n : ℕ}
    (i : Fin n) (g : MvPolynomial (Fin n) R) :
    (𝒜                   i g).totalDegree ≤ g.totalDegree := by
  classical
  rw [𝕀                       ]
  refine 𝕸             fun d hd => ?_
  rw [𝔱                           , 𝔍                        ] at hd
  have hd' : d + Finsupp.single i 1 ∈ g.support := by
    rw [𝔱                           ]
    intro h0; apply hd; rw [h0, zero_mul]
  have hsum : d.sum (fun _ e => e) ≤ (d + Finsupp.single i 1).sum (fun _ e => e) := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    exact 𝔟                _ _
  exact hsum.trans (𝓖                           hd')

/-- Partial derivative of a power `f ^ r` in `MvPolynomial`. -/
private lemma pderiv_pow {R : Type*} [CommSemiring R] {n : ℕ}
    (i : Fin n) (f : MvPolynomial (Fin n) R) :
    ∀ r : ℕ, 𝒜                   i (f ^ r) * f =
      (r : MvPolynomial (Fin n) R) * (f ^ r * 𝒜                   i f)
  | 0 => by simp only [pow_zero, 𝖑                      , zero_mul, 𝓆            ]
  | r + 1 => by
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul]
    have ih := pderiv_pow i f r
    have h1 : f ^ r * 𝒜                   i f * f = f ^ (r + 1) * 𝒜                   i f := by
      rw [pow_succ]; ring
    have h2 : f * 𝒜                   i (f ^ r) * f =
        (r : MvPolynomial (Fin n) R) * (f ^ (r + 1) * 𝒜                   i f) := by
      calc f * 𝒜                   i (f ^ r) * f
          = (𝒜                   i (f ^ r) * f) * f := by ring
        _ = (r : MvPolynomial (Fin n) R) * (f ^ r * 𝒜                   i f) * f := by rw [ih]
        _ = (r : MvPolynomial (Fin n) R) * (f ^ (r + 1) * 𝒜                   i f) := by
            rw [pow_succ]; ring
    rw [h1, h2, 𝓬            ]
    ring

private abbrev Ps := Polynomial ℝ
private abbrev Ks := FractionRing Ps
private abbrev Rx (n : ℕ) := MvPolynomial (Fin n) Ks
private abbrev Rxp (n : ℕ) := MvPolynomial (Fin n) Ps

private noncomputable def realToKs : ℝ →+* Ks :=
  (algebraMap Ps Ks).comp 𝒵           

private lemma realToKs_injective : 𝔏                  realToKs :=
  (IsFractionRing.injective Ps Ks).comp 𝕎                     

private noncomputable def sKs : Ks :=
  algebraMap Ps Ks 𝒲           

private noncomputable def liftRealPoly {n : ℕ} (F : MvPolynomial (Fin n) ℝ) : Rx n :=
  𝒪                realToKs F

private noncomputable def liftRealPolyPs {n : ℕ} (F : MvPolynomial (Fin n) ℝ) : Rxp n :=
  𝒪                𝒵            F

private lemma liftRealPoly_ne_zero {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) :
    liftRealPoly F ≠ 0 := by
  intro h0
  apply hF
  ext d
  rw [𝓈                      ]
  have hc := congr_arg (𝔤                  d) h0
  rw [liftRealPoly, 𝓴                     , 𝓈                      , ← map_zero realToKs] at hc
  exact realToKs_injective hc

private lemma liftRealPolyPs_ne_zero {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) :
    liftRealPolyPs F ≠ 0 := by
  intro h0
  apply hF
  ext d
  rw [𝓈                      ]
  have hc := congr_arg (𝔤                  d) h0
  rw [liftRealPolyPs, 𝓴                     , 𝓈                      ,
    ← map_zero 𝒵           ] at hc
  exact 𝕎                      hc

private lemma natCast_Ks_ne_zero {m : ℕ} (hm : m ≠ 0) : (m : Ks) ≠ 0 := by
  intro h0
  have h1 : algebraMap Ps Ks (m : Ps) = algebraMap Ps Ks 0 := by
    simp only [map_natCast, map_zero, h0]
  have h2 : (m : Ps) = 0 := IsFractionRing.injective Ps Ks h1
  have h3 : (m : ℝ) = 0 := by simpa only [← Č                      , ċ                   ] using h2
  exact hm (Nat.cast_eq_zero.mp h3)

private lemma totalDegree_liftRealPoly_le {n : ℕ} (F : MvPolynomial (Fin n) ℝ) :
    (liftRealPoly F).totalDegree ≤ F.totalDegree := by
  classical
  rw [𝕀                       ]
  refine 𝕸             fun d hd => ?_
  exact 𝓖                           (𝖏                               realToKs F hd)

/-- Localized module `K[x₁, ..., xₙ][F⁻¹]` representing `K[x, F⁻¹] · Fˢ`. -/
private abbrev LocMod {n : ℕ} (F : MvPolynomial (Fin n) ℝ) :=
  Localization.Away (liftRealPoly F)

/-- Shorthand for the fraction `g / F^r` in `LocMod F`. -/
private noncomputable def mkF {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (g : Rx n) (r : ℕ) :
    LocMod F :=
  IsLocalization.mk' (LocMod F) g
    ⟨liftRealPoly F ^ r, pow_mem (Submonoid.mem_powers (liftRealPoly F)) r⟩

private lemma mkF_eq_iff {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (g₁ g₂ : Rx n) (r₁ r₂ : ℕ) :
    mkF F g₁ r₁ = mkF F g₂ r₂ ↔
      g₁ * liftRealPoly F ^ r₂ = g₂ * liftRealPoly F ^ r₁ := by
  have hFK : liftRealPoly F ≠ 0 := liftRealPoly_ne_zero hF
  simp only [mkF]
  rw [IsLocalization.mk'_eq_iff_eq,
    IsLocalization.eq_iff_exists (Submonoid.powers (liftRealPoly F))]
  constructor
  · rintro ⟨⟨c, k, rfl⟩, hc⟩
    exact mul_left_cancel₀ (pow_ne_zero k hFK) (by linear_combination hc)
  · intro h
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul]; linear_combination h⟩

private lemma mkF_add {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (g₁ g₂ : Rx n) (r₁ r₂ : ℕ) :
    mkF F g₁ r₁ + mkF F g₂ r₂ =
      mkF F (g₁ * liftRealPoly F ^ r₂ + g₂ * liftRealPoly F ^ r₁) (r₁ + r₂) := by
  simp only [mkF]
  have _ := hF
  refine (IsLocalization.mk'_add (M := Submonoid.powers (liftRealPoly F)) (S := LocMod F) g₁ g₂
    ⟨liftRealPoly F ^ r₁, pow_mem (Submonoid.mem_powers (liftRealPoly F)) r₁⟩
    ⟨liftRealPoly F ^ r₂, pow_mem (Submonoid.mem_powers (liftRealPoly F)) r₂⟩).symm.trans ?_
  congr 1
  exact Subtype.ext (pow_add (liftRealPoly F) r₁ r₂).symm

private lemma mkF_smul {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (c : Ks) (g : Rx n) (r : ℕ) :
    c • mkF F g r = mkF F (c • g) r := by
  have h1 : mkF F g r =
      algebraMap (Rx n) (LocMod F) g *
        IsLocalization.mk' (LocMod F) 1
          ⟨liftRealPoly F ^ r, pow_mem (Submonoid.mem_powers (liftRealPoly F)) r⟩ := by
    rw [mkF, IsLocalization.mk'_eq_mul_mk'_one]
  have h2 : mkF F (c • g) r =
      algebraMap (Rx n) (LocMod F) (c • g) *
        IsLocalization.mk' (LocMod F) 1
          ⟨liftRealPoly F ^ r, pow_mem (Submonoid.mem_powers (liftRealPoly F)) r⟩ := by
    rw [mkF, IsLocalization.mk'_eq_mul_mk'_one]
  rw [h1, h2, 𝒻               , 𝒻               , map_mul, mul_assoc]
  rfl

private lemma exists_mkF {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (x : LocMod F) :
    ∃ (g : Rx n) (r : ℕ), mkF F g r = x := by
  obtain ⟨g, ⟨_, r, rfl⟩, h⟩ :=
    IsLocalization.exists_mk'_eq (Submonoid.powers (liftRealPoly F)) x
  exact ⟨g, r, h⟩

/-- Raw twisted partial derivative `∂ᵢ(g F^{-r} Fˢ) = ((∂ᵢg) F + (s - r) g (∂ᵢF)) F^{-(r+1)} Fˢ`. -/
private noncomputable def rawDeriv {n : ℕ} (F : MvPolynomial (Fin n) ℝ)
    (i : Fin n) (g : Rx n) (r : ℕ) : LocMod F :=
  mkF F (𝒜                   i g * liftRealPoly F +
    (sKs - (r : Ks)) • (g * 𝒜                   i (liftRealPoly F))) (r + 1)

private lemma rawDeriv_congr {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i : Fin n) {g₁ g₂ : Rx n} {r₁ r₂ : ℕ}
    (h : g₁ * liftRealPoly F ^ r₂ = g₂ * liftRealPoly F ^ r₁) :
    rawDeriv F i g₁ r₁ = rawDeriv F i g₂ r₂ := by
  set f := liftRealPoly F
  rw [rawDeriv, rawDeriv, mkF_eq_iff hF]
  have hd := congr_arg (fun p => 𝒜                   i p * f) h
  simp only [Derivation.leibniz, smul_eq_mul, add_mul] at hd
  have hp1 : g₁ * 𝒜                   i (f ^ r₂) * f =
      g₁ * (𝒜                   i (f ^ r₂) * f) := by ring
  have hp2 : g₂ * 𝒜                   i (f ^ r₁) * f =
      g₂ * (𝒜                   i (f ^ r₁) * f) := by ring
  rw [hp1, hp2, pderiv_pow, pderiv_pow] at hd
  simp only [𝒻               , 𝒷                         , map_sub, map_natCast]
  calc (𝒜                   i g₁ * f +
          (𝒱              sKs - (r₁ : Rx n)) * (g₁ * 𝒜                   i f)) * f ^ (r₂ + 1)
      = (g₁ * ((r₂ : Rx n) * (f ^ r₂ * 𝒜                   i f)) +
          f ^ r₂ * 𝒜                   i g₁ * f) * f +
        (𝒱              sKs - (r₁ : Rx n) - (r₂ : Rx n)) *
          (g₁ * f ^ r₂) * (f * 𝒜                   i f) := by
        simp only [pow_succ]; ring
    _ = (g₂ * ((r₁ : Rx n) * (f ^ r₁ * 𝒜                   i f)) +
          f ^ r₁ * 𝒜                   i g₂ * f) * f +
        (𝒱              sKs - (r₁ : Rx n) - (r₂ : Rx n)) *
          (g₂ * f ^ r₁) * (f * 𝒜                   i f) := by
        rw [hd, h]
    _ = (𝒜                   i g₂ * f +
          (𝒱              sKs - (r₂ : Rx n)) * (g₂ * 𝒜                   i f)) * f ^ (r₁ + 1) := by
        simp only [pow_succ]; ring

/-- The twisted derivation `∂ᵢ` as a `Ks`-linear endomorphism of `LocMod F`. -/
private noncomputable def derivOp {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i : Fin n) : Module.End Ks (LocMod F) where
  toFun x :=
    let g := (exists_mkF F x).choose
    let r := (exists_mkF F x).choose_spec.choose
    rawDeriv F i g r
  map_add' x y := by
    have hx : mkF F (exists_mkF F x).choose (exists_mkF F x).choose_spec.choose = x :=
      (exists_mkF F x).choose_spec.choose_spec
    have hy : mkF F (exists_mkF F y).choose (exists_mkF F y).choose_spec.choose = y :=
      (exists_mkF F y).choose_spec.choose_spec
    have hxy : mkF F (exists_mkF F (x + y)).choose
        (exists_mkF F (x + y)).choose_spec.choose = x + y :=
      (exists_mkF F (x + y)).choose_spec.choose_spec
    set gx := (exists_mkF F x).choose
    set rx := (exists_mkF F x).choose_spec.choose
    set gy := (exists_mkF F y).choose
    set ry := (exists_mkF F y).choose_spec.choose
    set f := liftRealPoly F
    have hsum : mkF F (exists_mkF F (x + y)).choose
        (exists_mkF F (x + y)).choose_spec.choose =
        mkF F (gx * f ^ ry + gy * f ^ rx) (rx + ry) := by
      rw [hxy, ← hx, ← hy, mkF_add hF]
    dsimp only
    rw [rawDeriv_congr hF i ((mkF_eq_iff hF _ _ _ _).mp hsum)]
    rw [rawDeriv, rawDeriv, rawDeriv, mkF_add hF, mkF_eq_iff hF]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, add_mul]
    have hp1 : gx * 𝒜                   i (f ^ ry) * f =
        gx * (𝒜                   i (f ^ ry) * f) := by ring
    have hp2 : gy * 𝒜                   i (f ^ rx) * f =
        gy * (𝒜                   i (f ^ rx) * f) := by ring
    rw [hp1, hp2, pderiv_pow, pderiv_pow]
    simp only [𝒻               , 𝒷                         , map_sub, map_add, map_natCast,
      𝖅           , pow_add, pow_one, f]
    ring
  map_smul' c x := by
    dsimp only [RingHom.id_apply]
    have hx : mkF F (exists_mkF F x).choose (exists_mkF F x).choose_spec.choose = x :=
      (exists_mkF F x).choose_spec.choose_spec
    have hcx : mkF F (exists_mkF F (c • x)).choose
        (exists_mkF F (c • x)).choose_spec.choose = c • x :=
      (exists_mkF F (c • x)).choose_spec.choose_spec
    set gx := (exists_mkF F x).choose
    set rx := (exists_mkF F x).choose_spec.choose
    have heq : mkF F (exists_mkF F (c • x)).choose
        (exists_mkF F (c • x)).choose_spec.choose = mkF F (c • gx) rx := by
      rw [hcx, ← hx, mkF_smul]
    rw [rawDeriv_congr hF i ((mkF_eq_iff hF _ _ _ _).mp heq), rawDeriv, rawDeriv, mkF_smul,
      mkF_eq_iff hF]
    have hpd : 𝒜                   i (c • gx) = c • 𝒜                   i gx := by
      rw [𝒻               , 𝒻               , 𝒷                         , Derivation.leibniz,
        𝓦                    ]
      change 𝒱              c * 𝒜                   i gx + gx * 0 =
        𝒱              c * 𝒜                   i gx
      ring
    rw [hpd]
    simp only [𝒻               , 𝒷                         ]
    ring

private lemma derivOp_mkF {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i : Fin n) (g : Rx n) (r : ℕ) :
    derivOp hF i (mkF F g r) =
      mkF F (𝒜                   i g * liftRealPoly F +
        (sKs - (r : Ks)) • (g * 𝒜                   i (liftRealPoly F))) (r + 1) := by
  change rawDeriv F i _ _ = rawDeriv F i g r
  apply rawDeriv_congr hF i
  rw [← mkF_eq_iff hF]
  exact (exists_mkF F (mkF F g r)).choose_spec.choose_spec

/-- Coordinate multiplication `xᵢ` as a `Ks`-linear endomorphism of `LocMod F`. -/
private noncomputable def mulOp {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    Module.End Ks (LocMod F) where
  toFun x := algebraMap (Rx n) (LocMod F) (𝒸              i) * x
  map_add' _ _ := mul_add _ _ _
  map_smul' c x := by
    simp only [RingHom.id_apply, 𝒻               ]
    ring

private lemma mulOp_mkF {n : ℕ} (F : MvPolynomial (Fin n) ℝ)
    (i : Fin n) (g : Rx n) (r : ℕ) :
    mulOp F i (mkF F g r) = mkF F (𝒸              i * g) r := by
  simp only [mulOp, LinearMap.coe_mk, AddHom.coe_mk, mkF]
  rw [IsLocalization.mk'_eq_mul_mk'_one (𝒸              i * g), map_mul, mul_assoc,
    ← IsLocalization.mk'_eq_mul_mk'_one]

private lemma mulOp_comm {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (i j : Fin n) :
    mulOp F i * mulOp F j = mulOp F j * mulOp F i := by
  ext x
  simp only [Module.End.mul_apply, mulOp, LinearMap.coe_mk, AddHom.coe_mk]
  ring

private lemma derivOp_twice_num {n : ℕ} (f : Rx n) (a b : Fin n) (g : Rx n) (r : ℕ) :
    let c : Rx n := 𝒱              sKs - (r : Rx n)
    𝒜                   a (𝒜                   b g * f +
        (sKs - (r : Ks)) • (g * 𝒜                   b f)) * f +
      (sKs - ((r + 1 : ℕ) : Ks)) • ((𝒜                   b g * f +
        (sKs - (r : Ks)) • (g * 𝒜                   b f)) * 𝒜                   a f) =
      (𝒜                   a (𝒜                   b g)) * (f * f) +
      c * ((𝒜                   a g * 𝒜                   b f +
        𝒜                   b g * 𝒜                   a f +
        g * 𝒜                   a (𝒜                   b f)) * f) +
      c * (c - 1) * (g * 𝒜                   a f * 𝒜                   b f) := by
  have hca : 𝒜                   a (𝒱              sKs - (r : Rx n)) = 0 := by
    rw [map_sub, 𝓦                    , ← map_natCast 𝒱              r,
      𝓦                    , sub_self]
  simp only [𝒻               , 𝒷                         , 𝓬            ,
    map_sub, map_add, map_natCast, map_one]
  rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul, hca]
  ring

private lemma derivOp_comm {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) (i j : Fin n) :
    derivOp hF i * derivOp hF j = derivOp hF j * derivOp hF i := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨g, r, rfl⟩ := exists_mkF F x
  rw [Module.End.mul_apply, Module.End.mul_apply,
    derivOp_mkF hF, derivOp_mkF hF, derivOp_mkF hF, derivOp_mkF hF]
  refine congrArg (fun u => mkF F u (r + 1 + 1)) ?_
  let f := liftRealPoly F
  rw [derivOp_twice_num f i j g r, derivOp_twice_num f j i g r,
    pderiv_comm j i g, pderiv_comm j i f,
    add_comm (𝒜                   j g * 𝒜                   i f)
      (𝒜                   i g * 𝒜                   j f),
    mul_assoc g (𝒜                   i f), mul_assoc g (𝒜                   j f),
    mul_comm (𝒜                   j f) (𝒜                   i f)]

private lemma derivOp_mulOp_comm {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i j : Fin n) :
    derivOp hF i * mulOp F j - mulOp F j * derivOp hF i =
      if i = j then 1 else 0 := by
  ext x
  obtain ⟨g, r, rfl⟩ := exists_mkF F x
  set f := liftRealPoly F
  simp only [LinearMap.sub_apply, Module.End.mul_apply, mulOp_mkF, derivOp_mkF hF]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Module.End.one_apply, Derivation.leibniz, 𝓼                    ,
      Pi.single_eq_same, smul_eq_mul]
    rw [sub_eq_iff_eq_add, mkF_add hF, mkF_eq_iff hF]
    simp only [𝒻               , 𝒷                         , pow_succ, mul_one]
    ring
  · have hji : j ≠ i := fun h => hij h.symm
    simp only [hij, ↓reduceIte, LinearMap.zero_apply, Derivation.leibniz, 𝓼                    ,
      Pi.single_eq_of_ne hji, smul_eq_mul]
    rw [sub_eq_zero, mkF_eq_iff hF]
    simp only [𝒻               , 𝒷                         ]
    ring

private lemma derivOp_pow_mulOp_sub {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i j : Fin n) :
    ∀ a : ℕ, derivOp hF j ^ a * mulOp F i - mulOp F i * derivOp hF j ^ a =
      if i = j then (a : Ks) • derivOp hF j ^ (a - 1) else 0
  | 0 => by simp only [pow_zero, one_mul, mul_one, sub_self, 𝓆            , zero_smul, ite_self]
  | a + 1 => by
    have hstep : derivOp hF j ^ (a + 1) * mulOp F i - mulOp F i * derivOp hF j ^ (a + 1) =
        (derivOp hF j ^ a * mulOp F i - mulOp F i * derivOp hF j ^ a) * derivOp hF j +
          derivOp hF j ^ a * (derivOp hF j * mulOp F i - mulOp F i * derivOp hF j) := by
      rw [pow_succ]
      simp only [sub_mul, mul_sub, mul_assoc]; abel
    rw [hstep, derivOp_pow_mulOp_sub hF i j a, derivOp_mulOp_comm hF j i]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, 𝓑                 , mul_one, smul_mul_assoc, 𝓬            , add_smul,
        one_smul]
      cases a with
      | zero => simp only [𝓆            , zero_smul, zero_add]
      | succ b => simp only [𝓑                 , ← pow_succ]
    · have hji : j ≠ i := fun h => hij h.symm
      simp only [hij, hji, ↓reduceIte, zero_mul, mul_zero, add_zero]

private lemma derivOp_mulOp_pow_sub {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i j : Fin n) :
    ∀ b : ℕ, derivOp hF i * mulOp F j ^ b - mulOp F j ^ b * derivOp hF i =
      if i = j then (b : Ks) • mulOp F j ^ (b - 1) else 0
  | 0 => by simp only [pow_zero, mul_one, one_mul, sub_self, 𝓆            , zero_smul, ite_self]
  | b + 1 => by
    have hstep : derivOp hF i * mulOp F j ^ (b + 1) - mulOp F j ^ (b + 1) * derivOp hF i =
        (derivOp hF i * mulOp F j ^ b - mulOp F j ^ b * derivOp hF i) * mulOp F j +
          mulOp F j ^ b * (derivOp hF i * mulOp F j - mulOp F j * derivOp hF i) := by
      rw [pow_succ]
      simp only [sub_mul, mul_sub, mul_assoc]; abel
    rw [hstep, derivOp_mulOp_pow_sub hF i j b, derivOp_mulOp_comm hF i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, 𝓑                 , mul_one, smul_mul_assoc, 𝓬            , add_smul,
        one_smul]
      cases b with
      | zero => simp only [𝓆            , zero_smul, zero_add]
      | succ c => simp only [𝓑                 , ← pow_succ]
    · simp only [hij, ↓reduceIte, zero_mul, mul_zero, add_zero]

/-- Ordered product of commuting endomorphisms over a `Finset`. -/
private noncomputable def finsetOpProd {M : Type*} [AddCommGroup M] [Module Ks M]
    {ι : Type*} (s : Finset ι) (f : ι → Module.End Ks M)
    (hf : ∀ i j, f i * f j = f j * f i) : Module.End Ks M :=
  s.noncommProd f (fun i _ j _ _ => hf i j)

private lemma finsetOpProd_empty {M : Type*} [AddCommGroup M] [Module Ks M]
    {ι : Type*} (f : ι → Module.End Ks M) (hf : ∀ a b, f a * f b = f b * f a) :
    finsetOpProd (∅ : Finset ι) f hf = 1 := rfl

private lemma finsetOpProd_insert {M : Type*} [AddCommGroup M] [Module Ks M]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {a : ι} (ha : a ∉ s)
    (f : ι → Module.End Ks M) (hf : ∀ u v, f u * f v = f v * f u) :
    finsetOpProd (insert a s) f hf = f a * finsetOpProd s f hf :=
  ĵ                                   s a f (fun u _ v _ _ => hf u v) ha

private lemma finsetOpProd_erase_mul {M : Type*} [AddCommGroup M] [Module Ks M]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {i : ι} (hi : i ∈ s)
    (f : ι → Module.End Ks M) (hf : ∀ a b, f a * f b = f b * f a) :
    finsetOpProd s f hf = finsetOpProd (s.erase i) f hf * f i := by
  have h := Ĵ                                    (s.erase i) i f
    (fun u _ v _ _ => hf u v) (𝕢                   i s)
  change finsetOpProd (insert i (s.erase i)) f hf = finsetOpProd (s.erase i) f hf * f i at h
  rwa [𝕣                   hi] at h

private lemma finsetOpProd_mul_erase {M : Type*} [AddCommGroup M] [Module Ks M]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {i : ι} (hi : i ∈ s)
    (f : ι → Module.End Ks M) (hf : ∀ a b, f a * f b = f b * f a) :
    finsetOpProd s f hf = f i * finsetOpProd (s.erase i) f hf := by
  have h := finsetOpProd_insert (s.erase i) (𝕢                   i s) f hf
  rwa [𝕣                   hi] at h

private lemma finsetOpProd_comm_of_forall {M : Type*} [AddCommGroup M] [Module Ks M]
    {ι : Type*} (s : Finset ι) (f : ι → Module.End Ks M)
    (hf : ∀ a b, f a * f b = f b * f a) (g : Module.End Ks M)
    (hg : ∀ j ∈ s, f j * g = g * f j) :
    finsetOpProd s f hf * g = g * finsetOpProd s f hf := by
  classical
  induction s using 𝓎                   with
  | empty => rw [finsetOpProd_empty, one_mul, mul_one]
  | insert a s ha ih =>
    have h1 : finsetOpProd (insert a s) f hf = f a * finsetOpProd s f hf :=
      finsetOpProd_insert s ha f hf
    rw [h1, mul_assoc, ih (fun j hj => hg j (𝓶                        hj)), ← mul_assoc,
      hg a (𝓩                      a s), mul_assoc]

private lemma op_pow_comm {M : Type*} [AddCommGroup M] [Module Ks M]
    {A B : Module.End Ks M} (h : A * B = B * A) (a b : ℕ) :
    A ^ a * B ^ b = B ^ b * A ^ a :=
  (Commute.pow_pow h a b).eq

/-- Normally ordered Weyl monomial `x^β ∂^α` acting on `LocMod F`. -/
private noncomputable def weylMon {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (β α : Fin n → ℕ) : Module.End Ks (LocMod F) :=
  finsetOpProd 𝒩           (fun j => mulOp F j ^ β j)
    (fun a b => op_pow_comm (mulOp_comm F a b) _ _) *
  finsetOpProd 𝒩           (fun j => derivOp hF j ^ α j)
    (fun a b => op_pow_comm (derivOp_comm hF a b) _ _)

private lemma weylMon_zero_zero {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) :
    weylMon hF 0 0 = 1 := by
  unfold weylMon finsetOpProd
  simp only [Pi.zero_apply, pow_zero, Ķ                             , one_pow, mul_one]

private lemma weylMon_comm_mulOp {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (β α : Fin n → ℕ) (i : Fin n) :
    weylMon hF β α * mulOp F i - mulOp F i * weylMon hF β α =
      (α i : Ks) • weylMon hF β (𝒞               α i (α i - 1)) := by
  have hm_comm : ∀ a b, mulOp F a ^ β a * mulOp F b ^ β b =
      mulOp F b ^ β b * mulOp F a ^ β a :=
    fun a b => op_pow_comm (mulOp_comm F a b) _ _
  have hd_comm : ∀ a b, derivOp hF a ^ α a * derivOp hF b ^ α b =
      derivOp hF b ^ α b * derivOp hF a ^ α a :=
    fun a b => op_pow_comm (derivOp_comm hF a b) _ _
  set P := finsetOpProd 𝒩           (fun j => mulOp F j ^ β j) hm_comm
  set Qrest := finsetOpProd (𝒩.erase           i) (fun j => derivOp hF j ^ α j) hd_comm
  have hP : P * mulOp F i = mulOp F i * P :=
    finsetOpProd_comm_of_forall _ _ hm_comm _ fun j _ =>
      (Commute.pow_left (mulOp_comm F j i) (β j)).eq
  have hQrest : Qrest * mulOp F i = mulOp F i * Qrest := by
    refine finsetOpProd_comm_of_forall _ _ hd_comm _ fun j hj => ?_
    have hji : i ≠ j := fun h => (𝒽.mp                hj).1 h.symm
    have hc := derivOp_pow_mulOp_sub hF i j (α j)
    rw [if_neg hji, sub_eq_zero] at hc
    exact hc
  have hQ : finsetOpProd 𝒩           (fun j => derivOp hF j ^ α j) hd_comm =
      Qrest * derivOp hF i ^ α i :=
    finsetOpProd_erase_mul 𝒩           (𝒢               i) _ hd_comm
  let α' := 𝒞               α i (α i - 1)
  have hd'_comm : ∀ a b, derivOp hF a ^ α' a * derivOp hF b ^ α' b =
      derivOp hF b ^ α' b * derivOp hF a ^ α' a :=
    fun a b => op_pow_comm (derivOp_comm hF a b) _ _
  have hQ' : finsetOpProd 𝒩           (fun j => derivOp hF j ^ α' j) hd'_comm =
      Qrest * derivOp hF i ^ (α i - 1) := by
    rw [finsetOpProd_erase_mul 𝒩           (𝒢               i) _ hd'_comm]
    simp only [α', 𝒥                   ]
    congr 1
    exact 𝓵                        rfl
      (fun j hj => by simp only [𝒦                     (𝒽.mp                hj).1]) _
  change P * _ * mulOp F i - mulOp F i * (P * _) = (α i : Ks) • (P * _)
  rw [hQ, hQ']
  have hsub : P * (Qrest * derivOp hF i ^ α i) * mulOp F i -
        mulOp F i * (P * (Qrest * derivOp hF i ^ α i)) =
      P * Qrest * (derivOp hF i ^ α i * mulOp F i - mulOp F i * derivOp hF i ^ α i) := by
    calc P * (Qrest * derivOp hF i ^ α i) * mulOp F i -
            mulOp F i * (P * (Qrest * derivOp hF i ^ α i))
        = P * Qrest * (derivOp hF i ^ α i * mulOp F i) -
            (mulOp F i * P) * Qrest * derivOp hF i ^ α i := by noncomm_ring
      _ = P * Qrest * (derivOp hF i ^ α i * mulOp F i) -
            P * (mulOp F i * Qrest) * derivOp hF i ^ α i := by rw [← hP]; noncomm_ring
      _ = P * Qrest * (derivOp hF i ^ α i * mulOp F i - mulOp F i * derivOp hF i ^ α i) := by
            rw [← hQrest, mul_sub]; simp only [mul_assoc]
  rw [hsub, derivOp_pow_mulOp_sub hF i i (α i), if_pos rfl, mul_smul_comm, mul_assoc]

private lemma weylMon_comm_derivOp {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (β α : Fin n → ℕ) (i : Fin n) :
    derivOp hF i * weylMon hF β α - weylMon hF β α * derivOp hF i =
      (β i : Ks) • weylMon hF (𝒞               β i (β i - 1)) α := by
  have hm_comm : ∀ a b, mulOp F a ^ β a * mulOp F b ^ β b =
      mulOp F b ^ β b * mulOp F a ^ β a :=
    fun a b => op_pow_comm (mulOp_comm F a b) _ _
  have hd_comm : ∀ a b, derivOp hF a ^ α a * derivOp hF b ^ α b =
      derivOp hF b ^ α b * derivOp hF a ^ α a :=
    fun a b => op_pow_comm (derivOp_comm hF a b) _ _
  set Q := finsetOpProd 𝒩           (fun j => derivOp hF j ^ α j) hd_comm
  set Prest := finsetOpProd (𝒩.erase           i) (fun j => mulOp F j ^ β j) hm_comm
  have hQ : Q * derivOp hF i = derivOp hF i * Q :=
    finsetOpProd_comm_of_forall _ _ hd_comm _ fun j _ =>
      (Commute.pow_left (derivOp_comm hF j i) (α j)).eq
  have hPrest : Prest * derivOp hF i = derivOp hF i * Prest := by
    refine finsetOpProd_comm_of_forall _ _ hm_comm _ fun j hj => ?_
    have hij : i ≠ j := fun h => (𝒽.mp                hj).1 h.symm
    have hc := derivOp_mulOp_pow_sub hF i j (β j)
    rw [if_neg hij, sub_eq_zero] at hc
    exact hc.symm
  have hP : finsetOpProd 𝒩           (fun j => mulOp F j ^ β j) hm_comm =
      mulOp F i ^ β i * Prest :=
    finsetOpProd_mul_erase 𝒩           (𝒢               i) _ hm_comm
  let β' := 𝒞               β i (β i - 1)
  have hm'_comm : ∀ a b, mulOp F a ^ β' a * mulOp F b ^ β' b =
      mulOp F b ^ β' b * mulOp F a ^ β' a :=
    fun a b => op_pow_comm (mulOp_comm F a b) _ _
  have hP' : finsetOpProd 𝒩           (fun j => mulOp F j ^ β' j) hm'_comm =
      mulOp F i ^ (β i - 1) * Prest := by
    rw [finsetOpProd_mul_erase 𝒩           (𝒢               i) _ hm'_comm]
    simp only [β', 𝒥                   ]
    congr 1
    exact 𝓵                        rfl
      (fun j hj => by simp only [𝒦                     (𝒽.mp                hj).1]) _
  change derivOp hF i * (_ * Q) - (_ * Q) * derivOp hF i = (β i : Ks) • (_ * Q)
  rw [hP, hP']
  have hsub : derivOp hF i * (mulOp F i ^ β i * Prest * Q) -
        mulOp F i ^ β i * Prest * Q * derivOp hF i =
      (derivOp hF i * mulOp F i ^ β i - mulOp F i ^ β i * derivOp hF i) * (Prest * Q) := by
    calc derivOp hF i * (mulOp F i ^ β i * Prest * Q) -
            mulOp F i ^ β i * Prest * Q * derivOp hF i
        = (derivOp hF i * mulOp F i ^ β i) * (Prest * Q) -
            mulOp F i ^ β i * Prest * (Q * derivOp hF i) := by noncomm_ring
      _ = (derivOp hF i * mulOp F i ^ β i) * (Prest * Q) -
            mulOp F i ^ β i * (Prest * derivOp hF i) * Q := by rw [hQ]; noncomm_ring
      _ = (derivOp hF i * mulOp F i ^ β i - mulOp F i ^ β i * derivOp hF i) * (Prest * Q) := by
            rw [hPrest, sub_mul]; simp only [mul_assoc]
  rw [hsub, derivOp_mulOp_pow_sub hF i i (β i), if_pos rfl, smul_mul_assoc, mul_assoc]

private lemma mulOp_weylMon {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (β α : Fin n → ℕ) (i : Fin n) :
    mulOp F i * weylMon hF β α = weylMon hF (𝒞               β i (β i + 1)) α := by
  unfold weylMon
  rw [← mul_assoc]
  congr 1
  rw [finsetOpProd_mul_erase 𝒩           (𝒢               i),
    finsetOpProd_mul_erase 𝒩           (𝒢               i)]
  simp only [𝒥                   , pow_succ', ← mul_assoc]
  congr 1
  exact 𝓵                        rfl
    (fun j hj => by simp only [𝒦                     (𝒽.mp                hj).1]) _

private lemma weylMon_derivOp {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (β α : Fin n → ℕ) (i : Fin n) :
    weylMon hF β α * derivOp hF i = weylMon hF β (𝒞               α i (α i + 1)) := by
  unfold weylMon
  rw [mul_assoc]
  congr 1
  rw [finsetOpProd_erase_mul 𝒩           (𝒢               i),
    finsetOpProd_erase_mul 𝒩           (𝒢               i)]
  simp only [𝒥                   , pow_succ, mul_assoc]
  congr 1
  exact 𝓵                        rfl
    (fun j hj => by simp only [𝒦                     (𝒽.mp                hj).1]) _

/-- Total Bernstein order `|β| + |α|` of a Weyl multi-index pair. -/
private def weylDeg {n : ℕ} (p : (Fin n → ℕ) × (Fin n → ℕ)) : ℕ :=
  (∑ i, p.1 i) + ∑ i, p.2 i

/-- Finite index set of Weyl monomials of Bernstein order at most `k`. -/
private def weylIdx (n k : ℕ) : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
  ((𝓰                fun _ : Fin n => 𝓱            (k + 1)) ×ˢ
    (𝓰                fun _ : Fin n => 𝓱            (k + 1))).filter (fun p => weylDeg p ≤ k)

private lemma mem_weylIdx {n k : ℕ} {p : (Fin n → ℕ) × (Fin n → ℕ)} :
    p ∈ weylIdx n k ↔ weylDeg p ≤ k := by
  simp only [weylIdx, 𝒾                , 𝕦                 , 𝔨                   ,
    𝔚               , and_iff_right_iff_imp]
  intro h
  refine ⟨fun i => 𝕂                 ?_, fun i => 𝕂                 ?_⟩
  · exact (𝓯                    (fun _ _ => 𝕆           _) (𝒢               i)).trans
      ((𝔟                _ _).trans h)
  · exact (𝓯                    (fun _ _ => 𝕆           _) (𝒢               i)).trans
      ((Nat.le_add_left _ _).trans h)

private lemma card_weylIdx_ge (n q : ℕ) :
    q ^ (2 * n) ≤ (weylIdx n (2 * n * q)).card := by
  let box : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
    (𝓰                fun _ : Fin n => 𝓱            q) ×ˢ
      (𝓰                fun _ : Fin n => 𝓱            q)
  have hsub : box ⊆ weylIdx n (2 * n * q) := by
    intro p hp
    rw [mem_weylIdx, weylDeg]
    simp only [box, 𝕦                 , 𝔨                   , 𝔚               ] at hp
    have h1 : ∑ i, p.1 i ≤ n * q := by
      calc ∑ i : Fin n, p.1 i ≤ ∑ _ : Fin n, q :=
            𝓚                 fun i _ => 𝖄            (hp.1 i)
        _ = n * q := by
            simp only [𝔹               , 𝔈               , 𝓣               , smul_eq_mul]
    have h2 : ∑ i, p.2 i ≤ n * q := by
      calc ∑ i : Fin n, p.2 i ≤ ∑ _ : Fin n, q :=
            𝓚                 fun i _ => 𝖄            (hp.2 i)
        _ = n * q := by
            simp only [𝔹               , 𝔈               , 𝓣               , smul_eq_mul]
    linarith
  have hcard : box.card = q ^ (2 * n) := by
    simp only [box, ľ                  , 𝕘                    , 𝕫                ,
      𝕪                , 𝔈               , 𝓣               ]
    rw [two_mul, pow_add]
  rw [← hcard]
  exact ŀ                   hsub

/-- Module filtration `Γ_k = {g / F^k : deg g ≤ (deg F + 1) k}` on `LocMod F`. -/
private noncomputable def gammaSub {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    Submodule Ks (LocMod F) :=
  let B := (F.totalDegree + 1) * k
  let idx : Finset (Fin n →₀ ℕ) :=
    ((𝓰                fun _ : Fin n => 𝓱            (B + 1)).map
      ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩)
  Submodule.span Ks ((fun d => mkF F (𝒬                     d 1) k) ''
    (idx.filter (fun d => (d.sum fun _ e => e) ≤ B) : Set (Fin n →₀ ℕ)))

private lemma mkF_mem_gammaSub {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (k : ℕ) (g : Rx n)
    (hg : g.totalDegree ≤ (F.totalDegree + 1) * k) :
    mkF F g k ∈ gammaSub F k := by
  classical
  have hdecomp : g = ∑ d ∈ g.support, g.coeff d • 𝒬                     d (1 : Ks) := by
    conv_lhs => rw [g.as_sum]
    refine 𝒴                rfl fun d _ => ?_
    rw [𝖐                         , smul_eq_mul, mul_one]
  have hmk : mkF F g k = ∑ d ∈ g.support, g.coeff d • mkF F (𝒬                     d 1) k := by
    have h1 : ∀ p : Rx n, mkF F p k =
        algebraMap (Rx n) (LocMod F) p *
          IsLocalization.mk' (LocMod F) 1
            ⟨liftRealPoly F ^ k, pow_mem (Submonoid.mem_powers (liftRealPoly F)) k⟩ := fun p => by
      rw [mkF, IsLocalization.mk'_eq_mul_mk'_one]
    conv_lhs => rw [h1 g, hdecomp]
    rw [map_sum, 𝓥             ]
    refine 𝒴                rfl fun d _ => ?_
    rw [← h1, ← mkF_smul]
  rw [hmk]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨d, ?_, rfl⟩
  have hsum : (d.sum fun _ e => e) ≤ (F.totalDegree + 1) * k :=
    (𝓖                           hd).trans hg
  simp only [𝔫             , 𝒾                , Ĺ             , 𝔨                   ,
    𝔚               , Function.Embedding.coeFn_mk]
  refine ⟨⟨fun i => d i, fun i => 𝕂                 ?_, ?_⟩, hsum⟩
  · have hle : d i ≤ d.sum (fun _ e => e) := by
      by_cases hi : i ∈ d.support
      · exact 𝓯                    (f := fun j => d j) (fun _ _ => 𝕆           _) hi
      · simp only [Finsupp.mem_support_iff, not_not] at hi
        rw [hi]; exact 𝕆           _
    exact hle.trans hsum
  · ext i; rfl

private lemma gammaSub_finite {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    Module.Finite Ks (gammaSub F k) :=
  Module.Finite.span_of_finite Ks (Set.Finite.image _ (ļ                   _))

private lemma finrank_gammaSub_le {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    Module.finrank Ks (gammaSub F k) ≤ ((F.totalDegree + 1) * k + 1) ^ n := by
  classical
  let B := (F.totalDegree + 1) * k
  let box := 𝓰                fun _ : Fin n => 𝓱            (B + 1)
  let idx : Finset (Fin n →₀ ℕ) :=
    box.map ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩
  let S : Finset (LocMod F) :=
    (idx.filter (fun d => (d.sum fun _ e => e) ≤ B)).image
      (fun d => mkF F (𝒬                     d 1) k)
  have hEq : gammaSub F k = Submodule.span Ks (S : Set (LocMod F)) := by
    simp only [gammaSub, B, box, idx, S, Ľ               ]
  rw [hEq]
  calc Module.finrank Ks (Submodule.span Ks (S : Set (LocMod F)))
      ≤ S.card := finrank_span_finset_le_card S
    _ ≤ (idx.filter (fun d => (d.sum fun _ e => e) ≤ B)).card := Ł                   
    _ ≤ idx.card := ł                     _ _
    _ = box.card := Ŀ               _
    _ = (B + 1) ^ n := by
      simp only [box, 𝕘                    , 𝕫                , 𝕪                ,
        𝔈               , 𝓣               ]

private lemma gammaSub_step {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) (k : ℕ) :
    gammaSub F k ≤ gammaSub F (k + 1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨d, hd, rfl⟩
  simp only [𝔫             , 𝒾                ] at hd
  dsimp only
  have heq : mkF F (𝒬                     d 1) k =
      mkF F (𝒬                     d 1 * liftRealPoly F) (k + 1) := by
    rw [mkF_eq_iff hF, pow_succ]; ring
  rw [heq]
  apply mkF_mem_gammaSub
  calc (𝒬                     d (1 : Ks) * liftRealPoly F).totalDegree
      ≤ (𝒬                     d (1 : Ks)).totalDegree + (liftRealPoly F).totalDegree :=
        𝓃                            _ _
    _ ≤ (d.sum fun _ e => e) + F.totalDegree :=
        𝔅              (𝓭                                    d (1 : Ks))
          (totalDegree_liftRealPoly_le F)
    _ ≤ (F.totalDegree + 1) * k + F.totalDegree := 𝔯                    hd.2 _
    _ ≤ (F.totalDegree + 1) * (k + 1) := by linarith

private lemma gammaSub_mono {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : gammaSub F k₁ ≤ gammaSub F k₂ := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (gammaSub_step hF _)

private lemma mulOp_mem_gammaSub {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i : Fin n) {k : ℕ} {x : LocMod F} (hx : x ∈ gammaSub F k) :
    mulOp F i x ∈ gammaSub F (k + 1) := by
  refine Submodule.span_induction (p := fun y _ => mulOp F i y ∈ gammaSub F (k + 1)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨d, hd, rfl⟩
    simp only [𝔫             , 𝒾                ] at hd
    rw [mulOp_mkF]
    have heq : mkF F (𝒸              i * 𝒬                     d 1) k =
        mkF F (𝒸              i * 𝒬                     d 1 * liftRealPoly F) (k + 1) := by
      rw [mkF_eq_iff hF, pow_succ]; ring
    rw [heq]
    apply mkF_mem_gammaSub
    have hdeg1 : (𝒸              i * 𝒬                     d (1 : Ks)).totalDegree ≤
        1 + (d.sum fun _ e => e) :=
      (𝓃                            _ _).trans
        (𝔅              (by rw [𝓪                         ])
          (𝓭                                    d (1 : Ks)))
    calc (𝒸              i * 𝒬                     d (1 : Ks) * liftRealPoly F).totalDegree
        ≤ (1 + (d.sum fun _ e => e)) + F.totalDegree :=
          (𝓃                            _ _).trans
            (𝔅              hdeg1 (totalDegree_liftRealPoly_le F))
      _ ≤ (1 + (F.totalDegree + 1) * k) + F.totalDegree :=
          𝔯                    (𝔲                   hd.2 1) _
      _ = (F.totalDegree + 1) * (k + 1) := by ring
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

private lemma derivOp_mem_gammaSub {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i : Fin n) {k : ℕ} {x : LocMod F} (hx : x ∈ gammaSub F k) :
    derivOp hF i x ∈ gammaSub F (k + 1) := by
  refine Submodule.span_induction
    (p := fun y _ => derivOp hF i y ∈ gammaSub F (k + 1)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨d, hd, rfl⟩
    simp only [𝔫             , 𝒾                ] at hd
    rw [derivOp_mkF hF]
    apply mkF_mem_gammaSub
    set g : Rx n := 𝒬                     d 1
    have hg : g.totalDegree ≤ (F.totalDegree + 1) * k :=
      (𝓭                                    d (1 : Ks)).trans hd.2
    have hFdeg : (liftRealPoly F).totalDegree ≤ F.totalDegree := totalDegree_liftRealPoly_le F
    refine (𝖎                            _ _).trans (max_le ?_ ?_)
    · calc (𝒜                   i g * liftRealPoly F).totalDegree
          ≤ g.totalDegree + F.totalDegree :=
            (𝓃                            _ _).trans
              (𝔅              (totalDegree_pderiv_le i g) hFdeg)
        _ ≤ (F.totalDegree + 1) * (k + 1) := by linarith
    · calc ((sKs - (k : Ks)) • (g * 𝒜                   i (liftRealPoly F))).totalDegree
          ≤ (g * 𝒜                   i (liftRealPoly F)).totalDegree :=
            𝓸                                _ _
        _ ≤ g.totalDegree + F.totalDegree :=
            (𝓃                            _ _).trans
              (𝔅              le_rfl ((totalDegree_pderiv_le i _).trans hFdeg))
        _ ≤ (F.totalDegree + 1) * (k + 1) := by linarith
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

private lemma weylMon_mem_gammaSub {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) :
    ∀ (d : ℕ) {β α : Fin n → ℕ}, weylDeg (β, α) = d →
      ∀ {k : ℕ} {x : LocMod F}, x ∈ gammaSub F k → weylMon hF β α x ∈ gammaSub F (k + d)
  | 0, β, α, hd, k, x, hx => by
    have hβ : β = 0 := by
      ext i
      have h1 : ∑ j, β j = 0 := (𝓐.mp                   hd).1
      exact 𝓊.mp                      h1 i (𝒢               i)
    have hα : α = 0 := by
      ext i
      have h2 : ∑ j, α j = 0 := (𝓐.mp                   hd).2
      exact 𝓊.mp                      h2 i (𝒢               i)
    subst hβ; subst hα
    rw [weylMon_zero_zero, Module.End.one_apply, add_zero]
    exact hx
  | d + 1, β, α, hd, k, x, hx => by
    by_cases hβ0 : ∃ i, 0 < β i
    · obtain ⟨i, hi⟩ := hβ0
      let β' := 𝒞               β i (β i - 1)
      have hupd : 𝒞               β' i (β' i + 1) = β := by
        ext j
        by_cases hji : j = i
        · subst hji; simp only [β', 𝒥                   ]; omega
        · simp only [β', 𝒦                     hji]
      have hdeg' : weylDeg (β', α) = d := by
        unfold weylDeg at hd ⊢
        have hs : ∑ j, β j = ∑ j, β' j + 1 := by
          rw [← 𝒯                    _ _ (𝒢               i),
            ← 𝒯                    _ β' (𝒢               i)]
          have her : ∑ j ∈ 𝒩.erase           i, β j = ∑ j ∈ 𝒩.erase           i, β' j :=
            𝒴                rfl fun j hj =>
              (𝒦                     (𝒽.mp                hj).1 _ _).symm
          rw [her]; simp only [β', 𝒥                   ]; omega
        linarith
      have heq : weylMon hF β α = mulOp F i * weylMon hF β' α := by
        rw [mulOp_weylMon, hupd]
      rw [heq, Module.End.mul_apply, ← add_assoc]
      exact mulOp_mem_gammaSub hF i (weylMon_mem_gammaSub hF d hdeg' hx)
    · have hα0 : ∃ i, 0 < α i := by
        by_contra hno
        have hs1 : ∑ j, β j = 0 := 𝓨                  fun j _ => by
          by_contra hj; exact hβ0 ⟨j, 𝓫                  hj⟩
        have hs2 : ∑ j, α j = 0 := 𝓨                  fun j _ => by
          by_contra hj; exact hno ⟨j, 𝓫                  hj⟩
        unfold weylDeg at hd; linarith
      obtain ⟨i, hi⟩ := hα0
      let α' := 𝒞               α i (α i - 1)
      have hupd : 𝒞               α' i (α' i + 1) = α := by
        ext j
        by_cases hji : j = i
        · subst hji; simp only [α', 𝒥                   ]; omega
        · simp only [α', 𝒦                     hji]
      have hdeg' : weylDeg (β, α') = d := by
        unfold weylDeg at hd ⊢
        have hs : ∑ j, α j = ∑ j, α' j + 1 := by
          rw [← 𝒯                    _ _ (𝒢               i),
            ← 𝒯                    _ α' (𝒢               i)]
          have her : ∑ j ∈ 𝒩.erase           i, α j = ∑ j ∈ 𝒩.erase           i, α' j :=
            𝒴                rfl fun j hj =>
              (𝒦                     (𝒽.mp                hj).1 _ _).symm
          rw [her]; simp only [α', 𝒥                   ]; omega
        linarith
      have heq : weylMon hF β α = weylMon hF β α' * derivOp hF i := by
        rw [weylMon_derivOp, hupd]
      rw [heq, Module.End.mul_apply, show k + (d + 1) = (k + 1) + d by omega]
      exact weylMon_mem_gammaSub hF d hdeg' (derivOp_mem_gammaSub hF i hx)

private lemma weylMon_mem_gammaSub_le {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    {d k : ℕ} {β α : Fin n → ℕ} (hd : weylDeg (β, α) ≤ d) {x : LocMod F}
    (hx : x ∈ gammaSub F k) :
    weylMon hF β α x ∈ gammaSub F (k + d) :=
  gammaSub_mono hF (𝔲                   hd k) (weylMon_mem_gammaSub hF _ rfl hx)

private lemma gammaSub_exhaust {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (x : LocMod F) : ∃ k : ℕ, x ∈ gammaSub F k := by
  obtain ⟨g, r, rfl⟩ := exists_mkF F x
  let k := max r g.totalDegree
  refine ⟨k, ?_⟩
  have hrk : r ≤ k := le_max_left _ _
  have hgk : g.totalDegree ≤ k := le_max_right _ _
  have heq : mkF F g r = mkF F (g * liftRealPoly F ^ (k - r)) k := by
    rw [mkF_eq_iff hF, mul_assoc, ← pow_add, 𝔶                  hrk]
  rw [heq]
  apply mkF_mem_gammaSub
  calc (g * liftRealPoly F ^ (k - r)).totalDegree
      ≤ g.totalDegree + (liftRealPoly F ^ (k - r)).totalDegree :=
        𝓃                            _ _
    _ ≤ k + (k - r) * F.totalDegree :=
        𝔅              hgk ((𝔰                            _ _).trans
          (Nat.mul_le_mul_left _ (totalDegree_liftRealPoly_le F)))
    _ ≤ k + k * F.totalDegree :=
        𝔲                   (𝕨                    _ (Nat.sub_le k r)) k
    _ = (F.totalDegree + 1) * k := by ring

/-- A `Ks`-submodule of `LocMod F` is Weyl-invariant if closed under all `xᵢ` and `∂ᵢ`. -/
private def IsWeylInv {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (A : Submodule Ks (LocMod F)) : Prop :=
  ∀ i : Fin n, (∀ x ∈ A, mulOp F i x ∈ A) ∧ (∀ x ∈ A, derivOp hF i x ∈ A)

private lemma IsWeylInv.weylMon_mem {n : ℕ} {F : MvPolynomial (Fin n) ℝ} {hF : F ≠ 0}
    {A : Submodule Ks (LocMod F)} (hA : IsWeylInv hF A) :
    ∀ (d : ℕ) {β α : Fin n → ℕ}, weylDeg (β, α) = d →
      ∀ {x : LocMod F}, x ∈ A → weylMon hF β α x ∈ A
  | 0, β, α, hd, x, hx => by
    have hβ : β = 0 := by
      ext i
      have h1 : ∑ j, β j = 0 := (𝓐.mp                   hd).1
      exact 𝓊.mp                      h1 i (𝒢               i)
    have hα : α = 0 := by
      ext i
      have h2 : ∑ j, α j = 0 := (𝓐.mp                   hd).2
      exact 𝓊.mp                      h2 i (𝒢               i)
    subst hβ; subst hα
    rw [weylMon_zero_zero, Module.End.one_apply]
    exact hx
  | d + 1, β, α, hd, x, hx => by
    by_cases hβ0 : ∃ i, 0 < β i
    · obtain ⟨i, hi⟩ := hβ0
      let β' := 𝒞               β i (β i - 1)
      have hupd : 𝒞               β' i (β' i + 1) = β := by
        ext j
        by_cases hji : j = i
        · subst hji; simp only [β', 𝒥                   ]; omega
        · simp only [β', 𝒦                     hji]
      have hdeg' : weylDeg (β', α) = d := by
        unfold weylDeg at hd ⊢
        have hs : ∑ j, β j = ∑ j, β' j + 1 := by
          rw [← 𝒯                    _ _ (𝒢               i),
            ← 𝒯                    _ β' (𝒢               i)]
          have her : ∑ j ∈ 𝒩.erase           i, β j = ∑ j ∈ 𝒩.erase           i, β' j :=
            𝒴                rfl fun j hj =>
              (𝒦                     (𝒽.mp                hj).1 _ _).symm
          rw [her]; simp only [β', 𝒥                   ]; omega
        linarith
      have heq : weylMon hF β α = mulOp F i * weylMon hF β' α := by rw [mulOp_weylMon, hupd]
      rw [heq, Module.End.mul_apply]
      exact (hA i).1 _ (hA.weylMon_mem d hdeg' hx)
    · have hα0 : ∃ i, 0 < α i := by
        by_contra hno
        have hs1 : ∑ j, β j = 0 := 𝓨                  fun j _ => by
          by_contra hj; exact hβ0 ⟨j, 𝓫                  hj⟩
        have hs2 : ∑ j, α j = 0 := 𝓨                  fun j _ => by
          by_contra hj; exact hno ⟨j, 𝓫                  hj⟩
        unfold weylDeg at hd; linarith
      obtain ⟨i, hi⟩ := hα0
      let α' := 𝒞               α i (α i - 1)
      have hupd : 𝒞               α' i (α' i + 1) = α := by
        ext j
        by_cases hji : j = i
        · subst hji; simp only [α', 𝒥                   ]; omega
        · simp only [α', 𝒦                     hji]
      have hdeg' : weylDeg (β, α') = d := by
        unfold weylDeg at hd ⊢
        have hs : ∑ j, α j = ∑ j, α' j + 1 := by
          rw [← 𝒯                    _ _ (𝒢               i),
            ← 𝒯                    _ α' (𝒢               i)]
          have her : ∑ j ∈ 𝒩.erase           i, α j = ∑ j ∈ 𝒩.erase           i, α' j :=
            𝒴                rfl fun j hj =>
              (𝒦                     (𝒽.mp                hj).1 _ _).symm
          rw [her]; simp only [α', 𝒥                   ]; omega
        linarith
      have heq : weylMon hF β α = weylMon hF β α' * derivOp hF i := by rw [weylMon_derivOp, hupd]
      rw [heq, Module.End.mul_apply]
      exact hA.weylMon_mem d hdeg' ((hA i).2 _ hx)

/-- Joseph's commutator-induction lemma on filtered Weyl-module subquotients. -/
private lemma joseph_vanishing {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    {A B : Submodule Ks (LocMod F)} (hA : IsWeylInv hF A) (hB : IsWeylInv hF B)
    {v₀ : LocMod F} (hvA : v₀ ∈ A) (hvB : v₀ ∉ B) {k₀ : ℕ} (hvk : v₀ ∈ gammaSub F k₀) :
    ∀ (k : ℕ) (c : (Fin n → ℕ) × (Fin n → ℕ) → Ks),
      (∀ x ∈ A ⊓ gammaSub F (k + k₀),
        (∑ p ∈ weylIdx n k, c p • weylMon hF p.1 p.2) x ∈ B) →
      ∀ p ∈ weylIdx n k, c p = 0
  | 0, c, hkill, p, hp => by
    rw [mem_weylIdx, 𝕊          ] at hp
    have hp0 : p = (0, 0) := by
      rcases p with ⟨β, α⟩
      have h1 : β = 0 := funext fun i =>
        𝓊.mp                      (𝓐.mp                   hp).1
          i (𝒢               i)
      have h2 : α = 0 := funext fun i =>
        𝓊.mp                      (𝓐.mp                   hp).2
          i (𝒢               i)
      rw [h1, h2]
    have hidx : weylIdx n 0 = {(0, 0)} := by
      ext q
      simp only [mem_weylIdx, 𝕊          , ĸ                   ]
      constructor
      · intro hq
        rcases q with ⟨β, α⟩
        have h1 : β = 0 := funext fun i =>
          𝓊.mp                      (𝓐.mp                   hq).1 i (𝒢               i)
        have h2 : α = 0 := funext fun i =>
          𝓊.mp                      (𝓐.mp                   hq).2 i (𝒢               i)
        rw [h1, h2]
      · rintro rfl
        simp only [weylDeg, Pi.zero_apply, ĭ                    , add_zero]
    have hv := hkill v₀ ⟨hvA, by rwa [zero_add]⟩
    rw [hidx, Ī                   , weylMon_zero_zero, LinearMap.smul_apply,
      Module.End.one_apply] at hv
    subst hp0
    by_contra hc0
    exact hvB ((Submodule.smul_mem_iff B hc0).mp hv)
  | k + 1, c, hkill, p, hp => by
    let T : Module.End Ks (LocMod F) := ∑ q ∈ weylIdx n (k + 1), c q • weylMon hF q.1 q.2
    have htop_α : ∀ (i : Fin n) (q : (Fin n → ℕ) × (Fin n → ℕ)),
        q ∈ weylIdx n k →
          ((q.2 i + 1 : ℕ) : Ks) * c (q.1, 𝒞               q.2 i (q.2 i + 1)) = 0 := by
      intro i q hq
      let c' : (Fin n → ℕ) × (Fin n → ℕ) → Ks := fun r =>
        ((r.2 i + 1 : ℕ) : Ks) * c (r.1, 𝒞               r.2 i (r.2 i + 1))
      have hcomm : T * mulOp F i - mulOp F i * T =
          ∑ r ∈ weylIdx n k, c' r • weylMon hF r.1 r.2 := by
        simp only [T, 𝓥             , 𝕵             , ← 𝕙                     ,
          𝕕                     , 𝕛                    , ← smul_sub, weylMon_comm_mulOp,
          smul_smul]
        let Spos := (weylIdx n (k + 1)).filter (fun u => 0 < u.2 i)
        have hdrop : ∑ u ∈ weylIdx n (k + 1),
              (c u * (u.2 i : Ks)) • weylMon hF u.1 (𝒞               u.2 i (u.2 i - 1)) =
            ∑ u ∈ Spos,
              (c u * (u.2 i : Ks)) • weylMon hF u.1 (𝒞               u.2 i (u.2 i - 1)) := by
          symm
          refine 𝔳                 (𝕠                    _ _) fun u hu hnu => ?_
          simp only [Spos, 𝒾                , hu, true_and, not_lt, 𝕊          ] at hnu
          simp only [hnu, 𝓆            , mul_zero, zero_smul]
        rw [hdrop]
        refine 𝕴              (fun u _ => (u.1, 𝒞               u.2 i (u.2 i - 1))) ?_ ?_ ?_ ?_
        · intro u hu
          simp only [Spos, 𝒾                , mem_weylIdx] at hu
          rw [mem_weylIdx, weylDeg]
          have hsum : ∑ j, u.2 j = ∑ j, 𝒞               u.2 i (u.2 i - 1) j + 1 := by
            rw [← 𝒯                    _ _ (𝒢               i),
              ← 𝒯                    _ (𝒞               u.2 i (u.2 i - 1)) (𝒢               i)]
            have her : ∑ j ∈ 𝒩.erase           i, u.2 j =
                ∑ j ∈ 𝒩.erase           i, 𝒞               u.2 i (u.2 i - 1) j :=
              𝒴                rfl fun j hj =>
                (𝒦                     (𝒽.mp                hj).1 _ _).symm
            rw [her, 𝒥                   ]; have := hu.2; omega
          have h0 := hu.1; unfold weylDeg at h0; linarith
        · intro u₁ hu₁ u₂ hu₂ heq
          simp only [Spos, 𝒾                ] at hu₁ hu₂
          simp only [Prod.mk.injEq] at heq
          ext j
          · exact congr_fun heq.1 j
          · by_cases hji : j = i
            · subst hji
              have h0 := congr_fun heq.2 j
              simp only [𝒥                   ] at h0
              have := hu₁.2; have := hu₂.2; omega
            · have h0 := congr_fun heq.2 j
              simpa only [𝒦                     hji] using h0
        · intro r hr
          refine ⟨(r.1, 𝒞               r.2 i (r.2 i + 1)), ?_, ?_⟩
          · simp only [Spos, 𝒾                , mem_weylIdx, 𝒥                   ,
              𝖀            , and_true]
            rw [mem_weylIdx] at hr
            unfold weylDeg at hr ⊢
            have hsum : ∑ j, 𝒞               r.2 i (r.2 i + 1) j = ∑ j, r.2 j + 1 := by
              rw [← 𝒯                    _ _ (𝒢               i),
                ← 𝒯                    _ r.2 (𝒢               i), 𝒥                   ]
              have her : ∑ j ∈ 𝒩.erase           i, 𝒞               r.2 i (r.2 i + 1) j =
                  ∑ j ∈ 𝒩.erase           i, r.2 j :=
                𝒴                rfl fun j hj =>
                  𝒦                     (𝒽.mp                hj).1 _ _
              rw [her]; omega
            linarith
          · ext j
            · rfl
            · by_cases hji : j = i
              · subst hji; simp only [𝒥                   , 𝓑                 ]
              · simp only [𝒦                     hji]
        · intro u hu
          simp only [Spos, 𝒾                ] at hu
          have hpos : 0 < u.2 i := hu.2
          have hupd : 𝒞               (𝒞               u.2 i (u.2 i - 1)) i
              (𝒞               u.2 i (u.2 i - 1) i + 1) = u.2 := by
            ext j
            by_cases hji : j = i
            · subst hji; simp only [𝒥                   ]; omega
            · simp only [𝒦                     hji]
          congr 1; dsimp only [c']
          rw [hupd, 𝒥                   , 𝔶                  hpos, mul_comm]
      have hkill' : ∀ x ∈ A ⊓ gammaSub F (k + k₀),
          (∑ r ∈ weylIdx n k, c' r • weylMon hF r.1 r.2) x ∈ B := by
        intro x ⟨hxA, hxk⟩
        rw [← hcomm, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
        have h1 : T (mulOp F i x) ∈ B := hkill _ ⟨(hA i).1 x hxA, by
          rw [show k + 1 + k₀ = k + k₀ + 1 by omega]; exact mulOp_mem_gammaSub hF i hxk⟩
        have h2 : mulOp F i (T x) ∈ B := (hB i).1 _ (hkill x ⟨hxA,
          gammaSub_mono hF (by omega) hxk⟩)
        exact Submodule.sub_mem B h1 h2
      exact joseph_vanishing hF hA hB hvA hvB hvk k c' hkill' q hq
    have htop_β : ∀ (i : Fin n) (q : (Fin n → ℕ) × (Fin n → ℕ)),
        q ∈ weylIdx n k →
          ((q.1 i + 1 : ℕ) : Ks) * c (𝒞               q.1 i (q.1 i + 1), q.2) = 0 := by
      intro i q hq
      let c' : (Fin n → ℕ) × (Fin n → ℕ) → Ks := fun r =>
        ((r.1 i + 1 : ℕ) : Ks) * c (𝒞               r.1 i (r.1 i + 1), r.2)
      have hcomm : derivOp hF i * T - T * derivOp hF i =
          ∑ r ∈ weylIdx n k, c' r • weylMon hF r.1 r.2 := by
        simp only [T, 𝓥             , 𝕵             , ← 𝕙                     ,
          𝕕                     , 𝕛                    , ← smul_sub, weylMon_comm_derivOp,
          smul_smul]
        let Spos := (weylIdx n (k + 1)).filter (fun u => 0 < u.1 i)
        have hdrop : ∑ u ∈ weylIdx n (k + 1),
              (c u * (u.1 i : Ks)) • weylMon hF (𝒞               u.1 i (u.1 i - 1)) u.2 =
            ∑ u ∈ Spos,
              (c u * (u.1 i : Ks)) • weylMon hF (𝒞               u.1 i (u.1 i - 1)) u.2 := by
          symm
          refine 𝔳                 (𝕠                    _ _) fun u hu hnu => ?_
          simp only [Spos, 𝒾                , hu, true_and, not_lt, 𝕊          ] at hnu
          simp only [hnu, 𝓆            , mul_zero, zero_smul]
        rw [hdrop]
        refine 𝕴              (fun u _ => (𝒞               u.1 i (u.1 i - 1), u.2)) ?_ ?_ ?_ ?_
        · intro u hu
          simp only [Spos, 𝒾                , mem_weylIdx] at hu
          rw [mem_weylIdx, weylDeg]
          have hsum : ∑ j, u.1 j = ∑ j, 𝒞               u.1 i (u.1 i - 1) j + 1 := by
            rw [← 𝒯                    _ _ (𝒢               i),
              ← 𝒯                    _ (𝒞               u.1 i (u.1 i - 1)) (𝒢               i)]
            have her : ∑ j ∈ 𝒩.erase           i, u.1 j =
                ∑ j ∈ 𝒩.erase           i, 𝒞               u.1 i (u.1 i - 1) j :=
              𝒴                rfl fun j hj =>
                (𝒦                     (𝒽.mp                hj).1 _ _).symm
            rw [her, 𝒥                   ]; have := hu.2; omega
          have h0 := hu.1; unfold weylDeg at h0; linarith
        · intro u₁ hu₁ u₂ hu₂ heq
          simp only [Spos, 𝒾                ] at hu₁ hu₂
          simp only [Prod.mk.injEq] at heq
          ext j
          · by_cases hji : j = i
            · subst hji
              have h0 := congr_fun heq.1 j
              simp only [𝒥                   ] at h0
              have := hu₁.2; have := hu₂.2; omega
            · have h0 := congr_fun heq.1 j
              simpa only [𝒦                     hji] using h0
          · exact congr_fun heq.2 j
        · intro r hr
          refine ⟨(𝒞               r.1 i (r.1 i + 1), r.2), ?_, ?_⟩
          · simp only [Spos, 𝒾                , mem_weylIdx, 𝒥                   ,
              𝖀            , and_true]
            rw [mem_weylIdx] at hr
            unfold weylDeg at hr ⊢
            have hsum : ∑ j, 𝒞               r.1 i (r.1 i + 1) j = ∑ j, r.1 j + 1 := by
              rw [← 𝒯                    _ _ (𝒢               i),
                ← 𝒯                    _ r.1 (𝒢               i), 𝒥                   ]
              have her : ∑ j ∈ 𝒩.erase           i, 𝒞               r.1 i (r.1 i + 1) j =
                  ∑ j ∈ 𝒩.erase           i, r.1 j :=
                𝒴                rfl fun j hj =>
                  𝒦                     (𝒽.mp                hj).1 _ _
              rw [her]; omega
            linarith
          · ext j
            · by_cases hji : j = i
              · subst hji; simp only [𝒥                   , 𝓑                 ]
              · simp only [𝒦                     hji]
            · rfl
        · intro u hu
          simp only [Spos, 𝒾                ] at hu
          have hpos : 0 < u.1 i := hu.2
          have hupd : 𝒞               (𝒞               u.1 i (u.1 i - 1)) i
              (𝒞               u.1 i (u.1 i - 1) i + 1) = u.1 := by
            ext j
            by_cases hji : j = i
            · subst hji; simp only [𝒥                   ]; omega
            · simp only [𝒦                     hji]
          congr 1; dsimp only [c']
          rw [hupd, 𝒥                   , 𝔶                  hpos, mul_comm]
      have hkill' : ∀ x ∈ A ⊓ gammaSub F (k + k₀),
          (∑ r ∈ weylIdx n k, c' r • weylMon hF r.1 r.2) x ∈ B := by
        intro x ⟨hxA, hxk⟩
        rw [← hcomm, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
        have h1 : derivOp hF i (T x) ∈ B := (hB i).2 _ (hkill x ⟨hxA,
          gammaSub_mono hF (by omega) hxk⟩)
        have h2 : T (derivOp hF i x) ∈ B := hkill _ ⟨(hA i).2 x hxA, by
          rw [show k + 1 + k₀ = k + k₀ + 1 by omega]; exact derivOp_mem_gammaSub hF i hxk⟩
        exact Submodule.sub_mem B h1 h2
      exact joseph_vanishing hF hA hB hvA hvB hvk k c' hkill' q hq
    have hzero_top : ∀ u : (Fin n → ℕ) × (Fin n → ℕ), weylDeg u = k + 1 → c u = 0 := by
      intro u hu
      by_cases h1 : ∃ i, 0 < u.1 i
      · obtain ⟨i, hi⟩ := h1
        let q : (Fin n → ℕ) × (Fin n → ℕ) := (𝒞               u.1 i (u.1 i - 1), u.2)
        have hqk : q ∈ weylIdx n k := by
          rw [mem_weylIdx, weylDeg]
          have hs : ∑ j, u.1 j = ∑ j, q.1 j + 1 := by
            rw [← 𝒯                    _ _ (𝒢               i),
              ← 𝒯                    _ q.1 (𝒢               i)]
            have her : ∑ j ∈ 𝒩.erase           i, u.1 j = ∑ j ∈ 𝒩.erase           i, q.1 j :=
              𝒴                rfl fun j hj =>
                (𝒦                     (𝒽.mp                hj).1 _ _).symm
            rw [her]; simp only [q, 𝒥                   ]; omega
          unfold weylDeg at hu; linarith
        have hz := htop_β i q hqk
        have hupd : (𝒞               q.1 i (q.1 i + 1), q.2) = u := by
          ext j
          · by_cases hji : j = i
            · subst hji; simp only [q, 𝒥                   ]; omega
            · simp only [q, 𝒦                     hji]
          · rfl
        have hne : ((q.1 i + 1 : ℕ) : Ks) ≠ 0 := natCast_Ks_ne_zero (𝔞                _)
        rw [hupd] at hz
        exact (mul_eq_zero.mp hz).resolve_left hne
      · have h2 : ∃ i, 0 < u.2 i := by
          by_contra hno
          have hs1 : ∑ j, u.1 j = 0 := 𝓨                  fun j _ => by
            by_contra hj; exact h1 ⟨j, 𝓫                  hj⟩
          have hs2 : ∑ j, u.2 j = 0 := 𝓨                  fun j _ => by
            by_contra hj; exact hno ⟨j, 𝓫                  hj⟩
          unfold weylDeg at hu; linarith
        obtain ⟨i, hi⟩ := h2
        let q : (Fin n → ℕ) × (Fin n → ℕ) := (u.1, 𝒞               u.2 i (u.2 i - 1))
        have hqk : q ∈ weylIdx n k := by
          rw [mem_weylIdx, weylDeg]
          have hs : ∑ j, u.2 j = ∑ j, q.2 j + 1 := by
            rw [← 𝒯                    _ _ (𝒢               i),
              ← 𝒯                    _ q.2 (𝒢               i)]
            have her : ∑ j ∈ 𝒩.erase           i, u.2 j = ∑ j ∈ 𝒩.erase           i, q.2 j :=
              𝒴                rfl fun j hj =>
                (𝒦                     (𝒽.mp                hj).1 _ _).symm
            rw [her]; simp only [q, 𝒥                   ]; omega
          unfold weylDeg at hu; linarith
        have hz := htop_α i q hqk
        have hupd : (q.1, 𝒞               q.2 i (q.2 i + 1)) = u := by
          ext j
          · rfl
          · by_cases hji : j = i
            · subst hji; simp only [q, 𝒥                   ]; omega
            · simp only [q, 𝒦                     hji]
        have hne : ((q.2 i + 1 : ℕ) : Ks) ≠ 0 := natCast_Ks_ne_zero (𝔞                _)
        rw [hupd] at hz
        exact (mul_eq_zero.mp hz).resolve_left hne
    have hTeq : T = ∑ r ∈ weylIdx n k, c r • weylMon hF r.1 r.2 := by
      symm
      refine 𝔳                 (fun r hr => mem_weylIdx.mpr ((mem_weylIdx.mp hr).trans
        (𝔎           k))) fun r hr hnr => ?_
      rw [mem_weylIdx] at hr hnr
      rw [hzero_top r (by omega), zero_smul]
    rw [mem_weylIdx] at hp
    by_cases hpk : weylDeg p ≤ k
    · refine joseph_vanishing hF hA hB hvA hvB hvk k c (fun x ⟨hxA, hxk⟩ => ?_)
        p (mem_weylIdx.mpr hpk)
      rw [← hTeq]
      exact hkill x ⟨hxA, gammaSub_mono hF (by omega) hxk⟩
    · exact hzero_top p (by omega)

/-- Bernstein dimension lower bound on any proper Weyl-invariant subquotient `A / B`. -/
private lemma finrank_linearMap_fin {V W : Type*} [AddCommGroup V] [Module Ks V]
    [AddCommGroup W] [Module Ks W] [Module.Finite Ks V] [Module.Finite Ks W] :
    Module.finrank Ks (V →ₗ[Ks] W) = Module.finrank Ks V * Module.finrank Ks W := by
  have heq := LinearEquiv.finrank_eq ((Module.finBasis Ks V).constr Ks (M' := W))
  rw [← heq, Module.finrank_pi_fintype, 𝔹               , 𝔈               ,
    𝓣               , smul_eq_mul]

private noncomputable def weylSubqStep {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    {A : Submodule Ks (LocMod F)} (hA : IsWeylInv hF A) {k₀ k N : ℕ} (hk : 2 * k + k₀ ≤ N)
    (c : weylIdx n k → Ks) :
    ↥(A ⊓ gammaSub F (k + k₀)) →ₗ[Ks] ↥(A ⊓ gammaSub F N) where
  toFun x :=
    ⟨∑ p : weylIdx n k, c p • weylMon hF p.1.1 p.1.2 x.1,
      ⟨Submodule.sum_mem A fun p _ => Submodule.smul_mem A _ (hA.weylMon_mem _ rfl x.2.1),
       Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
         (gammaSub_mono hF (show k + k₀ + k ≤ N by omega)
           (weylMon_mem_gammaSub_le hF (mem_weylIdx.mp p.2) x.2.2))⟩⟩
  map_add' x y := Subtype.ext (by
    simp only [Submodule.coe_add, map_add, smul_add, 𝕚                     ])
  map_smul' r x := Subtype.ext (by
    simp only [SetLike.val_smul, map_smul, smul_comm _ r, ← 𝕃              , RingHom.id_apply])

private lemma exists_injective_weylSubq {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    {A B : Submodule Ks (LocMod F)} (hA : IsWeylInv hF A) (hB : IsWeylInv hF B)
    {v₀ : LocMod F} (hvA : v₀ ∈ A) (hvB : v₀ ∉ B) {k₀ : ℕ} (hvk : v₀ ∈ gammaSub F k₀)
    (k N : ℕ) (hk : 2 * k + k₀ ≤ N) :
    ∃ J : (weylIdx n k → Ks) →ₗ[Ks]
        ((↥(A ⊓ gammaSub F (k + k₀)) ⧸ B.comap (A ⊓ gammaSub F (k + k₀)).subtype) →ₗ[Ks]
         (↥(A ⊓ gammaSub F N) ⧸ B.comap (A ⊓ gammaSub F N).subtype)),
      𝔏                  J := by
  have hmapB : ∀ (c : weylIdx n k → Ks),
      B.comap (A ⊓ gammaSub F (k + k₀)).subtype ≤
        (B.comap (A ⊓ gammaSub F N).subtype).comap (weylSubqStep hF hA hk c) := by
    intro c x hx
    exact Submodule.sum_mem B fun p _ => Submodule.smul_mem B _ (hB.weylMon_mem _ rfl hx)
  refine ⟨
    { toFun := fun c => Submodule.mapQ _ _ (weylSubqStep hF hA hk c) (hmapB c)
      map_add' := fun c₁ c₂ => by
        refine LinearMap.ext fun q0 => Submodule.Quotient.induction_on _ q0 fun x => ?_
        rw [LinearMap.add_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
          Submodule.mapQ_apply, ← Submodule.Quotient.mk_add]
        refine congr_arg Submodule.Quotient.mk (Subtype.ext ?_)
        simp only [weylSubqStep, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_smul,
          𝕚                     , Submodule.coe_add]
      map_smul' := fun r c => by
        refine LinearMap.ext fun q0 => Submodule.Quotient.induction_on _ q0 fun x => ?_
        rw [RingHom.id_apply, LinearMap.smul_apply, Submodule.mapQ_apply,
          Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul]
        refine congr_arg Submodule.Quotient.mk (Subtype.ext ?_)
        simp only [weylSubqStep, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_assoc,
          ← 𝕃              , SetLike.val_smul] }, ?_⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  classical
  let cExt : (Fin n → ℕ) × (Fin n → ℕ) → Ks := fun p =>
    if hp : p ∈ weylIdx n k then c ⟨p, hp⟩ else 0
  have hsum_eq : (∑ p ∈ weylIdx n k, cExt p • weylMon hF p.1 p.2) =
      ∑ p : weylIdx n k, c p • weylMon hF p.1.1 p.1.2 := by
    rw [← į                ]
    exact 𝒴                rfl fun p _ => by simp only [cExt, p.2, ↓reduceDIte]
  have hkill : ∀ x ∈ A ⊓ gammaSub F (k + k₀),
      (∑ p ∈ weylIdx n k, cExt p • weylMon hF p.1 p.2) x ∈ B := by
    intro x hx
    rw [hsum_eq, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    have h0 := LinearMap.congr_fun hc (Submodule.Quotient.mk ⟨x, hx⟩)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.mapQ_apply, LinearMap.zero_apply,
      Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  ext p
  rw [Pi.zero_apply]
  have hz : cExt p.1 = 0 := joseph_vanishing hF hA hB hvA hvB hvk k cExt hkill p.1 p.2
  simpa only [cExt, p.2, ↓reduceDIte] using hz

private lemma finrank_comap_inf {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A B : Submodule R M} (hBA : B ≤ A) (G : Submodule R M) :
    Module.finrank R ↥(B.comap (A ⊓ G).subtype) = Module.finrank R ↥(B ⊓ G) :=
  LinearEquiv.finrank_eq
    { toFun := fun x => ⟨x.1.1, ⟨x.2, x.1.2.2⟩⟩
      invFun := fun y => ⟨⟨y.1, ⟨hBA y.2.1, y.2.2⟩⟩, y.2.1⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }

private lemma injective_mapQ_inclusion {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {U₁ U₂ : Submodule R M} (B : Submodule R M) (h : U₁ ≤ U₂) :
    𝔏                 
      (Submodule.mapQ (B.comap U₁.subtype) (B.comap U₂.subtype)
        (Submodule.inclusion h) (fun _ hx => hx)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q0
  refine Submodule.Quotient.induction_on _ q0 (fun x hq => ?_)
  have hx : Submodule.Quotient.mk (p := B.comap U₂.subtype) (Submodule.inclusion h x) = 0 :=
    LinearMap.mem_ker.mp hq
  rw [Submodule.Quotient.mk_eq_zero] at hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

private lemma card_le_finrank_quot_sq {M ι : Type*} [AddCommGroup M] [Module Ks M]
    [Fintype ι] {U₁ U₂ : Submodule Ks M} (B : Submodule Ks M) (h : U₁ ≤ U₂)
    [Module.Finite Ks U₁] [Module.Finite Ks U₂]
    (J : (ι → Ks) →ₗ[Ks]
      ((↥U₁ ⧸ B.comap U₁.subtype) →ₗ[Ks] (↥U₂ ⧸ B.comap U₂.subtype)))
    (hJ : 𝔏                  J) :
    𝕔            ι ≤ (Module.finrank Ks (↥U₂ ⧸ B.comap U₂.subtype)) ^ 2 := by
  have hd1 : Module.finrank Ks (↥U₁ ⧸ B.comap U₁.subtype) ≤
      Module.finrank Ks (↥U₂ ⧸ B.comap U₂.subtype) :=
    LinearMap.finrank_le_finrank_of_injective (injective_mapQ_inclusion B h)
  have h1 : 𝕔            ι = Module.finrank Ks (ι → Ks) := (Module.finrank_pi (R := Ks)).symm
  have h2 : Module.finrank Ks (ι → Ks) ≤
      Module.finrank Ks ((↥U₁ ⧸ B.comap U₁.subtype) →ₗ[Ks] (↥U₂ ⧸ B.comap U₂.subtype)) :=
    LinearMap.finrank_le_finrank_of_injective hJ
  have h3 : Module.finrank Ks ((↥U₁ ⧸ B.comap U₁.subtype) →ₗ[Ks] (↥U₂ ⧸ B.comap U₂.subtype)) =
      Module.finrank Ks (↥U₁ ⧸ B.comap U₁.subtype) *
        Module.finrank Ks (↥U₂ ⧸ B.comap U₂.subtype) := finrank_linearMap_fin
  rw [sq]
  exact (h1.trans_le (h2.trans_eq h3)).trans (𝕨                    _ hd1)

private lemma finrank_add_le_of_sq_le {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {A B G : Submodule K M} (hBA : B ≤ A) [Module.Finite K ↥(A ⊓ G)] {m : ℕ}
    (hm : m ^ 2 ≤ (Module.finrank K (↥(A ⊓ G) ⧸ B.comap (A ⊓ G).subtype)) ^ 2) :
    m + Module.finrank K ↥(B ⊓ G) ≤ Module.finrank K ↥(A ⊓ G) := by
  have hle : m ≤ Module.finrank K (↥(A ⊓ G) ⧸ B.comap (A ⊓ G).subtype) := by
    by_contra hlt
    have := Nat.pow_lt_pow_left (not_le.mp hlt) (by norm_num : 2 ≠ 0)
    omega
  have hVN := finrank_comap_inf hBA G
  have hadd := Submodule.finrank_quotient_add_finrank (B.comap (A ⊓ G).subtype)
  omega

private lemma subquotient_finrank_lower {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    {A B : Submodule Ks (LocMod F)} (hBA : B ≤ A) (hA : IsWeylInv hF A) (hB : IsWeylInv hF B)
    (hproper : ¬ A ≤ B) :
    ∃ k₀ : ℕ, ∀ q : ℕ, max 1 k₀ ≤ q →
      q ^ n + Module.finrank Ks ↥(B ⊓ gammaSub F ((4 * n + 1) * q)) ≤
        Module.finrank Ks ↥(A ⊓ gammaSub F ((4 * n + 1) * q)) := by
  have hex : ∃ v₀ ∈ A, v₀ ∉ B := by
    by_contra hno
    exact hproper fun x hx => by
      by_contra hxB; exact hno ⟨x, hx, hxB⟩
  obtain ⟨v₀, hvA, hvB⟩ := hex
  obtain ⟨k₀, hvk⟩ := gammaSub_exhaust hF v₀
  refine ⟨k₀, fun q hq => ?_⟩
  have hq1 : 1 ≤ q := (le_max_left 1 k₀).trans hq
  have hqk : k₀ ≤ q := (le_max_right 1 k₀).trans hq
  have hstep : ∀ k N : ℕ, k = 2 * n * q → k + k₀ ≤ N → 2 * k + k₀ ≤ N →
      q ^ n + Module.finrank Ks ↥(B ⊓ gammaSub F N) ≤
        Module.finrank Ks ↥(A ⊓ gammaSub F N) := by
    intro k N hk_eq hk1 hk2
    have : Module.Finite Ks (gammaSub F (k + k₀)) := gammaSub_finite F (k + k₀)
    have : Module.Finite Ks (gammaSub F N) := gammaSub_finite F N
    have : Module.Finite Ks ↥(A ⊓ gammaSub F (k + k₀)) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_right)
        (Submodule.inclusion_injective _)
    have : Module.Finite Ks ↥(A ⊓ gammaSub F N) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_right)
        (Submodule.inclusion_injective _)
    obtain ⟨J, hJ⟩ := exists_injective_weylSubq hF hA hB hvA hvB hvk k N hk2
    have hcard : 𝕔            ↥(weylIdx n k) ≤
        (Module.finrank Ks (↥(A ⊓ gammaSub F N) ⧸ B.comap (A ⊓ gammaSub F N).subtype)) ^ 2 :=
      card_le_finrank_quot_sq B (inf_le_inf_left A (gammaSub_mono hF hk1)) J hJ
    rw [Đ               ] at hcard
    have hqn2 : (q ^ n) ^ 2 ≤ (weylIdx n k).card := by
      rw [← pow_mul, mul_comm n 2, hk_eq]
      exact card_weylIdx_ge n q
    exact finrank_add_le_of_sq_le hBA (hqn2.trans hcard)
  exact hstep (2 * n * q) ((4 * n + 1) * q) rfl (by nlinarith) (by nlinarith)

/-- The cyclic Weyl submodule `Aₙ(K) · (F^j Fˢ)` of `LocMod F`. -/
private noncomputable def cyclicWeyl {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (j : ℕ) : Submodule Ks (LocMod F) :=
  Submodule.span Ks
    {weylMon hF p.1 p.2 (mkF F (liftRealPoly F ^ j) 0) | p : (Fin n → ℕ) × (Fin n → ℕ)}

private lemma isWeylInv_cyclicWeyl {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) (j : ℕ) :
    IsWeylInv hF (cyclicWeyl hF j) := by
  intro i
  constructor
  · intro x hx
    refine Submodule.span_induction
      (p := fun y _ => mulOp F i y ∈ cyclicWeyl hF j) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨β, α⟩, rfl⟩
      rw [← Module.End.mul_apply, mulOp_weylMon]
      exact Submodule.subset_span ⟨(𝒞               β i (β i + 1), α), rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  · intro x hx
    refine Submodule.span_induction
      (p := fun y _ => derivOp hF i y ∈ cyclicWeyl hF j) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨β, α⟩, rfl⟩
      have hrel : derivOp hF i * weylMon hF β α =
          weylMon hF β (𝒞               α i (α i + 1)) +
            (β i : Ks) • weylMon hF (𝒞               β i (β i - 1)) α := by
        rw [← weylMon_derivOp, ← weylMon_comm_derivOp]
        abel
      rw [← Module.End.mul_apply, hrel, LinearMap.add_apply, LinearMap.smul_apply]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span ⟨(β, 𝒞               α i (α i + 1)), rfl⟩
      · exact Submodule.subset_span ⟨(𝒞               β i (β i - 1), α), rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

private lemma poly_mul_mem_of_isWeylInv {n : ℕ} {F : MvPolynomial (Fin n) ℝ} {hF : F ≠ 0}
    {A : Submodule Ks (LocMod F)} (hA : IsWeylInv hF A) (g : Rx n)
    {x : LocMod F} (hx : x ∈ A) :
    algebraMap (Rx n) (LocMod F) g * x ∈ A := by
  induction g using 𝓗                         with
  | C c =>
    have hsm : algebraMap (Rx n) (LocMod F) (𝒱              c) * x = c • x := by
      rw [𝒻               ]; rfl
    rw [hsm]; exact Submodule.smul_mem A c hx
  | add p q hp hq =>
    rw [map_add, add_mul]; exact Submodule.add_mem A hp hq
  | mul_X p i hp =>
    rw [map_mul, mul_comm (algebraMap _ _ p), mul_assoc]
    exact (hA i).1 _ hp

private lemma cyclicWeyl_antitone {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) (j : ℕ) :
    cyclicWeyl hF (j + 1) ≤ cyclicWeyl hF j := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨β, α⟩, rfl⟩
  refine (isWeylInv_cyclicWeyl hF j).weylMon_mem _ rfl ?_
  have hgen : mkF F (liftRealPoly F ^ j) 0 ∈ cyclicWeyl hF j := by
    refine Submodule.subset_span ⟨((0, 0) : (Fin n → ℕ) × (Fin n → ℕ)), ?_⟩
    simp only [weylMon_zero_zero, Module.End.one_apply]
  have hmul : mkF F (liftRealPoly F ^ (j + 1)) 0 =
      algebraMap (Rx n) (LocMod F) (liftRealPoly F) * mkF F (liftRealPoly F ^ j) 0 := by
    rw [mkF, mkF, IsLocalization.mk'_eq_mul_mk'_one,
      IsLocalization.mk'_eq_mul_mk'_one (liftRealPoly F ^ j), ← mul_assoc, ← map_mul, pow_succ']
  rw [hmul]
  exact poly_mul_mem_of_isWeylInv (isWeylInv_cyclicWeyl hF j) (liftRealPoly F) hgen

/-- Stabilization of the descending chain `Aₙ(K) · (F^j Fˢ)`. -/
private lemma exists_cyclicWeyl_stabilize {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) :
    ∃ j : ℕ, mkF F (liftRealPoly F ^ j) 0 ∈ cyclicWeyl hF (j + 1) := by
  let L := ((F.totalDegree + 1) * (4 * n + 1) + 1) ^ n
  by_contra hno
  have hproper : ∀ j : ℕ, ¬ cyclicWeyl hF j ≤ cyclicWeyl hF (j + 1) := by
    intro j hle
    apply hno
    refine ⟨j, hle ?_⟩
    refine Submodule.subset_span ⟨((0, 0) : (Fin n → ℕ) × (Fin n → ℕ)), ?_⟩
    simp only [weylMon_zero_zero, Module.End.one_apply]
  have hstep : ∀ j : ℕ, ∃ k₀ : ℕ, ∀ q : ℕ, max 1 k₀ ≤ q →
      q ^ n + Module.finrank Ks ↥(cyclicWeyl hF (j + 1) ⊓ gammaSub F ((4 * n + 1) * q)) ≤
        Module.finrank Ks ↥(cyclicWeyl hF j ⊓ gammaSub F ((4 * n + 1) * q)) := fun j =>
    subquotient_finrank_lower hF (cyclicWeyl_antitone hF j)
      (isWeylInv_cyclicWeyl hF j) (isWeylInv_cyclicWeyl hF (j + 1)) (hproper j)
  choose kfn hkfn using hstep
  let q : ℕ := 1 + (𝓱            (L + 1)).sup kfn
  have hq1 : 1 ≤ q := 𝔟                1 _
  let N := (4 * n + 1) * q
  have htel : ∀ m : ℕ, m ≤ L + 1 →
      m * q ^ n + Module.finrank Ks ↥(cyclicWeyl hF m ⊓ gammaSub F N) ≤
        Module.finrank Ks ↥(cyclicWeyl hF 0 ⊓ gammaSub F N) := by
    intro m hm
    induction m with
    | zero => simp only [zero_mul, zero_add, le_rfl]
    | succ m ih =>
      have hmq : max 1 (kfn m) ≤ q := by
        refine max_le hq1 ?_
        have : kfn m ≤ (𝓱            (L + 1)).sup kfn :=
          𝔗             (f := kfn) (𝔚.mpr                (by omega))
        omega
      have h1 := hkfn m q hmq
      have h2 := ih (by omega)
      rw [𝖃           ]
      linarith
  have : Module.Finite Ks (gammaSub F N) := gammaSub_finite F N
  have htop : Module.finrank Ks ↥(cyclicWeyl hF 0 ⊓ gammaSub F N) ≤ L * q ^ n := by
    calc Module.finrank Ks ↥(cyclicWeyl hF 0 ⊓ gammaSub F N)
        ≤ Module.finrank Ks (gammaSub F N) :=
          LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective inf_le_right)
      _ ≤ ((F.totalDegree + 1) * N + 1) ^ n := finrank_gammaSub_le F N
      _ ≤ (((F.totalDegree + 1) * (4 * n + 1) + 1) * q) ^ n := by
          refine Nat.pow_le_pow_left ?_ n
          dsimp only [N]
          nlinarith
      _ = L * q ^ n := Nat.mul_pow _ _ _
  have hbot : (L + 1) * q ^ n ≤ L * q ^ n :=
    (𝔟                _ _).trans ((htel (L + 1) le_rfl).trans htop)
  have hqpos : 0 < q ^ n := Nat.pow_pos (by omega)
  rw [𝖃           ] at hbot
  omega

/-- Flatten a multi-index `α : Fin n → ℕ` into a list of coordinate differentiation steps. -/
private def multiIdxToList {n : ℕ} (α : Fin n → ℕ) : List (Fin n) :=
  (𝕗             n).flatMap fun i => 𝔬              (α i) i

private lemma multiIdxToList_length {n : ℕ} (α : Fin n → ℕ) :
    (multiIdxToList α).length = ∑ i, α i := by
  unfold multiIdxToList
  rw [ŝ                  ]
  simp only [Ŝ                    , ← Fin.sum_univ_def]

/-- Polynomial numerator for iterated differentiation of `F^{sp}` along a list of variables:
`∂_L(F^{sp}) = numPoly F sp L · F^{sp - |L|}`. -/
private noncomputable def numPoly {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (sp : Ps) :
    List (Fin n) → Rxp n
  | [] => 1
  | i :: rest =>
    𝒜                   i (numPoly F sp rest) * liftRealPolyPs F +
      𝒱              (sp - (rest.length : Ps)) *
        (numPoly F sp rest * 𝒜                   i (liftRealPolyPs F))

private lemma map_pderiv_eq {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    (φ : R →+* S) (i : Fin n) (g : MvPolynomial (Fin n) R) :
    𝒪                φ (𝒜                   i g) =
      𝒜                   i (𝒪                φ g) := by
  classical
  ext d
  simp only [𝓴                     , 𝔍                        , map_mul, map_add, map_natCast,
    map_one]

private lemma map_liftRealPolyPs {n : ℕ} (F : MvPolynomial (Fin n) ℝ) :
    𝒪                (algebraMap Ps Ks) (liftRealPolyPs F) = liftRealPoly F := by
  rw [liftRealPolyPs, 𝔛                   , liftRealPoly]; rfl

private lemma derivList_mkF_pow {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) (m : ℕ) :
    ∀ L : List (Fin n),
      (L.foldr (fun i acc => derivOp hF i acc) (mkF F (liftRealPoly F ^ m) 0)) =
        mkF F (𝒪                (algebraMap Ps Ks)
            (numPoly F (𝒲            + 𝒵            (m : ℝ)) L) * liftRealPoly F ^ m)
          L.length
  | [] => by simp only [𝔭             , numPoly, map_one, one_mul, 𝔥              ]
  | i :: rest => by
    simp only [𝔦              , 𝓳               ]
    rw [derivList_mkF_pow hF m rest, derivOp_mkF hF, mkF_eq_iff hF]
    congr 1
    set g := 𝒪                (algebraMap Ps Ks)
      (numPoly F (𝒲            + 𝒵            (m : ℝ)) rest)
    set f := liftRealPoly F
    simp only [numPoly, map_add, map_mul, 𝓜                 , map_sub, map_natCast,
      map_liftRealPolyPs, map_pderiv_eq]
    have hleib : 𝒜                   i (g * f ^ m) * f =
        𝒜                   i g * f * f ^ m +
          (m : Rx n) * (g * 𝒜                   i f) * f ^ m := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul]
      have hassoc : g * 𝒜                   i (f ^ m) * f =
          g * (𝒜                   i (f ^ m) * f) := by ring
      rw [hassoc, pderiv_pow]
      ring
    rw [hleib]
    simp only [𝒻               , 𝒷                         , map_sub, map_natCast, sKs, g, f]
    ring

private lemma weylMon_apply_mkF_pow {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (m : ℕ) (β α : Fin n → ℕ) :
    weylMon hF β α (mkF F (liftRealPoly F ^ m) 0) =
      mkF F ((∏ i, 𝒸              i ^ β i) *
          𝒪                (algebraMap Ps Ks)
            (numPoly F (𝒲            + 𝒵            (m : ℝ)) (multiIdxToList α)) *
          liftRealPoly F ^ m)
        (multiIdxToList α).length := by
  have hd_eq : (finsetOpProd 𝒩           (fun j => derivOp hF j ^ α j)
        (fun a b => op_pow_comm (derivOp_comm hF a b) _ _)) =
      (multiIdxToList α).foldr (fun i op => derivOp hF i * op) 1 := by
    have hrep : ∀ (i : Fin n) (k : ℕ) (acc : Module.End Ks (LocMod F)),
        (𝔬              k i).foldr (fun j op => derivOp hF j * op) acc =
          derivOp hF i ^ k * acc := by
      intro i k acc
      induction k with
      | zero => simp only [Ŗ                  , 𝔭             , pow_zero, one_mul]
      | succ k ih =>
        simp only [ŗ                  , 𝔦              , ih, pow_succ', mul_assoc]
    have hflat : ∀ L : List (Fin n),
        (L.flatMap fun i => 𝔬              (α i) i).foldr
            (fun j op => derivOp hF j * op) 1 =
          (L.map fun i => derivOp hF i ^ α i).prod := by
      intro L
      induction L with
      | nil => simp only [Š               , 𝔭             , 𝖁           , 𝕾            ]
      | cons a rest ih =>
        simp only [š                , ş                , 𝕿            , 𝕻             , ih, hrep]
    rw [multiIdxToList, hflat]
    have hlist : ∀ (L : List (Fin n)) (hnd : L.Nodup),
        finsetOpProd L.toFinset (fun j => derivOp hF j ^ α j)
            (fun a b => op_pow_comm (derivOp_comm hF a b) _ _) =
          (L.map fun i => derivOp hF i ^ α i).prod := by
      intro L hnd
      induction L with
      | nil => simp only [ő                , finsetOpProd_empty, 𝖁           , 𝕾            ]
      | cons a rest ih =>
        obtain ⟨ha, hrest⟩ := ř.mp               hnd
        rw [Œ                 , finsetOpProd_insert _ (by simpa only [𝕯                ] using ha),
          ih hrest, 𝕿            , 𝕻             ]
    have huniv : (𝒩           : Finset (Fin n)) = (𝕗             n).toFinset := by
      ext i; simp only [𝒢              , 𝕯                , Ś                ]
    rw [huniv, hlist _ (Ř                   n)]
  have hfold_app : ∀ (L : List (Fin n)) (v : LocMod F),
      (L.foldr (fun i op => derivOp hF i * op) (1 : Module.End Ks (LocMod F))) v =
        L.foldr (fun i acc => derivOp hF i acc) v := by
    intro L v
    induction L with
    | nil => simp only [𝔭             , Module.End.one_apply]
    | cons a rest ih => simp only [𝔦              , Module.End.mul_apply, ih]
  have hm_app : ∀ (s : Finset (Fin n)) (g : Rx n) (r : ℕ),
      finsetOpProd s (fun j => mulOp F j ^ β j)
          (fun a b => op_pow_comm (mulOp_comm F a b) _ _) (mkF F g r) =
        mkF F ((∏ j ∈ s, 𝒸              j ^ β j) * g) r := by
    intro s g r
    induction s using 𝓎                   with
    | empty =>
      rw [finsetOpProd_empty, Module.End.one_apply, 𝔴                , one_mul]
    | insert a s ha ih =>
      have h1 := finsetOpProd_insert s ha (fun j => mulOp F j ^ β j)
        (fun u v => op_pow_comm (mulOp_comm F u v) _ _)
      have hpow : ∀ (k : ℕ) (h : Rx n),
          (mulOp F a ^ k) (mkF F h r) = mkF F (𝒸              a ^ k * h) r := by
        intro k h
        induction k with
        | zero => simp only [pow_zero, Module.End.one_apply, one_mul]
        | succ k ihk =>
          rw [pow_succ', Module.End.mul_apply, ihk, mulOp_mkF, pow_succ', mul_assoc]
      rw [h1, Module.End.mul_apply, ih, hpow, 𝓹                  ha, mul_assoc]
  unfold weylMon
  rw [Module.End.mul_apply, hd_eq, hfold_app, derivList_mkF_pow hF m, hm_app, ← mul_assoc]

private lemma numPoly_shift {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (sp : Ps) (sh : ℝ) :
    ∀ L : List (Fin n),
      𝒪                (𝓺                      (𝒲            - 𝒵            sh))
          (numPoly F sp L) =
        numPoly F (sp.comp (𝒲            - 𝒵            sh)) L
  | [] => by simp only [numPoly, map_one]
  | i :: rest => by
    have hfix : 𝒪                (𝓺                      (𝒲            - 𝒵            sh))
        (liftRealPolyPs F) = liftRealPolyPs F := by
      rw [liftRealPolyPs, 𝔛                   ]
      have hrh : (𝓺                      (𝒲            - 𝒵            sh)).comp 𝒵            =
          (𝒵            : ℝ →+* Ps) := RingHom.ext fun _ => 𝔒                
      rw [hrh]
    simp only [numPoly, map_add, map_mul, map_pderiv_eq, numPoly_shift F sp sh rest, hfix,
      𝓜                 , map_sub, map_natCast, 𝔾                         ]

/-- Clear denominators of a finite family in `Ks = FractionRing Ps`. -/
private lemma clear_denoms {ι : Type*} (S : Finset ι) (c : ι → Ks) :
    ∃ (d : Ps) (q : ι → Ps), d ≠ 0 ∧
      ∀ i ∈ S, algebraMap Ps Ks d * c i = algebraMap Ps Ks (q i) := by
  classical
  induction S using 𝓎                   with
  | empty => exact ⟨1, fun _ => 0, one_ne_zero, fun _ h => False.elim (ĳ                   _ h)⟩
  | insert a S ha ih =>
    obtain ⟨d₁, q₁, hd₁, h₁⟩ := ih
    obtain ⟨num, ⟨den, hden⟩, hca⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors Ps) (c a)
    have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
    have hmul : algebraMap Ps Ks den * c a = algebraMap Ps Ks num := by
      rw [← hca, mul_comm, IsLocalization.mk'_spec]
    refine ⟨d₁ * den, fun i => if i = a then d₁ * num else den * q₁ i,
      mul_ne_zero hd₁ hden0, fun i hi => ?_⟩
    rcases ĺ.mp                 hi with rfl | hiS
    · simp only [↓reduceIte, map_mul, mul_assoc, hmul]
    · have hne : i ≠ a := fun h => ha (h ▸ hiS)
      simp only [hne, ↓reduceIte, map_mul]
      calc algebraMap Ps Ks d₁ * algebraMap Ps Ks den * c i
          = algebraMap Ps Ks den * (algebraMap Ps Ks d₁ * c i) := by ring
        _ = algebraMap Ps Ks den * algebraMap Ps Ks (q₁ i) := by rw [h₁ i hiS]

/-- **Algebraic Bernstein-Sato Functional Equation** (Bernstein 1972): for every nonzero real
polynomial `F ∈ ℝ[x₁, ..., xₙ]`, there exist a nonzero polynomial `b ∈ ℝ[s]`, a finite family
of multi-index pairs `S`, polynomial coefficients `q_p ∈ ℝ[s]`, and an order bound `D : ℕ`
(with `|p.2| ≤ D` for all `p ∈ S`) such that
`∑_{p ∈ S} q_p(s) x^{p.1} numPoly F (s + 1) (toList p.2) F^{D - |p.2|} = b(s) F^{D - 1}`
after multiplying by `F`, i.e. `D(s, x, ∂ₓ)(F^{s+1}) = b(s) F^s`. -/
private theorem bernstein_sato_algebraic {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (hF : F ≠ 0) :
    ∃ (b : Ps) (D : ℕ) (S : Finset ((Fin n → ℕ) × (Fin n → ℕ)))
      (q : (Fin n → ℕ) × (Fin n → ℕ) → Ps),
      b ≠ 0 ∧
      (∀ p ∈ S, (multiIdxToList p.2).length ≤ D) ∧
      (∑ p ∈ S, 𝒱              (q p) * (∏ i, 𝒸              i ^ p.1 i) *
          numPoly F (𝒲            + 1) (multiIdxToList p.2) *
          liftRealPolyPs F ^ (D + 1 - (multiIdxToList p.2).length)) =
        𝒱              b * liftRealPolyPs F ^ D := by
  classical
  obtain ⟨j, hj⟩ := exists_cyclicWeyl_stabilize hF
  rw [cyclicWeyl, Submodule.mem_span_iff_exists_finset_subset] at hj
  obtain ⟨fT, T, hTsub, hfTsupp, hfTsum⟩ := hj
  have hchoose : ∀ t : T, ∃ p : (Fin n → ℕ) × (Fin n → ℕ),
      weylMon hF p.1 p.2 (mkF F (liftRealPoly F ^ (j + 1)) 0) = t.1 :=
    fun t => hTsub t.2
  choose pfn hpfn using hchoose
  let S : Finset ((Fin n → ℕ) × (Fin n → ℕ)) := 𝒩.image           pfn
  let c : (Fin n → ℕ) × (Fin n → ℕ) → Ks := fun p =>
    ∑ t : T, if pfn t = p then fT t.1 else 0
  have hsum : ∑ p ∈ S, c p • weylMon hF p.1 p.2 (mkF F (liftRealPoly F ^ (j + 1)) 0) =
      mkF F (liftRealPoly F ^ j) 0 := by
    rw [← hfTsum]
    have h1 : ∑ a ∈ T, fT a • a =
        ∑ t : T, fT t.1 • weylMon hF (pfn t).1 (pfn t).2
          (mkF F (liftRealPoly F ^ (j + 1)) 0) := by
      rw [← 𝕡                   T]
      exact 𝒴                rfl fun t _ => by rw [hpfn t]
    rw [h1]
    simp only [c, ĩ              , ite_smul, zero_smul]
    rw [Į              ]
    refine 𝒴                rfl fun t _ => ?_
    rw [ī                 S (pfn t), if_pos (Ļ                       pfn (𝒢               t))]
  obtain ⟨d, q₀, hd0, hclear⟩ := clear_denoms S c
  let D : ℕ := S.sup fun p => (multiIdxToList p.2).length
  have hD : ∀ p ∈ S, (multiIdxToList p.2).length ≤ D :=
    fun p hp => 𝔗             (f := fun r => (multiIdxToList r.2).length) hp
  have hscaled := congr_arg (fun z : LocMod F => algebraMap Ps Ks d • z) hsum
  rw [𝕃              , mkF_smul] at hscaled
  have hterm : ∀ p ∈ S,
      algebraMap Ps Ks d • (c p • weylMon hF p.1 p.2 (mkF F (liftRealPoly F ^ (j + 1)) 0)) =
        mkF F (𝒪                (algebraMap Ps Ks)
          (𝒱              (q₀ p) * (∏ i, 𝒸              i ^ p.1 i) *
            numPoly F (𝒲            + 𝒵            ((j + 1 : ℕ) : ℝ)) (multiIdxToList p.2) *
            liftRealPolyPs F ^ (D + 1 - (multiIdxToList p.2).length)) *
          liftRealPoly F ^ j) D := by
    intro p hp
    have hlen := hD p hp
    rw [smul_smul, hclear p hp, weylMon_apply_mkF_pow hF (j + 1), mkF_smul, mkF_eq_iff hF]
    simp only [map_mul, map_prod, map_pow, 𝔣                 , 𝓜                 ,
      map_liftRealPolyPs, 𝒻               , 𝒷                         ]
    have hexp : j + 1 + D = (D + 1 - (multiIdxToList p.2).length) + j +
        (multiIdxToList p.2).length := by omega
    calc 𝒱              (algebraMap Ps Ks (q₀ p)) *
          ((∏ i, 𝒸              i ^ p.1 i) *
            𝒪                (algebraMap Ps Ks)
              (numPoly F (𝒲            + 𝒵            ((j + 1 : ℕ) : ℝ))
                (multiIdxToList p.2)) *
            liftRealPoly F ^ (j + 1)) * liftRealPoly F ^ D
        = 𝒱              (algebraMap Ps Ks (q₀ p)) *
          (∏ i, 𝒸              i ^ p.1 i) *
          𝒪                (algebraMap Ps Ks)
            (numPoly F (𝒲            + 𝒵            ((j + 1 : ℕ) : ℝ))
              (multiIdxToList p.2)) *
          liftRealPoly F ^ (j + 1 + D) := by rw [pow_add]; ring
      _ = 𝒱              (algebraMap Ps Ks (q₀ p)) *
          (∏ i, 𝒸              i ^ p.1 i) *
          𝒪                (algebraMap Ps Ks)
            (numPoly F (𝒲            + 𝒵            ((j + 1 : ℕ) : ℝ))
              (multiIdxToList p.2)) *
          liftRealPoly F ^ (D + 1 - (multiIdxToList p.2).length) *
          liftRealPoly F ^ j * liftRealPoly F ^ (multiIdxToList p.2).length := by
          rw [hexp, pow_add, pow_add]; ring
  have hsum_mkF : ∀ (U : Finset ((Fin n → ℕ) × (Fin n → ℕ)))
      (G : (Fin n → ℕ) × (Fin n → ℕ) → Rx n),
      ∑ p ∈ U, mkF F (G p) D = mkF F (∑ p ∈ U, G p) D := by
    intro U G
    induction U using 𝓎                   with
    | empty =>
      simp only [𝔸               ]
      symm; rw [mkF, IsLocalization.mk'_zero]
    | insert a U ha ih =>
      rw [𝔂                 ha, ih, mkF_add hF, 𝔂                 ha, mkF_eq_iff hF]
      rw [pow_add]; ring
  rw [𝒴                rfl hterm, hsum_mkF, ← 𝓥             , ← map_sum, mkF_eq_iff hF] at hscaled
  have hrhs : (algebraMap Ps Ks d • liftRealPoly F ^ j) * liftRealPoly F ^ D =
      𝒪                (algebraMap Ps Ks) (𝒱              d * liftRealPolyPs F ^ D) *
        liftRealPoly F ^ j := by
    simp only [map_mul, 𝓜                 , map_pow, map_liftRealPolyPs, 𝒻               ,
      𝒷                         ]
    ring
  rw [pow_zero, mul_one, hrhs] at hscaled
  have hcancel : 𝒪                (algebraMap Ps Ks)
      (∑ p ∈ S, 𝒱              (q₀ p) * (∏ i, 𝒸              i ^ p.1 i) *
        numPoly F (𝒲            + 𝒵            ((j + 1 : ℕ) : ℝ)) (multiIdxToList p.2) *
        liftRealPolyPs F ^ (D + 1 - (multiIdxToList p.2).length)) =
      𝒪                (algebraMap Ps Ks) (𝒱              d * liftRealPolyPs F ^ D) :=
    mul_right_cancel₀ (pow_ne_zero j (liftRealPoly_ne_zero hF)) hscaled
  have hPs_eq : (∑ p ∈ S, 𝒱              (q₀ p) * (∏ i, 𝒸              i ^ p.1 i) *
        numPoly F (𝒲            + 𝒵            ((j + 1 : ℕ) : ℝ)) (multiIdxToList p.2) *
        liftRealPolyPs F ^ (D + 1 - (multiIdxToList p.2).length)) =
      𝒱              d * liftRealPolyPs F ^ D :=
    𝖓                          _ (IsFractionRing.injective Ps Ks) hcancel
  let sh : Ps := 𝒲            - 𝒵            (j : ℝ)
  let shHom : Ps →+* Ps := 𝓺                      sh
  have hshifted := congr_arg (𝒪                shHom) hPs_eq
  have hfix : 𝒪                shHom (liftRealPolyPs F) = liftRealPolyPs F := by
    rw [liftRealPolyPs, 𝔛                   ]
    have hrh : shHom.comp 𝒵            = (𝒵            : ℝ →+* Ps) :=
      RingHom.ext fun _ => 𝔒                
    rw [hrh]
  have hsp : (𝒲            + 𝒵            ((j + 1 : ℕ) : ℝ)).comp sh = 𝒲            + 1 := by
    rw [Ċ                  , 𝕞                , 𝔒                ]
    simp only [sh, 𝓬            , map_add, map_one]
    ring
  simp only [map_sum, map_mul, map_prod, map_pow, 𝔣                 , 𝓜                 ,
    hfix] at hshifted
  have hnum_eq : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      𝒪                shHom
          (numPoly F (𝒲            + 𝒵            ((j + 1 : ℕ) : ℝ)) (multiIdxToList p.2)) =
        numPoly F (𝒲            + 1) (multiIdxToList p.2) := by
    intro p
    rw [numPoly_shift, hsp]
  simp only [hnum_eq, shHom, 𝔾                         ] at hshifted
  have hb0 : d.comp sh ≠ 0 := by
    intro h0
    apply hd0
    have hinv : (d.comp sh).comp (𝒲            + 𝒵            (j : ℝ)) = d := by
      rw [Ć                    ]
      have : sh.comp (𝒲            + 𝒵            (j : ℝ)) = 𝒲            := by
        simp only [sh, 𝖘                  , 𝕞                , 𝔒                ]; ring
      rw [this, ć                ]
    rw [h0, 𝖗                   ] at hinv
    exact hinv.symm
  exact ⟨d.comp sh, D, S, fun p => (q₀ p).comp sh, hb0, hD, hshifted⟩

end BernsteinSato

/-! ### Part 2: Smooth truncated complex powers and pointwise Bernstein-Sato identity -/

section PointwiseBernsteinSato

/-- Ambient Euclidean space `ℝⁿ`. -/
abbrev ESpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Pointwise monotonicity for finite real products with nonnegative factors. -/
private lemma finset_prod_mono_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using 𝓎                   with
  | empty => simp
  | insert a s ha ih =>
    rw [𝓹                  ha, 𝓹                  ha]
    have hfa : 0 ≤ f a := hf a (𝓩                      a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (𝓩                      a s))
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (𝓶                        hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (𝓶                        hi)
    exact mul_le_mul (hfg a (𝓩                      a s)) (ih hfs hfgs)
      (ı                  hfs) hga

/-- Truncated complex power `t ↦ t^z` for `t > 0` and `0` for `t ≤ 0`. -/
private noncomputable def posCpow (z : ℂ) (t : ℝ) : ℂ :=
  if 0 < t then (t : ℂ) ^ z else 0

private lemma norm_posCpow (z : ℂ) (t : ℝ) :
    ‖posCpow z t‖ = if 0 < t then t ^ z.re else 0 := by
  unfold posCpow
  split_ifs with ht
  · exact 𝔮                                   ht z
  · exact norm_zero

private lemma continuous_posCpow {z : ℂ} (hz : 0 < z.re) : Continuous (posCpow z) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : posCpow z =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
      filter_upwards [gt_mem_nhds ht] with u hu
      exact if_neg (not_lt.mpr hu.le)
    exact continuousAt_const.congr hev.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨(ε / 2) ^ (1 / z.re), 𝓉                    (half_pos hε) _, fun u hu => ?_⟩
    rw [𝓲           , sub_zero] at hu
    have h0 : posCpow z 0 = 0 := if_neg (lt_irrefl 0)
    rw [h0, dist_zero_right, norm_posCpow]
    split_ifs with hu0
    · have hle : u ≤ (ε / 2) ^ (1 / z.re) := (le_abs_self u).trans hu.le
      calc u ^ z.re ≤ ((ε / 2) ^ (1 / z.re)) ^ z.re :=
            𝔄                 hu0.le hle hz.le
        _ = ε / 2 := by
            rw [← 𝔙             (half_pos hε).le, one_div_mul_cancel hz.ne', 𝕖            ]
        _ < ε := half_lt_self hε
    · exact hε
  · have hev : posCpow z =ᶠ[𝓝 t] fun u : ℝ => (u : ℂ) ^ z := by
      filter_upwards [lt_mem_nhds ht] with u hu
      exact if_pos hu
    have hca : ContinuousAt (fun u : ℝ => (u : ℂ) ^ z) t :=
      𝓒                                      t z (Or.inr ht.ne')
    exact hca.congr hev.symm

private lemma hasDerivAt_posCpow {z : ℂ} (hz : 1 < z.re) (t : ℝ) :
    HasDerivAt (posCpow z) (z * posCpow (z - 1) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : posCpow z =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
      filter_upwards [gt_mem_nhds ht] with u hu
      exact if_neg (not_lt.mpr hu.le)
    have h0 : z * posCpow (z - 1) t = 0 := by
      rw [posCpow, if_neg (not_lt.mpr ht.le), mul_zero]
    rw [h0]
    exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev
  · have h0 : posCpow z 0 = 0 := if_neg (lt_irrefl 0)
    have h0' : z * posCpow (z - 1) 0 = 0 := by rw [posCpow, if_neg (lt_irrefl 0), mul_zero]
    rw [h0', hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hre1 : 0 < z.re - 1 := sub_pos.mpr hz
    refine eventually_nhdsWithin_iff.mpr <| Metric.eventually_nhds_iff.mpr
      ⟨(ε / 2) ^ (1 / (z.re - 1)), 𝓉                    (half_pos hε) _, fun u hu hu0 => ?_⟩
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hu0
    rw [𝓲           , sub_zero] at hu
    simp only [h0, zero_add, sub_zero, dist_zero_right, norm_smul, norm_inv, 𝓂               ,
      norm_posCpow]
    split_ifs with hup
    · rw [abs_of_pos hup, ← 𝕮                 u, ← 𝓓             hup,
        show (-1 : ℝ) + z.re = z.re - 1 by ring]
      calc u ^ (z.re - 1)
          ≤ ((ε / 2) ^ (1 / (z.re - 1))) ^ (z.re - 1) :=
            𝔄                 hup.le ((le_abs_self u).trans hu.le) hre1.le
        _ = ε / 2 := by
            rw [← 𝔙             (half_pos hε).le, one_div_mul_cancel hre1.ne', 𝕖            ]
        _ < ε := half_lt_self hε
    · rw [mul_zero]; exact hε
  · have hev : posCpow z =ᶠ[𝓝 t] fun u : ℝ => (u : ℂ) ^ z := by
      filter_upwards [lt_mem_nhds ht] with u hu
      exact if_pos hu
    have hd : HasDerivAt (fun u : ℝ => (u : ℂ) ^ z) (z * (t : ℂ) ^ (z - 1)) t := by
      have h1 : HasDerivAt (fun w : ℂ => w ^ z) (z * (t : ℂ) ^ (z - 1)) (t : ℂ) := by
        simpa only [id_eq, one_mul, mul_one] using
          (hasDerivAt_id (t : ℂ)).cpow_const (Ĝ.mpr                            ht)
      simpa only [mul_one] using h1.comp_ofReal
    rw [posCpow, if_pos ht]
    exact hd.congr_of_eventuallyEq hev

private lemma contDiff_posCpow :
    ∀ (N : ℕ) {z : ℂ}, (N : ℝ) < z.re → ContDiff ℝ N (posCpow z)
  | 0, z, hz => by
    rw [𝓆            ] at hz
    exact contDiff_zero.mpr (continuous_posCpow hz)
  | N + 1, z, hz => by
    have hz1 : 1 < z.re := by push_cast at hz; linarith
    have hzN : (N : ℝ) < (z - 1).re := by
      simp only [𝔑             , 𝓙             ]; push_cast at hz; linarith
    rw [show ((N + 1 : ℕ) : WithTop ℕ∞) = (N : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_posCpow hz1 t).differentiableAt, by simp, ?_⟩
    have hdeq : deriv (posCpow z) = fun t => z * posCpow (z - 1) t :=
      funext fun t => (hasDerivAt_posCpow hz1 t).deriv
    rw [hdeq]
    exact contDiff_const.mul (contDiff_posCpow N hzN)

/-- Real polynomial evaluation on `ESpace n`. -/
private noncomputable def evalReal {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (x : ESpace n) : ℝ :=
  𝒶                 (fun i => x i) F

private lemma contDiff_evalReal {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (evalReal F) := by
  unfold evalReal
  induction F using 𝓗                         with
  | C a => simpa only [𝔇                  ] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hcoord : ContDiff ℝ k (fun x : ESpace n => x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    simpa only [map_mul, 𝓔                  ] using hp.mul hcoord

/-- Complex evaluation of `G : MvPolynomial (Fin n) (Polynomial ℝ)` at `(x, s) ∈ ℝⁿ × ℂ`. -/
private noncomputable def evalPolyS {n : ℕ} (G : Rxp n) (s : ℂ) (x : ESpace n) : ℂ :=
  MvPolynomial.eval₂Hom (𝒰                s).toRingHom (fun i => (x i : ℂ)) G

private lemma evalPolyS_liftReal {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (s : ℂ) (x : ESpace n) :
    evalPolyS (liftRealPolyPs F) s x = (evalReal F x : ℂ) := by
  unfold evalPolyS liftRealPolyPs evalReal
  induction F using 𝓗                         with
  | C a =>
    simp only [𝓜                 , MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, ĉ                 , 𝔇                  ]
    rfl
  | add p q hp hq => simp only [map_add, ğ                 , hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, 𝔣                 , MvPolynomial.eval₂Hom_X', 𝓔                  ,
      𝕤                 , hp]

/-- One-dimensional coordinate partial derivative on `ESpace n`. -/
private noncomputable def coordDeriv {n : ℕ} (i : Fin n) (u : ESpace n → ℂ) (x : ESpace n) : ℂ :=
  deriv (fun t : ℝ => u (x + t • EuclideanSpace.single i 1)) 0

/-- Iterated coordinate partial derivative along a list of indices. -/
private noncomputable def listDeriv {n : ℕ} : List (Fin n) → (ESpace n → ℂ) → ESpace n → ℂ
  | [], u => u
  | i :: rest, u => coordDeriv i (listDeriv rest u)

private lemma hasDerivAt_coord_line {n : ℕ} (i : Fin n) (x : ESpace n) (j : Fin n) :
    HasDerivAt (fun t : ℝ => (x + t • EuclideanSpace.single i (1 : ℝ)) j)
      (if j = i then 1 else 0) 0 := by
  have heq : (fun t : ℝ => (x + t • EuclideanSpace.single i (1 : ℝ)) j) =
      fun t : ℝ => x j + t * (if j = i then (1 : ℝ) else 0) := by
    ext t
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  rw [heq]
  have h0 := ((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0)).const_add (x j)
  simpa only [id_eq, one_mul, zero_add] using h0

private lemma hasDerivAt_evalReal {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (i : Fin n)
    (x : ESpace n) :
    HasDerivAt (fun t : ℝ => evalReal F (x + t • EuclideanSpace.single i 1))
      (evalReal (𝒜                   i F) x) 0 := by
  unfold evalReal
  induction F using 𝓗                         with
  | C a =>
    simp only [𝔇                  , 𝓦                    , map_zero]
    exact hasDerivAt_const 0 a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, 𝓔                  , Derivation.leibniz, 𝓼                    ,
      Pi.single_apply, smul_eq_mul]
    have hmul := hp.mul (hasDerivAt_coord_line i x j)
    simp only [zero_smul, add_zero] at hmul
    refine hmul.congr_deriv ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, mul_one, map_add, map_mul, 𝓔                  ]
      ring
    · simp only [hji, ↓reduceIte, mul_zero, zero_add, map_mul, 𝓔                  ]
      ring

private lemma hasDerivAt_evalPolyS {n : ℕ} (G : Rxp n) (s : ℂ) (i : Fin n) (x : ESpace n) :
    HasDerivAt (fun t : ℝ => evalPolyS G s (x + t • EuclideanSpace.single i 1))
      (evalPolyS (𝒜                   i G) s x) 0 := by
  unfold evalPolyS
  induction G using 𝓗                         with
  | C a =>
    simp only [MvPolynomial.eval₂Hom_C, 𝓦                    , map_zero]
    exact hasDerivAt_const 0 _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Derivation.leibniz, 𝓼                    ,
      Pi.single_apply, smul_eq_mul, map_add]
    have hj : HasDerivAt
        (fun t : ℝ => (((x + t • EuclideanSpace.single i (1 : ℝ)) j : ℝ) : ℂ))
        (if j = i then (1 : ℂ) else 0) 0 := by
      have h0 := (hasDerivAt_coord_line i x j).ofReal_comp
      split_ifs at h0 ⊢ <;> simpa only [Ě                 , 𝓇                  ] using h0
    have hmul := hp.mul hj
    simp only [zero_smul, add_zero] at hmul
    refine hmul.congr_deriv ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, map_one, mul_one]
      ring
    · simp only [hji, ↓reduceIte, map_zero, mul_zero, zero_add]
      ring

private lemma coordDeriv_of_contDiff {n : ℕ} (i : Fin n) {k : ℕ} {u : ESpace n → ℂ}
    (hu : ContDiff ℝ (k + 1) u) :
    (coordDeriv i u = fun x => fderiv ℝ u x (EuclideanSpace.single i 1)) ∧
      ContDiff ℝ k (coordDeriv i u) := by
  have heq : coordDeriv i u = fun x => fderiv ℝ u x (EuclideanSpace.single i 1) := by
    ext x
    unfold coordDeriv
    have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      have h0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
      simpa only [id_eq, one_smul, zero_add] using h0
    have hdu : DifferentiableAt ℝ u x :=
      (hu.differentiable (by exact_mod_cast 𝔞                k)).differentiableAt
    have hcomp : HasDerivAt (fun t : ℝ => u (x + t • EuclideanSpace.single i 1))
        (fderiv ℝ u x (EuclideanSpace.single i 1)) 0 := by
      have hdu' : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
        simpa only [zero_smul, add_zero] using hdu.hasFDerivAt
      exact hdu'.comp_hasDerivAt 0 hline
    exact hcomp.deriv
  refine ⟨heq, ?_⟩
  rw [heq]
  have hf : ContDiff ℝ k (fderiv ℝ u) :=
    hu.fderiv_right (m := k) (by exact_mod_cast le_rfl)
  exact hf.clm_apply contDiff_const

private lemma contDiff_listDeriv {n : ℕ} :
    ∀ (L : List (Fin n)) {M : ℕ} {u : ESpace n → ℂ},
      L.length ≤ M → ContDiff ℝ M u → ContDiff ℝ ((M - L.length : ℕ)) (listDeriv L u)
  | [], _, _, _, hu => by
    simp only [𝔥              , Nat.sub_zero, listDeriv]; exact hu
  | i :: rest, M, u, hlen, hu => by
    simp only [𝓳               ] at hlen ⊢
    have hrest : ContDiff ℝ ((M - rest.length : ℕ)) (listDeriv rest u) :=
      contDiff_listDeriv rest (by omega) hu
    have hsplit : (M - rest.length : ℕ) = (M - (rest.length + 1)) + 1 := by omega
    rw [hsplit] at hrest
    exact (coordDeriv_of_contDiff i hrest).2

/-- Exact formula for `listDeriv L (posCpow (s + 1) ∘ evalReal F)` on all of `ℝⁿ`. -/
private lemma listDeriv_posCpow_evalReal {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (s : ℂ) :
    ∀ (L : List (Fin n)), (L.length : ℝ) < (s + 1).re →
      ∀ x : ESpace n,
        listDeriv L (fun y => posCpow (s + 1) (evalReal F y)) x =
          evalPolyS (numPoly F (𝒲            + 1) L) s x *
            posCpow (s + 1 - (L.length : ℂ)) (evalReal F x)
  | [], _, x => by
    simp only [listDeriv, numPoly, evalPolyS, 𝔥              , 𝓆            , sub_zero,
      map_one, one_mul]
  | i :: rest, hs, x => by
    simp only [𝓳               , 𝓬            ] at hs
    have hrest : (rest.length : ℝ) < (s + 1).re := by linarith
    have ih := listDeriv_posCpow_evalReal F s rest hrest
    simp only [listDeriv, coordDeriv]
    rw [show (fun t : ℝ => listDeriv rest (fun y => posCpow (s + 1) (evalReal F y))
          (x + t • EuclideanSpace.single i 1)) =
        (fun t : ℝ => evalPolyS (numPoly F (𝒲            + 1) rest) s
            (x + t • EuclideanSpace.single i 1) *
          posCpow (s + 1 - (rest.length : ℂ))
            (evalReal F (x + t • EuclideanSpace.single i 1))) from funext fun t => ih _]
    have hz1 : 1 < (s + 1 - (rest.length : ℂ)).re := by
      simp only [𝔑             , ģ                 ]; linarith
    have hd1 := hasDerivAt_evalPolyS (numPoly F (𝒲            + 1) rest) s i x
    have hdF := hasDerivAt_evalReal F i x
    have hd2 : HasDerivAt
        (fun t : ℝ => posCpow (s + 1 - (rest.length : ℂ))
          (evalReal F (x + t • EuclideanSpace.single i 1)))
        ((s + 1 - (rest.length : ℂ)) *
          posCpow (s + 1 - (rest.length : ℂ) - 1) (evalReal F x) *
          (evalReal (𝒜                   i F) x : ℂ)) 0 := by
      have hpc : HasDerivAt (posCpow (s + 1 - (rest.length : ℂ)))
          ((s + 1 - (rest.length : ℂ)) *
            posCpow (s + 1 - (rest.length : ℂ) - 1) (evalReal F x))
          (evalReal F (x + (0 : ℝ) • EuclideanSpace.single i 1)) := by
        simpa only [zero_smul, add_zero] using hasDerivAt_posCpow hz1 (evalReal F x)
      have hc := hpc.scomp (0 : ℝ) hdF
      have hval : evalReal (𝒜                   i F) x •
          ((s + 1 - (rest.length : ℂ)) *
            posCpow (s + 1 - (rest.length : ℂ) - 1) (evalReal F x)) =
          (s + 1 - (rest.length : ℂ)) *
            posCpow (s + 1 - (rest.length : ℂ) - 1) (evalReal F x) *
            (evalReal (𝒜                   i F) x : ℂ) := by
        rw [𝕧                ]; ring
      rwa [hval] at hc
    have hmul := hd1.mul hd2
    simp only [zero_smul, add_zero] at hmul
    change deriv ((fun t : ℝ => evalPolyS (numPoly F (𝒲            + 1) rest) s
          (x + t • EuclideanSpace.single i 1)) *
        (fun t : ℝ => posCpow (s + 1 - (rest.length : ℂ))
          (evalReal F (x + t • EuclideanSpace.single i 1)))) 0 = _
    rw [hmul.deriv]
    simp only [numPoly, evalPolyS, 𝓳               , 𝓬            , map_add, map_mul]
    change _ = (evalPolyS _ s x * evalPolyS (liftRealPolyPs F) s x +
        evalPolyS (𝒱              (𝒲            + 1 - (rest.length : Ps))) s x *
          (evalPolyS _ s x * evalPolyS _ s x)) * _
    rw [evalPolyS_liftReal]
    have hC : evalPolyS (𝒱              (𝒲            + 1 - (rest.length : Ps)) : Rxp n) s x =
        s + 1 - (rest.length : ℂ) := by
      simp only [evalPolyS, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, map_add, map_one, map_natCast, Ĉ                 ]
    have hsub : s + 1 - (rest.length : ℂ) - 1 = s + 1 - ((rest.length : ℂ) + 1) := by ring
    have hsplit : posCpow (s + 1 - (rest.length : ℂ)) (evalReal F x) =
        (evalReal F x : ℂ) * posCpow (s + 1 - ((rest.length : ℂ) + 1)) (evalReal F x) := by
      rw [← hsub]
      unfold posCpow
      split_ifs with hFx
      · have hne : (evalReal F x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hFx.ne'
        have heq_e : s + 1 - (rest.length : ℂ) - 1 = (s + 1 - (rest.length : ℂ)) + (-1) := rfl
        rw [heq_e, 𝔷                _ _ hne, ħ                   ]
        field_simp [hne]
      · rw [mul_zero]
    rw [hC, hsub, hsplit]
    have hpd : (evalReal (𝒜                   i F) x : ℂ) =
        evalPolyS (𝒜                   i (liftRealPolyPs F)) s x := by
      rw [liftRealPolyPs, ← map_pderiv_eq 𝒵            i F]
      exact (evalPolyS_liftReal (𝒜                   i F) s x).symm
    rw [hpd]
    dsimp only [evalPolyS]
    ring

/-- **Pointwise Bernstein-Sato Identity** on all of `ℝⁿ`: for `Re(s) > D`,
`∑_{p ∈ S} q_p(s) x^{p.1} ∂_{p.2}(posCpow (s+1) (F x)) = b(s) posCpow s (F x)`. -/
private theorem bernstein_sato_pointwise {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (hF : F ≠ 0) :
    ∃ (b : Ps) (D : ℕ) (S : Finset ((Fin n → ℕ) × (Fin n → ℕ)))
      (q : (Fin n → ℕ) × (Fin n → ℕ) → Ps),
      b ≠ 0 ∧
      (∀ p ∈ S, (multiIdxToList p.2).length ≤ D) ∧
      ∀ (s : ℂ), (D : ℝ) < s.re → ∀ (x : ESpace n),
        (∑ p ∈ S, 𝒰                s (q p) * (∏ i, (x i : ℂ) ^ p.1 i) *
            listDeriv (multiIdxToList p.2) (fun y => posCpow (s + 1) (evalReal F y)) x) =
          𝒰                s b * posCpow s (evalReal F x) := by
  obtain ⟨b, D, S, q, hb0, hD, halg⟩ := bernstein_sato_algebraic F hF
  refine ⟨b, D, S, q, hb0, hD, fun s hs x => ?_⟩
  have hev := congr_arg (fun G => evalPolyS G s x) halg
  simp only [evalPolyS, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hev
  change (∑ p ∈ S, 𝒰                s (q p) * (∏ i, (x i : ℂ) ^ p.1 i) *
      evalPolyS (numPoly F (𝒲            + 1) (multiIdxToList p.2)) s x *
      evalPolyS (liftRealPolyPs F) s x ^ (D + 1 - (multiIdxToList p.2).length)) =
    𝒰                s b * evalPolyS (liftRealPolyPs F) s x ^ D at hev
  simp only [evalPolyS_liftReal] at hev
  have hterm : ∀ p ∈ S,
      𝒰                s (q p) * (∏ i, (x i : ℂ) ^ p.1 i) *
        listDeriv (multiIdxToList p.2) (fun y => posCpow (s + 1) (evalReal F y)) x =
      𝒰                s (q p) * (∏ i, (x i : ℂ) ^ p.1 i) *
        evalPolyS (numPoly F (𝒲            + 1) (multiIdxToList p.2)) s x *
        (evalReal F x : ℂ) ^ (D + 1 - (multiIdxToList p.2).length) *
        posCpow (s - (D : ℂ)) (evalReal F x) := by
    intro p hp
    have hlen : (multiIdxToList p.2).length ≤ D := hD p hp
    have hs1 : ((multiIdxToList p.2).length : ℝ) < (s + 1).re := by
      have : ((multiIdxToList p.2).length : ℝ) ≤ (D : ℝ) := 𝔘.mpr           hlen
      simp only [𝓌             , 𝓙             ]; linarith
    rw [listDeriv_posCpow_evalReal F s _ hs1]
    have hcp : posCpow (s + 1 - ((multiIdxToList p.2).length : ℂ)) (evalReal F x) =
        (evalReal F x : ℂ) ^ (D + 1 - (multiIdxToList p.2).length) *
          posCpow (s - (D : ℂ)) (evalReal F x) := by
      unfold posCpow
      split_ifs with hFx
      · have hne : (evalReal F x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hFx.ne'
        rw [← 𝕟                   , ← 𝔷                _ _ hne]
        congr 1
        rw [Nat.cast_sub (by omega : (multiIdxToList p.2).length ≤ D + 1), 𝖅           ,
          Nat.cast_one]
        ring
      · rw [mul_zero]
    rw [hcp]; ring
  rw [𝒴                rfl hterm, ← 𝓥             , hev]
  have hrhs : (evalReal F x : ℂ) ^ D * posCpow (s - (D : ℂ)) (evalReal F x) =
      posCpow s (evalReal F x) := by
    unfold posCpow
    split_ifs with hFx
    · have hne : (evalReal F x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hFx.ne'
      rw [← 𝕟                   , ← 𝔷                _ _ hne, add_sub_cancel]
    · rw [mul_zero]
  rw [mul_assoc, hrhs]

end PointwiseBernsteinSato

/-! ### Part 3: Integration by parts, cutoffs, and uniform analytic continuation -/

section AnalyticContinuation

/-- One-step integration by parts on `ESpace n` for `u ∈ C¹` and `v ∈ C¹_c`. -/
private lemma integral_coordDeriv_mul {n : ℕ} (i : Fin n) {u v : ESpace n → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hsupp : HasCompactSupport v) :
    ∫ x : ESpace n, coordDeriv i u x * v x = - ∫ x : ESpace n, u x * coordDeriv i v x := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hdu : Continuous (coordDeriv i u) :=
      (coordDeriv_of_contDiff (k := 0) i
        (by simpa only [𝓆            , zero_add] using hu)).2.continuous
    have hdv : Continuous (coordDeriv i v) :=
      (coordDeriv_of_contDiff (k := 0) i
        (by simpa only [𝓆            , zero_add] using hv)).2.continuous
    have hsupp_dv : HasCompactSupport (coordDeriv i v) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => ?_
      rw [𝔉                   ] at hx
      by_contra hnx
      have hev : (fun t : ℝ => v (x + t • EuclideanSpace.single i 1)) =ᶠ[𝓝 0] fun _ => 0 := by
        have hopen : IsOpen (tsupport v)ᶜ := isClosed_tsupport v |>.isOpen_compl
        have hcont : Continuous (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ)) :=
          continuous_const.add (continuous_id.smul continuous_const)
        filter_upwards [hcont.continuousAt.preimage_mem_nhds
          (hopen.mem_nhds (by
            rw [zero_smul, add_zero]; exact 𝕝             hnx))] with t ht
        exact image_eq_zero_of_notMem_tsupport ht
      exact hx ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev).deriv
    have hint1 : Integrable (fun x => coordDeriv i u x * v x) :=
      (hdu.mul hv.continuous).integrable_of_hasCompactSupport hsupp.mul_left
    have hint2 : Integrable (fun x => u x * coordDeriv i v x) :=
      (hu.continuous.mul hdv).integrable_of_hasCompactSupport hsupp_dv.mul_left
    have hint0 : Integrable (fun x => u x * v x) :=
      (hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hsupp.mul_left
    let eLp : (Fin (m + 1) → ℝ) ≃ᵐ ESpace (m + 1) :=
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))
    have hmpLp : MeasurePreserving eLp volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm
    let eSplit : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
    have hmpSplit : MeasurePreserving eSplit volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
    let e : ℝ × (Fin m → ℝ) ≃ᵐ ESpace (m + 1) := eSplit.trans eLp
    have hmp : MeasurePreserving e volume volume := hmpLp.comp hmpSplit
    have hshift : ∀ (t s : ℝ) (y : Fin m → ℝ),
        e (t, y) + s • EuclideanSpace.single i 1 = e (t + s, y) := by
      intro t s y
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, e, eSplit,
        eLp, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
      change i.insertNth (α := fun _ => ℝ) t y j + s * (if j = i then (1 : ℝ) else 0) =
        i.insertNth (α := fun _ => ℝ) (t + s) y j
      by_cases hji : j = i
      · subst hji; simp only [Fin.insertNth_apply_same, ↓reduceIte, mul_one]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp only [Fin.insertNth_apply_succAbove, hji, ↓reduceIte, mul_zero, add_zero]
    have hcd : ∀ (w : ESpace (m + 1) → ℂ) (hw : ContDiff ℝ 1 w) (t : ℝ) (y : Fin m → ℝ),
        HasDerivAt (fun r : ℝ => w (e (r, y))) (coordDeriv i w (e (t, y))) t := by
      intro w hw t y
      have h1 : DifferentiableAt ℝ w (e (t, y)) :=
        (hw.differentiable one_ne_zero).differentiableAt
      have hline : HasDerivAt (fun s : ℝ => e (t, y) + s • EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add (e (t, y))
        simpa only [id_eq, one_smul, zero_add] using h0
      have hc : HasDerivAt (fun s : ℝ => w (e (t + s, y)))
          (fderiv ℝ w (e (t, y)) (EuclideanSpace.single i 1)) 0 := by
        have h1' : HasFDerivAt w (fderiv ℝ w (e (t, y)))
            (e (t, y) + (0 : ℝ) • EuclideanSpace.single i 1) := by
          simpa only [zero_smul, add_zero] using h1.hasFDerivAt
        have h2 := h1'.comp_hasDerivAt 0 hline
        exact h2.congr_of_eventuallyEq (Eventually.of_forall fun s => by
          simp only [Ď                  , hshift])
      rw [(coordDeriv_of_contDiff (k := 0) i
        (by simpa only [𝓆            , zero_add] using hw)).1]
      have htr : HasDerivAt (fun r : ℝ => r - t) 1 t := by
        have h0 := (hasDerivAt_id t).sub_const t
        simpa only [id_eq, sub_zero] using h0
      have hc' : HasDerivAt (fun s : ℝ => w (e (t + s, y)))
          (fderiv ℝ w (e (t, y)) (EuclideanSpace.single i 1)) (t - t) := by
        simpa only [sub_self] using hc
      have hcomp := HasDerivAt.scomp (h := fun r : ℝ => r - t) t hc' htr
      simpa only [č                , add_sub_cancel, one_smul] using hcomp
    have hint1' : Integrable (fun p : ℝ × (Fin m → ℝ) => coordDeriv i u (e p) * v (e p)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint1
    have hint2' : Integrable (fun p : ℝ × (Fin m → ℝ) => u (e p) * coordDeriv i v (e p)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint2
    have hint0' : Integrable (fun p : ℝ × (Fin m → ℝ) => u (e p) * v (e p)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint0
    rw [← hmp.integral_comp' (fun x => coordDeriv i u x * v x),
      ← hmp.integral_comp' (fun x => u x * coordDeriv i v x)]
    change ∫ p : ℝ × (Fin m → ℝ), coordDeriv i u (e p) * v (e p) ∂(volume.prod volume) =
      - ∫ p : ℝ × (Fin m → ℝ), u (e p) * coordDeriv i v (e p) ∂(volume.prod volume)
    rw [𝔩                                _ hint1',
      𝔩                                _ hint2',
      ← 𝖉                         ]
    refine 𝖋                               ?_
    filter_upwards [hint1'.swap.prod_right_ae, hint2'.swap.prod_right_ae,
      hint0'.swap.prod_right_ae]
      with y hy1 hy2 hy0
    have hibp := 𝖊                                                          
      (u := fun t => u (e (t, y))) (u' := fun t => coordDeriv i u (e (t, y)))
      (v := fun t => v (e (t, y))) (v' := fun t => coordDeriv i v (e (t, y)))
      (fun t _ => hcd u hu t y) (fun t _ => hcd v hv t y) hy2 hy1 hy0
    exact (neg_eq_iff_eq_neg.mpr hibp).symm

/-- Iterated integration by parts for `listDeriv L u` against compactly supported `v`. -/
private lemma integral_listDeriv_mul {n : ℕ} :
    ∀ (L : List (Fin n)) {u v : ESpace n → ℂ},
      ContDiff ℝ L.length u → ContDiff ℝ L.length v → HasCompactSupport v →
      ∫ x : ESpace n, listDeriv L u x * v x =
        (-1 : ℂ) ^ L.length * ∫ x : ESpace n, u x * listDeriv L.reverse v x
  | [], u, v, _, _, _ => by
    simp only [listDeriv, 𝔥              , pow_zero, one_mul, œ               ]
  | i :: rest, u, v, hu, hv, hsupp => by
    simp only [𝓳               , listDeriv, Ŕ                ]
    have hu_rest : ContDiff ℝ 1 (listDeriv rest u) := by
      have h := contDiff_listDeriv rest (M := rest.length + 1) (𝔎           _) hu
      rw [show (rest.length + 1 - rest.length : ℕ) = 1 by omega] at h
      exact h
    have hv1 : ContDiff ℝ 1 v := hv.of_le (by exact_mod_cast 𝖂            rest.length)
    rw [integral_coordDeriv_mul i hu_rest hv1 hsupp]
    have hdv_cd : ContDiff ℝ rest.length (coordDeriv i v) := (coordDeriv_of_contDiff i hv).2
    have hsupp_dv : HasCompactSupport (coordDeriv i v) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => ?_
      rw [𝔉                   ] at hx
      by_contra hnx
      have hev : (fun t : ℝ => v (x + t • EuclideanSpace.single i 1)) =ᶠ[𝓝 0] fun _ => 0 := by
        have hopen : IsOpen (tsupport v)ᶜ := (isClosed_tsupport v).isOpen_compl
        have hcont : Continuous (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ)) :=
          continuous_const.add (continuous_id.smul continuous_const)
        filter_upwards [hcont.continuousAt.preimage_mem_nhds
          (hopen.mem_nhds (by
            rw [zero_smul, add_zero]; exact 𝕝             hnx))] with t ht
        exact image_eq_zero_of_notMem_tsupport ht
      exact hx ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev).deriv
    have hrev : ∀ (A : List (Fin n)) (w : ESpace n → ℂ),
        listDeriv (A ++ [i]) w = listDeriv A (coordDeriv i w) := by
      intro A w
      induction A with
      | nil => rfl
      | cons a A ih => simp only [𝕳               , listDeriv, ih]
    rw [integral_listDeriv_mul rest (hu.of_le (by exact_mod_cast 𝔎           _)) hdv_cd hsupp_dv,
      hrev, pow_succ]
    ring

/-- Explicit `C^m` one-dimensional spline `t ↦ (max 0 (1 - t))^(m + 2)` on `ℝ`. -/
private noncomputable def posPartPow (k : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then t ^ k else 0

private lemma contDiff_posPartPow :
    ∀ (m k : ℕ), m < k → ContDiff ℝ m (posPartPow k)
  | 0, k, hk => by
    refine contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => ?_)
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [gt_mem_nhds ht] with u hu
      exact (if_neg (not_lt.mpr hu.le)).symm
    · have hk0 : k ≠ 0 := by omega
      have h0 : posPartPow k 0 = 0 := if_neg (lt_irrefl 0)
      rw [Metric.continuousAt_iff]
      intro ε hε
      let δ := min 1 (ε / 2)
      have hδ : 0 < δ := lt_min one_pos (half_pos hε)
      refine ⟨δ, hδ, fun u hu => ?_⟩
      rw [𝓲           , sub_zero] at hu
      rw [h0, 𝓲           , sub_zero, posPartPow]
      split_ifs with hup
      · rw [abs_of_pos (pow_pos hup k)]
        have huδ : u < δ := (le_abs_self u).trans_lt hu
        have hu1 : u ≤ 1 := huδ.le.trans (min_le_left _ _)
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        calc u ^ (k' + 1) = u ^ k' * u := pow_succ u k'
          _ ≤ 1 * u := mul_le_mul_of_nonneg_right (pow_le_one₀ hup.le hu1) hup.le
          _ < ε := by
              rw [one_mul]
              exact (huδ.trans_le (min_le_right _ _)).trans (half_lt_self hε)
      · rw [abs_zero]; exact hε
    · refine ((continuous_pow k).continuousAt).congr ?_
      filter_upwards [lt_mem_nhds ht] with u hu
      exact (if_pos hu).symm
  | m + 1, k, hk => by
    have hk2 : 2 ≤ k := by omega
    have hderiv : ∀ t : ℝ, HasDerivAt (posPartPow k) ((k : ℝ) * posPartPow (k - 1) t) t := by
      intro t
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have h0 : (k : ℝ) * posPartPow (k - 1) t = 0 := by
          rw [posPartPow, if_neg (not_lt.mpr ht.le), mul_zero]
        rw [h0]
        refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [gt_mem_nhds ht] with u hu
        exact if_neg (not_lt.mpr hu.le)
      · have h0 : posPartPow k 0 = 0 := if_neg (lt_irrefl 0)
        have h0' : (k : ℝ) * posPartPow (k - 1) 0 = 0 := by
          rw [posPartPow, if_neg (lt_irrefl 0), mul_zero]
        rw [h0', hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
        intro ε hε
        let δ := min 1 (ε / 2)
        refine eventually_nhdsWithin_iff.mpr <| Metric.eventually_nhds_iff.mpr
          ⟨δ, lt_min one_pos (half_pos hε), fun u hu hu0 => ?_⟩
        rw [𝓲           , sub_zero] at hu
        simp only [zero_add, sub_zero, smul_eq_mul, 𝓲           , posPartPow, lt_irrefl,
          ↓reduceIte]
        by_cases hup : 0 < u
        · rw [if_pos hup]
          have hsub : u⁻¹ * u ^ k = u ^ (k - 2) * u := by
            obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
            have hu_ne : u ≠ 0 := ne_of_gt hup
            simp only [𝓑                 , pow_succ]
            field_simp [hu_ne]
          rw [hsub, abs_of_pos (mul_pos (pow_pos hup _) hup)]
          have huδ : u < δ := (le_abs_self u).trans_lt hu
          calc u ^ (k - 2) * u ≤ 1 * u :=
                mul_le_mul_of_nonneg_right
                  (pow_le_one₀ hup.le (huδ.le.trans (min_le_left _ _))) hup.le
            _ < ε := by
                rw [one_mul]; exact (huδ.trans_le (min_le_right _ _)).trans (half_lt_self hε)
        · rw [if_neg hup, mul_zero, abs_zero]; exact hε
      · rw [posPartPow, if_pos ht]
        refine (hasDerivAt_pow k t).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds ht] with u hu
        exact if_pos hu
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hderiv t).differentiableAt, by simp, ?_⟩
    rw [show deriv (posPartPow k) = fun t => (k : ℝ) * posPartPow (k - 1) t from
      funext fun t => (hderiv t).deriv]
    exact contDiff_const.mul (contDiff_posPartPow m (k - 1) (by omega))

private lemma hasDerivAt_posPartPow {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    HasDerivAt (posPartPow k) ((k : ℝ) * posPartPow (k - 1) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [posPartPow, if_neg (not_lt.mpr ht.le), mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with u hu
    exact if_neg (not_lt.mpr hu.le)
  · have h0 : posPartPow k 0 = 0 := if_neg (lt_irrefl 0)
    rw [posPartPow, if_neg (lt_irrefl 0), mul_zero, hasDerivAt_iff_tendsto_slope_zero,
      Metric.tendsto_nhds]
    intro ε hε
    let δ := min 1 (ε / 2)
    refine eventually_nhdsWithin_iff.mpr <| Metric.eventually_nhds_iff.mpr
      ⟨δ, lt_min one_pos (half_pos hε), fun u hu _ => ?_⟩
    rw [𝓲           , sub_zero] at hu
    simp only [zero_add, sub_zero, smul_eq_mul, 𝓲           , posPartPow, lt_irrefl,
      ↓reduceIte]
    by_cases hup : 0 < u
    · rw [if_pos hup]
      have hsub : u⁻¹ * u ^ k = u ^ (k - 2) * u := by
        obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
        have hu_ne : u ≠ 0 := ne_of_gt hup
        simp only [𝓑                 , pow_succ]
        field_simp [hu_ne]
      rw [hsub, abs_of_pos (mul_pos (pow_pos hup _) hup)]
      have huδ : u < δ := (le_abs_self u).trans_lt hu
      calc u ^ (k - 2) * u ≤ 1 * u :=
            mul_le_mul_of_nonneg_right
              (pow_le_one₀ hup.le (huδ.le.trans (min_le_left _ _))) hup.le
        _ < ε := by
            rw [one_mul]; exact (huδ.trans_le (min_le_right _ _)).trans (half_lt_self hε)
    · rw [if_neg hup, mul_zero, abs_zero]; exact hε
  · rw [posPartPow, if_pos ht]
    refine (hasDerivAt_pow k t).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with u hu
    exact if_pos hu

/-- Weighted radial cutoff `ψ_R(x) = (1 + ‖x‖²)^{-M} · posPartPow k (1 - ‖x‖² / R²)`. -/
private noncomputable def cutoffTerm {n : ℕ} (M k : ℕ) (R : ℝ) (x : ESpace n) : ℝ :=
  ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ)) * posPartPow k (1 - ‖x‖ ^ 2 / R ^ 2)

private lemma norm_sq_eq_sum {n : ℕ} (x : ESpace n) :
    ‖x‖ ^ 2 = ∑ j : Fin n, x j ^ 2 := by
  rw [EuclideanSpace.norm_eq, ņ            (𝔖                 fun j _ => by positivity)]
  refine 𝒴                rfl fun j _ => by rw [𝓂               , sq_abs]

private lemma contDiff_norm_sq {n : ℕ} (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun x : ESpace n => ‖x‖ ^ 2) := by
  have heq : (fun x : ESpace n => ‖x‖ ^ 2) = fun x => ∑ j : Fin n, x j ^ 2 :=
    funext norm_sq_eq_sum
  rw [heq]
  exact ContDiff.sum fun j _ => ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).pow 2

private lemma hasDerivAt_norm_sq_coord {n : ℕ} (i : Fin n) (x : ESpace n) :
    HasDerivAt (fun t : ℝ => ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) (2 * x i) 0 := by
  have heq : (fun t : ℝ => ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) =
      fun t : ℝ => ∑ j : Fin n, (x + t • EuclideanSpace.single i (1 : ℝ)) j ^ 2 :=
    funext fun t => norm_sq_eq_sum _
  rw [heq]
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ j : Fin n, (x + t • EuclideanSpace.single i (1 : ℝ)) j ^ 2)
      (∑ j : Fin n, 2 * x j * (if j = i then 1 else 0)) 0 := by
    have hfn : ∀ s : Finset (Fin n),
        HasDerivAt (fun t : ℝ => ∑ j ∈ s, (x + t • EuclideanSpace.single i (1 : ℝ)) j ^ 2)
          (∑ j ∈ s, 2 * x j * (if j = i then 1 else 0)) 0 := fun s => by
      induction s using 𝓎                   with
      | empty => simpa only [𝔸               ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      | insert a s ha ih =>
        have hc : HasDerivAt
            (fun t : ℝ => (x + t • EuclideanSpace.single i (1 : ℝ)) a ^ 2)
            (2 * x a * (if a = i then 1 else 0)) 0 := by
          have h0 := (hasDerivAt_coord_line i x a).pow 2
          dsimp only at h0
          rw [zero_smul, add_zero, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] at h0
          exact h0
        have hadd := hc.add ih
        rw [𝔂                 ha]
        exact hadd.congr_of_eventuallyEq (Eventually.of_forall fun t =>
          𝔂                 (f := fun j => (x + t • EuclideanSpace.single i (1 : ℝ)) j ^ 2) ha)
    exact hfn 𝒩          
  convert hsum using 1
  simp only [mul_ite, mul_one, mul_zero, 𝔓                 , 𝒢              , ↓reduceIte]

private lemma contDiff_cutoffTerm {n : ℕ} (M m k : ℕ) (hmk : m < k) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ m (cutoffTerm (n := n) M k R) := by
  unfold cutoffTerm
  have hw : ContDiff ℝ m (fun x : ESpace n => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) :=
    (contDiff_const.add (contDiff_norm_sq m)).rpow_const_of_ne fun x => by positivity
  have hcut : ContDiff ℝ m (fun x : ESpace n => posPartPow k (1 - ‖x‖ ^ 2 / R ^ 2)) :=
    (contDiff_posPartPow m k hmk).comp
      (contDiff_const.sub ((contDiff_norm_sq m).div_const (R ^ 2)))
  have _ := hR
  exact hw.mul hcut

private lemma hasCompactSupport_cutoffTerm {n : ℕ} (M k : ℕ) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cutoffTerm (n := n) M k R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ESpace n) R) ?_
  intro x hx
  rw [𝔉                   , cutoffTerm] at hx
  rw [mem_closedBall, dist_zero_right]
  by_contra hgt
  replace hgt := not_le.mp hgt
  have hsq : R ^ 2 < ‖x‖ ^ 2 := sq_lt_sq' (by linarith) hgt
  have h1 : 1 < ‖x‖ ^ 2 / R ^ 2 := (one_lt_div (sq_pos_of_pos hR)).mpr hsq
  apply hx
  rw [posPartPow, if_neg (by linarith), mul_zero]

private lemma cutoffTerm_eq_zero_of_lt {n : ℕ} (M k : ℕ) {R : ℝ} (hR : 0 < R)
    {x : ESpace n} (hx : R < ‖x‖) :
    cutoffTerm M k R x = 0 := by
  unfold cutoffTerm posPartPow
  have h1 : 1 < ‖x‖ ^ 2 / R ^ 2 := (one_lt_div (sq_pos_of_pos hR)).mpr (sq_lt_sq' (by linarith) hx)
  rw [if_neg (by linarith), mul_zero]

private lemma abs_cutoffTerm_le {n : ℕ} (M k : ℕ) {R : ℝ} (hR : 0 < R) (x : ESpace n) :
    |cutoffTerm M k R x| ≤ ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ)) := by
  unfold cutoffTerm posPartPow
  have hw : 0 < ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ)) := 𝓉                    (by positivity) _
  split_ifs with h
  · have hle1 : 1 - ‖x‖ ^ 2 / R ^ 2 ≤ 1 := sub_le_self _ (by positivity)
    rw [abs_of_pos (mul_pos hw (pow_pos h k))]
    exact mul_le_of_le_one_right hw.le (pow_le_one₀ h.le hle1)
  · rw [mul_zero, abs_zero]; exact hw.le

/-- Uniform-in-`R` derivative bound for `listDeriv L (x^β · cutoffTerm M (D + 2) R x)`:
for all `R ≥ 1` and `x ∈ ℝⁿ`, its norm is bounded by `C * (1 + ‖x‖²)^(-M + |β|)`. -/
private lemma listDeriv_monomial_cutoff_bound {n : ℕ} (M : ℕ) (β : Fin n → ℕ) :
    ∀ (L : List (Fin n)) (k : ℕ), L.length + 1 ≤ k →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ x : ESpace n,
        ‖listDeriv L (fun y => (∏ j, (y j : ℂ) ^ β j) *
            (cutoffTerm M k R y : ℂ)) x‖ ≤
          C * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + ((∑ j, β j : ℕ) : ℝ)) := by
  -- Prove more generally for any `P : MvPolynomial (Fin n) ℝ`, `M' k a : ℕ` with `a ≤ b`
  suffices hgen : ∀ (L : List (Fin n)) (P : MvPolynomial (Fin n) ℝ) (M' k b : ℕ),
      L.length + 1 ≤ k →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ x : ESpace n,
        ‖listDeriv L (fun y => (evalReal P y : ℂ) * ((R ^ b)⁻¹ : ℂ) *
            (cutoffTerm M' k R y : ℂ)) x‖ ≤
          C * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2) by
    intro L k hk
    let P : MvPolynomial (Fin n) ℝ := ∏ j : Fin n, 𝒸              j ^ β j
    obtain ⟨C, hC0, hC⟩ := hgen L P M k 0 hk
    have hPdeg : P.totalDegree ≤ ∑ j, β j := by
      refine (𝖍                                   𝒩           _).trans ?_
      refine 𝓚                 fun j _ => ?_
      refine (𝔰                            _ _).trans ?_
      rw [𝓪                         , mul_one]
    refine ⟨C, hC0, fun R hR x => ?_⟩
    have heq : (fun y : ESpace n => (∏ j, (y j : ℂ) ^ β j) * (cutoffTerm M k R y : ℂ)) =
        (fun y : ESpace n => (evalReal P y : ℂ) * ((R ^ 0)⁻¹ : ℂ) * (cutoffTerm M k R y : ℂ)) := by
      ext y
      simp only [P, evalReal, map_prod, map_pow, 𝓔                  , Ę                  ,
        ę                 , pow_zero, inv_one, mul_one]
    rw [heq]
    refine (hC R hR x).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    refine 𝒳                                (by linarith [sq_nonneg ‖x‖]) ?_
    have hcast : (P.totalDegree : ℝ) ≤ ((∑ j, β j : ℕ) : ℝ) := 𝔘.mpr           hPdeg
    simp only [𝓆            , zero_div, sub_zero]
    linarith [𝔪               (α := ℝ) P.totalDegree]
  intro L
  induction L using ŕ                 with
  | nil =>
    intro P M' k b _
    -- Bound `|evalReal P x| ≤ CP * (1 + ‖x‖²)^(deg P / 2)` and `R^{-b} ≤ (1 + ‖x‖²)^(-b/2)`
    -- (for `b = 0` or `‖x‖ ≤ R` and `R ≥ 1`, `(1 + ‖x‖²)^(1/2) ≤ √2 * R`!).
    classical
    let CP : ℝ := ∑ d ∈ P.support, |P.coeff d|
    have hCP : ∀ x : ESpace n,
        |evalReal P x| ≤ CP * ((1 : ℝ) + ‖x‖ ^ 2) ^ ((P.totalDegree : ℝ) / 2) := by
      intro x
      unfold evalReal
      rw [𝓽                    ]
      refine (𝕏                         _ _).trans ?_
      rw [𝓥             ]
      refine 𝓚                 fun d hd => ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [𝕰              ]
      have hcoord : ∀ i : Fin n, |x i| ≤ ((1 : ℝ) + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) := fun i => by
        have h1 : |x i| ≤ ‖x‖ := by
          rw [EuclideanSpace.norm_eq]
          refine 𝕲                ?_
          have hle := 𝓯                    (f := fun j => ‖x j‖ ^ 2)
            (fun _ _ => sq_nonneg _) (𝒢               i)
          rwa [𝓂               , sq_abs] at hle
        have h2 : ‖x‖ ≤ Ņ         (1 + ‖x‖ ^ 2) :=
          ŏ                     (by linarith)
        rw [ń                ] at h2
        exact h1.trans h2
      have hprod : ∏ i : Fin n, |x i| ^ d i ≤
          ∏ i : Fin n, ((1 : ℝ) + ‖x‖ ^ 2) ^ ((d i : ℝ) / 2) := by
        refine finset_prod_mono_nonneg 𝒩           _ _ (fun _ _ => by positivity) fun i _ => ?_
        calc |x i| ^ d i ≤ (((1 : ℝ) + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ d i :=
              pow_le_pow_left₀ (abs_nonneg _) (hcoord i) _
          _ = ((1 : ℝ) + ‖x‖ ^ 2) ^ ((d i : ℝ) / 2) := by
              rw [← 𝓮                , ← 𝔙             (by positivity)]; ring_nf
      simp_rw [abs_pow]
      refine hprod.trans ?_
      have hsum_rpow : ∀ s : Finset (Fin n),
          ∏ i ∈ s, ((1 : ℝ) + ‖x‖ ^ 2) ^ ((d i : ℝ) / 2) =
            ((1 : ℝ) + ‖x‖ ^ 2) ^ (∑ i ∈ s, (d i : ℝ) / 2) := by
        intro s
        induction s using 𝓎                   with
        | empty => simp only [𝔴                , 𝔸               , 𝔃             ]
        | insert a s ha ih =>
          rw [𝓹                  ha, ih, 𝔂                 ha,
            𝓓             (by positivity)]
      rw [hsum_rpow]
      refine 𝒳                                (by linarith [sq_nonneg ‖x‖]) ?_
      rw [← Ĭ             ]
      have hle_deg : (∑ i : Fin n, d i) ≤ P.totalDegree := by
        have hds : (d.sum fun _ e => e) = ∑ i : Fin n, d i :=
          Finsupp.sum_fintype d _ (fun _ => rfl)
        rw [← hds]
        exact 𝓖                           hd
      have : (∑ i : Fin n, (d i : ℝ)) ≤ (P.totalDegree : ℝ) := by exact_mod_cast hle_deg
      linarith
    let C : ℝ := CP * (2 : ℝ) ^ ((b : ℝ) / 2)
    have hC0 : 0 ≤ C := mul_nonneg (𝔖                 fun _ _ => abs_nonneg _) (by positivity)
    refine ⟨C, hC0, fun R hR x => ?_⟩
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
    simp only [listDeriv, norm_mul, norm_inv, norm_pow, 𝔀                , 𝓂               ]
    by_cases hxR : R < ‖x‖
    · rw [cutoffTerm_eq_zero_of_lt M' k hR0 hxR, abs_zero, mul_zero]
      exact mul_nonneg hC0 (by positivity)
    · replace hxR := not_lt.mp hxR
      have hRb : (|R| ^ b)⁻¹ ≤
          (2 : ℝ) ^ ((b : ℝ) / 2) * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(b : ℝ) / 2) := by
        rw [abs_of_pos hR0]
        have h1x : 1 + ‖x‖ ^ 2 ≤ 2 * R ^ 2 := by
          have : ‖x‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hxR
          nlinarith
        have hpow : ((1 : ℝ) + ‖x‖ ^ 2) ^ ((b : ℝ) / 2) ≤
            (2 : ℝ) ^ ((b : ℝ) / 2) * R ^ b := by
          calc ((1 : ℝ) + ‖x‖ ^ 2) ^ ((b : ℝ) / 2)
              ≤ (2 * R ^ 2) ^ ((b : ℝ) / 2) :=
                𝔄                 (by positivity) h1x (by positivity)
            _ = (2 : ℝ) ^ ((b : ℝ) / 2) * (R ^ 2) ^ ((b : ℝ) / 2) :=
                ŉ             (by positivity) (by positivity)
            _ = (2 : ℝ) ^ ((b : ℝ) / 2) * R ^ b := by
                congr 1
                rw [← 𝓮                 R 2, ← 𝔙             hR0.le, ← 𝓮                 R b]
                congr 1; push_cast; ring
        rw [neg_div, ň             (by positivity), inv_le_iff_one_le_mul₀ (pow_pos hR0 b)]
        rw [show (2 : ℝ) ^ ((b : ℝ) / 2) * (((1 : ℝ) + ‖x‖ ^ 2) ^ ((b : ℝ) / 2))⁻¹ * R ^ b =
            ((2 : ℝ) ^ ((b : ℝ) / 2) * R ^ b) * (((1 : ℝ) + ‖x‖ ^ 2) ^ ((b : ℝ) / 2))⁻¹ by ring]
        rwa [le_mul_inv_iff₀ (by positivity), one_mul]
      calc |evalReal P x| * (|R| ^ b)⁻¹ * |cutoffTerm M' k R x|
          ≤ (CP * ((1 : ℝ) + ‖x‖ ^ 2) ^ ((P.totalDegree : ℝ) / 2)) *
              ((2 : ℝ) ^ ((b : ℝ) / 2) * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(b : ℝ) / 2)) *
              ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)) := by
            refine mul_le_mul (mul_le_mul (hCP x) hRb (by positivity) (by positivity))
              (abs_cutoffTerm_le M' k hR0 x) (abs_nonneg _) (by positivity)
        _ = C * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2) := by
            have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
            dsimp only [C]
            have hrp : ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2) =
                ((1 : ℝ) + ‖x‖ ^ 2) ^ ((P.totalDegree : ℝ) / 2) *
                  ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(b : ℝ) / 2) *
                  ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)) := by
              rw [← 𝓓             hpos, ← 𝓓             hpos]
              congr 1; ring
            rw [hrp]; ring
  | append_singleton rest i ih =>
    intro P M' k b hk
    rw [Ş                 , ś                    ] at hk
    have hk2 : 2 ≤ k := by omega
    have hrev : ∀ w : ESpace n → ℂ,
        listDeriv (rest ++ [i]) w = listDeriv rest (coordDeriv i w) := by
      intro w
      have haux : ∀ (B : List (Fin n)) (g : ESpace n → ℂ),
          listDeriv (B ++ [i]) g = listDeriv B (coordDeriv i g) := by
        intro B g; induction B with
        | nil => rfl
        | cons a A ihA => simp only [𝕳               , listDeriv, ihA]
      exact haux rest w
    -- Compute `coordDeriv i` as a sum of 3 terms of the exact same shape!
    let P1 := 𝒜                   i P
    let P2 := -(2 * (M' : ℝ)) • (𝒸              i * P)
    let P3 := -(2 * (k : ℝ)) • (𝒸              i * P)
    have hcd_eq : ∀ (R : ℝ), 0 < R →
        coordDeriv i (fun y => (evalReal P y : ℂ) * ((R ^ b)⁻¹ : ℂ) *
            (cutoffTerm M' k R y : ℂ)) =
          (fun y => (evalReal P1 y : ℂ) * ((R ^ b)⁻¹ : ℂ) * (cutoffTerm M' k R y : ℂ)) +
          (fun y => (evalReal P2 y : ℂ) * ((R ^ b)⁻¹ : ℂ) * (cutoffTerm (M' + 1) k R y : ℂ)) +
          (fun y => (evalReal P3 y : ℂ) * ((R ^ (b + 2))⁻¹ : ℂ) *
            (cutoffTerm M' (k - 1) R y : ℂ)) := by
      intro R hR
      ext x
      have hdP := hasDerivAt_evalReal P i x
      have hdN := hasDerivAt_norm_sq_coord i x
      have hdw : HasDerivAt
          (fun t : ℝ => ((1 : ℝ) + ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) ^ (-(M' : ℝ)))
          ((-(M' : ℝ)) * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) - 1) * (2 * x i)) 0 := by
        have h0ne : (1 : ℝ) + ‖x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 ≠ 0 := by
          rw [zero_smul, add_zero]; positivity
        have h1 := (hdN.const_add (1 : ℝ)).rpow_const (p := -(M' : ℝ)) (Or.inl h0ne)
        dsimp only at h1
        rw [zero_smul, add_zero] at h1
        convert h1 using 1; ring
      have hdc : HasDerivAt
          (fun t : ℝ => posPartPow k
            (1 - ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 / R ^ 2))
          ((k : ℝ) * posPartPow (k - 1) (1 - ‖x‖ ^ 2 / R ^ 2) * (-(2 * x i / R ^ 2))) 0 := by
        have harg : HasDerivAt
            (fun t : ℝ => 1 - ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 / R ^ 2)
            (-(2 * x i / R ^ 2)) 0 := by
          exact (hdN.div_const (R ^ 2)).const_sub (1 : ℝ)
        have hpp : HasDerivAt (posPartPow k)
            ((k : ℝ) * posPartPow (k - 1) (1 - ‖x‖ ^ 2 / R ^ 2))
            (1 - ‖x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 / R ^ 2) := by
          simpa only [zero_smul, add_zero] using
            hasDerivAt_posPartPow hk2 (1 - ‖x‖ ^ 2 / R ^ 2)
        exact hpp.comp (0 : ℝ) harg
      have hdcut : HasDerivAt
          (fun t : ℝ => cutoffTerm M' k R (x + t • EuclideanSpace.single i 1))
          ((-(2 * (M' : ℝ)) * x i) * cutoffTerm (M' + 1) k R x +
            (-(2 * (k : ℝ)) * x i) * (R ^ 2)⁻¹ * cutoffTerm M' (k - 1) R x) 0 := by
        have hm := hdw.mul hdc
        simp only [zero_smul, add_zero] at hm
        have hval : (-(2 * (M' : ℝ)) * x i) * cutoffTerm (M' + 1) k R x +
            (-(2 * (k : ℝ)) * x i) * (R ^ 2)⁻¹ * cutoffTerm M' (k - 1) R x =
            (-(M' : ℝ)) * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) - 1) * (2 * x i) *
              posPartPow k (1 - ‖x‖ ^ 2 / R ^ 2) +
            ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)) *
              ((k : ℝ) * posPartPow (k - 1) (1 - ‖x‖ ^ 2 / R ^ 2) *
                (-(2 * x i / R ^ 2))) := by
          unfold cutoffTerm
          have hexp : -(((M' + 1 : ℕ) : ℝ)) = -(M' : ℝ) - 1 := by push_cast; ring
          rw [hexp, div_eq_mul_inv]; ring
        rw [hval]; exact hm
      have htot : HasDerivAt
          (fun t : ℝ => evalReal P (x + t • EuclideanSpace.single i 1) * (R ^ b)⁻¹ *
            cutoffTerm M' k R (x + t • EuclideanSpace.single i 1))
          (evalReal P1 x * (R ^ b)⁻¹ * cutoffTerm M' k R x +
            evalReal P2 x * (R ^ b)⁻¹ * cutoffTerm (M' + 1) k R x +
            evalReal P3 x * (R ^ (b + 2))⁻¹ * cutoffTerm M' (k - 1) R x) 0 := by
        have hm := (hdP.mul_const (R ^ b)⁻¹).mul hdcut
        simp only [zero_smul, add_zero] at hm
        have hval : evalReal P1 x * (R ^ b)⁻¹ * cutoffTerm M' k R x +
            evalReal P2 x * (R ^ b)⁻¹ * cutoffTerm (M' + 1) k R x +
            evalReal P3 x * (R ^ (b + 2))⁻¹ * cutoffTerm M' (k - 1) R x =
            evalReal (𝒜                   i P) x * (R ^ b)⁻¹ * cutoffTerm M' k R x +
            evalReal P x * (R ^ b)⁻¹ *
              ((-(2 * (M' : ℝ)) * x i) * cutoffTerm (M' + 1) k R x +
                (-(2 * (k : ℝ)) * x i) * (R ^ 2)⁻¹ * cutoffTerm M' (k - 1) R x) := by
          simp only [P1, P2, P3, evalReal, map_neg, 𝒻               ,
            𝒷                         , map_mul, 𝔇                  , 𝓔                  ,
            pow_add, mul_inv]
          ring
        rw [hval]; exact hm
      have htotC := htot.ofReal_comp
      simp only [coordDeriv, Pi.add_apply]
      have hfn : (fun t : ℝ => (evalReal P (x + t • EuclideanSpace.single i 1) : ℂ) *
            ((R ^ b)⁻¹ : ℂ) * (cutoffTerm M' k R (x + t • EuclideanSpace.single i 1) : ℂ)) =
          (fun t : ℝ => ((evalReal P (x + t • EuclideanSpace.single i 1) * (R ^ b)⁻¹ *
            cutoffTerm M' k R (x + t • EuclideanSpace.single i 1) : ℝ) : ℂ)) := by
        ext t; push_cast; rfl
      rw [hfn, htotC.deriv]
      push_cast; rfl
    have hadd_ld : ∀ (A : List (Fin n)) (f₁ f₂ : ESpace n → ℂ),
        ContDiff ℝ A.length f₁ → ContDiff ℝ A.length f₂ →
        listDeriv A (f₁ + f₂) = listDeriv A f₁ + listDeriv A f₂ := by
      intro A
      induction A with
      | nil => intro _ _ _ _; rfl
      | cons a A ihA =>
        intro f₁ f₂ h1 h2
        simp only [𝓳               ] at h1 h2
        have hA1 := contDiff_listDeriv A (𝔎           _) h1
        have hA2 := contDiff_listDeriv A (𝔎           _) h2
        rw [show (A.length + 1 - A.length : ℕ) = 1 by omega] at hA1 hA2
        have hA1' : ContDiff ℝ ((0 : ℕ) + 1) (listDeriv A f₁) := hA1
        have hA2' : ContDiff ℝ ((0 : ℕ) + 1) (listDeriv A f₂) := hA2
        simp only [listDeriv, ihA f₁ f₂ (h1.of_le (by exact_mod_cast 𝔎           _))
          (h2.of_le (by exact_mod_cast 𝔎           _))]
        have hA12' : ContDiff ℝ ((0 : ℕ) + 1) (listDeriv A f₁ + listDeriv A f₂) := hA1'.add hA2'
        rw [(coordDeriv_of_contDiff (k := 0) a hA12').1,
          (coordDeriv_of_contDiff (k := 0) a hA1').1,
          (coordDeriv_of_contDiff (k := 0) a hA2').1]
        ext x
        rw [fderiv_add (hA1.differentiable one_ne_zero).differentiableAt
          (hA2.differentiable one_ne_zero).differentiableAt,
          add_apply, Pi.add_apply]
    obtain ⟨C1, hC10, hC1⟩ := ih P1 M' k b (by omega)
    obtain ⟨C2, hC20, hC2⟩ := ih P2 (M' + 1) k b (by omega)
    obtain ⟨C3, hC30, hC3⟩ := ih P3 M' (k - 1) (b + 2) (by omega)
    have hcd_term : ∀ (Q : MvPolynomial (Fin n) ℝ) (Ma ka ba : ℕ) (R : ℝ),
        rest.length < ka → 0 < R →
        ContDiff ℝ rest.length (fun y : ESpace n =>
          (evalReal Q y : ℂ) * ((R ^ ba)⁻¹ : ℂ) * (cutoffTerm Ma ka R y : ℂ)) := by
      intro Q Ma ka ba R hka hR
      exact ((𝓿.contDiff.comp                 (contDiff_evalReal Q _)).mul contDiff_const).mul
        (𝓿.contDiff.comp                 (contDiff_cutoffTerm Ma rest.length ka hka hR))
    have hdeg1 : P1.totalDegree ≤ P.totalDegree := totalDegree_pderiv_le i P
    have hdeg2 : P2.totalDegree ≤ P.totalDegree + 1 := by
      refine (𝓸                                _ _).trans ?_
      refine (𝓃                            _ _).trans ?_
      rw [𝓪                         , add_comm]
    have hdeg3 : P3.totalDegree ≤ P.totalDegree + 1 := by
      refine (𝓸                                _ _).trans ?_
      refine (𝓃                            _ _).trans ?_
      rw [𝓪                         , add_comm]
    refine ⟨C1 + C2 + C3, by positivity, fun R hR x => ?_⟩
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
    let g1 : ESpace n → ℂ := fun y =>
      (evalReal P1 y : ℂ) * ((R ^ b)⁻¹ : ℂ) * (cutoffTerm M' k R y : ℂ)
    let g2 : ESpace n → ℂ := fun y =>
      (evalReal P2 y : ℂ) * ((R ^ b)⁻¹ : ℂ) * (cutoffTerm (M' + 1) k R y : ℂ)
    let g3 : ESpace n → ℂ := fun y =>
      (evalReal P3 y : ℂ) * ((R ^ (b + 2))⁻¹ : ℂ) * (cutoffTerm M' (k - 1) R y : ℂ)
    have hcd' : coordDeriv i (fun y =>
        (evalReal P y : ℂ) * ((R ^ b)⁻¹ : ℂ) * (cutoffTerm M' k R y : ℂ)) = g1 + g2 + g3 :=
      hcd_eq R hR0
    rw [hrev, hcd',
      hadd_ld rest (g1 + g2) g3 ((hcd_term P1 M' k b R (by omega) hR0).add
        (hcd_term P2 (M' + 1) k b R (by omega) hR0))
        (hcd_term P3 M' (k - 1) (b + 2) R (by omega) hR0),
      hadd_ld rest g1 g2 (hcd_term P1 M' k b R (by omega) hR0)
        (hcd_term P2 (M' + 1) k b R (by omega) hR0)]
    simp only [Pi.add_apply]
    have hbase : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
    have he1 : -(M' : ℝ) + (P1.totalDegree : ℝ) / 2 - (b : ℝ) / 2 ≤
        -(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2 := by
      have : (P1.totalDegree : ℝ) ≤ (P.totalDegree : ℝ) := 𝔘.mpr           hdeg1
      linarith
    have he2 : -((M' + 1 : ℕ) : ℝ) + (P2.totalDegree : ℝ) / 2 - (b : ℝ) / 2 ≤
        -(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2 := by
      have : (P2.totalDegree : ℝ) ≤ (P.totalDegree : ℝ) + 1 := by exact_mod_cast hdeg2
      push_cast; linarith
    have he3 : -(M' : ℝ) + (P3.totalDegree : ℝ) / 2 - ((b + 2 : ℕ) : ℝ) / 2 ≤
        -(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2 := by
      have : (P3.totalDegree : ℝ) ≤ (P.totalDegree : ℝ) + 1 := by exact_mod_cast hdeg3
      push_cast; linarith
    calc ‖listDeriv rest _ x + listDeriv rest _ x + listDeriv rest _ x‖
        ≤ ‖listDeriv rest _ x‖ + ‖listDeriv rest _ x‖ + ‖listDeriv rest _ x‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ C1 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2) +
          C2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2) +
          C3 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact (hC1 R hR x).trans
              (mul_le_mul_of_nonneg_left (𝒳                                hbase he1) hC10)
          · exact (hC2 R hR x).trans
              (mul_le_mul_of_nonneg_left (𝒳                                hbase he2) hC20)
          · exact (hC3 R hR x).trans
              (mul_le_mul_of_nonneg_left (𝒳                                hbase he3) hC30)
      _ = (C1 + C2 + C3) *
            ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2) := by
          ring

/-- Parametric holomorphicity of `s ↦ ∫ posCpow s (f x) * φ x` on `{Re(s) > -γ}` when
`f ≥ 0` is continuous, `φ` is continuous with compact support, and `posCpow (-γ) ∘ f` is
locally integrable. -/
private lemma differentiableOn_integral_posCpow {n : ℕ} {f : ESpace n → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) {φ : ESpace n → ℂ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) {γ : ℝ}
    (hloc : LocallyIntegrable (fun x => if f x = 0 then (0 : ℝ) else (f x) ^ (-γ))) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ x : ESpace n, posCpow s (f x) * φ x)
      {s : ℂ | -γ < s.re} := by
  let K : Set (ESpace n) := tsupport φ
  have hK : IsCompact K := hφ_supp
  obtain ⟨A, hA1, hAf⟩ : ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ K, f x ≤ A := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hKne hf_cont.continuousOn
      exact ⟨max 1 (f x₀), le_max_left _ _, fun x hx => (hx₀ hx).trans (le_max_right _ _)⟩
    · rw [𝕍                            ] at hKne
      exact ⟨1, le_rfl, fun _ hx => False.elim (𝕷                _ (hKne ▸ hx))⟩
  obtain ⟨B, hB0, hBφ⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖φ x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (hK.image (continuous_norm.comp hφ_cont)).bddAbove
    refine ⟨max 0 B, le_max_left _ _, fun x => ?_⟩
    by_cases hx : x ∈ K
    · exact (hB ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_left _ _
  let gγ : ESpace n → ℝ := fun x => if f x = 0 then 0 else (f x) ^ (-γ)
  have hgγ_int : Integrable (fun x => gγ x * ‖φ x‖) := by
    have h1 : IntegrableOn gγ K := hloc.integrableOn_isCompact hK
    have h2 : Integrable (K.indicator gγ) :=
      (integrable_indicator_iff hK.isClosed.measurableSet).mpr h1
    refine (h2.mul_const B).mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hm : AEStronglyMeasurable (fun x => K.indicator gγ x * ‖φ x‖) volume :=
        h2.aestronglyMeasurable.mul (continuous_norm.comp hφ_cont).aestronglyMeasurable
      refine hm.congr (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ K
      · simp only [𝓀                    hx]
      · simp only [𝒹                       hx, image_eq_zero_of_notMem_tsupport hx, norm_zero,
          mul_zero]
    · by_cases hx : x ∈ K
      · have hg0 : 0 ≤ gγ x := by
          dsimp only [gγ]
          split_ifs with h0
          · exact le_rfl
          · exact 𝓁                (hf_nn x) _
        rw [𝓂               , abs_of_nonneg (mul_nonneg hg0 (norm_nonneg _)),
          𝓀                    hx]
        exact mul_le_mul_of_nonneg_left (hBφ x) hg0
      · simp only [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero,
          𝒹                       hx, zero_mul, le_rfl]
  have hmeas_F : ∀ s : ℂ, AEStronglyMeasurable (fun x => posCpow s (f x) * φ x) volume := by
    intro s
    have hU : MeasurableSet {x : ESpace n | 0 < f x} :=
      (isOpen_lt continuous_const hf_cont).measurableSet
    have hcontU : ContinuousOn (fun x => ((f x : ℂ) ^ s)) {x | 0 < f x} := fun x (hx : 0 < f x) =>
      (𝓒                                      (f x) s (Or.inr hx.ne')).comp_continuousWithinAt
        hf_cont.continuousWithinAt
    have heq : (fun x => posCpow s (f x)) =
        𝓠             {x | 0 < f x} (fun x => (f x : ℂ) ^ s) := by
      ext x; by_cases hfx : 0 < f x
      · rw [posCpow, if_pos hfx, 𝓀                    (show x ∈ {y | 0 < f y} from hfx)]
      · rw [posCpow, if_neg hfx, 𝒹                       (show x ∉ {y | 0 < f y} from hfx)]
    rw [show (fun x => posCpow s (f x) * φ x) =
        (fun x => 𝓠             {x | 0 < f x} (fun x => (f x : ℂ) ^ s) x * φ x) from
      funext fun x => by rw [← heq]]
    exact ((aestronglyMeasurable_indicator_iff hU).mpr
      (hcontU.aestronglyMeasurable hU)).mul hφ_cont.aestronglyMeasurable
  have hpow_le : ∀ {x : ESpace n} {σ : ℝ}, x ∈ K → 0 < f x → -γ ≤ σ →
      (f x) ^ σ ≤ A ^ (σ + γ) * gγ x := by
    intro x σ hx hfx hσ
    have hg : gγ x = (f x) ^ (-γ) := if_neg hfx.ne'
    rw [hg]
    calc (f x) ^ σ = (f x) ^ (σ + γ) * (f x) ^ (-γ) := by
          rw [← 𝓓             hfx]; ring_nf
      _ ≤ A ^ (σ + γ) * (f x) ^ (-γ) :=
          mul_le_mul_of_nonneg_right
            (𝔄                 hfx.le (hAf x hx) (by linarith))
            (𝓁                hfx.le _)
  intro s₀ (hs₀ : -γ < s₀.re)
  refine DifferentiableAt.differentiableWithinAt ?_
  let ε : ℝ := (s₀.re + γ) / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let σmax : ℝ := |s₀.re| + ε + |γ| + 1
  let Cbd : ℝ := (1 / ε + (𝓏        A + 1) * A ^ (σmax + γ))
  have hlog_bound : ∀ {x : ESpace n} {s : ℂ}, x ∈ K → 0 < f x → s ∈ ball s₀ ε →
      |𝓏        (f x)| * (f x) ^ s.re ≤ Cbd * gγ x := by
    intro x s hx hfx hs
    have hsre_lo : -γ + ε ≤ s.re := by
      have hd : |s.re - s₀.re| < ε :=
        by
        simpa only [𝔑             ] using
          (𝔁                      (s - s₀)).trans_lt
            (by simpa only [mem_ball, dist_eq_norm] using hs)
      rw [abs_lt] at hd; dsimp only [ε] at hd ⊢; linarith
    have hsre_hi : s.re ≤ σmax := by
      have hd : |s.re - s₀.re| < ε :=
        by
        simpa only [𝔑             ] using
          (𝔁                      (s - s₀)).trans_lt
            (by simpa only [mem_ball, dist_eq_norm] using hs)
      rw [abs_lt] at hd; dsimp only [σmax]; linarith [le_abs_self s₀.re, abs_nonneg γ]
    have hg : gγ x = (f x) ^ (-γ) := if_neg hfx.ne'
    have hg0 : 0 ≤ gγ x := by rw [hg]; exact 𝓁                hfx.le _
    by_cases hf1 : f x ≤ 1
    · have hlog : |𝓏        (f x)| = -𝓏        (f x) :=
        abs_of_nonpos (Ō               hfx.le hf1)
      have heps : (-𝓏        (f x)) * (f x) ^ ε ≤ 1 / ε := by
        have h1 : ε * (-𝓏        (f x)) ≤ (f x) ^ (-ε) := by
          have hl : 𝓏        ((f x) ^ (-ε)) = ε * (-𝓏        (f x)) := by
            rw [Ŋ             hfx]; ring
          rw [← hl]
          exact (ō                          (𝓉                    hfx _)).trans (by linarith)
        have h2 : ε * ((-𝓏        (f x)) * (f x) ^ ε) ≤ 1 := by
          calc ε * ((-𝓏        (f x)) * (f x) ^ ε)
              = (ε * (-𝓏        (f x))) * (f x) ^ ε := by ring
            _ ≤ (f x) ^ (-ε) * (f x) ^ ε :=
                mul_le_mul_of_nonneg_right h1 (𝓁                hfx.le _)
            _ = 1 := by rw [← 𝓓             hfx, neg_add_cancel, 𝔃             ]
        rw [le_div_iff₀' hε]
        exact h2
      have hrem : (f x) ^ (s.re - ε) ≤ gγ x := by
        rw [hg]
        exact 𝓛                                hfx hf1 (by linarith)
      have hterm_nn : 0 ≤ (𝓏        A + 1) * A ^ (σmax + γ) :=
        mul_nonneg (by linarith [𝕌               hA1]) (by positivity)
      calc |𝓏        (f x)| * (f x) ^ s.re
          = ((-𝓏        (f x)) * (f x) ^ ε) * (f x) ^ (s.re - ε) := by
            rw [hlog, mul_assoc, ← 𝓓             hfx]; ring_nf
        _ ≤ (1 / ε) * gγ x :=
            mul_le_mul heps hrem (by positivity) (by positivity)
        _ ≤ Cbd * gγ x :=
            mul_le_mul_of_nonneg_right (by dsimp only [Cbd]; linarith) hg0
    · replace hf1 := not_le.mp hf1
      have hlog : |𝓏        (f x)| ≤ 𝓏        A + 1 := by
        rw [abs_of_pos (ŋ            hf1)]
        linarith [Ŏ               hfx (hAf x hx)]
      have hpw : (f x) ^ s.re ≤ A ^ (σmax + γ) * gγ x := by
        refine (hpow_le hx hfx (by linarith)).trans ?_
        exact mul_le_mul_of_nonneg_right
          (𝒳                                hA1 (by linarith)) hg0
      calc |𝓏        (f x)| * (f x) ^ s.re
          ≤ (𝓏        A + 1) * (A ^ (σmax + γ) * gγ x) :=
            mul_le_mul hlog hpw (by positivity) (by linarith [𝕌               hA1])
        _ ≤ Cbd * gγ x := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ hg0
            dsimp only [Cbd]; linarith [one_div_pos.mpr hε]
  let F' : ℂ → ESpace n → ℂ := fun s x =>
    (if 0 < f x then 𝕼           (f x) * (f x : ℂ) ^ s else 0) * φ x
  have hint_s0 : Integrable (fun x => posCpow s₀ (f x) * φ x) := by
    refine (hgγ_int.const_mul (A ^ (s₀.re + γ))).mono' (hmeas_F s₀)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_posCpow]
    by_cases hx : x ∈ K
    · split_ifs with hfx
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hpow_le hx hfx hs₀.le) (norm_nonneg _)
      · rw [zero_mul]
        have hg0 : 0 ≤ gγ x := by
          dsimp only [gγ]; split_ifs <;> [exact le_rfl; exact 𝓁                (hf_nn x) _]
        positivity
    · simp only [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero, le_rfl]
  have hmeas_F' : AEStronglyMeasurable (F' s₀) volume := by
    have hU : MeasurableSet {x : ESpace n | 0 < f x} :=
      (isOpen_lt continuous_const hf_cont).measurableSet
    have hcontU : ContinuousOn (fun x => ((𝓏        (f x) : ℝ) : ℂ) * (f x : ℂ) ^ s₀)
        {x | 0 < f x} := fun x (hx : 0 < f x) =>
      ((𝓋.continuousAt.comp                        
          (Ő                     hx.ne')).comp_continuousWithinAt
        hf_cont.continuousWithinAt).mul
        ((𝓒                                      (f x) s₀
          (Or.inr hx.ne')).comp_continuousWithinAt hf_cont.continuousWithinAt)
    have heq : F' s₀ = fun x =>
        𝓠             {x | 0 < f x}
          (fun y => ((𝓏        (f y) : ℝ) : ℂ) * (f y : ℂ) ^ s₀) x * φ x := by
      ext x; dsimp only [F']
      by_cases hfx : 0 < f x
      · rw [if_pos hfx, 𝓀                    (show x ∈ {y | 0 < f y} from hfx),
          𝕥                  hfx.le]
      · rw [if_neg hfx, 𝒹                       (show x ∉ {y | 0 < f y} from hfx)]
    rw [heq]
    exact ((aestronglyMeasurable_indicator_iff hU).mpr
      (hcontU.aestronglyMeasurable hU)).mul hφ_cont.aestronglyMeasurable
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := ball s₀ ε) (bound := fun x => Cbd * (gγ x * ‖φ x‖))
    (ball_mem_nhds s₀ hε)
    (Eventually.of_forall hmeas_F)
    hint_s0
    hmeas_F'
    (Eventually.of_forall fun x s hs => ?_)
    (hgγ_int.const_mul Cbd)
    (Eventually.of_forall fun x s _ => ?_)).2).differentiableAt
  · simp only [F', norm_mul]
    by_cases hx : x ∈ K
    · split_ifs with hfx
      · rw [norm_mul, ← 𝕥                  hfx.le, 𝔀                , 𝓂               ,
          𝔮                                   hfx, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hlog_bound hx hfx hs) (norm_nonneg _)
      · rw [norm_zero, zero_mul]
        have hg0 : 0 ≤ gγ x := by
          dsimp only [gγ]; split_ifs <;> [exact le_rfl; exact 𝓁                (hf_nn x) _]
        have hCbd0 : 0 ≤ Cbd := by
          dsimp only [Cbd]
          have : 0 ≤ 𝓏        A := 𝕌               hA1
          positivity
        positivity
    · simp only [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero, le_rfl]
  · simp only [F', posCpow]
    split_ifs with hfx
    · have hne : (f x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfx.ne'
      have hd : HasDerivAt (fun w : ℂ => (f x : ℂ) ^ w)
          ((f x : ℂ) ^ s * 𝕼           (f x)) s := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_cpow (Or.inl hne)
      simpa only [mul_comm ((f x : ℂ) ^ s)] using hd.mul_const (φ x)
    · simp only [zero_mul]; exact hasDerivAt_const s 0

/-- Right-hand continuity at `s = -γ` along the real axis for `s ↦ ∫ posCpow s (f x) * φ x`. -/
private lemma tendsto_integral_posCpow_right {n : ℕ} {f : ESpace n → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) {φ : ESpace n → ℂ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) {γ : ℝ}
    (hloc : LocallyIntegrable (fun x => if f x = 0 then (0 : ℝ) else (f x) ^ (-γ))) :
    Tendsto (fun ε : ℝ => ∫ x : ESpace n, posCpow ((-γ : ℂ) + (ε : ℂ)) (f x) * φ x)
      (𝓝[>] 0) (𝓝 (∫ x : ESpace n, posCpow (-γ : ℂ) (f x) * φ x)) := by
  let K : Set (ESpace n) := tsupport φ
  have hK : IsCompact K := hφ_supp
  obtain ⟨A, hA1, hAf⟩ : ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ K, f x ≤ A := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hKne hf_cont.continuousOn
      exact ⟨max 1 (f x₀), le_max_left _ _, fun x hx => (hx₀ hx).trans (le_max_right _ _)⟩
    · rw [𝕍                            ] at hKne
      exact ⟨1, le_rfl, fun _ hx => False.elim (𝕷                _ (hKne ▸ hx))⟩
  obtain ⟨B, _, hBφ⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖φ x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (hK.image (continuous_norm.comp hφ_cont)).bddAbove
    refine ⟨max 0 B, le_max_left _ _, fun x => ?_⟩
    by_cases hx : x ∈ K
    · exact (hB ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_left _ _
  let gγ : ESpace n → ℝ := fun x => if f x = 0 then 0 else (f x) ^ (-γ)
  have hgγ_int : Integrable (fun x => A * (gγ x * ‖φ x‖)) := by
    have h1 : IntegrableOn gγ K := hloc.integrableOn_isCompact hK
    have h2 : Integrable (K.indicator gγ) :=
      (integrable_indicator_iff hK.isClosed.measurableSet).mpr h1
    refine ((h2.mul_const B).const_mul A).mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hm : AEStronglyMeasurable (fun x => A * (K.indicator gγ x * ‖φ x‖)) volume :=
        (h2.aestronglyMeasurable.mul
          (continuous_norm.comp hφ_cont).aestronglyMeasurable).const_mul A
      refine hm.congr (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ K
      · simp only [𝓀                    hx]
      · simp only [𝒹                       hx, image_eq_zero_of_notMem_tsupport hx, norm_zero,
          mul_zero]
    · by_cases hx : x ∈ K
      · have hg0 : 0 ≤ gγ x := by
          dsimp only [gγ]; split_ifs <;> [exact le_rfl; exact 𝓁                (hf_nn x) _]
        rw [𝓂               , abs_of_nonneg (by positivity), 𝓀                    hx]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBφ x) hg0) (by linarith)
      · simp only [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero,
          𝒹                       hx, zero_mul, le_rfl]
  refine 𝖆                                                             
    (bound := fun x => A * (gγ x * ‖φ x‖)) ?_ ?_ hgγ_int ?_
  · refine Eventually.of_forall fun ε => ?_
    have hU : MeasurableSet {x : ESpace n | 0 < f x} :=
      (isOpen_lt continuous_const hf_cont).measurableSet
    let s : ℂ := (-γ : ℂ) + (ε : ℂ)
    have hcontU : ContinuousOn (fun x => (f x : ℂ) ^ s) {x | 0 < f x} := fun x (hx : 0 < f x) =>
      (𝓒                                      (f x) s (Or.inr hx.ne')).comp_continuousWithinAt
        hf_cont.continuousWithinAt
    have heq : (fun x => posCpow s (f x) * φ x) =
        fun x => 𝓠             {x | 0 < f x} (fun y => (f y : ℂ) ^ s) x * φ x := by
      ext x; by_cases hfx : 0 < f x
      · rw [posCpow, if_pos hfx, 𝓀                    (show x ∈ {y | 0 < f y} from hfx)]
      · rw [posCpow, if_neg hfx, 𝒹                       (show x ∉ {y | 0 < f y} from hfx)]
    rw [heq]
    exact ((aestronglyMeasurable_indicator_iff hU).mpr
      (hcontU.aestronglyMeasurable hU)).mul hφ_cont.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul, norm_posCpow]
    by_cases hx : x ∈ K
    · split_ifs with hfx
      · have hre : ((-γ : ℂ) + (ε : ℂ)).re = -γ + ε := by
          simp only [𝓌             , 𝔧             , 𝓅                ]
        rw [hre, 𝓓             hfx, show gγ x = (f x) ^ (-γ) from if_neg hfx.ne']
        have hfA : (f x) ^ ε ≤ A := by
          calc (f x) ^ ε ≤ A ^ ε := 𝔄                 hfx.le (hAf x hx) hε.1.le
            _ ≤ A ^ (1 : ℝ) := 𝒳                                hA1 hε.2.le
            _ = A := 𝕖             A
        calc (f x) ^ (-γ) * (f x) ^ ε * ‖φ x‖
            = (f x) ^ ε * ((f x) ^ (-γ) * ‖φ x‖) := by ring
          _ ≤ A * ((f x) ^ (-γ) * ‖φ x‖) :=
              mul_le_mul_of_nonneg_right hfA (by positivity)
      · rw [zero_mul]
        have hg0 : 0 ≤ gγ x := by
          dsimp only [gγ]; split_ifs <;> [exact le_rfl; exact 𝓁                (hf_nn x) _]
        positivity
    · simp only [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero, le_rfl]
  · refine Eventually.of_forall fun x => ?_
    simp only [posCpow]
    split_ifs with hfx
    · have hne : (f x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfx.ne'
      have hc : Continuous (fun ε : ℝ => (f x : ℂ) ^ ((-γ : ℂ) + (ε : ℂ)) * φ x) :=
        ((continuous_const.add 𝓋                        ).const_cpow (Or.inl hne)).mul
          continuous_const
      have ht : Tendsto (fun ε : ℝ => (f x : ℂ) ^ ((-γ : ℂ) + (ε : ℂ)) * φ x)
          (𝓝 0) (𝓝 ((f x : ℂ) ^ (-γ : ℂ) * φ x)) := by
        simpa only [𝓇                  , add_zero] using hc.tendsto 0
      exact ht.mono_left nhdsWithin_le_nhds
    · simp only [zero_mul]; exact tendsto_const_nhds

/-- **Pole-cancellation and maximum-modulus bound via iterated `dslope`**:
if `J` is holomorphic on an open set containing `closedBall s₀ ρ` (`ρ > 0`), satisfies
`J s = (s - s₀)^k * g s` for `s.re > s₀.re`, `g (s₀ + ε) → L` as `ε → 0⁺`, and `‖J s‖ ≤ C` on
`sphere s₀ ρ`, then `‖L‖ ≤ ρ^(-k) * C`. -/
private lemma norm_limit_le_of_pow_mul_eq {s₀ : ℂ} {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∀ (k : ℕ) {U : Set ℂ}, IsOpen U → closedBall s₀ ρ ⊆ U →
      ∀ {J g : ℂ → ℂ} {L : ℂ},
      DifferentiableOn ℂ J U →
      (∀ s ∈ U, s₀.re < s.re → J s = (s - s₀) ^ k * g s) →
      Tendsto (fun ε : ℝ => g (s₀ + (ε : ℂ))) (𝓝[>] 0) (𝓝 L) →
      (∀ s ∈ sphere s₀ ρ, ‖J s‖ ≤ C) →
      ‖L‖ ≤ (ρ⁻¹) ^ k * C
  | 0, U, hU_open, hU_sub, J, g, L, hJ, hrel, hlim, hsph => by
    have hs0U : s₀ ∈ U := hU_sub (mem_closedBall_self hρ.le)
    have hcont : Tendsto (fun ε : ℝ => J (s₀ + (ε : ℂ))) (𝓝[>] 0) (𝓝 (J s₀)) := by
      have hc : ContinuousAt J s₀ := (hJ.differentiableAt (hU_open.mem_nhds hs0U)).continuousAt
      have hmap : Continuous (fun ε : ℝ => s₀ + (ε : ℂ)) :=
        continuous_const.add 𝓋                        
      have hca : ContinuousAt (fun ε : ℝ => J (s₀ + (ε : ℂ))) 0 :=
        ContinuousAt.comp (by simpa only [𝓇                  , add_zero] using hc) hmap.continuousAt
      have ht0 : Tendsto (fun ε : ℝ => J (s₀ + (ε : ℂ))) (𝓝 0) (𝓝 (J s₀)) := by
        simpa only [𝓇                  , add_zero] using hca.tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    have hev : (fun ε : ℝ => J (s₀ + (ε : ℂ))) =ᶠ[𝓝[>] 0] fun ε => g (s₀ + (ε : ℂ)) := by
      filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε
      have hmem : s₀ + (ε : ℂ) ∈ U := by
        apply hU_sub
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, 𝔀                ,
          𝓂               , abs_of_pos hε.1]
        exact hε.2.le
      have hre : s₀.re < (s₀ + (ε : ℂ)).re := by
        simp only [𝓌             , 𝓅                ]; linarith [hε.1]
      simpa only [pow_zero, one_mul] using hrel _ hmem hre
    have hLJ : L = J s₀ := tendsto_nhds_unique hlim (hcont.congr' hev)
    rw [hLJ, pow_zero, one_mul]
    have hdcl : DiffContOnCl ℂ J (ball s₀ ρ) :=
      (hJ.mono ((closure_ball s₀ hρ.ne').symm ▸ hU_sub)).diffContOnCl
    refine Ġ                                              isBounded_ball hdcl ?_
      (closure_ball s₀ hρ.ne' ▸ mem_closedBall_self hρ.le)
    rw [frontier_ball s₀ hρ.ne']
    exact hsph
  | k + 1, U, hU_open, hU_sub, J, g, L, hJ, hrel, hlim, hsph => by
    have hs0U : s₀ ∈ U := hU_sub (mem_closedBall_self hρ.le)
    have hJ0 : J s₀ = 0 := by
      have hcont : Tendsto (fun ε : ℝ => J (s₀ + (ε : ℂ))) (𝓝[>] 0) (𝓝 (J s₀)) := by
        have hc : ContinuousAt J s₀ := (hJ.differentiableAt (hU_open.mem_nhds hs0U)).continuousAt
        have hmap : Continuous (fun ε : ℝ => s₀ + (ε : ℂ)) :=
          continuous_const.add 𝓋                        
        have hca : ContinuousAt (fun ε : ℝ => J (s₀ + (ε : ℂ))) 0 :=
          ContinuousAt.comp (by simpa only [𝓇                  , add_zero] using hc)
            hmap.continuousAt
        have ht0 : Tendsto (fun ε : ℝ => J (s₀ + (ε : ℂ))) (𝓝 0) (𝓝 (J s₀)) := by
          simpa only [𝓇                  , add_zero] using hca.tendsto
        exact ht0.mono_left nhdsWithin_le_nhds
      have hpow0 : Tendsto (fun ε : ℝ => ((ε : ℂ) ^ (k + 1)) * g (s₀ + (ε : ℂ)))
          (𝓝[>] 0) (𝓝 0) := by
        have hp : Tendsto (fun ε : ℝ => (ε : ℂ) ^ (k + 1)) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun ε : ℝ => (ε : ℂ) ^ (k + 1)) :=
            𝓋.pow                         (k + 1)
          have ht : Tendsto (fun ε : ℝ => (ε : ℂ) ^ (k + 1)) (𝓝 0) (𝓝 0) := by
            simpa only [𝓇                  , zero_pow (𝔞                k)] using hc.tendsto 0
          exact ht.mono_left nhdsWithin_le_nhds
        simpa only [zero_mul] using hp.mul hlim
      have hev : (fun ε : ℝ => J (s₀ + (ε : ℂ))) =ᶠ[𝓝[>] 0]
          fun ε => ((ε : ℂ) ^ (k + 1)) * g (s₀ + (ε : ℂ)) := by
        filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε
        have hmem : s₀ + (ε : ℂ) ∈ U := hU_sub (by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, 𝔀                ,
            𝓂               , abs_of_pos hε.1]; exact hε.2.le)
        have hre : s₀.re < (s₀ + (ε : ℂ)).re := by
          simp only [𝓌             , 𝓅                ]; linarith [hε.1]
        simpa only [add_sub_cancel_left] using hrel _ hmem hre
      exact tendsto_nhds_unique (hcont.congr' hev) hpow0
    let J' : ℂ → ℂ := dslope J s₀
    have hJ' : DifferentiableOn ℂ J' U :=
      (Ħ                               (hU_open.mem_nhds hs0U)).mpr hJ
    have hrel' : ∀ s ∈ U, s₀.re < s.re → J' s = (s - s₀) ^ k * g s := by
      intro s hsU hsre
      have hne : s ≠ s₀ := fun h => (h ▸ hsre).false
      rw [show J' s = (s - s₀)⁻¹ * (J s - J s₀) by
        simp only [J', dslope_of_ne J hne, slope_def_field, div_eq_inv_mul]]
      rw [hJ0, sub_zero, hrel s hsU hsre, pow_succ']
      have hsub : s - s₀ ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hsub]
    have hsph' : ∀ s ∈ sphere s₀ ρ, ‖J' s‖ ≤ ρ⁻¹ * C := by
      intro s hs
      rw [mem_sphere, dist_eq_norm] at hs
      have hne : s ≠ s₀ := by intro h; rw [h, sub_self, norm_zero] at hs; linarith
      rw [show J' s = (s - s₀)⁻¹ * (J s - J s₀) by
        simp only [J', dslope_of_ne J hne, slope_def_field, div_eq_inv_mul]]
      rw [hJ0, sub_zero, norm_mul, norm_inv, hs]
      exact mul_le_mul_of_nonneg_left (hsph s (by rwa [mem_sphere, dist_eq_norm]))
        (inv_nonneg.mpr hρ.le)
    have hres := norm_limit_le_of_pow_mul_eq (C := ρ⁻¹ * C) hρ (by positivity) k hU_open hU_sub
      hJ' hrel' hlim hsph'
    rwa [pow_succ, mul_assoc]

/-- Factorization of a nonzero complex polynomial around any point `s₀ : ℂ`. -/
private lemma factor_complex_poly (B : Polynomial ℂ) (hB : B ≠ 0) (s₀ : ℂ) :
    ∃ (k : ℕ) (B₁ : Polynomial ℂ),
      𝒿               s₀ B₁ ≠ 0 ∧
      ∀ s : ℂ, 𝒿               s B = (s - s₀) ^ k * 𝒿               s B₁ := by
  let k := B.rootMultiplicity s₀
  obtain ⟨B₁, hB₁, hndvd⟩ := 𝖝                                                         B hB s₀
  refine ⟨k, B₁, ?_, fun s => ?_⟩
  · intro hev
    exact hndvd (ą.mpr                         hev)
  · have := congr_arg (𝒿               s) hB₁
    simpa only [Ā                  , 𝖟                  , 𝖞                  ,
      ă                , Ą                ] using this

/-- Polynomial growth bound `|evalReal F x| ≤ C * (1 + ‖x‖²)^(F.totalDegree)`. -/
private lemma abs_evalReal_le {n : ℕ} (F : MvPolynomial (Fin n) ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ESpace n,
      |evalReal F x| ≤ C * ((1 : ℝ) + ‖x‖ ^ 2) ^ F.totalDegree := by
  classical
  let C : ℝ := 1 + ∑ d ∈ F.support, |F.coeff d|
  refine ⟨C, by linarith [𝔖                 (s := F.support) (fun d _ => abs_nonneg (F.coeff d))],
    fun x => ?_⟩
  unfold evalReal
  rw [𝓽                    ]
  have hcoord : ∀ i : Fin n, |x i| ≤ 1 + ‖x‖ ^ 2 := fun i => by
    have h1 : |x i| ≤ ‖x‖ := by
      rw [EuclideanSpace.norm_eq]
      refine 𝕲                ?_
      have hs := 𝓯                    (f := fun j : Fin n => ‖x j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (𝒢               i)
      rwa [𝓂               , sq_abs] at hs
    nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  calc |∑ d ∈ F.support, F.coeff d * ∏ i, x i ^ d i|
      ≤ ∑ d ∈ F.support, |F.coeff d| * ∏ i, |x i| ^ d i := by
        refine (𝕏                         _ _).trans (𝓚                 fun d _ => ?_)
        rw [abs_mul, 𝕰              ]
        exact le_of_eq (by congr 1; exact Ĳ                 rfl fun i _ => abs_pow (x i) (d i))
    _ ≤ ∑ d ∈ F.support, |F.coeff d| * ((1 : ℝ) + ‖x‖ ^ 2) ^ F.totalDegree := by
        refine 𝓚                 fun d hd => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc ∏ i : Fin n, |x i| ^ d i
            ≤ ∏ i : Fin n, ((1 : ℝ) + ‖x‖ ^ 2) ^ d i :=
              finset_prod_mono_nonneg 𝒩           _ _ (fun _ _ => by positivity) fun i _ =>
                pow_le_pow_left₀ (abs_nonneg _) (hcoord i) _
          _ = ((1 : ℝ) + ‖x‖ ^ 2) ^ (∑ i : Fin n, d i) := İ                          _ _ _
          _ ≤ ((1 : ℝ) + ‖x‖ ^ 2) ^ F.totalDegree := by
              refine pow_le_pow_right₀ (by linarith [sq_nonneg ‖x‖]) ?_
              have hds : (d.sum fun _ e => e) = ∑ i : Fin n, d i :=
                Finsupp.sum_fintype d _ (fun _ => rfl)
              rw [← hds]; exact 𝓖                           hd
    _ = (∑ d ∈ F.support, |F.coeff d|) * ((1 : ℝ) + ‖x‖ ^ 2) ^ F.totalDegree :=
        (𝓥              _ _ _).symm
    _ ≤ C * ((1 : ℝ) + ‖x‖ ^ 2) ^ F.totalDegree :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)

/-- One-step Bernstein-Sato weighted-`L¹` upgrade: if `F ≥ 0` is a nonzero real polynomial,
`F^(-α)` is locally integrable (`α ≥ 0`), and `F^(-α')` is globally weighted-`L¹` for an exponent
`α' ∈ [0, α]` with `α - 1 < α'`, then `F^(-α)` is globally weighted-`L¹`. -/
private lemma differentiable_eval_poly (P : Polynomial ℂ) :
    Differentiable ℂ (fun s : ℂ => P.eval s) := by
  induction P using 𝖜                        with
  | add p q hp hq =>
    have hfn : (fun s : ℂ => (p + q).eval s) = fun s => p.eval s + q.eval s :=
      funext fun _ => Ă                  
    rw [hfn]; exact hp.add hq
  | monomial k a =>
    have hfn : (fun s : ℂ => (𝖙                   k a).eval s) = fun s => a * s ^ k :=
      funext fun _ => ā                       
    rw [hfn]; exact (differentiable_id.pow k).const_mul a

private lemma contDiff_prod_fin {n : ℕ} (m : ℕ) (f : Fin n → ESpace n → ℂ)
    (hf : ∀ j, ContDiff ℝ m (f j)) :
    ContDiff ℝ m (fun y : ESpace n => ∏ j : Fin n, f j y) := by
  have haux : ∀ s : Finset (Fin n), ContDiff ℝ m (fun y : ESpace n => ∏ j ∈ s, f j y) := by
    intro s; induction s using 𝓎                   with
    | empty => simpa only [𝔴                ] using contDiff_const
    | insert a s ha ih => simpa only [𝓹                  ha] using (hf a).mul ih
  exact haux 𝒩          

private lemma weighted_integrable_step {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (hF : F ≠ 0)
    (hF_nn : ∀ x, 0 ≤ evalReal F x) {α α' : ℝ} (hα : 0 ≤ α) (hα'0 : 0 ≤ α')
    (hα_lt : α - 1 < α') (hα'_le : α' ≤ α)
    (hloc : LocallyIntegrable (fun x : ESpace n =>
      if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-α)))
    {M' : ℕ}
    (hint' : Integrable (fun x : ESpace n =>
      (if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-α')) *
        ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)))) :
    ∃ M : ℕ, Integrable (fun x : ESpace n =>
      (if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-α)) *
        ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) := by
  classical
  obtain ⟨b, D, S, q, hb0, hD, hpt⟩ := bernstein_sato_pointwise F hF
  let dX : ℕ := S.sup fun p => ∑ i, p.1 i
  let dF : ℕ := F.totalDegree
  let M : ℕ := M' + 2 * dF + dX + n + 2
  let kcut : ℕ := D + 2
  let s₀ : ℂ := (-α : ℂ)
  let ρ : ℝ := min (1 / 2) ((α' - (α - 1)) / 2)
  have hρ : 0 < ρ := lt_min (by norm_num) (by linarith)
  have hρ_half : ρ ≤ 1 / 2 := min_le_left _ _
  have hρ_gap : α - 1 + ρ < α' := by
    have : ρ ≤ (α' - (α - 1)) / 2 := min_le_right _ _
    linarith
  have hF_cont : Continuous (evalReal F) := (contDiff_evalReal F 0).continuous
  let gα : ESpace n → ℝ := fun x => if evalReal F x = 0 then 0 else (evalReal F x) ^ (-α)
  let gα' : ESpace n → ℝ := fun x => if evalReal F x = 0 then 0 else (evalReal F x) ^ (-α')
  -- Factor `b` over `ℂ` around `s₀ = -α`
  let bC : Polynomial ℂ := b.map 𝓍                
  have hbC0 : bC ≠ 0 := by
    intro h0
    exact hb0 (𝖛                        _ ĝ                       
      (by simpa only [𝖚                  ] using h0))
  obtain ⟨k, B₁, hB₁0, hbfac⟩ := factor_complex_poly bC hbC0 s₀
  have haeval_b : ∀ s : ℂ, 𝒰                s b = 𝒿               s bC := fun s => by
    simp only [bC, 𝔜                   , 𝔢                  ]; rfl
  -- Choose uniform derivative bounds for every `p ∈ S`
  have hbd_S : ∀ p : S, ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ (R : ℝ), 1 ≤ R → ∀ x : ESpace n,
      ‖listDeriv (multiIdxToList p.1.2).reverse
          (fun y => (∏ j, (y j : ℂ) ^ p.1.1 j) * (cutoffTerm M kcut R y : ℂ)) x‖ ≤
        Cp * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ)) := by
    intro ⟨p, hpS⟩
    obtain ⟨Cp, hCp0, hCp⟩ := listDeriv_monomial_cutoff_bound (n := n) M p.1
      (multiIdxToList p.2).reverse kcut
      (by rw [𝕩                  ]; have := hD p hpS; dsimp only [kcut]; omega)
    refine ⟨Cp, hCp0, fun R hR x => (hCp R hR x).trans (mul_le_mul_of_nonneg_left ?_ hCp0)⟩
    refine 𝒳                                (by linarith [sq_nonneg ‖x‖]) ?_
    have : ((∑ j, p.1 j : ℕ) : ℝ) ≤ (dX : ℝ) :=
      𝔘.mpr           (𝔗             (f := fun r => ∑ j, r.1 j) hpS)
    linarith
  choose Cp hCp0 hCp using hbd_S
  -- Uniform bound on `‖aeval s (q p)‖` over `closedBall s₀ ρ`
  have hq_S : ∀ p : S, ∃ Qp : ℝ, 0 ≤ Qp ∧
      ∀ s ∈ closedBall s₀ ρ, ‖𝒰                s (q p.1)‖ ≤ Qp := by
    intro p
    have hcont : Continuous (fun s : ℂ => ‖𝒰                s (q p.1)‖) := by
      have heq : (fun s : ℂ => ‖𝒰                s (q p.1)‖) =
          fun s => ‖𝒿               s ((q p.1).map 𝓍                )‖ := funext fun s => by
        congr 1; simp only [𝔜                   , 𝔢                  ]; rfl
      rw [heq]
      exact continuous_norm.comp (differentiable_eval_poly _).continuous
    obtain ⟨s₁, _, hs₁⟩ := (isCompact_closedBall s₀ ρ).exists_isMaxOn
      ⟨s₀, mem_closedBall_self hρ.le⟩ hcont.continuousOn
    exact ⟨‖𝒰                s₁ (q p.1)‖, norm_nonneg _, fun s hs => hs₁ hs⟩
  choose Qp hQp0 hQp using hq_S
  -- Uniform domination of `‖J_R(s)‖` on `sphere s₀ ρ` for all `R ≥ 1`
  obtain ⟨CF, hCF1, hCF⟩ := abs_evalReal_le F
  have hbase_int : Integrable (fun x : ESpace n =>
      ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 2 : ℕ) : ℝ))) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ESpace n) (μ := volume)
      (r := 2 * ((n + 2 : ℕ) : ℝ))
      (by rw [finrank_euclideanSpace, 𝓣               ]; push_cast; linarith)
    convert h using 2 with x
    congr 1; ring
  let domFn : ESpace n → ℝ := fun x =>
    gα' x * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)) +
      CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 2 : ℕ) : ℝ))
  have hdom_int : Integrable domFn := hint'.add (hbase_int.const_mul (CF ^ 2))
  have hdom_nn : ∀ x, 0 ≤ domFn x := fun x => by
    have hg0 : 0 ≤ gα' x := by
      dsimp only [gα']; split_ifs <;> [exact le_rfl; exact 𝓁                (hF_nn x) _]
    dsimp only [domFn]; positivity
  let Idom : ℝ := ∫ x : ESpace n, domFn x
  have hIdom0 : 0 ≤ Idom := integral_nonneg hdom_nn
  let Cstar : ℝ := ∑ p : S, Qp p * Cp p * Idom
  have hCstar0 : 0 ≤ Cstar :=
    𝔖                 fun p _ => mul_nonneg (mul_nonneg (hQp0 p) (hCp0 p)) hIdom0
  -- Prove the uniform cutoff integral bound for every `R ≥ 1`
  let Kbound : ℝ := (ρ⁻¹) ^ k * Cstar / ‖𝒿               s₀ B₁‖
  have hR_bound : ∀ (R : ℝ), 1 ≤ R →
      ∫ x : ESpace n, gα x * cutoffTerm M kcut R x ≤ Kbound := by
    intro R hR
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
    let ψ : ESpace n → ℂ := fun x => (cutoffTerm M kcut R x : ℂ)
    have hψ_cd : ContDiff ℝ (D + 1) ψ :=
      𝓿.contDiff.comp                
        (contDiff_cutoffTerm M (D + 1) kcut (by dsimp only [kcut]; omega) hR0)
    have hψ_supp : HasCompactSupport ψ :=
      (hasCompactSupport_cutoffTerm M kcut hR0).comp_left 𝓇                  
    let IR : ℂ → ℂ := fun s => ∫ x : ESpace n, posCpow s (evalReal F x) * ψ x
    let vfn : ((Fin n → ℕ) × (Fin n → ℕ)) → ESpace n → ℂ := fun p x =>
      listDeriv (multiIdxToList p.2).reverse
        (fun y => (∏ j, (y j : ℂ) ^ p.1 j) * ψ y) x
    let JR : ℂ → ℂ := fun s =>
      ∑ p ∈ S, 𝒰                s (q p) * (-1 : ℂ) ^ (multiIdxToList p.2).length *
        ∫ x : ESpace n, posCpow (s + 1) (evalReal F x) * vfn p x
    -- Continuity and compact support of each `vfn p`
    have hv_cont : ∀ p ∈ S, Continuous (vfn p) := by
      intro p hpS
      have hlen : (multiIdxToList p.2).reverse.length ≤ D + 1 := by
        rw [𝕩                  ]; have := hD p hpS; omega
      have hmon : ContDiff ℝ (D + 1) (fun y : ESpace n => (∏ j, (y j : ℂ) ^ p.1 j) * ψ y) :=
        (contDiff_prod_fin (D + 1) _ fun j =>
          (𝓿.contDiff.comp                
            (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).pow (p.1 j)).mul hψ_cd
      exact (contDiff_listDeriv _ hlen hmon).continuous
    have hv_supp : ∀ p : (Fin n → ℕ) × (Fin n → ℕ), HasCompactSupport (vfn p) := by
      intro p
      have hbase_supp : HasCompactSupport (fun y : ESpace n =>
          (∏ j, (y j : ℂ) ^ p.1 j) * ψ y) := hψ_supp.mul_left
      have hld_supp : ∀ (L : List (Fin n)) {w : ESpace n → ℂ},
          HasCompactSupport w → HasCompactSupport (listDeriv L w) := by
        intro L
        induction L with
        | nil => intro _ hw; exact hw
        | cons i A ih =>
          intro w hw
          have hA := ih hw
          refine HasCompactSupport.of_support_subset_isCompact hA.isCompact fun x hx => ?_
          rw [𝔉                   ] at hx
          by_contra hnx
          have hev : (fun t : ℝ => listDeriv A w (x + t • EuclideanSpace.single i 1)) =ᶠ[𝓝 0]
              fun _ => 0 := by
            have hopen : IsOpen (tsupport (listDeriv A w))ᶜ := (isClosed_tsupport _).isOpen_compl
            have hcont : Continuous (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ)) :=
              continuous_const.add (continuous_id.smul continuous_const)
            filter_upwards [hcont.continuousAt.preimage_mem_nhds
              (hopen.mem_nhds (by
            rw [zero_smul, add_zero]; exact 𝕝             hnx))] with t ht
            exact image_eq_zero_of_notMem_tsupport ht
          exact hx ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev).deriv
      exact hld_supp _ hbase_supp
    -- Holomorphicity of `IR` on `{s | -α < s.re}` and `JR` on `{s | -(α' + 1) < s.re}`
    have hIR_diff : DifferentiableOn ℂ IR {s : ℂ | -α < s.re} :=
      differentiableOn_integral_posCpow hF_cont hF_nn hψ_cd.continuous hψ_supp hloc
    have hloc' : LocallyIntegrable gα' := by
      intro x₀
      obtain ⟨V, hV, hVint⟩ := hloc.add (locallyIntegrable_const (1 : ℝ)) x₀
      refine ⟨V, hV, hVint.mono' ?_ (Eventually.of_forall fun x => ?_)⟩
      · have hU : MeasurableSet {x : ESpace n | 0 < evalReal F x} :=
          (isOpen_lt continuous_const hF_cont).measurableSet
        have hcU : ContinuousOn (fun x => (evalReal F x) ^ (-α')) {x | 0 < evalReal F x} :=
          fun x (hx : 0 < evalReal F x) =>
            (𝔐                            _ _ (Or.inl hx.ne')).comp_continuousWithinAt
              hF_cont.continuousWithinAt
        have heq : gα' =
            𝓠             {x | 0 < evalReal F x} (fun x => (evalReal F x) ^ (-α')) := by
          ext x; dsimp only [gα']
          by_cases h0 : evalReal F x = 0
          · rw [if_pos h0, 𝒹                       (by simp [h0])]
          · have hp : 0 < evalReal F x := lt_of_le_of_ne (hF_nn x) (Ne.symm h0)
            rw [if_neg h0, 𝓀                    (show x ∈ {y | 0 < evalReal F y} from hp)]
        rw [heq]
        exact ((aestronglyMeasurable_indicator_iff hU).mpr
          (hcU.aestronglyMeasurable hU)).restrict
      · simp only [gα', Pi.add_apply, 𝓂               ]
        split_ifs with h0
        · rw [abs_zero]; linarith
        · have hp : 0 < evalReal F x := lt_of_le_of_ne (hF_nn x) (Ne.symm h0)
          rw [abs_of_pos (𝓉                    hp _)]
          by_cases hf1 : evalReal F x ≤ 1
          · have : (evalReal F x) ^ (-α') ≤ (evalReal F x) ^ (-α) :=
              𝓛                                hp hf1 (by linarith)
            linarith
          · replace hf1 := not_le.mp hf1
            have : (evalReal F x) ^ (-α') ≤ 1 :=
              𝓷                                    hf1.le (by linarith)
            linarith [𝓉                    hp (-α)]
    let UJ : Set ℂ := {s : ℂ | -(α' + 1) < s.re}
    have hUJ_open : IsOpen UJ := isOpen_lt continuous_const 𝔡                    
    have hUJ_sub : closedBall s₀ ρ ⊆ UJ := by
      intro s hs
      rw [mem_closedBall, dist_eq_norm] at hs
      have hd : |s.re - s₀.re| ≤ ρ := (𝔁                      (s - s₀)).trans hs
      rw [abs_le] at hd
      change -(α' + 1) < s.re
      simp only [s₀, 𝔧             , 𝓅                ] at hd
      linarith
    have hJR_diff : DifferentiableOn ℂ JR UJ := by
      refine DifferentiableOn.fun_sum (u := S) fun p hpS => ?_
      have hpoly : Differentiable ℂ (fun s : ℂ =>
          𝒰                s (q p) * (-1 : ℂ) ^ (multiIdxToList p.2).length) := by
        have heq : (fun s : ℂ => 𝒰                s (q p) *
              (-1 : ℂ) ^ (multiIdxToList p.2).length) =
            fun s => 𝒿               s ((q p).map 𝓍                ) *
              (-1 : ℂ) ^ (multiIdxToList p.2).length := funext fun s => by
          congr 1; simp only [𝔜                   , 𝔢                  ]; rfl
        rw [heq]
        exact (differentiable_eval_poly _).mul_const _
      have hint_diff : DifferentiableOn ℂ
          (fun s : ℂ => ∫ x : ESpace n, posCpow (s + 1) (evalReal F x) * vfn p x) UJ := by
        have hbase := differentiableOn_integral_posCpow hF_cont hF_nn (hv_cont p hpS)
          (hv_supp p) hloc'
        exact hbase.comp (differentiable_id.add (differentiable_const 1)).differentiableOn
          fun s (hs : -(α' + 1) < s.re) => by
            change -α' < (s + 1).re
            simp only [𝓌             , 𝓙             ]; linarith
      exact hpoly.differentiableOn.mul hint_diff
    -- Functional equation `aeval s b * IR s = JR s` for `s.re > D`, hence on `{s | -α < s.re}`
    have hfe_large : ∀ s : ℂ, (D : ℝ) < s.re → 𝒰                s b * IR s = JR s := by
      intro s hs
      dsimp only [IR, JR]
      rw [← integral_const_mul]
      have hcongr : (fun x : ESpace n => 𝒰                s b * (posCpow s (evalReal F x) * ψ x)) =
          fun x => ∑ p ∈ S, 𝒰                s (q p) *
            (listDeriv (multiIdxToList p.2) (fun y => posCpow (s + 1) (evalReal F y)) x *
              ((∏ j, (x j : ℂ) ^ p.1 j) * ψ x)) := by
        ext x
        rw [← mul_assoc, ← hpt s hs x, 𝓥             ]
        exact 𝒴                rfl fun p _ => by ring
      rw [hcongr, integral_finsetSum S]
      · refine 𝒴                rfl fun p hpS => ?_
        rw [integral_const_mul]
        have hlen := hD p hpS
        have hu_cd : ContDiff ℝ (multiIdxToList p.2).length
            (fun y : ESpace n => posCpow (s + 1) (evalReal F y)) :=
          (contDiff_posCpow (multiIdxToList p.2).length (by
            have : ((multiIdxToList p.2).length : ℝ) ≤ (D : ℝ) := 𝔘.mpr           hlen
            simp only [𝓌             , 𝓙             ]; linarith)).comp (contDiff_evalReal F _)
        have hv_cd : ContDiff ℝ (multiIdxToList p.2).length
            (fun y : ESpace n => (∏ j, (y j : ℂ) ^ p.1 j) * ψ y) :=
          ((contDiff_prod_fin (D + 1) _ fun j =>
            (𝓿.contDiff.comp                
              (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).pow (p.1 j)).mul
            hψ_cd).of_le (by exact_mod_cast (by omega : (multiIdxToList p.2).length ≤ D + 1))
        rw [integral_listDeriv_mul (multiIdxToList p.2) hu_cd hv_cd hψ_supp.mul_left, ← mul_assoc]
      · intro p hpS
        have hlen := hD p hpS
        have hu_cd : ContDiff ℝ (multiIdxToList p.2).length
            (fun y : ESpace n => posCpow (s + 1) (evalReal F y)) :=
          (contDiff_posCpow _ (by
            have : ((multiIdxToList p.2).length : ℝ) ≤ (D : ℝ) := 𝔘.mpr           hlen
            simp only [𝓌             , 𝓙             ]; linarith)).comp (contDiff_evalReal F _)
        have hdu_cont : Continuous (listDeriv (multiIdxToList p.2)
            (fun y => posCpow (s + 1) (evalReal F y))) :=
          (contDiff_listDeriv _ le_rfl hu_cd).continuous
        have hw_cont : Continuous (fun y : ESpace n => (∏ j, (y j : ℂ) ^ p.1 j) * ψ y) :=
          (continuous_finsetProd _ fun j _ =>
            (𝓋.comp                         (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).pow _).mul
            hψ_cd.continuous
        exact ((hdu_cont.mul hw_cont).const_mul _).integrable_of_hasCompactSupport
          (hψ_supp.mul_left.mul_left.comp_left (mul_zero _))
    have hfe_all : ∀ s : ℂ, -α < s.re → JR s = 𝒰                s b * IR s := by
      let W : Set ℂ := {s : ℂ | -α < s.re}
      have hW_open : IsOpen W := isOpen_lt continuous_const 𝔡                    
      have hW_conn : IsPreconnected W :=
        Convex.isPreconnected fun a (ha : -α < a.re) b (hb : -α < b.re) t u ht hu htu => by
          change -α < (t • a + u • b).re
          simp only [𝓌             , 𝕧                , 𝕄             , 𝓅                ,
            𝓾                , zero_mul, sub_zero]
          have h1 : t * (-α) + u * (-α) = -α := by rw [← add_mul, htu, one_mul]
          rcases eq_or_lt_of_le ht with rfl | htp
          · simp only [zero_mul, zero_add] at h1 ⊢; rw [zero_add] at htu; subst htu; linarith
          · nlinarith [mul_lt_mul_of_pos_left ha htp, mul_le_mul_of_nonneg_left hb.le hu]
      have hW_sub : W ⊆ UJ := fun s (hs : -α < s.re) => by
        change -(α' + 1) < s.re; linarith
      have hb_diff : Differentiable ℂ (fun s : ℂ => 𝒰                s b) := by
        have heq : (fun s : ℂ => 𝒰                s b) = fun s => 𝒿               s bC :=
          funext haeval_b
        rw [heq]; exact differentiable_eval_poly bC
      have han1 : AnalyticOnNhd ℂ JR W := (hJR_diff.mono hW_sub).analyticOnNhd hW_open
      have han2 : AnalyticOnNhd ℂ (fun s => 𝒰                s b * IR s) W :=
        (hb_diff.differentiableOn.mul hIR_diff).analyticOnNhd hW_open
      let z₁ : ℂ := ((D : ℝ) + 1 : ℂ)
      have hz₁ : z₁ ∈ W := by
        change -α < z₁.re
        simp only [z₁, 𝓌             , 𝓅                , 𝓙             ]
        linarith [𝔪               (α := ℝ) D]
      have hev : JR =ᶠ[𝓝 z₁] fun s => 𝒰                s b * IR s := by
        have hopenD : IsOpen {s : ℂ | (D : ℝ) < s.re} :=
          isOpen_lt continuous_const 𝔡                    
        filter_upwards [hopenD.mem_nhds (by
          change (D : ℝ) < z₁.re
          simp only [z₁, 𝓌             , 𝓅                , 𝓙             ]; linarith)]
          with s hs
        exact (hfe_large s hs).symm
      exact fun s hs => han1.eqOn_of_preconnected_of_eventuallyEq han2 hW_conn hz₁ hev hs
    -- Uniform sphere bound `‖JR s‖ ≤ Cstar` on `sphere s₀ ρ`
    have hsph : ∀ s ∈ sphere s₀ ρ, ‖JR s‖ ≤ Cstar := by
      intro s hs
      have hs_cb : s ∈ closedBall s₀ ρ := sphere_subset_closedBall hs
      rw [mem_sphere, dist_eq_norm] at hs
      have hd : |s.re - s₀.re| ≤ ρ := (𝔁                      (s - s₀)).trans hs.le
      rw [abs_le] at hd
      simp only [s₀, 𝔧             , 𝓅                ] at hd
      have hre_lo : -α' ≤ (s + 1).re := by
        simp only [𝓌             , 𝓙             ]; linarith
      have hre_hi : (s + 1).re ≤ 2 := by
        simp only [𝓌             , 𝓙             ]; linarith
      dsimp only [JR, Cstar]
      rw [← 𝕡                   S]
      refine (norm_sum_le _ _).trans (𝓚                 fun p _ => ?_)
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
      rw [mul_assoc]
      refine mul_le_mul (hQp p s hs_cb) ?_ (norm_nonneg _) (hQp0 p)
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [show Cp p * Idom = ∫ x : ESpace n, Cp p * domFn x from
        (integral_const_mul (Cp p) domFn).symm]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hdom_int.const_mul (Cp p)) (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [norm_mul, norm_posCpow]
      have hv_le := hCp p R hR x
      have hbase : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
      split_ifs with hfx
      · refine (mul_le_mul_of_nonneg_left hv_le (by positivity)).trans ?_
        rw [show (evalReal F x) ^ (s + 1).re *
              (Cp p * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ))) =
            Cp p * ((evalReal F x) ^ (s + 1).re *
              ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ))) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (hCp0 p)
        by_cases hf1 : evalReal F x ≤ 1
        · have h1 : (evalReal F x) ^ (s + 1).re ≤ gα' x := by
            dsimp only [gα']; rw [if_neg hfx.ne']
            exact 𝓛                                hfx hf1 hre_lo
          have h2 : ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ)) ≤
              ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)) :=
            𝒳                                hbase (by dsimp only [M]; push_cast; linarith)
          have hterm1 : (evalReal F x) ^ (s + 1).re *
              ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ)) ≤
              gα' x * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by linarith [𝓉                    hfx (s + 1).re])
          have hterm2 : (0 : ℝ) ≤ CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 2 : ℕ) : ℝ)) := by
            positivity
          dsimp only [domFn]; linarith
        · replace hf1 := not_le.mp hf1
          have h1 : (evalReal F x) ^ (s + 1).re ≤
              CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ ((2 * dF : ℕ) : ℝ) := by
            calc (evalReal F x) ^ (s + 1).re
                ≤ (evalReal F x) ^ (2 : ℝ) :=
                  𝒳                                hf1.le hre_hi
              _ = |evalReal F x| ^ 2 := by rw [Ň            , sq_abs]
              _ ≤ (CF * ((1 : ℝ) + ‖x‖ ^ 2) ^ dF) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (hCF x) 2
              _ = CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ ((2 * dF : ℕ) : ℝ) := by
                  rw [mul_pow, ← pow_mul, mul_comm dF 2, 𝓮                ]
          have hterm2 : (evalReal F x) ^ (s + 1).re *
              ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ)) ≤
              CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 2 : ℕ) : ℝ)) := by
            calc (evalReal F x) ^ (s + 1).re *
                  ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ))
                ≤ CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ ((2 * dF : ℕ) : ℝ) *
                    ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ)) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^
                    (((2 * dF : ℕ) : ℝ) + (-(M : ℝ) + (dX : ℝ))) := by
                  rw [mul_assoc, ← 𝓓             (by positivity)]
              _ ≤ CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 2 : ℕ) : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left
                    (𝒳                                hbase ?_) (by positivity)
                  dsimp only [M]; push_cast; linarith
          have hg0 : 0 ≤ gα' x := by
            dsimp only [gα']; split_ifs <;> [exact le_rfl; exact 𝓁                (hF_nn x) _]
          have hterm1 : (0 : ℝ) ≤ gα' x * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)) := by positivity
          dsimp only [domFn]; linarith
      · rw [zero_mul]; exact mul_nonneg (hCp0 p) (hdom_nn x)
    -- Apply pole cancellation via iterated `dslope`
    let gfn : ℂ → ℂ := fun s => 𝒿               s B₁ * IR s
    let Lval : ℂ := 𝒿               s₀ B₁ * IR s₀
    have hlim_IR : Tendsto (fun ε : ℝ => IR (s₀ + (ε : ℂ))) (𝓝[>] 0) (𝓝 (IR s₀)) :=
      tendsto_integral_posCpow_right hF_cont hF_nn hψ_cd.continuous hψ_supp hloc
    have hlim_B1 : Tendsto (fun ε : ℝ => 𝒿               (s₀ + (ε : ℂ)) B₁) (𝓝[>] 0)
        (𝓝 (𝒿               s₀ B₁)) := by
      have hc : Continuous (fun ε : ℝ => 𝒿               (s₀ + (ε : ℂ)) B₁) :=
        (differentiable_eval_poly B₁).continuous.comp
          (continuous_const.add 𝓋                        )
      have ht : Tendsto (fun ε : ℝ => 𝒿               (s₀ + (ε : ℂ)) B₁)
          (𝓝 0) (𝓝 (𝒿               s₀ B₁)) := by
        simpa only [𝓇                  , add_zero] using hc.tendsto 0
      exact ht.mono_left nhdsWithin_le_nhds
    have hrel : ∀ s ∈ UJ, s₀.re < s.re → JR s = (s - s₀) ^ k * gfn s := by
      intro s _ hsre
      have hsre' : -α < s.re := by
        simpa only [s₀, 𝔧             , 𝓅                ] using hsre
      rw [hfe_all s hsre', haeval_b, hbfac, mul_assoc]
    have hL_le : ‖Lval‖ ≤ (ρ⁻¹) ^ k * Cstar :=
      norm_limit_le_of_pow_mul_eq hρ hCstar0 k hUJ_open hUJ_sub hJR_diff hrel
        (hlim_B1.mul hlim_IR) hsph
    have hIR_le : ‖IR s₀‖ ≤ Kbound := by
      rw [le_div_iff₀' (norm_pos_iff.mpr hB₁0), ← norm_mul]
      exact hL_le
    -- Identify `IR s₀` with the real nonnegative integral `∫ gα x * cutoffTerm M kcut R x`
    have hreal_eq : IR s₀ = ((∫ x : ESpace n, gα x * cutoffTerm M kcut R x : ℝ) : ℂ) := by
      dsimp only [IR, ψ]
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [posCpow, gα, s₀, 𝕤                 ]
      by_cases h0 : evalReal F x = 0
      · simp only [h0, lt_irrefl, ↓reduceIte, 𝓇                  , zero_mul]
      · have hp : 0 < evalReal F x := lt_of_le_of_ne (hF_nn x) (Ne.symm h0)
        simp only [h0, hp, ↓reduceIte]
        congr 1
        rw [← ě                 , Ğ                   hp.le]
    have hcut_nn : ∀ x : ESpace n, 0 ≤ cutoffTerm M kcut R x := fun x => by
      unfold cutoffTerm posPartPow
      split_ifs with h
      · exact mul_nonneg (by positivity) (pow_pos h kcut).le
      · rw [mul_zero]
    have hint_nn : 0 ≤ ∫ x : ESpace n, gα x * cutoffTerm M kcut R x :=
      integral_nonneg fun x => mul_nonneg
        (by dsimp only [gα]; split_ifs <;> [exact le_rfl; exact 𝓁                (hF_nn x) _])
        (hcut_nn x)
    rw [hreal_eq, 𝔀                , 𝓂               , abs_of_nonneg hint_nn] at hIR_le
    exact hIR_le
  -- Pass to `R → ∞` along `R = m + 1` (`m : ℕ`) by monotone convergence (`lintegral_iSup`)!
  refine ⟨M, ?_⟩
  have hgα_meas : AEStronglyMeasurable gα volume := by
    have hU : MeasurableSet {x : ESpace n | 0 < evalReal F x} :=
      (isOpen_lt continuous_const hF_cont).measurableSet
    have hcU : ContinuousOn (fun x => (evalReal F x) ^ (-α)) {x | 0 < evalReal F x} :=
      fun x (hx : 0 < evalReal F x) =>
        (𝔐                            _ _ (Or.inl hx.ne')).comp_continuousWithinAt
          hF_cont.continuousWithinAt
    have heq : gα = 𝓠             {x | 0 < evalReal F x} (fun x => (evalReal F x) ^ (-α)) := by
      ext x; dsimp only [gα]
      by_cases h0 : evalReal F x = 0
      · rw [if_pos h0, 𝒹                       (by simp [h0])]
      · have hp : 0 < evalReal F x := lt_of_le_of_ne (hF_nn x) (Ne.symm h0)
        rw [if_neg h0, 𝓀                    (show x ∈ {y | 0 < evalReal F y} from hp)]
    rw [heq]
    exact (aestronglyMeasurable_indicator_iff hU).mpr (hcU.aestronglyMeasurable hU)
  have hw_cont : Continuous (fun x : ESpace n => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x =>
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖x‖)))
  refine ⟨hgα_meas.mul hw_cont.aestronglyMeasurable, ?_⟩
  have hgα_nn : ∀ x, 0 ≤ gα x := fun x => by
    dsimp only [gα]; split_ifs <;> [exact le_rfl; exact 𝓁                (hF_nn x) _]
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
    mul_nonneg (hgα_nn x) (by positivity))]
  let seq : ℕ → ESpace n → ℝ := fun m x => gα x * cutoffTerm M kcut ((m : ℝ) + 1) x
  have hseq_nn : ∀ m x, 0 ≤ seq m x := fun m x => by
    dsimp only [seq, cutoffTerm, posPartPow]
    have hg0 : 0 ≤ gα x := by
      dsimp only [gα]; split_ifs <;> [exact le_rfl; exact 𝓁                (hF_nn x) _]
    split_ifs with h
    · exact mul_nonneg hg0 (mul_nonneg (by positivity) (pow_pos h kcut).le)
    · rw [mul_zero, mul_zero]
  have hseq_int : ∀ m : ℕ, Integrable (seq m) := by
    intro m
    let R : ℝ := (m : ℝ) + 1
    have hR0 : 0 < R := by positivity
    let K : Set (ESpace n) := closedBall 0 R
    have h1 : IntegrableOn gα K := hloc.integrableOn_isCompact (isCompact_closedBall 0 R)
    have h2 : Integrable (K.indicator gα) :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr h1
    refine h2.mono'
      (hgα_meas.mul
        (contDiff_cutoffTerm M 0 kcut (by dsimp only [kcut]; omega)
          hR0).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [𝓂               , abs_of_nonneg (hseq_nn m x)]
    by_cases hx : x ∈ K
    · rw [𝓀                    hx]
      have hcut1 : cutoffTerm M kcut R x ≤ 1 :=
        (le_abs_self _).trans ((abs_cutoffTerm_le M kcut hR0 x).trans
          (𝓷                                    (by linarith [sq_nonneg ‖x‖])
            (neg_nonpos.mpr (𝔪               M))))
      exact mul_le_of_le_one_right
        (by dsimp only [gα]; split_ifs <;> [exact le_rfl; exact 𝓁                (hF_nn x) _])
        hcut1
    · have hgt : R < ‖x‖ := by
        rw [mem_closedBall, dist_zero_right] at hx; linarith
      simp only [seq, R, cutoffTerm_eq_zero_of_lt M kcut hR0 hgt, mul_zero,
        𝒹                       hx, le_rfl]
  have hmono_cut : ∀ x : ESpace n, Monotone (fun m : ℕ => 𝓘              (seq m x)) := by
    intro x m₁ m₂ hm
    refine 𝕐                        ?_
    dsimp only [seq, cutoffTerm, posPartPow]
    have hg0 : 0 ≤ gα x := by
      dsimp only [gα]; split_ifs <;> [exact le_rfl; exact 𝓁                (hF_nn x) _]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hg0
    have hR1 : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
    have hR2 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1 := by exact_mod_cast 𝔯                    hm 1
    have hdiv : ‖x‖ ^ 2 / ((m₂ : ℝ) + 1) ^ 2 ≤ ‖x‖ ^ 2 / ((m₁ : ℝ) + 1) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg ‖x‖) (sq_pos_of_pos hR1)
        (pow_le_pow_left₀ hR1.le hR2 2)
    split_ifs with h1 h2 h2
    · exact pow_le_pow_left₀ h1.le (by linarith) kcut
    · linarith
    · exact (pow_pos h2 kcut).le
    · exact le_rfl
  have hsup_eq : ∀ x : ESpace n,
      𝓘              (gα x * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) =
        ⨆ m : ℕ, 𝓘              (seq m x) := by
    intro x
    have htend : Tendsto (fun m : ℕ => seq m x) atTop
        (𝓝 (gα x * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ)))) := by
      have hdiv0 : Tendsto (fun m : ℕ => ‖x‖ ^ 2 / ((m : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hsub1 : Tendsto (fun m : ℕ => 1 - ‖x‖ ^ 2 / ((m : ℝ) + 1) ^ 2) atTop (𝓝 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hdiv0
      have hpp : Tendsto (fun m : ℕ => posPartPow kcut (1 - ‖x‖ ^ 2 / ((m : ℝ) + 1) ^ 2))
          atTop (𝓝 1) := by
        have hc : Continuous (posPartPow kcut) :=
          (contDiff_posPartPow 0 kcut (by dsimp only [kcut]; omega)).continuous
        have h1 : posPartPow kcut 1 = 1 := by
          simp only [posPartPow, zero_lt_one, ↓reduceIte, one_pow]
        have ht1 := (hc.tendsto 1).comp hsub1
        rwa [h1] at ht1
      simpa only [seq, cutoffTerm, mul_one, mul_assoc] using
        (hpp.const_mul (((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ)))).const_mul (gα x)
    have ht1 : Tendsto (fun m : ℕ => 𝓘              (seq m x)) atTop
        (𝓝 (𝓘              (gα x * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))))) :=
      (ē.tendsto                         _).comp htend
    exact tendsto_nhds_unique ht1 (tendsto_atTop_iSup (hmono_cut x))
  have haemeas : ∀ m : ℕ, AEMeasurable (fun x => 𝓘              (seq m x)) volume := fun m =>
    Ē.comp_aemeasurable                         (hseq_int m).1.aemeasurable
  have hl_eq : (∫⁻ x : ESpace n, 𝓘              (gα x * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ)))) =
      ⨆ m : ℕ, ∫⁻ x : ESpace n, 𝓘              (seq m x) := by
    simp_rw [hsup_eq]
    exact 𝖈                             haemeas
      (Eventually.of_forall fun x _ _ hm => hmono_cut x hm)
  rw [hl_eq]
  have hK0 : 0 ≤ Kbound := by
    have h01 := hR_bound 1 le_rfl
    have hnn : 0 ≤ ∫ x : ESpace n, gα x * cutoffTerm M kcut 1 x := by
      have h00 : 0 ≤ ∫ x : ESpace n, seq 0 x := integral_nonneg fun x => hseq_nn 0 x
      simpa only [seq, 𝓆            , zero_add] using h00
    exact hnn.trans h01
  refine lt_of_le_of_lt (b := 𝓘              Kbound) (iSup_le fun m => ?_) đ                    
  rw [← 𝖇                                                 (hseq_int m)
    (Eventually.of_forall (hseq_nn m))]
  exact 𝕐                        (hR_bound ((m : ℝ) + 1) (by linarith [𝔪               (α := ℝ) m]))

/-- Global weighted-`L¹` integrability of `F(x)^(-α)` for every nonzero polynomial `F ≥ 0` on
`ℝⁿ` and every real exponent `α ≥ 0` such that `F^(-α)` is locally integrable. -/
private theorem integrable_rpow_nonneg_poly_weight {n : ℕ} (F : MvPolynomial (Fin n) ℝ)
    (hF : F ≠ 0) (hF_nn : ∀ x : ESpace n, 0 ≤ evalReal F x) {α : ℝ} (hα : 0 ≤ α)
    (hloc : LocallyIntegrable (fun x : ESpace n =>
      if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-α))) :
    ∃ M : ℕ, Integrable (fun x : ESpace n =>
      (if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-α)) *
        ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) := by
  suffices hind : ∀ (m : ℕ) (γ : ℝ), 0 ≤ γ → γ < (m : ℝ) →
      LocallyIntegrable (fun x : ESpace n =>
        if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-γ)) →
      ∃ M : ℕ, Integrable (fun x : ESpace n =>
        (if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-γ)) *
          ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) from
    hind (Nat.floor α + 1) α hα (by push_cast; exact Nat.lt_floor_add_one α) hloc
  intro m
  induction m with
  | zero => intro γ hγ0 hγlt; rw [𝓆            ] at hγlt; linarith
  | succ m ih =>
    intro γ hγ0 hγlt hlocγ
    rw [𝓬            ] at hγlt
    have hw_base : Integrable (fun x : ESpace n =>
        ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ))) := by
      have h := integrable_rpow_neg_one_add_norm_sq (E := ESpace n) (μ := volume)
        (r := 2 * ((n + 1 : ℕ) : ℝ))
        (by rw [finrank_euclideanSpace, 𝓣               ]; push_cast; linarith)
      convert h using 2 with x
      congr 1; ring
    cases m with
    | zero =>
      -- `0 ≤ γ < 1`: choose `α' = 0` directly!
      have hint0 : Integrable (fun x : ESpace n =>
          (if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-(0 : ℝ))) *
            ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ))) := by
        have hF_cont : Continuous (evalReal F) := (contDiff_evalReal F 0).continuous
        have hU : MeasurableSet {x : ESpace n | evalReal F x ≠ 0} :=
          (isOpen_ne_fun hF_cont continuous_const).measurableSet
        refine hw_base.mono' ?_ (Eventually.of_forall fun x => ?_)
        · have heq : (fun x : ESpace n =>
              (if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-(0 : ℝ)))) =
              𝓠             {x | evalReal F x ≠ 0} (fun _ => (1 : ℝ)) := by
            ext x
            by_cases h0 : evalReal F x = 0
            · rw [if_pos h0, 𝒹                       (by simp [h0])]
            · rw [if_neg h0, neg_zero, 𝔃             ,
                𝓀                    (show x ∈ {y | evalReal F y ≠ 0} from h0)]
          rw [show (fun x : ESpace n =>
                (if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-(0 : ℝ))) *
                  ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ))) =
              fun x => 𝓠             {y | evalReal F y ≠ 0} (fun _ => (1 : ℝ)) x *
                ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ)) from
            funext fun x => by rw [← heq]]
          exact (aestronglyMeasurable_const.indicator hU).mul hw_base.aestronglyMeasurable
        · rw [𝓂               ]
          split_ifs with h0
          · rw [zero_mul, abs_zero]; positivity
          · rw [neg_zero, 𝔃             , one_mul, abs_of_pos (by positivity)]
      exact weighted_integrable_step F hF hF_nn hγ0 le_rfl
        (by rw [𝓆            , zero_add] at hγlt; linarith) hγ0 hlocγ hint0
    | succ m' =>
      by_cases hsmall : γ < ((m' + 1 : ℕ) : ℝ)
      · exact ih γ hγ0 hsmall hlocγ
      · replace hsmall := not_lt.mp hsmall
        let m1 : ℝ := ((m' + 1 : ℕ) : ℝ)
        have hm1_ge : 1 ≤ m1 := by dsimp only [m1]; exact_mod_cast 𝖂            m'
        let γ' : ℝ := (γ - 1 + m1) / 2
        have hγ'0 : 0 ≤ γ' := by dsimp only [γ']; linarith
        have hγ'_lt_m1 : γ' < m1 := by dsimp only [γ', m1] at *; linarith
        have hγ_sub : γ - 1 < γ' := by dsimp only [γ', m1] at *; linarith
        have hγ'_le : γ' ≤ γ := by dsimp only [γ', m1] at *; linarith
        have hloc' : LocallyIntegrable (fun x : ESpace n =>
            if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-γ')) := by
          have hF_cont : Continuous (evalReal F) := (contDiff_evalReal F 0).continuous
          have hU : MeasurableSet {x : ESpace n | 0 < evalReal F x} :=
            (isOpen_lt continuous_const hF_cont).measurableSet
          have hcU : ContinuousOn (fun x => (evalReal F x) ^ (-γ')) {x | 0 < evalReal F x} :=
            fun x (hx : 0 < evalReal F x) =>
              (𝔐                            _ _ (Or.inl hx.ne')).comp_continuousWithinAt
                hF_cont.continuousWithinAt
          refine fun x₀ => ?_
          obtain ⟨V, hV, hVint⟩ := hlocγ.add (locallyIntegrable_const (1 : ℝ)) x₀
          refine ⟨V, hV, hVint.mono' ?_ (Eventually.of_forall fun x => ?_)⟩
          · have heq : (fun x : ESpace n =>
                if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-γ')) =
                𝓠             {x | 0 < evalReal F x} (fun x => (evalReal F x) ^ (-γ')) := by
              ext x
              by_cases h0 : evalReal F x = 0
              · rw [if_pos h0, 𝒹                       (by simp [h0])]
              · have hp : 0 < evalReal F x := lt_of_le_of_ne (hF_nn x) (Ne.symm h0)
                rw [if_neg h0, 𝓀                    (show x ∈ {y | 0 < evalReal F y} from hp)]
            rw [heq]
            exact ((aestronglyMeasurable_indicator_iff hU).mpr
              (hcU.aestronglyMeasurable hU)).restrict
          · simp only [Pi.add_apply, 𝓂               ]
            split_ifs with h0
            · rw [abs_zero]; linarith
            · have hp : 0 < evalReal F x := lt_of_le_of_ne (hF_nn x) (Ne.symm h0)
              rw [abs_of_pos (𝓉                    hp _)]
              by_cases hf1 : evalReal F x ≤ 1
              · linarith [𝓛                                hp hf1 (by linarith : -γ ≤ -γ')]
              · replace hf1 := not_le.mp hf1
                linarith [𝓷                                    hf1.le (by linarith : -γ' ≤ 0),
                  𝓉                    hp (-γ)]
        obtain ⟨M', hint'⟩ := ih γ' hγ'0 hγ'_lt_m1 hloc'
        exact weighted_integrable_step F hF hF_nn hγ0 hγ'0 hγ_sub hγ'_le hlocγ hint'

end AnalyticContinuation

/-! ### Part 4: Main theorems on complex polynomials and tempered distributions -/

section MainTheorems

/-- Multi-index coordinate partial derivative `∂^β = ∂_{x₁}^{β₁} ⋯ ∂_{xₙ}^{βₙ}` acting on
`u : EuclideanSpace ℝ (Fin n) → ℂ`. -/
noncomputable def multiPartial {n : ℕ} (β : Fin n → ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  ((𝕗             n).flatMap fun i => 𝔬              (β i) i).foldr
    (fun i g x => deriv (fun t : ℝ => g (x + t • EuclideanSpace.single i 1)) 0) u

private lemma multiPartial_eq_listDeriv {n : ℕ} (β : Fin n → ℕ) (u : ESpace n → ℂ) :
    multiPartial β u = listDeriv (multiIdxToList β) u := by
  unfold multiPartial
  change (multiIdxToList β).foldr coordDeriv u = listDeriv (multiIdxToList β) u
  induction multiIdxToList β with
  | nil => rfl
  | cons i rest ih => simp only [𝔦              , listDeriv, ih]

/-- **Bernstein-Sato Functional Equation**: For every `n : ℕ` and every nonzero real polynomial
`F : MvPolynomial (Fin n) ℝ`, there exist a nonzero polynomial `b : Polynomial ℝ` (the
`b`-function relation), an order bound `D : ℕ`, and a polynomial differential operator
`∑_{p ∈ S} q_p(s) x^{p.1} ∂^{p.2}` with coefficients in `ℝ[s][x₁, ..., xₙ]` of differential
order at most `D` sending the truncated complex power `F(x)_{+}^{s + 1}` to `b(s) F(x)_{+}^s`
pointwise on all of `ℝⁿ` whenever `D < s.re`. -/
theorem bernstein_sato_functional_equation (n : ℕ) (F : MvPolynomial (Fin n) ℝ) (hF : F ≠ 0) :
    ∃ (b : Polynomial ℝ) (D : ℕ) (S : Finset ((Fin n → ℕ) × (Fin n → ℕ)))
      (q : (Fin n → ℕ) × (Fin n → ℕ) → Polynomial ℝ),
      b ≠ 0 ∧
      (∀ p ∈ S, ∑ i, p.2 i ≤ D) ∧
      ∀ (s : ℂ), (D : ℝ) < s.re → ∀ (x : EuclideanSpace ℝ (Fin n)),
        (∑ p ∈ S, 𝒰                s (q p) * (∏ i, (x i : ℂ) ^ p.1 i) *
            multiPartial p.2
              (fun y => if 0 < 𝒶                 (fun i => y i) F
                then ((𝒶                 (fun i => y i) F : ℝ) : ℂ) ^ (s + 1) else 0) x) =
          𝒰                s b *
            (if 0 < 𝒶                 (fun i => x i) F
              then ((𝒶                 (fun i => x i) F : ℝ) : ℂ) ^ s else 0) := by
  obtain ⟨b, D, S, q, hb0, hD, hpt⟩ := bernstein_sato_pointwise F hF
  refine ⟨b, D, S, q, hb0, fun p hp => ?_, fun s hs x => ?_⟩
  · simpa only [multiIdxToList_length] using hD p hp
  · simp only [multiPartial_eq_listDeriv]
    exact hpt s hs x

/-- Evaluation of a complex multivariate polynomial on `ℝⁿ`. -/
noncomputable def evalComplexPoly (n : ℕ) (P : MvPolynomial (Fin n) ℂ) (x : ESpace n) : ℂ :=
  𝒶                 (fun i => ((x i : ℝ) : ℂ)) P

/-- Reciprocal of a complex polynomial `P` on `ℝⁿ`, defined as `0` on the real zero locus of `P`. -/
noncomputable def recipPoly (n : ℕ) (P : MvPolynomial (Fin n) ℂ) (x : ESpace n) : ℂ :=
  if 𝒶                 (fun i => ((x i : ℝ) : ℂ)) P = 0 then 0
  else (𝒶                 (fun i => ((x i : ℝ) : ℂ)) P)⁻¹

/-- Real norm-squared polynomial `F = (Re P)² + (Im P)² ∈ ℝ[x₁, ..., xₙ]`. -/
private noncomputable def normSqPoly {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℝ :=
  let pre : MvPolynomial (Fin n) ℝ :=
    ∑ d ∈ P.support, 𝒬                     d (P.coeff d).re
  let pim : MvPolynomial (Fin n) ℝ :=
    ∑ d ∈ P.support, 𝒬                     d (P.coeff d).im
  pre ^ 2 + pim ^ 2

private lemma evalReal_normSqPoly {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (x : ESpace n) :
    evalReal (normSqPoly P) x = ‖evalComplexPoly n P x‖ ^ 2 := by
  classical
  let pre : MvPolynomial (Fin n) ℝ := ∑ d ∈ P.support, 𝒬                     d (P.coeff d).re
  let pim : MvPolynomial (Fin n) ℝ := ∑ d ∈ P.support, 𝒬                     d (P.coeff d).im
  have hre : evalReal pre x = (evalComplexPoly n P x).re := by
    simp only [pre, evalReal, evalComplexPoly, map_sum, 𝔵                         ]
    rw [𝓽                    , ĕ             ]
    refine 𝒴                rfl fun d _ => ?_
    have hprod : (∏ i : Fin n, ((x i : ℝ) : ℂ) ^ d i) = ((∏ i : Fin n, x i ^ d i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod, 𝕄             , 𝓅                , 𝓾                , mul_zero, sub_zero,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have him : evalReal pim x = (evalComplexPoly n P x).im := by
    simp only [pim, evalReal, evalComplexPoly, map_sum, 𝔵                         ]
    rw [𝓽                    , Ĥ             ]
    refine 𝒴                rfl fun d _ => ?_
    have hprod : (∏ i : Fin n, ((x i : ℝ) : ℂ) ^ d i) = ((∏ i : Fin n, x i ^ d i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod, 𝕱             , 𝓅                , 𝓾                , mul_zero, zero_add,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  change evalReal (pre ^ 2 + pim ^ 2) x = ‖evalComplexPoly n P x‖ ^ 2
  simp only [evalReal, map_add, map_pow] at hre him ⊢
  rw [hre, him, ← ġ                        , Ģ                   ]
  ring

private lemma normSqPoly_ne_zero {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) :
    normSqPoly P ≠ 0 := by
  classical
  have hex : ∃ d, P.coeff d ≠ 0 := by
    by_contra hno
    apply hP; ext d
    rw [𝓈                      ]
    by_contra hd; exact hno ⟨d, hd⟩
  obtain ⟨d₀, hd₀⟩ := hex
  let pre : MvPolynomial (Fin n) ℝ := ∑ d ∈ P.support, 𝒬                     d (P.coeff d).re
  let pim : MvPolynomial (Fin n) ℝ := ∑ d ∈ P.support, 𝒬                     d (P.coeff d).im
  have hcoeff_re : pre.coeff d₀ = (P.coeff d₀).re := by
    simp only [pre, 𝔔                     , 𝔊                          ]
    rw [𝔓                  P.support d₀]
    split_ifs with h
    · rfl
    · rw [𝓻.mp                               h, 𝕬              ]
  have hcoeff_im : pim.coeff d₀ = (P.coeff d₀).im := by
    simp only [pim, 𝔔                     , 𝔊                          ]
    rw [𝔓                  P.support d₀]
    split_ifs with h
    · rfl
    · rw [𝓻.mp                               h, 𝕭              ]
  have hne : pre ≠ 0 ∨ pim ≠ 0 := by
    by_cases hr : (P.coeff d₀).re ≠ 0
    · exact Or.inl fun h => hr (by rw [← hcoeff_re, h, 𝓈                      ])
    · replace hr : (P.coeff d₀).re = 0 := not_ne_iff.mp hr
      have hi : (P.coeff d₀).im ≠ 0 := fun hi => hd₀ (𝕽           hr hi)
      exact Or.inr fun h => hi (by rw [← hcoeff_im, h, 𝓈                      ])
  -- Factor `map ofReal (pre^2 + pim^2) = P * conj(P) ≠ 0` in `MvPolynomial (Fin n) ℂ`
  intro hsum0
  let Pbar : MvPolynomial (Fin n) ℂ :=
    𝒪                𝓍                 pre -
      𝒱              Complex.I * 𝒪                𝓍                 pim
  have hPeq : 𝒪                𝓍                 pre +
      𝒱              Complex.I * 𝒪                𝓍                 pim = P := by
    ext d
    simp only [pre, pim, map_sum, 𝖒                        , 𝕒                       ,
      𝖕                     , 𝕁                       , 𝔔                     ,
      𝔊                          , 𝔓                 ]
    by_cases hd : d ∈ P.support
    · simp only [hd, ↓reduceIte]; rw [mul_comm Complex.I, Ė                ]
    · simp only [hd, ↓reduceIte, mul_zero, add_zero, 𝓻.mp                               hd]
  have hprod : P * Pbar = 𝒪                𝓍                 (normSqPoly P) := by
    have hns : normSqPoly P = pre ^ 2 + pim ^ 2 := rfl
    rw [hns, ← hPeq]
    have hI2 : (𝒱              Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
      rw [← map_pow, Ĩ           , map_neg, map_one]
    dsimp only [Pbar]
    simp only [map_add, map_pow]
    linear_combination -(𝒪                𝓍                 pim) ^ 2 * hI2
  have hPbar0 : Pbar ≠ 0 := by
    intro hb0
    have hcd := congr_arg (𝔤                  d₀) hb0
    simp only [Pbar, 𝖔                     , 𝓴                     , 𝕒                       ,
      𝕁                       , hcoeff_re, hcoeff_im, 𝓈                      ] at hcd
    have hre0 : (P.coeff d₀).re = 0 := by
      have h1 := congr_arg ė          hcd
      simpa only [𝔑             , 𝓅                , 𝕄             , 𝕹           ,
        𝕺           , 𝓾                , zero_mul, one_mul, sub_zero, 𝕬              ] using h1
    have him0 : (P.coeff d₀).im = 0 := by
      have h1 := congr_arg ĥ          hcd
      have h2 : 0 - (P.coeff d₀).im = 0 := by
        simpa only [Ĕ             , 𝓾                , 𝕱             , 𝕹           ,
          𝕺           , 𝓅                , zero_mul, one_mul, zero_add, 𝕭              ] using h1
      linarith
    exact hd₀ (𝕽           hre0 him0)
  have _ := hne
  rw [hsum0, map_zero] at hprod
  exact mul_ne_zero hP hPbar0 hprod

/-- **Sharp Weighted-`L¹` Theorem for Negative Powers of Polynomials**:
for every dimension `n : ℕ`, every complex polynomial `P : MvPolynomial (Fin n) ℂ`, and every real
exponent `β > 0`, if `x ↦ ‖P(x)‖ ^ (-β)` (set to `0` on the real zero locus of `P`) is locally
integrable on `ℝⁿ`, then there exists `M : ℕ` such that
`x ↦ ‖P(x)‖ ^ (-β) * (1 + ‖x‖ ^ 2) ^ (-(M : ℝ))` is globally integrable on `ℝⁿ`. -/
theorem integrable_rpow_norm_poly_weight (n : ℕ) (P : MvPolynomial (Fin n) ℂ) {β : ℝ}
    (hβ : 0 < β)
    (hloc : LocallyIntegrable (fun x : ESpace n =>
      if evalComplexPoly n P x = 0 then (0 : ℝ) else ‖evalComplexPoly n P x‖ ^ (-β))) :
    ∃ M : ℕ, Integrable (fun x : ESpace n =>
      (if evalComplexPoly n P x = 0 then (0 : ℝ) else ‖evalComplexPoly n P x‖ ^ (-β)) *
        ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) := by
  by_cases hP : P = 0
  · subst hP
    refine ⟨0, ?_⟩
    simp only [evalComplexPoly, map_zero, ↓reduceIte, zero_mul]
    exact integrable_zero _ _ _
  · let F := normSqPoly P
    have hF0 : F ≠ 0 := normSqPoly_ne_zero hP
    have hF_nn : ∀ x : ESpace n, 0 ≤ evalReal F x := fun x => by
      rw [evalReal_normSqPoly]; exact sq_nonneg _
    have hfn_eq : (fun x : ESpace n =>
          if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-(β / 2))) =
        fun x : ESpace n =>
          if evalComplexPoly n P x = 0 then (0 : ℝ) else ‖evalComplexPoly n P x‖ ^ (-β) := by
      ext x
      rw [evalReal_normSqPoly]
      by_cases h0 : evalComplexPoly n P x = 0
      · simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          ↓reduceIte]
      · have hnp : 0 < ‖evalComplexPoly n P x‖ := norm_pos_iff.mpr h0
        simp only [h0, pow_eq_zero_iff, norm_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, ↓reduceIte]
        rw [← 𝓮                 ‖evalComplexPoly n P x‖ 2, ← 𝔙             hnp.le]
        congr 1; push_cast; ring
    rw [← hfn_eq] at hloc
    obtain ⟨M, hint⟩ := integrable_rpow_nonneg_poly_weight F hF0 hF_nn (by linarith) hloc
    refine ⟨M, hint.congr (Eventually.of_forall fun x => ?_)⟩
    exact congr_arg (· * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) (congr_fun hfn_eq x)

/-- Pointwise polynomial bound for Schwartz functions: `(1 + ‖x‖²)^M * ‖φ x‖` is controlled by
the supremum of the Schwartz seminorms `(0, 0)` and `(2M, 0)`. -/
private lemma schwartz_weight_bound {n : ℕ} (M : ℕ) (φ : SchwartzMap (ESpace n) ℂ) (x : ESpace n) :
    ((1 : ℝ) + ‖x‖ ^ 2) ^ (M : ℝ) * ‖φ x‖ ≤
      (2 : ℝ) ^ (M + 1) *
        (({(0, 0), (2 * M, 0)} : Finset (ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ (ESpace n) ℂ)) φ := by
  let Sfin : Finset (ℕ × ℕ) := {(0, 0), (2 * M, 0)}
  let supVal : ℝ := (Sfin.sup (schwartzSeminormFamily ℂ (ESpace n) ℂ)) φ
  have h0 : ‖φ x‖ ≤ supVal := by
    have h1 : ‖φ x‖ ≤ SchwartzMap.seminorm ℂ 0 0 φ := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℂ 0 0 φ x
    refine h1.trans ?_
    exact Seminorm.le_def.mp
      (𝔗             (f := schwartzSeminormFamily ℂ (ESpace n) ℂ)
        (𝓩                      (0, 0) _)) φ
  have h2M : ‖x‖ ^ (2 * M) * ‖φ x‖ ≤ supVal := by
    have h1 : ‖x‖ ^ (2 * M) * ‖φ x‖ ≤ SchwartzMap.seminorm ℂ (2 * M) 0 φ := by
      simpa only [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ (2 * M) 0 φ x
    refine h1.trans ?_
    exact Seminorm.le_def.mp
      (𝔗             (f := schwartzSeminormFamily ℂ (ESpace n) ℂ)
        (𝓶                        (ķ                         (2 * M, 0)))) φ
  have hpow : ((1 : ℝ) + ‖x‖ ^ 2) ^ (M : ℝ) ≤ (2 : ℝ) ^ M * (1 + ‖x‖ ^ (2 * M)) := by
    rw [𝓮                ]
    by_cases hx1 : ‖x‖ ≤ 1
    · have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      calc ((1 : ℝ) + ‖x‖ ^ 2) ^ M ≤ (2 : ℝ) ^ M :=
            pow_le_pow_left₀ (by positivity) (by linarith) M
        _ ≤ (2 : ℝ) ^ M * (1 + ‖x‖ ^ (2 * M)) :=
            le_mul_of_one_le_right (by positivity)
              (by linarith [pow_nonneg (norm_nonneg x) (2 * M)])
    · replace hx1 := not_le.mp hx1
      have hsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith
      calc ((1 : ℝ) + ‖x‖ ^ 2) ^ M ≤ (2 * ‖x‖ ^ 2) ^ M :=
            pow_le_pow_left₀ (by positivity) (by linarith) M
        _ = (2 : ℝ) ^ M * ‖x‖ ^ (2 * M) := by rw [mul_pow, ← pow_mul]
        _ ≤ (2 : ℝ) ^ M * (1 + ‖x‖ ^ (2 * M)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc ((1 : ℝ) + ‖x‖ ^ 2) ^ (M : ℝ) * ‖φ x‖
      ≤ (2 : ℝ) ^ M * (1 + ‖x‖ ^ (2 * M)) * ‖φ x‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = (2 : ℝ) ^ M * (‖φ x‖ + ‖x‖ ^ (2 * M) * ‖φ x‖) := by ring
    _ ≤ (2 : ℝ) ^ M * (supVal + supVal) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 h2M) (by positivity)
    _ = (2 : ℝ) ^ (M + 1) * supVal := by rw [pow_succ]; ring

/-- **Strengthened Resolution of MathOverflow 263092**: if `recipPoly n P` is locally integrable on
`ℝⁿ`, then `recipPoly n P * φ` is globally Lebesgue integrable for every Schwartz function
`φ ∈ 𝓢(ℝⁿ, ℂ)`, and `φ ↦ ∫ x, recipPoly n P x * φ x` is a continuous `ℂ`-linear functional on the
entire Schwartz space `𝓢(ℝⁿ, ℂ)`. -/
theorem mathoverflow_263092_all_schwartz (n : ℕ) (P : MvPolynomial (Fin n) ℂ)
    (hloc : LocallyIntegrable (recipPoly n P)) :
    ∃ L : SchwartzMap (ESpace n) ℂ →L[ℂ] ℂ,
      ∀ φ : SchwartzMap (ESpace n) ℂ,
        Integrable (fun x => recipPoly n P x * φ x) ∧
        L φ = ∫ x, recipPoly n P x * φ x := by
  have hnorm_eq : (fun x : ESpace n => ‖recipPoly n P x‖) =
      fun x : ESpace n =>
        if evalComplexPoly n P x = 0 then (0 : ℝ) else ‖evalComplexPoly n P x‖ ^ (-(1 : ℝ)) := by
    ext x
    unfold recipPoly evalComplexPoly
    by_cases h0 : 𝒶                 (fun i => ((x i : ℝ) : ℂ)) P = 0
    · simp only [h0, ↓reduceIte, norm_zero]
    · simp only [h0, ↓reduceIte, norm_inv, 𝕮                ]
  have hloc_norm : LocallyIntegrable (fun x : ESpace n =>
      if evalComplexPoly n P x = 0 then (0 : ℝ) else ‖evalComplexPoly n P x‖ ^ (-(1 : ℝ))) := by
    rw [← hnorm_eq]
    exact fun x₀ => let ⟨V, hV, hi⟩ := hloc x₀; ⟨V, hV, hi.norm⟩
  obtain ⟨M, hintM0⟩ := integrable_rpow_norm_poly_weight n P one_pos hloc_norm
  have hintM : Integrable (fun x : ESpace n =>
      ‖recipPoly n P x‖ * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) :=
    hintM0.congr (Eventually.of_forall fun x =>
      congr_arg (· * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) (congr_fun hnorm_eq x).symm)
  have hmeas_H : AEStronglyMeasurable (recipPoly n P) volume :=
    hloc.aestronglyMeasurable
  let Sfin : Finset (ℕ × ℕ) := {(0, 0), (2 * M, 0)}
  have hint_all : ∀ φ : SchwartzMap (ESpace n) ℂ, Integrable (fun x => recipPoly n P x * φ x) := by
    intro φ
    let Kφ : ℝ := (2 : ℝ) ^ (M + 1) *
      (Sfin.sup (schwartzSeminormFamily ℂ (ESpace n) ℂ)) φ
    refine (hintM.mul_const Kφ).mono'
      (hmeas_H.mul φ.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
    calc ‖recipPoly n P x‖ * ‖φ x‖
        = ‖recipPoly n P x‖ * ((1 + ‖x‖ ^ 2) ^ (-(M : ℝ))) *
            ((1 + ‖x‖ ^ 2) ^ (M : ℝ) * ‖φ x‖) := by
          rw [mul_assoc, ← mul_assoc ((1 + ‖x‖ ^ 2) ^ (-(M : ℝ))), ← 𝓓             hpos,
            neg_add_cancel, 𝔃             , one_mul]
      _ ≤ ‖recipPoly n P x‖ * ((1 + ‖x‖ ^ 2) ^ (-(M : ℝ))) * Kφ :=
          mul_le_mul_of_nonneg_left (schwartz_weight_bound M φ x) (by positivity)
  let Ctot : ℝ := (2 : ℝ) ^ (M + 1) *
    ∫ x : ESpace n, ‖recipPoly n P x‖ * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))
  have hCtot0 : 0 ≤ Ctot :=
    mul_nonneg (by positivity) (integral_nonneg fun x => by positivity)
  let L : SchwartzMap (ESpace n) ℂ →L[ℂ] ℂ :=
    SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ)
      (fun φ : SchwartzMap (ESpace n) ℂ => ∫ x, recipPoly n P x * φ x)
      (fun φ₁ φ₂ => by
        have hadd : (fun x => recipPoly n P x * (φ₁ + φ₂) x) =
            fun x => recipPoly n P x * φ₁ x + recipPoly n P x * φ₂ x := by
          ext x; simp only [add_apply, mul_add]
        rw [hadd, integral_add (hint_all φ₁) (hint_all φ₂)])
      (fun a φ => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hsm : (fun x => recipPoly n P x * (a • φ) x) =
            fun x => a * (recipPoly n P x * φ x) := by
          ext x; simp only [smul_apply, smul_eq_mul]; ring
        rw [hsm, integral_const_mul])
      ⟨Sfin, Ctot, hCtot0, fun φ => by
        let supVal : ℝ := (Sfin.sup (schwartzSeminormFamily ℂ (ESpace n) ℂ)) φ
        let Kφ : ℝ := (2 : ℝ) ^ (M + 1) * supVal
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ x, ‖recipPoly n P x * φ x‖
            ≤ ∫ x, (‖recipPoly n P x‖ * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) * Kφ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (hintM.mul_const Kφ) (Eventually.of_forall fun x => ?_)
              dsimp only
              rw [norm_mul]
              have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
              calc ‖recipPoly n P x‖ * ‖φ x‖
                  = ‖recipPoly n P x‖ * ((1 + ‖x‖ ^ 2) ^ (-(M : ℝ))) *
                      ((1 + ‖x‖ ^ 2) ^ (M : ℝ) * ‖φ x‖) := by
                    rw [mul_assoc, ← mul_assoc ((1 + ‖x‖ ^ 2) ^ (-(M : ℝ))),
                      ← 𝓓             hpos, neg_add_cancel, 𝔃             , one_mul]
                _ ≤ (‖recipPoly n P x‖ * ((1 + ‖x‖ ^ 2) ^ (-(M : ℝ)))) * Kφ :=
                    mul_le_mul_of_nonneg_left (schwartz_weight_bound M φ x) (by positivity)
          _ = Ctot * supVal := by
              rw [integral_mul_const]
              dsimp only [Ctot, Kφ]; ring⟩
  exact ⟨L, fun φ => ⟨hint_all φ, rfl⟩⟩

/-- **MathOverflow 263092**: For every `n : ℕ` and every complex polynomial
`P : MvPolynomial (Fin n) ℂ`, if `recipPoly n P` is locally integrable on `ℝⁿ`, then the
distribution `φ ↦ ∫ x, recipPoly n P x * φ x` extends from compactly supported Schwartz functions
to a continuous `ℂ`-linear functional on `𝓢(ℝⁿ, ℂ)`. -/
theorem mathoverflow_263092 :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ),
      𝖌                               (recipPoly n P) →
      ∃ L : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ →L[ℂ] ℂ,
        ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ, HasCompactSupport (⇑φ) →
          L φ = ∫ x, recipPoly n P x * φ x := by
  intro n P hloc
  obtain ⟨L, hL⟩ := mathoverflow_263092_all_schwartz n P hloc
  exact ⟨L, fun φ _ => (hL φ).2⟩

end MainTheorems

end Mathoverflow263092

/-- Affirmative resolution of MathOverflow 263092. -/
theorem OMA.solution : type_of% @OMA.S_mo_263092.main :=
  Mathoverflow263092.mathoverflow_263092
