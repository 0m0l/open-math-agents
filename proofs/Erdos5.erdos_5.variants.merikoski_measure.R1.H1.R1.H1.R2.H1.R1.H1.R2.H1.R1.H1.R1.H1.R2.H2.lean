import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2
import Mathlib

-- The partial-summation continuation of Dirichlet L-functions below is reused from
-- the merged proof proofs/Erdos997.erdos_997.variants.irrational.lean (@Kay0k1),
-- adapted from OpenAI OAI.NumberTheory.PrimeGaps under Apache 2.0.

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF, mem_range → mem_rangeF, mem_erase → mem_eraseF, mem_image → mem_imageF, card_le_card → card_le_cardF, mem_Ico → mem_IcoF, mem_insert → mem_insertF, disjoint_left → disjoint_leftF, Ico → IcoF, mem_union → mem_unionF, mem_insert_self → mem_insert_selfF, nonempty_iff_ne_empty → nonempty_iff_ne_emptyF, mem_product → mem_productF, mem_insert_of_mem → mem_insert_of_memF, mem_singleton → mem_singletonF, Icc → IccF, Ioc → IocF, range → rangeF, univ → univF, mem_Icc → memIccF, mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR, log_nonneg → log_nonnegR, log_pos → log_posR, log_pow → log_powR, log → realLog, sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt, zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN, pos_of_ne_zero → pos_of_ne_zeroN, zero_le → zero_leN, le_of_dvd → le_of_dvdN, add_le_add_right → add_le_add_rightN, div_le_self → div_le_selfN, le_succ → le_succN, mul_pos → mul_posN, cast_sub → cast_subN, mod_lt → mod_ltN, div_mul_cancel → div_mul_cancelN, one_le_iff_ne_zero → one_le_iff_ne_zeroN, sub_le → sub_leN, le_div_iff_mul_le → le_div_iff_mul_leN, add_sub_cancel → add_sub_cancelN, div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT, sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulLeft_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulRight_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le
abbrev DCh (q : ℕ) := DirichletCharacter ℂ q
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped ComplexConjugate
open Complex Filter Topology Set MeasureTheory Asymptotics
noncomputable def discrTail (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ :=
 ∫ t in Ioi u, A t*(t:ℂ)^(-(s+1))
lemma discrTail_integrable {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   IntegrableOn (fun t => A t*(t:ℂ)^(-(s+1))) (Ioi u):= by
 have hp:(-(s+1)).re < -1:= by simp only [neg_re,add_re,one_re]; linarith
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul, norm_eq_absR, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
 exact mulRight_le (hbound t ht) (norm_nonneg _)
lemma discrTail_norm_le {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0 ≤ D)
   (_hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖discrTail A u s‖ ≤ D*u^(-s.re)/s.re:= by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu).const_mul D
 calc
   _ ≤ ∫ t in Ioi u, D*t^(-s.re-1):= by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
     simp only [neg_re,add_re,one_re,neg_add_rev]
     have he:-1+-s.re = -s.re-1:= by ring
     rw [he]
     exact mulRight_le (hbound t ht) (rpow_nonneg (hu.trans ht).le _)
   _ = _:= by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu]
     ring_nf
lemma discrTail_eq_mellin {A:ℝ → ℂ} {u:ℝ} (hu:0 ≤ u) (s:ℂ) :
   discrTail A u s = mellin ((Ioi u).indicator A) (-s):= by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u ∩ Ioi 0 = Ioi u:= Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
 rw [he]
 unfold discrTail
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma discrTail_diffAt {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (discrTail A u) s:= by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:= hA.indicator measurableSet_Ioi
 have hb:∀ t, ‖B t‖ ≤ D:= by
   intro t
   by_cases ht:u < t
   · simpa [B,ht] using hbound t ht
   · simpa [B,ht] using hD
 have hloc:LocallyIntegrableOn B (Ioi 0) :=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have htop:B =O[atTop] (fun t:ℝ => t^(-(0:ℝ))):= by
   refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
   intro t
   simpa using hb t
 have hbot:B =O[𝓝[>] 0] (fun t:ℝ => t^(-(-s.re-1))):= by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:= mellin_differentiableAt_of_isBigO_rpow hloc htop
   (by simpa using hs:(-s).re < 0) hbot (by simp:-s.re-1 < (-s).re)
 have he:discrTail A u = fun z => mellin B (-z):= funext (discrTail_eq_mellin hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma periodic_sum_norm_le {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
   (hp:∀ n, f (q+n) = f n) (hz:∑ n ∈ range q, f n = 0)
   (hb:∀ n, ‖f n‖ ≤ 1) (N:ℕ):‖∑ n ∈ range N, f n‖ ≤ q:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N < q
   · calc
       _ ≤ ∑ n ∈ range N, ‖f n‖:= norm_sum_le _ _
       _ ≤ ∑ _n ∈ range N, (1:ℝ):= sum_le_sum (fun n _ => hb n)
       _ = N:= by simp
       _ ≤ q:= by exact_mod_cast hN.le
   · have he:q+(N-q) = N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he, sum_range_add, hz, zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1):∑ n ∈ range q, χ (n:ZMod q) = 0:= by
 rw [←Fin.sum_univ_eq_sum_range]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero => exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:= he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   change (∑ i:Fin (q+1), χ i) = 0 at hz
   calc
     _ = ∑ i:Fin (q+1), χ (i:Fin (q+1)):= by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _ = 0:= hz
lemma char_sum_Icc_norm_le {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) (N:ℕ):‖∑ n ∈ Icc 1 N, χ (n:ZMod q)‖ ≤ q+1:= by
 have hr:= periodic_sum_norm_le (NeZero.pos q)
   (f:= fun n => χ (n:ZMod q)) (by intro n; simp)
   (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
 have he:∑ n ∈ range (N+1), χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q):= by
   rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp
 rw [he] at hr
 calc
   _ = ‖(χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q))-χ 0‖:= by congr 1; ring
   _ ≤ ‖χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q)‖+‖χ 0‖:= norm_sub_le _ _
   _ ≤ q+1:= add_le_add hr (χ.norm_le_one _)
noncomputable def discr (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ :=
 (∑ n ∈ Icc 1 ⌊t⌋₊, f n)-c*t
lemma measurable_seriesDiscr (f:ℕ → ℂ) (c:ℂ) :
   Measurable (discr f c):= by
 exact ((measurable_of_countable (fun N:ℕ => ∑ n ∈ Icc 1 N, f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
noncomputable def regSeries (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ :=
 c+s*discrTail (discr f c) 1 s
lemma regularSeries_diffAt {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (regSeries f c) s:= by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (discrTail_diffAt zero_lt_one hD (measurable_seriesDiscr f c) hb hs))
lemma regularSeries_eq_LSeries_sub {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n, ‖f n‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D) {s:ℂ} (hs:1 < s.re) :
   regSeries f c s = LSeries f s-c/(s-1):= by
 have hO:(fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)):= by
   refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
   simp only [rpow_one, one_mul, norm_eq_absR]
   rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
   calc
     _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ):= sum_le_sum (fun n _ => hf n)
     _ ≤ |(n:ℝ)|:= by simp
 rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
 have hiA:= discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb
   (zero_lt_one.trans hs)
 have hi:= integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1 < t) :
     (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) =
     discr f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):= by
   have ht0:(t:ℂ) ≠ 0:= by exact_mod_cast (zero_lt_one.trans ht).ne'
   have ht1:(t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):= by
     nth_rw 1 [←Complex.cpow_one (t:ℂ)]
     rw [←Complex.cpow_add _ _ ht0]
     congr 1
     ring
   dsimp [discr]
   rw [sub_mul, mul_assoc c, ht1]
   ring
 have hs0:s-1 ≠ 0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hv:∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1):= by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one, one_cpow]
   have he:-s+1 = -(s-1):= by ring
   rw [he, neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add hiA (hi.const_mul c), integral_const_mul, hv]
 dsimp [regSeries,discrTail]
 field_simp [hs0]
 ring
noncomputable def posCoeffs (f:ℕ → ℂ) (n:ℕ):ℂ:= if n = 0 then 0 else f n
lemma positiveCoeffs_zero (f:ℕ → ℂ):posCoeffs f 0 = 0:= by simp [posCoeffs]
lemma positiveCoeffs_norm_le {f:ℕ → ℂ} (hf:∀ n, ‖f n‖ ≤ 1) (n:ℕ) :
   ‖posCoeffs f n‖ ≤ 1:= by
 by_cases hn:n=0 <;> simp [posCoeffs,hn,hf]
lemma sum_positiveCoeffs (f:ℕ → ℂ) (N:ℕ) :
   ∑ n ∈ Icc 1 N, posCoeffs f n = ∑ n ∈ Icc 1 N, f n:= by
 apply sum_congr rfl
 intro n hn
 simp [posCoeffs,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma LSeries_positiveCoeffs (f:ℕ → ℂ) (s:ℂ) :
   LSeries (posCoeffs f) s = LSeries f s:= by
 apply LSeries_congr
 intro n hn
 simp [posCoeffs,hn]
lemma discr_char_bound {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) (t:ℝ) :
   ‖discr (posCoeffs (fun n => χ (n:ZMod q))) 0 t‖ ≤ q+1:= by
 simpa [discr,sum_positiveCoeffs] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma discr_const_bound {t:ℝ} (ht:1 ≤ t) :
   ‖discr (posCoeffs (fun _ => 1)) 1 t‖ ≤ 1:= by
 simp only [discr,sum_positiveCoeffs,sum_const,nsmul_eq_mul,
   mul_one,Nat.card_Icc,add_sub_cancelN,one_mul]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have ht0:= (show (0:ℝ) ≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
 have:= lt_floor_add_one t
 linarith
lemma regularSeries_char_eq {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:0 < s.re) :
   regSeries (posCoeffs (fun n => χ (n:ZMod q))) 0 s = χ.LFunction s:= by
 let f:= posCoeffs (fun n => χ (n:ZMod q))
 have hfrac:AnalyticOnNhd ℂ (regSeries f 0) {s:ℂ | 0 < s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (regularSeries_diffAt (by positivity:(0:ℝ) ≤ q+1)
     (fun t _ => discr_char_bound hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re} :=
   fun s _ => (differentiable_LFunction hχ).analyticAt s
 have he:regSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   rw [regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (fun n => χ.norm_le_one _))
     (by positivity:(0:ℝ) ≤ q+1) (fun t _ => discr_char_bound hχ t) hz]
   simp only [zero_div,sub_zero]
   rw [LSeries_positiveCoeffs,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma regularSeries_norm_simple {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖regSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re:= by
 have h:= discrTail_norm_le zero_lt_one hD (measurable_seriesDiscr f c) hb hs
 simp only [Real.one_rpow,mul_one] at h
 calc
   _ ≤ ‖c‖+‖s*discrTail (discr f c) 1 s‖:= norm_add_le _ _
   _ ≤ ‖c‖+‖s‖*(D/s.re):= by rw [norm_mul]; gcongr
   _ = _:= by ring
end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

namespace OMA.P_SiegelWalfisz

open Complex Filter Set LSeries MeasureTheory Real
open scoped Topology BigOperators

open OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2 in
private lemma growth_bound {d : ℕ} [NeZero d] (hd : 1 < d) {χ : DirichletCharacter ℂ d}
    (hχ : χ ≠ 1) {w : ℂ} (hw1 : 1 / 2 ≤ w.re) (hw2 : w.re ≤ 4) :
    ‖χ.LFunction w‖ ≤ 8 * ((d : ℝ) * (|w.im| + 2)) := by
  have hp : 0 < w.re := by linarith
  have hb := regularSeries_norm_simple (f := posCoeffs (fun n => χ (n : ZMod d))) (c := 0)
    (D := (d : ℝ) + 1) (by positivity) (fun t _ => discr_char_bound hχ t) hp
  rw [regularSeries_char_eq hχ hp] at hb
  simp only [norm_zero, zero_add] at hb
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hwn : ‖w‖ ≤ |w.im| + 4 := by
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ = w.re + |w.im| := by rw [abs_of_pos hp]
      _ ≤ |w.im| + 4 := by linarith
  have hmul : ‖w‖ * ((d : ℝ) + 1) ≤ (|w.im| + 4) * ((3 / 2 : ℝ) * (d : ℝ)) := by
    apply mul_le_mul hwn (by linarith) (by positivity) (by positivity)
  have hdiv : ‖w‖ * ((d : ℝ) + 1) / w.re ≤ 8 * ((d : ℝ) * (|w.im| + 2)) := by
    rw [div_le_iff₀ hp]
    have h4 : (|w.im| + 4) * ((3 / 2 : ℝ) * (d : ℝ)) ≤ 4 * ((d : ℝ) * (|w.im| + 2)) := by
      nlinarith [abs_nonneg w.im]
    nlinarith [abs_nonneg w.im]
  linarith

private lemma zetaReg_eq {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
  simp [DirichletCharacter.LFunctionTrivChar₁, hs, DirichletCharacter.LFunction_modOne_eq]

private lemma logDeriv_zetaReg {s : ℂ} (hs : 1 < s.re) :
    logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) s = (s - 1)⁻¹ + logDeriv riemannZeta s := by
  have hne : s ≠ 1 := by intro h; simp [h] at hs
  have he : (DirichletCharacter.LFunctionTrivChar₁ 1) =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z :=
    (eventually_ne_nhds hne).mono fun _ hz => zetaReg_eq hz
  rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds, ← logDeriv_apply, logDeriv_mul]
  · simp [logDeriv_apply, one_div]
  · exact sub_ne_zero.mpr hne
  · exact riemannZeta_ne_zero_of_one_lt_re hs
  · fun_prop
  · exact differentiableAt_riemannZeta hne

private lemma zetaReg_ne_zero (x : ℝ) (hx : 1 ≤ x) :
    DirichletCharacter.LFunctionTrivChar₁ 1 (x : ℂ) ≠ 0 := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]; simp
  · have hne : (x : ℂ) ≠ 1 := by
      intro h'; have := congrArg Complex.re h'; simp at this; linarith
    rw [zetaReg_eq hne]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_lt_re (by simpa using h))

private theorem zeta_pole_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C := by
  set g := DirichletCharacter.LFunctionTrivChar₁ 1 with hg
  have hgd : Differentiable ℂ g := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hga : AnalyticOnNhd ℂ g univ := hgd.differentiableOn.analyticOnNhd isOpen_univ
  have hgd' : Continuous (deriv g) := by
    have := hga.deriv
    exact continuous_iff_continuousAt.mpr fun z => (this z (mem_univ z)).continuousAt
  have hcont : ContinuousOn (fun x : ℝ => (logDeriv g (x : ℂ)).re) (Icc 1 2) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply Complex.continuous_re.continuousAt.comp
    simp only [logDeriv_apply]
    apply ContinuousAt.div
    · exact (hgd'.comp Complex.continuous_ofReal).continuousAt
    · exact (hgd.continuous.comp Complex.continuous_ofReal).continuousAt
    · exact zetaReg_ne_zero x hx.1
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro σ hσ1 hσ2
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ1
  have hL := logDeriv_zetaReg hs
  have hb := hC σ ⟨hσ1.le, hσ2⟩
  rw [Real.norm_eq_abs] at hb
  have hz : logDeriv riemannZeta (σ : ℂ) = logDeriv g (σ : ℂ) - ((σ : ℂ) - 1)⁻¹ := by
    rw [hL]; ring
  rw [hz, Complex.sub_re]
  have hinv : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_inv,
      Complex.ofReal_re, one_div]
  rw [hinv]
  have := neg_abs_le ((logDeriv g (σ : ℂ)).re)
  have := le_max_left C 0
  linarith

private lemma neg_logDeriv_L {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv χ.LFunction s) = LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have heq : χ.LFunction =ᶠ[nhds s] LSeries (fun n => χ n) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z | 1 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs, fun z hz => ?_⟩
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← neg_div, ← h]
  rfl

private lemma neg_logDeriv_zeta {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv riemannZeta s) = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  rw [logDeriv_apply, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

private lemma norm_logDeriv_L_le_neg_zeta {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {s : ℂ} (hs : 1 < s.re) :
    ‖logDeriv χ.LFunction s‖ ≤ -(logDeriv riemannZeta (s.re : ℂ)).re := by
  rw [← norm_neg, neg_logDeriv_L χ hs, LSeries]
  have hsre : 1 < ((s.re : ℂ)).re := by simpa using hs
  have sZ : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s.re : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hsre
  have s1 : Summable (fun n => ‖term (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).norm
  have hZ : -(logDeriv riemannZeta (s.re : ℂ)).re =
      ∑' n, (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s.re : ℂ) n).re := by
    rw [← Complex.neg_re, neg_logDeriv_zeta hsre, LSeries, Complex.re_tsum sZ]
  rw [hZ]
  have sZr : Summable (fun n => (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s.re : ℂ) n).re) :=
    Complex.reCLM.summable sZ
  refine (norm_tsum_le_tsum_norm s1).trans (s1.tsum_le_tsum (fun n => ?_) sZr)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [term_zero]
  have hn0 : n ≠ 0 := hn.ne'
  rw [term_of_ne_zero hn0, term_of_ne_zero hn0, norm_div, norm_mul,
    Complex.norm_natCast_cpow_of_pos hn, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hP : ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ (s.re : ℂ)).re =
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
    have h1 : (n : ℂ) ^ (s.re : ℂ) = (((n : ℝ) ^ s.re : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [h1, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hP]
  have hpos : 0 < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) s.re
  refine div_le_div_of_nonneg_right ?_ hpos.le
  calc ‖χ (n : ZMod d)‖ * ArithmeticFunction.vonMangoldt n
      ≤ 1 * ArithmeticFunction.vonMangoldt n :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
    _ = ArithmeticFunction.vonMangoldt n := one_mul _

private lemma tsum_inv_rpow_le {r : ℝ} (hr : 0 < r) :
    (∑' n : ℕ, (if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (1 + r))⁻¹)) ≤ 1 + 1 / r := by
  have hsum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (1 + r))⁻¹) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + r))⁻¹) := by
      simpa [one_div] using Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + r)
    refine h1.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
      split_ifs <;> [positivity; exact le_rfl])
  refine hsum.tsum_le_of_sum_range_le fun N => ?_
  rcases N with _ | _ | m
  · simp; positivity
  · simp; positivity
  · have hstep : ∀ k : ℕ, 1 ≤ k →
        (((k + 1 : ℕ) : ℝ) ^ (1 + r))⁻¹ ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-(1 + r)) := by
      intro k hk
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hint : IntervalIntegrable (fun x : ℝ => x ^ (-(1 + r))) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        apply ContinuousOn.intervalIntegrable
        intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hkpos (by rw [uIcc_of_le hle] at hx; exact hx.1)
        exact (Real.continuousAt_rpow_const x _ (Or.inl hxpos.ne')).continuousWithinAt
      have hconst : (((k + 1 : ℕ) : ℝ) ^ (1 + r))⁻¹ =
          ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), (((k + 1 : ℕ) : ℝ) ^ (-(1 + r))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, Real.rpow_neg (by positivity)]
        push_cast; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun x hx => ?_
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (lt_of_lt_of_le hkpos hx.1).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le hkpos hx.1) _)
        (Real.rpow_le_rpow (lt_of_lt_of_le hkpos hx.1).le hx.2 (by linarith))
    have hsum_split : (∑ n ∈ Finset.range (m + 2), if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (1 + r))⁻¹) =
        1 + ∑ k ∈ Finset.Icc 1 m, (((k + 1 : ℕ) : ℝ) ^ (1 + r))⁻¹ := by
      induction m with
      | zero => simp [Finset.sum_range_succ]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
        simp; ring
    rw [hsum_split]
    have hint_sum : (∑ k ∈ Finset.Icc 1 m, (((k + 1 : ℕ) : ℝ) ^ (1 + r))⁻¹) ≤
        ∑ k ∈ Finset.Icc 1 m, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-(1 + r)) :=
      Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Icc.mp hk).1
    have htel : (∑ k ∈ Finset.Icc 1 m, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-(1 + r))) =
        ∫ x in (1 : ℝ)..((m + 1 : ℕ) : ℝ), x ^ (-(1 + r)) := by
      clear hsum_split hint_sum
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 + r))) volume (1 : ℝ) ((m + 1 : ℕ) : ℝ) := by
          apply ContinuousOn.intervalIntegrable
          intro x hx
          have hle : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          rw [uIcc_of_le hle] at hx
          exact (Real.continuousAt_rpow_const x _ (Or.inl (by linarith [hx.1]))).continuousWithinAt
        have h2 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 + r))) volume ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) := by
          apply ContinuousOn.intervalIntegrable
          intro x hx
          have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
          rw [uIcc_of_le hle] at hx
          have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
          exact (Real.continuousAt_rpow_const x _ (Or.inl (by linarith [hx.1]))).continuousWithinAt
        exact intervalIntegral.integral_add_adjacent_intervals h1 h2
    have heval : ∫ x in (1 : ℝ)..((m + 1 : ℕ) : ℝ), x ^ (-(1 + r)) ≤ 1 / r := by
      have hne : -(1 + r) ≠ -1 := by linarith
      rw [integral_rpow (Or.inr ⟨hne, fun h => by
        rw [uIcc_of_le (by exact_mod_cast Nat.succ_pos m : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))] at h
        linarith [h.1]⟩)]
      have hexp : -(1 + r) + 1 = -r := by ring
      rw [hexp, Real.one_rpow]
      have hpos : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ (-r)) := Real.rpow_nonneg (by positivity) _
      rw [show ((((m + 1 : ℕ) : ℝ) ^ (-r) - 1) / -r) = (1 - ((m + 1 : ℕ) : ℝ) ^ (-r)) / r by
        field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) hr.le
    linarith

private lemma norm_LFunction_lower {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    r / (r + 1) ≤ ‖χ.LFunction (((1 + r : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := ((1 + r : ℝ) : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsre : s.re = 1 + r := by rw [hsdef]; simp
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  have hmul := congrArg norm (DirichletCharacter.LSeries.mul_mu_eq_one χ hs1)
  rw [norm_mul, norm_one] at hmul
  have hbd : ‖LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s‖ ≤ 1 + 1 / r := by
    have hf : ∀ n : ℕ, ‖χ n * (ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      intro n
      rw [norm_mul, Complex.norm_intCast]
      exact mul_le_one₀ (χ.norm_le_one n) (by positivity)
        (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
    have hsum : Summable (fun n => ‖term (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s n‖) :=
      (LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => hf n) hs1).norm
    have hsum2 : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (1 + r))⁻¹) := by
      have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + r))⁻¹) := by
        simpa [one_div] using Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + r)
      exact h1.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
        split_ifs <;> [positivity; exact le_rfl])
    calc ‖LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s‖
        ≤ ∑' n, ‖term (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s n‖ :=
          norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' n : ℕ, (if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (1 + r))⁻¹) := by
          refine hsum.tsum_le_tsum (fun n => ?_) hsum2
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp [term_zero]
          have hn0 : n ≠ 0 := hn.ne'
          simp only [hn0, ↓reduceIte, term_of_ne_zero hn0, norm_div,
            Complex.norm_natCast_cpow_of_pos hn, hsre]
          rw [div_eq_mul_inv]
          calc ‖χ (n : ZMod d) * (ArithmeticFunction.moebius n : ℂ)‖ * ((n : ℝ) ^ (1 + r))⁻¹
              ≤ 1 * ((n : ℝ) ^ (1 + r))⁻¹ :=
                mul_le_mul_of_nonneg_right (hf n) (by positivity)
            _ = ((n : ℝ) ^ (1 + r))⁻¹ := one_mul _
      _ ≤ 1 + 1 / r := tsum_inv_rpow_le hr
  have h1 : 1 ≤ ‖LSeries (fun n => χ n) s‖ * (1 + 1 / r) := by
    calc (1 : ℝ) = ‖LSeries (fun n => χ n) s‖ *
          ‖LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s‖ := hmul.symm
      _ ≤ ‖LSeries (fun n => χ n) s‖ * (1 + 1 / r) :=
          mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
  have heq : 1 + 1 / r = (r + 1) / r := by field_simp
  rw [heq] at h1
  rw [div_le_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_right h1 hr.le
  rw [mul_assoc, div_mul_cancel₀ _ hr.ne'] at h2
  linarith

private lemma borel_caratheodory_ball {f : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (Metric.closedBall s₀ (2 * R)))
    (hne : ∀ w ∈ Metric.closedBall s₀ (2 * R), f w ≠ 0)
    (hbd : ∀ w ∈ Metric.closedBall s₀ (2 * R), ‖f w‖ ≤ Real.exp M * ‖f s₀‖)
    {z : ℂ} (hz : z ∈ Metric.closedBall s₀ R) :
    ‖logDeriv f z‖ ≤ 12 * M / R := by
  have han : AnalyticOnNhd ℂ f (Metric.ball s₀ (2 * R)) :=
    (hf.mono Metric.ball_subset_closedBall).analyticOnNhd Metric.isOpen_ball
  have hfU : ∀ w ∈ Metric.ball s₀ (2 * R), f w ≠ 0 :=
    fun w hw => hne w (Metric.ball_subset_closedBall hw)
  have hfdA : ∀ w ∈ Metric.ball s₀ (2 * R), DifferentiableAt ℂ f w :=
    fun w hw => (han w hw).differentiableAt
  have hqd : DifferentiableOn ℂ (fun w => deriv f w / f w) (Metric.ball s₀ (2 * R)) :=
    fun w hw => (((han w hw).deriv).differentiableAt.div (hfdA w hw) (hfU w hw)).differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := (hqd.isExactOn_ball).with_val_at s₀ 0
  have hu : ∀ w ∈ Metric.ball s₀ (2 * R), HasDerivAt (fun u => f u * Complex.exp (-F u)) 0 w := by
    intro w hw
    have hfw := hfU w hw
    have h3 := (hfdA w hw).hasDerivAt.mul ((hF w hw).neg).cexp
    have hv : deriv f w * Complex.exp (-F w) +
        f w * (Complex.exp (-F w) * -(deriv f w / f w)) = 0 := by
      field_simp; ring
    have h4 : HasDerivAt (fun u => f u * Complex.exp (-F u))
        (deriv f w * Complex.exp (-F w) + f w * (Complex.exp (-F w) * -(deriv f w / f w))) w := h3
    rwa [hv] at h4
  have hs0U : s₀ ∈ Metric.ball s₀ (2 * R) := Metric.mem_ball_self (by linarith)
  have hconst : ∀ w ∈ Metric.ball s₀ (2 * R), f w * Complex.exp (-F w) = f s₀ := by
    intro w hw
    have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ (2 * R)).isPreconnected
      (fun u htu => (hu u htu).differentiableAt.differentiableWithinAt)
      (fun u htu => by simpa using (hu u htu).deriv) hw hs0U
    simpa [hF0] using this
  have hre : ∀ w ∈ Metric.ball s₀ (2 * R), (F w).re ≤ M := by
    intro w hw
    have hfw : f w = f s₀ * Complex.exp (F w) := by
      rw [← hconst w hw, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hb := hbd w (Metric.ball_subset_closedBall hw)
    have hf0 : 0 < ‖f s₀‖ := norm_pos_iff.mpr (hne s₀ (Metric.mem_closedBall_self (by linarith)))
    rw [hfw, norm_mul, Complex.norm_exp] at hb
    exact Real.exp_le_exp.mp (by nlinarith)
  have hBC : ∀ w, ‖w - s₀‖ ≤ 3 / 2 * R → ‖F w‖ ≤ 6 * M := by
    intro w hw
    have hin : ∀ u ∈ Metric.ball (0 : ℂ) (2 * R), s₀ + u ∈ Metric.ball s₀ (2 * R) := by
      intro u hu
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      rwa [Metric.mem_ball, dist_zero_right] at hu
    have hhd : DifferentiableOn ℂ (fun u => F (s₀ + u)) (Metric.ball 0 (2 * R)) :=
      fun u hu => ((hF _ (hin u hu)).differentiableAt.comp u
        (differentiableAt_id.const_add s₀)).differentiableWithinAt
    have hmaps : Set.MapsTo (fun u => F (s₀ + u)) (Metric.ball 0 (2 * R)) {u | u.re ≤ M} :=
      fun u hu => hre _ (hin u hu)
    have hwm : w - s₀ ∈ Metric.ball (0 : ℂ) (2 * R) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have key := Complex.borelCaratheodory_zero hM hhd hmaps (by linarith) hwm (by simp [hF0])
    have e : s₀ + (w - s₀) = w := by ring
    simp only [e] at key
    calc ‖F w‖ ≤ 2 * M * ‖w - s₀‖ / (2 * R - ‖w - s₀‖) := key
      _ ≤ 6 * M := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hw hM.le]
  have hzR : ‖z - s₀‖ ≤ R := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
  have hzU : Metric.closedBall z (R / 2) ⊆ Metric.ball s₀ (2 * R) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm, ← sub_add_sub_cancel w z s₀]
    calc ‖(w - z) + (z - s₀)‖ ≤ ‖w - z‖ + ‖z - s₀‖ := norm_add_le _ _
      _ < 2 * R := by linarith
  have hFd : DifferentiableOn ℂ F (Metric.ball s₀ (2 * R)) :=
    fun w hw => (hF w hw).differentiableAt.differentiableWithinAt
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : (0 : ℝ) < R / 2)
    (hFd.diffContOnCl_ball hzU) (C := 6 * M) (fun w hw => hBC w (by
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      rw [← sub_add_sub_cancel w z s₀]
      calc ‖(w - z) + (z - s₀)‖ ≤ ‖w - z‖ + ‖z - s₀‖ := norm_add_le _ _
        _ ≤ 3 / 2 * R := by linarith))
  have hzU' : z ∈ Metric.ball s₀ (2 * R) := hzU (Metric.mem_closedBall_self (by linarith))
  rw [(hF z hzU').deriv] at hcauchy
  have e6 : 6 * M / (R / 2) = 12 * M / R := by ring
  rwa [e6, ← logDeriv_apply] at hcauchy

private lemma logDeriv_L_bound_on_rect {c Q T : ℝ} (hc : 0 < c) (hQ : 2 ≤ Q) (hT : 2 ≤ T)
    (hWle : c / Real.log (Q * (T + 4)) ≤ 1 / 4)
    {d : ℕ} [NeZero d] (hd : 1 < d) (hdQ : (d : ℝ) ≤ Q)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1)
    (hzf : ∀ s : ℂ, 1 - c / Real.log (Q * (|s.im| + 2)) < s.re → χ.LFunction s ≠ 0)
    {σ t : ℝ} (hσ1 : 1 - (c / Real.log (Q * (T + 4))) / 6 ≤ σ)
    (hσ2 : σ ≤ 1 + (c / Real.log (Q * (T + 4))) / 2) (ht : |t| ≤ T) :
    ‖logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (36 / c) * (Real.log (96 / c + 1) + 2 * Real.log (Q * (T + 4)) + 1) *
        Real.log (Q * (T + 4)) := by
  set L := Real.log (Q * (T + 4)) with hLdef
  have hQT : 12 ≤ Q * (T + 4) := by nlinarith
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < L := by linarith
  set W := c / L with hWdef
  have hWpos : 0 < W := div_pos hc hLpos
  set R := W / 3 with hRdef
  have hRpos : 0 < R := by linarith
  set s₀ : ℂ := (((1 + R / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) with hs₀def
  have hfdiff : DifferentiableOn ℂ χ.LFunction (Metric.closedBall s₀ (2 * R)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hne : ∀ w ∈ Metric.closedBall s₀ (2 * R), χ.LFunction w ≠ 0 := by
    intro w hw
    rw [Metric.mem_closedBall, Complex.dist_eq] at hw
    have hre := (Complex.abs_re_le_norm (w - s₀)).trans hw
    have him := (Complex.abs_im_le_norm (w - s₀)).trans hw
    rw [hs₀def] at hre him
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add] at hre him
    rw [abs_le] at hre him
    have hwim : |w.im| + 2 ≤ T + 4 := by
      have : |w.im| ≤ T + 2 * R := by
        rw [abs_le] at ht ⊢; constructor <;> linarith
      linarith
    have hlog_le : Real.log (Q * (|w.im| + 2)) ≤ L :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hwim (by linarith))
    have hlog_pos : 0 < Real.log (Q * (|w.im| + 2)) := by
      apply Real.log_pos; nlinarith [abs_nonneg w.im]
    have hW_le : W ≤ c / Real.log (Q * (|w.im| + 2)) :=
      div_le_div_of_nonneg_left hc.le hlog_pos hlog_le
    apply hzf w
    linarith
  set M := Real.log (96 / c + 1) + 2 * L + 1 with hMdef
  have hMpos : 0 < M := by
    have : 0 ≤ Real.log (96 / c + 1) :=
      Real.log_nonneg (by linarith [div_pos (by norm_num : (0 : ℝ) < 96) hc])
    linarith
  have hlow : W / 12 ≤ ‖χ.LFunction s₀‖ := by
    have h1 := norm_LFunction_lower χ (by linarith : 0 < R / 2) t
    have h2 : W / 12 ≤ (R / 2) / (R / 2 + 1) := by
      rw [le_div_iff₀ (by positivity)]
      rw [hRdef]; nlinarith
    exact h2.trans (by simpa [hs₀def] using h1)
  have hbd : ∀ w ∈ Metric.closedBall s₀ (2 * R), ‖χ.LFunction w‖ ≤ Real.exp M * ‖χ.LFunction s₀‖ := by
    intro w hw
    rw [Metric.mem_closedBall, Complex.dist_eq] at hw
    have hre := (Complex.abs_re_le_norm (w - s₀)).trans hw
    have him := (Complex.abs_im_le_norm (w - s₀)).trans hw
    rw [hs₀def] at hre him
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add] at hre him
    rw [abs_le] at hre him
    have hw1 : 1 / 2 ≤ w.re := by linarith
    have hw2 : w.re ≤ 4 := by linarith
    have hgr := growth_bound hd hχ hw1 hw2
    have hwim : |w.im| + 2 ≤ T + 4 := by
      have : |w.im| ≤ T + 2 * R := by
        rw [abs_le] at ht ⊢; constructor <;> linarith
      linarith
    have hgr2 : ‖χ.LFunction w‖ ≤ 8 * (Q * (T + 4)) := by
      have h1 : (d : ℝ) * (|w.im| + 2) ≤ Q * (T + 4) :=
        mul_le_mul hdQ hwim (by positivity) (by linarith)
      linarith
    have hexp : 8 * (Q * (T + 4)) ≤ Real.exp M * (W / 12) := by
      have hM_exp : Real.exp M = (96 / c + 1) * (Q * (T + 4)) ^ 2 * Real.exp 1 := by
        rw [hMdef, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
          show 2 * L = Real.log ((Q * (T + 4)) ^ 2) by rw [Real.log_pow, hLdef]; norm_num,
          Real.exp_log (by positivity)]
      rw [hM_exp, hWdef]
      have hLle : L ≤ Q * (T + 4) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have h1 : 96 / c * (Q * (T + 4)) * L ≤ (96 / c + 1) * (Q * (T + 4)) ^ 2 * Real.exp 1 := by
        have h96 : 96 / c * (Q * (T + 4)) * L ≤ 96 / c * (Q * (T + 4)) ^ 2 := by
          calc 96 / c * (Q * (T + 4)) * L
              ≤ 96 / c * (Q * (T + 4)) * (Q * (T + 4)) :=
                mul_le_mul_of_nonneg_left hLle (by positivity)
            _ = 96 / c * (Q * (T + 4)) ^ 2 := by ring
        have h96b : 96 / c * (Q * (T + 4)) ^ 2 ≤ (96 / c + 1) * (Q * (T + 4)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h96c : (96 / c + 1) * (Q * (T + 4)) ^ 2 ≤
            (96 / c + 1) * (Q * (T + 4)) ^ 2 * Real.exp 1 := by
          simpa using mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ (96 / c + 1) * (Q * (T + 4)) ^ 2)
        exact h96.trans (h96b.trans h96c)
      have h2 : 8 * (Q * (T + 4)) = (96 / c * (Q * (T + 4)) * L) * (c / L / 12) := by
        field_simp; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    calc ‖χ.LFunction w‖ ≤ 8 * (Q * (T + 4)) := hgr2
      _ ≤ Real.exp M * (W / 12) := hexp
      _ ≤ Real.exp M * ‖χ.LFunction s₀‖ := mul_le_mul_of_nonneg_left hlow (Real.exp_pos M).le
  have hzmem : ((σ : ℂ) + (t : ℂ) * Complex.I) ∈ Metric.closedBall s₀ R := by
    rw [Metric.mem_closedBall, Complex.dist_eq, hs₀def]
    have : ((σ : ℂ) + (t : ℂ) * Complex.I) - (((1 + R / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        ((σ - (1 + R / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hres := borel_caratheodory_ball hRpos hMpos hfdiff hne hbd hzmem
  have heq : 12 * M / R = (36 / c) * M * L := by
    rw [hRdef, hWdef]; field_simp; ring
  rwa [heq] at hres

section Perron

open scoped FourierTransform Interval

private lemma denom_norm_ge {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) :
    σ ^ 2 + t ^ 2 ≤
      ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ * ‖((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := by
  have hn1 : σ ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have hn2 : σ ^ 2 + t ^ 2 ≤ ‖((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have hsq : (σ ^ 2 + t ^ 2) * (σ ^ 2 + t ^ 2) ≤
      (‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2) * (‖((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ ^ 2) :=
    mul_le_mul hn1 hn2 (by positivity) (by positivity)
  have hsq2 : (σ ^ 2 + t ^ 2) ^ 2 ≤
      (‖(σ : ℂ) + (t : ℂ) * Complex.I‖ * ‖((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖) ^ 2 := by
    nlinarith
  nlinarith [sq_nonneg (σ ^ 2 + t ^ 2),
    mul_nonneg (norm_nonneg ((σ : ℂ) + (t : ℂ) * Complex.I))
      (norm_nonneg (((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))]

private lemma integral_Ioi_cexp_neg {a : ℂ} (ha : 0 < a.re) :
    ∫ y in Ioi (0 : ℝ), Complex.exp (-a * (y : ℂ)) = a⁻¹ := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  have hneg_a : -a ≠ 0 := neg_ne_zero.mpr ha0
  have hderiv : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt (fun y : ℝ => (-a)⁻¹ * Complex.exp (-a * (y : ℂ)))
        (Complex.exp (-a * (y : ℂ))) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => -a * (y : ℂ)) (-a) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-a)
    have h2 : HasDerivAt (fun y : ℝ => Complex.exp (-a * (y : ℂ)))
        (Complex.exp (-a * (y : ℂ)) * (-a)) y := h1.cexp
    have h3 := h2.const_mul (-a)⁻¹
    have hmul : (-a)⁻¹ * (Complex.exp (-a * (y : ℂ)) * (-a)) = Complex.exp (-a * (y : ℂ)) := by
      rw [mul_comm (Complex.exp _) (-a), ← mul_assoc, inv_mul_cancel₀ hneg_a, one_mul]
    rw [← hmul]
    exact h3
  have hint : IntegrableOn (fun y : ℝ => Complex.exp (-a * (y : ℂ))) (Ioi 0) := by
    have hcont : Continuous (fun y : ℝ => Complex.exp (-a * (y : ℂ))) := by fun_prop
    refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -a.re < 0) 0)
      hcont.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact le_rfl
  have htend : Tendsto (fun y : ℝ => (-a)⁻¹ * Complex.exp (-a * (y : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun y : ℝ => ‖(-a)⁻¹ * Complex.exp (-a * (y : ℂ))‖) =
        fun y : ℝ => ‖(-a)⁻¹‖ * Real.exp (-a.re * y) := by
      ext y
      rw [norm_mul, Complex.norm_exp]
      simp [Complex.mul_re]
    rw [hnorm]
    have h1 : Tendsto (fun y : ℝ => -a.re * y) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ‖(-a)⁻¹‖
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp

private lemma integrable_inv_sq_add_sq {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ => (α ^ 2 + t ^ 2)⁻¹) volume := by
  set m : ℝ := min (α ^ 2) 1
  have hm : 0 < m := lt_min (sq_pos_of_pos hα) one_pos
  have hcont : Continuous (fun t : ℝ => (α ^ 2 + t ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun t => by positivity)
  refine (integrable_inv_one_add_sq.const_mul m⁻¹).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : m * (1 + t ^ 2) ≤ α ^ 2 + t ^ 2 := by
    have hm1 : m ≤ α ^ 2 := min_le_left _ _
    have hm2 : m ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg t]
  calc (α ^ 2 + t ^ 2)⁻¹ ≤ (m * (1 + t ^ 2))⁻¹ :=
        inv_anti₀ (by positivity) h1
    _ = m⁻¹ * (1 + t ^ 2)⁻¹ := mul_inv m (1 + t ^ 2)

private lemma cesaro_kernel_integral {σ₀ x : ℝ} (hσ₀ : 0 < σ₀) (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, ((x : ℂ) ^ (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        ((k : ℂ) ^ (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹ /
        ((((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
    ((if (k : ℝ) ≤ x then x - (k : ℝ) else 0 : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun y =>
    Complex.exp (-(σ₀ : ℂ) * ((max y 0 : ℝ) : ℂ)) -
      Complex.exp (-((σ₀ + 1 : ℝ) : ℂ) * ((max y 0 : ℝ) : ℂ))
  have hg_zero : ∀ y : ℝ, y ≤ 0 → g y = 0 := by
    intro y hy
    simp [g, max_eq_right hy]
  have hg_cont : Continuous g := by
    unfold g
    have hmax : Continuous (fun y : ℝ => ((max y 0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_id.max continuous_const)
    exact (Complex.continuous_exp.comp (continuous_const.mul hmax)).sub
      (Complex.continuous_exp.comp (continuous_const.mul hmax))
  have hg_int : Integrable g volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine IntegrableOn.congr_fun integrableOn_zero (fun y hy => (hg_zero y hy).symm) measurableSet_Iic
    · have h1 : IntegrableOn (fun y : ℝ => Complex.exp (-(σ₀ : ℂ) * (y : ℂ))) (Ioi 0) := by
        refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -σ₀ < 0) 0)
          (by fun_prop : Continuous (fun y : ℝ => Complex.exp (-(σ₀ : ℂ) * (y : ℂ)))).aestronglyMeasurable ?_
        filter_upwards with y
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      have h2 : IntegrableOn (fun y : ℝ => Complex.exp (-((σ₀ + 1 : ℝ) : ℂ) * (y : ℂ))) (Ioi 0) := by
        refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -(σ₀ + 1) < 0) 0)
          (by fun_prop : Continuous (fun y : ℝ => Complex.exp (-((σ₀ + 1 : ℝ) : ℂ) * (y : ℂ)))).aestronglyMeasurable ?_
        filter_upwards with y
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      exact (h1.sub h2).congr_fun (fun y hy => by
        simp [g, max_eq_left (le_of_lt (mem_Ioi.mp hy))]) measurableSet_Ioi
  have hFg : ∀ ξ : ℝ, 𝓕 g ξ =
      ((((σ₀ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
        (((σ₀ + 1 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)))⁻¹ := by
    intro ξ
    rw [Real.fourier_eq']
    have hset : (∫ y : ℝ, Complex.exp (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) • g y) =
        ∫ y in Ioi (0 : ℝ), Complex.exp (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) • g y := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro y hy
      rw [mem_Ioi, not_lt] at hy
      simp [hg_zero y hy]
    rw [hset]
    set a₁ : ℂ := (σ₀ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    set a₂ : ℂ := ((σ₀ + 1 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    have ha₁ : 0 < a₁.re := by simp [a₁, hσ₀]
    have ha₂ : 0 < a₂.re := by simp [a₂]; linarith
    have ha₁0 : a₁ ≠ 0 := fun h => by rw [h] at ha₁; simp at ha₁
    have ha₂0 : a₂ ≠ 0 := fun h => by rw [h] at ha₂; simp at ha₂
    have hcongr : EqOn
        (fun y : ℝ => Complex.exp (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) • g y)
        (fun y : ℝ => Complex.exp (-a₁ * (y : ℂ)) - Complex.exp (-a₂ * (y : ℂ))) (Ioi 0) := by
      intro y hy
      simp only [smul_eq_mul, g, max_eq_left (le_of_lt (mem_Ioi.mp hy)), mul_sub,
        ← Complex.exp_add, RCLike.inner_apply, conj_trivial]
      congr 1 <;> congr 1 <;> simp only [a₁, a₂] <;> push_cast <;> ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hi1 : IntegrableOn (fun y : ℝ => Complex.exp (-a₁ * (y : ℂ))) (Ioi 0) := by
      refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -a₁.re < 0) 0)
        (by fun_prop : Continuous (fun y : ℝ => Complex.exp (-a₁ * (y : ℂ)))).aestronglyMeasurable ?_
      filter_upwards with y; rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hi2 : IntegrableOn (fun y : ℝ => Complex.exp (-a₂ * (y : ℂ))) (Ioi 0) := by
      refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -a₂.re < 0) 0)
        (by fun_prop : Continuous (fun y : ℝ => Complex.exp (-a₂ * (y : ℂ)))).aestronglyMeasurable ?_
      filter_upwards with y; rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [integral_sub hi1 hi2, integral_Ioi_cexp_neg ha₁, integral_Ioi_cexp_neg ha₂]
    have hdiff : a₂ - a₁ = 1 := by simp only [a₁, a₂]; push_cast; ring
    field_simp
    linear_combination hdiff
  have hFg_int : Integrable (𝓕 g) volume := by
    set m : ℝ := min (σ₀ ^ 2) ((2 * Real.pi) ^ 2)
    have hm : 0 < m := lt_min (sq_pos_of_pos hσ₀) (sq_pos_of_pos (by positivity))
    have hcont : Continuous (𝓕 g) := by
      rw [funext hFg]
      refine Continuous.inv₀ (by fun_prop) fun ξ => mul_ne_zero ?_ ?_
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    refine (integrable_inv_one_add_sq.const_mul m⁻¹).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [hFg, norm_inv, norm_mul]
    set t : ℝ := 2 * Real.pi * ξ
    have hprod := denom_norm_ge hσ₀.le t
    have hmle : m * (1 + ξ ^ 2) ≤ σ₀ ^ 2 + t ^ 2 := by
      have hm1 : m ≤ σ₀ ^ 2 := min_le_left _ _
      have hm2 : m ≤ (2 * Real.pi) ^ 2 := min_le_right _ _
      have ht : t ^ 2 = (2 * Real.pi) ^ 2 * ξ ^ 2 := by simp only [t]; ring
      rw [ht]; nlinarith [sq_nonneg ξ]
    calc (‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ * ‖((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖)⁻¹
        ≤ (m * (1 + ξ ^ 2))⁻¹ := inv_anti₀ (by positivity) (hmle.trans hprod)
      _ = m⁻¹ * (1 + ξ ^ 2)⁻¹ := mul_inv m (1 + ξ ^ 2)
  have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) (Real.log (x / (k : ℝ)))
  set y : ℝ := Real.log (x / (k : ℝ)) with hydef
  rw [Real.fourierInv_eq'] at hinv
  have hsub : (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * inner ℝ ξ y : ℝ) : ℂ) * Complex.I) • 𝓕 g ξ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) /
          (((σ₀ : ℂ) + (t : ℂ) * Complex.I) * (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    let H : ℝ → ℂ := fun t => Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) /
      (((σ₀ : ℂ) + (t : ℂ) * Complex.I) * (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
    have hcomp : (fun ξ : ℝ => Complex.exp (((2 * Real.pi * inner ℝ ξ y : ℝ) : ℂ) * Complex.I) • 𝓕 g ξ) =
        fun ξ : ℝ => H (2 * Real.pi * ξ) := by
      ext ξ
      simp only [H, hFg ξ, smul_eq_mul, RCLike.inner_apply, conj_trivial, div_eq_mul_inv]
      congr 2; push_cast; ring
    rw [hcomp, MeasureTheory.Measure.integral_comp_mul_left H (2 * Real.pi)]
    rw [abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)),
      Complex.real_smul, Complex.ofReal_inv]
  rw [hsub] at hinv
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hkne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkpos.ne'
  set Cfac : ℂ := ((x * Real.exp (σ₀ * y) : ℝ) : ℂ)
  have hintegrand : ∀ t : ℝ,
      Cfac * (Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) /
        (((σ₀ : ℂ) + (t : ℂ) * Complex.I) * (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
      ((x : ℂ) ^ (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        ((k : ℂ) ^ (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹ /
        ((((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
    intro t
    rw [← mul_div_assoc]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hxne, Complex.cpow_def_of_ne_zero hkne, ← Complex.exp_neg,
      ← Complex.exp_add]
    have hlogx : Complex.log (x : ℂ) = ((Real.log x : ℝ) : ℂ) := (Complex.ofReal_log hx.le).symm
    have hlogk : Complex.log (k : ℂ) = ((Real.log (k : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast]; exact (Complex.ofReal_log hkpos.le).symm
    have hylog : y = Real.log x - Real.log (k : ℝ) := by
      rw [hydef, Real.log_div hx.ne' hkpos.ne']
    have hxexp : (x : ℂ) = Complex.exp ((Real.log x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hx]
    rw [hlogx, hlogk]
    simp only [Cfac, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [hxexp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hylog]; push_cast; ring
  have hmul := congrArg (Cfac * ·) hinv
  rw [← mul_assoc, mul_comm Cfac, mul_assoc, ← integral_const_mul] at hmul
  simp_rw [hintegrand] at hmul
  rw [hmul]
  split_ifs with hkx
  · have hy0 : 0 ≤ y := Real.log_nonneg ((one_le_div hkpos).mpr hkx)
    simp only [Cfac, g, max_eq_left hy0, Complex.ofReal_mul, Complex.ofReal_exp, mul_sub]
    have h1 : Complex.exp ((σ₀ : ℂ) * (y : ℂ)) * Complex.exp (-(σ₀ : ℂ) * (y : ℂ)) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero; ring
    have h2 : Complex.exp ((σ₀ : ℂ) * (y : ℂ)) * Complex.exp (-((σ₀ + 1 : ℝ) : ℂ) * (y : ℂ)) =
        (((k : ℝ) / x : ℝ) : ℂ) := by
      rw [← Complex.exp_add, show (σ₀ : ℂ) * (y : ℂ) + -((σ₀ + 1 : ℝ) : ℂ) * (y : ℂ) =
          ((-y : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, hydef, Real.exp_neg,
        Real.exp_log (div_pos hx hkpos), inv_div]
    rw [mul_assoc, h1, mul_one, mul_assoc, h2, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ hx.ne', ← Complex.ofReal_sub]
  · push Not at hkx
    have hy0 : y ≤ 0 := (Real.log_nonpos (div_pos hx hkpos).le ((div_le_one hkpos).mpr hkx.le))
    rw [hg_zero y hy0, mul_zero]; simp

private noncomputable def psi1 {d : ℕ} (χ : DirichletCharacter ℂ d) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ((x - (k : ℝ) : ℝ) : ℂ) *
    (χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ))

private lemma cesaro_perron_formula {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {σ₀ x : ℝ} (hσ₀ : 1 < σ₀) (hx : 0 < x) :
    psi1 χ x = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, (-(logDeriv χ.LFunction (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
        (x : ℂ) ^ (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
        ((((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
  have hσ₀pos : 0 < σ₀ := by linarith
  let F : ℕ → ℝ → ℂ := fun k t =>
    if k = 0 then 0 else
      (χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ)) *
        ((x : ℂ) ^ (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((k : ℂ) ^ (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹ /
          ((((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
  have hnorm_bound : ∀ k : ℕ, ∀ t : ℝ,
      ‖F k t‖ ≤ (if k = 0 then 0 else ArithmeticFunction.vonMangoldt k / (k : ℝ) ^ σ₀) *
        (x ^ (σ₀ + 1) * (σ₀ ^ 2 + t ^ 2)⁻¹) := by
    intro k t
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [F]
    have hk0 : k ≠ 0 := hk.ne'
    simp only [F, hk0, ↓reduceIte, norm_mul, norm_div, norm_inv]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_natCast_cpow_of_pos hk]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hdenom : σ₀ ^ 2 + t ^ 2 ≤
        ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ * ‖((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ :=
      denom_norm_ge hσ₀pos.le t
    have h1 : ‖χ (k : ZMod d)‖ * ArithmeticFunction.vonMangoldt k ≤
        ArithmeticFunction.vonMangoldt k := by
      calc ‖χ (k : ZMod d)‖ * ArithmeticFunction.vonMangoldt k
          ≤ 1 * ArithmeticFunction.vonMangoldt k :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
        _ = ArithmeticFunction.vonMangoldt k := one_mul _
    have h2 : (x ^ (σ₀ + 1) * ((k : ℝ) ^ σ₀)⁻¹) /
        (‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ * ‖((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖) ≤
        (x ^ (σ₀ + 1) * ((k : ℝ) ^ σ₀)⁻¹) / (σ₀ ^ 2 + t ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom
    have h3 := mul_le_mul h1 h2 (by positivity) ArithmeticFunction.vonMangoldt_nonneg
    calc ‖χ (k : ZMod d)‖ * ArithmeticFunction.vonMangoldt k *
          (x ^ (σ₀ + 1) * ((k : ℝ) ^ σ₀)⁻¹ /
            (‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ * ‖((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖))
        ≤ ArithmeticFunction.vonMangoldt k *
          (x ^ (σ₀ + 1) * ((k : ℝ) ^ σ₀)⁻¹ / (σ₀ ^ 2 + t ^ 2)) := h3
      _ = ArithmeticFunction.vonMangoldt k / (k : ℝ) ^ σ₀ *
          (x ^ (σ₀ + 1) * (σ₀ ^ 2 + t ^ 2)⁻¹) := by ring
  have hF_int : ∀ k : ℕ, Integrable (F k) volume := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact integrable_zero _ _ _
    have hcont : Continuous (F k) := by
      have hk0 : k ≠ 0 := hk.ne'
      simp only [F, hk0, ↓reduceIte]
      have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      have hkne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr hk).ne'
      refine Continuous.mul continuous_const (Continuous.div ?_ ?_ ?_)
      · refine Continuous.mul
          (Continuous.const_cpow (by fun_prop) (Or.inl hxne))
          (Continuous.inv₀ (Continuous.const_cpow (by fun_prop) (Or.inl hkne)) fun t =>
            Complex.cpow_ne_zero_iff.mpr (Or.inl hkne))
      · fun_prop
      · intro t
        refine mul_ne_zero ?_ ?_
        · intro h; have := congrArg Complex.re h; simp at this; linarith
        · intro h; have := congrArg Complex.re h; simp at this; linarith
    refine ((integrable_inv_sq_add_sq hσ₀pos).const_mul (x ^ (σ₀ + 1))
      |>.const_mul (if k = 0 then 0 else ArithmeticFunction.vonMangoldt k / (k : ℝ) ^ σ₀)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards with t
    exact hnorm_bound k t
  have hF_sum : Summable (fun k : ℕ => ∫ t : ℝ, ‖F k t‖) := by
    have hΛ_sum : Summable (fun k : ℕ =>
        if k = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt k / (k : ℝ) ^ σ₀) := by
      have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt
        (s := (σ₀ : ℂ)) (by simpa using hσ₀)).norm
      refine hL.congr fun k => ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [term_zero]
      have hk0 : k ≠ 0 := hk.ne'
      simp only [hk0, ↓reduceIte, term_of_ne_zero hk0, norm_div, Complex.norm_natCast_cpow_of_pos hk,
        Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    set hC := ∫ t : ℝ, (x ^ (σ₀ + 1) * (σ₀ ^ 2 + t ^ 2)⁻¹)
    refine (hΛ_sum.mul_right hC).of_nonneg_of_le
      (fun k => integral_nonneg fun t => norm_nonneg _) fun k => ?_
    calc ∫ t : ℝ, ‖F k t‖
        ≤ ∫ t : ℝ, (if k = 0 then 0 else ArithmeticFunction.vonMangoldt k / (k : ℝ) ^ σ₀) *
            (x ^ (σ₀ + 1) * (σ₀ ^ 2 + t ^ 2)⁻¹) :=
          integral_mono (hF_int k).norm
            (((integrable_inv_sq_add_sq hσ₀pos).const_mul (x ^ (σ₀ + 1))).const_mul _)
            (hnorm_bound k)
      _ = (if k = 0 then 0 else ArithmeticFunction.vonMangoldt k / (k : ℝ) ^ σ₀) * hC :=
          integral_const_mul _ _
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have htsum_pt : ∀ t : ℝ, (∑' k : ℕ, F k t) =
      (-(logDeriv χ.LFunction (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
        (x : ℂ) ^ (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
        ((((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    intro t
    set s : ℂ := ((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hs : 1 < s.re := by simp [s, hσ₀]
    set C : ℂ := (x : ℂ) ^ (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
      (s * (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
    have hFterm : ∀ k : ℕ, F k t =
        term (fun k => χ k * (ArithmeticFunction.vonMangoldt k : ℂ)) s k * C := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [F, term_zero]
      have hk0 : k ≠ 0 := hk.ne'
      simp only [F, hk0, ↓reduceIte, term_of_ne_zero hk0, s, C]
      ring
    simp_rw [hFterm, tsum_mul_right]
    rw [show (∑' k : ℕ, term (fun k => χ k * (ArithmeticFunction.vonMangoldt k : ℂ)) s k) =
        LSeries (fun k => χ k * (ArithmeticFunction.vonMangoldt k : ℂ)) s from rfl,
      ← neg_logDeriv_L χ hs]
    simp only [C, s]; ring
  simp_rw [htsum_pt] at hswap
  rw [← hswap, ← tsum_mul_left]
  have heval : ∀ k : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F k t =
      if k ∈ Finset.Icc 1 ⌊x⌋₊ then
        ((x - (k : ℝ) : ℝ) : ℂ) * (χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ))
      else 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [F]
    have hk0 : k ≠ 0 := hk.ne'
    have hFmul : (∫ t : ℝ, F k t) =
        (χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ)) *
        ∫ t : ℝ, ((x : ℂ) ^ (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((k : ℂ) ^ (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹ /
          ((((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
      simp only [F, hk0, ↓reduceIte]
      exact integral_const_mul _ _
    rw [hFmul, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ) : ℂ)⁻¹, mul_assoc,
      cesaro_kernel_integral hσ₀pos hx hk]
    by_cases hmem : k ∈ Finset.Icc 1 ⌊x⌋₊
    · have hkx : (k : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (Finset.mem_Icc.mp hmem).2
      simp only [hmem, hkx, ↓reduceIte, mul_comm]
    · have hkx : ¬ (k : ℝ) ≤ x := by
        intro h
        exact hmem (Finset.mem_Icc.mpr ⟨hk, (Nat.le_floor_iff hx.le).mpr h⟩)
      simp only [hmem, hkx, ↓reduceIte, Complex.ofReal_zero, mul_zero]
  simp_rw [heval]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) (fun k hk => if_neg hk)]
  exact (Finset.sum_congr rfl fun k hk => if_pos hk).symm

private lemma integrableOn_Ioi_inv_sq {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi T) := by
  have hcont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi T) :=
    ContinuousOn.inv₀ (continuous_pow 2).continuousOn fun t ht =>
      pow_ne_zero 2 (lt_trans hT (mem_Ioi.mp ht)).ne'
  refine ((integrable_inv_one_add_sq.const_mul (1 + T⁻¹ ^ 2)).integrableOn).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : 1 + t ^ 2 ≤ (1 + T⁻¹ ^ 2) * t ^ 2 := by
    have hTt : 1 ≤ T⁻¹ * t := by rw [inv_mul_eq_div, one_le_div hT]; exact (mem_Ioi.mp ht).le
    have : 1 ≤ (T⁻¹ * t) ^ 2 := by nlinarith
    nlinarith [sq_nonneg t]
  calc (t ^ 2)⁻¹ = (1 + T⁻¹ ^ 2) * ((1 + T⁻¹ ^ 2) * t ^ 2)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ (1 + T⁻¹ ^ 2) * (1 + t ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) (by positivity)

private lemma integral_Ioi_inv_sq {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioi T, (t ^ 2)⁻¹ = T⁻¹ := by
  have hderiv : ∀ t ∈ Ici T, HasDerivAt (fun u : ℝ => -(u⁻¹)) (t ^ 2)⁻¹ t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le hT ht).ne'
    have h : HasDerivAt (fun u : ℝ => -(u⁻¹)) (-( -(t ^ 2)⁻¹)) t := (hasDerivAt_inv ht0).neg
    rwa [neg_neg] at h
  have htend : Tendsto (fun u : ℝ => -(u⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_inv_sq hT) htend]
  ring

private noncomputable def perronIntegrand {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (x : ℝ) (s : ℂ) : ℂ :=
  (-(logDeriv χ.LFunction s)) * (x : ℂ) ^ (s + 1) / (s * (s + 1))

private lemma perronIntegrand_norm_line {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {x σ₀ A₀ : ℝ} (hx : 0 < x) (hσ₀ : 1 < σ₀) (hA0 : 0 ≤ A₀)
    (hCz : -(logDeriv riemannZeta (σ₀ : ℂ)).re ≤ A₀) (t : ℝ) :
    ‖perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      A₀ * x ^ (σ₀ + 1) * (σ₀ ^ 2 + t ^ 2)⁻¹ := by
  set s : ℂ := ((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hsre : s.re = σ₀ := by simp [s]
  have hs1 : 1 < s.re := by linarith
  have hlog1 := norm_logDeriv_L_le_neg_zeta χ hs1
  rw [hsre] at hlog1
  have hlog : ‖logDeriv χ.LFunction s‖ ≤ A₀ := hlog1.trans hCz
  have hpow : ‖(x : ℂ) ^ (s + 1)‖ = x ^ (σ₀ + 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s]
  have hden : σ₀ ^ 2 + t ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    have h1 := denom_norm_ge (by linarith : 0 ≤ σ₀) t
    have hs1eq : s + 1 = ((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      simp only [s]; push_cast; ring
    rwa [hs1eq]
  simp only [perronIntegrand, norm_div, norm_mul, norm_neg, hpow]
  calc ‖logDeriv χ.LFunction s‖ * x ^ (σ₀ + 1) / (‖s‖ * ‖s + 1‖)
      ≤ A₀ * x ^ (σ₀ + 1) / (σ₀ ^ 2 + t ^ 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right hlog (by positivity))
          (by positivity) hden
    _ = A₀ * x ^ (σ₀ + 1) * (σ₀ ^ 2 + t ^ 2)⁻¹ := by ring

private lemma cesaro_tail_bound {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {x σ₀ A₀ T : ℝ} (hx : 0 < x) (hσ₀ : 1 < σ₀) (hA0 : 0 ≤ A₀) (hT : 0 < T)
    (hCz : -(logDeriv riemannZeta (σ₀ : ℂ)).re ≤ A₀)
    (hK_int : Integrable (fun t : ℝ => perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume) :
    ‖∫ t in (Icc (-T) T)ᶜ, perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      A₀ * x ^ (σ₀ + 1) * (2 / T) := by
  have hcompl : (Icc (-T) T)ᶜ = Iio (-T) ∪ Ioi T := by
    ext t
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and, not_le]
    constructor
    · intro h
      by_cases h1 : t < -T
      · exact Or.inl h1
      · exact Or.inr (h (not_lt.mp h1))
    · intro h h1
      rcases h with h2 | h2
      · linarith
      · exact h2
  have hdisj : Disjoint (Iio (-T)) (Ioi T) :=
    Set.disjoint_left.mpr fun t h1 h2 => by linarith only [hT, mem_Iio.mp h1, mem_Ioi.mp h2]
  have hbd_inv : ∀ t : ℝ, t ∈ (Icc (-T) T)ᶜ →
      ‖perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        A₀ * x ^ (σ₀ + 1) * (t ^ 2)⁻¹ := by
    intro t ht
    have ht0 : 0 < t ^ 2 := by
      rw [hcompl] at ht
      rcases ht with h1 | h2
      · nlinarith [mem_Iio.mp h1]
      · nlinarith [mem_Ioi.mp h2]
    calc ‖perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ A₀ * x ^ (σ₀ + 1) * (σ₀ ^ 2 + t ^ 2)⁻¹ :=
          perronIntegrand_norm_line χ hx hσ₀ hA0 hCz t
      _ ≤ A₀ * x ^ (σ₀ + 1) * (t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ ht0 (by linarith [sq_nonneg σ₀])) (by positivity)
  have hint_Ioi : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi T) := integrableOn_Ioi_inv_sq hT
  have hint_Iio : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Iio (-T)) := by
    have h1 := hint_Ioi.comp_neg
    convert h1 using 1
    · ext t; simp
    · ext t; simp [mem_Iio]
  have hint_compl : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Icc (-T) T)ᶜ := by
    rw [hcompl]; exact hint_Iio.union hint_Ioi
  have hval_Iio : ∫ t in Iio (-T), (t ^ 2)⁻¹ = T⁻¹ := by
    rw [← integral_indicator measurableSet_Iio]
    have hneg := MeasureTheory.Measure.integral_comp_mul_left
      (fun t : ℝ => (Iio (-T)).indicator (fun u : ℝ => (u ^ 2)⁻¹) t) (-1 : ℝ)
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
    rw [← hneg]
    have heq : (fun t : ℝ => (Iio (-T)).indicator (fun u : ℝ => (u ^ 2)⁻¹) (-t)) =
        (Ioi T).indicator (fun u : ℝ => (u ^ 2)⁻¹) := by
      ext t
      by_cases h : t ∈ Ioi T
      · have h' : -t ∈ Iio (-T) := by simp only [mem_Ioi, mem_Iio] at h ⊢; linarith
        simp [Set.indicator_of_mem h, Set.indicator_of_mem h']
      · have h' : -t ∉ Iio (-T) := by simp only [mem_Ioi, mem_Iio] at h ⊢; linarith
        simp [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    rw [heq, integral_indicator measurableSet_Ioi, integral_Ioi_inv_sq hT]
  have hval_compl : ∫ t in (Icc (-T) T)ᶜ, (t ^ 2)⁻¹ = 2 / T := by
    rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hint_Iio hint_Ioi,
      hval_Iio, integral_Ioi_inv_sq hT]
    ring
  calc ‖∫ t in (Icc (-T) T)ᶜ, perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ∫ t in (Icc (-T) T)ᶜ, ‖perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in (Icc (-T) T)ᶜ, A₀ * x ^ (σ₀ + 1) * (t ^ 2)⁻¹ :=
        setIntegral_mono_on hK_int.norm.integrableOn
          (hint_compl.const_mul _) measurableSet_Icc.compl hbd_inv
    _ = A₀ * x ^ (σ₀ + 1) * (2 / T) := by
        rw [integral_const_mul, hval_compl]

private lemma cesaro_horiz_bound {c Q T x σ₀ : ℝ} {d : ℕ} [NeZero d]
    (hc : 0 < c) (hQ : 2 ≤ Q) (hT : 2 ≤ T) (hx : 2 ≤ x)
    (hWle : c / Real.log (Q * (T + 4)) ≤ 1 / 4)
    (hd : 1 < d) (hdQ : (d : ℝ) ≤ Q)
    {χ : DirichletCharacter ℂ d} (hχne1 : χ ≠ 1)
    (hzf : ∀ s : ℂ, 1 - c / Real.log (Q * (|s.im| + 2)) < s.re → χ.LFunction s ≠ 0)
    (hσ₀_lo : 1 < σ₀) (hσ₀_hi : σ₀ ≤ 1 + c / Real.log (Q * (T + 4)) / 2)
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    let L := Real.log (Q * (T + 4))
    let W := c / L
    let M_L := (36 / c) * (Real.log (96 / c + 1) + 2 * L + 1) * L
    ‖∫ σ in (1 - W / 6)..σ₀, perronIntegrand χ x ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
      M_L * x ^ (σ₀ + 1) / T ^ 2 := by
  intro L W M_L
  have hQT_ge : (12 : ℝ) ≤ Q * (T + 4) := by nlinarith only [hQ, hT]
  have hLpos : 0 < L := Real.log_pos (by linarith only [hQT_ge])
  have hWpos : 0 < W := div_pos hc hLpos
  have hWle' : W ≤ 1 / 4 := hWle
  have hσ₀_hi' : σ₀ ≤ 1 + W / 2 := hσ₀_hi
  set σ₁ : ℝ := 1 - W / 6 with hσ₁def
  have hσ₁_lt_σ₀ : σ₁ < σ₀ := by linarith only [hWpos, hσ₀_lo, hσ₁def]
  have hxpos : 0 < x := by linarith only [hx]
  have hML_nonneg : 0 ≤ M_L := by
    have : 0 < Real.log (96 / c + 1) :=
      Real.log_pos (by linarith [div_pos (by norm_num : (0 : ℝ) < 96) hc])
    positivity
  have hbound : ∀ σ ∈ uIoc σ₁ σ₀,
      ‖perronIntegrand χ x ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
        M_L * x ^ (σ₀ + 1) / T ^ 2 := by
    intro σ hσ
    rw [uIoc_of_le hσ₁_lt_σ₀.le] at hσ
    have hlog := logDeriv_L_bound_on_rect hc hQ hT hWle hd hdQ hχne1 hzf
      (σ := σ) (t := sgn * T) hσ.1.le (hσ.2.trans hσ₀_hi)
      (by rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith only [hT])])
    have hpow : ‖(x : ℂ) ^ (((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) + 1)‖ ≤ x ^ (σ₀ + 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by linarith only [hσ.2])
    have hden : T ^ 2 ≤ ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ *
        ‖((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) + 1‖ := by
      have hn1 : T ≤ ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := by
        have := Complex.abs_im_le_norm ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at this
        rwa [abs_mul, hsgn, one_mul, abs_of_pos (by linarith only [hT])] at this
      have hn2 : T ≤ ‖((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) + 1‖ := by
        have := Complex.abs_im_le_norm (((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) + 1)
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.one_im] at this
        rwa [abs_mul, hsgn, one_mul, abs_of_pos (by linarith only [hT])] at this
      nlinarith only [hn1, hn2, hT]
    simp only [perronIntegrand, norm_div, norm_mul, norm_neg]
    exact div_le_div₀ (by positivity) (mul_le_mul hlog hpow (by positivity) hML_nonneg)
      (by positivity) hden
  have hlen : σ₀ - σ₁ ≤ 1 := by linarith only [hWle', hσ₀_hi', hσ₁def]
  calc ‖∫ σ in σ₁..σ₀, perronIntegrand χ x ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
      ≤ (M_L * x ^ (σ₀ + 1) / T ^ 2) * |σ₀ - σ₁| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (M_L * x ^ (σ₀ + 1) / T ^ 2) * (σ₀ - σ₁) := by rw [abs_of_pos (by linarith only [hσ₁_lt_σ₀])]
    _ ≤ (M_L * x ^ (σ₀ + 1) / T ^ 2) * 1 := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = M_L * x ^ (σ₀ + 1) / T ^ 2 := mul_one _

private lemma cesaro_left_bound {c Q T x σ₀ : ℝ} {d : ℕ} [NeZero d]
    (hc : 0 < c) (hQ : 2 ≤ Q) (hT : 2 ≤ T) (hx : 2 ≤ x)
    (hWle : c / Real.log (Q * (T + 4)) ≤ 1 / 4)
    (hd : 1 < d) (hdQ : (d : ℝ) ≤ Q)
    {χ : DirichletCharacter ℂ d} (hχne1 : χ ≠ 1)
    (hzf : ∀ s : ℂ, 1 - c / Real.log (Q * (|s.im| + 2)) < s.re → χ.LFunction s ≠ 0)
    (hσ₀_lo : 1 < σ₀)
    (hK_diff : DifferentiableOn ℂ (perronIntegrand χ x)
      ([[1 - c / Real.log (Q * (T + 4)) / 6, σ₀]] ×ℂ [[-T, T]])) :
    let L := Real.log (Q * (T + 4))
    let W := c / L
    let M_L := (36 / c) * (Real.log (96 / c + 1) + 2 * L + 1) * L
    ‖∫ t in -T..T, perronIntegrand χ x (((1 - W / 6 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      M_L * x ^ (1 - W / 6 + 1) * (4 * Real.pi) := by
  intro L W M_L
  have hQT_ge : (12 : ℝ) ≤ Q * (T + 4) := by nlinarith only [hQ, hT]
  have hLpos : 0 < L := Real.log_pos (by linarith only [hQT_ge])
  have hWpos : 0 < W := div_pos hc hLpos
  have hWle' : W ≤ 1 / 4 := hWle
  set σ₁ : ℝ := 1 - W / 6 with hσ₁def
  have hσ₁_gt : (1 / 2 : ℝ) ≤ σ₁ := by linarith only [hWle', hσ₁def]
  have hσ₁_lt_σ₀ : σ₁ < σ₀ := by linarith only [hWpos, hσ₀_lo, hσ₁def]
  have hxpos : 0 < x := by linarith only [hx]
  have hML_nonneg : 0 ≤ M_L := by
    have : 0 < Real.log (96 / c + 1) :=
      Real.log_pos (by linarith [div_pos (by norm_num : (0 : ℝ) < 96) hc])
    positivity
  have hcont : ContinuousOn (fun t : ℝ => perronIntegrand χ x (((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      (uIcc (-T) T) := by
    intro t ht
    rw [uIcc_of_le (by linarith only [hT] : -T ≤ T)] at ht ⊢
    have hmem : (((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ∈ [[σ₁, σ₀]] ×ℂ [[-T, T]] := by
      rw [Complex.mem_reProdIm, uIcc_of_le hσ₁_lt_σ₀.le, uIcc_of_le (by linarith only [hT] : -T ≤ T)]
      simp [hσ₁_lt_σ₀.le, ht.1, ht.2]
    have hmaps : MapsTo (fun u : ℝ => ((σ₁ : ℝ) : ℂ) + (u : ℂ) * Complex.I)
        (Icc (-T) T) ([[σ₁, σ₀]] ×ℂ [[-T, T]]) := by
      intro u hu
      rw [Complex.mem_reProdIm, uIcc_of_le hσ₁_lt_σ₀.le, uIcc_of_le (by linarith only [hT] : -T ≤ T)]
      simp [hσ₁_lt_σ₀.le, hu.1, hu.2]
    exact ContinuousWithinAt.comp
      (f := fun u : ℝ => ((σ₁ : ℝ) : ℂ) + (u : ℂ) * Complex.I)
      (hK_diff _ hmem).continuousWithinAt (by fun_prop) hmaps
  have hbd : ∀ t ∈ Icc (-T) T,
      ‖perronIntegrand χ x (((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        M_L * x ^ (σ₁ + 1) * (4 * (1 + t ^ 2)⁻¹) := by
    intro t ht
    have hlog := logDeriv_L_bound_on_rect hc hQ hT hWle hd hdQ hχne1 hzf
      (σ := σ₁) (t := t) le_rfl (by linarith only [hWpos, hσ₁def]) (abs_le.mpr ht)
    have hpow : ‖(x : ℂ) ^ ((((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1)‖ = x ^ (σ₁ + 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]; simp
    have hden : (1 / 4 : ℝ) * (1 + t ^ 2) ≤
        ‖((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ * ‖(((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1‖ := by
      have h1 := denom_norm_ge (by linarith only [hσ₁_gt] : 0 ≤ σ₁) t
      have h2 : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ σ₁ ^ 2 + t ^ 2 := by nlinarith only [hσ₁_gt, sq_nonneg t]
      have hs1eq : (((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1 =
          ((σ₁ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
      rw [hs1eq]
      exact h2.trans h1
    simp only [perronIntegrand, norm_div, norm_mul, norm_neg, hpow]
    calc ‖logDeriv χ.LFunction (((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ * x ^ (σ₁ + 1) /
          (‖((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ * ‖(((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1‖)
        ≤ M_L * x ^ (σ₁ + 1) / ((1 / 4 : ℝ) * (1 + t ^ 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hlog (by positivity))
            (by positivity) hden
      _ = M_L * x ^ (σ₁ + 1) * (4 * (1 + t ^ 2)⁻¹) := by field_simp
  have hint_rhs : IntervalIntegrable (fun t : ℝ => M_L * x ^ (σ₁ + 1) * (4 * (1 + t ^ 2)⁻¹))
      volume (-T) T :=
    ((integrable_inv_one_add_sq.const_mul 4).const_mul (M_L * x ^ (σ₁ + 1))).intervalIntegrable
  have hint_inv : ∫ t in -T..T, (1 + t ^ 2)⁻¹ ≤ Real.pi := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    calc ∫ t in Ioc (-T) T, (1 + t ^ 2)⁻¹
        ≤ ∫ t : ℝ, (1 + t ^ 2)⁻¹ :=
          setIntegral_le_integral integrable_inv_one_add_sq
            (Filter.Eventually.of_forall fun t => by positivity)
      _ = Real.pi := integral_univ_inv_one_add_sq
  calc ‖∫ t in -T..T, perronIntegrand χ x (((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ∫ t in -T..T, ‖perronIntegrand χ x (((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ t in -T..T, M_L * x ^ (σ₁ + 1) * (4 * (1 + t ^ 2)⁻¹) :=
        intervalIntegral.integral_mono_on (by linarith) hcont.intervalIntegrable.norm hint_rhs hbd
    _ = M_L * x ^ (σ₁ + 1) * (4 * ∫ t in -T..T, (1 + t ^ 2)⁻¹) := by
        simp_rw [intervalIntegral.integral_const_mul]
    _ ≤ M_L * x ^ (σ₁ + 1) * (4 * Real.pi) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_inv (by positivity)) (by positivity)

private lemma cesaro_contour_bound {c Q T x σ₀ C_z : ℝ} {d : ℕ} [NeZero d]
    (hc : 0 < c) (hc4 : c ≤ 1 / 4) (hQ : 2 ≤ Q) (hT : 2 ≤ T) (hx : 2 ≤ x)
    (hd : 1 < d) (hdQ : (d : ℝ) ≤ Q)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive)
    (hzf : ∀ s : ℂ, 1 - c / Real.log (Q * (|s.im| + 2)) < s.re → χ.LFunction s ≠ 0)
    (hCz0 : 0 ≤ C_z)
    (hCz : -(logDeriv riemannZeta (σ₀ : ℂ)).re ≤ 1 / (σ₀ - 1) + C_z)
    (hσ₀_lo : 1 < σ₀)
    (hσ₀_hi : σ₀ ≤ 1 + c / Real.log (Q * (T + 4)) / 2) :
    let L := Real.log (Q * (T + 4))
    let W := c / L
    let M_L := (36 / c) * (Real.log (96 / c + 1) + 2 * L + 1) * L
    ‖psi1 χ x‖ ≤
      2 * M_L * x ^ (1 - W / 6 + 1) +
        (M_L / T ^ 2 + (1 / (σ₀ - 1) + C_z) / T) * x ^ (σ₀ + 1) := by
  intro L W M_L
  have hQT_ge : (12 : ℝ) ≤ Q * (T + 4) := by nlinarith
  have hL_gt1 : 1 < L := by
    have h1 : Real.exp 1 < 12 := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith)
  have hLpos : 0 < L := by linarith
  have hWpos : 0 < W := div_pos hc hLpos
  have hWle : W ≤ 1 / 4 := by
    have : W ≤ c := div_le_self hc.le hL_gt1.le
    linarith
  set σ₁ : ℝ := 1 - W / 6 with hσ₁def
  have hσ₁_lt_σ₀ : σ₁ < σ₀ := by linarith
  have hxpos : 0 < x := by linarith
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
  have hA0_nonneg : 0 ≤ 1 / (σ₀ - 1) + C_z := by
    have : 0 < σ₀ - 1 := by linarith
    positivity
  have hχne1 : χ ≠ 1 := by
    intro h1
    have hc1' : χ.conductor = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
    have hcd : χ.conductor = d := hχ
    omega
  have hLdiff : Differentiable ℂ χ.LFunction :=
    DirichletCharacter.differentiable_LFunction hχne1
  have hLne_rect : ∀ s : ℂ, σ₁ ≤ s.re → |s.im| ≤ T → χ.LFunction s ≠ 0 := by
    intro s hsre hsim
    apply hzf s
    have hQpos : 0 < Q * (|s.im| + 2) := by positivity
    have hle : Q * (|s.im| + 2) ≤ Q * (T + 4) := by nlinarith only [hQ, hsim]
    have hlog_pos : 0 < Real.log (Q * (|s.im| + 2)) :=
      Real.log_pos (by nlinarith only [hQ, abs_nonneg s.im])
    have hlog_le : Real.log (Q * (|s.im| + 2)) ≤ L := Real.log_le_log hQpos hle
    have hdiv : W ≤ c / Real.log (Q * (|s.im| + 2)) :=
      div_le_div_of_nonneg_left hc.le hlog_pos hlog_le
    linarith only [hdiv, hsre, hWpos, hσ₁def]
  have hK_diff : DifferentiableOn ℂ (perronIntegrand χ x) ([[σ₁, σ₀]] ×ℂ [[-T, T]]) := by
    intro s hs
    rw [Complex.mem_reProdIm, uIcc_of_le hσ₁_lt_σ₀.le, uIcc_of_le (by linarith only [hT] : -T ≤ T)] at hs
    have hsre : σ₁ ≤ s.re := hs.1.1
    have hsim : |s.im| ≤ T := abs_le.mpr hs.2
    have hLne : χ.LFunction s ≠ 0 := hLne_rect s hsre hsim
    have hs0 : s ≠ 0 := fun h => by rw [h] at hsre; simp at hsre; linarith only [hsre, hWle, hσ₁def]
    have hs1 : s + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith only [this, hsre, hWle, hσ₁def]
    have hLan : AnalyticAt ℂ χ.LFunction s :=
      hLdiff.differentiableOn.analyticAt (isOpen_univ.mem_nhds (mem_univ s))
    have hd_log : DifferentiableAt ℂ (logDeriv χ.LFunction) s := by
      change DifferentiableAt ℂ (fun w => deriv χ.LFunction w / χ.LFunction w) s
      exact hLan.deriv.differentiableAt.div (hLdiff s) hLne
    have hd_pow : DifferentiableAt ℂ (fun w : ℂ => (x : ℂ) ^ (w + 1)) s :=
      (differentiableAt_id.add (differentiableAt_const 1)).const_cpow (Or.inl hxne)
    have hd_den : DifferentiableAt ℂ (fun w : ℂ => w * (w + 1)) s :=
      differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))
    change DifferentiableWithinAt ℂ
      (fun w => (-(logDeriv χ.LFunction w)) * (x : ℂ) ^ (w + 1) / (w * (w + 1))) _ s
    exact ((hd_log.neg.mul hd_pow).div hd_den (mul_ne_zero hs0 hs1)).differentiableWithinAt
  have hK_int : Integrable
      (fun t : ℝ => perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume := by
    have hcont : Continuous
        (fun t : ℝ => perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      set s : ℂ := ((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I
      have hs1 : 1 < s.re := by simp [s, hσ₀_lo]
      have hLne : χ.LFunction s ≠ 0 := by
        rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
        exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs1
      have hs0 : s ≠ 0 := fun h => by rw [h] at hs1; simp at hs1; linarith
      have hs1' : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      have hLan : AnalyticAt ℂ χ.LFunction s :=
        hLdiff.differentiableOn.analyticAt (isOpen_univ.mem_nhds (mem_univ s))
      have hd_log : DifferentiableAt ℂ (logDeriv χ.LFunction) s := by
        change DifferentiableAt ℂ (fun w => deriv χ.LFunction w / χ.LFunction w) s
        exact hLan.deriv.differentiableAt.div (hLdiff s) hLne
      have hd_pow : DifferentiableAt ℂ (fun w : ℂ => (x : ℂ) ^ (w + 1)) s :=
        (differentiableAt_id.add (differentiableAt_const 1)).const_cpow (Or.inl hxne)
      have hd_den : DifferentiableAt ℂ (fun w : ℂ => w * (w + 1)) s :=
        differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))
      have hd_K : DifferentiableAt ℂ (perronIntegrand χ x) s := by
        change DifferentiableAt ℂ
          (fun w => (-(logDeriv χ.LFunction w)) * (x : ℂ) ^ (w + 1) / (w * (w + 1))) s
        exact (hd_log.neg.mul hd_pow).div hd_den (mul_ne_zero hs0 hs1')
      exact ContinuousAt.comp
        (f := fun u : ℝ => ((σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)
        hd_K.continuousAt (by fun_prop)
    refine ((integrable_inv_sq_add_sq (by linarith only [hσ₀_lo] : 0 < σ₀)).const_mul
      ((1 / (σ₀ - 1) + C_z) * x ^ (σ₀ + 1))).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with t
    exact perronIntegrand_norm_line χ hxpos hσ₀_lo hA0_nonneg hCz t
  rw [cesaro_perron_formula χ hσ₀_lo hxpos]
  have hK_eq : (fun t : ℝ => (-(logDeriv χ.LFunction (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
      (x : ℂ) ^ (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
      ((((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
      fun t : ℝ => perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    ext t
    simp only [perronIntegrand]
    have h1 : (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1 := by push_cast; ring
    rw [h1]
  rw [hK_eq]
  have hsplit : (∫ t : ℝ, perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t in -T..T, perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
      (∫ t in (Icc (-T) T)ᶜ, perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [← integral_add_compl measurableSet_Icc hK_int]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith only [hT] : -T ≤ T), integral_Icc_eq_integral_Ioc]
  have hrect_eq :
      ([[(((σ₁ : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).re,
         (((σ₀ : ℝ) : ℂ) + ((T : ℝ) : ℂ) * Complex.I).re]] ×ℂ
       [[(((σ₁ : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).im,
         (((σ₀ : ℝ) : ℂ) + ((T : ℝ) : ℂ) * Complex.I).im]]) =
      ([[σ₁, σ₀]] ×ℂ [[-T, T]]) := by
    simp
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (perronIntegrand χ x)
    (((σ₁ : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
    (((σ₀ : ℝ) : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
    (by rwa [hrect_eq])
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, smul_eq_mul] at hcauchy
  have hshift : (∫ t in -T..T, perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t in -T..T, perronIntegrand χ x (((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
      Complex.I * (∫ σ in σ₁..σ₀, perronIntegrand χ x ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
      Complex.I * (∫ σ in σ₁..σ₀, perronIntegrand χ x ((σ : ℂ) + ((T : ℝ) : ℂ) * Complex.I)) := by
    have hmulI := congrArg (Complex.I * ·) hcauchy
    simp only [mul_zero] at hmulI
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -hmulI + hI2 * (
      (∫ t in -T..T, perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t in -T..T, perronIntegrand χ x (((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
  have htail := cesaro_tail_bound χ hxpos hσ₀_lo hA0_nonneg (by linarith only [hT]) hCz hK_int
  have htop := cesaro_horiz_bound hc hQ hT hx hWle hd hdQ hχne1 hzf hσ₀_lo hσ₀_hi 1 (by simp)
  simp only [one_mul] at htop
  have hbot := cesaro_horiz_bound hc hQ hT hx hWle hd hdQ hχne1 hzf hσ₀_lo hσ₀_hi (-1) (by simp)
  simp only [neg_one_mul] at hbot
  have hleft := cesaro_left_bound hc hQ hT hx hWle hd hdQ hχne1 hzf hσ₀_lo hK_diff
  dsimp only at htop hbot hleft
  rw [← hσ₁def] at htop hbot hleft
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have htotal : ‖∫ t : ℝ, perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      M_L * x ^ (σ₁ + 1) * (4 * Real.pi) +
      2 * (M_L * x ^ (σ₀ + 1) / T ^ 2) +
      (1 / (σ₀ - 1) + C_z) * x ^ (σ₀ + 1) * (2 / T) := by
    rw [hsplit, hshift]
    calc ‖(∫ t in -T..T, perronIntegrand χ x (((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
            Complex.I * (∫ σ in σ₁..σ₀, perronIntegrand χ x ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
            Complex.I * (∫ σ in σ₁..σ₀, perronIntegrand χ x ((σ : ℂ) + ((T : ℝ) : ℂ) * Complex.I)) +
            ∫ t in (Icc (-T) T)ᶜ, perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ ‖(∫ t in -T..T, perronIntegrand χ x (((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
            Complex.I * (∫ σ in σ₁..σ₀, perronIntegrand χ x ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
            Complex.I * (∫ σ in σ₁..σ₀, perronIntegrand χ x ((σ : ℂ) + ((T : ℝ) : ℂ) * Complex.I))‖ +
          ‖∫ t in (Icc (-T) T)ᶜ, perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
          norm_add_le _ _
      _ ≤ (‖∫ t in -T..T, perronIntegrand χ x (((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ +
            ‖Complex.I * (∫ σ in σ₁..σ₀, perronIntegrand χ x ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖ +
            ‖Complex.I * (∫ σ in σ₁..σ₀, perronIntegrand χ x ((σ : ℂ) + ((T : ℝ) : ℂ) * Complex.I))‖) +
          ‖∫ t in (Icc (-T) T)ᶜ, perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
          gcongr
          calc ‖_ + _ - _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_sub_le _ _
            _ ≤ ‖_‖ + ‖_‖ + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖∫ t in -T..T, perronIntegrand χ x (((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ +
            ‖∫ σ in σ₁..σ₀, perronIntegrand χ x ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ +
            ‖∫ σ in σ₁..σ₀, perronIntegrand χ x ((σ : ℂ) + ((T : ℝ) : ℂ) * Complex.I)‖ +
          ‖∫ t in (Icc (-T) T)ᶜ, perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
          simp
      _ ≤ M_L * x ^ (σ₁ + 1) * (4 * Real.pi) +
          M_L * x ^ (σ₀ + 1) / T ^ 2 + M_L * x ^ (σ₀ + 1) / T ^ 2 +
          (1 / (σ₀ - 1) + C_z) * x ^ (σ₀ + 1) * (2 / T) := by
          linarith only [hleft, hbot, htop, htail]
      _ = _ := by ring
  have hML_nn : 0 ≤ M_L := by
    have : 0 < Real.log (96 / c + 1) :=
      Real.log_pos (by linarith [div_pos (by norm_num : (0 : ℝ) < 96) hc])
    positivity
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, perronIntegrand χ x (((σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * (M_L * x ^ (σ₁ + 1) * (4 * Real.pi) +
          2 * (M_L * x ^ (σ₀ + 1) / T ^ 2) +
          (1 / (σ₀ - 1) + C_z) * x ^ (σ₀ + 1) * (2 / T)) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = 2 * M_L * x ^ (σ₁ + 1) +
        Real.pi⁻¹ * ((M_L / T ^ 2 + (1 / (σ₀ - 1) + C_z) / T) * x ^ (σ₀ + 1)) := by
        field_simp; ring
    _ ≤ 2 * M_L * x ^ (σ₁ + 1) +
        1 * ((M_L / T ^ 2 + (1 / (σ₀ - 1) + C_z) / T) * x ^ (σ₀ + 1)) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpi1) (by positivity))
    _ = 2 * M_L * x ^ (1 - W / 6 + 1) +
        (M_L / T ^ 2 + (1 / (σ₀ - 1) + C_z) / T) * x ^ (σ₀ + 1) := by
        rw [one_mul, hσ₁def]

private lemma unsmooth_psi_bound {d : ℕ} (χ : DirichletCharacter ℂ d)
    {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ)‖ ≤
      (‖psi1 χ ((n : ℝ) + h)‖ + ‖psi1 χ (n : ℝ)‖) / h + h * Real.log ((n : ℝ) + h) := by
  have hfl_n : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  have hfl_nh : ⌊(n : ℝ) + h⌋₊ = ⌊h⌋₊ + n := by
    rw [add_comm, Nat.floor_add_natCast hh.le n]
  have hsub : Finset.Icc 1 ⌊(n : ℝ) + h⌋₊ =
      Finset.Icc 1 n ∪ Finset.Ioc n ⌊(n : ℝ) + h⌋₊ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Ioc n ⌊(n : ℝ) + h⌋₊) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hdiff : psi1 χ ((n : ℝ) + h) - psi1 χ (n : ℝ) =
      (h : ℂ) * (∑ k ∈ Finset.Icc 1 n, χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ)) +
      ∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊,
        ((((n : ℝ) + h - (k : ℝ)) : ℝ) : ℂ) *
          (χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ)) := by
    simp only [psi1, hfl_n]
    rw [hsub, Finset.sum_union hdisj, add_sub_right_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  have htail : ‖∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊,
      ((((n : ℝ) + h - (k : ℝ)) : ℝ) : ℂ) *
        (χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ))‖ ≤
      h ^ 2 * Real.log ((n : ℝ) + h) := by
    have hcard : ((Finset.Ioc n ⌊(n : ℝ) + h⌋₊).card : ℝ) ≤ h := by
      rw [Nat.card_Ioc, hfl_nh, Nat.add_sub_cancel]
      exact Nat.floor_le hh.le
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + h) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact Real.log_nonneg (by linarith)
    calc ‖∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊, _‖
        ≤ ∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊,
            ‖((((n : ℝ) + h - (k : ℝ)) : ℝ) : ℂ) *
              (χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊, (h * Real.log ((n : ℝ) + h)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Ioc] at hk
          have hk_gt : (n : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have hk_le : (k : ℝ) ≤ (n : ℝ) + h :=
            (Nat.le_floor_iff (by positivity)).mp hk.2
          have hgap_nn : 0 ≤ (n : ℝ) + h - (k : ℝ) := by linarith
          have hgap_le : (n : ℝ) + h - (k : ℝ) ≤ h := by linarith
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hgap_nn,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hΛ : ‖χ (k : ZMod d)‖ * ArithmeticFunction.vonMangoldt k ≤ Real.log ((n : ℝ) + h) := by
            calc ‖χ (k : ZMod d)‖ * ArithmeticFunction.vonMangoldt k
                ≤ 1 * ArithmeticFunction.vonMangoldt k :=
                  mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
              _ = ArithmeticFunction.vonMangoldt k := one_mul _
              _ ≤ Real.log (k : ℝ) := ArithmeticFunction.vonMangoldt_le_log
              _ ≤ Real.log ((n : ℝ) + h) := Real.log_le_log hk_pos hk_le
          exact mul_le_mul hgap_le hΛ (by positivity) hh.le
      _ = ((Finset.Ioc n ⌊(n : ℝ) + h⌋₊).card : ℝ) * (h * Real.log ((n : ℝ) + h)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ h * (h * Real.log ((n : ℝ) + h)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = h ^ 2 * Real.log ((n : ℝ) + h) := by ring
  have hmain : h * ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ)‖ ≤
      ‖psi1 χ ((n : ℝ) + h)‖ + ‖psi1 χ (n : ℝ)‖ + h ^ 2 * Real.log ((n : ℝ) + h) := by
    have h1 : (h : ℂ) * (∑ k ∈ Finset.Icc 1 n, χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ)) =
        (psi1 χ ((n : ℝ) + h) - psi1 χ (n : ℝ)) -
        ∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊,
          ((((n : ℝ) + h - (k : ℝ)) : ℝ) : ℂ) *
            (χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ)) := by
      linear_combination -hdiff
    have h2 := congrArg norm h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] at h2
    rw [h2]
    calc ‖(psi1 χ ((n : ℝ) + h) - psi1 χ (n : ℝ)) - _‖
        ≤ ‖psi1 χ ((n : ℝ) + h) - psi1 χ (n : ℝ)‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ (‖psi1 χ ((n : ℝ) + h)‖ + ‖psi1 χ (n : ℝ)‖) + h ^ 2 * Real.log ((n : ℝ) + h) :=
          add_le_add (norm_sub_le _ _) htail
  have hdiv := div_le_div_of_nonneg_right hmain hh.le
  rw [mul_div_cancel_left₀ _ hh.ne', add_div] at hdiv
  calc ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ)‖
      ≤ (‖psi1 χ ((n : ℝ) + h)‖ + ‖psi1 χ (n : ℝ)‖) / h +
          h ^ 2 * Real.log ((n : ℝ) + h) / h := hdiv
    _ = (‖psi1 χ ((n : ℝ) + h)‖ + ‖psi1 χ (n : ℝ)‖) / h +
          h * Real.log ((n : ℝ) + h) := by
        congr 1; field_simp

private lemma psi1_asymptotic_bound {c C_z u x n_r : ℝ} {d : ℕ} [NeZero d]
    (hc : 0 < c) (hc4 : c ≤ 1 / 4) (hCz0 : 0 ≤ C_z)
    (hCz_bd : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C_z)
    (hu20 : 20 ≤ u)
    (hu_84 : 84 * Real.sqrt (c / 252) / c ≤ u)
    (hu_l2 : Real.log 2 / (Real.sqrt (c / 252) / 2) ≤ u)
    (hu_l4 : Real.log 4 / Real.sqrt (c / 252) ≤ u)
    (hQ2 : 2 ≤ Real.exp (Real.sqrt (c / 252) / 8 * u))
    (hd : 1 < d) (hdQ : (d : ℝ) ≤ Real.exp (Real.sqrt (c / 252) / 8 * u))
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive)
    (hzf : ∀ s : ℂ, 1 - c / Real.log (Real.exp (Real.sqrt (c / 252) / 8 * u) * (|s.im| + 2)) < s.re →
      χ.LFunction s ≠ 0)
    (hn2 : 2 ≤ n_r) (hxn : n_r ≤ x) (hx2n : x ≤ 2 * n_r)
    (hlogx_lo : u ^ 2 / 21 ≤ Real.log x) (hlogx_hi : Real.log x ≤ 3 * u ^ 2) :
    let a := Real.sqrt (c / 252)
    let K_M := (36 / c) * (Real.log (96 / c + 1) + 4 * a + 1) * (2 * a)
    let K_3 := 2 * K_M + Real.exp 1 * (K_M + 3 + C_z)
    ‖psi1 χ x‖ ≤ 4 * n_r ^ 2 * K_3 * u ^ 2 * Real.exp (-a * u) := by
  intro a K_M K_3
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = c / 252 := Real.sq_sqrt (by positivity)
  set Q : ℝ := Real.exp (a / 8 * u) with hQdef
  set T : ℝ := Real.exp (a * u) with hTdef
  have hT4 : 4 ≤ T := by
    rw [hTdef, ← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    exact Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ ha).mp hu_l4])
  have hT2 : 2 ≤ T := by linarith only [hT4]
  have hx2 : 2 ≤ x := by linarith only [hn2, hxn]
  have hxpos : 0 < x := by linarith only [hx2]
  have hlogx_pos : 0 < Real.log x := by nlinarith only [hu20, hlogx_lo]
  set L : ℝ := Real.log (Q * (T + 4)) with hLdef
  set W : ℝ := c / L with hWdef
  set M_L : ℝ := (36 / c) * (Real.log (96 / c + 1) + 2 * L + 1) * L with hMLdef
  have hQT_ge : (12 : ℝ) ≤ Q * (T + 4) := by nlinarith only [hQ2, hT4]
  have hL_gt1 : 1 < L := by
    have h1 : Real.exp 1 < 12 := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by linarith only [hQT_ge])).mpr (by linarith only [h1, hQT_ge])
  have hL_hi : L ≤ 2 * a * u := by
    have h1 : Q * (T + 4) ≤ 2 * Real.exp ((a / 8 + a) * u) := by
      have hQpos : 0 < Q := Real.exp_pos _
      have h2 : Q * (T + 4) ≤ Q * (2 * T) := mul_le_mul_of_nonneg_left (by linarith only [hT4]) hQpos.le
      calc Q * (T + 4) ≤ Q * (2 * T) := h2
        _ = 2 * (Q * T) := by ring
        _ = 2 * Real.exp ((a / 8 + a) * u) := by
            rw [hQdef, hTdef, ← Real.exp_add]; congr 2; ring
    have h2 : L ≤ Real.log (2 * Real.exp ((a / 8 + a) * u)) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
    have hl2 : Real.log 2 ≤ (a / 2) * u := by linarith only [(div_le_iff₀ (by positivity : 0 < a / 2)).mp hu_l2]
    nlinarith only [h2, hl2, ha, hu20]
  have hML_le : M_L ≤ K_M * u ^ 2 := by
    have hlog96_nn : 0 ≤ Real.log (96 / c + 1) :=
      Real.log_nonneg (by linarith [div_pos (by norm_num : (0 : ℝ) < 96) hc])
    have h1 : Real.log (96 / c + 1) + 2 * L + 1 ≤ (Real.log (96 / c + 1) + 4 * a + 1) * u := by
      have h1a : Real.log (96 / c + 1) + 1 ≤ (Real.log (96 / c + 1) + 1) * u := by
        nlinarith only [hu20, hlog96_nn]
      linarith only [h1a, hL_hi]
    calc M_L = (36 / c) * (Real.log (96 / c + 1) + 2 * L + 1) * L := rfl
      _ ≤ (36 / c) * ((Real.log (96 / c + 1) + 4 * a + 1) * u) * (2 * a * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hL_hi (by linarith only [hL_gt1]) (by positivity)
      _ = K_M * u ^ 2 := by simp only [K_M]; ring
  set σ₀ : ℝ := 1 + 1 / Real.log x with hσ₀def
  have hσ₀_lo : 1 < σ₀ := by linarith only [div_pos one_pos hlogx_pos, hσ₀def]
  have hσ₀_hi : σ₀ ≤ 1 + W / 2 := by
    rw [hσ₀def, hWdef]
    have h1 : 1 / Real.log x ≤ 21 / u ^ 2 := by
      rw [div_le_div_iff₀ hlogx_pos (by positivity)]; linarith only [hlogx_lo]
    have h2 : c / (2 * a * u) / 2 ≤ c / L / 2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hc.le (by linarith only [hL_gt1]) hL_hi) (by norm_num)
    have h3 : 21 / u ^ 2 ≤ c / (2 * a * u) / 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h84 : 84 * a ≤ c * u := by linarith only [(div_le_iff₀ hc).mp hu_84]
      have h84u : 84 * a * u ≤ c * u * u := mul_le_mul_of_nonneg_right h84 (by linarith only [hu20])
      linarith only [h84u, show (21 : ℝ) * (2 * a * u * 2) = 84 * a * u by ring,
                show c * u ^ 2 = c * u * u by ring]
    linarith only [h1, h2, h3]
  have hσ₀_le2 : σ₀ ≤ 2 := by
    have hWc : W ≤ c := div_le_self hc.le hL_gt1.le
    linarith only [hσ₀_hi, hWc, hc4]
  have hbd := cesaro_contour_bound hc hc4 hQ2 hT2 hx2 hd hdQ hχ hzf hCz0
    (hCz_bd σ₀ hσ₀_lo hσ₀_le2) hσ₀_lo hσ₀_hi
  have hx2_le : x ^ (2 : ℝ) ≤ 4 * n_r ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith only [hx2n, hxpos]
  have hx_save : x ^ (1 - W / 6 + 1) ≤ 4 * n_r ^ 2 * Real.exp (-a * u) := by
    have h1 : x ^ (1 - W / 6 + 1) = x ^ (2 : ℝ) * x ^ (-W / 6) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    have h3 : x ^ (-W / 6) ≤ Real.exp (-a * u) := by
      rw [Real.rpow_def_of_pos hxpos]
      apply Real.exp_le_exp.mpr
      have hW_lo : c / (2 * a * u) ≤ W :=
        div_le_div_of_nonneg_left hc.le (by linarith only [hL_gt1]) hL_hi
      have hStep1 : (c / (2 * a * u) / 6) * (u ^ 2 / 21) ≤ (W / 6) * Real.log x :=
        mul_le_mul (div_le_div_of_nonneg_right hW_lo (by norm_num)) hlogx_lo
          (by positivity) (by positivity)
      have hStep2 : (c / (2 * a * u) / 6) * (u ^ 2 / 21) = a * u := by
        have hu0 : u ≠ 0 := by linarith only [hu20]
        have ha0 : a ≠ 0 := ha.ne'
        have hc_eq : c = 252 * a ^ 2 := by linarith only [ha_sq]
        rw [hc_eq]; field_simp; ring
      linarith only [hStep1, hStep2]
    rw [h1]
    exact mul_le_mul hx2_le h3 (by positivity) (by positivity)
  have hx_right : x ^ (σ₀ + 1) ≤ 4 * n_r ^ 2 * Real.exp 1 := by
    have h1 : x ^ (σ₀ + 1) = x ^ (2 : ℝ) * x ^ (1 / Real.log x) := by
      rw [← Real.rpow_add hxpos, hσ₀def]; congr 1; ring
    have h2 : x ^ (1 / Real.log x) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hxpos, mul_one_div_cancel hlogx_pos.ne']
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hx2_le (Real.exp_pos 1).le
  have hinvT : 1 / T = Real.exp (-a * u) := by
    rw [hTdef, one_div, ← Real.exp_neg]; congr 1; ring
  have hML_nn : 0 ≤ M_L := by
    have : 0 < Real.log (96 / c + 1) :=
      Real.log_pos (by linarith [div_pos (by norm_num : (0 : ℝ) < 96) hc])
    have : 0 < L := by linarith only [hL_gt1]
    positivity
  have hT2_le : M_L / T ^ 2 ≤ K_M * u ^ 2 * Real.exp (-a * u) := by
    have hT1 : T ≤ T ^ 2 := by nlinarith only [hT2]
    calc M_L / T ^ 2 ≤ M_L / T := div_le_div_of_nonneg_left hML_nn (by linarith only [hT2]) hT1
      _ = M_L * (1 / T) := by ring
      _ ≤ (K_M * u ^ 2) * Real.exp (-a * u) := by
          rw [hinvT]; exact mul_le_mul_of_nonneg_right hML_le (Real.exp_pos _).le
  have hA_le : (1 / (σ₀ - 1) + C_z) / T ≤ (3 + C_z) * u ^ 2 * Real.exp (-a * u) := by
    have hsub1 : 1 / (σ₀ - 1) = Real.log x := by rw [hσ₀def]; field_simp; ring
    rw [hsub1, show (Real.log x + C_z) / T = (Real.log x + C_z) * (1 / T) by ring, hinvT]
    have hu1 : 1 ≤ u ^ 2 := by nlinarith only [hu20]
    have hsum : Real.log x + C_z ≤ (3 + C_z) * u ^ 2 := by nlinarith only [hu1, hCz0, hlogx_hi]
    exact mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
  have hKM_nn : 0 ≤ K_M := by
    have : 0 < Real.log (96 / c + 1) :=
      Real.log_pos (by linarith [div_pos (by norm_num : (0 : ℝ) < 96) hc])
    simp only [K_M]; positivity
  calc ‖psi1 χ x‖
      ≤ 2 * M_L * x ^ (1 - W / 6 + 1) +
          (M_L / T ^ 2 + (1 / (σ₀ - 1) + C_z) / T) * x ^ (σ₀ + 1) := hbd
    _ ≤ 2 * (K_M * u ^ 2) * (4 * n_r ^ 2 * Real.exp (-a * u)) +
          (K_M * u ^ 2 * Real.exp (-a * u) + (3 + C_z) * u ^ 2 * Real.exp (-a * u)) *
            (4 * n_r ^ 2 * Real.exp 1) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hML_le (by norm_num)) hx_save
            (by positivity) (by positivity)
        · exact mul_le_mul (add_le_add hT2_le hA_le) hx_right (by positivity) (by positivity)
    _ = 4 * n_r ^ 2 * K_3 * u ^ 2 * Real.exp (-a * u) := by
        simp only [K_3]; ring

private theorem solution_siegel_walfisz :
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2.H2 := by
  intro c_orig hc_orig
  set c : ℝ := min c_orig (1 / 4)
  have hc : 0 < c := lt_min hc_orig (by norm_num)
  have hc4 : c ≤ 1 / 4 := min_le_right _ _
  have hc_le : c ≤ c_orig := min_le_left _ _
  obtain ⟨C_z, hCz0, hCz_bd⟩ := zeta_pole_bound
  set a : ℝ := Real.sqrt (c / 252) with hadef
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  refine ⟨a / 8, a / 4, by positivity, by linarith, ?_⟩
  set K_M : ℝ := (36 / c) * (Real.log (96 / c + 1) + 4 * a + 1) * (2 * a)
  set K_3 : ℝ := 2 * K_M + Real.exp 1 * (K_M + 3 + C_z)
  have hu_tend : Tendsto (fun X : ℕ => Real.sqrt (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hdecay : Tendsto (fun u : ℝ => (8 * K_3 + 3) * u ^ 2 * Real.exp (-(a / 4) * u)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => (a / 4 * u) ^ 2 * Real.exp (-(a / 4 * u))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (Tendsto.const_mul_atTop (by positivity : 0 < a / 4) tendsto_id)
    have h2 : Tendsto (fun u : ℝ => ((8 * K_3 + 3) / (a / 4) ^ 2) *
        ((a / 4 * u) ^ 2 * Real.exp (-(a / 4 * u)))) atTop (𝓝 0) := by
      simpa using h1.const_mul ((8 * K_3 + 3) / (a / 4) ^ 2)
    refine h2.congr fun u => ?_
    have ha4 : a / 4 ≠ 0 := by positivity
    rw [show -(a / 4 * u) = -(a / 4) * u by ring]
    field_simp
  have hdecay_ev : ∀ᶠ X : ℕ in atTop,
      (8 * K_3 + 3) * (Real.sqrt (Real.log (X : ℝ))) ^ 2 *
        Real.exp (-(a / 4) * Real.sqrt (Real.log (X : ℝ))) ≤ 1 / 2 :=
    (hdecay.comp hu_tend).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hu_big : ∀ᶠ X : ℕ in atTop,
      max 25 (max (84 * a / c) (max (Real.log 2 / (a / 2)) (Real.log 4 / a))) ≤
        Real.sqrt (Real.log (X : ℝ)) :=
    hu_tend.eventually_ge_atTop _
  have hQ_big : ∀ᶠ X : ℕ in atTop, 2 ≤ Real.exp (a / 8 * Real.sqrt (Real.log (X : ℝ))) :=
    (Real.tendsto_exp_atTop.comp (hu_tend.const_mul_atTop (by positivity))).eventually_ge_atTop 2
  filter_upwards [hdecay_ev, hu_big, hQ_big] with X hdec hub hQ2
  intro d hNZ hd hdQ χ hχ hzf_orig n hnlo hnhi
  set u : ℝ := Real.sqrt (Real.log (X : ℝ)) with hudef
  have hu25 : 25 ≤ u := (le_max_left _ _).trans hub
  have hu20 : 20 ≤ u := by linarith only [hu25]
  have hu_84 : 84 * a / c ≤ u :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hub
  have hu_l2 : Real.log 2 / (a / 2) ≤ u :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hub
  have hu_l4 : Real.log 4 / a ≤ u :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hub
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := by
    by_contra h
    push Not at h
    have : u = 0 := Real.sqrt_eq_zero_of_nonpos h.le
    linarith only [this, hu20]
  have hu_sq : u ^ 2 = Real.log (X : ℝ) := Real.sq_sqrt hlogX_nn
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    by_contra h
    push Not at h
    have hX0 : (X : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg X)
    rw [hX0, Real.log_zero] at hu_sq
    nlinarith only [hu20, hu_sq]
  have hzf : ∀ s : ℂ,
      1 - c / Real.log (Real.exp (a / 8 * u) * (|s.im| + 2)) < s.re → χ.LFunction s ≠ 0 := by
    intro s hs
    apply hzf_orig s
    have hlog_pos : 0 < Real.log (Real.exp (a / 8 * u) * (|s.im| + 2)) :=
      Real.log_pos (by nlinarith only [hQ2, abs_nonneg s.im])
    have hdiv : c / Real.log (Real.exp (a / 8 * u) * (|s.im| + 2)) ≤
        c_orig / Real.log (Real.exp (a / 8 * u) * (|s.im| + 2)) :=
      div_le_div_of_nonneg_right hc_le hlog_pos.le
    linarith only [hs, hdiv]
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have hlog3_lt : Real.log 3 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith only [h1, h2]
  have hu2 : (625 : ℝ) ≤ u ^ 2 := by nlinarith only [hu25]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h0 : 0 < (X : ℝ) ^ (1 / 20 : ℝ) / 2 := by positivity
    linarith only [h0, hnlo]
  have hlogn_lo : u ^ 2 / 21 ≤ Real.log (n : ℝ) := by
    have h1 : Real.log ((X : ℝ) ^ (1 / 20 : ℝ) / 2) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hnlo
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hXpos, ← hu_sq] at h1
    linarith only [h1, hu2, hlog2_lt]
  have hlogn_hi : Real.log (n : ℝ) ≤ 2 * u ^ 2 := by
    have h1 : Real.log (n : ℝ) ≤ Real.log (3 * (X : ℝ)) :=
      Real.log_le_log hn_pos (by exact_mod_cast hnhi)
    rw [Real.log_mul (by norm_num) hXpos.ne', ← hu_sq] at h1
    linarith only [h1, hu2, hlog3_lt]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
    have h1 : Real.log 2 ≤ Real.log (n : ℝ) := by linarith only [hlogn_lo, hu2, hlog2_lt]
    exact (Real.log_le_log_iff (by norm_num) hn_pos).mp h1
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hn2]
    exact_mod_cast this
  set h : ℝ := (n : ℝ) * Real.exp (-(a / 2) * u) with hhdef
  have hh_pos : 0 < h := by positivity
  have hh_le_n : h ≤ (n : ℝ) := by
    have he1 : Real.exp (-(a / 2) * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [ha, hu20])
    calc h = (n : ℝ) * Real.exp (-(a / 2) * u) := rfl
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left he1 hn_pos.le
      _ = (n : ℝ) := mul_one _
  have hlognh_hi : Real.log ((n : ℝ) + h) ≤ 3 * u ^ 2 := by
    have h1 : Real.log ((n : ℝ) + h) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by linarith only [hn_pos, hh_pos]) (by linarith only [hh_le_n])
    rw [Real.log_mul (by norm_num) hn_pos.ne'] at h1
    linarith only [h1, hlogn_hi, hlog2_lt, hu2]
  have hlognh_lo : u ^ 2 / 21 ≤ Real.log ((n : ℝ) + h) :=
    hlogn_lo.trans (Real.log_le_log hn_pos (by linarith only [hh_pos]))
  have h1 := psi1_asymptotic_bound hc hc4 hCz0 hCz_bd hu20 hu_84 hu_l2 hu_l4 hQ2 hd hdQ hχ hzf
    hn2 (by linarith only [hh_pos] : (n : ℝ) ≤ (n : ℝ) + h)
    (by linarith only [hh_le_n] : (n : ℝ) + h ≤ 2 * (n : ℝ)) hlognh_lo hlognh_hi
  have h2 := psi1_asymptotic_bound hc hc4 hCz0 hCz_bd hu20 hu_84 hu_l2 hu_l4 hQ2 hd hdQ hχ hzf
    hn2 le_rfl (by linarith only [hn_pos]) hlogn_lo (by linarith only [hlogn_hi, hu2])
  have huns := unsmooth_psi_bound χ hn1 hh_pos
  have hexp_ratio : Real.exp (-a * u) / Real.exp (-(a / 2) * u) = Real.exp (-(a / 2) * u) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hexp_split : Real.exp (-(a / 2) * u) =
      Real.exp (-(a / 4) * u) * Real.exp (-(a / 4) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ)‖
      ≤ (‖psi1 χ ((n : ℝ) + h)‖ + ‖psi1 χ (n : ℝ)‖) / h + h * Real.log ((n : ℝ) + h) := huns
    _ ≤ (4 * (n : ℝ) ^ 2 * K_3 * u ^ 2 * Real.exp (-a * u) +
          4 * (n : ℝ) ^ 2 * K_3 * u ^ 2 * Real.exp (-a * u)) / h +
          h * (3 * u ^ 2) :=
        add_le_add
          (div_le_div_of_nonneg_right (add_le_add h1 h2) hh_pos.le)
          (mul_le_mul_of_nonneg_left hlognh_hi hh_pos.le)
    _ = (n : ℝ) * ((8 * K_3 + 3) * u ^ 2 * Real.exp (-(a / 4) * u)) *
          Real.exp (-(a / 4) * u) := by
        rw [hhdef]
        have he1 : (4 * (n : ℝ) ^ 2 * K_3 * u ^ 2 * Real.exp (-a * u) +
            4 * (n : ℝ) ^ 2 * K_3 * u ^ 2 * Real.exp (-a * u)) /
            ((n : ℝ) * Real.exp (-(a / 2) * u)) =
            (n : ℝ) * (8 * K_3 * u ^ 2) * (Real.exp (-a * u) / Real.exp (-(a / 2) * u)) := by
          have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
          have he0 : Real.exp (-(a / 2) * u) ≠ 0 := (Real.exp_pos _).ne'
          field_simp; ring
        rw [he1, hexp_ratio, hexp_split]; ring
    _ ≤ (n : ℝ) * (1 / 2) * Real.exp (-(a / 4) * u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec hn_pos.le) (Real.exp_pos _).le
    _ = (n : ℝ) / 2 * Real.exp (-(a / 4) * u) := by ring

end Perron

end OMA.P_SiegelWalfisz

theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2.H2 :=
  OMA.P_SiegelWalfisz.solution_siegel_walfisz
